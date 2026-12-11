import LambdaEval.Proofs.SL2.SimAnn

/-!
# A readback never returns to a state

The moves of a readback path depend only on the endpoint and the labelled stack, not on the
accumulated label or the binder list. `Child` is that move relation. Every `RB` derivation makes
its starting state accessible for `Child`, so no chain of moves returns to the same endpoint
with the same stack (`RB.not_cycle`).

Binder lookups compare full stack entries (origins included), so two visits of a `λ` whose
snapshots match exactly are visits in the same state. This file is what rules such repeats out.
-/

namespace LambdaEval
namespace SL2
namespace Net

open EAL1 (Label LTerm)

/-- `Child g orig dp s' s`: a readback in state `s` moves to state `s'`. -/
inductive Child (g : Net) (orig : NodeId → Nat) (dp : NodeId → Bool) :
    Endpoint × LStks → Endpoint × LStks → Prop
  | lam_prin {e : Endpoint} {cs : LStks} :
      g.kind e.node = .lam → e.port = .prin →
      Child g orig dp (g.get (A2 e.node), cs.fz (dp e.node)) (e, cs)
  | app_f {e : Endpoint} {cs : LStks} :
      g.kind e.node = .app → e.port = .aux1 →
      Child g orig dp (g.get (P e.node), cs.fz (dp e.node)) (e, cs)
  | app_a {e : Endpoint} {cs : LStks} :
      g.kind e.node = .app → e.port = .aux1 →
      Child g orig dp (g.get (A2 e.node), cs.fz (dp e.node)) (e, cs)
  | fan_aux {e : Endpoint} {cs : LStks} {lvl b : Bool} :
      g.kind e.node = .fan lvl → e = branch e.node b →
      Child g orig dp (g.get (P e.node),
        (((cs.fz (dp e.node)).push lvl (orig e.node, b)).note (lvl || dp e.node) (orig e.node))) (e, cs)
  | fan_prin {e : Endpoint} {cs : LStks} {b : Bool} :
      g.kind e.node = .fan true → e.port = .prin →
      Child g orig dp (g.get (branch e.node b), cs) (e, cs.push true (orig e.node, b))
  | sel_aux {e : Endpoint} {cs : LStks} {b : Bool} :
      g.kind e.node = .sel b → e.port = .aux1 →
      Child g orig dp (g.get (P e.node), (cs.fz (dp e.node)).push true (orig e.node, b)) (e, cs)
  | sel_prin {e : Endpoint} {cs : LStks} {b : Bool} :
      g.kind e.node = .sel b → e.port = .prin →
      Child g orig dp (g.get (A1 e.node), cs) (e, cs.push true (orig e.node, b))
  | wire_prin {e : Endpoint} {cs : LStks} :
      g.kind e.node = .wire → e.port = .prin →
      Child g orig dp (g.get (A1 e.node), cs.fz (dp e.node)) (e, cs)
  | wire_aux {e : Endpoint} {cs : LStks} :
      g.kind e.node = .wire → e.port = .aux1 →
      Child g orig dp (g.get (P e.node), cs.fz (dp e.node)) (e, cs)

variable {g : Net} {orig : NodeId → Nat} {dp : NodeId → Bool} {wlab : Endpoint → Label}

theorem branch_port (i : NodeId) (b : Bool) : (branch i b).port = if b then .aux2 else .aux1 := by
  cases b <;> rfl

/-- The starting state of a derivation is accessible: every chain of moves from it is finite. -/
theorem RB.acc {e : Endpoint} {acc : Label} {cs : LStks} {bs : List (NodeId × LStks)} {u : LTerm}
    (h : RB g orig dp wlab e acc cs bs u) : Acc (Child g orig dp) (e, cs) := by
  induction h with
  | @lam_prin e acc cs bs b hk hp _ ih =>
    refine ⟨_, fun y hy => ?_⟩
    generalize hs : (e, cs) = s at hy
    cases hy <;> rename_i h1 h2 <;> simp only [Prod.mk.injEq] at hs <;> obtain ⟨rfl, rfl⟩ := hs <;>
      first | exact ih | (rw [hk] at h1; cases h1; done) |
        (rw [hp] at h2; cases h2; done) |
        (have h3 := congrArg Endpoint.port h2; rw [hp, branch_port] at h3
         split at h3 <;> cases h3)
  | @lam_var e acc cs bs idx hk hp =>
    refine ⟨_, fun y hy => ?_⟩
    generalize hs : (e, cs) = s at hy
    cases hy <;> rename_i h1 h2 <;> simp only [Prod.mk.injEq] at hs <;> obtain ⟨rfl, rfl⟩ := hs <;>
      first | (rw [hk] at h1; cases h1; done) |
        (rw [hp] at h2; cases h2; done) |
        (have h3 := congrArg Endpoint.port h2; rw [hp, branch_port] at h3
         split at h3 <;> cases h3)
  | @app e acc cs bs f a hk hp _ _ ihf iha =>
    refine ⟨_, fun y hy => ?_⟩
    generalize hs : (e, cs) = s at hy
    cases hy <;> rename_i h1 h2 <;> simp only [Prod.mk.injEq] at hs <;> obtain ⟨rfl, rfl⟩ := hs <;>
      first | exact ihf | exact iha | (rw [hk] at h1; cases h1; done) |
        (rw [hp] at h2; cases h2; done) |
        (have h3 := congrArg Endpoint.port h2; rw [hp, branch_port] at h3
         split at h3 <;> cases h3)
  | @fan_aux e acc cs bs u lvl b hk he hn hz _ ih =>
    refine ⟨_, fun y hy => ?_⟩
    generalize hs : (e, cs) = s at hy
    cases hy with
    | @fan_aux e' cs' lvl' b' hk' he' =>
      simp only [Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
      rw [hk] at hk'; cases hk'
      have : b' = b := branch_inj (he'.symm.trans he)
      subst this; exact ih
    | @fan_prin e' cs' b' hk' hp' =>
      simp only [Prod.mk.injEq] at hs; obtain ⟨rfl, -⟩ := hs
      have h3 := congrArg Endpoint.port he; rw [hp', branch_port] at h3
      split at h3 <;> cases h3
    | _ =>
      rename_i h1 h2
      simp only [Prod.mk.injEq] at hs; obtain ⟨rfl, -⟩ := hs
      rw [hk] at h1; cases h1
  | @fan_prin e acc cs bs u b hk hp hd _ ih =>
    refine ⟨_, fun y hy => ?_⟩
    generalize hs : (e, cs.push true (orig e.node, b)) = s at hy
    cases hy with
    | @fan_prin e' cs' b' hk' hp' =>
      simp only [Prod.mk.injEq] at hs; obtain ⟨rfl, h2⟩ := hs
      obtain ⟨rfl, h3⟩ := LStks.push_inj h2
      cases h3; exact ih
    | @fan_aux e' cs' lvl' b' hk' he' =>
      simp only [Prod.mk.injEq] at hs; obtain ⟨rfl, -⟩ := hs
      have h3 := congrArg Endpoint.port he'; rw [hp, branch_port] at h3
      split at h3 <;> cases h3
    | _ =>
      rename_i h1 h2
      simp only [Prod.mk.injEq] at hs; obtain ⟨rfl, -⟩ := hs
      first | (rw [hk] at h1; cases h1; done) |
        (rw [hp] at h2; cases h2; done) |
        (have h3 := congrArg Endpoint.port h2; rw [hp, branch_port] at h3
         split at h3 <;> cases h3)
  | @sel_aux e acc cs bs u b hk hp hn _ ih =>
    refine ⟨_, fun y hy => ?_⟩
    generalize hs : (e, cs) = s at hy
    cases hy with
    | @sel_aux e' cs' b' hk' hp' =>
      simp only [Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
      rw [hk] at hk'; cases hk'; exact ih
    | _ =>
      rename_i h1 h2
      simp only [Prod.mk.injEq] at hs; obtain ⟨rfl, -⟩ := hs
      first | (rw [hk] at h1; cases h1; done) |
        (rw [hp] at h2; cases h2; done) |
        (have h3 := congrArg Endpoint.port h2; rw [hp, branch_port] at h3
         split at h3 <;> cases h3)
  | @sel_prin e acc cs bs u b hk hp hd _ ih =>
    refine ⟨_, fun y hy => ?_⟩
    generalize hs : (e, cs.push true (orig e.node, b)) = s at hy
    cases hy with
    | @sel_prin e' cs' b' hk' hp' =>
      simp only [Prod.mk.injEq] at hs; obtain ⟨rfl, h2⟩ := hs
      obtain ⟨rfl, h3⟩ := LStks.push_inj h2
      rw [hk] at hk'; cases hk'; cases h3; exact ih
    | _ =>
      rename_i h1 h2
      simp only [Prod.mk.injEq] at hs; obtain ⟨rfl, -⟩ := hs
      first | (rw [hk] at h1; cases h1; done) |
        (rw [hp] at h2; cases h2; done) |
        (have h3 := congrArg Endpoint.port h2; rw [hp, branch_port] at h3
         split at h3 <;> cases h3)
  | @wire_prin e acc cs bs u hk hp _ ih =>
    refine ⟨_, fun y hy => ?_⟩
    generalize hs : (e, cs) = s at hy
    cases hy <;> rename_i h1 h2 <;> simp only [Prod.mk.injEq] at hs <;> obtain ⟨rfl, rfl⟩ := hs <;>
      first | exact ih | (rw [hk] at h1; cases h1; done) |
        (rw [hp] at h2; cases h2; done) |
        (have h3 := congrArg Endpoint.port h2; rw [hp, branch_port] at h3
         split at h3 <;> cases h3)
  | @wire_aux e acc cs bs u hk hp _ ih =>
    refine ⟨_, fun y hy => ?_⟩
    generalize hs : (e, cs) = s at hy
    cases hy <;> rename_i h1 h2 <;> simp only [Prod.mk.injEq] at hs <;> obtain ⟨rfl, rfl⟩ := hs <;>
      first | exact ih | (rw [hk] at h1; cases h1; done) |
        (rw [hp] at h2; cases h2; done) |
        (have h3 := congrArg Endpoint.port h2; rw [hp, branch_port] at h3
         split at h3 <;> cases h3)

theorem acc_not_transGen_self {α : Type*} {r : α → α → Prop} {a : α} (h : Acc r a) :
    ¬ Relation.TransGen r a a := by
  intro hx
  have h' := h.transGen
  clear h
  induction h' with
  | intro x _ ih => exact ih x hx hx

/-- **No repeated state.** No chain of moves leads from a derivation's starting state back to
itself. -/
theorem RB.not_cycle {e : Endpoint} {acc : Label} {cs : LStks} {bs : List (NodeId × LStks)}
    {u : LTerm} (h : RB g orig dp wlab e acc cs bs u) :
    ¬ Relation.TransGen (Child g orig dp) (e, cs) (e, cs) :=
  acc_not_transGen_self h.acc

end Net
end SL2
end LambdaEval
