import LambdaEval.Proofs.SL2.NoRepeat

/-!
# Pairs Found by the Walk Are Live

If the net has a readback derivation from the walk's start, the walk (`findRedexAux`) follows
that derivation: its stack has the same branch bits as the derivation's stack (`Bits`), so it pops
exactly where the derivation pops. Hence a pair `(x, y)` it returns sits on the derivation: `y`'s
principal port is the target of `x`'s, and the derivation continues at `P y`.

Consequences (`walk_partner`): the partner `y` is a `λ`, a `Δ¹` of depth 1, a selector or a wire. In
particular the walk never fires `Δ⁰ ⋈ Δ⁰`, nor any pair whose walked side meets a `Δ⁰` or an `@`
at its principal port.
-/

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace LambdaEval
namespace SL2
namespace Net

open EAL1 (Label LTerm)

variable {g : Net} {orig : NodeId → Nat} {dp : NodeId → Bool} {wlab : Endpoint → Label}

/-- The walk's stack carries the branch bits of all entries, and nothing on level 0. -/
def Bits (st : Stks) (cs : LStks) : Prop :=
  st.s0 = [] ∧ st.s1.map Prod.snd = cs.all.map Prod.snd

theorem Bits.fz {st : Stks} {cs : LStks} (h : Bits st cs) (d : Bool) : Bits st (cs.fz d) := by
  cases d
  · exact ⟨h.1, by rw [h.2]; simp⟩
  · exact h

theorem Bits.push {st : Stks} {cs : LStks} (h : Bits st cs) (lvl : Bool) (o o' : Nat) (b : Bool) :
    Bits (st.push lvl (o', b)) (cs.push lvl (o, b)) := by
  cases lvl
  · exact h
  · refine ⟨h.1, ?_⟩
    simp only [Stks.push, LStks.push, ite_true, LStks.all, List.map_cons, List.cons_append]
    have := h.2; simp only [LStks.all] at this; rw [this]

theorem Bits.note {st : Stks} {cs : LStks} (h : Bits st cs) (c : Bool) (o : Nat) :
    Bits st (cs.note c o) := ⟨h.1, by rw [h.2, LStks.all_note]⟩

/-- **The walk's pairs are live.** -/
theorem RB.walk_live {e : Endpoint} {acc : Label} {cs : LStks} {bs : List (NodeId × LStks)}
    {u : LTerm} (h : RB g orig dp wlab e acc cs bs u) :
    ∀ fuel st, Bits st cs → ∀ x y, findRedexAux g fuel e st = some (x, y) →
      g.get (P x) = P y ∧ ∃ acc' cs' bs' u', RB g orig dp wlab (P y) acc' cs' bs' u' := by
  induction h with
  | @lam_prin e acc cs bs b hk hp _ ih =>
    intro fuel st hb x y hf
    cases fuel with
    | zero => simp [findRedexAux] at hf
    | succ fuel =>
      obtain ⟨m, pt⟩ := e
      simp only at hk hp ih; subst hp
      simp only [findRedexAux, hk] at hf
      exact ih fuel st (hb.fz _) x y hf
  | @lam_var e acc cs bs idx hk hp _ _ =>
    intro fuel st hb x y hf
    cases fuel with
    | zero => simp [findRedexAux] at hf
    | succ fuel =>
      obtain ⟨m, pt⟩ := e
      simp only at hk hp; subst hp
      simp [findRedexAux, hk] at hf
  | @app e acc cs bs f a hk hp hf' ha' ihf iha =>
    intro fuel st hb x y hf
    cases fuel with
    | zero => simp [findRedexAux] at hf
    | succ fuel =>
      obtain ⟨m, pt⟩ := e
      simp only at hk hp hf' ha' ihf iha; subst hp
      simp only [findRedexAux, hk] at hf
      split at hf
      · rename_i hact
        cases hf
        obtain ⟨hpr, -⟩ := hact
        have heq : g.get (P x) = P (g.get (P x)).node := by
          show g.get (P x) = ⟨(g.get (P x)).node, .prin⟩
          rw [← hpr]
        rw [heq] at hf'
        exact ⟨heq, _, _, _, _, hf'⟩
      · split at hf
        · rename_i r hr
          cases hf
          exact ihf fuel st (hb.fz _) x y hr
        · exact iha fuel st (hb.fz _) x y hf
  | @fan_aux e acc cs bs u lvl b hk he _ _ hu ih =>
    intro fuel st hb x y hf
    cases fuel with
    | zero => simp [findRedexAux] at hf
    | succ fuel =>
      obtain ⟨m, pt⟩ := e
      simp only at hk he hu ih
      cases b
      · have hpt : pt = .aux1 := by
          have := congrArg Endpoint.port he; simpa [branch, A1] using this
        subst hpt
        simp only [findRedexAux, hk] at hf
        split at hf
        · rename_i hact
          cases hf
          obtain ⟨hpr, -⟩ := hact
          have heq : g.get (P x) = P (g.get (P x)).node := by
            show g.get (P x) = ⟨(g.get (P x)).node, .prin⟩
            rw [← hpr]
          rw [heq] at hu
          exact ⟨heq, _, _, _, _, hu⟩
        · exact ih fuel _ (((hb.fz _).push lvl _ 0 false).note _ _) x y hf
      · have hpt : pt = .aux2 := by
          have := congrArg Endpoint.port he; simpa [branch, A2] using this
        subst hpt
        simp only [findRedexAux, hk] at hf
        split at hf
        · rename_i hact
          cases hf
          obtain ⟨hpr, -⟩ := hact
          have heq : g.get (P x) = P (g.get (P x)).node := by
            show g.get (P x) = ⟨(g.get (P x)).node, .prin⟩
            rw [← hpr]
          rw [heq] at hu
          exact ⟨heq, _, _, _, _, hu⟩
        · exact ih fuel _ (((hb.fz _).push lvl _ 0 true).note _ _) x y hf
  | @fan_prin e acc cs bs u b hk hp _ _ ih =>
    intro fuel st hb x y hf
    cases fuel with
    | zero => simp [findRedexAux] at hf
    | succ fuel =>
      obtain ⟨m, pt⟩ := e
      simp only at hk hp ih; subst hp
      simp only [findRedexAux, hk] at hf
      obtain ⟨h0, h1⟩ := hb
      cases hs : st.s1 with
      | nil =>
        rw [hs] at h1; simp [LStks.push, LStks.all] at h1
      | cons z r =>
        rw [hs] at h1
        simp only [LStks.push, ite_true, LStks.all, List.map_cons, List.cons_append,
          List.cons.injEq] at h1
        simp only [Stks.pop, ite_true, hs] at hf
        rw [h1.1] at hf
        exact ih fuel { s0 := st.s0, s1 := r } ⟨h0, h1.2⟩ x y hf
  | @sel_aux e acc cs bs u b hk hp _ hu ih =>
    intro fuel st hb x y hf
    cases fuel with
    | zero => simp [findRedexAux] at hf
    | succ fuel =>
      obtain ⟨m, pt⟩ := e
      simp only at hk hp hu ih; subst hp
      simp only [findRedexAux, hk] at hf
      split at hf
      · rename_i hact
        cases hf
        obtain ⟨hpr, -⟩ := hact
        have heq : g.get (P x) = P (g.get (P x)).node := by
          show g.get (P x) = ⟨(g.get (P x)).node, .prin⟩
          rw [← hpr]
        rw [heq] at hu
        exact ⟨heq, _, _, _, _, hu⟩
      · exact ih fuel _ ((hb.fz _).push true _ 0 b) x y hf
  | @sel_prin e acc cs bs u b hk hp _ _ ih =>
    intro fuel st hb x y hf
    cases fuel with
    | zero => simp [findRedexAux] at hf
    | succ fuel =>
      obtain ⟨m, pt⟩ := e
      simp only at hk hp ih; subst hp
      simp only [findRedexAux, hk] at hf
      obtain ⟨h0, h1⟩ := hb
      cases hs : st.s1 with
      | nil =>
        rw [hs] at h1; simp [LStks.push, LStks.all] at h1
      | cons z r =>
        rw [hs] at h1
        simp only [LStks.push, ite_true, LStks.all, List.map_cons, List.cons_append,
          List.cons.injEq] at h1
        simp only [Stks.pop, ite_true, hs] at hf
        rw [h1.1] at hf
        simp only [ite_true] at hf
        exact ih fuel { s0 := st.s0, s1 := r } ⟨h0, h1.2⟩ x y hf
  | @wire_prin e acc cs bs u hk hp _ _ =>
    intro fuel st hb x y hf
    cases fuel with
    | zero => simp [findRedexAux] at hf
    | succ fuel =>
      obtain ⟨m, pt⟩ := e
      simp only at hk hp; subst hp
      simp [findRedexAux, hk] at hf
  | @wire_aux e acc cs bs u hk hp _ _ =>
    intro fuel st hb x y hf
    cases fuel with
    | zero => simp [findRedexAux] at hf
    | succ fuel =>
      obtain ⟨m, pt⟩ := e
      simp only at hk hp; subst hp
      simp [findRedexAux, hk] at hf

/-- The partner of a walk-found pair: a `λ`, a depth-1 `Δ¹`, a selector or a wire. -/
theorem RB.walk_partner {y : NodeId} {acc : Label} {cs : LStks} {bs : List (NodeId × LStks)}
    {u : LTerm} (h : RB g orig dp wlab (P y) acc cs bs u) :
    g.kind y = .lam ∨ (g.kind y = .fan true ∧ dp y = true) ∨ (∃ b, g.kind y = .sel b) ∨
      g.kind y = .wire := by
  cases h with
  | lam_prin hk _ _ => exact Or.inl hk
  | lam_var _ hp _ _ => cases hp
  | app _ hp _ _ => cases hp
  | @fan_aux _ _ _ _ _ _ b _ he _ _ _ =>
    cases b <;> simp [branch, P, A1, A2] at he
  | fan_prin hk _ hd _ => exact Or.inr (Or.inl ⟨hk, hd⟩)
  | sel_aux _ hp _ _ => cases hp
  | sel_prin hk _ _ _ => exact Or.inr (Or.inr (Or.inl ⟨_, hk⟩))
  | wire_prin hk _ _ => exact Or.inr (Or.inr (Or.inr hk))
  | wire_aux _ hp _ => cases hp

/-- **The walk never fires a pair whose partner is a `Δ⁰` or an `@`**, while the net reads back
from the root. -/
theorem walk_found_live {acc : Label} {u : LTerm}
    (h : RB g orig dp wlab (g.get (P 0)) acc {} [] u) {fuel : Nat} {x y : NodeId}
    (hf : g.findRedex fuel = some (x, y)) :
    g.get (P x) = P y ∧ (g.kind y = .lam ∨ (g.kind y = .fan true ∧ dp y = true) ∨
      (∃ b, g.kind y = .sel b) ∨ g.kind y = .wire) := by
  obtain ⟨h1, _, _, _, _, h2⟩ := h.walk_live fuel {} ⟨rfl, rfl⟩ x y hf
  exact ⟨h1, h2.walk_partner⟩

end Net
end SL2
end LambdaEval
