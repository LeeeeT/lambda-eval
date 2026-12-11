import LambdaEval.Proofs.SL2.SimBeta0
import LambdaEval.Proofs.SL2.SimAnn
import LambdaEval.Proofs.SL2.SimSelCopy
import LambdaEval.Proofs.SL2.SimRules
import LambdaEval.Proofs.SL2.SimSel

/-!
# Backward Path Maps

Invariants of root-reachable states (`Pristine0`, `huniq`, no vicious circles) transfer across a
rule if every root-reachable state of the new net comes from one of the old net. Away from the
rule's gadget the two nets agree, and so do their moves: `Child.of_agree`. Each rule then only has
to map the path segments through its gadget.
-/

namespace LambdaEval
namespace SL2
namespace Net

open EAL1 (Label LTerm)

/-- At node `e` the new net, its origins and depths agree with the old ones. -/
def AgreeAt (g g' : Net) (orig orig' : NodeId → Nat) (dp dp' : NodeId → Bool) (e : NodeId) : Prop :=
  g'.kind e = g.kind e ∧ orig' e = orig e ∧ dp' e = dp e ∧ ∀ p, g'.get ⟨e, p⟩ = g.get ⟨e, p⟩

theorem AgreeAt.get {g g' : Net} {orig orig' : NodeId → Nat} {dp dp' : NodeId → Bool} {e : NodeId}
    (h : AgreeAt g g' orig orig' dp dp' e) (q : Endpoint) (hq : q.node = e) : g'.get q = g.get q := by
  obtain ⟨n, p⟩ := q; simp only at hq; subst hq; exact h.2.2.2 p

/-- **A move at a node where the nets agree is a move of the old net.** -/
theorem Child.of_agree {g g' : Net} {orig orig' : NodeId → Nat} {dp dp' : NodeId → Bool}
    {s s' : Endpoint × LStks} (h : AgreeAt g g' orig orig' dp dp' s.1.node)
    (hc : Child g' orig' dp' s' s) : Child g orig dp s' s := by
  have hget := h.get
  obtain ⟨hk, ho, hd, -⟩ := h
  cases hc with
  | lam_prin hk1 hp =>
    rw [hget (A2 _) rfl, hd]; exact .lam_prin (hk ▸ hk1) hp
  | app_f hk1 hp =>
    rw [hget (P _) rfl, hd]; exact .app_f (hk ▸ hk1) hp
  | app_a hk1 hp =>
    rw [hget (A2 _) rfl, hd]; exact .app_a (hk ▸ hk1) hp
  | fan_aux hk1 he =>
    rw [hget (P _) rfl, hd, ho]; exact .fan_aux (hk ▸ hk1) he
  | fan_prin hk1 hp =>
    rw [hget (branch _ _) (branch_node _ _), ho]; exact .fan_prin (hk ▸ hk1) hp
  | sel_aux hk1 hp =>
    rw [hget (P _) rfl, hd, ho]; exact .sel_aux (hk ▸ hk1) hp
  | sel_prin hk1 hp =>
    rw [hget (A1 _) rfl, ho]; exact .sel_prin (hk ▸ hk1) hp
  | wire_prin hk1 hp =>
    rw [hget (A1 _) rfl, hd]; exact .wire_prin (hk ▸ hk1) hp
  | wire_aux hk1 hp =>
    rw [hget (P _) rfl, hd]; exact .wire_aux (hk ▸ hk1) hp

/-- **Paths through agreeing nodes are old paths.** If the new net agrees with the old one at every
node a new path from `s₀` visits (before its last state), the path is an old path. -/
theorem Reach.of_agree {g g' : Net} {orig orig' : NodeId → Nat} {dp dp' : NodeId → Bool}
    {s₀ s : Endpoint × LStks}
    (hA : ∀ t, Reach g orig dp s₀ t → AgreeAt g g' orig orig' dp dp' t.1.node)
    (hs : Reach g' orig' dp' s₀ s) : Reach g orig dp s₀ s := by
  unfold Reach at hs
  induction hs using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head s s₁ hc hrest ih => exact ih.child (Child.of_agree (hA _ ih) hc)

/-! ## Rules built by `replace` -/

section Replace

variable {g : Net} {D : List NodeId} {K : List Kind} {I bm : List (Endpoint × Endpoint)}
  {orig orig' : NodeId → Nat} {dp dp' : NodeId → Bool}

/-- **A move of a `replace`d net from an old node** is an old move followed by the boundary map. -/
theorem Child.replace_old {s s' : Endpoint × LStks} (hlt : s.1.node < g.size) (hD : s.1.node ∉ D)
    (ho : orig' s.1.node = orig s.1.node) (hd : dp' s.1.node = dp s.1.node)
    (hc : Child (g.replace D K I bm) orig' dp' s' s) :
    ∃ e₀, Child g orig dp (e₀, s'.2) s ∧ s'.1 = imgB bm e₀ := by
  have hk : (g.replace D K I bm).kind s.1.node = g.kind s.1.node := by
    rw [replace_kind, if_neg hD, if_neg (Nat.not_le.mpr hlt)]
  have hget : ∀ q : Endpoint, q.node = s.1.node → (g.replace D K I bm).get q = imgB bm (g.get q) :=
    fun q hq => replace_get_old (by rw [hq]; exact hlt)
  obtain ⟨e, cs⟩ := s
  simp only at hk hget ho hd ⊢
  cases hc with
  | lam_prin hk1 hp =>
    exact ⟨_, by rw [hd]; exact .lam_prin (hk ▸ hk1) hp, hget (A2 _) rfl⟩
  | app_f hk1 hp =>
    exact ⟨_, by rw [hd]; exact .app_f (hk ▸ hk1) hp, hget (P _) rfl⟩
  | app_a hk1 hp =>
    exact ⟨_, by rw [hd]; exact .app_a (hk ▸ hk1) hp, hget (A2 _) rfl⟩
  | fan_aux hk1 he =>
    exact ⟨_, by rw [hd, ho]; exact .fan_aux (hk ▸ hk1) he, hget (P _) rfl⟩
  | fan_prin hk1 hp =>
    exact ⟨_, by rw [ho]; exact .fan_prin (hk ▸ hk1) hp, hget (branch _ _) (branch_node _ _)⟩
  | sel_aux hk1 hp =>
    exact ⟨_, by rw [hd, ho]; exact .sel_aux (hk ▸ hk1) hp, hget (P _) rfl⟩
  | sel_prin hk1 hp =>
    exact ⟨_, by rw [ho]; exact .sel_prin (hk ▸ hk1) hp, hget (A1 _) rfl⟩
  | wire_prin hk1 hp =>
    exact ⟨_, by rw [hd]; exact .wire_prin (hk ▸ hk1) hp, hget (A1 _) rfl⟩
  | wire_aux hk1 hp =>
    exact ⟨_, by rw [hd]; exact .wire_aux (hk ▸ hk1) hp, hget (P _) rfl⟩

/-- An endpoint the boundary map sends to an old, surviving node is fixed. -/
theorem imgB_old (ok : ReplaceOK g D K I bm) {e₀ : Endpoint} (h : (imgB bm e₀).node < g.size) :
    imgB bm e₀ = e₀ := by
  by_cases hk : e₀ ∈ bm.map Prod.fst
  · obtain ⟨⟨o, m⟩, hm, rfl⟩ := List.mem_map.mp hk
    rw [imgB_of_mem ok.keys_nodup hm] at h ⊢
    exact absurd (ok.vals_new _ hm).1 (Nat.not_le.mpr h)
  · exact imgB_of_not_key hk

theorem imgB_of_node_not_D (ok : ReplaceOK g D K I bm) {e : Endpoint} (h : e.node ∉ D) :
    imgB bm e = e :=
  imgB_of_not_key fun hk => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
    exact h (ok.keys_active p hp).2

theorem Child.kind_ne_dead {g : Net} {orig : NodeId → Nat} {dp : NodeId → Bool}
    {s s' : Endpoint × LStks} (hc : Child g orig dp s' s) : g.kind s.1.node ≠ .dead := by
  cases hc with
  | lam_prin hk => simp [hk]
  | app_f hk => simp [hk]
  | app_a hk => simp [hk]
  | fan_aux hk => simp [hk]
  | fan_prin hk => simp [hk]
  | sel_aux hk => simp [hk]
  | sel_prin hk => simp [hk]
  | wire_prin hk => simp [hk]
  | wire_aux hk => simp [hk]

theorem Child.kind_live {g : Net} {orig : NodeId → Nat} {dp : NodeId → Bool}
    {s s' : Endpoint × LStks} (hc : Child g orig dp s' s) :
    g.kind s.1.node = .lam ∨ g.kind s.1.node = .app ∨ (∃ l, g.kind s.1.node = .fan l) ∨
      (∃ b, g.kind s.1.node = .sel b) ∨ g.kind s.1.node = .wire := by
  cases hc with
  | lam_prin hk => simp [hk]
  | app_f hk => simp [hk]
  | app_a hk => simp [hk]
  | fan_aux hk => simp [hk]
  | fan_prin hk => simp [hk]
  | sel_aux hk => simp [hk]
  | sel_prin hk => simp [hk]
  | wire_prin hk => simp [hk]
  | wire_aux hk => simp [hk]

/-- **Backward map for gadgets of dead ends.** If no new node has a move, every new path from an
old state is an old path followed by the boundary map. -/
theorem Reach.replace_dead (ok : ReplaceOK g D K I bm)
    (hnew : ∀ s s' : Endpoint × LStks, g.size ≤ s.1.node →
      ¬ Child (g.replace D K I bm) orig' dp' s' s)
    (ho : ∀ i, i < g.size → orig' i = orig i) (hd : ∀ i, i < g.size → dp' i = dp i)
    {s₀ s : Endpoint × LStks} (h0D : s₀.1.node ∉ D)
    (hs : Reach (g.replace D K I bm) orig' dp' s₀ s) :
    ∃ e₀, Reach g orig dp s₀ (e₀, s.2) ∧ s.1 = imgB bm e₀ := by
  unfold Reach at hs
  induction hs using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨s₀.1, .refl, (imgB_of_node_not_D ok h0D).symm⟩
  | @head s s₁ hc hrest ih =>
    obtain ⟨e₁, r₁, he₁⟩ := ih
    have hlt : s₁.1.node < g.size := Nat.lt_of_not_le fun h => hnew _ _ h hc
    have hD : s₁.1.node ∉ D := fun h => hc.kind_ne_dead (by rw [replace_kind, if_pos h])
    have he : e₁ = s₁.1 := by rw [he₁]; exact (imgB_old ok (he₁ ▸ hlt)).symm
    obtain ⟨e₀, hc₀, he₀⟩ := Child.replace_old hlt hD (ho _ hlt) (hd _ hlt) hc
    refine ⟨e₀, ?_, he₀⟩
    have r₁' : Reach g orig dp s₀ s₁ := by rw [he] at r₁; exact r₁
    exact r₁'.child hc₀

end Replace

/-- **Backward map for erasure** `ε ⋈ x`: every new path from a surviving state is an old one,
except that a path ending at a new eraser ended at the matching auxiliary port of `x`. -/
theorem Reach.stepErase {g : Net} {orig : NodeId → Nat} {dp dp' : NodeId → Bool} {e x : NodeId}
    (hg : g.WellFormed) (he : g.kind e = .era) (hxl : x < g.size) (hx0 : x ≠ 0)
    (hp : g.PairHyp e x)
    (hd : ∀ i, i < g.size → dp' i = dp i) {s₀ s : Endpoint × LStks}
    (h0 : s₀.1.node ≠ e ∧ s₀.1.node ≠ x)
    (hs : Reach (g.stepErase e x) orig dp' s₀ s) :
    ∃ e₀, Reach g orig dp s₀ (e₀, s.2) ∧ (s.1.node < g.size → s.1 = e₀) := by
  obtain ⟨hel, he0⟩ := nd_of_kind hg he (by simp)
  obtain ⟨hne, hpr, hpr'⟩ := hp
  have hne' := Ne.symm hne
  have h0D : s₀.1.node ∉ [e, x] := by simp [h0.1, h0.2]
  have fin : ∀ {K : List Kind} {bm : List (Endpoint × Endpoint)}, ReplaceOK g [e, x] K [] bm →
      (∀ k ∈ K, k = .era) → Reach (g.replace [e, x] K [] bm) orig dp' s₀ s →
      ∃ e₀, Reach g orig dp s₀ (e₀, s.2) ∧ (s.1.node < g.size → s.1 = e₀) := by
    intro K bm ok hK hs
    have hnew : ∀ s s' : Endpoint × LStks, g.size ≤ s.1.node →
        ¬ Child (g.replace [e, x] K [] bm) orig dp' s' s := by
      intro s s' hle hc
      have hk := hc.kind_ne_dead
      have hnD : s.1.node ∉ [e, x] := fun h => hk (by rw [replace_kind, if_pos h])
      have hmem : K.getD (s.1.node - g.size) .dead = .era ∨
          K.getD (s.1.node - g.size) .dead = .dead := by
        rw [List.getD_eq_getElem?_getD]
        cases h' : K[s.1.node - g.size]? with
        | none => right; rfl
        | some k => left; exact hK k (List.mem_of_getElem? h')
      have hk2 : (g.replace [e, x] K [] bm).kind s.1.node = .era ∨
          (g.replace [e, x] K [] bm).kind s.1.node = .dead := by
        rw [replace_kind, if_neg hnD, if_pos hle]; exact hmem
      rcases hc.kind_live with h1 | h1 | ⟨_, h1⟩ | ⟨_, h1⟩ | h1 <;>
        rcases hk2 with hm | hm <;> rw [hm] at h1 <;> cases h1

    obtain ⟨e₀, r, h⟩ := Reach.replace_dead ok hnew (fun _ _ => rfl) hd h0D hs
    refine ⟨e₀, r, fun hlt => ?_⟩
    rw [h] at hlt ⊢; exact imgB_old ok hlt
  rcases hkx : g.kind x with _ | _ | _ | _ | ⟨_ | _⟩ | ⟨_ | _⟩ | _ | _ <;>
    simp only [Net.stepErase, hkx] at hs
  all_goals first
    | exact fin (by replace_ok) (by simp) hs
    | exact absurd hkx (by simpa using (lt_size_of_kind' hg (i := x)).mt (by omega))
    | exact absurd (hg.root_unique x hkx) hx0

/-! ## Reachable states carry readback derivations -/

section Deriv

variable {g : Net} {orig : NodeId → Nat} {dp : NodeId → Bool} {wlab : Endpoint → Label}

/-- A readback derivation, at some label, binder list and term. -/
def HasRB (g : Net) (orig : NodeId → Nat) (dp : NodeId → Bool) (wlab : Endpoint → Label)
    (s : Endpoint × LStks) : Prop :=
  ∃ acc bs u, RB g orig dp wlab s.1 acc s.2 bs u

theorem branch_eq_iff {i : NodeId} {b c : Bool} : branch i b = branch i c ↔ b = c :=
  ⟨branch_inj, fun h => h ▸ rfl⟩

set_option hygiene false in
/-- Close a conjunct of `RB.inv` whose kind or port contradicts the constructor's (`hk`, `hp`). -/
local macro "inv_close" : tactic => `(tactic| first
  | (intro hk2; intros; rw [hk] at hk2; cases hk2; done)
  | (intro _ hk2; intros; rw [hk] at hk2; cases hk2; done)
  | (intro _ _ hk2; intros; rw [hk] at hk2; cases hk2; done)
  | (intro _ hp2; intros; rw [hp] at hp2; cases hp2; done)
  | (intro _ _ hp2; intros; rw [hp] at hp2; cases hp2; done)
  | (intro _ hp2; rw [hp] at hp2; exact absurd hp2 (branch_port_ne_prin _ _))
  | (intro _ _ _ he2; rw [he2] at hp; exact absurd hp (branch_port_ne_prin _ _)))

/-- Inversion of `RB` by the node kind and port. -/
theorem RB.inv {e : Endpoint} {acc : Label} {cs : LStks} {bs : List (NodeId × LStks)} {u : LTerm}
    (h : RB g orig dp wlab e acc cs bs u) :
    (g.kind e.node = .lam → e.port = .prin →
      HasRB g orig dp wlab (g.get (A2 e.node), cs.fz (dp e.node))) ∧
    (g.kind e.node = .app → e.port = .aux1 →
      HasRB g orig dp wlab (g.get (P e.node), cs.fz (dp e.node)) ∧
      HasRB g orig dp wlab (g.get (A2 e.node), cs.fz (dp e.node))) ∧
    (∀ lvl b, g.kind e.node = .fan lvl → e = branch e.node b →
      HasRB g orig dp wlab (g.get (P e.node),
        (((cs.fz (dp e.node)).push lvl (orig e.node, b)).note (lvl || dp e.node) (orig e.node)))) ∧
    (g.kind e.node = .fan true → e.port = .prin → ∃ cs₁ b, cs = cs₁.push true (orig e.node, b) ∧
      HasRB g orig dp wlab (g.get (branch e.node b), cs₁)) ∧
    (∀ b, g.kind e.node = .sel b → e.port = .aux1 →
      HasRB g orig dp wlab (g.get (P e.node), (cs.fz (dp e.node)).push true (orig e.node, b))) ∧
    (∀ b, g.kind e.node = .sel b → e.port = .prin → ∃ cs₁, cs = cs₁.push true (orig e.node, b) ∧
      HasRB g orig dp wlab (g.get (A1 e.node), cs₁)) ∧
    (g.kind e.node = .wire → e.port = .prin →
      HasRB g orig dp wlab (g.get (A1 e.node), cs.fz (dp e.node))) ∧
    (g.kind e.node = .wire → e.port = .aux1 →
      HasRB g orig dp wlab (g.get (P e.node), cs.fz (dp e.node))) := by
  cases h with
  | lam_prin hk hp hb =>
    refine ⟨fun _ _ => ⟨_, _, _, hb⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> inv_close
  | lam_var hk hp =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> inv_close
  | app hk hp hf ha =>
    refine ⟨?_, fun _ _ => ⟨⟨_, _, _, hf⟩, ⟨_, _, _, ha⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> inv_close
  | @fan_aux _ _ _ _ _ lvl b hk hp _ _ hu =>
    refine ⟨?_, ?_, fun lvl' b' hk' he' => ?c, ?_, ?_, ?_, ?_, ?_⟩
    case c =>
      rw [hk] at hk'; cases hk'
      rw [hp, branch_node] at he'; cases branch_inj he'
      exact ⟨_, _, _, hu⟩
    all_goals inv_close
  | @fan_prin _ _ cs₁ _ _ b hk hp _ hu =>
    refine ⟨?_, ?_, ?_, fun _ _ => ⟨cs₁, b, rfl, _, _, _, hu⟩, ?_, ?_, ?_, ?_⟩ <;> inv_close
  | @sel_aux _ _ _ _ _ b hk hp _ hu =>
    refine ⟨?_, ?_, ?_, ?_, fun b' hk' _ => ?c, ?_, ?_, ?_⟩
    case c => rw [hk] at hk'; cases hk'; exact ⟨_, _, _, hu⟩
    all_goals inv_close
  | @sel_prin _ _ cs₁ _ _ b hk hp _ hu =>
    refine ⟨?_, ?_, ?_, ?_, ?_, fun b' hk' _ => ?c, ?_, ?_⟩
    case c => rw [hk] at hk'; cases hk'; exact ⟨cs₁, rfl, _, _, _, hu⟩
    all_goals inv_close
  | wire_prin hk hp hu =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => ⟨_, _, _, hu⟩, ?_⟩ <;> inv_close
  | wire_aux hk hp hu =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => ⟨_, _, _, hu⟩⟩ <;> inv_close

theorem LStks.push_true_inj {c c' : LStks} {x x' : Ent} (h : c.push true x = c'.push true x') :
    c = c' ∧ x = x' := by
  cases c; cases c'
  simp only [LStks.push, ite_true, LStks.mk.injEq, List.cons.injEq] at h
  exact ⟨by simp [h], h.1.1⟩

/-- **A move from a state with a derivation leads to a state with one.** -/
theorem HasRB.child {s s' : Endpoint × LStks} (h : HasRB g orig dp wlab s)
    (hc : Child g orig dp s' s) : HasRB g orig dp wlab s' := by
  obtain ⟨acc, bs, u, h⟩ := h
  have I := h.inv
  cases hc with
  | lam_prin hk hp => exact I.1 hk hp
  | app_f hk hp => exact (I.2.1 hk hp).1
  | app_a hk hp => exact (I.2.1 hk hp).2
  | fan_aux hk he => exact I.2.2.1 _ _ hk he
  | fan_prin hk hp =>
    obtain ⟨cs₁, b, hcs, hr⟩ := I.2.2.2.1 hk hp
    obtain ⟨h1, h2⟩ := LStks.push_true_inj hcs
    simp only [Prod.mk.injEq] at h2
    rw [h1, h2.2]; exact hr
  | sel_aux hk hp => exact I.2.2.2.2.1 _ hk hp
  | sel_prin hk hp =>
    obtain ⟨cs₁, hcs, hr⟩ := I.2.2.2.2.2.1 _ hk hp
    rw [(LStks.push_true_inj hcs).1]; exact hr
  | wire_prin hk hp => exact I.2.2.2.2.2.2.1 hk hp
  | wire_aux hk hp => exact I.2.2.2.2.2.2.2 hk hp

theorem HasRB.reach {s₀ s : Endpoint × LStks} (h : HasRB g orig dp wlab s₀)
    (hs : Reach g orig dp s₀ s) : HasRB g orig dp wlab s := by
  unfold Reach at hs
  induction hs using Relation.ReflTransGen.head_induction_on with
  | refl => exact h
  | head hc _ ih => exact ih.child hc

end Deriv

/-! ## Gadgets with moves -/

section Gadget

variable {g : Net} {D : List NodeId} {K : List Kind} {I bm : List (Endpoint × Endpoint)}
  {orig orig' : NodeId → Nat} {dp dp' : NodeId → Bool} {wlab : Endpoint → Label}

/-- **Backward map for a `replace` gadget**, given one for the moves from its new nodes: a move of
the new net from a new node `imgB e₁` (where the old net has a derivation at `e₁`) is matched by an
old path from `e₁`. -/
theorem Reach.replace_gadget (ok : ReplaceOK g D K I bm)
    (hnew : ∀ e₁ cs s', g.size ≤ (imgB bm e₁).node → HasRB g orig dp wlab (e₁, cs) →
      Child (g.replace D K I bm) orig' dp' s' (imgB bm e₁, cs) →
      ∃ e₀, Reach g orig dp (e₁, cs) (e₀, s'.2) ∧ s'.1 = imgB bm e₀)
    (ho : ∀ i, i < g.size → orig' i = orig i) (hd : ∀ i, i < g.size → dp' i = dp i)
    {s₀ s : Endpoint × LStks} (h0D : s₀.1.node ∉ D) (h0 : HasRB g orig dp wlab s₀)
    (hs : Reach (g.replace D K I bm) orig' dp' s₀ s) :
    ∃ e₀, Reach g orig dp s₀ (e₀, s.2) ∧ s.1 = imgB bm e₀ := by
  unfold Reach at hs
  induction hs using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨s₀.1, .refl, (imgB_of_node_not_D ok h0D).symm⟩
  | @head s s₁ hc hrest ih =>
    obtain ⟨e₁, r₁, he₁⟩ := ih
    by_cases hlt : s₁.1.node < g.size
    · have hD : s₁.1.node ∉ D := fun h => hc.kind_ne_dead (by rw [replace_kind, if_pos h])
      have he : e₁ = s₁.1 := by rw [he₁]; exact (imgB_old ok (he₁ ▸ hlt)).symm
      obtain ⟨e₀, hc₀, he₀⟩ := Child.replace_old hlt hD (ho _ hlt) (hd _ hlt) hc
      refine ⟨e₀, ?_, he₀⟩
      have r₁' : Reach g orig dp s₀ s₁ := by rw [he] at r₁; exact r₁
      exact r₁'.child hc₀
    · have hc' : Child (g.replace D K I bm) orig' dp' s (imgB bm e₁, s₁.2) := by
        rw [← he₁]; exact hc
      obtain ⟨e₀, r, h⟩ := hnew e₁ s₁.2 s (by rw [← he₁]; exact Nat.le_of_not_lt hlt) (h0.reach r₁) hc'
      exact ⟨e₀, r₁.trans r, h⟩

end Gadget

/-! ## Eliminating a wire -/

section ElimWire

variable {g : Net} {orig : NodeId → Nat} {dp : NodeId → Bool}

/-- **A move of `g.elimWire w`** from a surviving node is a move of `g`, possibly followed by a
crossing of the wire `w` (of ghost depth 1, so the stack is unchanged). -/
theorem Child.elimWire {w : NodeId} (hg : g.WellFormed) (hw : g.kind w = .wire) (hdw : dp w = true)
    {s s' : Endpoint × LStks} (hsw : s.1.node ≠ w) (hc : Child (g.elimWire w) orig dp s' s) :
    Reach g orig dp s s' := by
  have hk : (g.elimWire w).kind s.1.node = g.kind s.1.node := by
    rw [elimWire_kind, if_neg hsw]
  -- the old target of the same port, then possibly the wire
  have key : ∀ (q : Endpoint) (S : LStks), q.node = s.1.node → Child g orig dp (g.get q, S) s →
      Reach g orig dp s ((g.elimWire w).get q, S) := by
    intro q S hq hco
    have hwl := lt_size_of_kind' hg (i := w) (by rw [hw]; simp)
    have hPw : g.Active (P w) := ⟨hwl, by simp [P, hw, Kind.hasPort]⟩
    have hAw : g.Active (A1 w) := ⟨hwl, by simp [A1, hw, Kind.hasPort]⟩
    rw [elimWire_get]
    split
    · exact .single hco
    · split
      · rename_i h1 h2
        -- `q` faced `P w`: cross the wire from its principal port
        have hq' : g.get q = P w := by rw [h2, hg.symm _ hPw]
        have hc1 : Child g orig dp (g.get q, S) s := hco
        rw [hq'] at hc1
        have hc2 : Child g orig dp (g.get (A1 w), (S.fz (dp w))) (P w, S) :=
          Child.wire_prin (e := P w) hw rfl
        rw [hdw, LStks.fz_true] at hc2
        exact (Reach.child (.single hc1) hc2)
      · split
        · rename_i h1 h2 h3
          have hq' : g.get q = A1 w := by rw [h3, hg.symm _ hAw]
          have hc1 : Child g orig dp (g.get q, S) s := hco
          rw [hq'] at hc1
          have hc2 : Child g orig dp (g.get (P w), (S.fz (dp w))) (A1 w, S) :=
            Child.wire_aux (e := A1 w) hw rfl
          rw [hdw, LStks.fz_true] at hc2
          exact (Reach.child (.single hc1) hc2)
        · exact .single hco
  obtain ⟨e, cs⟩ := s
  simp only at hk hsw key ⊢
  cases hc with
  | lam_prin hk1 hp => exact key (A2 _) _ rfl (.lam_prin (hk ▸ hk1) hp)
  | app_f hk1 hp => exact key (P _) _ rfl (.app_f (hk ▸ hk1) hp)
  | app_a hk1 hp => exact key (A2 _) _ rfl (.app_a (hk ▸ hk1) hp)
  | fan_aux hk1 he => exact key (P _) _ rfl (.fan_aux (hk ▸ hk1) he)
  | fan_prin hk1 hp => exact key (branch _ _) _ (branch_node _ _) (.fan_prin (hk ▸ hk1) hp)
  | sel_aux hk1 hp => exact key (P _) _ rfl (.sel_aux (hk ▸ hk1) hp)
  | sel_prin hk1 hp => exact key (A1 _) _ rfl (.sel_prin (hk ▸ hk1) hp)
  | wire_prin hk1 hp => exact key (A1 _) _ rfl (.wire_prin (hk ▸ hk1) hp)
  | wire_aux hk1 hp => exact key (P _) _ rfl (.wire_aux (hk ▸ hk1) hp)

/-- **Paths of `g.elimWire w` are paths of `g`.** -/
theorem Reach.elimWire {w : NodeId} (hg : g.WellFormed) (hw : g.kind w = .wire) (hdw : dp w = true)
    {s₀ s : Endpoint × LStks} (hs : Reach (g.elimWire w) orig dp s₀ s) : Reach g orig dp s₀ s := by
  unfold Reach at hs
  induction hs using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head s s₁ hc hrest ih =>
    have hsw : s₁.1.node ≠ w := fun h => hc.kind_ne_dead (by rw [elimWire_kind, if_pos h])
    exact ih.trans (Child.elimWire hg hw hdw hsw hc)

end ElimWire

theorem RB.kind_ne_dead {g : Net} {orig : NodeId → Nat} {dp : NodeId → Bool} {wlab : Endpoint → Label}
    {e acc cs bs u} (h : RB g orig dp wlab e acc cs bs u) : g.kind e.node ≠ .dead := by
  cases h with
  | lam_prin hk => simp [hk]
  | lam_var hk => simp [hk]
  | app hk => simp [hk]
  | fan_aux hk => simp [hk]
  | fan_prin hk => simp [hk]
  | sel_aux hk => simp [hk]
  | sel_prin hk => simp [hk]
  | wire_prin hk => simp [hk]
  | wire_aux hk => simp [hk]

theorem Child.wire_prin_inv {g : Net} {orig : NodeId → Nat} {dp : NodeId → Bool} {w : NodeId}
    {cs : LStks} {s' : Endpoint × LStks} (hw : g.kind w = .wire) (hc : Child g orig dp s' (P w, cs)) :
    s' = (g.get (A1 w), cs.fz (dp w)) := by
  generalize hS : (P w, cs) = S at hc
  cases hc <;> simp only [Prod.mk.injEq] at hS <;> obtain ⟨rfl, rfl⟩ := hS <;>
    simp_all [P, A1, branch_port_ne_prin]

theorem Child.wire_aux_inv {g : Net} {orig : NodeId → Nat} {dp : NodeId → Bool} {w : NodeId}
    {cs : LStks} {s' : Endpoint × LStks} (hw : g.kind w = .wire) (hc : Child g orig dp s' (A1 w, cs)) :
    s' = (g.get (P w), cs.fz (dp w)) := by
  generalize hS : (A1 w, cs) = S at hc
  cases hc <;> simp only [Prod.mk.injEq] at hS <;> obtain ⟨rfl, rfl⟩ := hS <;>
    simp_all [P, A1, branch_port_ne_prin]

/-! ## Annihilation -/

section AnnBack

variable {g : Net} {orig : NodeId → Nat} {dp : NodeId → Bool} {wlab : Endpoint → Label}
  {f h : NodeId}

/-- Through an annihilating pair, a path that has a derivation comes out at the matching port. -/
theorem AnnCtx.cross (c : AnnCtx g f h) (hdf : dp f = true) {b : Bool} {cs : LStks}
    (hr : HasRB g orig dp wlab (branch f b, cs)) :
    Reach g orig dp (branch f b, cs) (g.get (branch h b), cs) := by
  obtain ⟨hne, hpr, hpr'⟩ := c.pair
  have hc1 := Child.fan_aux (g := g) (orig := orig) (dp := dp) (cs := cs) (e := branch f b)
    (lvl := true) (b := b) (by rw [branch_node]; exact c.hf) (by rw [branch_node])
  simp only [branch_node, hdf, LStks.fz_true, Bool.true_or, LStks.note_true, hpr] at hc1
  have hr2 := hr.child hc1
  obtain ⟨acc, bs, u, hr2⟩ := hr2
  obtain ⟨cs₁, b', hcs, -⟩ := (hr2.inv).2.2.2.1 c.hh rfl
  obtain ⟨h1, h2⟩ := LStks.push_true_inj hcs
  simp only [Prod.mk.injEq] at h2
  obtain ⟨ho, rfl⟩ := h2
  have hc2 : Child g orig dp (g.get (branch h b), cs) (P h, cs.push true (orig h, b)) :=
    Child.fan_prin (e := P h) c.hh rfl
  have ho' : orig f = orig h := ho
  rw [← ho'] at hc2
  exact (Reach.child (.single hc1) hc2)

theorem AnnCtx.symm (c : AnnCtx g f h) : AnnCtx g h f := ⟨c.wf, c.hh, c.hf, c.pair.symm⟩

/-- **Backward map for the two-wire net of an annihilation.** -/
theorem AnnCtx.reach_wires (c : AnnCtx g f h) (hdf : dp f = true) (hdh : dp h = true)
    {dp' : NodeId → Bool} (hd : ∀ i, i < g.size → dp' i = dp i) (hdn : ∀ i, g.size ≤ i → dp' i = true)
    {s₀ s : Endpoint × LStks} (h0f : s₀.1.node ≠ f) (h0h : s₀.1.node ≠ h)
    (h0 : HasRB g orig dp wlab s₀) (hs : Reach (annWires g f h) orig dp' s₀ s) :
    ∃ e₀, Reach g orig dp s₀ (e₀, s.2) ∧ s.1 = imgB (annBM g f h) e₀ := by
  refine Reach.replace_gadget c.ok (fun e₁ cs s' hle hr hc => ?_) (fun _ _ => rfl) hd
    (by simp [h0f, h0h]) h0 hs
  -- `e₁` is a port of the pair
  have hkey : e₁ ∈ (annBM g f h).map Prod.fst := by
    by_contra hn
    rw [imgB_of_not_key hn] at hle
    obtain ⟨_, _, _, hr⟩ := hr
    exact hr.kind_ne_dead (c.wf.dead_above _ hle)
  have hn1 := hdn g.size (le_refl _)
  have hn2 := hdn (g.size + 1) (Nat.le_succ _)
  simp only [annBM, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hkey
  rcases hkey with rfl | rfl | rfl | rfl
  · -- `A1 f`: through the wire to `A1 h`
    have hi := c.img_f false; simp only [branch_false] at hi
    rw [hi] at hc
    have kw : (g.replace [f, h] [.wire, .wire] [] (annBM g f h)).kind g.size = .wire := c.kind_w false
    obtain rfl := Child.wire_prin_inv kw hc
    have gw : (g.replace [f, h] [.wire, .wire] [] (annBM g f h)).get (A1 g.size) =
        imgB (annBM g f h) (g.get (branch h false)) := c.get_wA false
    simp only [gw, hn1, LStks.fz_true]
    exact ⟨_, c.cross (b := false) hdf hr, rfl⟩
  · -- `A1 h`: back through the wire to `A1 f`
    have hi := c.img_h false; simp only [branch_false] at hi
    rw [hi] at hc
    have kw : (g.replace [f, h] [.wire, .wire] [] (annBM g f h)).kind g.size = .wire := c.kind_w false
    obtain rfl := Child.wire_aux_inv kw hc
    have gw : (g.replace [f, h] [.wire, .wire] [] (annBM g f h)).get (P g.size) =
        imgB (annBM g f h) (g.get (branch f false)) := c.get_wP false
    simp only [gw, hn1, LStks.fz_true]
    exact ⟨_, c.symm.cross (b := false) hdh hr, rfl⟩
  · have hi := c.img_f true; simp only [branch_true] at hi
    rw [hi] at hc
    have kw : (g.replace [f, h] [.wire, .wire] [] (annBM g f h)).kind (g.size + 1) = .wire := c.kind_w true
    obtain rfl := Child.wire_prin_inv kw hc
    have gw : (g.replace [f, h] [.wire, .wire] [] (annBM g f h)).get (A1 (g.size + 1)) =
        imgB (annBM g f h) (g.get (branch h true)) := c.get_wA true
    simp only [gw, hn2, LStks.fz_true]
    exact ⟨_, c.cross (b := true) hdf hr, rfl⟩
  · have hi := c.img_h true; simp only [branch_true] at hi
    rw [hi] at hc
    have kw : (g.replace [f, h] [.wire, .wire] [] (annBM g f h)).kind (g.size + 1) = .wire := c.kind_w true
    obtain rfl := Child.wire_aux_inv kw hc
    have gw : (g.replace [f, h] [.wire, .wire] [] (annBM g f h)).get (P (g.size + 1)) =
        imgB (annBM g f h) (g.get (branch f true)) := c.get_wP true
    simp only [gw, hn2, LStks.fz_true]
    exact ⟨_, c.symm.cross (b := true) hdh hr, rfl⟩

/-- **Backward map for annihilation** `Δ¹ ⋈ Δ¹`: from a surviving state with a derivation, every
path of the new net is a path of the old one (its last state mapped back by `imgB`). -/
theorem AnnCtx.reach_step (c : AnnCtx g f h) (hdf : dp f = true) (hdh : dp h = true)
    {dp' : NodeId → Bool} (hd : ∀ i, i < g.size → dp' i = dp i) (hdn : ∀ i, g.size ≤ i → dp' i = true)
    {s₀ s : Endpoint × LStks} (h0f : s₀.1.node ≠ f) (h0h : s₀.1.node ≠ h)
    (h0 : HasRB g orig dp wlab s₀) (hs : Reach (g.stepAnn f h) orig dp' s₀ s) :
    ∃ e₀, Reach g orig dp s₀ (e₀, s.2) ∧ (s.1.node < g.size → s.1 = e₀) := by
  have hg1 := c.wires_wf
  have hk1 : (annWires g f h).kind g.size = .wire := c.kind_w false
  have hk2 : (annWires g f h).kind (g.size + 1) = .wire := c.kind_w true
  have hg2 := elimWire_wf hg1 hk1
  have hk2' : ((annWires g f h).elimWire g.size).kind (g.size + 1) = .wire := by
    rw [elimWire_kind, if_neg (Nat.succ_ne_self _)]; exact hk2
  have r2 : Reach ((annWires g f h).elimWire g.size) orig dp' s₀ s :=
    Reach.elimWire hg2 hk2' (hdn _ (Nat.le_succ _)) hs
  have r1 : Reach (annWires g f h) orig dp' s₀ s := Reach.elimWire hg1 hk1 (hdn _ (le_refl _)) r2
  obtain ⟨e₀, r, he⟩ := c.reach_wires hdf hdh hd hdn h0f h0h h0 r1
  exact ⟨e₀, r, fun hlt => by rw [he] at hlt ⊢; exact imgB_old c.ok hlt⟩

end AnnBack

/-! ## Simulation by a state relation -/

section Sim

variable {g g' : Net} {orig orig' : NodeId → Nat} {dp dp' : NodeId → Bool} {wlab : Endpoint → Label}

/-- **Backward simulation.** A relation from new states to old ones, under which every move of the new
net from a related state (whose old partner has a derivation) is matched by an old path. -/
theorem Reach.sim (R : Endpoint × LStks → Endpoint × LStks → Prop)
    (hstep : ∀ s t s', R s t → HasRB g orig dp wlab t → Child g' orig' dp' s' s →
      ∃ t', Reach g orig dp t t' ∧ R s' t')
    {s₀ t₀ s : Endpoint × LStks} (hR0 : R s₀ t₀) (h0 : HasRB g orig dp wlab t₀)
    (hs : Reach g' orig' dp' s₀ s) : ∃ t, Reach g orig dp t₀ t ∧ R s t := by
  unfold Reach at hs
  induction hs using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨t₀, .refl, hR0⟩
  | @head s s₁ hc hrest ih =>
    obtain ⟨t₁, r₁, hR₁⟩ := ih
    obtain ⟨t, r, hR⟩ := hstep s₁ t₁ s hR₁ (h0.reach r₁) hc
    exact ⟨t, r₁.trans r, hR⟩

/-- All moves out of a state, by the kind of its node. -/
theorem Child.out {e : Endpoint} {cs : LStks} {s' : Endpoint × LStks} (hc : Child g orig dp s' (e, cs)) :
    (g.kind e.node = .lam ∧ e.port = .prin ∧ s' = (g.get (A2 e.node), cs.fz (dp e.node))) ∨
    (g.kind e.node = .app ∧ e.port = .aux1 ∧ (s' = (g.get (P e.node), cs.fz (dp e.node)) ∨
      s' = (g.get (A2 e.node), cs.fz (dp e.node)))) ∨
    (∃ lvl b, g.kind e.node = .fan lvl ∧ e = branch e.node b ∧ s' = (g.get (P e.node),
      (((cs.fz (dp e.node)).push lvl (orig e.node, b)).note (lvl || dp e.node) (orig e.node)))) ∨
    (∃ cs₁ b, g.kind e.node = .fan true ∧ e.port = .prin ∧ cs = cs₁.push true (orig e.node, b) ∧
      s' = (g.get (branch e.node b), cs₁)) ∨
    (∃ b, g.kind e.node = .sel b ∧ e.port = .aux1 ∧
      s' = (g.get (P e.node), (cs.fz (dp e.node)).push true (orig e.node, b))) ∨
    (∃ cs₁ b, g.kind e.node = .sel b ∧ e.port = .prin ∧ cs = cs₁.push true (orig e.node, b) ∧
      s' = (g.get (A1 e.node), cs₁)) ∨
    (g.kind e.node = .wire ∧ e.port = .prin ∧ s' = (g.get (A1 e.node), cs.fz (dp e.node))) ∨
    (g.kind e.node = .wire ∧ e.port = .aux1 ∧ s' = (g.get (P e.node), cs.fz (dp e.node))) := by
  generalize hS : (e, cs) = S at hc
  cases hc with
  | lam_prin hk hp => cases hS; exact .inl ⟨hk, hp, rfl⟩
  | app_f hk hp => cases hS; exact .inr (.inl ⟨hk, hp, .inl rfl⟩)
  | app_a hk hp => cases hS; exact .inr (.inl ⟨hk, hp, .inr rfl⟩)
  | fan_aux hk he => cases hS; exact .inr (.inr (.inl ⟨_, _, hk, he, rfl⟩))
  | fan_prin hk hp => cases hS; exact .inr (.inr (.inr (.inl ⟨_, _, hk, hp, rfl, rfl⟩)))
  | sel_aux hk hp => cases hS; exact .inr (.inr (.inr (.inr (.inl ⟨_, hk, hp, rfl⟩))))
  | sel_prin hk hp => cases hS; exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, hk, hp, rfl, rfl⟩)))))
  | wire_prin hk hp => cases hS; exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hk, hp, rfl⟩))))))
  | wire_aux hk hp => cases hS; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨hk, hp, rfl⟩))))))

end Sim

section Inv

variable {g : Net} {orig : NodeId → Nat} {dp : NodeId → Bool}
variable {e : Endpoint} {cs : LStks} {s' : Endpoint × LStks}

theorem Child.at_lam (hk : g.kind e.node = .lam) (hc : Child g orig dp s' (e, cs)) :
    e.port = .prin ∧ s' = (g.get (A2 e.node), cs.fz (dp e.node)) := by
  rcases hc.out with h | h | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩ | h | h
  · exact ⟨h.2.1, h.2.2⟩
  all_goals first | (rw [hk] at h; cases h.1; done) | (rw [hk] at h; cases h; done)

theorem Child.at_app (hk : g.kind e.node = .app) (hc : Child g orig dp s' (e, cs)) :
    e.port = .aux1 ∧ (s' = (g.get (P e.node), cs.fz (dp e.node)) ∨
      s' = (g.get (A2 e.node), cs.fz (dp e.node))) := by
  rcases hc.out with h | h | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩ | h | h
  · rw [hk] at h; cases h.1
  · exact ⟨h.2.1, h.2.2⟩
  all_goals first | (rw [hk] at h; cases h.1; done) | (rw [hk] at h; cases h; done)

theorem Child.at_fan_aux {lvl b : Bool} (hk : g.kind e.node = .fan lvl) (he : e = branch e.node b)
    (hc : Child g orig dp s' (e, cs)) :
    s' = (g.get (P e.node),
      (((cs.fz (dp e.node)).push lvl (orig e.node, b)).note (lvl || dp e.node) (orig e.node))) := by
  rcases hc.out with h | h | ⟨lvl', b', h, he', rfl⟩ | ⟨_, _, _, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩ | h | h
  · rw [hk] at h; cases h.1
  · rw [hk] at h; cases h.1
  · rw [hk] at h; cases h
    rw [he'] at he; rw [branch_node] at he; cases branch_inj he; rfl
  · rw [he] at h; exact absurd h (branch_port_ne_prin _ _)
  all_goals first | (rw [hk] at h; cases h.1; done) | (rw [hk] at h; cases h; done)

theorem Child.at_fan_prin (hk : g.kind e.node = .fan true) (hp : e.port = .prin)
    (hc : Child g orig dp s' (e, cs)) :
    ∃ cs₁ b, cs = cs₁.push true (orig e.node, b) ∧ s' = (g.get (branch e.node b), cs₁) := by
  rcases hc.out with h | h | ⟨lvl', b', h, he', rfl⟩ | ⟨cs₁, b, _, _, h1, h2⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩ | h | h
  · rw [hk] at h; cases h.1
  · rw [hk] at h; cases h.1
  · rw [he'] at hp; exact absurd hp (branch_port_ne_prin _ _)
  · exact ⟨cs₁, b, h1, h2⟩
  all_goals first | (rw [hk] at h; cases h.1; done) | (rw [hk] at h; cases h; done)

theorem Child.at_sel_aux {b : Bool} (hk : g.kind e.node = .sel b) (hp : e.port = .aux1)
    (hc : Child g orig dp s' (e, cs)) :
    s' = (g.get (P e.node), (cs.fz (dp e.node)).push true (orig e.node, b)) := by
  rcases hc.out with h | h | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨b', h, -, rfl⟩ | ⟨_, _, _, h, _⟩ | h | h
  · rw [hk] at h; cases h.1
  · rw [hk] at h; cases h.1
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h; rfl
  · rw [hp] at h; cases h
  all_goals first | (rw [hk] at h; cases h.1; done) | (rw [hk] at h; cases h; done)

theorem Child.at_sel_prin {b : Bool} (hk : g.kind e.node = .sel b) (hp : e.port = .prin)
    (hc : Child g orig dp s' (e, cs)) :
    ∃ cs₁, cs = cs₁.push true (orig e.node, b) ∧ s' = (g.get (A1 e.node), cs₁) := by
  rcases hc.out with h | h | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨cs₁, b', h, -, h1, h2⟩ | h | h
  · rw [hk] at h; cases h.1
  · rw [hk] at h; cases h.1
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h
  · rw [hp] at h; cases h
  · rw [hk] at h; cases h; exact ⟨cs₁, h1, h2⟩
  all_goals first | (rw [hk] at h; cases h.1; done) | (rw [hk] at h; cases h; done)

theorem Child.at_dead (hk : g.kind e.node = .dead) (hc : Child g orig dp s' (e, cs)) : False :=
  hc.kind_ne_dead hk

theorem Child.at_fan0_prin (hk : g.kind e.node = .fan false) (hp : e.port = .prin)
    (hc : Child g orig dp s' (e, cs)) : False := by
  rcases hc.out with h | h | ⟨_, _, _, he, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩ | h | h
  · rw [hk] at h; cases h.1
  · rw [hk] at h; cases h.1
  · rw [he] at hp; exact branch_port_ne_prin _ _ hp
  · rw [hk] at h; cases h
  all_goals first | (rw [hk] at h; cases h.1; done) | (rw [hk] at h; cases h; done)

end Inv

/-! ## Copy `Δ¹ ⋈ λ` / `Δ¹ ⋈ @` -/

section CopyBack

variable {g : Net} {orig : NodeId → Nat} {dp : NodeId → Bool} {wlab : Endpoint → Label}
  {f x : NodeId} {k : Kind}

structure CpCtx (g : Net) (f x : NodeId) (k : Kind) : Prop where
  wf : g.WellFormed
  hf : g.kind f = .fan true
  hx : g.kind x = k
  hk : k = .lam ∨ k = .app
  pair : g.PairHyp f x

/-- New states of a copy and the old states they stand for. `m` is where the old path stands just
after crossing `f` into `x` (`P x` for a λ, `x.aux1` for an `@`). -/
inductive CpR (g : Net) (o : Nat) (f x : NodeId) (m : Endpoint) :
    Endpoint × LStks → Endpoint × LStks → Prop
  | img {e S} : CpR g o f x m (imgB (cpBM g f x) e, S) (e, S)
  | mid {b S} : CpR g o f x m (branch (g.size + 3) b, S) (m, S.push true (o, b))
  | var {b S} : CpR g o f x m (A1 (cpN g b), S) (A1 x, S.push true (o, b))
  | body {b S} : CpR g o f x m (A2 (cpN g b), S) (A2 x, S.push true (o, b))

theorem HasRB.kind_ne_dead {s : Endpoint × LStks} (h : HasRB g orig dp wlab s) :
    g.kind s.1.node ≠ .dead := by
  obtain ⟨_, _, _, h⟩ := h; exact h.kind_ne_dead

namespace CpCtx

variable (C : CpCtx g f x k)
include C

theorem f_lt : f < g.size := (nd_of_kind C.wf C.hf (by simp)).1
theorem x_lt : x < g.size := (nd_of_kind C.wf C.hx (by rcases C.hk with rfl | rfl <;> simp)).1

theorem ok : ReplaceOK g [f, x] [k, k, .fan true, .fan true] (cpI g) (cpBM g f x) :=
  copy_ok' C.wf C.hf C.hx C.hk C.pair.pu C.pair.ne

theorem hD : ∀ d ∈ [f, x], d < g.size := by simp [C.f_lt, C.x_lt]

theorem kind_n (i : Bool) : (cpNet g f x k).kind (cpN g i) = k := by
  unfold cpNet cpN; rw [replace_kind_new C.hD]; cases i <;> rfl

theorem kind_v : (cpNet g f x k).kind (g.size + 2) = .fan true := by
  unfold cpNet; rw [replace_kind_new C.hD]; rfl

theorem kind_w : (cpNet g f x k).kind (g.size + 3) = .fan true := by
  unfold cpNet; rw [replace_kind_new C.hD]; rfl

theorem kind_D {i : NodeId} (hi : i = f ∨ i = x) : (cpNet g f x k).kind i = .dead := by
  unfold cpNet; rw [replace_kind, if_pos (by rcases hi with rfl | rfl <;> simp)]

theorem get_nP (i : Bool) :
    (cpNet g f x k).get (P (cpN g i)) = imgB (cpBM g f x) (g.get (branch f i)) := by
  unfold cpNet
  exact replace_get_bm (by simp [P, cpN]) (by cases i <;> simp [lookupI, cpI, cpN, bi, A1, A2, P])
    (by cases i <;> simp [revB, cpBM, cpN, bi, branch, A1, A2, P])

theorem get_nA2 (i : Bool) : (cpNet g f x k).get (A2 (cpN g i)) = branch (g.size + 3) i := by
  unfold cpNet
  rw [replace_get_internal (m := branch (g.size + 3) i) (by simp [A2, cpN])]
  cases i <;> simp [lookupI, cpI, cpN, bi, A1, A2, branch]

theorem get_vB (b : Bool) : (cpNet g f x k).get (branch (g.size + 2) b) = A1 (cpN g b) := by
  unfold cpNet
  rw [replace_get_internal (m := A1 (cpN g b)) (by cases b <;> simp [A1, A2, branch])]
  cases b <;> simp [lookupI, cpI, cpN, bi, A1, A2, branch]

theorem get_wB (b : Bool) : (cpNet g f x k).get (branch (g.size + 3) b) = A2 (cpN g b) := by
  unfold cpNet
  rw [replace_get_internal (m := A2 (cpN g b)) (by cases b <;> simp [A1, A2, branch])]
  cases b <;> simp [lookupI, cpI, cpN, bi, A1, A2, branch]

theorem get_wP : (cpNet g f x k).get (P (g.size + 3)) = imgB (cpBM g f x) (g.get (A2 x)) := by
  unfold cpNet
  exact replace_get_bm (by simp [P]) (by simp [lookupI, cpI, A1, A2, P])
    (by simp [revB, cpBM, A1, A2, P])

theorem img_branch (i : Bool) : imgB (cpBM g f x) (branch f i) = P (cpN g i) := by
  cases i <;> exact imgB_of_mem C.ok.keys_nodup (by simp [cpBM, branch, cpN, bi])

theorem img_A1x : imgB (cpBM g f x) (A1 x) = P (g.size + 2) :=
  imgB_of_mem C.ok.keys_nodup (by simp [cpBM])

theorem img_A2x : imgB (cpBM g f x) (A2 x) = P (g.size + 3) :=
  imgB_of_mem C.ok.keys_nodup (by simp [cpBM])

theorem img_P {i : NodeId} : imgB (cpBM g f x) (P i) = P i :=
  imgB_of_not_key (by simp [cpBM, P, A1, A2])

/-- **One move of the copied net**, matched by an old path. -/
theorem step (hdf : dp f = true) (hdx : dp x = true) {dp' : NodeId → Bool}
    (hd : ∀ i, i < g.size → dp' i = dp i) (hdn : ∀ i, g.size ≤ i → dp' i = true)
    {m : Endpoint} (hm : (k = .lam ∧ m = P x) ∨ (k = .app ∧ m = A1 x))
    {s t s' : Endpoint × LStks} (hR : CpR g (orig f) f x m s t) (ht : HasRB g orig dp wlab t)
    (hc : Child (cpNet g f x k) (origCp g orig f) dp' s' s) :
    ∃ t', Reach g orig dp t t' ∧ CpR g (orig f) f x m s' t' := by
  have hn : ∀ b, dp' (cpN g b) = true := fun b => hdn _ (by unfold cpN; exact Nat.le_add_right _ _)
  have hw : dp' (g.size + 3) = true := hdn _ (Nat.le_add_right _ _)
  have ov : origCp g orig f (g.size + 2) = orig f := by unfold origCp; simp
  have ow : origCp g orig f (g.size + 3) = orig f := by unfold origCp; simp
  have hpu := C.pair.pu
  have hpv := C.pair.pv
  cases hR with
  | @img e S =>
    by_cases hD : e.node = f ∨ e.node = x
    · rcases fan_port_cases e with hp | ⟨b, hb⟩
      · -- a principal port of the pair: dead in the new net
        have : e = P e.node := by cases e; simp_all [P]
        rw [this, C.img_P] at hc
        exact absurd (C.kind_D hD) hc.kind_ne_dead
      rcases hD with hef | hex
      · -- `f.aux_b`: now the principal port of copy `b`
        have he : e = branch f b := by rw [hef] at hb; exact hb
        subst he
        rw [C.img_branch] at hc
        rcases C.hk with rfl | rfl
        · obtain ⟨-, rfl⟩ := Child.at_lam (C.kind_n b) hc
          have hm' : m = P x := by rcases hm with h | h; exact h.2; cases h.1
          subst hm'
          refine ⟨(P x, S.push true (orig f, b)), .single ?_, ?_⟩
          · have := Child.fan_aux (g := g) (orig := orig) (dp := dp) (cs := S) (e := branch f b)
              (lvl := true) (b := b) (by rw [branch_node]; exact C.hf) (by rw [branch_node])
            simpa [branch_node, hdf, hpu] using this
          · simp only [P, C.get_nA2, hn, LStks.fz_true]; exact .mid
        · exact absurd (Child.at_app (C.kind_n b) hc).1 (by simp [P])
      · -- `x.aux_b`: now the principal port of a copier
        have he : e = branch x b := by rw [hex] at hb; exact hb
        subst he
        cases b
        · rw [branch_false, C.img_A1x] at hc
          obtain ⟨S₁, b', rfl, rfl⟩ := Child.at_fan_prin C.kind_v rfl hc
          simp only [P, ov, C.get_vB]
          exact ⟨_, .refl, .var⟩
        · rw [branch_true, C.img_A2x] at hc
          obtain ⟨S₁, b', rfl, rfl⟩ := Child.at_fan_prin C.kind_w rfl hc
          simp only [P, ow, C.get_wB]
          exact ⟨_, .refl, .body⟩
    · simp only [not_or] at hD
      have hi : imgB (cpBM g f x) e = e := imgB_of_node_not_D C.ok (by simp [hD.1, hD.2])
      rw [hi] at hc
      have hlt : e.node < g.size := by
        by_contra hge
        exact ht.kind_ne_dead (C.wf.dead_above _ (Nat.le_of_not_lt hge))
      have ho : origCp g orig f e.node = orig e.node := by
        unfold origCp
        rw [if_neg]
        rintro (h | h) <;> rw [h] at hlt <;> exact absurd hlt (Nat.not_lt.mpr (Nat.le_add_right _ _))
      obtain ⟨e₀, hc₀, he₀⟩ := Child.replace_old (D := [f, x]) hlt (by simp [hD.1, hD.2]) ho
        (hd _ hlt) hc
      obtain ⟨s1, s2⟩ := s'
      simp only at he₀; subst he₀
      exact ⟨_, .single hc₀, .img⟩
  | @mid b S =>
    rw [Child.at_fan_aux (b := b) (by rw [branch_node]; exact C.kind_w) (by rw [branch_node]) hc]
    simp only [branch_node, hw, ow, LStks.fz_true, Bool.true_or, LStks.note_true, C.get_wP]
    refine ⟨_, .single ?_, .img⟩
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := Child.lam_prin (g := g) (orig := orig) (dp := dp) (e := P x)
        (cs := S.push true (orig f, b)) C.hx rfl
      simpa [P, hdx] using this
    · have := Child.app_a (g := g) (orig := orig) (dp := dp) (e := A1 x)
        (cs := S.push true (orig f, b)) C.hx rfl
      simpa [A1, hdx] using this
  | @var b S =>
    rcases C.hk with rfl | rfl
    · exact absurd (Child.at_lam (C.kind_n b) hc).1 (by simp [A1])
    · have hm' : m = A1 x := by rcases hm with h | h; cases h.1; exact h.2
      subst hm'
      rcases (Child.at_app (C.kind_n b) hc).2 with rfl | rfl
      · simp only [A1, C.get_nP, hn, LStks.fz_true]
        refine ⟨_, ?_, .img⟩
        have h1 := Child.app_f (g := g) (orig := orig) (dp := dp) (e := A1 x)
          (cs := S.push true (orig f, b)) C.hx rfl
        have h2 := Child.fan_prin (g := g) (orig := orig) (dp := dp) (e := P f) (cs := S) (b := b)
          C.hf rfl
        simp only [A1, P, hdx, LStks.fz_true] at h1
        rw [show g.get ⟨x, .prin⟩ = P f from hpv] at h1
        exact Reach.child (.single h1) h2
      · simp only [A1, C.get_nA2, hn, LStks.fz_true]
        exact ⟨_, .refl, .mid⟩
  | @body b S =>
    rcases C.hk with rfl | rfl
    · exact absurd (Child.at_lam (C.kind_n b) hc).1 (by simp [A2])
    · exact absurd (Child.at_app (C.kind_n b) hc).1 (by simp [A2])

/-- **Backward map for a copy** `Δ¹ ⋈ λ` / `Δ¹ ⋈ @`. -/
theorem reach (hdf : dp f = true) (hdx : dp x = true) {dp' : NodeId → Bool}
    (hd : ∀ i, i < g.size → dp' i = dp i) (hdn : ∀ i, g.size ≤ i → dp' i = true)
    {m : Endpoint} (hm : (k = .lam ∧ m = P x) ∨ (k = .app ∧ m = A1 x))
    {s₀ s : Endpoint × LStks} (h0f : s₀.1.node ≠ f) (h0x : s₀.1.node ≠ x)
    (h0 : HasRB g orig dp wlab s₀) (hs : Reach (cpNet g f x k) (origCp g orig f) dp' s₀ s) :
    ∃ t, Reach g orig dp s₀ t ∧ CpR g (orig f) f x m s t := by
  refine Reach.sim _ (fun s t s' hR ht hc => C.step hdf hdx hd hdn hm hR ht hc) ?_ h0 hs
  have := CpR.img (g := g) (o := orig f) (f := f) (x := x) (m := m) (e := s₀.1) (S := s₀.2)
  rwa [imgB_of_node_not_D C.ok (by simp [h0f, h0x])] at this

end CpCtx

end CopyBack

/-! ## Selector copy `S_b ⋈ λ` / `S_b ⋈ @` -/

section SelCopyBack

variable {g : Net} {orig : NodeId → Nat} {dp : NodeId → Bool} {wlab : Endpoint → Label}
  {s x : NodeId} {b : Bool} {k : Kind}

/-- New states of a selector copy and the old states they stand for. -/
inductive SxR (g : Net) (o : Nat) (b : Bool) (s x : NodeId) (m : Endpoint) :
    Endpoint × LStks → Endpoint × LStks → Prop
  | img {e S} : SxR g o b s x m (imgB (scpBM g s x) e, S) (e, S)
  | mid {S} : SxR g o b s x m (A1 (g.size + 2), S) (m, S.push true (o, b))
  | var {S} : SxR g o b s x m (A1 g.size, S) (A1 x, S.push true (o, b))
  | body {S} : SxR g o b s x m (A2 g.size, S) (A2 x, S.push true (o, b))

namespace SXCtx

variable (C : SXCtx g s x b k)
include C

theorem kind_D' {i : NodeId} (hi : i = s ∨ i = x) : (scpNet g s x k b).kind i = .dead := by
  unfold scpNet; rw [replace_kind, if_pos (by rcases hi with rfl | rfl <;> simp)]

theorem get_wA : (scpNet g s x k b).get (A1 (g.size + 2)) = A2 g.size := by
  unfold scpNet
  rw [replace_get_internal (m := A2 g.size) (by simp [A1])]
  simp [lookupI, scpI, A1, A2]

theorem img_A2x : imgB (scpBM g s x) (A2 x) = P (g.size + 2) :=
  imgB_of_mem C.ok.keys_nodup (by simp [scpBM])

theorem img_nonkey {e : Endpoint} (h : e ≠ A1 s ∧ e ≠ A1 x ∧ e ≠ A2 x) : imgB (scpBM g s x) e = e :=
  imgB_of_not_key (by simp [scpBM]; exact h)

/-- **One move of the net after a selector copy**, matched by an old path. -/
theorem back_step (hds : k = .lam → dp s = true) (hdx : dp x = true) {dp' : NodeId → Bool}
    (hd : ∀ i, i < g.size → dp' i = dp i) (hdn : ∀ i, g.size ≤ i → dp' i = true)
    {m : Endpoint} (hm : (k = .lam ∧ m = P x) ∨ (k = .app ∧ m = A1 x))
    {u t u' : Endpoint × LStks} (hR : SxR g (orig s) b s x m u t) (ht : HasRB g orig dp wlab t)
    (hc : Child (scpNet g s x k b) (origSCp g orig s) dp' u' u) :
    ∃ t', Reach g orig dp t t' ∧ SxR g (orig s) b s x m u' t' := by
  have hn : dp' g.size = true := hdn _ (le_refl _)
  have hw : dp' (g.size + 2) = true := hdn _ (Nat.le_add_right _ _)
  have hpu := C.pair.pu
  have hpv := C.pair.pv
  cases hR with
  | @img e S =>
    by_cases hD : e.node = s ∨ e.node = x
    · obtain ⟨i, p⟩ := e
      simp only at hD
      rcases hD with rfl | rfl <;> rcases p with _ | _ | _
      · rw [show (⟨i, .prin⟩ : Endpoint) = P i from rfl, C.img_nonkey (by simp [P, A1, A2])] at hc
        exact (hc.at_dead (C.kind_D' (.inl rfl))).elim
      · -- `s.aux1`: now the principal port of the copy
        rw [show (⟨i, .aux1⟩ : Endpoint) = A1 i from rfl, C.img_A1s] at hc
        rcases C.hk with rfl | rfl
        · obtain ⟨-, rfl⟩ := Child.at_lam C.kind_n hc
          have hm' : m = P x := by rcases hm with h | h; exact h.2; cases h.1
          subst hm'
          refine ⟨(P x, S.push true (orig i, b)), .single ?_, ?_⟩
          · have := Child.sel_aux (g := g) (orig := orig) (dp := dp) (cs := S) (e := A1 i)
              (b := b) C.hs rfl
            simpa [A1, hds rfl, hpu] using this
          · simp only [P, C.get_nA2, hn, LStks.fz_true]; exact .mid
        · exact absurd (Child.at_app C.kind_n hc).1 (by simp [P])
      · rw [C.img_nonkey (by simp [A1, A2, C.pair.ne])] at hc
        exact (hc.at_dead (C.kind_D' (.inl rfl))).elim
      · rw [show (⟨i, .prin⟩ : Endpoint) = P i from rfl, C.img_nonkey (by simp [P, A1, A2])] at hc
        exact (hc.at_dead (C.kind_D' (.inr rfl))).elim
      · rw [show (⟨i, .aux1⟩ : Endpoint) = A1 i from rfl, C.img_A1x] at hc
        obtain ⟨S₁, rfl, rfl⟩ := Child.at_sel_prin C.kind_v rfl hc
        simp only [P, C.orig_v]
        rw [C.get_vA]
        exact ⟨_, .refl, .var⟩
      · rw [show (⟨i, .aux2⟩ : Endpoint) = A2 i from rfl, C.img_A2x] at hc
        obtain ⟨S₁, rfl, rfl⟩ := Child.at_sel_prin C.kind_w rfl hc
        simp only [P, C.orig_w]
        rw [C.get_wA]
        exact ⟨_, .refl, .body⟩
    · simp only [not_or] at hD
      have hi : imgB (scpBM g s x) e = e := imgB_of_node_not_D C.ok (by simp [hD.1, hD.2])
      rw [hi] at hc
      have hlt : e.node < g.size := by
        by_contra hge
        exact ht.kind_ne_dead (C.wf.dead_above _ (Nat.le_of_not_lt hge))
      obtain ⟨e₀, hc₀, he₀⟩ := Child.replace_old (D := [s, x]) hlt (by simp [hD.1, hD.2])
        (C.orig_old hlt) (hd _ hlt) hc
      obtain ⟨s1, s2⟩ := u'
      simp only at he₀; subst he₀
      exact ⟨_, .single hc₀, .img⟩
  | @mid S =>
    rw [Child.at_sel_aux C.kind_w rfl hc]
    simp only [A1, hw, C.orig_w, LStks.fz_true, C.get_wP]
    refine ⟨_, .single ?_, .img⟩
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := Child.lam_prin (g := g) (orig := orig) (dp := dp) (e := P x)
        (cs := S.push true (orig s, b)) C.hx rfl
      simpa [P, hdx] using this
    · have := Child.app_a (g := g) (orig := orig) (dp := dp) (e := A1 x)
        (cs := S.push true (orig s, b)) C.hx rfl
      simpa [A1, hdx] using this
  | @var S =>
    rcases C.hk with rfl | rfl
    · exact absurd (Child.at_lam C.kind_n hc).1 (by simp [A1])
    · have hm' : m = A1 x := by rcases hm with h | h; cases h.1; exact h.2
      subst hm'
      rcases (Child.at_app C.kind_n hc).2 with rfl | rfl
      · simp only [A1, C.get_nP, hn, LStks.fz_true]
        refine ⟨_, ?_, .img⟩
        have h1 := Child.app_f (g := g) (orig := orig) (dp := dp) (e := A1 x)
          (cs := S.push true (orig s, b)) C.hx rfl
        have h2 := Child.sel_prin (g := g) (orig := orig) (dp := dp) (e := P s) (cs := S) (b := b)
          C.hs rfl
        simp only [A1, P, hdx, LStks.fz_true] at h1
        rw [show g.get ⟨x, .prin⟩ = P s from hpv] at h1
        exact Reach.child (.single h1) h2
      · simp only [A1, C.get_nA2, hn, LStks.fz_true]
        exact ⟨_, .refl, .mid⟩
  | @body S =>
    rcases C.hk with rfl | rfl
    · exact absurd (Child.at_lam C.kind_n hc).1 (by simp [A2])
    · exact absurd (Child.at_app C.kind_n hc).1 (by simp [A2])

/-- **Backward map for a selector copy.** -/
theorem back_reach (hds : k = .lam → dp s = true) (hdx : dp x = true) {dp' : NodeId → Bool}
    (hd : ∀ i, i < g.size → dp' i = dp i) (hdn : ∀ i, g.size ≤ i → dp' i = true)
    {m : Endpoint} (hm : (k = .lam ∧ m = P x) ∨ (k = .app ∧ m = A1 x))
    {s₀ u : Endpoint × LStks} (h0s : s₀.1.node ≠ s) (h0x : s₀.1.node ≠ x)
    (h0 : HasRB g orig dp wlab s₀) (hs : Reach (scpNet g s x k b) (origSCp g orig s) dp' s₀ u) :
    ∃ t, Reach g orig dp s₀ t ∧ SxR g (orig s) b s x m u t := by
  refine Reach.sim _ (fun u t u' hR ht hc => C.back_step hds hdx hd hdn hm hR ht hc) ?_ h0 hs
  have := SxR.img (g := g) (o := orig s) (b := b) (s := s) (x := x) (m := m) (e := s₀.1) (S := s₀.2)
  rwa [imgB_of_node_not_D C.ok (by simp [h0s, h0x])] at this

end SXCtx

end SelCopyBack

/-! ## Selector–`Δ⁰` commutation `S_b ⋈ Δ⁰` -/

section SelCommBack

variable {g : Net} {orig : NodeId → Nat} {dp : NodeId → Bool} {wlab : Endpoint → Label}
  {s f : NodeId} {b : Bool}

theorem LStks.push_false (cs : LStks) (y : Ent) : cs.push false y = cs := rfl

theorem LStks.frozen_ne_push {cs cs₁ : LStks} {c : Bool} {o : Nat} {y : Ent} :
    (cs.freeze.note c o) ≠ cs₁.push true y := by
  intro h
  have := congrArg LStks.s1 h
  unfold LStks.freeze LStks.note LStks.push at this
  split at this <;> simp at this

/-- New states after `S_b ⋈ Δ⁰` and the old states they stand for. -/
inductive ScR (g : Net) (o : Nat) (b : Bool) (s f : NodeId) :
    Endpoint × LStks → Endpoint × LStks → Prop
  | img {e S} : ScR g o b s f (imgB (scBM g s f) e, S) (e, S)
  | br {c S} : ScR g o b s f (branch g.size c, S) (branch f c, S.push true (o, b))

namespace SCCtx

variable (C : SCCtx g s f b)
include C

theorem kind_D' {i : NodeId} (hi : i = s ∨ i = f) : (g.stepSelComm s f b).kind i = .dead := by
  rw [stepSelComm_eq, replace_kind, if_pos (by rcases hi with rfl | rfl <;> simp)]

theorem img_A1s : imgB (scBM g s f) (A1 s) = P g.size :=
  imgB_of_mem C.keys_nd (by simp [scBM])

theorem img_nonkey {e : Endpoint} (h : e ≠ A1 s ∧ e ≠ A1 f ∧ e ≠ A2 f) : imgB (scBM g s f) e = e :=
  imgB_of_not_key (by simp [scBM]; exact h)

/-- **One move after `S_b ⋈ Δ⁰`**, matched by an old path. A path entering `s` through a depth-0 `Δ⁰`
would pop a frozen stack, so the derivation rules it out. -/
theorem back_step {dp' : NodeId → Bool}
    (hd : ∀ i, i < g.size → dp' i = dp i) (hdC : ∀ i, dp' (sC g i) = true) (hdn : dp' g.size = dp f)
    {u t u' : Endpoint × LStks} (hR : ScR g (orig s) b s f u t) (ht : HasRB g orig dp wlab t)
    (hc : Child (g.stepSelComm s f b) (origSC g orig s f) dp' u' u) :
    ∃ t', Reach g orig dp t t' ∧ ScR g (orig s) b s f u' t' := by
  have hpu := C.pair.pu
  have hpv := C.pair.pv
  cases hR with
  | @img e S =>
    by_cases hD : e.node = s ∨ e.node = f
    · obtain ⟨i, p⟩ := e
      simp only at hD
      rcases hD with rfl | rfl <;> rcases p with _ | _ | _
      · rw [show (⟨i, .prin⟩ : Endpoint) = P i from rfl, C.img_nonkey (by simp [P, A1, A2])] at hc
        exact (hc.at_dead (C.kind_D' (.inl rfl))).elim
      · rw [show (⟨i, .aux1⟩ : Endpoint) = A1 i from rfl, C.img_A1s] at hc
        exact (hc.at_fan0_prin C.kind_n rfl).elim
      · rw [C.img_nonkey (by simp [A1, A2, C.pair.ne])] at hc
        exact (hc.at_dead (C.kind_D' (.inl rfl))).elim
      · rw [show (⟨i, .prin⟩ : Endpoint) = P i from rfl, C.img_nonkey (by simp [P, A1, A2])] at hc
        exact (hc.at_dead (C.kind_D' (.inr rfl))).elim
      all_goals
        first
        | (rw [show (⟨i, .aux1⟩ : Endpoint) = branch i false from rfl, C.img_f] at hc)
        | (rw [show (⟨i, .aux2⟩ : Endpoint) = branch i true from rfl, C.img_f] at hc)
        obtain ⟨S₁, rfl, rfl⟩ := Child.at_sel_prin (C.kind_sC _) rfl hc
        simp only [P, orig_sC, C.get_sA]
        first | exact ⟨_, .refl, ScR.br (c := false)⟩ | exact ⟨_, .refl, ScR.br (c := true)⟩
    · simp only [not_or] at hD
      have hi : imgB (scBM g s f) e = e := imgB_of_node_not_D C.ok (by simp [hD.1, hD.2])
      rw [hi, stepSelComm_eq] at hc
      have hlt : e.node < g.size := by
        by_contra hge
        exact ht.kind_ne_dead (C.wf.dead_above _ (Nat.le_of_not_lt hge))
      have ho : origSC g orig s f e.node = orig e.node := by
        unfold origSC
        rw [if_neg (fun h => by rw [h] at hlt; exact Nat.lt_irrefl _ hlt), if_neg]
        rintro (h | h) <;> rw [h] at hlt <;> exact absurd hlt (Nat.not_lt.mpr (Nat.le_add_right _ _))
      obtain ⟨e₀, hc₀, he₀⟩ := Child.replace_old (D := [s, f]) hlt (by simp [hD.1, hD.2]) ho
        (hd _ hlt) hc
      obtain ⟨s1, s2⟩ := u'
      simp only at he₀; subst he₀
      exact ⟨_, .single hc₀, .img⟩
  | @br c S =>
    rw [Child.at_fan_aux (b := c) (by rw [branch_node]; exact C.kind_n) (by rw [branch_node]) hc]
    have on : origSC g orig s f g.size = orig f := by unfold origSC; simp
    simp only [branch_node, hdn, on, LStks.push_false, C.get_nP]
    -- the old path: through `f` (no push), then pop `s`
    have h1 := Child.fan_aux (g := g) (orig := orig) (dp := dp) (cs := S.push true (orig s, b))
      (e := branch f c) (lvl := false) (b := c) (by rw [branch_node]; exact C.hf) (by rw [branch_node])
    simp only [branch_node, LStks.push_false, Bool.false_or, hpv] at h1
    have hr := ht.child h1
    obtain ⟨_, _, _, hr⟩ := hr
    obtain ⟨cs₁, hcs, -⟩ := (hr.inv).2.2.2.2.2.1 b C.hs rfl
    cases hdf : dp f
    · rw [hdf] at hcs
      exact (LStks.frozen_ne_push (by simpa [LStks.fz] using hcs)).elim
    · rw [hdf] at hcs h1
      simp only [LStks.fz_true, LStks.note_true] at hcs h1
      obtain ⟨rfl, -⟩ := LStks.push_true_inj hcs
      have h2 := Child.sel_prin (g := g) (orig := orig) (dp := dp) (e := P s) (cs := S) (b := b) C.hs rfl
      simp only [LStks.fz_true, LStks.note_true]
      exact ⟨_, Reach.child (.single h1) h2, .img⟩

/-- **Backward map for `S_b ⋈ Δ⁰`.** -/
theorem back_reach {dp' : NodeId → Bool}
    (hd : ∀ i, i < g.size → dp' i = dp i) (hdC : ∀ i, dp' (sC g i) = true) (hdn : dp' g.size = dp f)
    {s₀ u : Endpoint × LStks} (h0s : s₀.1.node ≠ s) (h0f : s₀.1.node ≠ f)
    (h0 : HasRB g orig dp wlab s₀) (hs : Reach (g.stepSelComm s f b) (origSC g orig s f) dp' s₀ u) :
    ∃ t, Reach g orig dp s₀ t ∧ ScR g (orig s) b s f u t := by
  refine Reach.sim _ (fun u t u' hR ht hc => C.back_step hd hdC hdn hR ht hc) ?_ h0 hs
  have := ScR.img (g := g) (o := orig s) (b := b) (s := s) (f := f) (e := s₀.1) (S := s₀.2)
  rwa [imgB_of_node_not_D C.ok (by simp [h0s, h0f])] at this

end SCCtx

end SelCommBack

/-! ## Selector pick `S_b ⋈ Δ¹` -/

section PickBack

variable {g : Net} {orig : NodeId → Nat} {dp : NodeId → Bool} {wlab : Endpoint → Label}
  {s f : NodeId} {b : Bool}

namespace PickCtx

variable (C : PickCtx g s f b)
include C

/-- **Backward map for the wire net of a pick.** The derivation forces `orig s = orig f`, so the old
path through the pair matches the crossing of the new wire. -/
theorem reach_wire (hds : dp s = true) (hdf : dp f = true) {dp' : NodeId → Bool}
    (hd : ∀ i, i < g.size → dp' i = dp i) (hdn : ∀ i, g.size ≤ i → dp' i = true)
    {s₀ u : Endpoint × LStks} (h0s : s₀.1.node ≠ s) (h0f : s₀.1.node ≠ f)
    (h0 : HasRB g orig dp wlab s₀) (hs : Reach (pickW g s f b) orig dp' s₀ u) :
    ∃ e₀, Reach g orig dp s₀ (e₀, u.2) ∧ u.1 = imgB (pickBM g s f b) e₀ := by
  refine Reach.replace_gadget C.ok (fun e₁ cs u' hle hr hc => ?_) (fun _ _ => rfl) hd
    (by simp [h0s, h0f]) h0 hs
  have hpu := C.pair.pu
  have hpv := C.pair.pv
  have hn := hdn g.size (le_refl _)
  have hkey : e₁ ∈ (pickBM g s f b).map Prod.fst := by
    by_contra hn'
    rw [imgB_of_not_key hn'] at hle
    exact hr.kind_ne_dead (C.wf.dead_above _ hle)
  simp only [pickBM, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hkey
  rcases hkey with rfl | rfl | rfl
  · -- `s.aux1`: across the wire to `f.aux_b`
    rw [C.img_s] at hc
    obtain rfl := Child.wire_prin_inv C.kind_w hc
    rw [C.get_wA, hn, LStks.fz_true]
    have h1 := Child.sel_aux (g := g) (orig := orig) (dp := dp) (cs := cs) (e := A1 s) (b := b) C.hs rfl
    simp only [A1, hds, LStks.fz_true, hpu] at h1
    obtain ⟨_, _, _, hr2⟩ := hr.child h1
    obtain ⟨cs₁, b', hcs, -⟩ := (hr2.inv).2.2.2.1 C.hf rfl
    obtain ⟨rfl, he⟩ := LStks.push_true_inj hcs
    simp only [Prod.mk.injEq] at he
    obtain ⟨ho, rfl⟩ := he
    have h2 := Child.fan_prin (g := g) (orig := orig) (dp := dp) (e := P f) (cs := cs) (b := b)
      C.hf rfl
    simp only [P] at h2 ho
    rw [← ho] at h2
    exact ⟨_, Reach.child (.single h1) h2, rfl⟩
  · -- `f.aux_b`: back across the wire to `s.aux1`
    rw [C.img_f] at hc
    obtain rfl := Child.wire_aux_inv C.kind_w hc
    rw [C.get_wP, hn, LStks.fz_true]
    have h1 := Child.fan_aux (g := g) (orig := orig) (dp := dp) (cs := cs) (e := branch f b)
      (lvl := true) (b := b) (by rw [branch_node]; exact C.hf) (by rw [branch_node])
    simp only [branch_node, hdf, LStks.fz_true, Bool.true_or, LStks.note_true, hpv] at h1
    obtain ⟨_, _, _, hr2⟩ := hr.child h1
    obtain ⟨cs₁, hcs, -⟩ := (hr2.inv).2.2.2.2.2.1 b C.hs rfl
    obtain ⟨rfl, he⟩ := LStks.push_true_inj hcs
    simp only [Prod.mk.injEq] at he
    have h2 := Child.sel_prin (g := g) (orig := orig) (dp := dp) (e := P s) (cs := cs) (b := b)
      C.hs rfl
    simp only [P] at h2 he
    rw [← he.1] at h2
    exact ⟨_, Reach.child (.single h1) h2, rfl⟩
  · -- `f.aux_{!b}`: now an eraser, which has no moves
    have hi : imgB (pickBM g s f b) (branch f (!b)) = P (g.size + 1) :=
      imgB_of_mem C.keys_nd (by cases b <;> simp [pickBM, branch, A1, A2])
    rw [hi] at hc
    have hk : (pickW g s f b).kind (g.size + 1) = .era := by
      unfold pickW; rw [replace_kind_new (by simp [C.s_lt, C.f_lt])]; rfl
    have hk' : (g.replace [s, f] [.wire, .era] [] (pickBM g s f b)).kind
        (P (g.size + 1), cs).1.node = .era := hk
    rcases hc.kind_live with h | h | ⟨_, h⟩ | ⟨_, h⟩ | h <;> rw [hk'] at h <;> cases h

/-- **Backward map for a pick** `S_b ⋈ Δ¹`. -/
theorem reach_step (hds : dp s = true) (hdf : dp f = true) {dp' : NodeId → Bool}
    (hd : ∀ i, i < g.size → dp' i = dp i) (hdn : ∀ i, g.size ≤ i → dp' i = true)
    {s₀ u : Endpoint × LStks} (h0s : s₀.1.node ≠ s) (h0f : s₀.1.node ≠ f)
    (h0 : HasRB g orig dp wlab s₀) (hs : Reach (g.stepSelPick s f b) orig dp' s₀ u) :
    ∃ e₀, Reach g orig dp s₀ (e₀, u.2) ∧ (u.1.node < g.size → u.1 = e₀) := by
  rw [stepSelPick_eq] at hs
  have r := Reach.elimWire C.w_wf C.kind_w (hdn _ (le_refl _)) hs
  obtain ⟨e₀, r, he⟩ := C.reach_wire hds hdf hd hdn h0s h0f h0 r
  exact ⟨e₀, r, fun hlt => by rw [he] at hlt ⊢; exact imgB_old C.ok hlt⟩

end PickCtx

end PickBack

/-! ## Selector–selector `S_b ⋈ S_c` -/

section SelSelBack

variable {g : Net} {orig : NodeId → Nat} {dp : NodeId → Bool} {wlab : Endpoint → Label}
  {s t : NodeId} {b c : Bool}

namespace SSCtx

variable (C : SSCtx g s t b c)
include C

/-- Crossing `s` into `t` in the old net, as forced by a derivation. -/
theorem cross {u v : NodeId} {bu bv : Bool} (hu : g.kind u = .sel bu) (hv : g.kind v = .sel bv)
    (hpu : g.get (P u) = P v) (hdu : dp u = true) {cs : LStks}
    (hr : HasRB g orig dp wlab (A1 u, cs)) :
    Reach g orig dp (A1 u, cs) (g.get (A1 v), cs) ∧ bu = bv := by
  have h1 := Child.sel_aux (g := g) (orig := orig) (dp := dp) (cs := cs) (e := A1 u) (b := bu) hu rfl
  simp only [A1, hdu, LStks.fz_true, hpu] at h1
  obtain ⟨_, _, _, hr2⟩ := hr.child h1
  obtain ⟨cs₁, hcs, -⟩ := (hr2.inv).2.2.2.2.2.1 bv hv rfl
  obtain ⟨rfl, he⟩ := LStks.push_true_inj hcs
  simp only [Prod.mk.injEq] at he
  obtain ⟨ho, rfl⟩ := he
  have h2 := Child.sel_prin (g := g) (orig := orig) (dp := dp) (e := P v) (cs := cs) (b := bu) hv rfl
  simp only [P] at h2 ho
  rw [← ho] at h2
  exact ⟨Reach.child (.single h1) h2, rfl⟩

/-- **Backward map for `S_b ⋈ S_c`**, in both cases. -/
theorem reach_step (hds : dp s = true) (hdt : dp t = true) {dp' : NodeId → Bool}
    (hd : ∀ i, i < g.size → dp' i = dp i) (hdn : ∀ i, g.size ≤ i → dp' i = true)
    {s₀ u : Endpoint × LStks} (h0s : s₀.1.node ≠ s) (h0t : s₀.1.node ≠ t)
    (h0 : HasRB g orig dp wlab s₀) (hs : Reach (g.stepSelSel s t b c) orig dp' s₀ u) :
    ∃ e₀, Reach g orig dp s₀ (e₀, u.2) ∧ (u.1.node < g.size → u.1 = e₀) := by
  have hpu := C.pair.pu
  have hpv := C.pair.pv
  have hn := hdn g.size (le_refl _)
  by_cases hbc : b = c
  · rw [stepSelSel_same hbc] at hs
    have r := Reach.elimWire (replace_wf C.wf C.ok) C.kind_w hn hs
    obtain ⟨e₀, r, he⟩ : ∃ e₀, Reach g orig dp s₀ (e₀, u.2) ∧ u.1 = imgB (ssBM g s t) e₀ := by
      refine Reach.replace_gadget C.ok (fun e₁ cs u' hle hr hc => ?_) (fun _ _ => rfl) hd
        (by simp [h0s, h0t]) h0 r
      have hkey : e₁ ∈ (ssBM g s t).map Prod.fst := by
        by_contra hn'
        rw [imgB_of_not_key hn'] at hle
        exact hr.kind_ne_dead (C.wf.dead_above _ hle)
      simp only [ssBM, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hkey
      rcases hkey with rfl | rfl
      · rw [imgB_of_mem C.ok.keys_nodup (show (A1 s, P g.size) ∈ ssBM g s t by simp [ssBM])] at hc
        obtain rfl := Child.wire_prin_inv C.kind_w hc
        rw [C.get_wA, hn, LStks.fz_true]
        exact ⟨_, (C.cross C.hs C.ht hpu hds hr).1, rfl⟩
      · rw [imgB_of_mem C.ok.keys_nodup (show (A1 t, A1 g.size) ∈ ssBM g s t by simp [ssBM])] at hc
        obtain rfl := Child.wire_aux_inv C.kind_w hc
        rw [C.get_wP, hn, LStks.fz_true]
        exact ⟨_, (C.cross C.ht C.hs hpv hdt hr).1, rfl⟩
    exact ⟨e₀, r, fun hlt => by rw [he] at hlt ⊢; exact imgB_old C.ok hlt⟩
  · rw [stepSelSel_diff hbc] at hs
    -- both selectors become erasers: no move leaves the gadget
    obtain ⟨e₀, r, he⟩ : ∃ e₀, Reach g orig dp s₀ (e₀, u.2) ∧ u.1 = imgB (ssBM' g s t) e₀ := by
      refine Reach.replace_gadget C.ok' (fun e₁ cs u' hle hr hc => ?_) (fun _ _ => rfl) hd
        (by simp [h0s, h0t]) h0 hs
      have hkey : e₁ ∈ (ssBM' g s t).map Prod.fst := by
        by_contra hn'
        rw [imgB_of_not_key hn'] at hle
        exact hr.kind_ne_dead (C.wf.dead_above _ hle)
      have hD : ∀ d ∈ [s, t], d < g.size := by simp [C.s_lt, C.t_lt]
      simp only [ssBM', List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hkey
      rcases hkey with rfl | rfl
      · rw [imgB_of_mem C.ok'.keys_nodup (show (A1 s, P g.size) ∈ ssBM' g s t by simp [ssBM'])] at hc
        have hk : (g.replace [s, t] [.era, .era] [] (ssBM' g s t)).kind (P g.size, cs).1.node = .era := by
          show _ = _; rw [show (P g.size, cs).1.node = g.size + 0 from rfl, replace_kind_new hD]; rfl
        rcases hc.kind_live with h | h | ⟨_, h⟩ | ⟨_, h⟩ | h <;> rw [hk] at h <;> cases h
      · rw [imgB_of_mem C.ok'.keys_nodup
          (show (A1 t, P (g.size + 1)) ∈ ssBM' g s t by simp [ssBM'])] at hc
        have hk : (g.replace [s, t] [.era, .era] [] (ssBM' g s t)).kind
            (P (g.size + 1), cs).1.node = .era := by
          show _ = _; rw [show (P (g.size + 1), cs).1.node = g.size + 1 from rfl, replace_kind_new hD]; rfl
        rcases hc.kind_live with h | h | ⟨_, h⟩ | ⟨_, h⟩ | h <;> rw [hk] at h <;> cases h
    exact ⟨e₀, r, fun hlt => by rw [he] at hlt ⊢; exact imgB_old C.ok' hlt⟩

end SSCtx

end SelSelBack

/-! ## Fan commutation `Δ⁰ ⋈ Δᶜ` -/

section CommBack

variable {g : Net} {orig : NodeId → Nat} {dp : NodeId → Bool} {wlab : Endpoint → Label}
  {f h : NodeId} {c d : Bool}

/-- Through a `Δ⁰` into a facing `Δ¹`: a derivation forces the `Δ⁰` to have ghost depth 1, and the
old path pops the `Δ¹`. -/
theorem cross_fan0 {u v : NodeId} (hu : g.kind u = .fan false) (hv : g.kind v = .fan true)
    (hpu : g.get (P u) = P v) {i j : Bool} {S : LStks}
    (hr : HasRB g orig dp wlab (branch u i, S.push true (orig v, j))) :
    dp u = true ∧ Reach g orig dp (branch u i, S.push true (orig v, j)) (g.get (branch v j), S) := by
  have h1 := Child.fan_aux (g := g) (orig := orig) (dp := dp) (cs := S.push true (orig v, j))
    (e := branch u i) (lvl := false) (b := i) (by rw [branch_node]; exact hu) (by rw [branch_node])
  simp only [branch_node, LStks.push_false, Bool.false_or, hpu] at h1
  obtain ⟨_, _, _, hr2⟩ := hr.child h1
  obtain ⟨cs₁, b', hcs, -⟩ := (hr2.inv).2.2.2.1 hv rfl
  cases hdu : dp u
  · rw [hdu] at hcs; exact (LStks.frozen_ne_push (by simpa [LStks.fz] using hcs)).elim
  · rw [hdu] at h1
    simp only [LStks.fz_true, LStks.note_true] at h1
    have h2 := Child.fan_prin (g := g) (orig := orig) (dp := dp) (e := P v) (cs := S) (b := j) hv rfl
    exact ⟨rfl, Reach.child (.single h1) h2⟩

/-- New states after a commutation and the old states they stand for. -/
inductive CmR (g : Net) (of oh : Nat) (f h : NodeId) (c d : Bool) :
    Endpoint × LStks → Endpoint × LStks → Prop
  | img {e S} : CmR g of oh f h c d (imgB (commBM g f h) e, S) (e, S)
  | inF {i j S} : d = true → CmR g of oh f h c d (branch (fC g j) i, S) (branch f i, S.push true (oh, j))
  | inH {i j S} : c = true → CmR g of oh f h c d (branch (hC g i) j, S) (branch h j, S.push true (of, i))

namespace CommCtx

variable (C : CommCtx g orig f h c d)
include C

theorem kind_D' {i : NodeId} (hi : i = f ∨ i = h) : (g.stepComm f h).kind i = .dead := by
  rw [C.eq, replace_kind, if_pos (by rcases hi with rfl | rfl <;> simp)]

theorem img_nonkey {e : Endpoint} (he : e.port = .prin) : imgB (commBM g f h) e = e :=
  imgB_of_not_key (by
    obtain ⟨i, p⟩ := e; simp only at he; subst he
    simp [commBM, A1, A2])

/-- **One move after a commutation**, matched by an old path. -/
theorem back_step {dp' : NodeId → Bool} (hd : ∀ i, i < g.size → dp' i = dp i)
    (hdfC : ∀ j, dp' (fC g j) = dp f) (hdhC : ∀ i, dp' (hC g i) = dp h)
    {u t u' : Endpoint × LStks} (hR : CmR g (orig f) (orig h) f h c d u t)
    (ht : HasRB g orig dp wlab t) (hc : Child (g.stepComm f h) (origComm g orig f h) dp' u' u) :
    ∃ t', Reach g orig dp t t' ∧ CmR g (orig f) (orig h) f h c d u' t' := by
  have hpu := C.pair.pu
  have hpv := C.pair.pv
  cases hR with
  | @img e S =>
    by_cases hD : e.node = f ∨ e.node = h
    · rcases fan_port_cases e with hp | ⟨b, hb⟩
      · rw [C.img_nonkey hp] at hc
        exact (hc.at_dead (C.kind_D' hD)).elim
      rcases hD with hef | heh
      · have he : e = branch f b := by rw [hef] at hb; exact hb
        subst he
        rw [C.img_f] at hc
        cases d
        · exact (hc.at_fan0_prin (C.kind_hC b) rfl).elim
        · obtain ⟨S₁, j, rfl, rfl⟩ := Child.at_fan_prin (C.kind_hC b) rfl hc
          simp only [P, C.orig_hC, C.get_hA]
          exact ⟨_, .refl, .inF rfl⟩
      · have he : e = branch h b := by rw [heh] at hb; exact hb
        subst he
        rw [C.img_h] at hc
        cases c
        · exact (hc.at_fan0_prin (C.kind_fC b) rfl).elim
        · obtain ⟨S₁, i, rfl, rfl⟩ := Child.at_fan_prin (C.kind_fC b) rfl hc
          simp only [P, C.orig_fC, C.get_fA]
          exact ⟨_, .refl, .inH rfl⟩
    · simp only [not_or] at hD
      have hi : imgB (commBM g f h) e = e := imgB_of_node_not_D C.ok (by simp [hD.1, hD.2])
      rw [hi, C.eq] at hc
      have hlt : e.node < g.size := by
        by_contra hge
        exact ht.kind_ne_dead (C.wf.dead_above _ (Nat.le_of_not_lt hge))
      have ho : origComm g orig f h e.node = orig e.node := by
        unfold origComm
        have h1 : ¬ (e.node = g.size ∨ e.node = g.size + 1) := by
          rintro (h | h) <;> rw [h] at hlt
          · exact Nat.lt_irrefl _ hlt
          · exact absurd hlt (Nat.not_lt.mpr (Nat.le_add_right _ _))
        have h2 : ¬ (e.node = g.size + 2 ∨ e.node = g.size + 3) := by
          rintro (h | h) <;> rw [h] at hlt <;> exact absurd hlt (Nat.not_lt.mpr (Nat.le_add_right _ _))
        rw [if_neg h1, if_neg h2]
      obtain ⟨e₀, hc₀, he₀⟩ := Child.replace_old (D := [f, h]) hlt (by simp [hD.1, hD.2]) ho
        (hd _ hlt) hc
      obtain ⟨s1, s2⟩ := u'
      simp only at he₀; subst he₀
      exact ⟨_, .single hc₀, .img⟩
  | @inF i j S hdt =>
    subst hdt
    have hc0 : c = false := by cases c; rfl; exact absurd ⟨rfl, rfl⟩ C.nn
    subst hc0
    rw [Child.at_fan_aux (b := i) (by rw [branch_node]; exact C.kind_fC j) (by rw [branch_node]) hc]
    obtain ⟨hdf, r⟩ := cross_fan0 C.hf C.hh hpu ht
    simp only [branch_node, hdfC, hdf, C.orig_fC, LStks.fz_true, LStks.push_false, Bool.false_or,
      LStks.note_true, C.get_fP]
    exact ⟨_, r, .img⟩
  | @inH i j S hct =>
    subst hct
    have hd0 : d = false := by cases d; rfl; exact absurd ⟨rfl, rfl⟩ C.nn
    subst hd0
    rw [Child.at_fan_aux (b := j) (by rw [branch_node]; exact C.kind_hC i) (by rw [branch_node]) hc]
    obtain ⟨hdh, r⟩ := cross_fan0 C.hh C.hf hpv ht
    simp only [branch_node, hdhC, hdh, C.orig_hC, LStks.fz_true, LStks.push_false, Bool.false_or,
      LStks.note_true, C.get_hP]
    exact ⟨_, r, .img⟩

/-- **Backward map for a commutation.** -/
theorem back_reach {dp' : NodeId → Bool} (hd : ∀ i, i < g.size → dp' i = dp i)
    (hdfC : ∀ j, dp' (fC g j) = dp f) (hdhC : ∀ i, dp' (hC g i) = dp h)
    {s₀ u : Endpoint × LStks} (h0f : s₀.1.node ≠ f) (h0h : s₀.1.node ≠ h)
    (h0 : HasRB g orig dp wlab s₀) (hs : Reach (g.stepComm f h) (origComm g orig f h) dp' s₀ u) :
    ∃ t, Reach g orig dp s₀ t ∧ CmR g (orig f) (orig h) f h c d u t := by
  refine Reach.sim _ (fun u t u' hR ht hc => C.back_step hd hdfC hdhC hR ht hc) ?_ h0 hs
  have := CmR.img (g := g) (of := orig f) (oh := orig h) (f := f) (h := h) (c := c) (d := d)
    (e := s₀.1) (S := s₀.2)
  rwa [imgB_of_node_not_D C.ok (by simp [h0f, h0h])] at this

end CommCtx

end CommBack

/-! ## `Δ⁰ ⋈ @`: a gadget no derivation reaches -/

section Copy0AppBack

variable {g : Net} {orig : NodeId → Nat} {dp : NodeId → Bool} {wlab : Endpoint → Label}
  {f x : NodeId}

/-- Derivations sit only at ports with moves: an `@` at its result port, never a `Δ⁰` at its
principal port. -/
theorem RB.port_facts {e : Endpoint} {acc : Label} {cs : LStks} {bs : List (NodeId × LStks)}
    {u : LTerm} (h : RB g orig dp wlab e acc cs bs u) :
    (g.kind e.node = .app → e.port = .aux1) ∧ (g.kind e.node = .fan false → e.port ≠ .prin) := by
  cases h with
  | lam_prin hk => exact ⟨fun h' => (by rw [hk] at h'; cases h'), fun h' => (by rw [hk] at h'; cases h')⟩
  | lam_var hk => exact ⟨fun h' => (by rw [hk] at h'; cases h'), fun h' => (by rw [hk] at h'; cases h')⟩
  | app hk hp => exact ⟨fun _ => hp, fun h' => (by rw [hk] at h'; cases h')⟩
  | fan_aux hk he =>
    refine ⟨fun h' => ?_, fun _ hp => ?_⟩
    · rw [hk] at h'; cases h'
    · rw [he] at hp; exact branch_port_ne_prin _ _ hp
  | fan_prin hk => exact ⟨fun h' => (by rw [hk] at h'; cases h'), fun h' => (by rw [hk] at h'; cases h')⟩
  | sel_aux hk => exact ⟨fun h' => (by rw [hk] at h'; cases h'), fun h' => (by rw [hk] at h'; cases h')⟩
  | sel_prin hk => exact ⟨fun h' => (by rw [hk] at h'; cases h'), fun h' => (by rw [hk] at h'; cases h')⟩
  | wire_prin hk => exact ⟨fun h' => (by rw [hk] at h'; cases h'), fun h' => (by rw [hk] at h'; cases h')⟩
  | wire_aux hk => exact ⟨fun h' => (by rw [hk] at h'; cases h'), fun h' => (by rw [hk] at h'; cases h')⟩

/-- **Backward map for `Δ⁰ ⋈ @`**: no derivation reaches the pair (the result of `x` would need its
function port, a `Δ⁰` at its principal port), so new paths are old ones mapped by `imgB`. -/
theorem reach_copy0App (hg : g.WellFormed) (hf : g.kind f = .fan false) (hx : g.kind x = .app)
    (hp : g.PairHyp f x) {orig' : NodeId → Nat} {dp' : NodeId → Bool}
    (ho : ∀ i, i < g.size → orig' i = orig i) (hd : ∀ i, i < g.size → dp' i = dp i)
    {s₀ u : Endpoint × LStks} (h0f : s₀.1.node ≠ f) (h0x : s₀.1.node ≠ x)
    (h0 : HasRB g orig dp wlab s₀) (hs : Reach (cpNet g f x .app) orig' dp' s₀ u) :
    ∃ e₀, Reach g orig dp s₀ (e₀, u.2) ∧ (u.1.node < g.size → u.1 = e₀) := by
  have ok : ReplaceOK g [f, x] [.app, .app, .fan true, .fan true] (cpI g) (cpBM g f x) :=
    copy_ok' hg hf hx (Or.inr rfl) hp.pu hp.ne
  have hD : ∀ d ∈ [f, x], d < g.size := by
    simp [(nd_of_kind hg hf (by simp)).1, (nd_of_kind hg hx (by simp)).1]
  obtain ⟨e₀, r, he⟩ : ∃ e₀, Reach g orig dp s₀ (e₀, u.2) ∧ u.1 = imgB (cpBM g f x) e₀ := by
    refine Reach.replace_gadget ok (fun e₁ cs u' hle hr hc => ?_) ho hd (by simp [h0f, h0x]) h0 hs
    have hkey : e₁ ∈ (cpBM g f x).map Prod.fst := by
      by_contra hn'
      rw [imgB_of_not_key hn'] at hle
      exact hr.kind_ne_dead (hg.dead_above _ hle)
    obtain ⟨_, _, _, hr⟩ := hr
    simp only [cpBM, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hkey
    rcases hkey with rfl | rfl | rfl | rfl
    · rw [imgB_of_mem ok.keys_nodup (show (A1 f, P g.size) ∈ cpBM g f x by simp [cpBM])] at hc
      have hk : (cpNet g f x .app).kind (P g.size, cs).1.node = .app := by
        show _ = _; unfold cpNet
        rw [show (P g.size, cs).1.node = g.size + 0 from rfl, replace_kind_new hD]; rfl
      exact absurd (Child.at_app hk hc).1 (by simp [P])
    · rw [imgB_of_mem ok.keys_nodup (show (A2 f, P (g.size + 1)) ∈ cpBM g f x by simp [cpBM])] at hc
      have hk : (cpNet g f x .app).kind (P (g.size + 1), cs).1.node = .app := by
        show _ = _; unfold cpNet
        rw [show (P (g.size + 1), cs).1.node = g.size + 1 from rfl, replace_kind_new hD]; rfl
      exact absurd (Child.at_app hk hc).1 (by simp [P])
    · -- the result port of `x`: its function port is the principal port of the `Δ⁰`
      obtain ⟨_, _, _, hr2⟩ := (hr.inv).2.1 hx rfl |>.1
      have := hr2.port_facts.2
      simp only [A1, hp.pv] at this
      exact absurd rfl (this hf)
    · exact absurd (hr.port_facts.1 hx) (by simp [A2])
  exact ⟨e₀, r, fun hlt => by rw [he] at hlt ⊢; exact imgB_old ok hlt⟩

end Copy0AppBack

end Net
end SL2
end LambdaEval
