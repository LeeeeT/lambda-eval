import LambdaEval.Proofs.SL2.SimBeta

/-!
# Transplanting a Derivation to a Later Context

`RB.transplant`: a derivation stays a derivation when its stacks keep their entries but move to a
later epoch (by `δ`), its `vz` record gains a block `Z` below everything it noted itself, and a
list `B'` of binder entries is inserted below the entries it pushed itself. Conditions:

* no state reachable from the start (by `Child`) sits at a node of `B'`, so `B'` is never matched;
* no depth-0 `Δ⁰` reachable from the start has its origin in `Z`;
* every older binder entry is from an earlier epoch than the start, so no exact lookup reaches it.

This is the depth-0 β transplant: the argument, read at `a` on `cs.freeze`, is read again at an
occurrence of the variable, on a stack with the same entries but a later epoch and more notes,
under the binders the body pushed in between.
-/

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace LambdaEval
namespace SL2
namespace Net

open EAL1 (Label LTerm)

variable {g : Net} {orig : NodeId → Nat} {dp : NodeId → Bool} {wlab : Endpoint → Label}

/-! ## The stack relation -/

/-- Parameters of a transplant: the start epoch `e0`, the block `Y` unfrozen in that epoch, the
epoch shift (`S'.ep + d1 = S.ep + d2`), and the block `Z` inserted into the record above `V0`. -/
structure TP where
  e0 : Nat
  Y : List Ent
  d1 : Nat
  d2 : Nat
  Z : List Nat
  V0 : List Nat

/-- `S'` is `S` with its epoch moved, `Z` inserted into its record, and, in the start epoch, the
top `Y` of its frozen part made active. -/
structure TRel (q : TP) (S S' : LStks) : Prop where
  s1 : S'.s1 = S.s1 ++ (if S.ep = q.e0 then q.Y else [])
  all : S'.all = S.all
  ep : S'.ep + q.d1 = S.ep + q.d2
  vz : ∃ N, S.vz = N ++ q.V0 ∧ S'.vz = N ++ q.Z ++ q.V0

namespace TRel

variable {q : TP} {S S' : LStks}

theorem strip (h : TRel q S S') : S'.bools.strip = S.bools.strip := by
  simp [strip_eq, h.all]

theorem orig1 (h : TRel q S S') : S'.orig1 = S.orig1 := by simp [LStks.orig1, h.all]

theorem push (h : TRel q S S') (lvl : Bool) (x : Ent) :
    TRel q (S.push lvl x) (S'.push lvl x) := by
  cases lvl
  · exact h
  · refine ⟨by simp [LStks.push, h.s1], ?_, by simpa [LStks.push] using h.ep,
      by simpa [LStks.push] using h.vz⟩
    have := h.all; simp only [LStks.all, LStks.push, ite_true] at this ⊢; simp [this]

theorem pop {x : Ent} {S₀ : LStks} (h : TRel q (S₀.push true x) S') :
    ∃ S₀', S' = S₀'.push true x ∧ TRel q S₀ S₀' := by
  obtain ⟨s1, fr, ep, vz⟩ := S'
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [LStks.push, ite_true, LStks.all] at h1 h2 h3 h4
  subst h1
  refine ⟨⟨S₀.s1 ++ (if S₀.ep = q.e0 then q.Y else []), fr, ep, vz⟩, rfl, ⟨rfl, ?_, h3, h4⟩⟩
  simp only [LStks.all]
  simp only [List.cons_append, List.cons.injEq, true_and] at h2
  exact h2

theorem fz (h : TRel q S S') (hS : q.e0 ≤ S.ep) (d : Bool) : TRel q (S.fz d) (S'.fz d) := by
  cases d
  · refine ⟨?_, ?_, ?_, ?_⟩
    · have : S.ep + 1 ≠ q.e0 := by omega
      simp [LStks.freeze, LStks.fz, this]
    · simpa [LStks.freeze, LStks.all] using h.all
    · have := h.ep; simp [LStks.freeze]; omega
    · simpa [LStks.freeze] using h.vz
  · exact h

theorem note (h : TRel q S S') (c : Bool) (o : Nat) :
    TRel q (S.note c o) (S'.note c o) := by
  cases c
  · obtain ⟨N, h1, h2⟩ := h.vz
    exact ⟨by simpa [LStks.note] using h.s1, by simpa using h.all, by simpa [LStks.note] using h.ep,
      ⟨o :: N, by simp [LStks.note, h1], by simp [LStks.note, h2]⟩⟩
  · exact h

theorem vz_not_mem (h : TRel q S S') {o : Nat} (h1 : o ∉ S.vz) (h2 : o ∉ q.Z) : o ∉ S'.vz := by
  obtain ⟨N, a1, a2⟩ := h.vz
  rw [a2]; rw [a1] at h1
  simp only [List.mem_append, not_or] at h1 ⊢
  exact ⟨⟨h1.1, h2⟩, h1.2⟩

theorem fr_of {A B : LStks} (h1 : A.s1 = B.s1) (h2 : A.all = B.all) : A.fr = B.fr := by
  simp only [LStks.all, h1] at h2; exact List.append_cancel_left h2

theorem ext' {A B : LStks} (h1 : A.s1 = B.s1) (h2 : A.all = B.all) (h3 : A.ep = B.ep)
    (h4 : A.vz = B.vz) : A = B := by
  have h5 := fr_of h1 h2
  obtain ⟨_, _, _, _⟩ := A; obtain ⟨_, _, _, _⟩ := B
  simp only at h1 h3 h4 h5; subst h1 h3 h4 h5; rfl

/-- Related pairs are equal together. -/
theorem eq_iff {T T' : LStks} (h : TRel q S S') (hT : TRel q T T') :
    S' = T' ↔ S = T := by
  obtain ⟨N, a1, a2⟩ := h.vz
  obtain ⟨M, b1, b2⟩ := hT.vz
  constructor
  · intro he
    have e3 : S.ep = T.ep := by have := h.ep; have := hT.ep; rw [he] at *; omega
    have e1 : S.s1 = T.s1 := by
      have h1 := h.s1; have h2 := hT.s1; rw [he, e3] at h1
      exact List.append_cancel_right (h1.symm.trans h2)
    have e2 : S.all = T.all := by rw [← h.all, ← hT.all, he]
    have e4 : N = M := by
      have : N ++ q.Z ++ q.V0 = M ++ q.Z ++ q.V0 := by rw [← a2, ← b2, he]
      exact List.append_cancel_right (List.append_cancel_right this)
    exact ext' e1 e2 e3 (by rw [a1, b1, e4])
  · intro he
    subst he
    have e4 : N = M := List.append_cancel_right (a1.symm.trans b1)
    refine ext' (by rw [h.s1, hT.s1]) (by rw [h.all, hT.all]) (by have := h.ep; have := hT.ep; omega)
      (by rw [a2, b2, e4])

end TRel

/-- Binder lists related entrywise. -/
abbrev BRel (q : TP) : List (NodeId × LStks) → List (NodeId × LStks) → Prop :=
  List.Forall₂ fun p p' => p.1 = p'.1 ∧ TRel q p.2 p'.2

/-! ## First-match lookups under the relation -/

theorem firstIdx_append {α : Type} (p : α → Prop) [DecidablePred p] :
    ∀ (L1 L2 : List α) (i : Nat),
      firstIdx p (L1 ++ L2) i = (firstIdx p L1 i).or (firstIdx p L2 (i + L1.length))
  | [], L2, i => by simp [firstIdx]
  | x :: r, L2, i => by
    simp only [List.cons_append, firstIdx]
    split
    · rfl
    · rw [firstIdx_append p r L2 (i + 1)]; simp [Nat.add_assoc, Nat.add_comm 1]

theorem firstIdx_bound {α : Type} {p : α → Prop} [DecidablePred p] :
    ∀ {L : List α} {i j : Nat}, firstIdx p L i = some j → i ≤ j ∧ j < i + L.length
  | [], _, _, h => by simp [firstIdx] at h
  | x :: r, i, j, h => by
    unfold firstIdx at h
    split at h
    · cases h; simp
    · have := firstIdx_bound h; simp only [List.length_cons]; omega

theorem firstIdx_none {α : Type} {p : α → Prop} [DecidablePred p] {L : List α} {i : Nat}
    (h : ∀ x ∈ L, ¬ p x) : firstIdx p L i = none := by
  cases hx : firstIdx p L i with
  | none => rfl
  | some j => obtain ⟨x, hx1, hx2⟩ := firstIdx_mem hx; exact absurd hx2 (h x hx1)

/-- Inserting entries that never match shifts the indices past them. -/
theorem firstIdx_insert {α : Type} {p : α → Prop} [DecidablePred p] {A B C : List α}
    (hB : ∀ x ∈ B, ¬ p x) :
    firstIdx p (A ++ B ++ C) 0 = (firstIdx p (A ++ C) 0).map (Term.shiftRen B.length A.length) := by
  rw [List.append_assoc, firstIdx_append, firstIdx_append p B C, firstIdx_none hB, Option.none_or,
    firstIdx_append, show 0 + A.length + B.length = (0 + A.length) + B.length from rfl,
    firstIdx_add]
  cases hA : firstIdx p A 0 with
  | some j =>
    have := firstIdx_bound hA
    simp [Term.shiftRen, show j < A.length by omega]
  | none =>
    cases hC : firstIdx p C (0 + A.length) with
    | none => rfl
    | some j =>
      have := firstIdx_bound hC
      simp [Term.shiftRen, show ¬ j < A.length by omega]

/-- Entrywise equivalent predicates on related lists find the same index. -/
theorem firstIdx_congr {α β : Type} {R : α → β → Prop} {p : α → Prop} {q : β → Prop}
    [DecidablePred p] [DecidablePred q] (hpq : ∀ x y, R x y → (p x ↔ q y)) :
    ∀ {L : List α} {L' : List β}, List.Forall₂ R L L' → ∀ i, firstIdx p L i = firstIdx q L' i
  | [], [], .nil, _ => rfl
  | x :: r, y :: r', .cons hxy hr, i => by
    simp only [firstIdx]
    by_cases hx : p x
    · rw [if_pos hx, if_pos ((hpq x y hxy).mp hx)]
    · rw [if_neg hx, if_neg (fun h => hx ((hpq x y hxy).mpr h)), firstIdx_congr hpq hr]

/-! ## The transplant -/

section Transplant

variable {q : TP} {B' : List (NodeId × LStks)}

theorem transplant_lookup {m : NodeId} {T T' : LStks} (hT : TRel q T T')
    {Bx Bx' bs0 : List (NodeId × LStks)} (hBx : BRel q Bx Bx')
    (hB : ∀ p ∈ B', p.1 ≠ m) (hlate : ∀ q ∈ bs0, q.2.ep < T.ep)
    {idx : Nat}
    (hl : lookupBinder m T.bools.strip (stripBs (Bx ++ bs0)) = some idx)
    (hx : dp m = true → lookupExactL m T (Bx ++ bs0) 0 = some idx) :
    lookupBinder m T'.bools.strip (stripBs (Bx' ++ B' ++ bs0)) =
        some (Term.shiftRen B'.length Bx.length idx) ∧
      (dp m = true → lookupExactL m T' (Bx' ++ B' ++ bs0) 0 =
        some (Term.shiftRen B'.length Bx.length idx)) := by
  have hlen : Bx'.length = Bx.length := hBx.length_eq.symm
  rw [hT.strip]
  -- a predicate that cannot tell related entries apart, and never holds on `B'`
  have hsE : ∀ (p : NodeId × LStks → Prop) [DecidablePred p], (∀ x ∈ B', ¬ p x) →
      (∀ x y : NodeId × LStks, x.1 = y.1 → TRel q x.2 y.2 → (p x ↔ p y)) →
      firstIdx p (Bx' ++ B' ++ bs0) 0 = (firstIdx p (Bx ++ bs0) 0).map
        (Term.shiftRen B'.length Bx.length) := by
    intro p _ hpB hpR
    rw [firstIdx_insert hpB, hlen, firstIdx_append, firstIdx_append _ Bx, hlen,
      firstIdx_congr (R := fun x y => x.1 = y.1 ∧ TRel q x.2 y.2) (q := p)
        (fun x y h => hpR x y h.1 h.2) hBx 0]
  rw [lookupBinder_or, lookupExact_strip_eq, lookupSuffix_strip_eq] at hl ⊢
  rw [hsE _ (fun x hx h => hB x hx h.1) (fun x y h1 h2 => by
      simp only [h1, strip_eq, h2.all]),
    hsE _ (fun x hx h => hB x hx h.1) (fun x y h1 h2 => by simp only [h1, strip_eq, h2.all]),
    Option.map_or', hl]
  refine ⟨rfl, fun hd => ?_⟩
  have hx' := hx hd
  rw [lookupExactL_eq] at hx' ⊢
  -- exact lookups never reach the older entries
  have hold : ∀ (S : LStks) (C : List (NodeId × LStks)) (i : Nat), (∀ q ∈ C, q.2.ep < S.ep) →
      firstIdx (fun p => p.1 = m ∧ p.2 = S) C i = none := fun S C i hC =>
    firstIdx_none fun x hx h => by have := hC x hx; rw [h.2] at this; omega
  rw [firstIdx_append, hold T bs0 _ hlate, Option.or_none] at hx'
  rw [List.append_assoc, firstIdx_append, firstIdx_append _ B', firstIdx_none (fun x hx h => hB x hx h.1),
    Option.none_or]
  have hc : firstIdx (fun p => p.1 = m ∧ p.2 = T) Bx 0 =
      firstIdx (fun p => p.1 = m ∧ p.2 = T') Bx' 0 :=
    firstIdx_congr (R := fun x y => x.1 = y.1 ∧ TRel q x.2 y.2)
      (fun x y h => by rw [h.1, h.2.eq_iff hT]) hBx 0
  rw [← hc, hx', Option.some_or, shiftRen_lt (by have := (firstIdx_bound hx').2; omega)]

/-- Hypothesis on the states a derivation can reach: none sits at a node of `B'`, and no depth-0
`Δ⁰` among them has its origin in `Z`. -/
def TOut (g : Net) (orig : NodeId → Nat) (dp : NodeId → Bool) (Z : List Nat)
    (B' : List (NodeId × LStks)) (s₀ : Endpoint × LStks) : Prop :=
  ∀ s, Relation.ReflTransGen (Child g orig dp) s s₀ →
    (∀ p ∈ B', p.1 ≠ s.1.node) ∧
    (∀ lvl, g.kind s.1.node = .fan lvl → lvl = false → dp s.1.node = false → orig s.1.node ∉ Z)

theorem TOut.child {s₀ s₁ : Endpoint × LStks} (h : TOut g orig dp q.Z B' s₀)
    (hc : Child g orig dp s₁ s₀) : TOut g orig dp q.Z B' s₁ :=
  fun s hs => h s (.tail hs hc)

/-- **Transplant.** -/
theorem RB.transplant {e : Endpoint} {acc : Label} {cs : LStks} {bs : List (NodeId × LStks)}
    {u : LTerm} (h : RB g orig dp wlab e acc cs bs u) :
    ∀ Bx bs0 cs' Bx', bs = Bx ++ bs0 → TRel q cs cs' → BRel q Bx Bx' →
      (∀ r ∈ bs0, r.2.ep < cs.ep) → TOut g orig dp q.Z B' (e, cs) →
      q.e0 ≤ cs.ep →
      RB g orig dp wlab e acc cs' (Bx' ++ B' ++ bs0) (u.shift B'.length Bx.length) := by
  have up : ∀ {C C' : LStks} {bs0 : List (NodeId × LStks)}, EpMono C C' →
      (∀ r ∈ bs0, r.2.ep < C.ep) → ∀ r ∈ bs0, r.2.ep < C'.ep :=
    fun hm hl r hr => lt_of_lt_of_le (hl r hr) hm.1
  induction h with
  | @lam_prin e acc cs bs b hk hp _ ih =>
    intro Bx bs0 cs' Bx' hbs hT hBx hl hO he
    rw [shift_lam']
    refine .lam_prin hk hp ?_
    have := ih ((e.node, cs.fz (dp e.node)) :: Bx) bs0 (cs'.fz (dp e.node))
      ((e.node, cs'.fz (dp e.node)) :: Bx') (by rw [hbs]; rfl) (hT.fz he _)
      (.cons ⟨rfl, hT.fz he _⟩ hBx) (up (EpMono.fz _ _) hl)
      (hO.child (.lam_prin hk hp)) (le_trans he (EpMono.fz _ _).1)
    simpa using this
  | @lam_var e acc cs bs idx hk hp hlk hx =>
    intro Bx bs0 cs' Bx' hbs hT hBx hl hO he
    subst hbs
    obtain ⟨h1, h2⟩ := transplant_lookup (dp := dp) hT hBx
      (fun p hp => (hO _ .refl).1 p hp) hl hlk hx
    exact .lam_var hk hp h1 h2
  | @app e acc cs bs f a hk hp _ _ ihf iha =>
    intro Bx bs0 cs' Bx' hbs hT hBx hl hO he
    rw [shift_app']
    exact .app hk hp
      (ihf Bx bs0 _ Bx' hbs (hT.fz he _) hBx (up (EpMono.fz _ _) hl)
        (hO.child (.app_f hk hp)) (le_trans he (EpMono.fz _ _).1))
      (iha Bx bs0 _ Bx' hbs (hT.fz he _) hBx (up (EpMono.fz _ _) hl)
        (hO.child (.app_a hk hp)) (le_trans he (EpMono.fz _ _).1))
  | @fan_aux e acc cs bs u lvl b hk hb hn hz _ ih =>
    intro Bx bs0 cs' Bx' hbs hT hBx hl hO he
    refine .fan_aux hk hb (fun hlv => by rw [hT.orig1]; exact hn hlv)
      (fun hlv hd => hT.vz_not_mem (hz hlv hd) ((hO _ .refl).2 lvl hk hlv hd)) ?_
    exact ih Bx bs0 _ Bx' hbs (((hT.fz he _).push _ _).note _ _) hBx
      (up (EpMono.fan_aux _ _ _ _ _) hl)
      (hO.child (.fan_aux hk hb)) (le_trans he (EpMono.fan_aux _ _ _ _ _).1)
  | @fan_prin e acc cs bs u b hk hp hd _ ih =>
    intro Bx bs0 cs' Bx' hbs hT hBx hl hO he
    obtain ⟨C', rfl, hC⟩ := hT.pop
    exact .fan_prin hk hp hd (ih Bx bs0 C' Bx' hbs hC hBx (up (EpMono.pop _ _) hl)
      (hO.child (.fan_prin hk hp)) (le_trans he (EpMono.pop _ _).1))
  | @sel_aux e acc cs bs u b hk hp hn _ ih =>
    intro Bx bs0 cs' Bx' hbs hT hBx hl hO he
    refine .sel_aux hk hp (by rw [hT.orig1]; exact hn) ?_
    exact ih Bx bs0 _ Bx' hbs ((hT.fz he _).push _ _) hBx
      (up ((EpMono.fz _ _).trans (EpMono.push _ _ _)) hl)
      (hO.child (.sel_aux hk hp))
      (le_trans he ((EpMono.fz _ _).trans (EpMono.push _ _ _)).1)
  | @sel_prin e acc cs bs u b hk hp hd _ ih =>
    intro Bx bs0 cs' Bx' hbs hT hBx hl hO he
    obtain ⟨C', rfl, hC⟩ := hT.pop
    exact .sel_prin hk hp hd (ih Bx bs0 C' Bx' hbs hC hBx (up (EpMono.pop _ _) hl)
      (hO.child (.sel_prin hk hp)) (le_trans he (EpMono.pop _ _).1))
  | @wire_prin e acc cs bs u hk hp _ ih =>
    intro Bx bs0 cs' Bx' hbs hT hBx hl hO he
    exact .wire_prin hk hp (ih Bx bs0 _ Bx' hbs (hT.fz he _) hBx (up (EpMono.fz _ _) hl)
      (hO.child (.wire_prin hk hp)) (le_trans he (EpMono.fz _ _).1))
  | @wire_aux e acc cs bs u hk hp _ ih =>
    intro Bx bs0 cs' Bx' hbs hT hBx hl hO he
    exact .wire_aux hk hp (ih Bx bs0 _ Bx' hbs (hT.fz he _) hBx (up (EpMono.fz _ _) hl)
      (hO.child (.wire_aux hk hp)) (le_trans he (EpMono.fz _ _).1))

end Transplant

end Net
end SL2
end LambdaEval
