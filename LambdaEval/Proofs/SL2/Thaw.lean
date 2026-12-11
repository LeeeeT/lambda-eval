import LambdaEval.Proofs.SL2.Readback

/-!
# Thawing: Raising Ghost Depth Off Binders

`RB.thaw`: if `dp'` raises the depth of some non-`λ` nodes from 0 to 1, every derivation for `dp`
gives one for `dp'`. Raising removes freezes, so the new stacks have a larger active part and a
smaller epoch. Pops still find the same entries, suffix lookups ignore epochs, and an exact lookup
(depth-1 binder) never matches across a freeze in either derivation, so it finds the same binder.
-/

set_option linter.unusedSectionVars false

namespace LambdaEval
namespace SL2
namespace Net

open EAL1 (Label LTerm)

theorem LStks.eq_of {a b : LStks} (h1 : a.all = b.all) (h2 : a.s1.length = b.s1.length)
    (h3 : a.ep = b.ep) (h4 : a.vz = b.vz) : a = b := by
  obtain ⟨s1, fr, ep, vz⟩ := a
  obtain ⟨s1', fr', ep', vz'⟩ := b
  simp only [LStks.all] at h1 h2 h3 h4
  obtain ⟨e1, e2⟩ := List.append_inj h1 h2
  subst e1 e2 h3 h4; rfl

/-- Binder snapshot lists of the thawed (`r`) and the original (`r'`) derivation, relative to the
current epochs `b ≤ b'` and the current gap `k` between the active parts. Entries have the same
node and entries, and the thawed one has a longer active part (by `kE`) and a smaller epoch.
The epoch gap never exceeds the current one; an entry of the current original epoch has the
current epoch gap and active-part gap, and the current crossing records `v`, `v'`. Later entries
are bounded by earlier ones. -/
inductive BsRel : Nat → Nat → Nat → List Nat → List Nat → List (NodeId × LStks) →
    List (NodeId × LStks) → Prop
  | nil {b b' k v v'} : BsRel b b' k v v' [] []
  | cons {b b' k kE : Nat} {v v' : List Nat} {l : NodeId} {E E' : LStks}
      {r r' : List (NodeId × LStks)} :
      E.all = E'.all → E.s1.length = E'.s1.length + kE →
      E'.ep ≤ b' → E.ep ≤ b → E.ep ≤ E'.ep → E'.ep - E.ep ≤ b' - b →
      (E'.ep = b' → E'.ep - E.ep = b' - b ∧ kE = k ∧ E.vz = v ∧ E'.vz = v') →
      BsRel E.ep E'.ep kE E.vz E'.vz r r' →
      BsRel b b' k v v' ((l, E) :: r) ((l, E') :: r')

theorem BsRel.bump {b b' k c c' k' : Nat} {v v' w w' : List Nat} {r r' : List (NodeId × LStks)}
    (h : BsRel b b' k v v' r r') (h1 : b ≤ c) (h2 : b' < c') (h3 : b' - b ≤ c' - c) :
    BsRel c c' k' w w' r r' := by
  cases h with
  | nil => exact .nil
  | cons a0 a1 a2 a3 a4 a5 _ ht =>
    exact .cons a0 a1 (by omega) (by omega) a4 (by omega) (fun h => by omega) ht

theorem BsRel.strip {b b' k : Nat} {v v' : List Nat} {r r' : List (NodeId × LStks)}
    (h : BsRel b b' k v v' r r') : stripBs r = stripBs r' := by
  induction h with
  | nil => rfl
  | cons a0 _ _ _ _ _ _ _ ih =>
    simp only [stripBs, List.map_cons, LStks.bools, Net.Stks.strip, a0] at ih ⊢; rw [ih]

/-- An exact match is an entry equal to the current stack. -/
theorem lookupExactL_some {l : NodeId} {st : LStks} :
    ∀ {r : List (NodeId × LStks)} {i idx : Nat}, lookupExactL l st r i = some idx →
      ∃ p ∈ r, p.2 = st
  | [], _, _, h => by simp [lookupExactL] at h
  | (l', st') :: rest, i, idx, h => by
    unfold lookupExactL at h
    split at h
    · rename_i hc; exact ⟨_, List.mem_cons_self .., hc.2⟩
    · obtain ⟨p, hp, hq⟩ := lookupExactL_some h
      exact ⟨p, List.mem_cons_of_mem _ hp, hq⟩

/-- Every snapshot epoch in a related list is bounded by the bound. -/
theorem BsRel.le {b b' k : Nat} {v v' : List Nat} {r r' : List (NodeId × LStks)}
    (h : BsRel b b' k v v' r r') :
    ∀ p ∈ r', p.2.ep ≤ b' := by
  induction h with
  | nil => simp
  | cons _ _ a2 _ _ _ _ _ ih =>
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact a2
    · exact le_trans (ih p hp) a2

/-- **Exact lookups transfer to the thawed derivation.** -/
theorem BsRel.exact {l : NodeId} {T T' : LStks} {K : Nat} (hall : T.all = T'.all)
    (hlen : T.s1.length = T'.s1.length + K) (hEE : T.ep ≤ T'.ep) :
    ∀ {b b' k : Nat} {v v' : List Nat} {r r' : List (NodeId × LStks)}, BsRel b b' k v v' r r' →
      b ≤ T.ep → b' ≤ T'.ep →
      (b' = T'.ep → b' - b = T'.ep - T.ep ∧ k = K ∧ v = T.vz ∧ v' = T'.vz) → ∀ {i idx : Nat},
      lookupExactL l T' r' i = some idx → lookupExactL l T r i = some idx := by
  intro b b' k v v' r r' h
  induction h with
  | nil => intro _ _ _ i idx hl; simp [lookupExactL] at hl
  | @cons b b' k kE v v' l' E E' r r' a0 a1 a2 a3 a4 a5 a6 ht ih =>
    intro hb hb' hbe i idx hl
    unfold lookupExactL at hl ⊢
    by_cases hm : l' = l ∧ E' = T'
    · rw [if_pos hm] at hl
      obtain ⟨hl', rfl⟩ := hm
      have hbE : b' = E'.ep := by omega
      obtain ⟨c1, c2, c5, c6⟩ := a6 hbE.symm
      obtain ⟨c3, c4, c7, c8⟩ := hbe hbE
      have hET : E = T := LStks.eq_of (by rw [a0, hall]) (by omega) (by omega) (by rw [c5, c7])
      rw [if_pos ⟨hl', hET⟩]; exact hl
    · rw [if_neg hm] at hl
      have hm' : ¬ (l' = l ∧ E = T) := by
        rintro ⟨hl', rfl⟩
        obtain ⟨p, hp, hq⟩ := lookupExactL_some hl
        have hle := ht.le p hp
        rw [hq] at hle
        have hbE : b' = T'.ep := by omega
        obtain ⟨c1, c2, c5, c6⟩ := a6 (by omega)
        obtain ⟨c3, c4, c7, c8⟩ := hbe hbE
        exact hm ⟨hl', LStks.eq_of (by rw [← a0, hall]) (by omega) (by omega) (by rw [c6, c8])⟩
      rw [if_neg hm']
      exact ih (by omega) (by omega) (fun h => by
        have hbE : b' = T'.ep := by omega
        obtain ⟨c1, c2, c5, c6⟩ := a6 (by omega)
        obtain ⟨c3, c4, c7, c8⟩ := hbe hbE
        exact ⟨by omega, by omega, by rw [c5, c7], by rw [c6, c8]⟩) hl

/-- The thawing relation between a thawed configuration and the original one. -/
structure ThawRel (S S' : LStks) (bs bs' : List (NodeId × LStks)) : Prop where
  all : S.all = S'.all
  pre : ∃ X, S.s1 = S'.s1 ++ X
  ep : S.ep ≤ S'.ep
  vz : S.vz.Sublist S'.vz
  rel : BsRel S.ep S'.ep (S.s1.length - S'.s1.length) S.vz S'.vz bs bs'

namespace ThawRel

variable {S S' : LStks} {bs bs' : List (NodeId × LStks)}

theorem orig1 (h : ThawRel S S' bs bs') : S.orig1 = S'.orig1 := by
  simp only [LStks.orig1, h.all]

theorem strip (h : ThawRel S S' bs bs') : S.bools.strip = S'.bools.strip := by
  simp [LStks.bools, Net.Stks.strip, h.all]

theorem push (h : ThawRel S S' bs bs') (lvl : Bool) (x : Ent) :
    ThawRel (S.push lvl x) (S'.push lvl x) bs bs' := by
  cases lvl
  · exact h
  · obtain ⟨X, hX⟩ := h.pre
    have ha := h.all
    simp only [LStks.all] at ha
    refine ⟨by simp [LStks.push, LStks.all, ha], ⟨X, by simp [LStks.push, hX]⟩, h.ep, h.vz, ?_⟩
    have := h.rel
    simp only [LStks.push, ite_true, List.length_cons]
    rwa [show S.s1.length + 1 - (S'.s1.length + 1) = S.s1.length - S'.s1.length by omega]

theorem pop {x : Ent} {S₀' : LStks} (h : ThawRel S (S₀'.push true x) bs bs') :
    ∃ S₀, S = S₀.push true x ∧ ThawRel S₀ S₀' bs bs' := by
  obtain ⟨X, hX⟩ := h.pre
  refine ⟨⟨S₀'.s1 ++ X, S.fr, S.ep, S.vz⟩, ?_, ?_⟩
  · obtain ⟨s1, fr, ep⟩ := S
    simp only [LStks.push, ite_true] at hX ⊢
    rw [hX]; rfl
  · have hall := h.all
    have hrel := h.rel
    simp only [LStks.all, LStks.push, ite_true, hX] at hall hrel
    have hvz := h.vz
    simp only [LStks.push, ite_true] at hvz
    refine ⟨by simp only [LStks.all]; simpa using hall, ⟨X, rfl⟩, h.ep, hvz, ?_⟩
    simp only [List.length_cons, List.length_append] at hrel ⊢
    rwa [show S₀'.s1.length + 1 + X.length - (S₀'.s1.length + 1) =
      S₀'.s1.length + X.length - S₀'.s1.length by omega] at hrel

theorem fz {d d' : Bool} (hd : d = true → d' = true) (h : ThawRel S S' bs bs') :
    ThawRel (S.fz d') (S'.fz d) bs bs' := by
  cases d <;> cases d'
  · refine ⟨by simp [h.all], ⟨[], by simp [LStks.freeze]⟩, by simp [LStks.freeze]; exact h.ep,
      by simpa [LStks.freeze] using h.vz, ?_⟩
    simp only [LStks.fz_false, LStks.freeze]
    exact h.rel.bump (by omega) (by omega) (by omega)
  · refine ⟨by simp [h.all], ⟨S.s1, by simp [LStks.freeze]⟩,
      by simp [LStks.freeze]; have := h.ep; omega, by simpa [LStks.freeze] using h.vz, ?_⟩
    simp only [LStks.fz_false, LStks.fz_true, LStks.freeze]
    exact h.rel.bump (le_refl _) (by omega) (by have := h.ep; omega)
  · exact absurd (hd rfl) (by simp)
  · simpa using h

theorem _root_.LambdaEval.SL2.LStks.cross00 (S : LStks) (x : Ent) :
    ((S.fz false).push false x).note (false || false) x.1 = ⟨[], S.s1 ++ S.fr, S.ep + 1, x.1 :: S.vz⟩ :=
  rfl

theorem _root_.LambdaEval.SL2.LStks.cross01 (S : LStks) (x : Ent) :
    ((S.fz true).push false x).note (false || true) x.1 = S := rfl

/-- A fan crossing: freeze at the node's depth, push, then record a depth-0 `Δ⁰`. -/
theorem cross {d d' : Bool} (hd : d = true → d' = true) (h : ThawRel S S' bs bs') (lvl : Bool)
    (x : Ent) : ThawRel (((S.fz d').push lvl x).note (lvl || d') x.1)
      (((S'.fz d).push lvl x).note (lvl || d) x.1) bs bs' := by
  have ha := h.all
  simp only [LStks.all] at ha
  cases lvl
  · cases d <;> cases d'
    · rw [LStks.cross00, LStks.cross00]
      refine ⟨by simp only [LStks.all, List.nil_append]; exact ha, ⟨[], by simp⟩,
        by show S.ep + 1 ≤ S'.ep + 1; have := h.ep; omega, h.vz.cons_cons x.1, ?_⟩
      exact h.rel.bump (c := S.ep + 1) (c' := S'.ep + 1) (by omega) (by omega)
        (by have := h.ep; omega)
    · rw [LStks.cross01, LStks.cross00]
      refine ⟨by simp only [LStks.all, List.nil_append]; exact ha, ⟨S.s1, by simp⟩,
        by show S.ep ≤ S'.ep + 1; have := h.ep; omega, h.vz.cons x.1, ?_⟩
      exact h.rel.bump (c' := S'.ep + 1) (le_refl _) (by omega) (by have := h.ep; omega)
    · exact absurd (hd rfl) (by simp)
    · rw [LStks.cross01, LStks.cross01]; exact h
  · simp only [LStks.note_or_true]; exact (h.fz hd).push true x

theorem enter (h : ThawRel S S' bs bs') (n : NodeId) :
    ThawRel S S' ((n, S) :: bs) ((n, S') :: bs') := by
  refine ⟨h.all, h.pre, h.ep, h.vz, ?_⟩
  obtain ⟨X, hX⟩ := h.pre
  exact .cons h.all (by rw [hX]; simp) (le_refl _) (le_refl _) h.ep (le_refl _)
    (fun _ => ⟨rfl, rfl, rfl, rfl⟩) h.rel

theorem exact (h : ThawRel S S' bs bs') {l : NodeId} {idx : Nat}
    (hl : lookupExactL l S' bs' 0 = some idx) : lookupExactL l S bs 0 = some idx := by
  obtain ⟨X, hX⟩ := h.pre
  exact h.rel.exact (K := S.s1.length - S'.s1.length) h.all (by rw [hX]; simp) h.ep
    (le_refl _) (le_refl _) (fun _ => ⟨rfl, rfl, rfl, rfl⟩) hl

end ThawRel

/-- **Thawing.** Raising the depth of non-`λ` nodes preserves derivations. -/
theorem RB.thaw {g : Net} {orig : NodeId → Nat} {dp dp' : NodeId → Bool} {wlab : Endpoint → Label}
    (hdp : ∀ i, dp i = true → dp' i = true) (hlam : ∀ i, g.kind i = .lam → dp' i = dp i) :
    ∀ {e acc S' bs' u}, RB g orig dp wlab e acc S' bs' u →
      ∀ {S bs}, ThawRel S S' bs bs' → RB g orig dp' wlab e acc S bs u := by
  intro e acc S' bs' u h
  induction h with
  | @lam_prin e acc cs bs b hk hp _ ih =>
    intro S bs₀ hr
    have hd := hlam _ hk
    refine .lam_prin hk hp ?_
    have hr' := (hr.fz (d := dp e.node) (d' := dp' e.node) (hdp _)).enter e.node
    exact ih hr'
  | @lam_var e acc cs bs idx hk hp hl hlx =>
    intro S bs₀ hr
    refine .lam_var hk hp ?_ ?_
    · rw [hr.strip, hr.rel.strip]; exact hl
    · intro hd; rw [hlam _ hk] at hd; exact hr.exact (hlx hd)
  | app hk hp _ _ ihf iha =>
    intro S bs₀ hr
    exact .app hk hp (ihf (hr.fz (hdp _))) (iha (hr.fz (hdp _)))
  | @fan_aux e acc cs bs u lvl b hk he hn hz _ ih =>
    intro S bs₀ hr
    refine .fan_aux hk he (by rw [hr.orig1]; exact hn) (fun hl hd => ?_)
      (ih (hr.cross (hdp _) lvl (orig e.node, b)))
    have hd0 : dp e.node = false := by
      cases h : dp e.node
      · rfl
      · rw [hdp _ h] at hd; cases hd
    exact fun hm => hz hl hd0 (hr.vz.subset hm)
  | fan_prin hk hp hd _ ih =>
    intro S bs₀ hr
    obtain ⟨S₀, rfl, hr₀⟩ := hr.pop
    exact .fan_prin hk hp (hdp _ hd) (ih hr₀)
  | sel_aux hk hp hn _ ih =>
    intro S bs₀ hr
    exact .sel_aux hk hp (by rw [hr.orig1]; exact hn) (ih ((hr.fz (hdp _)).push _ _))
  | sel_prin hk hp hd _ ih =>
    intro S bs₀ hr
    obtain ⟨S₀, rfl, hr₀⟩ := hr.pop
    exact .sel_prin hk hp (hdp _ hd) (ih hr₀)
  | wire_prin hk hp _ ih =>
    intro S bs₀ hr
    exact .wire_prin hk hp (ih (hr.fz (hdp _)))
  | wire_aux hk hp _ ih =>
    intro S bs₀ hr
    exact .wire_aux hk hp (ih (hr.fz (hdp _)))

/-- Thawing a root derivation. -/
theorem RB.thaw_root {g : Net} {orig : NodeId → Nat} {dp dp' : NodeId → Bool}
    {wlab : Endpoint → Label}
    (hdp : ∀ i, dp i = true → dp' i = true) (hlam : ∀ i, g.kind i = .lam → dp' i = dp i)
    {e acc u} (h : RB g orig dp wlab e acc {} [] u) : RB g orig dp' wlab e acc {} [] u :=
  RB.thaw hdp hlam h ⟨rfl, ⟨[], by simp⟩, le_refl _, .refl _, .nil⟩

end Net
end SL2
end LambdaEval
