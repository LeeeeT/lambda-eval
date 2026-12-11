import LambdaEval.Proofs.SL2.SimCopy0

/-!
# Promoting a Depth-0 `Δ⁰` to a `Δ¹`

`RB.promote`: if `f` is a depth-0 `Δ⁰`, every readback derivation of `g` gives one of the net in
which `f` is a `Δ¹` with a fresh origin `o'` (still at depth 0). An old crossing of `f` freezes the
stack and records `orig f`. The new crossing freezes it and also pushes `(o', b)`. Since the
crossing is recorded, no path crosses `f` twice, so the push is fresh.

After the crossing every stack has `(o', b)` inserted just above the frozen stack `Q` it had
there (`Ins`). Binder lookups do not notice:

* two snapshots taken after the crossing differ from their old versions by the same insertion,
  and `Q` cancels;
* a depth-0 snapshot taken before the crossing is frozen, so it is a suffix of `Q`, and it matches
  in both derivations, unless the old match is exact, which happens only when nothing was pushed
  since the crossing, and then the most recent such snapshot wins in both;
* a depth-1 lookup is exact, so its snapshot was taken after the crossing.

With `RB.thaw` and `stepCopyLam_RB` this gives `Δ⁰ ⋈ λ`.
-/

set_option linter.unusedSectionVars false

namespace LambdaEval
namespace SL2

open EAL1 (Label LTerm)

theorem List.suffix_cancel {α : Type} {a b c : List α} : a ++ c <:+ b ++ c ↔ a <:+ b := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, by rw [← List.append_assoc] at ht; exact List.append_cancel_right ht⟩
  · rintro ⟨t, rfl⟩; exact ⟨t, by simp⟩

namespace Net

/-- `f` made a `Δ¹`. -/
def promote (g : Net) (f : NodeId) : Net := { g with kind := Function.update g.kind f (.fan true) }

@[simp] theorem promote_get (g : Net) (f : NodeId) (e : Endpoint) : (g.promote f).get e = g.get e :=
  rfl
@[simp] theorem promote_size (g : Net) (f : NodeId) : (g.promote f).size = g.size := rfl
theorem promote_kind_ne {g : Net} {f i : NodeId} (h : i ≠ f) : (g.promote f).kind i = g.kind i := by
  simp [promote, Function.update_apply, h]
@[simp] theorem promote_kind_self (g : Net) (f : NodeId) : (g.promote f).kind f = .fan true := by
  simp [promote]

/-! ## The insertion relation -/

/-- The stack `S` of the promoted derivation and `S'` of the old one, after the crossing. The
crossing started epoch `c` with frozen stack `Q`; the entry `e` sits just above `Q`, active while the
epoch is still `c`. The old record has `of` where the crossing was, above the record `W`. -/
structure Ins (c : Nat) (e : Ent) (Q : List Ent) (of : Nat) (W : List Nat) (S S' : LStks) : Prop where
  ep : S.ep = S'.ep
  le : c ≤ S'.ep
  cur : S'.ep = c → S'.fr = Q ∧ S.fr = Q ∧ S.s1 = S'.s1 ++ [e]
  old : S'.ep ≠ c → S.s1 = S'.s1 ∧ ∃ R, S'.fr = R ++ Q ∧ S.fr = R ++ e :: Q
  vz : ∃ V, S'.vz = V ++ of :: W ∧ S.vz = V ++ W

namespace Ins

variable {c : Nat} {e : Ent} {Q : List Ent} {of : Nat} {W : List Nat} {S S' : LStks}

theorem all (h : Ins c e Q of W S S') : ∃ P, S'.all = P ++ Q ∧ S.all = P ++ e :: Q := by
  by_cases hc : S'.ep = c
  · obtain ⟨h1, h2, h3⟩ := h.cur hc
    exact ⟨S'.s1, by simp [LStks.all, h1], by simp [LStks.all, h2, h3]⟩
  · obtain ⟨h1, R, h2, h3⟩ := h.old hc
    exact ⟨S'.s1 ++ R, by simp [LStks.all, h2], by simp [LStks.all, h1, h3]⟩

theorem orig1 (h : Ins c e Q of W S S') : ∀ o, o ∈ S.orig1 → o ∈ S'.orig1 ∨ o = e.1 := by
  intro o ho
  obtain ⟨P, h1, h2⟩ := h.all
  simp only [LStks.orig1, h2, List.map_append, List.map_cons, List.mem_append, List.mem_cons] at ho
  simp only [LStks.orig1, h1, List.map_append, List.mem_append]
  rcases ho with ho | ho | ho
  · exact Or.inl (Or.inl ho)
  · exact Or.inr ho
  · exact Or.inl (Or.inr ho)

theorem vz_sub (h : Ins c e Q of W S S') : ∀ o, o ∈ S.vz → o ∈ S'.vz := by
  intro o ho
  obtain ⟨V, h1, h2⟩ := h.vz
  rw [h2] at ho; rw [h1]
  simp only [List.mem_append, List.mem_cons] at ho ⊢
  tauto

theorem of_mem (h : Ins c e Q of W S S') : of ∈ S'.vz := by
  obtain ⟨V, h1, -⟩ := h.vz; rw [h1]; simp

theorem push (h : Ins c e Q of W S S') (x : Ent) :
    Ins c e Q of W (S.push true x) (S'.push true x) := by
  refine ⟨h.ep, h.le, fun hc => ?_, fun hc => ?_, h.vz⟩
  · obtain ⟨h1, h2, h3⟩ := h.cur hc
    exact ⟨h1, h2, by simp [LStks.push, h3]⟩
  · obtain ⟨h1, h2⟩ := h.old hc
    exact ⟨by simp [LStks.push, h1], h2⟩

theorem pop {x : Ent} {S₀' : LStks} (h : Ins c e Q of W S (S₀'.push true x)) :
    ∃ S₀, S = S₀.push true x ∧ Ins c e Q of W S₀ S₀' := by
  have hep := h.ep; have hle := h.le; have hvz := h.vz
  simp only [LStks.push, ite_true] at hep hle hvz
  by_cases hc : S₀'.ep = c
  · obtain ⟨h1, h2, h3⟩ := h.cur (by simpa [LStks.push] using hc)
    simp only [LStks.push, ite_true, List.cons_append] at h1 h3
    refine ⟨{ S with s1 := S₀'.s1 ++ [e] }, ?_, hep, hle, fun _ => ⟨h1, h2, rfl⟩,
      fun h' => absurd hc h', hvz⟩
    obtain ⟨s1, fr, ep, vz⟩ := S
    simp only at h3; simp [LStks.push, h3]
  · obtain ⟨h1, h2⟩ := h.old (by simpa [LStks.push] using hc)
    simp only [LStks.push, ite_true] at h1 h2
    refine ⟨{ S with s1 := S₀'.s1 }, ?_, hep, hle, fun h' => absurd h' hc, fun _ => ⟨rfl, h2⟩, hvz⟩
    obtain ⟨s1, fr, ep, vz⟩ := S
    simp only at h1; simp [LStks.push, h1]

theorem freeze (h : Ins c e Q of W S S') : Ins c e Q of W S.freeze S'.freeze := by
  refine ⟨by simp [LStks.freeze, h.ep], by simp [LStks.freeze]; have := h.le; omega,
    fun hc => by simp [LStks.freeze] at hc; have := h.le; omega, fun _ => ⟨rfl, ?_⟩,
    by simpa [LStks.freeze] using h.vz⟩
  by_cases hc : S'.ep = c
  · obtain ⟨h1, h2, h3⟩ := h.cur hc
    exact ⟨S'.s1, by simp [LStks.freeze, h1], by simp [LStks.freeze, h2, h3]⟩
  · obtain ⟨h1, R, h2, h3⟩ := h.old hc
    exact ⟨S'.s1 ++ R, by simp [LStks.freeze, h2], by simp [LStks.freeze, h1, h3]⟩

theorem fz (h : Ins c e Q of W S S') (d : Bool) : Ins c e Q of W (S.fz d) (S'.fz d) := by
  cases d
  · exact h.freeze
  · exact h

theorem note (h : Ins c e Q of W S S') (b : Bool) (o : Nat) :
    Ins c e Q of W (S.note b o) (S'.note b o) := by
  cases b
  · obtain ⟨V, h1, h2⟩ := h.vz
    exact ⟨h.ep, h.le, h.cur, h.old, ⟨o :: V, by simp [LStks.note, h1], by simp [LStks.note, h2]⟩⟩
  · exact h

theorem det {S₁ S₂ : LStks} (h₁ : Ins c e Q of W S₁ S') (h₂ : Ins c e Q of W S₂ S') : S₁ = S₂ := by
  have hep : S₁.ep = S₂.ep := by rw [h₁.ep, h₂.ep]
  obtain ⟨V₁, a1, a2⟩ := h₁.vz
  obtain ⟨V₂, b1, b2⟩ := h₂.vz
  have hV : V₁ = V₂ := List.append_cancel_right (by rw [← a1, ← b1])
  have hvz : S₁.vz = S₂.vz := by rw [a2, b2, hV]
  by_cases hc : S'.ep = c
  · obtain ⟨-, c2, c3⟩ := h₁.cur hc
    obtain ⟨-, d2, d3⟩ := h₂.cur hc
    obtain ⟨s1, fr, ep, vz⟩ := S₁; obtain ⟨s1', fr', ep', vz'⟩ := S₂
    simp_all
  · obtain ⟨c1, R₁, c2, c3⟩ := h₁.old hc
    obtain ⟨d1, R₂, d2, d3⟩ := h₂.old hc
    have hR : R₁ = R₂ := List.append_cancel_right (by rw [← c2, ← d2])
    obtain ⟨s1, fr, ep, vz⟩ := S₁; obtain ⟨s1', fr', ep', vz'⟩ := S₂
    simp_all

theorem inj {S₁' S₂' : LStks} (h₁ : Ins c e Q of W S S₁') (h₂ : Ins c e Q of W S S₂') :
    S₁' = S₂' := by
  have hep : S₁'.ep = S₂'.ep := by rw [← h₁.ep, ← h₂.ep]
  obtain ⟨V₁, a1, a2⟩ := h₁.vz
  obtain ⟨V₂, b1, b2⟩ := h₂.vz
  have hV : V₁ = V₂ := List.append_cancel_right (by rw [← a2, ← b2])
  have hvz : S₁'.vz = S₂'.vz := by rw [a1, b1, hV]
  by_cases hc : S₁'.ep = c
  · obtain ⟨c1, -, c3⟩ := h₁.cur hc
    obtain ⟨d1, -, d3⟩ := h₂.cur (by rw [← hep]; exact hc)
    have hs : S₁'.s1 = S₂'.s1 := List.append_cancel_right (by rw [← c3, ← d3])
    obtain ⟨s1, fr, ep, vz⟩ := S₁'; obtain ⟨s1', fr', ep', vz'⟩ := S₂'
    simp_all
  · obtain ⟨c1, R₁, c2, c3⟩ := h₁.old hc
    obtain ⟨d1, R₂, d2, d3⟩ := h₂.old (by rw [← hep]; exact hc)
    have hR : R₁ = R₂ := List.append_cancel_right (by rw [← c3, ← d3])
    obtain ⟨s1, fr, ep, vz⟩ := S₁'; obtain ⟨s1', fr', ep', vz'⟩ := S₂'
    simp_all

/-- Branch bits: the insertion cancels in suffix and equality tests between two related stacks. -/
theorem bits {E E' T T' : LStks} (hE : Ins c e Q of W E E') (hT : Ins c e Q of W T T') :
    (E.all <:+ T.all ↔ E'.all <:+ T'.all) ∧
    (E.all = T.all ↔ E'.all = T'.all) := by
  obtain ⟨P, h1, h2⟩ := hE.all
  obtain ⟨P', h3, h4⟩ := hT.all
  rw [h1, h2, h3, h4]
  refine ⟨by rw [List.suffix_cancel, List.suffix_cancel], ?_⟩
  constructor
  · intro h; rw [List.append_cancel_right h]
  · intro h; rw [List.append_cancel_right h]

end Ins

/-! ## Lookups on appended binder lists -/

theorem lookupExact_append {l : NodeId} {st : Stks} :
    ∀ (a b : List (NodeId × Stks)) (i : Nat),
      lookupExact l st (a ++ b) i = (lookupExact l st a i).or (lookupExact l st b (i + a.length))
  | [], b, i => by simp [lookupExact]
  | (l', st') :: rest, b, i => by
    simp only [List.cons_append, lookupExact]
    split
    · rfl
    · rw [lookupExact_append rest b (i + 1)]; simp [Nat.add_assoc, Nat.add_comm 1]

theorem lookupSuffix_append {l : NodeId} {st : Stks} :
    ∀ (a b : List (NodeId × Stks)) (i : Nat),
      lookupSuffix l st (a ++ b) i = (lookupSuffix l st a i).or (lookupSuffix l st b (i + a.length))
  | [], b, i => by simp [lookupSuffix]
  | (l', st') :: rest, b, i => by
    simp only [List.cons_append, lookupSuffix]
    split
    · rfl
    · rw [lookupSuffix_append rest b (i + 1)]; simp [Nat.add_assoc, Nat.add_comm 1]

theorem lookupExactL_append {l : NodeId} {st : LStks} :
    ∀ (a b : List (NodeId × LStks)) (i : Nat),
      lookupExactL l st (a ++ b) i = (lookupExactL l st a i).or (lookupExactL l st b (i + a.length))
  | [], b, i => by simp [lookupExactL]
  | (l', st') :: rest, b, i => by
    simp only [List.cons_append, lookupExactL]
    split
    · rfl
    · rw [lookupExactL_append rest b (i + 1)]; simp [Nat.add_assoc, Nat.add_comm 1]

theorem stripBs_append (a b : List (NodeId × LStks)) : stripBs (a ++ b) = stripBs a ++ stripBs b := by
  simp [stripBs]

theorem stripBs_length (a : List (NodeId × LStks)) : (stripBs a).length = a.length := by
  simp [stripBs]

theorem strip_eq (S : LStks) : S.bools.strip = ⟨[], S.all⟩ := rfl

/-! ## Frozen snapshots -/

/-- Every snapshot is no later than the stack after it (epoch, frozen part), and a depth-0
snapshot has nothing active. -/
inductive FrInv (dp : NodeId → Bool) : LStks → List (NodeId × LStks) → Prop
  | nil {S} : FrInv dp S []
  | cons {S E : LStks} {l : NodeId} {rest : List (NodeId × LStks)} :
      E.ep ≤ S.ep → E.fr <:+ S.fr → (dp l = false → E.s1 = []) → FrInv dp E rest →
      FrInv dp S ((l, E) :: rest)

namespace FrInv

variable {dp : NodeId → Bool}

theorem mono {S T : LStks} {bs : List (NodeId × LStks)} (h : FrInv dp S bs) (h1 : S.ep ≤ T.ep)
    (h2 : S.fr <:+ T.fr) : FrInv dp T bs := by
  cases h with
  | nil => exact .nil
  | cons a1 a2 a3 a4 => exact .cons (le_trans a1 h1) (a2.trans h2) a3 a4

theorem fr_sub {S : LStks} {bs : List (NodeId × LStks)} (h : FrInv dp S bs) :
    ∀ p ∈ bs, p.2.ep ≤ S.ep ∧ p.2.fr <:+ S.fr := by
  induction h with
  | nil => simp
  | cons a1 a2 _ _ ih =>
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨a1, a2⟩
    · obtain ⟨b1, b2⟩ := ih p hp; exact ⟨le_trans b1 a1, b2.trans a2⟩

theorem dp0 {S : LStks} {bs : List (NodeId × LStks)} (h : FrInv dp S bs) :
    ∀ p ∈ bs, dp p.1 = false → p.2.s1 = [] := by
  induction h with
  | nil => simp
  | cons _ _ a3 _ ih =>
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact a3
    · exact ih p hp

theorem push {S : LStks} {bs : List (NodeId × LStks)} (h : FrInv dp S bs) (lvl : Bool) (x : Ent) :
    FrInv dp (S.push lvl x) bs :=
  h.mono (by cases lvl <;> rfl) (by cases lvl <;> exact List.suffix_refl _)

theorem pop {S₀ : LStks} {bs : List (NodeId × LStks)} {x : Ent} (h : FrInv dp (S₀.push true x) bs) :
    FrInv dp S₀ bs := h.mono (le_refl _) (List.suffix_refl _)

theorem fz {S : LStks} {bs : List (NodeId × LStks)} (h : FrInv dp S bs) (d : Bool) :
    FrInv dp (S.fz d) bs := by
  cases d
  · exact h.mono (by simp [LStks.freeze]) (by simp [LStks.freeze])
  · exact h

theorem note {S : LStks} {bs : List (NodeId × LStks)} (h : FrInv dp S bs) (b : Bool) (o : Nat) :
    FrInv dp (S.note b o) bs := h.mono (by simp) (by simp)

theorem enter {S : LStks} {bs : List (NodeId × LStks)} (h : FrInv dp S bs) (l : NodeId) :
    FrInv dp (S.fz (dp l)) ((l, S.fz (dp l)) :: bs) :=
  .cons (le_refl _) (List.suffix_refl _) (fun hd => by rw [hd]; rfl) (h.fz _)

theorem drop {S : LStks} : ∀ {a b : List (NodeId × LStks)}, FrInv dp S (a ++ b) → ∃ X, FrInv dp X b
  | [], _, h => ⟨S, h⟩
  | _ :: _, _, .cons _ _ _ h => drop h

end FrInv

/-! ## Lookup transfer pieces -/

theorem stripBs_cons (p : NodeId × LStks) (r : List (NodeId × LStks)) :
    stripBs (p :: r) = (p.1, p.2.bools.strip) :: stripBs r := rfl

theorem lookupExact_some_mem {l : NodeId} {st : Stks} :
    ∀ {L : List (NodeId × Stks)} {i j : Nat}, lookupExact l st L i = some j →
      ∃ p ∈ L, p.1 = l ∧ p.2 = st
  | [], _, _, h => by simp [lookupExact] at h
  | (l', st') :: rest, i, j, h => by
    unfold lookupExact at h
    split at h
    · rename_i hc; exact ⟨_, List.mem_cons_self .., hc.1, hc.2⟩
    · obtain ⟨p, hp, hq⟩ := lookupExact_some_mem h
      exact ⟨p, List.mem_cons_of_mem _ hp, hq⟩

theorem lookupExactL_some_mem {l : NodeId} {st : LStks} :
    ∀ {L : List (NodeId × LStks)} {i j : Nat}, lookupExactL l st L i = some j →
      ∃ p ∈ L, p.1 = l ∧ p.2 = st
  | [], _, _, h => by simp [lookupExactL] at h
  | (l', st') :: rest, i, j, h => by
    unfold lookupExactL at h
    split at h
    · rename_i hc; exact ⟨_, List.mem_cons_self .., hc.1, hc.2⟩
    · obtain ⟨p, hp, hq⟩ := lookupExactL_some_mem h
      exact ⟨p, List.mem_cons_of_mem _ hp, hq⟩

theorem lookupExact_isSome {l : NodeId} {st : Stks} :
    ∀ {L : List (NodeId × Stks)} {i : Nat}, (∃ p ∈ L, p.1 = l ∧ p.2 = st) →
      ∃ j, lookupExact l st L i = some j
  | [], _, ⟨p, hp, _⟩ => by simp at hp
  | (l', st') :: rest, i, ⟨p, hp, hq⟩ => by
    unfold lookupExact
    split
    · exact ⟨_, rfl⟩
    · rename_i hc
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact absurd hq hc
      · exact lookupExact_isSome ⟨p, hp, hq⟩

theorem stks_strip_eq {a b : LStks} :
    a.bools.strip = b.bools.strip ↔ a.all = b.all := by
  rw [strip_eq, strip_eq]; simp

theorem stks_strip_suffix {a b : LStks} :
    (a.bools.strip.s0 <:+ b.bools.strip.s0 ∧ a.bools.strip.s1 <:+ b.bools.strip.s1) ↔
      a.all <:+ b.all := by
  rw [strip_eq, strip_eq]; simp

section Post

variable {c : Nat} {e : Ent} {Q : List Ent} {of : Nat} {W : List Nat} {l : NodeId}

/-- Related snapshot lists. -/
abbrev NewRel (c : Nat) (e : Ent) (Q : List Ent) (of : Nat) (W : List Nat) :
    List (NodeId × LStks) → List (NodeId × LStks) → Prop :=
  List.Forall₂ (fun p p' => p.1 = p'.1 ∧ Ins c e Q of W p.2 p'.2)

theorem new_exact {T T' : LStks} (hT : Ins c e Q of W T T') :
    ∀ {new new'}, NewRel c e Q of W new new' → ∀ i,
      lookupExact l T.bools.strip (stripBs new) i = lookupExact l T'.bools.strip (stripBs new') i := by
  intro new new' hF
  induction hF with
  | nil => intro i; rfl
  | @cons p p' r r' hp _ ih =>
    intro i
    rw [stripBs_cons, stripBs_cons]
    unfold lookupExact
    rw [ih (i + 1)]
    have hc : (p.1 = l ∧ p.2.bools.strip = T.bools.strip) ↔
        (p'.1 = l ∧ p'.2.bools.strip = T'.bools.strip) := by
      rw [stks_strip_eq, stks_strip_eq, (hp.2.bits hT).2, hp.1]
    by_cases h : p'.1 = l ∧ p'.2.bools.strip = T'.bools.strip
    · rw [if_pos (hc.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hc.mp h')), if_neg h]

theorem new_suffix {T T' : LStks} (hT : Ins c e Q of W T T') :
    ∀ {new new'}, NewRel c e Q of W new new' → ∀ i,
      lookupSuffix l T.bools.strip (stripBs new) i = lookupSuffix l T'.bools.strip (stripBs new') i := by
  intro new new' hF
  induction hF with
  | nil => intro i; rfl
  | @cons p p' r r' hp _ ih =>
    intro i
    rw [stripBs_cons, stripBs_cons]
    unfold lookupSuffix
    rw [ih (i + 1)]
    have hc : (p.1 = l ∧ p.2.bools.strip.s0 <:+ T.bools.strip.s0 ∧
          p.2.bools.strip.s1 <:+ T.bools.strip.s1) ↔
        (p'.1 = l ∧ p'.2.bools.strip.s0 <:+ T'.bools.strip.s0 ∧
          p'.2.bools.strip.s1 <:+ T'.bools.strip.s1) := by
      rw [stks_strip_suffix, stks_strip_suffix, (hp.2.bits hT).1, hp.1]
    by_cases h : p'.1 = l ∧ p'.2.bools.strip.s0 <:+ T'.bools.strip.s0 ∧
        p'.2.bools.strip.s1 <:+ T'.bools.strip.s1
    · rw [if_pos (hc.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hc.mp h')), if_neg h]

theorem new_exactL {T T' : LStks} (hT : Ins c e Q of W T T') :
    ∀ {new new'}, NewRel c e Q of W new new' → ∀ i,
      lookupExactL l T new i = lookupExactL l T' new' i := by
  intro new new' hF
  induction hF with
  | nil => intro i; rfl
  | @cons p p' r r' hp _ ih =>
    intro i
    obtain ⟨l₁, E⟩ := p; obtain ⟨l₁', E'⟩ := p'
    obtain ⟨h1, hE⟩ := hp
    simp only at h1 hE; subst h1
    unfold lookupExactL
    rw [ih (i + 1)]
    have hc : (l₁ = l ∧ E = T) ↔ (l₁ = l ∧ E' = T') := by
      constructor
      · rintro ⟨a, rfl⟩; exact ⟨a, hE.inj hT⟩
      · rintro ⟨a, rfl⟩; exact ⟨a, hE.det hT⟩
    by_cases h : l₁ = l ∧ E' = T'
    · rw [if_pos (hc.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hc.mp h')), if_neg h]

theorem old_exactL_none {T : LStks} {old : List (NodeId × LStks)} (hold : ∀ p ∈ old, p.2.ep < c)
    (hT : c ≤ T.ep) : ∀ i, lookupExactL l T old i = none := by
  intro i
  cases h : lookupExactL l T old i with
  | none => rfl
  | some j =>
    obtain ⟨p, hp, -, hq⟩ := lookupExactL_some_mem h
    have := hold p hp; rw [hq] at this; omega

/-- An old snapshot of `l` (depth 0) is a suffix of `Q`. -/
abbrev OldL (l : NodeId) (Q : List Ent) (old : List (NodeId × LStks)) : Prop :=
  ∀ p ∈ old, p.1 = l → p.2.s1 = [] ∧ p.2.fr <:+ Q

theorem OldL.all {old : List (NodeId × LStks)} (h : OldL l Q old) :
    ∀ p ∈ old, p.1 = l → p.2.all <:+ Q := by
  intro p hp hl; obtain ⟨h1, h2⟩ := h p hp hl
  simpa [LStks.all, h1] using h2

theorem old_exact_none {T : LStks} {P : List Ent} {old : List (NodeId × LStks)} (h : OldL l Q old)
    (hT : T.all = P ++ e :: Q) : ∀ i, lookupExact l T.bools.strip (stripBs old) i = none := by
  intro i
  cases hx : lookupExact l T.bools.strip (stripBs old) i with
  | none => rfl
  | some j =>
    obtain ⟨q, hq, hql, hqe⟩ := lookupExact_some_mem hx
    simp only [stripBs, List.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    have hs := (h.all p hp hql).length_le
    have := congrArg List.length (stks_strip_eq.mp hqe)
    simp only [List.length_map, hT, List.length_append, List.length_cons] at this
    omega

theorem old_suffix_eq {T T' : LStks} {old : List (NodeId × LStks)} (h : OldL l Q old)
    (h1 : Q <:+ T.all) (h2 : Q <:+ T'.all) :
    ∀ i, lookupSuffix l T.bools.strip (stripBs old) i =
      lookupSuffix l T'.bools.strip (stripBs old) i := by
  induction old with
  | nil => intro i; rfl
  | cons p r ih =>
    intro i
    rw [stripBs_cons]
    unfold lookupSuffix
    have hr : OldL l Q r := fun q hq => h q (List.mem_cons_of_mem _ hq)
    rw [ih hr (i + 1)]
    by_cases hl : p.1 = l
    · have ha := h.all p (List.mem_cons_self ..) hl
      rw [if_pos ⟨hl, stks_strip_suffix.mpr (ha.trans h1)⟩,
        if_pos ⟨hl, stks_strip_suffix.mpr (ha.trans h2)⟩]
    · rw [if_neg (fun h' => hl h'.1), if_neg (fun h' => hl h'.1)]

theorem old_exact_suffix {dp : NodeId → Bool} {T' : LStks} :
    ∀ {X : LStks} {old : List (NodeId × LStks)}, FrInv dp X old → OldL l Q old →
      Q <:+ T'.all → ∀ {i j}, lookupExact l T'.bools.strip (stripBs old) i = some j →
      lookupSuffix l T'.bools.strip (stripBs old) i = some j := by
  intro X old hF
  induction hF with
  | nil => intro _ _ i j h; simp [stripBs, lookupExact] at h
  | @cons S E l₁ rest a1 a2 a3 hr ih =>
    intro hO hQ i j h
    have hO' : OldL l Q rest := fun q hq => hO q (List.mem_cons_of_mem _ hq)
    rw [stripBs_cons] at h ⊢
    unfold lookupExact at h
    unfold lookupSuffix
    by_cases hl : l₁ = l
    · have ha := hO.all _ (List.mem_cons_self ..) hl
      simp only at ha
      rw [if_pos ⟨hl, stks_strip_suffix.mpr (ha.trans hQ)⟩]
      split at h
      · exact h
      · rename_i hne
        exfalso; apply hne; refine ⟨hl, ?_⟩
        obtain ⟨q, hq, hql, hqe⟩ := lookupExact_some_mem h
        simp only [stripBs, List.mem_map] at hq
        obtain ⟨p, hp, rfl⟩ := hq
        simp only at hql hqe
        have hpe := (hO p (List.mem_cons_of_mem _ hp) hql).1
        have hEs := (hO _ (List.mem_cons_self ..) hl).1
        have hsub : p.2.all <:+ E.all := by
          have := (hr.fr_sub p hp).2
          simp only at hEs
          simpa [LStks.all, hpe, hEs] using this
        have hlen := congrArg List.length (stks_strip_eq.mp hqe)
        have hEQ := ha.length_le
        have hTQ := hQ.length_le
        have heq : p.2.all = E.all := hsub.eq_of_length (by have := hsub.length_le; omega)
        rw [stks_strip_eq, ← heq]; exact stks_strip_eq.mp hqe
    · rw [if_neg (fun h' => hl h'.1)]
      rw [if_neg (fun h' => hl h'.1)] at h
      exact ih hO' hQ h

end Post

section Post2

variable {c : Nat} {e : Ent} {Q : List Ent} {of : Nat} {W : List Nat} {l : NodeId}

theorem new_suffix_none {T' : LStks} (hP : T'.all = Q) :
    ∀ {new new'}, NewRel c e Q of W new new' → ∀ i,
      lookupExact l T'.bools.strip (stripBs new') i = none →
      lookupSuffix l T'.bools.strip (stripBs new') i = none := by
  intro new new' hF
  induction hF with
  | nil => intro i _; rfl
  | @cons p p' r r' hp _ ih =>
    intro i hx
    rw [stripBs_cons] at hx ⊢
    unfold lookupExact at hx
    unfold lookupSuffix
    split at hx
    · cases hx
    rename_i hne
    rw [if_neg, ih (i + 1) hx]
    rintro ⟨hl, hs⟩
    apply hne
    refine ⟨hl, stks_strip_eq.mpr ?_⟩
    obtain ⟨P, h1, -⟩ := hp.2.all
    have hs' := stks_strip_suffix.mp hs
    rw [h1, hP] at hs' ⊢
    have := hs'.length_le
    simp only [List.map_append, List.length_append, List.length_map] at this
    have hP0 : P = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [hP0]

end Post2

/-- The promotion relation: before the crossing, identical; after it, `Ins`, with the binder list
split into snapshots taken after the crossing (related) and before it (shared). -/
inductive PRel (dp : NodeId → Bool) (o' of : Nat) :
    LStks → List (NodeId × LStks) → LStks → List (NodeId × LStks) → Prop
  | pre {S bs} : o' ∉ S.orig1 → FrInv dp S bs → PRel dp o' of S bs S bs
  | post {S S' : LStks} {c : Nat} {b : Bool} {Q : List Ent} {W : List Nat}
      {new new' old : List (NodeId × LStks)} :
      Ins c (o', b) Q of W S S' → NewRel c (o', b) Q of W new new' →
      (∀ p ∈ old, p.2.ep < c ∧ (dp p.1 = false → p.2.s1 = [] ∧ p.2.fr <:+ Q)) →
      FrInv dp S' (new' ++ old) →
      PRel dp o' of S (new ++ old) S' (new' ++ old)

/-- **Lookups transfer.** -/
theorem PRel.lookup {dp : NodeId → Bool} {o' of : Nat} {S S' : LStks}
    {bs bs' : List (NodeId × LStks)} (h : PRel dp o' of S bs S' bs') {l : NodeId} {idx : Nat}
    (hl : lookupBinder l S'.bools.strip (stripBs bs') = some idx)
    (hx : dp l = true → lookupExactL l S' bs' 0 = some idx) :
    lookupBinder l S.bools.strip (stripBs bs) = some idx ∧
      (dp l = true → lookupExactL l S bs 0 = some idx) := by
  cases h with
  | pre => exact ⟨hl, hx⟩
  | @post _ c b Q W new new' old hI hN hold hF =>
    have hlen : new.length = new'.length := hN.length_eq
    have hold1 : ∀ p ∈ old, p.2.ep < c := fun p hp => (hold p hp).1
    have hL : ∀ T, c ≤ T.ep → ∀ i, lookupExactL l T old i = none :=
      fun T hT i => old_exactL_none hold1 hT i
    unfold lookupBinder at hl ⊢
    rw [stripBs_append, lookupExact_append, lookupSuffix_append, stripBs_length] at hl ⊢
    rw [new_exact hI hN, new_suffix hI hN, hlen]
    cases hdl : dp l
    · -- depth 0: old snapshots of `l` are frozen suffixes of `Q`
      refine ⟨?_, fun h => by cases h⟩
      have hO : OldL l Q old := fun p hp hpl => (hold p hp).2 (by rw [hpl]; exact hdl)
      obtain ⟨P, h1, h2⟩ := hI.all
      have hQ' : Q <:+ S'.all := by rw [h1]; exact List.suffix_append _ _
      have hQ : Q <:+ S.all := by rw [h2]; exact (List.suffix_cons _ _).trans (List.suffix_append _ _)
      rw [old_exact_none hO h2, old_suffix_eq hO hQ hQ']
      cases hN' : lookupExact l S'.bools.strip (stripBs new') 0 with
      | some j => rw [hN'] at hl; simpa using hl
      | none =>
        rw [hN'] at hl
        simp only [Option.none_or] at hl ⊢
        cases hO' : lookupExact l S'.bools.strip (stripBs old) (0 + new'.length) with
        | none => rw [hO'] at hl; simpa using hl
        | some j =>
          rw [hO'] at hl
          simp only at hl
          -- an old exact match: nothing was pushed since the crossing
          obtain ⟨X, hX⟩ := hF.drop
          have hs := old_exact_suffix hX hO hQ' hO'
          obtain ⟨q, hq, hql, hqe⟩ := lookupExact_some_mem hO'
          simp only [stripBs, List.mem_map] at hq
          obtain ⟨p, hp, rfl⟩ := hq
          have hpa := hO.all p hp hql
          have hlen' := congrArg List.length (stks_strip_eq.mp hqe)
          have hP0 : P = [] := by
            have := hpa.length_le; rw [h1] at hlen'
            simp only [List.length_append] at hlen'
            exact List.eq_nil_of_length_eq_zero (by omega)
          rw [new_suffix_none (by rw [h1, hP0]; rfl) hN 0 hN', hs]
          simpa using hl
    · -- depth 1: the exact snapshot was taken after the crossing
      have hx' := hx hdl
      rw [lookupExactL_append, hL S' hI.le, Option.or_none] at hx'
      have hS : c ≤ S.ep := by rw [hI.ep]; exact hI.le
      refine ⟨?_, fun _ => by rw [lookupExactL_append, hL S hS, Option.or_none,
        new_exactL hI hN, hx']⟩
      obtain ⟨p, hp, hpl, hpe⟩ := lookupExactL_some_mem hx'
      obtain ⟨j, hj⟩ := lookupExact_isSome (L := stripBs new') (i := 0) (st := S'.bools.strip)
        (l := l) ⟨(p.1, p.2.bools.strip), List.mem_map_of_mem hp, hpl, by rw [hpe]⟩
      rw [hj] at hl ⊢
      simpa using hl

namespace PRel

variable {dp : NodeId → Bool} {o' of : Nat} {S S' : LStks} {bs bs' : List (NodeId × LStks)}

theorem fz (h : PRel dp o' of S bs S' bs') (d : Bool) : PRel dp o' of (S.fz d) bs (S'.fz d) bs' := by
  cases h with
  | pre h1 h2 => exact .pre (by rw [LStks.orig1_fz]; exact h1) (h2.fz d)
  | post h1 h2 h3 h4 => exact .post (h1.fz d) h2 h3 (h4.fz d)

theorem note (h : PRel dp o' of S bs S' bs') (b : Bool) (o : Nat) :
    PRel dp o' of (S.note b o) bs (S'.note b o) bs' := by
  cases h with
  | pre h1 h2 => exact .pre (by rw [LStks.orig1_note]; exact h1) (h2.note b o)
  | post h1 h2 h3 h4 => exact .post (h1.note b o) h2 h3 (h4.note b o)

theorem push (h : PRel dp o' of S bs S' bs') (lvl : Bool) (x : Ent) (hx : x.1 ≠ o') :
    PRel dp o' of (S.push lvl x) bs (S'.push lvl x) bs' := by
  cases lvl
  · exact h
  cases h with
  | pre h1 h2 =>
    refine .pre ?_ (h2.push true x)
    simp only [LStks.orig1_push_true, List.mem_cons, not_or]; exact ⟨Ne.symm hx, h1⟩
  | post h1 h2 h3 h4 => exact .post (h1.push x) h2 h3 (h4.push true x)

theorem pop {x : Ent} {S₀' : LStks} (h : PRel dp o' of S bs (S₀'.push true x) bs') :
    ∃ S₀, S = S₀.push true x ∧ PRel dp o' of S₀ bs S₀' bs' := by
  cases h with
  | pre h1 h2 =>
    refine ⟨S₀', rfl, .pre ?_ h2.pop⟩
    rw [LStks.orig1_push_true] at h1; exact fun h => h1 (List.mem_cons_of_mem _ h)
  | post h1 h2 h3 h4 =>
    obtain ⟨S₀, rfl, h1'⟩ := h1.pop
    exact ⟨S₀, rfl, .post h1' h2 h3 h4.pop⟩

theorem enter (h : PRel dp o' of S bs S' bs') (l : NodeId) :
    PRel dp o' of (S.fz (dp l)) ((l, S.fz (dp l)) :: bs) (S'.fz (dp l)) ((l, S'.fz (dp l)) :: bs') := by
  cases h with
  | pre h1 h2 => exact .pre (by rw [LStks.orig1_fz]; exact h1) (h2.enter l)
  | post h1 h2 h3 h4 =>
    rw [← List.cons_append, ← List.cons_append]
    exact .post (h1.fz _) (.cons ⟨rfl, h1.fz _⟩ h2) h3 (by rw [List.cons_append]; exact h4.enter l)

theorem orig1 (h : PRel dp o' of S bs S' bs') {o : Nat} (ho : o ≠ o') (hn : o ∉ S'.orig1) :
    o ∉ S.orig1 := by
  cases h with
  | pre => exact hn
  | post h1 =>
    intro hm
    rcases h1.orig1 o hm with h | h
    · exact hn h
    · exact ho h

theorem vz (h : PRel dp o' of S bs S' bs') {o : Nat} (hn : o ∉ S'.vz) : o ∉ S.vz := by
  cases h with
  | pre => exact hn
  | post h1 => exact fun hm => hn (h1.vz_sub o hm)

/-- The crossing of the promoted fan. -/
theorem crossf (h : PRel dp o' of S bs S' bs') (hz : of ∉ S'.vz) (b : Bool) :
    o' ∉ S.orig1 ∧ PRel dp o' of ⟨[(o', b)], S.s1 ++ S.fr, S.ep + 1, S.vz⟩ bs
      ⟨[], S'.s1 ++ S'.fr, S'.ep + 1, of :: S'.vz⟩ bs' := by
  cases h with
  | post h1 => exact absurd h1.of_mem hz
  | pre h1 h2 =>
    refine ⟨h1, ?_⟩
    have hm : FrInv dp ⟨[], S.s1 ++ S.fr, S.ep + 1, of :: S.vz⟩ bs :=
      h2.mono (by simp) (by simp)
    have hold : ∀ p ∈ bs, p.2.ep < S.ep + 1 ∧
        (dp p.1 = false → p.2.s1 = [] ∧ p.2.fr <:+ S.s1 ++ S.fr) := fun p hp => by
      obtain ⟨a1, a2⟩ := h2.fr_sub p hp
      exact ⟨by omega, fun hd => ⟨h2.dp0 p hp hd, a2.trans (List.suffix_append _ _)⟩⟩
    have hI : Ins (S.ep + 1) (o', b) (S.s1 ++ S.fr) of S.vz ⟨[(o', b)], S.s1 ++ S.fr, S.ep + 1, S.vz⟩
        ⟨[], S.s1 ++ S.fr, S.ep + 1, of :: S.vz⟩ :=
      ⟨rfl, le_refl _, fun _ => ⟨rfl, rfl, rfl⟩, fun h => absurd rfl h, ⟨[], rfl, rfl⟩⟩
    have := PRel.post (dp := dp) (new := []) (new' := []) hI .nil hold (by simpa using hm)
    simpa using this

end PRel

/-- **Promotion.** -/
theorem RB.promote {g : Net} {orig : NodeId → Nat} {dp : NodeId → Bool} {wlab : Endpoint → Label}
    {f : NodeId} {o' : Nat} (hf : g.kind f = .fan false) (hdf : dp f = false)
    (ho' : ∀ i, g.kind i ≠ .dead → orig i ≠ o') :
    ∀ {e acc S' bs' u}, RB g orig dp wlab e acc S' bs' u →
      ∀ {S bs}, PRel dp o' (orig f) S bs S' bs' →
        RB (g.promote f) (Function.update orig f o') dp wlab e acc S bs u := by
  have hne : ∀ {i : NodeId} {k : Kind}, g.kind i = k → k ≠ .fan false → i ≠ f :=
    fun hk hk' h => hk' (by rw [← hk, h, hf])
  have hor : ∀ {i : NodeId}, i ≠ f → Function.update orig f o' i = orig i :=
    fun h => Function.update_of_ne h _ _
  have ho : ∀ {i : NodeId} {k : Kind}, g.kind i = k → k ≠ .dead → orig i ≠ o' :=
    fun hk hk' => ho' _ (by rw [hk]; exact hk')
  intro e acc S' bs' u h
  induction h with
  | @lam_prin e acc cs bs b hk hp _ ih =>
    intro S bs₀ hr
    exact .lam_prin (by rw [promote_kind_ne (hne hk (by simp))]; exact hk) hp (ih (hr.enter _))
  | @lam_var e acc cs bs idx hk hp hl hlx =>
    intro S bs₀ hr
    obtain ⟨a, b⟩ := hr.lookup hl hlx
    exact .lam_var (by rw [promote_kind_ne (hne hk (by simp))]; exact hk) hp a b
  | app hk hp _ _ ihf iha =>
    intro S bs₀ hr
    exact .app (by rw [promote_kind_ne (hne hk (by simp))]; exact hk) hp (ihf (hr.fz _))
      (iha (hr.fz _))
  | @fan_aux e acc cs bs u lvl b hk he hn hz _ ih =>
    intro S bs₀ hr
    by_cases hef : e.node = f
    · have hl : lvl = false := by rw [hef, hf] at hk; cases hk; rfl
      subst hl
      have hd : dp e.node = false := by rw [hef]; exact hdf
      have ho1 : orig e.node = orig f := by rw [hef]
      obtain ⟨hfr, hrel⟩ := hr.crossf (by rw [← ho1]; exact hz rfl hd) b
      refine .fan_aux (lvl := true) (by rw [hef]; exact promote_kind_self g f) he
        (fun _ => by rw [hef, Function.update_self]; exact hfr) (fun h => by cases h) ?_
      have := ih (S := ⟨[(o', b)], S.s1 ++ S.fr, S.ep + 1, S.vz⟩) (bs := bs₀)
        (by simp only [LStks.fz, LStks.push, LStks.note, hd, ho1, Bool.false_or]; exact hrel)
      simp only [LStks.fz, LStks.push, LStks.note, hd, hdf, Bool.or_false, hef, Function.update_self,
        LStks.freeze, Bool.true_or, if_true, if_false, Bool.false_eq_true]
      rw [hef] at this
      exact this
    · refine .fan_aux (by rw [promote_kind_ne hef]; exact hk) he
        (fun hl => by rw [hor hef]; exact hr.orig1 (ho hk (by simp)) (hn hl))
        (fun hl hd => by rw [hor hef]; exact hr.vz (hz hl hd)) ?_
      rw [hor hef]
      exact ih (((hr.fz _).push lvl _ (ho hk (by simp))).note _ _)
  | @fan_prin e acc cs bs u b hk hp hd _ ih =>
    intro S bs₀ hr
    have hef := hne hk (by simp)
    obtain ⟨S₀, rfl, hr₀⟩ := hr.pop
    have := RB.fan_prin (g := g.promote f) (orig := Function.update orig f o') (dp := dp)
      (wlab := wlab) (b := b) (by rw [promote_kind_ne hef]; exact hk) hp hd (ih hr₀)
    rwa [hor hef] at this
  | @sel_aux e acc cs bs u b hk hp hn _ ih =>
    intro S bs₀ hr
    have hef := hne hk (by simp)
    refine .sel_aux (by rw [promote_kind_ne hef]; exact hk) hp
      (by rw [hor hef]; exact hr.orig1 (ho hk (by simp)) hn) ?_
    rw [hor hef]
    exact ih ((hr.fz _).push true _ (ho hk (by simp)))
  | @sel_prin e acc cs bs u b hk hp hd _ ih =>
    intro S bs₀ hr
    have hef := hne hk (by simp)
    obtain ⟨S₀, rfl, hr₀⟩ := hr.pop
    have := RB.sel_prin (g := g.promote f) (orig := Function.update orig f o') (dp := dp)
      (wlab := wlab) (b := b) (by rw [promote_kind_ne hef]; exact hk) hp hd (ih hr₀)
    rwa [hor hef] at this
  | wire_prin hk hp _ ih =>
    intro S bs₀ hr
    exact .wire_prin (by rw [promote_kind_ne (hne hk (by simp))]; exact hk) hp (ih (hr.fz _))
  | wire_aux hk hp _ ih =>
    intro S bs₀ hr
    exact .wire_aux (by rw [promote_kind_ne (hne hk (by simp))]; exact hk) hp (ih (hr.fz _))

/-! ## `Δ⁰ ⋈ λ` -/

theorem le_foldr_max (h : Nat → Nat) : ∀ {L : List Nat} {i : Nat}, i ∈ L →
    h i ≤ L.foldr (fun j m => max (h j) m) 0
  | [], _, hm => absurd hm List.not_mem_nil
  | a :: r, i, hm => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hm with rfl | hm
    · exact le_max_left _ _
    · exact le_trans (le_foldr_max h hm) (le_max_right _ _)

theorem promote_active {g : Net} {f : NodeId} (hf : g.kind f = .fan false) (e : Endpoint) :
    (g.promote f).Active e ↔ g.Active e := by
  unfold Active
  by_cases h : e.node = f
  · rw [h, promote_kind_self, hf]; simp only [promote_size]
    cases e.port <;> rfl
  · rw [promote_kind_ne h]; rfl

theorem promote_wf {g : Net} {f : NodeId} (hg : g.WellFormed) (hf : g.kind f = .fan false) :
    (g.promote f).WellFormed := by
  have hf0 : f ≠ 0 := fun h => by rw [h, hg.root_kind] at hf; cases hf
  refine ⟨hg.root_pos, by rw [promote_kind_ne (Ne.symm hf0)]; exact hg.root_kind, fun i hi => ?_,
    fun i hi => ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_⟩
  · by_cases h : i = f
    · rw [h, promote_kind_self] at hi; cases hi
    · rw [promote_kind_ne h] at hi; exact hg.root_unique i hi
  · have hfl := (nd_of_kind hg hf (by simp)).1
    have : i ≠ f := fun h => by subst h; exact absurd hi (Nat.not_le.mpr hfl)
    rw [promote_kind_ne this]; exact hg.dead_above i hi
  · rw [promote_active hf] at he ⊢; exact hg.target_active e he
  · rw [promote_active hf] at he; exact hg.no_self_loop e he
  · rw [promote_active hf] at he; exact hg.symm e he

theorem promote_replace {g : Net} {f : NodeId} {D : List NodeId} {K : List Kind}
    {I bm : List (Endpoint × Endpoint)} (hD : f ∈ D) :
    (g.promote f).replace D K I bm = g.replace D K I bm := by
  unfold replace
  simp only [promote_size, promote_get]
  congr 1
  funext i
  by_cases h1 : i ∈ D
  · simp [h1]
  · have hif : i ≠ f := fun h => h1 (by rw [h]; exact hD)
    simp [h1, promote_kind_ne hif]

theorem promote_stepCopy {g : Net} {f x : NodeId} (hxf : x ≠ f) :
    (g.promote f).stepCopy f x = g.stepCopy f x := by
  unfold stepCopy
  rw [promote_kind_ne hxf, promote_size]
  exact promote_replace (by simp)

/-- **`Δ⁰ ⋈ λ` preserves the readback**, for a depth-0 `Δ⁰` and a depth-1 `λ`. The new `Δ¹`s get a
fresh origin; the ghost depth changes only at the killed copier. -/
theorem stepCopy0Lam_RB {g : Net} {orig : NodeId → Nat} {dp : NodeId → Bool}
    {wlab : Endpoint → Label} {f x : NodeId} (hg : g.WellFormed) (hf : g.kind f = .fan false)
    (hx : g.kind x = .lam) (hp : g.PairHyp f x) (hdf : dp f = false) (hdx : dp x = true)
    (hdn : ∀ i, g.size ≤ i → dp i = true) {u : LTerm}
    (hrb : RB g orig dp wlab (g.get (P 0)) (wlab (P 0)) {} [] u) :
    ∃ orig' dp' wlab', (∀ i, i ≠ f → dp' i = dp i) ∧
      RB (g.stepCopy f x) orig' dp' wlab' ((g.stepCopy f x).get (P 0)) (wlab' (P 0)) {} [] u := by
  have hxf : x ≠ f := fun h => by rw [h, hf] at hx; cases hx
  -- a fresh origin
  obtain ⟨o', ho'⟩ : ∃ o', ∀ i, g.kind i ≠ .dead → orig i ≠ o' :=
    ⟨(List.range g.size).foldr (fun j m => max (orig j) m) 0 + 1, fun i hi => by
      have hil := lt_size_of_kind' hg hi
      exact Nat.ne_of_lt (Nat.lt_succ_of_le (le_foldr_max orig (List.mem_range.mpr hil)))⟩
  -- promote, then thaw
  have h1 := RB.promote (f := f) (o' := o') hf hdf ho' hrb (.pre (by simp [LStks.orig1, LStks.all]) .nil)
  have h2 := RB.thaw_root (dp' := Function.update dp f true)
    (fun i hi => by by_cases h : i = f <;> simp [Function.update_apply, h, hi])
    (fun i hi => by
      have : i ≠ f := fun h => by rw [h, promote_kind_self] at hi; cases hi
      simp [Function.update_apply, this]) h1
  have C : CLCtx (g.promote f) f x :=
    ⟨promote_wf hg hf, promote_kind_self g f, by rw [promote_kind_ne hxf]; exact hx,
      ⟨hp.ne, hp.pu, hp.pv⟩⟩
  have hfl := (nd_of_kind hg hf (by simp)).1
  have hup : ∀ i, g.size ≤ i → Function.update dp f true i = true := fun i hi => by
    have : i ≠ f := fun h => by subst h; exact absurd hi (Nat.not_le.mpr hfl)
    simp [Function.update_apply, this, hdn i hi]
  have h3 := C.stepCopyLam_RB (by simp) (by simp [Function.update_apply, hxf, hdx])
    (fun i => hup _ (Nat.le_add_right _ _)) (hup _ (Nat.le_add_right _ _))
    (hup _ (Nat.le_add_right _ _)) h2
  rw [promote_stepCopy hxf] at h3
  exact ⟨_, _, _, fun i hi => by simp [Function.update_apply, hi], h3⟩

end Net
end SL2
end LambdaEval
