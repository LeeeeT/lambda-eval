import LambdaEval.Proofs.SL2.SimPromote
import LambdaEval.Proofs.SL2.LTermSubst

/-!
# Inserting binder entries into a derivation

`RB.weaken`: a derivation stays a derivation when a list `B'` of binder entries is inserted
between the entries it pushed itself (`Bx`) and the ones it started with (`bs0`), with its free
variables shifted past `B'`. This needs that `B'` cannot capture a lookup:

* every entry of `B'` is a depth-1 binder (depth-0 lookups then never see `B'`);
* all of `B'` lies in one epoch `E`, no entry of `bs0` is later than `E`, and the derivation
  starts in epoch `E` or later;
* no entry of `B'` has the same node, epoch and entries as an entry of `bs0`.

An exact lookup that reaches `bs0` then finds a snapshot in epoch `E` equal to the current stack,
and the last condition says `B'` has no such snapshot. In the β simulation, `B'` is the binder list
of a redex body and the last condition comes from `RB.not_cycle`.
-/

namespace LambdaEval
namespace SL2
namespace Net

open EAL1 (Label LTerm)

/-! ## Lookup arithmetic -/

theorem lookupExact_add {l : NodeId} {st : Stks} :
    ∀ (L : List (NodeId × Stks)) (i k : Nat),
      lookupExact l st L (i + k) = (lookupExact l st L i).map (· + k)
  | [], _, _ => rfl
  | (l', st') :: rest, i, k => by
    unfold lookupExact
    split
    · rfl
    · rw [show i + k + 1 = (i + 1) + k by omega]; exact lookupExact_add rest (i + 1) k

theorem lookupSuffix_add {l : NodeId} {st : Stks} :
    ∀ (L : List (NodeId × Stks)) (i k : Nat),
      lookupSuffix l st L (i + k) = (lookupSuffix l st L i).map (· + k)
  | [], _, _ => rfl
  | (l', st') :: rest, i, k => by
    unfold lookupSuffix
    split
    · rfl
    · rw [show i + k + 1 = (i + 1) + k by omega]; exact lookupSuffix_add rest (i + 1) k

theorem lookupExactL_add {l : NodeId} {st : LStks} :
    ∀ (L : List (NodeId × LStks)) (i k : Nat),
      lookupExactL l st L (i + k) = (lookupExactL l st L i).map (· + k)
  | [], _, _ => rfl
  | (l', st') :: rest, i, k => by
    unfold lookupExactL
    split
    · rfl
    · rw [show i + k + 1 = (i + 1) + k by omega]; exact lookupExactL_add rest (i + 1) k

theorem lookupExact_bound {l : NodeId} {st : Stks} :
    ∀ {L : List (NodeId × Stks)} {i j : Nat}, lookupExact l st L i = some j →
      i ≤ j ∧ j < i + L.length
  | [], _, _, h => by simp [lookupExact] at h
  | (l', st') :: rest, i, j, h => by
    unfold lookupExact at h
    split at h
    · cases h; simp
    · have := lookupExact_bound h; simp only [List.length_cons]; omega

theorem lookupSuffix_bound {l : NodeId} {st : Stks} :
    ∀ {L : List (NodeId × Stks)} {i j : Nat}, lookupSuffix l st L i = some j →
      i ≤ j ∧ j < i + L.length
  | [], _, _, h => by simp [lookupSuffix] at h
  | (l', st') :: rest, i, j, h => by
    unfold lookupSuffix at h
    split at h
    · cases h; simp
    · have := lookupSuffix_bound h; simp only [List.length_cons]; omega

theorem lookupExactL_bound {l : NodeId} {st : LStks} :
    ∀ {L : List (NodeId × LStks)} {i j : Nat}, lookupExactL l st L i = some j →
      i ≤ j ∧ j < i + L.length
  | [], _, _, h => by simp [lookupExactL] at h
  | (l', st') :: rest, i, j, h => by
    unfold lookupExactL at h
    split at h
    · cases h; simp
    · have := lookupExactL_bound h; simp only [List.length_cons]; omega

theorem lookupExact_eq_none {l : NodeId} {st : Stks} {L : List (NodeId × Stks)} {i : Nat}
    (h : ∀ p ∈ L, p.1 = l → p.2 ≠ st) : lookupExact l st L i = none := by
  cases hx : lookupExact l st L i with
  | none => rfl
  | some j => obtain ⟨p, hp, h1, h2⟩ := lookupExact_some_mem hx; exact absurd h2 (h p hp h1)

theorem lookupExactL_eq_none {l : NodeId} {st : LStks} {L : List (NodeId × LStks)} {i : Nat}
    (h : ∀ p ∈ L, p.1 = l → p.2 ≠ st) : lookupExactL l st L i = none := by
  cases hx : lookupExactL l st L i with
  | none => rfl
  | some j => obtain ⟨p, hp, h1, h2⟩ := lookupExactL_some_mem hx; exact absurd h2 (h p hp h1)

theorem lookupSuffix_some_mem {l : NodeId} {st : Stks} :
    ∀ {L : List (NodeId × Stks)} {i j : Nat}, lookupSuffix l st L i = some j → ∃ p ∈ L, p.1 = l
  | [], _, _, h => by simp [lookupSuffix] at h
  | (l', st') :: rest, i, j, h => by
    unfold lookupSuffix at h
    split at h
    · rename_i hc; exact ⟨_, List.mem_cons_self .., hc.1⟩
    · obtain ⟨p, hp, hq⟩ := lookupSuffix_some_mem h
      exact ⟨p, List.mem_cons_of_mem _ hp, hq⟩

theorem lookupSuffix_eq_none {l : NodeId} {st : Stks} {L : List (NodeId × Stks)} {i : Nat}
    (h : ∀ p ∈ L, p.1 ≠ l) : lookupSuffix l st L i = none := by
  cases hx : lookupSuffix l st L i with
  | none => rfl
  | some j => obtain ⟨p, hp, h1⟩ := lookupSuffix_some_mem hx; exact absurd h1 (h p hp)

theorem mem_stripBs {p : NodeId × Stks} {L : List (NodeId × LStks)} (h : p ∈ stripBs L) :
    ∃ q ∈ L, p = (q.1, q.2.bools.strip) := by
  simp only [stripBs, List.mem_map] at h
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨q, hq, rfl⟩

/-! ## Weakening -/

section Weaken

variable {dp : NodeId → Bool} {E : Nat} {B' bs0 : List (NodeId × LStks)}

/-- The insertion conditions. -/
structure WeakOK (dp : NodeId → Bool) (E : Nat) (B' bs0 : List (NodeId × LStks)) : Prop where
  dp1 : ∀ p ∈ B', dp p.1 = true
  ep : ∀ p ∈ B', p.2.ep = E
  late : ∀ q ∈ bs0, q.2.ep ≤ E
  ne : ∀ p ∈ B', ∀ q ∈ bs0, p.1 = q.1 → p.2.ep = q.2.ep → p.2.all ≠ q.2.all

/-- A depth-1 exact match in `bs0` is in epoch `E`, and `B'` has no snapshot with its entries. -/
theorem WeakOK.no_exact (h : WeakOK dp E B' bs0) {m : NodeId} {T : LStks} (hE : E ≤ T.ep)
    {i j : Nat} (hx : lookupExactL m T bs0 i = some j) :
    ∀ p ∈ B', p.1 = m → p.2.all ≠ T.all := by
  intro p hp hpm hpa
  obtain ⟨q, hq, hqm, hqT⟩ := lookupExactL_some_mem hx
  have h1 := h.late q hq
  rw [hqT] at h1
  exact h.ne p hp q hq (by rw [hpm, hqm]) (by rw [h.ep p hp, hqT]; omega) (by rw [hpa, hqT])

theorem lookupExact_insert {l : NodeId} {st : Stks} {Bx B' bs0 : List (NodeId × Stks)}
    (hB : ∀ i, lookupExact l st B' i = none) :
    lookupExact l st (Bx ++ B' ++ bs0) 0 = (lookupExact l st (Bx ++ bs0) 0).map (Term.shiftRen B'.length Bx.length) := by
  rw [List.append_assoc, lookupExact_append, lookupExact_append B' bs0, hB, Option.none_or, lookupExact_append,
    lookupExact_add bs0 (0 + Bx.length) B'.length]
  cases hA : lookupExact l st Bx 0 with
  | some j =>
    have := lookupExact_bound hA
    simp [Term.shiftRen, show j < Bx.length by omega]
  | none =>
    cases hC : lookupExact l st bs0 (0 + Bx.length) with
    | none => rfl
    | some j =>
      have := lookupExact_bound hC
      simp [Term.shiftRen, show ¬ j < Bx.length by omega]

theorem lookupSuffix_insert {l : NodeId} {st : Stks} {Bx B' bs0 : List (NodeId × Stks)}
    (hB : ∀ i, lookupSuffix l st B' i = none) :
    lookupSuffix l st (Bx ++ B' ++ bs0) 0 = (lookupSuffix l st (Bx ++ bs0) 0).map (Term.shiftRen B'.length Bx.length) := by
  rw [List.append_assoc, lookupSuffix_append, lookupSuffix_append B' bs0, hB, Option.none_or, lookupSuffix_append,
    lookupSuffix_add bs0 (0 + Bx.length) B'.length]
  cases hA : lookupSuffix l st Bx 0 with
  | some j =>
    have := lookupSuffix_bound hA
    simp [Term.shiftRen, show j < Bx.length by omega]
  | none =>
    cases hC : lookupSuffix l st bs0 (0 + Bx.length) with
    | none => rfl
    | some j =>
      have := lookupSuffix_bound hC
      simp [Term.shiftRen, show ¬ j < Bx.length by omega]

theorem lookupExactL_insert {l : NodeId} {st : LStks} {Bx B' bs0 : List (NodeId × LStks)}
    (hB : ∀ i, lookupExactL l st B' i = none) :
    lookupExactL l st (Bx ++ B' ++ bs0) 0 = (lookupExactL l st (Bx ++ bs0) 0).map (Term.shiftRen B'.length Bx.length) := by
  rw [List.append_assoc, lookupExactL_append, lookupExactL_append B' bs0, hB, Option.none_or, lookupExactL_append,
    lookupExactL_add bs0 (0 + Bx.length) B'.length]
  cases hA : lookupExactL l st Bx 0 with
  | some j =>
    have := lookupExactL_bound hA
    simp [Term.shiftRen, show j < Bx.length by omega]
  | none =>
    cases hC : lookupExactL l st bs0 (0 + Bx.length) with
    | none => rfl
    | some j =>
      have := lookupExactL_bound hC
      simp [Term.shiftRen, show ¬ j < Bx.length by omega]

theorem Option.map_or' {α β} (f : α → β) (a b : Option α) :
    (a.map f).or (b.map f) = (a.or b).map f := by
  cases a <;> rfl

theorem lookupBinder_or (l : NodeId) (st : Stks) (bs : List (NodeId × Stks)) :
    lookupBinder l st bs = (lookupExact l st bs 0).or (lookupSuffix l st bs 0) := by
  unfold lookupBinder; cases lookupExact l st bs 0 <;> rfl

theorem shiftRen_lt {d c n : Nat} (h : n < c) : Term.shiftRen d c n = n := by
  simp [Term.shiftRen, h]

theorem strip_mem {L : List (NodeId × LStks)} {q : NodeId × LStks} (hq : q ∈ L) :
    (q.1, q.2.bools.strip) ∈ stripBs L := List.mem_map_of_mem hq

theorem weaken_lookup (h : WeakOK dp E B' bs0) {m : NodeId} {T : LStks} (hE : E ≤ T.ep)
    {Bx : List (NodeId × LStks)} {idx : Nat}
    (hl : lookupBinder m T.bools.strip (stripBs (Bx ++ bs0)) = some idx)
    (hx : dp m = true → lookupExactL m T (Bx ++ bs0) 0 = some idx) :
    lookupBinder m T.bools.strip (stripBs (Bx ++ B' ++ bs0)) =
        some (Term.shiftRen B'.length Bx.length idx) ∧
      (dp m = true → lookupExactL m T (Bx ++ B' ++ bs0) 0 =
        some (Term.shiftRen B'.length Bx.length idx)) := by
  have hsl : (stripBs B').length = B'.length := stripBs_length B'
  have hsx : (stripBs Bx).length = Bx.length := stripBs_length Bx
  rw [stripBs_append] at hl
  rw [stripBs_append, stripBs_append]
  cases hd : dp m with
  | false =>
    have hB0 : ∀ p ∈ stripBs B', p.1 ≠ m := fun p hp hpm => by
      obtain ⟨q, hq, rfl⟩ := mem_stripBs hp
      have := h.dp1 q hq; rw [hpm, hd] at this; cases this
    refine ⟨?_, fun h' => by cases h'⟩
    rw [lookupBinder_or] at hl ⊢
    rw [← hsl, ← hsx,
      lookupExact_insert (fun i => lookupExact_eq_none fun p hp hpm => absurd hpm (hB0 p hp)),
      lookupSuffix_insert (fun i => lookupSuffix_eq_none fun p hp => hB0 p hp),
      Option.map_or', hl]
    rfl
  | true =>
    have hx' := hx hd
    cases hL : lookupExactL m T Bx 0 with
    | some j =>
      rw [lookupExactL_append, hL] at hx'
      cases hx'
      have hb := lookupExactL_bound hL
      obtain ⟨q, hq, hqm, hqT⟩ := lookupExactL_some_mem hL
      obtain ⟨j', hj'⟩ := lookupExact_isSome (i := 0) (L := stripBs Bx) (l := m) (st := T.bools.strip)
        ⟨_, strip_mem hq, hqm, by rw [hqT]⟩
      rw [lookupBinder_or, lookupExact_append, hj'] at hl
      cases hl
      rw [shiftRen_lt (by omega)]
      refine ⟨?_, fun _ => ?_⟩
      · rw [lookupBinder_or, List.append_assoc, lookupExact_append, hj']; rfl
      · rw [List.append_assoc, lookupExactL_append, hL]; rfl
    | none =>
      rw [lookupExactL_append, hL, Option.none_or] at hx'
      have hno := h.no_exact hE hx'
      obtain ⟨q, hq, hqm, hqT⟩ := lookupExactL_some_mem hx'
      obtain ⟨x, hxs⟩ := lookupExact_isSome (i := 0) (L := stripBs Bx ++ stripBs bs0) (l := m)
        (st := T.bools.strip)
        ⟨_, List.mem_append_right _ (strip_mem hq), hqm, by rw [hqT]⟩
      rw [lookupBinder_or, hxs] at hl
      cases hl
      have hE1 : ∀ i, lookupExact m T.bools.strip (stripBs B') i = none := fun i =>
        lookupExact_eq_none fun p hp hpm hpT => by
          obtain ⟨q, hq, rfl⟩ := mem_stripBs hp
          exact hno q hq hpm (stks_strip_eq.mp hpT)
      have hE2 : ∀ i, lookupExactL m T B' i = none := fun i =>
        lookupExactL_eq_none fun p hp hpm hpT => hno p hp hpm (by rw [hpT])
      refine ⟨?_, fun _ => ?_⟩
      · rw [lookupBinder_or, ← hsl, ← hsx, lookupExact_insert hE1, hxs]; rfl
      · rw [lookupExactL_insert hE2, lookupExactL_append, hL, Option.none_or, hx']; rfl

theorem shift_lam' (l : Label) (t : LTerm) (d c : Nat) :
    (LTerm.lam l t).shift d c = .lam l (t.shift d (c + 1)) := by
  simp only [LTerm.shift, LTerm.rename]
  congr 2
  funext k; cases k with
  | zero => simp [Term.liftRen, Term.shiftRen]
  | succ r =>
    simp only [Term.liftRen, Term.shiftRen]
    by_cases hr : r < c
    · simp [hr]
    · simp [hr]; omega

theorem shift_app' (l : Label) (f a : LTerm) (d c : Nat) :
    (LTerm.app l f a).shift d c = .app l (f.shift d c) (a.shift d c) := rfl

@[simp] theorem LStks.ep_push (cs : LStks) (lvl : Bool) (x : Ent) : (cs.push lvl x).ep = cs.ep := by
  unfold LStks.push; split <;> rfl

theorem LStks.ep_fz (d : Bool) (cs : LStks) : cs.ep ≤ (cs.fz d).ep := by
  cases d <;> simp [LStks.freeze]

/-- **Weakening.** -/
theorem RB.weaken {g : Net} {orig : NodeId → Nat} {wlab : Endpoint → Label}
    (hW : WeakOK dp E B' bs0) {e : Endpoint} {acc : Label} {cs : LStks}
    {bs : List (NodeId × LStks)} {u : LTerm} (h : RB g orig dp wlab e acc cs bs u) :
    ∀ Bx, bs = Bx ++ bs0 → E ≤ cs.ep →
      RB g orig dp wlab e acc cs (Bx ++ B' ++ bs0) (u.shift B'.length Bx.length) := by
  induction h with
  | @lam_prin e acc cs bs b hk hp _ ih =>
    intro Bx hbs hE
    rw [shift_lam']
    refine .lam_prin hk hp ?_
    have := ih ((e.node, cs.fz (dp e.node)) :: Bx) (by rw [hbs]; rfl)
      (le_trans hE (LStks.ep_fz _ _))
    simpa using this
  | @lam_var e acc cs bs idx hk hp hl hx =>
    intro Bx hbs hE
    subst hbs
    obtain ⟨h1, h2⟩ := weaken_lookup hW hE hl hx
    exact .lam_var hk hp h1 h2
  | @app e acc cs bs f a hk hp _ _ ihf iha =>
    intro Bx hbs hE
    rw [shift_app']
    exact .app hk hp (ihf Bx hbs (le_trans hE (LStks.ep_fz _ _)))
      (iha Bx hbs (le_trans hE (LStks.ep_fz _ _)))
  | @fan_aux e acc cs bs u lvl b hk he hn hz _ ih =>
    intro Bx hbs hE
    exact .fan_aux hk he hn hz (ih Bx hbs (by simpa using le_trans hE (LStks.ep_fz _ _)))
  | @fan_prin e acc cs bs u b hk hp hd _ ih =>
    intro Bx hbs hE
    exact .fan_prin hk hp hd (ih Bx hbs (by simpa using hE))
  | @sel_aux e acc cs bs u b hk hp hn _ ih =>
    intro Bx hbs hE
    exact .sel_aux hk hp hn (ih Bx hbs (by simpa using le_trans hE (LStks.ep_fz _ _)))
  | @sel_prin e acc cs bs u b hk hp hd _ ih =>
    intro Bx hbs hE
    exact .sel_prin hk hp hd (ih Bx hbs (by simpa using hE))
  | @wire_prin e acc cs bs u hk hp _ ih =>
    intro Bx hbs hE
    exact .wire_prin hk hp (ih Bx hbs (le_trans hE (LStks.ep_fz _ _)))
  | @wire_aux e acc cs bs u hk hp _ ih =>
    intro Bx hbs hE
    exact .wire_aux hk hp (ih Bx hbs (le_trans hE (LStks.ep_fz _ _)))

end Weaken

end Net
end SL2
end LambdaEval
