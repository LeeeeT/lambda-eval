import LambdaEval.Proofs.SL2.BuildWF
import LambdaEval.Proofs.SL2.Readback

/-!
# The Initial Net Reads Back

`termToNet t` has a labelled readback derivation `RB` from the root, with one origin per node
(`orig i = i`), for any **monotone depth marking** of `t`: a mark on every `λ` and `@` such that
everything below a depth-1 node has depth 1. A contraction fan gets its binder's mark. The
marking is a `DTerm`; `buildDp` turns it into the depth function `dp` on the nodes of
`termToNet t`.

Why `RB` holds:
* the initial net has no level-1 node, so stack 1 stays empty and every binder snapshot strips to
  `⟨[], []⟩`; the stripped lookup finds the most recent visit, which is the de Bruijn index;
* between a depth-1 binder and its occurrences every node has depth 1, so nothing freezes and the
  exact lookup sees the same stacks;
* `vz` is empty at every term node; an occurrence climbs its variable's `Δ⁰` tree with strictly
  decreasing node ids (`Up`), so every `Δ⁰` origin it notes is fresh.
-/

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace LambdaEval
namespace SL2
namespace Net

open EAL1 (Label LTerm)

local macro "nomega" : tactic => `(tactic| ((try simp only [LambdaEval.SL2.NodeId] at *); omega))

/-! ## Frame lemmas -/

theorem wire_kind (g : Net) (a b : Endpoint) (i : NodeId) : (g.wire a b).kind i = g.kind i := rfl
theorem wire_size (g : Net) (a b : Endpoint) : (g.wire a b).size = g.size := rfl

theorem wireTree_frame : ∀ (ps : List Endpoint) (g : Net) (src e : Endpoint),
    e.node < g.size → e ≠ src → e ∉ ps → (wireTree g src ps).get e = g.get e
  | [], g, src, e, he, hs, _ => by
    simp only [wireTree]; rw [wire_get, if_neg (by intro c; subst c; simp [P, push_size] at he),
      if_neg hs, push_get]
  | [p], g, src, e, _, hs, hp => by
    simp only [wireTree]; rw [wire_get, if_neg (by simpa using hp), if_neg hs]
  | p :: q :: ps, g, src, e, he, hs, hp => by
    simp only [wireTree]
    simp only [List.mem_cons, not_or] at hp
    rw [wireTree_frame (q :: ps) _ _ e (by simp [wire_size, push_size]; nomega)
      (by intro c; subst c; simp [A2] at he) (by simp [hp.2.1, hp.2.2])]
    rw [wire_get, if_neg hp.1, if_neg (by intro c; subst c; simp [A1] at he), wire_get,
      if_neg (by intro c; subst c; simp [P] at he), if_neg hs, push_get]

theorem wireTree_size_le : ∀ (ps : List Endpoint) (g : Net) (src : Endpoint),
    g.size ≤ (wireTree g src ps).size
  | [], g, src => by simp [wireTree, wire_size, push_size]
  | [p], g, src => by simp [wireTree, wire_size]
  | p :: q :: ps, g, src => by
    simp only [wireTree]
    have := wireTree_size_le (q :: ps) (((g.push (.fan false)).wire src (P g.size)).wire (A1 g.size) p) (A2 g.size)
    simp only [wire_size, push_size] at this; nomega

theorem wireTree_kind : ∀ (ps : List Endpoint) (g : Net) (src : Endpoint) (i : NodeId),
    i < g.size → (wireTree g src ps).kind i = g.kind i
  | [], g, src, i, hi => by simp [wireTree, wire_kind, push_kind]; nomega
  | [p], g, src, i, hi => by simp [wireTree, wire_kind]
  | p :: q :: ps, g, src, i, hi => by
    simp only [wireTree]
    rw [wireTree_kind (q :: ps) _ _ i (by simp [wire_size, push_size]; nomega)]
    simp [wire_kind, push_kind]; nomega

theorem headD_eq_getD (l : List (List Endpoint)) : l.headD [] = l.getD 0 [] := by
  cases l <;> rfl

theorem tail_getD (l : List (List Endpoint)) (j : Nat) : l.tail.getD j [] = l.getD (j + 1) [] := by
  cases l <;> simp

theorem addOcc_getD (p : Endpoint) : ∀ (i : Nat) (occs : List (List Endpoint)) (j : Nat),
    (addOcc p i occs).getD j [] = if j = i ∧ i < occs.length then p :: occs.getD j [] else occs.getD j []
  | _, [], j => by simp [addOcc]
  | 0, xs :: rest, j => by cases j <;> simp [addOcc]
  | i + 1, xs :: rest, j => by
    cases j with
    | zero => simp [addOcc]
    | succ j =>
      simp only [addOcc, List.getD_cons_succ]; rw [addOcc_getD p i rest j]; simp

theorem build_size_le : ∀ (t : Term) (g : Net) (out : Endpoint) (occs : List (List Endpoint)),
    g.size ≤ (build g out occs t).1.size
  | .var i, g, out, occs => by simp [build]
  | .lam b, g, out, occs => by
    simp only [build]
    have h1 := build_size_le b ((g.push .lam).wire out (P g.size)) (A2 g.size) ([] :: occs)
    generalize build ((g.push .lam).wire out (P g.size)) (A2 g.size) ([] :: occs) b = r at h1
    obtain ⟨g2, occs2⟩ := r
    have h2 := wireTree_size_le (occs2.headD []).reverse g2 (A1 g.size)
    simp only [wire_size, push_size] at h1 ⊢; nomega
  | .app f a, g, out, occs => by
    simp only [build]
    have h1 := build_size_le f ((g.push .app).wire out (A1 g.size)) (P g.size) occs
    have h2 := build_size_le a (build ((g.push .app).wire out (A1 g.size)) (P g.size) occs f).1 (A2 g.size)
      (build ((g.push .app).wire out (A1 g.size)) (P g.size) occs f).2
    simp only [wire_size, push_size] at h1; nomega

theorem build_kind : ∀ (t : Term) (g : Net) (out : Endpoint) (occs : List (List Endpoint))
    (i : NodeId), i < g.size → (build g out occs t).1.kind i = g.kind i
  | .var _, g, out, occs, i, _ => by simp [build]
  | .lam b, g, out, occs, i, hi => by
    simp only [build]
    have h1 := build_size_le b ((g.push .lam).wire out (P g.size)) (A2 g.size) ([] :: occs)
    have h3 := build_kind b ((g.push .lam).wire out (P g.size)) (A2 g.size) ([] :: occs) i
      (by simp [wire_size, push_size]; nomega)
    generalize build ((g.push .lam).wire out (P g.size)) (A2 g.size) ([] :: occs) b = r at h1 h3
    obtain ⟨g2, occs2⟩ := r
    simp only [wire_size, push_size] at h1 ⊢
    rw [wireTree_kind _ _ _ i (by nomega), h3]
    simp [wire_kind, push_kind]; nomega
  | .app f a, g, out, occs, i, hi => by
    simp only [build]
    have h1 := build_size_le f ((g.push .app).wire out (A1 g.size)) (P g.size) occs
    simp only [wire_size, push_size] at h1
    rw [build_kind a _ _ _ i (by nomega), build_kind f _ _ _ i (by simp [wire_size, push_size]; nomega)]
    simp [wire_kind, push_kind]; nomega

theorem build_length : ∀ (t : Term) (g : Net) (out : Endpoint) (occs : List (List Endpoint)),
    (build g out occs t).2.length = occs.length
  | .var i, g, out, occs => by simp [build, length_addOcc]
  | .lam b, g, out, occs => by
    simp only [build]
    have := build_length b ((g.push .lam).wire out (P g.size)) (A2 g.size) ([] :: occs)
    simp only [List.length_cons] at this; simp [this]
  | .app f a, g, out, occs => by
    simp only [build]
    rw [build_length a, build_length f]

/-- Occurrence lists only grow. -/
theorem build_occ_mono : ∀ (t : Term) (g : Net) (out : Endpoint) (occs : List (List Endpoint))
    (p : Endpoint) (j : Nat), p ∈ occs.getD j [] → p ∈ (build g out occs t).2.getD j []
  | .var i, g, out, occs, p, j, hp => by
    simp only [build]; rw [addOcc_getD]; split <;> simp_all
  | .lam b, g, out, occs, p, j, hp => by
    simp only [build]; rw [tail_getD]
    exact build_occ_mono b _ _ _ p (j + 1) (by simpa using hp)
  | .app f a, g, out, occs, p, j, hp => by
    simp only [build]
    exact build_occ_mono a _ _ _ p j (build_occ_mono f _ _ _ p j hp)

/-- Occurrences recorded by `build`: old ones, `out`, or ports of the allocated nodes. -/
theorem build_occ_new : ∀ (t : Term) (g : Net) (out : Endpoint) (occs : List (List Endpoint))
    (p : Endpoint) (j : Nat), p ∈ (build g out occs t).2.getD j [] →
      p ∈ occs.getD j [] ∨ p = out ∨ (g.size ≤ p.node ∧ p.node < (build g out occs t).1.size)
  | .var i, g, out, occs, p, j, hp => by
    simp only [build] at hp ⊢; rw [addOcc_getD] at hp; split at hp
    · simp only [List.mem_cons] at hp; tauto
    · exact Or.inl hp
  | .lam b, g, out, occs, p, j, hp => by
    simp only [build] at hp ⊢
    rw [tail_getD] at hp
    have h1 := build_size_le b ((g.push .lam).wire out (P g.size)) (A2 g.size) ([] :: occs)
    have hn := build_occ_new b ((g.push .lam).wire out (P g.size)) (A2 g.size) ([] :: occs) p (j + 1)
    generalize build ((g.push .lam).wire out (P g.size)) (A2 g.size) ([] :: occs) b = r at h1 hn hp
    obtain ⟨g2, occs2⟩ := r
    have h2 := wireTree_size_le (occs2.headD []).reverse g2 (A1 g.size)
    simp only [wire_size, push_size] at h1 hn ⊢
    rcases hn hp with h | h | h
    · exact Or.inl (by simpa using h)
    · subst h; exact Or.inr (Or.inr ⟨by simp only [A2]; nomega, by simp only [A2]; nomega⟩)
    · exact Or.inr (Or.inr ⟨by nomega, by nomega⟩)
  | .app f a, g, out, occs, p, j, hp => by
    simp only [build] at hp ⊢
    have h1 := build_size_le f ((g.push .app).wire out (A1 g.size)) (P g.size) occs
    have hf := build_occ_new f ((g.push .app).wire out (A1 g.size)) (P g.size) occs p j
    generalize build ((g.push .app).wire out (A1 g.size)) (P g.size) occs f = r at h1 hf hp
    obtain ⟨g2, occs2⟩ := r
    have h2 := build_size_le a g2 (A2 g.size) occs2
    simp only [wire_size, push_size] at h1 hf ⊢
    rcases build_occ_new a _ _ _ p j hp with h | h | h
    · rcases hf h with h' | h' | h'
      · exact Or.inl h'
      · subst h'; exact Or.inr (Or.inr ⟨by simp only [P]; nomega, by simp only [P]; nomega⟩)
      · exact Or.inr (Or.inr ⟨by nomega, by nomega⟩)
    · subst h
      exact Or.inr (Or.inr ⟨Nat.le_refl _, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1) h2⟩)
    · exact Or.inr (Or.inr ⟨by nomega, h.2⟩)

/-- What `build` changes: only `out` and the ports of the nodes it allocates. -/
theorem build_frame : ∀ (t : Term) (g : Net) (out : Endpoint) (occs : List (List Endpoint))
    (e : Endpoint), e.node < g.size → e ≠ out → (build g out occs t).1.get e = g.get e
  | .var i, g, out, occs, e, _, _ => by simp [build]
  | .lam b, g, out, occs, e, he, ho => by
    simp only [build]
    generalize hr : build ((g.push .lam).wire out (P g.size)) (A2 g.size) ([] :: occs) b = r
    obtain ⟨g2, occs2⟩ := r
    have hb := build_frame b ((g.push .lam).wire out (P g.size)) (A2 g.size) ([] :: occs) e
      (by simp [wire_size, push_size]; nomega) (by intro c; subst c; simp [A2] at he)
    rw [hr] at hb
    simp only at hb ⊢
    rw [wireTree_frame _ _ _ e (by
        have := build_size_le b ((g.push .lam).wire out (P g.size)) (A2 g.size) ([] :: occs)
        rw [hr] at this; simp [wire_size, push_size] at this; nomega)
      (by intro c; subst c; simp [A1] at he) ?_]
    · rw [hb, wire_get, if_neg (by intro c; subst c; simp [P] at he), if_neg ho, push_get]
    · intro hm
      have := build_occ_new b ((g.push .lam).wire out (P g.size)) (A2 g.size) ([] :: occs) e 0
      rw [hr] at this
      rcases this (by rw [← headD_eq_getD]; exact List.mem_reverse.mp hm) with h | h | h
      · simp at h
      · subst h; simp [A2] at he
      · simp [wire_size, push_size] at h; nomega
  | .app f a, g, out, occs, e, he, ho => by
    simp only [build]
    generalize hr : build ((g.push .app).wire out (A1 g.size)) (P g.size) occs f = r
    obtain ⟨g2, occs2⟩ := r
    have hf := build_frame f ((g.push .app).wire out (A1 g.size)) (P g.size) occs e
      (by simp [wire_size, push_size]; nomega) (by intro c; subst c; simp [P] at he)
    rw [hr] at hf
    have hsz := build_size_le f ((g.push .app).wire out (A1 g.size)) (P g.size) occs
    rw [hr] at hsz
    simp only at hf hsz ⊢
    rw [build_frame a g2 (A2 g.size) occs2 e (by simp [wire_size, push_size] at hsz; nomega)
      (by intro c; subst c; simp [A2] at he), hf, wire_get,
      if_neg (by intro c; subst c; simp [A1] at he), if_neg ho, push_get]

/-! ## Binder lookups on the initial stacks -/

theorem lookupExact_first {l : NodeId} : ∀ (bs : List (NodeId × LStks)) (k i : Nat),
    (∀ p ∈ bs, p.2.all = []) → (bs.map Prod.fst).Nodup → (bs.map Prod.fst)[i]? = some l →
    lookupExact l ⟨[], []⟩ (stripBs bs) k = some (k + i)
  | [], _, _, _, _, h => by simp at h
  | (l', c) :: rest, k, i, ha, hn, h => by
    have hc : c.all = [] := ha _ (List.mem_cons_self ..)
    simp only [stripBs, List.map_cons, lookupExact]
    cases i with
    | zero =>
      simp only [List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [LStks.bools, Stks.strip, hc]
    | succ i =>
      simp only [List.map_cons, List.getElem?_cons_succ] at h
      simp only [List.map_cons, List.nodup_cons] at hn
      have hne : l' ≠ l := fun c => hn.1 (c ▸ List.mem_of_getElem? h)
      rw [if_neg (fun c => hne c.1)]
      have := lookupExact_first rest (k + 1) i (fun p hp => ha p (List.mem_cons_of_mem _ hp)) hn.2 h
      rw [show stripBs rest = rest.map (fun p => (p.1, p.2.bools.strip)) from rfl] at this
      rw [this]; congr 1; omega

theorem lookupBinder_first {l : NodeId} {bs : List (NodeId × LStks)} {i : Nat}
    (ha : ∀ p ∈ bs, p.2.all = []) (hn : (bs.map Prod.fst).Nodup) (h : (bs.map Prod.fst)[i]? = some l) :
    lookupBinder l ⟨[], []⟩ (stripBs bs) = some i := by
  have := lookupExact_first bs 0 i ha hn h
  simp only [Nat.zero_add] at this
  simp [lookupBinder, this]

theorem lookupExactL_first {l : NodeId} {cs : LStks} : ∀ (bs : List (NodeId × LStks)) (k i : Nat),
    (bs.map Prod.fst).Nodup → bs[i]? = some (l, cs) → lookupExactL l cs bs k = some (k + i)
  | [], _, _, _, h => by simp at h
  | (l', c) :: rest, k, i, hn, h => by
    simp only [lookupExactL]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      simp only [List.map_cons, List.nodup_cons] at hn
      have hne : l' ≠ l := fun c => hn.1 (by
        subst c; exact List.mem_map.mpr ⟨_, List.mem_of_getElem? h, rfl⟩)
      rw [if_neg (fun c => hne c.1), lookupExactL_first rest (k + 1) i hn.2 h]; congr 1; omega

/-! ## Climbing a variable's `Δ⁰` tree -/

/-- `e` climbs a chain of `Δ⁰`s, all of the binder's depth and with node ids decreasing and below
`B`, up to the variable port of `l`. -/
inductive Up (G : Net) (dp : NodeId → Bool) (l : NodeId) : Nat → Endpoint → Prop
  | lam {B : Nat} : Up G dp l B (A1 l)
  | fan {B m : Nat} {b : Bool} : G.kind m = .fan false → dp m = dp l → m < B →
      Up G dp l m (G.get (P m)) → Up G dp l B (branch m b)

theorem Up.rb {G : Net} {dp : NodeId → Bool} {wlab : Endpoint → Label} {l : NodeId} {B : Nat}
    {e : Endpoint} (h : Up G dp l B e) (hl : G.kind l = .lam) {bs : List (NodeId × LStks)} {idx : Nat}
    (hlk : lookupBinder l ⟨[], []⟩ (stripBs bs) = some idx) :
    ∀ (acc : Label) (cs : LStks), cs.s1 = [] → cs.fr = [] → (∀ o ∈ cs.vz, B ≤ o) →
      (dp l = true → lookupExactL l cs bs 0 = some idx) →
      ∃ acc', RB G (fun i => i) dp wlab e acc cs bs (.var acc' idx) := by
  induction h with
  | lam =>
    intro acc cs h1 h2 _ hx
    refine ⟨acc, RB.lam_var hl rfl ?_ hx⟩
    simpa [A1, LStks.bools, Stks.strip, LStks.all, h1, h2] using hlk
  | @fan B m b hk hd hm _ ih =>
    intro acc cs h1 h2 hv hx
    obtain ⟨acc', r⟩ := ih (acc ++ wlab (P m))
      (((cs.fz (dp m)).push false (m, b)).note (false || dp m) m)
      (by cases dp m <;> simp [LStks.fz, LStks.freeze, LStks.push, h1])
      (by cases dp m <;> simp [LStks.fz, LStks.freeze, LStks.push, h1, h2])
      (by
        intro o ho
        cases hdm : dp m <;> simp [hdm, LStks.note, LStks.fz, LStks.freeze, LStks.push] at ho
        · rcases ho with rfl | ho
          · exact Nat.le_refl _
          · exact Nat.le_of_lt (Nat.lt_of_lt_of_le hm (hv o ho))
        · exact Nat.le_of_lt (Nat.lt_of_lt_of_le hm (hv o ho)))
      (by
        intro hdl
        have : dp m = true := hd.trans hdl
        simp only [this, LStks.fz_true, Bool.false_or, LStks.note_true]
        exact hx hdl)
    have hfa := @RB.fan_aux G (fun i => i) dp wlab (branch m b) acc cs bs (.var acc' idx) false b
    rw [branch_node] at hfa
    refine ⟨acc', hfa hk rfl (by simp) ?_ r⟩
    intro _ _ ho
    exact absurd (hv m ho) (by omega)

/-- Every occurrence wired by `wireTree` climbs to `src`, and from there (by `hsrc`) to the binder. -/
theorem wireTree_up (G : Net) (dp : NodeId → Bool) (l : NodeId) : ∀ (ps : List Endpoint) (g : Net)
    (src : Endpoint),
    (∀ e, (e ∈ ps ∨ (g.size ≤ e.node ∧ e.node < (wireTree g src ps).size)) →
      G.get e = (wireTree g src ps).get e) →
    (∀ i, g.size ≤ i → i < (wireTree g src ps).size → G.kind i = (wireTree g src ps).kind i) →
    (∀ i, g.size ≤ i → i < (wireTree g src ps).size → dp i = dp l) →
    (∀ p ∈ ps, p.node < g.size) → ps.Nodup →
    (∀ B, g.size ≤ B → Up G dp l B src) →
    ∀ p ∈ ps, ∃ B, Up G dp l B (G.get p)
  | [], _, _, _, _, _, _, _, _, p, hp => by simp at hp
  | [p], g, src, hG, _, _, _, _, hsrc, p', hp => by
    simp only [List.mem_singleton] at hp; subst hp
    refine ⟨g.size, ?_⟩
    rw [hG p' (Or.inl (by simp))]
    simp only [wireTree]; rw [wire_get, if_pos rfl]
    exact hsrc _ (Nat.le_refl _)
  | p :: q :: ps, g, src, hG, hK, hD, hps, hnd, hsrc, p', hp => by
    have hsz := wireTree_size_le (q :: ps) (((g.push (.fan false)).wire src (P g.size)).wire (A1 g.size) p)
      (A2 g.size)
    simp only [wire_size, push_size] at hsz
    simp only [wireTree] at hG hK hD
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    have hpn : p.node < g.size := hps p (by simp)
    -- the fan `n = g.size` and its principal port
    have hkn : G.kind g.size = .fan false := by
      rw [hK g.size (Nat.le_refl _) (by nomega), wireTree_kind _ _ _ _ (by simp [wire_size, push_size])]
      simp [wire_kind, push_kind]
    have hdn : dp g.size = dp l := hD g.size (Nat.le_refl _) (by nomega)
    have hPn : G.get (P g.size) = src := by
      rw [hG (P g.size) (Or.inr ⟨Nat.le_refl _, show g.size < _ by nomega⟩), wireTree_frame _ _ _ _ (by simp [P, wire_size, push_size])
        (by simp [P, A2]) (by
          intro c
          have := hps _ (List.mem_cons_of_mem _ c)
          simp [P] at this)]
      rw [wire_get, if_neg (by intro c; subst c; simp [P] at hpn), if_neg (by simp [P, A1]), wire_get,
        if_pos rfl]
    have hup : ∀ b : Bool, Up G dp l (g.size + 1) (branch g.size b) := fun b =>
      Up.fan hkn hdn (Nat.lt_succ_self _) (hPn ▸ hsrc _ (Nat.le_refl _))
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · refine ⟨g.size + 1, ?_⟩
      rw [hG p' (Or.inl (by simp)), wireTree_frame _ _ _ _ (by simp [wire_size, push_size]; nomega)
        (by intro c; subst c; simp [A2] at hpn) (by simp [hnd.1.1, hnd.1.2]), wire_get, if_pos rfl]
      simpa [branch] using hup false
    · refine wireTree_up G dp l (q :: ps) (((g.push (.fan false)).wire src (P g.size)).wire (A1 g.size) p) (A2 g.size) ?_ ?_ ?_ ?_ (List.nodup_cons.mpr hnd.2) ?_ p' (List.mem_cons.mpr hp)
      · intro e he
        exact hG e (by
          rcases he with he | he
          · exact Or.inl (List.mem_cons_of_mem _ he)
          · simp only [wire_size, push_size] at he; right; exact ⟨by nomega, he.2⟩)
      · intro i hi hi'; simp only [wire_size, push_size] at hi; exact hK i (by nomega) hi'
      · intro i hi hi'; simp only [wire_size, push_size] at hi; exact hD i (by nomega) hi'
      · intro p'' hp''; have := hps p'' (List.mem_cons_of_mem _ hp''); simp [wire_size, push_size]; nomega
      · intro B hB
        simp only [wire_size, push_size] at hB
        have := Up.fan (b := true) hkn hdn (show g.size < B by nomega) (hPn ▸ hsrc _ (Nat.le_refl _))
        simpa [branch] using this

/-! ## Depth markings -/

/-- A term with a depth mark (`true` = depth 1) on every `λ` and `@`. -/
inductive DTerm where
  | var (n : Nat)
  | lam (d : Bool) (b : DTerm)
  | app (d : Bool) (f a : DTerm)

def DTerm.erase : DTerm → Term
  | .var n => .var n
  | .lam _ b => .lam b.erase
  | .app _ f a => .app f.erase a.erase

/-- Monotone marking: below a depth-1 node (or inside a depth-1 region, `box`) every mark is `true`. -/
def DTerm.Mono : Bool → DTerm → Prop
  | _, .var _ => True
  | box, .lam d b => (box = true → d = true) ∧ DTerm.Mono (box || d) b
  | box, .app d f a => (box = true → d = true) ∧ DTerm.Mono (box || d) f ∧ DTerm.Mono (box || d) a

/-- The depth function of the nodes `build` allocates: a term node gets its mark, the fans (or
eraser) of a binder's variable get the binder's mark. Other nodes keep `dpf`. -/
def buildDp : Net → Endpoint → List (List Endpoint) → DTerm → (NodeId → Bool) → NodeId → Bool
  | _, _, _, .var _, dpf => dpf
  | g, out, occs, .lam d b, dpf => fun m =>
    if (build ((g.push .lam).wire out (P g.size)) (A2 g.size) ([] :: occs) b.erase).1.size ≤ m ∧
        m < (build g out occs (.lam b.erase)).1.size then d
    else buildDp ((g.push .lam).wire out (P g.size)) (A2 g.size) ([] :: occs) b
      (Function.update dpf g.size d) m
  | g, out, occs, .app d f a, dpf =>
    buildDp (build ((g.push .app).wire out (A1 g.size)) (P g.size) occs f.erase).1 (A2 g.size)
      (build ((g.push .app).wire out (A1 g.size)) (P g.size) occs f.erase).2 a
      (buildDp ((g.push .app).wire out (A1 g.size)) (P g.size) occs f (Function.update dpf g.size d))

theorem buildDp_out : ∀ (d : DTerm) (g : Net) (out : Endpoint) (occs : List (List Endpoint))
    (dpf : NodeId → Bool) (m : NodeId), (m < g.size ∨ (build g out occs d.erase).1.size ≤ m) →
    buildDp g out occs d dpf m = dpf m
  | .var _, _, _, _, _, _, _ => rfl
  | .lam d b, g, out, occs, dpf, m, hm => by
    have h1 := build_size_le b.erase ((g.push .lam).wire out (P g.size)) (A2 g.size) ([] :: occs)
    have h2 := build_size_le (.lam b.erase) g out occs
    simp only [wire_size, push_size] at h1
    have h3 : (build ((g.push .lam).wire out (P g.size)) (A2 g.size) ([] :: occs) b.erase).1.size ≤
        (build g out occs (.lam b.erase)).1.size := by
      simp only [build]
      exact wireTree_size_le _ _ _
    simp only [DTerm.erase] at hm
    simp only [buildDp]
    rw [if_neg (by rintro ⟨ha, hb⟩; rcases hm with hm | hm <;> nomega),
      buildDp_out b _ _ _ _ m (by rcases hm with hm | hm <;> [left; right] <;>
        (try simp only [wire_size, push_size]) <;> nomega),
      Function.update_of_ne (by rcases hm with hm | hm <;> nomega)]
  | .app d f a, g, out, occs, dpf, m, hm => by
    have h1 := build_size_le f.erase ((g.push .app).wire out (A1 g.size)) (P g.size) occs
    simp only [wire_size, push_size] at h1
    have h2 := build_size_le a.erase
      (build ((g.push .app).wire out (A1 g.size)) (P g.size) occs f.erase).1 (A2 g.size)
      (build ((g.push .app).wire out (A1 g.size)) (P g.size) occs f.erase).2
    simp only [buildDp]
    simp only [DTerm.erase, build] at hm
    rw [buildDp_out a _ _ _ _ m (by rcases hm with hm | hm <;> [left; right] <;> nomega),
      buildDp_out f _ _ _ _ m (by rcases hm with hm | hm <;> [left; right] <;>
        (try simp only [wire_size, push_size]) <;> nomega),
      Function.update_of_ne (by rcases hm with hm | hm <;> nomega)]

theorem buildDp_root_lam (d : Bool) (b : DTerm) (g : Net) (out : Endpoint)
    (occs : List (List Endpoint)) (dpf : NodeId → Bool) :
    buildDp g out occs (.lam d b) dpf g.size = d := by
  have h1 := build_size_le b.erase ((g.push .lam).wire out (P g.size)) (A2 g.size) ([] :: occs)
  simp only [wire_size, push_size] at h1
  simp only [buildDp]
  rw [if_neg (by rintro ⟨ha, -⟩; nomega),
    buildDp_out b _ _ _ _ _ (Or.inl (by simp [wire_size, push_size]))]
  simp

theorem buildDp_root_app (d : Bool) (f a : DTerm) (g : Net) (out : Endpoint)
    (occs : List (List Endpoint)) (dpf : NodeId → Bool) :
    buildDp g out occs (.app d f a) dpf g.size = d := by
  have h1 := build_size_le f.erase ((g.push .app).wire out (A1 g.size)) (P g.size) occs
  simp only [wire_size, push_size] at h1
  simp only [buildDp]
  rw [buildDp_out a _ _ _ _ _ (Or.inl (by nomega)),
    buildDp_out f _ _ _ _ _ (Or.inl (by simp [wire_size, push_size]))]
  simp

/-- Inside the allocated range, `buildDp` does not depend on the default. -/
theorem buildDp_indep : ∀ (d : DTerm) (g : Net) (out : Endpoint) (occs : List (List Endpoint))
    (dpf dpf' : NodeId → Bool) (m : NodeId), g.size ≤ m → m < (build g out occs d.erase).1.size →
    buildDp g out occs d dpf m = buildDp g out occs d dpf' m
  | .var _, g, _, _, _, _, m, h1, h2 => by simp [DTerm.erase, build] at h2; nomega
  | .lam d b, g, out, occs, dpf, dpf', m, h1, h2 => by
    by_cases hm : m = g.size
    · subst hm; rw [buildDp_root_lam, buildDp_root_lam]
    · simp only [DTerm.erase] at h2
      simp only [buildDp]
      split
      · rfl
      · rename_i hc
        have hlt : m < (build ((g.push .lam).wire out (P g.size)) (A2 g.size) ([] :: occs) b.erase).1.size := by
          by_contra c; exact hc ⟨by nomega, h2⟩
        exact buildDp_indep b _ _ _ _ _ m (by simp [wire_size, push_size]; nomega) hlt
  | .app d f a, g, out, occs, dpf, dpf', m, h1, h2 => by
    by_cases hm : m = g.size
    · subst hm; rw [buildDp_root_app, buildDp_root_app]
    · simp only [buildDp]
      by_cases hm2 : (build ((g.push .app).wire out (A1 g.size)) (P g.size) occs f.erase).1.size ≤ m
      · exact buildDp_indep a _ _ _ _ _ m hm2 (by simpa [DTerm.erase, build] using h2)
      · rw [buildDp_out a _ _ _ _ m (Or.inl (by nomega)), buildDp_out a _ _ _ _ m (Or.inl (by nomega))]
        exact buildDp_indep f _ _ _ _ _ m (by simp [wire_size, push_size]; nomega) (by nomega)

/-! ## The readback of `build` -/

theorem build_lam_eq (g : Net) (out : Endpoint) (occs : List (List Endpoint)) (t : Term) :
    build g out occs (.lam t) =
      (wireTree (build ((g.push .lam).wire out (P g.size)) (A2 g.size) ([] :: occs) t).1 (A1 g.size)
        ((build ((g.push .lam).wire out (P g.size)) (A2 g.size) ([] :: occs) t).2.headD []).reverse,
       (build ((g.push .lam).wire out (P g.size)) (A2 g.size) ([] :: occs) t).2.tail) := rfl

theorem build_app_eq (g : Net) (out : Endpoint) (occs : List (List Endpoint)) (f a : Term) :
    build g out occs (.app f a) =
      build (build ((g.push .app).wire out (A1 g.size)) (P g.size) occs f).1 (A2 g.size)
        (build ((g.push .app).wire out (A1 g.size)) (P g.size) occs f).2 a := rfl

theorem mem_flatten_getD {p : Endpoint} {L : List (List Endpoint)} :
    p ∈ L.flatten ↔ ∃ j, p ∈ L.getD j [] := by
  rw [List.mem_flatten]
  constructor
  · rintro ⟨l, hl, hp⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
    exact ⟨j, by simpa [List.getD_eq_getElem?_getD, hj] using hp⟩
  · rintro ⟨j, hj⟩
    by_cases h : j < L.length
    · exact ⟨L[j], List.getElem_mem h, by simpa [List.getD_eq_getElem?_getD, h] using hj⟩
    · simp [List.getD_eq_getElem?_getD, h] at hj

theorem fz_init (d : Bool) (ep : Nat) :
    ({ ep := ep } : LStks).fz d = { ep := if d then ep else ep + 1 } := by
  cases d <;> rfl

set_option maxHeartbeats 1000000 in
/-- **Readback of a built subterm.** `G` is the final net; it agrees with `build`'s output on the
ports `build` closed, its occurrence ports climb to their binders (`Up`), and `dp` is the marking. -/
theorem build_rb (G : Net) (dp : NodeId → Bool) (wlab : Endpoint → Label) :
    ∀ (d : DTerm) (g : Net) (out : Endpoint) (occs : List (List Endpoint)) (R : List Endpoint)
      (bs : List (NodeId × LStks)) (ep : Nat) (box : Bool) (acc : Label),
    g.PreWF (out :: occs.flatten ++ R) →
    d.erase.ClosedAt occs.length →
    bs.length = occs.length →
    (bs.map Prod.fst).Nodup →
    (∀ p ∈ bs, p.1 < g.size ∧ G.kind p.1 = .lam ∧ p.2.all = []) →
    (∀ p ∈ bs, dp p.1 = true → p.2 = { ep := ep } ∧ box = true) →
    d.Mono box →
    (∀ e, (e = out ∨ g.size ≤ e.node) → e.node < (build g out occs d.erase).1.size →
      e ∉ (build g out occs d.erase).2.flatten → G.get e = (build g out occs d.erase).1.get e) →
    (∀ i, g.size ≤ i → i < (build g out occs d.erase).1.size →
      G.kind i = (build g out occs d.erase).1.kind i) →
    (∀ i, g.size ≤ i → i < (build g out occs d.erase).1.size →
      dp i = buildDp g out occs d (fun _ => false) i) →
    (∀ j l, (bs.map Prod.fst)[j]? = some l → ∀ p ∈ (build g out occs d.erase).2.getD j [],
      ∃ B, Up G dp l B (G.get p)) →
    ∃ u, RB G (fun i => i) dp wlab (G.get out) acc { ep := ep } bs u ∧ u.erase = d.erase
  | .var i, g, out, occs, R, bs, ep, box, acc, hpre, hc, hlen, hnd, hbs, hex, _, _, _, _, hocc => by
    simp only [DTerm.erase, Term.ClosedAt] at hc
    have hi : i < bs.length := hlen ▸ hc
    have hl : (bs.map Prod.fst)[i]? = some bs[i].1 := by simp [hi]
    obtain ⟨B, hup⟩ := hocc i bs[i].1 hl out (by
      simp only [DTerm.erase, build]; rw [addOcc_getD, if_pos ⟨rfl, hc⟩]; simp)
    have hmem := List.getElem_mem hi
    obtain ⟨-, hkl, -⟩ := hbs _ hmem
    obtain ⟨acc', r⟩ := hup.rb (wlab := wlab) hkl
      (lookupBinder_first (fun p hp => (hbs p hp).2.2) hnd hl) acc { ep := ep } rfl rfl (by simp)
      (fun hd => by
        have := lookupExactL_first (l := bs[i].1) (cs := { ep := ep }) bs 0 i hnd (by
          rw [List.getElem?_eq_getElem hi]; congr 1; exact Prod.ext rfl (hex _ hmem hd).1)
        simpa using this)
    exact ⟨_, r, rfl⟩
  | .lam dm b, g, out, occs, R, bs, ep, box, acc, hpre, hc, hlen, hnd, hbs, hex, hmono, hG, hK, hdp,
      hocc => by
    simp only [DTerm.erase, Term.ClosedAt] at hc
    simp only [DTerm.Mono] at hmono
    simp only [DTerm.erase, build_lam_eq] at hG hK hdp hocc
    have hout : out.node < g.size := (hpre.open_active out (by simp)).1
    have hnd0 := hpre.open_nodup
    simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or] at hnd0
    have hocc_lt : ∀ p ∈ occs.flatten, p.node < g.size := fun p hp =>
      (hpre.open_active p (by simp [hp])).1
    have h1 := hpre.push_perm (k := .lam) (by simp)
    rw [portsOf_lam] at h1
    have h2 := h1.wire_of_perm (a := out) (b := P g.size)
      (O' := A2 g.size :: ([] :: occs).flatten ++ (A1 g.size :: R)) (by
        simp only [List.cons_append, List.flatten_cons, List.nil_append]
        exact List.perm_iff_count.mpr fun x => by
          simp only [List.count_cons, List.count_append, List.count_nil, beq_iff_eq]; omega)
    have hwf := build_wf b.erase (occs := [] :: occs) (R := A1 g.size :: R) hc h2
    have hnew := build_occ_new b.erase ((g.push .lam).wire out (P g.size)) (A2 g.size) ([] :: occs)
    have hs2 := build_size_le b.erase ((g.push .lam).wire out (P g.size)) (A2 g.size) ([] :: occs)
    have hfr := build_frame b.erase ((g.push .lam).wire out (P g.size)) (A2 g.size) ([] :: occs)
    have hkd := build_kind b.erase ((g.push .lam).wire out (P g.size)) (A2 g.size) ([] :: occs)
    have hdI := buildDp_indep b ((g.push .lam).wire out (P g.size)) (A2 g.size) ([] :: occs)
    have hdO := buildDp_out b ((g.push .lam).wire out (P g.size)) (A2 g.size) ([] :: occs)
    have IH := build_rb G dp wlab b ((g.push .lam).wire out (P g.size)) (A2 g.size) ([] :: occs)
      (A1 g.size :: R)
    generalize hr : build ((g.push .lam).wire out (P g.size)) (A2 g.size) ([] :: occs) b.erase = r2
      at hwf hnew hs2 hfr hkd hdI hdO IH hG hK hdp hocc
    obtain ⟨g2, occs2⟩ := r2
    simp only [wire_size, push_size] at hwf hnew hs2 hfr hkd hdI hdO IH hG hK hdp hocc ⊢
    obtain ⟨hwf, hlen2⟩ := hwf
    simp only [List.length_cons] at hlen2
    obtain ⟨hd, tl, rfl⟩ : ∃ hd tl, occs2 = hd :: tl := by
      cases occs2 with
      | nil => simp at hlen2
      | cons x y => exact ⟨x, y, rfl⟩
    simp only [List.headD_cons, List.tail_cons, List.length_cons] at hG hK hdp hocc hlen2 ⊢
    have hs3 := wireTree_size_le hd.reverse g2 (A1 g.size)
    have hndf : (hd ++ tl.flatten).Nodup := by
      have := (List.nodup_append.mp hwf.open_nodup).1; simpa using this
    -- registered ports
    have hreg : ∀ j p, p ∈ (hd :: tl).getD j [] →
        p.node < g2.size ∧ (p ∈ occs.flatten ∨ g.size ≤ p.node) := by
      intro j p hp
      rcases hnew p j hp with h | h | h
      · cases j with
        | zero => simp at h
        | succ j =>
          simp only [List.getD_cons_succ] at h
          have := hocc_lt p (mem_flatten_getD.mpr ⟨j, h⟩)
          exact ⟨by nomega, Or.inl (mem_flatten_getD.mpr ⟨j, h⟩)⟩
      · subst h; exact ⟨by simp only [A2]; nomega, Or.inr (by simp [A2])⟩
      · exact ⟨h.2, Or.inr (by nomega)⟩
    have hreg_hd : ∀ p ∈ hd, p.node < g2.size ∧ g.size ≤ p.node := by
      intro p hp
      rcases hnew p 0 (by simpa using hp) with h | h | h
      · simp at h
      · subst h; exact ⟨by simp only [A2]; nomega, by simp [A2]⟩
      · exact ⟨h.2, by nomega⟩
    have hreg_tl : ∀ p ∈ tl.flatten, p.node < g2.size ∧ (p ∈ occs.flatten ∨ g.size ≤ p.node) := by
      intro p hp
      obtain ⟨j, hj⟩ := mem_flatten_getD.mp hp
      exact hreg (j + 1) p (by simpa using hj)
    -- the binder node
    have hout_tl : out ∉ tl.flatten := by
      intro c
      obtain ⟨j, hj⟩ := mem_flatten_getD.mp c
      rcases hnew out (j + 1) (by simpa using hj) with h | h | h
      · exact hnd0.1.1 (mem_flatten_getD.mpr ⟨j, by simpa using h⟩)
      · subst h; simp [A2] at hout
      · nomega
    have hGout : G.get out = P g.size := by
      rw [hG out (Or.inl rfl) (by nomega) hout_tl]
      rw [wireTree_frame _ _ _ _ (by nomega) (by intro c; subst c; simp [A1] at hout) (by
          intro c; have := (hreg_hd out (List.mem_reverse.mp c)).2; nomega)]
      rw [hfr out (by nomega) (by intro c; subst c; simp [A2] at hout), wire_get,
        if_neg (by intro c; subst c; simp [P] at hout), if_pos rfl]
    have hkn : G.kind g.size = .lam := by
      rw [hK _ (Nat.le_refl _) (by nomega), wireTree_kind _ _ _ _ (by nomega), hkd _ (by nomega)]
      simp [wire_kind, push_kind]
    have hdn : dp g.size = dm := by
      rw [hdp _ (Nat.le_refl _) (by nomega)]; exact buildDp_root_lam ..
    have hdfan : ∀ i, g2.size ≤ i → i < (wireTree g2 (A1 g.size) hd.reverse).size → dp i = dm := by
      intro i hi hi'
      rw [hdp i (by nomega) hi']
      simp only [buildDp, DTerm.erase, build_lam_eq, hr, wire_size, push_size, List.headD_cons]
      rw [if_pos ⟨hi, hi'⟩]
    have hmk : ∀ p ∈ bs, dp p.1 = true → dm = true := fun p hp hd' => hmono.1 (hex p hp hd').2
    obtain ⟨ub, rb, he⟩ := IH ((g.size, { ep := if dp g.size then ep else ep + 1 }) :: bs)
      (if dp g.size then ep else ep + 1) (box || dm) (wlab (A2 g.size)) h2 hc (by simp [hlen])
      (by
        simp only [List.map_cons, List.nodup_cons]
        exact ⟨fun c => by
          obtain ⟨p, hp, hpe⟩ := List.mem_map.mp c
          have := (hbs p hp).1; nomega, hnd⟩)
      (by
        intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact ⟨by simp, hkn, rfl⟩
        · obtain ⟨a1, a2, a3⟩ := hbs p hp; exact ⟨by nomega, a2, a3⟩)
      (by
        intro p hp hdp1
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact ⟨rfl, by simp only at hdp1; rw [hdn] at hdp1; simp [hdp1]⟩
        · have h1' := hex p hp hdp1
          have : dp g.size = true := hdn.trans (hmk p hp hdp1)
          simp [this, h1'.1, h1'.2])
      hmono.2
      (by
        intro e he hlt hno
        have hge : g.size ≤ e.node := by
          rcases he with rfl | he
          · exact Nat.le_refl _
          · nomega
        have hne : e ≠ A1 g.size := by
          intro c; subst c; rcases he with he | he
          · simp [A1, A2] at he
          · simp [A1] at he
        rw [hG e (Or.inr hge) (by nomega) (fun c => hno (List.mem_append_right _ c)),
          wireTree_frame _ _ _ _ hlt hne (fun c => hno (List.mem_append_left _ (List.mem_reverse.mp c)))])
      (by
        intro i hi hi'
        rw [hK i (by nomega) (by nomega), wireTree_kind _ _ _ _ hi'])
      (by
        intro i hi hi'
        rw [hdp i (by nomega) (by nomega)]
        simp only [buildDp, DTerm.erase, build_lam_eq, hr, wire_size, push_size, List.headD_cons]
        rw [if_neg (by rintro ⟨h, -⟩; nomega)]
        exact hdI _ _ i (by nomega) hi')
      (by
        intro j l hjl p hp
        cases j with
        | zero =>
          simp only [List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at hjl
          subst hjl
          simp only [List.getD_cons_zero] at hp
          refine wireTree_up G dp g.size hd.reverse g2 (A1 g.size) ?_ ?_ ?_ ?_ ?_
            (fun _ _ => Up.lam) p (List.mem_reverse.mpr hp)
          · intro e he
            have hx : g.size ≤ e.node ∧ e.node < (wireTree g2 (A1 g.size) hd.reverse).size ∧ e ∉ tl.flatten := by
              rcases he with he | he
              · have := hreg_hd e (List.mem_reverse.mp he)
                refine ⟨this.2, by nomega, fun c => ?_⟩
                exact (List.nodup_append.mp hndf).2.2 e (List.mem_reverse.mp he) e c rfl
              · refine ⟨by nomega, he.2, fun c => ?_⟩
                have := (hreg_tl e c).1; nomega
            exact hG e (Or.inr hx.1) hx.2.1 hx.2.2
          · intro i hi hi'; exact hK i (by nomega) hi'
          · intro i hi hi'; rw [hdfan i hi hi', hdn]
          · intro q hq; exact (hreg_hd q (List.mem_reverse.mp hq)).1
          · exact List.nodup_reverse.mpr (List.nodup_append.mp hndf).1
        | succ j =>
          simp only [List.map_cons, List.getElem?_cons_succ] at hjl
          exact hocc j l hjl p (by simpa using hp))
    refine ⟨.lam acc ub, ?_, by simp [LTerm.erase, he, DTerm.erase]⟩
    rw [hGout]
    exact RB.lam_prin hkn rfl (by rw [fz_init]; exact rb)
  | .app dm f a, g, out, occs, R, bs, ep, box, acc, hpre, hc, hlen, hnd, hbs, hex, hmono, hG, hK, hdp,
      hocc => by
    simp only [DTerm.erase, Term.ClosedAt] at hc
    simp only [DTerm.Mono] at hmono
    have hout : out.node < g.size := (hpre.open_active out (by simp)).1
    have hnd0 := hpre.open_nodup
    simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or] at hnd0
    have hocc_lt : ∀ p ∈ occs.flatten, p.node < g.size := fun p hp =>
      (hpre.open_active p (by simp [hp])).1
    have h1 := hpre.push_perm (k := .app) (by simp)
    rw [portsOf_app] at h1
    have h2 := h1.wire_of_perm (a := out) (b := A1 g.size)
      (O' := P g.size :: occs.flatten ++ (A2 g.size :: R)) (by
        simp only [List.cons_append]
        exact List.perm_iff_count.mpr fun x => by
          simp only [List.count_cons, List.count_append, List.count_nil, beq_iff_eq]; omega)
    have hwf := build_wf f.erase hc.1 h2
    have hnewf := build_occ_new f.erase ((g.push .app).wire out (A1 g.size)) (P g.size) occs
    have hmonof := build_occ_mono f.erase ((g.push .app).wire out (A1 g.size)) (P g.size) occs
    have hs2 := build_size_le f.erase ((g.push .app).wire out (A1 g.size)) (P g.size) occs
    have hfrf := build_frame f.erase ((g.push .app).wire out (A1 g.size)) (P g.size) occs
    have hkf := build_kind f.erase ((g.push .app).wire out (A1 g.size)) (P g.size) occs
    have hlf := build_length f.erase ((g.push .app).wire out (A1 g.size)) (P g.size) occs
    have hdIf := buildDp_indep f ((g.push .app).wire out (A1 g.size)) (P g.size) occs
    have IHf := build_rb G dp wlab f ((g.push .app).wire out (A1 g.size)) (P g.size) occs (A2 g.size :: R)
    have hdpdef : ∀ i, buildDp g out occs (.app dm f a) (fun _ => false) i =
        buildDp (build ((g.push .app).wire out (A1 g.size)) (P g.size) occs f.erase).1 (A2 g.size)
          (build ((g.push .app).wire out (A1 g.size)) (P g.size) occs f.erase).2 a
          (buildDp ((g.push .app).wire out (A1 g.size)) (P g.size) occs f
            (Function.update (fun _ => false) g.size dm)) i := fun _ => rfl
    simp only [DTerm.erase, build_app_eq] at hG hK hdp hocc
    generalize hr : build ((g.push .app).wire out (A1 g.size)) (P g.size) occs f.erase = r2
      at hwf hnewf hmonof hs2 hfrf hkf hlf hdIf IHf hG hK hdp hocc hdpdef
    obtain ⟨g2, occs2⟩ := r2
    simp only [wire_size, push_size] at hwf hnewf hmonof hs2 hfrf hkf hlf hdIf IHf hG hK hdp hocc hdpdef ⊢
    obtain ⟨hwf, -⟩ := hwf
    have h3 : g2.PreWF (A2 g.size :: occs2.flatten ++ R) := hwf.perm (by
      exact List.perm_iff_count.mpr fun x => by
        simp only [List.count_cons, List.count_append, beq_iff_eq]; omega)
    have hnewa := build_occ_new a.erase g2 (A2 g.size) occs2
    have hmonoa := build_occ_mono a.erase g2 (A2 g.size) occs2
    have hs3 := build_size_le a.erase g2 (A2 g.size) occs2
    have hfra := build_frame a.erase g2 (A2 g.size) occs2
    have hka := build_kind a.erase g2 (A2 g.size) occs2
    have hdIa := buildDp_indep a g2 (A2 g.size) occs2
    have hdOa := buildDp_out a g2 (A2 g.size) occs2
    have IHa := build_rb G dp wlab a g2 (A2 g.size) occs2 R
    -- registered ports of `f`
    have hregf : ∀ p j, p ∈ occs2.getD j [] → p.node < g2.size ∧
        (p ∈ occs.getD j [] ∨ p = P g.size ∨ g.size + 1 ≤ p.node) := by
      intro p j hp
      rcases hnewf p j hp with h | h | h
      · have := hocc_lt p (mem_flatten_getD.mpr ⟨j, h⟩); exact ⟨by nomega, Or.inl h⟩
      · subst h; exact ⟨by simp only [P]; nomega, Or.inr (Or.inl rfl)⟩
      · exact ⟨h.2, Or.inr (Or.inr h.1)⟩
    have hout_occ3 : out ∉ (build g2 (A2 g.size) occs2 a.erase).2.flatten := by
      intro c
      obtain ⟨j, hj⟩ := mem_flatten_getD.mp c
      rcases hnewa out j hj with h | h | h
      · rcases (hregf out j h).2 with h' | h' | h'
        · exact hnd0.1.1 (mem_flatten_getD.mpr ⟨j, h'⟩)
        · subst h'; simp [P] at hout
        · nomega
      · subst h; simp [A2] at hout
      · nomega
    have hGout : G.get out = A1 g.size := by
      rw [hG out (Or.inl rfl) (by nomega) hout_occ3, hfra out (by nomega)
        (by intro c; subst c; simp [A2] at hout), hfrf out (by nomega)
        (by intro c; subst c; simp [P] at hout), wire_get,
        if_neg (by intro c; subst c; simp [A1] at hout), if_pos rfl]
    have hkn : G.kind g.size = .app := by
      rw [hK _ (Nat.le_refl _) (by nomega), hka _ (by nomega), hkf _ (by nomega)]
      simp [wire_kind, push_kind]
    have hdn : dp g.size = dm := by
      rw [hdp _ (Nat.le_refl _) (by nomega)]; exact buildDp_root_app ..
    have hmk : ∀ p ∈ bs, dp p.1 = true → dm = true := fun p hp hd' => hmono.1 (hex p hp hd').2
    have hex' : ∀ p ∈ bs, dp p.1 = true →
        p.2 = { ep := if dp g.size then ep else ep + 1 } ∧ (box || dm) = true := by
      intro p hp hdp1
      have h1' := hex p hp hdp1
      have : dp g.size = true := hdn.trans (hmk p hp hdp1)
      simp [this, h1'.1, h1'.2]
    obtain ⟨uf, rf, hef⟩ := IHf bs (if dp g.size then ep else ep + 1) (box || dm) (wlab (P g.size)) h2
      hc.1 hlen hnd
      (fun p hp => by obtain ⟨a1, a2, a3⟩ := hbs p hp; exact ⟨by nomega, a2, a3⟩)
      hex' hmono.2.1
      (by
        intro e he hlt hno
        have hge : g.size ≤ e.node := by
          rcases he with rfl | he
          · exact Nat.le_refl _
          · nomega
        have hne : e ≠ A2 g.size := by
          intro c; subst c; rcases he with he | he
          · simp [A2, P] at he
          · simp [A2] at he
        refine (hG e (Or.inr hge) (by nomega) ?_).trans (hfra e hlt hne)
        intro c
        obtain ⟨j, hj⟩ := mem_flatten_getD.mp c
        rcases hnewa e j hj with h | h | h
        · exact hno (mem_flatten_getD.mpr ⟨j, h⟩)
        · exact hne h
        · nomega)
      (fun i hi hi' => by rw [hK i (by nomega) (by nomega), hka i hi'])
      (fun i hi hi' => by
        rw [hdp i (by nomega) (by nomega), hdpdef, hdOa _ i (Or.inl hi')]
        exact hdIf _ _ i hi hi')
      (fun j l hjl p hp => hocc j l hjl p (hmonoa p j hp))
    obtain ⟨ua, ra, hea⟩ := IHa bs (if dp g.size then ep else ep + 1) (box || dm) (wlab (A2 g.size)) h3
      (by rw [hlf]; exact hc.2) (by rw [hlf]; exact hlen) hnd
      (fun p hp => by obtain ⟨a1, a2, a3⟩ := hbs p hp; exact ⟨by nomega, a2, a3⟩)
      hex' hmono.2.2
      (fun e he hlt hno => hG e (Or.inr (by rcases he with rfl | he <;> [exact Nat.le_refl _; nomega]))
        hlt hno)
      (fun i hi hi' => hK i (by nomega) hi')
      (fun i hi hi' => by rw [hdp i (by nomega) hi', hdpdef]; exact hdIa _ _ i hi hi')
      hocc
    refine ⟨.app acc uf ua, ?_, by simp [LTerm.erase, hef, hea, DTerm.erase]⟩
    rw [hGout]
    exact RB.app hkn rfl (by rw [fz_init]; exact rf) (by rw [fz_init]; exact ra)

/-- **The initial net reads back** from the root, for any monotone depth marking `d` of a closed
term, with one origin per node. -/
theorem termToNet_rb (wlab : Endpoint → Label) (d : DTerm) (hc : d.erase.ClosedAt 0)
    (hm : d.Mono false) (acc : Label) :
    ∃ u, RB (termToNet d.erase) (fun i => i) (buildDp empty (P 0) [] d (fun _ => false)) wlab
      ((termToNet d.erase).get (P 0)) acc {} [] u ∧ u.erase = d.erase :=
  build_rb (termToNet d.erase) (buildDp empty (P 0) [] d (fun _ => false)) wlab d empty (P 0) [] []
    [] 0 false acc (by simpa using empty_preWF) hc rfl (by simp) (by simp) (by simp) hm
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (by simp)

end Net
end SL2
end LambdaEval
