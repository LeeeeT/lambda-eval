import LambdaEval.Proofs.SL2.WF
import Mathlib.Tactic.IntervalCases

/-!
# Well-Formedness of Every SL₂ Rule

Each rule is `replace` (possibly followed by `elimWire` on its new wire nodes); here its side
conditions `ReplaceOK` are discharged from the active pair it fires on.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace LambdaEval
namespace SL2
namespace Net

local macro "nomega" : tactic => `(tactic| ((try simp only [LambdaEval.SL2.NodeId] at *); omega))

variable {g : Net}

theorem lt_size_of_kind (hg : g.WellFormed) {i : NodeId} (h : g.kind i ≠ .dead) : i < g.size := by
  by_contra hc; exact h (hg.dead_above i (Nat.le_of_not_lt hc))

theorem ne_zero_of_kind (hg : g.WellFormed) {i : NodeId} (h : g.kind i ≠ .root) : i ≠ 0 := by
  rintro rfl; exact h hg.root_kind

/-- Every active port of a new node, enumerated: node `g.size + j` for `j < K.length`. -/
theorem newActive_iff {K : List Kind} {e : Endpoint} :
    g.NewActive K e ↔ ∃ j, j < K.length ∧ e.node = g.size + j ∧
      (K.getD j .dead).hasPort e.port = true := by
  unfold NewActive
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨e.node - g.size, by nomega, by nomega, h3⟩
  · rintro ⟨j, hj, he, hp⟩; refine ⟨by nomega, by nomega, ?_⟩; rw [he, Nat.add_sub_cancel_left]; exact hp

/-- Discharge `ReplaceOK` for a concrete gadget. Expects in context: facts `_ < g.size` and
`_ ≠ 0` for the killed nodes, their kinds (as rewrite rules already applied to the goal), the
links between their non-boundary ports, and distinctness of the killed nodes. -/
macro "replace_ok" : tactic => `(tactic| (
  constructor
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      forall_const, implies_true, and_true]
    all_goals ((try and_intros) <;> assumption)
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      forall_const, implies_true, and_true]
    all_goals ((try and_intros) <;> assumption)
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      forall_const, implies_true, and_true]
    all_goals ((try and_intros) <;> simp)
  · simp_all [A1, A2, P, branch]
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      forall_const, implies_true, and_true]
    all_goals ((try and_intros) <;> simp_all [Active, A1, A2, P, branch, Kind.hasPort])
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      forall_const, implies_true, and_true]
    all_goals ((try and_intros) <;> simp [NewActive, A1, P, Kind.hasPort])
  · simp only [iEnds, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
      List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      forall_const, implies_true, and_true]
    all_goals ((try and_intros) <;> simp [NewActive, A1, A2, Kind.hasPort])
  · simp [iEnds, A1, A2, P]
  · intro e he
    obtain ⟨j, hj, hn, hp⟩ := newActive_iff.mp he
    obtain ⟨n, p⟩ := e
    simp only at hn hp; subst hn
    simp only [List.length_cons, List.length_nil] at hj
    simp only [iEnds, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    all_goals (interval_cases j <;> cases p <;> simp_all [Kind.hasPort, A1, A2, P])
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      forall_const, implies_true, and_true]
    all_goals ((try and_intros) <;> simp [A1, A2])
  · intro q hq hqD hqk
    obtain ⟨n, p⟩ := q
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqD
    rcases hqD with h | h <;> subst h <;> cases p <;>
      (try simp_all [Active, A1, A2, P, branch, Kind.hasPort])))

/-- Common facts about a principal pair `u ⋈ v` with `u ≠ v`. -/
theorem pair_facts (hg : g.WellFormed) {u v : NodeId} (hu : g.kind u ≠ .dead)
    (hur : g.kind u ≠ .root) (hv : g.kind v ≠ .dead) (hvr : g.kind v ≠ .root)
    (hpr : g.get (P u) = P v) (hup : (g.kind u).hasPort .prin = true) :
    u < g.size ∧ v < g.size ∧ u ≠ 0 ∧ v ≠ 0 ∧ g.get (P v) = P u :=
  ⟨lt_size_of_kind hg hu, lt_size_of_kind hg hv, ne_zero_of_kind hg hur, ne_zero_of_kind hg hvr,
    by rw [← hpr, hg.symm _ ⟨lt_size_of_kind hg hu, hup⟩]⟩

theorem copy_ok' (hg : g.WellFormed) {f x : NodeId} {c : Bool} {k : Kind}
    (hf : g.kind f = .fan c) (hx : g.kind x = k) (hk : k = .lam ∨ k = .app)
    (hpr : g.get (P f) = P x) (hne : f ≠ x) :
    ReplaceOK g [f, x] [k, k, .fan true, .fan true]
      [(A1 g.size, A1 (g.size+2)), (A1 (g.size+1), A2 (g.size+2)),
       (A2 g.size, A1 (g.size+3)), (A2 (g.size+1), A2 (g.size+3))]
      [(A1 f, P g.size), (A2 f, P (g.size+1)), (A1 x, P (g.size+2)), (A2 x, P (g.size+3))] := by
  obtain ⟨hfl, hxl, hf0, hx0, hpr'⟩ := pair_facts hg (by simp [hf]) (by simp [hf])
    (by rcases hk with rfl | rfl <;> simp [hx]) (by rcases hk with rfl | rfl <;> simp [hx]) hpr
    (by simp [hf, Kind.hasPort])
  have hne' := Ne.symm hne
  rcases hk with rfl | rfl <;> replace_ok

theorem replace_kind_new {D : List NodeId} {K : List Kind} {I bm : List (Endpoint × Endpoint)}
    (hD : ∀ d ∈ D, d < g.size) (j : Nat) :
    (g.replace D K I bm).kind (g.size + j) = K.getD j .dead := by
  rw [replace_kind, if_neg (fun h => by have := hD _ h; nomega), if_pos (by nomega),
    Nat.add_sub_cancel_left]

/-- Kind facts for the two members of an active pair, packaged. -/
structure PairHyp (g : Net) (u v : NodeId) : Prop where
  ne : u ≠ v
  pu : g.get (P u) = P v
  pv : g.get (P v) = P u

theorem PairHyp.of_active {u v : NodeId} (h : g.isActivePair u v = true) : g.PairHyp u v := by
  simp only [isActivePair, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

theorem nd_of_kind (hg : g.WellFormed) {i : NodeId} {k : Kind} (h : g.kind i = k)
    (hk : k ≠ .dead ∧ k ≠ .root) : i < g.size ∧ i ≠ 0 :=
  ⟨lt_size_of_kind hg (by rw [h]; exact hk.1), ne_zero_of_kind hg (by rw [h]; exact hk.2)⟩

theorem elimWire2_wf {h : Net} (hh : h.WellFormed) {n : NodeId} (h1 : h.kind n = .wire)
    (h2 : h.kind (n+1) = .wire) : ((h.elimWire n).elimWire (n+1)).WellFormed := by
  refine elimWire_wf (elimWire_wf hh h1) ?_
  rw [elimWire_kind, if_neg (by nomega)]; exact h2

theorem stepBeta_wf (hg : g.WellFormed) {a l : NodeId} (ha : g.kind a = .app)
    (hl : g.kind l = .lam) (hp : g.PairHyp a l) : (g.stepBeta a l).WellFormed := by
  obtain ⟨hne, hpr, hpr'⟩ := hp
  have hne' := Ne.symm hne
  obtain ⟨hal, ha0⟩ := nd_of_kind hg ha (by simp)
  obtain ⟨hll, hl0⟩ := nd_of_kind hg hl (by simp)
  have ok : ReplaceOK g [a, l] [.wire, .wire] []
      [(A1 a, P g.size), (A2 l, A1 g.size), (A2 a, P (g.size+1)), (A1 l, A1 (g.size+1))] := by
    replace_ok
  have hD : ∀ d ∈ [a, l], d < g.size := by simp [hal, hll]
  exact elimWire2_wf (replace_wf hg ok) (by rw [← Nat.add_zero g.size, replace_kind_new hD]; rfl)
    (replace_kind_new hD 1)

theorem stepCopy_wf (hg : g.WellFormed) {f x : NodeId} {c : Bool} (hf : g.kind f = .fan c)
    (hx : g.kind x = .lam ∨ g.kind x = .app) (hp : g.PairHyp f x) : (g.stepCopy f x).WellFormed :=
  replace_wf hg (copy_ok' hg hf rfl hx hp.pu hp.ne)

theorem stepAnn_wf (hg : g.WellFormed) {f h : NodeId} (hf : g.kind f = .fan true)
    (hh : g.kind h = .fan true) (hp : g.PairHyp f h) : (g.stepAnn f h).WellFormed := by
  obtain ⟨hne, hpr, hpr'⟩ := hp
  have hne' := Ne.symm hne
  obtain ⟨hfl, hf0⟩ := nd_of_kind hg hf (by simp)
  obtain ⟨hhl, hh0⟩ := nd_of_kind hg hh (by simp)
  have ok : ReplaceOK g [f, h] [.wire, .wire] []
      [(A1 f, P g.size), (A1 h, A1 g.size), (A2 f, P (g.size+1)), (A2 h, A1 (g.size+1))] := by
    replace_ok
  have hD : ∀ d ∈ [f, h], d < g.size := by simp [hfl, hhl]
  exact elimWire2_wf (replace_wf hg ok) (by rw [← Nat.add_zero g.size, replace_kind_new hD]; rfl)
    (replace_kind_new hD 1)

theorem stepComm_wf (hg : g.WellFormed) {f h : NodeId} {c d : Bool} (hf : g.kind f = .fan c)
    (hh : g.kind h = .fan d) (hp : g.PairHyp f h) : (g.stepComm f h).WellFormed := by
  obtain ⟨hne, hpr, hpr'⟩ := hp
  have hne' := Ne.symm hne
  obtain ⟨hfl, hf0⟩ := nd_of_kind hg hf (by simp)
  obtain ⟨hhl, hh0⟩ := nd_of_kind hg hh (by simp)
  unfold stepComm
  rw [hf, hh]
  exact replace_wf hg (by replace_ok)

theorem stepErase_wf (hg : g.WellFormed) {e x : NodeId} (he : g.kind e = .era)
    (hx : g.kind x ≠ .dead ∧ g.kind x ≠ .root ∧ g.kind x ≠ .wire) (hp : g.PairHyp e x) :
    (g.stepErase e x).WellFormed := by
  obtain ⟨hne, hpr, hpr'⟩ := hp
  have hne' := Ne.symm hne
  obtain ⟨hel, he0⟩ := nd_of_kind hg he (by simp)
  obtain ⟨hxl, hx0⟩ := nd_of_kind hg rfl ⟨hx.1, hx.2.1⟩
  unfold stepErase
  cases hk : g.kind x <;> simp only [hk] at hx ⊢ <;> exact replace_wf hg (by replace_ok)

theorem stepSelCopy_wf (hg : g.WellFormed) {s x : NodeId} {b : Bool} (hs : g.kind s = .sel b)
    (hx : g.kind x = .lam ∨ g.kind x = .app) (hp : g.PairHyp s x) :
    (g.stepSelCopy s x b).WellFormed := by
  obtain ⟨hne, hpr, hpr'⟩ := hp
  have hne' := Ne.symm hne
  obtain ⟨hsl, hs0⟩ := nd_of_kind hg hs (by simp)
  unfold stepSelCopy
  rcases hx with hx | hx <;> obtain ⟨hxl, hx0⟩ := nd_of_kind hg hx (by simp) <;> rw [hx] <;>
    exact replace_wf hg (by replace_ok)

theorem stepSelPick_wf (hg : g.WellFormed) {s f : NodeId} {b : Bool} (hs : g.kind s = .sel b)
    (hf : g.kind f = .fan true) (hp : g.PairHyp s f) : (g.stepSelPick s f b).WellFormed := by
  obtain ⟨hne, hpr, hpr'⟩ := hp
  have hne' := Ne.symm hne
  obtain ⟨hsl, hs0⟩ := nd_of_kind hg hs (by simp)
  obtain ⟨hfl, hf0⟩ := nd_of_kind hg hf (by simp)
  have hD : ∀ d ∈ [s, f], d < g.size := by simp [hsl, hfl]
  unfold stepSelPick
  cases b <;>
  · refine elimWire_wf (replace_wf hg (by replace_ok)) ?_
    rw [← Nat.add_zero g.size, replace_kind_new hD]; rfl

theorem stepSelComm_wf (hg : g.WellFormed) {s f : NodeId} {b : Bool} (hs : g.kind s = .sel b)
    (hf : g.kind f = .fan false) (hp : g.PairHyp s f) : (g.stepSelComm s f b).WellFormed := by
  obtain ⟨hne, hpr, hpr'⟩ := hp
  have hne' := Ne.symm hne
  obtain ⟨hsl, hs0⟩ := nd_of_kind hg hs (by simp)
  obtain ⟨hfl, hf0⟩ := nd_of_kind hg hf (by simp)
  exact replace_wf hg (by replace_ok)

theorem stepSelSel_wf (hg : g.WellFormed) {s t : NodeId} {b c : Bool} (hs : g.kind s = .sel b)
    (ht : g.kind t = .sel c) (hp : g.PairHyp s t) : (g.stepSelSel s t b c).WellFormed := by
  obtain ⟨hne, hpr, hpr'⟩ := hp
  have hne' := Ne.symm hne
  obtain ⟨hsl, hs0⟩ := nd_of_kind hg hs (by simp)
  obtain ⟨htl, ht0⟩ := nd_of_kind hg ht (by simp)
  have hD : ∀ d ∈ [s, t], d < g.size := by simp [hsl, htl]
  unfold stepSelSel
  split
  · refine elimWire_wf (replace_wf hg (by replace_ok)) ?_
    rw [← Nat.add_zero g.size, replace_kind_new hD]; rfl
  · exact replace_wf hg (by replace_ok)

theorem PairHyp.symm {u v : NodeId} (h : g.PairHyp u v) : g.PairHyp v u := ⟨h.ne.symm, h.pv, h.pu⟩

theorem stepPair_wf (hg : g.WellFormed) {u v : NodeId} {g' : Net}
    (hact : g.isActivePair u v = true) (h : g.stepPair u v = some g') : g'.WellFormed := by
  have hp := PairHyp.of_active hact
  have hq := hp.symm
  unfold stepPair at h
  split at h <;> (try cases h) <;> rename_i hu hv
  all_goals first
    | exact stepBeta_wf hg hu hv hp
    | exact stepBeta_wf hg hv hu hq
    | exact stepCopy_wf hg hu (by simp [hv]) hp
    | exact stepCopy_wf hg hv (by simp [hu]) hq
    | exact stepAnn_wf hg hu hv hp
    | exact stepComm_wf hg hu hv hp
    | exact stepErase_wf hg hu (by simp [hv]) hp
    | exact stepErase_wf hg hv (by simp [hu]) hq
    | exact stepSelCopy_wf hg hu (by simp [hv]) hp
    | exact stepSelCopy_wf hg hv (by simp [hu]) hq
    | exact stepSelPick_wf hg hu hv hp
    | exact stepSelPick_wf hg hv hu hq
    | exact stepSelComm_wf hg hu hv hp
    | exact stepSelComm_wf hg hv hu hq
    | exact stepSelSel_wf hg hu hv hp

theorem garbage_wf (hg : g.WellFormed) {e : NodeId} {g' : Net} (he : g.kind e = .era)
    (h : g.garbage e = some g') : g'.WellFormed := by
  obtain ⟨hel, he0⟩ := nd_of_kind hg he (by simp)
  have hPe : g.Active (P e) := ⟨hel, by simp [P, he, Kind.hasPort]⟩
  have hsym := hg.symm _ hPe
  have hta := hg.target_active _ hPe
  unfold garbage at h
  generalize ht : g.get (P e) = t at h hsym hta
  obtain ⟨x, q⟩ := t
  simp only at h
  split at h
  · cases h
  rename_i hc
  simp only [not_or] at hc
  obtain ⟨hq, hne⟩ := hc
  have hne' := Ne.symm hne
  have hxl := hta.1
  have hx0 : x ≠ 0 := by
    rintro rfl; have := hta.2; cases q <;> simp_all [hg.root_kind, Kind.hasPort]
  have hD : ∀ d ∈ [e, x], d < g.size := by simp [hel, hxl]
  split at h <;> cases h <;> rename_i hk <;> simp only [Endpoint.mk.injEq] at * <;>
    (try subst_vars)
  all_goals first
    | (refine elimWire_wf (replace_wf hg (by replace_ok)) ?_
       rw [← Nat.add_zero g.size, replace_kind_new hD]; rfl)
    | exact replace_wf hg (by replace_ok)

theorem eagerAt_wf (hg : g.WellFormed) {i : NodeId} {g' : Net} (h : g.eagerAt i = some g') :
    g'.WellFormed := by
  unfold eagerAt at h
  dsimp only at h
  by_cases h1 : isEager (g.kind i) = true
  · rw [if_pos h1] at h
    by_cases h2 : (g.get (P i)).port = .prin ∧ g.isActivePair i (g.get (P i)).node = true
    · rw [if_pos h2] at h; exact stepPair_wf hg h2.2 h
    · rw [if_neg h2] at h
      by_cases h3 : g.kind i = .era
      · rw [if_pos h3] at h; exact garbage_wf hg h3 h
      · rw [if_neg h3] at h; cases h
  · rw [if_neg h1] at h; cases h

theorem eagerOnce_wf (hg : g.WellFormed) {g' : Net} (h : g.eagerOnce = some g') :
    g'.WellFormed := by
  unfold eagerOnce at h
  cases hf : (List.range g.size).find? (fun i => (g.eagerAt i).isSome) with
  | none => rw [hf] at h; cases h
  | some i => rw [hf] at h; exact eagerAt_wf hg h

theorem eagerAll_wf : ∀ (fuel : Nat) {g : Net}, g.WellFormed → (eagerAll fuel g).WellFormed
  | 0, _, hg => hg
  | fuel + 1, g, hg => by
    unfold eagerAll
    cases h : g.eagerOnce with
    | none => exact hg
    | some g' => exact eagerAll_wf fuel (eagerOnce_wf hg h)

theorem findRedexAux_active (g : Net) :
    ∀ fuel e st u v, g.findRedexAux fuel e st = some (u, v) → g.isActivePair u v = true
  | 0, _, _, _, _, h => by simp [findRedexAux] at h
  | fuel + 1, e, st, u, v, h => by
    unfold findRedexAux at h
    repeat (first
      | exact findRedexAux_active g fuel _ _ u v h
      | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
         rename_i hc; exact hc.2)
      | (simp only [Option.some.injEq] at h; subst h
         exact findRedexAux_active g fuel _ _ _ _ (by assumption))
      | cases h
      | (dsimp only at h; split at h)
      | split at h)

theorem run_wf (eagerFuel walk : Nat) :
    ∀ (steps : Nat) {g : Net}, g.WellFormed → (run eagerFuel walk steps g).1.WellFormed
  | 0, _, hg => eagerAll_wf _ hg
  | steps + 1, g, hg => by
    have hg1 := eagerAll_wf eagerFuel hg
    unfold run
    dsimp only
    cases hr : (eagerAll eagerFuel g).findRedex walk with
    | none => exact hg1
    | some p =>
      obtain ⟨u, v⟩ := p
      have hact := findRedexAux_active _ _ _ _ u v hr
      dsimp only
      cases hs : (eagerAll eagerFuel g).stepPair u v with
      | none => exact hg1
      | some g' => exact run_wf eagerFuel walk steps (stepPair_wf hg1 hact hs)

end Net
end SL2
end LambdaEval
