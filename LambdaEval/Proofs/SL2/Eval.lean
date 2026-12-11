import LambdaEval.Proofs.SL2.Global
import LambdaEval.Proofs.SL2.WalkFind

/-!
# The Evaluator with Origins

`RB.to_readbackAux` computes the readback with the ghost origins of the simulation. Those origins
are computable from the step: every rule's origin update is explicit, and promotion draws one more
than the largest live origin. So the evaluator can carry them (`runO`) and read back with them,
and then its result is exactly the erasure of the `RB` term.

This file also proves that reachable nets have no wire nodes, which `RB.to_readbackAux` needs.
-/

namespace LambdaEval
namespace SL2
namespace Net

open EAL1 (Label LTerm)

/-! ## No wire nodes -/

/-- No node is a wire. -/
def NoWire (g : Net) : Prop := ∀ i, g.kind i ≠ .wire

theorem NoWire.push {g : Net} (h : g.NoWire) {k : Kind} (hk : k ≠ .wire) : (g.push k).NoWire := by
  intro i; rw [push_kind]; split
  · exact hk
  · exact h i

theorem NoWire.wire {g : Net} (h : g.NoWire) (a b : Endpoint) : (g.wire a b).NoWire :=
  fun i => by rw [wire_kind]; exact h i

theorem NoWire.wireTree : ∀ (ps : List Endpoint) {g : Net} (src : Endpoint), g.NoWire →
    (g.wireTree src ps).NoWire
  | [], g, src, h => by unfold Net.wireTree; exact (h.push (by simp)).wire _ _
  | [p], g, src, h => by unfold Net.wireTree; exact h.wire _ _
  | p :: q :: ps, g, src, h => by
    unfold Net.wireTree
    exact NoWire.wireTree (q :: ps) _ (((h.push (by simp)).wire _ _).wire _ _)

theorem NoWire.build : ∀ (t : Term) {g : Net} (out : Endpoint) (occs : List (List Endpoint)),
    g.NoWire → (g.build out occs t).1.NoWire
  | .var i, g, out, occs, h => by simp only [Net.build]; exact h
  | .lam b, g, out, occs, h => by
    simp only [Net.build]
    exact NoWire.wireTree _ _ (NoWire.build b _ _ ((h.push (by simp)).wire _ _))
  | .app f a, g, out, occs, h => by
    simp only [Net.build]
    exact NoWire.build a _ _ (NoWire.build f _ _ ((h.push (by simp)).wire _ _))

theorem NoWire.termToNet (t : Term) : (termToNet t).NoWire :=
  NoWire.build t _ _ (fun i => by simp only [empty]; split <;> simp)

theorem NoWire.elimWire {g : Net} (h : ∀ i, i ≠ w → g.kind i ≠ .wire) : (g.elimWire w).NoWire :=
  fun i => by rw [elimWire_kind]; split
              · simp
              · exact h i ‹_›

theorem NoWire.replace {g : Net} (h : g.NoWire) {D : List NodeId} {K : List Kind}
    {I bm : List (Endpoint × Endpoint)} (hK : .wire ∉ K) : (g.replace D K I bm).NoWire := by
  intro i; rw [replace_kind]
  split
  · simp
  · split
    · intro hw
      have : K.getD (i - g.size) .dead ∈ K ∨ K.getD (i - g.size) .dead = .dead := by
        rw [List.getD_eq_getElem?_getD]
        cases hx : K[i - g.size]? with
        | none => right; rfl
        | some x => left; exact List.mem_of_getElem? hx
      rcases this with hm | hm
      · rw [hw] at hm; exact hK hm
      · rw [hw] at hm; cases hm
    · exact h i

theorem replace_kind_ne_wire {g : Net} (h : g.NoWire) {D : List NodeId} {K : List Kind}
    {I bm : List (Endpoint × Endpoint)} {i : NodeId}
    (hi : ∀ j : Nat, K.getD j .dead = .wire → i ≠ g.size + j) :
    (g.replace D K I bm).kind i ≠ .wire := by
  rw [replace_kind]
  split
  · simp
  · split
    · rename_i hle
      have hle' : (g.size : Nat) ≤ (i : Nat) := hle
      intro hw; exact hi (i - g.size) hw (Nat.add_sub_cancel' hle').symm
    · exact h i

/-- The wires of a two-wire gadget are both eliminated. -/
theorem NoWire.elim2 {g : Net} (h : g.NoWire) {D : List NodeId} {I bm : List (Endpoint × Endpoint)} :
    (((g.replace D [.wire, .wire] I bm).elimWire g.size).elimWire (g.size + 1)).NoWire := by
  refine NoWire.elimWire (fun i hi => ?_)
  rw [elimWire_kind]; split
  · simp
  · refine replace_kind_ne_wire h (fun j hj => ?_)
    rcases j with _ | _ | j <;> simp at hj ⊢ <;> omega

theorem NoWire.elim1 {g : Net} (h : g.NoWire) {D : List NodeId} {K : List Kind}
    {I bm : List (Endpoint × Endpoint)} (hK : ∀ j : Nat, K.getD j .dead = .wire → j = 0) :
    ((g.replace D K I bm).elimWire g.size).NoWire :=
  NoWire.elimWire (fun i hi => replace_kind_ne_wire h (fun j hj => by have := hK j hj; subst this; simpa using hi))

theorem NoWire.stepPair {g : Net} (h : g.NoWire) {u v : NodeId} {g' : Net}
    (hs : g.stepPair u v = some g') : g'.NoWire := by
  unfold Net.stepPair at hs
  split at hs <;> cases hs <;> rename_i hu hv
  all_goals first
    | exact h.elim2
    | (unfold Net.stepCopy; exact h.replace (by simp [hu, hv]))
    | (unfold Net.stepComm; exact h.replace (by simp [hu, hv]))
    | (unfold Net.stepSelCopy; exact h.replace (by simp [hu, hv]))
    | (unfold Net.stepSelComm; exact h.replace (by simp))
    | (unfold Net.stepErase; rw [hv]; exact h.replace (by simp))
    | (unfold Net.stepErase; rw [hu]; exact h.replace (by simp))
    | (unfold Net.stepSelPick; exact h.elim1 (fun j hj => by rcases j with _ | _ | j <;> simp at hj ⊢))
    | (unfold Net.stepSelSel; split
       · exact h.elim1 (fun j hj => by rcases j with _ | j <;> simp at hj ⊢)
       · exact h.replace (by simp))

theorem NoWire.garbage {g : Net} (h : g.NoWire) {e : NodeId} {g' : Net}
    (hs : g.garbage e = some g') : g'.NoWire := by
  unfold Net.garbage at hs
  dsimp only at hs
  split at hs
  · cases hs
  split at hs <;> cases hs
  all_goals first
    | exact h.elim1 (fun j hj => by rcases j with _ | j <;> simp at hj ⊢)
    | exact h.replace (by simp)

theorem NoWire.eagerAt {g : Net} (h : g.NoWire) {i : NodeId} {g' : Net}
    (hs : g.eagerAt i = some g') : g'.NoWire := by
  unfold Net.eagerAt at hs
  dsimp only at hs
  split at hs
  · split at hs
    · exact h.stepPair hs
    · split at hs
      · exact h.garbage hs
      · cases hs
  · cases hs

/-! ## Origins -/

/-- One more than every origin of a node below `g.size`. -/
def freshO (g : Net) (org : NodeId → Nat) : Nat :=
  (List.range g.size).foldr (fun j m => max (org j) m) 0 + 1

theorem freshO_ne {g : Net} (hg : g.WellFormed) (org : NodeId → Nat) {i : NodeId}
    (hi : g.kind i ≠ .dead) : org i ≠ freshO g org :=
  Nat.ne_of_lt (Nat.lt_succ_of_le (le_foldr_max org (List.mem_range.mpr (lt_size_of_kind' hg hi))))

/-- The origins after an interaction: those of the simulation theorems. -/
def stepOrig (g : Net) (org : NodeId → Nat) (u v : NodeId) : NodeId → Nat :=
  match g.kind u, g.kind v with
  | .fan true, .lam | .fan true, .app => origCp g org u
  | .lam, .fan true | .app, .fan true => origCp g org v
  | .fan false, .lam => origCp g (Function.update org u (freshO g org)) u
  | .lam, .fan false => origCp g (Function.update org v (freshO g org)) v
  | .fan true, .fan true => org
  | .fan _, .fan _ => origComm g org u v
  | .sel _, .lam | .sel _, .app => origSCp g org u
  | .lam, .sel _ | .app, .sel _ => origSCp g org v
  | .sel _, .fan false => origSC g org u v
  | .fan false, .sel _ => origSC g org v u
  | _, _ => org

/-- The origins after a garbage step at the eraser `e`. -/
def garbageOrig (g : Net) (org : NodeId → Nat) (e : NodeId) : NodeId → Nat :=
  match g.kind (g.get (P e)).node with
  | .fan true => origG g org (g.get (P e)).node
  | _ => org

section Explicit

variable {g : Net} {orig : NodeId → Nat} {wlab : Endpoint → Label}
  {dp : NodeId → Bool} {ty : Endpoint → PT} {t : LTerm}

/-- Promotion with its fresh origin made explicit. -/
theorem stepCopy0Lam_RBo {f x : NodeId} (hg : g.WellFormed) (hf : g.kind f = .fan false)
    (hx : g.kind x = .lam) (hp : g.PairHyp f x) (hdf : dp f = false) (hdx : dp x = true)
    (hdn : ∀ i, g.size ≤ i → dp i = true)
    (hrb : RB g orig dp wlab (g.get (P 0)) (wlab (P 0)) {} [] t) :
    ∃ wlab', RB (g.stepCopy f x) (origCp g (Function.update orig f (freshO g orig)) f)
      (Function.update dp f true) wlab' ((g.stepCopy f x).get (P 0)) (wlab' (P 0)) {} [] t := by
  have hxf : x ≠ f := fun h => by rw [h, hf] at hx; cases hx
  have ho' : ∀ i, g.kind i ≠ .dead → orig i ≠ freshO g orig := fun i hi => freshO_ne hg orig hi
  have h1 := RB.promote (f := f) (o' := freshO g orig) hf hdf ho' hrb
    (.pre (by simp [LStks.orig1, LStks.all]) .nil)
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
  exact ⟨_, h3⟩

theorem copy1_RBo (hg : g.WellFormed) (ht : Typed g dp ty) {f x : NodeId}
    (hf : g.kind f = .fan true) (hx : g.kind x = .lam ∨ g.kind x = .app) (hp : g.PairHyp f x)
    (hnew : ∀ i, g.size ≤ i → dp i = true)
    (hrb : RB g orig dp wlab (g.get (P 0)) (wlab (P 0)) {} [] t) :
    ∃ wlab', RB (g.stepCopy f x) (origCp g orig f) dp wlab' ((g.stepCopy f x).get (P 0))
      (wlab' (P 0)) {} [] t := by
  obtain ⟨hdf, hdx⟩ := ht.copier_dp hg (Or.inl hf) hx hp.pu
  have hn : ∀ i, dp (cpN g i) = true := fun i => hnew _ (by cases i <;> simp [cpN, bi])
  rcases hx with hx | hx
  · exact ⟨_, CLCtx.stepCopyLam_RB ⟨hg, hf, hx, hp⟩ hdf hdx hn (hnew _ (by omega))
      (hnew _ (by omega)) hrb⟩
  · exact ⟨_, CACtx.stepCopyApp_RB ⟨hg, hf, hx, hp⟩ hdx hn (hnew _ (by omega))
      (hnew _ (by omega)) hrb⟩

theorem prom_RBo (hg : g.WellFormed) (ht : Typed g dp ty) {f x : NodeId}
    (hf : g.kind f = .fan false) (hx : g.kind x = .lam) (hp : g.PairHyp f x)
    (hnew : ∀ i, g.size ≤ i → dp i = true)
    (hrb : RB g orig dp wlab (g.get (P 0)) (wlab (P 0)) {} [] t) :
    ∃ wlab', RB (g.stepCopy f x) (origCp g (Function.update orig f (freshO g orig)) f) dp wlab'
      ((g.stepCopy f x).get (P 0)) (wlab' (P 0)) {} [] t := by
  obtain ⟨hdf, hdx⟩ := ht.promote_dp hg hf (Or.inl hx) hp.pu
  obtain ⟨w, r⟩ := stepCopy0Lam_RBo hg hf hx hp hdf hdx hnew hrb
  refine ⟨w, r.dp_congr (fun i hi => ?_)⟩
  have : i ≠ f := fun e => hi (e ▸ stepCopy_kind_f)
  simp [Function.update_apply, this]

theorem selCopy_RBo (hg : g.WellFormed) (ht : Typed g dp ty) {s x : NodeId} {b : Bool}
    (hs : g.kind s = .sel b) (hx : g.kind x = .lam ∨ g.kind x = .app) (hp : g.PairHyp s x)
    (hnew : ∀ i, g.size ≤ i → dp i = true)
    (hrb : RB g orig dp wlab (g.get (P 0)) (wlab (P 0)) {} [] t) :
    ∃ wlab', RB (g.stepSelCopy s x b) (origSCp g orig s) dp wlab'
      ((g.stepSelCopy s x b).get (P 0)) (wlab' (P 0)) {} [] t := by
  obtain ⟨hds, hdx⟩ := ht.copier_dp hg (Or.inr ⟨b, hs⟩) hx hp.pu
  rcases hx with hx | hx
  · exact ⟨_, SXCtx.stepSelCopyLam_RB ⟨hg, hs, hx, Or.inl rfl, hp⟩ hds hdx (hnew _ le_rfl)
      (hnew _ (by omega)) (hnew _ (by omega)) hrb⟩
  · exact ⟨_, SXCtx.stepSelCopyApp_RB ⟨hg, hs, hx, Or.inr rfl, hp⟩ hdx (hnew _ le_rfl)
      (hnew _ (by omega)) (hnew _ (by omega)) hrb⟩

/-- **Every non-β interaction preserves the readback, with the origins `stepOrig`.** -/
theorem stepPair_RBo (hg : g.WellFormed) (ht : Typed g dp ty) {u v : NodeId} {g' : Net}
    (hact : g.isActivePair u v = true) (h : g.stepPair u v = some g')
    (hnb : ¬ (g.kind u = .app ∧ g.kind v = .lam)) (hnb' : ¬ (g.kind u = .lam ∧ g.kind v = .app))
    (hrb : RB g orig dp wlab (g.get (P 0)) (wlab (P 0)) {} [] t) :
    ∃ wlab' : Endpoint → Label,
      RB g' (stepOrig g orig u v) (stepDp g dp u v) wlab' (g'.get (P 0)) (wlab' (P 0)) {} [] t := by
  have hp := PairHyp.of_active hact
  have hq := hp.symm
  have hrb' : RB g orig (stepDp g dp u v) wlab (g.get (P 0)) (wlab (P 0)) {} [] t :=
    hrb.dp_congr (fun i hi => stepDp_old (lt_size_of_kind' hg hi))
  have ht' : Typed g (stepDp g dp u v) ty := ht.dp_congr (fun i hi => stepDp_old hi)
  rcases hu : g.kind u with _ | _ | _ | _ | ⟨_ | _⟩ | ⟨_ | _⟩ | _ | _ <;>
  rcases hv : g.kind v with _ | _ | _ | _ | ⟨_ | _⟩ | ⟨_ | _⟩ | _ | _ <;>
  simp only [Net.stepPair, hu, hv, reduceCtorEq, Option.some.injEq] at h hnb hnb' <;>
  (try cases h)
  all_goals have hul : u < g.size := lt_size_of_kind' hg (by simp [hu])
  all_goals have hvl : v < g.size := lt_size_of_kind' hg (by simp [hv])
  all_goals simp only [stepOrig, hu, hv]
  all_goals first
    | exact (hnb ⟨‹_›, ‹_›⟩).elim
    | exact (hnb' ⟨‹_›, ‹_›⟩).elim
    | (exfalso; simp_all; done)
    | (refine ⟨_, stepErase_RB hg ‹_› ?_ hp hrb'⟩; simp [hv]; done)
    | (refine ⟨_, stepErase_RB hg ‹_› ?_ hq hrb'⟩; simp [hu]; done)
    | (refine ⟨_, stepErase_term_RB hg ‹_› ?_ hp hrb'⟩; simp [hv]; done)
    | (refine ⟨_, stepErase_term_RB hg ‹_› ?_ hq hrb'⟩; simp [hu]; done)
    | (refine copy1_RBo hg ht' hu ?_ hp ?_ hrb' <;> (first | (simp [hv]; done) | (intro i hi; simp [stepDp, Nat.not_lt.mpr hi, hu, hv]; done)))
    | (refine copy1_RBo hg ht' hv ?_ hq ?_ hrb' <;> (first | (simp [hu]; done) | (intro i hi; simp [stepDp, Nat.not_lt.mpr hi, hu, hv]; done)))
    | (refine prom_RBo hg ht' hu hv hp ?_ hrb'; intro i hi; simp [stepDp, Nat.not_lt.mpr hi, hu, hv]; done)
    | (refine prom_RBo hg ht' hv hu hq ?_ hrb'; intro i hi; simp [stepDp, Nat.not_lt.mpr hi, hu, hv]; done)
    | exact ⟨_, stepCopy0App_RB hg hu hv hp hrb'⟩
    | exact ⟨_, stepCopy0App_RB hg hv hu hq hrb'⟩
    | (refine selCopy_RBo hg ht' hu ?_ hp ?_ hrb' <;> (first | (simp [hv]; done) | (intro i hi; simp [stepDp, Nat.not_lt.mpr hi, hu, hv]; done)))
    | (refine selCopy_RBo hg ht' hv ?_ hq ?_ hrb' <;> (first | (simp [hu]; done) | (intro i hi; simp [stepDp, Nat.not_lt.mpr hi, hu, hv]; done)))
    | (refine stepAnn_RB ⟨hg, hu, hv, hp⟩ (ht'.fan1_dp hg hu) (ht'.fan1_dp hg hv) ?_ ?_ hrb' <;> simp [stepDp, hu, hv, ht.fan1_dp hg hu]; done)
    | (refine stepSelPick_RB ⟨hg, hu, hv, hp⟩ (ht'.sel_dp hg hu) (ht'.fan1_dp hg hv) ?_ hrb'; simp [stepDp, hu, hv]; done)
    | (refine stepSelPick_RB ⟨hg, hv, hu, hq⟩ (ht'.sel_dp hg hv) (ht'.fan1_dp hg hu) ?_ hrb'; simp [stepDp, hu, hv]; done)
    | (refine stepSelSel_RB ⟨hg, hu, hv, hp⟩ (ht'.sel_dp hg hu) (ht'.sel_dp hg hv) ?_ hrb'; simp [stepDp, hu, hv]; done)
    | (refine ⟨_, stepSelComm_RB ⟨hg, hu, hv, hp⟩ (fun i => ?_) ?_ hrb'⟩
       · rw [stepDp_sf hu hv (by simp only [sC]; omega), if_neg (Nat.ne_of_gt (by simp only [sC]; omega))]
       · rw [stepDp_sf hu hv le_rfl, if_pos rfl, stepDp_old hvl])
    | (refine ⟨_, stepSelComm_RB ⟨hg, hv, hu, hq⟩ (fun i => ?_) ?_ hrb'⟩
       · rw [stepDp_fs hu hv (by simp only [sC]; omega), if_neg (Nat.ne_of_gt (by simp only [sC]; omega))]
       · rw [stepDp_fs hu hv le_rfl, if_pos rfl, stepDp_old hul])
    | (refine ⟨_, stepComm_RB (orig := orig) ⟨hg, hu, hv, hp, by simp⟩ ?_ ?_ hrb'⟩
       · intro j; rw [stepDp_ff hu hv (by cases j <;> simp [fC, bi]),
           if_pos (by cases j <;> simp [fC, bi]), stepDp_old hul]
       · intro i; rw [stepDp_ff hu hv (by cases i <;> simp [hC, bi] <;> omega),
           if_neg (by cases i <;> simp [hC, bi]), stepDp_old hvl])

/-- **A garbage step preserves the readback, with the origins `garbageOrig`.** -/
theorem garbage_RBo (hg : g.WellFormed) (ht : Typed g dp ty) {e : NodeId} {g' : Net}
    (he : g.kind e = .era) (h : g.garbage e = some g')
    (hrb : RB g orig dp wlab (g.get (P 0)) (wlab (P 0)) {} [] t) :
    ∃ (ty' : Endpoint → PT) (wlab' : Endpoint → Label), Typed g' (gDp g dp) ty' ∧
      RB g' (garbageOrig g orig e) (gDp g dp) wlab' (g'.get (P 0)) (wlab' (P 0)) {} [] t := by
  have hrb0 : RB g orig (gDp g dp) wlab (g.get (P 0)) (wlab (P 0)) {} [] t :=
    hrb.dp_congr (fun i hi => by simp [gDp, lt_size_of_kind' hg hi])
  have ht0 : Typed g (gDp g dp) ty := ht.dp_congr (fun i hi => by simp [gDp, hi])
  obtain ⟨ty', ht'⟩ := ht.garbage hg he h (dp' := gDp g dp) (fun i hi => by simp [gDp, hi])
    (by simp [gDp])
  refine ⟨ty', ?_⟩
  have hdn : gDp g dp g.size = true := by simp [gDp]
  obtain ⟨hel, he0⟩ := nd_of_kind hg he (by simp)
  have hPe : g.Active (P e) := ⟨hel, by simp [P, he, Kind.hasPort]⟩
  have hsym := hg.symm _ hPe
  have hta := hg.target_active _ hPe
  unfold garbageOrig
  unfold garbage at h
  generalize htg : g.get (P e) = tg at h hsym hta ⊢
  obtain ⟨x, q⟩ := tg
  simp only at h ⊢
  split at h
  · cases h
  rename_i hc
  simp only [not_or] at hc
  obtain ⟨hq, hne⟩ := hc
  have hne' := Ne.symm hne
  have hxl := hta.1
  have hx0 : x ≠ 0 := by
    rintro rfl; have := hta.2; cases q <;> simp_all [hg.root_kind, Kind.hasPort]
  split at h <;> cases h <;> rename_i hk <;> simp only [hk]
  · obtain ⟨d, w, hd, r⟩ := garbageFan0_RB' (k := false) (orig := orig) (wlab := wlab)
      ⟨hg, he, hk, htg, hne, by unfold gbm; simp only [Bool.not_false]; replace_ok⟩ hdn hrb0
    refine ⟨w, ht', r.dp_congr (fun i hi => ?_)⟩
    have : i ≠ x := fun h' => hi (by rw [h', elimWire_kind, replace_kind,
      if_neg (Nat.ne_of_lt hxl), if_pos (by simp)])
    exact (hd i this).symm
  · obtain ⟨d, w, hd, r⟩ := garbageFan0_RB' (k := true) (orig := orig) (wlab := wlab)
      ⟨hg, he, hk, htg, hne, by unfold gbm; simp only [Bool.not_true]; replace_ok⟩ hdn hrb0
    refine ⟨w, ht', r.dp_congr (fun i hi => ?_)⟩
    have : i ≠ x := fun h' => hi (by rw [h', elimWire_kind, replace_kind,
      if_neg (Nat.ne_of_lt hxl), if_pos (by simp)])
    exact (hd i this).symm
  · exact ⟨_, ht', garbageFan1_RB (k := false) (orig := orig) (wlab := wlab)
      ⟨hg, he, hk, htg, hne, by unfold gbm; simp only [Bool.not_false]; replace_ok⟩
      (ht0.fan1_dp hg hk) hdn hrb0⟩
  · exact ⟨_, ht', garbageFan1_RB (k := true) (orig := orig) (wlab := wlab)
      ⟨hg, he, hk, htg, hne, by unfold gbm; simp only [Bool.not_true]; replace_ok⟩
      (ht0.fan1_dp hg hk) hdn hrb0⟩
  · exact ⟨_, ht', garbageSel_RB hg he hk htg hne (by replace_ok) hrb0⟩
  · have hxe : x ≠ e := hne
    have ok : ReplaceOK g [e, x] [.era, .era] [] [(P x, P g.size), (A2 x, P (g.size+1))] := by
      replace_ok
    exact ⟨_, ht', garbageApp_RB hg he hk htg hxe ok hrb0⟩

end Explicit

/-! ## The evaluator with origins -/

/-- `eagerAt`, also returning the new origins. -/
def eagerAtO (g : Net) (org : NodeId → Nat) (i : NodeId) : Option (Net × (NodeId → Nat)) :=
  if isEager (g.kind i) then
    let t := g.get (P i)
    if t.port = .prin ∧ g.isActivePair i t.node = true then
      (g.stepPair i t.node).map (·, stepOrig g org i t.node)
    else if g.kind i = .era then (g.garbage i).map (·, garbageOrig g org i) else none
  else none

theorem eagerAtO_fst (g : Net) (org : NodeId → Nat) (i : NodeId) :
    (eagerAtO g org i).map Prod.fst = g.eagerAt i := by
  unfold eagerAtO Net.eagerAt
  split
  · dsimp only; split
    · simp only [Option.map_map]; cases g.stepPair i (g.get (P i)).node <;> rfl
    · split
      · simp only [Option.map_map]; cases g.garbage i <;> rfl
      · rfl
  · rfl

def eagerOnceO (g : Net) (org : NodeId → Nat) : Option (Net × (NodeId → Nat)) :=
  ((List.range g.size).find? fun i => (g.eagerAt i).isSome).bind (eagerAtO g org)

theorem eagerOnceO_fst (g : Net) (org : NodeId → Nat) :
    (eagerOnceO g org).map Prod.fst = g.eagerOnce := by
  unfold eagerOnceO Net.eagerOnce
  cases ((List.range g.size).find? fun i => (g.eagerAt i).isSome) with
  | none => rfl
  | some i => exact eagerAtO_fst g org i

def eagerAllO : Nat → Net → (NodeId → Nat) → Net × (NodeId → Nat)
  | 0, g, org => (g, org)
  | fuel + 1, g, org =>
    match eagerOnceO g org with
    | none => (g, org)
    | some (g', org') => eagerAllO fuel g' org'

theorem eagerAllO_fst : ∀ (fuel : Nat) (g : Net) (org : NodeId → Nat),
    (eagerAllO fuel g org).1 = Net.eagerAll fuel g
  | 0, _, _ => rfl
  | fuel + 1, g, org => by
    have h := eagerOnceO_fst g org
    unfold eagerAllO Net.eagerAll
    cases ho : eagerOnceO g org with
    | none => rw [ho] at h; simp at h; rw [← h]
    | some p =>
      obtain ⟨g', org'⟩ := p
      rw [ho] at h; simp at h; rw [← h]; exact eagerAllO_fst fuel g' org'

/-- `run`, carrying the ghost origins of the simulation. -/
def runO (eagerFuel walk : Nat) : Nat → Net → (NodeId → Nat) → Net × (NodeId → Nat) × Bool
  | 0, g, org => let p := eagerAllO eagerFuel g org; (p.1, p.2, false)
  | steps + 1, g, org =>
    let p := eagerAllO eagerFuel g org
    match p.1.findRedex walk with
    | none => (p.1, p.2, true)
    | some (u, v) =>
      match p.1.stepPair u v with
      | none => (p.1, p.2, false)
      | some g' => runO eagerFuel walk steps g' (stepOrig p.1 p.2 u v)

theorem runO_fst (eagerFuel walk : Nat) : ∀ (steps : Nat) (g : Net) (org : NodeId → Nat),
    (runO eagerFuel walk steps g org).1 = (run eagerFuel walk steps g).1 ∧
    (runO eagerFuel walk steps g org).2.2 = (run eagerFuel walk steps g).2
  | 0, g, org => by simp [runO, Net.run, eagerAllO_fst]
  | steps + 1, g, org => by
    simp only [runO, Net.run, eagerAllO_fst]
    rcases hf : (Net.eagerAll eagerFuel g).findRedex walk with _ | ⟨u, v⟩
    · simp
    · simp only
      rcases hs : (Net.eagerAll eagerFuel g).stepPair u v with _ | g'
      · simp
      · exact runO_fst eagerFuel walk steps g' _

/-- The evaluator reading back with its own origins. -/
def evalTermO (t : Term) (steps eagerFuel walk rb : Nat) : Option Term :=
  let r := runO eagerFuel walk steps (termToNet t) (fun i => i)
  if r.2.2 then r.1.readback r.2.1 rb else none

/-! ## The invariant through the eager phase, with origins -/

/-- A well-formed, wire-free, typed net reading back to `t` with origins `org`. -/
def OInv (g : Net) (org : NodeId → Nat) (t : LTerm) : Prop :=
  g.WellFormed ∧ g.NoWire ∧ ∃ (dp : NodeId → Bool) (ty : Endpoint → PT) (wlab : Endpoint → Label),
    Typed g dp ty ∧ RB g org dp wlab (g.get (P 0)) (wlab (P 0)) {} [] t

theorem OInv.eagerAtO {g : Net} {org : NodeId → Nat} {t : LTerm} (hi : OInv g org t) {i : NodeId}
    {p : Net × (NodeId → Nat)} (h : eagerAtO g org i = some p) : OInv p.1 p.2 t := by
  obtain ⟨hg, hnw, dp, ty, wlab, ht, hrb⟩ := hi
  have hfst := eagerAtO_fst g org i
  rw [h] at hfst
  have hg' := eagerAt_wf hg hfst.symm
  have hnw' := hnw.eagerAt hfst.symm
  refine ⟨hg', hnw', ?_⟩
  unfold Net.eagerAtO at h
  split at h
  · rename_i h1
    have hk : g.kind i ≠ .app ∧ g.kind i ≠ .lam := by
      constructor <;> intro hk <;> rw [hk] at h1 <;> cases h1
    dsimp only at h
    split at h
    · rename_i h2
      obtain ⟨g', hs, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨ty', ht'⟩ := ht.stepPair hg h2.2 hs
      obtain ⟨w, r⟩ := stepPair_RBo hg ht h2.2 hs (fun c => hk.1 c.1) (fun c => hk.2 c.1) hrb
      exact ⟨_, ty', w, ht', r⟩
    · split at h
      · rename_i h3
        obtain ⟨g', hs, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨ty', w, ht', r⟩ := garbage_RBo hg ht h3 hs hrb
        exact ⟨_, ty', w, ht', r⟩
      · cases h
  · cases h

theorem OInv.eagerOnceO {g : Net} {org : NodeId → Nat} {t : LTerm} (hi : OInv g org t)
    {p : Net × (NodeId → Nat)} (h : eagerOnceO g org = some p) : OInv p.1 p.2 t := by
  unfold Net.eagerOnceO at h
  cases hf : (List.range g.size).find? (fun i => (g.eagerAt i).isSome) with
  | none => rw [hf] at h; cases h
  | some i => rw [hf] at h; exact hi.eagerAtO h

theorem OInv.eagerAllO {t : LTerm} : ∀ (fuel : Nat) {g : Net} {org : NodeId → Nat}, OInv g org t →
    OInv (eagerAllO fuel g org).1 (eagerAllO fuel g org).2 t
  | 0, _, _, hi => hi
  | fuel + 1, g, org, hi => by
    unfold Net.eagerAllO
    cases h : Net.eagerOnceO g org with
    | none => exact hi
    | some p => exact OInv.eagerAllO fuel (hi.eagerOnceO h)

/-- **The evaluator's own readback is the erasure of the `RB` term.** -/
theorem OInv.readback {g : Net} {org : NodeId → Nat} {t : LTerm} (hi : OInv g org t) :
    ∃ N, ∀ fuel, N ≤ fuel → g.readback org fuel = some t.erase := by
  obtain ⟨_, hnw, dp, ty, wlab, _, hrb⟩ := hi
  exact hrb.to_readbackAux hnw

/-- The initial net. -/
theorem OInv.init {t : Term} (h : IsEALTypable 1 t) : ∃ u : LTerm, u.erase = t ∧
    OInv (termToNet t) (fun i => i) u := by
  obtain ⟨d, -, -, ⟨ty, hty⟩, u, hrb, hu⟩ := init_EAL1 h (fun _ => []) []
  refine ⟨u, hu, termToNet_wf (IsEALTypable.closed h), NoWire.termToNet t, _, ty, fun _ => [], hty, hrb⟩

/-- **A β step with origins** (they do not change), given `huniq` and, at depth 0, `Pristine0`
for the data at hand. -/
theorem OInv.beta {g : Net} {org : NodeId → Nat} {t : LTerm} {dp : NodeId → Bool}
    {ty : Endpoint → PT} {wlab : Endpoint → Label} (hg : g.WellFormed) (hnw : g.NoWire)
    (ht : Typed g dp ty) (hdtop : ∀ i, g.size ≤ i → dp i = true)
    (hrb : RB g org dp wlab (g.get (P 0)) (wlab (P 0)) {} [] t) {a l : NodeId}
    (ha : g.kind a = .app) (hl : g.kind l = .lam) (hact : g.isActivePair a l = true)
    (huniq : ∀ m, m ≠ a → g.kind m = .app → ∀ cs,
      Relation.ReflTransGen (Child g org dp) (A1 m, cs) (g.get (P 0), {}) → ∀ bs b,
      ¬ RB g org dp wlab (g.get (P m)) (wlab (P m)) (cs.fz (dp m)) bs (.lam (wlab (P a)) b))
    (hpr : dp a = false → Pristine0 g org dp a l) :
    OInv (g.stepBeta a l) (stepOrig g org a l) (LTerm.lFullStep (wlab (P a)) t) := by
  have hp := PairHyp.of_active hact
  have hs : g.stepPair a l = some (g.stepBeta a l) := by simp [Net.stepPair, ha, hl]
  have ho : stepOrig g org a l = org := by simp [stepOrig, ha, hl]
  rw [ho]
  obtain ⟨ty', w, ht', r⟩ := beta_RB hg ht hdtop ha hl hp huniq hpr hrb
  exact ⟨stepPair_wf hg hact hs, hnw.stepPair hs, _, ty', w, ht', r⟩

/-- A non-β interaction, as the walk fires it, with origins. -/
theorem OInv.stepPair {g : Net} {org : NodeId → Nat} {t : LTerm} (hi : OInv g org t)
    {u v : NodeId} {g' : Net} (hact : g.isActivePair u v = true) (h : g.stepPair u v = some g')
    (hnb : ¬ (g.kind u = .app ∧ g.kind v = .lam)) (hnb' : ¬ (g.kind u = .lam ∧ g.kind v = .app)) :
    OInv g' (stepOrig g org u v) t := by
  obtain ⟨hg, hnw, dp, ty, wlab, ht, hrb⟩ := hi
  obtain ⟨ty', ht'⟩ := ht.stepPair hg hact h
  obtain ⟨w, r⟩ := stepPair_RBo hg ht hact h hnb hnb' hrb
  exact ⟨stepPair_wf hg hact h, hnw.stepPair h, _, ty', w, ht', r⟩

/-- When the walk finds nothing (with enough fuel), the evaluator's readback is β-normal. -/
theorem OInv.normal_of_walk_none {g : Net} {org : NodeId → Nat} {t : LTerm} (hi : OInv g org t) :
    ∃ N, ∀ fuel, N ≤ fuel → g.findRedex fuel = none → IsNormal t.erase := by
  obtain ⟨hg, hnw, dp, ty, wlab, _, hrb⟩ := hi
  exact hrb.normal_of_walk_none hg hnw

/-! ## Soundness: the readback only moves forward by β -/

theorem _root_.LambdaEval.EAL1.LTerm.LParStep.erase {F : Label → Prop} {t t' : LTerm}
    (h : EAL1.LTerm.LParStep F t t') : ParStep t.erase t'.erase := by
  induction h with
  | var l n => exact .var n
  | lam l _ ih => exact .lam ih
  | app l _ _ ihf iha => exact .app ihf iha
  | beta lApp β _ _ _ ihb iha =>
    simp only [EAL1.LTerm.erase, EAL1.LTerm.erase_addLabel, EAL1.LTerm.erase_substLBeta]
    exact .beta ihb iha

theorem lFullStep_parStep (β : Label) (u : LTerm) : ParStep u.erase (LTerm.lFullStep β u).erase :=
  (EAL1.LTerm.lFullStep_to_LParStep β u).erase

/-- A normal parallel reduct of `t` is its normal form. -/
theorem eq_nf_of_parSteps {t r nf : Term} {L : Nat} (h : ParSteps t r) (hr : IsNormal r)
    (hn : NormalizesIn BetaStep L t nf) : r = nf := by
  obtain ⟨M, hM⟩ := h.toStepsIn
  exact normalForm_unique ⟨hM, hr⟩ hn

/-- `OInv`, for some parallel reduct of `t₀`. -/
def OInvR (t₀ : Term) (g : Net) (org : NodeId → Nat) : Prop :=
  ∃ u : LTerm, ParSteps t₀ u.erase ∧ OInv g org u

theorem OInvR.init {t : Term} (h : IsEALTypable 1 t) : OInvR t (termToNet t) (fun i => i) := by
  obtain ⟨u, hu, hi⟩ := OInv.init h
  exact ⟨u, hu ▸ .refl _, hi⟩

theorem OInvR.eagerAllO {t₀ : Term} (fuel : Nat) {g : Net} {org : NodeId → Nat}
    (h : OInvR t₀ g org) : OInvR t₀ (eagerAllO fuel g org).1 (eagerAllO fuel g org).2 := by
  obtain ⟨u, hu, hi⟩ := h
  exact ⟨u, hu, hi.eagerAllO fuel⟩

/-- The final readback of a run that stopped because the walk found nothing (with enough fuel)
is the normal form. -/
theorem OInvR.readback_nf {t₀ nf : Term} {L : Nat} (hn : NormalizesIn BetaStep L t₀ nf) {g : Net}
    {org : NodeId → Nat} (h : OInvR t₀ g org) :
    ∃ N, ∀ fuel, N ≤ fuel → g.findRedex fuel = none →
      ∃ R, ∀ rb, R ≤ rb → g.readback org rb = some nf := by
  obtain ⟨u, hu, hi⟩ := h
  obtain ⟨N, hN⟩ := hi.normal_of_walk_none
  obtain ⟨R, hR⟩ := hi.readback
  refine ⟨N, fun fuel hf hw => ⟨R, fun rb hrb => ?_⟩⟩
  rw [hR rb hrb, eq_nf_of_parSteps hu (hN fuel hf hw) hn]

theorem OInvR.stepPair {t₀ : Term} {g : Net} {org : NodeId → Nat} (h : OInvR t₀ g org)
    {u v : NodeId} {g' : Net} (hact : g.isActivePair u v = true) (hs : g.stepPair u v = some g')
    (hnb : ¬ (g.kind u = .app ∧ g.kind v = .lam)) (hnb' : ¬ (g.kind u = .lam ∧ g.kind v = .app)) :
    OInvR t₀ g' (stepOrig g org u v) := by
  obtain ⟨w, hw, hi⟩ := h
  exact ⟨w, hw, hi.stepPair hact hs hnb hnb'⟩

/-- A β step, given its two premises for the ghost data at hand. -/
theorem OInvR.beta {t₀ : Term} {g : Net} {org : NodeId → Nat} {t : LTerm} {dp : NodeId → Bool}
    {ty : Endpoint → PT} {wlab : Endpoint → Label} (ht₀ : ParSteps t₀ t.erase) (hg : g.WellFormed)
    (hnw : g.NoWire) (ht : Typed g dp ty) (hdtop : ∀ i, g.size ≤ i → dp i = true)
    (hrb : RB g org dp wlab (g.get (P 0)) (wlab (P 0)) {} [] t) {a l : NodeId}
    (ha : g.kind a = .app) (hl : g.kind l = .lam) (hact : g.isActivePair a l = true)
    (huniq : ∀ m, m ≠ a → g.kind m = .app → ∀ cs,
      Relation.ReflTransGen (Child g org dp) (A1 m, cs) (g.get (P 0), {}) → ∀ bs b,
      ¬ RB g org dp wlab (g.get (P m)) (wlab (P m)) (cs.fz (dp m)) bs (.lam (wlab (P a)) b))
    (hpr : dp a = false → Pristine0 g org dp a l) :
    OInvR t₀ (g.stepBeta a l) (stepOrig g org a l) :=
  ⟨_, ht₀.trans (.step (lFullStep_parStep _ _) (.refl _)),
    OInv.beta hg hnw ht hdtop hrb ha hl hact huniq hpr⟩

end Net
end SL2
end LambdaEval
