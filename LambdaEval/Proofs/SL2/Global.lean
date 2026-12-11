import LambdaEval.Proofs.SL2.InitTyped
import LambdaEval.Proofs.SL2.SimPromote
import LambdaEval.Proofs.SL2.SimBeta
import LambdaEval.Proofs.SL2.SimBeta0

/-!
# Composing Typing and Readback

The simulation theorems (`*_RB`) use one depth function for the net before and after a step,
with premises on the depths of the nodes the step allocates. `RB` reads `dp` only at live nodes
(`RB.dp_congr`), so the depths of not-yet-allocated nodes can be chosen freely before the step.
-/

namespace LambdaEval
namespace SL2
namespace Net

open EAL1 (Label LTerm)

variable {g : Net} {orig : NodeId → Nat} {wlab : Endpoint → Label}

/-- **`RB` depends on `dp` only at live nodes.** -/
theorem RB.dp_congr {dp dp' : NodeId → Bool} (hd : ∀ i, g.kind i ≠ .dead → dp' i = dp i)
    {e : Endpoint} {acc : Label} {cs : LStks} {bs : List (NodeId × LStks)} {u : LTerm}
    (h : RB g orig dp wlab e acc cs bs u) : RB g orig dp' wlab e acc cs bs u := by
  induction h with
  | lam_prin hk hp _ ih =>
    have he := hd _ (by rw [hk]; simp)
    exact .lam_prin hk hp (by rw [he]; exact ih)
  | lam_var hk hp hl hx =>
    have he := hd _ (by rw [hk]; simp)
    exact .lam_var hk hp hl (by rw [he]; exact hx)
  | app hk hp _ _ ihf iha =>
    have he := hd _ (by rw [hk]; simp)
    exact .app hk hp (by rw [he]; exact ihf) (by rw [he]; exact iha)
  | fan_aux hk hb h1 h2 _ ih =>
    have he := hd _ (by rw [hk]; simp)
    exact .fan_aux hk hb h1 (by rw [he]; exact h2) (by rw [he]; exact ih)
  | fan_prin hk hp hdp _ ih =>
    have he := hd _ (by rw [hk]; simp)
    exact .fan_prin hk hp (by rw [he]; exact hdp) ih
  | sel_aux hk hp h1 _ ih =>
    have he := hd _ (by rw [hk]; simp)
    exact .sel_aux hk hp h1 (by rw [he]; exact ih)
  | sel_prin hk hp hdp _ ih =>
    have he := hd _ (by rw [hk]; simp)
    exact .sel_prin hk hp (by rw [he]; exact hdp) ih
  | wire_prin hk hp _ ih =>
    have he := hd _ (by rw [hk]; simp)
    exact .wire_prin hk hp (by rw [he]; exact ih)
  | wire_aux hk hp _ ih =>
    have he := hd _ (by rw [hk]; simp)
    exact .wire_aux hk hp (by rw [he]; exact ih)

/-- Typing depends on `dp` only below `g.size`. -/
theorem Typed.dp_congr {dp dp' : NodeId → Bool} {ty : Endpoint → PT}
    (hd : ∀ i, i < g.size → dp' i = dp i) (h : Typed g dp ty) : Typed g dp' ty :=
  ⟨h.edge, fun i hi => by rw [hd i hi]; exact h.node i hi⟩

theorem stepCopy_kind_f {f x : NodeId} : (g.stepCopy f x).kind f = .dead := by
  unfold Net.stepCopy; simp [replace_kind]

theorem Typed.fan1_dp {dp : NodeId → Bool} {ty : Endpoint → PT} (ht : Typed g dp ty)
    (hg : g.WellFormed) {f : NodeId} (hf : g.kind f = .fan true) : dp f = true := by
  have := ht.node f (lt_size_of_kind' hg (by rw [hf]; decide))
  rw [hf] at this; exact this.1

theorem Typed.sel_dp {dp : NodeId → Bool} {ty : Endpoint → PT} (ht : Typed g dp ty)
    (hg : g.WellFormed) {s : NodeId} {b : Bool} (hs : g.kind s = .sel b) : dp s = true := by
  have := ht.node s (lt_size_of_kind' hg (by rw [hs]; simp))
  rw [hs] at this; exact this.1

section Rules

variable {dp : NodeId → Bool} {ty : Endpoint → PT} {t : LTerm}

theorem copy_RB (hg : g.WellFormed) (ht : Typed g dp ty) {f x : NodeId} {c : Bool}
    (hf : g.kind f = .fan c) (hx : g.kind x = .lam ∨ g.kind x = .app) (hp : g.PairHyp f x)
    (hnew : ∀ i, g.size ≤ i → dp i = true)
    (hrb : RB g orig dp wlab (g.get (P 0)) (wlab (P 0)) {} [] t) :
    ∃ (orig' : NodeId → Nat) (wlab' : Endpoint → Label),
      RB (g.stepCopy f x) orig' dp wlab' ((g.stepCopy f x).get (P 0)) (wlab' (P 0)) {} [] t := by
  cases c with
  | true =>
    obtain ⟨hdf, hdx⟩ := ht.copier_dp hg (Or.inl hf) hx hp.pu
    have hn : ∀ i, dp (cpN g i) = true := fun i => hnew _ (by cases i <;> simp [cpN, bi])
    rcases hx with hx | hx
    · exact ⟨_, _, CLCtx.stepCopyLam_RB ⟨hg, hf, hx, hp⟩ hdf hdx hn (hnew _ (by omega))
        (hnew _ (by omega)) hrb⟩
    · exact ⟨_, _, CACtx.stepCopyApp_RB ⟨hg, hf, hx, hp⟩ hdx hn (hnew _ (by omega))
        (hnew _ (by omega)) hrb⟩
  | false =>
    obtain ⟨hdf, hdx⟩ := ht.promote_dp hg hf hx hp.pu
    rcases hx with hx | hx
    · obtain ⟨o, d', w, hd', r⟩ := stepCopy0Lam_RB hg hf hx hp hdf hdx hnew hrb
      exact ⟨o, w, r.dp_congr (fun i hi => (hd' i (fun e => hi (e ▸ stepCopy_kind_f))).symm)⟩
    · exact ⟨_, _, stepCopy0App_RB hg hf hx hp hrb⟩

theorem selCopy_RB (hg : g.WellFormed) (ht : Typed g dp ty) {s x : NodeId} {b : Bool}
    (hs : g.kind s = .sel b) (hx : g.kind x = .lam ∨ g.kind x = .app) (hp : g.PairHyp s x)
    (hnew : ∀ i, g.size ≤ i → dp i = true)
    (hrb : RB g orig dp wlab (g.get (P 0)) (wlab (P 0)) {} [] t) :
    ∃ (orig' : NodeId → Nat) (wlab' : Endpoint → Label),
      RB (g.stepSelCopy s x b) orig' dp wlab' ((g.stepSelCopy s x b).get (P 0)) (wlab' (P 0))
        {} [] t := by
  obtain ⟨hds, hdx⟩ := ht.copier_dp hg (Or.inr ⟨b, hs⟩) hx hp.pu
  rcases hx with hx | hx
  · exact ⟨_, _, SXCtx.stepSelCopyLam_RB ⟨hg, hs, hx, Or.inl rfl, hp⟩ hds hdx (hnew _ le_rfl)
      (hnew _ (by omega)) (hnew _ (by omega)) hrb⟩
  · exact ⟨_, _, SXCtx.stepSelCopyApp_RB ⟨hg, hs, hx, Or.inr rfl, hp⟩ hdx (hnew _ le_rfl)
      (hnew _ (by omega)) (hnew _ (by omega)) hrb⟩

theorem ann_RB (hg : g.WellFormed) (ht : Typed g dp ty) {f h : NodeId}
    (hf : g.kind f = .fan true) (hh : g.kind h = .fan true) (hp : g.PairHyp f h)
    (hn : dp g.size = true) (hn1 : dp (g.size + 1) = true)
    (hrb : RB g orig dp wlab (g.get (P 0)) (wlab (P 0)) {} [] t) :
    ∃ (orig' : NodeId → Nat) (wlab' : Endpoint → Label),
      RB (g.stepAnn f h) orig' dp wlab' ((g.stepAnn f h).get (P 0)) (wlab' (P 0)) {} [] t := by
  obtain ⟨w, r⟩ := stepAnn_RB ⟨hg, hf, hh, hp⟩ (ht.fan1_dp hg hf) (ht.fan1_dp hg hh) hn hn1 hrb
  exact ⟨_, w, r⟩

theorem comm_RB (hg : g.WellFormed) {f h : NodeId} {c d : Bool}
    (hf : g.kind f = .fan c) (hh : g.kind h = .fan d) (hp : g.PairHyp f h)
    (nn : ¬ (c = true ∧ d = true))
    (hdf : ∀ j, dp (fC g j) = dp f) (hdh : ∀ i, dp (hC g i) = dp h)
    (hrb : RB g orig dp wlab (g.get (P 0)) (wlab (P 0)) {} [] t) :
    ∃ (orig' : NodeId → Nat) (wlab' : Endpoint → Label),
      RB (g.stepComm f h) orig' dp wlab' ((g.stepComm f h).get (P 0)) (wlab' (P 0)) {} [] t :=
  ⟨_, _, stepComm_RB (orig := orig) ⟨hg, hf, hh, hp, nn⟩ hdf hdh hrb⟩

theorem pick_RB (hg : g.WellFormed) (ht : Typed g dp ty) {s f : NodeId} {b : Bool}
    (hs : g.kind s = .sel b) (hf : g.kind f = .fan true) (hp : g.PairHyp s f)
    (hn : dp g.size = true)
    (hrb : RB g orig dp wlab (g.get (P 0)) (wlab (P 0)) {} [] t) :
    ∃ (orig' : NodeId → Nat) (wlab' : Endpoint → Label),
      RB (g.stepSelPick s f b) orig' dp wlab' ((g.stepSelPick s f b).get (P 0)) (wlab' (P 0))
        {} [] t := by
  obtain ⟨w, r⟩ := stepSelPick_RB ⟨hg, hs, hf, hp⟩ (ht.sel_dp hg hs) (ht.fan1_dp hg hf) hn hrb
  exact ⟨_, w, r⟩

theorem selComm_RB (hg : g.WellFormed) {s f : NodeId} {b : Bool}
    (hs : g.kind s = .sel b) (hf : g.kind f = .fan false) (hp : g.PairHyp s f)
    (hdC : ∀ i, dp (sC g i) = true) (hdn : dp g.size = dp f)
    (hrb : RB g orig dp wlab (g.get (P 0)) (wlab (P 0)) {} [] t) :
    ∃ (orig' : NodeId → Nat) (wlab' : Endpoint → Label),
      RB (g.stepSelComm s f b) orig' dp wlab' ((g.stepSelComm s f b).get (P 0)) (wlab' (P 0))
        {} [] t :=
  ⟨_, _, stepSelComm_RB ⟨hg, hs, hf, hp⟩ hdC hdn hrb⟩

theorem selSel_RB (hg : g.WellFormed) (ht : Typed g dp ty) {s s' : NodeId} {b c : Bool}
    (hs : g.kind s = .sel b) (hs' : g.kind s' = .sel c) (hp : g.PairHyp s s')
    (hn : dp g.size = true)
    (hrb : RB g orig dp wlab (g.get (P 0)) (wlab (P 0)) {} [] t) :
    ∃ (orig' : NodeId → Nat) (wlab' : Endpoint → Label),
      RB (g.stepSelSel s s' b c) orig' dp wlab' ((g.stepSelSel s s' b c).get (P 0)) (wlab' (P 0))
        {} [] t := by
  obtain ⟨w, r⟩ := stepSelSel_RB ⟨hg, hs, hs', hp⟩ (ht.sel_dp hg hs) (ht.sel_dp hg hs') hn hrb
  exact ⟨_, w, r⟩

end Rules

/-- **Every non-β interaction preserves the readback**, with the depths `stepDp`. -/
theorem stepPair_RB (hg : g.WellFormed) {dp : NodeId → Bool} {ty : Endpoint → PT}
    (ht : Typed g dp ty) {u v : NodeId} {g' : Net}
    (hact : g.isActivePair u v = true) (h : g.stepPair u v = some g')
    (hnb : ¬ (g.kind u = .app ∧ g.kind v = .lam)) (hnb' : ¬ (g.kind u = .lam ∧ g.kind v = .app))
    {t : LTerm} (hrb : RB g orig dp wlab (g.get (P 0)) (wlab (P 0)) {} [] t) :
    ∃ (orig' : NodeId → Nat) (wlab' : Endpoint → Label),
      RB g' orig' (stepDp g dp u v) wlab' (g'.get (P 0)) (wlab' (P 0)) {} [] t := by
  have hp := PairHyp.of_active hact
  have hq := hp.symm
  have hrb' : RB g orig (stepDp g dp u v) wlab (g.get (P 0)) (wlab (P 0)) {} [] t :=
    hrb.dp_congr (fun i hi => stepDp_old (lt_size_of_kind' hg hi))
  have hold : ∀ i, g.kind i ≠ .dead → stepDp g dp u v i = dp i :=
    fun i hi => stepDp_old (lt_size_of_kind' hg hi)
  unfold Net.stepPair at h
  split at h <;> (try cases h) <;> rename_i hu hv
  all_goals first
    | exact (hnb ⟨‹_›, ‹_›⟩).elim
    | exact (hnb' ⟨‹_›, ‹_›⟩).elim
    | (refine ⟨_, _, stepErase_RB hg ‹_› ?_ hp hrb'⟩; simp [hv]; done)
    | (refine ⟨_, _, stepErase_RB hg ‹_› ?_ hq hrb'⟩; simp [hu]; done)
    | (refine ⟨_, _, stepErase_term_RB hg ‹_› ?_ hp hrb'⟩; simp [hv]; done)
    | (refine ⟨_, _, stepErase_term_RB hg ‹_› ?_ hq hrb'⟩; simp [hu]; done)
    | skip
  all_goals have ht' : Typed g (stepDp g dp u v) ty := ht.dp_congr (fun i hi => stepDp_old hi)
  all_goals first
    | (refine copy_RB hg ht' ‹_› ?_ hp ?_ hrb' <;> (first | (simp [hv]; done) | (intro i hi; simp [stepDp, Nat.not_lt.mpr hi, hu, hv]; done)))
    | (refine copy_RB hg ht' ‹_› ?_ hq ?_ hrb' <;> (first | (simp [hu]; done) | (intro i hi; simp [stepDp, Nat.not_lt.mpr hi, hu, hv]; done)))
    | (refine selCopy_RB hg ht' ‹_› ?_ hp ?_ hrb' <;> (first | (simp [hv]; done) | (intro i hi; simp [stepDp, Nat.not_lt.mpr hi, hu, hv]; done)))
    | (refine selCopy_RB hg ht' ‹_› ?_ hq ?_ hrb' <;> (first | (simp [hu]; done) | (intro i hi; simp [stepDp, Nat.not_lt.mpr hi, hu, hv]; done)))
    | skip
  all_goals have hul : u < g.size := lt_size_of_kind' hg (by simp [hu])
  all_goals have hvl : v < g.size := lt_size_of_kind' hg (by simp [hv])
  all_goals first
    | (refine ann_RB hg ht' hu hv hp ?_ ?_ hrb' <;> simp [stepDp, hu, hv, ht.fan1_dp hg hu]; done)
    | (refine pick_RB hg ht' hu hv hp ?_ hrb'; simp [stepDp, hu, hv]; done)
    | (refine pick_RB hg ht' hv hu hq ?_ hrb'; simp [stepDp, hu, hv]; done)
    | (refine selSel_RB hg ht' hu hv hp ?_ hrb'; simp [stepDp, hu, hv]; done)
    | (refine selComm_RB hg hu hv hp (fun i => ?_) ?_ hrb'
       · rw [stepDp_sf hu hv (by simp only [sC]; omega), if_neg (Nat.ne_of_gt (by simp only [sC]; omega))]
       · rw [stepDp_sf hu hv le_rfl, if_pos rfl, stepDp_old hvl])
    | (refine selComm_RB hg hv hu hq (fun i => ?_) ?_ hrb'
       · rw [stepDp_fs hu hv (by simp only [sC]; omega), if_neg (Nat.ne_of_gt (by simp only [sC]; omega))]
       · rw [stepDp_fs hu hv le_rfl, if_pos rfl, stepDp_old hul])
    | (refine comm_RB hg hu hv hp ?_ ?_ ?_ hrb'
       · simp_all
       · intro j; rw [stepDp_ff hu hv (by cases j <;> simp [fC, bi]),
           if_pos (by cases j <;> simp [fC, bi]), stepDp_old hul]
       · intro i; rw [stepDp_ff hu hv (by cases i <;> simp [hC, bi] <;> omega),
           if_neg (by cases i <;> simp [hC, bi]), stepDp_old hvl])

/-! ## Garbage rules -/

/-- Depths after a garbage step: new nodes are depth 1. -/
def gDp (g : Net) (dp : NodeId → Bool) : NodeId → Bool := fun i => if i < g.size then dp i else true

theorem garbage_app {e : NodeId} {g' : Net} (h : g.garbage e = some g')
    (hk : g.kind (g.get (P e)).node = .app) :
    ∃ x, g.get (P e) = A1 x ∧ x ≠ e ∧
      g' = g.replace [e, x] [.era, .era] [] [(P x, P g.size), (A2 x, P (g.size+1))] := by
  unfold garbage at h
  generalize ht : g.get (P e) = t at h hk
  obtain ⟨x, q⟩ := t
  simp only at h hk
  split at h
  · cases h
  rename_i hc
  simp only [not_or] at hc
  rw [hk] at h
  cases q <;> simp at h
  exact ⟨x, rfl, hc.2, h.symm⟩

theorem garbage_RB' (hg : g.WellFormed) {dp : NodeId → Bool} {ty : Endpoint → PT}
    (ht : Typed g dp ty) {e : NodeId} {g' : Net} (he : g.kind e = .era)
    (h : g.garbage e = some g') {t : LTerm}
    (hrb : RB g orig dp wlab (g.get (P 0)) (wlab (P 0)) {} [] t) :
    ∃ (ty' : Endpoint → PT) (orig' : NodeId → Nat) (wlab' : Endpoint → Label),
      Typed g' (gDp g dp) ty' ∧ RB g' orig' (gDp g dp) wlab' (g'.get (P 0)) (wlab' (P 0)) {} [] t := by
  have hrb0 : RB g orig (gDp g dp) wlab (g.get (P 0)) (wlab (P 0)) {} [] t :=
    hrb.dp_congr (fun i hi => by simp [gDp, lt_size_of_kind' hg hi])
  have ht0 : Typed g (gDp g dp) ty := ht.dp_congr (fun i hi => by simp [gDp, hi])
  obtain ⟨ty', ht'⟩ := ht.garbage hg he h (dp' := gDp g dp) (fun i hi => by simp [gDp, hi])
    (by simp [gDp])
  by_cases hnapp : g.kind (g.get (P e)).node = .app
  · obtain ⟨x, hpe, hxe, rfl⟩ := garbage_app h hnapp
    have hx : g.kind x = .app := by rw [hpe] at hnapp; exact hnapp
    obtain ⟨hel, he0⟩ := nd_of_kind hg he (by simp)
    obtain ⟨hxl, hx0⟩ := nd_of_kind hg hx (by simp)
    have hPe : g.Active (P e) := ⟨hel, by simp [P, he, Kind.hasPort]⟩
    have hsym := hg.symm _ hPe
    rw [hpe] at hsym
    have hne := hxe
    have hne' := Ne.symm hxe
    have ok : ReplaceOK g [e, x] [.era, .era] [] [(P x, P g.size), (A2 x, P (g.size+1))] := by
      replace_ok
    exact ⟨ty', _, _, ht', garbageApp_RB hg he hx hpe hxe ok hrb0⟩
  · obtain ⟨o, d, w, hd, r⟩ := garbage_RB hg he h hnapp (fun i hk => ht0.fan1_dp hg hk)
      (by simp [gDp]) hrb0
    exact ⟨ty', o, w, ht', r.dp_congr (fun i hi => ((hd i).resolve_right hi).symm)⟩

/-! ## The readback invariant through the eager phase -/

/-- A typed net reading back to `t`. -/
def RInv (g : Net) (t : LTerm) : Prop :=
  ∃ (dp : NodeId → Bool) (ty : Endpoint → PT) (orig : NodeId → Nat) (wlab : Endpoint → Label),
    Typed g dp ty ∧ RB g orig dp wlab (g.get (P 0)) (wlab (P 0)) {} [] t

theorem RInv.stepPair (hg : g.WellFormed) {t : LTerm} (hi : RInv g t) {u v : NodeId} {g' : Net}
    (hact : g.isActivePair u v = true) (h : g.stepPair u v = some g')
    (hnb : ¬ (g.kind u = .app ∧ g.kind v = .lam)) (hnb' : ¬ (g.kind u = .lam ∧ g.kind v = .app)) :
    RInv g' t := by
  obtain ⟨dp, ty, orig, wlab, ht, hrb⟩ := hi
  obtain ⟨ty', ht'⟩ := ht.stepPair hg hact h
  obtain ⟨o, w, r⟩ := stepPair_RB hg ht hact h hnb hnb' hrb
  exact ⟨_, ty', o, w, ht', r⟩

theorem RInv.eagerAt (hg : g.WellFormed) {t : LTerm} (hi : RInv g t) {i : NodeId} {g' : Net}
    (h : g.eagerAt i = some g') : RInv g' t := by
  unfold Net.eagerAt at h
  dsimp only at h
  by_cases h1 : isEager (g.kind i) = true
  · rw [if_pos h1] at h
    have hk : g.kind i ≠ .app ∧ g.kind i ≠ .lam := by
      constructor <;> intro hk <;> rw [hk] at h1 <;> cases h1
    by_cases h2 : (g.get (P i)).port = .prin ∧ g.isActivePair i (g.get (P i)).node = true
    · rw [if_pos h2] at h
      exact hi.stepPair hg h2.2 h (fun c => hk.1 c.1) (fun c => hk.2 c.1)
    · rw [if_neg h2] at h
      by_cases h3 : g.kind i = .era
      · rw [if_pos h3] at h
        obtain ⟨dp, ty, orig, wlab, ht, hrb⟩ := hi
        obtain ⟨ty', o, w, ht', r⟩ := garbage_RB' hg ht h3 h hrb
        exact ⟨_, ty', o, w, ht', r⟩
      · rw [if_neg h3] at h; cases h
  · rw [if_neg h1] at h; cases h

theorem RInv.eagerOnce (hg : g.WellFormed) {t : LTerm} (hi : RInv g t) {g' : Net}
    (h : g.eagerOnce = some g') : RInv g' t := by
  unfold Net.eagerOnce at h
  cases hf : (List.range g.size).find? (fun i => (g.eagerAt i).isSome) with
  | none => rw [hf] at h; cases h
  | some i => rw [hf] at h; exact hi.eagerAt hg h

theorem RInv.eagerAll {t : LTerm} : ∀ (fuel : Nat) {g : Net}, g.WellFormed → RInv g t →
    RInv (Net.eagerAll fuel g) t
  | 0, _, _, hi => hi
  | fuel + 1, g, hg, hi => by
    unfold Net.eagerAll
    cases h : g.eagerOnce with
    | none => exact hi
    | some g' => exact RInv.eagerAll fuel (eagerOnce_wf hg h) (hi.eagerOnce hg h)

/-! ## The β step -/

/-- **A β step**, given the label-uniqueness premise (at root-reachable visits of `@` nodes) and, at depth 0, `Pristine0`. These two
premises are what remains to be derived from an invariant of reachable nets. -/
theorem beta_RB (hg : g.WellFormed) {dp : NodeId → Bool} {ty : Endpoint → PT}
    (ht : Typed g dp ty) (hdtop : ∀ i, g.size ≤ i → dp i = true) {a l : NodeId}
    (ha : g.kind a = .app) (hl : g.kind l = .lam) (hp : g.PairHyp a l)
    (huniq : ∀ m, m ≠ a → g.kind m = .app → ∀ cs,
      Relation.ReflTransGen (Child g orig dp) (A1 m, cs) (g.get (P 0), {}) → ∀ bs b,
      ¬ RB g orig dp wlab (g.get (P m)) (wlab (P m)) (cs.fz (dp m)) bs (.lam (wlab (P a)) b))
    (hpr : dp a = false → Pristine0 g orig dp a l) {t : LTerm}
    (hrb : RB g orig dp wlab (g.get (P 0)) (wlab (P 0)) {} [] t) :
    ∃ (ty' : Endpoint → PT) (wlab' : Endpoint → Label),
      Typed (g.stepBeta a l) dp ty' ∧
      RB (g.stepBeta a l) orig dp wlab' ((g.stepBeta a l).get (P 0)) (wlab' (P 0)) {} []
        (LTerm.lFullStep (wlab (P a)) t) := by
  obtain ⟨ty', ht'⟩ := ht.stepBeta hg ha hl hp (dp' := dp) (fun _ _ _ => rfl)
  have c : BetaCtx g a l := ⟨hg, ha, hl, hp⟩
  have hal := ht.beta_dp hg ha hl hp.pu
  have hn := hdtop g.size le_rfl
  have hn1 := hdtop (g.size + 1) (by omega)
  cases hda : dp a with
  | true =>
    obtain ⟨w, r⟩ := stepBeta1_RB c hda (hal ▸ hda) hn hn1 huniq hrb
    exact ⟨ty', w, ht', r⟩
  | false =>
    obtain ⟨w, r⟩ := stepBeta0_RB c (hpr hda) hda (hal ▸ hda) hn hn1 huniq hrb
    exact ⟨ty', w, ht', r⟩

end Net
end SL2
end LambdaEval
