import LambdaEval.Proofs.SL2.SimSel

/-!
# Readback Through Commutation

`Δᶜ ⋈ Δᵈ` with not both levels 1. A `Δ⁰` is transparent going up and dead from its principal
port, so an old path crosses the pair only from the `Δ⁰` side into a `Δ¹`:
`f.aux_i → f.prin → h.prin → h.aux_j` (pop `(orig h, j)`) becomes
`hᵢ.prin → hᵢ.aux_j → fⱼ.aux_i → fⱼ.prin`, where `hᵢ = n + 2 + i` is the copy of `h` on `f`'s
branch `i` and `fⱼ = n + j` the copy of `f` on `h`'s branch `j`.
-/

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace LambdaEval
namespace SL2
namespace Net

open EAL1 (Label LTerm)

local macro "nomega" : tactic => `(tactic| ((try simp only [LambdaEval.SL2.NodeId] at *); omega))

variable {g : Net} {orig : NodeId → Nat} {dp : NodeId → Bool} {wlab : Endpoint → Label}

theorem LStks.orig1_push_false (cs : LStks) (x : Ent) : (cs.push false x).orig1 = cs.orig1 := rfl

/-- Copy of `f` on `h`'s branch `j`, and copy of `h` on `f`'s branch `i`. -/
def fC (g : Net) (j : Bool) : NodeId := g.size + bi j
def hC (g : Net) (i : Bool) : NodeId := g.size + 2 + bi i

def commBM (g : Net) (f h : NodeId) : List (Endpoint × Endpoint) :=
  [(A1 f, P (g.size+2)), (A2 f, P (g.size+3)), (A1 h, P g.size), (A2 h, P (g.size+1))]

def commI (g : Net) : List (Endpoint × Endpoint) :=
  [(A1 (g.size+2), A1 g.size), (A2 (g.size+2), A1 (g.size+1)),
   (A1 (g.size+3), A2 g.size), (A2 (g.size+3), A2 (g.size+1))]

theorem stepComm_eq (f h : NodeId) :
    g.stepComm f h = g.replace [f, h] [g.kind f, g.kind f, g.kind h, g.kind h] (commI g)
      (commBM g f h) := rfl

def origComm (g : Net) (orig : NodeId → Nat) (f h : NodeId) (i : NodeId) : Nat :=
  if i = g.size ∨ i = g.size + 1 then orig f
  else if i = g.size + 2 ∨ i = g.size + 3 then orig h else orig i

def wlabComm (g : Net) (wlab : Endpoint → Label) (f h : NodeId) (x : Endpoint) : Label :=
  if x.node = g.size + 2 ∨ x.node = g.size + 3 then
    (if x.port = .prin then wlab (branch f (decide (x.node = g.size + 3))) else wlab (P f))
  else if x.node = g.size ∨ x.node = g.size + 1 then
    (if x.port = .prin then wlab (branch h (decide (x.node = g.size + 1))) else wlab (P h))
  else wlab x

def InComm (g : Net) (f h : NodeId) (i : NodeId) : Prop :=
  i = f ∨ i = h ∨ (g.size ≤ i ∧ i < g.size + 4)

instance (g : Net) (f h : NodeId) : DecidablePred (InComm g f h) := fun _ => by
  unfold InComm; infer_instance

theorem InHops.first {In : NodeId → Prop} {c y : Cfg} (h : InHops g orig dp wlab In c y) :
    ∃ c', Hop g orig dp wlab c c' ∧ (c' = y ∨ (In c'.1.node ∧ InHops g orig dp wlab In c' y)) := by
  cases h with
  | last _ hh => exact ⟨_, hh, Or.inl rfl⟩
  | cons _ hh hin hr => exact ⟨_, hh, Or.inr ⟨hin, hr⟩⟩

section Comm

variable {f h : NodeId} {c d : Bool}

structure CommCtx (g : Net) (orig : NodeId → Nat) (f h : NodeId) (c d : Bool) : Prop where
  wf : g.WellFormed
  hf : g.kind f = .fan c
  hh : g.kind h = .fan d
  pair : g.PairHyp f h
  nn : ¬ (c = true ∧ d = true)

/-- The simulation relation for commutation. -/
inductive CommR (g : Net) (wlab : Endpoint → Label) (orig : NodeId → Nat) (dp : NodeId → Bool) (f h : NodeId)
    (c d : Bool) : Cfg → Cfg → Prop
  | entF {i a cs} : CommR g wlab orig dp f h c d (branch f i, a, cs) (P (hC g i), a, cs)
  | entH {j a cs} : CommR g wlab orig dp f h c d (branch h j, a, cs) (P (fC g j), a, cs)
  | atH {i a} {cs : LStks} :
      CommR g wlab orig dp f h c d (P h, a ++ wlab (P f),
        ((cs.fz (dp f)).push c (orig f, i)).note (c || dp f) (orig f)) (P (hC g i), a, cs)
  | atF {j a} {cs : LStks} :
      CommR g wlab orig dp f h c d (P f, a ++ wlab (P h),
        ((cs.fz (dp h)).push d (orig h, j)).note (d || dp h) (orig h)) (P (fC g j), a, cs)

namespace CommCtx

variable (C : CommCtx g orig f h c d)
include C

theorem f_lt : f < g.size := (nd_of_kind C.wf C.hf (by simp)).1
theorem h_lt : h < g.size := (nd_of_kind C.wf C.hh (by simp)).1

theorem ok : ReplaceOK g [f, h] [.fan c, .fan c, .fan d, .fan d] (commI g) (commBM g f h) := by
  obtain ⟨hne, hpr, hpr'⟩ := C.pair
  have hne' := Ne.symm hne
  obtain ⟨hfl, hf0⟩ := nd_of_kind C.wf C.hf (by simp)
  obtain ⟨hhl, hh0⟩ := nd_of_kind C.wf C.hh (by simp)
  have hf := C.hf; have hh := C.hh
  unfold commBM commI
  replace_ok

theorem eq : g.stepComm f h =
    g.replace [f, h] [.fan c, .fan c, .fan d, .fan d] (commI g) (commBM g f h) := by
  rw [stepComm_eq, C.hf, C.hh]

theorem keys_nd : ((commBM g f h).map Prod.fst).Nodup := C.ok.keys_nodup
theorem vals_nd : ((commBM g f h).map Prod.snd).Nodup := (List.nodup_append.mp C.ok.new_nodup).2.1
theorem ends_nd : (iEnds (commI g)).Nodup := (List.nodup_append.mp C.ok.new_nodup).1

theorem img_f (i : Bool) : imgB (commBM g f h) (branch f i) = P (hC g i) := by
  cases i <;> exact imgB_of_mem C.keys_nd (by simp [commBM, branch, A1, A2, hC, bi, Nat.add_assoc])

theorem img_h (j : Bool) : imgB (commBM g f h) (branch h j) = P (fC g j) := by
  cases j <;> exact imgB_of_mem C.keys_nd (by simp [commBM, branch, A1, A2, fC, bi])

theorem img_out {y : Endpoint} (hy : y.node ≠ f ∧ y.node ≠ h) : imgB (commBM g f h) y = y := by
  apply imgB_of_not_key
  simp only [commBM, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
  rintro (rfl | rfl | rfl | rfl) <;> simp_all [A1, A2]

theorem get_hP (i : Bool) :
    (g.stepComm f h).get (P (hC g i)) = imgB (commBM g f h) (g.get (branch f i)) := by
  rw [C.eq]
  cases i
  all_goals
    refine replace_get_bm (by simp [P, hC, bi]; try omega) (lookupI_eq_none (by
      simp [iEnds, commI, P, A1, A2, hC, bi, Nat.add_assoc]))
      (revB_eq_of_mem C.vals_nd (by simp [commBM, branch, A1, A2, P, hC, bi, Nat.add_assoc]))

theorem get_fP (j : Bool) :
    (g.stepComm f h).get (P (fC g j)) = imgB (commBM g f h) (g.get (branch h j)) := by
  rw [C.eq]
  cases j
  all_goals
    refine replace_get_bm (by simp [P, fC, bi]; try omega) (lookupI_eq_none (by
      simp [iEnds, commI, P, A1, A2, fC, bi]))
      (revB_eq_of_mem C.vals_nd (by simp [commBM, branch, A1, A2, P, fC, bi]))

theorem get_hA (i j : Bool) :
    (g.stepComm f h).get (branch (hC g i) j) = branch (fC g j) i := by
  have hge : g.size ≤ (branch (hC g i) j).node := by rw [branch_node]; simp [hC]; omega
  rw [C.eq]
  refine replace_get_internal hge ?_
  cases i <;> cases j
  · exact lookupI_fst C.ends_nd (by simp [commI, branch, A1, A2, hC, fC, bi])
  · exact lookupI_fst C.ends_nd (by simp [commI, branch, A1, A2, hC, fC, bi])
  · exact lookupI_fst C.ends_nd (by simp [commI, branch, A1, A2, hC, fC, bi])
  · exact lookupI_fst C.ends_nd (by simp [commI, branch, A1, A2, hC, fC, bi])

theorem get_fA (i j : Bool) :
    (g.stepComm f h).get (branch (fC g j) i) = branch (hC g i) j := by
  have hge : g.size ≤ (branch (fC g j) i).node := by rw [branch_node]; simp [fC]
  rw [C.eq]
  refine replace_get_internal hge ?_
  cases i <;> cases j
  · exact lookupI_snd C.ends_nd (by simp [commI, branch, A1, A2, hC, fC, bi])
  · exact lookupI_snd C.ends_nd (by simp [commI, branch, A1, A2, hC, fC, bi])
  · exact lookupI_snd C.ends_nd (by simp [commI, branch, A1, A2, hC, fC, bi])
  · exact lookupI_snd C.ends_nd (by simp [commI, branch, A1, A2, hC, fC, bi])

theorem kind_fC (j : Bool) : (g.stepComm f h).kind (fC g j) = .fan c := by
  have hD : ∀ x ∈ [f, h], x < g.size := by simp [C.f_lt, C.h_lt]
  rw [C.eq]; unfold fC
  cases j
  · rw [show bi false = 0 from rfl, replace_kind_new hD]; rfl
  · rw [show bi true = 1 from rfl, replace_kind_new hD]; rfl

theorem kind_hC (i : Bool) : (g.stepComm f h).kind (hC g i) = .fan d := by
  have hD : ∀ x ∈ [f, h], x < g.size := by simp [C.f_lt, C.h_lt]
  rw [C.eq]; unfold hC
  cases i
  · rw [show g.size + 2 + bi false = g.size + 2 from rfl, replace_kind_new hD]; rfl
  · rw [show g.size + 2 + bi true = g.size + 3 from rfl, replace_kind_new hD]; rfl

theorem orig_fC (j : Bool) : origComm g orig f h (fC g j) = orig f := by
  unfold origComm fC bi; cases j <;> simp

theorem orig_hC (i : Bool) : origComm g orig f h (hC g i) = orig h := by
  unfold origComm hC bi
  cases i
  · simp
  · simp only [if_true]
    rw [if_neg (by nomega)]; simp

theorem wlab_hP (i : Bool) : wlabComm g wlab f h (P (hC g i)) = wlab (branch f i) := by
  cases i <;> simp [wlabComm, P, hC, bi]

theorem wlab_hA (i j : Bool) : wlabComm g wlab f h (branch (hC g i) j) = wlab (P f) := by
  cases i <;> cases j <;> simp [wlabComm, branch, A1, A2, hC, bi]

theorem wlab_fP (j : Bool) : wlabComm g wlab f h (P (fC g j)) = wlab (branch h j) := by
  cases j <;> simp [wlabComm, P, fC, bi]

theorem wlab_fA (i j : Bool) : wlabComm g wlab f h (branch (fC g j) i) = wlab (P h) := by
  cases i <;> cases j <;> simp [wlabComm, branch, A1, A2, fC, bi]

theorem key_cases {z : Endpoint} (hz : g.Active z) (hin : InComm g f h z.node)
    (hP : z ≠ P f) (hQ : z ≠ P h) : (∃ b, z = branch f b) ∨ (∃ b, z = branch h b) := by
  have hlt := hz.1
  rcases hin with hn | hn | ⟨hn, -⟩
  · rcases fan_port_cases z with hp | ⟨b, hb⟩
    · exact absurd (by obtain ⟨n, p⟩ := z; simp_all [P]) hP
    · exact Or.inl ⟨b, by rw [hb, hn]⟩
  · rcases fan_port_cases z with hp | ⟨b, hb⟩
    · exact absurd (by obtain ⟨n, p⟩ := z; simp_all [P]) hQ
    · exact Or.inr ⟨b, by rw [hb, hn]⟩
  · nomega

theorem R_img {z : Endpoint} (hz : g.Active z) (hin : InComm g f h z.node)
    (hP : z ≠ P f) (hQ : z ≠ P h) (a cs) :
    CommR g wlab orig dp f h c d (z, a, cs) (imgB (commBM g f h) z, a, cs) := by
  rcases C.key_cases hz hin hP hQ with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · rw [C.img_f]; exact .entF
  · rw [C.img_h]; exact .entH

theorem target_ne_P {q : Endpoint} (hq : g.Active q) (hqp : q.port ≠ .prin) :
    g.get q ≠ P f ∧ g.get q ≠ P h := by
  obtain ⟨hne, hpr, hpr'⟩ := C.pair
  constructor
  · intro he; have := congrArg g.get he; rw [C.wf.symm _ hq, hpr] at this
    rw [this] at hqp; exact hqp rfl
  · intro he; have := congrArg g.get he; rw [C.wf.symm _ hq, hpr'] at this
    rw [this] at hqp; exact hqp rfl

omit C in
theorem push_false (cs : LStks) (x : Ent) : cs.push false x = cs := rfl

theorem step (hdfC : ∀ j, dp (fC g j) = dp f) (hdhC : ∀ i, dp (hC g i) = dp h) :
    ∀ c₁ c' c₂, CommR g wlab orig dp f h c d c₁ c' → InComm g f h c₁.1.node →
    Hop g orig dp wlab c₁ c₂ →
    ∃ c₂', Hops (g.stepComm f h) (origComm g orig f h) dp (wlabComm g wlab f h) c' c₂' ∧
      (InComm g f h c₂.1.node → CommR g wlab orig dp f h c d c₂ c₂') ∧
      (¬ InComm g f h c₂.1.node → c₂' = c₂) := by
  obtain ⟨hne, hpr, hpr'⟩ := C.pair
  have hbf : ∀ b, g.Active (branch f b) := fun b =>
    ⟨by rw [branch_node]; exact C.f_lt, by cases b <;> simp [branch, A1, A2, C.hf, Kind.hasPort]⟩
  have hbh : ∀ b, g.Active (branch h b) := fun b =>
    ⟨by rw [branch_node]; exact C.h_lt, by cases b <;> simp [branch, A1, A2, C.hh, Kind.hasPort]⟩
  have hPhIn : InComm g f h (P h).node := Or.inr (Or.inl rfl)
  have hPfIn : InComm g f h (P f).node := Or.inl rfl
  have hexit : ∀ (q : Endpoint) (a : Label) (cs : LStks), g.Active q → q.port ≠ .prin →
      (InComm g f h (g.get q).node → CommR g wlab orig dp f h c d (g.get q, a, cs)
          (imgB (commBM g f h) (g.get q), a, cs)) ∧
      (¬ InComm g f h (g.get q).node →
        (imgB (commBM g f h) (g.get q), a, cs) = (g.get q, a, cs)) := by
    intro q a cs hq hqp
    obtain ⟨h1, h2⟩ := C.target_ne_P hq hqp
    refine ⟨fun hin => C.R_img (C.wf.target_active _ hq) hin h1 h2 a cs, fun hout => ?_⟩
    rw [C.img_out ⟨fun e => hout (Or.inl e), fun e => hout (Or.inr (Or.inl e))⟩]
  intro c₁ c' c₂ hr hin hh
  cases hr with
  | @entF i a cs =>
    rcases Hop.fan_inv hh (by rw [branch_node]; exact C.hf) with ⟨b', he, -, rfl⟩ | ⟨-, hp, -⟩
    · rw [branch_node] at he ⊢; rw [branch_inj he, hpr]
      exact ⟨_, .refl, fun _ => .atH, fun h => absurd hPhIn h⟩
    · exact absurd hp (branch_port_ne_prin _ _)
  | @entH j a cs =>
    rcases Hop.fan_inv hh (by rw [branch_node]; exact C.hh) with ⟨b', he, -, rfl⟩ | ⟨-, hp, -⟩
    · rw [branch_node] at he ⊢; rw [branch_inj he, hpr']
      exact ⟨_, .refl, fun _ => .atF, fun h => absurd hPfIn h⟩
    · exact absurd hp (branch_port_ne_prin _ _)
  | @atH i a cs =>
    rcases Hop.fan_inv hh C.hh with ⟨b', he, -, -⟩ | ⟨hd, -, hdh, j, cs₀, hcs, rfl⟩
    · have := congrArg Endpoint.port he; cases b' <;> simp [P, branch, A1, A2] at this
    have hc : c = false := by
      cases c
      · rfl
      · exact absurd ⟨rfl, hd⟩ C.nn
    subst hc hd
    rw [push_false] at hcs
    simp only [P] at hdh
    cases hdf : dp f
    · exfalso; rw [hdf, LStks.fz_false] at hcs
      have := congrArg LStks.s1 hcs; simp [LStks.freeze, LStks.push, LStks.note] at this
    rw [hdf, LStks.fz_true, LStks.note_or_true'] at hcs; subst hcs
    have h1 := Hop.fan_prin (g := g.stepComm f h) (orig := origComm g orig f h) (dp := dp)
      (wlab := wlabComm g wlab f h) (e := P (hC g i)) (acc := a) (cs := cs₀) (b := j)
      (C.kind_hC i) rfl (by simp only [P]; rw [hdhC]; exact hdh)
    have h2 := Hop.fan_aux (g := g.stepComm f h) (orig := origComm g orig f h) (dp := dp)
      (wlab := wlabComm g wlab f h) (e := branch (fC g j) i) (acc := a ++ wlab (P f)) (cs := cs₀)
      (lvl := false) (b := i) (by rw [branch_node]; exact C.kind_fC j) (by rw [branch_node])
      (fun h => by cases h) (fun _ hd => by rw [branch_node, hdfC, hdf] at hd; cases hd)
    simp only [P] at h1
    rw [C.orig_hC, C.get_hA, C.wlab_hA] at h1
    rw [branch_node, C.get_fP, C.wlab_fP, push_false, hdfC, hdf, LStks.fz_true,
      LStks.note_or_true'] at h2
    obtain ⟨e1, e2⟩ := hexit (branch h j) (a ++ wlab (P f) ++ wlab (branch h j)) cs₀ (hbh j)
      (branch_port_ne_prin _ _)
    exact ⟨_, .head h1 (.single h2), e1, fun h => e2 h⟩
  | @atF j a cs =>
    rcases Hop.fan_inv hh C.hf with ⟨b', he, -, -⟩ | ⟨hc, -, hdf, i, cs₀, hcs, rfl⟩
    · have := congrArg Endpoint.port he; cases b' <;> simp [P, branch, A1, A2] at this
    have hd : d = false := by
      cases d
      · rfl
      · exact absurd ⟨hc, rfl⟩ C.nn
    subst hc hd
    rw [push_false] at hcs
    simp only [P] at hdf
    cases hdh : dp h
    · exfalso; rw [hdh, LStks.fz_false] at hcs
      have := congrArg LStks.s1 hcs; simp [LStks.freeze, LStks.push, LStks.note] at this
    rw [hdh, LStks.fz_true, LStks.note_or_true'] at hcs; subst hcs
    have h1 := Hop.fan_prin (g := g.stepComm f h) (orig := origComm g orig f h) (dp := dp)
      (wlab := wlabComm g wlab f h) (e := P (fC g j)) (acc := a) (cs := cs₀) (b := i)
      (C.kind_fC j) rfl (by simp only [P]; rw [hdfC]; exact hdf)
    have h2 := Hop.fan_aux (g := g.stepComm f h) (orig := origComm g orig f h) (dp := dp)
      (wlab := wlabComm g wlab f h) (e := branch (hC g i) j) (acc := a ++ wlab (P h)) (cs := cs₀)
      (lvl := false) (b := j) (by rw [branch_node]; exact C.kind_hC i) (by rw [branch_node])
      (fun h => by cases h) (fun _ hd => by rw [branch_node, hdhC, hdh] at hd; cases hd)
    simp only [P] at h1
    rw [C.orig_fC, C.get_fA, C.wlab_fA] at h1
    rw [branch_node, C.get_hP, C.wlab_hP, push_false, hdhC, hdh, LStks.fz_true,
      LStks.note_or_true'] at h2
    obtain ⟨e1, e2⟩ := hexit (branch f i) (a ++ wlab (P h) ++ wlab (branch f i)) cs₀ (hbf i)
      (branch_port_ne_prin _ _)
    exact ⟨_, .head h1 (.single h2), e1, fun h => e2 h⟩

theorem gadget (hdfC : ∀ j, dp (fC g j) = dp f) (hdhC : ∀ i, dp (hC g i) = dp h) :
    GadgetOK g (g.stepComm f h) orig (origComm g orig f h) dp wlab
    (wlabComm g wlab f h) (InComm g f h) := by
  obtain ⟨hne, hpr, hpr'⟩ := C.pair
  have hwl : ∀ x : Endpoint, x.node < g.size → wlabComm g wlab f h x = wlab x := by
    intro x hx
    unfold wlabComm
    rw [if_neg (by nomega), if_neg (by nomega)]
  refine ⟨fun i hi => lt_size_of_kind' C.wf hi, fun i hi => ?_, fun i hi => ?_, ?_, ?_⟩
  · simp only [InComm, not_or, not_and, not_lt] at hi
    rw [C.eq, replace_kind, if_neg (by simp [hi.1, hi.2.1])]
    split
    · rename_i hle
      rw [C.wf.dead_above i hle, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by
        simp only [List.length_cons, List.length_nil]; have := hi.2.2 hle; nomega)]; rfl
    · rfl
  · simp only [InComm, not_or, not_and, not_lt] at hi
    unfold origComm
    by_cases hle : g.size ≤ i
    · have := hi.2.2 hle; rw [if_neg (by nomega), if_neg (by nomega)]
    · rw [if_neg (by nomega), if_neg (by nomega)]
  · intro x hxa hx hy
    simp only [InComm, not_or] at hx hy
    refine ⟨?_, hwl x hxa.1⟩
    rw [C.eq, replace_get_old hxa.1]; exact C.img_out ⟨hy.1, hy.2.1⟩
  · intro x acc cs y hxa hx hin hy hyo
    have hx' := hx
    simp only [InComm, not_or] at hx'
    have hga := C.wf.target_active _ hxa
    have hP1 : g.get x ≠ P f := fun e => by
      have := congrArg g.get e; rw [C.wf.symm _ hxa, hpr] at this; rw [this] at hx'; exact hx'.2.1 rfl
    have hP2 : g.get x ≠ P h := fun e => by
      have := congrArg g.get e; rw [C.wf.symm _ hxa, hpr'] at this; rw [this] at hx'; exact hx'.1 rfl
    have hgx : (g.stepComm f h).get x = imgB (commBM g f h) (g.get x) := by
      rw [C.eq]; exact replace_get_old hxa.1
    rw [hgx, hwl x hxa.1]
    exact InHops.sim _ (C.step hdfC hdhC) hy hyo (C.R_img hga hin hP1 hP2 _ _)

theorem wf' : (g.stepComm f h).WellFormed := by rw [C.eq]; exact replace_wf C.wf C.ok

end CommCtx

/-- **Commutation preserves the readback** (with copied origins and labels). -/
theorem stepComm_RB (C : CommCtx g orig f h c d) (hdfC : ∀ j, dp (fC g j) = dp f)
    (hdhC : ∀ i, dp (hC g i) = dp h) {u : LTerm}
    (hrb : RB g orig dp wlab (g.get (P 0)) (wlab (P 0)) {} [] u) :
    RB (g.stepComm f h) (origComm g orig f h) dp (wlabComm g wlab f h)
      ((g.stepComm f h).get (P 0)) (wlabComm g wlab f h (P 0)) {} [] u := by
  have hf0 := (nd_of_kind C.wf C.hf (by simp)).2
  have hh0 := (nd_of_kind C.wf C.hh (by simp)).2
  refine RB.transfer_root (C.gadget hdfC hdhC) (noterm_of_kind (fun i hi => ?_)) C.wf ?_ hrb
  · rcases hi with rfl | rfl | ⟨hle, -⟩
    · simp [C.hf]
    · simp [C.hh]
    · simp [C.wf.dead_above _ hle]
  · simp only [InComm, not_or, not_and, not_lt]
    exact ⟨Ne.symm hf0, Ne.symm hh0, fun hle => by have := C.wf.root_pos; nomega⟩

end Comm

end Net
end SL2
end LambdaEval
