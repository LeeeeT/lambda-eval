import LambdaEval.Proofs.SL2.SimComm

/-!
# Readback Through the Remaining Non-Term Rules

`replace_gadget` packages the generic part of a gadget built by one `replace`: outside nodes,
outside links and the composition with `InHops.sim`. A rule then supplies only a simulation
relation `R`, its one-hop step and the entry condition. Applied to `S_b ⋈ Δ⁰` and `S_b ⋈ S_c`.
-/

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace LambdaEval
namespace SL2
namespace Net

open EAL1 (Label LTerm)

local macro "nomega" : tactic => `(tactic| ((try simp only [LambdaEval.SL2.NodeId] at *); omega))

variable {g : Net} {orig : NodeId → Nat} {dp : NodeId → Bool} {wlab : Endpoint → Label}

/-- The nodes touched by a `replace`: the killed ones and the new ones. -/
def InRep (g : Net) (D : List NodeId) (k : Nat) (i : NodeId) : Prop :=
  i ∈ D ∨ (g.size ≤ i ∧ i < g.size + k)

instance (g : Net) (D : List NodeId) (k : Nat) : DecidablePred (InRep g D k) := fun _ => by
  unfold InRep; infer_instance

section Gen

variable {D : List NodeId} {K : List Kind} {I bm : List (Endpoint × Endpoint)}

/-- An outside endpoint is its own image. -/
theorem imgB_out (ok : ReplaceOK g D K I bm) {y : Endpoint} (hy : y.node ∉ D) : imgB bm y = y :=
  imgB_of_not_key (fun h => hy (key_node_mem ok h))

theorem replace_gadget {orig' : NodeId → Nat} {wlab' : Endpoint → Label}
    (hg : g.WellFormed) (ok : ReplaceOK g D K I bm)
    (horig : ∀ i, ¬ InRep g D K.length i → orig' i = orig i)
    (hwl : ∀ x : Endpoint, x.node < g.size → wlab' x = wlab x)
    (R : Cfg → Cfg → Prop)
    (step : ∀ c c' c₂, R c c' → InRep g D K.length c.1.node → Hop g orig dp wlab c c₂ →
      ∃ c₂', Hops (g.replace D K I bm) orig' dp wlab' c' c₂' ∧
        (InRep g D K.length c₂.1.node → R c₂ c₂') ∧ (¬ InRep g D K.length c₂.1.node → c₂' = c₂))
    (hent : ∀ x : Endpoint, g.Active x → ¬ InRep g D K.length x.node →
      InRep g D K.length (g.get x).node → ∀ a cs, R (g.get x, a, cs) (imgB bm (g.get x), a, cs)) :
    GadgetOK g (g.replace D K I bm) orig orig' dp wlab wlab' (InRep g D K.length) := by
  refine ⟨fun i hi => lt_size_of_kind' hg hi, fun i hi => ?_, horig, ?_, ?_⟩
  · simp only [InRep, not_or, not_and, not_lt] at hi
    rw [replace_kind, if_neg hi.1]
    split
    · rename_i hle
      rw [hg.dead_above i hle, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by
        have := hi.2 hle; nomega)]; rfl
    · rfl
  · intro x hxa hx hy
    simp only [InRep, not_or] at hy
    exact ⟨by rw [replace_get_old hxa.1]; exact imgB_out ok hy.1, hwl x hxa.1⟩
  · intro x acc cs y hxa hx hin hy hyo
    rw [replace_get_old hxa.1, hwl x hxa.1]
    exact InHops.sim R step hy hyo (hent x hxa hx hin _ _)

/-- Exit through an auxiliary port `q`: the target is related to its image, or it is outside and
is its own image. -/
theorem exit_of_img (ok : ReplaceOK g D K I bm) (R : Cfg → Cfg → Prop) {z : Endpoint} (a : Label)
    (cs : LStks) (himg : InRep g D K.length z.node → R (z, a, cs) (imgB bm z, a, cs)) :
    (InRep g D K.length z.node → R (z, a, cs) (imgB bm z, a, cs)) ∧
    (¬ InRep g D K.length z.node → (imgB bm z, a, cs) = (z, a, cs)) :=
  ⟨himg, fun h => by rw [imgB_out ok (fun hm => h (Or.inl hm))]⟩

/-- Readback transfer from the root through one `replace` gadget. -/
theorem replace_RB {orig' : NodeId → Nat} {wlab' : Endpoint → Label}
    (hg : g.WellFormed) (ok : ReplaceOK g D K I bm)
    (G : GadgetOK g (g.replace D K I bm) orig orig' dp wlab wlab' (InRep g D K.length))
    (hD : ∀ i ∈ D, g.kind i ≠ .lam ∧ g.kind i ≠ .app) (h0 : 0 ∉ D) {u : LTerm}
    (hrb : RB g orig dp wlab (g.get (P 0)) (wlab (P 0)) {} [] u) :
    RB (g.replace D K I bm) orig' dp wlab' ((g.replace D K I bm).get (P 0)) (wlab' (P 0)) {} [] u :=
  RB.transfer_root G (noterm_of_kind (fun i hi => by
      rcases hi with hi | ⟨hle, -⟩
      · exact hD i hi
      · simp [hg.dead_above _ hle])) hg
    (by simp only [InRep, not_or, not_and, not_lt]; exact ⟨h0, fun h => by
      have := hg.root_pos; nomega⟩) hrb

end Gen

/-- The target of an auxiliary port is not the principal port of a principal pair. -/
theorem target_ne_pair (hg : g.WellFormed) {u v : NodeId} (hpr' : g.get (P v) = P u)
    {q : Endpoint} (hq : g.Active q) (hqp : q.port ≠ .prin) : g.get q ≠ P v := by
  intro he; have := congrArg g.get he; rw [hg.symm _ hq, hpr'] at this
  rw [this] at hqp; exact hqp rfl

/-! ## `S_b ⋈ Δ⁰`

An old crossing from `f.aux_i` (`Δ⁰`, no push) through `s` (pop `(orig s, b)`) becomes
`sᵢ.prin → sᵢ.aux → n.aux_i → n.prin`. From `s.aux` the path dies at `f.prin`. -/

def sC (g : Net) (i : Bool) : NodeId := g.size + 1 + bi i

def scBM (g : Net) (s f : NodeId) : List (Endpoint × Endpoint) :=
  [(A1 s, P g.size), (A1 f, P (g.size+1)), (A2 f, P (g.size+2))]

def scI (g : Net) : List (Endpoint × Endpoint) :=
  [(A1 g.size, A1 (g.size+1)), (A2 g.size, A1 (g.size+2))]

theorem stepSelComm_eq (s f : NodeId) (b : Bool) :
    g.stepSelComm s f b = g.replace [s, f] [.fan false, .sel b, .sel b] (scI g) (scBM g s f) := rfl

def origSC (g : Net) (orig : NodeId → Nat) (s f : NodeId) (i : NodeId) : Nat :=
  if i = g.size then orig f else if i = g.size + 1 ∨ i = g.size + 2 then orig s else orig i

def wlabSC (g : Net) (wlab : Endpoint → Label) (s f : NodeId) (x : Endpoint) : Label :=
  if x = P g.size then wlab (A1 s)
  else if x = A1 (g.size+1) ∨ x = A1 (g.size+2) then wlab (P f) else wlab x

structure SCCtx (g : Net) (s f : NodeId) (b : Bool) : Prop where
  wf : g.WellFormed
  hs : g.kind s = .sel b
  hf : g.kind f = .fan false
  pair : g.PairHyp s f

inductive SCR (g : Net) (wlab : Endpoint → Label) (dp : NodeId → Bool) (s f : NodeId) :
    Cfg → Cfg → Prop
  | entS {a cs c'} : SCR g wlab dp s f (A1 s, a, cs) c'
  | stuckF {a cs c'} : SCR g wlab dp s f (P f, a, cs) c'
  | entF {i a cs} : SCR g wlab dp s f (branch f i, a, cs) (P (sC g i), a, cs)
  | atS {i a cs o} : SCR g wlab dp s f (P s, a ++ wlab (P f), (cs.fz (dp f)).note (false || dp f) o)
      (P (sC g i), a, cs)

namespace SCCtx

variable {s f : NodeId} {b : Bool} (C : SCCtx g s f b)
include C

theorem s_lt : s < g.size := (nd_of_kind C.wf C.hs (by simp)).1
theorem f_lt : f < g.size := (nd_of_kind C.wf C.hf (by simp)).1

theorem ok : ReplaceOK g [s, f] [.fan false, .sel b, .sel b] (scI g) (scBM g s f) := by
  obtain ⟨hne, hpr, hpr'⟩ := C.pair
  have hne' := Ne.symm hne
  obtain ⟨hsl, hs0⟩ := nd_of_kind C.wf C.hs (by simp)
  obtain ⟨hfl, hf0⟩ := nd_of_kind C.wf C.hf (by simp)
  have hs := C.hs; have hf := C.hf
  unfold scBM scI
  replace_ok

theorem keys_nd : ((scBM g s f).map Prod.fst).Nodup := C.ok.keys_nodup
theorem vals_nd : ((scBM g s f).map Prod.snd).Nodup := (List.nodup_append.mp C.ok.new_nodup).2.1
theorem ends_nd : (iEnds (scI g)).Nodup := (List.nodup_append.mp C.ok.new_nodup).1

theorem img_f (i : Bool) : imgB (scBM g s f) (branch f i) = P (sC g i) := by
  cases i <;> exact imgB_of_mem C.keys_nd (by simp [scBM, branch, A1, A2, sC, bi])

theorem get_sP (i : Bool) :
    (g.stepSelComm s f b).get (P (sC g i)) = imgB (scBM g s f) (g.get (branch f i)) := by
  rw [stepSelComm_eq]
  cases i
  all_goals
    refine replace_get_bm (by simp [P, sC, bi]; try omega) (lookupI_eq_none (by
      simp [iEnds, scI, P, A1, A2, sC, bi]))
      (revB_eq_of_mem C.vals_nd (by simp [scBM, branch, A1, A2, P, sC, bi]))

theorem get_nP : (g.stepSelComm s f b).get (P g.size) = imgB (scBM g s f) (g.get (A1 s)) := by
  rw [stepSelComm_eq]
  exact replace_get_bm (by simp [P]) (lookupI_eq_none (by simp [iEnds, scI, P, A1, A2]))
    (revB_eq_of_mem C.vals_nd (by simp [scBM]))

theorem get_sA (i : Bool) : (g.stepSelComm s f b).get (A1 (sC g i)) = branch g.size i := by
  rw [stepSelComm_eq]
  refine replace_get_internal (by simp [A1, sC]; omega) ?_
  cases i
  · exact lookupI_snd C.ends_nd (by simp [scI, branch, A1, sC, bi])
  · exact lookupI_snd C.ends_nd (by simp [scI, branch, A1, A2, sC, bi])

theorem kind_n : (g.stepSelComm s f b).kind g.size = .fan false := by
  have hD : ∀ x ∈ [s, f], x < g.size := by simp [C.s_lt, C.f_lt]
  rw [stepSelComm_eq, ← Nat.add_zero g.size, replace_kind_new hD]; rfl

theorem kind_sC (i : Bool) : (g.stepSelComm s f b).kind (sC g i) = .sel b := by
  have hD : ∀ x ∈ [s, f], x < g.size := by simp [C.s_lt, C.f_lt]
  rw [stepSelComm_eq]; unfold sC
  cases i
  · rw [show g.size + 1 + bi false = g.size + 1 from rfl, replace_kind_new hD]; rfl
  · rw [show g.size + 1 + bi true = g.size + 2 from rfl, replace_kind_new hD]; rfl

omit C in
theorem orig_sC (i : Bool) : origSC g orig s f (sC g i) = orig s := by
  unfold origSC sC bi
  cases i
  · rw [if_neg (by nomega)]; simp
  · rw [if_neg (by nomega)]; simp

omit C in
theorem wlab_sA (i : Bool) : wlabSC g wlab s f (A1 (sC g i)) = wlab (P f) := by
  unfold wlabSC sC bi; cases i <;> simp [P, A1]

omit C in
theorem wlab_nP : wlabSC g wlab s f (P g.size) = wlab (A1 s) := by
  unfold wlabSC; simp

theorem R_img {z : Endpoint} (hz : g.Active z) (hin : InRep g [s, f] 3 z.node)
    (hP : z ≠ P s) (hQ : z ≠ P f) (a cs) :
    SCR g wlab dp s f (z, a, cs) (imgB (scBM g s f) z, a, cs) := by
  rcases hin with hm | ⟨hle, -⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hn | hn
    · rcases sel_port_cases (by rw [hn]; exact C.hs) hz with h1 | h1
      · exact absurd (by rw [h1, hn]) hP
      · rw [h1, hn]; exact .entS
    · rcases fan_port_cases z with hp | ⟨i, hb⟩
      · exact absurd (by obtain ⟨n, p⟩ := z; simp_all [P]) hQ
      · rw [hb, hn, C.img_f]; exact .entF
  · have := hz.1; nomega

theorem step (hdC : ∀ i, dp (sC g i) = true) (hdn : dp g.size = dp f) :
    ∀ c₁ c' c₂, SCR g wlab dp s f c₁ c' → InRep g [s, f] 3 c₁.1.node →
    Hop g orig dp wlab c₁ c₂ →
    ∃ c₂', Hops (g.stepSelComm s f b) (origSC g orig s f) dp (wlabSC g wlab s f) c' c₂' ∧
      (InRep g [s, f] 3 c₂.1.node → SCR g wlab dp s f c₂ c₂') ∧
      (¬ InRep g [s, f] 3 c₂.1.node → c₂' = c₂) := by
  obtain ⟨hne, hpr, hpr'⟩ := C.pair
  have hsA : g.Active (A1 s) := ⟨C.s_lt, by simp [A1, C.hs, Kind.hasPort]⟩
  have hPsIn : InRep g [s, f] 3 (P s).node := Or.inl (by simp [P])
  have hPfIn : InRep g [s, f] 3 (P f).node := Or.inl (by simp [P])
  intro c₁ c' c₂ hr hin hh
  cases hr with
  | @entS a cs c'' =>
    rcases Hop.sel_inv hh C.hs with ⟨-, -, h⟩ | ⟨hp, -⟩
    · subst h; dsimp only [A1]; rw [hpr]
      exact ⟨_, .refl, fun _ => .stuckF, fun h => absurd hPfIn h⟩
    · cases hp
  | @stuckF a cs c'' =>
    rcases Hop.fan_inv hh C.hf with ⟨b', he, -, -⟩ | ⟨hd, -⟩
    · have := congrArg Endpoint.port he; cases b' <;> simp [P, branch, A1, A2] at this
    · cases hd
  | @entF i a cs =>
    rcases Hop.fan_inv hh (by rw [branch_node]; exact C.hf) with ⟨b', he, -, rfl⟩ | ⟨-, hp, -⟩
    · rw [branch_node] at he ⊢; rw [branch_inj he, hpr', CommCtx.push_false]
      exact ⟨_, .refl, fun _ => .atS, fun h => absurd hPsIn h⟩
    · exact absurd hp (branch_port_ne_prin _ _)
  | @atS i a cs o =>
    rcases Hop.sel_inv hh C.hs with ⟨hp, -⟩ | ⟨-, -, cs₀, hcs, rfl⟩
    · cases hp
    cases hdf : dp f
    · exfalso; rw [hdf, LStks.fz_false] at hcs
      have := congrArg LStks.s1 hcs; simp [LStks.freeze, LStks.push, LStks.note] at this
    rw [hdf, LStks.fz_true, LStks.note_or_true'] at hcs
    subst hcs
    have h1 := Hop.sel_prin (g := g.stepSelComm s f b) (orig := origSC g orig s f) (dp := dp)
      (wlab := wlabSC g wlab s f) (e := P (sC g i)) (acc := a) (cs := cs₀) (b := b)
      (C.kind_sC i) rfl (hdC i)
    have e1 : (P (sC g i)).node = sC g i := rfl
    rw [e1, orig_sC, C.get_sA, wlab_sA] at h1
    have h2 := Hop.fan_aux (g := g.stepSelComm s f b) (orig := origSC g orig s f) (dp := dp)
      (wlab := wlabSC g wlab s f) (e := branch g.size i) (acc := a ++ wlab (P f)) (cs := cs₀)
      (lvl := false) (b := i) (by rw [branch_node]; exact C.kind_n) (by rw [branch_node])
      (fun h => by cases h) (fun _ hd => by rw [branch_node, hdn, hdf] at hd; cases hd)
    rw [branch_node, C.get_nP, wlab_nP, CommCtx.push_false, hdn, hdf, LStks.fz_true,
      LStks.note_or_true'] at h2
    have e2 : (P s).node = s := rfl
    simp only [e2]
    have hz := C.wf.target_active _ hsA
    obtain ⟨x1, x2⟩ := exit_of_img C.ok (SCR g wlab dp s f) (z := g.get (A1 s))
      (a ++ wlab (P f) ++ wlab (A1 s)) cs₀ (fun hin => C.R_img hz hin
        (target_ne_pair C.wf hpr hsA (by simp [A1]))
        (by
          intro he; have := congrArg g.get he; rw [C.wf.symm _ hsA, hpr'] at this
          exact absurd (congrArg Endpoint.port this) (by simp [A1, P])) _ _)
    exact ⟨_, .head h1 (.single h2), x1, fun h => x2 h⟩

theorem gadget (hdC : ∀ i, dp (sC g i) = true) (hdn : dp g.size = dp f) :
    GadgetOK g (g.stepSelComm s f b) orig (origSC g orig s f) dp wlab
    (wlabSC g wlab s f) (InRep g [s, f] 3) := by
  obtain ⟨hne, hpr, hpr'⟩ := C.pair
  refine replace_gadget (K := [.fan false, .sel b, .sel b]) C.wf C.ok ?_ ?_ (SCR g wlab dp s f)
    (C.step hdC hdn) ?_
  · intro i hi
    simp only [InRep, not_or, not_and, not_lt, List.length_cons, List.length_nil] at hi
    unfold origSC
    by_cases hle : g.size ≤ i
    · have := hi.2 hle; rw [if_neg (by nomega), if_neg (by nomega)]
    · rw [if_neg (by nomega), if_neg (by nomega)]
  · intro x hx
    unfold wlabSC
    rw [if_neg (fun e => by rw [e] at hx; exact Nat.lt_irrefl _ hx), if_neg (by
      rintro (e | e) <;> rw [e] at hx <;> simp [A1] at hx)]
  · intro x hxa hx hin a cs
    have hx' : x.node ≠ s ∧ x.node ≠ f := by
      simp only [InRep, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      exact ⟨hx.1.1, hx.1.2⟩
    refine C.R_img (C.wf.target_active _ hxa) hin ?_ ?_ a cs
    · intro e; have := congrArg g.get e; rw [C.wf.symm _ hxa, hpr] at this
      rw [this] at hx'; exact hx'.2 rfl
    · intro e; have := congrArg g.get e; rw [C.wf.symm _ hxa, hpr'] at this
      rw [this] at hx'; exact hx'.1 rfl

end SCCtx

/-- **`S_b ⋈ Δ⁰` preserves the readback.** -/
theorem stepSelComm_RB {s f : NodeId} {b : Bool} (C : SCCtx g s f b) (hdC : ∀ i, dp (sC g i) = true)
    (hdn : dp g.size = dp f) {u : LTerm}
    (hrb : RB g orig dp wlab (g.get (P 0)) (wlab (P 0)) {} [] u) :
    RB (g.stepSelComm s f b) (origSC g orig s f) dp (wlabSC g wlab s f)
      ((g.stepSelComm s f b).get (P 0)) (wlabSC g wlab s f (P 0)) {} [] u := by
  have hs0 := (nd_of_kind C.wf C.hs (by simp)).2
  have hf0 := (nd_of_kind C.wf C.hf (by simp)).2
  exact replace_RB (K := [.fan false, .sel b, .sel b]) C.wf C.ok (C.gadget hdC hdn)
    (fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · simp [C.hs]
      · simp [C.hf])
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨Ne.symm hs0, Ne.symm hf0⟩) hrb

/-! ## `S_b ⋈ S_c` -/

structure SSCtx (g : Net) (s t : NodeId) (b c : Bool) : Prop where
  wf : g.WellFormed
  hs : g.kind s = .sel b
  ht : g.kind t = .sel c
  pair : g.PairHyp s t

def ssBM (g : Net) (s t : NodeId) : List (Endpoint × Endpoint) := [(A1 s, P g.size), (A1 t, A1 g.size)]
def ssBM' (g : Net) (s t : NodeId) : List (Endpoint × Endpoint) :=
  [(A1 s, P g.size), (A1 t, P (g.size+1))]

def ssW (g : Net) (s t : NodeId) : Net := g.replace [s, t] [.wire] [] (ssBM g s t)

theorem stepSelSel_same {s t : NodeId} {b c : Bool} (h : b = c) :
    g.stepSelSel s t b c = (ssW g s t).elimWire g.size := by
  unfold stepSelSel; rw [if_pos h]; rfl

theorem stepSelSel_diff {s t : NodeId} {b c : Bool} (h : b ≠ c) :
    g.stepSelSel s t b c = g.replace [s, t] [.era, .era] [] (ssBM' g s t) := by
  unfold stepSelSel; rw [if_neg h]; rfl

def wlabSS (g : Net) (wlab : Endpoint → Label) (s t : NodeId) (x : Endpoint) : Label :=
  if x = P g.size then wlab (P t) ++ wlab (A1 s)
  else if x = A1 g.size then wlab (P s) ++ wlab (A1 t) else wlab x

inductive SSR (g : Net) (wlab : Endpoint → Label) (s t : NodeId) (b c : Bool) : Cfg → Cfg → Prop
  | entS {a cs} : SSR g wlab s t b c (A1 s, a, cs) (P g.size, a, cs)
  | entT {a cs} : SSR g wlab s t b c (A1 t, a, cs) (A1 g.size, a, cs)
  | atT {a o} {cs : LStks} :
      SSR g wlab s t b c (P t, a ++ wlab (P s), cs.push true (o, b)) (P g.size, a, cs)
  | atS {a o} {cs : LStks} :
      SSR g wlab s t b c (P s, a ++ wlab (P t), cs.push true (o, c)) (A1 g.size, a, cs)

inductive SSR' (s t : NodeId) (b c : Bool) : Cfg → Cfg → Prop
  | entS {a cs c'} : SSR' s t b c (A1 s, a, cs) c'
  | entT {a cs c'} : SSR' s t b c (A1 t, a, cs) c'
  | atT {a o c'} {cs : LStks} : SSR' s t b c (P t, a, cs.push true (o, b)) c'
  | atS {a o c'} {cs : LStks} : SSR' s t b c (P s, a, cs.push true (o, c)) c'

namespace SSCtx

variable {s t : NodeId} {b c : Bool} (C : SSCtx g s t b c)
include C

theorem s_lt : s < g.size := (nd_of_kind C.wf C.hs (by simp)).1
theorem t_lt : t < g.size := (nd_of_kind C.wf C.ht (by simp)).1

theorem ok : ReplaceOK g [s, t] [.wire] [] (ssBM g s t) := by
  obtain ⟨hne, hpr, hpr'⟩ := C.pair
  have hne' := Ne.symm hne
  obtain ⟨hsl, hs0⟩ := nd_of_kind C.wf C.hs (by simp)
  obtain ⟨htl, ht0⟩ := nd_of_kind C.wf C.ht (by simp)
  have hs := C.hs; have ht := C.ht
  unfold ssBM
  replace_ok

theorem ok' : ReplaceOK g [s, t] [.era, .era] [] (ssBM' g s t) := by
  obtain ⟨hne, hpr, hpr'⟩ := C.pair
  have hne' := Ne.symm hne
  obtain ⟨hsl, hs0⟩ := nd_of_kind C.wf C.hs (by simp)
  obtain ⟨htl, ht0⟩ := nd_of_kind C.wf C.ht (by simp)
  have hs := C.hs; have ht := C.ht
  unfold ssBM'
  replace_ok

theorem kind_w : (ssW g s t).kind g.size = .wire := by
  have hD : ∀ d ∈ [s, t], d < g.size := by simp [C.s_lt, C.t_lt]
  rw [ssW, ← Nat.add_zero g.size]; exact replace_kind_new hD 0

theorem get_wA : (ssW g s t).get (A1 g.size) = imgB (ssBM g s t) (g.get (A1 t)) :=
  replace_get_bm (by simp [A1]) (lookupI_eq_none (by simp [iEnds]))
    (revB_eq_of_mem (List.nodup_append.mp C.ok.new_nodup).2.1 (by simp [ssBM]))

theorem get_wP : (ssW g s t).get (P g.size) = imgB (ssBM g s t) (g.get (A1 s)) :=
  replace_get_bm (by simp [P]) (lookupI_eq_none (by simp [iEnds]))
    (revB_eq_of_mem (List.nodup_append.mp C.ok.new_nodup).2.1 (by simp [ssBM]))

/-- Ports of the pair other than the principal ones are the kept ports. -/
theorem port_cases {z : Endpoint} (hz : g.Active z) (hin : InRep g [s, t] k z.node)
    (hP : z ≠ P s) (hQ : z ≠ P t) : z = A1 s ∨ z = A1 t := by
  rcases hin with hm | ⟨hle, -⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hn | hn
    · rcases sel_port_cases (by rw [hn]; exact C.hs) hz with h1 | h1
      · exact absurd (by rw [h1, hn]) hP
      · exact Or.inl (by rw [h1, hn])
    · rcases sel_port_cases (by rw [hn]; exact C.ht) hz with h1 | h1
      · exact absurd (by rw [h1, hn]) hQ
      · exact Or.inr (by rw [h1, hn])
  · have := hz.1; nomega

theorem R_img {z : Endpoint} (hz : g.Active z) (hin : InRep g [s, t] 1 z.node)
    (hP : z ≠ P s) (hQ : z ≠ P t) (a cs) :
    SSR g wlab s t b c (z, a, cs) (imgB (ssBM g s t) z, a, cs) := by
  have hk := C.ok.keys_nodup
  rcases C.port_cases hz hin hP hQ with rfl | rfl
  · rw [imgB_of_mem (m := P g.size) hk (by simp [ssBM])]; exact .entS
  · rw [imgB_of_mem (m := A1 g.size) hk (by simp [ssBM])]; exact .entT

theorem ne_pair {q : Endpoint} (hq : g.Active q) (hqp : q.port ≠ .prin) :
    g.get q ≠ P s ∧ g.get q ≠ P t := by
  obtain ⟨hne, hpr, hpr'⟩ := C.pair
  exact ⟨target_ne_pair C.wf hpr hq hqp, target_ne_pair C.wf hpr' hq hqp⟩

theorem step (hds : dp s = true) (hdt : dp t = true) (hdn : dp g.size = true) :
    ∀ c₁ c' c₂, SSR g wlab s t b c c₁ c' → InRep g [s, t] 1 c₁.1.node →
    Hop g orig dp wlab c₁ c₂ →
    ∃ c₂', Hops (ssW g s t) orig dp (wlabSS g wlab s t) c' c₂' ∧
      (InRep g [s, t] 1 c₂.1.node → SSR g wlab s t b c c₂ c₂') ∧
      (¬ InRep g [s, t] 1 c₂.1.node → c₂' = c₂) := by
  obtain ⟨hne, hpr, hpr'⟩ := C.pair
  have hsA : g.Active (A1 s) := ⟨C.s_lt, by simp [A1, C.hs, Kind.hasPort]⟩
  have htA : g.Active (A1 t) := ⟨C.t_lt, by simp [A1, C.ht, Kind.hasPort]⟩
  have hPsIn : InRep g [s, t] 1 (P s).node := Or.inl (by simp [P])
  have hPtIn : InRep g [s, t] 1 (P t).node := Or.inl (by simp [P])
  have hA1 : (A1 s).port ≠ .prin := by simp [A1]
  have hA2 : (A1 t).port ≠ .prin := by simp [A1]
  intro c₁ c' c₂ hr hin hh
  cases hr with
  | @entS a cs =>
    rcases Hop.sel_inv hh C.hs with ⟨-, -, h⟩ | ⟨hp, -⟩
    · subst h; dsimp only [A1]; rw [hpr, hds, LStks.fz_true]
      exact ⟨_, .refl, fun _ => .atT, fun h => absurd hPtIn h⟩
    · cases hp
  | @entT a cs =>
    rcases Hop.sel_inv hh C.ht with ⟨-, -, h⟩ | ⟨hp, -⟩
    · subst h; dsimp only [A1]; rw [hpr', hdt, LStks.fz_true]
      exact ⟨_, .refl, fun _ => .atS, fun h => absurd hPsIn h⟩
    · cases hp
  | @atT a o cs =>
    rcases Hop.sel_inv hh C.ht with ⟨hp, -⟩ | ⟨-, -, cs₀, hcs, rfl⟩
    · cases hp
    obtain ⟨rfl, -⟩ := LStks.push_inj hcs
    have hw := hops_wire_prin (orig := orig) (wlab := wlabSS g wlab s t) C.kind_w hdn a cs
    rw [C.get_wA] at hw
    have hl : wlabSS g wlab s t (A1 g.size) = wlab (P s) ++ wlab (A1 t) := by
      unfold wlabSS; rw [if_neg (by simp [P, A1]), if_pos rfl]
    rw [hl, ← List.append_assoc] at hw
    have e2 : (P t).node = t := rfl
    simp only [e2]
    obtain ⟨n1, n2⟩ := C.ne_pair htA hA2
    obtain ⟨x1, x2⟩ := exit_of_img C.ok (SSR g wlab s t b c) (z := g.get (A1 t))
      (a ++ wlab (P s) ++ wlab (A1 t)) cs
      (fun hin => C.R_img (C.wf.target_active _ htA) hin n1 n2 _ _)
    exact ⟨_, hw, x1, fun h => x2 h⟩
  | @atS a o cs =>
    rcases Hop.sel_inv hh C.hs with ⟨hp, -⟩ | ⟨-, -, cs₀, hcs, rfl⟩
    · cases hp
    obtain ⟨rfl, -⟩ := LStks.push_inj hcs
    have hw := hops_wire_aux (orig := orig) (wlab := wlabSS g wlab s t) C.kind_w hdn a cs
    rw [C.get_wP] at hw
    have hl : wlabSS g wlab s t (P g.size) = wlab (P t) ++ wlab (A1 s) := by
      unfold wlabSS; rw [if_pos rfl]
    rw [hl, ← List.append_assoc] at hw
    have e2 : (P s).node = s := rfl
    simp only [e2]
    obtain ⟨n1, n2⟩ := C.ne_pair hsA hA1
    obtain ⟨x1, x2⟩ := exit_of_img C.ok (SSR g wlab s t b c) (z := g.get (A1 s))
      (a ++ wlab (P t) ++ wlab (A1 s)) cs
      (fun hin => C.R_img (C.wf.target_active _ hsA) hin n1 n2 _ _)
    exact ⟨_, hw, x1, fun h => x2 h⟩

theorem step' (hds : dp s = true) (hdt : dp t = true) (hbc : b ≠ c) : ∀ c₁ c' c₂, SSR' s t b c c₁ c' → InRep g [s, t] 2 c₁.1.node →
    Hop g orig dp wlab c₁ c₂ →
    ∃ c₂', Hops (g.replace [s, t] [.era, .era] [] (ssBM' g s t)) orig dp wlab c' c₂' ∧
      (InRep g [s, t] 2 c₂.1.node → SSR' s t b c c₂ c₂') ∧
      (¬ InRep g [s, t] 2 c₂.1.node → c₂' = c₂) := by
  obtain ⟨hne, hpr, hpr'⟩ := C.pair
  have hPsIn : InRep g [s, t] 2 (P s).node := Or.inl (by simp [P])
  have hPtIn : InRep g [s, t] 2 (P t).node := Or.inl (by simp [P])
  intro c₁ c' c₂ hr hin hh
  cases hr with
  | entS =>
    rcases Hop.sel_inv hh C.hs with ⟨-, -, h⟩ | ⟨hp, -⟩
    · subst h; dsimp only [A1]; rw [hpr, hds, LStks.fz_true]
      exact ⟨_, .refl, fun _ => .atT, fun h => absurd hPtIn h⟩
    · cases hp
  | entT =>
    rcases Hop.sel_inv hh C.ht with ⟨-, -, h⟩ | ⟨hp, -⟩
    · subst h; dsimp only [A1]; rw [hpr', hdt, LStks.fz_true]
      exact ⟨_, .refl, fun _ => .atS, fun h => absurd hPsIn h⟩
    · cases hp
  | atT =>
    rcases Hop.sel_inv hh C.ht with ⟨hp, -⟩ | ⟨-, -, cs₀, hcs, -⟩
    · cases hp
    have := (LStks.push_inj hcs).2
    simp only [Prod.mk.injEq] at this
    exact absurd this.2 hbc
  | atS =>
    rcases Hop.sel_inv hh C.hs with ⟨hp, -⟩ | ⟨-, -, cs₀, hcs, -⟩
    · cases hp
    have := (LStks.push_inj hcs).2
    simp only [Prod.mk.injEq] at this
    exact absurd this.2.symm hbc

theorem hent {k : Nat} {R : Cfg → Cfg → Prop} {bm : List (Endpoint × Endpoint)}
    (hR : ∀ z, g.Active z → InRep g [s, t] k z.node → z ≠ P s → z ≠ P t → ∀ a cs,
      R (z, a, cs) (imgB bm z, a, cs)) :
    ∀ x : Endpoint, g.Active x → ¬ InRep g [s, t] k x.node →
      InRep g [s, t] k (g.get x).node → ∀ a cs, R (g.get x, a, cs) (imgB bm (g.get x), a, cs) := by
  obtain ⟨hne, hpr, hpr'⟩ := C.pair
  intro x hxa hx hin a cs
  have hx' : x.node ≠ s ∧ x.node ≠ t := by
    simp only [InRep, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    exact ⟨hx.1.1, hx.1.2⟩
  refine hR _ (C.wf.target_active _ hxa) hin ?_ ?_ a cs
  · intro e; have := congrArg g.get e; rw [C.wf.symm _ hxa, hpr] at this
    rw [this] at hx'; exact hx'.2 rfl
  · intro e; have := congrArg g.get e; rw [C.wf.symm _ hxa, hpr'] at this
    rw [this] at hx'; exact hx'.1 rfl

theorem gadget (hds : dp s = true) (hdt : dp t = true) (hdn : dp g.size = true) :
    GadgetOK g (ssW g s t) orig orig dp wlab (wlabSS g wlab s t) (InRep g [s, t] 1) :=
  replace_gadget (K := [.wire]) C.wf C.ok (fun _ _ => rfl)
    (fun x hx => by
      unfold wlabSS
      rw [if_neg (fun e => by rw [e] at hx; exact Nat.lt_irrefl _ hx),
        if_neg (fun e => by rw [e] at hx; exact Nat.lt_irrefl _ hx)])
    (SSR g wlab s t b c) (C.step hds hdt hdn) (C.hent fun z hz hin h1 h2 a cs => C.R_img hz hin h1 h2 a cs)

theorem gadget' (hds : dp s = true) (hdt : dp t = true) (hbc : b ≠ c) : GadgetOK g (g.replace [s, t] [.era, .era] [] (ssBM' g s t))
    orig orig dp wlab wlab (InRep g [s, t] 2) :=
  replace_gadget (K := [.era, .era]) C.wf C.ok' (fun _ _ => rfl) (fun _ _ => rfl)
    (SSR' s t b c) (C.step' hds hdt hbc) (C.hent fun z hz hin h1 h2 a cs => by
      rcases C.port_cases hz hin h1 h2 with rfl | rfl
      · exact .entS
      · exact .entT)

theorem noterm : ∀ i ∈ [s, t], g.kind i ≠ .lam ∧ g.kind i ≠ .app := by
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · simp [C.hs]
  · simp [C.ht]

theorem not0 : 0 ∉ [s, t] := by
  have hs0 := (nd_of_kind C.wf C.hs (by simp)).2
  have ht0 := (nd_of_kind C.wf C.ht (by simp)).2
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨Ne.symm hs0, Ne.symm ht0⟩

end SSCtx

/-- **`S_b ⋈ S_c` preserves the readback.** -/
theorem stepSelSel_RB {s t : NodeId} {b c : Bool} (C : SSCtx g s t b c) (hds : dp s = true)
    (hdt : dp t = true) (hdn : dp g.size = true) {u : LTerm}
    (hrb : RB g orig dp wlab (g.get (P 0)) (wlab (P 0)) {} [] u) :
    ∃ wlab', RB (g.stepSelSel s t b c) orig dp wlab'
      ((g.stepSelSel s t b c).get (P 0)) (wlab' (P 0)) {} [] u := by
  by_cases hbc : b = c
  · rw [stepSelSel_same hbc]
    have r1 := replace_RB (K := [.wire]) C.wf C.ok (C.gadget (orig := orig) (wlab := wlab) hds hdt hdn)
      C.noterm C.not0 hrb
    have hw : (ssW g s t).WellFormed := replace_wf C.wf C.ok
    have r2 := RB.transfer_root (elimWire_gadget hw C.kind_w hdn)
      (noterm_of_kind (In := (· = g.size)) (fun i hi => by subst hi; simp [C.kind_w])) hw
      (by have := C.wf.root_pos; nomega) r1
    exact ⟨_, r2⟩
  · rw [stepSelSel_diff hbc]
    exact ⟨_, replace_RB (K := [.era, .era]) C.wf C.ok' (C.gadget' hds hdt hbc) C.noterm C.not0 hrb⟩

end Net
end SL2
end LambdaEval
