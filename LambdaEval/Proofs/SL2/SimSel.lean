import LambdaEval.Proofs.SL2.SimAnn

/-!
# Readback Through the Selector Rules

A generic simulation lemma (`InHops.sim`) turns a one-hop relation between old and new
configurations into the `through` field of `GadgetOK`. Here it is applied to `S_b ⋈ Δ¹`
(pick branch `b`), `S_b ⋈ Δ⁰` (commute) and `S_b ⋈ S_c`.
-/

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace LambdaEval
namespace SL2
namespace Net

open EAL1 (Label LTerm)

local macro "nomega" : tactic => `(tactic| ((try simp only [LambdaEval.SL2.NodeId] at *); omega))

variable {g : Net} {orig : NodeId → Nat} {dp : NodeId → Bool} {wlab : Endpoint → Label}

/-- Simulate an in-gadget chain hop by hop through a relation `R` between old and new
configurations; each old hop is matched by zero or more new hops. -/
theorem InHops.sim {g' : Net} {orig' : NodeId → Nat} {wlab' : Endpoint → Label}
    {In : NodeId → Prop} (R : Cfg → Cfg → Prop)
    (step : ∀ c c' c₂, R c c' → In c.1.node → Hop g orig dp wlab c c₂ →
      ∃ c₂', Hops g' orig' dp wlab' c' c₂' ∧ (In c₂.1.node → R c₂ c₂') ∧ (¬ In c₂.1.node → c₂' = c₂))
    {c y : Cfg} (h : InHops g orig dp wlab In c y) (hy : ¬ In y.1.node) :
    ∀ {c'}, R c c' → Hops g' orig' dp wlab' c' y := by
  induction h with
  | last hin hh =>
    intro c' hr
    obtain ⟨c₂', h1, -, h3⟩ := step _ _ _ hr hin hh
    rw [h3 hy] at h1; exact h1
  | cons hin hh hin₂ _ ih =>
    intro c' hr
    obtain ⟨c₂', h1, h2, -⟩ := step _ _ _ hr hin hh
    exact h1.trans (ih hy (h2 hin₂))

theorem Hop.sel_inv {e : Endpoint} {acc : Label} {cs : LStks} {c' : Cfg} {b : Bool}
    (h : Hop g orig dp wlab (e, acc, cs) c') (hk : g.kind e.node = .sel b) :
    (e.port = .aux1 ∧ orig e.node ∉ cs.orig1 ∧
      c' = (g.get (P e.node), acc ++ wlab (P e.node), (cs.fz (dp e.node)).push true (orig e.node, b))) ∨
    (e.port = .prin ∧ dp e.node = true ∧ ∃ cs₀ : LStks, cs = cs₀.push true (orig e.node, b) ∧
      c' = (g.get (A1 e.node), acc ++ wlab (A1 e.node), cs₀)) := by
  cases h with
  | fan_aux hk' => rw [hk] at hk'; cases hk'
  | fan_prin hk' => rw [hk] at hk'; cases hk'
  | sel_aux hk' hp hn => rw [hk] at hk'; cases hk'; exact Or.inl ⟨hp, hn, rfl⟩
  | @sel_prin _ _ cs₀ _ hk' hp hd => rw [hk] at hk'; cases hk'; exact Or.inr ⟨hp, hd, cs₀, rfl, rfl⟩
  | wire_prin hk' => rw [hk] at hk'; cases hk'
  | wire_aux hk' => rw [hk] at hk'; cases hk'

/-- An active port of a selector is its principal port or `A1`. -/
theorem sel_port_cases {q : Endpoint} {b : Bool} (hk : g.kind q.node = .sel b) (hq : g.Active q) :
    q = P q.node ∨ q = A1 q.node := by
  obtain ⟨n, p⟩ := q
  have := hq.2; simp only at hk this; rw [hk] at this
  cases p
  · exact Or.inl rfl
  · exact Or.inr rfl
  · simp [Kind.hasPort] at this

theorem hops_wire_prin {g : Net} {w : NodeId} (hk : g.kind w = .wire) (hd : dp w = true)
    (acc : Label) (cs : LStks) :
    Hops g orig dp wlab (P w, acc, cs) (g.get (A1 w), acc ++ wlab (A1 w), cs) := by
  have := Hop.wire_prin (g := g) (orig := orig) (dp := dp) (wlab := wlab) (e := P w) (acc := acc)
    (cs := cs) hk rfl
  simp only [P, hd, LStks.fz_true] at this
  exact .single this

theorem hops_wire_aux {g : Net} {w : NodeId} (hk : g.kind w = .wire) (hd : dp w = true)
    (acc : Label) (cs : LStks) :
    Hops g orig dp wlab (A1 w, acc, cs) (g.get (P w), acc ++ wlab (P w), cs) := by
  have := Hop.wire_aux (g := g) (orig := orig) (dp := dp) (wlab := wlab) (e := A1 w) (acc := acc)
    (cs := cs) hk rfl
  simp only [A1, hd, LStks.fz_true] at this
  exact .single this

/-! ## `S_b ⋈ Δ¹` -/

def pickBM (g : Net) (s f : NodeId) (b : Bool) : List (Endpoint × Endpoint) :=
  [(A1 s, P g.size), (branch f b, A1 g.size), (branch f (!b), P (g.size+1))]

def pickW (g : Net) (s f : NodeId) (b : Bool) : Net :=
  g.replace [s, f] [.wire, .era] [] (pickBM g s f b)

theorem stepSelPick_eq (s f : NodeId) (b : Bool) :
    g.stepSelPick s f b = (pickW g s f b).elimWire g.size := rfl

def wlabPick (g : Net) (wlab : Endpoint → Label) (s f : NodeId) (b : Bool) (x : Endpoint) : Label :=
  if x = P g.size then wlab (P f) ++ wlab (A1 s)
  else if x = A1 g.size then wlab (P s) ++ wlab (branch f b) else wlab x

def InPick (g : Net) (s f : NodeId) (i : NodeId) : Prop :=
  i = s ∨ i = f ∨ i = g.size ∨ i = g.size + 1

instance (g : Net) (s f : NodeId) : DecidablePred (InPick g s f) := fun _ => by
  unfold InPick; infer_instance

structure PickCtx (g : Net) (s f : NodeId) (b : Bool) : Prop where
  wf : g.WellFormed
  hs : g.kind s = .sel b
  hf : g.kind f = .fan true
  pair : g.PairHyp s f

/-- The simulation relation for `S_b ⋈ Δ¹`. -/
inductive PickR (g : Net) (wlab : Endpoint → Label) (s f : NodeId) (b : Bool) : Cfg → Cfg → Prop
  | entS {a cs} : PickR g wlab s f b (A1 s, a, cs) (P g.size, a, cs)
  | entF {a cs} : PickR g wlab s f b (branch f b, a, cs) (A1 g.size, a, cs)
  | entF' {a cs c'} : PickR g wlab s f b (branch f (!b), a, cs) c'
  | atF {a o} {cs : LStks} : PickR g wlab s f b (P f, a ++ wlab (P s), cs.push true (o, b)) (P g.size, a, cs)
  | atS {a o b'} {cs : LStks} : PickR g wlab s f b (P s, a ++ wlab (P f), cs.push true (o, b')) (A1 g.size, a, cs)
  | stuckS {a o c'} {cs : LStks} : PickR g wlab s f b (P s, a, cs.push true (o, !b)) c'

namespace PickCtx

variable {s f : NodeId} {b : Bool} (C : PickCtx g s f b)
include C

theorem s_lt : s < g.size := (nd_of_kind C.wf C.hs (by simp)).1
theorem f_lt : f < g.size := (nd_of_kind C.wf C.hf (by simp)).1

theorem ok : ReplaceOK g [s, f] [.wire, .era] [] (pickBM g s f b) := by
  obtain ⟨hne, hpr, hpr'⟩ := C.pair
  have hne' := Ne.symm hne
  obtain ⟨hsl, hs0⟩ := nd_of_kind C.wf C.hs (by simp)
  obtain ⟨hfl, hf0⟩ := nd_of_kind C.wf C.hf (by simp)
  have hs := C.hs; have hf := C.hf
  unfold pickBM
  cases b <;> replace_ok

theorem keys_nd : ((pickBM g s f b).map Prod.fst).Nodup := C.ok.keys_nodup
theorem vals_nd : ((pickBM g s f b).map Prod.snd).Nodup := (List.nodup_append.mp C.ok.new_nodup).2.1

theorem img_s : imgB (pickBM g s f b) (A1 s) = P g.size :=
  imgB_of_mem C.keys_nd (by simp [pickBM])
theorem img_f : imgB (pickBM g s f b) (branch f b) = A1 g.size :=
  imgB_of_mem C.keys_nd (by simp [pickBM])
theorem img_out {y : Endpoint} (hy : y.node ≠ s ∧ y.node ≠ f) : imgB (pickBM g s f b) y = y := by
  apply imgB_of_not_key
  simp only [pickBM, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
  rintro (rfl | rfl | rfl) <;> simp_all [A1, branch_node]

theorem kind_w : (pickW g s f b).kind g.size = .wire := by
  have hD : ∀ d ∈ [s, f], d < g.size := by simp [C.s_lt, C.f_lt]
  rw [← Nat.add_zero g.size]; exact replace_kind_new hD 0

theorem get_wA : (pickW g s f b).get (A1 g.size) = imgB (pickBM g s f b) (g.get (branch f b)) :=
  replace_get_bm (by simp [A1]) (lookupI_eq_none (by simp [iEnds]))
    (revB_eq_of_mem C.vals_nd (by simp [pickBM]))

theorem get_wP : (pickW g s f b).get (P g.size) = imgB (pickBM g s f b) (g.get (A1 s)) :=
  replace_get_bm (by simp [P]) (lookupI_eq_none (by simp [iEnds]))
    (revB_eq_of_mem C.vals_nd (by simp [pickBM]))

theorem wlab_out {x : Endpoint} (hx : x.node < g.size) : wlabPick g wlab s f b x = wlab x := by
  unfold wlabPick
  rw [if_neg (fun e => by rw [e] at hx; exact Nat.lt_irrefl _ hx),
    if_neg (fun e => by rw [e] at hx; exact Nat.lt_irrefl _ hx)]

/-- An inside port other than the principal pair is related to its image. -/
theorem R_img {z : Endpoint} (hz : g.Active z) (hin : InPick g s f z.node)
    (hP : z ≠ P s) (hQ : z ≠ P f) (a cs) :
    PickR g wlab s f b (z, a, cs) (imgB (pickBM g s f b) z, a, cs) := by
  have hlt := hz.1
  rcases hin with hn | hn | hn | hn
  · rcases sel_port_cases (by rw [hn]; exact C.hs) hz with h1 | h1
    · exact absurd (by rw [h1, hn]) hP
    · rw [h1, hn, C.img_s]; exact .entS
  · rcases fan_port_cases z with hp | ⟨b', hb⟩
    · exact absurd (by obtain ⟨n, p⟩ := z; simp_all [P]) hQ
    · rw [hb, hn]
      by_cases hbb : b' = b
      · subst hbb; rw [C.img_f]; exact .entF
      · have : b' = !b := by cases b <;> cases b' <;> simp at hbb ⊢
        subst this; exact .entF'
  · rw [hn] at hlt; exact absurd hlt (Nat.lt_irrefl _)
  · rw [hn] at hlt; nomega

theorem target_ne_P {q : Endpoint} (hq : g.Active q) (hqn : q.node = s ∨ q.node = f)
    (hqp : q.port ≠ .prin) : g.get q ≠ P s ∧ g.get q ≠ P f := by
  obtain ⟨hne, hpr, hpr'⟩ := C.pair
  constructor
  · intro he; have := congrArg g.get he; rw [C.wf.symm _ hq, hpr] at this
    rw [this] at hqp; exact hqp rfl
  · intro he; have := congrArg g.get he; rw [C.wf.symm _ hq, hpr'] at this
    rw [this] at hqp; exact hqp rfl

theorem step (hds : dp s = true) (hdf : dp f = true) (hdn : dp g.size = true) :
    ∀ c c' c₂, PickR g wlab s f b c c' → InPick g s f c.1.node →
    Hop g orig dp wlab c c₂ →
    ∃ c₂', Hops (pickW g s f b) orig dp (wlabPick g wlab s f b) c' c₂' ∧
      (InPick g s f c₂.1.node → PickR g wlab s f b c₂ c₂') ∧
      (¬ InPick g s f c₂.1.node → c₂' = c₂) := by
  obtain ⟨hne, hpr, hpr'⟩ := C.pair
  have hsA : g.Active (A1 s) := ⟨C.s_lt, by simp [A1, C.hs, Kind.hasPort]⟩
  have hbf : ∀ b, g.Active (branch f b) := fun b =>
    ⟨by rw [branch_node]; exact C.f_lt, by cases b <;> simp [branch, A1, A2, C.hf, Kind.hasPort]⟩
  have hPsIn : InPick g s f (P s).node := Or.inl rfl
  have hPfIn : InPick g s f (P f).node := Or.inr (Or.inl rfl)
  -- exiting to an old target `z` of an auxiliary port `q`
  have hexit : ∀ (q : Endpoint) (a : Label) (cs : LStks), g.Active q → (q.node = s ∨ q.node = f) →
      q.port ≠ .prin →
      (InPick g s f (g.get q).node → PickR g wlab s f b (g.get q, a, cs)
          (imgB (pickBM g s f b) (g.get q), a, cs)) ∧
      (¬ InPick g s f (g.get q).node → (imgB (pickBM g s f b) (g.get q), a, cs) = (g.get q, a, cs)) := by
    intro q a cs hq hqn hqp
    obtain ⟨h1, h2⟩ := C.target_ne_P hq hqn hqp
    refine ⟨fun hin => C.R_img (C.wf.target_active _ hq) hin h1 h2 a cs, fun hout => ?_⟩
    rw [C.img_out ⟨fun e => hout (Or.inl e), fun e => hout (Or.inr (Or.inl e))⟩]
  intro c c' c₂ hr hin hh
  cases hr with
  | @entS a cs =>
    rcases Hop.sel_inv hh C.hs with ⟨-, -, h⟩ | ⟨hp, -⟩
    · subst h; dsimp only [A1]; rw [hds, LStks.fz_true]
      refine ⟨_, .refl, fun _ => ?_, fun h => absurd (by rw [hpr]; exact hPfIn) h⟩
      rw [hpr]; exact .atF
    · cases hp
  | @entF a cs =>
    rcases Hop.fan_inv hh (by rw [branch_node]; exact C.hf) with ⟨b', he, -, rfl⟩ | ⟨-, hp, -⟩
    · rw [branch_node] at he ⊢; rw [branch_inj he, hpr', hdf, LStks.fz_true]
      exact ⟨_, .refl, fun _ => .atS, fun h => absurd hPsIn h⟩
    · exact absurd hp (branch_port_ne_prin _ _)
  | @entF' a cs c'' =>
    rcases Hop.fan_inv hh (by rw [branch_node]; exact C.hf) with ⟨b', he, -, rfl⟩ | ⟨-, hp, -⟩
    · rw [branch_node] at he ⊢; rw [← branch_inj he, hpr', hdf, LStks.fz_true]
      exact ⟨_, .refl, fun _ => .stuckS, fun h => absurd hPsIn h⟩
    · exact absurd hp (branch_port_ne_prin _ _)
  | @atF a o cs =>
    rcases Hop.fan_inv hh C.hf with ⟨b', he, -, -⟩ | ⟨-, -, -, b', cs₀, hcs, rfl⟩
    · have := congrArg Endpoint.port he; cases b' <;> simp [P, branch, A1, A2] at this
    · obtain ⟨rfl, h2⟩ := LStks.push_inj hcs
      simp only [Prod.mk.injEq] at h2; obtain ⟨-, rfl⟩ := h2
      have hw := hops_wire_prin (orig := orig) (wlab := wlabPick g wlab s f b) C.kind_w hdn a cs
      rw [C.get_wA] at hw
      have hl : wlabPick g wlab s f b (A1 g.size) = wlab (P s) ++ wlab (branch f b) := by
        unfold wlabPick; rw [if_neg (by simp [P, A1]), if_pos rfl]
      rw [hl, ← List.append_assoc] at hw
      obtain ⟨e1, e2⟩ := hexit (branch f b) (a ++ wlab (P s) ++ wlab (branch f b)) cs (hbf b)
        (Or.inr (branch_node _ _)) (branch_port_ne_prin _ _)
      exact ⟨_, hw, e1, fun h => e2 h⟩
  | @atS a o b' cs =>
    rcases Hop.sel_inv hh C.hs with ⟨hp, -⟩ | ⟨-, -, cs₀, hcs, rfl⟩
    · cases hp
    · obtain ⟨rfl, -⟩ := LStks.push_inj hcs
      have hw := hops_wire_aux (orig := orig) (wlab := wlabPick g wlab s f b) C.kind_w hdn a cs
      rw [C.get_wP] at hw
      have hl : wlabPick g wlab s f b (P g.size) = wlab (P f) ++ wlab (A1 s) := by
        unfold wlabPick; rw [if_pos rfl]
      rw [hl, ← List.append_assoc] at hw
      obtain ⟨e1, e2⟩ := hexit (A1 s) (a ++ wlab (P f) ++ wlab (A1 s)) cs hsA (Or.inl rfl)
        (by simp [A1])
      exact ⟨_, hw, e1, fun h => e2 h⟩
  | @stuckS a o c'' cs =>
    rcases Hop.sel_inv hh C.hs with ⟨hp, -⟩ | ⟨-, -, cs₀, hcs, -⟩
    · cases hp
    · have := (LStks.push_inj hcs).2
      simp only [Prod.mk.injEq] at this
      cases b <;> simp at this

theorem gadget (hds : dp s = true) (hdf : dp f = true) (hdn : dp g.size = true) :
    GadgetOK g (pickW g s f b) orig orig dp wlab (wlabPick g wlab s f b)
    (InPick g s f) := by
  refine ⟨fun i hi => lt_size_of_kind' C.wf hi, fun i hi => ?_, fun _ _ => rfl, ?_, ?_⟩
  · simp only [InPick, not_or] at hi
    show (g.replace _ _ _ _).kind i = g.kind i
    rw [replace_kind, if_neg (by simp [hi.1, hi.2.1])]
    split
    · rename_i hle
      rw [C.wf.dead_above i hle, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by
        simp only [List.length_cons, List.length_nil]; nomega)]; rfl
    · rfl
  · intro x hxa hx hy
    simp only [InPick, not_or] at hy
    refine ⟨?_, C.wlab_out hxa.1⟩
    show (g.replace _ _ _ _).get x = g.get x
    rw [replace_get_old hxa.1]; exact C.img_out ⟨hy.1, hy.2.1⟩
  · intro x acc cs y hxa hx hin hy hyo
    have hx' := hx
    simp only [InPick, not_or] at hx'
    obtain ⟨hne, hpr, hpr'⟩ := C.pair
    have hP1 : g.get x ≠ P s := fun e => by
      have := congrArg g.get e; rw [C.wf.symm _ hxa, hpr] at this; rw [this] at hx'; exact hx'.2.1 rfl
    have hP2 : g.get x ≠ P f := fun e => by
      have := congrArg g.get e; rw [C.wf.symm _ hxa, hpr'] at this; rw [this] at hx'; exact hx'.1 rfl
    have hgx : (pickW g s f b).get x = imgB (pickBM g s f b) (g.get x) := replace_get_old hxa.1
    rw [hgx, C.wlab_out hxa.1]
    exact InHops.sim _ (C.step hds hdf hdn) hy hyo
      (C.R_img (C.wf.target_active _ hxa) hin hP1 hP2 _ _)

theorem w_wf : (pickW g s f b).WellFormed := replace_wf C.wf C.ok

end PickCtx

/-- **`S_b ⋈ Δ¹` preserves the readback.** -/
theorem stepSelPick_RB {s f : NodeId} {b : Bool} (C : PickCtx g s f b) (hds : dp s = true)
    (hdf : dp f = true) (hdn : dp g.size = true) {u : LTerm}
    (hrb : RB g orig dp wlab (g.get (P 0)) (wlab (P 0)) {} [] u) :
    ∃ wlab', RB (g.stepSelPick s f b) orig dp wlab'
      ((g.stepSelPick s f b).get (P 0)) (wlab' (P 0)) {} [] u := by
  have hs0 := (nd_of_kind C.wf C.hs (by simp)).2
  have hf0 := (nd_of_kind C.wf C.hf (by simp)).2
  have r1 := RB.transfer_root (C.gadget (orig := orig) (wlab := wlab) hds hdf hdn)
    (noterm_of_kind (fun i hi => by
      rcases hi with rfl | rfl | rfl | rfl
      · simp [C.hs]
      · simp [C.hf]
      · simp [C.wf.dead_above _ (le_refl _)]
      · simp [C.wf.dead_above _ (Nat.le_succ _)]))
    C.wf (by simp only [InPick, not_or]; exact ⟨Ne.symm hs0, Ne.symm hf0,
      by have := C.wf.root_pos; nomega, by nomega⟩) hrb
  have r2 := RB.transfer_root (elimWire_gadget C.w_wf C.kind_w hdn)
    (noterm_of_kind (In := (· = g.size)) (fun i hi => by subst hi; simp [C.kind_w])) C.w_wf
    (by have := C.wf.root_pos; nomega) r1
  exact ⟨_, r2⟩

end Net
end SL2
end LambdaEval
