import LambdaEval.Proofs.SL2.SimWire
import LambdaEval.Proofs.SL2.StepWF

/-!
# Readback Through Annihilation

`Δ¹ ⋈ Δ¹` is two steps: replace the pair by two wires, then eliminate the wires. The first step is
a gadget: an old crossing `f.aux_b → f.prin → h.prin → h.aux_b` (a push and the matching pop) is
one hop through wire `n + b`.
-/

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace LambdaEval
namespace SL2
namespace Net

open EAL1 (Label LTerm)

variable {g : Net} {orig : NodeId → Nat} {dp : NodeId → Bool} {wlab : Endpoint → Label}

/-! ## Hop inversion -/

theorem LStks.push_inj {cs cs' : LStks} {x x' : Ent}
    (h : cs.push true x = cs'.push true x') : cs = cs' ∧ x = x' := by
  obtain ⟨s1, fr, ep, vz⟩ := cs; obtain ⟨s1', fr', ep', vz'⟩ := cs'
  simp_all [LStks.push]

theorem Hop.fan_inv {e : Endpoint} {acc : Label} {cs : LStks} {c' : Cfg} {lvl : Bool}
    (h : Hop g orig dp wlab (e, acc, cs) c') (hk : g.kind e.node = .fan lvl) :
    (∃ b, e = branch e.node b ∧ ((lvl = true → orig e.node ∉ cs.orig1) ∧
        (lvl = false → dp e.node = false → orig e.node ∉ cs.vz)) ∧
      c' = (g.get (P e.node), acc ++ wlab (P e.node),
        ((cs.fz (dp e.node)).push lvl (orig e.node, b)).note (lvl || dp e.node) (orig e.node))) ∨
    (lvl = true ∧ e.port = .prin ∧ dp e.node = true ∧ ∃ b cs₀, cs = cs₀.push true (orig e.node, b) ∧
      c' = (g.get (branch e.node b), acc ++ wlab (branch e.node b), cs₀)) := by
  cases h with
  | @fan_aux _ _ _ lvl' b hk' he hn hz =>
    rw [hk] at hk'; cases hk'
    exact Or.inl ⟨b, he, ⟨hn, hz⟩, rfl⟩
  | @fan_prin _ _ cs₀ b hk' hp hd =>
    rw [hk] at hk'; cases hk'
    exact Or.inr ⟨rfl, hp, hd, b, cs₀, rfl, rfl⟩
  | sel_aux hk' => rw [hk] at hk'; cases hk'
  | sel_prin hk' => rw [hk] at hk'; cases hk'
  | wire_prin hk' => rw [hk] at hk'; cases hk'
  | wire_aux hk' => rw [hk] at hk'; cases hk'

/-- An active port of a fan is its principal port or an auxiliary `branch`. -/
theorem fan_port_cases (q : Endpoint) : q.port = .prin ∨ ∃ b, q = branch q.node b := by
  obtain ⟨n, p⟩ := q
  cases p
  · exact Or.inl rfl
  · exact Or.inr ⟨false, rfl⟩
  · exact Or.inr ⟨true, rfl⟩

/-! ## The wire gadget for annihilation -/

/-- Index offset of branch `b`. -/
def bi (b : Bool) : Nat := if b then 1 else 0

def annBM (g : Net) (f h : NodeId) : List (Endpoint × Endpoint) :=
  [(A1 f, P g.size), (A1 h, A1 g.size), (A2 f, P (g.size+1)), (A2 h, A1 (g.size+1))]

/-- The intermediate net: the pair replaced by two wires. -/
def annWires (g : Net) (f h : NodeId) : Net := g.replace [f, h] [.wire, .wire] [] (annBM g f h)

/-- Labels of the intermediate net: a wire end carries the labels of the crossing it replaces. -/
def wlabAnn (g : Net) (wlab : Endpoint → Label) (f h : NodeId) (x : Endpoint) : Label :=
  if x = P g.size then wlab (P h) ++ wlab (A1 f)
  else if x = A1 g.size then wlab (P f) ++ wlab (A1 h)
  else if x = P (g.size+1) then wlab (P h) ++ wlab (A2 f)
  else if x = A1 (g.size+1) then wlab (P f) ++ wlab (A2 h)
  else wlab x

def InAnn (g : Net) (f h : NodeId) (i : NodeId) : Prop :=
  i = f ∨ i = h ∨ i = g.size ∨ i = g.size + 1

instance (g : Net) (f h : NodeId) : DecidablePred (InAnn g f h) := fun _ => by
  unfold InAnn; infer_instance

local macro "nomega" : tactic => `(tactic| ((try simp only [LambdaEval.SL2.NodeId] at *); omega))

theorem branch_false (i : NodeId) : branch i false = A1 i := rfl
theorem branch_true (i : NodeId) : branch i true = A2 i := rfl

section Ann

variable {f h : NodeId}

/-- Facts about the intermediate net, for a `Δ¹ ⋈ Δ¹` pair. -/
structure AnnCtx (g : Net) (f h : NodeId) : Prop where
  wf : g.WellFormed
  hf : g.kind f = .fan true
  hh : g.kind h = .fan true
  pair : g.PairHyp f h

namespace AnnCtx

variable (c : AnnCtx g f h)
include c

theorem f_lt : f < g.size := (nd_of_kind c.wf c.hf (by simp)).1
theorem h_lt : h < g.size := (nd_of_kind c.wf c.hh (by simp)).1

theorem ok : ReplaceOK g [f, h] [.wire, .wire] [] (annBM g f h) := by
  obtain ⟨hne, hpr, hpr'⟩ := c.pair
  have hne' := Ne.symm hne
  obtain ⟨hfl, hf0⟩ := nd_of_kind c.wf c.hf (by simp)
  obtain ⟨hhl, hh0⟩ := nd_of_kind c.wf c.hh (by simp)
  have hf := c.hf; have hh := c.hh
  unfold annBM
  replace_ok

theorem keys_nd : ((annBM g f h).map Prod.fst).Nodup := c.ok.keys_nodup

theorem vals_nd : ((annBM g f h).map Prod.snd).Nodup :=
  (List.nodup_append.mp c.ok.new_nodup).2.1

/-- Image of a port of the pair. -/
theorem img_f (b : Bool) : imgB (annBM g f h) (branch f b) = (if b then P (g.size+1) else P g.size) := by
  cases b <;> exact imgB_of_mem c.keys_nd (by simp [annBM, branch, A1, A2])

theorem img_h (b : Bool) : imgB (annBM g f h) (branch h b) = (if b then A1 (g.size+1) else A1 g.size) := by
  cases b <;> exact imgB_of_mem c.keys_nd (by simp [annBM, branch, A1, A2])

theorem img_out {y : Endpoint} (hy : y.node ≠ f ∧ y.node ≠ h) : imgB (annBM g f h) y = y := by
  apply imgB_of_not_key
  simp only [annBM, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
  rintro (rfl | rfl | rfl | rfl) <;> simp_all [A1, A2]

/-- The wire for branch `b`: its principal end replaces `f.aux_b`, its other end `h.aux_b`. -/
theorem get_wP (b : Bool) :
    (annWires g f h).get (if b then P (g.size+1) else P g.size) =
      imgB (annBM g f h) (g.get (branch f b)) := by
  cases b
  all_goals
    refine replace_get_bm (by simp [P]) (lookupI_eq_none (by simp [iEnds]))
      (revB_eq_of_mem c.vals_nd (by simp [annBM, branch, A1, A2, P]))

theorem get_wA (b : Bool) :
    (annWires g f h).get (if b then A1 (g.size+1) else A1 g.size) =
      imgB (annBM g f h) (g.get (branch h b)) := by
  cases b
  all_goals
    refine replace_get_bm (by simp [A1]) (lookupI_eq_none (by simp [iEnds]))
      (revB_eq_of_mem c.vals_nd (by simp [annBM, branch, A1, A2, P]))

theorem kind_w (b : Bool) : (annWires g f h).kind (if b then g.size + 1 else g.size) = .wire := by
  have hD : ∀ d ∈ [f, h], d < g.size := by simp [c.f_lt, c.h_lt]
  cases b
  · show (annWires g f h).kind g.size = .wire
    rw [← Nat.add_zero g.size]; exact replace_kind_new hD 0
  · exact replace_kind_new hD 1

theorem wlab_wP (b : Bool) :
    wlabAnn g wlab f h (if b then P (g.size+1) else P g.size) = wlab (P h) ++ wlab (branch f b) := by
  cases b <;> simp [wlabAnn, P, A1, branch]

theorem wlab_wA (b : Bool) :
    wlabAnn g wlab f h (if b then A1 (g.size+1) else A1 g.size) = wlab (P f) ++ wlab (branch h b) := by
  cases b <;> simp [wlabAnn, P, A1, A2, branch]

/-- A port of the pair other than the principal ones, reached from inside, is an auxiliary port. -/
theorem key_cases {z : Endpoint} (hz : g.Active z) (hin : InAnn g f h z.node)
    (hP : z ≠ P f) (hQ : z ≠ P h) :
    (∃ b, z = branch f b) ∨ (∃ b, z = branch h b) := by
  have hlt := hz.1
  rcases hin with hn | hn | hn | hn
  · rcases fan_port_cases z with hp | ⟨b, hb⟩
    · exact absurd (by obtain ⟨n, p⟩ := z; simp_all [P]) hP
    · exact Or.inl ⟨b, by rw [hb, hn]⟩
  · rcases fan_port_cases z with hp | ⟨b, hb⟩
    · exact absurd (by obtain ⟨n, p⟩ := z; simp_all [P]) hQ
    · exact Or.inr ⟨b, by rw [hb, hn]⟩
  · rw [hn] at hlt; exact absurd hlt (Nat.lt_irrefl _)
  · rw [hn] at hlt; nomega

/-- An inside port reached as a target from an auxiliary port of the pair is a key. -/
theorem target_key {q : Endpoint} (hq : g.Active q) (hqn : q.node = f ∨ q.node = h)
    (hqp : q.port ≠ .prin) (hin : InAnn g f h (g.get q).node) :
    (∃ b, g.get q = branch f b) ∨ (∃ b, g.get q = branch h b) := by
  obtain ⟨hne, hpr, hpr'⟩ := c.pair
  have hPf : g.Active (P f) := ⟨c.f_lt, by simp [P, c.hf, Kind.hasPort]⟩
  have hPh : g.Active (P h) := ⟨c.h_lt, by simp [P, c.hh, Kind.hasPort]⟩
  refine c.key_cases (c.wf.target_active _ hq) hin ?_ ?_
  · intro he; have := congrArg g.get he; rw [c.wf.symm _ hq, hpr] at this
    rw [this] at hqp; exact hqp rfl
  · intro he; have := congrArg g.get he; rw [c.wf.symm _ hq, hpr'] at this
    rw [this] at hqp; exact hqp rfl

/-- The four entry modes of the gadget, by induction on the in-gadget chain. -/
theorem modes (hdf : dp f = true) (hdh : dp h = true) (hdn : dp g.size = true)
    (hdn1 : dp (g.size + 1) = true) {c₀ y : Cfg} (hc : InHops g orig dp wlab (InAnn g f h) c₀ y)
    (hy : ¬ InAnn g f h y.1.node) :
    (∀ b, c₀.1 = branch f b →
      Hops (annWires g f h) orig dp (wlabAnn g wlab f h)
        (if b then P (g.size+1) else P g.size, c₀.2.1, c₀.2.2) y) ∧
    (∀ b, c₀.1 = branch h b →
      Hops (annWires g f h) orig dp (wlabAnn g wlab f h)
        (if b then A1 (g.size+1) else A1 g.size, c₀.2.1, c₀.2.2) y) ∧
    (∀ b o cs, c₀.1 = P h → c₀.2.2 = cs.push true (o, b) →
      Hops (annWires g f h) orig dp (wlabAnn g wlab f h)
        (imgB (annBM g f h) (g.get (branch h b)), c₀.2.1 ++ wlab (branch h b), cs) y) ∧
    (∀ b o cs, c₀.1 = P f → c₀.2.2 = cs.push true (o, b) →
      Hops (annWires g f h) orig dp (wlabAnn g wlab f h)
        (imgB (annBM g f h) (g.get (branch f b)), c₀.2.1 ++ wlab (branch f b), cs) y) := by
  obtain ⟨hne, hpr, hpr'⟩ := c.pair
  have hfl := c.f_lt; have hhl := c.h_lt
  have hbf : ∀ b, g.Active (branch f b) := fun b =>
    ⟨by rw [branch_node]; exact hfl, by cases b <;> simp [branch, A1, A2, c.hf, Kind.hasPort]⟩
  have hbh : ∀ b, g.Active (branch h b) := fun b =>
    ⟨by rw [branch_node]; exact hhl, by cases b <;> simp [branch, A1, A2, c.hh, Kind.hasPort]⟩
  have hbfn : ∀ b, (branch f b).node = f := branch_node f
  have hbhn : ∀ b, (branch h b).node = h := branch_node h
  -- a crossing from `f.aux_b`: the first hop goes to `P h` and pushes
  have hcross_f : ∀ {b a cs c'}, Hop g orig dp wlab (branch f b, a, cs) c' →
      c' = (P h, a ++ wlab (P f), cs.push true (orig f, b)) := by
    intro b a cs c' hh'
    rcases Hop.fan_inv hh' (by rw [hbfn]; exact c.hf) with ⟨b', he, -, rfl⟩ | ⟨-, hp, -⟩
    · rw [hbfn] at he ⊢; rw [branch_inj he, hpr, hdf, LStks.fz_true, LStks.note_or_true]
    · exact absurd hp (branch_port_ne_prin _ _)
  have hcross_h : ∀ {b a cs c'}, Hop g orig dp wlab (branch h b, a, cs) c' →
      c' = (P f, a ++ wlab (P h), cs.push true (orig h, b)) := by
    intro b a cs c' hh'
    rcases Hop.fan_inv hh' (by rw [hbhn]; exact c.hh) with ⟨b', he, -, rfl⟩ | ⟨-, hp, -⟩
    · rw [hbhn] at he ⊢; rw [branch_inj he, hpr', hdh, LStks.fz_true, LStks.note_or_true]
    · exact absurd hp (branch_port_ne_prin _ _)
  -- the pop at `P h` / `P f`
  have hpop_h : ∀ {b o a cs c'}, Hop g orig dp wlab (P h, a, cs.push true (o, b)) c' →
      c' = (g.get (branch h b), a ++ wlab (branch h b), cs) := by
    intro b o a cs c' hh'
    rcases Hop.fan_inv hh' (by exact c.hh) with ⟨b', he, -, -⟩ | ⟨-, -, -, b', cs₀, hcs, rfl⟩
    · have := congrArg Endpoint.port he; cases b' <;> simp [P, branch, A1, A2] at this
    · obtain ⟨h1, h2⟩ := LStks.push_inj hcs; cases h2; subst h1; rfl
  have hpop_f : ∀ {b o a cs c'}, Hop g orig dp wlab (P f, a, cs.push true (o, b)) c' →
      c' = (g.get (branch f b), a ++ wlab (branch f b), cs) := by
    intro b o a cs c' hh'
    rcases Hop.fan_inv hh' (by exact c.hf) with ⟨b', he, -, -⟩ | ⟨-, -, -, b', cs₀, hcs, rfl⟩
    · have := congrArg Endpoint.port he; cases b' <;> simp [P, branch, A1, A2] at this
    · obtain ⟨h1, h2⟩ := LStks.push_inj hcs; cases h2; subst h1; rfl
  have hPhIn : InAnn g f h (P h).node := Or.inr (Or.inl rfl)
  have hPfIn : InAnn g f h (P f).node := Or.inl rfl
  -- one wire hop in the new net
  have hwire_P : ∀ b a cs, Hop (annWires g f h) orig dp (wlabAnn g wlab f h)
      (if b then P (g.size+1) else P g.size, a, cs)
      (imgB (annBM g f h) (g.get (branch h b)), a ++ (wlab (P f) ++ wlab (branch h b)), cs) := by
    intro b a cs
    have := Hop.wire_prin (g := annWires g f h) (orig := orig) (dp := dp) (wlab := wlabAnn g wlab f h)
      (e := if b then P (g.size+1) else P g.size) (acc := a) (cs := cs)
      (by have := c.kind_w b; cases b <;> simpa [P] using this) (by cases b <;> rfl)
    have hd' : dp (if b then P (g.size+1) else P g.size).node = true := by
      cases b <;> simpa [P]
    rw [hd', LStks.fz_true] at this
    have e1 : A1 (if b then P (g.size+1) else P g.size).node =
        (if b then A1 (g.size+1) else A1 g.size) := by cases b <;> rfl
    rw [e1, c.get_wA, c.wlab_wA] at this; exact this
  have hwire_A : ∀ b a cs, Hop (annWires g f h) orig dp (wlabAnn g wlab f h)
      (if b then A1 (g.size+1) else A1 g.size, a, cs)
      (imgB (annBM g f h) (g.get (branch f b)), a ++ (wlab (P h) ++ wlab (branch f b)), cs) := by
    intro b a cs
    have := Hop.wire_aux (g := annWires g f h) (orig := orig) (dp := dp) (wlab := wlabAnn g wlab f h)
      (e := if b then A1 (g.size+1) else A1 g.size) (acc := a) (cs := cs)
      (by have := c.kind_w b; cases b <;> simpa [A1] using this) (by cases b <;> rfl)
    have hd' : dp (if b then A1 (g.size+1) else A1 g.size).node = true := by
      cases b <;> simpa [A1]
    rw [hd', LStks.fz_true] at this
    have e1 : P (if b then A1 (g.size+1) else A1 g.size).node =
        (if b then P (g.size+1) else P g.size) := by cases b <;> rfl
    rw [e1, c.get_wP, c.wlab_wP] at this; exact this
  -- the exit after a pop: an outside port is its own image; a key is handled by the IH
  induction hc with
  | @last c₁ c₂ hin hh' =>
    obtain ⟨e₁, a₁, s₁⟩ := c₁
    refine ⟨fun b he => ?_, fun b he => ?_, fun b o cs he hs => ?_, fun b o cs he hs => ?_⟩
    · simp only at he; subst he; rw [hcross_f hh'] at hy; exact absurd hPhIn hy
    · simp only at he; subst he; rw [hcross_h hh'] at hy; exact absurd hPfIn hy
    · simp only at he hs; subst he hs
      have := hpop_h hh'; subst this
      simp only at hy ⊢
      rw [c.img_out (by
        refine ⟨fun e => hy (Or.inl e), fun e => hy (Or.inr (Or.inl e))⟩)]
    · simp only at he hs; subst he hs
      have := hpop_f hh'; subst this
      simp only at hy ⊢
      rw [c.img_out (by
        refine ⟨fun e => hy (Or.inl e), fun e => hy (Or.inr (Or.inl e))⟩)]
  | @cons c₁ c₂ c₃ hin hh' hin₂ hrest ih =>
    obtain ⟨ih1, ih2, ih3, ih4⟩ := ih hy
    obtain ⟨e₁, a₁, s₁⟩ := c₁
    refine ⟨fun b he => ?_, fun b he => ?_, fun b o cs he hs => ?_, fun b o cs he hs => ?_⟩
    · simp only at he; subst he
      have := hcross_f hh'; subst this
      have := ih3 b (orig f) s₁ rfl rfl
      simp only at this ⊢
      refine .head (hwire_P b a₁ s₁) ?_
      rw [← List.append_assoc]; exact this
    · simp only at he; subst he
      have := hcross_h hh'; subst this
      have := ih4 b (orig h) s₁ rfl rfl
      simp only at this ⊢
      refine .head (hwire_A b a₁ s₁) ?_
      rw [← List.append_assoc]; exact this
    · simp only at he hs; subst he hs
      have := hpop_h hh'; subst this
      simp only at hin₂ ih1 ih2 ⊢
      rcases c.target_key (hbh b) (Or.inr (hbhn b)) (branch_port_ne_prin _ _) hin₂ with
        ⟨b', hb'⟩ | ⟨b', hb'⟩
      · rw [hb', c.img_f]; exact ih1 b' hb'
      · rw [hb', c.img_h]; exact ih2 b' hb'
    · simp only at he hs; subst he hs
      have := hpop_f hh'; subst this
      simp only at hin₂ ih1 ih2 ⊢
      rcases c.target_key (hbf b) (Or.inl (hbfn b)) (branch_port_ne_prin _ _) hin₂ with
        ⟨b', hb'⟩ | ⟨b', hb'⟩
      · rw [hb', c.img_f]; exact ih1 b' hb'
      · rw [hb', c.img_h]; exact ih2 b' hb'

theorem gadget (hdf : dp f = true) (hdh : dp h = true) (hdn : dp g.size = true)
    (hdn1 : dp (g.size + 1) = true) : GadgetOK g (annWires g f h) orig orig dp wlab (wlabAnn g wlab f h) (InAnn g f h) := by
  obtain ⟨hne, hpr, hpr'⟩ := c.pair
  have hD : ∀ d ∈ [f, h], d < g.size := by simp [c.f_lt, c.h_lt]
  have hwl : ∀ x : Endpoint, x.node < g.size → wlabAnn g wlab f h x = wlab x := by
    intro x hx
    unfold wlabAnn
    have h1 : x ≠ P g.size := fun e => by rw [e] at hx; exact Nat.lt_irrefl _ hx
    have h2 : x ≠ A1 g.size := fun e => by rw [e] at hx; exact Nat.lt_irrefl _ hx
    have h3 : x ≠ P (g.size+1) := fun e => by rw [e] at hx; simp [P] at hx
    have h4 : x ≠ A1 (g.size+1) := fun e => by rw [e] at hx; simp [A1] at hx
    simp [h1, h2, h3, h4]
  refine ⟨fun i hi => lt_size_of_kind' c.wf hi, fun i hi => ?_, fun _ _ => rfl, ?_, ?_⟩
  · simp only [InAnn, not_or] at hi
    show (g.replace _ _ _ _).kind i = g.kind i
    rw [replace_kind, if_neg (by simp [hi.1, hi.2.1])]
    split
    · rename_i hle
      rw [c.wf.dead_above i hle, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by
        simp only [List.length_cons, List.length_nil]; nomega)]; rfl
    · rfl
  · intro x hxa hx hy
    simp only [InAnn, not_or] at hx hy
    refine ⟨?_, hwl x hxa.1⟩
    show (g.replace _ _ _ _).get x = g.get x
    rw [replace_get_old hxa.1]; exact c.img_out ⟨hy.1, hy.2.1⟩
  · intro x acc cs y hxa hx hin hy hyo
    have hx' := hx
    simp only [InAnn, not_or] at hx'
    have hga := c.wf.target_active _ hxa
    have hP1 : g.get x ≠ P f := fun e => by
      have := congrArg g.get e; rw [c.wf.symm _ hxa, hpr] at this; rw [this] at hx'; exact hx'.2.1 rfl
    have hP2 : g.get x ≠ P h := fun e => by
      have := congrArg g.get e; rw [c.wf.symm _ hxa, hpr'] at this; rw [this] at hx'; exact hx'.1 rfl
    have hm := c.modes hdf hdh hdn hdn1 hy hyo
    have hgx : (annWires g f h).get x = imgB (annBM g f h) (g.get x) := replace_get_old hxa.1
    rw [hgx, hwl x hxa.1]
    rcases c.key_cases hga hin hP1 hP2 with ⟨b, hb⟩ | ⟨b, hb⟩
    · rw [hb, c.img_f]; exact hm.1 b hb
    · rw [hb, c.img_h]; exact hm.2.1 b hb

theorem wires_wf : (annWires g f h).WellFormed := replace_wf c.wf c.ok

end AnnCtx

/-- Readback transfer from the root through a gadget. -/
theorem RB.transfer_root {g g' : Net} {orig orig' : NodeId → Nat} {dp : NodeId → Bool}
    {wlab wlab' : Endpoint → Label} {In : NodeId → Prop} [DecidablePred In]
    (G : GadgetOK g g' orig orig' dp wlab wlab' In) (hnoterm : ∀ e, IsTermEp g e → ¬ In e.node)
    (hg : g.WellFormed) (h0 : ¬ In 0) {u : LTerm}
    (h : RB g orig dp wlab (g.get (P 0)) (wlab (P 0)) {} [] u) :
    RB g' orig' dp wlab' (g'.get (P 0)) (wlab' (P 0)) {} [] u := by
  have hact : g.Active (P 0) := ⟨hg.root_pos, by simp [P, hg.root_kind, Kind.hasPort]⟩
  have := RB.transfer_gadget G hnoterm (acc := []) hact h0 (by simpa using h)
  simpa using this

/-- Wire nodes are not term nodes. -/
theorem noterm_of_kind {g : Net} {In : NodeId → Prop}
    (h : ∀ i, In i → g.kind i ≠ .lam ∧ g.kind i ≠ .app) : ∀ e, IsTermEp g e → ¬ In e.node := by
  rintro e (⟨hk, -⟩ | ⟨hk, -⟩) hin
  · exact (h _ hin).1 hk
  · exact (h _ hin).2 hk

/-- **Annihilation preserves the readback.** -/
theorem stepAnn_RB (c : AnnCtx g f h) (hdf : dp f = true) (hdh : dp h = true)
    (hdn : dp g.size = true) (hdn1 : dp (g.size + 1) = true) {u : LTerm}
    (hrb : RB g orig dp wlab (g.get (P 0)) (wlab (P 0)) {} [] u) :
    ∃ wlab', RB (g.stepAnn f h) orig dp wlab' ((g.stepAnn f h).get (P 0)) (wlab' (P 0)) {} [] u := by
  obtain ⟨hne, hpr, hpr'⟩ := c.pair
  have hg1 := c.wires_wf
  have hk1 : (annWires g f h).kind g.size = .wire := c.kind_w false
  have hk2 : (annWires g f h).kind (g.size + 1) = .wire := c.kind_w true
  have hg2 := elimWire_wf hg1 hk1
  have hk2' : ((annWires g f h).elimWire g.size).kind (g.size + 1) = .wire := by
    rw [elimWire_kind, if_neg (by nomega)]; exact hk2
  have hf0 := (nd_of_kind c.wf c.hf (by simp)).2
  have hh0 := (nd_of_kind c.wf c.hh (by simp)).2
  -- step 1: the pair becomes two wires
  have r1 := RB.transfer_root (c.gadget (orig := orig) (wlab := wlab) hdf hdh hdn hdn1)
    (noterm_of_kind (fun i hi => by
      rcases hi with rfl | rfl | rfl | rfl
      · simp [c.hf]
      · simp [c.hh]
      · simp [c.wf.dead_above _ (le_refl _)]
      · simp [c.wf.dead_above _ (Nat.le_succ _)]))
    c.wf (by simp only [InAnn, not_or]; exact ⟨Ne.symm hf0, Ne.symm hh0,
      by have := c.wf.root_pos; nomega, by nomega⟩) hrb
  -- steps 2 and 3: eliminate both wires
  have r2 := RB.transfer_root (elimWire_gadget hg1 hk1 hdn)
    (noterm_of_kind (In := (· = g.size)) (fun i hi => by subst hi; simp [hk1])) hg1
    (by have := c.wf.root_pos; nomega) r1
  have r3 := RB.transfer_root (elimWire_gadget hg2 hk2' hdn1)
    (noterm_of_kind (In := (· = g.size + 1)) (fun i hi => by subst hi; simp [hk2'])) hg2
    (by nomega) r2
  exact ⟨_, r3⟩

end Ann

end Net
end SL2
end LambdaEval
