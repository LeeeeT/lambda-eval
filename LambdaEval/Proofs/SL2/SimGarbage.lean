import LambdaEval.Proofs.SL2.SimRules
import LambdaEval.Proofs.SL2.Thaw

/-!
# Readback Through Erasure and Garbage

Erasing a non-term node (`ε ⋈ Δ`, `ε ⋈ S`, `ε ⋈ ε`) and moving an eraser off a selector's kept
port only change dead paths: every path into the gadget ends at the eraser (`dead_gadget`).
An eraser on a fan's auxiliary port turns a `Δ⁰` into a wire and a `Δ¹` into the selector for
its other branch; the live paths through the kept branch are matched hop by hop.
-/

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace LambdaEval
namespace SL2
namespace Net

open EAL1 (Label LTerm)

local macro "nomega" : tactic => `(tactic| ((try simp only [LambdaEval.SL2.NodeId] at *); omega))

variable {g : Net} {orig : NodeId → Nat} {dp : NodeId → Bool} {wlab : Endpoint → Label}

/-! ## Hop facts -/

/-- Hops leave only dp fans, selectors and wires. -/
theorem Hop.kind_ok {z : Endpoint} {a : Label} {cs : LStks} {c₂ : Cfg}
    (h : Hop g orig dp wlab (z, a, cs) c₂) :
    g.kind z.node ≠ .era ∧ g.kind z.node ≠ .dead ∧ g.kind z.node ≠ .lam ∧ g.kind z.node ≠ .app := by
  cases h with
  | fan_aux hk => rw [hk]; exact ⟨by simp, by simp, by simp, by simp⟩
  | fan_prin hk => rw [hk]; exact ⟨by simp, by simp, by simp, by simp⟩
  | sel_aux hk => rw [hk]; exact ⟨by simp, by simp, by simp, by simp⟩
  | sel_prin hk => rw [hk]; exact ⟨by simp, by simp, by simp, by simp⟩
  | wire_prin hk => rw [hk]; exact ⟨by simp, by simp, by simp, by simp⟩
  | wire_aux hk => rw [hk]; exact ⟨by simp, by simp, by simp, by simp⟩

/-- A hop from an auxiliary port goes to the target of the principal port. -/
theorem Hop.aux_target {z : Endpoint} {a : Label} {cs : LStks} {c₂ : Cfg}
    (h : Hop g orig dp wlab (z, a, cs) c₂) (hp : z.port ≠ .prin) : c₂.1 = g.get (P z.node) := by
  cases h with
  | fan_aux => rfl
  | fan_prin _ hp' => exact absurd hp' hp
  | sel_aux => rfl
  | sel_prin _ hp' => exact absurd hp' hp
  | wire_prin _ hp' => exact absurd hp' hp
  | wire_aux => rfl

/-- A hop from a selector's principal port goes to the target of its kept port. -/
theorem Hop.sel_prin_target {z : Endpoint} {a : Label} {cs : LStks} {c₂ : Cfg} {b : Bool}
    (h : Hop g orig dp wlab (z, a, cs) c₂) (hk : g.kind z.node = .sel b) (hp : z.port = .prin) :
    c₂.1 = g.get (A1 z.node) := by
  rcases Hop.sel_inv h hk with ⟨hp', -⟩ | ⟨-, -, -, -, rfl⟩
  · rw [hp] at hp'; cases hp'
  · rfl

/-! ## Dead gadgets -/

/-- A gadget on an eraser `e` and a node `x`, where `e` faces port `q₀` of `x` and every hop from
another port of `x` lands on `e`: no path crosses it. -/
theorem dead_gadget {e x : NodeId} {K : List Kind} {I bm : List (Endpoint × Endpoint)}
    (hg : g.WellFormed) (ok : ReplaceOK g [e, x] K I bm) (he : g.kind e = .era) (hxe : x ≠ e)
    {q₀ : Endpoint} (hq₀ : g.get (P e) = q₀) (hqn : q₀.node = x)
    (step0 : ∀ (z : Endpoint) a cs c₂, z.node = x → z ≠ q₀ → Hop g orig dp wlab (z, a, cs) c₂ →
      c₂.1 = P e) :
    GadgetOK g (g.replace [e, x] K I bm) orig orig dp wlab wlab (InRep g [e, x] K.length) := by
  have hPe : g.Active (P e) :=
    ⟨lt_size_of_kind' hg (show g.kind e ≠ .dead by rw [he]; simp), by simp [P, he, Kind.hasPort]⟩
  have hPeIn : InRep g [e, x] K.length (P e).node := Or.inl (by simp [P])
  have hPq : P e ≠ q₀ := fun h => hxe (by rw [← hqn, ← h]; rfl)
  refine replace_gadget hg ok (fun _ _ => rfl) (fun _ _ => rfl) (fun c _ => c.1 ≠ q₀) ?_ ?_
  · rintro ⟨z, a, cs⟩ c' c₂ hr hin hh
    simp only at hr hin
    have hk := Hop.kind_ok hh
    rcases hin with hm | ⟨hle, -⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with hn | hn
      · rw [hn, he] at hk; exact absurd rfl hk.1
      · have h2 := step0 z a cs c₂ hn hr hh
        exact ⟨c', .refl, fun _ => by rw [h2]; exact hPq, fun h => absurd (by rw [h2]; exact hPeIn) h⟩
    · exact absurd (hg.dead_above _ hle) hk.2.1
  · intro y hya hy hin a cs
    show g.get y ≠ q₀
    intro hyq
    have h1 : g.get (g.get y) = y := hg.symm _ hya
    rw [hyq, ← hq₀, hg.symm _ hPe] at h1
    exact hy (by rw [← h1]; exact hPeIn)

/-- Readback transfer through a dead gadget. -/
theorem dead_RB {e x : NodeId} {K : List Kind} {I bm : List (Endpoint × Endpoint)}
    (hg : g.WellFormed) (ok : ReplaceOK g [e, x] K I bm) (he : g.kind e = .era) (hxe : x ≠ e)
    (hx : g.kind x ≠ .lam ∧ g.kind x ≠ .app) (h0 : 0 ∉ [e, x])
    {q₀ : Endpoint} (hq₀ : g.get (P e) = q₀) (hqn : q₀.node = x)
    (step0 : ∀ (z : Endpoint) a cs c₂, z.node = x → z ≠ q₀ → Hop g orig dp wlab (z, a, cs) c₂ →
      c₂.1 = P e) {u : LTerm}
    (hrb : RB g orig dp wlab (g.get (P 0)) (wlab (P 0)) {} [] u) :
    RB (g.replace [e, x] K I bm) orig dp wlab ((g.replace [e, x] K I bm).get (P 0)) (wlab (P 0))
      {} [] u :=
  replace_RB hg ok (dead_gadget hg ok he hxe hq₀ hqn step0)
    (fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · simp [he]
      · exact hx) h0 hrb

/-! ## Erasure of non-term nodes -/

/-- **`ε ⋈ x` preserves the readback** for `x` a fan, selector or eraser. -/
theorem stepErase_RB {e x : NodeId} (hg : g.WellFormed) (he : g.kind e = .era)
    (hx : (∃ l, g.kind x = .fan l) ∨ (∃ b, g.kind x = .sel b) ∨ g.kind x = .era)
    (hp : g.PairHyp e x) {u : LTerm}
    (hrb : RB g orig dp wlab (g.get (P 0)) (wlab (P 0)) {} [] u) :
    RB (g.stepErase e x) orig dp wlab ((g.stepErase e x).get (P 0)) (wlab (P 0)) {} [] u := by
  obtain ⟨hne, hpr, hpr'⟩ := hp
  have hne' := Ne.symm hne
  obtain ⟨hel, he0⟩ := nd_of_kind hg he (by simp)
  have hxk : g.kind x ≠ .lam ∧ g.kind x ≠ .app := by
    rcases hx with ⟨l, h⟩ | ⟨b, h⟩ | h <;> rw [h] <;> simp
  have h0 : 0 ∉ [e, x] := by
    have hx0 : x ≠ 0 := by
      rcases hx with ⟨l, h⟩ | ⟨b, h⟩ | h
      all_goals exact (nd_of_kind hg h (by simp)).2
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨Ne.symm he0, Ne.symm hx0⟩
  have step0 : ∀ (z : Endpoint) a cs c₂, z.node = x → z ≠ P x → Hop g orig dp wlab (z, a, cs) c₂ →
      c₂.1 = P e := by
    intro z a cs c₂ hz hzP hh
    rw [Hop.aux_target hh (fun hp' => hzP (by obtain ⟨n, p⟩ := z; simp_all [P])), hz, hpr']
  rcases hx with ⟨l, hk⟩ | ⟨b, hk⟩ | hk
  · obtain ⟨hxl, hx0⟩ := nd_of_kind hg hk (by simp)
    have ok : ReplaceOK g [e, x] [.era, .era] [] [(A1 x, P g.size), (A2 x, P (g.size+1))] := by
      replace_ok
    have := dead_RB hg ok he hne' hxk h0 hpr rfl step0 hrb
    simp only [stepErase, hk]; exact this
  · obtain ⟨hxl, hx0⟩ := nd_of_kind hg hk (by simp)
    have ok : ReplaceOK g [e, x] [.era] [] [(A1 x, P g.size)] := by replace_ok
    have := dead_RB hg ok he hne' hxk h0 hpr rfl step0 hrb
    simp only [stepErase, hk]; exact this
  · obtain ⟨hxl, hx0⟩ := nd_of_kind hg hk (by simp)
    have ok : ReplaceOK g [e, x] [] [] [] := by replace_ok
    have := dead_RB hg ok he hne' hxk h0 hpr rfl step0 hrb
    simp only [stepErase, hk]; exact this

/-! ## Garbage rules -/

/-- An eraser on a selector's kept port: everything through the selector is dead. -/
theorem garbageSel_RB {e x : NodeId} {b : Bool} {K : List Kind} {bm : List (Endpoint × Endpoint)}
    (hg : g.WellFormed) (he : g.kind e = .era) (hx : g.kind x = .sel b)
    (hpe : g.get (P e) = A1 x) (hxe : x ≠ e) (ok : ReplaceOK g [e, x] K [] bm) {u : LTerm}
    (hrb : RB g orig dp wlab (g.get (P 0)) (wlab (P 0)) {} [] u) :
    RB (g.replace [e, x] K [] bm) orig dp wlab ((g.replace [e, x] K [] bm).get (P 0)) (wlab (P 0))
      {} [] u := by
  obtain ⟨hel, he0⟩ := nd_of_kind hg he (by simp)
  obtain ⟨hxl, hx0⟩ := nd_of_kind hg hx (by simp)
  have hPe : g.Active (P e) := ⟨hel, by simp [P, he, Kind.hasPort]⟩
  have hsym : g.get (A1 x) = P e := by rw [← hpe]; exact hg.symm _ hPe
  refine dead_RB hg ok he hxe (by rw [hx]; simp)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨Ne.symm he0, Ne.symm hx0⟩) hpe rfl ?_ hrb
  intro z a cs c₂ hz hzA hh
  rcases Hop.sel_inv hh (by rw [hz]; exact hx) with ⟨hp, -⟩ | ⟨hp, -, -, -, rfl⟩
  · exact absurd (by obtain ⟨n, p⟩ := z; simp_all [A1]) hzA
  · simp only; rw [hz, hsym]

/-- The boundary map of a fan garbage rule: the eraser sits on branch `k`. -/
def gbm (g : Net) (x : NodeId) (k : Bool) : List (Endpoint × Endpoint) :=
  [(P x, P g.size), (branch x (!k), A1 g.size)]

structure GCtx (g : Net) (e x : NodeId) (k l : Bool) (K : List Kind) : Prop where
  wf : g.WellFormed
  he : g.kind e = .era
  hx : g.kind x = .fan l
  hpe : g.get (P e) = branch x k
  hxe : x ≠ e
  ok : ReplaceOK g [e, x] K [] (gbm g x k)

inductive GR0 (g : Net) (e x : NodeId) (k : Bool) : Cfg → Cfg → Prop
  | entK {a cs} : GR0 g e x k (branch x (!k), a, cs) (A1 g.size, a, cs)
  | stuckP {a cs c'} : GR0 g e x k (P x, a, cs) c'
  | stuckE {a cs c'} : GR0 g e x k (P e, a, cs) c'

inductive GR1 (g : Net) (e x : NodeId) (k : Bool) : Cfg → Cfg → Prop
  | entK {a cs} : GR1 g e x k (branch x (!k), a, cs) (A1 g.size, a, cs)
  | entP {a cs} : GR1 g e x k (P x, a, cs) (P g.size, a, cs)
  | stuckE {a cs c'} : GR1 g e x k (P e, a, cs) c'

def wlabG (g : Net) (wlab : Endpoint → Label) (x : NodeId) (k : Bool) (y : Endpoint) : Label :=
  if y = P g.size then wlab (P x) else if y = A1 g.size then wlab (branch x (!k)) else wlab y

def origG (g : Net) (orig : NodeId → Nat) (x : NodeId) (i : NodeId) : Nat :=
  if i = g.size then orig x else orig i

namespace GCtx

variable {e x : NodeId} {k l : Bool} {K : List Kind} (C : GCtx g e x k l K)
include C

theorem e_lt : e < g.size := (nd_of_kind C.wf C.he (by simp)).1
theorem x_lt : x < g.size := (nd_of_kind C.wf C.hx (by simp)).1
theorem hPe : g.Active (P e) := ⟨C.e_lt, by simp [P, C.he, Kind.hasPort]⟩
theorem hsym : g.get (branch x k) = P e := by rw [← C.hpe]; exact C.wf.symm _ C.hPe
theorem hbx (b : Bool) : g.Active (branch x b) :=
  ⟨by rw [branch_node]; exact C.x_lt, by cases b <;> simp [branch, A1, A2, C.hx, Kind.hasPort]⟩
theorem hPx : g.Active (P x) := ⟨C.x_lt, by simp [P, C.hx, Kind.hasPort]⟩

theorem keys_nd : ((gbm g x k).map Prod.fst).Nodup := C.ok.keys_nodup
theorem vals_nd : ((gbm g x k).map Prod.snd).Nodup := (List.nodup_append.mp C.ok.new_nodup).2.1

theorem img_P : imgB (gbm g x k) (P x) = P g.size := imgB_of_mem C.keys_nd (by simp [gbm])
theorem img_K : imgB (gbm g x k) (branch x (!k)) = A1 g.size :=
  imgB_of_mem C.keys_nd (by simp [gbm])

theorem get_nP : (g.replace [e, x] K [] (gbm g x k)).get (P g.size) =
    imgB (gbm g x k) (g.get (P x)) :=
  replace_get_bm (by simp [P]) (lookupI_eq_none (by simp [iEnds]))
    (revB_eq_of_mem C.vals_nd (by simp [gbm]))

theorem get_nA : (g.replace [e, x] K [] (gbm g x k)).get (A1 g.size) =
    imgB (gbm g x k) (g.get (branch x (!k))) :=
  replace_get_bm (by simp [A1]) (lookupI_eq_none (by simp [iEnds]))
    (revB_eq_of_mem C.vals_nd (by simp [gbm]))

theorem kind_n : (g.replace [e, x] K [] (gbm g x k)).kind g.size = K.getD 0 .dead := by
  have hD : ∀ d ∈ [e, x], d < g.size := by simp [C.e_lt, C.x_lt]
  rw [← Nat.add_zero g.size]; exact replace_kind_new hD 0

/-- Inside ports split into the eraser, the fan's principal port, its kept branch, and its erased
branch (which faces the eraser). -/
theorem port_cases {z : Endpoint} (hz : g.Active z) (hin : InRep g [e, x] K.length z.node)
    (hze : g.get z ≠ P e) : z = P e ∨ z = P x ∨ z = branch x (!k) := by
  rcases hin with hm | ⟨hle, -⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hn | hn
    · left; obtain ⟨n, p⟩ := z; simp only at hn; subst hn
      have := hz.2; simp only [C.he] at this
      cases p <;> simp_all [Kind.hasPort, P]
    · right
      rcases fan_port_cases z with hp | ⟨b, hb⟩
      · left; obtain ⟨n, p⟩ := z; simp_all [P]
      · right; rw [hb, hn]; rw [hb, hn] at hze
        by_cases hbk : b = k
        · subst hbk; exact absurd C.hsym hze
        · have : b = !k := by cases b <;> cases k <;> simp at hbk ⊢
          rw [this]
  · have := hz.1; nomega

theorem ne_e_of_target {q : Endpoint} (hq : g.Active q) (hqe : q ≠ P e) : g.get (g.get q) ≠ P e := by
  rw [C.wf.symm _ hq]; exact hqe

theorem Px_ne : P x ≠ P e := fun h => C.hxe (congrArg Endpoint.node h)
theorem bx_ne (b : Bool) : branch x b ≠ P e := fun h => C.hxe (by
  have := congrArg Endpoint.node h; rwa [branch_node] at this)

end GCtx

/-- **An eraser on a `Δ⁰` branch: the fan becomes a wire.** -/
theorem garbageFan0_RB {e x : NodeId} {k : Bool} (C : GCtx g e x k false [.wire])
    (hdx : dp x = true) (hdn : dp g.size = true) {u : LTerm}
    (hrb : RB g orig dp wlab (g.get (P 0)) (wlab (P 0)) {} [] u) :
    ∃ wlab', RB ((g.replace [e, x] [.wire] [] (gbm g x k)).elimWire g.size) orig dp wlab'
      (((g.replace [e, x] [.wire] [] (gbm g x k)).elimWire g.size).get (P 0)) (wlab' (P 0))
      {} [] u := by
  have hkw : (g.replace [e, x] [.wire] [] (gbm g x k)).kind g.size = .wire := C.kind_n
  have R_img : ∀ (z : Endpoint), g.Active z → InRep g [e, x] 1 z.node → g.get z ≠ P e →
      ∀ a cs, GR0 g e x k (z, a, cs) (imgB (gbm g x k) z, a, cs) := by
    intro z hz hin hze a cs
    rcases C.port_cases hz hin hze with rfl | rfl | rfl
    · exact .stuckE
    · exact .stuckP
    · rw [C.img_K]; exact .entK
  have step : ∀ c₁ c' c₂, GR0 g e x k c₁ c' → InRep g [e, x] 1 c₁.1.node →
      Hop g orig dp wlab c₁ c₂ →
      ∃ c₂', Hops (g.replace [e, x] [.wire] [] (gbm g x k)) orig dp (wlabG g wlab x k) c' c₂' ∧
        (InRep g [e, x] 1 c₂.1.node → GR0 g e x k c₂ c₂') ∧
        (¬ InRep g [e, x] 1 c₂.1.node → c₂' = c₂) := by
    intro c₁ c' c₂ hr hin hh
    cases hr with
    | @entK a cs =>
      rcases Hop.fan_inv hh (by rw [branch_node]; exact C.hx) with ⟨b', -, -, rfl⟩ | ⟨-, hp, -⟩
      · rw [branch_node, CommCtx.push_false, hdx, LStks.fz_true]
        have hw := hops_wire_aux (orig := orig) (wlab := wlabG g wlab x k) hkw hdn a cs
        rw [C.get_nP] at hw
        have hl : wlabG g wlab x k (P g.size) = wlab (P x) := by unfold wlabG; rw [if_pos rfl]
        rw [hl] at hw
        obtain ⟨x1, x2⟩ := exit_of_img C.ok (GR0 g e x k) (z := g.get (P x)) (a ++ wlab (P x)) cs
          (fun hin => R_img _ (C.wf.target_active _ C.hPx) hin
            (C.ne_e_of_target C.hPx C.Px_ne) _ _)
        exact ⟨_, hw, x1, fun h => x2 h⟩
      · exact absurd hp (branch_port_ne_prin _ _)
    | stuckP =>
      rcases Hop.fan_inv hh C.hx with ⟨b', he', -, -⟩ | ⟨hd, -⟩
      · have := congrArg Endpoint.port he'; cases b' <;> simp [P, branch, A1, A2] at this
      · cases hd
    | stuckE => exact absurd C.he (Hop.kind_ok hh).1
  have G := replace_gadget (K := [.wire]) C.wf C.ok (fun _ _ => rfl)
    (fun y hy => by
      unfold wlabG
      rw [if_neg (fun h => by rw [h] at hy; exact Nat.lt_irrefl _ hy),
        if_neg (fun h => by rw [h] at hy; exact Nat.lt_irrefl _ hy)])
    (GR0 g e x k) step (fun y hya hy hin a cs => R_img _ (C.wf.target_active _ hya) hin (by
      rw [C.wf.symm _ hya]; intro h; exact hy (Or.inl (by rw [h]; simp [P]))) a cs)
  have h0 : 0 ∉ [e, x] := by
    have h1 := (nd_of_kind C.wf C.he (by simp)).2; have h2 := (nd_of_kind C.wf C.hx (by simp)).2
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨Ne.symm h1, Ne.symm h2⟩
  have r1 := replace_RB C.wf C.ok G (fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · simp [C.he]
      · simp [C.hx]) h0 hrb
  have hw : (g.replace [e, x] [.wire] [] (gbm g x k)).WellFormed := replace_wf C.wf C.ok
  have r2 := RB.transfer_root (elimWire_gadget hw hkw hdn)
    (noterm_of_kind (In := (· = g.size)) (fun i hi => by subst hi; simp [hkw])) hw
    (by have := C.wf.root_pos; nomega) r1
  exact ⟨_, r2⟩

/-- **`Δ⁰` garbage at any depth.** A depth-0 fan is first thawed to depth 1 (it is not a `λ`),
then removed. The ghost depth changes only at the removed fan. -/
theorem garbageFan0_RB' {e x : NodeId} {k : Bool} (C : GCtx g e x k false [.wire])
    (hdn : dp g.size = true) {u : LTerm}
    (hrb : RB g orig dp wlab (g.get (P 0)) (wlab (P 0)) {} [] u) :
    ∃ dp' wlab', (∀ i, i ≠ x → dp' i = dp i) ∧
      RB ((g.replace [e, x] [.wire] [] (gbm g x k)).elimWire g.size) orig dp' wlab'
      (((g.replace [e, x] [.wire] [] (gbm g x k)).elimWire g.size).get (P 0)) (wlab' (P 0))
      {} [] u := by
  have hxl := (nd_of_kind C.wf C.hx (by simp)).1
  have hsx : g.size ≠ x := Nat.ne_of_gt hxl
  have hrb' := RB.thaw_root (dp' := Function.update dp x true)
    (fun i hi => by by_cases h : i = x <;> simp [Function.update_apply, h, hi])
    (fun i hi => by
      have : i ≠ x := fun h => by rw [h, C.hx] at hi; cases hi
      simp [Function.update_apply, this]) hrb
  obtain ⟨w, r⟩ := garbageFan0_RB (dp := Function.update dp x true) C (by simp)
    (by simp [Function.update_apply, hsx, hdn]) hrb'
  exact ⟨_, w, fun i hi => by simp [Function.update_apply, hi], r⟩

/-- **An eraser on a `Δ¹` branch: the fan becomes the selector for its other branch**, keeping
its origin. -/
theorem garbageFan1_RB {e x : NodeId} {k : Bool} (C : GCtx g e x k true [.sel (!k)])
    (hdx : dp x = true) (hdn : dp g.size = true) {u : LTerm}
    (hrb : RB g orig dp wlab (g.get (P 0)) (wlab (P 0)) {} [] u) :
    RB (g.replace [e, x] [.sel (!k)] [] (gbm g x k)) (origG g orig x) dp (wlabG g wlab x k)
      ((g.replace [e, x] [.sel (!k)] [] (gbm g x k)).get (P 0)) (wlabG g wlab x k (P 0)) {} [] u := by
  have hks : (g.replace [e, x] [.sel (!k)] [] (gbm g x k)).kind g.size = .sel (!k) := C.kind_n
  have horn : origG g orig x g.size = orig x := by unfold origG; rw [if_pos rfl]
  have R_img : ∀ (z : Endpoint), g.Active z → InRep g [e, x] 1 z.node → g.get z ≠ P e →
      ∀ a cs, GR1 g e x k (z, a, cs) (imgB (gbm g x k) z, a, cs) := by
    intro z hz hin hze a cs
    rcases C.port_cases hz hin hze with rfl | rfl | rfl
    · exact .stuckE
    · rw [C.img_P]; exact .entP
    · rw [C.img_K]; exact .entK
  have hPeIn : InRep g [e, x] 1 (P e).node := Or.inl (by simp [P])
  have step : ∀ c₁ c' c₂, GR1 g e x k c₁ c' → InRep g [e, x] 1 c₁.1.node →
      Hop g orig dp wlab c₁ c₂ →
      ∃ c₂', Hops (g.replace [e, x] [.sel (!k)] [] (gbm g x k)) (origG g orig x) dp
          (wlabG g wlab x k) c' c₂' ∧
        (InRep g [e, x] 1 c₂.1.node → GR1 g e x k c₂ c₂') ∧
        (¬ InRep g [e, x] 1 c₂.1.node → c₂' = c₂) := by
    intro c₁ c' c₂ hr hin hh
    cases hr with
    | @entK a cs =>
      rcases Hop.fan_inv hh (by rw [branch_node]; exact C.hx) with ⟨b', he', hn, rfl⟩ | ⟨-, hp, -⟩
      · rw [branch_node] at he' ⊢
        rw [← branch_inj he', hdx, LStks.fz_true, LStks.note_or_true]
        have h1 := Hop.sel_aux (g := g.replace [e, x] [.sel (!k)] [] (gbm g x k))
          (orig := origG g orig x) (dp := dp) (wlab := wlabG g wlab x k) (e := A1 g.size) (acc := a)
          (cs := cs) (b := !k) hks rfl (by show origG g orig x g.size ∉ cs.orig1; rw [horn]; have := hn.1 rfl; rwa [branch_node] at this)
        have e1 : (A1 g.size).node = g.size := rfl
        rw [e1, C.get_nP, horn, hdn, LStks.fz_true] at h1
        have hl : wlabG g wlab x k (P g.size) = wlab (P x) := by unfold wlabG; rw [if_pos rfl]
        rw [hl] at h1
        obtain ⟨x1, x2⟩ := exit_of_img C.ok (GR1 g e x k) (z := g.get (P x)) (a ++ wlab (P x))
          (cs.push true (orig x, !k))
          (fun hin => R_img _ (C.wf.target_active _ C.hPx) hin
            (C.ne_e_of_target C.hPx C.Px_ne) _ _)
        exact ⟨_, .single h1, x1, fun h => x2 h⟩
      · exact absurd hp (branch_port_ne_prin _ _)
    | @entP a cs =>
      rcases Hop.fan_inv hh C.hx with ⟨b', he', -, -⟩ | ⟨-, -, -, b', cs₀, rfl, rfl⟩
      · have := congrArg Endpoint.port he'; cases b' <;> simp [P, branch, A1, A2] at this
      have e1 : (P x).node = x := rfl
      simp only [e1]
      by_cases hbk : b' = k
      · subst hbk
        rw [C.hsym]
        exact ⟨_, .refl, fun _ => .stuckE, fun h => absurd hPeIn h⟩
      · have hb : b' = !k := by cases b' <;> cases k <;> simp at hbk ⊢
        subst hb
        have h1 := Hop.sel_prin (g := g.replace [e, x] [.sel (!k)] [] (gbm g x k))
          (orig := origG g orig x) (dp := dp) (wlab := wlabG g wlab x k) (e := P g.size) (acc := a)
          (cs := cs₀) (b := !k) hks rfl hdn
        have e2 : (P g.size).node = g.size := rfl
        rw [e2, horn, C.get_nA] at h1
        have hl : wlabG g wlab x k (A1 g.size) = wlab (branch x (!k)) := by
          unfold wlabG; rw [if_neg (by simp [P, A1]), if_pos rfl]
        rw [hl] at h1
        obtain ⟨x1, x2⟩ := exit_of_img C.ok (GR1 g e x k) (z := g.get (branch x (!k)))
          (a ++ wlab (branch x (!k))) cs₀
          (fun hin => R_img _ (C.wf.target_active _ (C.hbx _)) hin
            (C.ne_e_of_target (C.hbx _) (C.bx_ne _)) _ _)
        exact ⟨_, .single h1, x1, fun h => x2 h⟩
    | stuckE => exact absurd C.he (Hop.kind_ok hh).1
  have G := replace_gadget (K := [.sel (!k)]) C.wf C.ok
    (fun i hi => by
      unfold origG; rw [if_neg (fun h => hi (Or.inr ⟨by rw [h], by rw [h]; simp⟩))])
    (fun y hy => by
      unfold wlabG
      rw [if_neg (fun h => by rw [h] at hy; exact Nat.lt_irrefl _ hy),
        if_neg (fun h => by rw [h] at hy; exact Nat.lt_irrefl _ hy)])
    (GR1 g e x k) step (fun y hya hy hin a cs => R_img _ (C.wf.target_active _ hya) hin (by
      rw [C.wf.symm _ hya]; intro h; exact hy (Or.inl (by rw [h]; simp [P]))) a cs)
  have h0 : 0 ∉ [e, x] := by
    have h1 := (nd_of_kind C.wf C.he (by simp)).2; have h2 := (nd_of_kind C.wf C.hx (by simp)).2
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨Ne.symm h1, Ne.symm h2⟩
  exact replace_RB C.wf C.ok G (fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · simp [C.he]
      · simp [C.hx]) h0 hrb

/-- **Every garbage rule except the `@` one preserves the readback.** -/
theorem garbage_RB (hg : g.WellFormed) {e : NodeId} {g' : Net} (he : g.kind e = .era)
    (h : g.garbage e = some g') (hnapp : g.kind (g.get (P e)).node ≠ .app)
    (hd1 : ∀ i, g.kind i = .fan true → dp i = true) (hdn : dp g.size = true) {u : LTerm}
    (hrb : RB g orig dp wlab (g.get (P 0)) (wlab (P 0)) {} [] u) :
    ∃ orig' dp' wlab', (∀ i, dp' i = dp i ∨ g'.kind i = .dead) ∧
      RB g' orig' dp' wlab' (g'.get (P 0)) (wlab' (P 0)) {} [] u := by
  obtain ⟨hel, he0⟩ := nd_of_kind hg he (by simp)
  have hPe : g.Active (P e) := ⟨hel, by simp [P, he, Kind.hasPort]⟩
  have hsym := hg.symm _ hPe
  have hta := hg.target_active _ hPe
  unfold garbage at h
  generalize ht : g.get (P e) = t at h hsym hta hnapp
  obtain ⟨x, q⟩ := t
  simp only at h hnapp
  split at h
  · cases h
  rename_i hc
  simp only [not_or] at hc
  obtain ⟨hq, hne⟩ := hc
  have hne' := Ne.symm hne
  have hxl := hta.1
  have hx0 : x ≠ 0 := by
    rintro rfl; have := hta.2; cases q <;> simp_all [hg.root_kind, Kind.hasPort]
  split at h <;> cases h <;> rename_i hk
  · obtain ⟨d, w, hd, r⟩ := garbageFan0_RB' (k := false) (orig := orig) (wlab := wlab)
      ⟨hg, he, hk, ht, hne, by unfold gbm; simp only [Bool.not_false]; replace_ok⟩ hdn hrb
    refine ⟨_, d, w, fun i => ?_, r⟩
    by_cases hi : i = x
    · right; subst hi; rw [elimWire_kind, replace_kind, if_neg (Nat.ne_of_lt hxl), if_pos (by simp)]
    · exact Or.inl (hd i hi)
  · obtain ⟨d, w, hd, r⟩ := garbageFan0_RB' (k := true) (orig := orig) (wlab := wlab)
      ⟨hg, he, hk, ht, hne, by unfold gbm; simp only [Bool.not_true]; replace_ok⟩ hdn hrb
    refine ⟨_, d, w, fun i => ?_, r⟩
    by_cases hi : i = x
    · right; subst hi; rw [elimWire_kind, replace_kind, if_neg (Nat.ne_of_lt hxl), if_pos (by simp)]
    · exact Or.inl (hd i hi)
  · exact ⟨_, _, _, fun _ => Or.inl rfl, garbageFan1_RB (k := false) (orig := orig) (wlab := wlab)
      ⟨hg, he, hk, ht, hne, by unfold gbm; simp only [Bool.not_false]; replace_ok⟩ (hd1 _ hk) hdn hrb⟩
  · exact ⟨_, _, _, fun _ => Or.inl rfl, garbageFan1_RB (k := true) (orig := orig) (wlab := wlab)
      ⟨hg, he, hk, ht, hne, by unfold gbm; simp only [Bool.not_true]; replace_ok⟩ (hd1 _ hk) hdn hrb⟩
  · exact ⟨_, _, _, fun _ => Or.inl rfl, garbageSel_RB hg he hk ht hne (by replace_ok) hrb⟩
  · exact absurd hk hnapp

end Net
end SL2
end LambdaEval
