import LambdaEval.Proofs.EAL1.SimAppLamBase

/-!
# `EAL1State` is preserved by `@-λ` β-contraction (`stepAppLam`)

An active pair `(a, l)` with `a : .app`, `l : .lam`, `g.get ⟨a, .prin⟩ = ⟨l, .prin⟩`, and
`⟨a, .aux1⟩` reachable from root is annihilated via `stepAppLam a l`, wiring
`a.aux1 ↔ l.aux2` (inserting `[.over α]`) and `l.aux1 ↔ a.aux2` (inserting `[.under α]`),
where `α = wlab ⟨a, .prin⟩` is the unique Lévy redex label of `(a, l)`.

All other ghosts (`K`, `d`, `dp`, `ty`, `color`) are unchanged, `u` advances to
`LTerm.lFullStep α u`, and `Done` advances to `α :: Done`.

Structure:
1. `AL.Ctx`, quad `Q`/`τ`/`hopAL`/`fol`/`FL`/`wlabAL`, `noQuadLoop`, and `f_wlab_symm`.
2. Reverse simulation (`reach_rev`, `d0_start_rev`, `fw_first_marker`, `fn_last_marker`) and
   preservation of all path invariants (`d1_exact`, `d1_conf`, `d0_balanced_lam`, `d0_balanced_app`,
   `inside_or_outside`, `fn_lam_unique`, `fn_fan_disjoint`, `cofan_disjoint`, `fan_no_zero_cycle`).
3. Forward simulation (`forward`, `readback_root`) using `AL.substEnv`, `prepend_binders_only`
   (depth-1), and `frame_and_shift_balanced` (depth-0), yielding `EAL1State.stepAppLam`.
-/

namespace LambdaEval
namespace EAL1

open Net

namespace AL

open FF (bp bp_false bp_true followLab followLab_succ followLab_zero follow_succ follow_zero)

/-! ## Section 1: Quad, Wire Labels, and Context -/

/-- The annihilated quad of `stepAppLam a l`: `{a.aux1, a.aux2, l.aux2, l.aux1}`. -/
abbrev Q (a l : NodeId) : Endpoint → Bool :=
  inQuad ⟨a, .aux1⟩ ⟨a, .aux2⟩ ⟨l, .aux2⟩ ⟨l, .aux1⟩

/-- The internal involution `a.aux1 ↔ l.aux2`, `a.aux2 ↔ l.aux1`. -/
abbrev τ (a l : NodeId) : Endpoint → Endpoint :=
  pairInv ⟨a, .aux1⟩ ⟨a, .aux2⟩ ⟨l, .aux2⟩ ⟨l, .aux1⟩

/-- Hop label for crossing a positive quad endpoint (`a.aux1 → l.aux2` or `l.aux1 → a.aux2`). -/
def hopAL (wlab : Endpoint → Label) (α : Label) (a l : NodeId) (y : Endpoint) : Label :=
  if y = ⟨a, .aux1⟩ then [.over α] ++ wlab ⟨l, .aux2⟩
  else [.under α] ++ wlab ⟨a, .aux2⟩

abbrev fol (g : Net) (a l : NodeId) : Nat → Endpoint → Endpoint :=
  follow g.get (Q a l) (τ a l)

abbrev FL (g : Net) (wlab : Endpoint → Label) (α : Label) (a l : NodeId) :
    Nat → Endpoint → Label :=
  followLab g.get (Q a l) (τ a l) (hopAL wlab α a l)

/-- Updated wire labels after `stepAppLam a l`: external negative endpoints accumulate
`FL g wlab α a l 2 e`; positive endpoints mirror their partner symmetrically. -/
def wlabAL (g : Net) (d : NodeId → Bool) (wlab : Endpoint → Label) (α : Label) (a l : NodeId) :
    Endpoint → Label := fun e =>
  if Q a l (g.get e) then
    if epPol g d e = false then wlab e ++ FL g wlab α a l 2 e
    else wlab (fol g a l 2 e) ++ FL g wlab α a l 2 (fol g a l 2 e)
  else wlab e

/-- Remove all entries for the annihilated `λ`-node `l` from a colored binder stack. -/
def dropL (l : NodeId) (cb : List (NodeId × List (Nat × Bool))) :
    List (NodeId × List (Nat × Bool)) :=
  cb.filter (fun p => p.1 != l)

@[simp] theorem dropL_nil (l : NodeId) : dropL l [] = [] := rfl

theorem dropL_cons_eq (l : NodeId) (s : List (Nat × Bool))
    (cb : List (NodeId × List (Nat × Bool))) :
    dropL l ((l, s) :: cb) = dropL l cb := by
  simp [dropL]

theorem dropL_cons_ne {l m : NodeId} (h : m ≠ l) (s : List (Nat × Bool))
    (cb : List (NodeId × List (Nat × Bool))) :
    dropL l ((m, s) :: cb) = (m, s) :: dropL l cb := by
  simp [dropL, h]

theorem mem_dropL_iff {l : NodeId} {p : NodeId × List (Nat × Bool)}
    {cb : List (NodeId × List (Nat × Bool))} :
    p ∈ dropL l cb ↔ p ∈ cb ∧ p.1 ≠ l := by
  simp [dropL]

theorem Q_iff {a l : NodeId} {z : Endpoint} :
    Q a l z = true ↔
      z = ⟨a, .aux1⟩ ∨ z = ⟨a, .aux2⟩ ∨ z = ⟨l, .aux2⟩ ∨ z = ⟨l, .aux1⟩ := by
  simp only [Q, inQuad, Bool.or_eq_true, beq_iff_eq]
  tauto

theorem Q_a1 (a l : NodeId) : Q a l ⟨a, .aux1⟩ = true := Q_iff.mpr (Or.inl rfl)
theorem Q_a2 (a l : NodeId) : Q a l ⟨a, .aux2⟩ = true := Q_iff.mpr (Or.inr (Or.inl rfl))
theorem Q_l2 (a l : NodeId) : Q a l ⟨l, .aux2⟩ = true := Q_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))
theorem Q_l1 (a l : NodeId) : Q a l ⟨l, .aux1⟩ = true := Q_iff.mpr (Or.inr (Or.inr (Or.inr rfl)))

theorem Q_false_of_node {a l : NodeId} {z : Endpoint} (h1 : z.node ≠ a) (h2 : z.node ≠ l) :
    Q a l z = false := by
  cases hq : Q a l z
  · rfl
  · rcases Q_iff.mp hq with rfl | rfl | rfl | rfl <;> simp_all

theorem τ_a1 {a l : NodeId} : τ a l ⟨a, .aux1⟩ = ⟨l, .aux2⟩ := by simp [τ, pairInv]
theorem τ_a2 {a l : NodeId} : τ a l ⟨a, .aux2⟩ = ⟨l, .aux1⟩ := by simp [τ, pairInv]
theorem τ_l2 {a l : NodeId} (hne : a ≠ l) : τ a l ⟨l, .aux2⟩ = ⟨a, .aux1⟩ := by
  simp [τ, pairInv, Ne.symm hne]
theorem τ_l1 {a l : NodeId} (hne : a ≠ l) : τ a l ⟨l, .aux1⟩ = ⟨a, .aux2⟩ := by
  simp [τ, pairInv, Ne.symm hne]

theorem hopAL_a1 (wlab : Endpoint → Label) (α : Label) (a l : NodeId) :
    hopAL wlab α a l ⟨a, .aux1⟩ = [.over α] ++ wlab ⟨l, .aux2⟩ := by
  simp [hopAL]

theorem hopAL_l1 (wlab : Endpoint → Label) (α : Label) {a l : NodeId} (hne : a ≠ l) :
    hopAL wlab α a l ⟨l, .aux1⟩ = [.under α] ++ wlab ⟨a, .aux2⟩ := by
  simp [hopAL, Ne.symm hne]

/-- Context for a reachable `@-λ` active pair `(a, l)`. -/
structure Ctx (g : Net) (K : Nat) (d dp : NodeId → Bool) (ty : Endpoint → PortType)
    (color : NodeId → Nat) (wlab : Endpoint → Label) (u : LTerm) (Done : List Label)
    (a l : NodeId) : Prop where
  hs : EAL1State g K d dp ty color wlab u Done
  ha : g.kindOf a = .app
  hl : g.kindOf l = .lam
  ne : a ≠ l
  pr : g.get ⟨a, .prin⟩ = ⟨l, .prin⟩
  hReach_a : ∃ acc cs cb inFn, RBReach g color wlab ⟨a, .aux1⟩ acc cs cb inFn

namespace Ctx

variable {g : Net} {K : Nat} {d dp : NodeId → Bool} {ty : Endpoint → PortType}
  {color : NodeId → Nat} {wlab : Endpoint → Label} {u : LTerm} {Done : List Label}
  {a l : NodeId}

abbrev α (_c : Ctx g K d dp ty color wlab u Done a l) : Label := wlab ⟨a, .prin⟩

theorem wf (c : Ctx g K d dp ty color wlab u Done a l) : g.WellFormed := c.hs.wf
theorem pol (c : Ctx g K d dp ty color wlab u Done a l) : PolNet g d := c.hs.pol
theorem typed (c : Ctx g K d dp ty color wlab u Done a l) : EAL1Typed g d dp ty := c.hs.typed

theorem lta (c : Ctx g K d dp ty color wlab u Done a l) : a < g.nodes.length :=
  c.wf.active_of_kindOf_ne_dead (by rw [c.ha]; decide)

theorem ltl (c : Ctx g K d dp ty color wlab u Done a l) : l < g.nodes.length :=
  c.wf.active_of_kindOf_ne_dead (by rw [c.hl]; decide)

theorem acta (c : Ctx g K d dp ty color wlab u Done a l) (p : Port) : g.Active ⟨a, p⟩ :=
  ⟨c.lta, by cases p <;> simp [c.ha, NodeKind.hasPort]⟩

theorem actl (c : Ctx g K d dp ty color wlab u Done a l) (p : Port) : g.Active ⟨l, p⟩ :=
  ⟨c.ltl, by cases p <;> simp [c.hl, NodeKind.hasPort]⟩

theorem pr' (c : Ctx g K d dp ty color wlab u Done a l) : g.get ⟨l, .prin⟩ = ⟨a, .prin⟩ := by
  have := c.wf.symm ⟨a, .prin⟩ (c.acta .prin); rwa [c.pr] at this

theorem isActive (c : Ctx g K d dp ty color wlab u Done a l) : g.isActivePair a l = true := by
  unfold Net.isActivePair Net.stepPair
  simp [c.ne, c.pr, c.pr', c.ha, c.hl]

theorem samed (c : Ctx g K d dp ty color wlab u Done a l) : dp a = dp l :=
  c.typed.appLam_same_depth c.isActive c.ha c.hl

theorem get_inj (c : Ctx g K d dp ty color wlab u Done a l) {x y : Endpoint}
    (hx : g.Active x) (hy : g.Active y) (h : g.get x = g.get y) : x = y := by
  rw [← c.wf.symm x hx, h, c.wf.symm y hy]

theorem pol_target (c : Ctx g K d dp ty color wlab u Done a l) {x : Endpoint}
    (hx : g.Active x) (hneg : epPol g d x = false) : epPol g d (g.get x) = true := by
  rw [c.pol x hx, hneg]; rfl

theorem actK (c : Ctx g K d dp ty color wlab u Done a l) {n : NodeId} {k : NodeKind}
    (hk : g.kindOf n = k) (hk' : k = .lam ∨ k = .app ∨ k = .fan) (p : Port) : g.Active ⟨n, p⟩ := by
  refine ⟨c.wf.active_of_kindOf_ne_dead (by rw [hk]; rcases hk' with rfl | rfl | rfl <;> decide), ?_⟩
  rw [hk]; rcases hk' with rfl | rfl | rfl <;> cases p <;> rfl

theorem rootA (c : Ctx g K d dp ty color wlab u Done a l) : g.Active ⟨0, .prin⟩ :=
  ⟨c.wf.root_pos, by simp [c.wf.root_kind, NodeKind.hasPort]⟩

theorem root_ne_a (c : Ctx g K d dp ty color wlab u Done a l) : (0 : NodeId) ≠ a := fun h => by
  have := c.ha; rw [← h, c.wf.root_kind] at this; cases this

theorem root_ne_l (c : Ctx g K d dp ty color wlab u Done a l) : (0 : NodeId) ≠ l := fun h => by
  have := c.hl; rw [← h, c.wf.root_kind] at this; cases this

theorem root_neg (c : Ctx g K d dp ty color wlab u Done a l) : epPol g d ⟨0, .prin⟩ = false := by
  simp [epPol, c.wf.root_kind]

theorem hReach_l (c : Ctx g K d dp ty color wlab u Done a l) :
    ∃ cs cb, RBReach g color wlab ⟨l, .prin⟩ c.α cs cb true := by
  obtain ⟨acc, cs, cb, inFn, hR⟩ := c.hReach_a
  have h1 := RBSub.app_fn hR c.ha rfl
  dsimp only at h1; rw [c.pr] at h1
  exact ⟨cs, cb, h1⟩

theorem redex_occurs (c : Ctx g K d dp ty color wlab u Done a l) :
    ∃ b₀, LTerm.Occurs false true (.lam c.α b₀) u := by
  obtain ⟨cs, cb, hRl⟩ := c.hReach_l
  obtain ⟨sub, hsub, hocc, _⟩ := LReadbackIn.occurs_of_rbSub hRl c.hs.readback
  cases hsub with
  | lam_prin _ _ hb => exact ⟨_, hocc⟩
  | lam_var _ hp _ => cases hp
  | _ => simp_all [c.hl]

theorem α_not_done (c : Ctx g K d dp ty color wlab u Done a l) : c.α ∉ Done := by
  obtain ⟨b₀, hred⟩ := c.redex_occurs
  exact (c.hs.wellLabeled.step_full hred).1

theorem wl' (c : Ctx g K d dp ty color wlab u Done a l) :
    LTerm.WellLabeled (c.α :: Done) (LTerm.lFullStep c.α u) := by
  obtain ⟨b₀, hred⟩ := c.redex_occurs
  exact (c.hs.wellLabeled.step_full hred).2

theorem quad_pos (c : Ctx g K d dp ty color wlab u Done a l) {z : Endpoint}
    (hq : Q a l z = true) (hp : epPol g d z = true) :
    z = ⟨a, .aux1⟩ ∨ z = ⟨l, .aux1⟩ := by
  rcases Q_iff.mp hq with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · simp [epPol, c.ha] at hp
  · simp [epPol, c.hl] at hp
  · exact Or.inr rfl

theorem outside_of_Q_false {z : Endpoint} (hq : Q a l z = false)
    (hz1 : z ≠ ⟨a, .prin⟩) (hz2 : z ≠ ⟨l, .prin⟩) : z.node ≠ a ∧ z.node ≠ l := by
  obtain ⟨n, pt⟩ := z
  constructor
  · intro hn; simp only at hn
    cases pt with
    | prin => exact hz1 (by rw [hn])
    | aux1 => rw [hn, Q_a1] at hq; cases hq
    | aux2 => rw [hn, Q_a2] at hq; cases hq
  · intro hn; simp only at hn
    cases pt with
    | prin => exact hz2 (by rw [hn])
    | aux1 => rw [hn, Q_l1] at hq; cases hq
    | aux2 => rw [hn, Q_l2] at hq; cases hq

theorem get_ne_prin (c : Ctx g K d dp ty color wlab u Done a l) {x : Endpoint} (hx : g.Active x) :
    (x ≠ ⟨l, .prin⟩ → g.get x ≠ ⟨a, .prin⟩) ∧ (x ≠ ⟨a, .prin⟩ → g.get x ≠ ⟨l, .prin⟩) := by
  constructor
  · intro hne h; have := c.wf.symm x hx; rw [h, c.pr] at this; exact hne this.symm
  · intro hne h; have := c.wf.symm x hx; rw [h, c.pr'] at this; exact hne this.symm

theorem target_outside (c : Ctx g K d dp ty color wlab u Done a l) {x : Endpoint} (hx : g.Active x)
    (h1 : x.node ≠ a) (h2 : x.node ≠ l) (hq : Q a l (g.get x) = false) :
    (g.get x).node ≠ a ∧ (g.get x).node ≠ l :=
  outside_of_Q_false hq ((c.get_ne_prin hx).1 (fun h => h2 (by rw [h])))
    ((c.get_ne_prin hx).2 (fun h => h1 (by rw [h])))

/-- The only way to arrive at `⟨l, .prin⟩` via `RBSub` (from a start ≠ `⟨l, .prin⟩`) is `app_fn`
from `⟨a, .aux1⟩`. -/
theorem into_lprin (c : Ctx g K d dp ty color wlab u Done a l) {s : Endpoint}
    {A₀ cs₀ cb₀ inFn₀ acc cs cb inFn}
    (h : RBSub g color wlab s A₀ cs₀ cb₀ inFn₀ ⟨l, .prin⟩ acc cs cb inFn)
    (hsne : s ≠ ⟨l, .prin⟩) :
    acc = c.α ∧ inFn = true ∧
      ∃ acc_a inFn_a, RBSub g color wlab s A₀ cs₀ cb₀ inFn₀ ⟨a, .aux1⟩ acc_a cs cb inFn_a := by
  generalize ht : (⟨l, .prin⟩ : Endpoint) = t at h
  cases h with
  | refl => exact absurd ht.symm hsne
  | lam_prin _ hk _ =>
    have := c.get_inj (c.actK hk (Or.inl rfl) _) (c.acta .prin) (ht.symm.trans c.pr.symm)
    simp at this
  | @app_fn e acc_a cs_a cb_a inFn_a hprev hk hp =>
    have hnd := c.get_inj (c.actK hk (Or.inr (Or.inl rfl)) _) (c.acta .prin) (ht.symm.trans c.pr.symm)
    simp only [Endpoint.mk.injEq, and_true] at hnd
    have he : e = ⟨a, .aux1⟩ := by
      obtain ⟨n, p⟩ := e; simp only at hnd hp; subst hnd hp; rfl
    subst he
    exact ⟨rfl, rfl, acc_a, inFn_a, hprev⟩
  | app_arg _ hk _ =>
    have := c.get_inj (c.actK hk (Or.inr (Or.inl rfl)) _) (c.acta .prin) (ht.symm.trans c.pr.symm)
    simp at this
  | fan_aux1 _ hk _ _ =>
    have := c.get_inj (c.actK hk (Or.inr (Or.inr rfl)) _) (c.acta .prin) (ht.symm.trans c.pr.symm)
    simp only [Endpoint.mk.injEq, and_true] at this; rw [this, c.ha] at hk; cases hk
  | fan_aux2 _ hk _ _ =>
    have := c.get_inj (c.actK hk (Or.inr (Or.inr rfl)) _) (c.acta .prin) (ht.symm.trans c.pr.symm)
    simp only [Endpoint.mk.injEq, and_true] at this; rw [this, c.ha] at hk; cases hk
  | fan_prin_false _ hk _ _ =>
    have := c.get_inj (c.actK hk (Or.inr (Or.inr rfl)) _) (c.acta .prin) (ht.symm.trans c.pr.symm)
    simp at this
  | fan_prin_true _ hk _ _ =>
    have := c.get_inj (c.actK hk (Or.inr (Or.inr rfl)) _) (c.acta .prin) (ht.symm.trans c.pr.symm)
    simp at this

theorem root_start_ne_lprin (c : Ctx g K d dp ty color wlab u Done a l) :
    g.get ⟨0, .prin⟩ ≠ ⟨l, .prin⟩ := fun h =>
  c.root_ne_a (congrArg Endpoint.node (c.get_inj c.rootA (c.acta .prin) (h.trans c.pr.symm)))

/-- Unconditional absence of quad loops: `l.aux2` never wires back to `a.aux1`, and `a.aux2`
never wires into the quad at all! -/
theorem get_l2_ne_a1 (c : Ctx g K d dp ty color wlab u Done a l) :
    g.get ⟨l, .aux2⟩ ≠ ⟨a, .aux1⟩ := by
  intro h
  obtain ⟨acc, cs, cb, inFn, hRa⟩ := c.hReach_a
  have hRl : RBReach g color wlab ⟨l, .prin⟩ c.α cs cb true := by
    have := RBSub.app_fn hRa c.ha rfl; dsimp only at this; rwa [c.pr] at this
  have hbody : RBSub g color wlab (g.get ⟨l, .aux2⟩) (wlab ⟨l, .aux2⟩) cs ((l, cs) :: cb) false
      ⟨l, .prin⟩ c.α cs ((l, cs) :: cb) true := by
    rw [h]
    have := RBSub.app_fn (g := g) (color := color) (wlab := wlab)
      (e₀ := ⟨a, .aux1⟩) (acc₀ := wlab ⟨l, .aux2⟩) (cs₀ := cs) (cb₀ := (l, cs) :: cb) (inFn₀ := false)
      .refl c.ha rfl
    dsimp only at this; rwa [c.pr] at this
  exact c.hs.no_self_lam_same_stack c.hl hRl hbody

theorem get_a2_ne_a1 (c : Ctx g K d dp ty color wlab u Done a l) :
    g.get ⟨a, .aux2⟩ ≠ ⟨a, .aux1⟩ := by
  intro h
  obtain ⟨acc, cs, cb, inFn, hRa⟩ := c.hReach_a
  have hsub : RBSub g color wlab (g.get ⟨a, .aux2⟩) (wlab ⟨a, .aux2⟩) cs cb false
      ⟨a, .aux1⟩ (wlab ⟨a, .aux2⟩) cs cb false := by rw [h]; exact .refl
  exact c.hs.no_self_app_same_stack c.ha hRa hsub

theorem get_a2_ne_l1 (c : Ctx g K d dp ty color wlab u Done a l) :
    g.get ⟨a, .aux2⟩ ≠ ⟨l, .aux1⟩ := by
  intro h
  obtain ⟨acc, cs, cb, inFn, hRa⟩ := c.hReach_a
  have hRl : RBReach g color wlab ⟨l, .prin⟩ c.α cs cb true := by
    have := RBSub.app_fn hRa c.ha rfl; dsimp only at this; rwa [c.pr] at this
  have hR_l1 : RBReach g color wlab ⟨l, .aux1⟩ (wlab ⟨a, .aux2⟩) cs cb false := by
    have := RBSub.app_arg hRa c.ha rfl; dsimp only at this; rwa [h] at this
  cases hdp : dp l with
  | false =>
    obtain ⟨u', hrb', _, _⟩ := LReadbackIn.occurs_of_rbSub hR_l1 c.hs.readback
    cases hrb' with
    | lam_var _ _ hlu =>
      obtain ⟨_, _, hmem⟩ := lookupBinder_eraseBinders_imp_cbinder hlu
      exact c.hs.d0_lam_not_mem_cb c.hl hdp hRl hmem
    | lam_prin _ hp _ => cases hp
    | _ => simp_all [c.hl]
  | true =>
    have hmem : (l, cs) ∈ cb := c.hs.d1_exact l _ cs cb false c.hl hdp hR_l1
    obtain ⟨_, _, acc', cb', inFn', _, hRl', hbody⟩ := el_global_suffix hRa l cs hmem
    have hstep := RBSub.app_fn hbody c.ha rfl
    dsimp only at hstep; rw [c.pr] at hstep
    exact c.hs.no_self_lam_same_stack c.hl hRl' hstep

/-- `g.get ⟨a, .aux2⟩` ALWAYS lies strictly outside `{a, l}`! -/
theorem a2_target_outside (c : Ctx g K d dp ty color wlab u Done a l) :
    Q a l (g.get ⟨a, .aux2⟩) = false ∧
    (g.get ⟨a, .aux2⟩).node ≠ a ∧ (g.get ⟨a, .aux2⟩).node ≠ l := by
  have hq : Q a l (g.get ⟨a, .aux2⟩) = false := by
    cases h : Q a l (g.get ⟨a, .aux2⟩)
    · rfl
    · rcases c.quad_pos h (c.pol_target (c.acta .aux2) (by simp [epPol, c.ha])) with h1 | h1
      · exact absurd h1 c.get_a2_ne_a1
      · exact absurd h1 c.get_a2_ne_l1
  refine ⟨hq, outside_of_Q_false hq ?_ ?_⟩
  · exact (c.get_ne_prin (c.acta .aux2)).1 (fun h => c.ne (congrArg Endpoint.node h))
  · exact (c.get_ne_prin (c.acta .aux2)).2 (by simp)

/-- `g.get ⟨l, .aux2⟩` is either strictly outside `{a, l}` or equal to `⟨l, .aux1⟩`. -/
theorem l2_target_cases (c : Ctx g K d dp ty color wlab u Done a l) :
    (Q a l (g.get ⟨l, .aux2⟩) = false ∧
      (g.get ⟨l, .aux2⟩).node ≠ a ∧ (g.get ⟨l, .aux2⟩).node ≠ l) ∨
    g.get ⟨l, .aux2⟩ = ⟨l, .aux1⟩ := by
  cases h : Q a l (g.get ⟨l, .aux2⟩)
  · left
    refine ⟨rfl, outside_of_Q_false h ?_ ?_⟩
    · exact (c.get_ne_prin (c.actl .aux2)).1 (by simp)
    · exact (c.get_ne_prin (c.actl .aux2)).2 (fun h' => c.ne (congrArg Endpoint.node h').symm)
  · rcases c.quad_pos h (c.pol_target (c.actl .aux2) (by simp [epPol, c.hl])) with h1 | h1
    · exact absurd h1 c.get_l2_ne_a1
    · exact Or.inr h1

theorem fol_FL_a2 (c : Ctx g K d dp ty color wlab u Done a l) :
    fol g a l 1 ⟨a, .aux2⟩ = g.get ⟨a, .aux2⟩ ∧
    FL g wlab c.α a l 1 ⟨a, .aux2⟩ = [] := by
  have hq := c.a2_target_outside.1
  constructor
  · show (if Q a l (g.get ⟨a, .aux2⟩) then _ else g.get ⟨a, .aux2⟩) = g.get ⟨a, .aux2⟩
    rw [hq]; rfl
  · show (if Q a l (g.get ⟨a, .aux2⟩) then _ else []) = []
    rw [hq]; rfl

theorem fol_FL_l2_ext (c : Ctx g K d dp ty color wlab u Done a l)
    (hq : Q a l (g.get ⟨l, .aux2⟩) = false) :
    fol g a l 1 ⟨l, .aux2⟩ = g.get ⟨l, .aux2⟩ ∧
    FL g wlab c.α a l 1 ⟨l, .aux2⟩ = [] := by
  constructor
  · show (if Q a l (g.get ⟨l, .aux2⟩) then _ else g.get ⟨l, .aux2⟩) = g.get ⟨l, .aux2⟩
    rw [hq]; rfl
  · show (if Q a l (g.get ⟨l, .aux2⟩) then _ else []) = []
    rw [hq]; rfl

theorem fol_FL_l2_l1 (c : Ctx g K d dp ty color wlab u Done a l)
    (hl1 : g.get ⟨l, .aux2⟩ = ⟨l, .aux1⟩) :
    fol g a l 1 ⟨l, .aux2⟩ = g.get ⟨a, .aux2⟩ ∧
    FL g wlab c.α a l 1 ⟨l, .aux2⟩ = [.under c.α] ++ wlab ⟨a, .aux2⟩ := by
  constructor
  · show (if Q a l (g.get ⟨l, .aux2⟩) then _ else _) = g.get ⟨a, .aux2⟩
    rw [hl1, Q_l1, τ_l1 c.ne]; rfl
  · show (if Q a l (g.get ⟨l, .aux2⟩) then _ else _) = [.under c.α] ++ wlab ⟨a, .aux2⟩
    rw [hl1, Q_l1, hopAL_l1 wlab c.α c.ne]; simp [followLab]

theorem fol_FL_of_ext (c : Ctx g K d dp ty color wlab u Done a l) {x : Endpoint} {n : Nat}
    (hq : Q a l (g.get x) = false) :
    fol g a l (n + 1) x = g.get x ∧ FL g wlab c.α a l (n + 1) x = [] := by
  constructor
  · show (if Q a l (g.get x) then _ else g.get x) = g.get x; rw [hq]; rfl
  · show (if Q a l (g.get x) then _ else []) = []; rw [hq]; rfl

theorem fol_FL_of_a1 (c : Ctx g K d dp ty color wlab u Done a l) {x : Endpoint}
    (hx : g.get x = ⟨a, .aux1⟩) :
    fol g a l 2 x = fol g a l 1 ⟨l, .aux2⟩ ∧
    FL g wlab c.α a l 2 x = [.over c.α] ++ wlab ⟨l, .aux2⟩ ++ FL g wlab c.α a l 1 ⟨l, .aux2⟩ := by
  constructor
  · show (if Q a l (g.get x) then _ else _) = _
    rw [hx, Q_a1, τ_a1]; rfl
  · show (if Q a l (g.get x) then _ else _) = _
    rw [hx, Q_a1, τ_a1, hopAL_a1]; simp

theorem fol_FL_of_l1 (c : Ctx g K d dp ty color wlab u Done a l) {x : Endpoint}
    (hx : g.get x = ⟨l, .aux1⟩) :
    fol g a l 2 x = g.get ⟨a, .aux2⟩ ∧
    FL g wlab c.α a l 2 x = [.under c.α] ++ wlab ⟨a, .aux2⟩ := by
  constructor
  · show (if Q a l (g.get x) then _ else _) = _
    rw [hx, Q_l1, τ_l1 c.ne]; simp only [↓reduceIte]; exact c.fol_FL_a2.1
  · show (if Q a l (g.get x) then _ else _) = _
    rw [hx, Q_l1, τ_l1 c.ne, hopAL_l1 wlab c.α c.ne]; simp only [↓reduceIte]
    have h2 : followLab g.get (Q a l) (τ a l) (hopAL wlab c.α a l) 1 ⟨a, .aux2⟩ = [] := c.fol_FL_a2.2
    rw [h2, List.append_nil]

/-! ### The new net `g.stepAppLam a l` -/

def spec (c : Ctx g K d dp ty color wlab u Done a l) : AnnihSpec g (g.stepAppLam a l) a l :=
  annihilate2_spec c.wf c.ne (Or.inr (Or.inl c.ha)) (Or.inl c.hl) c.pr
    (p1 := ⟨a, .aux1⟩) (p2 := ⟨a, .aux2⟩) (q1 := ⟨l, .aux2⟩) (q2 := ⟨l, .aux1⟩)
    (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)

theorem kind' (c : Ctx g K d dp ty color wlab u Done a l) {i : NodeId} (h1 : i ≠ a) (h2 : i ≠ l) :
    (g.stepAppLam a l).kindOf i = g.kindOf i := by
  rw [c.spec.kind_eq i]; simp [h1, h2]

theorem live (c : Ctx g K d dp ty color wlab u Done a l) {i : NodeId}
    (h : (g.stepAppLam a l).kindOf i ≠ .dead) :
    i ≠ a ∧ i ≠ l ∧ (g.stepAppLam a l).kindOf i = g.kindOf i := by
  have hk := c.spec.kind_eq i
  have h1 : i ≠ a := fun he => by subst he; simp at hk; exact h hk
  have h2 : i ≠ l := fun he => by subst he; simp at hk; exact h hk
  exact ⟨h1, h2, by simpa [h1, h2] using hk⟩

theorem active' (c : Ctx g K d dp ty color wlab u Done a l) {e : Endpoint} :
    (g.stepAppLam a l).Active e ↔ (e.node ≠ a ∧ e.node ≠ l ∧ g.Active e) :=
  c.spec.active_iff e

theorem get' (c : Ctx g K d dp ty color wlab u Done a l) {e : Endpoint}
    (he : (g.stepAppLam a l).Active e) :
    (g.stepAppLam a l).get e = fol g a l 2 e :=
  c.spec.get_eq e he

theorem wf' (c : Ctx g K d dp ty color wlab u Done a l) : (g.stepAppLam a l).WellFormed :=
  stepAppLam_wellFormed c.wf c.ne c.ha c.hl c.pr

theorem pol' (c : Ctx g K d dp ty color wlab u Done a l) : PolNet (g.stepAppLam a l) d :=
  PolNet.stepAppLam c.wf c.pol c.isActive c.ha c.hl

theorem typed' (c : Ctx g K d dp ty color wlab u Done a l) : EAL1Typed (g.stepAppLam a l) d dp ty :=
  EAL1Typed.stepAppLam c.wf c.typed c.isActive c.ha c.hl

theorem epPol' (c : Ctx g K d dp ty color wlab u Done a l) {e : Endpoint}
    (h1 : e.node ≠ a) (h2 : e.node ≠ l) :
    epPol (g.stepAppLam a l) d e = epPol g d e :=
  epPol_eq_of_kind_dir (c.kind' h1 h2) (fun _ => rfl)

/-- Symmetry of `wlabAL` on every active edge of `g.stepAppLam a l`. -/
theorem f_wlab_symm (c : Ctx g K d dp ty color wlab u Done a l) :
    ∀ e, (g.stepAppLam a l).Active e →
      wlabAL g d wlab c.α a l ((g.stepAppLam a l).get e) = wlabAL g d wlab c.α a l e := by
  have symm_neg : ∀ x, (g.stepAppLam a l).Active x → epPol g d x = false →
      wlabAL g d wlab c.α a l ((g.stepAppLam a l).get x) = wlabAL g d wlab c.α a l x := by
    intro x hx' hneg
    obtain ⟨h1, h2, hx⟩ := c.active'.mp hx'
    have hy' : (g.stepAppLam a l).Active ((g.stepAppLam a l).get x) := c.wf'.target_active x hx'
    obtain ⟨hy1, hy2, hy⟩ := c.active'.mp hy'
    have hpy : epPol g d ((g.stepAppLam a l).get x) = true := by
      have h := c.pol' x hx'
      rw [c.epPol' hy1 hy2, c.epPol' h1 h2, hneg] at h
      exact h
    have hfol_back : fol g a l 2 ((g.stepAppLam a l).get x) = x := by
      rw [← c.get' hy', c.wf'.symm x hx']
    have hget_x := c.get' hx'
    cases hqx : Q a l (g.get x) with
    | false =>
      have hy_eq : (g.stepAppLam a l).get x = g.get x := by
        rw [hget_x, (c.fol_FL_of_ext (n := 1) hqx).1]
      have hqy : Q a l (g.get ((g.stepAppLam a l).get x)) = false := by
        rw [hy_eq, c.wf.symm x hx]; exact Q_false_of_node h1 h2
      simp only [wlabAL, hqx, hqy, Bool.false_eq_true, ↓reduceIte]
      rw [hy_eq, c.hs.wlab_symm x hx]
    | true =>
      have hqy : Q a l (g.get ((g.stepAppLam a l).get x)) = true := by
        rcases c.quad_pos hqx (c.pol_target hx hneg) with hxa | hxl
        · rw [hget_x, (c.fol_FL_of_a1 hxa).1]
          rcases c.l2_target_cases with ⟨hql2, _, _⟩ | hl1
          · rw [(c.fol_FL_l2_ext hql2).1, c.wf.symm _ (c.actl .aux2)]; exact Q_l2 a l
          · rw [(c.fol_FL_l2_l1 hl1).1, c.wf.symm _ (c.acta .aux2)]; exact Q_a2 a l
        · rw [hget_x, (c.fol_FL_of_l1 hxl).1, c.wf.symm _ (c.acta .aux2)]; exact Q_a2 a l
      simp only [wlabAL, hqx, hqy, hneg, hpy, Bool.true_eq_false, ↓reduceIte, hfol_back]
  intro e he'
  obtain ⟨h1, h2, he⟩ := c.active'.mp he'
  cases hp : epPol g d e with
  | false => exact symm_neg e he' hp
  | true =>
    have hy' := c.wf'.target_active e he'
    obtain ⟨hy1, hy2, _⟩ := c.active'.mp hy'
    have hny : epPol g d ((g.stepAppLam a l).get e) = false := by
      have h := c.pol' e he'
      rw [c.epPol' hy1 hy2, c.epPol' h1 h2, hp] at h
      exact h
    have hsym := symm_neg ((g.stepAppLam a l).get e) hy' hny
    rw [c.wf'.symm e he'] at hsym
    exact hsym.symm

theorem wlabAL_ext (c : Ctx g K d dp ty color wlab u Done a l) {x : Endpoint}
    (hq : Q a l (g.get x) = false) :
    wlabAL g d wlab c.α a l x = wlab x := by
  simp [wlabAL, hq]

theorem wlabAL_neg (c : Ctx g K d dp ty color wlab u Done a l) {x : Endpoint}
    (hneg : epPol g d x = false) (hq : Q a l (g.get x) = true) :
    wlabAL g d wlab c.α a l x = wlab x ++ FL g wlab c.α a l 2 x := by
  simp [wlabAL, hq, hneg]

/-- For any external negative endpoint `x`, crossing `x → g'.get x` falls into exactly 4 cases:
untouched, 1-hop over (`a.aux1 → l.aux2`), 2-hop over+under (`a.aux1 → l.aux2 = l.aux1 → a.aux2`),
or 1-hop under (`l.aux1 → a.aux2`). -/
theorem wire_cases (c : Ctx g K d dp ty color wlab u Done a l) {x : Endpoint}
    (hx : g.Active x) (h1 : x.node ≠ a) (h2 : x.node ≠ l) (hneg : epPol g d x = false) :
    (Q a l (g.get x) = false ∧ (g.get x).node ≠ a ∧ (g.get x).node ≠ l ∧
      (g.stepAppLam a l).get x = g.get x ∧ wlabAL g d wlab c.α a l x = wlab x) ∨
    (g.get x = ⟨a, .aux1⟩ ∧ Q a l (g.get ⟨l, .aux2⟩) = false ∧
      (g.get ⟨l, .aux2⟩).node ≠ a ∧ (g.get ⟨l, .aux2⟩).node ≠ l ∧
      (g.stepAppLam a l).get x = g.get ⟨l, .aux2⟩ ∧
      wlabAL g d wlab c.α a l x = wlab x ++ [.over c.α] ++ wlab ⟨l, .aux2⟩) ∨
    (g.get x = ⟨a, .aux1⟩ ∧ g.get ⟨l, .aux2⟩ = ⟨l, .aux1⟩ ∧
      (g.stepAppLam a l).get x = g.get ⟨a, .aux2⟩ ∧
      wlabAL g d wlab c.α a l x =
        wlab x ++ [.over c.α] ++ wlab ⟨l, .aux2⟩ ++ [.under c.α] ++ wlab ⟨a, .aux2⟩) ∨
    (g.get x = ⟨l, .aux1⟩ ∧
      (g.stepAppLam a l).get x = g.get ⟨a, .aux2⟩ ∧
      wlabAL g d wlab c.α a l x = wlab x ++ [.under c.α] ++ wlab ⟨a, .aux2⟩) := by
  have hx' : (g.stepAppLam a l).Active x := c.active'.mpr ⟨h1, h2, hx⟩
  rw [c.get' hx']
  cases hq : Q a l (g.get x) with
  | false =>
    left
    obtain ⟨o1, o2⟩ := c.target_outside hx h1 h2 hq
    exact ⟨rfl, o1, o2, (c.fol_FL_of_ext (n := 1) hq).1, c.wlabAL_ext hq⟩
  | true =>
    rw [c.wlabAL_neg hneg hq]
    rcases c.quad_pos hq (c.pol_target hx hneg) with hxa | hxl
    · obtain ⟨hf, hl⟩ := c.fol_FL_of_a1 hxa
      rw [hf, hl]
      rcases c.l2_target_cases with ⟨hql2, o1, o2⟩ | hl1
      · right; left
        obtain ⟨hf2, hl2⟩ := c.fol_FL_l2_ext hql2
        rw [hf2, hl2, List.append_nil]
        exact ⟨hxa, hql2, o1, o2, rfl, by simp [List.append_assoc]⟩
      · right; right; left
        obtain ⟨hf2, hl2⟩ := c.fol_FL_l2_l1 hl1
        rw [hf2, hl2]
        exact ⟨hxa, hl1, rfl, by simp [List.append_assoc]⟩
    · right; right; right
      obtain ⟨hf, hl⟩ := c.fol_FL_of_l1 hxl
      rw [hf, hl]
      exact ⟨hxl, rfl, by simp [List.append_assoc]⟩

end Ctx

/-! ## Section 2: Reverse Simulation & Path Invariants -/

section Reverse

variable {g : Net} {K : Nat} {d dp : NodeId → Bool} {ty : Endpoint → PortType}
  {color : NodeId → Nat} {wlab : Endpoint → Label} {u : LTerm} {Done : List Label}
  {a l : NodeId}

/-- Depth-0 `a, l`: neither `⟨a, .aux1⟩`, `⟨l, .prin⟩`, nor `⟨l, .aux1⟩` is ever reached inside
`a`'s argument `g.get ⟨a, .aux2⟩`, and `l` is never in `cb` at `⟨a, .aux1⟩`. -/
theorem d0_arg_clean (c : Ctx g K d dp ty color wlab u Done a l) (hdpl : dp l = false)
    {acc_a cs_a cb_a inFn_a} (hRa : RBReach g color wlab ⟨a, .aux1⟩ acc_a cs_a cb_a inFn_a)
    {e acc cs cb inFn}
    (hsub : RBSub g color wlab (g.get ⟨a, .aux2⟩) (wlab ⟨a, .aux2⟩) cs_a cb_a false e acc cs cb inFn) :
    e ≠ ⟨a, .aux1⟩ ∧ e ≠ ⟨l, .prin⟩ ∧ e ≠ ⟨l, .aux1⟩ ∧ l ∉ cb.map Prod.fst := by
  have hdpa : dp a = false := c.samed.trans hdpl
  have hRl : RBReach g color wlab ⟨l, .prin⟩ c.α cs_a cb_a true := by
    have := RBSub.app_fn hRa c.ha rfl; dsimp only at this; rwa [c.pr] at this
  have hnot_cba : l ∉ cb_a.map Prod.fst := c.hs.d0_lam_not_mem_cb c.hl hdpl hRl
  have hne_a1 : e ≠ ⟨a, .aux1⟩ := fun he =>
    c.hs.d0_app_acyclic c.ha hdpa hRa (he ▸ hsub)
  have hne_lp : e ≠ ⟨l, .prin⟩ := by
    intro he
    have hstart_ne : g.get ⟨a, .aux2⟩ ≠ ⟨l, .prin⟩ :=
      fun h => c.a2_target_outside.2.2 (congrArg Endpoint.node h)
    obtain ⟨_, _, _, _, hsub_a⟩ := c.into_lprin (he ▸ hsub) hstart_ne
    exact c.hs.d0_app_acyclic c.ha hdpa hRa hsub_a
  have hnot_cb : l ∉ cb.map Prod.fst := by
    intro hmem
    obtain ⟨⟨m, st⟩, hmem', rfl⟩ := List.mem_map.mp hmem
    rcases FL.el_rel hsub m st hmem' with h1 | ⟨_, _, _, hsub_l⟩
    · exact hnot_cba (List.mem_map.mpr ⟨(m, st), h1, rfl⟩)
    · have hstart_ne : g.get ⟨a, .aux2⟩ ≠ ⟨m, .prin⟩ :=
        fun h => c.a2_target_outside.2.2 (congrArg Endpoint.node h)
      obtain ⟨_, _, _, _, hsub_a⟩ := c.into_lprin hsub_l hstart_ne
      exact c.hs.d0_app_acyclic c.ha hdpa hRa hsub_a
  have hne_l1 : e ≠ ⟨l, .aux1⟩ := by
    intro he
    have hR_l1 : RBReach g color wlab ⟨l, .aux1⟩ acc cs cb inFn :=
      RBSub.trans hRa (RBSub.trans (RBSub.app_arg .refl c.ha rfl) (he ▸ hsub))
    obtain ⟨_, hrb', _, _⟩ := LReadbackIn.occurs_of_rbSub hR_l1 c.hs.readback
    cases hrb' with
    | lam_var _ _ hlu =>
      obtain ⟨_, _, hmem⟩ := lookupBinder_eraseBinders_imp_cbinder hlu
      exact hnot_cb hmem
    | lam_prin _ hp _ => cases hp
    | _ => simp_all [c.hl]
  exact ⟨hne_a1, hne_lp, hne_l1, hnot_cb⟩

/-- Depth-0 `a, l`: no color in `extra` (pushed between `⟨l, .prin⟩` and `⟨l, .aux1⟩`) is ever
pushed inside `a`'s argument `g.get ⟨a, .aux2⟩`. -/
theorem d0_extra_disjoint_arg (c : Ctx g K d dp ty color wlab u Done a l) (hdpl : dp l = false)
    {acc_a cs_a cb_a inFn_a} (hRa : RBReach g color wlab ⟨a, .aux1⟩ acc_a cs_a cb_a inFn_a)
    {acc_l1 cs_l1 cb_l1 inFn_l1 extra}
    (hRl1 : RBReach g color wlab ⟨l, .aux1⟩ acc_l1 cs_l1 cb_l1 inFn_l1)
    (hlook : lookupCBinder l cs_l1 cb_l1 = some cs_a)
    (hcs_l1 : cs_l1 = extra ++ cs_a)
    {e acc cs cb inFn}
    (hsub : RBSub g color wlab (g.get ⟨a, .aux2⟩) (wlab ⟨a, .aux2⟩) cs_a cb_a false e acc cs cb inFn)
    (hkf : g.kindOf e.node = .fan) (hpf : e.port = .aux1 ∨ e.port = .aux2) :
    color e.node ∉ extra.map Prod.fst := by
  intro hmem
  have hcol_lt : color e.node < K := c.hs.color_lt e.node hkf
  rcases c.hs.inside_or_outside l (color e.node) c.hl hdpl hcol_lt with hIn | hOut
  · have hRe : RBReach g color wlab e acc cs cb inFn :=
      RBSub.trans hRa (RBSub.trans (RBSub.app_arg .refl c.ha rfl) hsub)
    have hmem_l : l ∈ cb.map Prod.fst := hIn e acc cs cb inFn hRe hkf hpf rfl
    exact (d0_arg_clean c hdpl hRa hsub).2.2.2 hmem_l
  · exact hOut acc_l1 cs_l1 cb_l1 inFn_l1 cs_a extra hRl1 hlook hcs_l1 hmem

/-- Every endpoint reached by `RBSub` from an active `+`-endpoint is active and `+`. -/
theorem RBSub.active_pol {g : Net} {d : NodeId → Bool} {color : NodeId → Nat}
    {wlab : Endpoint → Label} (hWF : g.WellFormed) (hpol : PolNet g d)
    {e₀ acc₀ cs₀ cb₀ inFn₀ e acc cs cb inFn}
    (hsub : RBSub g color wlab e₀ acc₀ cs₀ cb₀ inFn₀ e acc cs cb inFn)
    (he₀ : g.Active e₀) (hp₀ : epPol g d e₀ = true) :
    g.Active e ∧ epPol g d e = true := by
  induction hsub with
  | refl => exact ⟨he₀, hp₀⟩
  | @lam_prin e' _ _ _ _ _ hk _ ih =>
    have hact : g.Active ⟨e'.node, .aux2⟩ := ⟨ih.1.1, by simp [hk, NodeKind.hasPort]⟩
    exact ⟨hWF.target_active _ hact, by rw [hpol _ hact]; simp [epPol, hk]⟩
  | @app_fn e' _ _ _ _ _ hk _ ih =>
    have hact : g.Active ⟨e'.node, .prin⟩ := ⟨ih.1.1, by simp [hk, NodeKind.hasPort]⟩
    exact ⟨hWF.target_active _ hact, by rw [hpol _ hact]; simp [epPol, hk]⟩
  | @app_arg e' _ _ _ _ _ hk _ ih =>
    have hact : g.Active ⟨e'.node, .aux2⟩ := ⟨ih.1.1, by simp [hk, NodeKind.hasPort]⟩
    exact ⟨hWF.target_active _ hact, by rw [hpol _ hact]; simp [epPol, hk]⟩
  | @fan_aux1 e' _ _ _ _ _ hk hp _ ih =>
    have hd : d e'.node = true := by have h := ih.2; unfold epPol at h; rw [hk, hp] at h; exact h
    have hact : g.Active ⟨e'.node, .prin⟩ := ⟨ih.1.1, by simp [hk, NodeKind.hasPort]⟩
    exact ⟨hWF.target_active _ hact, by rw [hpol _ hact]; simp [epPol, hk, hd]⟩
  | @fan_aux2 e' _ _ _ _ _ hk hp _ ih =>
    have hd : d e'.node = true := by have h := ih.2; unfold epPol at h; rw [hk, hp] at h; exact h
    have hact : g.Active ⟨e'.node, .prin⟩ := ⟨ih.1.1, by simp [hk, NodeKind.hasPort]⟩
    exact ⟨hWF.target_active _ hact, by rw [hpol _ hact]; simp [epPol, hk, hd]⟩
  | @fan_prin_false e' _ _ _ _ _ _ hk hp _ ih =>
    have hd : d e'.node = false := by
      have h := ih.2; unfold epPol at h; rw [hk, hp] at h
      cases h1 : d e'.node <;> simp_all
    have hact : g.Active ⟨e'.node, .aux1⟩ := ⟨ih.1.1, by simp [hk, NodeKind.hasPort]⟩
    exact ⟨hWF.target_active _ hact, by rw [hpol _ hact]; simp [epPol, hk, hd]⟩
  | @fan_prin_true e' _ _ _ _ _ _ hk hp _ ih =>
    have hd : d e'.node = false := by
      have h := ih.2; unfold epPol at h; rw [hk, hp] at h
      cases h1 : d e'.node <;> simp_all
    have hact : g.Active ⟨e'.node, .aux2⟩ := ⟨ih.1.1, by simp [hk, NodeKind.hasPort]⟩
    exact ⟨hWF.target_active _ hact, by rw [hpol _ hact]; simp [epPol, hk, hd]⟩

theorem RBReach.active_pol {g : Net} {d : NodeId → Bool} {color : NodeId → Nat}
    {wlab : Endpoint → Label} (hWF : g.WellFormed) (hpol : PolNet g d)
    {e acc cs cb inFn} (hR : RBReach g color wlab e acc cs cb inFn) :
    g.Active e ∧ epPol g d e = true := by
  have hr : g.Active ⟨0, .prin⟩ := ⟨hWF.root_pos, by simp [hWF.root_kind, NodeKind.hasPort]⟩
  exact RBSub.active_pol hWF hpol hR (hWF.target_active _ hr)
    (by rw [hpol _ hr]; simp [epPol, hWF.root_kind])

/-- Depth-0 `lam` `m` has at most one entry with key `m` in `cb` at any reachable endpoint. -/
theorem d0_lam_cb_unique (c : Ctx g K d dp ty color wlab u Done a l)
    {m : NodeId} (hm : g.kindOf m = .lam) (hdm : dp m = false)
    {e acc cs cb inFn} (hR : RBReach g color wlab e acc cs cb inFn)
    {s₁ s₂} (h1 : (m, s₁) ∈ cb) (h2 : (m, s₂) ∈ cb) : s₁ = s₂ := by
  induction hR with
  | refl => cases h1
  | @lam_prin e' acc' cs' cb' inFn' hprev hk hp ih =>
    rcases List.mem_cons.mp h1 with h1' | h1' <;> rcases List.mem_cons.mp h2 with h2' | h2'
    · obtain ⟨_, h1b⟩ := Prod.mk.inj h1'
      obtain ⟨_, h2b⟩ := Prod.mk.inj h2'
      exact h1b.trans h2b.symm
    · obtain ⟨h1a, _⟩ := Prod.mk.inj h1'
      have he : e' = ⟨m, .prin⟩ := by
        obtain ⟨n, p⟩ := e'; simp only at h1a hp; subst h1a hp; rfl
      exact absurd (List.mem_map.mpr ⟨(m, s₂), h2', rfl⟩)
        (c.hs.d0_lam_not_mem_cb hm hdm (he ▸ hprev))
    · obtain ⟨h2a, _⟩ := Prod.mk.inj h2'
      have he : e' = ⟨m, .prin⟩ := by
        obtain ⟨n, p⟩ := e'; simp only at h2a hp; subst h2a hp; rfl
      exact absurd (List.mem_map.mpr ⟨(m, s₁), h1', rfl⟩)
        (c.hs.d0_lam_not_mem_cb hm hdm (he ▸ hprev))
    · exact ih h1' h2'
  | app_fn _ _ _ ih => exact ih h1 h2
  | app_arg _ _ _ ih => exact ih h1 h2
  | fan_aux1 _ _ _ _ ih => exact ih h1 h2
  | fan_aux2 _ _ _ _ ih => exact ih h1 h2
  | fan_prin_false _ _ _ _ ih => exact ih h1 h2
  | fan_prin_true _ _ _ _ ih => exact ih h1 h2

theorem lookupCBinder_mem {m : NodeId} {cs csLam : List (Nat × Bool)}
    {cb : List (NodeId × List (Nat × Bool))}
    (h : lookupCBinder m cs cb = some csLam) : (m, csLam) ∈ cb := by
  induction cb with
  | nil => simp [lookupCBinder] at h
  | cons hd tl ih =>
    obtain ⟨m', st⟩ := hd
    simp only [lookupCBinder] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨hca, _⟩ := hc; subst hca; simp
    · exact List.mem_cons_of_mem _ (ih h)

theorem lookupCBinder_eq_of_unique {m : NodeId} {cs csLam : List (Nat × Bool)}
    {cb : List (NodeId × List (Nat × Bool))}
    (hmem : (m, csLam) ∈ cb)
    (hsuf : (csLam.map Prod.snd).isSuffixOf (cs.map Prod.snd) = true)
    (huniq : ∀ s, (m, s) ∈ cb → s = csLam) :
    lookupCBinder m cs cb = some csLam := by
  induction cb with
  | nil => cases hmem
  | cons hd tl ih =>
    obtain ⟨m', st⟩ := hd
    simp only [lookupCBinder]
    rcases List.mem_cons.mp hmem with heq | htl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      simp [hsuf]
    · by_cases hmeq : m' = m
      · subst hmeq
        have hst : st = csLam := huniq st (List.mem_cons_self ..)
        subst hst
        simp [hsuf]
      · have hc : (m' == m && (st.map Prod.snd).isSuffixOf (cs.map Prod.snd)) = false := by
          simp [hmeq]
        simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact ih htl (fun s hs => huniq s (List.mem_cons_of_mem _ hs))

theorem lookupCBinder_append_left_none {m : NodeId} {cs : List (Nat × Bool)}
    {cb₁ cb₂ : List (NodeId × List (Nat × Bool))}
    (hnot : m ∉ cb₁.map Prod.fst) :
    lookupCBinder m cs (cb₁ ++ cb₂) = lookupCBinder m cs cb₂ := by
  induction cb₁ with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨m', st⟩ := hd
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp only [List.cons_append, lookupCBinder]
    have hc : (m' == m && (st.map Prod.snd).isSuffixOf (cs.map Prod.snd)) = false := by
      simp [Ne.symm hnot.1]
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact ih hnot.2

theorem lookupCBinder_append_left_some {m : NodeId} {cs csLam : List (Nat × Bool)}
    {cb₁ cb₂ : List (NodeId × List (Nat × Bool))}
    (h : lookupCBinder m cs cb₁ = some csLam) :
    lookupCBinder m cs (cb₁ ++ cb₂) = some csLam := by
  induction cb₁ with
  | nil => simp [lookupCBinder] at h
  | cons hd tl ih =>
    obtain ⟨m', st⟩ := hd
    simp only [lookupCBinder] at h
    simp only [List.cons_append, lookupCBinder]
    split at h
    · rename_i hc; simp only [hc, ↓reduceIte]; exact h
    · rename_i hc; simp only [hc]; exact ih h

/-- Reverse simulation state for an `RBReach` in `g.stepAppLam a l`:
- Mode 0 (`d1` always, or `d0` before crossing `l.aux1 → a.aux2`): exact same stack `cs' = cs`,
  `dropL l cb ⊆ cb'`.
- Mode 1 (`d0` only, inside spliced `a.aux2`): `cs' = q ++ extra ++ cs_a`, `cs = q ++ cs_a`,
  `cb = cb_in ++ cb_a`, `cb' = cb_in' ++ cb_l1'`, with `cb_in'` matching `cb_in` framed by `extra`
  and `dropL l cb_a ⊆ cb_l1'`. -/
inductive RevState (g : Net) (dp : NodeId → Bool) (color : NodeId → Nat) (wlab : Endpoint → Label)
    (a l : NodeId) (e' : Endpoint) (cs' : List (Nat × Bool))
    (cb' : List (NodeId × List (Nat × Bool))) : Prop where
  | mode0 {acc cb inFn} :
      e'.node ≠ a → e'.node ≠ l →
      RBReach g color wlab e' acc cs' cb inFn →
      (∀ p ∈ cb, p.1 ≠ l → p ∈ cb') →
      (dp l = false → ∀ m s, dp m = false → (m, s) ∈ cb' → (m, s) ∈ cb) →
      RevState g dp color wlab a l e' cs' cb'
  | mode1 {acc_a cs_a cb_a inFn_a extra cb_l1' acc_l1 cb_l1 inFn_l1 q acc cb_in cb_in' inFn} :
      dp l = false →
      e'.node ≠ a → e'.node ≠ l →
      cs' = q ++ extra ++ cs_a →
      cb' = cb_in' ++ cb_l1' →
      RBReach g color wlab ⟨a, .aux1⟩ acc_a cs_a cb_a inFn_a →
      RBReach g color wlab ⟨l, .aux1⟩ acc_l1 (extra ++ cs_a) cb_l1 inFn_l1 →
      lookupCBinder l (extra ++ cs_a) cb_l1 = some cs_a →
      (∀ p ∈ cb_a, p.1 ≠ l → p ∈ cb_l1') →
      (∀ p ∈ cb_a, p ∈ cb_l1) →
      RBSub g color wlab (g.get ⟨a, .aux2⟩) (wlab ⟨a, .aux2⟩) cs_a cb_a false
        e' acc (q ++ cs_a) (cb_in ++ cb_a) inFn →
      (∀ m qm, (m, qm ++ cs_a) ∈ cb_in → (m, qm ++ extra ++ cs_a) ∈ cb_in') →
      (∀ p ∈ cb_in, ∃ qm, p.2 = qm ++ cs_a) →
      (∀ m s, dp m = false → (m, s) ∈ cb_in' → ∃ qm, (m, qm ++ cs_a) ∈ cb_in ∧ s = qm ++ extra ++ cs_a) →
      (∀ m s, dp m = false → (m, s) ∈ cb_l1' → (m, s) ∈ cb_l1) →
      RevState g dp color wlab a l e' cs' cb'

/-- Helper: in `g`, for depth-0 `l`, any `RBReach` at `⟨l, .aux1⟩` has a unique `(l, cs_a) ∈ cb`
matching `lookupCBinder`, coming from a reachable `⟨a, .aux1⟩` with `cs = extra ++ cs_a`. -/
theorem d0_laux1_info (c : Ctx g K d dp ty color wlab u Done a l) (hdpl : dp l = false)
    {acc cs cb inFn} (hR : RBReach g color wlab ⟨l, .aux1⟩ acc cs cb inFn) :
    ∃ extra acc_a cs_a cb_a inFn_a pre,
      cs = extra ++ cs_a ∧
      cb = pre ++ (l, cs_a) :: cb_a ∧
      lookupCBinder l cs cb = some cs_a ∧
      RBReach g color wlab ⟨a, .aux1⟩ acc_a cs_a cb_a inFn_a := by
  obtain ⟨u', hrb', _, _⟩ := LReadbackIn.occurs_of_rbSub hR c.hs.readback
  cases hrb' with
  | lam_var _ _ hlu =>
    obtain ⟨cs_a, hlook, _⟩ := lookupBinder_eraseBinders_imp_cbinder hlu
    have hmem_cb : (l, cs_a) ∈ cb := lookupCBinder_mem hlook
    obtain ⟨_, pre, acc_l, cb_a, inFn_l, hcb, hRl, hbody⟩ := el_global_suffix hR l cs_a hmem_cb
    obtain ⟨extra, hcs⟩ := c.hs.d0_balanced_lam l acc_l cs_a cb_a inFn_l ⟨l, .aux1⟩ acc cs cb inFn
      c.hl hdpl hRl hbody
    obtain ⟨_, _, acc_a, inFn_a, hRa⟩ := c.into_lprin hRl c.root_start_ne_lprin
    exact ⟨extra, acc_a, cs_a, cb_a, inFn_a, pre, hcs, hcb, hlook, hRa⟩
  | lam_prin _ hp _ => cases hp
  | _ => simp_all [c.hl]

/-- Crossing an external negative wire `x` from Mode 0 updates `RevState`! -/
theorem step_wire_mode0 (c : Ctx g K d dp ty color wlab u Done a l)
    {x : Endpoint} (hx : g.Active x) (h1 : x.node ≠ a) (h2 : x.node ≠ l)
    (hneg : epPol g d x = false)
    {P cs cb inFn cb'}
    (hR : RBReach g color wlab (g.get x) (P ++ wlab x) cs cb inFn)
    (hsub_cb : ∀ p ∈ cb, p.1 ≠ l → p ∈ cb')
    (hd0_cb : dp l = false → ∀ m s, dp m = false → (m, s) ∈ cb' → (m, s) ∈ cb) :
    RevState g dp color wlab a l ((g.stepAppLam a l).get x) cs cb' := by
  rcases c.wire_cases hx h1 h2 hneg with
    ⟨_, o1, o2, hget, _⟩ |
    ⟨hxa, _, o1, o2, hget, _⟩ |
    ⟨hxa, hl1, hget, _⟩ |
    ⟨hxl, hget, _⟩
  · rw [hget]
    exact .mode0 o1 o2 hR hsub_cb hd0_cb
  · rw [hget]
    rw [hxa] at hR
    have hRl : RBReach g color wlab ⟨l, .prin⟩ c.α cs cb true := by
      have := RBSub.app_fn hR c.ha rfl; dsimp only at this; rwa [c.pr] at this
    have hR2 : RBReach g color wlab (g.get ⟨l, .aux2⟩) (wlab ⟨l, .aux2⟩) cs ((l, cs) :: cb) false :=
      RBSub.lam_prin hRl c.hl rfl
    refine .mode0 o1 o2 hR2 ?_ ?_
    · intro p hp hne
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact absurd rfl hne
      · exact hsub_cb p hp' hne
    · intro hdpl m s hdm hm'
      exact List.mem_cons_of_mem _ (hd0_cb hdpl m s hdm hm')
  · rw [hget]
    rw [hxa] at hR
    have hR2 : RBReach g color wlab (g.get ⟨a, .aux2⟩) (wlab ⟨a, .aux2⟩) cs cb false :=
      RBSub.app_arg hR c.ha rfl
    exact .mode0 c.a2_target_outside.2.1 c.a2_target_outside.2.2 hR2 hsub_cb hd0_cb
  · rw [hget]
    rw [hxl] at hR
    cases hdpl : dp l with
    | true =>
      have hmem : (l, cs) ∈ cb := c.hs.d1_exact l _ cs cb inFn c.hl hdpl hR
      obtain ⟨_, pre, acc_l, cb_a, inFn_l, hcb, hRl, _⟩ := el_global_suffix hR l cs hmem
      obtain ⟨_, _, acc_a, inFn_a, hRa⟩ := c.into_lprin hRl c.root_start_ne_lprin
      have hR2 : RBReach g color wlab (g.get ⟨a, .aux2⟩) (wlab ⟨a, .aux2⟩) cs cb_a false :=
        RBSub.app_arg hRa c.ha rfl
      refine .mode0 c.a2_target_outside.2.1 c.a2_target_outside.2.2 hR2 ?_ ?_
      · intro p hp hne
        exact hsub_cb p (by rw [hcb]; simp [hp]) hne
      · intro hf; rw [hdpl] at hf; cases hf
    | false =>
      obtain ⟨extra, acc_a, cs_a, cb_a, inFn_a, pre, hcs, hcb, hlook, hRa⟩ :=
        d0_laux1_info c hdpl hR
      refine .mode1 (q := []) (cb_in := []) (cb_in' := []) hdpl
        c.a2_target_outside.2.1 c.a2_target_outside.2.2 (by simpa using hcs) rfl
        hRa (hcs ▸ hR) (hcs ▸ hlook)
        (fun p hp hne => hsub_cb p (by rw [hcb]; simp [hp]) hne)
        (fun p hp => by rw [hcb]; simp [hp])
        .refl (fun _ _ h => by cases h) (fun _ h => by cases h)
        (fun _ _ _ h => by cases h) (hd0_cb hdpl)

/-- Inside `a`'s argument (`dp l = false`), crossing any external negative wire `x` stays untouched! -/
theorem d0_arg_wire_untouched (c : Ctx g K d dp ty color wlab u Done a l) (hdpl : dp l = false)
    {acc_a cs_a cb_a inFn_a} (hRa : RBReach g color wlab ⟨a, .aux1⟩ acc_a cs_a cb_a inFn_a)
    {x : Endpoint} (hx : g.Active x) (h1 : x.node ≠ a) (h2 : x.node ≠ l)
    (hneg : epPol g d x = false)
    {acc cs cb inFn}
    (hsub : RBSub g color wlab (g.get ⟨a, .aux2⟩) (wlab ⟨a, .aux2⟩) cs_a cb_a false
      (g.get x) acc cs cb inFn) :
    (g.get x).node ≠ a ∧ (g.get x).node ≠ l ∧
    (g.stepAppLam a l).get x = g.get x ∧ wlabAL g d wlab c.α a l x = wlab x := by
  have hcl := d0_arg_clean c hdpl hRa hsub
  rcases c.wire_cases hx h1 h2 hneg with
    ⟨_, o1, o2, hget, hw⟩ | ⟨hxa, _, _, _, _, _⟩ | ⟨hxa, _, _, _⟩ | ⟨hxl, _, _⟩
  · exact ⟨o1, o2, hget, hw⟩
  · exact absurd hxa hcl.1
  · exact absurd hxa hcl.1
  · exact absurd hxl hcl.2.2.1

/-- Inside `a`'s argument (`dp l = false`), at any `fan.prin` with stack `q ++ cs_a`, `q` is nonempty! -/
theorem d0_arg_fan_prin_nonempty (c : Ctx g K d dp ty color wlab u Done a l) (hdpl : dp l = false)
    {acc_a cs_a cb_a inFn_a} (hRa : RBReach g color wlab ⟨a, .aux1⟩ acc_a cs_a cb_a inFn_a)
    {e acc q cb inFn}
    (hsub : RBSub g color wlab (g.get ⟨a, .aux2⟩) (wlab ⟨a, .aux2⟩) cs_a cb_a false
      e acc (q ++ cs_a) cb inFn)
    (hk : g.kindOf e.node = .fan) (hp : e.port = .prin) :
    q ≠ [] := by
  intro hq; subst hq
  have hRe : RBReach g color wlab e acc cs_a cb inFn :=
    RBSub.trans hRa (RBSub.trans (RBSub.app_arg .refl c.ha rfl) hsub)
  obtain ⟨_, hrb, _, _⟩ := LReadbackIn.occurs_of_rbSub hRe c.hs.readback
  have hdpa : dp a = false := c.samed.trans hdpl
  cases hrb with
  | @fan_prin_false _ _ col st _ _ _ _ hc _ =>
    have hstep := RBSub.fan_prin_false hsub hk hp hc
    obtain ⟨r, hr⟩ := c.hs.d0_balanced_app a acc_a ((col, false) :: st) cb_a inFn_a
      _ _ st cb inFn c.ha hdpa hRa hstep
    have hlen := congrArg List.length hr; simp at hlen; omega
  | @fan_prin_true _ _ col st _ _ _ _ hc _ =>
    have hstep := RBSub.fan_prin_true hsub hk hp hc
    obtain ⟨r, hr⟩ := c.hs.d0_balanced_app a acc_a ((col, true) :: st) cb_a inFn_a
      _ _ st cb inFn c.ha hdpa hRa hstep
    have hlen := congrArg List.length hr; simp at hlen; omega
  | _ => simp_all

/-- Main reverse simulation for `RBReach (g.stepAppLam a l)`. -/
theorem reach_rev (c : Ctx g K d dp ty color wlab u Done a l)
    {e' acc' cs' cb' inFn'}
    (hR' : RBReach (g.stepAppLam a l) color (wlabAL g d wlab c.α a l) e' acc' cs' cb' inFn') :
    RevState g dp color wlab a l e' cs' cb' := by
  induction hR' with
  | refl =>
    have hR0 : RBReach g color wlab (g.get ⟨0, .prin⟩) ([] ++ wlab ⟨0, .prin⟩) [] [] false :=
      .refl
    exact step_wire_mode0 c c.rootA c.root_ne_a c.root_ne_l c.root_neg hR0
      (fun _ h _ => h) (fun _ _ _ _ h => h)
  | @lam_prin e' acc' cs' cb' inFn' hprev hk' hp ih =>
    have hact' := (RBReach.active_pol c.wf' c.pol' hprev).1
    obtain ⟨h1, h2, hact⟩ := c.active'.mp hact'
    have hk : g.kindOf e'.node = .lam := by rw [← c.kind' h1 h2]; exact hk'
    have hxa : g.Active ⟨e'.node, .aux2⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e'.node, .aux2⟩ = false := by simp [epPol, hk]
    cases ih with
    | @mode0 acc cb inFn _ _ hRg hsub_cb hd0_cb =>
      have hstep : RBReach g color wlab (g.get ⟨e'.node, .aux2⟩) ([] ++ wlab ⟨e'.node, .aux2⟩)
          cs' ((e'.node, cs') :: cb) false := RBSub.lam_prin hRg hk hp
      refine step_wire_mode0 c hxa h1 h2 hneg hstep ?_ ?_
      · intro p hp' hne
        rcases List.mem_cons.mp hp' with rfl | htl
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hsub_cb p htl hne)
      · intro hdpl m s hdm hm'
        rcases List.mem_cons.mp hm' with heq | htl
        · exact heq ▸ List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hd0_cb hdpl m s hdm htl)
    | @mode1 acc_a cs_a cb_a inFn_a extra cb_l1' acc_l1 cb_l1 inFn_l1 q acc cb_in cb_in' inFn
        hdpl _ _ hcs' hcb' hRa hRl1 hlook hcba_sub hcba_l1 hsub hcb_in hcb_in_suf hcb_in'_rev hcb_l1'_rev =>
      have hstep : RBSub g color wlab (g.get ⟨a, .aux2⟩) (wlab ⟨a, .aux2⟩) cs_a cb_a false
          (g.get ⟨e'.node, .aux2⟩) (wlab ⟨e'.node, .aux2⟩) (q ++ cs_a)
          (((e'.node, q ++ cs_a) :: cb_in) ++ cb_a) false :=
        RBSub.lam_prin hsub hk hp
      obtain ⟨o1, o2, hget, _⟩ := d0_arg_wire_untouched c hdpl hRa hxa h1 h2 hneg hstep
      rw [hget]
      refine .mode1 (q := q) (cb_in := (e'.node, q ++ cs_a) :: cb_in)
        (cb_in' := (e'.node, q ++ extra ++ cs_a) :: cb_in')
        hdpl o1 o2 hcs' (by rw [hcb', hcs']; rfl)
        hRa hRl1 hlook hcba_sub hcba_l1 hstep ?_ ?_ ?_ hcb_l1'_rev
      · intro m qm hm
        rcases List.mem_cons.mp hm with heq | htl
        · obtain ⟨rfl, hqeq⟩ := Prod.mk.inj heq
          have : qm = q := List.append_cancel_right hqeq
          subst this; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hcb_in m qm htl)
      · intro p hp'
        rcases List.mem_cons.mp hp' with rfl | htl
        · exact ⟨q, rfl⟩
        · exact hcb_in_suf p htl
      · intro m s hdm hm'
        rcases List.mem_cons.mp hm' with heq | htl
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨q, List.mem_cons_self .., rfl⟩
        · obtain ⟨qm, h1', h2'⟩ := hcb_in'_rev m s hdm htl
          exact ⟨qm, List.mem_cons_of_mem _ h1', h2'⟩
  | @app_fn e' acc' cs' cb' inFn' hprev hk' hp ih =>
    have hact' := (RBReach.active_pol c.wf' c.pol' hprev).1
    obtain ⟨h1, h2, hact⟩ := c.active'.mp hact'
    have hk : g.kindOf e'.node = .app := by rw [← c.kind' h1 h2]; exact hk'
    have hxa : g.Active ⟨e'.node, .prin⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e'.node, .prin⟩ = false := by simp [epPol, hk]
    cases ih with
    | @mode0 acc cb inFn _ _ hRg hsub_cb hd0_cb =>
      have hstep : RBReach g color wlab (g.get ⟨e'.node, .prin⟩) ([] ++ wlab ⟨e'.node, .prin⟩)
          cs' cb true := RBSub.app_fn hRg hk hp
      exact step_wire_mode0 c hxa h1 h2 hneg hstep hsub_cb hd0_cb
    | @mode1 acc_a cs_a cb_a inFn_a extra cb_l1' acc_l1 cb_l1 inFn_l1 q acc cb_in cb_in' inFn
        hdpl _ _ hcs' hcb' hRa hRl1 hlook hcba_sub hcba_l1 hsub hcb_in hcb_in_suf hcb_in'_rev hcb_l1'_rev =>
      have hstep := RBSub.app_fn hsub hk hp
      obtain ⟨o1, o2, hget, _⟩ := d0_arg_wire_untouched c hdpl hRa hxa h1 h2 hneg hstep
      rw [hget]
      exact .mode1 hdpl o1 o2 hcs' hcb' hRa hRl1 hlook hcba_sub hcba_l1 hstep
        hcb_in hcb_in_suf hcb_in'_rev hcb_l1'_rev
  | @app_arg e' acc' cs' cb' inFn' hprev hk' hp ih =>
    have hact' := (RBReach.active_pol c.wf' c.pol' hprev).1
    obtain ⟨h1, h2, hact⟩ := c.active'.mp hact'
    have hk : g.kindOf e'.node = .app := by rw [← c.kind' h1 h2]; exact hk'
    have hxa : g.Active ⟨e'.node, .aux2⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e'.node, .aux2⟩ = false := by simp [epPol, hk]
    cases ih with
    | @mode0 acc cb inFn _ _ hRg hsub_cb hd0_cb =>
      have hstep : RBReach g color wlab (g.get ⟨e'.node, .aux2⟩) ([] ++ wlab ⟨e'.node, .aux2⟩)
          cs' cb false := RBSub.app_arg hRg hk hp
      exact step_wire_mode0 c hxa h1 h2 hneg hstep hsub_cb hd0_cb
    | @mode1 acc_a cs_a cb_a inFn_a extra cb_l1' acc_l1 cb_l1 inFn_l1 q acc cb_in cb_in' inFn
        hdpl _ _ hcs' hcb' hRa hRl1 hlook hcba_sub hcba_l1 hsub hcb_in hcb_in_suf hcb_in'_rev hcb_l1'_rev =>
      have hstep := RBSub.app_arg hsub hk hp
      obtain ⟨o1, o2, hget, _⟩ := d0_arg_wire_untouched c hdpl hRa hxa h1 h2 hneg hstep
      rw [hget]
      exact .mode1 hdpl o1 o2 hcs' hcb' hRa hRl1 hlook hcba_sub hcba_l1 hstep
        hcb_in hcb_in_suf hcb_in'_rev hcb_l1'_rev
  | @fan_aux1 e' acc' cs' cb' inFn' hprev hk' hp hn ih =>
    obtain ⟨hact', hpol'⟩ := RBReach.active_pol c.wf' c.pol' hprev
    obtain ⟨h1, h2, hact⟩ := c.active'.mp hact'
    have hk : g.kindOf e'.node = .fan := by rw [← c.kind' h1 h2]; exact hk'
    have hd : d e'.node = true := by
      unfold epPol at hpol'; rw [hk', hp] at hpol'; exact hpol'
    have hxa : g.Active ⟨e'.node, .prin⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e'.node, .prin⟩ = false := by simp [epPol, hk, hd]
    cases ih with
    | @mode0 acc cb inFn _ _ hRg hsub_cb hd0_cb =>
      have hstep := RBSub.fan_aux1 hRg hk hp hn
      exact step_wire_mode0 c hxa h1 h2 hneg hstep hsub_cb hd0_cb
    | @mode1 acc_a cs_a cb_a inFn_a extra cb_l1' acc_l1 cb_l1 inFn_l1 q acc cb_in cb_in' inFn
        hdpl _ _ hcs' hcb' hRa hRl1 hlook hcba_sub hcba_l1 hsub hcb_in hcb_in_suf hcb_in'_rev hcb_l1'_rev =>
      have hn_g : color e'.node ∉ (q ++ cs_a).map Prod.fst := by
        intro hmem; apply hn; rw [hcs']
        simp only [List.map_append, List.mem_append] at hmem ⊢
        rcases hmem with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
      have hstep := RBSub.fan_aux1 hsub hk hp hn_g
      obtain ⟨o1, o2, hget, _⟩ := d0_arg_wire_untouched c hdpl hRa hxa h1 h2 hneg hstep
      rw [hget]
      exact .mode1 (q := (color e'.node, false) :: q) hdpl o1 o2 (by simp [hcs']) hcb'
        hRa hRl1 hlook hcba_sub hcba_l1 hstep hcb_in hcb_in_suf hcb_in'_rev hcb_l1'_rev
  | @fan_aux2 e' acc' cs' cb' inFn' hprev hk' hp hn ih =>
    obtain ⟨hact', hpol'⟩ := RBReach.active_pol c.wf' c.pol' hprev
    obtain ⟨h1, h2, hact⟩ := c.active'.mp hact'
    have hk : g.kindOf e'.node = .fan := by rw [← c.kind' h1 h2]; exact hk'
    have hd : d e'.node = true := by
      unfold epPol at hpol'; rw [hk', hp] at hpol'; exact hpol'
    have hxa : g.Active ⟨e'.node, .prin⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e'.node, .prin⟩ = false := by simp [epPol, hk, hd]
    cases ih with
    | @mode0 acc cb inFn _ _ hRg hsub_cb hd0_cb =>
      have hstep := RBSub.fan_aux2 hRg hk hp hn
      exact step_wire_mode0 c hxa h1 h2 hneg hstep hsub_cb hd0_cb
    | @mode1 acc_a cs_a cb_a inFn_a extra cb_l1' acc_l1 cb_l1 inFn_l1 q acc cb_in cb_in' inFn
        hdpl _ _ hcs' hcb' hRa hRl1 hlook hcba_sub hcba_l1 hsub hcb_in hcb_in_suf hcb_in'_rev hcb_l1'_rev =>
      have hn_g : color e'.node ∉ (q ++ cs_a).map Prod.fst := by
        intro hmem; apply hn; rw [hcs']
        simp only [List.map_append, List.mem_append] at hmem ⊢
        rcases hmem with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
      have hstep := RBSub.fan_aux2 hsub hk hp hn_g
      obtain ⟨o1, o2, hget, _⟩ := d0_arg_wire_untouched c hdpl hRa hxa h1 h2 hneg hstep
      rw [hget]
      exact .mode1 (q := (color e'.node, true) :: q) hdpl o1 o2 (by simp [hcs']) hcb'
        hRa hRl1 hlook hcba_sub hcba_l1 hstep hcb_in hcb_in_suf hcb_in'_rev hcb_l1'_rev
  | @fan_prin_false e' acc' col cs' cb' inFn' hprev hk' hp hc ih =>
    obtain ⟨hact', hpol'⟩ := RBReach.active_pol c.wf' c.pol' hprev
    obtain ⟨h1, h2, hact⟩ := c.active'.mp hact'
    have hk : g.kindOf e'.node = .fan := by rw [← c.kind' h1 h2]; exact hk'
    have hd : d e'.node = false := by
      unfold epPol at hpol'; rw [hk', hp] at hpol'
      cases h : d e'.node <;> simp_all
    have hxa : g.Active ⟨e'.node, .aux1⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e'.node, .aux1⟩ = false := by simp [epPol, hk, hd]
    cases ih with
    | @mode0 acc cb inFn _ _ hRg hsub_cb hd0_cb =>
      have hstep := RBSub.fan_prin_false hRg hk hp hc
      exact step_wire_mode0 c hxa h1 h2 hneg hstep hsub_cb hd0_cb
    | @mode1 acc_a cs_a cb_a inFn_a extra cb_l1' acc_l1 cb_l1 inFn_l1 q acc cb_in cb_in' inFn
        hdpl _ _ hcs' hcb' hRa hRl1 hlook hcba_sub hcba_l1 hsub hcb_in hcb_in_suf hcb_in'_rev hcb_l1'_rev =>
      have hqne := d0_arg_fan_prin_nonempty c hdpl hRa hsub hk hp
      cases q with
      | nil => exact absurd rfl hqne
      | cons hdq q' =>
        simp only [List.cons_append, List.cons.injEq] at hcs'
        obtain ⟨rfl, hcs''⟩ := hcs'
        have hstep := RBSub.fan_prin_false hsub hk hp hc
        obtain ⟨o1, o2, hget, _⟩ := d0_arg_wire_untouched c hdpl hRa hxa h1 h2 hneg hstep
        rw [hget]
        exact .mode1 (q := q') hdpl o1 o2 hcs'' hcb'
          hRa hRl1 hlook hcba_sub hcba_l1 hstep hcb_in hcb_in_suf hcb_in'_rev hcb_l1'_rev
  | @fan_prin_true e' acc' col cs' cb' inFn' hprev hk' hp hc ih =>
    obtain ⟨hact', hpol'⟩ := RBReach.active_pol c.wf' c.pol' hprev
    obtain ⟨h1, h2, hact⟩ := c.active'.mp hact'
    have hk : g.kindOf e'.node = .fan := by rw [← c.kind' h1 h2]; exact hk'
    have hd : d e'.node = false := by
      unfold epPol at hpol'; rw [hk', hp] at hpol'
      cases h : d e'.node <;> simp_all
    have hxa : g.Active ⟨e'.node, .aux2⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e'.node, .aux2⟩ = false := by simp [epPol, hk, hd]
    cases ih with
    | @mode0 acc cb inFn _ _ hRg hsub_cb hd0_cb =>
      have hstep := RBSub.fan_prin_true hRg hk hp hc
      exact step_wire_mode0 c hxa h1 h2 hneg hstep hsub_cb hd0_cb
    | @mode1 acc_a cs_a cb_a inFn_a extra cb_l1' acc_l1 cb_l1 inFn_l1 q acc cb_in cb_in' inFn
        hdpl _ _ hcs' hcb' hRa hRl1 hlook hcba_sub hcba_l1 hsub hcb_in hcb_in_suf hcb_in'_rev hcb_l1'_rev =>
      have hqne := d0_arg_fan_prin_nonempty c hdpl hRa hsub hk hp
      cases q with
      | nil => exact absurd rfl hqne
      | cons hdq q' =>
        simp only [List.cons_append, List.cons.injEq] at hcs'
        obtain ⟨rfl, hcs''⟩ := hcs'
        have hstep := RBSub.fan_prin_true hsub hk hp hc
        obtain ⟨o1, o2, hget, _⟩ := d0_arg_wire_untouched c hdpl hRa hxa h1 h2 hneg hstep
        rw [hget]
        exact .mode1 (q := q') hdpl o1 o2 hcs'' hcb'
          hRa hRl1 hlook hcba_sub hcba_l1 hstep hcb_in hcb_in_suf hcb_in'_rev hcb_l1'_rev

/-! ### Lifting `RBSub` from depth-0 starts (`dp l = true` and `dp l = false`) -/

/-- Relative version of `el_global_suffix`: if `(l, st) ∈ cb`, either `(l, st) ∈ cb₀`, or
`l.prin` was reached inside `hsub` with a suffix `cb_l` of `cb`! -/
theorem el_rel_suffix {g : Net} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {s : Endpoint} {A₀ cs₀ cb₀ inFn₀ t acc cs cb inFn}
    (hsub : RBSub g color wlab s A₀ cs₀ cb₀ inFn₀ t acc cs cb inFn)
    (l : NodeId) (st : List (Nat × Bool)) (hmem : (l, st) ∈ cb) :
    (l, st) ∈ cb₀ ∨
      ∃ pre acc_l cb_l inFn_l,
        cb = pre ++ (l, st) :: cb_l ∧
        RBSub g color wlab s A₀ cs₀ cb₀ inFn₀ ⟨l, .prin⟩ acc_l st cb_l inFn_l := by
  induction hsub with
  | refl => exact Or.inl hmem
  | @lam_prin e' acc' cs' cb' inFn' hprev hk hp ih =>
    rcases List.mem_cons.mp hmem with heq | htl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      right
      have he : e' = ⟨e'.node, .prin⟩ := by obtain ⟨n, p⟩ := e'; simp only at hp; subst hp; rfl
      exact ⟨[], acc', cb', inFn', rfl, he ▸ hprev⟩
    · rcases ih htl with h0 | ⟨pre, acc_l, cb_l, inFn_l, hcb, hlp⟩
      · exact Or.inl h0
      · exact Or.inr ⟨(e'.node, cs') :: pre, acc_l, cb_l, inFn_l, by rw [hcb]; rfl, hlp⟩
  | app_fn _ _ _ ih => exact ih hmem
  | app_arg _ _ _ ih => exact ih hmem
  | fan_aux1 _ _ _ _ ih => exact ih hmem
  | fan_aux2 _ _ _ _ ih => exact ih hmem
  | fan_prin_false _ _ _ _ ih => exact ih hmem
  | fan_prin_true _ _ _ _ ih => exact ih hmem

/-- When `dp l = true`, crossing any external negative wire `z` inside an `RBSub` starting at
`y_start` (just after a depth-0 node `x`) lifts directly back to `RBSub g` starting at `y_start`! -/
theorem d1_lift_wire (c : Ctx g K d dp ty color wlab u Done a l) (hdpl : dp l = true)
    {x y_start : Endpoint} {accx csx cbx inFnx accy csy cby inFny}
    (hdx : dp x.node = false)
    (hRx : RBReach g color wlab x accx csx cbx inFnx)
    (hstep0 : RBSub g color wlab x accx csx cbx inFnx y_start accy csy cby inFny)
    (hno_l : ∀ s, (l, s) ∈ cby → (l, s) ∈ cbx)
    (hy_ne_lp : y_start ≠ ⟨l, .prin⟩)
    {z : Endpoint} (hz : g.Active z) (h1 : z.node ≠ a) (h2 : z.node ≠ l)
    (hneg : epPol g d z = false)
    {acc cs cb inFn}
    (hsub : RBSub g color wlab y_start accy csy cby inFny (g.get z) acc cs cb inFn) :
    ∃ acc' cb' inFn',
      RBSub g color wlab y_start accy csy cby inFny ((g.stepAppLam a l).get z) acc' cs cb' inFn' ∧
      (∀ p ∈ cb', p.1 ≠ l → p ∈ cb) := by
  rcases c.wire_cases hz h1 h2 hneg with
    ⟨_, _, _, hget, _⟩ | ⟨hxa, _, _, _, hget, _⟩ | ⟨hxa, _, hget, _⟩ | ⟨hxl, hget, _⟩
  · rw [hget]; exact ⟨acc, cb, inFn, hsub, fun _ hp _ => hp⟩
  · rw [hget]; rw [hxa] at hsub
    have h1' : RBSub g color wlab y_start accy csy cby inFny ⟨l, .prin⟩ c.α cs cb true := by
      have := RBSub.app_fn hsub c.ha rfl; dsimp only at this; rwa [c.pr] at this
    refine ⟨_, (l, cs) :: cb, false, RBSub.lam_prin h1' c.hl rfl, ?_⟩
    intro p hp hne
    rcases List.mem_cons.mp hp with rfl | htl
    · exact absurd rfl hne
    · exact htl
  · rw [hget]; rw [hxa] at hsub
    exact ⟨_, cb, false, RBSub.app_arg hsub c.ha rfl, fun _ hp _ => hp⟩
  · rw [hget]; rw [hxl] at hsub
    have hRl1 : RBReach g color wlab ⟨l, .aux1⟩ acc cs cb inFn :=
      RBSub.trans hRx (RBSub.trans hstep0 hsub)
    have hmem : (l, cs) ∈ cb := c.hs.d1_exact l acc cs cb inFn c.hl hdpl hRl1
    rcases el_rel_suffix hsub l cs hmem with hmem_cby | ⟨pre, acc_l, cb_l, inFn_l, hcb, hsub_lp⟩
    · exfalso
      have hmem_cbx : (l, cs) ∈ cbx := hno_l cs hmem_cby
      obtain ⟨_, _, acc_l, cb_l, inFn_l, _, hRl, hsub_lx⟩ := el_global_suffix hRx l cs hmem_cbx
      exact c.hs.d1_conf l acc_l cs cb_l inFn_l x accx csx cbx inFnx acc cb inFn
        c.hl hdpl hRl hsub_lx hdx (RBSub.trans hstep0 hsub)
    · obtain ⟨_, _, acc_a, inFn_a, hsub_a⟩ := c.into_lprin hsub_lp hy_ne_lp
      refine ⟨_, cb_l, false, RBSub.app_arg hsub_a c.ha rfl, ?_⟩
      intro p hp _
      rw [hcb]; simp [hp]

/-- When `dp l = true`, any `RBSub g'` starting at `y_start'` (reached from a depth-0 `x`) lifts
directly to `RBSub g` starting at `y_start` with the exact same stack `cs'`, and every new non-`l`
binder pushed in `g` is pushed in `pre'` of `cb' = pre' ++ cby'`! -/
theorem d1_lift_sub (c : Ctx g K d dp ty color wlab u Done a l) (hdpl : dp l = true)
    {x y_start y_start' : Endpoint} {accx csx cbx inFnx accy csy cby inFny}
    {accy' cby' inFny' e' acc' cs' cb' inFn'}
    (hdx : dp x.node = false)
    (hRx : RBReach g color wlab x accx csx cbx inFnx)
    (hstep0 : RBSub g color wlab x accx csx cbx inFnx y_start accy csy cby inFny)
    (hno_l : ∀ s, (l, s) ∈ cby → (l, s) ∈ cbx)
    (hy_ne_lp : y_start ≠ ⟨l, .prin⟩)
    (hy'_act : (g.stepAppLam a l).Active y_start')
    (hy'_pol : epPol (g.stepAppLam a l) d y_start' = true)
    (hbase : ∃ acc0 cb0 inFn0,
      RBSub g color wlab y_start accy csy cby inFny y_start' acc0 csy cb0 inFn0 ∧
      (∀ p ∈ cb0, p.1 ≠ l → p ∈ cby))
    (hsub' : RBSub (g.stepAppLam a l) color (wlabAL g d wlab c.α a l)
      y_start' accy' csy cby' inFny' e' acc' cs' cb' inFn') :
    ∃ acc cb inFn pre',
      cb' = pre' ++ cby' ∧
      RBSub g color wlab y_start accy csy cby inFny e' acc cs' cb inFn ∧
      (∀ p ∈ cb, p.1 ≠ l → p ∈ cby ∨ p ∈ pre') := by
  induction hsub' with
  | refl =>
    obtain ⟨acc0, cb0, inFn0, h0, hcb0⟩ := hbase
    exact ⟨acc0, cb0, inFn0, [], rfl, h0, fun p hp hne => Or.inl (hcb0 p hp hne)⟩
  | @lam_prin e₁ acc₁ cs₁ cb₁ inFn₁ hprev hk' hp ih =>
    obtain ⟨acc, cb, inFn, pre', hcb', hsub, hmem⟩ := ih
    have hact' := (RBSub.active_pol c.wf' c.pol' hprev hy'_act hy'_pol).1
    obtain ⟨h1, h2, hact⟩ := c.active'.mp hact'
    have hk : g.kindOf e₁.node = .lam := by rw [← c.kind' h1 h2]; exact hk'
    have hxa : g.Active ⟨e₁.node, .aux2⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e₁.node, .aux2⟩ = false := by simp [epPol, hk]
    have hstep := RBSub.lam_prin hsub hk hp
    obtain ⟨acc2, cb2, inFn2, hsub2, hcb2⟩ :=
      d1_lift_wire c hdpl hdx hRx hstep0 hno_l hy_ne_lp hxa h1 h2 hneg hstep
    refine ⟨acc2, cb2, inFn2, (e₁.node, cs₁) :: pre', by rw [hcb']; rfl, hsub2, ?_⟩
    intro p hp2 hne
    rcases List.mem_cons.mp (hcb2 p hp2 hne) with rfl | htl
    · exact Or.inr (List.mem_cons_self ..)
    · rcases hmem p htl hne with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
  | @app_fn e₁ acc₁ cs₁ cb₁ inFn₁ hprev hk' hp ih =>
    obtain ⟨acc, cb, inFn, pre', hcb', hsub, hmem⟩ := ih
    have hact' := (RBSub.active_pol c.wf' c.pol' hprev hy'_act hy'_pol).1
    obtain ⟨h1, h2, hact⟩ := c.active'.mp hact'
    have hk : g.kindOf e₁.node = .app := by rw [← c.kind' h1 h2]; exact hk'
    have hxa : g.Active ⟨e₁.node, .prin⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e₁.node, .prin⟩ = false := by simp [epPol, hk]
    obtain ⟨acc2, cb2, inFn2, hsub2, hcb2⟩ :=
      d1_lift_wire c hdpl hdx hRx hstep0 hno_l hy_ne_lp hxa h1 h2 hneg (RBSub.app_fn hsub hk hp)
    exact ⟨acc2, cb2, inFn2, pre', hcb', hsub2, fun p hp2 hne => hmem p (hcb2 p hp2 hne) hne⟩
  | @app_arg e₁ acc₁ cs₁ cb₁ inFn₁ hprev hk' hp ih =>
    obtain ⟨acc, cb, inFn, pre', hcb', hsub, hmem⟩ := ih
    have hact' := (RBSub.active_pol c.wf' c.pol' hprev hy'_act hy'_pol).1
    obtain ⟨h1, h2, hact⟩ := c.active'.mp hact'
    have hk : g.kindOf e₁.node = .app := by rw [← c.kind' h1 h2]; exact hk'
    have hxa : g.Active ⟨e₁.node, .aux2⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e₁.node, .aux2⟩ = false := by simp [epPol, hk]
    obtain ⟨acc2, cb2, inFn2, hsub2, hcb2⟩ :=
      d1_lift_wire c hdpl hdx hRx hstep0 hno_l hy_ne_lp hxa h1 h2 hneg (RBSub.app_arg hsub hk hp)
    exact ⟨acc2, cb2, inFn2, pre', hcb', hsub2, fun p hp2 hne => hmem p (hcb2 p hp2 hne) hne⟩
  | @fan_aux1 e₁ acc₁ cs₁ cb₁ inFn₁ hprev hk' hp hn ih =>
    obtain ⟨acc, cb, inFn, pre', hcb', hsub, hmem⟩ := ih
    obtain ⟨hact', hpol'⟩ := RBSub.active_pol c.wf' c.pol' hprev hy'_act hy'_pol
    obtain ⟨h1, h2, hact⟩ := c.active'.mp hact'
    have hk : g.kindOf e₁.node = .fan := by rw [← c.kind' h1 h2]; exact hk'
    have hd : d e₁.node = true := by unfold epPol at hpol'; rw [hk', hp] at hpol'; exact hpol'
    have hxa : g.Active ⟨e₁.node, .prin⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e₁.node, .prin⟩ = false := by simp [epPol, hk, hd]
    obtain ⟨acc2, cb2, inFn2, hsub2, hcb2⟩ :=
      d1_lift_wire c hdpl hdx hRx hstep0 hno_l hy_ne_lp hxa h1 h2 hneg (RBSub.fan_aux1 hsub hk hp hn)
    exact ⟨acc2, cb2, inFn2, pre', hcb', hsub2, fun p hp2 hne => hmem p (hcb2 p hp2 hne) hne⟩
  | @fan_aux2 e₁ acc₁ cs₁ cb₁ inFn₁ hprev hk' hp hn ih =>
    obtain ⟨acc, cb, inFn, pre', hcb', hsub, hmem⟩ := ih
    obtain ⟨hact', hpol'⟩ := RBSub.active_pol c.wf' c.pol' hprev hy'_act hy'_pol
    obtain ⟨h1, h2, hact⟩ := c.active'.mp hact'
    have hk : g.kindOf e₁.node = .fan := by rw [← c.kind' h1 h2]; exact hk'
    have hd : d e₁.node = true := by unfold epPol at hpol'; rw [hk', hp] at hpol'; exact hpol'
    have hxa : g.Active ⟨e₁.node, .prin⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e₁.node, .prin⟩ = false := by simp [epPol, hk, hd]
    obtain ⟨acc2, cb2, inFn2, hsub2, hcb2⟩ :=
      d1_lift_wire c hdpl hdx hRx hstep0 hno_l hy_ne_lp hxa h1 h2 hneg (RBSub.fan_aux2 hsub hk hp hn)
    exact ⟨acc2, cb2, inFn2, pre', hcb', hsub2, fun p hp2 hne => hmem p (hcb2 p hp2 hne) hne⟩
  | @fan_prin_false e₁ acc₁ col cs₁ cb₁ inFn₁ hprev hk' hp hc ih =>
    obtain ⟨acc, cb, inFn, pre', hcb', hsub, hmem⟩ := ih
    obtain ⟨hact', hpol'⟩ := RBSub.active_pol c.wf' c.pol' hprev hy'_act hy'_pol
    obtain ⟨h1, h2, hact⟩ := c.active'.mp hact'
    have hk : g.kindOf e₁.node = .fan := by rw [← c.kind' h1 h2]; exact hk'
    have hd : d e₁.node = false := by
      unfold epPol at hpol'; rw [hk', hp] at hpol'; cases h : d e₁.node <;> simp_all
    have hxa : g.Active ⟨e₁.node, .aux1⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e₁.node, .aux1⟩ = false := by simp [epPol, hk, hd]
    obtain ⟨acc2, cb2, inFn2, hsub2, hcb2⟩ :=
      d1_lift_wire c hdpl hdx hRx hstep0 hno_l hy_ne_lp hxa h1 h2 hneg (RBSub.fan_prin_false hsub hk hp hc)
    exact ⟨acc2, cb2, inFn2, pre', hcb', hsub2, fun p hp2 hne => hmem p (hcb2 p hp2 hne) hne⟩
  | @fan_prin_true e₁ acc₁ col cs₁ cb₁ inFn₁ hprev hk' hp hc ih =>
    obtain ⟨acc, cb, inFn, pre', hcb', hsub, hmem⟩ := ih
    obtain ⟨hact', hpol'⟩ := RBSub.active_pol c.wf' c.pol' hprev hy'_act hy'_pol
    obtain ⟨h1, h2, hact⟩ := c.active'.mp hact'
    have hk : g.kindOf e₁.node = .fan := by rw [← c.kind' h1 h2]; exact hk'
    have hd : d e₁.node = false := by
      unfold epPol at hpol'; rw [hk', hp] at hpol'; cases h : d e₁.node <;> simp_all
    have hxa : g.Active ⟨e₁.node, .aux2⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e₁.node, .aux2⟩ = false := by simp [epPol, hk, hd]
    obtain ⟨acc2, cb2, inFn2, hsub2, hcb2⟩ :=
      d1_lift_wire c hdpl hdx hRx hstep0 hno_l hy_ne_lp hxa h1 h2 hneg (RBSub.fan_prin_true hsub hk hp hc)
    exact ⟨acc2, cb2, inFn2, pre', hcb', hsub2, fun p hp2 hne => hmem p (hcb2 p hp2 hne) hne⟩

/-- When `dp l = false`, any `RBSub g'` starting at an endpoint `s` inside `a`'s argument stays
inside `a`'s argument with `extra` framed on the stack! -/
theorem d0_arg_sub_rev (c : Ctx g K d dp ty color wlab u Done a l) (hdpl : dp l = false)
    {acc_a cs_a cb_a inFn_a extra s acc_s q₀ cb_s inFn_s acc_s' cb_s' inFn_s' e' acc' cs' cb' inFn'}
    (hRa : RBReach g color wlab ⟨a, .aux1⟩ acc_a cs_a cb_a inFn_a)
    (hsub_s : RBSub g color wlab (g.get ⟨a, .aux2⟩) (wlab ⟨a, .aux2⟩) cs_a cb_a false
      s acc_s (q₀ ++ cs_a) cb_s inFn_s)
    (hs'_act : (g.stepAppLam a l).Active s)
    (hs'_pol : epPol (g.stepAppLam a l) d s = true)
    (hsub' : RBSub (g.stepAppLam a l) color (wlabAL g d wlab c.α a l)
      s acc_s' (q₀ ++ extra ++ cs_a) cb_s' inFn_s' e' acc' cs' cb' inFn') :
    ∃ q acc cb_new inFn pre',
      cs' = q ++ extra ++ cs_a ∧
      cb' = pre' ++ cb_s' ∧
      RBSub g color wlab s acc_s (q₀ ++ cs_a) cb_s inFn_s e' acc (q ++ cs_a) (cb_new ++ cb_s) inFn ∧
      (∀ m qm, (m, qm ++ cs_a) ∈ cb_new → (m, qm ++ extra ++ cs_a) ∈ pre') := by
  induction hsub' with
  | refl =>
    exact ⟨q₀, acc_s, [], inFn_s, [], rfl, rfl, .refl, fun _ _ h => by cases h⟩
  | @lam_prin e₁ acc₁ cs₁ cb₁ inFn₁ hprev hk' hp ih =>
    obtain ⟨q, acc, cb_new, inFn, pre', hcs₁, hcb₁, hsub, hmap⟩ := ih
    have hact' := (RBSub.active_pol c.wf' c.pol' hprev hs'_act hs'_pol).1
    obtain ⟨h1, h2, hact⟩ := c.active'.mp hact'
    have hk : g.kindOf e₁.node = .lam := by rw [← c.kind' h1 h2]; exact hk'
    have hxa : g.Active ⟨e₁.node, .aux2⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e₁.node, .aux2⟩ = false := by simp [epPol, hk]
    have hstep := RBSub.lam_prin hsub hk hp
    obtain ⟨_, _, hget, _⟩ := d0_arg_wire_untouched c hdpl hRa hxa h1 h2 hneg (RBSub.trans hsub_s hstep)
    rw [hget]
    refine ⟨q, _, (e₁.node, q ++ cs_a) :: cb_new, false, (e₁.node, q ++ extra ++ cs_a) :: pre',
      hcs₁, by rw [hcb₁, hcs₁]; rfl, hstep, ?_⟩
    intro m qm hm
    rcases List.mem_cons.mp hm with heq | htl
    · obtain ⟨rfl, hqeq⟩ := Prod.mk.inj heq
      have : qm = q := List.append_cancel_right hqeq
      subst this; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (hmap m qm htl)
  | @app_fn e₁ acc₁ cs₁ cb₁ inFn₁ hprev hk' hp ih =>
    obtain ⟨q, acc, cb_new, inFn, pre', hcs₁, hcb₁, hsub, hmap⟩ := ih
    have hact' := (RBSub.active_pol c.wf' c.pol' hprev hs'_act hs'_pol).1
    obtain ⟨h1, h2, hact⟩ := c.active'.mp hact'
    have hk : g.kindOf e₁.node = .app := by rw [← c.kind' h1 h2]; exact hk'
    have hxa : g.Active ⟨e₁.node, .prin⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e₁.node, .prin⟩ = false := by simp [epPol, hk]
    have hstep := RBSub.app_fn hsub hk hp
    obtain ⟨_, _, hget, _⟩ := d0_arg_wire_untouched c hdpl hRa hxa h1 h2 hneg (RBSub.trans hsub_s hstep)
    rw [hget]
    exact ⟨q, _, cb_new, true, pre', hcs₁, hcb₁, hstep, hmap⟩
  | @app_arg e₁ acc₁ cs₁ cb₁ inFn₁ hprev hk' hp ih =>
    obtain ⟨q, acc, cb_new, inFn, pre', hcs₁, hcb₁, hsub, hmap⟩ := ih
    have hact' := (RBSub.active_pol c.wf' c.pol' hprev hs'_act hs'_pol).1
    obtain ⟨h1, h2, hact⟩ := c.active'.mp hact'
    have hk : g.kindOf e₁.node = .app := by rw [← c.kind' h1 h2]; exact hk'
    have hxa : g.Active ⟨e₁.node, .aux2⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e₁.node, .aux2⟩ = false := by simp [epPol, hk]
    have hstep := RBSub.app_arg hsub hk hp
    obtain ⟨_, _, hget, _⟩ := d0_arg_wire_untouched c hdpl hRa hxa h1 h2 hneg (RBSub.trans hsub_s hstep)
    rw [hget]
    exact ⟨q, _, cb_new, false, pre', hcs₁, hcb₁, hstep, hmap⟩
  | @fan_aux1 e₁ acc₁ cs₁ cb₁ inFn₁ hprev hk' hp hn ih =>
    obtain ⟨q, acc, cb_new, inFn, pre', hcs₁, hcb₁, hsub, hmap⟩ := ih
    obtain ⟨hact', hpol'⟩ := RBSub.active_pol c.wf' c.pol' hprev hs'_act hs'_pol
    obtain ⟨h1, h2, hact⟩ := c.active'.mp hact'
    have hk : g.kindOf e₁.node = .fan := by rw [← c.kind' h1 h2]; exact hk'
    have hd : d e₁.node = true := by unfold epPol at hpol'; rw [hk', hp] at hpol'; exact hpol'
    have hxa : g.Active ⟨e₁.node, .prin⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e₁.node, .prin⟩ = false := by simp [epPol, hk, hd]
    have hn_g : color e₁.node ∉ (q ++ cs_a).map Prod.fst := by
      intro hmem; apply hn; rw [hcs₁]
      simp only [List.map_append, List.mem_append] at hmem ⊢
      rcases hmem with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    have hstep := RBSub.fan_aux1 hsub hk hp hn_g
    obtain ⟨_, _, hget, _⟩ := d0_arg_wire_untouched c hdpl hRa hxa h1 h2 hneg (RBSub.trans hsub_s hstep)
    rw [hget]
    exact ⟨(color e₁.node, false) :: q, _, cb_new, inFn, pre', by simp [hcs₁], hcb₁, hstep, hmap⟩
  | @fan_aux2 e₁ acc₁ cs₁ cb₁ inFn₁ hprev hk' hp hn ih =>
    obtain ⟨q, acc, cb_new, inFn, pre', hcs₁, hcb₁, hsub, hmap⟩ := ih
    obtain ⟨hact', hpol'⟩ := RBSub.active_pol c.wf' c.pol' hprev hs'_act hs'_pol
    obtain ⟨h1, h2, hact⟩ := c.active'.mp hact'
    have hk : g.kindOf e₁.node = .fan := by rw [← c.kind' h1 h2]; exact hk'
    have hd : d e₁.node = true := by unfold epPol at hpol'; rw [hk', hp] at hpol'; exact hpol'
    have hxa : g.Active ⟨e₁.node, .prin⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e₁.node, .prin⟩ = false := by simp [epPol, hk, hd]
    have hn_g : color e₁.node ∉ (q ++ cs_a).map Prod.fst := by
      intro hmem; apply hn; rw [hcs₁]
      simp only [List.map_append, List.mem_append] at hmem ⊢
      rcases hmem with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    have hstep := RBSub.fan_aux2 hsub hk hp hn_g
    obtain ⟨_, _, hget, _⟩ := d0_arg_wire_untouched c hdpl hRa hxa h1 h2 hneg (RBSub.trans hsub_s hstep)
    rw [hget]
    exact ⟨(color e₁.node, true) :: q, _, cb_new, inFn, pre', by simp [hcs₁], hcb₁, hstep, hmap⟩
  | @fan_prin_false e₁ acc₁ col cs₁ cb₁ inFn₁ hprev hk' hp hc ih =>
    obtain ⟨q, acc, cb_new, inFn, pre', hcs₁, hcb₁, hsub, hmap⟩ := ih
    obtain ⟨hact', hpol'⟩ := RBSub.active_pol c.wf' c.pol' hprev hs'_act hs'_pol
    obtain ⟨h1, h2, hact⟩ := c.active'.mp hact'
    have hk : g.kindOf e₁.node = .fan := by rw [← c.kind' h1 h2]; exact hk'
    have hd : d e₁.node = false := by
      unfold epPol at hpol'; rw [hk', hp] at hpol'; cases h : d e₁.node <;> simp_all
    have hxa : g.Active ⟨e₁.node, .aux1⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e₁.node, .aux1⟩ = false := by simp [epPol, hk, hd]
    have hqne := d0_arg_fan_prin_nonempty c hdpl hRa (RBSub.trans hsub_s hsub) hk hp
    cases q with
    | nil => exact absurd rfl hqne
    | cons hdq q' =>
      simp only [List.cons_append, List.cons.injEq] at hcs₁
      obtain ⟨rfl, hcs''⟩ := hcs₁
      have hstep := RBSub.fan_prin_false hsub hk hp hc
      obtain ⟨_, _, hget, _⟩ := d0_arg_wire_untouched c hdpl hRa hxa h1 h2 hneg (RBSub.trans hsub_s hstep)
      rw [hget]
      exact ⟨q', _, cb_new, inFn, pre', hcs'', hcb₁, hstep, hmap⟩
  | @fan_prin_true e₁ acc₁ col cs₁ cb₁ inFn₁ hprev hk' hp hc ih =>
    obtain ⟨q, acc, cb_new, inFn, pre', hcs₁, hcb₁, hsub, hmap⟩ := ih
    obtain ⟨hact', hpol'⟩ := RBSub.active_pol c.wf' c.pol' hprev hs'_act hs'_pol
    obtain ⟨h1, h2, hact⟩ := c.active'.mp hact'
    have hk : g.kindOf e₁.node = .fan := by rw [← c.kind' h1 h2]; exact hk'
    have hd : d e₁.node = false := by
      unfold epPol at hpol'; rw [hk', hp] at hpol'; cases h : d e₁.node <;> simp_all
    have hxa : g.Active ⟨e₁.node, .aux2⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e₁.node, .aux2⟩ = false := by simp [epPol, hk, hd]
    have hqne := d0_arg_fan_prin_nonempty c hdpl hRa (RBSub.trans hsub_s hsub) hk hp
    cases q with
    | nil => exact absurd rfl hqne
    | cons hdq q' =>
      simp only [List.cons_append, List.cons.injEq] at hcs₁
      obtain ⟨rfl, hcs''⟩ := hcs₁
      have hstep := RBSub.fan_prin_true hsub hk hp hc
      obtain ⟨_, _, hget, _⟩ := d0_arg_wire_untouched c hdpl hRa hxa h1 h2 hneg (RBSub.trans hsub_s hstep)
      rw [hget]
      exact ⟨q', _, cb_new, inFn, pre', hcs'', hcb₁, hstep, hmap⟩

/-- 2-mode state for lifting an `RBSub g'` starting in Mode 0 when `dp l = false`. -/
inductive D0SubState (g : Net) (color : NodeId → Nat) (wlab : Endpoint → Label)
    (a l : NodeId) (y_start : Endpoint) (accy : Label) (csy : List (Nat × Bool))
    (cby : List (NodeId × List (Nat × Bool))) (inFny : Bool)
    (cby' : List (NodeId × List (Nat × Bool)))
    (e' : Endpoint) (cs' : List (Nat × Bool))
    (cb' : List (NodeId × List (Nat × Bool))) : Prop where
  | sub0 {acc cb inFn pre'} :
      cb' = pre' ++ cby' →
      RBSub g color wlab y_start accy csy cby inFny e' acc cs' cb inFn →
      (∀ p ∈ cb, p.1 ≠ l → p ∈ cby ∨ p ∈ pre') →
      D0SubState g color wlab a l y_start accy csy cby inFny cby' e' cs' cb'
  | sub1 {acc_a cs_a cb_a inFn_a extra acc_l1 cb_l1 inFn_l1 q acc cb_in inFn pre'} :
      cs' = q ++ extra ++ cs_a →
      cb' = pre' ++ cby' →
      RBReach g color wlab ⟨a, .aux1⟩ acc_a cs_a cb_a inFn_a →
      RBSub g color wlab y_start accy csy cby inFny ⟨l, .aux1⟩ acc_l1 (extra ++ cs_a) cb_l1 inFn_l1 →
      RBSub g color wlab (g.get ⟨a, .aux2⟩) (wlab ⟨a, .aux2⟩) cs_a cb_a false
        e' acc (q ++ cs_a) (cb_in ++ cb_a) inFn →
      (∀ m qm, (m, qm ++ cs_a) ∈ cb_in → (m, qm ++ extra ++ cs_a) ∈ pre') →
      D0SubState g color wlab a l y_start accy csy cby inFny cby' e' cs' cb'

theorem d0_sub_wire_mode0 (c : Ctx g K d dp ty color wlab u Done a l) (hdpl : dp l = false)
    {y_start : Endpoint} {accy csy cby inFny cby'}
    (hRy : RBReach g color wlab y_start accy csy cby inFny)
    {z : Endpoint} (hz : g.Active z) (h1 : z.node ≠ a) (h2 : z.node ≠ l)
    (hneg : epPol g d z = false)
    {acc cs cb inFn pre' cb'}
    (hcb' : cb' = pre' ++ cby')
    (hsub : RBSub g color wlab y_start accy csy cby inFny (g.get z) acc cs cb inFn)
    (hmem : ∀ p ∈ cb, p.1 ≠ l → p ∈ cby ∨ p ∈ pre') :
    D0SubState g color wlab a l y_start accy csy cby inFny cby' ((g.stepAppLam a l).get z) cs cb' := by
  rcases c.wire_cases hz h1 h2 hneg with
    ⟨_, _, _, hget, _⟩ | ⟨hxa, _, _, _, hget, _⟩ | ⟨hxa, _, hget, _⟩ | ⟨hxl, hget, _⟩
  · rw [hget]; exact .sub0 hcb' hsub hmem
  · rw [hget]; rw [hxa] at hsub
    have h1' : RBSub g color wlab y_start accy csy cby inFny ⟨l, .prin⟩ c.α cs cb true := by
      have := RBSub.app_fn hsub c.ha rfl; dsimp only at this; rwa [c.pr] at this
    refine .sub0 hcb' (RBSub.lam_prin h1' c.hl rfl) ?_
    intro p hp hne
    rcases List.mem_cons.mp hp with rfl | htl
    · exact absurd rfl hne
    · exact hmem p htl hne
  · rw [hget]; rw [hxa] at hsub
    exact .sub0 hcb' (RBSub.app_arg hsub c.ha rfl) hmem
  · rw [hget]; rw [hxl] at hsub
    have hRl1 : RBReach g color wlab ⟨l, .aux1⟩ acc cs cb inFn := RBSub.trans hRy hsub
    obtain ⟨extra, acc_a, cs_a, cb_a, inFn_a, _, hcs, _, _, hRa⟩ := d0_laux1_info c hdpl hRl1
    exact .sub1 (q := []) (cb_in := []) (by simpa using hcs) hcb' hRa (hcs ▸ hsub) .refl
      (fun _ _ h => by cases h)

theorem d0_mode0_sub_rev (c : Ctx g K d dp ty color wlab u Done a l) (hdpl : dp l = false)
    {y_start y_start' : Endpoint} {accy csy cby inFny accy' cby' inFny' e' acc' cs' cb' inFn'}
    (hRy : RBReach g color wlab y_start accy csy cby inFny)
    (hy'_act : (g.stepAppLam a l).Active y_start')
    (hy'_pol : epPol (g.stepAppLam a l) d y_start' = true)
    (hbase : D0SubState g color wlab a l y_start accy csy cby inFny cby' y_start' csy cby')
    (hsub' : RBSub (g.stepAppLam a l) color (wlabAL g d wlab c.α a l)
      y_start' accy' csy cby' inFny' e' acc' cs' cb' inFn') :
    D0SubState g color wlab a l y_start accy csy cby inFny cby' e' cs' cb' := by
  induction hsub' with
  | refl => exact hbase
  | @lam_prin e₁ acc₁ cs₁ cb₁ inFn₁ hprev hk' hp ih =>
    have hact' := (RBSub.active_pol c.wf' c.pol' hprev hy'_act hy'_pol).1
    obtain ⟨h1, h2, hact⟩ := c.active'.mp hact'
    have hk : g.kindOf e₁.node = .lam := by rw [← c.kind' h1 h2]; exact hk'
    have hxa : g.Active ⟨e₁.node, .aux2⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e₁.node, .aux2⟩ = false := by simp [epPol, hk]
    cases ih with
    | @sub0 acc cb inFn pre' hcb' hsub hmem =>
      refine d0_sub_wire_mode0 c hdpl hRy hxa h1 h2 hneg (pre' := (e₁.node, cs₁) :: pre')
        (by rw [hcb']; rfl) (RBSub.lam_prin hsub hk hp) ?_
      intro p hp' hne
      rcases List.mem_cons.mp hp' with rfl | htl
      · exact Or.inr (List.mem_cons_self ..)
      · rcases hmem p htl hne with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | @sub1 acc_a cs_a cb_a inFn_a extra acc_l1 cb_l1 inFn_l1 q acc cb_in inFn pre'
        hcs₁ hcb' hRa hsub_l1 hsub hmap =>
      have hstep : RBSub g color wlab (g.get ⟨a, .aux2⟩) (wlab ⟨a, .aux2⟩) cs_a cb_a false
          (g.get ⟨e₁.node, .aux2⟩) (wlab ⟨e₁.node, .aux2⟩) (q ++ cs_a)
          (((e₁.node, q ++ cs_a) :: cb_in) ++ cb_a) false := RBSub.lam_prin hsub hk hp
      obtain ⟨_, _, hget, _⟩ := d0_arg_wire_untouched c hdpl hRa hxa h1 h2 hneg hstep
      rw [hget]
      refine .sub1 (cb_in := (e₁.node, q ++ cs_a) :: cb_in)
        (pre' := (e₁.node, q ++ extra ++ cs_a) :: pre')
        hcs₁ (by rw [hcb', hcs₁]; rfl) hRa hsub_l1 hstep ?_
      intro m qm hm
      rcases List.mem_cons.mp hm with heq | htl
      · obtain ⟨rfl, hqeq⟩ := Prod.mk.inj heq
        have : qm = q := List.append_cancel_right hqeq
        subst this; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (hmap m qm htl)
  | @app_fn e₁ acc₁ cs₁ cb₁ inFn₁ hprev hk' hp ih =>
    have hact' := (RBSub.active_pol c.wf' c.pol' hprev hy'_act hy'_pol).1
    obtain ⟨h1, h2, hact⟩ := c.active'.mp hact'
    have hk : g.kindOf e₁.node = .app := by rw [← c.kind' h1 h2]; exact hk'
    have hxa : g.Active ⟨e₁.node, .prin⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e₁.node, .prin⟩ = false := by simp [epPol, hk]
    cases ih with
    | @sub0 acc cb inFn pre' hcb' hsub hmem =>
      exact d0_sub_wire_mode0 c hdpl hRy hxa h1 h2 hneg hcb' (RBSub.app_fn hsub hk hp) hmem
    | @sub1 acc_a cs_a cb_a inFn_a extra acc_l1 cb_l1 inFn_l1 q acc cb_in inFn pre'
        hcs₁ hcb' hRa hsub_l1 hsub hmap =>
      have hstep := RBSub.app_fn hsub hk hp
      obtain ⟨_, _, hget, _⟩ := d0_arg_wire_untouched c hdpl hRa hxa h1 h2 hneg hstep
      rw [hget]; exact .sub1 hcs₁ hcb' hRa hsub_l1 hstep hmap
  | @app_arg e₁ acc₁ cs₁ cb₁ inFn₁ hprev hk' hp ih =>
    have hact' := (RBSub.active_pol c.wf' c.pol' hprev hy'_act hy'_pol).1
    obtain ⟨h1, h2, hact⟩ := c.active'.mp hact'
    have hk : g.kindOf e₁.node = .app := by rw [← c.kind' h1 h2]; exact hk'
    have hxa : g.Active ⟨e₁.node, .aux2⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e₁.node, .aux2⟩ = false := by simp [epPol, hk]
    cases ih with
    | @sub0 acc cb inFn pre' hcb' hsub hmem =>
      exact d0_sub_wire_mode0 c hdpl hRy hxa h1 h2 hneg hcb' (RBSub.app_arg hsub hk hp) hmem
    | @sub1 acc_a cs_a cb_a inFn_a extra acc_l1 cb_l1 inFn_l1 q acc cb_in inFn pre'
        hcs₁ hcb' hRa hsub_l1 hsub hmap =>
      have hstep := RBSub.app_arg hsub hk hp
      obtain ⟨_, _, hget, _⟩ := d0_arg_wire_untouched c hdpl hRa hxa h1 h2 hneg hstep
      rw [hget]; exact .sub1 hcs₁ hcb' hRa hsub_l1 hstep hmap
  | @fan_aux1 e₁ acc₁ cs₁ cb₁ inFn₁ hprev hk' hp hn ih =>
    obtain ⟨hact', hpol'⟩ := RBSub.active_pol c.wf' c.pol' hprev hy'_act hy'_pol
    obtain ⟨h1, h2, hact⟩ := c.active'.mp hact'
    have hk : g.kindOf e₁.node = .fan := by rw [← c.kind' h1 h2]; exact hk'
    have hd : d e₁.node = true := by unfold epPol at hpol'; rw [hk', hp] at hpol'; exact hpol'
    have hxa : g.Active ⟨e₁.node, .prin⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e₁.node, .prin⟩ = false := by simp [epPol, hk, hd]
    cases ih with
    | @sub0 acc cb inFn pre' hcb' hsub hmem =>
      exact d0_sub_wire_mode0 c hdpl hRy hxa h1 h2 hneg hcb' (RBSub.fan_aux1 hsub hk hp hn) hmem
    | @sub1 acc_a cs_a cb_a inFn_a extra acc_l1 cb_l1 inFn_l1 q acc cb_in inFn pre'
        hcs₁ hcb' hRa hsub_l1 hsub hmap =>
      have hn_g : color e₁.node ∉ (q ++ cs_a).map Prod.fst := by
        intro hmem; apply hn; rw [hcs₁]
        simp only [List.map_append, List.mem_append] at hmem ⊢
        rcases hmem with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
      have hstep := RBSub.fan_aux1 hsub hk hp hn_g
      obtain ⟨_, _, hget, _⟩ := d0_arg_wire_untouched c hdpl hRa hxa h1 h2 hneg hstep
      rw [hget]; exact .sub1 (q := (color e₁.node, false) :: q) (by simp [hcs₁]) hcb' hRa hsub_l1 hstep hmap
  | @fan_aux2 e₁ acc₁ cs₁ cb₁ inFn₁ hprev hk' hp hn ih =>
    obtain ⟨hact', hpol'⟩ := RBSub.active_pol c.wf' c.pol' hprev hy'_act hy'_pol
    obtain ⟨h1, h2, hact⟩ := c.active'.mp hact'
    have hk : g.kindOf e₁.node = .fan := by rw [← c.kind' h1 h2]; exact hk'
    have hd : d e₁.node = true := by unfold epPol at hpol'; rw [hk', hp] at hpol'; exact hpol'
    have hxa : g.Active ⟨e₁.node, .prin⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e₁.node, .prin⟩ = false := by simp [epPol, hk, hd]
    cases ih with
    | @sub0 acc cb inFn pre' hcb' hsub hmem =>
      exact d0_sub_wire_mode0 c hdpl hRy hxa h1 h2 hneg hcb' (RBSub.fan_aux2 hsub hk hp hn) hmem
    | @sub1 acc_a cs_a cb_a inFn_a extra acc_l1 cb_l1 inFn_l1 q acc cb_in inFn pre'
        hcs₁ hcb' hRa hsub_l1 hsub hmap =>
      have hn_g : color e₁.node ∉ (q ++ cs_a).map Prod.fst := by
        intro hmem; apply hn; rw [hcs₁]
        simp only [List.map_append, List.mem_append] at hmem ⊢
        rcases hmem with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
      have hstep := RBSub.fan_aux2 hsub hk hp hn_g
      obtain ⟨_, _, hget, _⟩ := d0_arg_wire_untouched c hdpl hRa hxa h1 h2 hneg hstep
      rw [hget]; exact .sub1 (q := (color e₁.node, true) :: q) (by simp [hcs₁]) hcb' hRa hsub_l1 hstep hmap
  | @fan_prin_false e₁ acc₁ col cs₁ cb₁ inFn₁ hprev hk' hp hc ih =>
    obtain ⟨hact', hpol'⟩ := RBSub.active_pol c.wf' c.pol' hprev hy'_act hy'_pol
    obtain ⟨h1, h2, hact⟩ := c.active'.mp hact'
    have hk : g.kindOf e₁.node = .fan := by rw [← c.kind' h1 h2]; exact hk'
    have hd : d e₁.node = false := by
      unfold epPol at hpol'; rw [hk', hp] at hpol'; cases h : d e₁.node <;> simp_all
    have hxa : g.Active ⟨e₁.node, .aux1⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e₁.node, .aux1⟩ = false := by simp [epPol, hk, hd]
    cases ih with
    | @sub0 acc cb inFn pre' hcb' hsub hmem =>
      exact d0_sub_wire_mode0 c hdpl hRy hxa h1 h2 hneg hcb' (RBSub.fan_prin_false hsub hk hp hc) hmem
    | @sub1 acc_a cs_a cb_a inFn_a extra acc_l1 cb_l1 inFn_l1 q acc cb_in inFn pre'
        hcs₁ hcb' hRa hsub_l1 hsub hmap =>
      have hqne := d0_arg_fan_prin_nonempty c hdpl hRa hsub hk hp
      cases q with
      | nil => exact absurd rfl hqne
      | cons hdq q' =>
        simp only [List.cons_append, List.cons.injEq] at hcs₁
        obtain ⟨rfl, hcs''⟩ := hcs₁
        have hstep := RBSub.fan_prin_false hsub hk hp hc
        obtain ⟨_, _, hget, _⟩ := d0_arg_wire_untouched c hdpl hRa hxa h1 h2 hneg hstep
        rw [hget]; exact .sub1 (q := q') hcs'' hcb' hRa hsub_l1 hstep hmap
  | @fan_prin_true e₁ acc₁ col cs₁ cb₁ inFn₁ hprev hk' hp hc ih =>
    obtain ⟨hact', hpol'⟩ := RBSub.active_pol c.wf' c.pol' hprev hy'_act hy'_pol
    obtain ⟨h1, h2, hact⟩ := c.active'.mp hact'
    have hk : g.kindOf e₁.node = .fan := by rw [← c.kind' h1 h2]; exact hk'
    have hd : d e₁.node = false := by
      unfold epPol at hpol'; rw [hk', hp] at hpol'; cases h : d e₁.node <;> simp_all
    have hxa : g.Active ⟨e₁.node, .aux2⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e₁.node, .aux2⟩ = false := by simp [epPol, hk, hd]
    cases ih with
    | @sub0 acc cb inFn pre' hcb' hsub hmem =>
      exact d0_sub_wire_mode0 c hdpl hRy hxa h1 h2 hneg hcb' (RBSub.fan_prin_true hsub hk hp hc) hmem
    | @sub1 acc_a cs_a cb_a inFn_a extra acc_l1 cb_l1 inFn_l1 q acc cb_in inFn pre'
        hcs₁ hcb' hRa hsub_l1 hsub hmap =>
      have hqne := d0_arg_fan_prin_nonempty c hdpl hRa hsub hk hp
      cases q with
      | nil => exact absurd rfl hqne
      | cons hdq q' =>
        simp only [List.cons_append, List.cons.injEq] at hcs₁
        obtain ⟨rfl, hcs''⟩ := hcs₁
        have hstep := RBSub.fan_prin_true hsub hk hp hc
        obtain ⟨_, _, hget, _⟩ := d0_arg_wire_untouched c hdpl hRa hxa h1 h2 hneg hstep
        rw [hget]; exact .sub1 (q := q') hcs'' hcb' hRa hsub_l1 hstep hmap

/-! ### Path Invariants: `color_lt`, `d1_exact`, `d1_conf`, `d0_balanced_lam`, `d0_balanced_app`, `inside_or_outside` -/

theorem f_color_lt (c : Ctx g K d dp ty color wlab u Done a l) :
    ∀ f, (g.stepAppLam a l).kindOf f = .fan → color f < K := by
  intro f hf'
  obtain ⟨_, _, hkeq⟩ := c.live (i := f) (by rw [hf']; decide)
  exact c.hs.color_lt f (hkeq.symm.trans hf')

theorem f_d1_exact (c : Ctx g K d dp ty color wlab u Done a l) :
    ∀ m acc' cs' cb' inFn',
      (g.stepAppLam a l).kindOf m = .lam → dp m = true →
      RBReach (g.stepAppLam a l) color (wlabAL g d wlab c.α a l) ⟨m, .aux1⟩ acc' cs' cb' inFn' →
      (m, cs') ∈ cb' := by
  intro m acc' cs' cb' inFn' hm' hdm hR'
  obtain ⟨hm1, hm2, hkeq⟩ := c.live (by rw [hm']; decide)
  have hm : g.kindOf m = .lam := hkeq.symm.trans hm'
  cases reach_rev c hR' with
  | @mode0 acc cb inFn _ _ hRg hsub_cb _ =>
    exact hsub_cb (m, cs') (c.hs.d1_exact m acc cs' cb inFn hm hdm hRg) hm2
  | @mode1 acc_a cs_a cb_a inFn_a extra cb_l1' acc_l1 cb_l1 inFn_l1 q acc cb_in cb_in' inFn
      hdpl _ _ hcs' hcb' hRa _ _ _ _ hsub hcb_in _ _ _ =>
    have hRm : RBReach g color wlab ⟨m, .aux1⟩ acc (q ++ cs_a) (cb_in ++ cb_a) inFn :=
      RBSub.trans hRa (RBSub.trans (RBSub.app_arg .refl c.ha rfl) hsub)
    have hmem := c.hs.d1_exact m acc (q ++ cs_a) (cb_in ++ cb_a) inFn hm hdm hRm
    rcases List.mem_append.mp hmem with hin | ha
    · rw [hcb', hcs']
      exact List.mem_append_left _ (hcb_in m q hin)
    · exfalso
      obtain ⟨_, _, acc_m, cb_m, inFn_m, _, hRmp, hsub_ma⟩ := el_global_suffix hRa m (q ++ cs_a) ha
      exact c.hs.d1_conf m acc_m (q ++ cs_a) cb_m inFn_m ⟨a, .aux1⟩ acc_a cs_a cb_a inFn_a
        acc (cb_in ++ cb_a) inFn hm hdm hRmp hsub_ma (c.samed.trans hdpl)
        (RBSub.trans (RBSub.app_arg .refl c.ha rfl) hsub)

/-- Helper: if `(m, cs₀)` appears in BOTH `pre'` and `cbx'` of `cb' = pre' ++ cbx'` in `g'`,
this contradicts `RBReach.cb_nodup_erase` in `g'`! -/
theorem cb_nodup_contradiction (c : Ctx g K d dp ty color wlab u Done a l)
    {e' acc' cs' cb' inFn' pre' cbx' m cs₀}
    (hR' : RBReach (g.stepAppLam a l) color (wlabAL g d wlab c.α a l) e' acc' cs' cb' inFn')
    (hcb' : cb' = pre' ++ cbx') (h1 : (m, cs₀) ∈ pre') (h2 : (m, cs₀) ∈ cbx') : False := by
  have hnd := RBReach.cb_nodup_erase c.wf' c.pol' hR'
  rw [hcb', eraseBinders, List.map_append, List.nodup_append] at hnd
  have hm1 : (m, cs₀.map Prod.snd) ∈ pre'.map (fun p => (p.1, p.2.map Prod.snd)) :=
    List.mem_map.mpr ⟨(m, cs₀), h1, rfl⟩
  have hm2 : (m, cs₀.map Prod.snd) ∈ cbx'.map (fun p => (p.1, p.2.map Prod.snd)) :=
    List.mem_map.mpr ⟨(m, cs₀), h2, rfl⟩
  exact hnd.2.2 _ hm1 _ hm2 rfl

theorem f_d1_conf (c : Ctx g K d dp ty color wlab u Done a l) :
    ∀ m acc₀' cs₀ cb₀' inFn₀' x accx' csx' cbx' inFnx' acc' cb' inFn',
      (g.stepAppLam a l).kindOf m = .lam → dp m = true →
      RBReach (g.stepAppLam a l) color (wlabAL g d wlab c.α a l) ⟨m, .prin⟩ acc₀' cs₀ cb₀' inFn₀' →
      RBSub (g.stepAppLam a l) color (wlabAL g d wlab c.α a l)
        ((g.stepAppLam a l).get ⟨m, .aux2⟩) (wlabAL g d wlab c.α a l ⟨m, .aux2⟩)
        cs₀ ((m, cs₀) :: cb₀') false x accx' csx' cbx' inFnx' →
      dp x.node = false →
      RBSub (g.stepAppLam a l) color (wlabAL g d wlab c.α a l)
        x accx' csx' cbx' inFnx' ⟨m, .aux1⟩ acc' cs₀ cb' inFn' → False := by
  intro m acc₀' cs₀ cb₀' inFn₀' x accx' csx' cbx' inFnx' acc' cb' inFn'
    hm' hdm hRm' hsub1' hdx hsub2'
  obtain ⟨hm1, hm2, hkeq⟩ := c.live (by rw [hm']; decide)
  have hm : g.kindOf m = .lam := hkeq.symm.trans hm'
  have hRx' : RBReach (g.stepAppLam a l) color (wlabAL g d wlab c.α a l) x accx' csx' cbx' inFnx' :=
    RBSub.trans (RBSub.lam_prin hRm' hm' rfl) hsub1'
  have hRm1' : RBReach (g.stepAppLam a l) color (wlabAL g d wlab c.α a l)
      ⟨m, .aux1⟩ acc' cs₀ cb' inFn' := RBSub.trans hRx' hsub2'
  have hm_in_cbx' : (m, cs₀) ∈ cbx' := by
    obtain ⟨pre1, hcbx'⟩ := RBSub.cb_suffix hsub1'
    rw [hcbx']; simp
  obtain ⟨hx'_act, hx'_pol⟩ := RBReach.active_pol c.wf' c.pol' hRx'
  cases hdpl : dp l with
  | true =>
    cases reach_rev c hRx' with
    | mode1 hfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hdpl] at hfl; cases hfl
    | @mode0 accx cbx inFnx _ hx2 hRx _ _ =>
      have hx_ne_lp : x ≠ ⟨l, .prin⟩ := fun h => hx2 (congrArg Endpoint.node h)
      obtain ⟨acc, cb, inFn, pre', hcb', hsub2, hmem_new⟩ :=
        d1_lift_sub c hdpl hdx hRx .refl (fun _ h => h) hx_ne_lp hx'_act hx'_pol
          ⟨accx, cbx, inFnx, .refl, fun _ h _ => h⟩ hsub2'
      have hRm1 : RBReach g color wlab ⟨m, .aux1⟩ acc cs₀ cb inFn := RBSub.trans hRx hsub2
      have hmem := c.hs.d1_exact m acc cs₀ cb inFn hm hdm hRm1
      rcases hmem_new (m, cs₀) hmem hm2 with hcbx | hpre
      · obtain ⟨_, _, acc_m, cb_m, inFn_m, _, hRmp, hsub_mx⟩ := el_global_suffix hRx m cs₀ hcbx
        exact c.hs.d1_conf m acc_m cs₀ cb_m inFn_m x accx csx' cbx inFnx acc cb inFn
          hm hdm hRmp hsub_mx hdx hsub2
      · exact cb_nodup_contradiction c hRm1' hcb' hpre hm_in_cbx'
  | false =>
    cases reach_rev c hRx' with
    | @mode0 accx cbx inFnx _ _ hRx _ _ =>
      cases d0_mode0_sub_rev c hdpl hRx hx'_act hx'_pol
          (.sub0 (pre' := []) rfl .refl (fun _ h _ => Or.inl h)) hsub2' with
      | @sub0 acc cb inFn pre' hcb' hsub2 hmem_new =>
        have hRm1 : RBReach g color wlab ⟨m, .aux1⟩ acc cs₀ cb inFn := RBSub.trans hRx hsub2
        have hmem := c.hs.d1_exact m acc cs₀ cb inFn hm hdm hRm1
        rcases hmem_new (m, cs₀) hmem hm2 with hcbx | hpre
        · obtain ⟨_, _, acc_m, cb_m, inFn_m, _, hRmp, hsub_mx⟩ := el_global_suffix hRx m cs₀ hcbx
          exact c.hs.d1_conf m acc_m cs₀ cb_m inFn_m x accx csx' cbx inFnx acc cb inFn
            hm hdm hRmp hsub_mx hdx hsub2
        · exact cb_nodup_contradiction c hRm1' hcb' hpre hm_in_cbx'
      | @sub1 acc_a cs_a cb_a inFn_a extra _ _ _ q acc cb_in inFn pre'
          hcs₀ hcb' hRa _ hsub_am hmap =>
        have hRm1 : RBReach g color wlab ⟨m, .aux1⟩ acc (q ++ cs_a) (cb_in ++ cb_a) inFn :=
          RBSub.trans hRa (RBSub.trans (RBSub.app_arg .refl c.ha rfl) hsub_am)
        have hmem := c.hs.d1_exact m acc (q ++ cs_a) (cb_in ++ cb_a) inFn hm hdm hRm1
        rcases List.mem_append.mp hmem with hin | ha
        · exact cb_nodup_contradiction c hRm1' hcb' (hcs₀ ▸ hmap m q hin) hm_in_cbx'
        · obtain ⟨_, _, acc_m, cb_m, inFn_m, _, hRmp, hsub_ma⟩ := el_global_suffix hRa m (q ++ cs_a) ha
          exact c.hs.d1_conf m acc_m (q ++ cs_a) cb_m inFn_m ⟨a, .aux1⟩ acc_a cs_a cb_a inFn_a
            acc (cb_in ++ cb_a) inFn hm hdm hRmp hsub_ma (c.samed.trans hdpl)
            (RBSub.trans (RBSub.app_arg .refl c.ha rfl) hsub_am)
    | @mode1 acc_a cs_a cb_a inFn_a extra cb_l1' acc_l1 cb_l1 inFn_l1 qx accx cb_inx cb_inx' inFnx
        _ _ _ hcsx' _ hRa _ _ _ _ hsub_ax _ _ _ _ =>
      obtain ⟨qm, acc, cb_new, inFn, pre', hcs₀, hcb', hsub2, hmap⟩ :=
        d0_arg_sub_rev c hdpl hRa hsub_ax hx'_act hx'_pol (hcsx' ▸ hsub2')
      have hRx_g : RBReach g color wlab x accx (qx ++ cs_a) (cb_inx ++ cb_a) inFnx :=
        RBSub.trans hRa (RBSub.trans (RBSub.app_arg .refl c.ha rfl) hsub_ax)
      have hRm1 : RBReach g color wlab ⟨m, .aux1⟩ acc (qm ++ cs_a) (cb_new ++ cb_inx ++ cb_a) inFn := by
        simpa [List.append_assoc] using RBSub.trans hRx_g hsub2
      have hmem := c.hs.d1_exact m acc (qm ++ cs_a) (cb_new ++ cb_inx ++ cb_a) inFn hm hdm hRm1
      rw [List.append_assoc] at hmem
      rcases List.mem_append.mp hmem with hnew | hold
      · exact cb_nodup_contradiction c hRm1' hcb' (hcs₀ ▸ hmap m qm hnew) hm_in_cbx'
      · obtain ⟨_, _, acc_m, cb_m, inFn_m, _, hRmp, hsub_mx⟩ := el_global_suffix hRx_g m (qm ++ cs_a) hold
        exact c.hs.d1_conf m acc_m (qm ++ cs_a) cb_m inFn_m x accx (qx ++ cs_a) (cb_inx ++ cb_a) inFnx
          acc (cb_new ++ (cb_inx ++ cb_a)) inFn hm hdm hRmp hsub_mx hdx hsub2

theorem f_d0_lam (c : Ctx g K d dp ty color wlab u Done a l) :
    ∀ m acc₀' cs₀' cb₀' inFn₀' e' acc' cs' cb' inFn',
      (g.stepAppLam a l).kindOf m = .lam → dp m = false →
      RBReach (g.stepAppLam a l) color (wlabAL g d wlab c.α a l) ⟨m, .prin⟩ acc₀' cs₀' cb₀' inFn₀' →
      RBSub (g.stepAppLam a l) color (wlabAL g d wlab c.α a l)
        ((g.stepAppLam a l).get ⟨m, .aux2⟩) (wlabAL g d wlab c.α a l ⟨m, .aux2⟩)
        cs₀' ((m, cs₀') :: cb₀') false e' acc' cs' cb' inFn' →
      ∃ pfx, cs' = pfx ++ cs₀' := by
  intro m acc₀' cs₀' cb₀' inFn₀' e' acc' cs' cb' inFn' hm' hdm hRm' hsub'
  obtain ⟨hm1, hm2, hkeq⟩ := c.live (by rw [hm']; decide)
  have hm : g.kindOf m = .lam := hkeq.symm.trans hm'
  have hactm : g.Active ⟨m, .aux2⟩ :=
    ⟨c.wf.active_of_kindOf_ne_dead (by rw [hm]; decide), by simp [hm, NodeKind.hasPort]⟩
  have hnegm : epPol g d ⟨m, .aux2⟩ = false := by simp [epPol, hm]
  have hR_body' := RBSub.lam_prin hRm' hm' rfl
  obtain ⟨hy'_act, hy'_pol⟩ := RBReach.active_pol c.wf' c.pol' hR_body'
  have hy_ne_lp : g.get ⟨m, .aux2⟩ ≠ ⟨l, .prin⟩ := fun h => by
    have := c.get_inj hactm (c.acta .prin) (h.trans c.pr.symm); simp at this
  cases hdpl : dp l with
  | true =>
    cases reach_rev c hRm' with
    | mode1 hfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hdpl] at hfl; cases hfl
    | @mode0 accm cbm inFnm _ _ hRm _ _ =>
      have hstep0 : RBSub g color wlab ⟨m, .prin⟩ accm cs₀' cbm inFnm
          (g.get ⟨m, .aux2⟩) (wlab ⟨m, .aux2⟩) cs₀' ((m, cs₀') :: cbm) false :=
        RBSub.lam_prin .refl hm rfl
      have hno_l : ∀ s, (l, s) ∈ (m, cs₀') :: cbm → (l, s) ∈ cbm := fun s hs => by
        rcases List.mem_cons.mp hs with heq | htl
        · exact absurd (Prod.mk.inj heq).1.symm hm2
        · exact htl
      have hbase := d1_lift_wire c hdpl hdm hRm hstep0 hno_l hy_ne_lp hactm hm1 hm2 hnegm .refl
      obtain ⟨acc, cb, inFn, _, _, hsub, _⟩ :=
        d1_lift_sub c hdpl hdm hRm hstep0 hno_l hy_ne_lp hy'_act hy'_pol hbase hsub'
      exact c.hs.d0_balanced_lam m accm cs₀' cbm inFnm e' acc cs' cb inFn hm hdm hRm hsub
  | false =>
    cases reach_rev c hRm' with
    | @mode0 accm cbm inFnm _ _ hRm _ _ =>
      have hRy := RBSub.lam_prin hRm hm rfl
      have hbase := d0_sub_wire_mode0 c hdpl hRy hactm hm1 hm2 hnegm
        (pre' := []) (cby' := (m, cs₀') :: cb₀') rfl .refl (fun _ h _ => Or.inl h)
      cases d0_mode0_sub_rev c hdpl hRy hy'_act hy'_pol hbase hsub' with
      | @sub0 acc cb inFn _ _ hsub _ =>
        exact c.hs.d0_balanced_lam m accm cs₀' cbm inFnm e' acc cs' cb inFn hm hdm hRm hsub
      | @sub1 acc_a cs_a cb_a inFn_a extra acc_l1 cb_l1 inFn_l1 q _ _ _ _ hcs' _ _ hsub_l1 _ _ =>
        obtain ⟨pfx1, hpfx1⟩ := c.hs.d0_balanced_lam m accm cs₀' cbm inFnm
          ⟨l, .aux1⟩ acc_l1 (extra ++ cs_a) cb_l1 inFn_l1 hm hdm hRm hsub_l1
        exact ⟨q ++ pfx1, by rw [hcs', List.append_assoc, hpfx1, ← List.append_assoc]⟩
    | @mode1 acc_a cs_a cb_a inFn_a extra cb_l1' acc_l1 cb_l1 inFn_l1 q₀ accm cb_in cb_in' inFnm
        _ _ _ hcs₀' _ hRa _ _ _ _ hsub_am _ _ _ _ =>
      have hstep_m := RBSub.lam_prin hsub_am hm rfl
      obtain ⟨_, _, hget, _⟩ := d0_arg_wire_untouched c hdpl hRa hactm hm1 hm2 hnegm hstep_m
      rw [hget] at hsub' hy'_act hy'_pol
      obtain ⟨q, acc, cb_new, inFn, _, hcs', _, hsub_m, _⟩ :=
        d0_arg_sub_rev c hdpl hRa hstep_m hy'_act hy'_pol (hcs₀' ▸ hsub')
      have hRm : RBReach g color wlab ⟨m, .prin⟩ accm (q₀ ++ cs_a) (cb_in ++ cb_a) inFnm :=
        RBSub.trans hRa (RBSub.trans (RBSub.app_arg .refl c.ha rfl) hsub_am)
      obtain ⟨pfx, hpfx⟩ := c.hs.d0_balanced_lam m accm (q₀ ++ cs_a) (cb_in ++ cb_a) inFnm
        e' acc (q ++ cs_a) (cb_new ++ (m, q₀ ++ cs_a) :: (cb_in ++ cb_a)) inFn hm hdm hRm hsub_m
      have hq : q = pfx ++ q₀ := List.append_cancel_right (by simpa [List.append_assoc] using hpfx)
      exact ⟨pfx, by rw [hcs', hq, hcs₀']; simp [List.append_assoc]⟩

theorem f_d0_app (c : Ctx g K d dp ty color wlab u Done a l) :
    ∀ ap acc₀' cs₀' cb₀' inFn₀' e' acc' cs' cb' inFn',
      (g.stepAppLam a l).kindOf ap = .app → dp ap = false →
      RBReach (g.stepAppLam a l) color (wlabAL g d wlab c.α a l) ⟨ap, .aux1⟩ acc₀' cs₀' cb₀' inFn₀' →
      RBSub (g.stepAppLam a l) color (wlabAL g d wlab c.α a l)
        ((g.stepAppLam a l).get ⟨ap, .aux2⟩) (wlabAL g d wlab c.α a l ⟨ap, .aux2⟩)
        cs₀' cb₀' false e' acc' cs' cb' inFn' →
      ∃ pfx, cs' = pfx ++ cs₀' := by
  intro ap acc₀' cs₀' cb₀' inFn₀' e' acc' cs' cb' inFn' hap' hdap hRap' hsub'
  obtain ⟨ha1, ha2, hkeq⟩ := c.live (by rw [hap']; decide)
  have hap : g.kindOf ap = .app := hkeq.symm.trans hap'
  have hactap : g.Active ⟨ap, .aux2⟩ :=
    ⟨c.wf.active_of_kindOf_ne_dead (by rw [hap]; decide), by simp [hap, NodeKind.hasPort]⟩
  have hnegap : epPol g d ⟨ap, .aux2⟩ = false := by simp [epPol, hap]
  have hR_arg' := RBSub.app_arg hRap' hap' rfl
  obtain ⟨hy'_act, hy'_pol⟩ := RBReach.active_pol c.wf' c.pol' hR_arg'
  have hy_ne_lp : g.get ⟨ap, .aux2⟩ ≠ ⟨l, .prin⟩ := fun h => by
    have := c.get_inj hactap (c.acta .prin) (h.trans c.pr.symm); simp at this
  cases hdpl : dp l with
  | true =>
    cases reach_rev c hRap' with
    | mode1 hfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hdpl] at hfl; cases hfl
    | @mode0 accap cbap inFnap _ _ hRap _ _ =>
      have hstep0 : RBSub g color wlab ⟨ap, .aux1⟩ accap cs₀' cbap inFnap
          (g.get ⟨ap, .aux2⟩) (wlab ⟨ap, .aux2⟩) cs₀' cbap false :=
        RBSub.app_arg .refl hap rfl
      have hbase := d1_lift_wire c hdpl hdap hRap hstep0 (fun _ h => h) hy_ne_lp hactap ha1 ha2 hnegap .refl
      obtain ⟨acc, cb, inFn, _, _, hsub, _⟩ :=
        d1_lift_sub c hdpl hdap hRap hstep0 (fun _ h => h) hy_ne_lp hy'_act hy'_pol hbase hsub'
      exact c.hs.d0_balanced_app ap accap cs₀' cbap inFnap e' acc cs' cb inFn hap hdap hRap hsub
  | false =>
    cases reach_rev c hRap' with
    | @mode0 accap cbap inFnap _ _ hRap _ _ =>
      have hRy := RBSub.app_arg hRap hap rfl
      have hbase := d0_sub_wire_mode0 c hdpl hRy hactap ha1 ha2 hnegap
        (pre' := []) (cby' := cb₀') rfl .refl (fun _ h _ => Or.inl h)
      cases d0_mode0_sub_rev c hdpl hRy hy'_act hy'_pol hbase hsub' with
      | @sub0 acc cb inFn _ _ hsub _ =>
        exact c.hs.d0_balanced_app ap accap cs₀' cbap inFnap e' acc cs' cb inFn hap hdap hRap hsub
      | @sub1 acc_a cs_a cb_a inFn_a extra acc_l1 cb_l1 inFn_l1 q _ _ _ _ hcs' _ _ hsub_l1 _ _ =>
        obtain ⟨pfx1, hpfx1⟩ := c.hs.d0_balanced_app ap accap cs₀' cbap inFnap
          ⟨l, .aux1⟩ acc_l1 (extra ++ cs_a) cb_l1 inFn_l1 hap hdap hRap hsub_l1
        exact ⟨q ++ pfx1, by rw [hcs', List.append_assoc, hpfx1, ← List.append_assoc]⟩
    | @mode1 acc_a cs_a cb_a inFn_a extra cb_l1' acc_l1 cb_l1 inFn_l1 q₀ accap cb_in cb_in' inFnap
        _ _ _ hcs₀' _ hRa _ _ _ _ hsub_aap _ _ _ _ =>
      have hstep_ap := RBSub.app_arg hsub_aap hap rfl
      obtain ⟨_, _, hget, _⟩ := d0_arg_wire_untouched c hdpl hRa hactap ha1 ha2 hnegap hstep_ap
      rw [hget] at hsub' hy'_act hy'_pol
      obtain ⟨q, acc, cb_new, inFn, _, hcs', _, hsub_ap, _⟩ :=
        d0_arg_sub_rev c hdpl hRa hstep_ap hy'_act hy'_pol (hcs₀' ▸ hsub')
      have hRap : RBReach g color wlab ⟨ap, .aux1⟩ accap (q₀ ++ cs_a) (cb_in ++ cb_a) inFnap :=
        RBSub.trans hRa (RBSub.trans (RBSub.app_arg .refl c.ha rfl) hsub_aap)
      obtain ⟨pfx, hpfx⟩ := c.hs.d0_balanced_app ap accap (q₀ ++ cs_a) (cb_in ++ cb_a) inFnap
        e' acc (q ++ cs_a) (cb_new ++ (cb_in ++ cb_a)) inFn hap hdap hRap hsub_ap
      have hq : q = pfx ++ q₀ := List.append_cancel_right (by simpa [List.append_assoc] using hpfx)
      exact ⟨pfx, by rw [hcs', hq, hcs₀']; simp [List.append_assoc]⟩

theorem f_io (c : Ctx g K d dp ty color wlab u Done a l) :
    ∀ m col,
      (g.stepAppLam a l).kindOf m = .lam → dp m = false → col < K →
      (∀ e' acc' cs' cb' inFn',
        RBReach (g.stepAppLam a l) color (wlabAL g d wlab c.α a l) e' acc' cs' cb' inFn' →
        (g.stepAppLam a l).kindOf e'.node = .fan → (e'.port = .aux1 ∨ e'.port = .aux2) →
        color e'.node = col → m ∈ cb'.map Prod.fst) ∨
      (∀ acc' cs' cb' inFn' csLam' pfx',
        RBReach (g.stepAppLam a l) color (wlabAL g d wlab c.α a l) ⟨m, .aux1⟩ acc' cs' cb' inFn' →
        lookupCBinder m cs' cb' = some csLam' →
        cs' = pfx' ++ csLam' → col ∉ pfx'.map Prod.fst) := by
  intro m col hm' hdm hcol_lt
  obtain ⟨hm1, hm2, hkeq⟩ := c.live (by rw [hm']; decide)
  have hm : g.kindOf m = .lam := hkeq.symm.trans hm'
  -- Decide on branch A (`hIn`) in `g` via `Classical.em`:
  by_cases hA : ∀ e acc cs cb inFn,
      RBReach g color wlab e acc cs cb inFn →
      g.kindOf e.node = .fan → (e.port = .aux1 ∨ e.port = .aux2) →
      color e.node = col → m ∈ cb.map Prod.fst
  · left
    intro e' acc' cs' cb' inFn' hR' hkf' hpf hceq
    obtain ⟨_, _, hkf_eq⟩ := c.live (i := e'.node) (by rw [hkf']; decide)
    have hkf : g.kindOf e'.node = .fan := hkf_eq.symm.trans hkf'
    cases reach_rev c hR' with
    | @mode0 acc cb inFn _ _ hRg hsub_cb _ =>
      have hmem := hA e' acc cs' cb inFn hRg hkf hpf hceq
      obtain ⟨p, hp, hpfst⟩ := List.mem_map.mp hmem
      exact List.mem_map.mpr ⟨p, hsub_cb p hp (hpfst ▸ hm2), hpfst⟩
    | @mode1 acc_a cs_a cb_a inFn_a extra cb_l1' acc_l1 cb_l1 inFn_l1 q acc cb_in cb_in' inFn
        _ _ _ _ hcb' hRa _ _ hcba_sub _ hsub hcb_in hcb_in_suf _ _ =>
      have hRg : RBReach g color wlab e' acc (q ++ cs_a) (cb_in ++ cb_a) inFn :=
        RBSub.trans hRa (RBSub.trans (RBSub.app_arg .refl c.ha rfl) hsub)
      have hmem := hA e' acc (q ++ cs_a) (cb_in ++ cb_a) inFn hRg hkf hpf hceq
      obtain ⟨⟨n, st⟩, hp, hnf⟩ := List.mem_map.mp hmem
      simp only at hnf; subst n
      rw [hcb']
      rcases List.mem_append.mp hp with hin | ha
      · obtain ⟨qm, rfl⟩ := hcb_in_suf (m, st) hin
        exact List.mem_map.mpr ⟨(m, qm ++ extra ++ cs_a),
          List.mem_append_left _ (hcb_in m qm hin), rfl⟩
      · exact List.mem_map.mpr ⟨(m, st),
          List.mem_append_right _ (hcba_sub (m, st) ha hm2), rfl⟩
  · right
    have hB : ∀ acc cs cb inFn csLam pfx,
        RBReach g color wlab ⟨m, .aux1⟩ acc cs cb inFn →
        lookupCBinder m cs cb = some csLam →
        cs = pfx ++ csLam → col ∉ pfx.map Prod.fst := by
      rcases c.hs.inside_or_outside m col hm hdm hcol_lt with h1 | h2
      · exact absurd h1 hA
      · exact h2
    intro acc' cs' cb' inFn' csLam' pfx' hR' hlook' hcs'
    cases hdpl : dp l with
    | true =>
      -- Lift `(m, csLam') ∈ cb'` from `m.prin` in `g'` via `d1_lift_sub`!
      have hmem' : (m, csLam') ∈ cb' := lookupCBinder_mem hlook'
      obtain ⟨_, _, acc_m', cb_m', inFn_m', _, hRm', hsub_m'⟩ := el_global_suffix hR' m csLam' hmem'
      cases reach_rev c hRm' with
      | mode1 hfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hdpl] at hfl; cases hfl
      | @mode0 accm cbm inFnm _ _ hRm _ _ =>
        have hactm : g.Active ⟨m, .aux2⟩ :=
          ⟨c.wf.active_of_kindOf_ne_dead (by rw [hm]; decide), by simp [hm, NodeKind.hasPort]⟩
        have hnegm : epPol g d ⟨m, .aux2⟩ = false := by simp [epPol, hm]
        have hR_body' := RBSub.lam_prin hRm' hm' rfl
        obtain ⟨hy'_act, hy'_pol⟩ := RBReach.active_pol c.wf' c.pol' hR_body'
        have hy_ne_lp : g.get ⟨m, .aux2⟩ ≠ ⟨l, .prin⟩ := fun h => by
          have := c.get_inj hactm (c.acta .prin) (h.trans c.pr.symm); simp at this
        have hstep0 : RBSub g color wlab ⟨m, .prin⟩ accm csLam' cbm inFnm
            (g.get ⟨m, .aux2⟩) (wlab ⟨m, .aux2⟩) csLam' ((m, csLam') :: cbm) false :=
          RBSub.lam_prin .refl hm rfl
        have hno_l : ∀ s, (l, s) ∈ (m, csLam') :: cbm → (l, s) ∈ cbm := fun s hs => by
          rcases List.mem_cons.mp hs with heq | htl
          · exact absurd (Prod.mk.inj heq).1.symm hm2
          · exact htl
        have hbase := d1_lift_wire c hdpl hdm hRm hstep0 hno_l hy_ne_lp hactm hm1 hm2 hnegm .refl
        obtain ⟨acc, cb, inFn, _, _, hsub, _⟩ :=
          d1_lift_sub c hdpl hdm hRm hstep0 hno_l hy_ne_lp hy'_act hy'_pol hbase hsub_m'
        have hRm1 : RBReach g color wlab ⟨m, .aux1⟩ acc cs' cb inFn :=
          RBSub.trans (RBSub.lam_prin hRm hm rfl) hsub
        have hm_in_cb : (m, csLam') ∈ cb := by
          obtain ⟨pre_g, hcb_g⟩ := RBSub.cb_suffix hsub
          rw [hcb_g]; simp
        have hsuf : (csLam'.map Prod.snd).isSuffixOf (cs'.map Prod.snd) = true := by
          rw [hcs', List.map_append]; simp [List.isSuffixOf]
        have hlook : lookupCBinder m cs' cb = some csLam' :=
          lookupCBinder_eq_of_unique hm_in_cb hsuf (fun s hs => d0_lam_cb_unique c hm hdm hRm1 hs hm_in_cb)
        exact hB acc cs' cb inFn csLam' pfx' hRm1 hlook hcs'
    | false =>
      cases reach_rev c hR' with
      | @mode0 acc cb inFn _ _ hRg hsub_cb hd0_cb =>
        have hmem_cb' : (m, csLam') ∈ cb' := lookupCBinder_mem hlook'
        have hmem_cb : (m, csLam') ∈ cb := hd0_cb hdpl m csLam' hdm hmem_cb'
        have hsuf : (csLam'.map Prod.snd).isSuffixOf (cs'.map Prod.snd) = true := by
          rw [hcs', List.map_append]; simp [List.isSuffixOf]
        have hlook : lookupCBinder m cs' cb = some csLam' :=
          lookupCBinder_eq_of_unique hmem_cb hsuf (fun s hs => d0_lam_cb_unique c hm hdm hRg hs hmem_cb)
        exact hB acc cs' cb inFn csLam' pfx' hRg hlook hcs'
      | @mode1 acc_a cs_a cb_a inFn_a extra cb_l1' acc_l1 cb_l1 inFn_l1 q acc cb_in cb_in' inFn
          _ _ _ hcs'_eq hcb'_eq hRa hRl1 hlook_l hcba_sub hcba_l1 hsub hcb_in hcb_in_suf hcb_in'_rev hcb_l1'_rev =>
        have hRm1 : RBReach g color wlab ⟨m, .aux1⟩ acc (q ++ cs_a) (cb_in ++ cb_a) inFn :=
          RBSub.trans hRa (RBSub.trans (RBSub.app_arg .refl c.ha rfl) hsub)
        obtain ⟨_, hrb_m, _, _⟩ := LReadbackIn.occurs_of_rbSub hRm1 c.hs.readback
        have ⟨csLam, hlook_g, _⟩ : ∃ csLam, lookupCBinder m (q ++ cs_a) (cb_in ++ cb_a) = some csLam ∧
            m ∈ (cb_in ++ cb_a).map Prod.fst := by
          generalize hst_m : q ++ cs_a = st_m at hrb_m
          cases hrb_m with
          | lam_var _ _ hlu => subst hst_m; exact lookupBinder_eraseBinders_imp_cbinder hlu
          | lam_prin _ hp _ => cases hp
          | _ => simp_all
        have hm_mem : (m, csLam) ∈ cb_in ++ cb_a := lookupCBinder_mem hlook_g
        obtain ⟨_, _, acc_m, cb_m, inFn_m, _, hRmp, hsub_m⟩ := el_global_suffix hRm1 m csLam hm_mem
        obtain ⟨pfx, hpfx⟩ := c.hs.d0_balanced_lam m acc_m csLam cb_m inFn_m
          ⟨m, .aux1⟩ acc (q ++ cs_a) (cb_in ++ cb_a) inFn hm hdm hRmp hsub_m
        have hcol_not_pfx : col ∉ pfx.map Prod.fst := hB acc (q ++ cs_a) (cb_in ++ cb_a) inFn csLam pfx hRm1 hlook_g hpfx
        rcases List.mem_append.mp hm_mem with hin | ha
        · -- Case A: `(m, csLam) ∈ cb_in`
          obtain ⟨qm, hcsLam_eq⟩ := hcb_in_suf (m, csLam) hin
          simp only at hcsLam_eq
          have hq_eq : q = pfx ++ qm :=
            List.append_cancel_right (by simpa [hcsLam_eq, List.append_assoc] using hpfx)
          have hmem_in' : (m, qm ++ extra ++ cs_a) ∈ cb_in' := hcb_in m qm (hcsLam_eq ▸ hin)
          have huniq_in' : ∀ s, (m, s) ∈ cb_in' → s = qm ++ extra ++ cs_a := fun s hs => by
            obtain ⟨qm', h1, rfl⟩ := hcb_in'_rev m s hdm hs
            have heq := d0_lam_cb_unique c hm hdm hRm1 (List.mem_append_left _ h1) hm_mem
            have hqm : qm' = qm := List.append_cancel_right (heq.trans hcsLam_eq)
            rw [hqm]
          have hsuf' : ((qm ++ extra ++ cs_a).map Prod.snd).isSuffixOf (cs'.map Prod.snd) = true := by
            rw [hcs'_eq, hq_eq]; simp [List.isSuffixOf, List.append_assoc]
          have hlu_in' : lookupCBinder m cs' cb_in' = some (qm ++ extra ++ cs_a) :=
            lookupCBinder_eq_of_unique hmem_in' hsuf' huniq_in'
          have hlu_eq : lookupCBinder m cs' cb' = some (qm ++ extra ++ cs_a) := by
            rw [hcb'_eq]; exact lookupCBinder_append_left_some hlu_in'
          rw [hlook'] at hlu_eq
          have hcsLam' : csLam' = qm ++ extra ++ cs_a := Option.some.inj hlu_eq
          have hpfx_cat : pfx' ++ (qm ++ extra ++ cs_a) = pfx ++ (qm ++ extra ++ cs_a) :=
            calc pfx' ++ (qm ++ extra ++ cs_a) = pfx' ++ csLam' := by rw [hcsLam']
              _ = cs' := hcs'.symm
              _ = q ++ extra ++ cs_a := hcs'_eq
              _ = pfx ++ (qm ++ extra ++ cs_a) := by rw [hq_eq]; simp only [List.append_assoc]
          have hpfx' : pfx' = pfx := List.append_cancel_right hpfx_cat
          rw [hpfx']; exact hcol_not_pfx
        · -- Case B: `(m, csLam) ∈ cb_a`
          have hm_not_in : m ∉ cb_in.map Prod.fst := by
            intro hmin
            obtain ⟨⟨n, st⟩, hst, hnf⟩ := List.mem_map.mp hmin
            simp only at hnf; subst n
            have heq := d0_lam_cb_unique c hm hdm hRm1 (List.mem_append_left _ hst) (List.mem_append_right _ ha)
            subst heq
            have hnd := RBReach.cb_nodup_erase c.wf c.pol hRm1
            rw [eraseBinders, List.map_append, List.nodup_append] at hnd
            exact hnd.2.2 _ (List.mem_map.mpr ⟨(m, st), hst, rfl⟩) _
              (List.mem_map.mpr ⟨(m, st), ha, rfl⟩) rfl
          have hm_not_in' : m ∉ cb_in'.map Prod.fst := by
            intro hmin'
            obtain ⟨⟨n, s⟩, hs, hnf⟩ := List.mem_map.mp hmin'
            simp only at hnf; subst n
            obtain ⟨qm, h1, _⟩ := hcb_in'_rev m s hdm hs
            exact hm_not_in (List.mem_map.mpr ⟨(m, qm ++ cs_a), h1, rfl⟩)
          have hmem_l1' : (m, csLam) ∈ cb_l1' := hcba_sub (m, csLam) ha hm2
          have hmem_l1 : (m, csLam) ∈ cb_l1 := hcba_l1 (m, csLam) ha
          have huniq_l1' : ∀ s, (m, s) ∈ cb_l1' → s = csLam := fun s hs =>
            d0_lam_cb_unique c hm hdm hRl1 (hcb_l1'_rev m s hdm hs) hmem_l1
          obtain ⟨_, _, acc_ma, cb_ma, inFn_ma, _, hRma, hsub_ma⟩ := el_global_suffix hRa m csLam ha
          obtain ⟨pfx_a, hpfx_a⟩ := c.hs.d0_balanced_lam m acc_ma csLam cb_ma inFn_ma
            ⟨a, .aux1⟩ acc_a cs_a cb_a inFn_a hm hdm hRma hsub_ma
          have hsuf' : (csLam.map Prod.snd).isSuffixOf (cs'.map Prod.snd) = true := by
            rw [hcs'_eq, hpfx_a]; simp [List.isSuffixOf, List.append_assoc]
          have hlu_l1' : lookupCBinder m cs' cb_l1' = some csLam :=
            lookupCBinder_eq_of_unique hmem_l1' hsuf' huniq_l1'
          have hlu_eq : lookupCBinder m cs' cb' = some csLam := by
            rw [hcb'_eq, lookupCBinder_append_left_none hm_not_in']; exact hlu_l1'
          rw [hlook'] at hlu_eq
          have hcsLam' : csLam' = csLam := Option.some.inj hlu_eq
          have hpfx_eq : pfx = q ++ pfx_a :=
            List.append_cancel_right (by rw [← hpfx, hpfx_a, List.append_assoc])
          have hpfx'_cat : pfx' ++ csLam = (q ++ extra ++ pfx_a) ++ csLam :=
            calc pfx' ++ csLam = pfx' ++ csLam' := by rw [hcsLam']
              _ = cs' := hcs'.symm
              _ = q ++ extra ++ cs_a := hcs'_eq
              _ = (q ++ extra ++ pfx_a) ++ csLam := by rw [hpfx_a]; simp only [List.append_assoc]
          have hpfx'_eq : pfx' = q ++ extra ++ pfx_a := List.append_cancel_right hpfx'_cat
          rw [hpfx'_eq]
          intro hcol_in
          simp only [List.map_append, List.mem_append] at hcol_in
          rcases hcol_in with (hq | hextra) | hpa
          · exact hcol_not_pfx (by rw [hpfx_eq]; simp [hq])
          · -- Show `col ∉ extra.map Prod.fst` via `inside_or_outside l col` + `balanced_transport`!
            rcases c.hs.inside_or_outside l col c.hl hdpl hcol_lt with hInL | hOutL
            · -- From `¬ hA`, get a reachable fan `e_f` of color `col` with `m ∉ cb_f.map Prod.fst`!
              have ⟨e_f, acc_f, cs_f, cb_f, inFn_f, hRf, hkf, hpf, hceq, hm_not_cbf⟩ :
                  ∃ e_f acc_f cs_f cb_f inFn_f,
                    RBReach g color wlab e_f acc_f cs_f cb_f inFn_f ∧
                    g.kindOf e_f.node = .fan ∧ (e_f.port = .aux1 ∨ e_f.port = .aux2) ∧
                    color e_f.node = col ∧ m ∉ cb_f.map Prod.fst := by
                by_contra hall; apply hA
                intro e_f acc_f cs_f cb_f inFn_f hRf hkf hpf hceq
                by_contra hnot
                exact hall ⟨e_f, acc_f, cs_f, cb_f, inFn_f, hRf, hkf, hpf, hceq, hnot⟩
              have hl_in_cbf := hInL e_f acc_f cs_f cb_f inFn_f hRf hkf hpf hceq
              obtain ⟨⟨nl, cs_lf⟩, hmem_lf, hnl⟩ := List.mem_map.mp hl_in_cbf
              simp only at hnl; subst nl
              obtain ⟨_, pre_lf, acc_lf, cb_lf, inFn_lf, hcb_lf, hRlp_f, _⟩ :=
                el_global_suffix hRf l cs_lf hmem_lf
              have hm_not_cblf : m ∉ cb_lf.map Prod.fst := fun h => by
                apply hm_not_cbf; rw [hcb_lf]; simp [h]
              obtain ⟨_, _, acc_af, inFn_af, hRa_f⟩ := c.into_lprin hRlp_f c.root_start_ne_lprin
              have hR_arg_f : RBReach g color wlab (g.get ⟨a, .aux2⟩) (wlab ⟨a, .aux2⟩) cs_lf cb_lf false :=
                RBSub.app_arg hRa_f c.ha rfl
              obtain ⟨u₁, hrb₁, _, _⟩ := LReadbackIn.occurs_of_rbSub hR_arg_f c.hs.readback
              have hbal₀ : ∀ e₁ a₁ cs₁ cb₁ i₁,
                  RBSub g color wlab (g.get ⟨a, .aux2⟩) (wlab ⟨a, .aux2⟩) cs_a cb_a false e₁ a₁ cs₁ cb₁ i₁ →
                  ∃ r, cs₁ = r ++ cs_a :=
                fun e₁ a₁ cs₁ cb₁ i₁ hs =>
                  c.hs.d0_balanced_app a acc_a cs_a cb_a inFn_a e₁ a₁ cs₁ cb₁ i₁ c.ha (c.samed.trans hdpl) hRa hs
              obtain ⟨cb_in_eq, hcb_eq, acc_t, cb_in_t, hkeys, hsub_t⟩ :=
                LReadbackIn.balanced_transport hsub hbal₀ hrb₁
              have hcb_in_eq : cb_in_eq = cb_in := List.append_cancel_right hcb_eq.symm
              subst hcb_in_eq
              obtain ⟨_, hrb_t, _, _⟩ := LReadbackIn.occurs_of_rbSub hsub_t hrb₁
              generalize he_t : (⟨m, .aux1⟩ : Endpoint) = ep_t at hrb_t
              generalize hst_t : q ++ cs_lf = st_t at hrb_t
              cases hrb_t with
              | lam_var hk_t hp_t hlu_t =>
                subst he_t hst_t
                obtain ⟨_, _, hm_in_t⟩ := lookupBinder_eraseBinders_imp_cbinder hlu_t
                simp only [List.map_append, List.mem_append] at hm_in_t
                rcases hm_in_t with ht1 | ht2
                · rw [hkeys] at ht1; exact hm_not_in ht1
                · exact hm_not_cblf ht2
              | lam_prin _ hp_t _ => rw [← he_t] at hp_t; cases hp_t
              | app hk_t _ _ _ => rw [← he_t] at hk_t; simp [hm] at hk_t
              | fan_aux1 hk_t _ _ _ => rw [← he_t] at hk_t; simp [hm] at hk_t
              | fan_aux2 hk_t _ _ _ => rw [← he_t] at hk_t; simp [hm] at hk_t
              | fan_prin_false hk_t _ _ _ => rw [← he_t] at hk_t; simp [hm] at hk_t
              | fan_prin_true hk_t _ _ _ => rw [← he_t] at hk_t; simp [hm] at hk_t
            · exact hOutL acc_l1 (extra ++ cs_a) cb_l1 inFn_l1 cs_a extra hRl1 hlook_l rfl hextra
          · exact hcol_not_pfx (by rw [hpfx_eq]; simp [hpa])

/-! ### Path Invariants: `fan_no_zero_cycle`, `cofan_disjoint`, `fn_lam_unique`, `fn_fan_disjoint` -/

/-- A `FanWalk` in `g'` with `suf = []` never crosses `Q a l` and is literally a `FanWalk` in `g`! -/
theorem fw_zero_to_g (c : Ctx g K d dp ty color wlab u Done a l)
    {e₀ cs₀ t cs'}
    (he₀_act : (g.stepAppLam a l).Active e₀)
    (he₀_pol : epPol (g.stepAppLam a l) d e₀ = true)
    (hw' : FanWalk (g.stepAppLam a l) color (wlabAL g d wlab c.α a l) e₀ cs₀ t [] cs') :
    FanWalk g color wlab e₀ cs₀ t [] cs' := by
  generalize hsuf : ([] : Label) = suf at hw'
  induction hw' with
  | nil => exact .nil
  | @aux1 e suf₀ cs hprev hk' hp hn ih =>
    obtain ⟨hs0, hw0⟩ := List.append_eq_nil_iff.mp hsuf.symm
    subst hs0
    have hact' := (RBSub.active_pol c.wf' c.pol' (FF.FanWalk.toRBSub hprev [] [] false) he₀_act he₀_pol)
    obtain ⟨h1, h2, hact⟩ := c.active'.mp hact'.1
    have hk : g.kindOf e.node = .fan := by rw [← c.kind' h1 h2]; exact hk'
    have hd : d e.node = true := by have h := hact'.2; unfold epPol at h; rw [hk', hp] at h; exact h
    have hxa : g.Active ⟨e.node, .prin⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e.node, .prin⟩ = false := by simp [epPol, hk, hd]
    rcases c.wire_cases hxa h1 h2 hneg with
      ⟨_, _, _, hget, hw⟩ | ⟨_, _, _, _, _, hw⟩ | ⟨_, _, _, hw⟩ | ⟨_, _, hw⟩
    · rw [hget]
      have h0 : wlab ⟨e.node, .prin⟩ = [] := by rw [← hw]; exact hw0
      have hstep := FanWalk.aux1 (ih rfl) hk hp hn
      rw [h0, List.nil_append] at hstep
      rwa [hw0, List.nil_append]
    · rw [hw] at hw0; simp at hw0
    · rw [hw] at hw0; simp at hw0
    · rw [hw] at hw0; simp at hw0
  | @aux2 e suf₀ cs hprev hk' hp hn ih =>
    obtain ⟨hs0, hw0⟩ := List.append_eq_nil_iff.mp hsuf.symm
    subst hs0
    have hact' := (RBSub.active_pol c.wf' c.pol' (FF.FanWalk.toRBSub hprev [] [] false) he₀_act he₀_pol)
    obtain ⟨h1, h2, hact⟩ := c.active'.mp hact'.1
    have hk : g.kindOf e.node = .fan := by rw [← c.kind' h1 h2]; exact hk'
    have hd : d e.node = true := by have h := hact'.2; unfold epPol at h; rw [hk', hp] at h; exact h
    have hxa : g.Active ⟨e.node, .prin⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e.node, .prin⟩ = false := by simp [epPol, hk, hd]
    rcases c.wire_cases hxa h1 h2 hneg with
      ⟨_, _, _, hget, hw⟩ | ⟨_, _, _, _, _, hw⟩ | ⟨_, _, _, hw⟩ | ⟨_, _, hw⟩
    · rw [hget]
      have h0 : wlab ⟨e.node, .prin⟩ = [] := by rw [← hw]; exact hw0
      have hstep := FanWalk.aux2 (ih rfl) hk hp hn
      rw [h0, List.nil_append] at hstep
      rwa [hw0, List.nil_append]
    · rw [hw] at hw0; simp at hw0
    · rw [hw] at hw0; simp at hw0
    · rw [hw] at hw0; simp at hw0
  | @prin_false e suf₀ col cs hprev hk' hp hc ih =>
    obtain ⟨hs0, hw0⟩ := List.append_eq_nil_iff.mp hsuf.symm
    subst hs0
    have hact' := (RBSub.active_pol c.wf' c.pol' (FF.FanWalk.toRBSub hprev [] [] false) he₀_act he₀_pol)
    obtain ⟨h1, h2, hact⟩ := c.active'.mp hact'.1
    have hk : g.kindOf e.node = .fan := by rw [← c.kind' h1 h2]; exact hk'
    have hd : d e.node = false := by
      have h := hact'.2; unfold epPol at h; rw [hk', hp] at h
      cases h' : d e.node
      · rfl
      · rw [h'] at h; simp at h
    have hxa : g.Active ⟨e.node, .aux1⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e.node, .aux1⟩ = false := by simp [epPol, hk, hd]
    rcases c.wire_cases hxa h1 h2 hneg with
      ⟨_, _, _, hget, hw⟩ | ⟨_, _, _, _, _, hw⟩ | ⟨_, _, _, hw⟩ | ⟨_, _, hw⟩
    · rw [hget]
      have h0 : wlab ⟨e.node, .aux1⟩ = [] := by rw [← hw]; exact hw0
      have hstep := FanWalk.prin_false (ih rfl) hk hp hc
      rw [h0, List.nil_append] at hstep
      rwa [hw0, List.nil_append]
    · rw [hw] at hw0; simp at hw0
    · rw [hw] at hw0; simp at hw0
    · rw [hw] at hw0; simp at hw0
  | @prin_true e suf₀ col cs hprev hk' hp hc ih =>
    obtain ⟨hs0, hw0⟩ := List.append_eq_nil_iff.mp hsuf.symm
    subst hs0
    have hact' := (RBSub.active_pol c.wf' c.pol' (FF.FanWalk.toRBSub hprev [] [] false) he₀_act he₀_pol)
    obtain ⟨h1, h2, hact⟩ := c.active'.mp hact'.1
    have hk : g.kindOf e.node = .fan := by rw [← c.kind' h1 h2]; exact hk'
    have hd : d e.node = false := by
      have h := hact'.2; unfold epPol at h; rw [hk', hp] at h
      cases h' : d e.node
      · rfl
      · rw [h'] at h; simp at h
    have hxa : g.Active ⟨e.node, .aux2⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e.node, .aux2⟩ = false := by simp [epPol, hk, hd]
    rcases c.wire_cases hxa h1 h2 hneg with
      ⟨_, _, _, hget, hw⟩ | ⟨_, _, _, _, _, hw⟩ | ⟨_, _, _, hw⟩ | ⟨_, _, hw⟩
    · rw [hget]
      have h0 : wlab ⟨e.node, .aux2⟩ = [] := by rw [← hw]; exact hw0
      have hstep := FanWalk.prin_true (ih rfl) hk hp hc
      rw [h0, List.nil_append] at hstep
      rwa [hw0, List.nil_append]
    · rw [hw] at hw0; simp at hw0
    · rw [hw] at hw0; simp at hw0
    · rw [hw] at hw0; simp at hw0

/-- Stripping `extra` from a `FanWalk g` starting inside `a`'s argument (`dp l = false`). -/
theorem fw_unframe_d0 (c : Ctx g K d dp ty color wlab u Done a l) (hdpl : dp l = false)
    {acc_a cs_a cb_a inFn_a extra s acc_s q₀ cb_s inFn_s t suf cs'}
    (hRa : RBReach g color wlab ⟨a, .aux1⟩ acc_a cs_a cb_a inFn_a)
    (hsub_s : RBSub g color wlab (g.get ⟨a, .aux2⟩) (wlab ⟨a, .aux2⟩) cs_a cb_a false
      s acc_s (q₀ ++ cs_a) cb_s inFn_s)
    (hw : FanWalk g color wlab s (q₀ ++ extra ++ cs_a) t suf cs') :
    ∃ q, cs' = q ++ extra ++ cs_a ∧ FanWalk g color wlab s (q₀ ++ cs_a) t suf (q ++ cs_a) := by
  induction hw with
  | nil => exact ⟨q₀, rfl, .nil⟩
  | @aux1 e suf₀ cs hprev hk hp hn ih =>
    obtain ⟨q, hcs, hwg⟩ := ih
    have hn_g : color e.node ∉ (q ++ cs_a).map Prod.fst := by
      intro hm; apply hn; rw [hcs]
      simp only [List.map_append, List.mem_append] at hm ⊢
      rcases hm with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    exact ⟨(color e.node, false) :: q, by simp [hcs], .aux1 hwg hk hp hn_g⟩
  | @aux2 e suf₀ cs hprev hk hp hn ih =>
    obtain ⟨q, hcs, hwg⟩ := ih
    have hn_g : color e.node ∉ (q ++ cs_a).map Prod.fst := by
      intro hm; apply hn; rw [hcs]
      simp only [List.map_append, List.mem_append] at hm ⊢
      rcases hm with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    exact ⟨(color e.node, true) :: q, by simp [hcs], .aux2 hwg hk hp hn_g⟩
  | @prin_false e suf₀ col cs hprev hk hp hc ih =>
    obtain ⟨q, hcs, hwg⟩ := ih
    have hsub_e := RBSub.trans hsub_s (FF.FanWalk.toRBSub hwg acc_s cb_s inFn_s)
    have hqne := d0_arg_fan_prin_nonempty c hdpl hRa hsub_e hk hp
    cases q with
    | nil => exact absurd rfl hqne
    | cons hdq q' =>
      simp only [List.cons_append, List.cons.injEq] at hcs
      obtain ⟨rfl, hcs'⟩ := hcs
      exact ⟨q', hcs', .prin_false hwg hk hp hc⟩
  | @prin_true e suf₀ col cs hprev hk hp hc ih =>
    obtain ⟨q, hcs, hwg⟩ := ih
    have hsub_e := RBSub.trans hsub_s (FF.FanWalk.toRBSub hwg acc_s cb_s inFn_s)
    have hqne := d0_arg_fan_prin_nonempty c hdpl hRa hsub_e hk hp
    cases q with
    | nil => exact absurd rfl hqne
    | cons hdq q' =>
      simp only [List.cons_append, List.cons.injEq] at hcs
      obtain ⟨rfl, hcs'⟩ := hcs
      exact ⟨q', hcs', .prin_true hwg hk hp hc⟩

theorem f_fan_zero (c : Ctx g K d dp ty color wlab u Done a l) :
    ∀ f' p₁ p₂ acc' cs cb' inFn' cs',
      (g.stepAppLam a l).kindOf f' = .fan → d f' = true →
      p₁ ≠ .prin → p₂ ≠ .prin → p₁ ≠ p₂ →
      RBReach (g.stepAppLam a l) color (wlabAL g d wlab c.α a l) ⟨f', p₁⟩ acc' cs cb' inFn' →
      FanWalk (g.stepAppLam a l) color (wlabAL g d wlab c.α a l) ⟨f', p₁⟩ cs ⟨f', p₂⟩ [] cs' →
      False := by
  intro f' p₁ p₂ acc' cs cb' inFn' cs' hf' hdf hp1 hp2 hne hR' hw'
  obtain ⟨_, _, hkeq⟩ := c.live (by rw [hf']; decide)
  have hf : g.kindOf f' = .fan := hkeq.symm.trans hf'
  obtain ⟨hact', hpol'⟩ := RBReach.active_pol c.wf' c.pol' hR'
  have hwg := fw_zero_to_g c hact' hpol' hw'
  cases reach_rev c hR' with
  | @mode0 acc cb inFn _ _ hRg _ _ =>
    exact c.hs.fan_no_zero_cycle f' p₁ p₂ acc cs cb inFn cs' hf hdf hp1 hp2 hne hRg hwg
  | @mode1 acc_a cs_a cb_a inFn_a extra _ _ _ _ q acc cb_in _ inFn
      hdpl _ _ hcs _ hRa _ _ _ _ hsub _ _ _ _ =>
    obtain ⟨q', _, hwg'⟩ := fw_unframe_d0 c hdpl hRa hsub (hcs ▸ hwg)
    have hRg : RBReach g color wlab ⟨f', p₁⟩ acc (q ++ cs_a) (cb_in ++ cb_a) inFn :=
      RBSub.trans hRa (RBSub.trans (RBSub.app_arg .refl c.ha rfl) hsub)
    exact c.hs.fan_no_zero_cycle f' p₁ p₂ acc (q ++ cs_a) (cb_in ++ cb_a) inFn (q' ++ cs_a)
      hf hdf hp1 hp2 hne hRg hwg'

/-- Splitting two equal lists on their FIRST letter mentioning `β`. -/
theorem split_first_marker {β : Label} {p₁ p₂ r₁ r₂ : Label} {m₁ m₂ : Letter}
    (heq : p₁ ++ m₁ :: r₁ = p₂ ++ m₂ :: r₂)
    (h1 : ¬ labelMentions β p₁) (h2 : ¬ labelMentions β p₂)
    (hm1 : Letter.mentions β m₁) (hm2 : Letter.mentions β m₂) :
    p₁ = p₂ ∧ m₁ = m₂ ∧ r₁ = r₂ := by
  induction p₁ generalizing p₂ with
  | nil =>
    cases p₂ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      exact ⟨rfl, heq.1, heq.2⟩
    | cons x xs =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exfalso; apply h2
      rw [← heq.1]; exact Or.inl hm1
  | cons x xs ih =>
    cases p₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exfalso; apply h1
      rw [heq.1]; exact Or.inl hm2
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, htail⟩ := heq
      have h1' : ¬ labelMentions β xs := fun hm => h1 (Or.inr hm)
      have h2' : ¬ labelMentions β ys := fun hm => h2 (Or.inr hm)
      obtain ⟨hp, hm, hr⟩ := ih htail h1' h2'
      exact ⟨congrArg (x :: ·) hp, hm, hr⟩

/-- Mode-0 `FanWalk g'` split on its FIRST quad crossing (`Q a l`). -/
theorem fw_first_marker_mode0 (c : Ctx g K d dp ty color wlab u Done a l)
    {s : Endpoint} {cs₀ A₀ cb₀ inFn₀ t suf' cs''}
    (hs_act : (g.stepAppLam a l).Active s)
    (hs_pol : epPol (g.stepAppLam a l) d s = true)
    (hR_s : RBReach g color wlab s A₀ cs₀ cb₀ inFn₀)
    (hw' : FanWalk (g.stepAppLam a l) color (wlabAL g d wlab c.α a l) s cs₀ t suf' cs'') :
    (¬ labelMentions c.α suf' ∧ FanWalk g color wlab s cs₀ t suf' cs'') ∨
    (∃ suf_pre m rest cs_mid,
      suf' = suf_pre ++ m :: rest ∧
      ¬ labelMentions c.α suf_pre ∧
      ((m = .over c.α ∧ FanWalk g color wlab s cs₀ ⟨a, .aux1⟩ suf_pre cs_mid) ∨
       (m = .under c.α ∧ FanWalk g color wlab s cs₀ ⟨l, .aux1⟩ suf_pre cs_mid))) := by
  have wire_step : ∀ {z : Endpoint} {suf₀ cs₁},
      g.Active z → z.node ≠ a → z.node ≠ l → epPol g d z = false →
      FanWalk g color wlab s cs₀ (g.get z) (suf₀ ++ wlab z) cs₁ →
      (¬ labelMentions c.α (suf₀ ++ wlabAL g d wlab c.α a l z) ∧
        FanWalk g color wlab s cs₀ ((g.stepAppLam a l).get z) (suf₀ ++ wlabAL g d wlab c.α a l z) cs₁) ∨
      (∃ suf_pre m rest cs_mid,
        suf₀ ++ wlabAL g d wlab c.α a l z = suf_pre ++ m :: rest ∧
        ¬ labelMentions c.α suf_pre ∧
        ((m = .over c.α ∧ FanWalk g color wlab s cs₀ ⟨a, .aux1⟩ suf_pre cs_mid) ∨
         (m = .under c.α ∧ FanWalk g color wlab s cs₀ ⟨l, .aux1⟩ suf_pre cs_mid))) := by
    intro z suf₀ cs₁ hz h1 h2 hneg hwg
    have hnom : ¬ labelMentions c.α (suf₀ ++ wlab z) := c.hs.no_mention_fw c.α_not_done hR_s hwg
    rcases c.wire_cases hz h1 h2 hneg with
      ⟨_, _, _, hget, hw⟩ |
      ⟨hxa, _, _, _, _, hw⟩ |
      ⟨hxa, _, _, hw⟩ |
      ⟨hxl, _, hw⟩
    · left; rw [hget, hw]; exact ⟨hnom, hwg⟩
    · right
      refine ⟨suf₀ ++ wlab z, .over c.α, wlab ⟨l, .aux2⟩, cs₁, ?_, hnom,
        Or.inl ⟨rfl, hxa ▸ hwg⟩⟩
      rw [hw]; simp [List.append_assoc]
    · right
      refine ⟨suf₀ ++ wlab z, .over c.α, wlab ⟨l, .aux2⟩ ++ [.under c.α] ++ wlab ⟨a, .aux2⟩, cs₁,
        ?_, hnom, Or.inl ⟨rfl, hxa ▸ hwg⟩⟩
      rw [hw]; simp [List.append_assoc]
    · right
      refine ⟨suf₀ ++ wlab z, .under c.α, wlab ⟨a, .aux2⟩, cs₁, ?_, hnom,
        Or.inr ⟨rfl, hxl ▸ hwg⟩⟩
      rw [hw]; simp [List.append_assoc]
  induction hw' with
  | nil => exact Or.inl ⟨by simp [labelMentions], .nil⟩
  | @aux1 e suf₀ cs hprev hk' hp hn ih =>
    rcases ih with ⟨_, hwg⟩ | ⟨suf_pre, m, rest, cs_mid, hlab, hnom, htar⟩
    · have hact' := RBSub.active_pol c.wf' c.pol' (FF.FanWalk.toRBSub hprev [] [] false) hs_act hs_pol
      obtain ⟨he1, he2, hact⟩ := c.active'.mp hact'.1
      have hk : g.kindOf e.node = .fan := by rw [← c.kind' he1 he2]; exact hk'
      have hd : d e.node = true := by have h := hact'.2; unfold epPol at h; rw [hk', hp] at h; exact h
      have hz : g.Active ⟨e.node, .prin⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
      have hzneg : epPol g d ⟨e.node, .prin⟩ = false := by simp [epPol, hk, hd]
      exact wire_step hz he1 he2 hzneg (.aux1 hwg hk hp hn)
    · right
      exact ⟨suf_pre, m, rest ++ wlabAL g d wlab c.α a l ⟨e.node, .prin⟩, cs_mid,
        by rw [hlab]; simp [List.append_assoc], hnom, htar⟩
  | @aux2 e suf₀ cs hprev hk' hp hn ih =>
    rcases ih with ⟨_, hwg⟩ | ⟨suf_pre, m, rest, cs_mid, hlab, hnom, htar⟩
    · have hact' := RBSub.active_pol c.wf' c.pol' (FF.FanWalk.toRBSub hprev [] [] false) hs_act hs_pol
      obtain ⟨he1, he2, hact⟩ := c.active'.mp hact'.1
      have hk : g.kindOf e.node = .fan := by rw [← c.kind' he1 he2]; exact hk'
      have hd : d e.node = true := by have h := hact'.2; unfold epPol at h; rw [hk', hp] at h; exact h
      have hz : g.Active ⟨e.node, .prin⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
      have hzneg : epPol g d ⟨e.node, .prin⟩ = false := by simp [epPol, hk, hd]
      exact wire_step hz he1 he2 hzneg (.aux2 hwg hk hp hn)
    · right
      exact ⟨suf_pre, m, rest ++ wlabAL g d wlab c.α a l ⟨e.node, .prin⟩, cs_mid,
        by rw [hlab]; simp [List.append_assoc], hnom, htar⟩
  | @prin_false e suf₀ col cs hprev hk' hp hc ih =>
    rcases ih with ⟨_, hwg⟩ | ⟨suf_pre, m, rest, cs_mid, hlab, hnom, htar⟩
    · have hact' := RBSub.active_pol c.wf' c.pol' (FF.FanWalk.toRBSub hprev [] [] false) hs_act hs_pol
      obtain ⟨he1, he2, hact⟩ := c.active'.mp hact'.1
      have hk : g.kindOf e.node = .fan := by rw [← c.kind' he1 he2]; exact hk'
      have hd : d e.node = false := by
        have h := hact'.2; unfold epPol at h; rw [hk', hp] at h; cases h' : d e.node <;> simp_all
      have hz : g.Active ⟨e.node, .aux1⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
      have hzneg : epPol g d ⟨e.node, .aux1⟩ = false := by simp [epPol, hk, hd]
      exact wire_step hz he1 he2 hzneg (.prin_false hwg hk hp hc)
    · right
      exact ⟨suf_pre, m, rest ++ wlabAL g d wlab c.α a l ⟨e.node, .aux1⟩, cs_mid,
        by rw [hlab]; simp [List.append_assoc], hnom, htar⟩
  | @prin_true e suf₀ col cs hprev hk' hp hc ih =>
    rcases ih with ⟨_, hwg⟩ | ⟨suf_pre, m, rest, cs_mid, hlab, hnom, htar⟩
    · have hact' := RBSub.active_pol c.wf' c.pol' (FF.FanWalk.toRBSub hprev [] [] false) hs_act hs_pol
      obtain ⟨he1, he2, hact⟩ := c.active'.mp hact'.1
      have hk : g.kindOf e.node = .fan := by rw [← c.kind' he1 he2]; exact hk'
      have hd : d e.node = false := by
        have h := hact'.2; unfold epPol at h; rw [hk', hp] at h; cases h' : d e.node <;> simp_all
      have hz : g.Active ⟨e.node, .aux2⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
      have hzneg : epPol g d ⟨e.node, .aux2⟩ = false := by simp [epPol, hk, hd]
      exact wire_step hz he1 he2 hzneg (.prin_true hwg hk hp hc)
    · right
      exact ⟨suf_pre, m, rest ++ wlabAL g d wlab c.α a l ⟨e.node, .aux2⟩, cs_mid,
        by rw [hlab]; simp [List.append_assoc], hnom, htar⟩

/-- Mode-1 `FanWalk g'` (inside `a`'s argument, `dp l = false`) NEVER crosses `Q a l`! -/
theorem fw_mode1_to_g (c : Ctx g K d dp ty color wlab u Done a l) (hdpl : dp l = false)
    {acc_a cs_a cb_a inFn_a extra s acc_s q₀ cb_s inFn_s t suf' cs''}
    (hRa : RBReach g color wlab ⟨a, .aux1⟩ acc_a cs_a cb_a inFn_a)
    (hsub_s : RBSub g color wlab (g.get ⟨a, .aux2⟩) (wlab ⟨a, .aux2⟩) cs_a cb_a false
      s acc_s (q₀ ++ cs_a) cb_s inFn_s)
    (hs_act : (g.stepAppLam a l).Active s)
    (hs_pol : epPol (g.stepAppLam a l) d s = true)
    (hw' : FanWalk (g.stepAppLam a l) color (wlabAL g d wlab c.α a l)
      s (q₀ ++ extra ++ cs_a) t suf' cs'') :
    ∃ q, cs'' = q ++ extra ++ cs_a ∧ FanWalk g color wlab s (q₀ ++ cs_a) t suf' (q ++ cs_a) := by
  induction hw' with
  | nil => exact ⟨q₀, rfl, .nil⟩
  | @aux1 e suf₀ cs hprev hk' hp hn ih =>
    obtain ⟨q, hcs, hwg⟩ := ih
    have hact' := RBSub.active_pol c.wf' c.pol' (FF.FanWalk.toRBSub hprev [] [] false) hs_act hs_pol
    obtain ⟨he1, he2, hact⟩ := c.active'.mp hact'.1
    have hk : g.kindOf e.node = .fan := by rw [← c.kind' he1 he2]; exact hk'
    have hd : d e.node = true := by have h := hact'.2; unfold epPol at h; rw [hk', hp] at h; exact h
    have hz : g.Active ⟨e.node, .prin⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hzneg : epPol g d ⟨e.node, .prin⟩ = false := by simp [epPol, hk, hd]
    have hn_g : color e.node ∉ (q ++ cs_a).map Prod.fst := by
      intro hm; apply hn; rw [hcs]
      simp only [List.map_append, List.mem_append] at hm ⊢
      rcases hm with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    have hstep := FanWalk.aux1 hwg hk hp hn_g
    have hsub_t := RBSub.trans hsub_s (FF.FanWalk.toRBSub hstep acc_s cb_s inFn_s)
    obtain ⟨_, _, hget, hw⟩ := d0_arg_wire_untouched c hdpl hRa hz he1 he2 hzneg hsub_t
    rw [hget, hw]
    exact ⟨(color e.node, false) :: q, by simp [hcs], hstep⟩
  | @aux2 e suf₀ cs hprev hk' hp hn ih =>
    obtain ⟨q, hcs, hwg⟩ := ih
    have hact' := RBSub.active_pol c.wf' c.pol' (FF.FanWalk.toRBSub hprev [] [] false) hs_act hs_pol
    obtain ⟨he1, he2, hact⟩ := c.active'.mp hact'.1
    have hk : g.kindOf e.node = .fan := by rw [← c.kind' he1 he2]; exact hk'
    have hd : d e.node = true := by have h := hact'.2; unfold epPol at h; rw [hk', hp] at h; exact h
    have hz : g.Active ⟨e.node, .prin⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hzneg : epPol g d ⟨e.node, .prin⟩ = false := by simp [epPol, hk, hd]
    have hn_g : color e.node ∉ (q ++ cs_a).map Prod.fst := by
      intro hm; apply hn; rw [hcs]
      simp only [List.map_append, List.mem_append] at hm ⊢
      rcases hm with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    have hstep := FanWalk.aux2 hwg hk hp hn_g
    have hsub_t := RBSub.trans hsub_s (FF.FanWalk.toRBSub hstep acc_s cb_s inFn_s)
    obtain ⟨_, _, hget, hw⟩ := d0_arg_wire_untouched c hdpl hRa hz he1 he2 hzneg hsub_t
    rw [hget, hw]
    exact ⟨(color e.node, true) :: q, by simp [hcs], hstep⟩
  | @prin_false e suf₀ col cs hprev hk' hp hc ih =>
    obtain ⟨q, hcs, hwg⟩ := ih
    have hact' := RBSub.active_pol c.wf' c.pol' (FF.FanWalk.toRBSub hprev [] [] false) hs_act hs_pol
    obtain ⟨he1, he2, hact⟩ := c.active'.mp hact'.1
    have hk : g.kindOf e.node = .fan := by rw [← c.kind' he1 he2]; exact hk'
    have hd : d e.node = false := by
      have h := hact'.2; unfold epPol at h; rw [hk', hp] at h; cases h' : d e.node <;> simp_all
    have hz : g.Active ⟨e.node, .aux1⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hzneg : epPol g d ⟨e.node, .aux1⟩ = false := by simp [epPol, hk, hd]
    have hsub_e := RBSub.trans hsub_s (FF.FanWalk.toRBSub hwg acc_s cb_s inFn_s)
    have hqne := d0_arg_fan_prin_nonempty c hdpl hRa hsub_e hk hp
    cases q with
    | nil => exact absurd rfl hqne
    | cons hdq q' =>
      simp only [List.cons_append, List.cons.injEq] at hcs
      obtain ⟨rfl, hcs'⟩ := hcs
      have hstep := FanWalk.prin_false hwg hk hp hc
      have hsub_t := RBSub.trans hsub_s (FF.FanWalk.toRBSub hstep acc_s cb_s inFn_s)
      obtain ⟨_, _, hget, hw⟩ := d0_arg_wire_untouched c hdpl hRa hz he1 he2 hzneg hsub_t
      rw [hget, hw]
      exact ⟨q', hcs', hstep⟩
  | @prin_true e suf₀ col cs hprev hk' hp hc ih =>
    obtain ⟨q, hcs, hwg⟩ := ih
    have hact' := RBSub.active_pol c.wf' c.pol' (FF.FanWalk.toRBSub hprev [] [] false) hs_act hs_pol
    obtain ⟨he1, he2, hact⟩ := c.active'.mp hact'.1
    have hk : g.kindOf e.node = .fan := by rw [← c.kind' he1 he2]; exact hk'
    have hd : d e.node = false := by
      have h := hact'.2; unfold epPol at h; rw [hk', hp] at h; cases h' : d e.node <;> simp_all
    have hz : g.Active ⟨e.node, .aux2⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hzneg : epPol g d ⟨e.node, .aux2⟩ = false := by simp [epPol, hk, hd]
    have hsub_e := RBSub.trans hsub_s (FF.FanWalk.toRBSub hwg acc_s cb_s inFn_s)
    have hqne := d0_arg_fan_prin_nonempty c hdpl hRa hsub_e hk hp
    cases q with
    | nil => exact absurd rfl hqne
    | cons hdq q' =>
      simp only [List.cons_append, List.cons.injEq] at hcs
      obtain ⟨rfl, hcs'⟩ := hcs
      have hstep := FanWalk.prin_true hwg hk hp hc
      have hsub_t := RBSub.trans hsub_s (FF.FanWalk.toRBSub hstep acc_s cb_s inFn_s)
      obtain ⟨_, _, hget, hw⟩ := d0_arg_wire_untouched c hdpl hRa hz he1 he2 hzneg hsub_t
      rw [hget, hw]
      exact ⟨q', hcs', hstep⟩

/-- Unified first-marker decomposition for a co-fan branch `(dv, b)` in `g'`. -/
theorem cofan_branch_decomp (c : Ctx g K d dp ty color wlab u Done a l)
    {dv : NodeId} (hdv' : (g.stepAppLam a l).kindOf dv = .fan) (hddv : d dv = false)
    (b : Bool) {acc' cs' cb' inFn' t suf' cs''}
    (hR' : RBReach (g.stepAppLam a l) color (wlabAL g d wlab c.α a l)
      ⟨dv, .prin⟩ acc' ((color dv, b) :: cs') cb' inFn')
    (hw' : FanWalk (g.stepAppLam a l) color (wlabAL g d wlab c.α a l)
      ((g.stepAppLam a l).get ⟨dv, bp b⟩) cs' t suf' cs'') :
    ∃ acc_g cs_g cb_g inFn_g,
      RBReach g color wlab ⟨dv, .prin⟩ acc_g ((color dv, b) :: cs_g) cb_g inFn_g ∧
      ((¬ labelMentions c.α (wlabAL g d wlab c.α a l ⟨dv, bp b⟩ ++ suf') ∧
        ∃ cs_g'', FanWalk g color wlab (g.get ⟨dv, bp b⟩) cs_g t suf' cs_g'' ∧
          wlabAL g d wlab c.α a l ⟨dv, bp b⟩ = wlab ⟨dv, bp b⟩) ∨
       (∃ suf_pre m rest cs_mid,
        wlabAL g d wlab c.α a l ⟨dv, bp b⟩ ++ suf' = (wlab ⟨dv, bp b⟩ ++ suf_pre) ++ m :: rest ∧
        ¬ labelMentions c.α (wlab ⟨dv, bp b⟩ ++ suf_pre) ∧
        ((m = .over c.α ∧ FanWalk g color wlab (g.get ⟨dv, bp b⟩) cs_g ⟨a, .aux1⟩ suf_pre cs_mid) ∨
         (m = .under c.α ∧ FanWalk g color wlab (g.get ⟨dv, bp b⟩) cs_g ⟨l, .aux1⟩ suf_pre cs_mid)))) := by
  obtain ⟨hdv1, hdv2, hkeq⟩ := c.live (by rw [hdv']; decide)
  have hdv : g.kindOf dv = .fan := hkeq.symm.trans hdv'
  have hx : g.Active ⟨dv, bp b⟩ :=
    ⟨c.wf.active_of_kindOf_ne_dead (by rw [hdv]; decide), by cases b <;> simp [bp, hdv, NodeKind.hasPort]⟩
  have hneg : epPol g d ⟨dv, bp b⟩ = false := by cases b <;> simp [bp, epPol, hdv, hddv]
  have hx' : (g.stepAppLam a l).Active ⟨dv, bp b⟩ := c.active'.mpr ⟨hdv1, hdv2, hx⟩
  have hy'_act := c.wf'.target_active _ hx'
  have hy'_pol : epPol (g.stepAppLam a l) d ((g.stepAppLam a l).get ⟨dv, bp b⟩) = true := by
    rw [c.pol' _ hx', c.epPol' hdv1 hdv2, hneg]; rfl
  cases reach_rev c hR' with
  | @mode0 acc_g cb_g inFn_g _ _ hRg _ _ =>
    refine ⟨acc_g, cs', cb_g, inFn_g, hRg, ?_⟩
    have hR_b : RBReach g color wlab (g.get ⟨dv, bp b⟩) (acc_g ++ wlab ⟨dv, bp b⟩) cs' cb_g inFn_g := by
      cases b
      · exact RBSub.fan_prin_false hRg hdv rfl rfl
      · exact RBSub.fan_prin_true hRg hdv rfl rfl
    have hnom_x : ¬ labelMentions c.α (wlab ⟨dv, bp b⟩) := fun hm =>
      c.hs.no_mention_acc c.α_not_done hR_b (labelMentions_append.mpr (Or.inr hm))
    rcases c.wire_cases hx hdv1 hdv2 hneg with
      ⟨_, _, _, hget, hw⟩ | ⟨hxa, _, _, _, _, hw⟩ | ⟨hxa, _, _, hw⟩ | ⟨hxl, _, hw⟩
    · rw [hw]; rw [hget] at hw' hy'_act hy'_pol
      rcases fw_first_marker_mode0 c hy'_act hy'_pol hR_b hw' with
        ⟨hnom_s, hwg⟩ | ⟨suf_pre, m, rest, cs_mid, hlab, hnom_p, htar⟩
      · left
        exact ⟨fun hm => by rcases labelMentions_append.mp hm with h1 | h2; exact hnom_x h1; exact hnom_s h2,
          cs'', hwg, rfl⟩
      · right
        refine ⟨suf_pre, m, rest, cs_mid, by rw [hlab]; simp [List.append_assoc],
          fun hm => by rcases labelMentions_append.mp hm with h1 | h2; exact hnom_x h1; exact hnom_p h2,
          htar⟩
    · right
      refine ⟨[], .over c.α, wlab ⟨l, .aux2⟩ ++ suf', cs', by rw [hw]; simp [List.append_assoc],
        by simpa using hnom_x, Or.inl ⟨rfl, by rw [hxa]; exact .nil⟩⟩
    · right
      refine ⟨[], .over c.α, wlab ⟨l, .aux2⟩ ++ [.under c.α] ++ wlab ⟨a, .aux2⟩ ++ suf', cs',
        by rw [hw]; simp [List.append_assoc], by simpa using hnom_x,
        Or.inl ⟨rfl, by rw [hxa]; exact .nil⟩⟩
    · right
      refine ⟨[], .under c.α, wlab ⟨a, .aux2⟩ ++ suf', cs', by rw [hw]; simp [List.append_assoc],
        by simpa using hnom_x, Or.inr ⟨rfl, by rw [hxl]; exact .nil⟩⟩
  | @mode1 acc_a cs_a cb_a inFn_a extra _ _ _ _ q acc_g cb_in _ inFn_g
      hdpl _ _ hcs' _ hRa _ _ _ _ hsub _ _ _ _ =>
    have hqne := d0_arg_fan_prin_nonempty c hdpl hRa hsub hdv rfl
    cases q with
    | nil => exact absurd rfl hqne
    | cons hdq q' =>
      simp only [List.cons_append, List.cons.injEq] at hcs'
      obtain ⟨rfl, hcs_eq⟩ := hcs'
      have hRg : RBReach g color wlab ⟨dv, .prin⟩ acc_g ((color dv, b) :: (q' ++ cs_a)) (cb_in ++ cb_a) inFn_g :=
        RBSub.trans hRa (RBSub.trans (RBSub.app_arg .refl c.ha rfl) hsub)
      refine ⟨acc_g, q' ++ cs_a, cb_in ++ cb_a, inFn_g, hRg, ?_⟩
      have hsub_b : RBSub g color wlab (g.get ⟨a, .aux2⟩) (wlab ⟨a, .aux2⟩) cs_a cb_a false
          (g.get ⟨dv, bp b⟩) (acc_g ++ wlab ⟨dv, bp b⟩) (q' ++ cs_a) (cb_in ++ cb_a) inFn_g := by
        cases b
        · exact RBSub.fan_prin_false hsub hdv rfl rfl
        · exact RBSub.fan_prin_true hsub hdv rfl rfl
      obtain ⟨_, _, hget, hw⟩ := d0_arg_wire_untouched c hdpl hRa hx hdv1 hdv2 hneg hsub_b
      rw [hget] at hw' hy'_act hy'_pol
      obtain ⟨q'', _, hwg⟩ := fw_mode1_to_g c hdpl hRa hsub_b hy'_act hy'_pol (hcs_eq ▸ hw')
      have hR_b : RBReach g color wlab (g.get ⟨dv, bp b⟩) (acc_g ++ wlab ⟨dv, bp b⟩) (q' ++ cs_a) (cb_in ++ cb_a) inFn_g :=
        RBSub.trans hRa (RBSub.trans (RBSub.app_arg .refl c.ha rfl) hsub_b)
      have hnom_x : ¬ labelMentions c.α (wlab ⟨dv, bp b⟩) := fun hm =>
        c.hs.no_mention_acc c.α_not_done hR_b (labelMentions_append.mpr (Or.inr hm))
      have hnom_s : ¬ labelMentions c.α suf' := c.hs.no_mention_fw c.α_not_done hR_b hwg
      left
      refine ⟨?_, q'' ++ cs_a, hwg, hw⟩
      rw [hw]
      intro hm
      rcases labelMentions_append.mp hm with h1 | h2
      · exact hnom_x h1
      · exact hnom_s h2

theorem f_cofan (c : Ctx g K d dp ty color wlab u Done a l) :
    ∀ dv acc₁' cs₁' cb₁' inFn₁' suf₁' t₁ cs₁'' acc₂' cs₂' cb₂' inFn₂' suf₂' t₂ cs₂'',
      (g.stepAppLam a l).kindOf dv = .fan → d dv = false →
      RBReach (g.stepAppLam a l) color (wlabAL g d wlab c.α a l) ⟨dv, .prin⟩ acc₁' ((color dv, false) :: cs₁') cb₁' inFn₁' →
      FanWalk (g.stepAppLam a l) color (wlabAL g d wlab c.α a l) ((g.stepAppLam a l).get ⟨dv, .aux1⟩) cs₁' t₁ suf₁' cs₁'' →
      RBReach (g.stepAppLam a l) color (wlabAL g d wlab c.α a l) ⟨dv, .prin⟩ acc₂' ((color dv, true) :: cs₂') cb₂' inFn₂' →
      FanWalk (g.stepAppLam a l) color (wlabAL g d wlab c.α a l) ((g.stepAppLam a l).get ⟨dv, .aux2⟩) cs₂' t₂ suf₂' cs₂'' →
      wlabAL g d wlab c.α a l ⟨dv, .aux1⟩ ++ suf₁' = wlabAL g d wlab c.α a l ⟨dv, .aux2⟩ ++ suf₂' →
      t₁ ≠ t₂ ∧ ¬ (isLamOrFanPlus (g.stepAppLam a l) d t₁ ∧ isLamOrFanPlus (g.stepAppLam a l) d t₂) := by
  intro dv acc₁' cs₁' cb₁' inFn₁' suf₁' t₁ cs₁'' acc₂' cs₂' cb₂' inFn₂' suf₂' t₂ cs₂''
    hdv' hddv hR1' hw1' hR2' hw2' heq
  obtain ⟨_, _, hkeq⟩ := c.live (by rw [hdv']; decide)
  have hdv : g.kindOf dv = .fan := hkeq.symm.trans hdv'
  obtain ⟨acc₁, cs₁, cb₁, inFn₁, hR1, hd1⟩ := cofan_branch_decomp c hdv' hddv false hR1' hw1'
  obtain ⟨acc₂, cs₂, cb₂, inFn₂, hR2, hd2⟩ := cofan_branch_decomp c hdv' hddv true hR2' hw2'
  simp only [bp_false, bp_true] at hd1 hd2
  have isLF_imp : ∀ t, isLamOrFanPlus (g.stepAppLam a l) d t → isLamOrFanPlus g d t := by
    intro t ht
    rcases ht with ⟨hk', hp⟩ | ⟨hk', hd, hp⟩
    · obtain ⟨_, _, hke⟩ := c.live (i := t.node) (by rw [hk']; decide); exact Or.inl ⟨hke.symm.trans hk', hp⟩
    · obtain ⟨_, _, hke⟩ := c.live (i := t.node) (by rw [hk']; decide); exact Or.inr ⟨hke.symm.trans hk', hd, hp⟩
  have hm_over : Letter.mentions c.α (.over c.α) := by simp [Letter.mentions]
  have hm_under : Letter.mentions c.α (.under c.α) := by simp [Letter.mentions]
  rcases hd1 with ⟨hnom1, cs₁g, hwg1, hw1⟩ | ⟨p1, m1, r1, cm1, hlab1, hnom1, htar1⟩
  · rcases hd2 with ⟨_, cs₂g, hwg2, hw2⟩ | ⟨p2, m2, r2, _, hlab2, _, htar2⟩
    · rw [hw1, hw2] at heq
      have ⟨hne, hnlf⟩ := c.hs.cofan_disjoint dv acc₁ cs₁ cb₁ inFn₁ suf₁' t₁ cs₁g
        acc₂ cs₂ cb₂ inFn₂ suf₂' t₂ cs₂g hdv hddv hR1 hwg1 hR2 hwg2 heq
      exact ⟨hne, fun ⟨h1, h2⟩ => hnlf ⟨isLF_imp t₁ h1, isLF_imp t₂ h2⟩⟩
    · exfalso; apply hnom1; rw [heq, hlab2, labelMentions_append]
      right; left
      rcases htar2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hm_over
      · exact hm_under
  · rcases hd2 with ⟨hnom2, _, _, _⟩ | ⟨p2, m2, r2, cm2, hlab2, hnom2, htar2⟩
    · exfalso; apply hnom2; rw [← heq, hlab1, labelMentions_append]
      right; left
      rcases htar1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hm_over
      · exact hm_under
    · exfalso
      have hm1 : Letter.mentions c.α m1 := by rcases htar1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
      have hm2 : Letter.mentions c.α m2 := by rcases htar2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
      rw [hlab1, hlab2] at heq
      obtain ⟨hpeq, hmeq, _⟩ := split_first_marker heq hnom1 hnom2 hm1 hm2
      subst hmeq
      rcases htar1 with ⟨rfl, hw1⟩ | ⟨rfl, hw1⟩
      · rcases htar2 with ⟨_, hw2⟩ | ⟨hf, _⟩
        · exact (c.hs.cofan_disjoint dv acc₁ cs₁ cb₁ inFn₁ p1 ⟨a, .aux1⟩ cm1
            acc₂ cs₂ cb₂ inFn₂ p2 ⟨a, .aux1⟩ cm2 hdv hddv hR1 hw1 hR2 hw2 hpeq).1 rfl
        · cases hf
      · rcases htar2 with ⟨hf, _⟩ | ⟨_, hw2⟩
        · cases hf
        · exact (c.hs.cofan_disjoint dv acc₁ cs₁ cb₁ inFn₁ p1 ⟨l, .aux1⟩ cm1
            acc₂ cs₂ cb₂ inFn₂ p2 ⟨l, .aux1⟩ cm2 hdv hddv hR1 hw1 hR2 hw2 hpeq).1 rfl

/-- Last-marker decomposition of `RBReach g' ... t acc' cs' cb' true` (`inFn = true`). -/
inductive FnMarker (g : Net) (dp : NodeId → Bool) (color : NodeId → Nat) (wlab : Endpoint → Label)
    (α : Label) (a l : NodeId) (t : Endpoint) (acc' : Label) (cs' : List (Nat × Bool)) : Prop where
  | none {cs_g cb_g} :
      ¬ labelMentions α acc' →
      RBReach g color wlab t acc' cs_g cb_g true →
      (cs' = cs_g ∨
        ∃ acc_a cs_a cb_a inFn_a extra q cb_in,
          dp l = false ∧ cs' = q ++ extra ++ cs_a ∧ cs_g = q ++ cs_a ∧
          RBReach g color wlab ⟨a, .aux1⟩ acc_a cs_a cb_a inFn_a ∧
          RBSub g color wlab (g.get ⟨a, .aux2⟩) (wlab ⟨a, .aux2⟩) cs_a cb_a false
            t acc' (q ++ cs_a) (cb_in ++ cb_a) true) →
      FnMarker g dp color wlab α a l t acc' cs'
  | over {p suf cs₀ cb₀ inFn₀ cs_g} :
      acc' = p ++ [.over α] ++ (wlab ⟨l, .aux2⟩ ++ suf) →
      ¬ labelMentions α (wlab ⟨l, .aux2⟩ ++ suf) →
      RBReach g color wlab (g.get ⟨l, .aux2⟩) (wlab ⟨l, .aux2⟩) cs₀ cb₀ inFn₀ →
      FanWalk g color wlab (g.get ⟨l, .aux2⟩) cs₀ t suf cs_g →
      cs' = cs_g →
      FnMarker g dp color wlab α a l t acc' cs'
  | under {p suf cs₀ cb₀ inFn₀ cs_g} :
      acc' = p ++ [.under α] ++ (wlab ⟨a, .aux2⟩ ++ suf) →
      ¬ labelMentions α (wlab ⟨a, .aux2⟩ ++ suf) →
      RBReach g color wlab (g.get ⟨a, .aux2⟩) (wlab ⟨a, .aux2⟩) cs₀ cb₀ inFn₀ →
      FanWalk g color wlab (g.get ⟨a, .aux2⟩) cs₀ t suf cs_g →
      (cs' = cs_g ∨
        ∃ acc_a cs_a cb_a inFn_a extra q cb_in,
          dp l = false ∧ cs' = q ++ extra ++ cs_a ∧ cs_g = q ++ cs_a ∧
          RBReach g color wlab ⟨a, .aux1⟩ acc_a cs_a cb_a inFn_a ∧
          RBSub g color wlab (g.get ⟨a, .aux2⟩) (wlab ⟨a, .aux2⟩) cs_a cb_a false
            t (wlab ⟨a, .aux2⟩ ++ suf) (q ++ cs_a) (cb_in ++ cb_a) false) →
      FnMarker g dp color wlab α a l t acc' cs'

/-- Helper: handling a quad crossing (`Q a l (g.get z) = true`) when stepping an external negative
wire `z` in `fn_last_marker`. -/
theorem fn_marker_quad_hit (c : Ctx g K d dp ty color wlab u Done a l)
    {z : Endpoint} (hz : g.Active z) (h1 : z.node ≠ a) (h2 : z.node ≠ l)
    (hneg : epPol g d z = false) (hq : Q a l (g.get z) = true)
    {P cs' cb'}
    (hrev_src : RevState g dp color wlab a l (g.get z) cs' cb' ∨
      ∃ acc_g cb_g inFn_g, RBReach g color wlab (g.get z) acc_g cs' cb_g inFn_g) :
    FnMarker g dp color wlab c.α a l ((g.stepAppLam a l).get z) (P ++ wlabAL g d wlab c.α a l z) cs' := by
  -- From `hrev_src`, we actually get `RBReach g ... (g.get z) ... cs' ...` in Mode 0!
  -- Wait: if `g.get z ∈ Q a l`, it CANNOT be in Mode 1 (`d0_arg_clean`)!
  have hRg : ∃ acc_g cb_g inFn_g, RBReach g color wlab (g.get z) acc_g cs' cb_g inFn_g := by
    rcases hrev_src with hrev | h
    · cases hrev with
      | mode0 _ _ hRg _ _ => exact ⟨_, _, _, hRg⟩
      | mode1 _ ho1 ho2 _ _ _ _ _ _ _ _ _ _ _ _ =>
        exfalso
        rcases c.quad_pos hq (c.pol_target hz hneg) with hxa | hxl
        · exact ho1 (congrArg Endpoint.node hxa)
        · exact ho2 (congrArg Endpoint.node hxl)
    · exact h
  obtain ⟨acc_g, cb_g, inFn_g, hRg⟩ := hRg
  rcases c.wire_cases hz h1 h2 hneg with
    ⟨hqf, _, _, _, _⟩ |
    ⟨hxa, _, _, _, hget, hw⟩ |
    ⟨hxa, hl1, hget, hw⟩ |
    ⟨hxl, hget, hw⟩
  · rw [hq] at hqf; cases hqf
  · rw [hget, hw]; rw [hxa] at hRg
    have hRl : RBReach g color wlab ⟨l, .prin⟩ c.α cs' cb_g true := by
      have := RBSub.app_fn hRg c.ha rfl; dsimp only at this; rwa [c.pr] at this
    have hR2 : RBReach g color wlab (g.get ⟨l, .aux2⟩) (wlab ⟨l, .aux2⟩) cs' ((l, cs') :: cb_g) false :=
      RBSub.lam_prin hRl c.hl rfl
    have hnom := c.hs.no_mention_acc c.α_not_done hR2
    exact .over (p := P ++ wlab z) (suf := []) (by simp [List.append_assoc])
      (by simpa using hnom) hR2 .nil rfl
  · rw [hget, hw]; rw [hxa] at hRg
    have hR2 : RBReach g color wlab (g.get ⟨a, .aux2⟩) (wlab ⟨a, .aux2⟩) cs' cb_g false :=
      RBSub.app_arg hRg c.ha rfl
    have hnom := c.hs.no_mention_acc c.α_not_done hR2
    exact .under (p := P ++ wlab z ++ [.over c.α] ++ wlab ⟨l, .aux2⟩) (suf := [])
      (by simp [List.append_assoc]) (by simpa using hnom) hR2 .nil (Or.inl rfl)
  · rw [hget, hw]; rw [hxl] at hRg
    cases hdpl : dp l with
    | true =>
      have hmem := c.hs.d1_exact l acc_g cs' cb_g inFn_g c.hl hdpl hRg
      obtain ⟨_, _, acc_l, cb_a, inFn_l, _, hRl, _⟩ := el_global_suffix hRg l cs' hmem
      obtain ⟨_, _, acc_a, inFn_a, hRa⟩ := c.into_lprin hRl c.root_start_ne_lprin
      have hR2 : RBReach g color wlab (g.get ⟨a, .aux2⟩) (wlab ⟨a, .aux2⟩) cs' cb_a false :=
        RBSub.app_arg hRa c.ha rfl
      have hnom := c.hs.no_mention_acc c.α_not_done hR2
      exact .under (p := P ++ wlab z) (suf := []) (by simp [List.append_assoc])
        (by simpa using hnom) hR2 .nil (Or.inl rfl)
    | false =>
      obtain ⟨extra, acc_a, cs_a, cb_a, inFn_a, _, hcs, _, _, hRa⟩ := d0_laux1_info c hdpl hRg
      have hR2 : RBReach g color wlab (g.get ⟨a, .aux2⟩) (wlab ⟨a, .aux2⟩) cs_a cb_a false :=
        RBSub.app_arg hRa c.ha rfl
      have hnom := c.hs.no_mention_acc c.α_not_done hR2
      refine .under (p := P ++ wlab z) (suf := []) (by simp [List.append_assoc])
        (by simpa using hnom) hR2 .nil ?_
      right
      exact ⟨acc_a, cs_a, cb_a, inFn_a, extra, [], [], hdpl, by simpa using hcs, rfl, hRa, by simpa using RBSub.refl⟩

theorem fn_last_marker (c : Ctx g K d dp ty color wlab u Done a l)
    {t acc' cs' cb'}
    (hR' : RBReach (g.stepAppLam a l) color (wlabAL g d wlab c.α a l) t acc' cs' cb' true) :
    FnMarker g dp color wlab c.α a l t acc' cs' := by
  generalize hin : true = inFn' at hR'
  induction hR' with
  | refl => cases hin
  | lam_prin => cases hin
  | app_arg => cases hin
  | @app_fn e' acc₁ cs₁ cb₁ inFn₁ hprev hk' hp _ =>
    have hact' := (RBReach.active_pol c.wf' c.pol' hprev).1
    obtain ⟨h1, h2, hact⟩ := c.active'.mp hact'
    have hk : g.kindOf e'.node = .app := by rw [← c.kind' h1 h2]; exact hk'
    have hz : g.Active ⟨e'.node, .prin⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e'.node, .prin⟩ = false := by simp [epPol, hk]
    cases hq : Q a l (g.get ⟨e'.node, .prin⟩) with
    | true =>
      cases reach_rev c hprev with
      | @mode0 acc cb inFn _ _ hRg _ _ =>
        exact fn_marker_quad_hit c (P := []) hz h1 h2 hneg hq (cb' := cb₁)
          (Or.inr ⟨_, _, _, RBSub.app_fn hRg hk hp⟩)
      | @mode1 acc_a cs_a cb_a inFn_a _ _ _ _ _ _ _ _ _ _ hdpl _ _ _ _ hRa _ _ _ _ hsub _ _ _ _ =>
        exfalso
        have hstep := RBSub.app_fn hsub hk hp
        have hcl := d0_arg_clean c hdpl hRa hstep
        rcases c.quad_pos hq (c.pol_target hz hneg) with hxa | hxl
        · exact hcl.1 hxa
        · exact hcl.2.2.1 hxl
    | false =>
      have hget : (g.stepAppLam a l).get ⟨e'.node, .prin⟩ = g.get ⟨e'.node, .prin⟩ := by
        rw [c.get' ((c.active' (e := ⟨e'.node, .prin⟩)).mpr ⟨h1, h2, hz⟩), (c.fol_FL_of_ext (n := 1) hq).1]
      have hw : wlabAL g d wlab c.α a l ⟨e'.node, .prin⟩ = wlab ⟨e'.node, .prin⟩ := c.wlabAL_ext hq
      rw [hget, hw]
      cases reach_rev c hprev with
      | @mode0 acc cb inFn _ _ hRg _ _ =>
        have hstep := RBSub.app_fn hRg hk hp
        exact .none (c.hs.no_mention_acc c.α_not_done hstep) hstep (Or.inl rfl)
      | @mode1 acc_a cs_a cb_a inFn_a extra _ _ _ _ q acc cb_in _ inFn
          hdpl _ _ hcs₁ _ hRa _ _ _ _ hsub _ _ _ _ =>
        have hstep := RBSub.app_fn hsub hk hp
        have hRstep : RBReach g color wlab (g.get ⟨e'.node, .prin⟩) (wlab ⟨e'.node, .prin⟩)
            (q ++ cs_a) (cb_in ++ cb_a) true :=
          RBSub.trans hRa (RBSub.trans (RBSub.app_arg .refl c.ha rfl) hstep)
        exact .none (c.hs.no_mention_acc c.α_not_done hRstep) hRstep
          (Or.inr ⟨acc_a, cs_a, cb_a, inFn_a, extra, q, cb_in, hdpl, hcs₁, rfl, hRa, hstep⟩)
  | @fan_aux1 e' acc₁ cs₁ cb₁ inFn₁ hprev hk' hp hn ih =>
    have ihm := ih hin
    obtain ⟨hact', hpol'⟩ := RBReach.active_pol c.wf' c.pol' hprev
    obtain ⟨h1, h2, hact⟩ := c.active'.mp hact'
    have hk : g.kindOf e'.node = .fan := by rw [← c.kind' h1 h2]; exact hk'
    have hd : d e'.node = true := by unfold epPol at hpol'; rw [hk', hp] at hpol'; exact hpol'
    have hz : g.Active ⟨e'.node, .prin⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e'.node, .prin⟩ = false := by simp [epPol, hk, hd]
    cases hq : Q a l (g.get ⟨e'.node, .prin⟩) with
    | true =>
      cases reach_rev c hprev with
      | @mode0 acc cb inFn _ _ hRg _ _ =>
        exact fn_marker_quad_hit c (P := acc₁) hz h1 h2 hneg hq (cb' := cb₁)
          (Or.inr ⟨_, _, _, RBSub.fan_aux1 hRg hk hp hn⟩)
      | @mode1 acc_a cs_a cb_a inFn_a extra _ _ _ _ q _ _ _ _ hdpl _ _ hcs₁ _ hRa _ _ _ _ hsub _ _ _ _ =>
        exfalso
        have hn_g : color e'.node ∉ (q ++ cs_a).map Prod.fst := by
          intro hm; apply hn; rw [hcs₁]; simp only [List.map_append, List.mem_append] at hm ⊢
          rcases hm with h | h; exact Or.inl (Or.inl h); exact Or.inr h
        have hcl := d0_arg_clean c hdpl hRa (RBSub.fan_aux1 hsub hk hp hn_g)
        rcases c.quad_pos hq (c.pol_target hz hneg) with hxa | hxl
        · exact hcl.1 hxa
        · exact hcl.2.2.1 hxl
    | false =>
      have hget : (g.stepAppLam a l).get ⟨e'.node, .prin⟩ = g.get ⟨e'.node, .prin⟩ := by
        rw [c.get' ((c.active' (e := ⟨e'.node, .prin⟩)).mpr ⟨h1, h2, hz⟩), (c.fol_FL_of_ext (n := 1) hq).1]
      have hw : wlabAL g d wlab c.α a l ⟨e'.node, .prin⟩ = wlab ⟨e'.node, .prin⟩ := c.wlabAL_ext hq
      rw [hget, hw]
      cases ihm with
      | @none cs_g cb_g _ hRg hrel =>
        rcases hrel with rfl | ⟨acc_a, cs_a, cb_a, inFn_a, extra, q, cb_in, hdpl, hcs₁, rfl, hRa, hsub⟩
        · have hstep := RBSub.fan_aux1 hRg hk hp hn
          exact .none (c.hs.no_mention_acc c.α_not_done hstep) hstep (Or.inl rfl)
        · have hn_g : color e'.node ∉ (q ++ cs_a).map Prod.fst := by
            intro hm; apply hn; rw [hcs₁]; simp only [List.map_append, List.mem_append] at hm ⊢
            rcases hm with h | h; exact Or.inl (Or.inl h); exact Or.inr h
          have hstep := RBSub.fan_aux1 hsub hk hp hn_g
          have hRstep := RBSub.fan_aux1 hRg hk hp hn_g
          exact .none (c.hs.no_mention_acc c.α_not_done hRstep) hRstep
            (Or.inr ⟨acc_a, cs_a, cb_a, inFn_a, extra, (color e'.node, false) :: q, cb_in,
              hdpl, by simp [hcs₁], rfl, hRa, hstep⟩)
      | @over p suf cs₀ cb₀ inFn₀ cs_g hacc _ hR0 hwk hcs_eq =>
        subst hcs_eq
        have hwk' := FanWalk.aux1 hwk hk hp hn
        have hnom := c.hs.no_mention_acc c.α_not_done (RBSub.trans hR0 (FF.FanWalk.toRBSub hwk' _ cb₀ inFn₀))
        exact .over (p := p) (suf := suf ++ wlab ⟨e'.node, .prin⟩)
          (by rw [hacc]; simp [List.append_assoc]) hnom hR0 hwk' rfl
      | @under p suf cs₀ cb₀ inFn₀ cs_g hacc _ hR0 hwk hrel =>
        rcases hrel with rfl | ⟨acc_a, cs_a, cb_a, inFn_a, extra, q, cb_in, hdpl, hcs₁, rfl, hRa, hsub⟩
        · have hwk' := FanWalk.aux1 hwk hk hp hn
          have hnom := c.hs.no_mention_acc c.α_not_done (RBSub.trans hR0 (FF.FanWalk.toRBSub hwk' _ cb₀ inFn₀))
          exact .under (p := p) (suf := suf ++ wlab ⟨e'.node, .prin⟩)
            (by rw [hacc]; simp [List.append_assoc]) hnom hR0 hwk' (Or.inl rfl)
        · have hn_g : color e'.node ∉ (q ++ cs_a).map Prod.fst := by
            intro hm; apply hn; rw [hcs₁]; simp only [List.map_append, List.mem_append] at hm ⊢
            rcases hm with h | h; exact Or.inl (Or.inl h); exact Or.inr h
          have hwk' := FanWalk.aux1 hwk hk hp hn_g
          have hnom := c.hs.no_mention_acc c.α_not_done (RBSub.trans hR0 (FF.FanWalk.toRBSub hwk' _ cb₀ inFn₀))
          have hstep := RBSub.fan_aux1 hsub hk hp hn_g
          exact .under (p := p) (suf := suf ++ wlab ⟨e'.node, .prin⟩)
            (by rw [hacc]; simp [List.append_assoc]) hnom hR0 hwk'
            (Or.inr ⟨acc_a, cs_a, cb_a, inFn_a, extra, (color e'.node, false) :: q, cb_in,
              hdpl, by simp [hcs₁], rfl, hRa, by simpa [List.append_assoc] using hstep⟩)
  | @fan_aux2 e' acc₁ cs₁ cb₁ inFn₁ hprev hk' hp hn ih =>
    have ihm := ih hin
    obtain ⟨hact', hpol'⟩ := RBReach.active_pol c.wf' c.pol' hprev
    obtain ⟨h1, h2, hact⟩ := c.active'.mp hact'
    have hk : g.kindOf e'.node = .fan := by rw [← c.kind' h1 h2]; exact hk'
    have hd : d e'.node = true := by unfold epPol at hpol'; rw [hk', hp] at hpol'; exact hpol'
    have hz : g.Active ⟨e'.node, .prin⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e'.node, .prin⟩ = false := by simp [epPol, hk, hd]
    cases hq : Q a l (g.get ⟨e'.node, .prin⟩) with
    | true =>
      cases reach_rev c hprev with
      | @mode0 acc cb inFn _ _ hRg _ _ =>
        exact fn_marker_quad_hit c (P := acc₁) hz h1 h2 hneg hq (cb' := cb₁)
          (Or.inr ⟨_, _, _, RBSub.fan_aux2 hRg hk hp hn⟩)
      | @mode1 acc_a cs_a cb_a inFn_a extra _ _ _ _ q _ _ _ _ hdpl _ _ hcs₁ _ hRa _ _ _ _ hsub _ _ _ _ =>
        exfalso
        have hn_g : color e'.node ∉ (q ++ cs_a).map Prod.fst := by
          intro hm; apply hn; rw [hcs₁]; simp only [List.map_append, List.mem_append] at hm ⊢
          rcases hm with h | h; exact Or.inl (Or.inl h); exact Or.inr h
        have hcl := d0_arg_clean c hdpl hRa (RBSub.fan_aux2 hsub hk hp hn_g)
        rcases c.quad_pos hq (c.pol_target hz hneg) with hxa | hxl
        · exact hcl.1 hxa
        · exact hcl.2.2.1 hxl
    | false =>
      have hget : (g.stepAppLam a l).get ⟨e'.node, .prin⟩ = g.get ⟨e'.node, .prin⟩ := by
        rw [c.get' ((c.active' (e := ⟨e'.node, .prin⟩)).mpr ⟨h1, h2, hz⟩), (c.fol_FL_of_ext (n := 1) hq).1]
      have hw : wlabAL g d wlab c.α a l ⟨e'.node, .prin⟩ = wlab ⟨e'.node, .prin⟩ := c.wlabAL_ext hq
      rw [hget, hw]
      cases ihm with
      | @none cs_g cb_g _ hRg hrel =>
        rcases hrel with rfl | ⟨acc_a, cs_a, cb_a, inFn_a, extra, q, cb_in, hdpl, hcs₁, rfl, hRa, hsub⟩
        · have hstep := RBSub.fan_aux2 hRg hk hp hn
          exact .none (c.hs.no_mention_acc c.α_not_done hstep) hstep (Or.inl rfl)
        · have hn_g : color e'.node ∉ (q ++ cs_a).map Prod.fst := by
            intro hm; apply hn; rw [hcs₁]; simp only [List.map_append, List.mem_append] at hm ⊢
            rcases hm with h | h; exact Or.inl (Or.inl h); exact Or.inr h
          have hstep := RBSub.fan_aux2 hsub hk hp hn_g
          have hRstep := RBSub.fan_aux2 hRg hk hp hn_g
          exact .none (c.hs.no_mention_acc c.α_not_done hRstep) hRstep
            (Or.inr ⟨acc_a, cs_a, cb_a, inFn_a, extra, (color e'.node, true) :: q, cb_in,
              hdpl, by simp [hcs₁], rfl, hRa, hstep⟩)
      | @over p suf cs₀ cb₀ inFn₀ cs_g hacc _ hR0 hwk hcs_eq =>
        subst hcs_eq
        have hwk' := FanWalk.aux2 hwk hk hp hn
        have hnom := c.hs.no_mention_acc c.α_not_done (RBSub.trans hR0 (FF.FanWalk.toRBSub hwk' _ cb₀ inFn₀))
        exact .over (p := p) (suf := suf ++ wlab ⟨e'.node, .prin⟩)
          (by rw [hacc]; simp [List.append_assoc]) hnom hR0 hwk' rfl
      | @under p suf cs₀ cb₀ inFn₀ cs_g hacc _ hR0 hwk hrel =>
        rcases hrel with rfl | ⟨acc_a, cs_a, cb_a, inFn_a, extra, q, cb_in, hdpl, hcs₁, rfl, hRa, hsub⟩
        · have hwk' := FanWalk.aux2 hwk hk hp hn
          have hnom := c.hs.no_mention_acc c.α_not_done (RBSub.trans hR0 (FF.FanWalk.toRBSub hwk' _ cb₀ inFn₀))
          exact .under (p := p) (suf := suf ++ wlab ⟨e'.node, .prin⟩)
            (by rw [hacc]; simp [List.append_assoc]) hnom hR0 hwk' (Or.inl rfl)
        · have hn_g : color e'.node ∉ (q ++ cs_a).map Prod.fst := by
            intro hm; apply hn; rw [hcs₁]; simp only [List.map_append, List.mem_append] at hm ⊢
            rcases hm with h | h; exact Or.inl (Or.inl h); exact Or.inr h
          have hwk' := FanWalk.aux2 hwk hk hp hn_g
          have hnom := c.hs.no_mention_acc c.α_not_done (RBSub.trans hR0 (FF.FanWalk.toRBSub hwk' _ cb₀ inFn₀))
          have hstep := RBSub.fan_aux2 hsub hk hp hn_g
          exact .under (p := p) (suf := suf ++ wlab ⟨e'.node, .prin⟩)
            (by rw [hacc]; simp [List.append_assoc]) hnom hR0 hwk'
            (Or.inr ⟨acc_a, cs_a, cb_a, inFn_a, extra, (color e'.node, true) :: q, cb_in,
              hdpl, by simp [hcs₁], rfl, hRa, by simpa [List.append_assoc] using hstep⟩)
  | @fan_prin_false e' acc₁ col cs₁ cb₁ inFn₁ hprev hk' hp hc ih =>
    have ihm := ih hin
    obtain ⟨hact', hpol'⟩ := RBReach.active_pol c.wf' c.pol' hprev
    obtain ⟨h1, h2, hact⟩ := c.active'.mp hact'
    have hk : g.kindOf e'.node = .fan := by rw [← c.kind' h1 h2]; exact hk'
    have hd : d e'.node = false := by
      unfold epPol at hpol'; rw [hk', hp] at hpol'; cases h : d e'.node <;> simp_all
    have hz : g.Active ⟨e'.node, .aux1⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e'.node, .aux1⟩ = false := by simp [epPol, hk, hd]
    cases hq : Q a l (g.get ⟨e'.node, .aux1⟩) with
    | true =>
      cases reach_rev c hprev with
      | @mode0 acc cb inFn _ _ hRg _ _ =>
        exact fn_marker_quad_hit c (P := acc₁) hz h1 h2 hneg hq (cb' := cb₁)
          (Or.inr ⟨_, _, _, RBSub.fan_prin_false hRg hk hp hc⟩)
      | @mode1 acc_a cs_a cb_a inFn_a _ _ _ _ _ q _ _ _ _ hdpl _ _ hcs₁ _ hRa _ _ _ _ hsub _ _ _ _ =>
        exfalso
        have hqne := d0_arg_fan_prin_nonempty c hdpl hRa hsub hk hp
        cases q with
        | nil => exact absurd rfl hqne
        | cons hdq q' =>
          simp only [List.cons_append, List.cons.injEq] at hcs₁; obtain ⟨rfl, _⟩ := hcs₁
          have hcl := d0_arg_clean c hdpl hRa (RBSub.fan_prin_false hsub hk hp hc)
          rcases c.quad_pos hq (c.pol_target hz hneg) with hxa | hxl
          · exact hcl.1 hxa
          · exact hcl.2.2.1 hxl
    | false =>
      have hget : (g.stepAppLam a l).get ⟨e'.node, .aux1⟩ = g.get ⟨e'.node, .aux1⟩ := by
        rw [c.get' ((c.active' (e := ⟨e'.node, .aux1⟩)).mpr ⟨h1, h2, hz⟩), (c.fol_FL_of_ext (n := 1) hq).1]
      have hw : wlabAL g d wlab c.α a l ⟨e'.node, .aux1⟩ = wlab ⟨e'.node, .aux1⟩ := c.wlabAL_ext hq
      rw [hget, hw]
      cases ihm with
      | @none cs_g cb_g _ hRg hrel =>
        rcases hrel with rfl | ⟨acc_a, cs_a, cb_a, inFn_a, extra, q, cb_in, hdpl, hcs₁, rfl, hRa, hsub⟩
        · have hstep := RBSub.fan_prin_false hRg hk hp hc
          exact .none (c.hs.no_mention_acc c.α_not_done hstep) hstep (Or.inl rfl)
        · have hqne := d0_arg_fan_prin_nonempty c hdpl hRa hsub hk hp
          cases q with
          | nil => exact absurd rfl hqne
          | cons hdq q' =>
            simp only [List.cons_append, List.cons.injEq] at hcs₁; obtain ⟨rfl, hcs''⟩ := hcs₁
            have hstep := RBSub.fan_prin_false hsub hk hp hc
            have hRstep := RBSub.fan_prin_false hRg hk hp hc
            exact .none (c.hs.no_mention_acc c.α_not_done hRstep) hRstep
              (Or.inr ⟨acc_a, cs_a, cb_a, inFn_a, extra, q', cb_in, hdpl, hcs'', rfl, hRa, hstep⟩)
      | @over p suf cs₀ cb₀ inFn₀ cs_g hacc _ hR0 hwk hcs_eq =>
        subst hcs_eq
        have hwk' := FanWalk.prin_false hwk hk hp hc
        have hnom := c.hs.no_mention_acc c.α_not_done (RBSub.trans hR0 (FF.FanWalk.toRBSub hwk' _ cb₀ inFn₀))
        exact .over (p := p) (suf := suf ++ wlab ⟨e'.node, .aux1⟩)
          (by rw [hacc]; simp [List.append_assoc]) hnom hR0 hwk' rfl
      | @under p suf cs₀ cb₀ inFn₀ cs_g hacc _ hR0 hwk hrel =>
        rcases hrel with rfl | ⟨acc_a, cs_a, cb_a, inFn_a, extra, q, cb_in, hdpl, hcs₁, rfl, hRa, hsub⟩
        · have hwk' := FanWalk.prin_false hwk hk hp hc
          have hnom := c.hs.no_mention_acc c.α_not_done (RBSub.trans hR0 (FF.FanWalk.toRBSub hwk' _ cb₀ inFn₀))
          exact .under (p := p) (suf := suf ++ wlab ⟨e'.node, .aux1⟩)
            (by rw [hacc]; simp [List.append_assoc]) hnom hR0 hwk' (Or.inl rfl)
        · have hqne := d0_arg_fan_prin_nonempty c hdpl hRa hsub hk hp
          cases q with
          | nil => exact absurd rfl hqne
          | cons hdq q' =>
            simp only [List.cons_append, List.cons.injEq] at hcs₁; obtain ⟨rfl, hcs''⟩ := hcs₁
            have hwk' := FanWalk.prin_false hwk hk hp hc
            have hnom := c.hs.no_mention_acc c.α_not_done (RBSub.trans hR0 (FF.FanWalk.toRBSub hwk' _ cb₀ inFn₀))
            have hstep := RBSub.fan_prin_false hsub hk hp hc
            exact .under (p := p) (suf := suf ++ wlab ⟨e'.node, .aux1⟩)
              (by rw [hacc]; simp [List.append_assoc]) hnom hR0 hwk'
              (Or.inr ⟨acc_a, cs_a, cb_a, inFn_a, extra, q', cb_in, hdpl, hcs'', rfl, hRa,
                by simpa [List.append_assoc] using hstep⟩)
  | @fan_prin_true e' acc₁ col cs₁ cb₁ inFn₁ hprev hk' hp hc ih =>
    have ihm := ih hin
    obtain ⟨hact', hpol'⟩ := RBReach.active_pol c.wf' c.pol' hprev
    obtain ⟨h1, h2, hact⟩ := c.active'.mp hact'
    have hk : g.kindOf e'.node = .fan := by rw [← c.kind' h1 h2]; exact hk'
    have hd : d e'.node = false := by
      unfold epPol at hpol'; rw [hk', hp] at hpol'; cases h : d e'.node <;> simp_all
    have hz : g.Active ⟨e'.node, .aux2⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e'.node, .aux2⟩ = false := by simp [epPol, hk, hd]
    cases hq : Q a l (g.get ⟨e'.node, .aux2⟩) with
    | true =>
      cases reach_rev c hprev with
      | @mode0 acc cb inFn _ _ hRg _ _ =>
        exact fn_marker_quad_hit c (P := acc₁) hz h1 h2 hneg hq (cb' := cb₁)
          (Or.inr ⟨_, _, _, RBSub.fan_prin_true hRg hk hp hc⟩)
      | @mode1 acc_a cs_a cb_a inFn_a _ _ _ _ _ q _ _ _ _ hdpl _ _ hcs₁ _ hRa _ _ _ _ hsub _ _ _ _ =>
        exfalso
        have hqne := d0_arg_fan_prin_nonempty c hdpl hRa hsub hk hp
        cases q with
        | nil => exact absurd rfl hqne
        | cons hdq q' =>
          simp only [List.cons_append, List.cons.injEq] at hcs₁; obtain ⟨rfl, _⟩ := hcs₁
          have hcl := d0_arg_clean c hdpl hRa (RBSub.fan_prin_true hsub hk hp hc)
          rcases c.quad_pos hq (c.pol_target hz hneg) with hxa | hxl
          · exact hcl.1 hxa
          · exact hcl.2.2.1 hxl
    | false =>
      have hget : (g.stepAppLam a l).get ⟨e'.node, .aux2⟩ = g.get ⟨e'.node, .aux2⟩ := by
        rw [c.get' ((c.active' (e := ⟨e'.node, .aux2⟩)).mpr ⟨h1, h2, hz⟩), (c.fol_FL_of_ext (n := 1) hq).1]
      have hw : wlabAL g d wlab c.α a l ⟨e'.node, .aux2⟩ = wlab ⟨e'.node, .aux2⟩ := c.wlabAL_ext hq
      rw [hget, hw]
      cases ihm with
      | @none cs_g cb_g _ hRg hrel =>
        rcases hrel with rfl | ⟨acc_a, cs_a, cb_a, inFn_a, extra, q, cb_in, hdpl, hcs₁, rfl, hRa, hsub⟩
        · have hstep := RBSub.fan_prin_true hRg hk hp hc
          exact .none (c.hs.no_mention_acc c.α_not_done hstep) hstep (Or.inl rfl)
        · have hqne := d0_arg_fan_prin_nonempty c hdpl hRa hsub hk hp
          cases q with
          | nil => exact absurd rfl hqne
          | cons hdq q' =>
            simp only [List.cons_append, List.cons.injEq] at hcs₁; obtain ⟨rfl, hcs''⟩ := hcs₁
            have hstep := RBSub.fan_prin_true hsub hk hp hc
            have hRstep := RBSub.fan_prin_true hRg hk hp hc
            exact .none (c.hs.no_mention_acc c.α_not_done hRstep) hRstep
              (Or.inr ⟨acc_a, cs_a, cb_a, inFn_a, extra, q', cb_in, hdpl, hcs'', rfl, hRa, hstep⟩)
      | @over p suf cs₀ cb₀ inFn₀ cs_g hacc _ hR0 hwk hcs_eq =>
        subst hcs_eq
        have hwk' := FanWalk.prin_true hwk hk hp hc
        have hnom := c.hs.no_mention_acc c.α_not_done (RBSub.trans hR0 (FF.FanWalk.toRBSub hwk' _ cb₀ inFn₀))
        exact .over (p := p) (suf := suf ++ wlab ⟨e'.node, .aux2⟩)
          (by rw [hacc]; simp [List.append_assoc]) hnom hR0 hwk' rfl
      | @under p suf cs₀ cb₀ inFn₀ cs_g hacc _ hR0 hwk hrel =>
        rcases hrel with rfl | ⟨acc_a, cs_a, cb_a, inFn_a, extra, q, cb_in, hdpl, hcs₁, rfl, hRa, hsub⟩
        · have hwk' := FanWalk.prin_true hwk hk hp hc
          have hnom := c.hs.no_mention_acc c.α_not_done (RBSub.trans hR0 (FF.FanWalk.toRBSub hwk' _ cb₀ inFn₀))
          exact .under (p := p) (suf := suf ++ wlab ⟨e'.node, .aux2⟩)
            (by rw [hacc]; simp [List.append_assoc]) hnom hR0 hwk' (Or.inl rfl)
        · have hqne := d0_arg_fan_prin_nonempty c hdpl hRa hsub hk hp
          cases q with
          | nil => exact absurd rfl hqne
          | cons hdq q' =>
            simp only [List.cons_append, List.cons.injEq] at hcs₁; obtain ⟨rfl, hcs''⟩ := hcs₁
            have hwk' := FanWalk.prin_true hwk hk hp hc
            have hnom := c.hs.no_mention_acc c.α_not_done (RBSub.trans hR0 (FF.FanWalk.toRBSub hwk' _ cb₀ inFn₀))
            have hstep := RBSub.fan_prin_true hsub hk hp hc
            exact .under (p := p) (suf := suf ++ wlab ⟨e'.node, .aux2⟩)
              (by rw [hacc]; simp [List.append_assoc]) hnom hR0 hwk'
              (Or.inr ⟨acc_a, cs_a, cb_a, inFn_a, extra, q', cb_in, hdpl, hcs'', rfl, hRa,
                by simpa [List.append_assoc] using hstep⟩)

/-- Front-stepped `FanWalk` length and decomposition (for tracing two `FanWalk`s from the same start). -/
inductive FanWalkF (g : Net) (color : NodeId → Nat) (wlab : Endpoint → Label) :
    Nat → Endpoint → List (Nat × Bool) → Endpoint → Label → List (Nat × Bool) → Prop where
  | nil {e cs} : FanWalkF g color wlab 0 e cs e [] cs
  | aux1 {n e cs t suf cst} :
      g.kindOf e.node = .fan → e.port = .aux1 → color e.node ∉ cs.map Prod.fst →
      FanWalkF g color wlab n (g.get ⟨e.node, .prin⟩) ((color e.node, false) :: cs) t suf cst →
      FanWalkF g color wlab (n + 1) e cs t (wlab ⟨e.node, .prin⟩ ++ suf) cst
  | aux2 {n e cs t suf cst} :
      g.kindOf e.node = .fan → e.port = .aux2 → color e.node ∉ cs.map Prod.fst →
      FanWalkF g color wlab n (g.get ⟨e.node, .prin⟩) ((color e.node, true) :: cs) t suf cst →
      FanWalkF g color wlab (n + 1) e cs t (wlab ⟨e.node, .prin⟩ ++ suf) cst
  | prin_false {n e col cs t suf cst} :
      g.kindOf e.node = .fan → e.port = .prin → color e.node = col →
      FanWalkF g color wlab n (g.get ⟨e.node, .aux1⟩) cs t suf cst →
      FanWalkF g color wlab (n + 1) e ((col, false) :: cs) t (wlab ⟨e.node, .aux1⟩ ++ suf) cst
  | prin_true {n e col cs t suf cst} :
      g.kindOf e.node = .fan → e.port = .prin → color e.node = col →
      FanWalkF g color wlab n (g.get ⟨e.node, .aux2⟩) cs t suf cst →
      FanWalkF g color wlab (n + 1) e ((col, true) :: cs) t (wlab ⟨e.node, .aux2⟩ ++ suf) cst

theorem FanWalkF.snoc_aux1 {g : Net} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {n s cs₀ e suf cs} (hw : FanWalkF g color wlab n s cs₀ e suf cs)
    (hk : g.kindOf e.node = .fan) (hp : e.port = .aux1) (hn : color e.node ∉ cs.map Prod.fst) :
    FanWalkF g color wlab (n + 1) s cs₀ (g.get ⟨e.node, .prin⟩)
      (suf ++ wlab ⟨e.node, .prin⟩) ((color e.node, false) :: cs) := by
  induction hw with
  | nil => simpa using FanWalkF.aux1 hk hp hn .nil
  | aux1 hk' hp' hn' _ ih => simpa [List.append_assoc] using FanWalkF.aux1 hk' hp' hn' (ih hk hp hn)
  | aux2 hk' hp' hn' _ ih => simpa [List.append_assoc] using FanWalkF.aux2 hk' hp' hn' (ih hk hp hn)
  | prin_false hk' hp' hc' _ ih => simpa [List.append_assoc] using FanWalkF.prin_false hk' hp' hc' (ih hk hp hn)
  | prin_true hk' hp' hc' _ ih => simpa [List.append_assoc] using FanWalkF.prin_true hk' hp' hc' (ih hk hp hn)

theorem FanWalkF.snoc_aux2 {g : Net} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {n s cs₀ e suf cs} (hw : FanWalkF g color wlab n s cs₀ e suf cs)
    (hk : g.kindOf e.node = .fan) (hp : e.port = .aux2) (hn : color e.node ∉ cs.map Prod.fst) :
    FanWalkF g color wlab (n + 1) s cs₀ (g.get ⟨e.node, .prin⟩)
      (suf ++ wlab ⟨e.node, .prin⟩) ((color e.node, true) :: cs) := by
  induction hw with
  | nil => simpa using FanWalkF.aux2 hk hp hn .nil
  | aux1 hk' hp' hn' _ ih => simpa [List.append_assoc] using FanWalkF.aux1 hk' hp' hn' (ih hk hp hn)
  | aux2 hk' hp' hn' _ ih => simpa [List.append_assoc] using FanWalkF.aux2 hk' hp' hn' (ih hk hp hn)
  | prin_false hk' hp' hc' _ ih => simpa [List.append_assoc] using FanWalkF.prin_false hk' hp' hc' (ih hk hp hn)
  | prin_true hk' hp' hc' _ ih => simpa [List.append_assoc] using FanWalkF.prin_true hk' hp' hc' (ih hk hp hn)

theorem FanWalkF.snoc_prin_false {g : Net} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {n s cs₀ e suf col cs} (hw : FanWalkF g color wlab n s cs₀ e suf ((col, false) :: cs))
    (hk : g.kindOf e.node = .fan) (hp : e.port = .prin) (hc : color e.node = col) :
    FanWalkF g color wlab (n + 1) s cs₀ (g.get ⟨e.node, .aux1⟩) (suf ++ wlab ⟨e.node, .aux1⟩) cs := by
  generalize hst : (col, false) :: cs = st at hw
  induction hw generalizing cs with
  | nil => subst hst; simpa using FanWalkF.prin_false hk hp hc .nil
  | aux1 hk' hp' hn' _ ih => simpa [List.append_assoc] using FanWalkF.aux1 hk' hp' hn' (ih hk hp hc hst)
  | aux2 hk' hp' hn' _ ih => simpa [List.append_assoc] using FanWalkF.aux2 hk' hp' hn' (ih hk hp hc hst)
  | prin_false hk' hp' hc' _ ih => simpa [List.append_assoc] using FanWalkF.prin_false hk' hp' hc' (ih hk hp hc hst)
  | prin_true hk' hp' hc' _ ih => simpa [List.append_assoc] using FanWalkF.prin_true hk' hp' hc' (ih hk hp hc hst)

theorem FanWalkF.snoc_prin_true {g : Net} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {n s cs₀ e suf col cs} (hw : FanWalkF g color wlab n s cs₀ e suf ((col, true) :: cs))
    (hk : g.kindOf e.node = .fan) (hp : e.port = .prin) (hc : color e.node = col) :
    FanWalkF g color wlab (n + 1) s cs₀ (g.get ⟨e.node, .aux2⟩) (suf ++ wlab ⟨e.node, .aux2⟩) cs := by
  generalize hst : (col, true) :: cs = st at hw
  induction hw generalizing cs with
  | nil => subst hst; simpa using FanWalkF.prin_true hk hp hc .nil
  | aux1 hk' hp' hn' _ ih => simpa [List.append_assoc] using FanWalkF.aux1 hk' hp' hn' (ih hk hp hc hst)
  | aux2 hk' hp' hn' _ ih => simpa [List.append_assoc] using FanWalkF.aux2 hk' hp' hn' (ih hk hp hc hst)
  | prin_false hk' hp' hc' _ ih => simpa [List.append_assoc] using FanWalkF.prin_false hk' hp' hc' (ih hk hp hc hst)
  | prin_true hk' hp' hc' _ ih => simpa [List.append_assoc] using FanWalkF.prin_true hk' hp' hc' (ih hk hp hc hst)

theorem FanWalk.toF {g : Net} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {s cs₀ t suf cst} (hw : FanWalk g color wlab s cs₀ t suf cst) :
    ∃ n, FanWalkF g color wlab n s cs₀ t suf cst := by
  induction hw with
  | nil => exact ⟨0, .nil⟩
  | aux1 _ hk hp hn ih => obtain ⟨n, hf⟩ := ih; exact ⟨n + 1, hf.snoc_aux1 hk hp hn⟩
  | aux2 _ hk hp hn ih => obtain ⟨n, hf⟩ := ih; exact ⟨n + 1, hf.snoc_aux2 hk hp hn⟩
  | prin_false _ hk hp hc ih => obtain ⟨n, hf⟩ := ih; exact ⟨n + 1, hf.snoc_prin_false hk hp hc⟩
  | prin_true _ hk hp hc ih => obtain ⟨n, hf⟩ := ih; exact ⟨n + 1, hf.snoc_prin_true hk hp hc⟩

theorem FanWalkF.toFanWalk {g : Net} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {n s cs₀ t suf cst} (hf : FanWalkF g color wlab n s cs₀ t suf cst) :
    FanWalk g color wlab s cs₀ t suf cst := by
  have append_fw : ∀ {e₁ cs₁ e₂ suf₁ cs₂ e₃ suf₂ cs₃},
      FanWalk g color wlab e₁ cs₁ e₂ suf₁ cs₂ →
      FanWalk g color wlab e₂ cs₂ e₃ suf₂ cs₃ →
      FanWalk g color wlab e₁ cs₁ e₃ (suf₁ ++ suf₂) cs₃ := by
    intro e₁ cs₁ e₂ suf₁ cs₂ e₃ suf₂ cs₃ h1 h2
    induction h2 with
    | nil => simpa using h1
    | aux1 _ hk hp hn ih => simpa [List.append_assoc] using FanWalk.aux1 ih hk hp hn
    | aux2 _ hk hp hn ih => simpa [List.append_assoc] using FanWalk.aux2 ih hk hp hn
    | prin_false _ hk hp hc ih => simpa [List.append_assoc] using FanWalk.prin_false ih hk hp hc
    | prin_true _ hk hp hc ih => simpa [List.append_assoc] using FanWalk.prin_true ih hk hp hc
  induction hf with
  | nil => exact .nil
  | aux1 hk hp hn _ ih => exact append_fw (by simpa using FanWalk.aux1 .nil hk hp hn) ih
  | aux2 hk hp hn _ ih => exact append_fw (by simpa using FanWalk.aux2 .nil hk hp hn) ih
  | prin_false hk hp hc _ ih => exact append_fw (by simpa using FanWalk.prin_false .nil hk hp hc) ih
  | prin_true hk hp hc _ ih => exact append_fw (by simpa using FanWalk.prin_true .nil hk hp hc) ih

/-- Two `FanWalk`s in `g` from the SAME reachable start `s` with the SAME accumulated suffix `suf`,
both ending at `isLamOrFanPlus` endpoints `t₁, t₂`, cannot end at distinct `lam.prin`s or opposite
`aux1`/`aux2` ports of the same `fan+`! -/
theorem fw_same_start (c : Ctx g K d dp ty color wlab u Done a l)
    {n₁ n₂ s A₁ cs₁ cb₁ inFn₁ A₂ cs₂ cb₂ inFn₂ t₁ t₂ suf cs₁' cs₂'}
    (hR1 : RBReach g color wlab s A₁ cs₁ cb₁ inFn₁)
    (hR2 : RBReach g color wlab s A₂ cs₂ cb₂ inFn₂)
    (hf1 : FanWalkF g color wlab n₁ s cs₁ t₁ suf cs₁')
    (hf2 : FanWalkF g color wlab n₂ s cs₂ t₂ suf cs₂')
    (ht1 : isLamOrFanPlus g d t₁) (ht2 : isLamOrFanPlus g d t₂) :
    (∀ l₁ l₂, t₁ = ⟨l₁, .prin⟩ → t₂ = ⟨l₂, .prin⟩ → l₁ = l₂) ∧
    (∀ f, g.kindOf f = .fan → d f = true → t₁ = ⟨f, .aux1⟩ → t₂ = ⟨f, .aux2⟩ → False) := by
  induction hf1 generalizing A₁ n₂ A₂ cs₂ cb₂ inFn₂ cs₂' with
  | @nil e cs =>
    have hw2 := hf2.toFanWalk
    constructor
    · intro l₁ l₂ h1 h2
      subst h1 h2
      rcases ht1 with ⟨hl1, _⟩ | ⟨_, _, hp1⟩
      · generalize hs2 : ([] : Label) = s2 at hf2
        cases hf2 with
        | nil => rfl
        | aux1 hk _ _ _ => simp [hl1] at hk
        | aux2 hk _ _ _ => simp [hl1] at hk
        | prin_false hk _ _ _ => simp [hl1] at hk
        | prin_true hk _ _ _ => simp [hl1] at hk
      · rcases hp1 with h | h <;> cases h
    · intro f hf hdf h1 h2
      subst h1 h2
      exact c.hs.fan_no_zero_cycle f .aux1 .aux2 A₂ cs₂ cb₂ inFn₂ cs₂'
        hf hdf (by decide) (by decide) (by decide) hR2 hw2
  | @aux1 m₁ e cs t₁ suf₁ cs₁' hk1 hp1 hn1 rest1 ih =>
    generalize hs2 : wlab ⟨e.node, .prin⟩ ++ suf₁ = s2 at hf2
    cases hf2 with
    | nil =>
      have hw1 : FanWalk g color wlab t₂ cs t₁ [] cs₁' := by
        have := (FanWalkF.aux1 hk1 hp1 hn1 rest1).toFanWalk; rwa [hs2] at this
      constructor
      · intro l₁ l₂ _ h2
        subst h2
        rcases ht2 with ⟨hl2, _⟩ | ⟨_, _, hp2⟩
        · simp [hl2] at hk1
        · rcases hp2 with h | h <;> cases h
      · intro f hf hdf h1 h2
        subst h1 h2
        exact c.hs.fan_no_zero_cycle f .aux2 .aux1 A₁ cs cb₁ inFn₁ cs₁'
          hf hdf (by decide) (by decide) (by decide) hR1 hw1
    | @aux1 m₂ _ _ _ suf₂ _ hk2 hp2 hn2 rest2 =>
      have hsuf : suf₁ = suf₂ := List.append_cancel_left hs2
      subst hsuf
      exact ih (RBSub.fan_aux1 hR1 hk1 hp1 hn1) (RBSub.fan_aux1 hR2 hk2 hp2 hn2) rest2 ht1
    | aux2 _ hp2 _ _ => rw [hp1] at hp2; cases hp2
    | prin_false _ hp2 _ _ => rw [hp1] at hp2; cases hp2
    | prin_true _ hp2 _ _ => rw [hp1] at hp2; cases hp2
  | @aux2 m₁ e cs t₁ suf₁ cs₁' hk1 hp1 hn1 rest1 ih =>
    generalize hs2 : wlab ⟨e.node, .prin⟩ ++ suf₁ = s2 at hf2
    cases hf2 with
    | nil =>
      have hw1 : FanWalk g color wlab t₂ cs t₁ [] cs₁' := by
        have := (FanWalkF.aux2 hk1 hp1 hn1 rest1).toFanWalk; rwa [hs2] at this
      constructor
      · intro l₁ l₂ _ h2
        subst h2
        rcases ht2 with ⟨hl2, _⟩ | ⟨_, _, hp2⟩
        · simp [hl2] at hk1
        · rcases hp2 with h | h <;> cases h
      · intro f hf hdf h1 h2
        subst h1 h2
        exact c.hs.fan_no_zero_cycle f .aux2 .aux1 A₁ cs cb₁ inFn₁ cs₁'
          hf hdf (by decide) (by decide) (by decide) hR1 hw1
    | aux1 _ hp2 _ _ => rw [hp1] at hp2; cases hp2
    | @aux2 m₂ _ _ _ suf₂ _ hk2 hp2 hn2 rest2 =>
      have hsuf : suf₁ = suf₂ := List.append_cancel_left hs2
      subst hsuf
      exact ih (RBSub.fan_aux2 hR1 hk1 hp1 hn1) (RBSub.fan_aux2 hR2 hk2 hp2 hn2) rest2 ht1
    | prin_false _ hp2 _ _ => rw [hp1] at hp2; cases hp2
    | prin_true _ hp2 _ _ => rw [hp1] at hp2; cases hp2
  | @prin_false m₁ e col₁ cs t₁ suf₁ cs₁' hk1 hp1 hc1 rest1 ih =>
    generalize hs2 : wlab ⟨e.node, .aux1⟩ ++ suf₁ = s2 at hf2
    cases hf2 with
    | nil =>
      exfalso
      rcases ht2 with ⟨hl2, _⟩ | ⟨_, _, hp2⟩
      · simp [hl2] at hk1
      · rw [hp1] at hp2; rcases hp2 with h | h <;> cases h
    | aux1 _ hp2 _ _ => rw [hp1] at hp2; cases hp2
    | aux2 _ hp2 _ _ => rw [hp1] at hp2; cases hp2
    | @prin_false m₂ _ col₂ cs₂_t _ suf₂ _ hk2 hp2 hc2 rest2 =>
      have hsuf : suf₁ = suf₂ := List.append_cancel_left hs2
      subst hsuf
      exact ih (RBSub.fan_prin_false hR1 hk1 hp1 hc1) (RBSub.fan_prin_false hR2 hk2 hp2 hc2) rest2 ht1
    | @prin_true m₂ _ col₂ cs₂_t _ suf₂ _ hk2 hp2 hc2 rest2 =>
      exfalso
      have hd : d e.node = false := by
        have hp := (RBReach.active_pol c.wf c.pol hR1).2
        unfold epPol at hp; rw [hk1, hp1] at hp
        cases h : d e.node
        · rfl
        · rw [h] at hp; simp at hp
      have he_eq : e = ⟨e.node, .prin⟩ := by obtain ⟨n, p⟩ := e; simp only at hp1; subst hp1; rfl
      subst hc1 hc2
      exact (c.hs.cofan_disjoint e.node A₁ cs cb₁ inFn₁ suf₁ t₁ cs₁'
        A₂ cs₂_t cb₂ inFn₂ suf₂ t₂ cs₂' hk1 hd (he_eq ▸ hR1) rest1.toFanWalk
        (he_eq ▸ hR2) rest2.toFanWalk hs2).2 ⟨ht1, ht2⟩
  | @prin_true m₁ e col₁ cs t₁ suf₁ cs₁' hk1 hp1 hc1 rest1 ih =>
    generalize hs2 : wlab ⟨e.node, .aux2⟩ ++ suf₁ = s2 at hf2
    cases hf2 with
    | nil =>
      exfalso
      rcases ht2 with ⟨hl2, _⟩ | ⟨_, _, hp2⟩
      · simp [hl2] at hk1
      · rw [hp1] at hp2; rcases hp2 with h | h <;> cases h
    | aux1 _ hp2 _ _ => rw [hp1] at hp2; cases hp2
    | aux2 _ hp2 _ _ => rw [hp1] at hp2; cases hp2
    | @prin_false m₂ _ col₂ cs₂_t _ suf₂ _ hk2 hp2 hc2 rest2 =>
      exfalso
      have hd : d e.node = false := by
        have hp := (RBReach.active_pol c.wf c.pol hR1).2
        unfold epPol at hp; rw [hk1, hp1] at hp
        cases h : d e.node
        · rfl
        · rw [h] at hp; simp at hp
      have he_eq : e = ⟨e.node, .prin⟩ := by obtain ⟨n, p⟩ := e; simp only at hp1; subst hp1; rfl
      subst hc1 hc2
      exact (c.hs.cofan_disjoint e.node A₂ cs₂_t cb₂ inFn₂ suf₂ t₂ cs₂'
        A₁ cs cb₁ inFn₁ suf₁ t₁ cs₁' hk1 hd (he_eq ▸ hR2) rest2.toFanWalk
        (he_eq ▸ hR1) rest1.toFanWalk hs2.symm).2 ⟨ht2, ht1⟩
    | @prin_true m₂ _ col₂ cs₂_t _ suf₂ _ hk2 hp2 hc2 rest2 =>
      have hsuf : suf₁ = suf₂ := List.append_cancel_left hs2
      subst hsuf
      exact ih (RBSub.fan_prin_true hR1 hk1 hp1 hc1) (RBSub.fan_prin_true hR2 hk2 hp2 hc2) rest2 ht1

theorem f_fn_lam (c : Ctx g K d dp ty color wlab u Done a l) :
    ∀ l₁ l₂ acc' cs₁' cb₁' cs₂' cb₂',
      (g.stepAppLam a l).kindOf l₁ = .lam → (g.stepAppLam a l).kindOf l₂ = .lam →
      RBReach (g.stepAppLam a l) color (wlabAL g d wlab c.α a l) ⟨l₁, .prin⟩ acc' cs₁' cb₁' true →
      RBReach (g.stepAppLam a l) color (wlabAL g d wlab c.α a l) ⟨l₂, .prin⟩ acc' cs₂' cb₂' true →
      l₁ = l₂ := by
  intro l₁ l₂ acc' cs₁' cb₁' cs₂' cb₂' hl1' hl2' hR1' hR2'
  obtain ⟨_, _, hk1⟩ := c.live (by rw [hl1']; decide)
  obtain ⟨_, _, hk2⟩ := c.live (by rw [hl2']; decide)
  have hl1 : g.kindOf l₁ = .lam := hk1.symm.trans hl1'
  have hl2 : g.kindOf l₂ = .lam := hk2.symm.trans hl2'
  have hm_over : Letter.mentions c.α (.over c.α) := by simp [Letter.mentions]
  have hm_under : Letter.mentions c.α (.under c.α) := by simp [Letter.mentions]
  cases fn_last_marker c hR1' with
  | none hnom1 hR1 _ =>
    cases fn_last_marker c hR2' with
    | none _ hR2 _ => exact c.hs.fn_lam_unique l₁ l₂ acc' _ _ _ _ hl1 hl2 hR1 hR2
    | over hacc2 _ _ _ _ =>
      exfalso; apply hnom1; rw [hacc2, labelMentions_append, labelMentions_append]
      exact Or.inl (Or.inr (Or.inl hm_over))
    | under hacc2 _ _ _ _ =>
      exfalso; apply hnom1; rw [hacc2, labelMentions_append, labelMentions_append]
      exact Or.inl (Or.inr (Or.inl hm_under))
  | @over p1 suf1 _ _ _ _ hacc1 hnom1 hR01 hwk1 _ =>
    cases fn_last_marker c hR2' with
    | none hnom2 _ _ =>
      exfalso; apply hnom2; rw [hacc1, labelMentions_append, labelMentions_append]
      exact Or.inl (Or.inr (Or.inl hm_over))
    | @over p2 suf2 _ _ _ _ hacc2 hnom2 hR02 hwk2 _ =>
      have heq : p1 ++ Letter.over c.α :: (wlab ⟨l, .aux2⟩ ++ suf1) =
          p2 ++ Letter.over c.α :: (wlab ⟨l, .aux2⟩ ++ suf2) := by
        simpa [List.append_assoc] using hacc1.symm.trans hacc2
      obtain ⟨_, hr⟩ := split_last_marker (Or.inl rfl) (Or.inl rfl) hnom1 hnom2 heq
      have hsuf := List.append_cancel_left hr
      subst hsuf
      obtain ⟨n1, hf1⟩ := FanWalk.toF hwk1
      obtain ⟨n2, hf2⟩ := FanWalk.toF hwk2
      exact (fw_same_start c hR01 hR02 hf1 hf2 (Or.inl ⟨hl1, rfl⟩) (Or.inl ⟨hl2, rfl⟩)).1 l₁ l₂ rfl rfl
    | @under p2 suf2 _ _ _ _ hacc2 hnom2 _ _ _ =>
      exfalso
      have heq : p1 ++ Letter.over c.α :: (wlab ⟨l, .aux2⟩ ++ suf1) =
          p2 ++ Letter.under c.α :: (wlab ⟨a, .aux2⟩ ++ suf2) := by
        simpa [List.append_assoc] using hacc1.symm.trans hacc2
      obtain ⟨hm, _⟩ := split_last_marker (Or.inl rfl) (Or.inr rfl) hnom1 hnom2 heq
      cases hm
  | @under p1 suf1 _ _ _ _ hacc1 hnom1 hR01 hwk1 _ =>
    cases fn_last_marker c hR2' with
    | none hnom2 _ _ =>
      exfalso; apply hnom2; rw [hacc1, labelMentions_append, labelMentions_append]
      exact Or.inl (Or.inr (Or.inl hm_under))
    | @over p2 suf2 _ _ _ _ hacc2 hnom2 _ _ _ =>
      exfalso
      have heq : p1 ++ Letter.under c.α :: (wlab ⟨a, .aux2⟩ ++ suf1) =
          p2 ++ Letter.over c.α :: (wlab ⟨l, .aux2⟩ ++ suf2) := by
        simpa [List.append_assoc] using hacc1.symm.trans hacc2
      obtain ⟨hm, _⟩ := split_last_marker (Or.inr rfl) (Or.inl rfl) hnom1 hnom2 heq
      cases hm
    | @under p2 suf2 _ _ _ _ hacc2 hnom2 hR02 hwk2 _ =>
      have heq : p1 ++ Letter.under c.α :: (wlab ⟨a, .aux2⟩ ++ suf1) =
          p2 ++ Letter.under c.α :: (wlab ⟨a, .aux2⟩ ++ suf2) := by
        simpa [List.append_assoc] using hacc1.symm.trans hacc2
      obtain ⟨_, hr⟩ := split_last_marker (Or.inr rfl) (Or.inr rfl) hnom1 hnom2 heq
      have hsuf := List.append_cancel_left hr
      subst hsuf
      obtain ⟨n1, hf1⟩ := FanWalk.toF hwk1
      obtain ⟨n2, hf2⟩ := FanWalk.toF hwk2
      exact (fw_same_start c hR01 hR02 hf1 hf2 (Or.inl ⟨hl1, rfl⟩) (Or.inl ⟨hl2, rfl⟩)).1 l₁ l₂ rfl rfl

theorem f_fn_fan (c : Ctx g K d dp ty color wlab u Done a l) :
    ∀ f acc' cs₁' cb₁' cs₂' cb₂',
      (g.stepAppLam a l).kindOf f = .fan → d f = true →
      RBReach (g.stepAppLam a l) color (wlabAL g d wlab c.α a l) ⟨f, .aux1⟩ acc' cs₁' cb₁' true →
      RBReach (g.stepAppLam a l) color (wlabAL g d wlab c.α a l) ⟨f, .aux2⟩ acc' cs₂' cb₂' true →
      False := by
  intro f acc' cs₁' cb₁' cs₂' cb₂' hf' hdf hR1' hR2'
  obtain ⟨_, _, hk⟩ := c.live (by rw [hf']; decide)
  have hf : g.kindOf f = .fan := hk.symm.trans hf'
  have hm_over : Letter.mentions c.α (.over c.α) := by simp [Letter.mentions]
  have hm_under : Letter.mentions c.α (.under c.α) := by simp [Letter.mentions]
  cases fn_last_marker c hR1' with
  | none hnom1 hR1 _ =>
    cases fn_last_marker c hR2' with
    | none _ hR2 _ => exact c.hs.fn_fan_disjoint f acc' _ _ _ _ hf hdf hR1 hR2
    | over hacc2 _ _ _ _ =>
      apply hnom1; rw [hacc2, labelMentions_append, labelMentions_append]
      exact Or.inl (Or.inr (Or.inl hm_over))
    | under hacc2 _ _ _ _ =>
      apply hnom1; rw [hacc2, labelMentions_append, labelMentions_append]
      exact Or.inl (Or.inr (Or.inl hm_under))
  | @over p1 suf1 _ _ _ _ hacc1 hnom1 hR01 hwk1 _ =>
    cases fn_last_marker c hR2' with
    | none hnom2 _ _ =>
      apply hnom2; rw [hacc1, labelMentions_append, labelMentions_append]
      exact Or.inl (Or.inr (Or.inl hm_over))
    | @over p2 suf2 _ _ _ _ hacc2 hnom2 hR02 hwk2 _ =>
      have heq : p1 ++ Letter.over c.α :: (wlab ⟨l, .aux2⟩ ++ suf1) =
          p2 ++ Letter.over c.α :: (wlab ⟨l, .aux2⟩ ++ suf2) := by
        simpa [List.append_assoc] using hacc1.symm.trans hacc2
      obtain ⟨_, hr⟩ := split_last_marker (Or.inl rfl) (Or.inl rfl) hnom1 hnom2 heq
      have hsuf := List.append_cancel_left hr
      subst hsuf
      obtain ⟨n1, hf1⟩ := FanWalk.toF hwk1
      obtain ⟨n2, hf2⟩ := FanWalk.toF hwk2
      exact (fw_same_start c hR01 hR02 hf1 hf2
        (Or.inr ⟨hf, hdf, Or.inl rfl⟩) (Or.inr ⟨hf, hdf, Or.inr rfl⟩)).2 f hf hdf rfl rfl
    | @under p2 suf2 _ _ _ _ hacc2 hnom2 _ _ _ =>
      have heq : p1 ++ Letter.over c.α :: (wlab ⟨l, .aux2⟩ ++ suf1) =
          p2 ++ Letter.under c.α :: (wlab ⟨a, .aux2⟩ ++ suf2) := by
        simpa [List.append_assoc] using hacc1.symm.trans hacc2
      obtain ⟨hm, _⟩ := split_last_marker (Or.inl rfl) (Or.inr rfl) hnom1 hnom2 heq
      cases hm
  | @under p1 suf1 _ _ _ _ hacc1 hnom1 hR01 hwk1 _ =>
    cases fn_last_marker c hR2' with
    | none hnom2 _ _ =>
      apply hnom2; rw [hacc1, labelMentions_append, labelMentions_append]
      exact Or.inl (Or.inr (Or.inl hm_under))
    | @over p2 suf2 _ _ _ _ hacc2 hnom2 _ _ _ =>
      have heq : p1 ++ Letter.under c.α :: (wlab ⟨a, .aux2⟩ ++ suf1) =
          p2 ++ Letter.over c.α :: (wlab ⟨l, .aux2⟩ ++ suf2) := by
        simpa [List.append_assoc] using hacc1.symm.trans hacc2
      obtain ⟨hm, _⟩ := split_last_marker (Or.inr rfl) (Or.inl rfl) hnom1 hnom2 heq
      cases hm
    | @under p2 suf2 _ _ _ _ hacc2 hnom2 hR02 hwk2 _ =>
      have heq : p1 ++ Letter.under c.α :: (wlab ⟨a, .aux2⟩ ++ suf1) =
          p2 ++ Letter.under c.α :: (wlab ⟨a, .aux2⟩ ++ suf2) := by
        simpa [List.append_assoc] using hacc1.symm.trans hacc2
      obtain ⟨_, hr⟩ := split_last_marker (Or.inr rfl) (Or.inr rfl) hnom1 hnom2 heq
      have hsuf := List.append_cancel_left hr
      subst hsuf
      obtain ⟨n1, hf1⟩ := FanWalk.toF hwk1
      obtain ⟨n2, hf2⟩ := FanWalk.toF hwk2
      exact (fw_same_start c hR01 hR02 hf1 hf2
        (Or.inr ⟨hf, hdf, Or.inl rfl⟩) (Or.inr ⟨hf, hdf, Or.inr rfl⟩)).2 f hf hdf rfl rfl

end Reverse

/-! ## Section 3: Forward Simulation & `EAL1State.stepAppLam` -/

section Forward

/-- Binder-environment entries for forward simulation of `stepAppLam a l`:
- `.keep`: surviving binder in both `cb` and `cb'`
- `.elim s`: eliminated `(l, cs_l)` binder in `cb` only, substituted by `s`
- `.skip`: extra binder present in `cb'` only (from `pref` when splicing depth-1 `a.aux2`) -/
inductive EnvEntry where
  | keep
  | elim (s : LTerm)
  | skip

def substVarE (kept : Nat) : List EnvEntry → Label → Nat → LTerm
  | [], lv, k => .var lv (kept + k)
  | .keep :: _, lv, 0 => .var lv kept
  | .elim s :: _, lv, 0 => (s.shift kept 0).addLabel lv
  | .keep :: rest, lv, k + 1 => substVarE (kept + 1) rest lv k
  | .elim _ :: rest, lv, k + 1 => substVarE kept rest lv k
  | .skip :: rest, lv, k => substVarE (kept + 1) rest lv k

def substEnvE (ρ : List EnvEntry) : LTerm → LTerm
  | .var lv k => substVarE 0 ρ lv k
  | .lam lv b => .lam lv (substEnvE (.keep :: ρ) b)
  | .app lv f a => .app lv (substEnvE ρ f) (substEnvE ρ a)

theorem substEnvE_replicate_keep (j : Nat) (t : LTerm) :
    substEnvE (List.replicate j .keep) t = t := by
  have hvar : ∀ (n j : Nat) (lv : Label) (k : Nat),
      substVarE n (List.replicate j .keep) lv k = .var lv (n + k) := by
    intro n j
    induction j generalizing n with
    | zero => intro lv k; rfl
    | succ j ih =>
      intro lv k; cases k with
      | zero => simp [List.replicate_succ, substVarE]
      | succ k' =>
        simp only [List.replicate_succ, substVarE, ih (n + 1) lv k']
        congr 1; omega
  induction t generalizing j with
  | var lv k => simpa [substEnvE] using hvar 0 j lv k
  | lam lv b ih =>
    simp only [substEnvE]
    congr 1
    simpa only [List.replicate_succ] using ih (j + 1)
  | app lv f a ihf iha => simp [substEnvE, ihf j, iha j]

theorem substEnvE_nil (t : LTerm) : substEnvE [] t = t :=
  substEnvE_replicate_keep 0 t

theorem substEnvE_addLabel (ρ : List EnvEntry) (α : Label) (t : LTerm) :
    substEnvE ρ (t.addLabel α) = (substEnvE ρ t).addLabel α := by
  cases t with
  | var lv k =>
    simp only [LTerm.addLabel, substEnvE]
    suffices ∀ (kept : Nat) (ρ : List EnvEntry) (k : Nat),
        substVarE kept ρ (α ++ lv) k = (substVarE kept ρ lv k).addLabel α from this 0 ρ k
    intro kept ρ
    induction ρ generalizing kept with
    | nil => intro k; rfl
    | cons hd tl ih =>
      cases hd with
      | keep =>
        intro k; cases k with
        | zero => rfl
        | succ k' => exact ih (kept + 1) k'
      | elim s =>
        intro k; cases k with
        | zero => simp [substVarE, LTerm.addLabel_addLabel]
        | succ k' => exact ih kept k'
      | skip => intro k; exact ih (kept + 1) k
  | lam lv b => rfl
  | app lv f a => rfl

theorem shift_shift_le {kept c d : Nat} (hle : c ≤ kept) (t : LTerm) :
    (t.shift kept 0).shift d c = t.shift (kept + d) 0 := by
  simp only [LTerm.shift, LTerm.rename_comp]
  congr 1
  funext k
  simp only [Function.comp_apply, Term.shiftRen, Nat.not_lt_zero, ↓reduceIte]
  have h : ¬ (k + kept < c) := by omega
  simp only [h, ↓reduceIte]
  omega

theorem substVarE_shift_le {kept c d : Nat} (hle : c ≤ kept) (ρ : List EnvEntry)
    (lv : Label) (k : Nat) :
    substVarE (kept + d) ρ lv k = (substVarE kept ρ lv k).shift d c := by
  induction ρ generalizing kept k with
  | nil =>
    simp only [substVarE, LTerm.shift, LTerm.rename, Term.shiftRen]
    have h : ¬ (kept + k < c) := by omega
    simp only [h, ↓reduceIte]; congr 1; omega
  | cons hd tl ih =>
    cases hd with
    | keep =>
      cases k with
      | zero =>
        simp only [substVarE, LTerm.shift, LTerm.rename, Term.shiftRen]
        have h : ¬ (kept < c) := by omega
        simp only [h, ↓reduceIte]
      | succ k' =>
        simp only [substVarE]
        rw [show kept + d + 1 = kept + 1 + d by omega]
        exact ih (by omega) k'
    | elim s =>
      cases k with
      | zero =>
        simp only [substVarE, LTerm.shift_addLabel]
        rw [shift_shift_le hle]
      | succ k' => exact ih hle k'
    | skip =>
      simp only [substVarE]
      rw [show kept + d + 1 = kept + 1 + d by omega]
      exact ih (by omega) k

theorem substVarE_shift_add (kept d : Nat) (ρ : List EnvEntry) (lv : Label) (k : Nat) :
    substVarE (kept + d) ρ lv k = (substVarE kept ρ lv k).shift d 0 :=
  substVarE_shift_le (Nat.zero_le kept) ρ lv k

theorem substVarE_replicate_keep (kept j : Nat) (ρ : List EnvEntry) (lv : Label) (k : Nat) :
    substVarE kept (List.replicate j .keep ++ ρ) lv k =
      if k < j then .var lv (kept + k) else substVarE (kept + j) ρ lv (k - j) := by
  induction j generalizing kept k with
  | zero => simp
  | succ j ih =>
    cases k with
    | zero => simp [List.replicate_succ, substVarE]
    | succ k' =>
      simp only [List.replicate_succ, List.cons_append, substVarE]
      rw [ih (kept + 1) k']
      by_cases h : k' < j
      · have h1 : k' + 1 < j + 1 := by omega
        simp only [h, h1, ↓reduceIte]; congr 1; omega
      · have h1 : ¬ (k' + 1 < j + 1) := by omega
        simp only [h, h1, ↓reduceIte, show kept + 1 + j = kept + (j + 1) by omega,
          show k' + 1 - (j + 1) = k' - j by omega]

theorem substVarE_replicate_skip (kept d : Nat) (ρ : List EnvEntry) (lv : Label) (k : Nat) :
    substVarE kept (List.replicate d .skip ++ ρ) lv k = substVarE (kept + d) ρ lv k := by
  induction d generalizing kept with
  | zero => simp
  | succ d ih =>
    simp only [List.replicate_succ, List.cons_append, substVarE]
    rw [ih (kept + 1), show kept + 1 + d = kept + (d + 1) by omega]

theorem substEnvE_skip_replicate (j d : Nat) (ρ : List EnvEntry) (t : LTerm) :
    substEnvE (List.replicate j .keep ++ List.replicate d .skip ++ ρ) t =
      (substEnvE (List.replicate j .keep ++ ρ) t).shift d j := by
  induction t generalizing j with
  | var lv k =>
    simp only [substEnvE]
    rw [List.append_assoc, substVarE_replicate_keep 0 j (List.replicate d EnvEntry.skip ++ ρ) lv k,
        substVarE_replicate_keep 0 j ρ lv k]
    by_cases hk : k < j
    · simp [hk, LTerm.shift, LTerm.rename, Term.shiftRen]
    · simp only [hk, ↓reduceIte, Nat.zero_add]
      rw [substVarE_replicate_skip j d ρ lv (k - j)]
      exact substVarE_shift_le (Nat.le_refl j) ρ lv (k - j)
  | lam lv b ih =>
    simp only [substEnvE, LTerm.shift, LTerm.rename]
    congr 1
    have h1 := ih (j + 1)
    simp only [List.replicate_succ, List.cons_append, LTerm.shift] at h1
    rw [h1]
    congr 1; funext k; cases k with
    | zero => simp [Term.liftRen, Term.shiftRen]
    | succ r =>
      simp only [Term.liftRen, Term.shiftRen]
      by_cases hr : r < j
      · simp [hr, show r + 1 < j + 1 by omega]
      · simp [hr, show ¬ (r + 1 < j + 1) by omega]; omega
  | app lv f a ihf iha =>
    simp only [substEnvE, LTerm.shift, LTerm.rename]
    exact congrArg₂ (LTerm.app lv) (ihf j) (iha j)

theorem substEnvE_skip_zero (d : Nat) (ρ : List EnvEntry) (t : LTerm) :
    substEnvE (List.replicate d .skip ++ ρ) t = (substEnvE ρ t).shift d 0 := by
  simpa using substEnvE_skip_replicate 0 d ρ t

theorem substEnvE_substLBeta_replicate (j : Nat) (ρ : List EnvEntry) (b arg : LTerm) :
    substEnvE (List.replicate j .keep ++ ρ) (b.substLBeta j (arg.shift j 0)) =
      substEnvE (List.replicate j .keep ++ .elim (substEnvE ρ arg) :: ρ) b := by
  induction b generalizing j with
  | var lv k =>
    simp only [LTerm.substLBeta]
    by_cases hlt : k < j
    · simp only [hlt, ↓reduceIte, substEnvE]
      rw [substVarE_replicate_keep 0 j ρ lv k,
          substVarE_replicate_keep 0 j (.elim (substEnvE ρ arg) :: ρ) lv k]
      simp [hlt]
    · by_cases heq : k = j
      · subst heq
        simp only [Nat.lt_irrefl, ↓reduceIte, substEnvE]
        rw [substEnvE_addLabel, substVarE_replicate_keep 0 k (.elim (substEnvE ρ arg) :: ρ) lv k]
        simp only [Nat.lt_irrefl, ↓reduceIte, Nat.zero_add, Nat.sub_self, substVarE]
        congr 1
        suffices ∀ (m : Nat) (t : LTerm),
            substEnvE (List.replicate (m + k) .keep ++ ρ) (t.shift k m) =
              (substEnvE (List.replicate m .keep ++ ρ) t).shift k m by
          simpa using this 0 arg
        intro m t
        induction t generalizing m with
        | var lv' r =>
          simp only [LTerm.shift, LTerm.rename, Term.shiftRen, substEnvE]
          rw [substVarE_replicate_keep 0 m ρ lv' r]
          by_cases hr : r < m
          · simp only [hr, ↓reduceIte, Nat.zero_add]
            rw [substVarE_replicate_keep 0 (m + k) ρ lv' r]
            simp [hr, show r < m + k by omega, LTerm.rename, Term.shiftRen]
          · simp only [hr, ↓reduceIte, Nat.zero_add]
            rw [substVarE_replicate_keep 0 (m + k) ρ lv' (r + k)]
            have h1 : ¬ (r + k < m + k) := by omega
            simp only [h1, ↓reduceIte, Nat.zero_add, show r + k - (m + k) = r - m by omega]
            exact substVarE_shift_le (Nat.le_refl m) ρ lv' (r - m)
        | lam lv' body ihb =>
          simp only [LTerm.shift, LTerm.rename, substEnvE]
          congr 1
          have h1 := ihb (m + 1)
          have hren : Term.liftRen (Term.shiftRen k m) = Term.shiftRen k (m + 1) := by
            funext r; cases r with
            | zero => simp [Term.liftRen, Term.shiftRen]
            | succ r' =>
              simp only [Term.liftRen, Term.shiftRen]
              by_cases hr : r' < m
              · simp [hr, show r' + 1 < m + 1 by omega]
              · simp [hr, show ¬ (r' + 1 < m + 1) by omega]; omega
          rw [hren]
          simpa only [LTerm.shift, show m + 1 + k = m + k + 1 by omega,
            List.replicate_succ, List.cons_append] using h1
        | app lv' f' a' ihf' iha' =>
          simp only [LTerm.shift, LTerm.rename, substEnvE]
          exact congrArg₂ (LTerm.app lv') (ihf' m) (iha' m)
      · have hgt : j < k := by omega
        simp only [hlt, heq, ↓reduceIte, substEnvE]
        rw [substVarE_replicate_keep 0 j ρ lv (k - 1),
            substVarE_replicate_keep 0 j (.elim (substEnvE ρ arg) :: ρ) lv k]
        have h1 : ¬ (k - 1 < j) := by omega
        simp only [h1, hlt, ↓reduceIte, Nat.zero_add]
        obtain ⟨r, hr⟩ : ∃ r, k - j = r + 1 := ⟨k - j - 1, by omega⟩
        rw [hr, show k - 1 - j = r by omega]
        rfl
  | lam lv body ih =>
    simp only [LTerm.substLBeta, substEnvE]
    congr 1
    have hsh : (arg.shift j 0).shift 1 0 = arg.shift (j + 1) 0 := by
      rw [shift_add_zero, Nat.add_comm]
    rw [hsh]
    simpa only [List.replicate_succ, List.cons_append] using ih (j + 1)
  | app lv f a ihf iha =>
    simp [LTerm.substLBeta, substEnvE, ihf j, iha j]

theorem substEnvE_substLBeta_zero (ρ : List EnvEntry) (b arg : LTerm) :
    substEnvE ρ (b.substLBeta 0 arg) = substEnvE (.elim (substEnvE ρ arg) :: ρ) b := by
  have h := substEnvE_substLBeta_replicate 0 ρ b arg
  simpa only [List.replicate_zero, List.nil_append, shift_zero] using h

variable {g : Net} {K : Nat} {d dp : NodeId → Bool} {ty : Endpoint → PortType}
  {color : NodeId → Nat} {wlab : Endpoint → Label} {u : LTerm} {Done : List Label}
  {a l : NodeId}

/-- In `g.stepAppLam a l`, a depth-0 `lam` `m` is acyclic (cannot reach `⟨m, .prin⟩` inside its body)
and therefore appears at most once in `cb'` of any `RBReach g'`. -/
theorem d0_lam_acyclic' (c : Ctx g K d dp ty color wlab u Done a l)
    {m : NodeId} (hm' : (g.stepAppLam a l).kindOf m = .lam) (hdm : dp m = false)
    {acc₀' cs₀' cb₀' inFn₀' acc' cs' cb' inFn'}
    (hRm' : RBReach (g.stepAppLam a l) color (wlabAL g d wlab c.α a l) ⟨m, .prin⟩ acc₀' cs₀' cb₀' inFn₀')
    (hsub' : RBSub (g.stepAppLam a l) color (wlabAL g d wlab c.α a l)
      ((g.stepAppLam a l).get ⟨m, .aux2⟩) (wlabAL g d wlab c.α a l ⟨m, .aux2⟩)
      cs₀' ((m, cs₀') :: cb₀') false ⟨m, .prin⟩ acc' cs' cb' inFn') : False := by
  obtain ⟨hm1, hm2, hkeq⟩ := c.live (by rw [hm']; decide)
  have hm : g.kindOf m = .lam := hkeq.symm.trans hm'
  have hactm : g.Active ⟨m, .aux2⟩ :=
    ⟨c.wf.active_of_kindOf_ne_dead (by rw [hm]; decide), by simp [hm, NodeKind.hasPort]⟩
  have hnegm : epPol g d ⟨m, .aux2⟩ = false := by simp [epPol, hm]
  have hR_body' := RBSub.lam_prin hRm' hm' rfl
  obtain ⟨hy'_act, hy'_pol⟩ := RBReach.active_pol c.wf' c.pol' hR_body'
  have hy_ne_lp : g.get ⟨m, .aux2⟩ ≠ ⟨l, .prin⟩ := fun h => by
    have := c.get_inj hactm (c.acta .prin) (h.trans c.pr.symm); simp at this
  cases hdpl : dp l with
  | true =>
    cases reach_rev c hRm' with
    | mode1 hfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hdpl] at hfl; cases hfl
    | @mode0 accm cbm inFnm _ _ hRm _ _ =>
      have hstep0 : RBSub g color wlab ⟨m, .prin⟩ accm cs₀' cbm inFnm
          (g.get ⟨m, .aux2⟩) (wlab ⟨m, .aux2⟩) cs₀' ((m, cs₀') :: cbm) false :=
        RBSub.lam_prin .refl hm rfl
      have hno_l : ∀ s, (l, s) ∈ (m, cs₀') :: cbm → (l, s) ∈ cbm := fun s hs => by
        rcases List.mem_cons.mp hs with heq | htl
        · exact absurd (Prod.mk.inj heq).1.symm hm2
        · exact htl
      have hbase := d1_lift_wire c hdpl hdm hRm hstep0 hno_l hy_ne_lp hactm hm1 hm2 hnegm .refl
      obtain ⟨acc, cb, inFn, _, _, hsub, _⟩ :=
        d1_lift_sub c hdpl hdm hRm hstep0 hno_l hy_ne_lp hy'_act hy'_pol hbase hsub'
      exact c.hs.d0_lam_acyclic hm hdm hRm hsub
  | false =>
    cases reach_rev c hRm' with
    | @mode0 accm cbm inFnm _ _ hRm _ _ =>
      have hRy := RBSub.lam_prin hRm hm rfl
      have hbase := d0_sub_wire_mode0 c hdpl hRy hactm hm1 hm2 hnegm
        (pre' := []) (cby' := (m, cs₀') :: cb₀') rfl .refl (fun _ h _ => Or.inl h)
      cases d0_mode0_sub_rev c hdpl hRy hy'_act hy'_pol hbase hsub' with
      | @sub0 acc cb inFn _ _ hsub _ =>
        exact c.hs.d0_lam_acyclic hm hdm hRm hsub
      | @sub1 acc_a cs_a cb_a inFn_a extra acc_l1 cb_l1 inFn_l1 q acc cb_in inFn _
          _ _ hRa hsub_l1 hsub_am _ =>
        -- Inside `m`'s body we reached `l.aux1`, and inside `a.aux2` we reached `m.prin`!
        -- Wait: `l.prin` is at `cb_a`, and `l.aux1` is inside `m`'s body (`hsub_l1`)!
        -- Let's check whether `l` was pushed BEFORE `m` or AFTER `m`:
        have hRl1 : RBReach g color wlab ⟨l, .aux1⟩ acc_l1 (extra ++ cs_a) cb_l1 inFn_l1 :=
          RBSub.trans hRy hsub_l1
        obtain ⟨_, acc_a2, cs_a2, cb_a2, inFn_a2, pre, hcs_l, hcb_l, _, hRa2⟩ := d0_laux1_info c hdpl hRl1
        have hmem_l : (l, cs_a2) ∈ cb_l1 := by rw [hcb_l]; simp
        -- Check `el_rel_suffix hsub_l1 l cs_a2 hmem_l`:
        rcases el_rel_suffix hsub_l1 l cs_a2 hmem_l with hmem_mc | ⟨_, _, _, _, _, hsub_mlp⟩
        · -- `(l, cs_a2) ∈ (m, cs₀') :: cbm`, so since `m ≠ l`, `(l, cs_a2) ∈ cbm`!
          have hmem_cbm : (l, cs_a2) ∈ cbm := by
            rcases List.mem_cons.mp hmem_mc with heq | htl
            · exact absurd (Prod.mk.inj heq).1.symm hm2
            · exact htl
          -- `l` was pushed BEFORE `m`, so `a.aux1` is before `m.prin`... wait:
          -- `hsub_am` goes from `g.get ⟨a, .aux2⟩` to `⟨m, .prin⟩`, and `m` has `RBReach` from `hRa -> app_arg -> hsub_am`!
          -- Wait: if `(l, cs_a2) ∈ cbm`, then `⟨m, .prin⟩` is inside `l`'s body!
          -- AND `⟨m, .prin⟩` is ALSO inside `a.aux2` (via `hsub_am`)!
          --Wait: `a.aux2` can't reach `l.prin` (`d0_arg_clean`), AND from `⟨m, .prin⟩` we can reach `⟨l, .aux1⟩` (`hsub_l1`)!
          -- Transport `hsub_l1` (balanced above `cs₀'` by `d0_balanced_lam` on `m`!) to `⟨m, .prin⟩` inside `a.aux2`!
          have hRm_arg : RBReach g color wlab ⟨m, .prin⟩ acc (q ++ cs_a) (cb_in ++ cb_a) inFn :=
            RBSub.trans hRa (RBSub.trans (RBSub.app_arg .refl c.ha rfl) hsub_am)
          have hR_mbody : RBReach g color wlab (g.get ⟨m, .aux2⟩) (wlab ⟨m, .aux2⟩) (q ++ cs_a)
              ((m, q ++ cs_a) :: (cb_in ++ cb_a)) false := RBSub.lam_prin hRm_arg hm rfl
          obtain ⟨u_mb, hrb_mb, _, _⟩ := LReadbackIn.occurs_of_rbSub hR_mbody c.hs.readback
          have hbal_m : ∀ e₁ a₁ cs₁ cb₁ i₁,
              RBSub g color wlab (g.get ⟨m, .aux2⟩) (wlab ⟨m, .aux2⟩) cs₀' ((m, cs₀') :: cbm) false e₁ a₁ cs₁ cb₁ i₁ →
              ∃ r, cs₁ = r ++ cs₀' :=
            fun e₁ a₁ cs₁ cb₁ i₁ hs => c.hs.d0_balanced_lam m accm cs₀' cbm inFnm e₁ a₁ cs₁ cb₁ i₁ hm hdm hRm hs
          obtain ⟨pfx_l, hpfx_l⟩ := hbal_m _ _ _ _ _ hsub_l1
          obtain ⟨_, _, _, _, _, hsub_t⟩ :=
            LReadbackIn.balanced_transport (hpfx_l ▸ hsub_l1) hbal_m hrb_mb
          -- Now `hsub_am -> lam_prin -> hsub_t` reaches `⟨l, .aux1⟩` inside `a.aux2`! Contradicts `d0_arg_clean`!
          have hreach_l1_in_arg := RBSub.trans hsub_am (RBSub.trans (RBSub.lam_prin .refl hm rfl) hsub_t)
          exact (d0_arg_clean c hdpl hRa hreach_l1_in_arg).2.2.1 rfl
        · -- `l.prin` was reached inside `m`'s body (`hsub_mlp`), so `a.aux1` was reached inside `m`'s body!
          obtain ⟨_, _, acc_a1, inFn_a1, hsub_ma⟩ := c.into_lprin hsub_mlp hy_ne_lp
          -- Transport `hsub_am` (balanced above `cs_a` by `d0_balanced_app` on `a`!) to `⟨a, .aux1⟩` inside `m`'s body!
          have hRa_in_m : RBReach g color wlab ⟨a, .aux1⟩ acc_a1 cs_a2 _ inFn_a1 :=
            RBSub.trans hRy hsub_ma
          have hR_arg_m : RBReach g color wlab (g.get ⟨a, .aux2⟩) (wlab ⟨a, .aux2⟩) cs_a2 _ false :=
            RBSub.app_arg hRa_in_m c.ha rfl
          obtain ⟨u_a, hrb_a, _, _⟩ := LReadbackIn.occurs_of_rbSub hR_arg_m c.hs.readback
          have hbal_a : ∀ e₁ a₁ cs₁ cb₁ i₁,
              RBSub g color wlab (g.get ⟨a, .aux2⟩) (wlab ⟨a, .aux2⟩) cs_a cb_a false e₁ a₁ cs₁ cb₁ i₁ →
              ∃ r, cs₁ = r ++ cs_a :=
            fun e₁ a₁ cs₁ cb₁ i₁ hs => c.hs.d0_balanced_app a acc_a cs_a cb_a inFn_a e₁ a₁ cs₁ cb₁ i₁ c.ha (c.samed.trans hdpl) hRa hs
          obtain ⟨_, _, _, _, _, hsub_t⟩ :=
            LReadbackIn.balanced_transport hsub_am hbal_a hrb_a
          have hcycle := RBSub.trans hsub_ma (RBSub.trans (RBSub.app_arg .refl c.ha rfl) hsub_t)
          exact c.hs.d0_lam_acyclic hm hdm hRm hcycle
    | @mode1 acc_a cs_a cb_a inFn_a extra _ _ _ _ q₀ accm cb_in _ inFnm
        _ _ _ hcs₀' _ hRa _ _ _ _ hsub_am _ _ _ _ =>
      have hstep_m := RBSub.lam_prin hsub_am hm rfl
      obtain ⟨_, _, hget, _⟩ := d0_arg_wire_untouched c hdpl hRa hactm hm1 hm2 hnegm hstep_m
      rw [hget] at hsub' hy'_act hy'_pol
      obtain ⟨_, _, _, _, _, _, _, hsub_m, _⟩ :=
        d0_arg_sub_rev c hdpl hRa hstep_m hy'_act hy'_pol (hcs₀' ▸ hsub')
      have hRm : RBReach g color wlab ⟨m, .prin⟩ accm (q₀ ++ cs_a) (cb_in ++ cb_a) inFnm :=
        RBSub.trans hRa (RBSub.trans (RBSub.app_arg .refl c.ha rfl) hsub_am)
      exact c.hs.d0_lam_acyclic hm hdm hRm hsub_m

/-- In `g.stepAppLam a l`, a depth-0 `lam` `m` appears at most once in `cb'` of any `RBReach g'`. -/
theorem d0_lam_cb'_unique (c : Ctx g K d dp ty color wlab u Done a l)
    {m : NodeId} (hm' : (g.stepAppLam a l).kindOf m = .lam) (hdm : dp m = false)
    {e' acc' cs' cb' inFn'}
    (hR' : RBReach (g.stepAppLam a l) color (wlabAL g d wlab c.α a l) e' acc' cs' cb' inFn')
    {pre mid suf : List (NodeId × List (Nat × Bool))} {s₁ s₂}
    (hcb : cb' = pre ++ (m, s₁) :: mid ++ (m, s₂) :: suf) : False := by
  have hnot_at_prin : ∀ {acc₁ cs₁ cb₁ inFn₁},
      RBReach (g.stepAppLam a l) color (wlabAL g d wlab c.α a l) ⟨m, .prin⟩ acc₁ cs₁ cb₁ inFn₁ →
      m ∉ cb₁.map Prod.fst := by
    intro acc₁ cs₁ cb₁ inFn₁ hRp hmem
    obtain ⟨⟨n, st⟩, hst, hnf⟩ := List.mem_map.mp hmem
    simp only at hnf; subst n
    obtain ⟨_, _, acc0, cb0, inFn0, _, hRm0, hsub0⟩ := el_global_suffix hRp m st hst
    exact d0_lam_acyclic' c hm' hdm hRm0 hsub0
  have hcount : ∀ {e₁ acc₁ cs₁ cb₁ inFn₁},
      RBReach (g.stepAppLam a l) color (wlabAL g d wlab c.α a l) e₁ acc₁ cs₁ cb₁ inFn₁ →
      ∀ {p₁ p₂ p₃ s₁ s₂}, cb₁ = p₁ ++ (m, s₁) :: p₂ ++ (m, s₂) :: p₃ → False := by
    intro e₁ acc₁ cs₁ cb₁ inFn₁ hR₁
    induction hR₁ with
    | refl => intro p₁ p₂ p₃ s₁ s₂ h; cases p₁ <;> simp at h
    | @lam_prin e_p acc_p cs_p cb_p inFn_p hprev hk_p hp_p ih =>
      intro p₁ p₂ p₃ s₁ s₂ h
      cases p₁ with
      | nil =>
        simp only [List.nil_append] at h
        obtain ⟨hpair, htail⟩ := List.cons.inj h
        have hm_eq : e_p.node = m := (Prod.mk.inj hpair).1
        have hep : e_p = ⟨m, .prin⟩ := by
          obtain ⟨n, p⟩ := e_p; simp only at hm_eq hp_p; rw [hm_eq, hp_p]
        exact hnot_at_prin (hep ▸ hprev) (by rw [htail]; simp)
      | cons hd tl =>
        simp only [List.cons_append, List.cons.injEq] at h
        exact ih h.2
    | app_fn _ _ _ ih => exact ih
    | app_arg _ _ _ ih => exact ih
    | fan_aux1 _ _ _ _ ih => exact ih
    | fan_aux2 _ _ _ _ ih => exact ih
    | fan_prin_false _ _ _ _ ih => exact ih
    | fan_prin_true _ _ _ _ ih => exact ih
  exact hcount hR' hcb

/-- Helper: if `(m, bs)` is in `binders` at index `i` and `binders.Nodup`, then `lookupBinder`
finds index `i`! -/
theorem lookupBinder_of_exact_nodup {m : NodeId} {bs : List Bool}
    {pre suf : List (NodeId × List Bool)}
    (hnd : (pre ++ (m, bs) :: suf).Nodup) :
    lookupBinder m bs (pre ++ (m, bs) :: suf) 0 = some pre.length := by
  suffices ∀ (k : Nat) (pre : List (NodeId × List Bool)),
      (pre ++ (m, bs) :: suf).Nodup →
      lookupBinderExact m bs (pre ++ (m, bs) :: suf) k = some (k + pre.length) by
    unfold lookupBinder; rw [this 0 pre hnd]; simp
  intro k pre
  induction pre generalizing k with
  | nil => intro _; simp [lookupBinderExact]
  | cons hd tl ih =>
    intro hnd'
    obtain ⟨m', bs'⟩ := hd
    simp only [List.cons_append, List.nodup_cons] at hnd'
    have hne : (m' == m && bs' == bs) = false := by
      cases h : (m' == m && bs' == bs)
      · rfl
      · exfalso
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact hnd'.1 (by simp)
    simp only [List.cons_append, lookupBinderExact, hne, Bool.false_eq_true, ↓reduceIte]
    rw [ih (k + 1) hnd'.2]
    simp only [List.length_cons, Option.some.injEq]; omega

/-- Helper: if `(m, bs_m)` is the UNIQUE entry with key `m` in `pre ++ (m, bs_m) :: suf` and
`bs_m.isSuffixOf bs = true`, then `lookupBinder` returns `some pre.length`! -/
theorem lookupBinder_of_unique_key {m : NodeId} {bs bs_m : List Bool}
    {pre suf : List (NodeId × List Bool)}
    (hnot_pre : m ∉ pre.map Prod.fst)
    (hnot_suf : m ∉ suf.map Prod.fst)
    (hsuf : bs_m.isSuffixOf bs = true) :
    lookupBinder m bs (pre ++ (m, bs_m) :: suf) 0 = some pre.length := by
  have hex_pre : ∀ (k : Nat) (xs ys : List (NodeId × List Bool)),
      m ∉ xs.map Prod.fst →
      lookupBinderExact m bs (xs ++ ys) k = lookupBinderExact m bs ys (k + xs.length) := by
    intro k xs ys; induction xs generalizing k with
    | nil => intro _; simp
    | cons hd tl ih =>
      obtain ⟨m', t⟩ := hd
      intro hnot
      simp only [List.map_cons, List.mem_cons, not_or] at hnot
      simp only [List.cons_append, lookupBinderExact]
      have hf : (m' == m && t == bs) = false := by simp [Ne.symm hnot.1]
      simp only [hf, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      rw [ih (k + 1) hnot.2, show k + 1 + tl.length = k + (tl.length + 1) by omega]
  have hsuf_pre : ∀ (k : Nat) (xs ys : List (NodeId × List Bool)),
      m ∉ xs.map Prod.fst →
      lookupBinderSuffix m bs (xs ++ ys) k = lookupBinderSuffix m bs ys (k + xs.length) := by
    intro k xs ys; induction xs generalizing k with
    | nil => intro _; simp
    | cons hd tl ih =>
      obtain ⟨m', t⟩ := hd
      intro hnot
      simp only [List.map_cons, List.mem_cons, not_or] at hnot
      simp only [List.cons_append, lookupBinderSuffix]
      have hf : (m' == m && t.isSuffixOf bs) = false := by simp [Ne.symm hnot.1]
      simp only [hf, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      rw [ih (k + 1) hnot.2, show k + 1 + tl.length = k + (tl.length + 1) by omega]
  have hex_none : ∀ (k : Nat) (ys : List (NodeId × List Bool)),
      m ∉ ys.map Prod.fst → lookupBinderExact m bs ys k = none := by
    intro k ys; induction ys generalizing k with
    | nil => intro _; rfl
    | cons hd tl ih =>
      obtain ⟨m', t⟩ := hd
      intro hnot
      simp only [List.map_cons, List.mem_cons, not_or] at hnot
      simp only [lookupBinderExact]
      have hf : (m' == m && t == bs) = false := by simp [Ne.symm hnot.1]
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      exact ih (k + 1) hnot.2
  unfold lookupBinder
  rw [hex_pre 0 pre _ hnot_pre, Nat.zero_add]
  simp only [lookupBinderExact, beq_self_eq_true, Bool.true_and]
  cases h : (bs_m == bs) with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, hex_none _ suf hnot_suf]
    rw [hsuf_pre 0 pre _ hnot_pre, Nat.zero_add]
    simp [lookupBinderSuffix, hsuf]

/-- Helper: if `lookupBinder m bs binders 0 = some idx`, then `binders` splits at index `idx`
as `pre ++ (m, bs_m) :: suf` with `pre.length = idx` and `bs_m.isSuffixOf bs = true`. -/
theorem lookupBinder_split {m : NodeId} {bs : List Bool} {binders : List (NodeId × List Bool)}
    {idx : Nat} (h : lookupBinder m bs binders 0 = some idx) :
    ∃ pre bs_m suf, binders = pre ++ (m, bs_m) :: suf ∧ pre.length = idx ∧
      bs_m.isSuffixOf bs = true := by
  have hex : ∀ {xs : List (NodeId × List Bool)} {k r : Nat},
      lookupBinderExact m bs xs k = some r →
      ∃ pre suf, xs = pre ++ (m, bs) :: suf ∧ k + pre.length = r := by
    intro xs; induction xs with
    | nil => intro k r h; simp [lookupBinderExact] at h
    | cons hd tl ih =>
      intro k r h
      obtain ⟨m', t⟩ := hd
      simp only [lookupBinderExact] at h
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        exact ⟨[], tl, rfl, by simp⟩
      · obtain ⟨pre, suf, hxs, hlen⟩ := ih h
        exact ⟨(m', t) :: pre, suf, by rw [hxs]; rfl, by simp; omega⟩
  have hsuf : ∀ {xs : List (NodeId × List Bool)} {k r : Nat},
      lookupBinderSuffix m bs xs k = some r →
      ∃ pre bs_m suf, xs = pre ++ (m, bs_m) :: suf ∧ k + pre.length = r ∧
        bs_m.isSuffixOf bs = true := by
    intro xs; induction xs with
    | nil => intro k r h; simp [lookupBinderSuffix] at h
    | cons hd tl ih =>
      intro k r h
      obtain ⟨m', t⟩ := hd
      simp only [lookupBinderSuffix] at h
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨rfl, hs⟩ := hc
        exact ⟨[], t, tl, rfl, by simp, hs⟩
      · obtain ⟨pre, bs_m, suf, hxs, hlen, hs⟩ := ih h
        exact ⟨(m', t) :: pre, bs_m, suf, by rw [hxs]; rfl, by simp; omega, hs⟩
  unfold lookupBinder at h
  cases he : lookupBinderExact m bs binders 0 with
  | some r =>
    rw [he] at h; simp only [Option.some.injEq] at h; subst h
    obtain ⟨pre, suf, hxs, hlen⟩ := hex he
    exact ⟨pre, bs, suf, hxs, by simpa using hlen, by simp [List.isSuffixOf]⟩
  | none =>
    rw [he] at h
    obtain ⟨pre, bs_m, suf, hxs, hlen, hs⟩ := hsuf h
    exact ⟨pre, bs_m, suf, hxs, by simpa using hlen, hs⟩

/-- An external `@` node (`ap ≠ a`) never reads back a redex of label `c.α`! -/
theorem app_ext_fn_ne_redex (c : Ctx g K d dp ty color wlab u Done a l)
    {ap : NodeId} (hap : g.kindOf ap = .app) (hne : ap ≠ a)
    {acc cs cb inFn fn}
    (hR : RBReach g color wlab ⟨ap, .aux1⟩ acc cs cb inFn)
    (hfn : LReadbackIn g color wlab (g.get ⟨ap, .prin⟩) (wlab ⟨ap, .prin⟩) cs (eraseBinders cb) fn) :
    ∀ b, fn ≠ .lam c.α b := by
  intro b hfeq
  subst hfeq
  -- Trace down `hfn` (only fan steps can preserve `.lam c.α b`) until `lam_prin` at some `⟨m, .prin⟩`!
  have hreach_m : ∀ {e A st bs} (h : LReadbackIn g color wlab e A st bs (.lam c.α b))
      {cb_cur} (hR_e : RBReach g color wlab e A st cb_cur true),
      ∃ m cs_m cb_m, g.kindOf m = .lam ∧ RBReach g color wlab ⟨m, .prin⟩ c.α cs_m cb_m true ∧
        RBSub g color wlab e A st cb_cur true ⟨m, .prin⟩ c.α cs_m cb_m true := by
    intro e A st bs h
    generalize ht : LTerm.lam c.α b = t at h
    induction h with
    | @lam_prin e' A' st' bs' b' hk hp _ _ =>
      cases ht
      intro cb_cur hR_e
      have he' : e' = ⟨e'.node, .prin⟩ := by obtain ⟨n, p⟩ := e'; simp only at hp; subst hp; rfl
      exact ⟨e'.node, st', cb_cur, hk, he' ▸ hR_e, he' ▸ .refl⟩
    | lam_var => cases ht
    | app => cases ht
    | fan_aux1 hk hp hn _ ih =>
      intro cb_cur hR_e
      obtain ⟨m, cs_m, cb_m, hkm, hRm, hsub⟩ := ih ht (RBSub.fan_aux1 hR_e hk hp hn)
      exact ⟨m, cs_m, cb_m, hkm, hRm, RBSub.trans (RBSub.fan_aux1 .refl hk hp hn) hsub⟩
    | fan_aux2 hk hp hn _ ih =>
      intro cb_cur hR_e
      obtain ⟨m, cs_m, cb_m, hkm, hRm, hsub⟩ := ih ht (RBSub.fan_aux2 hR_e hk hp hn)
      exact ⟨m, cs_m, cb_m, hkm, hRm, RBSub.trans (RBSub.fan_aux2 .refl hk hp hn) hsub⟩
    | fan_prin_false hk hp hc _ ih =>
      intro cb_cur hR_e
      obtain ⟨m, cs_m, cb_m, hkm, hRm, hsub⟩ := ih ht (RBSub.fan_prin_false hR_e hk hp hc)
      exact ⟨m, cs_m, cb_m, hkm, hRm, RBSub.trans (RBSub.fan_prin_false .refl hk hp hc) hsub⟩
    | fan_prin_true hk hp hc _ ih =>
      intro cb_cur hR_e
      obtain ⟨m, cs_m, cb_m, hkm, hRm, hsub⟩ := ih ht (RBSub.fan_prin_true hR_e hk hp hc)
      exact ⟨m, cs_m, cb_m, hkm, hRm, RBSub.trans (RBSub.fan_prin_true .refl hk hp hc) hsub⟩
  obtain ⟨cs_l, cb_l, hRl⟩ := c.hReach_l
  have hact_ap : g.Active ⟨ap, .prin⟩ :=
    ⟨c.wf.active_of_kindOf_ne_dead (by rw [hap]; decide), by simp [hap, NodeKind.hasPort]⟩
  have hstart_ne : g.get ⟨ap, .prin⟩ ≠ ⟨l, .prin⟩ := fun h =>
    hne (congrArg Endpoint.node (c.get_inj hact_ap (c.acta .prin) (h.trans c.pr.symm)))
  have hR_fn : RBReach g color wlab (g.get ⟨ap, .prin⟩) (wlab ⟨ap, .prin⟩) cs cb true :=
    RBSub.app_fn hR hap rfl
  have hno_l : ∀ {e A st bs} (h : LReadbackIn g color wlab e A st bs (.lam c.α b)),
      e ≠ ⟨l, .prin⟩ → (∀ {cb_cur}, RBReach g color wlab e A st cb_cur true → False) := by
    intro e A st bs h
    generalize ht : LTerm.lam c.α b = t at h
    induction h with
    | @lam_prin e' A' st' bs' b' hk hp _ _ =>
      cases ht
      intro hne' cb_cur hR_e
      have he' : e' = ⟨e'.node, .prin⟩ := by obtain ⟨n, p⟩ := e'; simp only at hp; subst hp; rfl
      have hml' := c.hs.fn_lam_unique e'.node l c.α st' cb_cur cs_l cb_l hk c.hl (he' ▸ hR_e) hRl
      exact hne' (by rw [he', hml'])
    | lam_var => cases ht
    | app => cases ht
    | @fan_aux1 e' A' st' bs' _ hk hp hn _ ih =>
      intro _ cb_cur hR_e
      have hact_f : g.Active ⟨e'.node, .prin⟩ :=
        ⟨(RBReach.active_pol c.wf c.pol hR_e).1.1, by simp [hk, NodeKind.hasPort]⟩
      have hne_next : g.get ⟨e'.node, .prin⟩ ≠ ⟨l, .prin⟩ := fun h => by
        have := c.get_inj hact_f (c.acta .prin) (h.trans c.pr.symm)
        have hnd : e'.node = a := congrArg Endpoint.node this
        rw [hnd, c.ha] at hk; cases hk
      exact ih ht hne_next (RBSub.fan_aux1 hR_e hk hp hn)
    | @fan_aux2 e' A' st' bs' _ hk hp hn _ ih =>
      intro _ cb_cur hR_e
      have hact_f : g.Active ⟨e'.node, .prin⟩ :=
        ⟨(RBReach.active_pol c.wf c.pol hR_e).1.1, by simp [hk, NodeKind.hasPort]⟩
      have hne_next : g.get ⟨e'.node, .prin⟩ ≠ ⟨l, .prin⟩ := fun h => by
        have := c.get_inj hact_f (c.acta .prin) (h.trans c.pr.symm)
        have hnd : e'.node = a := congrArg Endpoint.node this
        rw [hnd, c.ha] at hk; cases hk
      exact ih ht hne_next (RBSub.fan_aux2 hR_e hk hp hn)
    | @fan_prin_false e' A' col st' bs' _ hk hp hc _ ih =>
      intro _ cb_cur hR_e
      have hact_f : g.Active ⟨e'.node, .aux1⟩ :=
        ⟨(RBReach.active_pol c.wf c.pol hR_e).1.1, by simp [hk, NodeKind.hasPort]⟩
      have hne_next : g.get ⟨e'.node, .aux1⟩ ≠ ⟨l, .prin⟩ := fun h => by
        have := c.get_inj hact_f (c.acta .prin) (h.trans c.pr.symm); simp at this
      exact ih ht hne_next (RBSub.fan_prin_false hR_e hk hp hc)
    | @fan_prin_true e' A' col st' bs' _ hk hp hc _ ih =>
      intro _ cb_cur hR_e
      have hact_f : g.Active ⟨e'.node, .aux2⟩ :=
        ⟨(RBReach.active_pol c.wf c.pol hR_e).1.1, by simp [hk, NodeKind.hasPort]⟩
      have hne_next : g.get ⟨e'.node, .aux2⟩ ≠ ⟨l, .prin⟩ := fun h => by
        have := c.get_inj hact_f (c.acta .prin) (h.trans c.pr.symm); simp at this
      exact ih ht hne_next (RBSub.fan_prin_true hR_e hk hp hc)
  exact hno_l hfn hstart_ne hR_fn

/-- For depth-0 `l`, inside `a`'s argument `g.get ⟨a, .aux2⟩`, `lFullStep c.α` is the identity AND
every `LReadbackIn g` derivation is literally an `LReadbackIn (g.stepAppLam a l)` derivation! -/
theorem d0_arg_lFullStep_and_rb (c : Ctx g K d dp ty color wlab u Done a l) (hdpl : dp l = false)
    {acc_a cs_a cb_a inFn_a}
    (hRa : RBReach g color wlab ⟨a, .aux1⟩ acc_a cs_a cb_a inFn_a)
    {e acc cs cb inFn t}
    (hsub : RBSub g color wlab (g.get ⟨a, .aux2⟩) (wlab ⟨a, .aux2⟩) cs_a cb_a false e acc cs cb inFn)
    (h : LReadbackIn g color wlab e acc cs (eraseBinders cb) t) :
    LTerm.lFullStep c.α t = t ∧
    LReadbackIn (g.stepAppLam a l) color (wlabAL g d wlab c.α a l) e acc cs (eraseBinders cb) t := by
  generalize hbs : eraseBinders cb = bs at h
  induction h generalizing cb inFn with
  | @lam_prin e' acc' cs' bs' body hk hp hrec ih =>
    subst hbs
    have hR_e : RBReach g color wlab e' acc' cs' cb inFn :=
      RBSub.trans hRa (RBSub.trans (RBSub.app_arg .refl c.ha rfl) hsub)
    have hact := (RBReach.active_pol c.wf c.pol hR_e).1
    have hcl := d0_arg_clean c hdpl hRa hsub
    have he1 : e'.node ≠ a := fun h => by rw [h, c.ha] at hk; cases hk
    have he2 : e'.node ≠ l := fun h => hcl.2.1 (by obtain ⟨n, p⟩ := e'; simp only at h hp; subst h hp; rfl)
    have hk' : (g.stepAppLam a l).kindOf e'.node = .lam := by rw [c.kind' he1 he2]; exact hk
    have hxa : g.Active ⟨e'.node, .aux2⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e'.node, .aux2⟩ = false := by simp [epPol, hk]
    have hstep := RBSub.lam_prin hsub hk hp
    obtain ⟨_, _, hget, hw⟩ := d0_arg_wire_untouched c hdpl hRa hxa he1 he2 hneg hstep
    obtain ⟨hlf, hrb'⟩ := ih hstep rfl
    refine ⟨by simp [LTerm.lFullStep, hlf], ?_⟩
    exact .lam_prin hk' hp (by rw [hget, hw]; exact hrb')
  | @lam_var e' acc' cs' bs' idx hk hp hlu =>
    subst hbs
    have hcl := d0_arg_clean c hdpl hRa hsub
    have he1 : e'.node ≠ a := fun h => by rw [h, c.ha] at hk; cases hk
    have he2 : e'.node ≠ l := fun h => hcl.2.2.1 (by obtain ⟨n, p⟩ := e'; simp only at h hp; subst h hp; rfl)
    have hk' : (g.stepAppLam a l).kindOf e'.node = .lam := by rw [c.kind' he1 he2]; exact hk
    exact ⟨rfl, .lam_var hk' hp hlu⟩
  | @app e' acc' cs' bs' fn ar hk hp hfn har ihf iha =>
    subst hbs
    have hR_e : RBReach g color wlab e' acc' cs' cb inFn :=
      RBSub.trans hRa (RBSub.trans (RBSub.app_arg .refl c.ha rfl) hsub)
    have hact := (RBReach.active_pol c.wf c.pol hR_e).1
    have hcl := d0_arg_clean c hdpl hRa hsub
    have he1 : e'.node ≠ a := fun h => hcl.1 (by obtain ⟨n, p⟩ := e'; simp only at h hp; subst h hp; rfl)
    have he2 : e'.node ≠ l := fun h => by rw [h, c.hl] at hk; cases hk
    have hk' : (g.stepAppLam a l).kindOf e'.node = .app := by rw [c.kind' he1 he2]; exact hk
    have hxp : g.Active ⟨e'.node, .prin⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hxa : g.Active ⟨e'.node, .aux2⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hstep_f := RBSub.app_fn hsub hk hp
    have hstep_a := RBSub.app_arg hsub hk hp
    obtain ⟨_, _, hget_f, hw_f⟩ := d0_arg_wire_untouched c hdpl hRa hxp he1 he2 (by simp [epPol, hk]) hstep_f
    obtain ⟨_, _, hget_a, hw_a⟩ := d0_arg_wire_untouched c hdpl hRa hxa he1 he2 (by simp [epPol, hk]) hstep_a
    obtain ⟨hlf_f, hrb_f'⟩ := ihf hstep_f rfl
    obtain ⟨hlf_a, hrb_a'⟩ := iha hstep_a rfl
    have he' : e' = ⟨e'.node, .aux1⟩ := by obtain ⟨n, p⟩ := e'; simp only at hp; subst hp; rfl
    have hne_red := app_ext_fn_ne_redex c hk he1 (he' ▸ hR_e) hfn
    have hlf : LTerm.lFullStep c.α (.app acc' fn ar) = .app acc' fn ar := by
      cases fn with
      | var _ _ => simp [LTerm.lFullStep, hlf_a]
      | app _ _ _ => simp [LTerm.lFullStep, hlf_f, hlf_a]
      | lam lv b =>
        have hne_lv : lv ≠ c.α := fun h => hne_red b (by rw [h])
        simp only [LTerm.lFullStep, hne_lv, ↓reduceIte]
        simp only [LTerm.lFullStep, LTerm.lam.injEq, true_and] at hlf_f
        rw [hlf_f, hlf_a]
    exact ⟨hlf, .app hk' hp (by rw [hget_f, hw_f]; exact hrb_f') (by rw [hget_a, hw_a]; exact hrb_a')⟩
  | @fan_aux1 e' acc' cs' bs' t' hk hp hn hrec ih =>
    subst hbs
    have hR_e : RBReach g color wlab e' acc' cs' cb inFn :=
      RBSub.trans hRa (RBSub.trans (RBSub.app_arg .refl c.ha rfl) hsub)
    obtain ⟨hact, hpol⟩ := RBReach.active_pol c.wf c.pol hR_e
    have he1 : e'.node ≠ a := fun h => by rw [h, c.ha] at hk; cases hk
    have he2 : e'.node ≠ l := fun h => by rw [h, c.hl] at hk; cases hk
    have hk' : (g.stepAppLam a l).kindOf e'.node = .fan := by rw [c.kind' he1 he2]; exact hk
    have hd : d e'.node = true := by unfold epPol at hpol; rw [hk, hp] at hpol; exact hpol
    have hxp : g.Active ⟨e'.node, .prin⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hstep := RBSub.fan_aux1 hsub hk hp hn
    obtain ⟨_, _, hget, hw⟩ := d0_arg_wire_untouched c hdpl hRa hxp he1 he2 (by simp [epPol, hk, hd]) hstep
    obtain ⟨hlf, hrb'⟩ := ih hstep rfl
    exact ⟨hlf, .fan_aux1 hk' hp hn (by rw [hget, hw]; exact hrb')⟩
  | @fan_aux2 e' acc' cs' bs' t' hk hp hn hrec ih =>
    subst hbs
    have hR_e : RBReach g color wlab e' acc' cs' cb inFn :=
      RBSub.trans hRa (RBSub.trans (RBSub.app_arg .refl c.ha rfl) hsub)
    obtain ⟨hact, hpol⟩ := RBReach.active_pol c.wf c.pol hR_e
    have he1 : e'.node ≠ a := fun h => by rw [h, c.ha] at hk; cases hk
    have he2 : e'.node ≠ l := fun h => by rw [h, c.hl] at hk; cases hk
    have hk' : (g.stepAppLam a l).kindOf e'.node = .fan := by rw [c.kind' he1 he2]; exact hk
    have hd : d e'.node = true := by unfold epPol at hpol; rw [hk, hp] at hpol; exact hpol
    have hxp : g.Active ⟨e'.node, .prin⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hstep := RBSub.fan_aux2 hsub hk hp hn
    obtain ⟨_, _, hget, hw⟩ := d0_arg_wire_untouched c hdpl hRa hxp he1 he2 (by simp [epPol, hk, hd]) hstep
    obtain ⟨hlf, hrb'⟩ := ih hstep rfl
    exact ⟨hlf, .fan_aux2 hk' hp hn (by rw [hget, hw]; exact hrb')⟩
  | @fan_prin_false e' acc' col cs' bs' t' hk hp hc hrec ih =>
    subst hbs
    have hR_e : RBReach g color wlab e' acc' ((col, false) :: cs') cb inFn :=
      RBSub.trans hRa (RBSub.trans (RBSub.app_arg .refl c.ha rfl) hsub)
    obtain ⟨hact, hpol⟩ := RBReach.active_pol c.wf c.pol hR_e
    have he1 : e'.node ≠ a := fun h => by rw [h, c.ha] at hk; cases hk
    have he2 : e'.node ≠ l := fun h => by rw [h, c.hl] at hk; cases hk
    have hk' : (g.stepAppLam a l).kindOf e'.node = .fan := by rw [c.kind' he1 he2]; exact hk
    have hd : d e'.node = false := by
      unfold epPol at hpol; rw [hk, hp] at hpol
      revert hpol; cases d e'.node <;> simp
    have hxa : g.Active ⟨e'.node, .aux1⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hstep := RBSub.fan_prin_false hsub hk hp hc
    obtain ⟨_, _, hget, hw⟩ := d0_arg_wire_untouched c hdpl hRa hxa he1 he2 (by simp [epPol, hk, hd]) hstep
    obtain ⟨hlf, hrb'⟩ := ih hstep rfl
    exact ⟨hlf, .fan_prin_false hk' hp hc (by rw [hget, hw]; exact hrb')⟩
  | @fan_prin_true e' acc' col cs' bs' t' hk hp hc hrec ih =>
    subst hbs
    have hR_e : RBReach g color wlab e' acc' ((col, true) :: cs') cb inFn :=
      RBSub.trans hRa (RBSub.trans (RBSub.app_arg .refl c.ha rfl) hsub)
    obtain ⟨hact, hpol⟩ := RBReach.active_pol c.wf c.pol hR_e
    have he1 : e'.node ≠ a := fun h => by rw [h, c.ha] at hk; cases hk
    have he2 : e'.node ≠ l := fun h => by rw [h, c.hl] at hk; cases hk
    have hk' : (g.stepAppLam a l).kindOf e'.node = .fan := by rw [c.kind' he1 he2]; exact hk
    have hd : d e'.node = false := by
      unfold epPol at hpol; rw [hk, hp] at hpol
      revert hpol; cases d e'.node <;> simp
    have hxa : g.Active ⟨e'.node, .aux2⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
    have hstep := RBSub.fan_prin_true hsub hk hp hc
    obtain ⟨_, _, hget, hw⟩ := d0_arg_wire_untouched c hdpl hRa hxa he1 he2 (by simp [epPol, hk, hd]) hstep
    obtain ⟨hlf, hrb'⟩ := ih hstep rfl
    exact ⟨hlf, .fan_prin_true hk' hp hc (by rw [hget, hw]; exact hrb')⟩

/-- Binder-environment correspondence `EnvOK c cb cb' ρ` relating `g`'s binder stack `cb`,
`g.stepAppLam a l`'s binder stack `cb'`, and the substitution environment `ρ`. -/
inductive EnvOK (c : Ctx g K d dp ty color wlab u Done a l) :
    List (NodeId × List (Nat × Bool)) → List (NodeId × List (Nat × Bool)) →
    List EnvEntry → Prop where
  | nil : EnvOK c [] [] []
  | keep {m cs_m cb cb' ρ} :
      m ≠ l →
      EnvOK c cb cb' ρ →
      EnvOK c ((m, cs_m) :: cb) ((m, cs_m) :: cb') (.keep :: ρ)
  | skip {m cs_m cb cb' ρ} :
      dp l = true →
      EnvOK c cb cb' ρ →
      EnvOK c cb ((m, cs_m) :: cb') (.skip :: ρ)
  | elim {cs_l cb cb' ρ} {s_arg : LTerm} :
      EnvOK c cb cb' ρ →
      (∀ (pref : List (NodeId × List (Nat × Bool))) (extra : List (Nat × Bool))
         (P_u : Label) (inFn_u : Bool),
         (dp l = true → extra = []) →
         (dp l = false → ∃ acc_l1 cb_l1 inFn_l1,
           RBReach g color wlab ⟨l, .aux1⟩ acc_l1 (extra ++ cs_l) cb_l1 inFn_l1 ∧
           lookupCBinder l (extra ++ cs_l) cb_l1 = some cs_l) →
         RBReach (g.stepAppLam a l) color (wlabAL g d wlab c.α a l)
           (g.get ⟨a, .aux2⟩) (P_u ++ wlab ⟨a, .aux2⟩) (extra ++ cs_l) (pref ++ cb') inFn_u →
         LReadbackIn (g.stepAppLam a l) color (wlabAL g d wlab c.α a l)
           (g.get ⟨a, .aux2⟩) (P_u ++ wlab ⟨a, .aux2⟩) (extra ++ cs_l) (eraseBinders (pref ++ cb'))
           ((s_arg.shift pref.length 0).addLabel P_u)) →
      EnvOK c ((l, cs_l) :: cb) cb' (.elim (s_arg.addLabel [.under c.α]) :: ρ)

theorem EnvOK.add_skips {c : Ctx g K d dp ty color wlab u Done a l} (hdpl : dp l = true)
    {cb cb' ρ} (henv : EnvOK c cb cb' ρ) (pref : List (NodeId × List (Nat × Bool))) :
    EnvOK c cb (pref ++ cb') (List.replicate pref.length .skip ++ ρ) := by
  induction pref with
  | nil => exact henv
  | cons hd tl ih =>
    obtain ⟨m, cs_m⟩ := hd
    simpa only [List.length_cons, List.replicate_succ, List.cons_append] using
      EnvOK.skip hdpl ih

theorem EnvOK.all_keep_of_d0 {c : Ctx g K d dp ty color wlab u Done a l} (hdpl : dp l = false)
    {cb cb' ρ} (henv : EnvOK c cb cb' ρ) (hnot : l ∉ cb.map Prod.fst) :
    cb' = cb ∧ ρ = List.replicate cb.length .keep := by
  induction henv with
  | nil => exact ⟨rfl, rfl⟩
  | keep _ _ ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    obtain ⟨h1, h2⟩ := ih hnot.2
    exact ⟨by rw [h1], by simp [h2, List.replicate_succ]⟩
  | skip htr _ => rw [hdpl] at htr; cases htr
  | elim _ _ => exfalso; exact hnot (by simp)

/-- Splitting `EnvOK c cb cb' ρ` at a specific index `idx` of `cb` (`cb = pre ++ (m, cs_m) :: suf`,
`pre.length = idx`)! Returns the exact split of `cb'` and the exact value of `substVarE`. -/
theorem EnvOK.split_at {c : Ctx g K d dp ty color wlab u Done a l}
    {cb cb' ρ} (henv : EnvOK c cb cb' ρ)
    {pre suf : List (NodeId × List (Nat × Bool))} {m cs_m}
    (hcb : cb = pre ++ (m, cs_m) :: suf) :
    (m ≠ l ∧ ∃ pre' suf', cb' = pre' ++ (m, cs_m) :: suf' ∧
      ∀ kept lv, substVarE kept ρ lv pre.length = .var lv (kept + pre'.length)) ∨
    (m = l ∧ ∃ pre' cb_a', ∃ s_arg : LTerm, cb' = pre' ++ cb_a' ∧
      (∀ kept lv, substVarE kept ρ lv pre.length =
        ((s_arg.addLabel [.under c.α]).shift (kept + pre'.length) 0).addLabel lv) ∧
      (∀ (pref : List (NodeId × List (Nat × Bool))) (extra : List (Nat × Bool))
         (P_u : Label) (inFn_u : Bool),
         (dp l = true → extra = []) →
         (dp l = false → ∃ acc_l1 cb_l1 inFn_l1,
           RBReach g color wlab ⟨l, .aux1⟩ acc_l1 (extra ++ cs_m) cb_l1 inFn_l1 ∧
           lookupCBinder l (extra ++ cs_m) cb_l1 = some cs_m) →
         RBReach (g.stepAppLam a l) color (wlabAL g d wlab c.α a l)
           (g.get ⟨a, .aux2⟩) (P_u ++ wlab ⟨a, .aux2⟩) (extra ++ cs_m) (pref ++ cb_a') inFn_u →
         LReadbackIn (g.stepAppLam a l) color (wlabAL g d wlab c.α a l)
           (g.get ⟨a, .aux2⟩) (P_u ++ wlab ⟨a, .aux2⟩) (extra ++ cs_m) (eraseBinders (pref ++ cb_a'))
           ((s_arg.shift pref.length 0).addLabel P_u))) := by
  induction henv generalizing pre with
  | nil => cases pre <;> simp at hcb
  | @keep m₀ cs₀ cb₀ cb₀' ρ₀ hne _ ih =>
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hcb
      obtain ⟨heq, _⟩ := hcb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      left
      exact ⟨hne, [], cb₀', rfl, fun kept lv => by simp [substVarE]⟩
    | cons hd tl =>
      simp only [List.cons_append, List.cons.injEq] at hcb
      rcases ih hcb.2 with ⟨hmne, pre', suf', hcb', hsv⟩ | ⟨rfl, pre', cb_a', s_arg, hcb', hsv, hcont⟩
      · left
        refine ⟨hmne, (m₀, cs₀) :: pre', suf', by rw [hcb']; rfl, fun kept lv => ?_⟩
        simp only [List.length_cons, substVarE]
        rw [hsv (kept + 1) lv]; congr 1; omega
      · right
        refine ⟨rfl, (m₀, cs₀) :: pre', cb_a', s_arg, by rw [hcb']; rfl, fun kept lv => ?_, hcont⟩
        simp only [List.length_cons, substVarE]
        rw [hsv (kept + 1) lv, show kept + 1 + pre'.length = kept + (pre'.length + 1) by omega]
  | @skip m₀ cs₀ cb₀ cb₀' ρ₀ _ _ ih =>
    rcases ih hcb with ⟨hmne, pre', suf', hcb', hsv⟩ | ⟨rfl, pre', cb_a', s_arg, hcb', hsv, hcont⟩
    · left
      refine ⟨hmne, (m₀, cs₀) :: pre', suf', by rw [hcb']; rfl, fun kept lv => ?_⟩
      simp only [substVarE]
      rw [hsv (kept + 1) lv]; simp only [List.length_cons]; congr 1; omega
    · right
      refine ⟨rfl, (m₀, cs₀) :: pre', cb_a', s_arg, by rw [hcb']; rfl, fun kept lv => ?_, hcont⟩
      simp only [substVarE]
      rw [hsv (kept + 1) lv]; simp only [List.length_cons]
      rw [show kept + 1 + pre'.length = kept + (pre'.length + 1) by omega]
  | @elim cs_l cb₀ cb₀' ρ₀ s_arg _ hcont ih =>
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hcb
      obtain ⟨heq, _⟩ := hcb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      right
      exact ⟨rfl, [], cb₀', s_arg, rfl, fun kept lv => by simp [substVarE], hcont⟩
    | cons hd tl =>
      simp only [List.cons_append, List.cons.injEq] at hcb
      rcases ih hcb.2 with ⟨hmne, pre', suf', hcb', hsv⟩ | ⟨rfl, pre', cb_a', s_arg', hcb', hsv, hcont'⟩
      · left
        exact ⟨hmne, pre', suf', hcb', fun kept lv => by simp [substVarE, hsv kept lv]⟩
      · right
        exact ⟨rfl, pre', cb_a', s_arg', hcb', fun kept lv => by simp [substVarE, hsv kept lv], hcont'⟩

/-- Motive of the forward simulation on `LReadbackIn g color wlab e acc cs (eraseBinders cb) t`. -/
def FwdMot (c : Ctx g K d dp ty color wlab u Done a l)
    (e : Endpoint) (acc : Label) (cs : List (Nat × Bool))
    (cb : List (NodeId × List (Nat × Bool))) (t : LTerm) : Prop :=
  -- Case 1: external `+`-endpoint (`e.node ≠ a ∧ e.node ≠ l`)
  (e.node ≠ a → e.node ≠ l →
    ∀ {cb' ρ P inFn'}, EnvOK c cb cb' ρ →
      RBReach (g.stepAppLam a l) color (wlabAL g d wlab c.α a l) e (P ++ acc) cs cb' inFn' →
      LReadbackIn (g.stepAppLam a l) color (wlabAL g d wlab c.α a l) e (P ++ acc) cs (eraseBinders cb')
        ((substEnvE ρ (LTerm.lFullStep c.α t)).addLabel P)) ∧
  -- Case 2: `e = ⟨a, .aux1⟩`
  (e = ⟨a, .aux1⟩ →
    ∀ {cb' ρ P inFn'}, EnvOK c cb cb' ρ →
      (Q a l (g.get ⟨l, .aux2⟩) = false →
        RBReach (g.stepAppLam a l) color (wlabAL g d wlab c.α a l)
          (g.get ⟨l, .aux2⟩) (P ++ acc ++ [.over c.α] ++ wlab ⟨l, .aux2⟩) cs cb' inFn' →
        LReadbackIn (g.stepAppLam a l) color (wlabAL g d wlab c.α a l)
          (g.get ⟨l, .aux2⟩) (P ++ acc ++ [.over c.α] ++ wlab ⟨l, .aux2⟩) cs (eraseBinders cb')
          ((substEnvE ρ (LTerm.lFullStep c.α t)).addLabel P)) ∧
      (g.get ⟨l, .aux2⟩ = ⟨l, .aux1⟩ →
        RBReach (g.stepAppLam a l) color (wlabAL g d wlab c.α a l)
          (g.get ⟨a, .aux2⟩) (P ++ acc ++ [.over c.α] ++ wlab ⟨l, .aux2⟩ ++ [.under c.α] ++ wlab ⟨a, .aux2⟩)
          cs cb' inFn' →
        LReadbackIn (g.stepAppLam a l) color (wlabAL g d wlab c.α a l)
          (g.get ⟨a, .aux2⟩) (P ++ acc ++ [.over c.α] ++ wlab ⟨l, .aux2⟩ ++ [.under c.α] ++ wlab ⟨a, .aux2⟩)
          cs (eraseBinders cb')
          ((substEnvE ρ (LTerm.lFullStep c.α t)).addLabel P))) ∧
  -- Case 3: `e = ⟨l, .aux1⟩`
  (e = ⟨l, .aux1⟩ →
    ∀ {cb' ρ P inFn'}, EnvOK c cb cb' ρ →
      RBReach (g.stepAppLam a l) color (wlabAL g d wlab c.α a l)
        (g.get ⟨a, .aux2⟩) (P ++ acc ++ [.under c.α] ++ wlab ⟨a, .aux2⟩) cs cb' inFn' →
      LReadbackIn (g.stepAppLam a l) color (wlabAL g d wlab c.α a l)
        (g.get ⟨a, .aux2⟩) (P ++ acc ++ [.under c.α] ++ wlab ⟨a, .aux2⟩) cs (eraseBinders cb')
        ((substEnvE ρ (LTerm.lFullStep c.α t)).addLabel P)) ∧
  -- Case 4: `e = ⟨l, .prin⟩` (for `app_fn` of `⟨a, .aux1⟩`!)
  (e = ⟨l, .prin⟩ →
    ∀ {b} {s_arg : LTerm} {cb' ρ P inFn'}, t = .lam c.α b →
      EnvOK c ((l, cs) :: cb) cb' (.elim (s_arg.addLabel [.under c.α]) :: ρ) →
      (Q a l (g.get ⟨l, .aux2⟩) = false →
        RBReach (g.stepAppLam a l) color (wlabAL g d wlab c.α a l)
          (g.get ⟨l, .aux2⟩) (P ++ wlab ⟨l, .aux2⟩) cs cb' inFn' →
        LReadbackIn (g.stepAppLam a l) color (wlabAL g d wlab c.α a l)
          (g.get ⟨l, .aux2⟩) (P ++ wlab ⟨l, .aux2⟩) cs (eraseBinders cb')
          ((substEnvE (.elim (s_arg.addLabel [.under c.α]) :: ρ) (LTerm.lFullStep c.α b)).addLabel P)) ∧
      (g.get ⟨l, .aux2⟩ = ⟨l, .aux1⟩ →
        RBReach (g.stepAppLam a l) color (wlabAL g d wlab c.α a l)
          (g.get ⟨a, .aux2⟩) (P ++ wlab ⟨l, .aux2⟩ ++ [.under c.α] ++ wlab ⟨a, .aux2⟩) cs cb' inFn' →
        LReadbackIn (g.stepAppLam a l) color (wlabAL g d wlab c.α a l)
          (g.get ⟨a, .aux2⟩) (P ++ wlab ⟨l, .aux2⟩ ++ [.under c.α] ++ wlab ⟨a, .aux2⟩) cs (eraseBinders cb')
          ((substEnvE (.elim (s_arg.addLabel [.under c.α]) :: ρ) (LTerm.lFullStep c.α b)).addLabel P)))

/-- Crossing any external negative wire `x` turns `FwdMot` on `g.get x` directly into
`LReadbackIn (g.stepAppLam a l)` on `(g.stepAppLam a l).get x`! -/
theorem depart (c : Ctx g K d dp ty color wlab u Done a l)
    {x : Endpoint} (hx : g.Active x) (h1 : x.node ≠ a) (h2 : x.node ≠ l)
    (hneg : epPol g d x = false)
    {P A cs cb cb' ρ t inFn'}
    (hmot : FwdMot c (g.get x) (A ++ wlab x) cs cb t)
    (henv : EnvOK c cb cb' ρ)
    (hR' : RBReach (g.stepAppLam a l) color (wlabAL g d wlab c.α a l)
      ((g.stepAppLam a l).get x) ((P ++ A) ++ wlabAL g d wlab c.α a l x) cs cb' inFn') :
    LReadbackIn (g.stepAppLam a l) color (wlabAL g d wlab c.α a l)
      ((g.stepAppLam a l).get x) ((P ++ A) ++ wlabAL g d wlab c.α a l x) cs (eraseBinders cb')
      ((substEnvE ρ (LTerm.lFullStep c.α t)).addLabel P) := by
  rcases c.wire_cases hx h1 h2 hneg with
    ⟨_, o1, o2, hget, hw⟩ |
    ⟨hxa, hql2, _, _, hget, hw⟩ |
    ⟨hxa, hl1, hget, hw⟩ |
    ⟨hxl, hget, hw⟩
  · rw [hget, hw, List.append_assoc] at hR' ⊢
    exact hmot.1 o1 o2 henv hR'
  · rw [hget, hw] at hR' ⊢
    have hR'' : RBReach (g.stepAppLam a l) color (wlabAL g d wlab c.α a l)
        (g.get ⟨l, .aux2⟩) (P ++ (A ++ wlab x) ++ [.over c.α] ++ wlab ⟨l, .aux2⟩) cs cb' inFn' := by
      simpa only [List.append_assoc] using hR'
    simpa only [List.append_assoc] using (hmot.2.1 hxa henv).1 hql2 hR''
  · rw [hget, hw] at hR' ⊢
    have hR'' : RBReach (g.stepAppLam a l) color (wlabAL g d wlab c.α a l)
        (g.get ⟨a, .aux2⟩)
        (P ++ (A ++ wlab x) ++ [.over c.α] ++ wlab ⟨l, .aux2⟩ ++ [.under c.α] ++ wlab ⟨a, .aux2⟩)
        cs cb' inFn' := by
      simpa only [List.append_assoc] using hR'
    simpa only [List.append_assoc] using (hmot.2.1 hxa henv).2 hl1 hR''
  · rw [hget, hw] at hR' ⊢
    have hR'' : RBReach (g.stepAppLam a l) color (wlabAL g d wlab c.α a l)
        (g.get ⟨a, .aux2⟩) (P ++ (A ++ wlab x) ++ [.under c.α] ++ wlab ⟨a, .aux2⟩) cs cb' inFn' := by
      simpa only [List.append_assoc] using hR'
    simpa only [List.append_assoc] using hmot.2.2.1 hxl henv hR''

/-- Main forward simulation: every reachable `LReadbackIn g` derivation maps to `FwdMot` on
`g.stepAppLam a l`! -/
theorem forward (c : Ctx g K d dp ty color wlab u Done a l)
    {e acc cs cb inFn t}
    (hR : RBReach g color wlab e acc cs cb inFn)
    (h : LReadbackIn g color wlab e acc cs (eraseBinders cb) t) :
    FwdMot c e acc cs cb t := by
  generalize hbs : eraseBinders cb = bs at h
  induction h generalizing cb inFn with
  | @lam_prin e' acc' cs' bs' body hk hp hrec ih =>
    subst hbs
    have hact := (RBReach.active_pol c.wf c.pol hR).1
    have hstep := RBSub.lam_prin hR hk hp
    have ihb := ih hstep rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro he1 he2 cb' ρ P inFn' henv hR'
      have hk' : (g.stepAppLam a l).kindOf e'.node = .lam := by rw [c.kind' he1 he2]; exact hk
      have hxa : g.Active ⟨e'.node, .aux2⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
      have hneg : epPol g d ⟨e'.node, .aux2⟩ = false := by simp [epPol, hk]
      simp only [LTerm.lFullStep, substEnvE, LTerm.addLabel]
      refine .lam_prin hk' hp ?_
      have hR_next' := RBSub.lam_prin hR' hk' hp
      have hdep := depart c (P := []) (A := []) hxa he1 he2 hneg ihb (EnvOK.keep he2 henv)
        (by simpa using hR_next')
      simpa [eraseBinders, LTerm.addLabel_nil] using hdep
    · intro he; rw [he] at hk; simp [c.ha] at hk
    · intro he; rw [he] at hp; cases hp
    · intro he b s_arg cb' ρ P inFn' hteq henv'
      simp only [LTerm.lam.injEq] at hteq
      obtain ⟨_, rfl⟩ := hteq
      have hnd : e'.node = l := congrArg Endpoint.node he
      rw [hnd] at ihb
      constructor
      · intro hql2 hR'
        obtain ⟨_, o1, o2⟩ := c.l2_target_cases.resolve_right (fun hl1 => by rw [hl1, Q_l1] at hql2; cases hql2)
        exact ihb.1 o1 o2 henv' hR'
      · intro hl1 hR'
        exact ihb.2.2.1 hl1 henv' hR'
  | @lam_var e' acc' cs' bs' idx hk hp hlu =>
    subst hbs
    obtain ⟨pre_e, bs_m, suf_e, hbs_eq, hlen_e, hsuf_m⟩ := lookupBinder_split hlu
    -- Map `eraseBinders cb = pre_e ++ (e'.node, bs_m) :: suf_e` back to `cb = pre ++ (e'.node, cs_m) :: suf`:
    have hcb_split : ∃ pre cs_m suf, cb = pre ++ (e'.node, cs_m) :: suf ∧
        pre.length = idx ∧ cs_m.map Prod.snd = bs_m := by
      clear hlu hR
      induction cb generalizing pre_e idx with
      | nil => cases pre_e <;> simp [eraseBinders] at hbs_eq
      | cons hd tl ih =>
        obtain ⟨hd1, hd2⟩ := hd
        cases pre_e with
        | nil =>
          simp only [eraseBinders, List.map_cons, List.nil_append, List.cons.injEq] at hbs_eq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hbs_eq.1
          exact ⟨[], hd2, tl, rfl, hlen_e, rfl⟩
        | cons hde tle =>
          simp only [eraseBinders, List.map_cons, List.cons_append, List.cons.injEq] at hbs_eq
          obtain ⟨pre, cs_m, suf, htl, hlen, hmap⟩ := ih tle hbs_eq.2 rfl
          exact ⟨(hd1, hd2) :: pre, cs_m, suf, by rw [htl]; rfl, by simp [hlen, ← hlen_e], hmap⟩
    obtain ⟨pre, cs_m, suf, hcb_eq, hpre_len, hmap_m⟩ := hcb_split
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro he1 he2 cb' ρ P inFn' henv hR'
      have hk' : (g.stepAppLam a l).kindOf e'.node = .lam := by rw [c.kind' he1 he2]; exact hk
      rcases henv.split_at hcb_eq with ⟨_, pre', suf', hcb', hsv⟩ | ⟨heq, _⟩
      · simp only [LTerm.lFullStep, substEnvE, ← hpre_len, hsv 0 acc', Nat.zero_add, LTerm.addLabel]
        refine .lam_var hk' hp ?_
        have hnd' := RBReach.cb_nodup_erase c.wf' c.pol' hR'
        rw [hcb', eraseBinders, List.map_append, List.map_cons] at hnd' ⊢
        cases hdm : dp e'.node with
        | true =>
          -- Since `dp e'.node = true`, `c.hs.d1_exact` says `(e'.node, cs') ∈ cb`!
          have he' : e' = ⟨e'.node, .aux1⟩ := by obtain ⟨n, p⟩ := e'; simp only at hp; subst hp; rfl
          have hmem_g := c.hs.d1_exact e'.node acc' cs' cb inFn hk hdm (he' ▸ hR)
          have hnd_g := RBReach.cb_nodup_erase c.wf c.pol hR
          -- Wait: since `(e'.node, cs') ∈ cb`, `lookupBinderExact` hit `(e'.node, cs'.map snd)` at `idx`!
          have hcs_eq : cs_m.map Prod.snd = cs'.map Prod.snd := by
            have hmem_e : (e'.node, cs'.map Prod.snd) ∈ eraseBinders cb :=
              List.mem_map.mpr ⟨(e'.node, cs'), hmem_g, rfl⟩
            obtain ⟨p1, p2, hp12⟩ := List.append_of_mem hmem_e
            have hlu_ex := lookupBinder_of_exact_nodup (hp12 ▸ hnd_g)
            rw [← hp12, hlu] at hlu_ex
            have hlen_p1 : p1.length = pre.length := by
              have := Option.some.inj hlu_ex; omega
            have h1 : eraseBinders cb = pre.map (fun p => (p.1, p.2.map Prod.snd)) ++
                (e'.node, cs_m.map Prod.snd) :: suf.map (fun p => (p.1, p.2.map Prod.snd)) := by
              rw [hcb_eq, eraseBinders, List.map_append, List.map_cons]
            rw [h1] at hp12
            have hlen_eq : (pre.map (fun p => (p.1, p.2.map Prod.snd))).length = p1.length := by
              simp [hlen_p1]
            have h2 := List.append_inj hp12 hlen_eq
            exact (Prod.mk.inj (List.cons.inj h2.2).1).2
          rw [hcs_eq] at hnd' ⊢
          simpa using lookupBinder_of_exact_nodup hnd'
        | false =>
          -- Since `dp e'.node = false`, `d0_lam_cb'_unique` says `e'.node` is unique in `cb'`!
          have hnot_pre' : e'.node ∉ (pre'.map (fun p => (p.1, p.2.map Prod.snd))).map Prod.fst := by
            intro hmem
            obtain ⟨⟨_, st⟩, hst, hnf⟩ := List.mem_map.mp (by simpa [List.map_map] using hmem : e'.node ∈ pre'.map Prod.fst)
            simp only at hnf; subst hnf
            obtain ⟨p1, p2, hp12⟩ := List.append_of_mem hst
            exact d0_lam_cb'_unique c hk' hdm hR' (pre := p1) (mid := p2) (suf := suf') (s₁ := st) (s₂ := cs_m)
              (by rw [hcb', hp12])
          have hnot_suf' : e'.node ∉ (suf'.map (fun p => (p.1, p.2.map Prod.snd))).map Prod.fst := by
            intro hmem
            obtain ⟨⟨_, st⟩, hst, hnf⟩ := List.mem_map.mp (by simpa [List.map_map] using hmem : e'.node ∈ suf'.map Prod.fst)
            simp only at hnf; subst hnf
            obtain ⟨p1, p2, hp12⟩ := List.append_of_mem hst
            exact d0_lam_cb'_unique c hk' hdm hR' (pre := pre') (mid := p1) (suf := p2) (s₁ := cs_m) (s₂ := st)
              (by rw [hcb', hp12, List.append_assoc]; rfl)
          have hsuf' : (cs_m.map Prod.snd).isSuffixOf (cs'.map Prod.snd) = true := hmap_m ▸ hsuf_m
          simpa using lookupBinder_of_unique_key hnot_pre' hnot_suf' hsuf'
      · exact absurd heq he2
    · intro he; rw [he] at hk; simp [c.ha] at hk
    · intro he cb' ρ P inFn' henv hR'
      have hnd : e'.node = l := congrArg Endpoint.node he
      rw [hnd] at hcb_eq
      rcases henv.split_at hcb_eq with ⟨hne, _⟩ | ⟨_, pref, cb_a', s_arg, hcb', hsv, hcont⟩
      · exact absurd rfl hne
      · simp only [LTerm.lFullStep, substEnvE, ← hpre_len, hsv 0 acc', Nat.zero_add,
          LTerm.addLabel_addLabel, LTerm.shift_addLabel, ← List.append_assoc]
        cases hdpl : dp l with
        | true =>
          have hmem_g := c.hs.d1_exact l acc' cs' cb inFn c.hl hdpl (he ▸ hR)
          have hnd_g := RBReach.cb_nodup_erase c.wf c.pol hR
          have hcs_eq_snd : cs_m.map Prod.snd = cs'.map Prod.snd := by
            have hmem_e : (l, cs'.map Prod.snd) ∈ eraseBinders cb :=
              List.mem_map.mpr ⟨(l, cs'), hmem_g, rfl⟩
            obtain ⟨p1, p2, hp12⟩ := List.append_of_mem hmem_e
            have hlu_ex := lookupBinder_of_exact_nodup (hp12 ▸ hnd_g)
            rw [← hp12, ← hnd, hlu] at hlu_ex
            have hlen_p1 : p1.length = pre.length := by have := Option.some.inj hlu_ex; omega
            have h1 : eraseBinders cb = pre.map (fun p => (p.1, p.2.map Prod.snd)) ++
                (l, cs_m.map Prod.snd) :: suf.map (fun p => (p.1, p.2.map Prod.snd)) := by
              rw [hcb_eq, eraseBinders, List.map_append, List.map_cons]
            rw [h1] at hp12
            have hlen_eq : (pre.map (fun p => (p.1, p.2.map Prod.snd))).length = p1.length := by simp [hlen_p1]
            exact (Prod.mk.inj (List.cons.inj (List.append_inj hp12 hlen_eq).2).1).2
          -- Since `cs_m.map Prod.snd = cs'.map Prod.snd` and `(l, cs_m), (l, cs') ∈ cb` and `eraseBinders cb` is Nodup, `cs_m = cs'`!
          have hcs_eq : cs_m = cs' := by
            have h1 : (l, cs_m) ∈ cb := by rw [hcb_eq]; simp
            have hnd_cb : (cb.map (fun p => (p.1, p.2.map Prod.snd))).Nodup := hnd_g
            -- Wait: `Nodup` on `cb.map f` implies `f` is injective on elements of `cb`!
            -- Let's check: if `x ∈ cb`, `y ∈ cb`, `f x = f y`, then `x = y`!
            have hinj : ∀ {xs : List (NodeId × List (Nat × Bool))} {x y},
                (xs.map (fun p => (p.1, p.2.map Prod.snd))).Nodup →
                x ∈ xs → y ∈ xs → (x.1, x.2.map Prod.snd) = (y.1, y.2.map Prod.snd) → x = y := by
              intro xs; induction xs with
              | nil => intro _ _ _ h; cases h
              | cons hd tl ih =>
                intro x y hnd hx hy hf
                simp only [List.map_cons, List.nodup_cons] at hnd
                rcases List.mem_cons.mp hx with rfl | hxt <;> rcases List.mem_cons.mp hy with rfl | hyt
                · rfl
                · exfalso; exact hnd.1 (hf ▸ List.mem_map.mpr ⟨y, hyt, rfl⟩)
                · exfalso; exact hnd.1 (hf.symm ▸ List.mem_map.mpr ⟨x, hxt, rfl⟩)
                · exact ih hnd.2 hxt hyt hf
            exact (Prod.mk.inj (hinj hnd_cb h1 hmem_g (by simp [hcs_eq_snd]))).2
          subst hcs_eq
          rw [hcb'] at hR' ⊢
          exact hcont pref [] (P ++ acc' ++ [.under c.α]) inFn' (fun _ => rfl)
            (fun hf => by rw [hdpl] at hf; cases hf) (by simpa only [List.nil_append, List.append_assoc] using hR')
        | false =>
          obtain ⟨extra, acc_a, cs_a, cb_a, inFn_a, pre_l, hcs_eq, hcb_l, hlook_l, _⟩ :=
            d0_laux1_info c hdpl (he ▸ hR)
          have hmem_m : (l, cs_m) ∈ cb := by rw [hcb_eq]; simp
          have hmem_a : (l, cs_a) ∈ cb := by rw [hcb_l]; simp
          have hcs_ma : cs_m = cs_a := d0_lam_cb_unique c c.hl hdpl (he ▸ hR) hmem_m hmem_a
          subst hcs_ma
          rw [hcb', hcs_eq] at hR' ⊢
          exact hcont pref extra (P ++ acc' ++ [.under c.α]) inFn'
            (fun ht => by rw [hdpl] at ht; cases ht)
            (fun _ => ⟨acc', cb, inFn, hcs_eq ▸ (he ▸ hR), hcs_eq ▸ hlook_l⟩)
            (by simpa only [List.append_assoc] using hR')
    · intro he; rw [he] at hp; cases hp
  | @app e' acc' cs' bs' fn ar hk hp hfn har ihf iha =>
    subst hbs
    have hact := (RBReach.active_pol c.wf c.pol hR).1
    have hstep_f := RBSub.app_fn hR hk hp
    have hstep_a := RBSub.app_arg hR hk hp
    have ihfn := ihf hstep_f rfl
    have ihar := iha hstep_a rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro he1 he2 cb' ρ P inFn' henv hR'
      have hk' : (g.stepAppLam a l).kindOf e'.node = .app := by rw [c.kind' he1 he2]; exact hk
      have hxp : g.Active ⟨e'.node, .prin⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
      have hxa : g.Active ⟨e'.node, .aux2⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
      have he' : e' = ⟨e'.node, .aux1⟩ := by obtain ⟨n, p⟩ := e'; simp only at hp; subst hp; rfl
      have hne_red := app_ext_fn_ne_redex c hk he1 (he' ▸ hR) hfn
      have hlf : LTerm.lFullStep c.α (.app acc' fn ar) =
          .app acc' (LTerm.lFullStep c.α fn) (LTerm.lFullStep c.α ar) := by
        cases fn with
        | var _ _ => rfl
        | app _ _ _ => rfl
        | lam lv b =>
          have hne_lv : lv ≠ c.α := fun h => hne_red b (by rw [h])
          simp [LTerm.lFullStep, hne_lv]
      rw [hlf]
      simp only [substEnvE, LTerm.addLabel]
      refine .app hk' hp ?_ ?_
      · have hdep_f := depart c (P := []) (A := []) hxp he1 he2 (by simp [epPol, hk]) ihfn henv
          (by simpa using RBSub.app_fn hR' hk' hp)
        simpa [LTerm.addLabel_nil] using hdep_f
      · have hdep_a := depart c (P := []) (A := []) hxa he1 he2 (by simp [epPol, hk]) ihar henv
          (by simpa using RBSub.app_arg hR' hk' hp)
        simpa [LTerm.addLabel_nil] using hdep_a
    · intro he cb' ρ P inFn' henv
      have hnd : e'.node = a := congrArg Endpoint.node he
      rw [hnd, c.pr] at hfn ihfn
      rw [hnd] at har ihar
      -- Invert `hfn` at `⟨l, .prin⟩` to get `fn = .lam c.α b`!
      have ⟨b, hfneq⟩ : ∃ b, fn = .lam c.α b := by
        generalize he_lp : (⟨l, .prin⟩ : Endpoint) = ep_lp at hfn
        cases hfn with
        | lam_prin _ _ _ => exact ⟨_, rfl⟩
        | lam_var _ hpt _ => rw [← he_lp] at hpt; cases hpt
        | app hkl _ _ _ => rw [← he_lp] at hkl; simp [c.hl] at hkl
        | fan_aux1 hkl _ _ _ => rw [← he_lp] at hkl; simp [c.hl] at hkl
        | fan_aux2 hkl _ _ _ => rw [← he_lp] at hkl; simp [c.hl] at hkl
        | fan_prin_false hkl _ _ _ => rw [← he_lp] at hkl; simp [c.hl] at hkl
        | fan_prin_true hkl _ _ _ => rw [← he_lp] at hkl; simp [c.hl] at hkl
      subst hfneq
      -- Compute `substEnvE ρ (lFullStep c.α (.app acc' (.lam c.α b) ar))`!
      set s_arg := substEnvE ρ (LTerm.lFullStep c.α ar)
      have hterm_eq : (substEnvE ρ (LTerm.lFullStep c.α (.app acc' (.lam c.α b) ar))).addLabel P =
          (substEnvE (.elim (s_arg.addLabel [.under c.α]) :: ρ) (LTerm.lFullStep c.α b)).addLabel
            (P ++ acc' ++ [.over c.α]) := by
        simp only [LTerm.lFullStep, ↓reduceIte]
        rw [substEnvE_addLabel, substEnvE_substLBeta_zero, substEnvE_addLabel, LTerm.addLabel_addLabel]
        simp [s_arg, List.append_assoc]
      -- Build `henv' : EnvOK c ((l, cs') :: cb) cb' (.elim (s_arg.addLabel [.under c.α]) :: ρ)`!
      have henv' : EnvOK c ((l, cs') :: cb) cb' (.elim (s_arg.addLabel [.under c.α]) :: ρ) := by
        refine .elim henv ?_
        intro pref extra P_u inFn_u hd1 hd0 hR_u'
        cases hdpl : dp l with
        | true =>
          have hex : extra = [] := hd1 hdpl
          subst hex
          simp only [List.nil_append] at hR_u' ⊢
          have henv_skip := henv.add_skips hdpl pref
          have hrb_u := ihar.1 c.a2_target_outside.2.1 c.a2_target_outside.2.2 henv_skip hR_u'
          rwa [substEnvE_skip_zero] at hrb_u
        | false =>
          obtain ⟨acc_l1, cb_l1, inFn_l1, hRl1, hlook_l⟩ := hd0 hdpl
          have hRa : RBReach g color wlab ⟨a, .aux1⟩ acc' cs' cb inFn := he ▸ hR
          have hRl : RBReach g color wlab ⟨l, .prin⟩ c.α cs' cb true := by
            have := RBSub.app_fn hRa c.ha rfl; dsimp only at this; rwa [c.pr] at this
          have hnot_l : l ∉ cb.map Prod.fst := c.hs.d0_lam_not_mem_cb c.hl hdpl hRl
          obtain ⟨hcb'_eq, hρ_eq⟩ := henv.all_keep_of_d0 hdpl hnot_l
          obtain ⟨hlf_ar, hrb_ar'⟩ := d0_arg_lFullStep_and_rb c hdpl hRa .refl har
          have hs_arg_eq : s_arg = ar := by
            simp only [s_arg, hlf_ar, hρ_eq, substEnvE_replicate_keep]
          rw [hs_arg_eq]
          -- Apply `LReadbackIn.frame_and_shift_balanced` to `hrb_ar'` (with `cb' = cb`)!
          subst cb'
          have hshift := LReadbackIn.frame_and_shift_balanced
            (g := g.stepAppLam a l) (color := color) (wlab := wlabAL g d wlab c.α a l)
            (extra := extra) (cs₀ := cs') (pref := eraseBinders pref) (bs₀ := eraseBinders cb)
            (e := g.get ⟨a, .aux2⟩) (acc := wlab ⟨a, .aux2⟩) (q := []) (inL := []) (inL' := [])
            (Inv := fun e_v acc_v q inL inL' =>
              ∃ cb_in cb_in' inFn_v acc_v' inFn_v',
                inL = eraseBinders cb_in ∧ inL' = eraseBinders cb_in' ∧
                cb_in'.length = cb_in.length ∧
                (∀ pre₁ m s₁ suf₁, cb_in = pre₁ ++ (m, s₁) :: suf₁ →
                  ∃ qm pre₁' suf₁', s₁ = qm ++ cs' ∧
                    cb_in' = pre₁' ++ (m, qm ++ extra ++ cs') :: suf₁' ∧
                    pre₁'.length = pre₁.length) ∧
                RBSub g color wlab (g.get ⟨a, .aux2⟩) (wlab ⟨a, .aux2⟩) cs' cb false
                  e_v acc_v (q ++ cs') (cb_in ++ cb) inFn_v ∧
                RBReach (g.stepAppLam a l) color (wlabAL g d wlab c.α a l)
                  e_v acc_v' (q ++ extra ++ cs') (cb_in' ++ pref ++ cb) inFn_v')
            ?_ ?_ ?_ ?_ ?_
            ⟨[], [], false, P_u ++ wlab ⟨a, .aux2⟩, inFn_u, rfl, rfl, rfl,
              fun pre₁ _ _ _ h => by cases pre₁ <;> simp at h, .refl, hR_u'⟩
            (by simpa using hrb_ar')
          · have hadd := LReadbackIn.addLabel P_u hshift
            simpa only [List.nil_append, List.length_nil, eraseBinders, List.map_append,
              List.length_map] using hadd
          · -- `hlam`:
            intro e_v acc_v q inL inL' ⟨cb_in, cb_in', inFn_v, acc_v', inFn_v', hinL, hinL', hlen, hsp, hsub_v, hRv'⟩ hk' hp_v
            subst hinL hinL'
            obtain ⟨he1, he2, hkeq⟩ := c.live (i := e_v.node) (by rw [hk']; decide)
            have hk_v : g.kindOf e_v.node = .lam := hkeq.symm.trans hk'
            have hstep_g := RBSub.lam_prin hsub_v hk_v hp_v
            have hact_v := (RBReach.active_pol c.wf c.pol (RBSub.trans hRa (RBSub.trans (RBSub.app_arg .refl c.ha rfl) hsub_v))).1
            have hxa_v : g.Active ⟨e_v.node, .aux2⟩ := ⟨hact_v.1, by simp [hk_v, NodeKind.hasPort]⟩
            obtain ⟨_, _, hget_v, hw_v⟩ := d0_arg_wire_untouched c hdpl hRa hxa_v he1 he2 (by simp [epPol, hk_v]) hstep_g
            have hstep_g' := RBSub.lam_prin hRv' hk' hp_v
            rw [hget_v, hw_v] at hstep_g' ⊢
            refine ⟨(e_v.node, q ++ cs') :: cb_in, (e_v.node, q ++ extra ++ cs') :: cb_in', false,
              wlab ⟨e_v.node, .aux2⟩, false, rfl, rfl, by simp [hlen], ?_, hstep_g, hstep_g'⟩
            intro pre₁ m s₁ suf₁ hsplit
            cases pre₁ with
            | nil =>
              simp only [List.nil_append, List.cons.injEq] at hsplit
              obtain ⟨heq1, _⟩ := hsplit; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq1
              exact ⟨q, [], cb_in', rfl, rfl, rfl⟩
            | cons hd tl =>
              simp only [List.cons_append, List.cons.injEq] at hsplit
              obtain ⟨qm, pre₁', suf₁', hs1, hcb1', hlen1⟩ := hsp tl m s₁ suf₁ hsplit.2
              exact ⟨qm, (e_v.node, q ++ extra ++ cs') :: pre₁', suf₁', hs1, by rw [hcb1']; rfl, by simp [hlen1]⟩
          · -- `hvar`:
            intro e_v acc_v q inL inL' idx_v
              ⟨cb_in, cb_in', inFn_v, acc_v', inFn_v', hinL, hinL', hlen, hsp, hsub_v, hRv'⟩ hk' hp_v hlu_v
            subst hinL hinL'
            obtain ⟨he1, he2, hkeq⟩ := c.live (i := e_v.node) (by rw [hk']; decide)
            have hk_v : g.kindOf e_v.node = .lam := hkeq.symm.trans hk'
            have hRv_g : RBReach g color wlab e_v acc_v (q ++ cs') (cb_in ++ cb) inFn_v :=
              RBSub.trans hRa (RBSub.trans (RBSub.app_arg .refl c.ha rfl) hsub_v)
            have he_v : e_v = ⟨e_v.node, .aux1⟩ := by obtain ⟨n, p⟩ := e_v; simp only at hp_v; subst hp_v; rfl
            -- Split `cb_in ++ cb` at `idx_v`:
            have hlu_v' : lookupBinder e_v.node ((q ++ cs').map Prod.snd) (eraseBinders (cb_in ++ cb)) 0 = some idx_v := by
              simpa [eraseBinders, List.map_append] using hlu_v
            obtain ⟨pre_e, bs_m, suf_e, hbs_eq, hlen_e, hsuf_m⟩ := lookupBinder_split hlu_v'
            have hcb_sp : ∃ pre_g cs_m suf_g, cb_in ++ cb = pre_g ++ (e_v.node, cs_m) :: suf_g ∧
                pre_g.length = idx_v ∧ cs_m.map Prod.snd = bs_m := by
              clear hlu_v hlu_v' hRv_g hRv' hsub_v
              generalize hlist : cb_in ++ cb = xs at hbs_eq
              clear hlist
              induction xs generalizing pre_e idx_v with
              | nil => cases pre_e <;> simp [eraseBinders] at hbs_eq
              | cons hd tl ih =>
                cases pre_e with
                | nil =>
                  obtain ⟨hd1, hd2⟩ := hd
                  simp only [eraseBinders, List.map_cons, List.nil_append, List.cons.injEq] at hbs_eq
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hbs_eq.1
                  exact ⟨[], hd2, tl, rfl, hlen_e, rfl⟩
                | cons hde tle =>
                  simp only [eraseBinders, List.map_cons, List.cons_append, List.cons.injEq] at hbs_eq
                  obtain ⟨p, cm, s, htl, hln, hmp⟩ := ih tle rfl hbs_eq.2
                  exact ⟨hd :: p, cm, s, by rw [htl]; rfl, by simp [hln, ← hlen_e], hmp⟩
            obtain ⟨pre_g, cs_m, suf_g, hcb_eq_g, hpre_g_len, hmap_m⟩ := hcb_sp
            have hnd' := RBReach.cb_nodup_erase c.wf' c.pol' hRv'
            have hnd_g := RBReach.cb_nodup_erase c.wf c.pol hRv_g
            have hlen_er : (eraseBinders cb_in).length = cb_in.length := by simp [eraseBinders]
            have hlen_pref : (eraseBinders pref).length = pref.length := by simp [eraseBinders]
            simp only [Term.shiftRen, hlen_er, hlen_pref]
            by_cases hlt : idx_v < cb_in.length
            · -- `(e_v.node, cs_m)` is in `cb_in`!
              simp only [hlt, ↓reduceIte]
              have hcb_in_sp : ∃ suf₁, cb_in = pre_g ++ (e_v.node, cs_m) :: suf₁ := by
                have h1 : (cb_in ++ cb).take cb_in.length = cb_in := by simp
                rw [hcb_eq_g] at h1
                have hlen_le : pre_g.length + 1 ≤ cb_in.length := by omega
                have h2 : (pre_g ++ (e_v.node, cs_m) :: suf_g).take cb_in.length =
                    pre_g ++ (e_v.node, cs_m) :: suf_g.take (cb_in.length - pre_g.length - 1) := by
                  rw [List.take_append, List.take_of_length_le (by omega)]
                  congr 1
                  have hpos : cb_in.length - pre_g.length = (cb_in.length - pre_g.length - 1) + 1 := by omega
                  rw [hpos, List.take_succ_cons, Nat.add_sub_cancel]
                rw [h2] at h1
                exact ⟨_, h1.symm⟩
              obtain ⟨suf₁, hcb_in_eq⟩ := hcb_in_sp
              obtain ⟨qm, pre₁', suf₁', hcs_m_eq, hcb_in'_eq, hlen1'⟩ := hsp pre_g e_v.node cs_m suf₁ hcb_in_eq
              have hcb'_full : eraseBinders cb_in' ++ eraseBinders pref ++ eraseBinders cb =
                  eraseBinders pre₁' ++ (e_v.node, (qm ++ extra ++ cs').map Prod.snd) ::
                    (eraseBinders suf₁' ++ eraseBinders pref ++ eraseBinders cb) := by
                rw [hcb_in'_eq]; simp [eraseBinders, List.append_assoc]
              rw [hcb'_full]
              have hlen_p1' : (eraseBinders pre₁').length = idx_v := by simp [eraseBinders, hlen1', hpre_g_len]
              cases hdm : dp e_v.node with
              | true =>
                have hmem_g := c.hs.d1_exact e_v.node acc_v (q ++ cs') (cb_in ++ cb) inFn_v hk_v hdm (he_v ▸ hRv_g)
                have hcs_eq_snd : cs_m.map Prod.snd = (q ++ cs').map Prod.snd := by
                  have hmem_e : (e_v.node, (q ++ cs').map Prod.snd) ∈ eraseBinders (cb_in ++ cb) :=
                    List.mem_map.mpr ⟨(e_v.node, q ++ cs'), hmem_g, rfl⟩
                  obtain ⟨p1, p2, hp12⟩ := List.append_of_mem hmem_e
                  have hlu_ex := lookupBinder_of_exact_nodup (hp12 ▸ hnd_g)
                  rw [← hp12, hlu_v'] at hlu_ex
                  have hlen_p1 : p1.length = pre_g.length := by have := Option.some.inj hlu_ex; omega
                  have h1 : eraseBinders (cb_in ++ cb) = eraseBinders pre_g ++
                      (e_v.node, cs_m.map Prod.snd) :: eraseBinders suf_g := by
                    rw [hcb_eq_g]; simp [eraseBinders]
                  rw [h1] at hp12
                  have hlen_eq : (eraseBinders pre_g).length = p1.length := by simp [eraseBinders, hlen_p1]
                  exact (Prod.mk.inj (List.cons.inj (List.append_inj hp12 hlen_eq).2).1).2
                have hqm_snd : qm.map Prod.snd = q.map Prod.snd := by
                  rw [hcs_m_eq, List.map_append, List.map_append] at hcs_eq_snd
                  exact List.append_cancel_right hcs_eq_snd
                have hst_eq : (qm ++ extra ++ cs').map Prod.snd = (q ++ extra ++ cs').map Prod.snd := by
                  simp [hqm_snd]
                rw [hst_eq]
                have hnd'' : (eraseBinders pre₁' ++ (e_v.node, (q ++ extra ++ cs').map Prod.snd) ::
                    (eraseBinders suf₁' ++ eraseBinders pref ++ eraseBinders cb)).Nodup := by
                  rw [← hst_eq, ← hcb'_full]; simpa [eraseBinders, List.append_assoc] using hnd'
                rw [lookupBinder_of_exact_nodup hnd'', hlen_p1']
              | false =>
                have hnot_pre' : e_v.node ∉ (eraseBinders pre₁').map Prod.fst := by
                  intro hm; simp only [eraseBinders, List.map_map] at hm
                  obtain ⟨⟨n, st⟩, hst, hnf⟩ := List.mem_map.mp hm
                  simp only [Function.comp_apply] at hnf; subst n
                  obtain ⟨p1, p2, hp12⟩ := List.append_of_mem hst
                  exact d0_lam_cb'_unique c hk' hdm hRv'
                    (pre := p1) (mid := p2) (suf := suf₁' ++ pref ++ cb) (s₁ := st) (s₂ := qm ++ extra ++ cs')
                    (by rw [hcb_in'_eq, hp12]; simp only [List.append_assoc, List.cons_append])
                have hnot_suf' : e_v.node ∉ (eraseBinders suf₁' ++ eraseBinders pref ++ eraseBinders cb).map Prod.fst := by
                  intro hm
                  have hmem_s : e_v.node ∈ (suf₁' ++ pref ++ cb).map Prod.fst := by
                    simpa [eraseBinders, List.map_append, List.map_map] using hm
                  obtain ⟨⟨n, st⟩, hst, hnf⟩ := List.mem_map.mp hmem_s
                  simp only at hnf; subst n
                  obtain ⟨p1, p2, hp12⟩ := List.append_of_mem hst
                  have hcb_split' : cb_in' ++ pref ++ cb =
                      pre₁' ++ (e_v.node, qm ++ extra ++ cs') :: p1 ++ (e_v.node, st) :: p2 := by
                    rw [hcb_in'_eq]; simp only [List.append_assoc, List.cons_append]
                    congr 1; congr 1
                    simpa only [List.append_assoc] using hp12
                  exact d0_lam_cb'_unique c hk' hdm hRv' hcb_split'
                have hsuf_qm : (qm.map Prod.snd).isSuffixOf (q.map Prod.snd) = true := by
                  rw [← hmap_m, hcs_m_eq, List.map_append, List.map_append] at hsuf_m
                  obtain ⟨r, hr⟩ := List.isSuffixOf_iff_suffix.mp hsuf_m
                  rw [List.isSuffixOf_iff_suffix]
                  exact ⟨r, List.append_cancel_right (by simpa [List.append_assoc] using hr)⟩
                have hsuf' : ((qm ++ extra ++ cs').map Prod.snd).isSuffixOf ((q ++ extra ++ cs').map Prod.snd) = true := by
                  obtain ⟨r, hr⟩ := List.isSuffixOf_iff_suffix.mp hsuf_qm
                  rw [List.isSuffixOf_iff_suffix]
                  exact ⟨r, by simp only [List.map_append, ← List.append_assoc, hr]⟩
                rw [lookupBinder_of_unique_key hnot_pre' hnot_suf' hsuf', hlen_p1']
            · -- `(e_v.node, cs_m)` is in `cb`!
              simp only [hlt, ↓reduceIte]
              have hcb_sp : ∃ pre₂, cb = pre₂ ++ (e_v.node, cs_m) :: suf_g ∧
                  cb_in.length + pre₂.length = idx_v := by
                have h1 : (cb_in ++ cb).drop cb_in.length = cb := by simp
                rw [hcb_eq_g] at h1
                have h2 : (pre_g ++ (e_v.node, cs_m) :: suf_g).drop cb_in.length =
                    pre_g.drop cb_in.length ++ (e_v.node, cs_m) :: suf_g :=
                  List.drop_append_of_le_length (by omega)
                rw [h2] at h1
                exact ⟨pre_g.drop cb_in.length, h1.symm, by simp; omega⟩
              obtain ⟨pre₂, hcb_eq2, hlen2⟩ := hcb_sp
              cases hdm : dp e_v.node with
              | true =>
                exfalso
                have hmem_g := c.hs.d1_exact e_v.node acc_v (q ++ cs') (cb_in ++ cb) inFn_v hk_v hdm (he_v ▸ hRv_g)
                have hcs_eq_snd : cs_m.map Prod.snd = (q ++ cs').map Prod.snd := by
                  have hmem_e : (e_v.node, (q ++ cs').map Prod.snd) ∈ eraseBinders (cb_in ++ cb) :=
                    List.mem_map.mpr ⟨(e_v.node, q ++ cs'), hmem_g, rfl⟩
                  obtain ⟨p1, p2, hp12⟩ := List.append_of_mem hmem_e
                  have hlu_ex := lookupBinder_of_exact_nodup (hp12 ▸ hnd_g)
                  rw [← hp12, hlu_v'] at hlu_ex
                  have hlen_p1 : p1.length = pre_g.length := by have := Option.some.inj hlu_ex; omega
                  have h1 : eraseBinders (cb_in ++ cb) = eraseBinders pre_g ++
                      (e_v.node, cs_m.map Prod.snd) :: eraseBinders suf_g := by
                    rw [hcb_eq_g]; simp [eraseBinders]
                  rw [h1] at hp12
                  have hlen_eq : (eraseBinders pre_g).length = p1.length := by simp [eraseBinders, hlen_p1]
                  exact (Prod.mk.inj (List.cons.inj (List.append_inj hp12 hlen_eq).2).1).2
                have hcs_eq : cs_m = q ++ cs' := by
                  have h1 : (e_v.node, cs_m) ∈ cb_in ++ cb := by rw [hcb_eq_g]; simp
                  have hinj : ∀ {xs : List (NodeId × List (Nat × Bool))} {x y},
                      (xs.map (fun p => (p.1, p.2.map Prod.snd))).Nodup →
                      x ∈ xs → y ∈ xs → (x.1, x.2.map Prod.snd) = (y.1, y.2.map Prod.snd) → x = y := by
                    intro xs; induction xs with
                    | nil => intro _ _ _ h; cases h
                    | cons hd tl ih =>
                      intro x y hnd hx hy hf
                      simp only [List.map_cons, List.nodup_cons] at hnd
                      rcases List.mem_cons.mp hx with rfl | hxt <;> rcases List.mem_cons.mp hy with rfl | hyt
                      · rfl
                      · exfalso; exact hnd.1 (hf ▸ List.mem_map.mpr ⟨y, hyt, rfl⟩)
                      · exfalso; exact hnd.1 (hf.symm ▸ List.mem_map.mpr ⟨x, hxt, rfl⟩)
                      · exact ih hnd.2 hxt hyt hf
                  exact (Prod.mk.inj (hinj hnd_g h1 hmem_g (by simp [hcs_eq_snd]))).2
                have hmem_cb : (e_v.node, q ++ cs') ∈ cb := by rw [hcb_eq2, ← hcs_eq]; simp
                obtain ⟨_, _, acc_m, cb_m, inFn_m, _, hRmp, hsub_ma⟩ := el_global_suffix hRa e_v.node (q ++ cs') hmem_cb
                exact c.hs.d1_conf e_v.node acc_m (q ++ cs') cb_m inFn_m ⟨a, .aux1⟩ acc' cs' cb inFn
                  acc_v (cb_in ++ cb) inFn_v hk_v hdm hRmp hsub_ma (c.samed.trans hdpl)
                  (RBSub.trans (RBSub.app_arg .refl c.ha rfl) (he_v ▸ hsub_v))
              | false =>
                have hcb'_full : eraseBinders cb_in' ++ eraseBinders pref ++ eraseBinders cb =
                    (eraseBinders cb_in' ++ eraseBinders pref ++ eraseBinders pre₂) ++
                      (e_v.node, cs_m.map Prod.snd) :: eraseBinders suf_g := by
                  rw [hcb_eq2]; simp [eraseBinders, List.append_assoc]
                rw [hcb'_full]
                have hnot_pre' : e_v.node ∉ (eraseBinders cb_in' ++ eraseBinders pref ++ eraseBinders pre₂).map Prod.fst := by
                  intro hm
                  have hmem_p : e_v.node ∈ (cb_in' ++ pref ++ pre₂).map Prod.fst := by
                    simpa [eraseBinders, List.map_append, List.map_map] using hm
                  obtain ⟨⟨n, st⟩, hst, hnf⟩ := List.mem_map.mp hmem_p
                  simp only at hnf; subst n
                  obtain ⟨p1, p2, hp12⟩ := List.append_of_mem hst
                  have hcb_split' : cb_in' ++ pref ++ cb = p1 ++ (e_v.node, st) :: p2 ++ (e_v.node, cs_m) :: suf_g :=
                    calc cb_in' ++ pref ++ cb
                        = (cb_in' ++ pref ++ pre₂) ++ (e_v.node, cs_m) :: suf_g := by
                            rw [hcb_eq2]; simp only [List.append_assoc]
                      _ = p1 ++ (e_v.node, st) :: p2 ++ (e_v.node, cs_m) :: suf_g := by
                            rw [hp12]
                  exact d0_lam_cb'_unique c hk' hdm hRv' hcb_split'
                have hnot_suf' : e_v.node ∉ (eraseBinders suf_g).map Prod.fst := by
                  intro hm
                  have hmem_s : e_v.node ∈ suf_g.map Prod.fst := by simpa [eraseBinders, List.map_map] using hm
                  obtain ⟨⟨n, st⟩, hst, hnf⟩ := List.mem_map.mp hmem_s
                  simp only at hnf; subst n
                  obtain ⟨p1, p2, hp12⟩ := List.append_of_mem hst
                  have hcb_split' : cb_in' ++ pref ++ cb =
                      (cb_in' ++ pref ++ pre₂) ++ (e_v.node, cs_m) :: p1 ++ (e_v.node, st) :: p2 := by
                    rw [hcb_eq2, hp12]; simp [List.append_assoc]
                  exact d0_lam_cb'_unique c hk' hdm hRv' hcb_split'
                have hmem_cb : (e_v.node, cs_m) ∈ cb := by rw [hcb_eq2]; simp
                obtain ⟨_, _, acc_m, cb_m, inFn_m, _, hRmp, hsub_ma⟩ := el_global_suffix hRa e_v.node cs_m hmem_cb
                obtain ⟨pfx_a, hpfx_a⟩ := c.hs.d0_balanced_lam e_v.node acc_m cs_m cb_m inFn_m
                  ⟨a, .aux1⟩ acc' cs' cb inFn hk_v hdm hRmp hsub_ma
                have hsuf' : (cs_m.map Prod.snd).isSuffixOf ((q ++ extra ++ cs').map Prod.snd) = true := by
                  rw [hpfx_a]; simp [List.isSuffixOf, List.append_assoc]
                rw [lookupBinder_of_unique_key hnot_pre' hnot_suf' hsuf']
                simp only [List.length_append, eraseBinders, List.length_map, hlen]
                congr 1; omega
          · -- `happ`:
            intro e_v acc_v q inL inL' ⟨cb_in, cb_in', inFn_v, acc_v', inFn_v', hinL, hinL', hlen, hsp, hsub_v, hRv'⟩ hk' hp_v
            subst hinL hinL'
            obtain ⟨he1, he2, hkeq⟩ := c.live (i := e_v.node) (by rw [hk']; decide)
            have hk_v : g.kindOf e_v.node = .app := hkeq.symm.trans hk'
            have hact_v := (RBReach.active_pol c.wf c.pol (RBSub.trans hRa (RBSub.trans (RBSub.app_arg .refl c.ha rfl) hsub_v))).1
            have hxp_v : g.Active ⟨e_v.node, .prin⟩ := ⟨hact_v.1, by simp [hk_v, NodeKind.hasPort]⟩
            have hxa_v : g.Active ⟨e_v.node, .aux2⟩ := ⟨hact_v.1, by simp [hk_v, NodeKind.hasPort]⟩
            have hsf := RBSub.app_fn hsub_v hk_v hp_v
            have hsa := RBSub.app_arg hsub_v hk_v hp_v
            obtain ⟨_, _, hget_f, hw_f⟩ := d0_arg_wire_untouched c hdpl hRa hxp_v he1 he2 (by simp [epPol, hk_v]) hsf
            obtain ⟨_, _, hget_a, hw_a⟩ := d0_arg_wire_untouched c hdpl hRa hxa_v he1 he2 (by simp [epPol, hk_v]) hsa
            have hsf' := RBSub.app_fn hRv' hk' hp_v
            have hsa' := RBSub.app_arg hRv' hk' hp_v
            rw [hget_f, hw_f] at hsf' ⊢
            rw [hget_a, hw_a] at hsa' ⊢
            exact ⟨⟨cb_in, cb_in', true, _, true, rfl, rfl, hlen, hsp, hsf, hsf'⟩,
                   ⟨cb_in, cb_in', false, _, false, rfl, rfl, hlen, hsp, hsa, hsa'⟩⟩
          · -- `hfaux`:
            intro e_v acc_v q inL inL' b ⟨cb_in, cb_in', inFn_v, acc_v', inFn_v', hinL, hinL', hlen, hsp, hsub_v, hRv'⟩ hk' hp_v hn_v
            subst hinL hinL'
            obtain ⟨he1, he2, hkeq⟩ := c.live (i := e_v.node) (by rw [hk']; decide)
            have hk_v : g.kindOf e_v.node = .fan := hkeq.symm.trans hk'
            have hpf_v : e_v.port = .aux1 ∨ e_v.port = .aux2 := by cases b <;> simp [bp] at hp_v <;> simp [hp_v]
            have hn_ext : color e_v.node ∉ extra.map Prod.fst :=
              d0_extra_disjoint_arg c hdpl hRa hRl1 hlook_l rfl hsub_v hk_v hpf_v
            have hn_v' : color e_v.node ∉ (q ++ extra ++ cs').map Prod.fst := by
              simp only [List.map_append, List.mem_append, not_or] at hn_v ⊢
              exact ⟨⟨hn_v.1, hn_ext⟩, hn_v.2⟩
            obtain ⟨hact_v, hpol_v⟩ := RBReach.active_pol c.wf c.pol (RBSub.trans hRa (RBSub.trans (RBSub.app_arg .refl c.ha rfl) hsub_v))
            have hd_v : d e_v.node = true := by
              unfold epPol at hpol_v; cases b <;> simp [bp] at hp_v <;> rw [hk_v, hp_v] at hpol_v <;> exact hpol_v
            have hxp_v : g.Active ⟨e_v.node, .prin⟩ := ⟨hact_v.1, by simp [hk_v, NodeKind.hasPort]⟩
            cases b with
            | false =>
              simp only [bp_false] at hp_v
              have hstep_g := RBSub.fan_aux1 hsub_v hk_v hp_v hn_v
              obtain ⟨_, _, hget_v, hw_v⟩ := d0_arg_wire_untouched c hdpl hRa hxp_v he1 he2 (by simp [epPol, hk_v, hd_v]) hstep_g
              have hstep_g' := RBSub.fan_aux1 hRv' hk' hp_v hn_v'
              rw [hget_v, hw_v] at hstep_g' ⊢
              exact ⟨hn_ext, cb_in, cb_in', inFn_v, _, inFn_v', rfl, rfl, hlen, hsp, hstep_g, hstep_g'⟩
            | true =>
              simp only [bp_true] at hp_v
              have hstep_g := RBSub.fan_aux2 hsub_v hk_v hp_v hn_v
              obtain ⟨_, _, hget_v, hw_v⟩ := d0_arg_wire_untouched c hdpl hRa hxp_v he1 he2 (by simp [epPol, hk_v, hd_v]) hstep_g
              have hstep_g' := RBSub.fan_aux2 hRv' hk' hp_v hn_v'
              rw [hget_v, hw_v] at hstep_g' ⊢
              exact ⟨hn_ext, cb_in, cb_in', inFn_v, _, inFn_v', rfl, rfl, hlen, hsp, hstep_g, hstep_g'⟩
          · -- `hfprin`:
            intro e_v acc_v q inL inL' col cs_t b
              ⟨cb_in, cb_in', inFn_v, acc_v', inFn_v', hinL, hinL', hlen, hsp, hsub_v, hRv'⟩ hk' hp_v hc_v hq_eq
            subst hinL hinL'
            obtain ⟨he1, he2, hkeq⟩ := c.live (i := e_v.node) (by rw [hk']; decide)
            have hk_v : g.kindOf e_v.node = .fan := hkeq.symm.trans hk'
            have hqne := d0_arg_fan_prin_nonempty c hdpl hRa hsub_v hk_v hp_v
            cases q with
            | nil => exact absurd rfl hqne
            | cons hdq q' =>
              simp only [List.cons_append, List.cons.injEq] at hq_eq
              obtain ⟨rfl, _⟩ := hq_eq
              obtain ⟨hact_v, hpol_v⟩ := RBReach.active_pol c.wf c.pol (RBSub.trans hRa (RBSub.trans (RBSub.app_arg .refl c.ha rfl) hsub_v))
              have hd_v : d e_v.node = false := by
                unfold epPol at hpol_v; rw [hk_v, hp_v] at hpol_v
                revert hpol_v; cases d e_v.node <;> simp
              cases b with
              | false =>
                simp only [bp_false]
                have hxa_v : g.Active ⟨e_v.node, .aux1⟩ := ⟨hact_v.1, by simp [hk_v, NodeKind.hasPort]⟩
                have hstep_g := RBSub.fan_prin_false hsub_v hk_v hp_v hc_v
                obtain ⟨_, _, hget_v, hw_v⟩ := d0_arg_wire_untouched c hdpl hRa hxa_v he1 he2 (by simp [epPol, hk_v, hd_v]) hstep_g
                have hstep_g' := RBSub.fan_prin_false hRv' hk' hp_v hc_v
                rw [hget_v, hw_v] at hstep_g' ⊢
                exact ⟨q', rfl, cb_in, cb_in', inFn_v, _, inFn_v', rfl, rfl, hlen, hsp, hstep_g, hstep_g'⟩
              | true =>
                simp only [bp_true]
                have hxa_v : g.Active ⟨e_v.node, .aux2⟩ := ⟨hact_v.1, by simp [hk_v, NodeKind.hasPort]⟩
                have hstep_g := RBSub.fan_prin_true hsub_v hk_v hp_v hc_v
                obtain ⟨_, _, hget_v, hw_v⟩ := d0_arg_wire_untouched c hdpl hRa hxa_v he1 he2 (by simp [epPol, hk_v, hd_v]) hstep_g
                have hstep_g' := RBSub.fan_prin_true hRv' hk' hp_v hc_v
                rw [hget_v, hw_v] at hstep_g' ⊢
                exact ⟨q', rfl, cb_in, cb_in', inFn_v, _, inFn_v', rfl, rfl, hlen, hsp, hstep_g, hstep_g'⟩
      rw [hterm_eq]
      exact ihfn.2.2.2 rfl rfl henv'
    · intro he; rw [he] at hk; simp [c.hl] at hk
    · intro he; rw [he] at hp; cases hp
  | @fan_aux1 e' acc' cs' bs' t' hk hp hn hrec ih =>
    subst hbs
    obtain ⟨hact, hpol⟩ := RBReach.active_pol c.wf c.pol hR
    have hstep := RBSub.fan_aux1 hR hk hp hn
    have iht := ih hstep rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro he1 he2 cb' ρ P inFn' henv hR'
      have hk' : (g.stepAppLam a l).kindOf e'.node = .fan := by rw [c.kind' he1 he2]; exact hk
      have hd : d e'.node = true := by unfold epPol at hpol; rw [hk, hp] at hpol; exact hpol
      have hxp : g.Active ⟨e'.node, .prin⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
      refine .fan_aux1 hk' hp hn ?_
      exact depart c (P := P) (A := acc') hxp he1 he2 (by simp [epPol, hk, hd]) iht henv
        (RBSub.fan_aux1 hR' hk' hp hn)
    · intro he; rw [he] at hk; simp [c.ha] at hk
    · intro he; rw [he] at hk; simp [c.hl] at hk
    · intro he; rw [he] at hk; simp [c.hl] at hk
  | @fan_aux2 e' acc' cs' bs' t' hk hp hn hrec ih =>
    subst hbs
    obtain ⟨hact, hpol⟩ := RBReach.active_pol c.wf c.pol hR
    have hstep := RBSub.fan_aux2 hR hk hp hn
    have iht := ih hstep rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro he1 he2 cb' ρ P inFn' henv hR'
      have hk' : (g.stepAppLam a l).kindOf e'.node = .fan := by rw [c.kind' he1 he2]; exact hk
      have hd : d e'.node = true := by unfold epPol at hpol; rw [hk, hp] at hpol; exact hpol
      have hxp : g.Active ⟨e'.node, .prin⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
      refine .fan_aux2 hk' hp hn ?_
      exact depart c (P := P) (A := acc') hxp he1 he2 (by simp [epPol, hk, hd]) iht henv
        (RBSub.fan_aux2 hR' hk' hp hn)
    · intro he; rw [he] at hk; simp [c.ha] at hk
    · intro he; rw [he] at hk; simp [c.hl] at hk
    · intro he; rw [he] at hk; simp [c.hl] at hk
  | @fan_prin_false e' acc' col cs' bs' t' hk hp hc hrec ih =>
    subst hbs
    obtain ⟨hact, hpol⟩ := RBReach.active_pol c.wf c.pol hR
    have hstep := RBSub.fan_prin_false hR hk hp hc
    have iht := ih hstep rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro he1 he2 cb' ρ P inFn' henv hR'
      have hk' : (g.stepAppLam a l).kindOf e'.node = .fan := by rw [c.kind' he1 he2]; exact hk
      have hd : d e'.node = false := by
        unfold epPol at hpol; rw [hk, hp] at hpol
        revert hpol; cases d e'.node <;> simp
      have hxa : g.Active ⟨e'.node, .aux1⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
      refine .fan_prin_false hk' hp hc ?_
      exact depart c (P := P) (A := acc') hxa he1 he2 (by simp [epPol, hk, hd]) iht henv
        (RBSub.fan_prin_false hR' hk' hp hc)
    · intro he; rw [he] at hk; simp [c.ha] at hk
    · intro he; rw [he] at hk; simp [c.hl] at hk
    · intro he; rw [he] at hk; simp [c.hl] at hk
  | @fan_prin_true e' acc' col cs' bs' t' hk hp hc hrec ih =>
    subst hbs
    obtain ⟨hact, hpol⟩ := RBReach.active_pol c.wf c.pol hR
    have hstep := RBSub.fan_prin_true hR hk hp hc
    have iht := ih hstep rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro he1 he2 cb' ρ P inFn' henv hR'
      have hk' : (g.stepAppLam a l).kindOf e'.node = .fan := by rw [c.kind' he1 he2]; exact hk
      have hd : d e'.node = false := by
        unfold epPol at hpol; rw [hk, hp] at hpol
        revert hpol; cases d e'.node <;> simp
      have hxa : g.Active ⟨e'.node, .aux2⟩ := ⟨hact.1, by simp [hk, NodeKind.hasPort]⟩
      refine .fan_prin_true hk' hp hc ?_
      exact depart c (P := P) (A := acc') hxa he1 he2 (by simp [epPol, hk, hd]) iht henv
        (RBSub.fan_prin_true hR' hk' hp hc)
    · intro he; rw [he] at hk; simp [c.ha] at hk
    · intro he; rw [he] at hk; simp [c.hl] at hk
    · intro he; rw [he] at hk; simp [c.hl] at hk

end Forward

end AL

/-- **`EAL1State` is preserved by `@-λ` β-contraction (`stepAppLam`)**, advancing `u` to
`LTerm.lFullStep (wlab ⟨a, .prin⟩) u` and `Done` to `wlab ⟨a, .prin⟩ :: Done`! -/
theorem EAL1State.stepAppLam {g : Net} {K : Nat} {d dp : NodeId → Bool}
    {ty : Endpoint → PortType} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {u : LTerm} {Done : List Label}
    (hs : EAL1State g K d dp ty color wlab u Done)
    {a l : NodeId} (ha : g.kindOf a = .app) (hl : g.kindOf l = .lam)
    (hne : a ≠ l) (hpr : g.get ⟨a, .prin⟩ = ⟨l, .prin⟩)
    (hReach_a : ∃ acc cs cb inFn, RBReach g color wlab ⟨a, .aux1⟩ acc cs cb inFn) :
    EAL1State (g.stepAppLam a l) K d dp ty color
      (AL.wlabAL g d wlab (wlab ⟨a, .prin⟩) a l)
      (LTerm.lFullStep (wlab ⟨a, .prin⟩) u)
      (wlab ⟨a, .prin⟩ :: Done) := by
  let c : AL.Ctx g K d dp ty color wlab u Done a l := ⟨hs, ha, hl, hne, hpr, hReach_a⟩
  have hrb' : LReadbackIn (g.stepAppLam a l) color (AL.wlabAL g d wlab c.α a l)
      ((g.stepAppLam a l).get ⟨0, .prin⟩) (AL.wlabAL g d wlab c.α a l ⟨0, .prin⟩) [] []
      (LTerm.lFullStep c.α u) := by
    have hmot := AL.forward c .refl hs.readback
    have hdep := AL.depart c (P := []) (A := []) c.rootA c.root_ne_a c.root_ne_l c.root_neg
      hmot .nil (by simpa using RBSub.refl)
    simpa [AL.substEnvE_nil, eraseBinders, LTerm.addLabel_nil] using hdep
  exact
    { wf := c.wf'
      pol := c.pol'
      typed := c.typed'
      color_lt := AL.f_color_lt c
      wlab_symm := c.f_wlab_symm
      readback := hrb'
      wellLabeled := c.wl'
      d1_exact := AL.f_d1_exact c
      d1_conf := AL.f_d1_conf c
      d0_balanced_lam := AL.f_d0_lam c
      d0_balanced_app := AL.f_d0_app c
      inside_or_outside := AL.f_io c
      fn_lam_unique := AL.f_fn_lam c
      fn_fan_disjoint := AL.f_fn_fan c
      cofan_disjoint := AL.f_cofan c
      fan_no_zero_cycle := AL.f_fan_zero c }

end EAL1
end LambdaEval
