import LambdaEval.Proofs.EAL1.InitState

/-!
# `EAL1State` Simulation, Part 1: Fan–Fan Annihilation (`stepFanFan`)

Preservation of the complete ghost invariant `EAL1State` under the `Δ`–`Δ` annihilation rule
`stepFanFan f₁ f₂`, where `f₁` is the `fan+` reached along the readback spine (`d f₁ = true`) and
`f₂` is its `fan-` partner (`d f₂ = false`).

The only ghost component that changes is the wire labelling `wlab`: every new wire produced by
`annihilate2` (an external endpoint `x` re-wired across the annihilated quad to `follow … 2 x`)
receives the concatenation of the labels along the old path, computed by `followLab`, the
label-accumulating twin of `follow`. All other ghosts (`K`, `d`, `dp`, `ty`, `color`, `u`,
`Done`) are unchanged.

Main ingredients:
1. `FF.noLoop`: a finite readback derivation never enters a quad cycle (`f₂.aux_b` wired back
   into `f₁`), so `follow … 2` always exits the quad.
2. `FF.forward`: every `LReadbackIn g` derivation transports to `LReadbackIn g'` (forward
   simulation), hence the `readback` field is preserved with the *same* labelled term `u`.
-/

namespace LambdaEval
namespace EAL1
open Net

namespace FF

/-- Branch-indexed auxiliary port (`false ↦ aux1`, `true ↦ aux2`), matching `fan_aux1/2`. -/
def bp (b : Bool) : Port := if b then .aux2 else .aux1

@[simp] theorem bp_false : bp false = .aux1 := rfl
@[simp] theorem bp_true : bp true = .aux2 := rfl

/-- The quad of `stepFanFan f₁ f₂`: `{f₁.aux1, f₁.aux2, f₂.aux1, f₂.aux2}`. -/
abbrev Q (f₁ f₂ : NodeId) : Endpoint → Bool :=
  inQuad ⟨f₁, .aux1⟩ ⟨f₁, .aux2⟩ ⟨f₂, .aux1⟩ ⟨f₂, .aux2⟩

/-- The internal involution `f₁.aux_b ↔ f₂.aux_b`. -/
abbrev τ (f₁ f₂ : NodeId) : Endpoint → Endpoint :=
  pairInv ⟨f₁, .aux1⟩ ⟨f₁, .aux2⟩ ⟨f₂, .aux1⟩ ⟨f₂, .aux2⟩

/-- Label-accumulating twin of `follow`: the concatenation of the hop labels collected while
`follow σ inI τ` passes through internal endpoints. -/
def followLab (σ : Endpoint → Endpoint) (inI : Endpoint → Bool) (τ : Endpoint → Endpoint)
    (hop : Endpoint → Label) : Nat → Endpoint → Label
  | 0, _ => []
  | n + 1, x => if inI (σ x) then hop (σ x) ++ followLab σ inI τ hop n (τ (σ x)) else []

/-- Label of one pass `f₁.aux_b → f₁.prin → f₂.prin → f₂.aux_b` (departing `f₂.aux_b`). -/
def hop (wlab : Endpoint → Label) (f₁ f₂ : NodeId) (y : Endpoint) : Label :=
  wlab ⟨f₁, .prin⟩ ++ wlab (τ f₁ f₂ y)

/-- `follow` across the quad of `stepFanFan f₁ f₂` in `g`. -/
abbrev fol (g : Net) (f₁ f₂ : NodeId) : Nat → Endpoint → Endpoint :=
  follow g.get (Q f₁ f₂) (τ f₁ f₂)

/-- `followLab` across the quad of `stepFanFan f₁ f₂` in `g`. -/
abbrev FL (g : Net) (wlab : Endpoint → Label) (f₁ f₂ : NodeId) : Nat → Endpoint → Label :=
  followLab g.get (Q f₁ f₂) (τ f₁ f₂) (hop wlab f₁ f₂)

/-- Updated wire labels after `stepFanFan f₁ f₂`: a re-wired external endpoint receives the
label of the whole old path, read from its negative (departure) end. -/
def wlabFF (g : Net) (d : NodeId → Bool) (wlab : Endpoint → Label) (f₁ f₂ : NodeId) :
    Endpoint → Label := fun e =>
  if Q f₁ f₂ (g.get e) then
    if epPol g d e = false then wlab e ++ FL g wlab f₁ f₂ 2 e
    else wlab (fol g f₁ f₂ 2 e) ++ FL g wlab f₁ f₂ 2 (fol g f₁ f₂ 2 e)
  else wlab e

theorem follow_succ (σ : Endpoint → Endpoint) (inI : Endpoint → Bool) (τ : Endpoint → Endpoint)
    (n : Nat) (x : Endpoint) :
    follow σ inI τ (n + 1) x = if inI (σ x) then follow σ inI τ n (τ (σ x)) else σ x := rfl

theorem follow_zero (σ : Endpoint → Endpoint) (inI : Endpoint → Bool) (τ : Endpoint → Endpoint)
    (x : Endpoint) : follow σ inI τ 0 x = σ x := rfl

theorem followLab_succ (σ : Endpoint → Endpoint) (inI : Endpoint → Bool)
    (τ : Endpoint → Endpoint) (hop : Endpoint → Label) (n : Nat) (x : Endpoint) :
    followLab σ inI τ hop (n + 1) x =
      if inI (σ x) then hop (σ x) ++ followLab σ inI τ hop n (τ (σ x)) else [] := rfl

theorem followLab_zero (σ : Endpoint → Endpoint) (inI : Endpoint → Bool)
    (τ : Endpoint → Endpoint) (hop : Endpoint → Label) (x : Endpoint) :
    followLab σ inI τ hop 0 x = [] := rfl

theorem Q_iff {f₁ f₂ : NodeId} {z : Endpoint} :
    Q f₁ f₂ z = true ↔ ∃ b, z = ⟨f₁, bp b⟩ ∨ z = ⟨f₂, bp b⟩ := by
  constructor
  · intro h
    simp only [Q, inQuad, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ((h | h) | h) | h
    · exact ⟨false, Or.inl h⟩
    · exact ⟨true, Or.inl h⟩
    · exact ⟨false, Or.inr h⟩
    · exact ⟨true, Or.inr h⟩
  · rintro ⟨b, h | h⟩ <;> cases b <;> simp [Q, inQuad, h]

theorem Q_p (f₁ f₂ : NodeId) (b : Bool) : Q f₁ f₂ ⟨f₁, bp b⟩ = true :=
  Q_iff.mpr ⟨b, Or.inl rfl⟩

theorem Q_q (f₁ f₂ : NodeId) (b : Bool) : Q f₁ f₂ ⟨f₂, bp b⟩ = true :=
  Q_iff.mpr ⟨b, Or.inr rfl⟩

theorem Q_false_of_node {f₁ f₂ : NodeId} {z : Endpoint} (h1 : z.node ≠ f₁) (h2 : z.node ≠ f₂) :
    Q f₁ f₂ z = false := by
  cases hq : Q f₁ f₂ z
  · rfl
  · obtain ⟨b, h | h⟩ := Q_iff.mp hq
    · exact absurd (by rw [h]) h1
    · exact absurd (by rw [h]) h2

theorem τ_p {f₁ f₂ : NodeId} (hne : f₁ ≠ f₂) (b : Bool) :
    τ f₁ f₂ ⟨f₁, bp b⟩ = ⟨f₂, bp b⟩ := by
  cases b <;> simp [τ, pairInv, hne]

theorem hop_p (wlab : Endpoint → Label) {f₁ f₂ : NodeId} (hne : f₁ ≠ f₂) (b : Bool) :
    hop wlab f₁ f₂ ⟨f₁, bp b⟩ = wlab ⟨f₁, .prin⟩ ++ wlab ⟨f₂, bp b⟩ := by
  simp [hop, τ_p hne]

/-! ## Context of a `stepFanFan` step -/

/-- Hypotheses on an active `fan+`/`fan-` pair fired by the needed strategy. -/
structure Ctx (g : Net) (d : NodeId → Bool) (f₁ f₂ : NodeId) : Prop where
  wf : g.WellFormed
  pol : PolNet g d
  hf₁ : g.kindOf f₁ = .fan
  hf₂ : g.kindOf f₂ = .fan
  ne : f₁ ≠ f₂
  pr : g.get ⟨f₁, .prin⟩ = ⟨f₂, .prin⟩
  d₁ : d f₁ = true
  d₂ : d f₂ = false

namespace Ctx

variable {g : Net} {d : NodeId → Bool} {f₁ f₂ : NodeId}

theorem lt₁ (c : Ctx g d f₁ f₂) : f₁ < g.nodes.length :=
  c.wf.active_of_kindOf_ne_dead (by rw [c.hf₁]; decide)

theorem lt₂ (c : Ctx g d f₁ f₂) : f₂ < g.nodes.length :=
  c.wf.active_of_kindOf_ne_dead (by rw [c.hf₂]; decide)

theorem act₁ (c : Ctx g d f₁ f₂) (p : Port) : g.Active ⟨f₁, p⟩ :=
  ⟨c.lt₁, by cases p <;> simp [c.hf₁, NodeKind.hasPort]⟩

theorem act₂ (c : Ctx g d f₁ f₂) (p : Port) : g.Active ⟨f₂, p⟩ :=
  ⟨c.lt₂, by cases p <;> simp [c.hf₂, NodeKind.hasPort]⟩

theorem pr' (c : Ctx g d f₁ f₂) : g.get ⟨f₂, .prin⟩ = ⟨f₁, .prin⟩ := by
  have := c.wf.symm ⟨f₁, .prin⟩ (c.act₁ .prin); rwa [c.pr] at this

theorem pol_p (c : Ctx g d f₁ f₂) (b : Bool) : epPol g d ⟨f₁, bp b⟩ = true := by
  cases b <;> simp [epPol, c.hf₁, c.d₁]

theorem pol_q (c : Ctx g d f₁ f₂) (b : Bool) : epPol g d ⟨f₂, bp b⟩ = false := by
  cases b <;> simp [epPol, c.hf₂, c.d₂]

theorem pol_prin₂ (c : Ctx g d f₁ f₂) : epPol g d ⟨f₂, .prin⟩ = true := by
  simp [epPol, c.hf₂, c.d₂]

/-- `g.get` is injective on active endpoints. -/
theorem get_inj (c : Ctx g d f₁ f₂) {x y : Endpoint} (hx : g.Active x) (hy : g.Active y)
    (h : g.get x = g.get y) : x = y := by
  rw [← c.wf.symm x hx, ← c.wf.symm y hy, h]

/-- The target of an active negative endpoint is positive. -/
theorem pol_target (c : Ctx g d f₁ f₂) {x : Endpoint} (hx : g.Active x)
    (hneg : epPol g d x = false) : epPol g d (g.get x) = true := by
  rw [c.pol x hx, hneg]; rfl

/-- A positive quad endpoint is an aux port of `f₁`. -/
theorem quad_pos (c : Ctx g d f₁ f₂) {z : Endpoint} (hq : Q f₁ f₂ z = true)
    (hp : epPol g d z = true) : ∃ b, z = ⟨f₁, bp b⟩ := by
  obtain ⟨b, h | h⟩ := Q_iff.mp hq
  · exact ⟨b, h⟩
  · subst h; rw [c.pol_q] at hp; cases hp

/-- An endpoint outside the quad and distinct from both principal ports lies outside `{f₁, f₂}`. -/
theorem outside_of_Q_false {z : Endpoint} (hq : Q f₁ f₂ z = false)
    (hz1 : z ≠ ⟨f₁, .prin⟩) (hz2 : z ≠ ⟨f₂, .prin⟩) : z.node ≠ f₁ ∧ z.node ≠ f₂ := by
  obtain ⟨n, pt⟩ := z
  constructor
  · intro hn
    simp only at hn
    cases pt with
    | prin => exact hz1 (by rw [hn])
    | aux1 => rw [hn] at hq; have := Q_p f₁ f₂ false; simp only [bp_false] at this; rw [this] at hq; cases hq
    | aux2 => rw [hn] at hq; have := Q_p f₁ f₂ true; simp only [bp_true] at this; rw [this] at hq; cases hq
  · intro hn
    simp only at hn
    cases pt with
    | prin => exact hz2 (by rw [hn])
    | aux1 => rw [hn] at hq; have := Q_q f₁ f₂ false; simp only [bp_false] at this; rw [this] at hq; cases hq
    | aux2 => rw [hn] at hq; have := Q_q f₁ f₂ true; simp only [bp_true] at this; rw [this] at hq; cases hq

/-- Only `f₂.prin` points to `f₁.prin`, and only `f₁.prin` points to `f₂.prin`. -/
theorem get_ne_prin (c : Ctx g d f₁ f₂) {x : Endpoint} (hx : g.Active x) :
    (x ≠ ⟨f₂, .prin⟩ → g.get x ≠ ⟨f₁, .prin⟩) ∧ (x ≠ ⟨f₁, .prin⟩ → g.get x ≠ ⟨f₂, .prin⟩) := by
  constructor
  · intro hne h
    have := c.wf.symm x hx; rw [h, c.pr] at this; exact hne this.symm
  · intro hne h
    have := c.wf.symm x hx; rw [h, c.pr'] at this; exact hne this.symm

/-- The target of an active endpoint outside `{f₁, f₂}`, when not in the quad, is outside too. -/
theorem target_outside (c : Ctx g d f₁ f₂) {x : Endpoint} (hx : g.Active x)
    (h1 : x.node ≠ f₁) (h2 : x.node ≠ f₂) (hq : Q f₁ f₂ (g.get x) = false) :
    (g.get x).node ≠ f₁ ∧ (g.get x).node ≠ f₂ :=
  outside_of_Q_false hq ((c.get_ne_prin hx).1 (fun h => h2 (by rw [h])))
    ((c.get_ne_prin hx).2 (fun h => h1 (by rw [h])))

/-- The target of `f₂.aux_b`, when not in the quad, is outside `{f₁, f₂}`. -/
theorem target_outside_q (c : Ctx g d f₁ f₂) (b : Bool)
    (hq : Q f₁ f₂ (g.get ⟨f₂, bp b⟩) = false) :
    (g.get ⟨f₂, bp b⟩).node ≠ f₁ ∧ (g.get ⟨f₂, bp b⟩).node ≠ f₂ :=
  outside_of_Q_false hq
    ((c.get_ne_prin (c.act₂ _)).1 (fun h => by cases b <;> simp [bp] at h))
    ((c.get_ne_prin (c.act₂ _)).2 (fun h => by simp at h; exact c.ne h.1.symm))

/-- The `AnnihSpec` of the step. -/
def spec (c : Ctx g d f₁ f₂) : AnnihSpec g (g.stepFanFan f₁ f₂) f₁ f₂ :=
  annihilate2_spec c.wf c.ne (Or.inr (Or.inr c.hf₁)) (Or.inr (Or.inr c.hf₂)) c.pr
    (p1 := ⟨f₁, .aux1⟩) (p2 := ⟨f₁, .aux2⟩) (q1 := ⟨f₂, .aux1⟩) (q2 := ⟨f₂, .aux2⟩)
    (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)

theorem kind' (c : Ctx g d f₁ f₂) {i : NodeId} (h1 : i ≠ f₁) (h2 : i ≠ f₂) :
    (g.stepFanFan f₁ f₂).kindOf i = g.kindOf i := by
  rw [c.spec.kind_eq i]; simp [h1, h2]

theorem active' (c : Ctx g d f₁ f₂) {e : Endpoint} :
    (g.stepFanFan f₁ f₂).Active e ↔ (e.node ≠ f₁ ∧ e.node ≠ f₂ ∧ g.Active e) :=
  c.spec.active_iff e

theorem get' (c : Ctx g d f₁ f₂) {e : Endpoint} (he : (g.stepFanFan f₁ f₂).Active e) :
    (g.stepFanFan f₁ f₂).get e = fol g f₁ f₂ 2 e :=
  c.spec.get_eq e he

theorem wf' (c : Ctx g d f₁ f₂) : (g.stepFanFan f₁ f₂).WellFormed :=
  stepFanFan_wellFormed c.wf c.ne c.hf₁ c.hf₂ c.pr

theorem epPol' (c : Ctx g d f₁ f₂) {e : Endpoint} (h1 : e.node ≠ f₁) (h2 : e.node ≠ f₂) :
    epPol (g.stepFanFan f₁ f₂) d e = epPol g d e :=
  epPol_eq_of_kind_dir (c.kind' h1 h2) (fun _ => rfl)

end Ctx

/-! ## Quad cycles never occur inside a finite readback derivation -/

/-- The chain leaving `f₂.aux_b` re-enters the quad twice (a self-loop or a cross 2-cycle). -/
def Loop (g : Net) (f₁ f₂ : NodeId) (b : Bool) : Prop :=
  ∃ k, g.get ⟨f₂, bp b⟩ = ⟨f₁, bp k⟩ ∧ ∃ k', g.get ⟨f₂, bp k⟩ = ⟨f₁, bp k'⟩

theorem Loop.next {g : Net} {d : NodeId → Bool} {f₁ f₂ : NodeId} (c : Ctx g d f₁ f₂)
    {b k : Bool} (hl : Loop g f₁ f₂ b) (hk : g.get ⟨f₂, bp b⟩ = ⟨f₁, bp k⟩) :
    Loop g f₁ f₂ k := by
  obtain ⟨k₀, hk₀, k', hk'⟩ := hl
  have hkk : k₀ = k := by
    rw [hk₀] at hk; cases k₀ <;> cases k <;> simp_all [bp]
  subst hkk
  refine ⟨k', hk', ?_⟩
  by_cases hkb : k₀ = b
  · subst hkb
    have : k' = k₀ := by rw [hk₀] at hk'; cases k' <;> cases k₀ <;> simp_all [bp]
    subst this; exact ⟨k', hk₀⟩
  · have hk'ne : k' ≠ k₀ := by
      intro h; subst h
      have := c.get_inj (c.act₂ (bp b)) (c.act₂ (bp k')) (hk₀.trans hk'.symm)
      apply hkb; cases k' <;> cases b <;> simp_all [bp]
    have hk'b : k' = b := by cases k' <;> cases b <;> cases k₀ <;> simp_all
    subst hk'b; exact ⟨k₀, hk₀⟩

theorem noLoop {g : Net} {d : NodeId → Bool} {f₁ f₂ : NodeId} (c : Ctx g d f₁ f₂)
    {color : NodeId → Nat} {wlab : Endpoint → Label}
    {e acc cs bs u} (h : LReadbackIn g color wlab e acc cs bs u) :
    (∀ b, e = ⟨f₁, bp b⟩ → Loop g f₁ f₂ b → False) ∧
    (∀ col b cs', e = ⟨f₂, .prin⟩ → cs = (col, b) :: cs' → Loop g f₁ f₂ b → False) := by
  induction h with
  | lam_prin hk _ _ _ =>
    refine ⟨fun b he _ => ?_, fun _ _ _ he _ _ => ?_⟩ <;> subst he
    · rw [c.hf₁] at hk; cases hk
    · rw [c.hf₂] at hk; cases hk
  | lam_var hk _ _ =>
    refine ⟨fun b he _ => ?_, fun _ _ _ he _ _ => ?_⟩ <;> subst he
    · rw [c.hf₁] at hk; cases hk
    · rw [c.hf₂] at hk; cases hk
  | app hk _ _ _ _ _ =>
    refine ⟨fun b he _ => ?_, fun _ _ _ he _ _ => ?_⟩ <;> subst he
    · rw [c.hf₁] at hk; cases hk
    · rw [c.hf₂] at hk; cases hk
  | @fan_aux1 e acc cs binders u hk hp _ _ ih =>
    refine ⟨fun b he hl => ?_, fun _ _ _ he _ _ => ?_⟩
    · subst he
      have hb : b = false := by cases b <;> simp_all [bp]
      subst hb
      exact ih.2 _ false cs (by simpa using c.pr) rfl hl
    · subst he; cases hp
  | @fan_aux2 e acc cs binders u hk hp _ _ ih =>
    refine ⟨fun b he hl => ?_, fun _ _ _ he _ _ => ?_⟩
    · subst he
      have hb : b = true := by cases b <;> simp_all [bp]
      subst hb
      exact ih.2 _ true cs (by simpa using c.pr) rfl hl
    · subst he; cases hp
  | @fan_prin_false e acc col cs binders u hk hp _ _ ih =>
    refine ⟨fun b he _ => ?_, fun col' b cs' he hcs hl => ?_⟩
    · subst he; cases b <;> simp [bp] at hp
    · subst he
      simp only [List.cons.injEq, Prod.mk.injEq] at hcs
      obtain ⟨⟨_, hb⟩, _⟩ := hcs
      subst hb
      obtain ⟨k, hk₀, _⟩ := id hl
      exact ih.1 k (by simpa using hk₀) (Loop.next c hl hk₀)
  | @fan_prin_true e acc col cs binders u hk hp _ _ ih =>
    refine ⟨fun b he _ => ?_, fun col' b cs' he hcs hl => ?_⟩
    · subst he; cases b <;> simp [bp] at hp
    · subst he
      simp only [List.cons.injEq, Prod.mk.injEq] at hcs
      obtain ⟨⟨_, hb⟩, _⟩ := hcs
      subst hb
      obtain ⟨k, hk₀, _⟩ := id hl
      exact ih.1 k (by simpa using hk₀) (Loop.next c hl hk₀)

/-! ## Unfolding `fol` / `FL` -/

section Unfold
variable (g : Net) (wlab : Endpoint → Label) (f₁ f₂ : NodeId)

theorem fol_two (x : Endpoint) :
    fol g f₁ f₂ 2 x =
      if Q f₁ f₂ (g.get x) then fol g f₁ f₂ 1 (τ f₁ f₂ (g.get x)) else g.get x := rfl

theorem fol_one (x : Endpoint) :
    fol g f₁ f₂ 1 x =
      if Q f₁ f₂ (g.get x) then g.get (τ f₁ f₂ (g.get x)) else g.get x := rfl

theorem FL_two (x : Endpoint) :
    FL g wlab f₁ f₂ 2 x =
      if Q f₁ f₂ (g.get x) then hop wlab f₁ f₂ (g.get x) ++ FL g wlab f₁ f₂ 1 (τ f₁ f₂ (g.get x))
      else [] := rfl

theorem FL_one (x : Endpoint) :
    FL g wlab f₁ f₂ 1 x =
      if Q f₁ f₂ (g.get x) then hop wlab f₁ f₂ (g.get x) ++ [] else [] := rfl

end Unfold

/-- Crossing the quad from a negative external endpoint `x` whose target is `f₁.aux_b`. -/
theorem fol_FL_of_p {g : Net} {wlab : Endpoint → Label} {f₁ f₂ : NodeId} (hne : f₁ ≠ f₂)
    {x : Endpoint} {b : Bool} (hb : g.get x = ⟨f₁, bp b⟩) :
    fol g f₁ f₂ 2 x = fol g f₁ f₂ 1 ⟨f₂, bp b⟩ ∧
    FL g wlab f₁ f₂ 2 x = hop wlab f₁ f₂ ⟨f₁, bp b⟩ ++ FL g wlab f₁ f₂ 1 ⟨f₂, bp b⟩ := by
  rw [fol_two, FL_two, hb, Q_p, τ_p hne]; exact ⟨rfl, rfl⟩

theorem fol_FL_of_ext {g : Net} {wlab : Endpoint → Label} {f₁ f₂ : NodeId} {n : Nat}
    {x : Endpoint} (hq : Q f₁ f₂ (g.get x) = false) :
    fol g f₁ f₂ (n + 1) x = g.get x ∧ FL g wlab f₁ f₂ (n + 1) x = [] := by
  constructor
  · show (if Q f₁ f₂ (g.get x) then _ else g.get x) = g.get x; rw [hq]; rfl
  · show (if Q f₁ f₂ (g.get x) then _ else []) = []; rw [hq]; rfl

/-! ## Forward simulation of the colored, labeled readback -/

/-- Motive of the forward simulation, guarded by "arrival endpoint is active and positive". -/
def FwdMot (g : Net) (d : NodeId → Bool) (color : NodeId → Nat) (wlab : Endpoint → Label)
    (f₁ f₂ : NodeId) (e : Endpoint) (acc : Label) (cs : List (Nat × Bool))
    (bs : List (NodeId × List Bool)) (u : LTerm) : Prop :=
  g.Active e → epPol g d e = true →
    (e.node ≠ f₁ → e.node ≠ f₂ →
      LReadbackIn (g.stepFanFan f₁ f₂) color (wlabFF g d wlab f₁ f₂) e acc cs bs u) ∧
    (∀ b, e = ⟨f₁, bp b⟩ →
      LReadbackIn (g.stepFanFan f₁ f₂) color (wlabFF g d wlab f₁ f₂)
        (fol g f₁ f₂ 1 ⟨f₂, bp b⟩)
        (acc ++ (hop wlab f₁ f₂ ⟨f₁, bp b⟩ ++ FL g wlab f₁ f₂ 1 ⟨f₂, bp b⟩)) cs bs u) ∧
    (∀ col b cs', e = ⟨f₂, .prin⟩ → cs = (col, b) :: cs' →
      LReadbackIn (g.stepFanFan f₁ f₂) color (wlabFF g d wlab f₁ f₂)
        (fol g f₁ f₂ 1 ⟨f₂, bp b⟩)
        (acc ++ (wlab ⟨f₂, bp b⟩ ++ FL g wlab f₁ f₂ 1 ⟨f₂, bp b⟩)) cs' bs u)

/-- Departing a negative endpoint `x` outside `{f₁, f₂}`: the new wire `x ↦ fol 2 x` carries
`wlabFF x`, the label of the whole old path. -/
theorem depart {g : Net} {d : NodeId → Bool} {f₁ f₂ : NodeId} (c : Ctx g d f₁ f₂)
    {color : NodeId → Nat} {wlab : Endpoint → Label}
    {x : Endpoint} (hx : g.Active x) (h1 : x.node ≠ f₁) (h2 : x.node ≠ f₂)
    (hneg : epPol g d x = false) {P : Label} {cs bs u}
    (hm : FwdMot g d color wlab f₁ f₂ (g.get x) (P ++ wlab x) cs bs u) :
    LReadbackIn (g.stepFanFan f₁ f₂) color (wlabFF g d wlab f₁ f₂)
      ((g.stepFanFan f₁ f₂).get x) (P ++ wlabFF g d wlab f₁ f₂ x) cs bs u := by
  have hx' : (g.stepFanFan f₁ f₂).Active x := c.active'.mpr ⟨h1, h2, hx⟩
  rw [c.get' hx']
  obtain ⟨m1, m2, _⟩ := hm (c.wf.target_active x hx) (c.pol_target hx hneg)
  cases hq : Q f₁ f₂ (g.get x)
  · have hw : wlabFF g d wlab f₁ f₂ x = wlab x := by simp [wlabFF, hq]
    rw [(fol_FL_of_ext (wlab := wlab) (n := 1) hq).1, hw]
    obtain ⟨o1, o2⟩ := c.target_outside hx h1 h2 hq
    exact m1 o1 o2
  · obtain ⟨b, hb⟩ := c.quad_pos hq (c.pol_target hx hneg)
    have hw : wlabFF g d wlab f₁ f₂ x = wlab x ++ FL g wlab f₁ f₂ 2 x := by
      simp [wlabFF, hq, hneg]
    obtain ⟨hf, hl⟩ := fol_FL_of_p (wlab := wlab) c.ne hb
    rw [hw, hf, hl]
    simpa only [List.append_assoc] using m2 b hb

/-- Forward simulation: every colored labeled readback derivation of `g` transports to
`stepFanFan f₁ f₂`, with the same labeled term. -/
theorem forward {g : Net} {d : NodeId → Bool} {f₁ f₂ : NodeId} (c : Ctx g d f₁ f₂)
    {color : NodeId → Nat} {wlab : Endpoint → Label}
    {e acc cs bs u} (h : LReadbackIn g color wlab e acc cs bs u) :
    FwdMot g d color wlab f₁ f₂ e acc cs bs u := by
  induction h with
  | @lam_prin e acc cs binders b hk hp _ ih =>
    intro hA _
    have hn1 : e.node ≠ f₁ := fun h => by rw [h, c.hf₁] at hk; cases hk
    have hn2 : e.node ≠ f₂ := fun h => by rw [h, c.hf₂] at hk; cases hk
    refine ⟨fun _ _ => ?_, fun _ he => absurd (congrArg Endpoint.node he) hn1,
      fun _ _ _ he _ => absurd (congrArg Endpoint.node he) hn2⟩
    refine LReadbackIn.lam_prin ((c.kind' hn1 hn2).trans hk) hp ?_
    have hxA : g.Active ⟨e.node, .aux2⟩ := ⟨hA.1, by simp [hk, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e.node, .aux2⟩ = false := by simp [epPol, hk]
    simpa only [List.nil_append] using
      depart c hxA hn1 hn2 hneg (P := []) (by simpa only [List.nil_append] using ih)
  | @lam_var e acc cs binders idx hk hp hlook =>
    intro _ _
    have hn1 : e.node ≠ f₁ := fun h => by rw [h, c.hf₁] at hk; cases hk
    have hn2 : e.node ≠ f₂ := fun h => by rw [h, c.hf₂] at hk; cases hk
    exact ⟨fun _ _ => LReadbackIn.lam_var ((c.kind' hn1 hn2).trans hk) hp hlook,
      fun _ he => absurd (congrArg Endpoint.node he) hn1,
      fun _ _ _ he _ => absurd (congrArg Endpoint.node he) hn2⟩
  | @app e acc cs binders fn ar hk hp _ _ ihf iha =>
    intro hA _
    have hn1 : e.node ≠ f₁ := fun h => by rw [h, c.hf₁] at hk; cases hk
    have hn2 : e.node ≠ f₂ := fun h => by rw [h, c.hf₂] at hk; cases hk
    refine ⟨fun _ _ => ?_, fun _ he => absurd (congrArg Endpoint.node he) hn1,
      fun _ _ _ he _ => absurd (congrArg Endpoint.node he) hn2⟩
    have hpA : g.Active ⟨e.node, .prin⟩ := ⟨hA.1, by simp [hk, NodeKind.hasPort]⟩
    have haA : g.Active ⟨e.node, .aux2⟩ := ⟨hA.1, by simp [hk, NodeKind.hasPort]⟩
    have hpn : epPol g d ⟨e.node, .prin⟩ = false := by simp [epPol, hk]
    have han : epPol g d ⟨e.node, .aux2⟩ = false := by simp [epPol, hk]
    exact LReadbackIn.app ((c.kind' hn1 hn2).trans hk) hp
      (by simpa only [List.nil_append] using
        depart c hpA hn1 hn2 hpn (P := []) (by simpa only [List.nil_append] using ihf))
      (by simpa only [List.nil_append] using
        depart c haA hn1 hn2 han (P := []) (by simpa only [List.nil_append] using iha))
  | @fan_aux1 e acc cs binders u hk hp hnot hrec ih =>
    intro hA hP
    have hde : d e.node = true := by simpa [epPol, hk, hp] using hP
    refine ⟨fun h1 h2 => ?_, fun b he => ?_, fun _ _ _ he _ => ?_⟩
    · refine LReadbackIn.fan_aux1 ((c.kind' h1 h2).trans hk) hp hnot ?_
      have hxA : g.Active ⟨e.node, .prin⟩ := ⟨hA.1, by simp [hk, NodeKind.hasPort]⟩
      have hneg : epPol g d ⟨e.node, .prin⟩ = false := by simp [epPol, hk, hde]
      exact depart c hxA h1 h2 hneg ih
    · subst he
      have hb : b = false := by cases b <;> simp_all [bp]
      subst hb
      dsimp only at ih
      rw [c.pr] at ih
      have := (ih (c.act₂ .prin) c.pol_prin₂).2.2 (color f₁) false cs rfl rfl
      rw [hop_p wlab c.ne]
      simpa only [List.append_assoc] using this
    · subst he; cases hp
  | @fan_aux2 e acc cs binders u hk hp hnot hrec ih =>
    intro hA hP
    have hde : d e.node = true := by simpa [epPol, hk, hp] using hP
    refine ⟨fun h1 h2 => ?_, fun b he => ?_, fun _ _ _ he _ => ?_⟩
    · refine LReadbackIn.fan_aux2 ((c.kind' h1 h2).trans hk) hp hnot ?_
      have hxA : g.Active ⟨e.node, .prin⟩ := ⟨hA.1, by simp [hk, NodeKind.hasPort]⟩
      have hneg : epPol g d ⟨e.node, .prin⟩ = false := by simp [epPol, hk, hde]
      exact depart c hxA h1 h2 hneg ih
    · subst he
      have hb : b = true := by cases b <;> simp_all [bp]
      subst hb
      dsimp only at ih
      rw [c.pr] at ih
      have := (ih (c.act₂ .prin) c.pol_prin₂).2.2 (color f₁) true cs rfl rfl
      rw [hop_p wlab c.ne]
      simpa only [List.append_assoc] using this
    · subst he; cases hp
  | @fan_prin_false e acc col cs binders u hk hp hc hrec ih =>
    intro hA hP
    have hde : d e.node = false := by simpa [epPol, hk, hp] using hP
    refine ⟨fun h1 h2 => ?_, fun b he => ?_, fun col' b cs' he hcs => ?_⟩
    · refine LReadbackIn.fan_prin_false ((c.kind' h1 h2).trans hk) hp hc ?_
      have hxA : g.Active ⟨e.node, .aux1⟩ := ⟨hA.1, by simp [hk, NodeKind.hasPort]⟩
      have hneg : epPol g d ⟨e.node, .aux1⟩ = false := by simp [epPol, hk, hde]
      exact depart c hxA h1 h2 hneg ih
    · subst he; cases b <;> simp [bp] at hp
    · subst he
      simp only [List.cons.injEq, Prod.mk.injEq] at hcs
      obtain ⟨⟨_, rfl⟩, rfl⟩ := hcs
      have hfull := LReadbackIn.fan_prin_false (wlab := wlab) hk hp hc hrec
      dsimp only at ih
      have hwA := c.wf.target_active _ (c.act₂ (bp false))
      have hwP := c.pol_target (c.act₂ (bp false)) (c.pol_q false)
      obtain ⟨m1, m2, _⟩ := ih hwA hwP
      cases hq : Q f₁ f₂ (g.get ⟨f₂, bp false⟩)
      · obtain ⟨hf, hl⟩ := fol_FL_of_ext (wlab := wlab) (n := 0) hq
        rw [hf, hl, List.append_nil]
        obtain ⟨o1, o2⟩ := c.target_outside_q false hq
        exact m1 o1 o2
      · obtain ⟨k, hk₀⟩ := c.quad_pos hq hwP
        have hq2 : Q f₁ f₂ (g.get ⟨f₂, bp k⟩) = false := by
          cases hq2 : Q f₁ f₂ (g.get ⟨f₂, bp k⟩)
          · rfl
          · exfalso
            obtain ⟨k', hk'⟩ := c.quad_pos hq2
              (c.pol_target (c.act₂ (bp k)) (c.pol_q k))
            exact (noLoop c hfull).2 col false cs rfl rfl ⟨k, hk₀, k', hk'⟩
        have h1 : fol g f₁ f₂ 1 ⟨f₂, bp false⟩ = g.get ⟨f₂, bp k⟩ := by
          rw [fol_one, hk₀, Q_p, τ_p c.ne]; rfl
        have h2 : FL g wlab f₁ f₂ 1 ⟨f₂, bp false⟩ = hop wlab f₁ f₂ ⟨f₁, bp k⟩ ++ [] := by
          rw [FL_one, hk₀, Q_p]; rfl
        obtain ⟨hf', hl'⟩ := fol_FL_of_ext (wlab := wlab) (n := 0) hq2
        have := m2 k hk₀
        rw [hf', hl'] at this
        rw [h1, h2]
        simpa only [List.append_assoc, bp_false, bp_true] using this
  | @fan_prin_true e acc col cs binders u hk hp hc hrec ih =>
    intro hA hP
    have hde : d e.node = false := by simpa [epPol, hk, hp] using hP
    refine ⟨fun h1 h2 => ?_, fun b he => ?_, fun col' b cs' he hcs => ?_⟩
    · refine LReadbackIn.fan_prin_true ((c.kind' h1 h2).trans hk) hp hc ?_
      have hxA : g.Active ⟨e.node, .aux2⟩ := ⟨hA.1, by simp [hk, NodeKind.hasPort]⟩
      have hneg : epPol g d ⟨e.node, .aux2⟩ = false := by simp [epPol, hk, hde]
      exact depart c hxA h1 h2 hneg ih
    · subst he; cases b <;> simp [bp] at hp
    · subst he
      simp only [List.cons.injEq, Prod.mk.injEq] at hcs
      obtain ⟨⟨_, rfl⟩, rfl⟩ := hcs
      have hfull := LReadbackIn.fan_prin_true (wlab := wlab) hk hp hc hrec
      dsimp only at ih
      have hwA := c.wf.target_active _ (c.act₂ (bp true))
      have hwP := c.pol_target (c.act₂ (bp true)) (c.pol_q true)
      obtain ⟨m1, m2, _⟩ := ih hwA hwP
      cases hq : Q f₁ f₂ (g.get ⟨f₂, bp true⟩)
      · obtain ⟨hf, hl⟩ := fol_FL_of_ext (wlab := wlab) (n := 0) hq
        rw [hf, hl, List.append_nil]
        obtain ⟨o1, o2⟩ := c.target_outside_q true hq
        exact m1 o1 o2
      · obtain ⟨k, hk₀⟩ := c.quad_pos hq hwP
        have hq2 : Q f₁ f₂ (g.get ⟨f₂, bp k⟩) = false := by
          cases hq2 : Q f₁ f₂ (g.get ⟨f₂, bp k⟩)
          · rfl
          · exfalso
            obtain ⟨k', hk'⟩ := c.quad_pos hq2
              (c.pol_target (c.act₂ (bp k)) (c.pol_q k))
            exact (noLoop c hfull).2 col true cs rfl rfl ⟨k, hk₀, k', hk'⟩
        have h1 : fol g f₁ f₂ 1 ⟨f₂, bp true⟩ = g.get ⟨f₂, bp k⟩ := by
          rw [fol_one, hk₀, Q_p, τ_p c.ne]; rfl
        have h2 : FL g wlab f₁ f₂ 1 ⟨f₂, bp true⟩ = hop wlab f₁ f₂ ⟨f₁, bp k⟩ ++ [] := by
          rw [FL_one, hk₀, Q_p]; rfl
        obtain ⟨hf', hl'⟩ := fol_FL_of_ext (wlab := wlab) (n := 0) hq2
        have := m2 k hk₀
        rw [hf', hl'] at this
        rw [h1, h2]
        simpa only [List.append_assoc, bp_false, bp_true] using this

/-- The `readback` field after `stepFanFan`: same labeled term `u`, new labels `wlabFF`. -/
theorem readback_root {g : Net} {d : NodeId → Bool} {f₁ f₂ : NodeId} (c : Ctx g d f₁ f₂)
    {color : NodeId → Nat} {wlab : Endpoint → Label} {u : LTerm}
    (hrb : LReadbackIn g color wlab (g.get ⟨0, .prin⟩) (wlab ⟨0, .prin⟩) [] [] u) :
    LReadbackIn (g.stepFanFan f₁ f₂) color (wlabFF g d wlab f₁ f₂)
      ((g.stepFanFan f₁ f₂).get ⟨0, .prin⟩) (wlabFF g d wlab f₁ f₂ ⟨0, .prin⟩) [] [] u := by
  have hA : g.Active ⟨0, .prin⟩ := ⟨c.wf.root_pos, by simp [c.wf.root_kind, NodeKind.hasPort]⟩
  have h1 : (0 : NodeId) ≠ f₁ := fun h => by have := c.hf₁; rw [← h, c.wf.root_kind] at this; cases this
  have h2 : (0 : NodeId) ≠ f₂ := fun h => by have := c.hf₂; rw [← h, c.wf.root_kind] at this; cases this
  have hneg : epPol g d ⟨0, .prin⟩ = false := by simp [epPol, c.wf.root_kind]
  simpa only [List.nil_append] using
    depart c hA h1 h2 hneg (P := []) (by simpa only [List.nil_append] using forward c hrb)

/-! ## Fan walks: composition and embedding into `RBSub` -/

theorem FanWalk.trans {g : Net} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {e₀ e₁ e₂ : Endpoint} {cs₀ cs₁ cs₂ : List (Nat × Bool)} {s₁ s₂ : Label}
    (h1 : FanWalk g color wlab e₀ cs₀ e₁ s₁ cs₁) (h2 : FanWalk g color wlab e₁ cs₁ e₂ s₂ cs₂) :
    FanWalk g color wlab e₀ cs₀ e₂ (s₁ ++ s₂) cs₂ := by
  induction h2 with
  | nil => rw [List.append_nil]; exact h1
  | aux1 _ hk hp hn ih => rw [← List.append_assoc]; exact .aux1 ih hk hp hn
  | aux2 _ hk hp hn ih => rw [← List.append_assoc]; exact .aux2 ih hk hp hn
  | prin_false _ hk hp hc ih => rw [← List.append_assoc]; exact .prin_false ih hk hp hc
  | prin_true _ hk hp hc ih => rw [← List.append_assoc]; exact .prin_true ih hk hp hc

theorem FanWalk.toRBSub {g : Net} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {e₀ e : Endpoint} {cs₀ cs : List (Nat × Bool)} {suf : Label}
    (h : FanWalk g color wlab e₀ cs₀ e suf cs) (A : Label)
    (cb : List (NodeId × List (Nat × Bool))) (inFn : Bool) :
    RBSub g color wlab e₀ A cs₀ cb inFn e (A ++ suf) cs cb inFn := by
  induction h with
  | nil => rw [List.append_nil]; exact .refl
  | aux1 _ hk hp hn ih => rw [← List.append_assoc]; exact .fan_aux1 ih hk hp hn
  | aux2 _ hk hp hn ih => rw [← List.append_assoc]; exact .fan_aux2 ih hk hp hn
  | prin_false _ hk hp hc ih => rw [← List.append_assoc]; exact .fan_prin_false ih hk hp hc
  | prin_true _ hk hp hc ih => rw [← List.append_assoc]; exact .fan_prin_true ih hk hp hc

/-! ## Reverse simulation: paths of `stepFanFan f₁ f₂` are paths of `g` -/

section Reverse

variable {g : Net} {d : NodeId → Bool} {f₁ f₂ : NodeId}
  {color : NodeId → Nat} {wlab : Endpoint → Label} {u₀ : LTerm}

/-- At a reachable arrival `f₁.aux_b`, the readback passes through the pair: `color f₁` is fresh
and `f₂` has the same color. -/
theorem cond_p (c : Ctx g d f₁ f₂)
    (hrb : LReadbackIn g color wlab (g.get ⟨0, .prin⟩) (wlab ⟨0, .prin⟩) [] [] u₀)
    {b : Bool} {A cs cb inFn} (hR : RBReach g color wlab ⟨f₁, bp b⟩ A cs cb inFn) :
    color f₁ ∉ cs.map Prod.fst ∧ color f₂ = color f₁ ∧
      ∃ u, LReadbackIn g color wlab ⟨f₁, bp b⟩ A cs (eraseBinders cb) u := by
  obtain ⟨u, hLR⟩ := LReadbackIn.of_rbSub hR hrb
  refine ⟨?_, ?_, u, hLR⟩
  · cases hLR with
    | lam_prin hk _ _ => simp [c.hf₁] at hk
    | lam_var hk _ _ => simp [c.hf₁] at hk
    | app hk _ _ _ => simp [c.hf₁] at hk
    | fan_aux1 _ _ hn _ => exact hn
    | fan_aux2 _ _ hn _ => exact hn
    | fan_prin_false _ hp _ _ => cases b <;> simp [bp] at hp
    | fan_prin_true _ hp _ _ => cases b <;> simp [bp] at hp
  · cases hLR with
    | lam_prin hk _ _ => simp [c.hf₁] at hk
    | lam_var hk _ _ => simp [c.hf₁] at hk
    | app hk _ _ _ => simp [c.hf₁] at hk
    | fan_aux1 _ _ _ hs =>
      dsimp only at hs; rw [c.pr] at hs
      cases hs with
      | lam_prin hk _ _ => simp [c.hf₂] at hk
      | lam_var hk _ _ => simp [c.hf₂] at hk
      | app hk _ _ _ => simp [c.hf₂] at hk
      | fan_aux1 _ hp _ _ => cases hp
      | fan_aux2 _ hp _ _ => cases hp
      | fan_prin_false _ _ hc _ => exact hc
    | fan_aux2 _ _ _ hs =>
      dsimp only at hs; rw [c.pr] at hs
      cases hs with
      | lam_prin hk _ _ => simp [c.hf₂] at hk
      | lam_var hk _ _ => simp [c.hf₂] at hk
      | app hk _ _ _ => simp [c.hf₂] at hk
      | fan_aux1 _ hp _ _ => cases hp
      | fan_aux2 _ hp _ _ => cases hp
      | fan_prin_true _ _ hc _ => exact hc
    | fan_prin_false _ hp _ _ => cases b <;> simp [bp] at hp
    | fan_prin_true _ hp _ _ => cases b <;> simp [bp] at hp

/-- One pass through the pair, as a fan walk, from a reachable `f₁.aux_b`. -/
theorem pass (c : Ctx g d f₁ f₂)
    (hrb : LReadbackIn g color wlab (g.get ⟨0, .prin⟩) (wlab ⟨0, .prin⟩) [] [] u₀)
    {b : Bool} {A cs cb inFn} (hR : RBReach g color wlab ⟨f₁, bp b⟩ A cs cb inFn) :
    FanWalk g color wlab ⟨f₁, bp b⟩ cs (g.get ⟨f₂, bp b⟩) (hop wlab f₁ f₂ ⟨f₁, bp b⟩) cs := by
  obtain ⟨hn, hc, _⟩ := cond_p c hrb hR
  rw [hop_p wlab c.ne]
  cases b with
  | false =>
    have h1 := FanWalk.aux1 (FanWalk.nil (g := g) (color := color) (wlab := wlab)
      (e := ⟨f₁, .aux1⟩) (cs := cs)) c.hf₁ rfl hn
    dsimp only at h1; rw [c.pr, List.nil_append] at h1
    exact FanWalk.prin_false h1 c.hf₂ rfl hc
  | true =>
    have h1 := FanWalk.aux2 (FanWalk.nil (g := g) (color := color) (wlab := wlab)
      (e := ⟨f₁, .aux2⟩) (cs := cs)) c.hf₁ rfl hn
    dsimp only at h1; rw [c.pr, List.nil_append] at h1
    exact FanWalk.prin_true h1 c.hf₂ rfl hc

/-- For a negative endpoint, the new label is the old one followed by the crossing labels. -/
theorem wlabFF_neg {x : Endpoint} (hneg : epPol g d x = false) :
    wlabFF g d wlab f₁ f₂ x = wlab x ++ FL g wlab f₁ f₂ 2 x := by
  unfold wlabFF
  cases hq : Q f₁ f₂ (g.get x)
  · simp [(fol_FL_of_ext (g := g) (wlab := wlab) (n := 1) hq).2]
  · simp [hneg]

/-- Crossing the annihilated pair from a reachable target of a negative external endpoint. -/
theorem cross (c : Ctx g d f₁ f₂)
    (hrb : LReadbackIn g color wlab (g.get ⟨0, .prin⟩) (wlab ⟨0, .prin⟩) [] [] u₀)
    {x : Endpoint} (hx : g.Active x) (h1 : x.node ≠ f₁) (h2 : x.node ≠ f₂)
    (hneg : epPol g d x = false)
    {A cs cb inFn} (hR : RBReach g color wlab (g.get x) A cs cb inFn) :
    FanWalk g color wlab (g.get x) cs ((g.stepFanFan f₁ f₂).get x) (FL g wlab f₁ f₂ 2 x) cs ∧
    ((g.stepFanFan f₁ f₂).get x).node ≠ f₁ ∧ ((g.stepFanFan f₁ f₂).get x).node ≠ f₂ := by
  have hx' : (g.stepFanFan f₁ f₂).Active x := c.active'.mpr ⟨h1, h2, hx⟩
  rw [c.get' hx']
  cases hq : Q f₁ f₂ (g.get x)
  · obtain ⟨hf, hl⟩ := fol_FL_of_ext (g := g) (wlab := wlab) (n := 1) hq
    rw [hf, hl]
    exact ⟨.nil, c.target_outside hx h1 h2 hq⟩
  · obtain ⟨b, hb⟩ := c.quad_pos hq (c.pol_target hx hneg)
    obtain ⟨hf, hl⟩ := fol_FL_of_p (wlab := wlab) c.ne hb
    rw [hf, hl]
    rw [hb] at hR
    have hp1 := pass c hrb hR
    cases hq1 : Q f₁ f₂ (g.get ⟨f₂, bp b⟩)
    · obtain ⟨hf1, hl1⟩ := fol_FL_of_ext (g := g) (wlab := wlab) (n := 0) hq1
      rw [hf1, hl1, List.append_nil, hb]
      exact ⟨hp1, c.target_outside_q b hq1⟩
    · obtain ⟨k, hk⟩ := c.quad_pos hq1 (c.pol_target (c.act₂ _) (c.pol_q b))
      have hRk : RBReach g color wlab ⟨f₁, bp k⟩ (A ++ hop wlab f₁ f₂ ⟨f₁, bp b⟩) cs cb inFn := by
        have := RBSub.trans hR (FanWalk.toRBSub hp1 A cb inFn); rwa [hk] at this
      have hp2 := pass c hrb hRk
      have hq2 : Q f₁ f₂ (g.get ⟨f₂, bp k⟩) = false := by
        cases hq2 : Q f₁ f₂ (g.get ⟨f₂, bp k⟩)
        · rfl
        · exfalso
          obtain ⟨k', hk'⟩ := c.quad_pos hq2 (c.pol_target (c.act₂ _) (c.pol_q k))
          obtain ⟨_, _, u, hLR⟩ := cond_p c hrb hR
          exact (noLoop c hLR).1 b rfl ⟨k, hk, k', hk'⟩
      have h1' : fol g f₁ f₂ 1 ⟨f₂, bp b⟩ = g.get ⟨f₂, bp k⟩ := by
        rw [fol_one, hk, Q_p, τ_p c.ne]; rfl
      have h2' : FL g wlab f₁ f₂ 1 ⟨f₂, bp b⟩ = hop wlab f₁ f₂ ⟨f₁, bp k⟩ ++ [] := by
        rw [FL_one, hk, Q_p]; rfl
      rw [h1', h2', List.append_nil, hb]
      refine ⟨FanWalk.trans hp1 (by rw [hk]; exact hp2), c.target_outside_q k hq2⟩

/-- Reverse simulation of relative readback paths from a reachable state outside `{f₁, f₂}`. -/
theorem reverse (c : Ctx g d f₁ f₂)
    (hrb : LReadbackIn g color wlab (g.get ⟨0, .prin⟩) (wlab ⟨0, .prin⟩) [] [] u₀)
    {e₀ acc₀ cs₀ cb₀ inFn₀}
    (hR₀ : RBReach g color wlab e₀ acc₀ cs₀ cb₀ inFn₀) (ho1 : e₀.node ≠ f₁) (ho2 : e₀.node ≠ f₂)
    {e acc cs cb inFn}
    (h : RBSub (g.stepFanFan f₁ f₂) color (wlabFF g d wlab f₁ f₂) e₀ acc₀ cs₀ cb₀ inFn₀
      e acc cs cb inFn) :
    RBSub g color wlab e₀ acc₀ cs₀ cb₀ inFn₀ e acc cs cb inFn ∧ e.node ≠ f₁ ∧ e.node ≠ f₂ := by
  induction h with
  | refl => exact ⟨.refl, ho1, ho2⟩
  | @lam_prin e acc cs cb inFn _ hk hp ih =>
    obtain ⟨hs, h1, h2⟩ := ih
    have hk0 : g.kindOf e.node = .lam := (c.kind' h1 h2).symm.trans hk
    have hs1 := RBSub.lam_prin hs hk0 hp
    have hx : g.Active ⟨e.node, .aux2⟩ :=
      ⟨c.wf.active_of_kindOf_ne_dead (by rw [hk0]; decide), by simp [hk0, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e.node, .aux2⟩ = false := by simp [epPol, hk0]
    obtain ⟨hw, o1, o2⟩ := cross c hrb hx h1 h2 hneg (RBSub.trans hR₀ hs1)
    refine ⟨?_, o1, o2⟩
    rw [wlabFF_neg hneg]
    exact RBSub.trans hs1 (FanWalk.toRBSub hw _ _ _)
  | @app_fn e acc cs cb inFn _ hk hp ih =>
    obtain ⟨hs, h1, h2⟩ := ih
    have hk0 : g.kindOf e.node = .app := (c.kind' h1 h2).symm.trans hk
    have hs1 := RBSub.app_fn hs hk0 hp
    have hx : g.Active ⟨e.node, .prin⟩ :=
      ⟨c.wf.active_of_kindOf_ne_dead (by rw [hk0]; decide), by simp [hk0, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e.node, .prin⟩ = false := by simp [epPol, hk0]
    obtain ⟨hw, o1, o2⟩ := cross c hrb hx h1 h2 hneg (RBSub.trans hR₀ hs1)
    refine ⟨?_, o1, o2⟩
    rw [wlabFF_neg hneg]
    exact RBSub.trans hs1 (FanWalk.toRBSub hw _ _ _)
  | @app_arg e acc cs cb inFn _ hk hp ih =>
    obtain ⟨hs, h1, h2⟩ := ih
    have hk0 : g.kindOf e.node = .app := (c.kind' h1 h2).symm.trans hk
    have hs1 := RBSub.app_arg hs hk0 hp
    have hx : g.Active ⟨e.node, .aux2⟩ :=
      ⟨c.wf.active_of_kindOf_ne_dead (by rw [hk0]; decide), by simp [hk0, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e.node, .aux2⟩ = false := by simp [epPol, hk0]
    obtain ⟨hw, o1, o2⟩ := cross c hrb hx h1 h2 hneg (RBSub.trans hR₀ hs1)
    refine ⟨?_, o1, o2⟩
    rw [wlabFF_neg hneg]
    exact RBSub.trans hs1 (FanWalk.toRBSub hw _ _ _)
  | @fan_aux1 e acc cs cb inFn _ hk hp hn ih =>
    obtain ⟨hs, h1, h2⟩ := ih
    have hk0 : g.kindOf e.node = .fan := (c.kind' h1 h2).symm.trans hk
    have hpos := (RBReach.active_and_pol_true c.wf c.pol (RBSub.trans hR₀ hs)).2
    have hde : d e.node = true := by simpa [epPol, hk0, hp] using hpos
    have hs1 := RBSub.fan_aux1 hs hk0 hp hn
    have hx : g.Active ⟨e.node, .prin⟩ :=
      ⟨c.wf.active_of_kindOf_ne_dead (by rw [hk0]; decide), by simp [hk0, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e.node, .prin⟩ = false := by simp [epPol, hk0, hde]
    obtain ⟨hw, o1, o2⟩ := cross c hrb hx h1 h2 hneg (RBSub.trans hR₀ hs1)
    refine ⟨?_, o1, o2⟩
    rw [wlabFF_neg hneg, ← List.append_assoc]
    exact RBSub.trans hs1 (FanWalk.toRBSub hw _ _ _)
  | @fan_aux2 e acc cs cb inFn _ hk hp hn ih =>
    obtain ⟨hs, h1, h2⟩ := ih
    have hk0 : g.kindOf e.node = .fan := (c.kind' h1 h2).symm.trans hk
    have hpos := (RBReach.active_and_pol_true c.wf c.pol (RBSub.trans hR₀ hs)).2
    have hde : d e.node = true := by simpa [epPol, hk0, hp] using hpos
    have hs1 := RBSub.fan_aux2 hs hk0 hp hn
    have hx : g.Active ⟨e.node, .prin⟩ :=
      ⟨c.wf.active_of_kindOf_ne_dead (by rw [hk0]; decide), by simp [hk0, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e.node, .prin⟩ = false := by simp [epPol, hk0, hde]
    obtain ⟨hw, o1, o2⟩ := cross c hrb hx h1 h2 hneg (RBSub.trans hR₀ hs1)
    refine ⟨?_, o1, o2⟩
    rw [wlabFF_neg hneg, ← List.append_assoc]
    exact RBSub.trans hs1 (FanWalk.toRBSub hw _ _ _)
  | @fan_prin_false e acc col cs cb inFn _ hk hp hc ih =>
    obtain ⟨hs, h1, h2⟩ := ih
    have hk0 : g.kindOf e.node = .fan := (c.kind' h1 h2).symm.trans hk
    have hpos := (RBReach.active_and_pol_true c.wf c.pol (RBSub.trans hR₀ hs)).2
    have hde : d e.node = false := by simpa [epPol, hk0, hp] using hpos
    have hs1 := RBSub.fan_prin_false hs hk0 hp hc
    have hx : g.Active ⟨e.node, .aux1⟩ :=
      ⟨c.wf.active_of_kindOf_ne_dead (by rw [hk0]; decide), by simp [hk0, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e.node, .aux1⟩ = false := by simp [epPol, hk0, hde]
    obtain ⟨hw, o1, o2⟩ := cross c hrb hx h1 h2 hneg (RBSub.trans hR₀ hs1)
    refine ⟨?_, o1, o2⟩
    rw [wlabFF_neg hneg, ← List.append_assoc]
    exact RBSub.trans hs1 (FanWalk.toRBSub hw _ _ _)
  | @fan_prin_true e acc col cs cb inFn _ hk hp hc ih =>
    obtain ⟨hs, h1, h2⟩ := ih
    have hk0 : g.kindOf e.node = .fan := (c.kind' h1 h2).symm.trans hk
    have hpos := (RBReach.active_and_pol_true c.wf c.pol (RBSub.trans hR₀ hs)).2
    have hde : d e.node = false := by simpa [epPol, hk0, hp] using hpos
    have hs1 := RBSub.fan_prin_true hs hk0 hp hc
    have hx : g.Active ⟨e.node, .aux2⟩ :=
      ⟨c.wf.active_of_kindOf_ne_dead (by rw [hk0]; decide), by simp [hk0, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e.node, .aux2⟩ = false := by simp [epPol, hk0, hde]
    obtain ⟨hw, o1, o2⟩ := cross c hrb hx h1 h2 hneg (RBSub.trans hR₀ hs1)
    refine ⟨?_, o1, o2⟩
    rw [wlabFF_neg hneg, ← List.append_assoc]
    exact RBSub.trans hs1 (FanWalk.toRBSub hw _ _ _)

end Reverse

section Reverse2

variable {g : Net} {d : NodeId → Bool} {f₁ f₂ : NodeId}
  {color : NodeId → Nat} {wlab : Endpoint → Label} {u₀ : LTerm}

/-- Reachable states of `stepFanFan f₁ f₂` are reachable states of `g` (outside `{f₁, f₂}`). -/
theorem reach_rev (c : Ctx g d f₁ f₂)
    (hrb : LReadbackIn g color wlab (g.get ⟨0, .prin⟩) (wlab ⟨0, .prin⟩) [] [] u₀)
    {e acc cs cb inFn}
    (h : RBReach (g.stepFanFan f₁ f₂) color (wlabFF g d wlab f₁ f₂) e acc cs cb inFn) :
    RBReach g color wlab e acc cs cb inFn ∧ e.node ≠ f₁ ∧ e.node ≠ f₂ := by
  have hA : g.Active ⟨0, .prin⟩ := ⟨c.wf.root_pos, by simp [c.wf.root_kind, NodeKind.hasPort]⟩
  have h1 : (0 : NodeId) ≠ f₁ := fun h => by have := c.hf₁; rw [← h, c.wf.root_kind] at this; cases this
  have h2 : (0 : NodeId) ≠ f₂ := fun h => by have := c.hf₂; rw [← h, c.wf.root_kind] at this; cases this
  have hneg : epPol g d ⟨0, .prin⟩ = false := by simp [epPol, c.wf.root_kind]
  obtain ⟨hw, o1, o2⟩ := cross c hrb hA h1 h2 hneg (RBSub.refl)
  have hR₀ : RBReach g color wlab ((g.stepFanFan f₁ f₂).get ⟨0, .prin⟩)
      (wlabFF g d wlab f₁ f₂ ⟨0, .prin⟩) [] [] false := by
    rw [wlabFF_neg hneg]; exact FanWalk.toRBSub hw _ _ _
  obtain ⟨hs, e1, e2⟩ := reverse c hrb hR₀ o1 o2 h
  exact ⟨RBSub.trans hR₀ hs, e1, e2⟩

/-- Reverse simulation of fan walks from a reachable state outside `{f₁, f₂}` (same suffix). -/
theorem fw_rev (c : Ctx g d f₁ f₂)
    (hrb : LReadbackIn g color wlab (g.get ⟨0, .prin⟩) (wlab ⟨0, .prin⟩) [] [] u₀)
    {e₀ A cs₀ cb inFn}
    (hR₀ : RBReach g color wlab e₀ A cs₀ cb inFn) (ho1 : e₀.node ≠ f₁) (ho2 : e₀.node ≠ f₂)
    {e suf cs}
    (h : FanWalk (g.stepFanFan f₁ f₂) color (wlabFF g d wlab f₁ f₂) e₀ cs₀ e suf cs) :
    FanWalk g color wlab e₀ cs₀ e suf cs ∧ e.node ≠ f₁ ∧ e.node ≠ f₂ := by
  induction h with
  | nil => exact ⟨.nil, ho1, ho2⟩
  | @aux1 e suf cs _ hk hp hn ih =>
    obtain ⟨hw, h1, h2⟩ := ih
    have hk0 : g.kindOf e.node = .fan := (c.kind' h1 h2).symm.trans hk
    have hRe := RBSub.trans hR₀ (FanWalk.toRBSub hw A cb inFn)
    have hpos := (RBReach.active_and_pol_true c.wf c.pol hRe).2
    have hde : d e.node = true := by simpa [epPol, hk0, hp] using hpos
    have hw1 := FanWalk.aux1 hw hk0 hp hn
    have hx : g.Active ⟨e.node, .prin⟩ :=
      ⟨c.wf.active_of_kindOf_ne_dead (by rw [hk0]; decide), by simp [hk0, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e.node, .prin⟩ = false := by simp [epPol, hk0, hde]
    obtain ⟨hc, o1, o2⟩ := cross c hrb hx h1 h2 hneg
      (RBSub.trans hR₀ (FanWalk.toRBSub hw1 A cb inFn))
    refine ⟨?_, o1, o2⟩
    rw [wlabFF_neg hneg, ← List.append_assoc]
    exact FanWalk.trans hw1 hc
  | @aux2 e suf cs _ hk hp hn ih =>
    obtain ⟨hw, h1, h2⟩ := ih
    have hk0 : g.kindOf e.node = .fan := (c.kind' h1 h2).symm.trans hk
    have hRe := RBSub.trans hR₀ (FanWalk.toRBSub hw A cb inFn)
    have hpos := (RBReach.active_and_pol_true c.wf c.pol hRe).2
    have hde : d e.node = true := by simpa [epPol, hk0, hp] using hpos
    have hw1 := FanWalk.aux2 hw hk0 hp hn
    have hx : g.Active ⟨e.node, .prin⟩ :=
      ⟨c.wf.active_of_kindOf_ne_dead (by rw [hk0]; decide), by simp [hk0, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e.node, .prin⟩ = false := by simp [epPol, hk0, hde]
    obtain ⟨hc, o1, o2⟩ := cross c hrb hx h1 h2 hneg
      (RBSub.trans hR₀ (FanWalk.toRBSub hw1 A cb inFn))
    refine ⟨?_, o1, o2⟩
    rw [wlabFF_neg hneg, ← List.append_assoc]
    exact FanWalk.trans hw1 hc
  | @prin_false e suf col cs _ hk hp hcol ih =>
    obtain ⟨hw, h1, h2⟩ := ih
    have hk0 : g.kindOf e.node = .fan := (c.kind' h1 h2).symm.trans hk
    have hRe := RBSub.trans hR₀ (FanWalk.toRBSub hw A cb inFn)
    have hpos := (RBReach.active_and_pol_true c.wf c.pol hRe).2
    have hde : d e.node = false := by simpa [epPol, hk0, hp] using hpos
    have hw1 := FanWalk.prin_false hw hk0 hp hcol
    have hx : g.Active ⟨e.node, .aux1⟩ :=
      ⟨c.wf.active_of_kindOf_ne_dead (by rw [hk0]; decide), by simp [hk0, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e.node, .aux1⟩ = false := by simp [epPol, hk0, hde]
    obtain ⟨hc, o1, o2⟩ := cross c hrb hx h1 h2 hneg
      (RBSub.trans hR₀ (FanWalk.toRBSub hw1 A cb inFn))
    refine ⟨?_, o1, o2⟩
    rw [wlabFF_neg hneg, ← List.append_assoc]
    exact FanWalk.trans hw1 hc
  | @prin_true e suf col cs _ hk hp hcol ih =>
    obtain ⟨hw, h1, h2⟩ := ih
    have hk0 : g.kindOf e.node = .fan := (c.kind' h1 h2).symm.trans hk
    have hRe := RBSub.trans hR₀ (FanWalk.toRBSub hw A cb inFn)
    have hpos := (RBReach.active_and_pol_true c.wf c.pol hRe).2
    have hde : d e.node = false := by simpa [epPol, hk0, hp] using hpos
    have hw1 := FanWalk.prin_true hw hk0 hp hcol
    have hx : g.Active ⟨e.node, .aux2⟩ :=
      ⟨c.wf.active_of_kindOf_ne_dead (by rw [hk0]; decide), by simp [hk0, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨e.node, .aux2⟩ = false := by simp [epPol, hk0, hde]
    obtain ⟨hc, o1, o2⟩ := cross c hrb hx h1 h2 hneg
      (RBSub.trans hR₀ (FanWalk.toRBSub hw1 A cb inFn))
    refine ⟨?_, o1, o2⟩
    rw [wlabFF_neg hneg, ← List.append_assoc]
    exact FanWalk.trans hw1 hc

/-- A live node of `stepFanFan f₁ f₂` is a node of `g` other than `f₁`, `f₂`, with the same kind. -/
theorem live (c : Ctx g d f₁ f₂) {i : NodeId} (h : (g.stepFanFan f₁ f₂).kindOf i ≠ .dead) :
    i ≠ f₁ ∧ i ≠ f₂ ∧ (g.stepFanFan f₁ f₂).kindOf i = g.kindOf i := by
  have hk := c.spec.kind_eq i
  by_cases hi : i = f₁ ∨ i = f₂
  · simp only [hi, ↓reduceIte] at hk; exact absurd hk h
  · simp only [not_or] at hi; exact ⟨hi.1, hi.2, c.kind' hi.1 hi.2⟩

/-- `wlab_symm` for the new labels. -/
theorem wlab_symm' (c : Ctx g d f₁ f₂)
    (hsymm : ∀ e, g.Active e → wlab (g.get e) = wlab e) :
    ∀ e, (g.stepFanFan f₁ f₂).Active e →
      wlabFF g d wlab f₁ f₂ ((g.stepFanFan f₁ f₂).get e) = wlabFF g d wlab f₁ f₂ e := by
  intro e he
  have hWF' := c.wf'
  obtain ⟨h1, h2, hA⟩ := c.active'.mp he
  have he' := hWF'.target_active e he
  obtain ⟨h1', h2', hA'⟩ := c.active'.mp he'
  have hback : (g.stepFanFan f₁ f₂).get ((g.stepFanFan f₁ f₂).get e) = e := hWF'.symm e he
  have hpolopp : epPol g d ((g.stepFanFan f₁ f₂).get e) = !(epPol g d e) := by
    have := PolNet.stepFanFan c.wf c.pol
      (by unfold Net.isActivePair; simp [c.ne, c.pr, c.pr', Net.stepPair, c.hf₁, c.hf₂])
      c.hf₁ c.hf₂ e he
    rwa [c.epPol' h1' h2', c.epPol' h1 h2] at this
  -- If `e` is re-wired, so is its new partner.
  have hQ_back : Q f₁ f₂ (g.get e) = true →
      Q f₁ f₂ (g.get ((g.stepFanFan f₁ f₂).get e)) = true := by
    intro hq
    cases hq' : Q f₁ f₂ (g.get ((g.stepFanFan f₁ f₂).get e))
    · exfalso
      have hget := c.get' he'
      rw [(fol_FL_of_ext (g := g) (wlab := wlab) (n := 1) hq').1, hback] at hget
      have hsy := c.wf.symm _ hA'
      rw [← hget] at hsy
      obtain ⟨b, hb | hb⟩ := Q_iff.mp hq
      · rw [hb] at hsy; exact h1' (by rw [← hsy])
      · rw [hb] at hsy; exact h2' (by rw [← hsy])
    · rfl
  cases hq : Q f₁ f₂ (g.get e)
  · have hge : (g.stepFanFan f₁ f₂).get e = g.get e := by
      rw [c.get' he]; exact (fol_FL_of_ext (g := g) (wlab := wlab) (n := 1) hq).1
    have hq2 : Q f₁ f₂ (g.get (g.get e)) = false := by
      rw [c.wf.symm e hA]; exact Q_false_of_node h1 h2
    simp only [wlabFF, hge, hq, hq2, Bool.false_eq_true, ↓reduceIte]
    exact hsymm e hA
  · have hq2 := hQ_back hq
    have hfol : ∀ x, (g.stepFanFan f₁ f₂).Active x → fol g f₁ f₂ 2 x = (g.stepFanFan f₁ f₂).get x :=
      fun x hx => (c.get' hx).symm
    cases hpe : epPol g d e
    · have hpe' : epPol g d ((g.stepFanFan f₁ f₂).get e) = true := by rw [hpolopp, hpe]; rfl
      simp only [wlabFF, hq, hq2, hpe, hpe', ↓reduceIte, Bool.true_eq_false]
      rw [hfol _ he', hback]
    · have hpe' : epPol g d ((g.stepFanFan f₁ f₂).get e) = false := by rw [hpolopp, hpe]; rfl
      simp only [wlabFF, hq, hq2, hpe, hpe', ↓reduceIte, Bool.true_eq_false]
      rw [hfol _ he]

end Reverse2

end FF

/-! ## Main theorem: `EAL1State` is preserved by `stepFanFan` -/

theorem EAL1State.stepFanFan {g : Net} {K : Nat} {d dp : NodeId → Bool}
    {ty : Endpoint → PortType} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {u : LTerm} {Done : List Label}
    (hs : EAL1State g K d dp ty color wlab u Done)
    {f₁ f₂ : NodeId} (hact : g.isActivePair f₁ f₂ = true)
    (hf₁ : g.kindOf f₁ = .fan) (hf₂ : g.kindOf f₂ = .fan) (hd₁ : d f₁ = true) :
    EAL1State (g.stepFanFan f₁ f₂) K d dp ty color (FF.wlabFF g d wlab f₁ f₂) u Done := by
  have hne : f₁ ≠ f₂ := by
    unfold Net.isActivePair at hact; simp only [Bool.and_eq_true, bne_iff_ne] at hact
    exact hact.1.1.1
  have hpr : g.get ⟨f₁, .prin⟩ = ⟨f₂, .prin⟩ := by
    unfold Net.isActivePair at hact; simp only [Bool.and_eq_true, beq_iff_eq] at hact
    exact hact.1.1.2
  have hd₂ : d f₂ = false := by
    have hlt : f₁ < g.nodes.length := hs.wf.active_of_kindOf_ne_dead (by rw [hf₁]; decide)
    have := hs.pol ⟨f₁, .prin⟩ ⟨hlt, by simp [hf₁, NodeKind.hasPort]⟩
    rw [hpr] at this; simpa [epPol, hf₁, hf₂, hd₁] using this
  have c : FF.Ctx g d f₁ f₂ := ⟨hs.wf, hs.pol, hf₁, hf₂, hne, hpr, hd₁, hd₂⟩
  have hrb := hs.readback
  -- Common bridge: from a reachable departure `x` (negative, outside), the `g'`-start state
  -- `(g'.get x, wlabFF x)` is reachable in `g` and reaches back from `(g.get x, wlab x)`.
  have bridge : ∀ {x : Endpoint} {P cs cb inFn}, g.Active x → x.node ≠ f₁ → x.node ≠ f₂ →
      epPol g d x = false →
      RBReach g color wlab (g.get x) (P ++ wlab x) cs cb inFn →
      RBSub g color wlab (g.get x) (P ++ wlab x) cs cb inFn
        ((g.stepFanFan f₁ f₂).get x) (P ++ FF.wlabFF g d wlab f₁ f₂ x) cs cb inFn ∧
      ((g.stepFanFan f₁ f₂).get x).node ≠ f₁ ∧ ((g.stepFanFan f₁ f₂).get x).node ≠ f₂ := by
    intro x P cs cb inFn hx h1 h2 hneg hR
    obtain ⟨hw, o1, o2⟩ := FF.cross c hrb hx h1 h2 hneg hR
    refine ⟨?_, o1, o2⟩
    rw [FF.wlabFF_neg hneg, ← List.append_assoc]
    exact FF.FanWalk.toRBSub hw _ _ _
  refine
    { wf := c.wf'
      pol := PolNet.stepFanFan hs.wf hs.pol hact hf₁ hf₂
      typed := EAL1Typed.stepFanFan hs.wf hs.typed hact hf₁ hf₂ hd₂
      color_lt := ?_
      wlab_symm := FF.wlab_symm' c hs.wlab_symm
      readback := FF.readback_root c hrb
      wellLabeled := hs.wellLabeled
      d1_exact := ?_
      d1_conf := ?_
      d0_balanced_lam := ?_
      d0_balanced_app := ?_
      inside_or_outside := ?_
      fn_lam_unique := ?_
      fn_fan_disjoint := ?_
      cofan_disjoint := ?_
      fan_no_zero_cycle := ?_ }
  · intro f hk
    obtain ⟨_, _, hk'⟩ := FF.live c (by rw [hk]; decide)
    exact hs.color_lt f (hk'.symm.trans hk)
  · intro l acc cs cb inFn hk hdp hR
    obtain ⟨_, _, hk'⟩ := FF.live c (by rw [hk]; decide)
    exact hs.d1_exact l acc cs cb inFn (hk'.symm.trans hk) hdp (FF.reach_rev c hrb hR).1
  · intro l acc₀ cs₀ cb₀ inFn₀ x accx csx cbx inFnx acc cb inFn hk hdp hR h1 hdx h2
    obtain ⟨hl1, hl2, hk'⟩ := FF.live c (by rw [hk]; decide)
    have hk0 : g.kindOf l = .lam := hk'.symm.trans hk
    have hR0 := (FF.reach_rev c hrb hR).1
    have hx : g.Active ⟨l, .aux2⟩ :=
      ⟨hs.wf.active_of_kindOf_ne_dead (by rw [hk0]; decide), by simp [hk0, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨l, .aux2⟩ = false := by simp [epPol, hk0]
    have hR1 : RBReach g color wlab (g.get ⟨l, .aux2⟩) ([] ++ wlab ⟨l, .aux2⟩) cs₀
        ((l, cs₀) :: cb₀) false := by
      rw [List.nil_append]; exact RBSub.trans hR0 (RBSub.lam_prin .refl hk0 rfl)
    obtain ⟨hb, o1, o2⟩ := bridge hx hl1 hl2 hneg hR1
    rw [List.nil_append] at hb hR1
    obtain ⟨hsub1, ox1, ox2⟩ := FF.reverse c hrb (RBSub.trans hR1 hb) o1 o2 h1
    have hRx := RBSub.trans (RBSub.trans hR1 hb) hsub1
    have hsub2 := (FF.reverse c hrb hRx ox1 ox2 h2).1
    exact hs.d1_conf l acc₀ cs₀ cb₀ inFn₀ x accx csx cbx inFnx acc cb inFn hk0 hdp hR0
      (RBSub.trans hb hsub1) hdx hsub2
  · intro l acc₀ cs₀ cb₀ inFn₀ e acc cs cb inFn hk hdp hR hsub
    obtain ⟨h1, h2, hk'⟩ := FF.live c (by rw [hk]; decide)
    have hk0 : g.kindOf l = .lam := hk'.symm.trans hk
    have hR0 := (FF.reach_rev c hrb hR).1
    have hx : g.Active ⟨l, .aux2⟩ :=
      ⟨hs.wf.active_of_kindOf_ne_dead (by rw [hk0]; decide), by simp [hk0, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨l, .aux2⟩ = false := by simp [epPol, hk0]
    have hR1 : RBReach g color wlab (g.get ⟨l, .aux2⟩) ([] ++ wlab ⟨l, .aux2⟩) cs₀
        ((l, cs₀) :: cb₀) false := by
      rw [List.nil_append]; exact RBSub.trans hR0 (RBSub.lam_prin .refl hk0 rfl)
    obtain ⟨hb, o1, o2⟩ := bridge hx h1 h2 hneg hR1
    rw [List.nil_append] at hb hR1
    have hsub0 := (FF.reverse c hrb (RBSub.trans hR1 hb) o1 o2 hsub).1
    exact hs.d0_balanced_lam l acc₀ cs₀ cb₀ inFn₀ e acc cs cb inFn hk0 hdp hR0
      (RBSub.trans hb hsub0)
  · intro ap acc₀ cs₀ cb₀ inFn₀ e acc cs cb inFn hk hdp hR hsub
    obtain ⟨h1, h2, hk'⟩ := FF.live c (by rw [hk]; decide)
    have hk0 : g.kindOf ap = .app := hk'.symm.trans hk
    have hR0 := (FF.reach_rev c hrb hR).1
    have hx : g.Active ⟨ap, .aux2⟩ :=
      ⟨hs.wf.active_of_kindOf_ne_dead (by rw [hk0]; decide), by simp [hk0, NodeKind.hasPort]⟩
    have hneg : epPol g d ⟨ap, .aux2⟩ = false := by simp [epPol, hk0]
    have hR1 : RBReach g color wlab (g.get ⟨ap, .aux2⟩) ([] ++ wlab ⟨ap, .aux2⟩) cs₀ cb₀ false := by
      rw [List.nil_append]; exact RBSub.trans hR0 (RBSub.app_arg .refl hk0 rfl)
    obtain ⟨hb, o1, o2⟩ := bridge hx h1 h2 hneg hR1
    rw [List.nil_append] at hb hR1
    have hsub0 := (FF.reverse c hrb (RBSub.trans hR1 hb) o1 o2 hsub).1
    exact hs.d0_balanced_app ap acc₀ cs₀ cb₀ inFn₀ e acc cs cb inFn hk0 hdp hR0
      (RBSub.trans hb hsub0)
  · intro l col hk hdp hcol
    obtain ⟨_, _, hk'⟩ := FF.live c (by rw [hk]; decide)
    rcases hs.inside_or_outside l col (hk'.symm.trans hk) hdp hcol with h | h
    · left
      intro e acc cs cb inFn hR hke hport hce
      obtain ⟨hR0, e1, e2⟩ := FF.reach_rev c hrb hR
      exact h e acc cs cb inFn hR0 ((c.kind' e1 e2).symm.trans hke) hport hce
    · right
      intro acc cs cb inFn csLam pfx hR hlook hcs
      exact h acc cs cb inFn csLam pfx (FF.reach_rev c hrb hR).1 hlook hcs
  · intro l₁ l₂ acc cs₁ cb₁ cs₂ cb₂ hk1 hk2 hR1 hR2
    obtain ⟨_, _, hk1'⟩ := FF.live c (by rw [hk1]; decide)
    obtain ⟨_, _, hk2'⟩ := FF.live c (by rw [hk2]; decide)
    exact hs.fn_lam_unique l₁ l₂ acc cs₁ cb₁ cs₂ cb₂ (hk1'.symm.trans hk1) (hk2'.symm.trans hk2)
      (FF.reach_rev c hrb hR1).1 (FF.reach_rev c hrb hR2).1
  · intro f acc cs₁ cb₁ cs₂ cb₂ hk hd hR1 hR2
    obtain ⟨_, _, hk'⟩ := FF.live c (by rw [hk]; decide)
    exact hs.fn_fan_disjoint f acc cs₁ cb₁ cs₂ cb₂ (hk'.symm.trans hk) hd
      (FF.reach_rev c hrb hR1).1 (FF.reach_rev c hrb hR2).1
  · intro dv acc₁ cs₁ cb₁ inFn₁ suf₁ t₁ cs₁' acc₂ cs₂ cb₂ inFn₂ suf₂ t₂ cs₂'
      hk hd hR1 hw1 hR2 hw2 heq
    obtain ⟨h1, h2, hk'⟩ := FF.live c (by rw [hk]; decide)
    have hk0 : g.kindOf dv = .fan := hk'.symm.trans hk
    have hR1g := (FF.reach_rev c hrb hR1).1
    have hR2g := (FF.reach_rev c hrb hR2).1
    have hx1 : g.Active ⟨dv, .aux1⟩ :=
      ⟨hs.wf.active_of_kindOf_ne_dead (by rw [hk0]; decide), by simp [hk0, NodeKind.hasPort]⟩
    have hx2 : g.Active ⟨dv, .aux2⟩ :=
      ⟨hs.wf.active_of_kindOf_ne_dead (by rw [hk0]; decide), by simp [hk0, NodeKind.hasPort]⟩
    have hn1 : epPol g d ⟨dv, .aux1⟩ = false := by simp [epPol, hk0, hd]
    have hn2 : epPol g d ⟨dv, .aux2⟩ = false := by simp [epPol, hk0, hd]
    have hS1 := RBSub.trans hR1g (RBSub.fan_prin_false .refl hk0 rfl rfl)
    have hS2 := RBSub.trans hR2g (RBSub.fan_prin_true .refl hk0 rfl rfl)
    obtain ⟨hc1, o11, o12⟩ := FF.cross c hrb hx1 h1 h2 hn1 hS1
    obtain ⟨hc2, o21, o22⟩ := FF.cross c hrb hx2 h1 h2 hn2 hS2
    obtain ⟨hw1g, t11, t12⟩ := FF.fw_rev c hrb
      (RBSub.trans hS1 (FF.FanWalk.toRBSub hc1 _ _ _)) o11 o12 hw1
    obtain ⟨hw2g, t21, t22⟩ := FF.fw_rev c hrb
      (RBSub.trans hS2 (FF.FanWalk.toRBSub hc2 _ _ _)) o21 o22 hw2
    have heq' : wlab ⟨dv, .aux1⟩ ++ (FF.FL g wlab f₁ f₂ 2 ⟨dv, .aux1⟩ ++ suf₁) =
        wlab ⟨dv, .aux2⟩ ++ (FF.FL g wlab f₁ f₂ 2 ⟨dv, .aux2⟩ ++ suf₂) := by
      rw [FF.wlabFF_neg hn1, FF.wlabFF_neg hn2] at heq
      simpa only [List.append_assoc] using heq
    obtain ⟨hne', hnot⟩ := hs.cofan_disjoint dv acc₁ cs₁ cb₁ inFn₁ _ t₁ cs₁' acc₂ cs₂ cb₂ inFn₂ _
      t₂ cs₂' hk0 hd hR1g (FF.FanWalk.trans hc1 hw1g) hR2g (FF.FanWalk.trans hc2 hw2g) heq'
    refine ⟨hne', fun ⟨ht1, ht2⟩ => hnot ⟨?_, ?_⟩⟩
    · simpa only [isLamOrFanPlus, c.kind' t11 t12] using ht1
    · simpa only [isLamOrFanPlus, c.kind' t21 t22] using ht2
  · intro f' p₁ p₂ acc cs cb inFn cs' hk hd hp1 hp2 hne hR hw
    obtain ⟨h1, h2, hk'⟩ := FF.live c (by rw [hk]; decide)
    have hR0 := (FF.reach_rev c hrb hR).1
    have hw0 := (FF.fw_rev c hrb hR0 h1 h2 hw).1
    exact hs.fan_no_zero_cycle f' p₁ p₂ acc cs cb inFn cs' (hk'.symm.trans hk) hd hp1 hp2 hne hR0 hw0

end EAL1
end LambdaEval
