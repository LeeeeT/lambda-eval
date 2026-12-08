import LambdaEval.Proofs.EAL1.Defs
import LambdaEval.Proofs.EAL1.NetStepWF
import LambdaEval.Proofs.EAL1.Diamond
import LambdaEval.Proofs.EAL1.Labeled

/-!
# `EAL₁` Typed Interaction Nets: Polarity, Depth-0/Depth-1 Typing, and Labeled Readback

Builds the static ghost invariants on `Net` required to connect `reduceNeeded` to `Labeled.lean`:

1. **`PolNet g fanDir`:** Producer (`true` / `+`) vs. consumer (`false` / `-`) port polarity
   with ZERO `era+` nodes. Preserved by all 4 needed rules (`stepAppLam`, `stepFanLam`,
   `stepFanApp`, `stepFanFan`), proving that `findRedexAux` NEVER fires any `ε`-rule.
2. **`EAL1Typed g fanDir isDepth1 ty`:** Box-depth ≤ 1 typing (`PortType` = depth-0 `EALType`
   or depth-1 `SimpleType`, with box-boundary compatibility `.d0 (.bang S.toEAL) ↔ .d1 S`).
   Preserved by all 4 needed rules, forcing:
   - `stepFanLam` only fires on depth-1 `lam`s,
   - `stepFanApp` only fires on depth-1 `app`s,
   - `stepAppLam` matches `isDepth1 ap = isDepth1 l`.
3. **`LReadbackIn`:** Colored and Lévy-labeled big-step readback with `(cs.map Prod.fst).Nodup`
   (giving `cs.length ≤ K`) and agreement with `Net.readbackAux` on needed-normal nets.
-/

namespace LambdaEval
namespace EAL1

open Net

private theorem lt_of_kindOf_ne_dead {g : Net} {i : NodeId} (h : g.kindOf i ≠ .dead) :
    i < g.nodes.length := by
  by_contra hge
  have : g.kindOf i = .dead := by
    unfold kindOf getNode
    simp [Nat.not_lt.mp hge]
  exact h this

private theorem stepCommute_spec_k {g : Net} (hWF : g.WellFormed) {f u : NodeId} {ku : NodeKind}
    (hne : f ≠ u) (hf : g.kindOf f = .fan) (hu : g.kindOf u = ku)
    (hku : ku = .lam ∨ ku = .app) (hpr : g.get ⟨f, .prin⟩ = ⟨u, .prin⟩) :
    (stepCommute_spec hWF hne hf hu hku hpr).k = 4 := by
  simp [stepCommute_spec]

private theorem stepCommute_spec_kind_new {g : Net} (hWF : g.WellFormed) {f u : NodeId} {ku : NodeKind}
    (hne : f ≠ u) (hf : g.kindOf f = .fan) (hu : g.kindOf u = ku)
    (hku : ku = .lam ∨ ku = .app) (hpr : g.get ⟨f, .prin⟩ = ⟨u, .prin⟩) (j : Fin 4) :
    (stepCommute g f u ku).kindOf (g.nodes.length + j.val) =
      match j.val with | 0 => ku | 1 => ku | _ => .fan := by
  have hk4 := stepCommute_spec_k hWF hne hf hu hku hpr
  have h1 := (stepCommute_spec hWF hne hf hu hku hpr).kind_new ⟨j.val, hk4.symm ▸ j.isLt⟩
  fin_cases j <;> simpa [stepCommute_spec] using h1

private theorem stepCommute_spec_boundary {g : Net} (hWF : g.WellFormed) {f u : NodeId} {ku : NodeKind}
    (hne : f ≠ u) (hf : g.kindOf f = .fan) (hu : g.kindOf u = ku)
    (hku : ku = .lam ∨ ku = .app) (hpr : g.get ⟨f, .prin⟩ = ⟨u, .prin⟩) (j : Fin 4) :
    (stepCommute_spec hWF hne hf hu hku hpr).boundary ⟨j.val, (stepCommute_spec_k hWF hne hf hu hku hpr).symm ▸ j.isLt⟩ =
      match j.val with
      | 0 => ⟨f, .aux1⟩
      | 1 => ⟨f, .aux2⟩
      | 2 => ⟨u, .aux1⟩
      | _ => ⟨u, .aux2⟩ := by
  fin_cases j <;> simp [stepCommute_spec]

private theorem stepCommute_spec_int_get {g : Net} (hWF : g.WellFormed) {f u : NodeId} {ku : NodeKind}
    (hne : f ≠ u) (hf : g.kindOf f = .fan) (hu : g.kindOf u = ku)
    (hku : ku = .lam ∨ ku = .app) (hpr : g.get ⟨f, .prin⟩ = ⟨u, .prin⟩) (j : Fin 4) (p : Port)
    (hnp : p ≠ .prin) :
    ∃ j' : Fin 4, ∃ p' : Port, commuteIntGet j p = some (j', p') ∧
      (stepCommute g f u ku).get ⟨g.nodes.length + j.val, p⟩ = ⟨g.nodes.length + j'.val, p'⟩ := by
  have hk4 := stepCommute_spec_k hWF hne hf hu hku hpr
  have hhas : ((stepCommute_spec hWF hne hf hu hku hpr).newKind ⟨j.val, hk4.symm ▸ j.isLt⟩).hasPort p = true := by
    simp only [stepCommute_spec]
    rcases hku with rfl | rfl <;> fin_cases j <;> cases p <;> rfl
  obtain ⟨⟨j'v, hj'⟩, p', hint, _, _, hget⟩ :=
    (stepCommute_spec hWF hne hf hu hku hpr).int_spec ⟨j.val, hk4.symm ▸ j.isLt⟩ p hnp hhas
  refine ⟨⟨j'v, hk4 ▸ hj'⟩, p', ?_, hget⟩
  simpa [stepCommute_spec] using hint

/-! ## Section 1: Port Polarity (`PolNet`) and Zero-Eraser Needed Reduction -/

/-- Polarity of an active endpoint (`true` = producer/`+`, `false` = consumer/`-`).
Every `.era` is `era-` (`false`), and `.fan` polarity is controlled by `fanDir : NodeId → Bool`
(`true` = `fan+` duplicator with `prin = -`, `aux1/2 = +`; `false` = `fan-` co-fan). -/
def epPol (g : Net) (fanDir : NodeId → Bool) (e : Endpoint) : Bool :=
  match g.kindOf e.node, e.port with
  | .root, .prin => false
  | .lam,  .prin => true
  | .lam,  .aux1 => true
  | .lam,  .aux2 => false
  | .app,  .prin => false
  | .app,  .aux1 => true
  | .app,  .aux2 => false
  | .fan,  .prin => !(fanDir e.node)
  | .fan,  .aux1 => fanDir e.node
  | .fan,  .aux2 => fanDir e.node
  | .era,  .prin => false
  | _,     _     => false

/-- Every active edge connects a `+` endpoint to a `-` endpoint (so ZERO `era+` nodes exist). -/
def PolNet (g : Net) (fanDir : NodeId → Bool) : Prop :=
  ∀ e : Endpoint, g.Active e → epPol g fanDir (g.get e) = !(epPol g fanDir e)

theorem epPol_eq_of_kind_dir {g₁ g₂ : Net} {d₁ d₂ : NodeId → Bool} {e : Endpoint}
    (hk : g₁.kindOf e.node = g₂.kindOf e.node)
    (hd : g₁.kindOf e.node = .fan → d₁ e.node = d₂ e.node) :
    epPol g₁ d₁ e = epPol g₂ d₂ e := by
  unfold epPol
  rw [hk]
  cases h : g₂.kindOf e.node with
  | fan => rw [hd (hk.trans h)]
  | root => cases e.port <;> rfl
  | lam => cases e.port <;> rfl
  | app => cases e.port <;> rfl
  | era => cases e.port <;> rfl
  | dead => cases e.port <;> rfl

/-- Helper for `annihilate2`: if `pairInv p1 p2 q1 q2` (`p1 ↔ q1`, `p2 ↔ q2`) flips polarity
on `{p1, p2, q1, q2}`, then `follow g.get (inQuad p1 p2 q1 q2) (pairInv p1 p2 q1 q2) k`
flips polarity on every active endpoint! -/
private theorem epPol_follow_annih {g : Net} {d : NodeId → Bool}
    (hpol : PolNet g d) {u v : NodeId} {g' : Net} (sp : AnnihSpec g g' u v)
    (hτ1 : epPol g d sp.q1 = !(epPol g d sp.p1))
    (hτ2 : epPol g d sp.q2 = !(epPol g d sp.p2)) :
    ∀ k (e : Endpoint), g.Active e →
      epPol g d (follow g.get (inQuad sp.p1 sp.p2 sp.q1 sp.q2) (pairInv sp.p1 sp.p2 sp.q1 sp.q2) k e) =
        !(epPol g d e) := by
  have hτ_pol : ∀ x, inQuad sp.p1 sp.p2 sp.q1 sp.q2 x = true →
      epPol g d (pairInv sp.p1 sp.p2 sp.q1 sp.q2 x) = !(epPol g d x) := by
    intro x hx
    simp only [inQuad, Bool.or_eq_true, beq_iff_eq] at hx
    rcases hx with ((rfl | rfl) | rfl) | rfl
    · simp [pairInv, hτ1]
    · simp [pairInv, sp.h12.symm, sp.h2q1, hτ2]
    · simp [pairInv, sp.h1q1.symm, hτ1]
    · simp [pairInv, sp.h1q2.symm, sp.h2q2.symm, sp.hq12.symm, hτ2]
  have hτ_act : ∀ x, inQuad sp.p1 sp.p2 sp.q1 sp.q2 x = true →
      g.Active (pairInv sp.p1 sp.p2 sp.q1 sp.q2 x) := by
    intro x hx
    simp only [inQuad, Bool.or_eq_true, beq_iff_eq] at hx
    rcases hx with ((rfl | rfl) | rfl) | rfl
    · simp [pairInv, sp.hq1]
    · simp [pairInv, sp.h12.symm, sp.h2q1, sp.hq2]
    · simp [pairInv, sp.h1q1.symm, sp.hp1]
    · simp [pairInv, sp.h1q2.symm, sp.h2q2.symm, sp.hq12.symm, sp.hp2]
  intro k
  induction k with
  | zero => intro e he; exact hpol e he
  | succ m ih =>
    intro e he
    simp only [follow]
    cases hin : inQuad sp.p1 sp.p2 sp.q1 sp.q2 (g.get e) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hpol e he
    | true =>
      simp only [↓reduceIte]
      rw [ih _ (hτ_act _ hin), hτ_pol _ hin, hpol e he, Bool.not_not]

/-- `PolNet` is preserved by `stepAppLam` (same `fanDir`). -/
theorem PolNet.stepAppLam {g : Net} {d : NodeId → Bool} {a l : NodeId}
    (hWF : g.WellFormed) (hpol : PolNet g d)
    (hact : g.isActivePair a l = true)
    (ha : g.kindOf a = .app) (hl : g.kindOf l = .lam) :
    PolNet (g.stepAppLam a l) d := by
  have hne : a ≠ l := by
    unfold Net.isActivePair at hact; simp only [Bool.and_eq_true, bne_iff_ne] at hact; exact hact.1.1.1
  have hpr : g.get ⟨a, .prin⟩ = ⟨l, .prin⟩ := by
    unfold Net.isActivePair at hact; simp only [Bool.and_eq_true, beq_iff_eq] at hact; exact hact.1.1.2
  let sp := annihilate2_spec hWF hne (Or.inr (Or.inl ha)) (Or.inl hl) hpr
    (p1 := ⟨a, .aux1⟩) (p2 := ⟨a, .aux2⟩) (q1 := ⟨l, .aux2⟩) (q2 := ⟨l, .aux1⟩)
    (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
  have hWF' := stepAppLam_wellFormed hWF hne ha hl hpr
  have hfol := epPol_follow_annih hpol sp
    (by simp [sp, annihilate2_spec, epPol, ha, hl])
    (by simp [sp, annihilate2_spec, epPol, ha, hl])
  intro e he
  have he' := (sp.active_iff e).mp he
  have ht' := (sp.active_iff _).mp (hWF'.target_active e he)
  have hke : (g.stepAppLam a l).kindOf e.node = g.kindOf e.node := by
    change (g.annihilate2 a l ⟨a, .aux1⟩ ⟨a, .aux2⟩ ⟨l, .aux2⟩ ⟨l, .aux1⟩).kindOf e.node = _
    rw [sp.kind_eq e.node]; simp [he'.1, he'.2.1]
  have hkt : (g.stepAppLam a l).kindOf ((g.stepAppLam a l).get e).node =
      g.kindOf ((g.stepAppLam a l).get e).node := by
    change (g.annihilate2 a l ⟨a, .aux1⟩ ⟨a, .aux2⟩ ⟨l, .aux2⟩ ⟨l, .aux1⟩).kindOf _ = _
    rw [sp.kind_eq]; simp [ht'.1, ht'.2.1]
  rw [epPol_eq_of_kind_dir hkt (fun _ => rfl), epPol_eq_of_kind_dir hke (fun _ => rfl)]
  change epPol g d ((g.annihilate2 a l ⟨a, .aux1⟩ ⟨a, .aux2⟩ ⟨l, .aux2⟩ ⟨l, .aux1⟩).get e) = _
  rw [sp.get_eq e he]
  exact hfol 2 e he'.2.2

/-- `PolNet` is preserved by `stepFanFan` (same `fanDir`). -/
theorem PolNet.stepFanFan {g : Net} {d : NodeId → Bool} {f₁ f₂ : NodeId}
    (hWF : g.WellFormed) (hpol : PolNet g d)
    (hact : g.isActivePair f₁ f₂ = true)
    (hf₁ : g.kindOf f₁ = .fan) (hf₂ : g.kindOf f₂ = .fan) :
    PolNet (g.stepFanFan f₁ f₂) d := by
  have hne : f₁ ≠ f₂ := by
    unfold Net.isActivePair at hact; simp only [Bool.and_eq_true, bne_iff_ne] at hact; exact hact.1.1.1
  have hpr : g.get ⟨f₁, .prin⟩ = ⟨f₂, .prin⟩ := by
    unfold Net.isActivePair at hact; simp only [Bool.and_eq_true, beq_iff_eq] at hact; exact hact.1.1.2
  have hlt1 : f₁ < g.nodes.length := lt_of_kindOf_ne_dead (by rw [hf₁]; decide)
  have hdir_opp : d f₂ = !(d f₁) := by
    have h1 := hpol ⟨f₁, .prin⟩ ⟨hlt1, by simp [hf₁, NodeKind.hasPort]⟩
    rw [hpr] at h1; simp only [epPol, hf₁, hf₂, Bool.not_not] at h1
    cases h1d : d f₁ <;> cases h2d : d f₂ <;> simp_all
  let sp := annihilate2_spec hWF hne (Or.inr (Or.inr hf₁)) (Or.inr (Or.inr hf₂)) hpr
    (p1 := ⟨f₁, .aux1⟩) (p2 := ⟨f₁, .aux2⟩) (q1 := ⟨f₂, .aux1⟩) (q2 := ⟨f₂, .aux2⟩)
    (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
  have hWF' := stepFanFan_wellFormed hWF hne hf₁ hf₂ hpr
  have hfol := epPol_follow_annih hpol sp
    (by simp [sp, annihilate2_spec, epPol, hf₁, hf₂, hdir_opp])
    (by simp [sp, annihilate2_spec, epPol, hf₁, hf₂, hdir_opp])
  intro e he
  have he' := (sp.active_iff e).mp he
  have ht' := (sp.active_iff _).mp (hWF'.target_active e he)
  have hke : (g.stepFanFan f₁ f₂).kindOf e.node = g.kindOf e.node := by
    change (g.annihilate2 f₁ f₂ ⟨f₁, .aux1⟩ ⟨f₁, .aux2⟩ ⟨f₂, .aux1⟩ ⟨f₂, .aux2⟩).kindOf e.node = _
    rw [sp.kind_eq e.node]; simp [he'.1, he'.2.1]
  have hkt : (g.stepFanFan f₁ f₂).kindOf ((g.stepFanFan f₁ f₂).get e).node =
      g.kindOf ((g.stepFanFan f₁ f₂).get e).node := by
    change (g.annihilate2 f₁ f₂ ⟨f₁, .aux1⟩ ⟨f₁, .aux2⟩ ⟨f₂, .aux1⟩ ⟨f₂, .aux2⟩).kindOf _ = _
    rw [sp.kind_eq]; simp [ht'.1, ht'.2.1]
  rw [epPol_eq_of_kind_dir hkt (fun _ => rfl), epPol_eq_of_kind_dir hke (fun _ => rfl)]
  change epPol g d ((g.annihilate2 f₁ f₂ ⟨f₁, .aux1⟩ ⟨f₁, .aux2⟩ ⟨f₂, .aux1⟩ ⟨f₂, .aux2⟩).get e) = _
  rw [sp.get_eq e he]
  exact hfol 2 e he'.2.2

/-- Updated `fanDir` after `stepFanLam` or `stepFanApp` (`N+2` is `fan-`, `N+3` is `fan+`). -/
def fanDirCommute (g : Net) (d : NodeId → Bool) : NodeId → Bool := fun id =>
  if id == g.nodes.length + 2 then false
  else if id == g.nodes.length + 3 then true
  else d id

/-- Shared conjugation proof for `PolNet` preservation under `stepCommute` (`stepFanLam` & `stepFanApp`). -/
private theorem PolNet.stepCommute_aux {g : Net} {d : NodeId → Bool} {f u : NodeId} {ku : NodeKind}
    (hWF : g.WellFormed) (hpol : PolNet g d)
    (hne : f ≠ u) (hf : g.kindOf f = .fan) (hu : g.kindOf u = ku)
    (hku : ku = .lam ∨ ku = .app) (hpr : g.get ⟨f, .prin⟩ = ⟨u, .prin⟩)
    (hpol_b : ∀ j : Fin 4,
      epPol (stepCommute g f u ku) (fanDirCommute g d) ⟨g.nodes.length + j.val, .prin⟩ =
      epPol g d ((stepCommute_spec hWF hne hf hu hku hpr).boundary ⟨j.val, j.isLt⟩))
    (hpol_int : ∀ (j : Fin 4) (p : Port), p ≠ .prin →
      epPol (stepCommute g f u ku) (fanDirCommute g d) ((stepCommute g f u ku).get ⟨g.nodes.length + j.val, p⟩) =
      !(epPol (stepCommute g f u ku) (fanDirCommute g d) ⟨g.nodes.length + j.val, p⟩)) :
    PolNet (stepCommute g f u ku) (fanDirCommute g d) := by
  set d' := fanDirCommute g d
  let sp := stepCommute_spec hWF hne hf hu hku hpr
  have hk4 : sp.k = 4 := stepCommute_spec_k hWF hne hf hu hku hpr
  have hlen : (stepCommute g f u ku).nodes.length = g.nodes.length + 4 := by rw [sp.len_eq, hk4]
  have hφ_pol : ∀ x, g.Active x → x ≠ ⟨f, .prin⟩ → x ≠ ⟨u, .prin⟩ →
      epPol (stepCommute g f u ku) d' (sp.φ x) = epPol g d x := by
    intro x hx hxf hxu
    by_cases hhit : ∃ j : Fin sp.k, x = sp.boundary j
    · rcases hhit with ⟨j, rfl⟩
      rw [sp.φ_boundary j]
      exact hpol_b ⟨j.val, hk4 ▸ j.isLt⟩
    · have hout : ∀ j : Fin sp.k, x ≠ sp.boundary j := fun j h => hhit ⟨j, h⟩
      rw [sp.φ_other x hout]
      have hnf : x.node ≠ f := fun heq => by
        rcases sp.boundary_cover x hx (Or.inl heq) hxf hxu with ⟨j, hj⟩
        exact hout j hj.symm
      have hnu : x.node ≠ u := fun heq => by
        rcases sp.boundary_cover x hx (Or.inr heq) hxf hxu with ⟨j, hj⟩
        exact hout j hj.symm
      have hk' : (stepCommute g f u ku).kindOf x.node = g.kindOf x.node := by
        rw [sp.kind_old x.node hx.1]; simp [hnf, hnu]
      have hd' : d' x.node = d x.node := by
        have hlt : (x.node : Nat) < g.nodes.length := hx.1
        have h2 : x.node ≠ g.nodes.length + 2 := by dsimp [NodeId] at *; omega
        have h3 : x.node ≠ g.nodes.length + 3 := by dsimp [NodeId] at *; omega
        simp [d', fanDirCommute, h2, h3]
      exact epPol_eq_of_kind_dir hk' (fun _ => hd')
  have hψ_spec : ∀ y, (stepCommute g f u ku).Active y → (y.node < g.nodes.length ∨ y.port = .prin) →
      g.Active (sp.ψ y) ∧ sp.ψ y ≠ ⟨f, .prin⟩ ∧ sp.ψ y ≠ ⟨u, .prin⟩ ∧
      epPol g d (sp.ψ y) = epPol (stepCommute g f u ku) d' y := by
    intro y hy hyext
    by_cases hlt : y.node < g.nodes.length
    · have hnf : y.node ≠ f := fun heq => by
        have := hy.2; rw [sp.kind_old y.node hlt] at this; simp [heq, NodeKind.hasPort] at this
      have hnu : y.node ≠ u := fun heq => by
        have := hy.2; rw [sp.kind_old y.node hlt] at this; simp [heq, NodeKind.hasPort] at this
      have hnotnew : ∀ j : Fin sp.k, y ≠ ⟨g.nodes.length + j.val, .prin⟩ := fun j heq => by
        have := congrArg Endpoint.node heq; dsimp only [NodeId] at this hlt; omega
      rw [sp.ψ_other y hnotnew]
      have hk' : (stepCommute g f u ku).kindOf y.node = g.kindOf y.node := by
        rw [sp.kind_old y.node hlt]; simp [hnf, hnu]
      have hd' : d' y.node = d y.node := by
        have h2 : y.node ≠ g.nodes.length + 2 := by dsimp [NodeId] at hlt ⊢; omega
        have h3 : y.node ≠ g.nodes.length + 3 := by dsimp [NodeId] at hlt ⊢; omega
        simp [d', fanDirCommute, h2, h3]
      refine ⟨⟨hlt, by rw [← hk']; exact hy.2⟩,
        fun h => hnf (congrArg Endpoint.node h), fun h => hnu (congrArg Endpoint.node h),
        (epPol_eq_of_kind_dir hk' (fun _ => hd')).symm⟩
    · have hpr_y : y.port = .prin := hyext.resolve_left hlt
      have hlt4 : y.node < g.nodes.length + 4 := by rw [← hlen]; exact hy.1
      have hge : g.nodes.length ≤ y.node := Nat.le_of_not_lt hlt
      let j : Fin sp.k := ⟨y.node - g.nodes.length, hk4.symm ▸ Nat.sub_lt_left_of_lt_add hge hlt4⟩
      have hy_eq : y = ⟨g.nodes.length + j.val, .prin⟩ := by
        cases y; simp only at hpr_y hge ⊢; subst hpr_y
        congr 1; exact (Nat.add_sub_of_le hge).symm
      rw [hy_eq, sp.ψ_new j]
      refine ⟨sp.boundary_active j,
        fun h => sp.boundary_ne_prin j (congrArg Endpoint.port h),
        fun h => sp.boundary_ne_prin j (congrArg Endpoint.port h),
        (hpol_b ⟨j.val, hk4 ▸ j.isLt⟩).symm⟩
  intro y hy
  by_cases hyext : y.node < g.nodes.length ∨ y.port = .prin
  · have ⟨hψA, hψf, hψu, hψpol⟩ := hψ_spec y hy hyext
    rw [sp.get_ext y hy hyext]
    have htA := hWF.target_active _ hψA
    have htf : g.get (sp.ψ y) ≠ ⟨f, .prin⟩ := fun heq => by
      have hs := hWF.symm _ hψA; rw [heq, hpr] at hs; exact hψu hs.symm
    have htu : g.get (sp.ψ y) ≠ ⟨u, .prin⟩ := fun heq => by
      have hpr2 : g.get ⟨u, .prin⟩ = ⟨f, .prin⟩ := by
        have hfA : g.Active ⟨f, .prin⟩ := ⟨lt_of_kindOf_ne_dead (by rw [hf]; decide), by simp [hf, NodeKind.hasPort]⟩
        rw [← hpr, hWF.symm _ hfA]
      have hs := hWF.symm _ hψA; rw [heq, hpr2] at hs; exact hψf hs.symm
    rw [hφ_pol _ htA htf htu, hpol _ hψA, hψpol]
  · have hge : g.nodes.length ≤ y.node := Nat.le_of_not_lt (mt Or.inl hyext)
    have hnp : y.port ≠ .prin := mt Or.inr hyext
    have hlt4 : y.node < g.nodes.length + 4 := by rw [← hlen]; exact hy.1
    let j : Fin 4 := ⟨y.node - g.nodes.length, Nat.sub_lt_left_of_lt_add hge hlt4⟩
    have hy_eq : y = ⟨g.nodes.length + j.val, y.port⟩ := by
      cases y; simp only at hge ⊢; congr 1; exact (Nat.add_sub_of_le hge).symm
    rw [hy_eq]
    exact hpol_int j y.port hnp

theorem PolNet.stepFanLam {g : Net} {d : NodeId → Bool} {f l : NodeId}
    (hWF : g.WellFormed) (hpol : PolNet g d)
    (hact : g.isActivePair f l = true)
    (hf : g.kindOf f = .fan) (hl : g.kindOf l = .lam) :
    PolNet (g.stepFanLam f l) (fanDirCommute g d) := by
  have hne : f ≠ l := by
    unfold Net.isActivePair at hact; simp only [Bool.and_eq_true, bne_iff_ne] at hact; exact hact.1.1.1
  have hpr : g.get ⟨f, .prin⟩ = ⟨l, .prin⟩ := by
    unfold Net.isActivePair at hact; simp only [Bool.and_eq_true, beq_iff_eq] at hact; exact hact.1.1.2
  have hlt_f : f < g.nodes.length := lt_of_kindOf_ne_dead (by rw [hf]; decide)
  have hdir_f : d f = true := by
    have h1 := hpol ⟨f, .prin⟩ ⟨hlt_f, by simp [hf, NodeKind.hasPort]⟩
    rw [hpr] at h1; simp only [epPol, hf, hl] at h1
    cases hd : d f <;> simp [hd] at h1; rfl
  have hk0 : (stepCommute g f l .lam).kindOf g.nodes.length = .lam := by
    simpa using stepCommute_spec_kind_new hWF hne hf hl (Or.inl rfl) hpr ⟨0, by decide⟩
  have hk1 : (stepCommute g f l .lam).kindOf (g.nodes.length + 1) = .lam := by
    simpa using stepCommute_spec_kind_new hWF hne hf hl (Or.inl rfl) hpr ⟨1, by decide⟩
  have hk2 : (stepCommute g f l .lam).kindOf (g.nodes.length + 2) = .fan := by
    simpa using stepCommute_spec_kind_new hWF hne hf hl (Or.inl rfl) hpr ⟨2, by decide⟩
  have hk3 : (stepCommute g f l .lam).kindOf (g.nodes.length + 3) = .fan := by
    simpa using stepCommute_spec_kind_new hWF hne hf hl (Or.inl rfl) hpr ⟨3, by decide⟩
  have hd2 : fanDirCommute g d (g.nodes.length + 2) = false := by simp [fanDirCommute]
  have hd3 : fanDirCommute g d (g.nodes.length + 3) = true := by simp [fanDirCommute]
  change PolNet (stepCommute g f l .lam) (fanDirCommute g d)
  apply PolNet.stepCommute_aux hWF hpol hne hf hl (Or.inl rfl) hpr
  · intro j
    rw [stepCommute_spec_boundary hWF hne hf hl (Or.inl rfl) hpr j]
    fin_cases j
    · simp [epPol, hk0, hf, hdir_f]
    · simp [epPol, hk1, hf, hdir_f]
    · simp [epPol, hk2, hl, hd2]
    · simp [epPol, hk3, hl, hd3]
  · intro j p hnp
    obtain ⟨j', p', hint, hget⟩ := stepCommute_spec_int_get hWF hne hf hl (Or.inl rfl) hpr j p hnp
    rw [hget]
    fin_cases j <;> cases p
    all_goals first
      | exact absurd rfl hnp
      | (simp only [commuteIntGet, Option.some.injEq, Prod.mk.injEq] at hint
         rcases hint with ⟨rfl, rfl⟩
         simp [epPol, hk0, hk1, hk2, hk3, hd2, hd3])

theorem PolNet.stepFanApp {g : Net} {d : NodeId → Bool} {f a : NodeId}
    (hWF : g.WellFormed) (hpol : PolNet g d)
    (hact : g.isActivePair f a = true)
    (hf : g.kindOf f = .fan) (ha : g.kindOf a = .app) :
    PolNet (g.stepFanApp f a) (fanDirCommute g d) := by
  have hne : f ≠ a := by
    unfold Net.isActivePair at hact; simp only [Bool.and_eq_true, bne_iff_ne] at hact; exact hact.1.1.1
  have hpr : g.get ⟨f, .prin⟩ = ⟨a, .prin⟩ := by
    unfold Net.isActivePair at hact; simp only [Bool.and_eq_true, beq_iff_eq] at hact; exact hact.1.1.2
  have hlt_f : f < g.nodes.length := lt_of_kindOf_ne_dead (by rw [hf]; decide)
  have hdir_f : d f = false := by
    have h1 := hpol ⟨f, .prin⟩ ⟨hlt_f, by simp [hf, NodeKind.hasPort]⟩
    rw [hpr] at h1; simp only [epPol, hf, ha] at h1
    cases hd : d f <;> simp [hd] at h1; rfl
  have hk0 : (stepCommute g f a .app).kindOf g.nodes.length = .app := by
    simpa using stepCommute_spec_kind_new hWF hne hf ha (Or.inr rfl) hpr ⟨0, by decide⟩
  have hk1 : (stepCommute g f a .app).kindOf (g.nodes.length + 1) = .app := by
    simpa using stepCommute_spec_kind_new hWF hne hf ha (Or.inr rfl) hpr ⟨1, by decide⟩
  have hk2 : (stepCommute g f a .app).kindOf (g.nodes.length + 2) = .fan := by
    simpa using stepCommute_spec_kind_new hWF hne hf ha (Or.inr rfl) hpr ⟨2, by decide⟩
  have hk3 : (stepCommute g f a .app).kindOf (g.nodes.length + 3) = .fan := by
    simpa using stepCommute_spec_kind_new hWF hne hf ha (Or.inr rfl) hpr ⟨3, by decide⟩
  have hd2 : fanDirCommute g d (g.nodes.length + 2) = false := by simp [fanDirCommute]
  have hd3 : fanDirCommute g d (g.nodes.length + 3) = true := by simp [fanDirCommute]
  change PolNet (stepCommute g f a .app) (fanDirCommute g d)
  apply PolNet.stepCommute_aux hWF hpol hne hf ha (Or.inr rfl) hpr
  · intro j
    rw [stepCommute_spec_boundary hWF hne hf ha (Or.inr rfl) hpr j]
    fin_cases j
    · simp [epPol, hk0, hf, hdir_f]
    · simp [epPol, hk1, hf, hdir_f]
    · simp [epPol, hk2, ha, hd2]
    · simp [epPol, hk3, ha, hd3]
  · intro j p hnp
    obtain ⟨j', p', hint, hget⟩ := stepCommute_spec_int_get hWF hne hf ha (Or.inr rfl) hpr j p hnp
    rw [hget]
    fin_cases j <;> cases p
    all_goals first
      | exact absurd rfl hnp
      | (simp only [commuteIntGet, Option.some.injEq, Prod.mk.injEq] at hint
         rcases hint with ⟨rfl, rfl⟩
         simp [epPol, hk0, hk1, hk2, hk3, hd2, hd3])

/-- **Zero-Eraser Needed Reduction:**
In any `PolNet`, every active pair `(u, v)` returned by `FindRedexRel` from a `+`-endpoint
is strictly one of the 4 non-eraser rules (`@-λ`, `@-Δ-`, `Δ+-λ`, `Δ+-Δ-`)! -/
theorem findRedex_pol_cases {g : Net} {d : NodeId → Bool}
    (hWF : g.WellFormed) (hpol : PolNet g d)
    {lams e bs u v}
    (he : g.Active e) (hepol : epPol g d e = true)
    (hrel : FindRedexRel g lams e bs (some (u, v))) :
    (g.kindOf u = .app ∧ g.kindOf v = .lam) ∨
    (g.kindOf u = .app ∧ g.kindOf v = .fan ∧ d v = false) ∨
    (g.kindOf u = .fan ∧ d u = true ∧ g.kindOf v = .lam) ∨
    (g.kindOf u = .fan ∧ d u = true ∧ g.kindOf v = .fan ∧ d v = false) := by
  generalize hres : (some (u, v) : Option (NodeId × NodeId)) = r at hrel
  induction hrel generalizing u v with
  | @lam_prin _ e _ _ hk hp _ ih =>
    have ha2 : g.Active ⟨e.node, .aux2⟩ := ⟨he.1, by simp [hk, NodeKind.hasPort]⟩
    have hpol2 : epPol g d (g.get ⟨e.node, .aux2⟩) = true := by
      rw [hpol _ ha2]; simp [epPol, hk]
    exact ih (hWF.target_active _ ha2) hpol2 hres
  | lam_var _ _ _ => cases hres
  | @app_active _ e _ hk hp hpr hact =>
    cases hres
    have hap : g.Active ⟨e.node, .prin⟩ := ⟨he.1, by simp [hk, NodeKind.hasPort]⟩
    have hpolt : epPol g d (g.get ⟨e.node, .prin⟩) = true := by
      rw [hpol _ hap]; simp [epPol, hk]
    have hpr_eq : g.get ⟨e.node, .prin⟩ = ⟨(g.get ⟨e.node, .prin⟩).node, .prin⟩ := by
      cases h1 : g.get ⟨e.node, .prin⟩; simp only [h1] at hpr; rw [hpr]
    rw [hpr_eq] at hpolt
    unfold epPol at hpolt; dsimp only at hpolt
    cases hkv : g.kindOf (g.get ⟨e.node, .prin⟩).node with
    | lam => exact Or.inl ⟨hk, rfl⟩
    | fan =>
      rw [hkv] at hpolt; dsimp only at hpolt
      have hdf : d (g.get ⟨e.node, .prin⟩).node = false := by
        cases h1 : d (g.get ⟨e.node, .prin⟩).node <;> simp [h1] at hpolt; rfl
      exact Or.inr (Or.inl ⟨hk, rfl, hdf⟩)
    | root => rw [hkv] at hpolt; cases hpolt
    | app => rw [hkv] at hpolt; cases hpolt
    | era => rw [hkv] at hpolt; cases hpolt
    | dead => rw [hkv] at hpolt; cases hpolt
  | @app_fn_some _ e _ _ hk hp _ _ ih =>
    have hap : g.Active ⟨e.node, .prin⟩ := ⟨he.1, by simp [hk, NodeKind.hasPort]⟩
    have hpolt : epPol g d (g.get ⟨e.node, .prin⟩) = true := by
      rw [hpol _ hap]; simp [epPol, hk]
    exact ih (hWF.target_active _ hap) hpolt hres
  | @app_fn_none _ e _ _ hk hp _ _ _ _ ih2 =>
    have ha2 : g.Active ⟨e.node, .aux2⟩ := ⟨he.1, by simp [hk, NodeKind.hasPort]⟩
    have hpolt : epPol g d (g.get ⟨e.node, .aux2⟩) = true := by
      rw [hpol _ ha2]; simp [epPol, hk]
    exact ih2 (hWF.target_active _ ha2) hpolt hres
  | @fan_aux1_active _ e _ hk hp hpr hact =>
    cases hres
    have hdu : d e.node = true := by unfold epPol at hepol; rw [hk, hp] at hepol; exact hepol
    have hap : g.Active ⟨e.node, .prin⟩ := ⟨he.1, by simp [hk, NodeKind.hasPort]⟩
    have hpolt : epPol g d (g.get ⟨e.node, .prin⟩) = true := by
      rw [hpol _ hap]; simp [epPol, hk, hdu]
    have hpr_eq : g.get ⟨e.node, .prin⟩ = ⟨(g.get ⟨e.node, .prin⟩).node, .prin⟩ := by
      cases h1 : g.get ⟨e.node, .prin⟩; simp only [h1] at hpr; rw [hpr]
    rw [hpr_eq] at hpolt
    unfold epPol at hpolt; dsimp only at hpolt
    cases hkv : g.kindOf (g.get ⟨e.node, .prin⟩).node with
    | lam => exact Or.inr (Or.inr (Or.inl ⟨hk, hdu, rfl⟩))
    | fan =>
      rw [hkv] at hpolt; dsimp only at hpolt
      have hdf : d (g.get ⟨e.node, .prin⟩).node = false := by
        cases h1 : d (g.get ⟨e.node, .prin⟩).node <;> simp [h1] at hpolt; rfl
      exact Or.inr (Or.inr (Or.inr ⟨hk, hdu, rfl, hdf⟩))
    | root => rw [hkv] at hpolt; cases hpolt
    | app => rw [hkv] at hpolt; cases hpolt
    | era => rw [hkv] at hpolt; cases hpolt
    | dead => rw [hkv] at hpolt; cases hpolt
  | @fan_aux1_step _ e _ _ hk hp _ _ ih =>
    have hdu : d e.node = true := by unfold epPol at hepol; rw [hk, hp] at hepol; exact hepol
    have hap : g.Active ⟨e.node, .prin⟩ := ⟨he.1, by simp [hk, NodeKind.hasPort]⟩
    have hpolt : epPol g d (g.get ⟨e.node, .prin⟩) = true := by
      rw [hpol _ hap]; simp [epPol, hk, hdu]
    exact ih (hWF.target_active _ hap) hpolt hres
  | @fan_aux2_active _ e _ hk hp hpr hact =>
    cases hres
    have hdu : d e.node = true := by unfold epPol at hepol; rw [hk, hp] at hepol; exact hepol
    have hap : g.Active ⟨e.node, .prin⟩ := ⟨he.1, by simp [hk, NodeKind.hasPort]⟩
    have hpolt : epPol g d (g.get ⟨e.node, .prin⟩) = true := by
      rw [hpol _ hap]; simp [epPol, hk, hdu]
    have hpr_eq : g.get ⟨e.node, .prin⟩ = ⟨(g.get ⟨e.node, .prin⟩).node, .prin⟩ := by
      cases h1 : g.get ⟨e.node, .prin⟩; simp only [h1] at hpr; rw [hpr]
    rw [hpr_eq] at hpolt
    unfold epPol at hpolt; dsimp only at hpolt
    cases hkv : g.kindOf (g.get ⟨e.node, .prin⟩).node with
    | lam => exact Or.inr (Or.inr (Or.inl ⟨hk, hdu, rfl⟩))
    | fan =>
      rw [hkv] at hpolt; dsimp only at hpolt
      have hdf : d (g.get ⟨e.node, .prin⟩).node = false := by
        cases h1 : d (g.get ⟨e.node, .prin⟩).node <;> simp [h1] at hpolt; rfl
      exact Or.inr (Or.inr (Or.inr ⟨hk, hdu, rfl, hdf⟩))
    | root => rw [hkv] at hpolt; cases hpolt
    | app => rw [hkv] at hpolt; cases hpolt
    | era => rw [hkv] at hpolt; cases hpolt
    | dead => rw [hkv] at hpolt; cases hpolt
  | @fan_aux2_step _ e _ _ hk hp _ _ ih =>
    have hdu : d e.node = true := by unfold epPol at hepol; rw [hk, hp] at hepol; exact hepol
    have hap : g.Active ⟨e.node, .prin⟩ := ⟨he.1, by simp [hk, NodeKind.hasPort]⟩
    have hpolt : epPol g d (g.get ⟨e.node, .prin⟩) = true := by
      rw [hpol _ hap]; simp [epPol, hk, hdu]
    exact ih (hWF.target_active _ hap) hpolt hres
  | @fan_prin_false _ e _ _ hk hp _ ih =>
    have hdu : d e.node = false := by
      unfold epPol at hepol; rw [hk, hp] at hepol
      cases h1 : d e.node <;> simp_all
    have ha1 : g.Active ⟨e.node, .aux1⟩ := ⟨he.1, by simp [hk, NodeKind.hasPort]⟩
    have hpolt : epPol g d (g.get ⟨e.node, .aux1⟩) = true := by
      rw [hpol _ ha1]; simp [epPol, hk, hdu]
    exact ih (hWF.target_active _ ha1) hpolt hres
  | @fan_prin_true _ e _ _ hk hp _ ih =>
    have hdu : d e.node = false := by
      unfold epPol at hepol; rw [hk, hp] at hepol
      cases h1 : d e.node <;> simp_all
    have ha2 : g.Active ⟨e.node, .aux2⟩ := ⟨he.1, by simp [hk, NodeKind.hasPort]⟩
    have hpolt : epPol g d (g.get ⟨e.node, .aux2⟩) = true := by
      rw [hpol _ ha2]; simp [epPol, hk, hdu]
    exact ih (hWF.target_active _ ha2) hpolt hres

theorem findRedex_pol_cases_root {g : Net} {d : NodeId → Bool}
    (hWF : g.WellFormed) (hpol : PolNet g d) {u v}
    (hrel : FindRedexRel g [] (g.get ⟨0, .prin⟩) [] (some (u, v))) :
    (g.kindOf u = .app ∧ g.kindOf v = .lam) ∨
    (g.kindOf u = .app ∧ g.kindOf v = .fan ∧ d v = false) ∨
    (g.kindOf u = .fan ∧ d u = true ∧ g.kindOf v = .lam) ∨
    (g.kindOf u = .fan ∧ d u = true ∧ g.kindOf v = .fan ∧ d v = false) := by
  have hrA : g.Active ⟨0, .prin⟩ := ⟨hWF.root_pos, by simp [hWF.root_kind, NodeKind.hasPort]⟩
  have hpol0 : epPol g d (g.get ⟨0, .prin⟩) = true := by
    rw [hpol _ hrA]; simp [epPol, hWF.root_kind]
  exact findRedex_pol_cases hWF hpol (hWF.target_active _ hrA) hpol0 hrel

/-! ## Section 2: `EAL₁` Box-Depth ≤ 1 Typing (`EAL1Typed`) -/

/-- Port type in an `EAL₁` net: either depth 0 (`EALType`) or depth 1 (`SimpleType`). -/
inductive PortType : Type where
  | d0 (A : EALType)
  | d1 (S : SimpleType)
  deriving DecidableEq, Repr

/-- Wire compatibility across an edge: equal types at the same depth, OR a `prom` box
boundary connecting depth-0 `.bang S.toEAL` to depth-1 `S`! -/
def PortType.Compat : PortType → PortType → Prop
  | .d0 A, .d0 B => A = B
  | .d1 S, .d1 T => S = T
  | .d0 (.bang A), .d1 S => A = S.toEAL
  | .d1 S, .d0 (.bang A) => A = S.toEAL
  | _, _ => False

theorem PortType.Compat.symm {t₁ t₂ : PortType} (h : t₁.Compat t₂) : t₂.Compat t₁ := by
  cases t₁ with
  | d0 A =>
    cases t₂ with
    | d0 B => exact Eq.symm h
    | d1 S => cases A <;> exact h
  | d1 S =>
    cases t₂ with
    | d0 A => cases A <;> exact h
    | d1 T => exact Eq.symm h

theorem PortType.Compat.refl (t : PortType) : t.Compat t := by
  cases t <;> rfl

theorem SimpleType.toEAL_injective {S₁ S₂ : SimpleType} (h : S₁.toEAL = S₂.toEAL) : S₁ = S₂ := by
  induction S₁ generalizing S₂ with
  | base n =>
    cases S₂ with
    | base m => simp [SimpleType.toEAL] at h; rw [h]
    | arr _ _ => simp [SimpleType.toEAL] at h
  | arr a₁ b₁ iha ihb =>
    cases S₂ with
    | base _ => simp [SimpleType.toEAL] at h
    | arr a₂ b₂ =>
      simp only [SimpleType.toEAL, EALType.arr.injEq] at h
      rw [iha h.1, ihb h.2]

theorem PortType.Compat.trans_d1 {t₁ t₂ : PortType} {S : SimpleType}
    (h₁ : t₁.Compat (PortType.d1 S)) (h₂ : (PortType.d1 S).Compat t₂) : t₁.Compat t₂ := by
  cases t₁ with
  | d1 S₁ =>
    have : S₁ = S := h₁; subst this; exact h₂
  | d0 A₁ =>
    cases A₁ with
    | base _ => cases h₁
    | arr _ _ => cases h₁
    | bang B₁ =>
      have hB : B₁ = S.toEAL := h₁
      cases t₂ with
      | d1 S₂ =>
        have : S = S₂ := h₂; subst this; exact hB
      | d0 A₂ =>
        cases A₂ with
        | base _ => cases h₂
        | arr _ _ => cases h₂
        | bang B₂ =>
          have hB2 : B₂ = S.toEAL := h₂
          simp [PortType.Compat, hB, hB2]

/-- `PortType.Compat` is transitive across any intermediate `PortType`! -/
theorem PortType.Compat.trans {t₁ t₂ t₃ : PortType}
    (h₁ : t₁.Compat t₂) (h₂ : t₂.Compat t₃) : t₁.Compat t₃ := by
  cases t₂ with
  | d1 S => exact h₁.trans_d1 h₂
  | d0 A =>
    cases A with
    | base _ =>
      cases t₁ <;> cases t₃
      · exact Eq.trans h₁ h₂
      · cases h₂
      · cases h₁
      · cases h₁
    | arr _ _ =>
      cases t₁ <;> cases t₃
      · exact Eq.trans h₁ h₂
      · cases h₂
      · cases h₁
      · cases h₁
    | bang B =>
      cases t₁ with
      | d0 A₁ => have : A₁ = .bang B := h₁; subst this; exact h₂
      | d1 S₁ =>
        have h1 : B = S₁.toEAL := h₁
        cases t₃ with
        | d0 A₃ => have : .bang B = A₃ := h₂; subst this; exact h1
        | d1 S₃ => have h2 : B = S₃.toEAL := h₂; exact SimpleType.toEAL_injective (h1.symm.trans h2)

/-- `EAL₁` box-depth ≤ 1 typing of a `Net`. -/
structure EAL1Typed (g : Net) (fanDir : NodeId → Bool)
    (isDepth1 : NodeId → Bool) (ty : Endpoint → PortType) : Prop where
  edge_compat : ∀ e, g.Active e → (ty e).Compat (ty (g.get e))
  lam_d0 : ∀ l, l < g.nodes.length → g.kindOf l = .lam → isDepth1 l = false →
      ∃ A B, ty ⟨l, .prin⟩ = .d0 (.arr A B) ∧ ty ⟨l, .aux1⟩ = .d0 A ∧ ty ⟨l, .aux2⟩ = .d0 B
  lam_d1 : ∀ l, l < g.nodes.length → g.kindOf l = .lam → isDepth1 l = true →
      ∃ S T, ty ⟨l, .prin⟩ = .d1 (.arr S T) ∧ ty ⟨l, .aux1⟩ = .d1 S ∧ ty ⟨l, .aux2⟩ = .d1 T
  app_d0 : ∀ a, a < g.nodes.length → g.kindOf a = .app → isDepth1 a = false →
      ∃ A B, ty ⟨a, .prin⟩ = .d0 (.arr A B) ∧ ty ⟨a, .aux1⟩ = .d0 B ∧ ty ⟨a, .aux2⟩ = .d0 A
  app_d1 : ∀ a, a < g.nodes.length → g.kindOf a = .app → isDepth1 a = true →
      ∃ S T, ty ⟨a, .prin⟩ = .d1 (.arr S T) ∧ ty ⟨a, .aux1⟩ = .d1 T ∧ ty ⟨a, .aux2⟩ = .d1 S
  fan_d0 : ∀ f, f < g.nodes.length → g.kindOf f = .fan → isDepth1 f = false →
      fanDir f = true ∧ ∃ A : EALType,
        ty ⟨f, .prin⟩ = .d0 (.bang A) ∧
        ty ⟨f, .aux1⟩ = .d0 (.bang A) ∧
        ty ⟨f, .aux2⟩ = .d0 (.bang A)
  fan_d1 : ∀ f, f < g.nodes.length → g.kindOf f = .fan → isDepth1 f = true →
      ∃ S : SimpleType,
        ty ⟨f, .prin⟩ = .d1 S ∧ ty ⟨f, .aux1⟩ = .d1 S ∧ ty ⟨f, .aux2⟩ = .d1 S

theorem EAL1Typed.fanLam_isDepth1 {g : Net} {d dp : NodeId → Bool} {ty : Endpoint → PortType}
    (ht : EAL1Typed g d dp ty) {f l : NodeId}
    (hact : g.isActivePair f l = true) (hf : g.kindOf f = .fan) (hl : g.kindOf l = .lam) :
    dp l = true := by
  have hlt_f : f < g.nodes.length := lt_of_kindOf_ne_dead (by rw [hf]; decide)
  have hlt_l : l < g.nodes.length := lt_of_kindOf_ne_dead (by rw [hl]; decide)
  have hpr : g.get ⟨f, .prin⟩ = ⟨l, .prin⟩ := by
    unfold Net.isActivePair at hact; simp only [Bool.and_eq_true, beq_iff_eq] at hact; exact hact.1.1.2
  have hc := ht.edge_compat ⟨f, .prin⟩ ⟨hlt_f, by simp [hf, NodeKind.hasPort]⟩
  rw [hpr] at hc
  cases hdl : dp l with
  | true => rfl
  | false =>
    exfalso
    obtain ⟨A, B, hlp, _, _⟩ := ht.lam_d0 l hlt_l hl hdl
    rw [hlp] at hc
    cases hdf : dp f with
    | false =>
      obtain ⟨_, S, hfp, _, _⟩ := ht.fan_d0 f hlt_f hf hdf
      rw [hfp] at hc; cases hc
    | true =>
      obtain ⟨S, hfp, _, _⟩ := ht.fan_d1 f hlt_f hf hdf
      rw [hfp] at hc; cases hc

theorem EAL1Typed.fanApp_isDepth1 {g : Net} {d dp : NodeId → Bool} {ty : Endpoint → PortType}
    (ht : EAL1Typed g d dp ty) {f a : NodeId}
    (hact : g.isActivePair f a = true) (hf : g.kindOf f = .fan) (ha : g.kindOf a = .app)
    (hdf : d f = false) :
    dp f = true ∧ dp a = true := by
  have hlt_f : f < g.nodes.length := lt_of_kindOf_ne_dead (by rw [hf]; decide)
  have hlt_a : a < g.nodes.length := lt_of_kindOf_ne_dead (by rw [ha]; decide)
  have hdpf : dp f = true := by
    cases h : dp f with
    | true => rfl
    | false => have ⟨hdt, _⟩ := ht.fan_d0 f hlt_f hf h; rw [hdf] at hdt; cases hdt
  have hpr : g.get ⟨f, .prin⟩ = ⟨a, .prin⟩ := by
    unfold Net.isActivePair at hact; simp only [Bool.and_eq_true, beq_iff_eq] at hact; exact hact.1.1.2
  have hc := ht.edge_compat ⟨f, .prin⟩ ⟨hlt_f, by simp [hf, NodeKind.hasPort]⟩
  rw [hpr] at hc
  obtain ⟨S, hfp, _, _⟩ := ht.fan_d1 f hlt_f hf hdpf
  rw [hfp] at hc
  cases hda : dp a with
  | true => exact ⟨hdpf, rfl⟩
  | false =>
    exfalso
    obtain ⟨A, B, hap, _, _⟩ := ht.app_d0 a hlt_a ha hda
    rw [hap] at hc; cases hc

theorem EAL1Typed.appLam_same_depth {g : Net} {d dp : NodeId → Bool} {ty : Endpoint → PortType}
    (ht : EAL1Typed g d dp ty) {a l : NodeId}
    (hact : g.isActivePair a l = true) (ha : g.kindOf a = .app) (hl : g.kindOf l = .lam) :
    dp a = dp l := by
  have hlt_a : a < g.nodes.length := lt_of_kindOf_ne_dead (by rw [ha]; decide)
  have hlt_l : l < g.nodes.length := lt_of_kindOf_ne_dead (by rw [hl]; decide)
  have hpr : g.get ⟨a, .prin⟩ = ⟨l, .prin⟩ := by
    unfold Net.isActivePair at hact; simp only [Bool.and_eq_true, beq_iff_eq] at hact; exact hact.1.1.2
  have hc := ht.edge_compat ⟨a, .prin⟩ ⟨hlt_a, by simp [ha, NodeKind.hasPort]⟩
  rw [hpr] at hc
  cases hda : dp a <;> cases hdl : dp l
  · rfl
  · exfalso
    obtain ⟨A, B, hap, _, _⟩ := ht.app_d0 a hlt_a ha hda
    obtain ⟨S, T, hlp, _, _⟩ := ht.lam_d1 l hlt_l hl hdl
    rw [hap, hlp] at hc; cases hc
  · exfalso
    obtain ⟨S, T, hap, _, _⟩ := ht.app_d1 a hlt_a ha hda
    obtain ⟨A, B, hlp, _, _⟩ := ht.lam_d0 l hlt_l hl hdl
    rw [hap, hlp] at hc; cases hc
  · rfl

private theorem follow_compat_annih {g g' : Net} {u v : NodeId} {ty : Endpoint → PortType}
    (hcompat : ∀ e, g.Active e → (ty e).Compat (ty (g.get e)))
    (sp : AnnihSpec g g' u v)
    (hτ1 : (ty sp.p1).Compat (ty sp.q1))
    (hτ2 : (ty sp.p2).Compat (ty sp.q2)) :
    ∀ k (e : Endpoint), g.Active e →
      (ty e).Compat (ty (follow g.get (inQuad sp.p1 sp.p2 sp.q1 sp.q2) (pairInv sp.p1 sp.p2 sp.q1 sp.q2) k e)) := by
  have hτ_c : ∀ x, inQuad sp.p1 sp.p2 sp.q1 sp.q2 x = true →
      (ty x).Compat (ty (pairInv sp.p1 sp.p2 sp.q1 sp.q2 x)) := by
    intro x hx
    simp only [inQuad, Bool.or_eq_true, beq_iff_eq] at hx
    rcases hx with ((rfl | rfl) | rfl) | rfl
    · simp [pairInv, hτ1]
    · simp [pairInv, sp.h12.symm, sp.h2q1, hτ2]
    · simp [pairInv, sp.h1q1.symm, hτ1.symm]
    · simp [pairInv, sp.h1q2.symm, sp.h2q2.symm, sp.hq12.symm, hτ2.symm]
  have hτ_act : ∀ x, inQuad sp.p1 sp.p2 sp.q1 sp.q2 x = true →
      g.Active (pairInv sp.p1 sp.p2 sp.q1 sp.q2 x) := by
    intro x hx
    simp only [inQuad, Bool.or_eq_true, beq_iff_eq] at hx
    rcases hx with ((rfl | rfl) | rfl) | rfl
    · simp [pairInv, sp.hq1]
    · simp [pairInv, sp.h12.symm, sp.h2q1, sp.hq2]
    · simp [pairInv, sp.h1q1.symm, sp.hp1]
    · simp [pairInv, sp.h1q2.symm, sp.h2q2.symm, sp.hq12.symm, sp.hp2]
  intro k
  induction k with
  | zero => intro e he; exact hcompat e he
  | succ m ih =>
    intro e he
    simp only [follow]
    cases hin : inQuad sp.p1 sp.p2 sp.q1 sp.q2 (g.get e) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hcompat e he
    | true =>
      simp only [↓reduceIte]
      exact ((hcompat e he).trans (hτ_c _ hin)).trans (ih _ (hτ_act _ hin))

theorem EAL1Typed.stepAppLam {g : Net} {d dp : NodeId → Bool} {ty : Endpoint → PortType}
    (hWF : g.WellFormed) (ht : EAL1Typed g d dp ty)
    {a l : NodeId} (hact : g.isActivePair a l = true)
    (ha : g.kindOf a = .app) (hl : g.kindOf l = .lam) :
    EAL1Typed (g.stepAppLam a l) d dp ty := by
  have hne : a ≠ l := by
    unfold Net.isActivePair at hact; simp only [Bool.and_eq_true, bne_iff_ne] at hact; exact hact.1.1.1
  have hpr : g.get ⟨a, .prin⟩ = ⟨l, .prin⟩ := by
    unfold Net.isActivePair at hact; simp only [Bool.and_eq_true, beq_iff_eq] at hact; exact hact.1.1.2
  have hlt_a : a < g.nodes.length := lt_of_kindOf_ne_dead (by rw [ha]; decide)
  have hlt_l : l < g.nodes.length := lt_of_kindOf_ne_dead (by rw [hl]; decide)
  have hsamed : dp a = dp l := ht.appLam_same_depth hact ha hl
  have hty_eq : ty ⟨a, .aux1⟩ = ty ⟨l, .aux2⟩ ∧ ty ⟨a, .aux2⟩ = ty ⟨l, .aux1⟩ := by
    have hc := ht.edge_compat ⟨a, .prin⟩ ⟨hlt_a, by simp [ha, NodeKind.hasPort]⟩
    rw [hpr] at hc
    cases hda : dp a with
    | false =>
      have hdl : dp l = false := hsamed.symm.trans hda
      obtain ⟨A, B, hap, ha1, ha2⟩ := ht.app_d0 a hlt_a ha hda
      obtain ⟨A', B', hlp, hl1, hl2⟩ := ht.lam_d0 l hlt_l hl hdl
      rw [hap, hlp] at hc; simp only [PortType.Compat, EALType.arr.injEq] at hc
      rw [ha1, hl2, ha2, hl1, hc.1, hc.2]; exact ⟨rfl, rfl⟩
    | true =>
      have hdl : dp l = true := hsamed.symm.trans hda
      obtain ⟨S, T, hap, ha1, ha2⟩ := ht.app_d1 a hlt_a ha hda
      obtain ⟨S', T', hlp, hl1, hl2⟩ := ht.lam_d1 l hlt_l hl hdl
      rw [hap, hlp] at hc; simp only [PortType.Compat, SimpleType.arr.injEq] at hc
      rw [ha1, hl2, ha2, hl1, hc.1, hc.2]; exact ⟨rfl, rfl⟩
  let sp := annihilate2_spec hWF hne (Or.inr (Or.inl ha)) (Or.inl hl) hpr
    (p1 := ⟨a, .aux1⟩) (p2 := ⟨a, .aux2⟩) (q1 := ⟨l, .aux2⟩) (q2 := ⟨l, .aux1⟩)
    (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
  have hfol := follow_compat_annih ht.edge_compat sp
    (by change (ty ⟨a, .aux1⟩).Compat (ty ⟨l, .aux2⟩); rw [hty_eq.1]; exact PortType.Compat.refl _)
    (by change (ty ⟨a, .aux2⟩).Compat (ty ⟨l, .aux1⟩); rw [hty_eq.2]; exact PortType.Compat.refl _)
  have hold_kind : ∀ i, i < (g.stepAppLam a l).nodes.length → (g.stepAppLam a l).kindOf i ≠ .dead →
      i < g.nodes.length ∧ (g.stepAppLam a l).kindOf i = g.kindOf i := by
    intro i hi hnd
    have hlt : i < g.nodes.length := by rw [← sp.len_eq]; exact hi
    have hkeq : (g.stepAppLam a l).kindOf i = if i = a ∨ i = l then .dead else g.kindOf i := sp.kind_eq i
    by_cases h1 : i = a ∨ i = l
    · simp only [h1, ↓reduceIte] at hkeq; rw [hkeq] at hnd; exact absurd rfl hnd
    · simp only [h1, ↓reduceIte] at hkeq; exact ⟨hlt, hkeq⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    have he' := (sp.active_iff e).mp he
    change (ty e).Compat (ty ((g.annihilate2 a l ⟨a, .aux1⟩ ⟨a, .aux2⟩ ⟨l, .aux2⟩ ⟨l, .aux1⟩).get e))
    rw [sp.get_eq e he]
    exact hfol 2 e he'.2.2
  · intro i hi hk hd; have ⟨hlt, hko⟩ := hold_kind i hi (by rw [hk]; decide); exact ht.lam_d0 i hlt (hko.symm.trans hk) hd
  · intro i hi hk hd; have ⟨hlt, hko⟩ := hold_kind i hi (by rw [hk]; decide); exact ht.lam_d1 i hlt (hko.symm.trans hk) hd
  · intro i hi hk hd; have ⟨hlt, hko⟩ := hold_kind i hi (by rw [hk]; decide); exact ht.app_d0 i hlt (hko.symm.trans hk) hd
  · intro i hi hk hd; have ⟨hlt, hko⟩ := hold_kind i hi (by rw [hk]; decide); exact ht.app_d1 i hlt (hko.symm.trans hk) hd
  · intro i hi hk hd; have ⟨hlt, hko⟩ := hold_kind i hi (by rw [hk]; decide); exact ht.fan_d0 i hlt (hko.symm.trans hk) hd
  · intro i hi hk hd; have ⟨hlt, hko⟩ := hold_kind i hi (by rw [hk]; decide); exact ht.fan_d1 i hlt (hko.symm.trans hk) hd

theorem EAL1Typed.stepFanFan {g : Net} {d dp : NodeId → Bool} {ty : Endpoint → PortType}
    (hWF : g.WellFormed) (ht : EAL1Typed g d dp ty)
    {f₁ f₂ : NodeId} (hact : g.isActivePair f₁ f₂ = true)
    (hf₁ : g.kindOf f₁ = .fan) (hf₂ : g.kindOf f₂ = .fan) (hd₂ : d f₂ = false) :
    EAL1Typed (g.stepFanFan f₁ f₂) d dp ty := by
  have hne : f₁ ≠ f₂ := by
    unfold Net.isActivePair at hact; simp only [Bool.and_eq_true, bne_iff_ne] at hact; exact hact.1.1.1
  have hpr : g.get ⟨f₁, .prin⟩ = ⟨f₂, .prin⟩ := by
    unfold Net.isActivePair at hact; simp only [Bool.and_eq_true, beq_iff_eq] at hact; exact hact.1.1.2
  have hlt1 : f₁ < g.nodes.length := lt_of_kindOf_ne_dead (by rw [hf₁]; decide)
  have hlt2 : f₂ < g.nodes.length := lt_of_kindOf_ne_dead (by rw [hf₂]; decide)
  have hdp2 : dp f₂ = true := by
    cases h : dp f₂ with
    | true => rfl
    | false => have ⟨hdt, _⟩ := ht.fan_d0 f₂ hlt2 hf₂ h; rw [hd₂] at hdt; cases hdt
  obtain ⟨S, h2p, h2a1, h2a2⟩ := ht.fan_d1 f₂ hlt2 hf₂ hdp2
  have hcpr := ht.edge_compat ⟨f₁, .prin⟩ ⟨hlt1, by simp [hf₁, NodeKind.hasPort]⟩
  rw [hpr, h2p] at hcpr
  have h1c : (ty ⟨f₁, .aux1⟩).Compat (ty ⟨f₂, .aux1⟩) ∧ (ty ⟨f₁, .aux2⟩).Compat (ty ⟨f₂, .aux2⟩) := by
    rw [h2a1, h2a2]
    cases hdp1 : dp f₁ with
    | false =>
      obtain ⟨_, _, h1p, h1a1, h1a2⟩ := ht.fan_d0 f₁ hlt1 hf₁ hdp1
      rw [h1p] at hcpr; rw [h1a1, h1a2]; exact ⟨hcpr, hcpr⟩
    | true =>
      obtain ⟨_, h1p, h1a1, h1a2⟩ := ht.fan_d1 f₁ hlt1 hf₁ hdp1
      rw [h1p] at hcpr; rw [h1a1, h1a2]; exact ⟨hcpr, hcpr⟩
  let sp := annihilate2_spec hWF hne (Or.inr (Or.inr hf₁)) (Or.inr (Or.inr hf₂)) hpr
    (p1 := ⟨f₁, .aux1⟩) (p2 := ⟨f₁, .aux2⟩) (q1 := ⟨f₂, .aux1⟩) (q2 := ⟨f₂, .aux2⟩)
    (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
  have hfol := follow_compat_annih ht.edge_compat sp h1c.1 h1c.2
  have hold_kind : ∀ i, i < (g.stepFanFan f₁ f₂).nodes.length → (g.stepFanFan f₁ f₂).kindOf i ≠ .dead →
      i < g.nodes.length ∧ (g.stepFanFan f₁ f₂).kindOf i = g.kindOf i := by
    intro i hi hnd
    have hlt : i < g.nodes.length := by rw [← sp.len_eq]; exact hi
    have hkeq : (g.stepFanFan f₁ f₂).kindOf i = if i = f₁ ∨ i = f₂ then .dead else g.kindOf i := sp.kind_eq i
    by_cases h1 : i = f₁ ∨ i = f₂
    · simp only [h1, ↓reduceIte] at hkeq; rw [hkeq] at hnd; exact absurd rfl hnd
    · simp only [h1, ↓reduceIte] at hkeq; exact ⟨hlt, hkeq⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    have he' := (sp.active_iff e).mp he
    change (ty e).Compat (ty ((g.annihilate2 f₁ f₂ ⟨f₁, .aux1⟩ ⟨f₁, .aux2⟩ ⟨f₂, .aux1⟩ ⟨f₂, .aux2⟩).get e))
    rw [sp.get_eq e he]
    exact hfol 2 e he'.2.2
  · intro i hi hk hd; have ⟨hlt, hko⟩ := hold_kind i hi (by rw [hk]; decide); exact ht.lam_d0 i hlt (hko.symm.trans hk) hd
  · intro i hi hk hd; have ⟨hlt, hko⟩ := hold_kind i hi (by rw [hk]; decide); exact ht.lam_d1 i hlt (hko.symm.trans hk) hd
  · intro i hi hk hd; have ⟨hlt, hko⟩ := hold_kind i hi (by rw [hk]; decide); exact ht.app_d0 i hlt (hko.symm.trans hk) hd
  · intro i hi hk hd; have ⟨hlt, hko⟩ := hold_kind i hi (by rw [hk]; decide); exact ht.app_d1 i hlt (hko.symm.trans hk) hd
  · intro i hi hk hd; have ⟨hlt, hko⟩ := hold_kind i hi (by rw [hk]; decide); exact ht.fan_d0 i hlt (hko.symm.trans hk) hd
  · intro i hi hk hd; have ⟨hlt, hko⟩ := hold_kind i hi (by rw [hk]; decide); exact ht.fan_d1 i hlt (hko.symm.trans hk) hd

def isDepth1Commute (g : Net) (dp : NodeId → Bool) : NodeId → Bool := fun id =>
  if id < g.nodes.length then dp id else true

def tyFanLam (g : Net) (ty : Endpoint → PortType) (S T : SimpleType) : Endpoint → PortType := fun e =>
  if e.node < g.nodes.length then ty e
  else if e.node == g.nodes.length || e.node == g.nodes.length + 1 then
    match e.port with
    | .prin => .d1 (.arr S T)
    | .aux1 => .d1 S
    | .aux2 => .d1 T
  else if e.node == g.nodes.length + 2 then .d1 S
  else .d1 T

def tyFanApp (g : Net) (ty : Endpoint → PortType) (S T : SimpleType) : Endpoint → PortType := fun e =>
  if e.node < g.nodes.length then ty e
  else if e.node == g.nodes.length || e.node == g.nodes.length + 1 then
    match e.port with
    | .prin => .d1 (.arr S T)
    | .aux1 => .d1 T
    | .aux2 => .d1 S
  else if e.node == g.nodes.length + 2 then .d1 T
  else .d1 S

/-- Shared conjugation proof for `edge_compat` under `stepCommute`. -/
private theorem EAL1Typed.stepCommute_edge_compat {g : Net} {ty ty' : Endpoint → PortType}
    {f u : NodeId} {ku : NodeKind}
    (hWF : g.WellFormed) (hcompat : ∀ e, g.Active e → (ty e).Compat (ty (g.get e)))
    (hne : f ≠ u) (hf : g.kindOf f = .fan) (hu : g.kindOf u = ku)
    (hku : ku = .lam ∨ ku = .app) (hpr : g.get ⟨f, .prin⟩ = ⟨u, .prin⟩)
    (hty_old : ∀ e, e.node < g.nodes.length → ty' e = ty e)
    (hb_compat : ∀ j : Fin 4,
      (ty' ⟨g.nodes.length + j.val, .prin⟩).Compat
      (ty ((stepCommute_spec hWF hne hf hu hku hpr).boundary ⟨j.val, j.isLt⟩)))
    (hint_compat : ∀ (j : Fin 4) (p : Port), p ≠ .prin →
      (ty' ⟨g.nodes.length + j.val, p⟩).Compat
      (ty' ((stepCommute g f u ku).get ⟨g.nodes.length + j.val, p⟩))) :
    ∀ e, (stepCommute g f u ku).Active e → (ty' e).Compat (ty' ((stepCommute g f u ku).get e)) := by
  let sp := stepCommute_spec hWF hne hf hu hku hpr
  have hk4 : sp.k = 4 := stepCommute_spec_k hWF hne hf hu hku hpr
  have hlen : (stepCommute g f u ku).nodes.length = g.nodes.length + 4 := by rw [sp.len_eq, hk4]
  have hφ_c : ∀ x, g.Active x → (ty x).Compat (ty' (sp.φ x)) := by
    intro x hx
    by_cases hhit : ∃ j : Fin sp.k, x = sp.boundary j
    · rcases hhit with ⟨j, rfl⟩
      rw [sp.φ_boundary j]; exact (hb_compat ⟨j.val, hk4 ▸ j.isLt⟩).symm
    · have hout : ∀ j : Fin sp.k, x ≠ sp.boundary j := fun j h => hhit ⟨j, h⟩
      rw [sp.φ_other x hout, hty_old x hx.1]; exact PortType.Compat.refl _
  have hψ_c : ∀ y, (stepCommute g f u ku).Active y → (y.node < g.nodes.length ∨ y.port = .prin) →
      g.Active (sp.ψ y) ∧ (ty' y).Compat (ty (sp.ψ y)) := by
    intro y hy hyext
    by_cases hlt : y.node < g.nodes.length
    · have hnf : y.node ≠ f := fun heq => by
        have := hy.2; rw [sp.kind_old y.node hlt] at this; simp [heq, NodeKind.hasPort] at this
      have hnu : y.node ≠ u := fun heq => by
        have := hy.2; rw [sp.kind_old y.node hlt] at this; simp [heq, NodeKind.hasPort] at this
      have hnotnew : ∀ j : Fin sp.k, y ≠ ⟨g.nodes.length + j.val, .prin⟩ := fun j heq => by
        have := congrArg Endpoint.node heq; dsimp only [NodeId] at this hlt; omega
      rw [sp.ψ_other y hnotnew, hty_old y hlt]
      have hk' : (stepCommute g f u ku).kindOf y.node = g.kindOf y.node := by
        rw [sp.kind_old y.node hlt]; simp [hnf, hnu]
      exact ⟨⟨hlt, by rw [← hk']; exact hy.2⟩, PortType.Compat.refl _⟩
    · have hpr_y : y.port = .prin := hyext.resolve_left hlt
      have hlt4 : y.node < g.nodes.length + 4 := by rw [← hlen]; exact hy.1
      have hge : g.nodes.length ≤ y.node := Nat.le_of_not_lt hlt
      let j : Fin sp.k := ⟨y.node - g.nodes.length, hk4.symm ▸ Nat.sub_lt_left_of_lt_add hge hlt4⟩
      have hy_eq : y = ⟨g.nodes.length + j.val, .prin⟩ := by
        cases y; simp only at hpr_y hge ⊢; subst hpr_y
        congr 1; exact (Nat.add_sub_of_le hge).symm
      rw [hy_eq, sp.ψ_new j]
      exact ⟨sp.boundary_active j, hb_compat ⟨j.val, hk4 ▸ j.isLt⟩⟩
  intro y hy
  by_cases hyext : y.node < g.nodes.length ∨ y.port = .prin
  · have ⟨hψA, hψc⟩ := hψ_c y hy hyext
    rw [sp.get_ext y hy hyext]
    exact (hψc.trans (hcompat _ hψA)).trans (hφ_c _ (hWF.target_active _ hψA))
  · have hge : g.nodes.length ≤ y.node := Nat.le_of_not_lt (mt Or.inl hyext)
    have hnp : y.port ≠ .prin := mt Or.inr hyext
    have hlt4 : y.node < g.nodes.length + 4 := by rw [← hlen]; exact hy.1
    let j : Fin 4 := ⟨y.node - g.nodes.length, Nat.sub_lt_left_of_lt_add hge hlt4⟩
    have hy_eq : y = ⟨g.nodes.length + j.val, y.port⟩ := by
      cases y; simp only at hge ⊢; congr 1; exact (Nat.add_sub_of_le hge).symm
    rw [hy_eq]
    exact hint_compat j y.port hnp

theorem EAL1Typed.stepFanLam {g : Net} {d dp : NodeId → Bool} {ty : Endpoint → PortType}
    (hWF : g.WellFormed) (ht : EAL1Typed g d dp ty)
    {f l : NodeId} (hact : g.isActivePair f l = true)
    (hf : g.kindOf f = .fan) (hl : g.kindOf l = .lam) :
    ∃ S T, EAL1Typed (g.stepFanLam f l) (fanDirCommute g d) (isDepth1Commute g dp) (tyFanLam g ty S T) := by
  have hne : f ≠ l := by
    unfold Net.isActivePair at hact; simp only [Bool.and_eq_true, bne_iff_ne] at hact; exact hact.1.1.1
  have hpr : g.get ⟨f, .prin⟩ = ⟨l, .prin⟩ := by
    unfold Net.isActivePair at hact; simp only [Bool.and_eq_true, beq_iff_eq] at hact; exact hact.1.1.2
  have hlt_f : f < g.nodes.length := lt_of_kindOf_ne_dead (by rw [hf]; decide)
  have hlt_l : l < g.nodes.length := lt_of_kindOf_ne_dead (by rw [hl]; decide)
  have hdpl : dp l = true := ht.fanLam_isDepth1 hact hf hl
  obtain ⟨S, T, hlp, hl1, hl2⟩ := ht.lam_d1 l hlt_l hl hdpl
  refine ⟨S, T, ?_⟩
  let sp := stepCommute_spec hWF hne hf hl (Or.inl rfl) hpr
  have hk4 : sp.k = 4 := stepCommute_spec_k hWF hne hf hl (Or.inl rfl) hpr
  have hlen : (stepCommute g f l .lam).nodes.length = g.nodes.length + 4 := by rw [sp.len_eq, hk4]
  have hcpr := ht.edge_compat ⟨f, .prin⟩ ⟨hlt_f, by simp [hf, NodeKind.hasPort]⟩
  rw [hpr, hlp] at hcpr
  have hf_compat : (PortType.d1 (.arr S T)).Compat (ty ⟨f, .aux1⟩) ∧
      (PortType.d1 (.arr S T)).Compat (ty ⟨f, .aux2⟩) := by
    cases hdpf : dp f with
    | false =>
      obtain ⟨_, _, hfp, hfa1, hfa2⟩ := ht.fan_d0 f hlt_f hf hdpf
      rw [hfp] at hcpr; rw [hfa1, hfa2]; exact ⟨hcpr.symm, hcpr.symm⟩
    | true =>
      obtain ⟨_, hfp, hfa1, hfa2⟩ := ht.fan_d1 f hlt_f hf hdpf
      rw [hfp] at hcpr; rw [hfa1, hfa2]; exact ⟨hcpr.symm, hcpr.symm⟩
  have hty0 : ∀ pt, tyFanLam g ty S T ⟨g.nodes.length, pt⟩ = match pt with | .prin => .d1 (.arr S T) | .aux1 => .d1 S | .aux2 => .d1 T := by
    intro pt; simp [tyFanLam]
  have hty1 : ∀ pt, tyFanLam g ty S T ⟨g.nodes.length + 1, pt⟩ = match pt with | .prin => .d1 (.arr S T) | .aux1 => .d1 S | .aux2 => .d1 T := by
    intro pt; simp [tyFanLam]
  have hty2 : ∀ pt, tyFanLam g ty S T ⟨g.nodes.length + 2, pt⟩ = .d1 S := by intro pt; simp [tyFanLam]
  have hty3 : ∀ pt, tyFanLam g ty S T ⟨g.nodes.length + 3, pt⟩ = .d1 T := by intro pt; simp [tyFanLam]
  have hkind_old : ∀ i, i < g.nodes.length → (stepCommute g f l .lam).kindOf i ≠ .dead →
      g.kindOf i = (stepCommute g f l .lam).kindOf i := by
    intro i hlt hnd
    have hk_old := sp.kind_old i hlt
    by_cases hfl : i = f ∨ i = l
    · simp only [hfl, ↓reduceIte] at hk_old; exact absurd hk_old hnd
    · simp only [hfl, ↓reduceIte] at hk_old; exact hk_old.symm
  change EAL1Typed (stepCommute g f l .lam) (fanDirCommute g d) (isDepth1Commute g dp) (tyFanLam g ty S T)
  refine ⟨EAL1Typed.stepCommute_edge_compat hWF ht.edge_compat hne hf hl (Or.inl rfl) hpr
      (fun e he => by simp [tyFanLam, he]) ?_ ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [stepCommute_spec_boundary hWF hne hf hl (Or.inl rfl) hpr j]
    fin_cases j
    · simpa [hty0] using hf_compat.1
    · simpa [hty1] using hf_compat.2
    · simp only [hty2, hl1]; exact PortType.Compat.refl _
    · simp only [hty3, hl2]; exact PortType.Compat.refl _
  · intro j p hnp
    obtain ⟨j', p', hint, hget⟩ := stepCommute_spec_int_get hWF hne hf hl (Or.inl rfl) hpr j p hnp
    rw [hget]
    fin_cases j <;> cases p
    all_goals first
      | exact absurd rfl hnp
      | (simp only [commuteIntGet, Option.some.injEq, Prod.mk.injEq] at hint
         rcases hint with ⟨rfl, rfl⟩
         simp [tyFanLam, PortType.Compat])
  · intro i hi hk hd
    have hlt : i < g.nodes.length := by by_contra hge; simp [isDepth1Commute, hge] at hd
    have hk_old := (hkind_old i hlt (by rw [hk]; decide)).trans hk
    simp only [isDepth1Commute, hlt, ↓reduceIte] at hd
    have ⟨A, B, h1, h2, h3⟩ := ht.lam_d0 i hlt hk_old hd
    exact ⟨A, B, by simp [tyFanLam, hlt, h1], by simp [tyFanLam, hlt, h2], by simp [tyFanLam, hlt, h3]⟩
  · intro i hi hk hd
    by_cases hlt : i < g.nodes.length
    · have hk_old := (hkind_old i hlt (by rw [hk]; decide)).trans hk
      simp only [isDepth1Commute, hlt, ↓reduceIte] at hd
      have ⟨S', T', h1, h2, h3⟩ := ht.lam_d1 i hlt hk_old hd
      exact ⟨S', T', by simp [tyFanLam, hlt, h1], by simp [tyFanLam, hlt, h2], by simp [tyFanLam, hlt, h3]⟩
    · have hlt4 : i < g.nodes.length + 4 := by rw [← hlen]; exact hi
      have hge : g.nodes.length ≤ i := Nat.le_of_not_lt hlt
      have hr : i - g.nodes.length < 4 := Nat.sub_lt_left_of_lt_add hge hlt4
      match hrv : i - g.nodes.length with
      | 0 =>
        have hi' : i = g.nodes.length := by omega
        subst hi'; exact ⟨S, T, hty0 .prin, hty0 .aux1, hty0 .aux2⟩
      | 1 =>
        have hi' : i = g.nodes.length + 1 := by omega
        subst hi'; exact ⟨S, T, hty1 .prin, hty1 .aux1, hty1 .aux2⟩
      | 2 =>
        have hi' : i = g.nodes.length + 2 := by omega
        subst hi'; rw [stepCommute_spec_kind_new hWF hne hf hl (Or.inl rfl) hpr ⟨2, by decide⟩] at hk; cases hk
      | 3 =>
        have hi' : i = g.nodes.length + 3 := by omega
        subst hi'; rw [stepCommute_spec_kind_new hWF hne hf hl (Or.inl rfl) hpr ⟨3, by decide⟩] at hk; cases hk
      | _ + 4 => omega
  · intro i hi hk hd
    have hlt : i < g.nodes.length := by by_contra hge; simp [isDepth1Commute, hge] at hd
    have hk_old := (hkind_old i hlt (by rw [hk]; decide)).trans hk
    simp only [isDepth1Commute, hlt, ↓reduceIte] at hd
    have ⟨A, B, h1, h2, h3⟩ := ht.app_d0 i hlt hk_old hd
    exact ⟨A, B, by simp [tyFanLam, hlt, h1], by simp [tyFanLam, hlt, h2], by simp [tyFanLam, hlt, h3]⟩
  · intro i hi hk hd
    by_cases hlt : i < g.nodes.length
    · have hk_old := (hkind_old i hlt (by rw [hk]; decide)).trans hk
      simp only [isDepth1Commute, hlt, ↓reduceIte] at hd
      have ⟨S', T', h1, h2, h3⟩ := ht.app_d1 i hlt hk_old hd
      exact ⟨S', T', by simp [tyFanLam, hlt, h1], by simp [tyFanLam, hlt, h2], by simp [tyFanLam, hlt, h3]⟩
    · exfalso
      have hlt4 : i < g.nodes.length + 4 := by rw [← hlen]; exact hi
      have hge : g.nodes.length ≤ i := Nat.le_of_not_lt hlt
      have hr : i - g.nodes.length < 4 := Nat.sub_lt_left_of_lt_add hge hlt4
      match hrv : i - g.nodes.length with
      | 0 =>
        have hi' : i = g.nodes.length + 0 := by omega
        subst hi'; rw [stepCommute_spec_kind_new hWF hne hf hl (Or.inl rfl) hpr ⟨0, by decide⟩] at hk; cases hk
      | 1 =>
        have hi' : i = g.nodes.length + 1 := by omega
        subst hi'; rw [stepCommute_spec_kind_new hWF hne hf hl (Or.inl rfl) hpr ⟨1, by decide⟩] at hk; cases hk
      | 2 =>
        have hi' : i = g.nodes.length + 2 := by omega
        subst hi'; rw [stepCommute_spec_kind_new hWF hne hf hl (Or.inl rfl) hpr ⟨2, by decide⟩] at hk; cases hk
      | 3 =>
        have hi' : i = g.nodes.length + 3 := by omega
        subst hi'; rw [stepCommute_spec_kind_new hWF hne hf hl (Or.inl rfl) hpr ⟨3, by decide⟩] at hk; cases hk
      | _ + 4 => omega
  · intro i hi hk hd
    have hlt : i < g.nodes.length := by by_contra hge; simp [isDepth1Commute, hge] at hd
    have hk_old := (hkind_old i hlt (by rw [hk]; decide)).trans hk
    simp only [isDepth1Commute, hlt, ↓reduceIte] at hd
    have ⟨hdir, Sf, h1, h2, h3⟩ := ht.fan_d0 i hlt hk_old hd
    refine ⟨?_, Sf, by simp [tyFanLam, hlt, h1], by simp [tyFanLam, hlt, h2], by simp [tyFanLam, hlt, h3]⟩
    have h2' : i ≠ g.nodes.length + 2 := by omega
    have h3' : i ≠ g.nodes.length + 3 := by omega
    simp [fanDirCommute, h2', h3', hdir]
  · intro i hi hk hd
    by_cases hlt : i < g.nodes.length
    · have hk_old := (hkind_old i hlt (by rw [hk]; decide)).trans hk
      simp only [isDepth1Commute, hlt, ↓reduceIte] at hd
      have ⟨Sf, h1, h2, h3⟩ := ht.fan_d1 i hlt hk_old hd
      exact ⟨Sf, by simp [tyFanLam, hlt, h1], by simp [tyFanLam, hlt, h2], by simp [tyFanLam, hlt, h3]⟩
    · have hlt4 : i < g.nodes.length + 4 := by rw [← hlen]; exact hi
      have hge : g.nodes.length ≤ i := Nat.le_of_not_lt hlt
      have hr : i - g.nodes.length < 4 := Nat.sub_lt_left_of_lt_add hge hlt4
      match hrv : i - g.nodes.length with
      | 0 =>
        have hi' : i = g.nodes.length + 0 := by omega
        subst hi'; rw [stepCommute_spec_kind_new hWF hne hf hl (Or.inl rfl) hpr ⟨0, by decide⟩] at hk; cases hk
      | 1 =>
        have hi' : i = g.nodes.length + 1 := by omega
        subst hi'; rw [stepCommute_spec_kind_new hWF hne hf hl (Or.inl rfl) hpr ⟨1, by decide⟩] at hk; cases hk
      | 2 =>
        have hi' : i = g.nodes.length + 2 := by omega
        subst hi'; exact ⟨S, hty2 .prin, hty2 .aux1, hty2 .aux2⟩
      | 3 =>
        have hi' : i = g.nodes.length + 3 := by omega
        subst hi'; exact ⟨T, hty3 .prin, hty3 .aux1, hty3 .aux2⟩
      | _ + 4 => omega

theorem EAL1Typed.stepFanApp {g : Net} {d dp : NodeId → Bool} {ty : Endpoint → PortType}
    (hWF : g.WellFormed) (ht : EAL1Typed g d dp ty)
    {f a : NodeId} (hact : g.isActivePair f a = true)
    (hf : g.kindOf f = .fan) (ha : g.kindOf a = .app) (hdf : d f = false) :
    ∃ S T, EAL1Typed (g.stepFanApp f a) (fanDirCommute g d) (isDepth1Commute g dp) (tyFanApp g ty S T) := by
  have hne : f ≠ a := by
    unfold Net.isActivePair at hact; simp only [Bool.and_eq_true, bne_iff_ne] at hact; exact hact.1.1.1
  have hpr : g.get ⟨f, .prin⟩ = ⟨a, .prin⟩ := by
    unfold Net.isActivePair at hact; simp only [Bool.and_eq_true, beq_iff_eq] at hact; exact hact.1.1.2
  have hlt_f : f < g.nodes.length := lt_of_kindOf_ne_dead (by rw [hf]; decide)
  have hlt_a : a < g.nodes.length := lt_of_kindOf_ne_dead (by rw [ha]; decide)
  have ⟨hdpf, hdpa⟩ := ht.fanApp_isDepth1 hact hf ha hdf
  obtain ⟨S, T, hap, ha1, ha2⟩ := ht.app_d1 a hlt_a ha hdpa
  obtain ⟨Sf, hfp, hfa1, hfa2⟩ := ht.fan_d1 f hlt_f hf hdpf
  have hSf_eq : Sf = .arr S T := by
    have hc := ht.edge_compat ⟨f, .prin⟩ ⟨hlt_f, by simp [hf, NodeKind.hasPort]⟩
    rw [hpr, hfp, hap] at hc; exact hc
  subst hSf_eq
  refine ⟨S, T, ?_⟩
  let sp := stepCommute_spec hWF hne hf ha (Or.inr rfl) hpr
  have hk4 : sp.k = 4 := stepCommute_spec_k hWF hne hf ha (Or.inr rfl) hpr
  have hlen : (stepCommute g f a .app).nodes.length = g.nodes.length + 4 := by rw [sp.len_eq, hk4]
  have hty0 : ∀ pt, tyFanApp g ty S T ⟨g.nodes.length, pt⟩ = match pt with | .prin => .d1 (.arr S T) | .aux1 => .d1 T | .aux2 => .d1 S := by
    intro pt; simp [tyFanApp]
  have hty1 : ∀ pt, tyFanApp g ty S T ⟨g.nodes.length + 1, pt⟩ = match pt with | .prin => .d1 (.arr S T) | .aux1 => .d1 T | .aux2 => .d1 S := by
    intro pt; simp [tyFanApp]
  have hty2 : ∀ pt, tyFanApp g ty S T ⟨g.nodes.length + 2, pt⟩ = .d1 T := by intro pt; simp [tyFanApp]
  have hty3 : ∀ pt, tyFanApp g ty S T ⟨g.nodes.length + 3, pt⟩ = .d1 S := by intro pt; simp [tyFanApp]
  have hkind_old : ∀ i, i < g.nodes.length → (stepCommute g f a .app).kindOf i ≠ .dead →
      g.kindOf i = (stepCommute g f a .app).kindOf i := by
    intro i hlt hnd
    have hk_old := sp.kind_old i hlt
    by_cases hfa : i = f ∨ i = a
    · simp only [hfa, ↓reduceIte] at hk_old; exact absurd hk_old hnd
    · simp only [hfa, ↓reduceIte] at hk_old; exact hk_old.symm
  change EAL1Typed (stepCommute g f a .app) (fanDirCommute g d) (isDepth1Commute g dp) (tyFanApp g ty S T)
  refine ⟨EAL1Typed.stepCommute_edge_compat hWF ht.edge_compat hne hf ha (Or.inr rfl) hpr
      (fun e he => by simp [tyFanApp, he]) ?_ ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [stepCommute_spec_boundary hWF hne hf ha (Or.inr rfl) hpr j]
    fin_cases j
    · simp only [Nat.add_zero, hty0, hfa1]; exact PortType.Compat.refl _
    · simp only [hty1, hfa2]; exact PortType.Compat.refl _
    · simp only [hty2, ha1]; exact PortType.Compat.refl _
    · simp only [hty3, ha2]; exact PortType.Compat.refl _
  · intro j p hnp
    obtain ⟨j', p', hint, hget⟩ := stepCommute_spec_int_get hWF hne hf ha (Or.inr rfl) hpr j p hnp
    rw [hget]
    fin_cases j <;> cases p
    all_goals first
      | exact absurd rfl hnp
      | (simp only [commuteIntGet, Option.some.injEq, Prod.mk.injEq] at hint
         rcases hint with ⟨rfl, rfl⟩
         simp [tyFanApp, PortType.Compat])
  · intro i hi hk hd
    have hlt : i < g.nodes.length := by by_contra hge; simp [isDepth1Commute, hge] at hd
    have hk_old := (hkind_old i hlt (by rw [hk]; decide)).trans hk
    simp only [isDepth1Commute, hlt, ↓reduceIte] at hd
    have ⟨A, B, h1, h2, h3⟩ := ht.lam_d0 i hlt hk_old hd
    exact ⟨A, B, by simp [tyFanApp, hlt, h1], by simp [tyFanApp, hlt, h2], by simp [tyFanApp, hlt, h3]⟩
  · intro i hi hk hd
    by_cases hlt : i < g.nodes.length
    · have hk_old := (hkind_old i hlt (by rw [hk]; decide)).trans hk
      simp only [isDepth1Commute, hlt, ↓reduceIte] at hd
      have ⟨S', T', h1, h2, h3⟩ := ht.lam_d1 i hlt hk_old hd
      exact ⟨S', T', by simp [tyFanApp, hlt, h1], by simp [tyFanApp, hlt, h2], by simp [tyFanApp, hlt, h3]⟩
    · exfalso
      have hlt4 : i < g.nodes.length + 4 := by rw [← hlen]; exact hi
      have hge : g.nodes.length ≤ i := Nat.le_of_not_lt hlt
      have hr : i - g.nodes.length < 4 := Nat.sub_lt_left_of_lt_add hge hlt4
      match hrv : i - g.nodes.length with
      | 0 =>
        have hi' : i = g.nodes.length + 0 := by omega
        subst hi'; rw [stepCommute_spec_kind_new hWF hne hf ha (Or.inr rfl) hpr ⟨0, by decide⟩] at hk; cases hk
      | 1 =>
        have hi' : i = g.nodes.length + 1 := by omega
        subst hi'; rw [stepCommute_spec_kind_new hWF hne hf ha (Or.inr rfl) hpr ⟨1, by decide⟩] at hk; cases hk
      | 2 =>
        have hi' : i = g.nodes.length + 2 := by omega
        subst hi'; rw [stepCommute_spec_kind_new hWF hne hf ha (Or.inr rfl) hpr ⟨2, by decide⟩] at hk; cases hk
      | 3 =>
        have hi' : i = g.nodes.length + 3 := by omega
        subst hi'; rw [stepCommute_spec_kind_new hWF hne hf ha (Or.inr rfl) hpr ⟨3, by decide⟩] at hk; cases hk
      | _ + 4 => omega
  · intro i hi hk hd
    have hlt : i < g.nodes.length := by by_contra hge; simp [isDepth1Commute, hge] at hd
    have hk_old := (hkind_old i hlt (by rw [hk]; decide)).trans hk
    simp only [isDepth1Commute, hlt, ↓reduceIte] at hd
    have ⟨A, B, h1, h2, h3⟩ := ht.app_d0 i hlt hk_old hd
    exact ⟨A, B, by simp [tyFanApp, hlt, h1], by simp [tyFanApp, hlt, h2], by simp [tyFanApp, hlt, h3]⟩
  · intro i hi hk hd
    by_cases hlt : i < g.nodes.length
    · have hk_old := (hkind_old i hlt (by rw [hk]; decide)).trans hk
      simp only [isDepth1Commute, hlt, ↓reduceIte] at hd
      have ⟨S', T', h1, h2, h3⟩ := ht.app_d1 i hlt hk_old hd
      exact ⟨S', T', by simp [tyFanApp, hlt, h1], by simp [tyFanApp, hlt, h2], by simp [tyFanApp, hlt, h3]⟩
    · have hlt4 : i < g.nodes.length + 4 := by rw [← hlen]; exact hi
      have hge : g.nodes.length ≤ i := Nat.le_of_not_lt hlt
      have hr : i - g.nodes.length < 4 := Nat.sub_lt_left_of_lt_add hge hlt4
      match hrv : i - g.nodes.length with
      | 0 =>
        have hi' : i = g.nodes.length := by omega
        subst hi'; exact ⟨S, T, hty0 .prin, hty0 .aux1, hty0 .aux2⟩
      | 1 =>
        have hi' : i = g.nodes.length + 1 := by omega
        subst hi'; exact ⟨S, T, hty1 .prin, hty1 .aux1, hty1 .aux2⟩
      | 2 =>
        have hi' : i = g.nodes.length + 2 := by omega
        subst hi'; rw [stepCommute_spec_kind_new hWF hne hf ha (Or.inr rfl) hpr ⟨2, by decide⟩] at hk; cases hk
      | 3 =>
        have hi' : i = g.nodes.length + 3 := by omega
        subst hi'; rw [stepCommute_spec_kind_new hWF hne hf ha (Or.inr rfl) hpr ⟨3, by decide⟩] at hk; cases hk
      | _ + 4 => omega
  · intro i hi hk hd
    have hlt : i < g.nodes.length := by by_contra hge; simp [isDepth1Commute, hge] at hd
    have hk_old := (hkind_old i hlt (by rw [hk]; decide)).trans hk
    simp only [isDepth1Commute, hlt, ↓reduceIte] at hd
    have ⟨hdir, Sf, h1, h2, h3⟩ := ht.fan_d0 i hlt hk_old hd
    refine ⟨?_, Sf, by simp [tyFanApp, hlt, h1], by simp [tyFanApp, hlt, h2], by simp [tyFanApp, hlt, h3]⟩
    have h2' : i ≠ g.nodes.length + 2 := by omega
    have h3' : i ≠ g.nodes.length + 3 := by omega
    simp [fanDirCommute, h2', h3', hdir]
  · intro i hi hk hd
    by_cases hlt : i < g.nodes.length
    · have hk_old := (hkind_old i hlt (by rw [hk]; decide)).trans hk
      simp only [isDepth1Commute, hlt, ↓reduceIte] at hd
      have ⟨Sf, h1, h2, h3⟩ := ht.fan_d1 i hlt hk_old hd
      exact ⟨Sf, by simp [tyFanApp, hlt, h1], by simp [tyFanApp, hlt, h2], by simp [tyFanApp, hlt, h3]⟩
    · have hlt4 : i < g.nodes.length + 4 := by rw [← hlen]; exact hi
      have hge : g.nodes.length ≤ i := Nat.le_of_not_lt hlt
      have hr : i - g.nodes.length < 4 := Nat.sub_lt_left_of_lt_add hge hlt4
      match hrv : i - g.nodes.length with
      | 0 =>
        have hi' : i = g.nodes.length + 0 := by omega
        subst hi'; rw [stepCommute_spec_kind_new hWF hne hf ha (Or.inr rfl) hpr ⟨0, by decide⟩] at hk; cases hk
      | 1 =>
        have hi' : i = g.nodes.length + 1 := by omega
        subst hi'; rw [stepCommute_spec_kind_new hWF hne hf ha (Or.inr rfl) hpr ⟨1, by decide⟩] at hk; cases hk
      | 2 =>
        have hi' : i = g.nodes.length + 2 := by omega
        subst hi'; exact ⟨T, hty2 .prin, hty2 .aux1, hty2 .aux2⟩
      | 3 =>
        have hi' : i = g.nodes.length + 3 := by omega
        subst hi'; exact ⟨S, hty3 .prin, hty3 .aux1, hty3 .aux2⟩
      | _ + 4 => omega

/-! ## Section 3: Colored & Lévy-Labeled Big-Step Readback (`LReadbackIn`) -/

/-- Colored & Lévy-labeled big-step readback of `g` from `+`-endpoint `e` with pending label
`acc`, colored fan-branch stack `cs : List (Nat × Bool)`, and binder stack `binders`. -/
inductive LReadbackIn (g : Net) (color : NodeId → Nat) (wlab : Endpoint → Label) :
    Endpoint → Label → List (Nat × Bool) → List (NodeId × List Bool) → LTerm → Prop where
  | lam_prin {e acc cs binders b} :
      g.kindOf e.node = .lam → e.port = .prin →
      LReadbackIn g color wlab (g.get ⟨e.node, .aux2⟩) (wlab ⟨e.node, .aux2⟩) cs
        ((e.node, cs.map Prod.snd) :: binders) b →
      LReadbackIn g color wlab e acc cs binders (.lam acc b)
  | lam_var {e acc cs binders idx} :
      g.kindOf e.node = .lam → e.port = .aux1 →
      lookupBinder e.node (cs.map Prod.snd) binders 0 = some idx →
      LReadbackIn g color wlab e acc cs binders (.var acc idx)
  | app {e acc cs binders f a} :
      g.kindOf e.node = .app → e.port = .aux1 →
      LReadbackIn g color wlab (g.get ⟨e.node, .prin⟩) (wlab ⟨e.node, .prin⟩) cs binders f →
      LReadbackIn g color wlab (g.get ⟨e.node, .aux2⟩) (wlab ⟨e.node, .aux2⟩) cs binders a →
      LReadbackIn g color wlab e acc cs binders (.app acc f a)
  | fan_aux1 {e acc cs binders u} :
      g.kindOf e.node = .fan → e.port = .aux1 →
      color e.node ∉ cs.map Prod.fst →
      LReadbackIn g color wlab (g.get ⟨e.node, .prin⟩) (acc ++ wlab ⟨e.node, .prin⟩)
        ((color e.node, false) :: cs) binders u →
      LReadbackIn g color wlab e acc cs binders u
  | fan_aux2 {e acc cs binders u} :
      g.kindOf e.node = .fan → e.port = .aux2 →
      color e.node ∉ cs.map Prod.fst →
      LReadbackIn g color wlab (g.get ⟨e.node, .prin⟩) (acc ++ wlab ⟨e.node, .prin⟩)
        ((color e.node, true) :: cs) binders u →
      LReadbackIn g color wlab e acc cs binders u
  | fan_prin_false {e acc c cs binders u} :
      g.kindOf e.node = .fan → e.port = .prin →
      color e.node = c →
      LReadbackIn g color wlab (g.get ⟨e.node, .aux1⟩) (acc ++ wlab ⟨e.node, .aux1⟩)
        cs binders u →
      LReadbackIn g color wlab e acc ((c, false) :: cs) binders u
  | fan_prin_true {e acc c cs binders u} :
      g.kindOf e.node = .fan → e.port = .prin →
      color e.node = c →
      LReadbackIn g color wlab (g.get ⟨e.node, .aux2⟩) (acc ++ wlab ⟨e.node, .aux2⟩)
        cs binders u →
      LReadbackIn g color wlab e acc ((c, true) :: cs) binders u

theorem LReadbackIn.det {g : Net} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {e acc cs binders u₁ u₂}
    (h₁ : LReadbackIn g color wlab e acc cs binders u₁)
    (h₂ : LReadbackIn g color wlab e acc cs binders u₂) : u₁ = u₂ := by
  induction h₁ generalizing u₂ with
  | lam_prin hk hp _ ih =>
    cases h₂ with
    | lam_prin _ _ h2' => rw [ih h2']
    | lam_var _ hp2 _ => rw [hp] at hp2; cases hp2
    | _ => simp_all
  | lam_var hk hp hlu =>
    cases h₂ with
    | lam_var _ _ hlu2 => rw [hlu] at hlu2; cases hlu2; rfl
    | lam_prin _ hp2 _ => rw [hp] at hp2; cases hp2
    | _ => simp_all
  | app hk hp _ _ ihf iha =>
    cases h₂ with
    | app _ _ hf2 ha2 => rw [ihf hf2, iha ha2]
    | _ => simp_all
  | fan_aux1 hk hp _ _ ih =>
    cases h₂ with
    | fan_aux1 _ _ _ h2' => exact ih h2'
    | _ => simp_all
  | fan_aux2 hk hp _ _ ih =>
    cases h₂ with
    | fan_aux2 _ _ _ h2' => exact ih h2'
    | _ => simp_all
  | fan_prin_false hk hp _ _ ih =>
    cases h₂ with
    | fan_prin_false _ _ _ h2' => exact ih h2'
    | _ => simp_all
  | fan_prin_true hk hp _ _ ih =>
    cases h₂ with
    | fan_prin_true _ _ _ h2' => exact ih h2'
    | _ => simp_all

private theorem not_mem_erase_of_nodup {α : Type} [DecidableEq α] {x : α} :
    ∀ {xs : List α}, xs.Nodup → x ∉ xs.erase x
  | [], _ => by simp
  | y :: ys, hnd => by
    have ⟨hny, hnd_ys⟩ := List.nodup_cons.mp hnd
    simp only [List.erase_cons]
    by_cases hxy : y == x
    · have heq : y = x := beq_iff_eq.mp hxy
      subst heq; simp [hny]
    · have hne : y ≠ x := fun h => hxy (beq_iff_eq.mpr h)
      simp only [hxy, Bool.false_eq_true, ↓reduceIte, List.mem_cons, not_or]
      exact ⟨hne.symm, not_mem_erase_of_nodup hnd_ys⟩

theorem nodup_lt_length_le : ∀ {K : Nat} {xs : List Nat},
    xs.Nodup → (∀ x ∈ xs, x < K) → xs.length ≤ K := by
  intro K
  induction K with
  | zero =>
    intro xs _ hlt
    cases xs with
    | nil => exact Nat.le_refl 0
    | cons x _ => exact absurd (hlt x (List.mem_cons_self ..)) (Nat.not_lt_zero x)
  | succ k ih =>
    intro xs hnd hlt
    by_cases hmem : k ∈ xs
    · have hnd' : (xs.erase k).Nodup := hnd.erase k
      have hlt' : ∀ x ∈ xs.erase k, x < k := by
        intro x hx
        have hne : x ≠ k := fun heq => not_mem_erase_of_nodup hnd (heq ▸ hx)
        have hx0 := hlt x (List.mem_of_mem_erase hx)
        omega
      have hih := ih hnd' hlt'
      have hlen := List.length_erase_of_mem hmem
      have hpos := List.length_pos_of_mem hmem
      omega
    · have hlt' : ∀ x ∈ xs, x < k := fun x hx => by
        have hne : x ≠ k := fun heq => hmem (heq ▸ hx)
        have := hlt x hx; omega
      have hih := ih hnd hlt'
      omega

private theorem erase_size_pos (u : LTerm) : 1 ≤ u.erase.size := by
  cases u with
  | var _ _ => simp [LTerm.erase, Term.size]
  | lam _ _ => simp [LTerm.erase, Term.size]
  | app _ _ _ => simp [LTerm.erase, Term.size]; omega

/-- On a needed-normal net (`FindRedexRel g lams e (cs.map Prod.snd) none`), `readbackAux`
terminates and returns `some u.erase` for every `fuel ≥ (2 * K + 1) * u.erase.size`! -/
theorem LReadbackIn.to_readbackAux_of_normal {g : Net} {color : NodeId → Nat}
    {wlab : Endpoint → Label} {K : Nat}
    (hWF : g.WellFormed)
    (hcol : ∀ f, g.kindOf f = .fan → color f < K) :
    ∀ {e acc cs binders u lams},
      (cs.map Prod.fst).Nodup →
      (∀ c ∈ cs.map Prod.fst, c < K) →
      LReadbackIn g color wlab e acc cs binders u →
      FindRedexRel g lams e (cs.map Prod.snd) none →
      ∀ (pushed : Bool) (fuel : Nat),
        (if pushed then (K - cs.length) + 1 + (2 * K + 1) * (u.erase.size - 1)
         else cs.length + K + 1 + (2 * K + 1) * (u.erase.size - 1)) ≤ fuel →
        (pushed = true → ¬ (g.kindOf e.node = .fan ∧ e.port = .prin)) →
        readbackAux g fuel e (cs.map Prod.snd) binders = some u.erase := by
  intro e acc cs binders u lams hnd hcs hrb
  induction hrb generalizing lams with
  | @lam_prin e acc cs binders b hk hp hrec ih =>
    intro hfr pushed fuel hfuel _
    have hsz : 1 ≤ b.erase.size := erase_size_pos b
    have hcs_le : cs.length ≤ K := by
      have := nodup_lt_length_le hnd hcs; simpa using this
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by
      cases pushed <;> simp at hfuel <;> omega⟩
    generalize hbs : cs.map Prod.snd = bs at hfr
    cases hfr with
    | lam_prin _ _ hfr' =>
      subst hbs
      unfold readbackAux; rw [hk, hp]; dsimp only
      have hmul : (2 * K + 1) * (b.erase.size - 1) + (2 * K + 1) = (2 * K + 1) * b.erase.size := by
        conv_rhs => rw [show b.erase.size = (b.erase.size - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
      have hih := ih hnd hcs hfr' false f (by
        simp only [LTerm.erase, Term.size] at hfuel
        cases pushed <;> simp at hfuel ⊢ <;> omega) (by intro h; cases h)
      rw [hih]; rfl
    | lam_var _ hp2 _ => rw [hp] at hp2; cases hp2
    | _ => simp_all
  | @lam_var e acc cs binders idx hk hp hlu =>
    intro _ pushed fuel hfuel _
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by
      cases pushed <;> simp at hfuel <;> omega⟩
    unfold readbackAux; rw [hk, hp]; dsimp only; rw [hlu]; rfl
  | @app e acc cs binders fTerm aTerm hk hp hrf hra ihf iha =>
    intro hfr pushed fuel hfuel _
    have hszf : 1 ≤ fTerm.erase.size := erase_size_pos fTerm
    have hsza : 1 ≤ aTerm.erase.size := erase_size_pos aTerm
    have hcs_le : cs.length ≤ K := by
      have := nodup_lt_length_le hnd hcs; simpa using this
    obtain ⟨fl, rfl⟩ : ∃ fl, fuel = fl + 1 := ⟨fuel - 1, by
      cases pushed <;> simp at hfuel <;> omega⟩
    generalize hbs : cs.map Prod.snd = bs at hfr
    cases hfr with
    | app_fn_none _ _ _ hfr1 hfr2 =>
      subst hbs
      unfold readbackAux; rw [hk, hp]; dsimp only
      have h1 : (2 * K + 1) * (fTerm.erase.size - 1) + (2 * K + 1) * (aTerm.erase.size - 1) +
          (2 * K + 1) ≤ (2 * K + 1) * (1 + fTerm.erase.size + aTerm.erase.size - 1) := by
        have : fTerm.erase.size - 1 + (aTerm.erase.size - 1) + 1 ≤
            1 + fTerm.erase.size + aTerm.erase.size - 1 := by omega
        calc (2 * K + 1) * (fTerm.erase.size - 1) + (2 * K + 1) * (aTerm.erase.size - 1) + (2 * K + 1)
            = (2 * K + 1) * ((fTerm.erase.size - 1) + (aTerm.erase.size - 1) + 1) := by
              rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
          _ ≤ (2 * K + 1) * (1 + fTerm.erase.size + aTerm.erase.size - 1) :=
              Nat.mul_le_mul_left _ this
      have hf_eq := ihf hnd hcs hfr1 false fl (by
        simp only [LTerm.erase, Term.size] at hfuel
        cases pushed <;> simp at hfuel ⊢ <;> omega) (by intro h; cases h)
      have ha_eq := iha hnd hcs hfr2 false fl (by
        simp only [LTerm.erase, Term.size] at hfuel
        cases pushed <;> simp at hfuel ⊢ <;> omega) (by intro h; cases h)
      rw [hf_eq, ha_eq]; rfl
    | _ => simp_all
  | @fan_aux1 e acc cs binders u hk hp hnot hrec ih =>
    intro hfr pushed fuel hfuel _
    have hnd' : (((color e.node, false) :: cs).map Prod.fst).Nodup :=
      List.nodup_cons.mpr ⟨hnot, hnd⟩
    have hcs' : ∀ c ∈ ((color e.node, false) :: cs).map Prod.fst, c < K := by
      intro c hc; rcases List.mem_cons.mp hc with rfl | hc'; exact hcol _ hk; exact hcs c hc'
    have hcs_lt : cs.length < K := by
      have := nodup_lt_length_le hnd' hcs'; simp at this; omega
    obtain ⟨fl, rfl⟩ : ∃ fl, fuel = fl + 1 := ⟨fuel - 1, by
      cases pushed <;> simp at hfuel <;> omega⟩
    generalize hbs : cs.map Prod.snd = bs at hfr
    cases hfr with
    | fan_aux1_step _ _ hna hfr' =>
      subst hbs
      have hnp : ¬ (g.kindOf (g.get ⟨e.node, .prin⟩).node = .fan ∧ (g.get ⟨e.node, .prin⟩).port = .prin) := by
        rintro ⟨hk2, hp2⟩
        apply hna; refine ⟨hp2, ?_⟩
        have heA : g.Active ⟨e.node, .prin⟩ :=
          ⟨lt_of_kindOf_ne_dead (by rw [hk]; decide), by simp [hk, NodeKind.hasPort]⟩
        have hne : e.node ≠ (g.get ⟨e.node, .prin⟩).node := fun heq => by
          have h1 : g.get ⟨e.node, .prin⟩ = ⟨e.node, .prin⟩ := by
            cases h2 : g.get ⟨e.node, .prin⟩; simp only [h2] at heq hp2; rw [← heq, hp2]
          exact hWF.no_self_loop ⟨e.node, .prin⟩ heA h1
        have hpr1 : g.get ⟨e.node, .prin⟩ = ⟨(g.get ⟨e.node, .prin⟩).node, .prin⟩ := by
          cases h2 : g.get ⟨e.node, .prin⟩; simp only [h2] at hp2; rw [hp2]
        have hpr2 : g.get ⟨(g.get ⟨e.node, .prin⟩).node, .prin⟩ = ⟨e.node, .prin⟩ := by
          rw [← hpr1, hWF.symm _ heA]
        unfold Net.isActivePair
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
        refine ⟨⟨⟨hne, hpr1⟩, hpr2⟩, ?_⟩
        unfold stepPair; rw [hk, hk2]; rfl
      unfold readbackAux; rw [hk, hp]; dsimp only
      exact ih hnd' hcs' hfr' true fl (by
        simp only [List.length_cons] at hfuel ⊢
        cases pushed <;> simp at hfuel ⊢ <;> omega) (fun _ => hnp)
    | _ => simp_all
  | @fan_aux2 e acc cs binders u hk hp hnot hrec ih =>
    intro hfr pushed fuel hfuel _
    have hnd' : (((color e.node, true) :: cs).map Prod.fst).Nodup :=
      List.nodup_cons.mpr ⟨hnot, hnd⟩
    have hcs' : ∀ c ∈ ((color e.node, true) :: cs).map Prod.fst, c < K := by
      intro c hc; rcases List.mem_cons.mp hc with rfl | hc'; exact hcol _ hk; exact hcs c hc'
    have hcs_lt : cs.length < K := by
      have := nodup_lt_length_le hnd' hcs'; simp at this; omega
    obtain ⟨fl, rfl⟩ : ∃ fl, fuel = fl + 1 := ⟨fuel - 1, by
      cases pushed <;> simp at hfuel <;> omega⟩
    generalize hbs : cs.map Prod.snd = bs at hfr
    cases hfr with
    | fan_aux2_step _ _ hna hfr' =>
      subst hbs
      have hnp : ¬ (g.kindOf (g.get ⟨e.node, .prin⟩).node = .fan ∧ (g.get ⟨e.node, .prin⟩).port = .prin) := by
        rintro ⟨hk2, hp2⟩
        apply hna; refine ⟨hp2, ?_⟩
        have heA : g.Active ⟨e.node, .prin⟩ :=
          ⟨lt_of_kindOf_ne_dead (by rw [hk]; decide), by simp [hk, NodeKind.hasPort]⟩
        have hne : e.node ≠ (g.get ⟨e.node, .prin⟩).node := fun heq => by
          have h1 : g.get ⟨e.node, .prin⟩ = ⟨e.node, .prin⟩ := by
            cases h2 : g.get ⟨e.node, .prin⟩; simp only [h2] at heq hp2; rw [← heq, hp2]
          exact hWF.no_self_loop ⟨e.node, .prin⟩ heA h1
        have hpr1 : g.get ⟨e.node, .prin⟩ = ⟨(g.get ⟨e.node, .prin⟩).node, .prin⟩ := by
          cases h2 : g.get ⟨e.node, .prin⟩; simp only [h2] at hp2; rw [hp2]
        have hpr2 : g.get ⟨(g.get ⟨e.node, .prin⟩).node, .prin⟩ = ⟨e.node, .prin⟩ := by
          rw [← hpr1, hWF.symm _ heA]
        unfold Net.isActivePair
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
        refine ⟨⟨⟨hne, hpr1⟩, hpr2⟩, ?_⟩
        unfold stepPair; rw [hk, hk2]; rfl
      unfold readbackAux; rw [hk, hp]; dsimp only
      exact ih hnd' hcs' hfr' true fl (by
        simp only [List.length_cons] at hfuel ⊢
        cases pushed <;> simp at hfuel ⊢ <;> omega) (fun _ => hnp)
    | _ => simp_all
  | @fan_prin_false e acc c cs binders u hk hp _ hrec ih =>
    intro hfr pushed fuel hfuel hnp
    cases pushed with
    | true => exact absurd ⟨hk, hp⟩ (hnp rfl)
    | false =>
      have hnd' : (cs.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
      have hcs' : ∀ c' ∈ cs.map Prod.fst, c' < K := fun c' hc' => hcs c' (List.mem_cons_of_mem c hc')
      obtain ⟨fl, rfl⟩ : ∃ fl, fuel = fl + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
      generalize hbs : ((c, false) :: cs).map Prod.snd = bs at hfr
      cases hfr with
      | fan_prin_false _ _ hfr' =>
        simp only [List.map_cons, List.cons.injEq] at hbs
        rcases hbs with ⟨_, htail⟩; subst htail
        unfold readbackAux; rw [hk, hp]; dsimp only [List.map_cons]
        exact ih hnd' hcs' hfr' false fl (by simp at hfuel ⊢; omega) (by intro h; cases h)
      | _ => simp_all
  | @fan_prin_true e acc c cs binders u hk hp _ hrec ih =>
    intro hfr pushed fuel hfuel hnp
    cases pushed with
    | true => exact absurd ⟨hk, hp⟩ (hnp rfl)
    | false =>
      have hnd' : (cs.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
      have hcs' : ∀ c' ∈ cs.map Prod.fst, c' < K := fun c' hc' => hcs c' (List.mem_cons_of_mem c hc')
      obtain ⟨fl, rfl⟩ : ∃ fl, fuel = fl + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
      generalize hbs : ((c, true) :: cs).map Prod.snd = bs at hfr
      cases hfr with
      | fan_prin_true _ _ hfr' =>
        simp only [List.map_cons, List.cons.injEq] at hbs
        rcases hbs with ⟨_, htail⟩; subst htail
        unfold readbackAux; rw [hk, hp]; dsimp only [List.map_cons]
        exact ih hnd' hcs' hfr' false fl (by simp at hfuel ⊢; omega) (by intro h; cases h)
      | _ => simp_all

theorem LReadbackIn.to_readback_of_normal {g : Net} {color : NodeId → Nat}
    {wlab : Endpoint → Label} {K : Nat} {u : LTerm}
    (hWF : g.WellFormed)
    (hcol : ∀ f, g.kindOf f = .fan → color f < K)
    (hrb : LReadbackIn g color wlab (g.get ⟨0, .prin⟩) (wlab ⟨0, .prin⟩) [] [] u)
    (hfr : FindRedexRel g [] (g.get ⟨0, .prin⟩) [] none)
    {fuel : Nat} (hfuel : (2 * K + 1) * u.erase.size ≤ fuel) :
    g.readback fuel = some u.erase := by
  have hsz : 1 ≤ u.erase.size := erase_size_pos u
  have hle : 0 + K + 1 + (2 * K + 1) * (u.erase.size - 1) ≤ fuel := by
    have : (2 * K + 1) * u.erase.size = (2 * K + 1) + (2 * K + 1) * (u.erase.size - 1) := by
      have h1 : u.erase.size = 1 + (u.erase.size - 1) := by omega
      conv_lhs => rw [h1, Nat.mul_add, Nat.mul_one]
    omega
  exact LReadbackIn.to_readbackAux_of_normal (cs := []) hWF hcol List.nodup_nil (fun _ h => by cases h)
    hrb hfr false fuel hle (by intro h; cases h)

end EAL1
end LambdaEval
