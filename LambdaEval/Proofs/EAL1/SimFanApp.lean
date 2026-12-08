import LambdaEval.Proofs.EAL1.SimFanLam

/-!
# `EAL1State` is preserved by `Δ-@` commutation (`stepFanApp`)

A `fan-` `f` (color `c`) meets a depth-1 `@` `a`. The step allocates `a₀ = N`, `a₁ = N+1`
(copies of `a`), `dr = N+2` (`fan-`, shares the result) and `da = N+3` (`fan+`, shares the
argument), all of color `c` and depth 1.

Ghost data after the step:
- **wire labels** (`wlabFA`): the wire leaving `a_b.prin` to `g.get ⟨f, bp b⟩` carries
  `wlab ⟨f, .prin⟩ ++ wlab ⟨f, bp b⟩` (the label of the old path `a.prin → f.prin → f.aux_b`);
  all other old wires keep their exact old labels; the four internal wires carry `[]`;
- **colors** (`colorFA = FL.colorFL`): the new fans inherit `color f`;
- **binder stacks**: completely unchanged (since `@` binds no variables).

The proof mirrors `SimFanLam.lean` via a forward simulation of `LReadbackIn` derivations
(unchanged readback term `u`) plus a reverse simulation of `RBSub` and `FanWalk` paths.
-/

namespace LambdaEval
namespace EAL1

open Net

namespace FA

open FF (bp bp_false bp_true)
open FL (bn bn_false bn_true bn_lt bn_inj bp_inj bp_ne_prin bnd phiFL extF colorFL
  phi_out phi_faux phi_l1 phi_l2 extF_nil extF_get extF_self colorFL_old colorFL_new
  idc_old idc_lt fdc_old fdc_dv fdc_db)

/-- New wire labels for `stepFanApp`: prepends `wlab ⟨f, .prin⟩` to the two wires incident to
`f.aux1` / `f.aux2`, keeps all other old wire labels unchanged, and sets internal wires to `[]`. -/
def wlabFA (g : Net) (wlab : Endpoint → Label) (f a : NodeId) (e : Endpoint) : Label :=
  if e.node < g.nodes.length then extF g wlab f e ++ wlab e
  else if e.port = .prin then
    extF g wlab f (bnd f a (e.node - g.nodes.length)) ++ wlab (bnd f a (e.node - g.nodes.length))
  else []

theorem wlabFA_old {g : Net} {wlab : Endpoint → Label} {f a : NodeId} {y : Endpoint}
    (h : y.node < g.nodes.length) : wlabFA g wlab f a y = extF g wlab f y ++ wlab y := by
  simp [wlabFA, h]

theorem wlabFA_new {g : Net} {wlab : Endpoint → Label} {f a : NodeId} (j : Nat) :
    wlabFA g wlab f a ⟨g.nodes.length + j, .prin⟩ =
      extF g wlab f (bnd f a j) ++ wlab (bnd f a j) := by
  have : ¬ (g.nodes.length + j < g.nodes.length) := by omega
  simp [wlabFA, this]

theorem wlabFA_int {g : Net} {wlab : Endpoint → Label} {f a : NodeId} (j : Nat) {p : Port}
    (hp : p ≠ .prin) : wlabFA g wlab f a ⟨g.nodes.length + j, p⟩ = [] := by
  have : ¬ (g.nodes.length + j < g.nodes.length) := by omega
  simp [wlabFA, this, hp]

/-! ## General `RBReach` helpers -/

/-- Every reachable readback state has no duplicate fan colors on its branch stack. -/
theorem RBReach.cs_nodup {g : Net} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {e : Endpoint} {acc : Label} {cs : List (Nat × Bool)} {cb : List (NodeId × List (Nat × Bool))}
    {inFn : Bool} (hR : RBReach g color wlab e acc cs cb inFn) :
    (cs.map Prod.fst).Nodup := by
  induction hR with
  | refl => exact List.nodup_nil
  | lam_prin _ _ _ ih => exact ih
  | app_fn _ _ _ ih => exact ih
  | app_arg _ _ _ ih => exact ih
  | fan_aux1 _ _ _ hn ih => exact List.nodup_cons.mpr ⟨hn, ih⟩
  | fan_aux2 _ _ _ hn ih => exact List.nodup_cons.mpr ⟨hn, ih⟩
  | fan_prin_false _ _ _ _ ih => exact (List.nodup_cons.mp ih).2
  | fan_prin_true _ _ _ _ ih => exact (List.nodup_cons.mp ih).2

/-- Every entry currently on `cs` at a reachable state was pushed by an earlier `fan+` aux port
whose binder stack is a subset of the current binder stack `cb`. -/
theorem RBReach.cs_mem_pushed {g : Net} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {e : Endpoint} {acc : Label} {cs : List (Nat × Bool)} {cb : List (NodeId × List (Nat × Bool))}
    {inFn : Bool} (hR : RBReach g color wlab e acc cs cb inFn) :
    ∀ p ∈ cs, ∃ e₁ acc₁ cs₁ cb₁ inFn₁,
      RBReach g color wlab e₁ acc₁ cs₁ cb₁ inFn₁ ∧
      g.kindOf e₁.node = .fan ∧ (e₁.port = .aux1 ∨ e₁.port = .aux2) ∧
      color e₁.node = p.1 ∧ (∀ q ∈ cb₁, q ∈ cb) := by
  induction hR with
  | refl => intro p hp; cases hp
  | lam_prin _ _ _ ih =>
    intro p hp
    obtain ⟨e₁, acc₁, cs₁, cb₁, inFn₁, h1, h2, h3, h4, hsub⟩ := ih p hp
    exact ⟨e₁, acc₁, cs₁, cb₁, inFn₁, h1, h2, h3, h4, fun q hq => List.mem_cons_of_mem _ (hsub q hq)⟩
  | app_fn _ _ _ ih => exact ih
  | app_arg _ _ _ ih => exact ih
  | @fan_aux1 e acc cs cb inFn hsub hk hp _ ih =>
    intro p hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact ⟨e, acc, cs, cb, inFn, hsub, hk, Or.inl hp, rfl, fun _ hq => hq⟩
    · exact ih p hmem
  | @fan_aux2 e acc cs cb inFn hsub hk hp _ ih =>
    intro p hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact ⟨e, acc, cs, cb, inFn, hsub, hk, Or.inr hp, rfl, fun _ hq => hq⟩
    · exact ih p hmem
  | fan_prin_false _ _ _ _ ih =>
    intro p hp; exact ih p (List.mem_cons_of_mem _ hp)
  | fan_prin_true _ _ _ _ ih =>
    intro p hp; exact ih p (List.mem_cons_of_mem _ hp)

theorem RBSub.fan_prin_bp {g : Net} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {e₀ : Endpoint} {acc₀ cs₀ cb₀ inFn₀} {e : Endpoint} {acc cs cb inFn} (b : Bool) {col : Nat}
    (h : RBSub g color wlab e₀ acc₀ cs₀ cb₀ inFn₀ e acc ((col, b) :: cs) cb inFn)
    (hk : g.kindOf e.node = .fan) (hp : e.port = .prin) (hc : color e.node = col) :
    RBSub g color wlab e₀ acc₀ cs₀ cb₀ inFn₀
      (g.get ⟨e.node, bp b⟩) (acc ++ wlab ⟨e.node, bp b⟩) cs cb inFn := by
  cases b
  · exact .fan_prin_false h hk hp hc
  · exact .fan_prin_true h hk hp hc

theorem simpleType_arr_ne_right (S T : SimpleType) : SimpleType.arr S T ≠ T := by
  induction T with
  | base _ => intro h; cases h
  | arr A B _ ihB =>
    intro h
    injection h with h1 h2
    subst h1
    exact ihB h2

/-! ## Context of a `stepFanApp` step -/

structure Ctx (g : Net) (d dp : NodeId → Bool) (ty : Endpoint → PortType) (f a : NodeId) : Prop where
  wf : g.WellFormed
  pol : PolNet g d
  typed : EAL1Typed g d dp ty
  hf : g.kindOf f = .fan
  ha : g.kindOf a = .app
  ne : f ≠ a
  pr : g.get ⟨f, .prin⟩ = ⟨a, .prin⟩
  df : d f = false

namespace Ctx

variable {g : Net} {d dp : NodeId → Bool} {ty : Endpoint → PortType} {f a : NodeId}

theorem ltf (c : Ctx g d dp ty f a) : f < g.nodes.length :=
  c.wf.active_of_kindOf_ne_dead (by rw [c.hf]; decide)

theorem lta (c : Ctx g d dp ty f a) : a < g.nodes.length :=
  c.wf.active_of_kindOf_ne_dead (by rw [c.ha]; decide)

theorem actf (c : Ctx g d dp ty f a) (p : Port) : g.Active ⟨f, p⟩ :=
  ⟨c.ltf, by cases p <;> simp [c.hf, NodeKind.hasPort]⟩

theorem acta (c : Ctx g d dp ty f a) (p : Port) : g.Active ⟨a, p⟩ :=
  ⟨c.lta, by cases p <;> simp [c.ha, NodeKind.hasPort]⟩

theorem pr' (c : Ctx g d dp ty f a) : g.get ⟨a, .prin⟩ = ⟨f, .prin⟩ := by
  rw [← c.pr, c.wf.symm _ (c.actf .prin)]

theorem isActive (c : Ctx g d dp ty f a) : g.isActivePair f a = true := by
  unfold Net.isActivePair Net.stepPair
  simp [c.ne, c.pr, c.pr', c.hf, c.ha]

theorem get_inj (c : Ctx g d dp ty f a) {x y : Endpoint} (hx : g.Active x) (hy : g.Active y)
    (h : g.get x = g.get y) : x = y := by
  rw [← c.wf.symm x hx, h, c.wf.symm y hy]

theorem pol_target (c : Ctx g d dp ty f a) {x : Endpoint} (hx : g.Active x)
    (hneg : epPol g d x = false) : epPol g d (g.get x) = true := by
  rw [c.pol x hx, hneg]; rfl

theorem pol_faux (c : Ctx g d dp ty f a) (b : Bool) : epPol g d ⟨f, bp b⟩ = false := by
  cases b <;> simp [bp, epPol, c.hf, c.df]

theorem pol_fprin (c : Ctx g d dp ty f a) : epPol g d ⟨f, .prin⟩ = true := by
  simp [epPol, c.hf, c.df]

/-- A positive endpoint on `f` or `a` is `f.prin` or `a.aux1`. -/
theorem pos_cases (c : Ctx g d dp ty f a) {y : Endpoint} (hp : epPol g d y = true)
    (h : y.node = f ∨ y.node = a) : y = ⟨f, .prin⟩ ∨ y = ⟨a, .aux1⟩ := by
  obtain ⟨n, p⟩ := y
  simp only at h
  rcases h with rfl | rfl
  · cases p with
    | prin => exact Or.inl rfl
    | aux1 => simp [epPol, c.hf, c.df] at hp
    | aux2 => simp [epPol, c.hf, c.df] at hp
  · cases p with
    | prin => simp [epPol, c.ha] at hp
    | aux1 => exact Or.inr rfl
    | aux2 => simp [epPol, c.ha] at hp

/-- A wire into `f.prin` comes from `a.prin`. -/
theorem eq_aprin_of_get (c : Ctx g d dp ty f a) {x : Endpoint} (hx : g.Active x)
    (h : g.get x = ⟨f, .prin⟩) : x = ⟨a, .prin⟩ :=
  c.get_inj hx (c.acta .prin) (by rw [h, c.pr'])

/-- Simple-type well-foundedness forbids wiring `f.aux_b` (type `S → T`) to `a.aux1` (type `T`). -/
theorem faux_ne_a1 (c : Ctx g d dp ty f a) (b : Bool) : g.get ⟨f, bp b⟩ ≠ ⟨a, .aux1⟩ := by
  intro h
  have ⟨hdpf, hdpa⟩ := c.typed.fanApp_isDepth1 c.isActive c.hf c.ha c.df
  obtain ⟨S, T, hap, ha1, _⟩ := c.typed.app_d1 a c.lta c.ha hdpa
  obtain ⟨Sf, hfp, hfa1, hfa2⟩ := c.typed.fan_d1 f c.ltf c.hf hdpf
  have hSf : Sf = .arr S T := by
    have hc := c.typed.edge_compat ⟨f, .prin⟩ (c.actf .prin)
    rw [c.pr, hfp, hap] at hc; exact hc
  subst hSf
  have hc := c.typed.edge_compat ⟨f, bp b⟩ (c.actf (bp b))
  rw [h, ha1] at hc
  cases b with
  | false => rw [bp_false, hfa1] at hc; exact simpleType_arr_ne_right S T hc
  | true => rw [bp_true, hfa2] at hc; exact simpleType_arr_ne_right S T hc

/-- Both auxiliary targets of `f` are external to `{f, a}`. -/
theorem faux_target_out (c : Ctx g d dp ty f a) (b : Bool) :
    (g.get ⟨f, bp b⟩).node ≠ f ∧ (g.get ⟨f, bp b⟩).node ≠ a := by
  have hpos := c.pol_target (c.actf (bp b)) (c.pol_faux b)
  by_contra h
  have hn : (g.get ⟨f, bp b⟩).node = f ∨ (g.get ⟨f, bp b⟩).node = a := by tauto
  rcases c.pos_cases hpos hn with hb | hb
  · have := c.eq_aprin_of_get (c.actf (bp b)) hb
    exact c.ne (congrArg Endpoint.node this)
  · exact c.faux_ne_a1 b hb

theorem a1_target_ne_faux (c : Ctx g d dp ty f a) (b : Bool) :
    g.get ⟨a, .aux1⟩ ≠ ⟨f, bp b⟩ := fun h =>
  c.faux_ne_a1 b (by rw [← h, c.wf.symm _ (c.acta .aux1)])

/-! ### The new net -/

theorem step_eq (g : Net) (f a : NodeId) : g.stepFanApp f a = stepCommute g f a .app := rfl

def spec (c : Ctx g d dp ty f a) : RelabelSpec g (stepCommute g f a .app) f a :=
  stepCommute_spec c.wf c.ne c.hf c.ha (Or.inr rfl) c.pr

theorem spec_k (c : Ctx g d dp ty f a) : c.spec.k = 4 := by
  simp [spec, stepCommute_spec]

theorem len' (c : Ctx g d dp ty f a) : (g.stepFanApp f a).nodes.length = g.nodes.length + 4 := by
  rw [step_eq, c.spec.len_eq, c.spec_k]

theorem spec_boundary (c : Ctx g d dp ty f a) (j : Nat) (hj : j < c.spec.k) :
    c.spec.boundary ⟨j, hj⟩ = bnd f a j := by
  have hj4 : j < 4 := c.spec_k ▸ hj
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by nomega
  all_goals simp [spec, stepCommute_spec, bnd]

theorem spec_φ (c : Ctx g d dp ty f a) (x : Endpoint) : c.spec.φ x = phiFL g.nodes.length f a x := by
  have hk := c.spec_k
  have hb : ∀ j (hj : j < c.spec.k), x = bnd f a j →
      c.spec.φ x = ⟨g.nodes.length + j, .prin⟩ := by
    intro j hj hx
    rw [hx, ← c.spec_boundary j hj, c.spec.φ_boundary]
  by_cases h0 : x = ⟨f, .aux1⟩
  · rw [hb 0 (by omega) (by rw [h0]; rfl), h0]; simp [phiFL]
  by_cases h1 : x = ⟨f, .aux2⟩
  · rw [hb 1 (by omega) (by rw [h1]; rfl), h1]; simp [phiFL]
  by_cases h2 : x = ⟨a, .aux1⟩
  · rw [hb 2 (by omega) (by rw [h2]; rfl), h2]; simp [phiFL, Ne.symm c.ne]
  by_cases h3 : x = ⟨a, .aux2⟩
  · rw [hb 3 (by omega) (by rw [h3]; rfl), h3]; simp [phiFL, Ne.symm c.ne]
  rw [c.spec.φ_other]
  · simp [phiFL, h0, h1, h2, h3]
  intro ⟨j, hj⟩ hx
  rw [c.spec_boundary j hj] at hx
  have hj4 : j < 4 := hk ▸ hj
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by nomega
  · exact h0 hx
  · exact h1 hx
  · exact h2 hx
  · exact h3 hx

theorem kind_old (c : Ctx g d dp ty f a) {i : NodeId} (hi : i < g.nodes.length) (hf : i ≠ f)
    (ha : i ≠ a) : (g.stepFanApp f a).kindOf i = g.kindOf i := by
  rw [step_eq, c.spec.kind_old i hi]; simp [hf, ha]

theorem kind_f (c : Ctx g d dp ty f a) : (g.stepFanApp f a).kindOf f = .dead := by
  rw [step_eq, c.spec.kind_old f c.ltf]; simp

theorem kind_a (c : Ctx g d dp ty f a) : (g.stepFanApp f a).kindOf a = .dead := by
  rw [step_eq, c.spec.kind_old a c.lta]; simp

theorem kind_new (c : Ctx g d dp ty f a) (j : Nat) (hj : j < 4) :
    (g.stepFanApp f a).kindOf (g.nodes.length + j) = if j < 2 then .app else .fan := by
  have hj' : j < c.spec.k := c.spec_k ▸ hj
  rw [step_eq, c.spec.kind_new ⟨j, hj'⟩]
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by nomega
  all_goals rfl

theorem kind_N (c : Ctx g d dp ty f a) (b : Bool) :
    (g.stepFanApp f a).kindOf (g.nodes.length + bn b) = .app := by
  rw [c.kind_new _ (by cases b <;> decide)]; cases b <;> rfl

theorem kind_dr (c : Ctx g d dp ty f a) : (g.stepFanApp f a).kindOf (g.nodes.length + 2) = .fan := by
  rw [c.kind_new 2 (by decide)]; rfl

theorem kind_da (c : Ctx g d dp ty f a) : (g.stepFanApp f a).kindOf (g.nodes.length + 3) = .fan := by
  rw [c.kind_new 3 (by decide)]; rfl

theorem kind_big (c : Ctx g d dp ty f a) {i : NodeId} (hi : g.nodes.length + 4 ≤ i) :
    (g.stepFanApp f a).kindOf i = .dead := by
  unfold kindOf getNode
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [c.len']; omega)]
  rfl

theorem live (c : Ctx g d dp ty f a) {i : NodeId} (hi : i < g.nodes.length)
    (h : (g.stepFanApp f a).kindOf i ≠ .dead) :
    i ≠ f ∧ i ≠ a ∧ (g.stepFanApp f a).kindOf i = g.kindOf i := by
  have hf : i ≠ f := fun h' => h (by rw [h']; exact c.kind_f)
  have ha : i ≠ a := fun h' => h (by rw [h']; exact c.kind_a)
  exact ⟨hf, ha, c.kind_old hi hf ha⟩

theorem wf' (c : Ctx g d dp ty f a) : (g.stepFanApp f a).WellFormed :=
  stepFanApp_wellFormed c.wf c.ne c.hf c.ha c.pr

theorem active_old (c : Ctx g d dp ty f a) {y : Endpoint} (hy : g.Active y) (hf : y.node ≠ f)
    (ha : y.node ≠ a) : (g.stepFanApp f a).Active y :=
  ⟨by rw [c.len']; have := hy.1; nomega, by rw [c.kind_old hy.1 hf ha]; exact hy.2⟩

theorem get_old (c : Ctx g d dp ty f a) {y : Endpoint} (hy : (g.stepFanApp f a).Active y)
    (hlt : y.node < g.nodes.length) :
    (g.stepFanApp f a).get y = phiFL g.nodes.length f a (g.get y) := by
  have h := c.spec.get_ext y (by rw [← step_eq]; exact hy) (Or.inl hlt)
  rw [step_eq, h, c.spec_φ, c.spec.ψ_other]
  intro j hj
  have := congrArg Endpoint.node hj
  simp only at this; nomega

theorem get_new_prin (c : Ctx g d dp ty f a) (j : Nat) (hj : j < 4) :
    (g.stepFanApp f a).get ⟨g.nodes.length + j, .prin⟩ =
      phiFL g.nodes.length f a (g.get (bnd f a j)) := by
  have hj' : j < c.spec.k := c.spec_k ▸ hj
  have hA : (g.stepFanApp f a).Active ⟨g.nodes.length + j, .prin⟩ := by
    refine ⟨by rw [c.len']; nomega, ?_⟩
    rw [c.kind_new j hj]; split <;> rfl
  have h := c.spec.get_ext _ (by rw [← step_eq]; exact hA) (Or.inr rfl)
  rw [step_eq, h, c.spec_φ]
  congr 2
  rw [show (⟨g.nodes.length + j, .prin⟩ : Endpoint) =
      ⟨g.nodes.length + (⟨j, hj'⟩ : Fin c.spec.k).val, .prin⟩ from rfl,
    c.spec.ψ_new, c.spec_boundary]

theorem get_copy_prin (c : Ctx g d dp ty f a) (b : Bool) :
    (g.stepFanApp f a).get ⟨g.nodes.length + bn b, .prin⟩ = g.get ⟨f, bp b⟩ := by
  have h1 := c.get_new_prin (bn b) (by cases b <;> decide)
  have hbnd : bnd f a (bn b) = ⟨f, bp b⟩ := by cases b <;> rfl
  rw [hbnd] at h1
  have ⟨o1, o2⟩ := c.faux_target_out b
  rw [h1, phi_out o1 o2]

theorem get_int (c : Ctx g d dp ty f a) (j : Fin 4) (p : Port) (hnp : p ≠ .prin) :
    ∃ j' : Fin 4, ∃ p' : Port, commuteIntGet j p = some (j', p') ∧ p' ≠ .prin ∧
      (g.stepFanApp f a).get ⟨g.nodes.length + j.val, p⟩ = ⟨g.nodes.length + j'.val, p'⟩ := by
  have hk4 := c.spec_k
  have hhas : (c.spec.newKind ⟨j.val, hk4.symm ▸ j.isLt⟩).hasPort p = true := by
    simp only [spec, stepCommute_spec]
    fin_cases j <;> cases p <;> rfl
  obtain ⟨⟨j'v, hj'⟩, p', hint, hnp', _, hget⟩ :=
    c.spec.int_spec ⟨j.val, hk4.symm ▸ j.isLt⟩ p hnp hhas
  refine ⟨⟨j'v, hk4 ▸ hj'⟩, p', ?_, hnp', by rw [step_eq]; exact hget⟩
  simpa [spec, stepCommute_spec] using hint

theorem get_int' (c : Ctx g d dp ty f a) (j : Fin 4) (p : Port) (hnp : p ≠ .prin) (j' : Fin 4)
    (p' : Port) (h : commuteIntGet j p = some (j', p')) :
    (g.stepFanApp f a).get ⟨g.nodes.length + j.val, p⟩ = ⟨g.nodes.length + j'.val, p'⟩ := by
  obtain ⟨j'', p'', h', -, hg⟩ := c.get_int j p hnp
  rw [h] at h'
  simp only [Option.some.injEq, Prod.mk.injEq] at h'
  rw [hg, h'.1, h'.2]

theorem get_copy2 (c : Ctx g d dp ty f a) (b : Bool) :
    (g.stepFanApp f a).get ⟨g.nodes.length + bn b, .aux2⟩ = ⟨g.nodes.length + 3, bp b⟩ := by
  cases b
  · exact c.get_int' ⟨0, by decide⟩ .aux2 (by decide) ⟨3, by decide⟩ .aux1 rfl
  · exact c.get_int' ⟨1, by decide⟩ .aux2 (by decide) ⟨3, by decide⟩ .aux2 rfl

theorem get_dr (c : Ctx g d dp ty f a) (b : Bool) :
    (g.stepFanApp f a).get ⟨g.nodes.length + 2, bp b⟩ = ⟨g.nodes.length + bn b, .aux1⟩ := by
  cases b
  · exact c.get_int' ⟨2, by decide⟩ .aux1 (by decide) ⟨0, by decide⟩ .aux1 rfl
  · exact c.get_int' ⟨2, by decide⟩ .aux2 (by decide) ⟨1, by decide⟩ .aux1 rfl

theorem root_ne_f (c : Ctx g d dp ty f a) : (0 : NodeId) ≠ f := fun h => by
  have := c.hf; rw [← h, c.wf.root_kind] at this; cases this

theorem root_ne_a (c : Ctx g d dp ty f a) : (0 : NodeId) ≠ a := fun h => by
  have := c.ha; rw [← h, c.wf.root_kind] at this; cases this

theorem rootA (c : Ctx g d dp ty f a) : g.Active ⟨0, .prin⟩ :=
  ⟨c.wf.root_pos, by simp [c.wf.root_kind, NodeKind.hasPort]⟩

theorem root_neg (c : Ctx g d dp ty f a) : epPol g d ⟨0, .prin⟩ = false := by
  simp [epPol, c.wf.root_kind]

theorem actK (c : Ctx g d dp ty f a) {n : NodeId} {k : NodeKind} (hk : g.kindOf n = k)
    (hk' : k = .lam ∨ k = .app ∨ k = .fan) (p : Port) : g.Active ⟨n, p⟩ := by
  refine ⟨c.wf.active_of_kindOf_ne_dead (by rw [hk]; rcases hk' with rfl | rfl | rfl <;> decide), ?_⟩
  rw [hk]; rcases hk' with rfl | rfl | rfl <;> cases p <;> rfl

theorem lt_of_kind (c : Ctx g d dp ty f a) {n : NodeId} {k : NodeKind} (hk : g.kindOf n = k)
    (hk' : k ≠ .dead) : n < g.nodes.length :=
  c.wf.active_of_kindOf_ne_dead (by rw [hk]; exact hk')

/-- Classification of the target of a departing negative endpoint (external or `a.aux2`). -/
theorem get_class (c : Ctx g d dp ty f a) {x : Endpoint} (hx : g.Active x)
    (hneg : epPol g d x = false) (hcl : (x.node ≠ f ∧ x.node ≠ a) ∨ x = ⟨a, .aux2⟩) :
    ((g.get x).node ≠ f ∧ (g.get x).node ≠ a) ∨ g.get x = ⟨a, .aux1⟩ := by
  have hpos := c.pol_target hx hneg
  by_cases hn : (g.get x).node = f ∨ (g.get x).node = a
  · rcases c.pos_cases hpos hn with hb | hb
    · exfalso
      have := c.eq_aprin_of_get hx hb
      rcases hcl with ⟨_, h2⟩ | h
      · exact h2 (congrArg Endpoint.node this)
      · rw [h] at this; simp at this
    · exact Or.inr hb
  · simp only [not_or] at hn
    exact Or.inl hn

/-- For any departing negative endpoint (external or `a.aux2`), `extF` vanishes: neither endpoint
of the wire is `f.aux1`/`f.aux2` (which are negative). -/
theorem extF_depart (c : Ctx g d dp ty f a) {wlab : Endpoint → Label} {x : Endpoint}
    (hx : g.Active x) (hneg : epPol g d x = false)
    (hcl : (x.node ≠ f ∧ x.node ≠ a) ∨ x = ⟨a, .aux2⟩) :
    extF g wlab f x = [] := by
  have hpos := c.pol_target hx hneg
  refine extF_nil ?_ ?_
  · intro b h
    rcases hcl with ⟨h1, _⟩ | h'
    · exact h1 (by rw [h])
    · rw [h'] at h; simp at h; exact c.ne h.1.symm
  · intro b h
    rw [h, c.pol_faux b] at hpos; cases hpos

theorem wlabFA_copy_prin (_c : Ctx g d dp ty f a) {wlab : Endpoint → Label} (b : Bool) :
    wlabFA g wlab f a ⟨g.nodes.length + bn b, .prin⟩ = wlab ⟨f, .prin⟩ ++ wlab ⟨f, bp b⟩ := by
  rw [wlabFA_new]
  have hbnd : bnd f a (bn b) = ⟨f, bp b⟩ := by cases b <;> rfl
  rw [hbnd, extF_self b]

end Ctx

/-! ## Forward simulation of the colored, labeled readback -/

section Forward

variable {g : Net} {d dp : NodeId → Bool} {ty : Endpoint → PortType} {f a : NodeId}
  {color : NodeId → Nat} {wlab : Endpoint → Label}

/-- Motive of the forward simulation (guarded by reachability). -/
def FwdMot (g : Net) (color : NodeId → Nat) (wlab : Endpoint → Label) (f a : NodeId)
    (e : Endpoint) (acc : Label) (cs : List (Nat × Bool)) (bs : List (NodeId × List Bool))
    (u : LTerm) : Prop :=
  ∀ cb inFn, bs = eraseBinders cb → RBReach g color wlab e acc cs cb inFn →
    (e.node ≠ f → e.node ≠ a →
      LReadbackIn (g.stepFanApp f a) (colorFL g color f) (wlabFA g wlab f a) e acc cs bs u) ∧
    (e = ⟨a, .aux1⟩ →
      LReadbackIn (g.stepFanApp f a) (colorFL g color f) (wlabFA g wlab f a)
        ⟨g.nodes.length + 2, .prin⟩ acc cs bs u) ∧
    (∀ b cs', e = ⟨f, .prin⟩ → cs = (color f, b) :: cs' → acc = wlab ⟨f, .prin⟩ →
      LReadbackIn (g.stepFanApp f a) (colorFL g color f) (wlabFA g wlab f a)
        ((g.stepFanApp f a).get ⟨g.nodes.length + bn b, .prin⟩)
        (wlabFA g wlab f a ⟨g.nodes.length + bn b, .prin⟩) cs' bs u)

/-- Departure along an old negative wire `x → g.get x`, rewired to `x' → g'.get x'`. -/
theorem depart (c : Ctx g d dp ty f a) {x x' : Endpoint} (hx : g.Active x)
    (hneg : epPol g d x = false)
    (hcl : (x.node ≠ f ∧ x.node ≠ a ∧ x' = x) ∨
      (x = ⟨a, .aux2⟩ ∧ x' = ⟨g.nodes.length + 3, .prin⟩))
    {P : Label} {cs cb inFn u}
    (hR : RBReach g color wlab (g.get x) (P ++ wlab x) cs cb inFn)
    (hm : FwdMot g color wlab f a (g.get x) (P ++ wlab x) cs (eraseBinders cb) u) :
    LReadbackIn (g.stepFanApp f a) (colorFL g color f) (wlabFA g wlab f a)
      ((g.stepFanApp f a).get x') (P ++ wlabFA g wlab f a x') cs (eraseBinders cb) u := by
  have hcl' : (x.node ≠ f ∧ x.node ≠ a) ∨ x = ⟨a, .aux2⟩ := by
    rcases hcl with ⟨h1, h2, _⟩ | ⟨h, _⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr h
  have hget : (g.stepFanApp f a).get x' = phiFL g.nodes.length f a (g.get x) := by
    rcases hcl with ⟨h1, h2, rfl⟩ | ⟨rfl, rfl⟩
    · exact c.get_old (c.active_old hx h1 h2) hx.1
    · exact c.get_new_prin 3 (by decide)
  have hw : wlabFA g wlab f a x' = wlab x := by
    rcases hcl with ⟨_, _, rfl⟩ | ⟨rfl, rfl⟩
    · rw [wlabFA_old hx.1, c.extF_depart hx hneg hcl', List.nil_append]
    · rw [wlabFA_new 3]; simp only [bnd]
      rw [c.extF_depart hx hneg hcl', List.nil_append]
  obtain ⟨m1, m2, _⟩ := hm cb inFn rfl hR
  rw [hget, hw]
  rcases c.get_class hx hneg hcl' with ⟨o1, o2⟩ | hb
  · rw [phi_out o1 o2]; exact m1 o1 o2
  · rw [hb, phi_l1 c.ne]; exact m2 hb

/-- Forward simulation: every colored labeled readback derivation of `g` transports to
`stepFanApp f a` with the exact same labeled term `u`. -/
theorem forward (c : Ctx g d dp ty f a)
    (hsymm : ∀ e, g.Active e → wlab (g.get e) = wlab e)
    {e acc cs bs u} (h : LReadbackIn g color wlab e acc cs bs u) :
    FwdMot g color wlab f a e acc cs bs u := by
  induction h with
  | @lam_prin e acc cs binders body hk hp hrec ih =>
    intro cb inFn hbs hR
    subst hbs
    have hR1 := RBSub.lam_prin hR hk hp
    have hxA : g.Active ⟨e.node, .aux2⟩ := c.actK hk (Or.inl rfl) _
    have hneg : epPol g d ⟨e.node, .aux2⟩ = false := by simp [epPol, hk]
    have hlt := c.lt_of_kind hk (by decide)
    refine ⟨fun h1 h2 => ?_, fun he => ?_, fun _ _ he _ _ => ?_⟩
    · exact LReadbackIn.lam_prin ((c.kind_old hlt h1 h2).trans hk) hp
        (depart c hxA hneg (Or.inl ⟨h1, h2, rfl⟩) (P := []) hR1 ih)
    · have := congrArg Endpoint.node he; simp only at this; rw [this, c.ha] at hk; cases hk
    · have := congrArg Endpoint.node he; simp only at this; rw [this, c.hf] at hk; cases hk
  | @lam_var e acc cs binders idx hk hp hlook =>
    intro cb inFn hbs hR
    subst hbs
    have hlt := c.lt_of_kind hk (by decide)
    refine ⟨fun h1 h2 => ?_, fun he => ?_, fun _ _ he _ _ => ?_⟩
    · exact LReadbackIn.lam_var ((c.kind_old hlt h1 h2).trans hk) hp hlook
    · have := congrArg Endpoint.node he; simp only at this; rw [this, c.ha] at hk; cases hk
    · have := congrArg Endpoint.node he; simp only at this; rw [this, c.hf] at hk; cases hk
  | @app e acc cs binders fn ar hk hp hfn har ihf iha =>
    intro cb inFn hbs hR
    subst hbs
    have hlt := c.lt_of_kind hk (by decide)
    have hpA : g.Active ⟨e.node, .prin⟩ := c.actK hk (Or.inr (Or.inl rfl)) _
    have haA : g.Active ⟨e.node, .aux2⟩ := c.actK hk (Or.inr (Or.inl rfl)) _
    have hpn : epPol g d ⟨e.node, .prin⟩ = false := by simp [epPol, hk]
    have han : epPol g d ⟨e.node, .aux2⟩ = false := by simp [epPol, hk]
    refine ⟨fun h1 h2 => ?_, fun he => ?_, fun _ _ he _ _ => ?_⟩
    · exact LReadbackIn.app ((c.kind_old hlt h1 h2).trans hk) hp
        (depart c hpA hpn (Or.inl ⟨h1, h2, rfl⟩) (P := []) (RBSub.app_fn hR hk hp) ihf)
        (depart c haA han (Or.inl ⟨h1, h2, rfl⟩) (P := []) (RBSub.app_arg hR hk hp) iha)
    · subst he
      -- Extract the top `(color f, b)` frame from `hfn` at `g.get ⟨a, .prin⟩ = ⟨f, .prin⟩`.
      have hfn' : LReadbackIn g color wlab ⟨f, .prin⟩ (wlab ⟨a, .prin⟩) cs (eraseBinders cb) fn := by
        simpa only [c.pr'] using hfn
      obtain ⟨b, cs', rfl⟩ : ∃ b cs', cs = (color f, b) :: cs' := by
        cases hfn' with
        | lam_prin hk' _ _ => simp [c.hf] at hk'
        | lam_var hk' _ _ => simp [c.hf] at hk'
        | app hk' _ _ _ => simp [c.hf] at hk'
        | fan_aux1 _ hp' _ _ => cases hp'
        | fan_aux2 _ hp' _ _ => cases hp'
        | fan_prin_false _ _ hc _ => subst hc; exact ⟨false, _, rfl⟩
        | fan_prin_true _ _ hc _ => subst hc; exact ⟨true, _, rfl⟩
      have hnot : color f ∉ cs'.map Prod.fst :=
        (List.nodup_cons.mp (RBReach.cs_nodup hR)).1
      have hwpr : wlab ⟨a, .prin⟩ = wlab ⟨f, .prin⟩ := by
        have := hsymm ⟨a, .prin⟩ (c.acta .prin)
        rw [c.pr'] at this; exact this.symm
      refine FL.LReadbackIn.fan_prin_bp b c.kind_dr rfl (colorFL_new 2) ?_
      dsimp only
      rw [c.get_dr b, wlabFA_int 2 (bp_ne_prin b), List.append_nil]
      refine LReadbackIn.app (c.kind_N b) rfl ?_ ?_
      · exact (ihf cb true rfl (RBSub.app_fn hR hk hp)).2.2 b cs' c.pr' rfl hwpr
      · dsimp only
        rw [c.get_copy2 b, wlabFA_int (bn b) (by decide : Port.aux2 ≠ .prin)]
        refine FL.LReadbackIn.fan_aux_bp b c.kind_da rfl (by rw [colorFL_new]; exact hnot) ?_
        dsimp only
        rw [colorFL_new]
        exact depart c haA han (Or.inr ⟨rfl, rfl⟩) (P := []) (RBSub.app_arg hR hk hp) iha
    · have := congrArg Endpoint.node he; simp only at this; rw [this, c.hf] at hk; cases hk
  | @fan_aux1 e acc cs binders u hk hp hnot hrec ih =>
    intro cb inFn hbs hR
    subst hbs
    have hR1 := RBSub.fan_aux1 hR hk hp hnot
    have hlt := c.lt_of_kind hk (by decide)
    refine ⟨fun h1 h2 => ?_, fun he => ?_, fun _ _ he _ _ => ?_⟩
    · have hpos := (RBReach.active_and_pol_true c.wf c.pol hR).2
      have hde : d e.node = true := by simpa [epPol, hk, hp] using hpos
      have hxA : g.Active ⟨e.node, .prin⟩ := c.actK hk (Or.inr (Or.inr rfl)) _
      have hneg : epPol g d ⟨e.node, .prin⟩ = false := by simp [epPol, hk, hde]
      refine LReadbackIn.fan_aux1 ((c.kind_old hlt h1 h2).trans hk) hp
        (by rw [colorFL_old hlt]; exact hnot) ?_
      rw [colorFL_old hlt]
      exact depart c hxA hneg (Or.inl ⟨h1, h2, rfl⟩) (P := acc) hR1 ih
    · have := congrArg Endpoint.node he; simp only at this; rw [this, c.ha] at hk; cases hk
    · rw [he] at hp; cases hp
  | @fan_aux2 e acc cs binders u hk hp hnot hrec ih =>
    intro cb inFn hbs hR
    subst hbs
    have hR1 := RBSub.fan_aux2 hR hk hp hnot
    have hlt := c.lt_of_kind hk (by decide)
    refine ⟨fun h1 h2 => ?_, fun he => ?_, fun _ _ he _ _ => ?_⟩
    · have hpos := (RBReach.active_and_pol_true c.wf c.pol hR).2
      have hde : d e.node = true := by simpa [epPol, hk, hp] using hpos
      have hxA : g.Active ⟨e.node, .prin⟩ := c.actK hk (Or.inr (Or.inr rfl)) _
      have hneg : epPol g d ⟨e.node, .prin⟩ = false := by simp [epPol, hk, hde]
      refine LReadbackIn.fan_aux2 ((c.kind_old hlt h1 h2).trans hk) hp
        (by rw [colorFL_old hlt]; exact hnot) ?_
      rw [colorFL_old hlt]
      exact depart c hxA hneg (Or.inl ⟨h1, h2, rfl⟩) (P := acc) hR1 ih
    · have := congrArg Endpoint.node he; simp only at this; rw [this, c.ha] at hk; cases hk
    · rw [he] at hp; cases hp
  | @fan_prin_false e acc col cs binders u hk hp hc hrec ih =>
    intro cb inFn hbs hR
    subst hbs
    have hR1 := RBSub.fan_prin_false hR hk hp hc
    have hlt := c.lt_of_kind hk (by decide)
    refine ⟨fun h1 h2 => ?_, fun he => ?_, fun b cs' he hcs hacc => ?_⟩
    · have hpos := (RBReach.active_and_pol_true c.wf c.pol hR).2
      have hde : d e.node = false := by simpa [epPol, hk, hp] using hpos
      have hxA : g.Active ⟨e.node, .aux1⟩ := c.actK hk (Or.inr (Or.inr rfl)) _
      have hneg : epPol g d ⟨e.node, .aux1⟩ = false := by simp [epPol, hk, hde]
      exact LReadbackIn.fan_prin_false ((c.kind_old hlt h1 h2).trans hk) hp
        (by rw [colorFL_old hlt]; exact hc)
        (depart c hxA hneg (Or.inl ⟨h1, h2, rfl⟩) (P := acc) hR1 ih)
    · rw [he] at hp; cases hp
    · subst he
      simp only [List.cons.injEq, Prod.mk.injEq] at hcs
      obtain ⟨⟨_, rfl⟩, rfl⟩ := hcs
      rw [c.get_copy_prin false, c.wlabFA_copy_prin false]
      have ⟨o1, o2⟩ := c.faux_target_out false
      rw [← hacc]
      exact (ih cb inFn rfl hR1).1 o1 o2
  | @fan_prin_true e acc col cs binders u hk hp hc hrec ih =>
    intro cb inFn hbs hR
    subst hbs
    have hR1 := RBSub.fan_prin_true hR hk hp hc
    have hlt := c.lt_of_kind hk (by decide)
    refine ⟨fun h1 h2 => ?_, fun he => ?_, fun b cs' he hcs hacc => ?_⟩
    · have hpos := (RBReach.active_and_pol_true c.wf c.pol hR).2
      have hde : d e.node = false := by simpa [epPol, hk, hp] using hpos
      have hxA : g.Active ⟨e.node, .aux2⟩ := c.actK hk (Or.inr (Or.inr rfl)) _
      have hneg : epPol g d ⟨e.node, .aux2⟩ = false := by simp [epPol, hk, hde]
      exact LReadbackIn.fan_prin_true ((c.kind_old hlt h1 h2).trans hk) hp
        (by rw [colorFL_old hlt]; exact hc)
        (depart c hxA hneg (Or.inl ⟨h1, h2, rfl⟩) (P := acc) hR1 ih)
    · rw [he] at hp; cases hp
    · subst he
      simp only [List.cons.injEq, Prod.mk.injEq] at hcs
      obtain ⟨⟨_, rfl⟩, rfl⟩ := hcs
      rw [c.get_copy_prin true, c.wlabFA_copy_prin true]
      have ⟨o1, o2⟩ := c.faux_target_out true
      rw [← hacc]
      exact (ih cb inFn rfl hR1).1 o1 o2

/-- The `readback` field after `stepFanApp`. -/
theorem readback_root (c : Ctx g d dp ty f a) {K : Nat} {u : LTerm} {Done : List Label}
    (hs : EAL1State g K d dp ty color wlab u Done) :
    LReadbackIn (g.stepFanApp f a) (colorFL g color f) (wlabFA g wlab f a)
      ((g.stepFanApp f a).get ⟨0, .prin⟩) (wlabFA g wlab f a ⟨0, .prin⟩) [] [] u :=
  depart c c.rootA c.root_neg (Or.inl ⟨c.root_ne_f, c.root_ne_a, rfl⟩) (P := []) (cb := [])
    (inFn := false) .refl (forward c hs.wlab_symm hs.readback)

end Forward

/-! ## Reverse simulation: paths of `stepFanApp f a` are paths of `g` -/

/-- Endpoint/stack correspondence between new and old states (fan-walk level). -/
inductive WRel (N : Nat) (f a : NodeId) (c : Nat) :
    Endpoint → List (Nat × Bool) → Endpoint → List (Nat × Bool) → Prop
  | out {e : Endpoint} {cs} : e.node ≠ f → e.node ≠ a → e.node < N → WRel N f a c e cs e cs
  | drprin {cs} : WRel N f a c ⟨N + 2, .prin⟩ cs ⟨a, .aux1⟩ cs
  | aaux1 {cs} (b : Bool) : WRel N f a c ⟨N + bn b, .aux1⟩ cs ⟨a, .aux1⟩ ((c, b) :: cs)

/-- Full readback-state correspondence: either a `WRel` state with identical label, binder stack,
and flag, or a state at `da.aux_b` just after entering the argument of copy `a_b`. -/
def Rel (N : Nat) (f a : NodeId) (c : Nat) (e' : Endpoint) (acc' : Label)
    (cs' : List (Nat × Bool)) (cb' : List (NodeId × List (Nat × Bool))) (inFn' : Bool)
    (e : Endpoint) (acc : Label) (cs : List (Nat × Bool))
    (cb : List (NodeId × List (Nat × Bool))) (inFn : Bool) : Prop :=
  (WRel N f a c e' cs' e cs ∧ acc' = acc ∧ cb' = cb ∧ inFn' = inFn) ∨
  (∃ b, e' = ⟨N + 3, bp b⟩ ∧ acc' = [] ∧ e = ⟨a, .aux1⟩ ∧ cs = (c, b) :: cs' ∧
    cb' = cb ∧ inFn' = false)

section Reverse

variable {g : Net} {d dp : NodeId → Bool} {ty : Endpoint → PortType} {f a : NodeId}
  {color : NodeId → Nat} {wlab : Endpoint → Label}

/-- Crossing a rewired negative wire (external or `a.aux2`): no fan step is needed. -/
theorem cross (c : Ctx g d dp ty f a) (wlab : Endpoint → Label) {x x' : Endpoint} (hx : g.Active x)
    (hneg : epPol g d x = false)
    (hcl : (x.node ≠ f ∧ x.node ≠ a ∧ x' = x) ∨
      (x = ⟨a, .aux2⟩ ∧ x' = ⟨g.nodes.length + 3, .prin⟩))
    (cs : List (Nat × Bool)) :
    wlab x = wlabFA g wlab f a x' ∧
    WRel g.nodes.length f a (color f) ((g.stepFanApp f a).get x') cs (g.get x) cs := by
  have hcl' : (x.node ≠ f ∧ x.node ≠ a) ∨ x = ⟨a, .aux2⟩ := by
    rcases hcl with ⟨h1, h2, _⟩ | ⟨h, _⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr h
  have hget : (g.stepFanApp f a).get x' = phiFL g.nodes.length f a (g.get x) := by
    rcases hcl with ⟨h1, h2, rfl⟩ | ⟨rfl, rfl⟩
    · exact c.get_old (c.active_old hx h1 h2) hx.1
    · exact c.get_new_prin 3 (by decide)
  have hw : wlabFA g wlab f a x' = wlab x := by
    rcases hcl with ⟨_, _, rfl⟩ | ⟨rfl, rfl⟩
    · rw [wlabFA_old hx.1, c.extF_depart hx hneg hcl', List.nil_append]
    · rw [wlabFA_new 3]; simp only [bnd]
      rw [c.extF_depart hx hneg hcl', List.nil_append]
  refine ⟨hw.symm, ?_⟩
  rw [hget]
  rcases c.get_class hx hneg hcl' with ⟨o1, o2⟩ | hb
  · rw [phi_out o1 o2]
    exact .out o1 o2 (c.wf.target_active x hx).1
  · rw [hb, phi_l1 c.ne]
    exact .drprin

theorem cross_rel (c : Ctx g d dp ty f a) {x x' : Endpoint} (hx : g.Active x)
    (hneg : epPol g d x = false)
    (hcl : (x.node ≠ f ∧ x.node ≠ a ∧ x' = x) ∨
      (x = ⟨a, .aux2⟩ ∧ x' = ⟨g.nodes.length + 3, .prin⟩))
    {s₀ : Endpoint} {A₀ cs₀ cb₀ inFn₀} {P cs cb inFn}
    (hsub : RBSub g color wlab s₀ A₀ cs₀ cb₀ inFn₀ (g.get x) (P ++ wlab x) cs cb inFn) :
    ∃ e acc cs₁ cb₁ inFn₁,
      Rel g.nodes.length f a (color f) ((g.stepFanApp f a).get x') (P ++ wlabFA g wlab f a x')
        cs cb inFn e acc cs₁ cb₁ inFn₁ ∧
      RBSub g color wlab s₀ A₀ cs₀ cb₀ inFn₀ e acc cs₁ cb₁ inFn₁ := by
  obtain ⟨hlab, hwr⟩ := cross c wlab hx hneg hcl cs
  exact ⟨g.get x, P ++ wlab x, cs, cb, inFn, Or.inl ⟨hwr, by rw [hlab], rfl, rfl⟩, hsub⟩

theorem reverse (c : Ctx g d dp ty f a)
    (hsymm : ∀ e, g.Active e → wlab (g.get e) = wlab e)
    {e₀' : Endpoint} {acc₀' cs₀' cb₀' inFn₀'} {e₀ : Endpoint} {acc₀ cs₀ cb₀ inFn₀}
    (hR₀ : RBReach g color wlab e₀ acc₀ cs₀ cb₀ inFn₀)
    (hrel₀ : Rel g.nodes.length f a (color f) e₀' acc₀' cs₀' cb₀' inFn₀' e₀ acc₀ cs₀ cb₀ inFn₀)
    {e' : Endpoint} {acc' cs' cb' inFn'}
    (h : RBSub (g.stepFanApp f a) (colorFL g color f) (wlabFA g wlab f a)
      e₀' acc₀' cs₀' cb₀' inFn₀' e' acc' cs' cb' inFn') :
    ∃ e acc cs cb inFn,
      Rel g.nodes.length f a (color f) e' acc' cs' cb' inFn' e acc cs cb inFn ∧
      RBSub g color wlab e₀ acc₀ cs₀ cb₀ inFn₀ e acc cs cb inFn := by
  induction h with
  | refl => exact ⟨_, _, _, _, _, hrel₀, .refl⟩
  | @lam_prin e' acc' cs' cb' inFn' _ hk' hp' ih =>
    obtain ⟨e, acc, cs, cb, inFn, hrel, hsub⟩ := ih
    rcases hrel with ⟨hw, rfl, rfl, rfl⟩ | ⟨b, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases hw with
      | out h1 h2 hlt =>
        have hk : g.kindOf e'.node = .lam := (c.kind_old hlt h1 h2).symm.trans hk'
        have hs1 := RBSub.lam_prin hsub hk hp'
        have hxA : g.Active ⟨e'.node, .aux2⟩ := c.actK hk (Or.inl rfl) _
        have hneg : epPol g d ⟨e'.node, .aux2⟩ = false := by simp [epPol, hk]
        have := cross_rel c hxA hneg (Or.inl ⟨h1, h2, rfl⟩) (P := []) hs1
        simpa only [List.nil_append] using this
      | drprin => rw [c.kind_dr] at hk'; cases hk'
      | aaux1 b => rw [c.kind_N] at hk'; cases hk'
    · rw [c.kind_da] at hk'; cases hk'
  | @app_fn e' acc' cs' cb' inFn' _ hk' hp' ih =>
    obtain ⟨e, acc, cs, cb, inFn, hrel, hsub⟩ := ih
    rcases hrel with ⟨hw, rfl, rfl, rfl⟩ | ⟨b, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases hw with
      | out h1 h2 hlt =>
        have hk : g.kindOf e'.node = .app := (c.kind_old hlt h1 h2).symm.trans hk'
        have hs1 := RBSub.app_fn hsub hk hp'
        have hxA : g.Active ⟨e'.node, .prin⟩ := c.actK hk (Or.inr (Or.inl rfl)) _
        have hneg : epPol g d ⟨e'.node, .prin⟩ = false := by simp [epPol, hk]
        have := cross_rel c hxA hneg (Or.inl ⟨h1, h2, rfl⟩) (P := []) hs1
        simpa only [List.nil_append] using this
      | drprin => rw [c.kind_dr] at hk'; cases hk'
      | aaux1 b =>
        have hs1 := RBSub.app_fn hsub c.ha rfl
        dsimp only at hs1
        rw [c.pr'] at hs1
        have hs2 := RBSub.fan_prin_bp b hs1 c.hf rfl rfl
        have hwpr : wlab ⟨a, .prin⟩ = wlab ⟨f, .prin⟩ := by
          have := hsymm ⟨a, .prin⟩ (c.acta .prin)
          rw [c.pr'] at this; exact this.symm
        have ⟨o1, o2⟩ := c.faux_target_out b
        refine ⟨g.get ⟨f, bp b⟩, wlab ⟨a, .prin⟩ ++ wlab ⟨f, bp b⟩, cs', cb', true,
          Or.inl ⟨?_, ?_, rfl, rfl⟩, hs2⟩
        · dsimp only; rw [c.get_copy_prin b]
          exact .out o1 o2 (c.wf.target_active _ (c.actf (bp b))).1
        · dsimp only; rw [c.wlabFA_copy_prin b, hwpr]
    · rw [c.kind_da] at hk'; cases hk'
  | @app_arg e' acc' cs' cb' inFn' _ hk' hp' ih =>
    obtain ⟨e, acc, cs, cb, inFn, hrel, hsub⟩ := ih
    rcases hrel with ⟨hw, rfl, rfl, rfl⟩ | ⟨b, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases hw with
      | out h1 h2 hlt =>
        have hk : g.kindOf e'.node = .app := (c.kind_old hlt h1 h2).symm.trans hk'
        have hs1 := RBSub.app_arg hsub hk hp'
        have hxA : g.Active ⟨e'.node, .aux2⟩ := c.actK hk (Or.inr (Or.inl rfl)) _
        have hneg : epPol g d ⟨e'.node, .aux2⟩ = false := by simp [epPol, hk]
        have := cross_rel c hxA hneg (Or.inl ⟨h1, h2, rfl⟩) (P := []) hs1
        simpa only [List.nil_append] using this
      | drprin => rw [c.kind_dr] at hk'; cases hk'
      | aaux1 b =>
        refine ⟨⟨a, .aux1⟩, acc', (color f, b) :: cs', cb', inFn',
          Or.inr ⟨b, ?_, ?_, rfl, rfl, rfl, rfl⟩, hsub⟩
        · exact c.get_copy2 b
        · exact wlabFA_int _ (by decide)
    · rw [c.kind_da] at hk'; cases hk'
  | @fan_aux1 e' acc' cs' cb' inFn' _ hk' hp' hn' ih =>
    obtain ⟨e, acc, cs, cb, inFn, hrel, hsub⟩ := ih
    rcases hrel with ⟨hw, rfl, rfl, rfl⟩ | ⟨b, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases hw with
      | out h1 h2 hlt =>
        have hk : g.kindOf e'.node = .fan := (c.kind_old hlt h1 h2).symm.trans hk'
        rw [colorFL_old hlt] at hn' ⊢
        have hRe := RBSub.trans hR₀ hsub
        have hpos := (RBReach.active_and_pol_true c.wf c.pol hRe).2
        have hde : d e'.node = true := by simpa [epPol, hk, hp'] using hpos
        have hs1 := RBSub.fan_aux1 hsub hk hp' hn'
        have hxA : g.Active ⟨e'.node, .prin⟩ := c.actK hk (Or.inr (Or.inr rfl)) _
        have hneg : epPol g d ⟨e'.node, .prin⟩ = false := by simp [epPol, hk, hde]
        exact cross_rel c hxA hneg (Or.inl ⟨h1, h2, rfl⟩) (P := acc') hs1
      | drprin => cases hp'
      | aaux1 b => rw [c.kind_N] at hk'; cases hk'
    · have hb : b = false := by cases b <;> simp_all [bp]
      subst hb
      rw [colorFL_new, List.nil_append]
      have hs1 := RBSub.app_arg hsub c.ha rfl
      have hxA : g.Active ⟨a, .aux2⟩ := c.acta .aux2
      have hneg : epPol g d ⟨a, .aux2⟩ = false := by simp [epPol, c.ha]
      have := cross_rel c hxA hneg (Or.inr ⟨rfl, rfl⟩) (P := []) hs1
      simpa only [List.nil_append] using this
  | @fan_aux2 e' acc' cs' cb' inFn' _ hk' hp' hn' ih =>
    obtain ⟨e, acc, cs, cb, inFn, hrel, hsub⟩ := ih
    rcases hrel with ⟨hw, rfl, rfl, rfl⟩ | ⟨b, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases hw with
      | out h1 h2 hlt =>
        have hk : g.kindOf e'.node = .fan := (c.kind_old hlt h1 h2).symm.trans hk'
        rw [colorFL_old hlt] at hn' ⊢
        have hRe := RBSub.trans hR₀ hsub
        have hpos := (RBReach.active_and_pol_true c.wf c.pol hRe).2
        have hde : d e'.node = true := by simpa [epPol, hk, hp'] using hpos
        have hs1 := RBSub.fan_aux2 hsub hk hp' hn'
        have hxA : g.Active ⟨e'.node, .prin⟩ := c.actK hk (Or.inr (Or.inr rfl)) _
        have hneg : epPol g d ⟨e'.node, .prin⟩ = false := by simp [epPol, hk, hde]
        exact cross_rel c hxA hneg (Or.inl ⟨h1, h2, rfl⟩) (P := acc') hs1
      | drprin => cases hp'
      | aaux1 b => rw [c.kind_N] at hk'; cases hk'
    · have hb : b = true := by cases b <;> simp_all [bp]
      subst hb
      rw [colorFL_new, List.nil_append]
      have hs1 := RBSub.app_arg hsub c.ha rfl
      have hxA : g.Active ⟨a, .aux2⟩ := c.acta .aux2
      have hneg : epPol g d ⟨a, .aux2⟩ = false := by simp [epPol, c.ha]
      have := cross_rel c hxA hneg (Or.inr ⟨rfl, rfl⟩) (P := []) hs1
      simpa only [List.nil_append] using this
  | @fan_prin_false e' acc' col cs' cb' inFn' _ hk' hp' hc' ih =>
    obtain ⟨e, acc, cs, cb, inFn, hrel, hsub⟩ := ih
    rcases hrel with ⟨hw, rfl, rfl, rfl⟩ | ⟨b, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases hw with
      | out h1 h2 hlt =>
        have hk : g.kindOf e'.node = .fan := (c.kind_old hlt h1 h2).symm.trans hk'
        rw [colorFL_old hlt] at hc'
        have hRe := RBSub.trans hR₀ hsub
        have hpos := (RBReach.active_and_pol_true c.wf c.pol hRe).2
        have hde : d e'.node = false := by simpa [epPol, hk, hp'] using hpos
        have hs1 := RBSub.fan_prin_false hsub hk hp' hc'
        have hxA : g.Active ⟨e'.node, .aux1⟩ := c.actK hk (Or.inr (Or.inr rfl)) _
        have hneg : epPol g d ⟨e'.node, .aux1⟩ = false := by simp [epPol, hk, hde]
        exact cross_rel c hxA hneg (Or.inl ⟨h1, h2, rfl⟩) (P := acc') hs1
      | drprin =>
        rw [colorFL_new] at hc'; subst hc'
        refine ⟨⟨a, .aux1⟩, acc', (color f, false) :: cs', cb', inFn',
          Or.inl ⟨?_, ?_, rfl, rfl⟩, hsub⟩
        · have h : (g.stepFanApp f a).get ⟨g.nodes.length + 2, .aux1⟩ =
              ⟨g.nodes.length + bn false, .aux1⟩ := c.get_dr false
          dsimp only; rw [h]; exact .aaux1 false
        · dsimp only; rw [wlabFA_int 2 (by decide), List.append_nil]
      | aaux1 b => rw [c.kind_N] at hk'; cases hk'
    · exact absurd hp' (bp_ne_prin b)
  | @fan_prin_true e' acc' col cs' cb' inFn' _ hk' hp' hc' ih =>
    obtain ⟨e, acc, cs, cb, inFn, hrel, hsub⟩ := ih
    rcases hrel with ⟨hw, rfl, rfl, rfl⟩ | ⟨b, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases hw with
      | out h1 h2 hlt =>
        have hk : g.kindOf e'.node = .fan := (c.kind_old hlt h1 h2).symm.trans hk'
        rw [colorFL_old hlt] at hc'
        have hRe := RBSub.trans hR₀ hsub
        have hpos := (RBReach.active_and_pol_true c.wf c.pol hRe).2
        have hde : d e'.node = false := by simpa [epPol, hk, hp'] using hpos
        have hs1 := RBSub.fan_prin_true hsub hk hp' hc'
        have hxA : g.Active ⟨e'.node, .aux2⟩ := c.actK hk (Or.inr (Or.inr rfl)) _
        have hneg : epPol g d ⟨e'.node, .aux2⟩ = false := by simp [epPol, hk, hde]
        exact cross_rel c hxA hneg (Or.inl ⟨h1, h2, rfl⟩) (P := acc') hs1
      | drprin =>
        rw [colorFL_new] at hc'; subst hc'
        refine ⟨⟨a, .aux1⟩, acc', (color f, true) :: cs', cb', inFn',
          Or.inl ⟨?_, ?_, rfl, rfl⟩, hsub⟩
        · have h : (g.stepFanApp f a).get ⟨g.nodes.length + 2, .aux2⟩ =
              ⟨g.nodes.length + bn true, .aux1⟩ := c.get_dr true
          dsimp only; rw [h]; exact .aaux1 true
        · dsimp only; rw [wlabFA_int 2 (by decide), List.append_nil]
      | aaux1 b => rw [c.kind_N] at hk'; cases hk'
    · exact absurd hp' (bp_ne_prin b)

/-- Reverse simulation from the root. -/
theorem reach_rev (c : Ctx g d dp ty f a)
    (hsymm : ∀ e, g.Active e → wlab (g.get e) = wlab e)
    {e' : Endpoint} {acc' cs' cb' inFn'}
    (hR : RBReach (g.stepFanApp f a) (colorFL g color f) (wlabFA g wlab f a) e' acc' cs' cb' inFn') :
    ∃ e acc cs cb inFn,
      Rel g.nodes.length f a (color f) e' acc' cs' cb' inFn' e acc cs cb inFn ∧
      RBReach g color wlab e acc cs cb inFn := by
  obtain ⟨e₀, a₀, s₀, b₀, i₀, hrel₀, hsub₀⟩ :=
    cross_rel c c.rootA c.root_neg (Or.inl ⟨c.root_ne_f, c.root_ne_a, rfl⟩) (P := [])
      (s₀ := g.get ⟨0, .prin⟩) (A₀ := wlab ⟨0, .prin⟩) (cs₀ := []) (cb₀ := []) (inFn₀ := false) .refl
  simp only [List.nil_append] at hrel₀
  obtain ⟨e, acc, cs, cb, inFn, hrel, hsub⟩ := reverse c hsymm hsub₀ hrel₀ hR
  exact ⟨e, acc, cs, cb, inFn, hrel, RBSub.trans hsub₀ hsub⟩

/-- Reverse simulation of `FanWalk` paths starting from a `WRel`-related reachable state. -/
theorem fw_rev (c : Ctx g d dp ty f a)
    {e₀' : Endpoint} {cs₀'} {e₀ : Endpoint} {cs₀ A cb inFn}
    (hw₀ : WRel g.nodes.length f a (color f) e₀' cs₀' e₀ cs₀)
    (hR₀ : RBReach g color wlab e₀ A cs₀ cb inFn)
    {t' : Endpoint} {suf' cst'}
    (h : FanWalk (g.stepFanApp f a) (colorFL g color f) (wlabFA g wlab f a) e₀' cs₀' t' suf' cst') :
    ∃ t suf cst, FanWalk g color wlab e₀ cs₀ t suf cst ∧ suf = suf' ∧
      WRel g.nodes.length f a (color f) t' cst' t cst := by
  induction h with
  | nil => exact ⟨e₀, [], cs₀, .nil, rfl, hw₀⟩
  | @aux1 e' suf' cs' _ hk' hp' hn' ih =>
    obtain ⟨t, suf, cst, hwk, rfl, hw⟩ := ih
    cases hw with
    | out h1 h2 hlt =>
      have hk : g.kindOf e'.node = .fan := (c.kind_old hlt h1 h2).symm.trans hk'
      rw [colorFL_old hlt] at hn' ⊢
      have hRe := RBSub.trans hR₀ (FF.FanWalk.toRBSub hwk A cb inFn)
      have hpos := (RBReach.active_and_pol_true c.wf c.pol hRe).2
      have hde : d e'.node = true := by simpa [epPol, hk, hp'] using hpos
      have hw1 := FanWalk.aux1 hwk hk hp' hn'
      have hxA : g.Active ⟨e'.node, .prin⟩ := c.actK hk (Or.inr (Or.inr rfl)) _
      have hneg : epPol g d ⟨e'.node, .prin⟩ = false := by simp [epPol, hk, hde]
      obtain ⟨hlab, hw2⟩ := cross c wlab hxA hneg (Or.inl ⟨h1, h2, rfl⟩) ((color e'.node, false) :: cs')
      exact ⟨g.get ⟨e'.node, .prin⟩, suf ++ wlab ⟨e'.node, .prin⟩, (color e'.node, false) :: cs',
        hw1, by rw [hlab], hw2⟩
    | drprin => cases hp'
    | aaux1 b => rw [c.kind_N] at hk'; cases hk'
  | @aux2 e' suf' cs' _ hk' hp' hn' ih =>
    obtain ⟨t, suf, cst, hwk, rfl, hw⟩ := ih
    cases hw with
    | out h1 h2 hlt =>
      have hk : g.kindOf e'.node = .fan := (c.kind_old hlt h1 h2).symm.trans hk'
      rw [colorFL_old hlt] at hn' ⊢
      have hRe := RBSub.trans hR₀ (FF.FanWalk.toRBSub hwk A cb inFn)
      have hpos := (RBReach.active_and_pol_true c.wf c.pol hRe).2
      have hde : d e'.node = true := by simpa [epPol, hk, hp'] using hpos
      have hw1 := FanWalk.aux2 hwk hk hp' hn'
      have hxA : g.Active ⟨e'.node, .prin⟩ := c.actK hk (Or.inr (Or.inr rfl)) _
      have hneg : epPol g d ⟨e'.node, .prin⟩ = false := by simp [epPol, hk, hde]
      obtain ⟨hlab, hw2⟩ := cross c wlab hxA hneg (Or.inl ⟨h1, h2, rfl⟩) ((color e'.node, true) :: cs')
      exact ⟨g.get ⟨e'.node, .prin⟩, suf ++ wlab ⟨e'.node, .prin⟩, (color e'.node, true) :: cs',
        hw1, by rw [hlab], hw2⟩
    | drprin => cases hp'
    | aaux1 b => rw [c.kind_N] at hk'; cases hk'
  | @prin_false e' suf' col cs' _ hk' hp' hc' ih =>
    obtain ⟨t, suf, cst, hwk, rfl, hw⟩ := ih
    cases hw with
    | out h1 h2 hlt =>
      have hk : g.kindOf e'.node = .fan := (c.kind_old hlt h1 h2).symm.trans hk'
      rw [colorFL_old hlt] at hc'
      have hRe := RBSub.trans hR₀ (FF.FanWalk.toRBSub hwk A cb inFn)
      have hpos := (RBReach.active_and_pol_true c.wf c.pol hRe).2
      have hde : d e'.node = false := by simpa [epPol, hk, hp'] using hpos
      have hw1 := FanWalk.prin_false hwk hk hp' hc'
      have hxA : g.Active ⟨e'.node, .aux1⟩ := c.actK hk (Or.inr (Or.inr rfl)) _
      have hneg : epPol g d ⟨e'.node, .aux1⟩ = false := by simp [epPol, hk, hde]
      obtain ⟨hlab, hw2⟩ := cross c wlab hxA hneg (Or.inl ⟨h1, h2, rfl⟩) cs'
      exact ⟨g.get ⟨e'.node, .aux1⟩, suf ++ wlab ⟨e'.node, .aux1⟩, cs', hw1, by rw [hlab], hw2⟩
    | drprin =>
      rw [colorFL_new] at hc'; subst hc'
      refine ⟨_, _, _, hwk, ?_, ?_⟩
      · rw [wlabFA_int 2 (by decide), List.append_nil]
      · have h : (g.stepFanApp f a).get ⟨g.nodes.length + 2, .aux1⟩ =
            ⟨g.nodes.length + bn false, .aux1⟩ := c.get_dr false
        dsimp only; rw [h]; exact .aaux1 false
    | aaux1 b => rw [c.kind_N] at hk'; cases hk'
  | @prin_true e' suf' col cs' _ hk' hp' hc' ih =>
    obtain ⟨t, suf, cst, hwk, rfl, hw⟩ := ih
    cases hw with
    | out h1 h2 hlt =>
      have hk : g.kindOf e'.node = .fan := (c.kind_old hlt h1 h2).symm.trans hk'
      rw [colorFL_old hlt] at hc'
      have hRe := RBSub.trans hR₀ (FF.FanWalk.toRBSub hwk A cb inFn)
      have hpos := (RBReach.active_and_pol_true c.wf c.pol hRe).2
      have hde : d e'.node = false := by simpa [epPol, hk, hp'] using hpos
      have hw1 := FanWalk.prin_true hwk hk hp' hc'
      have hxA : g.Active ⟨e'.node, .aux2⟩ := c.actK hk (Or.inr (Or.inr rfl)) _
      have hneg : epPol g d ⟨e'.node, .aux2⟩ = false := by simp [epPol, hk, hde]
      obtain ⟨hlab, hw2⟩ := cross c wlab hxA hneg (Or.inl ⟨h1, h2, rfl⟩) cs'
      exact ⟨g.get ⟨e'.node, .aux2⟩, suf ++ wlab ⟨e'.node, .aux2⟩, cs', hw1, by rw [hlab], hw2⟩
    | drprin =>
      rw [colorFL_new] at hc'; subst hc'
      refine ⟨_, _, _, hwk, ?_, ?_⟩
      · rw [wlabFA_int 2 (by decide), List.append_nil]
      · have h : (g.stepFanApp f a).get ⟨g.nodes.length + 2, .aux2⟩ =
            ⟨g.nodes.length + bn true, .aux1⟩ := c.get_dr true
        dsimp only; rw [h]; exact .aaux1 true
    | aaux1 b => rw [c.kind_N] at hk'; cases hk'

end Reverse

/-! ## Inversion of the state correspondence -/

theorem rel_cases {N : Nat} {f a : NodeId} {c' : Nat} {e' : Endpoint} {acc' cs' cb' inFn'}
    {e : Endpoint} {acc cs cb inFn}
    (h : Rel N f a c' e' acc' cs' cb' inFn' e acc cs cb inFn) :
    (e'.node < N ∧ e'.node ≠ f ∧ e'.node ≠ a ∧ e' = e ∧ acc' = acc ∧ cs' = cs ∧
      cb' = cb ∧ inFn' = inFn) ∨
    (e' = ⟨N + 2, .prin⟩ ∧ e = ⟨a, .aux1⟩ ∧ acc' = acc ∧ cs' = cs ∧ cb' = cb ∧ inFn' = inFn) ∨
    (∃ b, e' = ⟨N + bn b, .aux1⟩ ∧ e = ⟨a, .aux1⟩ ∧ acc' = acc ∧ cs = (c', b) :: cs' ∧
      cb' = cb ∧ inFn' = inFn) ∨
    (∃ b, e' = ⟨N + 3, bp b⟩ ∧ acc' = [] ∧ e = ⟨a, .aux1⟩ ∧ cs = (c', b) :: cs' ∧
      cb' = cb ∧ inFn' = false) := by
  rcases h with ⟨hw, h1, h2, h3⟩ | h
  · cases hw with
    | out o1 o2 o3 => exact Or.inl ⟨o3, o1, o2, rfl, h1, rfl, h2, h3⟩
    | drprin => exact Or.inr (Or.inl ⟨rfl, rfl, h1, rfl, h2, h3⟩)
    | aaux1 b => exact Or.inr (Or.inr (Or.inl ⟨b, rfl, rfl, h1, rfl, h2, h3⟩))
  · exact Or.inr (Or.inr (Or.inr h))

theorem rel_out {N : Nat} {f a : NodeId} {c' : Nat} {e' : Endpoint} {acc' cs' cb' inFn'}
    {e : Endpoint} {acc cs cb inFn}
    (h : Rel N f a c' e' acc' cs' cb' inFn' e acc cs cb inFn) (hlt : e'.node < N) :
    e'.node ≠ f ∧ e'.node ≠ a ∧ e' = e ∧ acc' = acc ∧ cs' = cs ∧ cb' = cb ∧ inFn' = inFn := by
  rcases rel_cases h with ⟨_, h1, h2, h3⟩ | ⟨he, -⟩ | ⟨b, he, -⟩ | ⟨b, he, -⟩
  · exact ⟨h1, h2, h3⟩
  all_goals (subst he; dsimp only at hlt; nomega)

/-- The old endpoint of a `WRel`-related new endpoint. -/
def oldE (N : Nat) (a : NodeId) (t : Endpoint) : Endpoint :=
  if t.node < N then t else ⟨a, .aux1⟩

theorem wrel_oldE {N : Nat} {f a : NodeId} {c' : Nat} {t : Endpoint} {cs' e cs}
    (h : WRel N f a c' t cs' e cs) : e = oldE N a t := by
  cases h with
  | out _ _ hlt => simp [oldE, hlt]
  | drprin =>
    have h1 : ¬ (N + 2 < N) := by omega
    simp [oldE, h1]
  | aaux1 b =>
    have h1 : ¬ (N + bn b < N) := by omega
    simp [oldE, h1]

theorem fanwalk_app {g : Net} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {e₀ : Endpoint} {cs₀ t suf cs} (h : FanWalk g color wlab e₀ cs₀ t suf cs)
    (hk : g.kindOf e₀.node = .app) : t = e₀ := by
  induction h with
  | nil => rfl
  | aux1 _ hk' _ _ ih => rw [ih, hk] at hk'; cases hk'
  | aux2 _ hk' _ _ ih => rw [ih, hk] at hk'; cases hk'
  | prin_false _ hk' _ _ ih => rw [ih, hk] at hk'; cases hk'
  | prin_true _ hk' _ _ ih => rw [ih, hk] at hk'; cases hk'

/-! ## The invariant fields after `stepFanApp` -/

section Fields

variable {g : Net} {d dp : NodeId → Bool} {ty : Endpoint → PortType} {f a : NodeId}
  {color : NodeId → Nat} {wlab : Endpoint → Label} {K : Nat} {u : LTerm} {Done : List Label}

theorem wrel_lfp (c : Ctx g d dp ty f a) {t' : Endpoint} {cs' t cs}
    (hw : WRel g.nodes.length f a (color f) t' cs' t cs)
    (hL : isLamOrFanPlus (g.stepFanApp f a) (fanDirCommute g d) t') : isLamOrFanPlus g d t := by
  cases hw with
  | out h1 h2 hlt =>
    simpa only [isLamOrFanPlus, c.kind_old hlt h1 h2, fdc_old hlt] using hL
  | drprin =>
    exfalso
    rcases hL with ⟨hk, _⟩ | ⟨_, hd, _⟩
    · dsimp only at hk; rw [c.kind_dr] at hk; cases hk
    · dsimp only at hd; rw [fdc_dv] at hd; cases hd
  | aaux1 b =>
    exfalso
    rcases hL with ⟨hk, _⟩ | ⟨hk, _⟩
    · dsimp only at hk; rw [c.kind_N] at hk; cases hk
    · dsimp only at hk; rw [c.kind_N] at hk; cases hk

theorem f_color_lt (c : Ctx g d dp ty f a) (hs : EAL1State g K d dp ty color wlab u Done) :
    ∀ f', (g.stepFanApp f a).kindOf f' = .fan → colorFL g color f f' < K := by
  intro f' hk
  by_cases hlt : f' < g.nodes.length
  · obtain ⟨_, _, hk'⟩ := c.live hlt (by rw [hk]; decide)
    rw [colorFL_old hlt]; exact hs.color_lt f' (hk'.symm.trans hk)
  · simp only [colorFL, hlt, ↓reduceIte]; exact hs.color_lt f c.hf

theorem extF_symm (c : Ctx g d dp ty f a) {y : Endpoint} (hy : g.Active y) :
    extF g wlab f (g.get y) = extF g wlab f y := by
  unfold extF
  rw [c.wf.symm y hy]
  have : (g.get y = ⟨f, .aux1⟩ ∨ g.get y = ⟨f, .aux2⟩ ∨ y = ⟨f, .aux1⟩ ∨ y = ⟨f, .aux2⟩) ↔
      (y = ⟨f, .aux1⟩ ∨ y = ⟨f, .aux2⟩ ∨ g.get y = ⟨f, .aux1⟩ ∨ g.get y = ⟨f, .aux2⟩) := by tauto
  simp only [this]

theorem wlabFA_phi (c : Ctx g d dp ty f a) {z : Endpoint} (hz : z.node < g.nodes.length)
    (h1 : z ≠ ⟨f, .prin⟩) (h2 : z ≠ ⟨a, .prin⟩) :
    wlabFA g wlab f a (phiFL g.nodes.length f a z) = extF g wlab f z ++ wlab z := by
  obtain ⟨n, p⟩ := z
  by_cases hnf : n = f
  · subst hnf
    cases p with
    | prin => exact absurd rfl h1
    | aux1 =>
      rw [show (⟨n, .aux1⟩ : Endpoint) = ⟨n, bp false⟩ from rfl, phi_faux, wlabFA_new]; rfl
    | aux2 =>
      rw [show (⟨n, .aux2⟩ : Endpoint) = ⟨n, bp true⟩ from rfl, phi_faux, wlabFA_new]; rfl
  by_cases hna : n = a
  · subst hna
    cases p with
    | prin => exact absurd rfl h2
    | aux1 => rw [phi_l1 c.ne, wlabFA_new]; rfl
    | aux2 => rw [phi_l2 c.ne, wlabFA_new]; rfl
  · rw [phi_out hnf hna, wlabFA_old hz]

theorem f_wlab_symm (c : Ctx g d dp ty f a) (hsymm : ∀ e, g.Active e → wlab (g.get e) = wlab e) :
    ∀ e, (g.stepFanApp f a).Active e →
      wlabFA g wlab f a ((g.stepFanApp f a).get e) = wlabFA g wlab f a e := by
  have key : ∀ y : Endpoint, g.Active y → y ≠ ⟨f, .prin⟩ → y ≠ ⟨a, .prin⟩ →
      wlabFA g wlab f a (phiFL g.nodes.length f a (g.get y)) = extF g wlab f y ++ wlab y := by
    intro y hy h1 h2
    have hgy := c.wf.target_active y hy
    rw [wlabFA_phi c hgy.1, hsymm y hy, extF_symm c hy]
    · intro h; apply h2
      have := c.wf.symm y hy; rw [h, c.pr] at this; exact this.symm
    · intro h; apply h1
      have := c.wf.symm y hy; rw [h, c.pr'] at this; exact this.symm
  intro e he
  by_cases hlt : e.node < g.nodes.length
  · obtain ⟨h1, h2, hk⟩ := c.live hlt (fun h => by
      have := he.2; rw [h] at this; simp [NodeKind.hasPort] at this)
    have hA : g.Active e := ⟨hlt, by rw [← hk]; exact he.2⟩
    rw [c.get_old he hlt, wlabFA_old hlt]
    exact key e hA (fun h => h1 (by rw [h])) (fun h => h2 (by rw [h]))
  · obtain ⟨n, p⟩ := e
    simp only at hlt
    have hj : n < g.nodes.length + 4 := by
      by_contra h'
      have := he.2; dsimp only at this
      rw [c.kind_big (by nomega)] at this; simp [NodeKind.hasPort] at this
    obtain ⟨j, hj4, rfl⟩ : ∃ j, j < 4 ∧ n = g.nodes.length + j :=
      ⟨n - g.nodes.length, by nomega, by nomega⟩
    by_cases hp : p = .prin
    · subst hp
      rw [c.get_new_prin j hj4, wlabFA_new j]
      obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by nomega
      · exact key _ (c.actf _) (by simp [bnd]) (by simp [bnd, c.ne])
      · exact key _ (c.actf _) (by simp [bnd]) (by simp [bnd, c.ne])
      · exact key _ (c.acta _) (by simp [bnd, Ne.symm c.ne]) (by simp [bnd])
      · exact key _ (c.acta _) (by simp [bnd, Ne.symm c.ne]) (by simp [bnd])
    · obtain ⟨j', p', -, hp', hget⟩ := c.get_int ⟨j, hj4⟩ p hp
      dsimp only at hget
      rw [hget, wlabFA_int _ hp', wlabFA_int _ hp]

/-- Every `.lam` node in `g.stepFanApp f a` is an old node (`< g.nodes.length`). -/
theorem lam_lt (c : Ctx g d dp ty f a) {l' : NodeId} (hk : (g.stepFanApp f a).kindOf l' = .lam) :
    l' < g.nodes.length := by
  by_contra hge
  have hj : l' < g.nodes.length + 4 := by
    by_contra h'; rw [c.kind_big (by nomega)] at hk; cases hk
  obtain ⟨j, hj4, rfl⟩ : ∃ j, j < 4 ∧ l' = g.nodes.length + j :=
    ⟨l' - g.nodes.length, by nomega, by nomega⟩
  rw [c.kind_new j hj4] at hk
  split at hk <;> cases hk

theorem f_d1_exact (c : Ctx g d dp ty f a) (hs : EAL1State g K d dp ty color wlab u Done) :
    ∀ l' acc cs cb inFn, (g.stepFanApp f a).kindOf l' = .lam → isDepth1Commute g dp l' = true →
      RBReach (g.stepFanApp f a) (colorFL g color f) (wlabFA g wlab f a) ⟨l', .aux1⟩ acc cs cb inFn →
      (l', cs) ∈ cb := by
  intro l' acc cs cb inFn hk hdp hR
  have hlt := lam_lt c hk
  obtain ⟨e, acc₀, cs₀, cb₀, inFn₀, hrel, hRo⟩ := reach_rev c hs.wlab_symm hR
  obtain ⟨o1, o2, rfl, rfl, rfl, rfl, rfl⟩ := rel_out hrel hlt
  dsimp only at o1 o2
  have hk0 : g.kindOf l' = .lam := (c.kind_old hlt o1 o2).symm.trans hk
  have hdp0 : dp l' = true := by rwa [idc_old hlt] at hdp
  exact hs.d1_exact l' _ _ _ _ hk0 hdp0 hRo

theorem f_d1_conf (c : Ctx g d dp ty f a) (hs : EAL1State g K d dp ty color wlab u Done) :
    ∀ l' acc₀ cs₀ cb₀ inFn₀ x accx csx cbx inFnx acc cb inFn,
      (g.stepFanApp f a).kindOf l' = .lam → isDepth1Commute g dp l' = true →
      RBReach (g.stepFanApp f a) (colorFL g color f) (wlabFA g wlab f a)
        ⟨l', .prin⟩ acc₀ cs₀ cb₀ inFn₀ →
      RBSub (g.stepFanApp f a) (colorFL g color f) (wlabFA g wlab f a)
        ((g.stepFanApp f a).get ⟨l', .aux2⟩) (wlabFA g wlab f a ⟨l', .aux2⟩) cs₀
        ((l', cs₀) :: cb₀) false x accx csx cbx inFnx →
      isDepth1Commute g dp x.node = false →
      RBSub (g.stepFanApp f a) (colorFL g color f) (wlabFA g wlab f a)
        x accx csx cbx inFnx ⟨l', .aux1⟩ acc cs₀ cb inFn → False := by
  intro l' acc₀ cs₀ cb₀ inFn₀ x accx csx cbx inFnx acc cb inFn hk hdp hR h1 hdx h2
  have hlt := lam_lt c hk
  have hxlt := idc_lt hdx
  have hdx0 : dp x.node = false := by rwa [idc_old hxlt] at hdx
  obtain ⟨e₀, a₀, s₀, b₀, i₀, hrel, hRo⟩ := reach_rev c hs.wlab_symm hR
  obtain ⟨o1, o2, rfl, rfl, rfl, rfl, rfl⟩ := rel_out hrel hlt
  dsimp only at o1 o2
  have hk0 : g.kindOf l' = .lam := (c.kind_old hlt o1 o2).symm.trans hk
  have hdp0 : dp l' = true := by rwa [idc_old hlt] at hdp
  have hxA : g.Active ⟨l', .aux2⟩ := c.actK hk0 (Or.inl rfl) _
  have hneg : epPol g d ⟨l', .aux2⟩ = false := by simp [epPol, hk0]
  have hRS : RBReach g color wlab (g.get ⟨l', .aux2⟩) ([] ++ wlab ⟨l', .aux2⟩) cs₀
      ((l', cs₀) :: cb₀) false := RBSub.trans hRo (RBSub.lam_prin .refl hk0 rfl)
  obtain ⟨t₁, a₁, s₁, c₁, i₁, hrel₁, hsub₁⟩ :=
    cross_rel c hxA hneg (Or.inl ⟨o1, o2, rfl⟩) (P := []) (s₀ := g.get ⟨l', .aux2⟩)
      (A₀ := [] ++ wlab ⟨l', .aux2⟩) (cs₀ := cs₀) (cb₀ := (l', cs₀) :: cb₀) (inFn₀ := false) .refl
  simp only [List.nil_append] at hrel₁
  obtain ⟨tx, ax, sx, cx, ix, hrelx, hsubx⟩ :=
    reverse c hs.wlab_symm (RBSub.trans hRS hsub₁) hrel₁ h1
  obtain ⟨x1, x2, rfl, rfl, rfl, rfl, rfl⟩ := rel_out hrelx hxlt
  have hRx := RBSub.trans (RBSub.trans hRS hsub₁) hsubx
  obtain ⟨t₂, a₂, s₂, c₂, i₂, hrel₂, hsub₂⟩ :=
    reverse c hs.wlab_symm hRx (Or.inl ⟨.out x1 x2 hxlt, rfl, rfl, rfl⟩) h2
  obtain ⟨-, -, rfl, rfl, rfl, -, rfl⟩ := rel_out hrel₂ hlt
  exact hs.d1_conf l' _ _ _ _ _ _ _ _ _ _ _ _ hk0 hdp0 hRo (RBSub.trans hsub₁ hsubx) hdx0 hsub₂

/-- Shared conclusion of `d0_balanced_lam` and `d0_balanced_app`: if `cs = (color f, b) :: cs'`
at `⟨a, .aux1⟩`, then taking `app_fn` + `fan_prin_bp b` pops `(color f, b)` in `g`, so `hbal`
rules out `pfx = []`. -/
theorem d0_finish (c : Ctx g d dp ty f a) {s : Endpoint} {A₀ cs₀ cb₀ inFn₀}
    (hbal : ∀ e acc cs cb inFn, RBSub g color wlab s A₀ cs₀ cb₀ inFn₀ e acc cs cb inFn →
      ∃ pfx, cs = pfx ++ cs₀)
    {e' : Endpoint} {acc' cs' cb' inFn'} {e : Endpoint} {acc cs cb inFn}
    (hrel : Rel g.nodes.length f a (color f) e' acc' cs' cb' inFn' e acc cs cb inFn)
    (hpath : RBSub g color wlab s A₀ cs₀ cb₀ inFn₀ e acc cs cb inFn) :
    ∃ pfx, cs' = pfx ++ cs₀ := by
  have pop : ∀ b, cs = (color f, b) :: cs' → e = ⟨a, .aux1⟩ → ∃ pfx, cs' = pfx ++ cs₀ := by
    intro b hcs he
    obtain ⟨pfx, hp⟩ := hbal _ _ _ _ _ hpath
    rw [hcs] at hp
    cases pfx with
    | nil =>
      exfalso
      rw [List.nil_append] at hp
      rw [he, hcs] at hpath
      have hs1 := RBSub.app_fn hpath c.ha rfl
      dsimp only at hs1; rw [c.pr'] at hs1
      have hs2 := RBSub.fan_prin_bp b hs1 c.hf rfl rfl
      obtain ⟨pfx', hp'⟩ := hbal _ _ _ _ _ hs2
      have h1 := congrArg List.length hp
      have h2 := congrArg List.length hp'
      simp only [List.length_cons, List.length_append] at h1 h2
      omega
    | cons q pfx =>
      rw [List.cons_append, List.cons.injEq] at hp
      exact ⟨pfx, hp.2⟩
  rcases rel_cases hrel with ⟨-, -, -, -, -, rfl, -, -⟩ | ⟨-, -, -, rfl, -, -⟩ |
      ⟨b, -, he, -, hcs, -, -⟩ | ⟨b, -, -, he, hcs, -, -⟩
  · exact hbal _ _ _ _ _ hpath
  · exact hbal _ _ _ _ _ hpath
  · exact pop b hcs he
  · exact pop b hcs he

theorem f_d0_lam (c : Ctx g d dp ty f a) (hs : EAL1State g K d dp ty color wlab u Done) :
    ∀ l' acc₀ cs₀ cb₀ inFn₀ e acc cs cb inFn,
      (g.stepFanApp f a).kindOf l' = .lam → isDepth1Commute g dp l' = false →
      RBReach (g.stepFanApp f a) (colorFL g color f) (wlabFA g wlab f a)
        ⟨l', .prin⟩ acc₀ cs₀ cb₀ inFn₀ →
      RBSub (g.stepFanApp f a) (colorFL g color f) (wlabFA g wlab f a)
        ((g.stepFanApp f a).get ⟨l', .aux2⟩) (wlabFA g wlab f a ⟨l', .aux2⟩) cs₀
        ((l', cs₀) :: cb₀) false e acc cs cb inFn →
      ∃ pfx, cs = pfx ++ cs₀ := by
  intro l' acc₀ cs₀ cb₀ inFn₀ e acc cs cb inFn hk hdp hR hsub
  have hlt := idc_lt hdp
  obtain ⟨e₀, a₀, s₀, b₀, i₀, hrel, hRo⟩ := reach_rev c hs.wlab_symm hR
  obtain ⟨o1, o2, rfl, rfl, rfl, rfl, rfl⟩ := rel_out hrel hlt
  dsimp only at o1 o2
  have hk0 : g.kindOf l' = .lam := (c.kind_old hlt o1 o2).symm.trans hk
  have hdp0 : dp l' = false := by rwa [idc_old hlt] at hdp
  have hxA : g.Active ⟨l', .aux2⟩ := c.actK hk0 (Or.inl rfl) _
  have hneg : epPol g d ⟨l', .aux2⟩ = false := by simp [epPol, hk0]
  have hRS : RBReach g color wlab (g.get ⟨l', .aux2⟩) ([] ++ wlab ⟨l', .aux2⟩) cs₀
      ((l', cs₀) :: cb₀) false := RBSub.trans hRo (RBSub.lam_prin .refl hk0 rfl)
  obtain ⟨t₁, a₁, s₁, c₁, i₁, hrel₁, hsub₁⟩ :=
    cross_rel c hxA hneg (Or.inl ⟨o1, o2, rfl⟩) (P := []) (s₀ := g.get ⟨l', .aux2⟩)
      (A₀ := [] ++ wlab ⟨l', .aux2⟩) (cs₀ := cs₀) (cb₀ := (l', cs₀) :: cb₀) (inFn₀ := false) .refl
  simp only [List.nil_append] at hrel₁
  obtain ⟨t, a', s', cbt, it, hrelt, hsubt⟩ :=
    reverse c hs.wlab_symm (RBSub.trans hRS hsub₁) hrel₁ hsub
  exact d0_finish c
    (fun e acc cs cb inFn h => hs.d0_balanced_lam l' _ _ _ _ e acc cs cb inFn hk0 hdp0 hRo h)
    hrelt (RBSub.trans hsub₁ hsubt)

theorem f_d0_app (c : Ctx g d dp ty f a) (hs : EAL1State g K d dp ty color wlab u Done) :
    ∀ ap acc₀ cs₀ cb₀ inFn₀ e acc cs cb inFn,
      (g.stepFanApp f a).kindOf ap = .app → isDepth1Commute g dp ap = false →
      RBReach (g.stepFanApp f a) (colorFL g color f) (wlabFA g wlab f a)
        ⟨ap, .aux1⟩ acc₀ cs₀ cb₀ inFn₀ →
      RBSub (g.stepFanApp f a) (colorFL g color f) (wlabFA g wlab f a)
        ((g.stepFanApp f a).get ⟨ap, .aux2⟩) (wlabFA g wlab f a ⟨ap, .aux2⟩) cs₀ cb₀ false
        e acc cs cb inFn →
      ∃ pfx, cs = pfx ++ cs₀ := by
  intro ap acc₀ cs₀ cb₀ inFn₀ e acc cs cb inFn hk hdp hR hsub
  have hlt := idc_lt hdp
  obtain ⟨e₀, a₀, s₀, b₀, i₀, hrel, hRo⟩ := reach_rev c hs.wlab_symm hR
  obtain ⟨o1, o2, rfl, rfl, rfl, rfl, rfl⟩ := rel_out hrel hlt
  dsimp only at o1 o2
  have hk0 : g.kindOf ap = .app := (c.kind_old hlt o1 o2).symm.trans hk
  have hdp0 : dp ap = false := by rwa [idc_old hlt] at hdp
  have hxA : g.Active ⟨ap, .aux2⟩ := c.actK hk0 (Or.inr (Or.inl rfl)) _
  have hneg : epPol g d ⟨ap, .aux2⟩ = false := by simp [epPol, hk0]
  have hRS : RBReach g color wlab (g.get ⟨ap, .aux2⟩) ([] ++ wlab ⟨ap, .aux2⟩) cs₀ cb₀ false :=
    RBSub.trans hRo (RBSub.app_arg .refl hk0 rfl)
  obtain ⟨t₁, a₁, s₁, c₁, i₁, hrel₁, hsub₁⟩ :=
    cross_rel c hxA hneg (Or.inl ⟨o1, o2, rfl⟩) (P := []) (s₀ := g.get ⟨ap, .aux2⟩)
      (A₀ := [] ++ wlab ⟨ap, .aux2⟩) (cs₀ := cs₀) (cb₀ := cb₀) (inFn₀ := false) .refl
  simp only [List.nil_append] at hrel₁
  obtain ⟨t, a', s', cbt, it, hrelt, hsubt⟩ :=
    reverse c hs.wlab_symm (RBSub.trans hRS hsub₁) hrel₁ hsub
  exact d0_finish c
    (fun e acc cs cb inFn h => hs.d0_balanced_app ap _ _ _ _ e acc cs cb inFn hk0 hdp0 hRo h)
    hrelt (RBSub.trans hsub₁ hsubt)

theorem f_io (c : Ctx g d dp ty f a) (hs : EAL1State g K d dp ty color wlab u Done) :
    ∀ l' col, (g.stepFanApp f a).kindOf l' = .lam → isDepth1Commute g dp l' = false → col < K →
      (∀ e acc cs cb inFn,
        RBReach (g.stepFanApp f a) (colorFL g color f) (wlabFA g wlab f a) e acc cs cb inFn →
        (g.stepFanApp f a).kindOf e.node = .fan → (e.port = .aux1 ∨ e.port = .aux2) →
        colorFL g color f e.node = col → l' ∈ cb.map Prod.fst) ∨
      (∀ acc cs cb inFn csLam pfx,
        RBReach (g.stepFanApp f a) (colorFL g color f) (wlabFA g wlab f a)
          ⟨l', .aux1⟩ acc cs cb inFn →
        lookupCBinder l' cs cb = some csLam →
        cs = pfx ++ csLam → col ∉ pfx.map Prod.fst) := by
  intro l' col hk hdp hcol
  have hlt := idc_lt hdp
  obtain ⟨o1, o2, hk'⟩ := c.live hlt (by rw [hk]; decide)
  have hk0 := hk'.symm.trans hk
  have hdp0 : dp l' = false := by rwa [idc_old hlt] at hdp
  rcases hs.inside_or_outside l' col hk0 hdp0 hcol with hA | hB
  · left
    intro e acc cs cb inFn hR hke hport hce
    obtain ⟨eo, ao, so, cbo, io, hrel, hRo⟩ := reach_rev c hs.wlab_symm hR
    rcases rel_cases hrel with ⟨hlt', h1, h2, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, -⟩ |
        ⟨b, rfl, -⟩ | ⟨b, rfl, -, rfl, rfl, rfl, -⟩
    · exact hA _ _ _ _ _ hRo ((c.kind_old hlt' h1 h2).symm.trans hke) hport
        (by rwa [colorFL_old hlt'] at hce)
    · rcases hport with h | h <;> cases h
    · dsimp only at hke; rw [c.kind_N] at hke; cases hke
    · have hc : color f = col := by rw [← hce]; dsimp only; rw [colorFL_new]
      obtain ⟨e₁, acc₁, cs₁, cb₁, inFn₁, hR₁, hk₁, hp₁, hc₁, hsub⟩ :=
        RBReach.cs_mem_pushed hRo (color f, b) (by simp)
      have hmem1 : l' ∈ cb₁.map Prod.fst := hA _ _ _ _ _ hR₁ hk₁ hp₁ (hc₁.trans hc)
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hmem1
      exact List.mem_map.mpr ⟨q, hsub q hq, rfl⟩
  · right
    intro acc cs cb inFn csLam pfx hR hlook hcs
    obtain ⟨eo, ao, so, cbo, io, hrel, hRo⟩ := reach_rev c hs.wlab_symm hR
    obtain ⟨-, -, rfl, rfl, rfl, rfl, rfl⟩ := rel_out hrel hlt
    exact hB _ _ _ _ _ _ hRo hlook hcs

theorem f_fn_lam (c : Ctx g d dp ty f a) (hs : EAL1State g K d dp ty color wlab u Done) :
    ∀ l₁ l₂ acc cs₁ cb₁ cs₂ cb₂,
      (g.stepFanApp f a).kindOf l₁ = .lam → (g.stepFanApp f a).kindOf l₂ = .lam →
      RBReach (g.stepFanApp f a) (colorFL g color f) (wlabFA g wlab f a)
        ⟨l₁, .prin⟩ acc cs₁ cb₁ true →
      RBReach (g.stepFanApp f a) (colorFL g color f) (wlabFA g wlab f a)
        ⟨l₂, .prin⟩ acc cs₂ cb₂ true →
      l₁ = l₂ := by
  intro l₁ l₂ acc cs₁ cb₁ cs₂ cb₂ hk1 hk2 hR1 hR2
  have hlt1 := lam_lt c hk1
  have hlt2 := lam_lt c hk2
  obtain ⟨_, _, _, _, _, hrel1, hRo1⟩ := reach_rev c hs.wlab_symm hR1
  obtain ⟨o11, o12, rfl, rfl, rfl, rfl, rfl⟩ := rel_out hrel1 hlt1
  obtain ⟨_, _, _, _, _, hrel2, hRo2⟩ := reach_rev c hs.wlab_symm hR2
  obtain ⟨o21, o22, rfl, rfl, rfl, rfl, rfl⟩ := rel_out hrel2 hlt2
  exact hs.fn_lam_unique _ _ _ _ _ _ _
    ((c.kind_old hlt1 o11 o12).symm.trans hk1)
    ((c.kind_old hlt2 o21 o22).symm.trans hk2) hRo1 hRo2

theorem f_fn_fan (c : Ctx g d dp ty f a) (hs : EAL1State g K d dp ty color wlab u Done) :
    ∀ f' acc cs₁ cb₁ cs₂ cb₂,
      (g.stepFanApp f a).kindOf f' = .fan → fanDirCommute g d f' = true →
      RBReach (g.stepFanApp f a) (colorFL g color f) (wlabFA g wlab f a)
        ⟨f', .aux1⟩ acc cs₁ cb₁ true →
      RBReach (g.stepFanApp f a) (colorFL g color f) (wlabFA g wlab f a)
        ⟨f', .aux2⟩ acc cs₂ cb₂ true →
      False := by
  intro f' acc cs₁ cb₁ cs₂ cb₂ hk hd hR1 hR2
  obtain ⟨eo, ao, so, cbo, io, hrel, hRo⟩ := reach_rev c hs.wlab_symm hR1
  rcases rel_cases hrel with ⟨hlt, h1, h2, rfl, rfl, rfl, -, rfl⟩ | ⟨he, -⟩ |
      ⟨b, he, -⟩ | ⟨b, -, -, -, -, -, hin⟩
  · dsimp only at hlt h1 h2
    obtain ⟨eo2, ao2, so2, cbo2, io2, hrel2, hRo2⟩ := reach_rev c hs.wlab_symm hR2
    obtain ⟨-, -, rfl, rfl, rfl, -, rfl⟩ := rel_out hrel2 hlt
    exact hs.fn_fan_disjoint f' _ _ _ _ _ ((c.kind_old hlt h1 h2).symm.trans hk)
      (by rwa [fdc_old hlt] at hd) hRo hRo2
  · simp at he
  · simp only [Endpoint.mk.injEq, and_true] at he; rw [he, c.kind_N] at hk; cases hk
  · cases hin

theorem f_cofan (c : Ctx g d dp ty f a) (hs : EAL1State g K d dp ty color wlab u Done) :
    ∀ dv acc₁ cs₁ cb₁ inFn₁ suf₁ t₁ cs₁' acc₂ cs₂ cb₂ inFn₂ suf₂ t₂ cs₂',
      (g.stepFanApp f a).kindOf dv = .fan → fanDirCommute g d dv = false →
      RBReach (g.stepFanApp f a) (colorFL g color f) (wlabFA g wlab f a)
        ⟨dv, .prin⟩ acc₁ ((colorFL g color f dv, false) :: cs₁) cb₁ inFn₁ →
      FanWalk (g.stepFanApp f a) (colorFL g color f) (wlabFA g wlab f a)
        ((g.stepFanApp f a).get ⟨dv, .aux1⟩) cs₁ t₁ suf₁ cs₁' →
      RBReach (g.stepFanApp f a) (colorFL g color f) (wlabFA g wlab f a)
        ⟨dv, .prin⟩ acc₂ ((colorFL g color f dv, true) :: cs₂) cb₂ inFn₂ →
      FanWalk (g.stepFanApp f a) (colorFL g color f) (wlabFA g wlab f a)
        ((g.stepFanApp f a).get ⟨dv, .aux2⟩) cs₂ t₂ suf₂ cs₂' →
      wlabFA g wlab f a ⟨dv, .aux1⟩ ++ suf₁ = wlabFA g wlab f a ⟨dv, .aux2⟩ ++ suf₂ →
      t₁ ≠ t₂ ∧ ¬ (isLamOrFanPlus (g.stepFanApp f a) (fanDirCommute g d) t₁ ∧
        isLamOrFanPlus (g.stepFanApp f a) (fanDirCommute g d) t₂) := by
  intro dv acc₁ cs₁ cb₁ inFn₁ suf₁ t₁ cs₁' acc₂ cs₂ cb₂ inFn₂ suf₂ t₂ cs₂' hk hd hR1 hw1 hR2 hw2 heq
  by_cases hlt : dv < g.nodes.length
  · obtain ⟨h1, h2, hk'⟩ := c.live hlt (by rw [hk]; decide)
    have hk0 := hk'.symm.trans hk
    have hd0 : d dv = false := by rwa [fdc_old hlt] at hd
    rw [colorFL_old hlt] at hR1 hR2
    have side : ∀ (b : Bool) {acc cs cb inFn t suf cs'},
        RBReach g color wlab ⟨dv, .prin⟩ acc ((color dv, b) :: cs) cb inFn →
        FanWalk (g.stepFanApp f a) (colorFL g color f) (wlabFA g wlab f a)
          ((g.stepFanApp f a).get ⟨dv, bp b⟩) cs t suf cs' →
        ∃ tq sufo cso, FanWalk g color wlab (g.get ⟨dv, bp b⟩) cs tq sufo cso ∧
          wlab ⟨dv, bp b⟩ ++ sufo = wlabFA g wlab f a ⟨dv, bp b⟩ ++ suf ∧
          WRel g.nodes.length f a (color f) t cs' tq cso := by
      intro b acc cs cb inFn t suf cs' hRo hw
      have hxA : g.Active ⟨dv, bp b⟩ := c.actK hk0 (Or.inr (Or.inr rfl)) _
      have hneg : epPol g d ⟨dv, bp b⟩ = false := by cases b <;> simp [epPol, hk0, hd0, bp]
      have hS : RBReach g color wlab (g.get ⟨dv, bp b⟩) (acc ++ wlab ⟨dv, bp b⟩) cs cb inFn := by
        cases b
        · exact RBSub.fan_prin_false hRo hk0 rfl rfl
        · exact RBSub.fan_prin_true hRo hk0 rfl rfl
      obtain ⟨hlab, hwr⟩ := cross c wlab hxA hneg (Or.inl ⟨h1, h2, rfl⟩) cs
      obtain ⟨tq, sufo, cso, hwk, hsuf, hwr2⟩ := fw_rev c hwr hS hw
      exact ⟨tq, sufo, cso, hwk, by rw [hlab, hsuf], hwr2⟩
    obtain ⟨eo1, ao1, so1, cbo1, io1, hrel1, hRo1⟩ := reach_rev c hs.wlab_symm hR1
    obtain ⟨-, -, rfl, rfl, rfl, -, rfl⟩ := rel_out hrel1 hlt
    obtain ⟨eo2, ao2, so2, cbo2, io2, hrel2, hRo2⟩ := reach_rev c hs.wlab_symm hR2
    obtain ⟨-, -, rfl, rfl, rfl, -, rfl⟩ := rel_out hrel2 hlt
    obtain ⟨tq1, sufo1, cso1, hwk1, hl1, hwr1⟩ := side false hRo1 hw1
    obtain ⟨tq2, sufo2, cso2, hwk2, hl2, hwr2⟩ := side true hRo2 hw2
    have heq' : wlab ⟨dv, .aux1⟩ ++ sufo1 = wlab ⟨dv, .aux2⟩ ++ sufo2 :=
      hl1.trans (heq.trans hl2.symm)
    obtain ⟨hne, hnot⟩ := hs.cofan_disjoint dv _ _ _ _ _ tq1 cso1 _ _ _ _ _ tq2 cso2 hk0 hd0
      hRo1 hwk1 hRo2 hwk2 heq'
    refine ⟨fun ht => hne ?_, fun ⟨l1, l2⟩ => hnot ⟨wrel_lfp c hwr1 l1, wrel_lfp c hwr2 l2⟩⟩
    subst ht
    rw [wrel_oldE hwr1, wrel_oldE hwr2]
  · have hj : dv < g.nodes.length + 4 := by
      by_contra h'; rw [c.kind_big (by nomega)] at hk; cases hk
    obtain ⟨j, hj4, rfl⟩ : ∃ j, j < 4 ∧ dv = g.nodes.length + j :=
      ⟨dv - g.nodes.length, by nomega, by nomega⟩
    obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by nomega
    · rw [c.kind_new 0 (by decide)] at hk; simp at hk
    · rw [c.kind_new 1 (by decide)] at hk; simp at hk
    · have g1 : (g.stepFanApp f a).get ⟨g.nodes.length + 2, .aux1⟩ =
          ⟨g.nodes.length + bn false, .aux1⟩ := c.get_dr false
      have g2 : (g.stepFanApp f a).get ⟨g.nodes.length + 2, .aux2⟩ =
          ⟨g.nodes.length + bn true, .aux1⟩ := c.get_dr true
      rw [g1] at hw1
      rw [g2] at hw2
      have e1 := fanwalk_app hw1 (c.kind_N false)
      have e2 := fanwalk_app hw2 (c.kind_N true)
      subst e1 e2
      refine ⟨by simp, fun ⟨l1, _⟩ => ?_⟩
      rcases l1 with ⟨hk1, _⟩ | ⟨hk1, _⟩
      · dsimp only at hk1; rw [c.kind_N false] at hk1; cases hk1
      · dsimp only at hk1; rw [c.kind_N false] at hk1; cases hk1
    · rw [fdc_db] at hd; cases hd

theorem f_fan_zero (c : Ctx g d dp ty f a) (hs : EAL1State g K d dp ty color wlab u Done) :
    ∀ f' p₁ p₂ acc cs cb inFn cs',
      (g.stepFanApp f a).kindOf f' = .fan → fanDirCommute g d f' = true →
      p₁ ≠ .prin → p₂ ≠ .prin → p₁ ≠ p₂ →
      RBReach (g.stepFanApp f a) (colorFL g color f) (wlabFA g wlab f a) ⟨f', p₁⟩ acc cs cb inFn →
      FanWalk (g.stepFanApp f a) (colorFL g color f) (wlabFA g wlab f a)
        ⟨f', p₁⟩ cs ⟨f', p₂⟩ [] cs' → False := by
  intro f' p₁ p₂ acc cs cb inFn cs' hk hd hp1 hp2 hne hR hw
  by_cases hlt : f' < g.nodes.length
  · obtain ⟨eo, ao, so, cbo, io, hrel, hRo⟩ := reach_rev c hs.wlab_symm hR
    obtain ⟨o1, o2, rfl, rfl, rfl, -, rfl⟩ := rel_out hrel hlt
    obtain ⟨tq, sufo, cso, hwk, hlab, hwr⟩ := fw_rev c (.out o1 o2 hlt) hRo hw
    have h1 : tq = ⟨f', p₂⟩ := by rw [wrel_oldE hwr]; simp [oldE, hlt]
    subst h1
    exact hs.fan_no_zero_cycle f' p₁ p₂ _ _ _ _ _ ((c.kind_old hlt o1 o2).symm.trans hk)
      (by rwa [fdc_old hlt] at hd) hp1 hp2 hne hRo (hlab ▸ hwk)
  · have hj : f' < g.nodes.length + 4 := by
      by_contra h'; rw [c.kind_big (by nomega)] at hk; cases hk
    obtain ⟨j, hj4, rfl⟩ : ∃ j, j < 4 ∧ f' = g.nodes.length + j :=
      ⟨f' - g.nodes.length, by nomega, by nomega⟩
    obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by nomega
    · rw [c.kind_new 0 (by decide)] at hk; simp at hk
    · rw [c.kind_new 1 (by decide)] at hk; simp at hk
    · rw [fdc_dv] at hd; cases hd
    · have hne_ep : (⟨g.nodes.length + 3, p₁⟩ : Endpoint) ≠ ⟨g.nodes.length + 3, p₂⟩ :=
        fun h => hne (congrArg Endpoint.port h)
      have htar_app : ∀ {p : Port}, p ≠ .prin →
          (g.stepFanApp f a).kindOf ((g.stepFanApp f a).get ⟨g.nodes.length + 3, p⟩).node = .app := by
        intro p hp
        cases p with
        | prin => exact absurd rfl hp
        | aux1 =>
          have h := c.get_int' ⟨3, by decide⟩ .aux1 (by decide) ⟨0, by decide⟩ .aux2 rfl
          rw [h]; exact c.kind_N false
        | aux2 =>
          have h := c.get_int' ⟨3, by decide⟩ .aux2 (by decide) ⟨1, by decide⟩ .aux2 rfl
          rw [h]; exact c.kind_N true
      have hnot_from_fan : ∀ {e : Endpoint} {q : Port},
          (g.stepFanApp f a).kindOf e.node = .fan →
          (g.stepFanApp f a).get ⟨e.node, q⟩ ≠ ⟨g.nodes.length + 3, p₂⟩ := by
        intro e q hke hget
        have heA : (g.stepFanApp f a).Active ⟨e.node, q⟩ :=
          ⟨c.wf'.active_of_kindOf_ne_dead (by rw [hke]; decide), by rw [hke]; cases q <;> rfl⟩
        have hsym := c.wf'.symm ⟨e.node, q⟩ heA
        rw [hget] at hsym
        have hka := htar_app hp2
        rw [hsym] at hka
        dsimp only at hka; rw [hke] at hka; cases hka
      generalize ht : (⟨g.nodes.length + 3, p₂⟩ : Endpoint) = t at hw
      generalize hsuf : ([] : Label) = suf at hw
      cases hw with
      | nil => exact hne_ep ht.symm
      | aux1 _ hke _ _ => exact hnot_from_fan hke ht.symm
      | aux2 _ hke _ _ => exact hnot_from_fan hke ht.symm
      | prin_false _ hke _ _ => exact hnot_from_fan hke ht.symm
      | prin_true _ hke _ _ => exact hnot_from_fan hke ht.symm

end Fields

end FA

/-! ## Main theorem: `EAL1State` is preserved by `stepFanApp` -/

/-- `Δ`-`@` commutation preserves the complete ghost invariant, with the same readback term `u`.
The typing ghost becomes `tyFanApp g ty S T` for the types `S → T` of the copied `@`. -/
theorem EAL1State.stepFanApp {g : Net} {K : Nat} {d dp : NodeId → Bool}
    {ty : Endpoint → PortType} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {u : LTerm} {Done : List Label}
    (hs : EAL1State g K d dp ty color wlab u Done)
    {f a : NodeId} (hact : g.isActivePair f a = true)
    (hf : g.kindOf f = .fan) (ha : g.kindOf a = .app) :
    ∃ ty', EAL1State (g.stepFanApp f a) K (fanDirCommute g d) (isDepth1Commute g dp) ty'
      (FL.colorFL g color f) (FA.wlabFA g wlab f a) u Done := by
  have hne : f ≠ a := by
    unfold Net.isActivePair at hact; simp only [Bool.and_eq_true, bne_iff_ne] at hact
    exact hact.1.1.1
  have hpr : g.get ⟨f, .prin⟩ = ⟨a, .prin⟩ := by
    unfold Net.isActivePair at hact; simp only [Bool.and_eq_true, beq_iff_eq] at hact
    exact hact.1.1.2
  have hdf : d f = false := by
    have hlt : f < g.nodes.length := hs.wf.active_of_kindOf_ne_dead (by rw [hf]; decide)
    have h1 := hs.pol ⟨f, .prin⟩ ⟨hlt, by simp [hf, NodeKind.hasPort]⟩
    rw [hpr] at h1; simp only [epPol, hf, ha] at h1
    cases hd : d f <;> simp [hd] at h1; rfl
  have c : FA.Ctx g d dp ty f a := ⟨hs.wf, hs.pol, hs.typed, hf, ha, hne, hpr, hdf⟩
  obtain ⟨S, T, hty⟩ := EAL1Typed.stepFanApp hs.wf hs.typed hact hf ha hdf
  exact ⟨tyFanApp g ty S T,
    { wf := c.wf'
      pol := PolNet.stepFanApp hs.wf hs.pol hact hf ha
      typed := hty
      color_lt := FA.f_color_lt c hs
      wlab_symm := FA.f_wlab_symm c hs.wlab_symm
      readback := FA.readback_root c hs
      wellLabeled := hs.wellLabeled
      d1_exact := FA.f_d1_exact c hs
      d1_conf := FA.f_d1_conf c hs
      d0_balanced_lam := FA.f_d0_lam c hs
      d0_balanced_app := FA.f_d0_app c hs
      inside_or_outside := FA.f_io c hs
      fn_lam_unique := FA.f_fn_lam c hs
      fn_fan_disjoint := FA.f_fn_fan c hs
      cofan_disjoint := FA.f_cofan c hs
      fan_no_zero_cycle := FA.f_fan_zero c hs }⟩

end EAL1
end LambdaEval
