import LambdaEval.Proofs.EAL1.SimAppLam

/-!
# Needed-Redex Walk Depth Bound, Classification, and Leftmost-Outermost Fan Measure

Proves the termination and complexity bridge connecting `EAL1State` to `Net.reduceNeeded`:

1. **`liveCount`:** exact live-node count of a `Net`, satisfying:
   - `liveCount g ≤ g.size`
   - `stepAppLam` / `stepFanFan`: `liveCount g' + 2 = liveCount g` and `g'.size = g.size`
   - `stepFanLam` / `stepFanApp`: `liveCount g' = liveCount g + 2` and `g'.size = g.size + 4`
2. **`LoFanHead` / `LoFanSum` (`Ψ`):** sum of fan-stack depths `cs.length` over all term nodes
   on the leftmost-outermost prefix of `u` (matching `LTerm.loSize`), satisfying:
   - existence & uniqueness with `Ψ ≤ K * u.loSize`
   - `stepFanFan`: `Ψ' = Ψ`
   - `stepFanLam f l` (when `f` lies on the LO-prefix): `Ψ' < Ψ`
   - `stepFanApp f a` (when `a` lies on the LO-prefix): `Ψ' < Ψ`
3. **`EAL1State.findRedex_exists`:** every `EAL1State` has a `FindRedexDepth` derivation of
   depth `d ≤ (2 * K + 1) * u.loSize`, classifying the result `res` into either:
   - `none` with `u.headRedexLabel = none`, or
   - `some (uNode, vNode)` being one of the 4 needed active pairs (`@-λ`, `@-Δ-`, `Δ+-λ`, `Δ+-Δ-`)
     with exact `headRedexLabel` / `RBReach` / `OnLo` witnesses.
-/

namespace LambdaEval
namespace EAL1

open Net

local macro "nomega" : tactic => `(tactic| ((try simp only [NodeId] at *); omega))

/-! ## Section 1: Live-Node Count (`liveCount`) -/

/-- Number of live (`kindOf ≠ .dead`) nodes with index `< n`. -/
def liveCountUpTo (g : Net) : Nat → Nat
  | 0 => 0
  | n + 1 => liveCountUpTo g n + if g.kindOf n ≠ .dead then 1 else 0

/-- Total number of live (`kindOf ≠ .dead`) nodes in `g`. -/
def liveCount (g : Net) : Nat := liveCountUpTo g g.nodes.length

theorem liveCountUpTo_le (g : Net) : ∀ n, liveCountUpTo g n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    simp only [liveCountUpTo]
    have := liveCountUpTo_le g n
    split <;> omega

theorem liveCount_le_size (g : Net) : liveCount g ≤ g.size :=
  liveCountUpTo_le g g.nodes.length

private theorem liveCountUpTo_kill2 {g g' : Net} {u v : NodeId}
    (hne : u ≠ v) (hku : g.kindOf u ≠ .dead) (hkv : g.kindOf v ≠ .dead)
    (hkind : ∀ i, i < g.nodes.length →
      g'.kindOf i = if i = u ∨ i = v then .dead else g.kindOf i) :
    ∀ n, n ≤ g.nodes.length →
      liveCountUpTo g' n + (if u < n then 1 else 0) + (if v < n then 1 else 0) =
        liveCountUpTo g n
  | 0, _ => by simp [liveCountUpTo]
  | n + 1, hn => by
    have ih := liveCountUpTo_kill2 hne hku hkv hkind n (by omega)
    have hkn := hkind n (by omega)
    simp only [liveCountUpTo]
    by_cases hnu : n = u
    · subst hnu
      have hlt_u : n < n + 1 := Nat.lt_succ_self n
      have hnlt_u : ¬ n < n := Nat.lt_irrefl n
      have hv_iff : (v < n + 1) ↔ (v < n) := by
        have hne' : n ≠ v := hne
        nomega
      rw [hkn]; simp only [true_or, ↓reduceIte, ne_eq, not_true_eq_false, hlt_u,
        hku, not_false_eq_true, hv_iff]
      simp only [hnlt_u, ↓reduceIte] at ih
      nomega
    · by_cases hnv : n = v
      · subst hnv
        have hlt_v : n < n + 1 := Nat.lt_succ_self n
        have hnlt_v : ¬ n < n := Nat.lt_irrefl n
        have hu_iff : (u < n + 1) ↔ (u < n) := by nomega
        rw [hkn]; simp only [or_true, ↓reduceIte, ne_eq, not_true_eq_false, hlt_v,
          hkv, not_false_eq_true, hu_iff]
        simp only [hnlt_v, ↓reduceIte] at ih
        nomega
      · have hu_iff : (u < n + 1) ↔ (u < n) := by nomega
        have hv_iff : (v < n + 1) ↔ (v < n) := by nomega
        rw [hkn]; simp only [hnu, hnv, or_self, ↓reduceIte, hu_iff, hv_iff]
        nomega

theorem Net.AnnihSpec.liveCount_add_two {g g' : Net} {u v : NodeId}
    (sp : AnnihSpec g g' u v) (hne : u ≠ v)
    (hu : u < g.nodes.length) (hv : v < g.nodes.length)
    (hku : g.kindOf u ≠ .dead) (hkv : g.kindOf v ≠ .dead) :
    liveCount g' + 2 = liveCount g := by
  unfold liveCount
  rw [sp.len_eq]
  have h := liveCountUpTo_kill2 hne hku hkv (fun i _ => sp.kind_eq i) g.nodes.length (Nat.le_refl _)
  simp only [hu, hv, ↓reduceIte] at h
  omega

theorem Net.RelabelSpec.liveCount_add_two {g g' : Net} {u v : NodeId}
    (sp : RelabelSpec g g' u v) (hk4 : sp.k = 4) (hne : u ≠ v)
    (hu : u < g.nodes.length) (hv : v < g.nodes.length)
    (hku : g.kindOf u ≠ .dead) (hkv : g.kindOf v ≠ .dead) :
    liveCount g' = liveCount g + 2 := by
  unfold liveCount
  rw [sp.len_eq, hk4]
  have h0 : liveCountUpTo g' g.nodes.length + 2 = liveCountUpTo g g.nodes.length := by
    have h := liveCountUpTo_kill2 hne hku hkv sp.kind_old g.nodes.length (Nat.le_refl _)
    simp only [hu, hv, ↓reduceIte] at h
    omega
  have hnew : ∀ j : Nat, (hj : j < 4) → g'.kindOf (g.nodes.length + j) ≠ .dead := by
    intro j hj
    have hj' : j < sp.k := hk4 ▸ hj
    rw [sp.kind_new ⟨j, hj'⟩]
    exact sp.newKind_ne_dead ⟨j, hj'⟩
  have h1 := hnew 0 (by decide)
  have h2 := hnew 1 (by decide)
  have h3 := hnew 2 (by decide)
  have h4 := hnew 3 (by decide)
  simp only [Nat.add_zero] at h1
  simp only [liveCountUpTo, h1, h2, h3, h4, ne_eq, not_false_eq_true, ↓reduceIte]
  omega

theorem liveCount_stepAppLam {g : Net} (hWF : g.WellFormed) {a l : NodeId}
    (hne : a ≠ l) (ha : g.kindOf a = .app) (hl : g.kindOf l = .lam)
    (hpr : g.get ⟨a, .prin⟩ = ⟨l, .prin⟩) :
    liveCount (g.stepAppLam a l) + 2 = liveCount g ∧ (g.stepAppLam a l).size = g.size := by
  let sp := annihilate2_spec hWF hne (Or.inr (Or.inl ha)) (Or.inl hl) hpr
    (p1 := ⟨a, .aux1⟩) (p2 := ⟨a, .aux2⟩) (q1 := ⟨l, .aux2⟩) (q2 := ⟨l, .aux1⟩)
    (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
  have hka : g.kindOf a ≠ .dead := by rw [ha]; decide
  have hkl : g.kindOf l ≠ .dead := by rw [hl]; decide
  exact ⟨sp.liveCount_add_two hne (hWF.active_of_kindOf_ne_dead hka)
    (hWF.active_of_kindOf_ne_dead hkl) hka hkl, sp.len_eq⟩

theorem liveCount_stepFanFan {g : Net} (hWF : g.WellFormed) {f₁ f₂ : NodeId}
    (hne : f₁ ≠ f₂) (hf₁ : g.kindOf f₁ = .fan) (hf₂ : g.kindOf f₂ = .fan)
    (hpr : g.get ⟨f₁, .prin⟩ = ⟨f₂, .prin⟩) :
    liveCount (g.stepFanFan f₁ f₂) + 2 = liveCount g ∧ (g.stepFanFan f₁ f₂).size = g.size := by
  let sp := annihilate2_spec hWF hne (Or.inr (Or.inr hf₁)) (Or.inr (Or.inr hf₂)) hpr
    (p1 := ⟨f₁, .aux1⟩) (p2 := ⟨f₁, .aux2⟩) (q1 := ⟨f₂, .aux1⟩) (q2 := ⟨f₂, .aux2⟩)
    (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
  have hk1 : g.kindOf f₁ ≠ .dead := by rw [hf₁]; decide
  have hk2 : g.kindOf f₂ ≠ .dead := by rw [hf₂]; decide
  exact ⟨sp.liveCount_add_two hne (hWF.active_of_kindOf_ne_dead hk1)
    (hWF.active_of_kindOf_ne_dead hk2) hk1 hk2, sp.len_eq⟩

theorem liveCount_stepFanLam {g : Net} (hWF : g.WellFormed) {f l : NodeId}
    (hne : f ≠ l) (hf : g.kindOf f = .fan) (hl : g.kindOf l = .lam)
    (hpr : g.get ⟨f, .prin⟩ = ⟨l, .prin⟩) :
    liveCount (g.stepFanLam f l) = liveCount g + 2 ∧ (g.stepFanLam f l).size = g.size + 4 := by
  let sp := stepCommute_spec hWF hne hf hl (Or.inl rfl) hpr
  have hkf : g.kindOf f ≠ .dead := by rw [hf]; decide
  have hkl : g.kindOf l ≠ .dead := by rw [hl]; decide
  exact ⟨sp.liveCount_add_two rfl hne (hWF.active_of_kindOf_ne_dead hkf)
    (hWF.active_of_kindOf_ne_dead hkl) hkf hkl, sp.len_eq⟩

theorem liveCount_stepFanApp {g : Net} (hWF : g.WellFormed) {f a : NodeId}
    (hne : f ≠ a) (hf : g.kindOf f = .fan) (ha : g.kindOf a = .app)
    (hpr : g.get ⟨f, .prin⟩ = ⟨a, .prin⟩) :
    liveCount (g.stepFanApp f a) = liveCount g + 2 ∧ (g.stepFanApp f a).size = g.size + 4 := by
  let sp := stepCommute_spec hWF hne hf ha (Or.inr rfl) hpr
  have hkf : g.kindOf f ≠ .dead := by rw [hf]; decide
  have hka : g.kindOf a ≠ .dead := by rw [ha]; decide
  exact ⟨sp.liveCount_add_two rfl hne (hWF.active_of_kindOf_ne_dead hkf)
    (hWF.active_of_kindOf_ne_dead hka) hkf hka, sp.len_eq⟩

/-! ## Section 2: Helper Lemmas on `RBReach` and `FindRedexDepth` -/

/-- Every reachable fan-color stack has duplicate-free colors. -/
theorem RBReach.cs_nodup {g : Net} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {e acc cs cb inFn} (h : RBReach g color wlab e acc cs cb inFn) :
    (cs.map Prod.fst).Nodup := by
  induction h with
  | refl => exact List.nodup_nil
  | lam_prin _ _ _ ih => exact ih
  | app_fn _ _ _ ih => exact ih
  | app_arg _ _ _ ih => exact ih
  | fan_aux1 _ _ _ hn ih => exact List.nodup_cons.mpr ⟨hn, ih⟩
  | fan_aux2 _ _ _ hn ih => exact List.nodup_cons.mpr ⟨hn, ih⟩
  | fan_prin_false _ _ _ _ ih => exact (List.nodup_cons.mp ih).2
  | fan_prin_true _ _ _ _ ih => exact (List.nodup_cons.mp ih).2

/-- Monotonicity of `FindRedexDepth` in the depth index. -/
theorem Net.FindRedexDepth.mono {g : Net} {d₁ d₂ lams e bs res}
    (hle : d₁ ≤ d₂) (h : FindRedexDepth g d₁ lams e bs res) :
    FindRedexDepth g d₂ lams e bs res := by
  induction h generalizing d₂ with
  | lam_prin hk hp _ ih =>
    obtain ⟨k, rfl⟩ : ∃ k, d₂ = k + 1 := ⟨d₂ - 1, by omega⟩
    exact .lam_prin hk hp (ih (by omega))
  | lam_var hk hp hm =>
    obtain ⟨k, rfl⟩ : ∃ k, d₂ = k + 1 := ⟨d₂ - 1, by omega⟩
    exact .lam_var hk hp hm
  | app_active hk hp hpr hact =>
    obtain ⟨k, rfl⟩ : ∃ k, d₂ = k + 1 := ⟨d₂ - 1, by omega⟩
    exact .app_active hk hp hpr hact
  | app_fn_some hk hp hna _ ih =>
    obtain ⟨k, rfl⟩ : ∃ k, d₂ = k + 1 := ⟨d₂ - 1, by omega⟩
    exact .app_fn_some hk hp hna (ih (by omega))
  | app_fn_none hk hp hna _ _ ih1 ih2 =>
    obtain ⟨k, rfl⟩ : ∃ k, d₂ = k + 1 := ⟨d₂ - 1, by omega⟩
    exact .app_fn_none hk hp hna (ih1 (by omega)) (ih2 (by omega))
  | fan_aux1_active hk hp hpr hact =>
    obtain ⟨k, rfl⟩ : ∃ k, d₂ = k + 1 := ⟨d₂ - 1, by omega⟩
    exact .fan_aux1_active hk hp hpr hact
  | fan_aux1_step hk hp hna _ ih =>
    obtain ⟨k, rfl⟩ : ∃ k, d₂ = k + 1 := ⟨d₂ - 1, by omega⟩
    exact .fan_aux1_step hk hp hna (ih (by omega))
  | fan_aux2_active hk hp hpr hact =>
    obtain ⟨k, rfl⟩ : ∃ k, d₂ = k + 1 := ⟨d₂ - 1, by omega⟩
    exact .fan_aux2_active hk hp hpr hact
  | fan_aux2_step hk hp hna _ ih =>
    obtain ⟨k, rfl⟩ : ∃ k, d₂ = k + 1 := ⟨d₂ - 1, by omega⟩
    exact .fan_aux2_step hk hp hna (ih (by omega))
  | fan_prin_false hk hp _ ih =>
    obtain ⟨k, rfl⟩ : ∃ k, d₂ = k + 1 := ⟨d₂ - 1, by omega⟩
    exact .fan_prin_false hk hp (ih (by omega))
  | fan_prin_true hk hp _ ih =>
    obtain ⟨k, rfl⟩ : ∃ k, d₂ = k + 1 := ⟨d₂ - 1, by omega⟩
    exact .fan_prin_true hk hp (ih (by omega))

/-! ## Section 3: Leftmost-Outermost Fan Depth Sum (`LoFanHead`, `LoFanSum`) and `OnLo` -/

/-- Fan-stack depth at the head `λ` reached from `e` through fans (without entering its body). -/
inductive LoFanHead (g : Net) (color : NodeId → Nat) :
    Endpoint → List (Nat × Bool) → Nat → Prop where
  | lam_prin {e cs} :
      g.kindOf e.node = .lam → e.port = .prin →
      LoFanHead g color e cs cs.length
  | fan_aux1 {e cs n} :
      g.kindOf e.node = .fan → e.port = .aux1 →
      color e.node ∉ cs.map Prod.fst →
      LoFanHead g color (g.get ⟨e.node, .prin⟩) ((color e.node, false) :: cs) n →
      LoFanHead g color e cs n
  | fan_aux2 {e cs n} :
      g.kindOf e.node = .fan → e.port = .aux2 →
      color e.node ∉ cs.map Prod.fst →
      LoFanHead g color (g.get ⟨e.node, .prin⟩) ((color e.node, true) :: cs) n →
      LoFanHead g color e cs n
  | fan_prin_false {e c cs n} :
      g.kindOf e.node = .fan → e.port = .prin →
      color e.node = c →
      LoFanHead g color (g.get ⟨e.node, .aux1⟩) cs n →
      LoFanHead g color e ((c, false) :: cs) n
  | fan_prin_true {e c cs n} :
      g.kindOf e.node = .fan → e.port = .prin →
      color e.node = c →
      LoFanHead g color (g.get ⟨e.node, .aux2⟩) cs n →
      LoFanHead g color e ((c, true) :: cs) n

/-- Sum of fan-stack depths `cs.length` over all term nodes on the leftmost-outermost prefix
of `t`, matching `LTerm.loSize`. -/
inductive LoFanSum (g : Net) (color : NodeId → Nat) :
    Endpoint → List (Nat × Bool) → LTerm → Nat → Prop where
  | lam_prin {e cs l b n} :
      g.kindOf e.node = .lam → e.port = .prin →
      LoFanSum g color (g.get ⟨e.node, .aux2⟩) cs b n →
      LoFanSum g color e cs (.lam l b) (cs.length + n)
  | lam_var {e cs l idx} :
      g.kindOf e.node = .lam → e.port = .aux1 →
      LoFanSum g color e cs (.var l idx) cs.length
  | app_redex {e cs l β b a nh} :
      g.kindOf e.node = .app → e.port = .aux1 →
      LoFanHead g color (g.get ⟨e.node, .prin⟩) cs nh →
      LoFanSum g color e cs (.app l (.lam β b) a) (cs.length + nh)
  | app_fn_some {e cs l f a β nf} :
      g.kindOf e.node = .app → e.port = .aux1 →
      f.isLam = false →
      f.headRedexLabel = some β →
      LoFanSum g color (g.get ⟨e.node, .prin⟩) cs f nf →
      LoFanSum g color e cs (.app l f a) (cs.length + nf)
  | app_fn_none {e cs l f a nf na} :
      g.kindOf e.node = .app → e.port = .aux1 →
      f.isLam = false →
      f.headRedexLabel = none →
      LoFanSum g color (g.get ⟨e.node, .prin⟩) cs f nf →
      LoFanSum g color (g.get ⟨e.node, .aux2⟩) cs a na →
      LoFanSum g color e cs (.app l f a) (cs.length + nf + na)
  | fan_aux1 {e cs t n} :
      g.kindOf e.node = .fan → e.port = .aux1 →
      color e.node ∉ cs.map Prod.fst →
      LoFanSum g color (g.get ⟨e.node, .prin⟩) ((color e.node, false) :: cs) t n →
      LoFanSum g color e cs t n
  | fan_aux2 {e cs t n} :
      g.kindOf e.node = .fan → e.port = .aux2 →
      color e.node ∉ cs.map Prod.fst →
      LoFanSum g color (g.get ⟨e.node, .prin⟩) ((color e.node, true) :: cs) t n →
      LoFanSum g color e cs t n
  | fan_prin_false {e c cs t n} :
      g.kindOf e.node = .fan → e.port = .prin →
      color e.node = c →
      LoFanSum g color (g.get ⟨e.node, .aux1⟩) cs t n →
      LoFanSum g color e ((c, false) :: cs) t n
  | fan_prin_true {e c cs t n} :
      g.kindOf e.node = .fan → e.port = .prin →
      color e.node = c →
      LoFanSum g color (g.get ⟨e.node, .aux2⟩) cs t n →
      LoFanSum g color e ((c, true) :: cs) t n

/-- Witness that node `nd` is visited along `LoFanHead` from `(e, cs)`. -/
inductive OnLoHead (g : Net) (color : NodeId → Nat) (nd : NodeId) :
    Endpoint → List (Nat × Bool) → Prop where
  | here {e cs} : e.node = nd → OnLoHead g color nd e cs
  | fan_aux1 {e cs} :
      g.kindOf e.node = .fan → e.port = .aux1 →
      color e.node ∉ cs.map Prod.fst →
      OnLoHead g color nd (g.get ⟨e.node, .prin⟩) ((color e.node, false) :: cs) →
      OnLoHead g color nd e cs
  | fan_aux2 {e cs} :
      g.kindOf e.node = .fan → e.port = .aux2 →
      color e.node ∉ cs.map Prod.fst →
      OnLoHead g color nd (g.get ⟨e.node, .prin⟩) ((color e.node, true) :: cs) →
      OnLoHead g color nd e cs
  | fan_prin_false {e c cs} :
      g.kindOf e.node = .fan → e.port = .prin →
      color e.node = c →
      OnLoHead g color nd (g.get ⟨e.node, .aux1⟩) cs →
      OnLoHead g color nd e ((c, false) :: cs)
  | fan_prin_true {e c cs} :
      g.kindOf e.node = .fan → e.port = .prin →
      color e.node = c →
      OnLoHead g color nd (g.get ⟨e.node, .aux2⟩) cs →
      OnLoHead g color nd e ((c, true) :: cs)

/-- Witness that node `nd` is visited along `LoFanSum` from `(e, cs, t)`. -/
inductive OnLo (g : Net) (color : NodeId → Nat) (nd : NodeId) :
    Endpoint → List (Nat × Bool) → LTerm → Prop where
  | here {e cs t} : e.node = nd → OnLo g color nd e cs t
  | lam_prin {e cs l b} :
      g.kindOf e.node = .lam → e.port = .prin →
      OnLo g color nd (g.get ⟨e.node, .aux2⟩) cs b →
      OnLo g color nd e cs (.lam l b)
  | app_redex {e cs l β b a} :
      g.kindOf e.node = .app → e.port = .aux1 →
      OnLoHead g color nd (g.get ⟨e.node, .prin⟩) cs →
      OnLo g color nd e cs (.app l (.lam β b) a)
  | app_fn_some {e cs l f a β} :
      g.kindOf e.node = .app → e.port = .aux1 →
      f.isLam = false → f.headRedexLabel = some β →
      OnLo g color nd (g.get ⟨e.node, .prin⟩) cs f →
      OnLo g color nd e cs (.app l f a)
  | app_fn_none_fn {e cs l f a} :
      g.kindOf e.node = .app → e.port = .aux1 →
      f.isLam = false → f.headRedexLabel = none →
      OnLo g color nd (g.get ⟨e.node, .prin⟩) cs f →
      OnLo g color nd e cs (.app l f a)
  | app_fn_none_arg {e cs l f a} :
      g.kindOf e.node = .app → e.port = .aux1 →
      f.isLam = false → f.headRedexLabel = none →
      OnLo g color nd (g.get ⟨e.node, .aux2⟩) cs a →
      OnLo g color nd e cs (.app l f a)
  | fan_aux1 {e cs t} :
      g.kindOf e.node = .fan → e.port = .aux1 →
      color e.node ∉ cs.map Prod.fst →
      OnLo g color nd (g.get ⟨e.node, .prin⟩) ((color e.node, false) :: cs) t →
      OnLo g color nd e cs t
  | fan_aux2 {e cs t} :
      g.kindOf e.node = .fan → e.port = .aux2 →
      color e.node ∉ cs.map Prod.fst →
      OnLo g color nd (g.get ⟨e.node, .prin⟩) ((color e.node, true) :: cs) t →
      OnLo g color nd e cs t
  | fan_prin_false {e c cs t} :
      g.kindOf e.node = .fan → e.port = .prin →
      color e.node = c →
      OnLo g color nd (g.get ⟨e.node, .aux1⟩) cs t →
      OnLo g color nd e ((c, false) :: cs) t
  | fan_prin_true {e c cs t} :
      g.kindOf e.node = .fan → e.port = .prin →
      color e.node = c →
      OnLo g color nd (g.get ⟨e.node, .aux2⟩) cs t →
      OnLo g color nd e ((c, true) :: cs) t

theorem LoFanHead.fan_aux_bp {g : Net} {color : NodeId → Nat} {e cs n} (b : Bool)
    (hk : g.kindOf e.node = .fan) (hp : e.port = FF.bp b) (hn : color e.node ∉ cs.map Prod.fst)
    (h : LoFanHead g color (g.get ⟨e.node, .prin⟩) ((color e.node, b) :: cs) n) :
    LoFanHead g color e cs n := by
  cases b
  · exact .fan_aux1 hk hp hn h
  · exact .fan_aux2 hk hp hn h

theorem LoFanHead.fan_prin_bp {g : Net} {color : NodeId → Nat} {e c cs n} (b : Bool)
    (hk : g.kindOf e.node = .fan) (hp : e.port = .prin) (hc : color e.node = c)
    (h : LoFanHead g color (g.get ⟨e.node, FF.bp b⟩) cs n) :
    LoFanHead g color e ((c, b) :: cs) n := by
  cases b
  · exact .fan_prin_false hk hp hc h
  · exact .fan_prin_true hk hp hc h

theorem LoFanSum.fan_aux_bp {g : Net} {color : NodeId → Nat} {e cs t n} (b : Bool)
    (hk : g.kindOf e.node = .fan) (hp : e.port = FF.bp b) (hn : color e.node ∉ cs.map Prod.fst)
    (h : LoFanSum g color (g.get ⟨e.node, .prin⟩) ((color e.node, b) :: cs) t n) :
    LoFanSum g color e cs t n := by
  cases b
  · exact .fan_aux1 hk hp hn h
  · exact .fan_aux2 hk hp hn h

theorem LoFanSum.fan_prin_bp {g : Net} {color : NodeId → Nat} {e c cs t n} (b : Bool)
    (hk : g.kindOf e.node = .fan) (hp : e.port = .prin) (hc : color e.node = c)
    (h : LoFanSum g color (g.get ⟨e.node, FF.bp b⟩) cs t n) :
    LoFanSum g color e ((c, b) :: cs) t n := by
  cases b
  · exact .fan_prin_false hk hp hc h
  · exact .fan_prin_true hk hp hc h

theorem LoFanHead.det {g : Net} {color : NodeId → Nat} {e cs n₁ n₂}
    (h₁ : LoFanHead g color e cs n₁) (h₂ : LoFanHead g color e cs n₂) : n₁ = n₂ := by
  induction h₁ generalizing n₂ with
  | lam_prin hk hp => cases h₂ <;> simp_all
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

theorem LoFanSum.det {g : Net} {color : NodeId → Nat} {e cs t n₁ n₂}
    (h₁ : LoFanSum g color e cs t n₁) (h₂ : LoFanSum g color e cs t n₂) : n₁ = n₂ := by
  induction h₁ generalizing n₂ with
  | lam_prin hk hp _ ih =>
    cases h₂ with
    | lam_prin _ _ h2' => rw [ih h2']
    | _ => simp_all
  | lam_var hk hp =>
    cases h₂ with
    | lam_var _ _ => rfl
    | _ => simp_all
  | app_redex hk hp hh =>
    cases h₂ with
    | app_redex _ _ hh2 => rw [hh.det hh2]
    | app_fn_some _ _ hnl _ _ => simp [LTerm.isLam] at hnl
    | app_fn_none _ _ hnl _ _ _ => simp [LTerm.isLam] at hnl
    | _ => simp_all
  | app_fn_some hk hp hnl hhr _ ih =>
    cases h₂ with
    | app_redex _ _ _ => simp [LTerm.isLam] at hnl
    | app_fn_some _ _ _ _ hf2 => rw [ih hf2]
    | app_fn_none _ _ _ hhr2 _ _ => rw [hhr] at hhr2; cases hhr2
    | _ => simp_all
  | app_fn_none hk hp hnl hhr _ _ ihf iha =>
    cases h₂ with
    | app_redex _ _ _ => simp [LTerm.isLam] at hnl
    | app_fn_some _ _ _ hhr2 _ => rw [hhr] at hhr2; cases hhr2
    | app_fn_none _ _ _ _ hf2 ha2 => rw [ihf hf2, iha ha2]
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

/-- No `.app` node is ever visited along a `LoFanHead` walk. -/
theorem LoFanHead.not_onLoHead_of_app {g : Net} {color : NodeId → Nat} {e cs n a}
    (ha : g.kindOf a = .app) (hh : LoFanHead g color e cs n) (ho : OnLoHead g color a e cs) :
    False := by
  induction hh with
  | lam_prin hk hp =>
    cases ho with
    | here heq => rw [heq, ha] at hk; cases hk
    | _ => simp_all
  | fan_aux1 hk hp _ _ ih =>
    cases ho with
    | here heq => rw [heq, ha] at hk; cases hk
    | fan_aux1 _ _ _ ho' => exact ih ho'
    | _ => simp_all
  | fan_aux2 hk hp _ _ ih =>
    cases ho with
    | here heq => rw [heq, ha] at hk; cases hk
    | fan_aux2 _ _ _ ho' => exact ih ho'
    | _ => simp_all
  | fan_prin_false hk hp _ _ ih =>
    cases ho with
    | here heq => rw [heq, ha] at hk; cases hk
    | fan_prin_false _ _ _ ho' => exact ih ho'
    | _ => simp_all
  | fan_prin_true hk hp _ _ ih =>
    cases ho with
    | here heq => rw [heq, ha] at hk; cases hk
    | fan_prin_true _ _ _ ho' => exact ih ho'
    | _ => simp_all

/-- Existence and upper bound `≤ K` for `LoFanHead` on any `.lam` readback. -/
theorem LReadbackIn.exists_loFanHead {g : Net} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {K : Nat} (hcol : ∀ f, g.kindOf f = .fan → color f < K) :
    ∀ {e acc cs bs t β b},
      (cs.map Prod.fst).Nodup →
      (∀ c ∈ cs.map Prod.fst, c < K) →
      LReadbackIn g color wlab e acc cs bs t →
      t = .lam β b →
      ∃ n, LoFanHead g color e cs n ∧ n ≤ K := by
  intro e acc cs bs t β b hnd hcs hrb ht
  induction hrb with
  | @lam_prin e acc cs binders body hk hp _ _ =>
    have hle : cs.length ≤ K := by simpa using nodup_lt_length_le hnd hcs
    exact ⟨cs.length, .lam_prin hk hp, hle⟩
  | lam_var _ _ _ => cases ht
  | app _ _ _ _ _ _ => cases ht
  | @fan_aux1 e acc cs binders u hk hp hnot _ ih =>
    have hnd' : (((color e.node, false) :: cs).map Prod.fst).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
    have hcs' : ∀ c ∈ ((color e.node, false) :: cs).map Prod.fst, c < K := by
      intro c hc; rcases List.mem_cons.mp hc with rfl | hc'; exact hcol _ hk; exact hcs c hc'
    obtain ⟨n, hh, hle⟩ := ih hnd' hcs' ht
    exact ⟨n, .fan_aux1 hk hp hnot hh, hle⟩
  | @fan_aux2 e acc cs binders u hk hp hnot _ ih =>
    have hnd' : (((color e.node, true) :: cs).map Prod.fst).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
    have hcs' : ∀ c ∈ ((color e.node, true) :: cs).map Prod.fst, c < K := by
      intro c hc; rcases List.mem_cons.mp hc with rfl | hc'; exact hcol _ hk; exact hcs c hc'
    obtain ⟨n, hh, hle⟩ := ih hnd' hcs' ht
    exact ⟨n, .fan_aux2 hk hp hnot hh, hle⟩
  | @fan_prin_false e acc c cs binders u hk hp hc _ ih =>
    have hnd' : (cs.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
    have hcs' : ∀ c' ∈ cs.map Prod.fst, c' < K := fun c' hc' => hcs c' (List.mem_cons_of_mem c hc')
    obtain ⟨n, hh, hle⟩ := ih hnd' hcs' ht
    exact ⟨n, .fan_prin_false hk hp hc hh, hle⟩
  | @fan_prin_true e acc c cs binders u hk hp hc _ ih =>
    have hnd' : (cs.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
    have hcs' : ∀ c' ∈ cs.map Prod.fst, c' < K := fun c' hc' => hcs c' (List.mem_cons_of_mem c hc')
    obtain ⟨n, hh, hle⟩ := ih hnd' hcs' ht
    exact ⟨n, .fan_prin_true hk hp hc hh, hle⟩

/-- Existence and upper bound `Ψ ≤ K * t.loSize` for `LoFanSum` on any `LReadbackIn`. -/
theorem LReadbackIn.exists_loFanSum {g : Net} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {K : Nat} (hcol : ∀ f, g.kindOf f = .fan → color f < K) :
    ∀ {e acc cs bs t},
      (cs.map Prod.fst).Nodup →
      (∀ c ∈ cs.map Prod.fst, c < K) →
      LReadbackIn g color wlab e acc cs bs t →
      ∃ n, LoFanSum g color e cs t n ∧ n ≤ K * t.loSize := by
  intro e acc cs bs t hnd hcs hrb
  induction hrb with
  | @lam_prin e acc cs binders b hk hp _ ih =>
    have hle : cs.length ≤ K := by simpa using nodup_lt_length_le hnd hcs
    obtain ⟨nb, hsb, hnb⟩ := ih hnd hcs
    refine ⟨cs.length + nb, .lam_prin hk hp hsb, ?_⟩
    simp only [LTerm.loSize, Nat.mul_add, Nat.mul_one]; omega
  | @lam_var e acc cs binders idx hk hp _ =>
    have hle : cs.length ≤ K := by simpa using nodup_lt_length_le hnd hcs
    refine ⟨cs.length, .lam_var hk hp, ?_⟩
    simp only [LTerm.loSize, Nat.mul_one]; exact hle
  | @app e acc cs binders f a hk hp hrf hra ihf iha =>
    have hle : cs.length ≤ K := by simpa using nodup_lt_length_le hnd hcs
    cases hf : f with
    | lam β b =>
      subst hf
      obtain ⟨nh, hh, hnh⟩ := hrf.exists_loFanHead hcol hnd hcs rfl
      refine ⟨cs.length + nh, .app_redex hk hp hh, ?_⟩
      simp only [LTerm.loSize]; omega
    | var lf idx =>
      subst hf
      obtain ⟨nf, hsf, hnf⟩ := ihf hnd hcs
      obtain ⟨na, hsa, hna⟩ := iha hnd hcs
      refine ⟨cs.length + nf + na, .app_fn_none hk hp rfl rfl hsf hsa, ?_⟩
      simp only [LTerm.loSize, LTerm.headRedexLabel, Nat.mul_add, Nat.mul_one] at hnf ⊢
      omega
    | app lf f₁ f₂ =>
      subst hf
      cases hhr : (LTerm.app lf f₁ f₂).headRedexLabel with
      | some β =>
        obtain ⟨nf, hsf, hnf⟩ := ihf hnd hcs
        refine ⟨cs.length + nf, .app_fn_some hk hp rfl hhr hsf, ?_⟩
        simp only [LTerm.loSize, hhr, Nat.mul_add, Nat.mul_one]; omega
      | none =>
        obtain ⟨nf, hsf, hnf⟩ := ihf hnd hcs
        obtain ⟨na, hsa, hna⟩ := iha hnd hcs
        refine ⟨cs.length + nf + na, .app_fn_none hk hp rfl hhr hsf hsa, ?_⟩
        simp only [LTerm.loSize, hhr, Nat.mul_add, Nat.mul_one]; omega
  | @fan_aux1 e acc cs binders u hk hp hnot _ ih =>
    have hnd' : (((color e.node, false) :: cs).map Prod.fst).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
    have hcs' : ∀ c ∈ ((color e.node, false) :: cs).map Prod.fst, c < K := by
      intro c hc; rcases List.mem_cons.mp hc with rfl | hc'; exact hcol _ hk; exact hcs c hc'
    obtain ⟨n, hs, hle⟩ := ih hnd' hcs'
    exact ⟨n, .fan_aux1 hk hp hnot hs, hle⟩
  | @fan_aux2 e acc cs binders u hk hp hnot _ ih =>
    have hnd' : (((color e.node, true) :: cs).map Prod.fst).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
    have hcs' : ∀ c ∈ ((color e.node, true) :: cs).map Prod.fst, c < K := by
      intro c hc; rcases List.mem_cons.mp hc with rfl | hc'; exact hcol _ hk; exact hcs c hc'
    obtain ⟨n, hs, hle⟩ := ih hnd' hcs'
    exact ⟨n, .fan_aux2 hk hp hnot hs, hle⟩
  | @fan_prin_false e acc c cs binders u hk hp hc _ ih =>
    have hnd' : (cs.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
    have hcs' : ∀ c' ∈ cs.map Prod.fst, c' < K := fun c' hc' => hcs c' (List.mem_cons_of_mem c hc')
    obtain ⟨n, hs, hle⟩ := ih hnd' hcs'
    exact ⟨n, .fan_prin_false hk hp hc hs, hle⟩
  | @fan_prin_true e acc c cs binders u hk hp hc _ ih =>
    have hnd' : (cs.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
    have hcs' : ∀ c' ∈ cs.map Prod.fst, c' < K := fun c' hc' => hcs c' (List.mem_cons_of_mem c hc')
    obtain ⟨n, hs, hle⟩ := ih hnd' hcs'
    exact ⟨n, .fan_prin_true hk hp hc hs, hle⟩

/-- Every `EAL1State` has a unique root `LoFanSum` `Ψ ≤ K * u.loSize`. -/
theorem EAL1State.exists_loFanSum {g : Net} {K : Nat} {d dp : NodeId → Bool}
    {ty : Endpoint → PortType} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {u : LTerm} {Done : List Label}
    (hs : EAL1State g K d dp ty color wlab u Done) :
    ∃ Ψ, LoFanSum g color (g.get ⟨0, .prin⟩) [] u Ψ ∧ Ψ ≤ K * u.loSize :=
  hs.readback.exists_loFanSum hs.color_lt List.nodup_nil (fun _ h => by cases h)

/-! ## Section 4: `LoFanSum` Transport Under `stepFanFan`, `stepFanLam`, `stepFanApp` -/

/-! ### 4.1 `stepFanFan`: exact invariance (`Ψ' = Ψ`) -/

section LoFF

private def FF_HeadMot (g : Net) (d : NodeId → Bool) (color : NodeId → Nat) (f₁ f₂ : NodeId)
    (e : Endpoint) (cs : List (Nat × Bool)) (n : Nat) : Prop :=
  g.Active e → epPol g d e = true →
    (e.node ≠ f₁ → e.node ≠ f₂ → LoFanHead (g.stepFanFan f₁ f₂) color e cs n) ∧
    (∀ b, e = ⟨f₁, FF.bp b⟩ →
      LoFanHead (g.stepFanFan f₁ f₂) color (FF.fol g f₁ f₂ 1 ⟨f₂, FF.bp b⟩) cs n) ∧
    (∀ col b cs', e = ⟨f₂, .prin⟩ → cs = (col, b) :: cs' →
      LoFanHead (g.stepFanFan f₁ f₂) color (FF.fol g f₁ f₂ 1 ⟨f₂, FF.bp b⟩) cs' n)

private theorem FF_head_depart {g : Net} {d : NodeId → Bool} {f₁ f₂ : NodeId}
    (c : FF.Ctx g d f₁ f₂) {color : NodeId → Nat} {x : Endpoint}
    (hx : g.Active x) (h1 : x.node ≠ f₁) (h2 : x.node ≠ f₂) (hneg : epPol g d x = false)
    {cs n} (hm : FF_HeadMot g d color f₁ f₂ (g.get x) cs n) :
    LoFanHead (g.stepFanFan f₁ f₂) color ((g.stepFanFan f₁ f₂).get x) cs n := by
  have hx' : (g.stepFanFan f₁ f₂).Active x := c.active'.mpr ⟨h1, h2, hx⟩
  rw [c.get' hx']
  obtain ⟨m1, m2, _⟩ := hm (c.wf.target_active x hx) (c.pol_target hx hneg)
  cases hq : FF.Q f₁ f₂ (g.get x)
  · rw [(FF.fol_FL_of_ext (wlab := fun _ => []) (n := 1) hq).1]
    obtain ⟨o1, o2⟩ := c.target_outside hx h1 h2 hq
    exact m1 o1 o2
  · obtain ⟨b, hb⟩ := c.quad_pos hq (c.pol_target hx hneg)
    rw [(FF.fol_FL_of_p (wlab := fun _ => []) c.ne hb).1]
    exact m2 b hb

private theorem FF_head_noLoop {g : Net} {d : NodeId → Bool} {f₁ f₂ : NodeId}
    (c : FF.Ctx g d f₁ f₂) {color : NodeId → Nat} {e cs n}
    (h : LoFanHead g color e cs n) :
    (∀ b, e = ⟨f₁, FF.bp b⟩ → FF.Loop g f₁ f₂ b → False) ∧
    (∀ col b cs', e = ⟨f₂, .prin⟩ → cs = (col, b) :: cs' → FF.Loop g f₁ f₂ b → False) := by
  induction h with
  | @lam_prin e cs hk hp =>
    exact ⟨fun _ he _ => (by have := congrArg Endpoint.node he; simp only at this; rw [this, c.hf₁] at hk; cases hk),
           fun _ _ _ he _ _ => (by have := congrArg Endpoint.node he; simp only at this; rw [this, c.hf₂] at hk; cases hk)⟩
  | @fan_aux1 e cs _ hk hp _ _ ih =>
    refine ⟨fun b he hl => ?_, fun _ _ _ he _ _ => by subst he; cases hp⟩
    subst he
    have hb : b = false := by cases b <;> simp_all [FF.bp]
    subst hb; dsimp only at ih; rw [c.pr] at ih
    exact ih.2 (color f₁) false cs rfl rfl hl
  | @fan_aux2 e cs _ hk hp _ _ ih =>
    refine ⟨fun b he hl => ?_, fun _ _ _ he _ _ => by subst he; cases hp⟩
    subst he
    have hb : b = true := by cases b <;> simp_all [FF.bp]
    subst hb; dsimp only at ih; rw [c.pr] at ih
    exact ih.2 (color f₁) true cs rfl rfl hl
  | @fan_prin_false e col cs _ hk hp _ _ ih =>
    refine ⟨fun b he _ => by subst he; cases b <;> simp [FF.bp] at hp, fun col' b cs' he hcs hl => ?_⟩
    subst he
    simp only [List.cons.injEq, Prod.mk.injEq] at hcs
    obtain ⟨⟨_, hb⟩, _⟩ := hcs; subst hb
    obtain ⟨k, hk₀, _⟩ := id hl
    exact ih.1 k (by simpa using hk₀) (FF.Loop.next c hl hk₀)
  | @fan_prin_true e col cs _ hk hp _ _ ih =>
    refine ⟨fun b he _ => by subst he; cases b <;> simp [FF.bp] at hp, fun col' b cs' he hcs hl => ?_⟩
    subst he
    simp only [List.cons.injEq, Prod.mk.injEq] at hcs
    obtain ⟨⟨_, hb⟩, _⟩ := hcs; subst hb
    obtain ⟨k, hk₀, _⟩ := id hl
    exact ih.1 k (by simpa using hk₀) (FF.Loop.next c hl hk₀)

private theorem FF_head_forward {g : Net} {d : NodeId → Bool} {f₁ f₂ : NodeId}
    (c : FF.Ctx g d f₁ f₂) {color : NodeId → Nat} {e cs n}
    (h : LoFanHead g color e cs n) : FF_HeadMot g d color f₁ f₂ e cs n := by
  induction h with
  | @lam_prin e cs hk hp =>
    intro _ _
    have hn1 : e.node ≠ f₁ := fun h => by rw [h, c.hf₁] at hk; cases hk
    have hn2 : e.node ≠ f₂ := fun h => by rw [h, c.hf₂] at hk; cases hk
    exact ⟨fun _ _ => .lam_prin ((c.kind' hn1 hn2).trans hk) hp,
      fun _ he => absurd (congrArg Endpoint.node he) hn1,
      fun _ _ _ he _ => absurd (congrArg Endpoint.node he) hn2⟩
  | @fan_aux1 e cs n hk hp hnot _ ih =>
    intro hA hP
    have hde : d e.node = true := by simpa [epPol, hk, hp] using hP
    refine ⟨fun h1 h2 => ?_, fun b he => ?_, fun _ _ _ he _ => ?_⟩
    · refine .fan_aux1 ((c.kind' h1 h2).trans hk) hp hnot ?_
      have hxA : g.Active ⟨e.node, .prin⟩ := ⟨hA.1, by simp [hk, NodeKind.hasPort]⟩
      exact FF_head_depart c hxA h1 h2 (by simp [epPol, hk, hde]) ih
    · subst he
      have hb : b = false := by cases b <;> simp_all [FF.bp]
      subst hb; dsimp only at ih; rw [c.pr] at ih
      exact (ih (c.act₂ .prin) c.pol_prin₂).2.2 (color f₁) false cs rfl rfl
    · subst he; cases hp
  | @fan_aux2 e cs n hk hp hnot _ ih =>
    intro hA hP
    have hde : d e.node = true := by simpa [epPol, hk, hp] using hP
    refine ⟨fun h1 h2 => ?_, fun b he => ?_, fun _ _ _ he _ => ?_⟩
    · refine .fan_aux2 ((c.kind' h1 h2).trans hk) hp hnot ?_
      have hxA : g.Active ⟨e.node, .prin⟩ := ⟨hA.1, by simp [hk, NodeKind.hasPort]⟩
      exact FF_head_depart c hxA h1 h2 (by simp [epPol, hk, hde]) ih
    · subst he
      have hb : b = true := by cases b <;> simp_all [FF.bp]
      subst hb; dsimp only at ih; rw [c.pr] at ih
      exact (ih (c.act₂ .prin) c.pol_prin₂).2.2 (color f₁) true cs rfl rfl
    · subst he; cases hp
  | @fan_prin_false e col cs n hk hp hc hrec ih =>
    intro hA hP
    have hde : d e.node = false := by simpa [epPol, hk, hp] using hP
    refine ⟨fun h1 h2 => ?_, fun b he => (by subst he; cases b <;> simp [FF.bp] at hp),
      fun col' b cs' he hcs => ?_⟩
    · refine .fan_prin_false ((c.kind' h1 h2).trans hk) hp hc ?_
      have hxA : g.Active ⟨e.node, .aux1⟩ := ⟨hA.1, by simp [hk, NodeKind.hasPort]⟩
      exact FF_head_depart c hxA h1 h2 (by simp [epPol, hk, hde]) ih
    · subst he
      simp only [List.cons.injEq, Prod.mk.injEq] at hcs
      obtain ⟨⟨_, rfl⟩, rfl⟩ := hcs
      have hfull := LoFanHead.fan_prin_false hk hp hc hrec
      dsimp only at ih
      have hwA := c.wf.target_active _ (c.act₂ (FF.bp false))
      have hwP := c.pol_target (c.act₂ (FF.bp false)) (c.pol_q false)
      obtain ⟨m1, m2, _⟩ := ih hwA hwP
      cases hq : FF.Q f₁ f₂ (g.get ⟨f₂, FF.bp false⟩)
      · rw [(FF.fol_FL_of_ext (wlab := fun _ => []) (n := 0) hq).1]
        obtain ⟨o1, o2⟩ := c.target_outside_q false hq
        exact m1 o1 o2
      · obtain ⟨k, hk₀⟩ := c.quad_pos hq hwP
        have hq2 : FF.Q f₁ f₂ (g.get ⟨f₂, FF.bp k⟩) = false := by
          cases hq2 : FF.Q f₁ f₂ (g.get ⟨f₂, FF.bp k⟩)
          · rfl
          · exfalso
            obtain ⟨k', hk'⟩ := c.quad_pos hq2 (c.pol_target (c.act₂ (FF.bp k)) (c.pol_q k))
            exact (FF_head_noLoop c hfull).2 col false cs rfl rfl ⟨k, hk₀, k', hk'⟩
        have h1 : FF.fol g f₁ f₂ 1 ⟨f₂, FF.bp false⟩ = g.get ⟨f₂, FF.bp k⟩ := by
          rw [FF.fol_one, hk₀, FF.Q_p, FF.τ_p c.ne]; rfl
        have h2 := m2 k hk₀
        rw [(FF.fol_FL_of_ext (wlab := fun _ => []) (n := 0) hq2).1] at h2
        rw [h1]; exact h2
  | @fan_prin_true e col cs n hk hp hc hrec ih =>
    intro hA hP
    have hde : d e.node = false := by simpa [epPol, hk, hp] using hP
    refine ⟨fun h1 h2 => ?_, fun b he => (by subst he; cases b <;> simp [FF.bp] at hp),
      fun col' b cs' he hcs => ?_⟩
    · refine .fan_prin_true ((c.kind' h1 h2).trans hk) hp hc ?_
      have hxA : g.Active ⟨e.node, .aux2⟩ := ⟨hA.1, by simp [hk, NodeKind.hasPort]⟩
      exact FF_head_depart c hxA h1 h2 (by simp [epPol, hk, hde]) ih
    · subst he
      simp only [List.cons.injEq, Prod.mk.injEq] at hcs
      obtain ⟨⟨_, rfl⟩, rfl⟩ := hcs
      have hfull := LoFanHead.fan_prin_true hk hp hc hrec
      dsimp only at ih
      have hwA := c.wf.target_active _ (c.act₂ (FF.bp true))
      have hwP := c.pol_target (c.act₂ (FF.bp true)) (c.pol_q true)
      obtain ⟨m1, m2, _⟩ := ih hwA hwP
      cases hq : FF.Q f₁ f₂ (g.get ⟨f₂, FF.bp true⟩)
      · rw [(FF.fol_FL_of_ext (wlab := fun _ => []) (n := 0) hq).1]
        obtain ⟨o1, o2⟩ := c.target_outside_q true hq
        exact m1 o1 o2
      · obtain ⟨k, hk₀⟩ := c.quad_pos hq hwP
        have hq2 : FF.Q f₁ f₂ (g.get ⟨f₂, FF.bp k⟩) = false := by
          cases hq2 : FF.Q f₁ f₂ (g.get ⟨f₂, FF.bp k⟩)
          · rfl
          · exfalso
            obtain ⟨k', hk'⟩ := c.quad_pos hq2 (c.pol_target (c.act₂ (FF.bp k)) (c.pol_q k))
            exact (FF_head_noLoop c hfull).2 col true cs rfl rfl ⟨k, hk₀, k', hk'⟩
        have h1 : FF.fol g f₁ f₂ 1 ⟨f₂, FF.bp true⟩ = g.get ⟨f₂, FF.bp k⟩ := by
          rw [FF.fol_one, hk₀, FF.Q_p, FF.τ_p c.ne]; rfl
        have h2 := m2 k hk₀
        rw [(FF.fol_FL_of_ext (wlab := fun _ => []) (n := 0) hq2).1] at h2
        rw [h1]; exact h2

private def FF_SumMot (g : Net) (d : NodeId → Bool) (color : NodeId → Nat) (f₁ f₂ : NodeId)
    (e : Endpoint) (cs : List (Nat × Bool)) (t : LTerm) (n : Nat) : Prop :=
  g.Active e → epPol g d e = true →
    (e.node ≠ f₁ → e.node ≠ f₂ → LoFanSum (g.stepFanFan f₁ f₂) color e cs t n) ∧
    (∀ b, e = ⟨f₁, FF.bp b⟩ →
      LoFanSum (g.stepFanFan f₁ f₂) color (FF.fol g f₁ f₂ 1 ⟨f₂, FF.bp b⟩) cs t n) ∧
    (∀ col b cs', e = ⟨f₂, .prin⟩ → cs = (col, b) :: cs' →
      LoFanSum (g.stepFanFan f₁ f₂) color (FF.fol g f₁ f₂ 1 ⟨f₂, FF.bp b⟩) cs' t n)

private theorem FF_sum_depart {g : Net} {d : NodeId → Bool} {f₁ f₂ : NodeId}
    (c : FF.Ctx g d f₁ f₂) {color : NodeId → Nat} {x : Endpoint}
    (hx : g.Active x) (h1 : x.node ≠ f₁) (h2 : x.node ≠ f₂) (hneg : epPol g d x = false)
    {cs t n} (hm : FF_SumMot g d color f₁ f₂ (g.get x) cs t n) :
    LoFanSum (g.stepFanFan f₁ f₂) color ((g.stepFanFan f₁ f₂).get x) cs t n := by
  have hx' : (g.stepFanFan f₁ f₂).Active x := c.active'.mpr ⟨h1, h2, hx⟩
  rw [c.get' hx']
  obtain ⟨m1, m2, _⟩ := hm (c.wf.target_active x hx) (c.pol_target hx hneg)
  cases hq : FF.Q f₁ f₂ (g.get x)
  · rw [(FF.fol_FL_of_ext (wlab := fun _ => []) (n := 1) hq).1]
    obtain ⟨o1, o2⟩ := c.target_outside hx h1 h2 hq
    exact m1 o1 o2
  · obtain ⟨b, hb⟩ := c.quad_pos hq (c.pol_target hx hneg)
    rw [(FF.fol_FL_of_p (wlab := fun _ => []) c.ne hb).1]
    exact m2 b hb

private theorem FF_sum_noLoop {g : Net} {d : NodeId → Bool} {f₁ f₂ : NodeId}
    (c : FF.Ctx g d f₁ f₂) {color : NodeId → Nat} {e cs t n}
    (h : LoFanSum g color e cs t n) :
    (∀ b, e = ⟨f₁, FF.bp b⟩ → FF.Loop g f₁ f₂ b → False) ∧
    (∀ col b cs', e = ⟨f₂, .prin⟩ → cs = (col, b) :: cs' → FF.Loop g f₁ f₂ b → False) := by
  induction h with
  | @lam_prin e _ _ _ _ hk _ _ _ =>
    exact ⟨fun _ he _ => (by have := congrArg Endpoint.node he; simp only at this; rw [this, c.hf₁] at hk; cases hk),
           fun _ _ _ he _ _ => (by have := congrArg Endpoint.node he; simp only at this; rw [this, c.hf₂] at hk; cases hk)⟩
  | @lam_var e _ _ _ hk _ =>
    exact ⟨fun _ he _ => (by have := congrArg Endpoint.node he; simp only at this; rw [this, c.hf₁] at hk; cases hk),
           fun _ _ _ he _ _ => (by have := congrArg Endpoint.node he; simp only at this; rw [this, c.hf₂] at hk; cases hk)⟩
  | @app_redex e _ _ _ _ _ _ hk _ _ =>
    exact ⟨fun _ he _ => (by have := congrArg Endpoint.node he; simp only at this; rw [this, c.hf₁] at hk; cases hk),
           fun _ _ _ he _ _ => (by have := congrArg Endpoint.node he; simp only at this; rw [this, c.hf₂] at hk; cases hk)⟩
  | @app_fn_some e _ _ _ _ _ _ hk _ _ _ _ _ =>
    exact ⟨fun _ he _ => (by have := congrArg Endpoint.node he; simp only at this; rw [this, c.hf₁] at hk; cases hk),
           fun _ _ _ he _ _ => (by have := congrArg Endpoint.node he; simp only at this; rw [this, c.hf₂] at hk; cases hk)⟩
  | @app_fn_none e _ _ _ _ _ _ hk _ _ _ _ _ _ _ =>
    exact ⟨fun _ he _ => (by have := congrArg Endpoint.node he; simp only at this; rw [this, c.hf₁] at hk; cases hk),
           fun _ _ _ he _ _ => (by have := congrArg Endpoint.node he; simp only at this; rw [this, c.hf₂] at hk; cases hk)⟩
  | @fan_aux1 e cs _ _ hk hp _ _ ih =>
    refine ⟨fun b he hl => ?_, fun _ _ _ he _ _ => by subst he; cases hp⟩
    subst he
    have hb : b = false := by cases b <;> simp_all [FF.bp]
    subst hb; dsimp only at ih; rw [c.pr] at ih
    exact ih.2 (color f₁) false cs rfl rfl hl
  | @fan_aux2 e cs _ _ hk hp _ _ ih =>
    refine ⟨fun b he hl => ?_, fun _ _ _ he _ _ => by subst he; cases hp⟩
    subst he
    have hb : b = true := by cases b <;> simp_all [FF.bp]
    subst hb; dsimp only at ih; rw [c.pr] at ih
    exact ih.2 (color f₁) true cs rfl rfl hl
  | @fan_prin_false e col cs _ _ hk hp _ _ ih =>
    refine ⟨fun b he _ => by subst he; cases b <;> simp [FF.bp] at hp, fun col' b cs' he hcs hl => ?_⟩
    subst he
    simp only [List.cons.injEq, Prod.mk.injEq] at hcs
    obtain ⟨⟨_, hb⟩, _⟩ := hcs; subst hb
    obtain ⟨k, hk₀, _⟩ := id hl
    exact ih.1 k (by simpa using hk₀) (FF.Loop.next c hl hk₀)
  | @fan_prin_true e col cs _ _ hk hp _ _ ih =>
    refine ⟨fun b he _ => by subst he; cases b <;> simp [FF.bp] at hp, fun col' b cs' he hcs hl => ?_⟩
    subst he
    simp only [List.cons.injEq, Prod.mk.injEq] at hcs
    obtain ⟨⟨_, hb⟩, _⟩ := hcs; subst hb
    obtain ⟨k, hk₀, _⟩ := id hl
    exact ih.1 k (by simpa using hk₀) (FF.Loop.next c hl hk₀)

private theorem FF_sum_forward {g : Net} {d : NodeId → Bool} {f₁ f₂ : NodeId}
    (c : FF.Ctx g d f₁ f₂) {color : NodeId → Nat} {e cs t n}
    (h : LoFanSum g color e cs t n) : FF_SumMot g d color f₁ f₂ e cs t n := by
  induction h with
  | @lam_prin e cs l b nb hk hp _ ih =>
    intro hA _
    have hn1 : e.node ≠ f₁ := fun h => by rw [h, c.hf₁] at hk; cases hk
    have hn2 : e.node ≠ f₂ := fun h => by rw [h, c.hf₂] at hk; cases hk
    have hxA : g.Active ⟨e.node, .aux2⟩ := ⟨hA.1, by simp [hk, NodeKind.hasPort]⟩
    refine ⟨fun _ _ => .lam_prin ((c.kind' hn1 hn2).trans hk) hp
      (FF_sum_depart c hxA hn1 hn2 (by simp [epPol, hk]) ih),
      fun _ he => absurd (congrArg Endpoint.node he) hn1,
      fun _ _ _ he _ => absurd (congrArg Endpoint.node he) hn2⟩
  | @lam_var e cs l idx hk hp =>
    intro _ _
    have hn1 : e.node ≠ f₁ := fun h => by rw [h, c.hf₁] at hk; cases hk
    have hn2 : e.node ≠ f₂ := fun h => by rw [h, c.hf₂] at hk; cases hk
    exact ⟨fun _ _ => .lam_var ((c.kind' hn1 hn2).trans hk) hp,
      fun _ he => absurd (congrArg Endpoint.node he) hn1,
      fun _ _ _ he _ => absurd (congrArg Endpoint.node he) hn2⟩
  | @app_redex e cs l β b a nh hk hp hh =>
    intro hA _
    have hn1 : e.node ≠ f₁ := fun h => by rw [h, c.hf₁] at hk; cases hk
    have hn2 : e.node ≠ f₂ := fun h => by rw [h, c.hf₂] at hk; cases hk
    have hxA : g.Active ⟨e.node, .prin⟩ := ⟨hA.1, by simp [hk, NodeKind.hasPort]⟩
    exact ⟨fun _ _ => .app_redex ((c.kind' hn1 hn2).trans hk) hp
      (FF_head_depart c hxA hn1 hn2 (by simp [epPol, hk]) (FF_head_forward c hh)),
      fun _ he => absurd (congrArg Endpoint.node he) hn1,
      fun _ _ _ he _ => absurd (congrArg Endpoint.node he) hn2⟩
  | @app_fn_some e cs l f a β nf hk hp hnl hhr _ ih =>
    intro hA _
    have hn1 : e.node ≠ f₁ := fun h => by rw [h, c.hf₁] at hk; cases hk
    have hn2 : e.node ≠ f₂ := fun h => by rw [h, c.hf₂] at hk; cases hk
    have hxA : g.Active ⟨e.node, .prin⟩ := ⟨hA.1, by simp [hk, NodeKind.hasPort]⟩
    exact ⟨fun _ _ => .app_fn_some ((c.kind' hn1 hn2).trans hk) hp hnl hhr
      (FF_sum_depart c hxA hn1 hn2 (by simp [epPol, hk]) ih),
      fun _ he => absurd (congrArg Endpoint.node he) hn1,
      fun _ _ _ he _ => absurd (congrArg Endpoint.node he) hn2⟩
  | @app_fn_none e cs l f a nf na hk hp hnl hhr _ _ ihf iha =>
    intro hA _
    have hn1 : e.node ≠ f₁ := fun h => by rw [h, c.hf₁] at hk; cases hk
    have hn2 : e.node ≠ f₂ := fun h => by rw [h, c.hf₂] at hk; cases hk
    have hpA : g.Active ⟨e.node, .prin⟩ := ⟨hA.1, by simp [hk, NodeKind.hasPort]⟩
    have haA : g.Active ⟨e.node, .aux2⟩ := ⟨hA.1, by simp [hk, NodeKind.hasPort]⟩
    exact ⟨fun _ _ => .app_fn_none ((c.kind' hn1 hn2).trans hk) hp hnl hhr
      (FF_sum_depart c hpA hn1 hn2 (by simp [epPol, hk]) ihf)
      (FF_sum_depart c haA hn1 hn2 (by simp [epPol, hk]) iha),
      fun _ he => absurd (congrArg Endpoint.node he) hn1,
      fun _ _ _ he _ => absurd (congrArg Endpoint.node he) hn2⟩
  | @fan_aux1 e cs t n hk hp hnot _ ih =>
    intro hA hP
    have hde : d e.node = true := by simpa [epPol, hk, hp] using hP
    refine ⟨fun h1 h2 => ?_, fun b he => ?_, fun _ _ _ he _ => ?_⟩
    · refine .fan_aux1 ((c.kind' h1 h2).trans hk) hp hnot ?_
      have hxA : g.Active ⟨e.node, .prin⟩ := ⟨hA.1, by simp [hk, NodeKind.hasPort]⟩
      exact FF_sum_depart c hxA h1 h2 (by simp [epPol, hk, hde]) ih
    · subst he
      have hb : b = false := by cases b <;> simp_all [FF.bp]
      subst hb; dsimp only at ih; rw [c.pr] at ih
      exact (ih (c.act₂ .prin) c.pol_prin₂).2.2 (color f₁) false cs rfl rfl
    · subst he; cases hp
  | @fan_aux2 e cs t n hk hp hnot _ ih =>
    intro hA hP
    have hde : d e.node = true := by simpa [epPol, hk, hp] using hP
    refine ⟨fun h1 h2 => ?_, fun b he => ?_, fun _ _ _ he _ => ?_⟩
    · refine .fan_aux2 ((c.kind' h1 h2).trans hk) hp hnot ?_
      have hxA : g.Active ⟨e.node, .prin⟩ := ⟨hA.1, by simp [hk, NodeKind.hasPort]⟩
      exact FF_sum_depart c hxA h1 h2 (by simp [epPol, hk, hde]) ih
    · subst he
      have hb : b = true := by cases b <;> simp_all [FF.bp]
      subst hb; dsimp only at ih; rw [c.pr] at ih
      exact (ih (c.act₂ .prin) c.pol_prin₂).2.2 (color f₁) true cs rfl rfl
    · subst he; cases hp
  | @fan_prin_false e col cs t n hk hp hc hrec ih =>
    intro hA hP
    have hde : d e.node = false := by simpa [epPol, hk, hp] using hP
    refine ⟨fun h1 h2 => ?_, fun b he => (by subst he; cases b <;> simp [FF.bp] at hp),
      fun col' b cs' he hcs => ?_⟩
    · refine .fan_prin_false ((c.kind' h1 h2).trans hk) hp hc ?_
      have hxA : g.Active ⟨e.node, .aux1⟩ := ⟨hA.1, by simp [hk, NodeKind.hasPort]⟩
      exact FF_sum_depart c hxA h1 h2 (by simp [epPol, hk, hde]) ih
    · subst he
      simp only [List.cons.injEq, Prod.mk.injEq] at hcs
      obtain ⟨⟨_, rfl⟩, rfl⟩ := hcs
      have hfull := LoFanSum.fan_prin_false hk hp hc hrec
      dsimp only at ih
      have hwA := c.wf.target_active _ (c.act₂ (FF.bp false))
      have hwP := c.pol_target (c.act₂ (FF.bp false)) (c.pol_q false)
      obtain ⟨m1, m2, _⟩ := ih hwA hwP
      cases hq : FF.Q f₁ f₂ (g.get ⟨f₂, FF.bp false⟩)
      · rw [(FF.fol_FL_of_ext (wlab := fun _ => []) (n := 0) hq).1]
        obtain ⟨o1, o2⟩ := c.target_outside_q false hq
        exact m1 o1 o2
      · obtain ⟨k, hk₀⟩ := c.quad_pos hq hwP
        have hq2 : FF.Q f₁ f₂ (g.get ⟨f₂, FF.bp k⟩) = false := by
          cases hq2 : FF.Q f₁ f₂ (g.get ⟨f₂, FF.bp k⟩)
          · rfl
          · exfalso
            obtain ⟨k', hk'⟩ := c.quad_pos hq2 (c.pol_target (c.act₂ (FF.bp k)) (c.pol_q k))
            exact (FF_sum_noLoop c hfull).2 col false cs rfl rfl ⟨k, hk₀, k', hk'⟩
        have h1 : FF.fol g f₁ f₂ 1 ⟨f₂, FF.bp false⟩ = g.get ⟨f₂, FF.bp k⟩ := by
          rw [FF.fol_one, hk₀, FF.Q_p, FF.τ_p c.ne]; rfl
        have h2 := m2 k hk₀
        rw [(FF.fol_FL_of_ext (wlab := fun _ => []) (n := 0) hq2).1] at h2
        rw [h1]; exact h2
  | @fan_prin_true e col cs t n hk hp hc hrec ih =>
    intro hA hP
    have hde : d e.node = false := by simpa [epPol, hk, hp] using hP
    refine ⟨fun h1 h2 => ?_, fun b he => (by subst he; cases b <;> simp [FF.bp] at hp),
      fun col' b cs' he hcs => ?_⟩
    · refine .fan_prin_true ((c.kind' h1 h2).trans hk) hp hc ?_
      have hxA : g.Active ⟨e.node, .aux2⟩ := ⟨hA.1, by simp [hk, NodeKind.hasPort]⟩
      exact FF_sum_depart c hxA h1 h2 (by simp [epPol, hk, hde]) ih
    · subst he
      simp only [List.cons.injEq, Prod.mk.injEq] at hcs
      obtain ⟨⟨_, rfl⟩, rfl⟩ := hcs
      have hfull := LoFanSum.fan_prin_true hk hp hc hrec
      dsimp only at ih
      have hwA := c.wf.target_active _ (c.act₂ (FF.bp true))
      have hwP := c.pol_target (c.act₂ (FF.bp true)) (c.pol_q true)
      obtain ⟨m1, m2, _⟩ := ih hwA hwP
      cases hq : FF.Q f₁ f₂ (g.get ⟨f₂, FF.bp true⟩)
      · rw [(FF.fol_FL_of_ext (wlab := fun _ => []) (n := 0) hq).1]
        obtain ⟨o1, o2⟩ := c.target_outside_q true hq
        exact m1 o1 o2
      · obtain ⟨k, hk₀⟩ := c.quad_pos hq hwP
        have hq2 : FF.Q f₁ f₂ (g.get ⟨f₂, FF.bp k⟩) = false := by
          cases hq2 : FF.Q f₁ f₂ (g.get ⟨f₂, FF.bp k⟩)
          · rfl
          · exfalso
            obtain ⟨k', hk'⟩ := c.quad_pos hq2 (c.pol_target (c.act₂ (FF.bp k)) (c.pol_q k))
            exact (FF_sum_noLoop c hfull).2 col true cs rfl rfl ⟨k, hk₀, k', hk'⟩
        have h1 : FF.fol g f₁ f₂ 1 ⟨f₂, FF.bp true⟩ = g.get ⟨f₂, FF.bp k⟩ := by
          rw [FF.fol_one, hk₀, FF.Q_p, FF.τ_p c.ne]; rfl
        have h2 := m2 k hk₀
        rw [(FF.fol_FL_of_ext (wlab := fun _ => []) (n := 0) hq2).1] at h2
        rw [h1]; exact h2

/-- `stepFanFan` preserves the root `LoFanSum` `Ψ` verbatim! -/
theorem LoFanSum.stepFanFan {g : Net} {d : NodeId → Bool} {color : NodeId → Nat}
    {f₁ f₂ : NodeId} {u : LTerm} {Ψ : Nat}
    (hWF : g.WellFormed) (hpol : PolNet g d)
    (hf₁ : g.kindOf f₁ = .fan) (hf₂ : g.kindOf f₂ = .fan)
    (hd₁ : d f₁ = true) (hd₂ : d f₂ = false)
    (hne : f₁ ≠ f₂) (hpr : g.get ⟨f₁, .prin⟩ = ⟨f₂, .prin⟩)
    (hsum : LoFanSum g color (g.get ⟨0, .prin⟩) [] u Ψ) :
    LoFanSum (g.stepFanFan f₁ f₂) color ((g.stepFanFan f₁ f₂).get ⟨0, .prin⟩) [] u Ψ := by
  let c : FF.Ctx g d f₁ f₂ := ⟨hWF, hpol, hf₁, hf₂, hne, hpr, hd₁, hd₂⟩
  have hrA : g.Active ⟨0, .prin⟩ := ⟨hWF.root_pos, by simp [hWF.root_kind, NodeKind.hasPort]⟩
  have hr1 : (0 : NodeId) ≠ f₁ := fun h => by rw [← h, hWF.root_kind] at hf₁; cases hf₁
  have hr2 : (0 : NodeId) ≠ f₂ := fun h => by rw [← h, hWF.root_kind] at hf₂; cases hf₂
  have hrn : epPol g d ⟨0, .prin⟩ = false := by simp [epPol, hWF.root_kind]
  exact FF_sum_depart c hrA hr1 hr2 hrn (FF_sum_forward c hsum)

end LoFF

/-! ### 4.2 `stepFanLam`: non-increasing (`Ψ' ≤ Ψ`) and strict drop (`Ψ' < Ψ`) when `f` is on LO-prefix -/

section LoFL

private def FL_HeadMot (g : Net) (color : NodeId → Nat) (wlab : Endpoint → Label) (f l : NodeId)
    (e : Endpoint) (cs : List (Nat × Bool)) (n : Nat) : Prop :=
  ∀ acc cb inFn, RBReach g color wlab e acc cs cb inFn →
    (e.node ≠ f → e.node ≠ l →
      ∃ n', LoFanHead (g.stepFanLam f l) (FL.colorFL g color f) e cs n' ∧
        n' ≤ n ∧ (OnLoHead g color f e cs → n' < n)) ∧
    (∀ b, e = ⟨f, FF.bp b⟩ →
      ∃ n', LoFanHead (g.stepFanLam f l) (FL.colorFL g color f)
        ⟨g.nodes.length + FL.bn b, .prin⟩ cs n' ∧ n' < n) ∧
    (∀ b cs', e = ⟨l, .prin⟩ → cs = (color f, b) :: cs' →
      ∃ n', LoFanHead (g.stepFanLam f l) (FL.colorFL g color f)
        ⟨g.nodes.length + FL.bn b, .prin⟩ cs' n' ∧ n' < n)

private theorem FL_head_depart {g : Net} {d : NodeId → Bool} {f l : NodeId}
    (c : FL.Ctx g d f l) {color : NodeId → Nat} {wlab : Endpoint → Label}
    {x x' : Endpoint} (hx : g.Active x) (hneg : epPol g d x = false)
    (hcl : (x.node ≠ f ∧ x.node ≠ l ∧ x' = x) ∨ (x = ⟨l, .aux2⟩ ∧ x' = ⟨g.nodes.length + 3, .prin⟩))
    {acc cs cb inFn n}
    (hR : RBReach g color wlab (g.get x) acc cs cb inFn)
    (hh : LoFanHead g color (g.get x) cs n)
    (hm : FL_HeadMot g color wlab f l (g.get x) cs n) :
    ∃ n', LoFanHead (g.stepFanLam f l) (FL.colorFL g color f) ((g.stepFanLam f l).get x') cs n' ∧
      n' ≤ n ∧ (OnLoHead g color f (g.get x) cs → n' < n) := by
  have hcl' : (x.node ≠ f ∧ x.node ≠ l) ∨ x = ⟨l, .aux2⟩ := by
    rcases hcl with ⟨h1, h2, _⟩ | ⟨h, _⟩; exact Or.inl ⟨h1, h2⟩; exact Or.inr h
  have hget : (g.stepFanLam f l).get x' = FL.phiFL g.nodes.length f l (g.get x) := by
    rcases hcl with ⟨h1, h2, rfl⟩ | ⟨rfl, rfl⟩
    · exact c.get_old (c.active_old hx h1 h2) hx.1
    · exact c.get_new_prin 3 (by decide)
  obtain ⟨m1, m2, _⟩ := hm acc cb inFn hR
  rw [hget]
  rcases c.get_class hx hneg hcl' with ⟨o1, o2⟩ | ⟨b, hb⟩ | hb
  · rw [FL.phi_out o1 o2]; exact m1 o1 o2
  · rw [hb, FL.phi_faux]
    obtain ⟨n', hh', hlt⟩ := m2 b hb
    exact ⟨n', hh', Nat.le_of_lt hlt, fun _ => hlt⟩
  · -- `g.get x = ⟨l, .aux1⟩`, impossible for `LoFanHead`!
    rw [hb] at hh
    cases hh with
    | lam_prin _ hp => cases hp
    | fan_aux1 hk _ _ _ => simp [c.hl] at hk
    | fan_aux2 hk _ _ _ => simp [c.hl] at hk
    | fan_prin_false hk _ _ _ => simp [c.hl] at hk
    | fan_prin_true hk _ _ _ => simp [c.hl] at hk

private theorem FL_head_forward {g : Net} {d : NodeId → Bool} {f l : NodeId}
    (c : FL.Ctx g d f l) {color : NodeId → Nat} {wlab : Endpoint → Label}
    {e cs n} (h : LoFanHead g color e cs n) : FL_HeadMot g color wlab f l e cs n := by
  induction h with
  | @lam_prin e cs hk hp =>
    intro acc cb inFn hR
    have hlt := FL.lt_of_kind c hk (by decide)
    refine ⟨fun h1 h2 => ?_, fun _ he => ?_, fun b cs' he hcs => ?_⟩
    · refine ⟨cs.length, .lam_prin ((c.kind_old hlt h1 h2).trans hk) hp, Nat.le_refl _, fun ho => ?_⟩
      cases ho with
      | here h => exact absurd h h1
      | _ => simp_all
    · have := congrArg Endpoint.node he; simp only at this; rw [this, c.hf] at hk; cases hk
    · subst he hcs
      exact ⟨cs'.length, .lam_prin (c.kind_N b) rfl, by simp⟩
  | @fan_aux1 e cs n hk hp hnot hrec ih =>
    intro acc cb inFn hR
    have hR1 := RBSub.fan_aux1 hR hk hp hnot
    have hlt := FL.lt_of_kind c hk (by decide)
    refine ⟨fun h1 h2 => ?_, fun b he => ?_, fun _ _ he _ => ?_⟩
    · have hpos := (RBReach.active_and_pol_true c.wf c.pol hR).2
      have hde : d e.node = true := by simpa [epPol, hk, hp] using hpos
      have hxA : g.Active ⟨e.node, .prin⟩ := c.actK hk (Or.inr (Or.inr rfl)) _
      have hneg : epPol g d ⟨e.node, .prin⟩ = false := by simp [epPol, hk, hde]
      obtain ⟨n', hh', hle, hlt'⟩ := FL_head_depart c hxA hneg (Or.inl ⟨h1, h2, rfl⟩) hR1 hrec ih
      refine ⟨n', .fan_aux1 ((c.kind_old hlt h1 h2).trans hk) hp (by rw [FL.colorFL_old hlt]; exact hnot)
        (by rw [FL.colorFL_old hlt]; exact hh'), hle, fun ho => ?_⟩
      cases ho with
      | here h => exact absurd h h1
      | fan_aux1 _ _ _ ho' => exact hlt' ho'
      | _ => simp_all
    · subst he
      have hb : b = false := by cases b <;> simp_all [FF.bp]
      subst hb
      exact (ih _ cb inFn hR1).2.2 false cs c.pr rfl
    · rw [he] at hp; cases hp
  | @fan_aux2 e cs n hk hp hnot hrec ih =>
    intro acc cb inFn hR
    have hR1 := RBSub.fan_aux2 hR hk hp hnot
    have hlt := FL.lt_of_kind c hk (by decide)
    refine ⟨fun h1 h2 => ?_, fun b he => ?_, fun _ _ he _ => ?_⟩
    · have hpos := (RBReach.active_and_pol_true c.wf c.pol hR).2
      have hde : d e.node = true := by simpa [epPol, hk, hp] using hpos
      have hxA : g.Active ⟨e.node, .prin⟩ := c.actK hk (Or.inr (Or.inr rfl)) _
      have hneg : epPol g d ⟨e.node, .prin⟩ = false := by simp [epPol, hk, hde]
      obtain ⟨n', hh', hle, hlt'⟩ := FL_head_depart c hxA hneg (Or.inl ⟨h1, h2, rfl⟩) hR1 hrec ih
      refine ⟨n', .fan_aux2 ((c.kind_old hlt h1 h2).trans hk) hp (by rw [FL.colorFL_old hlt]; exact hnot)
        (by rw [FL.colorFL_old hlt]; exact hh'), hle, fun ho => ?_⟩
      cases ho with
      | here h => exact absurd h h1
      | fan_aux2 _ _ _ ho' => exact hlt' ho'
      | _ => simp_all
    · subst he
      have hb : b = true := by cases b <;> simp_all [FF.bp]
      subst hb
      exact (ih _ cb inFn hR1).2.2 true cs c.pr rfl
    · rw [he] at hp; cases hp
  | @fan_prin_false e col cs n hk hp hc hrec ih =>
    intro acc cb inFn hR
    have hR1 := RBSub.fan_prin_false hR hk hp hc
    have hlt := FL.lt_of_kind c hk (by decide)
    refine ⟨fun h1 h2 => ?_, fun b he => ?_, fun _ _ he _ => ?_⟩
    · have hpos := (RBReach.active_and_pol_true c.wf c.pol hR).2
      have hde : d e.node = false := by
        unfold epPol at hpos; rw [hk, hp] at hpos; revert hpos; cases d e.node <;> simp
      have hxA : g.Active ⟨e.node, .aux1⟩ := c.actK hk (Or.inr (Or.inr rfl)) _
      have hneg : epPol g d ⟨e.node, .aux1⟩ = false := by simp [epPol, hk, hde]
      obtain ⟨n', hh', hle, hlt'⟩ := FL_head_depart c hxA hneg (Or.inl ⟨h1, h2, rfl⟩) hR1 hrec ih
      refine ⟨n', .fan_prin_false ((c.kind_old hlt h1 h2).trans hk) hp (by rw [FL.colorFL_old hlt]; exact hc) hh',
        hle, fun ho => ?_⟩
      cases ho with
      | here h => exact absurd h h1
      | fan_prin_false _ _ _ ho' => exact hlt' ho'
      | _ => simp_all
    · subst he; cases b <;> simp [FF.bp] at hp
    · have := congrArg Endpoint.node he; simp only at this; rw [this, c.hl] at hk; cases hk
  | @fan_prin_true e col cs n hk hp hc hrec ih =>
    intro acc cb inFn hR
    have hR1 := RBSub.fan_prin_true hR hk hp hc
    have hlt := FL.lt_of_kind c hk (by decide)
    refine ⟨fun h1 h2 => ?_, fun b he => ?_, fun _ _ he _ => ?_⟩
    · have hpos := (RBReach.active_and_pol_true c.wf c.pol hR).2
      have hde : d e.node = false := by
        unfold epPol at hpos; rw [hk, hp] at hpos; revert hpos; cases d e.node <;> simp
      have hxA : g.Active ⟨e.node, .aux2⟩ := c.actK hk (Or.inr (Or.inr rfl)) _
      have hneg : epPol g d ⟨e.node, .aux2⟩ = false := by simp [epPol, hk, hde]
      obtain ⟨n', hh', hle, hlt'⟩ := FL_head_depart c hxA hneg (Or.inl ⟨h1, h2, rfl⟩) hR1 hrec ih
      refine ⟨n', .fan_prin_true ((c.kind_old hlt h1 h2).trans hk) hp (by rw [FL.colorFL_old hlt]; exact hc) hh',
        hle, fun ho => ?_⟩
      cases ho with
      | here h => exact absurd h h1
      | fan_prin_true _ _ _ ho' => exact hlt' ho'
      | _ => simp_all
    · subst he; cases b <;> simp [FF.bp] at hp
    · have := congrArg Endpoint.node he; simp only at this; rw [this, c.hl] at hk; cases hk

private def FL_SumMot (g : Net) (color : NodeId → Nat) (wlab : Endpoint → Label) (f l : NodeId)
    (e : Endpoint) (cs : List (Nat × Bool)) (t : LTerm) (n : Nat) : Prop :=
  ∀ acc cb inFn, RBReach g color wlab e acc cs cb inFn →
    (e.node ≠ f → e.node ≠ l →
      ∃ n', LoFanSum (g.stepFanLam f l) (FL.colorFL g color f) e cs t n' ∧
        n' ≤ n ∧ (OnLo g color f e cs t → n' < n)) ∧
    (∀ b, e = ⟨f, FF.bp b⟩ →
      ∃ n', LoFanSum (g.stepFanLam f l) (FL.colorFL g color f)
        ⟨g.nodes.length + FL.bn b, .prin⟩ cs t n' ∧ n' < n) ∧
    (∀ b cs', e = ⟨l, .prin⟩ → cs = (color f, b) :: cs' →
      ∃ n', LoFanSum (g.stepFanLam f l) (FL.colorFL g color f)
        ⟨g.nodes.length + FL.bn b, .prin⟩ cs' t n' ∧ n' < n) ∧
    (e = ⟨l, .aux1⟩ →
      ∃ n', LoFanSum (g.stepFanLam f l) (FL.colorFL g color f)
        ⟨g.nodes.length + 2, .prin⟩ cs t n' ∧ n' < n)

private theorem FL_sum_depart {g : Net} {d : NodeId → Bool} {f l : NodeId}
    (c : FL.Ctx g d f l) {color : NodeId → Nat} {wlab : Endpoint → Label}
    {x x' : Endpoint} (hx : g.Active x) (hneg : epPol g d x = false)
    (hcl : (x.node ≠ f ∧ x.node ≠ l ∧ x' = x) ∨ (x = ⟨l, .aux2⟩ ∧ x' = ⟨g.nodes.length + 3, .prin⟩))
    {acc cs cb inFn t n}
    (hR : RBReach g color wlab (g.get x) acc cs cb inFn)
    (hm : FL_SumMot g color wlab f l (g.get x) cs t n) :
    ∃ n', LoFanSum (g.stepFanLam f l) (FL.colorFL g color f) ((g.stepFanLam f l).get x') cs t n' ∧
      n' ≤ n ∧ (OnLo g color f (g.get x) cs t → n' < n) := by
  have hcl' : (x.node ≠ f ∧ x.node ≠ l) ∨ x = ⟨l, .aux2⟩ := by
    rcases hcl with ⟨h1, h2, _⟩ | ⟨h, _⟩; exact Or.inl ⟨h1, h2⟩; exact Or.inr h
  have hget : (g.stepFanLam f l).get x' = FL.phiFL g.nodes.length f l (g.get x) := by
    rcases hcl with ⟨h1, h2, rfl⟩ | ⟨rfl, rfl⟩
    · exact c.get_old (c.active_old hx h1 h2) hx.1
    · exact c.get_new_prin 3 (by decide)
  obtain ⟨m1, m2, _, m4⟩ := hm acc cb inFn hR
  rw [hget]
  rcases c.get_class hx hneg hcl' with ⟨o1, o2⟩ | ⟨b, hb⟩ | hb
  · rw [FL.phi_out o1 o2]; exact m1 o1 o2
  · rw [hb, FL.phi_faux]
    obtain ⟨n', hs', hlt⟩ := m2 b hb
    exact ⟨n', hs', Nat.le_of_lt hlt, fun _ => hlt⟩
  · rw [hb, FL.phi_l1 c.ne]
    obtain ⟨n', hs', hlt⟩ := m4 hb
    exact ⟨n', hs', Nat.le_of_lt hlt, fun _ => hlt⟩

private theorem FL_sum_forward {g : Net} {K : Nat} {d dp : NodeId → Bool}
    {ty : Endpoint → PortType} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {u₀ : LTerm} {Done : List Label} {f l : NodeId}
    (c : FL.Ctx g d f l)
    (hs : EAL1State g K d dp ty color wlab u₀ Done) (hdpl : dp l = true)
    {e cs t n} (h : LoFanSum g color e cs t n) : FL_SumMot g color wlab f l e cs t n := by
  have hrb := hs.readback
  induction h with
  | @lam_prin e cs lb body nb hk hp _ ih =>
    intro acc cb inFn hR
    have hR1 := RBSub.lam_prin hR hk hp
    have hxA : g.Active ⟨e.node, .aux2⟩ := c.actK hk (Or.inl rfl) _
    have hneg : epPol g d ⟨e.node, .aux2⟩ = false := by simp [epPol, hk]
    have hlt := FL.lt_of_kind c hk (by decide)
    refine ⟨fun h1 h2 => ?_, fun _ he => ?_, fun b cs' he hcs => ?_, fun he => by rw [he] at hp; cases hp⟩
    · obtain ⟨nb', hsb', hle, hlt'⟩ := FL_sum_depart c hxA hneg (Or.inl ⟨h1, h2, rfl⟩) hR1 ih
      refine ⟨cs.length + nb', .lam_prin ((c.kind_old hlt h1 h2).trans hk) hp hsb', by omega, fun ho => ?_⟩
      cases ho with
      | here h => exact absurd h h1
      | lam_prin _ _ ho' => have := hlt' ho'; omega
      | _ => simp_all
    · have := congrArg Endpoint.node he; simp only at this; rw [this, c.hf] at hk; cases hk
    · subst he hcs
      obtain ⟨b₀, cs₀, _, hcs₀, hn, _, _⟩ := FL.lprin_cs c hrb hR
      simp only [List.cons.injEq, Prod.mk.injEq, true_and] at hcs₀
      obtain ⟨rfl, rfl⟩ := hcs₀
      obtain ⟨nb', hsb', hle, _⟩ := FL_sum_depart c hxA hneg (Or.inr ⟨rfl, rfl⟩) hR1 ih
      refine ⟨cs'.length + nb', ?_, by simp; omega⟩
      refine .lam_prin (c.kind_N b) rfl ?_
      dsimp only; rw [c.get_copy2 b]
      refine LoFanSum.fan_aux_bp b c.kind_db rfl (by rw [FL.colorFL_new]; exact hn) ?_
      dsimp only; rw [FL.colorFL_new]; exact hsb'
  | @lam_var e cs lv idx hk hp =>
    intro acc cb inFn hR
    have hlt := FL.lt_of_kind c hk (by decide)
    refine ⟨fun h1 h2 => ?_, fun _ he => ?_, fun _ _ he _ => (by rw [he] at hp; cases hp), fun he => ?_⟩
    · refine ⟨cs.length, .lam_var ((c.kind_old hlt h1 h2).trans hk) hp, Nat.le_refl _, fun ho => ?_⟩
      cases ho with
      | here h => exact absurd h h1
      | _ => simp_all
    · have := congrArg Endpoint.node he; simp only at this; rw [this, c.hf] at hk; cases hk
    · subst he
      have hd1 := hs.d1_exact l acc cs cb inFn c.hl hdpl hR
      obtain ⟨_, acc', cb', inFn', hRl, _⟩ := FL.el_global hR l cs hd1
      obtain ⟨b, cs', _, rfl, _, _, _⟩ := FL.lprin_cs c hrb hRl
      refine ⟨cs'.length, ?_, by simp⟩
      refine LoFanSum.fan_prin_bp b c.kind_dv rfl (FL.colorFL_new 2) ?_
      dsimp only; rw [c.get_dv b]
      exact .lam_var (c.kind_N b) rfl
  | @app_redex e cs la β b a nh hk hp hh =>
    intro acc cb inFn hR
    have hlt := FL.lt_of_kind c hk (by decide)
    have hpA : g.Active ⟨e.node, .prin⟩ := c.actK hk (Or.inr (Or.inl rfl)) _
    have hpn : epPol g d ⟨e.node, .prin⟩ = false := by simp [epPol, hk]
    refine ⟨fun h1 h2 => ?_, fun _ he => ?_, fun _ _ he _ => ?_, fun he => ?_⟩
    · obtain ⟨nh', hh', hle, hlt'⟩ := FL_head_depart c hpA hpn (Or.inl ⟨h1, h2, rfl⟩)
        (RBSub.app_fn hR hk hp) hh (FL_head_forward c hh)
      refine ⟨cs.length + nh', .app_redex ((c.kind_old hlt h1 h2).trans hk) hp hh', by omega, fun ho => ?_⟩
      cases ho with
      | here h => exact absurd h h1
      | app_redex _ _ ho' => have := hlt' ho'; omega
      | app_fn_some _ _ hnl _ _ => simp [LTerm.isLam] at hnl
      | app_fn_none_fn _ _ hnl _ _ => simp [LTerm.isLam] at hnl
      | app_fn_none_arg _ _ hnl _ _ => simp [LTerm.isLam] at hnl
      | _ => simp_all
    · have := congrArg Endpoint.node he; simp only at this; rw [this, c.hf] at hk; cases hk
    · have := congrArg Endpoint.node he; simp only at this; rw [this, c.hl] at hk; cases hk
    · have := congrArg Endpoint.node he; simp only at this; rw [this, c.hl] at hk; cases hk
  | @app_fn_some e cs la fn ar β nf hk hp hnl hhr _ ih =>
    intro acc cb inFn hR
    have hlt := FL.lt_of_kind c hk (by decide)
    have hpA : g.Active ⟨e.node, .prin⟩ := c.actK hk (Or.inr (Or.inl rfl)) _
    have hpn : epPol g d ⟨e.node, .prin⟩ = false := by simp [epPol, hk]
    refine ⟨fun h1 h2 => ?_, fun _ he => ?_, fun _ _ he _ => ?_, fun he => ?_⟩
    · obtain ⟨nf', hf', hle, hlt'⟩ := FL_sum_depart c hpA hpn (Or.inl ⟨h1, h2, rfl⟩)
        (RBSub.app_fn hR hk hp) ih
      refine ⟨cs.length + nf', .app_fn_some ((c.kind_old hlt h1 h2).trans hk) hp hnl hhr hf',
        by omega, fun ho => ?_⟩
      cases ho with
      | here h => exact absurd h h1
      | app_redex _ _ _ => simp [LTerm.isLam] at hnl
      | app_fn_some _ _ _ _ ho' => have := hlt' ho'; omega
      | app_fn_none_fn _ _ _ hhr2 _ => rw [hhr] at hhr2; cases hhr2
      | app_fn_none_arg _ _ _ hhr2 _ => rw [hhr] at hhr2; cases hhr2
      | _ => simp_all
    · have := congrArg Endpoint.node he; simp only at this; rw [this, c.hf] at hk; cases hk
    · have := congrArg Endpoint.node he; simp only at this; rw [this, c.hl] at hk; cases hk
    · have := congrArg Endpoint.node he; simp only at this; rw [this, c.hl] at hk; cases hk
  | @app_fn_none e cs la fn ar nf na hk hp hnl hhr _ _ ihf iha =>
    intro acc cb inFn hR
    have hlt := FL.lt_of_kind c hk (by decide)
    have hpA : g.Active ⟨e.node, .prin⟩ := c.actK hk (Or.inr (Or.inl rfl)) _
    have haA : g.Active ⟨e.node, .aux2⟩ := c.actK hk (Or.inr (Or.inl rfl)) _
    have hpn : epPol g d ⟨e.node, .prin⟩ = false := by simp [epPol, hk]
    have han : epPol g d ⟨e.node, .aux2⟩ = false := by simp [epPol, hk]
    refine ⟨fun h1 h2 => ?_, fun _ he => ?_, fun _ _ he _ => ?_, fun he => ?_⟩
    · obtain ⟨nf', hf', hlef, hltf⟩ := FL_sum_depart c hpA hpn (Or.inl ⟨h1, h2, rfl⟩)
        (RBSub.app_fn hR hk hp) ihf
      obtain ⟨na', ha', hlea, hlta⟩ := FL_sum_depart c haA han (Or.inl ⟨h1, h2, rfl⟩)
        (RBSub.app_arg hR hk hp) iha
      refine ⟨cs.length + nf' + na', .app_fn_none ((c.kind_old hlt h1 h2).trans hk) hp hnl hhr hf' ha',
        by omega, fun ho => ?_⟩
      cases ho with
      | here h => exact absurd h h1
      | app_redex _ _ _ => simp [LTerm.isLam] at hnl
      | app_fn_some _ _ _ hhr2 _ => rw [hhr] at hhr2; cases hhr2
      | app_fn_none_fn _ _ _ _ ho' => have := hltf ho'; omega
      | app_fn_none_arg _ _ _ _ ho' => have := hlta ho'; omega
      | _ => simp_all
    · have := congrArg Endpoint.node he; simp only at this; rw [this, c.hf] at hk; cases hk
    · have := congrArg Endpoint.node he; simp only at this; rw [this, c.hl] at hk; cases hk
    · have := congrArg Endpoint.node he; simp only at this; rw [this, c.hl] at hk; cases hk
  | @fan_aux1 e cs t n hk hp hnot _ ih =>
    intro acc cb inFn hR
    have hR1 := RBSub.fan_aux1 hR hk hp hnot
    have hlt := FL.lt_of_kind c hk (by decide)
    refine ⟨fun h1 h2 => ?_, fun b he => ?_, fun _ _ he _ => (by rw [he] at hp; cases hp),
      fun he => (by have := congrArg Endpoint.node he; simp only at this; rw [this, c.hl] at hk; cases hk)⟩
    · have hpos := (RBReach.active_and_pol_true c.wf c.pol hR).2
      have hde : d e.node = true := by simpa [epPol, hk, hp] using hpos
      have hxA : g.Active ⟨e.node, .prin⟩ := c.actK hk (Or.inr (Or.inr rfl)) _
      have hneg : epPol g d ⟨e.node, .prin⟩ = false := by simp [epPol, hk, hde]
      obtain ⟨n', hs', hle, hlt'⟩ := FL_sum_depart c hxA hneg (Or.inl ⟨h1, h2, rfl⟩) hR1 ih
      refine ⟨n', .fan_aux1 ((c.kind_old hlt h1 h2).trans hk) hp (by rw [FL.colorFL_old hlt]; exact hnot)
        (by rw [FL.colorFL_old hlt]; exact hs'), hle, fun ho => ?_⟩
      cases ho with
      | here h => exact absurd h h1
      | fan_aux1 _ _ _ ho' => exact hlt' ho'
      | _ => simp_all
    · subst he
      have hb : b = false := by cases b <;> simp_all [FF.bp]
      subst hb
      exact (ih _ cb inFn hR1).2.2.1 false cs c.pr rfl
  | @fan_aux2 e cs t n hk hp hnot _ ih =>
    intro acc cb inFn hR
    have hR1 := RBSub.fan_aux2 hR hk hp hnot
    have hlt := FL.lt_of_kind c hk (by decide)
    refine ⟨fun h1 h2 => ?_, fun b he => ?_, fun _ _ he _ => (by rw [he] at hp; cases hp),
      fun he => (by have := congrArg Endpoint.node he; simp only at this; rw [this, c.hl] at hk; cases hk)⟩
    · have hpos := (RBReach.active_and_pol_true c.wf c.pol hR).2
      have hde : d e.node = true := by simpa [epPol, hk, hp] using hpos
      have hxA : g.Active ⟨e.node, .prin⟩ := c.actK hk (Or.inr (Or.inr rfl)) _
      have hneg : epPol g d ⟨e.node, .prin⟩ = false := by simp [epPol, hk, hde]
      obtain ⟨n', hs', hle, hlt'⟩ := FL_sum_depart c hxA hneg (Or.inl ⟨h1, h2, rfl⟩) hR1 ih
      refine ⟨n', .fan_aux2 ((c.kind_old hlt h1 h2).trans hk) hp (by rw [FL.colorFL_old hlt]; exact hnot)
        (by rw [FL.colorFL_old hlt]; exact hs'), hle, fun ho => ?_⟩
      cases ho with
      | here h => exact absurd h h1
      | fan_aux2 _ _ _ ho' => exact hlt' ho'
      | _ => simp_all
    · subst he
      have hb : b = true := by cases b <;> simp_all [FF.bp]
      subst hb
      exact (ih _ cb inFn hR1).2.2.1 true cs c.pr rfl
  | @fan_prin_false e col cs t n hk hp hc _ ih =>
    intro acc cb inFn hR
    have hR1 := RBSub.fan_prin_false hR hk hp hc
    have hlt := FL.lt_of_kind c hk (by decide)
    refine ⟨fun h1 h2 => ?_, fun b he => (by subst he; cases b <;> simp [FF.bp] at hp),
      fun _ _ he _ => (by have := congrArg Endpoint.node he; simp only at this; rw [this, c.hl] at hk; cases hk),
      fun he => (by have := congrArg Endpoint.node he; simp only at this; rw [this, c.hl] at hk; cases hk)⟩
    have hpos := (RBReach.active_and_pol_true c.wf c.pol hR).2
    have hde : d e.node = false := by
      unfold epPol at hpos; rw [hk, hp] at hpos; revert hpos; cases d e.node <;> simp
    have hxA : g.Active ⟨e.node, .aux1⟩ := c.actK hk (Or.inr (Or.inr rfl)) _
    have hneg : epPol g d ⟨e.node, .aux1⟩ = false := by simp [epPol, hk, hde]
    obtain ⟨n', hs', hle, hlt'⟩ := FL_sum_depart c hxA hneg (Or.inl ⟨h1, h2, rfl⟩) hR1 ih
    refine ⟨n', .fan_prin_false ((c.kind_old hlt h1 h2).trans hk) hp (by rw [FL.colorFL_old hlt]; exact hc) hs',
      hle, fun ho => ?_⟩
    cases ho with
    | here h => exact absurd h h1
    | fan_prin_false _ _ _ ho' => exact hlt' ho'
    | _ => simp_all
  | @fan_prin_true e col cs t n hk hp hc _ ih =>
    intro acc cb inFn hR
    have hR1 := RBSub.fan_prin_true hR hk hp hc
    have hlt := FL.lt_of_kind c hk (by decide)
    refine ⟨fun h1 h2 => ?_, fun b he => (by subst he; cases b <;> simp [FF.bp] at hp),
      fun _ _ he _ => (by have := congrArg Endpoint.node he; simp only at this; rw [this, c.hl] at hk; cases hk),
      fun he => (by have := congrArg Endpoint.node he; simp only at this; rw [this, c.hl] at hk; cases hk)⟩
    have hpos := (RBReach.active_and_pol_true c.wf c.pol hR).2
    have hde : d e.node = false := by
      unfold epPol at hpos; rw [hk, hp] at hpos; revert hpos; cases d e.node <;> simp
    have hxA : g.Active ⟨e.node, .aux2⟩ := c.actK hk (Or.inr (Or.inr rfl)) _
    have hneg : epPol g d ⟨e.node, .aux2⟩ = false := by simp [epPol, hk, hde]
    obtain ⟨n', hs', hle, hlt'⟩ := FL_sum_depart c hxA hneg (Or.inl ⟨h1, h2, rfl⟩) hR1 ih
    refine ⟨n', .fan_prin_true ((c.kind_old hlt h1 h2).trans hk) hp (by rw [FL.colorFL_old hlt]; exact hc) hs',
      hle, fun ho => ?_⟩
    cases ho with
    | here h => exact absurd h h1
    | fan_prin_true _ _ _ ho' => exact hlt' ho'
    | _ => simp_all

/-- `stepFanLam f l` strictly decreases `Ψ` whenever `f` lies on the LO-prefix (`OnLo ... f`). -/
theorem LoFanSum.stepFanLam_lt {g : Net} {K : Nat} {d dp : NodeId → Bool}
    {ty : Endpoint → PortType} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {u : LTerm} {Done : List Label} {f l : NodeId} {Ψ : Nat}
    (hs : EAL1State g K d dp ty color wlab u Done)
    (hact : g.isActivePair f l = true) (hf : g.kindOf f = .fan) (hl : g.kindOf l = .lam)
    (hsum : LoFanSum g color (g.get ⟨0, .prin⟩) [] u Ψ)
    (hon : OnLo g color f (g.get ⟨0, .prin⟩) [] u) :
    ∃ Ψ', LoFanSum (g.stepFanLam f l) (FL.colorFL g color f) ((g.stepFanLam f l).get ⟨0, .prin⟩) [] u Ψ' ∧
      Ψ' < Ψ := by
  have hne : f ≠ l := by
    unfold Net.isActivePair at hact; simp only [Bool.and_eq_true, bne_iff_ne] at hact; exact hact.1.1.1
  have hpr : g.get ⟨f, .prin⟩ = ⟨l, .prin⟩ := by
    unfold Net.isActivePair at hact; simp only [Bool.and_eq_true, beq_iff_eq] at hact; exact hact.1.1.2
  have hdf : d f = true := by
    have hlt : f < g.nodes.length := hs.wf.active_of_kindOf_ne_dead (by rw [hf]; decide)
    have h1 := hs.pol ⟨f, .prin⟩ ⟨hlt, by simp [hf, NodeKind.hasPort]⟩
    rw [hpr] at h1; simp only [epPol, hf, hl] at h1
    cases hd : d f <;> simp [hd] at h1; rfl
  have hdpl : dp l = true := hs.typed.fanLam_isDepth1 hact hf hl
  let c : FL.Ctx g d f l := ⟨hs.wf, hs.pol, hf, hl, hne, hpr, hdf⟩
  obtain ⟨Ψ', hsum', _, hlt⟩ := FL_sum_depart c c.rootA c.root_neg
    (Or.inl ⟨c.root_ne_f, c.root_ne_l, rfl⟩) RBSub.refl (FL_sum_forward c hs hdpl hsum)
  exact ⟨Ψ', hsum', hlt hon⟩

end LoFL

/-! ### 4.3 `stepFanApp`: non-increasing (`Ψ' ≤ Ψ`) and strict drop (`Ψ' < Ψ`) when `a` is on LO-prefix -/

section LoFA

private def FA_HeadMot (g : Net) (color : NodeId → Nat) (wlab : Endpoint → Label) (f a : NodeId)
    (e : Endpoint) (cs : List (Nat × Bool)) (n : Nat) : Prop :=
  ∀ acc cb inFn, RBReach g color wlab e acc cs cb inFn →
    (e.node ≠ f → e.node ≠ a →
      LoFanHead (g.stepFanApp f a) (FL.colorFL g color f) e cs n) ∧
    (∀ b cs', e = ⟨f, .prin⟩ → cs = (color f, b) :: cs' →
      LoFanHead (g.stepFanApp f a) (FL.colorFL g color f)
        ((g.stepFanApp f a).get ⟨g.nodes.length + FL.bn b, .prin⟩) cs' n)

private theorem FA_head_depart {g : Net} {d dp : NodeId → Bool} {ty : Endpoint → PortType}
    {f a : NodeId} (c : FA.Ctx g d dp ty f a) {color : NodeId → Nat} {wlab : Endpoint → Label}
    {x x' : Endpoint} (hx : g.Active x) (hneg : epPol g d x = false)
    (hcl : (x.node ≠ f ∧ x.node ≠ a ∧ x' = x) ∨ (x = ⟨a, .aux2⟩ ∧ x' = ⟨g.nodes.length + 3, .prin⟩))
    {acc cs cb inFn n}
    (hR : RBReach g color wlab (g.get x) acc cs cb inFn)
    (hh : LoFanHead g color (g.get x) cs n)
    (hm : FA_HeadMot g color wlab f a (g.get x) cs n) :
    LoFanHead (g.stepFanApp f a) (FL.colorFL g color f) ((g.stepFanApp f a).get x') cs n := by
  have hcl' : (x.node ≠ f ∧ x.node ≠ a) ∨ x = ⟨a, .aux2⟩ := by
    rcases hcl with ⟨h1, h2, _⟩ | ⟨h, _⟩; exact Or.inl ⟨h1, h2⟩; exact Or.inr h
  have hget : (g.stepFanApp f a).get x' = FL.phiFL g.nodes.length f a (g.get x) := by
    rcases hcl with ⟨h1, h2, rfl⟩ | ⟨rfl, rfl⟩
    · exact c.get_old (c.active_old hx h1 h2) hx.1
    · exact c.get_new_prin 3 (by decide)
  obtain ⟨m1, _⟩ := hm acc cb inFn hR
  rw [hget]
  rcases c.get_class hx hneg hcl' with ⟨o1, o2⟩ | hb
  · rw [FL.phi_out o1 o2]; exact m1 o1 o2
  · rw [hb] at hh
    cases hh with
    | lam_prin hk _ => simp [c.ha] at hk
    | fan_aux1 hk _ _ _ => simp [c.ha] at hk
    | fan_aux2 hk _ _ _ => simp [c.ha] at hk
    | fan_prin_false hk _ _ _ => simp [c.ha] at hk
    | fan_prin_true hk _ _ _ => simp [c.ha] at hk

private theorem FA_head_forward {g : Net} {d dp : NodeId → Bool} {ty : Endpoint → PortType}
    {f a : NodeId} (c : FA.Ctx g d dp ty f a) {color : NodeId → Nat} {wlab : Endpoint → Label}
    {e cs n} (h : LoFanHead g color e cs n) : FA_HeadMot g color wlab f a e cs n := by
  induction h with
  | @lam_prin e cs hk hp =>
    intro acc cb inFn hR
    have hlt := c.lt_of_kind hk (by decide)
    exact ⟨fun h1 h2 => .lam_prin ((c.kind_old hlt h1 h2).trans hk) hp,
      fun _ _ he _ => by have := congrArg Endpoint.node he; simp only at this; rw [this, c.hf] at hk; cases hk⟩
  | @fan_aux1 e cs n hk hp hnot hrec ih =>
    intro acc cb inFn hR
    have hR1 := RBSub.fan_aux1 hR hk hp hnot
    have hlt := c.lt_of_kind hk (by decide)
    refine ⟨fun h1 h2 => ?_, fun _ _ he _ => by rw [he] at hp; cases hp⟩
    have hpos := (RBReach.active_and_pol_true c.wf c.pol hR).2
    have hde : d e.node = true := by simpa [epPol, hk, hp] using hpos
    have hxA : g.Active ⟨e.node, .prin⟩ := c.actK hk (Or.inr (Or.inr rfl)) _
    have hneg : epPol g d ⟨e.node, .prin⟩ = false := by simp [epPol, hk, hde]
    refine .fan_aux1 ((c.kind_old hlt h1 h2).trans hk) hp (by rw [FL.colorFL_old hlt]; exact hnot) ?_
    rw [FL.colorFL_old hlt]
    exact FA_head_depart c hxA hneg (Or.inl ⟨h1, h2, rfl⟩) hR1 hrec ih
  | @fan_aux2 e cs n hk hp hnot hrec ih =>
    intro acc cb inFn hR
    have hR1 := RBSub.fan_aux2 hR hk hp hnot
    have hlt := c.lt_of_kind hk (by decide)
    refine ⟨fun h1 h2 => ?_, fun _ _ he _ => by rw [he] at hp; cases hp⟩
    have hpos := (RBReach.active_and_pol_true c.wf c.pol hR).2
    have hde : d e.node = true := by simpa [epPol, hk, hp] using hpos
    have hxA : g.Active ⟨e.node, .prin⟩ := c.actK hk (Or.inr (Or.inr rfl)) _
    have hneg : epPol g d ⟨e.node, .prin⟩ = false := by simp [epPol, hk, hde]
    refine .fan_aux2 ((c.kind_old hlt h1 h2).trans hk) hp (by rw [FL.colorFL_old hlt]; exact hnot) ?_
    rw [FL.colorFL_old hlt]
    exact FA_head_depart c hxA hneg (Or.inl ⟨h1, h2, rfl⟩) hR1 hrec ih
  | @fan_prin_false e col cs n hk hp hc hrec ih =>
    intro acc cb inFn hR
    have hR1 := RBSub.fan_prin_false hR hk hp hc
    have hlt := c.lt_of_kind hk (by decide)
    refine ⟨fun h1 h2 => ?_, fun b cs' he hcs => ?_⟩
    · have hpos := (RBReach.active_and_pol_true c.wf c.pol hR).2
      have hde : d e.node = false := by
        unfold epPol at hpos; rw [hk, hp] at hpos; revert hpos; cases d e.node <;> simp
      have hxA : g.Active ⟨e.node, .aux1⟩ := c.actK hk (Or.inr (Or.inr rfl)) _
      have hneg : epPol g d ⟨e.node, .aux1⟩ = false := by simp [epPol, hk, hde]
      exact .fan_prin_false ((c.kind_old hlt h1 h2).trans hk) hp (by rw [FL.colorFL_old hlt]; exact hc)
        (FA_head_depart c hxA hneg (Or.inl ⟨h1, h2, rfl⟩) hR1 hrec ih)
    · subst he
      simp only [List.cons.injEq, Prod.mk.injEq] at hcs
      obtain ⟨⟨_, rfl⟩, rfl⟩ := hcs
      rw [c.get_copy_prin false]
      obtain ⟨o1, o2⟩ := c.faux_target_out false
      exact (ih _ cb inFn hR1).1 o1 o2
  | @fan_prin_true e col cs n hk hp hc hrec ih =>
    intro acc cb inFn hR
    have hR1 := RBSub.fan_prin_true hR hk hp hc
    have hlt := c.lt_of_kind hk (by decide)
    refine ⟨fun h1 h2 => ?_, fun b cs' he hcs => ?_⟩
    · have hpos := (RBReach.active_and_pol_true c.wf c.pol hR).2
      have hde : d e.node = false := by
        unfold epPol at hpos; rw [hk, hp] at hpos; revert hpos; cases d e.node <;> simp
      have hxA : g.Active ⟨e.node, .aux2⟩ := c.actK hk (Or.inr (Or.inr rfl)) _
      have hneg : epPol g d ⟨e.node, .aux2⟩ = false := by simp [epPol, hk, hde]
      exact .fan_prin_true ((c.kind_old hlt h1 h2).trans hk) hp (by rw [FL.colorFL_old hlt]; exact hc)
        (FA_head_depart c hxA hneg (Or.inl ⟨h1, h2, rfl⟩) hR1 hrec ih)
    · subst he
      simp only [List.cons.injEq, Prod.mk.injEq] at hcs
      obtain ⟨⟨_, rfl⟩, rfl⟩ := hcs
      rw [c.get_copy_prin true]
      obtain ⟨o1, o2⟩ := c.faux_target_out true
      exact (ih _ cb inFn hR1).1 o1 o2

private def FA_SumMot (g : Net) (color : NodeId → Nat) (wlab : Endpoint → Label) (f a : NodeId)
    (e : Endpoint) (cs : List (Nat × Bool)) (t : LTerm) (n : Nat) : Prop :=
  ∀ acc cb inFn, RBReach g color wlab e acc cs cb inFn →
    (e.node ≠ f → e.node ≠ a →
      ∃ n', LoFanSum (g.stepFanApp f a) (FL.colorFL g color f) e cs t n' ∧
        n' ≤ n ∧ (OnLo g color a e cs t → n' < n)) ∧
    (e = ⟨a, .aux1⟩ →
      ∃ n', LoFanSum (g.stepFanApp f a) (FL.colorFL g color f)
        ⟨g.nodes.length + 2, .prin⟩ cs t n' ∧ n' < n) ∧
    (∀ b cs', e = ⟨f, .prin⟩ → cs = (color f, b) :: cs' →
      ∃ n', LoFanSum (g.stepFanApp f a) (FL.colorFL g color f)
        ((g.stepFanApp f a).get ⟨g.nodes.length + FL.bn b, .prin⟩) cs' t n' ∧ n' ≤ n)

private theorem FA_sum_depart {g : Net} {d dp : NodeId → Bool} {ty : Endpoint → PortType}
    {f a : NodeId} (c : FA.Ctx g d dp ty f a) {color : NodeId → Nat} {wlab : Endpoint → Label}
    {x x' : Endpoint} (hx : g.Active x) (hneg : epPol g d x = false)
    (hcl : (x.node ≠ f ∧ x.node ≠ a ∧ x' = x) ∨ (x = ⟨a, .aux2⟩ ∧ x' = ⟨g.nodes.length + 3, .prin⟩))
    {acc cs cb inFn t n}
    (hR : RBReach g color wlab (g.get x) acc cs cb inFn)
    (hm : FA_SumMot g color wlab f a (g.get x) cs t n) :
    ∃ n', LoFanSum (g.stepFanApp f a) (FL.colorFL g color f) ((g.stepFanApp f a).get x') cs t n' ∧
      n' ≤ n ∧ (OnLo g color a (g.get x) cs t → n' < n) := by
  have hcl' : (x.node ≠ f ∧ x.node ≠ a) ∨ x = ⟨a, .aux2⟩ := by
    rcases hcl with ⟨h1, h2, _⟩ | ⟨h, _⟩; exact Or.inl ⟨h1, h2⟩; exact Or.inr h
  have hget : (g.stepFanApp f a).get x' = FL.phiFL g.nodes.length f a (g.get x) := by
    rcases hcl with ⟨h1, h2, rfl⟩ | ⟨rfl, rfl⟩
    · exact c.get_old (c.active_old hx h1 h2) hx.1
    · exact c.get_new_prin 3 (by decide)
  obtain ⟨m1, m2, _⟩ := hm acc cb inFn hR
  rw [hget]
  rcases c.get_class hx hneg hcl' with ⟨o1, o2⟩ | hb
  · rw [FL.phi_out o1 o2]; exact m1 o1 o2
  · rw [hb, FL.phi_l1 c.ne]
    obtain ⟨n', hs', hlt⟩ := m2 hb
    exact ⟨n', hs', Nat.le_of_lt hlt, fun _ => hlt⟩

private theorem FA_sum_forward {g : Net} {d dp : NodeId → Bool} {ty : Endpoint → PortType}
    {f a : NodeId} (c : FA.Ctx g d dp ty f a) {color : NodeId → Nat} {wlab : Endpoint → Label}
    {e cs t n} (h : LoFanSum g color e cs t n) : FA_SumMot g color wlab f a e cs t n := by
  induction h with
  | @lam_prin e cs lb body nb hk hp _ ih =>
    intro acc cb inFn hR
    have hR1 := RBSub.lam_prin hR hk hp
    have hxA : g.Active ⟨e.node, .aux2⟩ := c.actK hk (Or.inl rfl) _
    have hneg : epPol g d ⟨e.node, .aux2⟩ = false := by simp [epPol, hk]
    have hlt := c.lt_of_kind hk (by decide)
    refine ⟨fun h1 h2 => ?_, fun he => ?_, fun _ _ he _ => ?_⟩
    · obtain ⟨nb', hsb', hle, hlt'⟩ := FA_sum_depart c hxA hneg (Or.inl ⟨h1, h2, rfl⟩) hR1 ih
      refine ⟨cs.length + nb', .lam_prin ((c.kind_old hlt h1 h2).trans hk) hp hsb', by omega, fun ho => ?_⟩
      cases ho with
      | here h => exact absurd h h2
      | lam_prin _ _ ho' => have := hlt' ho'; omega
      | _ => simp_all
    · have := congrArg Endpoint.node he; simp only at this; rw [this, c.ha] at hk; cases hk
    · have := congrArg Endpoint.node he; simp only at this; rw [this, c.hf] at hk; cases hk
  | @lam_var e cs lv idx hk hp =>
    intro _ _ _ _
    have hlt := c.lt_of_kind hk (by decide)
    refine ⟨fun h1 h2 => ?_, fun he => ?_, fun _ _ he _ => ?_⟩
    · refine ⟨cs.length, .lam_var ((c.kind_old hlt h1 h2).trans hk) hp, Nat.le_refl _, fun ho => ?_⟩
      cases ho with
      | here h => exact absurd h h2
      | _ => simp_all
    · have := congrArg Endpoint.node he; simp only at this; rw [this, c.ha] at hk; cases hk
    · have := congrArg Endpoint.node he; simp only at this; rw [this, c.hf] at hk; cases hk
  | @app_redex e cs la β b ar nh hk hp hh =>
    intro acc cb inFn hR
    have hlt := c.lt_of_kind hk (by decide)
    have hpA : g.Active ⟨e.node, .prin⟩ := c.actK hk (Or.inr (Or.inl rfl)) _
    have hpn : epPol g d ⟨e.node, .prin⟩ = false := by simp [epPol, hk]
    refine ⟨fun h1 h2 => ?_, fun he => ?_, fun _ _ he _ => ?_⟩
    · have hh' := FA_head_depart c hpA hpn (Or.inl ⟨h1, h2, rfl⟩)
        (RBSub.app_fn hR hk hp) hh (FA_head_forward c hh)
      refine ⟨cs.length + nh, .app_redex ((c.kind_old hlt h1 h2).trans hk) hp hh', Nat.le_refl _, fun ho => ?_⟩
      cases ho with
      | here h => exact absurd h h2
      | app_redex _ _ ho' => exact absurd ho' (hh.not_onLoHead_of_app c.ha)
      | app_fn_some _ _ hnl _ _ => simp [LTerm.isLam] at hnl
      | app_fn_none_fn _ _ hnl _ _ => simp [LTerm.isLam] at hnl
      | app_fn_none_arg _ _ hnl _ _ => simp [LTerm.isLam] at hnl
      | _ => simp_all
    · subst he
      have hRf := RBSub.app_fn hR hk hp
      dsimp only at hh hRf
      rw [c.pr'] at hh hRf
      -- `hh` starts at `⟨f, .prin⟩`, so `cs = (color f, b) :: cs'`!
      cases hh with
      | lam_prin hkf _ => simp [c.hf] at hkf
      | fan_aux1 _ hp' _ _ => cases hp'
      | fan_aux2 _ hp' _ _ => cases hp'
      | @fan_prin_false _ col cs' _ _ _ hc hrec =>
        have hh' := (FA_head_forward c (LoFanHead.fan_prin_false c.hf rfl hc hrec) _ cb true hRf).2
          false cs' rfl (by rw [hc])
        refine ⟨cs'.length + nh, ?_, by simp⟩
        refine LoFanSum.fan_prin_bp false c.kind_dr rfl (by rw [FL.colorFL_new]; exact hc) ?_
        dsimp only; rw [c.get_dr false]
        exact .app_redex (c.kind_N false) rfl hh'
      | @fan_prin_true _ col cs' _ _ _ hc hrec =>
        have hh' := (FA_head_forward c (LoFanHead.fan_prin_true c.hf rfl hc hrec) _ cb true hRf).2
          true cs' rfl (by rw [hc])
        refine ⟨cs'.length + nh, ?_, by simp⟩
        refine LoFanSum.fan_prin_bp true c.kind_dr rfl (by rw [FL.colorFL_new]; exact hc) ?_
        dsimp only; rw [c.get_dr true]
        exact .app_redex (c.kind_N true) rfl hh'
    · have := congrArg Endpoint.node he; simp only at this; rw [this, c.hf] at hk; cases hk
  | @app_fn_some e cs la fn ar β nf hk hp hnl hhr hsf ih =>
    intro acc cb inFn hR
    have hlt := c.lt_of_kind hk (by decide)
    have hpA : g.Active ⟨e.node, .prin⟩ := c.actK hk (Or.inr (Or.inl rfl)) _
    have hpn : epPol g d ⟨e.node, .prin⟩ = false := by simp [epPol, hk]
    refine ⟨fun h1 h2 => ?_, fun he => ?_, fun _ _ he _ => ?_⟩
    · obtain ⟨nf', hf', hle, hlt'⟩ := FA_sum_depart c hpA hpn (Or.inl ⟨h1, h2, rfl⟩)
        (RBSub.app_fn hR hk hp) ih
      refine ⟨cs.length + nf', .app_fn_some ((c.kind_old hlt h1 h2).trans hk) hp hnl hhr hf',
        by omega, fun ho => ?_⟩
      cases ho with
      | here h => exact absurd h h2
      | app_redex _ _ _ => simp [LTerm.isLam] at hnl
      | app_fn_some _ _ _ _ ho' => have := hlt' ho'; omega
      | app_fn_none_fn _ _ _ hhr2 _ => rw [hhr] at hhr2; cases hhr2
      | app_fn_none_arg _ _ _ hhr2 _ => rw [hhr] at hhr2; cases hhr2
      | _ => simp_all
    · subst he
      have hRf := RBSub.app_fn hR hk hp
      dsimp only at hsf hRf ih
      rw [c.pr'] at hsf hRf ih
      cases hsf with
      | @fan_prin_false _ col cs' _ _ _ _ hc _ =>
        obtain ⟨nf', hf', hle⟩ := (ih _ cb true hRf).2.2 false cs' rfl (by rw [hc])
        refine ⟨cs'.length + nf', ?_, by simp; omega⟩
        refine LoFanSum.fan_prin_bp false c.kind_dr rfl (by rw [FL.colorFL_new]; exact hc) ?_
        dsimp only; rw [c.get_dr false]
        exact .app_fn_some (c.kind_N false) rfl hnl hhr hf'
      | @fan_prin_true _ col cs' _ _ _ _ hc _ =>
        obtain ⟨nf', hf', hle⟩ := (ih _ cb true hRf).2.2 true cs' rfl (by rw [hc])
        refine ⟨cs'.length + nf', ?_, by simp; omega⟩
        refine LoFanSum.fan_prin_bp true c.kind_dr rfl (by rw [FL.colorFL_new]; exact hc) ?_
        dsimp only; rw [c.get_dr true]
        exact .app_fn_some (c.kind_N true) rfl hnl hhr hf'
      | _ => simp_all [c.hf]
    · have := congrArg Endpoint.node he; simp only at this; rw [this, c.hf] at hk; cases hk
  | @app_fn_none e cs la fn ar nf na hk hp hnl hhr hsf hsa ihf iha =>
    intro acc cb inFn hR
    have hlt := c.lt_of_kind hk (by decide)
    have hpA : g.Active ⟨e.node, .prin⟩ := c.actK hk (Or.inr (Or.inl rfl)) _
    have haA : g.Active ⟨e.node, .aux2⟩ := c.actK hk (Or.inr (Or.inl rfl)) _
    have hpn : epPol g d ⟨e.node, .prin⟩ = false := by simp [epPol, hk]
    have han : epPol g d ⟨e.node, .aux2⟩ = false := by simp [epPol, hk]
    refine ⟨fun h1 h2 => ?_, fun he => ?_, fun _ _ he _ => ?_⟩
    · obtain ⟨nf', hf', hlef, hltf⟩ := FA_sum_depart c hpA hpn (Or.inl ⟨h1, h2, rfl⟩)
        (RBSub.app_fn hR hk hp) ihf
      obtain ⟨na', ha', hlea, hlta⟩ := FA_sum_depart c haA han (Or.inl ⟨h1, h2, rfl⟩)
        (RBSub.app_arg hR hk hp) iha
      refine ⟨cs.length + nf' + na', .app_fn_none ((c.kind_old hlt h1 h2).trans hk) hp hnl hhr hf' ha',
        by omega, fun ho => ?_⟩
      cases ho with
      | here h => exact absurd h h2
      | app_redex _ _ _ => simp [LTerm.isLam] at hnl
      | app_fn_some _ _ _ hhr2 _ => rw [hhr] at hhr2; cases hhr2
      | app_fn_none_fn _ _ _ _ ho' => have := hltf ho'; omega
      | app_fn_none_arg _ _ _ _ ho' => have := hlta ho'; omega
      | _ => simp_all
    · subst he
      have hRf := RBSub.app_fn hR hk hp
      have hRa := RBSub.app_arg hR hk hp
      have hnd := hR.cs_nodup
      dsimp only at hsf hRf ihf hRa iha
      rw [c.pr'] at hsf hRf ihf
      cases hsf with
      | @fan_prin_false _ col cs' _ _ _ _ hc _ =>
        have hnot : color f ∉ cs'.map Prod.fst := by
          rw [hc]; exact (List.nodup_cons.mp hnd).1
        obtain ⟨nf', hf', hlef⟩ := (ihf _ cb true hRf).2.2 false cs' rfl (by rw [hc])
        obtain ⟨na', ha', hlea, _⟩ := FA_sum_depart c haA han (Or.inr ⟨rfl, rfl⟩) hRa iha
        refine ⟨cs'.length + nf' + na', ?_, by simp; omega⟩
        refine LoFanSum.fan_prin_bp false c.kind_dr rfl (by rw [FL.colorFL_new]; exact hc) ?_
        dsimp only; rw [c.get_dr false]
        refine .app_fn_none (c.kind_N false) rfl hnl hhr hf' ?_
        dsimp only; rw [c.get_copy2 false]
        refine LoFanSum.fan_aux_bp false c.kind_da rfl (by rw [FL.colorFL_new]; exact hnot) ?_
        dsimp only; rw [FL.colorFL_new, hc]; exact ha'
      | @fan_prin_true _ col cs' _ _ _ _ hc _ =>
        have hnot : color f ∉ cs'.map Prod.fst := by
          rw [hc]; exact (List.nodup_cons.mp hnd).1
        obtain ⟨nf', hf', hlef⟩ := (ihf _ cb true hRf).2.2 true cs' rfl (by rw [hc])
        obtain ⟨na', ha', hlea, _⟩ := FA_sum_depart c haA han (Or.inr ⟨rfl, rfl⟩) hRa iha
        refine ⟨cs'.length + nf' + na', ?_, by simp; omega⟩
        refine LoFanSum.fan_prin_bp true c.kind_dr rfl (by rw [FL.colorFL_new]; exact hc) ?_
        dsimp only; rw [c.get_dr true]
        refine .app_fn_none (c.kind_N true) rfl hnl hhr hf' ?_
        dsimp only; rw [c.get_copy2 true]
        refine LoFanSum.fan_aux_bp true c.kind_da rfl (by rw [FL.colorFL_new]; exact hnot) ?_
        dsimp only; rw [FL.colorFL_new, hc]; exact ha'
      | _ => simp_all [c.hf]
    · have := congrArg Endpoint.node he; simp only at this; rw [this, c.hf] at hk; cases hk
  | @fan_aux1 e cs t n hk hp hnot _ ih =>
    intro acc cb inFn hR
    have hR1 := RBSub.fan_aux1 hR hk hp hnot
    have hlt := c.lt_of_kind hk (by decide)
    refine ⟨fun h1 h2 => ?_, fun he => ?_, fun _ _ he _ => by rw [he] at hp; cases hp⟩
    · have hpos := (RBReach.active_and_pol_true c.wf c.pol hR).2
      have hde : d e.node = true := by simpa [epPol, hk, hp] using hpos
      have hxA : g.Active ⟨e.node, .prin⟩ := c.actK hk (Or.inr (Or.inr rfl)) _
      have hneg : epPol g d ⟨e.node, .prin⟩ = false := by simp [epPol, hk, hde]
      obtain ⟨n', hs', hle, hlt'⟩ := FA_sum_depart c hxA hneg (Or.inl ⟨h1, h2, rfl⟩) hR1 ih
      refine ⟨n', .fan_aux1 ((c.kind_old hlt h1 h2).trans hk) hp (by rw [FL.colorFL_old hlt]; exact hnot)
        (by rw [FL.colorFL_old hlt]; exact hs'), hle, fun ho => ?_⟩
      cases ho with
      | here h => exact absurd h h2
      | fan_aux1 _ _ _ ho' => exact hlt' ho'
      | _ => simp_all
    · have := congrArg Endpoint.node he; simp only at this; rw [this, c.ha] at hk; cases hk
  | @fan_aux2 e cs t n hk hp hnot _ ih =>
    intro acc cb inFn hR
    have hR1 := RBSub.fan_aux2 hR hk hp hnot
    have hlt := c.lt_of_kind hk (by decide)
    refine ⟨fun h1 h2 => ?_, fun he => ?_, fun _ _ he _ => by rw [he] at hp; cases hp⟩
    · have hpos := (RBReach.active_and_pol_true c.wf c.pol hR).2
      have hde : d e.node = true := by simpa [epPol, hk, hp] using hpos
      have hxA : g.Active ⟨e.node, .prin⟩ := c.actK hk (Or.inr (Or.inr rfl)) _
      have hneg : epPol g d ⟨e.node, .prin⟩ = false := by simp [epPol, hk, hde]
      obtain ⟨n', hs', hle, hlt'⟩ := FA_sum_depart c hxA hneg (Or.inl ⟨h1, h2, rfl⟩) hR1 ih
      refine ⟨n', .fan_aux2 ((c.kind_old hlt h1 h2).trans hk) hp (by rw [FL.colorFL_old hlt]; exact hnot)
        (by rw [FL.colorFL_old hlt]; exact hs'), hle, fun ho => ?_⟩
      cases ho with
      | here h => exact absurd h h2
      | fan_aux2 _ _ _ ho' => exact hlt' ho'
      | _ => simp_all
    · have := congrArg Endpoint.node he; simp only at this; rw [this, c.ha] at hk; cases hk
  | @fan_prin_false e col cs t n hk hp hc _ ih =>
    intro acc cb inFn hR
    have hR1 := RBSub.fan_prin_false hR hk hp hc
    have hlt := c.lt_of_kind hk (by decide)
    refine ⟨fun h1 h2 => ?_, fun he => ?_, fun b cs' he hcs => ?_⟩
    · have hpos := (RBReach.active_and_pol_true c.wf c.pol hR).2
      have hde : d e.node = false := by
        unfold epPol at hpos; rw [hk, hp] at hpos; revert hpos; cases d e.node <;> simp
      have hxA : g.Active ⟨e.node, .aux1⟩ := c.actK hk (Or.inr (Or.inr rfl)) _
      have hneg : epPol g d ⟨e.node, .aux1⟩ = false := by simp [epPol, hk, hde]
      obtain ⟨n', hs', hle, hlt'⟩ := FA_sum_depart c hxA hneg (Or.inl ⟨h1, h2, rfl⟩) hR1 ih
      refine ⟨n', .fan_prin_false ((c.kind_old hlt h1 h2).trans hk) hp (by rw [FL.colorFL_old hlt]; exact hc) hs',
        hle, fun ho => ?_⟩
      cases ho with
      | here h => exact absurd h h2
      | fan_prin_false _ _ _ ho' => exact hlt' ho'
      | _ => simp_all
    · have := congrArg Endpoint.node he; simp only at this; rw [this, c.ha] at hk; cases hk
    · subst he
      simp only [List.cons.injEq, Prod.mk.injEq] at hcs
      obtain ⟨⟨_, rfl⟩, rfl⟩ := hcs
      rw [c.get_copy_prin false]
      obtain ⟨o1, o2⟩ := c.faux_target_out false
      obtain ⟨n', hs', hle, _⟩ := (ih _ cb inFn hR1).1 o1 o2
      exact ⟨n', hs', hle⟩
  | @fan_prin_true e col cs t n hk hp hc _ ih =>
    intro acc cb inFn hR
    have hR1 := RBSub.fan_prin_true hR hk hp hc
    have hlt := c.lt_of_kind hk (by decide)
    refine ⟨fun h1 h2 => ?_, fun he => ?_, fun b cs' he hcs => ?_⟩
    · have hpos := (RBReach.active_and_pol_true c.wf c.pol hR).2
      have hde : d e.node = false := by
        unfold epPol at hpos; rw [hk, hp] at hpos; revert hpos; cases d e.node <;> simp
      have hxA : g.Active ⟨e.node, .aux2⟩ := c.actK hk (Or.inr (Or.inr rfl)) _
      have hneg : epPol g d ⟨e.node, .aux2⟩ = false := by simp [epPol, hk, hde]
      obtain ⟨n', hs', hle, hlt'⟩ := FA_sum_depart c hxA hneg (Or.inl ⟨h1, h2, rfl⟩) hR1 ih
      refine ⟨n', .fan_prin_true ((c.kind_old hlt h1 h2).trans hk) hp (by rw [FL.colorFL_old hlt]; exact hc) hs',
        hle, fun ho => ?_⟩
      cases ho with
      | here h => exact absurd h h2
      | fan_prin_true _ _ _ ho' => exact hlt' ho'
      | _ => simp_all
    · have := congrArg Endpoint.node he; simp only at this; rw [this, c.ha] at hk; cases hk
    · subst he
      simp only [List.cons.injEq, Prod.mk.injEq] at hcs
      obtain ⟨⟨_, rfl⟩, rfl⟩ := hcs
      rw [c.get_copy_prin true]
      obtain ⟨o1, o2⟩ := c.faux_target_out true
      obtain ⟨n', hs', hle, _⟩ := (ih _ cb inFn hR1).1 o1 o2
      exact ⟨n', hs', hle⟩

/-- `stepFanApp f a` strictly decreases `Ψ` whenever `a` lies on the LO-prefix (`OnLo ... a`). -/
theorem LoFanSum.stepFanApp_lt {g : Net} {K : Nat} {d dp : NodeId → Bool}
    {ty : Endpoint → PortType} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {u : LTerm} {Done : List Label} {f a : NodeId} {Ψ : Nat}
    (hs : EAL1State g K d dp ty color wlab u Done)
    (hact : g.isActivePair f a = true) (hf : g.kindOf f = .fan) (ha : g.kindOf a = .app)
    (hsum : LoFanSum g color (g.get ⟨0, .prin⟩) [] u Ψ)
    (hon : OnLo g color a (g.get ⟨0, .prin⟩) [] u) :
    ∃ Ψ', LoFanSum (g.stepFanApp f a) (FL.colorFL g color f) ((g.stepFanApp f a).get ⟨0, .prin⟩) [] u Ψ' ∧
      Ψ' < Ψ := by
  have hne : f ≠ a := by
    unfold Net.isActivePair at hact; simp only [Bool.and_eq_true, bne_iff_ne] at hact; exact hact.1.1.1
  have hpr : g.get ⟨f, .prin⟩ = ⟨a, .prin⟩ := by
    unfold Net.isActivePair at hact; simp only [Bool.and_eq_true, beq_iff_eq] at hact; exact hact.1.1.2
  have hdf : d f = false := by
    have hlt : f < g.nodes.length := hs.wf.active_of_kindOf_ne_dead (by rw [hf]; decide)
    have h1 := hs.pol ⟨f, .prin⟩ ⟨hlt, by simp [hf, NodeKind.hasPort]⟩
    rw [hpr] at h1; simp only [epPol, hf, ha] at h1
    cases hd : d f <;> simp [hd] at h1; rfl
  let c : FA.Ctx g d dp ty f a := ⟨hs.wf, hs.pol, hs.typed, hf, ha, hne, hpr, hdf⟩
  obtain ⟨Ψ', hsum', _, hlt⟩ := FA_sum_depart (wlab := wlab) c c.rootA c.root_neg
    (Or.inl ⟨c.root_ne_f, c.root_ne_a, rfl⟩) RBSub.refl (FA_sum_forward (wlab := wlab) c hsum)
  exact ⟨Ψ', hsum', hlt hon⟩

end LoFA

/-! ## Section 5: Needed-Redex Walk Depth Bound and Classification -/

/-- Exact walk-depth budget as a function of `K`, whether we just pushed a `fan+`,
current fan-stack length `csLen`, and `t.loSize`. -/
def walkBound (K : Nat) (pushed : Bool) (csLen : Nat) (lo : Nat) : Nat :=
  (if pushed then K - csLen else csLen + K) + 1 + (2 * K + 1) * (lo - 1)

/-- Exact classification of the result returned by `findRedexAux` on an `EAL1State`. -/
def FindRedexResult (g : Net) (d : NodeId → Bool) (color : NodeId → Nat)
    (wlab : Endpoint → Label) (e : Endpoint) (cs : List (Nat × Bool)) (t : LTerm) :
    Option (NodeId × NodeId) → Prop
  | none =>
      t.headRedexLabel = none
  | some (uNode, vNode) =>
      g.isActivePair uNode vNode = true ∧
      -- Case 1: `@-λ` active pair (matches `t.headRedexLabel` and `uNode` is `RBReach`-reachable)
      ((g.kindOf uNode = .app ∧ g.kindOf vNode = .lam ∧
        t.headRedexLabel = some (wlab ⟨uNode, .prin⟩) ∧
        ∃ acc_a cs_a cb_a inFn_a, RBReach g color wlab ⟨uNode, .aux1⟩ acc_a cs_a cb_a inFn_a) ∨
      -- Case 2: `@-Δ-` active pair on LO-prefix
       (g.kindOf uNode = .app ∧ g.kindOf vNode = .fan ∧ d vNode = false ∧
        OnLo g color uNode e cs t) ∨
      -- Case 3: `Δ+-λ` active pair on LO-prefix
       (g.kindOf uNode = .fan ∧ d uNode = true ∧ g.kindOf vNode = .lam ∧
        OnLo g color uNode e cs t) ∨
      -- Case 4: `Δ+-Δ-` active pair
       (g.kindOf uNode = .fan ∧ d uNode = true ∧ g.kindOf vNode = .fan ∧ d vNode = false))

/-- Helper: if `g.get ⟨nd, .prin⟩` has port `.prin` and kind `.lam` or `.fan`, and `nd` has kind
`.app` or `.fan`, then `(nd, (g.get ⟨nd, .prin⟩).node)` is an active pair in `g`. -/
private theorem isActivePair_of_prin_target {g : Net} (hWF : g.WellFormed) {nd : NodeId}
    (hk1 : g.kindOf nd = .app ∨ g.kindOf nd = .fan)
    (hp2 : (g.get ⟨nd, .prin⟩).port = .prin)
    (hk2 : g.kindOf (g.get ⟨nd, .prin⟩).node = .lam ∨ g.kindOf (g.get ⟨nd, .prin⟩).node = .fan) :
    g.isActivePair nd (g.get ⟨nd, .prin⟩).node = true := by
  have hlt : nd < g.nodes.length :=
    hWF.active_of_kindOf_ne_dead (by rcases hk1 with h | h <;> rw [h] <;> decide)
  have hA : g.Active ⟨nd, .prin⟩ := ⟨hlt, by rcases hk1 with h | h <;> simp [h, NodeKind.hasPort]⟩
  have hpr1 : g.get ⟨nd, .prin⟩ = ⟨(g.get ⟨nd, .prin⟩).node, .prin⟩ := by
    cases h : g.get ⟨nd, .prin⟩; simp only [h] at hp2; rw [hp2]
  have hne : nd ≠ (g.get ⟨nd, .prin⟩).node := fun heq => by
    have : g.get ⟨nd, .prin⟩ = ⟨nd, .prin⟩ := by rw [hpr1, ← heq]
    exact hWF.no_self_loop ⟨nd, .prin⟩ hA this
  have hpr2 : g.get ⟨(g.get ⟨nd, .prin⟩).node, .prin⟩ = ⟨nd, .prin⟩ := by
    rw [← hpr1, hWF.symm _ hA]
  unfold Net.isActivePair
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  refine ⟨⟨⟨hne, hpr1⟩, hpr2⟩, ?_⟩
  unfold stepPair
  rcases hk1 with h1 | h1 <;> rcases hk2 with h2 | h2 <;> simp [h1, h2]

/-- Helper: a `+`-polarity `.prin` endpoint in a `PolNet` must be `.lam` or `.fan` (with `d = false`). -/
private theorem kind_of_pos_prin {g : Net} {d : NodeId → Bool} {e : Endpoint}
    (hpol : epPol g d e = true) (hp : e.port = .prin) :
    g.kindOf e.node = .lam ∨ (g.kindOf e.node = .fan ∧ d e.node = false) := by
  unfold epPol at hpol
  rw [hp] at hpol
  cases hk : g.kindOf e.node with
  | lam => exact Or.inl rfl
  | fan =>
    simp only [hk, Bool.not_eq_true'] at hpol
    exact Or.inr ⟨rfl, hpol⟩
  | root => simp [hk] at hpol
  | app => simp [hk] at hpol
  | era => simp [hk] at hpol
  | dead => simp [hk] at hpol

/-- When an `@`'s function child reads back as `.lam β b` but is NOT directly `lam.prin` or
`fan-.prin`, `findRedexAux` immediately follows `fan+` nodes and hits an active `Δ+-λ` or `Δ+-Δ-`
pair within `≤ K - cs.length` steps! -/
private theorem findRedex_of_lam_not_prin {g : Net} {K : Nat} {d dp : NodeId → Bool}
    {ty : Endpoint → PortType} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {u₀ : LTerm} {Done : List Label}
    (hs : EAL1State g K d dp ty color wlab u₀ Done) :
    ∀ {e acc cs bs t β b cb inFn},
      bs = eraseBinders cb →
      RBReach g color wlab e acc cs cb inFn →
      (cs.map Prod.fst).Nodup →
      (∀ c ∈ cs.map Prod.fst, c < K) →
      LReadbackIn g color wlab e acc cs bs t →
      t = .lam β b →
      ¬ ((g.kindOf e.node = .lam ∨ g.kindOf e.node = .fan) ∧ e.port = .prin) →
      ∃ depth uNode vNode,
        FindRedexDepth g depth (cb.map Prod.fst) e (cs.map Prod.snd) (some (uNode, vNode)) ∧
        depth ≤ K - cs.length ∧
        g.isActivePair uNode vNode = true ∧
        ((g.kindOf uNode = .fan ∧ d uNode = true ∧ g.kindOf vNode = .lam ∧
            OnLoHead g color uNode e cs) ∨
         (g.kindOf uNode = .fan ∧ d uNode = true ∧ g.kindOf vNode = .fan ∧ d vNode = false)) := by
  intro e acc cs bs t β b cb inFn hbs hR hnd hcs hrb ht hnp
  induction hrb generalizing cb inFn with
  | @lam_prin e acc cs binders body hk hp _ _ =>
    exact absurd ⟨Or.inl hk, hp⟩ hnp
  | lam_var _ _ _ => cases ht
  | app _ _ _ _ _ _ => cases ht
  | @fan_prin_false e acc col cs binders u hk hp _ _ _ =>
    exact absurd ⟨Or.inr hk, hp⟩ hnp
  | @fan_prin_true e acc col cs binders u hk hp _ _ _ =>
    exact absurd ⟨Or.inr hk, hp⟩ hnp
  | @fan_aux1 e acc cs binders u hk hp hnot _ ih =>
    subst hbs
    have hnd' : (((color e.node, false) :: cs).map Prod.fst).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
    have hcs' : ∀ c ∈ ((color e.node, false) :: cs).map Prod.fst, c < K := by
      intro c hc; rcases List.mem_cons.mp hc with rfl | hc'; exact hs.color_lt _ hk; exact hcs c hc'
    have hcs_lt : cs.length < K := by
      have := nodup_lt_length_le hnd' hcs'; simp at this; omega
    have hpos := (RBReach.active_and_pol_true hs.wf hs.pol hR).2
    have hde : d e.node = true := by simpa [epPol, hk, hp] using hpos
    have hR1 := RBSub.fan_aux1 hR hk hp hnot
    by_cases hact : (g.get ⟨e.node, .prin⟩).port = .prin ∧
        g.isActivePair e.node (g.get ⟨e.node, .prin⟩).node = true
    · refine ⟨1, e.node, (g.get ⟨e.node, .prin⟩).node,
        .fan_aux1_active (d := 0) hk hp hact.1 hact.2, by omega, hact.2, ?_⟩
      have ht_pos := (RBReach.active_and_pol_true hs.wf hs.pol hR1).2
      rcases kind_of_pos_prin ht_pos hact.1 with hkl | ⟨hkf, hdf⟩
      · exact Or.inl ⟨hk, hde, hkl, .here rfl⟩
      · exact Or.inr ⟨hk, hde, hkf, hdf⟩
    · have hnp' : ¬ ((g.kindOf (g.get ⟨e.node, .prin⟩).node = .lam ∨
          g.kindOf (g.get ⟨e.node, .prin⟩).node = .fan) ∧ (g.get ⟨e.node, .prin⟩).port = .prin) := by
        rintro ⟨hk2, hp2⟩
        exact hact ⟨hp2, isActivePair_of_prin_target hs.wf (Or.inr hk) hp2 hk2⟩
      obtain ⟨dp', uN, vN, hfd, hle, hact', hcls⟩ := ih rfl hR1 hnd' hcs' ht hnp'
      refine ⟨dp' + 1, uN, vN, .fan_aux1_step hk hp hact hfd, by simp at hle; omega, hact', ?_⟩
      rcases hcls with ⟨h1, h2, h3, ho⟩ | h4
      · exact Or.inl ⟨h1, h2, h3, .fan_aux1 hk hp hnot ho⟩
      · exact Or.inr h4
  | @fan_aux2 e acc cs binders u hk hp hnot _ ih =>
    subst hbs
    have hnd' : (((color e.node, true) :: cs).map Prod.fst).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
    have hcs' : ∀ c ∈ ((color e.node, true) :: cs).map Prod.fst, c < K := by
      intro c hc; rcases List.mem_cons.mp hc with rfl | hc'; exact hs.color_lt _ hk; exact hcs c hc'
    have hcs_lt : cs.length < K := by
      have := nodup_lt_length_le hnd' hcs'; simp at this; omega
    have hpos := (RBReach.active_and_pol_true hs.wf hs.pol hR).2
    have hde : d e.node = true := by simpa [epPol, hk, hp] using hpos
    have hR1 := RBSub.fan_aux2 hR hk hp hnot
    by_cases hact : (g.get ⟨e.node, .prin⟩).port = .prin ∧
        g.isActivePair e.node (g.get ⟨e.node, .prin⟩).node = true
    · refine ⟨1, e.node, (g.get ⟨e.node, .prin⟩).node,
        .fan_aux2_active (d := 0) hk hp hact.1 hact.2, by omega, hact.2, ?_⟩
      have ht_pos := (RBReach.active_and_pol_true hs.wf hs.pol hR1).2
      rcases kind_of_pos_prin ht_pos hact.1 with hkl | ⟨hkf, hdf⟩
      · exact Or.inl ⟨hk, hde, hkl, .here rfl⟩
      · exact Or.inr ⟨hk, hde, hkf, hdf⟩
    · have hnp' : ¬ ((g.kindOf (g.get ⟨e.node, .prin⟩).node = .lam ∨
          g.kindOf (g.get ⟨e.node, .prin⟩).node = .fan) ∧ (g.get ⟨e.node, .prin⟩).port = .prin) := by
        rintro ⟨hk2, hp2⟩
        exact hact ⟨hp2, isActivePair_of_prin_target hs.wf (Or.inr hk) hp2 hk2⟩
      obtain ⟨dp', uN, vN, hfd, hle, hact', hcls⟩ := ih rfl hR1 hnd' hcs' ht hnp'
      refine ⟨dp' + 1, uN, vN, .fan_aux2_step hk hp hact hfd, by simp at hle; omega, hact', ?_⟩
      rcases hcls with ⟨h1, h2, h3, ho⟩ | h4
      · exact Or.inl ⟨h1, h2, h3, .fan_aux2 hk hp hnot ho⟩
      · exact Or.inr h4

/-- General needed-redex walk depth bound & classification by induction on `LReadbackIn`. -/
theorem findRedex_of_readback {g : Net} {K : Nat} {d dp : NodeId → Bool}
    {ty : Endpoint → PortType} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {u₀ : LTerm} {Done : List Label}
    (hs : EAL1State g K d dp ty color wlab u₀ Done) :
    ∀ {e acc cs bs t cb inFn},
      bs = eraseBinders cb →
      RBReach g color wlab e acc cs cb inFn →
      (cs.map Prod.fst).Nodup →
      (∀ c ∈ cs.map Prod.fst, c < K) →
      LReadbackIn g color wlab e acc cs bs t →
      ∀ (pushed : Bool),
        (pushed = true → ¬ (g.kindOf e.node = .fan ∧ e.port = .prin)) →
        ∃ depth res,
          FindRedexDepth g depth (cb.map Prod.fst) e (cs.map Prod.snd) res ∧
          depth ≤ walkBound K pushed cs.length t.loSize ∧
          FindRedexResult g d color wlab e cs t res := by
  intro e acc cs bs t cb inFn hbs hR hnd hcs hrb
  induction hrb generalizing cb inFn with
  | @lam_prin e acc cs binders b hk hp _ ih =>
    intro pushed _
    subst hbs
    have hcs_le : cs.length ≤ K := by simpa using nodup_lt_length_le hnd hcs
    have hb_pos : 1 ≤ b.loSize := LTerm.loSize_pos b
    have hR1 := RBSub.lam_prin hR hk hp
    obtain ⟨db, res, hfd, hle, hcls⟩ :=
      ih (cb := (e.node, cs) :: cb) rfl hR1 hnd hcs false (by intro h; cases h)
    have hmul : (2 * K + 1) * b.loSize = (2 * K + 1) * (b.loSize - 1) + (2 * K + 1) := by
      conv_lhs => rw [show b.loSize = (b.loSize - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
    refine ⟨db + 1, res, .lam_prin hk hp hfd, ?_, ?_⟩
    · simp only [walkBound, LTerm.loSize, Nat.add_sub_cancel_left] at hle ⊢
      cases pushed <;> simp at hle ⊢ <;> omega
    · cases res with
      | none => exact hcls
      | some p =>
        rcases p with ⟨uN, vN⟩
        refine ⟨hcls.1, ?_⟩
        rcases hcls.2 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, ho⟩ | ⟨h1, h2, h3, ho⟩ | h4
        · exact Or.inl ⟨h1, h2, h3, h4⟩
        · exact Or.inr (Or.inl ⟨h1, h2, h3, .lam_prin hk hp ho⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, .lam_prin hk hp ho⟩))
        · exact Or.inr (Or.inr (Or.inr h4))
  | @lam_var e acc cs binders idx hk hp hlu =>
    intro pushed _
    subst hbs
    have hmem : e.node ∈ cb.map Prod.fst := by
      have h1 := lookupBinder_some_imp_mem hlu
      simpa [eraseBinders, List.map_map] using h1
    refine ⟨1, none, .lam_var (d := 0) hk hp hmem, ?_, rfl⟩
    simp only [walkBound, LTerm.loSize]; cases pushed <;> simp
  | @app e acc cs binders fTerm aTerm hk hp hrf hra ihf iha =>
    intro pushed _
    subst hbs
    have hcs_le : cs.length ≤ K := by simpa using nodup_lt_length_le hnd hcs
    have hRf := RBSub.app_fn hR hk hp
    have hRa := RBSub.app_arg hR hk hp
    by_cases hact : (g.get ⟨e.node, .prin⟩).port = .prin ∧
        g.isActivePair e.node (g.get ⟨e.node, .prin⟩).node = true
    · refine ⟨1, some (e.node, (g.get ⟨e.node, .prin⟩).node),
        .app_active (d := 0) hk hp hact.1 hact.2, ?_, hact.2, ?_⟩
      · simp only [walkBound]; cases pushed <;> simp <;> omega
      · have ht_pos := (RBReach.active_and_pol_true hs.wf hs.pol hRf).2
        rcases kind_of_pos_prin ht_pos hact.1 with hkl | ⟨hkf, hdf⟩
        · -- `fn` is `.lam.prin`, so `fTerm = .lam (wlab ⟨e.node, .prin⟩) b`!
          cases hrf with
          | lam_prin _ _ _ =>
            have he_eq : e = ⟨e.node, .aux1⟩ := by cases e; simp only at hp; subst hp; rfl
            exact Or.inl ⟨hk, hkl, rfl, acc, cs, cb, inFn, he_eq ▸ hR⟩
          | lam_var _ hp2 _ => rw [hact.1] at hp2; cases hp2
          | _ => simp_all
        · exact Or.inr (Or.inl ⟨hk, hkf, hdf, .here rfl⟩)
    · -- Not directly active at `@`!
      cases hf : fTerm with
      | lam β b =>
        subst hf
        have hnp : ¬ ((g.kindOf (g.get ⟨e.node, .prin⟩).node = .lam ∨
            g.kindOf (g.get ⟨e.node, .prin⟩).node = .fan) ∧ (g.get ⟨e.node, .prin⟩).port = .prin) := by
          rintro ⟨hk2, hp2⟩
          exact hact ⟨hp2, isActivePair_of_prin_target hs.wf (Or.inl hk) hp2 hk2⟩
        obtain ⟨dh, uN, vN, hfd, hle, hact', hcls⟩ :=
          findRedex_of_lam_not_prin hs rfl hRf hnd hcs hrf rfl hnp
        refine ⟨dh + 1, some (uN, vN), .app_fn_some hk hp hact hfd, ?_, hact', ?_⟩
        · simp only [walkBound, LTerm.loSize]
          cases pushed <;> simp <;> omega
        · rcases hcls with ⟨h1, h2, h3, ho⟩ | h4
          · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, .app_redex hk hp ho⟩))
          · exact Or.inr (Or.inr (Or.inr h4))
      | var lf idx =>
        subst hf
        have hnp_fan : ¬ (g.kindOf (g.get ⟨e.node, .prin⟩).node = .fan ∧
            (g.get ⟨e.node, .prin⟩).port = .prin) := by
          rintro ⟨hk2, hp2⟩
          exact hact ⟨hp2, isActivePair_of_prin_target hs.wf (Or.inl hk) hp2 (Or.inr hk2)⟩
        obtain ⟨df, resf, hfdf, hlef, hclsf⟩ := ihf rfl hRf hnd hcs true (fun _ => hnp_fan)
        cases resf with
        | some p =>
          rcases p with ⟨uN, vN⟩
          refine ⟨df + 1, some (uN, vN), .app_fn_some hk hp hact hfdf, ?_, hclsf.1, ?_⟩
          · have ha_pos := LTerm.loSize_pos aTerm
            have hmul : (2 * K + 1) * (1 + aTerm.loSize) ≥ 2 * K + 1 := by
              have h1 := Nat.mul_le_mul_left (2 * K + 1) (show 1 ≤ 1 + aTerm.loSize by omega)
              rw [Nat.mul_one] at h1; exact h1
            simp only [walkBound, LTerm.loSize, LTerm.headRedexLabel] at hlef ⊢
            cases pushed <;> simp at hlef ⊢ <;> omega
          · rcases hclsf.2 with ⟨_, _, hhr, _⟩ | ⟨h1, h2, h3, ho⟩ | ⟨h1, h2, h3, ho⟩ | h4
            · simp [LTerm.headRedexLabel] at hhr
            · exact Or.inr (Or.inl ⟨h1, h2, h3, .app_fn_none_fn hk hp rfl rfl ho⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, .app_fn_none_fn hk hp rfl rfl ho⟩))
            · exact Or.inr (Or.inr (Or.inr h4))
        | none =>
          obtain ⟨da, resa, hfda, hlea, hclsa⟩ := iha rfl hRa hnd hcs false (by intro h; cases h)
          have hfd_max : FindRedexDepth g (max df da + 1) (cb.map Prod.fst) e (cs.map Prod.snd) resa :=
            .app_fn_none hk hp hact (hfdf.mono (Nat.le_max_left df da)) (hfda.mono (Nat.le_max_right df da))
          have ha_pos := LTerm.loSize_pos aTerm
          have hmul : (2 * K + 1) * (1 + aTerm.loSize) =
              (2 * K + 1) * (aTerm.loSize - 1) + 2 * (2 * K + 1) := by
            have h1 : 1 + aTerm.loSize = (aTerm.loSize - 1) + 2 := by omega
            rw [h1, Nat.mul_add]
            omega
          refine ⟨max df da + 1, resa, hfd_max, ?_, ?_⟩
          · simp only [walkBound, LTerm.loSize, LTerm.headRedexLabel] at hlef hlea ⊢
            cases pushed <;> simp at hlef hlea ⊢ <;> omega
          · cases resa with
            | none => simpa [FindRedexResult, LTerm.headRedexLabel] using hclsa
            | some p =>
              rcases p with ⟨uN, vN⟩
              refine ⟨hclsa.1, ?_⟩
              rcases hclsa.2 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, ho⟩ | ⟨h1, h2, h3, ho⟩ | h4
              · exact Or.inl ⟨h1, h2, by simpa [LTerm.headRedexLabel] using h3, h4⟩
              · exact Or.inr (Or.inl ⟨h1, h2, h3, .app_fn_none_arg hk hp rfl rfl ho⟩)
              · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, .app_fn_none_arg hk hp rfl rfl ho⟩))
              · exact Or.inr (Or.inr (Or.inr h4))
      | app lf f₁ f₂ =>
        subst hf
        have hnp_fan : ¬ (g.kindOf (g.get ⟨e.node, .prin⟩).node = .fan ∧
            (g.get ⟨e.node, .prin⟩).port = .prin) := by
          rintro ⟨hk2, hp2⟩
          exact hact ⟨hp2, isActivePair_of_prin_target hs.wf (Or.inl hk) hp2 (Or.inr hk2)⟩
        obtain ⟨df, resf, hfdf, hlef, hclsf⟩ := ihf rfl hRf hnd hcs true (fun _ => hnp_fan)
        have hf_pos := LTerm.loSize_pos (LTerm.app lf f₁ f₂)
        have ha_pos := LTerm.loSize_pos aTerm
        cases resf with
        | some p =>
          rcases p with ⟨uN, vN⟩
          refine ⟨df + 1, some (uN, vN), .app_fn_some hk hp hact hfdf, ?_, hclsf.1, ?_⟩
          · have hlo_ge : (LTerm.app lf f₁ f₂).loSize ≤
                (LTerm.app acc (LTerm.app lf f₁ f₂) aTerm).loSize - 1 := by
              simp only [LTerm.loSize]; split <;> omega
            have hmul : (2 * K + 1) * ((LTerm.app lf f₁ f₂).loSize - 1) + (2 * K + 1) ≤
                (2 * K + 1) * ((LTerm.app acc (LTerm.app lf f₁ f₂) aTerm).loSize - 1) := by
              have h1 : (LTerm.app lf f₁ f₂).loSize - 1 + 1 ≤
                  (LTerm.app acc (LTerm.app lf f₁ f₂) aTerm).loSize - 1 := by omega
              calc (2 * K + 1) * ((LTerm.app lf f₁ f₂).loSize - 1) + (2 * K + 1)
                  = (2 * K + 1) * ((LTerm.app lf f₁ f₂).loSize - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
                _ ≤ (2 * K + 1) * ((LTerm.app acc (LTerm.app lf f₁ f₂) aTerm).loSize - 1) :=
                    Nat.mul_le_mul_left _ h1
            simp only [walkBound] at hlef ⊢
            cases pushed <;> simp at hlef ⊢ <;> omega
          · rcases hclsf.2 with ⟨h1, h2, hhr, h4⟩ | ⟨h1, h2, h3, ho⟩ | ⟨h1, h2, h3, ho⟩ | h4
            · exact Or.inl ⟨h1, h2, by simp [LTerm.headRedexLabel, hhr], h4⟩
            · cases hhr : (LTerm.app lf f₁ f₂).headRedexLabel with
              | some β => exact Or.inr (Or.inl ⟨h1, h2, h3, .app_fn_some hk hp rfl hhr ho⟩)
              | none => exact Or.inr (Or.inl ⟨h1, h2, h3, .app_fn_none_fn hk hp rfl hhr ho⟩)
            · cases hhr : (LTerm.app lf f₁ f₂).headRedexLabel with
              | some β => exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, .app_fn_some hk hp rfl hhr ho⟩))
              | none => exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, .app_fn_none_fn hk hp rfl hhr ho⟩))
            · exact Or.inr (Or.inr (Or.inr h4))
        | none =>
          have hhr : (LTerm.app lf f₁ f₂).headRedexLabel = none := hclsf
          obtain ⟨da, resa, hfda, hlea, hclsa⟩ := iha rfl hRa hnd hcs false (by intro h; cases h)
          have hfd_max : FindRedexDepth g (max df da + 1) (cb.map Prod.fst) e (cs.map Prod.snd) resa :=
            .app_fn_none hk hp hact (hfdf.mono (Nat.le_max_left df da)) (hfda.mono (Nat.le_max_right df da))
          have hmul_f : (2 * K + 1) * ((LTerm.app lf f₁ f₂).loSize - 1) + (2 * K + 1) ≤
              (2 * K + 1) * ((LTerm.app lf f₁ f₂).loSize + aTerm.loSize) := by
            have h1 : ((LTerm.app lf f₁ f₂).loSize - 1) + 1 ≤
                (LTerm.app lf f₁ f₂).loSize + aTerm.loSize := by omega
            calc (2 * K + 1) * ((LTerm.app lf f₁ f₂).loSize - 1) + (2 * K + 1)
                = (2 * K + 1) * ((LTerm.app lf f₁ f₂).loSize - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
              _ ≤ (2 * K + 1) * ((LTerm.app lf f₁ f₂).loSize + aTerm.loSize) :=
                  Nat.mul_le_mul_left _ h1
          have hmul_a : (2 * K + 1) * (aTerm.loSize - 1) + 2 * (2 * K + 1) ≤
              (2 * K + 1) * ((LTerm.app lf f₁ f₂).loSize + aTerm.loSize) := by
            have h1 : (aTerm.loSize - 1) + 2 ≤ (LTerm.app lf f₁ f₂).loSize + aTerm.loSize := by omega
            calc (2 * K + 1) * (aTerm.loSize - 1) + 2 * (2 * K + 1)
                = (2 * K + 1) * ((aTerm.loSize - 1) + 2) := by
                    rw [Nat.mul_comm 2 (2 * K + 1), ← Nat.mul_add]
              _ ≤ (2 * K + 1) * ((LTerm.app lf f₁ f₂).loSize + aTerm.loSize) :=
                  Nat.mul_le_mul_left _ h1
          have hsub : 1 + (LTerm.app lf f₁ f₂).loSize + aTerm.loSize - 1 =
              (LTerm.app lf f₁ f₂).loSize + aTerm.loSize := by omega
          refine ⟨max df da + 1, resa, hfd_max, ?_, ?_⟩
          · simp only [walkBound, LTerm.loSize, hhr, hsub] at hlef hlea ⊢
            cases pushed <;> simp at hlef hlea ⊢ <;> omega
          · cases resa with
            | none => simp [FindRedexResult, LTerm.headRedexLabel, hhr]; exact hclsa
            | some p =>
              rcases p with ⟨uN, vN⟩
              refine ⟨hclsa.1, ?_⟩
              rcases hclsa.2 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, ho⟩ | ⟨h1, h2, h3, ho⟩ | h4
              · exact Or.inl ⟨h1, h2, by simp [LTerm.headRedexLabel, hhr, h3], h4⟩
              · exact Or.inr (Or.inl ⟨h1, h2, h3, .app_fn_none_arg hk hp rfl hhr ho⟩)
              · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, .app_fn_none_arg hk hp rfl hhr ho⟩))
              · exact Or.inr (Or.inr (Or.inr h4))
  | @fan_aux1 e acc cs binders u hk hp hnot _ ih =>
    intro pushed _
    subst hbs
    have hnd' : (((color e.node, false) :: cs).map Prod.fst).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
    have hcs' : ∀ c ∈ ((color e.node, false) :: cs).map Prod.fst, c < K := by
      intro c hc; rcases List.mem_cons.mp hc with rfl | hc'; exact hs.color_lt _ hk; exact hcs c hc'
    have hcs_lt : cs.length < K := by
      have := nodup_lt_length_le hnd' hcs'; simp at this; omega
    have hpos := (RBReach.active_and_pol_true hs.wf hs.pol hR).2
    have hde : d e.node = true := by simpa [epPol, hk, hp] using hpos
    have hR1 := RBSub.fan_aux1 hR hk hp hnot
    by_cases hact : (g.get ⟨e.node, .prin⟩).port = .prin ∧
        g.isActivePair e.node (g.get ⟨e.node, .prin⟩).node = true
    · refine ⟨1, some (e.node, (g.get ⟨e.node, .prin⟩).node),
        .fan_aux1_active (d := 0) hk hp hact.1 hact.2, ?_, hact.2, ?_⟩
      · simp only [walkBound]; cases pushed <;> simp <;> omega
      · have ht_pos := (RBReach.active_and_pol_true hs.wf hs.pol hR1).2
        rcases kind_of_pos_prin ht_pos hact.1 with hkl | ⟨hkf, hdf⟩
        · exact Or.inr (Or.inr (Or.inl ⟨hk, hde, hkl, .here rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hk, hde, hkf, hdf⟩))
    · have hnp' : ¬ (g.kindOf (g.get ⟨e.node, .prin⟩).node = .fan ∧
          (g.get ⟨e.node, .prin⟩).port = .prin) := by
        rintro ⟨hk2, hp2⟩
        exact hact ⟨hp2, isActivePair_of_prin_target hs.wf (Or.inr hk) hp2 (Or.inr hk2)⟩
      obtain ⟨dp', res, hfd, hle, hcls⟩ := ih rfl hR1 hnd' hcs' true (fun _ => hnp')
      refine ⟨dp' + 1, res, .fan_aux1_step hk hp hact hfd, ?_, ?_⟩
      · simp only [walkBound, List.length_cons] at hle ⊢
        cases pushed <;> simp at hle ⊢ <;> omega
      · cases res with
        | none => exact hcls
        | some p =>
          rcases p with ⟨uN, vN⟩
          refine ⟨hcls.1, ?_⟩
          rcases hcls.2 with h1 | ⟨h1, h2, h3, ho⟩ | ⟨h1, h2, h3, ho⟩ | h4
          · exact Or.inl h1
          · exact Or.inr (Or.inl ⟨h1, h2, h3, .fan_aux1 hk hp hnot ho⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, .fan_aux1 hk hp hnot ho⟩))
          · exact Or.inr (Or.inr (Or.inr h4))
  | @fan_aux2 e acc cs binders u hk hp hnot _ ih =>
    intro pushed _
    subst hbs
    have hnd' : (((color e.node, true) :: cs).map Prod.fst).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
    have hcs' : ∀ c ∈ ((color e.node, true) :: cs).map Prod.fst, c < K := by
      intro c hc; rcases List.mem_cons.mp hc with rfl | hc'; exact hs.color_lt _ hk; exact hcs c hc'
    have hcs_lt : cs.length < K := by
      have := nodup_lt_length_le hnd' hcs'; simp at this; omega
    have hpos := (RBReach.active_and_pol_true hs.wf hs.pol hR).2
    have hde : d e.node = true := by simpa [epPol, hk, hp] using hpos
    have hR1 := RBSub.fan_aux2 hR hk hp hnot
    by_cases hact : (g.get ⟨e.node, .prin⟩).port = .prin ∧
        g.isActivePair e.node (g.get ⟨e.node, .prin⟩).node = true
    · refine ⟨1, some (e.node, (g.get ⟨e.node, .prin⟩).node),
        .fan_aux2_active (d := 0) hk hp hact.1 hact.2, ?_, hact.2, ?_⟩
      · simp only [walkBound]; cases pushed <;> simp <;> omega
      · have ht_pos := (RBReach.active_and_pol_true hs.wf hs.pol hR1).2
        rcases kind_of_pos_prin ht_pos hact.1 with hkl | ⟨hkf, hdf⟩
        · exact Or.inr (Or.inr (Or.inl ⟨hk, hde, hkl, .here rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hk, hde, hkf, hdf⟩))
    · have hnp' : ¬ (g.kindOf (g.get ⟨e.node, .prin⟩).node = .fan ∧
          (g.get ⟨e.node, .prin⟩).port = .prin) := by
        rintro ⟨hk2, hp2⟩
        exact hact ⟨hp2, isActivePair_of_prin_target hs.wf (Or.inr hk) hp2 (Or.inr hk2)⟩
      obtain ⟨dp', res, hfd, hle, hcls⟩ := ih rfl hR1 hnd' hcs' true (fun _ => hnp')
      refine ⟨dp' + 1, res, .fan_aux2_step hk hp hact hfd, ?_, ?_⟩
      · simp only [walkBound, List.length_cons] at hle ⊢
        cases pushed <;> simp at hle ⊢ <;> omega
      · cases res with
        | none => exact hcls
        | some p =>
          rcases p with ⟨uN, vN⟩
          refine ⟨hcls.1, ?_⟩
          rcases hcls.2 with h1 | ⟨h1, h2, h3, ho⟩ | ⟨h1, h2, h3, ho⟩ | h4
          · exact Or.inl h1
          · exact Or.inr (Or.inl ⟨h1, h2, h3, .fan_aux2 hk hp hnot ho⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, .fan_aux2 hk hp hnot ho⟩))
          · exact Or.inr (Or.inr (Or.inr h4))
  | @fan_prin_false e acc c cs binders u hk hp hc _ ih =>
    intro pushed hpush
    subst hbs
    cases pushed with
    | true => exact absurd ⟨hk, hp⟩ (hpush rfl)
    | false =>
      have hnd' : (cs.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
      have hcs' : ∀ c' ∈ cs.map Prod.fst, c' < K := fun c' hc' => hcs c' (List.mem_cons_of_mem c hc')
      have hR1 := RBSub.fan_prin_false hR hk hp hc
      obtain ⟨dp', res, hfd, hle, hcls⟩ := ih rfl hR1 hnd' hcs' false (by intro h; cases h)
      refine ⟨dp' + 1, res, .fan_prin_false hk hp hfd, ?_, ?_⟩
      · simp only [walkBound, List.length_cons, Bool.false_eq_true, ↓reduceIte] at hle ⊢; omega
      · cases res with
        | none => exact hcls
        | some p =>
          rcases p with ⟨uN, vN⟩
          refine ⟨hcls.1, ?_⟩
          rcases hcls.2 with h1 | ⟨h1, h2, h3, ho⟩ | ⟨h1, h2, h3, ho⟩ | h4
          · exact Or.inl h1
          · exact Or.inr (Or.inl ⟨h1, h2, h3, .fan_prin_false hk hp hc ho⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, .fan_prin_false hk hp hc ho⟩))
          · exact Or.inr (Or.inr (Or.inr h4))
  | @fan_prin_true e acc c cs binders u hk hp hc _ ih =>
    intro pushed hpush
    subst hbs
    cases pushed with
    | true => exact absurd ⟨hk, hp⟩ (hpush rfl)
    | false =>
      have hnd' : (cs.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
      have hcs' : ∀ c' ∈ cs.map Prod.fst, c' < K := fun c' hc' => hcs c' (List.mem_cons_of_mem c hc')
      have hR1 := RBSub.fan_prin_true hR hk hp hc
      obtain ⟨dp', res, hfd, hle, hcls⟩ := ih rfl hR1 hnd' hcs' false (by intro h; cases h)
      refine ⟨dp' + 1, res, .fan_prin_true hk hp hfd, ?_, ?_⟩
      · simp only [walkBound, List.length_cons, Bool.false_eq_true, ↓reduceIte] at hle ⊢; omega
      · cases res with
        | none => exact hcls
        | some p =>
          rcases p with ⟨uN, vN⟩
          refine ⟨hcls.1, ?_⟩
          rcases hcls.2 with h1 | ⟨h1, h2, h3, ho⟩ | ⟨h1, h2, h3, ho⟩ | h4
          · exact Or.inl h1
          · exact Or.inr (Or.inl ⟨h1, h2, h3, .fan_prin_true hk hp hc ho⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, .fan_prin_true hk hp hc ho⟩))
          · exact Or.inr (Or.inr (Or.inr h4))

/-- **Main Root Walk Bound & Classification (`EAL1State.findRedex_exists`):**
Every `EAL1State` admits a `FindRedexDepth` derivation of depth `d ≤ (2 * K + 1) * u.loSize`,
classifying `res` into either β-normal `none` or one of the 4 needed active pairs. -/
theorem EAL1State.findRedex_exists {g : Net} {K : Nat} {d dp : NodeId → Bool}
    {ty : Endpoint → PortType} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {u : LTerm} {Done : List Label}
    (hs : EAL1State g K d dp ty color wlab u Done) :
    ∃ depth res,
      FindRedexDepth g depth [] (g.get ⟨0, .prin⟩) [] res ∧
      depth ≤ (2 * K + 1) * u.loSize ∧
      FindRedexResult g d color wlab (g.get ⟨0, .prin⟩) [] u res := by
  obtain ⟨depth, res, hfd, hle, hcls⟩ :=
    findRedex_of_readback hs (cb := []) (inFn := false) rfl RBSub.refl
      List.nodup_nil (fun _ h => by cases h) hs.readback false (by intro h; cases h)
  have hu_pos := LTerm.loSize_pos u
  have hbound : walkBound K false 0 u.loSize ≤ (2 * K + 1) * u.loSize := by
    simp only [walkBound, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    have hmul : (2 * K + 1) * u.loSize = (2 * K + 1) * (u.loSize - 1) + (2 * K + 1) := by
      conv_lhs => rw [show u.loSize = (u.loSize - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
    omega
  exact ⟨depth, res, hfd, Nat.le_trans hle hbound, hcls⟩

end EAL1
end LambdaEval
