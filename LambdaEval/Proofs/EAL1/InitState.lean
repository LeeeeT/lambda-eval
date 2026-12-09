import LambdaEval.Proofs.EAL1.Compile

/-!
# `EAL1State` Ghost Invariant and Initial Compilation State (`termToNet_eal1_state`)

Defines the complete ghost invariant `EAL1State` preserved by all 4 needed interaction-net
rules (`stepFanLam`, `stepFanApp`, `stepFanFan`, `stepAppLam`) in `Simulation.lean`, and
proves that compiling any closed `EAL₁`-typable λ-term `t` (`HasAffineBoxType [] t A`) produces
an initial `EAL1State` on `Net.termToNet t` with `K := (Net.termToNet t).size ≤ 2 * t.size + 1`,
`fanDir := fun _ => true`, `color := id`, `u := freshLabel t`, and `Done := []`.
-/

namespace LambdaEval
namespace EAL1
open Net

private theorem lt_of_kindOf_ne_dead {g : Net} {i : NodeId} (h : g.kindOf i ≠ .dead) :
    i < g.nodes.length := by
  by_contra hge
  apply h
  simp [Net.kindOf, Net.getNode_eq_dead g (Nat.le_of_not_lt hge)]

/-! ## Section 1: Colored Readback Reachability and `EAL1State` -/

/-- Erase colors from a colored binder stack to match `Net.readbackAux` / `LReadbackIn`. -/
def eraseBinders (cb : List (NodeId × List (Nat × Bool))) : List (NodeId × List Bool) :=
  cb.map (fun p => (p.1, p.2.map Prod.snd))

/-- Look up the innermost matching binding `lam` `l` in the colored binder stack `cb`
(matching `Net.lookupBinder`'s suffix check on branch bits), returning its saved fan-color stack. -/
def lookupCBinder (l : NodeId) (cs : List (Nat × Bool)) :
    List (NodeId × List (Nat × Bool)) → Option (List (Nat × Bool))
  | [] => none
  | (l', csLam) :: rest =>
    if l' == l && (csLam.map Prod.snd).isSuffixOf (cs.map Prod.snd) then some csLam
    else lookupCBinder l cs rest

theorem lookupBinderExact_some_imp_mem {l : NodeId} {bs : List Bool}
    {binders : List (NodeId × List Bool)} {k idx : Nat}
    (h : lookupBinderExact l bs binders k = some idx) :
    l ∈ binders.map Prod.fst := by
  induction binders generalizing k with
  | nil => simp [lookupBinderExact] at h
  | cons hd tl ih =>
    rcases hd with ⟨l', bsLam⟩
    simp only [lookupBinderExact] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      simp [hc.1]
    · exact List.mem_cons_of_mem l' (ih h)

theorem lookupBinderSuffix_some_imp_mem {l : NodeId} {bs : List Bool}
    {binders : List (NodeId × List Bool)} {k idx : Nat}
    (h : lookupBinderSuffix l bs binders k = some idx) :
    l ∈ binders.map Prod.fst := by
  induction binders generalizing k with
  | nil => simp [lookupBinderSuffix] at h
  | cons hd tl ih =>
    rcases hd with ⟨l', bsLam⟩
    simp only [lookupBinderSuffix] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      simp [hc.1]
    · exact List.mem_cons_of_mem l' (ih h)

theorem lookupBinder_some_imp_mem {l : NodeId} {bs : List Bool}
    {binders : List (NodeId × List Bool)} {k idx : Nat}
    (h : lookupBinder l bs binders k = some idx) :
    l ∈ binders.map Prod.fst := by
  unfold lookupBinder at h
  cases he : lookupBinderExact l bs binders k with
  | some k' => exact lookupBinderExact_some_imp_mem he
  | none => rw [he] at h; exact lookupBinderSuffix_some_imp_mem h

theorem lookupBinderExact_eraseBinders_imp_cbinder {l : NodeId} {cs : List (Nat × Bool)}
    {cb : List (NodeId × List (Nat × Bool))} {k idx : Nat}
    (h : lookupBinderExact l (cs.map Prod.snd) (eraseBinders cb) k = some idx) :
    ∃ csLam, lookupCBinder l cs cb = some csLam ∧ l ∈ cb.map Prod.fst := by
  induction cb generalizing k with
  | nil => simp [eraseBinders, lookupBinderExact] at h
  | cons hd tl ih =>
    rcases hd with ⟨l', csLam⟩
    simp only [eraseBinders, List.map_cons, lookupBinderExact] at h
    simp only [lookupCBinder, List.map_cons, List.mem_cons]
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      have hsuf : (csLam.map Prod.snd).isSuffixOf (cs.map Prod.snd) = true := by
        rw [hc.2]; simp [List.isSuffixOf]
      have h1 : (l' == l && (csLam.map Prod.snd).isSuffixOf (cs.map Prod.snd)) = true := by
        simp [hc.1, hsuf]
      simp only [h1, ↓reduceIte]
      exact ⟨csLam, rfl, Or.inl hc.1.symm⟩
    · by_cases h1 : (l' == l && (csLam.map Prod.snd).isSuffixOf (cs.map Prod.snd)) = true
      · simp only [h1, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq] at h1
        exact ⟨csLam, rfl, Or.inl h1.1.symm⟩
      · have hf : (l' == l && (csLam.map Prod.snd).isSuffixOf (cs.map Prod.snd)) = false := by
          cases hv : (l' == l && (csLam.map Prod.snd).isSuffixOf (cs.map Prod.snd))
          · rfl
          · exact absurd hv h1
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨csL, hlu, hmem⟩ := ih h
        exact ⟨csL, hlu, Or.inr hmem⟩

theorem lookupBinderSuffix_eraseBinders_imp_cbinder {l : NodeId} {cs : List (Nat × Bool)}
    {cb : List (NodeId × List (Nat × Bool))} {k idx : Nat}
    (h : lookupBinderSuffix l (cs.map Prod.snd) (eraseBinders cb) k = some idx) :
    ∃ csLam, lookupCBinder l cs cb = some csLam ∧ l ∈ cb.map Prod.fst := by
  induction cb generalizing k with
  | nil => simp [eraseBinders, lookupBinderSuffix] at h
  | cons hd tl ih =>
    rcases hd with ⟨l', csLam⟩
    simp only [eraseBinders, List.map_cons, lookupBinderSuffix] at h
    simp only [lookupCBinder, List.map_cons, List.mem_cons]
    split at h
    · rename_i hc
      have h1 : (l' == l && (csLam.map Prod.snd).isSuffixOf (cs.map Prod.snd)) = true := hc
      simp only [h1, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨csLam, rfl, Or.inl hc.1.symm⟩
    · rename_i hnc
      have h1 : (l' == l && (csLam.map Prod.snd).isSuffixOf (cs.map Prod.snd)) = false := by
        cases hv : (l' == l && (csLam.map Prod.snd).isSuffixOf (cs.map Prod.snd))
        · rfl
        · exact absurd hv hnc
      simp only [h1, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨csL, hlu, hmem⟩ := ih h
      exact ⟨csL, hlu, Or.inr hmem⟩

theorem lookupBinder_eraseBinders_imp_cbinder {l : NodeId} {cs : List (Nat × Bool)}
    {cb : List (NodeId × List (Nat × Bool))} {k idx : Nat}
    (h : lookupBinder l (cs.map Prod.snd) (eraseBinders cb) k = some idx) :
    ∃ csLam, lookupCBinder l cs cb = some csLam ∧ l ∈ cb.map Prod.fst := by
  unfold lookupBinder at h
  cases he : lookupBinderExact l (cs.map Prod.snd) (eraseBinders cb) k with
  | some k' => exact lookupBinderExact_eraseBinders_imp_cbinder he
  | none => rw [he] at h; exact lookupBinderSuffix_eraseBinders_imp_cbinder h

/-- Relative reachability along the colored readback tree from `(e₀, acc₀, cs₀, cb₀, inFn₀)`. -/
inductive RBSub (g : Net) (color : NodeId → Nat) (wlab : Endpoint → Label)
    (e₀ : Endpoint) (acc₀ : Label) (cs₀ : List (Nat × Bool))
    (cb₀ : List (NodeId × List (Nat × Bool))) (inFn₀ : Bool) :
    Endpoint → Label → List (Nat × Bool) → List (NodeId × List (Nat × Bool)) → Bool → Prop where
  | refl : RBSub g color wlab e₀ acc₀ cs₀ cb₀ inFn₀ e₀ acc₀ cs₀ cb₀ inFn₀
  | lam_prin {e acc cs cb inFn} :
      RBSub g color wlab e₀ acc₀ cs₀ cb₀ inFn₀ e acc cs cb inFn →
      g.kindOf e.node = .lam → e.port = .prin →
      RBSub g color wlab e₀ acc₀ cs₀ cb₀ inFn₀
        (g.get ⟨e.node, .aux2⟩) (wlab ⟨e.node, .aux2⟩) cs ((e.node, cs) :: cb) false
  | app_fn {e acc cs cb inFn} :
      RBSub g color wlab e₀ acc₀ cs₀ cb₀ inFn₀ e acc cs cb inFn →
      g.kindOf e.node = .app → e.port = .aux1 →
      RBSub g color wlab e₀ acc₀ cs₀ cb₀ inFn₀
        (g.get ⟨e.node, .prin⟩) (wlab ⟨e.node, .prin⟩) cs cb true
  | app_arg {e acc cs cb inFn} :
      RBSub g color wlab e₀ acc₀ cs₀ cb₀ inFn₀ e acc cs cb inFn →
      g.kindOf e.node = .app → e.port = .aux1 →
      RBSub g color wlab e₀ acc₀ cs₀ cb₀ inFn₀
        (g.get ⟨e.node, .aux2⟩) (wlab ⟨e.node, .aux2⟩) cs cb false
  | fan_aux1 {e acc cs cb inFn} :
      RBSub g color wlab e₀ acc₀ cs₀ cb₀ inFn₀ e acc cs cb inFn →
      g.kindOf e.node = .fan → e.port = .aux1 →
      color e.node ∉ cs.map Prod.fst →
      RBSub g color wlab e₀ acc₀ cs₀ cb₀ inFn₀
        (g.get ⟨e.node, .prin⟩) (acc ++ wlab ⟨e.node, .prin⟩) ((color e.node, false) :: cs) cb inFn
  | fan_aux2 {e acc cs cb inFn} :
      RBSub g color wlab e₀ acc₀ cs₀ cb₀ inFn₀ e acc cs cb inFn →
      g.kindOf e.node = .fan → e.port = .aux2 →
      color e.node ∉ cs.map Prod.fst →
      RBSub g color wlab e₀ acc₀ cs₀ cb₀ inFn₀
        (g.get ⟨e.node, .prin⟩) (acc ++ wlab ⟨e.node, .prin⟩) ((color e.node, true) :: cs) cb inFn
  | fan_prin_false {e acc c cs cb inFn} :
      RBSub g color wlab e₀ acc₀ cs₀ cb₀ inFn₀ e acc ((c, false) :: cs) cb inFn →
      g.kindOf e.node = .fan → e.port = .prin →
      color e.node = c →
      RBSub g color wlab e₀ acc₀ cs₀ cb₀ inFn₀
        (g.get ⟨e.node, .aux1⟩) (acc ++ wlab ⟨e.node, .aux1⟩) cs cb inFn
  | fan_prin_true {e acc c cs cb inFn} :
      RBSub g color wlab e₀ acc₀ cs₀ cb₀ inFn₀ e acc ((c, true) :: cs) cb inFn →
      g.kindOf e.node = .fan → e.port = .prin →
      color e.node = c →
      RBSub g color wlab e₀ acc₀ cs₀ cb₀ inFn₀
        (g.get ⟨e.node, .aux2⟩) (acc ++ wlab ⟨e.node, .aux2⟩) cs cb inFn

theorem RBSub.trans {g : Net} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {e₀ e₁ e₂ : Endpoint} {acc₀ acc₁ acc₂ : Label}
    {cs₀ cs₁ cs₂ : List (Nat × Bool)}
    {cb₀ cb₁ cb₂ : List (NodeId × List (Nat × Bool))} {inFn₀ inFn₁ inFn₂ : Bool}
    (h1 : RBSub g color wlab e₀ acc₀ cs₀ cb₀ inFn₀ e₁ acc₁ cs₁ cb₁ inFn₁)
    (h2 : RBSub g color wlab e₁ acc₁ cs₁ cb₁ inFn₁ e₂ acc₂ cs₂ cb₂ inFn₂) :
    RBSub g color wlab e₀ acc₀ cs₀ cb₀ inFn₀ e₂ acc₂ cs₂ cb₂ inFn₂ := by
  induction h2 with
  | refl => exact h1
  | lam_prin _ hk hp ih => exact .lam_prin ih hk hp
  | app_fn _ hk hp ih => exact .app_fn ih hk hp
  | app_arg _ hk hp ih => exact .app_arg ih hk hp
  | fan_aux1 _ hk hp hnot ih => exact .fan_aux1 ih hk hp hnot
  | fan_aux2 _ hk hp hnot ih => exact .fan_aux2 ih hk hp hnot
  | fan_prin_false _ hk hp hc ih => exact .fan_prin_false ih hk hp hc
  | fan_prin_true _ hk hp hc ih => exact .fan_prin_true ih hk hp hc

/-- Reachability along the colored readback tree from the root of `g`. -/
abbrev RBReach (g : Net) (color : NodeId → Nat) (wlab : Endpoint → Label) :=
  RBSub g color wlab (g.get ⟨0, .prin⟩) (wlab ⟨0, .prin⟩) [] [] false

/-- Zero or more colored fan-only transitions from `(e₀, cs₀)` to `(e, cs)`,
accumulating outgoing fan-port labels into `suf`. -/
inductive FanWalk (g : Net) (color : NodeId → Nat) (wlab : Endpoint → Label) :
    Endpoint → List (Nat × Bool) → Endpoint → Label → List (Nat × Bool) → Prop where
  | nil {e cs} : FanWalk g color wlab e cs e [] cs
  | aux1 {e₀ cs₀ e suf cs} :
      FanWalk g color wlab e₀ cs₀ e suf cs →
      g.kindOf e.node = .fan → e.port = .aux1 →
      color e.node ∉ cs.map Prod.fst →
      FanWalk g color wlab e₀ cs₀
        (g.get ⟨e.node, .prin⟩) (suf ++ wlab ⟨e.node, .prin⟩) ((color e.node, false) :: cs)
  | aux2 {e₀ cs₀ e suf cs} :
      FanWalk g color wlab e₀ cs₀ e suf cs →
      g.kindOf e.node = .fan → e.port = .aux2 →
      color e.node ∉ cs.map Prod.fst →
      FanWalk g color wlab e₀ cs₀
        (g.get ⟨e.node, .prin⟩) (suf ++ wlab ⟨e.node, .prin⟩) ((color e.node, true) :: cs)
  | prin_false {e₀ cs₀ e suf c cs} :
      FanWalk g color wlab e₀ cs₀ e suf ((c, false) :: cs) →
      g.kindOf e.node = .fan → e.port = .prin →
      color e.node = c →
      FanWalk g color wlab e₀ cs₀
        (g.get ⟨e.node, .aux1⟩) (suf ++ wlab ⟨e.node, .aux1⟩) cs
  | prin_true {e₀ cs₀ e suf c cs} :
      FanWalk g color wlab e₀ cs₀ e suf ((c, true) :: cs) →
      g.kindOf e.node = .fan → e.port = .prin →
      color e.node = c →
      FanWalk g color wlab e₀ cs₀
        (g.get ⟨e.node, .aux2⟩) (suf ++ wlab ⟨e.node, .aux2⟩) cs

/-- Does `e` sit at `lam.prin` or `fan+.aux1`/`.aux2`? -/
def isLamOrFanPlus (g : Net) (d : NodeId → Bool) (e : Endpoint) : Prop :=
  (g.kindOf e.node = .lam ∧ e.port = .prin) ∨
  (g.kindOf e.node = .fan ∧ d e.node = true ∧ (e.port = .aux1 ∨ e.port = .aux2))

/-- Complete ghost invariant preserved by all 4 needed interaction-net rules on `EAL₁` nets. -/
structure EAL1State (g : Net) (K : Nat) (d dp : NodeId → Bool) (ty : Endpoint → PortType)
    (color : NodeId → Nat) (wlab : Endpoint → Label)
    (u : LTerm) (Done : List Label) : Prop where
  wf : g.WellFormed
  pol : PolNet g d
  typed : EAL1Typed g d dp ty
  color_lt : ∀ f, g.kindOf f = .fan → color f < K
  wlab_symm : ∀ e, g.Active e → wlab (g.get e) = wlab e
  readback : LReadbackIn g color wlab (g.get ⟨0, .prin⟩) (wlab ⟨0, .prin⟩) [] [] u
  wellLabeled : LTerm.WellLabeled Done u
  d1_exact : ∀ l acc cs cb inFn,
      g.kindOf l = .lam → dp l = true →
      RBReach g color wlab ⟨l, .aux1⟩ acc cs cb inFn →
      (l, cs) ∈ cb
  d1_conf : ∀ l acc₀ cs₀ cb₀ inFn₀ x accx csx cbx inFnx acc cb inFn,
      g.kindOf l = .lam → dp l = true →
      RBReach g color wlab ⟨l, .prin⟩ acc₀ cs₀ cb₀ inFn₀ →
      RBSub g color wlab (g.get ⟨l, .aux2⟩) (wlab ⟨l, .aux2⟩) cs₀ ((l, cs₀) :: cb₀) false
        x accx csx cbx inFnx →
      dp x.node = false →
      RBSub g color wlab x accx csx cbx inFnx ⟨l, .aux1⟩ acc cs₀ cb inFn → False
  d0_balanced_lam : ∀ l acc₀ cs₀ cb₀ inFn₀ e acc cs cb inFn,
      g.kindOf l = .lam → dp l = false →
      RBReach g color wlab ⟨l, .prin⟩ acc₀ cs₀ cb₀ inFn₀ →
      RBSub g color wlab (g.get ⟨l, .aux2⟩) (wlab ⟨l, .aux2⟩) cs₀ ((l, cs₀) :: cb₀) false
        e acc cs cb inFn →
      ∃ pfx, cs = pfx ++ cs₀
  d0_balanced_app : ∀ ap acc₀ cs₀ cb₀ inFn₀ e acc cs cb inFn,
      g.kindOf ap = .app → dp ap = false →
      RBReach g color wlab ⟨ap, .aux1⟩ acc₀ cs₀ cb₀ inFn₀ →
      RBSub g color wlab (g.get ⟨ap, .aux2⟩) (wlab ⟨ap, .aux2⟩) cs₀ cb₀ false
        e acc cs cb inFn →
      ∃ pfx, cs = pfx ++ cs₀
  inside_or_outside : ∀ l c,
      g.kindOf l = .lam → dp l = false → c < K →
      (∀ e acc cs cb inFn,
        RBReach g color wlab e acc cs cb inFn →
        g.kindOf e.node = .fan → (e.port = .aux1 ∨ e.port = .aux2) →
        color e.node = c → l ∈ cb.map Prod.fst) ∨
      (∀ acc cs cb inFn csLam pfx,
        RBReach g color wlab ⟨l, .aux1⟩ acc cs cb inFn →
        lookupCBinder l cs cb = some csLam →
        cs = pfx ++ csLam → c ∉ pfx.map Prod.fst)
  fn_lam_unique : ∀ l₁ l₂ acc cs₁ cb₁ cs₂ cb₂,
      g.kindOf l₁ = .lam → g.kindOf l₂ = .lam →
      RBReach g color wlab ⟨l₁, .prin⟩ acc cs₁ cb₁ true →
      RBReach g color wlab ⟨l₂, .prin⟩ acc cs₂ cb₂ true →
      l₁ = l₂
  fn_fan_disjoint : ∀ f acc cs₁ cb₁ cs₂ cb₂,
      g.kindOf f = .fan → d f = true →
      RBReach g color wlab ⟨f, .aux1⟩ acc cs₁ cb₁ true →
      RBReach g color wlab ⟨f, .aux2⟩ acc cs₂ cb₂ true →
      False
  cofan_disjoint : ∀ dv acc₁ cs₁ cb₁ inFn₁ suf₁ t₁ cs₁' acc₂ cs₂ cb₂ inFn₂ suf₂ t₂ cs₂',
      g.kindOf dv = .fan → d dv = false →
      RBReach g color wlab ⟨dv, .prin⟩ acc₁ ((color dv, false) :: cs₁) cb₁ inFn₁ →
      FanWalk g color wlab (g.get ⟨dv, .aux1⟩) cs₁ t₁ suf₁ cs₁' →
      RBReach g color wlab ⟨dv, .prin⟩ acc₂ ((color dv, true) :: cs₂) cb₂ inFn₂ →
      FanWalk g color wlab (g.get ⟨dv, .aux2⟩) cs₂ t₂ suf₂ cs₂' →
      wlab ⟨dv, .aux1⟩ ++ suf₁ = wlab ⟨dv, .aux2⟩ ++ suf₂ →
      t₁ ≠ t₂ ∧ ¬ (isLamOrFanPlus g d t₁ ∧ isLamOrFanPlus g d t₂)
  fan_no_zero_cycle : ∀ f' p₁ p₂ acc cs cb inFn cs',
      g.kindOf f' = .fan → d f' = true →
      p₁ ≠ .prin → p₂ ≠ .prin → p₁ ≠ p₂ →
      RBReach g color wlab ⟨f', p₁⟩ acc cs cb inFn →
      FanWalk g color wlab ⟨f', p₁⟩ cs ⟨f', p₂⟩ [] cs' → False

/-- Every `RBSub` step preserves `g.Active e ∧ epPol g d e = true`. -/
theorem RBSub.active_and_pol_true {g : Net} {d : NodeId → Bool}
    {color : NodeId → Nat} {wlab : Endpoint → Label}
    (hWF : g.WellFormed) (hpol : PolNet g d)
    {e₀ acc₀ cs₀ cb₀ inFn₀ e acc cs cb inFn}
    (h0A : g.Active e₀) (h0p : epPol g d e₀ = true)
    (hsub : RBSub g color wlab e₀ acc₀ cs₀ cb₀ inFn₀ e acc cs cb inFn) :
    g.Active e ∧ epPol g d e = true := by
  induction hsub with
  | refl => exact ⟨h0A, h0p⟩
  | @lam_prin e acc cs cb inFn _ hk _ ih =>
    have hlt : e.node < g.nodes.length := lt_of_kindOf_ne_dead (by rw [hk]; decide)
    have hA : g.Active ⟨e.node, .aux2⟩ := ⟨hlt, by simp [hk, NodeKind.hasPort]⟩
    refine ⟨hWF.target_active _ hA, ?_⟩
    rw [hpol _ hA]; simp [epPol, hk]
  | @app_fn e acc cs cb inFn _ hk _ ih =>
    have hlt : e.node < g.nodes.length := lt_of_kindOf_ne_dead (by rw [hk]; decide)
    have hA : g.Active ⟨e.node, .prin⟩ := ⟨hlt, by simp [hk, NodeKind.hasPort]⟩
    refine ⟨hWF.target_active _ hA, ?_⟩
    rw [hpol _ hA]; simp [epPol, hk]
  | @app_arg e acc cs cb inFn _ hk _ ih =>
    have hlt : e.node < g.nodes.length := lt_of_kindOf_ne_dead (by rw [hk]; decide)
    have hA : g.Active ⟨e.node, .aux2⟩ := ⟨hlt, by simp [hk, NodeKind.hasPort]⟩
    refine ⟨hWF.target_active _ hA, ?_⟩
    rw [hpol _ hA]; simp [epPol, hk]
  | @fan_aux1 e acc cs cb inFn _ hk hp _ ih =>
    have hlt : e.node < g.nodes.length := lt_of_kindOf_ne_dead (by rw [hk]; decide)
    have hA : g.Active ⟨e.node, .prin⟩ := ⟨hlt, by simp [hk, NodeKind.hasPort]⟩
    have hdf : d e.node = true := by
      have hp' := ih.2; simp only [epPol, hk, hp] at hp'; exact hp'
    refine ⟨hWF.target_active _ hA, ?_⟩
    rw [hpol _ hA]; simp [epPol, hk, hdf]
  | @fan_aux2 e acc cs cb inFn _ hk hp _ ih =>
    have hlt : e.node < g.nodes.length := lt_of_kindOf_ne_dead (by rw [hk]; decide)
    have hA : g.Active ⟨e.node, .prin⟩ := ⟨hlt, by simp [hk, NodeKind.hasPort]⟩
    have hdf : d e.node = true := by
      have hp' := ih.2; simp only [epPol, hk, hp] at hp'; exact hp'
    refine ⟨hWF.target_active _ hA, ?_⟩
    rw [hpol _ hA]; simp [epPol, hk, hdf]
  | @fan_prin_false e acc c cs cb inFn _ hk hp _ ih =>
    have hlt : e.node < g.nodes.length := lt_of_kindOf_ne_dead (by rw [hk]; decide)
    have hA : g.Active ⟨e.node, .aux1⟩ := ⟨hlt, by simp [hk, NodeKind.hasPort]⟩
    have hdf : d e.node = false := by
      have hp' := ih.2; simp only [epPol, hk, hp] at hp'
      cases hd : d e.node <;> simp [hd] at hp' ⊢
    refine ⟨hWF.target_active _ hA, ?_⟩
    rw [hpol _ hA]; simp [epPol, hk, hdf]
  | @fan_prin_true e acc c cs cb inFn _ hk hp _ ih =>
    have hlt : e.node < g.nodes.length := lt_of_kindOf_ne_dead (by rw [hk]; decide)
    have hA : g.Active ⟨e.node, .aux2⟩ := ⟨hlt, by simp [hk, NodeKind.hasPort]⟩
    have hdf : d e.node = false := by
      have hp' := ih.2; simp only [epPol, hk, hp] at hp'
      cases hd : d e.node <;> simp [hd] at hp' ⊢
    refine ⟨hWF.target_active _ hA, ?_⟩
    rw [hpol _ hA]; simp [epPol, hk, hdf]

theorem RBReach.active_and_pol_true {g : Net} {d : NodeId → Bool}
    {color : NodeId → Nat} {wlab : Endpoint → Label}
    (hWF : g.WellFormed) (hpol : PolNet g d)
    {e acc cs cb inFn} (hr : RBReach g color wlab e acc cs cb inFn) :
    g.Active e ∧ epPol g d e = true := by
  have h0A : g.Active ⟨0, .prin⟩ := ⟨hWF.root_pos, by simp [hWF.root_kind, NodeKind.hasPort]⟩
  have h1A : g.Active (g.get ⟨0, .prin⟩) := hWF.target_active _ h0A
  have h1p : epPol g d (g.get ⟨0, .prin⟩) = true := by
    rw [hpol _ h0A]; simp [epPol, hWF.root_kind]
  exact RBSub.active_and_pol_true hWF hpol h1A h1p hr

theorem RBSub.stack_suffix_of_dir_true {g : Net} {color : NodeId → Nat} {wlab : Endpoint → Label}
    (hWF : g.WellFormed) (hpol : PolNet g (fun _ => true))
    {e₀ acc₀ cs₀ cb₀ inFn₀ e acc cs cb inFn}
    (h0A : g.Active e₀) (h0p : epPol g (fun _ => true) e₀ = true)
    (hsub : RBSub g color wlab e₀ acc₀ cs₀ cb₀ inFn₀ e acc cs cb inFn) :
    ∃ pfx, cs = pfx ++ cs₀ := by
  induction hsub with
  | refl => exact ⟨[], rfl⟩
  | lam_prin _ _ _ ih => exact ih
  | app_fn _ _ _ ih => exact ih
  | app_arg _ _ _ ih => exact ih
  | fan_aux1 _ _ _ _ ih =>
    rcases ih with ⟨pfx, rfl⟩
    exact ⟨(color _, false) :: pfx, rfl⟩
  | fan_aux2 _ _ _ _ ih =>
    rcases ih with ⟨pfx, rfl⟩
    exact ⟨(color _, true) :: pfx, rfl⟩
  | @fan_prin_false e acc c cs cb inFn hprev hk hp _ _ =>
    exfalso
    have hpol' := (RBSub.active_and_pol_true hWF hpol h0A h0p hprev).2
    simp [epPol, hk, hp] at hpol'
  | @fan_prin_true e acc c cs cb inFn hprev hk hp _ _ =>
    exfalso
    have hpol' := (RBSub.active_and_pol_true hWF hpol h0A h0p hprev).2
    simp [epPol, hk, hp] at hpol'

/-- Every `RBReach` state has a matching `LReadbackIn` sub-derivation embedded in the root derivation. -/
theorem LReadbackIn.of_rbSub {g : Net} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {e₀ acc₀ cs₀ cb₀ inFn₀ e acc cs cb inFn}
    (hsub : RBSub g color wlab e₀ acc₀ cs₀ cb₀ inFn₀ e acc cs cb inFn) :
    ∀ {u₀}, LReadbackIn g color wlab e₀ acc₀ cs₀ (eraseBinders cb₀) u₀ →
      ∃ u, LReadbackIn g color wlab e acc cs (eraseBinders cb) u := by
  induction hsub with
  | refl => intro u₀ hr; exact ⟨u₀, hr⟩
  | lam_prin _ hk hp ih =>
    intro u₀ hr0
    obtain ⟨u, hr⟩ := ih hr0
    cases hr with
    | lam_prin _ _ hrec => exact ⟨_, hrec⟩
    | lam_var _ hp2 _ => rw [hp] at hp2; cases hp2
    | _ => simp_all
  | app_fn _ hk hp ih =>
    intro u₀ hr0
    obtain ⟨u, hr⟩ := ih hr0
    cases hr with
    | app _ _ hrf _ => exact ⟨_, hrf⟩
    | _ => simp_all
  | app_arg _ hk hp ih =>
    intro u₀ hr0
    obtain ⟨u, hr⟩ := ih hr0
    cases hr with
    | app _ _ _ hra => exact ⟨_, hra⟩
    | _ => simp_all
  | fan_aux1 _ hk hp _ ih =>
    intro u₀ hr0
    obtain ⟨u, hr⟩ := ih hr0
    cases hr with
    | fan_aux1 _ _ _ hrec => exact ⟨_, hrec⟩
    | fan_aux2 _ hp2 _ _ => rw [hp] at hp2; cases hp2
    | fan_prin_false _ hp2 _ _ => rw [hp] at hp2; cases hp2
    | fan_prin_true _ hp2 _ _ => rw [hp] at hp2; cases hp2
    | _ => simp_all
  | fan_aux2 _ hk hp _ ih =>
    intro u₀ hr0
    obtain ⟨u, hr⟩ := ih hr0
    cases hr with
    | fan_aux2 _ _ _ hrec => exact ⟨_, hrec⟩
    | fan_aux1 _ hp2 _ _ => rw [hp] at hp2; cases hp2
    | fan_prin_false _ hp2 _ _ => rw [hp] at hp2; cases hp2
    | fan_prin_true _ hp2 _ _ => rw [hp] at hp2; cases hp2
    | _ => simp_all
  | fan_prin_false _ hk hp _ ih =>
    intro u₀ hr0
    obtain ⟨u, hr⟩ := ih hr0
    cases hr with
    | fan_prin_false _ _ _ hrec => exact ⟨_, hrec⟩
    | fan_aux1 _ hp2 _ _ => rw [hp] at hp2; cases hp2
    | fan_aux2 _ hp2 _ _ => rw [hp] at hp2; cases hp2
    | _ => simp_all
  | fan_prin_true _ hk hp _ ih =>
    intro u₀ hr0
    obtain ⟨u, hr⟩ := ih hr0
    cases hr with
    | fan_prin_true _ _ _ hrec => exact ⟨_, hrec⟩
    | fan_aux1 _ hp2 _ _ => rw [hp] at hp2; cases hp2
    | fan_aux2 _ hp2 _ _ => rw [hp] at hp2; cases hp2
    | _ => simp_all

/-! ## Section 2: Initial Wire Labels (`termToNetWLab`) and `PartialWLab` -/

/-- Set `wlab` on a pair of endpoints `e₁, e₂` to `l`. -/
def wlabSet2 (wlab : Endpoint → Label) (e₁ e₂ : Endpoint) (l : Label) : Endpoint → Label :=
  fun e => if e == e₁ || e == e₂ then l else wlab e

/-- Wire-label builder running in lockstep with `Net.wireFanTree`. -/
def wireFanTreeWLab (g : Net) (src : Endpoint) :
    List Endpoint → (Endpoint → Label) → Endpoint → Label
  | [], wlab => wlabSet2 wlab src ⟨g.nodes.length, .prin⟩ []
  | [p], wlab => fun e => if e == src then wlab p else wlab e
  | p :: p2 :: rest, wlab =>
    let f := g.nodes.length
    let g1 := ((g.alloc .fan).1.wire src ⟨f, .prin⟩).wire ⟨f, .aux1⟩ p
    let w1 := wlabSet2 (fun e => if e == ⟨f, .aux1⟩ then wlab p else wlab e) src ⟨f, .prin⟩ []
    wireFanTreeWLab g1 ⟨f, .aux2⟩ (p2 :: rest) w1

/-- Wire-label builder running in lockstep with `Net.buildTerm` and `freshLabelAux`. -/
def buildTermWLab (g : Net) (parent : Endpoint) :
    Term → List (List Endpoint) → Nat → (Endpoint → Label) → (Endpoint → Label) × Nat
  | .var _, _, next, wlab =>
    (fun e => if e == parent then [.atom next] else wlab e, next + 1)
  | .lam b, occs, next, wlab =>
    let l := g.nodes.length
    let g1 := (g.alloc .lam).1.wire parent ⟨l, .prin⟩
    let w1 := wlabSet2 wlab parent ⟨l, .prin⟩ [.atom next]
    let (g2, occs1) := buildTerm g1 ⟨l, .aux2⟩ b ([] :: occs)
    let (w2, next2) := buildTermWLab g1 ⟨l, .aux2⟩ b ([] :: occs) (next + 1) w1
    match occs1 with
    | varOccs :: _ => (wireFanTreeWLab g2 ⟨l, .aux1⟩ varOccs w2, next2)
    | [] => (w2, next2)
  | .app f a, occs, next, wlab =>
    let ap := g.nodes.length
    let g1 := (g.alloc .app).1.wire parent ⟨ap, .aux1⟩
    let w1 := wlabSet2 wlab parent ⟨ap, .aux1⟩ [.atom next]
    let (g2, occs1) := buildTerm g1 ⟨ap, .prin⟩ f occs
    let (w2, next1) := buildTermWLab g1 ⟨ap, .prin⟩ f occs (next + 1) w1
    buildTermWLab g2 ⟨ap, .aux2⟩ a occs1 next1 w2

/-- Initial wire labels for `Net.termToNet t`. -/
def termToNetWLab (t : Term) : Endpoint → Label :=
  (buildTermWLab { nodes := [{ kind := .root }] } ⟨0, .prin⟩ t [] 0 (fun _ => [])).1

theorem buildTermWLab_snd_eq (g : Net) (parent : Endpoint) (t : Term)
    (occs : List (List Endpoint)) (next : Nat) (wlab : Endpoint → Label) :
    (buildTermWLab g parent t occs next wlab).2 = (LTerm.freshLabelAux next t).2 := by
  induction t generalizing g parent occs next wlab with
  | var _ => rfl
  | lam b ih =>
    simp only [buildTermWLab, LTerm.freshLabelAux]
    cases hbt : buildTerm ((g.alloc .lam).1.wire parent ⟨g.nodes.length, .prin⟩) ⟨g.nodes.length, .aux2⟩ b ([] :: occs) with
    | mk g2 occs1 =>
      cases occs1 <;> exact ih _ _ _ _ _
  | app f a ihf iha =>
    simp only [buildTermWLab, LTerm.freshLabelAux]
    have h1 := ihf ((g.alloc .app).1.wire parent ⟨g.nodes.length, .aux1⟩) ⟨g.nodes.length, .prin⟩ occs (next + 1)
      (wlabSet2 wlab parent ⟨g.nodes.length, .aux1⟩ [.atom next])
    rw [h1]
    exact iha _ _ _ _ _

theorem wireFanTreeWLab_old (g : Net) (src : Endpoint) (ps : List Endpoint) (wlab : Endpoint → Label)
    {e : Endpoint} (hne : e ≠ src) (hlt : e.node < g.nodes.length) :
    wireFanTreeWLab g src ps wlab e = wlab e := by
  induction ps generalizing g src wlab with
  | nil =>
    simp only [wireFanTreeWLab, wlabSet2]
    have h1 : (e == src) = false := beq_false_of_ne hne
    have h2 : (e == ⟨g.nodes.length, .prin⟩) = false :=
      beq_false_of_ne (fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h))
    simp [h1, h2]
  | cons p rest ih =>
    cases rest with
    | nil =>
      simp only [wireFanTreeWLab]
      have h1 : (e == src) = false := beq_false_of_ne hne
      simp [h1]
    | cons p2 rest' =>
      simp only [wireFanTreeWLab]
      have hne2 : e ≠ ⟨g.nodes.length, .aux2⟩ := fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h)
      have hlt1 : e.node < (((g.alloc .fan).1.wire src ⟨g.nodes.length, .prin⟩).wire ⟨g.nodes.length, .aux1⟩ p).nodes.length := by
        simp only [wire_length, alloc_length]; exact Nat.lt_succ_of_lt hlt
      rw [ih _ _ _ hne2 hlt1]
      simp only [wlabSet2]
      have h1 : (e == src) = false := beq_false_of_ne hne
      have h2 : (e == ⟨g.nodes.length, .prin⟩) = false :=
        beq_false_of_ne (fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h))
      have h3 : (e == ⟨g.nodes.length, .aux1⟩) = false :=
        beq_false_of_ne (fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h))
      simp [h1, h2, h3]

theorem buildTermWLab_old (g : Net) (parent : Endpoint) (t : Term) (occs : List (List Endpoint))
    (next : Nat) (wlab : Endpoint → Label)
    {e : Endpoint} (hne : e ≠ parent) (hlt : e.node < g.nodes.length) :
    (buildTermWLab g parent t occs next wlab).1 e = wlab e := by
  induction t generalizing g parent occs next wlab with
  | var _ =>
    simp only [buildTermWLab]
    have h1 : (e == parent) = false := beq_false_of_ne hne
    simp [h1]
  | lam b ih =>
    simp only [buildTermWLab]
    set l := g.nodes.length
    have hlt1 : e.node < ((g.alloc .lam).1.wire parent ⟨l, .prin⟩).nodes.length := by
      simp only [wire_length, alloc_length]; exact Nat.lt_succ_of_lt hlt
    have hne_l2 : e ≠ ⟨l, .aux2⟩ := fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h)
    have hne_l1 : e ≠ ⟨l, .aux1⟩ := fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h)
    have hext := (buildTerm_extends_and_mem ((g.alloc .lam).1.wire parent ⟨l, .prin⟩) ⟨l, .aux2⟩ b ([] :: occs)).1
    cases hbt : buildTerm ((g.alloc .lam).1.wire parent ⟨l, .prin⟩) ⟨l, .aux2⟩ b ([] :: occs) with
    | mk g2 occs1 =>
      rw [hbt] at hext
      have hlt2 : e.node < g2.nodes.length := Nat.lt_of_lt_of_le hlt1 hext.len_le
      have hstep : (buildTermWLab ((g.alloc .lam).1.wire parent ⟨l, .prin⟩) ⟨l, .aux2⟩ b ([] :: occs) (next + 1)
          (wlabSet2 wlab parent ⟨l, .prin⟩ [.atom next])).1 e = wlab e := by
        rw [ih _ _ _ _ _ hne_l2 hlt1]
        simp only [wlabSet2]
        have h1 : (e == parent) = false := beq_false_of_ne hne
        have h2 : (e == ⟨l, .prin⟩) = false :=
          beq_false_of_ne (fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h))
        simp [h1, h2]
      cases occs1 with
      | nil => exact hstep
      | cons varOccs _ =>
        dsimp only
        rw [wireFanTreeWLab_old g2 ⟨l, .aux1⟩ varOccs _ hne_l1 hlt2]
        exact hstep
  | app f a ihf iha =>
    simp only [buildTermWLab]
    set ap := g.nodes.length
    have hlt1 : e.node < ((g.alloc .app).1.wire parent ⟨ap, .aux1⟩).nodes.length := by
      simp only [wire_length, alloc_length]; exact Nat.lt_succ_of_lt hlt
    have hne_ap0 : e ≠ ⟨ap, .prin⟩ := fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h)
    have hne_ap2 : e ≠ ⟨ap, .aux2⟩ := fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h)
    have hext := (buildTerm_extends_and_mem ((g.alloc .app).1.wire parent ⟨ap, .aux1⟩) ⟨ap, .prin⟩ f occs).1
    cases hbf : buildTerm ((g.alloc .app).1.wire parent ⟨ap, .aux1⟩) ⟨ap, .prin⟩ f occs with
    | mk g2 occs1 =>
      rw [hbf] at hext
      have hlt2 : e.node < g2.nodes.length := Nat.lt_of_lt_of_le hlt1 hext.len_le
      rw [iha _ _ _ _ _ hne_ap2 hlt2, ihf _ _ _ _ _ hne_ap0 hlt1]
      simp only [wlabSet2]
      have h1 : (e == parent) = false := beq_false_of_ne hne
      have h2 : (e == ⟨ap, .aux1⟩) = false :=
        beq_false_of_ne (fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h))
      simp [h1, h2]

theorem buildTermWLab_parent (g : Net) (parent : Endpoint) (t : Term) (occs : List (List Endpoint))
    (next : Nat) (wlab : Endpoint → Label) (hp : parent.node < g.nodes.length) :
    (buildTermWLab g parent t occs next wlab).1 parent = [.atom next] := by
  cases t with
  | var _ => simp [buildTermWLab]
  | lam b =>
    simp only [buildTermWLab]
    set l := g.nodes.length
    have hlt1 : parent.node < ((g.alloc .lam).1.wire parent ⟨l, .prin⟩).nodes.length := by
      simp only [wire_length, alloc_length]; exact Nat.lt_succ_of_lt hp
    have hne_l2 : parent ≠ ⟨l, .aux2⟩ := fun h => Nat.ne_of_lt hp (congrArg Endpoint.node h)
    have hne_l1 : parent ≠ ⟨l, .aux1⟩ := fun h => Nat.ne_of_lt hp (congrArg Endpoint.node h)
    have hext := (buildTerm_extends_and_mem ((g.alloc .lam).1.wire parent ⟨l, .prin⟩) ⟨l, .aux2⟩ b ([] :: occs)).1
    cases hbt : buildTerm ((g.alloc .lam).1.wire parent ⟨l, .prin⟩) ⟨l, .aux2⟩ b ([] :: occs) with
    | mk g2 occs1 =>
      rw [hbt] at hext
      have hlt2 : parent.node < g2.nodes.length := Nat.lt_of_lt_of_le hlt1 hext.len_le
      have hstep : (buildTermWLab ((g.alloc .lam).1.wire parent ⟨l, .prin⟩) ⟨l, .aux2⟩ b ([] :: occs) (next + 1)
          (wlabSet2 wlab parent ⟨l, .prin⟩ [.atom next])).1 parent = [.atom next] := by
        rw [buildTermWLab_old _ _ _ _ _ _ hne_l2 hlt1]
        simp [wlabSet2]
      cases occs1 with
      | nil => exact hstep
      | cons varOccs _ =>
        dsimp only
        rw [wireFanTreeWLab_old g2 ⟨l, .aux1⟩ varOccs _ hne_l1 hlt2]
        exact hstep
  | app f a =>
    simp only [buildTermWLab]
    set ap := g.nodes.length
    have hlt1 : parent.node < ((g.alloc .app).1.wire parent ⟨ap, .aux1⟩).nodes.length := by
      simp only [wire_length, alloc_length]; exact Nat.lt_succ_of_lt hp
    have hne_ap0 : parent ≠ ⟨ap, .prin⟩ := fun h => Nat.ne_of_lt hp (congrArg Endpoint.node h)
    have hne_ap2 : parent ≠ ⟨ap, .aux2⟩ := fun h => Nat.ne_of_lt hp (congrArg Endpoint.node h)
    have hext := (buildTerm_extends_and_mem ((g.alloc .app).1.wire parent ⟨ap, .aux1⟩) ⟨ap, .prin⟩ f occs).1
    cases hbf : buildTerm ((g.alloc .app).1.wire parent ⟨ap, .aux1⟩) ⟨ap, .prin⟩ f occs with
    | mk g2 occs1 =>
      rw [hbf] at hext
      have hlt2 : parent.node < g2.nodes.length := Nat.lt_of_lt_of_le hlt1 hext.len_le
      rw [buildTermWLab_old _ _ _ _ _ _ hne_ap2 hlt2, buildTermWLab_old _ _ _ _ _ _ hne_ap0 hlt1]
      simp [wlabSet2]

/-- Positive (producer) non-`fan`, non-`era` endpoints in `g`: every such endpoint gets
a unique single-atom label `[.atom id]` in `termToNetWLab t`. -/
def isTermPos (g : Net) (e : Endpoint) : Prop :=
  g.Active e ∧
    ((g.kindOf e.node = .root ∧ e.port = .prin) ∨
     (g.kindOf e.node = .lam ∧ e.port = .aux2) ∨
     (g.kindOf e.node = .app ∧ (e.port = .prin ∨ e.port = .aux2)))

/-- Partial wire-label invariant during `buildTerm` / `wireFanTree`.
`U` is the set of unwired endpoints; `U'` is the subset of `isTermPos` endpoints not yet labeled. -/
structure PartialWLab (g : Net) (wlab : Endpoint → Label)
    (U U' : Endpoint → Prop) (next : Nat) : Prop where
  symm : ∀ e, g.Active e → ¬ U e → wlab (g.get e) = wlab e
  fan_prin : ∀ f, f < g.nodes.length → g.kindOf f = .fan → wlab ⟨f, .prin⟩ = []
  fan_target : ∀ f, f < g.nodes.length → g.kindOf f = .fan → ¬ U ⟨f, .prin⟩ →
      (g.kindOf (g.get ⟨f, .prin⟩).node = .fan ∧
        ((g.get ⟨f, .prin⟩).port = .aux1 ∨ (g.get ⟨f, .prin⟩).port = .aux2) ∧
        (g.get ⟨f, .prin⟩).node < f) ∨
      (g.kindOf (g.get ⟨f, .prin⟩).node = .lam ∧ (g.get ⟨f, .prin⟩).port = .aux1)
  pos_atom : ∀ e, isTermPos g e → ¬ U' e → ∃ id < next, wlab e = [.atom id]
  pos_inj : ∀ e₁ e₂, isTermPos g e₁ → isTermPos g e₂ → ¬ U' e₁ → ¬ U' e₂ →
      wlab e₁ = wlab e₂ → e₁ = e₂

theorem PartialWLab.congr {g : Net} {wlab : Endpoint → Label}
    {U₁ U₂ U₁' U₂' : Endpoint → Prop} {next : Nat}
    (h : PartialWLab g wlab U₁ U₁' next)
    (hU : ∀ e, U₁ e ↔ U₂ e) (hU' : ∀ e, isTermPos g e → (U₁' e ↔ U₂' e)) :
    PartialWLab g wlab U₂ U₂' next where
  symm e he hnu := h.symm e he (mt (hU e).mp hnu)
  fan_prin := h.fan_prin
  fan_target f hf hk hnu := h.fan_target f hf hk (mt (hU _).mp hnu)
  pos_atom e he hnu := h.pos_atom e he (mt (hU' e he).mp hnu)
  pos_inj e₁ e₂ h1 h2 hnu1 hnu2 heq :=
    h.pos_inj e₁ e₂ h1 h2 (mt (hU' e₁ h1).mp hnu1) (mt (hU' e₂ h2).mp hnu2) heq

private theorem isTermPos_wire {g : Net} {a b e : Endpoint} :
    isTermPos (g.wire a b) e ↔ isTermPos g e := by
  simp only [isTermPos, Net.Active, wire_length, kindOf_wire]

private theorem isTermPos_alloc_old {g : Net} {k : NodeKind} {e : Endpoint}
    (hlt : e.node < g.nodes.length) :
    isTermPos (g.alloc k).1 e ↔ isTermPos g e := by
  simp only [isTermPos, Net.Active, alloc_length, kindOf_alloc_old g k hlt]
  constructor
  · rintro ⟨⟨_, hp⟩, hk⟩; exact ⟨⟨hlt, hp⟩, hk⟩
  · rintro ⟨⟨_, hp⟩, hk⟩; exact ⟨⟨Nat.lt_succ_of_lt hlt, hp⟩, hk⟩

private theorem isTermPos_alloc_not_fan_era {g : Net} {k : NodeKind}
    (hk : k = .fan ∨ k = .era) {e : Endpoint} :
    isTermPos (g.alloc k).1 e ↔ isTermPos g e := by
  by_cases hlt : e.node < g.nodes.length
  · exact isTermPos_alloc_old hlt
  · constructor
    · rintro ⟨⟨hlt', _⟩, h⟩
      simp only [alloc_length] at hlt'
      have heq : e.node = g.nodes.length := by dsimp [NodeId] at hlt hlt' ⊢; omega
      rw [heq, kindOf_alloc_new] at h
      rcases hk with rfl | rfl <;> rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · rintro ⟨⟨hlt', _⟩, _⟩; exact absurd hlt' hlt

theorem PartialWLab.step_wireFanTree {g : Net} {wlab : Endpoint → Label}
    {U U' : Endpoint → Prop} {next : Nat}
    (hWF : g.PartialWF U) (hw : PartialWLab g wlab U U' next)
    {src : Endpoint} {ps : List Endpoint}
    (hsrc : U src) (hps : ∀ p ∈ ps, U p)
    (hsrc_nm : src ∉ ps) (hnd : ps.Nodup)
    (hps_nf : ∀ p ∈ ps, g.kindOf p.node ≠ .fan)
    (hsrc_ok : (g.kindOf src.node = .fan ∧ (src.port = .aux1 ∨ src.port = .aux2)) ∨
               (g.kindOf src.node = .lam ∧ src.port = .aux1)) :
    PartialWLab (Net.wireFanTree g src ps) (wireFanTreeWLab g src ps wlab)
      (fun e => U e ∧ e ≠ src ∧ e ∉ ps) U' next := by
  induction ps generalizing g wlab U src with
  | nil =>
    simp only [Net.wireFanTree, alloc_snd, wireFanTreeWLab]
    set er := g.nodes.length
    have hsrc_lt := (hWF.unwired_active src hsrc).1
    have hne_se : src ≠ ⟨er, .prin⟩ := fun h => Nat.ne_of_lt hsrc_lt (congrArg Endpoint.node h)
    have hsrc_not_pos : ¬ isTermPos g src := by
      rintro ⟨_, ⟨hk, _⟩ | ⟨hk, hp⟩ | ⟨hk, _⟩⟩ <;> rcases hsrc_ok with ⟨hk2, _⟩ | ⟨hk2, hp2⟩ <;>
        simp_all
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro e he hnu
      have he_lt : e.node < g.nodes.length + 1 := by simpa [wire_length, alloc_length] using he.1
      by_cases he1 : e = src
      · rcases he1 with rfl
        rw [get_wire_left _ (by simp [alloc_length]; exact Nat.lt_succ_of_lt hsrc_lt) hne_se]
        simp [wlabSet2]
      · by_cases he2 : e = ⟨er, .prin⟩
        · rcases he2 with rfl
          rw [get_wire_right _ (by simp [er, alloc_length])]
          simp [wlabSet2]
        · have hlt_e : e.node < g.nodes.length := by
            by_contra hge
            have heq : e.node = er := by dsimp [NodeId] at hge he_lt ⊢; omega
            have hpt := he.2; rw [kindOf_wire, heq, kindOf_alloc_new] at hpt
            cases e with | mk n pt =>
            simp only at heq; subst heq
            cases pt with
            | prin => exact he2 rfl
            | aux1 => simp [NodeKind.hasPort] at hpt
            | aux2 => simp [NodeKind.hasPort] at hpt
          have hnu_e : ¬ U e := fun hu => hnu ⟨hu, he1, List.not_mem_nil⟩
          have hA_e : g.Active e := ⟨hlt_e, by have := he.2; rwa [kindOf_wire, kindOf_alloc_old g .era hlt_e] at this⟩
          have ht_old : g.get e ≠ src := fun h => (hWF.wired_target_active e hA_e hnu_e).2 (h ▸ hsrc)
          have ht_lt : (g.get e).node < g.nodes.length := (hWF.wired_target_active e hA_e hnu_e).1.1
          rw [get_wire_ne _ (Ne.symm he1) (Ne.symm he2), get_alloc_old g .era hlt_e]
          simp only [wlabSet2]
          have ha1 : (e == src) = false := beq_false_of_ne he1
          have ha2 : (e == ⟨er, .prin⟩) = false := beq_false_of_ne he2
          have hb1 : (g.get e == src) = false := beq_false_of_ne ht_old
          have hb2 : (g.get e == ⟨er, .prin⟩) = false :=
            beq_false_of_ne (fun h => Nat.ne_of_lt ht_lt (congrArg Endpoint.node h))
          simp [ha1, ha2, hb1, hb2, hw.symm e hA_e hnu_e]
    · intro f hf hk
      simp only [wire_length, alloc_length] at hf
      rw [kindOf_wire] at hk
      have hlt : f < g.nodes.length := by
        by_contra hge; have heq : f = er := by omega
        rw [heq, kindOf_alloc_new] at hk; cases hk
      rw [kindOf_alloc_old g .era hlt] at hk
      have hne1 : ⟨f, .prin⟩ ≠ src := fun h => by
        rw [← h] at hsrc_ok
        rcases hsrc_ok with ⟨_, h1 | h2⟩ | ⟨hk2, _⟩
        · cases h1
        · cases h2
        · rw [hk] at hk2; cases hk2
      have hne2 : (⟨f, .prin⟩ : Endpoint) ≠ ⟨er, .prin⟩ := fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h)
      simp only [wlabSet2, beq_false_of_ne hne1, beq_false_of_ne hne2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      exact hw.fan_prin f hlt hk
    · intro f hf hk hnu
      simp only [wire_length, alloc_length] at hf
      rw [kindOf_wire] at hk
      have hlt : f < g.nodes.length := by
        by_contra hge; have heq : f = er := by omega
        rw [heq, kindOf_alloc_new] at hk; cases hk
      rw [kindOf_alloc_old g .era hlt] at hk
      have hne1 : ⟨f, .prin⟩ ≠ src := fun h => by
        rw [← h] at hsrc_ok
        rcases hsrc_ok with ⟨_, h1 | h2⟩ | ⟨hk2, _⟩
        · cases h1
        · cases h2
        · rw [hk] at hk2; cases hk2
      have hne2 : (⟨f, .prin⟩ : Endpoint) ≠ ⟨er, .prin⟩ := fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h)
      have hnu0 : ¬ U ⟨f, .prin⟩ := fun hu => hnu ⟨hu, hne1, List.not_mem_nil⟩
      have hA : g.Active ⟨f, .prin⟩ := ⟨hlt, by simp [hk, NodeKind.hasPort]⟩
      have ht_lt : (g.get ⟨f, .prin⟩).node < g.nodes.length := (hWF.wired_target_active _ hA hnu0).1.1
      rw [get_wire_ne _ (Ne.symm hne1) (Ne.symm hne2), get_alloc_old g .era hlt, kindOf_wire, kindOf_alloc_old g .era ht_lt]
      exact hw.fan_target f hlt hk hnu0
    · intro e he hnu'
      rw [isTermPos_wire, isTermPos_alloc_not_fan_era (Or.inr rfl)] at he
      have hne1 : e ≠ src := fun h => hsrc_not_pos (h ▸ he)
      have hne2 : e ≠ ⟨er, .prin⟩ := fun h => Nat.ne_of_lt he.1.1 (congrArg Endpoint.node h)
      simp only [wlabSet2, beq_false_of_ne hne1, beq_false_of_ne hne2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      exact hw.pos_atom e he hnu'
    · intro e₁ e₂ h1 h2 hnu1 hnu2 heq
      rw [isTermPos_wire, isTermPos_alloc_not_fan_era (Or.inr rfl)] at h1 h2
      have h1a : e₁ ≠ src := fun h => hsrc_not_pos (h ▸ h1)
      have h1b : e₁ ≠ ⟨er, .prin⟩ := fun h => Nat.ne_of_lt h1.1.1 (congrArg Endpoint.node h)
      have h2a : e₂ ≠ src := fun h => hsrc_not_pos (h ▸ h2)
      have h2b : e₂ ≠ ⟨er, .prin⟩ := fun h => Nat.ne_of_lt h2.1.1 (congrArg Endpoint.node h)
      simp only [wlabSet2, beq_false_of_ne h1a, beq_false_of_ne h1b, beq_false_of_ne h2a, beq_false_of_ne h2b,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte] at heq
      exact hw.pos_inj e₁ e₂ h1 h2 hnu1 hnu2 heq
  | cons p rest ih =>
    cases rest with
    | nil =>
      simp only [Net.wireFanTree, wireFanTreeWLab]
      have hpU : U p := hps p (by simp)
      have hsrc_lt := (hWF.unwired_active src hsrc).1
      have hp_lt := (hWF.unwired_active p hpU).1
      have hne_sp : src ≠ p := fun h => hsrc_nm (h ▸ by simp)
      have hsrc_not_pos : ¬ isTermPos g src := by
        rintro ⟨_, ⟨hk, _⟩ | ⟨hk, hp⟩ | ⟨hk, _⟩⟩ <;> rcases hsrc_ok with ⟨hk2, _⟩ | ⟨hk2, hp2⟩ <;>
          simp_all
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro e he hnu
        by_cases he1 : e = src
        · rcases he1 with rfl; rw [get_wire_left _ hsrc_lt hne_sp]; simp [beq_false_of_ne hne_sp.symm]
        · by_cases he2 : e = p
          · rcases he2 with rfl; rw [get_wire_right _ hp_lt]; simp [beq_false_of_ne hne_sp.symm]
          · have hnu_e : ¬ U e := fun hu => hnu ⟨hu, he1, by simp [he2]⟩
            have hA_e : g.Active e := by simpa [Net.Active, wire_length, kindOf_wire] using he
            have ht_ne : g.get e ≠ src := fun h => (hWF.wired_target_active e hA_e hnu_e).2 (h ▸ hsrc)
            rw [get_wire_ne _ (Ne.symm he1) (Ne.symm he2)]
            simp [beq_false_of_ne he1, beq_false_of_ne ht_ne, hw.symm e hA_e hnu_e]
      · intro f hf hk
        simp only [wire_length] at hf; rw [kindOf_wire] at hk
        have hne1 : ⟨f, .prin⟩ ≠ src := by
          rintro rfl; rcases hsrc_ok with ⟨_, h1 | h2⟩ | ⟨hk2, _⟩ <;> simp_all
        simp [beq_false_of_ne hne1, hw.fan_prin f hf hk]
      · intro f hf hk hnu
        simp only [wire_length] at hf; rw [kindOf_wire] at hk
        have hne1 : ⟨f, .prin⟩ ≠ src := fun h => by
          rw [← h] at hsrc_ok
          rcases hsrc_ok with ⟨_, h1 | h2⟩ | ⟨hk2, _⟩
          · cases h1
          · cases h2
          · rw [hk] at hk2; cases hk2
        have hne2 : ⟨f, .prin⟩ ≠ p := fun h => hps_nf p (by simp) (by rw [← h]; exact hk)
        have hnu0 : ¬ U ⟨f, .prin⟩ := fun hu => hnu ⟨hu, hne1, by simp [hne2]⟩
        rw [get_wire_ne _ (Ne.symm hne1) (Ne.symm hne2), kindOf_wire]
        exact hw.fan_target f hf hk hnu0
      · intro e he hnu'
        rw [isTermPos_wire] at he
        have hne1 : e ≠ src := fun h => hsrc_not_pos (h ▸ he)
        simp [beq_false_of_ne hne1]; exact hw.pos_atom e he hnu'
      · intro e₁ e₂ h1 h2 hnu1 hnu2 heq
        rw [isTermPos_wire] at h1 h2
        have h1a : e₁ ≠ src := fun h => hsrc_not_pos (h ▸ h1)
        have h2a : e₂ ≠ src := fun h => hsrc_not_pos (h ▸ h2)
        simp only [beq_false_of_ne h1a, beq_false_of_ne h2a, Bool.false_eq_true, ↓reduceIte] at heq
        exact hw.pos_inj e₁ e₂ h1 h2 hnu1 hnu2 heq
    | cons p2 rest' =>
      simp only [Net.wireFanTree, alloc_snd, wireFanTreeWLab]
      set f := g.nodes.length
      have hpU : U p := hps p (by simp)
      have hnd_cons := List.nodup_cons.mp hnd
      have hsrc_lt := (hWF.unwired_active src hsrc).1
      have hp_lt := (hWF.unwired_active p hpU).1
      have hsrc_not_pos : ¬ isTermPos g src := by
        rintro ⟨_, ⟨hk, _⟩ | ⟨hk, hp⟩ | ⟨hk, _⟩⟩ <;> rcases hsrc_ok with ⟨hk2, _⟩ | ⟨hk2, hp2⟩ <;>
          simp_all
      have hne_sf : src ≠ ⟨f, .prin⟩ := fun h => Nat.ne_of_lt hsrc_lt (congrArg Endpoint.node h)
      have hne_fp : ⟨f, .aux1⟩ ≠ p := fun h => Nat.ne_of_lt hp_lt (congrArg Endpoint.node h).symm
      have hne_sp : src ≠ p := fun h => hsrc_nm (h ▸ by simp)
      have ha_wf := hWF.alloc (k := .fan) (by decide)
      have hw1_wf := ha_wf.wire (Or.inl hsrc) (Or.inr ⟨rfl, rfl⟩) hne_sf
      have hf1U : (U ⟨f, .aux1⟩ ∨ (f = f ∧ NodeKind.fan.hasPort .aux1 = true)) ∧
          (⟨f, .aux1⟩ : Endpoint) ≠ src ∧ (⟨f, .aux1⟩ : Endpoint) ≠ ⟨f, .prin⟩ :=
        ⟨Or.inr ⟨rfl, rfl⟩, fun h => Nat.ne_of_lt hsrc_lt (congrArg Endpoint.node h).symm, by intro h; cases h⟩
      have hpU' : (U p ∨ (p.node = f ∧ NodeKind.fan.hasPort p.port = true)) ∧
          p ≠ src ∧ p ≠ ⟨f, .prin⟩ :=
        ⟨Or.inl hpU, hne_sp.symm, fun h => Nat.ne_of_lt hp_lt (congrArg Endpoint.node h)⟩
      have hw2_wf := hw1_wf.wire hf1U hpU' hne_fp
      set g1 := ((g.alloc .fan).1.wire src ⟨f, .prin⟩).wire ⟨f, .aux1⟩ p
      set w1 := wlabSet2 (fun e => if e == ⟨f, .aux1⟩ then wlab p else wlab e) src ⟨f, .prin⟩ []
      let U1 : Endpoint → Prop := fun e =>
        ((U e ∨ (e.node = f ∧ NodeKind.fan.hasPort e.port = true)) ∧ e ≠ src ∧ e ≠ ⟨f, .prin⟩) ∧
        e ≠ ⟨f, .aux1⟩ ∧ e ≠ p
      have hw1 : PartialWLab g1 w1 U1 U' next := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro e he hnu
          have he_lt : e.node < f + 1 := by simpa [g1, f, wire_length, alloc_length] using he.1
          have hne_pf : p ≠ ⟨f, .prin⟩ := fun h => Nat.ne_of_lt hp_lt (congrArg Endpoint.node h)
          have hne_f1s : (⟨f, .aux1⟩ : Endpoint) ≠ src := fun h => Nat.ne_of_lt hsrc_lt (congrArg Endpoint.node h).symm
          have hne_f1fp : (⟨f, .aux1⟩ : Endpoint) ≠ ⟨f, .prin⟩ := by intro h; cases h
          by_cases he_fa1 : e = ⟨f, .aux1⟩
          · rw [he_fa1]
            rw [show g1.get ⟨f, .aux1⟩ = p from
              get_wire_left _ (by simp [f, wire_length, alloc_length]) hne_fp]
            simp only [w1, wlabSet2, beq_false_of_ne hne_sp.symm, beq_false_of_ne hne_pf,
              beq_false_of_ne hne_fp.symm, beq_false_of_ne hne_f1s, beq_false_of_ne hne_f1fp,
              Bool.or_self, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
          · by_cases he_p : e = p
            · rw [he_p]
              rw [show g1.get p = ⟨f, .aux1⟩ from
                get_wire_right _ (by simp [wire_length, alloc_length]; exact Nat.lt_succ_of_lt hp_lt)]
              simp only [w1, wlabSet2, beq_false_of_ne hne_sp.symm, beq_false_of_ne hne_pf,
                beq_false_of_ne hne_fp.symm, beq_false_of_ne hne_f1s, beq_false_of_ne hne_f1fp,
                Bool.or_self, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
            · by_cases he_s : e = src
              · rw [he_s]
                rw [show g1.get src = ⟨f, .prin⟩ by
                  rw [get_wire_ne _ (Ne.symm (he_s ▸ he_fa1)) (Ne.symm (he_s ▸ he_p))]
                  exact get_wire_left _ (by simp [alloc_length]; exact Nat.lt_succ_of_lt hsrc_lt) hne_sf]
                simp [w1, wlabSet2]
              · by_cases he_fp : e = ⟨f, .prin⟩
                · rw [he_fp]
                  rw [show g1.get ⟨f, .prin⟩ = src by
                    rw [get_wire_ne _ (Ne.symm (he_fp ▸ he_fa1)) (Ne.symm (he_fp ▸ he_p))]
                    exact get_wire_right _ (by simp [f, alloc_length])]
                  simp [w1, wlabSet2]
                · have hlt_e : e.node < f := by
                    by_contra hge
                    have heq : e.node = f := by dsimp [NodeId] at hge he_lt ⊢; omega
                    cases e with | mk n pt =>
                    simp only at heq; subst heq
                    cases pt with
                    | prin => exact he_fp rfl
                    | aux1 => exact he_fa1 rfl
                    | aux2 =>
                      exact hnu ⟨⟨Or.inr ⟨rfl, rfl⟩, he_s, he_fp⟩, he_fa1, he_p⟩
                  have hnu_e : ¬ U e := fun hu => hnu ⟨⟨Or.inl hu, he_s, he_fp⟩, he_fa1, he_p⟩
                  have hA_e : g.Active e := ⟨hlt_e, by
                    have := he.2; rwa [kindOf_wire, kindOf_wire, kindOf_alloc_old g .fan hlt_e] at this⟩
                  have ht_lt : (g.get e).node < f := (hWF.wired_target_active e hA_e hnu_e).1.1
                  have ht_ne_s : g.get e ≠ src := fun h => (hWF.wired_target_active e hA_e hnu_e).2 (h ▸ hsrc)
                  have ht_ne_f1 : g.get e ≠ ⟨f, .aux1⟩ := fun h => Nat.ne_of_lt ht_lt (congrArg Endpoint.node h)
                  have ht_ne_fp : g.get e ≠ ⟨f, .prin⟩ := fun h => Nat.ne_of_lt ht_lt (congrArg Endpoint.node h)
                  rw [get_wire_ne _ (Ne.symm he_fa1) (Ne.symm he_p), get_wire_ne _ (Ne.symm he_s) (Ne.symm he_fp),
                    get_alloc_old g .fan hlt_e]
                  simp only [w1, wlabSet2, beq_false_of_ne he_s, beq_false_of_ne he_fp, beq_false_of_ne he_fa1,
                    beq_false_of_ne ht_ne_s, beq_false_of_ne ht_ne_fp, beq_false_of_ne ht_ne_f1,
                    Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                  exact hw.symm e hA_e hnu_e
        · intro i hi hk
          simp only [g1, wire_length, alloc_length] at hi
          rw [kindOf_wire, kindOf_wire] at hk
          by_cases hif : i = f
          · subst hif; simp [w1, wlabSet2]
          · have hlt : i < f := by omega
            rw [kindOf_alloc_old g .fan hlt] at hk
            have hne1 : ⟨i, .prin⟩ ≠ src := fun h => by
              rw [← h] at hsrc_ok
              rcases hsrc_ok with ⟨_, h1 | h2⟩ | ⟨hk2, _⟩
              · cases h1
              · cases h2
              · rw [hk] at hk2; cases hk2
            have hne2 : (⟨i, .prin⟩ : Endpoint) ≠ ⟨f, .prin⟩ := fun h => hif (congrArg Endpoint.node h)
            have hne3 : (⟨i, .prin⟩ : Endpoint) ≠ ⟨f, .aux1⟩ := fun h => hif (congrArg Endpoint.node h)
            simp only [w1, wlabSet2, beq_false_of_ne hne1, beq_false_of_ne hne2, beq_false_of_ne hne3,
              Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            exact hw.fan_prin i hlt hk
        · intro i hi hk hnu
          simp only [g1, wire_length, alloc_length] at hi
          rw [kindOf_wire, kindOf_wire] at hk
          by_cases hif : i = f
          · rw [hif]
            rw [show g1.get ⟨f, .prin⟩ = src by
              rw [get_wire_ne _ (by intro h; cases h) (fun h => Nat.ne_of_lt hp_lt (congrArg Endpoint.node h))]
              exact get_wire_right _ (by simp [f, alloc_length])]
            rw [kindOf_wire, kindOf_wire, kindOf_alloc_old g .fan hsrc_lt]
            rcases hsrc_ok with ⟨hk_s, hp_s⟩ | ⟨hk_s, hp_s⟩
            · exact Or.inl ⟨hk_s, hp_s, hsrc_lt⟩
            · exact Or.inr ⟨hk_s, hp_s⟩
          · have hlt : i < f := by omega
            rw [kindOf_alloc_old g .fan hlt] at hk
            have hne_s : ⟨i, .prin⟩ ≠ src := fun h => by
              rw [← h] at hsrc_ok
              rcases hsrc_ok with ⟨_, h1 | h2⟩ | ⟨hk2, _⟩
              · cases h1
              · cases h2
              · rw [hk] at hk2; cases hk2
            have hne_fp : (⟨i, .prin⟩ : Endpoint) ≠ ⟨f, .prin⟩ := fun h => hif (congrArg Endpoint.node h)
            have hne_f1 : (⟨i, .prin⟩ : Endpoint) ≠ ⟨f, .aux1⟩ := fun h => hif (congrArg Endpoint.node h)
            have hne_p : ⟨i, .prin⟩ ≠ p := fun h => hps_nf p (by simp) (by rw [← h]; exact hk)
            have hnu0 : ¬ U ⟨i, .prin⟩ := fun hu => hnu ⟨⟨Or.inl hu, hne_s, hne_fp⟩, hne_f1, hne_p⟩
            have hA : g.Active ⟨i, .prin⟩ := ⟨hlt, by simp [hk, NodeKind.hasPort]⟩
            have ht_lt : (g.get ⟨i, .prin⟩).node < f := (hWF.wired_target_active _ hA hnu0).1.1
            rw [get_wire_ne _ (Ne.symm hne_f1) (Ne.symm hne_p), get_wire_ne _ (Ne.symm hne_s) (Ne.symm hne_fp),
              get_alloc_old g .fan hlt, kindOf_wire, kindOf_wire, kindOf_alloc_old g .fan ht_lt]
            exact hw.fan_target i hlt hk hnu0
        · intro e he hnu'
          rw [isTermPos_wire, isTermPos_wire, isTermPos_alloc_not_fan_era (Or.inl rfl)] at he
          have hne_s : e ≠ src := fun h => hsrc_not_pos (h ▸ he)
          have hne_fp : e ≠ ⟨f, .prin⟩ := fun h => Nat.ne_of_lt he.1.1 (congrArg Endpoint.node h)
          have hne_f1 : e ≠ ⟨f, .aux1⟩ := fun h => Nat.ne_of_lt he.1.1 (congrArg Endpoint.node h)
          simp only [w1, wlabSet2, beq_false_of_ne hne_s, beq_false_of_ne hne_fp, beq_false_of_ne hne_f1,
            Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          exact hw.pos_atom e he hnu'
        · intro e₁ e₂ h1 h2 hnu1 hnu2 heq
          rw [isTermPos_wire, isTermPos_wire, isTermPos_alloc_not_fan_era (Or.inl rfl)] at h1 h2
          have h1s : e₁ ≠ src := fun h => hsrc_not_pos (h ▸ h1)
          have h1fp : e₁ ≠ ⟨f, .prin⟩ := fun h => Nat.ne_of_lt h1.1.1 (congrArg Endpoint.node h)
          have h1f1 : e₁ ≠ ⟨f, .aux1⟩ := fun h => Nat.ne_of_lt h1.1.1 (congrArg Endpoint.node h)
          have h2s : e₂ ≠ src := fun h => hsrc_not_pos (h ▸ h2)
          have h2fp : e₂ ≠ ⟨f, .prin⟩ := fun h => Nat.ne_of_lt h2.1.1 (congrArg Endpoint.node h)
          have h2f1 : e₂ ≠ ⟨f, .aux1⟩ := fun h => Nat.ne_of_lt h2.1.1 (congrArg Endpoint.node h)
          simp only [w1, wlabSet2, beq_false_of_ne h1s, beq_false_of_ne h1fp, beq_false_of_ne h1f1,
            beq_false_of_ne h2s, beq_false_of_ne h2fp, beq_false_of_ne h2f1,
            Bool.or_self, Bool.false_eq_true, ↓reduceIte] at heq
          exact hw.pos_inj e₁ e₂ h1 h2 hnu1 hnu2 heq
      have hrec := ih hw2_wf hw1 (src := ⟨f, .aux2⟩)
        ⟨⟨Or.inr ⟨rfl, rfl⟩, fun h => Nat.ne_of_lt hsrc_lt (congrArg Endpoint.node h).symm, (by intro h; cases h)⟩,
         (by intro h; cases h), fun h => Nat.ne_of_lt hp_lt (congrArg Endpoint.node h).symm⟩
        (fun q hq => by
          have hqU := hps q (by simp [hq]); have hqlt := (hWF.unwired_active q hqU).1
          exact ⟨⟨Or.inl hqU, fun h => hsrc_nm (h ▸ by simp [hq]),
            fun h => Nat.ne_of_lt hqlt (congrArg Endpoint.node h)⟩,
            fun h => Nat.ne_of_lt hqlt (congrArg Endpoint.node h),
            fun h => hnd_cons.1 (h ▸ hq)⟩)
        (fun hm => Nat.ne_of_lt (hWF.unwired_active _ (hps ⟨f, .aux2⟩ (List.mem_cons_of_mem p hm))).1 rfl)
        hnd_cons.2
        (fun q hq => by
          have hqlt := (hWF.unwired_active q (hps q (by simp [hq]))).1
          rw [kindOf_wire, kindOf_wire, kindOf_alloc_old g .fan hqlt]
          exact hps_nf q (by simp [hq]))
        (Or.inl ⟨by simp [g1, f, kindOf_wire, kindOf_alloc_new], Or.inr rfl⟩)
      refine hrec.congr (fun e => ?_) (fun _ _ => Iff.rfl)
      constructor
      · rintro ⟨⟨⟨hu | ⟨hn, _⟩, hne_s, hne_fp⟩, hne_f1, hne_p⟩, hne_f2, hnot_r⟩
        · exact ⟨hu, hne_s, by simp [hne_p, hnot_r]⟩
        · cases e with | mk n pt =>
          simp only at hn; subst hn
          cases pt with
          | prin => exact absurd rfl hne_fp
          | aux1 => exact absurd rfl hne_f1
          | aux2 => exact absurd rfl hne_f2
      · rintro ⟨hu, hne_s, hnot_m⟩
        have hlt := (hWF.unwired_active e hu).1
        refine ⟨⟨⟨Or.inl hu, hne_s, fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h)⟩,
          fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h),
          fun h => hnot_m (h ▸ by simp)⟩,
          fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h),
          fun hm => hnot_m (by simp [hm])⟩

theorem buildTerm_partialWLab {t : Term} :
    ∀ {g : Net} {wlab : Endpoint → Label}
      {parent : Endpoint} {occs : List (List Endpoint)} {extra : Endpoint → Prop} {next : Nat},
      t.ClosedAt occs.length →
      parent ∉ occs.flatten →
      ¬ extra parent →
      (∀ e ∈ occs.flatten, ¬ extra e) →
      occs.flatten.Nodup →
      g.PartialWF (fun e => e = parent ∨ e ∈ occs.flatten ∨ extra e) →
      isTermPos g parent →
      (∀ e ∈ occs.flatten, g.kindOf e.node ≠ .fan ∧ (g.kindOf e.node = .lam → e.port ≠ .aux1)) →
      PartialWLab g wlab
        (fun e => e = parent ∨ e ∈ occs.flatten ∨ extra e)
        (fun e => e = parent ∨ extra e) next →
      let res := buildTerm g parent t occs
      let wres := buildTermWLab g parent t occs next wlab
      PartialWLab res.1 wres.1
        (fun e => e ∈ res.2.flatten ∨ extra e) extra wres.2 := by
  induction t with
  | var n =>
    intro g wlab parent occs extra next hcl hp_nm hp_ne hoccs_ne hnd hWF hpos _ hw
    simp only [Term.ClosedAt] at hcl
    simp only [buildTerm, buildTermWLab]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro e he hnu
      have hnu0 : ¬ (e = parent ∨ e ∈ occs.flatten ∨ extra e) := by
        rintro (rfl | hm | hex)
        · exact hnu (Or.inl (by rw [mem_flatten_addOcc hcl]; exact Or.inl rfl))
        · exact hnu (Or.inl (by rw [mem_flatten_addOcc hcl]; exact Or.inr hm))
        · exact hnu (Or.inr hex)
      have hne1 : e ≠ parent := fun h => hnu0 (Or.inl h)
      have hne2 : g.get e ≠ parent := fun h => (hWF.wired_target_active e he hnu0).2 (h ▸ Or.inl rfl)
      simp [beq_false_of_ne hne1, beq_false_of_ne hne2, hw.symm e he hnu0]
    · intro f hf hk
      have hne : ⟨f, .prin⟩ ≠ parent := by
        rintro rfl; rcases hpos.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp_all
      simp [beq_false_of_ne hne, hw.fan_prin f hf hk]
    · intro f hf hk hnu
      have hnu0 : ¬ (⟨f, .prin⟩ = parent ∨ ⟨f, .prin⟩ ∈ occs.flatten ∨ extra ⟨f, .prin⟩) := by
        rintro (heq | hm | hex)
        · exact hnu (Or.inl (by rw [mem_flatten_addOcc hcl]; exact Or.inl heq))
        · exact hnu (Or.inl (by rw [mem_flatten_addOcc hcl]; exact Or.inr hm))
        · exact hnu (Or.inr hex)
      exact hw.fan_target f hf hk hnu0
    · intro e he hnu'
      by_cases hep : e = parent
      · subst hep; exact ⟨next, Nat.lt_succ_self _, by simp⟩
      · simp only [beq_false_of_ne hep, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨id, hid, heq⟩ := hw.pos_atom e he (fun h => h.elim hep hnu')
        exact ⟨id, Nat.lt_succ_of_lt hid, heq⟩
    · intro e₁ e₂ h1 h2 hnu1 hnu2 heq
      by_cases hp1 : e₁ = parent <;> by_cases hp2 : e₂ = parent
      · rw [hp1, hp2]
      · subst hp1
        simp only [beq_self_eq_true, ↓reduceIte, beq_false_of_ne hp2, Bool.false_eq_true] at heq
        obtain ⟨id, hid, he2⟩ := hw.pos_atom e₂ h2 (fun h => h.elim hp2 hnu2)
        rw [he2] at heq; simp only [List.cons.injEq, Letter.atom.injEq] at heq; omega
      · subst hp2
        simp only [beq_self_eq_true, ↓reduceIte, beq_false_of_ne hp1, Bool.false_eq_true] at heq
        obtain ⟨id, hid, he1⟩ := hw.pos_atom e₁ h1 (fun h => h.elim hp1 hnu1)
        rw [he1] at heq; simp only [List.cons.injEq, Letter.atom.injEq] at heq; omega
      · simp only [beq_false_of_ne hp1, beq_false_of_ne hp2, Bool.false_eq_true, ↓reduceIte] at heq
        exact hw.pos_inj e₁ e₂ h1 h2 (fun h => h.elim hp1 hnu1) (fun h => h.elim hp2 hnu2) heq
  | lam b ih =>
    intro g wlab parent occs extra next hcl hp_nm hp_ne hoccs_ne hnd hWF hpos hoccs_nf hw
    simp only [Term.ClosedAt] at hcl
    simp only [buildTerm, alloc_snd, buildTermWLab]
    set l := g.nodes.length
    have hp_lt := hpos.1.1
    have hne_pl : parent ≠ ⟨l, .prin⟩ := fun h => Nat.ne_of_lt hp_lt (congrArg Endpoint.node h)
    have halloc_wf := hWF.alloc (k := .lam) (by decide)
    have hwire_wf := halloc_wf.wire (Or.inl (Or.inl rfl)) (Or.inr ⟨rfl, rfl⟩) hne_pl
    let extra' : Endpoint → Prop := fun e => e = ⟨l, .aux1⟩ ∨ extra e
    set g1 := (g.alloc .lam).1.wire parent ⟨l, .prin⟩
    set w1 := wlabSet2 wlab parent ⟨l, .prin⟩ [.atom next]
    have hU2 : ∀ e, ((e = parent ∨ e ∈ occs.flatten ∨ extra e) ∨ (e.node = l ∧ NodeKind.lam.hasPort e.port = true)) ∧
        e ≠ parent ∧ e ≠ ⟨l, .prin⟩ ↔ (e = ⟨l, .aux2⟩ ∨ e ∈ ([] :: occs).flatten ∨ extra' e) := by
      intro e; simp only [List.flatten_cons, List.nil_append, extra']
      constructor
      · rintro ⟨(rfl | hm | he) | ⟨hn, _⟩, hne1, hne2⟩
        · exact absurd rfl hne1
        · exact Or.inr (Or.inl hm)
        · exact Or.inr (Or.inr (Or.inr he))
        · cases e with | mk n pt =>
          simp only at hn; subst hn
          cases pt with
          | prin => exact absurd rfl hne2
          | aux1 => exact Or.inr (Or.inr (Or.inl rfl))
          | aux2 => exact Or.inl rfl
      · rintro (rfl | hm | rfl | he)
        · exact ⟨Or.inr ⟨rfl, rfl⟩, fun h => Nat.ne_of_lt hp_lt (congrArg Endpoint.node h).symm, by intro h; cases h⟩
        · have hlt := (hWF.unwired_active e (Or.inr (Or.inl hm))).1
          exact ⟨Or.inl (Or.inr (Or.inl hm)), fun h => hp_nm (h ▸ hm),
            fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h)⟩
        · exact ⟨Or.inr ⟨rfl, rfl⟩, fun h => Nat.ne_of_lt hp_lt (congrArg Endpoint.node h).symm, by intro h; cases h⟩
        · have hlt := (hWF.unwired_active e (Or.inr (Or.inr he))).1
          exact ⟨Or.inl (Or.inr (Or.inr he)), fun h => hp_ne (h ▸ he),
            fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h)⟩
    have hWF2 := hwire_wf.congr hU2
    have hw2 : PartialWLab g1 w1
        (fun e => e = ⟨l, .aux2⟩ ∨ e ∈ ([] :: occs).flatten ∨ extra' e)
        (fun e => e = ⟨l, .aux2⟩ ∨ extra' e) (next + 1) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro e he hnu
        by_cases he1 : e = parent
        · rw [he1]
          rw [show g1.get parent = ⟨l, .prin⟩ from
            get_wire_left _ (by simp [alloc_length]; exact Nat.lt_succ_of_lt hp_lt) hne_pl]
          simp [w1, wlabSet2]
        · by_cases he2 : e = ⟨l, .prin⟩
          · rw [he2]
            rw [show g1.get ⟨l, .prin⟩ = parent from
              get_wire_right _ (by simp [l, alloc_length])]
            simp [w1, wlabSet2]
          · have hlt_e : e.node < l := by
              by_contra hge
              have he_lt : e.node < l + 1 := by simpa [g1, l, wire_length, alloc_length] using he.1
              have heq : e.node = l := by dsimp [NodeId] at hge he_lt ⊢; omega
              cases e with | mk n pt =>
              simp only at heq; subst heq
              cases pt with
              | prin => exact he2 rfl
              | aux1 => exact hnu (Or.inr (Or.inr (Or.inl rfl)))
              | aux2 => exact hnu (Or.inl rfl)
            have hnu0 : ¬ (e = parent ∨ e ∈ occs.flatten ∨ extra e) := by
              rintro (rfl | hm | hex)
              · exact he1 rfl
              · exact hnu (Or.inr (Or.inl (by simpa using hm)))
              · exact hnu (Or.inr (Or.inr (Or.inr hex)))
            have hA_e : g.Active e := ⟨hlt_e, by
              have := he.2; rwa [kindOf_wire, kindOf_alloc_old g .lam hlt_e] at this⟩
            have ht_lt : (g.get e).node < l := (hWF.wired_target_active e hA_e hnu0).1.1
            have ht_ne_p : g.get e ≠ parent := fun h => (hWF.wired_target_active e hA_e hnu0).2 (h ▸ Or.inl rfl)
            have ht_ne_l : g.get e ≠ ⟨l, .prin⟩ := fun h => Nat.ne_of_lt ht_lt (congrArg Endpoint.node h)
            rw [get_wire_ne _ (Ne.symm he1) (Ne.symm he2), get_alloc_old g .lam hlt_e]
            simp only [w1, wlabSet2, beq_false_of_ne he1, beq_false_of_ne he2, beq_false_of_ne ht_ne_p,
              beq_false_of_ne ht_ne_l, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            exact hw.symm e hA_e hnu0
      · intro f hf hk
        simp only [g1, wire_length, alloc_length] at hf; rw [kindOf_wire] at hk
        have hlt : f < l := by
          by_contra hge; have heq : f = l := by omega
          rw [heq, kindOf_alloc_new] at hk; cases hk
        rw [kindOf_alloc_old g .lam hlt] at hk
        have hne1 : ⟨f, .prin⟩ ≠ parent := fun h => by
          have hp2 := hpos.2; rw [← h] at hp2
          rcases hp2 with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;> rw [hk] at h' <;> cases h'
        have hne2 : (⟨f, .prin⟩ : Endpoint) ≠ ⟨l, .prin⟩ := fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h)
        simp only [w1, wlabSet2, beq_false_of_ne hne1, beq_false_of_ne hne2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        exact hw.fan_prin f hlt hk
      · intro f hf hk hnu
        simp only [g1, wire_length, alloc_length] at hf; rw [kindOf_wire] at hk
        have hlt : f < l := by
          by_contra hge; have heq : f = l := by omega
          rw [heq, kindOf_alloc_new] at hk; cases hk
        rw [kindOf_alloc_old g .lam hlt] at hk
        have hne1 : ⟨f, .prin⟩ ≠ parent := fun h => by
          have hp2 := hpos.2; rw [← h] at hp2
          rcases hp2 with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;> rw [hk] at h' <;> cases h'
        have hne2 : (⟨f, .prin⟩ : Endpoint) ≠ ⟨l, .prin⟩ := fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h)
        have hnu0 : ¬ (⟨f, .prin⟩ = parent ∨ ⟨f, .prin⟩ ∈ occs.flatten ∨ extra ⟨f, .prin⟩) := by
          rintro (h | hm | hex)
          · exact hne1 h
          · exact hnu (Or.inr (Or.inl (by simpa using hm)))
          · exact hnu (Or.inr (Or.inr (Or.inr hex)))
        have hA : g.Active ⟨f, .prin⟩ := ⟨hlt, by simp [hk, NodeKind.hasPort]⟩
        have ht_lt : (g.get ⟨f, .prin⟩).node < l := (hWF.wired_target_active _ hA hnu0).1.1
        rw [get_wire_ne _ (Ne.symm hne1) (Ne.symm hne2), get_alloc_old g .lam hlt, kindOf_wire, kindOf_alloc_old g .lam ht_lt]
        exact hw.fan_target f hlt hk hnu0
      · intro e he hnu'
        have hne_l : e.node < l := by
          by_contra hge
          have he_lt : e.node < l + 1 := by simpa [g1, l, wire_length, alloc_length] using he.1.1
          have heq : e.node = l := by dsimp [NodeId] at hge he_lt ⊢; omega
          have hk := he.2; rw [kindOf_wire, heq, kindOf_alloc_new] at hk
          cases e with | mk n pt =>
          simp only at heq; subst heq
          rcases hk with ⟨h, _⟩ | ⟨_, hp⟩ | ⟨h, _⟩
          · cases h
          · simp only at hp; exact hnu' (Or.inl (by rw [hp]))
          · cases h
        rw [isTermPos_wire, isTermPos_alloc_old hne_l] at he
        by_cases hep : e = parent
        · subst hep; exact ⟨next, Nat.lt_succ_self _, by simp [w1, wlabSet2]⟩
        · have hne2 : e ≠ ⟨l, .prin⟩ := fun h => Nat.ne_of_lt hne_l (congrArg Endpoint.node h)
          simp only [w1, wlabSet2, beq_false_of_ne hep, beq_false_of_ne hne2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨id, hid, heq⟩ := hw.pos_atom e he (fun h => h.elim hep (fun hex => hnu' (Or.inr (Or.inr hex))))
          exact ⟨id, Nat.lt_succ_of_lt hid, heq⟩
      · intro e₁ e₂ h1 h2 hnu1 hnu2 heq
        have hlt_of : ∀ e, isTermPos g1 e → ¬ (e = ⟨l, .aux2⟩ ∨ extra' e) → e.node < l := by
          intro e he hnu'
          by_contra hge
          have he_lt : e.node < l + 1 := by simpa [g1, l, wire_length, alloc_length] using he.1.1
          have heqn : e.node = l := by dsimp [NodeId] at hge he_lt ⊢; omega
          have hk := he.2; rw [kindOf_wire, heqn, kindOf_alloc_new] at hk
          cases e with | mk n pt =>
          simp only at heqn; subst heqn
          rcases hk with ⟨h, _⟩ | ⟨_, hp⟩ | ⟨h, _⟩
          · cases h
          · simp only at hp; exact hnu' (Or.inl (by rw [hp]))
          · cases h
        have hlt1 := hlt_of e₁ h1 hnu1
        have hlt2 := hlt_of e₂ h2 hnu2
        rw [isTermPos_wire, isTermPos_alloc_old hlt1] at h1
        rw [isTermPos_wire, isTermPos_alloc_old hlt2] at h2
        have h1l : e₁ ≠ ⟨l, .prin⟩ := fun h => Nat.ne_of_lt hlt1 (congrArg Endpoint.node h)
        have h2l : e₂ ≠ ⟨l, .prin⟩ := fun h => Nat.ne_of_lt hlt2 (congrArg Endpoint.node h)
        by_cases hp1 : e₁ = parent <;> by_cases hp2 : e₂ = parent
        · rw [hp1, hp2]
        · subst hp1
          simp only [w1, wlabSet2, beq_self_eq_true, Bool.true_or, ↓reduceIte,
            beq_false_of_ne hp2, beq_false_of_ne h2l, Bool.or_self, Bool.false_eq_true] at heq
          obtain ⟨id, hid, he2⟩ := hw.pos_atom e₂ h2 (fun h => h.elim hp2 (fun hex => hnu2 (Or.inr (Or.inr hex))))
          rw [he2] at heq; simp only [List.cons.injEq, Letter.atom.injEq] at heq; omega
        · subst hp2
          simp only [w1, wlabSet2, beq_self_eq_true, Bool.true_or, ↓reduceIte,
            beq_false_of_ne hp1, beq_false_of_ne h1l, Bool.or_self, Bool.false_eq_true] at heq
          obtain ⟨id, hid, he1⟩ := hw.pos_atom e₁ h1 (fun h => h.elim hp1 (fun hex => hnu1 (Or.inr (Or.inr hex))))
          rw [he1] at heq; simp only [List.cons.injEq, Letter.atom.injEq] at heq; omega
        · simp only [w1, wlabSet2, beq_false_of_ne hp1, beq_false_of_ne h1l,
            beq_false_of_ne hp2, beq_false_of_ne h2l, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at heq
          exact hw.pos_inj e₁ e₂ h1 h2
            (fun h => h.elim hp1 (fun hex => hnu1 (Or.inr (Or.inr hex))))
            (fun h => h.elim hp2 (fun hex => hnu2 (Or.inr (Or.inr hex)))) heq
    have hl2_nm : ⟨l, .aux2⟩ ∉ ([] :: occs).flatten := by
      simp only [List.flatten_cons, List.nil_append]
      intro hm; exact Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inl hm))).1 rfl
    have hl2_ne : ¬ extra' ⟨l, .aux2⟩ := by
      rintro (h | he); cases h; exact Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inr he))).1 rfl
    have hoccs_ne' : ∀ e ∈ ([] :: occs).flatten, ¬ extra' e := by
      simp only [List.flatten_cons, List.nil_append]; intro e hm; rintro (rfl | he)
      · exact Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inl hm))).1 rfl
      · exact hoccs_ne e hm he
    have hl2_pos : isTermPos g1 ⟨l, .aux2⟩ :=
      ⟨⟨by simp [g1, l, wire_length, alloc_length], by simp [g1, l, kindOf_wire, kindOf_alloc_new, NodeKind.hasPort]⟩,
       Or.inr (Or.inl ⟨by simp [g1, l, kindOf_wire, kindOf_alloc_new], rfl⟩)⟩
    have hcl_b : b.ClosedAt ([] :: occs).length := by simpa using hcl
    have hwf_rec := buildTerm_partialWF (extra := extra') hcl_b hl2_nm hl2_ne hoccs_ne' (by simpa using hnd) hWF2
    have hnf_rec := buildTerm_occs_ne_fan g1 ⟨l, .aux2⟩ b ([] :: occs)
      ⟨by simp [g1, l, wire_length, alloc_length], by simp [g1, l, kindOf_wire, kindOf_alloc_new], fun _ h => by cases h⟩
      (fun e he => by
        simp only [List.flatten_cons, List.nil_append] at he
        have hlt := (hWF.unwired_active e (Or.inr (Or.inl he))).1
        exact ⟨by simp [g1, wire_length, alloc_length]; exact Nat.lt_succ_of_lt hlt,
          by rw [kindOf_wire, kindOf_alloc_old g .lam hlt]; exact (hoccs_nf e he).1,
          fun hk => (hoccs_nf e he).2 (by rw [kindOf_wire, kindOf_alloc_old g .lam hlt] at hk; exact hk)⟩)
    have hw_rec := ih (extra := extra') hcl_b hl2_nm hl2_ne hoccs_ne' (by simpa using hnd) hWF2 hl2_pos
      (fun e he => by
        simp only [List.flatten_cons, List.nil_append] at he
        have hlt := (hWF.unwired_active e (Or.inr (Or.inl he))).1
        exact ⟨by rw [kindOf_wire, kindOf_alloc_old g .lam hlt]; exact (hoccs_nf e he).1,
          fun hk => (hoccs_nf e he).2 (by rw [kindOf_wire, kindOf_alloc_old g .lam hlt] at hk; exact hk)⟩) hw2
    have hext12 := (buildTerm_extends_and_mem g1 ⟨l, .aux2⟩ b ([] :: occs)).1
    cases hbt : buildTerm g1 ⟨l, .aux2⟩ b ([] :: occs) with
    | mk g3 occs1 =>
      rw [hbt] at hwf_rec hw_rec hext12 hnf_rec
      rcases hwf_rec with ⟨hlen1, hnd1, hne1, hWF3⟩
      cases occs1 with
      | nil => simp at hlen1
      | cons varOccs occs2 =>
        simp only [List.flatten_cons] at hnd1 hne1 hWF3 hw_rec
        have hnd_app := List.nodup_append.mp hnd1
        have hl1_nv : ⟨l, .aux1⟩ ∉ varOccs := fun hm => hne1 ⟨l, .aux1⟩ (List.mem_append_left _ hm) (Or.inl rfl)
        have hkl3 : g3.kindOf l = .lam := by
          rw [hext12.kind_old l (by simp [g1, l, wire_length, alloc_length]), kindOf_wire, kindOf_alloc_new]
        have hft := hw_rec.step_wireFanTree hWF3 (src := ⟨l, .aux1⟩) (ps := varOccs)
          (Or.inr (Or.inl rfl)) (fun p hp => Or.inl (List.mem_append_left _ hp)) hl1_nv hnd_app.1
          (fun p hp => (hnf_rec p (by simp [hp])).2.1)
          (Or.inr ⟨hkl3, rfl⟩)
        refine hft.congr (fun e => ?_) (fun e he => ?_)
        · constructor
          · rintro ⟨hmem | (rfl | hex), hne_l1, hnot_v⟩
            · rcases List.mem_append.mp hmem with hv | ho
              · exact absurd hv hnot_v
              · exact Or.inl ho
            · exact absurd rfl hne_l1
            · exact Or.inr hex
          · rintro (ho | hex)
            · refine ⟨Or.inl (List.mem_append_right _ ho), ?_, ?_⟩
              · intro heq; subst heq; exact hne1 _ (List.mem_append_right _ ho) (Or.inl rfl)
              · intro hv; exact hnd_app.2.2 e hv e ho rfl
            · refine ⟨Or.inr (Or.inr hex), ?_, ?_⟩
              · intro heq; subst heq
                exact Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inr hex))).1 rfl
              · intro hv; exact hne1 e (List.mem_append_left _ hv) (Or.inr hex)
        · have hext_ft := wireFanTree_extends g3 ⟨l, .aux1⟩ varOccs
          have hl_lt3 : l < g3.nodes.length := by
            have := hext12.len_le; simp only [g1, wire_length, alloc_length] at this; omega
          have hkl_ft : (wireFanTree g3 ⟨l, .aux1⟩ varOccs).kindOf l = .lam := by
            rw [hext_ft.kind_old l hl_lt3]; exact hkl3
          constructor
          · rintro (rfl | hex)
            · exfalso
              rcases he.2 with ⟨hk, _⟩ | ⟨_, hp⟩ | ⟨hk, _⟩
              · simp only at hk; rw [hkl_ft] at hk; cases hk
              · cases hp
              · simp only at hk; rw [hkl_ft] at hk; cases hk
            · exact hex
          · exact Or.inr
  | app f a ihf iha =>
    intro g wlab parent occs extra next hcl hp_nm hp_ne hoccs_ne hnd hWF hpos hoccs_nf hw
    simp only [Term.ClosedAt] at hcl
    simp only [buildTerm, alloc_snd, buildTermWLab]
    set ap := g.nodes.length
    have hp_lt := hpos.1.1
    have hne_pap : parent ≠ ⟨ap, .aux1⟩ := fun h => Nat.ne_of_lt hp_lt (congrArg Endpoint.node h)
    have halloc_wf := hWF.alloc (k := .app) (by decide)
    have hwire_wf := halloc_wf.wire (Or.inl (Or.inl rfl)) (Or.inr ⟨rfl, rfl⟩) hne_pap
    let extra_f : Endpoint → Prop := fun e => e = ⟨ap, .aux2⟩ ∨ extra e
    set g1 := (g.alloc .app).1.wire parent ⟨ap, .aux1⟩
    set w1 := wlabSet2 wlab parent ⟨ap, .aux1⟩ [.atom next]
    have hU2 : ∀ e, ((e = parent ∨ e ∈ occs.flatten ∨ extra e) ∨ (e.node = ap ∧ NodeKind.app.hasPort e.port = true)) ∧
        e ≠ parent ∧ e ≠ ⟨ap, .aux1⟩ ↔ (e = ⟨ap, .prin⟩ ∨ e ∈ occs.flatten ∨ extra_f e) := by
      intro e; simp only [extra_f]
      constructor
      · rintro ⟨(rfl | hm | he) | ⟨hn, _⟩, hne1, hne2⟩
        · exact absurd rfl hne1
        · exact Or.inr (Or.inl hm)
        · exact Or.inr (Or.inr (Or.inr he))
        · cases e with | mk n pt =>
          simp only at hn; subst hn
          cases pt with
          | prin => exact Or.inl rfl
          | aux1 => exact absurd rfl hne2
          | aux2 => exact Or.inr (Or.inr (Or.inl rfl))
      · rintro (rfl | hm | rfl | he)
        · exact ⟨Or.inr ⟨rfl, rfl⟩, fun h => Nat.ne_of_lt hp_lt (congrArg Endpoint.node h).symm, by intro h; cases h⟩
        · have hlt := (hWF.unwired_active e (Or.inr (Or.inl hm))).1
          exact ⟨Or.inl (Or.inr (Or.inl hm)), fun h => hp_nm (h ▸ hm),
            fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h)⟩
        · exact ⟨Or.inr ⟨rfl, rfl⟩, fun h => Nat.ne_of_lt hp_lt (congrArg Endpoint.node h).symm, by intro h; cases h⟩
        · have hlt := (hWF.unwired_active e (Or.inr (Or.inr he))).1
          exact ⟨Or.inl (Or.inr (Or.inr he)), fun h => hp_ne (h ▸ he),
            fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h)⟩
    have hWF2 := hwire_wf.congr hU2
    have hw2 : PartialWLab g1 w1
        (fun e => e = ⟨ap, .prin⟩ ∨ e ∈ occs.flatten ∨ extra_f e)
        (fun e => e = ⟨ap, .prin⟩ ∨ extra_f e) (next + 1) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro e he hnu
        by_cases he1 : e = parent
        · rw [he1]
          rw [show g1.get parent = ⟨ap, .aux1⟩ from
            get_wire_left _ (by simp [alloc_length]; exact Nat.lt_succ_of_lt hp_lt) hne_pap]
          simp [w1, wlabSet2]
        · by_cases he2 : e = ⟨ap, .aux1⟩
          · rw [he2]
            rw [show g1.get ⟨ap, .aux1⟩ = parent from
              get_wire_right _ (by simp [ap, alloc_length])]
            simp [w1, wlabSet2]
          · have hlt_e : e.node < ap := by
              by_contra hge
              have he_lt : e.node < ap + 1 := by simpa [g1, ap, wire_length, alloc_length] using he.1
              have heq : e.node = ap := by dsimp [NodeId] at hge he_lt ⊢; omega
              cases e with | mk n pt =>
              simp only at heq; subst heq
              cases pt with
              | prin => exact hnu (Or.inl rfl)
              | aux1 => exact he2 rfl
              | aux2 => exact hnu (Or.inr (Or.inr (Or.inl rfl)))
            have hnu0 : ¬ (e = parent ∨ e ∈ occs.flatten ∨ extra e) := by
              rintro (rfl | hm | hex)
              · exact he1 rfl
              · exact hnu (Or.inr (Or.inl hm))
              · exact hnu (Or.inr (Or.inr (Or.inr hex)))
            have hA_e : g.Active e := ⟨hlt_e, by
              have := he.2; rwa [kindOf_wire, kindOf_alloc_old g .app hlt_e] at this⟩
            have ht_lt : (g.get e).node < ap := (hWF.wired_target_active e hA_e hnu0).1.1
            have ht_ne_p : g.get e ≠ parent := fun h => (hWF.wired_target_active e hA_e hnu0).2 (h ▸ Or.inl rfl)
            have ht_ne_ap : g.get e ≠ ⟨ap, .aux1⟩ := fun h => Nat.ne_of_lt ht_lt (congrArg Endpoint.node h)
            rw [get_wire_ne _ (Ne.symm he1) (Ne.symm he2), get_alloc_old g .app hlt_e]
            simp only [w1, wlabSet2, beq_false_of_ne he1, beq_false_of_ne he2, beq_false_of_ne ht_ne_p,
              beq_false_of_ne ht_ne_ap, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            exact hw.symm e hA_e hnu0
      · intro f hf hk
        simp only [g1, wire_length, alloc_length] at hf; rw [kindOf_wire] at hk
        have hlt : f < ap := by
          by_contra hge; have heq : f = ap := by omega
          rw [heq, kindOf_alloc_new] at hk; cases hk
        rw [kindOf_alloc_old g .app hlt] at hk
        have hne1 : ⟨f, .prin⟩ ≠ parent := fun h => by
          have hp2 := hpos.2; rw [← h] at hp2
          rcases hp2 with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;> rw [hk] at h' <;> cases h'
        have hne2 : (⟨f, .prin⟩ : Endpoint) ≠ ⟨ap, .aux1⟩ := fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h)
        simp only [w1, wlabSet2, beq_false_of_ne hne1, beq_false_of_ne hne2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        exact hw.fan_prin f hlt hk
      · intro f hf hk hnu
        simp only [g1, wire_length, alloc_length] at hf; rw [kindOf_wire] at hk
        have hlt : f < ap := by
          by_contra hge; have heq : f = ap := by omega
          rw [heq, kindOf_alloc_new] at hk; cases hk
        rw [kindOf_alloc_old g .app hlt] at hk
        have hne1 : ⟨f, .prin⟩ ≠ parent := fun h => by
          have hp2 := hpos.2; rw [← h] at hp2
          rcases hp2 with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;> rw [hk] at h' <;> cases h'
        have hne2 : (⟨f, .prin⟩ : Endpoint) ≠ ⟨ap, .aux1⟩ := fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h)
        have hnu0 : ¬ (⟨f, .prin⟩ = parent ∨ ⟨f, .prin⟩ ∈ occs.flatten ∨ extra ⟨f, .prin⟩) := by
          rintro (h | hm | hex)
          · exact hne1 h
          · exact hnu (Or.inr (Or.inl hm))
          · exact hnu (Or.inr (Or.inr (Or.inr hex)))
        have hA : g.Active ⟨f, .prin⟩ := ⟨hlt, by simp [hk, NodeKind.hasPort]⟩
        have ht_lt : (g.get ⟨f, .prin⟩).node < ap := (hWF.wired_target_active _ hA hnu0).1.1
        rw [get_wire_ne _ (Ne.symm hne1) (Ne.symm hne2), get_alloc_old g .app hlt, kindOf_wire, kindOf_alloc_old g .app ht_lt]
        exact hw.fan_target f hlt hk hnu0
      · intro e he hnu'
        have hlt_e : e.node < ap := by
          by_contra hge
          have he_lt : e.node < ap + 1 := by simpa [g1, ap, wire_length, alloc_length] using he.1.1
          have heqn : e.node = ap := by dsimp [NodeId] at hge he_lt ⊢; omega
          have hk := he.2; rw [kindOf_wire, heqn, kindOf_alloc_new] at hk
          cases e with | mk n pt =>
          simp only at heqn; subst heqn
          rcases hk with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hp | hp⟩
          · cases h
          · cases h
          · simp only at hp; exact hnu' (Or.inl (by rw [hp]))
          · simp only at hp; exact hnu' (Or.inr (Or.inl (by rw [hp])))
        rw [isTermPos_wire, isTermPos_alloc_old hlt_e] at he
        by_cases hep : e = parent
        · subst hep; exact ⟨next, Nat.lt_succ_self _, by simp [w1, wlabSet2]⟩
        · have hne2 : e ≠ ⟨ap, .aux1⟩ := fun h => Nat.ne_of_lt hlt_e (congrArg Endpoint.node h)
          simp only [w1, wlabSet2, beq_false_of_ne hep, beq_false_of_ne hne2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨id, hid, heq⟩ := hw.pos_atom e he (fun h => h.elim hep (fun hex => hnu' (Or.inr (Or.inr hex))))
          exact ⟨id, Nat.lt_succ_of_lt hid, heq⟩
      · intro e₁ e₂ h1 h2 hnu1 hnu2 heq
        have hlt_of : ∀ e, isTermPos g1 e → ¬ (e = ⟨ap, .prin⟩ ∨ extra_f e) → e.node < ap := by
          intro e he hnu'
          by_contra hge
          have he_lt : e.node < ap + 1 := by simpa [g1, ap, wire_length, alloc_length] using he.1.1
          have heqn : e.node = ap := by dsimp [NodeId] at hge he_lt ⊢; omega
          have hk := he.2; rw [kindOf_wire, heqn, kindOf_alloc_new] at hk
          cases e with | mk n pt =>
          simp only at heqn; subst heqn
          rcases hk with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hp | hp⟩
          · cases h
          · cases h
          · simp only at hp; exact hnu' (Or.inl (by rw [hp]))
          · simp only at hp; exact hnu' (Or.inr (Or.inl (by rw [hp])))
        have hlt1 := hlt_of e₁ h1 hnu1
        have hlt2 := hlt_of e₂ h2 hnu2
        rw [isTermPos_wire, isTermPos_alloc_old hlt1] at h1
        rw [isTermPos_wire, isTermPos_alloc_old hlt2] at h2
        have h1a : e₁ ≠ ⟨ap, .aux1⟩ := fun h => Nat.ne_of_lt hlt1 (congrArg Endpoint.node h)
        have h2a : e₂ ≠ ⟨ap, .aux1⟩ := fun h => Nat.ne_of_lt hlt2 (congrArg Endpoint.node h)
        by_cases hp1 : e₁ = parent <;> by_cases hp2 : e₂ = parent
        · rw [hp1, hp2]
        · subst hp1
          simp only [w1, wlabSet2, beq_self_eq_true, Bool.true_or, ↓reduceIte,
            beq_false_of_ne hp2, beq_false_of_ne h2a, Bool.or_self, Bool.false_eq_true] at heq
          obtain ⟨id, hid, he2⟩ := hw.pos_atom e₂ h2 (fun h => h.elim hp2 (fun hex => hnu2 (Or.inr (Or.inr hex))))
          rw [he2] at heq; simp only [List.cons.injEq, Letter.atom.injEq] at heq; omega
        · subst hp2
          simp only [w1, wlabSet2, beq_self_eq_true, Bool.true_or, ↓reduceIte,
            beq_false_of_ne hp1, beq_false_of_ne h1a, Bool.or_self, Bool.false_eq_true] at heq
          obtain ⟨id, hid, he1⟩ := hw.pos_atom e₁ h1 (fun h => h.elim hp1 (fun hex => hnu1 (Or.inr (Or.inr hex))))
          rw [he1] at heq; simp only [List.cons.injEq, Letter.atom.injEq] at heq; omega
        · simp only [w1, wlabSet2, beq_false_of_ne hp1, beq_false_of_ne h1a,
            beq_false_of_ne hp2, beq_false_of_ne h2a, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at heq
          exact hw.pos_inj e₁ e₂ h1 h2
            (fun h => h.elim hp1 (fun hex => hnu1 (Or.inr (Or.inr hex))))
            (fun h => h.elim hp2 (fun hex => hnu2 (Or.inr (Or.inr hex)))) heq
    have hap0_nm : ⟨ap, .prin⟩ ∉ occs.flatten := fun hm =>
      Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inl hm))).1 rfl
    have hap0_ne : ¬ extra_f ⟨ap, .prin⟩ := by
      rintro (h | he); cases h; exact Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inr he))).1 rfl
    have hoccs_nef : ∀ e ∈ occs.flatten, ¬ extra_f e := by
      intro e hm; rintro (rfl | he)
      · exact Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inl hm))).1 rfl
      · exact hoccs_ne e hm he
    have hap0_pos : isTermPos g1 ⟨ap, .prin⟩ :=
      ⟨⟨by simp [g1, ap, wire_length, alloc_length], by simp [g1, ap, kindOf_wire, kindOf_alloc_new, NodeKind.hasPort]⟩,
       Or.inr (Or.inr ⟨by simp [g1, ap, kindOf_wire, kindOf_alloc_new], Or.inl rfl⟩)⟩
    have hwf_f := buildTerm_partialWF (extra := extra_f) hcl.1 hap0_nm hap0_ne hoccs_nef hnd hWF2
    have hnf_f := buildTerm_occs_ne_fan g1 ⟨ap, .prin⟩ f occs
      ⟨by simp [g1, ap, wire_length, alloc_length], by simp [g1, ap, kindOf_wire, kindOf_alloc_new], fun h => by simp [g1, ap, kindOf_wire, kindOf_alloc_new] at h⟩
      (fun e he => by
        have hlt := (hWF.unwired_active e (Or.inr (Or.inl he))).1
        exact ⟨by simp [g1, wire_length, alloc_length]; exact Nat.lt_succ_of_lt hlt,
          by rw [kindOf_wire, kindOf_alloc_old g .app hlt]; exact (hoccs_nf e he).1,
          fun hk => (hoccs_nf e he).2 (by rw [kindOf_wire, kindOf_alloc_old g .app hlt] at hk; exact hk)⟩)
    have hw_f := ihf (extra := extra_f) hcl.1 hap0_nm hap0_ne hoccs_nef hnd hWF2 hap0_pos
      (fun e he => by
        have hlt := (hWF.unwired_active e (Or.inr (Or.inl he))).1
        exact ⟨by rw [kindOf_wire, kindOf_alloc_old g .app hlt]; exact (hoccs_nf e he).1,
          fun hk => (hoccs_nf e he).2 (by rw [kindOf_wire, kindOf_alloc_old g .app hlt] at hk; exact hk)⟩) hw2
    have hext12 := (buildTerm_extends_and_mem g1 ⟨ap, .prin⟩ f occs).1
    cases hbf : buildTerm g1 ⟨ap, .prin⟩ f occs with
    | mk g3 occs1 =>
      rw [hbf] at hwf_f hw_f hext12 hnf_f
      rcases hwf_f with ⟨hlen1, hnd1, hne1, hWF3⟩
      have hap2_nm : ⟨ap, .aux2⟩ ∉ occs1.flatten := fun hm => hne1 ⟨ap, .aux2⟩ hm (Or.inl rfl)
      have hap2_ne : ¬ extra ⟨ap, .aux2⟩ := fun he =>
        Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inr he))).1 rfl
      have hoccs1_ne : ∀ e ∈ occs1.flatten, ¬ extra e := fun e hm he => hne1 e hm (Or.inr he)
      have hU3 : ∀ e, (e ∈ occs1.flatten ∨ extra_f e) ↔ (e = ⟨ap, .aux2⟩ ∨ e ∈ occs1.flatten ∨ extra e) := by
        intro e; simp only [extra_f]; tauto
      have hU3' : ∀ e, isTermPos g3 e → (extra_f e ↔ (e = ⟨ap, .aux2⟩ ∨ extra e)) := fun _ _ => Iff.rfl
      have hap_lt3 : ap < g3.nodes.length := by
        have := hext12.len_le; simp only [g1, wire_length, alloc_length] at this; omega
      have hap_k3 : g3.kindOf ap = .app := by
        rw [hext12.kind_old ap (by simp [g1, ap, wire_length, alloc_length]), kindOf_wire, kindOf_alloc_new]
      have hap2_pos : isTermPos g3 ⟨ap, .aux2⟩ :=
        ⟨⟨hap_lt3, by simp [hap_k3, NodeKind.hasPort]⟩, Or.inr (Or.inr ⟨hap_k3, Or.inr rfl⟩)⟩
      exact iha (extra := extra) (hlen1 ▸ hcl.2) hap2_nm hap2_ne hoccs1_ne hnd1
        (hWF3.congr hU3) hap2_pos (fun e he => (hnf_f e he).2) (hw_f.congr hU3 hU3')

/-- Full wire-label properties on `Net.termToNet t` for any closed `t`. -/
theorem termToNet_wlab {t : Term} (hcl : t.Closed) :
    PartialWLab (termToNet t) (termToNetWLab t) (fun _ => False) (fun _ => False) (LTerm.freshLabelAux 0 t).2 := by
  unfold termToNet termToNetWLab
  let g0 : Net := { nodes := [{ kind := .root }] }
  have hWF0 : g0.PartialWF (fun e => e = ⟨0, .prin⟩ ∨ e ∈ ([] : List (List Endpoint)).flatten ∨ False) :=
    partialWF_init.congr fun e => by simp
  have hpos0 : isTermPos g0 ⟨0, .prin⟩ :=
    ⟨⟨by simp [g0], by simp [g0, kindOf, getNode, NodeKind.hasPort]⟩,
     Or.inl ⟨by simp [g0, kindOf, getNode], rfl⟩⟩
  have hw0 : PartialWLab g0 (fun _ => [])
      (fun e => e = ⟨0, .prin⟩ ∨ e ∈ ([] : List (List Endpoint)).flatten ∨ False)
      (fun e => e = ⟨0, .prin⟩ ∨ False) 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro e he hnu
      rcases he with ⟨hlt, hp⟩; simp [g0] at hlt
      cases e with | mk n pt =>
      have : n = 0 := by omega
      subst this; cases pt with
      | prin => exact absurd (Or.inl rfl) hnu
      | aux1 => simp [g0, kindOf, getNode, NodeKind.hasPort] at hp
      | aux2 => simp [g0, kindOf, getNode, NodeKind.hasPort] at hp
    · intro f hf hk; simp [g0] at hf
      have : f = 0 := by omega
      subst this; simp [g0, kindOf, getNode] at hk
    · intro f hf hk _; simp [g0] at hf
      have : f = 0 := by omega
      subst this; simp [g0, kindOf, getNode] at hk
    · intro e he hnu'
      rcases he with ⟨⟨hlt, _⟩, hk⟩; simp [g0] at hlt
      cases e with | mk n pt =>
      have : n = 0 := by omega
      subst this
      rcases hk with ⟨_, rfl⟩ | ⟨hk, _⟩ | ⟨hk, _⟩
      · exact absurd (Or.inl rfl) hnu'
      · simp [g0, kindOf, getNode] at hk
      · simp [g0, kindOf, getNode] at hk
    · intro e₁ _ h1 _ hnu1 _ _
      rcases h1 with ⟨⟨hlt, _⟩, hk⟩; simp [g0] at hlt
      cases e₁ with | mk n pt =>
      have : n = 0 := by omega
      subst this
      rcases hk with ⟨_, rfl⟩ | ⟨hk, _⟩ | ⟨hk, _⟩
      · exact absurd (Or.inl rfl) hnu1
      · simp [g0, kindOf, getNode] at hk
      · simp [g0, kindOf, getNode] at hk
  have hres := buildTerm_partialWLab (t := t) (g := g0) (wlab := fun _ => [])
    (parent := ⟨0, .prin⟩) (occs := []) (extra := fun _ => False) (next := 0)
    hcl (by simp) (by simp) (by simp) (by simp) hWF0 hpos0 (fun _ h => by simp at h) hw0
  have hlen := buildTerm_occs_length g0 ⟨0, .prin⟩ t []
  have heq : (buildTerm g0 ⟨0, .prin⟩ t []).2 = [] := List.eq_nil_of_length_eq_zero hlen
  have hsnd := buildTermWLab_snd_eq g0 ⟨0, .prin⟩ t [] 0 (fun _ => [])
  dsimp only at hres
  rw [hsnd] at hres
  exact hres.congr (fun e => by simp [heq]) (fun _ _ => Iff.rfl)

/-! ## Section 3: Initial Labeled Readback (`termToNet_readback`) -/

/-- A chain of `fan+` nodes with strictly decreasing node IDs `< bound` and empty `prin` labels,
leading directly to `⟨l, .aux1⟩`. -/
inductive FanChainBelow (g : Net) (wlab : Endpoint → Label) : Nat → Endpoint → NodeId → Prop where
  | direct {bound l} : g.kindOf l = .lam → FanChainBelow g wlab bound ⟨l, .aux1⟩ l
  | fan_aux1 {bound f l} : g.kindOf f = .fan → f < bound → wlab ⟨f, .prin⟩ = [] →
      FanChainBelow g wlab f (g.get ⟨f, .prin⟩) l → FanChainBelow g wlab bound ⟨f, .aux1⟩ l
  | fan_aux2 {bound f l} : g.kindOf f = .fan → f < bound → wlab ⟨f, .prin⟩ = [] →
      FanChainBelow g wlab f (g.get ⟨f, .prin⟩) l → FanChainBelow g wlab bound ⟨f, .aux2⟩ l

theorem FanChainBelow.mono {g : Net} {wlab : Endpoint → Label} {b₁ b₂ : Nat} {e : Endpoint} {l : NodeId}
    (h : FanChainBelow g wlab b₁ e l) (hle : b₁ ≤ b₂) :
    FanChainBelow g wlab b₂ e l := by
  cases h with
  | direct hk => exact .direct hk
  | fan_aux1 hk hlt hw hrest => exact .fan_aux1 hk (Nat.lt_of_lt_of_le hlt hle) hw hrest
  | fan_aux2 hk hlt hw hrest => exact .fan_aux2 hk (Nat.lt_of_lt_of_le hlt hle) hw hrest

theorem FanChainBelow.to_readback {g : Net} {wlab : Endpoint → Label}
    {bound : Nat} {e : Endpoint} {l : NodeId}
    (h : FanChainBelow g wlab bound e l) :
    ∀ {acc cs binders idx},
      (∀ c ∈ cs.map Prod.fst, bound ≤ c) →
      (∀ st : List Bool, lookupBinder l st binders 0 = some idx) →
      LReadbackIn g id wlab e acc cs binders (.var acc idx) := by
  induction h with
  | @direct bound l hk =>
    intro acc cs binders idx _ hlu
    exact .lam_var hk rfl (hlu (cs.map Prod.snd))
  | @fan_aux1 bound f l hk hlt hw hrest ih =>
    intro acc cs binders idx hge hlu
    have hnot : f ∉ cs.map Prod.fst := fun hm => Nat.not_lt_of_ge (hge f hm) hlt
    have hrec := ih (acc := acc ++ wlab ⟨f, .prin⟩) (cs := (f, false) :: cs) (binders := binders)
      (fun c hc => by
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact Nat.le_refl c
        · exact Nat.le_of_lt (Nat.lt_of_lt_of_le hlt (hge c hc'))) hlu
    rw [hw, List.append_nil] at hrec
    exact LReadbackIn.fan_aux1 (e := ⟨f, .aux1⟩) (color := id) hk rfl hnot (by
      rw [hw, List.append_nil]; exact hrec)
  | @fan_aux2 bound f l hk hlt hw hrest ih =>
    intro acc cs binders idx hge hlu
    have hnot : f ∉ cs.map Prod.fst := fun hm => Nat.not_lt_of_ge (hge f hm) hlt
    have hrec := ih (acc := acc ++ wlab ⟨f, .prin⟩) (cs := (f, true) :: cs) (binders := binders)
      (fun c hc => by
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact Nat.le_refl c
        · exact Nat.le_of_lt (Nat.lt_of_lt_of_le hlt (hge c hc'))) hlu
    rw [hw, List.append_nil] at hrec
    exact LReadbackIn.fan_aux2 (e := ⟨f, .aux2⟩) (color := id) hk rfl hnot (by
      rw [hw, List.append_nil]; exact hrec)

/-- Agreement between an intermediate net `(g, wlab)` (with unwired set `U` and unlabeled set `U'`)
and the final compiled net `(gF, wlabF)`. -/
structure NetWLabExtends (g gF : Net) (wlab wlabF : Endpoint → Label)
    (U U' : Endpoint → Prop) : Prop where
  len_le : g.nodes.length ≤ gF.nodes.length
  kind_old : ∀ i, i < g.nodes.length → gF.kindOf i = g.kindOf i
  get_old : ∀ e, g.Active e → ¬ U e → gF.get e = g.get e
  wlab_old : ∀ e, e.node < g.nodes.length → ¬ U' e → wlabF e = wlab e

theorem NetWLabExtends.trans {g₁ g₂ g₃ : Net} {w₁ w₂ w₃ : Endpoint → Label}
    {U₁ U₂ U₁' U₂' : Endpoint → Prop}
    (h12 : NetWLabExtends g₁ g₂ w₁ w₂ U₁ U₁')
    (h23 : NetWLabExtends g₂ g₃ w₂ w₃ U₂ U₂')
    (hU : ∀ e, g₁.Active e → U₂ e → U₁ e)
    (hU' : ∀ e, e.node < g₁.nodes.length → U₂' e → U₁' e) :
    NetWLabExtends g₁ g₃ w₁ w₃ U₁ U₁' where
  len_le := Nat.le_trans h12.len_le h23.len_le
  kind_old i hi := by rw [h23.kind_old i (Nat.lt_of_lt_of_le hi h12.len_le), h12.kind_old i hi]
  get_old e he hnu := by
    have he2 : g₂.Active e :=
      ⟨Nat.lt_of_lt_of_le he.1 h12.len_le, by rw [h12.kind_old e.node he.1]; exact he.2⟩
    rw [h23.get_old e he2 (fun hu2 => hnu (hU e he hu2)), h12.get_old e he hnu]
  wlab_old e he hnu := by
    rw [h23.wlab_old e (Nat.lt_of_lt_of_le he h12.len_le) (fun hu2 => hnu (hU' e he hu2)),
        h12.wlab_old e he hnu]

theorem wireFanTree_netWLabExtends (g : Net) (src : Endpoint) (ps : List Endpoint) (wlab : Endpoint → Label) :
    NetWLabExtends g (wireFanTree g src ps) wlab (wireFanTreeWLab g src ps wlab)
      (fun e => e = src ∨ e ∈ ps) (fun e => e = src) where
  len_le := (wireFanTree_extends g src ps).len_le
  kind_old := (wireFanTree_extends g src ps).kind_old
  get_old := (wireFanTree_extends g src ps).get_old
  wlab_old _ he hnu := wireFanTreeWLab_old g src ps wlab hnu he

theorem buildTerm_netWLabExtends (g : Net) (parent : Endpoint) (t : Term)
    (occs : List (List Endpoint)) (next : Nat) (wlab : Endpoint → Label) :
    NetWLabExtends g (buildTerm g parent t occs).1 wlab (buildTermWLab g parent t occs next wlab).1
      (fun e => e = parent ∨ e ∈ occs.flatten) (fun e => e = parent) where
  len_le := (buildTerm_extends_and_mem g parent t occs).1.len_le
  kind_old := (buildTerm_extends_and_mem g parent t occs).1.kind_old
  get_old := (buildTerm_extends_and_mem g parent t occs).1.get_old
  wlab_old _ he hnu := buildTermWLab_old g parent t occs next wlab hnu he

theorem wireFanTree_fanChain {g gF : Net} {wlab wlabF : Endpoint → Label}
    {U U' : Endpoint → Prop} {src : Endpoint} {ps : List Endpoint} {l : NodeId}
    (hWF : g.PartialWF U)
    (hsrc : U src) (hps : ∀ p ∈ ps, U p) (hsrc_nm : src ∉ ps) (hnd : ps.Nodup)
    (hext : NetWLabExtends (wireFanTree g src ps) gF (wireFanTreeWLab g src ps wlab) wlabF
      (fun e => U e ∧ e ≠ src ∧ e ∉ ps) U')
    (hfan_zero : ∀ f, f < gF.nodes.length → gF.kindOf f = .fan → wlabF ⟨f, .prin⟩ = [])
    (hsrc_chain : FanChainBelow gF wlabF g.nodes.length src l) :
    ∀ p ∈ ps, FanChainBelow gF wlabF (wireFanTree g src ps).nodes.length (gF.get p) l := by
  induction ps generalizing g wlab U src with
  | nil => intro p hp; cases hp
  | cons p rest ih =>
    cases rest with
    | nil =>
      intro q hq
      simp only [List.mem_singleton] at hq; subst hq
      have hqA := hWF.unwired_active q (hps q (by simp))
      have hget : gF.get q = src := by
        rw [hext.get_old q (by simpa [wireFanTree] using hqA) (by simp)]
        simp only [wireFanTree]; exact get_wire_right _ hqA.1
      rw [hget]
      simpa [wireFanTree, wire_length] using hsrc_chain
    | cons p2 rest' =>
      set f := g.nodes.length
      have hpU : U p := hps p (by simp)
      have hnd_cons := List.nodup_cons.mp hnd
      have hsrc_lt := (hWF.unwired_active src hsrc).1
      have hpA := hWF.unwired_active p hpU
      have hp_lt := hpA.1
      have hne_sf : src ≠ ⟨f, .prin⟩ := fun h => Nat.ne_of_lt hsrc_lt (congrArg Endpoint.node h)
      have hne_fp : ⟨f, .aux1⟩ ≠ p := fun h => Nat.ne_of_lt hp_lt (congrArg Endpoint.node h).symm
      have hne_sp : src ≠ p := fun h => hsrc_nm (h ▸ by simp)
      set g1 := ((g.alloc .fan).1.wire src ⟨f, .prin⟩).wire ⟨f, .aux1⟩ p
      set w1 := wlabSet2 (fun e => if e == ⟨f, .aux1⟩ then wlab p else wlab e) src ⟨f, .prin⟩ []
      have hext1 : NetWLabExtends g1 (wireFanTree g1 ⟨f, .aux2⟩ (p2 :: rest')) w1
          (wireFanTreeWLab g1 ⟨f, .aux2⟩ (p2 :: rest') w1)
          (fun e => e = ⟨f, .aux2⟩ ∨ e ∈ p2 :: rest') (fun e => e = ⟨f, .aux2⟩) :=
        wireFanTree_netWLabExtends g1 ⟨f, .aux2⟩ (p2 :: rest') w1
      have hlen1 : g1.nodes.length = f + 1 := by simp [g1, f, wire_length, alloc_length]
      have hf_lt_ft : f < (wireFanTree g src (p :: p2 :: rest')).nodes.length := by
        have : f + 1 ≤ (wireFanTree g1 ⟨f, .aux2⟩ (p2 :: rest')).nodes.length := hlen1 ▸ hext1.len_le
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self f) this
      have hf_lt_F : f < gF.nodes.length := Nat.lt_of_lt_of_le hf_lt_ft hext.len_le
      have hkf_ft : (wireFanTree g src (p :: p2 :: rest')).kindOf f = .fan := by
        change (wireFanTree g1 ⟨f, .aux2⟩ (p2 :: rest')).kindOf f = .fan
        rw [hext1.kind_old f (by rw [hlen1]; exact Nat.lt_succ_self f)]
        simp [g1, f, kindOf_wire, kindOf_alloc_new]
      have hkf : gF.kindOf f = .fan := by rw [hext.kind_old f hf_lt_ft]; exact hkf_ft
      have hfpA1 : g1.Active ⟨f, .prin⟩ :=
        ⟨by rw [hlen1]; exact Nat.lt_succ_self f, by simp [g1, f, kindOf_wire, kindOf_alloc_new, NodeKind.hasPort]⟩
      have hfp_get : gF.get ⟨f, .prin⟩ = src := by
        rw [hext.get_old ⟨f, .prin⟩ ⟨hf_lt_ft, by simp [hkf_ft, NodeKind.hasPort]⟩ (by
          rintro ⟨hu, _, _⟩; exact Nat.ne_of_lt (hWF.unwired_active _ hu).1 rfl)]
        change (wireFanTree g1 ⟨f, .aux2⟩ (p2 :: rest')).get ⟨f, .prin⟩ = src
        rw [hext1.get_old ⟨f, .prin⟩ hfpA1 (by
          rintro (h | hm); cases h
          exact Nat.ne_of_lt (hWF.unwired_active _ (hps ⟨f, .prin⟩ (List.mem_cons_of_mem p hm))).1 rfl)]
        rw [get_wire_ne _ (by intro h; cases h) (fun h => Nat.ne_of_lt hp_lt (congrArg Endpoint.node h))]
        exact get_wire_right _ (by simp [f, alloc_length])
      have hpA1 : g1.Active p :=
        ⟨by rw [hlen1]; exact Nat.lt_succ_of_lt hp_lt,
         by simp [g1, kindOf_wire, kindOf_alloc_old g .fan hp_lt, hpA.2]⟩
      have hp_get : gF.get p = ⟨f, .aux1⟩ := by
        have hp_lt_ft : p.node < (wireFanTree g src (p :: p2 :: rest')).nodes.length :=
          Nat.lt_of_lt_of_le hp_lt (Nat.le_of_lt hf_lt_ft)
        have hpA_ft : (wireFanTree g src (p :: p2 :: rest')).Active p := by
          refine ⟨hp_lt_ft, ?_⟩
          change ((wireFanTree g1 ⟨f, .aux2⟩ (p2 :: rest')).kindOf p.node).hasPort p.port = true
          rw [hext1.kind_old p.node hpA1.1]; exact hpA1.2
        rw [hext.get_old p hpA_ft (by simp)]
        change (wireFanTree g1 ⟨f, .aux2⟩ (p2 :: rest')).get p = ⟨f, .aux1⟩
        rw [hext1.get_old p hpA1 (by
          rintro (h | hm)
          · exact Nat.ne_of_lt hp_lt (congrArg Endpoint.node h)
          · exact hnd_cons.1 hm)]
        exact get_wire_right _ (by simp [wire_length, alloc_length]; exact Nat.lt_succ_of_lt hp_lt)
      have ha_wf := hWF.alloc (k := .fan) (by decide)
      have hw1_wf := ha_wf.wire (Or.inl hsrc) (Or.inr ⟨rfl, rfl⟩) hne_sf
      have hw2_wf := hw1_wf.wire
        ⟨Or.inr ⟨rfl, rfl⟩, fun h => Nat.ne_of_lt hsrc_lt (congrArg Endpoint.node h).symm, by intro h; cases h⟩
        ⟨Or.inl hpU, hne_sp.symm, fun h => Nat.ne_of_lt hp_lt (congrArg Endpoint.node h)⟩ hne_fp
      let U1 : Endpoint → Prop := fun e =>
        ((U e ∨ (e.node = f ∧ NodeKind.fan.hasPort e.port = true)) ∧ e ≠ src ∧ e ≠ ⟨f, .prin⟩) ∧
        e ≠ ⟨f, .aux1⟩ ∧ e ≠ p
      have hext_rec : NetWLabExtends (wireFanTree g1 ⟨f, .aux2⟩ (p2 :: rest')) gF
          (wireFanTreeWLab g1 ⟨f, .aux2⟩ (p2 :: rest') w1) wlabF
          (fun e => U1 e ∧ e ≠ ⟨f, .aux2⟩ ∧ e ∉ p2 :: rest') U' := by
        refine ⟨hext.len_le, hext.kind_old, fun e he hnu => hext.get_old e he ?_, hext.wlab_old⟩
        rintro ⟨hu, hns, hnm⟩
        have hlt := (hWF.unwired_active e hu).1
        apply hnu
        refine ⟨⟨⟨Or.inl hu, hns, fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h)⟩,
          fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h),
          fun h => hnm (h ▸ by simp)⟩,
          fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h),
          fun hm => hnm (by simp [hm])⟩
      have hsrc2_chain : FanChainBelow gF wlabF g1.nodes.length ⟨f, .aux2⟩ l :=
        .fan_aux2 hkf (by rw [hlen1]; exact Nat.lt_succ_self f) (hfan_zero f hf_lt_F hkf)
          (by rw [hfp_get]; exact hsrc_chain)
      have hrec := ih hw2_wf (src := ⟨f, .aux2⟩)
        ⟨⟨Or.inr ⟨rfl, rfl⟩, fun h => Nat.ne_of_lt hsrc_lt (congrArg Endpoint.node h).symm, (by intro h; cases h)⟩,
         (by intro h; cases h), fun h => Nat.ne_of_lt hp_lt (congrArg Endpoint.node h).symm⟩
        (fun q hq => by
          have hqU := hps q (by simp [hq]); have hqlt := (hWF.unwired_active q hqU).1
          exact ⟨⟨Or.inl hqU, fun h => hsrc_nm (h ▸ by simp [hq]),
            fun h => Nat.ne_of_lt hqlt (congrArg Endpoint.node h)⟩,
            fun h => Nat.ne_of_lt hqlt (congrArg Endpoint.node h),
            fun h => hnd_cons.1 (h ▸ hq)⟩)
        (fun hm => Nat.ne_of_lt (hWF.unwired_active _ (hps ⟨f, .aux2⟩ (List.mem_cons_of_mem p hm))).1 rfl)
        hnd_cons.2 hext_rec hsrc2_chain
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · rw [hp_get]
        exact .fan_aux1 hkf hf_lt_ft (hfan_zero f hf_lt_F hkf) (by rw [hfp_get]; exact hsrc_chain)
      · exact hrec q hq'

private theorem isSuffixOf_nil_left (l : List Bool) : ([] : List Bool).isSuffixOf l = true := by
  simp [List.isSuffixOf]

private theorem lookupBinderExact_nil_of_nodup {bs : List NodeId} (hnd : bs.Nodup) :
    ∀ {n k : Nat} (hn : n < bs.length) (st : List Bool),
      lookupBinderExact bs[n] st (bs.map fun l => (l, [])) k =
        if st = [] then some (k + n) else none := by
  induction bs with
  | nil => intro n _ hn; simp at hn
  | cons b tl ih =>
    intro n k hn st
    have hnd_c := List.nodup_cons.mp hnd
    cases n with
    | zero =>
      simp only [List.getElem_cons_zero, List.map_cons, lookupBinderExact, beq_self_eq_true,
        Bool.true_and, Nat.add_zero]
      by_cases hst : st = []
      · subst hst; simp
      · have hne : (([] : List Bool) == st) = false := by
          cases st with
          | nil => exact absurd rfl hst
          | cons _ _ => rfl
        simp only [hne, Bool.false_eq_true, ↓reduceIte, hst]
        clear hne
        have hnot : b ∉ tl := hnd_c.1
        clear hnd hnd_c ih hn hst
        induction tl generalizing k with
        | nil => rfl
        | cons x xs ih2 =>
          simp only [List.mem_cons, not_or] at hnot
          simp only [List.map_cons, lookupBinderExact, beq_false_of_ne (Ne.symm hnot.1),
            Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact ih2 (k := k + 1) hnot.2
    | succ n' =>
      have hn' : n' < tl.length := by simpa using hn
      simp only [List.getElem_cons_succ, List.map_cons, lookupBinderExact]
      have hne : b ≠ tl[n'] := fun h => hnd_c.1 (h ▸ List.getElem_mem hn')
      simp only [beq_false_of_ne hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hrec := ih hnd_c.2 (n := n') (k := k + 1) hn' st
      rwa [show k + 1 + n' = k + (n' + 1) by omega] at hrec

private theorem lookupBinderSuffix_nil_of_nodup {bs : List NodeId} (hnd : bs.Nodup) :
    ∀ {n k : Nat} (hn : n < bs.length) (st : List Bool),
      lookupBinderSuffix bs[n] st (bs.map fun l => (l, [])) k = some (k + n) := by
  induction bs with
  | nil => intro n _ hn; simp at hn
  | cons b tl ih =>
    intro n k hn st
    have hnd_c := List.nodup_cons.mp hnd
    cases n with
    | zero =>
      simp only [List.getElem_cons_zero, List.map_cons, lookupBinderSuffix, beq_self_eq_true,
        Bool.true_and, isSuffixOf_nil_left, ↓reduceIte, Nat.add_zero]
    | succ n' =>
      have hn' : n' < tl.length := by simpa using hn
      simp only [List.getElem_cons_succ, List.map_cons, lookupBinderSuffix]
      have hne : b ≠ tl[n'] := fun h => hnd_c.1 (h ▸ List.getElem_mem hn')
      simp only [beq_false_of_ne hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hrec := ih hnd_c.2 (n := n') (k := k + 1) hn' st
      rwa [show k + 1 + n' = k + (n' + 1) by omega] at hrec

private theorem lookupBinder_nil_of_nodup {bs : List NodeId} (hnd : bs.Nodup) :
    ∀ {n k : Nat} (hn : n < bs.length) (st : List Bool),
      lookupBinder bs[n] st (bs.map fun l => (l, [])) k = some (k + n) := by
  intro n k hn st
  simp only [lookupBinder, lookupBinderExact_nil_of_nodup hnd hn st,
    lookupBinderSuffix_nil_of_nodup hnd hn st]
  by_cases hst : st = [] <;> simp [hst]

private theorem addOcc_getElem?_same {n : Nat} {parent : Endpoint} {occs : List (List Endpoint)}
    (hn : n < occs.length) :
    (addOcc n parent occs)[n]? = some (parent :: occs[n]) := by
  induction occs generalizing n with
  | nil => simp at hn
  | cons xs rest ih =>
    cases n with
    | zero => simp [addOcc]
    | succ n' =>
      simp only [addOcc, List.getElem?_cons_succ, List.getElem_cons_succ]
      exact ih (by simpa using hn)

private theorem buildTerm_occs_sub (t' : Term) :
    ∀ (g' : Net) (par' : Endpoint) (os' : List (List Endpoint)) (k' : Nat) (xs' : List Endpoint),
      os'[k']? = some xs' →
      ∃ ys', (buildTerm g' par' t' os').2[k']? = some ys' ∧ ∀ p ∈ xs', p ∈ ys' := by
  induction t' with
  | var m =>
    intro g' par' os' k' xs' hget'
    simp only [buildTerm]
    induction os' generalizing m k' with
    | nil => simp at hget'
    | cons hd tl ih =>
      cases m with
      | zero =>
        cases k' with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget'; subst hget'
          exact ⟨par' :: hd, by simp [addOcc], fun p hp => List.mem_cons_of_mem _ hp⟩
        | succ k'' =>
          simp only [List.getElem?_cons_succ] at hget'
          exact ⟨xs', by simpa [addOcc] using hget', fun _ hp => hp⟩
      | succ m' =>
        cases k' with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget'; subst hget'
          exact ⟨hd, by simp [addOcc], fun _ hp => hp⟩
        | succ k'' =>
          simp only [List.getElem?_cons_succ] at hget'
          obtain ⟨ys', hys', hsub⟩ := ih m' k'' hget'
          exact ⟨ys', by simpa [addOcc] using hys', hsub⟩
  | lam b' ihb =>
    intro g' par' os' k' xs' hget'
    simp only [buildTerm, alloc_snd]
    have hrec := ihb ((g'.alloc .lam).1.wire par' ⟨g'.nodes.length, .prin⟩) ⟨g'.nodes.length, .aux2⟩ ([] :: os') (k' + 1) xs'
      (by simpa using hget')
    cases hbt' : buildTerm ((g'.alloc .lam).1.wire par' ⟨g'.nodes.length, .prin⟩) ⟨g'.nodes.length, .aux2⟩ b' ([] :: os') with
    | mk g'' os'' =>
      rw [hbt'] at hrec
      cases os'' with
      | nil => simp at hrec
      | cons _ os2 => exact hrec
  | app f' a' ihf' iha' =>
    intro g' par' os' k' xs' hget'
    simp only [buildTerm, alloc_snd]
    have hf' := ihf' ((g'.alloc .app).1.wire par' ⟨g'.nodes.length, .aux1⟩) ⟨g'.nodes.length, .prin⟩ os' k' xs' hget'
    cases hbf' : buildTerm ((g'.alloc .app).1.wire par' ⟨g'.nodes.length, .aux1⟩) ⟨g'.nodes.length, .prin⟩ f' os' with
    | mk g'' os'' =>
      rw [hbf'] at hf'
      obtain ⟨ys1, hys1, hsub1⟩ := hf'
      obtain ⟨ys2, hys2, hsub2⟩ := iha' g'' ⟨g'.nodes.length, .aux2⟩ os'' k' ys1 hys1
      exact ⟨ys2, hys2, fun p hp => hsub2 p (hsub1 p hp)⟩

theorem buildTerm_readback {t : Term} :
    ∀ {g gF : Net} {wlab wlabF : Endpoint → Label}
      {parent : Endpoint} {occs : List (List Endpoint)} {extra : Endpoint → Prop}
      {next : Nat} {binders : List NodeId},
      t.ClosedAt occs.length →
      parent ∉ occs.flatten →
      ¬ extra parent →
      (∀ e ∈ occs.flatten, ¬ extra e) →
      occs.flatten.Nodup →
      g.PartialWF (fun e => e = parent ∨ e ∈ occs.flatten ∨ extra e) →
      (hblen : binders.length = occs.length) →
      binders.Nodup →
      (∀ b ∈ binders, b < g.nodes.length) →
      NetWLabExtends (buildTerm g parent t occs).1 gF (buildTermWLab g parent t occs next wlab).1 wlabF
        (fun e => e ∈ (buildTerm g parent t occs).2.flatten ∨ extra e) extra →
      (∀ f, f < gF.nodes.length → gF.kindOf f = .fan → wlabF ⟨f, .prin⟩ = []) →
      (∀ (k : Nat) (hk : k < occs.length) (xs : List Endpoint),
        (buildTerm g parent t occs).2[k]? = some xs → ∀ p ∈ xs, FanChainBelow gF wlabF gF.nodes.length (gF.get p) (binders[k]'(by omega))) →
      LReadbackIn gF id wlabF (gF.get parent) (wlabF parent) [] (binders.map fun l => (l, [])) (LTerm.freshLabelAux next t).1 := by
  induction t with
  | var n =>
    intro g gF wlab wlabF parent occs extra next binders hcl hp_nm hp_ne hoccs_ne hnd hWF hblen hbnd hblt
      hext hfan_zero hchains
    simp only [Term.ClosedAt] at hcl
    simp only [buildTerm, buildTermWLab, LTerm.freshLabelAux] at hext hchains ⊢
    have hp_lt := (hWF.unwired_active parent (Or.inl rfl)).1
    have hw_par : wlabF parent = [.atom next] := by
      rw [hext.wlab_old parent hp_lt hp_ne]; simp
    have hget_some : (addOcc n parent occs)[n]? = some (parent :: occs[n]) := addOcc_getElem?_same hcl
    have hchain := hchains n hcl (parent :: occs[n]) hget_some parent (by simp)
    have hlu : ∀ st : List Bool, lookupBinder (binders[n]'(by omega)) st (binders.map fun l => (l, [])) 0 = some n := fun st => by
      simpa using lookupBinder_nil_of_nodup hbnd (n := n) (k := 0) (by omega) st
    rw [hw_par]
    exact hchain.to_readback (cs := []) (fun _ h => by cases h) hlu
  | lam b ih =>
    intro g gF wlab wlabF parent occs extra next binders hcl hp_nm hp_ne hoccs_ne hnd hWF hblen hbnd hblt
      hext hfan_zero hchains
    simp only [buildTerm, alloc_snd, buildTermWLab, LTerm.freshLabelAux] at hext hchains ⊢
    set l := g.nodes.length
    have hp_lt := (hWF.unwired_active parent (Or.inl rfl)).1
    have hne_pl : parent ≠ ⟨l, .prin⟩ := fun h => Nat.ne_of_lt hp_lt (congrArg Endpoint.node h)
    have halloc_wf := hWF.alloc (k := .lam) (by decide)
    have hwire_wf := halloc_wf.wire (Or.inl (Or.inl rfl)) (Or.inr ⟨rfl, rfl⟩) hne_pl
    let extra' : Endpoint → Prop := fun e => e = ⟨l, .aux1⟩ ∨ extra e
    set g1 := (g.alloc .lam).1.wire parent ⟨l, .prin⟩
    set w1 := wlabSet2 wlab parent ⟨l, .prin⟩ [.atom next]
    have hU2 : ∀ e, ((e = parent ∨ e ∈ occs.flatten ∨ extra e) ∨ (e.node = l ∧ NodeKind.lam.hasPort e.port = true)) ∧
        e ≠ parent ∧ e ≠ ⟨l, .prin⟩ ↔ (e = ⟨l, .aux2⟩ ∨ e ∈ ([] :: occs).flatten ∨ extra' e) := by
      intro e; simp only [List.flatten_cons, List.nil_append, extra']
      constructor
      · rintro ⟨(rfl | hm | he) | ⟨hn, _⟩, hne1, hne2⟩
        · exact absurd rfl hne1
        · exact Or.inr (Or.inl hm)
        · exact Or.inr (Or.inr (Or.inr he))
        · cases e with | mk n pt =>
          simp only at hn; subst hn
          cases pt with
          | prin => exact absurd rfl hne2
          | aux1 => exact Or.inr (Or.inr (Or.inl rfl))
          | aux2 => exact Or.inl rfl
      · rintro (rfl | hm | rfl | he)
        · exact ⟨Or.inr ⟨rfl, rfl⟩, fun h => Nat.ne_of_lt hp_lt (congrArg Endpoint.node h).symm, by intro h; cases h⟩
        · have hlt := (hWF.unwired_active e (Or.inr (Or.inl hm))).1
          exact ⟨Or.inl (Or.inr (Or.inl hm)), fun h => hp_nm (h ▸ hm),
            fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h)⟩
        · exact ⟨Or.inr ⟨rfl, rfl⟩, fun h => Nat.ne_of_lt hp_lt (congrArg Endpoint.node h).symm, by intro h; cases h⟩
        · have hlt := (hWF.unwired_active e (Or.inr (Or.inr he))).1
          exact ⟨Or.inl (Or.inr (Or.inr he)), fun h => hp_ne (h ▸ he),
            fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h)⟩
    have hWF2 := hwire_wf.congr hU2
    have hl2_nm : ⟨l, .aux2⟩ ∉ ([] :: occs).flatten := by
      simp only [List.flatten_cons, List.nil_append]
      intro hm; exact Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inl hm))).1 rfl
    have hl2_ne : ¬ extra' ⟨l, .aux2⟩ := by
      rintro (h | he); cases h; exact Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inr he))).1 rfl
    have hoccs_ne' : ∀ e ∈ ([] :: occs).flatten, ¬ extra' e := by
      simp only [List.flatten_cons, List.nil_append]; intro e hm; rintro (rfl | he)
      · exact Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inl hm))).1 rfl
      · exact hoccs_ne e hm he
    have hwf_rec := buildTerm_partialWF (extra := extra') (by simpa [Term.ClosedAt] using hcl) hl2_nm hl2_ne hoccs_ne' (by simpa using hnd) hWF2
    have hext12 := buildTerm_netWLabExtends g1 ⟨l, .aux2⟩ b ([] :: occs) (next + 1) w1
    cases hbt : buildTerm g1 ⟨l, .aux2⟩ b ([] :: occs) with
    | mk g3 occs1 =>
      rw [hbt] at hwf_rec hext12 hext hchains
      rcases hwf_rec with ⟨hlen1, hnd1, hne1, hWF3⟩
      cases occs1 with
      | nil => simp at hlen1
      | cons varOccs occs2 =>
        dsimp only at hext hchains
        simp only [List.flatten_cons] at hnd1 hne1 hWF3
        have hnd_app := List.nodup_append.mp hnd1
        have hl1_nv : ⟨l, .aux1⟩ ∉ varOccs := fun hm => hne1 ⟨l, .aux1⟩ (List.mem_append_left _ hm) (Or.inl rfl)
        have hext_ft := wireFanTree_netWLabExtends g3 ⟨l, .aux1⟩ varOccs
          (buildTermWLab g1 ⟨l, .aux2⟩ b ([] :: occs) (next + 1) w1).1
        have hext3F : NetWLabExtends g3 gF
            (buildTermWLab g1 ⟨l, .aux2⟩ b ([] :: occs) (next + 1) w1).1 wlabF
            (fun e => e ∈ varOccs ++ occs2.flatten ∨ extra' e) extra' := by
          refine ⟨Nat.le_trans hext_ft.len_le hext.len_le, fun i hi => ?_, fun e he hnu => ?_, fun e he hnu => ?_⟩
          · rw [hext.kind_old i (Nat.lt_of_lt_of_le hi hext_ft.len_le), hext_ft.kind_old i hi]
          · have he_ft : (wireFanTree g3 ⟨l, .aux1⟩ varOccs).Active e :=
              ⟨Nat.lt_of_lt_of_le he.1 hext_ft.len_le, by rw [hext_ft.kind_old e.node he.1]; exact he.2⟩
            have hnu_ft : ¬ (e ∈ occs2.flatten ∨ extra e) := by
              rintro (ho2 | hex)
              · exact hnu (Or.inl (List.mem_append_right _ ho2))
              · exact hnu (Or.inr (Or.inr hex))
            have hnu3 : ¬ (e = ⟨l, .aux1⟩ ∨ e ∈ varOccs) := fun h =>
              hnu (h.elim (fun h1 => Or.inr (Or.inl h1)) (fun h2 => Or.inl (List.mem_append_left _ h2)))
            rw [hext.get_old e he_ft hnu_ft, hext_ft.get_old e he hnu3]
          · rw [hext.wlab_old e (Nat.lt_of_lt_of_le he hext_ft.len_le) (fun hex => hnu (Or.inr hex)),
                hext_ft.wlab_old e he (fun h => hnu (Or.inl h))]
        have hl_lt1 : l < g1.nodes.length := by simp [g1, l, wire_length, alloc_length]
        have hl_lt3 : l < g3.nodes.length := Nat.lt_of_lt_of_le hl_lt1 hext12.len_le
        have hkl3 : g3.kindOf l = .lam := by
          rw [hext12.kind_old l hl_lt1]; simp [g1, l, kindOf_wire, kindOf_alloc_new]
        have hklF : gF.kindOf l = .lam := by
          rw [hext3F.kind_old l hl_lt3]; exact hkl3
        have hp_lt3 : parent.node < g3.nodes.length :=
          Nat.lt_of_lt_of_le (by simp [g1, wire_length, alloc_length]; exact Nat.lt_succ_of_lt hp_lt) hext12.len_le
        have hpA1 : g1.Active parent := by
          have hA0 := hWF.unwired_active parent (Or.inl rfl)
          exact ⟨by simp [g1, wire_length, alloc_length]; exact Nat.lt_succ_of_lt hA0.1,
                 by simp [g1, kindOf_wire, kindOf_alloc_old g .lam hA0.1, hA0.2]⟩
        have hpA3 : g3.Active parent :=
          ⟨Nat.lt_of_lt_of_le hpA1.1 hext12.len_le, by rw [hext12.kind_old parent.node hpA1.1]; exact hpA1.2⟩
        have hget_par : gF.get parent = ⟨l, .prin⟩ := by
          have hp_nu3 : ¬ (parent ∈ varOccs ++ occs2.flatten ∨ extra' parent) := by
            rintro (hm | (rfl | hex))
            · have hm' := (buildTerm_extends_and_mem g1 ⟨l, .aux2⟩ b ([] :: occs)).2 parent (by rw [hbt]; simpa using hm)
              rcases hm' with rfl | h1 | h2
              · exact Nat.ne_of_lt hp_lt rfl
              · simp only [List.flatten_cons, List.nil_append] at h1; exact hp_nm h1
              · simp only [g1, wire_length, alloc_length] at h2
                exact Nat.not_lt_of_ge h2 (Nat.lt_succ_of_lt hp_lt)
            · exact Nat.ne_of_lt hp_lt rfl
            · exact hp_ne hex
          rw [hext3F.get_old parent hpA3 hp_nu3]
          rw [hext12.get_old parent hpA1 (by
            rintro (h | hm)
            · exact Nat.ne_of_lt hp_lt (congrArg Endpoint.node h)
            · simp only [List.flatten_cons, List.nil_append] at hm; exact hp_nm hm)]
          exact get_wire_left _ (by simp [alloc_length]; exact Nat.lt_succ_of_lt hp_lt) hne_pl
        have hw_par : wlabF parent = [.atom next] := by
          have hp_nux : ¬ extra' parent := by
            rintro (rfl | hex); exact Nat.ne_of_lt hp_lt rfl; exact hp_ne hex
          rw [hext3F.wlab_old parent hp_lt3 hp_nux]
          rw [hext12.wlab_old parent (by simp [g1, wire_length, alloc_length]; exact Nat.lt_succ_of_lt hp_lt)
            (fun h => Nat.ne_of_lt hp_lt (congrArg Endpoint.node h))]
          simp [w1, wlabSet2]
        have hext_ftF : NetWLabExtends (wireFanTree g3 ⟨l, .aux1⟩ varOccs) gF
            (wireFanTreeWLab g3 ⟨l, .aux1⟩ varOccs (buildTermWLab g1 ⟨l, .aux2⟩ b ([] :: occs) (next + 1) w1).1) wlabF
            (fun e => (e ∈ varOccs ++ occs2.flatten ∨ extra' e) ∧ e ≠ ⟨l, .aux1⟩ ∧ e ∉ varOccs) extra := by
          refine ⟨hext.len_le, hext.kind_old, fun e he hnu => hext.get_old e he ?_, hext.wlab_old⟩
          rintro (ho2 | hex)
          · apply hnu
            refine ⟨Or.inl (List.mem_append_right _ ho2),
              fun h => hne1 _ (List.mem_append_right _ ho2) (h ▸ Or.inl rfl),
              fun hv => hnd_app.2.2 e hv e ho2 rfl⟩
          · apply hnu
            refine ⟨Or.inr (Or.inr hex),
              fun h => Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inr hex))).1 (congrArg Endpoint.node h),
              fun hv => hne1 e (List.mem_append_left _ hv) (Or.inr hex)⟩
        have hvar_chains := wireFanTree_fanChain hWF3 (src := ⟨l, .aux1⟩) (ps := varOccs) (l := l)
          (Or.inr (Or.inl rfl)) (fun p hp => Or.inl (List.mem_append_left _ hp)) hl1_nv hnd_app.1
          hext_ftF hfan_zero (.direct hklF)
        have hrec := ih (g := g1) (gF := gF) (wlab := w1) (wlabF := wlabF)
          (parent := ⟨l, .aux2⟩) (occs := [] :: occs) (extra := extra') (next := next + 1)
          (binders := l :: binders) hcl hl2_nm hl2_ne hoccs_ne' (by simpa using hnd) hWF2
          (by simp [hblen])
          (List.nodup_cons.mpr ⟨fun hm => Nat.ne_of_lt (hblt l hm) rfl, hbnd⟩)
          (fun b' hb' => by
            simp only [g1, l, wire_length, alloc_length]
            rcases List.mem_cons.mp hb' with rfl | hb2
            · exact Nat.lt_succ_self _
            · exact Nat.lt_succ_of_lt (hblt b' hb2))
          (by rw [hbt]; exact hext3F) hfan_zero (by
            rw [hbt]
            intro k hk xs hget p hp
            cases k with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
              exact (hvar_chains p hp).mono hext.len_le
            | succ k' =>
              simp only [List.getElem?_cons_succ, List.getElem_cons_succ] at hget ⊢
              exact hchains k' (by simpa using hk) xs hget p hp)
        rw [hget_par, hw_par]
        exact .lam_prin hklF rfl hrec
  | app f a ihf iha =>
    intro g gF wlab wlabF parent occs extra next binders hcl hp_nm hp_ne hoccs_ne hnd hWF hblen hbnd hblt
      hext hfan_zero hchains
    simp only [Term.ClosedAt] at hcl
    simp only [buildTerm, alloc_snd, buildTermWLab, LTerm.freshLabelAux] at hext hchains ⊢
    set ap := g.nodes.length
    have hp_lt := (hWF.unwired_active parent (Or.inl rfl)).1
    have hne_pap : parent ≠ ⟨ap, .aux1⟩ := fun h => Nat.ne_of_lt hp_lt (congrArg Endpoint.node h)
    have halloc_wf := hWF.alloc (k := .app) (by decide)
    have hwire_wf := halloc_wf.wire (Or.inl (Or.inl rfl)) (Or.inr ⟨rfl, rfl⟩) hne_pap
    let extra_f : Endpoint → Prop := fun e => e = ⟨ap, .aux2⟩ ∨ extra e
    set g1 := (g.alloc .app).1.wire parent ⟨ap, .aux1⟩
    set w1 := wlabSet2 wlab parent ⟨ap, .aux1⟩ [.atom next]
    have hU2 : ∀ e, ((e = parent ∨ e ∈ occs.flatten ∨ extra e) ∨ (e.node = ap ∧ NodeKind.app.hasPort e.port = true)) ∧
        e ≠ parent ∧ e ≠ ⟨ap, .aux1⟩ ↔ (e = ⟨ap, .prin⟩ ∨ e ∈ occs.flatten ∨ extra_f e) := by
      intro e; simp only [extra_f]
      constructor
      · rintro ⟨(rfl | hm | he) | ⟨hn, _⟩, hne1, hne2⟩
        · exact absurd rfl hne1
        · exact Or.inr (Or.inl hm)
        · exact Or.inr (Or.inr (Or.inr he))
        · cases e with | mk n pt =>
          simp only at hn; subst hn
          cases pt with
          | prin => exact Or.inl rfl
          | aux1 => exact absurd rfl hne2
          | aux2 => exact Or.inr (Or.inr (Or.inl rfl))
      · rintro (rfl | hm | rfl | he)
        · exact ⟨Or.inr ⟨rfl, rfl⟩, fun h => Nat.ne_of_lt hp_lt (congrArg Endpoint.node h).symm, by intro h; cases h⟩
        · have hlt := (hWF.unwired_active e (Or.inr (Or.inl hm))).1
          exact ⟨Or.inl (Or.inr (Or.inl hm)), fun h => hp_nm (h ▸ hm),
            fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h)⟩
        · exact ⟨Or.inr ⟨rfl, rfl⟩, fun h => Nat.ne_of_lt hp_lt (congrArg Endpoint.node h).symm, by intro h; cases h⟩
        · have hlt := (hWF.unwired_active e (Or.inr (Or.inr he))).1
          exact ⟨Or.inl (Or.inr (Or.inr he)), fun h => hp_ne (h ▸ he),
            fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h)⟩
    have hWF2 := hwire_wf.congr hU2
    have hap0_nm : ⟨ap, .prin⟩ ∉ occs.flatten := fun hm =>
      Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inl hm))).1 rfl
    have hap0_ne : ¬ extra_f ⟨ap, .prin⟩ := by
      rintro (h | he); cases h; exact Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inr he))).1 rfl
    have hoccs_nef : ∀ e ∈ occs.flatten, ¬ extra_f e := by
      intro e hm; rintro (rfl | he)
      · exact Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inl hm))).1 rfl
      · exact hoccs_ne e hm he
    have hwf_f := buildTerm_partialWF (extra := extra_f) hcl.1 hap0_nm hap0_ne hoccs_nef hnd hWF2
    have hext12 := buildTerm_netWLabExtends g1 ⟨ap, .prin⟩ f occs (next + 1) w1
    cases hbf : buildTerm g1 ⟨ap, .prin⟩ f occs with
    | mk g3 occs1 =>
      rw [hbf] at hwf_f hext12 hext hchains
      rcases hwf_f with ⟨hlen1, hnd1, hne1, hWF3⟩
      have hap2_nm : ⟨ap, .aux2⟩ ∉ occs1.flatten := fun hm => hne1 ⟨ap, .aux2⟩ hm (Or.inl rfl)
      have hap2_ne : ¬ extra ⟨ap, .aux2⟩ := fun he =>
        Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inr he))).1 rfl
      have hoccs1_ne : ∀ e ∈ occs1.flatten, ¬ extra e := fun e hm he => hne1 e hm (Or.inr he)
      have hU3 : ∀ e, (e ∈ occs1.flatten ∨ extra_f e) ↔ (e = ⟨ap, .aux2⟩ ∨ e ∈ occs1.flatten ∨ extra e) := by
        intro e; simp only [extra_f]; tauto
      have hw_f_snd : (buildTermWLab g1 ⟨ap, .prin⟩ f occs (next + 1) w1).2 = (LTerm.freshLabelAux (next + 1) f).2 :=
        buildTermWLab_snd_eq g1 ⟨ap, .prin⟩ f occs (next + 1) w1
      have hext34 := buildTerm_netWLabExtends g3 ⟨ap, .aux2⟩ a occs1
        (buildTermWLab g1 ⟨ap, .prin⟩ f occs (next + 1) w1).2
        (buildTermWLab g1 ⟨ap, .prin⟩ f occs (next + 1) w1).1
      have hext3F : NetWLabExtends g3 gF
          (buildTermWLab g1 ⟨ap, .prin⟩ f occs (next + 1) w1).1 wlabF
          (fun e => e ∈ occs1.flatten ∨ extra_f e) extra_f := by
        refine ⟨Nat.le_trans hext34.len_le hext.len_le, fun i hi => ?_, fun e he hnu => ?_, fun e he hnu => ?_⟩
        · rw [hext.kind_old i (Nat.lt_of_lt_of_le hi hext34.len_le), hext34.kind_old i hi]
        · have he4 : (buildTerm g3 ⟨ap, .aux2⟩ a occs1).1.Active e :=
            ⟨Nat.lt_of_lt_of_le he.1 hext34.len_le, by rw [hext34.kind_old e.node he.1]; exact he.2⟩
          have hnu4 : ¬ (e ∈ (buildTerm g3 ⟨ap, .aux2⟩ a occs1).2.flatten ∨ extra e) := by
            rintro (hm | hex)
            · have hm' := (buildTerm_extends_and_mem g3 ⟨ap, .aux2⟩ a occs1).2 e hm
              rcases hm' with rfl | h1 | h2
              · exact hnu (Or.inr (Or.inl rfl))
              · exact hnu (Or.inl h1)
              · exact Nat.not_lt_of_ge h2 he.1
            · exact hnu (Or.inr (Or.inr hex))
          have hnu3 : ¬ (e = ⟨ap, .aux2⟩ ∨ e ∈ occs1.flatten) := fun h =>
            hnu (h.elim (fun h1 => Or.inr (Or.inl h1)) Or.inl)
          rw [hext.get_old e he4 hnu4, hext34.get_old e he hnu3]
        · rw [hext.wlab_old e (Nat.lt_of_lt_of_le he hext34.len_le) (fun hex => hnu (Or.inr hex)),
              hext34.wlab_old e he (fun h => hnu (Or.inl h))]
      have hap_lt1 : ap < g1.nodes.length := by simp [g1, ap, wire_length, alloc_length]
      have hap_lt3 : ap < g3.nodes.length := Nat.lt_of_lt_of_le hap_lt1 hext12.len_le
      have hkapF : gF.kindOf ap = .app := by
        rw [hext3F.kind_old ap hap_lt3, hext12.kind_old ap hap_lt1]; simp [g1, ap, kindOf_wire, kindOf_alloc_new]
      have hp_lt3 : parent.node < g3.nodes.length :=
        Nat.lt_of_lt_of_le (by simp [g1, wire_length, alloc_length]; exact Nat.lt_succ_of_lt hp_lt) hext12.len_le
      have hpA1 : g1.Active parent := by
        have hA0 := hWF.unwired_active parent (Or.inl rfl)
        exact ⟨by simp [g1, wire_length, alloc_length]; exact Nat.lt_succ_of_lt hA0.1,
               by simp [g1, kindOf_wire, kindOf_alloc_old g .app hA0.1, hA0.2]⟩
      have hpA3 : g3.Active parent :=
        ⟨Nat.lt_of_lt_of_le hpA1.1 hext12.len_le, by rw [hext12.kind_old parent.node hpA1.1]; exact hpA1.2⟩
      have hget_par : gF.get parent = ⟨ap, .aux1⟩ := by
        have hp_nu3 : ¬ (parent ∈ occs1.flatten ∨ extra_f parent) := by
          rintro (hm | (rfl | hex))
          · have hm' := (buildTerm_extends_and_mem g1 ⟨ap, .prin⟩ f occs).2 parent (by rw [hbf]; exact hm)
            rcases hm' with rfl | h1 | h2
            · exact Nat.ne_of_lt hp_lt rfl
            · exact hp_nm h1
            · simp only [g1, wire_length, alloc_length] at h2
              exact Nat.not_lt_of_ge h2 (Nat.lt_succ_of_lt hp_lt)
          · exact Nat.ne_of_lt hp_lt rfl
          · exact hp_ne hex
        rw [hext3F.get_old parent hpA3 hp_nu3]
        rw [hext12.get_old parent hpA1 (by
          rintro (h | hm)
          · exact Nat.ne_of_lt hp_lt (congrArg Endpoint.node h)
          · exact hp_nm hm)]
        exact get_wire_left _ (by simp [alloc_length]; exact Nat.lt_succ_of_lt hp_lt) hne_pap
      have hw_par : wlabF parent = [.atom next] := by
        have hp_nux : ¬ extra_f parent := by
          rintro (rfl | hex); exact Nat.ne_of_lt hp_lt rfl; exact hp_ne hex
        rw [hext3F.wlab_old parent hp_lt3 hp_nux]
        rw [hext12.wlab_old parent (by simp [g1, wire_length, alloc_length]; exact Nat.lt_succ_of_lt hp_lt)
          (fun h => Nat.ne_of_lt hp_lt (congrArg Endpoint.node h))]
        simp [w1, wlabSet2]
      have hrf := ihf (g := g1) (gF := gF) (wlab := w1) (wlabF := wlabF)
        (parent := ⟨ap, .prin⟩) (occs := occs) (extra := extra_f) (next := next + 1) (binders := binders)
        hcl.1 hap0_nm hap0_ne hoccs_nef hnd hWF2 hblen hbnd
        (fun b' hb' => by simp [g1, wire_length, alloc_length]; exact Nat.lt_succ_of_lt (hblt b' hb'))
        (by rw [hbf]; exact hext3F) hfan_zero (by
          rw [hbf]; intro k hk xs hget p hp
          obtain ⟨xs2, hget2, hsub⟩ := buildTerm_occs_sub a g3 ⟨ap, .aux2⟩ occs1 k xs hget
          exact hchains k hk xs2 hget2 p (hsub p hp))
      have hra := iha (g := g3) (gF := gF)
        (wlab := (buildTermWLab g1 ⟨ap, .prin⟩ f occs (next + 1) w1).1) (wlabF := wlabF)
        (parent := ⟨ap, .aux2⟩) (occs := occs1) (extra := extra)
        (next := (LTerm.freshLabelAux (next + 1) f).2) (binders := binders)
        (hlen1 ▸ hcl.2) hap2_nm hap2_ne hoccs1_ne hnd1 (hWF3.congr hU3)
        (by rw [hblen, hlen1]) hbnd
        (fun b' hb' => Nat.lt_of_lt_of_le (by simp [g1, wire_length, alloc_length]; exact Nat.lt_succ_of_lt (hblt b' hb')) hext12.len_le)
        (by rw [← hw_f_snd]; exact hext) hfan_zero
        (fun k hk xs hget p hp => hchains k (hlen1 ▸ hk) xs hget p hp)
      rw [hget_par, hw_par]
      exact .app hkapF rfl hrf hra

/-- Initial labeled readback for `Net.termToNet t` agrees with `LTerm.freshLabel t`. -/
theorem termToNet_readback {t : Term} (hcl : t.Closed) :
    LReadbackIn (termToNet t) id (termToNetWLab t)
      ((termToNet t).get ⟨0, .prin⟩) (termToNetWLab t ⟨0, .prin⟩) [] [] (LTerm.freshLabel t) := by
  unfold termToNet termToNetWLab LTerm.freshLabel
  let g0 : Net := { nodes := [{ kind := .root }] }
  have hWF0 : g0.PartialWF (fun e => e = ⟨0, .prin⟩ ∨ e ∈ ([] : List (List Endpoint)).flatten ∨ False) :=
    partialWF_init.congr fun e => by simp
  have hlen := buildTerm_occs_length g0 ⟨0, .prin⟩ t []
  have heq : (buildTerm g0 ⟨0, .prin⟩ t []).2 = [] := List.eq_nil_of_length_eq_zero hlen
  have hw := termToNet_wlab hcl
  exact buildTerm_readback (t := t) (g := g0) (gF := (buildTerm g0 ⟨0, .prin⟩ t []).1)
    (wlab := fun _ => []) (wlabF := (buildTermWLab g0 ⟨0, .prin⟩ t [] 0 (fun _ => [])).1)
    (parent := ⟨0, .prin⟩) (occs := []) (extra := fun _ => False) (next := 0) (binders := [])
    hcl (by simp) (by simp) (by simp) (by simp) hWF0 rfl List.nodup_nil (fun _ h => by cases h)
    ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    (fun f hf hk => hw.fan_prin f hf hk)
    (fun k hk => by simp at hk)

/-! ## Section 4: Structural `RBReach` Facts on `termToNet t` and `termToNet_eal1_state` -/

/-- Simple `fan+` chain in a compiled net `g` (zero or more `fan.aux1/.aux2 → fan.prin` hops). -/
inductive InitFanPath (g : Net) : Endpoint → Endpoint → Prop where
  | refl {e} : InitFanPath g e e
  | step {e e₂} :
      g.kindOf e.node = .fan → (e.port = .aux1 ∨ e.port = .aux2) →
      InitFanPath g (g.get ⟨e.node, .prin⟩) e₂ →
      InitFanPath g e e₂

theorem InitFanPath.trans {g : Net} {e₁ e₂ e₃ : Endpoint}
    (h1 : InitFanPath g e₁ e₂) (h2 : InitFanPath g e₂ e₃) :
    InitFanPath g e₁ e₃ := by
  induction h1 with
  | refl => exact h2
  | step hk hp _ ih => exact .step hk hp (ih h2)

theorem InitFanPath.to_lam_det {g : Net} {e : Endpoint} {l₁ l₂ : NodeId}
    (h1 : InitFanPath g e ⟨l₁, .aux1⟩) (hk1 : g.kindOf l₁ = .lam)
    (h2 : InitFanPath g e ⟨l₂, .aux1⟩) (hk2 : g.kindOf l₂ = .lam) :
    l₁ = l₂ := by
  generalize he₁ : (⟨l₁, .aux1⟩ : Endpoint) = t₁ at h1
  induction h1 with
  | refl =>
    subst he₁
    cases h2 with
    | refl => rfl
    | step hkf _ _ => simp only at hkf; rw [hk1] at hkf; cases hkf
  | step hkf _ _ ih =>
    cases h2 with
    | refl => simp only at hkf; rw [hk2] at hkf; cases hkf
    | step _ _ h2' => exact ih h2' he₁

theorem InitFanPath.fan_le {g : Net}
    (htgt : ∀ f, f < g.nodes.length → g.kindOf f = .fan →
      (g.kindOf (g.get ⟨f, .prin⟩).node = .fan ∧
        ((g.get ⟨f, .prin⟩).port = .aux1 ∨ (g.get ⟨f, .prin⟩).port = .aux2) ∧
        (g.get ⟨f, .prin⟩).node < f) ∨
      (g.kindOf (g.get ⟨f, .prin⟩).node = .lam ∧ (g.get ⟨f, .prin⟩).port = .aux1)) :
    ∀ {e₁ e₂ : Endpoint}, InitFanPath g e₁ e₂ →
      g.kindOf e₁.node = .fan → g.kindOf e₂.node = .fan → e₂.node ≤ e₁.node := by
  intro e₁ e₂ hp
  induction hp with
  | refl => intro _ _; exact Nat.le_refl _
  | @step e e₂ hkf _ hrest ih =>
    intro _ hk2
    have hlt : e.node < g.nodes.length := lt_of_kindOf_ne_dead (by rw [hkf]; decide)
    rcases htgt e.node hlt hkf with ⟨hk', _, hlt'⟩ | ⟨hkl, _⟩
    · have hle := ih hk' hk2
      exact Nat.le_of_lt (Nat.lt_of_le_of_lt hle hlt')
    · cases hrest with
      | refl => rw [hkl] at hk2; cases hk2
      | step hkf' _ _ => rw [hkl] at hkf'; cases hkf'

theorem InitFanPath.eq_of_lam {g : Net} {e₁ e₂ : Endpoint}
    (hp : InitFanPath g e₁ e₂) (hk : g.kindOf e₁.node = .lam) : e₁ = e₂ := by
  cases hp with
  | refl => rfl
  | step hkf _ _ => rw [hk] at hkf; cases hkf

theorem InitFanPath.same_fan_eq {g : Net}
    (htgt : ∀ f, f < g.nodes.length → g.kindOf f = .fan →
      (g.kindOf (g.get ⟨f, .prin⟩).node = .fan ∧
        ((g.get ⟨f, .prin⟩).port = .aux1 ∨ (g.get ⟨f, .prin⟩).port = .aux2) ∧
        (g.get ⟨f, .prin⟩).node < f) ∨
      (g.kindOf (g.get ⟨f, .prin⟩).node = .lam ∧ (g.get ⟨f, .prin⟩).port = .aux1)) :
    ∀ {e : Endpoint} {f : NodeId} {p₁ p₂ : Port},
      g.kindOf f = .fan →
      InitFanPath g e ⟨f, p₁⟩ → InitFanPath g e ⟨f, p₂⟩ →
      p₁ = p₂ := by
  intro e f p₁ p₂ hkf h1
  generalize he₁ : (⟨f, p₁⟩ : Endpoint) = t₁ at h1
  induction h1 with
  | refl =>
    subst he₁
    intro h2
    cases h2 with
    | refl => rfl
    | step hkf' _ hrest =>
      exfalso
      have hlt : f < g.nodes.length := lt_of_kindOf_ne_dead (by rw [hkf]; decide)
      rcases htgt f hlt hkf with ⟨hk', _, hlt'⟩ | ⟨hkl, _⟩
      · have hle := InitFanPath.fan_le htgt hrest hk' hkf
        exact Nat.not_lt_of_ge hle hlt'
      · have heq := hrest.eq_of_lam hkl
        rw [heq] at hkl; rw [hkf] at hkl; cases hkl
  | @step e e' hke _ hrest ih =>
    intro h2
    cases h2 with
    | refl =>
      exfalso
      have hlt : f < g.nodes.length := lt_of_kindOf_ne_dead (by rw [hkf]; decide)
      rcases htgt f hlt hkf with ⟨hk', _, hlt'⟩ | ⟨hkl, _⟩
      · subst he₁
        have hle := InitFanPath.fan_le htgt hrest hk' hkf
        exact Nat.not_lt_of_ge hle hlt'
      · subst he₁
        have heq := hrest.eq_of_lam hkl
        rw [heq] at hkl; rw [hkf] at hkl; cases hkl
    | step _ _ h2' => exact ih he₁ h2'

theorem InitFanPath.exists_lam {g : Net}
    (htgt : ∀ f, f < g.nodes.length → g.kindOf f = .fan →
      (g.kindOf (g.get ⟨f, .prin⟩).node = .fan ∧
        ((g.get ⟨f, .prin⟩).port = .aux1 ∨ (g.get ⟨f, .prin⟩).port = .aux2) ∧
        (g.get ⟨f, .prin⟩).node < f) ∨
      (g.kindOf (g.get ⟨f, .prin⟩).node = .lam ∧ (g.get ⟨f, .prin⟩).port = .aux1)) :
    ∀ n (f : NodeId), f ≤ n → f < g.nodes.length → g.kindOf f = .fan →
      ∃ l, g.kindOf l = .lam ∧ InitFanPath g (g.get ⟨f, .prin⟩) ⟨l, .aux1⟩ := by
  intro n
  induction n with
  | zero =>
    intro f hle hlt hkf
    have hf0 : f = 0 := Nat.eq_zero_of_le_zero hle
    subst hf0
    rcases htgt 0 hlt hkf with ⟨_, _, hlt0⟩ | ⟨hkl, hpl⟩
    · exact absurd hlt0 (Nat.not_lt_zero _)
    · refine ⟨(g.get ⟨0, .prin⟩).node, hkl, ?_⟩
      cases h : g.get ⟨0, .prin⟩ with | mk nd pt =>
      simp only [h] at hpl; subst hpl; exact .refl
  | succ k ih =>
    intro f hle hlt hkf
    rcases htgt f hlt hkf with ⟨hk', hp', hlt'⟩ | ⟨hkl, hpl⟩
    · have hlt_nd : (g.get ⟨f, .prin⟩).node < g.nodes.length := lt_of_kindOf_ne_dead (by rw [hk']; decide)
      obtain ⟨l, hkl, hpath⟩ := ih (g.get ⟨f, .prin⟩).node (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt' hle)) hlt_nd hk'
      exact ⟨l, hkl, .step hk' hp' hpath⟩
    · refine ⟨(g.get ⟨f, .prin⟩).node, hkl, ?_⟩
      cases h : g.get ⟨f, .prin⟩ with | mk nd pt =>
      simp only [h] at hpl; subst hpl; exact .refl

theorem InitFanPath.to_rbSub {g : Net} {wlab : Endpoint → Label}
    (htgt : ∀ f, f < g.nodes.length → g.kindOf f = .fan →
      (g.kindOf (g.get ⟨f, .prin⟩).node = .fan ∧
        ((g.get ⟨f, .prin⟩).port = .aux1 ∨ (g.get ⟨f, .prin⟩).port = .aux2) ∧
        (g.get ⟨f, .prin⟩).node < f) ∨
      (g.kindOf (g.get ⟨f, .prin⟩).node = .lam ∧ (g.get ⟨f, .prin⟩).port = .aux1))
    (hfan_zero : ∀ f, f < g.nodes.length → g.kindOf f = .fan → wlab ⟨f, .prin⟩ = []) :
    ∀ {e₁ e₂ : Endpoint}, InitFanPath g e₁ e₂ →
      ∀ {acc cs cb inFn},
        (g.kindOf e₁.node = .fan → ∀ c ∈ cs.map Prod.fst, e₁.node < c) →
        ∃ cs', RBSub g id wlab e₁ acc cs cb inFn e₂ acc cs' cb inFn := by
  intro e₁ e₂ hp
  induction hp with
  | refl => intro acc cs cb inFn _; exact ⟨cs, .refl⟩
  | @step e e₂ hkf hpt hrest ih =>
    intro acc cs cb inFn hlt_cs
    have hlt_e : e.node < g.nodes.length := lt_of_kindOf_ne_dead (by rw [hkf]; decide)
    have hnot : e.node ∉ cs.map Prod.fst := fun hm => Nat.lt_irrefl _ (hlt_cs hkf e.node hm)
    have hw0 : wlab ⟨e.node, .prin⟩ = [] := hfan_zero e.node hlt_e hkf
    have hnext_lt : g.kindOf (g.get ⟨e.node, .prin⟩).node = .fan →
        ∀ c ∈ ((e.node, false) :: cs).map Prod.fst, (g.get ⟨e.node, .prin⟩).node < c := by
      intro hk' c hc
      rcases htgt e.node hlt_e hkf with ⟨_, _, hlt'⟩ | ⟨hkl, _⟩
      · rcases List.mem_cons.mp hc with rfl | hc'
        · exact hlt'
        · exact Nat.lt_trans hlt' (hlt_cs hkf c hc')
      · rw [hkl] at hk'; cases hk'
    have hnext_lt2 : g.kindOf (g.get ⟨e.node, .prin⟩).node = .fan →
        ∀ c ∈ ((e.node, true) :: cs).map Prod.fst, (g.get ⟨e.node, .prin⟩).node < c := by
      intro hk' c hc
      rcases htgt e.node hlt_e hkf with ⟨_, _, hlt'⟩ | ⟨hkl, _⟩
      · rcases List.mem_cons.mp hc with rfl | hc'
        · exact hlt'
        · exact Nat.lt_trans hlt' (hlt_cs hkf c hc')
      · rw [hkl] at hk'; cases hk'
    rcases hpt with hp1 | hp2
    · obtain ⟨cs', hsub⟩ := ih (acc := acc) (cs := (e.node, false) :: cs) (cb := cb) (inFn := inFn) hnext_lt
      have h1 : RBSub g id wlab e acc cs cb inFn (g.get ⟨e.node, .prin⟩) acc ((e.node, false) :: cs) cb inFn := by
        have hs := RBSub.fan_aux1 (g := g) (color := id) (wlab := wlab) (e₀ := e) (acc₀ := acc) (cs₀ := cs)
          (cb₀ := cb) (inFn₀ := inFn) .refl hkf hp1 hnot
        rwa [hw0, List.append_nil] at hs
      exact ⟨cs', h1.trans hsub⟩
    · obtain ⟨cs', hsub⟩ := ih (acc := acc) (cs := (e.node, true) :: cs) (cb := cb) (inFn := inFn) hnext_lt2
      have h1 : RBSub g id wlab e acc cs cb inFn (g.get ⟨e.node, .prin⟩) acc ((e.node, true) :: cs) cb inFn := by
        have hs := RBSub.fan_aux2 (g := g) (color := id) (wlab := wlab) (e₀ := e) (acc₀ := acc) (cs₀ := cs)
          (cb₀ := cb) (inFn₀ := inFn) .refl hkf hp2 hnot
        rwa [hw0, List.append_nil] at hs
      exact ⟨cs', h1.trans hsub⟩

/-- Master structural invariant on `RBReach` states of a compiled net `Net.termToNet t`. -/
private theorem init_rbReach_props {g : Net} {wlab : Endpoint → Label}
    (hWF : g.WellFormed) (hpol : PolNet g (fun _ => true))
    (hfan_zero : ∀ f, f < g.nodes.length → g.kindOf f = .fan → wlab ⟨f, .prin⟩ = [])
    (htgt : ∀ f, f < g.nodes.length → g.kindOf f = .fan →
      (g.kindOf (g.get ⟨f, .prin⟩).node = .fan ∧
        ((g.get ⟨f, .prin⟩).port = .aux1 ∨ (g.get ⟨f, .prin⟩).port = .aux2) ∧
        (g.get ⟨f, .prin⟩).node < f) ∨
      (g.kindOf (g.get ⟨f, .prin⟩).node = .lam ∧ (g.get ⟨f, .prin⟩).port = .aux1))
    {e acc cs cb inFn} (hr : RBReach g id wlab e acc cs cb inFn) :
    (∀ p ∈ cb, p.2 = []) ∧
    (∃ x, isTermPos g x ∧ wlab x = acc ∧ InitFanPath g (g.get x) e ∧ (cs = [] → g.get x = e)) ∧
    (((g.kindOf e.node = .lam ∧ e.port = .prin) ∨ (g.kindOf e.node = .app ∧ e.port = .aux1)) → cs = []) ∧
    (∀ c ∈ cs.map Prod.fst, g.kindOf c = .fan ∧ InitFanPath g (g.get ⟨c, .prin⟩) e) ∧
    (g.kindOf e.node = .fan → ∀ c ∈ cs.map Prod.fst, e.node < c) ∧
    (g.kindOf e.node = .lam → e.port = .aux1 → g.kindOf (g.get e).node ≠ .fan → cs = []) := by
  induction hr with
  | refl =>
    have h0pos : isTermPos g ⟨0, .prin⟩ :=
      ⟨⟨hWF.root_pos, by simp [hWF.root_kind, NodeKind.hasPort]⟩, Or.inl ⟨hWF.root_kind, rfl⟩⟩
    refine ⟨(fun _ h => by cases h), ⟨⟨0, .prin⟩, h0pos, rfl, .refl, fun _ => rfl⟩,
      fun _ => rfl, (fun _ h => by cases h), (fun _ _ h => by cases h), fun _ _ _ => rfl⟩
  | @lam_prin e acc cs cb inFn hprev hk hp ih =>
    rcases ih with ⟨hcb, _, hcs0, _, _, _⟩
    have hcs_nil : cs = [] := hcs0 (Or.inl ⟨hk, hp⟩)
    subst hcs_nil
    have hlt : e.node < g.nodes.length := lt_of_kindOf_ne_dead (by rw [hk]; decide)
    have xpos : isTermPos g ⟨e.node, .aux2⟩ :=
      ⟨⟨hlt, by simp [hk, NodeKind.hasPort]⟩, Or.inr (Or.inl ⟨hk, rfl⟩)⟩
    refine ⟨(fun p hp' => by rcases List.mem_cons.mp hp' with rfl | hp''; rfl; exact hcb p hp''),
      ⟨⟨e.node, .aux2⟩, xpos, rfl, .refl, fun _ => rfl⟩,
      fun _ => rfl, (fun _ h => by cases h), (fun _ _ h => by cases h), fun _ _ _ => rfl⟩
  | @app_fn e acc cs cb inFn hprev hk hp ih =>
    rcases ih with ⟨hcb, _, hcs0, _, _, _⟩
    have hcs_nil : cs = [] := hcs0 (Or.inr ⟨hk, hp⟩)
    subst hcs_nil
    have hlt : e.node < g.nodes.length := lt_of_kindOf_ne_dead (by rw [hk]; decide)
    have xpos : isTermPos g ⟨e.node, .prin⟩ :=
      ⟨⟨hlt, by simp [hk, NodeKind.hasPort]⟩, Or.inr (Or.inr ⟨hk, Or.inl rfl⟩)⟩
    refine ⟨hcb, ⟨⟨e.node, .prin⟩, xpos, rfl, .refl, fun _ => rfl⟩,
      fun _ => rfl, (fun _ h => by cases h), (fun _ _ h => by cases h), fun _ _ _ => rfl⟩
  | @app_arg e acc cs cb inFn hprev hk hp ih =>
    rcases ih with ⟨hcb, _, hcs0, _, _, _⟩
    have hcs_nil : cs = [] := hcs0 (Or.inr ⟨hk, hp⟩)
    subst hcs_nil
    have hlt : e.node < g.nodes.length := lt_of_kindOf_ne_dead (by rw [hk]; decide)
    have xpos : isTermPos g ⟨e.node, .aux2⟩ :=
      ⟨⟨hlt, by simp [hk, NodeKind.hasPort]⟩, Or.inr (Or.inr ⟨hk, Or.inr rfl⟩)⟩
    refine ⟨hcb, ⟨⟨e.node, .aux2⟩, xpos, rfl, .refl, fun _ => rfl⟩,
      fun _ => rfl, (fun _ h => by cases h), (fun _ _ h => by cases h), fun _ _ _ => rfl⟩
  | @fan_aux1 e acc cs cb inFn hprev hk hp _ ih =>
    rcases ih with ⟨hcb, ⟨x, xpos, hwx, hxp, _⟩, _, hcs_path, hcs_lt, _⟩
    have hlt : e.node < g.nodes.length := lt_of_kindOf_ne_dead (by rw [hk]; decide)
    have hw0 : wlab ⟨e.node, .prin⟩ = [] := hfan_zero e.node hlt hk
    have hstep1 : InitFanPath g e (g.get ⟨e.node, .prin⟩) := .step hk (Or.inl hp) .refl
    refine ⟨hcb, ⟨x, xpos, by rw [hw0, List.append_nil]; exact hwx, hxp.trans hstep1, fun h => by cases h⟩,
      ?_, ?_, ?_, ?_⟩
    · intro hbad
      rcases htgt e.node hlt hk with ⟨hk', _, _⟩ | ⟨hkl, hpl⟩
      · rcases hbad with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [hk'] at h1 <;> cases h1
      · rcases hbad with ⟨_, h2⟩ | ⟨h1, _⟩
        · rw [hpl] at h2; cases h2
        · rw [hkl] at h1; cases h1
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact ⟨hk, .refl⟩
      · have ⟨hkc, hcp⟩ := hcs_path c hc'
        exact ⟨hkc, hcp.trans hstep1⟩
    · intro hk' c hc
      rcases htgt e.node hlt hk with ⟨_, _, hlt'⟩ | ⟨hkl, _⟩
      · rcases List.mem_cons.mp hc with rfl | hc'
        · exact hlt'
        · exact Nat.lt_trans hlt' (hcs_lt hk c hc')
      · rw [hkl] at hk'; cases hk'
    · intro _ _ hnf
      exfalso; apply hnf
      have hA : g.Active ⟨e.node, .prin⟩ := ⟨hlt, by simp [hk, NodeKind.hasPort]⟩
      rw [hWF.symm _ hA]; exact hk
  | @fan_aux2 e acc cs cb inFn hprev hk hp _ ih =>
    rcases ih with ⟨hcb, ⟨x, xpos, hwx, hxp, _⟩, _, hcs_path, hcs_lt, _⟩
    have hlt : e.node < g.nodes.length := lt_of_kindOf_ne_dead (by rw [hk]; decide)
    have hw0 : wlab ⟨e.node, .prin⟩ = [] := hfan_zero e.node hlt hk
    have hstep1 : InitFanPath g e (g.get ⟨e.node, .prin⟩) := .step hk (Or.inr hp) .refl
    refine ⟨hcb, ⟨x, xpos, by rw [hw0, List.append_nil]; exact hwx, hxp.trans hstep1, fun h => by cases h⟩,
      ?_, ?_, ?_, ?_⟩
    · intro hbad
      rcases htgt e.node hlt hk with ⟨hk', _, _⟩ | ⟨hkl, hpl⟩
      · rcases hbad with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [hk'] at h1 <;> cases h1
      · rcases hbad with ⟨_, h2⟩ | ⟨h1, _⟩
        · rw [hpl] at h2; cases h2
        · rw [hkl] at h1; cases h1
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact ⟨hk, .refl⟩
      · have ⟨hkc, hcp⟩ := hcs_path c hc'
        exact ⟨hkc, hcp.trans hstep1⟩
    · intro hk' c hc
      rcases htgt e.node hlt hk with ⟨_, _, hlt'⟩ | ⟨hkl, _⟩
      · rcases List.mem_cons.mp hc with rfl | hc'
        · exact hlt'
        · exact Nat.lt_trans hlt' (hcs_lt hk c hc')
      · rw [hkl] at hk'; cases hk'
    · intro _ _ hnf
      exfalso; apply hnf
      have hA : g.Active ⟨e.node, .prin⟩ := ⟨hlt, by simp [hk, NodeKind.hasPort]⟩
      rw [hWF.symm _ hA]; exact hk
  | @fan_prin_false e acc c cs cb inFn hprev hk hp _ _ =>
    exfalso
    have hpol' := (RBReach.active_and_pol_true hWF hpol hprev).2
    simp [epPol, hk, hp] at hpol'
  | @fan_prin_true e acc c cs cb inFn hprev hk hp _ _ =>
    exfalso
    have hpol' := (RBReach.active_and_pol_true hWF hpol hprev).2
    simp [epPol, hk, hp] at hpol'

private theorem lookupCBinder_eq_some_nil {l : NodeId} {cs : List (Nat × Bool)}
    {cb : List (NodeId × List (Nat × Bool))}
    (hmem : l ∈ cb.map Prod.fst) (hall : ∀ p ∈ cb, p.2 = []) :
    lookupCBinder l cs cb = some [] := by
  induction cb with
  | nil => simp at hmem
  | cons hd tl ih =>
    rcases hd with ⟨l', csLam⟩
    have hcs : csLam = [] := hall (l', csLam) (by simp)
    subst hcs
    simp only [lookupCBinder, List.map_nil, isSuffixOf_nil_left, Bool.and_true]
    by_cases h : l' = l
    · subst h; simp
    · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte]
      simp only [List.map_cons, List.mem_cons] at hmem
      exact ih (hmem.resolve_left (Ne.symm h)) (fun p hp => hall p (by simp [hp]))

private theorem lookup_eq_some_nil {l : NodeId} {cb : List (NodeId × List (Nat × Bool))}
    (hmem : l ∈ cb.map Prod.fst) (hall : ∀ p ∈ cb, p.2 = []) :
    cb.lookup l = some [] := by
  induction cb with
  | nil => simp at hmem
  | cons hd tl ih =>
    rcases hd with ⟨l', csLam⟩
    have hcs : csLam = [] := hall (l', csLam) (by simp)
    subst hcs
    by_cases h : l = l'
    · subst h; simp [List.lookup]
    · simp only [List.lookup, beq_false_of_ne h]
      simp only [List.map_cons, List.mem_cons] at hmem
      exact ih (hmem.resolve_left h) (fun p hp => hall p (by simp [hp]))

/-- In the initial net, a readback state that has left a depth-1 region sits at a depth-0
`fan` auxiliary port or a depth-0 `lam` variable port. -/
private def InitExited (g : Net) (dp : NodeId → Bool) (e : Endpoint) : Prop :=
  dp e.node = false ∧
    ((g.kindOf e.node = .lam ∧ e.port = .aux1) ∨ (g.kindOf e.node = .fan ∧ e.port ≠ .prin))

private theorem init_exit {g : Net} {dp : NodeId → Bool} {ty : Endpoint → PortType}
    (hWF : g.WellFormed) (hpol : PolNet g (fun _ => true))
    (hty : EAL1Typed g (fun _ => true) dp ty)
    (happ : ∀ a, a < g.nodes.length → g.kindOf a = .app → dp a = false →
      ¬ D1Neg g dp (g.get ⟨a, .aux1⟩))
    {x : Endpoint} (hx : g.Active x) (hD : D1Neg g dp x)
    (hneg : epPol g (fun _ => true) x = false) :
    dp (g.get x).node = true ∨ InitExited g dp (g.get x) := by
  by_cases hdy : dp (g.get x).node = true
  · exact Or.inl hdy
  right
  have hdy' : dp (g.get x).node = false := by simpa using hdy
  have hyA := hWF.target_active x hx
  have hyp : epPol g (fun _ => true) (g.get x) = true := by rw [hpol x hx, hneg]; rfl
  have hc := hty.edge_compat x hx
  obtain ⟨hdx, hcx⟩ := hD
  have htyx : ∃ S, ty x = .d1 S := by
    rcases hcx with ⟨hk, hp⟩ | ⟨hk, hp⟩
    · obtain ⟨_, T, _, _, h2⟩ := hty.lam_d1 x.node hx.1 hk hdx
      cases x with | mk n pt => simp only at hp; subst hp; exact ⟨T, h2⟩
    · obtain ⟨S, T, h0, _, h2⟩ := hty.app_d1 x.node hx.1 hk hdx
      cases x with | mk n pt =>
      cases pt with
      | prin => exact ⟨_, h0⟩
      | aux1 => exact absurd rfl hp
      | aux2 => exact ⟨S, h2⟩
  obtain ⟨S, hS⟩ := htyx
  set y := g.get x with hy
  have hyx : g.get y = x := hWF.symm x hx
  refine ⟨hdy', ?_⟩
  cases hk : g.kindOf y.node with
  | lam =>
    cases hp : y.port with
    | prin =>
      exfalso
      obtain ⟨A, B, h0, _, _⟩ := hty.lam_d0 y.node hyA.1 hk hdy'
      have : y = ⟨y.node, .prin⟩ := by rw [← hp]
      rw [this, h0, hS] at hc; exact hc
    | aux1 => exact Or.inl ⟨rfl, rfl⟩
    | aux2 => exfalso; simp [epPol, hk, hp] at hyp
  | app =>
    exfalso
    cases hp : y.port with
    | prin => simp [epPol, hk, hp] at hyp
    | aux2 => simp [epPol, hk, hp] at hyp
    | aux1 =>
      have : y = ⟨y.node, .aux1⟩ := by rw [← hp]
      apply happ y.node hyA.1 hk hdy'
      rw [← this, hyx]; exact ⟨hdx, hcx⟩
  | fan =>
    cases hp : y.port with
    | prin => exfalso; simp [epPol, hk, hp] at hyp
    | aux1 => exact Or.inr ⟨rfl, by simp⟩
    | aux2 => exact Or.inr ⟨rfl, by simp⟩
  | root => exfalso; have := hyA.2; rw [hk] at this; cases hp : y.port <;> simp_all [epPol, NodeKind.hasPort]
  | era => exfalso; have := hyA.2; rw [hk] at this; cases hp : y.port <;> simp_all [epPol, NodeKind.hasPort]
  | dead => exfalso; have := hyA.2; rw [hk] at this; simp [NodeKind.hasPort] at this

/-- Initial net: from an exited state, every relative readback state is exited. -/
private theorem init_exited_closed {g : Net} {dp : NodeId → Bool} {wlab : Endpoint → Label}
    (hWF : g.WellFormed)
    (hfan_d0 : ∀ f, f < g.nodes.length → g.kindOf f = .fan → dp f = false)
    (hd1_nf : ∀ l, l < g.nodes.length → g.kindOf l = .lam → dp l = true →
      g.kindOf (g.get ⟨l, .aux1⟩).node ≠ .fan)
    (htgt : ∀ f, f < g.nodes.length → g.kindOf f = .fan →
      (g.kindOf (g.get ⟨f, .prin⟩).node = .fan ∧
        ((g.get ⟨f, .prin⟩).port = .aux1 ∨ (g.get ⟨f, .prin⟩).port = .aux2) ∧
        (g.get ⟨f, .prin⟩).node < f) ∨
      (g.kindOf (g.get ⟨f, .prin⟩).node = .lam ∧ (g.get ⟨f, .prin⟩).port = .aux1))
    {e₀ acc₀ cs₀ cb₀ inFn₀ e acc cs cb inFn}
    (h0 : InitExited g dp e₀)
    (h : RBSub g id wlab e₀ acc₀ cs₀ cb₀ inFn₀ e acc cs cb inFn) :
    InitExited g dp e := by
  have fan_step : ∀ n : NodeId, g.kindOf n = .fan → InitExited g dp (g.get ⟨n, .prin⟩) := by
    intro n hk
    have hlt : n < g.nodes.length := hWF.active_of_kindOf_ne_dead (by rw [hk]; decide)
    rcases htgt n hlt hk with ⟨hk', hp', _⟩ | ⟨hkl, hpl⟩
    · have hA := hWF.target_active ⟨n, .prin⟩ ⟨hlt, by simp [hk, NodeKind.hasPort]⟩
      refine ⟨hfan_d0 _ hA.1 hk', Or.inr ⟨hk', ?_⟩⟩
      rcases hp' with h | h <;> rw [h] <;> simp
    · have hA := hWF.target_active ⟨n, .prin⟩ ⟨hlt, by simp [hk, NodeKind.hasPort]⟩
      refine ⟨?_, Or.inl ⟨hkl, hpl⟩⟩
      cases hd : dp (g.get ⟨n, .prin⟩).node with
      | false => rfl
      | true =>
        exfalso
        apply hd1_nf _ hA.1 hkl hd
        have hyl : (⟨(g.get ⟨n, .prin⟩).node, .aux1⟩ : Endpoint) = g.get ⟨n, .prin⟩ := by
          rw [← hpl]
        rw [hyl, hWF.symm _ ⟨hlt, by simp [hk, NodeKind.hasPort]⟩]; exact hk
  induction h with
  | refl => exact h0
  | lam_prin _ hk hp ih =>
    obtain ⟨_, ⟨_, hp'⟩ | ⟨hk', _⟩⟩ := ih
    · rw [hp] at hp'; cases hp'
    · rw [hk] at hk'; cases hk'
  | app_fn _ hk _ ih =>
    obtain ⟨_, ⟨hk', _⟩ | ⟨hk', _⟩⟩ := ih <;> rw [hk] at hk' <;> cases hk'
  | app_arg _ hk _ ih =>
    obtain ⟨_, ⟨hk', _⟩ | ⟨hk', _⟩⟩ := ih <;> rw [hk] at hk' <;> cases hk'
  | fan_aux1 _ hk _ _ _ => exact fan_step _ hk
  | fan_aux2 _ hk _ _ _ => exact fan_step _ hk
  | fan_prin_false _ hk hp _ ih =>
    obtain ⟨_, ⟨hk', _⟩ | ⟨_, hp'⟩⟩ := ih
    · rw [hk] at hk'; cases hk'
    · exact absurd hp hp'
  | fan_prin_true _ hk hp _ ih =>
    obtain ⟨_, ⟨hk', _⟩ | ⟨_, hp'⟩⟩ := ih
    · rw [hk] at hk'; cases hk'
    · exact absurd hp hp'

/-- Initial net: from a depth-1 state, every relative readback state is depth-1 or exited. -/
private theorem init_d1_or_exited {g : Net} {dp : NodeId → Bool} {ty : Endpoint → PortType}
    {wlab : Endpoint → Label}
    (hWF : g.WellFormed) (hpol : PolNet g (fun _ => true))
    (hty : EAL1Typed g (fun _ => true) dp ty)
    (happ : ∀ a, a < g.nodes.length → g.kindOf a = .app → dp a = false →
      ¬ D1Neg g dp (g.get ⟨a, .aux1⟩))
    (hfan_d0 : ∀ f, f < g.nodes.length → g.kindOf f = .fan → dp f = false)
    (hd1_nf : ∀ l, l < g.nodes.length → g.kindOf l = .lam → dp l = true →
      g.kindOf (g.get ⟨l, .aux1⟩).node ≠ .fan)
    (htgt : ∀ f, f < g.nodes.length → g.kindOf f = .fan →
      (g.kindOf (g.get ⟨f, .prin⟩).node = .fan ∧
        ((g.get ⟨f, .prin⟩).port = .aux1 ∨ (g.get ⟨f, .prin⟩).port = .aux2) ∧
        (g.get ⟨f, .prin⟩).node < f) ∨
      (g.kindOf (g.get ⟨f, .prin⟩).node = .lam ∧ (g.get ⟨f, .prin⟩).port = .aux1))
    {e₀ acc₀ cs₀ cb₀ inFn₀ e acc cs cb inFn}
    (h0 : dp e₀.node = true ∨ InitExited g dp e₀)
    (h : RBSub g id wlab e₀ acc₀ cs₀ cb₀ inFn₀ e acc cs cb inFn) :
    dp e.node = true ∨ InitExited g dp e := by
  induction h with
  | refl => exact h0
  | @lam_prin e acc cs cb inFn hprev hk hp ih =>
    rcases ih with hd | hx
    · have hlt : e.node < g.nodes.length := hWF.active_of_kindOf_ne_dead (by rw [hk]; decide)
      exact init_exit hWF hpol hty happ ⟨hlt, by simp [hk, NodeKind.hasPort]⟩
        ⟨hd, Or.inl ⟨hk, rfl⟩⟩ (by simp [epPol, hk])
    · exact Or.inr (init_exited_closed (wlab := wlab) (e₀ := e) (acc₀ := acc) (cs₀ := cs) (cb₀ := cb) (inFn₀ := inFn)
        hWF hfan_d0 hd1_nf htgt hx (RBSub.lam_prin .refl hk hp))
  | @app_fn e acc cs cb inFn hprev hk hp ih =>
    rcases ih with hd | hx
    · have hlt : e.node < g.nodes.length := hWF.active_of_kindOf_ne_dead (by rw [hk]; decide)
      exact init_exit hWF hpol hty happ ⟨hlt, by simp [hk, NodeKind.hasPort]⟩
        ⟨hd, Or.inr ⟨hk, by simp⟩⟩ (by simp [epPol, hk])
    · exact Or.inr (init_exited_closed (wlab := wlab) (e₀ := e) (acc₀ := acc) (cs₀ := cs) (cb₀ := cb) (inFn₀ := inFn)
        hWF hfan_d0 hd1_nf htgt hx (RBSub.app_fn .refl hk hp))
  | @app_arg e acc cs cb inFn hprev hk hp ih =>
    rcases ih with hd | hx
    · have hlt : e.node < g.nodes.length := hWF.active_of_kindOf_ne_dead (by rw [hk]; decide)
      exact init_exit hWF hpol hty happ ⟨hlt, by simp [hk, NodeKind.hasPort]⟩
        ⟨hd, Or.inr ⟨hk, by simp⟩⟩ (by simp [epPol, hk])
    · exact Or.inr (init_exited_closed (wlab := wlab) (e₀ := e) (acc₀ := acc) (cs₀ := cs) (cb₀ := cb) (inFn₀ := inFn)
        hWF hfan_d0 hd1_nf htgt hx (RBSub.app_arg .refl hk hp))
  | @fan_aux1 e acc cs cb inFn hprev hk hp hn ih =>
    rcases ih with hd | hx
    · have hlt : e.node < g.nodes.length := hWF.active_of_kindOf_ne_dead (by rw [hk]; decide)
      rw [hfan_d0 _ hlt hk] at hd; cases hd
    · exact Or.inr (init_exited_closed (wlab := wlab) (e₀ := e) (acc₀ := acc) (cs₀ := cs) (cb₀ := cb) (inFn₀ := inFn)
        hWF hfan_d0 hd1_nf htgt hx (RBSub.fan_aux1 .refl hk hp hn))
  | @fan_aux2 e acc cs cb inFn hprev hk hp hn ih =>
    rcases ih with hd | hx
    · have hlt : e.node < g.nodes.length := hWF.active_of_kindOf_ne_dead (by rw [hk]; decide)
      rw [hfan_d0 _ hlt hk] at hd; cases hd
    · exact Or.inr (init_exited_closed (wlab := wlab) (e₀ := e) (acc₀ := acc) (cs₀ := cs) (cb₀ := cb) (inFn₀ := inFn)
        hWF hfan_d0 hd1_nf htgt hx (RBSub.fan_aux2 .refl hk hp hn))
  | @fan_prin_false e acc c cs cb inFn hprev hk hp hc ih =>
    rcases ih with hd | hx
    · have hlt : e.node < g.nodes.length := hWF.active_of_kindOf_ne_dead (by rw [hk]; decide)
      rw [hfan_d0 _ hlt hk] at hd; cases hd
    · exact Or.inr (init_exited_closed (wlab := wlab) (e₀ := e) (acc₀ := acc) (cs₀ := (c, false) :: cs) (cb₀ := cb)
        (inFn₀ := inFn) hWF hfan_d0 hd1_nf htgt hx (RBSub.fan_prin_false .refl hk hp hc))
  | @fan_prin_true e acc c cs cb inFn hprev hk hp hc ih =>
    rcases ih with hd | hx
    · have hlt : e.node < g.nodes.length := hWF.active_of_kindOf_ne_dead (by rw [hk]; decide)
      rw [hfan_d0 _ hlt hk] at hd; cases hd
    · exact Or.inr (init_exited_closed (wlab := wlab) (e₀ := e) (acc₀ := acc) (cs₀ := (c, true) :: cs) (cb₀ := cb)
        (inFn₀ := inFn) hWF hfan_d0 hd1_nf htgt hx (RBSub.fan_prin_true .refl hk hp hc))

/-- **Main Compilation Theorem for `M4`:**
Every closed `EAL₁`-typable λ-term `t` (`HasAffineBoxType [] t A`) compiles to an `EAL1State` on
`Net.termToNet t` with `K := (Net.termToNet t).size ≤ 2 * t.size + 1`, `u := LTerm.freshLabel t`,
and `Done := []`. -/
theorem termToNet_eal1_state {t : Term} {A : EALType} (heal : HasAffineBoxType [] t A) :
    ∃ K d dp ty color wlab,
      K ≤ 2 * t.size + 1 ∧
      EAL1State (termToNet t) K d dp ty color wlab (LTerm.freshLabel t) [] := by
  have hcl : t.Closed := heal.closedAt
  have hWF : (termToNet t).WellFormed := termToNet_wellFormed hcl
  have hpol : PolNet (termToNet t) (fun _ => true) := termToNet_pol hcl
  obtain ⟨dp, ty, hty, hfan_d0, hd1_nf, happ_res⟩ := termToNet_typed heal
  have hw := termToNet_wlab hcl
  have hrb := termToNet_readback hcl
  have hfan_zero : ∀ f, f < (termToNet t).nodes.length → (termToNet t).kindOf f = .fan →
      termToNetWLab t ⟨f, .prin⟩ = [] := hw.fan_prin
  have htgt : ∀ f, f < (termToNet t).nodes.length → (termToNet t).kindOf f = .fan →
      ((termToNet t).kindOf ((termToNet t).get ⟨f, .prin⟩).node = .fan ∧
        (((termToNet t).get ⟨f, .prin⟩).port = .aux1 ∨ ((termToNet t).get ⟨f, .prin⟩).port = .aux2) ∧
        ((termToNet t).get ⟨f, .prin⟩).node < f) ∨
      ((termToNet t).kindOf ((termToNet t).get ⟨f, .prin⟩).node = .lam ∧
        ((termToNet t).get ⟨f, .prin⟩).port = .aux1) :=
    fun f hf hk => hw.fan_target f hf hk id
  refine ⟨(termToNet t).nodes.length, fun _ => true, dp, ty, id, termToNetWLab t, termToNet_size_le t, ?_⟩
  refine ⟨hWF, hpol, hty, ?_, ?_, hrb, LTerm.freshLabel_wellLabeled t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `color_lt`
    intro f hkf
    dsimp only [id]
    exact lt_of_kindOf_ne_dead (by rw [hkf]; decide)
  · -- `wlab_symm`
    intro e he
    exact hw.symm e he id
  · -- `d1_exact`
    intro l acc cs cb inFn hkl hdp hr
    have hlt_l : l < (termToNet t).nodes.length := lt_of_kindOf_ne_dead (by rw [hkl]; decide)
    have ⟨hcb, _, _, _, _, hcs_d1⟩ := init_rbReach_props hWF hpol hfan_zero htgt hr
    have hcs_nil : cs = [] := hcs_d1 hkl rfl (hd1_nf l hlt_l hkl hdp)
    obtain ⟨u', hrb'⟩ := LReadbackIn.of_rbSub hr hrb
    cases hrb' with
    | lam_var _ _ hlu =>
      have ⟨_, _, hmem⟩ := lookupBinder_eraseBinders_imp_cbinder hlu
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
      have hpn : p.2 = [] := hcb p hp
      rw [hcs_nil, ← hpn]; exact hp
    | lam_prin _ hp2 _ => cases hp2
    | _ => simp_all
  · -- `d1_conf`
    intro l acc₀ cs₀ cb₀ inFn₀ x accx csx cbx inFnx acc cb inFn hkl hdp _ h1 hdx h2
    have hstart := init_d1_or_exited (wlab := termToNetWLab t) hWF hpol hty happ_res hfan_d0 hd1_nf htgt
      (Or.inl hdp) (RBSub.trans (RBSub.lam_prin (e := ⟨l, .prin⟩) (acc := acc₀) (cs := cs₀)
        (cb := cb₀) (inFn := inFn₀) .refl hkl rfl) h1)
    have hxe : InitExited (termToNet t) dp x := by
      rcases hstart with hd | hx
      · rw [hdx] at hd; cases hd
      · exact hx
    have hfin := init_exited_closed hWF hfan_d0 hd1_nf htgt hxe h2
    have := hfin.1; simp only at this; rw [hdp] at this; cases this
  · -- `d0_balanced_lam`
    intro l acc₀ cs₀ cb₀ inFn₀ e acc cs cb inFn hkl _ hr hsub
    have hlt_l : l < (termToNet t).nodes.length := lt_of_kindOf_ne_dead (by rw [hkl]; decide)
    have hA : (termToNet t).Active ⟨l, .aux2⟩ := ⟨hlt_l, by simp [hkl, NodeKind.hasPort]⟩
    have h0A := hWF.target_active _ hA
    have h0p : epPol (termToNet t) (fun _ => true) ((termToNet t).get ⟨l, .aux2⟩) = true := by
      rw [hpol _ hA]; simp [epPol, hkl]
    exact RBSub.stack_suffix_of_dir_true hWF hpol h0A h0p hsub
  · -- `d0_balanced_app`
    intro ap acc₀ cs₀ cb₀ inFn₀ e acc cs cb inFn hka _ hr hsub
    have hlt_a : ap < (termToNet t).nodes.length := lt_of_kindOf_ne_dead (by rw [hka]; decide)
    have hA : (termToNet t).Active ⟨ap, .aux2⟩ := ⟨hlt_a, by simp [hka, NodeKind.hasPort]⟩
    have h0A := hWF.target_active _ hA
    have h0p : epPol (termToNet t) (fun _ => true) ((termToNet t).get ⟨ap, .aux2⟩) = true := by
      rw [hpol _ hA]; simp [epPol, hka]
    exact RBSub.stack_suffix_of_dir_true hWF hpol h0A h0p hsub
  · -- `inside_or_outside`
    intro l c hkl _ hclt
    by_cases hkc : (termToNet t).kindOf c = .fan
    · obtain ⟨l_c, hkl_c, hpath_c⟩ := InitFanPath.exists_lam htgt c c (Nat.le_refl c) hclt hkc
      by_cases hlc : l_c = l
      · subst hlc
        left
        intro e acc cs cb inFn hr hke hpe hcol
        have hec : e.node = c := hcol
        have ⟨_, _, _, _, hcs_lt, _⟩ := init_rbReach_props hWF hpol hfan_zero htgt hr
        have hpath_e : InitFanPath (termToNet t) e ⟨l_c, .aux1⟩ :=
          .step hke hpe (by rw [hec]; exact hpath_c)
        obtain ⟨cs', hsub⟩ := InitFanPath.to_rbSub htgt hfan_zero hpath_e (acc := acc) (cs := cs)
          (cb := cb) (inFn := inFn) hcs_lt
        obtain ⟨u', hrb'⟩ := LReadbackIn.of_rbSub (hr.trans hsub) hrb
        cases hrb' with
        | lam_var _ _ hlu =>
          obtain ⟨_, _, hmem⟩ := lookupBinder_eraseBinders_imp_cbinder hlu
          exact hmem
        | lam_prin _ hp2 _ => cases hp2
        | _ => simp_all
      · right
        intro acc cs cb inFn csLam pfx hr _ hcs hmem
        have ⟨_, _, _, hcs_path, _, _⟩ := init_rbReach_props hWF hpol hfan_zero htgt hr
        have hc_in : c ∈ cs.map Prod.fst := by
          rw [hcs, List.map_append]; exact List.mem_append_left _ hmem
        have ⟨_, hpath_l⟩ := hcs_path c hc_in
        exact hlc (InitFanPath.to_lam_det hpath_c hkl_c hpath_l hkl)
    · left
      intro e _ _ _ _ _ hke _ hcol
      have : (termToNet t).kindOf c = .fan := hcol ▸ hke
      exact absurd this hkc
  · -- `fn_lam_unique`
    intro l₁ l₂ acc cs₁ cb₁ cs₂ cb₂ hk1 hk2 hr1 hr2
    have ⟨_, ⟨x₁, hx1, hw1, _, hget1⟩, hcs1, _, _, _⟩ := init_rbReach_props hWF hpol hfan_zero htgt hr1
    have ⟨_, ⟨x₂, hx2, hw2, _, hget2⟩, hcs2, _, _, _⟩ := init_rbReach_props hWF hpol hfan_zero htgt hr2
    have hx_eq : x₁ = x₂ := hw.pos_inj x₁ x₂ hx1 hx2 id id (hw1.trans hw2.symm)
    have hg1 : (termToNet t).get x₁ = ⟨l₁, .prin⟩ := hget1 (hcs1 (Or.inl ⟨hk1, rfl⟩))
    have hg2 : (termToNet t).get x₂ = ⟨l₂, .prin⟩ := hget2 (hcs2 (Or.inl ⟨hk2, rfl⟩))
    rw [hx_eq] at hg1
    have heq := hg1.symm.trans hg2
    exact congrArg Endpoint.node heq
  · -- `fn_fan_disjoint`
    intro f acc cs₁ cb₁ cs₂ cb₂ hkf _ hr1 hr2
    have ⟨_, ⟨x₁, hx1, hw1, hp1, _⟩, _, _, _, _⟩ := init_rbReach_props hWF hpol hfan_zero htgt hr1
    have ⟨_, ⟨x₂, hx2, hw2, hp2, _⟩, _, _, _, _⟩ := init_rbReach_props hWF hpol hfan_zero htgt hr2
    have hx_eq : x₁ = x₂ := hw.pos_inj x₁ x₂ hx1 hx2 id id (hw1.trans hw2.symm)
    rw [hx_eq] at hp1
    have hpt := InitFanPath.same_fan_eq htgt hkf hp1 hp2
    cases hpt
  · -- `cofan_disjoint`
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd
    cases hd
  · -- `fan_no_zero_cycle`
    intro f' p₁ p₂ acc cs cb inFn cs' hkf _ _ _ hne hR hw
    have hinv : ∀ {e suf cst},
        FanWalk (termToNet t) id (termToNetWLab t) ⟨f', p₁⟩ cs e suf cst →
        (e = ⟨f', p₁⟩ ∨
          ((termToNet t).kindOf e.node = .fan ∧ e.node < f') ∨
          ((termToNet t).kindOf e.node = .lam ∧ e.port = .aux1)) ∧
        RBReach (termToNet t) id (termToNetWLab t) e (acc ++ suf) cst cb inFn := by
      intro e suf cst hwk
      induction hwk with
      | nil => exact ⟨Or.inl rfl, by simpa using hR⟩
      | @aux1 e suf cst _ hke hpe hn ih =>
        obtain ⟨hi, hRe⟩ := ih
        have hle : e.node ≤ f' := by
          rcases hi with rfl | ⟨_, hlt⟩ | ⟨hkl, _⟩
          · exact Nat.le_refl _
          · exact Nat.le_of_lt hlt
          · rw [hkl] at hke; cases hke
        have hlt_e : e.node < (termToNet t).nodes.length := lt_of_kindOf_ne_dead (by rw [hke]; decide)
        refine ⟨?_, ?_⟩
        · rcases htgt e.node hlt_e hke with ⟨hk2, _, hlt2⟩ | ⟨hk2, hp2⟩
          · exact Or.inr (Or.inl ⟨hk2, Nat.lt_of_lt_of_le hlt2 hle⟩)
          · exact Or.inr (Or.inr ⟨hk2, hp2⟩)
        · simpa only [List.append_assoc] using RBSub.fan_aux1 hRe hke hpe hn
      | @aux2 e suf cst _ hke hpe hn ih =>
        obtain ⟨hi, hRe⟩ := ih
        have hle : e.node ≤ f' := by
          rcases hi with rfl | ⟨_, hlt⟩ | ⟨hkl, _⟩
          · exact Nat.le_refl _
          · exact Nat.le_of_lt hlt
          · rw [hkl] at hke; cases hke
        have hlt_e : e.node < (termToNet t).nodes.length := lt_of_kindOf_ne_dead (by rw [hke]; decide)
        refine ⟨?_, ?_⟩
        · rcases htgt e.node hlt_e hke with ⟨hk2, _, hlt2⟩ | ⟨hk2, hp2⟩
          · exact Or.inr (Or.inl ⟨hk2, Nat.lt_of_lt_of_le hlt2 hle⟩)
          · exact Or.inr (Or.inr ⟨hk2, hp2⟩)
        · simpa only [List.append_assoc] using RBSub.fan_aux2 hRe hke hpe hn
      | prin_false _ hke hpe _ ih =>
        exfalso
        have hp := (RBReach.active_and_pol_true hWF hpol ih.2).2
        simp [epPol, hke, hpe] at hp
      | prin_true _ hke hpe _ ih =>
        exfalso
        have hp := (RBReach.active_and_pol_true hWF hpol ih.2).2
        simp [epPol, hke, hpe] at hp
    rcases (hinv hw).1 with h1 | ⟨_, hlt⟩ | ⟨hkl, _⟩
    · exact hne (congrArg Endpoint.port h1).symm
    · exact Nat.lt_irrefl _ hlt
    · simp only at hkl; rw [hkf] at hkl; cases hkl

end EAL1
end LambdaEval


