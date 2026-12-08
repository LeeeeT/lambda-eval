import LambdaEval.Defs.Fragments

namespace LambdaEval

/-! ### Closedness of STLC-typable terms -/

theorem HasSimpleType.closedAt {Γ : List SimpleType} {t : Term} {A : SimpleType}
    (h : HasSimpleType Γ t A) : t.ClosedAt Γ.length := by
  induction h with
  | @var Γ n A hn =>
    cases Nat.lt_or_ge n Γ.length with
    | inl hlt => exact hlt
    | inr hge =>
      rw [List.getElem?_eq_none hge] at hn
      cases hn
  | lam _ ih => exact ih
  | app _ _ ihf iha => exact ⟨ihf, iha⟩

theorem IsSTLCTypable.closed {t : Term} (h : IsSTLCTypable t) : t.Closed :=
  let ⟨_, hA⟩ := h
  hA.closedAt

/-! ### Parallel substitution and β-reduction congruence -/

namespace Term

private def liftSubst (σ : Nat → Term) : Nat → Term
  | 0     => .var 0
  | n + 1 => (σ n).shift 1 0

private def subst (σ : Nat → Term) : Term → Term
  | var n   => σ n
  | lam b   => lam (b.subst (liftSubst σ))
  | app f a => app (f.subst σ) (a.subst σ)

private def consSubst (u : Term) (σ : Nat → Term) : Nat → Term
  | 0     => u
  | n + 1 => σ n

private def betaSubstAt (j : Nat) (s : Term) (n : Nat) : Term :=
  if n < j then .var n
  else if n = j then s
  else .var (n - 1)

private theorem liftRen_comp (ρ₁ ρ₂ : Nat → Nat) :
    (fun n => liftRen ρ₁ (liftRen ρ₂ n)) = liftRen (fun n => ρ₁ (ρ₂ n)) := by
  funext n
  cases n <;> rfl

private theorem rename_rename (t : Term) (ρ₁ ρ₂ : Nat → Nat) :
    (t.rename ρ₂).rename ρ₁ = t.rename (fun n => ρ₁ (ρ₂ n)) := by
  induction t generalizing ρ₁ ρ₂ with
  | var _ => rfl
  | lam b ih => simp [rename, ih, liftRen_comp]
  | app f a ihf iha => simp [rename, ihf, iha]

private theorem liftSubst_var : liftSubst .var = .var := by
  funext n
  cases n <;> rfl

private theorem subst_var (t : Term) : t.subst .var = t := by
  induction t with
  | var _ => rfl
  | lam b ih => simp [subst, liftSubst_var, ih]
  | app f a ihf iha => simp [subst, ihf, iha]

private theorem liftSubst_comp_ren (σ : Nat → Term) (ρ : Nat → Nat) :
    (fun n => liftSubst σ (liftRen ρ n)) = liftSubst (fun n => σ (ρ n)) := by
  funext n
  cases n <;> rfl

private theorem subst_rename (t : Term) (σ : Nat → Term) (ρ : Nat → Nat) :
    (t.rename ρ).subst σ = t.subst (fun n => σ (ρ n)) := by
  induction t generalizing σ ρ with
  | var _ => rfl
  | lam b ih => simp [rename, subst, ih, liftSubst_comp_ren]
  | app f a ihf iha => simp [rename, subst, ihf, iha]

private theorem ren_comp_liftSubst (ρ : Nat → Nat) (σ : Nat → Term) :
    (fun n => (liftSubst σ n).rename (liftRen ρ)) = liftSubst (fun n => (σ n).rename ρ) := by
  funext n
  cases n with
  | zero => rfl
  | succ k =>
    simp only [liftSubst, shift, rename_rename]
    rfl

private theorem rename_subst (t : Term) (ρ : Nat → Nat) (σ : Nat → Term) :
    (t.subst σ).rename ρ = t.subst (fun n => (σ n).rename ρ) := by
  induction t generalizing ρ σ with
  | var _ => rfl
  | lam b ih => simp [rename, subst, ih, ren_comp_liftSubst]
  | app f a ihf iha => simp [rename, subst, ihf, iha]

private theorem liftSubst_comp (τ σ : Nat → Term) :
    (fun n => (liftSubst σ n).subst (liftSubst τ)) = liftSubst (fun n => (σ n).subst τ) := by
  funext n
  cases n with
  | zero => rfl
  | succ k =>
    simp only [liftSubst, shift, subst_rename, rename_subst]
    rfl

private theorem subst_subst (t : Term) (τ σ : Nat → Term) :
    (t.subst σ).subst τ = t.subst (fun n => (σ n).subst τ) := by
  induction t generalizing τ σ with
  | var _ => rfl
  | lam b ih => simp [subst, ih, liftSubst_comp]
  | app f a ihf iha => simp [subst, ihf, iha]

private theorem liftSubst_betaSubstAt (j : Nat) (s : Term) :
    liftSubst (betaSubstAt j s) = betaSubstAt (j + 1) (s.shift 1 0) := by
  funext n
  cases n with
  | zero => simp [liftSubst, betaSubstAt]
  | succ k =>
    simp only [liftSubst, betaSubstAt]
    by_cases h1 : k < j
    · have h1' : k + 1 < j + 1 := by omega
      simp [h1, h1', shift, rename, shiftRen]
    · by_cases h2 : k = j
      · subst h2
        simp [Nat.lt_irrefl]
      · have h1' : ¬ (k + 1 < j + 1) := by omega
        have hsub : k - 1 + 1 = k := by omega
        simp [h1, h2, h1', shift, rename, shiftRen, hsub]

private theorem substBeta_eq_subst (t : Term) (j : Nat) (s : Term) :
    t.substBeta j s = t.subst (betaSubstAt j s) := by
  induction t generalizing j s with
  | var n => rfl
  | lam b ih => simp [substBeta, subst, ih, liftSubst_betaSubstAt]
  | app f a ihf iha => simp [substBeta, subst, ihf, iha]

private theorem betaSubstAt_zero (s : Term) :
    betaSubstAt 0 s = consSubst s .var := by
  funext n
  cases n <;> simp [betaSubstAt, consSubst]

private theorem substBeta_zero_eq (t s : Term) :
    t.substBeta 0 s = t.subst (consSubst s .var) := by
  rw [substBeta_eq_subst, betaSubstAt_zero]

private theorem subst_liftSubst_substBeta (b u : Term) (σ : Nat → Term) :
    (b.subst (liftSubst σ)).substBeta 0 u = b.subst (consSubst u σ) := by
  rw [substBeta_zero_eq, subst_subst]
  congr 1
  funext n
  cases n with
  | zero => rfl
  | succ k =>
    simp only [liftSubst, shift, subst_rename]
    have h : (fun m => consSubst u .var (shiftRen 1 0 m)) = .var := by
      funext m
      simp [shiftRen, consSubst]
    rw [h, subst_var]
    rfl

private theorem substBeta_subst (body arg : Term) (σ : Nat → Term) :
    (body.substBeta 0 arg).subst σ = (body.subst (liftSubst σ)).substBeta 0 (arg.subst σ) := by
  rw [substBeta_zero_eq, subst_subst, subst_liftSubst_substBeta]
  congr 1
  funext n
  cases n <;> rfl

end Term

private theorem BetaStep.subst {t t' : Term} (h : BetaStep t t') (σ : Nat → Term) :
    BetaStep (t.subst σ) (t'.subst σ) := by
  induction h generalizing σ with
  | beta body arg =>
    simp only [Term.subst, Term.substBeta_subst]
    exact .beta _ _
  | lam _ ih => exact .lam (ih _)
  | appL _ ih => exact .appL (ih _)
  | appR _ ih => exact .appR (ih _)

private theorem BetaStep.substBeta_left {b b' : Term} (h : BetaStep b b') (u : Term) :
    BetaStep (b.substBeta 0 u) (b'.substBeta 0 u) := by
  rw [Term.substBeta_zero_eq, Term.substBeta_zero_eq]
  exact h.subst _

private theorem sn_of_sim {f : Term → Term}
    (hf : ∀ {x y}, BetaStep x y → BetaStep (f x) (f y))
    {t : Term} (hsn : StronglyNormalizing (f t)) :
    StronglyNormalizing t := by
  generalize hu : f t = u at hsn
  induction hsn generalizing t with
  | intro u _ ih =>
    subst hu
    exact Acc.intro t fun t' ht' => ih (f t') (hf ht') rfl

private theorem sn_of_appL {f a : Term} (h : StronglyNormalizing (.app f a)) :
    StronglyNormalizing f :=
  sn_of_sim (f := fun x => .app x a) (fun hs => .appL hs) h

private theorem sn_of_substBeta_var0 {b : Term}
    (h : StronglyNormalizing (b.substBeta 0 (.var 0))) :
    StronglyNormalizing b :=
  sn_of_sim (f := fun x => x.substBeta 0 (.var 0)) (fun hs => hs.substBeta_left (.var 0)) h

/-! ### Tait's reducibility candidates for STLC -/

private def Neutral : Term → Prop
  | .lam _ => False
  | _      => True

private def Red : SimpleType → Term → Prop
  | .base _,  t => StronglyNormalizing t
  | .arr A B, t => ∀ u, Red A u → Red B (.app t u)

private theorem red_props (A : SimpleType) :
    (∀ t, Red A t → StronglyNormalizing t) ∧
    (∀ t t', Red A t → BetaStep t t' → Red A t') ∧
    (∀ t, Neutral t → (∀ t', BetaStep t t' → Red A t') → Red A t) := by
  induction A with
  | base _ =>
    refine ⟨fun _ h => h, fun _ _ h hs => h.inv hs, fun t _ h => Acc.intro t h⟩
  | arr A B ihA ihB =>
    rcases ihA with ⟨snA, stepA, neutA⟩
    rcases ihB with ⟨snB, stepB, neutB⟩
    have varA : Red A (.var 0) :=
      neutA (.var 0) trivial fun t' h => nomatch h
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      exact sn_of_appL (snB _ (ht (.var 0) varA))
    · intro t t' ht hstep u hu
      exact stepB _ _ (ht u hu) (.appL hstep)
    · intro t hneut hsteps u hu
      have hu_sn : StronglyNormalizing u := snA u hu
      induction hu_sn with
      | intro u _ ihu =>
        apply neutB (.app t u) trivial
        intro w hw
        cases hw with
        | beta _ _ => exact False.elim hneut
        | appL ht' => exact hsteps _ ht' u hu
        | appR hu' => exact ihu _ hu' (stepA _ _ hu hu')

private theorem Red.sn {A : SimpleType} {t : Term} (h : Red A t) : StronglyNormalizing t :=
  (red_props A).1 t h

private theorem Red.step {A : SimpleType} {t t' : Term} (h : Red A t) (hs : BetaStep t t') :
    Red A t' :=
  (red_props A).2.1 t t' h hs

private theorem Red.neutral {A : SimpleType} {t : Term}
    (hn : Neutral t) (hs : ∀ t', BetaStep t t' → Red A t') : Red A t :=
  (red_props A).2.2 t hn hs

private theorem Red.var (A : SimpleType) (n : Nat) : Red A (.var n) :=
  Red.neutral trivial fun _ h => nomatch h

private theorem Red.lam {A B : SimpleType} {b : Term}
    (hb : ∀ u, Red A u → Red B (b.substBeta 0 u)) :
    Red (.arr A B) (.lam b) := by
  have hb_sn : StronglyNormalizing b :=
    sn_of_substBeta_var0 (hb (.var 0) (Red.var A 0)).sn
  induction hb_sn with
  | intro b _ ihb =>
    intro u hu
    have hu_sn : StronglyNormalizing u := hu.sn
    induction hu_sn with
    | intro u _ ihu =>
      apply Red.neutral (t := .app (.lam b) u) trivial
      intro w hw
      cases hw with
      | beta _ _ => exact hb u hu
      | appL hlam =>
        cases hlam with
        | lam hb' =>
          exact ihb _ hb' (fun v hv => (hb v hv).step (hb'.substBeta_left v)) u hu
      | appR hu' =>
        exact ihu _ hu' (hu.step hu')

private theorem HasSimpleType.red {Γ : List SimpleType} {t : Term} {A : SimpleType}
    (ht : HasSimpleType Γ t A) {σ : Nat → Term}
    (hσ : ∀ n B, Γ[n]? = some B → Red B (σ n)) :
    Red A (t.subst σ) := by
  induction ht generalizing σ with
  | var h => exact hσ _ _ h
  | app _ _ ihf iha => exact (ihf hσ) _ (iha hσ)
  | lam _ ih =>
    apply Red.lam
    intro u hu
    rw [Term.subst_liftSubst_substBeta]
    apply ih
    intro n C hn
    cases n with
    | zero =>
      cases hn
      exact hu
    | succ k =>
      exact hσ k C hn

/-- Tait's theorem: every STLC-typable λ-term is strongly normalizing. -/
theorem IsSTLCTypable.stronglyNormalizing {t : Term} (h : IsSTLCTypable t) :
    StronglyNormalizing t := by
  rcases h with ⟨A, hA⟩
  have hred : Red A (t.subst .var) := hA.red fun _ _ hn => by cases hn
  rw [Term.subst_var] at hred
  exact hred.sn

/-- Every STLC-typable λ-term is closed and strongly normalizing. -/
theorem IsSTLCTypable.toSNClosed {t : Term} (h : IsSTLCTypable t) : IsSNClosed t :=
  ⟨h.closed, h.stronglyNormalizing⟩

end LambdaEval
