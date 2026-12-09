import LambdaEval.Defs.Reduction
import LambdaEval.Proofs.StrongNormalization

/-!
# Church–Rosser (Confluence) of Full β-Reduction

Proves confluence of full β-reduction (`StepsIn BetaStep`) via Takahashi's complete development
(`completeDev`) for parallel β-reduction (`ParStep`), yielding uniqueness of β-normal forms:

  `NormalizesIn BetaStep L₁ t nf₁ → NormalizesIn BetaStep L₂ t nf₂ → nf₁ = nf₂`.
-/

namespace LambdaEval

/-! ### Auxiliary de Bruijn Substitution Lemmas -/

namespace Term

theorem liftRen_comp (ρ₁ ρ₂ : Nat → Nat) :
    liftRen (ρ₁ ∘ ρ₂) = liftRen ρ₁ ∘ liftRen ρ₂ := by
  funext n
  cases n <;> rfl

theorem rename_comp (ρ₁ ρ₂ : Nat → Nat) (t : Term) :
    (t.rename ρ₂).rename ρ₁ = t.rename (ρ₁ ∘ ρ₂) := by
  induction t generalizing ρ₁ ρ₂ with
  | var _ => rfl
  | lam b ih => simp [rename, ih, liftRen_comp]
  | app f a ihf iha => simp [rename, ihf, iha]

theorem rename_ext {ρ₁ ρ₂ : Nat → Nat} (h : ∀ n, ρ₁ n = ρ₂ n) (t : Term) :
    t.rename ρ₁ = t.rename ρ₂ := by
  have : ρ₁ = ρ₂ := funext h
  rw [this]

theorem shift_shift_comm (t : Term) (d₁ d₂ c₁ c₂ : Nat) (h : c₁ ≤ c₂) :
    (t.shift d₂ c₂).shift d₁ c₁ = (t.shift d₁ c₁).shift d₂ (c₂ + d₁) := by
  simp only [shift, rename_comp]
  apply rename_ext
  intro n
  simp only [Function.comp_apply, shiftRen]
  by_cases h1 : n < c₁
  · have h2 : n < c₂ := by omega
    have h3 : n < c₂ + d₁ := by omega
    simp [h1, h2, h3]
  · by_cases h2 : n < c₂
    · have h3 : n + d₁ < c₂ + d₁ := by omega
      simp [h1, h2, h3]
    · have h3 : ¬ (n + d₂ < c₁) := by omega
      have h4 : ¬ (n + d₁ < c₂ + d₁) := by omega
      simp [h1, h2, h3, h4]
      omega

theorem shift_substBeta_ge (t s : Term) (d c j : Nat) (h : c ≤ j) :
    (t.substBeta j s).shift d c = (t.shift d c).substBeta (j + d) (s.shift d c) := by
  induction t generalizing s c j with
  | var n =>
    simp only [substBeta, shift, rename, shiftRen]
    by_cases hnj : n < j
    · by_cases hnc : n < c
      · have h1 : n < j + d := by omega
        simp [hnj, hnc, h1, rename, shiftRen]
      · have h1 : n + d < j + d := by omega
        simp [hnj, hnc, h1, rename, shiftRen]
    · by_cases hneq : n = j
      · subst hneq
        have hnc : ¬ (n < c) := by omega
        simp [hnc]
      · have hnc : ¬ (n < c) := by omega
        have hgt : j < n := by omega
        have hn1c : ¬ (n - 1 < c) := by omega
        have h1 : ¬ (n + d < j + d) := by omega
        simp [hnj, hneq, hnc, hn1c, h1, rename, shiftRen]
        omega
  | lam b ih =>
    simp only [substBeta, shift, rename]
    congr 1
    have hlift : liftRen (shiftRen d c) = shiftRen d (c + 1) := by
      funext k
      cases k with
      | zero => simp [liftRen, shiftRen]
      | succ m =>
        simp only [liftRen, shiftRen]
        by_cases hm : m < c
        · have hm' : m + 1 < c + 1 := by omega
          simp [hm, hm']
        · have hm' : ¬ (m + 1 < c + 1) := by omega
          simp [hm, hm']
          omega
    rw [hlift]
    have hih := ih (s.shift 1 0) (c + 1) (j + 1) (by omega)
    have hcomm := shift_shift_comm s 1 d 0 c (Nat.zero_le c)
    have hcomm' : (s.shift 1 0).shift d (c + 1) = (s.shift d c).shift 1 0 := hcomm.symm
    have hj : j + 1 + d = j + d + 1 := by omega
    rw [hcomm', hj] at hih
    simpa [shift] using hih
  | app f a ihf iha =>
    simp only [substBeta, shift, rename]
    congr 1
    · exact ihf s c j h
    · exact iha s c j h

theorem shift_substBeta_lt (t s : Term) (d c j : Nat) (h : j ≤ c) :
    (t.substBeta j s).shift d c = (t.shift d (c + 1)).substBeta j (s.shift d c) := by
  induction t generalizing s c j with
  | var n =>
    simp only [substBeta, shift, rename, shiftRen]
    by_cases hnj : n < j
    · have hnc : n < c := by omega
      have hnc1 : n < c + 1 := by omega
      simp [hnj, hnc, hnc1, rename, shiftRen]
    · by_cases hneq : n = j
      · subst hneq
        have hnc1 : n < c + 1 := by omega
        simp [hnc1]
      · by_cases hnc1 : n < c + 1
        · have hn1c : n - 1 < c := by omega
          simp [hnj, hneq, hnc1, hn1c, rename, shiftRen]
        · have hn1c : ¬ (n - 1 < c) := by omega
          have h1 : ¬ (n + d < j) := by omega
          have h2 : n + d ≠ j := by omega
          simp [hnj, hneq, hnc1, hn1c, h1, h2, rename, shiftRen]
          omega
  | lam b ih =>
    simp only [substBeta, shift, rename]
    congr 1
    have hlift : ∀ m, liftRen (shiftRen d m) = shiftRen d (m + 1) := by
      intro m
      funext k
      cases k with
      | zero => simp [liftRen, shiftRen]
      | succ r =>
        simp only [liftRen, shiftRen]
        by_cases hr : r < m
        · have hr' : r + 1 < m + 1 := by omega
          simp [hr, hr']
        · have hr' : ¬ (r + 1 < m + 1) := by omega
          simp [hr, hr']
          omega
    rw [hlift c, hlift (c + 1)]
    have hih := ih (s.shift 1 0) (c + 1) (j + 1) (by omega)
    have hcomm := shift_shift_comm s 1 d 0 c (Nat.zero_le c)
    have hcomm' : (s.shift 1 0).shift d (c + 1) = (s.shift d c).shift 1 0 := hcomm.symm
    rw [hcomm'] at hih
    simpa [shift] using hih
  | app f a ihf iha =>
    simp only [substBeta, shift, rename]
    congr 1
    · exact ihf s c j h
    · exact iha s c j h

theorem substBeta_shift_cancel (t s : Term) (j : Nat) :
    (t.shift 1 j).substBeta j s = t := by
  induction t generalizing s j with
  | var n =>
    simp only [shift, rename, shiftRen, substBeta]
    by_cases hnj : n < j
    · simp [hnj]
    · have h1 : ¬ (n + 1 < j) := by omega
      have h2 : n + 1 ≠ j := by omega
      simp [hnj, h1, h2]
  | lam b ih =>
    simp only [shift, rename, substBeta]
    congr 1
    have hlift : liftRen (shiftRen 1 j) = shiftRen 1 (j + 1) := by
      funext k
      cases k with
      | zero => simp [liftRen, shiftRen]
      | succ r =>
        simp only [liftRen, shiftRen]
        by_cases hr : r < j
        · have hr' : r + 1 < j + 1 := by omega
          simp [hr, hr']
        · have hr' : ¬ (r + 1 < j + 1) := by omega
          simp [hr, hr']
    rw [hlift]
    exact ih (s.shift 1 0) (j + 1)
  | app f a ihf iha =>
    simp only [shift, rename, substBeta]
    congr 1
    · exact ihf s j
    · exact iha s j

/-- Substitution composition lemma for de Bruijn `substBeta` (the key lemma for Takahashi!). -/
theorem substBeta_substBeta (t u v : Term) (i j : Nat) (h : i ≤ j) :
    (t.substBeta i u).substBeta j v =
      (t.substBeta (j + 1) (v.shift 1 i)).substBeta i (u.substBeta j v) := by
  induction t generalizing u v i j with
  | var n =>
    simp only [substBeta]
    by_cases hni : n < i
    · have hnj : n < j := by omega
      have hnj1 : n < j + 1 := by omega
      simp [hni, hnj, hnj1, substBeta]
    · by_cases hnei : n = i
      · subst hnei
        have hnj1 : n < j + 1 := by omega
        simp [hnj1, substBeta]
      · by_cases hnj1 : n < j + 1
        · have hn1j : n - 1 < j := by omega
          simp [hni, hnei, hnj1, hn1j, substBeta]
        · by_cases hnej1 : n = j + 1
          · subst hnej1
            have h1 : ¬ (j + 1 < i) := by omega
            have h2 : j + 1 ≠ i := by omega
            have h3 : ¬ (j < j) := Nat.lt_irrefl j
            simp [h1, h2, h3, substBeta, substBeta_shift_cancel]
          · have hn1j : ¬ (n - 1 < j) := by omega
            have hn1ej : n - 1 ≠ j := by omega
            have h1 : ¬ (n - 1 < i) := by omega
            have h2 : n - 1 ≠ i := by omega
            simp [hni, hnei, hnj1, hnej1, hn1j, hn1ej, h1, h2, substBeta]
  | lam b ih =>
    simp only [substBeta]
    congr 1
    have hih := ih (u.shift 1 0) (v.shift 1 0) (i + 1) (j + 1) (by omega)
    have hcomm := shift_shift_comm v 1 1 0 i (Nat.zero_le i)
    have hcomm' : (v.shift 1 0).shift 1 (i + 1) = (v.shift 1 i).shift 1 0 := by
      simpa using hcomm.symm
    have hsu := shift_substBeta_ge u v 1 0 j (Nat.zero_le j)
    have hsu' : (u.shift 1 0).substBeta (j + 1) (v.shift 1 0) = (u.substBeta j v).shift 1 0 := by
      simpa using hsu.symm
    rw [hcomm', hsu'] at hih
    exact hih
  | app f a ihf iha =>
    simp only [substBeta]
    congr 1
    · exact ihf u v i j h
    · exact iha u v i j h

end Term

/-! ### Parallel β-Reduction and Takahashi's Complete Development -/

/-- One step of parallel β-reduction (`t ⇒ t'`). -/
inductive ParStep : Term → Term → Prop where
  | var (n : Nat) : ParStep (.var n) (.var n)
  | lam {b b' : Term} : ParStep b b' → ParStep (.lam b) (.lam b')
  | app {f f' a a' : Term} : ParStep f f' → ParStep a a' → ParStep (.app f a) (.app f' a')
  | beta {b b' a a' : Term} :
      ParStep b b' → ParStep a a' → ParStep (.app (.lam b) a) (b'.substBeta 0 a')

/-- Multi-step parallel β-reduction (`t ⇒* t'`). -/
inductive ParSteps : Term → Term → Prop where
  | refl (t : Term) : ParSteps t t
  | step {t₁ t₂ t₃ : Term} : ParStep t₁ t₂ → ParSteps t₂ t₃ → ParSteps t₁ t₃

theorem ParStep.refl (t : Term) : ParStep t t := by
  induction t with
  | var n => exact .var n
  | lam _ ih => exact .lam ih
  | app _ _ ihf iha => exact .app ihf iha

theorem BetaStep.toParStep {t t' : Term} (h : BetaStep t t') : ParStep t t' := by
  induction h with
  | beta b a => exact .beta (ParStep.refl b) (ParStep.refl a)
  | lam _ ih => exact .lam ih
  | appL _ ih => exact .app ih (ParStep.refl _)
  | appR _ ih => exact .app (ParStep.refl _) ih

theorem ParStep.shift {t t' : Term} (h : ParStep t t') (d c : Nat) :
    ParStep (t.shift d c) (t'.shift d c) := by
  induction h generalizing c with
  | var n =>
    simp only [Term.shift, Term.rename]
    exact .var _
  | lam _ ih =>
    simp only [Term.shift, Term.rename]
    apply ParStep.lam
    have hlift : Term.liftRen (Term.shiftRen d c) = Term.shiftRen d (c + 1) := by
      funext k
      cases k with
      | zero => simp [Term.liftRen, Term.shiftRen]
      | succ r =>
        simp only [Term.liftRen, Term.shiftRen]
        by_cases hr : r < c
        · have hr' : r + 1 < c + 1 := by omega
          simp [hr, hr']
        · have hr' : ¬ (r + 1 < c + 1) := by omega
          simp [hr, hr']
          omega
    rw [hlift]
    exact ih (c + 1)
  | app _ _ ihf iha =>
    simp only [Term.shift, Term.rename]
    exact .app (ihf c) (iha c)
  | @beta b b' a a' _ _ ihb iha =>
    have hsb := Term.shift_substBeta_lt b' a' d c 0 (Nat.zero_le c)
    rw [hsb]
    simp only [Term.shift, Term.rename]
    have hlift : Term.liftRen (Term.shiftRen d c) = Term.shiftRen d (c + 1) := by
      funext k
      cases k with
      | zero => simp [Term.liftRen, Term.shiftRen]
      | succ r =>
        simp only [Term.liftRen, Term.shiftRen]
        by_cases hr : r < c
        · have hr' : r + 1 < c + 1 := by omega
          simp [hr, hr']
        · have hr' : ¬ (r + 1 < c + 1) := by omega
          simp [hr, hr']
          omega
    rw [hlift]
    exact .beta (ihb (c + 1)) (iha c)

theorem ParStep.substBeta {t t' s s' : Term} (ht : ParStep t t') (hs : ParStep s s') (j : Nat) :
    ParStep (t.substBeta j s) (t'.substBeta j s') := by
  induction ht generalizing s s' j with
  | var n =>
    simp only [Term.substBeta]
    by_cases hnj : n < j
    · simp [hnj]; exact .var n
    · by_cases hneq : n = j
      · simp [hneq]; exact hs
      · simp [hnj, hneq]; exact .var (n - 1)
  | lam _ ih =>
    simp only [Term.substBeta]
    exact .lam (ih (hs.shift 1 0) (j + 1))
  | app _ _ ihf iha =>
    simp only [Term.substBeta]
    exact .app (ihf hs j) (iha hs j)
  | @beta b b' a a' _ _ ihb iha =>
    simp only [Term.substBeta]
    have hcomp := Term.substBeta_substBeta b' a' s' 0 j (Nat.zero_le j)
    rw [hcomp]
    exact .beta (ihb (hs.shift 1 0) (j + 1)) (iha hs j)

/-- Takahashi's complete development: simultaneously contracts every β-redex in `t`. -/
def completeDev : Term → Term
  | .var n => .var n
  | .lam b => .lam (completeDev b)
  | .app (.lam b) a => (completeDev b).substBeta 0 (completeDev a)
  | .app f a => .app (completeDev f) (completeDev a)

/-- Takahashi's triangle property: `t ⇒ t' → t' ⇒ completeDev t`. -/
theorem ParStep.to_completeDev {t t' : Term} (h : ParStep t t') :
    ParStep t' (completeDev t) := by
  induction h with
  | var n => exact .var n
  | lam _ ih => exact .lam ih
  | @app f f' a a' hf ha ihf iha =>
    cases hf with
    | lam hb =>
      cases ihf with
      | lam ihb =>
        exact .beta ihb iha
    | var n => exact .app ihf iha
    | app _ _ => exact .app ihf iha
    | beta _ _ => exact .app ihf iha
  | beta _ _ ihb iha =>
    exact ihb.substBeta iha 0

/-- 1-step diamond property for parallel β-reduction. -/
theorem ParStep.diamond {t t₁ t₂ : Term} (h₁ : ParStep t t₁) (h₂ : ParStep t t₂) :
    ∃ t₃, ParStep t₁ t₃ ∧ ParStep t₂ t₃ :=
  ⟨completeDev t, h₁.to_completeDev, h₂.to_completeDev⟩

theorem ParSteps.trans {t₁ t₂ t₃ : Term} (h₁ : ParSteps t₁ t₂) (h₂ : ParSteps t₂ t₃) :
    ParSteps t₁ t₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

theorem ParSteps.strip {t t₁ t₂ : Term} (h₁ : ParStep t t₁) (h₂ : ParSteps t t₂) :
    ∃ t₃, ParSteps t₁ t₃ ∧ ParStep t₂ t₃ := by
  induction h₂ generalizing t₁ with
  | refl _ => exact ⟨t₁, .refl t₁, h₁⟩
  | step hs _ ih =>
    obtain ⟨u, hu₁, hu₂⟩ := h₁.diamond hs
    obtain ⟨t₃, h₃₁, h₃₂⟩ := ih hu₂
    exact ⟨t₃, .step hu₁ h₃₁, h₃₂⟩

theorem ParSteps.confluence {t t₁ t₂ : Term} (h₁ : ParSteps t t₁) (h₂ : ParSteps t t₂) :
    ∃ t₃, ParSteps t₁ t₃ ∧ ParSteps t₂ t₃ := by
  induction h₁ generalizing t₂ with
  | refl _ => exact ⟨t₂, h₂, .refl t₂⟩
  | step hs _ ih =>
    obtain ⟨u, hu₁, hu₂⟩ := h₂.strip hs
    obtain ⟨t₃, h₃₁, h₃₂⟩ := ih hu₁
    exact ⟨t₃, h₃₁, .step hu₂ h₃₂⟩

/-! ### Generic `StepsIn` lemmas -/

theorem StepsIn.trans {R : Term → Term → Prop} {L₁ L₂ : Nat} {t₁ t₂ t₃ : Term}
    (h₁ : StepsIn R L₁ t₁ t₂) (h₂ : StepsIn R L₂ t₂ t₃) :
    StepsIn R (L₁ + L₂) t₁ t₃ := by
  induction h₁ with
  | refl _ => simpa using h₂
  | @step L a b c hab _ ih =>
    have h := StepsIn.step hab (ih h₂)
    have heq : L + L₂ + 1 = L + 1 + L₂ := by omega
    rwa [heq] at h

/-- Transport a reduction sequence along a map that sends `R`-steps to `R'`-steps
(e.g. a congruence like `.lam`, or `id` with a sub-relation). -/
theorem StepsIn.map {R R' : Term → Term → Prop} (f : Term → Term)
    (hf : ∀ {a b}, R a b → R' (f a) (f b)) {L : Nat} {t t' : Term}
    (h : StepsIn R L t t') : StepsIn R' L (f t) (f t') := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (hf hs) ih

/-! ### Bridging `StepsIn BetaStep` and `ParSteps` → Uniqueness of Normal Forms -/

theorem StepsIn.toParSteps {L : Nat} {t t' : Term} (h : StepsIn BetaStep L t t') :
    ParSteps t t' := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step hs.toParStep ih

theorem ParStep.toStepsIn {t t' : Term} (h : ParStep t t') :
    ∃ L, StepsIn BetaStep L t t' := by
  induction h with
  | var n => exact ⟨0, .refl _⟩
  | lam _ ih =>
    obtain ⟨L, hL⟩ := ih
    exact ⟨L, hL.map .lam .lam⟩
  | @app f f' a a' _ _ ihf iha =>
    obtain ⟨Lf, hf⟩ := ihf
    obtain ⟨La, ha⟩ := iha
    exact ⟨Lf + La, (hf.map (.app · a) .appL).trans (ha.map (.app f' ·) .appR)⟩
  | @beta b b' a a' _ _ ihb iha =>
    obtain ⟨Lb, hb⟩ := ihb
    obtain ⟨La, ha⟩ := iha
    have hb' := (hb.map Term.lam BetaStep.lam).map (.app · a) BetaStep.appL
    have ha' := ha.map (.app (.lam b') ·) BetaStep.appR
    exact ⟨Lb + La + 1, (hb'.trans ha').trans (.step (.beta b' a') (.refl _))⟩

theorem ParSteps.toStepsIn {t t' : Term} (h : ParSteps t t') :
    ∃ L, StepsIn BetaStep L t t' := by
  induction h with
  | refl _ => exact ⟨0, .refl _⟩
  | step hs _ ih =>
    obtain ⟨L₁, h₁⟩ := hs.toStepsIn
    obtain ⟨L₂, h₂⟩ := ih
    exact ⟨L₁ + L₂, h₁.trans h₂⟩

/-- Full β-reduction is confluent (Church–Rosser). -/
theorem StepsIn.confluence {L₁ L₂ : Nat} {t t₁ t₂ : Term}
    (h₁ : StepsIn BetaStep L₁ t t₁) (h₂ : StepsIn BetaStep L₂ t t₂) :
    ∃ (t₃ : Term) (M₁ M₂ : Nat), StepsIn BetaStep M₁ t₁ t₃ ∧ StepsIn BetaStep M₂ t₂ t₃ := by
  obtain ⟨t₃, hp₁, hp₂⟩ := h₁.toParSteps.confluence h₂.toParSteps
  obtain ⟨M₁, hb₁⟩ := hp₁.toStepsIn
  obtain ⟨M₂, hb₂⟩ := hp₂.toStepsIn
  exact ⟨t₃, M₁, M₂, hb₁, hb₂⟩

theorem StepsIn.eq_of_isNormal {L : Nat} {t t' : Term}
    (h : StepsIn BetaStep L t t') (hn : IsNormal t) : t = t' := by
  cases h with
  | refl _ => rfl
  | step hs _ => exact absurd hs (hn _)

/-- Uniqueness of full β-normal forms. -/
theorem normalForm_unique {L₁ L₂ : Nat} {t nf₁ nf₂ : Term}
    (h₁ : NormalizesIn BetaStep L₁ t nf₁) (h₂ : NormalizesIn BetaStep L₂ t nf₂) :
    nf₁ = nf₂ := by
  obtain ⟨t₃, M₁, M₂, hb₁, hb₂⟩ := h₁.1.confluence h₂.1
  have e₁ := hb₁.eq_of_isNormal h₁.2
  have e₂ := hb₂.eq_of_isNormal h₂.2
  rw [e₁, ← e₂]

end LambdaEval
