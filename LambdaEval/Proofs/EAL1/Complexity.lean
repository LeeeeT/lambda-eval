import LambdaEval.Proofs.EAL1.FindRedexBound

/-!
# Polynomial-Time Needed Reduction & Readback Complexity on `EAL₁`

Proves the complete Milestone M4 theorem (`evalTerm_eal1_poly` and `eal1_needed_trace`):
for every closed `EAL₁`-typable λ-term `t` normalizing in `L` β-steps to normal form `nf`
(`NormalizesIn BetaStep L t nf`), with `K := 2 * t.size + 1` and `M := L + nf.size`:

1. **`eal1_needed_trace`:** `Net.termToNet t` executes a needed-reduction trace `NeededTrace`
   to a needed-normal net `g_f` with:
   - total steps `n ≤ L + 2 * (L + 1) * K * M + K`,
   - every intermediate net having `g.size ≤ K + 4 * (L + 1) * K * M`,
   - every `findRedex` walk having depth `≤ (2 * K + 1) * M`,
   - final readback `g_f.readback rbFuel = some nf` for every `rbFuel ≥ (2 * K + 1) * nf.size`.
2. **`evalTerm_eal1_poly`:** `Net.evalTerm t steps walkFuel rbFuel = some nf` for all
   sufficiently large polynomial budgets (and in particular explicit polynomial functions of
   `t.size + L + nf.size`).
-/

namespace LambdaEval
namespace EAL1

open Net

/-! ## Section 1: Needed-Reduction Execution Trace (`NeededTrace`) -/

/-- Exact needed-reduction execution trace from `g` to needed-normal net `g_f`:
- `steps` total active-pair contractions,
- every net visited (including `g` and `g_f`) has `size ≤ maxSize`,
- every needed-redex walk along the trace has `FindRedexDepth ≤ maxWalk`. -/
inductive NeededTrace : Net → Nat → Nat → Nat → Net → Prop where
  | done {g maxSize maxWalk d} :
      g.size ≤ maxSize →
      d ≤ maxWalk →
      FindRedexDepth g d [] (g.get ⟨0, .prin⟩) [] none →
      NeededTrace g 0 maxSize maxWalk g
  | step {g g₁ g_f n maxSize maxWalk d u v} :
      g.size ≤ maxSize →
      d ≤ maxWalk →
      FindRedexDepth g d [] (g.get ⟨0, .prin⟩) [] (some (u, v)) →
      g.stepPair u v = some g₁ →
      NeededTrace g₁ n maxSize maxWalk g_f →
      NeededTrace g (n + 1) maxSize maxWalk g_f

theorem NeededTrace.final_normal {g g_f : Net} {n maxSize maxWalk : Nat}
    (ht : NeededTrace g n maxSize maxWalk g_f) :
    FindRedexRel g_f [] (g_f.get ⟨0, .prin⟩) [] none := by
  induction ht with
  | done _ _ hfd => exact hfd.to_rel
  | step _ _ _ _ _ ih => exact ih

theorem NeededTrace.final_size_le {g g_f : Net} {n maxSize maxWalk : Nat}
    (ht : NeededTrace g n maxSize maxWalk g_f) :
    g_f.size ≤ maxSize := by
  induction ht with
  | done hsz _ _ => exact hsz
  | step _ _ _ _ _ ih => exact ih

theorem NeededTrace.reduceNeeded_eq {g g_f : Net} {n maxSize maxWalk : Nat}
    (ht : NeededTrace g n maxSize maxWalk g_f) :
    ∀ {budget walkFuel : Nat}, n ≤ budget → maxWalk ≤ walkFuel →
      Net.reduceNeeded g budget walkFuel = g_f := by
  induction ht with
  | done _ hd hfd =>
    intro budget walkFuel _ hw
    cases budget with
    | zero => rfl
    | succ b =>
      unfold Net.reduceNeeded Net.findRedex
      rw [hfd.to_findRedexAux walkFuel (Nat.le_trans hd hw)]
  | step _ hd hfd hstep _ ih =>
    intro budget walkFuel hb hw
    obtain ⟨b, rfl⟩ : ∃ b, budget = b + 1 := ⟨budget - 1, by omega⟩
    unfold Net.reduceNeeded Net.findRedex
    rw [hfd.to_findRedexAux walkFuel (Nat.le_trans hd hw)]
    dsimp only
    rw [hstep]
    exact ih (by omega) hw

/-! ## Section 2: Helper Lemmas -/

theorem LTerm.LNeededSteps.snoc {B : Nat} {ls : List Label} {u₀ u : LTerm} {α : Label}
    (h : LTerm.LNeededSteps B ls u₀ u) (hα : u.headRedexLabel = some α) :
    LTerm.LNeededSteps (B + 1) (ls ++ [α]) u₀ (LTerm.lFullStep α u) := by
  induction h with
  | zero _ => exact .step hα (.zero _)
  | step hβ _ ih => exact .step hβ (ih hα)

private theorem isActivePair_symm {g : Net} {u v : NodeId}
    (hact : g.isActivePair u v = true) : g.isActivePair v u = true := by
  unfold Net.isActivePair at hact ⊢
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hact ⊢
  refine ⟨⟨⟨hact.1.1.1.symm, hact.1.2⟩, hact.1.1.2⟩, ?_⟩
  have hsome := hact.2
  unfold Net.stepPair at hsome ⊢
  cases h1 : g.kindOf u <;> cases h2 : g.kindOf v <;> simp [h1, h2] at hsome ⊢

private theorem isActivePair_ne_pr {g : Net} {u v : NodeId}
    (hact : g.isActivePair u v = true) :
    u ≠ v ∧ g.get ⟨u, .prin⟩ = ⟨v, .prin⟩ ∧ g.get ⟨v, .prin⟩ = ⟨u, .prin⟩ := by
  unfold Net.isActivePair at hact
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hact
  exact ⟨hact.1.1.1, hact.1.1.2, hact.1.2⟩

/-! ## Section 3: Amortized Potential & Main Induction -/

/-- Amortized step potential bounding the total remaining needed-reduction steps from a state
with `rem` remaining `@-λ` steps, LO fan-depth sum `Ψ`, and `lc` live nodes. -/
def stepPot (K M rem Ψ lc : Nat) : Nat :=
  rem + 2 * (rem * (K * M) + Ψ) + lc / 2

/-- Main amortized induction on `fuel ≥ stepPot K M (L - B) Ψ (liveCount g)`.
Every reachable `EAL1State` along the needed reduction from `termToNet t` terminates in
`n ≤ fuel` steps, keeping every net size `≤ g.size + 4 * ((L - B) * (K * M) + Ψ)`,
every walk depth `≤ (2 * K + 1) * M`, and yielding a final needed-normal net `g_f` whose
`readback rbFuel` equals `some nf` for all `rbFuel ≥ (2 * K + 1) * nf.size`. -/
private theorem eal1_trace_aux {L K : Nat} {t nf : Term}
    (hnorm : NormalizesIn BetaStep L t nf) :
    ∀ (fuel : Nat) {g : Net} {d dp : NodeId → Bool} {ty : Endpoint → PortType}
      {color : NodeId → Nat} {wlab : Endpoint → Label}
      {u : LTerm} {Done ls : List Label} {B Ψ maxSize : Nat},
      EAL1State g K d dp ty color wlab u Done →
      LTerm.LNeededSteps B ls (LTerm.freshLabel t) u →
      LoFanSum g color (g.get ⟨0, .prin⟩) [] u Ψ →
      stepPot K (L + nf.size) (L - B) Ψ (liveCount g) ≤ fuel →
      g.size + 4 * ((L - B) * (K * (L + nf.size)) + Ψ) ≤ maxSize →
      ∃ n g_f,
        n ≤ fuel ∧
        NeededTrace g n maxSize ((2 * K + 1) * (L + nf.size)) g_f ∧
        ∀ rbFuel, (2 * K + 1) * nf.size ≤ rbFuel → g_f.readback rbFuel = some nf := by
  intro fuel
  induction fuel with
  | zero =>
    intro g d dp ty color wlab u Done ls B Ψ maxSize hs hLSteps hsum hpot hsz
    obtain ⟨hBle, F, nfL, hFlen, hpar, hnf_erase, hnf_norm, hwl_ls, hu_nf⟩ :=
      LTerm.lfull_needed_count_le hnorm hLSteps
    have hlo : u.loSize ≤ L + nf.size := by
      have h1 := LTerm.loSize_le_of_lparSteps' hnf_norm hwl_ls hpar
      rw [hnf_erase] at h1; omega
    obtain ⟨depth, res, hfd, hdep, hcls⟩ := hs.findRedex_exists
    have hdepM : depth ≤ (2 * K + 1) * (L + nf.size) :=
      Nat.le_trans hdep (Nat.mul_le_mul_left (2 * K + 1) hlo)
    cases res with
    | none =>
      have hu_eq : u.erase = nf := hu_nf hcls
      refine ⟨0, g, Nat.le_refl 0, .done (by omega) hdepM hfd, fun rbFuel hrb => ?_⟩
      rw [← hu_eq]
      exact hs.readback.to_readback_of_normal hs.wf hs.color_lt hfd.to_rel (by rw [hu_eq]; exact hrb)
    | some p =>
      rcases p with ⟨uN, vN⟩
      exfalso
      rcases isActivePair_ne_pr hcls.1 with ⟨hne, hpr, _⟩
      -- Any active pair forces `liveCount g ≥ 2` (so `liveCount g / 2 ≥ 1`), contradicting `stepPot ≤ 0`!
      rcases hcls.2 with ⟨hu, hv, _, _⟩ | ⟨hu, hv, _, hon⟩ | ⟨hu, _, hv, hon⟩ | ⟨hu, _, hv, _⟩
      · have hlc := (liveCount_stepAppLam hs.wf hne hu hv hpr).1
        simp only [stepPot] at hpot; omega
      · have ⟨Ψ', _, hlt⟩ := hsum.stepFanApp_lt hs (isActivePair_symm hcls.1) hv hu hon
        simp only [stepPot] at hpot; omega
      · have ⟨Ψ', _, hlt⟩ := hsum.stepFanLam_lt hs hcls.1 hu hv hon
        simp only [stepPot] at hpot; omega
      · have hlc := (liveCount_stepFanFan hs.wf hne hu hv hpr).1
        simp only [stepPot] at hpot; omega
  | succ k ih =>
    intro g d dp ty color wlab u Done ls B Ψ maxSize hs hLSteps hsum hpot hsz
    obtain ⟨hBle, F, nfL, hFlen, hpar, hnf_erase, hnf_norm, hwl_ls, hu_nf⟩ :=
      LTerm.lfull_needed_count_le hnorm hLSteps
    have hlo : u.loSize ≤ L + nf.size := by
      have h1 := LTerm.loSize_le_of_lparSteps' hnf_norm hwl_ls hpar
      rw [hnf_erase] at h1; omega
    obtain ⟨depth, res, hfd, hdep, hcls⟩ := hs.findRedex_exists
    have hdepM : depth ≤ (2 * K + 1) * (L + nf.size) :=
      Nat.le_trans hdep (Nat.mul_le_mul_left (2 * K + 1) hlo)
    cases res with
    | none =>
      have hu_eq : u.erase = nf := hu_nf hcls
      refine ⟨0, g, Nat.zero_le _, .done (by omega) hdepM hfd, fun rbFuel hrb => ?_⟩
      rw [← hu_eq]
      exact hs.readback.to_readback_of_normal hs.wf hs.color_lt hfd.to_rel (by rw [hu_eq]; exact hrb)
    | some p =>
      rcases p with ⟨uN, vN⟩
      obtain ⟨hne, hpr, hpr_sym⟩ := isActivePair_ne_pr hcls.1
      rcases hcls.2 with ⟨hu, hv, hhr, hReach⟩ | ⟨hu, hv, hdv, hon⟩ | ⟨hu, hdu, hv, hon⟩ | ⟨hu, hdu, hv, hdv⟩
      · -- Case 1: `@-λ` (`stepAppLam uN vN`)
        have hstep : g.stepPair uN vN = some (g.stepAppLam uN vN) := by
          unfold Net.stepPair; rw [hu, hv]
        have hs' := hs.stepAppLam hu hv hne hpr hReach
        have hLSteps' := hLSteps.snoc hhr
        obtain ⟨hBle', F', nfL', hFlen', hpar', hnf_erase', hnf_norm', hwl_ls', _⟩ :=
          LTerm.lfull_needed_count_le hnorm hLSteps'
        have hlo' : (LTerm.lFullStep (wlab ⟨uN, .prin⟩) u).loSize ≤ L + nf.size := by
          have h1 := LTerm.loSize_le_of_lparSteps' hnf_norm' hwl_ls' hpar'
          rw [hnf_erase'] at h1; omega
        obtain ⟨Ψ', hsum', hΨ'_le⟩ := hs'.exists_loFanSum
        have hΨ'_M : Ψ' ≤ K * (L + nf.size) :=
          Nat.le_trans hΨ'_le (Nat.mul_le_mul_left K hlo')
        have ⟨hlc, hsz_eq⟩ := liveCount_stepAppLam hs.wf hne hu hv hpr
        have hrem_eq : L - B = (L - (B + 1)) + 1 := by omega
        have hcomm_le : (L - (B + 1)) * (K * (L + nf.size)) + Ψ' ≤
            (L - B) * (K * (L + nf.size)) + Ψ := by
          rw [hrem_eq, Nat.add_mul, Nat.one_mul]; omega
        have hpot' : stepPot K (L + nf.size) (L - (B + 1)) Ψ' (liveCount (g.stepAppLam uN vN)) ≤ k := by
          simp only [stepPot] at hpot ⊢; omega
        have hsz' : (g.stepAppLam uN vN).size + 4 * ((L - (B + 1)) * (K * (L + nf.size)) + Ψ') ≤ maxSize := by
          rw [hsz_eq]; omega
        obtain ⟨n', g_f, hn', htr', hrb'⟩ := ih hs' hLSteps' hsum' hpot' hsz'
        exact ⟨n' + 1, g_f, by omega, .step (by omega) hdepM hfd hstep htr', hrb'⟩
      · -- Case 2: `@-Δ-` (`stepFanApp vN uN`, note swapped order in `stepPair`!)
        have hstep : g.stepPair uN vN = some (g.stepFanApp vN uN) := by
          unfold Net.stepPair; rw [hu, hv]
        have hact_s := isActivePair_symm hcls.1
        obtain ⟨ty', hs'⟩ := hs.stepFanApp hact_s hv hu
        obtain ⟨Ψ', hsum', hΨ'_lt⟩ := hsum.stepFanApp_lt hs hact_s hv hu hon
        have ⟨hlc, hsz_eq⟩ := liveCount_stepFanApp hs.wf hne.symm hv hu hpr_sym
        have hpot' : stepPot K (L + nf.size) (L - B) Ψ' (liveCount (g.stepFanApp vN uN)) ≤ k := by
          simp only [stepPot] at hpot ⊢; omega
        have hsz' : (g.stepFanApp vN uN).size + 4 * ((L - B) * (K * (L + nf.size)) + Ψ') ≤ maxSize := by
          rw [hsz_eq]; omega
        obtain ⟨n', g_f, hn', htr', hrb'⟩ := ih hs' hLSteps hsum' hpot' hsz'
        exact ⟨n' + 1, g_f, by omega, .step (by omega) hdepM hfd hstep htr', hrb'⟩
      · -- Case 3: `Δ+-λ` (`stepFanLam uN vN`)
        have hstep : g.stepPair uN vN = some (g.stepFanLam uN vN) := by
          unfold Net.stepPair; rw [hu, hv]
        obtain ⟨ty', hs'⟩ := hs.stepFanLam hcls.1 hu hv
        obtain ⟨Ψ', hsum', hΨ'_lt⟩ := hsum.stepFanLam_lt hs hcls.1 hu hv hon
        have ⟨hlc, hsz_eq⟩ := liveCount_stepFanLam hs.wf hne hu hv hpr
        have hpot' : stepPot K (L + nf.size) (L - B) Ψ' (liveCount (g.stepFanLam uN vN)) ≤ k := by
          simp only [stepPot] at hpot ⊢; omega
        have hsz' : (g.stepFanLam uN vN).size + 4 * ((L - B) * (K * (L + nf.size)) + Ψ') ≤ maxSize := by
          rw [hsz_eq]; omega
        obtain ⟨n', g_f, hn', htr', hrb'⟩ := ih hs' hLSteps hsum' hpot' hsz'
        exact ⟨n' + 1, g_f, by omega, .step (by omega) hdepM hfd hstep htr', hrb'⟩
      · -- Case 4: `Δ+-Δ-` (`stepFanFan uN vN`)
        have hstep : g.stepPair uN vN = some (g.stepFanFan uN vN) := by
          unfold Net.stepPair; rw [hu, hv]
        have hs' := hs.stepFanFan hcls.1 hu hv hdu
        have hsum' := hsum.stepFanFan hs.wf hs.pol hu hv hdu hdv hne hpr
        have ⟨hlc, hsz_eq⟩ := liveCount_stepFanFan hs.wf hne hu hv hpr
        have hpot' : stepPot K (L + nf.size) (L - B) Ψ (liveCount (g.stepFanFan uN vN)) ≤ k := by
          simp only [stepPot] at hpot ⊢; omega
        have hsz' : (g.stepFanFan uN vN).size + 4 * ((L - B) * (K * (L + nf.size)) + Ψ) ≤ maxSize := by
          rw [hsz_eq]; omega
        obtain ⟨n', g_f, hn', htr', hrb'⟩ := ih hs' hLSteps hsum' hpot' hsz'
        exact ⟨n' + 1, g_f, by omega, .step (by omega) hdepM hfd hstep htr', hrb'⟩

/-! ## Section 4: Explicit Polynomial Bounds for `EAL₁` Needed Evaluation -/

/-- Explicit step bound (cubic in `t.size + L + nf.size`). -/
def eal1StepBound (tSize L nfSize : Nat) : Nat :=
  let K := 2 * tSize + 1
  let M := L + nfSize
  L + 2 * (L + 1) * K * M + K

/-- Explicit max net-size bound along needed reduction (cubic in `t.size + L + nf.size`). -/
def eal1SizeBound (tSize L nfSize : Nat) : Nat :=
  let K := 2 * tSize + 1
  let M := L + nfSize
  K + 4 * (L + 1) * K * M

/-- Explicit `findRedex` walk-depth bound (quadratic in `t.size + L + nf.size`). -/
def eal1WalkBound (tSize L nfSize : Nat) : Nat :=
  let K := 2 * tSize + 1
  let M := L + nfSize
  (2 * K + 1) * M

/-- Explicit `readback` fuel bound (quadratic in `t.size + nf.size`). -/
def eal1ReadbackBound (tSize nfSize : Nat) : Nat :=
  let K := 2 * tSize + 1
  (2 * K + 1) * nfSize

/-- **Main M4 Theorem (`eal1_needed_trace`):**
For every `EAL₁`-typable λ-term `t` normalizing in `L` β-steps to `nf`, needed interaction-net
reduction from `Net.termToNet t` reaches a needed-normal net `g_f` in `n ≤ eal1StepBound`
steps, with every intermediate net of size `≤ eal1SizeBound`, every redex search of depth
`≤ eal1WalkBound`, and final `readback rbFuel = some nf` for all `rbFuel ≥ eal1ReadbackBound`. -/
theorem eal1_needed_trace {L : Nat} {t nf : Term}
    (heal : IsAffineBoxTypable t) (hnorm : NormalizesIn BetaStep L t nf) :
    ∃ n g_f,
      n ≤ eal1StepBound t.size L nf.size ∧
      NeededTrace (Net.termToNet t) n
        (eal1SizeBound t.size L nf.size)
        (eal1WalkBound t.size L nf.size) g_f ∧
      ∀ rbFuel, eal1ReadbackBound t.size nf.size ≤ rbFuel → g_f.readback rbFuel = some nf := by
  obtain ⟨A, hA⟩ := heal
  obtain ⟨K, d, dp, ty, color, wlab, hK_le, hs⟩ := termToNet_eal1_state hA
  set K₀ := 2 * t.size + 1
  set M := L + nf.size
  obtain ⟨_, F, nfL, hFlen, hpar, hnf_erase, hnf_norm, hwl_ls, _⟩ :=
    LTerm.lfull_needed_count_le hnorm (LTerm.LNeededSteps.zero (LTerm.freshLabel t))
  have hlo : (LTerm.freshLabel t).loSize ≤ M := by
    have h1 := LTerm.loSize_le_of_lparSteps' hnf_norm hwl_ls hpar
    rw [hnf_erase] at h1; omega
  obtain ⟨Ψ₀, hsum₀, hΨ₀_le⟩ := hs.exists_loFanSum
  have hΨ₀_M : Ψ₀ ≤ K * M := Nat.le_trans hΨ₀_le (Nat.mul_le_mul_left K hlo)
  have hKM_le : K * M ≤ K₀ * M := Nat.mul_le_mul_right M hK_le
  have hcomm_le : L * (K * M) + Ψ₀ ≤ (L + 1) * K₀ * M := by
    have h1 : L * (K * M) + K * M = (L + 1) * (K * M) := by rw [Nat.add_mul, Nat.one_mul]
    have h2 : (L + 1) * (K * M) ≤ (L + 1) * (K₀ * M) := Nat.mul_le_mul_left (L + 1) hKM_le
    rw [Nat.mul_assoc]
    omega
  have hsz₀ : (Net.termToNet t).size ≤ K₀ := termToNet_size_le t
  have hlc₀ : liveCount (Net.termToNet t) ≤ K₀ :=
    Nat.le_trans (liveCount_le_size _) hsz₀
  have hpot : stepPot K M (L - 0) Ψ₀ (liveCount (Net.termToNet t)) ≤ eal1StepBound t.size L nf.size := by
    simp only [stepPot, eal1StepBound, Nat.sub_zero]
    have hmul : 2 * (L * (K * M) + Ψ₀) ≤ 2 * (L + 1) * K₀ * M := by
      calc 2 * (L * (K * M) + Ψ₀)
          ≤ 2 * ((L + 1) * K₀ * M) := Nat.mul_le_mul_left 2 hcomm_le
        _ = 2 * (L + 1) * K₀ * M := by simp only [Nat.mul_assoc]
    dsimp only [K₀, M] at hmul hlc₀ ⊢
    omega
  have hsz_bound : (Net.termToNet t).size + 4 * ((L - 0) * (K * M) + Ψ₀) ≤ eal1SizeBound t.size L nf.size := by
    simp only [eal1SizeBound, Nat.sub_zero]
    have hmul : 4 * (L * (K * M) + Ψ₀) ≤ 4 * (L + 1) * K₀ * M := by
      calc 4 * (L * (K * M) + Ψ₀)
          ≤ 4 * ((L + 1) * K₀ * M) := Nat.mul_le_mul_left 4 hcomm_le
        _ = 4 * (L + 1) * K₀ * M := by simp only [Nat.mul_assoc]
    dsimp only [K₀, M] at hmul hsz₀ ⊢
    omega
  obtain ⟨n, g_f, hn, htr, hrb⟩ :=
    eal1_trace_aux hnorm (eal1StepBound t.size L nf.size) hs
      (LTerm.LNeededSteps.zero (LTerm.freshLabel t)) hsum₀ hpot hsz_bound
  have hwalk_le : (2 * K + 1) * M ≤ eal1WalkBound t.size L nf.size := by
    simp only [eal1WalkBound]
    exact Nat.mul_le_mul_right M (by omega)
  have hrb_le : (2 * K + 1) * nf.size ≤ eal1ReadbackBound t.size nf.size := by
    simp only [eal1ReadbackBound]
    exact Nat.mul_le_mul_right nf.size (by omega)
  have htr_mono : ∀ {g m s w₁ w₂ g'}, w₁ ≤ w₂ → NeededTrace g m s w₁ g' → NeededTrace g m s w₂ g' := by
    intro g m s w₁ w₂ g' hw ht
    induction ht with
    | done h1 h2 h3 => exact .done h1 (Nat.le_trans h2 hw) h3
    | step h1 h2 h3 h4 _ ih => exact .step h1 (Nat.le_trans h2 hw) h3 h4 (ih hw)
  exact ⟨n, g_f, hn, htr_mono hwalk_le htr, fun rbFuel hr => hrb rbFuel (Nat.le_trans hrb_le hr)⟩

/-- **End-to-End Fuel-Bounded Evaluator Theorem (`evalTerm_eal1_poly`):**
For every `EAL₁`-typable term `t` normalizing in `L` β-steps to `nf`,
`Net.evalTerm t steps walkFuel rbFuel = some nf` whenever the fuels meet the explicit
polynomial bounds. -/
theorem evalTerm_eal1_poly {L : Nat} {t nf : Term}
    (heal : IsAffineBoxTypable t) (hnorm : NormalizesIn BetaStep L t nf)
    {steps walkFuel rbFuel : Nat}
    (hsteps : eal1StepBound t.size L nf.size ≤ steps)
    (hwalk : eal1WalkBound t.size L nf.size ≤ walkFuel)
    (hrb : eal1ReadbackBound t.size nf.size ≤ rbFuel) :
    Net.evalTerm t steps walkFuel rbFuel = some nf := by
  obtain ⟨n, g_f, hn, htr, hread⟩ := eal1_needed_trace heal hnorm
  unfold Net.evalTerm; dsimp only
  rw [htr.reduceNeeded_eq (Nat.le_trans hn hsteps) hwalk]
  exact hread rbFuel hrb

end EAL1
end LambdaEval
