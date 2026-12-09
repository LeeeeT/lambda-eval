import LambdaEval.Proofs.Hierarchy
import LambdaEval.Proofs.Confluence

/-!
# Cost models

`Metric.reductionCost R` is monotone in `R`: if every `R₁`-step is an `R₂`-step, then every
`R₁`-reduction is an `R₂`-reduction of the same length. In particular, on closed strongly
normalizing terms, the full-β conjecture (cost = shortest path) implies the
leftmost-outermost one.
-/

namespace LambdaEval

theorem LOStep.toBetaStep {t t' : Term} (h : LOStep t t') : BetaStep t t' := by
  induction h with
  | beta body arg => exact .beta body arg
  | lam _ ih => exact .lam ih
  | appL _ _ ih => exact .appL ih
  | appR _ _ _ ih => exact .appR ih

theorem NormalizesIn.map {R R' : Term → Term → Prop} (hR : ∀ {a b}, R a b → R' a b)
    {L : Nat} {t nf : Term} (h : NormalizesIn R L t nf) : NormalizesIn R' L t nf :=
  ⟨h.1.map id hR, h.2⟩

theorem Metric.reductionCost_mono {R₁ R₂ : Term → Term → Prop} (hR : ∀ {a b}, R₁ a b → R₂ a b) :
    Metric.reductionCost R₁ ≤ Metric.reductionCost R₂ :=
  fun _ _ _ ⟨L, hN, hx⟩ => ⟨L, hN.map hR, hx⟩

theorem Bound.poly_mono {m₁ m₂ : Metric} (h : m₁ ≤ m₂) (p : Polynomial ℕ) :
    Bound.poly m₁ p ≤ Bound.poly m₂ p :=
  fun t nf _ ⟨x, hx, hn⟩ => ⟨x, h t nf x hx, hn⟩

/-! ### Full β on SN terms vs. leftmost-outermost on all terms

Both imply leftmost-outermost on closed strongly normalizing terms:

```
LambdaEval_BetaPolySNClosed  (β, IsSNClosed)        LambdaEval_LOPoly  (LO, all terms)
                  ╲                        ╱
  ∃ p, LambdaEvalWithin (Bound.fragment IsSNClosed ⊓ Bound.poly (Metric.reductionCost LOStep) p)
```
-/

/-- Full β on SN terms (cost = shortest path) implies leftmost-outermost on SN terms. -/
theorem lambdaEval_BetaPolySNClosed_imp_LOPolySNClosed :
    LambdaEval_BetaPolySNClosed →
      ∃ p, LambdaEvalWithin (Bound.fragment IsSNClosed ⊓ Bound.poly (Metric.reductionCost LOStep) p) :=
  fun ⟨p, h⟩ =>
    ⟨p, lambdaEvalWithin_mono
      (inf_le_inf_left _ (Bound.poly_mono (Metric.reductionCost_mono LOStep.toBetaStep) p)) h⟩

/-- Leftmost-outermost on all terms implies leftmost-outermost on SN terms. -/
theorem lambdaEval_LOPoly_imp_LOPolySNClosed :
    LambdaEval_LOPoly →
      ∃ p, LambdaEvalWithin (Bound.fragment IsSNClosed ⊓ Bound.poly (Metric.reductionCost LOStep) p) :=
  fun ⟨p, h⟩ => ⟨p, lambdaEvalWithin_mono inf_le_right h⟩

end LambdaEval
