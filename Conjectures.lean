import LambdaEval.Defs

/-!
# Target Conjectures

Open target statements for polynomial-time full β-normalization in `O(poly(|t| + L + |nf|))`
across three strongly normalizing fragments:

  Full LC (SN)  ──▶  STLC  ──▶  EAL (propositional)

This file is intentionally **not** imported by `LambdaEval` or any proof module, so proof
files stay 100% `sorry`-free. Check this file directly with `lake build Conjectures`.
-/

namespace LambdaEval.Conjectures

/-- Full (strongly normalizing, closed) λ-calculus: positive and negative targets. -/
theorem fullLC_pos : PolyTimeLambdaEval := by sorry
theorem fullLC_neg : ¬ PolyTimeLambdaEval := by sorry

/-- Simply typed λ-calculus (STLC): positive and negative targets. -/
theorem stlc_pos : PolyTimeLambdaEval_STLC := by sorry
theorem stlc_neg : ¬ PolyTimeLambdaEval_STLC := by sorry

/-- Propositional Elementary Affine Logic (EAL-typable terms): positive and negative targets. -/
theorem eal_pos : PolyTimeLambdaEval_EAL := by sorry
theorem eal_neg : ¬ PolyTimeLambdaEval_EAL := by sorry

end LambdaEval.Conjectures
