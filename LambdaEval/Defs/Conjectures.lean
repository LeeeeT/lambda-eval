import LambdaEval.Defs.Bounds
import LambdaEval.Defs.Fragments

namespace LambdaEval

def LambdaEval_BetaPolySNClosed : Prop :=
  ∃ p, LambdaEvalWithin (Bound.fragment IsSNClosed ⊓ Bound.poly (Metric.reductionCost BetaStep) p)

def LambdaEval_BetaPolySTLC : Prop :=
  ∃ p, LambdaEvalWithin (Bound.fragment IsSTLCTypable ⊓ Bound.poly (Metric.reductionCost BetaStep) p)

def LambdaEval_BetaPolyEAL : Prop :=
  ∃ p, LambdaEvalWithin (Bound.fragment (IsEALTypable ⊤) ⊓ Bound.poly (Metric.reductionCost BetaStep) p)

def LambdaEval_BetaPolyEAL1 : Prop :=
  ∃ p, LambdaEvalWithin (Bound.fragment (IsEALTypable 1) ⊓ Bound.poly (Metric.reductionCost BetaStep) p)

def LambdaEval_LOPoly : Prop :=
  ∃ p, LambdaEvalWithin (Bound.poly (Metric.reductionCost LOStep) p)

end LambdaEval
