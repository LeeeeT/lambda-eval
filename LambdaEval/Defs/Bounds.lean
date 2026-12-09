import LambdaEval.Defs.Syntax
import LambdaEval.Defs.Reduction
import LambdaEval.Defs.TM

namespace LambdaEval

abbrev Metric := Term → Term → ℕ → Prop

def Metric.reductionCost (R : Term → Term → Prop) : Metric :=
  fun t nf x => ∃ L, NormalizesIn R L t nf ∧ x = t.encode.length + L + nf.encode.length

abbrev Bound := Term → Term → ℕ → Prop

def Bound.fragment (S : Term → Prop) : Bound :=
  fun t _ _ => S t

def Bound.poly (m : Metric) (p : Polynomial ℕ) : Bound :=
  fun t nf n => ∃ x, m t nf x ∧ n = p.eval x

def LambdaEvalWithin (b : Bound) : Prop :=
  ∃ M : BinaryTM, ∀ t nf n, b t nf n → OutputsIn M t.encode nf.encode n

end LambdaEval
