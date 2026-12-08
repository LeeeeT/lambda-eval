import LambdaEval.Defs.Syntax
import LambdaEval.Defs.Reduction
import LambdaEval.Defs.TM
import LambdaEval.Defs.Fragments

namespace LambdaEval

/-- Parameterized conjecture on λ-terms satisfying `S`:
there exist a finite multi-stack Turing machine (`Turing.FinTM2`) and a polynomial `p`
such that for every term `t` with `S t` normalizing to `nf` in `L` full β-reduction steps,
`M` evaluates `t.encode` to `nf.encode` within `p.eval (t.size + L + nf.size)` steps. -/
def PolyTimeLambdaEvalOn (S : Term → Prop) : Prop :=
  ∃ (M : BinaryTM) (p : Polynomial ℕ),
    ∀ (t nf : Term) (L : ℕ),
      S t →
      NormalizesIn L t nf →
      OutputsIn M t.encode nf.encode (p.eval (t.size + L + nf.size))

/-- Closed, strongly normalizing λ-calculus. -/
def PolyTimeLambdaEval : Prop :=
  PolyTimeLambdaEvalOn IsSNClosed

/-- Simply typed λ-calculus (STLC). -/
def PolyTimeLambdaEval_STLC : Prop :=
  PolyTimeLambdaEvalOn IsSTLCTypable

/-- Propositional Elementary Affine Logic (EAL-typable λ-terms). -/
def PolyTimeLambdaEval_EAL : Prop :=
  PolyTimeLambdaEvalOn IsEALTypable

end LambdaEval
