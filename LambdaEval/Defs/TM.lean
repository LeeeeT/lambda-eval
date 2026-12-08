import Mathlib.Computability.TuringMachine.Computable

namespace LambdaEval

/-- A Mathlib `FinTM2` Turing machine with binary (`Bool`) input and output alphabets.
Note: `FinTM2` only requires `Fintype (Γ k₀)` explicitly, which is sound because `σ` and `Λ`
are finite and auxiliary stack symbols can only be produced from `σ` via finite `push` statements. -/
abbrev BinaryTM := Turing.TM2ComputableAux Bool Bool

/-- `M`, started on `input`, halts within at most `steps` steps with output `output`. -/
def OutputsIn (M : BinaryTM) (input output : List Bool) (steps : ℕ) : Prop :=
  Nonempty <|
    Turing.TM2OutputsInTime M.tm
      (input.map M.inputAlphabet.invFun)
      (some (output.map M.outputAlphabet.invFun))
      steps

end LambdaEval
