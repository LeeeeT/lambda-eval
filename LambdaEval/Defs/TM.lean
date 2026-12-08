import Mathlib.Computability.TuringMachine.Computable

namespace LambdaEval

/-- A Mathlib `FinTM2` Turing machine with binary (`Bool`) input and output alphabets. -/
abbrev BinaryTM := Turing.TM2ComputableAux Bool Bool

/-- `M`, started on `input`, halts within at most `steps` steps with output `output`. -/
def OutputsIn (M : BinaryTM) (input output : List Bool) (steps : ℕ) : Prop :=
  Nonempty <|
    Turing.TM2OutputsInTime M.tm
      (input.map M.inputAlphabet.invFun)
      (some (output.map M.outputAlphabet.invFun))
      steps

end LambdaEval
