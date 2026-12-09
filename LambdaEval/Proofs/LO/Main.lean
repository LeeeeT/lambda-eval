import LambdaEval.Defs.Conjectures
import LambdaEval.Proofs.LO.RAM.Main
import LambdaEval.Proofs.TM.CompileTM2

/-!
# `LambdaEval_LOPoly`

The RAM evaluator `LO.RAM.program` (time `m ≤ 500 · (x + 1)^4`, where `x = |t| + L + |nf|`)
compiled by `TM.Stmt.toBinaryTM_outputsIn` gives a `BinaryTM` running in time
`≤ 200 · K^3`, where `K = 500 · (x + 1)^4`.
-/

namespace LambdaEval

open TM

theorem OutputsIn.mono {M : BinaryTM} {i o : List Bool} {n n' : ℕ} (h : OutputsIn M i o n)
    (hle : n ≤ n') : OutputsIn M i o n' :=
  let ⟨e⟩ := h
  ⟨{ e with steps_le_m := e.steps_le_m.trans hle }⟩

/-- The arithmetic: the compiled machine's time is at most `200 · K^3` when the RAM time is `≤ K`. -/
private theorem time_le {m K x y : ℕ} (hm : m ≤ K) (hx : x + y ≤ K) (hK : 1 ≤ K) :
    m * (16 * workW m + 12) + x + y + (LO.RAM.NR + LO.RAM.NS + 1) * (workW m + 1) + 4 ≤ 200 * K ^ 3 := by
  have hW : workW m ≤ 3 * K ^ 2 := by
    unfold workW
    have : m * (m + 1) ≤ K * (K + 1) := Nat.mul_le_mul hm (by omega)
    nlinarith
  have hK2 : K ^ 2 ≤ K ^ 3 := Nat.pow_le_pow_right hK (by omega)
  have hK1 : K ≤ K ^ 2 := by nlinarith
  have h1 : m * (16 * workW m + 12) ≤ K * (48 * K ^ 2 + 12) :=
    Nat.mul_le_mul hm (by omega)
  simp only [LO.RAM.NR, LO.RAM.NS]
  nlinarith

theorem lo_pos : LambdaEval_LOPoly := by
  refine ⟨Polynomial.C (200 * 500 ^ 3) * (Polynomial.X + 1) ^ 12,
    toBinaryTM LO.RAM.program.compile, ?_⟩
  rintro t nf n ⟨x, ⟨L, hL, rfl⟩, rfl⟩
  obtain ⟨m, st, hexec, hout, hm⟩ := LO.RAM.program_exec hL
  have h := Stmt.toBinaryTM_outputsIn _ hexec.toRuns
  rw [hout] at h
  refine h.mono ?_
  set y := t.encode.length + L + nf.encode.length + 1
  have hy : 1 ≤ y := by omega
  have hy4 : y ≤ y ^ 4 := by
    calc y = y ^ 1 := (pow_one y).symm
      _ ≤ y ^ 4 := Nat.pow_le_pow_right hy (by omega)
  have := time_le (x := t.encode.length) (y := nf.encode.length) hm (by omega) (by omega)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  calc _ ≤ 200 * (500 * y ^ 4) ^ 3 := this
    _ = 200 * 500 ^ 3 * (t.encode.length + L + nf.encode.length + 1) ^ 12 := by ring

end LambdaEval
