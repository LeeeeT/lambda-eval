import LambdaEval.Proofs.LO.RAM.Sim
import LambdaEval.Proofs.LO.Correct

/-!
# The Whole RAM Program

`program_exec`: on input `t.encode`, if `t` normalizes to `nf` in `L` leftmost-outermost steps,
`program` halts with output `nf.encode` within `500 · (|t| + L + |nf| + 1)^4` steps.
-/

namespace LambdaEval
namespace LO
namespace RAM

open TM Stmt

attribute [local simp] rRUN rMODE rC rE rK rN rHP t0 t1 t2 t3 t4 t5 t6 t7 sArgs sDump
  Function.update_apply NR NS

/-! ### Copying the input -/

abbrev copyBody : Prog :=
  .seq (copyIn.pop0 t1 t0) (.ifZero t0 .nop (.seq (store rHP t1) (inc rHP)))

theorem exec_inPop_cons (st : St) (b ok : Fin NR) {x : Bool} {xs : List Bool}
    (h : st.inp = x :: xs) :
    (copyIn.pop0 b ok).Exec 1 st (({ st with inp := xs }.setReg b (bitVal x)).setReg ok 1) :=
  .single (by simp [execInstr, h, bitVal, copyIn.pop0])

theorem exec_inPop_nil (st : St) (b ok : Fin NR) (h : st.inp = []) :
    (copyIn.pop0 b ok).Exec 1 st ((st.setReg b 0).setReg ok 0) :=
  .single (by simp [execInstr, h, copyIn.pop0])

theorem exec_copyLoop : ∀ (rest : List Bool) (st : St), st.inp = rest → st.reg t0 = 1 →
    st.reg rHP = st.mem.length →
    ∃ n st', (Stmt.whilePos t0 copyBody).Exec n st st' ∧ st'.mem = st.mem ++ rest.map bitVal ∧
      st'.reg rHP = st'.mem.length ∧ st'.stk = st.stk ∧ st'.out = st.out ∧
      (∀ r, r ≠ t0 → r ≠ t1 → r ≠ rHP → st'.reg r = st.reg r) ∧ n ≤ 7 * rest.length + 5
  | [], st, hi, h0, hp => by
    refine ⟨_, _, Stmt.Exec.whilePos_step (by simp [h0])
      ((exec_inPop_nil st t1 t0 hi).seq (Stmt.Exec.ifZero_true (by simp) (.nop _)))
      (.whilePos_zero (by simp)), by simp, by simp [hp], by simp, by simp, ?_, by simp⟩
    intro r a b c
    simp at a b c
    simp [a, b]
  | x :: rest, st, hi, h0, hp => by
    obtain ⟨S, hb, hSi, hS0, hSm, hSp, hSs, hSo, hSr⟩ : ∃ S : St, copyBody.Exec 5 st S ∧
        S.inp = rest ∧ S.reg t0 = 1 ∧ S.mem = st.mem ++ [bitVal x] ∧
        S.reg rHP = S.mem.length ∧ S.stk = st.stk ∧ S.out = st.out ∧
        (∀ r, r ≠ t0 → r ≠ t1 → r ≠ rHP → S.reg r = st.reg r) :=
      ⟨_, ((exec_inPop_cons st t1 t0 hi).seq (Stmt.Exec.ifZero_false (by simp)
        ((exec_store _ rHP t1).seq (exec_inc _ rHP)))).cast (by omega),
        by simp, by simp, by simp [hp, memSetExt_of_eq], by simp [hp, memSetExt_of_eq],
        by simp, by simp, fun r a b c => by simp at a b c; simp [a, b, c]⟩
    obtain ⟨n, st', hw, hm, hp', hs, ho, hr, hn⟩ := exec_copyLoop rest S hSi hS0 hSp
    refine ⟨_, st', Stmt.Exec.whilePos_step (by simp [h0]) hb hw, by simp [hm, hSm], hp',
      by rw [hs, hSs], by rw [ho, hSo], fun r a b c => by rw [hr r a b c, hSr r a b c],
      by simp; omega⟩

theorem bitsAt_copy (bs : List Bool) : BitsAt ([0] ++ bs.map bitVal) 1 bs := by
  intro j hj
  rw [Nat.add_comm 1 j]
  simp [List.getElem?_map, List.getElem?_eq_getElem hj]

/-- `copyIn` from the initial state. -/
theorem exec_copyIn (inp : List Bool) :
    ∃ n Y, copyIn.Exec n (RAMState.init NR NS inp) Y ∧ Y.mem = [0] ++ inp.map bitVal ∧
      Y.reg rHP = Y.mem.length ∧ (∀ s, Y.stk s = []) ∧ Y.out = [] ∧
      (∀ r, r ≠ t0 → r ≠ t1 → r ≠ rHP → Y.reg r = 0) ∧ n ≤ 7 * inp.length + 12 := by
  obtain ⟨P, hP, hPi, hP0, hPm, hPp, hPs, hPo, hPr⟩ : ∃ P : St,
      (∀ n Y, (Stmt.whilePos t0 copyBody).Exec n P Y →
        copyIn.Exec (n + 7) (RAMState.init NR NS inp) Y) ∧
      P.inp = inp ∧ P.reg t0 = 1 ∧ P.mem = [0] ∧ P.reg rHP = P.mem.length ∧
      (∀ s, P.stk s = []) ∧ P.out = [] ∧ (∀ r, r ≠ t0 → r ≠ t1 → r ≠ rHP → P.reg r = 0) :=
    ⟨_, fun n Y h => (Exec.cons (by simp) (exec_clr _ t1) (Exec.cons (by simp) (exec_clr _ t2)
      (Exec.cons (by simp) (exec_store _ t2 t1) (Exec.cons (by simp) (exec_one _ rHP)
      (Exec.cons (by simp) (exec_one _ t0) (Exec.seqs_one h)))))).cast (by omega),
      by simp [RAMState.init], by simp, by simp [RAMState.init, memSetExt],
      by simp [RAMState.init, memSetExt], by simp [RAMState.init], by simp [RAMState.init],
      fun r a b c => by simp at a b c; simp [a, b, c, RAMState.init]⟩
  obtain ⟨n, Y, hw, hm, hp, hs, ho, hr, hn⟩ := exec_copyLoop inp P hPi hP0 hPp
  refine ⟨_, Y, hP _ _ hw, by rw [hm, hPm], hp, fun s => by rw [hs, hPs], by rw [ho, hPo],
    fun r a b c => by rw [hr r a b c, hPr r a b c], by omega⟩

/-! ### The whole program -/

theorem program_exec {L : Nat} {t nf : Term} (h : NormalizesIn LOStep L t nf) :
    ∃ m st, program.Exec m (RAMState.init NR NS t.encode) st ∧ st.out = nf.encode ∧
      m ≤ 500 * (t.encode.length + L + nf.encode.length + 1) ^ 4 := by
  obtain ⟨n, hrun, hn⟩ := run_poly h
  obtain ⟨nc, Y, hc, hYm, hYp, hYs, hYo, hYr, hnc⟩ := exec_copyIn t.encode
  obtain ⟨Q, hQ, hQr, hQo⟩ : ∃ Q : St, (∀ n Z, (Stmt.whilePos rRUN body).Exec n Q Z →
      (seqs [one rC, clr rE, clr rK, clr rN, one rMODE, one rRUN,
        Stmt.whilePos rRUN body]).Exec (n + 9) Y Z) ∧ Rep t (State.init t) Q ∧ Q.out = [] := by
    refine ⟨_, fun n Z h => (Exec.cons (by simp) (exec_one Y rC) (Exec.cons (by simp)
      (exec_clr _ rE) (Exec.cons (by simp) (exec_clr _ rK) (Exec.cons (by simp) (exec_clr _ rN)
      (Exec.cons (by simp) (exec_one _ rMODE) (Exec.cons (by simp) (exec_one _ rRUN)
      (Exec.seqs_one h))))))).cast (by omega), ?_, by simp [hYo]⟩
    simp only [Rep, State.init]
    refine ⟨⟨by simpa [hYm] using bitsAt_copy t.encode, by simp [hYm], by simp [hYp]⟩,
      by simp, by simp, by simpa using CodeAt.self t, by simpa using EnvAt.nil, by simp,
      by simp, [], [], by simp [hYs], .nil, by simpa [hYs] using DumpAt.nil⟩
  have hle : StateLe 0 (State.init t) := ⟨le_refl 0, by simp, by simp, by simp [DumpLe]⟩
  obtain ⟨m, Z, hl, hZo, hm⟩ := loop_sim hrun rfl 0 Q hQr hle
  refine ⟨_, Z, Exec.cons (by simp) hc (hQ _ _ hl), by simp [hZo, hQo], ?_⟩
  -- arithmetic
  generalize hx : t.encode.length + L + nf.encode.length + 1 = y at hn ⊢
  have hy : 1 ≤ y := by omega
  have hA : 28 * (t.encode.length + 0 + nf.encode.length) + 62 ≤ 90 * y := by omega
  have hy3 : 1 ≤ y ^ 3 := Nat.one_le_pow _ _ hy
  have hy4 : y ≤ y ^ 4 := by
    calc y = y ^ 1 := (pow_one y).symm
      _ ≤ y ^ 4 := Nat.pow_le_pow_right hy (by omega)
  have hB : (n + 1) * (28 * (t.encode.length + 0 + nf.encode.length) + 62) ≤ 450 * y ^ 4 := by
    calc (n + 1) * (28 * (t.encode.length + 0 + nf.encode.length) + 62)
        ≤ (5 * y ^ 3) * (90 * y) := Nat.mul_le_mul (by omega) hA
      _ = 450 * y ^ 4 := by ring
  have hT : t.encode.length + nf.encode.length + 1 ≤ y := by omega
  omega

end RAM
end LO
end LambdaEval
