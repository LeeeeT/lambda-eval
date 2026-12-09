import LambdaEval.Proofs.LO.RAM.Program

/-!
# Execution Lemmas for the Program's Building Blocks

Exact effect and step count of each primitive, and loop rules for the counting loops.
-/

namespace LambdaEval
namespace LO
namespace RAM

open TM Stmt

attribute [local simp] rRUN rMODE rC rE rK rN rHP t0 t1 t2 t3 t4 t5 t6 t7 sArgs sDump

abbrev St := RAMState NR NS

@[simp] theorem setReg_mem (st : St) (r : Fin NR) (v : Nat) : (st.setReg r v).mem = st.mem := rfl
@[simp] theorem setReg_out (st : St) (r : Fin NR) (v : Nat) : (st.setReg r v).out = st.out := rfl
@[simp] theorem setReg_stk (st : St) (r : Fin NR) (v : Nat) : (st.setReg r v).stk = st.stk := rfl
@[simp] theorem setReg_inp (st : St) (r : Fin NR) (v : Nat) : (st.setReg r v).inp = st.inp := rfl
@[simp] theorem setStk_inp (st : St) (s : Fin NS) (xs : List Nat) : (st.setStk s xs).inp = st.inp := rfl
@[simp] theorem setStk_mem (st : St) (s : Fin NS) (xs : List Nat) : (st.setStk s xs).mem = st.mem := rfl
@[simp] theorem setStk_out (st : St) (s : Fin NS) (xs : List Nat) : (st.setStk s xs).out = st.out := rfl
@[simp] theorem setStk_reg (st : St) (s : Fin NS) (xs : List Nat) : (st.setStk s xs).reg = st.reg := rfl

theorem exec_inc (st : St) (r : Fin NR) : (inc r).Exec 1 st (st.setReg r (st.reg r + 1)) :=
  .single rfl
theorem exec_dec (st : St) (r : Fin NR) : (dec r).Exec 1 st (st.setReg r (st.reg r - 1)) :=
  .single rfl
theorem exec_clr (st : St) (r : Fin NR) : (clr r).Exec 1 st (st.setReg r 0) := .single rfl
theorem exec_mov (st : St) (d s : Fin NR) : (mov d s).Exec 1 st (st.setReg d (st.reg s)) :=
  .single rfl
theorem exec_load (st : St) (d a : Fin NR) :
    (load d a).Exec 1 st (st.setReg d (st.mem.getD (st.reg a) 0)) := .single rfl
theorem exec_store (st : St) (a v : Fin NR) :
    (store a v).Exec 1 st { st with mem := memSetExt st.mem (st.reg a) (st.reg v) } := .single rfl
theorem exec_push (st : St) (s : Fin NS) (r : Fin NR) :
    (push s r).Exec 1 st (st.setStk s (st.reg r :: st.stk s)) := .single rfl
theorem exec_pop (st : St) (s : Fin NS) (d ok : Fin NR) {x : Nat} {xs : List Nat}
    (h : st.stk s = x :: xs) :
    (pop s d ok).Exec 1 st (((st.setStk s xs).setReg d x).setReg ok 1) :=
  .single (by simp [execInstr, h])
theorem exec_pop_nil (st : St) (s : Fin NS) (d ok : Fin NR) (h : st.stk s = []) :
    (pop s d ok).Exec 1 st ((st.setReg d 0).setReg ok 0) :=
  .single (by simp [execInstr, h])
theorem exec_out (st : St) (b : Bool) : (out b).Exec 1 st { st with out := st.out ++ [b] } :=
  .single rfl
theorem exec_one (st : St) (r : Fin NR) : (one r).Exec 2 st (st.setReg r 1) := by
  have := (exec_clr st r).seq (exec_inc _ r)
  simpa [RAMState.setReg, Function.update_idem] using this

/-- Two-element `seqs` from the last statement. -/
theorem Exec.seqs_one {s : Prog} {n : Nat} {st st' : St} (h : s.Exec n st st') :
    (seqs [s]).Exec n st st' := h

/-- Prepend a statement to a nonempty `seqs`. -/
theorem Exec.cons {s : Prog} {ss : List Prog} (hss : ss ≠ []) {n₁ n₂ : Nat} {st₁ st₂ st₃ : St}
    (h₁ : s.Exec n₁ st₁ st₂) (h₂ : (seqs ss).Exec n₂ st₂ st₃) :
    (seqs (s :: ss)).Exec (n₁ + n₂) st₁ st₃ :=
  Stmt.Exec.seqs_cons hss h₁ h₂

/-- Change the step count to a provably equal one. -/
theorem Exec.cast {s : Prog} {n m : Nat} {st st' : St} (h : s.Exec n st st') (hnm : n = m) :
    s.Exec m st st' := hnm ▸ h

/-- Change the step count of a raw run (enables `.cast` on `Exec` proofs). -/
theorem _root_.LambdaEval.TM.Steps.cast {prog : List (Instr NR NS)} {n m : Nat}
    {c c' : RAMCfg NR NS} (h : Steps prog n c c') (hnm : n = m) : Steps prog m c c' := hnm ▸ h

/-- Change the final state to a provably equal one. -/
theorem Exec.castSt {s : Prog} {n : Nat} {st st' st'' : St} (h : s.Exec n st st')
    (h' : st' = st'') : s.Exec n st st'' := h' ▸ h

end RAM
end LO
end LambdaEval
