import LambdaEval.Proofs.LO.RAM.Loops

/-!
# One Machine Step in RAM

Each abstract step `LO.step s = some (s', o, b)` is simulated by one iteration of the main loop
body `ifZero rMODE contStep evalStep`, which emits exactly `o`.
-/

namespace LambdaEval
namespace LO
namespace RAM

open TM Stmt

attribute [local simp] rRUN rMODE rC rE rK rN rHP t0 t1 t2 t3 t4 t5 t6 t7 sArgs sDump
  Function.update_apply NR NS

/-- The main loop body. -/
abbrev body : Prog := .ifZero rMODE contStep evalStep

theorem Layout.of_eq {t : Term} {st st' : St} (h : Layout t st) (hm : st'.mem = st.mem)
    (hp : st'.reg rHP = st.reg rHP) : Layout t st' := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨hm ▸ h1, hm ▸ h2, by rw [hp, hm]; exact h3⟩

theorem Layout.alloc {t : Term} {st st' : St} {l : List Nat} (h : Layout t st)
    (hm : st'.mem = st.mem ++ l) (hp : st'.reg rHP = st.mem.length + l.length) : Layout t st' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, by rw [hm]; simp; omega, by rw [hp, hm]; simp⟩
  rw [hm]; exact MemExt.bitsAt ⟨l, rfl⟩ h1 (by omega)

theorem getD_append_length (mem l : List Nat) (i : Nat) :
    (mem ++ l)[mem.length + i]?.getD 0 = l[i]?.getD 0 := by
  rw [List.getElem?_append_right (by omega)]; simp

theorem EnvAt.push_lvl {mem : List Nat} {t : Term} {q : Nat} {e : List Entry} (l z : Nat)
    (he : EnvAt mem t q e) (hpos : 0 < mem.length) :
    EnvAt (mem ++ [0, l, z, q]) t mem.length (.lvl l :: e) :=
  .lvl hpos (by simp) (by simpa using getD_append_length mem [0, l, z, q] 0)
    (getD_append_length mem [0, l, z, q] 1) (getD_append_length mem [0, l, z, q] 3)
    (he.ext ⟨_, rfl⟩)

theorem EnvAt.push_clo {mem : List Nat} {t : Term} {q p ep : Nat} {e ce : List Entry} {c : Term}
    (he : EnvAt mem t q e) (hce : EnvAt mem t ep ce) (hc : CodeAt t p c) (hpos : 0 < mem.length) :
    EnvAt (mem ++ [1, p, ep, q]) t mem.length (.clo c ce :: e) :=
  .clo hpos (by simp) (by simpa using getD_append_length mem [1, p, ep, q] 0)
    (getD_append_length mem [1, p, ep, q] 1) hc (getD_append_length mem [1, p, ep, q] 2)
    (hce.ext ⟨_, rfl⟩) (getD_append_length mem [1, p, ep, q] 3) (he.ext ⟨_, rfl⟩)

theorem BitsAt.head {mem : List Nat} {p : Nat} {b : Bool} {bs : List Bool}
    (h : BitsAt mem p (b :: bs)) : mem[p]?.getD 0 = bitVal b :=
  h 0 (by simp)

theorem BitsAt.second {mem : List Nat} {p : Nat} {b b' : Bool} {bs : List Bool}
    (h : BitsAt mem p (b :: b' :: bs)) : mem[p + 1]?.getD 0 = bitVal b' :=
  h 1 (by simp)

/-! ### Continuation steps -/

theorem sim_halt {t : Term} {st : St} (h : Rep t (.cont []) st) :
    ∃ n st', body.Exec n st st' ∧ st'.reg rRUN = 0 ∧ st'.out = st.out ∧ n ≤ 8 := by
  obtain ⟨_, _, hmode, hd⟩ := h
  generalize hA : st.stk sArgs = A at hd
  generalize hB : st.stk sDump = B at hd
  cases hd
  exact ⟨_, _, Stmt.Exec.ifZero_true (by simpa using hmode)
    (Exec.cons (by simp) (exec_pop_nil st sDump t0 t1 hB) (Exec.seqs_one
      (Stmt.Exec.ifZero_true (by simp) (exec_clr _ rRUN)))), by simp, by simp, by omega⟩

theorem sim_cont_pop {t : Term} {k : Nat} {D : List (List Clos × Nat)} {st : St}
    (h : Rep t (.cont (([], k) :: D)) st) :
    ∃ n st', body.Exec n st st' ∧ Rep t (.cont D) st' ∧ st'.out = st.out ∧ n ≤ 12 := by
  obtain ⟨hl, hrun, hmode, hd⟩ := h
  generalize hA : st.stk sArgs = A at hd
  generalize hB : st.stk sDump = B at hd
  cases hd with
  | @cons xs ys zs _ _ _ hc hd =>
  cases hc
  refine ⟨_, _, Stmt.Exec.ifZero_true (by simpa using hmode)
    (Exec.cons (by simp) (exec_pop st sDump t0 t1 hB) (Exec.seqs_one
      (Stmt.Exec.ifZero_false (by simp)
        (Exec.cons (by simp) (exec_pop (x := k) (xs := zs) _ sDump t2 t1 (by simp))
        (Exec.seqs_one (Stmt.Exec.ifZero_true (by simp) (Stmt.Exec.nop _))))))), ?_, by simp,
    by omega⟩
  simp only [Rep]
  refine ⟨Layout.of_eq hl (by simp) (by simp), by simpa using hrun, by simpa using hmode, ?_⟩
  simpa [hA] using hd

theorem sim_cont_next {t c : Term} {e : List Entry} {cs : List Clos} {k : Nat}
    {D : List (List Clos × Nat)} {st : St} (h : Rep t (.cont (((c, e) :: cs, k) :: D)) st) :
    ∃ n st', body.Exec n st st' ∧ Rep t (.eval c e [] k ((cs, k) :: D)) st' ∧
      st'.out = st.out ∧ n ≤ 20 := by
  obtain ⟨hl, hrun, hmode, hd⟩ := h
  generalize hA : st.stk sArgs = A at hd
  generalize hB : st.stk sDump = B at hd
  cases hd with
  | @cons xs ys zs _ _ _ hc hd =>
  cases hc with
  | @cons ep cp _ _ xs' _ he hcode hc =>
  have e1 : (((st.setStk sDump (k :: zs)).setReg t0 (cs.length + 1)).setReg t1 1).stk sDump =
      k :: zs := by simp
  refine ⟨_, _, Stmt.Exec.ifZero_true (by simpa using hmode)
    (Exec.cons (by simp) (exec_pop st sDump t0 t1 hB) (Exec.seqs_one
      (Stmt.Exec.ifZero_false (by simp)
        (Exec.cons (by simp) (exec_pop (x := k) (xs := zs) _ sDump t2 t1 (by simpa using e1))
        (Exec.seqs_one (Stmt.Exec.ifZero_false (by simp)
          (Exec.cons (by simp) (exec_dec _ t0) (Exec.cons (by simp) (exec_push _ sDump t2)
          (Exec.cons (by simp) (exec_push _ sDump t0) (Exec.cons (by simp) (exec_mov _ rK t2)
          (Exec.cons (by simp) (exec_pop (x := ep) (xs := cp :: xs' ++ ys) _ sArgs rE t1
            (by simp [hA]))
          (Exec.cons (by simp) (exec_pop (x := cp) (xs := xs' ++ ys) _ sArgs rC t1 (by simp))
          (Exec.cons (by simp) (exec_clr _ rN)
            (Exec.seqs_one (exec_one _ rMODE))))))))))))))),
    ?_, by simp, by omega⟩
  simp only [Rep]
  refine ⟨Layout.of_eq hl (by simp) (by simp), by simpa using hrun, by simp, by simpa using hcode,
    by simpa using he, by simp, by simp, [], xs' ++ ys, by simp, .nil, ?_⟩
  simpa using DumpAt.cons hc hd

/-! ### Application and abstraction -/

theorem sim_app {t f a : Term} {env : List Entry} {stack : List Clos} {k : Nat}
    {D : List (List Clos × Nat)} {st : St} (h : Rep t (.eval (.app f a) env stack k D) st) :
    ∃ n st', body.Exec n st st' ∧ Rep t (.eval f env ((a, env) :: stack) k D) st' ∧
      st'.out = st.out ∧ n ≤ 8 * t.encode.length + 20 := by
  obtain ⟨hl, hrun, hmode, hc, he, hk, hn, xs, ys, hA, hcl, hd⟩ := h
  have hbit := (hl.bitsAt hc).head
  have hf := hc.app_fn
  have ha := hc.app_arg
  have hlen := ha.length_le
  obtain ⟨n, S, hs, hs2, hsf, hsn⟩ := exec_skip
    (((st.setReg t0 (st.mem[st.reg rC]?.getD 0)).setReg rC (st.reg rC + 1)).setReg t2
      (st.reg rC + 1)) f (by simpa using hl.bitsAt hf)
  have hS : ∀ r, r ≠ t2 → r ≠ t3 → r ≠ t4 → S.reg r =
      (((st.setReg t0 (st.mem[st.reg rC]?.getD 0)).setReg rC (st.reg rC + 1)).setReg t2
        (st.reg rC + 1)).reg r := hsf.1
  refine ⟨_, _, Stmt.Exec.ifZero_false (by simp [hmode])
    (Exec.cons (by simp) (exec_load st t0 rC) (Exec.seqs_one
      (Stmt.Exec.ifZero_false (by simp [hbit, bitVal])
        (Exec.cons (by simp) (exec_inc _ rC) (Exec.cons (by simp) (exec_mov _ t2 rC)
        (Exec.cons (by simp) (by simpa using hs) (Exec.cons (by simp) (exec_push _ sArgs t2)
        (Exec.cons (by simp) (exec_push _ sArgs rE) (Exec.seqs_one (exec_inc _ rN)))))))))),
    ?_, by simp [hsf.2.2.2], by omega⟩
  have hmem : S.mem = st.mem := by simpa using hsf.2.1
  have hstk : S.stk = st.stk := by simpa using hsf.2.2.1
  have hR : ∀ r : Fin NR, r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ t0 → r ≠ rC → S.reg r = st.reg r := by
    intro r h1 h2 h3 h4 h5
    rw [hS r h1 h2 h3]
    simp at h1 h4 h5
    simp [h1, h4, h5]
  have hrC : S.reg rC = st.reg rC + 1 := by rw [hS rC (by decide) (by decide) (by decide)]; simp
  have hE : S.reg rE = st.reg rE := hR rE (by decide) (by decide) (by decide) (by decide) (by decide)
  have hRUN : S.reg rRUN = 1 :=
    (hR rRUN (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrun
  have hMODE : S.reg rMODE = 1 :=
    (hR rMODE (by decide) (by decide) (by decide) (by decide) (by decide)).trans hmode
  have hK : S.reg rK = k :=
    (hR rK (by decide) (by decide) (by decide) (by decide) (by decide)).trans hk
  have hN : S.reg rN = stack.length :=
    (hR rN (by decide) (by decide) (by decide) (by decide) (by decide)).trans hn
  have hHP : S.reg rHP = st.reg rHP :=
    hR rHP (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : S.reg t2 = st.reg rC + 1 + f.encode.length := by rw [hs2]; simp
  simp at hrC hE hRUN hMODE hK hN hHP h2
  simp only [Rep]
  refine ⟨Layout.of_eq hl (by simp [hmem]) (by simp [hHP]), by simp [hRUN], by simp [hMODE],
    by simpa [hrC] using hf, by simpa [hE, hmem] using he, by simp [hK], by simp [hN],
    st.reg rE :: (st.reg rC + 1 + f.encode.length) :: xs, ys, by simp [hstk, hA, hE, h2], ?_,
    by simpa [hstk, hmem] using hd⟩
  simp only [setReg_mem, setStk_mem, hmem]
  exact .cons he (by simpa [Nat.add_assoc] using ha) hcl

theorem sim_lam_beta {t b c : Term} {e env : List Entry} {stack : List Clos} {k : Nat}
    {D : List (List Clos × Nat)} {st : St}
    (h : Rep t (.eval (.lam b) env ((c, e) :: stack) k D) st) :
    ∃ n st', body.Exec n st st' ∧ Rep t (.eval b (.clo c e :: env) stack k D) st' ∧
      st'.out = st.out ∧ n ≤ 40 := by
  obtain ⟨hl, hrun, hmode, hc, he, hk, hn, xs, ys, hA, hcl, hd⟩ := h
  have hbit := (hl.bitsAt hc).head
  have hbit2 := (hl.bitsAt hc).second
  have hb := hc.lam_body
  cases hcl with
  | @cons ep cp _ _ xs' _ hce hcc hcl =>
  simp only [List.cons_append] at hA
  have hp : st.reg rHP = st.mem.length := hl.2.2
  have hpos : 0 < st.mem.length := by have := hl.2.1; omega
  simp at hn
  refine ⟨_, _, Stmt.Exec.ifZero_false (by simp [hmode])
    (Exec.cons (by simp) (exec_load st t0 rC) (Exec.seqs_one
      (Stmt.Exec.ifZero_true (by simpa [bitVal, Term.encode] using hbit)
        (Exec.cons (by simp) (exec_mov _ t1 rC) (Exec.cons (by simp) (exec_inc _ t1)
        (Exec.cons (by simp) (exec_load _ t0 t1) (Exec.seqs_one
          (Stmt.Exec.ifZero_false (by simp [bitVal, Term.encode] at hbit2; simp [hbit2])
            (Exec.cons (by simp) (exec_inc _ rC) (Exec.cons (by simp) (exec_inc _ rC)
            (Exec.seqs_one (Stmt.Exec.ifZero_false (by simp [hn])
              (Exec.cons (by simp) (exec_pop (x := ep) (xs := cp :: xs' ++ ys) _ sArgs t5 t6
                (by simp [hA]))
              (Exec.cons (by simp) (exec_pop (x := cp) (xs := xs' ++ ys) _ sArgs t4 t6 (by simp))
              (Exec.cons (by simp) (exec_one _ t0)
              (Exec.cons (by simp) (exec_alloc' _ t4 t5 (by decide) (by decide) (by decide)
                (by decide) (by simp [hp]))
              (Exec.seqs_one (exec_dec _ rN)))))))))))))))))), ?_, by simp, by omega⟩
  simp only [Rep]
  refine ⟨Layout.alloc hl (l := [1, cp, ep, st.reg rE]) (by simp) (by simp), by simp [hrun],
    by simp [hmode], by simpa [Nat.add_assoc] using hb, ?_, by simp [hk], by simp [hn],
    xs', ys, by simp, (hcl.ext ⟨_, rfl⟩), by simpa using hd.ext ⟨_, rfl⟩⟩
  simpa using EnvAt.push_clo he hce hcc hpos

theorem sim_lam_bind {t b : Term} {env : List Entry} {k : Nat} {D : List (List Clos × Nat)}
    {st : St} (h : Rep t (.eval (.lam b) env [] k D) st) :
    ∃ n st', body.Exec n st st' ∧ Rep t (.eval b (.lvl k :: env) [] (k + 1) D) st' ∧
      st'.out = st.out ++ [false, true] ∧ n ≤ 40 := by
  obtain ⟨hl, hrun, hmode, hc, he, hk, hn, xs, ys, hA, hcl, hd⟩ := h
  have hbit := (hl.bitsAt hc).head
  have hbit2 := (hl.bitsAt hc).second
  have hb := hc.lam_body
  cases hcl
  have hp : st.reg rHP = st.mem.length := hl.2.2
  have hpos : 0 < st.mem.length := by have := hl.2.1; omega
  simp at hn hA
  refine ⟨_, _, Stmt.Exec.ifZero_false (by simp [hmode])
    (Exec.cons (by simp) (exec_load st t0 rC) (Exec.seqs_one
      (Stmt.Exec.ifZero_true (by simpa [bitVal, Term.encode] using hbit)
        (Exec.cons (by simp) (exec_mov _ t1 rC) (Exec.cons (by simp) (exec_inc _ t1)
        (Exec.cons (by simp) (exec_load _ t0 t1) (Exec.seqs_one
          (Stmt.Exec.ifZero_false (by simp [bitVal, Term.encode] at hbit2; simp [hbit2])
            (Exec.cons (by simp) (exec_inc _ rC) (Exec.cons (by simp) (exec_inc _ rC)
            (Exec.seqs_one (Stmt.Exec.ifZero_true (by simp [hn])
              (Exec.cons (by simp) (exec_out _ false) (Exec.cons (by simp) (exec_out _ true)
              (Exec.cons (by simp) (exec_clr _ t0) (Exec.cons (by simp) (exec_clr _ t1)
              (Exec.cons (by simp) (exec_alloc' _ rK t1 (by decide) (by decide) (by decide)
                (by decide) (by simp [hp]))
              (Exec.seqs_one (exec_inc _ rK))))))))))))))))))), ?_, by simp, by omega⟩
  simp only [Rep]
  refine ⟨Layout.alloc hl (l := [0, k, 0, st.reg rE]) (by simp [hk]) (by simp), by simp [hrun],
    by simp [hmode], by simpa [Nat.add_assoc] using hb, ?_, by simp [hk], by simp [hn],
    [], ys, by simp [hA], .nil, by simpa using hd.ext ⟨_, rfl⟩⟩
  simpa [hk] using EnvAt.push_lvl k 0 he hpos

end RAM
end LO
end LambdaEval
