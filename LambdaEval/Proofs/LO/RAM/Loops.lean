import LambdaEval.Proofs.LO.RAM.Rep

/-!
# Counting Loops, Head Emission, and Environment Walking
-/

namespace LambdaEval
namespace LO
namespace RAM

open TM Stmt

attribute [local simp] rRUN rMODE rC rE rK rN rHP t0 t1 t2 t3 t4 t5 t6 t7 sArgs sDump

/-- `st'` agrees with `st` except possibly on the registers in `rs`; memory and stacks equal. -/
def Frame (rs : List (Fin NR)) (st st' : St) : Prop :=
  (∀ r, r ∉ rs → st'.reg r = st.reg r) ∧ st'.mem = st.mem ∧ st'.stk = st.stk

theorem Frame.refl (rs : List (Fin NR)) (st : St) : Frame rs st st := ⟨fun _ _ => rfl, rfl, rfl⟩

theorem Frame.trans {rs : List (Fin NR)} {st₁ st₂ st₃ : St} (h₁ : Frame rs st₁ st₂)
    (h₂ : Frame rs st₂ st₃) : Frame rs st₁ st₃ :=
  ⟨fun r hr => (h₂.1 r hr).trans (h₁.1 r hr), h₂.2.1.trans h₁.2.1, h₂.2.2.trans h₁.2.2⟩

theorem Frame.mono {rs rs' : List (Fin NR)} {st st' : St} (h : Frame rs st st')
    (hsub : ∀ r ∈ rs, r ∈ rs') : Frame rs' st st' :=
  ⟨fun r hr => h.1 r (fun h' => hr (hsub r h')), h.2.1, h.2.2⟩

theorem Frame.setReg {rs : List (Fin NR)} {st : St} {r : Fin NR} (hr : r ∈ rs) (v : Nat) :
    Frame rs st (st.setReg r v) :=
  ⟨fun r' hr' => by
    have : r' ≠ r := fun h => hr' (h ▸ hr)
    simp [Function.update_of_ne this], rfl, rfl⟩

/-- Print `v` ones, counting register `r` down. -/
theorem exec_outOnes (r : Fin NR) : ∀ (v : Nat) (st : St), st.reg r = v →
    ∃ st', (Stmt.whilePos r (.seq (out true) (dec r))).Exec (4 * v + 1) st st' ∧
      st'.out = st.out ++ List.replicate v true ∧ st'.reg r = 0 ∧ Frame [r] st st'
  | 0, st, h => ⟨st, .whilePos_zero h, by simp, h, Frame.refl _ _⟩
  | v + 1, st, h => by
    obtain ⟨st', hw, ho, hr, hf⟩ := exec_outOnes r v
      ({ st with out := st.out ++ [true] }.setReg r (st.reg r - 1)) (by simp [h])
    refine ⟨st', (Stmt.Exec.whilePos_step (by omega) ((exec_out st true).seq (exec_dec _ r)) hw).cast
      (by omega), by simp [ho, List.replicate_succ], hr, ?_⟩
    exact (Frame.setReg (List.mem_singleton_self r) _ |>.trans hf |> fun h =>
      ⟨h.1, h.2.1, h.2.2⟩)

/-- `t3 := t3 + t0`, counting `t0` down. -/
theorem exec_addLoop : ∀ (v : Nat) (st : St), st.reg t0 = v →
    ∃ st', (Stmt.whilePos t0 (.seq (inc t3) (dec t0))).Exec (4 * v + 1) st st' ∧
      st'.reg t3 = st.reg t3 + v ∧ st'.out = st.out ∧ Frame [t0, t3] st st'
  | 0, st, h => ⟨st, .whilePos_zero h, by simp, rfl, Frame.refl _ _⟩
  | v + 1, st, h => by
    obtain ⟨st', hw, h3, ho, hf⟩ := exec_addLoop v
      ((st.setReg t3 (st.reg t3 + 1)).setReg t0 ((st.setReg t3 (st.reg t3 + 1)).reg t0 - 1))
      (by simp at h ⊢; omega)
    refine ⟨st', (Stmt.Exec.whilePos_step (by omega) ((exec_inc st t3).seq (exec_dec _ t0)) hw).cast
      (by omega), by simp at h3 ⊢; omega, by simpa using ho, ?_⟩
    exact ((Frame.setReg (by simp) _).trans (Frame.setReg (by simp) _)).trans hf

/-- `t3 := t3 - t6`, counting `t6` down. -/
theorem exec_subLoop : ∀ (v : Nat) (st : St), st.reg t6 = v →
    ∃ st', (Stmt.whilePos t6 (.seq (dec t3) (dec t6))).Exec (4 * v + 1) st st' ∧
      st'.reg t3 = st.reg t3 - v ∧ st'.out = st.out ∧ Frame [t3, t6] st st'
  | 0, st, h => ⟨st, .whilePos_zero h, by simp, rfl, Frame.refl _ _⟩
  | v + 1, st, h => by
    obtain ⟨st', hw, h3, ho, hf⟩ := exec_subLoop v
      ((st.setReg t3 (st.reg t3 - 1)).setReg t6 ((st.setReg t3 (st.reg t3 - 1)).reg t6 - 1))
      (by simp at h ⊢; omega)
    refine ⟨st', (Stmt.Exec.whilePos_step (by omega) ((exec_dec st t3).seq (exec_dec _ t6)) hw).cast
      (by omega), by simp at h3 ⊢; omega, by simpa using ho, ?_⟩
    exact ((Frame.setReg (by simp) _).trans (Frame.setReg (by simp) _)).trans hf

/-- Count a unary number: with `t4 = 1` and `k` more ones then a zero at `t2`, adds `k + 1` to
`t3` and moves `t2` past the zero. -/
theorem exec_countOnes : ∀ (k : Nat) (st : St), st.reg t4 = 1 →
    BitsAt st.mem (st.reg t2) (List.replicate k true ++ [false]) →
    ∃ st', (Stmt.whilePos t4 (seqs [inc t3, load t4 t2, inc t2])).Exec (5 * k + 6) st st' ∧
      st'.reg t3 = st.reg t3 + k + 1 ∧ st'.reg t2 = st.reg t2 + k + 1 ∧ st'.out = st.out ∧
      Frame [t2, t3, t4] st st'
  | 0, st, h4, hb => by
    have hv := ((BitsAt.cons).mp (by simpa using hb)).1
    simp [bitVal] at hv
    refine ⟨_, Stmt.Exec.whilePos_step (by simp [h4])
      (Exec.cons (by simp) (exec_inc st t3) (Exec.cons (by simp) (exec_load _ t4 t2)
        (Exec.seqs_one (exec_inc _ t2)))) (Stmt.Exec.whilePos_zero (by simp [hv])), by simp,
      by simp, by simp, ?_⟩
    exact ((Frame.setReg (by simp) _).trans (Frame.setReg (by simp) _)).trans
      (Frame.setReg (by simp) _)
  | k + 1, st, h4, hb => by
    rw [List.replicate_succ, List.cons_append, BitsAt.cons] at hb
    obtain ⟨hv, hb⟩ := hb
    simp [bitVal] at hv
    obtain ⟨st', hw, h3, h2, ho, hf⟩ := exec_countOnes k
      (((st.setReg t3 (st.reg t3 + 1)).setReg t4 (st.mem[st.reg t2]?.getD 0)).setReg t2
        (st.reg t2 + 1)) (by simp [hv]) (by simpa using hb)
    refine ⟨st', (Stmt.Exec.whilePos_step (by simp [h4])
      (Exec.cons (by simp) (exec_inc st t3) (Exec.cons (by simp) (exec_load _ t4 t2)
        (Exec.seqs_one (exec_inc _ t2)))) hw).cast (by omega),
      by simp at h3 ⊢; omega, by simp at h2 ⊢; omega, by simpa using ho, ?_⟩
    exact (((Frame.setReg (by simp) _).trans (Frame.setReg (by simp) _)).trans
      (Frame.setReg (by simp) _)).trans hf

/-! ### Emitting a head variable -/

/-- `headStep`: emit `1^N` and the variable `x = t3`, push the frame `(N, K)`, enter `cont`. -/
theorem exec_headStep (st : St) :
    ∃ st', headStep.Exec (4 * st.reg rN + 4 * st.reg t3 + 10) st st' ∧
      st'.out = st.out ++ List.replicate (st.reg rN) true ++ (Term.var (st.reg t3)).encode ∧
      st'.stk sDump = st.reg rN :: st.reg rK :: st.stk sDump ∧
      st'.stk sArgs = st.stk sArgs ∧ st'.mem = st.mem ∧
      st'.reg rN = 0 ∧ st'.reg rMODE = 0 ∧
      (∀ r, r ∉ [t3, t6, rN, rMODE] → st'.reg r = st.reg r) := by
  obtain ⟨A, hA, hAo, hA6, hAf⟩ := exec_outOnes t6 (st.reg rN) (st.setReg t6 (st.reg rN)) (by simp)
  set B : St := { { A with out := A.out ++ [false] } with out := A.out ++ [false] ++ [false] }
  obtain ⟨C, hC, hCo, hC3, hCf⟩ := exec_outOnes t3 (st.reg t3) B
    (by have := hAf.1 t3 (by simp); simp [B] at this ⊢; omega)
  refine ⟨_, (Exec.cons (by simp) (exec_mov st t6 rN) (Exec.cons (by simp) hA
    (Exec.cons (by simp) (exec_out _ false) (Exec.cons (by simp) (exec_out _ false)
    (Exec.cons (by simp) hC (Exec.cons (by simp) (exec_out _ false)
    (Exec.cons (by simp) (exec_push _ sDump rK) (Exec.cons (by simp) (exec_push _ sDump rN)
    (Exec.cons (by simp) (exec_clr _ rN) (Exec.seqs_one (exec_clr _ rMODE))))))))))).cast
    (by omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hCo, B, hAo, Term.encode, encodeNat_eq]
  · have hK := hCf.1 rK (by simp); have hN := hCf.1 rN (by simp)
    have hK' := hAf.1 rK (by simp); have hN' := hAf.1 rN (by simp)
    simp [B] at hK hN hK' hN' ⊢
    rw [hCf.2.2, hK, hN, hK', hN']
    simp [B, hAf.2.2]
  · simp [hCf.2.2, B, hAf.2.2]
  · simp [hCf.2.1, B, hAf.2.1]
  · simp
  · simp
  · intro r hr
    simp at hr
    obtain ⟨h1, h2, h3, h4⟩ := hr
    have := hCf.1 r (by simpa using h1)
    have := hAf.1 r (by simpa using h2)
    simp [B] at *
    simp [*]

/-! ### Walking an environment -/

theorem EnvAt.nil_ptr {mem : List Nat} {t : Term} {q : Nat} (h : EnvAt mem t q []) : q = 0 := by
  cases h; rfl

theorem EnvAt.next {mem : List Nat} {t : Term} {q : Nat} {x : Entry} {e : List Entry}
    (h : EnvAt mem t q (x :: e)) :
    0 < q ∧ q + 3 < mem.length ∧ EnvAt mem t (mem[q + 3]?.getD 0) e := by
  cases h with
  | lvl hq hl _ _ h3 he => exact ⟨hq, hl, h3 ▸ he⟩
  | clo hq hl _ _ _ _ _ h3 he => exact ⟨hq, hl, h3 ▸ he⟩

/-- `guard`: `t6 := [t3 ≠ 0 ∧ t5 ≠ 0]`. -/
theorem exec_guard (st : St) :
    ∃ n st', guard.Exec n st st' ∧
      st'.reg t6 = (if st.reg t3 ≠ 0 ∧ st.reg t5 ≠ 0 then 1 else 0) ∧
      Frame [t6] st st' ∧ st'.out = st.out ∧ n ≤ 7 := by
  by_cases h3 : st.reg t3 = 0
  · exact ⟨_, _, (exec_clr st t6).seq (Stmt.Exec.ifZero_true (by simpa using h3) (.nop _)),
      by simp [h3], Frame.setReg (by simp) _, by simp, by omega⟩
  · by_cases h5 : st.reg t5 = 0
    · exact ⟨_, _, (exec_clr st t6).seq (Stmt.Exec.ifZero_false (by simpa using h3)
        (Stmt.Exec.ifZero_true (by simpa using h5) (.nop _))), by simp [h5],
        Frame.setReg (by simp) _, by simp, by omega⟩
    · refine ⟨_, _, (exec_clr st t6).seq (Stmt.Exec.ifZero_false (by simpa using h3)
        (Stmt.Exec.ifZero_false (by simpa using h5) (exec_one _ t6))), by simp [h3, h5], ?_,
        by simp, by omega⟩
      exact (Frame.setReg (by simp) _).trans (Frame.setReg (by simp) _)

/-- Walk `j` records down the environment at `t5`, counting `t3` down. -/
theorem exec_walk {t : Term} : ∀ (e : List Entry) (j : Nat) (st : St),
    EnvAt st.mem t (st.reg t5) e → st.reg t3 = j →
    st.reg t6 = (if j ≠ 0 ∧ st.reg t5 ≠ 0 then 1 else 0) →
    ∃ n st', (Stmt.whilePos t6 walkBody).Exec n st st' ∧
      EnvAt st'.mem t (st'.reg t5) (e.drop (min j e.length)) ∧
      st'.reg t3 = j - min j e.length ∧ Frame [t3, t5, t6, t7] st st' ∧ st'.out = st.out ∧
      n ≤ 15 * j + 1
  | [], j, st, he, h3, h6 => by
    have := he.nil_ptr
    refine ⟨1, st, .whilePos_zero (by simp [h6, this]), by simpa using he, by simp [h3],
      Frame.refl _ _, rfl, by omega⟩
  | x :: e, j, st, he, h3, h6 => by
    obtain ⟨hq, hl, hn⟩ := he.next
    cases j with
    | zero =>
      exact ⟨1, st, .whilePos_zero (by simp [h6]), by simpa using he, by simp [h3],
        Frame.refl _ _, rfl, by omega⟩
    | succ j =>
      -- one iteration: t7 := q + 3; t5 := next; t3 := j; guard
      set A : St := (((((st.setReg t7 (st.reg t5)).setReg t7 (st.reg t5 + 1)).setReg t7
        (st.reg t5 + 1 + 1)).setReg t7 (st.reg t5 + 1 + 1 + 1)).setReg t5
        (st.mem[st.reg t5 + 3]?.getD 0)).setReg t3 j with hA
      obtain ⟨ng, B, hg, hg6, hgf, hgo, hgn⟩ := exec_guard A
      have hBmem : B.mem = st.mem := by rw [hgf.2.1]; simp [A]
      have hB5 : B.reg t5 = st.mem[st.reg t5 + 3]?.getD 0 := by
        rw [hgf.1 t5 (by simp)]; simp [A]
      have hB3 : B.reg t3 = j := by rw [hgf.1 t3 (by simp)]; simp [A]
      have hbody : walkBody.Exec (6 + ng) st B := by
        have := Exec.cons (by simp) (exec_mov st t7 t5) (Exec.cons (by simp) (exec_inc _ t7)
          (Exec.cons (by simp) (exec_inc _ t7) (Exec.cons (by simp) (exec_inc _ t7)
          (Exec.cons (by simp) (exec_load _ t5 t7) (Exec.cons (by simp) (exec_dec _ t3)
          (Exec.seqs_one (s := guard) (by simpa [A, Nat.add_assoc, h3] using hg)))))))
        exact this.cast (by omega)
      obtain ⟨n, C, hw, hCe, hC3, hCf, hCo, hCn⟩ := exec_walk e j B
        (by rw [hBmem, hB5]; exact hn) hB3 (by rw [hg6, hB5]; simp [A])
      have h6' : st.reg t6 ≠ 0 := by
        rw [h6, if_pos ⟨by omega, by omega⟩]; decide
      refine ⟨_, C, Stmt.Exec.whilePos_step h6' hbody hw, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [Nat.succ_min_succ] using hCe
      · rw [hC3]; simp [Nat.succ_min_succ]
      · refine ⟨fun r hr => ?_, by rw [hCf.2.1, hBmem], by rw [hCf.2.2, hgf.2.2]; simp [A]⟩
        rw [hCf.1 r hr, hgf.1 r (fun h => hr (by simp at h; simp [h]))]
        simp at hr
        obtain ⟨h1, h2, h3, h4⟩ := hr
        simp [A, h1, h2, h4]
      · rw [hCo, hgo]; simp [A]
      · omega

end RAM
end LO
end LambdaEval
