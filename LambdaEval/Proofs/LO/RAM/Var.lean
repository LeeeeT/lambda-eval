import LambdaEval.Proofs.LO.RAM.Step

/-!
# The Variable Step in RAM

`varStep` reads the index `i`, walks `min i |env|` records, and then (`varLookup`) either emits
a free variable, emits a bound level, or jumps into a closure.
-/

namespace LambdaEval
namespace LO
namespace RAM

open TM Stmt

attribute [local simp] rRUN rMODE rC rE rK rN rHP t0 t1 t2 t3 t4 t5 t6 t7 sArgs sDump
  Function.update_apply NR NS

theorem exec_readIdx (st : St) (i : Nat) (hb : BitsAt st.mem (st.reg rC) (Term.var i).encode) :
    ∃ n st', readIdx.Exec n st st' ∧ st'.reg t3 = i ∧ Frame [t2, t3, t4] st st' ∧
      st'.out = st.out ∧ n ≤ 5 * i + 12 := by
  simp only [Term.encode, encodeNat_eq, List.cons_append, BitsAt.cons] at hb
  obtain ⟨-, -, hb⟩ := hb
  obtain ⟨X, hX, hX2, hX3, hX4, hXf, hXo⟩ : ∃ X : St, (∀ n Y,
      (Stmt.whilePos t4 (seqs [inc t3, load t4 t2, inc t2])).Exec n X Y →
        readIdx.Exec (n + 6) st Y) ∧
      X.reg t2 = st.reg rC + 1 + 1 + 1 ∧ X.reg t3 = 0 ∧
      X.reg t4 = st.mem[st.reg rC + 1 + 1]?.getD 0 ∧ Frame [t2, t3, t4] st X ∧ X.out = st.out :=
    ⟨_, fun n Y h => (Exec.cons (by simp) (exec_mov st t2 rC) (Exec.cons (by simp) (exec_inc _ t2)
      (Exec.cons (by simp) (exec_inc _ t2) (Exec.cons (by simp) (exec_clr _ t3)
      (Exec.cons (by simp) (exec_load _ t4 t2) (Exec.cons (by simp) (exec_inc _ t2)
      (Exec.seqs_one h))))))).cast (by omega),
      by simp, by simp, by simp, ⟨fun r hr => by simp at hr; simp [hr], by simp, by simp⟩, by simp⟩
  have hXm : X.mem = st.mem := hXf.2.1
  cases i with
  | zero =>
    have hz := (BitsAt.head (by simpa using hb) : st.mem[st.reg rC + 1 + 1]?.getD 0 = bitVal false)
    exact ⟨_, X, hX 1 X (.whilePos_zero (by rw [hX4, hz]; rfl)), hX3, hXf, hXo, by omega⟩
  | succ j =>
    rw [List.replicate_succ, List.cons_append, BitsAt.cons] at hb
    obtain ⟨h1, hb⟩ := hb
    obtain ⟨Y, hY, hY3, -, hYo, hYf⟩ := exec_countOnes j X (by rw [hX4, h1]; rfl)
      (by rw [hXm, hX2]; exact hb)
    exact ⟨_, Y, hX _ Y hY, by rw [hY3, hX3]; omega, hXf.trans hYf, hYo.trans hXo, by omega⟩

/-- Dispatch from `body` into `varStep`. -/
theorem exec_dispatch_var (st : St) (hmode : st.reg rMODE = 1)
    (h0 : st.mem[st.reg rC]?.getD 0 = 0) (h1 : st.mem[st.reg rC + 1]?.getD 0 = 0) :
    ∃ X : St, (∀ n Y, varStep.Exec n X Y → body.Exec (n + 8) st Y) ∧ Frame [t0, t1] st X ∧
      X.out = st.out :=
  ⟨_, fun n Y h => (Stmt.Exec.ifZero_false (by simp [hmode])
    (Exec.cons (by simp) (exec_load st t0 rC) (Exec.seqs_one
      (Stmt.Exec.ifZero_true (by simpa using h0)
        (Exec.cons (by simp) (exec_mov _ t1 rC) (Exec.cons (by simp) (exec_inc _ t1)
        (Exec.cons (by simp) (exec_load _ t0 t1) (Exec.seqs_one
          (Stmt.Exec.ifZero_true (by simpa using h1) h))))))))).cast (by omega),
    ⟨fun r hr => by simp at hr; simp [hr], by simp, by simp⟩, by simp⟩

/-- Everything before `varLookup`: dispatch, read the index, walk the environment. -/
theorem exec_varFront {t : Term} {i : Nat} {env : List Entry} {stack : List Clos} {k : Nat}
    {D : List (List Clos × Nat)} {st : St} (h : Rep t (.eval (.var i) env stack k D) st) :
    ∃ W m, (∀ n Y, varLookup.Exec n W Y → body.Exec (n + m) st Y) ∧ m ≤ 20 * i + 30 ∧
      W.reg t3 = i - min i env.length ∧
      EnvAt W.mem t (W.reg t5) (env.drop (min i env.length)) ∧
      Frame [t0, t1, t2, t3, t4, t5, t6, t7] st W ∧ W.out = st.out := by
  obtain ⟨hl, hrun, hmode, hc, he, hk, hn, xs, ys, hA, hcl, hd⟩ := h
  have hb := hl.bitsAt hc
  have h0 : st.mem[st.reg rC]?.getD 0 = 0 := hb.head
  have h1 : st.mem[st.reg rC + 1]?.getD 0 = 0 := hb.second
  obtain ⟨X, hX, hXf, hXo⟩ := exec_dispatch_var st hmode h0 h1
  have hXC : X.reg rC = st.reg rC := hXf.1 rC (by decide)
  obtain ⟨n1, A, hA1, hA3, hAf, hAo, hn1⟩ := exec_readIdx X i (by rw [hXf.2.1, hXC]; exact hb)
  obtain ⟨n2, C, hC, hC6, hCf, hCo, hn2⟩ := exec_guard (A.setReg t5 (A.reg rE))
  have hAE : A.reg rE = st.reg rE := (hAf.1 rE (by decide)).trans (hXf.1 rE (by decide))
  have hC3 : C.reg t3 = i := by rw [hCf.1 t3 (by decide)]; simpa using hA3
  have hC5 : C.reg t5 = st.reg rE := by rw [hCf.1 t5 (by decide)]; simpa using hAE
  have hCm : C.mem = st.mem := by rw [hCf.2.1]; simp [hAf.2.1, hXf.2.1]
  obtain ⟨n3, W, hW, hWe, hW3, hWf, hWo, hn3⟩ := exec_walk env i C (by rw [hCm, hC5]; exact he)
    hC3 (by rw [hC6]; simp [hA3, hAE, hC5])
  refine ⟨W, n1 + (1 + (n2 + n3)) + 8, fun n Y hy => (hX _ _ (Exec.cons (by simp) hA1
    (Exec.cons (by simp) (exec_mov A t5 rE) (Exec.cons (by simp) hC (Exec.cons (by simp) hW
      (Exec.seqs_one hy)))))).cast (by omega), by omega, hW3, hWe, ?_, ?_⟩
  · have F := (hXf.mono (rs' := [t0, t1, t2, t3, t4, t5, t6, t7]) (by decide)).trans
      ((hAf.mono (by decide)).trans ((Frame.setReg (by decide) _).trans
        ((hCf.mono (by decide)).trans (hWf.mono (by decide)))))
    exact F
  · rw [hWo, hCo]; simp [hAo, hXo]

/-! ### The three lookup outcomes -/

theorem exec_lookup_free (W : St) (h5 : W.reg t5 = 0) :
    ∃ n W', varLookup.Exec n W W' ∧
      W'.out = W.out ++ List.replicate (W.reg rN) true ++
        (Term.var (W.reg t3 + W.reg rK)).encode ∧
      W'.stk sDump = W.reg rN :: W.reg rK :: W.stk sDump ∧ W'.stk sArgs = W.stk sArgs ∧
      W'.mem = W.mem ∧ W'.reg rN = 0 ∧ W'.reg rMODE = 0 ∧ W'.reg rRUN = W.reg rRUN ∧
      W'.reg rHP = W.reg rHP ∧ n ≤ 8 * W.reg rK + 4 * W.reg rN + 4 * W.reg t3 + 16 := by
  obtain ⟨B, hB, hB3, hBo, hBf⟩ := exec_addLoop (W.reg rK) (W.setReg t0 (W.reg rK)) (by simp)
  obtain ⟨C, hC, hCo, hCd, hCa, hCm, hCn, hCmode, hCr⟩ := exec_headStep B
  have hBN : B.reg rN = W.reg rN := by rw [hBf.1 rN (by decide)]; simp
  have hBK : B.reg rK = W.reg rK := by rw [hBf.1 rK (by decide)]; simp
  have hBR : B.reg rRUN = W.reg rRUN := by rw [hBf.1 rRUN (by decide)]; simp
  have hBH : B.reg rHP = W.reg rHP := by rw [hBf.1 rHP (by decide)]; simp
  simp at hB3
  refine ⟨_, C, Stmt.Exec.ifZero_true (by simpa using h5) (Exec.cons (by simp) (exec_mov W t0 rK)
    (Exec.cons (by simp) hB (Exec.seqs_one hC))), ?_, ?_, ?_, ?_, hCn, hCmode, ?_, ?_, ?_⟩
  · rw [hCo, hBo, hBN, hB3]; simp
  · rw [hCd, hBN, hBK, hBf.2.2]; simp
  · rw [hCa, hBf.2.2]; simp
  · rw [hCm, hBf.2.1]; simp
  · rw [hCr rRUN (by decide), hBR]
  · rw [hCr rHP (by decide), hBH]
  · rw [hBN, hB3]; simp; omega

theorem exec_lookup_lvl (W : St) (h5 : W.reg t5 ≠ 0) (h0 : W.mem[W.reg t5]?.getD 0 = 0) {l : Nat}
    (hl : W.mem[W.reg t5 + 1]?.getD 0 = l) :
    ∃ n W', varLookup.Exec n W W' ∧
      W'.out = W.out ++ List.replicate (W.reg rN) true ++
        (Term.var (W.reg rK - 1 - l)).encode ∧
      W'.stk sDump = W.reg rN :: W.reg rK :: W.stk sDump ∧ W'.stk sArgs = W.stk sArgs ∧
      W'.mem = W.mem ∧ W'.reg rN = 0 ∧ W'.reg rMODE = 0 ∧ W'.reg rRUN = W.reg rRUN ∧
      W'.reg rHP = W.reg rHP ∧ n ≤ 4 * l + 4 * W.reg rN + 4 * (W.reg rK - 1 - l) + 30 := by
  obtain ⟨X, hX, hX3, hX6, hXf, hXo⟩ : ∃ X : St, (∀ n Y,
      (seqs [.whilePos t6 (.seq (dec t3) (dec t6)), headStep]).Exec n X Y →
        varLookup.Exec (n + 9) W Y) ∧
      X.reg t3 = W.reg rK - 1 ∧ X.reg t6 = l ∧ Frame [t3, t6, t7] W X ∧ X.out = W.out :=
    ⟨_, fun n Y h => (Stmt.Exec.ifZero_false (by simpa using h5)
      (Exec.cons (by simp) (exec_load W t6 t5) (Exec.seqs_one
        (Stmt.Exec.ifZero_true (by simpa using h0)
          (Exec.cons (by simp) (exec_mov _ t7 t5) (Exec.cons (by simp) (exec_inc _ t7)
          (Exec.cons (by simp) (exec_load _ t6 t7) (Exec.cons (by simp) (exec_mov _ t3 rK)
          (Exec.cons (by simp) (exec_dec _ t3) h))))))))).cast (by omega),
      by simp, by simp [hl], ⟨fun r hr => by simp at hr; simp [hr], by simp, by simp⟩, by simp⟩
  obtain ⟨B, hB, hB3, hBo, hBf⟩ := exec_subLoop l X hX6
  obtain ⟨C, hC, hCo, hCd, hCa, hCm, hCn, hCmode, hCr⟩ := exec_headStep B
  have F := (hXf.mono (rs' := [t3, t6, t7]) (by decide)).trans (hBf.mono (by decide))
  have hBN : B.reg rN = W.reg rN := F.1 rN (by decide)
  have hBK : B.reg rK = W.reg rK := F.1 rK (by decide)
  refine ⟨_, C, hX _ _ (Exec.cons (by simp) hB (Exec.seqs_one hC)), ?_, ?_, ?_, ?_, hCn, hCmode,
    ?_, ?_, ?_⟩
  · rw [hCo, hBo, hXo, hBN, hB3, hX3]
  · rw [hCd, hBN, hBK, F.2.2]
  · rw [hCa, F.2.2]
  · rw [hCm, F.2.1]
  · rw [hCr rRUN (by decide), F.1 rRUN (by decide)]
  · rw [hCr rHP (by decide), F.1 rHP (by decide)]
  · rw [hBN, hB3, hX3]; omega

theorem exec_lookup_clo (W : St) (h5 : W.reg t5 ≠ 0) (h0 : W.mem[W.reg t5]?.getD 0 = 1) :
    ∃ n W', varLookup.Exec n W W' ∧ W'.reg rC = W.mem[W.reg t5 + 1]?.getD 0 ∧
      W'.reg rE = W.mem[W.reg t5 + 1 + 1]?.getD 0 ∧ Frame [rC, rE, t6, t7] W W' ∧
      W'.out = W.out ∧ n ≤ 12 :=
  ⟨_, _, Stmt.Exec.ifZero_false (by simpa using h5)
    (Exec.cons (by simp) (exec_load W t6 t5) (Exec.seqs_one
      (Stmt.Exec.ifZero_false (by simp [h0])
        (Exec.cons (by simp) (exec_mov _ t7 t5) (Exec.cons (by simp) (exec_inc _ t7)
        (Exec.cons (by simp) (exec_load _ rC t7) (Exec.cons (by simp) (exec_inc _ t7)
        (Exec.seqs_one (exec_load _ rE t7))))))))),
    by simp, by simp, ⟨fun r hr => by simp at hr; simp [hr], by simp, by simp⟩, by simp, by omega⟩

/-! ### The three variable steps -/

theorem sim_var_free {t : Term} {i : Nat} {env : List Entry} {stack : List Clos} {k : Nat}
    {D : List (List Clos × Nat)} {st : St} (h : Rep t (.eval (.var i) env stack k D) st)
    (hi : env[i]? = none) :
    ∃ n st', body.Exec n st st' ∧ Rep t (.cont ((stack, k) :: D)) st' ∧
      st'.out = st.out ++ (List.replicate stack.length true ++
        (Term.var (freeIdx k env.length i)).encode) ∧
      n ≤ 24 * i + 8 * k + 4 * stack.length + 46 := by
  obtain ⟨W, m, hWc, hm, hW3, hWe, hWf, hWo⟩ := exec_varFront h
  obtain ⟨hl, hrun, hmode, hc, he, hk, hn, xs, ys, hA, hcl, hd⟩ := h
  have hlen : env.length ≤ i := by simpa using hi
  rw [Nat.min_eq_right hlen, List.drop_length] at hWe
  rw [Nat.min_eq_right hlen] at hW3
  obtain ⟨n, W', hL, hLo, hLd, hLa, hLm, hLn, hLmode, hLrun, hLhp, hLc⟩ :=
    exec_lookup_free W hWe.nil_ptr
  have hWN : W.reg rN = stack.length := (hWf.1 rN (by decide)).trans hn
  have hWK : W.reg rK = k := (hWf.1 rK (by decide)).trans hk
  refine ⟨_, W', hWc _ _ hL, ?_, ?_, ?_⟩
  · simp only [Rep]
    refine ⟨Layout.of_eq hl (by rw [hLm, hWf.2.1]) (by rw [hLhp, hWf.1 rHP (by decide)]),
      by rw [hLrun, hWf.1 rRUN (by decide), hrun], hLmode, ?_⟩
    rw [hLa, hLd, hLm, hWf.2.1, hWf.2.2, hA, hWN, hWK]
    exact .cons hcl hd
  · rw [hLo, hWo, hWN, hWK, hW3, freeIdx, List.append_assoc]
  · rw [hWN, hWK, hW3] at hLc; omega

theorem sim_var_lvl {t : Term} {i l : Nat} {env : List Entry} {stack : List Clos} {k : Nat}
    {D : List (List Clos × Nat)} {st : St} (h : Rep t (.eval (.var i) env stack k D) st)
    (hi : env[i]? = some (.lvl l)) :
    ∃ n st', body.Exec n st st' ∧ Rep t (.cont ((stack, k) :: D)) st' ∧
      st'.out = st.out ++ (List.replicate stack.length true ++ (Term.var (lvlIdx k l)).encode) ∧
      n ≤ 20 * i + 4 * l + 4 * k + 4 * stack.length + 60 := by
  obtain ⟨W, m, hWc, hm, hW3, hWe, hWf, hWo⟩ := exec_varFront h
  obtain ⟨hl, hrun, hmode, hc, he, hk, hn, xs, ys, hA, hcl, hd⟩ := h
  have hlt : i < env.length := by
    rcases Nat.lt_or_ge i env.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none_iff.mpr h'] at hi; cases hi
  rw [List.getElem?_eq_getElem hlt] at hi
  rw [Nat.min_eq_left hlt.le, List.drop_eq_getElem_cons hlt, Option.some.inj hi] at hWe
  generalize hq : W.reg t5 = q at hWe
  cases hWe with
  | lvl hq0 _ h0 h1 _ _ =>
  obtain ⟨n, W', hL, hLo, hLd, hLa, hLm, hLn, hLmode, hLrun, hLhp, hLc⟩ :=
    exec_lookup_lvl W (l := l) (by omega) (by rw [hq]; exact h0) (by rw [hq]; exact h1)
  have hWN : W.reg rN = stack.length := (hWf.1 rN (by decide)).trans hn
  have hWK : W.reg rK = k := (hWf.1 rK (by decide)).trans hk
  refine ⟨_, W', hWc _ _ hL, ?_, ?_, ?_⟩
  · simp only [Rep]
    refine ⟨Layout.of_eq hl (by rw [hLm, hWf.2.1]) (by rw [hLhp, hWf.1 rHP (by decide)]),
      by rw [hLrun, hWf.1 rRUN (by decide), hrun], hLmode, ?_⟩
    rw [hLa, hLd, hLm, hWf.2.1, hWf.2.2, hA, hWN, hWK]
    exact .cons hcl hd
  · rw [hLo, hWo, hWN, hWK, lvlIdx, List.append_assoc]
  · rw [hWN, hWK] at hLc; omega

theorem sim_var_clo {t c : Term} {i : Nat} {e env : List Entry} {stack : List Clos} {k : Nat}
    {D : List (List Clos × Nat)} {st : St} (h : Rep t (.eval (.var i) env stack k D) st)
    (hi : env[i]? = some (.clo c e)) :
    ∃ n st', body.Exec n st st' ∧ Rep t (.eval c e stack k D) st' ∧ st'.out = st.out ∧
      n ≤ 20 * i + 42 := by
  obtain ⟨W, m, hWc, hm, hW3, hWe, hWf, hWo⟩ := exec_varFront h
  obtain ⟨hl, hrun, hmode, hc, he, hk, hn, xs, ys, hA, hcl, hd⟩ := h
  have hlt : i < env.length := by
    rcases Nat.lt_or_ge i env.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none_iff.mpr h'] at hi; cases hi
  rw [List.getElem?_eq_getElem hlt] at hi
  rw [Nat.min_eq_left hlt.le, List.drop_eq_getElem_cons hlt, Option.some.inj hi] at hWe
  generalize hq : W.reg t5 = q at hWe
  cases hWe with
  | clo hq0 _ h0 h1 hcode h2 hce _ _ =>
  obtain ⟨n, W', hL, hLC, hLE, hLf, hLo, hLc⟩ :=
    exec_lookup_clo W (by omega) (by rw [hq]; exact h0)
  have F := (hWf.mono (rs' := [t0, t1, t2, t3, t4, t5, t6, t7, rC, rE]) (by decide)).trans
    (hLf.mono (by decide))
  refine ⟨_, W', hWc _ _ hL, ?_, by rw [hLo, hWo], by omega⟩
  simp only [Rep]
  refine ⟨Layout.of_eq hl F.2.1 (F.1 rHP (by decide)), by rw [F.1 rRUN (by decide), hrun],
    by rw [F.1 rMODE (by decide), hmode], ?_, ?_, by rw [F.1 rK (by decide), hk],
    by rw [F.1 rN (by decide), hn], xs, ys, by rw [F.2.2, hA], by rw [F.2.1]; exact hcl,
    by rw [F.2.1, F.2.2]; exact hd⟩
  · rw [hLC, hq, h1]; exact hcode
  · rw [hLE, hq, F.2.1, ← hWf.2.1]; simpa using hce.ext (MemExt.refl _) |> fun x => by
      simpa [Nat.add_assoc] using (h2 ▸ x)

end RAM
end LO
end LambdaEval
