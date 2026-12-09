import LambdaEval.Proofs.TM.FlatRAM

/-!
# Unbounded `FlatRAM` Execution and a Universal Work Bound

`Steps prog n c c'` is plain `n`-step execution (no work bound), and `Stmt.Exec` its structured
counterpart, with the same composition rules as `Stmt.Runs`. Since every instruction raises
values, memory length and stack lengths by at most one, any run of `n` steps from the initial
state stays within work bound `workW n`, so `Stmt.Exec` from the initial state yields
`Stmt.Runs` (`Stmt.Exec.toRuns`).
-/

namespace LambdaEval
namespace TM

/-- `n` steps of `ramStep` from `c₁` to `c₂`. -/
inductive Steps {R S : Nat} (prog : List (Instr R S)) : Nat → RAMCfg R S → RAMCfg R S → Prop where
  | refl (c : RAMCfg R S) : Steps prog 0 c c
  | step {n : Nat} {c₁ c₂ c₃ : RAMCfg R S} :
      ramStep prog c₁ = some c₂ → Steps prog n c₂ c₃ → Steps prog (n + 1) c₁ c₃

theorem Steps.trans {R S : Nat} {prog : List (Instr R S)} {n₁ n₂ : Nat} {c₁ c₂ c₃ : RAMCfg R S}
    (h₁ : Steps prog n₁ c₁ c₂) (h₂ : Steps prog n₂ c₂ c₃) : Steps prog (n₁ + n₂) c₁ c₃ := by
  induction h₁ with
  | refl => simpa using h₂
  | step hs _ ih => rw [Nat.succ_add]; exact .step hs (ih h₂)

private theorem execInstr_reloc' {R S : Nat} (off pc : Nat) (st : RAMState R S) (i : Instr R S) :
    execInstr (pc + off) st (i.reloc off) = ((execInstr pc st i).1 + off, (execInstr pc st i).2) := by
  cases i with
  | jz r t =>
    simp only [Instr.reloc, execInstr]
    split
    · rfl
    · simp only [Prod.mk.injEq, and_true]; omega
  | jmp t => rfl
  | stkPop s dst ok =>
    simp only [Instr.reloc, execInstr]
    cases st.stk s <;> simp <;> omega
  | inPop bit ok =>
    simp only [Instr.reloc, execInstr]
    cases st.inp <;> simp <;> omega
  | _ => simp [Instr.reloc, execInstr]; omega

theorem Steps.embed {R S : Nat} {pre p post : List (Instr R S)} {n : Nat} {c₁ c₂ : RAMCfg R S}
    (h : Steps p n c₁ c₂) :
    Steps (pre ++ p.map (Instr.reloc pre.length) ++ post) n
      ⟨c₁.pc + pre.length, c₁.st⟩ ⟨c₂.pc + pre.length, c₂.st⟩ := by
  induction h with
  | refl => exact .refl _
  | @step m a b c hs _ ih =>
    unfold ramStep at hs
    cases hp : p[a.pc]? with
    | none => rw [hp] at hs; cases hs
    | some instr =>
      rw [hp] at hs
      simp only [Option.some.injEq] at hs
      have hlt : a.pc < p.length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hp; cases hp
      have hget : (pre ++ p.map (Instr.reloc pre.length) ++ post)[a.pc + pre.length]? =
          some (instr.reloc pre.length) := by
        rw [List.append_assoc, List.getElem?_append_right (by omega)]
        rw [Nat.add_sub_cancel, List.getElem?_append_left (by simp [hlt]), List.getElem?_map, hp]
        rfl
      refine .step ?_ ih
      unfold ramStep
      rw [hget]
      dsimp only
      rw [execInstr_reloc', ← hs]

/-! ### Structured execution -/

/-- Runs `s.compile` from its entry to its exit in `n` steps. -/
def Stmt.Exec {R S : Nat} (s : Stmt R S) (n : Nat) (st₁ st₂ : RAMState R S) : Prop :=
  Steps s.compile n ⟨0, st₁⟩ ⟨s.compile.length, st₂⟩

theorem Stmt.Exec.nop {R S : Nat} (st : RAMState R S) : (Stmt.nop : Stmt R S).Exec 0 st st :=
  .refl _

theorem Stmt.Exec.single {R S : Nat} {i : Instr R S} {st st' : RAMState R S}
    (heq : execInstr 0 st i = (1, st')) : (Stmt.single i).Exec 1 st st' := by
  refine .step ?_ (.refl _)
  unfold ramStep Stmt.compile
  simp [heq]

theorem Stmt.Exec.seq {R S : Nat} {s₁ s₂ : Stmt R S} {n₁ n₂ : Nat} {st₁ st₂ st₃ : RAMState R S}
    (h₁ : s₁.Exec n₁ st₁ st₂) (h₂ : s₂.Exec n₂ st₂ st₃) :
    (Stmt.seq s₁ s₂).Exec (n₁ + n₂) st₁ st₃ := by
  unfold Stmt.Exec Stmt.compile
  have hreloc0 : s₁.compile.map (Instr.reloc 0) = s₁.compile := by
    induction s₁.compile with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, ih]
      cases x <;> simp [Instr.reloc]
  have h1' := h₁.embed (pre := []) (post := s₂.compile.map (Instr.reloc s₁.compile.length))
  simp only [List.nil_append, List.length_nil, hreloc0, Nat.add_zero] at h1'
  have h2' := h₂.embed (pre := s₁.compile) (post := [])
  simp only [List.append_nil, Nat.zero_add] at h2'
  have hlen : (s₁.compile ++ s₂.compile.map (Instr.reloc s₁.compile.length)).length =
      s₂.compile.length + s₁.compile.length := by simp [Nat.add_comm]
  rw [hlen]
  exact h1'.trans h2'

theorem Stmt.Exec.ifZero_true {R S : Nat} {r : Fin R} {sThen sElse : Stmt R S} {n : Nat}
    {st₁ st₂ : RAMState R S} (hz : st₁.reg r = 0) (hT : sThen.Exec n st₁ st₂) :
    (Stmt.ifZero r sThen sElse).Exec (n + 1) st₁ st₂ := by
  unfold Stmt.Exec Stmt.compile
  set pE := sElse.compile
  set pT := sThen.compile
  set pre := [.jz r (pE.length + 2)] ++ pE.map (Instr.reloc 1) ++ [.jmp (pE.length + pT.length + 2)]
  have hpre_len : pre.length = pE.length + 2 := by simp [pre]
  have hstep : ramStep (pre ++ pT.map (Instr.reloc (pE.length + 2))) ⟨0, st₁⟩ =
      some ⟨pE.length + 2, st₁⟩ := by
    unfold ramStep; simp [pre, execInstr, hz]
  have hem := hT.embed (pre := pre) (post := [])
  simp only [List.append_nil, Nat.zero_add, hpre_len] at hem
  have hlen : (pre ++ pT.map (Instr.reloc (pE.length + 2))).length = pT.length + (pE.length + 2) := by
    simp [hpre_len, Nat.add_comm]
  rw [hlen]
  exact .step hstep hem

theorem Stmt.Exec.ifZero_false {R S : Nat} {r : Fin R} {sThen sElse : Stmt R S} {n : Nat}
    {st₁ st₂ : RAMState R S} (hnz : st₁.reg r ≠ 0) (hE : sElse.Exec n st₁ st₂) :
    (Stmt.ifZero r sThen sElse).Exec (n + 2) st₁ st₂ := by
  unfold Stmt.Exec Stmt.compile
  set pE := sElse.compile
  set pT := sThen.compile
  set post := [.jmp (pE.length + pT.length + 2)] ++ pT.map (Instr.reloc (pE.length + 2))
  set full := [.jz r (pE.length + 2)] ++ pE.map (Instr.reloc 1) ++ post
  have hstep0 : ramStep full ⟨0, st₁⟩ = some ⟨1, st₁⟩ := by
    unfold ramStep; simp [full, execInstr, hnz]
  have hem : Steps full n ⟨0 + 1, st₁⟩ ⟨pE.length + 1, st₂⟩ :=
    hE.embed (pre := [.jz r (pE.length + 2)]) (post := post)
  have hlen : full.length = pE.length + pT.length + 2 := by
    simp [full, post]; omega
  have hget_jmp : full[pE.length + 1]? = some (.jmp (pE.length + pT.length + 2)) := by
    have h1 : ([Instr.jz r (pE.length + 2)] ++ pE.map (Instr.reloc 1)).length = pE.length + 1 := by
      simp
    simp only [full]
    rw [List.getElem?_append_right (by omega), h1, Nat.sub_self]
    rfl
  have hstep_end : ramStep full ⟨pE.length + 1, st₂⟩ = some ⟨full.length, st₂⟩ := by
    unfold ramStep; rw [hget_jmp, hlen]; rfl
  have hfull_eq : [.jz r (pE.length + 2)] ++ pE.map (Instr.reloc 1) ++
      [.jmp (pE.length + pT.length + 2)] ++ pT.map (Instr.reloc (pE.length + 2)) = full := by
    simp [full, post, List.append_assoc]
  rw [hfull_eq]
  exact .step hstep0 (hem.trans (.step hstep_end (.refl _)))

theorem Stmt.Exec.whilePos_zero {R S : Nat} {r : Fin R} {body : Stmt R S} {st : RAMState R S}
    (hz : st.reg r = 0) : (Stmt.whilePos r body).Exec 1 st st := by
  unfold Stmt.Exec Stmt.compile
  set pB := body.compile
  have hlen : ([Instr.jz r (pB.length + 2)] ++ pB.map (Instr.reloc 1) ++ [Instr.jmp 0]).length =
      pB.length + 2 := by simp
  rw [hlen]
  refine .step ?_ (.refl _)
  unfold ramStep; simp [execInstr, hz]

theorem Stmt.Exec.whilePos_step {R S : Nat} {r : Fin R} {body : Stmt R S} {n₁ n₂ : Nat}
    {st₁ st₂ st₃ : RAMState R S} (hnz : st₁.reg r ≠ 0) (hB : body.Exec n₁ st₁ st₂)
    (hRest : (Stmt.whilePos r body).Exec n₂ st₂ st₃) :
    (Stmt.whilePos r body).Exec (n₁ + 2 + n₂) st₁ st₃ := by
  unfold Stmt.Exec Stmt.compile at hRest ⊢
  set pB := body.compile
  set full := [Instr.jz r (pB.length + 2)] ++ pB.map (Instr.reloc 1) ++ [Instr.jmp 0]
  have hstep0 : ramStep full ⟨0, st₁⟩ = some ⟨1, st₁⟩ := by
    unfold ramStep; simp [full, execInstr, hnz]
  have hem : Steps full n₁ ⟨0 + 1, st₁⟩ ⟨pB.length + 1, st₂⟩ :=
    hB.embed (pre := [Instr.jz r (pB.length + 2)]) (post := [Instr.jmp 0])
  have hget_jmp : full[pB.length + 1]? = some (Instr.jmp 0) := by
    have h1 : ([Instr.jz r (pB.length + 2)] ++ pB.map (Instr.reloc 1)).length = pB.length + 1 := by
      simp
    simp only [full]
    rw [List.getElem?_append_right (by omega), h1, Nat.sub_self]
    rfl
  have hstep_back : ramStep full ⟨pB.length + 1, st₂⟩ = some ⟨0, st₂⟩ := by
    unfold ramStep; rw [hget_jmp]; rfl
  have hiter : Steps full (n₁ + 2) ⟨0, st₁⟩ ⟨0, st₂⟩ :=
    .step hstep0 (hem.trans (.step hstep_back (.refl _)))
  exact hiter.trans hRest

/-- Loop rule: `P j` holds with `j` iterations left; each iteration costs at most `c`. -/
theorem Stmt.Exec.whilePos_count {R S : Nat} {r : Fin R} {body : Stmt R S} (c : Nat)
    (P : Nat → RAMState R S → Prop)
    (hstop : ∀ st, P 0 st → st.reg r = 0)
    (hiter : ∀ j st, P (j + 1) st →
      st.reg r ≠ 0 ∧ ∃ n st', body.Exec n st st' ∧ n ≤ c ∧ P j st') :
    ∀ m st, P m st → ∃ n st', (Stmt.whilePos r body).Exec n st st' ∧ P 0 st' ∧
      n ≤ m * (c + 2) + 1
  | 0, st, h => ⟨1, st, .whilePos_zero (hstop st h), h, by omega⟩
  | m + 1, st, h => by
    obtain ⟨hnz, n₁, st₁, hb, hc, hp⟩ := hiter m st h
    obtain ⟨n₂, st₂, hr, hp₂, hc₂⟩ := whilePos_count c P hstop hiter m st₁ hp
    refine ⟨_, st₂, .whilePos_step hnz hb hr, hp₂, ?_⟩
    rw [Nat.succ_mul]
    omega

/-- Loop rule with a decreasing measure `j`; each iteration costs at most `c` per unit of
measure it consumes (including the loop's own two instructions). -/
theorem Stmt.Exec.whilePos_measure {R S : Nat} {r : Fin R} {body : Stmt R S} (c : Nat)
    (P : Nat → RAMState R S → Prop)
    (hiter : ∀ j st, P j st → st.reg r ≠ 0 →
      ∃ n st' j', body.Exec n st st' ∧ j' < j ∧ n + 2 ≤ c * (j - j') ∧ P j' st') :
    ∀ j st, P j st → ∃ n st' j', (Stmt.whilePos r body).Exec n st st' ∧ P j' st' ∧
      st'.reg r = 0 ∧ n + c * j' ≤ c * j + 1 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro st hP
  by_cases hr : st.reg r = 0
  · exact ⟨1, st, j, .whilePos_zero hr, hP, hr, by omega⟩
  · obtain ⟨n₁, st₁, j₁, hb, hlt, hc, hP₁⟩ := hiter j st hP hr
    obtain ⟨n₂, st₂, j₂, hw, hP₂, hr₂, hc₂⟩ := ih j₁ hlt st₁ hP₁
    refine ⟨_, st₂, j₂, .whilePos_step hr hb hw, hP₂, hr₂, ?_⟩
    have e : c * (j - j₁) + c * j₁ = c * j := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hlt.le]
    omega

theorem Stmt.Exec.seqs_cons {R S : Nat} {s : Stmt R S} {ss : List (Stmt R S)} (hss : ss ≠ [])
    {n₁ n₂ : Nat} {st₁ st₂ st₃ : RAMState R S}
    (h₁ : s.Exec n₁ st₁ st₂) (h₂ : (Stmt.seqs ss).Exec n₂ st₂ st₃) :
    (Stmt.seqs (s :: ss)).Exec (n₁ + n₂) st₁ st₃ := by
  match ss, hss with
  | _ :: _, _ => exact .seq h₁ h₂

/-! ### Universal work bound -/

/-- Every register, memory cell and stack entry is at most `j`; memory and stacks have length
at most `j`. -/
def RAMState.Small {R S : Nat} (j : Nat) (st : RAMState R S) : Prop :=
  (∀ r, st.reg r ≤ j) ∧ (∀ x ∈ st.mem, x ≤ j) ∧ st.mem.length ≤ j ∧
    ∀ s, (∀ x ∈ st.stk s, x ≤ j) ∧ (st.stk s).length ≤ j

theorem RAMState.Small.mono {R S : Nat} {j j' : Nat} {st : RAMState R S} (h : st.Small j)
    (hj : j ≤ j') : st.Small j' :=
  ⟨fun r => (h.1 r).trans hj, fun x hx => (h.2.1 x hx).trans hj, h.2.2.1.trans hj,
    fun s => ⟨fun x hx => ((h.2.2.2 s).1 x hx).trans hj, ((h.2.2.2 s).2).trans hj⟩⟩

theorem RAMState.small_init (R S : Nat) (inp : List Bool) : (RAMState.init R S inp).Small 0 :=
  ⟨fun _ => le_rfl, by simp [RAMState.init], by simp [RAMState.init],
    fun _ => ⟨by simp [RAMState.init], by simp [RAMState.init]⟩⟩

theorem mem_memSetExt {mem : List Nat} {a v x : Nat} (h : x ∈ memSetExt mem a v) :
    x ∈ mem ∨ x = v ∨ x = 0 := by
  induction mem generalizing a with
  | nil =>
    induction a with
    | zero => simp [memSetExt] at h; exact Or.inr (Or.inl h)
    | succ n ih =>
      simp only [memSetExt, List.mem_cons] at h
      rcases h with h | h
      · exact Or.inr (Or.inr h)
      · exact ih h
  | cons y ys ih =>
    cases a with
    | zero =>
      simp only [memSetExt, List.mem_cons] at h
      rcases h with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl (List.mem_cons_of_mem _ h)
    | succ n =>
      simp only [memSetExt, List.mem_cons] at h
      rcases h with h | h
      · exact Or.inl (h ▸ List.mem_cons_self ..)
      · rcases ih h with h | h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)

theorem getD_le {mem : List Nat} {j a : Nat} (h : ∀ x ∈ mem, x ≤ j) : mem.getD a 0 ≤ j := by
  rw [List.getD_eq_getElem?_getD]
  cases hx : mem[a]? with
  | none => simp
  | some x => exact h x (List.mem_of_getElem? hx)

theorem RAMState.Small.setReg {R S : Nat} {j : Nat} {st : RAMState R S} (h : st.Small j)
    (r : Fin R) {v : Nat} (hv : v ≤ j) : (st.setReg r v).Small j := by
  refine ⟨fun r' => ?_, h.2.1, h.2.2.1, h.2.2.2⟩
  simp only [RAMState.setReg_reg]
  by_cases hrr : r' = r
  · subst hrr; simpa using hv
  · rw [Function.update_of_ne hrr]; exact h.1 r'

theorem RAMState.Small.setStk {R S : Nat} {j : Nat} {st : RAMState R S} (h : st.Small j)
    (s : Fin S) {xs : List Nat} (hx : ∀ x ∈ xs, x ≤ j) (hl : xs.length ≤ j) :
    (st.setStk s xs).Small j := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun s' => ?_⟩
  simp only [RAMState.setStk_stk]
  by_cases hss : s' = s
  · subst hss; simpa using ⟨hx, hl⟩
  · rw [Function.update_of_ne hss]; exact h.2.2.2 s'

theorem execInstr_small {R S : Nat} {j : Nat} {st : RAMState R S} (h : st.Small j) (pc : Nat)
    (i : Instr R S) : (execInstr pc st i).2.Small (j + 1) := by
  have h' := h.mono (Nat.le_succ j)
  cases i with
  | inc r => exact h'.setReg r (by have := h.1 r; omega)
  | dec r => exact h'.setReg r (by have := h.1 r; omega)
  | clear r => exact h'.setReg r (by omega)
  | mov d s => exact h'.setReg d (h'.1 s)
  | jz r t => exact h'
  | jmp t => exact h'
  | load d a => exact h'.setReg d (getD_le h'.2.1)
  | store a v =>
    refine ⟨h'.1, fun x hx => ?_, ?_, h'.2.2.2⟩
    · rcases mem_memSetExt hx with hx | hx | hx
      · exact h'.2.1 x hx
      · exact hx ▸ h'.1 v
      · omega
    · show (memSetExt st.mem (st.reg a) (st.reg v)).length ≤ j + 1
      rw [memSetExt_length]
      have := h.1 a
      have := h.2.2.1
      omega
  | stkPush s src =>
    refine h'.setStk s (fun x hx => ?_) (by have := (h.2.2.2 s).2; simp; omega)
    rcases List.mem_cons.mp hx with hx | hx
    · exact hx ▸ h'.1 src
    · exact (h'.2.2.2 s).1 x hx
  | stkPop s d ok =>
    simp only [execInstr]
    split
    · exact (h'.setReg d (by omega)).setReg ok (by omega)
    · rename_i x xs hxs
      have hmem : ∀ y ∈ st.stk s, y ≤ j + 1 := (h'.2.2.2 s).1
      have hlen := (h'.2.2.2 s).2
      rw [hxs] at hmem hlen
      refine ((h'.setStk s (fun y hy => hmem y (List.mem_cons_of_mem _ hy))
        (by simp at hlen; omega)).setReg d (hmem x (List.mem_cons_self ..))).setReg ok (by omega)
  | inPop b ok =>
    simp only [execInstr]
    split
    · exact (h'.setReg b (by omega)).setReg ok (by omega)
    · have hi : ({ st with inp := _ } : RAMState R S).Small (j + 1) :=
        ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2⟩
      exact (hi.setReg b (by split <;> omega)).setReg ok (by omega)
  | outPush b => exact ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2⟩

/-- Work bound for states that are `Small j`. -/
def workW (j : Nat) : Nat := j * (j + 1) + j

theorem RAMState.Small.workBound {R S : Nat} {j : Nat} {st : RAMState R S} (h : st.Small j) :
    st.workBound (workW j) := by
  obtain ⟨hr, hm, hl, hs⟩ := h
  refine ⟨fun r => (hr r).trans (by unfold workW; omega), ?_, fun s => ?_⟩
  · have := unarySize_le_mul st.mem j hm
    have : st.mem.length * (j + 1) ≤ j * (j + 1) := Nat.mul_le_mul_right _ hl
    unfold workW; omega
  · have := unarySize_le_mul (st.stk s) j (hs s).1
    have : (st.stk s).length * (j + 1) ≤ j * (j + 1) := Nat.mul_le_mul_right _ (hs s).2
    unfold workW; omega

theorem workW_mono {j j' : Nat} (h : j ≤ j') : workW j ≤ workW j' := by
  unfold workW
  have : j * (j + 1) ≤ j' * (j' + 1) := Nat.mul_le_mul h (Nat.add_le_add_right h 1)
  omega

theorem Steps.toRunIn {R S : Nat} {prog : List (Instr R S)} {n : Nat} {c₁ c₂ : RAMCfg R S}
    (h : Steps prog n c₁ c₂) : ∀ {j N : Nat}, c₁.st.Small j → j + n ≤ N →
      RunIn prog (workW N) n c₁ c₂ := by
  induction h with
  | refl c =>
    intro j N hs hj
    exact .refl ((hs.mono hj).workBound)
  | @step m a b c hs _ ih =>
    intro j N hsm hj
    have hb : b.st.Small (j + 1) := by
      unfold ramStep at hs
      split at hs
      · cases hs
      · simp only [Option.some.injEq] at hs
        subst hs
        exact execInstr_small hsm _ _
    exact .step ((hsm.mono (by omega : j ≤ N)).workBound) hs (ih hb (by omega))

/-- Structured execution from the initial state is a bounded run with work bound `workW n`. -/
theorem Stmt.Exec.toRuns {R S : Nat} {s : Stmt R S} {n : Nat} {inp : List Bool}
    {st : RAMState R S} (h : s.Exec n (RAMState.init R S inp) st) :
    s.Runs (workW n) n (RAMState.init R S inp) st :=
  Steps.toRunIn h (RAMState.small_init R S inp) (by omega)

end TM
end LambdaEval
