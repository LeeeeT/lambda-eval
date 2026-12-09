import LambdaEval.Proofs.LO.RAM.Basic
import LambdaEval.Defs.Syntax

/-!
# Reading Encoded Terms from Memory

`BitsAt mem p bs`: cells `p, p+1, …` hold the bits `bs` (as `0`/`1`). Proves the loops that
scan unary numbers and the `skip` routine, which advances a pointer past one encoded term.
-/

namespace LambdaEval
namespace LO
namespace RAM

open TM Stmt

attribute [local simp] rRUN rMODE rC rE rK rN rHP t0 t1 t2 t3 t4 t5 t6 t7 sArgs sDump

/-- `0`/`1` value of a bit. -/
def bitVal (b : Bool) : Nat := if b then 1 else 0

/-- Cells `p, p + 1, …` of `mem` hold `bs`. -/
def BitsAt (mem : List Nat) (p : Nat) (bs : List Bool) : Prop :=
  ∀ j (h : j < bs.length), mem[p + j]?.getD 0 = bitVal bs[j]

theorem BitsAt.append {mem : List Nat} {p : Nat} {as bs : List Bool} :
    BitsAt mem p (as ++ bs) ↔ BitsAt mem p as ∧ BitsAt mem (p + as.length) bs := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have := h j (by simp; omega)
      rwa [List.getElem_append_left hj] at this
    · have := h (as.length + j) (by simp; omega)
      simp only [List.getElem_append, Nat.add_sub_cancel_left, ← Nat.add_assoc] at this
      simpa [show ¬ (as.length + j < as.length) by omega] using this
  · rintro ⟨h₁, h₂⟩ j hj
    by_cases hlt : j < as.length
    · rw [List.getElem_append_left hlt]; exact h₁ j hlt
    · have := h₂ (j - as.length) (by simp at hj; omega)
      have e : p + as.length + (j - as.length) = p + j := by omega
      rw [e] at this
      simpa [List.getElem_append, hlt] using this

theorem BitsAt.cons {mem : List Nat} {p : Nat} {b : Bool} {bs : List Bool} :
    BitsAt mem p (b :: bs) ↔ mem[p]?.getD 0 = bitVal b ∧ BitsAt mem (p + 1) bs := by
  have := @BitsAt.append mem p [b] bs
  simp only [List.singleton_append, List.length_singleton] at this
  rw [this]
  constructor
  · rintro ⟨h₁, h₂⟩; exact ⟨by simpa using h₁ 0 (by simp), h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun j hj => by simp at hj; subst hj; simpa using h₁, h₂⟩

/-- Unary encoding with terminator: `i` ones then a zero. -/
theorem encodeNat_eq (i : Nat) : Term.encodeNat i = List.replicate i true ++ [false] := by
  induction i with
  | zero => rfl
  | succ n ih => simp [Term.encodeNat, ih, List.replicate_succ]

/-! ### Scanning a unary number -/

/-- `load t4 t2; inc t2` reading a cell. -/
theorem exec_read (st : St) :
    (seq (load t4 t2) (inc t2)).Exec 2 st
      ((st.setReg t4 (st.mem.getD (st.reg t2) 0)).setReg t2 (st.reg t2 + 1)) := by
  have := (exec_load st t4 t2).seq (exec_inc _ t2)
  simpa using this

/-- The skip-ones loop: with `t4 = 1` and `i` more ones then a zero at `t2`, it ends with `t2`
past the zero and `t4 = 0`. -/
theorem exec_skipOnes : ∀ (i : Nat) (st : St), st.reg t4 = 1 →
    BitsAt st.mem (st.reg t2) (List.replicate i true ++ [false]) →
    ∃ n st', (Stmt.whilePos t4 (seq (load t4 t2) (inc t2))).Exec n st st' ∧
      st'.reg t2 = st.reg t2 + i + 1 ∧ st'.reg t4 = 0 ∧
      (∀ r, r ≠ t2 → r ≠ t4 → st'.reg r = st.reg r) ∧ st'.mem = st.mem ∧ st'.stk = st.stk ∧
      st'.out = st.out ∧ n = 4 * i + 5
  | 0, st, h4, hb => by
    have hv := ((BitsAt.cons).mp (by simpa using hb)).1
    simp only [bitVal] at hv
    refine ⟨_, _, Stmt.Exec.whilePos_step (by simp [h4]) (exec_read st)
      (Stmt.Exec.whilePos_zero (by simp [hv])), by simp, by simp [hv], ?_, rfl, rfl, rfl, rfl⟩
    intro r h1 h2
    simp [h1, h2]
  | i + 1, st, h4, hb => by
    rw [List.replicate_succ, List.cons_append, BitsAt.cons] at hb
    obtain ⟨hv, hb⟩ := hb
    simp only [bitVal, ite_true] at hv
    obtain ⟨n, st', hr, h2, h4', hfr, hm, hs, ho, hn⟩ := exec_skipOnes i
      ((st.setReg t4 (st.mem.getD (st.reg t2) 0)).setReg t2 (st.reg t2 + 1))
      (by simp [hv]) (by simpa using hb)
    refine ⟨_, st', Stmt.Exec.whilePos_step (by simp [h4]) (exec_read st) hr,
      by simp at h2 ⊢; omega, h4', ?_, by simpa using hm, by simpa using hs, by simpa using ho,
      by omega⟩
    intro r h1 h2'
    rw [hfr r h1 h2']
    simp [h1, h2']

/-! ### Skipping one encoded term -/

/-- Concatenated encodings. -/
def encs (ts : List Term) : List Bool := (ts.map Term.encode).flatten

@[simp] theorem encs_nil : encs [] = [] := rfl
@[simp] theorem encs_cons (u : Term) (us : List Term) : encs (u :: us) = u.encode ++ encs us := rfl

/-- Only the registers `t2`, `t3`, `t4` may differ. -/
def SkipFrame (st st' : St) : Prop :=
  (∀ r, r ≠ t2 → r ≠ t3 → r ≠ t4 → st'.reg r = st.reg r) ∧ st'.mem = st.mem ∧
    st'.stk = st.stk ∧ st'.out = st.out

theorem SkipFrame.trans {st₁ st₂ st₃ : St} (h₁ : SkipFrame st₁ st₂) (h₂ : SkipFrame st₂ st₃) :
    SkipFrame st₁ st₃ :=
  ⟨fun r a b c => (h₂.1 r a b c).trans (h₁.1 r a b c), h₂.2.1.trans h₁.2.1,
    h₂.2.2.1.trans h₁.2.2.1, h₂.2.2.2.trans h₁.2.2.2⟩

theorem SkipFrame.refl (st : St) : SkipFrame st st := ⟨fun _ _ _ _ => rfl, rfl, rfl, rfl⟩

/-- One iteration of `skip` on a pending term `u`: its children replace it. -/
theorem exec_skipBody (st : St) (u : Term) (us : List Term) (h3 : st.reg t3 = us.length + 1)
    (hb : BitsAt st.mem (st.reg t2) (encs (u :: us))) :
    ∃ n st' vs, skipBody.Exec n st st' ∧ st'.reg t3 = (vs ++ us).length ∧
      BitsAt st'.mem (st'.reg t2) (encs (vs ++ us)) ∧
      st'.reg t2 + (encs vs).length = st.reg t2 + u.encode.length ∧
      (encs vs).length < u.encode.length ∧
      n + 2 ≤ 8 * (u.encode.length - (encs vs).length) ∧ SkipFrame st st' := by
  simp only [encs_cons] at hb
  cases u with
  | app f a =>
    simp only [Term.encode, List.cons_append, BitsAt.cons, bitVal, ite_true] at hb
    obtain ⟨hv, hb⟩ := hb
    simp at hv h3
    refine ⟨_, _, [f, a], Exec.cons (by simp) (exec_load st t4 t2)
      (Exec.cons (by simp) (exec_inc _ t2) (Exec.seqs_one
        (Stmt.Exec.ifZero_false (by simp [hv]) (exec_inc _ t3)))), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [h3] <;> omega
    · simpa [encs, List.append_assoc] using hb
    · simp [encs, Term.encode] <;> omega
    · simp [encs, Term.encode] <;> omega
    · simp [encs, Term.encode] <;> omega
    · refine ⟨fun r a b c => ?_, by simp, by simp, by simp⟩
      simp at a b c
      simp [a, b, c]
  | lam b =>
    simp only [Term.encode, List.cons_append, BitsAt.cons, bitVal] at hb
    obtain ⟨hv₀, hv₁, hb⟩ := hb
    simp at hv₀ hv₁ h3
    refine ⟨_, _, [b], Exec.cons (by simp) (exec_load st t4 t2)
      (Exec.cons (by simp) (exec_inc _ t2) (Exec.seqs_one
        (Stmt.Exec.ifZero_true (by simp [hv₀])
          (Exec.cons (by simp) (exec_load _ t4 t2) (Exec.cons (by simp) (exec_inc _ t2)
            (Exec.seqs_one (Stmt.Exec.ifZero_false (by simp [hv₁]) (Stmt.Exec.nop _)))))))),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [h3]
    · have : st.reg 9 + 1 + 1 = st.reg 9 + 2 := rfl
      simpa [encs, List.append_assoc, Nat.add_assoc] using hb
    · simp [encs, Term.encode] <;> omega
    · simp [encs, Term.encode] <;> omega
    · simp [encs, Term.encode] <;> omega
    · refine ⟨fun r a b c => ?_, by simp, by simp, by simp⟩
      simp at a b c
      simp [a, b, c]
  | var i =>
    simp only [Term.encode, encodeNat_eq, List.cons_append, BitsAt.cons, bitVal] at hb
    obtain ⟨hv₀, hv₁, hb⟩ := hb
    simp at hv₀ hv₁ h3
    -- after the two tag bits: `t2` points at `1^i 0`
    set st₂ : St := ((((st.setReg t4 (st.mem[st.reg t2]?.getD 0)).setReg t2 (st.reg t2 + 1)).setReg
      t4 (st.mem[st.reg t2 + 1]?.getD 0)).setReg t2 (st.reg t2 + 1 + 1)) with hst₂
    have hb₂ : BitsAt st₂.mem (st₂.reg t2) (List.replicate i true ++ [false] ++ encs us) := by
      simpa [st₂, Nat.add_assoc] using hb
    rw [BitsAt.append] at hb₂
    obtain ⟨hun, hrest⟩ := hb₂
    -- scan the unary number: `load t4 t2; inc t2; while t4 (load; inc)`
    have hscan : ∃ m st₃, (seqs [load t4 t2, inc t2,
        .whilePos t4 (.seq (load t4 t2) (inc t2)), dec t3]).Exec m st₂ st₃ ∧
        st₃.reg t2 = st₂.reg t2 + i + 1 ∧ st₃.reg t3 = st₂.reg t3 - 1 ∧ SkipFrame st₂ st₃ ∧
        m ≤ 4 * i + 4 := by
      cases i with
      | zero =>
        have hz := ((BitsAt.cons).mp (by simpa using hun)).1
        simp [bitVal] at hz
        refine ⟨_, _, Exec.cons (by simp) (exec_load st₂ t4 t2) (Exec.cons (by simp) (exec_inc _ t2)
          (Exec.cons (by simp) (Stmt.Exec.whilePos_zero (by simp [hz])) (Exec.seqs_one
            (exec_dec _ t3)))), by simp, by simp, ?_, by simp⟩
        refine ⟨fun r a b c => ?_, by simp, by simp, by simp⟩
        simp at a b c
        simp [a, b, c]
      | succ k =>
        rw [List.replicate_succ, List.cons_append, BitsAt.cons] at hun
        obtain ⟨h1, hk⟩ := hun
        simp [bitVal] at h1
        obtain ⟨m, st₃, hw, h2, h4, hfr, hm, hs, ho, hmeq⟩ := exec_skipOnes k
          ((st₂.setReg t4 (st₂.mem[st₂.reg t2]?.getD 0)).setReg t2 (st₂.reg t2 + 1))
          (by simp [h1]) (by simpa using hk)
        refine ⟨_, _, Exec.cons (by simp) (exec_load st₂ t4 t2) (Exec.cons (by simp) (exec_inc _ t2)
          (Exec.cons (by simp) (by simpa using hw) (Exec.seqs_one (exec_dec _ t3)))), ?_, ?_, ?_, ?_⟩
        · simp at h2 ⊢; omega
        · have := hfr t3 (by decide) (by decide)
          simp at this ⊢; rw [this]
        · refine ⟨fun r a b c => ?_, by simpa using hm, by simpa using hs, by simpa using ho⟩
          have := hfr r a c
          simp at a b c this ⊢
          simp [a, b, c, this]
        · omega
    obtain ⟨m, st₃, hscan, h2, h3', hfr, hm⟩ := hscan
    refine ⟨_, st₃, [], Exec.cons (by simp) (exec_load st t4 t2)
      (Exec.cons (by simp) (exec_inc _ t2) (Exec.seqs_one
        (Stmt.Exec.ifZero_true (by simp [hv₀])
          (Exec.cons (by simp) (exec_load _ t4 t2) (Exec.cons (by simp) (exec_inc _ t2)
            (Exec.seqs_one (Stmt.Exec.ifZero_true (by simp [hv₁]) hscan))))))), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h3']; simp [st₂, h3]
    · rw [h2, hfr.2.1]
      simpa [st₂, Nat.add_assoc] using hrest
    · rw [h2]; simp [st₂, encs, Term.encode, encodeNat_eq]; omega
    · simp [encs, Term.encode]
    · simp [encs, Term.encode, encodeNat_eq]; omega
    · refine SkipFrame.trans ⟨fun r a b c => ?_, by simp [st₂], by simp [st₂], by simp [st₂]⟩ hfr
      simp at a b c
      simp [st₂, a, b, c]

/-- `skip` advances `t2` past the term encoded there. -/
theorem exec_skip (st : St) (c : Term) (hb : BitsAt st.mem (st.reg t2) c.encode) :
    ∃ n st', skip.Exec n st st' ∧ st'.reg t2 = st.reg t2 + c.encode.length ∧
      SkipFrame st st' ∧ n ≤ 8 * c.encode.length + 3 := by
  let P : Nat → St → Prop := fun j st' => ∃ ts, st'.reg t3 = ts.length ∧
    BitsAt st'.mem (st'.reg t2) (encs ts) ∧ (encs ts).length = j ∧
    st'.reg t2 + j = st.reg t2 + c.encode.length ∧ SkipFrame st st'
  have hP : P c.encode.length (st.setReg t3 1) :=
    ⟨[c], by simp, by simpa using hb, by simp, by simp,
      ⟨fun r a b d => by simp at a b d ⊢; simp [b], by simp, by simp, by simp⟩⟩
  obtain ⟨n, st', j', hw, ⟨ts, h3, _, hj, h2, hfr⟩, hz, hn⟩ :=
    Stmt.Exec.whilePos_measure 8 P (fun j st₁ ⟨ts, h3, hb, hj, h2, hfr⟩ hnz => by
      cases ts with
      | nil => simp at h3; exact absurd h3 hnz
      | cons u us =>
        obtain ⟨n, st₂, vs, hx, h3', hb', h2', hlt, hc, hfr'⟩ :=
          exec_skipBody st₁ u us (by simpa using h3) hb
        refine ⟨n, st₂, (encs (vs ++ us)).length, hx, ?_, ?_, ?_⟩
        · simp [encs] at hj hlt ⊢; omega
        · have : j - (encs (vs ++ us)).length = u.encode.length - (encs vs).length := by
            simp [encs] at hj ⊢; omega
          rw [this]; exact hc
        · refine ⟨vs ++ us, h3', hb', rfl, ?_, hfr.trans hfr'⟩
          simp [encs] at hj h2 h2' ⊢; omega)
    _ _ hP
  have hts : ts = [] := by
    cases ts with
    | nil => rfl
    | cons _ _ => simp at h3 hz; omega
  subst hts
  simp at hj
  subst hj
  refine ⟨_, st', Stmt.Exec.seq (exec_one st t3) hw, by simpa using h2, ?_, by omega⟩
  refine ⟨fun r a b d => ?_, hfr.2.1, hfr.2.2.1, hfr.2.2.2⟩
  rw [hfr.1 r a b d]
  all_goals simp at a b d ⊢
  all_goals simp [b]

end RAM
end LO
end LambdaEval
