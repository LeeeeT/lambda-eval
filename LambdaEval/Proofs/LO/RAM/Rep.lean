import LambdaEval.Proofs.LO.RAM.Bits
import LambdaEval.Proofs.LO.Machine

/-!
# Representing Machine States in RAM

- `CodeAt t p c`: the code `c` occurs in `t.encode` starting at bit `p - 1` (cell `p`).
- `EnvAt mem t q e`: the environment `e` is the linked list of 4-cell records at `q`.
- `ClosAt`, `DumpAt`: the argument stack and the dump, laid out on stacks `0` and `1`.
- `Rep t s st`: the RAM state `st` represents the machine state `s`.

All of these survive appending cells to memory (`MemExt`), which is the only way the program
changes memory after copying the input.
-/

namespace LambdaEval
namespace LO
namespace RAM

open TM Stmt

attribute [local simp] rRUN rMODE rC rE rK rN rHP t0 t1 t2 t3 t4 t5 t6 t7 sArgs sDump

/-- `c` occurs in `t.encode`, starting at cell `p` (cell `1` holds the first input bit). -/
def CodeAt (t : Term) (p : Nat) (c : Term) : Prop :=
  ∃ pre post, t.encode = pre ++ c.encode ++ post ∧ p = pre.length + 1

theorem CodeAt.self (t : Term) : CodeAt t 1 t := ⟨[], [], by simp, rfl⟩

theorem CodeAt.app_fn {t : Term} {p : Nat} {f a : Term} (h : CodeAt t p (.app f a)) :
    CodeAt t (p + 1) f := by
  obtain ⟨pre, post, he, rfl⟩ := h
  exact ⟨pre ++ [true], a.encode ++ post, by simp [he, Term.encode], by simp⟩

theorem CodeAt.app_arg {t : Term} {p : Nat} {f a : Term} (h : CodeAt t p (.app f a)) :
    CodeAt t (p + 1 + f.encode.length) a := by
  obtain ⟨pre, post, he, rfl⟩ := h
  exact ⟨pre ++ [true] ++ f.encode, post, by simp [he, Term.encode], by simp <;> omega⟩

theorem CodeAt.lam_body {t : Term} {p : Nat} {b : Term} (h : CodeAt t p (.lam b)) :
    CodeAt t (p + 2) b := by
  obtain ⟨pre, post, he, rfl⟩ := h
  exact ⟨pre ++ [false, true], post, by simp [he, Term.encode], by simp <;> omega⟩

theorem CodeAt.length_le {t : Term} {p : Nat} {c : Term} (h : CodeAt t p c) :
    p + c.encode.length ≤ t.encode.length + 1 := by
  obtain ⟨pre, post, he, rfl⟩ := h
  have := congrArg List.length he
  simp at this
  omega

/-- The input is in cells `1 … |t.encode|`, and `rHP` is the memory length. -/
def Layout (t : Term) (st : St) : Prop :=
  BitsAt st.mem 1 t.encode ∧ t.encode.length + 1 ≤ st.mem.length ∧ st.reg rHP = st.mem.length

theorem Layout.bitsAt {t : Term} {st : St} {p : Nat} {c : Term} (hl : Layout t st)
    (hc : CodeAt t p c) : BitsAt st.mem p c.encode := by
  obtain ⟨pre, post, he, rfl⟩ := hc
  have h := hl.1
  rw [he, BitsAt.append, BitsAt.append] at h
  simpa [Nat.add_comm] using h.1.2

/-! ### Memory extension -/

/-- `mem'` extends `mem` by appended cells. -/
def MemExt (mem mem' : List Nat) : Prop := mem <+: mem'

theorem MemExt.getD {mem mem' : List Nat} (h : MemExt mem mem') {i : Nat} (hi : i < mem.length) :
    mem'[i]?.getD 0 = mem[i]?.getD 0 := by
  obtain ⟨r, rfl⟩ := h
  rw [List.getElem?_append_left hi]

theorem MemExt.length_le {mem mem' : List Nat} (h : MemExt mem mem') : mem.length ≤ mem'.length :=
  List.IsPrefix.length_le h

theorem MemExt.trans {m₁ m₂ m₃ : List Nat} (h₁ : MemExt m₁ m₂) (h₂ : MemExt m₂ m₃) :
    MemExt m₁ m₃ := List.IsPrefix.trans h₁ h₂

theorem MemExt.refl (mem : List Nat) : MemExt mem mem := List.prefix_refl mem

theorem MemExt.bitsAt {mem mem' : List Nat} (h : MemExt mem mem') {p : Nat} {bs : List Bool}
    (hb : BitsAt mem p bs) (hlen : p + bs.length ≤ mem.length) : BitsAt mem' p bs := by
  intro j hj
  rw [h.getD (by omega)]
  exact hb j hj

theorem memSetExt_length_eq (mem : List Nat) (v : Nat) :
    memSetExt mem mem.length v = mem ++ [v] := by
  induction mem with
  | nil => rfl
  | cons x xs ih => simp [memSetExt, ih]

theorem memSetExt_of_eq (mem : List Nat) (n v : Nat) (h : n = mem.length) :
    memSetExt mem n v = mem ++ [v] := by
  subst h; exact memSetExt_length_eq mem v

/-! ### Environments, closures, dump -/

/-- The environment `e` is the record list starting at `q` (`0` = empty). -/
inductive EnvAt (mem : List Nat) (t : Term) : Nat → List Entry → Prop where
  | nil : EnvAt mem t 0 []
  | lvl {q l nx : Nat} {e : List Entry} : 0 < q → q + 3 < mem.length →
      mem[q]?.getD 0 = 0 → mem[q + 1]?.getD 0 = l → mem[q + 3]?.getD 0 = nx →
      EnvAt mem t nx e → EnvAt mem t q (.lvl l :: e)
  | clo {q p ep nx : Nat} {c : Term} {ce e : List Entry} : 0 < q → q + 3 < mem.length →
      mem[q]?.getD 0 = 1 → mem[q + 1]?.getD 0 = p → CodeAt t p c →
      mem[q + 2]?.getD 0 = ep → EnvAt mem t ep ce → mem[q + 3]?.getD 0 = nx →
      EnvAt mem t nx e → EnvAt mem t q (.clo c ce :: e)

theorem EnvAt.ext {mem mem' : List Nat} (hx : MemExt mem mem') {t : Term} {q : Nat}
    {e : List Entry} (h : EnvAt mem t q e) : EnvAt mem' t q e := by
  induction h with
  | nil => exact .nil
  | lvl hq hl h0 h1 h3 _ ih =>
    exact .lvl hq (by have := hx.length_le; omega) (by rw [hx.getD (by omega)]; exact h0)
      (by rw [hx.getD (by omega)]; exact h1) (by rw [hx.getD (by omega)]; exact h3) ih
  | clo hq hl h0 h1 hc h2 _ h3 _ ihe ih =>
    exact .clo hq (by have := hx.length_le; omega) (by rw [hx.getD (by omega)]; exact h0)
      (by rw [hx.getD (by omega)]; exact h1) hc (by rw [hx.getD (by omega)]; exact h2) ihe
      (by rw [hx.getD (by omega)]; exact h3) ih

/-- The argument closures `cs`, laid out as `env :: code :: …`. -/
inductive ClosAt (mem : List Nat) (t : Term) : List Nat → List Clos → Prop where
  | nil : ClosAt mem t [] []
  | cons {ep cp : Nat} {c : Term} {e : List Entry} {xs : List Nat} {cs : List Clos} :
      EnvAt mem t ep e → CodeAt t cp c → ClosAt mem t xs cs →
      ClosAt mem t (ep :: cp :: xs) ((c, e) :: cs)

theorem ClosAt.ext {mem mem' : List Nat} (hx : MemExt mem mem') {t : Term} {xs : List Nat}
    {cs : List Clos} (h : ClosAt mem t xs cs) : ClosAt mem' t xs cs := by
  induction h with
  | nil => exact .nil
  | cons he hc _ ih => exact .cons (he.ext hx) hc ih

/-- The dump: pending closures on stack `0`, descriptors `count :: depth :: …` on stack `1`. -/
inductive DumpAt (mem : List Nat) (t : Term) : List Nat → List Nat →
    List (List Clos × Nat) → Prop where
  | nil : DumpAt mem t [] [] []
  | cons {xs ys zs : List Nat} {cs : List Clos} {k : Nat} {D : List (List Clos × Nat)} :
      ClosAt mem t xs cs → DumpAt mem t ys zs D →
      DumpAt mem t (xs ++ ys) (cs.length :: k :: zs) ((cs, k) :: D)

theorem DumpAt.ext {mem mem' : List Nat} (hx : MemExt mem mem') {t : Term} {ys zs : List Nat}
    {D : List (List Clos × Nat)} (h : DumpAt mem t ys zs D) : DumpAt mem' t ys zs D := by
  induction h with
  | nil => exact .nil
  | cons hc _ ih => exact .cons (hc.ext hx) ih

/-- The RAM state `st` represents the machine state `s`. -/
def Rep (t : Term) : State → St → Prop
  | .eval code env stack k D, st =>
    Layout t st ∧ st.reg rRUN = 1 ∧ st.reg rMODE = 1 ∧ CodeAt t (st.reg rC) code ∧
      EnvAt st.mem t (st.reg rE) env ∧ st.reg rK = k ∧ st.reg rN = stack.length ∧
      ∃ xs ys, st.stk sArgs = xs ++ ys ∧ ClosAt st.mem t xs stack ∧
        DumpAt st.mem t ys (st.stk sDump) D
  | .cont D, st =>
    Layout t st ∧ st.reg rRUN = 1 ∧ st.reg rMODE = 0 ∧
      DumpAt st.mem t (st.stk sArgs) (st.stk sDump) D

/-! ### Allocation -/

/-- `alloc a b` appends the record `[t0, a, b, rE]` and points `rE` at it. -/
theorem exec_alloc (st : St) (a b : Fin NR) (ha : a ≠ rHP) (ha' : a ≠ t7) (hb : b ≠ rHP)
    (hb' : b ≠ t7) (hp : st.reg rHP = st.mem.length) :
    ∃ st', (alloc a b).Exec 10 st st' ∧
      st'.mem = st.mem ++ [st.reg t0, st.reg a, st.reg b, st.reg rE] ∧
      st'.reg rE = st.mem.length ∧ st'.reg rHP = st.mem.length + 4 ∧
      (∀ r, r ≠ rE → r ≠ rHP → r ≠ t7 → st'.reg r = st.reg r) ∧
      st'.stk = st.stk ∧ st'.out = st.out := by
  simp at ha ha' hb hb' hp
  refine ⟨_, Exec.cons (by simp) (exec_mov st t7 rHP) (Exec.cons (by simp) (exec_store _ rHP t0)
    (Exec.cons (by simp) (exec_inc _ rHP) (Exec.cons (by simp) (exec_store _ rHP a)
    (Exec.cons (by simp) (exec_inc _ rHP) (Exec.cons (by simp) (exec_store _ rHP b)
    (Exec.cons (by simp) (exec_inc _ rHP) (Exec.cons (by simp) (exec_store _ rHP rE)
    (Exec.cons (by simp) (exec_inc _ rHP) (Exec.seqs_one (exec_mov _ rE t7)))))))))), ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · simp [hp, ha, ha', hb, hb', memSetExt_of_eq]
  · simp [hp]
  · simp [hp]
  · intro r h1 h2 h3
    simp at h1 h2 h3
    simp [h1, h2, h3]
  · simp
  · simp

/-- The state after `alloc a b`, in closed form. -/
def allocSt (st : St) (a b : Fin NR) : St :=
  { st with
    mem := st.mem ++ [st.reg t0, st.reg a, st.reg b, st.reg rE]
    reg := Function.update (Function.update (Function.update st.reg t7 st.mem.length) rHP
      (st.mem.length + 4)) rE st.mem.length }

@[simp] theorem allocSt_mem (st : St) (a b : Fin NR) :
    (allocSt st a b).mem = st.mem ++ [st.reg t0, st.reg a, st.reg b, st.reg rE] := rfl
@[simp] theorem allocSt_reg (st : St) (a b : Fin NR) :
    (allocSt st a b).reg = Function.update (Function.update (Function.update st.reg t7
      st.mem.length) rHP (st.mem.length + 4)) rE st.mem.length := rfl
@[simp] theorem allocSt_stk (st : St) (a b : Fin NR) : (allocSt st a b).stk = st.stk := rfl
@[simp] theorem allocSt_out (st : St) (a b : Fin NR) : (allocSt st a b).out = st.out := rfl

theorem exec_alloc' (st : St) (a b : Fin NR) (ha : a ≠ rHP) (ha' : a ≠ t7) (hb : b ≠ rHP)
    (hb' : b ≠ t7) (hp : st.reg rHP = st.mem.length) :
    (alloc a b).Exec 10 st (allocSt st a b) := by
  simp at ha ha' hb hb' hp
  refine Exec.castSt (Exec.cons (by simp) (exec_mov st t7 rHP) (Exec.cons (by simp)
    (exec_store _ rHP t0) (Exec.cons (by simp) (exec_inc _ rHP) (Exec.cons (by simp)
    (exec_store _ rHP a) (Exec.cons (by simp) (exec_inc _ rHP) (Exec.cons (by simp)
    (exec_store _ rHP b) (Exec.cons (by simp) (exec_inc _ rHP) (Exec.cons (by simp)
    (exec_store _ rHP rE) (Exec.cons (by simp) (exec_inc _ rHP)
    (Exec.seqs_one (exec_mov _ rE t7))))))))))) ?_
  cases st with
  | mk reg stk mem inp out =>
  simp at hp
  simp only [allocSt, RAMState.setReg, RAMState.mk.injEq]
  refine ⟨?_, trivial, ?_, trivial, trivial⟩
  · funext r
    by_cases h3 : r = 3
    · subst h3; simp [hp]
    by_cases h6 : r = 6
    · subst h6; simp [hp]
    by_cases h14 : r = 14
    · subst h14; simp [hp]
    simp [h3, h6, h14]
  · simp [hp, ha, ha', hb, hb', memSetExt_of_eq]

end RAM
end LO
end LambdaEval
