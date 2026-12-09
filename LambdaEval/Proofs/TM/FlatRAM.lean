import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Option

/-!
# Flat Unary-Nat RAM and Structured Imperative Combinators

Defines a minimal 12-instruction deterministic RAM (`FlatRAM`) with:
- `R` natural-number registers (`Fin R → Nat`),
- `S` natural-number stacks (`Fin S → List Nat`),
- 1 dynamically-extended natural-number memory array (`List Nat`),
- 1 binary input stream (`List Bool`) and 1 binary output stream (`List Bool`).

Also defines a compositional structured DSL (`Stmt R S`: `nop`, `single`, `seq`, `ifZero`,
`whilePos`) that compiles to `List (Instr R S)` with jump relocation, together with exact
execution-trace (`RunIn`) composition lemmas tracking:
- total RAM instructions executed (`steps`),
- peak register/cell/stack unary size (`maxVal`, `maxMem`, `maxStk`) needed by the
  polynomial-time `FlatRAM → FinTM2` compiler in `CompileTM2.lean`.
-/

namespace LambdaEval
namespace TM

/-- Extend `mem` with trailing zeros if `addr ≥ mem.length` and set cell `addr` to `val`. -/
def memSetExt : List Nat → Nat → Nat → List Nat
  | [], 0, v => [v]
  | [], n + 1, v => 0 :: memSetExt [] n v
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: memSetExt xs n v

theorem memSetExt_length (mem : List Nat) (addr val : Nat) :
    (memSetExt mem addr val).length = max mem.length (addr + 1) := by
  induction mem generalizing addr with
  | nil =>
    induction addr with
    | zero => rfl
    | succ n ih => simp [memSetExt, ih]
  | cons x xs ih =>
    cases addr with
    | zero => simp [memSetExt]
    | succ n =>
      simp only [memSetExt, List.length_cons, ih]
      omega

theorem memSetExt_getD_self (mem : List Nat) (addr val : Nat) :
    (memSetExt mem addr val).getD addr 0 = val := by
  induction mem generalizing addr with
  | nil =>
    induction addr with
    | zero => rfl
    | succ n ih => simpa [memSetExt] using ih
  | cons x xs ih =>
    cases addr with
    | zero => rfl
    | succ n => simpa [memSetExt] using ih n

theorem memSetExt_getD_ne (mem : List Nat) {a b : Nat} (val : Nat) (hne : a ≠ b) :
    (memSetExt mem a val).getD b 0 = mem.getD b 0 := by
  induction mem generalizing a b with
  | nil =>
    induction a generalizing b with
    | zero =>
      cases b with
      | zero => exact absurd rfl hne
      | succ k => simp [memSetExt]
    | succ n ih =>
      cases b with
      | zero => rfl
      | succ k =>
        simpa [memSetExt] using ih (fun h => hne (congrArg Nat.succ h))
  | cons x xs ih =>
    cases a with
    | zero =>
      cases b with
      | zero => exact absurd rfl hne
      | succ k => rfl
    | succ n =>
      cases b with
      | zero => rfl
      | succ k =>
        simpa [memSetExt] using ih (fun h => hne (congrArg Nat.succ h))

/-- Sum of `x + 1` over a list of `Nat`s (exact unary-encoded length in `FinTM2`). -/
def unarySize : List Nat → Nat
  | [] => 0
  | x :: xs => x + 1 + unarySize xs

theorem unarySize_append (xs ys : List Nat) :
    unarySize (xs ++ ys) = unarySize xs + unarySize ys := by
  induction xs with
  | nil => simp [unarySize]
  | cons x xs ih => simp [unarySize, ih, Nat.add_assoc]

theorem unarySize_le_mul (xs : List Nat) (V : Nat) (h : ∀ x ∈ xs, x ≤ V) :
    unarySize xs ≤ xs.length * (V + 1) := by
  induction xs with
  | nil => simp [unarySize]
  | cons x xs ih =>
    have hx : x ≤ V := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [unarySize, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem unarySize_memSetExt_le (mem : List Nat) (addr val : Nat) :
    unarySize (memSetExt mem addr val) ≤ unarySize mem + addr + val + 1 := by
  induction mem generalizing addr with
  | nil =>
    induction addr with
    | zero => simp [memSetExt, unarySize]
    | succ n ih =>
      simp only [memSetExt, unarySize] at ih ⊢
      omega
  | cons x xs ih =>
    cases addr with
    | zero => simp only [memSetExt, unarySize]; omega
    | succ n =>
      have := ih n
      simp only [memSetExt, unarySize]
      omega

/-- The 12 primitive instructions of `FlatRAM`. -/
inductive Instr (R S : Nat) where
  | inc     (r : Fin R)
  | dec     (r : Fin R)
  | clear   (r : Fin R)
  | mov     (dst src : Fin R)
  | jz      (r : Fin R) (target : Nat)
  | jmp     (target : Nat)
  | load    (dst addr : Fin R)
  | store   (addr val : Fin R)
  | stkPush (s : Fin S) (src : Fin R)
  | stkPop  (s : Fin S) (dst ok : Fin R)
  | inPop   (bit ok : Fin R)
  | outPush (b : Bool)
  deriving DecidableEq, Repr

/-- Relocate jump targets in an instruction by `+ off`. -/
def Instr.reloc {R S : Nat} (off : Nat) : Instr R S → Instr R S
  | .jz r t => .jz r (t + off)
  | .jmp t => .jmp (t + off)
  | i => i

/-- Full machine state of `FlatRAM` (without `pc`). -/
structure RAMState (R S : Nat) where
  reg : Fin R → Nat
  stk : Fin S → List Nat
  mem : List Nat
  inp : List Bool
  out : List Bool

/-- Initial `RAMState` with binary input `inp` and all registers, stacks, memory, output empty. -/
def RAMState.init (R S : Nat) (inp : List Bool) : RAMState R S where
  reg _ := 0
  stk _ := []
  mem := []
  inp := inp
  out := []

def RAMState.setReg {R S : Nat} (st : RAMState R S) (r : Fin R) (v : Nat) : RAMState R S :=
  { st with reg := Function.update st.reg r v }

def RAMState.setStk {R S : Nat} (st : RAMState R S) (s : Fin S) (xs : List Nat) : RAMState R S :=
  { st with stk := Function.update st.stk s xs }

@[simp] theorem RAMState.setReg_reg {R S : Nat} (st : RAMState R S) (r : Fin R) (v : Nat) :
    (st.setReg r v).reg = Function.update st.reg r v := rfl

@[simp] theorem RAMState.setStk_stk {R S : Nat} (st : RAMState R S) (s : Fin S) (xs : List Nat) :
    (st.setStk s xs).stk = Function.update st.stk s xs := rfl

/-- Execute a single `Instr` at `pc`, returning `(nextPC, nextState)`. -/
def execInstr {R S : Nat} (pc : Nat) (st : RAMState R S) : Instr R S → Nat × RAMState R S
  | .inc r => (pc + 1, st.setReg r (st.reg r + 1))
  | .dec r => (pc + 1, st.setReg r (st.reg r - 1))
  | .clear r => (pc + 1, st.setReg r 0)
  | .mov dst src => (pc + 1, st.setReg dst (st.reg src))
  | .jz r target => (if st.reg r == 0 then target else pc + 1, st)
  | .jmp target => (target, st)
  | .load dst addr => (pc + 1, st.setReg dst (st.mem.getD (st.reg addr) 0))
  | .store addr val => (pc + 1, { st with mem := memSetExt st.mem (st.reg addr) (st.reg val) })
  | .stkPush s src => (pc + 1, st.setStk s (st.reg src :: st.stk s))
  | .stkPop s dst ok =>
    match st.stk s with
    | [] => (pc + 1, (st.setReg dst 0).setReg ok 0)
    | x :: xs => (pc + 1, ((st.setStk s xs).setReg dst x).setReg ok 1)
  | .inPop bit ok =>
    match st.inp with
    | [] => (pc + 1, (st.setReg bit 0).setReg ok 0)
    | b :: bs => (pc + 1, ({ st with inp := bs }.setReg bit (if b then 1 else 0)).setReg ok 1)
  | .outPush b => (pc + 1, { st with out := st.out ++ [b] })

/-- Configuration of `FlatRAM` (`pc` + `RAMState`). -/
structure RAMCfg (R S : Nat) where
  pc : Nat
  st : RAMState R S

/-- One step of `prog : List (Instr R S)`. Returns `none` when `pc ≥ prog.length`. -/
def ramStep {R S : Nat} (prog : List (Instr R S)) (c : RAMCfg R S) : Option (RAMCfg R S) :=
  match prog[c.pc]? with
  | none => none
  | some instr =>
    let res := execInstr c.pc c.st instr
    some ⟨res.1, res.2⟩

/-- Upper bound on the unary work size of a `RAMState` (all registers + memory + stacks).
This single number bounds the `FinTM2` cost of EVERY instruction cleanly! -/
def RAMState.workBound {R S : Nat} (st : RAMState R S) (W : Nat) : Prop :=
  (∀ r, st.reg r ≤ W) ∧
  unarySize st.mem ≤ W ∧
  (∀ s, unarySize (st.stk s) ≤ W)

theorem RAMState.workBound_mono {R S : Nat} {st : RAMState R S} {W₁ W₂ : Nat}
    (h : st.workBound W₁) (hle : W₁ ≤ W₂) : st.workBound W₂ :=
  ⟨fun r => Nat.le_trans (h.1 r) hle,
   Nat.le_trans h.2.1 hle,
   fun s => Nat.le_trans (h.2.2 s) hle⟩

/-- Bounded execution trace of `prog` from `c₁` to `c₂` in `steps` RAM instructions,
with every visited state (including `c₁` and `c₂`) satisfying `workBound W`. -/
inductive RunIn {R S : Nat} (prog : List (Instr R S)) (W : Nat) :
    Nat → RAMCfg R S → RAMCfg R S → Prop where
  | refl {c} : c.st.workBound W → RunIn prog W 0 c c
  | step {n c₁ c₂ c₃} :
      c₁.st.workBound W →
      ramStep prog c₁ = some c₂ →
      RunIn prog W n c₂ c₃ →
      RunIn prog W (n + 1) c₁ c₃

theorem RunIn.end_workBound {R S : Nat} {prog : List (Instr R S)} {W n c₁ c₂}
    (h : RunIn prog W n c₁ c₂) : c₂.st.workBound W := by
  induction h with
  | refl hw => exact hw
  | step _ _ _ ih => exact ih

theorem RunIn.mono_W {R S : Nat} {prog : List (Instr R S)} {W₁ W₂ n c₁ c₂}
    (hle : W₁ ≤ W₂) (h : RunIn prog W₁ n c₁ c₂) : RunIn prog W₂ n c₁ c₂ := by
  induction h with
  | refl hw => exact .refl (RAMState.workBound_mono hw hle)
  | step hw hs _ ih => exact .step (RAMState.workBound_mono hw hle) hs ih

theorem RunIn.trans {R S : Nat} {prog : List (Instr R S)} {W n₁ n₂ c₁ c₂ c₃}
    (h₁ : RunIn prog W n₁ c₁ c₂) (h₂ : RunIn prog W n₂ c₂ c₃) :
    RunIn prog W (n₁ + n₂) c₁ c₃ := by
  induction h₁ with
  | refl _ => simpa using h₂
  | step hw hs _ ih =>
    rw [Nat.succ_add]
    exact .step hw hs (ih h₂)

/-- Every instruction in `p` jumps only within `[0, p.length]`. -/
def ProgClosed {R S : Nat} (p : List (Instr R S)) : Prop :=
  ∀ i ∈ p, match i with
    | .jz _ t => t ≤ p.length
    | .jmp t => t ≤ p.length
    | _ => True

private theorem execInstr_reloc {R S : Nat} (off pc : Nat) (st : RAMState R S) (i : Instr R S) :
    execInstr (pc + off) st (i.reloc off) =
      let r := execInstr pc st i
      (r.1 + off, r.2) := by
  cases i with
  | jz r t =>
    simp only [Instr.reloc, execInstr]
    split
    · rfl
    · simp only [Prod.mk.injEq, and_true]; omega
  | jmp t => rfl
  | inc _ => simp [Instr.reloc, execInstr]; omega
  | dec _ => simp [Instr.reloc, execInstr]; omega
  | clear _ => simp [Instr.reloc, execInstr]; omega
  | mov _ _ => simp [Instr.reloc, execInstr]; omega
  | load _ _ => simp [Instr.reloc, execInstr]; omega
  | store _ _ => simp [Instr.reloc, execInstr]; omega
  | stkPush _ _ => simp [Instr.reloc, execInstr]; omega
  | stkPop s dst ok =>
    simp only [Instr.reloc, execInstr]
    cases st.stk s <;> simp <;> omega
  | inPop bit ok =>
    simp only [Instr.reloc, execInstr]
    cases st.inp <;> simp <;> omega
  | outPush _ => simp [Instr.reloc, execInstr]; omega

/-- Relocation lemma: any execution of `p` embeds cleanly inside `pre ++ p.map (reloc pre.length) ++ post`. -/
theorem RunIn.embed {R S : Nat} {pre p post : List (Instr R S)} {W n c₁ c₂}
    (h : RunIn p W n c₁ c₂) :
    RunIn (pre ++ p.map (Instr.reloc pre.length) ++ post) W n
      ⟨c₁.pc + pre.length, c₁.st⟩ ⟨c₂.pc + pre.length, c₂.st⟩ := by
  induction h with
  | refl hw => exact .refl hw
  | @step m a b c hw hs _ ih =>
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
        have hsub : a.pc + pre.length - pre.length = a.pc := Nat.add_sub_cancel a.pc pre.length
        rw [hsub, List.getElem?_append_left (by simp [hlt]), List.getElem?_map, hp]
        rfl
      have hs' : ramStep (pre ++ p.map (Instr.reloc pre.length) ++ post) ⟨a.pc + pre.length, a.st⟩ =
          some ⟨b.pc + pre.length, b.st⟩ := by
        unfold ramStep
        rw [hget]; dsimp only
        rw [execInstr_reloc, ← hs]
      exact .step hw hs' ih

/-! ## Structured Imperative DSL (`Stmt`) and Compositional Execution Rules -/

/-- Structured imperative programs compiling to `List (Instr R S)`. -/
inductive Stmt (R S : Nat) where
  | nop
  | single (i : Instr R S)
  | seq (s₁ s₂ : Stmt R S)
  | ifZero (r : Fin R) (sThen sElse : Stmt R S)
  | whilePos (r : Fin R) (body : Stmt R S)

/-- Compile a structured `Stmt` to a flat `List (Instr R S)` entering at `pc = 0` and exiting
at `pc = (compile s).length`. -/
def Stmt.compile {R S : Nat} : Stmt R S → List (Instr R S)
  | .nop => []
  | .single i => [i]
  | .seq s₁ s₂ =>
    let p₁ := s₁.compile
    let p₂ := s₂.compile
    p₁ ++ p₂.map (Instr.reloc p₁.length)
  | .ifZero r sThen sElse =>
    let pT := sThen.compile
    let pE := sElse.compile
    -- pc 0: jz r (pE.length + 2)
    -- pc 1 .. pE.length: pE (relocated by +1)
    -- pc pE.length + 1: jmp (pE.length + pT.length + 2)
    -- pc pE.length + 2 .. pE.length + pT.length + 1: pT (relocated by +(pE.length + 2))
    [.jz r (pE.length + 2)] ++
      pE.map (Instr.reloc 1) ++
      [.jmp (pE.length + pT.length + 2)] ++
      pT.map (Instr.reloc (pE.length + 2))
  | .whilePos r body =>
    let pB := body.compile
    -- pc 0: jz r (pB.length + 2)
    -- pc 1 .. pB.length: pB (relocated by +1)
    -- pc pB.length + 1: jmp 0
    [.jz r (pB.length + 2)] ++
      pB.map (Instr.reloc 1) ++
      [.jmp 0]

/-- Big-step execution predicate for a compiled `Stmt`: runs `s.compile` from `pc = 0`
to `pc = s.compile.length` in `n` steps with work bound `W`. -/
def Stmt.Runs {R S : Nat} (s : Stmt R S) (W n : Nat) (st₁ st₂ : RAMState R S) : Prop :=
  RunIn s.compile W n ⟨0, st₁⟩ ⟨s.compile.length, st₂⟩

theorem Stmt.Runs.mono_W {R S : Nat} {s : Stmt R S} {W₁ W₂ n st₁ st₂}
    (hle : W₁ ≤ W₂) (h : s.Runs W₁ n st₁ st₂) : s.Runs W₂ n st₁ st₂ :=
  RunIn.mono_W hle h

theorem Stmt.Runs.nop {R S : Nat} {W : Nat} {st : RAMState R S} (hw : st.workBound W) :
    (Stmt.nop : Stmt R S).Runs W 0 st st :=
  RunIn.refl hw

theorem Stmt.Runs.single {R S : Nat} {i : Instr R S} {W : Nat} {st st' : RAMState R S}
    (hw₁ : st.workBound W) (hw₂ : st'.workBound W)
    (heq : execInstr 0 st i = (1, st')) :
    (Stmt.single i).Runs W 1 st st' := by
  refine RunIn.step hw₁ ?_ (RunIn.refl hw₂)
  unfold ramStep Stmt.compile
  simp [heq]

theorem Stmt.Runs.seq {R S : Nat} {s₁ s₂ : Stmt R S} {W n₁ n₂ st₁ st₂ st₃}
    (h₁ : s₁.Runs W n₁ st₁ st₂) (h₂ : s₂.Runs W n₂ st₂ st₃) :
    (Stmt.seq s₁ s₂).Runs W (n₁ + n₂) st₁ st₃ := by
  unfold Stmt.Runs Stmt.compile
  have h1' : RunIn ([] ++ s₁.compile.map (Instr.reloc 0) ++ s₂.compile.map (Instr.reloc s₁.compile.length))
      W n₁ ⟨0 + 0, st₁⟩ ⟨s₁.compile.length + 0, st₂⟩ := h₁.embed
  have hreloc0 : s₁.compile.map (Instr.reloc 0) = s₁.compile := by
    induction s₁.compile with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, ih]
      cases x <;> simp [Instr.reloc]
  simp only [List.nil_append, hreloc0, Nat.add_zero] at h1'
  have h2' : RunIn (s₁.compile ++ s₂.compile.map (Instr.reloc s₁.compile.length) ++ [])
      W n₂ ⟨0 + s₁.compile.length, st₂⟩ ⟨s₂.compile.length + s₁.compile.length, st₃⟩ := h₂.embed
  simp only [List.append_nil, Nat.zero_add] at h2'
  have hlen : (s₁.compile ++ s₂.compile.map (Instr.reloc s₁.compile.length)).length =
      s₂.compile.length + s₁.compile.length := by simp [Nat.add_comm]
  rw [hlen]
  exact h1'.trans h2'

theorem Stmt.Runs.ifZero_true {R S : Nat} {r : Fin R} {sThen sElse : Stmt R S}
    {W n st₁ st₂} (hw₁ : st₁.workBound W) (hz : st₁.reg r = 0)
    (hT : sThen.Runs W n st₁ st₂) :
    (Stmt.ifZero r sThen sElse).Runs W (n + 1) st₁ st₂ := by
  unfold Stmt.Runs Stmt.compile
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
  exact RunIn.step hw₁ hstep hem

theorem Stmt.Runs.ifZero_false {R S : Nat} {r : Fin R} {sThen sElse : Stmt R S}
    {W n st₁ st₂} (hw₁ : st₁.workBound W) (hnz : st₁.reg r ≠ 0)
    (hE : sElse.Runs W n st₁ st₂) :
    (Stmt.ifZero r sThen sElse).Runs W (n + 2) st₁ st₂ := by
  unfold Stmt.Runs Stmt.compile
  set pE := sElse.compile
  set pT := sThen.compile
  set post := [.jmp (pE.length + pT.length + 2)] ++ pT.map (Instr.reloc (pE.length + 2))
  set full := [.jz r (pE.length + 2)] ++ pE.map (Instr.reloc 1) ++ post
  have hstep0 : ramStep full ⟨0, st₁⟩ = some ⟨1, st₁⟩ := by
    unfold ramStep; simp [full, execInstr, hnz]
  have hem : RunIn full W n ⟨0 + 1, st₁⟩ ⟨pE.length + 1, st₂⟩ :=
    hE.embed (pre := [.jz r (pE.length + 2)]) (post := post)
  have hlen : full.length = pE.length + pT.length + 2 := by
    simp [full, post]; omega
  have hget_jmp : full[pE.length + 1]? = some (.jmp (pE.length + pT.length + 2)) := by
    have h1 : ([Instr.jz r (pE.length + 2)] ++ pE.map (Instr.reloc 1)).length = pE.length + 1 := by simp
    simp only [full]
    rw [List.getElem?_append_right (by omega), h1, Nat.sub_self]
    rfl
  have hstep_end : ramStep full ⟨pE.length + 1, st₂⟩ = some ⟨full.length, st₂⟩ := by
    unfold ramStep; rw [hget_jmp, hlen]; rfl
  have hrun_end : RunIn full W (n + 1) ⟨1, st₁⟩ ⟨full.length, st₂⟩ :=
    hem.trans (RunIn.step hE.end_workBound hstep_end (RunIn.refl hE.end_workBound))
  have hfull_eq : [.jz r (pE.length + 2)] ++ pE.map (Instr.reloc 1) ++
      [.jmp (pE.length + pT.length + 2)] ++ pT.map (Instr.reloc (pE.length + 2)) = full := by
    simp [full, post, List.append_assoc]
  rw [hfull_eq]
  exact RunIn.step hw₁ hstep0 hrun_end

theorem Stmt.Runs.whilePos_zero {R S : Nat} {r : Fin R} {body : Stmt R S}
    {W : Nat} {st : RAMState R S} (hw : st.workBound W) (hz : st.reg r = 0) :
    (Stmt.whilePos r body).Runs W 1 st st := by
  unfold Stmt.Runs Stmt.compile
  set pB := body.compile
  have hlen : ([Instr.jz r (pB.length + 2)] ++ pB.map (Instr.reloc 1) ++ [Instr.jmp 0]).length =
      pB.length + 2 := by simp
  rw [hlen]
  refine RunIn.step hw ?_ (RunIn.refl hw)
  unfold ramStep; simp [execInstr, hz]

theorem Stmt.Runs.whilePos_step {R S : Nat} {r : Fin R} {body : Stmt R S}
    {W n₁ n₂ : Nat} {st₁ st₂ st₃ : RAMState R S}
    (hw₁ : st₁.workBound W) (hnz : st₁.reg r ≠ 0)
    (hB : body.Runs W n₁ st₁ st₂)
    (hRest : (Stmt.whilePos r body).Runs W n₂ st₂ st₃) :
    (Stmt.whilePos r body).Runs W (n₁ + 2 + n₂) st₁ st₃ := by
  unfold Stmt.Runs Stmt.compile at hRest ⊢
  set pB := body.compile
  set full := [Instr.jz r (pB.length + 2)] ++ pB.map (Instr.reloc 1) ++ [Instr.jmp 0]
  have hstep0 : ramStep full ⟨0, st₁⟩ = some ⟨1, st₁⟩ := by
    unfold ramStep; simp [full, execInstr, hnz]
  have hem : RunIn full W n₁ ⟨0 + 1, st₁⟩ ⟨pB.length + 1, st₂⟩ :=
    hB.embed (pre := [Instr.jz r (pB.length + 2)]) (post := [Instr.jmp 0])
  have hget_jmp : full[pB.length + 1]? = some (Instr.jmp 0) := by
    have h1 : ([Instr.jz r (pB.length + 2)] ++ pB.map (Instr.reloc 1)).length = pB.length + 1 := by simp
    simp only [full]
    rw [List.getElem?_append_right (by omega), h1, Nat.sub_self]
    rfl
  have hstep_back : ramStep full ⟨pB.length + 1, st₂⟩ = some ⟨0, st₂⟩ := by
    unfold ramStep; rw [hget_jmp]; rfl
  have hiter : RunIn full W (n₁ + 2) ⟨0, st₁⟩ ⟨0, st₂⟩ := by
    have h1 := hem.trans (RunIn.step hB.end_workBound hstep_back (RunIn.refl hB.end_workBound))
    exact RunIn.step hw₁ hstep0 h1
  exact hiter.trans hRest

/-! ## Handy Derived Macros (`setConst`, `addTo`, `cmpEq`) -/

/-- Sequence a list of statements. -/
def Stmt.seqs {R S : Nat} : List (Stmt R S) → Stmt R S
  | [] => .nop
  | [s] => s
  | s :: ss => .seq s (Stmt.seqs ss)

/-- Set register `r` to a small constant `c`. -/
def Stmt.setConst {R S : Nat} (r : Fin R) (c : Nat) : Stmt R S :=
  .seq (.single (.clear r)) (Stmt.seqs (List.replicate c (.single (.inc r))))

/-- Add `src` into `dst` (`dst := dst + src`), clobbering `tmp` (`tmp := 0`), assuming `dst ≠ tmp`, `src ≠ tmp`. -/
def Stmt.addTo {R S : Nat} (dst src tmp : Fin R) : Stmt R S :=
  .seq (.single (.mov tmp src))
    (.whilePos tmp (.seq (.single (.dec tmp)) (.single (.inc dst))))

/-- Set `res := if a == b then 1 else 0`, clobbering `t1, t2` (`res, t1, t2` pairwise distinct, `t1 ≠ b`). -/
def Stmt.cmpEq {R S : Nat} (res a b t1 t2 : Fin R) : Stmt R S :=
  Stmt.seqs
    [ .single (.mov t1 a)
    , .single (.mov t2 b)
    , .setConst res 1
    , .whilePos t1
        (.ifZero t2
          (.seq (.single (.clear res)) (.single (.clear t1)))
          (.seq (.single (.dec t1)) (.single (.dec t2))))
    , .ifZero t2 .nop (.single (.clear res))
    ]

end TM
end LambdaEval
