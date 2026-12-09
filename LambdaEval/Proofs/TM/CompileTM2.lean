import LambdaEval.Defs.TM
import LambdaEval.Proofs.TM.FlatRAM

/-!
# Verified Polynomial-Time Compiler `FlatRAM → FinTM2` (`BinaryTM`)

Compiles any `prog : List (Instr R S)` into a Mathlib `BinaryTM := Turing.TM2ComputableAux Bool Bool`
using unary stacks (`Unit`) for registers and separator-delimited unary stacks (`Bool`) for
memory and auxiliary stacks, and proves the master theorem `toBinaryTM_outputsIn`:
any `RunIn prog W steps ⟨0, RAMState.init R S inp⟩ ⟨endPC, stEnd⟩` (with `endPC ≥ prog.length`)
yields `OutputsIn (toBinaryTM prog) inp stEnd.out (steps * (16 * W + 12) + inp.length + stEnd.out.length + (R + S + 1) * (W + 1) + 6)`.
-/

namespace LambdaEval
namespace TM

open Turing Turing.TM2 StateTransition

/-! ## Section 1: Unary List Encoding (`encodeNatList`) -/

/-- Unary separator-delimited encoding of a list of `Nat`s: `x` encoded as `true^x ++ [false]`. -/
def encodeNatList : List Nat → List Bool
  | [] => []
  | x :: xs => List.replicate x true ++ false :: encodeNatList xs

theorem encodeNatList_length (xs : List Nat) :
    (encodeNatList xs).length = unarySize xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [encodeNatList, unarySize, List.length_append, List.length_replicate,
      List.length_cons, ih]
    omega

/-- Split `encodeNatList mem` at cell index `addr`: returns `(prefixRev, suffix)` where
`prefixRev.reverse ++ suffix = encodeNatList mem` (extending with `false`s if `ext = true`
and `addr ≥ mem.length`), and `suffix` begins at cell `addr`. -/
def memSplit (ext : Bool) : List Nat → Nat → List Bool × List Bool
  | [], 0 => ([], [])
  | [], n + 1 =>
    let (r, s) := memSplit ext [] n
    if ext then (r ++ [false], s) else (r, s)
  | x :: xs, 0 => ([], encodeNatList (x :: xs))
  | x :: xs, n + 1 =>
    let (r, s) := memSplit ext xs n
    (r ++ false :: List.replicate x true, s)

theorem memSplit_false_recombine (mem : List Nat) (addr : Nat) :
    (memSplit false mem addr).1.reverse ++ (memSplit false mem addr).2 = encodeNatList mem := by
  induction mem generalizing addr with
  | nil =>
    induction addr with
    | zero => rfl
    | succ n ih => simpa [memSplit] using ih
  | cons x xs ih =>
    cases addr with
    | zero => simp [memSplit]
    | succ n =>
      simp only [memSplit, List.reverse_append, List.reverse_cons, List.reverse_replicate,
        List.append_assoc, List.cons_append, List.nil_append]
      rw [ih n, encodeNatList]

theorem memSplit_head (ext : Bool) (mem : List Nat) (addr : Nat) :
    (memSplit ext mem addr).2 = encodeNatList (mem.drop addr) := by
  induction mem generalizing addr with
  | nil =>
    induction addr with
    | zero => rfl
    | succ n ih => cases ext <;> simpa [memSplit] using ih
  | cons x xs ih =>
    cases addr with
    | zero => rfl
    | succ n => simpa [memSplit] using ih n

theorem memSplit_true_fst_len (mem : List Nat) (addr : Nat) :
    (memSplit true mem addr).1.length ≤ unarySize mem + addr := by
  induction mem generalizing addr with
  | nil =>
    induction addr with
    | zero => simp [memSplit]
    | succ n ih => simp [memSplit]; omega
  | cons x xs ih =>
    cases addr with
    | zero => simp [memSplit]
    | succ n =>
      have := ih n
      simp only [memSplit, unarySize, List.length_append, List.length_cons, List.length_replicate]
      omega

theorem memSplit_true_set (mem : List Nat) (addr val : Nat) :
    (memSplit true mem addr).1.reverse ++
      (List.replicate val true ++ false :: encodeNatList (mem.drop (addr + 1))) =
      encodeNatList (memSetExt mem addr val) := by
  induction mem generalizing addr with
  | nil =>
    induction addr with
    | zero => simp [memSplit, memSetExt, encodeNatList]
    | succ n ih =>
      simp only [memSplit, ↓reduceIte, memSetExt, encodeNatList, List.replicate_zero,
        List.reverse_append, List.reverse_cons, List.reverse_nil, List.append_assoc,
        List.cons_append, List.nil_append, List.drop_nil] at ih ⊢
      exact congrArg (false :: ·) ih
  | cons x xs ih =>
    cases addr with
    | zero => simp [memSplit, memSetExt, encodeNatList]
    | succ n =>
      simp only [memSplit, memSetExt, encodeNatList, List.reverse_append, List.reverse_cons,
        List.reverse_replicate, List.append_assoc, List.cons_append, List.nil_append,
        List.drop_succ_cons]
      rw [ih n]

/-! ## Section 2: `FinTM2` Architecture (`KIdx`, `Lab`, `Γ`) -/

/-- Stack identifiers of the compiled `FinTM2`. -/
inductive KIdx (R S : Nat) where
  | inp
  | out
  | outRev
  | memL
  | memR
  | tmp
  | reg (r : Fin R)
  | stk (s : Fin S)
  deriving DecidableEq

private def kIdxEquiv (R S : Nat) : KIdx R S ≃ Fin 6 ⊕ (Fin R ⊕ Fin S) where
  toFun
    | .inp => .inl 0
    | .out => .inl 1
    | .outRev => .inl 2
    | .memL => .inl 3
    | .memR => .inl 4
    | .tmp => .inl 5
    | .reg r => .inr (.inl r)
    | .stk s => .inr (.inr s)
  invFun
    | .inl ⟨0, _⟩ => .inp
    | .inl ⟨1, _⟩ => .out
    | .inl ⟨2, _⟩ => .outRev
    | .inl ⟨3, _⟩ => .memL
    | .inl ⟨4, _⟩ => .memR
    | .inl ⟨5, _⟩ => .tmp
    | .inr (.inl r) => .reg r
    | .inr (.inr s) => .stk s
  left_inv x := by cases x <;> rfl
  right_inv y := by
    rcases y with i | (r | s)
    · fin_cases i <;> rfl
    · rfl
    · rfl

instance instFintypeKIdx (R S : Nat) : Fintype (KIdx R S) :=
  Fintype.ofEquiv _ (kIdxEquiv R S).symm

/-- Alphabet of each stack (`Bool` for binary/encoded stacks, `Unit` for unary registers). -/
abbrev kAlpha {R S : Nat} : KIdx R S → Type
  | .inp => Bool
  | .out => Bool
  | .outRev => Bool
  | .memL => Bool
  | .memR => Bool
  | .tmp => Unit
  | .reg _ => Unit
  | .stk _ => Bool

/-- Control labels of the compiled `FinTM2`. -/
inductive Lab (P R S : Nat) where
  | exec (pc : Fin P) (phase : Fin 7)
  | cleanIn
  | cleanMemL
  | cleanReg (r : Fin R)
  | cleanStk (s : Fin S)
  | flushOut
  | done
  deriving DecidableEq

private def labEquiv (P R S : Nat) : Lab P R S ≃ (Fin P × Fin 7) ⊕ (Fin 4 ⊕ (Fin R ⊕ Fin S)) where
  toFun
    | .exec pc ph => .inl (pc, ph)
    | .cleanIn => .inr (.inl 0)
    | .cleanMemL => .inr (.inl 1)
    | .flushOut => .inr (.inl 2)
    | .done => .inr (.inl 3)
    | .cleanReg r => .inr (.inr (.inl r))
    | .cleanStk s => .inr (.inr (.inr s))
  invFun
    | .inl (pc, ph) => .exec pc ph
    | .inr (.inl ⟨0, _⟩) => .cleanIn
    | .inr (.inl ⟨1, _⟩) => .cleanMemL
    | .inr (.inl ⟨2, _⟩) => .flushOut
    | .inr (.inl ⟨3, _⟩) => .done
    | .inr (.inr (.inl r)) => .cleanReg r
    | .inr (.inr (.inr s)) => .cleanStk s
  left_inv x := by cases x <;> rfl
  right_inv y := by
    rcases y with ⟨pc, ph⟩ | (i | (r | s))
    · rfl
    · fin_cases i <;> rfl
    · rfl
    · rfl

instance instFintypeLab (P R S : Nat) : Fintype (Lab P R S) :=
  Fintype.ofEquiv _ (labEquiv P R S).symm

/-- Jump to RAM `pc = t`, or to cleanup `.cleanIn` if `t ≥ P`. -/
def jumpPC {P R S : Nat} (t : Nat) : Lab P R S :=
  if h : t < P then .exec ⟨t, h⟩ 0 else .cleanIn

/-- Entry label for register/stack cleanup chain after `cleanMemL`. -/
def firstCleanReg {P R S : Nat} : Lab P R S :=
  if hR : 0 < R then .cleanReg ⟨0, hR⟩
  else if hS : 0 < S then .cleanStk ⟨0, hS⟩
  else .flushOut

def firstCleanStk {P R S : Nat} : Lab P R S :=
  if hS : 0 < S then .cleanStk ⟨0, hS⟩ else .flushOut

def nextCleanReg {P R S : Nat} (r : Fin R) : Lab P R S :=
  if h : r.val + 1 < R then .cleanReg ⟨r.val + 1, h⟩ else firstCleanStk

def nextCleanStk {P R S : Nat} (s : Fin S) : Lab P R S :=
  if h : s.val + 1 < S then .cleanStk ⟨s.val + 1, h⟩ else .flushOut

/-- Statement for clearing a `Unit`-stack `k` (loop at `self`, exit to `exitLab`). -/
def stmtClearUnit {P R S : Nat} (k : KIdx R S) (_hk : kAlpha k = Unit)
    (self exitLab : Lab P R S) : TM2.Stmt (@kAlpha R S) (Lab P R S) (Option Bool) :=
  TM2.Stmt.pop k (fun _ o => match o with | some _ => some true | none => none)
    (TM2.Stmt.branch (fun v => v.isSome)
      (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => self)))
      (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => exitLab))))

/-- Statement for clearing a `Bool`-stack `k` (loop at `self`, exit to `exitLab`). -/
def stmtClearBool {P R S : Nat} (k : KIdx R S)
    (self exitLab : Lab P R S) : TM2.Stmt (@kAlpha R S) (Lab P R S) (Option Bool) :=
  TM2.Stmt.pop k (fun _ o => match o with | some _ => some true | none => none)
    (TM2.Stmt.branch (fun v => v.isSome)
      (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => self)))
      (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => exitLab))))

/-- Statement for pouring `Unit`-stack `src` onto `Unit`-stack `dst`. -/
def stmtPourUnit {P R S : Nat} (src dst : KIdx R S) (hdst : kAlpha dst = Unit)
    (self exitLab : Lab P R S) : TM2.Stmt (@kAlpha R S) (Lab P R S) (Option Bool) :=
  TM2.Stmt.pop src (fun _ o => match o with | some _ => some true | none => none)
    (TM2.Stmt.branch (fun v => v.isSome)
      (TM2.Stmt.push dst (fun _ => hdst ▸ ())
        (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => self))))
      (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => exitLab))))

/-- Statement for pouring `Bool`-stack `src` onto `Bool`-stack `dst`. -/
def stmtPourBool {P R S : Nat} (src dst : KIdx R S) (hsrc : kAlpha src = Bool) (hdst : kAlpha dst = Bool)
    (self exitLab : Lab P R S) : TM2.Stmt (@kAlpha R S) (Lab P R S) (Option Bool) :=
  TM2.Stmt.pop src (fun _ o => o.map (fun x => hsrc ▸ x))
    (TM2.Stmt.branch (fun v => v.isSome)
      (TM2.Stmt.push dst (fun v => hdst ▸ (v.getD false))
        (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => self))))
      (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => exitLab))))

/-- Compile a single `Instr R S` at `pc : Fin P` across phases `0..6`. -/
def compileInstr {P R S : Nat} (pc : Fin P) (instr : Instr R S) (ph : Fin 7) :
    TM2.Stmt (@kAlpha R S) (Lab P R S) (Option Bool) :=
  let nxt : Lab P R S := jumpPC (pc.val + 1)
  match instr with
  | .inc r =>
    TM2.Stmt.push (.reg r) (fun _ => ()) (TM2.Stmt.goto (fun _ => nxt))
  | .dec r =>
    TM2.Stmt.pop (.reg r) (fun _ _ => none) (TM2.Stmt.goto (fun _ => nxt))
  | .clear r =>
    stmtClearUnit (.reg r) rfl (.exec pc 0) nxt
  | .mov dst src =>
    if dst = src then TM2.Stmt.goto (fun _ => nxt)
    else match ph.val with
      | 0 => stmtClearUnit (.reg dst) rfl (.exec pc 0) (.exec pc 1)
      | 1 =>
        TM2.Stmt.pop (.reg src) (fun _ o => match o with | some _ => some true | none => none)
          (TM2.Stmt.branch (fun v => v.isSome)
            (TM2.Stmt.push (.reg dst) (fun _ => ())
              (TM2.Stmt.push .tmp (fun _ => ())
                (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => .exec pc 1)))))
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => .exec pc 2))))
      | _ => stmtPourUnit .tmp (.reg src) rfl (.exec pc 2) nxt
  | .jz r target =>
    TM2.Stmt.peek (.reg r) (fun _ o => match o with | some _ => some true | none => none)
      (TM2.Stmt.branch (fun v => v.isSome)
        (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => nxt)))
        (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => jumpPC target))))
  | .jmp target =>
    TM2.Stmt.goto (fun _ => jumpPC target)
  | .load dst addr =>
    match ph.val with
    | 0 => -- pop addr → tmp; if some, advance 1 cell (phase 1), else clear dst (phase 2)
      TM2.Stmt.pop (.reg addr) (fun _ o => match o with | some _ => some true | none => none)
        (TM2.Stmt.branch (fun v => v.isSome)
          (TM2.Stmt.push .tmp (fun _ => ())
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => .exec pc 1))))
          (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => .exec pc 2))))
    | 1 => -- advance 1 cell from memL to memR
      TM2.Stmt.pop .memL (fun _ o => o)
        (TM2.Stmt.branch (fun v => v == some true)
          (TM2.Stmt.push .memR (fun _ => true)
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => .exec pc 1))))
          (TM2.Stmt.branch (fun v => v == some false)
            (TM2.Stmt.push .memR (fun _ => false)
              (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => .exec pc 0))))
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => .exec pc 0)))))
    | 2 => stmtClearUnit (.reg dst) rfl (.exec pc 2) (.exec pc 3)
    | 3 => -- copy cell from memL to memR and dst
      TM2.Stmt.pop .memL (fun _ o => o)
        (TM2.Stmt.branch (fun v => v == some true)
          (TM2.Stmt.push .memR (fun _ => true)
            (TM2.Stmt.push (.reg dst) (fun _ => ())
              (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => .exec pc 3)))))
          (TM2.Stmt.branch (fun v => v == some false)
            (TM2.Stmt.push .memR (fun _ => false)
              (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => .exec pc 4))))
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => .exec pc 4)))))
    | 4 => -- restore addr from tmp (or clear tmp if dst = addr)
      if dst = addr then stmtClearUnit .tmp rfl (.exec pc 4) (.exec pc 5)
      else stmtPourUnit .tmp (.reg addr) rfl (.exec pc 4) (.exec pc 5)
    | _ => -- restore memL from memR
      stmtPourBool .memR .memL rfl rfl (.exec pc 5) nxt
  | .store addr val =>
    match ph.val with
    | 0 => -- pop addr → tmp; if some, advance/extend 1 cell (phase 1), else restore addr (phase 2)
      TM2.Stmt.pop (.reg addr) (fun _ o => match o with | some _ => some true | none => none)
        (TM2.Stmt.branch (fun v => v.isSome)
          (TM2.Stmt.push .tmp (fun _ => ())
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => .exec pc 1))))
          (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => .exec pc 2))))
    | 1 => -- advance 1 cell from memL to memR (pushing false if memL empty!)
      TM2.Stmt.pop .memL (fun _ o => o)
        (TM2.Stmt.branch (fun v => v == some true)
          (TM2.Stmt.push .memR (fun _ => true)
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => .exec pc 1))))
          (TM2.Stmt.push .memR (fun _ => false)
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => .exec pc 0)))))
    | 2 => -- restore addr from tmp right now (handles addr = val seamlessly!)
      stmtPourUnit .tmp (.reg addr) rfl (.exec pc 2) (.exec pc 3)
    | 3 => -- discard old cell from memL, then push new false separator
      TM2.Stmt.pop .memL (fun _ o => o)
        (TM2.Stmt.branch (fun v => v == some true)
          (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => .exec pc 3)))
          (TM2.Stmt.push .memL (fun _ => false)
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => .exec pc 4)))))
    | 4 => -- write val trues onto memL, saving val into tmp
      TM2.Stmt.pop (.reg val) (fun _ o => match o with | some _ => some true | none => none)
        (TM2.Stmt.branch (fun v => v.isSome)
          (TM2.Stmt.push .memL (fun _ => true)
            (TM2.Stmt.push .tmp (fun _ => ())
              (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => .exec pc 4)))))
          (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => .exec pc 5))))
    | 5 => -- restore val from tmp
      stmtPourUnit .tmp (.reg val) rfl (.exec pc 5) (.exec pc 6)
    | _ => -- restore memL from memR
      stmtPourBool .memR .memL rfl rfl (.exec pc 6) nxt
  | .stkPush s src =>
    match ph.val with
    | 0 => TM2.Stmt.push (.stk s) (fun _ => false) (TM2.Stmt.goto (fun _ => .exec pc 1))
    | 1 =>
      TM2.Stmt.pop (.reg src) (fun _ o => match o with | some _ => some true | none => none)
        (TM2.Stmt.branch (fun v => v.isSome)
          (TM2.Stmt.push (.stk s) (fun _ => true)
            (TM2.Stmt.push .tmp (fun _ => ())
              (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => .exec pc 1)))))
          (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => .exec pc 2))))
    | _ => stmtPourUnit .tmp (.reg src) rfl (.exec pc 2) nxt
  | .stkPop s dst ok =>
    match ph.val with
    | 0 => stmtClearUnit (.reg dst) rfl (.exec pc 0) (.exec pc 1)
    | 1 => stmtClearUnit (.reg ok) rfl (.exec pc 1) (.exec pc 2)
    | 2 =>
      TM2.Stmt.peek (.stk s) (fun _ o => match o with | some _ => some true | none => none)
        (TM2.Stmt.branch (fun v => v.isSome)
          (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => .exec pc 3)))
          (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => nxt))))
    | 3 =>
      TM2.Stmt.pop (.stk s) (fun _ o => o)
        (TM2.Stmt.branch (fun v => v == some true)
          (TM2.Stmt.push (.reg dst) (fun _ => ())
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => .exec pc 3))))
          (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => .exec pc 4))))
    | 4 => stmtClearUnit (.reg ok) rfl (.exec pc 4) (.exec pc 5)
    | _ => TM2.Stmt.push (.reg ok) (fun _ => ()) (TM2.Stmt.goto (fun _ => nxt))
  | .inPop bit ok =>
    match ph.val with
    | 0 => stmtClearUnit (.reg bit) rfl (.exec pc 0) (.exec pc 1)
    | 1 => stmtClearUnit (.reg ok) rfl (.exec pc 1) (.exec pc 2)
    | _ =>
      TM2.Stmt.pop .inp (fun _ o => o)
        (TM2.Stmt.branch (fun v => v == some true)
          (TM2.Stmt.push (.reg bit) (fun _ => ())
            (if bit = ok then TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => nxt))
             else TM2.Stmt.push (.reg ok) (fun _ => ())
               (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => nxt)))))
          (TM2.Stmt.branch (fun v => v == some false)
            (TM2.Stmt.push (.reg ok) (fun _ => ())
              (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => nxt))))
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => nxt)))))
  | .outPush b =>
    TM2.Stmt.push .outRev (fun _ => b) (TM2.Stmt.goto (fun _ => nxt))

/-- Complete `FinTM2` transition table for `prog : List (Instr R S)`. -/
def compileProg {R S : Nat} (prog : List (Instr R S)) :
    Lab prog.length R S → TM2.Stmt (@kAlpha R S) (Lab prog.length R S) (Option Bool)
  | .exec pc ph => compileInstr pc (prog.get pc) ph
  | .cleanIn => stmtClearBool .inp .cleanIn .cleanMemL
  | .cleanMemL => stmtClearBool .memL .cleanMemL firstCleanReg
  | .cleanReg r => stmtClearUnit (.reg r) rfl (.cleanReg r) (nextCleanReg r)
  | .cleanStk s => stmtClearBool (.stk s) (.cleanStk s) (nextCleanStk s)
  | .flushOut => stmtPourBool .outRev .out rfl rfl .flushOut .done
  | .done => TM2.Stmt.halt

/-- Compiled `FinTM2` machine for `prog : List (Instr R S)`. -/
abbrev toFinTM2 {R S : Nat} (prog : List (Instr R S)) : FinTM2 where
  K := KIdx R S
  k₀ := .inp
  k₁ := .out
  Γ := @kAlpha R S
  Λ := Lab prog.length R S
  main := jumpPC 0
  σ := Option Bool
  initialState := none
  m := compileProg prog

/-- Compiled `BinaryTM` (`Turing.TM2ComputableAux Bool Bool`) for `prog : List (Instr R S)`. -/
def toBinaryTM {R S : Nat} (prog : List (Instr R S)) : BinaryTM where
  tm := toFinTM2 prog
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool

/-! ## Section 3: Configuration Encoding & `ReachesIn` Helper -/

/-- Exact `TM2` stack configuration representing a `RAMState` plus explicit scratch stacks. -/
def mkStk {R S : Nat} (inp out outRev memL memR : List Bool) (tmp : List Unit)
    (reg : Fin R → List Unit) (stk : Fin S → List Bool) : ∀ k : KIdx R S, List (kAlpha k)
  | .inp => inp
  | .out => out
  | .outRev => outRev
  | .memL => memL
  | .memR => memR
  | .tmp => tmp
  | .reg r => reg r
  | .stk s => stk s

/-- Canonical `TM2` stack configuration representing `st : RAMState R S`. -/
def encState {R S : Nat} (st : RAMState R S) : ∀ k : KIdx R S, List (kAlpha k) :=
  mkStk st.inp [] st.out.reverse (encodeNatList st.mem) [] []
    (fun r => List.replicate (st.reg r) ())
    (fun s => encodeNatList (st.stk s))

/-- Canonical `TM2` configuration at `lab : Lab prog.length R S` with stacks `S`. -/
def mkCfg {R S : Nat} (prog : List (Instr R S)) (lab : Option (Lab prog.length R S))
    (S : ∀ k : KIdx R S, List (kAlpha k)) : (toFinTM2 prog).Cfg :=
  ⟨lab, none, S⟩

/-- `ReachesIn f n a b`: `(flip bind f)^[n] a = some b`, in `Prop` for effortless composition. -/
def ReachesIn {α : Type*} (f : α → Option α) (n : Nat) (a b : α) : Prop :=
  (flip bind f)^[n] (some a) = some b

theorem ReachesIn.refl {α : Type*} (f : α → Option α) (a : α) : ReachesIn f 0 a a := rfl

theorem ReachesIn.step {α : Type*} {f : α → Option α} {a b : α} (h : f a = some b) :
    ReachesIn f 1 a b := by
  simpa [ReachesIn, flip] using h

theorem ReachesIn.trans {α : Type*} {f : α → Option α} {n₁ n₂ : Nat} {a b c : α}
    (h₁ : ReachesIn f n₁ a b) (h₂ : ReachesIn f n₂ b c) :
    ReachesIn f (n₁ + n₂) a c := by
  unfold ReachesIn at h₁ h₂ ⊢
  rw [Nat.add_comm, Function.iterate_add_apply, h₁, h₂]

/-! ### Reusable Stack-Update Simplification Lemmas -/

section StkUpd
variable {R S : Nat} [DecidableEq (KIdx R S)] [DecidableEq (Fin R)] [DecidableEq (Fin S)]

private theorem upd_inp (inp inp' out outRev memL memR : List Bool) (tmp : List Unit)
    (reg : Fin R → List Unit) (stk : Fin S → List Bool) :
    Function.update (mkStk inp out outRev memL memR tmp reg stk) .inp inp' =
      mkStk inp' out outRev memL memR tmp reg stk := by
  funext k; cases k <;> simp [Function.update, mkStk]

private theorem upd_out (inp out out' outRev memL memR : List Bool) (tmp : List Unit)
    (reg : Fin R → List Unit) (stk : Fin S → List Bool) :
    Function.update (mkStk inp out outRev memL memR tmp reg stk) .out out' =
      mkStk inp out' outRev memL memR tmp reg stk := by
  funext k; cases k <;> simp [Function.update, mkStk]

private theorem upd_outRev (inp out outRev outRev' memL memR : List Bool) (tmp : List Unit)
    (reg : Fin R → List Unit) (stk : Fin S → List Bool) :
    Function.update (mkStk inp out outRev memL memR tmp reg stk) .outRev outRev' =
      mkStk inp out outRev' memL memR tmp reg stk := by
  funext k; cases k <;> simp [Function.update, mkStk]

private theorem upd_memL (inp out outRev memL memL' memR : List Bool) (tmp : List Unit)
    (reg : Fin R → List Unit) (stk : Fin S → List Bool) :
    Function.update (mkStk inp out outRev memL memR tmp reg stk) .memL memL' =
      mkStk inp out outRev memL' memR tmp reg stk := by
  funext k; cases k <;> simp [Function.update, mkStk]

private theorem upd_memR (inp out outRev memL memR memR' : List Bool) (tmp : List Unit)
    (reg : Fin R → List Unit) (stk : Fin S → List Bool) :
    Function.update (mkStk inp out outRev memL memR tmp reg stk) .memR memR' =
      mkStk inp out outRev memL memR' tmp reg stk := by
  funext k; cases k <;> simp [Function.update, mkStk]

private theorem upd_tmp (inp out outRev memL memR : List Bool) (tmp tmp' : List Unit)
    (reg : Fin R → List Unit) (stk : Fin S → List Bool) :
    Function.update (mkStk inp out outRev memL memR tmp reg stk) .tmp tmp' =
      mkStk inp out outRev memL memR tmp' reg stk := by
  funext k; cases k <;> simp [Function.update, mkStk]

private theorem upd_reg (inp out outRev memL memR : List Bool) (tmp : List Unit)
    (reg : Fin R → List Unit) (stk : Fin S → List Bool) (r : Fin R) (v : List Unit) :
    Function.update (mkStk inp out outRev memL memR tmp reg stk) (.reg r) v =
      mkStk inp out outRev memL memR tmp (Function.update reg r v) stk := by
  funext k; cases k with
  | reg r' =>
    by_cases h : r' = r
    · subst h; simp [Function.update, mkStk]
    · simp [Function.update, mkStk, h]
  | _ => simp [Function.update, mkStk]

private theorem upd_stk (inp out outRev memL memR : List Bool) (tmp : List Unit)
    (reg : Fin R → List Unit) (stk : Fin S → List Bool) (s : Fin S) (v : List Bool) :
    Function.update (mkStk inp out outRev memL memR tmp reg stk) (.stk s) v =
      mkStk inp out outRev memL memR tmp reg (Function.update stk s v) := by
  funext k; cases k with
  | stk s' =>
    by_cases h : s' = s
    · subst h; simp [Function.update, mkStk]
    · simp [Function.update, mkStk, h]
  | _ => simp [Function.update, mkStk]

end StkUpd

/-! ## Section 4: Generic Loop Lemmas (`clearUnit`, `clearBool`, `pourUnit`, `pourBool`) -/

section Loops
variable {R S : Nat} (prog : List (Instr R S))

private theorem run_clearUnit {k : KIdx R S} (hk : kAlpha k = Unit)
    {self exitLab : Lab prog.length R S}
    (hm : compileProg prog self = stmtClearUnit k hk self exitLab) :
    ∀ (S0 : ∀ j : KIdx R S, List (kAlpha j)),
      ReachesIn (toFinTM2 prog).step ((S0 k).length + 1)
        (mkCfg prog (some self) S0)
        (mkCfg prog (some exitLab) (Function.update S0 k [])) := by
  intro S0
  generalize hxs : S0 k = xs
  induction xs generalizing S0 with
  | nil =>
    have hstep : (toFinTM2 prog).step (mkCfg prog (some self) S0) =
        some (mkCfg prog (some exitLab) (Function.update S0 k [])) := by
      simp only [FinTM2.step, TM2.step, toFinTM2, mkCfg, hm, stmtClearUnit, TM2.stepAux, hxs,
        List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil]
      try rfl
    exact ReachesIn.step hstep
  | cons x xs ih =>
    have hstep : (toFinTM2 prog).step (mkCfg prog (some self) S0) =
        some (mkCfg prog (some self) (Function.update S0 k xs)) := by
      simp only [FinTM2.step, TM2.step, toFinTM2, mkCfg, hm, stmtClearUnit, TM2.stepAux, hxs,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons]
      try rfl
    have hrest := ih (Function.update S0 k xs) (by simp)
    rw [Function.update_idem] at hrest
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm] using (ReachesIn.step hstep).trans hrest

private theorem run_clearBool {k : KIdx R S}
    {self exitLab : Lab prog.length R S}
    (hm : compileProg prog self = stmtClearBool k self exitLab) :
    ∀ (S0 : ∀ j : KIdx R S, List (kAlpha j)),
      ReachesIn (toFinTM2 prog).step ((S0 k).length + 1)
        (mkCfg prog (some self) S0)
        (mkCfg prog (some exitLab) (Function.update S0 k [])) := by
  intro S0
  generalize hxs : S0 k = xs
  induction xs generalizing S0 with
  | nil =>
    have hstep : (toFinTM2 prog).step (mkCfg prog (some self) S0) =
        some (mkCfg prog (some exitLab) (Function.update S0 k [])) := by
      simp only [FinTM2.step, TM2.step, toFinTM2, mkCfg, hm, stmtClearBool, TM2.stepAux, hxs,
        List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil]
      try rfl
    exact ReachesIn.step hstep
  | cons x xs ih =>
    have hstep : (toFinTM2 prog).step (mkCfg prog (some self) S0) =
        some (mkCfg prog (some self) (Function.update S0 k xs)) := by
      simp only [FinTM2.step, TM2.step, toFinTM2, mkCfg, hm, stmtClearBool, TM2.stepAux, hxs,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons]
      try rfl
    have hrest := ih (Function.update S0 k xs) (by simp)
    rw [Function.update_idem] at hrest
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm] using (ReachesIn.step hstep).trans hrest

private theorem run_pourUnit {src dst : KIdx R S} (hsrc : kAlpha src = Unit) (hdst : kAlpha dst = Unit)
    (hne : src ≠ dst)
    {self exitLab : Lab prog.length R S}
    (hm : compileProg prog self = stmtPourUnit src dst hdst self exitLab) :
    ∀ (S0 : ∀ j : KIdx R S, List (kAlpha j)),
      ReachesIn (toFinTM2 prog).step ((S0 src).length + 1)
        (mkCfg prog (some self) S0)
        (mkCfg prog (some exitLab)
          (Function.update (Function.update S0 src []) dst
            (List.replicate (S0 src).length (hdst ▸ ()) ++ S0 dst))) := by
  intro S0
  generalize hxs : S0 src = xs
  induction xs generalizing S0 with
  | nil =>
    have hstep : (toFinTM2 prog).step (mkCfg prog (some self) S0) =
        some (mkCfg prog (some exitLab) (Function.update S0 src [])) := by
      simp only [FinTM2.step, TM2.step, toFinTM2, mkCfg, hm, stmtPourUnit, TM2.stepAux, hxs,
        List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil]
      try rfl
    have heq : Function.update (Function.update S0 src []) dst
        (List.replicate 0 (hdst ▸ ()) ++ S0 dst) = Function.update S0 src [] := by
      funext k
      by_cases h1 : k = dst
      · subst h1; simp [hne.symm]
      · simp [h1]
    simp only [List.length_nil]
    rw [heq]; exact ReachesIn.step hstep
  | cons x xs ih =>
    have hstep : (toFinTM2 prog).step (mkCfg prog (some self) S0) =
        some (mkCfg prog (some self)
          (Function.update (Function.update S0 src xs) dst ((hdst ▸ ()) :: S0 dst))) := by
      simp only [FinTM2.step, TM2.step, toFinTM2, mkCfg, hm, stmtPourUnit, TM2.stepAux, hxs,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons]
      try rfl
      congr 2
      try rw [Function.update_of_ne hne.symm]
      try rfl
    have hrest := ih (Function.update (Function.update S0 src xs) dst ((hdst ▸ ()) :: S0 dst))
      (by simp [hne])
    have heq : Function.update
        (Function.update (Function.update (Function.update S0 src xs) dst ((hdst ▸ ()) :: S0 dst)) src [])
        dst (List.replicate xs.length (hdst ▸ ()) ++
          Function.update (Function.update S0 src xs) dst ((hdst ▸ ()) :: S0 dst) dst) =
        Function.update (Function.update S0 src []) dst
          (List.replicate (x :: xs).length (hdst ▸ ()) ++ S0 dst) := by
      funext k
      by_cases h1 : k = dst
      · subst h1
        simp only [Function.update_self, List.length_cons]
        rw [List.replicate_succ', List.append_assoc, List.singleton_append]
      · by_cases h2 : k = src
        · subst h2; simp [h1]
        · simp [h1, h2]
    rw [heq] at hrest
    have hlen : (x :: xs).length + 1 = 1 + (xs.length + 1) := by simp; omega
    rw [hlen]
    exact (ReachesIn.step hstep).trans hrest

private theorem run_pourBool {src dst : KIdx R S} (hsrc : kAlpha src = Bool) (hdst : kAlpha dst = Bool)
    (hne : src ≠ dst)
    {self exitLab : Lab prog.length R S}
    (hm : compileProg prog self = stmtPourBool src dst hsrc hdst self exitLab) :
    ∀ (S0 : ∀ j : KIdx R S, List (kAlpha j)),
      ReachesIn (toFinTM2 prog).step ((S0 src).length + 1)
        (mkCfg prog (some self) S0)
        (mkCfg prog (some exitLab)
          (Function.update (Function.update S0 src []) dst
            (((S0 src).map (fun x => hdst ▸ (hsrc ▸ x : Bool))).reverse ++ S0 dst))) := by
  intro S0
  generalize hxs : S0 src = xs
  induction xs generalizing S0 with
  | nil =>
    have hstep : (toFinTM2 prog).step (mkCfg prog (some self) S0) =
        some (mkCfg prog (some exitLab) (Function.update S0 src [])) := by
      simp only [FinTM2.step, TM2.step, toFinTM2, mkCfg, hm, stmtPourBool, TM2.stepAux, hxs,
        List.head?_nil, Option.map_none, Option.isSome_none, Bool.cond_false, List.tail_nil]
      try rfl
    have heq : Function.update (Function.update S0 src []) dst
        ((List.map (fun x => hdst ▸ (hsrc ▸ x : Bool)) []).reverse ++ S0 dst) =
        Function.update S0 src [] := by
      funext k
      by_cases h1 : k = dst
      · subst h1; simp [hne.symm]
      · simp [h1]
    simp only [List.length_nil]
    rw [heq]; exact ReachesIn.step hstep
  | cons x xs ih =>
    have hstep : (toFinTM2 prog).step (mkCfg prog (some self) S0) =
        some (mkCfg prog (some self)
          (Function.update (Function.update S0 src xs) dst ((hdst ▸ (hsrc ▸ x : Bool)) :: S0 dst))) := by
      simp only [FinTM2.step, TM2.step, toFinTM2, mkCfg, hm, stmtPourBool, TM2.stepAux, hxs,
        List.head?_cons, Option.map_some, Option.isSome_some, Bool.cond_true, Option.getD_some,
        List.tail_cons]
      try rfl
      congr 2
      try rw [Function.update_of_ne hne.symm]
      try rfl
    have hrest := ih (Function.update (Function.update S0 src xs) dst ((hdst ▸ (hsrc ▸ x : Bool)) :: S0 dst))
      (by simp [hne])
    have heq : Function.update
        (Function.update (Function.update (Function.update S0 src xs) dst ((hdst ▸ (hsrc ▸ x : Bool)) :: S0 dst)) src [])
        dst ((List.map (fun y => hdst ▸ (hsrc ▸ y : Bool)) xs).reverse ++
          Function.update (Function.update S0 src xs) dst ((hdst ▸ (hsrc ▸ x : Bool)) :: S0 dst) dst) =
        Function.update (Function.update S0 src []) dst
          ((List.map (fun y => hdst ▸ (hsrc ▸ y : Bool)) (x :: xs)).reverse ++ S0 dst) := by
      funext k
      by_cases h1 : k = dst
      · subst h1
        simp only [Function.update_self, List.map_cons, List.reverse_cons, List.append_assoc,
          List.singleton_append]
      · by_cases h2 : k = src
        · subst h2; simp [h1]
        · simp [h1, h2]
    rw [heq] at hrest
    have hlen : (x :: xs).length + 1 = 1 + (xs.length + 1) := by simp; omega
    rw [hlen]
    exact (ReachesIn.step hstep).trans hrest

end Loops

/-! ## Section 5: Single-Instruction Simulation (`sim_instr`) -/

section SimInstr
variable {R S : Nat} (prog : List (Instr R S))

/-- Advance `memL` by 1 cell into `memR` (for `load`, `ext = false`, or `store`, `ext = true`). -/
private theorem sim_mem_skip_cell {pc : Fin prog.length} {ext : Bool}
    (hph1 : compileProg prog (Lab.exec pc 1) =
      if ext then
        TM2.Stmt.pop KIdx.memL (fun _ o => o)
          (TM2.Stmt.branch (fun v => v == some true)
            (TM2.Stmt.push KIdx.memR (fun _ => true)
              (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => Lab.exec pc 1))))
            (TM2.Stmt.push KIdx.memR (fun _ => false)
              (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => Lab.exec pc 0)))))
      else
        TM2.Stmt.pop KIdx.memL (fun _ o => o)
          (TM2.Stmt.branch (fun v => v == some true)
            (TM2.Stmt.push KIdx.memR (fun _ => true)
              (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => Lab.exec pc 1))))
            (TM2.Stmt.branch (fun v => v == some false)
              (TM2.Stmt.push KIdx.memR (fun _ => false)
                (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => Lab.exec pc 0))))
              (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => Lab.exec pc 0)))))) :
    ∀ (inp out outRev memR : List Bool) (tmp : List Unit) (reg : Fin R → List Unit)
      (stk : Fin S → List Bool) (mem : List Nat),
      match mem with
      | [] =>
        ReachesIn (toFinTM2 prog).step 1
          (mkCfg prog (some (Lab.exec pc 1)) (mkStk inp out outRev [] memR tmp reg stk))
          (mkCfg prog (some (Lab.exec pc 0))
            (mkStk inp out outRev [] (if ext then false :: memR else memR) tmp reg stk))
      | x :: xs =>
        ReachesIn (toFinTM2 prog).step (x + 1)
          (mkCfg prog (some (Lab.exec pc 1))
            (mkStk inp out outRev (encodeNatList (x :: xs)) memR tmp reg stk))
          (mkCfg prog (some (Lab.exec pc 0))
            (mkStk inp out outRev (encodeNatList xs) (false :: List.replicate x true ++ memR) tmp reg stk)) := by
  intro inp out outRev memR tmp reg stk mem
  cases mem with
  | nil =>
    refine ReachesIn.step ?_
    cases ext <;> simp [FinTM2.step, TM2.step, toFinTM2, mkCfg, hph1, TM2.stepAux, mkStk,
      upd_memL, upd_memR] <;> try rfl
  | cons x xs =>
    -- Prove for arbitrary prefix `k` of `true`s before `false :: encodeNatList xs`
    suffices ∀ (k : Nat) (mr : List Bool),
        ReachesIn (toFinTM2 prog).step (k + 1)
          (mkCfg prog (some (Lab.exec pc 1))
            (mkStk inp out outRev (List.replicate k true ++ false :: encodeNatList xs) mr tmp reg stk))
          (mkCfg prog (some (Lab.exec pc 0))
            (mkStk inp out outRev (encodeNatList xs) (false :: List.replicate k true ++ mr) tmp reg stk)) by
      exact this x memR
    intro k
    induction k with
    | zero =>
      intro mr
      refine ReachesIn.step ?_
      cases ext <;> simp [FinTM2.step, TM2.step, toFinTM2, mkCfg, hph1, TM2.stepAux, mkStk,
        upd_memL, upd_memR] <;> try rfl
    | succ m ih =>
      intro mr
      have hstep : (toFinTM2 prog).step
          (mkCfg prog (some (Lab.exec pc 1))
            (mkStk inp out outRev (List.replicate (m + 1) true ++ false :: encodeNatList xs) mr tmp reg stk)) =
          some (mkCfg prog (some (Lab.exec pc 1))
            (mkStk inp out outRev (List.replicate m true ++ false :: encodeNatList xs) (true :: mr) tmp reg stk)) := by
        cases ext <;> simp [FinTM2.step, TM2.step, toFinTM2, mkCfg, hph1, TM2.stepAux, mkStk,
          upd_memL, upd_memR, List.replicate_succ] <;> try rfl
      have hrest := ih (true :: mr)
      have heq : false :: List.replicate m true ++ true :: mr =
          false :: List.replicate (m + 1) true ++ mr := by
        simp only [List.cons_append, List.cons.injEq, true_and]
        rw [List.replicate_succ', List.append_assoc, List.singleton_append]
      rw [heq] at hrest
      have hlen : m + 1 + 1 = 1 + (m + 1) := by omega
      rw [hlen]
      exact (ReachesIn.step hstep).trans hrest

/-- Full advance loop (phases 0 & 1) for `load` (`ext = false`) and `store` (`ext = true`):
advances `n` cells from `memL = encodeNatList mem` into `memR`, saving `n` into `tmp`. -/
private theorem sim_mem_advance {pc : Fin prog.length} {addr : Fin R} {ext : Bool}
    (hph0 : compileProg prog (Lab.exec pc 0) =
      TM2.Stmt.pop (KIdx.reg addr) (fun _ o => match o with | some _ => some true | none => none)
        (TM2.Stmt.branch (fun v => v.isSome)
          (TM2.Stmt.push KIdx.tmp (fun _ => ())
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => Lab.exec pc 1))))
          (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => Lab.exec pc 2)))))
    (hph1 : compileProg prog (Lab.exec pc 1) =
      if ext then
        TM2.Stmt.pop KIdx.memL (fun _ o => o)
          (TM2.Stmt.branch (fun v => v == some true)
            (TM2.Stmt.push KIdx.memR (fun _ => true)
              (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => Lab.exec pc 1))))
            (TM2.Stmt.push KIdx.memR (fun _ => false)
              (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => Lab.exec pc 0)))))
      else
        TM2.Stmt.pop KIdx.memL (fun _ o => o)
          (TM2.Stmt.branch (fun v => v == some true)
            (TM2.Stmt.push KIdx.memR (fun _ => true)
              (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => Lab.exec pc 1))))
            (TM2.Stmt.branch (fun v => v == some false)
              (TM2.Stmt.push KIdx.memR (fun _ => false)
                (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => Lab.exec pc 0))))
              (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => Lab.exec pc 0)))))) :
    ∀ (n : Nat) (inp out outRev memR : List Bool) (tLen : Nat) (reg : Fin R → List Unit)
      (stk : Fin S → List Bool) (mem : List Nat),
      reg addr = List.replicate n () →
      ∃ steps, steps ≤ n + (memSplit ext mem n).1.length + n + 1 ∧
        ReachesIn (toFinTM2 prog).step steps
          (mkCfg prog (some (Lab.exec pc 0))
            (mkStk inp out outRev (encodeNatList mem) memR (List.replicate tLen ()) reg stk))
          (mkCfg prog (some (Lab.exec pc 2))
            (mkStk inp out outRev (memSplit ext mem n).2 ((memSplit ext mem n).1 ++ memR)
              (List.replicate (tLen + n) ()) (Function.update reg addr []) stk)) := by
  intro n
  induction n with
  | zero =>
    intro inp out outRev memR tLen reg stk mem hreg
    refine ⟨1, by omega, ReachesIn.step ?_⟩
    have hms : memSplit ext mem 0 = ([], encodeNatList mem) := by cases mem <;> rfl
    rw [hms]
    simp only [FinTM2.step, TM2.step, toFinTM2, mkCfg, hph0, TM2.stepAux, mkStk, hreg,
      List.replicate_zero, List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil,
      upd_reg, List.nil_append, Nat.add_zero]
    try rfl
  | succ k ih =>
    intro inp out outRev memR tLen reg stk mem hreg
    have hstep0 : (toFinTM2 prog).step
        (mkCfg prog (some (Lab.exec pc 0))
          (mkStk inp out outRev (encodeNatList mem) memR (List.replicate tLen ()) reg stk)) =
        some (mkCfg prog (some (Lab.exec pc 1))
          (mkStk inp out outRev (encodeNatList mem) memR (List.replicate (tLen + 1) ())
            (Function.update reg addr (List.replicate k ())) stk)) := by
      simp only [FinTM2.step, TM2.step, toFinTM2, mkCfg, hph0, TM2.stepAux, mkStk, hreg,
        List.replicate_succ, List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons,
        upd_reg, upd_tmp]
      try rfl
    cases mem with
    | nil =>
      have hskip := sim_mem_skip_cell prog hph1 inp out outRev memR (List.replicate (tLen + 1) ())
        (Function.update reg addr (List.replicate k ())) stk []
      obtain ⟨s', hs', hrest⟩ := ih inp out outRev (if ext then false :: memR else memR) (tLen + 1)
        (Function.update reg addr (List.replicate k ())) stk [] (by simp)
      rw [Function.update_idem] at hrest
      have hms_eq : (memSplit ext [] (k + 1)).2 = (memSplit ext [] k).2 ∧
          (memSplit ext [] (k + 1)).1 ++ memR =
            (memSplit ext [] k).1 ++ (if ext then false :: memR else memR) := by
        cases ext <;> simp [memSplit, List.append_assoc]
      have hlen_le : (memSplit ext [] k).1.length ≤ (memSplit ext [] (k + 1)).1.length := by
        cases ext <;> simp [memSplit]
      have ht_eq : tLen + 1 + k = tLen + (k + 1) := by omega
      rw [← hms_eq.1, ← hms_eq.2, ht_eq] at hrest
      refine ⟨1 + 1 + s', by omega, ((ReachesIn.step hstep0).trans hskip).trans hrest⟩
    | cons x xs =>
      have hskip := sim_mem_skip_cell prog hph1 inp out outRev memR (List.replicate (tLen + 1) ())
        (Function.update reg addr (List.replicate k ())) stk (x :: xs)
      obtain ⟨s', hs', hrest⟩ := ih inp out outRev (false :: List.replicate x true ++ memR) (tLen + 1)
        (Function.update reg addr (List.replicate k ())) stk xs (by simp)
      rw [Function.update_idem] at hrest
      have hms1 : (memSplit ext (x :: xs) (k + 1)).1 =
          (memSplit ext xs k).1 ++ false :: List.replicate x true := rfl
      have hms2 : (memSplit ext (x :: xs) (k + 1)).2 = (memSplit ext xs k).2 := rfl
      have hlen_eq : (memSplit ext (x :: xs) (k + 1)).1.length =
          (memSplit ext xs k).1.length + (x + 1) := by
        rw [hms1]; simp <;> omega
      have happ : (memSplit ext xs k).1 ++ (false :: List.replicate x true ++ memR) =
          (memSplit ext (x :: xs) (k + 1)).1 ++ memR := by
        rw [hms1, List.append_assoc]
      have ht_eq : tLen + 1 + k = tLen + (k + 1) := by omega
      rw [← hms2, happ, ht_eq] at hrest
      refine ⟨1 + (x + 1) + s', by omega, ((ReachesIn.step hstep0).trans hskip).trans hrest⟩

/-- Copy one cell from `memL = encodeNatList xs` into `memR` and `reg dst` (phase 3 of `load`). -/
private theorem sim_load_copy_cell {pc : Fin prog.length} {dst : Fin R}
    (hph3 : compileProg prog (Lab.exec pc 3) =
      TM2.Stmt.pop KIdx.memL (fun _ o => o)
        (TM2.Stmt.branch (fun v => v == some true)
          (TM2.Stmt.push KIdx.memR (fun _ => true)
            (TM2.Stmt.push (KIdx.reg dst) (fun _ => ())
              (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => Lab.exec pc 3)))))
          (TM2.Stmt.branch (fun v => v == some false)
            (TM2.Stmt.push KIdx.memR (fun _ => false)
              (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => Lab.exec pc 4))))
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => Lab.exec pc 4)))))) :
    ∀ (inp out outRev memR : List Bool) (tmp : List Unit) (reg : Fin R → List Unit)
      (stk : Fin S → List Bool) (xs : List Nat),
      reg dst = [] →
      ∃ steps preR sufL,
        steps ≤ xs.getD 0 0 + 1 ∧
        preR.reverse ++ sufL = encodeNatList xs ∧
        ReachesIn (toFinTM2 prog).step steps
          (mkCfg prog (some (Lab.exec pc 3))
            (mkStk inp out outRev (encodeNatList xs) memR tmp reg stk))
          (mkCfg prog (some (Lab.exec pc 4))
            (mkStk inp out outRev sufL (preR ++ memR) tmp
              (Function.update reg dst (List.replicate (xs.getD 0 0) ())) stk)) := by
  intro inp out outRev memR tmp reg stk xs hdst
  cases xs with
  | nil =>
    refine ⟨1, [], [], by simp, rfl, ReachesIn.step ?_⟩
    have hupd : Function.update reg dst [] = reg := by
      funext r; by_cases h : r = dst; subst h; simp [hdst]; simp [h]
    simp [FinTM2.step, TM2.step, toFinTM2, mkCfg, hph3, TM2.stepAux, mkStk, encodeNatList,
      upd_memL, hupd] <;> try rfl
  | cons x rest =>
    suffices ∀ (k d : Nat) (mr : List Bool),
        ReachesIn (toFinTM2 prog).step (k + 1)
          (mkCfg prog (some (Lab.exec pc 3))
            (mkStk inp out outRev (List.replicate k true ++ false :: encodeNatList rest) mr tmp
              (Function.update reg dst (List.replicate d ())) stk))
          (mkCfg prog (some (Lab.exec pc 4))
            (mkStk inp out outRev (encodeNatList rest) (false :: List.replicate k true ++ mr) tmp
              (Function.update reg dst (List.replicate (d + k) ())) stk)) by
      have h0 := this x 0 memR
      have hupd : Function.update reg dst (List.replicate 0 ()) = reg := by
        funext r; by_cases h : r = dst; subst h; simp [hdst]; simp [h]
      rw [hupd, Nat.zero_add] at h0
      refine ⟨x + 1, false :: List.replicate x true, encodeNatList rest, by simp, ?_, h0⟩
      simp [encodeNatList]
    intro k
    induction k with
    | zero =>
      intro d mr
      refine ReachesIn.step ?_
      simp [FinTM2.step, TM2.step, toFinTM2, mkCfg, hph3, TM2.stepAux, mkStk,
        upd_memL, upd_memR] <;> try rfl
    | succ m ih =>
      intro d mr
      have hstep : (toFinTM2 prog).step
          (mkCfg prog (some (Lab.exec pc 3))
            (mkStk inp out outRev (List.replicate (m + 1) true ++ false :: encodeNatList rest) mr tmp
              (Function.update reg dst (List.replicate d ())) stk)) =
          some (mkCfg prog (some (Lab.exec pc 3))
            (mkStk inp out outRev (List.replicate m true ++ false :: encodeNatList rest) (true :: mr) tmp
              (Function.update reg dst (List.replicate (d + 1) ())) stk)) := by
        simp [FinTM2.step, TM2.step, toFinTM2, mkCfg, hph3, TM2.stepAux, mkStk,
          upd_memL, upd_memR, upd_reg, List.replicate_succ] <;> try rfl
      have hrest := ih (d + 1) (true :: mr)
      have heq1 : false :: List.replicate m true ++ true :: mr =
          false :: List.replicate (m + 1) true ++ mr := by
        simp only [List.cons_append, List.cons.injEq, true_and]
        rw [List.replicate_succ', List.append_assoc, List.singleton_append]
      have heq2 : d + 1 + m = d + (m + 1) := by omega
      rw [heq1, heq2] at hrest
      have hlen : m + 1 + 1 = 1 + (m + 1) := by omega
      rw [hlen]
      exact (ReachesIn.step hstep).trans hrest

/-- Discard old cell from `memL` and push fresh `false` separator (phase 3 of `store`). -/
private theorem sim_store_discard_cell {pc : Fin prog.length}
    (hph3 : compileProg prog (Lab.exec pc 3) =
      TM2.Stmt.pop KIdx.memL (fun _ o => o)
        (TM2.Stmt.branch (fun v => v == some true)
          (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => Lab.exec pc 3)))
          (TM2.Stmt.push KIdx.memL (fun _ => false)
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => Lab.exec pc 4)))))) :
    ∀ (inp out outRev memR : List Bool) (tmp : List Unit) (reg : Fin R → List Unit)
      (stk : Fin S → List Bool) (xs : List Nat),
      ReachesIn (toFinTM2 prog).step (xs.getD 0 0 + 1)
        (mkCfg prog (some (Lab.exec pc 3))
          (mkStk inp out outRev (encodeNatList xs) memR tmp reg stk))
        (mkCfg prog (some (Lab.exec pc 4))
          (mkStk inp out outRev (false :: encodeNatList (xs.drop 1)) memR tmp reg stk)) := by
  intro inp out outRev memR tmp reg stk xs
  cases xs with
  | nil =>
    refine ReachesIn.step ?_
    simp [FinTM2.step, TM2.step, toFinTM2, mkCfg, hph3, TM2.stepAux, mkStk, encodeNatList, upd_memL] <;> try rfl
  | cons x rest =>
    suffices ∀ k, ReachesIn (toFinTM2 prog).step (k + 1)
        (mkCfg prog (some (Lab.exec pc 3))
          (mkStk inp out outRev (List.replicate k true ++ false :: encodeNatList rest) memR tmp reg stk))
        (mkCfg prog (some (Lab.exec pc 4))
          (mkStk inp out outRev (false :: encodeNatList rest) memR tmp reg stk)) by
      simpa [encodeNatList] using this x
    intro k
    induction k with
    | zero =>
      refine ReachesIn.step ?_
      simp [FinTM2.step, TM2.step, toFinTM2, mkCfg, hph3, TM2.stepAux, mkStk, upd_memL] <;> try rfl
    | succ m ih =>
      have hstep : (toFinTM2 prog).step
          (mkCfg prog (some (Lab.exec pc 3))
            (mkStk inp out outRev (List.replicate (m + 1) true ++ false :: encodeNatList rest) memR tmp reg stk)) =
          some (mkCfg prog (some (Lab.exec pc 3))
            (mkStk inp out outRev (List.replicate m true ++ false :: encodeNatList rest) memR tmp reg stk)) := by
        simp [FinTM2.step, TM2.step, toFinTM2, mkCfg, hph3, TM2.stepAux, mkStk, upd_memL,
          List.replicate_succ] <;> try rfl
      have hlen : m + 1 + 1 = 1 + (m + 1) := by omega
      rw [hlen]
      exact (ReachesIn.step hstep).trans ih

/-- Write `k` `true`s onto a `Bool` stack `bStk` while pouring `reg r` into `tmp`!
Reused for both `store` phase 4 (`bStk = KIdx.memL`) and `stkPush` phase 1 (`bStk = KIdx.stk s`). -/
private theorem sim_write_trues {pc : Fin prog.length} {ph self nextPh : Fin 7}
    {r : Fin R} {bStk : KIdx R S} (hb : kAlpha bStk = Bool)
    (hself : ph = self)
    (hm : compileProg prog (Lab.exec pc self) =
      TM2.Stmt.pop (KIdx.reg r) (fun _ o => match o with | some _ => some true | none => none)
        (TM2.Stmt.branch (fun v => v.isSome)
          (TM2.Stmt.push bStk (fun _ => hb ▸ true)
            (TM2.Stmt.push KIdx.tmp (fun _ => ())
              (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => Lab.exec pc self)))))
          (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => Lab.exec pc nextPh)))))
    (hne_r : bStk ≠ KIdx.reg r) (hne_t : bStk ≠ KIdx.tmp) :
    ∀ (k tLen : Nat) (S0 : ∀ j : KIdx R S, List (kAlpha j)),
      S0 (KIdx.reg r) = List.replicate k () →
      S0 KIdx.tmp = List.replicate tLen () →
      ReachesIn (toFinTM2 prog).step (k + 1)
        (mkCfg prog (some (Lab.exec pc self)) S0)
        (mkCfg prog (some (Lab.exec pc nextPh))
          (Function.update (Function.update (Function.update S0 (KIdx.reg r) []) bStk
            (List.replicate k (hb ▸ true) ++ S0 bStk)) KIdx.tmp (List.replicate (tLen + k) ()))) := by
  intro k
  induction k with
  | zero =>
    intro tLen S0 hr ht
    refine ReachesIn.step ?_
    simp only [FinTM2.step, TM2.step, toFinTM2, mkCfg, hm, TM2.stepAux, hr,
      List.replicate_zero, List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil]
    try rfl
    congr 2; funext j
    by_cases h1 : j = KIdx.tmp
    · subst h1; simp [ht]
    · by_cases h2 : j = bStk
      · subst h2; simp [h1, hne_r]
      · by_cases h3 : j = KIdx.reg r
        · subst h3; simp [h1, h2]
        · simp [h1, h2, h3]
  | succ m ih =>
    intro tLen S0 hr ht
    have hstep : (toFinTM2 prog).step (mkCfg prog (some (Lab.exec pc self)) S0) =
        some (mkCfg prog (some (Lab.exec pc self))
          (Function.update (Function.update (Function.update S0 (KIdx.reg r) (List.replicate m ()))
            bStk ((hb ▸ true) :: S0 bStk)) KIdx.tmp (List.replicate (tLen + 1) ()))) := by
      simp only [FinTM2.step, TM2.step, toFinTM2, mkCfg, hm, TM2.stepAux, hr,
        List.replicate_succ, List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons]
      try rfl
      congr 2; funext j
      by_cases h1 : j = KIdx.tmp
      · subst h1; simp [hne_t.symm, ht]
      · by_cases h2 : j = bStk
        · subst h2; simp [h1, hne_r]
        · by_cases h3 : j = KIdx.reg r
          · subst h3; simp [h1, h2]
          · simp [h1, h2, h3]
    have hrest := ih (tLen + 1)
      (Function.update (Function.update (Function.update S0 (KIdx.reg r) (List.replicate m ()))
        bStk ((hb ▸ true) :: S0 bStk)) KIdx.tmp (List.replicate (tLen + 1) ()))
      (by simp [hne_r.symm]) (by simp)
    have heq : Function.update
        (Function.update (Function.update
          (Function.update (Function.update (Function.update S0 (KIdx.reg r) (List.replicate m ()))
            bStk ((hb ▸ true) :: S0 bStk)) KIdx.tmp (List.replicate (tLen + 1) ()))
          (KIdx.reg r) [])
          bStk (List.replicate m (hb ▸ true) ++
            Function.update (Function.update (Function.update S0 (KIdx.reg r) (List.replicate m ()))
              bStk ((hb ▸ true) :: S0 bStk)) KIdx.tmp (List.replicate (tLen + 1) ()) bStk))
        KIdx.tmp (List.replicate (tLen + 1 + m) ()) =
        Function.update (Function.update (Function.update S0 (KIdx.reg r) []) bStk
          (List.replicate (m + 1) (hb ▸ true) ++ S0 bStk)) KIdx.tmp (List.replicate (tLen + (m + 1)) ()) := by
      funext j
      by_cases h1 : j = KIdx.tmp
      · subst h1; simp only [Function.update_self]; congr 1; omega
      · by_cases h2 : j = bStk
        · subst h2
          simp only [Function.update_of_ne h1, Function.update_self]
          rw [List.replicate_succ', List.append_assoc, List.singleton_append]
        · by_cases h3 : j = KIdx.reg r
          · subst h3; simp [h1, h2]
          · simp [h1, h2, h3]
    rw [heq] at hrest
    have hlen : m + 1 + 1 = 1 + (m + 1) := by omega
    rw [hlen]
    exact (ReachesIn.step hstep).trans hrest

/-- Pop one `Nat` from `stk s = encodeNatList (x :: xs)` into `reg dst` (phase 3 of `stkPop`). -/
private theorem sim_stkPop_read {pc : Fin prog.length} {s : Fin S} {dst : Fin R}
    (hph3 : compileProg prog (Lab.exec pc 3) =
      TM2.Stmt.pop (KIdx.stk s) (fun _ o => o)
        (TM2.Stmt.branch (fun v => v == some true)
          (TM2.Stmt.push (KIdx.reg dst) (fun _ => ())
            (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => Lab.exec pc 3))))
          (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => Lab.exec pc 4))))) :
    ∀ (k d : Nat) (xs : List Nat) (inp out outRev memL memR : List Bool) (tmp : List Unit)
      (reg : Fin R → List Unit) (stk : Fin S → List Bool),
      stk s = List.replicate k true ++ false :: encodeNatList xs →
      reg dst = List.replicate d () →
      ReachesIn (toFinTM2 prog).step (k + 1)
        (mkCfg prog (some (Lab.exec pc 3)) (mkStk inp out outRev memL memR tmp reg stk))
        (mkCfg prog (some (Lab.exec pc 4))
          (mkStk inp out outRev memL memR tmp
            (Function.update reg dst (List.replicate (d + k) ()))
            (Function.update stk s (encodeNatList xs)))) := by
  intro k
  induction k with
  | zero =>
    intro d xs inp out outRev memL memR tmp reg stk hs hd
    refine ReachesIn.step ?_
    have hupd : Function.update reg dst (List.replicate d ()) = reg := by
      funext r; by_cases h : r = dst; subst h; simp [hd]; simp [h]
    simp [FinTM2.step, TM2.step, toFinTM2, mkCfg, hph3, TM2.stepAux, mkStk, hs, upd_stk, hupd] <;> try rfl
  | succ m ih =>
    intro d xs inp out outRev memL memR tmp reg stk hs hd
    have hstep : (toFinTM2 prog).step
        (mkCfg prog (some (Lab.exec pc 3)) (mkStk inp out outRev memL memR tmp reg stk)) =
        some (mkCfg prog (some (Lab.exec pc 3))
          (mkStk inp out outRev memL memR tmp
            (Function.update reg dst (List.replicate (d + 1) ()))
            (Function.update stk s (List.replicate m true ++ false :: encodeNatList xs)))) := by
      simp [FinTM2.step, TM2.step, toFinTM2, mkCfg, hph3, TM2.stepAux, mkStk, hs, hd,
        upd_stk, upd_reg, List.replicate_succ] <;> try rfl
    have hrest := ih (d + 1) xs inp out outRev memL memR tmp
      (Function.update reg dst (List.replicate (d + 1) ()))
      (Function.update stk s (List.replicate m true ++ false :: encodeNatList xs)) (by simp) (by simp)
    rw [Function.update_idem, Function.update_idem] at hrest
    have heq : d + 1 + m = d + (m + 1) := by omega
    rw [heq] at hrest
    have hlen : m + 1 + 1 = 1 + (m + 1) := by omega
    rw [hlen]
    exact (ReachesIn.step hstep).trans hrest

/-- **Single-Instruction Simulation (`sim_ramStep`):**
One step of `ramStep prog ⟨pc, st⟩ = some ⟨pc', st'⟩` (with `st.workBound W`) is simulated by
`toFinTM2 prog` in at most `16 * W + 12` steps! -/
theorem sim_ramStep {W : Nat} {c₁ c₂ : RAMCfg R S}
    (hw : c₁.st.workBound W) (hstep : ramStep prog c₁ = some c₂) :
    ∃ t, t ≤ 16 * W + 12 ∧
      ReachesIn (toFinTM2 prog).step t
        (mkCfg prog (some (jumpPC c₁.pc)) (encState c₁.st))
        (mkCfg prog (some (jumpPC c₂.pc)) (encState c₂.st)) := by
  unfold ramStep at hstep
  cases hget : prog[c₁.pc]? with
  | none => rw [hget] at hstep; cases hstep
  | some instr =>
    rw [hget] at hstep
    simp only [Option.some.injEq] at hstep
    have hlt : c₁.pc < prog.length := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hget; cases hget
    let pc : Fin prog.length := ⟨c₁.pc, hlt⟩
    have hpc_get : prog.get pc = instr := by
      have := List.getElem?_eq_getElem hlt
      rw [hget] at this; cases this; rfl
    have hjp1 : (jumpPC c₁.pc : Lab prog.length R S) = Lab.exec pc 0 := by simp [jumpPC, hlt, pc]
    rw [hjp1]
    have hc2_pc : c₂.pc = (execInstr c₁.pc c₁.st instr).1 := by rw [← hstep]
    have hc2_st : c₂.st = (execInstr c₁.pc c₁.st instr).2 := by rw [← hstep]
    rw [hc2_pc, hc2_st]
    have hph : ∀ ph : Fin 7, compileProg prog (Lab.exec pc ph) = compileInstr pc instr ph := fun ph => by
      rw [show compileProg prog (Lab.exec pc ph) = compileInstr pc (prog.get pc) ph from rfl, hpc_get]
    cases instr with
    | inc r =>
      refine ⟨1, by omega, ReachesIn.step ?_⟩
      simp only [FinTM2.step, TM2.step, toFinTM2, mkCfg, hph, compileInstr, TM2.stepAux,
        encState, execInstr, RAMState.setReg, mkStk, upd_reg]
      try rfl
      congr 2; funext k; cases k with
      | reg r' =>
        by_cases h : r' = r
        · subst h; simp [mkStk, List.replicate_succ]
        · simp [mkStk, h]
      | _ => rfl
    | dec r =>
      refine ⟨1, by omega, ReachesIn.step ?_⟩
      simp only [FinTM2.step, TM2.step, toFinTM2, mkCfg, hph, compileInstr, TM2.stepAux,
        encState, execInstr, RAMState.setReg, mkStk, upd_reg]
      try rfl
      congr 2; funext k; cases k with
      | reg r' =>
        by_cases h : r' = r
        · subst h; simp only [mkStk, Function.update_self]
          cases c₁.st.reg r' <;> rfl
        · simp [mkStk, h]
      | _ => rfl
    | clear r =>
      have hclr := run_clearUnit prog (k := KIdx.reg r) rfl (hph 0) (encState c₁.st)
      have hlen : (encState c₁.st (KIdx.reg r)).length = c₁.st.reg r := by simp [encState, mkStk]
      have hle : c₁.st.reg r ≤ W := hw.1 r
      refine ⟨c₁.st.reg r + 1, by omega, ?_⟩
      rw [hlen] at hclr
      convert hclr using 2
      all_goals try (simp only [execInstr]; done)
      all_goals try rfl
      funext k; cases k with
      | reg r' =>
        by_cases h : r' = r
        · subst h; simp [encState, mkStk, execInstr, RAMState.setReg]
        · simp [encState, mkStk, execInstr, RAMState.setReg, h]
      | _ => rfl
    | mov dst src =>
      by_cases heq : dst = src
      · subst heq
        refine ⟨1, by omega, ReachesIn.step ?_⟩
        simp only [FinTM2.step, TM2.step, toFinTM2, mkCfg, hph, compileInstr, ↓reduceIte,
          TM2.stepAux, execInstr, RAMState.setReg]
        try rfl
        congr 2; funext k; cases k with
        | reg r' =>
          by_cases h : r' = dst
          · subst h; simp [encState, mkStk]
          · simp [encState, mkStk, h]
        | _ => rfl
      · have h0 : compileProg prog (Lab.exec pc 0) = stmtClearUnit (KIdx.reg dst) rfl (Lab.exec pc 0) (Lab.exec pc 1) := by
          rw [hph 0]; simp [compileInstr, heq]
        have h1 : compileProg prog (Lab.exec pc 1) =
            TM2.Stmt.pop (KIdx.reg src) (fun _ o => match o with | some _ => some true | none => none)
              (TM2.Stmt.branch (fun v => v.isSome)
                (TM2.Stmt.push (KIdx.reg dst) (fun _ => ())
                  (TM2.Stmt.push KIdx.tmp (fun _ => ())
                    (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => Lab.exec pc 1)))))
                (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto (fun _ => Lab.exec pc 2)))) := by
          rw [hph 1]; simp [compileInstr, heq]
        have h2 : compileProg prog (Lab.exec pc 2) =
            stmtPourUnit KIdx.tmp (KIdx.reg src) rfl (Lab.exec pc 2) (jumpPC (pc.val + 1)) := by
          rw [hph 2]; simp [compileInstr, heq]
        have hr0 := run_clearUnit prog (k := KIdx.reg dst) rfl h0 (encState c₁.st)
        -- Copy loop from `src` to `dst` + `tmp`
        have hcopy : ∀ (k d t : Nat) (reg : Fin R → List Unit),
            reg src = List.replicate k () → reg dst = List.replicate d () →
            ReachesIn (toFinTM2 prog).step (k + 1)
              (mkCfg prog (some (Lab.exec pc 1))
                (mkStk c₁.st.inp [] c₁.st.out.reverse (encodeNatList c₁.st.mem) []
                  (List.replicate t ()) reg (fun s => encodeNatList (c₁.st.stk s))))
              (mkCfg prog (some (Lab.exec pc 2))
                (mkStk c₁.st.inp [] c₁.st.out.reverse (encodeNatList c₁.st.mem) []
                  (List.replicate (t + k) ())
                  (Function.update (Function.update reg src []) dst (List.replicate (d + k) ()))
                  (fun s => encodeNatList (c₁.st.stk s)))) := by
          intro k; induction k with
          | zero =>
            intro d t reg hsrc hdst
            refine ReachesIn.step ?_
            have hupd : Function.update (Function.update reg src []) dst (List.replicate (d + 0) ()) =
                Function.update reg src [] := by
              funext r'; by_cases h1 : r' = dst
              · subst h1; simp [heq, hdst]
              · simp [h1]
            rw [hupd, Nat.add_zero]
            simp [FinTM2.step, TM2.step, toFinTM2, mkCfg, h1, TM2.stepAux, mkStk, hsrc, upd_reg] <;> try rfl
          | succ m ih =>
            intro d t reg hsrc hdst
            have hs : (toFinTM2 prog).step
                (mkCfg prog (some (Lab.exec pc 1))
                  (mkStk c₁.st.inp [] c₁.st.out.reverse (encodeNatList c₁.st.mem) []
                    (List.replicate t ()) reg (fun s => encodeNatList (c₁.st.stk s)))) =
                some (mkCfg prog (some (Lab.exec pc 1))
                  (mkStk c₁.st.inp [] c₁.st.out.reverse (encodeNatList c₁.st.mem) []
                    (List.replicate (t + 1) ())
                    (Function.update (Function.update reg src (List.replicate m ())) dst (List.replicate (d + 1) ()))
                    (fun s => encodeNatList (c₁.st.stk s)))) := by
              simp [FinTM2.step, TM2.step, toFinTM2, mkCfg, h1, TM2.stepAux, mkStk, hsrc, hdst,
                heq, upd_reg, upd_tmp, List.replicate_succ] <;> try rfl
            have hrest := ih (d + 1) (t + 1)
              (Function.update (Function.update reg src (List.replicate m ())) dst (List.replicate (d + 1) ()))
              (by simp [Ne.symm heq]) (by simp)
            have heq_reg : Function.update (Function.update
                (Function.update (Function.update reg src (List.replicate m ())) dst (List.replicate (d + 1) ()))
                src []) dst (List.replicate (d + 1 + m) ()) =
                Function.update (Function.update reg src []) dst (List.replicate (d + (m + 1)) ()) := by
              funext r'
              by_cases h' : r' = dst
              · subst h'; simp only [Function.update_self]; congr 1; omega
              · by_cases h'' : r' = src
                · subst h''; simp [h']
                · simp [h', h'']
            have ht_eq : t + 1 + m = t + (m + 1) := by omega
            rw [heq_reg, ht_eq] at hrest
            have hlen : m + 1 + 1 = 1 + (m + 1) := by omega
            rw [hlen]; exact (ReachesIn.step hs).trans hrest
        have hmid_eq : Function.update (encState c₁.st) (KIdx.reg dst) [] =
            mkStk c₁.st.inp [] c₁.st.out.reverse (encodeNatList c₁.st.mem) [] (List.replicate 0 ())
              (Function.update (fun r => List.replicate (c₁.st.reg r) ()) dst [])
              (fun s => encodeNatList (c₁.st.stk s)) := by
          unfold encState; rw [upd_reg]; rfl
        rw [hmid_eq] at hr0
        have hr1 := hcopy (c₁.st.reg src) 0 0
          (Function.update (fun r => List.replicate (c₁.st.reg r) ()) dst []) (by simp [Ne.symm heq]) (by simp)
        have htot := (hr0.trans hr1).trans
          (run_pourUnit prog (src := KIdx.tmp) (dst := KIdx.reg src) rfl rfl (by intro h; cases h) h2 _)
        have hd_le := hw.1 dst
        have hs_le := hw.1 src
        have hlen0 : (encState c₁.st (KIdx.reg dst)).length = c₁.st.reg dst := by simp [encState, mkStk]
        have hlen2 : (mkStk c₁.st.inp [] c₁.st.out.reverse (encodeNatList c₁.st.mem) []
            (List.replicate (0 + c₁.st.reg src) ())
            (Function.update (Function.update (Function.update (fun r => List.replicate (c₁.st.reg r) ()) dst []) src [])
              dst (List.replicate (0 + c₁.st.reg src) ()))
            (fun s => encodeNatList (c₁.st.stk s)) KIdx.tmp).length = c₁.st.reg src := by
          simp [mkStk]
        refine ⟨(c₁.st.reg dst + 1) + (c₁.st.reg src + 1) + (c₁.st.reg src + 1), by omega, ?_⟩
        rw [hlen0, hlen2] at htot
        convert htot using 2
        all_goals try (simp only [execInstr]; done)
        all_goals try rfl
        funext k; cases k with
        | tmp => simp [encState, mkStk]
        | reg r' =>
          by_cases h' : r' = src
          · subst h'; simp [encState, mkStk, execInstr, RAMState.setReg, Ne.symm heq]
          · by_cases h'' : r' = dst
            · subst h''; simp [encState, mkStk, execInstr, RAMState.setReg, h']
            · simp [encState, mkStk, execInstr, RAMState.setReg, h', h'']
        | _ => rfl
    | jz r target =>
      refine ⟨1, by omega, ReachesIn.step ?_⟩
      simp only [FinTM2.step, TM2.step, toFinTM2, mkCfg, hph, compileInstr, TM2.stepAux,
        encState, execInstr, mkStk]
      try rfl
      cases hz : c₁.st.reg r with
      | zero => simp [List.replicate_zero, hz] <;> try rfl
      | succ m => simp [List.replicate_succ, hz] <;> try rfl
    | jmp target =>
      refine ⟨1, by omega, ReachesIn.step ?_⟩
      simp [FinTM2.step, TM2.step, toFinTM2, mkCfg, hph, compileInstr, TM2.stepAux, execInstr] <;> try rfl
    | load dst addr =>
      have h0 := hph 0
      have h1 := hph 1
      have h2 : compileProg prog (Lab.exec pc 2) = stmtClearUnit (KIdx.reg dst) rfl (Lab.exec pc 2) (Lab.exec pc 3) := by
        rw [hph 2]; rfl
      have h3 := hph 3
      have h4 : compileProg prog (Lab.exec pc 4) =
          if dst = addr then stmtClearUnit KIdx.tmp rfl (Lab.exec pc 4) (Lab.exec pc 5)
          else stmtPourUnit KIdx.tmp (KIdx.reg addr) rfl (Lab.exec pc 4) (Lab.exec pc 5) := by
        rw [hph 4]; rfl
      have h5 : compileProg prog (Lab.exec pc 5) =
          stmtPourBool KIdx.memR KIdx.memL rfl rfl (Lab.exec pc 5) (jumpPC (pc.val + 1)) := by
        rw [hph 5]; rfl
      -- Phase 0–1: advance `addr` cells
      obtain ⟨t01, ht01, hr01⟩ := sim_mem_advance prog (pc := pc) (addr := addr) (ext := false)
        h0 h1 (c₁.st.reg addr) c₁.st.inp [] c₁.st.out.reverse [] 0
        (fun r => List.replicate (c₁.st.reg r) ()) (fun s => encodeNatList (c₁.st.stk s)) c₁.st.mem rfl
      rw [memSplit_head, List.append_nil, Nat.zero_add] at hr01
      -- Phase 2: clear `dst`
      have hr2 := run_clearUnit prog (k := KIdx.reg dst) rfl h2
        (mkStk c₁.st.inp [] c₁.st.out.reverse (encodeNatList (c₁.st.mem.drop (c₁.st.reg addr)))
          (memSplit false c₁.st.mem (c₁.st.reg addr)).1 (List.replicate (c₁.st.reg addr) ())
          (Function.update (fun r => List.replicate (c₁.st.reg r) ()) addr [])
          (fun s => encodeNatList (c₁.st.stk s)))
      rw [upd_reg] at hr2
      -- Phase 3: copy cell into `dst`
      obtain ⟨t3, preR, sufL, ht3, hrec, hr3⟩ := sim_load_copy_cell prog (pc := pc) (dst := dst) h3
        c₁.st.inp [] c₁.st.out.reverse (memSplit false c₁.st.mem (c₁.st.reg addr)).1
        (List.replicate (c₁.st.reg addr) ())
        (Function.update (Function.update (fun r => List.replicate (c₁.st.reg r) ()) addr []) dst [])
        (fun s => encodeNatList (c₁.st.stk s))
        (c₁.st.mem.drop (c₁.st.reg addr)) (by simp)
      rw [Function.update_idem] at hr3
      -- Phase 4: restore `addr` (or clear `tmp` if `dst = addr`)
      have hr4 : ReachesIn (toFinTM2 prog).step (c₁.st.reg addr + 1)
          (mkCfg prog (some (Lab.exec pc 4))
            (mkStk c₁.st.inp [] c₁.st.out.reverse sufL
              (preR ++ (memSplit false c₁.st.mem (c₁.st.reg addr)).1)
              (List.replicate (c₁.st.reg addr) ())
              (Function.update (Function.update (fun r => List.replicate (c₁.st.reg r) ()) addr []) dst
                (List.replicate ((c₁.st.mem.drop (c₁.st.reg addr)).getD 0 0) ()))
              (fun s => encodeNatList (c₁.st.stk s))))
          (mkCfg prog (some (Lab.exec pc 5))
            (mkStk c₁.st.inp [] c₁.st.out.reverse sufL
              (preR ++ (memSplit false c₁.st.mem (c₁.st.reg addr)).1) []
              (fun r => List.replicate ((c₁.st.setReg dst (c₁.st.mem.getD (c₁.st.reg addr) 0)).reg r) ())
              (fun s => encodeNatList (c₁.st.stk s)))) := by
        have hdrop_get : (c₁.st.mem.drop (c₁.st.reg addr)).getD 0 0 =
            c₁.st.mem.getD (c₁.st.reg addr) 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
        by_cases hda : dst = addr
        · subst hda
          have h4' : compileProg prog (Lab.exec pc 4) = stmtClearUnit KIdx.tmp rfl (Lab.exec pc 4) (Lab.exec pc 5) := by
            rw [h4]; simp
          have h := run_clearUnit prog (k := KIdx.tmp) rfl h4'
            (mkStk c₁.st.inp [] c₁.st.out.reverse sufL
              (preR ++ (memSplit false c₁.st.mem (c₁.st.reg dst)).1)
              (List.replicate (c₁.st.reg dst) ())
              (Function.update (Function.update (fun r => List.replicate (c₁.st.reg r) ()) dst []) dst
                (List.replicate ((c₁.st.mem.drop (c₁.st.reg dst)).getD 0 0) ()))
              (fun s => encodeNatList (c₁.st.stk s)))
          simp only [mkStk, List.length_replicate] at h
          convert h using 2
          all_goals try (simp only [execInstr]; done)
          all_goals try rfl
          funext k; cases k with
          | tmp => simp [mkStk]
          | reg r' =>
            by_cases h' : r' = dst
            · subst h'; simp [mkStk, RAMState.setReg, hdrop_get]
            · simp [mkStk, RAMState.setReg, h']
          | _ => rfl
        · have h4' : compileProg prog (Lab.exec pc 4) =
              stmtPourUnit KIdx.tmp (KIdx.reg addr) rfl (Lab.exec pc 4) (Lab.exec pc 5) := by
            rw [h4]; simp [hda]
          have h := run_pourUnit prog (src := KIdx.tmp) (dst := KIdx.reg addr) rfl rfl
            (by intro h; cases h) h4'
            (mkStk c₁.st.inp [] c₁.st.out.reverse sufL
              (preR ++ (memSplit false c₁.st.mem (c₁.st.reg addr)).1)
              (List.replicate (c₁.st.reg addr) ())
              (Function.update (Function.update (fun r => List.replicate (c₁.st.reg r) ()) addr []) dst
                (List.replicate ((c₁.st.mem.drop (c₁.st.reg addr)).getD 0 0) ()))
              (fun s => encodeNatList (c₁.st.stk s)))
          simp only [mkStk, List.length_replicate] at h
          convert h using 2
          all_goals try (simp only [execInstr]; done)
          all_goals try rfl
          funext k; cases k with
          | tmp => simp [mkStk]
          | reg r' =>
            by_cases h' : r' = addr
            · subst h'; simp [mkStk, RAMState.setReg, hda, Ne.symm hda]
            · by_cases h'' : r' = dst
              · subst h''; simp [mkStk, RAMState.setReg, h', hdrop_get]
              · simp [mkStk, RAMState.setReg, h', h'']
          | _ => rfl
      -- Phase 5: pour `memR` back to `memL`
      have hr5 := run_pourBool prog (src := KIdx.memR) (dst := KIdx.memL) rfl rfl (by intro h; cases h) h5
      have hmem_rest : (preR ++ (memSplit false c₁.st.mem (c₁.st.reg addr)).1).reverse ++ sufL =
          encodeNatList c₁.st.mem := by
        rw [List.reverse_append, List.append_assoc, hrec, ← memSplit_head, memSplit_false_recombine]
      have htot := (((hr01.trans hr2).trans hr3).trans hr4).trans (hr5 _)
      have hpre_len : (memSplit false c₁.st.mem (c₁.st.reg addr)).1.length ≤ unarySize c₁.st.mem := by
        have h := congrArg List.length (memSplit_false_recombine c₁.st.mem (c₁.st.reg addr))
        rw [List.length_append, List.length_reverse, encodeNatList_length] at h; omega
      have htot_memR : (preR ++ (memSplit false c₁.st.mem (c₁.st.reg addr)).1).length ≤ unarySize c₁.st.mem := by
        have h := congrArg List.length hmem_rest
        rw [List.length_append, List.length_reverse, encodeNatList_length] at h; omega
      have hget_le : (c₁.st.mem.drop (c₁.st.reg addr)).getD 0 0 ≤ unarySize c₁.st.mem := by
        have h1 := congrArg List.length hrec
        rw [List.length_append, List.length_reverse, encodeNatList_length] at h1
        have h2 : (c₁.st.mem.drop (c₁.st.reg addr)).getD 0 0 ≤
            unarySize (c₁.st.mem.drop (c₁.st.reg addr)) := by
          cases c₁.st.mem.drop (c₁.st.reg addr) with
          | nil => simp [unarySize]
          | cons x _ => simp [unarySize]; omega
        have h3 := congrArg List.length (memSplit_false_recombine c₁.st.mem (c₁.st.reg addr))
        rw [memSplit_head, List.length_append, encodeNatList_length, encodeNatList_length] at h3
        omega
      have hdst_len : (Function.update (fun r => List.replicate (c₁.st.reg r) ()) addr [] dst).length ≤ W := by
        by_cases h : dst = addr
        · subst h; simp
        · simp [h, hw.1 dst]
      have haddr_le := hw.1 addr
      have hmem_le := hw.2.1
      refine ⟨t01 + ((Function.update (fun r => List.replicate (c₁.st.reg r) ()) addr [] dst).length + 1) +
        t3 + (c₁.st.reg addr + 1) +
        ((preR ++ (memSplit false c₁.st.mem (c₁.st.reg addr)).1).length + 1), by omega, ?_⟩
      convert htot using 2
      all_goals try (simp only [execInstr]; done)
      all_goals try rfl
      funext k; cases k with
      | memL =>
        simp only [encState, execInstr, mkStk, Function.update_self, List.map_id', hmem_rest]
        try rfl
      | memR => simp [encState, mkStk]
      | _ => rfl
    | store addr val =>
      have h0 := hph 0
      have h1 := hph 1
      have h2 : compileProg prog (Lab.exec pc 2) =
          stmtPourUnit KIdx.tmp (KIdx.reg addr) rfl (Lab.exec pc 2) (Lab.exec pc 3) := by rw [hph 2]; rfl
      have h3 := hph 3
      have h4 := hph 4
      have h5 : compileProg prog (Lab.exec pc 5) =
          stmtPourUnit KIdx.tmp (KIdx.reg val) rfl (Lab.exec pc 5) (Lab.exec pc 6) := by rw [hph 5]; rfl
      have h6 : compileProg prog (Lab.exec pc 6) =
          stmtPourBool KIdx.memR KIdx.memL rfl rfl (Lab.exec pc 6) (jumpPC (pc.val + 1)) := by rw [hph 6]; rfl
      -- Phase 0–1: advance/extend `addr` cells
      obtain ⟨t01, ht01, hr01⟩ := sim_mem_advance prog (pc := pc) (addr := addr) (ext := true)
        h0 h1 (c₁.st.reg addr) c₁.st.inp [] c₁.st.out.reverse [] 0
        (fun r => List.replicate (c₁.st.reg r) ()) (fun s => encodeNatList (c₁.st.stk s)) c₁.st.mem rfl
      rw [memSplit_head, List.append_nil, Nat.zero_add] at hr01
      -- Phase 2: restore `addr` from `tmp`
      have hr2 := run_pourUnit prog (src := KIdx.tmp) (dst := KIdx.reg addr) rfl rfl (by intro h; cases h) h2
        (mkStk c₁.st.inp [] c₁.st.out.reverse
            (encodeNatList (c₁.st.mem.drop (c₁.st.reg addr)))
            (memSplit true c₁.st.mem (c₁.st.reg addr)).1
            (List.replicate (c₁.st.reg addr) ())
            (Function.update (fun r => List.replicate (c₁.st.reg r) ()) addr [])
            (fun s => encodeNatList (c₁.st.stk s)))
      have hreg_rest : Function.update
          (Function.update (mkStk c₁.st.inp [] c₁.st.out.reverse
            (encodeNatList (c₁.st.mem.drop (c₁.st.reg addr)))
            (memSplit true c₁.st.mem (c₁.st.reg addr)).1
            (List.replicate (c₁.st.reg addr) ())
            (Function.update (fun r => List.replicate (c₁.st.reg r) ()) addr [])
            (fun s => encodeNatList (c₁.st.stk s))) KIdx.tmp [])
          (KIdx.reg addr) (List.replicate (c₁.st.reg addr) () ++ []) =
          mkStk c₁.st.inp [] c₁.st.out.reverse
            (encodeNatList (c₁.st.mem.drop (c₁.st.reg addr)))
            (memSplit true c₁.st.mem (c₁.st.reg addr)).1
            [] (fun r => List.replicate (c₁.st.reg r) ())
            (fun s => encodeNatList (c₁.st.stk s)) := by
        funext k; cases k with
        | tmp => simp [mkStk]
        | reg r' =>
          by_cases h' : r' = addr
          · subst h'; simp [mkStk]
          · simp [mkStk, h']
        | _ => rfl
      simp only [mkStk, List.length_replicate, Function.update_self] at hr2
      rw [hreg_rest] at hr2
      -- Phase 3: discard old cell and push `false`
      have hr3 := sim_store_discard_cell prog (pc := pc) h3
        c₁.st.inp [] c₁.st.out.reverse (memSplit true c₁.st.mem (c₁.st.reg addr)).1 []
        (fun r => List.replicate (c₁.st.reg r) ()) (fun s => encodeNatList (c₁.st.stk s))
        (c₁.st.mem.drop (c₁.st.reg addr))
      have hdrop1 : (c₁.st.mem.drop (c₁.st.reg addr)).drop 1 = c₁.st.mem.drop (c₁.st.reg addr + 1) := by
        rw [List.drop_drop, Nat.add_comm]
      rw [hdrop1] at hr3
      -- Phase 4: write `val` `true`s onto `memL`, saving `val` into `tmp`
      have hr4 := sim_write_trues prog (pc := pc) (ph := 4) (self := 4) (nextPh := 5) (r := val)
        (bStk := KIdx.memL) rfl rfl h4 (by intro h; cases h) (by intro h; cases h) (c₁.st.reg val) 0
        (mkStk c₁.st.inp [] c₁.st.out.reverse
            (false :: encodeNatList (c₁.st.mem.drop (c₁.st.reg addr + 1)))
            (memSplit true c₁.st.mem (c₁.st.reg addr)).1 []
            (fun r => List.replicate (c₁.st.reg r) ())
            (fun s => encodeNatList (c₁.st.stk s)))
        (by simp [mkStk]) (by simp [mkStk])
      -- Phase 5: restore `val` from `tmp`
      have hr5 := run_pourUnit prog (src := KIdx.tmp) (dst := KIdx.reg val) rfl rfl (by intro h; cases h) h5
      -- Phase 6: pour `memR` back to `memL`
      have hr6 := run_pourBool prog (src := KIdx.memR) (dst := KIdx.memL) rfl rfl (by intro h; cases h) h6
      have htot := ((((hr01.trans hr2).trans hr3).trans hr4).trans (hr5 _)).trans (hr6 _)
      have hsplit_len := memSplit_true_fst_len c₁.st.mem (c₁.st.reg addr)
      have hget_le : (c₁.st.mem.drop (c₁.st.reg addr)).getD 0 0 ≤ unarySize c₁.st.mem := by
        have h1 : unarySize (c₁.st.mem.drop (c₁.st.reg addr)) ≤ unarySize c₁.st.mem := by
          have := congrArg List.length (memSplit_false_recombine c₁.st.mem (c₁.st.reg addr))
          rw [memSplit_head, List.length_append, encodeNatList_length, encodeNatList_length] at this
          omega
        generalize c₁.st.mem.drop (c₁.st.reg addr) = l at h1 ⊢
        cases l with
        | nil => simp [unarySize]
        | cons x _ => simp only [List.getD_cons_zero, unarySize] at h1 ⊢; omega
      have haddr_le := hw.1 addr
      have hval_le := hw.1 val
      have hmem_le := hw.2.1
      have htmp5 : (Function.update (Function.update (Function.update
          (mkStk c₁.st.inp [] c₁.st.out.reverse
            (false :: encodeNatList (c₁.st.mem.drop (c₁.st.reg addr + 1)))
            (memSplit true c₁.st.mem (c₁.st.reg addr)).1 []
            (fun r => List.replicate (c₁.st.reg r) ())
            (fun s => encodeNatList (c₁.st.stk s))) (KIdx.reg val) []) KIdx.memL
          (List.replicate (c₁.st.reg val) true ++ false :: encodeNatList (c₁.st.mem.drop (c₁.st.reg addr + 1))))
          KIdx.tmp (List.replicate (0 + c₁.st.reg val) ()) KIdx.tmp).length = c₁.st.reg val := by simp
      have hmr6 : ∀ v : List Unit, (Function.update (Function.update
          (Function.update (Function.update (Function.update
            (mkStk c₁.st.inp [] c₁.st.out.reverse
              (false :: encodeNatList (c₁.st.mem.drop (c₁.st.reg addr + 1)))
              (memSplit true c₁.st.mem (c₁.st.reg addr)).1 []
              (fun r => List.replicate (c₁.st.reg r) ())
              (fun s => encodeNatList (c₁.st.stk s))) (KIdx.reg val) []) KIdx.memL
            (List.replicate (c₁.st.reg val) true ++ false :: encodeNatList (c₁.st.mem.drop (c₁.st.reg addr + 1))))
            KIdx.tmp (List.replicate (0 + c₁.st.reg val) ())) KIdx.tmp []) (KIdx.reg val) v KIdx.memR).length =
          (memSplit true c₁.st.mem (c₁.st.reg addr)).1.length := by intro v; simp [mkStk]
      refine ⟨?t1, ?hb1, ?hr1⟩
      case hr1 =>
        convert htot using 2
        all_goals try (simp only [execInstr]; done)
        all_goals try rfl
        funext k; cases k with
        | memL =>
          simp only [encState, execInstr, mkStk, Function.update_self, Function.update_of_ne,
            ne_eq, reduceCtorEq, not_false_eq_true, List.map_id', memSplit_true_set]
        | memR => simp [encState, mkStk]
        | tmp => simp [encState, mkStk]
        | reg r' =>
          by_cases h' : r' = val
          · subst h'; simp [encState, execInstr, mkStk]
          · simp [encState, execInstr, mkStk, h']
        | _ => rfl
      case hb1 =>
        simp [mkStk] at hget_le ⊢
        omega
    | stkPush s src =>
      have h0 := hph 0
      have h1 := hph 1
      have h2 : compileProg prog (Lab.exec pc 2) =
          stmtPourUnit KIdx.tmp (KIdx.reg src) rfl (Lab.exec pc 2) (jumpPC (pc.val + 1)) := by rw [hph 2]; rfl
      have hr0 : ReachesIn (toFinTM2 prog).step 1
          (mkCfg prog (some (Lab.exec pc 0)) (encState c₁.st))
          (mkCfg prog (some (Lab.exec pc 1))
            (Function.update (encState c₁.st) (KIdx.stk s) (false :: encodeNatList (c₁.st.stk s)))) :=
        ReachesIn.step (by simp [FinTM2.step, TM2.step, toFinTM2, mkCfg, h0, TM2.stepAux, encState, mkStk] <;> try rfl)
      have hr1 := sim_write_trues prog (pc := pc) (ph := 1) (self := 1) (nextPh := 2) (r := src)
        (bStk := KIdx.stk s) rfl rfl h1 (by intro h; cases h) (by intro h; cases h) (c₁.st.reg src) 0
        (Function.update (encState c₁.st) (KIdx.stk s) (false :: encodeNatList (c₁.st.stk s)))
        (by simp [encState, mkStk]) (by simp [encState, mkStk])
      have htot := (hr0.trans hr1).trans
        (run_pourUnit prog (src := KIdx.tmp) (dst := KIdx.reg src) rfl rfl (by intro h; cases h) h2 _)
      have hsrc_le := hw.1 src
      refine ⟨?t2, ?hb2, ?hr2⟩
      case hr2 =>
        convert htot using 2
        all_goals try (simp only [execInstr]; done)
        all_goals try rfl
        funext k; cases k with
        | tmp => simp [encState, mkStk]
        | reg r' =>
          by_cases h' : r' = src
          · subst h'; simp [encState, execInstr, RAMState.setStk, mkStk]
          · simp [encState, execInstr, RAMState.setStk, mkStk, h']
        | stk s' =>
          by_cases h' : s' = s
          · subst h'; simp [encState, execInstr, RAMState.setStk, mkStk, encodeNatList]
          · simp [encState, execInstr, RAMState.setStk, mkStk, h']
        | _ => rfl
      case hb2 =>
        simp [encState, mkStk]
        omega
    | stkPop s dst ok =>
      have h0 : compileProg prog (Lab.exec pc 0) =
          stmtClearUnit (KIdx.reg dst) rfl (Lab.exec pc 0) (Lab.exec pc 1) := by rw [hph 0]; rfl
      have h1 : compileProg prog (Lab.exec pc 1) =
          stmtClearUnit (KIdx.reg ok) rfl (Lab.exec pc 1) (Lab.exec pc 2) := by rw [hph 1]; rfl
      have h2 := hph 2
      have h3 := hph 3
      have h4 : compileProg prog (Lab.exec pc 4) =
          stmtClearUnit (KIdx.reg ok) rfl (Lab.exec pc 4) (Lab.exec pc 5) := by rw [hph 4]; rfl
      have h5 := hph 5
      have hr0 := run_clearUnit prog (k := KIdx.reg dst) rfl h0 (encState c₁.st)
      have hr1 := run_clearUnit prog (k := KIdx.reg ok) rfl h1
        (Function.update (encState c₁.st) (KIdx.reg dst) [])
      have hd_le := hw.1 dst
      have hok_le : (Function.update (encState c₁.st) (KIdx.reg dst) [] (KIdx.reg ok)).length ≤ W := by
        by_cases h : ok = dst
        · subst h; simp
        · simp [encState, mkStk, h, hw.1 ok]
      have hmid : Function.update (Function.update (encState c₁.st) (KIdx.reg dst) []) (KIdx.reg ok) [] =
          mkStk c₁.st.inp [] c₁.st.out.reverse (encodeNatList c₁.st.mem) [] []
            (Function.update (Function.update (fun r => List.replicate (c₁.st.reg r) ()) dst []) ok [])
            (fun s' => encodeNatList (c₁.st.stk s')) := by
        unfold encState; rw [upd_reg, upd_reg]
      rw [hmid] at hr1
      have hlen0 : (encState c₁.st (KIdx.reg dst)).length = c₁.st.reg dst := by simp [encState, mkStk]
      rw [hlen0] at hr0
      cases hs : c₁.st.stk s with
      | nil =>
        have hr2 : ReachesIn (toFinTM2 prog).step 1
            (mkCfg prog (some (Lab.exec pc 2)) (mkStk c₁.st.inp [] c₁.st.out.reverse (encodeNatList c₁.st.mem) [] []
              (Function.update (Function.update (fun r => List.replicate (c₁.st.reg r) ()) dst []) ok [])
              (fun s' => encodeNatList (c₁.st.stk s'))))
            (mkCfg prog (some (jumpPC (pc.val + 1))) (mkStk c₁.st.inp [] c₁.st.out.reverse (encodeNatList c₁.st.mem) [] []
              (Function.update (Function.update (fun r => List.replicate (c₁.st.reg r) ()) dst []) ok [])
              (fun s' => encodeNatList (c₁.st.stk s')))) :=
          ReachesIn.step (by
            simp [FinTM2.step, TM2.step, toFinTM2, mkCfg, h2, compileInstr, TM2.stepAux, mkStk, hs,
              encodeNatList] <;> try rfl)
        have htot := (hr0.trans hr1).trans hr2
        refine ⟨?t3, ?hb3, ?hr3⟩
        case hr3 =>
          convert htot using 2
          all_goals try (simp only [execInstr]; done)
          all_goals try rfl
          all_goals try (simp [execInstr, hs] <;> rfl)
          funext k; cases k with
          | reg r' =>
            by_cases h' : r' = ok
            · subst h'; simp [encState, execInstr, hs, RAMState.setReg, mkStk]
            · by_cases h'' : r' = dst
              · subst h''; simp [encState, execInstr, hs, RAMState.setReg, mkStk, h']
              · simp [encState, execInstr, hs, RAMState.setReg, mkStk, h', h'']
          | _ => simp [encState, execInstr, hs, RAMState.setReg, mkStk]
        case hb3 => omega
      | cons x xs =>
        have hne_nil : encodeNatList (x :: xs) ≠ [] := by
          cases x <;> simp [encodeNatList]
        have hr2 : ReachesIn (toFinTM2 prog).step 1
            (mkCfg prog (some (Lab.exec pc 2)) (mkStk c₁.st.inp [] c₁.st.out.reverse (encodeNatList c₁.st.mem) [] []
              (Function.update (Function.update (fun r => List.replicate (c₁.st.reg r) ()) dst []) ok [])
              (fun s' => encodeNatList (c₁.st.stk s'))))
            (mkCfg prog (some (Lab.exec pc 3)) (mkStk c₁.st.inp [] c₁.st.out.reverse (encodeNatList c₁.st.mem) [] []
              (Function.update (Function.update (fun r => List.replicate (c₁.st.reg r) ()) dst []) ok [])
              (fun s' => encodeNatList (c₁.st.stk s')))) :=
          ReachesIn.step (by
            have hhead : ∃ b l, encodeNatList (x :: xs) = b :: l := by
              cases h : encodeNatList (x :: xs) with
              | nil => exact absurd h hne_nil
              | cons b l => exact ⟨b, l, rfl⟩
            obtain ⟨b, l, hbl⟩ := hhead
            simp [FinTM2.step, TM2.step, toFinTM2, mkCfg, h2, compileInstr, TM2.stepAux, mkStk, hs,
              hbl] <;> try rfl)
        have hdst_empty : Function.update (Function.update (fun r => List.replicate (c₁.st.reg r) ()) dst []) ok [] dst =
            List.replicate 0 () := by
          by_cases h : dst = ok
          · subst h; simp
          · simp [h]
        have hr3 := sim_stkPop_read prog (pc := pc) (s := s) (dst := dst) h3 x 0 xs
          c₁.st.inp [] c₁.st.out.reverse (encodeNatList c₁.st.mem) [] []
          (Function.update (Function.update (fun r => List.replicate (c₁.st.reg r) ()) dst []) ok [])
          (fun s' => encodeNatList (c₁.st.stk s'))
          (by simp only [hs]; rfl) hdst_empty
        have hr4 := run_clearUnit prog (k := KIdx.reg ok) rfl h4 (mkStk c₁.st.inp [] c₁.st.out.reverse (encodeNatList c₁.st.mem) [] []
              (Function.update (Function.update (Function.update (fun r => List.replicate (c₁.st.reg r) ()) dst []) ok [])
                dst (List.replicate (0 + x) ()))
              (Function.update (fun s' => encodeNatList (c₁.st.stk s')) s (encodeNatList xs)))
        have hr5 : ReachesIn (toFinTM2 prog).step 1
            (mkCfg prog (some (Lab.exec pc 5)) (Function.update (mkStk c₁.st.inp [] c₁.st.out.reverse (encodeNatList c₁.st.mem) [] []
              (Function.update (Function.update (Function.update (fun r => List.replicate (c₁.st.reg r) ()) dst []) ok [])
                dst (List.replicate (0 + x) ()))
              (Function.update (fun s' => encodeNatList (c₁.st.stk s')) s (encodeNatList xs))) (KIdx.reg ok) []))
            (mkCfg prog (some (jumpPC (pc.val + 1)))
              (Function.update (Function.update (mkStk c₁.st.inp [] c₁.st.out.reverse (encodeNatList c₁.st.mem) [] []
              (Function.update (Function.update (Function.update (fun r => List.replicate (c₁.st.reg r) ()) dst []) ok [])
                dst (List.replicate (0 + x) ()))
              (Function.update (fun s' => encodeNatList (c₁.st.stk s')) s (encodeNatList xs))) (KIdx.reg ok) []) (KIdx.reg ok) [()])) :=
          ReachesIn.step (by
            simp only [FinTM2.step, TM2.step, toFinTM2, mkCfg, h5, compileInstr, TM2.stepAux,
              Function.update_self, Function.update_idem]
            try rfl)
        have htot := ((((hr0.trans hr1).trans hr2).trans hr3).trans hr4).trans hr5
        have hx_le : x ≤ W := by
          have := hw.2.2 s; rw [hs] at this; simp only [unarySize] at this; omega
        have hok4_le : ((mkStk c₁.st.inp [] c₁.st.out.reverse (encodeNatList c₁.st.mem) [] []
              (Function.update (Function.update (Function.update (fun r => List.replicate (c₁.st.reg r) ()) dst []) ok [])
                dst (List.replicate (0 + x) ()))
              (Function.update (fun s' => encodeNatList (c₁.st.stk s')) s (encodeNatList xs))) (KIdx.reg ok)).length ≤ W := by
          by_cases h : ok = dst
          · subst h; simp [mkStk]; omega
          · simp [mkStk, h]
        refine ⟨?t4, ?hb4, ?hr4⟩
        case hr4 =>
          convert htot using 2
          all_goals try (simp only [execInstr]; done)
          all_goals try rfl
          all_goals try (simp [execInstr, hs] <;> rfl)
          funext k; cases k with
          | reg r' =>
            by_cases h' : r' = ok
            · subst h'; simp [encState, execInstr, hs, RAMState.setReg, RAMState.setStk, mkStk]
            · by_cases h'' : r' = dst
              · subst h''; simp [encState, execInstr, hs, RAMState.setReg, RAMState.setStk, mkStk, h']
              · simp [encState, execInstr, hs, RAMState.setReg, RAMState.setStk, mkStk, h', h'']
          | stk s' =>
            by_cases h' : s' = s
            · subst h'; simp [encState, execInstr, hs, RAMState.setReg, RAMState.setStk, mkStk]
            · simp [encState, execInstr, hs, RAMState.setReg, RAMState.setStk, mkStk, h']
          | _ => simp [encState, execInstr, hs, RAMState.setReg, RAMState.setStk, mkStk]
        case hb4 => omega
    | inPop bit ok =>
      have h0 : compileProg prog (Lab.exec pc 0) =
          stmtClearUnit (KIdx.reg bit) rfl (Lab.exec pc 0) (Lab.exec pc 1) := by rw [hph 0]; rfl
      have h1 : compileProg prog (Lab.exec pc 1) =
          stmtClearUnit (KIdx.reg ok) rfl (Lab.exec pc 1) (Lab.exec pc 2) := by rw [hph 1]; rfl
      have h2 := hph 2
      have hr0 := run_clearUnit prog (k := KIdx.reg bit) rfl h0 (encState c₁.st)
      have hr1 := run_clearUnit prog (k := KIdx.reg ok) rfl h1
        (Function.update (encState c₁.st) (KIdx.reg bit) [])
      have hb_le := hw.1 bit
      have hok_le : (Function.update (encState c₁.st) (KIdx.reg bit) [] (KIdx.reg ok)).length ≤ W := by
        by_cases h : ok = bit
        · subst h; simp
        · simp [encState, mkStk, h, hw.1 ok]
      have hr2 : ReachesIn (toFinTM2 prog).step 1
          (mkCfg prog (some (Lab.exec pc 2))
            (Function.update (Function.update (encState c₁.st) (KIdx.reg bit) []) (KIdx.reg ok) []))
          (mkCfg prog (some (jumpPC (pc.val + 1)))
            (encState (execInstr c₁.pc c₁.st (.inPop bit ok)).2)) := by
        refine ReachesIn.step ?_
        cases hin : c₁.st.inp with
        | nil =>
          simp only [FinTM2.step, TM2.step, toFinTM2, mkCfg, h2, compileInstr, TM2.stepAux, Function.update_of_ne,
            ne_eq, reduceCtorEq, not_false_eq_true, encState, mkStk, hin, List.head?_nil,
            beq_iff_eq, Option.some.injEq, decide_false, Bool.cond_false, List.tail_nil, execInstr, Option.none_beq_some, Option.some_beq_some, beq_self_eq_true,
                Bool.false_eq_true, Bool.cond_false, Bool.cond_true, beq_true, beq_false,
                Bool.not_false, Bool.not_true, Option.isSome_some, Option.isSome_none]
          try rfl
          congr 2; funext k; cases k with
          | inp => simp [mkStk, hin, RAMState.setReg]
          | reg r' =>
            by_cases h' : r' = ok
            · subst h'; simp [mkStk, RAMState.setReg]
            · by_cases h'' : r' = bit
              · subst h''; simp [mkStk, RAMState.setReg, h']
              · simp [mkStk, RAMState.setReg, h', h'']
          | _ => simp [mkStk, RAMState.setReg]
        | cons b bs =>
          cases b with
          | false =>
            simp only [FinTM2.step, TM2.step, toFinTM2, mkCfg, h2, compileInstr, TM2.stepAux, Function.update_of_ne,
              ne_eq, reduceCtorEq, not_false_eq_true, encState, mkStk, hin, List.head?_cons,
              beq_iff_eq, Option.some.injEq, Bool.false_eq_true, decide_false, Bool.cond_false,
              decide_true, Bool.cond_true, List.tail_cons, execInstr, Option.none_beq_some, Option.some_beq_some, beq_self_eq_true,
                Bool.false_eq_true, Bool.cond_false, Bool.cond_true, beq_true, beq_false,
                Bool.not_false, Bool.not_true, Option.isSome_some, Option.isSome_none]
            try rfl
            congr 2; funext k; cases k with
            | inp => simp [mkStk, hin, RAMState.setReg]
            | reg r' =>
              by_cases h' : r' = ok
              · subst h'; simp [mkStk, RAMState.setReg]
              · by_cases h'' : r' = bit
                · subst h''; simp [mkStk, RAMState.setReg, h']
                · simp [mkStk, RAMState.setReg, h', h'']
            | _ => simp [mkStk, RAMState.setReg]
          | true =>
            by_cases hbo : bit = ok
            · subst hbo
              simp only [FinTM2.step, TM2.step, toFinTM2, mkCfg, h2, compileInstr, TM2.stepAux, ↓reduceIte,
                Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, encState, mkStk, hin,
                List.head?_cons, beq_self_eq_true, Bool.cond_true, List.tail_cons, execInstr, Option.none_beq_some, Option.some_beq_some, beq_self_eq_true,
                Bool.false_eq_true, Bool.cond_false, Bool.cond_true, beq_true, beq_false,
                Bool.not_false, Bool.not_true, Option.isSome_some, Option.isSome_none]
              try rfl
              congr 2; funext k; cases k with
              | inp => simp [mkStk, hin, RAMState.setReg]
              | reg r' =>
                by_cases h' : r' = bit
                · subst h'; simp [mkStk, RAMState.setReg]
                · simp [mkStk, RAMState.setReg, h']
              | _ => simp [mkStk, RAMState.setReg]
            · simp only [FinTM2.step, TM2.step, toFinTM2, mkCfg, h2, compileInstr, TM2.stepAux, hbo, ↓reduceIte,
                Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, encState, mkStk, hin,
                List.head?_cons, beq_self_eq_true, Bool.cond_true, List.tail_cons, execInstr, Option.none_beq_some, Option.some_beq_some, beq_self_eq_true,
                Bool.false_eq_true, Bool.cond_false, Bool.cond_true, beq_true, beq_false,
                Bool.not_false, Bool.not_true, Option.isSome_some, Option.isSome_none]
              try rfl
              congr 2; funext k; cases k with
              | inp => simp [mkStk, hin, RAMState.setReg]
              | reg r' =>
                by_cases h' : r' = ok
                · subst h'; simp [mkStk, RAMState.setReg, Ne.symm hbo]
                · by_cases h'' : r' = bit
                  · subst h''; simp [mkStk, RAMState.setReg, h']
                  · simp [mkStk, RAMState.setReg, h', h'']
              | _ => simp [mkStk, RAMState.setReg]
      have hpc_eq : (execInstr c₁.pc c₁.st (.inPop bit ok)).1 = pc.val + 1 := by
        simp only [execInstr]; split <;> rfl
      rw [hpc_eq]
      have hlen0 : (encState c₁.st (KIdx.reg bit)).length = c₁.st.reg bit := by simp [encState, mkStk]
      rw [hlen0] at hr0
      exact ⟨_, by omega, (hr0.trans hr1).trans hr2⟩
    | outPush b =>
      refine ⟨1, by omega, ReachesIn.step ?_⟩
      simp only [FinTM2.step, TM2.step, toFinTM2, mkCfg, hph, compileInstr, TM2.stepAux,
        encState, execInstr, mkStk, upd_outRev, List.reverse_append, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.singleton_append]
      try rfl

end SimInstr

/-! ## Section 6: Cleanup Chain and Master Theorem (`toBinaryTM_outputsIn`) -/

section Cleanup
variable {R S : Nat} (prog : List (Instr R S))

private theorem sim_cleanStk_from :
    ∀ (k : Nat) (hkle : k ≤ S) (outRev : List Bool) (stk : Fin S → List Bool)
      (hpre : ∀ s : Fin S, s.val < k → stk s = [])
      (W : Nat) (hW : ∀ s : Fin S, (stk s).length ≤ W),
      ∃ t, t ≤ (S - k) * (W + 1) ∧
        ReachesIn (toFinTM2 prog).step t
          (mkCfg prog (some (if hk : k < S then .cleanStk ⟨k, hk⟩ else .flushOut))
            (mkStk [] [] outRev [] [] [] (fun _ => []) stk))
          (mkCfg prog (some .flushOut)
            (mkStk [] [] outRev [] [] [] (fun _ => []) (fun _ => []))) := by
  intro k hkle
  -- Induct on `rem = S - k`
  generalize hrem : S - k = rem
  induction rem generalizing k with
  | zero =>
    intro outRev stk hpre W _
    have hnot : ¬ k < S := by omega
    simp only [hnot, ↓reduceDIte]
    have hstk : stk = fun _ => [] := by
      funext s; exact hpre s (by omega)
    rw [hstk]
    exact ⟨0, Nat.zero_le _, ReachesIn.refl _ _⟩
  | succ m ih =>
    intro outRev stk hpre W hW
    have hk : k < S := by omega
    simp only [hk, ↓reduceDIte]
    let s₀ : Fin S := ⟨k, hk⟩
    have hm : compileProg prog (.cleanStk s₀) =
        stmtClearBool (.stk s₀) (.cleanStk s₀) (nextCleanStk s₀) := rfl
    have hr := run_clearBool prog (k := .stk s₀) hm
      (mkStk [] [] outRev [] [] [] (fun _ => []) stk)
    rw [upd_stk] at hr
    have hnext : (nextCleanStk s₀ : Lab prog.length R S) = if hk' : k + 1 < S then .cleanStk ⟨k + 1, hk'⟩ else .flushOut := by
      unfold nextCleanStk; simp [s₀]
    rw [hnext] at hr
    have hpre' : ∀ s : Fin S, s.val < k + 1 → Function.update stk s₀ [] s = [] := by
      intro s hs
      by_cases heq : s = s₀
      · subst heq; simp
      · simp only [Function.update_of_ne heq]
        exact hpre s (by have : s.val ≠ k := fun h => heq (Fin.ext h); omega)
    have hW' : ∀ s : Fin S, (Function.update stk s₀ [] s).length ≤ W := by
      intro s; by_cases heq : s = s₀
      · subst heq; simp
      · simp [heq, hW s]
    obtain ⟨t', ht', hrest⟩ := ih (k + 1) (by omega) (by omega) outRev _ hpre' W hW'
    have hs0_le := hW s₀
    have hmul : (m + 1) * (W + 1) = (W + 1) + m * (W + 1) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    refine ⟨(stk s₀).length + 1 + t', by omega, hr.trans hrest⟩

private theorem sim_cleanReg_from :
    ∀ (k : Nat) (hkle : k ≤ R) (outRev : List Bool) (reg : Fin R → List Unit)
      (stk : Fin S → List Bool)
      (hpre : ∀ r : Fin R, r.val < k → reg r = [])
      (W : Nat) (hW : ∀ r : Fin R, (reg r).length ≤ W),
      ∃ t, t ≤ (R - k) * (W + 1) ∧
        ReachesIn (toFinTM2 prog).step t
          (mkCfg prog (some (if hk : k < R then .cleanReg ⟨k, hk⟩ else firstCleanStk))
            (mkStk [] [] outRev [] [] [] reg stk))
          (mkCfg prog (some firstCleanStk)
            (mkStk [] [] outRev [] [] [] (fun _ => []) stk)) := by
  intro k hkle
  generalize hrem : R - k = rem
  induction rem generalizing k with
  | zero =>
    intro outRev reg stk hpre W _
    have hnot : ¬ k < R := by omega
    simp only [hnot, ↓reduceDIte]
    have hreg : reg = fun _ => [] := by
      funext r; exact hpre r (by omega)
    rw [hreg]
    exact ⟨0, Nat.zero_le _, ReachesIn.refl _ _⟩
  | succ m ih =>
    intro outRev reg stk hpre W hW
    have hk : k < R := by omega
    simp only [hk, ↓reduceDIte]
    let r₀ : Fin R := ⟨k, hk⟩
    have hm : compileProg prog (.cleanReg r₀) =
        stmtClearUnit (.reg r₀) rfl (.cleanReg r₀) (nextCleanReg r₀) := rfl
    have hr := run_clearUnit prog (k := .reg r₀) rfl hm
      (mkStk [] [] outRev [] [] [] reg stk)
    rw [upd_reg] at hr
    have hnext : (nextCleanReg r₀ : Lab prog.length R S) = if hk' : k + 1 < R then .cleanReg ⟨k + 1, hk'⟩ else firstCleanStk := by
      unfold nextCleanReg; simp [r₀]
    rw [hnext] at hr
    have hpre' : ∀ r : Fin R, r.val < k + 1 → Function.update reg r₀ [] r = [] := by
      intro r hr'
      by_cases heq : r = r₀
      · subst heq; simp
      · simp only [Function.update_of_ne heq]
        exact hpre r (by have : r.val ≠ k := fun h => heq (Fin.ext h); omega)
    have hW' : ∀ r : Fin R, (Function.update reg r₀ [] r).length ≤ W := by
      intro r; by_cases heq : r = r₀
      · subst heq; simp
      · simp [heq, hW r]
    obtain ⟨t', ht', hrest⟩ := ih (k + 1) (by omega) (by omega) outRev _ stk hpre' W hW'
    have hr0_le := hW r₀
    have hmul : (m + 1) * (W + 1) = (W + 1) + m * (W + 1) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    refine ⟨(reg r₀).length + 1 + t', by omega, hr.trans hrest⟩

/-- Complete cleanup from `.cleanIn` to `haltList (toFinTM2 prog) st.out`. -/
private theorem sim_cleanup {W : Nat} {st : RAMState R S} (hw : st.workBound W) :
    ∃ t, t ≤ st.inp.length + st.out.length + (R + S + 1) * (W + 1) + 4 ∧
      ReachesIn (toFinTM2 prog).step t
        (mkCfg prog (some .cleanIn) (encState st))
        (Turing.haltList (toFinTM2 prog) st.out) := by
  have hrIn := run_clearBool prog (k := .inp) (self := .cleanIn) (exitLab := .cleanMemL) rfl (encState st)
  unfold encState at hrIn
  rw [upd_inp] at hrIn
  have hrMem := run_clearBool prog (k := .memL) (self := .cleanMemL) (exitLab := firstCleanReg) rfl
    (mkStk [] [] st.out.reverse (encodeNatList st.mem) [] [] (fun r => List.replicate (st.reg r) ())
      (fun s => encodeNatList (st.stk s)))
  rw [upd_memL] at hrMem
  have hfr_eq : (firstCleanReg : Lab prog.length R S) =
      if hk : 0 < R then .cleanReg ⟨0, hk⟩ else firstCleanStk := by
    unfold firstCleanReg firstCleanStk; rfl
  rw [hfr_eq] at hrMem
  obtain ⟨tReg, htReg, hrReg⟩ := sim_cleanReg_from prog 0 (Nat.zero_le R) st.out.reverse
    (fun r => List.replicate (st.reg r) ()) (fun s => encodeNatList (st.stk s))
    (fun _ h => by omega) W (fun r => by simp [hw.1 r])
  have hfs_eq : (firstCleanStk : Lab prog.length R S) =
      if hk : 0 < S then .cleanStk ⟨0, hk⟩ else .flushOut := rfl
  rw [hfs_eq] at hrReg
  obtain ⟨tStk, htStk, hrStk⟩ := sim_cleanStk_from prog 0 (Nat.zero_le S) st.out.reverse
    (fun s => encodeNatList (st.stk s))
    (fun _ h => by omega) W (fun s => by rw [encodeNatList_length]; exact hw.2.2 s)
  have hrFlush := run_pourBool prog (src := .outRev) (dst := .out) rfl rfl (by intro h; cases h)
    (self := .flushOut) (exitLab := .done) rfl
    (mkStk [] [] st.out.reverse [] [] [] (fun _ => []) (fun _ => []))
  have hrHalt : ReachesIn (toFinTM2 prog).step 1
      (mkCfg prog (some .done) (mkStk [] st.out [] [] [] [] (fun _ => []) (fun _ => [])))
      (Turing.haltList (toFinTM2 prog) st.out) := by
    refine ReachesIn.step ?_
    simp only [FinTM2.step, TM2.step, toFinTM2, mkCfg, compileProg, TM2.stepAux, Turing.haltList]
    try rfl
    congr 2; funext k; cases k <;> simp [mkStk]
  have hrFlush' : ReachesIn (toFinTM2 prog).step (st.out.length + 1)
      (mkCfg prog (some .flushOut) (mkStk [] [] st.out.reverse [] [] [] (fun _ => []) (fun _ => [])))
      (mkCfg prog (some .done) (mkStk [] st.out [] [] [] [] (fun _ => []) (fun _ => []))) := by
    convert hrFlush using 2
    · simp [mkStk]
    · congr 1; funext k; cases k <;> simp [mkStk]
  have htot := ((((hrIn.trans hrMem).trans hrReg).trans hrStk).trans hrFlush').trans hrHalt
  have hmem_len : (encodeNatList st.mem).length ≤ W := by
    rw [encodeNatList_length]; exact hw.2.1
  have hadd : (R + S + 1) * (W + 1) = (W + 1) + R * (W + 1) + S * (W + 1) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  simp only [Nat.sub_zero] at htReg htStk
  refine ⟨(st.inp.length + 1) + ((encodeNatList st.mem).length + 1) + tReg + tStk +
    (st.out.length + 1) + 1, by omega, htot⟩

end Cleanup

/-! ## Section 7: Multi-Step Simulation & Master Theorem (`toBinaryTM_outputsIn`) -/

private theorem sim_runIn {R S : Nat} (prog : List (Instr R S)) {W n : Nat}
    {c₁ c₂ : RAMCfg R S} (hrun : RunIn prog W n c₁ c₂) :
    ∃ t, t ≤ n * (16 * W + 12) ∧
      ReachesIn (toFinTM2 prog).step t
        (mkCfg prog (some (jumpPC c₁.pc)) (encState c₁.st))
        (mkCfg prog (some (jumpPC c₂.pc)) (encState c₂.st)) := by
  induction hrun with
  | refl _ => exact ⟨0, by simp, ReachesIn.refl _ _⟩
  | step hw hs _ ih =>
    obtain ⟨t₁, ht₁, hr₁⟩ := sim_ramStep prog hw hs
    obtain ⟨t₂, ht₂, hr₂⟩ := ih
    refine ⟨t₁ + t₂, ?_, hr₁.trans hr₂⟩
    rw [Nat.add_mul, Nat.one_mul]; omega

/-- **Master Compiler Theorem (`toBinaryTM_outputsIn`):**
Any bounded `FlatRAM` run of `prog : List (Instr R S)` on `inp` terminating with `endPC ≥ prog.length`
compiles to a Mathlib `BinaryTM` halting with exact output `stEnd.out` in polynomial time! -/
theorem toBinaryTM_outputsIn {R S : Nat} (prog : List (Instr R S))
    {W steps endPC : Nat} {inp : List Bool} {stEnd : RAMState R S}
    (hrun : RunIn prog W steps ⟨0, RAMState.init R S inp⟩ ⟨endPC, stEnd⟩)
    (hend : prog.length ≤ endPC) :
    OutputsIn (toBinaryTM prog) inp stEnd.out
      (steps * (16 * W + 12) + inp.length + stEnd.out.length + (R + S + 1) * (W + 1) + 4) := by
  obtain ⟨t₁, ht₁, hr₁⟩ := sim_runIn prog hrun
  have hjp_end : (jumpPC endPC : Lab prog.length R S) = .cleanIn := by
    unfold jumpPC; simp [Nat.not_lt.mpr hend]
  rw [hjp_end] at hr₁
  obtain ⟨t₂, ht₂, hr₂⟩ := sim_cleanup prog hrun.end_workBound
  have htot := hr₁.trans hr₂
  have hinit_eq : mkCfg prog (some (jumpPC 0)) (encState (RAMState.init R S inp)) =
      Turing.initList (toFinTM2 prog) (inp.map (toBinaryTM prog).inputAlphabet.invFun) := by
    unfold mkCfg encState RAMState.init toBinaryTM toFinTM2 Turing.initList
    simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id]
    congr 1; funext k; cases k <;> simp [mkStk, encodeNatList]
  have hhalt_eq : Turing.haltList (toFinTM2 prog) stEnd.out =
      Turing.haltList (toFinTM2 prog) (stEnd.out.map (toBinaryTM prog).outputAlphabet.invFun) := by
    simp [toBinaryTM]
  rw [hinit_eq, hhalt_eq] at htot
  -- Notice `stEnd.inp.length ≤ inp.length` is needed to bound `stEnd.inp.length` by `inp.length`!
  have hinp_le : stEnd.inp.length ≤ inp.length := by
    clear htot hr₁ hr₂ hinit_eq hhalt_eq hjp_end ht₁ ht₂
    generalize hc1 : (⟨0, RAMState.init R S inp⟩ : RAMCfg R S) = c1 at hrun
    generalize hc2 : (⟨endPC, stEnd⟩ : RAMCfg R S) = c2 at hrun
    have hmono : ∀ {a b : RAMCfg R S} {k}, RunIn prog W k a b → b.st.inp.length ≤ a.st.inp.length := by
      intro a b k hr
      induction hr with
      | refl _ => exact Nat.le_refl _
      | @step _ u v w _ hstep _ ih =>
        have h1 : v.st.inp.length ≤ u.st.inp.length := by
          unfold ramStep at hstep
          cases hg : prog[u.pc]? with
          | none => rw [hg] at hstep; cases hstep
          | some i =>
            rw [hg] at hstep; simp only [Option.some.injEq] at hstep
            rw [← hstep]; cases i with
            | inPop _ _ =>
              simp only [execInstr]
              cases h : u.st.inp <;> simp [RAMState.setReg, h]
            | stkPop s _ _ =>
              simp only [execInstr]
              cases h : u.st.stk s <;> simp [RAMState.setReg, RAMState.setStk]
            | _ => simp [execInstr, RAMState.setReg, RAMState.setStk]
        exact Nat.le_trans ih h1
    have h := hmono hrun
    rw [← hc1, ← hc2] at h; exact h
  dsimp only at ht₂
  exact ⟨⟨⟨t₁ + t₂, htot⟩, by dsimp only; omega⟩⟩

/-- Direct corollary for a compiled structured `Stmt R S`! -/
theorem Stmt.toBinaryTM_outputsIn {R S : Nat} (s : Stmt R S)
    {W steps : Nat} {inp : List Bool} {stEnd : RAMState R S}
    (hrun : s.Runs W steps (RAMState.init R S inp) stEnd) :
    OutputsIn (toBinaryTM s.compile) inp stEnd.out
      (steps * (16 * W + 12) + inp.length + stEnd.out.length + (R + S + 1) * (W + 1) + 4) :=
  TM.toBinaryTM_outputsIn s.compile hrun (Nat.le_refl _)

end TM
end LambdaEval

