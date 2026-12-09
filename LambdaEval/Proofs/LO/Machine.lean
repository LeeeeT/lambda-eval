import LambdaEval.Proofs.LO.Subst

/-!
# Strong Closure Machine for Leftmost-Outermost Reduction

A call-by-name, environment-based machine (in the style of Krivine's abstract machine, extended
to strong reduction) that normalizes a term by leftmost-outermost reduction and streams the
normal form's `Term.encode` bits as it goes.

- Environments hold closures (`Entry.clo`) or the de Bruijn *level* of a binder the machine has
  gone under (`Entry.lvl`). Closures are shared, never copied or substituted.
- `State.eval code env stack k dump`: evaluate the closure `(code, env)` applied to the argument
  closures `stack` (top = first argument) at output binder depth `k`. The `dump` holds argument
  lists of already-emitted head variables, still to be normalized.
- `State.cont dump`: continue with the next pending argument; `cont []` is final.

`step` returns the next state, the emitted bits, and whether the step was a β-step.
-/

namespace LambdaEval
namespace LO

open Term

/-- Environment entry: a closure, or the level of a binder the machine has gone under. -/
inductive Entry where
  | lvl (l : Nat)
  | clo (code : Term) (env : List Entry)

/-- A closure: code with its environment. -/
abbrev Clos := Term × List Entry

/-- Machine state. -/
inductive State where
  | eval (code : Term) (env : List Entry) (stack : List Clos) (k : Nat)
      (dump : List (List Clos × Nat))
  | cont (dump : List (List Clos × Nat))

/-- Output index of a head variable bound to level `l` at depth `k`. -/
def lvlIdx (k l : Nat) : Nat := k - 1 - l

/-- Output index of a free input variable `i`, looked up past an environment of length `len`. -/
def freeIdx (k len i : Nat) : Nat := i - len + k

/-- One machine step: next state, emitted bits, and whether it was a β-step. -/
def step : State → Option (State × List Bool × Bool)
  | .eval (.app f a) env stack k D => some (.eval f env ((a, env) :: stack) k D, [], false)
  | .eval (.lam b) env ((c, e) :: stack) k D => some (.eval b (.clo c e :: env) stack k D, [], true)
  | .eval (.lam b) env [] k D => some (.eval b (.lvl k :: env) [] (k + 1) D, [false, true], false)
  | .eval (.var i) env stack k D =>
    match env[i]? with
    | some (.clo c e) => some (.eval c e stack k D, [], false)
    | some (.lvl l) =>
      some (.cont ((stack, k) :: D),
        List.replicate stack.length true ++ (Term.var (lvlIdx k l)).encode, false)
    | none =>
      some (.cont ((stack, k) :: D),
        List.replicate stack.length true ++ (Term.var (freeIdx k env.length i)).encode, false)
  | .cont (((c, e) :: cs, k) :: D) => some (.eval c e [] k ((cs, k) :: D), [], false)
  | .cont (([], _) :: D) => some (.cont D, [], false)
  | .cont [] => none

/-- Initial state on input `t`. -/
def State.init (t : Term) : State := .eval t [] [] 0 []

/-- `Run β n s out s'`: `n` steps from `s` to `s'`, `β` of them β-steps, emitting `out`. -/
inductive Run : Nat → Nat → State → List Bool → State → Prop where
  | refl (s : State) : Run 0 0 s [] s
  | step {s s' s'' : State} {out o : List Bool} {b : Bool} {β n : Nat} :
      LO.step s = some (s', out, b) → Run β n s' o s'' →
      Run (b.toNat + β) (n + 1) s (out ++ o) s''

theorem Run.trans {β₁ β₂ n₁ n₂ : Nat} {s₁ s₂ s₃ : State} {o₁ o₂ : List Bool}
    (h₁ : Run β₁ n₁ s₁ o₁ s₂) (h₂ : Run β₂ n₂ s₂ o₂ s₃) :
    Run (β₁ + β₂) (n₁ + n₂) s₁ (o₁ ++ o₂) s₃ := by
  induction h₁ with
  | refl => simpa using h₂
  | step hs _ ih =>
    have := Run.step hs (ih h₂)
    rw [List.append_assoc, Nat.add_assoc, Nat.add_right_comm]
    exact this

/-! ### Unfolding -/

/-- Substitution induced by unfolded environment terms `ts` at depth `k`: index `n` maps to the
`n`-th unfolded entry, or past the environment to the free input variable it denotes. -/
def envSub (k : Nat) (ts : List Term) (n : Nat) : Term :=
  match ts[n]? with
  | some t => t
  | none => var (freeIdx k ts.length n)

mutual
/-- Unfold an environment entry into a term at output depth `k`. -/
def Entry.toTerm (k : Nat) : Entry → Term
  | .lvl l => var (lvlIdx k l)
  | .clo c e => c.inst (envSub k (Entry.toTerms k e))

/-- Unfold every entry of an environment. -/
def Entry.toTerms (k : Nat) : List Entry → List Term
  | [] => []
  | x :: xs => x.toTerm k :: Entry.toTerms k xs
end

/-- Apply `h` to the arguments `as`, first argument innermost. -/
def spine (h : Term) : List Term → Term
  | [] => h
  | a :: as => spine (.app h a) as

/-- The term a machine `eval` state stands for. -/
def readback (k : Nat) (code : Term) (env : List Entry) (stack : List Clos) : Term :=
  spine ((Entry.clo code env).toTerm k) (stack.map fun c => (Entry.clo c.1 c.2).toTerm k)

/-- All levels inside an entry are below `k`. -/
inductive Entry.WF (k : Nat) : Entry → Prop where
  | lvl {l : Nat} : l < k → Entry.WF k (.lvl l)
  | clo {c : Term} {e : List Entry} : (∀ x ∈ e, Entry.WF k x) → Entry.WF k (.clo c e)

end LO
end LambdaEval
