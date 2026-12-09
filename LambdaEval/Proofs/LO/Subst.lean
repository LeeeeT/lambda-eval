import LambdaEval.Proofs.Confluence

/-!
# Parallel Substitution

`Term.inst σ t` replaces every free index `n` of `t` by `σ n` (lifting `σ` under binders).
Proves the usual composition laws and expresses `substBeta` and `rename` as instances.
-/

namespace LambdaEval
namespace Term

/-- Lift a parallel substitution under one binder. -/
def liftSub (σ : Nat → Term) : Nat → Term
  | 0     => var 0
  | n + 1 => (σ n).shift 1 0

/-- Parallel substitution: replace each free index `n` by `σ n`. -/
def inst (σ : Nat → Term) : Term → Term
  | var n   => σ n
  | lam b   => lam (b.inst (liftSub σ))
  | app f a => app (f.inst σ) (a.inst σ)

theorem inst_ext {σ τ : Nat → Term} (h : ∀ n, σ n = τ n) (t : Term) : t.inst σ = t.inst τ := by
  rw [funext h]

theorem shift_var (n : Nat) : (var n).shift 1 0 = var (n + 1) := by
  simp [shift, rename, shiftRen]

theorem shiftRen_one_zero (n : Nat) : shiftRen 1 0 n = n + 1 := by
  simp [shiftRen]

theorem inst_var (t : Term) : t.inst var = t := by
  induction t with
  | var _ => rfl
  | lam b ih =>
    simp only [inst]
    rw [inst_ext (τ := var) (fun n => by cases n <;> simp [liftSub, shift_var]), ih]
  | app f a ihf iha => simp [inst, ihf, iha]

theorem rename_inst (ρ : Nat → Nat) (σ : Nat → Term) (t : Term) :
    (t.inst σ).rename ρ = t.inst (fun n => (σ n).rename ρ) := by
  induction t generalizing ρ σ with
  | var _ => rfl
  | lam b ih =>
    simp only [inst, rename, ih]
    congr 1
    apply inst_ext
    intro n
    cases n with
    | zero => rfl
    | succ m =>
      simp only [liftSub, shift, rename_comp]
      exact rename_ext (fun x => by simp [liftRen, shiftRen]) _
  | app f a ihf iha => simp [inst, rename, ihf, iha]

theorem inst_rename (ρ : Nat → Nat) (σ : Nat → Term) (t : Term) :
    (t.rename ρ).inst σ = t.inst (σ ∘ ρ) := by
  induction t generalizing ρ σ with
  | var _ => rfl
  | lam b ih =>
    simp only [inst, rename, ih]
    congr 1
    apply inst_ext
    intro n
    cases n <;> rfl
  | app f a ihf iha => simp [inst, rename, ihf, iha]

theorem rename_eq_inst (ρ : Nat → Nat) (t : Term) : t.rename ρ = t.inst (fun n => var (ρ n)) := by
  have := rename_inst ρ var t
  rw [inst_var] at this
  exact this

theorem liftSub_inst (σ τ : Nat → Term) (n : Nat) :
    liftSub (fun m => (σ m).inst τ) n = (liftSub σ n).inst (liftSub τ) := by
  cases n with
  | zero => rfl
  | succ m =>
    simp only [liftSub, shift, rename_inst, inst_rename]
    apply inst_ext
    intro x
    simp [Function.comp, shiftRen, liftSub, shift]

theorem inst_inst (σ τ : Nat → Term) (t : Term) :
    (t.inst σ).inst τ = t.inst (fun n => (σ n).inst τ) := by
  induction t generalizing σ τ with
  | var _ => rfl
  | lam b ih =>
    simp only [inst, ih]
    congr 1
    exact inst_ext (fun n => (liftSub_inst σ τ n).symm) b
  | app f a ihf iha => simp [inst, ihf, iha]

/-- The substitution performed by `substBeta j s`. -/
def substSub (j : Nat) (s : Term) (n : Nat) : Term :=
  if n < j then var n else if n = j then s else var (n - 1)

theorem substBeta_eq_inst (t s : Term) (j : Nat) : t.substBeta j s = t.inst (substSub j s) := by
  induction t generalizing s j with
  | var n => rfl
  | lam b ih =>
    simp only [substBeta, inst, ih]
    congr 1
    apply inst_ext
    intro n
    cases n with
    | zero => simp [substSub, liftSub]
    | succ m =>
      simp only [substSub, liftSub]
      by_cases h1 : m < j
      · simp [h1, shift_var]
      · by_cases h2 : m = j
        · subst h2; simp
        · have h3 : ¬ m + 1 < j + 1 := by omega
          have h4 : m + 1 ≠ j + 1 := by omega
          simp only [h1, h2, h3, h4, ite_false, shift_var]
          congr 1
          omega
  | app f a ihf iha => simp [substBeta, inst, ihf, iha]

/-- `substBeta 0 s` cancels a preceding `shift 1 0`, stated for substitutions. -/
theorem shift_inst_substSub (u s : Term) : (u.shift 1 0).inst (substSub 0 s) = u := by
  rw [← substBeta_eq_inst]
  exact substBeta_shift_cancel u s 0

end Term
end LambdaEval
