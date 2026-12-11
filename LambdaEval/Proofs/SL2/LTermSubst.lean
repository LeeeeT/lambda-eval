import LambdaEval.Proofs.EAL1.Labeled

/-!
# Parallel substitution on labelled terms

`t.psubst σ` replaces every free variable `k` of `t` by `σ k`, prefixing the variable's label.
`substLBeta`, `shift` and `rename` are instances (`substLBeta_eq_psubst`, `rename_eq_psubst`), and
substitutions compose (`psubst_psubst`). The β simulation uses this to contract all copies of
one redex at once.
-/

namespace LambdaEval
namespace EAL1
namespace LTerm

/-- Lift a substitution under one binder. -/
def liftS (σ : Nat → LTerm) : Nat → LTerm
  | 0 => .var [] 0
  | k + 1 => (σ k).shift 1 0

/-- Parallel substitution. -/
def psubst : LTerm → (Nat → LTerm) → LTerm
  | .var l k, σ => (σ k).addLabel l
  | .lam l b, σ => .lam l (b.psubst (liftS σ))
  | .app l f a, σ => .app l (f.psubst σ) (a.psubst σ)

/-- Extend a substitution by a term for index `0`. -/
def consS (s : LTerm) (σ : Nat → LTerm) : Nat → LTerm
  | 0 => s
  | k + 1 => σ k

/-- The identity substitution. -/
def idS : Nat → LTerm := fun k => .var [] k

@[simp] theorem psubst_var (l : Label) (k : Nat) (σ : Nat → LTerm) :
    (LTerm.var l k).psubst σ = (σ k).addLabel l := rfl
@[simp] theorem psubst_lam (l : Label) (b : LTerm) (σ : Nat → LTerm) :
    (LTerm.lam l b).psubst σ = .lam l (b.psubst (liftS σ)) := rfl
@[simp] theorem psubst_app (l : Label) (f a : LTerm) (σ : Nat → LTerm) :
    (LTerm.app l f a).psubst σ = .app l (f.psubst σ) (a.psubst σ) := rfl

theorem shift_var (l : Label) (k d c : Nat) :
    (LTerm.var l k).shift d c = .var l (Term.shiftRen d c k) := rfl

theorem psubst_addLabel (p : Label) (t : LTerm) (σ : Nat → LTerm) :
    (t.addLabel p).psubst σ = (t.psubst σ).addLabel p := by
  cases t with
  | var l k => show (σ k).addLabel (p ++ l) = ((σ k).addLabel l).addLabel p; rw [addLabel_addLabel]
  | lam l b => rfl
  | app l f a => rfl

theorem liftS_comp_liftRen (σ : Nat → LTerm) (ρ : Nat → Nat) :
    liftS σ ∘ Term.liftRen ρ = liftS (σ ∘ ρ) := by
  funext k; cases k <;> rfl

/-- Renaming, then substituting. -/
theorem rename_psubst (ρ : Nat → Nat) (t : LTerm) :
    ∀ σ : Nat → LTerm, (t.rename ρ).psubst σ = t.psubst (σ ∘ ρ) := by
  induction t generalizing ρ with
  | var l k => intro σ; rfl
  | lam l b ih =>
    intro σ
    simp only [rename, psubst_lam, ih, liftS_comp_liftRen]
  | app l f a ihf iha => intro σ; simp only [rename, psubst_app, ihf, iha]

theorem liftS_rename (σ : Nat → LTerm) (ρ : Nat → Nat) :
    (fun k => (liftS σ k).rename (Term.liftRen ρ)) = liftS (fun k => (σ k).rename ρ) := by
  funext k
  cases k with
  | zero => rfl
  | succ k =>
    simp only [liftS, shift, rename_comp]
    apply rename_ext; intro n; simp [Term.liftRen, Term.shiftRen]

/-- Substituting, then renaming. -/
theorem psubst_rename (ρ : Nat → Nat) (t : LTerm) :
    ∀ σ : Nat → LTerm, (t.psubst σ).rename ρ = t.psubst (fun k => (σ k).rename ρ) := by
  induction t generalizing ρ with
  | var l k => intro σ; simp [rename_addLabel]
  | lam l b ih =>
    intro σ
    simp only [psubst_lam, rename, ih, liftS_rename]
  | app l f a ihf iha => intro σ; simp only [psubst_app, rename, ihf, iha]

theorem liftS_psubst (τ σ : Nat → LTerm) :
    (fun k => (liftS τ k).psubst (liftS σ)) = liftS (fun k => (τ k).psubst σ) := by
  funext k
  cases k with
  | zero => simp [liftS, addLabel_nil]
  | succ k =>
    simp only [liftS, shift]
    rw [rename_psubst, psubst_rename]
    rfl

/-- **Composition.** -/
theorem psubst_psubst (t : LTerm) :
    ∀ τ σ : Nat → LTerm, (t.psubst τ).psubst σ = t.psubst (fun k => (τ k).psubst σ) := by
  induction t with
  | var l k => intro τ σ; simp [psubst_addLabel]
  | lam l b ih =>
    intro τ σ
    simp only [psubst_lam, ih, liftS_psubst]
  | app l f a ihf iha => intro τ σ; simp only [psubst_app, ihf, iha]

theorem liftS_idS : liftS idS = idS := by
  funext k; cases k <;> rfl

theorem psubst_idS (t : LTerm) : t.psubst idS = t := by
  induction t with
  | var l k => simp [idS, addLabel]
  | lam l b ih => simp [liftS_idS, ih]
  | app l f a ihf iha => simp [ihf, iha]

theorem rename_eq_psubst (ρ : Nat → Nat) (t : LTerm) :
    t.rename ρ = t.psubst (fun k => .var [] (ρ k)) := by
  have := rename_psubst ρ t idS
  rw [psubst_idS] at this
  exact this

/-- The substitution performed by `substLBeta j s`. -/
def substS (j : Nat) (s : LTerm) : Nat → LTerm := fun k =>
  if k < j then .var [] k else if k = j then s else .var [] (k - 1)

theorem liftS_substS (j : Nat) (s : LTerm) : liftS (substS j s) = substS (j + 1) (s.shift 1 0) := by
  funext k
  cases k with
  | zero => simp [liftS, substS]
  | succ k =>
    simp only [liftS, substS]
    by_cases h1 : k < j
    · simp [h1, shift_var, Term.shiftRen]
    · by_cases h2 : k = j
      · subst h2; simp
      · simp [h1, h2, shift_var, Term.shiftRen]
        omega

theorem substLBeta_eq_psubst (t : LTerm) :
    ∀ (j : Nat) (s : LTerm), t.substLBeta j s = t.psubst (substS j s) := by
  induction t with
  | var l n =>
    intro j s
    simp only [substLBeta, psubst_var, substS]
    split_ifs <;> simp [addLabel]
  | lam l b ih =>
    intro j s
    simp only [substLBeta, psubst_lam, ih, liftS_substS]
  | app l f a ihf iha => intro j s; simp only [substLBeta, psubst_app, ihf, iha]

/-- **β as a substitution step**: contracting, then substituting, is substituting the contracted
argument for index `0`. -/
theorem substLBeta_psubst (t s : LTerm) (σ : Nat → LTerm) :
    (t.substLBeta 0 s).psubst σ = t.psubst (consS (s.psubst σ) σ) := by
  rw [substLBeta_eq_psubst, psubst_psubst]
  congr 1
  funext k
  cases k with
  | zero => simp [substS, consS]
  | succ k => simp [substS, consS, addLabel_nil]

theorem shift_eq_psubst (t : LTerm) (d c : Nat) :
    t.shift d c = t.psubst (fun k => .var [] (Term.shiftRen d c k)) :=
  rename_eq_psubst _ t

theorem shift_addLabel' (p : Label) (t : LTerm) (d c : Nat) :
    (t.addLabel p).shift d c = (t.shift d c).addLabel p := by
  cases t <;> rfl

end LTerm
end EAL1
end LambdaEval
