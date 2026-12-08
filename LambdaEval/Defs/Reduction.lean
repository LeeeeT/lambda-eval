import LambdaEval.Defs.Syntax

namespace LambdaEval
namespace Term

/-- Lift a variable renaming under one `lam` binder. -/
def liftRen (ρ : Nat → Nat) : Nat → Nat
  | 0     => 0
  | n + 1 => ρ n + 1

/-- Apply a de Bruijn variable renaming to a term. -/
def rename (ρ : Nat → Nat) : Term → Term
  | var n   => var (ρ n)
  | lam b   => lam (b.rename (liftRen ρ))
  | app f a => app (f.rename ρ) (a.rename ρ)

/-- Renaming that shifts all indices `≥ cutoff` up by `delta`. -/
def shiftRen (delta cutoff : Nat) (n : Nat) : Nat :=
  if n < cutoff then n else n + delta

/-- Shift all free de Bruijn indices `≥ cutoff` up by `delta`. -/
def shift (t : Term) (delta cutoff : Nat) : Term :=
  t.rename (shiftRen delta cutoff)

/-- Capture-avoiding β-substitution at depth `j`:
in `t`, replaces `var j` with `s`, leaves bound indices `< j` unchanged,
and decrements outer free indices `> j` by `1` (accounting for the eliminated `lam`). -/
def substBeta : Term → Nat → Term → Term
  | var n, j, s =>
    if n < j then var n
    else if n = j then s
    else var (n - 1)
  | lam b,   j, s => lam (b.substBeta (j + 1) (s.shift 1 0))
  | app f a, j, s => app (f.substBeta j s) (a.substBeta j s)

end Term

/-- One step of full β-reduction (a redex may be contracted anywhere, including under `lam`). -/
inductive BetaStep : Term → Term → Prop where
  | beta (body arg : Term) :
      BetaStep (.app (.lam body) arg) (body.substBeta 0 arg)
  | lam {b b' : Term} :
      BetaStep b b' → BetaStep (.lam b) (.lam b')
  | appL {f f' a : Term} :
      BetaStep f f' → BetaStep (.app f a) (.app f' a)
  | appR {f a a' : Term} :
      BetaStep a a' → BetaStep (.app f a) (.app f a')

/-- `BetaSteps L t t'` means `t` β-reduces to `t'` in exactly `L` steps. -/
inductive BetaSteps : Nat → Term → Term → Prop where
  | refl (t : Term) :
      BetaSteps 0 t t
  | step {L : Nat} {t₁ t₂ t₃ : Term} :
      BetaStep t₁ t₂ → BetaSteps L t₂ t₃ → BetaSteps (L + 1) t₁ t₃

/-- `t` is in full β-normal form: no β-redex exists anywhere inside `t`. -/
def IsNormal (t : Term) : Prop :=
  ∀ t', ¬ BetaStep t t'

/-- `t` normalizes to `nf` in `L` full β-reduction steps. -/
def NormalizesIn (L : Nat) (t nf : Term) : Prop :=
  BetaSteps L t nf ∧ IsNormal nf

end LambdaEval
