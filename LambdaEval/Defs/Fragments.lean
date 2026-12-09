import Mathlib.Data.ENat.Basic
import LambdaEval.Defs.Reduction

namespace LambdaEval

/-! ### Closed & Strongly Normalizing λ-Calculus -/

/-- `t.ClosedAt k` means every free de Bruijn index in `t` is strictly less than `k`. -/
def Term.ClosedAt (k : Nat) : Term → Prop
  | .var n   => n < k
  | .lam b   => b.ClosedAt (k + 1)
  | .app f a => f.ClosedAt k ∧ a.ClosedAt k

/-- A closed λ-term (no free variables). -/
def Term.Closed (t : Term) : Prop :=
  t.ClosedAt 0

/-- `t` is strongly normalizing: every full β-reduction sequence starting from `t` terminates. -/
def StronglyNormalizing (t : Term) : Prop :=
  Acc (fun t' t => BetaStep t t') t

/-- Closed, strongly normalizing λ-terms. -/
def IsSNClosed (t : Term) : Prop :=
  t.Closed ∧ StronglyNormalizing t

/-! ### Simply Typed Lambda Calculus (STLC) -/

/-- Simple types: base types and function arrows `A → B`. -/
inductive SimpleType where
  | base (n : Nat)
  | arr  (a b : SimpleType)
  deriving DecidableEq, Repr

/-- Curry-style STLC type assignment for de Bruijn λ-terms. -/
inductive HasSimpleType : List SimpleType → Term → SimpleType → Prop where
  | var {Γ : List SimpleType} {n : Nat} {A : SimpleType} :
      Γ[n]? = some A → HasSimpleType Γ (.var n) A
  | lam {Γ : List SimpleType} {b : Term} {A B : SimpleType} :
      HasSimpleType (A :: Γ) b B → HasSimpleType Γ (.lam b) (.arr A B)
  | app {Γ : List SimpleType} {f a : Term} {A B : SimpleType} :
      HasSimpleType Γ f (.arr A B) → HasSimpleType Γ a A → HasSimpleType Γ (.app f a) B

/-- A closed λ-term is STLC-typable if it has some simple type in the empty context. -/
def IsSTLCTypable (t : Term) : Prop :=
  ∃ A : SimpleType, HasSimpleType [] t A

/-! ### Propositional Elementary Affine Logic (EAL) -/

/-- Propositional EAL types: base types, affine implication `A ⊸ B`, and modality `!A`. -/
inductive EALType where
  | base (n : Nat)
  | arr  (a b : EALType)
  | bang (a : EALType)
  deriving DecidableEq, Repr

/-- Curry-style propositional EAL type assignment for de Bruijn λ-terms with box depth at most
`d` (`d = ⊤`: unbounded):
- `var`, `lam` (⊸-I), `app` (⊸-E with disjoint contexts `Γ₁ ++ Γ₂`),
- `prom` (functorial promotion `Γ ⊢ t : B ⇒ !Γ ⊢ t : !B`, one box deeper),
- `struct` (affine weakening on all types, exchange, and contraction restricted strictly to `!A`). -/
inductive HasEALType : ℕ∞ → List EALType → Term → EALType → Prop where
  | var {d : ℕ∞} (A : EALType) :
      HasEALType d [A] (.var 0) A
  | lam {d : ℕ∞} {Γ : List EALType} {b : Term} {A B : EALType} :
      HasEALType d (A :: Γ) b B →
      HasEALType d Γ (.lam b) (.arr A B)
  | app {d : ℕ∞} {Γ₁ Γ₂ : List EALType} {f a : Term} {A B : EALType} :
      HasEALType d Γ₁ f (.arr A B) →
      HasEALType d Γ₂ a A →
      HasEALType d (Γ₁ ++ Γ₂) (.app f (a.shift Γ₁.length 0)) B
  | prom {d : ℕ∞} {Γ : List EALType} {t : Term} {B : EALType} :
      HasEALType d Γ t B →
      HasEALType (d + 1) (Γ.map .bang) t (.bang B)
  | struct {d : ℕ∞} {Γ Δ : List EALType} {t : Term} {B : EALType} (ρ : Nat → Nat) :
      HasEALType d Γ t B →
      (∀ i A, Γ[i]? = some A → Δ[ρ i]? = some A) →
      (∀ i j, i < Γ.length → j < Γ.length → ρ i = ρ j → i ≠ j →
        ∃ A, Γ[i]? = some (.bang A)) →
      HasEALType d Δ (t.rename ρ) B

/-- A closed λ-term is EAL-typable with box depth at most `d` if it has some propositional EAL
type in the empty context. -/
def IsEALTypable (d : ℕ∞) (t : Term) : Prop :=
  ∃ A : EALType, HasEALType d [] t A

end LambdaEval
