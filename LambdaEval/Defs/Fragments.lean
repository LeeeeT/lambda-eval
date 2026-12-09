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

/-- Curry-style propositional EAL type assignment for de Bruijn λ-terms (standard 5-rule system):
- `var`, `lam` (⊸-I), `app` (⊸-E with disjoint contexts `Γ₁ ++ Γ₂`),
- `prom` (functorial promotion `Γ ⊢ t : B ⇒ !Γ ⊢ t : !B`),
- `struct` (affine weakening on all types, exchange, and contraction restricted strictly to `!A`). -/
inductive HasEALType : List EALType → Term → EALType → Prop where
  | var (A : EALType) :
      HasEALType [A] (.var 0) A
  | lam {Γ : List EALType} {b : Term} {A B : EALType} :
      HasEALType (A :: Γ) b B →
      HasEALType Γ (.lam b) (.arr A B)
  | app {Γ₁ Γ₂ : List EALType} {f a : Term} {A B : EALType} :
      HasEALType Γ₁ f (.arr A B) →
      HasEALType Γ₂ a A →
      HasEALType (Γ₁ ++ Γ₂) (.app f (a.shift Γ₁.length 0)) B
  | prom {Γ : List EALType} {t : Term} {B : EALType} :
      HasEALType Γ t B →
      HasEALType (Γ.map .bang) t (.bang B)
  | struct {Γ Δ : List EALType} {t : Term} {B : EALType} (ρ : Nat → Nat) :
      HasEALType Γ t B →
      (∀ i A, Γ[i]? = some A → Δ[ρ i]? = some A) →
      (∀ i j, i < Γ.length → j < Γ.length → ρ i = ρ j → i ≠ j →
        ∃ A, Γ[i]? = some (.bang A)) →
      HasEALType Δ (t.rename ρ) B

/-- A closed λ-term is EAL-typable if it has some propositional EAL type in the empty context. -/
def IsEALTypable (t : Term) : Prop :=
  ∃ A : EALType, HasEALType [] t A

/-! ### Box-Depth ≤ 1 Propositional EAL (`EAL₁`) -/

/-- Embed a bang-free simple type into `EALType`. -/
def SimpleType.toEAL : SimpleType → EALType
  | .base n  => .base n
  | .arr a b => .arr a.toEAL b.toEAL

/-- Pure affine Curry-style type assignment (`EAL₀`):
`var`, `lam`, `app` with disjoint contexts, and `struct` with injective renaming
(weakening + exchange, zero contraction). -/
inductive HasAffineType : List SimpleType → Term → SimpleType → Prop where
  | var (A : SimpleType) :
      HasAffineType [A] (.var 0) A
  | lam {Γ : List SimpleType} {b : Term} {A B : SimpleType} :
      HasAffineType (A :: Γ) b B →
      HasAffineType Γ (.lam b) (.arr A B)
  | app {Γ₁ Γ₂ : List SimpleType} {f a : Term} {A B : SimpleType} :
      HasAffineType Γ₁ f (.arr A B) →
      HasAffineType Γ₂ a A →
      HasAffineType (Γ₁ ++ Γ₂) (.app f (a.shift Γ₁.length 0)) B
  | struct {Γ Δ : List SimpleType} {t : Term} {B : SimpleType} (ρ : Nat → Nat) :
      HasAffineType Γ t B →
      (∀ i A, Γ[i]? = some A → Δ[ρ i]? = some A) →
      (∀ i j, i < Γ.length → j < Γ.length → ρ i = ρ j → i = j) →
      HasAffineType Δ (t.rename ρ) B

/-- Box-depth ≤ 1 propositional EAL (`EAL₁`):
every `prom` box wraps a pure affine derivation (`HasAffineType`), so no `prom` is nested
inside another `prom` and no contraction occurs inside any `prom`. -/
inductive HasEAL1Type : List EALType → Term → EALType → Prop where
  | var (A : EALType) :
      HasEAL1Type [A] (.var 0) A
  | lam {Γ : List EALType} {b : Term} {A B : EALType} :
      HasEAL1Type (A :: Γ) b B →
      HasEAL1Type Γ (.lam b) (.arr A B)
  | app {Γ₁ Γ₂ : List EALType} {f a : Term} {A B : EALType} :
      HasEAL1Type Γ₁ f (.arr A B) →
      HasEAL1Type Γ₂ a A →
      HasEAL1Type (Γ₁ ++ Γ₂) (.app f (a.shift Γ₁.length 0)) B
  | prom {Γ : List SimpleType} {t : Term} {B : SimpleType} :
      HasAffineType Γ t B →
      HasEAL1Type (Γ.map fun A => .bang A.toEAL) t (.bang B.toEAL)
  | struct {Γ Δ : List EALType} {t : Term} {B : EALType} (ρ : Nat → Nat) :
      HasEAL1Type Γ t B →
      (∀ i A, Γ[i]? = some A → Δ[ρ i]? = some A) →
      (∀ i j, i < Γ.length → j < Γ.length → ρ i = ρ j → i ≠ j →
        ∃ A, Γ[i]? = some (.bang A)) →
      HasEAL1Type Δ (t.rename ρ) B

/-- A closed λ-term is box-depth ≤ 1 EAL-typable (`EAL₁`). -/
def IsEAL1Typable (t : Term) : Prop :=
  ∃ A : EALType, HasEAL1Type [] t A

end LambdaEval
