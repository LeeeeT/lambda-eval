import LambdaEval.Defs
import LambdaEval.Proofs.Hierarchy

/-!
# Box Depth ≤ 1 EAL with Affine Boxes, and Term Encoding Bounds

`IsEALTypable 1` (`EAL₁`) lives in `Defs/Fragments.lean`; `LambdaEval_BetaPolyEAL1` in
`Defs/Conjectures.lean`. This file defines the sub-fragment the `EAL₁` development handles:
pure affine typing `HasAffineType` / `IsAffineTypable`, and box depth ≤ 1 with affine boxes
`HasAffineBoxType` / `IsAffineBoxTypable`. It proves:
- Inclusions `affine ⊆ IsEALTypable 0`, `affine boxes ⊆ IsEALTypable 1 ⊆ IsEALTypable ⊤ ⊆ STLC ⊆ SN-Closed`.
- Verified prefix-free decoding `Term.decode`, `Term.decode_encode`, and polynomial length
  bounds for `Term.encode` on closed terms.
- Sanity-check witness derivations (`I`, `K`, `2`, and `t_n = 2 (2 (... (2 I)))`) with affine boxes.
-/

namespace LambdaEval

/-! ### Pure affine typing and box depth ≤ 1 with affine boxes -/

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

/-- Box depth ≤ 1 EAL with affine boxes: every `prom` box wraps a pure affine derivation
(`HasAffineType`), so no `prom` is nested inside another `prom`, and no contraction and no `!`
occurs inside any `prom`. A strict sub-fragment of `HasEALType 1` (which allows contraction of
`!`-typed variables inside boxes); the `EAL₁` development below is stated for it. -/
inductive HasAffineBoxType : List EALType → Term → EALType → Prop where
  | var (A : EALType) :
      HasAffineBoxType [A] (.var 0) A
  | lam {Γ : List EALType} {b : Term} {A B : EALType} :
      HasAffineBoxType (A :: Γ) b B →
      HasAffineBoxType Γ (.lam b) (.arr A B)
  | app {Γ₁ Γ₂ : List EALType} {f a : Term} {A B : EALType} :
      HasAffineBoxType Γ₁ f (.arr A B) →
      HasAffineBoxType Γ₂ a A →
      HasAffineBoxType (Γ₁ ++ Γ₂) (.app f (a.shift Γ₁.length 0)) B
  | prom {Γ : List SimpleType} {t : Term} {B : SimpleType} :
      HasAffineType Γ t B →
      HasAffineBoxType (Γ.map fun A => .bang A.toEAL) t (.bang B.toEAL)
  | struct {Γ Δ : List EALType} {t : Term} {B : EALType} (ρ : Nat → Nat) :
      HasAffineBoxType Γ t B →
      (∀ i A, Γ[i]? = some A → Δ[ρ i]? = some A) →
      (∀ i j, i < Γ.length → j < Γ.length → ρ i = ρ j → i ≠ j →
        ∃ A, Γ[i]? = some (.bang A)) →
      HasAffineBoxType Δ (t.rename ρ) B

/-- A closed λ-term is typable in box depth ≤ 1 EAL with affine boxes. -/
def IsAffineBoxTypable (t : Term) : Prop :=
  ∃ A : EALType, HasAffineBoxType [] t A

/-- A closed λ-term is affine-typable. -/
def IsAffineTypable (t : Term) : Prop :=
  ∃ A : SimpleType, HasAffineType [] t A

/-! ### Inclusions into depth-bounded EAL -/

theorem HasAffineType.toEAL {Γ : List SimpleType} {t : Term} {A : SimpleType}
    (h : HasAffineType Γ t A) :
    HasEALType 0 (Γ.map SimpleType.toEAL) t A.toEAL := by
  induction h with
  | var A =>
    exact .var A.toEAL
  | lam _ ih =>
    exact .lam ih
  | @app Γ₁ Γ₂ f a A B _ _ ihf iha =>
    rw [List.map_append]
    have hlen : (Γ₁.map SimpleType.toEAL).length = Γ₁.length := List.length_map _
    rw [← hlen]
    exact .app ihf iha
  | @struct Γ Δ t B ρ _ htype hinj ih =>
    apply HasEALType.struct ρ ih
    · intro i X hi
      rw [List.getElem?_map] at hi
      cases hΓ : Γ[i]? with
      | none => simp [hΓ] at hi
      | some Y =>
        simp only [hΓ, Option.map_some, Option.some.injEq] at hi
        subst hi
        rw [List.getElem?_map, htype i Y hΓ]
        rfl
    · intro i j hi hj hEq hne
      rw [List.length_map] at hi hj
      exact absurd (hinj i j hi hj hEq) hne

theorem HasAffineType.toAffineBox {Γ : List SimpleType} {t : Term} {A : SimpleType}
    (h : HasAffineType Γ t A) :
    HasAffineBoxType (Γ.map SimpleType.toEAL) t A.toEAL := by
  induction h with
  | var A =>
    exact .var A.toEAL
  | lam _ ih =>
    exact .lam ih
  | @app Γ₁ Γ₂ f a A B _ _ ihf iha =>
    rw [List.map_append]
    have hlen : (Γ₁.map SimpleType.toEAL).length = Γ₁.length := List.length_map _
    rw [← hlen]
    exact .app ihf iha
  | @struct Γ Δ t B ρ _ htype hinj ih =>
    apply HasAffineBoxType.struct ρ ih
    · intro i X hi
      rw [List.getElem?_map] at hi
      cases hΓ : Γ[i]? with
      | none => simp [hΓ] at hi
      | some Y =>
        simp only [hΓ, Option.map_some, Option.some.injEq] at hi
        subst hi
        rw [List.getElem?_map, htype i Y hΓ]
        rfl
    · intro i j hi hj hEq hne
      rw [List.length_map] at hi hj
      exact absurd (hinj i j hi hj hEq) hne

theorem HasAffineBoxType.toEAL {Γ : List EALType} {t : Term} {A : EALType}
    (h : HasAffineBoxType Γ t A) :
    HasEALType 1 Γ t A := by
  induction h with
  | var A => exact .var A
  | lam _ ih => exact .lam ih
  | app _ _ ihf iha => exact .app ihf iha
  | @prom Γ t B haff =>
    have hmap : (Γ.map fun A => EALType.bang A.toEAL) = (Γ.map SimpleType.toEAL).map .bang := by
      simp [List.map_map]
    rw [hmap]
    have h := HasEALType.prom haff.toEAL
    rwa [zero_add] at h
  | struct ρ _ htype hcontr ih => exact .struct ρ ih htype hcontr

theorem IsAffineBoxTypable.toEAL {t : Term} (h : IsAffineBoxTypable t) : IsEALTypable 1 t :=
  let ⟨A, hA⟩ := h
  ⟨A, hA.toEAL⟩

theorem IsAffineBoxTypable.toSTLC {t : Term} (h : IsAffineBoxTypable t) : IsSTLCTypable t :=
  h.toEAL.toSTLC

theorem IsAffineBoxTypable.toSNClosed {t : Term} (h : IsAffineBoxTypable t) : IsSNClosed t :=
  h.toSTLC.toSNClosed

theorem lambdaEval_BetaPolyEAL_imp_BetaPolyEAL1 :
    LambdaEval_BetaPolyEAL → LambdaEval_BetaPolyEAL1 := fun ⟨p, h⟩ =>
  ⟨p, lambdaEvalWithin_mono (inf_le_inf_right _ (Bound.fragment_mono fun _ h => h.mono le_top)) h⟩

/-! ### Prefix-Free Term Decoding & Encoding Size Bounds -/

namespace Term

/-- Decode a prefix-free unary natural number (`n` ones followed by a `0`). -/
def decodeNatAux : List Bool → Option (Nat × List Bool)
  | false :: rest => some (0, rest)
  | true :: rest =>
    match decodeNatAux rest with
    | some (n, rest') => some (n + 1, rest')
    | none => none
  | [] => none

theorem decodeNatAux_encodeNat (n : Nat) (rest : List Bool) :
    decodeNatAux (encodeNat n ++ rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [encodeNat, List.cons_append, decodeNatAux, ih]

theorem encodeNat_length (n : Nat) : (encodeNat n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [encodeNat, ih]

/-- Fuel-bounded prefix-free decoder for `Term.encode` (using remaining bit-list length as fuel). -/
def decodeAux : Nat → List Bool → Option (Term × List Bool)
  | 0, _ => none
  | fuel + 1, bs =>
    match bs with
    | false :: false :: rest =>
      match decodeNatAux rest with
      | some (n, rest') => some (.var n, rest')
      | none => none
    | false :: true :: rest =>
      match decodeAux fuel rest with
      | some (b, rest') => some (.lam b, rest')
      | none => none
    | true :: rest =>
      match decodeAux fuel rest with
      | some (f, rest') =>
        match decodeAux fuel rest' with
        | some (a, rest'') => some (.app f a, rest'')
        | none => none
      | none => none
    | _ => none

/-- Decode a binary-encoded `Term` if the entire bitstring matches a single term. -/
def decode (bs : List Bool) : Option Term :=
  match decodeAux bs.length bs with
  | some (t, []) => some t
  | _ => none

theorem decodeAux_encode (t : Term) (rest : List Bool) (fuel : Nat) (hf : t.size ≤ fuel) :
    decodeAux fuel (t.encode ++ rest) = some (t, rest) := by
  induction t generalizing rest fuel with
  | var n =>
    cases fuel with
    | zero => simp [size] at hf
    | succ k =>
      simp only [encode, List.cons_append, decodeAux, decodeNatAux_encodeNat]
  | lam b ih =>
    cases fuel with
    | zero => simp [size] at hf
    | succ k =>
      simp only [size] at hf
      simp only [encode, List.cons_append, decodeAux, ih rest k (by omega)]
  | app f a ihf iha =>
    cases fuel with
    | zero => simp [size] at hf
    | succ k =>
      simp only [size] at hf
      simp only [encode, List.cons_append, List.append_assoc, decodeAux,
        ihf (a.encode ++ rest) k (by omega), iha rest k (by omega)]

theorem size_le_encode_length (t : Term) : t.size ≤ t.encode.length := by
  induction t with
  | var n =>
    simp [size, encode, encodeNat_length]
  | lam b ih =>
    simp only [size, encode, List.length_cons]
    omega
  | app f a ihf iha =>
    simp only [size, encode, List.length_cons, List.length_append]
    omega

theorem decode_encode (t : Term) : decode t.encode = some t := by
  unfold decode
  have h := decodeAux_encode t [] t.encode.length t.size_le_encode_length
  rw [List.append_nil] at h
  simp [h]

theorem encode_injective {t₁ t₂ : Term} (h : t₁.encode = t₂.encode) : t₁ = t₂ := by
  have h1 := decode_encode t₁
  have h2 := decode_encode t₂
  rw [h] at h1
  rw [h1] at h2
  exact Option.some.inj h2

/-- Quadratic upper bound on `t.encode.length` for terms closed at depth `k`. -/
theorem encode_length_le_of_closedAt {t : Term} {k : Nat} (hc : t.ClosedAt k) :
    t.encode.length ≤ (k + 2 + t.size) * t.size := by
  induction t generalizing k with
  | var n =>
    simp only [ClosedAt] at hc
    simp only [encode, size, List.length_cons, encodeNat_length]
    omega
  | lam b ih =>
    simp only [ClosedAt] at hc
    have hih := ih hc
    simp only [encode, size, List.length_cons]
    have h1 : (k + 1 + 2 + b.size) * b.size ≤ (k + 2 + (1 + b.size)) * b.size := by
      exact Nat.mul_le_mul_right b.size (by omega)
    have h2 : 2 + (k + 2 + (1 + b.size)) * b.size ≤ (k + 2 + (1 + b.size)) * (1 + b.size) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    omega
  | app f a ihf iha =>
    simp only [ClosedAt] at hc
    have hf := ihf hc.1
    have ha := iha hc.2
    simp only [encode, size, List.length_cons, List.length_append]
    have hfm : (k + 2 + f.size) * f.size ≤ (k + 2 + (1 + f.size + a.size)) * f.size :=
      Nat.mul_le_mul_right f.size (by omega)
    have ham : (k + 2 + a.size) * a.size ≤ (k + 2 + (1 + f.size + a.size)) * a.size :=
      Nat.mul_le_mul_right a.size (by omega)
    have hcomb : 1 + (k + 2 + (1 + f.size + a.size)) * f.size +
        (k + 2 + (1 + f.size + a.size)) * a.size ≤
        (k + 2 + (1 + f.size + a.size)) * (1 + f.size + a.size) := by
      have : (k + 2 + (1 + f.size + a.size)) * (1 + f.size + a.size) =
          (k + 2 + (1 + f.size + a.size)) +
          (k + 2 + (1 + f.size + a.size)) * f.size +
          (k + 2 + (1 + f.size + a.size)) * a.size := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega
    omega

theorem encode_length_le_of_closed {t : Term} (hc : t.Closed) :
    t.encode.length ≤ (t.size + 2) * t.size := by
  simpa [Nat.zero_add, Nat.add_comm] using encode_length_le_of_closedAt hc

end Term

/-! ### Verified `EAL₁` Witness Terms (`I`, `K`, `2`, `t_n = 2^n I`) -/

namespace EAL1Examples

/-- `I = λx. x`. -/
def termI : Term := .lam (.var 0)

/-- `K = λx. λy. x`. -/
def termK : Term := .lam (.lam (.var 1))

/-- Church numeral `2 = λf. λx. f (f x)`. -/
def termTwo : Term := .lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))

/-- `t_n = 2 (2 (... (2 I)))`, separating `L_min = 3n` from `L_LO = Ω(2^n)` inside `EAL₁`. -/
def iterTwo : Nat → Term
  | 0     => termI
  | n + 1 => .app termTwo (iterTwo n)

theorem hasAffineType_I (A : SimpleType) :
    HasAffineType [] termI (.arr A A) :=
  .lam (.var A)

theorem hasAffineType_K (A B : SimpleType) :
    HasAffineType [] termK (.arr A (.arr B A)) := by
  apply HasAffineType.lam
  apply HasAffineType.lam
  have h := HasAffineType.struct (Γ := [A]) (Δ := [B, A]) (fun _ => 1) (.var A)
    (fun i C hi => by
      cases i with
      | zero => simpa using hi
      | succ _ => simp at hi)
    (fun i j hi hj _ => by
      simp at hi hj
      omega)
  simpa [Term.rename] using h

theorem hasAffineBoxType_two (A : SimpleType) :
    HasAffineBoxType [] termTwo (.arr (.bang (SimpleType.arr A A).toEAL) (.bang (SimpleType.arr A A).toEAL)) := by
  -- Inner pure affine derivation: [A → A, A → A] ⊢ λx. var 1 (var 2 (var 0)) : A → A
  have hinner :
      HasAffineType [.arr A A, .arr A A]
        (.lam (.app (.var 1) (.app (.var 2) (.var 0))))
        (.arr A A) := by
    -- Build [A → A, A] ⊢ var 0 (var 1) : A
    have hfx : HasAffineType [.arr A A, A] (.app (.var 0) (.var 1)) A := by
      have h := HasAffineType.app (.var (.arr A A)) (.var A)
      simpa [Term.shift, Term.rename, Term.shiftRen] using h
    -- Apply var 0 : A → A to that: [A → A, A → A, A] ⊢ var 0 (var 1 (var 2)) : A
    have hffx : HasAffineType [.arr A A, .arr A A, A]
        (.app (.var 0) (.app (.var 1) (.var 2))) A := by
      have h := HasAffineType.app (.var (.arr A A)) hfx
      simpa [Term.shift, Term.rename, Term.shiftRen] using h
    -- Exchange [A → A, A → A, A] ↦ [A, A → A, A → A] via ρ = [1, 2, 0]
    let ρ : Nat → Nat := fun
      | 0 => 1
      | 1 => 2
      | _ => 0
    have hperm : HasAffineType [A, .arr A A, .arr A A]
        ((Term.app (.var 0) (.app (.var 1) (.var 2))).rename ρ) A := by
      apply HasAffineType.struct ρ hffx
      · intro i C hi
        match i with
        | 0 => simpa [ρ] using hi
        | 1 => simpa [ρ] using hi
        | 2 => simpa [ρ] using hi
        | n + 3 => simp at hi
      · intro i j hi hj hEq
        simp at hi hj
        match i, j with
        | 0, 0 | 1, 1 | 2, 2 => rfl
        | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 => simp [ρ] at hEq
    exact .lam (by simpa [Term.rename, ρ] using hperm)
  -- Promote: [!(A → A), !(A → A)] ⊢ λx. var 1 (var 2 (var 0)) : !(A → A)
  have hprom := HasAffineBoxType.prom hinner
  -- Contract both !(A → A) variables into index 0
  have hcontr : HasAffineBoxType [.bang (SimpleType.arr A A).toEAL]
      (.lam (.app (.var 1) (.app (.var 1) (.var 0))))
      (.bang (SimpleType.arr A A).toEAL) := by
    have h := HasAffineBoxType.struct (Δ := [.bang (SimpleType.arr A A).toEAL]) (fun _ => 0) hprom
      (fun i C hi => by
        match i with
        | 0 => simpa using hi
        | 1 => simpa using hi
        | n + 2 => simp at hi)
      (fun i j hi hj _ _ => by
        simp at hi
        match i with
        | 0 => exact ⟨(SimpleType.arr A A).toEAL, rfl⟩
        | 1 => exact ⟨(SimpleType.arr A A).toEAL, rfl⟩)
    simpa [Term.rename, Term.liftRen] using h
  exact .lam hcontr

theorem hasAffineBoxType_iterTwo (A : SimpleType) (n : Nat) :
    HasAffineBoxType [] (iterTwo n) (.bang (SimpleType.arr A A).toEAL) := by
  induction n with
  | zero =>
    simpa [iterTwo] using HasAffineBoxType.prom (hasAffineType_I A)
  | succ k ih =>
    have happ := HasAffineBoxType.app (hasAffineBoxType_two A) ih
    have hshift : (iterTwo k).shift 0 0 = iterTwo k := by
      have hren : Term.shiftRen 0 0 = id := by
        funext m
        simp [Term.shiftRen]
      simp [Term.shift, hren, Term.rename_id]
    simpa [iterTwo, hshift] using happ

theorem isAffineBoxTypable_iterTwo (n : Nat) : IsAffineBoxTypable (iterTwo n) :=
  ⟨.bang (SimpleType.arr (.base 0) (.base 0)).toEAL, hasAffineBoxType_iterTwo (.base 0) n⟩

end EAL1Examples

end LambdaEval
