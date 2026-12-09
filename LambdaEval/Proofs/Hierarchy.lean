import Mathlib.Data.ENat.Monoid
import LambdaEval.Defs
import LambdaEval.Proofs.StrongNormalization

namespace LambdaEval

namespace Term

theorem liftRen_id : liftRen id = id := by
  funext n
  cases n <;> rfl

theorem rename_id (t : Term) : t.rename id = t := by
  induction t with
  | var _ => rfl
  | lam b ih => simp [rename, liftRen_id, ih]
  | app f a ihf iha => simp [rename, ihf, iha]

end Term

/-- Erase the `!` modality to obtain an underlying simple type. -/
def EALType.erase : EALType → SimpleType
  | base n  => .base n
  | arr a b => .arr a.erase b.erase
  | bang a  => a.erase

theorem HasSimpleType.rename {Γ Δ : List SimpleType} {t : Term} {A : SimpleType}
    (ht : HasSimpleType Γ t A) (ρ : Nat → Nat)
    (hρ : ∀ n B, Γ[n]? = some B → Δ[ρ n]? = some B) :
    HasSimpleType Δ (t.rename ρ) A := by
  induction ht generalizing Δ ρ with
  | var h => exact .var (hρ _ _ h)
  | lam _ ih =>
    apply HasSimpleType.lam
    apply ih (Term.liftRen ρ)
    intro n C hn
    cases n with
    | zero => simpa [Term.liftRen] using hn
    | succ k => simpa [Term.liftRen] using hρ k C hn
  | app _ _ ihf iha =>
    exact .app (ihf ρ hρ) (iha ρ hρ)

theorem HasSimpleType.shift {Γ Δ : List SimpleType} {t : Term} {A : SimpleType}
    (ht : HasSimpleType Γ t A) (delta cutoff : Nat)
    (h : ∀ n B, Γ[n]? = some B → Δ[Term.shiftRen delta cutoff n]? = some B) :
    HasSimpleType Δ (t.shift delta cutoff) A :=
  ht.rename _ h

theorem HasSimpleType.weaken_append {Γ Δ : List SimpleType} {t : Term} {A : SimpleType}
    (ht : HasSimpleType Γ t A) :
    HasSimpleType (Γ ++ Δ) t A := by
  have h := ht.rename id (Δ := Γ ++ Δ) fun n B hn => by
    have hlt : n < Γ.length := by
      cases Nat.lt_or_ge n Γ.length with
      | inl hlt => exact hlt
      | inr hge =>
        rw [List.getElem?_eq_none hge] at hn
        cases hn
    rw [id, List.getElem?_append_left hlt]
    exact hn
  rwa [Term.rename_id] at h

/-- Every propositional EAL typing derivation erases `!` to a valid STLC typing derivation. -/
theorem HasEALType.toSTLC {d : ℕ∞} {Γ : List EALType} {t : Term} {A : EALType}
    (h : HasEALType d Γ t A) :
    HasSimpleType (Γ.map EALType.erase) t A.erase := by
  induction h with
  | var A =>
    exact .var rfl
  | lam _ ih =>
    exact .lam ih
  | @app _ Γ₁ Γ₂ f a A B _ _ ihf iha =>
    rw [List.map_append]
    apply HasSimpleType.app (A := A.erase)
    · exact ihf.weaken_append
    · apply iha.shift Γ₁.length 0
      intro n C hn
      simp only [Term.shiftRen, Nat.not_lt_zero, ↓reduceIte]
      have hlen : (Γ₁.map EALType.erase).length = Γ₁.length := List.length_map _
      rw [List.getElem?_append_right (by omega)]
      have : n + Γ₁.length - (Γ₁.map EALType.erase).length = n := by omega
      rw [this]
      exact hn
  | @prom _ Γ t B _ ih =>
    have hcomp : EALType.erase ∘ EALType.bang = EALType.erase := rfl
    simpa [List.map_map, hcomp, EALType.erase] using ih
  | @struct _ Γ Δ t B ρ _ htype _ ih =>
    apply ih.rename ρ
    intro n C hn
    rw [List.getElem?_map] at hn
    cases hΓ : Γ[n]? with
    | none => simp [hΓ] at hn
    | some X =>
      simp only [hΓ, Option.map_some, Option.some.injEq] at hn
      subst hn
      rw [List.getElem?_map, htype n X hΓ]
      rfl

/-- Every propositional EAL-typable term is STLC-typable. -/
theorem IsEALTypable.toSTLC {d : ℕ∞} {t : Term} (h : IsEALTypable d t) : IsSTLCTypable t :=
  let ⟨A, hA⟩ := h
  ⟨A.erase, hA.toSTLC⟩

/-- A derivation of box depth at most `d` has box depth at most any `d' ≥ d`. -/
theorem HasEALType.mono {d d' : ℕ∞} {Γ : List EALType} {t : Term} {A : EALType}
    (h : HasEALType d Γ t A) (hle : d ≤ d') : HasEALType d' Γ t A := by
  induction h generalizing d' with
  | var A => exact .var A
  | lam _ ih => exact .lam (ih hle)
  | app _ _ ihf iha => exact .app (ihf hle) (iha hle)
  | @prom d Γ t B _ ih =>
    obtain ⟨e, rfl, he⟩ : ∃ e, d' = e + 1 ∧ d ≤ e := by
      cases d' using ENat.recTopCoe with
      | top => exact ⟨⊤, rfl, le_top⟩
      | coe n =>
        cases n with
        | zero =>
          exact absurd ((le_add_self : (1 : ℕ∞) ≤ d + 1).trans hle) (by simp)
        | succ n =>
          refine ⟨n, by push_cast; rfl, ?_⟩
          exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 hle
    exact .prom (ih he)
  | struct ρ _ htype hcontr ih => exact .struct ρ (ih hle) htype hcontr

theorem IsEALTypable.mono {d d' : ℕ∞} {t : Term} (h : IsEALTypable d t) (hle : d ≤ d') :
    IsEALTypable d' t :=
  let ⟨A, hA⟩ := h
  ⟨A, hA.mono hle⟩

/-! ### Conjecture hierarchy: Full LC (SN) → STLC → EAL -/

/-- Monotonicity: meeting a bound implies meeting any smaller bound. -/
theorem lambdaEvalWithin_mono {b₁ b₂ : Bound} (h : b₁ ≤ b₂) :
    LambdaEvalWithin b₂ → LambdaEvalWithin b₁ := by
  rintro ⟨M, hM⟩
  exact ⟨M, fun t nf n hb => hM t nf n (h t nf n hb)⟩

theorem Bound.fragment_mono {S₁ S₂ : Term → Prop} (h : ∀ t, S₁ t → S₂ t) :
    Bound.fragment S₁ ≤ Bound.fragment S₂ :=
  fun t _ _ hS => h t hS

theorem lambdaEval_BetaPolySNClosed_imp_BetaPolySTLC :
    LambdaEval_BetaPolySNClosed → LambdaEval_BetaPolySTLC := fun ⟨p, h⟩ =>
  ⟨p, lambdaEvalWithin_mono (inf_le_inf_right _ (Bound.fragment_mono fun _ h => h.toSNClosed)) h⟩

theorem lambdaEval_BetaPolySTLC_imp_BetaPolyEAL :
    LambdaEval_BetaPolySTLC → LambdaEval_BetaPolyEAL := fun ⟨p, h⟩ =>
  ⟨p, lambdaEvalWithin_mono (inf_le_inf_right _ (Bound.fragment_mono fun _ h => h.toSTLC)) h⟩

end LambdaEval
