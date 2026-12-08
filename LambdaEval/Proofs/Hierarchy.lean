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

private theorem getElem?_insert {α : Type} (Γ₁ Γ₂ : List α) (X : α) (n : Nat) :
    (Γ₁ ++ X :: Γ₂)[n]? =
      if n < Γ₁.length then Γ₁[n]?
      else if n = Γ₁.length then some X
      else Γ₂[n - Γ₁.length - 1]? := by
  by_cases h1 : n < Γ₁.length
  · simp [h1, List.getElem?_append_left h1]
  · rw [List.getElem?_append_right (Nat.le_of_not_lt h1)]
    by_cases h2 : n = Γ₁.length
    · subst h2; simp
    · simp only [h1, h2, ↓reduceIte]
      have hgt : 0 < n - Γ₁.length := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hgt)
      rw [hk]
      simp

theorem HasSimpleType.substBeta_aux {Γ₁ Γ₂ : List SimpleType} {t s : Term} {A B : SimpleType}
    (ht : HasSimpleType (Γ₁ ++ A :: Γ₂) t B) (hs : HasSimpleType (Γ₁ ++ Γ₂) s A) :
    HasSimpleType (Γ₁ ++ Γ₂) (t.substBeta Γ₁.length s) B := by
  generalize hctx : Γ₁ ++ A :: Γ₂ = Γ at ht
  induction ht generalizing Γ₁ Γ₂ s with
  | @var _ n C h =>
    subst hctx
    rw [getElem?_insert] at h
    simp only [Term.substBeta]
    by_cases hlt : n < Γ₁.length
    · simp only [hlt, ↓reduceIte] at h ⊢
      exact .var (by rw [List.getElem?_append_left hlt]; exact h)
    · by_cases heq : n = Γ₁.length
      · subst heq
        simp only [Nat.lt_irrefl, ↓reduceIte] at h ⊢
        cases h
        exact hs
      · simp only [hlt, heq, ↓reduceIte] at h ⊢
        apply HasSimpleType.var
        have hge : Γ₁.length ≤ n - 1 := by omega
        rw [List.getElem?_append_right hge]
        have : n - 1 - Γ₁.length = n - Γ₁.length - 1 := by omega
        simpa [this] using h
  | @lam _ _ C _ _ ih =>
    subst hctx
    apply HasSimpleType.lam
    have hlam := ih (Γ₁ := C :: Γ₁) (Γ₂ := Γ₂) (s := s.shift 1 0)
    apply hlam
    · apply hs.shift 1 0
      intro n C hn
      simp [Term.shiftRen, hn]
    · rfl
  | app _ _ ihf iha =>
    subst hctx
    exact .app (ihf hs rfl) (iha hs rfl)

/-- Every propositional EAL typing derivation erases `!` to a valid STLC typing derivation. -/
theorem HasEALType.toSTLC {Γ : List EALType} {t : Term} {A : EALType}
    (h : HasEALType Γ t A) :
    HasSimpleType (Γ.map EALType.erase) t A.erase := by
  induction h with
  | var A =>
    exact .var rfl
  | lam _ ih =>
    exact .lam ih
  | @app Γ₁ Γ₂ f a A B _ _ ihf iha =>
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
  | @prom Γ t B _ ih =>
    have hcomp : EALType.erase ∘ EALType.bang = EALType.erase := rfl
    simpa [List.map_map, hcomp, EALType.erase] using ih
  | @struct Γ Δ t B ρ _ htype _ ih =>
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
  | @cut Γ₁ Γ₂ u t A B _ _ ihu iht =>
    rw [List.map_append]
    have hu' : HasSimpleType (Γ₁.map EALType.erase ++ Γ₂.map EALType.erase) u A.erase :=
      ihu.weaken_append
    have ht' : HasSimpleType
        ([] ++ A.erase :: (Γ₁.map EALType.erase ++ Γ₂.map EALType.erase))
        (t.shift Γ₁.length 1) B.erase := by
      apply iht.shift Γ₁.length 1
      intro n C hn
      cases n with
      | zero => simpa [Term.shiftRen, EALType.erase] using hn
      | succ k =>
        have hnot : ¬ (k + 1 < 1) := by omega
        have hidx : k + 1 + Γ₁.length = (k + Γ₁.length) + 1 := by omega
        simp only [Term.shiftRen, hnot, ↓reduceIte, hidx, List.nil_append, List.map_cons,
          List.getElem?_cons_succ] at hn ⊢
        have hlen : (Γ₁.map EALType.erase).length = Γ₁.length := List.length_map _
        have hge : (Γ₁.map EALType.erase).length ≤ k + Γ₁.length := by omega
        rw [List.getElem?_append_right hge]
        have : k + Γ₁.length - (Γ₁.map EALType.erase).length = k := by omega
        rw [this]
        exact hn
    exact ht'.substBeta_aux hu'

/-- Every propositional EAL-typable term is STLC-typable. -/
theorem IsEALTypable.toSTLC {t : Term} (h : IsEALTypable t) : IsSTLCTypable t :=
  let ⟨A, hA⟩ := h
  ⟨A.erase, hA.toSTLC⟩

/-! ### Conjecture hierarchy: Full LC (SN) → STLC → EAL -/

/-- Monotonicity: solving a larger fragment implies solving any subfragment. -/
theorem polyTimeLambdaEvalOn_mono {S₁ S₂ : Term → Prop} (h : ∀ t, S₁ t → S₂ t) :
    PolyTimeLambdaEvalOn S₂ → PolyTimeLambdaEvalOn S₁ := by
  rintro ⟨M, p, hM⟩
  exact ⟨M, p, fun t nf L hs hn => hM t nf L (h t hs) hn⟩

theorem polyTimeLambdaEval_imp_STLC :
    PolyTimeLambdaEval → PolyTimeLambdaEval_STLC :=
  polyTimeLambdaEvalOn_mono fun _ h => h.toSNClosed

theorem polyTimeLambdaEval_STLC_imp_EAL :
    PolyTimeLambdaEval_STLC → PolyTimeLambdaEval_EAL :=
  polyTimeLambdaEvalOn_mono fun _ h => h.toSTLC

end LambdaEval
