import LambdaEval.Proofs.EAL1.EAL1Net

/-!
# Compilation of `EAL₁`-Typable Terms to Typed, Labeled Interaction Nets

Proves that for any closed `EAL₁`-typable λ-term `t` (`HasAffineBoxType [] t A`), its
unlabeled interaction net `g₀ := Net.termToNet t` satisfies:
1. `g₀.WellFormed` (from `NetWF.lean`) and `g₀.size ≤ 2 * t.size + 1`.
2. `PolNet g₀ (fun _ => true)` (all fans are `fan+`, zero `era+`, zero `fan-`).
3. `EAL1Typed g₀ (fun _ => true) dp ty` (depth-0/depth-1 typing from `HasAffineBoxType [] t A`,
   with zero depth-1 fans).
4. `LReadbackIn` and all initial structural invariants for `Simulation.lean`.
-/

namespace LambdaEval

/-! ## Section 1: Free Variable Occurrence Counts (`Term.varOccs`) -/

/-- Number of free occurrences of de Bruijn index `k` in `t`. -/
def Term.varOccs (k : Nat) : Term → Nat
  | .var n   => if n == k then 1 else 0
  | .lam b   => b.varOccs (k + 1)
  | .app f a => f.varOccs k + a.varOccs k

theorem Term.closedAt_mono {t : Term} {n m : Nat} (h : t.ClosedAt n) (hle : n ≤ m) :
    t.ClosedAt m := by
  induction t generalizing n m with
  | var k => simp only [Term.ClosedAt] at h ⊢; omega
  | lam b ih => exact ih h (by omega)
  | app f a ihf iha => exact ⟨ihf h.1 hle, iha h.2 hle⟩

theorem Term.closedAt_rename {t : Term} {n m : Nat} {ρ : Nat → Nat}
    (h : t.ClosedAt n) (hρ : ∀ i, i < n → ρ i < m) : (t.rename ρ).ClosedAt m := by
  induction t generalizing n m ρ with
  | var k => exact hρ k h
  | lam b ih =>
    apply ih h
    intro i hi
    cases i with
    | zero => simp [Term.liftRen]
    | succ i' => simp only [Term.liftRen]; have := hρ i' (by omega); omega
  | app f a ihf iha => exact ⟨ihf h.1 hρ, iha h.2 hρ⟩

theorem Term.closedAt_shift {t : Term} {n m d : Nat}
    (h : t.ClosedAt n) (hle : n + d ≤ m) : (t.shift d 0).ClosedAt m :=
  Term.closedAt_rename h (fun i hi => by simp [Term.shiftRen]; omega)

theorem Term.rename_rename (t : Term) (ρ₁ ρ₂ : Nat → Nat) :
    (t.rename ρ₂).rename ρ₁ = t.rename (fun i => ρ₁ (ρ₂ i)) := by
  induction t generalizing ρ₁ ρ₂ with
  | var _ => rfl
  | lam b ih =>
    simp only [Term.rename, ih]
    congr 1; congr 1
    funext i; cases i <;> rfl
  | app f a ihf iha => simp only [Term.rename, ihf, iha]

theorem Term.varOccs_eq_zero_of_closedAt {t : Term} {n : Nat} (hc : t.ClosedAt n) :
    ∀ k, n ≤ k → t.varOccs k = 0 := by
  induction t generalizing n with
  | var m =>
    intro k hk
    simp only [Term.ClosedAt] at hc
    simp only [Term.varOccs]
    have hne : (m == k) = false := beq_false_of_ne (by omega)
    simp [hne]
  | lam b ih =>
    intro k hk
    simp only [Term.ClosedAt] at hc
    simp only [Term.varOccs]
    exact ih hc (k + 1) (by omega)
  | app f a ihf iha =>
    intro k hk
    simp only [Term.ClosedAt] at hc
    simp only [Term.varOccs]
    rw [ihf hc.1 k hk, iha hc.2 k hk]

theorem Term.varOccs_shift {t : Term} {d c : Nat} :
    ∀ k, (t.shift d c).varOccs k =
      if k < c then t.varOccs k
      else if k < c + d then 0
      else t.varOccs (k - d) := by
  suffices h : ∀ (t : Term) (c k : Nat),
      (t.rename (Term.shiftRen d c)).varOccs k =
        if k < c then t.varOccs k
        else if k < c + d then 0
        else t.varOccs (k - d) from fun k => h t c k
  intro t
  induction t with
  | var n =>
    intro c k
    simp only [Term.rename, Term.shiftRen, Term.varOccs]
    by_cases hnc : n < c
    · simp only [hnc, ↓reduceIte]
      by_cases hkc : k < c
      · simp [hkc]
      · simp only [hkc, ↓reduceIte]
        have hne : (n == k) = false := beq_false_of_ne (by omega)
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        split
        · rfl
        · rename_i hge
          have hne2 : (n == k - d) = false := beq_false_of_ne (by omega)
          simp [hne2]
    · simp only [hnc, ↓reduceIte]
      by_cases hkc : k < c
      · simp only [hkc, ↓reduceIte]
        have h1 : (n + d == k) = false := beq_false_of_ne (by omega)
        have h2 : (n == k) = false := beq_false_of_ne (by omega)
        simp [h1, h2]
      · simp only [hkc, ↓reduceIte]
        by_cases hkcd : k < c + d
        · simp only [hkcd, ↓reduceIte]
          have h1 : (n + d == k) = false := beq_false_of_ne (by omega)
          simp [h1]
        · simp only [hkcd, ↓reduceIte]
          by_cases heq : n + d = k
          · have heq2 : n = k - d := by omega
            simp [heq2]; omega
          · have hne2 : n ≠ k - d := by omega
            simp [beq_false_of_ne heq, beq_false_of_ne hne2]
  | lam b ih =>
    intro c k
    have hlift : Term.liftRen (Term.shiftRen d c) = Term.shiftRen d (c + 1) := by
      funext i; cases i with
      | zero => simp [Term.liftRen, Term.shiftRen]
      | succ i' =>
        simp only [Term.liftRen, Term.shiftRen]
        by_cases h : i' < c
        · have h1 : i' + 1 < c + 1 := by omega
          simp [h, h1]
        · have h1 : ¬ (i' + 1 < c + 1) := by omega
          simp [h, h1]; omega
    simp only [Term.rename, Term.varOccs, hlift, ih (c + 1) (k + 1)]
    by_cases hkc : k < c
    · have h1 : k + 1 < c + 1 := by omega
      simp [hkc, h1]
    · have h1 : ¬ (k + 1 < c + 1) := by omega
      simp only [hkc, h1, ↓reduceIte]
      by_cases hkcd : k < c + d
      · have h2 : k + 1 < c + 1 + d := by omega
        simp [hkcd, h2]
      · have h2 : ¬ (k + 1 < c + 1 + d) := by omega
        simp only [hkcd, h2, ↓reduceIte]
        have hsub : k + 1 - d = (k - d) + 1 := by omega
        rw [hsub]
  | app f a ihf iha =>
    intro c k
    simp only [Term.rename, Term.varOccs, ihf c k, iha c k]
    split <;> [rfl; (split <;> rfl)]

theorem Term.varOccs_rename_eq_zero_of_no_preimage {t : Term} :
    ∀ {n : Nat} {ρ : Nat → Nat} {k : Nat},
      t.ClosedAt n → (∀ i, i < n → ρ i ≠ k) → (t.rename ρ).varOccs k = 0 := by
  induction t with
  | var m =>
    intro n ρ k hc hno
    simp only [Term.ClosedAt] at hc
    simp only [Term.rename, Term.varOccs]
    simp [beq_false_of_ne (hno m hc)]
  | lam b ih =>
    intro n ρ k hc hno
    simp only [Term.ClosedAt] at hc
    simp only [Term.rename, Term.varOccs]
    apply ih hc
    intro i hi
    cases i with
    | zero => simp [Term.liftRen]
    | succ i' =>
      simp only [Term.liftRen]
      have := hno i' (by omega); omega
  | app f a ihf iha =>
    intro n ρ k hc hno
    simp only [Term.ClosedAt] at hc
    simp only [Term.rename, Term.varOccs]
    rw [ihf hc.1 hno, iha hc.2 hno]

theorem Term.varOccs_rename_eq_of_unique_preimage {t : Term} :
    ∀ {n : Nat} {ρ : Nat → Nat} {k i₀ : Nat},
      t.ClosedAt n → i₀ < n → ρ i₀ = k →
      (∀ i, i < n → ρ i = k → i = i₀) →
      (t.rename ρ).varOccs k = t.varOccs i₀ := by
  induction t with
  | var m =>
    intro n ρ k i₀ hc hi₀ hρ huniq
    simp only [Term.ClosedAt] at hc
    simp only [Term.rename, Term.varOccs]
    by_cases hm : m = i₀
    · subst hm; simp [hρ]
    · have hne : ρ m ≠ k := fun h => hm (huniq m hc h)
      simp [beq_false_of_ne hne, beq_false_of_ne hm]
  | lam b ih =>
    intro n ρ k i₀ hc hi₀ hρ huniq
    simp only [Term.ClosedAt] at hc
    simp only [Term.rename, Term.varOccs]
    apply ih (i₀ := i₀ + 1) hc (by omega) (by simp [Term.liftRen, hρ])
    intro i hi hli
    cases i with
    | zero => simp [Term.liftRen] at hli
    | succ i' =>
      simp only [Term.liftRen, Nat.add_right_cancel_iff] at hli
      rw [huniq i' (by omega) hli]
  | app f a ihf iha =>
    intro n ρ k i₀ hc hi₀ hρ huniq
    simp only [Term.ClosedAt] at hc
    simp only [Term.rename, Term.varOccs]
    rw [ihf hc.1 hi₀ hρ huniq, iha hc.2 hi₀ hρ huniq]

theorem Term.varOccs_rename_liftRen_zero (b : Term) (ρ : Nat → Nat) :
    (b.rename (Term.liftRen ρ)).varOccs 0 = b.varOccs 0 := by
  suffices h : ∀ (d : Nat) (t : Term) (σ : Nat → Nat),
      (∀ i, i < d → σ i = i) → (∀ i, d ≤ i → d ≤ σ i) →
      ∀ k, k < d → (t.rename σ).varOccs k = t.varOccs k by
    exact h 1 b (Term.liftRen ρ)
      (fun i hi => by
        have hi0 : i = 0 := by omega
        subst hi0; rfl)
      (fun i hi => by cases i with | zero => omega | succ i' => simp [Term.liftRen])
      0 (by omega)
  intro d t
  induction t generalizing d with
  | var m =>
    intro σ hfix hge k hk
    simp only [Term.rename, Term.varOccs]
    by_cases hmd : m < d
    · rw [hfix m hmd]
    · have h1 : ¬ (m = k) := by omega
      have h2 : ¬ (σ m = k) := by have := hge m (Nat.le_of_not_lt hmd); omega
      simp [beq_false_of_ne h1, beq_false_of_ne h2]
  | lam b ih =>
    intro σ hfix hge k hk
    simp only [Term.rename, Term.varOccs]
    apply ih (d + 1) (Term.liftRen σ)
    · intro i hi; cases i with | zero => rfl | succ i' => simp [Term.liftRen, hfix i' (by omega)]
    · intro i hi; cases i with | zero => omega | succ i' =>
      simp only [Term.liftRen]; have := hge i' (by omega); omega
    · omega
  | app f a ihf iha =>
    intro σ hfix hge k hk
    simp only [Term.rename, Term.varOccs]
    rw [ihf d σ hfix hge k hk, iha d σ hfix hge k hk]

theorem HasAffineType.closedAt {Γ : List SimpleType} {t : Term} {A : SimpleType}
    (h : HasAffineType Γ t A) : t.ClosedAt Γ.length := by
  induction h with
  | var _ => simp [Term.ClosedAt]
  | lam _ ih => simpa [Term.ClosedAt] using ih
  | @app Γ₁ Γ₂ f a _ _ _ _ ihf iha =>
    simp only [Term.ClosedAt, List.length_append]
    refine ⟨Term.closedAt_mono ihf (Nat.le_add_right _ _), ?_⟩
    exact Term.closedAt_shift iha (by omega)
  | @struct Γ Δ t B ρ _ htype _ ih =>
    apply Term.closedAt_rename ih
    intro i hi
    have hget : Γ[i]? = some Γ[i] := List.getElem?_eq_getElem hi
    have hΔ := htype i Γ[i] hget
    exact (List.getElem?_eq_some_iff.mp hΔ).1

theorem HasAffineBoxType.closedAt {Γ : List EALType} {t : Term} {A : EALType}
    (h : HasAffineBoxType Γ t A) : t.ClosedAt Γ.length := by
  induction h with
  | var _ => simp [Term.ClosedAt]
  | lam _ ih => simpa [Term.ClosedAt] using ih
  | @app Γ₁ Γ₂ f a _ _ _ _ ihf iha =>
    simp only [Term.ClosedAt, List.length_append]
    refine ⟨Term.closedAt_mono ihf (Nat.le_add_right _ _), ?_⟩
    exact Term.closedAt_shift iha (by omega)
  | prom haff =>
    simpa [List.length_map] using haff.closedAt
  | @struct Γ Δ t B ρ _ htype _ ih =>
    apply Term.closedAt_rename ih
    intro i hi
    have hget : Γ[i]? = some Γ[i] := List.getElem?_eq_getElem hi
    have hΔ := htype i Γ[i] hget
    exact (List.getElem?_eq_some_iff.mp hΔ).1

theorem HasAffineType.varOccs_le_one {Γ : List SimpleType} {t : Term} {A : SimpleType}
    (h : HasAffineType Γ t A) : ∀ k, t.varOccs k ≤ 1 := by
  induction h with
  | var _ => intro k; simp only [Term.varOccs]; split <;> omega
  | lam _ ih => intro k; exact ih (k + 1)
  | @app Γ₁ Γ₂ f a _ _ hf ha ihf iha =>
    intro k
    simp only [Term.varOccs, Term.varOccs_shift]
    by_cases hk : k < Γ₁.length
    · simp only [Nat.not_lt_zero, ↓reduceIte, Nat.zero_add, hk, Nat.add_zero]
      exact ihf k
    · have hzero : f.varOccs k = 0 := Term.varOccs_eq_zero_of_closedAt hf.closedAt k (Nat.le_of_not_lt hk)
      simp only [Nat.not_lt_zero, ↓reduceIte, Nat.zero_add, hk, hzero, Nat.zero_add]
      exact iha (k - Γ₁.length)
  | @struct Γ Δ t B ρ ht _ hinj ih =>
    intro k
    by_cases hex : ∃ i, i < Γ.length ∧ ρ i = k
    · rcases hex with ⟨i₀, hi₀, hρ⟩
      rw [Term.varOccs_rename_eq_of_unique_preimage ht.closedAt hi₀ hρ
        (fun i hi hEq => hinj i i₀ hi hi₀ (hEq.trans hρ.symm))]
      exact ih i₀
    · have hno : ∀ i, i < Γ.length → ρ i ≠ k := fun i hi hEq => hex ⟨i, hi, hEq⟩
      rw [Term.varOccs_rename_eq_zero_of_no_preimage ht.closedAt hno]
      exact Nat.zero_le 1

theorem HasAffineBoxType.varOccs_le_one_of_not_bang {Γ : List EALType} {t : Term} {A : EALType}
    (h : HasAffineBoxType Γ t A) :
    ∀ k, (∀ X, Γ[k]? ≠ some (EALType.bang X)) → t.varOccs k ≤ 1 := by
  induction h with
  | var _ => intro k _; simp only [Term.varOccs]; split <;> omega
  | lam _ ih =>
    intro k hnb
    exact ih (k + 1) (fun X h => hnb X (by simpa using h))
  | @app Γ₁ Γ₂ f a _ _ hf ha ihf iha =>
    intro k hnb
    simp only [Term.varOccs, Term.varOccs_shift]
    by_cases hk : k < Γ₁.length
    · simp only [Nat.not_lt_zero, ↓reduceIte, Nat.zero_add, hk, Nat.add_zero]
      exact ihf k (fun X h => hnb X (by rw [List.getElem?_append_left hk]; exact h))
    · have hzero : f.varOccs k = 0 := Term.varOccs_eq_zero_of_closedAt hf.closedAt k (Nat.le_of_not_lt hk)
      simp only [Nat.not_lt_zero, ↓reduceIte, Nat.zero_add, hk, hzero, Nat.zero_add]
      exact iha (k - Γ₁.length) (fun X h => hnb X (by
        rw [List.getElem?_append_right (Nat.le_of_not_lt hk)]; exact h))
  | @prom Γ t B haff =>
    intro k _
    exact haff.varOccs_le_one k
  | @struct Γ Δ t B ρ ht htype hcontr ih =>
    intro k hnb
    by_cases hex : ∃ i, i < Γ.length ∧ ρ i = k
    · rcases hex with ⟨i₀, hi₀, hρ⟩
      have hnb_i₀ : ∀ X, Γ[i₀]? ≠ some (EALType.bang X) := fun X h => by
        have hΔ := htype i₀ (.bang X) h
        rw [hρ] at hΔ
        exact hnb X hΔ
      have huniq : ∀ i, i < Γ.length → ρ i = k → i = i₀ := by
        intro i hi hEq
        by_contra hne
        obtain ⟨X, hX⟩ := hcontr i₀ i hi₀ hi (hρ.trans hEq.symm) (Ne.symm hne)
        exact hnb_i₀ X hX
      rw [Term.varOccs_rename_eq_of_unique_preimage ht.closedAt hi₀ hρ huniq]
      exact ih i₀ hnb_i₀
    · have hno : ∀ i, i < Γ.length → ρ i ≠ k := fun i hi hEq => hex ⟨i, hi, hEq⟩
      rw [Term.varOccs_rename_eq_zero_of_no_preimage ht.closedAt hno]
      exact Nat.zero_le 1

namespace EAL1

open Net

theorem addOcc_length (n : Nat) (p : Endpoint) (occs : List (List Endpoint)) :
    (addOcc n p occs).length = occs.length := by
  have h := buildTerm_occs_length { nodes := [] } p (.var n) occs
  simpa [buildTerm] using h

theorem addOcc_getElem_length {n : Nat} {p : Endpoint} {occs : List (List Endpoint)}
    {k : Nat} (hk : k < occs.length) :
    ((addOcc n p occs)[k]'(by rw [addOcc_length]; exact hk)).length =
      occs[k].length + if n == k then 1 else 0 := by
  induction occs generalizing n k with
  | nil => simp at hk
  | cons xs rest ih =>
    cases n with
    | zero =>
      cases k with
      | zero => simp [addOcc]
      | succ k' => simp [addOcc]
    | succ n' =>
      cases k with
      | zero => simp [addOcc]
      | succ k' =>
        simp only [addOcc, List.getElem_cons_succ]
        have hih := ih (n := n') (k := k') (by simp at hk; omega)
        simpa using hih

theorem addOcc_getElem?_mem {n : Nat} {p : Endpoint} {occs : List (List Endpoint)}
    {k : Nat} {xs : List Endpoint} {e : Endpoint}
    (hget : (addOcc n p occs)[k]? = some xs) (he : e ∈ xs) :
    (n = k ∧ e = p) ∨ ∃ ys, occs[k]? = some ys ∧ e ∈ ys := by
  induction occs generalizing n k xs with
  | nil => cases n <;> simp [addOcc] at hget
  | cons x0 rest ih =>
    cases n with
    | zero =>
      cases k with
      | zero =>
        simp only [addOcc, List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        rcases List.mem_cons.mp he with rfl | h
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨x0, rfl, h⟩
      | succ k' =>
        simp only [addOcc, List.getElem?_cons_succ] at hget
        exact Or.inr ⟨xs, hget, he⟩
    | succ n' =>
      cases k with
      | zero =>
        simp only [addOcc, List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget; exact Or.inr ⟨x0, rfl, he⟩
      | succ k' =>
        simp only [addOcc, List.getElem?_cons_succ] at hget
        rcases ih hget he with ⟨rfl, rfl⟩ | ⟨ys, hy, hmem⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨ys, hy, hmem⟩

theorem addOcc_getElem?_length (n : Nat) (p : Endpoint) (occs : List (List Endpoint)) (k : Nat) :
    (addOcc n p occs)[k]?.map List.length =
      occs[k]?.map (fun xs => xs.length + if n == k then 1 else 0) := by
  induction occs generalizing n k with
  | nil => cases n <;> simp [addOcc]
  | cons xs rest ih =>
    cases n with
    | zero =>
      cases k with
      | zero => simp [addOcc]
      | succ k' => simp [addOcc]
    | succ n' =>
      cases k with
      | zero => simp [addOcc]
      | succ k' => simpa [addOcc] using ih n' k'

theorem buildTerm_occs_getElem?_length (g : Net) (parent : Endpoint) (t : Term)
    (occs : List (List Endpoint)) (k : Nat) :
    (buildTerm g parent t occs).2[k]?.map List.length =
      occs[k]?.map (fun xs => xs.length + t.varOccs k) := by
  induction t generalizing g parent occs k with
  | var n =>
    simp only [buildTerm, Term.varOccs]
    exact addOcc_getElem?_length n parent occs k
  | lam b ih =>
    simp only [buildTerm, Term.varOccs]
    set g2 := ((g.alloc .lam).1).wire parent ⟨(g.alloc .lam).2, .prin⟩
    have hlen := buildTerm_occs_length g2 ⟨(g.alloc .lam).2, .aux2⟩ b ([] :: occs)
    have hih := ih g2 ⟨(g.alloc .lam).2, .aux2⟩ ([] :: occs) (k + 1)
    cases hbt : buildTerm g2 ⟨(g.alloc .lam).2, .aux2⟩ b ([] :: occs) with
    | mk g3 occs1 =>
      rw [hbt] at hlen hih
      cases occs1 with
      | nil => simp at hlen
      | cons v rest => simpa using hih
  | app f a ihf iha =>
    simp only [buildTerm, Term.varOccs]
    set g2 := ((g.alloc .app).1).wire parent ⟨(g.alloc .app).2, .aux1⟩
    have hf := ihf g2 ⟨(g.alloc .app).2, .prin⟩ occs k
    cases hbf : buildTerm g2 ⟨(g.alloc .app).2, .prin⟩ f occs with
    | mk g3 occs1 =>
      rw [hbf] at hf
      have ha := iha g3 ⟨(g.alloc .app).2, .aux2⟩ occs1 k
      dsimp only at hf ha ⊢
      rw [ha]
      cases h1 : occs1[k]? <;> cases h0 : occs[k]?
      · rfl
      · simp [h1, h0] at hf
      · simp [h1, h0] at hf
      · simp [h1, h0] at hf ⊢; omega

theorem buildTerm_lam_varOccs_length (g : Net) (parent : Endpoint) (b : Term)
    (occs : List (List Endpoint)) :
    let g2 := ((g.alloc .lam).1).wire parent ⟨(g.alloc .lam).2, .prin⟩
    ∀ g3 v rest, buildTerm g2 ⟨(g.alloc .lam).2, .aux2⟩ b ([] :: occs) = (g3, v :: rest) →
      v.length = b.varOccs 0 := by
  intro g2 g3 v rest hbt
  have h := buildTerm_occs_getElem?_length g2 ⟨(g.alloc .lam).2, .aux2⟩ b ([] :: occs) 0
  rw [hbt] at h
  simpa using h

/-! ## Section 2: `NetExtends`, `PartialPolNet`, and `termToNet_pol` -/

/-- `g₂` extends `g₁` by allocating fresh nodes `≥ g₁.nodes.length` and wiring only
endpoints in `U` (leaving every already-wired edge of `g₁` unchanged). -/
structure NetExtends (g₁ g₂ : Net) (U : Endpoint → Prop) : Prop where
  len_le : g₁.nodes.length ≤ g₂.nodes.length
  kind_old : ∀ i, i < g₁.nodes.length → g₂.kindOf i = g₁.kindOf i
  get_old : ∀ e, g₁.Active e → ¬ U e → g₂.get e = g₁.get e

theorem NetExtends.refl (g : Net) (U : Endpoint → Prop) : NetExtends g g U where
  len_le := Nat.le_refl _
  kind_old _ _ := rfl
  get_old _ _ _ := rfl

theorem NetExtends.trans {g₁ g₂ g₃ : Net} {U₁ U₂ : Endpoint → Prop}
    (h₁ : NetExtends g₁ g₂ U₁) (h₂ : NetExtends g₂ g₃ U₂)
    (hsub : ∀ e, g₁.Active e → U₂ e → U₁ e) :
    NetExtends g₁ g₃ U₁ where
  len_le := Nat.le_trans h₁.len_le h₂.len_le
  kind_old i hi := (h₂.kind_old i (Nat.lt_of_lt_of_le hi h₁.len_le)).trans (h₁.kind_old i hi)
  get_old e he hnu := by
    have he₂ : g₂.Active e := ⟨Nat.lt_of_lt_of_le he.1 h₁.len_le, by rw [h₁.kind_old e.node he.1]; exact he.2⟩
    have hnu₂ : ¬ U₂ e := fun hu => hnu (hsub e he hu)
    exact (h₂.get_old e he₂ hnu₂).trans (h₁.get_old e he hnu)

theorem NetExtends.alloc (g : Net) (k : NodeKind) (U : Endpoint → Prop) :
    NetExtends g (g.alloc k).1 U where
  len_le := by rw [alloc_length]; exact Nat.le_succ _
  kind_old i hi := kindOf_alloc_old g k hi
  get_old e he _ := get_alloc_old g k he.1

theorem NetExtends.wire (g : Net) {e₁ e₂ : Endpoint} {U : Endpoint → Prop}
    (hu₁ : U e₁) (hu₂ : U e₂) :
    NetExtends g (g.wire e₁ e₂) U where
  len_le := by rw [wire_length]
  kind_old i _ := kindOf_wire g e₁ e₂ i
  get_old e _ hnu := get_wire_ne g (fun h => hnu (h ▸ hu₁)) (fun h => hnu (h ▸ hu₂))

theorem wireFanTree_extends (g : Net) (src : Endpoint) (ps : List Endpoint) :
    NetExtends g (wireFanTree g src ps) (fun e => e = src ∨ e ∈ ps) := by
  induction ps generalizing g src with
  | nil =>
    simp only [wireFanTree]
    have h1 := NetExtends.alloc g .era (fun e => e = src ∨ e ∈ ([] : List Endpoint))
    have h2 := NetExtends.wire (g.alloc .era).1 (U := fun e => e = src ∨ e = ⟨g.nodes.length, .prin⟩)
      (Or.inl rfl) (Or.inr rfl)
    exact h1.trans h2 (fun e he hu => by
      rcases hu with rfl | heq
      · exact Or.inl rfl
      · exact absurd (congrArg Endpoint.node heq) (Nat.ne_of_lt he.1))
  | cons p rest ih =>
    cases rest with
    | nil =>
      simp only [wireFanTree]
      exact NetExtends.wire g (Or.inl rfl) (Or.inr (by simp))
    | cons p2 rest' =>
      simp only [wireFanTree]
      set f := g.nodes.length
      have h1 := NetExtends.alloc g .fan (fun e => e = src ∨ e ∈ p :: p2 :: rest')
      have h2 := NetExtends.wire (g.alloc .fan).1 (U := fun e => e = src ∨ e = ⟨f, .prin⟩)
        (Or.inl rfl) (Or.inr rfl)
      have h3 := NetExtends.wire ((g.alloc .fan).1.wire src ⟨f, .prin⟩)
        (U := fun e => e = ⟨f, .aux1⟩ ∨ e = p) (Or.inl rfl) (Or.inr rfl)
      have h4 := ih (((g.alloc .fan).1.wire src ⟨f, .prin⟩).wire ⟨f, .aux1⟩ p) ⟨f, .aux2⟩
      have h12 := h1.trans h2 (fun e he hu => by
        rcases hu with rfl | heq; exact Or.inl rfl
        exact absurd (congrArg Endpoint.node heq) (Nat.ne_of_lt he.1))
      have h123 := h12.trans h3 (fun e he hu => by
        rcases hu with heq | rfl
        · exact absurd (congrArg Endpoint.node heq) (Nat.ne_of_lt he.1)
        · exact Or.inr (by simp))
      exact h123.trans h4 (fun e he hu => by
        rcases hu with heq | hm
        · exact absurd (congrArg Endpoint.node heq) (Nat.ne_of_lt he.1)
        · exact Or.inr (by simp [hm]))

theorem buildTerm_extends_and_mem (g : Net) (parent : Endpoint) (t : Term)
    (occs : List (List Endpoint)) :
    NetExtends g (buildTerm g parent t occs).1 (fun e => e = parent ∨ e ∈ occs.flatten) ∧
    (∀ e ∈ (buildTerm g parent t occs).2.flatten,
      e = parent ∨ e ∈ occs.flatten ∨ g.nodes.length ≤ e.node) := by
  induction t generalizing g parent occs with
  | var n =>
    simp only [buildTerm]
    refine ⟨NetExtends.refl _ _, fun e he => ?_⟩
    by_cases hn : n < occs.length
    · rw [mem_flatten_addOcc hn] at he
      rcases he with rfl | he
      · exact Or.inl rfl
      · exact Or.inr (Or.inl he)
    · have hadd : addOcc n parent occs = occs := by
        clear he
        induction occs generalizing n with
        | nil => cases n <;> rfl
        | cons xs rest ih =>
          cases n with
          | zero => simp at hn
          | succ n' => simp only [addOcc]; rw [ih (n := n') (by simp only [List.length_cons] at hn; omega)]
      rw [hadd] at he; exact Or.inr (Or.inl he)
  | lam b ih =>
    simp only [buildTerm]
    set l := g.nodes.length
    have h01 := NetExtends.alloc g .lam (fun e => e = parent ∨ e ∈ occs.flatten)
    have h12 := NetExtends.wire (g.alloc .lam).1 (U := fun e => e = parent ∨ e = ⟨l, .prin⟩)
      (Or.inl rfl) (Or.inr rfl)
    have h02 := h01.trans h12 (fun e he hu => by
      rcases hu with rfl | heq; exact Or.inl rfl
      exact absurd (congrArg Endpoint.node heq) (Nat.ne_of_lt he.1))
    have hrec := ih ((g.alloc .lam).1.wire parent ⟨l, .prin⟩) ⟨l, .aux2⟩ ([] :: occs)
    simp only [alloc_snd]
    cases hbt : buildTerm ((g.alloc .lam).1.wire parent ⟨l, .prin⟩) ⟨l, .aux2⟩ b ([] :: occs) with
    | mk g3 occs1 =>
      rw [hbt] at hrec
      rcases hrec with ⟨h23, hmem3⟩
      have h03 : NetExtends g g3 (fun e => e = parent ∨ e ∈ occs.flatten) :=
        h02.trans h23 (fun e he hu => by
          simp only [List.flatten_cons, List.nil_append] at hu
          rcases hu with heq | hm
          · exact absurd (congrArg Endpoint.node heq) (Nat.ne_of_lt he.1)
          · exact Or.inr hm)
      cases occs1 with
      | nil => exact ⟨h03, fun _ h => by cases h⟩
      | cons varOccs occs2 =>
        have h34 := wireFanTree_extends g3 ⟨l, .aux1⟩ varOccs
        have hmem_var : ∀ e ∈ varOccs, e ∈ occs.flatten ∨ g.nodes.length ≤ e.node := fun e he => by
          rcases hmem3 e (by simp [he]) with heq | hm | hge
          · right; rw [congrArg Endpoint.node heq]
          · simp only [List.flatten_cons, List.nil_append] at hm; exact Or.inl hm
          · right; simp only [wire_length, alloc_length] at hge; omega
        refine ⟨h03.trans h34 (fun e he hu => ?_), fun e he => ?_⟩
        · rcases hu with heq | hm
          · exact absurd (congrArg Endpoint.node heq) (Nat.ne_of_lt he.1)
          · rcases hmem_var e hm with hmo | hge
            · exact Or.inr hmo
            · exact absurd he.1 (Nat.not_lt.mpr hge)
        · rcases hmem3 e (by simp [he]) with heq | hm | hge
          · right; right; rw [congrArg Endpoint.node heq]
          · simp only [List.flatten_cons, List.nil_append] at hm; exact Or.inr (Or.inl hm)
          · right; right; simp only [wire_length, alloc_length] at hge; omega
  | app f a ihf iha =>
    simp only [buildTerm]
    set ap := g.nodes.length
    have h01 := NetExtends.alloc g .app (fun e => e = parent ∨ e ∈ occs.flatten)
    have h12 := NetExtends.wire (g.alloc .app).1 (U := fun e => e = parent ∨ e = ⟨ap, .aux1⟩)
      (Or.inl rfl) (Or.inr rfl)
    have h02 := h01.trans h12 (fun e he hu => by
      rcases hu with rfl | heq; exact Or.inl rfl
      exact absurd (congrArg Endpoint.node heq) (Nat.ne_of_lt he.1))
    have hrf := ihf ((g.alloc .app).1.wire parent ⟨ap, .aux1⟩) ⟨ap, .prin⟩ occs
    simp only [alloc_snd]
    cases hbf : buildTerm ((g.alloc .app).1.wire parent ⟨ap, .aux1⟩) ⟨ap, .prin⟩ f occs with
    | mk g3 occs1 =>
      rw [hbf] at hrf
      rcases hrf with ⟨h23, hmem3⟩
      have h03 : NetExtends g g3 (fun e => e = parent ∨ e ∈ occs.flatten) :=
        h02.trans h23 (fun e he hu => by
          rcases hu with heq | hm
          · exact absurd (congrArg Endpoint.node heq) (Nat.ne_of_lt he.1)
          · exact Or.inr hm)
      have hra := iha g3 ⟨ap, .aux2⟩ occs1
      rcases hra with ⟨h34, hmem4⟩
      have hmem3' : ∀ e ∈ occs1.flatten, e ∈ occs.flatten ∨ g.nodes.length ≤ e.node := fun e he => by
        rcases hmem3 e he with heq | hm | hge
        · right; rw [congrArg Endpoint.node heq]
        · exact Or.inl hm
        · right; simp only [wire_length, alloc_length] at hge; omega
      refine ⟨h03.trans h34 (fun e he hu => ?_), fun e he => ?_⟩
      · rcases hu with heq | hm
        · exact absurd (congrArg Endpoint.node heq) (Nat.ne_of_lt he.1)
        · rcases hmem3' e hm with hmo | hge
          · exact Or.inr hmo
          · exact absurd he.1 (Nat.not_lt.mpr hge)
      · rcases hmem4 e he with heq | hm | hge
        · right; right; rw [congrArg Endpoint.node heq]
        · rcases hmem3' e hm with hmo | hge
          · exact Or.inr (Or.inl hmo)
          · exact Or.inr (Or.inr hge)
        · right; right; exact Nat.le_trans h03.len_le hge

theorem buildTerm_occs_ne_fan (g : Net) (parent : Endpoint) (t : Term)
    (occs : List (List Endpoint))
    (hp : parent.node < g.nodes.length ∧ g.kindOf parent.node ≠ .fan ∧
      (g.kindOf parent.node = .lam → parent.port ≠ .aux1))
    (ho : ∀ e ∈ occs.flatten, e.node < g.nodes.length ∧ g.kindOf e.node ≠ .fan ∧
      (g.kindOf e.node = .lam → e.port ≠ .aux1)) :
    ∀ e ∈ (buildTerm g parent t occs).2.flatten,
      e.node < (buildTerm g parent t occs).1.nodes.length ∧
      (buildTerm g parent t occs).1.kindOf e.node ≠ .fan ∧
      ((buildTerm g parent t occs).1.kindOf e.node = .lam → e.port ≠ .aux1) := by
  induction t generalizing g parent occs with
  | var n =>
    intro e he
    simp only [buildTerm] at he ⊢
    by_cases hn : n < occs.length
    · rw [mem_flatten_addOcc hn] at he
      rcases he with rfl | he
      · exact hp
      · exact ho e he
    · have hadd : addOcc n parent occs = occs := by
        clear he ho
        induction occs generalizing n with
        | nil => cases n <;> rfl
        | cons xs rest ih =>
          cases n with
          | zero => simp at hn
          | succ n' => simp only [addOcc]; rw [ih (n := n') (by simp only [List.length_cons] at hn; omega)]
      rw [hadd] at he; exact ho e he
  | lam b ih =>
    intro e he
    simp only [buildTerm] at he ⊢
    set l := g.nodes.length
    have hrec := ih ((g.alloc .lam).1.wire parent ⟨l, .prin⟩) ⟨l, .aux2⟩ ([] :: occs)
      ⟨by simp [l, wire_length, alloc_length], by simp [l, kindOf_alloc_new], fun _ h => by cases h⟩
      (fun x hx => by
        simp only [List.flatten_cons, List.nil_append] at hx
        have ⟨hlt, hnf, hnl⟩ := ho x hx
        exact ⟨by simp [wire_length, alloc_length]; exact Nat.lt_succ_of_lt hlt,
          by rw [kindOf_wire, kindOf_alloc_old g .lam hlt]; exact hnf,
          fun hk => hnl (by rw [kindOf_wire, kindOf_alloc_old g .lam hlt] at hk; exact hk)⟩)
    simp only [alloc_snd] at he ⊢
    cases hbt : buildTerm ((g.alloc .lam).1.wire parent ⟨l, .prin⟩) ⟨l, .aux2⟩ b ([] :: occs) with
    | mk g3 occs1 =>
      rw [hbt] at hrec he
      cases occs1 with
      | nil => simp at he
      | cons varOccs occs2 =>
        have ⟨hlt3, hnf3, hnl3⟩ := hrec e (by simp [he])
        have hext := wireFanTree_extends g3 ⟨l, .aux1⟩ varOccs
        exact ⟨Nat.lt_of_lt_of_le hlt3 hext.len_le, by rw [hext.kind_old e.node hlt3]; exact hnf3,
          fun hk => hnl3 (by rw [hext.kind_old e.node hlt3] at hk; exact hk)⟩
  | app f a ihf iha =>
    intro e he
    simp only [buildTerm] at he ⊢
    set ap := g.nodes.length
    have hrf := ihf ((g.alloc .app).1.wire parent ⟨ap, .aux1⟩) ⟨ap, .prin⟩ occs
      ⟨by simp [ap, wire_length, alloc_length], by simp [ap, kindOf_alloc_new], fun h => by simp [ap, kindOf_alloc_new] at h⟩
      (fun x hx => by
        have ⟨hlt, hnf, hnl⟩ := ho x hx
        exact ⟨by simp [wire_length, alloc_length]; exact Nat.lt_succ_of_lt hlt,
          by rw [kindOf_wire, kindOf_alloc_old g .app hlt]; exact hnf,
          fun hk => hnl (by rw [kindOf_wire, kindOf_alloc_old g .app hlt] at hk; exact hk)⟩)
    have hext23 := (buildTerm_extends_and_mem ((g.alloc .app).1.wire parent ⟨ap, .aux1⟩) ⟨ap, .prin⟩ f occs).1
    simp only [alloc_snd] at he ⊢
    cases hbf : buildTerm ((g.alloc .app).1.wire parent ⟨ap, .aux1⟩) ⟨ap, .prin⟩ f occs with
    | mk g3 occs1 =>
      rw [hbf] at hrf hext23 he
      have hap_lt3 : ap < g3.nodes.length := by
        have := hext23.len_le; simp only [wire_length, alloc_length] at this; omega
      have hap_k3 : g3.kindOf ap = .app := by
        rw [hext23.kind_old ap (by simp [ap, wire_length, alloc_length]), kindOf_wire, kindOf_alloc_new]
      exact iha g3 ⟨ap, .aux2⟩ occs1 ⟨hap_lt3, by rw [hap_k3]; decide, fun h => by rw [hap_k3] at h; cases h⟩ hrf e he

/-- Partial polarity invariant on wired active edges outside `U`. -/
def PartialPolNet (g : Net) (d : NodeId → Bool) (U : Endpoint → Prop) : Prop :=
  ∀ e, g.Active e → ¬ U e → epPol g d (g.get e) = !(epPol g d e)

theorem PartialPolNet.toPolNet {g : Net} {d : NodeId → Bool}
    (h : PartialPolNet g d (fun _ => False)) : PolNet g d :=
  fun e he => h e he id

theorem PartialPolNet.congr {g : Net} {d : NodeId → Bool} {U₁ U₂ : Endpoint → Prop}
    (h : PartialPolNet g d U₁) (heq : ∀ e, U₁ e ↔ U₂ e) : PartialPolNet g d U₂ :=
  fun e he hnu => h e he (fun hu => hnu ((heq e).mp hu))

theorem PartialPolNet.alloc {g : Net} {d : NodeId → Bool} {U : Endpoint → Prop}
    (hWF : g.PartialWF U) (hp : PartialPolNet g d U) {k : NodeKind} :
    PartialPolNet (g.alloc k).1 d
      (fun e => U e ∨ (e.node = g.nodes.length ∧ k.hasPort e.port = true)) := by
  intro e he hnu
  have hlt : e.node < g.nodes.length := by
    have h1 := he.1; rw [alloc_length] at h1
    by_contra hge
    have heq : e.node = g.nodes.length := by dsimp [NodeId] at h1 hge ⊢; omega
    have hport := he.2; rw [heq, kindOf_alloc_new] at hport
    exact hnu (Or.inr ⟨heq, hport⟩)
  have he_old : g.Active e := ⟨hlt, by rw [← kindOf_alloc_old g k hlt]; exact he.2⟩
  have hnu_old : ¬ U e := fun hu => hnu (Or.inl hu)
  have ht := (hWF.wired_target_active e he_old hnu_old).1
  rw [get_alloc_old g k hlt]
  rw [epPol_eq_of_kind_dir (kindOf_alloc_old g k ht.1) (fun _ => rfl),
      epPol_eq_of_kind_dir (kindOf_alloc_old g k hlt) (fun _ => rfl)]
  exact hp e he_old hnu_old

theorem PartialPolNet.wire {g : Net} {d : NodeId → Bool} {U : Endpoint → Prop}
    (hWF : g.PartialWF U) (hp : PartialPolNet g d U)
    {e₁ e₂ : Endpoint} (hu₁ : U e₁) (hu₂ : U e₂) (hne : e₁ ≠ e₂)
    (hopp : epPol g d e₂ = !(epPol g d e₁)) :
    PartialPolNet (g.wire e₁ e₂) d (fun e => U e ∧ e ≠ e₁ ∧ e ≠ e₂) := by
  intro e he hnu
  rw [active_wire] at he
  rw [epPol_eq_of_kind_dir (kindOf_wire g e₁ e₂ _) (fun _ => rfl),
      epPol_eq_of_kind_dir (kindOf_wire g e₁ e₂ _) (fun _ => rfl)]
  by_cases h1 : e = e₁
  · subst h1
    rw [get_wire_left g (hWF.unwired_active e hu₁).1 hne]
    exact hopp
  · by_cases h2 : e = e₂
    · subst h2
      rw [get_wire_right g (hWF.unwired_active e hu₂).1]
      rw [hopp, Bool.not_not]
    · have hnu' : ¬ U e := fun hu => hnu ⟨hu, h1, h2⟩
      rw [get_wire_ne g (Ne.symm h1) (Ne.symm h2)]
      exact hp e he hnu'

theorem PartialPolNet.wireFanTree {g : Net} {U : Endpoint → Prop}
    (hWF : g.PartialWF U) (hp : PartialPolNet g (fun _ => true) U)
    {src : Endpoint} {ps : List Endpoint}
    (hsrc : U src) (hps : ∀ p ∈ ps, U p)
    (hsrc_not_mem : src ∉ ps) (hnd : ps.Nodup)
    (hsrc_pol : epPol g (fun _ => true) src = true)
    (hps_pol : ∀ p ∈ ps, epPol g (fun _ => true) p = false) :
    PartialPolNet (Net.wireFanTree g src ps) (fun _ => true)
      (fun e => U e ∧ e ≠ src ∧ e ∉ ps) := by
  induction ps generalizing g U src with
  | nil =>
    simp only [Net.wireFanTree]
    have ha_wf := hWF.alloc (k := .era) (by decide)
    have ha_pol := hp.alloc hWF (k := .era)
    have hne : src ≠ ⟨g.nodes.length, .prin⟩ := fun heq =>
      Nat.ne_of_lt (hWF.unwired_active src hsrc).1 (congrArg Endpoint.node heq)
    have hsrc_pol' : epPol (g.alloc .era).1 (fun _ => true) src = true := by
      rw [epPol_eq_of_kind_dir (kindOf_alloc_old g .era (hWF.unwired_active src hsrc).1) (fun _ => rfl)]
      exact hsrc_pol
    have hera_pol : epPol (g.alloc .era).1 (fun _ => true) ⟨g.nodes.length, .prin⟩ = false := by
      simp [epPol, kindOf_alloc_new]
    have hw := ha_pol.wire ha_wf (Or.inl hsrc) (Or.inr ⟨rfl, rfl⟩) hne (by simp [hsrc_pol', hera_pol])
    refine hw.congr fun e => ?_
    constructor
    · rintro ⟨hu | ⟨hn, hpt⟩, h1, h2⟩
      · exact ⟨hu, h1, List.not_mem_nil⟩
      · cases e with | mk n pt =>
        simp only at hn; subst hn
        cases pt with
        | prin => exact absurd rfl h2
        | aux1 => simp [NodeKind.hasPort] at hpt
        | aux2 => simp [NodeKind.hasPort] at hpt
    · rintro ⟨hu, h1, _⟩
      exact ⟨Or.inl hu, h1, fun heq => Nat.ne_of_lt (hWF.unwired_active e hu).1 (congrArg Endpoint.node heq)⟩
  | cons p rest ih =>
    cases rest with
    | nil =>
      simp only [Net.wireFanTree]
      have hpU : U p := hps p (by simp)
      have hne : src ≠ p := fun heq => hsrc_not_mem (heq ▸ by simp)
      have hw := hp.wire hWF hsrc hpU hne (by rw [hsrc_pol, hps_pol p (by simp)]; rfl)
      refine hw.congr fun e => by simp
    | cons p2 rest' =>
      simp only [Net.wireFanTree]
      set f := g.nodes.length
      have hpU : U p := hps p (by simp)
      have hnd_cons := List.nodup_cons.mp hnd
      have ha_wf := hWF.alloc (k := .fan) (by decide)
      have ha_pol := hp.alloc hWF (k := .fan)
      have hne_sf : src ≠ ⟨f, .prin⟩ := fun heq =>
        Nat.ne_of_lt (hWF.unwired_active src hsrc).1 (congrArg Endpoint.node heq)
      have hsrc_pol' : epPol (g.alloc .fan).1 (fun _ => true) src = true := by
        rw [epPol_eq_of_kind_dir (kindOf_alloc_old g .fan (hWF.unwired_active src hsrc).1) (fun _ => rfl)]
        exact hsrc_pol
      have hfp_pol : epPol (g.alloc .fan).1 (fun _ => true) ⟨f, .prin⟩ = false := by
        simp [epPol, f, kindOf_alloc_new]
      have hw1_wf := ha_wf.wire (Or.inl hsrc) (Or.inr ⟨rfl, rfl⟩) hne_sf
      have hw1_pol := ha_pol.wire ha_wf (Or.inl hsrc) (Or.inr ⟨rfl, rfl⟩) hne_sf
        (by rw [hsrc_pol', hfp_pol]; rfl)
      have hne_fp : ⟨f, .aux1⟩ ≠ p := fun heq =>
        Nat.ne_of_lt (hWF.unwired_active p hpU).1 (congrArg Endpoint.node heq).symm
      have hf1U : (U ⟨f, .aux1⟩ ∨ (f = f ∧ NodeKind.fan.hasPort .aux1 = true)) ∧
          (⟨f, .aux1⟩ : Endpoint) ≠ src ∧ (⟨f, .aux1⟩ : Endpoint) ≠ ⟨f, .prin⟩ :=
        ⟨Or.inr ⟨rfl, rfl⟩,
         fun heq => Nat.ne_of_lt (hWF.unwired_active src hsrc).1 (congrArg Endpoint.node heq).symm,
         by intro h; cases h⟩
      have hpU' : (U p ∨ (p.node = f ∧ NodeKind.fan.hasPort p.port = true)) ∧
          p ≠ src ∧ p ≠ ⟨f, .prin⟩ :=
        ⟨Or.inl hpU,
         fun heq => hsrc_not_mem (heq ▸ by simp),
         fun heq => Nat.ne_of_lt (hWF.unwired_active p hpU).1 (congrArg Endpoint.node heq)⟩
      have hf1_pol : epPol ((g.alloc .fan).1.wire src ⟨f, .prin⟩) (fun _ => true) ⟨f, .aux1⟩ = true := by
        simp [epPol, f, kindOf_alloc_new]
      have hp_pol' : epPol ((g.alloc .fan).1.wire src ⟨f, .prin⟩) (fun _ => true) p = false := by
        have hk' : ((g.alloc .fan).1.wire src ⟨f, .prin⟩).kindOf p.node = g.kindOf p.node := by
          rw [kindOf_wire, kindOf_alloc_old g .fan (hWF.unwired_active p hpU).1]
        exact (epPol_eq_of_kind_dir hk' (fun _ => rfl)).trans (hps_pol p (by simp))
      have hw2_wf := hw1_wf.wire hf1U hpU' hne_fp
      have hw2_pol := hw1_pol.wire hw1_wf hf1U hpU' hne_fp (by rw [hf1_pol, hp_pol']; rfl)
      have hih := ih hw2_wf hw2_pol (src := ⟨f, .aux2⟩)
        (by
          refine ⟨⟨Or.inr ⟨rfl, rfl⟩, ?_, (by intro h; cases h)⟩, ⟨(by intro h; cases h), ?_⟩⟩
          · intro heq; exact Nat.ne_of_lt (hWF.unwired_active src hsrc).1 (congrArg Endpoint.node heq).symm
          · intro heq; exact Nat.ne_of_lt (hWF.unwired_active p hpU).1 (congrArg Endpoint.node heq).symm)
        (fun q hq => by
          have hqU := hps q (by simp [hq])
          have hqlt := (hWF.unwired_active q hqU).1
          refine ⟨⟨Or.inl hqU, fun heq => hsrc_not_mem (heq ▸ by simp [hq]),
            fun heq => Nat.ne_of_lt hqlt (congrArg Endpoint.node heq)⟩,
            fun heq => Nat.ne_of_lt hqlt (congrArg Endpoint.node heq),
            fun heq => hnd_cons.1 (heq ▸ hq)⟩)
        (fun hm => Nat.ne_of_lt (hWF.unwired_active ⟨f, .aux2⟩ (hps _ (by simp [hm]))).1 rfl)
        hnd_cons.2
        (by simp [epPol, f, kindOf_alloc_new])
        (fun q hq => by
          have hqU := hps q (by simp [hq])
          have hk' : (((g.alloc .fan).1.wire src ⟨f, .prin⟩).wire ⟨f, .aux1⟩ p).kindOf q.node = g.kindOf q.node := by
            rw [kindOf_wire, kindOf_wire, kindOf_alloc_old g .fan (hWF.unwired_active q hqU).1]
          exact (epPol_eq_of_kind_dir hk' (fun _ => rfl)).trans (hps_pol q (by simp [hq])))
      refine hih.congr fun e => ?_
      constructor
      · rintro ⟨⟨⟨hu | ⟨hn, _⟩, hne_src, hne_fp⟩, hne_fa1, hne_p⟩, hne_fa2, hnot_rest⟩
        · exact ⟨hu, hne_src, by simp [hne_p, hnot_rest]⟩
        · cases e with | mk n pt =>
          simp only at hn; subst hn
          cases pt with
          | prin => exact absurd rfl hne_fp
          | aux1 => exact absurd rfl hne_fa1
          | aux2 => exact absurd rfl hne_fa2
      · rintro ⟨hu, hne_src, hnot_mem⟩
        have hlt := (hWF.unwired_active e hu).1
        refine ⟨⟨⟨Or.inl hu, hne_src, fun heq => Nat.ne_of_lt hlt (congrArg Endpoint.node heq)⟩,
          fun heq => Nat.ne_of_lt hlt (congrArg Endpoint.node heq),
          fun heq => hnot_mem (heq ▸ by simp)⟩,
          fun heq => Nat.ne_of_lt hlt (congrArg Endpoint.node heq),
          fun hm => hnot_mem (by simp [hm])⟩

theorem buildTerm_partialPolNet {g : Net} {parent : Endpoint} {t : Term}
    {occs : List (List Endpoint)} {extra : Endpoint → Prop}
    (hc : t.ClosedAt occs.length)
    (hp_not_mem : parent ∉ occs.flatten)
    (hp_not_extra : ¬ extra parent)
    (hoccs_not_extra : ∀ e ∈ occs.flatten, ¬ extra e)
    (hnd : occs.flatten.Nodup)
    (hWF : g.PartialWF (fun e => e = parent ∨ e ∈ occs.flatten ∨ extra e))
    (hpol : PartialPolNet g (fun _ => true) (fun e => e = parent ∨ e ∈ occs.flatten ∨ extra e))
    (hp_pol : epPol g (fun _ => true) parent = false)
    (hoccs_pol : ∀ e ∈ occs.flatten, epPol g (fun _ => true) e = false) :
    let res := buildTerm g parent t occs
    (∀ e ∈ res.2.flatten, epPol res.1 (fun _ => true) e = false) ∧
    PartialPolNet res.1 (fun _ => true) (fun e => e ∈ res.2.flatten ∨ extra e) := by
  induction t generalizing g parent occs extra with
  | var n =>
    simp only [Term.ClosedAt] at hc
    simp only [buildTerm]
    refine ⟨?_, ?_⟩
    · intro e he
      rw [mem_flatten_addOcc hc] at he
      rcases he with rfl | he
      · exact hp_pol
      · exact hoccs_pol e he
    · refine hpol.congr fun e => ?_
      rw [mem_flatten_addOcc hc]; tauto
  | lam b ih =>
    simp only [Term.ClosedAt] at hc
    simp only [buildTerm]
    set l := g.nodes.length
    have halloc_wf := hWF.alloc (k := .lam) (by decide)
    have halloc_pol := hpol.alloc hWF (k := .lam)
    have hne_pl : parent ≠ ⟨l, .prin⟩ := fun heq =>
      Nat.ne_of_lt (hWF.unwired_active parent (Or.inl rfl)).1 (congrArg Endpoint.node heq)
    have hp_pol' : epPol (g.alloc .lam).1 (fun _ => true) parent = false := by
      rw [epPol_eq_of_kind_dir (kindOf_alloc_old g .lam (hWF.unwired_active parent (Or.inl rfl)).1) (fun _ => rfl)]
      exact hp_pol
    have hlp_pol : epPol (g.alloc .lam).1 (fun _ => true) ⟨l, .prin⟩ = true := by
      simp [epPol, l, kindOf_alloc_new]
    have hwire_wf := halloc_wf.wire (Or.inl (Or.inl rfl)) (Or.inr ⟨rfl, rfl⟩) hne_pl
    have hwire_pol := halloc_pol.wire halloc_wf (Or.inl (Or.inl rfl)) (Or.inr ⟨rfl, rfl⟩) hne_pl
      (by rw [hp_pol', hlp_pol]; rfl)
    let extra' : Endpoint → Prop := fun e => e = ⟨l, .aux1⟩ ∨ extra e
    have hU2 : ∀ e, ((e = parent ∨ e ∈ occs.flatten ∨ extra e) ∨ (e.node = l ∧ NodeKind.lam.hasPort e.port = true)) ∧
        e ≠ parent ∧ e ≠ ⟨l, .prin⟩ ↔ (e = ⟨l, .aux2⟩ ∨ e ∈ ([] :: occs).flatten ∨ extra' e) := by
      intro e; simp only [List.flatten_cons, List.nil_append, extra']
      constructor
      · rintro ⟨(rfl | hm | he) | ⟨hn, _⟩, hne1, hne2⟩
        · exact absurd rfl hne1
        · exact Or.inr (Or.inl hm)
        · exact Or.inr (Or.inr (Or.inr he))
        · cases e with | mk n pt =>
          simp only at hn; subst hn
          cases pt with
          | prin => exact absurd rfl hne2
          | aux1 => exact Or.inr (Or.inr (Or.inl rfl))
          | aux2 => exact Or.inl rfl
      · rintro (rfl | hm | rfl | he)
        · exact ⟨Or.inr ⟨rfl, rfl⟩,
            fun h => Nat.ne_of_lt (hWF.unwired_active parent (Or.inl rfl)).1 (congrArg Endpoint.node h).symm,
            by intro h; cases h⟩
        · have hlt := (hWF.unwired_active e (Or.inr (Or.inl hm))).1
          exact ⟨Or.inl (Or.inr (Or.inl hm)), fun h => hp_not_mem (h ▸ hm),
            fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h)⟩
        · exact ⟨Or.inr ⟨rfl, rfl⟩,
            fun h => Nat.ne_of_lt (hWF.unwired_active parent (Or.inl rfl)).1 (congrArg Endpoint.node h).symm,
            by intro h; cases h⟩
        · have hlt := (hWF.unwired_active e (Or.inr (Or.inr he))).1
          exact ⟨Or.inl (Or.inr (Or.inr he)), fun h => hp_not_extra (h ▸ he),
            fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h)⟩
    have hWF2 := hwire_wf.congr hU2
    have hpol2 := hwire_pol.congr hU2
    have hl2_not_mem : ⟨l, .aux2⟩ ∉ ([] :: occs).flatten := by
      simp only [List.flatten_cons, List.nil_append]
      intro hm; exact Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inl hm))).1 rfl
    have hl2_not_extra' : ¬ extra' ⟨l, .aux2⟩ := by
      rintro (h | he)
      · cases h
      · exact Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inr he))).1 rfl
    have hoccs_not_extra' : ∀ e ∈ ([] :: occs).flatten, ¬ extra' e := by
      simp only [List.flatten_cons, List.nil_append]
      intro e hm; rintro (rfl | he)
      · exact Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inl hm))).1 rfl
      · exact hoccs_not_extra e hm he
    have hwf_rec := buildTerm_partialWF (extra := extra') (by simpa using hc) hl2_not_mem
      hl2_not_extra' hoccs_not_extra' (by simpa using hnd) hWF2
    have hpol_rec := ih (extra := extra') (by simpa using hc) hl2_not_mem hl2_not_extra'
      hoccs_not_extra' (by simpa using hnd) hWF2 hpol2
      (by simp [epPol, l, kindOf_alloc_new])
      (fun e hm => by
        simp only [List.flatten_cons, List.nil_append] at hm
        have hk' : ((g.alloc .lam).1.wire parent ⟨l, .prin⟩).kindOf e.node = g.kindOf e.node := by
          rw [kindOf_wire, kindOf_alloc_old g .lam (hWF.unwired_active e (Or.inr (Or.inl hm))).1]
        exact (epPol_eq_of_kind_dir hk' (fun _ => rfl)).trans (hoccs_pol e hm))
    have hext23 := (buildTerm_extends_and_mem ((g.alloc .lam).1.wire parent ⟨l, .prin⟩) ⟨l, .aux2⟩ b ([] :: occs)).1
    simp only [alloc_snd]
    cases hbt : buildTerm ((g.alloc .lam).1.wire parent ⟨l, .prin⟩) ⟨l, .aux2⟩ b ([] :: occs) with
    | mk g3 occs1 =>
      rw [hbt] at hwf_rec hpol_rec hext23
      rcases hwf_rec with ⟨hlen1, hnd1, hne1, hWF3⟩
      rcases hpol_rec with ⟨hoccs3_pol, hpol3⟩
      cases occs1 with
      | nil => simp at hlen1
      | cons varOccs occs2 =>
        simp only [List.flatten_cons] at hnd1 hne1 hWF3 hoccs3_pol hpol3
        have hnd_app := List.nodup_append.mp hnd1
        have hl1_not_var : ⟨l, .aux1⟩ ∉ varOccs := fun hm =>
          hne1 ⟨l, .aux1⟩ (List.mem_append_left _ hm) (Or.inl rfl)
        have hl_kind3 : g3.kindOf l = .lam := by
          rw [hext23.kind_old l (by simp [l]), kindOf_wire, kindOf_alloc_new]
        have hft_pol := hpol3.wireFanTree hWF3 (src := ⟨l, .aux1⟩) (ps := varOccs)
          (Or.inr (Or.inl rfl))
          (fun p hp => Or.inl (List.mem_append_left _ hp))
          hl1_not_var hnd_app.1
          (by simp [epPol, hl_kind3])
          (fun p hp => hoccs3_pol p (List.mem_append_left _ hp))
        have hext34 := wireFanTree_extends g3 ⟨l, .aux1⟩ varOccs
        refine ⟨?_, ?_⟩
        · intro e he
          have he3 : g3.Active e := hWF3.unwired_active e (Or.inl (List.mem_append_right _ he))
          rw [epPol_eq_of_kind_dir (hext34.kind_old e.node he3.1) (fun _ => rfl)]
          exact hoccs3_pol e (List.mem_append_right _ he)
        · refine hft_pol.congr fun e => ?_
          constructor
          · rintro ⟨hmem | (rfl | hex), hne_l1, hnot_v⟩
            · rcases List.mem_append.mp hmem with hv | ho
              · exact absurd hv hnot_v
              · exact Or.inl ho
            · exact absurd rfl hne_l1
            · exact Or.inr hex
          · rintro (ho | hex)
            · refine ⟨Or.inl (List.mem_append_right _ ho), ?_, ?_⟩
              · intro heq; subst heq; exact hne1 _ (List.mem_append_right _ ho) (Or.inl rfl)
              · intro hv; exact hnd_app.2.2 e hv e ho rfl
            · refine ⟨Or.inr (Or.inr hex), ?_, ?_⟩
              · intro heq; subst heq
                exact Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inr hex))).1 rfl
              · intro hv; exact hne1 e (List.mem_append_left _ hv) (Or.inr hex)
  | app f a ihf iha =>
    simp only [Term.ClosedAt] at hc
    simp only [buildTerm]
    set ap := g.nodes.length
    have halloc_wf := hWF.alloc (k := .app) (by decide)
    have halloc_pol := hpol.alloc hWF (k := .app)
    have hne_pap : parent ≠ ⟨ap, .aux1⟩ := fun heq =>
      Nat.ne_of_lt (hWF.unwired_active parent (Or.inl rfl)).1 (congrArg Endpoint.node heq)
    have hp_pol' : epPol (g.alloc .app).1 (fun _ => true) parent = false := by
      rw [epPol_eq_of_kind_dir (kindOf_alloc_old g .app (hWF.unwired_active parent (Or.inl rfl)).1) (fun _ => rfl)]
      exact hp_pol
    have hap1_pol : epPol (g.alloc .app).1 (fun _ => true) ⟨ap, .aux1⟩ = true := by
      simp [epPol, ap, kindOf_alloc_new]
    have hwire_wf := halloc_wf.wire (Or.inl (Or.inl rfl)) (Or.inr ⟨rfl, rfl⟩) hne_pap
    have hwire_pol := halloc_pol.wire halloc_wf (Or.inl (Or.inl rfl)) (Or.inr ⟨rfl, rfl⟩) hne_pap
      (by rw [hp_pol', hap1_pol]; rfl)
    let extra_f : Endpoint → Prop := fun e => e = ⟨ap, .aux2⟩ ∨ extra e
    have hU2 : ∀ e, ((e = parent ∨ e ∈ occs.flatten ∨ extra e) ∨ (e.node = ap ∧ NodeKind.app.hasPort e.port = true)) ∧
        e ≠ parent ∧ e ≠ ⟨ap, .aux1⟩ ↔ (e = ⟨ap, .prin⟩ ∨ e ∈ occs.flatten ∨ extra_f e) := by
      intro e; simp only [extra_f]
      constructor
      · rintro ⟨(rfl | hm | he) | ⟨hn, _⟩, hne1, hne2⟩
        · exact absurd rfl hne1
        · exact Or.inr (Or.inl hm)
        · exact Or.inr (Or.inr (Or.inr he))
        · cases e with | mk n pt =>
          simp only at hn; subst hn
          cases pt with
          | prin => exact Or.inl rfl
          | aux1 => exact absurd rfl hne2
          | aux2 => exact Or.inr (Or.inr (Or.inl rfl))
      · rintro (rfl | hm | rfl | he)
        · exact ⟨Or.inr ⟨rfl, rfl⟩,
            fun h => Nat.ne_of_lt (hWF.unwired_active parent (Or.inl rfl)).1 (congrArg Endpoint.node h).symm,
            by intro h; cases h⟩
        · have hlt := (hWF.unwired_active e (Or.inr (Or.inl hm))).1
          exact ⟨Or.inl (Or.inr (Or.inl hm)), fun h => hp_not_mem (h ▸ hm),
            fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h)⟩
        · exact ⟨Or.inr ⟨rfl, rfl⟩,
            fun h => Nat.ne_of_lt (hWF.unwired_active parent (Or.inl rfl)).1 (congrArg Endpoint.node h).symm,
            by intro h; cases h⟩
        · have hlt := (hWF.unwired_active e (Or.inr (Or.inr he))).1
          exact ⟨Or.inl (Or.inr (Or.inr he)), fun h => hp_not_extra (h ▸ he),
            fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h)⟩
    have hWF2 := hwire_wf.congr hU2
    have hpol2 := hwire_pol.congr hU2
    have hap0_not_mem : ⟨ap, .prin⟩ ∉ occs.flatten := fun hm =>
      Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inl hm))).1 rfl
    have hap0_not_ef : ¬ extra_f ⟨ap, .prin⟩ := by
      rintro (h | he)
      · cases h
      · exact Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inr he))).1 rfl
    have hoccs_not_ef : ∀ e ∈ occs.flatten, ¬ extra_f e := by
      intro e hm; rintro (rfl | he)
      · exact Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inl hm))).1 rfl
      · exact hoccs_not_extra e hm he
    have hwf_f := buildTerm_partialWF (extra := extra_f) hc.1 hap0_not_mem hap0_not_ef
      hoccs_not_ef hnd hWF2
    have hpol_f := ihf (extra := extra_f) hc.1 hap0_not_mem hap0_not_ef hoccs_not_ef hnd hWF2 hpol2
      (by simp [epPol, ap, kindOf_alloc_new])
      (fun e hm => by
        have hk' : ((g.alloc .app).1.wire parent ⟨ap, .aux1⟩).kindOf e.node = g.kindOf e.node := by
          rw [kindOf_wire, kindOf_alloc_old g .app (hWF.unwired_active e (Or.inr (Or.inl hm))).1]
        exact (epPol_eq_of_kind_dir hk' (fun _ => rfl)).trans (hoccs_pol e hm))
    have hext23 := (buildTerm_extends_and_mem ((g.alloc .app).1.wire parent ⟨ap, .aux1⟩) ⟨ap, .prin⟩ f occs).1
    simp only [alloc_snd]
    cases hbf : buildTerm ((g.alloc .app).1.wire parent ⟨ap, .aux1⟩) ⟨ap, .prin⟩ f occs with
    | mk g3 occs1 =>
      rw [hbf] at hwf_f hpol_f hext23
      rcases hwf_f with ⟨hlen1, hnd1, hne1, hWF3⟩
      rcases hpol_f with ⟨hoccs3_pol, hpol3⟩
      have hap2_not_mem : ⟨ap, .aux2⟩ ∉ occs1.flatten := fun hm => hne1 ⟨ap, .aux2⟩ hm (Or.inl rfl)
      have hap2_not_extra : ¬ extra ⟨ap, .aux2⟩ := fun he =>
        Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inr he))).1 rfl
      have hoccs1_not_extra : ∀ e ∈ occs1.flatten, ¬ extra e := fun e hm he => hne1 e hm (Or.inr he)
      have hU3 : ∀ e, (e ∈ occs1.flatten ∨ extra_f e) ↔ (e = ⟨ap, .aux2⟩ ∨ e ∈ occs1.flatten ∨ extra e) := by
        intro e; simp only [extra_f]; tauto
      have hWF3' := hWF3.congr hU3
      have hpol3' := hpol3.congr hU3
      have hap_kind3 : g3.kindOf ap = .app := by
        rw [hext23.kind_old ap (by simp [ap]), kindOf_wire, kindOf_alloc_new]
      have hres_a := iha (extra := extra) (hlen1 ▸ hc.2) hap2_not_mem hap2_not_extra hoccs1_not_extra
        hnd1 hWF3' hpol3' (by simp [epPol, hap_kind3]) hoccs3_pol
      simpa [ap, hbf] using hres_a

/-- Every closed λ-term compiles to a `PolNet` with all fans oriented as `fan+` (`fun _ => true`). -/
theorem termToNet_pol {t : Term} (hc : t.Closed) : PolNet (termToNet t) (fun _ => true) := by
  unfold termToNet
  let g0 : Net := { nodes := [{ kind := .root }] }
  have hWF0 : g0.PartialWF (fun e => e = ⟨0, .prin⟩ ∨ e ∈ ([] : List (List Endpoint)).flatten ∨ False) :=
    partialWF_init.congr fun e => by simp
  have hpol0 : PartialPolNet g0 (fun _ => true)
      (fun e => e = ⟨0, .prin⟩ ∨ e ∈ ([] : List (List Endpoint)).flatten ∨ False) := by
    intro e he hnu
    rcases he with ⟨hlt, hp⟩
    simp [g0] at hlt
    cases e with | mk n pt =>
    have : n = 0 := by omega
    subst this
    cases pt with
    | prin => exact absurd (Or.inl rfl) hnu
    | aux1 => simp [g0, kindOf, getNode, NodeKind.hasPort] at hp
    | aux2 => simp [g0, kindOf, getNode, NodeKind.hasPort] at hp
  have hlen := buildTerm_occs_length g0 ⟨0, .prin⟩ t []
  have hres := buildTerm_partialPolNet (extra := fun _ => False) (occs := []) hc
    (by simp) (by simp) (by simp) (by simp) hWF0 hpol0 (by simp [epPol, g0, kindOf, getNode])
    (fun _ h => by cases h)
  have heq : (buildTerm g0 ⟨0, .prin⟩ t []).2 = [] := List.eq_nil_of_length_eq_zero hlen
  apply PartialPolNet.toPolNet
  refine hres.2.congr fun e => by simp [heq]

/-! ## Section 3: Partial `EAL₁` Typing & `termToNet_typed` -/

/-- A depth-1 *consumer* (negative) port: `λ` body, `@` function or `@` argument of a depth-1 node. -/
def D1Neg (g : Net) (dp : NodeId → Bool) (y : Endpoint) : Prop :=
  dp y.node = true ∧ ((g.kindOf y.node = .lam ∧ y.port = .aux2) ∨
    (g.kindOf y.node = .app ∧ y.port ≠ .aux1))

theorem not_D1Neg_of_kind {g : Net} {dp : NodeId → Bool} {y : Endpoint}
    (h : (g.kindOf y.node = .lam ∧ y.port ≠ .aux2) ∨ g.kindOf y.node = .fan ∨
      (g.kindOf y.node = .app ∧ y.port = .aux1)) : ¬ D1Neg g dp y := by
  rintro ⟨_, ⟨hk, hp⟩ | ⟨hk, hp⟩⟩ <;> rcases h with ⟨hk', hp'⟩ | hk' | ⟨hk', hp'⟩ <;>
    simp_all

/-- Partial `EAL₁` typing on wired edges outside `U`, with `fanDir = fun _ => true` and zero depth-1 fans. -/
structure PartialTyped (g : Net) (dp : NodeId → Bool) (ty : Endpoint → PortType)
    (U : Endpoint → Prop) : Prop where
  edge_compat : ∀ e, g.Active e → ¬ U e → (ty e).Compat (ty (g.get e))
  lam_d0 : ∀ l, l < g.nodes.length → g.kindOf l = .lam → dp l = false →
      ∃ A B, ty ⟨l, .prin⟩ = .d0 (.arr A B) ∧ ty ⟨l, .aux1⟩ = .d0 A ∧ ty ⟨l, .aux2⟩ = .d0 B
  lam_d1 : ∀ l, l < g.nodes.length → g.kindOf l = .lam → dp l = true →
      ∃ S T, ty ⟨l, .prin⟩ = .d1 (.arr S T) ∧ ty ⟨l, .aux1⟩ = .d1 S ∧ ty ⟨l, .aux2⟩ = .d1 T
  app_d0 : ∀ a, a < g.nodes.length → g.kindOf a = .app → dp a = false →
      ∃ A B, ty ⟨a, .prin⟩ = .d0 (.arr A B) ∧ ty ⟨a, .aux1⟩ = .d0 B ∧ ty ⟨a, .aux2⟩ = .d0 A
  app_d1 : ∀ a, a < g.nodes.length → g.kindOf a = .app → dp a = true →
      ∃ S T, ty ⟨a, .prin⟩ = .d1 (.arr S T) ∧ ty ⟨a, .aux1⟩ = .d1 T ∧ ty ⟨a, .aux2⟩ = .d1 S
  fan_d0 : ∀ f, f < g.nodes.length → g.kindOf f = .fan → dp f = false →
      ∃ A : EALType, ty ⟨f, .prin⟩ = .d0 (.bang A) ∧
        ty ⟨f, .aux1⟩ = .d0 (.bang A) ∧ ty ⟨f, .aux2⟩ = .d0 (.bang A)
  no_fan_d1 : ∀ f, f < g.nodes.length → g.kindOf f = .fan → dp f = true → False
  d1_lam_no_fan : ∀ l, l < g.nodes.length → g.kindOf l = .lam → dp l = true →
      ¬ U ⟨l, .aux1⟩ → g.kindOf (g.get ⟨l, .aux1⟩).node ≠ .fan
  app_d0_res : ∀ a, a < g.nodes.length → g.kindOf a = .app → dp a = false →
      ¬ U ⟨a, .aux1⟩ → ¬ D1Neg g dp (g.get ⟨a, .aux1⟩)

theorem PartialTyped.toEAL1Typed {g : Net} {dp : NodeId → Bool} {ty : Endpoint → PortType}
    (h : PartialTyped g dp ty (fun _ => False)) : EAL1Typed g (fun _ => true) dp ty where
  edge_compat e he := h.edge_compat e he id
  lam_d0 := h.lam_d0
  lam_d1 := h.lam_d1
  app_d0 := h.app_d0
  app_d1 := h.app_d1
  fan_d0 f hlt hk hd := ⟨rfl, h.fan_d0 f hlt hk hd⟩
  fan_d1 f hlt hk hd := False.elim (h.no_fan_d1 f hlt hk hd)

theorem PartialTyped.congr {g : Net} {dp : NodeId → Bool} {ty : Endpoint → PortType}
    {U₁ U₂ : Endpoint → Prop} (h : PartialTyped g dp ty U₁) (heq : ∀ e, U₁ e ↔ U₂ e) :
    PartialTyped g dp ty U₂ where
  edge_compat e he hnu := h.edge_compat e he (fun hu => hnu ((heq e).mp hu))
  lam_d0 := h.lam_d0
  lam_d1 := h.lam_d1
  app_d0 := h.app_d0
  app_d1 := h.app_d1
  fan_d0 := h.fan_d0
  no_fan_d1 := h.no_fan_d1
  d1_lam_no_fan l hlt hk hd hnu := h.d1_lam_no_fan l hlt hk hd (fun hu => hnu ((heq _).mp hu))
  app_d0_res a hlt hk hd hnu := h.app_d0_res a hlt hk hd (fun hu => hnu ((heq _).mp hu))

theorem PartialTyped.wire {g : Net} {dp : NodeId → Bool} {ty : Endpoint → PortType}
    {U : Endpoint → Prop} (hWF : g.PartialWF U) (ht : PartialTyped g dp ty U)
    {e₁ e₂ : Endpoint} (hu₁ : U e₁) (hu₂ : U e₂) (hne : e₁ ≠ e₂)
    (hc : (ty e₁).Compat (ty e₂))
    (hnf1 : e₁.port = .aux1 → g.kindOf e₁.node = .lam → dp e₁.node = true → g.kindOf e₂.node ≠ .fan)
    (hnf2 : e₂.port = .aux1 → g.kindOf e₂.node = .lam → dp e₂.node = true → g.kindOf e₁.node ≠ .fan)
    (hres1 : e₁.port = .aux1 → g.kindOf e₁.node = .app → dp e₁.node = false → ¬ D1Neg g dp e₂)
    (hres2 : e₂.port = .aux1 → g.kindOf e₂.node = .app → dp e₂.node = false → ¬ D1Neg g dp e₁) :
    PartialTyped (g.wire e₁ e₂) dp ty (fun e => U e ∧ e ≠ e₁ ∧ e ≠ e₂) where
  edge_compat e he hnu := by
    rw [active_wire] at he
    by_cases h1 : e = e₁
    · subst h1; rw [get_wire_left g (hWF.unwired_active e hu₁).1 hne]; exact hc
    · by_cases h2 : e = e₂
      · subst h2; rw [get_wire_right g (hWF.unwired_active e hu₂).1]; exact hc.symm
      · rw [get_wire_ne g (Ne.symm h1) (Ne.symm h2)]
        exact ht.edge_compat e he (fun hu => hnu ⟨hu, h1, h2⟩)
  lam_d0 i hi hk := ht.lam_d0 i (by simpa using hi) (by simpa using hk)
  lam_d1 i hi hk := ht.lam_d1 i (by simpa using hi) (by simpa using hk)
  app_d0 i hi hk := ht.app_d0 i (by simpa using hi) (by simpa using hk)
  app_d1 i hi hk := ht.app_d1 i (by simpa using hi) (by simpa using hk)
  fan_d0 i hi hk := ht.fan_d0 i (by simpa using hi) (by simpa using hk)
  no_fan_d1 i hi hk := ht.no_fan_d1 i (by simpa using hi) (by simpa using hk)
  d1_lam_no_fan l hlt hk hd hnu := by
    rw [wire_length] at hlt; rw [kindOf_wire] at hk ⊢
    by_cases h1 : (⟨l, .aux1⟩ : Endpoint) = e₁
    · rw [h1, get_wire_left g (hWF.unwired_active e₁ hu₁).1 hne]
      exact hnf1 (by rw [← h1]) (by rw [← h1]; exact hk) (by rw [← h1]; exact hd)
    · by_cases h2 : (⟨l, .aux1⟩ : Endpoint) = e₂
      · rw [h2, get_wire_right g (hWF.unwired_active e₂ hu₂).1]
        exact hnf2 (by rw [← h2]) (by rw [← h2]; exact hk) (by rw [← h2]; exact hd)
      · rw [get_wire_ne g (Ne.symm h1) (Ne.symm h2)]
        exact ht.d1_lam_no_fan l hlt hk hd (fun hu => hnu ⟨hu, h1, h2⟩)
  app_d0_res a hlt hk hd hnu := by
    have hD : ∀ y, D1Neg (g.wire e₁ e₂) dp y ↔ D1Neg g dp y := fun y => by
      simp only [D1Neg, kindOf_wire]
    rw [wire_length] at hlt; rw [kindOf_wire] at hk; rw [hD]
    by_cases h1 : (⟨a, .aux1⟩ : Endpoint) = e₁
    · rw [h1, get_wire_left g (hWF.unwired_active e₁ hu₁).1 hne]
      exact hres1 (by rw [← h1]) (by rw [← h1]; exact hk) (by rw [← h1]; exact hd)
    · by_cases h2 : (⟨a, .aux1⟩ : Endpoint) = e₂
      · rw [h2, get_wire_right g (hWF.unwired_active e₂ hu₂).1]
        exact hres2 (by rw [← h2]) (by rw [← h2]; exact hk) (by rw [← h2]; exact hd)
      · rw [get_wire_ne g (Ne.symm h1) (Ne.symm h2)]
        exact ht.app_d0_res a hlt hk hd (fun hu => hnu ⟨hu, h1, h2⟩)

private theorem PartialTyped.alloc_gen {g : Net} {dp : NodeId → Bool} {ty : Endpoint → PortType}
    {U : Endpoint → Prop} (hWF : g.PartialWF U) (ht : PartialTyped g dp ty U)
    {k : NodeKind} (dpNew : Bool) (tP t1 t2 : PortType)
    (hnew : (k = .lam → dpNew = false → ∃ A B, tP = .d0 (.arr A B) ∧ t1 = .d0 A ∧ t2 = .d0 B) ∧
            (k = .lam → dpNew = true  → ∃ S T, tP = .d1 (.arr S T) ∧ t1 = .d1 S ∧ t2 = .d1 T) ∧
            (k = .app → dpNew = false → ∃ A B, tP = .d0 (.arr A B) ∧ t1 = .d0 B ∧ t2 = .d0 A) ∧
            (k = .app → dpNew = true  → ∃ S T, tP = .d1 (.arr S T) ∧ t1 = .d1 T ∧ t2 = .d1 S) ∧
            (k = .fan → dpNew = false → ∃ A, tP = .d0 (.bang A) ∧ t1 = .d0 (.bang A) ∧ t2 = .d0 (.bang A)) ∧
            (k = .fan → dpNew = true  → False)) :
    let dp' := fun i => if i = g.nodes.length then dpNew else dp i
    let ty' := fun e : Endpoint =>
      if e.node = g.nodes.length then match e.port with | .prin => tP | .aux1 => t1 | .aux2 => t2
      else ty e
    PartialTyped (g.alloc k).1 dp' ty'
      (fun e => U e ∨ (e.node = g.nodes.length ∧ k.hasPort e.port = true)) := by
  intro dp' ty'
  have hty_old : ∀ e : Endpoint, e.node < g.nodes.length → ty' e = ty e := fun e hlt => by
    simp [ty', Nat.ne_of_lt hlt]
  have hdp_old : ∀ i : NodeId, i < g.nodes.length → dp' i = dp i := fun i hlt => by
    simp [dp', Nat.ne_of_lt hlt]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he hnu
    have hlt : e.node < g.nodes.length := by
      have h1 := he.1; rw [alloc_length] at h1
      by_contra hge
      have heq : e.node = g.nodes.length := by dsimp [NodeId] at h1 hge ⊢; omega
      have hport := he.2; rw [heq, kindOf_alloc_new] at hport
      exact hnu (Or.inr ⟨heq, hport⟩)
    have he_old : g.Active e := ⟨hlt, by rw [← kindOf_alloc_old g k hlt]; exact he.2⟩
    have hnu_old : ¬ U e := fun hu => hnu (Or.inl hu)
    have ht_act := (hWF.wired_target_active e he_old hnu_old).1
    rw [get_alloc_old g k hlt, hty_old e hlt, hty_old _ ht_act.1]
    exact ht.edge_compat e he_old hnu_old
  · intro i hi hk hd
    rw [alloc_length] at hi
    by_cases hlt : i < g.nodes.length
    · rw [kindOf_alloc_old g k hlt] at hk; rw [hdp_old i hlt] at hd
      obtain ⟨A, B, h1, h2, h3⟩ := ht.lam_d0 i hlt hk hd
      exact ⟨A, B, by rw [hty_old _ hlt]; exact h1, by rw [hty_old _ hlt]; exact h2, by rw [hty_old _ hlt]; exact h3⟩
    · have heq : i = g.nodes.length := by omega
      subst heq; rw [kindOf_alloc_new] at hk; simp [dp'] at hd
      obtain ⟨A, B, h1, h2, h3⟩ := hnew.1 hk hd
      exact ⟨A, B, by simp [ty', h1], by simp [ty', h2], by simp [ty', h3]⟩
  · intro i hi hk hd
    rw [alloc_length] at hi
    by_cases hlt : i < g.nodes.length
    · rw [kindOf_alloc_old g k hlt] at hk; rw [hdp_old i hlt] at hd
      obtain ⟨S, T, h1, h2, h3⟩ := ht.lam_d1 i hlt hk hd
      exact ⟨S, T, by rw [hty_old _ hlt]; exact h1, by rw [hty_old _ hlt]; exact h2, by rw [hty_old _ hlt]; exact h3⟩
    · have heq : i = g.nodes.length := by omega
      subst heq; rw [kindOf_alloc_new] at hk; simp [dp'] at hd
      obtain ⟨S, T, h1, h2, h3⟩ := hnew.2.1 hk hd
      exact ⟨S, T, by simp [ty', h1], by simp [ty', h2], by simp [ty', h3]⟩
  · intro i hi hk hd
    rw [alloc_length] at hi
    by_cases hlt : i < g.nodes.length
    · rw [kindOf_alloc_old g k hlt] at hk; rw [hdp_old i hlt] at hd
      obtain ⟨A, B, h1, h2, h3⟩ := ht.app_d0 i hlt hk hd
      exact ⟨A, B, by rw [hty_old _ hlt]; exact h1, by rw [hty_old _ hlt]; exact h2, by rw [hty_old _ hlt]; exact h3⟩
    · have heq : i = g.nodes.length := by omega
      subst heq; rw [kindOf_alloc_new] at hk; simp [dp'] at hd
      obtain ⟨A, B, h1, h2, h3⟩ := hnew.2.2.1 hk hd
      exact ⟨A, B, by simp [ty', h1], by simp [ty', h2], by simp [ty', h3]⟩
  · intro i hi hk hd
    rw [alloc_length] at hi
    by_cases hlt : i < g.nodes.length
    · rw [kindOf_alloc_old g k hlt] at hk; rw [hdp_old i hlt] at hd
      obtain ⟨S, T, h1, h2, h3⟩ := ht.app_d1 i hlt hk hd
      exact ⟨S, T, by rw [hty_old _ hlt]; exact h1, by rw [hty_old _ hlt]; exact h2, by rw [hty_old _ hlt]; exact h3⟩
    · have heq : i = g.nodes.length := by omega
      subst heq; rw [kindOf_alloc_new] at hk; simp [dp'] at hd
      obtain ⟨S, T, h1, h2, h3⟩ := hnew.2.2.2.1 hk hd
      exact ⟨S, T, by simp [ty', h1], by simp [ty', h2], by simp [ty', h3]⟩
  · intro i hi hk hd
    rw [alloc_length] at hi
    by_cases hlt : i < g.nodes.length
    · rw [kindOf_alloc_old g k hlt] at hk; rw [hdp_old i hlt] at hd
      obtain ⟨A, h1, h2, h3⟩ := ht.fan_d0 i hlt hk hd
      exact ⟨A, by rw [hty_old _ hlt]; exact h1, by rw [hty_old _ hlt]; exact h2, by rw [hty_old _ hlt]; exact h3⟩
    · have heq : i = g.nodes.length := by omega
      subst heq; rw [kindOf_alloc_new] at hk; simp [dp'] at hd
      obtain ⟨A, h1, h2, h3⟩ := hnew.2.2.2.2.1 hk hd
      exact ⟨A, by simp [ty', h1], by simp [ty', h2], by simp [ty', h3]⟩
  · intro i hi hk hd
    rw [alloc_length] at hi
    by_cases hlt : i < g.nodes.length
    · rw [kindOf_alloc_old g k hlt] at hk; rw [hdp_old i hlt] at hd
      exact ht.no_fan_d1 i hlt hk hd
    · have heq : i = g.nodes.length := by omega
      subst heq; rw [kindOf_alloc_new] at hk; simp [dp'] at hd
      exact hnew.2.2.2.2.2 hk hd
  · intro l hi hk hd hnu
    rw [alloc_length] at hi
    by_cases hlt : l < g.nodes.length
    · rw [kindOf_alloc_old g k hlt] at hk; rw [hdp_old l hlt] at hd
      have hnu_old : ¬ U ⟨l, .aux1⟩ := fun hu => hnu (Or.inl hu)
      have hlA : g.Active ⟨l, .aux1⟩ := ⟨hlt, by simp [hk, NodeKind.hasPort]⟩
      have ht_act := (hWF.wired_target_active ⟨l, .aux1⟩ hlA hnu_old).1
      rw [get_alloc_old g k hlt, kindOf_alloc_old g k ht_act.1]
      exact ht.d1_lam_no_fan l hlt hk hd hnu_old
    · have heq : l = g.nodes.length := by omega
      subst heq; rw [kindOf_alloc_new] at hk
      exact absurd (Or.inr ⟨rfl, by rw [hk]; rfl⟩) hnu
  · intro a hi hk hd hnu
    rw [alloc_length] at hi
    by_cases hlt : a < g.nodes.length
    · rw [kindOf_alloc_old g k hlt] at hk; rw [hdp_old a hlt] at hd
      have hnu_old : ¬ U ⟨a, .aux1⟩ := fun hu => hnu (Or.inl hu)
      have haA : g.Active ⟨a, .aux1⟩ := ⟨hlt, by simp [hk, NodeKind.hasPort]⟩
      have ht_act := (hWF.wired_target_active ⟨a, .aux1⟩ haA hnu_old).1
      rw [get_alloc_old g k hlt]
      intro ⟨hd1, hc⟩
      apply ht.app_d0_res a hlt hk hd hnu_old
      refine ⟨by rw [← hdp_old _ ht_act.1]; exact hd1, ?_⟩
      rwa [kindOf_alloc_old g k ht_act.1] at hc
    · have heq : a = g.nodes.length := by omega
      subst heq; rw [kindOf_alloc_new] at hk
      exact absurd (Or.inr ⟨rfl, by rw [hk]; rfl⟩) hnu

theorem PartialTyped.wireFanTree_le_one {g : Net} {dp : NodeId → Bool} {ty : Endpoint → PortType}
    {U : Endpoint → Prop} (hWF : g.PartialWF U) (ht : PartialTyped g dp ty U)
    {src : Endpoint} {ps : List Endpoint}
    (hsrc : U src) (hps : ∀ p ∈ ps, U p)
    (hsrc_not_mem : src ∉ ps) (hlen : ps.length ≤ 1)
    (hcompat : ∀ p ∈ ps, (ty src).Compat (ty p))
    (hps_nf : ∀ p ∈ ps, g.kindOf p.node ≠ .fan ∧ (g.kindOf p.node = .lam → p.port ≠ .aux1))
    (hsrc_k : (g.kindOf src.node = .lam ∧ src.port = .aux1) ∨ g.kindOf src.node = .fan) :
    ∃ dp' ty',
      (∀ i, i < g.nodes.length → dp' i = dp i) ∧
      (∀ e, e.node < g.nodes.length → ty' e = ty e) ∧
      PartialTyped (wireFanTree g src ps) dp' ty' (fun e => U e ∧ e ≠ src ∧ e ∉ ps) := by
  cases ps with
  | nil =>
    simp only [wireFanTree]
    have ha_wf := hWF.alloc (k := .era) (by decide)
    have ha_ty := ht.alloc_gen hWF (k := .era) false (ty src) (ty src) (ty src)
      ⟨fun h _ => (by cases h), fun h _ => (by cases h), fun h _ => (by cases h),
       fun h _ => (by cases h), fun h _ => (by cases h), fun h _ => (by cases h)⟩
    have hne : src ≠ ⟨g.nodes.length, .prin⟩ := fun heq =>
      Nat.ne_of_lt (hWF.unwired_active src hsrc).1 (congrArg Endpoint.node heq)
    have hsrc_lt := (hWF.unwired_active src hsrc).1
    have hw := ha_ty.wire ha_wf (Or.inl hsrc) (Or.inr ⟨rfl, rfl⟩) hne
      (by simp [Nat.ne_of_lt hsrc_lt]; exact PortType.Compat.refl _)
      (fun _ _ _ => by simp [kindOf_alloc_new])
      (fun hp _ _ => by cases hp)
      (fun _ hk _ => by
        rw [kindOf_alloc_old g .era hsrc_lt] at hk
        rcases hsrc_k with ⟨h, _⟩ | h <;> rw [h] at hk <;> cases hk)
      (fun hp _ _ => by cases hp)
    refine ⟨_, _, fun i hi => by simp [Nat.ne_of_lt hi], fun e he => by simp [Nat.ne_of_lt he],
      hw.congr fun e => ?_⟩
    constructor
    · rintro ⟨hu | ⟨hn, hpt⟩, h1, h2⟩
      · exact ⟨hu, h1, List.not_mem_nil⟩
      · cases e with | mk n pt =>
        simp only at hn; subst hn
        cases pt with
        | prin => exact absurd rfl h2
        | aux1 => simp [NodeKind.hasPort] at hpt
        | aux2 => simp [NodeKind.hasPort] at hpt
    · rintro ⟨hu, h1, _⟩
      exact ⟨Or.inl hu, h1, fun heq => Nat.ne_of_lt (hWF.unwired_active e hu).1 (congrArg Endpoint.node heq)⟩
  | cons p rest =>
    cases rest with
    | nil =>
      simp only [wireFanTree]
      have hpU : U p := hps p (by simp)
      have hne : src ≠ p := fun heq => hsrc_not_mem (heq ▸ by simp)
      have hw := ht.wire hWF hsrc hpU hne (hcompat p (by simp))
        (fun _ _ _ => (hps_nf p (by simp)).1)
        (fun hp hk _ => absurd hp ((hps_nf p (by simp)).2 hk))
        (fun _ hk _ => by rcases hsrc_k with ⟨h, _⟩ | h <;> rw [h] at hk <;> cases hk)
        (fun _ _ _ => not_D1Neg_of_kind (by
          rcases hsrc_k with ⟨h, h'⟩ | h
          · exact Or.inl ⟨h, by rw [h']; decide⟩
          · exact Or.inr (Or.inl h)))
      exact ⟨dp, ty, fun _ _ => rfl, fun _ _ => rfl, hw.congr fun e => by simp⟩
    | cons _ _ => simp at hlen

theorem PartialTyped.wireFanTree_bang {g : Net} {dp : NodeId → Bool} {ty : Endpoint → PortType}
    {U : Endpoint → Prop} (hWF : g.PartialWF U) (ht : PartialTyped g dp ty U)
    {src : Endpoint} {ps : List Endpoint} {A : EALType}
    (hsrc : U src) (hps : ∀ p ∈ ps, U p)
    (hsrc_not_mem : src ∉ ps) (hnd : ps.Nodup)
    (hsrc_ty : ty src = .d0 (.bang A))
    (hps_ty : ∀ p ∈ ps, (ty p).Compat (.d0 (.bang A)))
    (hps_nf : ∀ p ∈ ps, g.kindOf p.node ≠ .fan ∧ (g.kindOf p.node = .lam → p.port ≠ .aux1))
    (hsrc_k : (g.kindOf src.node = .lam ∧ src.port = .aux1) ∨ g.kindOf src.node = .fan) :
    ∃ dp' ty',
      (∀ i, i < g.nodes.length → dp' i = dp i) ∧
      (∀ e, e.node < g.nodes.length → ty' e = ty e) ∧
      PartialTyped (wireFanTree g src ps) dp' ty' (fun e => U e ∧ e ≠ src ∧ e ∉ ps) := by
  induction ps generalizing g dp ty U src with
  | nil =>
    exact ht.wireFanTree_le_one hWF hsrc hps hsrc_not_mem (by simp) (fun _ h => by cases h) hps_nf hsrc_k
  | cons p rest ih =>
    cases rest with
    | nil =>
      refine ht.wireFanTree_le_one hWF hsrc hps hsrc_not_mem (by simp) (fun q hq => ?_) hps_nf hsrc_k
      rw [hsrc_ty]; exact (hps_ty q hq).symm
    | cons p2 rest' =>
      simp only [wireFanTree]
      set f := g.nodes.length
      have hpU : U p := hps p (by simp)
      have hnd_cons := List.nodup_cons.mp hnd
      have ha_wf := hWF.alloc (k := .fan) (by decide)
      have ha_ty := ht.alloc_gen hWF (k := .fan) false (.d0 (.bang A)) (.d0 (.bang A)) (.d0 (.bang A))
        ⟨fun h _ => (by cases h), fun h _ => (by cases h), fun h _ => (by cases h),
         fun h _ => (by cases h), fun _ _ => ⟨A, rfl, rfl, rfl⟩, fun _ h => (by cases h)⟩
      let dp1 := fun i => if i = f then false else dp i
      let ty1 := fun e : Endpoint =>
        if e.node = f then match e.port with | .prin => PortType.d0 (.bang A) | .aux1 => .d0 (.bang A) | .aux2 => .d0 (.bang A)
        else ty e
      have hne_sf : src ≠ ⟨f, .prin⟩ := fun heq =>
        Nat.ne_of_lt (hWF.unwired_active src hsrc).1 (congrArg Endpoint.node heq)
      have hsrc_lt := (hWF.unwired_active src hsrc).1
      have hp_lt := (hWF.unwired_active p hpU).1
      have hw1_wf := ha_wf.wire (Or.inl hsrc) (Or.inr ⟨rfl, rfl⟩) hne_sf
      have hw1_ty : PartialTyped ((g.alloc .fan).1.wire src ⟨f, .prin⟩) dp1 ty1
          (fun e => (U e ∨ (e.node = f ∧ NodeKind.fan.hasPort e.port = true)) ∧ e ≠ src ∧ e ≠ ⟨f, .prin⟩) :=
        ha_ty.wire ha_wf (Or.inl hsrc) (Or.inr ⟨rfl, rfl⟩) hne_sf
          (by simp [f, Nat.ne_of_lt hsrc_lt, hsrc_ty]; exact PortType.Compat.refl _)
          (fun hp hk hd => by
            exfalso
            rw [kindOf_alloc_old g .fan hsrc_lt] at hk
            simp only [Nat.ne_of_lt hsrc_lt, ↓reduceIte] at hd
            obtain ⟨S, _, _, hl1, _⟩ := ht.lam_d1 src.node hsrc_lt hk hd
            have hsrc_eq : src = ⟨src.node, .aux1⟩ := by cases src; simp at hp; subst hp; rfl
            rw [hsrc_eq] at hsrc_ty; rw [hl1] at hsrc_ty; cases hsrc_ty)
          (fun hp _ _ => by cases hp)
          (fun _ hk _ => by
            rw [kindOf_alloc_old g .fan hsrc_lt] at hk
            rcases hsrc_k with ⟨h, _⟩ | h <;> rw [h] at hk <;> cases hk)
          (fun hp _ _ => by cases hp)
      have hne_fp : ⟨f, .aux1⟩ ≠ p := fun heq =>
        Nat.ne_of_lt hp_lt (congrArg Endpoint.node heq).symm
      have hf1U : (U ⟨f, .aux1⟩ ∨ (f = f ∧ NodeKind.fan.hasPort .aux1 = true)) ∧
          (⟨f, .aux1⟩ : Endpoint) ≠ src ∧ (⟨f, .aux1⟩ : Endpoint) ≠ ⟨f, .prin⟩ :=
        ⟨Or.inr ⟨rfl, rfl⟩, fun heq => Nat.ne_of_lt hsrc_lt (congrArg Endpoint.node heq).symm,
         by intro h; cases h⟩
      have hpU' : (U p ∨ (p.node = f ∧ NodeKind.fan.hasPort p.port = true)) ∧
          p ≠ src ∧ p ≠ ⟨f, .prin⟩ :=
        ⟨Or.inl hpU, fun heq => hsrc_not_mem (heq ▸ by simp),
         fun heq => Nat.ne_of_lt hp_lt (congrArg Endpoint.node heq)⟩
      have hw2_wf := hw1_wf.wire hf1U hpU' hne_fp
      have hw2_ty := hw1_ty.wire hw1_wf hf1U hpU' hne_fp
        (by simp [ty1, f, Nat.ne_of_lt hp_lt]; exact (hps_ty p (by simp)).symm)
        (fun _ hk _ => by rw [kindOf_wire, kindOf_alloc_new] at hk; cases hk)
        (fun hp hk _ => by
          rw [kindOf_wire, kindOf_alloc_old g .fan hp_lt] at hk
          exact absurd hp ((hps_nf p (by simp)).2 hk))
        (fun _ hk _ => by rw [kindOf_wire, kindOf_alloc_new] at hk; cases hk)
        (fun _ _ _ => not_D1Neg_of_kind (Or.inr (Or.inl (by rw [kindOf_wire, kindOf_alloc_new]))))
      obtain ⟨dp2, ty2, hdp2, hty2, hpt2⟩ := ih hw2_wf hw2_ty (src := ⟨f, .aux2⟩)
        (by
          refine ⟨⟨Or.inr ⟨rfl, rfl⟩, ?_, (by intro h; cases h)⟩, ⟨(by intro h; cases h), ?_⟩⟩
          · intro heq; exact Nat.ne_of_lt hsrc_lt (congrArg Endpoint.node heq).symm
          · intro heq; exact Nat.ne_of_lt hp_lt (congrArg Endpoint.node heq).symm)
        (fun q hq => by
          have hqU := hps q (by simp [hq]); have hqlt := (hWF.unwired_active q hqU).1
          refine ⟨⟨Or.inl hqU, fun heq => hsrc_not_mem (heq ▸ by simp [hq]),
            fun heq => Nat.ne_of_lt hqlt (congrArg Endpoint.node heq)⟩,
            fun heq => Nat.ne_of_lt hqlt (congrArg Endpoint.node heq),
            fun heq => hnd_cons.1 (heq ▸ hq)⟩)
        (fun hm => Nat.ne_of_lt (hWF.unwired_active ⟨f, .aux2⟩ (hps _ (by simp [hm]))).1 rfl)
        hnd_cons.2
        (by simp [ty1, f])
        (fun q hq => by
          have hqlt := (hWF.unwired_active q (hps q (by simp [hq]))).1
          simp [ty1, f, Nat.ne_of_lt hqlt]; exact hps_ty q (by simp [hq]))
        (fun q hq => by
          have hqlt := (hWF.unwired_active q (hps q (by simp [hq]))).1
          rw [kindOf_wire, kindOf_wire, kindOf_alloc_old g .fan hqlt]
          exact hps_nf q (by simp [hq]))
        (Or.inr (by rw [kindOf_wire, kindOf_wire, kindOf_alloc_new]))
      refine ⟨dp2, ty2, ?_, ?_, hpt2.congr fun e => ?_⟩
      · intro i hi
        rw [hdp2 i (by simp [wire_length, alloc_length]; omega)]
        simp [dp1, f, Nat.ne_of_lt hi]
      · intro e he
        rw [hty2 e (by simp [wire_length, alloc_length]; omega)]
        simp [ty1, f, Nat.ne_of_lt he]
      · constructor
        · rintro ⟨⟨⟨hu | ⟨hn, _⟩, hne_src, hne_fp⟩, hne_fa1, hne_p⟩, hne_fa2, hnot_rest⟩
          · exact ⟨hu, hne_src, by simp [hne_p, hnot_rest]⟩
          · cases e with | mk n pt =>
            simp only at hn; subst hn
            cases pt with
            | prin => exact absurd rfl hne_fp
            | aux1 => exact absurd rfl hne_fa1
            | aux2 => exact absurd rfl hne_fa2
        · rintro ⟨hu, hne_src, hnot_mem⟩
          have hlt := (hWF.unwired_active e hu).1
          refine ⟨⟨⟨Or.inl hu, hne_src, fun heq => Nat.ne_of_lt hlt (congrArg Endpoint.node heq)⟩,
            fun heq => Nat.ne_of_lt hlt (congrArg Endpoint.node heq),
            fun heq => hnot_mem (heq ▸ by simp)⟩,
            fun heq => Nat.ne_of_lt hlt (congrArg Endpoint.node heq),
            fun hm => hnot_mem (by simp [hm])⟩

theorem buildTerm_typed_affine {Γ : List SimpleType} {t : Term} {S : SimpleType}
    (haff : HasAffineType Γ t S) :
    ∀ {g : Net} {dp : NodeId → Bool} {ty : Endpoint → PortType}
      {parent : Endpoint} {occs : List (List Endpoint)} {extra : Endpoint → Prop}
      {ρ : Nat → Nat} {slotTy : Nat → PortType},
      (∀ i X, Γ[i]? = some X → ρ i < occs.length ∧ (slotTy (ρ i)).Compat (.d1 X)) →
      parent ∉ occs.flatten →
      ¬ extra parent →
      (∀ e ∈ occs.flatten, ¬ extra e) →
      occs.flatten.Nodup →
      g.PartialWF (fun e => e = parent ∨ e ∈ occs.flatten ∨ extra e) →
      PartialTyped g dp ty (fun e => e = parent ∨ e ∈ occs.flatten ∨ extra e) →
      (ty parent).Compat (.d1 S) →
      (g.kindOf parent.node ≠ .fan ∧ (g.kindOf parent.node = .lam → parent.port ≠ .aux1)) →
      (∀ e ∈ occs.flatten, g.kindOf e.node ≠ .fan ∧ (g.kindOf e.node = .lam → e.port ≠ .aux1)) →
      (∀ (k : Nat) (xs : List Endpoint) (e : Endpoint), occs[k]? = some xs → e ∈ xs → (ty e).Compat (slotTy k)) →
      let res := buildTerm g parent (t.rename ρ) occs
      ∃ dp' ty',
        (∀ i, i < g.nodes.length → dp' i = dp i) ∧
        (∀ e, e.node < g.nodes.length → ty' e = ty e) ∧
        PartialTyped res.1 dp' ty' (fun e => e ∈ res.2.flatten ∨ extra e) ∧
        (∀ (k : Nat) (xs : List Endpoint) (e : Endpoint), res.2[k]? = some xs → e ∈ xs → (ty' e).Compat (slotTy k)) := by
  induction haff with
  | var A =>
    intro g dp ty parent occs extra ρ slotTy hρ _ _ _ _ _ hty hpar _ _ hoccs
    simp only [Term.rename, buildTerm]
    have ⟨hρ0, hslot0⟩ := hρ 0 A rfl
    refine ⟨dp, ty, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
    · refine hty.congr fun e => ?_
      rw [mem_flatten_addOcc hρ0]; tauto
    · intro k xs e hget he
      rcases addOcc_getElem?_mem hget he with ⟨rfl, rfl⟩ | ⟨ys, hys, hmem⟩
      · exact hpar.trans hslot0.symm
      · exact hoccs k ys e hys hmem
  | @lam Γ b A B hbody ih =>
    intro g dp ty parent occs extra ρ slotTy hρ hp_nm hp_ne hoccs_ne hnd hWF hty hpar hp_nf hoccs_nf hoccs
    simp only [Term.rename, buildTerm]
    set l := g.nodes.length
    have halloc_wf := hWF.alloc (k := .lam) (by decide)
    have halloc_ty := hty.alloc_gen hWF (k := .lam) true (.d1 (.arr A B)) (.d1 A) (.d1 B)
      ⟨fun _ h => (by cases h), fun _ _ => ⟨A, B, rfl, rfl, rfl⟩,
       fun h _ => (by cases h), fun h _ => (by cases h), fun h _ => (by cases h), fun h _ => (by cases h)⟩
    let dp1 := fun i => if i = l then true else dp i
    let ty1 := fun e : Endpoint =>
      if e.node = l then match e.port with | .prin => PortType.d1 (.arr A B) | .aux1 => .d1 A | .aux2 => .d1 B
      else ty e
    have hp_lt := (hWF.unwired_active parent (Or.inl rfl)).1
    have hne_pl : parent ≠ ⟨l, .prin⟩ := fun heq =>
      Nat.ne_of_lt hp_lt (congrArg Endpoint.node heq)
    have hwire_wf := halloc_wf.wire (Or.inl (Or.inl rfl)) (Or.inr ⟨rfl, rfl⟩) hne_pl
    have hwire_ty : PartialTyped ((g.alloc .lam).1.wire parent ⟨l, .prin⟩) dp1 ty1
        (fun e => ((e = parent ∨ e ∈ occs.flatten ∨ extra e) ∨ (e.node = l ∧ NodeKind.lam.hasPort e.port = true)) ∧
          e ≠ parent ∧ e ≠ ⟨l, .prin⟩) :=
      halloc_ty.wire halloc_wf (Or.inl (Or.inl rfl)) (Or.inr ⟨rfl, rfl⟩) hne_pl
        (by simp [l, Nat.ne_of_lt hp_lt]; exact hpar)
        (fun _ _ _ => by simp [l, kindOf_alloc_new])
        (fun hp _ _ => by cases hp)
        (fun _ _ _ => not_D1Neg_of_kind (Or.inl ⟨by simp [l, kindOf_alloc_new], by simp⟩))
        (fun hp _ _ => by cases hp)
    let extra' : Endpoint → Prop := fun e => e = ⟨l, .aux1⟩ ∨ extra e
    have hU2 : ∀ e, ((e = parent ∨ e ∈ occs.flatten ∨ extra e) ∨ (e.node = l ∧ NodeKind.lam.hasPort e.port = true)) ∧
        e ≠ parent ∧ e ≠ ⟨l, .prin⟩ ↔ (e = ⟨l, .aux2⟩ ∨ e ∈ ([] :: occs).flatten ∨ extra' e) := by
      intro e; simp only [List.flatten_cons, List.nil_append, extra']
      constructor
      · rintro ⟨(rfl | hm | he) | ⟨hn, _⟩, hne1, hne2⟩
        · exact absurd rfl hne1
        · exact Or.inr (Or.inl hm)
        · exact Or.inr (Or.inr (Or.inr he))
        · cases e with | mk n pt =>
          simp only at hn; subst hn
          cases pt with
          | prin => exact absurd rfl hne2
          | aux1 => exact Or.inr (Or.inr (Or.inl rfl))
          | aux2 => exact Or.inl rfl
      · rintro (rfl | hm | rfl | he)
        · exact ⟨Or.inr ⟨rfl, rfl⟩, fun h => Nat.ne_of_lt hp_lt (congrArg Endpoint.node h).symm, by intro h; cases h⟩
        · have hlt := (hWF.unwired_active e (Or.inr (Or.inl hm))).1
          exact ⟨Or.inl (Or.inr (Or.inl hm)), fun h => hp_nm (h ▸ hm),
            fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h)⟩
        · exact ⟨Or.inr ⟨rfl, rfl⟩, fun h => Nat.ne_of_lt hp_lt (congrArg Endpoint.node h).symm, by intro h; cases h⟩
        · have hlt := (hWF.unwired_active e (Or.inr (Or.inr he))).1
          exact ⟨Or.inl (Or.inr (Or.inr he)), fun h => hp_ne (h ▸ he),
            fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h)⟩
    have hWF2 := hwire_wf.congr hU2
    have hty2 := hwire_ty.congr hU2
    have hl2_nm : ⟨l, .aux2⟩ ∉ ([] :: occs).flatten := by
      simp only [List.flatten_cons, List.nil_append]
      intro hm; exact Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inl hm))).1 rfl
    have hl2_ne : ¬ extra' ⟨l, .aux2⟩ := by
      rintro (h | he); cases h; exact Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inr he))).1 rfl
    have hoccs_ne' : ∀ e ∈ ([] :: occs).flatten, ¬ extra' e := by
      simp only [List.flatten_cons, List.nil_append]; intro e hm; rintro (rfl | he)
      · exact Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inl hm))).1 rfl
      · exact hoccs_ne e hm he
    let slotTy' : Nat → PortType := fun k => match k with | 0 => .d1 A | k' + 1 => slotTy k'
    have hρ' : ∀ i X, (A :: Γ)[i]? = some X → Term.liftRen ρ i < ([] :: occs).length ∧ (slotTy' (Term.liftRen ρ i)).Compat (.d1 X) := by
      intro i X hget
      cases i with
      | zero => simp at hget; subst hget; exact ⟨by simp [Term.liftRen], PortType.Compat.refl _⟩
      | succ i' =>
        simp only [List.getElem?_cons_succ] at hget
        have ⟨hlt, hc⟩ := hρ i' X hget
        exact ⟨by simp only [Term.liftRen, List.length_cons]; omega, by simpa [Term.liftRen, slotTy'] using hc⟩
    have hc_b : (b.rename (Term.liftRen ρ)).ClosedAt ([] :: occs).length := by
      apply Term.closedAt_rename hbody.closedAt
      intro i hi
      exact (hρ' i (A :: Γ)[i] (List.getElem?_eq_getElem hi)).1
    have hwf_rec := buildTerm_partialWF (extra := extra') hc_b hl2_nm hl2_ne hoccs_ne' (by simpa using hnd) hWF2
    have hnf_rec := buildTerm_occs_ne_fan ((g.alloc .lam).1.wire parent ⟨l, .prin⟩) ⟨l, .aux2⟩ (b.rename (Term.liftRen ρ)) ([] :: occs)
      ⟨by simp [l, wire_length, alloc_length], by simp [l, kindOf_alloc_new], fun _ h => by cases h⟩
      (fun e he => by
        simp only [List.flatten_cons, List.nil_append] at he
        have hlt := (hWF.unwired_active e (Or.inr (Or.inl he))).1
        exact ⟨by simp [wire_length, alloc_length]; exact Nat.lt_succ_of_lt hlt,
          by rw [kindOf_wire, kindOf_alloc_old g .lam hlt]; exact (hoccs_nf e he).1,
          fun hk => (hoccs_nf e he).2 (by rw [kindOf_wire, kindOf_alloc_old g .lam hlt] at hk; exact hk)⟩)
    have hty_rec := ih (extra := extra') (ρ := Term.liftRen ρ) (slotTy := slotTy') hρ'
      hl2_nm hl2_ne hoccs_ne' (by simpa using hnd) hWF2 hty2 (by simp [ty1, l]; exact PortType.Compat.refl _)
      ⟨by simp [l, kindOf_alloc_new], fun _ h => by cases h⟩
      (fun e he => by
        simp only [List.flatten_cons, List.nil_append] at he
        have hlt := (hWF.unwired_active e (Or.inr (Or.inl he))).1
        exact ⟨by rw [kindOf_wire, kindOf_alloc_old g .lam hlt]; exact (hoccs_nf e he).1,
          fun hk => (hoccs_nf e he).2 (by rw [kindOf_wire, kindOf_alloc_old g .lam hlt] at hk; exact hk)⟩)
      (fun k xs e hget he => by
        cases k with
        | zero => simp at hget; subst hget; cases he
        | succ k' =>
          simp only [List.getElem?_cons_succ] at hget
          have he_mem : e ∈ occs.flatten := List.mem_flatten.mpr ⟨xs, List.mem_of_getElem? hget, he⟩
          have hlt := (hWF.unwired_active e (Or.inr (Or.inl he_mem))).1
          simp [ty1, l, Nat.ne_of_lt hlt, slotTy']
          exact hoccs k' xs e hget he)
    simp only [alloc_snd]
    cases hbt : buildTerm ((g.alloc .lam).1.wire parent ⟨l, .prin⟩) ⟨l, .aux2⟩ (b.rename (Term.liftRen ρ)) ([] :: occs) with
    | mk g3 occs1 =>
      rw [hbt] at hwf_rec hty_rec hnf_rec
      rcases hwf_rec with ⟨hlen1, hnd1, hne1, hWF3⟩
      obtain ⟨dp3, ty3, hdp3, hty3, hpt3, hoccs3⟩ := hty_rec
      cases occs1 with
      | nil => simp at hlen1
      | cons varOccs occs2 =>
        have hvar_len : varOccs.length ≤ 1 := by
          have h1 := buildTerm_lam_varOccs_length g parent (b.rename (Term.liftRen ρ)) occs g3 varOccs occs2 hbt
          rw [h1, Term.varOccs_rename_liftRen_zero]
          exact hbody.varOccs_le_one 0
        simp only [List.flatten_cons] at hnd1 hne1 hWF3 hpt3
        have hnd_app := List.nodup_append.mp hnd1
        have hl1_nv : ⟨l, .aux1⟩ ∉ varOccs := fun hm => hne1 ⟨l, .aux1⟩ (List.mem_append_left _ hm) (Or.inl rfl)
        have hty3_l1 : ty3 ⟨l, .aux1⟩ = .d1 A := by
          rw [hty3 ⟨l, .aux1⟩ (by simp [l, wire_length, alloc_length])]; simp [ty1, l]
        obtain ⟨dp4, ty4, hdp4, hty4, hpt4⟩ := hpt3.wireFanTree_le_one hWF3 (src := ⟨l, .aux1⟩) (ps := varOccs)
          (Or.inr (Or.inl rfl)) (fun p hp => Or.inl (List.mem_append_left _ hp)) hl1_nv hvar_len
          (fun p hp => by rw [hty3_l1]; exact (hoccs3 0 varOccs p rfl hp).symm)
          (fun p hp => (hnf_rec p (by simp [hp])).2)
          (Or.inl ⟨by
                have hx := (buildTerm_extends_and_mem ((g.alloc .lam).1.wire parent ⟨l, .prin⟩) ⟨l, .aux2⟩
                  (b.rename (Term.liftRen ρ)) ([] :: occs)).1
                rw [hbt] at hx
                rw [hx.kind_old l (by simp [l, wire_length, alloc_length]), kindOf_wire, kindOf_alloc_new], rfl⟩)
        have hlen23 : g.nodes.length + 1 ≤ g3.nodes.length := by
          have := (buildTerm_extends_and_mem ((g.alloc .lam).1.wire parent ⟨l, .prin⟩) ⟨l, .aux2⟩
            (b.rename (Term.liftRen ρ)) ([] :: occs)).1.len_le
          rw [hbt] at this; simp only [wire_length, alloc_length] at this; exact this
        refine ⟨dp4, ty4, ?_, ?_, hpt4.congr fun e => ?_, ?_⟩
        · intro i hi
          rw [hdp4 i (by omega), hdp3 i (by simp [wire_length, alloc_length]; omega)]
          simp [dp1, l, Nat.ne_of_lt hi]
        · intro e he
          rw [hty4 e (by omega), hty3 e (by simp [wire_length, alloc_length]; omega)]
          simp [ty1, l, Nat.ne_of_lt he]
        · constructor
          · rintro ⟨hmem | (rfl | hex), hne_l1, hnot_v⟩
            · rcases List.mem_append.mp hmem with hv | ho
              · exact absurd hv hnot_v
              · exact Or.inl ho
            · exact absurd rfl hne_l1
            · exact Or.inr hex
          · rintro (ho | hex)
            · refine ⟨Or.inl (List.mem_append_right _ ho), ?_, ?_⟩
              · intro heq; subst heq; exact hne1 _ (List.mem_append_right _ ho) (Or.inl rfl)
              · intro hv; exact hnd_app.2.2 e hv e ho rfl
            · refine ⟨Or.inr (Or.inr hex), ?_, ?_⟩
              · intro heq; subst heq
                exact Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inr hex))).1 rfl
              · intro hv; exact hne1 e (List.mem_append_left _ hv) (Or.inr hex)
        · intro k xs e hget he
          have he3_mem : e ∈ occs2.flatten := List.mem_flatten.mpr ⟨xs, List.mem_of_getElem? hget, he⟩
          have he3_lt := (hWF3.unwired_active e (Or.inl (List.mem_append_right _ he3_mem))).1
          rw [hty4 e he3_lt]
          exact hoccs3 (k + 1) xs e hget he
  | @app Γ₁ Γ₂ f a A B hf ha ihf iha =>
    intro g dp ty parent occs extra ρ slotTy hρ hp_nm hp_ne hoccs_ne hnd hWF hty hpar hp_nf hoccs_nf hoccs
    have hshift_ren : (a.shift Γ₁.length 0).rename ρ = a.rename (fun i => ρ (i + Γ₁.length)) := by
      rw [Term.shift, Term.rename_rename]; congr 1
    simp only [Term.rename, hshift_ren, buildTerm]
    set ap := g.nodes.length
    have halloc_wf := hWF.alloc (k := .app) (by decide)
    have halloc_ty := hty.alloc_gen hWF (k := .app) true (.d1 (.arr A B)) (.d1 B) (.d1 A)
      ⟨fun h _ => (by cases h), fun h _ => (by cases h), fun _ h => (by cases h),
       fun _ _ => ⟨A, B, rfl, rfl, rfl⟩, fun h _ => (by cases h), fun h _ => (by cases h)⟩
    let dp1 := fun i => if i = ap then true else dp i
    let ty1 := fun e : Endpoint =>
      if e.node = ap then match e.port with | .prin => PortType.d1 (.arr A B) | .aux1 => .d1 B | .aux2 => .d1 A
      else ty e
    have hp_lt := (hWF.unwired_active parent (Or.inl rfl)).1
    have hne_pap : parent ≠ ⟨ap, .aux1⟩ := fun heq => Nat.ne_of_lt hp_lt (congrArg Endpoint.node heq)
    have hwire_wf := halloc_wf.wire (Or.inl (Or.inl rfl)) (Or.inr ⟨rfl, rfl⟩) hne_pap
    have hwire_ty : PartialTyped ((g.alloc .app).1.wire parent ⟨ap, .aux1⟩) dp1 ty1
        (fun e => ((e = parent ∨ e ∈ occs.flatten ∨ extra e) ∨ (e.node = ap ∧ NodeKind.app.hasPort e.port = true)) ∧
          e ≠ parent ∧ e ≠ ⟨ap, .aux1⟩) :=
      halloc_ty.wire halloc_wf (Or.inl (Or.inl rfl)) (Or.inr ⟨rfl, rfl⟩) hne_pap
        (by simp [ap, Nat.ne_of_lt hp_lt]; exact hpar)
        (fun _ _ _ => by simp [ap, kindOf_alloc_new])
        (fun _ hk _ => by simp [ap, kindOf_alloc_new] at hk)
        (fun _ _ _ => not_D1Neg_of_kind (Or.inr (Or.inr ⟨by simp [ap, kindOf_alloc_new], rfl⟩)))
        (fun _ _ hd => by simp [ap] at hd)
    let extra_f : Endpoint → Prop := fun e => e = ⟨ap, .aux2⟩ ∨ extra e
    have hU2 : ∀ e, ((e = parent ∨ e ∈ occs.flatten ∨ extra e) ∨ (e.node = ap ∧ NodeKind.app.hasPort e.port = true)) ∧
        e ≠ parent ∧ e ≠ ⟨ap, .aux1⟩ ↔ (e = ⟨ap, .prin⟩ ∨ e ∈ occs.flatten ∨ extra_f e) := by
      intro e; simp only [extra_f]
      constructor
      · rintro ⟨(rfl | hm | he) | ⟨hn, _⟩, hne1, hne2⟩
        · exact absurd rfl hne1
        · exact Or.inr (Or.inl hm)
        · exact Or.inr (Or.inr (Or.inr he))
        · cases e with | mk n pt =>
          simp only at hn; subst hn
          cases pt with
          | prin => exact Or.inl rfl
          | aux1 => exact absurd rfl hne2
          | aux2 => exact Or.inr (Or.inr (Or.inl rfl))
      · rintro (rfl | hm | rfl | he)
        · exact ⟨Or.inr ⟨rfl, rfl⟩, fun h => Nat.ne_of_lt hp_lt (congrArg Endpoint.node h).symm, by intro h; cases h⟩
        · have hlt := (hWF.unwired_active e (Or.inr (Or.inl hm))).1
          exact ⟨Or.inl (Or.inr (Or.inl hm)), fun h => hp_nm (h ▸ hm),
            fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h)⟩
        · exact ⟨Or.inr ⟨rfl, rfl⟩, fun h => Nat.ne_of_lt hp_lt (congrArg Endpoint.node h).symm, by intro h; cases h⟩
        · have hlt := (hWF.unwired_active e (Or.inr (Or.inr he))).1
          exact ⟨Or.inl (Or.inr (Or.inr he)), fun h => hp_ne (h ▸ he),
            fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h)⟩
    have hWF2 := hwire_wf.congr hU2
    have hty2 := hwire_ty.congr hU2
    have hap0_nm : ⟨ap, .prin⟩ ∉ occs.flatten := fun hm =>
      Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inl hm))).1 rfl
    have hap0_ne : ¬ extra_f ⟨ap, .prin⟩ := by
      rintro (h | he); cases h; exact Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inr he))).1 rfl
    have hoccs_nef : ∀ e ∈ occs.flatten, ¬ extra_f e := by
      intro e hm; rintro (rfl | he)
      · exact Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inl hm))).1 rfl
      · exact hoccs_ne e hm he
    have hρ1 : ∀ i X, Γ₁[i]? = some X → ρ i < occs.length ∧ (slotTy (ρ i)).Compat (.d1 X) := by
      intro i X hget
      have hi : i < Γ₁.length := (List.getElem?_eq_some_iff.mp hget).1
      exact hρ i X (by rw [List.getElem?_append_left hi]; exact hget)
    have hc_f : (f.rename ρ).ClosedAt occs.length :=
      Term.closedAt_rename hf.closedAt (fun i hi => (hρ1 i Γ₁[i] (List.getElem?_eq_getElem hi)).1)
    have hwf_f := buildTerm_partialWF (extra := extra_f) hc_f hap0_nm hap0_ne hoccs_nef hnd hWF2
    have hnf_f := buildTerm_occs_ne_fan ((g.alloc .app).1.wire parent ⟨ap, .aux1⟩) ⟨ap, .prin⟩ (f.rename ρ) occs
      ⟨by simp [ap, wire_length, alloc_length], by simp [ap, kindOf_alloc_new], fun h => by simp [ap, kindOf_alloc_new] at h⟩
      (fun e he => by
        have hlt := (hWF.unwired_active e (Or.inr (Or.inl he))).1
        exact ⟨by simp [wire_length, alloc_length]; exact Nat.lt_succ_of_lt hlt,
          by rw [kindOf_wire, kindOf_alloc_old g .app hlt]; exact (hoccs_nf e he).1,
          fun hk => (hoccs_nf e he).2 (by rw [kindOf_wire, kindOf_alloc_old g .app hlt] at hk; exact hk)⟩)
    have hty_f := ihf (extra := extra_f) (ρ := ρ) (slotTy := slotTy) hρ1 hap0_nm hap0_ne hoccs_nef
      hnd hWF2 hty2 (by simp [ty1, ap]; exact PortType.Compat.refl _)
      ⟨by simp [ap, kindOf_alloc_new], fun h => by simp [ap, kindOf_alloc_new] at h⟩
      (fun e he => by
        have hlt := (hWF.unwired_active e (Or.inr (Or.inl he))).1
        exact ⟨by rw [kindOf_wire, kindOf_alloc_old g .app hlt]; exact (hoccs_nf e he).1,
          fun hk => (hoccs_nf e he).2 (by rw [kindOf_wire, kindOf_alloc_old g .app hlt] at hk; exact hk)⟩)
      (fun k xs e hget he => by
        have he_mem : e ∈ occs.flatten := List.mem_flatten.mpr ⟨xs, List.mem_of_getElem? hget, he⟩
        have hlt := (hWF.unwired_active e (Or.inr (Or.inl he_mem))).1
        simp [ty1, ap, Nat.ne_of_lt hlt]; exact hoccs k xs e hget he)
    have hext23 := (buildTerm_extends_and_mem ((g.alloc .app).1.wire parent ⟨ap, .aux1⟩) ⟨ap, .prin⟩ (f.rename ρ) occs).1
    simp only [alloc_snd]
    cases hbf : buildTerm ((g.alloc .app).1.wire parent ⟨ap, .aux1⟩) ⟨ap, .prin⟩ (f.rename ρ) occs with
    | mk g3 occs1 =>
      rw [hbf] at hwf_f hty_f hnf_f hext23
      rcases hwf_f with ⟨hlen1, hnd1, hne1, hWF3⟩
      obtain ⟨dp3, ty3, hdp3, hty3, hpt3, hoccs3⟩ := hty_f
      have hap2_nm : ⟨ap, .aux2⟩ ∉ occs1.flatten := fun hm => hne1 ⟨ap, .aux2⟩ hm (Or.inl rfl)
      have hap2_ne : ¬ extra ⟨ap, .aux2⟩ := fun he =>
        Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inr he))).1 rfl
      have hoccs1_ne : ∀ e ∈ occs1.flatten, ¬ extra e := fun e hm he => hne1 e hm (Or.inr he)
      have hU3 : ∀ e, (e ∈ occs1.flatten ∨ extra_f e) ↔ (e = ⟨ap, .aux2⟩ ∨ e ∈ occs1.flatten ∨ extra e) := by
        intro e; simp only [extra_f]; tauto
      have hρ2 : ∀ i X, Γ₂[i]? = some X → ρ (i + Γ₁.length) < occs1.length ∧ (slotTy (ρ (i + Γ₁.length))).Compat (.d1 X) := by
        intro i X hget
        have h1 := hρ (i + Γ₁.length) X (by
          rw [List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel]; exact hget)
        exact ⟨hlen1 ▸ h1.1, h1.2⟩
      have hty3_ap2 : ty3 ⟨ap, .aux2⟩ = .d1 A := by
        rw [hty3 ⟨ap, .aux2⟩ (by simp [ap, wire_length, alloc_length])]; simp [ty1, ap]
      have hap_k3 : g3.kindOf ap = .app := by
        rw [hext23.kind_old ap (by simp [ap, wire_length, alloc_length]), kindOf_wire, kindOf_alloc_new]
      obtain ⟨dp4, ty4, hdp4, hty4, hpt4, hoccs4⟩ := iha (extra := extra) (ρ := fun i => ρ (i + Γ₁.length))
        (slotTy := slotTy) hρ2 hap2_nm hap2_ne hoccs1_ne hnd1 (hWF3.congr hU3) (hpt3.congr hU3)
        (by rw [hty3_ap2]; exact PortType.Compat.refl _)
        ⟨by rw [hap_k3]; decide, fun h => by rw [hap_k3] at h; cases h⟩
        (fun e he => (hnf_f e he).2) hoccs3
      have hlen23 : g.nodes.length + 1 ≤ g3.nodes.length := by
        have := hext23.len_le; simp only [wire_length, alloc_length] at this; exact this
      refine ⟨dp4, ty4, ?_, ?_, hpt4, hoccs4⟩
      · intro i hi
        rw [hdp4 i (by dsimp only; omega), hdp3 i (by simp [wire_length, alloc_length]; omega)]
        simp [dp1, ap, Nat.ne_of_lt hi]
      · intro e he
        rw [hty4 e (by dsimp only; omega), hty3 e (by simp [wire_length, alloc_length]; omega)]
        simp [ty1, ap, Nat.ne_of_lt he]
  | @struct Γ Δ t B ρ' ht htype _ ih =>
    intro g dp ty parent occs extra ρ slotTy hρ hp_nm hp_ne hoccs_ne hnd hWF hty hpar hp_nf hoccs_nf hoccs
    rw [Term.rename_rename]
    exact ih (ρ := fun i => ρ (ρ' i)) (slotTy := slotTy)
      (fun i X hget => hρ (ρ' i) X (htype i X hget))
      hp_nm hp_ne hoccs_ne hnd hWF hty hpar hp_nf hoccs_nf hoccs

theorem buildTerm_typed_eal1 {Γ : List EALType} {t : Term} {A : EALType}
    (heal : HasAffineBoxType Γ t A) :
    ∀ {g : Net} {dp : NodeId → Bool} {ty : Endpoint → PortType}
      {parent : Endpoint} {occs : List (List Endpoint)} {extra : Endpoint → Prop}
      {ρ : Nat → Nat} {slotTy : Nat → PortType},
      (∀ i X, Γ[i]? = some X → ρ i < occs.length ∧ slotTy (ρ i) = .d0 X) →
      parent ∉ occs.flatten →
      ¬ extra parent →
      (∀ e ∈ occs.flatten, ¬ extra e) →
      occs.flatten.Nodup →
      g.PartialWF (fun e => e = parent ∨ e ∈ occs.flatten ∨ extra e) →
      PartialTyped g dp ty (fun e => e = parent ∨ e ∈ occs.flatten ∨ extra e) →
      ty parent = .d0 A →
      (g.kindOf parent.node ≠ .fan ∧ (g.kindOf parent.node = .lam → parent.port ≠ .aux1)) →
      (∀ e ∈ occs.flatten, g.kindOf e.node ≠ .fan ∧ (g.kindOf e.node = .lam → e.port ≠ .aux1)) →
      (∀ (k : Nat) (xs : List Endpoint) (e : Endpoint), occs[k]? = some xs → e ∈ xs → (ty e).Compat (slotTy k)) →
      let res := buildTerm g parent (t.rename ρ) occs
      ∃ dp' ty',
        (∀ i, i < g.nodes.length → dp' i = dp i) ∧
        (∀ e, e.node < g.nodes.length → ty' e = ty e) ∧
        PartialTyped res.1 dp' ty' (fun e => e ∈ res.2.flatten ∨ extra e) ∧
        (∀ (k : Nat) (xs : List Endpoint) (e : Endpoint), res.2[k]? = some xs → e ∈ xs → (ty' e).Compat (slotTy k)) := by
  induction heal with
  | var A =>
    intro g dp ty parent occs extra ρ slotTy hρ _ _ _ _ _ hty hpar _ _ hoccs
    simp only [Term.rename, buildTerm]
    have ⟨hρ0, hslot0⟩ := hρ 0 A rfl
    refine ⟨dp, ty, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
    · refine hty.congr fun e => ?_
      rw [mem_flatten_addOcc hρ0]; tauto
    · intro k xs e hget he
      rcases addOcc_getElem?_mem hget he with ⟨rfl, rfl⟩ | ⟨ys, hys, hmem⟩
      · rw [hpar, hslot0]; exact PortType.Compat.refl _
      · exact hoccs k ys e hys hmem
  | @lam Γ b A B hbody ih =>
    intro g dp ty parent occs extra ρ slotTy hρ hp_nm hp_ne hoccs_ne hnd hWF hty hpar hp_nf hoccs_nf hoccs
    simp only [Term.rename, buildTerm]
    set l := g.nodes.length
    have halloc_wf := hWF.alloc (k := .lam) (by decide)
    have halloc_ty := hty.alloc_gen hWF (k := .lam) false (.d0 (.arr A B)) (.d0 A) (.d0 B)
      ⟨fun _ _ => ⟨A, B, rfl, rfl, rfl⟩, fun _ h => (by cases h),
       fun h _ => (by cases h), fun h _ => (by cases h), fun h _ => (by cases h), fun h _ => (by cases h)⟩
    let dp1 := fun i => if i = l then false else dp i
    let ty1 := fun e : Endpoint =>
      if e.node = l then match e.port with | .prin => PortType.d0 (.arr A B) | .aux1 => .d0 A | .aux2 => .d0 B
      else ty e
    have hp_lt := (hWF.unwired_active parent (Or.inl rfl)).1
    have hne_pl : parent ≠ ⟨l, .prin⟩ := fun heq => Nat.ne_of_lt hp_lt (congrArg Endpoint.node heq)
    have hwire_wf := halloc_wf.wire (Or.inl (Or.inl rfl)) (Or.inr ⟨rfl, rfl⟩) hne_pl
    have hwire_ty : PartialTyped ((g.alloc .lam).1.wire parent ⟨l, .prin⟩) dp1 ty1
        (fun e => ((e = parent ∨ e ∈ occs.flatten ∨ extra e) ∨ (e.node = l ∧ NodeKind.lam.hasPort e.port = true)) ∧
          e ≠ parent ∧ e ≠ ⟨l, .prin⟩) :=
      halloc_ty.wire halloc_wf (Or.inl (Or.inl rfl)) (Or.inr ⟨rfl, rfl⟩) hne_pl
        (by simp [l, Nat.ne_of_lt hp_lt, hpar]; exact PortType.Compat.refl _)
        (fun _ _ _ => by simp [l, kindOf_alloc_new])
        (fun hp _ _ => by cases hp)
        (fun _ _ _ => not_D1Neg_of_kind (Or.inl ⟨by simp [l, kindOf_alloc_new], by simp⟩))
        (fun hp _ _ => by cases hp)
    let extra' : Endpoint → Prop := fun e => e = ⟨l, .aux1⟩ ∨ extra e
    have hU2 : ∀ e, ((e = parent ∨ e ∈ occs.flatten ∨ extra e) ∨ (e.node = l ∧ NodeKind.lam.hasPort e.port = true)) ∧
        e ≠ parent ∧ e ≠ ⟨l, .prin⟩ ↔ (e = ⟨l, .aux2⟩ ∨ e ∈ ([] :: occs).flatten ∨ extra' e) := by
      intro e; simp only [List.flatten_cons, List.nil_append, extra']
      constructor
      · rintro ⟨(rfl | hm | he) | ⟨hn, _⟩, hne1, hne2⟩
        · exact absurd rfl hne1
        · exact Or.inr (Or.inl hm)
        · exact Or.inr (Or.inr (Or.inr he))
        · cases e with | mk n pt =>
          simp only at hn; subst hn
          cases pt with
          | prin => exact absurd rfl hne2
          | aux1 => exact Or.inr (Or.inr (Or.inl rfl))
          | aux2 => exact Or.inl rfl
      · rintro (rfl | hm | rfl | he)
        · exact ⟨Or.inr ⟨rfl, rfl⟩, fun h => Nat.ne_of_lt hp_lt (congrArg Endpoint.node h).symm, by intro h; cases h⟩
        · have hlt := (hWF.unwired_active e (Or.inr (Or.inl hm))).1
          exact ⟨Or.inl (Or.inr (Or.inl hm)), fun h => hp_nm (h ▸ hm),
            fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h)⟩
        · exact ⟨Or.inr ⟨rfl, rfl⟩, fun h => Nat.ne_of_lt hp_lt (congrArg Endpoint.node h).symm, by intro h; cases h⟩
        · have hlt := (hWF.unwired_active e (Or.inr (Or.inr he))).1
          exact ⟨Or.inl (Or.inr (Or.inr he)), fun h => hp_ne (h ▸ he),
            fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h)⟩
    have hWF2 := hwire_wf.congr hU2
    have hty2 := hwire_ty.congr hU2
    have hl2_nm : ⟨l, .aux2⟩ ∉ ([] :: occs).flatten := by
      simp only [List.flatten_cons, List.nil_append]
      intro hm; exact Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inl hm))).1 rfl
    have hl2_ne : ¬ extra' ⟨l, .aux2⟩ := by
      rintro (h | he); cases h; exact Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inr he))).1 rfl
    have hoccs_ne' : ∀ e ∈ ([] :: occs).flatten, ¬ extra' e := by
      simp only [List.flatten_cons, List.nil_append]; intro e hm; rintro (rfl | he)
      · exact Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inl hm))).1 rfl
      · exact hoccs_ne e hm he
    let slotTy' : Nat → PortType := fun k => match k with | 0 => .d0 A | k' + 1 => slotTy k'
    have hρ' : ∀ i X, (A :: Γ)[i]? = some X → Term.liftRen ρ i < ([] :: occs).length ∧ slotTy' (Term.liftRen ρ i) = .d0 X := by
      intro i X hget
      cases i with
      | zero => simp at hget; subst hget; exact ⟨by simp [Term.liftRen], rfl⟩
      | succ i' =>
        simp only [List.getElem?_cons_succ] at hget
        have ⟨hlt, hc⟩ := hρ i' X hget
        exact ⟨by simp only [Term.liftRen, List.length_cons]; omega, by simpa [Term.liftRen, slotTy'] using hc⟩
    have hc_b : (b.rename (Term.liftRen ρ)).ClosedAt ([] :: occs).length := by
      apply Term.closedAt_rename hbody.closedAt
      intro i hi
      exact (hρ' i (A :: Γ)[i] (List.getElem?_eq_getElem hi)).1
    have hwf_rec := buildTerm_partialWF (extra := extra') hc_b hl2_nm hl2_ne hoccs_ne' (by simpa using hnd) hWF2
    have hnf_rec := buildTerm_occs_ne_fan ((g.alloc .lam).1.wire parent ⟨l, .prin⟩) ⟨l, .aux2⟩
      (b.rename (Term.liftRen ρ)) ([] :: occs)
      ⟨by simp [l, wire_length, alloc_length], by simp [l, kindOf_alloc_new], fun _ h => by cases h⟩
      (fun e he => by
        simp only [List.flatten_cons, List.nil_append] at he
        have hlt := (hWF.unwired_active e (Or.inr (Or.inl he))).1
        exact ⟨by simp [wire_length, alloc_length]; exact Nat.lt_succ_of_lt hlt,
          by rw [kindOf_wire, kindOf_alloc_old g .lam hlt]; exact (hoccs_nf e he).1,
          fun hk => (hoccs_nf e he).2 (by rw [kindOf_wire, kindOf_alloc_old g .lam hlt] at hk; exact hk)⟩)
    have hty_rec := ih (extra := extra') (ρ := Term.liftRen ρ) (slotTy := slotTy') hρ'
      hl2_nm hl2_ne hoccs_ne' (by simpa using hnd) hWF2 hty2 (by simp [ty1, l])
      ⟨by simp [l, kindOf_alloc_new], fun _ h => by cases h⟩
      (fun e he => by
        simp only [List.flatten_cons, List.nil_append] at he
        have hlt := (hWF.unwired_active e (Or.inr (Or.inl he))).1
        exact ⟨by rw [kindOf_wire, kindOf_alloc_old g .lam hlt]; exact (hoccs_nf e he).1,
          fun hk => (hoccs_nf e he).2 (by rw [kindOf_wire, kindOf_alloc_old g .lam hlt] at hk; exact hk)⟩)
      (fun k xs e hget he => by
        cases k with
        | zero => simp at hget; subst hget; cases he
        | succ k' =>
          simp only [List.getElem?_cons_succ] at hget
          have he_mem : e ∈ occs.flatten := List.mem_flatten.mpr ⟨xs, List.mem_of_getElem? hget, he⟩
          have hlt := (hWF.unwired_active e (Or.inr (Or.inl he_mem))).1
          simp [ty1, l, Nat.ne_of_lt hlt, slotTy']
          exact hoccs k' xs e hget he)
    simp only [alloc_snd]
    cases hbt : buildTerm ((g.alloc .lam).1.wire parent ⟨l, .prin⟩) ⟨l, .aux2⟩ (b.rename (Term.liftRen ρ)) ([] :: occs) with
    | mk g3 occs1 =>
      rw [hbt] at hwf_rec hty_rec hnf_rec
      rcases hwf_rec with ⟨hlen1, hnd1, hne1, hWF3⟩
      obtain ⟨dp3, ty3, hdp3, hty3, hpt3, hoccs3⟩ := hty_rec
      cases occs1 with
      | nil => simp at hlen1
      | cons varOccs occs2 =>
        simp only [List.flatten_cons] at hnd1 hne1 hWF3 hpt3
        have hnd_app := List.nodup_append.mp hnd1
        have hl1_nv : ⟨l, .aux1⟩ ∉ varOccs := fun hm => hne1 ⟨l, .aux1⟩ (List.mem_append_left _ hm) (Or.inl rfl)
        have hty3_l1 : ty3 ⟨l, .aux1⟩ = .d0 A := by
          rw [hty3 ⟨l, .aux1⟩ (by simp [l, wire_length, alloc_length])]; simp [ty1, l]
        have hft_ex : ∃ dp4 ty4,
            (∀ i, i < g3.nodes.length → dp4 i = dp3 i) ∧
            (∀ e, e.node < g3.nodes.length → ty4 e = ty3 e) ∧
            PartialTyped (wireFanTree g3 ⟨l, .aux1⟩ varOccs) dp4 ty4
              (fun e => (e ∈ varOccs ++ occs2.flatten ∨ extra' e) ∧ e ≠ ⟨l, .aux1⟩ ∧ e ∉ varOccs) := by
          cases hA : A with
          | bang X =>
            rw [hA] at hty3_l1
            exact hpt3.wireFanTree_bang hWF3 (src := ⟨l, .aux1⟩) (ps := varOccs) (A := X)
              (Or.inr (Or.inl rfl)) (fun p hp => Or.inl (List.mem_append_left _ hp)) hl1_nv hnd_app.1
              hty3_l1 (fun p hp => by have h := hoccs3 0 varOccs p rfl hp; simpa [slotTy', hA] using h)
              (fun p hp => (hnf_rec p (by simp [hp])).2)
              (Or.inl ⟨by
                have hx := (buildTerm_extends_and_mem ((g.alloc .lam).1.wire parent ⟨l, .prin⟩) ⟨l, .aux2⟩
                  (b.rename (Term.liftRen ρ)) ([] :: occs)).1
                rw [hbt] at hx
                rw [hx.kind_old l (by simp [l, wire_length, alloc_length]), kindOf_wire, kindOf_alloc_new], rfl⟩)
          | base _ =>
            have hvar_len : varOccs.length ≤ 1 := by
              have h1 := buildTerm_lam_varOccs_length g parent (b.rename (Term.liftRen ρ)) occs g3 varOccs occs2 hbt
              rw [h1, Term.varOccs_rename_liftRen_zero]
              exact hbody.varOccs_le_one_of_not_bang 0 (fun X h => by simp [hA] at h)
            exact hpt3.wireFanTree_le_one hWF3 (src := ⟨l, .aux1⟩) (ps := varOccs)
              (Or.inr (Or.inl rfl)) (fun p hp => Or.inl (List.mem_append_left _ hp)) hl1_nv hvar_len
              (fun p hp => by rw [hty3_l1]; exact (hoccs3 0 varOccs p rfl hp).symm)
              (fun p hp => (hnf_rec p (by simp [hp])).2)
              (Or.inl ⟨by
                have hx := (buildTerm_extends_and_mem ((g.alloc .lam).1.wire parent ⟨l, .prin⟩) ⟨l, .aux2⟩
                  (b.rename (Term.liftRen ρ)) ([] :: occs)).1
                rw [hbt] at hx
                rw [hx.kind_old l (by simp [l, wire_length, alloc_length]), kindOf_wire, kindOf_alloc_new], rfl⟩)
          | arr _ _ =>
            have hvar_len : varOccs.length ≤ 1 := by
              have h1 := buildTerm_lam_varOccs_length g parent (b.rename (Term.liftRen ρ)) occs g3 varOccs occs2 hbt
              rw [h1, Term.varOccs_rename_liftRen_zero]
              exact hbody.varOccs_le_one_of_not_bang 0 (fun X h => by simp [hA] at h)
            exact hpt3.wireFanTree_le_one hWF3 (src := ⟨l, .aux1⟩) (ps := varOccs)
              (Or.inr (Or.inl rfl)) (fun p hp => Or.inl (List.mem_append_left _ hp)) hl1_nv hvar_len
              (fun p hp => by rw [hty3_l1]; exact (hoccs3 0 varOccs p rfl hp).symm)
              (fun p hp => (hnf_rec p (by simp [hp])).2)
              (Or.inl ⟨by
                have hx := (buildTerm_extends_and_mem ((g.alloc .lam).1.wire parent ⟨l, .prin⟩) ⟨l, .aux2⟩
                  (b.rename (Term.liftRen ρ)) ([] :: occs)).1
                rw [hbt] at hx
                rw [hx.kind_old l (by simp [l, wire_length, alloc_length]), kindOf_wire, kindOf_alloc_new], rfl⟩)
        obtain ⟨dp4, ty4, hdp4, hty4, hpt4⟩ := hft_ex
        have hlen23 : g.nodes.length + 1 ≤ g3.nodes.length := by
          have := (buildTerm_extends_and_mem ((g.alloc .lam).1.wire parent ⟨l, .prin⟩) ⟨l, .aux2⟩
            (b.rename (Term.liftRen ρ)) ([] :: occs)).1.len_le
          rw [hbt] at this; simp only [wire_length, alloc_length] at this; exact this
        refine ⟨dp4, ty4, ?_, ?_, hpt4.congr fun e => ?_, ?_⟩
        · intro i hi
          rw [hdp4 i (by omega), hdp3 i (by simp [wire_length, alloc_length]; omega)]
          simp [dp1, l, Nat.ne_of_lt hi]
        · intro e he
          rw [hty4 e (by omega), hty3 e (by simp [wire_length, alloc_length]; omega)]
          simp [ty1, l, Nat.ne_of_lt he]
        · constructor
          · rintro ⟨hmem | (rfl | hex), hne_l1, hnot_v⟩
            · rcases List.mem_append.mp hmem with hv | ho
              · exact absurd hv hnot_v
              · exact Or.inl ho
            · exact absurd rfl hne_l1
            · exact Or.inr hex
          · rintro (ho | hex)
            · refine ⟨Or.inl (List.mem_append_right _ ho), ?_, ?_⟩
              · intro heq; subst heq; exact hne1 _ (List.mem_append_right _ ho) (Or.inl rfl)
              · intro hv; exact hnd_app.2.2 e hv e ho rfl
            · refine ⟨Or.inr (Or.inr hex), ?_, ?_⟩
              · intro heq; subst heq
                exact Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inr hex))).1 rfl
              · intro hv; exact hne1 e (List.mem_append_left _ hv) (Or.inr hex)
        · intro k xs e hget he
          have he3_mem : e ∈ occs2.flatten := List.mem_flatten.mpr ⟨xs, List.mem_of_getElem? hget, he⟩
          have he3_lt := (hWF3.unwired_active e (Or.inl (List.mem_append_right _ he3_mem))).1
          rw [hty4 e he3_lt]
          exact hoccs3 (k + 1) xs e hget he
  | @app Γ₁ Γ₂ f a A B hf ha ihf iha =>
    intro g dp ty parent occs extra ρ slotTy hρ hp_nm hp_ne hoccs_ne hnd hWF hty hpar hp_nf hoccs_nf hoccs
    have hshift_ren : (a.shift Γ₁.length 0).rename ρ = a.rename (fun i => ρ (i + Γ₁.length)) := by
      rw [Term.shift, Term.rename_rename]; congr 1
    simp only [Term.rename, hshift_ren, buildTerm]
    set ap := g.nodes.length
    have halloc_wf := hWF.alloc (k := .app) (by decide)
    have halloc_ty := hty.alloc_gen hWF (k := .app) false (.d0 (.arr A B)) (.d0 B) (.d0 A)
      ⟨fun h _ => (by cases h), fun h _ => (by cases h), fun _ _ => ⟨A, B, rfl, rfl, rfl⟩,
       fun _ h => (by cases h), fun h _ => (by cases h), fun h _ => (by cases h)⟩
    let dp1 := fun i => if i = ap then false else dp i
    let ty1 := fun e : Endpoint =>
      if e.node = ap then match e.port with | .prin => PortType.d0 (.arr A B) | .aux1 => .d0 B | .aux2 => .d0 A
      else ty e
    have hp_lt := (hWF.unwired_active parent (Or.inl rfl)).1
    have hne_pap : parent ≠ ⟨ap, .aux1⟩ := fun heq => Nat.ne_of_lt hp_lt (congrArg Endpoint.node heq)
    have hwire_wf := halloc_wf.wire (Or.inl (Or.inl rfl)) (Or.inr ⟨rfl, rfl⟩) hne_pap
    have hwire_ty : PartialTyped ((g.alloc .app).1.wire parent ⟨ap, .aux1⟩) dp1 ty1
        (fun e => ((e = parent ∨ e ∈ occs.flatten ∨ extra e) ∨ (e.node = ap ∧ NodeKind.app.hasPort e.port = true)) ∧
          e ≠ parent ∧ e ≠ ⟨ap, .aux1⟩) :=
      halloc_ty.wire halloc_wf (Or.inl (Or.inl rfl)) (Or.inr ⟨rfl, rfl⟩) hne_pap
        (by simp [ap, Nat.ne_of_lt hp_lt, hpar]; exact PortType.Compat.refl _)
        (fun _ _ _ => by simp [ap, kindOf_alloc_new])
        (fun _ hk _ => by simp [ap, kindOf_alloc_new] at hk)
        (fun _ _ _ => not_D1Neg_of_kind (Or.inr (Or.inr ⟨by simp [ap, kindOf_alloc_new], rfl⟩)))
        (fun _ _ _ ⟨hd1, hc⟩ => by
          have hd0 : dp parent.node = true := by simpa [dp1, ap, Nat.ne_of_lt hp_lt] using hd1
          rcases hc with ⟨hk, hp⟩ | ⟨hk, hp⟩
          · rw [kindOf_alloc_old g .app hp_lt] at hk
            obtain ⟨S, T, _, _, h2⟩ := hty.lam_d1 parent.node hp_lt hk hd0
            cases parent with | mk n pt =>
            simp only at hp; subst hp; simp only at h2; rw [h2] at hpar; cases hpar
          · rw [kindOf_alloc_old g .app hp_lt] at hk
            obtain ⟨S, T, h0, _, h2⟩ := hty.app_d1 parent.node hp_lt hk hd0
            cases parent with | mk n pt =>
            cases pt with
            | prin => simp only at h0; rw [h0] at hpar; cases hpar
            | aux1 => exact absurd rfl hp
            | aux2 => simp only at h2; rw [h2] at hpar; cases hpar)
    let extra_f : Endpoint → Prop := fun e => e = ⟨ap, .aux2⟩ ∨ extra e
    have hU2 : ∀ e, ((e = parent ∨ e ∈ occs.flatten ∨ extra e) ∨ (e.node = ap ∧ NodeKind.app.hasPort e.port = true)) ∧
        e ≠ parent ∧ e ≠ ⟨ap, .aux1⟩ ↔ (e = ⟨ap, .prin⟩ ∨ e ∈ occs.flatten ∨ extra_f e) := by
      intro e; simp only [extra_f]
      constructor
      · rintro ⟨(rfl | hm | he) | ⟨hn, _⟩, hne1, hne2⟩
        · exact absurd rfl hne1
        · exact Or.inr (Or.inl hm)
        · exact Or.inr (Or.inr (Or.inr he))
        · cases e with | mk n pt =>
          simp only at hn; subst hn
          cases pt with
          | prin => exact Or.inl rfl
          | aux1 => exact absurd rfl hne2
          | aux2 => exact Or.inr (Or.inr (Or.inl rfl))
      · rintro (rfl | hm | rfl | he)
        · exact ⟨Or.inr ⟨rfl, rfl⟩, fun h => Nat.ne_of_lt hp_lt (congrArg Endpoint.node h).symm, by intro h; cases h⟩
        · have hlt := (hWF.unwired_active e (Or.inr (Or.inl hm))).1
          exact ⟨Or.inl (Or.inr (Or.inl hm)), fun h => hp_nm (h ▸ hm),
            fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h)⟩
        · exact ⟨Or.inr ⟨rfl, rfl⟩, fun h => Nat.ne_of_lt hp_lt (congrArg Endpoint.node h).symm, by intro h; cases h⟩
        · have hlt := (hWF.unwired_active e (Or.inr (Or.inr he))).1
          exact ⟨Or.inl (Or.inr (Or.inr he)), fun h => hp_ne (h ▸ he),
            fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h)⟩
    have hWF2 := hwire_wf.congr hU2
    have hty2 := hwire_ty.congr hU2
    have hap0_nm : ⟨ap, .prin⟩ ∉ occs.flatten := fun hm =>
      Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inl hm))).1 rfl
    have hap0_ne : ¬ extra_f ⟨ap, .prin⟩ := by
      rintro (h | he); cases h; exact Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inr he))).1 rfl
    have hoccs_nef : ∀ e ∈ occs.flatten, ¬ extra_f e := by
      intro e hm; rintro (rfl | he)
      · exact Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inl hm))).1 rfl
      · exact hoccs_ne e hm he
    have hρ1 : ∀ i X, Γ₁[i]? = some X → ρ i < occs.length ∧ slotTy (ρ i) = .d0 X := by
      intro i X hget
      have hi : i < Γ₁.length := (List.getElem?_eq_some_iff.mp hget).1
      exact hρ i X (by rw [List.getElem?_append_left hi]; exact hget)
    have hc_f : (f.rename ρ).ClosedAt occs.length :=
      Term.closedAt_rename hf.closedAt (fun i hi => (hρ1 i Γ₁[i] (List.getElem?_eq_getElem hi)).1)
    have hwf_f := buildTerm_partialWF (extra := extra_f) hc_f hap0_nm hap0_ne hoccs_nef hnd hWF2
    have hnf_f := buildTerm_occs_ne_fan ((g.alloc .app).1.wire parent ⟨ap, .aux1⟩) ⟨ap, .prin⟩ (f.rename ρ) occs
      ⟨by simp [ap, wire_length, alloc_length], by simp [ap, kindOf_alloc_new], fun h => by simp [ap, kindOf_alloc_new] at h⟩
      (fun e he => by
        have hlt := (hWF.unwired_active e (Or.inr (Or.inl he))).1
        exact ⟨by simp [wire_length, alloc_length]; exact Nat.lt_succ_of_lt hlt,
          by rw [kindOf_wire, kindOf_alloc_old g .app hlt]; exact (hoccs_nf e he).1,
          fun hk => (hoccs_nf e he).2 (by rw [kindOf_wire, kindOf_alloc_old g .app hlt] at hk; exact hk)⟩)
    have hty_f := ihf (extra := extra_f) (ρ := ρ) (slotTy := slotTy) hρ1 hap0_nm hap0_ne hoccs_nef
      hnd hWF2 hty2 (by simp [ty1, ap])
      ⟨by simp [ap, kindOf_alloc_new], fun h => by simp [ap, kindOf_alloc_new] at h⟩
      (fun e he => by
        have hlt := (hWF.unwired_active e (Or.inr (Or.inl he))).1
        exact ⟨by rw [kindOf_wire, kindOf_alloc_old g .app hlt]; exact (hoccs_nf e he).1,
          fun hk => (hoccs_nf e he).2 (by rw [kindOf_wire, kindOf_alloc_old g .app hlt] at hk; exact hk)⟩)
      (fun k xs e hget he => by
        have he_mem : e ∈ occs.flatten := List.mem_flatten.mpr ⟨xs, List.mem_of_getElem? hget, he⟩
        have hlt := (hWF.unwired_active e (Or.inr (Or.inl he_mem))).1
        simp [ty1, ap, Nat.ne_of_lt hlt]; exact hoccs k xs e hget he)
    have hext23 := (buildTerm_extends_and_mem ((g.alloc .app).1.wire parent ⟨ap, .aux1⟩) ⟨ap, .prin⟩ (f.rename ρ) occs).1
    simp only [alloc_snd]
    cases hbf : buildTerm ((g.alloc .app).1.wire parent ⟨ap, .aux1⟩) ⟨ap, .prin⟩ (f.rename ρ) occs with
    | mk g3 occs1 =>
      rw [hbf] at hwf_f hty_f hnf_f hext23
      rcases hwf_f with ⟨hlen1, hnd1, hne1, hWF3⟩
      obtain ⟨dp3, ty3, hdp3, hty3, hpt3, hoccs3⟩ := hty_f
      have hap2_nm : ⟨ap, .aux2⟩ ∉ occs1.flatten := fun hm => hne1 ⟨ap, .aux2⟩ hm (Or.inl rfl)
      have hap2_ne : ¬ extra ⟨ap, .aux2⟩ := fun he =>
        Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inr he))).1 rfl
      have hoccs1_ne : ∀ e ∈ occs1.flatten, ¬ extra e := fun e hm he => hne1 e hm (Or.inr he)
      have hU3 : ∀ e, (e ∈ occs1.flatten ∨ extra_f e) ↔ (e = ⟨ap, .aux2⟩ ∨ e ∈ occs1.flatten ∨ extra e) := by
        intro e; simp only [extra_f]; tauto
      have hρ2 : ∀ i X, Γ₂[i]? = some X → ρ (i + Γ₁.length) < occs1.length ∧ slotTy (ρ (i + Γ₁.length)) = .d0 X := by
        intro i X hget
        have h1 := hρ (i + Γ₁.length) X (by
          rw [List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel]; exact hget)
        exact ⟨hlen1 ▸ h1.1, h1.2⟩
      have hty3_ap2 : ty3 ⟨ap, .aux2⟩ = .d0 A := by
        rw [hty3 ⟨ap, .aux2⟩ (by simp [ap, wire_length, alloc_length])]; simp [ty1, ap]
      have hap_k3 : g3.kindOf ap = .app := by
        rw [hext23.kind_old ap (by simp [ap, wire_length, alloc_length]), kindOf_wire, kindOf_alloc_new]
      obtain ⟨dp4, ty4, hdp4, hty4, hpt4, hoccs4⟩ := iha (extra := extra) (ρ := fun i => ρ (i + Γ₁.length))
        (slotTy := slotTy) hρ2 hap2_nm hap2_ne hoccs1_ne hnd1 (hWF3.congr hU3) (hpt3.congr hU3)
        hty3_ap2
        ⟨by rw [hap_k3]; decide, fun h => by rw [hap_k3] at h; cases h⟩
        (fun e he => (hnf_f e he).2) hoccs3
      have hlen23 : g.nodes.length + 1 ≤ g3.nodes.length := by
        have := hext23.len_le; simp only [wire_length, alloc_length] at this; exact this
      refine ⟨dp4, ty4, ?_, ?_, hpt4, hoccs4⟩
      · intro i hi
        rw [hdp4 i (by dsimp only; omega), hdp3 i (by simp [wire_length, alloc_length]; omega)]
        simp [dp1, ap, Nat.ne_of_lt hi]
      · intro e he
        rw [hty4 e (by dsimp only; omega), hty3 e (by simp [wire_length, alloc_length]; omega)]
        simp [ty1, ap, Nat.ne_of_lt he]
  | @prom Γ t B haff =>
    intro g dp ty parent occs extra ρ slotTy hρ hp_nm hp_ne hoccs_ne hnd hWF hty hpar hp_nf hoccs_nf hoccs
    exact buildTerm_typed_affine haff
      (fun i X hget => by
        have hmap : (Γ.map fun A => EALType.bang A.toEAL)[i]? = some (.bang X.toEAL) := by
          rw [List.getElem?_map, hget]; rfl
        have ⟨hlt, heq⟩ := hρ i (.bang X.toEAL) hmap
        exact ⟨hlt, by rw [heq]; rfl⟩)
      hp_nm hp_ne hoccs_ne hnd hWF hty (by rw [hpar]; rfl) hp_nf hoccs_nf hoccs
  | @struct Γ Δ t B ρ' ht htype _ ih =>
    intro g dp ty parent occs extra ρ slotTy hρ hp_nm hp_ne hoccs_ne hnd hWF hty hpar hp_nf hoccs_nf hoccs
    rw [Term.rename_rename]
    exact ih (ρ := fun i => ρ (ρ' i)) (slotTy := slotTy)
      (fun i X hget => hρ (ρ' i) X (htype i X hget))
      hp_nm hp_ne hoccs_ne hnd hWF hty hpar hp_nf hoccs_nf hoccs

/-- Every closed `EAL₁`-typable term compiles to an `EAL1Typed` net (with zero depth-1 fans and
no fan wired to any depth-1 `lam`'s `aux1`). -/
theorem termToNet_typed {t : Term} {A : EALType} (h : HasAffineBoxType [] t A) :
    ∃ dp ty, EAL1Typed (termToNet t) (fun _ => true) dp ty ∧
      (∀ f, f < (termToNet t).nodes.length → (termToNet t).kindOf f = .fan → dp f = false) ∧
      (∀ l, l < (termToNet t).nodes.length → (termToNet t).kindOf l = .lam → dp l = true →
        (termToNet t).kindOf ((termToNet t).get ⟨l, .aux1⟩).node ≠ .fan) ∧
      (∀ a, a < (termToNet t).nodes.length → (termToNet t).kindOf a = .app → dp a = false →
        ¬ D1Neg (termToNet t) dp ((termToNet t).get ⟨a, .aux1⟩)) := by
  unfold termToNet
  let g0 : Net := { nodes := [{ kind := .root }] }
  have hWF0 : g0.PartialWF (fun e => e = ⟨0, .prin⟩ ∨ e ∈ ([] : List (List Endpoint)).flatten ∨ False) :=
    partialWF_init.congr fun e => by simp
  have hty0 : PartialTyped g0 (fun _ => false) (fun _ => .d0 A)
      (fun e => e = ⟨0, .prin⟩ ∨ e ∈ ([] : List (List Endpoint)).flatten ∨ False) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he hnu
      rcases he with ⟨hlt, hp⟩; simp [g0] at hlt
      cases e with | mk n pt =>
      have : n = 0 := by omega
      subst this; cases pt with
      | prin => exact absurd (Or.inl rfl) hnu
      | aux1 => simp [g0, kindOf, getNode, NodeKind.hasPort] at hp
      | aux2 => simp [g0, kindOf, getNode, NodeKind.hasPort] at hp
    · intro i hi hk _
      simp [g0] at hi
      have hi0 : i = 0 := by omega
      subst hi0; simp [g0, kindOf, getNode] at hk
    · intro i hi hk _
      simp [g0] at hi
      have hi0 : i = 0 := by omega
      subst hi0; simp [g0, kindOf, getNode] at hk
    · intro i hi hk _
      simp [g0] at hi
      have hi0 : i = 0 := by omega
      subst hi0; simp [g0, kindOf, getNode] at hk
    · intro i hi hk _
      simp [g0] at hi
      have hi0 : i = 0 := by omega
      subst hi0; simp [g0, kindOf, getNode] at hk
    · intro i hi hk _
      simp [g0] at hi
      have hi0 : i = 0 := by omega
      subst hi0; simp [g0, kindOf, getNode] at hk
    · intro i hi hk _
      simp [g0] at hi
      have hi0 : i = 0 := by omega
      subst hi0; simp [g0, kindOf, getNode] at hk
    · intro i hi hk _ _
      simp [g0] at hi
      have hi0 : i = 0 := by omega
      subst hi0; simp [g0, kindOf, getNode] at hk
    · intro i hi hk _ _
      simp [g0] at hi
      have hi0 : i = 0 := by omega
      subst hi0; simp [g0, kindOf, getNode] at hk
  have hren_id : t.rename id = t := Term.rename_id t
  have hres := buildTerm_typed_eal1 h (g := g0) (dp := fun _ => false) (ty := fun _ => .d0 A)
    (parent := ⟨0, .prin⟩) (occs := []) (extra := fun _ => False) (ρ := id) (slotTy := fun _ => .d0 A)
    (fun _ _ hg => by simp at hg) (by simp) (by simp) (by simp) (by simp) hWF0 hty0 rfl
    ⟨by simp [g0, kindOf, getNode], fun h => by simp [g0, kindOf, getNode] at h⟩
    (fun _ h => by simp at h)
    (fun _ _ _ hg => by simp at hg)
  rw [hren_id] at hres
  obtain ⟨dp', ty', _, _, hpt', _⟩ := hres
  have hlen := buildTerm_occs_length g0 ⟨0, .prin⟩ t []
  have heq : (buildTerm g0 ⟨0, .prin⟩ t []).2 = [] := List.eq_nil_of_length_eq_zero hlen
  have hpt_final : PartialTyped (buildTerm g0 ⟨0, .prin⟩ t []).1 dp' ty' (fun _ => False) :=
    hpt'.congr fun e => by simp [heq]
  refine ⟨dp', ty', hpt_final.toEAL1Typed, fun f hlt hk => ?_, fun l hlt hk hd => ?_,
    fun a hlt hk hd => hpt_final.app_d0_res a hlt hk hd (by simp)⟩
  · cases hd : dp' f with
    | false => rfl
    | true => exact False.elim (hpt_final.no_fan_d1 f hlt hk hd)
  · exact hpt_final.d1_lam_no_fan l hlt hk hd (by simp)

end EAL1
end LambdaEval
