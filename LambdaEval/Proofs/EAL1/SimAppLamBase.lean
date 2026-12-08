import LambdaEval.Proofs.EAL1.SimFanApp

/-!
# Shared Infrastructure for `@-λ` β-Contraction (`SimAppLamBase`)

Provides:
1. Simultaneous de Bruijn substitution `substEnv` on `LTerm` and its interaction with
   `addLabel`, `shift`, and `substLBeta`.
2. Unconditional `RBReach` uniqueness (`RBReach.eq_of_map_snd_eq` and `RBReach.cb_nodup_erase`):
   in any `WellFormed` `PolNet`, two `RBReach` paths ending at the same endpoint with the same
   boolean branch stack `cs.map Prod.snd` are identical, so `(eraseBinders cb).Nodup` holds.
3. Readback size & occurrence lemmas (`LReadbackIn.erase_size_eq`, `LReadbackIn.size_eq_of_balanced`,
   `LReadbackIn.size_le_of_rbSub`, `LReadbackIn.occurs_of_rbSub`, `LReadbackIn.addLabel`,
   `split_last_marker`), yielding `d0_lam_acyclic`, `d0_app_acyclic`, `no_self_same_stack`,
   `no_mention_acc`, `no_mention_fw`, and `balanced_transport`.
4. Binder-stack prepending and fan-stack framing for `LReadbackIn` (`LReadbackIn.prepend_and_frame`).
-/

namespace LambdaEval
namespace EAL1

open Net

/-! ## Section 1: Simultaneous Substitution `substEnv` on `LTerm` -/

namespace AL

/-- Variable lookup in a simultaneous binder environment `σ : List (Option LTerm)`:
each `none` entry is a surviving binder (incrementing `kept`), while each `some s` entry
is an eliminated binder substituted by `(s.shift kept 0).addLabel lv`. -/
def substVar (kept : Nat) : List (Option LTerm) → Label → Nat → LTerm
  | [], lv, k => .var lv (kept + k)
  | none :: _, lv, 0 => .var lv kept
  | some s :: _, lv, 0 => (s.shift kept 0).addLabel lv
  | none :: rest, lv, k + 1 => substVar (kept + 1) rest lv k
  | some _ :: rest, lv, k + 1 => substVar kept rest lv k

/-- Simultaneous substitution of eliminated binders across an `LTerm`. -/
def substEnv (σ : List (Option LTerm)) : LTerm → LTerm
  | .var lv k => substVar 0 σ lv k
  | .lam lv b => .lam lv (substEnv (none :: σ) b)
  | .app lv f a => .app lv (substEnv σ f) (substEnv σ a)

theorem shift_zero (c : Nat) (t : LTerm) : t.shift 0 c = t := by
  have h : Term.shiftRen 0 c = id := by
    funext k; simp [Term.shiftRen]
  unfold LTerm.shift
  rw [h]
  induction t with
  | var _ _ => rfl
  | lam _ b ih =>
    simp only [LTerm.rename]
    have hlift : Term.liftRen id = id := by
      funext k; cases k <;> rfl
    rw [hlift, ih]
  | app _ f a ihf iha => simp [LTerm.rename, ihf, iha]

theorem shift_add_zero (d₁ d₂ : Nat) (t : LTerm) :
    (t.shift d₂ 0).shift d₁ 0 = t.shift (d₁ + d₂) 0 := by
  simp only [LTerm.shift, LTerm.rename_comp]
  apply LTerm.rename_ext; intro n
  simp [Term.shiftRen]; omega

theorem substVar_shift_add (kept d : Nat) (σ : List (Option LTerm)) (lv : Label) (k : Nat) :
    substVar (kept + d) σ lv k = (substVar kept σ lv k).shift d 0 := by
  induction σ generalizing kept k with
  | nil =>
    simp only [substVar, LTerm.shift, LTerm.rename, Term.shiftRen]
    simp; omega
  | cons hd tl ih =>
    cases hd with
    | none =>
      cases k with
      | zero =>
        simp only [substVar, LTerm.shift, LTerm.rename, Term.shiftRen]
        simp
      | succ k' =>
        simp only [substVar]
        rw [show kept + d + 1 = (kept + 1) + d by omega]
        exact ih (kept + 1) k'
    | some s =>
      cases k with
      | zero =>
        simp only [substVar, LTerm.shift_addLabel]
        congr 1
        rw [shift_add_zero, Nat.add_comm]
      | succ k' =>
        exact ih kept k'

theorem substVar_replicate_none (kept j : Nat) (σ : List (Option LTerm)) (lv : Label) (k : Nat) :
    substVar kept (List.replicate j none ++ σ) lv k =
      if k < j then .var lv (kept + k)
      else substVar (kept + j) σ lv (k - j) := by
  induction j generalizing kept k with
  | zero => simp
  | succ j ih =>
    simp only [List.replicate_succ, List.cons_append]
    cases k with
    | zero => simp [substVar]
    | succ k' =>
      simp only [substVar]
      rw [ih (kept + 1) k']
      by_cases hk : k' < j
      · have hk1 : k' + 1 < j + 1 := by omega
        simp [hk, hk1]; omega
      · have hk1 : ¬ (k' + 1 < j + 1) := by omega
        simp [hk, hk1, show kept + 1 + j = kept + (j + 1) by omega]

theorem substEnv_nil (t : LTerm) : substEnv [] t = t := by
  suffices ∀ j (t : LTerm), substEnv (List.replicate j none) t = t by
    exact this 0 t
  intro j t
  induction t generalizing j with
  | var lv k =>
    simp only [substEnv]
    have h := substVar_replicate_none 0 j [] lv k
    rw [List.append_nil] at h
    rw [h]
    by_cases hk : k < j
    · simp [hk]
    · simp [hk, substVar]; omega
  | lam lv b ih =>
    simp only [substEnv]
    congr 1
    exact ih (j + 1)
  | app lv f a ihf iha =>
    simp [substEnv, ihf j, iha j]

theorem substEnv_addLabel (σ : List (Option LTerm)) (α : Label) (t : LTerm) :
    substEnv σ (t.addLabel α) = (substEnv σ t).addLabel α := by
  cases t with
  | var lv k =>
    simp only [LTerm.addLabel, substEnv]
    suffices ∀ kept σ k, substVar kept σ (α ++ lv) k = (substVar kept σ lv k).addLabel α from
      this 0 σ k
    intro kept σ
    induction σ generalizing kept with
    | nil => intro k; simp [substVar, LTerm.addLabel]
    | cons hd tl ih =>
      intro k
      cases hd with
      | none =>
        cases k with
        | zero => rfl
        | succ k' => exact ih (kept + 1) k'
      | some s =>
        cases k with
        | zero => simp [substVar, LTerm.addLabel_addLabel]
        | succ k' => exact ih kept k'
  | lam lv b => rfl
  | app lv f a => rfl

theorem substEnv_shift_replicate (j : Nat) (σ : List (Option LTerm)) (d : Nat) (t : LTerm) :
    substEnv (List.replicate (j + d) none ++ σ) (t.shift d j) =
      (substEnv (List.replicate j none ++ σ) t).shift d j := by
  induction t generalizing j with
  | var lv k =>
    simp only [LTerm.shift, LTerm.rename, Term.shiftRen, substEnv]
    rw [substVar_replicate_none 0 j σ lv k]
    by_cases hk : k < j
    · simp only [hk, ↓reduceIte, Nat.zero_add]
      rw [substVar_replicate_none 0 (j + d) σ lv k]
      have hk' : k < j + d := by omega
      simp [hk, hk', LTerm.rename, Term.shiftRen]
    · simp only [hk, ↓reduceIte, Nat.zero_add]
      rw [substVar_replicate_none 0 (j + d) σ lv (k + d)]
      have hk' : ¬ (k + d < j + d) := by omega
      simp only [hk', ↓reduceIte, Nat.zero_add, show k + d - (j + d) = k - j by omega]
      -- Need `substVar (j + d) σ lv (k - j) = (substVar j σ lv (k - j)).shift d j`
      suffices ∀ (m : Nat) (σ : List (Option LTerm)) (r : Nat),
          j ≤ m → substVar (m + d) σ lv r = (substVar m σ lv r).shift d j by
        exact this j σ (k - j) (Nat.le_refl j)
      intro m σ
      induction σ generalizing m with
      | nil =>
        intro r hm
        simp only [substVar, LTerm.shift, LTerm.rename, Term.shiftRen]
        have : ¬ (m + r < j) := by omega
        simp [this]; omega
      | cons hd tl ih =>
        intro r hm
        cases hd with
        | none =>
          cases r with
          | zero =>
            simp only [substVar, LTerm.shift, LTerm.rename, Term.shiftRen]
            have : ¬ (m < j) := by omega
            simp [this]
          | succ r' =>
            simp only [substVar]
            rw [show m + d + 1 = (m + 1) + d by omega]
            exact ih (m + 1) r' (by omega)
        | some s =>
          cases r with
          | zero =>
            simp only [substVar, LTerm.shift_addLabel]
            congr 1
            -- `(s.shift m 0).shift d j = s.shift (m + d) 0` when `j ≤ m`
            simp only [LTerm.shift, LTerm.rename_comp]
            apply LTerm.rename_ext; intro n
            simp only [Function.comp_apply, Term.shiftRen]
            have : ¬ (n + m < j) := by omega
            simp [this]; omega
          | succ r' =>
            exact ih m r' hm
  | lam lv b ih =>
    simp only [LTerm.shift, LTerm.rename, substEnv]
    congr 1
    have hlift : Term.liftRen (Term.shiftRen d j) = Term.shiftRen d (j + 1) := by
      funext k; cases k with
      | zero => simp [Term.liftRen, Term.shiftRen]
      | succ r =>
        simp only [Term.liftRen, Term.shiftRen]
        by_cases hr : r < j
        · simp [hr, show r + 1 < j + 1 by omega]
        · simp [hr, show ¬ (r + 1 < j + 1) by omega]; omega
    rw [hlift]
    have h := ih (j + 1)
    rw [show j + 1 + d = (j + d) + 1 by omega] at h
    simpa only [LTerm.shift, List.replicate_succ, List.cons_append] using h
  | app lv f a ihf iha =>
    simp only [LTerm.shift, LTerm.rename, substEnv]
    exact congrArg₂ (LTerm.app lv) (ihf j) (iha j)

theorem substEnv_substLBeta_replicate (j : Nat) (σ : List (Option LTerm)) (b arg : LTerm) :
    substEnv (List.replicate j none ++ σ) (b.substLBeta j (arg.shift j 0)) =
      substEnv (List.replicate j none ++ some (substEnv σ arg) :: σ) b := by
  induction b generalizing j with
  | var lv k =>
    simp only [LTerm.substLBeta, substEnv]
    rw [substVar_replicate_none 0 j (some (substEnv σ arg) :: σ) lv k]
    by_cases h1 : k < j
    · simp only [h1, ↓reduceIte, substEnv, Nat.zero_add]
      rw [substVar_replicate_none 0 j σ lv k]
      simp [h1]
    · by_cases h2 : k = j
      · subst h2
        simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, substVar, Nat.zero_add]
        rw [substEnv_addLabel]
        congr 1
        have h := substEnv_shift_replicate 0 σ k arg
        simpa only [Nat.zero_add, List.replicate_zero, List.nil_append] using h
      · have hgt : j < k := by omega
        simp only [h1, h2, ↓reduceIte, substEnv, Nat.zero_add]
        rw [substVar_replicate_none 0 j σ lv (k - 1)]
        have h3 : ¬ (k - 1 < j) := by omega
        simp only [h3, ↓reduceIte, Nat.zero_add]
        obtain ⟨r, hr⟩ : ∃ r, k - j = r + 1 := ⟨k - j - 1, by omega⟩
        rw [hr, show k - 1 - j = r by omega]
        rfl
  | lam lv body ih =>
    simp only [LTerm.substLBeta, substEnv]
    congr 1
    have hsh : (arg.shift j 0).shift 1 0 = arg.shift (j + 1) 0 := by
      rw [shift_add_zero, Nat.add_comm]
    rw [hsh]
    simpa only [List.replicate_succ, List.cons_append] using ih (j + 1)
  | app lv f a ihf iha =>
    simp [LTerm.substLBeta, substEnv, ihf j, iha j]

theorem substEnv_substLBeta_zero (σ : List (Option LTerm)) (b arg : LTerm) :
    substEnv σ (b.substLBeta 0 arg) = substEnv (some (substEnv σ arg) :: σ) b := by
  have h := substEnv_substLBeta_replicate 0 σ b arg
  simpa only [List.replicate_zero, List.nil_append, shift_zero] using h

end AL

/-! ## Section 2: Unconditional `RBReach` Uniqueness & `cb_nodup_erase` -/

/-- In any well-formed polarized net, two `RBReach` paths ending at the same endpoint with
the same boolean branch stack `cs.map Prod.snd` are identical (same `acc`, `cs`, `cb`, `inFn`). -/
theorem RBReach.eq_of_map_snd_eq {g : Net} {d : NodeId → Bool}
    {color : NodeId → Nat} {wlab : Endpoint → Label}
    (hWF : g.WellFormed) (_hpol : PolNet g d)
    {e : Endpoint} {acc₁ cs₁ cb₁ inFn₁ acc₂ cs₂ cb₂ inFn₂}
    (h1 : RBReach g color wlab e acc₁ cs₁ cb₁ inFn₁)
    (h2 : RBReach g color wlab e acc₂ cs₂ cb₂ inFn₂)
    (hbs : cs₁.map Prod.snd = cs₂.map Prod.snd) :
    acc₁ = acc₂ ∧ cs₁ = cs₂ ∧ cb₁ = cb₂ ∧ inFn₁ = inFn₂ := by
  have get_inj : ∀ {x y : Endpoint}, g.Active x → g.Active y → g.get x = g.get y → x = y := by
    intro x y hx hy h; rw [← hWF.symm x hx, h, hWF.symm y hy]
  have rootA : g.Active ⟨0, .prin⟩ := ⟨hWF.root_pos, by simp [hWF.root_kind, NodeKind.hasPort]⟩
  have actK : ∀ {n : NodeId} {k : NodeKind}, g.kindOf n = k →
      (k = .lam ∨ k = .app ∨ k = .fan) → ∀ p : Port, g.Active ⟨n, p⟩ := by
    intro n k hk hk' p
    refine ⟨hWF.active_of_kindOf_ne_dead (by rw [hk]; rcases hk' with rfl | rfl | rfl <;> decide), ?_⟩
    rw [hk]; rcases hk' with rfl | rfl | rfl <;> cases p <;> rfl
  induction h1 generalizing acc₂ cs₂ cb₂ inFn₂ with
  | refl =>
    generalize he : g.get ⟨0, .prin⟩ = e at h2
    cases h2 with
    | refl => exact ⟨rfl, rfl, rfl, rfl⟩
    | lam_prin _ hk _ =>
      have := get_inj (actK hk (Or.inl rfl) _) rootA he.symm
      simp at this
    | app_fn _ hk _ =>
      have := get_inj (actK hk (Or.inr (Or.inl rfl)) _) rootA he.symm
      simp only [Endpoint.mk.injEq, and_true] at this
      rw [this, hWF.root_kind] at hk; cases hk
    | app_arg _ hk _ =>
      have := get_inj (actK hk (Or.inr (Or.inl rfl)) _) rootA he.symm
      simp at this
    | fan_aux1 _ hk _ _ =>
      have := get_inj (actK hk (Or.inr (Or.inr rfl)) _) rootA he.symm
      simp only [Endpoint.mk.injEq, and_true] at this
      rw [this, hWF.root_kind] at hk; cases hk
    | fan_aux2 _ hk _ _ =>
      have := get_inj (actK hk (Or.inr (Or.inr rfl)) _) rootA he.symm
      simp only [Endpoint.mk.injEq, and_true] at this
      rw [this, hWF.root_kind] at hk; cases hk
    | fan_prin_false _ hk _ _ =>
      have := get_inj (actK hk (Or.inr (Or.inr rfl)) _) rootA he.symm
      simp at this
    | fan_prin_true _ hk _ _ =>
      have := get_inj (actK hk (Or.inr (Or.inr rfl)) _) rootA he.symm
      simp at this
  | @lam_prin e1 acc1 cs1 cb1 inFn1 _ hk1 hp1 ih =>
    generalize he : g.get ⟨e1.node, .aux2⟩ = e at h2
    cases h2 with
    | refl =>
      have := get_inj rootA (actK hk1 (Or.inl rfl) _) he.symm; simp at this
    | @lam_prin e2 acc2 cs2 cb2 inFn2 h2' hk2 hp2 =>
      have hnd := get_inj (actK hk2 (Or.inl rfl) _) (actK hk1 (Or.inl rfl) _) he.symm
      simp only [Endpoint.mk.injEq, and_true] at hnd
      have heq : e2 = e1 := by
        obtain ⟨n1, p1⟩ := e1; obtain ⟨n2, p2⟩ := e2
        simp only at hnd hp1 hp2; subst hnd hp1 hp2; rfl
      subst heq
      obtain ⟨_, rfl, rfl, _⟩ := ih h2' hbs
      exact ⟨rfl, rfl, rfl, rfl⟩
    | app_fn _ hk2 _ =>
      have := get_inj (actK hk2 (Or.inr (Or.inl rfl)) _) (actK hk1 (Or.inl rfl) _) he.symm; simp at this
    | app_arg _ hk2 _ =>
      have := get_inj (actK hk2 (Or.inr (Or.inl rfl)) _) (actK hk1 (Or.inl rfl) _) he.symm
      simp only [Endpoint.mk.injEq, and_true] at this; rw [this, hk1] at hk2; cases hk2
    | fan_aux1 _ hk2 _ _ =>
      have := get_inj (actK hk2 (Or.inr (Or.inr rfl)) _) (actK hk1 (Or.inl rfl) _) he.symm; simp at this
    | fan_aux2 _ hk2 _ _ =>
      have := get_inj (actK hk2 (Or.inr (Or.inr rfl)) _) (actK hk1 (Or.inl rfl) _) he.symm; simp at this
    | fan_prin_false _ hk2 _ _ =>
      have := get_inj (actK hk2 (Or.inr (Or.inr rfl)) _) (actK hk1 (Or.inl rfl) _) he.symm; simp at this
    | fan_prin_true _ hk2 _ _ =>
      have := get_inj (actK hk2 (Or.inr (Or.inr rfl)) _) (actK hk1 (Or.inl rfl) _) he.symm
      simp only [Endpoint.mk.injEq, and_true] at this; rw [this, hk1] at hk2; cases hk2
  | @app_fn e1 acc1 cs1 cb1 inFn1 _ hk1 hp1 ih =>
    generalize he : g.get ⟨e1.node, .prin⟩ = e at h2
    cases h2 with
    | refl =>
      have := get_inj rootA (actK hk1 (Or.inr (Or.inl rfl)) _) he.symm
      simp only [Endpoint.mk.injEq, and_true] at this
      rw [← this, hWF.root_kind] at hk1; cases hk1
    | lam_prin _ hk2 _ =>
      have := get_inj (actK hk2 (Or.inl rfl) _) (actK hk1 (Or.inr (Or.inl rfl)) _) he.symm; simp at this
    | @app_fn e2 acc2 cs2 cb2 inFn2 h2' hk2 hp2 =>
      have hnd := get_inj (actK hk2 (Or.inr (Or.inl rfl)) _) (actK hk1 (Or.inr (Or.inl rfl)) _) he.symm
      simp only [Endpoint.mk.injEq, and_true] at hnd
      have heq : e2 = e1 := by
        obtain ⟨n1, p1⟩ := e1; obtain ⟨n2, p2⟩ := e2
        simp only at hnd hp1 hp2; subst hnd hp1 hp2; rfl
      subst heq
      obtain ⟨_, rfl, rfl, _⟩ := ih h2' hbs
      exact ⟨rfl, rfl, rfl, rfl⟩
    | app_arg _ hk2 _ =>
      have := get_inj (actK hk2 (Or.inr (Or.inl rfl)) _) (actK hk1 (Or.inr (Or.inl rfl)) _) he.symm; simp at this
    | fan_aux1 _ hk2 _ _ =>
      have := get_inj (actK hk2 (Or.inr (Or.inr rfl)) _) (actK hk1 (Or.inr (Or.inl rfl)) _) he.symm
      simp only [Endpoint.mk.injEq, and_true] at this; rw [this, hk1] at hk2; cases hk2
    | fan_aux2 _ hk2 _ _ =>
      have := get_inj (actK hk2 (Or.inr (Or.inr rfl)) _) (actK hk1 (Or.inr (Or.inl rfl)) _) he.symm
      simp only [Endpoint.mk.injEq, and_true] at this; rw [this, hk1] at hk2; cases hk2
    | fan_prin_false _ hk2 _ _ =>
      have := get_inj (actK hk2 (Or.inr (Or.inr rfl)) _) (actK hk1 (Or.inr (Or.inl rfl)) _) he.symm; simp at this
    | fan_prin_true _ hk2 _ _ =>
      have := get_inj (actK hk2 (Or.inr (Or.inr rfl)) _) (actK hk1 (Or.inr (Or.inl rfl)) _) he.symm; simp at this
  | @app_arg e1 acc1 cs1 cb1 inFn1 _ hk1 hp1 ih =>
    generalize he : g.get ⟨e1.node, .aux2⟩ = e at h2
    cases h2 with
    | refl =>
      have := get_inj rootA (actK hk1 (Or.inr (Or.inl rfl)) _) he.symm; simp at this
    | lam_prin _ hk2 _ =>
      have := get_inj (actK hk2 (Or.inl rfl) _) (actK hk1 (Or.inr (Or.inl rfl)) _) he.symm
      simp only [Endpoint.mk.injEq, and_true] at this; rw [this, hk1] at hk2; cases hk2
    | app_fn _ hk2 _ =>
      have := get_inj (actK hk2 (Or.inr (Or.inl rfl)) _) (actK hk1 (Or.inr (Or.inl rfl)) _) he.symm; simp at this
    | @app_arg e2 acc2 cs2 cb2 inFn2 h2' hk2 hp2 =>
      have hnd := get_inj (actK hk2 (Or.inr (Or.inl rfl)) _) (actK hk1 (Or.inr (Or.inl rfl)) _) he.symm
      simp only [Endpoint.mk.injEq, and_true] at hnd
      have heq : e2 = e1 := by
        obtain ⟨n1, p1⟩ := e1; obtain ⟨n2, p2⟩ := e2
        simp only at hnd hp1 hp2; subst hnd hp1 hp2; rfl
      subst heq
      obtain ⟨_, rfl, rfl, _⟩ := ih h2' hbs
      exact ⟨rfl, rfl, rfl, rfl⟩
    | fan_aux1 _ hk2 _ _ =>
      have := get_inj (actK hk2 (Or.inr (Or.inr rfl)) _) (actK hk1 (Or.inr (Or.inl rfl)) _) he.symm; simp at this
    | fan_aux2 _ hk2 _ _ =>
      have := get_inj (actK hk2 (Or.inr (Or.inr rfl)) _) (actK hk1 (Or.inr (Or.inl rfl)) _) he.symm; simp at this
    | fan_prin_false _ hk2 _ _ =>
      have := get_inj (actK hk2 (Or.inr (Or.inr rfl)) _) (actK hk1 (Or.inr (Or.inl rfl)) _) he.symm; simp at this
    | fan_prin_true _ hk2 _ _ =>
      have := get_inj (actK hk2 (Or.inr (Or.inr rfl)) _) (actK hk1 (Or.inr (Or.inl rfl)) _) he.symm
      simp only [Endpoint.mk.injEq, and_true] at this; rw [this, hk1] at hk2; cases hk2
  | @fan_aux1 e1 acc1 cs1 cb1 inFn1 _ hk1 hp1 _ ih =>
    generalize he : g.get ⟨e1.node, .prin⟩ = e at h2
    cases h2 with
    | refl =>
      have := get_inj rootA (actK hk1 (Or.inr (Or.inr rfl)) _) he.symm
      simp only [Endpoint.mk.injEq, and_true] at this
      rw [← this, hWF.root_kind] at hk1; cases hk1
    | lam_prin _ hk2 _ =>
      have := get_inj (actK hk2 (Or.inl rfl) _) (actK hk1 (Or.inr (Or.inr rfl)) _) he.symm; simp at this
    | app_fn _ hk2 _ =>
      have := get_inj (actK hk2 (Or.inr (Or.inl rfl)) _) (actK hk1 (Or.inr (Or.inr rfl)) _) he.symm
      simp only [Endpoint.mk.injEq, and_true] at this; rw [this, hk1] at hk2; cases hk2
    | app_arg _ hk2 _ =>
      have := get_inj (actK hk2 (Or.inr (Or.inl rfl)) _) (actK hk1 (Or.inr (Or.inr rfl)) _) he.symm; simp at this
    | @fan_aux1 e2 acc2 cs2 cb2 inFn2 h2' hk2 hp2 _ =>
      have hnd := get_inj (actK hk2 (Or.inr (Or.inr rfl)) _) (actK hk1 (Or.inr (Or.inr rfl)) _) he.symm
      simp only [Endpoint.mk.injEq, and_true] at hnd
      have heq : e2 = e1 := by
        obtain ⟨n1, p1⟩ := e1; obtain ⟨n2, p2⟩ := e2
        simp only at hnd hp1 hp2; subst hnd hp1 hp2; rfl
      subst heq
      simp only [List.map_cons, List.cons.injEq, true_and] at hbs
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ih h2' hbs
      exact ⟨rfl, rfl, rfl, rfl⟩
    | fan_aux2 _ _ _ _ => simp at hbs
    | fan_prin_false _ hk2 _ _ =>
      have := get_inj (actK hk2 (Or.inr (Or.inr rfl)) _) (actK hk1 (Or.inr (Or.inr rfl)) _) he.symm; simp at this
    | fan_prin_true _ hk2 _ _ =>
      have := get_inj (actK hk2 (Or.inr (Or.inr rfl)) _) (actK hk1 (Or.inr (Or.inr rfl)) _) he.symm; simp at this
  | @fan_aux2 e1 acc1 cs1 cb1 inFn1 _ hk1 hp1 _ ih =>
    generalize he : g.get ⟨e1.node, .prin⟩ = e at h2
    cases h2 with
    | refl =>
      have := get_inj rootA (actK hk1 (Or.inr (Or.inr rfl)) _) he.symm
      simp only [Endpoint.mk.injEq, and_true] at this
      rw [← this, hWF.root_kind] at hk1; cases hk1
    | lam_prin _ hk2 _ =>
      have := get_inj (actK hk2 (Or.inl rfl) _) (actK hk1 (Or.inr (Or.inr rfl)) _) he.symm; simp at this
    | app_fn _ hk2 _ =>
      have := get_inj (actK hk2 (Or.inr (Or.inl rfl)) _) (actK hk1 (Or.inr (Or.inr rfl)) _) he.symm
      simp only [Endpoint.mk.injEq, and_true] at this; rw [this, hk1] at hk2; cases hk2
    | app_arg _ hk2 _ =>
      have := get_inj (actK hk2 (Or.inr (Or.inl rfl)) _) (actK hk1 (Or.inr (Or.inr rfl)) _) he.symm; simp at this
    | fan_aux1 _ _ _ _ => simp at hbs
    | @fan_aux2 e2 acc2 cs2 cb2 inFn2 h2' hk2 hp2 _ =>
      have hnd := get_inj (actK hk2 (Or.inr (Or.inr rfl)) _) (actK hk1 (Or.inr (Or.inr rfl)) _) he.symm
      simp only [Endpoint.mk.injEq, and_true] at hnd
      have heq : e2 = e1 := by
        obtain ⟨n1, p1⟩ := e1; obtain ⟨n2, p2⟩ := e2
        simp only at hnd hp1 hp2; subst hnd hp1 hp2; rfl
      subst heq
      simp only [List.map_cons, List.cons.injEq, true_and] at hbs
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ih h2' hbs
      exact ⟨rfl, rfl, rfl, rfl⟩
    | fan_prin_false _ hk2 _ _ =>
      have := get_inj (actK hk2 (Or.inr (Or.inr rfl)) _) (actK hk1 (Or.inr (Or.inr rfl)) _) he.symm; simp at this
    | fan_prin_true _ hk2 _ _ =>
      have := get_inj (actK hk2 (Or.inr (Or.inr rfl)) _) (actK hk1 (Or.inr (Or.inr rfl)) _) he.symm; simp at this
  | @fan_prin_false e1 acc1 col1 cs1 cb1 inFn1 _ hk1 hp1 hc1 ih =>
    generalize he : g.get ⟨e1.node, .aux1⟩ = e at h2
    cases h2 with
    | refl =>
      have := get_inj rootA (actK hk1 (Or.inr (Or.inr rfl)) _) he.symm; simp at this
    | lam_prin _ hk2 _ =>
      have := get_inj (actK hk2 (Or.inl rfl) _) (actK hk1 (Or.inr (Or.inr rfl)) _) he.symm; simp at this
    | app_fn _ hk2 _ =>
      have := get_inj (actK hk2 (Or.inr (Or.inl rfl)) _) (actK hk1 (Or.inr (Or.inr rfl)) _) he.symm; simp at this
    | app_arg _ hk2 _ =>
      have := get_inj (actK hk2 (Or.inr (Or.inl rfl)) _) (actK hk1 (Or.inr (Or.inr rfl)) _) he.symm; simp at this
    | fan_aux1 _ hk2 _ _ =>
      have := get_inj (actK hk2 (Or.inr (Or.inr rfl)) _) (actK hk1 (Or.inr (Or.inr rfl)) _) he.symm; simp at this
    | fan_aux2 _ hk2 _ _ =>
      have := get_inj (actK hk2 (Or.inr (Or.inr rfl)) _) (actK hk1 (Or.inr (Or.inr rfl)) _) he.symm; simp at this
    | @fan_prin_false e2 acc2 col2 cs2 cb2 inFn2 h2' hk2 hp2 hc2 =>
      have hnd := get_inj (actK hk2 (Or.inr (Or.inr rfl)) _) (actK hk1 (Or.inr (Or.inr rfl)) _) he.symm
      simp only [Endpoint.mk.injEq, and_true] at hnd
      have heq : e2 = e1 := by
        obtain ⟨n1, p1⟩ := e1; obtain ⟨n2, p2⟩ := e2
        simp only at hnd hp1 hp2; subst hnd hp1 hp2; rfl
      subst heq
      have hcol : col1 = col2 := hc1.symm.trans hc2
      subst hcol
      obtain ⟨rfl, hcs, rfl, rfl⟩ := ih h2' (by simp [hbs])
      simp only [List.cons.injEq, true_and] at hcs
      subst hcs
      exact ⟨rfl, rfl, rfl, rfl⟩
    | fan_prin_true _ hk2 _ _ =>
      have := get_inj (actK hk2 (Or.inr (Or.inr rfl)) _) (actK hk1 (Or.inr (Or.inr rfl)) _) he.symm; simp at this
  | @fan_prin_true e1 acc1 col1 cs1 cb1 inFn1 _ hk1 hp1 hc1 ih =>
    generalize he : g.get ⟨e1.node, .aux2⟩ = e at h2
    cases h2 with
    | refl =>
      have := get_inj rootA (actK hk1 (Or.inr (Or.inr rfl)) _) he.symm; simp at this
    | lam_prin _ hk2 _ =>
      have := get_inj (actK hk2 (Or.inl rfl) _) (actK hk1 (Or.inr (Or.inr rfl)) _) he.symm
      simp only [Endpoint.mk.injEq, and_true] at this; rw [this, hk1] at hk2; cases hk2
    | app_fn _ hk2 _ =>
      have := get_inj (actK hk2 (Or.inr (Or.inl rfl)) _) (actK hk1 (Or.inr (Or.inr rfl)) _) he.symm; simp at this
    | app_arg _ hk2 _ =>
      have := get_inj (actK hk2 (Or.inr (Or.inl rfl)) _) (actK hk1 (Or.inr (Or.inr rfl)) _) he.symm
      simp only [Endpoint.mk.injEq, and_true] at this; rw [this, hk1] at hk2; cases hk2
    | fan_aux1 _ hk2 _ _ =>
      have := get_inj (actK hk2 (Or.inr (Or.inr rfl)) _) (actK hk1 (Or.inr (Or.inr rfl)) _) he.symm; simp at this
    | fan_aux2 _ hk2 _ _ =>
      have := get_inj (actK hk2 (Or.inr (Or.inr rfl)) _) (actK hk1 (Or.inr (Or.inr rfl)) _) he.symm; simp at this
    | fan_prin_false _ hk2 _ _ =>
      have := get_inj (actK hk2 (Or.inr (Or.inr rfl)) _) (actK hk1 (Or.inr (Or.inr rfl)) _) he.symm; simp at this
    | @fan_prin_true e2 acc2 col2 cs2 cb2 inFn2 h2' hk2 hp2 hc2 =>
      have hnd := get_inj (actK hk2 (Or.inr (Or.inr rfl)) _) (actK hk1 (Or.inr (Or.inr rfl)) _) he.symm
      simp only [Endpoint.mk.injEq, and_true] at hnd
      have heq : e2 = e1 := by
        obtain ⟨n1, p1⟩ := e1; obtain ⟨n2, p2⟩ := e2
        simp only at hnd hp1 hp2; subst hnd hp1 hp2; rfl
      subst heq
      have hcol : col1 = col2 := hc1.symm.trans hc2
      subst hcol
      obtain ⟨rfl, hcs, rfl, rfl⟩ := ih h2' (by simp [hbs])
      simp only [List.cons.injEq, true_and] at hcs
      subst hcs
      exact ⟨rfl, rfl, rfl, rfl⟩

/-- Strengthened `el_global`: every `(n, st) ∈ cb` was pushed at a reachable `⟨n, .prin⟩` with a
strictly shorter binder stack `cb'` (specifically `cb = pre ++ (n, st) :: cb'`). -/
theorem el_global_suffix {g : Net} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {t : Endpoint} {acc cs cb inFn}
    (hR : RBReach g color wlab t acc cs cb inFn) :
    ∀ n st, (n, st) ∈ cb → g.kindOf n = .lam ∧ ∃ pre acc' cb' inFn',
      cb = pre ++ (n, st) :: cb' ∧
      RBReach g color wlab ⟨n, .prin⟩ acc' st cb' inFn' ∧
      RBSub g color wlab (g.get ⟨n, .aux2⟩) (wlab ⟨n, .aux2⟩) st ((n, st) :: cb') false
        t acc cs cb inFn := by
  induction hR with
  | refl => intro n st h; cases h
  | @lam_prin e acc cs cb inFn hsub hk hp ih =>
    intro n st h
    rcases List.mem_cons.mp h with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have he : e = ⟨e.node, .prin⟩ := by obtain ⟨m, p⟩ := e; simp only at hp; rw [hp]
      exact ⟨hk, [], acc, cb, inFn, rfl, he ▸ hsub, .refl⟩
    · obtain ⟨hk', pre, acc', cb', inFn', hcb, h1, h2⟩ := ih n st h
      exact ⟨hk', (e.node, cs) :: pre, acc', cb', inFn', by rw [hcb]; rfl, h1, .lam_prin h2 hk hp⟩
  | app_fn _ hk hp ih =>
    intro n st h
    obtain ⟨hk', pre, acc', cb', inFn', hcb, h1, h2⟩ := ih n st h
    exact ⟨hk', pre, acc', cb', inFn', hcb, h1, .app_fn h2 hk hp⟩
  | app_arg _ hk hp ih =>
    intro n st h
    obtain ⟨hk', pre, acc', cb', inFn', hcb, h1, h2⟩ := ih n st h
    exact ⟨hk', pre, acc', cb', inFn', hcb, h1, .app_arg h2 hk hp⟩
  | fan_aux1 _ hk hp hn ih =>
    intro n st h
    obtain ⟨hk', pre, acc', cb', inFn', hcb, h1, h2⟩ := ih n st h
    exact ⟨hk', pre, acc', cb', inFn', hcb, h1, .fan_aux1 h2 hk hp hn⟩
  | fan_aux2 _ hk hp hn ih =>
    intro n st h
    obtain ⟨hk', pre, acc', cb', inFn', hcb, h1, h2⟩ := ih n st h
    exact ⟨hk', pre, acc', cb', inFn', hcb, h1, .fan_aux2 h2 hk hp hn⟩
  | fan_prin_false _ hk hp hc ih =>
    intro n st h
    obtain ⟨hk', pre, acc', cb', inFn', hcb, h1, h2⟩ := ih n st h
    exact ⟨hk', pre, acc', cb', inFn', hcb, h1, .fan_prin_false h2 hk hp hc⟩
  | fan_prin_true _ hk hp hc ih =>
    intro n st h
    obtain ⟨hk', pre, acc', cb', inFn', hcb, h1, h2⟩ := ih n st h
    exact ⟨hk', pre, acc', cb', inFn', hcb, h1, .fan_prin_true h2 hk hp hc⟩

/-- Unconditionally in any well-formed polarized net, the erased binder stack has no duplicates! -/
theorem RBReach.cb_nodup_erase {g : Net} {d : NodeId → Bool}
    {color : NodeId → Nat} {wlab : Endpoint → Label}
    (hWF : g.WellFormed) (_hpol : PolNet g d)
    {e : Endpoint} {acc cs cb inFn}
    (hR : RBReach g color wlab e acc cs cb inFn) :
    (eraseBinders cb).Nodup := by
  induction hR with
  | refl => exact List.nodup_nil
  | @lam_prin e acc cs cb inFn hsub hk hp ih =>
    simp only [eraseBinders, List.map_cons]
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    intro hmem
    obtain ⟨⟨m, cs'⟩, hmem', heq⟩ := List.mem_map.mp hmem
    simp only [Prod.mk.injEq] at heq
    obtain ⟨hm, hbs⟩ := heq
    obtain ⟨_, pre, acc', cb', inFn', hcb, hR', _⟩ := el_global_suffix hsub m cs' hmem'
    have he : e = ⟨m, .prin⟩ := by obtain ⟨n, p⟩ := e; simp only at hm hp; rw [← hm, hp]
    obtain ⟨_, _, hcb_eq, _⟩ := RBReach.eq_of_map_snd_eq hWF _hpol (he ▸ hsub) hR' hbs.symm
    have hlen := congrArg List.length hcb
    rw [hcb_eq, List.length_append, List.length_cons] at hlen
    omega
  | app_fn _ _ _ ih => exact ih
  | app_arg _ _ _ ih => exact ih
  | fan_aux1 _ _ _ _ ih => exact ih
  | fan_aux2 _ _ _ _ ih => exact ih
  | fan_prin_false _ _ _ _ ih => exact ih
  | fan_prin_true _ _ _ _ ih => exact ih

/-- Along any `RBSub`, `cb` only grows by prepending entries. -/
theorem RBSub.cb_suffix {g : Net} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {e₀ acc₀ cs₀ cb₀ inFn₀ e acc cs cb inFn}
    (h : RBSub g color wlab e₀ acc₀ cs₀ cb₀ inFn₀ e acc cs cb inFn) :
    ∃ pre, cb = pre ++ cb₀ := by
  induction h with
  | refl => exact ⟨[], rfl⟩
  | @lam_prin e acc cs cb inFn _ _ _ ih =>
    obtain ⟨pre, rfl⟩ := ih
    exact ⟨(e.node, cs) :: pre, rfl⟩
  | app_fn _ _ _ ih => exact ih
  | app_arg _ _ _ ih => exact ih
  | fan_aux1 _ _ _ _ ih => exact ih
  | fan_aux2 _ _ _ _ ih => exact ih
  | fan_prin_false _ _ _ _ ih => exact ih
  | fan_prin_true _ _ _ _ ih => exact ih

/-! ## Section 3: `LReadbackIn` Size, Occurrence, Prefix, and Framing Lemmas -/

theorem LReadbackIn.addLabel {g : Net} {color : NodeId → Nat} {wlab : Endpoint → Label}
    (P : Label) {e acc cs bs u}
    (h : LReadbackIn g color wlab e acc cs bs u) :
    LReadbackIn g color wlab e (P ++ acc) cs bs (u.addLabel P) := by
  induction h with
  | lam_prin hk hp hrec _ => exact .lam_prin hk hp hrec
  | lam_var hk hp hlu => exact .lam_var hk hp hlu
  | app hk hp hf ha _ _ => exact .app hk hp hf ha
  | fan_aux1 hk hp hn _ ih =>
    refine .fan_aux1 hk hp hn ?_
    simpa only [List.append_assoc] using ih
  | fan_aux2 hk hp hn _ ih =>
    refine .fan_aux2 hk hp hn ?_
    simpa only [List.append_assoc] using ih
  | fan_prin_false hk hp hc _ ih =>
    refine .fan_prin_false hk hp hc ?_
    simpa only [List.append_assoc] using ih
  | fan_prin_true hk hp hc _ ih =>
    refine .fan_prin_true hk hp hc ?_
    simpa only [List.append_assoc] using ih

theorem LReadbackIn.labelOf_prefix {g : Net} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {e acc cs bs u} (h : LReadbackIn g color wlab e acc cs bs u) :
    ∃ suf, u.labelOf = acc ++ suf := by
  induction h with
  | lam_prin _ _ _ _ => exact ⟨[], by simp [LTerm.labelOf]⟩
  | lam_var _ _ _ => exact ⟨[], by simp [LTerm.labelOf]⟩
  | app _ _ _ _ _ _ => exact ⟨[], by simp [LTerm.labelOf]⟩
  | fan_aux1 _ _ _ _ ih =>
    obtain ⟨suf, hs⟩ := ih
    exact ⟨wlab _ ++ suf, by rw [hs, List.append_assoc]⟩
  | fan_aux2 _ _ _ _ ih =>
    obtain ⟨suf, hs⟩ := ih
    exact ⟨wlab _ ++ suf, by rw [hs, List.append_assoc]⟩
  | fan_prin_false _ _ _ _ ih =>
    obtain ⟨suf, hs⟩ := ih
    exact ⟨wlab _ ++ suf, by rw [hs, List.append_assoc]⟩
  | fan_prin_true _ _ _ _ ih =>
    obtain ⟨suf, hs⟩ := ih
    exact ⟨wlab _ ++ suf, by rw [hs, List.append_assoc]⟩

theorem LReadbackIn.erase_size_eq {g : Net} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {e acc₁ cs bs₁ u₁} (h₁ : LReadbackIn g color wlab e acc₁ cs bs₁ u₁) :
    ∀ {acc₂ bs₂ u₂}, LReadbackIn g color wlab e acc₂ cs bs₂ u₂ →
      u₁.erase.size = u₂.erase.size := by
  induction h₁ with
  | lam_prin hk hp _ ih =>
    intro acc₂ bs₂ u₂ h₂
    cases h₂ with
    | lam_prin _ _ h2' => simp [LTerm.erase, Term.size, ih h2']
    | lam_var _ hp2 _ => rw [hp] at hp2; cases hp2
    | _ => simp_all
  | lam_var hk hp _ =>
    intro acc₂ bs₂ u₂ h₂
    cases h₂ with
    | lam_var _ _ _ => rfl
    | lam_prin _ hp2 _ => rw [hp] at hp2; cases hp2
    | _ => simp_all
  | app hk hp _ _ ihf iha =>
    intro acc₂ bs₂ u₂ h₂
    cases h₂ with
    | app _ _ hf2 ha2 => simp [LTerm.erase, Term.size, ihf hf2, iha ha2]
    | _ => simp_all
  | fan_aux1 hk hp _ _ ih =>
    intro acc₂ bs₂ u₂ h₂
    cases h₂ with
    | fan_aux1 _ _ _ h2' => exact ih h2'
    | _ => simp_all
  | fan_aux2 hk hp _ _ ih =>
    intro acc₂ bs₂ u₂ h₂
    cases h₂ with
    | fan_aux2 _ _ _ h2' => exact ih h2'
    | _ => simp_all
  | fan_prin_false hk hp _ _ ih =>
    intro acc₂ bs₂ u₂ h₂
    cases h₂ with
    | fan_prin_false _ _ _ h2' => exact ih h2'
    | _ => simp_all
  | fan_prin_true hk hp _ _ ih =>
    intro acc₂ bs₂ u₂ h₂
    cases h₂ with
    | fan_prin_true _ _ _ h2' => exact ih h2'
    | _ => simp_all

theorem LReadbackIn.size_eq_of_balanced {g : Net} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {pfx cs₁ : List (Nat × Bool)} :
    ∀ {e acc₂ q cb₂ inFn₂ u₂ acc₁ bs₁ u₁},
      LReadbackIn g color wlab e acc₂ (q ++ pfx ++ cs₁) (eraseBinders cb₂) u₂ →
      LReadbackIn g color wlab e acc₁ (q ++ cs₁) bs₁ u₁ →
      (∀ e' a' cs' cb' i',
        RBSub g color wlab e acc₂ (q ++ pfx ++ cs₁) cb₂ inFn₂ e' a' cs' cb' i' →
        ∃ r, cs' = r ++ pfx ++ cs₁) →
      u₂.erase.size = u₁.erase.size := by
  intro e acc₂ q cb₂ inFn₂ u₂ acc₁ bs₁ u₁ h₂
  generalize hst : q ++ pfx ++ cs₁ = st at h₂
  generalize hbs : eraseBinders cb₂ = bs₂ at h₂
  induction h₂ generalizing q cb₂ inFn₂ acc₁ bs₁ u₁ with
  | @lam_prin e acc₂ st bs₂ b₂ hk hp hrec ih =>
    intro h₁ hbal
    subst hst hbs
    generalize hst₁ : q ++ cs₁ = st₁ at h₁
    cases h₁ with
    | lam_prin _ _ h₁' =>
      subst hst₁
      simp only [LTerm.erase, Term.size]
      congr 1
      refine ih (q := q) (cb₂ := (e.node, q ++ pfx ++ cs₁) :: cb₂) (inFn₂ := false)
        rfl rfl h₁' ?_
      intro e' a' cs' cb' i' hsub
      exact hbal e' a' cs' cb' i' (RBSub.trans (RBSub.lam_prin .refl hk hp) hsub)
    | lam_var _ hp1 _ => rw [hp] at hp1; cases hp1
    | _ => simp_all
  | @lam_var e acc₂ st bs₂ idx hk hp _ =>
    intro h₁ _
    generalize hst₁ : q ++ cs₁ = st₁ at h₁
    cases h₁ with
    | lam_var _ _ _ => rfl
    | lam_prin _ hp1 _ => rw [hp] at hp1; cases hp1
    | _ => simp_all
  | @app e acc₂ st bs₂ fn₂ ar₂ hk hp hfn₂ har₂ ihf iha =>
    intro h₁ hbal
    subst hst hbs
    generalize hst₁ : q ++ cs₁ = st₁ at h₁
    cases h₁ with
    | app _ _ hfn₁ har₁ =>
      subst hst₁
      simp only [LTerm.erase, Term.size]
      have h1 := ihf (q := q) (cb₂ := cb₂) (inFn₂ := true) rfl rfl hfn₁
        (fun e' a' cs' cb' i' hsub => hbal e' a' cs' cb' i' (RBSub.trans (RBSub.app_fn .refl hk hp) hsub))
      have h2 := iha (q := q) (cb₂ := cb₂) (inFn₂ := false) rfl rfl har₁
        (fun e' a' cs' cb' i' hsub => hbal e' a' cs' cb' i' (RBSub.trans (RBSub.app_arg .refl hk hp) hsub))
      omega
    | _ => simp_all
  | @fan_aux1 e acc₂ st bs₂ u₂ hk hp hn hrec ih =>
    intro h₁ hbal
    subst hst hbs
    generalize hst₁ : q ++ cs₁ = st₁ at h₁
    cases h₁ with
    | fan_aux1 _ _ _ h₁' =>
      subst hst₁
      exact ih (q := (color e.node, false) :: q) (cb₂ := cb₂) (inFn₂ := inFn₂)
        (by simp) rfl h₁'
        (fun e' a' cs' cb' i' hsub =>
          hbal e' a' cs' cb' i' (RBSub.trans (RBSub.fan_aux1 .refl hk hp hn) hsub))
    | _ => simp_all
  | @fan_aux2 e acc₂ st bs₂ u₂ hk hp hn hrec ih =>
    intro h₁ hbal
    subst hst hbs
    generalize hst₁ : q ++ cs₁ = st₁ at h₁
    cases h₁ with
    | fan_aux2 _ _ _ h₁' =>
      subst hst₁
      exact ih (q := (color e.node, true) :: q) (cb₂ := cb₂) (inFn₂ := inFn₂)
        (by simp) rfl h₁'
        (fun e' a' cs' cb' i' hsub =>
          hbal e' a' cs' cb' i' (RBSub.trans (RBSub.fan_aux2 .refl hk hp hn) hsub))
    | _ => simp_all
  | @fan_prin_false e acc₂ col st' bs₂ u₂ hk hp hc hrec ih =>
    intro h₁ hbal
    subst hbs
    cases q with
    | nil =>
      exfalso
      simp only [List.nil_append] at hst hbal
      have hstep : RBSub g color wlab e acc₂ ((col, false) :: st') cb₂ inFn₂
          (g.get ⟨e.node, .aux1⟩) (acc₂ ++ wlab ⟨e.node, .aux1⟩) st' cb₂ inFn₂ :=
        RBSub.fan_prin_false .refl hk hp hc
      obtain ⟨r, hr⟩ := hbal _ _ _ _ _ hstep
      have h1 := congrArg List.length hst
      have h2 := congrArg List.length hr
      simp only [List.length_cons, List.length_append] at h1 h2
      omega
    | cons hd q' =>
      simp only [List.cons_append, List.cons.injEq] at hst
      obtain ⟨rfl, htail⟩ := hst
      cases h₁ with
      | fan_prin_false _ _ _ h₁' =>
        refine ih (q := q') (cb₂ := cb₂) (inFn₂ := inFn₂) htail rfl h₁' ?_
        intro e' a' cs' cb' i' hsub
        exact hbal e' a' cs' cb' i' (RBSub.trans (RBSub.fan_prin_false .refl hk hp hc) hsub)
      | _ => simp_all
  | @fan_prin_true e acc₂ col st' bs₂ u₂ hk hp hc hrec ih =>
    intro h₁ hbal
    subst hbs
    cases q with
    | nil =>
      exfalso
      simp only [List.nil_append] at hst hbal
      have hstep : RBSub g color wlab e acc₂ ((col, true) :: st') cb₂ inFn₂
          (g.get ⟨e.node, .aux2⟩) (acc₂ ++ wlab ⟨e.node, .aux2⟩) st' cb₂ inFn₂ :=
        RBSub.fan_prin_true .refl hk hp hc
      obtain ⟨r, hr⟩ := hbal _ _ _ _ _ hstep
      have h1 := congrArg List.length hst
      have h2 := congrArg List.length hr
      simp only [List.length_cons, List.length_append] at h1 h2
      omega
    | cons hd q' =>
      simp only [List.cons_append, List.cons.injEq] at hst
      obtain ⟨rfl, htail⟩ := hst
      cases h₁ with
      | fan_prin_true _ _ _ h₁' =>
        refine ih (q := q') (cb₂ := cb₂) (inFn₂ := inFn₂) htail rfl h₁' ?_
        intro e' a' cs' cb' i' hsub
        exact hbal e' a' cs' cb' i' (RBSub.trans (RBSub.fan_prin_true .refl hk hp hc) hsub)
      | _ => simp_all

theorem occurs_trans {c₀ c₁ c₂ : Bool} {s₁ s₂ s₃ : LTerm}
    (h1 : LTerm.Occurs c₁ c₂ s₁ s₂) (h2 : LTerm.Occurs c₀ c₁ s₂ s₃) :
    LTerm.Occurs c₀ c₂ s₁ s₃ := by
  induction h2 with
  | here _ => exact h1
  | lam _ ih => exact .lam (ih h1)
  | appL _ ih => exact .appL (ih h1)
  | appR _ ih => exact .appR (ih h1)

/-- Connects `RBSub` to `LTerm.Occurs` and gives both size monotonicity and label prefix! -/
theorem LReadbackIn.occurs_of_rbSub {g : Net} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {e₀ acc₀ cs₀ cb₀ inFn₀ e acc cs cb inFn u₀}
    (hsub : RBSub g color wlab e₀ acc₀ cs₀ cb₀ inFn₀ e acc cs cb inFn)
    (h₀ : LReadbackIn g color wlab e₀ acc₀ cs₀ (eraseBinders cb₀) u₀) :
    ∃ u, LReadbackIn g color wlab e acc cs (eraseBinders cb) u ∧
      LTerm.Occurs inFn₀ inFn u u₀ ∧
      u.erase.size ≤ u₀.erase.size := by
  induction hsub with
  | refl => exact ⟨u₀, h₀, .here u₀, Nat.le_refl _⟩
  | lam_prin _ hk hp ih =>
    obtain ⟨u, hu, hocc, hsz⟩ := ih
    cases hu with
    | lam_prin _ _ hb =>
      refine ⟨_, hb, occurs_trans (.lam (.here _)) hocc, ?_⟩
      simp only [LTerm.erase, Term.size] at hsz; omega
    | lam_var _ hp2 _ => rw [hp] at hp2; cases hp2
    | _ => simp_all
  | app_fn _ hk hp ih =>
    obtain ⟨u, hu, hocc, hsz⟩ := ih
    cases hu with
    | app _ _ hf _ =>
      refine ⟨_, hf, occurs_trans (.appL (.here _)) hocc, ?_⟩
      simp only [LTerm.erase, Term.size] at hsz; omega
    | _ => simp_all
  | app_arg _ hk hp ih =>
    obtain ⟨u, hu, hocc, hsz⟩ := ih
    cases hu with
    | app _ _ _ ha =>
      refine ⟨_, ha, occurs_trans (.appR (.here _)) hocc, ?_⟩
      simp only [LTerm.erase, Term.size] at hsz; omega
    | _ => simp_all
  | fan_aux1 _ hk hp _ ih =>
    obtain ⟨u, hu, hocc, hsz⟩ := ih
    cases hu with
    | fan_aux1 _ _ _ hrec => exact ⟨u, hrec, hocc, hsz⟩
    | _ => simp_all
  | fan_aux2 _ hk hp _ ih =>
    obtain ⟨u, hu, hocc, hsz⟩ := ih
    cases hu with
    | fan_aux2 _ _ _ hrec => exact ⟨u, hrec, hocc, hsz⟩
    | _ => simp_all
  | fan_prin_false _ hk hp _ ih =>
    obtain ⟨u, hu, hocc, hsz⟩ := ih
    cases hu with
    | fan_prin_false _ _ _ hrec => exact ⟨u, hrec, hocc, hsz⟩
    | _ => simp_all
  | fan_prin_true _ hk hp _ ih =>
    obtain ⟨u, hu, hocc, hsz⟩ := ih
    cases hu with
    | fan_prin_true _ _ _ hrec => exact ⟨u, hrec, hocc, hsz⟩
    | _ => simp_all

/-- Dual of `split_first_marker`: matching on the LAST `.over β` / `.under β` uniquely recovers
the suffix after the marker and the marker kind. -/
theorem split_last_marker {β : Label} {p₁ p₂ r₁ r₂ : Label} {m₁ m₂ : Letter}
    (hm₁ : m₁ = .over β ∨ m₁ = .under β)
    (hm₂ : m₂ = .over β ∨ m₂ = .under β)
    (hr₁ : ¬ labelMentions β r₁) (hr₂ : ¬ labelMentions β r₂)
    (heq : p₁ ++ m₁ :: r₁ = p₂ ++ m₂ :: r₂) :
    m₁ = m₂ ∧ r₁ = r₂ := by
  have hrev_ment : ∀ l : Label, labelMentions β l.reverse ↔ labelMentions β l := by
    intro l
    induction l with
    | nil => simp [labelMentions]
    | cons x xs ih =>
      simp only [List.reverse_cons, labelMentions_append, ih, labelMentions, or_false]
      tauto
  have hrev : r₁.reverse ++ m₁ :: p₁.reverse = r₂.reverse ++ m₂ :: p₂.reverse := by
    have := congrArg List.reverse heq
    simpa only [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append] using this
  have ⟨hr_rev, hm⟩ := split_first_marker hm₁ hm₂
    (fun h => hr₁ ((hrev_ment r₁).mp h)) (fun h => hr₂ ((hrev_ment r₂).mp h)) hrev
  exact ⟨hm, List.reverse_injective hr_rev⟩

/-! ## Section 4: Acyclicity, No-Mention, and Balanced Transport on `EAL1State` -/

theorem EAL1State.d0_lam_acyclic {g : Net} {K : Nat} {d dp : NodeId → Bool}
    {ty : Endpoint → PortType} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {u : LTerm} {Done : List Label} (hs : EAL1State g K d dp ty color wlab u Done)
    {l : NodeId} {acc₀ cs₀ cb₀ inFn₀ acc cs cb inFn}
    (hkl : g.kindOf l = .lam) (hdp : dp l = false)
    (hR : RBReach g color wlab ⟨l, .prin⟩ acc₀ cs₀ cb₀ inFn₀)
    (hsub : RBSub g color wlab (g.get ⟨l, .aux2⟩) (wlab ⟨l, .aux2⟩) cs₀ ((l, cs₀) :: cb₀) false
      ⟨l, .prin⟩ acc cs cb inFn) : False := by
  obtain ⟨pfx, rfl⟩ := hs.d0_balanced_lam l acc₀ cs₀ cb₀ inFn₀ ⟨l, .prin⟩ acc cs cb inFn hkl hdp hR hsub
  obtain ⟨u₁, hrb₁, _, _⟩ := LReadbackIn.occurs_of_rbSub hR hs.readback
  cases hrb₁ with
  | lam_prin _ _ hb₁ =>
    obtain ⟨u₂, hrb₂, _, hsz⟩ := LReadbackIn.occurs_of_rbSub hsub hb₁
    generalize hst₂ : pfx ++ cs₀ = st₂ at hrb₂
    cases hrb₂ with
    | @lam_prin _ _ _ _ b₂ _ _ hb₂ =>
      subst hst₂
      have hR2 : RBReach g color wlab ⟨l, .prin⟩ acc (pfx ++ cs₀) cb inFn :=
        RBSub.trans hR (RBSub.trans (RBSub.lam_prin .refl hkl rfl) hsub)
      have hb₂' : LReadbackIn g color wlab (g.get ⟨l, .aux2⟩) (wlab ⟨l, .aux2⟩)
          ([] ++ pfx ++ cs₀) (eraseBinders ((l, pfx ++ cs₀) :: cb)) b₂ := by
        simpa only [List.nil_append, eraseBinders, List.map_cons] using hb₂
      have heq := LReadbackIn.size_eq_of_balanced (q := []) (pfx := pfx) (cs₁ := cs₀)
        (cb₂ := (l, pfx ++ cs₀) :: cb) (inFn₂ := false)
        hb₂' (by simpa only [List.nil_append] using hb₁)
        (fun e' a' cs' cb' i' h => by
          obtain ⟨r, hr⟩ := hs.d0_balanced_lam l acc (pfx ++ cs₀) cb inFn e' a' cs' cb' i' hkl hdp hR2 h
          exact ⟨r, by simpa only [List.append_assoc] using hr⟩)
      simp only [LTerm.erase, Term.size] at hsz
      omega
    | lam_var _ hp2 _ => cases hp2
    | _ => simp_all
  | lam_var _ hp2 _ => cases hp2
  | _ => simp_all

theorem EAL1State.d0_app_acyclic {g : Net} {K : Nat} {d dp : NodeId → Bool}
    {ty : Endpoint → PortType} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {u : LTerm} {Done : List Label} (hs : EAL1State g K d dp ty color wlab u Done)
    {a : NodeId} {acc₀ cs₀ cb₀ inFn₀ acc cs cb inFn}
    (hka : g.kindOf a = .app) (hdp : dp a = false)
    (hR : RBReach g color wlab ⟨a, .aux1⟩ acc₀ cs₀ cb₀ inFn₀)
    (hsub : RBSub g color wlab (g.get ⟨a, .aux2⟩) (wlab ⟨a, .aux2⟩) cs₀ cb₀ false
      ⟨a, .aux1⟩ acc cs cb inFn) : False := by
  obtain ⟨pfx, rfl⟩ := hs.d0_balanced_app a acc₀ cs₀ cb₀ inFn₀ ⟨a, .aux1⟩ acc cs cb inFn hka hdp hR hsub
  obtain ⟨u₁, hrb₁, _, _⟩ := LReadbackIn.occurs_of_rbSub hR hs.readback
  cases hrb₁ with
  | app _ _ _ ha₁ =>
    obtain ⟨u₂, hrb₂, _, hsz⟩ := LReadbackIn.occurs_of_rbSub hsub ha₁
    generalize hst₂ : pfx ++ cs₀ = st₂ at hrb₂
    cases hrb₂ with
    | app _ _ hf₂ ha₂ =>
      subst hst₂
      have hR2 : RBReach g color wlab ⟨a, .aux1⟩ acc (pfx ++ cs₀) cb inFn :=
        RBSub.trans hR (RBSub.trans (RBSub.app_arg .refl hka rfl) hsub)
      have heq := LReadbackIn.size_eq_of_balanced (q := []) (pfx := pfx) (cs₁ := cs₀)
        (cb₂ := cb) (inFn₂ := false)
        (by simpa only [List.nil_append] using ha₂) (by simpa only [List.nil_append] using ha₁)
        (fun e' a' cs' cb' i' h => by
          obtain ⟨r, hr⟩ := hs.d0_balanced_app a acc (pfx ++ cs₀) cb inFn e' a' cs' cb' i' hka hdp hR2 h
          exact ⟨r, by simpa only [List.append_assoc] using hr⟩)
      simp only [LTerm.erase, Term.size] at hsz
      omega
    | _ => simp_all
  | _ => simp_all

theorem EAL1State.d0_lam_not_mem_cb {g : Net} {K : Nat} {d dp : NodeId → Bool}
    {ty : Endpoint → PortType} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {u : LTerm} {Done : List Label} (hs : EAL1State g K d dp ty color wlab u Done)
    {l : NodeId} {acc cs cb inFn}
    (hkl : g.kindOf l = .lam) (hdp : dp l = false)
    (hR : RBReach g color wlab ⟨l, .prin⟩ acc cs cb inFn) :
    l ∉ cb.map Prod.fst := by
  intro hmem
  obtain ⟨⟨m, st⟩, hmem', rfl⟩ := List.mem_map.mp hmem
  obtain ⟨_, _, _, _, _, _, hRl, hbody⟩ := el_global_suffix hR m st hmem'
  exact hs.d0_lam_acyclic hkl hdp hRl hbody

theorem EAL1State.no_self_lam_same_stack {g : Net} {K : Nat} {d dp : NodeId → Bool}
    {ty : Endpoint → PortType} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {u : LTerm} {Done : List Label} (hs : EAL1State g K d dp ty color wlab u Done)
    {l : NodeId} {acc₀ cs₀ cb₀ inFn₀ acc cb inFn}
    (hkl : g.kindOf l = .lam)
    (hR : RBReach g color wlab ⟨l, .prin⟩ acc₀ cs₀ cb₀ inFn₀)
    (hsub : RBSub g color wlab (g.get ⟨l, .aux2⟩) (wlab ⟨l, .aux2⟩) cs₀ ((l, cs₀) :: cb₀) false
      ⟨l, .prin⟩ acc cs₀ cb inFn) : False := by
  obtain ⟨u₁, hrb₁, _, _⟩ := LReadbackIn.occurs_of_rbSub hR hs.readback
  cases hrb₁ with
  | lam_prin _ _ hb₁ =>
    obtain ⟨u₂, hrb₂, _, hsz⟩ := LReadbackIn.occurs_of_rbSub hsub hb₁
    have heq := LReadbackIn.erase_size_eq (.lam_prin (acc := acc₀) hkl rfl hb₁) hrb₂
    simp only [LTerm.erase, Term.size] at heq hsz
    omega
  | lam_var _ hp2 _ => cases hp2
  | _ => simp_all

theorem EAL1State.no_self_app_same_stack {g : Net} {K : Nat} {d dp : NodeId → Bool}
    {ty : Endpoint → PortType} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {u : LTerm} {Done : List Label} (hs : EAL1State g K d dp ty color wlab u Done)
    {a : NodeId} {acc₀ cs₀ cb₀ inFn₀ acc cb inFn}
    (hka : g.kindOf a = .app)
    (hR : RBReach g color wlab ⟨a, .aux1⟩ acc₀ cs₀ cb₀ inFn₀)
    (hsub : RBSub g color wlab (g.get ⟨a, .aux2⟩) (wlab ⟨a, .aux2⟩) cs₀ cb₀ false
      ⟨a, .aux1⟩ acc cs₀ cb inFn) : False := by
  obtain ⟨u₁, hrb₁, _, _⟩ := LReadbackIn.occurs_of_rbSub hR hs.readback
  cases hrb₁ with
  | app _ _ hf₁ ha₁ =>
    obtain ⟨u₂, hrb₂, _, hsz⟩ := LReadbackIn.occurs_of_rbSub hsub ha₁
    have heq := LReadbackIn.erase_size_eq (.app (acc := acc₀) hka rfl hf₁ ha₁) hrb₂
    simp only [LTerm.erase, Term.size] at heq hsz
    omega
  | _ => simp_all

theorem EAL1State.no_mention_acc {g : Net} {K : Nat} {d dp : NodeId → Bool}
    {ty : Endpoint → PortType} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {u : LTerm} {Done : List Label} (hs : EAL1State g K d dp ty color wlab u Done)
    {α : Label} (hnot : α ∉ Done)
    {e : Endpoint} {acc cs cb inFn}
    (hR : RBReach g color wlab e acc cs cb inFn) :
    ¬ labelMentions α acc := by
  intro hm
  obtain ⟨sub, hsub, hocc, _⟩ := LReadbackIn.occurs_of_rbSub hR hs.readback
  obtain ⟨suf, hsuf⟩ := hsub.labelOf_prefix
  have hm' : labelMentions α sub.labelOf := by
    rw [hsuf, labelMentions_append]; exact Or.inl hm
  exact hnot (hs.wellLabeled.term_closed inFn sub hocc α hm')

theorem EAL1State.no_mention_fw {g : Net} {K : Nat} {d dp : NodeId → Bool}
    {ty : Endpoint → PortType} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {u : LTerm} {Done : List Label} (hs : EAL1State g K d dp ty color wlab u Done)
    {α : Label} (hnot : α ∉ Done)
    {e₀ : Endpoint} {A cs₀ cb inFn t suf cst}
    (hR : RBReach g color wlab e₀ A cs₀ cb inFn)
    (hwk : FanWalk g color wlab e₀ cs₀ t suf cst) :
    ¬ labelMentions α suf := by
  intro hm
  have hRt := RBSub.trans hR (FF.FanWalk.toRBSub hwk A cb inFn)
  exact hs.no_mention_acc hnot hRt (labelMentions_append.mpr (Or.inr hm))

/-- Balanced `RBSub` transport: if a balanced subderivation from `(e₀, cs₀)` reaches `(e, q ++ cs₀)`
with local binders `cb_in`, and `(e₀, cs₁)` ALSO has a valid `LReadbackIn` derivation (balanced
above `cs₁`), then `(e₀, cs₁)` reaches `(e, q ++ cs₁)` with the exact same local binder keys! -/
theorem LReadbackIn.balanced_transport {g : Net} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {e₀ : Endpoint} {acc₀ cs₀ cb₀ inFn₀ e acc q cb inFn}
    (hsub : RBSub g color wlab e₀ acc₀ cs₀ cb₀ inFn₀ e acc (q ++ cs₀) cb inFn)
    (hbal₀ : ∀ e' a' cs' cb' i',
      RBSub g color wlab e₀ acc₀ cs₀ cb₀ inFn₀ e' a' cs' cb' i' → ∃ r, cs' = r ++ cs₀)
    {acc₁ cs₁ cb₁ u₁}
    (h₁ : LReadbackIn g color wlab e₀ acc₁ cs₁ (eraseBinders cb₁) u₁) :
    ∃ cb_in, cb = cb_in ++ cb₀ ∧
      ∃ acc' cb_in',
        cb_in'.map Prod.fst = cb_in.map Prod.fst ∧
        RBSub g color wlab e₀ acc₁ cs₁ cb₁ inFn₀ e acc' (q ++ cs₁) (cb_in' ++ cb₁) inFn := by
  generalize hcs : q ++ cs₀ = st at hsub
  induction hsub generalizing q with
  | refl =>
    have hq : q = [] := by
      have h := congrArg List.length hcs; simp at h; exact h
    subst hq
    exact ⟨[], rfl, acc₁, [], rfl, .refl⟩
  | @lam_prin e' acc' st' cb' inFn' hprev hk hp ih =>
    obtain ⟨cb_in, rfl, acc1', cb_in', hkeys, hsub1⟩ := ih hcs
    exact ⟨(e'.node, st') :: cb_in, rfl, wlab ⟨e'.node, .aux2⟩,
      (e'.node, q ++ cs₁) :: cb_in', by simp [hkeys], .lam_prin hsub1 hk hp⟩
  | @app_fn e' acc' st' cb' inFn' hprev hk hp ih =>
    obtain ⟨cb_in, rfl, acc1', cb_in', hkeys, hsub1⟩ := ih hcs
    exact ⟨cb_in, rfl, wlab ⟨e'.node, .prin⟩, cb_in', hkeys, .app_fn hsub1 hk hp⟩
  | @app_arg e' acc' st' cb' inFn' hprev hk hp ih =>
    obtain ⟨cb_in, rfl, acc1', cb_in', hkeys, hsub1⟩ := ih hcs
    exact ⟨cb_in, rfl, wlab ⟨e'.node, .aux2⟩, cb_in', hkeys, .app_arg hsub1 hk hp⟩
  | @fan_aux1 e' acc' st' cb' inFn' hprev hk hp hn ih =>
    cases q with
    | nil =>
      exfalso
      obtain ⟨r, hr⟩ := hbal₀ _ _ _ _ _ hprev
      rw [hr] at hcs
      have h1 := congrArg List.length hcs; simp at h1; omega
    | cons hd q' =>
      simp only [List.cons_append, List.cons.injEq] at hcs
      obtain ⟨rfl, htail⟩ := hcs
      obtain ⟨cb_in, rfl, acc1', cb_in', hkeys, hsub1⟩ := ih htail
      obtain ⟨_, hrb_e, _, _⟩ := LReadbackIn.occurs_of_rbSub hsub1 h₁
      have hn1 : color e'.node ∉ (q' ++ cs₁).map Prod.fst := by
        generalize hst₁ : q' ++ cs₁ = st₁ at hrb_e
        cases hrb_e with
        | fan_aux1 _ _ hn' _ => subst hst₁; exact hn'
        | _ => simp_all
      exact ⟨cb_in, rfl, acc1' ++ wlab ⟨e'.node, .prin⟩, cb_in', hkeys,
        .fan_aux1 hsub1 hk hp hn1⟩
  | @fan_aux2 e' acc' st' cb' inFn' hprev hk hp hn ih =>
    cases q with
    | nil =>
      exfalso
      obtain ⟨r, hr⟩ := hbal₀ _ _ _ _ _ hprev
      rw [hr] at hcs
      have h1 := congrArg List.length hcs; simp at h1; omega
    | cons hd q' =>
      simp only [List.cons_append, List.cons.injEq] at hcs
      obtain ⟨rfl, htail⟩ := hcs
      obtain ⟨cb_in, rfl, acc1', cb_in', hkeys, hsub1⟩ := ih htail
      obtain ⟨_, hrb_e, _, _⟩ := LReadbackIn.occurs_of_rbSub hsub1 h₁
      have hn1 : color e'.node ∉ (q' ++ cs₁).map Prod.fst := by
        generalize hst₁ : q' ++ cs₁ = st₁ at hrb_e
        cases hrb_e with
        | fan_aux2 _ _ hn' _ => subst hst₁; exact hn'
        | _ => simp_all
      exact ⟨cb_in, rfl, acc1' ++ wlab ⟨e'.node, .prin⟩, cb_in', hkeys,
        .fan_aux2 hsub1 hk hp hn1⟩
  | @fan_prin_false e' acc' col st' cb' inFn' hprev hk hp hc ih =>
    obtain ⟨cb_in, rfl, acc1', cb_in', hkeys, hsub1⟩ :=
      ih (q := (col, false) :: q) (by simp [hcs])
    exact ⟨cb_in, rfl, acc1' ++ wlab ⟨e'.node, .aux1⟩, cb_in', hkeys,
      .fan_prin_false hsub1 hk hp hc⟩
  | @fan_prin_true e' acc' col st' cb' inFn' hprev hk hp hc ih =>
    obtain ⟨cb_in, rfl, acc1', cb_in', hkeys, hsub1⟩ :=
      ih (q := (col, true) :: q) (by simp [hcs])
    exact ⟨cb_in, rfl, acc1' ++ wlab ⟨e'.node, .aux2⟩, cb_in', hkeys,
      .fan_prin_true hsub1 hk hp hc⟩

/-! ## Section 5: Prepending Binders & Framing Fan Stacks on `LReadbackIn` -/

/-- Insert `extra` between `q` and `cs₀` on every local binder in `cb_in`. -/
def frameBinders (extra bs₀ : List Bool) (cb_in : List (NodeId × List Bool)) :
    List (NodeId × List Bool) :=
  cb_in.map fun (m, bs) =>
    if bs₀.isSuffixOf bs then (m, bs.take (bs.length - bs₀.length) ++ extra ++ bs₀)
    else (m, bs)

private theorem isSuffixOf_append_eq {α : Type} [DecidableEq α] (q s : List α) :
    (q ++ s).take ((q ++ s).length - s.length) = q := by
  rw [List.length_append, Nat.add_sub_cancel, List.take_left]

private theorem isSuffixOf_append_true (q s : List Bool) :
    s.isSuffixOf (q ++ s) = true := by
  simp [List.isSuffixOf]

theorem lookupBinderExact_append_none {l : NodeId} {bs : List Bool} :
    ∀ {xs ys : List (NodeId × List Bool)} (k : Nat),
      (∀ p ∈ xs, p ≠ (l, bs)) →
      lookupBinderExact l bs (xs ++ ys) k = lookupBinderExact l bs ys (k + xs.length)
  | [], _, k, _ => by simp
  | (m, t) :: xs, ys, k, h => by
    have hne : (m, t) ≠ (l, bs) := h (m, t) (by simp)
    have hf : (m == l && t == bs) = false := by
      cases hv : (m == l && t == bs)
      · rfl
      · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at hv; exact hne (by rw [hv.1, hv.2])
    simp only [List.cons_append, lookupBinderExact, hf, Bool.false_eq_true, ↓reduceIte,
      List.length_cons]
    rw [lookupBinderExact_append_none (k + 1) (fun p hp => h p (by simp [hp]))]
    congr 1; omega

theorem lookupBinderSuffix_append_none {l : NodeId} {bs : List Bool} :
    ∀ {xs ys : List (NodeId × List Bool)} (k : Nat),
      (∀ p ∈ xs, p.1 ≠ l) →
      lookupBinderSuffix l bs (xs ++ ys) k = lookupBinderSuffix l bs ys (k + xs.length)
  | [], _, k, _ => by simp
  | (m, t) :: xs, ys, k, h => by
    have hne : m ≠ l := h (m, t) (by simp)
    simp only [List.cons_append, lookupBinderSuffix, beq_false_of_ne hne, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, List.length_cons]
    rw [lookupBinderSuffix_append_none (k + 1) (fun p hp => h p (by simp [hp]))]
    congr 1; omega

theorem lookupBinderExact_shift_k {l : NodeId} {bs : List Bool} :
    ∀ {xs : List (NodeId × List Bool)} {k idx : Nat} (d : Nat),
      lookupBinderExact l bs xs k = some idx →
      lookupBinderExact l bs xs (k + d) = some (idx + d)
  | [], _, _, _, h => by simp [lookupBinderExact] at h
  | (m, t) :: xs, k, idx, d, h => by
    simp only [lookupBinderExact] at h ⊢
    by_cases hc : (m == l && t == bs) = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at h ⊢; subst h; rfl
    · simp only [hc] at h ⊢
      rw [show k + d + 1 = k + 1 + d by omega]
      exact lookupBinderExact_shift_k d h

theorem lookupBinderSuffix_shift_k {l : NodeId} {bs : List Bool} :
    ∀ {xs : List (NodeId × List Bool)} {k idx : Nat} (d : Nat),
      lookupBinderSuffix l bs xs k = some idx →
      lookupBinderSuffix l bs xs (k + d) = some (idx + d)
  | [], _, _, _, h => by simp [lookupBinderSuffix] at h
  | (m, t) :: xs, k, idx, d, h => by
    simp only [lookupBinderSuffix] at h ⊢
    by_cases hc : (m == l && t.isSuffixOf bs) = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at h ⊢; subst h; rfl
    · simp only [hc] at h ⊢
      rw [show k + d + 1 = k + 1 + d by omega]
      exact lookupBinderSuffix_shift_k d h

theorem lookupBinderExact_none_shift_k {l : NodeId} {bs : List Bool} :
    ∀ {xs : List (NodeId × List Bool)} {k : Nat} (d : Nat),
      lookupBinderExact l bs xs k = none →
      lookupBinderExact l bs xs (k + d) = none
  | [], _, _, _ => rfl
  | (m, t) :: xs, k, d, h => by
    simp only [lookupBinderExact] at h ⊢
    by_cases hc : (m == l && t == bs) = true
    · simp [hc] at h
    · simp only [hc] at h ⊢
      rw [show k + d + 1 = k + 1 + d by omega]
      exact lookupBinderExact_none_shift_k d h

theorem lookupBinder_shift_k {l : NodeId} {bs : List Bool} {xs : List (NodeId × List Bool)}
    {k idx : Nat} (d : Nat) (h : lookupBinder l bs xs k = some idx) :
    lookupBinder l bs xs (k + d) = some (idx + d) := by
  unfold lookupBinder at h ⊢
  cases he : lookupBinderExact l bs xs k with
  | some r =>
    rw [he] at h; simp only [Option.some.injEq] at h; subst h
    rw [lookupBinderExact_shift_k d he]
  | none =>
    rw [he] at h
    rw [lookupBinderExact_none_shift_k d he, lookupBinderSuffix_shift_k d h]

private theorem liftRen_shiftRen' (d c : Nat) :
    Term.liftRen (Term.shiftRen d c) = Term.shiftRen d (c + 1) := by
  funext k; cases k with
  | zero => simp [Term.liftRen, Term.shiftRen]
  | succ r =>
    simp only [Term.liftRen, Term.shiftRen]
    by_cases hr : r < c
    · simp [hr, show r + 1 < c + 1 by omega]
    · simp [hr, show ¬ (r + 1 < c + 1) by omega]; omega

/-- Prepending `pref` binders onto `bs₀` (with no fan-stack framing, i.e., depth-1 β-contraction)
shifts the readback term by `u.shift pref.length inL.length`. -/
theorem LReadbackIn.prepend_binders_only {g : Net} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {pref bs₀ : List (NodeId × List Bool)}
    (Inv : Endpoint → Label → List (Nat × Bool) → List (NodeId × List Bool) → Prop)
    (hlam : ∀ {e acc cs inL}, Inv e acc cs inL → g.kindOf e.node = .lam → e.port = .prin →
      Inv (g.get ⟨e.node, .aux2⟩) (wlab ⟨e.node, .aux2⟩) cs ((e.node, cs.map Prod.snd) :: inL))
    (hvar : ∀ {e acc cs inL idx}, Inv e acc cs inL → g.kindOf e.node = .lam → e.port = .aux1 →
      lookupBinder e.node (cs.map Prod.snd) (inL ++ bs₀) 0 = some idx →
      lookupBinder e.node (cs.map Prod.snd) (inL ++ pref ++ bs₀) 0 =
        some (Term.shiftRen pref.length inL.length idx))
    (happ : ∀ {e acc cs inL}, Inv e acc cs inL → g.kindOf e.node = .app → e.port = .aux1 →
      Inv (g.get ⟨e.node, .prin⟩) (wlab ⟨e.node, .prin⟩) cs inL ∧
      Inv (g.get ⟨e.node, .aux2⟩) (wlab ⟨e.node, .aux2⟩) cs inL)
    (hfaux : ∀ {e acc cs inL} (b : Bool), Inv e acc cs inL →
      g.kindOf e.node = .fan → e.port = FF.bp b → color e.node ∉ cs.map Prod.fst →
      Inv (g.get ⟨e.node, .prin⟩) (acc ++ wlab ⟨e.node, .prin⟩) ((color e.node, b) :: cs) inL)
    (hfprin : ∀ {e acc col cs inL} (b : Bool), Inv e acc ((col, b) :: cs) inL →
      g.kindOf e.node = .fan → e.port = .prin → color e.node = col →
      Inv (g.get ⟨e.node, FF.bp b⟩) (acc ++ wlab ⟨e.node, FF.bp b⟩) cs inL)
    {e acc cs inL u}
    (hinv : Inv e acc cs inL)
    (h : LReadbackIn g color wlab e acc cs (inL ++ bs₀) u) :
    LReadbackIn g color wlab e acc cs (inL ++ pref ++ bs₀) (u.shift pref.length inL.length) := by
  generalize hbs : inL ++ bs₀ = bs at h
  induction h generalizing inL with
  | @lam_prin e acc cs bs body hk hp hrec ih =>
    subst hbs
    simp only [LTerm.shift, LTerm.rename]
    refine .lam_prin hk hp ?_
    have hstep := ih (inL := (e.node, cs.map Prod.snd) :: inL) (hlam hinv hk hp) rfl
    simp only [LTerm.shift, List.length_cons, List.cons_append] at hstep
    rwa [liftRen_shiftRen']
  | @lam_var e acc cs bs idx hk hp hlu =>
    subst hbs
    exact .lam_var hk hp (hvar hinv hk hp hlu)
  | @app e acc cs bs fn ar hk hp hfn har ihf iha =>
    subst hbs
    have ⟨h1, h2⟩ := happ hinv hk hp
    exact .app hk hp (ihf h1 rfl) (iha h2 rfl)
  | @fan_aux1 e acc cs bs u hk hp hn hrec ih =>
    subst hbs
    exact .fan_aux1 hk hp hn (ih (hfaux false hinv hk hp hn) rfl)
  | @fan_aux2 e acc cs bs u hk hp hn hrec ih =>
    subst hbs
    exact .fan_aux2 hk hp hn (ih (hfaux true hinv hk hp hn) rfl)
  | @fan_prin_false e acc col cs bs u hk hp hc hrec ih =>
    subst hbs
    exact .fan_prin_false hk hp hc (ih (hfprin false hinv hk hp hc) rfl)
  | @fan_prin_true e acc col cs bs u hk hp hc hrec ih =>
    subst hbs
    exact .fan_prin_true hk hp hc (ih (hfprin true hinv hk hp hc) rfl)

/-- Prepending `pref` binders onto `bs₀` AND inserting `extra` above `cs₀` on a balanced
subderivation (depth-0 β-contraction) shifts the readback term by `u.shift pref.length inL.length`. -/
theorem LReadbackIn.frame_and_shift_balanced {g : Net} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {extra cs₀ : List (Nat × Bool)} {pref bs₀ : List (NodeId × List Bool)}
    (Inv : Endpoint → Label → List (Nat × Bool) →
      List (NodeId × List Bool) → List (NodeId × List Bool) → Prop)
    (hlam : ∀ {e acc q inL inL'}, Inv e acc q inL inL' → g.kindOf e.node = .lam → e.port = .prin →
      Inv (g.get ⟨e.node, .aux2⟩) (wlab ⟨e.node, .aux2⟩) q
        ((e.node, (q ++ cs₀).map Prod.snd) :: inL)
        ((e.node, (q ++ extra ++ cs₀).map Prod.snd) :: inL'))
    (hvar : ∀ {e acc q inL inL' idx}, Inv e acc q inL inL' → g.kindOf e.node = .lam → e.port = .aux1 →
      lookupBinder e.node ((q ++ cs₀).map Prod.snd) (inL ++ bs₀) 0 = some idx →
      lookupBinder e.node ((q ++ extra ++ cs₀).map Prod.snd) (inL' ++ pref ++ bs₀) 0 =
        some (Term.shiftRen pref.length inL.length idx))
    (happ : ∀ {e acc q inL inL'}, Inv e acc q inL inL' → g.kindOf e.node = .app → e.port = .aux1 →
      Inv (g.get ⟨e.node, .prin⟩) (wlab ⟨e.node, .prin⟩) q inL inL' ∧
      Inv (g.get ⟨e.node, .aux2⟩) (wlab ⟨e.node, .aux2⟩) q inL inL')
    (hfaux : ∀ {e acc q inL inL'} (b : Bool), Inv e acc q inL inL' →
      g.kindOf e.node = .fan → e.port = FF.bp b → color e.node ∉ (q ++ cs₀).map Prod.fst →
      color e.node ∉ extra.map Prod.fst ∧
      Inv (g.get ⟨e.node, .prin⟩) (acc ++ wlab ⟨e.node, .prin⟩)
        ((color e.node, b) :: q) inL inL')
    (hfprin : ∀ {e acc q inL inL' col cs'} (b : Bool), Inv e acc q inL inL' →
      g.kindOf e.node = .fan → e.port = .prin → color e.node = col →
      q ++ cs₀ = (col, b) :: cs' →
      ∃ q', q = (col, b) :: q' ∧
        Inv (g.get ⟨e.node, FF.bp b⟩) (acc ++ wlab ⟨e.node, FF.bp b⟩) q' inL inL')
    {e acc q inL inL' u}
    (hinv : Inv e acc q inL inL')
    (h : LReadbackIn g color wlab e acc (q ++ cs₀) (inL ++ bs₀) u) :
    LReadbackIn g color wlab e acc (q ++ extra ++ cs₀) (inL' ++ pref ++ bs₀)
      (u.shift pref.length inL.length) := by
  generalize hst : q ++ cs₀ = st at h
  generalize hbs : inL ++ bs₀ = bs at h
  induction h generalizing q inL inL' with
  | @lam_prin e acc st bs body hk hp hrec ih =>
    subst hst hbs
    simp only [LTerm.shift, LTerm.rename]
    refine .lam_prin hk hp ?_
    have hstep := ih (q := q) (inL := (e.node, (q ++ cs₀).map Prod.snd) :: inL)
      (inL' := (e.node, (q ++ extra ++ cs₀).map Prod.snd) :: inL') (hlam hinv hk hp) rfl rfl
    simp only [LTerm.shift, List.length_cons, List.cons_append] at hstep
    rwa [liftRen_shiftRen']
  | @lam_var e acc st bs idx hk hp hlu =>
    subst hst hbs
    exact .lam_var hk hp (hvar hinv hk hp hlu)
  | @app e acc st bs fn ar hk hp hfn har ihf iha =>
    subst hst hbs
    have ⟨h1, h2⟩ := happ hinv hk hp
    exact .app hk hp (ihf h1 rfl rfl) (iha h2 rfl rfl)
  | @fan_aux1 e acc st bs u hk hp hn hrec ih =>
    subst hst hbs
    obtain ⟨hn_ext, hinv'⟩ := hfaux false hinv hk hp hn
    have hn' : color e.node ∉ (q ++ extra ++ cs₀).map Prod.fst := by
      simp only [List.map_append, List.mem_append, not_or] at hn ⊢
      exact ⟨⟨hn.1, hn_ext⟩, hn.2⟩
    refine .fan_aux1 hk hp hn' ?_
    simpa only [List.cons_append] using ih hinv' (by simp) rfl
  | @fan_aux2 e acc st bs u hk hp hn hrec ih =>
    subst hst hbs
    obtain ⟨hn_ext, hinv'⟩ := hfaux true hinv hk hp hn
    have hn' : color e.node ∉ (q ++ extra ++ cs₀).map Prod.fst := by
      simp only [List.map_append, List.mem_append, not_or] at hn ⊢
      exact ⟨⟨hn.1, hn_ext⟩, hn.2⟩
    refine .fan_aux2 hk hp hn' ?_
    simpa only [List.cons_append] using ih hinv' (by simp) rfl
  | @fan_prin_false e acc col cs' bs u hk hp hc hrec ih =>
    subst hbs
    obtain ⟨q', rfl, hinv'⟩ := hfprin false hinv hk hp hc hst
    simp only [List.cons_append, List.cons.injEq, true_and] at hst
    exact .fan_prin_false hk hp hc (ih hinv' hst rfl)
  | @fan_prin_true e acc col cs' bs u hk hp hc hrec ih =>
    subst hbs
    obtain ⟨q', rfl, hinv'⟩ := hfprin true hinv hk hp hc hst
    simp only [List.cons_append, List.cons.injEq, true_and] at hst
    exact .fan_prin_true hk hp hc (ih hinv' hst rfl)

end EAL1
end LambdaEval
