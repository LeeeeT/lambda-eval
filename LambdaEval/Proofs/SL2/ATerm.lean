import LambdaEval.Proofs.SL2.SL2Typed
import LambdaEval.Proofs.SL2.InitRB

/-!
# Annotated Terms from EAL₁ Derivations

An `ATerm` is a term whose `λ`/`@` nodes carry a depth and their EAL types. `AT Γ t s` is a
syntax-directed typing of the net `termToNet` builds: `s` is the type of the parent port, `Γ` the
types of the binder ports (`λ`'s `aux1`) of the free variables, and every link is `Compat`.

`HasEALType.toAT` extracts such an annotation from any derivation of box depth `≤ 1`; the
contraction discipline (only `!A` is duplicated) becomes the side condition on `λ` that a binder
used twice has a `!` type (`HasEALType.occ_two`).
-/

namespace LambdaEval
namespace SL2
namespace Net

open Term

/-! ## Occurrence counts -/

/-- Number of free occurrences of the index `k`. -/
def occ : Term → Nat → Nat
  | .var n, k => if n = k then 1 else 0
  | .lam b, k => occ b (k + 1)
  | .app f a, k => occ f k + occ a k

/-- An occurrence after renaming comes from an occurrence before. -/
theorem occ_rename_pos : ∀ (t : Term) (ρ : Nat → Nat) (k : Nat), 1 ≤ occ (t.rename ρ) k →
    ∃ j, ρ j = k ∧ 1 ≤ occ t j
  | .var n, ρ, k, h => by
    simp only [rename, occ] at h
    split at h
    · exact ⟨n, by assumption, by simp [occ]⟩
    · omega
  | .lam b, ρ, k, h => by
    simp only [rename, occ] at h
    obtain ⟨j, hj, hj'⟩ := occ_rename_pos b _ _ h
    cases j with
    | zero => simp [liftRen] at hj
    | succ m => exact ⟨m, by simpa [liftRen] using hj, by simpa [occ] using hj'⟩
  | .app f a, ρ, k, h => by
    simp only [rename, occ] at h
    by_cases hf : 1 ≤ occ (f.rename ρ) k
    · obtain ⟨j, hj, hj'⟩ := occ_rename_pos f ρ k hf
      exact ⟨j, hj, by simp [occ]; omega⟩
    · obtain ⟨j, hj, hj'⟩ := occ_rename_pos a ρ k (by omega)
      exact ⟨j, hj, by simp [occ]; omega⟩

/-- Two occurrences after renaming: one variable used twice, or two variables merged. -/
theorem occ_rename_two : ∀ (t : Term) (ρ : Nat → Nat) (k : Nat), 2 ≤ occ (t.rename ρ) k →
    (∃ j, ρ j = k ∧ 2 ≤ occ t j) ∨
      ∃ j j', j ≠ j' ∧ ρ j = k ∧ ρ j' = k ∧ 1 ≤ occ t j ∧ 1 ≤ occ t j'
  | .var n, ρ, k, h => by
    simp only [rename, occ] at h; split at h <;> omega
  | .lam b, ρ, k, h => by
    simp only [rename, occ] at h
    rcases occ_rename_two b _ _ h with ⟨j, hj, hj'⟩ | ⟨j, j', hne, hj, hj2, h1, h2⟩
    · cases j with
      | zero => simp [liftRen] at hj
      | succ m => exact Or.inl ⟨m, by simpa [liftRen] using hj, by simpa [occ] using hj'⟩
    · cases j with
      | zero => simp [liftRen] at hj
      | succ m =>
        cases j' with
        | zero => simp [liftRen] at hj2
        | succ m' =>
          exact Or.inr ⟨m, m', by omega, by simpa [liftRen] using hj, by simpa [liftRen] using hj2,
            by simpa [occ] using h1, by simpa [occ] using h2⟩
  | .app f a, ρ, k, h => by
    simp only [rename, occ] at h
    by_cases hf : 2 ≤ occ (f.rename ρ) k
    · rcases occ_rename_two f ρ k hf with ⟨j, hj, hj'⟩ | ⟨j, j', hne, hj, hj2, h1, h2⟩
      · exact Or.inl ⟨j, hj, by simp [occ]; omega⟩
      · exact Or.inr ⟨j, j', hne, hj, hj2, by simp [occ]; omega, by simp [occ]; omega⟩
    by_cases ha : 2 ≤ occ (a.rename ρ) k
    · rcases occ_rename_two a ρ k ha with ⟨j, hj, hj'⟩ | ⟨j, j', hne, hj, hj2, h1, h2⟩
      · exact Or.inl ⟨j, hj, by simp [occ]; omega⟩
      · exact Or.inr ⟨j, j', hne, hj, hj2, by simp [occ]; omega, by simp [occ]; omega⟩
    obtain ⟨j, hj, h1⟩ := occ_rename_pos f ρ k (by omega)
    obtain ⟨j', hj', h2⟩ := occ_rename_pos a ρ k (by omega)
    by_cases he : j = j'
    · subst he; exact Or.inl ⟨j, hj, by simp [occ]; omega⟩
    · exact Or.inr ⟨j, j', he, hj, hj', by simp [occ]; omega, by simp [occ]; omega⟩

/-- Renaming by a map that hits `k` exactly at `j` preserves the count. -/
theorem occ_rename_exact : ∀ (t : Term) (ρ : Nat → Nat) (j k : Nat), (∀ n, ρ n = k ↔ n = j) →
    occ (t.rename ρ) k = occ t j
  | .var n, ρ, j, k, h => by simp only [rename, occ]; by_cases hn : n = j <;> simp [hn, h]
  | .lam b, ρ, j, k, h => by
    simp only [rename, occ]
    refine occ_rename_exact b _ _ _ fun n => ?_
    cases n with
    | zero => simp [liftRen]
    | succ m => simp [liftRen, h]
  | .app f a, ρ, j, k, h => by
    simp only [rename, occ]; rw [occ_rename_exact f ρ j k h, occ_rename_exact a ρ j k h]

theorem occ_liftRen (b : Term) (ρ : Nat → Nat) : occ (b.rename (liftRen ρ)) 0 = occ b 0 :=
  occ_rename_exact b _ 0 0 fun n => by cases n <;> simp [liftRen]

/-! ## Linearity of EAL derivations -/

/-- Variables outside the context do not occur. -/
theorem _root_.LambdaEval.HasEALType.occ_out {d : ℕ∞} {Γ : List EALType} {t : Term} {A : EALType}
    (h : HasEALType d Γ t A) : ∀ i, Γ.length ≤ i → occ t i = 0 := by
  induction h with
  | var A => intro i hi; simp at hi; simp [occ]; omega
  | lam _ ih => intro i hi; simp only [occ]; exact ih _ (by simp; omega)
  | @app _ Γ₁ Γ₂ f a A B _ _ ihf iha =>
    intro i hi
    simp only [List.length_append] at hi
    simp only [occ, Term.shift]
    rw [ihf i (by omega)]
    by_contra hc
    obtain ⟨j, hj, hj'⟩ := occ_rename_pos a (shiftRen Γ₁.length 0) i (by omega)
    simp [shiftRen] at hj
    rw [iha j (by omega)] at hj'; omega
  | prom _ ih => intro i hi; exact ih i (by simpa using hi)
  | @struct _ Γ Δ t B ρ _ hρ _ ih =>
    intro i hi
    by_contra hc
    obtain ⟨j, hj, hj'⟩ := occ_rename_pos t ρ i (by omega)
    by_cases hjl : j < Γ.length
    · have := hρ j Γ[j] (List.getElem?_eq_getElem hjl)
      rw [hj] at this
      have := (List.getElem?_eq_some_iff.mp this).1; omega
    · rw [ih j (by omega)] at hj'; omega

theorem _root_.LambdaEval.HasEALType.occ_lt {d : ℕ∞} {Γ : List EALType} {t : Term} {A : EALType}
    (h : HasEALType d Γ t A) {i : Nat} (hi : 1 ≤ occ t i) : i < Γ.length := by
  by_contra c; rw [h.occ_out i (by omega)] at hi; omega

/-- **Only `!`-types are used twice.** -/
theorem _root_.LambdaEval.HasEALType.occ_two {d : ℕ∞} {Γ : List EALType} {t : Term} {A : EALType}
    (h : HasEALType d Γ t A) : ∀ i, 2 ≤ occ t i → ∃ C, Γ[i]? = some (.bang C) := by
  induction h with
  | var A => intro i hi; simp only [occ] at hi; split at hi <;> omega
  | lam _ ih => intro i hi; simpa using ih (i + 1) hi
  | @app _ Γ₁ Γ₂ f a A B hf ha ihf iha =>
    intro i hi
    simp only [occ, Term.shift] at hi
    by_cases hlt : i < Γ₁.length
    · have h0 : occ (a.rename (shiftRen Γ₁.length 0)) i = 0 := by
        by_contra hc
        obtain ⟨j, hj, -⟩ := occ_rename_pos a (shiftRen Γ₁.length 0) i (by omega)
        simp [shiftRen] at hj; omega
      obtain ⟨C, hC⟩ := ihf i (by omega)
      exact ⟨C, by rw [List.getElem?_append_left hlt]; exact hC⟩
    · have h0 := hf.occ_out i (by omega)
      rcases occ_rename_two a (shiftRen Γ₁.length 0) i (by omega) with ⟨j, hj, hj'⟩ | ⟨j, j', hne, hj, hj2, -, -⟩
      · simp [shiftRen] at hj
        obtain ⟨C, hC⟩ := iha j hj'
        exact ⟨C, by rw [List.getElem?_append_right (by omega)]; rw [← hC]; congr 1; omega⟩
      · simp [shiftRen] at hj hj2; omega
  | @prom _ Γ t B hd ih =>
    intro i hi
    have hlt := hd.occ_lt (i := i) (by omega)
    exact ⟨Γ[i], by simp [hlt]⟩
  | @struct _ Γ Δ t B ρ hd hρ hc ih =>
    intro i hi
    rcases occ_rename_two t ρ i hi with ⟨j, hj, hj'⟩ | ⟨j, j', hne, hj, hj2, h1, h2⟩
    · obtain ⟨C, hC⟩ := ih j hj'
      exact ⟨C, by rw [← hj]; exact hρ _ _ hC⟩
    · have hl := hd.occ_lt h1
      have hl' := hd.occ_lt h2
      obtain ⟨C, hC⟩ := hc j j' hl hl' (by rw [hj, hj2]) hne
      exact ⟨C, by rw [← hj]; exact hρ _ _ hC⟩

/-! ## Annotated terms -/

/-- A term whose `λ`/`@` nodes carry their depth and EAL types: `lam d A B` is `λx:A. _ : B`,
`app d A B` applies an `A ⊸ B`. -/
inductive ATerm where
  | var (n : Nat)
  | lam (d : Bool) (A B : EALType) (b : ATerm)
  | app (d : Bool) (A B : EALType) (f a : ATerm)

namespace ATerm

def erase : ATerm → Term
  | .var n => .var n
  | .lam _ _ _ b => .lam b.erase
  | .app _ _ _ f a => .app f.erase a.erase

/-- The depth marking. -/
def toD : ATerm → DTerm
  | .var n => .var n
  | .lam d _ _ b => .lam d b.toD
  | .app d _ _ f a => .app d f.toD a.toD

theorem toD_erase : ∀ t : ATerm, t.toD.erase = t.erase
  | .var _ => rfl
  | .lam _ _ _ b => by simp [toD, erase, DTerm.erase, toD_erase b]
  | .app _ _ _ f a => by simp [toD, erase, DTerm.erase, toD_erase f, toD_erase a]

def rename (ρ : Nat → Nat) : ATerm → ATerm
  | .var n => .var (ρ n)
  | .lam d A B b => .lam d A B (b.rename (liftRen ρ))
  | .app d A B f a => .app d A B (f.rename ρ) (a.rename ρ)

theorem erase_rename : ∀ (t : ATerm) (ρ : Nat → Nat), (t.rename ρ).erase = t.erase.rename ρ
  | .var _, _ => rfl
  | .lam _ _ _ b, ρ => by simp [rename, erase, Term.rename, erase_rename b]
  | .app _ _ _ f a, ρ => by simp [rename, erase, Term.rename, erase_rename f, erase_rename a]

end ATerm

/-- **Syntax-directed net typing.** `AT Γ t s`: `t` plugs into a parent port of type `s`. -/
inductive AT : List PT → ATerm → PT → Prop
  | var {Γ : List PT} {n : Nat} {s t : PT} : Γ[n]? = some s → Compat s t → AT Γ (.var n) t
  | lam {Γ : List PT} {d : Bool} {A B : EALType} {b : ATerm} {t : PT} :
      Compat (d, .arr A B) t → (t.1 = true → d = true) → AT ((d, A) :: Γ) b (d, B) →
      (2 ≤ occ b.erase 0 → ∃ C, A = .bang C) → AT Γ (.lam d A B b) t
  | app {Γ : List PT} {d : Bool} {A B : EALType} {f a : ATerm} {t : PT} :
      Compat (d, B) t → (t.1 = true → d = true) → AT Γ f (d, .arr A B) → AT Γ a (d, A) →
      AT Γ (.app d A B f a) t

theorem AT.retarget {Γ : List PT} {t : ATerm} {s s' : PT} (h : AT Γ t s) (hc : Compat s s')
    (hd : s'.1 = true → s.1 = true) : AT Γ t s' := by
  cases h with
  | var h1 h2 => exact .var h1 (h2.trans hc)
  | lam h1 h2 h3 h4 => exact .lam (h1.trans hc) (fun h => h2 (hd h)) h3 h4
  | app h1 h2 h3 h4 => exact .app (h1.trans hc) (fun h => h2 (hd h)) h3 h4

theorem AT.rename {Γ : List PT} {t : ATerm} {s : PT} (h : AT Γ t s) :
    ∀ (Δ : List PT) (ρ : Nat → Nat), (∀ n x, Γ[n]? = some x → Δ[ρ n]? = some x) →
    AT Δ (t.rename ρ) s := by
  induction h with
  | var h1 h2 => intro Δ ρ hρ; exact .var (hρ _ _ h1) h2
  | @lam Γ d A B b t h1 h2 _ h4 ih =>
    intro Δ ρ hρ
    refine .lam h1 h2 (ih _ _ fun n x hn => ?_) ?_
    · cases n with
      | zero => simpa [liftRen] using hn
      | succ k => simpa [liftRen] using hρ k x hn
    · rw [ATerm.erase_rename, occ_liftRen]; exact h4
  | app h1 h2 _ _ ihf iha => intro Δ ρ hρ; exact .app h1 h2 (ihf Δ ρ hρ) (iha Δ ρ hρ)

/-- **Monotone depths.** -/
theorem AT.mono {Γ : List PT} {t : ATerm} {s : PT} (h : AT Γ t s) : t.toD.Mono s.1 := by
  induction h with
  | var => trivial
  | @lam Γ d A B b t _ h2 _ _ ih =>
    refine ⟨h2, ?_⟩
    have : (t.1 || d) = d := by cases ht : t.1 <;> simp_all
    rw [this]; exact ih
  | @app Γ d A B f a t _ h2 _ _ ihf iha =>
    refine ⟨h2, ?_, ?_⟩ <;> have : (t.1 || d) = d := by cases ht : t.1 <;> simp_all
    · rw [this]; exact ihf
    · rw [this]; exact iha

theorem rename_id' (t : Term) : t.rename id = t := by
  have h : ∀ ρ : Nat → Nat, (∀ n, ρ n = n) → ∀ t : Term, t.rename ρ = t := by
    intro ρ hρ t
    induction t generalizing ρ with
    | var n => simp [Term.rename, hρ]
    | lam b ih => simp only [Term.rename]; rw [ih _ (fun n => by cases n <;> simp [liftRen, hρ])]
    | app f a ihf iha => simp [Term.rename, ihf _ hρ, iha _ hρ]
  exact h id (fun _ => rfl) t

theorem enat_succ_ne_zero (d : ℕ∞) (h : d + 1 = 0) : False := by
  induction d using ENat.recTopCoe with
  | top => change (⊤ : ℕ∞) = 0 at h; exact ENat.top_ne_zero h
  | coe n =>
    have : ((n + 1 : ℕ) : ℕ∞) = ((0 : ℕ) : ℕ∞) := by rw [ENat.natCast_add, ENat.natCast_one]; exact h
    have := ENat.natCast_inj.mp this; omega

theorem enat_succ_le_one (d : ℕ∞) (h : d + 1 ≤ 1) : d = 0 := by
  induction d using ENat.recTopCoe with
  | top => change (⊤ : ℕ∞) ≤ 1 at h; exact absurd (top_le_iff.mp h).symm ENat.top_ne_one
  | coe n =>
    have : ((n + 1 : ℕ) : ℕ∞) ≤ ((1 : ℕ) : ℕ∞) := by
      rw [ENat.natCast_add, ENat.natCast_one]; exact h
    have := ENat.natCast_le_natCast.mp this
    have : n = 0 := by omega
    subst this; rfl

/-- **Extraction.** A derivation of box depth `0` types the term at any uniform depth `x`; one of
box depth `≤ 1` types it at depth `0`, its boxes at depth `1`. -/
theorem _root_.LambdaEval.HasEALType.toAT {d : ℕ∞} {Γ : List EALType} {t : Term} {A : EALType}
    (h : HasEALType d Γ t A) : ∀ (x : Bool) (Γ' : List PT), (d = 0 ∨ (d ≤ 1 ∧ x = false)) →
    Γ'.length = Γ.length → (∀ (i : Nat) (s : PT) (C : EALType), Γ'[i]? = some s → Γ[i]? = some C → Compat s (x, C)) →
    ∃ a : ATerm, a.erase = t ∧ AT Γ' a (x, A) := by
  induction h with
  | var A =>
    intro x Γ' _ hl hc
    obtain ⟨s, hs⟩ : ∃ s, Γ'[0]? = some s := by
      cases Γ' with
      | nil => simp at hl
      | cons s _ => exact ⟨s, rfl⟩
    exact ⟨.var 0, rfl, .var hs (hc 0 s A hs rfl)⟩
  | @lam _ Γ b A B hb ih =>
    intro x Γ' hd hl hc
    obtain ⟨b', hb', hat⟩ := ih x ((x, A) :: Γ') hd (by simp [hl])
      (fun (i : Nat) (s : PT) (C : EALType) h1 h2 => by
      cases i with
      | zero => simp at h1 h2; subst h1; subst h2; exact Compat.refl _
      | succ k => simp at h1 h2; exact hc k s C h1 h2)
    refine ⟨.lam x A B b', by simp [ATerm.erase, hb'], .lam (Compat.refl _) (fun h => h) hat ?_⟩
    intro h2
    rw [hb'] at h2
    obtain ⟨C, hC⟩ := hb.occ_two 0 h2
    exact ⟨C, by simpa using hC⟩
  | @app _ Γ₁ Γ₂ f a A B hf ha ihf iha =>
    intro x Γ' hd hl hc
    simp only [List.length_append] at hl
    obtain ⟨f', hf', hatf⟩ := ihf x (Γ'.take Γ₁.length) hd (by simp; omega) (fun (i : Nat) (s : PT) (C : EALType) h1 h2 => by
      have hi : i < Γ₁.length := by
        have := (List.getElem?_eq_some_iff.mp h2).1; exact this
      rw [List.getElem?_take, if_pos hi] at h1
      exact hc i s C h1 (by rw [List.getElem?_append_left hi]; exact h2))
    obtain ⟨a', ha', hata⟩ := iha x (Γ'.drop Γ₁.length) hd (by simp; omega) (fun (i : Nat) (s : PT) (C : EALType) h1 h2 => by
      rw [List.getElem?_drop] at h1
      exact hc _ s C h1 (by rw [List.getElem?_append_right (by omega)]; simpa using h2))
    refine ⟨.app x A B (f'.rename id) (a'.rename (shiftRen Γ₁.length 0)), ?_, ?_⟩
    · simp [ATerm.erase, ATerm.erase_rename, hf', ha', rename_id', Term.shift]
    · refine .app (Compat.refl _) (fun h => h) (hatf.rename Γ' id fun n s hn => ?_)
        (hata.rename Γ' _ fun n s hn => ?_)
      · have hi : n < Γ₁.length := by
          rw [List.getElem?_take] at hn; split at hn
          · assumption
          · cases hn
        rw [List.getElem?_take, if_pos hi] at hn; exact hn
      · rw [List.getElem?_drop] at hn
        simp only [shiftRen, Nat.not_lt_zero, if_false]
        rw [Nat.add_comm]; exact hn
  | @prom d Γ t B hd ih =>
    intro x Γ' hdd hl hc
    have hd0 : d = 0 ∧ x = false := by
      rcases hdd with h | ⟨h, hx⟩
      · exact (enat_succ_ne_zero d h).elim
      · exact ⟨enat_succ_le_one d h, hx⟩
    obtain ⟨rfl, rfl⟩ := hd0
    obtain ⟨t', ht', hat⟩ := ih true Γ' (Or.inl rfl) (by simpa using hl) (fun (i : Nat) (s : PT) (C : EALType) h1 h2 => by
      have := hc i s (.bang C) h1 (by simp [h2])
      exact this.trans (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    exact ⟨t', ht', hat.retarget (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) (by simp)⟩
  | @struct d Γ Δ t B ρ hd hρ hcon ih =>
    intro x Δ' hdd hl hc
    let Γ' : List PT := (List.range Γ.length).map fun i => Δ'.getD (ρ i) (false, .base 0)
    have hΓ' : ∀ i, i < Γ.length → Γ'[i]? = Δ'[ρ i]? := by
      intro i hi
      have hlt : ρ i < Δ'.length := by
        have := hρ i Γ[i] (List.getElem?_eq_getElem hi)
        rw [hl]; exact (List.getElem?_eq_some_iff.mp this).1
      simp [Γ', hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    obtain ⟨t', ht', hat⟩ := ih x Γ' hdd (by simp [Γ']) (fun (i : Nat) (s : PT) (C : EALType) h1 h2 => by
      have hi : i < Γ.length := (List.getElem?_eq_some_iff.mp h2).1
      rw [hΓ' i hi] at h1
      exact hc _ s C h1 (hρ i C h2))
    refine ⟨t'.rename ρ, by rw [ATerm.erase_rename, ht'], hat.rename Δ' ρ fun n s hn => ?_⟩
    have hi : n < Γ.length := by
      have := (List.getElem?_eq_some_iff.mp hn).1; simpa [Γ'] using this
    rw [← hΓ' n hi]; exact hn

/-- **An EAL₁-typable closed term has an annotation**, with root parent port at depth `0`. -/
theorem _root_.LambdaEval.IsEALTypable.toAT {t : Term} (h : IsEALTypable 1 t) :
    ∃ (a : ATerm) (A : EALType), a.erase = t ∧ AT [] a (false, A) := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨a, ha, hat⟩ := hA.toAT false [] (Or.inr ⟨le_rfl, rfl⟩) rfl (by simp)
  exact ⟨a, A, ha, hat⟩

end Net
end SL2
end LambdaEval
