import LambdaEval.Defs.Reduction
import LambdaEval.Proofs.Confluence

/-!
# Labeled λ-Calculus (Lévy Labels), Confluence, and Leftmost-Outermost Bounds

Implements Lévy's labeled λ-calculus (`LTerm` with `Label := List Letter`) purely as a
proof tool for bounding the number of `@`-`λ` steps and leftmost-outermost spine size
of needed interaction-net reduction on `EAL₁`:

1. `LParStep F`: label-restricted parallel β-reduction (`F : Label → Prop`) and its
   direct 1-step diamond + Church–Rosser confluence (`LParSteps.confluence`).
2. `headRedexLabel`: exact leftmost-outermost redex label, proved invariant under any
   `LParStep F` with `¬ F α` (`LParStep.headRedexLabel_preserved`), yielding
   `headRedexLabel_mem_of_normalizes`.
3. `lFullStep β` and `WellLabeled Done u`: contracting ALL redexes of label `β` preserves
   `WellLabeled (β :: Done)` and guarantees `β ∉ Done` (Lévy uniqueness / linearity!).
4. Main corollaries:
   - `lfull_needed_count_le`: any sequence of `B` leftmost-outermost `lFullStep`s from
     `freshLabel t` satisfies `B ≤ L` for every `NormalizesIn BetaStep L t nf`.
   - `loSize_le_of_lparSteps`: for every `WellLabeled Done u` with `LParSteps (· ∈ F) u n̂f`
     and normal `n̂f`, `u.loSize ≤ F.length + n̂f.erase.size`.
-/

namespace LambdaEval
namespace EAL1

/-! ## Section 1: Letters, Labels, and Labeled λ-Terms -/

/-- Atomic or redex-history letters in a Lévy label. -/
inductive Letter : Type where
  | atom (id : Nat)
  | over (l : List Letter)
  | under (l : List Letter)
  deriving Repr

/-- A Lévy label is a list of letters (associative concatenation via `++`). -/
abbrev Label := List Letter

mutual
  def Letter.decEq : (a b : Letter) → Decidable (a = b)
    | .atom i, .atom j =>
      if h : i = j then isTrue (h ▸ rfl)
      else isFalse (fun heq => by cases heq; exact h rfl)
    | .over l₁, .over l₂ =>
      match labelDecEq l₁ l₂ with
      | isTrue h => isTrue (h ▸ rfl)
      | isFalse h => isFalse (fun heq => by cases heq; exact h rfl)
    | .under l₁, .under l₂ =>
      match labelDecEq l₁ l₂ with
      | isTrue h => isTrue (h ▸ rfl)
      | isFalse h => isFalse (fun heq => by cases heq; exact h rfl)
    | .atom _, .over _ => isFalse (fun h => by cases h)
    | .atom _, .under _ => isFalse (fun h => by cases h)
    | .over _, .atom _ => isFalse (fun h => by cases h)
    | .over _, .under _ => isFalse (fun h => by cases h)
    | .under _, .atom _ => isFalse (fun h => by cases h)
    | .under _, .over _ => isFalse (fun h => by cases h)

  def labelDecEq : (l₁ l₂ : List Letter) → Decidable (l₁ = l₂)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (fun h => by cases h)
    | _ :: _, [] => isFalse (fun h => by cases h)
    | x :: xs, y :: ys =>
      match Letter.decEq x y, labelDecEq xs ys with
      | isTrue hx, isTrue hxs => isTrue (hx ▸ hxs ▸ rfl)
      | isFalse hx, _ => isFalse (fun h => by cases h; exact hx rfl)
      | _, isFalse hxs => isFalse (fun h => by cases h; exact hxs rfl)
end

instance : DecidableEq Letter := Letter.decEq

-- Structural size of a `Letter` / `Label`, strictly decreasing into `over`/`under`.
mutual
  def Letter.size : Letter → Nat
    | .atom _  => 1
    | .over l  => 1 + labelSize l
    | .under l => 1 + labelSize l

  def labelSize : Label → Nat
    | [] => 0
    | x :: xs => x.size + labelSize xs
end

theorem labelSize_append (l₁ l₂ : Label) :
    labelSize (l₁ ++ l₂) = labelSize l₁ + labelSize l₂ := by
  induction l₁ with
  | nil => simp [labelSize]
  | cons x xs ih => simp [labelSize, ih, Nat.add_assoc]

-- Does `β` appear inside `x` (or `l`) as the argument of some `over`/`under`?
mutual
  def Letter.mentions (β : Label) : Letter → Prop
    | .atom _  => False
    | .over l  => l = β ∨ labelMentions β l
    | .under l => l = β ∨ labelMentions β l

  def labelMentions (β : Label) : Label → Prop
    | [] => False
    | x :: xs => x.mentions β ∨ labelMentions β xs
end

theorem labelMentions_append {β l₁ l₂ : Label} :
    labelMentions β (l₁ ++ l₂) ↔ labelMentions β l₁ ∨ labelMentions β l₂ := by
  induction l₁ with
  | nil => simp [labelMentions]
  | cons x xs ih =>
    simp only [List.cons_append, labelMentions, ih, or_assoc]

theorem labelMentions_size_lt :
    (∀ (x : Letter) (β : Label), x.mentions β → labelSize β < x.size) ∧
    (∀ (l : Label) (β : Label), labelMentions β l → labelSize β < labelSize l) := by
  suffices ∀ n,
      (∀ x : Letter, x.size ≤ n → ∀ β, x.mentions β → labelSize β < x.size) ∧
      (∀ l : Label, labelSize l ≤ n → ∀ β, labelMentions β l → labelSize β < labelSize l) by
    exact ⟨fun x β h => (this x.size).1 x (Nat.le_refl _) β h,
           fun l β h => (this (labelSize l)).2 l (Nat.le_refl _) β h⟩
  intro n
  induction n with
  | zero =>
    constructor
    · intro x hx; cases x <;> simp [Letter.size] at hx
    · intro l hl β hm; cases l with
      | nil => cases hm
      | cons x xs =>
        simp only [labelSize] at hl
        cases x <;> simp [Letter.size] at hl
  | succ k ih =>
    constructor
    · intro x hx β hm
      cases x with
      | atom _ => cases hm
      | over l =>
        simp only [Letter.size] at hx ⊢
        rcases hm with rfl | hm'
        · omega
        · have := ih.2 l (by omega) β hm'; omega
      | under l =>
        simp only [Letter.size] at hx ⊢
        rcases hm with rfl | hm'
        · omega
        · have := ih.2 l (by omega) β hm'; omega
    · intro l hl β hm
      cases l with
      | nil => cases hm
      | cons x xs =>
        simp only [labelSize] at hl ⊢
        have hxpos : 1 ≤ x.size := by cases x <;> simp [Letter.size]
        rcases hm with hm1 | hm2
        · cases x with
          | atom _ => cases hm1
          | over l' =>
            simp only [Letter.size] at hl ⊢
            rcases hm1 with rfl | hm'
            · omega
            · have := ih.2 l' (by omega) β hm'; omega
          | under l' =>
            simp only [Letter.size] at hl ⊢
            rcases hm1 with rfl | hm'
            · omega
            · have := ih.2 l' (by omega) β hm'; omega
        · have := ih.2 xs (by omega) β hm2; omega

theorem not_labelMentions_self (β : Label) : ¬ labelMentions β β := fun h =>
  Nat.lt_irrefl _ (labelMentions_size_lt.2 β β h)

theorem labelMentions_over_self (β : Label) : labelMentions β [.over β] :=
  Or.inl (Or.inl rfl)

theorem labelMentions_under_self (β : Label) : labelMentions β [.under β] :=
  Or.inl (Or.inl rfl)

/-- If two lists share no `Letter.over β` or `Letter.under β` in their prefixes `p₁, p₂`,
then matching on the first `over β` / `under β` uniquely recovers the prefix and marker kind. -/
theorem split_first_marker {β : Label} {p₁ p₂ r₁ r₂ : Label} {m₁ m₂ : Letter}
    (hm₁ : m₁ = .over β ∨ m₁ = .under β)
    (hm₂ : m₂ = .over β ∨ m₂ = .under β)
    (hp₁ : ¬ labelMentions β p₁) (hp₂ : ¬ labelMentions β p₂)
    (heq : p₁ ++ m₁ :: r₁ = p₂ ++ m₂ :: r₂) :
    p₁ = p₂ ∧ m₁ = m₂ := by
  induction p₁ generalizing p₂ with
  | nil =>
    cases p₂ with
    | nil => simp only [List.nil_append, List.cons.injEq] at heq; exact ⟨rfl, heq.1⟩
    | cons y ys =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exfalso; apply hp₂; left; rw [← heq.1]
      rcases hm₁ with rfl | rfl <;> exact Or.inl rfl
  | cons x xs ih =>
    cases p₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exfalso; apply hp₁; left; rw [heq.1]
      rcases hm₂ with rfl | rfl <;> exact Or.inl rfl
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at heq
      have h1 : ¬ labelMentions β xs := fun h => hp₁ (Or.inr h)
      have h2 : ¬ labelMentions β ys := fun h => hp₂ (Or.inr h)
      have ⟨hxs, hm⟩ := ih h1 h2 heq.2
      exact ⟨by rw [heq.1, hxs], hm⟩

/-- Labeled de Bruijn λ-term. -/
inductive LTerm : Type where
  | var (l : Label) (n : Nat)
  | lam (l : Label) (b : LTerm)
  | app (l : Label) (f a : LTerm)
  deriving DecidableEq, Repr

namespace LTerm

def labelOf : LTerm → Label
  | .var l _   => l
  | .lam l _   => l
  | .app l _ _ => l

def erase : LTerm → Term
  | .var _ n   => .var n
  | .lam _ b   => .lam b.erase
  | .app _ f a => .app f.erase a.erase

def addLabel (α : Label) : LTerm → LTerm
  | .var l n   => .var (α ++ l) n
  | .lam l b   => .lam (α ++ l) b
  | .app l f a => .app (α ++ l) f a

theorem addLabel_nil (t : LTerm) : t.addLabel [] = t := by
  cases t <;> rfl

theorem addLabel_addLabel (α β : Label) (t : LTerm) :
    (t.addLabel β).addLabel α = t.addLabel (α ++ β) := by
  cases t <;> simp [addLabel, List.append_assoc]

theorem labelOf_addLabel (α : Label) (t : LTerm) :
    (t.addLabel α).labelOf = α ++ t.labelOf := by
  cases t <;> rfl

theorem erase_addLabel (α : Label) (t : LTerm) :
    (t.addLabel α).erase = t.erase := by
  cases t <;> rfl

def rename (ρ : Nat → Nat) : LTerm → LTerm
  | .var l n   => .var l (ρ n)
  | .lam l b   => .lam l (b.rename (Term.liftRen ρ))
  | .app l f a => .app l (f.rename ρ) (a.rename ρ)

def shift (d c : Nat) (t : LTerm) : LTerm :=
  t.rename (Term.shiftRen d c)

def substLBeta : LTerm → Nat → LTerm → LTerm
  | .var l n, j, s =>
    if n < j then .var l n
    else if n = j then s.addLabel l
    else .var l (n - 1)
  | .lam l b, j, s => .lam l (b.substLBeta (j + 1) (s.shift 1 0))
  | .app l f a, j, s => .app l (f.substLBeta j s) (a.substLBeta j s)

theorem labelOf_rename (ρ : Nat → Nat) (t : LTerm) :
    (t.rename ρ).labelOf = t.labelOf := by
  cases t <;> rfl

theorem labelOf_shift (d c : Nat) (t : LTerm) :
    (t.shift d c).labelOf = t.labelOf :=
  labelOf_rename _ t

theorem erase_rename (ρ : Nat → Nat) (t : LTerm) :
    (t.rename ρ).erase = t.erase.rename ρ := by
  induction t generalizing ρ with
  | var _ _ => rfl
  | lam _ _ ih => simp [rename, erase, Term.rename, ih]
  | app _ _ _ ihf iha => simp [rename, erase, Term.rename, ihf, iha]

theorem erase_shift (d c : Nat) (t : LTerm) :
    (t.shift d c).erase = t.erase.shift d c :=
  erase_rename _ t

theorem erase_substLBeta (t s : LTerm) (j : Nat) :
    (t.substLBeta j s).erase = t.erase.substBeta j s.erase := by
  induction t generalizing s j with
  | var l n =>
    simp only [substLBeta, erase, Term.substBeta]
    by_cases h1 : n < j
    · simp [h1, erase]
    · by_cases h2 : n = j
      · simp [h2, erase_addLabel]
      · simp [h1, h2, erase]
  | lam l b ih =>
    simp only [substLBeta, erase, Term.substBeta, ih, erase_shift]
  | app l f a ihf iha =>
    simp only [substLBeta, erase, Term.substBeta, ihf, iha]

theorem rename_addLabel (ρ : Nat → Nat) (α : Label) (t : LTerm) :
    (t.addLabel α).rename ρ = (t.rename ρ).addLabel α := by
  cases t <;> rfl

theorem shift_addLabel (d c : Nat) (α : Label) (t : LTerm) :
    (t.addLabel α).shift d c = (t.shift d c).addLabel α :=
  rename_addLabel _ α t

theorem substLBeta_addLabel (α : Label) (t s : LTerm) (j : Nat) :
    (t.addLabel α).substLBeta j s = (t.substLBeta j s).addLabel α := by
  cases t with
  | var l n =>
    simp only [addLabel, substLBeta]
    split
    · rfl
    · split
      · exact (addLabel_addLabel α l s).symm
      · rfl
  | lam l b => rfl
  | app l f a => rfl

theorem rename_comp (ρ₁ ρ₂ : Nat → Nat) (t : LTerm) :
    (t.rename ρ₂).rename ρ₁ = t.rename (ρ₁ ∘ ρ₂) := by
  induction t generalizing ρ₁ ρ₂ with
  | var _ _ => rfl
  | lam _ _ ih => simp [rename, ih, Term.liftRen_comp]
  | app _ _ _ ihf iha => simp [rename, ihf, iha]

theorem rename_ext {ρ₁ ρ₂ : Nat → Nat} (h : ∀ n, ρ₁ n = ρ₂ n) (t : LTerm) :
    t.rename ρ₁ = t.rename ρ₂ := by
  have : ρ₁ = ρ₂ := funext h
  rw [this]

theorem shift_shift_comm (t : LTerm) (d₁ d₂ c₁ c₂ : Nat) (h : c₁ ≤ c₂) :
    (t.shift d₂ c₂).shift d₁ c₁ = (t.shift d₁ c₁).shift d₂ (c₂ + d₁) := by
  simp only [shift, rename_comp]
  apply rename_ext; intro n; simp only [Function.comp_apply, Term.shiftRen]
  by_cases h1 : n < c₁
  · have h2 : n < c₂ := by omega
    have h3 : n < c₂ + d₁ := by omega
    simp [h1, h2, h3]
  · by_cases h2 : n < c₂
    · have h3 : n + d₁ < c₂ + d₁ := by omega
      simp [h1, h2, h3]
    · have h3 : ¬ (n + d₂ < c₁) := by omega
      have h4 : ¬ (n + d₁ < c₂ + d₁) := by omega
      simp [h1, h2, h3, h4]; omega

private theorem liftRen_shiftRen (d c : Nat) :
    Term.liftRen (Term.shiftRen d c) = Term.shiftRen d (c + 1) := by
  funext k; cases k with
  | zero => simp [Term.liftRen, Term.shiftRen]
  | succ r =>
    simp only [Term.liftRen, Term.shiftRen]
    by_cases hr : r < c
    · have hr' : r + 1 < c + 1 := by omega
      simp [hr, hr']
    · have hr' : ¬ (r + 1 < c + 1) := by omega
      simp [hr, hr']; omega

theorem shift_substLBeta_ge (t s : LTerm) (d c j : Nat) (h : c ≤ j) :
    (t.substLBeta j s).shift d c = (t.shift d c).substLBeta (j + d) (s.shift d c) := by
  induction t generalizing s c j with
  | var l n =>
    simp only [substLBeta, shift, rename, Term.shiftRen]
    by_cases hnj : n < j
    · by_cases hnc : n < c
      · have h1 : n < j + d := by omega
        simp [hnj, hnc, h1, rename, Term.shiftRen]
      · have h1 : n + d < j + d := by omega
        simp [hnj, hnc, h1, rename, Term.shiftRen]
    · by_cases hneq : n = j
      · subst hneq
        have hnc : ¬ (n < c) := by omega
        simp [hnc, rename_addLabel]
      · have hnc : ¬ (n < c) := by omega
        have hn1c : ¬ (n - 1 < c) := by omega
        have h1 : ¬ (n + d < j + d) := by omega
        simp [hnj, hneq, hnc, hn1c, h1, rename, Term.shiftRen]; omega
  | lam l b ih =>
    simp only [substLBeta, shift, rename]; congr 1
    rw [liftRen_shiftRen]
    have hih := ih (s.shift 1 0) (c + 1) (j + 1) (by omega)
    have hcomm := shift_shift_comm s 1 d 0 c (Nat.zero_le c)
    have hj : j + 1 + d = j + d + 1 := by omega
    rw [hcomm.symm, hj] at hih
    simpa [shift] using hih
  | app l f a ihf iha =>
    simp only [substLBeta, shift, rename]; congr 1
    · exact ihf s c j h
    · exact iha s c j h

theorem shift_substLBeta_lt (t s : LTerm) (d c j : Nat) (h : j ≤ c) :
    (t.substLBeta j s).shift d c = (t.shift d (c + 1)).substLBeta j (s.shift d c) := by
  induction t generalizing s c j with
  | var l n =>
    simp only [substLBeta, shift, rename, Term.shiftRen]
    by_cases hnj : n < j
    · have hnc : n < c := by omega
      have hnc1 : n < c + 1 := by omega
      simp [hnj, hnc, hnc1, rename, Term.shiftRen]
    · by_cases hneq : n = j
      · subst hneq
        have hnc1 : n < c + 1 := by omega
        simp [hnc1, rename_addLabel]
      · by_cases hnc1 : n < c + 1
        · have hn1c : n - 1 < c := by omega
          simp [hnj, hneq, hnc1, hn1c, rename, Term.shiftRen]
        · have hn1c : ¬ (n - 1 < c) := by omega
          have h1 : ¬ (n + d < j) := by omega
          have h2 : n + d ≠ j := by omega
          simp [hnj, hneq, hnc1, hn1c, h1, h2, rename, Term.shiftRen]; omega
  | lam l b ih =>
    simp only [substLBeta, shift, rename]; congr 1
    rw [liftRen_shiftRen d c, liftRen_shiftRen d (c + 1)]
    have hih := ih (s.shift 1 0) (c + 1) (j + 1) (by omega)
    have hcomm := shift_shift_comm s 1 d 0 c (Nat.zero_le c)
    rw [hcomm.symm] at hih
    simpa [shift] using hih
  | app l f a ihf iha =>
    simp only [substLBeta, shift, rename]; congr 1
    · exact ihf s c j h
    · exact iha s c j h

theorem substLBeta_shift_cancel (t s : LTerm) (j : Nat) :
    (t.shift 1 j).substLBeta j s = t := by
  induction t generalizing s j with
  | var l n =>
    simp only [shift, rename, Term.shiftRen, substLBeta]
    by_cases hnj : n < j
    · simp [hnj]
    · have h1 : ¬ (n + 1 < j) := by omega
      have h2 : n + 1 ≠ j := by omega
      simp [hnj, h1, h2]
  | lam l b ih =>
    simp only [shift, rename, substLBeta]; congr 1
    rw [liftRen_shiftRen]; exact ih (s.shift 1 0) (j + 1)
  | app l f a ihf iha =>
    simp only [shift, rename, substLBeta]; congr 1
    · exact ihf s j
    · exact iha s j

theorem substLBeta_substLBeta (t u v : LTerm) (i j : Nat) (h : i ≤ j) :
    (t.substLBeta i u).substLBeta j v =
      (t.substLBeta (j + 1) (v.shift 1 i)).substLBeta i (u.substLBeta j v) := by
  induction t generalizing u v i j with
  | var l n =>
    simp only [substLBeta]
    by_cases hni : n < i
    · have hnj : n < j := by omega
      have hnj1 : n < j + 1 := by omega
      simp [hni, hnj, hnj1, substLBeta]
    · by_cases hnei : n = i
      · subst hnei
        have hnj1 : n < j + 1 := by omega
        simp [hnj1, substLBeta, substLBeta_addLabel]
      · by_cases hnj1 : n < j + 1
        · have hn1j : n - 1 < j := by omega
          simp [hni, hnei, hnj1, hn1j, substLBeta]
        · by_cases hnej1 : n = j + 1
          · subst hnej1
            have h1 : ¬ (j + 1 < i) := by omega
            have h2 : j + 1 ≠ i := by omega
            have h3 : ¬ (j < j) := Nat.lt_irrefl j
            simp [h1, h2, h3, substLBeta, substLBeta_addLabel, substLBeta_shift_cancel]
          · have hn1j : ¬ (n - 1 < j) := by omega
            have hn1ej : n - 1 ≠ j := by omega
            have h1 : ¬ (n - 1 < i) := by omega
            have h2 : n - 1 ≠ i := by omega
            simp [hni, hnei, hnj1, hnej1, hn1j, hn1ej, h1, h2, substLBeta]
  | lam l b ih =>
    simp only [substLBeta]; congr 1
    have hih := ih (u.shift 1 0) (v.shift 1 0) (i + 1) (j + 1) (by omega)
    have hcomm := shift_shift_comm v 1 1 0 i (Nat.zero_le i)
    have hsu := shift_substLBeta_ge u v 1 0 j (Nat.zero_le j)
    rw [hcomm.symm, hsu.symm] at hih
    exact hih
  | app l f a ihf iha =>
    simp only [substLBeta]; congr 1
    · exact ihf u v i j h
    · exact iha u v i j h

/-! ## Section 2: Label-Restricted Parallel β-Reduction & Confluence -/

/-- One step of parallel labeled β-reduction contracting only redexes whose `lam` label
satisfies `F : Label → Prop`. -/
inductive LParStep (F : Label → Prop) : LTerm → LTerm → Prop where
  | var (l : Label) (n : Nat) : LParStep F (.var l n) (.var l n)
  | lam (l : Label) {b b' : LTerm} : LParStep F b b' → LParStep F (.lam l b) (.lam l b')
  | app (l : Label) {f f' a a' : LTerm} :
      LParStep F f f' → LParStep F a a' → LParStep F (.app l f a) (.app l f' a')
  | beta (lApp β : Label) {b b' a a' : LTerm} :
      F β → LParStep F b b' → LParStep F a a' →
      LParStep F (.app lApp (.lam β b) a)
        ((b'.substLBeta 0 (a'.addLabel [.under β])).addLabel (lApp ++ [.over β]))

/-- Reflexive-transitive closure of `LParStep F`. -/
inductive LParSteps (F : Label → Prop) : LTerm → LTerm → Prop where
  | refl (t : LTerm) : LParSteps F t t
  | step {t₁ t₂ t₃ : LTerm} : LParStep F t₁ t₂ → LParSteps F t₂ t₃ → LParSteps F t₁ t₃

theorem LParStep.refl (F : Label → Prop) (t : LTerm) : LParStep F t t := by
  induction t with
  | var l n => exact .var l n
  | lam l _ ih => exact .lam l ih
  | app l _ _ ihf iha => exact .app l ihf iha

theorem LParStep.mono {F₁ F₂ : Label → Prop} (hsub : ∀ β, F₁ β → F₂ β)
    {t t' : LTerm} (h : LParStep F₁ t t') : LParStep F₂ t t' := by
  induction h with
  | var l n => exact .var l n
  | lam l _ ih => exact .lam l ih
  | app l _ _ ihf iha => exact .app l ihf iha
  | beta lApp β hF _ _ ihb iha => exact .beta lApp β (hsub β hF) ihb iha

theorem LParSteps.mono {F₁ F₂ : Label → Prop} (hsub : ∀ β, F₁ β → F₂ β)
    {t t' : LTerm} (h : LParSteps F₁ t t') : LParSteps F₂ t t' := by
  induction h with
  | refl t => exact .refl t
  | step hs _ ih => exact .step (hs.mono hsub) ih

theorem LParSteps.trans {F : Label → Prop} {t₁ t₂ t₃ : LTerm}
    (h₁ : LParSteps F t₁ t₂) (h₂ : LParSteps F t₂ t₃) : LParSteps F t₁ t₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

theorem LParStep.addLabel {F : Label → Prop} {t t' : LTerm}
    (h : LParStep F t t') (α : Label) : LParStep F (t.addLabel α) (t'.addLabel α) := by
  cases h with
  | var l n => exact .var (α ++ l) n
  | lam l hb => exact .lam (α ++ l) hb
  | app l hf ha => exact .app (α ++ l) hf ha
  | beta lApp β hF hb ha =>
    rw [addLabel_addLabel, ← List.append_assoc]
    exact .beta (α ++ lApp) β hF hb ha

theorem LParStep.shift {F : Label → Prop} {t t' : LTerm}
    (h : LParStep F t t') (d c : Nat) : LParStep F (t.shift d c) (t'.shift d c) := by
  induction h generalizing c with
  | var l n => exact .var l _
  | lam l _ ih =>
    simp only [LTerm.shift, rename]
    rw [liftRen_shiftRen]
    exact .lam l (ih (c + 1))
  | app l _ _ ihf iha =>
    exact .app l (ihf c) (iha c)
  | @beta lApp β b b' a a' hF _ _ ihb iha =>
    rw [shift_addLabel, shift_substLBeta_lt _ _ d c 0 (Nat.zero_le c), shift_addLabel]
    simp only [LTerm.shift, rename]
    rw [liftRen_shiftRen]
    exact .beta lApp β hF (ihb (c + 1)) (iha c)

theorem LParStep.substLBeta {F : Label → Prop} {t t' s s' : LTerm}
    (ht : LParStep F t t') (hs : LParStep F s s') (j : Nat) :
    LParStep F (t.substLBeta j s) (t'.substLBeta j s') := by
  induction ht generalizing s s' j with
  | var l n =>
    simp only [LTerm.substLBeta]
    split
    · exact .var l n
    · split
      · exact hs.addLabel l
      · exact .var l (n - 1)
  | lam l _ ih =>
    exact .lam l (ih (hs.shift 1 0) (j + 1))
  | app l _ _ ihf iha =>
    exact .app l (ihf hs j) (iha hs j)
  | @beta lApp β b b' a a' hF _ _ ihb iha =>
    simp only [LTerm.substLBeta]
    rw [substLBeta_addLabel, substLBeta_substLBeta _ _ _ 0 j (Nat.zero_le j), substLBeta_addLabel]
    exact .beta lApp β hF (ihb (hs.shift 1 0) (j + 1)) (iha hs j)

/-- Direct 1-step commuting diamond for label-restricted parallel β-reduction:
`t ⇒_{F₁} t₁` and `t ⇒_{F₂} t₂` join at `t₃` with `t₁ ⇒_{F₂} t₃` and `t₂ ⇒_{F₁} t₃`! -/
theorem LParStep.diamond {F₁ F₂ : Label → Prop} {t t₁ t₂ : LTerm}
    (h₁ : LParStep F₁ t t₁) (h₂ : LParStep F₂ t t₂) :
    ∃ t₃, LParStep F₂ t₁ t₃ ∧ LParStep F₁ t₂ t₃ := by
  induction h₁ generalizing t₂ with
  | var l n =>
    cases h₂
    exact ⟨.var l n, .var l n, .var l n⟩
  | lam l _ ih =>
    cases h₂ with
    | lam _ hb₂ =>
      obtain ⟨b₃, h₁', h₂'⟩ := ih hb₂
      exact ⟨.lam l b₃, .lam l h₁', .lam l h₂'⟩
  | app l hf₁ ha₁ ihf iha =>
    cases h₂ with
    | app _ hf₂ ha₂ =>
      obtain ⟨f₃, hf₁', hf₂'⟩ := ihf hf₂
      obtain ⟨a₃, ha₁', ha₂'⟩ := iha ha₂
      exact ⟨.app l f₃ a₃, .app l hf₁' ha₁', .app l hf₂' ha₂'⟩
    | @beta _ β _ b₂ _ a₂ hF₂ hb₂ ha₂ =>
      cases hf₁ with
      | lam _ hb₁ =>
        obtain ⟨f₃, hf₁', hf₂'⟩ := ihf (.lam β hb₂)
        cases hf₁' with
        | lam _ hb₁' =>
          cases hf₂' with
          | lam _ hb₂' =>
            obtain ⟨a₃, ha₁', ha₂'⟩ := iha ha₂
            exact ⟨((_ : LTerm).substLBeta 0 (a₃.addLabel [.under β])).addLabel (l ++ [.over β]),
              .beta l β hF₂ hb₁' ha₁',
              (hb₂'.substLBeta (ha₂'.addLabel [.under β]) 0).addLabel (l ++ [.over β])⟩
  | beta lApp β hF₁ _ _ ihb iha =>
    cases h₂ with
    | app _ hf₂ ha₂ =>
      cases hf₂ with
      | lam _ hb₂ =>
        obtain ⟨b₃, hb₁', hb₂'⟩ := ihb hb₂
        obtain ⟨a₃, ha₁', ha₂'⟩ := iha ha₂
        exact ⟨(b₃.substLBeta 0 (a₃.addLabel [.under β])).addLabel (lApp ++ [.over β]),
          (hb₁'.substLBeta (ha₁'.addLabel [.under β]) 0).addLabel (lApp ++ [.over β]),
          .beta lApp β hF₁ hb₂' ha₂'⟩
    | beta _ _ hF₂ hb₂ ha₂ =>
      obtain ⟨b₃, hb₁', hb₂'⟩ := ihb hb₂
      obtain ⟨a₃, ha₁', ha₂'⟩ := iha ha₂
      exact ⟨(b₃.substLBeta 0 (a₃.addLabel [.under β])).addLabel (lApp ++ [.over β]),
        (hb₁'.substLBeta (ha₁'.addLabel [.under β]) 0).addLabel (lApp ++ [.over β]),
        (hb₂'.substLBeta (ha₂'.addLabel [.under β]) 0).addLabel (lApp ++ [.over β])⟩

theorem LParSteps.strip {F₁ F₂ : Label → Prop} {t t₁ t₂ : LTerm}
    (h₁ : LParStep F₁ t t₁) (h₂ : LParSteps F₂ t t₂) :
    ∃ t₃, LParSteps F₂ t₁ t₃ ∧ LParStep F₁ t₂ t₃ := by
  induction h₂ generalizing t₁ with
  | refl _ => exact ⟨t₁, .refl t₁, h₁⟩
  | step hs _ ih =>
    obtain ⟨u, hu₁, hu₂⟩ := h₁.diamond hs
    obtain ⟨t₃, h₃₁, h₃₂⟩ := ih hu₂
    exact ⟨t₃, .step hu₁ h₃₁, h₃₂⟩

/-- Confluence of label-restricted parallel β-reduction preserving the exact label sets! -/
theorem LParSteps.confluence {F₁ F₂ : Label → Prop} {t t₁ t₂ : LTerm}
    (h₁ : LParSteps F₁ t t₁) (h₂ : LParSteps F₂ t t₂) :
    ∃ t₃, LParSteps F₂ t₁ t₃ ∧ LParSteps F₁ t₂ t₃ := by
  induction h₁ generalizing t₂ with
  | refl _ => exact ⟨t₂, h₂, .refl t₂⟩
  | step hs _ ih =>
    obtain ⟨u, hu₁, hu₂⟩ := h₂.strip hs
    obtain ⟨t₃, h₃₁, h₃₂⟩ := ih hu₁
    exact ⟨t₃, h₃₁, .step hu₂ h₃₂⟩

/-- Lift a single untyped `BetaStep` to a 1-label `LParStep`. -/
theorem lift_betaStep {u : LTerm} {t' : Term} (hb : BetaStep u.erase t') :
    ∃ β u', LParStep (· = β) u u' ∧ u'.erase = t' := by
  generalize heq : u.erase = t at hb
  induction hb generalizing u with
  | beta b a =>
    cases u with
    | var _ _ => simp [erase] at heq
    | lam _ _ => simp [erase] at heq
    | app lApp f a' =>
      simp only [erase, Term.app.injEq] at heq
      cases f with
      | var _ _ => simp [erase] at heq
      | app _ _ _ => simp [erase] at heq
      | lam β b' =>
        simp only [erase, Term.lam.injEq] at heq
        refine ⟨β, (b'.substLBeta 0 (a'.addLabel [.under β])).addLabel (lApp ++ [.over β]),
          LParStep.beta (F := fun x => x = β) lApp β rfl (.refl _ b') (.refl _ a'), ?_⟩
        rw [erase_addLabel, erase_substLBeta, erase_addLabel, heq.1, heq.2]
  | lam _ ih =>
    cases u with
    | lam l b =>
      simp only [erase, Term.lam.injEq] at heq
      obtain ⟨β, b', hstep, herb⟩ := ih heq
      exact ⟨β, .lam l b', .lam l hstep, by simp [erase, herb]⟩
    | _ => simp [erase] at heq
  | appL _ ih =>
    cases u with
    | app l f a =>
      simp only [erase, Term.app.injEq] at heq
      obtain ⟨β, f', hstep, herf⟩ := ih heq.1
      exact ⟨β, .app l f' a, .app l hstep (.refl _ a), by simp [erase, herf, heq.2]⟩
    | _ => simp [erase] at heq
  | appR _ ih =>
    cases u with
    | app l f a =>
      simp only [erase, Term.app.injEq] at heq
      obtain ⟨β, a', hstep, hera⟩ := ih heq.2
      exact ⟨β, .app l f a', .app l (.refl _ f) hstep, by simp [erase, hera, heq.1]⟩
    | _ => simp [erase] at heq

/-- Lift `StepsIn BetaStep L u.erase t'` to `LParSteps (· ∈ F) u u'` with `F.length ≤ L`. -/
theorem lift_stepsIn {L : Nat} {u : LTerm} {t' : Term} (hb : StepsIn BetaStep L u.erase t') :
    ∃ (F : List Label) (u' : LTerm),
      F.length ≤ L ∧ LParSteps (· ∈ F) u u' ∧ u'.erase = t' := by
  generalize heq : u.erase = t at hb
  induction hb generalizing u with
  | refl _ =>
    exact ⟨[], u, Nat.le_refl 0, .refl u, heq⟩
  | step hs _ ih =>
    rw [← heq] at hs
    obtain ⟨β, u₁, hstep, her₁⟩ := lift_betaStep hs
    obtain ⟨F, u', hlen, hrest, her'⟩ := ih her₁
    refine ⟨β :: F, u', by simp; omega,
      .step (hstep.mono (fun _ h => by subst h; exact List.mem_cons_self ..))
            (hrest.mono (fun _ h => List.mem_cons_of_mem β h)),
      her'⟩

/-! ## Section 3: Leftmost-Outermost Redex Label & Neededness -/

def isLam : LTerm → Bool
  | .lam _ _ => true
  | _ => false

/-- Leftmost-outermost redex label of `u` (or `none` iff `u.erase` is β-normal). -/
def headRedexLabel : LTerm → Option Label
  | .var _ _ => none
  | .lam _ b => b.headRedexLabel
  | .app _ (.lam β _) _ => some β
  | .app _ f a =>
    match f.headRedexLabel with
    | some β => some β
    | none => a.headRedexLabel

/-- Number of nodes on the leftmost-outermost prefix of `u` (including the `lam` of the
first redex if any, or all nodes of `u` if `u` is normal). -/
def loSize : LTerm → Nat
  | .var _ _ => 1
  | .lam _ b => 1 + b.loSize
  | .app _ (.lam _ _) _ => 2
  | .app _ f a =>
    match f.headRedexLabel with
    | some _ => 1 + f.loSize
    | none => 1 + f.loSize + a.loSize

theorem loSize_pos (u : LTerm) : 1 ≤ u.loSize := by
  cases u with
  | var _ _ => exact Nat.le_refl 1
  | lam _ b => simp [loSize]
  | app _ f a =>
    cases f with
    | lam _ _ => simp [loSize]
    | var _ _ => simp [loSize]; split <;> omega
    | app _ _ _ => simp [loSize]; split <;> omega

theorem loSize_eq_erase_size_of_normal {u : LTerm} (hn : u.headRedexLabel = none) :
    u.loSize = u.erase.size := by
  induction u with
  | var _ _ => rfl
  | lam _ b ih =>
    simp only [headRedexLabel] at hn
    simp only [loSize, erase, Term.size, ih hn]
  | app _ f a ihf iha =>
    cases f with
    | lam _ _ => simp [headRedexLabel] at hn
    | var _ _ =>
      simp only [headRedexLabel] at hn
      simp only [loSize, erase, Term.size, headRedexLabel, iha hn]
    | app _ _ _ =>
      simp only [headRedexLabel] at hn
      cases hf : (LTerm.app _ _ _).headRedexLabel with
      | some β => rw [hf] at hn; cases hn
      | none =>
        rw [hf] at hn
        simp only [loSize, hf, erase, Term.size, ihf hf, iha hn]

theorem headRedexLabel_none_of_isNormal {u : LTerm} (hn : IsNormal u.erase) :
    u.headRedexLabel = none := by
  induction u with
  | var _ _ => rfl
  | lam _ b ih =>
    exact ih (fun t' h => hn (.lam t') (.lam h))
  | app _ f a ihf iha =>
    cases f with
    | lam _ b =>
      exact absurd (.beta b.erase a.erase) (hn _)
    | var _ _ =>
      exact iha (fun t' h => hn (.app (.var _) t') (.appR h))
    | app _ f₁ f₂ =>
      have hf : (LTerm.app _ f₁ f₂).headRedexLabel = none :=
        ihf (fun t' h => hn (.app t' a.erase) (.appL h))
      have ha : a.headRedexLabel = none :=
        iha (fun t' h => hn (.app (LTerm.app _ f₁ f₂).erase t') (.appR h))
      simp [headRedexLabel, hf, ha]

theorem isNormal_of_headRedexLabel_none {u : LTerm} (hn : u.headRedexLabel = none) :
    IsNormal u.erase := by
  intro t' hstep
  induction u generalizing t' with
  | var _ _ => cases hstep
  | lam _ b ih =>
    cases hstep with
    | lam hb => exact ih hn _ hb
  | app _ f a ihf iha =>
    cases f with
    | lam _ _ => simp [headRedexLabel] at hn
    | var _ _ =>
      cases hstep with
      | appL hf => cases hf
      | appR ha => exact iha hn _ ha
    | app _ f₁ f₂ =>
      simp only [headRedexLabel] at hn
      cases hf : (LTerm.app _ f₁ f₂).headRedexLabel with
      | some _ => rw [hf] at hn; cases hn
      | none =>
        rw [hf] at hn
        cases hstep with
        | appL hfl => exact ihf hf _ hfl
        | appR har => exact iha hn _ har

/-- A normal `LTerm` (`headRedexLabel = none`) is unchanged by every `LParStep`. -/
theorem LParStep.eq_of_headRedexLabel_none {F : Label → Prop} {u v : LTerm}
    (h : LParStep F u v) (hn : u.headRedexLabel = none) : v = u := by
  induction h with
  | var _ _ => rfl
  | lam _ _ ih => rw [ih hn]
  | app _ hf ha ihf iha =>
    cases hf with
    | lam _ _ => simp [headRedexLabel] at hn
    | var _ _ =>
      simp only [headRedexLabel] at hn
      rw [iha hn]
    | app _ _ _ =>
      simp only [headRedexLabel] at hn
      cases hfr : (LTerm.app _ _ _).headRedexLabel with
      | some _ => rw [hfr] at hn; cases hn
      | none =>
        rw [hfr] at hn
        rw [ihf hfr, iha hn]
    | beta _ _ _ _ _ => simp [headRedexLabel] at hn
  | beta _ _ _ _ _ => simp [headRedexLabel] at hn

theorem LParSteps.eq_of_headRedexLabel_none {F : Label → Prop} {u v : LTerm}
    (h : LParSteps F u v) (hn : u.headRedexLabel = none) : v = u := by
  induction h with
  | refl _ => rfl
  | step hs _ ih =>
    have heq := hs.eq_of_headRedexLabel_none hn
    subst heq; exact ih hn

/-- **Leftmost-Outermost Neededness:**
If `u.headRedexLabel = some α` and `LParStep F u v` with `¬ F α`, then:
1. `v.headRedexLabel = some α`, and
2. if `u` is not a `lam`, then `v` is not a `lam`. -/
theorem LParStep.headRedexLabel_preserved {F : Label → Prop} {u v : LTerm} {α : Label}
    (h : LParStep F u v) (hα : u.headRedexLabel = some α) (hnot : ¬ F α) :
    v.headRedexLabel = some α ∧ (u.isLam = false → v.isLam = false) := by
  induction h with
  | var _ _ => simp [headRedexLabel] at hα
  | lam _ _ ih =>
    simp only [headRedexLabel] at hα ⊢
    exact ⟨(ih hα).1, fun h' => by simp [isLam] at h'⟩
  | @app l f f' a a' hf ha ihf iha =>
    cases f with
    | lam β b =>
      simp only [headRedexLabel, Option.some.injEq] at hα
      subst hα
      cases hf with
      | lam _ _ => exact ⟨rfl, fun _ => rfl⟩
    | var lv n =>
      simp only [headRedexLabel] at hα
      cases hf with
      | var _ _ =>
        exact ⟨(iha hα).1, fun _ => rfl⟩
    | app lf f₁ f₂ =>
      simp only [headRedexLabel] at hα
      cases hfr : (LTerm.app lf f₁ f₂).headRedexLabel with
      | some β =>
        rw [hfr] at hα; cases hα
        have ⟨hfr', hnl'⟩ := ihf hfr
        have hnl : f'.isLam = false := hnl' rfl
        cases f' with
        | lam _ _ => simp [isLam] at hnl
        | var _ _ => simp [headRedexLabel] at hfr'
        | app _ _ _ => exact ⟨by simp [headRedexLabel, hfr'], fun _ => rfl⟩
      | none =>
        rw [hfr] at hα
        have hfeq := hf.eq_of_headRedexLabel_none hfr
        subst hfeq
        exact ⟨by simp [headRedexLabel, hfr, (iha hα).1], fun _ => rfl⟩
  | beta _ β hF _ _ =>
    simp only [headRedexLabel, Option.some.injEq] at hα
    subst hα
    exact absurd hF hnot

theorem LParSteps.headRedexLabel_preserved {F : Label → Prop} {u v : LTerm} {α : Label}
    (h : LParSteps F u v) (hα : u.headRedexLabel = some α) (hnot : ¬ F α) :
    v.headRedexLabel = some α := by
  induction h with
  | refl _ => exact hα
  | step hs _ ih => exact ih (hs.headRedexLabel_preserved hα hnot).1

/-- Any label-restricted normalization `u ⇒_F* n̂f` MUST include `u`'s leftmost-outermost
redex label `α` in `F`! -/
theorem headRedexLabel_mem_of_normalizes {F : Label → Prop} {u nf : LTerm} {α : Label}
    (h : LParSteps F u nf) (hn : nf.headRedexLabel = none)
    (hα : u.headRedexLabel = some α) : F α :=
  Classical.byContradiction fun hnot => by
    have := h.headRedexLabel_preserved hα hnot
    rw [hn] at this; cases this

/-! ## Section 4: Full Single-Label Step (`lFullStep`), `WellLabeled`, and Lévy Uniqueness -/

/-- Contract ALL β-redexes in `u` whose `lam` label equals `β` simultaneously. -/
def lFullStep (β : Label) : LTerm → LTerm
  | .var l n => .var l n
  | .lam l b => .lam l (lFullStep β b)
  | .app lApp (.lam lLam b) a =>
    if lLam = β then
      ((lFullStep β b).substLBeta 0 ((lFullStep β a).addLabel [.under β])).addLabel
        (lApp ++ [.over β])
    else
      .app lApp (.lam lLam (lFullStep β b)) (lFullStep β a)
  | .app l f a => .app l (lFullStep β f) (lFullStep β a)

theorem lFullStep_to_LParStep (β : Label) (u : LTerm) :
    LParStep (· = β) u (lFullStep β u) := by
  induction u with
  | var l n => exact .var l n
  | lam l _ ih => exact .lam l ih
  | app l f a ihf iha =>
    cases f with
    | lam lLam b =>
      simp only [lFullStep]
      split
      · rename_i heq; subst heq
        cases ihf with
        | lam _ ihb => exact .beta l lLam rfl ihb iha
      · cases ihf with
        | lam _ ihb => exact .app l (.lam lLam ihb) iha
    | var _ _ => exact .app l ihf iha
    | app _ _ _ => exact .app l ihf iha

theorem lFullStep_eq_of_headRedexLabel_none (β : Label) {u : LTerm}
    (hn : u.headRedexLabel = none) : lFullStep β u = u :=
  (lFullStep_to_LParStep β u).eq_of_headRedexLabel_none hn

/-- `loSize` decreases by at most 1 under `lFullStep α` when `α = u.headRedexLabel`! -/
theorem loSize_le_lFullStep_succ {u : LTerm} {α : Label}
    (hα : u.headRedexLabel = some α) :
    u.loSize ≤ (lFullStep α u).loSize + 1 := by
  induction u with
  | var _ _ => simp [headRedexLabel] at hα
  | lam l b ih =>
    simp only [headRedexLabel] at hα
    simp only [lFullStep, loSize]
    have := ih hα; omega
  | app l f a ihf iha =>
    cases f with
    | lam β b =>
      simp only [headRedexLabel, Option.some.injEq] at hα
      subst hα
      simp only [loSize]
      have := loSize_pos (lFullStep β (.app l (.lam β b) a)); omega
    | var lv n =>
      simp only [headRedexLabel] at hα
      simp only [lFullStep, loSize, headRedexLabel]
      have := iha hα; omega
    | app lf f₁ f₂ =>
      simp only [headRedexLabel] at hα
      cases hfr : (LTerm.app lf f₁ f₂).headRedexLabel with
      | some β =>
        rw [hfr] at hα; cases hα
        simp only [loSize, hfr, lFullStep]
        have hih := ihf hfr
        -- Check whether `lFullStep α (.app lf f₁ f₂)` became a `lam`!
        cases hres : lFullStep α (.app lf f₁ f₂) with
        | lam _ _ =>
          cases f₁ with
          | lam γ b₁ =>
            simp only [loSize] at hih ⊢
            omega
          | var _ _ => simp [lFullStep] at hres
          | app _ _ _ => simp [lFullStep] at hres
        | var _ _ =>
          rw [hres] at hih
          simp only [loSize, headRedexLabel] at hih ⊢; omega
        | app _ _ _ =>
          rw [hres] at hih
          simp only [loSize] at hih ⊢
          split <;> omega
      | none =>
        rw [hfr] at hα
        have hfeq : lFullStep α (.app lf f₁ f₂) = .app lf f₁ f₂ :=
          lFullStep_eq_of_headRedexLabel_none α hfr
        simp only [loSize, hfr, lFullStep]
        rw [hfeq]
        simp only [loSize, hfr]
        have := iha hα; omega

/-- `Occurs uCtx c sub u`: `sub` occurs in `u` at position-flag `c` (`true` iff immediate
function child of an `app`), when `u` itself sits at position-flag `uCtx`. -/
inductive Occurs : Bool → Bool → LTerm → LTerm → Prop where
  | here {uCtx : Bool} (u : LTerm) : Occurs uCtx uCtx u u
  | lam {uCtx c : Bool} {l : Label} {sub body : LTerm} :
      Occurs false c sub body → Occurs uCtx c sub (.lam l body)
  | appL {uCtx c : Bool} {l : Label} {sub f a : LTerm} :
      Occurs true c sub f → Occurs uCtx c sub (.app l f a)
  | appR {uCtx c : Bool} {l : Label} {sub f a : LTerm} :
      Occurs false c sub a → Occurs uCtx c sub (.app l f a)

theorem occurs_headRedexLabel {u : LTerm} {α : Label}
    (hα : u.headRedexLabel = some α) (uCtx : Bool) :
    ∃ b, Occurs uCtx true (.lam α b) u := by
  induction u generalizing uCtx with
  | var _ _ => simp [headRedexLabel] at hα
  | lam _ b ih =>
    obtain ⟨b₀, h⟩ := ih hα false
    exact ⟨b₀, .lam h⟩
  | app _ f a ihf iha =>
    cases f with
    | lam β b =>
      simp only [headRedexLabel, Option.some.injEq] at hα
      subst hα
      exact ⟨b, .appL (.here _)⟩
    | var _ _ =>
      obtain ⟨b₀, h⟩ := iha hα false
      exact ⟨b₀, .appR h⟩
    | app _ f₁ f₂ =>
      simp only [headRedexLabel] at hα
      cases hfr : (LTerm.app _ f₁ f₂).headRedexLabel with
      | some β =>
        rw [hfr] at hα; cases hα
        obtain ⟨b₀, h⟩ := ihf hfr true
        exact ⟨b₀, .appL h⟩
      | none =>
        rw [hfr] at hα
        obtain ⟨b₀, h⟩ := iha hα false
        exact ⟨b₀, .appR h⟩

theorem occurs_addLabel {uCtx c : Bool} {α : Label} {sub u : LTerm}
    (h : Occurs uCtx c sub (u.addLabel α)) :
    (c = uCtx ∧ sub = u.addLabel α) ∨ (∀ ctx, Occurs ctx c sub u) := by
  cases u with
  | var _ _ =>
    cases h with
    | here _ => exact Or.inl ⟨rfl, rfl⟩
  | lam _ _ =>
    cases h with
    | here _ => exact Or.inl ⟨rfl, rfl⟩
    | lam h' => exact Or.inr (fun _ => .lam h')
  | app _ _ _ =>
    cases h with
    | here _ => exact Or.inl ⟨rfl, rfl⟩
    | appL h' => exact Or.inr (fun _ => .appL h')
    | appR h' => exact Or.inr (fun _ => .appR h')

theorem occurs_rename {uCtx c : Bool} {ρ : Nat → Nat} {sub u : LTerm}
    (h : Occurs uCtx c sub (u.rename ρ)) :
    ∃ sub₀, Occurs uCtx c sub₀ u ∧ sub.labelOf = sub₀.labelOf ∧
      (sub.isLam = true → sub₀.isLam = true) := by
  induction u generalizing uCtx ρ with
  | var l n =>
    cases h with
    | here _ => exact ⟨.var l n, .here _, rfl, fun h' => h'⟩
  | lam l b ih =>
    cases h with
    | here _ => exact ⟨.lam l b, .here _, rfl, fun _ => rfl⟩
    | lam h' =>
      obtain ⟨sub₀, ho, hl, hlam⟩ := ih h'
      exact ⟨sub₀, .lam ho, hl, hlam⟩
  | app l f a ihf iha =>
    cases h with
    | here _ => exact ⟨.app l f a, .here _, rfl, fun h' => h'⟩
    | appL h' =>
      obtain ⟨sub₀, ho, hl, hlam⟩ := ihf h'
      exact ⟨sub₀, .appL ho, hl, hlam⟩
    | appR h' =>
      obtain ⟨sub₀, ho, hl, hlam⟩ := iha h'
      exact ⟨sub₀, .appR ho, hl, hlam⟩

theorem occurs_shift {uCtx c : Bool} {d k : Nat} {sub u : LTerm}
    (h : Occurs uCtx c sub (u.shift d k)) :
    ∃ sub₀, Occurs uCtx c sub₀ u ∧ sub.labelOf = sub₀.labelOf ∧
      (sub.isLam = true → sub₀.isLam = true) :=
  occurs_rename h

theorem occurs_addLabel_strict {c : Bool} {α : Label} {sub u : LTerm}
    (h : ∀ ctx, Occurs ctx c sub (u.addLabel α)) :
    ∀ ctx, Occurs ctx c sub u := by
  have hF := h false
  have hT := h true
  cases u with
  | var _ _ =>
    cases hF; cases hT
  | lam _ _ =>
    cases hF with
    | here _ => cases hT with | lam h' => exact fun _ => .lam h'
    | lam h' => exact fun _ => .lam h'
  | app _ _ _ =>
    cases hF with
    | here _ =>
      cases hT with
      | appL h' => exact fun _ => .appL h'
      | appR h' => exact fun _ => .appR h'
    | appL h' => exact fun _ => .appL h'
    | appR h' => exact fun _ => .appR h'

theorem occurs_rename_strict {c : Bool} {ρ : Nat → Nat} {sub u : LTerm}
    (h : ∀ ctx, Occurs ctx c sub (u.rename ρ)) :
    ∃ sub₀, (∀ ctx, Occurs ctx c sub₀ u) ∧ sub.labelOf = sub₀.labelOf ∧
      (sub.isLam = true → sub₀.isLam = true) := by
  have hF := h false
  have hT := h true
  cases u with
  | var _ _ => cases hF; cases hT
  | lam _ b =>
    cases hF with
    | here _ =>
      cases hT with
      | lam h' =>
        obtain ⟨s0, ho, hl, hlam⟩ := occurs_rename h'
        exact ⟨s0, fun _ => .lam ho, hl, hlam⟩
    | lam h' =>
      obtain ⟨s0, ho, hl, hlam⟩ := occurs_rename h'
      exact ⟨s0, fun _ => .lam ho, hl, hlam⟩
  | app _ f a =>
    cases hF with
    | here _ =>
      cases hT with
      | appL h' =>
        obtain ⟨s0, ho, hl, hlam⟩ := occurs_rename h'
        exact ⟨s0, fun _ => .appL ho, hl, hlam⟩
      | appR h' =>
        obtain ⟨s0, ho, hl, hlam⟩ := occurs_rename h'
        exact ⟨s0, fun _ => .appR ho, hl, hlam⟩
    | appL h' =>
      obtain ⟨s0, ho, hl, hlam⟩ := occurs_rename h'
      exact ⟨s0, fun _ => .appL ho, hl, hlam⟩
    | appR h' =>
      obtain ⟨s0, ho, hl, hlam⟩ := occurs_rename h'
      exact ⟨s0, fun _ => .appR ho, hl, hlam⟩

theorem occurs_substLBeta {uCtx c : Bool} {t s sub : LTerm} {j : Nat}
    (h : Occurs uCtx c sub (t.substLBeta j s)) :
    (∃ sub₀, Occurs uCtx c sub₀ t ∧ sub.labelOf = sub₀.labelOf ∧
      (sub.isLam = true → sub₀.isLam = true)) ∨
    (∃ sub₀, (∀ ctx, Occurs ctx c sub₀ s) ∧ sub.labelOf = sub₀.labelOf ∧
      (sub.isLam = true → sub₀.isLam = true)) ∨
    (∃ lv k, Occurs uCtx c (.var lv k) t ∧ sub.labelOf = lv ++ s.labelOf) := by
  induction t generalizing uCtx s j with
  | var l n =>
    simp only [LTerm.substLBeta] at h
    by_cases hnj : n < j
    · simp only [hnj, ↓reduceIte] at h
      cases h with
      | here _ => exact Or.inl ⟨.var l n, .here _, rfl, fun h' => h'⟩
    · by_cases hneq : n = j
      · subst hneq
        simp only [hnj, ↓reduceIte] at h
        rcases occurs_addLabel h with ⟨rfl, rfl⟩ | hstrict
        · exact Or.inr (Or.inr ⟨l, n, .here _, labelOf_addLabel l s⟩)
        · exact Or.inr (Or.inl ⟨sub, hstrict, rfl, id⟩)
      · simp only [hnj, hneq, ↓reduceIte] at h
        cases h with
        | here _ => exact Or.inl ⟨.var l n, .here _, rfl, fun h' => h'⟩
  | lam l b ih =>
    cases h with
    | here _ => exact Or.inl ⟨.lam l b, .here _, rfl, fun _ => rfl⟩
    | lam h' =>
      rcases ih h' with ⟨sub₀, ho, hl, hlam⟩ | ⟨sub₀, ho, hl, hlam⟩ | ⟨lv, k, ho, hl⟩
      · exact Or.inl ⟨sub₀, .lam ho, hl, hlam⟩
      · obtain ⟨sub₁, ho₁, hl₁, hlam₁⟩ := occurs_rename_strict ho
        exact Or.inr (Or.inl ⟨sub₁, ho₁, hl.trans hl₁, fun hm => hlam₁ (hlam hm)⟩)
      · rw [labelOf_shift] at hl
        exact Or.inr (Or.inr ⟨lv, k, .lam ho, hl⟩)
  | app l f a ihf iha =>
    cases h with
    | here _ => exact Or.inl ⟨.app l f a, .here _, rfl, fun h' => h'⟩
    | appL h' =>
      rcases ihf h' with ⟨sub₀, ho, hl, hlam⟩ | ⟨sub₀, ho, hl, hlam⟩ | ⟨lv, k, ho, hl⟩
      · exact Or.inl ⟨sub₀, .appL ho, hl, hlam⟩
      · exact Or.inr (Or.inl ⟨sub₀, ho, hl, hlam⟩)
      · exact Or.inr (Or.inr ⟨lv, k, .appL ho, hl⟩)
    | appR h' =>
      rcases iha h' with ⟨sub₀, ho, hl, hlam⟩ | ⟨sub₀, ho, hl, hlam⟩ | ⟨lv, k, ho, hl⟩
      · exact Or.inl ⟨sub₀, .appR ho, hl, hlam⟩
      · exact Or.inr (Or.inl ⟨sub₀, ho, hl, hlam⟩)
      · exact Or.inr (Or.inr ⟨lv, k, .appR ho, hl⟩)

/-- Every `over`/`under` mentioned in any subterm label of `lFullStep β u` is either `β`,
mentioned in `β`, or already mentioned in some subterm label of `u`. -/
theorem term_closed_lFullStep {Done : List Label} {β : Label} {uCtx : Bool} {u : LTerm}
    (hβ : ∀ γ, labelMentions γ β → γ ∈ Done)
    (hu : ∀ c sub, Occurs uCtx c sub u → ∀ γ, labelMentions γ sub.labelOf → γ ∈ Done) :
    ∀ c sub, Occurs uCtx c sub (lFullStep β u) →
      ∀ γ, labelMentions γ sub.labelOf → γ ∈ β :: Done := by
  have hin : ∀ {l : Label}, (∀ γ, labelMentions γ l → γ ∈ Done) →
      (∀ γ, labelMentions γ l → γ ∈ β :: Done) := fun h γ hm => List.mem_cons_of_mem β (h γ hm)
  have hover : ∀ γ, labelMentions γ [.over β] → γ ∈ β :: Done := by
    intro γ hm
    rcases hm with (rfl | hm') | hm'
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem β (hβ γ hm')
    · cases hm'
  have hunder : ∀ γ, labelMentions γ [.under β] → γ ∈ β :: Done := by
    intro γ hm
    rcases hm with (rfl | hm') | hm'
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem β (hβ γ hm')
    · cases hm'
  induction u generalizing uCtx with
  | var l n =>
    intro c sub hocc γ hm
    cases hocc
    exact hin (hu uCtx (.var l n) (.here _)) γ hm
  | lam l b ih =>
    intro c sub hocc γ hm
    cases hocc with
    | here _ => exact hin (hu uCtx (.lam l b) (.here _)) γ hm
    | lam h' => exact ih (fun c' s' ho => hu c' s' (.lam ho)) c sub h' γ hm
  | app l f a ihf iha =>
    cases f with
    | lam lLam b =>
      simp only [lFullStep]
      split
      · rename_i heq; subst heq
        intro c sub hocc γ hm
        have ihb : ∀ c' s', Occurs false c' s' (lFullStep lLam b) →
            ∀ δ, labelMentions δ s'.labelOf → δ ∈ lLam :: Done := by
          intro c' s' ho
          exact ihf (fun c0 s0 h0 => hu c0 s0 (.appL h0)) c' s' (.lam ho)
        have iha' : ∀ c' s', Occurs false c' s' (lFullStep lLam a) →
            ∀ δ, labelMentions δ s'.labelOf → δ ∈ lLam :: Done :=
          iha (fun c0 s0 h0 => hu c0 s0 (.appR h0))
        rcases occurs_addLabel hocc with ⟨rfl, rfl⟩ | hstrict
        · rw [labelOf_addLabel, labelMentions_append, labelMentions_append] at hm
          rcases hm with (hm1 | hm2) | hm3
          · exact hin (hu _ _ (.here _)) γ hm1
          · exact hover γ hm2
          · rcases occurs_substLBeta (.here _) with ⟨s0, ho0, hl0, _⟩ | ⟨s0, ho0, hl0, _⟩ | ⟨lv, k, ho0, hl0⟩
            · rw [hl0] at hm3; exact ihb _ _ ho0 γ hm3
            · rw [hl0] at hm3
              exact iha' _ _ (occurs_addLabel_strict ho0 false) γ hm3
            · rw [hl0, labelOf_addLabel, labelMentions_append, labelMentions_append] at hm3
              rcases hm3 with hm3a | hm3b | hm3c
              · exact ihb _ _ ho0 γ hm3a
              · exact hunder γ hm3b
              · exact iha' _ _ (.here _) γ hm3c
        · rcases occurs_substLBeta (hstrict false) with ⟨s0, ho0, hl0, _⟩ | ⟨s0, ho0, hl0, _⟩ | ⟨lv, k, ho0, hl0⟩
          · rw [hl0] at hm; exact ihb _ _ ho0 γ hm
          · rw [hl0] at hm
            exact iha' _ _ (occurs_addLabel_strict ho0 false) γ hm
          · rw [hl0, labelOf_addLabel, labelMentions_append, labelMentions_append] at hm
            rcases hm with hma | hmb | hmc
            · exact ihb _ _ ho0 γ hma
            · exact hunder γ hmb
            · exact iha' _ _ (.here _) γ hmc
      · intro c sub hocc γ hm
        cases hocc with
        | here _ => exact hin (hu uCtx _ (.here _)) γ hm
        | appL h' => exact ihf (fun c0 s0 h0 => hu c0 s0 (.appL h0)) c sub h' γ hm
        | appR h' => exact iha (fun c0 s0 h0 => hu c0 s0 (.appR h0)) c sub h' γ hm
    | var lv n =>
      intro c sub hocc γ hm
      cases hocc with
      | here _ => exact hin (hu uCtx _ (.here _)) γ hm
      | appL h' => exact ihf (fun c0 s0 h0 => hu c0 s0 (.appL h0)) c sub h' γ hm
      | appR h' => exact iha (fun c0 s0 h0 => hu c0 s0 (.appR h0)) c sub h' γ hm
    | app lf f₁ f₂ =>
      intro c sub hocc γ hm
      cases hocc with
      | here _ => exact hin (hu uCtx _ (.here _)) γ hm
      | appL h' => exact ihf (fun c0 s0 h0 => hu c0 s0 (.appL h0)) c sub h' γ hm
      | appR h' => exact iha (fun c0 s0 h0 => hu c0 s0 (.appR h0)) c sub h' γ hm

/-- Exact origin characterization for every subterm occurring in `lFullStep β u`:
either it came untouched from a subterm of `u` at the same `isAppFn` flag `c` (and cannot be
a `lam β _` when `uCtx = false`), OR its label has the form `orig.labelOf ++ m :: rest` where
`orig` occurred in `u` at the same flag `c` and `m ∈ {.over β, .under β}`. -/
theorem occurs_lFullStep_origin {β : Label} :
    ∀ n (u : LTerm), u.erase.size ≤ n → ∀ {uCtx c : Bool} {sub : LTerm},
      (∀ b₀, ¬ Occurs uCtx false (.lam β b₀) u) →
      Occurs uCtx c sub (lFullStep β u) →
      (∃ sub₀, Occurs uCtx c sub₀ u ∧ sub.labelOf = sub₀.labelOf ∧
        (sub.isLam = true → sub₀.isLam = true) ∧
        (sub.isLam = true → sub.labelOf = β → uCtx = true ∧ ∃ b₀, u = .lam β b₀)) ∨
      (∃ orig m rest, Occurs uCtx c orig u ∧
        (m = .over β ∨ m = .under β) ∧
        sub.labelOf = orig.labelOf ++ m :: rest) := by
  intro n
  induction n with
  | zero =>
    intro u hsz
    cases u <;> simp [erase, Term.size] at hsz
  | succ k ih =>
    intro u hsz uCtx c sub hno_free hocc
    cases u with
    | var l n =>
      cases hocc with
      | here _ =>
        exact Or.inl ⟨.var l n, .here _, rfl, fun h => h, fun h _ => by simp [lFullStep, isLam] at h⟩
    | lam l b =>
      simp only [erase, Term.size] at hsz
      cases hocc with
      | here _ =>
        refine Or.inl ⟨.lam l b, .here _, rfl, fun _ => rfl, fun _ hlb => ?_⟩
        have hl_eq : l = β := hlb
        cases uCtx with
        | true => subst hl_eq; exact ⟨rfl, b, rfl⟩
        | false =>
          exfalso; apply hno_free b
          rw [← hl_eq]; exact .here _
      | lam h' =>
        have hnf : ∀ b₀, ¬ Occurs false false (.lam β b₀) b := fun b₀ h0 => hno_free b₀ (.lam h0)
        rcases ih b (by omega) hnf h' with ⟨s0, ho0, hl0, hlam0, hβ0⟩ | ⟨orig, m, rest, ho0, hm, hl0⟩
        · exact Or.inl ⟨s0, .lam ho0, hl0, hlam0, fun h1 h2 => by
            have ⟨hc, _⟩ := hβ0 h1 h2; cases hc⟩
        · exact Or.inr ⟨orig, m, rest, .lam ho0, hm, hl0⟩
    | app l f a =>
      simp only [erase, Term.size] at hsz
      have hnff : ∀ b₀, ¬ Occurs true false (.lam β b₀) f := fun b₀ h0 => hno_free b₀ (.appL h0)
      have hnfa : ∀ b₀, ¬ Occurs false false (.lam β b₀) a := fun b₀ h0 => hno_free b₀ (.appR h0)
      cases f with
      | lam lLam b =>
        simp only [erase, Term.size] at hsz
        simp only [lFullStep] at hocc
        split at hocc
        · rename_i heq; subst heq
          have hnfb : ∀ b₀, ¬ Occurs false false (.lam lLam b₀) b := fun b₀ h0 => hnff b₀ (.lam h0)
          rcases occurs_addLabel hocc with ⟨rfl, rfl⟩ | hstrict
          · exact Or.inr ⟨.app l (.lam lLam b) a, .over lLam, _, .here _, Or.inl rfl, by
              rw [labelOf_addLabel, List.append_assoc]; rfl⟩
          · rcases occurs_substLBeta (hstrict false) with ⟨s0, ho0, hl0, hlam0⟩ | ⟨s0, ho0, hl0, hlam0⟩ | ⟨lv, k', ho0, hl0⟩
            · rcases ih b (by omega) hnfb ho0 with ⟨sb, hob, hlb, hlamb, hβb⟩ | ⟨orig, m, rest, hob, hm, hlb⟩
              · exact Or.inl ⟨sb, .appL (.lam hob), hl0.trans hlb, fun h1 => hlamb (hlam0 h1), fun h1 h2 => by
                  have ⟨hc, _⟩ := hβb (hlam0 h1) (hl0 ▸ h2); cases hc⟩
              · exact Or.inr ⟨orig, m, rest, .appL (.lam hob), hm, hl0.trans hlb⟩
            · rcases ih a (by omega) hnfa (occurs_addLabel_strict ho0 false) with ⟨sa, hoa, hla, hlama, hβa⟩ | ⟨orig, m, rest, hoa, hm, hla⟩
              · exact Or.inl ⟨sa, .appR hoa, hl0.trans hla, fun h1 => hlama (hlam0 h1), fun h1 h2 => by
                  have ⟨hc, _⟩ := hβa (hlam0 h1) (hl0 ▸ h2); cases hc⟩
              · exact Or.inr ⟨orig, m, rest, .appR hoa, hm, hl0.trans hla⟩
            · rw [labelOf_addLabel] at hl0
              rcases ih b (by omega) hnfb ho0 with ⟨sv, hov, hlv, _, _⟩ | ⟨orig, m, rest, hov, hm, hlv⟩
              · change lv = sv.labelOf at hlv
                exact Or.inr ⟨sv, .under lLam, _, .appL (.lam hov), Or.inr rfl, by
                  rw [hl0, hlv]; rfl⟩
              · change lv = orig.labelOf ++ m :: rest at hlv
                exact Or.inr ⟨orig, m, rest ++ .under lLam :: (lFullStep lLam a).labelOf, .appL (.lam hov), hm, by
                  rw [hl0, hlv, List.append_assoc]; rfl⟩
        · rename_i hne
          cases hocc with
          | here _ =>
            exact Or.inl ⟨.app l (.lam lLam b) a, .here _, rfl, fun h => h, fun h _ => by simp [isLam] at h⟩
          | appL h' =>
            rcases ih (.lam lLam b) (by simp [erase, Term.size]; omega) hnff h' with
              ⟨sf, hof, hlf, hlamf, hβf⟩ | ⟨orig, m, rest, hof, hm, hlf⟩
            · exact Or.inl ⟨sf, .appL hof, hlf, hlamf, fun h1 h2 => by
                have ⟨_, b0, heq⟩ := hβf h1 h2
                cases heq; exact absurd rfl hne⟩
            · exact Or.inr ⟨orig, m, rest, .appL hof, hm, hlf⟩
          | appR h' =>
            rcases ih a (by omega) hnfa h' with ⟨sa, hoa, hla, hlama, hβa⟩ | ⟨orig, m, rest, hoa, hm, hla⟩
            · exact Or.inl ⟨sa, .appR hoa, hla, hlama, fun h1 h2 => by
                have ⟨hc, _⟩ := hβa h1 h2; cases hc⟩
            · exact Or.inr ⟨orig, m, rest, .appR hoa, hm, hla⟩
      | var lv n =>
        cases hocc with
        | here _ => exact Or.inl ⟨_, .here _, rfl, fun h => h, fun h _ => by simp [lFullStep, isLam] at h⟩
        | appL h' =>
          cases h'
          exact Or.inl ⟨.var lv n, .appL (.here _), rfl, fun h => h, fun h _ => by simp [lFullStep, isLam] at h⟩
        | appR h' =>
          rcases ih a (by omega) hnfa h' with ⟨sa, hoa, hla, hlama, hβa⟩ | ⟨orig, m, rest, hoa, hm, hla⟩
          · exact Or.inl ⟨sa, .appR hoa, hla, hlama, fun h1 h2 => by
              have ⟨hc, _⟩ := hβa h1 h2; cases hc⟩
          · exact Or.inr ⟨orig, m, rest, .appR hoa, hm, hla⟩
      | app lf f₁ f₂ =>
        cases hocc with
        | here _ => exact Or.inl ⟨_, .here _, rfl, fun h => h, fun h _ => by simp [lFullStep, isLam] at h⟩
        | appL h' =>
          rcases ih (.app lf f₁ f₂) (by omega) hnff h' with ⟨sf, hof, hlf, hlamf, hβf⟩ | ⟨orig, m, rest, hof, hm, hlf⟩
          · exact Or.inl ⟨sf, .appL hof, hlf, hlamf, fun h1 h2 => by
              have ⟨_, _, heq⟩ := hβf h1 h2; cases heq⟩
          · exact Or.inr ⟨orig, m, rest, .appL hof, hm, hlf⟩
        | appR h' =>
          rcases ih a (by omega) hnfa h' with ⟨sa, hoa, hla, hlama, hβa⟩ | ⟨orig, m, rest, hoa, hm, hla⟩
          · exact Or.inl ⟨sa, .appR hoa, hla, hlama, fun h1 h2 => by
              have ⟨hc, _⟩ := hβa h1 h2; cases hc⟩
          · exact Or.inr ⟨orig, m, rest, .appR hoa, hm, hla⟩

/-- Lévy well-labeledness invariant ensuring no redex label is ever contracted twice. -/
structure WellLabeled (Done : List Label) (u : LTerm) : Prop where
  done_no_lam : ∀ β ∈ Done, ∀ c b, ¬ Occurs false c (.lam β b) u
  done_closed : ∀ β ∈ Done, ∀ γ, labelMentions γ β → γ ∈ Done
  term_closed : ∀ c sub, Occurs false c sub u → ∀ γ, labelMentions γ sub.labelOf → γ ∈ Done
  consistent_fn : ∀ c₁ c₂ sub₁ sub₂,
      Occurs false c₁ sub₁ u → Occurs false c₂ sub₂ u →
      sub₁.labelOf = sub₂.labelOf → c₁ = c₂

/-- **Lévy Uniqueness / Linearity Theorem:**
Contracting all redexes with redex label `β` in a `WellLabeled Done u` term guarantees
`β ∉ Done` and preserves `WellLabeled (β :: Done) (lFullStep β u)`! -/
theorem WellLabeled.step_full {Done : List Label} {u : LTerm} {β : Label} {b₀ : LTerm}
    (hw : WellLabeled Done u) (hred : Occurs false true (.lam β b₀) u) :
    β ∉ Done ∧ WellLabeled (β :: Done) (lFullStep β u) := by
  have hβ_not : β ∉ Done := fun hmem => hw.done_no_lam β hmem true b₀ hred
  have hno_free : ∀ b', ¬ Occurs false false (.lam β b') u := fun b' hocc => by
    have := hw.consistent_fn false true (.lam β b') (.lam β b₀) hocc hred rfl
    cases this
  have hnoβ : ∀ c₀ sub₀, Occurs false c₀ sub₀ u → ¬ labelMentions β sub₀.labelOf :=
    fun c₀ sub₀ h0 hm => hβ_not (hw.term_closed c₀ sub₀ h0 β hm)
  refine ⟨hβ_not, ?_⟩
  constructor
  · -- `done_no_lam`
    intro γ hγ c b hocc
    rcases occurs_lFullStep_origin u.erase.size u (Nat.le_refl _) hno_free hocc with
      ⟨s0, ho0, hl0, hlam0, hβ0⟩ | ⟨orig, m, rest, _, hm, hl0⟩
    · rcases List.mem_cons.mp hγ with rfl | hγ'
      · have ⟨hc, _⟩ := hβ0 rfl rfl; cases hc
      · cases s0 with
        | lam l0 b0 =>
          have : l0 = γ := hl0.symm
          subst this
          exact hw.done_no_lam l0 hγ' c b0 ho0
        | var _ _ => simp [isLam] at hlam0
        | app _ _ _ => simp [isLam] at hlam0
    · have hment : labelMentions β γ := by
        have h1 : (LTerm.lam γ b).labelOf = γ := rfl
        rw [← h1, hl0, labelMentions_append]
        right; left
        rcases hm with rfl | rfl <;> exact Or.inl rfl
      rcases List.mem_cons.mp hγ with rfl | hγ'
      · exact not_labelMentions_self γ hment
      · exact hβ_not (hw.done_closed γ hγ' β hment)
  · -- `done_closed`
    intro γ hγ δ hm
    rcases List.mem_cons.mp hγ with rfl | hγ'
    · exact List.mem_cons_of_mem γ (hw.term_closed true (.lam γ b₀) hred δ hm)
    · exact List.mem_cons_of_mem β (hw.done_closed γ hγ' δ hm)
  · -- `term_closed`
    exact term_closed_lFullStep (hw.term_closed true (.lam β b₀) hred) hw.term_closed
  · -- `consistent_fn`
    intro c₁ c₂ sub₁ sub₂ ho₁ ho₂ hleq
    rcases occurs_lFullStep_origin u.erase.size u (Nat.le_refl _) hno_free ho₁ with
      ⟨s₁, h1, hl₁, _, _⟩ | ⟨o₁, m₁, r₁, h1, hm₁, hl₁⟩ <;>
    rcases occurs_lFullStep_origin u.erase.size u (Nat.le_refl _) hno_free ho₂ with
      ⟨s₂, h2, hl₂, _, _⟩ | ⟨o₂, m₂, r₂, h2, hm₂, hl₂⟩
    · exact hw.consistent_fn c₁ c₂ s₁ s₂ h1 h2 (hl₁.symm.trans (hleq.trans hl₂))
    · exfalso; apply hnoβ c₁ s₁ h1
      rw [← hl₁, hleq, hl₂, labelMentions_append]
      right; left; rcases hm₂ with rfl | rfl <;> exact Or.inl rfl
    · exfalso; apply hnoβ c₂ s₂ h2
      rw [← hl₂, ← hleq, hl₁, labelMentions_append]
      right; left; rcases hm₁ with rfl | rfl <;> exact Or.inl rfl
    · have ⟨heq_o, _⟩ := split_first_marker hm₁ hm₂ (hnoβ c₁ o₁ h1) (hnoβ c₂ o₂ h2)
        (hl₁.symm.trans (hleq.trans hl₂))
      exact hw.consistent_fn c₁ c₂ o₁ o₂ h1 h2 heq_o

/-! ### Fresh Atomic Labeling of Any `Term` -/

/-- Assign a strictly distinct single-atom label `[.atom id]` to every subterm of `t`. -/
def freshLabelAux (next : Nat) : Term → LTerm × Nat
  | .var n => (.var [.atom next] n, next + 1)
  | .lam b =>
    let (b', next') := freshLabelAux (next + 1) b
    (.lam [.atom next] b', next')
  | .app f a =>
    let (f', next1) := freshLabelAux (next + 1) f
    let (a', next2) := freshLabelAux next1 a
    (.app [.atom next] f' a', next2)

def freshLabel (t : Term) : LTerm := (freshLabelAux 0 t).1

theorem freshLabelAux_next_gt (next : Nat) (t : Term) :
    next < (freshLabelAux next t).2 := by
  induction t generalizing next with
  | var _ => simp [freshLabelAux]
  | lam b ih =>
    simp only [freshLabelAux]
    have := ih (next + 1); omega
  | app f a ihf iha =>
    simp only [freshLabelAux]
    have h1 := ihf (next + 1)
    have h2 := iha (freshLabelAux (next + 1) f).2
    omega

theorem freshLabelAux_erase (next : Nat) (t : Term) :
    (freshLabelAux next t).1.erase = t := by
  induction t generalizing next with
  | var _ => rfl
  | lam b ih => simp [freshLabelAux, erase, ih]
  | app f a ihf iha => simp [freshLabelAux, erase, ihf, iha]

theorem freshLabel_erase (t : Term) : (freshLabel t).erase = t :=
  freshLabelAux_erase 0 t

theorem freshLabelAux_occurs_range (next : Nat) (t : Term) :
    ∀ uCtx c sub, Occurs uCtx c sub (freshLabelAux next t).1 →
      ∃ id, sub.labelOf = [.atom id] ∧ next ≤ id ∧ id < (freshLabelAux next t).2 := by
  induction t generalizing next with
  | var n =>
    intro uCtx c sub ho; cases ho
    exact ⟨next, rfl, Nat.le_refl _, by simp [freshLabelAux]⟩
  | lam b ih =>
    intro uCtx c sub ho
    simp only [freshLabelAux] at ho ⊢
    cases ho with
    | here _ =>
      exact ⟨next, rfl, Nat.le_refl _, freshLabelAux_next_gt next (.lam b)⟩
    | lam h' =>
      obtain ⟨id, hl, hlo, hhi⟩ := ih (next + 1) false c sub h'
      exact ⟨id, hl, by omega, hhi⟩
  | app f a ihf iha =>
    intro uCtx c sub ho
    simp only [freshLabelAux] at ho ⊢
    cases ho with
    | here _ =>
      exact ⟨next, rfl, Nat.le_refl _, freshLabelAux_next_gt next (.app f a)⟩
    | appL h' =>
      obtain ⟨id, hl, hlo, hhi⟩ := ihf (next + 1) true c sub h'
      have h2 := freshLabelAux_next_gt (freshLabelAux (next + 1) f).2 a
      exact ⟨id, hl, by omega, by omega⟩
    | appR h' =>
      obtain ⟨id, hl, hlo, hhi⟩ := iha (freshLabelAux (next + 1) f).2 false c sub h'
      have h1 := freshLabelAux_next_gt (next + 1) f
      exact ⟨id, hl, by omega, hhi⟩

theorem freshLabelAux_consistent (next : Nat) (t : Term) :
    ∀ uCtx c₁ c₂ sub₁ sub₂,
      Occurs uCtx c₁ sub₁ (freshLabelAux next t).1 →
      Occurs uCtx c₂ sub₂ (freshLabelAux next t).1 →
      sub₁.labelOf = sub₂.labelOf → c₁ = c₂ := by
  induction t generalizing next with
  | var n =>
    intro uCtx c₁ c₂ sub₁ sub₂ h1 h2 _
    cases h1; cases h2; rfl
  | lam b ih =>
    intro uCtx c₁ c₂ sub₁ sub₂ h1 h2 hleq
    simp only [freshLabelAux] at h1 h2
    cases h1 with
    | here _ =>
      cases h2 with
      | here _ => rfl
      | lam h2' =>
        obtain ⟨id, hl, hlo, _⟩ := freshLabelAux_occurs_range (next + 1) b false c₂ sub₂ h2'
        rw [hl] at hleq; simp [labelOf] at hleq; omega
    | lam h1' =>
      cases h2 with
      | here _ =>
        obtain ⟨id, hl, hlo, _⟩ := freshLabelAux_occurs_range (next + 1) b false c₁ sub₁ h1'
        rw [hl] at hleq; simp [labelOf] at hleq; omega
      | lam h2' => exact ih (next + 1) false c₁ c₂ sub₁ sub₂ h1' h2' hleq
  | app f a ihf iha =>
    intro uCtx c₁ c₂ sub₁ sub₂ h1 h2 hleq
    simp only [freshLabelAux] at h1 h2
    cases h1 with
    | here _ =>
      cases h2 with
      | here _ => rfl
      | appL h2' =>
        obtain ⟨id, hl, hlo, _⟩ := freshLabelAux_occurs_range (next + 1) f true c₂ sub₂ h2'
        rw [hl] at hleq; simp [labelOf] at hleq; omega
      | appR h2' =>
        obtain ⟨id, hl, hlo, _⟩ := freshLabelAux_occurs_range (freshLabelAux (next + 1) f).2 a false c₂ sub₂ h2'
        have hf := freshLabelAux_next_gt (next + 1) f
        rw [hl] at hleq; simp [labelOf] at hleq; omega
    | appL h1' =>
      cases h2 with
      | here _ =>
        obtain ⟨id, hl, hlo, _⟩ := freshLabelAux_occurs_range (next + 1) f true c₁ sub₁ h1'
        rw [hl] at hleq; simp [labelOf] at hleq; omega
      | appL h2' => exact ihf (next + 1) true c₁ c₂ sub₁ sub₂ h1' h2' hleq
      | appR h2' =>
        obtain ⟨id₁, hl₁, _, hhi₁⟩ := freshLabelAux_occurs_range (next + 1) f true c₁ sub₁ h1'
        obtain ⟨id₂, hl₂, hlo₂, _⟩ := freshLabelAux_occurs_range (freshLabelAux (next + 1) f).2 a false c₂ sub₂ h2'
        rw [hl₁, hl₂] at hleq; simp at hleq; omega
    | appR h1' =>
      cases h2 with
      | here _ =>
        obtain ⟨id, hl, hlo, _⟩ := freshLabelAux_occurs_range (freshLabelAux (next + 1) f).2 a false c₁ sub₁ h1'
        have hf := freshLabelAux_next_gt (next + 1) f
        rw [hl] at hleq; simp [labelOf] at hleq; omega
      | appL h2' =>
        obtain ⟨id₁, hl₁, hlo₁, _⟩ := freshLabelAux_occurs_range (freshLabelAux (next + 1) f).2 a false c₁ sub₁ h1'
        obtain ⟨id₂, hl₂, _, hhi₂⟩ := freshLabelAux_occurs_range (next + 1) f true c₂ sub₂ h2'
        rw [hl₁, hl₂] at hleq; simp at hleq; omega
      | appR h2' => exact iha (freshLabelAux (next + 1) f).2 false c₁ c₂ sub₁ sub₂ h1' h2' hleq

theorem freshLabel_wellLabeled (t : Term) : WellLabeled [] (freshLabel t) where
  done_no_lam := fun _ h => by cases h
  done_closed := fun _ h => by cases h
  term_closed := fun c sub hocc γ hm => by
    obtain ⟨id, hl, _, _⟩ := freshLabelAux_occurs_range 0 t false c sub hocc
    rw [hl] at hm
    rcases hm with h1 | h2
    · cases h1
    · cases h2
  consistent_fn := freshLabelAux_consistent 0 t false

/-! ## Section 5: Main Complexity Bounds (`lfull_needed_count_le` and `loSize_le_of_lparSteps`) -/

/-- A sequence of `B` leftmost-outermost `lFullStep` contractions. -/
inductive LNeededSteps : Nat → List Label → LTerm → LTerm → Prop where
  | zero (u : LTerm) : LNeededSteps 0 [] u u
  | step {B : Nat} {ls : List Label} {u u' : LTerm} {α : Label} :
      u.headRedexLabel = some α →
      LNeededSteps B ls (lFullStep α u) u' →
      LNeededSteps (B + 1) (α :: ls) u u'

theorem LNeededSteps.to_LParSteps {B : Nat} {ls : List Label} {u u' : LTerm}
    (h : LNeededSteps B ls u u') : LParSteps (fun _ => True) u u' := by
  induction h with
  | zero u => exact .refl u
  | step _ _ ih =>
    exact .step ((lFullStep_to_LParStep _ _).mono (fun _ _ => trivial)) ih

/-- Length of a `Nodup` list contained in `F` is at most `F.length`. -/
private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {xs F : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ F) → xs.length ≤ F.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, F, hnd, hsub => by
    have hxF : x ∈ F := hsub x (List.mem_cons_self ..)
    have hnd_tail : xs.Nodup := (List.nodup_cons.mp hnd).2
    have hx_not : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hsub' : ∀ y ∈ xs, y ∈ F.erase x := fun y hy => by
      have hne : y ≠ x := fun h => hx_not (h ▸ hy)
      exact List.mem_erase_of_ne hne |>.mpr (hsub y (List.mem_cons_of_mem x hy))
    have hih := nodup_length_le_of_subset hnd_tail hsub'
    have hlen : (F.erase x).length + 1 = F.length := by
      have := List.length_erase_of_mem hxF
      have hpos : 0 < F.length := List.length_pos_of_mem hxF
      omega
    simp only [List.length_cons]
    omega

/-- **Main Bound 1 (`lfull_needed_count_le`):**
Given `NormalizesIn BetaStep L t nf` and ANY sequence of `B` leftmost-outermost `lFullStep`s
starting from `freshLabel t` reaching `u`:
1. `B ≤ L`,
2. `WellLabeled` holds at `u` (with the `B` distinct labels `ls` contracted),
3. `u` still reduces to the labeled normal form `n̂f` using only the `≤ L` labels in `F`,
4. if `u.headRedexLabel = none`, then `u.erase = nf`! -/
theorem lfull_needed_count_le {L B : Nat} {t nf : Term} {ls : List Label} {u : LTerm}
    (hnorm : NormalizesIn BetaStep L t nf)
    (hsteps : LNeededSteps B ls (freshLabel t) u) :
    B ≤ L ∧
    ∃ (F : List Label) (nfL : LTerm),
      F.length ≤ L ∧
      LParSteps (· ∈ F) u nfL ∧
      nfL.erase = nf ∧
      nfL.headRedexLabel = none ∧
      WellLabeled ls.reverse u ∧
      (u.headRedexLabel = none → u.erase = nf) := by
  have hb : StepsIn BetaStep L (freshLabel t).erase nf := by rw [freshLabel_erase]; exact hnorm.1
  obtain ⟨F, nfL, hFlen, hparF, hnf_erase⟩ := lift_stepsIn hb
  have hnf_norm : nfL.headRedexLabel = none :=
    headRedexLabel_none_of_isNormal (by rw [hnf_erase]; exact hnorm.2)
  -- Track `WellLabeled`, `LParSteps (· ∈ F) u nfL`, `ls.Nodup`, and `∀ α ∈ ls, α ∈ F` along `hsteps`!
  suffices ∀ {B' : Nat} {ls' Done : List Label} {w w' : LTerm},
      LNeededSteps B' ls' w w' →
      WellLabeled Done w →
      LParSteps (· ∈ F) w nfL →
      ls'.length = B' ∧
      ls'.Nodup ∧
      (∀ α ∈ ls', α ∉ Done ∧ α ∈ F) ∧
      LParSteps (· ∈ F) w' nfL ∧
      WellLabeled (ls'.reverse ++ Done) w' by
    have ⟨hlen, hnd, hmem, hpar_u, hwl_u⟩ :=
      this hsteps (freshLabel_wellLabeled t) hparF
    have hBle : B ≤ L := by
      have h1 := nodup_length_le_of_subset hnd (fun α h => (hmem α h).2)
      omega
    refine ⟨hBle, F, nfL, hFlen, hpar_u, hnf_erase, hnf_norm, by simpa using hwl_u, ?_⟩
    intro hu_norm
    have := hpar_u.eq_of_headRedexLabel_none hu_norm
    rw [← this, hnf_erase]
  intro B' ls' Done w w' hs
  induction hs generalizing Done with
  | zero w =>
    intro hwl hpar
    exact ⟨rfl, List.nodup_nil, (fun _ h => by cases h), hpar, by simpa using hwl⟩
  | @step B₀ ls₀ w w' α hα rest ih =>
    intro hwl hpar
    have hαF : α ∈ F := headRedexLabel_mem_of_normalizes hpar hnf_norm hα
    obtain ⟨b₀, hred⟩ := occurs_headRedexLabel hα false
    have ⟨hα_not, hwl'⟩ := hwl.step_full hred
    -- Join `w ⇒_{· = α} lFullStep α w` with `w ⇒_{· ∈ F}* nfL`!
    obtain ⟨wJoin, hpar', hstep_nf⟩ := hpar.strip (lFullStep_to_LParStep α w)
    have hJoin_eq : wJoin = nfL := hstep_nf.eq_of_headRedexLabel_none hnf_norm
    subst hJoin_eq
    have ⟨hlen', hnd', hmem', hpar_end, hwl_end⟩ := ih hwl' hpar'
    refine ⟨by simp [hlen'], ?_, ?_, hpar_end, ?_⟩
    · exact List.nodup_cons.mpr ⟨fun h => (hmem' α h).1 (List.mem_cons_self ..), hnd'⟩
    · intro γ hγ
      rcases List.mem_cons.mp hγ with rfl | hγ'
      · exact ⟨hα_not, hαF⟩
      · have ⟨hnot', hF'⟩ := hmem' γ hγ'
        exact ⟨fun hD => hnot' (List.mem_cons_of_mem α hD), hF'⟩
    · simpa [List.reverse_cons, List.append_assoc] using hwl_end

private theorem filter_cons_length_le {α : Type} [DecidableEq α] [BEq α] [LawfulBEq α]
    (a : α) (Done : List α) :
    ∀ (ys : List α),
      (ys.filter (fun x => !((a :: Done).contains x))).length ≤
        (ys.filter (fun x => !(Done.contains x))).length
  | [] => Nat.le_refl 0
  | z :: zs => by
    have ih := filter_cons_length_le a Done zs
    simp only [List.filter_cons]
    by_cases hz : z = a
    · subst hz
      have h1 : (z :: Done).contains z = true := List.contains_iff_mem.mpr (List.mem_cons_self ..)
      rw [h1]
      cases Done.contains z <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
    · have h1 : (a :: Done).contains z = Done.contains z := by
        cases hc : Done.contains z with
        | true => exact List.contains_iff_mem.mpr (List.mem_cons_of_mem a (List.contains_iff_mem.mp hc))
        | false =>
          cases hc2 : (a :: Done).contains z with
          | false => rfl
          | true =>
            rcases List.mem_cons.mp (List.contains_iff_mem.mp hc2) with rfl | hm
            · exact absurd rfl hz
            · rw [List.contains_iff_mem.mpr hm] at hc; cases hc
      rw [h1]
      cases Done.contains z <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

private theorem filter_cons_length_lt {α : Type} [DecidableEq α] [BEq α] [LawfulBEq α]
    {a : α} {Done : List α} (hnot : a ∉ Done) :
    ∀ {F : List α}, a ∈ F →
      (F.filter (fun x => !((a :: Done).contains x))).length <
        (F.filter (fun x => !(Done.contains x))).length
  | [], h => by cases h
  | y :: ys, h => by
    simp only [List.filter_cons]
    rcases List.mem_cons.mp h with rfl | hmem
    · have h1 : (a :: Done).contains a = true := List.contains_iff_mem.mpr (List.mem_cons_self ..)
      have h2 : Done.contains a = false := by
        cases hc : Done.contains a with
        | false => rfl
        | true => exact absurd (List.contains_iff_mem.mp hc) hnot
      rw [h1, h2]
      have hle := filter_cons_length_le a Done ys
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
    · have hsub := filter_cons_length_lt hnot hmem
      by_cases hy : y = a
      · subst hy
        have h1 : (y :: Done).contains y = true := List.contains_iff_mem.mpr (List.mem_cons_self ..)
        have h2 : Done.contains y = false := by
          cases hc : Done.contains y with
          | false => rfl
          | true => exact absurd (List.contains_iff_mem.mp hc) hnot
        rw [h1, h2]
        simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
      · have h1 : (a :: Done).contains y = Done.contains y := by
          cases hc : Done.contains y with
          | true => exact List.contains_iff_mem.mpr (List.mem_cons_of_mem a (List.contains_iff_mem.mp hc))
          | false =>
            cases hc2 : (a :: Done).contains y with
            | false => rfl
            | true =>
              rcases List.mem_cons.mp (List.contains_iff_mem.mp hc2) with rfl | hm
              · exact absurd rfl hy
              · rw [List.contains_iff_mem.mpr hm] at hc; cases hc
        rw [h1]
        cases Done.contains y <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

/-- **Main Bound 2 (`loSize_le_of_lparSteps`):**
For any `WellLabeled Done u` with `LParSteps (· ∈ F) u nfL` and normal `nfL`:
`u.loSize ≤ F.length + nfL.erase.size`!
(Proved by iterating `lFullStep α` at most `F.length` times from `u` to `nfL`!) -/
theorem loSize_le_of_lparSteps {F : List Label} {nfL : LTerm}
    (hnf : nfL.headRedexLabel = none) :
    ∀ (fuel : Nat) (Done : List Label) (u : LTerm),
      (F.filter (fun α => !(Done.contains α))).length ≤ fuel →
      WellLabeled Done u →
      LParSteps (· ∈ F) u nfL →
      u.loSize ≤ fuel + nfL.erase.size := by
  intro fuel
  induction fuel with
  | zero =>
    intro Done u hrem hwl hpar
    cases hα : u.headRedexLabel with
    | none =>
      have heq := hpar.eq_of_headRedexLabel_none hα
      subst heq
      rw [loSize_eq_erase_size_of_normal hα]; omega
    | some α =>
      exfalso
      have hαF : α ∈ F := headRedexLabel_mem_of_normalizes hpar hnf hα
      obtain ⟨b₀, hred⟩ := occurs_headRedexLabel hα false
      have hα_not : α ∉ Done := (hwl.step_full hred).1
      have hmem_filt : α ∈ F.filter (fun x => !(Done.contains x)) := by
        rw [List.mem_filter]
        refine ⟨hαF, ?_⟩
        cases hc : Done.contains α with
        | false => rfl
        | true =>
          have : α ∈ Done := by simpa [List.contains_iff_mem] using hc
          exact absurd this hα_not
      have hpos : 0 < (F.filter (fun x => !(Done.contains x))).length :=
        List.length_pos_of_mem hmem_filt
      omega
  | succ k ih =>
    intro Done u hrem hwl hpar
    cases hα : u.headRedexLabel with
    | none =>
      have heq := hpar.eq_of_headRedexLabel_none hα
      subst heq
      rw [loSize_eq_erase_size_of_normal hα]; omega
    | some α =>
      have hαF : α ∈ F := headRedexLabel_mem_of_normalizes hpar hnf hα
      obtain ⟨b₀, hred⟩ := occurs_headRedexLabel hα false
      have ⟨hα_not, hwl'⟩ := hwl.step_full hred
      obtain ⟨wJoin, hpar', hstep_nf⟩ := hpar.strip (lFullStep_to_LParStep α u)
      have hJoin_eq : wJoin = nfL := hstep_nf.eq_of_headRedexLabel_none hnf
      subst hJoin_eq
      have hlt : (F.filter (fun x => !((α :: Done).contains x))).length <
          (F.filter (fun x => !(Done.contains x))).length := filter_cons_length_lt hα_not hαF
      have hrem' : (F.filter (fun x => !((α :: Done).contains x))).length ≤ k :=
        Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hrem)
      have hih := ih (α :: Done) (lFullStep α u) hrem' hwl' hpar'
      have hlo := loSize_le_lFullStep_succ hα
      omega

theorem loSize_le_of_lparSteps' {F Done : List Label} {u nfL : LTerm}
    (hnf : nfL.headRedexLabel = none)
    (hwl : WellLabeled Done u)
    (hpar : LParSteps (· ∈ F) u nfL) :
    u.loSize ≤ F.length + nfL.erase.size :=
  loSize_le_of_lparSteps hnf F.length Done u (List.length_filter_le _ _) hwl hpar

end LTerm

end EAL1
end LambdaEval

