import LambdaEval.Proofs.CostModel
import LambdaEval.Proofs.LO.Machine

/-!
# Leftmost-Outermost Reduction: Determinism and Inversions

`LOStep` is deterministic, and leftmost-outermost normalization of an abstraction or of a
variable-headed spine decomposes into normalizations of its parts.
-/

namespace LambdaEval

open Term LO

theorem IsNormal.not_loStep {t t' : Term} (h : IsNormal t) : ¬ LOStep t t' :=
  fun hs => h _ hs.toBetaStep

theorem IsNormal.app_left {f a : Term} (h : IsNormal (.app f a)) : IsNormal f :=
  fun _ hs => h _ (.appL hs)

theorem IsNormal.app_right {f a : Term} (h : IsNormal (.app f a)) : IsNormal a :=
  fun _ hs => h _ (.appR hs)

theorem IsNormal.lam_body {b : Term} (h : IsNormal (.lam b)) : IsNormal b :=
  fun _ hs => h _ (.lam hs)

theorem LOStep.deterministic {t t₁ t₂ : Term} (h₁ : LOStep t t₁) (h₂ : LOStep t t₂) : t₁ = t₂ := by
  induction h₁ generalizing t₂ with
  | beta body arg =>
    cases h₂ with
    | beta => rfl
    | appL hf _ => exact absurd rfl (hf body)
    | appR hf _ _ => exact absurd rfl (hf body)
  | lam _ ih =>
    cases h₂ with
    | lam h => rw [ih h]
  | appL hf hs ih =>
    cases h₂ with
    | beta => exact absurd rfl (hf _)
    | appL _ h => rw [ih h]
    | appR _ hn _ => exact absurd hs hn.not_loStep
  | appR hf hn _ ih =>
    cases h₂ with
    | beta => exact absurd rfl (hf _)
    | appL _ h => exact absurd h hn.not_loStep
    | appR _ _ h => rw [ih h]

/-- A normalizing term that takes an LO step normalizes from the reduct in one step fewer. -/
theorem NormalizesIn.of_loStep {L : Nat} {u u' nf : Term} (hs : LOStep u u')
    (h : NormalizesIn LOStep L u nf) : ∃ L', L = L' + 1 ∧ NormalizesIn LOStep L' u' nf := by
  obtain ⟨hsteps, hnf⟩ := h
  cases hsteps with
  | refl => exact absurd hs hnf.not_loStep
  | step h₁ h₂ => exact ⟨_, rfl, (LOStep.deterministic h₁ hs) ▸ h₂, hnf⟩

theorem NormalizesIn.lam_inv {L : Nat} {u nf : Term} (h : NormalizesIn LOStep L (.lam u) nf) :
    ∃ nf', nf = .lam nf' ∧ NormalizesIn LOStep L u nf' := by
  obtain ⟨hsteps, hnf⟩ := h
  generalize hw : Term.lam u = w at hsteps
  induction hsteps generalizing u with
  | refl => subst hw; exact ⟨u, rfl, .refl u, hnf.lam_body⟩
  | step hs _ ih =>
    subst hw
    cases hs with
    | lam hb =>
      obtain ⟨nf', rfl, hrest, hn⟩ := ih hnf rfl
      exact ⟨nf', rfl, .step hb hrest, hn⟩

/-- Variable-headed applications: their LO-reducts stay variable-headed. -/
inductive Rigid : Term → Prop where
  | var (x : Nat) : Rigid (.var x)
  | app {f : Term} (a : Term) : Rigid f → Rigid (.app f a)

theorem Rigid.not_lam {f : Term} (h : Rigid f) (b : Term) : f ≠ .lam b := by
  cases h <;> simp

theorem Rigid.loStep {f f' : Term} (h : Rigid f) (hs : LOStep f f') : Rigid f' := by
  induction h generalizing f' with
  | var => cases hs
  | app a hf ih =>
    cases hs with
    | beta => exact absurd rfl (hf.not_lam _)
    | appL _ h => exact .app a (ih h)
    | appR _ _ _ => exact .app _ hf

/-- LO normalization of `f a` with `f` rigid: first `f`, then `a`. -/
theorem NormalizesIn.app_rigid {L : Nat} {f a nf : Term} (hf : Rigid f)
    (h : NormalizesIn LOStep L (.app f a) nf) :
    ∃ L₁ L₂ f' a', L = L₁ + L₂ ∧ NormalizesIn LOStep L₁ f f' ∧ NormalizesIn LOStep L₂ a a' ∧
      nf = .app f' a' := by
  obtain ⟨hsteps, hnf⟩ := h
  generalize hw : Term.app f a = w at hsteps
  induction hsteps generalizing f a with
  | refl =>
    subst hw
    exact ⟨0, 0, f, a, rfl, ⟨.refl f, hnf.app_left⟩, ⟨.refl a, hnf.app_right⟩, rfl⟩
  | step hs _ ih =>
    subst hw
    cases hs with
    | beta => exact absurd rfl (hf.not_lam _)
    | appL _ h =>
      obtain ⟨L₁, L₂, f', a', rfl, ⟨h₁, hn₁⟩, h₂, rfl⟩ := ih (hf.loStep h) hnf rfl
      exact ⟨L₁ + 1, L₂, f', a', by omega, ⟨.step h h₁, hn₁⟩, h₂, rfl⟩
    | appR _ _ h =>
      obtain ⟨L₁, L₂, f', a', rfl, h₁, ⟨h₂, hn₂⟩, rfl⟩ := ih hf hnf rfl
      exact ⟨L₁, L₂ + 1, f', a', by omega, h₁, ⟨.step h h₂, hn₂⟩, rfl⟩

/-- Arguments normalizing one by one, with total step count. -/
inductive ArgsNorm : List Term → Nat → List Term → Prop where
  | nil : ArgsNorm [] 0 []
  | cons {u n : Term} {us ns : List Term} {L₁ L₂ : Nat} :
      NormalizesIn LOStep L₁ u n → ArgsNorm us L₂ ns → ArgsNorm (u :: us) (L₁ + L₂) (n :: ns)

theorem ArgsNorm.length_eq {us ns : List Term} {L : Nat} (h : ArgsNorm us L ns) :
    ns.length = us.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem ArgsNorm.snoc {us ns : List Term} {L₁ L₂ : Nat} {u n : Term} (h : ArgsNorm us L₁ ns)
    (hu : NormalizesIn LOStep L₂ u n) : ArgsNorm (us ++ [u]) (L₁ + L₂) (ns ++ [n]) := by
  induction h with
  | nil => simpa using ArgsNorm.cons hu .nil
  | cons h₁ _ ih =>
    have := ArgsNorm.cons h₁ ih
    rw [Nat.add_assoc]
    exact this

theorem spine_append (h : Term) (as bs : List Term) : spine h (as ++ bs) = spine (spine h as) bs := by
  induction as generalizing h with
  | nil => rfl
  | cons a as ih => exact ih _

theorem Rigid.spine {h : Term} (hh : Rigid h) (as : List Term) : Rigid (spine h as) := by
  induction as generalizing h with
  | nil => exact hh
  | cons a as ih => exact ih (.app a hh)

/-- LO normalization of a rigid spine: the head, then each argument in order. -/
theorem NormalizesIn.spine_rigid {h : Term} (hh : Rigid h) (us : List Term) :
    ∀ {L : Nat} {nf : Term}, NormalizesIn LOStep L (spine h us) nf →
      ∃ L₁ L₂ h' ns, L = L₁ + L₂ ∧ NormalizesIn LOStep L₁ h h' ∧ ArgsNorm us L₂ ns ∧
        nf = spine h' ns := by
  induction us using List.reverseRecOn with
  | nil => intro L nf hn; exact ⟨L, 0, nf, [], rfl, hn, .nil, rfl⟩
  | append_singleton us u ih =>
    intro L nf hn
    rw [spine_append] at hn
    obtain ⟨L₁, L₂, f', a', rfl, hf, ha, rfl⟩ := NormalizesIn.app_rigid (hh.spine us) hn
    obtain ⟨M₁, M₂, h', ns, rfl, hh', hargs, rfl⟩ := ih hf
    exact ⟨M₁, M₂ + L₂, h', ns ++ [a'], by omega, hh', hargs.snoc ha,
      by rw [spine_append]; rfl⟩

/-- LO normalization of a variable applied to arguments: each argument, in order. -/
theorem NormalizesIn.spine_var {x L : Nat} {us : List Term} {nf : Term}
    (hn : NormalizesIn LOStep L (spine (.var x) us) nf) :
    ∃ ns, ArgsNorm us L ns ∧ nf = spine (.var x) ns := by
  obtain ⟨L₁, L₂, h', ns, rfl, ⟨hs, _⟩, hargs, rfl⟩ := NormalizesIn.spine_rigid (.var x) us hn
  cases hs with
  | refl => exact ⟨ns, by simpa using hargs, rfl⟩
  | step h _ => cases h

/-- LO steps lift through a spine when the head is not an abstraction. -/
theorem LOStep.spine {h h' : Term} (hs : LOStep h h') (hh : ∀ b, h ≠ .lam b) (as : List Term) :
    LOStep (LO.spine h as) (LO.spine h' as) := by
  induction as generalizing h h' with
  | nil => exact hs
  | cons a as ih => exact ih (.appL hh hs) (by simp)

theorem encode_spine (h : Term) (ns : List Term) :
    (LO.spine h ns).encode = List.replicate ns.length true ++ h.encode ++ (ns.map Term.encode).flatten := by
  induction ns generalizing h with
  | nil => simp [LO.spine]
  | cons n ns ih =>
    simp only [LO.spine, ih, Term.encode, List.length_cons, List.map_cons, List.flatten_cons,
      List.replicate_succ']
    simp

theorem size_spine (h : Term) (ns : List Term) :
    (LO.spine h ns).size = ns.length + h.size + (ns.map Term.size).sum := by
  induction ns generalizing h with
  | nil => simp [LO.spine]
  | cons n ns ih =>
    simp only [LO.spine, ih, Term.size, List.length_cons, List.map_cons, List.sum_cons]
    omega

end LambdaEval
