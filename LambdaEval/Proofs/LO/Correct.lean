import LambdaEval.Proofs.LO.Unfold
import LambdaEval.Proofs.LO.Facts
import Mathlib.Tactic.Linarith

/-!
# Correctness and Step Bound of the Strong Closure Machine

If `t` normalizes to `nf` in `L` leftmost-outermost steps, the machine started on `t` halts
(reaches `cont []`), having emitted exactly `nf.encode` and performed exactly `L` β-steps, within
`|t| + (2T + 1)((T + 1)(|t| + 1) + 1)` steps in total, where `T = L + |nf|`.

The step bound uses the *height* of closures (code size plus the height of the environment).
Administrative steps (application descent, variable lookup) strictly decrease the height of the
current closure; every other step is a β-step or emits output, and raises heights by at most
`|t| + 1`.
-/

namespace LambdaEval
namespace LO

open Term

theorem Run.silent {s s' s'' : State} {β n : Nat} {o : List Bool}
    (hs : LO.step s = some (s', [], false)) (h : Run β n s' o s'') : Run β (n + 1) s o s'' := by
  simpa using Run.step hs h

theorem Run.emit {s s' s'' : State} {β n : Nat} {out o : List Bool}
    (hs : LO.step s = some (s', out, false)) (h : Run β n s' o s'') :
    Run β (n + 1) s (out ++ o) s'' := by
  simpa using Run.step hs h

theorem Run.beta {s s' s'' : State} {β n : Nat} {o : List Bool}
    (hs : LO.step s = some (s', [], true)) (h : Run β n s' o s'') :
    Run (β + 1) (n + 1) s o s'' := by
  have := Run.step hs h
  simp only [Bool.toNat_true, List.nil_append] at this
  rwa [Nat.add_comm]

theorem step_halt : LO.step (.cont []) = none := rfl

/-! ### Heights and code sizes -/

mutual
/-- Height of an entry: code size plus environment height. -/
def Entry.height : Entry → Nat
  | .lvl _ => 0
  | .clo c e => c.size + Entry.envHeight e

/-- Height of an environment: one more than its highest entry. -/
def Entry.envHeight : List Entry → Nat
  | [] => 0
  | x :: xs => max (x.height + 1) (Entry.envHeight xs)
end

theorem Entry.envHeight_cons (x : Entry) (xs : List Entry) :
    Entry.envHeight (x :: xs) = max (x.height + 1) (Entry.envHeight xs) := by
  rw [Entry.envHeight]

theorem Entry.height_clo (c : Term) (e : List Entry) :
    (Entry.clo c e).height = c.size + Entry.envHeight e := by
  rw [Entry.height]

theorem Entry.height_lt_envHeight {x : Entry} {e : List Entry} (h : x ∈ e) :
    x.height < Entry.envHeight e := by
  induction e with
  | nil => cases h
  | cons y ys ih =>
    rw [Entry.envHeight_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

/-- Every code inside an entry has size at most `S`. -/
inductive Entry.Small (S : Nat) : Entry → Prop where
  | lvl {l : Nat} : Entry.Small S (.lvl l)
  | clo {c : Term} {e : List Entry} :
      c.size ≤ S → (∀ x ∈ e, Entry.Small S x) → Entry.Small S (.clo c e)

theorem Entry.WF.clo_env {k : Nat} {c : Term} {e : List Entry} (h : Entry.WF k (.clo c e)) :
    ∀ x ∈ e, Entry.WF k x := by
  cases h with
  | clo h => exact h

theorem Entry.Small.code {S : Nat} {c : Term} {e : List Entry} (h : Entry.Small S (.clo c e)) :
    c.size ≤ S := by
  cases h with
  | clo h _ => exact h

theorem Entry.Small.env {S : Nat} {c : Term} {e : List Entry} (h : Entry.Small S (.clo c e)) :
    ∀ x ∈ e, Entry.Small S x := by
  cases h with
  | clo _ h => exact h

/-! ### The main induction -/

/-- Invariant on a stack closure: well-formed at depth `k`, small codes, height `≤ H + S`. -/
def StackOK (k S H : Nat) (c : Clos) : Prop :=
  Entry.WF k (.clo c.1 c.2) ∧ Entry.Small S (.clo c.1 c.2) ∧ (Entry.clo c.1 c.2).height ≤ H + S

/-- Correctness with step bound for every `eval` state, proved by induction on `L + |nf|`.
`S` bounds code sizes; `M` bounds the environment height `H` plus `(L + |nf| + 1)(S + 1)`. -/
def EvalSpec (S M L : Nat) (nf : Term) : Prop :=
  ∀ (code : Term) (env : List Entry) (stack : List Clos) (k : Nat) (D : List (List Clos × Nat))
    (H : Nat),
    (∀ x ∈ env, Entry.WF k x ∧ Entry.Small S x) → (∀ c ∈ stack, StackOK k S H c) →
    code.size ≤ S → Entry.envHeight env ≤ H → H + (L + nf.size + 1) * (S + 1) ≤ M →
    NormalizesIn LOStep L (readback k code env stack) nf →
    ∃ n, Run L n (.eval code env stack k D) nf.encode (.cont D) ∧
      n ≤ code.size + Entry.envHeight env + (2 * (L + nf.size) + 1) * (M + 1)

/-- Pending arguments: each normalizes in turn, emitting the normal forms' encodings. -/
theorem args_run {S M N : Nat} (ihN : ∀ L nf, L + nf.size < N → EvalSpec S M L nf) (k : Nat)
    (D : List (List Clos × Nat)) (H : Nat) :
    ∀ (stack : List Clos) (L : Nat) (ns : List Term),
      (∀ c ∈ stack, StackOK k S H c) →
      ArgsNorm (stack.map fun c => (Entry.clo c.1 c.2).toTerm k) L ns →
      L + (ns.map Term.size).sum < N →
      H + S + (L + (ns.map Term.size).sum + 1) * (S + 1) ≤ M →
      ∃ n, Run L n (.cont ((stack, k) :: D)) (ns.map Term.encode).flatten (.cont D) ∧
        n ≤ 1 + 2 * (M + 1) * (L + (ns.map Term.size).sum + ns.length)
  | [], L, ns, _, hargs, _, _ => by
    cases hargs
    exact ⟨1, Run.silent rfl (.refl _), by simp⟩
  | (c, e) :: stack, _, _, hok, hargs, hN, hM => by
    cases hargs with
    | @cons _ n _ ns L₁ L₂ h₁ hrest =>
      simp only [List.map_cons, List.sum_cons, List.length_cons] at hN hM ⊢
      obtain ⟨hwf, hsm, hht⟩ := hok (c, e) (by simp)
      simp only [Entry.height_clo] at hht
      have hM₁ : H + S + (L₁ + n.size + 1) * (S + 1) ≤ M :=
        le_trans (by gcongr <;> omega) hM
      obtain ⟨n₁, hr₁, hn₁⟩ := ihN L₁ n (by omega) c e [] k ((stack, k) :: D) (H + S)
        (fun x hx => ⟨hwf.clo_env x hx, hsm.env x hx⟩) (by simp) hsm.code (by omega) hM₁
        (by simpa [readback, spine] using h₁)
      have hM₂ : H + S + (L₂ + (ns.map Term.size).sum + 1) * (S + 1) ≤ M :=
        le_trans (by gcongr <;> omega) hM
      obtain ⟨n₂, hr₂, hn₂⟩ := args_run ihN k D H stack L₂ ns
        (fun c hc => hok c (by simp [hc])) hrest (by omega) hM₂
      refine ⟨_, Run.silent rfl (hr₁.trans hr₂), ?_⟩
      have hHS : H + S + 1 ≤ M := (by nlinarith [hM])
      nlinarith

/-- A head variable `x` with argument closures `stack`: emit and normalize the arguments. -/
theorem head_run {S M N L x k H : Nat} {nf : Term} {stack : List Clos}
    {D : List (List Clos × Nat)}
    (ihN : ∀ L nf, L + nf.size < N → EvalSpec S M L nf) (hLN : L + nf.size < N + 1)
    (hok : ∀ c ∈ stack, StackOK k S H c) (hM : H + (L + nf.size + 1) * (S + 1) ≤ M)
    (hn : NormalizesIn LOStep L
      (spine (.var x) (stack.map fun c => (Entry.clo c.1 c.2).toTerm k)) nf) :
    ∃ n, Run L n (.cont ((stack, k) :: D))
        (nf.encode.drop (stack.length + (Term.var x).encode.length)) (.cont D) ∧
      n + 1 ≤ (2 * (L + nf.size) + 1) * (M + 1) ∧
      nf.encode = List.replicate stack.length true ++ (Term.var x).encode ++
        nf.encode.drop (stack.length + (Term.var x).encode.length) := by
  obtain ⟨ns, hargs, rfl⟩ := hn.spine_var
  have hlen := hargs.length_eq
  simp only [List.length_map] at hlen
  rw [size_spine, hlen] at hLN hM ⊢
  simp only [Term.size] at hLN hM ⊢
  have henc : (spine (.var x) ns).encode.drop (stack.length + (Term.var x).encode.length) =
      (ns.map Term.encode).flatten := by
    rw [encode_spine, hlen, List.drop_left' (by simp)]
  rw [henc]
  have hM' : H + S + (L + (ns.map Term.size).sum + 1) * (S + 1) ≤ M :=
    (by nlinarith [hM])
  obtain ⟨n, hr, hn⟩ := args_run ihN k D H stack L ns hok hargs (by omega) hM'
  refine ⟨n, hr, ?_, by rw [encode_spine, hlen]⟩
  rw [hlen] at hn
  nlinarith

theorem evalSpec (S M : Nat) : ∀ N L nf, L + nf.size < N → EvalSpec S M L nf
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | N + 1, L, nf, hLN => by
    have ihN := evalSpec S M N
    suffices H : ∀ m code env, code.size + Entry.envHeight env = m →
        ∀ stack k D H,
        (∀ x ∈ env, Entry.WF k x ∧ Entry.Small S x) → (∀ c ∈ stack, StackOK k S H c) →
        code.size ≤ S → Entry.envHeight env ≤ H → H + (L + nf.size + 1) * (S + 1) ≤ M →
        NormalizesIn LOStep L (readback k code env stack) nf →
        ∃ n, Run L n (.eval code env stack k D) nf.encode (.cont D) ∧
          n ≤ code.size + Entry.envHeight env + (2 * (L + nf.size) + 1) * (M + 1) from
      fun code env => H _ code env rfl
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ihm =>
    intro code env hm stack k D H henv hok hS hH hM hn
    cases code with
    | app f a =>
      rw [readback_app] at hn
      simp only [Term.size] at hS hm ⊢
      obtain ⟨n, hr, hb⟩ := ihm _ (by omega) f env rfl ((a, env) :: stack) k D H henv
        (by
          intro c hc
          simp only [List.mem_cons] at hc
          rcases hc with rfl | hc
          · refine ⟨.clo fun x hx => (henv x hx).1, .clo (by dsimp only; omega)
              fun x hx => (henv x hx).2, ?_⟩
            simp only [Entry.height_clo]
            omega
          · exact hok c hc) (by omega) hH hM hn
      exact ⟨n + 1, Run.silent rfl hr, by omega⟩
    | lam b =>
      have hM₁ : H + S + 1 ≤ M := (by nlinarith [hM])
      cases stack with
      | nil =>
        rw [readback_lam (fun x hx => (henv x hx).1)] at hn
        obtain ⟨nf', rfl, hn'⟩ := hn.lam_inv
        simp only [Term.size] at hLN hS hM ⊢
        obtain ⟨n, hr, hb⟩ := ihN L nf' (by omega) b (.lvl k :: env) [] (k + 1) D (H + S + 1)
          (by
            intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact ⟨.lvl (by omega), .lvl⟩
            · exact ⟨(henv x hx).1.mono (by omega), (henv x hx).2⟩)
          (by simp) (by omega)
          (by rw [Entry.envHeight_cons]; simp only [Entry.height]; omega)
          ((by nlinarith [hM])) hn'
        refine ⟨n + 1, (Run.emit (s := .eval (.lam b) env [] k D) rfl hr :
          Run L (n + 1) _ ([false, true] ++ nf'.encode) _), ?_⟩
        rw [Entry.envHeight_cons] at hb
        simp only [Entry.height] at hb
        have : max (0 + 1) (Entry.envHeight env) ≤ H + 1 := by omega
        nlinarith
      | cons c stack =>
        obtain ⟨cc, ce⟩ := c
        obtain ⟨B, C, Sp, h₁, h₂⟩ := readback_beta k b cc ce env stack
        rw [h₁] at hn
        obtain ⟨L', rfl, hn'⟩ := hn.of_loStep (LOStep.spine (.beta B C) (by simp) Sp)
        rw [← h₂] at hn'
        obtain ⟨hwf, hsm, hht⟩ := hok (cc, ce) (by simp)
        dsimp only at hwf hsm hht
        simp only [Term.size] at hS ⊢
        obtain ⟨n, hr, hb⟩ := ihN L' nf (by omega) b (.clo cc ce :: env) stack k D (H + S + 1)
          (by
            intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact ⟨hwf, hsm⟩
            · exact henv x hx)
          (fun c hc => by
            obtain ⟨h1, h2, h3⟩ := hok c (by simp [hc])
            exact ⟨h1, h2, by omega⟩)
          (by omega) (by rw [Entry.envHeight_cons]; omega)
          ((by nlinarith [hM])) hn'
        refine ⟨n + 1, Run.beta rfl hr, ?_⟩
        rw [Entry.envHeight_cons] at hb
        have : max ((Entry.clo cc ce).height + 1) (Entry.envHeight env) ≤ H + S + 1 := by omega
        nlinarith
    | var i =>
      have hM₁ : H + S + 1 ≤ M := (by nlinarith [hM])
      cases h : env[i]? with
      | some x =>
        cases x with
        | clo c e =>
          rw [readback_var_clo stack h] at hn
          have hmem := List.mem_of_getElem? h
          have hlt := Entry.height_lt_envHeight hmem
          rw [Entry.height_clo] at hlt
          obtain ⟨hwf, hsm⟩ := henv _ hmem
          obtain ⟨n, hr, hb⟩ := ihm _ (by simp only [Term.size] at hm; omega) c e rfl stack k D H
            (fun x hx => ⟨hwf.clo_env x hx, hsm.env x hx⟩) hok hsm.code (by omega) hM hn
          exact ⟨n + 1, Run.silent (by simp [LO.step, h]) hr, by simp only [Term.size]; omega⟩
        | lvl l =>
          rw [readback_var_lvl stack h] at hn
          obtain ⟨n, hr, hb, henc⟩ := head_run (D := D) ihN hLN hok hM hn
          refine ⟨n + 1, ?_, by omega⟩
          rw [henc]
          exact Run.emit (by simp [LO.step, h]) hr
      | none =>
        rw [readback_var_none stack h] at hn
        obtain ⟨n, hr, hb, henc⟩ := head_run (D := D) ihN hLN hok hM hn
        refine ⟨n + 1, ?_, by omega⟩
        rw [henc]
        exact Run.emit (by simp [LO.step, h]) hr

/-- **Machine correctness with step bound.** If `t` normalizes to `nf` in `L`
leftmost-outermost steps, the machine halts on `t` having emitted `nf.encode` after exactly `L`
β-steps and at most `|t| + (2T + 1)((T + 1)(|t| + 1) + 1)` steps, where `T = L + |nf|`. -/
theorem run_bound {L : Nat} {t nf : Term} (h : NormalizesIn LOStep L t nf) :
    ∃ n, Run L n (State.init t) nf.encode (.cont []) ∧
      n ≤ t.size + (2 * (L + nf.size) + 1) * ((L + nf.size + 1) * (t.size + 1) + 1) := by
  obtain ⟨n, hr, hb⟩ := evalSpec t.size ((L + nf.size + 1) * (t.size + 1)) _ L nf
    (Nat.lt_succ_self _) t [] [] 0 [] 0 (by simp) (by simp) le_rfl (by simp [Entry.envHeight])
    (by omega) (by rwa [readback_init])
  exact ⟨n, hr, by simpa [Entry.envHeight] using hb⟩

theorem size_le_encode_length (t : Term) : t.size ≤ t.encode.length := by
  induction t with
  | var n => simp [Term.size, Term.encode]
  | lam b ih => simp only [Term.size, Term.encode, List.length_cons]; omega
  | app f a ihf iha => simp only [Term.size, Term.encode, List.length_cons, List.length_append]; omega

/-- **Polynomial step bound.** The machine's total step count is at most `4 (X + 1)³`, where
`X = |t.encode| + L + |nf.encode|` is the reduction cost `Metric.reductionCost LOStep`. -/
theorem run_poly {L : Nat} {t nf : Term} (h : NormalizesIn LOStep L t nf) :
    ∃ n, Run L n (State.init t) nf.encode (.cont []) ∧
      n ≤ 4 * (t.encode.length + L + nf.encode.length + 1) ^ 3 := by
  obtain ⟨n, hr, hb⟩ := run_bound h
  refine ⟨n, hr, ?_⟩
  have hS := size_le_encode_length t
  have hN := size_le_encode_length nf
  set X := t.encode.length + L + nf.encode.length
  have h₁ : t.size ≤ X := by omega
  have h₂ : L + nf.size ≤ X := by omega
  calc n ≤ t.size + (2 * (L + nf.size) + 1) * ((L + nf.size + 1) * (t.size + 1) + 1) := hb
    _ ≤ X + (2 * X + 1) * ((X + 1) * (X + 1) + 1) := by gcongr
    _ ≤ 4 * (X + 1) ^ 3 := by nlinarith

/-- **Machine correctness.** If `t` normalizes to `nf` in `L` leftmost-outermost steps, the
machine halts on `t` having emitted `nf.encode` after exactly `L` β-steps. -/
theorem run_of_normalizesIn {L : Nat} {t nf : Term} (h : NormalizesIn LOStep L t nf) :
    ∃ n, Run L n (State.init t) nf.encode (.cont []) :=
  let ⟨n, hr, _⟩ := run_bound h
  ⟨n, hr⟩

end LO
end LambdaEval
