import LambdaEval.Proofs.LO.Machine

/-!
# Unfolding Machine States

How `readback` (the term a machine state stands for) changes under each machine step:
administrative steps keep it, the β-step contracts its leftmost-outermost redex, and going
under a binder strips a `lam`.
-/

namespace LambdaEval
namespace LO

open Term

theorem Entry.toTerms_eq_map (k : Nat) (e : List Entry) :
    Entry.toTerms k e = e.map (Entry.toTerm k) := by
  induction e with
  | nil => rfl
  | cons x xs ih => simp [Entry.toTerms, ih]

theorem Entry.toTerm_clo (k : Nat) (c : Term) (e : List Entry) :
    (Entry.clo c e).toTerm k = c.inst (envSub k (e.map (Entry.toTerm k))) := by
  rw [Entry.toTerm, Entry.toTerms_eq_map]

theorem Entry.WF.mono {k k' : Nat} {x : Entry} (h : Entry.WF k x) (hk : k ≤ k') :
    Entry.WF k' x := by
  induction h with
  | lvl hl => exact .lvl (by omega)
  | clo _ ih => exact .clo ih

theorem envSub_cons_zero (k : Nat) (t : Term) (ts : List Term) : envSub k (t :: ts) 0 = t := rfl

theorem envSub_cons_succ (k : Nat) (t : Term) (ts : List Term) (n : Nat) :
    envSub k (t :: ts) (n + 1) = envSub k ts n := by
  simp only [envSub, List.getElem?_cons_succ, List.length_cons, freeIdx]
  split <;> first | rfl | (congr 1; omega)

theorem envSub_succ {k : Nat} {e : List Entry}
    (ih : ∀ x ∈ e, x.toTerm (k + 1) = (x.toTerm k).shift 1 0) (n : Nat) :
    envSub (k + 1) (e.map (Entry.toTerm (k + 1))) n =
      (envSub k (e.map (Entry.toTerm k)) n).shift 1 0 := by
  simp only [envSub, List.getElem?_map, List.length_map]
  cases h : e[n]? with
  | none => simp only [Option.map_none, shift_var, freeIdx]; congr 1
  | some x => exact ih x (List.mem_of_getElem? h)

/-- Unfolding one binder deeper shifts the unfolding. -/
theorem Entry.toTerm_succ {k : Nat} {x : Entry} (h : Entry.WF k x) :
    x.toTerm (k + 1) = (x.toTerm k).shift 1 0 := by
  induction h with
  | lvl hl =>
    simp only [Entry.toTerm, lvlIdx, shift_var]
    congr 1
    omega
  | @clo c e _ ih =>
    rw [Entry.toTerm_clo, Entry.toTerm_clo, shift, rename_inst]
    apply inst_ext
    intro n
    exact envSub_succ ih n

/-- Unfolding an abstraction with an empty stack: go under the binder at level `k`. -/
theorem Entry.toTerm_lam {k : Nat} {b : Term} {e : List Entry} (h : ∀ x ∈ e, Entry.WF k x) :
    (Entry.clo (.lam b) e).toTerm k = .lam ((Entry.clo b (.lvl k :: e)).toTerm (k + 1)) := by
  rw [Entry.toTerm_clo, Entry.toTerm_clo]
  simp only [inst, List.map_cons]
  congr 1
  apply inst_ext
  intro n
  cases n with
  | zero => simp [envSub_cons_zero, liftSub, Entry.toTerm, lvlIdx]
  | succ m =>
    rw [envSub_cons_succ, liftSub]
    exact (envSub_succ (fun x hx => Entry.toTerm_succ (h x hx)) m).symm

/-- Unfolding a closure whose environment was just extended by a β-step. -/
theorem Entry.toTerm_beta (k : Nat) (b : Term) (x : Entry) (e : List Entry) :
    (Entry.clo b (x :: e)).toTerm k =
      (b.inst (liftSub (envSub k (e.map (Entry.toTerm k))))).substBeta 0 (x.toTerm k) := by
  rw [Entry.toTerm_clo, substBeta_eq_inst, inst_inst]
  apply inst_ext
  intro n
  cases n with
  | zero => simp [List.map_cons, envSub_cons_zero, liftSub, inst, substSub]
  | succ m =>
    rw [List.map_cons, envSub_cons_succ, liftSub, shift_inst_substSub]

/-! ### `readback` under each step -/

theorem readback_app (k : Nat) (f a : Term) (env : List Entry) (stack : List Clos) :
    readback k (.app f a) env stack = readback k f env ((a, env) :: stack) := by
  simp [readback, spine, Entry.toTerm_clo, inst]

theorem readback_var_clo {k i : Nat} {env e : List Entry} {c : Term} (stack : List Clos)
    (h : env[i]? = some (.clo c e)) :
    readback k (.var i) env stack = readback k c e stack := by
  simp only [readback, Entry.toTerm_clo k (.var i), inst, envSub, List.getElem?_map, h,
    Option.map_some]

theorem readback_var_lvl {k i l : Nat} {env : List Entry} (stack : List Clos)
    (h : env[i]? = some (.lvl l)) :
    readback k (.var i) env stack =
      spine (.var (lvlIdx k l)) (stack.map fun c => (Entry.clo c.1 c.2).toTerm k) := by
  simp only [readback, Entry.toTerm_clo, inst, envSub, List.getElem?_map, h, Option.map_some]
  rfl

theorem readback_var_none {k i : Nat} {env : List Entry} (stack : List Clos)
    (h : env[i]? = none) :
    readback k (.var i) env stack =
      spine (.var (freeIdx k env.length i)) (stack.map fun c => (Entry.clo c.1 c.2).toTerm k) := by
  simp only [readback, Entry.toTerm_clo, inst, envSub, List.getElem?_map, h, Option.map_none,
    List.length_map]

theorem readback_init (t : Term) : readback 0 t [] [] = t := by
  simp only [readback, spine, List.map_nil, Entry.toTerm_clo]
  exact (inst_ext (fun n => by simp [envSub, freeIdx]) t).trans (inst_var t)

theorem readback_lam {k : Nat} {b : Term} {env : List Entry} (h : ∀ x ∈ env, Entry.WF k x) :
    readback k (.lam b) env [] = .lam (readback (k + 1) b (.lvl k :: env) []) := by
  simp only [readback, spine, List.map_nil]
  exact Entry.toTerm_lam h

/-- The β-step: the readback is `spine ((λ B) C) S` before and `spine (B[C]) S` after. -/
theorem readback_beta (k : Nat) (b c : Term) (e env : List Entry) (stack : List Clos) :
    ∃ B C S, readback k (.lam b) env ((c, e) :: stack) = spine (.app (.lam B) C) S ∧
      readback k b (.clo c e :: env) stack = spine (B.substBeta 0 C) S := by
  refine ⟨b.inst (liftSub (envSub k (env.map (Entry.toTerm k)))), (Entry.clo c e).toTerm k,
    stack.map fun c => (Entry.clo c.1 c.2).toTerm k, ?_, ?_⟩
  · simp only [readback, List.map_cons, spine, Entry.toTerm_clo k (.lam b), inst]
  · simp only [readback]
    rw [Entry.toTerm_beta]

end LO
end LambdaEval
