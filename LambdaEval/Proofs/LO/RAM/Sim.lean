import LambdaEval.Proofs.LO.RAM.Var
import LambdaEval.Proofs.LO.Unfold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simulating Machine Runs in RAM

- `StateLe d s`: every binder depth and level in `s` is at most `d`. Along a run from the initial
  state this holds with `d` = the number of bits emitted so far, since each new level emits `01`.
- `sim_step`: one machine step costs `O(|t| + d + |o|)` RAM steps.
- `loop_sim`: the main loop simulates a whole run to the halting state.
-/

namespace LambdaEval
namespace LO
namespace RAM

open TM Stmt

attribute [local simp] rRUN rMODE rC rE rK rN rHP t0 t1 t2 t3 t4 t5 t6 t7 sArgs sDump

/-! ### Depth bound -/

def ClosLe (d : Nat) (ce : Clos) : Prop := ∀ x ∈ ce.2, Entry.WF (d + 1) x

def DumpLe (d : Nat) (D : List (List Clos × Nat)) : Prop :=
  ∀ f ∈ D, f.2 ≤ d ∧ ∀ ce ∈ f.1, ClosLe d ce

def StateLe (d : Nat) : State → Prop
  | .eval _ env stack k D =>
    k ≤ d ∧ (∀ x ∈ env, Entry.WF (d + 1) x) ∧ (∀ ce ∈ stack, ClosLe d ce) ∧ DumpLe d D
  | .cont D => DumpLe d D

theorem ClosLe.mono {d d' : Nat} {ce : Clos} (h : ClosLe d ce) (hd : d ≤ d') : ClosLe d' ce :=
  fun x hx => (h x hx).mono (by omega)

theorem DumpLe.mono {d d' : Nat} {D : List (List Clos × Nat)} (h : DumpLe d D) (hd : d ≤ d') :
    DumpLe d' D :=
  fun f hf => ⟨by have := (h f hf).1; omega, fun ce hce => ((h f hf).2 ce hce).mono hd⟩

theorem StateLe.mono {d d' : Nat} {s : State} (h : StateLe d s) (hd : d ≤ d') : StateLe d' s := by
  cases s with
  | eval c env stack k D =>
    obtain ⟨hk, he, hs, hD⟩ := h
    exact ⟨by omega, fun x hx => (he x hx).mono (by omega), fun ce hce => (hs ce hce).mono hd,
      hD.mono hd⟩
  | cont D => exact DumpLe.mono h hd

theorem StateLe.step {d : Nat} {s s' : State} {o : List Bool} {b : Bool}
    (hs : LO.step s = some (s', o, b)) (h : StateLe d s) : StateLe (d + o.length) s' := by
  have h' := h.mono (Nat.le_add_right d o.length)
  cases s with
  | eval code env stack k D =>
    obtain ⟨hk, he, hst, hD⟩ := h'
    cases code with
    | app f a =>
      simp only [LO.step, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl, rfl⟩ := hs
      refine ⟨hk, he, ?_, hD⟩
      intro ce hce
      simp only [List.mem_cons] at hce
      rcases hce with rfl | hce
      · exact he
      · exact hst ce hce
    | lam bd =>
      cases stack with
      | nil =>
        simp only [LO.step, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, rfl⟩ := hs
        have hk0 := h.1
        refine ⟨by simp; omega, ?_, by simp, hD⟩
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact .lvl (by simp; omega)
        · exact he x hx
      | cons ce stack =>
        obtain ⟨c, e⟩ := ce
        simp only [LO.step, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, rfl⟩ := hs
        refine ⟨hk, ?_, fun ce hce => hst ce (by simp [hce]), hD⟩
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact .clo (hst (c, e) (by simp))
        · exact he x hx
    | var i =>
      have hfr : DumpLe (d + o.length) ((stack, k) :: D) := by
        intro f hf
        simp only [List.mem_cons] at hf
        rcases hf with rfl | hf
        · exact ⟨hk, hst⟩
        · exact hD f hf
      cases hi : env[i]? with
      | none =>
        simp only [LO.step, hi, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, rfl⟩ := hs
        exact hfr
      | some x =>
        cases x with
        | lvl l =>
          simp only [LO.step, hi, Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨rfl, rfl, rfl⟩ := hs
          exact hfr
        | clo c e =>
          simp only [LO.step, hi, Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨rfl, rfl, rfl⟩ := hs
          have hw := he _ (List.mem_of_getElem? hi)
          cases hw with
          | clo hce => exact ⟨hk, hce, hst, hD⟩
  | cont D =>
    cases D with
    | nil => simp [LO.step] at hs
    | cons f D =>
      obtain ⟨cs, k⟩ := f
      have hD : DumpLe (d + o.length) (((cs, k)) :: D) := h'
      cases cs with
      | nil =>
        simp only [LO.step, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, rfl⟩ := hs
        exact fun f hf => hD f (by simp [hf])
      | cons ce cs =>
        obtain ⟨c, e⟩ := ce
        simp only [LO.step, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, rfl⟩ := hs
        have h0 := hD ((c, e) :: cs, k) (by simp)
        refine ⟨h0.1, h0.2 (c, e) (by simp), by simp, ?_⟩
        intro f hf
        simp only [List.mem_cons] at hf
        rcases hf with rfl | hf
        · exact ⟨h0.1, fun ce hce => h0.2 ce (by simp [hce])⟩
        · exact hD f (by simp [hf])

/-! ### One step -/

theorem sim_step {t : Term} {s s' : State} {o : List Bool} {b : Bool} {d : Nat} {st : St}
    (hr : Rep t s st) (hle : StateLe d s) (hs : LO.step s = some (s', o, b)) :
    ∃ n st', body.Exec n st st' ∧ Rep t s' st' ∧ st'.out = st.out ++ o ∧
      n ≤ 28 * (t.encode.length + d) + 4 * o.length + 60 := by
  cases s with
  | eval code env stack k D =>
    have hlen := hr.2.2.2.1.length_le
    have hk := hle.1
    cases code with
    | app f a =>
      simp only [LO.step, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl, rfl⟩ := hs
      obtain ⟨n, st', h1, h2, h3, h4⟩ := sim_app hr
      exact ⟨n, st', h1, h2, by simp [h3], by omega⟩
    | lam bd =>
      cases stack with
      | nil =>
        simp only [LO.step, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, rfl⟩ := hs
        obtain ⟨n, st', h1, h2, h3, h4⟩ := sim_lam_bind hr
        exact ⟨n, st', h1, h2, h3, by omega⟩
      | cons ce stack =>
        obtain ⟨c, e⟩ := ce
        simp only [LO.step, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, rfl⟩ := hs
        obtain ⟨n, st', h1, h2, h3, h4⟩ := sim_lam_beta hr
        exact ⟨n, st', h1, h2, by simp [h3], by omega⟩
    | var i =>
      simp only [Term.encode, encodeNat_eq, List.length_append, List.length_cons,
        List.length_replicate, List.length_nil] at hlen
      cases hi : env[i]? with
      | none =>
        simp only [LO.step, hi, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, rfl⟩ := hs
        obtain ⟨n, st', h1, h2, h3, h4⟩ := sim_var_free hr hi
        exact ⟨n, st', h1, h2, h3, by simp; omega⟩
      | some x =>
        cases x with
        | lvl l =>
          simp only [LO.step, hi, Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨rfl, rfl, rfl⟩ := hs
          obtain ⟨n, st', h1, h2, h3, h4⟩ := sim_var_lvl hr hi
          have hl := hle.2.1 _ (List.mem_of_getElem? hi)
          cases hl with
          | lvl hl => exact ⟨n, st', h1, h2, h3, by simp; omega⟩
        | clo c e =>
          simp only [LO.step, hi, Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨rfl, rfl, rfl⟩ := hs
          obtain ⟨n, st', h1, h2, h3, h4⟩ := sim_var_clo hr hi
          exact ⟨n, st', h1, h2, by simp [h3], by omega⟩
  | cont D =>
    cases D with
    | nil => simp [LO.step] at hs
    | cons f D =>
      obtain ⟨cs, k⟩ := f
      cases cs with
      | nil =>
        simp only [LO.step, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, rfl⟩ := hs
        obtain ⟨n, st', h1, h2, h3, h4⟩ := sim_cont_pop hr
        exact ⟨n, st', h1, h2, by simp [h3], by omega⟩
      | cons ce cs =>
        obtain ⟨c, e⟩ := ce
        simp only [LO.step, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, rfl⟩ := hs
        obtain ⟨n, st', h1, h2, h3, h4⟩ := sim_cont_next hr
        exact ⟨n, st', h1, h2, by simp [h3], by omega⟩

theorem Rep.run {t : Term} {s : State} {st : St} (h : Rep t s st) : st.reg rRUN = 1 := by
  cases s with
  | eval => exact h.2.1
  | cont => exact h.2.1

/-! ### The main loop -/

theorem loop_sim {t : Term} {β n : Nat} {s s' : State} {o : List Bool} (hrun : Run β n s o s')
    (hfin : s' = .cont []) :
    ∀ d st, Rep t s st → StateLe d s →
      ∃ m st', (Stmt.whilePos rRUN body).Exec m st st' ∧ st'.out = st.out ++ o ∧
        m ≤ (n + 1) * (28 * (t.encode.length + d + o.length) + 62) + 4 * o.length := by
  induction hrun with
  | refl s =>
    subst hfin
    intro d st hr _
    obtain ⟨n₁, st₁, h1, h2, h3, h4⟩ := sim_halt hr
    refine ⟨_, st₁, Stmt.Exec.whilePos_step (by simp [hr.run]) h1 (.whilePos_zero h2),
      by simp [h3], by simp; omega⟩
  | @step s₀ s₁ s₂ out o b β n hs _ ih =>
    intro d st hr hle
    obtain ⟨n₁, st₁, h1, h2, h3, h4⟩ := sim_step hr hle hs
    obtain ⟨m₂, st₂, h5, h6, h7⟩ := ih hfin (d + out.length) st₁ h2 (hle.step hs)
    refine ⟨_, st₂, Stmt.Exec.whilePos_step (by simp [hr.run]) h1 h5, by simp [h6, h3], ?_⟩
    have e1 : (n + 1 + 1) * (28 * (t.encode.length + d + (out ++ o).length) + 62) =
        (n + 1) * (28 * (t.encode.length + d + out.length + o.length) + 62) +
          (28 * (t.encode.length + d + out.length + o.length) + 62) := by
      simp only [List.length_append]; ring
    rw [e1]
    rw [show t.encode.length + (d + out.length) + o.length =
      t.encode.length + d + out.length + o.length by omega] at h7
    simp only [List.length_append]
    omega

end RAM
end LO
end LambdaEval
