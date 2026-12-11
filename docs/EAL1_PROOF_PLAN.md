# Proof Plan: `LambdaEval_BetaPolyEAL1`

Target theorem:
$$\text{LambdaEval\_BetaPolyEAL1} \;:\equiv\; \exists p,\; \text{LambdaEvalWithin}\;(\text{Bound.fragment}\;(\text{IsEALTypable}\;1) \sqcap \text{Bound.poly}\;(\text{Metric.reductionCost}\;\text{BetaStep})\;p)$$
i.e., there exist a Mathlib `FinTM2` machine `M : BinaryTM` and a polynomial `p : Polynomial ℕ` such that for every closed `EAL₁`-typable λ-term `t` normalizing to `nf` in `L` full β-steps, `M` evaluates `t.encode` to `nf.encode` within `p.eval (t.size + L + nf.size)` steps.

> **Fragment gap.** `IsEALTypable 1` (standard box depth ≤ 1, defined in `Defs/Fragments.lean`) allows contraction of `!`-typed variables inside boxes. The plan and the development below were written for the stricter `IsAffineBoxTypable` (every box wraps a pure affine derivation), defined in `Proofs/EAL1/Defs.lean` and included in `IsEALTypable 1` by `IsAffineBoxTypable.toEAL`. Closing `LambdaEval_BetaPolyEAL1` additionally requires handling contraction inside boxes.
>
> **M1 result for standard depth 1 (executable prototype, 2026-12):** coloured fans (annihilate iff same origin, otherwise commute) plus Rule 8 GC are *correct* on all tests, but needed reduction is **exponential** on `B7_n` (`2^n − 1` `Δ_0`-`Δ_1` commutations with `L_min = O(n)`, `|nf| = 2`); see [BARRIERS.md](./BARRIERS.md). The interaction-net route below does not extend to `IsEALTypable 1` as is. Freezing different-colour fan pairs instead of commuting them makes reduction linear on `B7_n` but readback exponential, so no polynomial evaluator for standard depth 1 is known.

---

## 1. Definition of `EAL₀` (Affine) and `EAL₁` (Box-Depth ≤ 1)

We add to `LambdaEval/Defs/Fragments.lean` (or a dedicated `LambdaEval/Proofs/EAL1/Defs.lean` — keeping trusted `Defs/` untouched unless explicitly promoted; let's keep `Defs/` untouched and define `HasAffineType`, `HasAffineBoxType`, `IsAffineBoxTypable` in `LambdaEval/Proofs/EAL1/Defs.lean` so core `Defs/` stays minimal and immutable!):

1. **`SimpleType.toEAL : SimpleType → EALType`** (bang-free embedding).
2. **`HasAffineType : List SimpleType → Term → SimpleType → Prop`** (`EAL₀`):
   - `var`, `lam`, `app` (disjoint contexts `Γ₁ ++ Γ₂`), `struct` with `ρ` **injective** on `[0, Γ.length)` (weakening + exchange, **zero contraction**).
3. **`HasAffineBoxType : List EALType → Term → EALType → Prop`** (`EAL₁`):
   - `var`, `lam`, `app` (disjoint contexts),
   - `prom`: from `HasAffineType Γ t B` to `HasAffineBoxType (Γ.map (fun A => .bang A.toEAL)) t (.bang B.toEAL)`,
   - `struct`: weakening, exchange, and contraction restricted to `!A`.
4. **`IsAffineBoxTypable (t : Term) : Prop := ∃ A, HasAffineBoxType [] t A`**.
5. **Hierarchy lemma:** `HasAffineBoxType.toEAL : HasAffineBoxType Γ t A → HasEALType 1 Γ t A`, hence `IsAffineBoxTypable t → IsEALTypable 1 t`.

---

## 2. Core Mathematical Proof Architecture (4 Independent Layers)

To keep the formalization modular, checkable, and scalable, we split the proof into **four clean layers**, each 100% `sorry`-free before moving to the next:

### Layer A — `EAL₁` Typing & Structural Properties (`Proofs/EAL1/Defs.lean`)
- Define `HasAffineType`, `HasAffineBoxType`, `IsAffineBoxTypable`.
- Prove `HasAffineType.toEAL`, `HasAffineBoxType.toEAL`, `IsAffineBoxTypable.toEAL` (and hence `IsAffineBoxTypable.toSNClosed`).
- Prove basic syntactic facts needed by the evaluator:
  - `Term.encode` injectivity + decoding (`decode (encode t) = some (t, [])`) and quadratic length bound `(encode t).length ≤ 2 * t.size * t.size + 3 * t.size` for closed `t`.
- Verify key witness terms (`I`, `K`, `2`, `t_n`) are `IsAffineBoxTypable` (sanity check!).

### Layer B — Unlabeled Interaction Net & Operational Semantics (`Proofs/EAL1/Net.lean`)
- **Why no type inference is needed:** In `HasAffineBoxType`, every contraction occurs at box depth `0` (`Δ_0`), and every `prom` box is pure affine (`HasAffineType`, zero `Δ`s). Thus every fan has level `0` — the translation `termToNet : Term → Net` takes ONLY the untyped closed term `t` and uses a single unlabeled fan constructor `Δ`!
- **Graph representation (concrete, TM-friendly):**
  - Finite list/array of nodes (`lam`, `app`, `fan`, `era`, `root`, `dead`) indexed by `NodeId := Nat`, with explicit port pointers `(NodeId × Port)` (bijective symmetric edge wiring).
  - Direct translation `termToNet (t : Term) : Net` in `O(|t|)` nodes.
- **Rewrite rules:**
  1. `@` — `λ` (β-annihilation): wire arg↔var, body↔result, delete `@`, `λ`.
  2. `Δ` — `Δ` (fan annihilation): wire aux1↔aux1, aux2↔aux2, delete both `Δ`s.
  3. `Δ` — `λ` (fan-lam commutation): allocate 2 `λ`, 2 `Δ`, rewire.
  4. `Δ` — `@` (fan-app commutation): allocate 2 `@`, 2 `Δ`, rewire.
  5. `ε` — `λ` / `ε` — `@` / `ε` — `Δ` (erasure): attach `ε` to aux ports.
  6. `ε` — `ε` (eraser annihilation): delete both `ε`s.
  7. **Rule 8 (dead-port GC):**
     - `ε` on `aux1` (resp. `aux2`) of `Δ`: delete `Δ` and `ε`, wire `principal` ↔ `aux2` (resp. `aux1`).
     - `ε` on `result` (aux1) of `@`: delete `@` and `ε`, attach `ε` to `fn` (principal) and `arg` (aux2).
- **Deterministic Needed (Head-Spine) Strategy + Readback:**
  - Walk from `root` (and recursively into `λ`-bodies and neutral-head arguments, leftmost-outermost) to find the next **needed** active pair (prioritizing shrinking/Rule 8 along the way).
  - Once no needed active pair remains, `readback : Net → Term` extracts the normal form `nf` by walking from `root` with a fan-branch stack (takes `O(|nf| · |Net|)` steps).

### Layer C — Soundness & Polynomial Step Bound on `EAL₁` (`Proofs/EAL1/Correctness.lean` & `Proofs/EAL1/Complexity.lean`)
*Critical mathematical check before writing Lean:*
We must prove **two** core theorems for `HasAffineBoxType [] t A` and `NormalizesIn BetaStep L t nf`:
1. **Soundness (`evalNet_sound`):**
   - **Typed Net Invariant (`WellTypedEAL1Net`):** Every wire carries an `EALType` (or `SimpleType` at depth 1) with polarity (`+`/`-`) and box-depth `∈ {0, 1}`, such that:
     - All `Δ` nodes have depth `0` and bang type `!B.toEAL`.
     - Depth-1 subgraphs (boxes) contain ZERO `Δ` nodes and are pure affine!
     - **Wait — IMPORTANT DETAIL TO VERIFY BEFORE LEAN:** Check the exact simulation relation between `Net` (with unlabeled `Δ`) and `Term` (`BetaStep`)! Specifically, how does `readback` behave under each of the 7+1 net rules?
       - Under `@`-`λ`: `readback` does `≥ 0` parallel β-steps (1 β-step per unshared copy of that redex, 0 if garbage).
       - Under `Δ`-`Δ`, `Δ`-`λ`, `Δ`-`@`, `ε`-`*`, Rule 8: **`readback` is INVARIANT (equal λ-term!)**!
       - **WAIT A SECOND!!** Checking that `readback` is invariant under `Δ`-`Δ` requires proving that whenever two `Δ`s meet principal-to-principal in a `WellTypedEAL1Net`, their fan-branch stacks ALWAYS match (i.e. no cross-annihilation!). We MUST prove this cleanly using the depth-0/depth-1 invariant (box-border pairing / path-semantics / Geometry of Interaction token invariant)!
2. **Polynomial Complexity Bound (`evalNet_steps_le`):**
   - **Beta bound:** `#(@-λ) ≤ L` (via `S_needed(Net(t)) ≤ S_needed(Net(t')) + 1` for every `BetaStep t t'`, and `S_needed(Net(nf)) = 0`).
   - **Duplication bound:** Every `Δ`-`λ` and `Δ`-`@` fires on a demanded depth-1 box (pure affine, size `≤ |t|`, zero `Δ`s), charged either to a `@`-`λ` (`≤ L`) or to a surviving node of `nf` (`≤ |nf|`). Hence total `Δ`-`λ` + `Δ`-`@` steps `≤ poly(|t|, L, |nf|)`.
   - **Shrinking/GC bound:** Every shrinking/Rule-8 step strictly decreases a linear potential in node count, hence total steps `≤ poly(|t|, L, |nf|)`.
   - **Readback bound:** Each node of `nf` traverses a path of length `≤ |Net|` in the final net, hence total readback work `≤ O(|nf| · |Net|) ≤ poly(|t| + L + |nf|)`.

### Layer D — Polynomial-Time Compilation to Mathlib `FinTM2` (`Proofs/TM/` + `Proofs/EAL1/Main.lean`)
- Build a clean, reusable **Poly-Time Simple Machine → `FinTM2`** compiler in `LambdaEval/Proofs/TM/`:
  - Define a tiny deterministic word/register/tape machine (`SimpleMachine` or `ListMachine` operating on a small finite number of stacks/registers of `Nat`s or `List Bool`s — even closer to `TM2`!).
  - **Key engineering insight:** Mathlib's `FinTM2` ALREADY has **multiple stacks** (`K` finite, `Γ k` finite)! We don't even need to simulate random-access memory with arithmetic if we compile a clean **bounded-loop / subroutine multi-stack DSL** directly to `FinTM2` (or simulate a tiny `MemoryMachine` whose memory is a `List (List Bool)` stored on a stack, with linear-time `lookup`/`update`!).
  - Proving `MemoryMachine → FinTM2` ONCE gives us a reusable bridge: any concrete `MemoryMachine` running in `T` steps with total memory size `≤ S` compiles to a `BinaryTM` halting in `O(T · S)` `FinTM2` steps!
- Implement `decodeTerm`, `termToNet`, `reduceNet`, `readback`, `encodeTerm` on `MemoryMachine`, prove exact functional equivalence to the Layer B/C Lean functions + polynomial step/space bounds, and compose with `MemoryMachine → FinTM2` to obtain:
  ```lean
  theorem eal1_pos : LambdaEval_BetaPolyEAL1
  ```

---

## 3. Milestone Checklist

- [x] **M1:** Define `HasAffineType`, `HasAffineBoxType`, `IsAffineBoxTypable`, prove `IsAffineBoxTypable → IsEALTypable 1` and `Term.encode` round-trip/size bounds (`LambdaEval/Proofs/EAL1/Defs.lean` — builds cleanly, 0 `sorry`s; verified witnesses `I`, `K`, `2`, `t_n`).
- [x] **M2:** **Mathematical verification checkpoint & live stress test:**
  - Verified that even Shared HNF Call-by-Need fails on `EAL₁` (counterexample: `(2_1 (... (2_n F))) (λk. k c) I` with pure affine `F = λx. λk. k (x I)`), confirming unlabeled interaction nets are genuinely needed for `EAL₁`.
  - Discovered that **Rule 8 (dead-port GC on `Δ`) is NOT needed for `EAL₁`**! Pure 6-rule orthogonal unlabeled interaction nets (`@`-`λ`, `Δ`-`Δ`, `Δ`-`λ`, `Δ`-`@`, `ε`-`*`, `ε`-`ε`) have exact `readback` invariance on all 5 non-beta rules, exact 1-step diamond property, and needed head-spine reduction runs in `O(|t| · (|t| + L + |nf|))`.
  - Live-tested `Net.lean` on 23 torture tests: `2^20 I` (100 steps), `K I (2^15 I)` (2 steps), `A_3` (12 steps → Church `8`), `U_1'` (15 steps), `(2^12 F) (λk. k I) I` (161 steps), `pairChain 15 K^15` (540 steps) — all 23 exact!
  - Finalized complete end-to-end proof blueprint:
    1. `Proofs/Confluence.lean`: Church–Rosser for `BetaStep` via Takahashi parallel reduction.
    2. `Proofs/EAL1/Net.lean` + `NetWF.lean`: concrete 6-rule net, `termToNet`, `findRedex`, `readback`, `WellFormed`, size bounds (`termToNet_size_le`, `stepPair_size_le`).
    3. `Proofs/EAL1/Diamond.lean`: 1-step diamond property up to node isomorphism → `needed_steps_le_any`.
    4. `Proofs/EAL1/TypedNet.lean`: `EAL₁` depth-0/depth-1 + fan-color distinctness invariant (`maxStack ≤ |t|`), `ReadbackIn` invariance for non-β rules, parallel-β simulation for `@`-`λ`.
    5. `Proofs/EAL1/Complexity.lean`: simulate any `StepsIn BetaStep L t nf` in `O(|t| · (|t| + L + |nf|))` net steps → by Diamond, `reduceNeeded` takes `≤ O(|t| · (|t| + L + |nf|))` steps and `readback` returns `nf`.
    6. `Proofs/TM/` + `Proofs/EAL1/Main.lean`: reusable `MemoryMachine → FinTM2` polytime compiler and final `eal1_pos : LambdaEval_BetaPolyEAL1`.
- [x] **M3a:** Formalize unlabeled 6-rule interaction net, `termToNet`, `findRedex`, `readback`, and size bounds (`Net.lean`, `NetWF.lean` — builds cleanly, 0 `sorry`s).
- [x] **M3b:** Prove `Confluence.lean` (Church–Rosser for `BetaStep`), `WellFormed` preservation in `NetStepWF.lean`, and full 6×6 1-step diamond + needed optimality (`stepPair_commute`, `residual_shorten`, `reduceNeeded_of_netSteps`) in `Diamond.lean` — all build cleanly, 0 `sorry`s!
- [x] **M4:** Complete `EAL₁` soundness & polynomial needed-reduction complexity (**100% done, 0 `sorry`s, 0 axioms**):
  - `Labeled.lean`: `LParSteps.confluence`, `WellLabeled.step_full`, `lfull_needed_count_le` (`B ≤ L`), `loSize_le_of_lparSteps` (`loSize ≤ L + |nf|`).
  - `EAL1Net.lean`, `Compile.lean`, `InitState.lean`: `PolNet`, `EAL1Typed`, `LReadbackIn`, `EAL1State`, `termToNet_eal1_state`.
  - `SimFanFan.lean`, `SimFanLam.lean`, `SimFanApp.lean`, `SimAppLamBase.lean`, `SimAppLam.lean`: full `EAL1State` preservation for all 4 needed rules (`stepFanFan`, `stepFanLam`, `stepFanApp`, `stepAppLam`).
  - `FindRedexBound.lean`: `liveCount`, `LoFanHead`/`LoFanSum` (`Ψ ≤ K * u.loSize`, `Ψ' = Ψ` on `Δ-Δ`, `Ψ' < Ψ` on `Δ-λ`/`Δ-@`), and `EAL1State.findRedex_exists` (`depth ≤ (2 * K + 1) * u.loSize`).
  - `Complexity.lean`: `NeededTrace`, amortized potential `stepPot`, `eal1_needed_trace` (steps `≤ L + 2(L+1)KM + K`, max net size `≤ K + 4(L+1)KM`, walk depth `≤ (2K+1)M`, readback fuel `(2K+1)|nf|`), and `evalTerm_eal1_poly`.
- [ ] **M5:** Build reusable `MemoryMachine → FinTM2` polynomial-time compiler (`Proofs/TM/`).
- [ ] **M6:** Compile `EAL₁` evaluator to `BinaryTM` and prove `eal1_pos : LambdaEval_BetaPolyEAL1` (`Proofs/EAL1/Main.lean`), 100% `sorry`-free!
