# Proof Plan: `PolyTimeLambdaEval_EAL1`

Target theorem:
$$\text{PolyTimeLambdaEval\_EAL1} \;:\equiv\; \text{PolyTimeLambdaEvalOn}\;\text{IsEAL1Typable}$$
i.e., there exist a Mathlib `FinTM2` machine `M : BinaryTM` and a polynomial `p : Polynomial ℕ` such that for every closed `EAL₁`-typable λ-term `t` normalizing to `nf` in `L` full β-steps, `M` evaluates `t.encode` to `nf.encode` within `p.eval (t.size + L + nf.size)` steps.

---

## 1. Definition of `EAL₀` (Affine) and `EAL₁` (Box-Depth ≤ 1)

We add to `LambdaEval/Defs/Fragments.lean` (or a dedicated `LambdaEval/Proofs/EAL1/Defs.lean` — keeping trusted `Defs/` untouched unless explicitly promoted; let's keep `Defs/` untouched and define `HasAffineType`, `HasEAL1Type`, `IsEAL1Typable` in `LambdaEval/Proofs/EAL1/Defs.lean` so core `Defs/` stays minimal and immutable!):

1. **`SimpleType.toEAL : SimpleType → EALType`** (bang-free embedding).
2. **`HasAffineType : List SimpleType → Term → SimpleType → Prop`** (`EAL₀`):
   - `var`, `lam`, `app` (disjoint contexts `Γ₁ ++ Γ₂`), `struct` with `ρ` **injective** on `[0, Γ.length)` (weakening + exchange, **zero contraction**).
3. **`HasEAL1Type : List EALType → Term → EALType → Prop`** (`EAL₁`):
   - `var`, `lam`, `app` (disjoint contexts),
   - `prom`: from `HasAffineType Γ t B` to `HasEAL1Type (Γ.map (fun A => .bang A.toEAL)) t (.bang B.toEAL)`,
   - `struct`: weakening, exchange, and contraction restricted to `!A`.
4. **`IsEAL1Typable (t : Term) : Prop := ∃ A, HasEAL1Type [] t A`**.
5. **Hierarchy lemma:** `HasEAL1Type.toEAL : HasEAL1Type Γ t A → HasEALType Γ t A`, hence `IsEAL1Typable t → IsEALTypable t`.

---

## 2. Core Mathematical Proof Architecture (4 Independent Layers)

To keep the formalization modular, checkable, and scalable, we split the proof into **four clean layers**, each 100% `sorry`-free before moving to the next:

### Layer A — `EAL₁` Typing & Structural Properties (`Proofs/EAL1/Defs.lean`)
- Define `HasAffineType`, `HasEAL1Type`, `IsEAL1Typable`.
- Prove `HasAffineType.toEAL`, `HasEAL1Type.toEAL`, `IsEAL1Typable.toEAL` (and hence `IsEAL1Typable.toSNClosed`).
- Prove basic syntactic facts needed by the evaluator:
  - `Term.encode` injectivity + decoding (`decode (encode t) = some (t, [])`) and quadratic length bound `(encode t).length ≤ 2 * t.size * t.size + 3 * t.size` for closed `t`.
- Verify key witness terms (`I`, `K`, `2`, `t_n`) are `IsEAL1Typable` (sanity check!).

### Layer B — Unlabeled Interaction Net & Operational Semantics (`Proofs/EAL1/Net.lean`)
- **Why no type inference is needed:** In `HasEAL1Type`, every contraction occurs at box depth `0` (`Δ_0`), and every `prom` box is pure affine (`HasAffineType`, zero `Δ`s). Thus every fan has level `0` — the translation `termToNet : Term → Net` takes ONLY the untyped closed term `t` and uses a single unlabeled fan constructor `Δ`!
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
We must prove **two** core theorems for `HasEAL1Type [] t A` and `NormalizesIn L t nf`:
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
  theorem eal1_pos : PolyTimeLambdaEvalOn IsEAL1Typable
  ```

---

## 3. Milestone Checklist

- [x] **M1:** Define `HasAffineType`, `HasEAL1Type`, `IsEAL1Typable`, prove `IsEAL1Typable → IsEALTypable` and `Term.encode` round-trip/size bounds (`LambdaEval/Proofs/EAL1/Defs.lean` — builds cleanly, 0 `sorry`s; verified witnesses `I`, `K`, `2`, `t_n`).
- [x] **M2:** **Mathematical verification checkpoint & live stress test:**
  - Verified that even Shared HNF Call-by-Need fails on `EAL₁` (counterexample: `(2_1 (... (2_n F))) (λk. k c) I` with pure affine `F = λx. λk. k (x I)`), confirming unlabeled interaction nets are genuinely needed for `EAL₁`.
  - Discovered that **Rule 8 (dead-port GC on `Δ`) is NOT needed for `EAL₁`**! Pure 6-rule orthogonal unlabeled interaction nets (`@`-`λ`, `Δ`-`Δ`, `Δ`-`λ`, `Δ`-`@`, `ε`-`*`, `ε`-`ε`) have exact `readback` invariance on all 5 non-beta rules, exact 1-step diamond property, and needed head-spine reduction runs in `O(|t| · (|t| + L + |nf|))`.
  - Live-tested `Net.lean` on 23 torture tests: `2^20 I` (100 steps), `K I (2^15 I)` (2 steps), `A_3` (12 steps → Church `8`), `U_1'` (15 steps), `(2^12 F) (λk. k I) I` (161 steps), `pairChain 15 K^15` (540 steps) — all 23 exact!
  - Finalized complete end-to-end proof blueprint:
    1. `Proofs/Confluence.lean`: Church–Rosser for `BetaStep` via Takahashi parallel reduction.
    2. `Proofs/EAL1/Net.lean` + `NetWF.lean`: concrete 6-rule net, `termToNet`, `findRedex`, `readback`, `WellFormed`, size bounds (`termToNet_size_le`, `stepPair_size_le`).
    3. `Proofs/EAL1/Diamond.lean`: 1-step diamond property up to node isomorphism → `needed_steps_le_any`.
    4. `Proofs/EAL1/TypedNet.lean`: `EAL₁` depth-0/depth-1 + fan-color distinctness invariant (`maxStack ≤ |t|`), `ReadbackIn` invariance for non-β rules, parallel-β simulation for `@`-`λ`.
    5. `Proofs/EAL1/Complexity.lean`: simulate any `BetaSteps L t nf` in `O(|t| · (|t| + L + |nf|))` net steps → by Diamond, `reduceNeeded` takes `≤ O(|t| · (|t| + L + |nf|))` steps and `readback` returns `nf`.
    6. `Proofs/TM/` + `Proofs/EAL1/Main.lean`: reusable `MemoryMachine → FinTM2` polytime compiler and final `eal1_pos : PolyTimeLambdaEvalOn IsEAL1Typable`.
- [x] **M3a:** Formalize unlabeled 6-rule interaction net, `termToNet`, `findRedex`, `readback`, and size bounds (`Net.lean`, `NetWF.lean` — builds cleanly, 0 `sorry`s).
- [x] **M3b:** Prove `Confluence.lean` (Church–Rosser for `BetaStep`), `WellFormed` preservation in `NetStepWF.lean`, and full 6×6 1-step diamond + needed optimality (`stepPair_commute`, `residual_shorten`, `reduceNeeded_of_netSteps`) in `Diamond.lean` — all build cleanly, 0 `sorry`s!
- [ ] **M4:** Prove `Labeled.lean` (**done**, 0 `sorry`s: `LParSteps.confluence`, `WellLabeled.step_full`, `lfull_needed_count_le`, `loSize_le_of_lparSteps`), `TypedNet.lean` (ghost `EAL1State` defined and established on `termToNet` in `InitState.lean` (**done**); preservation under `Δ-Δ` annihilation `EAL1State.stepFanFan` with concatenated wire labels `FF.wlabFF` in `SimFanFan.lean` (**done**, 0 `sorry`s); preservation under `Δ-λ` commutation `EAL1State.stepFanLam` in `SimFanLam.lean` (**done**, 0 `sorry`s: new labels `FL.wlabFL` append `wlab f.prin` to the wires that entered `f`'s auxiliary ports, binder stacks are mapped by `FL.mapCB` (`(l, (c,b)::cs) ↦ (l_b, cs)`), forward simulation of `LReadbackIn` plus reverse simulation of `RBSub`/`FanWalk` through the state correspondence `FL.Rel`; the new pops at the variable-sharing fan are controlled by the strong `d1_exact` (`cb.lookup l = some cs`) and the box-confinement invariant `d1_conf`); still open: `Δ-@`, `@-λ`; polarity/depth/color/wire-labels + `LReadback` + `Ψ` drop `-1` on `Δ-λ`/`Δ-@` + `LFullStep` on `@-λ` + `FindRedexDepth` bound), and `Complexity.lean` (`evalTerm_eal1_poly`).
- [ ] **M5:** Build reusable `MemoryMachine → FinTM2` polynomial-time compiler (`Proofs/TM/`).
- [ ] **M6:** Compile `EAL₁` evaluator to `BinaryTM` and prove `eal1_pos : PolyTimeLambdaEvalOn IsEAL1Typable` (`Proofs/EAL1/Main.lean`), 100% `sorry`-free!
