# LambdaEval Research & Formalization Log

Central index for the formalization and proof effort in this repository.
All files in `LambdaEval/` (`Defs` + `Proofs`) are kept **100% `sorry`-free**. The project's goal — every conjecture to prove or refute — is stated in one place: [Conjectures.lean](../LambdaEval/Defs/Conjectures.lean).

## Documentation Index

| Document | Purpose |
| :--- | :--- |
| [BARRIERS.md](./BARRIERS.md) | Catalog of propositional EAL counterexample/barrier families, exact typings, box depths, and why standard strategies and local interaction-net schedulers fail on `EAL₂+`. |
| [EAL1_PROOF_PLAN.md](./EAL1_PROOF_PLAN.md) | Detailed mathematical proof & Lean formalization architecture for `LambdaEval_BetaPolyEAL1` (box-depth ≤ 1 EAL). |

## Verified Formalization Status

- **Base definitions** ([LambdaEval/Defs/](../LambdaEval/Defs/)):
  - `Syntax.lean`: de Bruijn `Term`, `Term.size`, prefix-free unary `encodeNat` and binary `encode`.
  - `Reduction.lean`: `rename`, `shift`, `substBeta`, full `BetaStep`, leftmost-outermost `LOStep`, `IsNormal`, and, for any step relation `R`, `StepsIn R` and `NormalizesIn R`.
  - `TM.lean`: `BinaryTM := Turing.TM2ComputableAux Bool Bool`, `OutputsIn`.
  - `Fragments.lean`: `Closed`, `StronglyNormalizing`, `IsSNClosed`, `IsSTLCTypable`, `HasEALType d` / `IsEALTypable d` (5-rule propositional Curry-style EAL with box depth at most `d : ℕ∞`; `⊤` is full EAL, `1` is `EAL₁`).
  - `Bounds.lean`: `Bound := Term → Term → ℕ → Prop` (a set of requirements `(t, nf, n)`; `⊔` adds, `⊓` narrows), `LambdaEvalWithin b` (one machine outputs `nf` from `t` within `n` steps whenever `b t nf n`), `Bound.fragment S`, `Metric := Term → Term → ℕ → Prop` (measures of `(t, nf)`), `Metric.reductionCost R` (input encoding length + `R`-steps to `nf` + output encoding length, one measure per reduction), `Bound.poly m p` (`p x` for each measure `x`).
  - `Conjectures.lean`: nothing but the conjectures: `LambdaEval_BetaPolySNClosed`, `LambdaEval_BetaPolySTLC`, `LambdaEval_BetaPolyEAL`, `LambdaEval_BetaPolyEAL1` (`∃ p, LambdaEvalWithin (Bound.fragment S ⊓ Bound.poly (Metric.reductionCost BetaStep) p)`), and `LambdaEval_LOPoly` (`∃ p, LambdaEvalWithin (Bound.poly (Metric.reductionCost LOStep) p)`, proved as `lo_pos` in `Proofs/LO/Main.lean`).
- **Verified proofs** ([LambdaEval/Proofs/](../LambdaEval/Proofs/)):
  - `StrongNormalization.lean`: Tait reducibility proof of `IsSTLCTypable.toSNClosed` (`sorry`-free).
  - `Hierarchy.lean`: `IsEALTypable d ⊆ IsSTLCTypable ⊆ IsSNClosed`, depth monotonicity `HasEALType.mono`, monotonicity of `LambdaEvalWithin` and `Bound.fragment_mono` (`sorry`-free).
  - `CostModel.lean`: `Metric.reductionCost_mono` and `Bound.poly_mono`; both `LambdaEval_BetaPolySNClosed` and `LambdaEval_LOPoly` imply LO-costed evaluation on `IsSNClosed` (`sorry`-free).
  - `Confluence.lean`: Full Church–Rosser (`StepsIn.confluence`) and uniqueness of β-normal forms (`normalForm_unique`) via Takahashi parallel reduction (`sorry`-free).
  - `LO/Subst.lean`: parallel substitution `Term.inst` with composition laws; `substBeta` and `rename` as instances (`sorry`-free).
  - `LO/Machine.lean`: strong call-by-name closure machine for leftmost-outermost reduction (`LO.step`, environments of shared closures and binder levels, streams `nf.encode`), runs `LO.Run β n`, and unfolding `Entry.toTerm` / `readback` (`sorry`-free).
  - `LO/Unfold.lean`: `readback` under each machine step: kept by administrative steps, contracted by the β-step, stripped of a `lam` when going under a binder (`sorry`-free).
  - `LO/Facts.lean`: `LOStep.deterministic`, `NormalizesIn.of_loStep`, `NormalizesIn.lam_inv`, and LO normalization of variable-headed spines argument by argument (`NormalizesIn.spine_var`) (`sorry`-free).
  - `LO/Correct.lean`: machine correctness with step bound: if `NormalizesIn LOStep L t nf`, the machine halts on `t` having emitted exactly `nf.encode` after exactly `L` β-steps and at most `|t| + (2T+1)((T+1)(|t|+1)+1)` steps, `T = L + |nf|` (`LO.run_bound`, via a closure-height potential), hence at most `4 (|t.encode| + L + |nf.encode| + 1)³` steps (`LO.run_poly`) (`sorry`-free).
  - `TM/FlatRAM.lean`: `FlatRAM` instruction set (unary registers, `Nat` memory, stacks, input/output bit streams), bounded runs `RunIn prog W n` with work bound `W`, and structured programs `Stmt` compiled with jump relocation (`Stmt.compile`, `Stmt.Runs`) (`sorry`-free).
  - `TM/CompileTM2.lean`: compiler `toBinaryTM : List (Instr R S) → BinaryTM` (registers in unary, memory as a zipper of unary cells) and `Stmt.toBinaryTM_outputsIn`: a run of `n` steps with work bound `W` becomes `OutputsIn` within `n (16W + 12) + |inp| + |out| + (R + S + 1)(W + 1) + 4` steps (`sorry`-free).
  - `TM/Exec.lean`: big-step semantics `Stmt.Exec` for structured `FlatRAM` programs (sequencing, `ifZero`, loops with counted and measure-based rules) and `Stmt.Exec.toRuns`: any `n`-step run from the initial state fits in work bound `n(n+1)+n` (`sorry`-free).
  - `LO/RAM/*.lean`: the machine as a `FlatRAM` program (`RAM.program`: input bits in memory, environments as linked 4-cell records, argument stack and dump on two stacks, output streamed). `Rep` relates machine states to RAM states, and each machine step is one loop iteration costing `O(|t| + d + |o|)`, where `d` bounds binder depths by the output emitted so far (`RAM.sim_step`, `RAM.loop_sim`). Whole program: `RAM.program_exec`: if `NormalizesIn LOStep L t nf`, `program` on `t.encode` outputs exactly `nf.encode` within `500 (|t.encode| + L + |nf.encode| + 1)⁴` steps (`sorry`-free).
  - `LO/Main.lean`: `lo_pos : LambdaEval_LOPoly`, compiling `RAM.program` with `toBinaryTM`; the time is at most `200 · 500³ · (|t.encode| + L + |nf.encode| + 1)¹²` (`sorry`-free; axioms `propext`, `Classical.choice`, `Quot.sound`).
  - `EAL1/Defs.lean`: the sub-fragment the `EAL₁` development handles: pure affine typing (`HasAffineType`, `IsAffineTypable`) and box depth ≤ 1 with affine boxes (`HasAffineBoxType`, `IsAffineBoxTypable`); inclusions `affine ⊆ IsEALTypable 0` and `affine boxes ⊆ IsEALTypable 1`, verified `Term.decode`/`decode_encode`, quadratic closed-term encoding length bound, and verified affine-box witnesses (`I`, `K`, `2`, `iterTwo n`).
  - `EAL1/Net.lean`, `EAL1/NetWF.lean`, `EAL1/NetStepWF.lean`: Unlabeled 6-rule interaction net, `termToNet`, needed `findRedex`/`reduceNeeded`, `readback`, `termToNet_wellFormed`, `stepPair_wellFormed` (all 6 rules), `reduceNeeded_wellFormed`, `stepPair_size_le`, and `termToNet_size_le` (`sorry`-free).
  - `EAL1/Diamond.lean`: `NetIso`, `StepSpec`, full 6×6 1-step diamond property (`stepPair_commute`), `FindRedexRel`/`FindRedexDepth`, residual shortening (`residual_shorten`), needed-normal `readback` invariance (`readback_netSteps_of_findRedex_none`), and needed optimality (`reduceNeeded_of_netSteps`) (`sorry`-free).
  - `EAL1/Labeled.lean`: Lévy labeled λ-calculus (`Label := List Letter`, `LTerm`), label-restricted parallel β-reduction (`LParStep`/`LParSteps`), direct commuting diamond & confluence (`LParSteps.confluence`), leftmost-outermost neededness (`headRedexLabel_mem_of_normalizes`), Lévy uniqueness (`WellLabeled.step_full`), needed `@`-`λ` bound (`lfull_needed_count_le`: `B ≤ L`), and LO-prefix size bound (`loSize_le_of_lparSteps`: `loSize ≤ L + |nf|`) (`sorry`-free).
  - `EAL1/EAL1Net.lean`, `EAL1/Compile.lean`, `EAL1/InitState.lean`, `EAL1/SimFanFan.lean`, `EAL1/SimFanLam.lean`, `EAL1/SimFanApp.lean`, `EAL1/SimAppLamBase.lean`, `EAL1/SimAppLam.lean`: polarized/typed net invariants, `termToNet_eal1_state` (ghost `EAL1State` holds initially), and full `EAL1State` preservation under all 4 needed rules (`stepFanFan`, `stepFanLam`, `stepFanApp`, `stepAppLam`) (`sorry`-free).
  - `EAL1/FindRedexBound.lean`, `EAL1/Complexity.lean`: `liveCount`, leftmost-outermost fan-depth sum `LoFanSum` (`Ψ ≤ K * u.loSize`, invariant under `stepFanFan`, strictly drops under `stepFanLam`/`stepFanApp`), walk depth bound `EAL1State.findRedex_exists` (`depth ≤ (2 * K + 1) * u.loSize`), amortized polynomial needed-reduction trace (`eal1_needed_trace`), and end-to-end evaluator theorem (`evalTerm_eal1_poly`) (`sorry`-free).

## Fragment Hierarchy & Attack Status

```
Full LC (SN)  ──▶  STLC  ──▶  EAL (propositional)  ──▶  EAL₂ (depth ≤ 2)  ──▶  EAL₁ (depth ≤ 1)  ──▶  EAL₁ with affine boxes  ──▶  pure affine
```

| Fragment | Status | Notes |
| :--- | :--- | :--- |
| Pure affine | Trivial | Every β-step strictly shrinks term size (zero contractions). |
| `EAL₁` (box depth ≤ 1) | **Active target** | Already captures `PSPACE` (`COUNT_n`) and exponentially separates `L_min` from both `L_LO` (`t_n`) and `L_CBV` (`K I COUNT_n`). The development in `Proofs/EAL1/` (pure 6-rule unlabeled interaction net + needed head-spine reduction) covers only `IsAffineBoxTypable`: boxes with no contraction and no `!` inside. `IsEALTypable 1` also allows contraction of `!`-typed variables inside boxes; an executable prototype shows the net approach extended with coloured fans is correct but exponential there (`B7_n` in [BARRIERS.md](./BARRIERS.md)). See [EAL1_PROOF_PLAN.md](./EAL1_PROOF_PLAN.md). |
| `EAL₂` (box depth ≤ 2) | Open barrier | `Δ_0`-`Δ_1` fan-fan commutations create an adversarial trade-off (`X_C4`/`KILL_n` vs `W_n`) defeating all known local schedulers; see [BARRIERS.md](./BARRIERS.md). |
| `EAL`, `STLC`, `Full LC` | Open | Conjectures stated in [Conjectures.lean](../LambdaEval/Defs/Conjectures.lean). |
| `LO` (all terms, LO cost) | **Proved** (`lo_pos`) | Follows Accattoli–Dal Lago, but because the bound charges `|nf|`, a plain strong closure machine suffices (no useful sharing). Machine correctness with a cubic step bound (`LO.run_poly`), a verified `FlatRAM` implementation in quartic time (`LO.RAM.program_exec`), and compilation to `BinaryTM` (`Stmt.toBinaryTM_outputsIn`) give a degree-12 polynomial bound. |

## Environment & Build Notes

- Lean toolchain: `leanprover/lean4:v4.36.0` (Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
- Verify core library (0 `sorry`s): `lake build`.
