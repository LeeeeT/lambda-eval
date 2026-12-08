# LambdaEval Research & Formalization Log

Central index for the formalization and proof effort in this repository.
All files in `LambdaEval/` (`Defs` + `Proofs`) are kept **100% `sorry`-free**; open conjectures live exclusively in [Conjectures.lean](../Conjectures.lean).

## Documentation Index

| Document | Purpose |
| :--- | :--- |
| [BARRIERS.md](./BARRIERS.md) | Catalog of propositional EAL counterexample/barrier families, exact typings, box depths, and why standard strategies and local interaction-net schedulers fail on `EAL₂+`. |
| [EAL1_PROOF_PLAN.md](./EAL1_PROOF_PLAN.md) | Detailed mathematical proof & Lean formalization architecture for `PolyTimeLambdaEval_EAL1` (box-depth ≤ 1 EAL). |

## Verified Formalization Status

- **Base definitions** ([LambdaEval/Defs/](../LambdaEval/Defs/)):
  - `Syntax.lean`: de Bruijn `Term`, `Term.size`, prefix-free unary `encodeNat` and binary `encode`.
  - `Reduction.lean`: `rename`, `shift`, `substBeta`, full `BetaStep`, `BetaSteps`, `IsNormal`, `NormalizesIn`.
  - `TM.lean`: `BinaryTM := Turing.TM2ComputableAux Bool Bool`, `OutputsIn`.
  - `Fragments.lean`: `Closed`, `StronglyNormalizing`, `IsSNClosed`, `IsSTLCTypable`, `IsEALTypable` (5-rule propositional Curry-style EAL).
  - `Statement.lean`: `PolyTimeLambdaEvalOn`, `PolyTimeLambdaEval`, `PolyTimeLambdaEval_STLC`, `PolyTimeLambdaEval_EAL`.
- **Verified proofs** ([LambdaEval/Proofs/](../LambdaEval/Proofs/)):
  - `StrongNormalization.lean`: Tait reducibility proof of `IsSTLCTypable.toSNClosed` (`sorry`-free).
  - `Hierarchy.lean`: `IsEALTypable ⊆ IsSTLCTypable ⊆ IsSNClosed` and monotonicity of `PolyTimeLambdaEvalOn` (`sorry`-free).
  - `Confluence.lean`: Full Church–Rosser (`BetaSteps.confluence`) and uniqueness of β-normal forms (`normalForm_unique`) via Takahashi parallel reduction (`sorry`-free).
  - `EAL1/Defs.lean`: `HasAffineType` (`EAL₀`), `HasEAL1Type` (`EAL₁`), inclusions `EAL₀ ⊆ EAL₁ ⊆ EAL`, verified `Term.decode`/`decode_encode`, quadratic closed-term encoding length bound, and verified `EAL₁` witnesses (`I`, `K`, `2`, `iterTwo n`).
  - `EAL1/Net.lean`, `EAL1/NetWF.lean`, `EAL1/NetStepWF.lean`: Unlabeled 6-rule interaction net, `termToNet`, needed `findRedex`/`reduceNeeded`, `readback`, `termToNet_wellFormed`, `stepPair_wellFormed` (all 6 rules), `reduceNeeded_wellFormed`, `stepPair_size_le`, and `termToNet_size_le` (`sorry`-free).
  - `EAL1/Diamond.lean`: `NetIso`, `StepSpec`, full 6×6 1-step diamond property (`stepPair_commute`), `FindRedexRel`/`FindRedexDepth`, residual shortening (`residual_shorten`), needed-normal `readback` invariance (`readback_netSteps_of_findRedex_none`), and needed optimality (`reduceNeeded_of_netSteps`) (`sorry`-free).
  - `EAL1/Labeled.lean`: Lévy labeled λ-calculus (`Label := List Letter`, `LTerm`), label-restricted parallel β-reduction (`LParStep`/`LParSteps`), direct commuting diamond & confluence (`LParSteps.confluence`), leftmost-outermost neededness (`headRedexLabel_mem_of_normalizes`), Lévy uniqueness (`WellLabeled.step_full`), needed `@`-`λ` bound (`lfull_needed_count_le`: `B ≤ L`), and LO-prefix size bound (`loSize_le_of_lparSteps`: `loSize ≤ L + |nf|`) (`sorry`-free).
  - `EAL1/EAL1Net.lean`, `EAL1/Compile.lean`, `EAL1/InitState.lean`, `EAL1/SimFanFan.lean`, `EAL1/SimFanLam.lean`, `EAL1/SimFanApp.lean`, `EAL1/SimAppLamBase.lean`, `EAL1/SimAppLam.lean`: polarized/typed net invariants, `termToNet_eal1_state` (ghost `EAL1State` holds initially), and full `EAL1State` preservation under all 4 needed rules (`stepFanFan`, `stepFanLam`, `stepFanApp`, `stepAppLam`) (`sorry`-free).
  - `EAL1/FindRedexBound.lean`, `EAL1/Complexity.lean`: `liveCount`, leftmost-outermost fan-depth sum `LoFanSum` (`Ψ ≤ K * u.loSize`, invariant under `stepFanFan`, strictly drops under `stepFanLam`/`stepFanApp`), walk depth bound `EAL1State.findRedex_exists` (`depth ≤ (2 * K + 1) * u.loSize`), amortized polynomial needed-reduction trace (`eal1_needed_trace`), and end-to-end evaluator theorem (`evalTerm_eal1_poly`) (`sorry`-free).

## Fragment Hierarchy & Attack Status

```
Full LC (SN)  ──▶  STLC  ──▶  EAL (propositional)  ──▶  EAL₂ (depth ≤ 2)  ──▶  EAL₁ (depth ≤ 1)  ──▶  EAL₀ (affine)
```

| Fragment | Status | Notes |
| :--- | :--- | :--- |
| `EAL₀` (pure affine) | Trivial | Every β-step strictly shrinks term size (zero contractions). |
| `EAL₁` (box depth ≤ 1) | **Active target** | Already captures `PSPACE` (`COUNT_n`) and exponentially separates `L_min` from both `L_LO` (`t_n`) and `L_CBV` (`K I COUNT_n`). Provable via pure 6-rule unlabeled interaction net + needed head-spine reduction; see [EAL1_PROOF_PLAN.md](./EAL1_PROOF_PLAN.md). |
| `EAL₂` (box depth ≤ 2) | Open barrier | `Δ_0`-`Δ_1` fan-fan commutations create an adversarial trade-off (`X_C4`/`KILL_n` vs `W_n`) defeating all known local schedulers; see [BARRIERS.md](./BARRIERS.md). |
| `EAL`, `STLC`, `Full LC` | Open | Conjectures stated in [Conjectures.lean](../Conjectures.lean). |

## Environment & Build Notes

- Lean toolchain: `leanprover/lean4:v4.36.0` (Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
- Verify core library (0 `sorry`s): `lake build`.
- Verify open targets: `lake build Conjectures`.
