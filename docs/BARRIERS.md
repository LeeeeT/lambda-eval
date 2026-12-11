# Propositional EAL Barrier & Counterexample Families

This document records the concrete propositional-EAL term families discovered while attacking `LambdaEval_BetaPolyEAL`, along with their exact typings, box depths, `|t| + L_min + |nf|` bounds, and which evaluation strategies they refute.

## Building Blocks

- **Identity:** `I = λx. x : A ⊸ A` (pure affine, depth 0).
- **Projections / Booleans:**
  - `K = True = λx. λy. x : A ⊸ B ⊸ A` (pure affine, depth 0).
  - `K' = False = λx. λy. y : A ⊸ B ⊸ B` (pure affine, depth 0).
  - `K_3 = λa. λb. λc. a : U ⊸ U ⊸ V ⊸ U` (pure affine, depth 0).
  - `G = λa. λb. λc. λy. a (b y) : (A ⊸ A) ⊸ (A ⊸ A) ⊸ V ⊸ (A ⊸ A)` (pure affine, depth 0; keeps `a` and `b`, erases `c`).
- **Church numeral `2`:** `2 = λf. λx. f (f x)` has two EAL typings (both box depth 1):
  - Typing A: `!(A ⊸ A) ⊸ !(A ⊸ A)` (put `lam x` inside `prom`, then contract `f`).
  - Typing B: `!(A ⊸ A) ⊸ !A ⊸ !A` (put `prom` around `f (f x)`, then contract `f`, then `lam x, lam f`).
- **Boxed application & composition (depth `k`):**
  - `App_k = λu. λv. u v : !^k(A ⊸ B) ⊸ !^k A ⊸ !^k B` (`prom` applied `k` times).
  - `Comp_k = λu. λv. λx. u (v x) : !^k(A ⊸ A) ⊸ !^k(A ⊸ A) ⊸ !^k(A ⊸ A)`.
- **Iterated `2` (exponential `2^n`, box depth 1):**
  - `A_n = λy. 2 (2 (… (2 (λx. y x))…)) : !(A ⊸ A) ⊸ !(A ⊸ A)` (`n` copies of `2` at depth 0, `λx. y x` at depth 1). Size `O(n)`, normal form is Church numeral `2^n` (size `Ω(2^n)`).
- **Pure affine `n`-bit binary counter & `PSPACE` simulator (box depth 0 / 1):**
  - `Succ_n : Tuple_n ⊸ Tuple_n` (curried bit-by-bit carry propagation; every variable occurs at most once — **zero fans**, pure affine, size `O(n)`). Similarly, any `n`-space TM 1-step transition `Step_n : Config_n ⊸ Config_n` is pure affine of size `O(n)`.
  - `COUNT_n = App_1 (A_n Succ_n) (0, …, 0)` has **box depth 1** (`EAL₁`), size `O(n)`, and takes `Ω(2^n)` β-steps (and `Ω(2^n)` interaction-net steps). Thus `EAL₁` already simulates all of `PSPACE`.

---

## Barrier Families

| Family | Definition | Min Depth | `|t|` | `L_min` | `|nf|` | Strategies Refuted (`Ω(2^n)` or worse) |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| **`t_n`** | `2 (2 (… (2 I)…))` (`n` copies of `2`) | `EAL₁` | `O(n)` | `3n` | `2` | Leftmost-outermost (LO), Accattoli–Dal Lago LO useful sharing, weak & strong call-by-need (WHNF), top-down stratified EAL, unmemoized IAM |
| **`K I COUNT_n`** | `K I COUNT_n` | `EAL₁` | `O(n)` | `2` | `2` | Innermost, Call-by-Value (CBV), bottom-up stratified EAL |
| **`T_n`** | `(λk. 2^n (λx. k x COUNT_n)) K` | `EAL₂` | `O(n)` | `3n + 3` | `2` | Fixed dovetailing of LO + CBV (needs LO first, then innermost) |
| **`U`** | `(λf. f K (f K)) (λx. x I COUNT_n)` | `EAL₂` | `O(n)` | `O(1)` | `2` | Full-NF call-by-need, global non-spine P1+P2 interaction nets |
| **`2 A_n I`** | `2 A_n I` (via Typing B of `2`) | `EAL₂` | `O(n)` | `6n + 6` | `2` | HNF call-by-need (HNF of `A_n` has size `2^n`), symbolic-proxy KAM stopping at head proxies |
| **`F_k I`** | `App_{k-1} (… App_1 (2 2) 2 …) I` | `EAL_k` | `O(k)` | `Θ(2 ↑↑ (k-1))` | `2` | Top-down stratified EAL (`2 ↑↑ k` vs `2 ↑↑ (k-1)`) |
| **`M_n`** | `2 (2 (… (2 X)…))` with `X = λx. λf. f (x K) (x K) : !T ⊸ !T` | `EAL₂` | `O(n)` | `10n` | `O(1)` | Outermost / lowest-level-first Lamping interaction net (`Δ_0` duplicates `Δ_1` `2^n` times before `K` erases `Δ_1`), symbolic-proxy KAM unwrapping head proxies |
| **`N_n`** | `2 (2 (… (2 Y)…))` with `Y = λz. λf. λy. z I (f (f y)) : T ⊸ T` | `EAL₂` (**pure ELL, zero weakening!**) | `O(n)` | `6n` | `O(1)` | Same as `M_n`, showing the `Δ_0`-`Δ_1` blowup happens even with **zero weakening (`ε`)** |
| **`KILL_n` / `X_C4`** | `(2^n X_C4) Z G` with `X_C4 = λx. λf. f (x D_1) (x D_1) (x D_3)`, `D_1 = COUNT_{log n} K_3`, `D_3 = COUNT_n K_3` | `EAL₂` | `O(n)` | `O(n · poly)` | `2` | Together with `W_n`, defeats **every local interaction-net scheduler**: 3-priority, FIFO round-robin, parallel rounds, min-generation, and weighted fair scheduling (both dropping and conserving weight) |
| **`W_n`** | `(2_a 2_b) (λy. λk. k (y K) COUNT_n) (λk. k I COUNT_n) K` | `EAL₂` | `O(n)` | `O(1)` | `2` | Any scheduler that waits for P1+P2 (`Δ`-`λ`/`@`) to finish before firing P3 (`Δ_0`-`Δ_1`) |
| **`B7_n`** | `λc. (λh. h (λk. k c c) K) (2^n F)` with `F = λp. λk. p (λa. λb. k a a)` | `EAL₁` (standard depth 1: `a : !o` is contracted *inside* the box; not affine-box) | `O(n)` | `≤ 6n + 8` (innermost; `F ∘ F` normalizes back to `F`) | `2` | Needed (head-spine) Lamping nets with coloured fans (annihilate iff same origin) + Rule 8 GC: β-steps stay `6n + 8`, but `2^n − 1` `Δ_0`-`Δ_1` commutations and `Θ(2^n)` net size. Firing β-redexes first changes nothing. |

---

## Key Structural Lessons

1. **Why `eal_neg` is also hard (BKKS Neededness Barrier):**
   By Barendregt–Kennaway–Klop–Sleep (1987) and Lévy's Optimality Theorem, every leftmost-outermost redex is *needed*, and the number of needed Lévy families satisfies `F(t) ≤ L_min(t)` for all λ-terms. Pure λ-calculus is sequential (no Parallel OR), so `L_min` cannot hide an exponential non-deterministic search (like SAT). The entire complexity question for `eal_pos` vs `eal_neg` is strictly about controlling **duplication / sharing overhead** (`Δ_d`-`Δ_e` fan-fan commutations).
2. **Exact phase transition between `EAL₁` and `EAL₂`:**
   - With **affine boxes** (`IsAffineBoxTypable`: box depth ≤ 1, every `prom` box pure affine), every contraction lives at depth 0 (`Δ_0`) and boxes contain zero `Δ`s. There are **zero `Δ_d`-`Δ_e` (`d ≠ e`) commutations**, and unlabeled Lamping nets + needed reduction are provably polynomial in `|t| + L_min + |nf|` (`Proofs/EAL1/`).
   - **Standard box depth ≤ 1** (`IsEALTypable 1`) additionally allows contraction of `!`-typed variables inside boxes, i.e. `Δ_1` fans. These are *inert*: a `!`-typed value inside a depth-1 box is never a λ (that would need a depth-2 box), so `Δ_1` never meets `λ`/`@`, and two `Δ_1` never meet principal-to-principal (polarity). Prototype findings (2026-12, executable, not formalized):
     - Unlabeled fans are **wrong** here (`λg. 2 (λx. g x x)` reads back to nothing): a box-copying `Δ_0` annihilates with a `Δ_1` it must commute with.
     - **Coloured fans** (each fan created by `termToNet` gets a unique colour, copies inherit it; annihilate iff same colour, otherwise commute) need no type inference. They gave the correct normal form on all fixed families and ~18k random standard-depth-1 terms, and on every affine-box test no two different colours ever met (so they coincide with the unlabeled net there).
     - **Rule 8 GC is required**: with erased inert values (`B3_n = λg. 2^n (λx. (λz. x) (g x x))`, `B4`: chains of `(λxᵢ. …) (g xᵢ₋₁ xᵢ₋₁)` inside a box) the eraser gets stuck at an `@` result port, and the garbage `Δ_1` fans are then copied `2^{n+1}` times. With Rule 8 (`ε` on `@` result, `ε` on `Δ` aux) both families become linear.
     - **`B7_n` is still exponential** with coloured fans + Rule 8 + needed reduction (table above): β-optimal, but the `Δ_1` fans of `F` are copied once per instance of `F` in the unshared reduction (`Δ_1` fans never annihilate, so nothing collapses them), while `L_min = O(n)` by normalizing `2 F`, `2 (2 F)`, … bottom-up.
     - **Freezing does not help.** Never firing different-colour fan pairs (leaving `Δ_0`-`Δ_1` pairs in place) keeps reduction correct and linear on every family (`B7_10`: 159 interactions, maximum size 80) and needs no Rule 8. But it moves the cost into readback: resolving which binder the shared atom belongs to walks a path of length `5·2^n` on `B7_n` (`|nf| = 2`). The exponential is bookkeeping overhead of optimal sharing, as in Asperti–Mairson and Asperti–Coppola–Martini. Their bounds are against the number of Lévy families (parallel β-steps), whereas here the overhead is exponential even against sequential β-steps (`L_inn = 6n + 8`), so `B7_n` is not covered by those results.
     - A quick "normalize the λ body before a fan copies it" policy did not change `B7_n` either (maximum size 2054 at `n = 10`).
   - So the `Δ_0`-`Δ_1` blowup already appears at **standard depth 1**, with inert `Δ_1`. A polynomial evaluator for `IsEALTypable 1` needs a different design, e.g. box-aware evaluation that normalizes a box content at level 1 (cheap: level 1 is affine apart from inert sharing) before the box is duplicated; that requires knowing the boxes, i.e. depth-1 box inference from the untyped term.
   - In **`EAL₂`** (box depth ≤ 2), `Δ_0`-`Δ_1` commutations can multiply `Δ_1` fans exponentially without creating any `@`-`λ` steps, creating the adversarial `X_C4` vs `W_n` trade-off against every local scheduler.
