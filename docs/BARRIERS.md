# Propositional EAL Barrier & Counterexample Families

This document records the concrete propositional-EAL term families discovered while attacking `eal_pos` (`PolyTimeLambdaEval_EAL`), along with their exact typings, box depths, `|t| + L_min + |nf|` bounds, and which evaluation strategies they refute.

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

---

## Key Structural Lessons

1. **Why `eal_neg` is also hard (BKKS Neededness Barrier):**
   By Barendregt–Kennaway–Klop–Sleep (1987) and Lévy's Optimality Theorem, every leftmost-outermost redex is *needed*, and the number of needed Lévy families satisfies `F(t) ≤ L_min(t)` for all λ-terms. Pure λ-calculus is sequential (no Parallel OR), so `L_min` cannot hide an exponential non-deterministic search (like SAT). The entire complexity question for `eal_pos` vs `eal_neg` is strictly about controlling **duplication / sharing overhead** (`Δ_d`-`Δ_e` fan-fan commutations).
2. **Exact phase transition between `EAL₁` and `EAL₂`:**
   - In **`EAL₁`** (box depth ≤ 1), every contraction lives at depth 0 (`Δ_0`) and every `prom` box is pure affine (zero `Δ`s). There are **zero `Δ_d`-`Δ_e` (`d ≠ e`) commutations**. Unlabeled Lamping nets + needed reduction + Rule 8 GC appear provably polynomial in `|t| + L_min + |nf|`.
   - In **`EAL₂`** (box depth ≤ 2), `Δ_0`-`Δ_1` commutations can multiply `Δ_1` fans exponentially without creating any `@`-`λ` steps, creating the adversarial `X_C4` vs `W_n` trade-off against every local scheduler.
