# Standard Depth 1: Theory for a Selector-Based Evaluator

Working notes towards `LambdaEval_BetaPolyEAL1` for standard box depth 1 (`IsEALTypable 1`). The candidate evaluator is the calculus implemented in [`sic.py`](https://gist.github.com/LeeeeT/0bda79f6fb912100d866823be2d946bf) ("k-SIC + demand-driven SEL/INJ"). Nothing here is proved yet: the document fixes the calculus, states the lemmas a proof needs, and records the evidence for and against each one.

## 1. Why a new evaluator

The affine-box development (`Proofs/EAL1/`) uses Lamping's abstract algorithm with a needed strategy. At standard depth 1 it fails on `B7_n` (see [BARRIERS.md](./BARRIERS.md)):

- Commuting fans of different origin: `2^n − 1` commutations, net size `Θ(2^n)`.
- Never commuting them ("freezing"): linear reduction, but readback walks `5·2^n` steps.
- Freezing plus Rule 8 garbage collection: still `5·2^n` readback steps on `B7_n`.

`sic.py` is correct and linear on every depth-1 family tried, including `B7_n` up to `n = 40` and alternating-erasure variants up to `n = 64`, and on random depth-1 terms. Its final net *is* the normal form: readback visits exactly `|nf|` nodes.

## 2. The core calculus

Agents are polarized. A wire joins a positive port (a producer) to a negative port (a consumer). An active pair is a negative agent meeting a positive one.

| Positive (producers) | Negative (consumers) |
| :--- | :--- |
| `Lam(x, b)` abstraction | `App(a, r)` application with argument `a`, result `r` |
| `Sup_l(p, q)` labelled superposition | `Dup_l(d₀, d₁)` labelled duplication |
| `Usp(p, q)` unlabelled superposition | `Udp(d₀, d₁)` unlabelled duplication |
| `Inj_σ(v)` injector | `Sel_σ(o)` selector |
| `Nil`, atoms | `Era` |

Here `σ` is a finite map from labels to words over `{0, 1}`, stored run-length encoded. Translation of a λ-term: a variable used `k ≥ 2` times gets a tree of `Udp`s; an unused variable gets `Era`.

Rules (grouped; `l ≠ k`):

1. **β:** `App(a, r) ⋈ Lam(x, b)`: `x := a`, `r := b`.
2. **Copying:** `Dup_l ⋈ Lam(x, b)` gives two λs with binders `x₀, x₁`, `x := Sup_l(x₀, x₁)`, bodies from `Dup_l(b)`. `App ⋈ Sup_l` gives `Sup_l` of two applications whose argument is `Dup_l(a)`. The unlabelled versions (`Udp ⋈ Lam`, `App ⋈ Usp`) first draw a **fresh** label.
3. **Annihilation:** `Dup_l ⋈ Sup_l`.
4. **Commutation:** `Dup_l ⋈ Sup_k`, `Udp ⋈ Sup_k`, `Dup_l ⋈ Usp`, `Udp ⋈ Usp`. Copies of an unlabelled agent stay unlabelled.
5. **Erasure:** `Era ⋈ X`, `X ⋈ Nil`.
6. **Unlabelled vanishing:** an `Udp` or `Usp` with one erased side becomes a wire.
7. **Selector creation:** `Era` on output `i` of `Dup_l` turns it into `Sel_{l ↦ keep}` on its input (keep = the other side). Dually, `Nil` in branch `i` of `Sup_l` gives `Inj_{l ↦ keep}`.
8. **Selector propagation:** `Sel_σ ⋈ Sup_l` with `l ∈ dom σ` pops `σ(l)`, keeps one branch and erases the other. `Sel_σ ⋈ Lam(x, b)` gives `Lam(x', Sel_σ b)` with `x := Inj_σ(x')`. `Sel_σ` distributes over a neutral application. `App ⋈ Inj_σ(v)` gives `Inj_σ(App(v, Sel_σ a))`. `Dup_l ⋈ Inj_σ` with `l ∈ dom σ` selects.
9. **Selector algebra:** `Sel ⋈ Sel` and `Inj ⋈ Inj` compose maps (concatenate per label); `Sel ⋈ Inj` cancels the common prefix, and a mismatch yields `Nil`.

**Strategy.** β (1), erasure (5–6) and selector rules fire as soon as their pair forms. Copying (2) and commutation (4) fire only when the agent is **demanded**: its output lies on a path the readback will need. Demand starts at the root and is pushed under λ by "escaping" (the bound variable of an escaped λ is treated as a neutral atom).

## 3. Semantics and correctness (lemmas to prove)

The natural semantics is a readback with a context `ctx : label → stack of {0, 1}`: a `Dup_l` crossed from an output pushes its side, a `Sup_l` pops and follows that branch, a `Sel_σ` pushes `σ`, an `Inj_σ` pops `σ` (mismatch means the path was erased). This is the readback in `sic.py`.

- **(C1) Invariance.** Each rule preserves the readback, as a λ-term up to β. For rules 1–5 this is the standard path argument for labelled sharing graphs. For rules 6–9 it reduces to identities of the `ctx` action (`Sel_σ` then `Inj_σ` is the identity on paths that agree with `σ`).
- **(C2) Label discipline.** A `Dup_l` meets a `Sup_l` only if they are partners (copies of the same duplication event). This is where typing enters: labelled SIC is known to be unsound for general untyped terms (for example when a duplication copies a term containing a duplication with the same label). It needs an invariant tying labels to depth-1 EAL derivations, with labels drawn lazily per duplication event.
- **(C3) Completeness.** When no demanded pair remains, the net reachable from the root is the normal form with no sharing agents on it. Evidence: readback cost equals `|nf|` on every test.

## 4. Complexity (lemmas to prove)

Write `D` for the number of demanded interactions (copying and commutation) and `N` for the number of agents ever created.

- **(P1) Eager part is linear in size.** Every β, erasure, vanishing and annihilation step deletes agents and creates at most a constant number, so their count is `O(|t| + N)`. Note that β-steps are *not* bounded by `L_min`: on `H'_n` there are `2n + 8` β-steps against `L_LO = 7`, presumably because the linear redexes inside the discarded part fire before it is discarded. They stay `O(|t|)` there.
- **(P2) Creation is paid by demand.** `N ≤ |t| + c · (D + S)`, where `S` counts selector propagation steps that create agents (rule 8 through `Lam` and applications).
- **(P3) Demanded copying is bounded by needed work.** `D_copy ≤ poly(|t| + L_min + |nf|)`. Each demanded copy is caused by a needed duplication; the intended argument relates it to needed Lévy families, as `LoFanSum` does in the affine-box proof.
- **(P4) Demanded commutations are rare at depth 1.** Conjecture: inert duplications (of `!`-typed variables inside boxes, whose values are atoms) are rarely demanded through a copied binder, so the `Udp ⋈ Sup_k` pair created by copying a λ whose variable is contracted mostly stays frozen until an erasure dissolves it (rule 6). On `B7_n` this is exactly what happens; on `Ffus_n` `n` such pairs are demanded.
- **(P5) Selector work.** `S ≤ poly(N)`, and each run-length map has size `O(#labels)`.
- **(P6) Bookkeeping.** Demand, escape and neutrality marking is `O(1)` amortized per agent.

Together: total work `= O(|t| + N + S)` and `N, S ≤ poly(|t| + L_min + |nf|)`.

## 5. Evidence

Interaction classes for growing `n`, prenormalization off (counts from an instrumented copy of `sic.py`):

| Family | `n` | `|t|` | β | copy/annihilate/erase | selector/injector | demanded commutations |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `B7_n` | 8 / 16 / 32 | 90 / 154 / 282 | 56 / 104 / 200 | 98 / 194 / 386 | 8 / 16 / 32 | 0 |
| `Ffus_n` (`F = λb.λt.λf. b t t`) | 8 / 16 / 32 | 72 / 136 / 264 | 40 / 80 / 160 | 88 / 176 / 352 | 15 / 31 / 63 | 8 / 16 / 32 |
| `B4_n` | 8 / 16 / 32 | 179 / 355 / 707 | 40 / 80 / 160 | 80 / 160 / 320 | 0 | 0 |
| `H'_n` | 8 / 16 / 32 | 93 / 157 / 285 | 24 / 40 / 72 | 23 / 39 / 71 | 1 | 0 |
| `M2cex_n` | 8 / 16 / 32 | 81 / 145 / 273 | 45 / 85 / 165 | 64 / 128 / 256 | 0 | 0 |

- Random depth-1 terms (600, generator fuel 9): demanded commutations occur in 5; the worst has 9 against 11 β-steps.
- Wire forwarding and parking steps, which `sic.py` does not count as interactions, are about 6–8 per counted interaction and also linear.

Ablations (same suite):

| Mechanism switched off | Effect on `B7_n` and the other families |
| :--- | :--- |
| Prenormalization of shared bodies | None. |
| `Sel ⋈ Sel` / `Inj ⋈ Inj` composition | None on `B7_n`, `Ffus_n`, `t_n`, `M2cex_n` (`n` ≤ 12); not run on the rest. |
| Demand gate on commutation (commute eagerly) | `B7_n` becomes quadratic (`Udp ⋈ Sup` 3 / 10 / 36 / 78 at `n` = 2 / 4 / 8 / 12), not exponential. |

The remaining mechanisms were ablated on a separate, much smaller calculus: §5a below.

## 5a. Minimal calculus: two-level selector nets (SL₂)

A Lamping net with two fan levels and unary selectors reproduces the `sic.py` results. It needs no polarity, no label maps, no prenormalization and no demand marking beyond the head-spine walk. The Python prototype (`selnet.py`, about 400 lines) is not in the repository.

**Agents.** These are `λ`, `@`, `ε`, the fans `Δ⁰` (unlabelled) and `Δ¹` (labelled), and the selectors `S₀` and `S₁`. A selector `Sᵢ` is a `Δ¹` whose branch `1 − i` is dead: one principal port and one kept port. Translation is as in the affine-box net: a variable used `k ≥ 2` times gets a tree of `k − 1` `Δ⁰`s, and an unused one gets an `ε`.

**Interaction rules** (on principal pairs):

| Pair | Result |
| :--- | :--- |
| `@ ⋈ λ` | β |
| `Δᶜ ⋈ λ`, `Δᶜ ⋈ @` | copy; the fans left on the copied agent's ports are `Δ¹`, whatever `c` was |
| `Δ¹ ⋈ Δ¹` | annihilate |
| `Δ⁰ ⋈ Δᶜ` | commute; each copy keeps its own level |
| `ε ⋈ X` | erase |
| `Sᵢ ⋈ λ`, `Sᵢ ⋈ @` | unary copy, with an `Sᵢ` on each auxiliary port |
| `Sᵢ ⋈ Δ¹` | keep branch `i`, erase branch `1 − i` |
| `Sᵢ ⋈ Δ⁰` | commute (one `Δ⁰`, two `Sᵢ`) |
| `Sᵢ ⋈ Sⱼ` | `i = j`: join the kept ports; `i ≠ j`: erase both |

**Garbage rules** (an `ε` on an auxiliary port):

- on `Δ⁰`: the fan becomes a wire;
- on `Δ¹`: the fan becomes a selector for the other branch;
- on a selector: the `ε` moves to its principal port;
- on the result port of `@`: `ε` on both the function and the argument.

**Strategy.** `ε` and selector pairs and the garbage rules fire eagerly. Every other pair fires only when the head-spine walk from the root (with fan branch stacks, as in `findRedex`) reaches it.

So SL₂ is the 6-rule affine-box net plus exactly two things:

1. Fans that never copy a `λ`/`@` stay at level 0 and commute with copiers. At depth 1 these are the contractions of `!`-typed variables inside boxes (atoms), whose values are never `λ`/`@`.
2. A dead branch of a copier turns it into a selector.

**Results.** Correct on every family and on 618 random depth-1 terms (generator fuel 6–12): at most `0.89·(|t| + L + |nf|)` interactions, and readback visits exactly `|nf|` nodes. At `n` = 8 / 16 / 32:

| Family | interactions | β | copies | commutations |
| :--- | ---: | ---: | ---: | ---: |
| `B7_n` | 162 / 314 / 618 | 56 / 104 / 200 | 56 / 112 / 224 | 0 |
| `Ffus_n` | 136 / 272 / 544 | 40 / 80 / 160 | 40 / 80 / 160 | 8 / 16 / 32 |
| `B4_n` | 120 / 240 / 480 | 40 / 80 / 160 | 8 / 16 / 32 | 0 |

The prenormalization adversaries `Adv`, `Adv2` and `Adv3` (`n` ≤ 16) are linear too.

**Ablations** (each one with everything else kept):

| Variant | Effect |
| :--- | :--- |
| No GC on `Δ¹` (`ε` stays on the auxiliary port) | Correct, but `B7_n`, `Baa_n` and `Ffus_n` take `2^n − 1` commutations. |
| `Δ¹` with a dead branch becomes a wire (Rule 8) instead of a selector | `Ffus_n` reads back wrongly ("empty stack"). |
| A single static level (every fan is `Δ¹` from the start) | `B2` fails: atom fans annihilate with copiers. |
| Static per-contraction colours (commute unless same origin) | Correct, but `Ffus_n` is exponential (`selComm` 247 / 1013 / 4083 at `n` = 8 / 10 / 12). |
| Fresh label per copy event (as in `sic.py`) instead of one shared `Δ¹` | Same counts. Not needed. |
| `Sᵢ ⋈ Δ⁰` eager instead of walk-driven | Same counts. |

The random suite does not separate any of these variants; only the barrier families do.

## 5b. Why selectors matter: stack depth

The affine-box bound rests on one quantity: `K`, the length of the fan branch stack along any readback or walk path. Every potential is `K × loSize`, and `loSize ≤ L + |nf|`. There, `K ≤ |t|` because the fans on one path have pairwise distinct origin contractions (`(cs.map Prod.fst).Nodup`).

For SL₂, give every fan and selector a ghost **origin**: the initial contraction it descends from. Copies, commuted fans and selectors inherit it. Measured along every walk and readback path:

| | with selectors | without GC on `Δ¹` |
| :--- | :--- | :--- |
| Labelled (`Δ¹`/`S`) entries, max depth on `B7_n`, `Ffus_n`, `n` = 4 / 8 / 12 | 4 / 8 / 12 | 16 / 256 / 4096 |
| Labelled entries with a repeated origin on one path | never: all families and 480 random terms | 54 / 720 paths on `B7_4` / `B7_6` |
| Unlabelled (`Δ⁰`) entries with a repeated origin | on 13 of 480 random terms | — |
| Max unlabelled depth / `|t|` (480 random terms, fuel 10–11) | ≤ 0.19 | — |

The exponential count without selectors therefore *is* the `K` blow-up: dead copies of the same contraction pile up on one path, and every commutation pays for the whole stack. Selectors keep the affine-box invariant intact for labelled fans.

## 5c. Proof plan for SL₂

The plan mirrors the affine-box proof (`Proofs/EAL1/`) step by step. Statements in *italics* are supported only by the measurements above.

1. **Readback invariant.** This generalizes `LReadbackIn`. The readback uses two branch stacks, one per level. A selector `Sᵢ` pushes or pops `i` on the level-1 stack. A path that pops a selector with the wrong branch is dead, and no live readback path does this. The typing part of `EAL1Typed` gains level-1 `!`-types for atoms. `Δ⁰` fans are typed `!A` at level 1, or are uncopied box contractions at level 0.
2. **Simulation.** Every rule preserves the readback up to the labelled parallel step of `Labeled.lean`, which is unchanged. The new rules are `Δ⁰` commutation, the selector rules and the four garbage rules. Garbage, selector and commutation rules contract no redex, so they must preserve the readback exactly. A selector is transparent on the live paths through it, and garbage rules only change dead paths.
3. **β count.** `B ≤ L` as before (`lfull_needed_count_le`): the walk still fires only needed β-steps, and garbage rules never fire β.
4. **Labelled stack depth.** *Labelled entries on any path have distinct origins*, so `K₁ ≤ |t|`. This is the analogue of the colour-`Nodup` invariant and the step that fails without selectors.
5. **Unlabelled stack depth.** *`K₀ ≤ |t|`*, or at worst `K₀ ≤ |t| · (B + 1)`. Unlabelled entries come from atom trees composed by β-steps that pass atoms, so composition depth is at most `B`.
6. **Copies.** `Ψ = Σ_{LO-prefix nodes} K₁-depth` decreases on every walk-found copy, as in `LoFanSum`.
7. **Commutations.** `Φ = Σ_{LO-prefix nodes}` (number of `Δ⁰`-before-`Δ¹` inversions on the path) decreases on every walk-found commutation, and `Φ ≤ K₀ K₁ · loSize`.
8. **Selector moves and garbage.** A selector move never creates a `λ`/`@`/`Δ` and passes one node. `Σ_{nodes}` (number of labelled entries above the node) bounds the moves by `K₁ ·` (nodes ever created). Erasure and garbage steps are bounded by nodes ever created.
9. **Assembly.** All counts are `poly(|t|, B, loSize) ≤ poly(|t| + L + |nf|)`, the walk costs `(K₀ + K₁ + 1) · loSize` per step, and readback costs `(K₀ + K₁ + 1) · |nf|`. The RAM implementation and the `CompileTM2` step follow `Proofs/LO/RAM`.

**Invariant, concretely.** The state invariant extends `EAL1State` component by component:

- *Readback.* `LReadbackIn` with two stacks of `(origin, branch)` entries, one per level. A `Δᶜ` pushes on stack `c` when entered at an auxiliary port and pops the top when entered at its principal port; the popped origin must match, exactly as `fan_prin_*` does now. `Sᵢ` pushes or pops `(origin, i)` on stack 1, and a pop of `(origin, 1 − i)` has no rule, so such a path is dead. `Nodup` is required on stack 1 only.
- *Typing.* `PortType.d1` carries an `EALType` instead of a `SimpleType`, so atoms are typed `!A` at depth 1, and the box boundary becomes `.d0 (.bang A) ↔ .d1 A`. Typing rules out `Δ⁰ ⋈ λ/@` for atom fans, because `!A` is not an arrow.
- *Polarity.* `PolNet` rules out the remaining impossible pairs, for example two duplicators facing each other.
- *Garbage.* Structure no readback path reaches needs only well-formedness, typing and polarity, because garbage rules never touch a live path except by turning a `Δ¹` into the selector for its live branch.

**Lean formalization status (`LambdaEval/Proofs/SL2/`).**

- `Net.lean` is the executable evaluator. Every rule is one `replace` (kill nodes, allocate new ones, add internal wires, map boundary ports to new ports), optionally followed by `elimWire`. It returns the right normal form on all 400 random terms and on the families.
- `WF.lean` proves that `replace` preserves `WellFormed` under the side conditions `ReplaceOK`, and that `elimWire` preserves it for a wire node.
- `StepWF.lean` discharges `ReplaceOK` for every rule with one tactic (`replace_ok`). It proves `stepPair_wf`, `garbage_wf`, `eagerAll_wf` and `run_wf`, and shows that the walk only returns active pairs.
- `BuildWF.lean` proves `termToNet_wf` for closed terms, using "well-formed except at open ports" (`PreWF`).
- `Readback.lean` defines the labelled relational readback `RB`. It has two stacks of `(ghost origin, branch)` entries, pops must match the origin, and pushes on stack 1 must have fresh origins. `RB.to_readbackAux` shows that the executable readback computes the erasure of any `RB` derivation.

- `Readback.lean` also proves the hop decomposition (`RB.iff_hops`: a chain of transparent fan, selector and wire hops, then one term rule). On top of that it proves a generic local-simulation theorem, `RB.transfer_gadget`. It applies when a net change is confined to a set of nodes (`In`) that contains no term node, and needs `GadgetOK`: outside nodes keep their kind and origin, outside links that stay outside are unchanged, and every old hop chain through the gadget is matched by a new chain with the same stack effect and accumulated label. Then the readback seen through every outside port is unchanged.
- Wire labels are read only *leaving* a port, so they need not be symmetric. Each rule gives its new ports the labels of the old ports they replace, and no polarity argument is needed for this.
- `SimWire.lean` proves that eliminating a wire node is such a gadget, with merged labels.
- `SimAnn.lean` proves that `Δ¹ ⋈ Δ¹` (pair → two wires → `elimWire` twice) preserves the readback (`stepAnn_RB`). An old crossing (push at `f`, the matching pop at `h`) becomes one wire hop.

- `SimSel.lean` proves a generic hop-by-hop simulation lemma (`InHops.sim`) and `S_b ⋈ Δ¹` (`stepSelPick_RB`). `SimComm.lean` proves commutation (`stepComm_RB`, for any pair of levels other than `Δ¹ ⋈ Δ¹`). `SimRules.lean` packages the generic part of a one-`replace` gadget (`replace_gadget`, `replace_RB`) and proves `S_b ⋈ Δ⁰` (`stepSelComm_RB`) and `S_b ⋈ S_c` (`stepSelSel_RB`, both cases). `SimGarbage.lean` proves erasure of fans, selectors and erasers (`stepErase_RB`) and every garbage rule except the `@` one (`garbage_RB`).
- `SimTermDead.lean` generalizes the transfer theorem to gadgets whose term endpoints are dead (`RB.transfer_gadget'`): a `λ` variable port whose node is not on the binder list, an `@` whose function port faces an eraser, or any endpoint linked only to erasers and term nodes inside the gadget. With it, it proves `ε ⋈ λ` and `ε ⋈ @` (`stepErase_term_RB`), the `@` garbage rule (`garbageApp_RB`), and therefore every garbage rule (`garbage_RB_all`).
- **Ghost depth in `RB`.** `RB` takes the ghost box depth `dp`. Entering a depth-0 node freezes the stack (`LStks.fz`: active entries move to a frozen part, the epoch grows). Pops only reach active entries. Binder snapshots are full labelled stacks, and a depth-1 binder's lookup must also be exact (`lookupExactL`: origins, split and epoch). Every gadget proof carries `dp` unchanged; new nodes get their depth by hypothesis (`Δ¹`, selectors and wires depth 1, copies the depth of what they copy).
- `Thaw.lean` proves `RB.thaw`: raising the depth of non-`λ` nodes from 0 to 1 preserves derivations. With it, `Δ⁰` garbage at any depth reduces to the depth-1 case (`garbageFan0_RB'`), at the cost of changing `dp` at the dead fan only.
- **Executable lookup is exact-first again** (`Net.lookupBinder`: an exact pass, then suffix). It agrees with suffix-only on all 738 test terms (harness mode 12), and it is what a `Δ¹` copy preserves. Suffix-only is not preserved: after a copy, a more recent visit of the copy can become a spurious suffix match.
- `SimCopy.lean` proves `Δ¹ ⋈ λ` (`stepCopyLam_RB`). It is a direct simulation by induction on the read-back term. Binder entries `(x, C·(o,b))` become `(n_b, C)`, and ports that used to face `f`'s auxiliary ports carry `f.prin`'s label too. A variable occurrence of `x` is exact, so its stack is `C·(o,b)` and the new pop at the variable-side `Δ¹` is well defined. `SimCopyApp.lean` proves `Δ¹ ⋈ @` (`stepCopyApp_RB`). It uses distinct stack origins (`Hop.nodup`) for the re-push on the argument side. `SimSelCopy.lean` proves `S_b ⋈ λ` and `S_b ⋈ @` (`stepSelCopyLam_RB`, `stepSelCopyApp_RB`).
- *Origin-level exactness* (the snapshot found for a depth-1 binder has the same origins as the current stack) holds on all 738 test terms (harness mode 11).
- `SimCopy0.lean` proves `Δ⁰ ⋈ @` (`stepCopy0App_RB`). No readback reaches the `@`: its result port needs a readback of its function port, which would enter the `Δ⁰` at its principal port. So the copy only rewrites dead nodes, and `RB.transfer_gadget'` applies once `DeadTerm` also allows an `@` whose function port faces a `Δ⁰`'s principal port. In every intermediate net of the 738 test terms, no such `@` is even reachable from the root in the stack-free move graph (harness mode 16).
- **Depth-0 `Δ⁰` crossing record.** `LStks` has a ghost field `vz`: the origins of the depth-0 `Δ⁰`s crossed so far. `RB.fan_aux` and `Hop.fan_aux` require that origin to be fresh in `vz` (`LStks.note`). Every such crossing also freezes the stack, so exact lookups never span one. `ThawRel` carries `vz` as a sublist, and `BsRel` carries the thawed and original records of the current epoch. All existing rule proofs were updated.
- `SimPromote.lean` proves `Δ⁰ ⋈ λ` (`stepCopy0Lam_RB`, for a depth-0 `Δ⁰` and a depth-1 `λ`):
  - `RB.promote` turns the copier into a `Δ¹` with a fresh origin. It is a simulation by induction on `RB`, under the relation `PRel`: identical stacks before the crossing; after it, `Ins` (the entry `(o', b)` inserted just above the frozen stack `Q`), with the binder list split into related new snapshots and shared old ones.
  - Lookups transfer as argued below (`PRel.lookup`).
  - Then `RB.thaw` raises the copier to depth 1, and `stepCopyLam_RB` applies to the same net (`promote_stepCopy`).
  - The copier's depth changes only at the killed node.
- So **every rule except β preserves the labelled readback**, with no `sorry`. The `Δ⁰ ⋈ λ` statement assumes the typing facts measured above: the copier has depth 0, the `λ` has depth 1, and new nodes have depth 1.

**What `Δ⁰ ⋈ λ` needs from `RB`** (harness `sl2c`, modes 14–20, all intermediate nets of the 738 depth-marked terms). The planned route is: promote the copying `Δ⁰` `f` to a `Δ¹` with a fresh origin `o'`, thaw it to depth 1, then apply `stepCopyLam_RB` (`stepCopy` always makes `Δ¹` copiers, so the resulting net is the same). Promotion turns every crossing of `f` into a push of `(o', b)`. Two facts are needed that `RB` does not currently state:

1. *No path crosses `f` twice*, so that the push of `o'` is fresh.
   - It holds for every depth-0 `Δ⁰` (mode 15).
   - It fails for depth-1 `Δ⁰`s (mode 18: 40 terms).
   - It is not a property of the stack-free move graph: on one term, a path from the copied `λ`'s body reaches `f` again through a `Δ¹` principal port that a real readback would not cross that way (modes 16–17).
   - So `RB` must record it. The cheapest form is a list of the origins of depth-0 `Δ⁰`s crossed so far, plus a freshness premise on `fan_aux` for depth-0 `Δ⁰`s. Every such crossing also freezes the stack, so exact lookups never span one. Exact lookups do span depth-1 `Δ⁰` crossings (mode 19: 224 terms), which is why depth-1 `Δ⁰`s must not be recorded.
2. *Binder lookups ignore the inserted entry.* Promotion inserts one branch bit just above the stack `Q` at the crossing, in every later stack on the path.
   - Suffix comparisons between two stacks recorded after the crossing are unchanged, because `Q` is never popped and cancels.
   - A snapshot recorded before the crossing and longer than `Q` can, in principle, start or stop matching by coincidence of branch bits.
   - Measured: every successful lookup is *structural*, meaning the stack never dropped below the matched snapshot's length between the visit and the occurrence (mode 20, no exceptions). A structural snapshot recorded before the crossing has length at most `|Q|`, so its match is unaffected.
   - No change to the lookup is needed, because the freeze structure already rules out such coincidences.
     - A depth-0 binder's snapshot is frozen when it is taken, so it is a suffix of every later stack on the path. Inserting above `Q` does not change whether it matches.
     - A depth-1 binder's lookup must be exact, so its snapshot is in the current epoch. That is after the crossing, which froze the stack. The snapshot is the most recent match in both derivations, so older snapshots cannot win.
     - Snapshots recorded after the crossing shift together with the current stack.

Both pieces are now in Lean: the crossing record in `Readback.lean`, and the promotion lemma in `SimPromote.lean` (the frozen-suffix property is `FrInv`).

**What β needs** (harness `sl2c`, modes 13 and 21–26, all intermediate nets of the 738 depth-marked terms).

| Check | Result |
| :--- | :--- |
| After each β step `(a, l)`, the new readback equals the old one with every redex read through `a` contracted (mode 21; mode 22, without contraction, fails on all 18 families) | holds |
| A depth-0 `λ` is visited at most once on a path (mode 24) | holds |
| A depth-1 `λ` is visited twice on one path (mode 23) | happens: 11 of 18 families, 46 of 720 random terms, always with different stack-1 origins |
| Two visits of one `λ` on a path have equal branch bits (mode 25) | never |
| Lookup comparing origins as well as bits gives the executable's answer (mode 13) | holds |
| *Box closure*: after a depth-1 node or a fan crossing, a path never reaches a depth-0 `λ`/`@` (mode 26) | **fails**: 144 of 738 |

The box-closure failure is the shape `two (two v)`: after the outer β, an occurrence inside the box reaches the pending depth-0 computation `two v` through its door `Δ⁰`. So depth-0 nodes *are* shared in the readback tree; only along one path are they linear.

**Shape of the β proof.**

- `stepBeta` is a `replace` by two wires followed by `elimWire` twice, so `SimWire` reduces it to the two-wire net. The wire on the result side gets the label `[over α] ++ wlab (A2 l)` and the wire on the variable side `[under α] ++ wlab (A2 a)`, with `α = wlab (P a)`, so the new readback is `lFullStep α u`. This needs that `a` is the only `@` whose function readback is a `λ` labelled `α`, the analogue of `fn_lam_unique` in `EAL1State`; it is not stated yet.
- The core is a simulation by induction on the old derivation. Binder entries of `l` become a substitution environment. An occurrence of `l` continues, in the new net, into the argument with the occurrence's stack and binder list.
- **Depth-1 β.**
  - The lookup of `l`'s variable is exact, so the path from `l` to the occurrence stays in one epoch. It therefore meets no depth-0 node, and the occurrence's stack equals the stack at `a`.
  - The argument is read on the same stack; only the binder list gains the body's binders `B`.
  - Lookups from the argument transfer, except for one possible capture. An entry of `B` for a node `m` could have the same branch bits as `m`'s real target in the outer binder list while having different origins. That would be two visits of `m` on one old path with equal bits, which mode 25 never sees, but `RB` does not exclude it.
  - Two fixes: an `RB` premise (no two visits of a node in one epoch with equal bits), or an executable lookup that compares origins (mode 13 says the answers do not change). With origins compared, equal snapshots are equal full stacks, and a repeated `(endpoint, stack)` state would make the derivation infinite.
- **Depth-1 β is proved** (`SimBeta.lean`, `stepBeta1_RB`, 0 `sorry`). Hypotheses: `@` and `λ` have depth 1, the two new wires have depth 1, and *label uniqueness*: no `@` other than `a` reads its function as a `λ` labelled `wlab (P a)`. The pieces:
  - `NoRepeat.lean`: `Child` (the move relation) and `RB.acc`/`RB.not_cycle`, so no derivation repeats an `(endpoint, stack)` state.
  - `LTermSubst.lean`: parallel substitution `psubst` on labelled terms (composition, `substLBeta` as an instance, `substLBeta_psubst`).
  - `Weaken.lean`: `RB.weaken`, inserting binder entries `B'` into a derivation's binder list, given `WeakOK` (all of `B'` depth 1, in one epoch `E`, no older entry later than `E`, no entry of `B'` equal in node, epoch and entries to an older one).
  - `SimBeta.lean`: `BEnv` turns `l`'s binder entries into substitution entries that hold the argument's new-net derivation. `BEnv.occ` decomposes at an exact occurrence and derives `WeakOK`; the capture case is a repeated state (via `EpMono`: within an epoch the frozen part and `vz` do not change). `beta1_sim` is the induction; its motive also covers the derivation entering `l`, which the `@` case needs.
- **Depth-0 β.**
  - Lookups transfer by the promotion argument with a whole list `X` inserted above the frozen stack at `a`: the entries the body pushed before the occurrence. For depth-0 targets, a length argument shows that `B` cannot capture.
  - The *freshness premises* of the new derivation do not transfer locally. These are fresh origins on stack 1, the `vz` record, and the depth-0 no-revisit premise if it is added. Each compares what the argument's path meets with what the body's path met before the occurrence (`X`, `B`, the body's `vz`). In the old net these are two different paths, and nothing in `RB` relates them.
  - What is needed is a scoping invariant, the analogue of `inside_or_outside` in `EAL1State`: whatever a path meets between a depth-0 `λ` and an occurrence of its variable is met only by paths that have that `λ` in their binder list.
  - A local form would use a ghost scope map `sc` from nodes and origins to lists of depth-0 `λ`s. Every encounter of `i` would require `sc i` to be among the path's binders, and every occurrence of `l` would require `l ∈ sc i` for everything met since `l`. β would remove `l` from every scope.
  - Mode 26 shows that `sc i` cannot simply be "every depth-0 binder on the path".
- **Depth-0 β: what the transplant needs exactly** (analysis after depth-1 β was proved). Set `dp (n+1) = false`, so the argument is read on `T.freeze` at the occurrence, against `cs.freeze` at `a`. Both have an empty active part. The new stacks are the old ones with `X` (the body path's entries at the occurrence) inserted above `cs.all`, the epoch shifted by a constant, and `vz` extended by the body's notes `Z`. Premise by premise:
  - Pops: unchanged (same active part).
  - Level-1 freshness against `orig1` (the whole stack): needs the argument's fan origins to be outside `X`. This **fails** if a box is copied by a `Δ⁰` (inner `Δ¹`s keep their origin in both copies) with one copy in `l`'s body and one in the argument, and a depth-1 β inside `l`'s body then substitutes an occurrence of `x` into the first copy. Freshness against the *active part only* transfers trivially. It also suffices where freshness is consumed today: re-pushing in `SimCopyApp`/`SimSelCopy` needs only distinct active origins, and in `SimPromote` the promoted push lands on an empty active part.
  - `vz` freshness: needs the argument's depth-0 `Δ⁰` origins to be outside `Z`. With active-only freshness, `SimPromote` no longer needs `vz`, so the premise could be dropped.
  - Lookups: each capture case is a `λ` met both on the body path from `l` to the occurrence and by the argument, or a depth-0 `λ` revisited on one path. The executable's stripped exact pass ignores epochs, so a depth-1 `λ` of a shared region visited on both sides can capture as well.
  - In the scenario above the first copy's shared remainder lies on a path from `l` to `x` *and* is read by the argument. So no static scope map is preserved under arbitrary interleavings: the facts β needs depend on the **strategy**. Under the leftmost-outermost needed walk, `l`'s body is never walked before `a ⋈ l` fires. The segment from `l` to an occurrence of `x` then crosses no `Δ¹` (the initial net has only `Δ⁰`), so `X = []`, and everything it meets is lexically inside `l`. A proof must carry such a strategy invariant: what has been reduced inside the body of an unfired redex.
- **Depth-0 β is proved relative to a walk hypothesis** (`Transplant.lean`, `SimBeta0.lean`, `stepBeta0_RB`, 0 `sorry`). The analysis above assumed `dp (n+1) = false`, but `elimWire` needs depth-1 wires (a depth-0 wire freezes the stack), so the wires have depth 1. Then the body, read on `cs.freeze.freeze` in the old net, is read on `cs` itself, with the active part of `cs` active again in the body's first epoch.
  - `RB.transplant` moves a derivation to related stacks. It allows an epoch shift, a block `Z` inserted into `vz`, a block `Y` unfrozen in the start epoch, and binder entries `B'` inserted below the derivation's own. Conditions: no reachable state sits at a node of `B'`, no reachable depth-0 `Δ⁰` has its origin in `Z`, and older binder entries are from earlier epochs than the start. Exact lookups transfer because related stacks are equal together (`TRel.eq_iff`), and the old match always lies in the derivation's own entries.
  - The body uses it with `Y = cs.s1`, a shift of two epochs, and nothing inserted. The argument at an occurrence uses it with `Y = []`, the `vz` notes `Z` of the body path, and the body's binders `B'`.
  - `Pristine0` (hypothesis, for every stack `c0` at which the readback reaches `a`):
    - the argument reaches neither `a` nor `l`;
    - at an occurrence of `l`'s variable reached from the body, `T.s1 = []` and `T.all = c0.all` (`X = []`);
    - no `λ` the body enters at its principal port is met by the argument;
    - no depth-0 `Δ⁰` origin is met by both.
    Everything is stated with `Reach` (reflexive-transitive `Child`) in the old net. `BetaCtx.reach_old` carries it to the two-wire net.
  - Since freshness stays against the whole stack, the `vz` premise is kept. Both are discharged by the `Δ⁰`-separation and `X = []` clauses.
  - The remaining hypotheses of `stepBeta0_RB` are as for depth 1: label uniqueness, the depths of `a` and `l`, and depth 1 for the two new wires.
- **What the walk guarantees** (`findRedexAux`, `eagerOnce`):
  - The walk enters a `λ` at its principal port only through the endpoint linked to it. For the `λ` of an active pair that endpoint is `P a`, and at `a` the walk returns the pair. So **the walk never enters the body of an active `λ`**.
  - A `λ` whose body the walk has entered never becomes active later. The walk enters a `λ` only in body, argument or root position. It walks an argument only after the function side held no active pair, so the function is variable-headed, and its head binder is in walked position too. A `λ` reached through a fan or selector is copied first, since that pair is active.
  - Hence a depth-0 `λ` (never copied) reaches its β step with a body the walk never entered. Copies (`stepCopy`) happen only where the walk goes. Eager steps make no `Δ¹`: `stepSelComm` makes a `Δ⁰`, and garbage turns a `Δ¹` into a selector. So nothing inside the body's own region pushes on stack 1. Regions substituted into it are lexically outside `l` and cannot lead to an occurrence of `x`.
  - Formal route: a ghost *source position* per node (the node of the initial term it was copied from; β and copies preserve it), plus the invariant "no node in `l`'s source body has been walked, and a path from `l` to an occurrence of `x` meets only nodes whose source position lies in `l`'s source body". That gives `X = []`, puts `Bx` inside `l`, and keeps `D_A` outside, which is all the transplant needs. Every rule then has to preserve it, including the eager rules, which act at the lowest node index anywhere in the net.

**Complexity plan, refined** (analysis after both β steps were proved; nothing below is formalized).

- **Stack depths that `RB` already bounds.** The quantities below are for a single readback path.
  - `K₁` (level-1 entries, i.e. `Δ¹` and selectors) is at most the number of origins, because of the premise `orig ∉ cs.orig1` on every level-1 push.
  - `K₀ᵈ⁰` (depth-0 `Δ⁰` crossed: the box copiers) is at most the number of origins too, because of the `vz` premise. This is the reason to keep `vz`, even though active-only freshness would let `SimPromote` drop it.
  - Both are `≤ |t|` once origins are initial contractions.
- **The remaining stack depth.** `K₀ᵃᵗ`, the atom fans (depth-1 `Δ⁰`, which never meet `λ`/`@`), has no premise behind it. Atom fans lie on the final segment of a variable path, from the occurrence to the binder's variable port. The 13 of 480 terms with repeated `Δ⁰` origins should be atom fans copied by a level-1 copier with both copies on one path.
  - Conjecture: between two consecutive level-1 crossings, the atom fans on a path have distinct origins. This gives `K₀ᵃᵗ ≤ |t| (K₁ + 1) ≤ |t| (|t| + 1)`.
- **Copy potential.** Plan step 6 (`Ψ = Σ_pos K₁`) is **wrong as stated**. A `Δ⁰ ⋈ λ` copy (promotion, `SimPromote`) turns the `Δ⁰` crossed by every body position into a `Δ¹`, so `Ψ` grows by the body size. The fix is `Ψ' = Σ_pos (K₁ + 2 K₀ᵈ⁰)` over LO-prefix positions of the current readback:
  - a `Δ¹`/selector copy of `λ`/`@` lowers the copied position by 1 and leaves the body positions unchanged;
  - a promotion lowers the copied position by 2 and the body positions by 1 (`−2 + 1`).
  - So `Ψ'` strictly drops on every walk-found copy, and `Ψ' ≤ 3|t| · loSize ≤ 3|t| (L + |nf|)`. The positions are those of `lFullStep`-reducts, so `loSize ≤ L + |nf|` (`loSize_le_of_lparSteps`) applies unchanged.
- **Commutation potential.** `Φ = Σ_pos #(Δ⁰ above Δ¹/S inversions)` is at most `K₀ K₁ · loSize`, which is polynomial given the atom-fan conjecture.
- **Walk length.** A walk path has at most `(K₀ + K₁ + 1)` node crossings per position, as in `findRedex_exists`.
- **Eager rules.** These are the main gap. `eagerOnce` fires every pair that involves `ε` or a selector, at the lowest node index anywhere in the net, garbage included. Not all of these shrink the net:
  - `S ⋈ λ/@` adds a selector;
  - `S ⋈ Δ⁰` adds a selector;
  - `S ⋈ Δ¹`, `S ⋈ S` and the `ε` rules shrink it.
  - A selector thus spreads as a wave through the part of the net below its principal port. Each step of the wave keeps the non-selector nodes and adds one selector. Waves stop at variable ports, where they meet the opposite wave and cancel by `S ⋈ S`.
  - Needed: every non-selector node is crossed by at most one wave per selector created by the garbage rule on `Δ¹`, and each `Δ¹` is turned into a selector at most once. That gives eager work `≤ (#Δ¹ ever created) · N`, with `N` the number of non-selector nodes ever created. `N` is paid for by the walk-found copies and commutations bounded above.
  - Proving "one wave per node per selector" needs an orientation argument: a selector never comes back above a node it has crossed.

- **`Δ⁰ ⋈ Δ⁰` never fires** while the net has a readback derivation from the root.
  - The walk's moves are exactly the `Child` moves: body of `λ`, function then argument of `@`, up through a fan or selector auxiliary port, down through a principal port by popping. So every state it visits is `Child`-reachable from the root.
  - An `RB` derivation contains a sub-derivation for every `Child`-reachable state.
  - No `RB` rule handles a `Δ⁰` entered at its principal port. So the walk never enters a fan auxiliary port whose principal faces a `Δ⁰` principal.
  - Hence the walk finds only `Δ⁰ ⋈ Δ¹` commutations (entered at the `Δ⁰`'s auxiliary port), and `stepComm` is not eager.

- **Eager steps never increase the walk potentials.** They leave the readback term (so the positions) unchanged.
  - `S ⋈ λ/@` moves a level-1 push below the node: `Ψ'` drops at the node's position.
  - Garbage on `Δ⁰` (to a wire) lowers `K₀`. Garbage on `Δ¹` (to a selector), `S ⋈ Δ¹` and `S ⋈ S` keep or lower the counts.
  - `S ⋈ Δ⁰` swaps "`Δ⁰`, then pop of `S`" into "pop, then `Δ⁰`" on every path through it, exactly as a walk-found `Δ⁰ ⋈ Δ¹` commutation does. So `Φ`, counted as pairs (a `Δ⁰` crossing followed later on the path by a level-1 pop), drops for both.
  - Eager steps on garbage are invisible to `Ψ'` and `Φ`, though; that is what the wave bound below is for.
- **Wave bound, reduced to acyclicity.** Orient each node towards the node at its principal port: its *parent*. Every eager selector step is `S_b ⋈ X` on a principal pair. It replaces `X` by a copy with an `S_b` on each auxiliary port, principal facing outwards, so the selectors move from `X` to `X`'s children.
  - Call the selectors descending from one garbage-created selector a *wave*. If the parent graph has no cycle other than the 2-cycles of active pairs (no vicious circle), a wave crosses each non-selector node at most once. Its selectors are then all below the nodes it has crossed, and getting back above one would close a cycle.
  - The eager rules create no non-selector node: `stepSelComm` replaces the `Δ⁰`, `stepSelCopy` the `λ`/`@`.
  - Waves are created only by garbage on `Δ¹`, once per `Δ¹`, and `Δ¹`s are created only by walk-found copies and commutations (at most 4 per step).
  - So eager selector steps number at most `(#Δ¹ created) · N`, where `N` counts the non-selector nodes ever created, itself `|t| + O(#walk steps)`. Erasures are at most the nodes ever created.
  - What remains is a **no-vicious-circle invariant** for SL₂ nets reachable from `termToNet t` with `t` EAL₁-typable. In the affine-box development the polarized typing (`EAL1Net.lean`) plays this role. Here it needs a ghost polarity or typing extended to selectors and to both fan levels.

- **Measured after writing the above** (harness `sl2c`, modes 32–34, `1000000 + k`, and `walk`; all intermediate nets):
  - **Origins matter.** The harness's default origin of an initial `Δ⁰` is the root of its contraction tree, so a path climbing one tree "repeats" an origin without crossing any node twice. With that scheme the atom-fan segment conjecture fails (24 of 120, 142 of 600 random terms), and so does the `vz` premise of `RB` (40 of 120). With **one origin per initial node** (`… id`, mode 36), copies still inheriting their original's origin:
    - the `vz` premise holds on every intermediate net of all 738 terms;
    - the atom-fan segment conjecture (mode 32) holds on the 18 family instances and the 120 terms of `rdp.txt`. On `rdp2.txt` (600 terms) the check did not finish within 3000 s, because full readbacks of some intermediate nets are very long; it is unverified there.
    - whole-path atom-fan repeats (mode 34) still occur (11 of 18, 3 of 120, 26 of 600), so the reset at level-1 crossings is needed.
    So the formal invariant must start from per-node origins (`orig i = i` on `termToNet t`).
  - Worse, `K₀` itself is **exponential on readback paths of intermediate nets**. On `2^n F` with `F = λb.λt.λf. b t t` (`Ffus_n`), and on the third family, the maximum number of `Δ⁰` crossings on one readback path is exactly `2^n` (`n = 1…6`: 2, 4, 8, 16, 32, 64).
    - So any bound of the form `K × (all positions of the current readback)` fails: plan steps 4–7 and the `Ψ'`/`Φ` bounds above as stated.
    - The final readback still visits `|nf|` nodes. The long paths are inside not-yet-needed parts of intermediate readbacks.
  - **The walk never traverses them.**

    | `Ffus_n`, `n` | 8 | 16 | 32 | 64 |
    | :--- | ---: | ---: | ---: | ---: |
    | interactions | 136 | 272 | 544 | 1088 |
    | walk calls | 105 | 209 | 417 | 833 |
    | total endpoints visited | 836 | 2496 | 8312 | 29928 |
    | longest single walk | 15 | 23 | 39 | 71 |

    The third family is similar (longest walk 74 at `n = 64`). So the walk's cost is about quadratic: linear walk length times a linear number of walks.
  - **Consequence for the proof.** The potentials must range over the positions the walk can reach, that is, the LO prefix of the readback up to the leftmost needed redex. They cannot range over the whole readback. The quantity to bound is `K₀` on *walk* paths.
  - The affine-box proof bounds the walk by `(2K + 1) · loSize` with `K` a bound for every readback path. Here that `K` is exponential, so the walk-length argument needs a different invariant. The conjecture to try next is a stack bound on LO-prefix paths only: on a path to a position of the LO prefix, `K₀ ≤ c · |t|`.

  - On the 600 random depth-marked terms (`rdp2.txt`), the longest single walk is at most `2.93 · (|t| + I + |nf|)`, with `I` the number of interactions (itself `≤ 0.89 · (|t| + L + |nf|)`), and total walk visits are at most `0.058 · (|t| + I + |nf|)²`. A single walk can be much longer than `|t|` (up to `124 |t|`), but only when `|nf|` is large: the walk re-crosses the normal part of the readback. So the target is a **linear walk bound**, `walk length ≤ c · (|t| + L + |nf|)`, with no `K` factor.

- **Walk liveness is proved** (`WalkLive.lean`, 0 `sorry`). `RB.walk_live`: while the net reads back from the root, the walk's stack carries the derivation's branch bits, so the walk follows the derivation. Every pair `(x, y)` it returns has `g.get (P x) = P y` and a derivation at `P y`. `walk_found_live`: the partner `y` is a `λ`, a depth-1 `Δ¹`, a selector or a wire. So the walk never fires `Δ⁰ ⋈ Δ⁰`, and never reaches a `Δ⁰` or an `@` at its principal port. The walk's stack depths on its own paths are therefore bounded by `RB`'s premises: `K₁ ≤ #origins` and depth-0 `Δ⁰` crossings `≤ #origins`.

- **Initial readback is proved** (`InitRB.lean`, 0 `sorry`). `termToNet_rb`: for a closed term with a *monotone depth marking* `d : DTerm`, `termToNet d.erase` has an `RB` derivation from the root, with `orig i = i` and `dp = buildDp … d` (a term node gets its mark, a binder's contraction fans get the binder's mark), whose erasure is the term.
  - Monotone (`DTerm.Mono`) means: below a depth-1 node every mark is depth 1. That is all `RB` needs. The marking is extracted from the EAL₁ typing in `ATerm.lean`/`InitTyped.lean` (`init_EAL1`, below).
  - The proof describes `build` through frame lemmas (`build_frame`, `wireTree_frame`, `build_occ_new`): a later step never touches a closed port. An occurrence climbs its variable's `Δ⁰` tree with strictly decreasing node ids (`Up`, `wireTree_up`), which gives `vz` freshness. The binder lookups use `lookupBinder_first` and `lookupExactL_first`.
- **Initial readback (the requirements, now proved above).** The final assembly needs `RB (termToNet t) orig dp wlab … {} [] u` with `u` a labelling of `t`, `orig i = i`, and `dp` from an EAL₁ typing. What `RB` asks of `dp` on the initial net:
  - the term nodes in the body of a depth-1 `λ`, and the contraction fans of its variable, have depth 1, so that exact lookups see no freeze and no `vz` note between the binder and an occurrence;
  - `vz` freshness holds because initial paths cross each `Δ⁰` at most once;
  - stack 1 stays empty, so the stripped exact pass finds the most recent visit, which is the de Bruijn index.
  - It needs a description of `build`'s output (like `BuildWF.lean`) and the typing-to-depth extraction (as `EAL1/InitState.lean` does for affine boxes).

- **Shape of a walk segment** (on paper; it uses `RB.walk_live`). Call an *up move* crossing a fan or selector from an auxiliary port to its principal port, and a *down move* entering one at its principal port and leaving by an auxiliary port (a pop). The walk never crosses an active pair. So:
  - After an up move it arrives at an auxiliary port. A principal port there would make the pair active, and the walk would fire it.
  - `RB` has no rule at `λ.A2`, `@.A2` or `@.P`. So from an auxiliary port the walk can only go up again, or reach a term visit (`@` result, `λ` variable).
  - After a down move it arrives anywhere: `λ` principal, a fan or selector principal (down again), or an auxiliary port (up or term).
  - Hence every segment between two term visits has the form **down\* up\***. After the function port of an `@` it is up\* only.
  - Down moves pop, so there are at most `K₁` of them. Up moves through level-1 nodes push after all the pops, so at most `K₁`. Up moves through depth-0 `Δ⁰` are at most `#origins` (`vz`).
  - The up moves follow principal ports, i.e. a chain of *parents*. Without vicious circles the chain visits distinct nodes, so its atom-fan part is at most `N`, the net size. The segment conjecture would give `#origins · (K₁ + 1)` instead.
  - So walk length `≤ (#term visits) · (2 K₁ + #origins + N)`.
- **Term visits per walk.** The walk explores the readback in LO order and enters an argument only after the function side held no active pair. Everything it explores before the redex is therefore normal and stays in the normal form. The term visits are at most `|nf|` plus the spine to the redex, `≤ |nf| + loSize ≤ L + 2|nf|`.
- **No vicious circles in the initial net.** In `termToNet t`, a node's *parent* is the node at its principal port:
  - a `λ`'s parent is its position's parent term node;
  - an `@`'s parent is its function: either the `@` of its function subterm, or, through the variable's `Δ⁰` tree, the binder of its head variable;
  - a `Δ⁰`'s parent is the binder, or the next `Δ⁰` up its variable's tree.
  - Every chain of parents reaches a binder that strictly encloses where it started, and binders go to strictly enclosing positions. So the only cycles are the 2-cycles of active `@ ⋈ λ` pairs.
  - Preservation under the rules needs a correctness invariant, the analogue of the polarized typing of `EAL1Net.lean`.

- **Commutation count, reduced to the atom-fan segment bound** (on paper; measured with harness mode `comm`).
  - *What a walk-found commutation is.* The walk goes up through an atom fan `c` and next would go down (pop) through a `Δ¹` `d`. On any `RB` segment, up→down switches happen only across active pairs: after an up move the walk sits at an auxiliary port, and `RB` has no rule there except going up or a term visit. A commutation turns the local shape "up `c`, down `d`" into "down `d'`, up `c'`".
  - *Potential.* `Φ = Σ_{LO-prefix positions p} #{(x, y) : x a Δ⁰ up-crossing, y a later level-1 down-crossing in the same segment of p's path}`.
    - A walk-found commutation lowers `Φ` by at least 1: the pair `(c, d)` disappears, and every other pair maps to a pair.
    - A path crossing the pair the other way (up `d`, down `c`) gains no inversion.
    - `S ⋈ Δ⁰` (eager) is the same swap and also lowers `Φ`. `Φ = 0` initially, because `termToNet` has no level-1 node.
  - *What raises `Φ`.* An event that puts a level-1 pop at the end of an atom-fan chain:
    - a copy of a `λ` (by `Δ¹`, by `S` or by promotion) puts a pop on its variable port, above every occurrence's chain of atom fans;
    - a β step joins an occurrence segment (ups through atom fans) to the argument's first segment (which may start with pops).
    Each such event adds at most `loSize · A · K₁`, where `A` bounds the atom fans on one segment.
  - *Bound.* `#comm ≤ (#copies + #β + #eager S⋈λ) · loSize · A · K₁`.
    - The first factor is polynomial by `Ψ'`, `lfull_needed_count_le` and the wave bound.
    - `loSize ≤ L + |nf|` and `K₁ ≤ #origins`.
    - `A ≤ #origins · (K₁ + 1)` by the atom-fan segment conjecture.
    So the commutation count adds **no new conjecture**: it reduces to the segment conjecture, the wave bound and the `Ψ'` copy bound.
  - *Measured* (`comm`, per-node origins). On all 738 random and family terms the walk-found commutations are few (at most 6), and no (Δ¹ origin, Δ⁰ origin) pair repeats. Uniqueness of that pair is **false** in general: in `(λG. DUP !(λy.λt. t (G y)^k)) !(λz.λs. s z^m)`, one copier lineage meets the `k` copies of `z`'s fan, all with the same origin. That family (`adv/c2.txt`) has `comm ≈ 1.8 k m` (172 at `k = 12`, `m = 8`), polynomial as the bound predicts, with maximal pair multiplicity exactly `k`.

- **The atom-fan segment conjecture needs typing** (harness, `adv/seg2.txt`, per-node origins). In `λy0. (λx. ![x y0 (λa.λb. x a G)]) !(λy.λf. f y y)` copy 1's `λy` is applied to an occurrence of copy 2's `y`, so an occurrence path can climb `y₁`'s atom tree and then `y₂`'s.
  - The two **typable** variants pass mode 32.
  - Two **ill-typed** variants fail it (`SEG_REPEAT`): one feeds three `y`s to a two-argument `G`, so an atom is applied; the other applies `y0` and then uses it as an atom.
  - So the conjecture is false for untyped SL₂ nets, and a proof has to use a typing invariant of the net: atoms (depth-1 `!A` values) are never applied. The analogue in the affine-box development is `EAL1Typed` (`EAL1Net.lean`), which would have to be extended to selectors, both fan levels and the garbage rules.

- **The SL₂ typing invariant is proved** (`SL2Typed.lean`, `ATerm.lean`, `InitTyped.lean`; 0 `sorry`).
  - *Definition.* Every port has a type `(depth, EAL type)`. A link joins *compatible* types: equal, or the two sides of a box boundary `(0, !A) ~ (1, A)`. `Compat` is an equivalence relation, with classes `{(0, !A), (1, A)}` and singletons. Node constraints (`NodeOK`): `λ`/`@` as in `EAL1Typed`, at the node's depth; a `Δ⁰` carries one `!A` on all ports at its own depth; a `Δ¹` or selector carries one depth-1 type. `Typed g dp ty` asks for both.
  - *Consequences for active pairs:* a β pair has equal depths (`Typed.beta_dp`); a `Δ¹` or selector meets only depth-1 `λ`/`@` (`copier_dp`); an atom fan (depth-1 `Δ⁰`) never meets a `λ`/`@` (`atom_not_term`); a `Δ⁰` facing a `λ`/`@` has depth 0 and the `λ`/`@` depth 1 (`promote_dp`). These are the depth premises of the `*_RB` theorems, and the "atoms are never applied" fact the segment conjecture needs.
  - *Preservation.* Generic for `replace` (`Typed.replace`): new nodes well typed, internal wires compatible, each new boundary port compatible with the dead port it replaces; `elimWire` by transitivity. Then every rule (`Typed.stepBeta`, `stepCopy`, `stepAnn`, `stepComm`, `stepErase`, `stepSelCopy`, `stepSelPick`, `stepSelComm`, `stepSelSel`, `garbage`), with the depth of new nodes given by `stepDp`: commutation copies keep their original's depth, the `Δ⁰` rebuilt by `S ⋈ Δ⁰` keeps the old one's, everything else is depth 1. This matches the `dp` premises of `stepComm_RB` and `stepSelComm_RB`. `Typable.run`: the evaluator preserves typability.
  - *Initial net.* `IsEALTypable.toAT` turns any derivation of box depth `≤ 1` into an annotated term with a syntax-directed net typing `AT`. The struct rule (renaming, weakening, contraction) is handled by closure of `AT` under renaming; contraction of non-`!` types is excluded by `HasEALType.occ_two` ("a variable used twice has a `!` type"). `termToNet_typed` types `termToNet` along `build` with an open-port invariant (`TPre`), with exactly `termToNet_rb`'s depth marking `buildDp … a.toD`. `AT.mono` shows that marking is monotone.
  - *Combined:* `init_EAL1`: an EAL₁-typable term has a monotone marking under which `termToNet t` is typed and reads back to `t`. This closes the "typing-to-depth extraction" item of the initial readback.
  - *Composition with `RB`* (`Global.lean`, 0 `sorry`). `RB.dp_congr`: `RB` reads `dp` only at live nodes; `Typed.dp_congr`: typing reads it only below `g.size`. So before each step the depths of the nodes it will allocate are set to what the `*_RB` premises ask (`stepDp`, `gDp`), and typing and readback advance with one `dp`:
    - `stepPair_RB`: every non-β interaction preserves the readback (same `LTerm`), with the depth premises of each `*_RB` theorem discharged from typing (`copier_dp`, `promote_dp`, `fan1_dp`, `sel_dp`) and `stepDp`.
    - `garbage_RB'`: every garbage rule, including the `@` case.
    - `RInv g t` (typed, and reads back to `t`) is preserved by `eagerAt`, `eagerOnce`, `eagerAll`.
    - `beta_RB`: a β step maps `RInv`-data for `t` to `RInv`-data for `lFullStep (wlab (P a)) t`, **given two premises**: `huniq` (no other `@` reads back to a `λ` labelled `wlab (P a)`) and, at depth 0, `Pristine0`.
  - So the readback simulation of the whole evaluator is reduced to `huniq` and `Pristine0` at the β steps the walk fires.
- **`huniq` is Lévy optimality of SL₂.** It says the net never splits a redex family over two `@` nodes; it is what makes one net β step a complete family development, hence `B ≤ L`. It is not a consequence of the readback simulation: it needs an invariant of reachable nets, like `fn_lam_unique`/`fn_fan_disjoint`/`cofan_disjoint` of `EAL1State`. Two observations narrow it:
  - A copier never meets an `@` from its result port, so `@` nodes are copied only from the function side, i.e. when their head variable's binder is copied. A box with an `@` at its root is shared, never copied, until that `@` is reduced.
  - *Evidence* (harness mode `beta`): on 738 depth-marked terms (families and random), the number of net β steps never exceeds the leftmost-outermost or the innermost reduction length, and is strictly smaller on 100. `huniq` implies `B ≤ L` for every `L`, so a split family would show up here as soon as it cost an extra β.
  - *Where an invariant has to look.* Readback labels are Lévy labels (non-β rules keep the readback, β is `lFullStep`), so `huniq` says exactly that net `@` nodes are in bijection with the families of their readback redexes. The delicate configuration is a shared `@` whose function path pops a copier `c` and then climbs another copier `f` (down then up), reaching copies `λ₁`, `λ₂` of one `λ` in the two contexts. If the two paths had equal labels, firing `f ⋈ λ` and then `c ⋈ @` would split one family over two `@`s. Copiers made by copy rules get empty labels on their auxiliary ports (`wlabCL`, `wlabCA`), so the distinction has to come from elsewhere on the path, ultimately from the distinct atoms on the auxiliary ports of the initial `Δ⁰` trees. A workable invariant is "on root-reachable paths, the label of a hop chain from a given start determines the chain, and chains from distinct `@` principals ending at a `λ` have distinct labels" (the SL₂ analogue of `fn_lam_unique`/`fn_fan_disjoint`/`cofan_disjoint`). Its β case needs the unique decomposition of labels at the first `over α`/`under α` marker (`split_first_marker` in the affine-box development) and `WellLabeled`. Each non-β case needs a *backward* path map g' → g (every reachable path of the new net is the image of one of the old net, with the same label); the existing simulation proofs give only the forward direction.
  - *Considered and rejected:* proving the β simulation up to a partial step `LParStep (· = β)` (contract only the redexes read through `a`) instead of `lFullStep`. That needs no `huniq` (in `beta1_sim`'s `app` case an `@ m ≠ a` with a `λ_β` function would just stay a redex), so correctness would rest on `Pristine0` alone. But the complexity bound would then need the fired labels to be pairwise distinct, which is `huniq` again, so the total work does not shrink.
  - The premise is now stated for root-reachable visits only: `huniq m … cs`, with `(A1 m, cs)` reachable from the root by `Child` steps, about the function readback on `cs.fz (dp m)`. (`BHyp` carries root reachability through `beta1_sim`; `BHyp0` already did.) Label injectivity is only expected on such paths (legal paths), not for arbitrary stacks.

- **Evaluator origins.** `evalTerm` reads back with every origin set to 0, but `RB.to_readbackAux` speaks about the readback with the ghost origins `orig`. The ghost origins change existentially under promotion (`stepCopy0Lam_RB`), so the evaluator cannot recompute them without tracking them itself.
  - Erasing origins is unsafe in principle. A `λ` node can have several entries on one path (harness mode 28: 11 of 18 family instances, 2 of 120 random terms). An origin-erased exact pass could then match a different entry.
  - But the binder is always the **most recent** visit of the node (mode 27: 18/18 and 120/120, per-node origins).
  - Proposed fix: let the evaluator's final readback take the most recent visit of the `λ` node (no stack comparison, no origins), and prove that `RB`'s `lam_var` index is the first entry of that node in `bs` (`firstIdx`). That statement is a path property of `RB` derivations, like `NoRepeat`, and is still to be proved.
  - **Resolved differently** (`Eval.lean`, 0 `sorry`): the ghost origins are computable. Every rule's origin update is explicit (`origCp`, `origComm`, `origSC`, `origSCp`, `origG`), and promotion's fresh origin is one more than the largest origin below `g.size` (`freshO`). So the evaluator carries them: `runO`/`evalTermO` is `run`/`evalTerm` with an origin map updated by `stepOrig`/`garbageOrig`, starting from `fun i => i`, and reading back with it. `runO_fst`: its net and its `fin` flag are those of `run`, so every result about `run` (well-formedness, typing, step counts) applies. The cost is one `O(size)` scan per promotion.
    - `OInv g org t`: well-formed, no wire nodes (`NoWire`, preserved by every rule; `RB.to_readbackAux` needs it), typed, and `RB` from the root with origins `org` to `t`.
    - `OInv.init` (from `init_EAL1`), `OInv.eagerAllO`, `OInv.stepPair` (walk-fired non-β steps, with `stepPair_RBo`, `garbage_RBo`), `OInv.beta` (given `huniq` and `Pristine0`).
    - `OInv.readback`: the evaluator's final readback with its own origins is `t.erase`, for enough fuel. The most-recent-binder lemma is no longer needed.

**Open for correctness** (the simulation itself is closed, `Global.lean`):
- `huniq` at every β the walk fires (optimality, above);
- `Pristine0` at every depth-0 β the walk fires. Harness mode `pristine`: all four fields hold at every visit of every depth-0 β on 738 terms (618 such β steps). `d0_sep` was weakened to the `Δ⁰`s on a path from the body to an occurrence of the variable (`Reach.vz` now also records that each noted `Δ⁰` lies on the path); the old form, over everything the body reaches, fails on 48 terms where body and argument use one outer variable's contraction tree. A depth-0 `@` can be visited more than once (its result is a box shared through a `Δ⁰`).
  `lam_sep` was weakened the same way, to `λ`s on a path from the body to an occurrence: the old form fails on `adv/lamsep.txt`, where body and argument of a depth-0 redex both read one shared, unevaluated depth-0 `@` (a `!`-variable bound to `2 F`, used in two boxes), while the β readback check (mode 21) still passes. `BHyp0` gained a component recording, for every kept binder entry, a stack `T` with the current state reachable from `(P m, T)` and `(P m, T)` reachable from the body start of every `l` entry below it. With both weakenings, harness mode `pristine` passes on 740 terms (624 depth-0 β steps).
- ~~the evaluator's final readback with erased origins~~ — done by carrying origins (`evalTermO`, "Evaluator origins");
- ~~the walk finds a redex whenever the readback has one~~ — done (`WalkFind.lean`, 0 `sorry`): `RB.walk_some`, if the readback contains a β-redex the walk returns an active pair, given enough fuel. On the way from `P @` to a `λ`, a readback path leaves only principal ports until its first arrival at one, and the walk checks every such arrival (`active_of_facing`). Hence `RB.normal_of_walk_none` and `OInv.normal_of_walk_none`.

**Towards `Pristine0` as an invariant.** Every field of `Pristine0` is a statement about root-reachable states, so it has to come from an invariant of reachable nets. Measured candidate (harness mode `nest`, every intermediate net of 740 terms): *a depth-0 `λ`/`@` is never visited inside another visit of itself* on the root readback; at depth 1 this fails on 174 terms (a body shared after β contains another visit of its own `@` in the argument). It gives the `a` half of `arg_out` (a state of the argument at `a` would be a nested visit of `a`). The rest rests on the shape of depth-0 sharing: a `Δ⁰` never faces a depth-0 `λ`/`@` principal port (`pairCheck`), so depth-0 nodes are shared only as parts of a unit read through a `Δ⁰` whose principal faces a depth-0 `@` result. Proving any of this needs, per rule, a backward map from root-reachable states of the new net to those of the old one (`Reach g' (rootSt g') s' → ∃ s, Reach g (rootSt g) s ∧ s ≈ s'`); outside the gadget the map is the identity on endpoints, and stacks agree up to the rule's origin update.
  - Started in `PathBack.lean` (0 `sorry`): `Child.of_agree`/`Reach.of_agree` (moves at nodes where the nets agree are old moves); `Child.replace_old` (a move of a `replace`d net from a surviving node is an old move followed by the boundary map `imgB`); `Reach.replace_dead` (gadgets whose new nodes have no moves); `Reach.stepErase` (erasure: every new path from a surviving state is an old path, and one ending at a new eraser ended at the matching port of `x`). Then:
    - **Generic tools.** `HasRB` (some readback derivation at a state) and `HasRB.reach` (every state reached from one with a derivation has one, via the inversion lemma `RB.inv`). `Reach.replace_gadget` (one-step gadget maps). `Reach.elimWire` (paths of `g.elimWire w` are paths of `g`). `Reach.sim` (backward simulation by any state relation whose steps are matched by old paths when the old partner has a derivation). `Child.out` and per-kind inversions `Child.at_*`.
    - **Rules done.** Each is a backward map from a surviving start state with a derivation:
      - annihilation `Δ¹⋈Δ¹` (`AnnCtx.reach_step`);
      - `Δ¹` copy of λ/@ (`CpCtx.reach`, relation `CpR`: inside the gadget the old stack carries the `(orig f, b)` entry that the new path pushes only later);
      - selector copy (`SXCtx.back_reach`);
      - `S_b⋈Δ⁰` (`SCCtx.back_reach`; a path into `s` through a depth-0 `Δ⁰` would pop a frozen stack, so the derivation excludes it);
      - pick `S_b⋈Δ¹` and `S_b⋈S_c` (`PickCtx.reach_step`, `SSCtx.reach_step`; the derivation forces equal origins, so the old path crosses the pair).
      - fan commutation `Δ⁰⋈Δᶜ` (`CommCtx.back_reach`, relation `CmR`; `cross_fan0`: a derivation through a `Δ⁰` into a facing `Δ¹` forces the `Δ⁰` to ghost depth 1);
      - `Δ⁰⋈@` (`reach_copy0App`: no derivation reaches the pair, by `RB.port_facts`).
    - The derivation hypothesis is what makes the wire-joining rules sound backwards: a new direct link is an old path only if the old path could cross the pair, and `RB` says it can.
    - **Remaining rules:**
      - `Δ⁰⋈λ` promotion. The new `Δ¹` copiers get a fresh origin. Inside the body the new stack has an extra `(fresh, i)` entry where the old one froze and noted `orig f`, so the relation is on stacks, not equality. Pops never reach below the fresh entry except at the copiers, whose targets are leaves.
      - β, where a variable occurrence now continues into the argument; this also needs a stack relation.
      - garbage.
    - **What the backward maps are for.** `huniq` is a statement about Lévy labels: no other root-reachable `@` reads back as a redex of the same family. Preserving it needs a label invariant (redex families are represented by single net nodes) on top of these path maps. `Pristine0` needs the maps plus the depth-0 no-nesting invariant.

**Correctness, assembled** (`Eval.lean`): `OInvR t₀ g org` (`OInv` for a parallel reduct of `t₀`) holds initially, through the eager phase, through walk-fired non-β steps, and through β steps given `huniq`/`Pristine0` (`lFullStep` is a parallel step on the erasure, `lFullStep_parStep`). `OInvR.readback_nf`: if the walk finds nothing with enough fuel, the evaluator's readback is `nf` (uniqueness of normal forms). So correctness of `evalTermO` now rests only on `huniq`, `Pristine0`, and the fuel being large enough (the walk-length and readback-length bounds, which are part of the complexity core below).

So the open complexity core is now:
1. **no vicious circles** in reachable SL₂ nets. It gives both the wave bound for eager steps and the walk-segment bound above. With the term-visit bound, walk length `≤ (L + 2|nf| + 1) · (2 K₁ + #origins + N)`.
2. **a polynomial number of walk steps**:
   - β `≤ L` via Lévy labels (`lfull_needed_count_le`, once every rule is simulated);
   - copies via `Ψ'`, which involves only `K₁` and `K₀ᵈ⁰`, both bounded on every `RB` path by `RB`'s premises;
   - commutations: reduced (above) to the atom-fan segment bound `A`, via the segment-local inversion potential `Φ`.
3. `#origins ≤ |t| + #promotions`: promotions draw fresh origins, and other copies inherit. `N ≤ |t| + O(#walk steps)` plus selectors.

**Two simplifications of the evaluator, both measured to change nothing.** Results are unchanged on 400 + 140 random terms. On the families, results and step counts are identical.

1. *No level-0 stack.* On every intermediate net of all families and 200 random terms, no live readback path enters a `Δ⁰` at its principal port, and binder lookup never depends on stack 0. `Stks.push`/`LStks.push` now push nothing for `Δ⁰`, so a `Δ⁰` is transparent going up and dead from its principal port. `RB.fan_prin` and `Hop.fan_prin` are level 1 only. This made the `Δ⁰` garbage rule (it used to delete a stack-0 entry) a plain gadget. It also removed the `orig f ≠ orig h` condition for `Δ⁰ ⋈ Δ⁰` and all stack-0 (`K₀`) bookkeeping. Path *length* through `Δ⁰` trees still counts for time.
2. *Binder lookup by suffix only.* `lookupBinder` is now "the most recent visit of the `λ` whose stack-1 snapshot is a suffix of the current stack 1". On every intermediate net this agrees with the old exact-then-suffix rule. Exact matching alone fails on 13 of 60 random terms: when a `λ` is copied, paths that leave its body through a free variable carry the copier's entry until the copy reaches that variable.

**Next simulations.** The remaining rules have `λ`/`@` nodes inside the gadget: copy (`Δ ⋈ λ/@`), selector copy (`S ⋈ λ/@`), erasure of `λ`/`@`, the `@`-garbage rule and β. They change binder bookkeeping. A copy renames the binder visit `x` to `xᵢ`, and it moves the copier's stack-1 entry from before the `λ` to after it (through the body fan) or adds one (for a `Δ⁰` copier). Binder lookup must survive that. The invariant needed is that suffix lookup picks the same visit before and after. This rests on how stack-1 entries above a binder's snapshot are created and consumed on paths inside its body. That invariant is the next piece of theory to work out.

**Measurements for the binder invariant** (all intermediate nets, 16 families + 200 random terms; harnesses `TestFloor.lean`, `TestDanger.lean`):

- *Copy by a `Δ¹`* needs only that stack-1 origins on a path are distinct, which `RB` already enforces. The old visit `(x, S·(o,i))` and the new `(xᵢ, S)` match the same occurrences: the var fan pops `(o,i')`, and `(o,i)::S` is a suffix of `(o,i')::T` exactly when `i = i'` and `S` is a suffix of `T`, because `o ∉ T`.
- *Copy by a `Δ⁰`* inserts `(o,i)` just above the snapshot `S` of every path through the body. Suffix lookups survive this provided no path inside the body pops below `S`.
  - In general that is **false**: pops below the innermost binder's snapshot occur on 10 of 16 families and 2 of 60 random terms. These are paths that leave `λz`'s body for an outer variable whose binder was copied earlier.
  - For a `λ` that currently faces a `Δ⁰` it **always holds**: `Δ⁰ ⋈ λ` copies occur in every family and in 14 of 60 random terms, and no violation was seen on any of the 216 terms.
  - So the SL₂ analogue of `d0_balanced_lam` must single out the `λ`s that a `Δ⁰` can reach. That is a ghost depth on `λ`/`@` nodes, as `dp` in `EAL1State`, presumably justified by EAL typing.

**The binder invariant, with ghost box depth** (harness `sl2c/Main.lean`, compiled). The generator records the box depth of every `λ`/`@` (`dump_dp.py`). Contraction fans take the depth of their binder, copies inherit the depth of what they copy, and `Δ¹`/selectors have depth 1. On 720 random depth-1 terms plus 18 depth-marked families, at every intermediate net:

| Check | Result |
| :--- | :--- |
| Copiers (`Δ⁰`, `Δ¹`, `Sᵢ`) face only depth-1 `λ`/`@`; a depth-1 (atom) `Δ⁰` never faces a `λ`/`@` | holds |
| The `@` and `λ` of a β redex have the same depth | holds |
| A depth-1 binder's variable lookups are exact (snapshot = current stack) | holds |
| *Freeze:* after a path enters any depth-0 node, it never pops below the stack it had there | holds |
| *Seal:* after a path enters any depth-0 node, it never looks up a depth-1 binder visited before that point | holds |
| Depth-1 bodies never pop below their snapshot | fails (2 of 120) |
| Depth-0 lookups are exact | fails (24 of 120) |

Freeze and seal subsume `d0_balanced_lam` and `d0_balanced_app`, and they also give the `Δ⁰`-copy condition, because a copying `Δ⁰` has depth 0. All of these can be built into `RB` locally:

- `LStks` gets a frozen part and a freeze epoch. Entering a depth-0 node moves the active entries into the frozen part and increments the epoch. Pops only take active entries.
- Snapshots record the epoch (as `Stks.s0 = replicate ep true`). Suffix lookups ignore it, because epochs only grow along a path. An exact lookup for a depth-1 binder, which is a premise of `RB.lam_var`, therefore fails across a freeze. That is the seal.

Then every gadget transfer carries the invariant for free, as long as its stacks are equal. Two rules drop a freeze: `Δ⁰` garbage (the `Δ⁰` becomes a wire) and β (the `@`/`λ` disappear). They need a monotonicity lemma: a derivation with a more frozen stack gives one with a less frozen stack. What remains as a separate invariant is the typing part (the first two rows), which is local to each rule.

**Correction.** Copying by a `Δ⁰` must give the new `Δ¹`s a *fresh* origin, not the `Δ⁰`'s. Two `Δ⁰`s of one contraction tree share an origin, and on one of 600 terms a path crossed copies made by both.

**Executable evidence for the simulation invariants** (harnesses `TestInv.lean` and `TestOrig.lean`, not in the repository):

- *Non-β rules preserve the readback exactly.* The test replays the run one interaction at a time and compares the readback after every step. Every eager step, copy, commutation, annihilation, selector and garbage step leaves it unchanged. This holds on 60 random terms and on `iter_n I`, `B7_n` and `Ffus_n`.
- *`RB` holds at every intermediate net, with these ghost origins:*
  - Every initial `Δ⁰` gets the id of the root of its contraction tree.
  - The `Δ¹` copiers made by a copy get the copying fan's origin.
  - Commutation copies keep their own node's origin.
  - The selectors made by `Sᵢ ⋈ λ/@` and `Sᵢ ⋈ Δ⁰` get the selector's origin, and the `Δ⁰` made by `Sᵢ ⋈ Δ⁰` gets the fan's origin.
  - A `Δ¹` turned into a selector by garbage keeps its origin.

  Under this assignment no readback pop mismatches its origin and no origin repeats on stack 1. This is checked on every intermediate net of the families and of 60 random terms; a larger sample is running.

**Why `K₀` is polynomial (sketch).** Stack-0 entries are pushed only when a path enters a `Δ⁰` at an auxiliary port. Such a path runs from an occurrence of a contracted variable up its tree toward the value substituted for it. A long run of stack-0 entries is a chain `x := y`, `y := z`, …, where each link substitutes an occurrence of one contracted variable for another. Each link is created by one β-step, and each tree segment has depth at most `|t|`. So `K₀ ≤ |t| · (B + 1)`, which is polynomial because `B ≤ L`. The formal version needs a ghost "link" index on stack-0 entries.

## 6. Open questions

1. **(C2) for depth 1.** What invariant connects lazily drawn labels to an EAL₁ derivation? Untyped counterexamples to labelled SIC show it must use typing.
2. **(P3).** Can the needed-family argument of the affine-box proof be transferred to demand-driven copying with selectors?
3. **(P4).** Is there a proof that demanded commutations are `O(D_copy)` at depth 1, or a depth-1 family where they grow faster? `Ffus_n` is the only family with any.
4. **(P5).** Selector propagation through λ and application creates agents. Is the total bounded by the size of the shared structure the selector walks, and is that polynomial?
5. **Minimal core.** Answered by §5a: SL₂ is the 6-rule affine-box net plus level-0 atom fans and selectors. A proof can therefore extend the existing affine-box development rather than start over: (C2) becomes "a `Δ¹` meets a `Δ¹` only as same-level partners", and (P4)/(P5) become bounds on `Δ⁰` commutations and selector moves.
