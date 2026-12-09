import LambdaEval.Proofs.TM.Exec

/-!
# The Strong Closure Machine as a `FlatRAM` Program

Memory layout: cell `0` holds `0`; cells `1 … |t.encode|` hold the input bits (codes are
pointers into them); the heap follows, one 4-cell record per environment entry:
`[kind, a, b, next]` with kind `0` for a level (`a` = level) and `1` for a closure
(`a` = code pointer, `b` = environment pointer). Environment pointer `0` is the empty list.

Stack `0` holds argument closures as `env :: code :: …` (top first): the current argument
stack, then the pending arguments of every dump frame. Stack `1` holds the dump frames'
descriptors as `count :: depth :: …`.
-/

namespace LambdaEval
namespace LO
namespace RAM

open TM

abbrev NR : Nat := 15
abbrev NS : Nat := 2

abbrev Prog := Stmt NR NS

/-- Loop flag: `1` while running. -/
abbrev rRUN : Fin NR := 0
/-- Mode: `1` for `eval`, `0` for `cont`. -/
abbrev rMODE : Fin NR := 1
/-- Code pointer. -/
abbrev rC : Fin NR := 2
/-- Environment pointer. -/
abbrev rE : Fin NR := 3
/-- Binder depth `k`. -/
abbrev rK : Fin NR := 4
/-- Length of the current argument stack. -/
abbrev rN : Fin NR := 5
/-- Heap pointer: always the memory length. -/
abbrev rHP : Fin NR := 6
abbrev t0 : Fin NR := 7
abbrev t1 : Fin NR := 8
abbrev t2 : Fin NR := 9
abbrev t3 : Fin NR := 10
abbrev t4 : Fin NR := 11
abbrev t5 : Fin NR := 12
abbrev t6 : Fin NR := 13
abbrev t7 : Fin NR := 14

abbrev sArgs : Fin NS := 0
abbrev sDump : Fin NS := 1

open Stmt

/-- `r := r + 1` -/
abbrev inc (r : Fin NR) : Prog := .single (.inc r)
abbrev dec (r : Fin NR) : Prog := .single (.dec r)
abbrev clr (r : Fin NR) : Prog := .single (.clear r)
abbrev mov (d s : Fin NR) : Prog := .single (.mov d s)
abbrev load (d a : Fin NR) : Prog := .single (.load d a)
abbrev store (a v : Fin NR) : Prog := .single (.store a v)
abbrev push (s : Fin NS) (r : Fin NR) : Prog := .single (.stkPush s r)
abbrev pop (s : Fin NS) (d ok : Fin NR) : Prog := .single (.stkPop s d ok)
abbrev out (b : Bool) : Prog := .single (.outPush b)
abbrev one (r : Fin NR) : Prog := .seq (clr r) (inc r)

/-- Copy the input bits to cells `1 …`, leaving `rHP` = memory length. -/
def copyIn : Prog :=
  seqs [clr t1, clr t2, store t2 t1, one rHP, one t0,
    .whilePos t0 (.seq (pop0 t1 t0) (.ifZero t0 .nop (.seq (store rHP t1) (inc rHP))))]
where pop0 (b ok : Fin NR) : Prog := .single (.inPop b ok)

/-- One iteration of `skip`: consume one constructor tag, adjusting the pending count `t3`. -/
def skipBody : Prog :=
  seqs [load t4 t2, inc t2,
    .ifZero t4
      (seqs [load t4 t2, inc t2,
        .ifZero t4
          (seqs [load t4 t2, inc t2, .whilePos t4 (.seq (load t4 t2) (inc t2)), dec t3])
          .nop])
      (inc t3)]

/-- Advance `t2` past one encoded term (uses `t3`, `t4`). -/
def skip : Prog := .seq (one t3) (.whilePos t3 skipBody)

/-- Allocate the record `[t0, a, b, rE]` and point `rE` at it (uses `t7`). -/
def alloc (a b : Fin NR) : Prog :=
  seqs [mov t7 rHP, store rHP t0, inc rHP, store rHP a, inc rHP, store rHP b, inc rHP,
    store rHP rE, inc rHP, mov rE t7]

/-- Application: push the argument closure, descend into the function. -/
def appStep : Prog :=
  seqs [inc rC, mov t2 rC, skip, push sArgs t2, push sArgs rE, inc rN]

/-- Abstraction: β-step if the stack is nonempty, otherwise go under the binder. -/
def lamStep : Prog :=
  seqs [inc rC, inc rC,
    .ifZero rN
      (seqs [out false, out true, clr t0, clr t1, alloc rK t1, inc rK])
      (seqs [pop sArgs t5 t6, pop sArgs t4 t6, one t0, alloc t4 t5, dec rN])]

/-- Emit `1^N 0 0 1^x 0` for head variable `x` (in `t3`) and push the frame `(N, K)`. -/
def headStep : Prog :=
  seqs [mov t6 rN, .whilePos t6 (.seq (out true) (dec t6)), out false, out false,
    .whilePos t3 (.seq (out true) (dec t3)), out false,
    push sDump rK, push sDump rN, clr rN, clr rMODE]

/-- `t6 := 1` if `t3 ≠ 0` and `t5 ≠ 0`, else `0`. -/
def guard : Prog :=
  .seq (clr t6) (.ifZero t3 .nop (.ifZero t5 .nop (one t6)))

/-- One step of the environment walk: follow `next`, count `t3` down, recompute the guard. -/
def walkBody : Prog :=
  seqs [mov t7 t5, inc t7, inc t7, inc t7, load t5 t7, dec t3, guard]

/-- Read the de Bruijn index of the variable at `rC` into `t3` (uses `t2`, `t4`). -/
def readIdx : Prog :=
  seqs [mov t2 rC, inc t2, inc t2, clr t3, load t4 t2, inc t2,
    .whilePos t4 (seqs [inc t3, load t4 t2, inc t2])]

/-- Free variable: `x = t3 + K`. -/
def headFree : Prog := seqs [mov t0 rK, .whilePos t0 (.seq (inc t3) (dec t0)), headStep]

/-- After the walk: `t5 = 0` means free; else a level (emit) or a closure (jump into it). -/
def varLookup : Prog :=
  .ifZero t5
    headFree
    (seqs [load t6 t5,
      .ifZero t6
        (seqs [mov t7 t5, inc t7, load t6 t7, mov t3 rK, dec t3,
          .whilePos t6 (.seq (dec t3) (dec t6)), headStep])
        (seqs [mov t7 t5, inc t7, load rC t7, inc t7, load rE t7])])

/-- Variable: read the index into `t3`, walk the environment, then look up or emit. -/
def varStep : Prog :=
  seqs [readIdx, mov t5 rE, guard, .whilePos t6 walkBody, varLookup]

/-- One `eval` step, dispatching on the code's first bits. -/
def evalStep : Prog :=
  seqs [load t0 rC,
    .ifZero t0
      (seqs [mov t1 rC, inc t1, load t0 t1, .ifZero t0 varStep lamStep])
      appStep]

/-- One `cont` step: take the next pending argument, drop an exhausted frame, or halt. -/
def contStep : Prog :=
  seqs [pop sDump t0 t1,
    .ifZero t1
      (clr rRUN)
      (seqs [pop sDump t2 t1,
        .ifZero t0
          .nop
          (seqs [dec t0, push sDump t2, push sDump t0, mov rK t2, pop sArgs rE t1,
            pop sArgs rC t1, clr rN, one rMODE])])]

/-- The whole program: copy the input, initialize, run the machine loop. -/
def program : Prog :=
  seqs [copyIn, one rC, clr rE, clr rK, clr rN, one rMODE, one rRUN,
    .whilePos rRUN (.ifZero rMODE contStep evalStep)]

end RAM
end LO
end LambdaEval
