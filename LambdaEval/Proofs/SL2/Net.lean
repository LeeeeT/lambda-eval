import LambdaEval.Defs.Syntax
import Mathlib.Logic.Function.Basic

/-!
# SL₂: Two-Level Selector Nets for Standard Box Depth 1

A Lamping-style interaction net with two fan levels and unary selectors
(see `docs/EAL1_SIC_THEORY.md`, §5a):

- `fan false` (`Δ⁰`): a contraction that has not copied a `λ`/`@`; it commutes with every fan.
  At depth 1 these are the contractions of `!`-typed variables inside boxes (atoms).
- `fan true` (`Δ¹`): a copier; two copiers annihilate.
- `sel b` (`S_b`): a copier whose branch `!b` is dead; ports `prin` and `aux1` (branch `b`).

Erasure, selector and garbage rules fire eagerly (lowest node first); all other rules fire only
when the head-spine walk `findRedex` reaches them.

Nets are stored as functions (`kind : NodeId → Kind`, `link : Endpoint → Endpoint`), which keeps
update lemmas trivial; nodes `≥ size` are unallocated. Every rule is an instance of the generic
`replace` (kill some nodes, allocate new ones, wire them internally, and map each boundary port of
a killed node to one new port), possibly followed by `elimWire` on new `wire` nodes. Rules that
connect two old ports directly (β, annihilation, selection) go through such transparent wires.
-/

namespace LambdaEval
namespace SL2

abbrev NodeId := Nat

inductive Port where
  | prin | aux1 | aux2
  deriving DecidableEq, Repr, Inhabited

inductive Kind where
  | dead | root | lam | app
  | fan (lvl : Bool)
  | sel (b : Bool)
  | era
  | wire
  deriving DecidableEq, Repr, Inhabited

/-- Which ports a node of a given kind has. -/
def Kind.hasPort : Kind → Port → Bool
  | .dead, _ => false
  | .root, .prin => true
  | .root, _ => false
  | .era, .prin => true
  | .era, _ => false
  | .wire, .aux2 => false
  | .wire, _ => true
  | .sel _, .aux2 => false
  | .sel _, _ => true
  | .lam, _ => true
  | .app, _ => true
  | .fan _, _ => true

structure Endpoint where
  node : NodeId
  port : Port
  deriving DecidableEq, Repr, Inhabited

def P (i : NodeId) : Endpoint := ⟨i, .prin⟩
def A1 (i : NodeId) : Endpoint := ⟨i, .aux1⟩
def A2 (i : NodeId) : Endpoint := ⟨i, .aux2⟩
/-- Branch `b` of a fan: `aux1` for `false`, `aux2` for `true`. -/
def branch (i : NodeId) (b : Bool) : Endpoint := if b then A2 i else A1 i

structure Net where
  kind : NodeId → Kind
  link : Endpoint → Endpoint
  size : Nat

namespace Net

def get (g : Net) (e : Endpoint) : Endpoint := g.link e
def kindOf (g : Net) (i : NodeId) : Kind := g.kind i

def setPort (g : Net) (e t : Endpoint) : Net :=
  { g with link := Function.update g.link e t }

def wire (g : Net) (a b : Endpoint) : Net := (g.setPort a b).setPort b a

def kill (g : Net) (i : NodeId) : Net :=
  { g with kind := Function.update g.kind i .dead }

/-- Allocate a node of kind `k` at index `g.size`. -/
def push (g : Net) (k : Kind) : Net :=
  { g with kind := Function.update g.kind g.size k, size := g.size + 1 }

/-- An endpoint is active if its node is allocated and has that port. -/
def Active (g : Net) (e : Endpoint) : Prop :=
  e.node < g.size ∧ (g.kind e.node).hasPort e.port = true

/-- Structural well-formedness: node `0` is the unique root, unallocated nodes are dead, and
`link` is a fixed-point-free involution on active endpoints. -/
structure WellFormed (g : Net) : Prop where
  root_pos : 0 < g.size
  root_kind : g.kind 0 = .root
  root_unique : ∀ i, g.kind i = .root → i = 0
  dead_above : ∀ i, g.size ≤ i → g.kind i = .dead
  target_active : ∀ e, g.Active e → g.Active (g.get e)
  no_self_loop : ∀ e, g.Active e → g.get e ≠ e
  symm : ∀ e, g.Active e → g.get (g.get e) = e

/-! ## Generic rewrite primitives -/

def lookupB : List (Endpoint × Endpoint) → Endpoint → Option Endpoint
  | [], _ => none
  | (o, n) :: rest, x => if o = x then some n else lookupB rest x

/-- Partner of `e` among the internal wires (in either direction). -/
def lookupI : List (Endpoint × Endpoint) → Endpoint → Option Endpoint
  | [], _ => none
  | (a, b) :: rest, e => if a = e then some b else if b = e then some a else lookupI rest e

/-- The boundary port mapped to new port `m`. -/
def revB : List (Endpoint × Endpoint) → Endpoint → Option Endpoint
  | [], _ => none
  | (o, n) :: rest, m => if n = m then some o else revB rest m

/-- Where an old neighbour `y` ends up: its image if it is a boundary port, else itself. -/
def imgB (bm : List (Endpoint × Endpoint)) (y : Endpoint) : Endpoint :=
  (lookupB bm y).getD y

/-- Kill `dead`, allocate `newKinds` (numbered from `g.size`), add `internal` wires between new
ports, and map every boundary port `o` of a killed node to the new port `bm[o]`.
Defined by the resulting `kind`/`link` functions. -/
def replace (g : Net) (dead : List NodeId) (newKinds : List Kind)
    (internal : List (Endpoint × Endpoint)) (bm : List (Endpoint × Endpoint)) : Net where
  kind i :=
    if i ∈ dead then .dead
    else if g.size ≤ i then newKinds.getD (i - g.size) .dead
    else g.kind i
  link e :=
    if g.size ≤ e.node then
      match lookupI internal e with
      | some m => m
      | none =>
        match revB bm e with
        | some o => imgB bm (g.get o)
        | none => g.get e
    else imgB bm (g.get e)
  size := g.size + newKinds.length

/-- Remove the transparent wire node `w`, connecting its two neighbours. -/
def elimWire (g : Net) (w : NodeId) : Net :=
  let a := g.get (P w)
  let b := g.get (A1 w)
  { kind := Function.update g.kind w .dead
    link := fun e => if a = A1 w then g.link e else if e = a then b else if e = b then a else g.link e
    size := g.size }

/-! ## Interaction rules -/

/-- `@ ⋈ λ`: result to body, argument to variable. -/
def stepBeta (g : Net) (a l : NodeId) : Net :=
  let n := g.size
  ((g.replace [a, l] [.wire, .wire] []
    [(A1 a, P n), (A2 l, A1 n), (A2 a, P (n+1)), (A1 l, A1 (n+1))]).elimWire n).elimWire (n+1)

/-- `Δᶜ ⋈ λ` / `Δᶜ ⋈ @`: two copies of `x`, copiers `Δ¹` on its auxiliary ports. -/
def stepCopy (g : Net) (f x : NodeId) : Net :=
  let n := g.size
  let k := g.kind x
  g.replace [f, x] [k, k, .fan true, .fan true]
    [(A1 n, A1 (n+2)), (A1 (n+1), A2 (n+2)), (A2 n, A1 (n+3)), (A2 (n+1), A2 (n+3))]
    [(A1 f, P n), (A2 f, P (n+1)), (A1 x, P (n+2)), (A2 x, P (n+3))]

/-- `Δ¹ ⋈ Δ¹`: annihilate. -/
def stepAnn (g : Net) (f h : NodeId) : Net :=
  let n := g.size
  ((g.replace [f, h] [.wire, .wire] []
    [(A1 f, P n), (A1 h, A1 n), (A2 f, P (n+1)), (A2 h, A1 (n+1))]).elimWire n).elimWire (n+1)

/-- `Δ⁰ ⋈ Δᶜ`: commute; each copy keeps its level. -/
def stepComm (g : Net) (f h : NodeId) : Net :=
  let n := g.size
  let kf := g.kind f
  let kh := g.kind h
  g.replace [f, h] [kf, kf, kh, kh]
    [(A1 (n+2), A1 n), (A2 (n+2), A1 (n+1)), (A1 (n+3), A2 n), (A2 (n+3), A2 (n+1))]
    [(A1 f, P (n+2)), (A2 f, P (n+3)), (A1 h, P n), (A2 h, P (n+1))]

/-- `ε ⋈ x`: erasers on the auxiliary ports of `x`. -/
def stepErase (g : Net) (e x : NodeId) : Net :=
  let n := g.size
  match g.kind x with
  | .lam | .app | .fan _ => g.replace [e, x] [.era, .era] [] [(A1 x, P n), (A2 x, P (n+1))]
  | .sel _ | .wire => g.replace [e, x] [.era] [] [(A1 x, P n)]
  | _ => g.replace [e, x] [] [] []

/-- `S_b ⋈ λ` / `S_b ⋈ @`: one copy of `x`, with `S_b` on its auxiliary ports. -/
def stepSelCopy (g : Net) (s x : NodeId) (b : Bool) : Net :=
  let n := g.size
  let k := g.kind x
  g.replace [s, x] [k, .sel b, .sel b]
    [(A1 n, A1 (n+1)), (A2 n, A1 (n+2))]
    [(A1 s, P n), (A1 x, P (n+1)), (A2 x, P (n+2))]

/-- `S_b ⋈ Δ¹`: keep branch `b`, erase the other. -/
def stepSelPick (g : Net) (s f : NodeId) (b : Bool) : Net :=
  let n := g.size
  (g.replace [s, f] [.wire, .era] []
    [(A1 s, P n), (branch f b, A1 n), (branch f (!b), P (n+1))]).elimWire n

/-- `S_b ⋈ Δ⁰`: one `Δ⁰`, two `S_b`. -/
def stepSelComm (g : Net) (s f : NodeId) (b : Bool) : Net :=
  let n := g.size
  g.replace [s, f] [.fan false, .sel b, .sel b]
    [(A1 n, A1 (n+1)), (A2 n, A1 (n+2))]
    [(A1 s, P n), (A1 f, P (n+1)), (A2 f, P (n+2))]

/-- `S_b ⋈ S_c`: join the kept ports if `b = c`, erase both otherwise. -/
def stepSelSel (g : Net) (s t : NodeId) (b c : Bool) : Net :=
  let n := g.size
  if b = c then
    (g.replace [s, t] [.wire] [] [(A1 s, P n), (A1 t, A1 n)]).elimWire n
  else
    g.replace [s, t] [.era, .era] [] [(A1 s, P n), (A1 t, P (n+1))]

/-- Dispatch an interaction on the principal pair `(u, v)`; `none` if no rule applies. -/
def stepPair (g : Net) (u v : NodeId) : Option Net :=
  match g.kind u, g.kind v with
  | .app, .lam => some (stepBeta g u v)
  | .lam, .app => some (stepBeta g v u)
  | .fan _, .lam => some (stepCopy g u v)
  | .fan _, .app => some (stepCopy g u v)
  | .lam, .fan _ => some (stepCopy g v u)
  | .app, .fan _ => some (stepCopy g v u)
  | .fan true, .fan true => some (stepAnn g u v)
  | .fan _, .fan _ => some (stepComm g u v)
  | .era, .lam | .era, .app | .era, .fan _ | .era, .sel _ | .era, .era => some (stepErase g u v)
  | .lam, .era | .app, .era | .fan _, .era | .sel _, .era => some (stepErase g v u)
  | .sel b, .lam => some (stepSelCopy g u v b)
  | .sel b, .app => some (stepSelCopy g u v b)
  | .lam, .sel b => some (stepSelCopy g v u b)
  | .app, .sel b => some (stepSelCopy g v u b)
  | .sel b, .fan true => some (stepSelPick g u v b)
  | .fan true, .sel b => some (stepSelPick g v u b)
  | .sel b, .fan false => some (stepSelComm g u v b)
  | .fan false, .sel b => some (stepSelComm g v u b)
  | .sel b, .sel c => some (stepSelSel g u v b c)
  | _, _ => none

def isActivePair (g : Net) (u v : NodeId) : Bool :=
  u != v && g.get (P u) == P v && g.get (P v) == P u && (g.stepPair u v).isSome

/-! ## Garbage rules: an eraser on an auxiliary port -/

def garbage (g : Net) (e : NodeId) : Option Net :=
  let t := g.get (P e)
  let x := t.node
  let n := g.size
  if t.port = .prin ∨ x = e then none else
  match g.kind x, t.port with
  | .fan false, .aux1 => some ((g.replace [e, x] [.wire] [] [(P x, P n), (A2 x, A1 n)]).elimWire n)
  | .fan false, .aux2 => some ((g.replace [e, x] [.wire] [] [(P x, P n), (A1 x, A1 n)]).elimWire n)
  | .fan true, .aux1 => some (g.replace [e, x] [.sel true] [] [(P x, P n), (A2 x, A1 n)])
  | .fan true, .aux2 => some (g.replace [e, x] [.sel false] [] [(P x, P n), (A1 x, A1 n)])
  | .sel _, .aux1 => some (g.replace [e, x] [.era] [] [(P x, P n)])
  | .app, .aux1 => some (g.replace [e, x] [.era, .era] [] [(P x, P n), (A2 x, P (n+1))])
  | _, _ => none

def isEager : Kind → Bool
  | .era | .sel _ => true
  | _ => false

/-- The eager step at node `i`, if any: an eraser or selector interaction, else a garbage rule. -/
def eagerAt (g : Net) (i : NodeId) : Option Net :=
  if isEager (g.kind i) then
    let t := g.get (P i)
    if t.port = .prin ∧ g.isActivePair i t.node = true then g.stepPair i t.node
    else if g.kind i = .era then g.garbage i else none
  else none

/-- First eager step, at the lowest node index. -/
def eagerOnce (g : Net) : Option Net :=
  ((List.range g.size).find? fun i => (g.eagerAt i).isSome).bind g.eagerAt

/-! ## Needed walk: one branch stack per level -/

/-- Readback stacks. Stack-1 entries carry the origin of the fan or selector that pushed them, so that
binder lookups compare origins as well as branches. -/
structure Stks where
  s0 : List Bool := []
  s1 : List (Nat × Bool) := []
  deriving DecidableEq, Repr, Inhabited

def Stks.push (st : Stks) (lvl : Bool) (x : Nat × Bool) : Stks :=
  if lvl then { st with s1 := x :: st.s1 } else st

def Stks.pop (st : Stks) (lvl : Bool) : Option (Bool × Stks) :=
  if lvl then
    match st.s1 with
    | [] => none
    | x :: r => some (x.2, { st with s1 := r })
  else
    match st.s0 with
    | [] => none
    | b :: r => some (b, { st with s0 := r })

def findRedexAux (g : Net) : Nat → Endpoint → Stks → Option (NodeId × NodeId)
  | 0, _, _ => none
  | fuel + 1, e, st =>
    match g.kind e.node, e.port with
    | .lam, .prin => findRedexAux g fuel (g.get (A2 e.node)) st
    | .app, .aux1 =>
      let fn := g.get (P e.node)
      if fn.port = .prin ∧ g.isActivePair e.node fn.node = true then some (e.node, fn.node)
      else match findRedexAux g fuel fn st with
        | some r => some r
        | none => findRedexAux g fuel (g.get (A2 e.node)) st
    | .fan lvl, .aux1 =>
      let pr := g.get (P e.node)
      if pr.port = .prin ∧ g.isActivePair e.node pr.node = true then some (e.node, pr.node)
      else findRedexAux g fuel pr (st.push lvl (0, false))
    | .fan lvl, .aux2 =>
      let pr := g.get (P e.node)
      if pr.port = .prin ∧ g.isActivePair e.node pr.node = true then some (e.node, pr.node)
      else findRedexAux g fuel pr (st.push lvl (0, true))
    | .fan lvl, .prin =>
      match st.pop lvl with
      | some (b, st') => findRedexAux g fuel (g.get (branch e.node b)) st'
      | none => none
    | .sel b, .aux1 =>
      let pr := g.get (P e.node)
      if pr.port = .prin ∧ g.isActivePair e.node pr.node = true then some (e.node, pr.node)
      else findRedexAux g fuel pr (st.push true (0, b))
    | .sel b, .prin =>
      match st.pop true with
      | some (b', st') => if b' = b then findRedexAux g fuel (g.get (A1 e.node)) st' else none
      | none => none
    | _, _ => none

def findRedex (g : Net) (fuel : Nat) : Option (NodeId × NodeId) :=
  findRedexAux g fuel (g.get (P 0)) {}

/-! ## Readback -/

def lookupExact (l : NodeId) (st : Stks) : List (NodeId × Stks) → Nat → Option Nat
  | [], _ => none
  | (l', st') :: rest, i => if l' = l ∧ st' = st then some i else lookupExact l st rest (i + 1)

def lookupSuffix (l : NodeId) (st : Stks) : List (NodeId × Stks) → Nat → Option Nat
  | [], _ => none
  | (l', st') :: rest, i =>
    if l' = l ∧ st'.s0 <:+ st.s0 ∧ st'.s1 <:+ st.s1 then some i
    else lookupSuffix l st rest (i + 1)

/-- The binder of an occurrence of `l`: the most recent visit of `l` with exactly the current
stacks, or else the most recent one whose stacks are suffixes of the current ones. (On every
measured intermediate net the exact pass changes nothing, but it is what a copy preserves.) -/
def lookupBinder (l : NodeId) (st : Stks) (bs : List (NodeId × Stks)) : Option Nat :=
  match lookupExact l st bs 0 with
  | some i => some i
  | none => lookupSuffix l st bs 0

def readbackAux (g : Net) (org : NodeId → Nat) : Nat → Endpoint → Stks → List (NodeId × Stks) → Option Term
  | 0, _, _, _ => none
  | fuel + 1, e, st, bs =>
    match g.kind e.node, e.port with
    | .lam, .prin => (readbackAux g org fuel (g.get (A2 e.node)) st ((e.node, st) :: bs)).map .lam
    | .lam, .aux1 => (lookupBinder e.node st bs).map .var
    | .app, .aux1 =>
      match readbackAux g org fuel (g.get (P e.node)) st bs,
            readbackAux g org fuel (g.get (A2 e.node)) st bs with
      | some f, some a => some (.app f a)
      | _, _ => none
    | .fan lvl, .aux1 => readbackAux g org fuel (g.get (P e.node)) (st.push lvl (org e.node, false)) bs
    | .fan lvl, .aux2 => readbackAux g org fuel (g.get (P e.node)) (st.push lvl (org e.node, true)) bs
    | .fan lvl, .prin =>
      match st.pop lvl with
      | some (b, st') => readbackAux g org fuel (g.get (branch e.node b)) st' bs
      | none => none
    | .sel b, .aux1 => readbackAux g org fuel (g.get (P e.node)) (st.push true (org e.node, b)) bs
    | .sel b, .prin =>
      match st.pop true with
      | some (b', st') => if b' = b then readbackAux g org fuel (g.get (A1 e.node)) st' bs else none
      | none => none
    | _, _ => none

def readback (g : Net) (org : NodeId → Nat) (fuel : Nat) : Option Term :=
  readbackAux g org fuel (g.get (P 0)) {} []

/-! ## Translation from closed terms -/

def empty : Net := { kind := fun i => if i = 0 then .root else .dead, link := fun _ => P 0, size := 1 }

/-- Connect binder port `src` to its occurrence ports: an eraser, a wire, or a `Δ⁰` tree. -/
def wireTree (g : Net) (src : Endpoint) : List Endpoint → Net
  | [] => (g.push .era).wire src (P g.size)
  | [p] => g.wire src p
  | p :: ps =>
    let n := g.size
    wireTree (((g.push (.fan false)).wire src (P n)).wire (A1 n) p) (A2 n) ps

/-- Prepend `p` to the occurrence list of de Bruijn index `i`. -/
def addOcc (p : Endpoint) : Nat → List (List Endpoint) → List (List Endpoint)
  | _, [] => []
  | 0, xs :: rest => (p :: xs) :: rest
  | i + 1, xs :: rest => xs :: addOcc p i rest

/-- Build `t` with its result wired to `out`; `occs` collects occurrence ports per binder. -/
def build (g : Net) (out : Endpoint) (occs : List (List Endpoint)) :
    Term → Net × List (List Endpoint)
  | .var i => (g, addOcc out i occs)
  | .lam b =>
    let n := g.size
    let (g2, occs2) := build ((g.push .lam).wire out (P n)) (A2 n) ([] :: occs) b
    (wireTree g2 (A1 n) (occs2.headD []).reverse, occs2.tail)
  | .app f a =>
    let n := g.size
    let (g2, occs2) := build ((g.push .app).wire out (A1 n)) (P n) occs f
    build g2 (A2 n) occs2 a

def termToNet (t : Term) : Net := (build empty (P 0) [] t).1

/-! ## Driver -/

def eagerAll : Nat → Net → Net
  | 0, g => g
  | fuel + 1, g =>
    match g.eagerOnce with
    | none => g
    | some g' => eagerAll fuel g'

/-- `steps` rounds of (eager phase, then one needed step). Returns the final net and whether
the walk found no needed pair. -/
def run (eagerFuel walk : Nat) : Nat → Net → Net × Bool
  | 0, g => (eagerAll eagerFuel g, false)
  | steps + 1, g =>
    let g := eagerAll eagerFuel g
    match g.findRedex walk with
    | none => (g, true)
    | some (u, v) =>
      match g.stepPair u v with
      | none => (g, false)
      | some g' => run eagerFuel walk steps g'

def evalTerm (t : Term) (steps eagerFuel walk rb : Nat) : Option Term :=
  let (g, fin) := run eagerFuel walk steps (termToNet t)
  if fin then g.readback (fun _ => 0) rb else none

end Net
end SL2
end LambdaEval
