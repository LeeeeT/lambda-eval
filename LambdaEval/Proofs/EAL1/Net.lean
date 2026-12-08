import LambdaEval.Proofs.EAL1.Defs

/-!
# Unlabeled 6-Rule Interaction Nets for `EAL₁`

Implements the pure 6-rule orthogonal unlabeled interaction net (Lamping's abstract
algorithm with a single fan level, sufficient for `EAL₁` since all contractions occur at
box depth 0):
- Nodes: `dead`, `root`, `lam`, `app`, `fan`, `era`.
- Rules:
  1. `@` — `λ` (`stepAppLam`)
  2. `Δ` — `Δ` (`stepFanFan`)
  3. `Δ` — `λ` (`stepFanLam`)
  4. `Δ` — `@` (`stepFanApp`)
  5. `ε` — `λ`/`@`/`Δ` (`stepEraNode`)
  6. `ε` — `ε` (`stepEraEra`)
- Translation `termToNet : Term → Net` (no type annotations required).
- Needed (head-spine) redex finder `findRedex`, driver `evalNet`, and `readback`.
-/

namespace LambdaEval
namespace EAL1

/-- Unique identifier of a node in a `Net`. -/
abbrev NodeId := Nat

/-- The three ports of an interaction-net node:
- `lam`: `prin` = root, `aux1` = bound var, `aux2` = body
- `app`: `prin` = function, `aux1` = result, `aux2` = argument
- `fan`: `prin` = shared term, `aux1` = branch 0 (false), `aux2` = branch 1 (true)
- `era`: `prin` = erased wire (`aux1`, `aux2` inactive)
- `root`: `prin` = root wire (`aux1`, `aux2` inactive) -/
inductive Port where
  | prin
  | aux1
  | aux2
  deriving DecidableEq, Repr

/-- Node kinds in the unlabeled interaction net. -/
inductive NodeKind where
  | dead
  | root
  | lam
  | app
  | fan
  | era
  deriving DecidableEq, Repr

/-- Which ports are active for a given `NodeKind`. -/
def NodeKind.hasPort : NodeKind → Port → Bool
  | .dead, _     => false
  | .root, .prin => true
  | .root, _     => false
  | .era,  .prin => true
  | .era,  _     => false
  | .lam,  _     => true
  | .app,  _     => true
  | .fan,  _     => true

/-- A specific port of a specific node. -/
structure Endpoint where
  node : NodeId
  port : Port
  deriving DecidableEq, Repr

/-- Default dummy endpoint (used for inactive ports or out-of-bounds). -/
def dummyEndpoint : Endpoint := ⟨0, .prin⟩

/-- A node storing its kind and the neighbor endpoint for each of its 3 ports. -/
structure Node where
  kind : NodeKind
  p0   : Endpoint := dummyEndpoint
  p1   : Endpoint := dummyEndpoint
  p2   : Endpoint := dummyEndpoint
  deriving DecidableEq, Repr

def Node.getPort (nd : Node) : Port → Endpoint
  | .prin => nd.p0
  | .aux1 => nd.p1
  | .aux2 => nd.p2

def Node.setPort (nd : Node) : Port → Endpoint → Node
  | .prin, e => { nd with p0 := e }
  | .aux1, e => { nd with p1 := e }
  | .aux2, e => { nd with p2 := e }

/-- Concrete interaction net: a flat list of nodes with node `0` designated as `.root`. -/
structure Net where
  nodes : List Node
  deriving DecidableEq, Repr

namespace Net

def size (g : Net) : Nat := g.nodes.length

def getNode (g : Net) (i : NodeId) : Node :=
  g.nodes.getD i { kind := .dead }

def kindOf (g : Net) (i : NodeId) : NodeKind :=
  (g.getNode i).kind

def get (g : Net) (e : Endpoint) : Endpoint :=
  (g.getNode e.node).getPort e.port

def setNode (g : Net) (i : NodeId) (nd : Node) : Net :=
  { nodes := g.nodes.set i nd }

def setPort (g : Net) (e : Endpoint) (target : Endpoint) : Net :=
  g.setNode e.node ((g.getNode e.node).setPort e.port target)

/-- Connect two endpoints symmetrically (`e₁ ↔ e₂`). -/
def wire (g : Net) (e₁ e₂ : Endpoint) : Net :=
  (g.setPort e₁ e₂).setPort e₂ e₁

/-- Allocate a new node of kind `k` at index `g.size`. -/
def alloc (g : Net) (k : NodeKind) : Net × NodeId :=
  ({ nodes := g.nodes ++ [{ kind := k }] }, g.nodes.length)

/-- Mark node `i` as `.dead`. -/
def kill (g : Net) (i : NodeId) : Net :=
  g.setNode i { kind := .dead }

/-- An endpoint is active in `g` if its node is in bounds and has that port. -/
def Active (g : Net) (e : Endpoint) : Prop :=
  e.node < g.nodes.length ∧ (g.kindOf e.node).hasPort e.port = true

/-- Structural well-formedness of a `Net`:
- node `0` exists and is `.root`, and no other node is `.root`,
- every active endpoint points to a distinct active endpoint whose reverse pointer
  returns to it (symmetric irreflexive involution on active endpoints). -/
structure WellFormed (g : Net) : Prop where
  root_pos : 0 < g.nodes.length
  root_kind : g.kindOf 0 = .root
  root_unique : ∀ i, i < g.nodes.length → g.kindOf i = .root → i = 0
  target_active : ∀ e, g.Active e → g.Active (g.get e)
  no_self_loop : ∀ e, g.Active e → g.get e ≠ e
  symm : ∀ e, g.Active e → g.get (g.get e) = e

/-! ### Generic Graph-Splicing Primitives -/

/-- Follow internal hops among the 4 boundary ports `{p1, p2, q1, q2}` of an annihilating
pair (`p1 ↔ q1`, `p2 ↔ q2`) to find the external endpoint that `e` should connect to.
Returns `none` if `e` lies on a closed internal loop. -/
def resolvePartner (g : Net) (p1 p2 q1 q2 : Endpoint) (start : Endpoint) : Option Endpoint :=
  let hop (x : Endpoint) : Option Endpoint :=
    if x = p1 then some (g.get q1)
    else if x = q1 then some (g.get p1)
    else if x = p2 then some (g.get q2)
    else if x = q2 then some (g.get p2)
    else none
  let isInternal (x : Endpoint) : Bool :=
    x == p1 || x == p2 || x == q1 || x == q2
  let e1 := g.get start
  if !isInternal e1 then some e1
  else
    match hop e1 with
    | none => none
    | some e2 =>
      if !isInternal e2 then some e2
      else
        match hop e2 with
        | none => none
        | some e3 =>
          if !isInternal e3 then some e3
          else none

/-- One step of `annihilate2`: if `x` has an external neighbor `a` and its partner
resolves to `b`, redirect `a` to `b`. -/
def connectAnnihilate (g acc : Net) (p1 p2 q1 q2 x : Endpoint) : Net :=
  let isInternal (y : Endpoint) : Bool :=
    y == p1 || y == p2 || y == q1 || y == q2
  let nbr := g.get x
  let partner := if x = p1 then q1 else if x = q1 then p1 else if x = p2 then q2 else p2
  if isInternal nbr then acc
  else
    match resolvePartner g p1 p2 q1 q2 partner with
    | some b => acc.setPort nbr b
    | none => acc

/-- Annihilate two nodes `u`, `v` (whose principal ports met), wiring `(p1 ↔ q1)` and
`(p2 ↔ q2)` while cleanly resolving any direct internal edges among `{p1, p2, q1, q2}`
(such as `I = λx. x` or `2 (2 I)`). -/
def annihilate2 (g : Net) (u v : NodeId) (p1 p2 q1 q2 : Endpoint) : Net :=
  let g0 := (g.kill u).kill v
  let g1 := connectAnnihilate g g0 p1 p2 q1 q2 p1
  let g2 := connectAnnihilate g g1 p1 p2 q1 q2 p2
  let g3 := connectAnnihilate g g2 p1 p2 q1 q2 q1
  connectAnnihilate g g3 p1 p2 q1 q2 q2

/-- One step of `splice4`: redirect boundary port `o` to replacement port `n`. -/
def connectSplice4 (g acc : Net)
    (old0 old1 old2 old3 new0 new1 new2 new3 o n : Endpoint) : Net :=
  let nbr := g.get o
  let t :=
    if nbr = old0 then new0
    else if nbr = old1 then new1
    else if nbr = old2 then new2
    else if nbr = old3 then new3
    else nbr
  let isOld := nbr == old0 || nbr == old1 || nbr == old2 || nbr == old3
  let acc1 := acc.setPort n t
  if isOld then acc1 else acc1.setPort nbr n

/-- Redirect the 4 boundary ports `[old0, old1, old2, old3]` of a commuting active pair
`(u, v)` to `[new0, new1, new2, new3]`, mapping internal edges `old_i ↔ old_j` to
`new_i ↔ new_j` and external edges `old_i ↔ ext` to `new_i ↔ ext`. -/
def splice4 (g : Net) (gNew : Net)
    (old0 old1 old2 old3 : Endpoint)
    (new0 new1 new2 new3 : Endpoint) : Net :=
  let g1 := connectSplice4 g gNew old0 old1 old2 old3 new0 new1 new2 new3 old0 new0
  let g2 := connectSplice4 g g1   old0 old1 old2 old3 new0 new1 new2 new3 old1 new1
  let g3 := connectSplice4 g g2   old0 old1 old2 old3 new0 new1 new2 new3 old2 new2
  connectSplice4 g g3 old0 old1 old2 old3 new0 new1 new2 new3 old3 new3

/-- One step of `splice2`: redirect boundary port `o` to replacement port `n`. -/
def connectSplice2 (g acc : Net) (old0 old1 new0 new1 o n : Endpoint) : Net :=
  let nbr := g.get o
  let t := if nbr = old0 then new0 else if nbr = old1 then new1 else nbr
  let isOld := nbr == old0 || nbr == old1
  let acc1 := acc.setPort n t
  if isOld then acc1 else acc1.setPort nbr n

/-- Redirect the 2 auxiliary ports `[old0, old1]` of an erased node to `[new0, new1]`. -/
def splice2 (g : Net) (gNew : Net) (old0 old1 new0 new1 : Endpoint) : Net :=
  let g1 := connectSplice2 g gNew old0 old1 new0 new1 old0 new0
  connectSplice2 g g1 old0 old1 new0 new1 old1 new1

/-! ### The 6 Interaction Net Rewrite Rules -/

/-- Rule 1 (`@` — `λ`): `a` is `.app`, `l` is `.lam`, `prin(a) ↔ prin(l)`.
Connects `res(a) ↔ body(l)` (`aux1(a) ↔ aux2(l)`) and `arg(a) ↔ var(l)` (`aux2(a) ↔ aux1(l)`). -/
def stepAppLam (g : Net) (a l : NodeId) : Net :=
  annihilate2 g a l ⟨a, .aux1⟩ ⟨a, .aux2⟩ ⟨l, .aux2⟩ ⟨l, .aux1⟩

/-- Rule 2 (`Δ` — `Δ`): `f₁`, `f₂` are `.fan`, `prin(f₁) ↔ prin(f₂)`.
Connects `aux1(f₁) ↔ aux1(f₂)` and `aux2(f₁) ↔ aux2(f₂)`. -/
def stepFanFan (g : Net) (f₁ f₂ : NodeId) : Net :=
  annihilate2 g f₁ f₂ ⟨f₁, .aux1⟩ ⟨f₁, .aux2⟩ ⟨f₂, .aux1⟩ ⟨f₂, .aux2⟩

/-- Rule 3 (`Δ` — `λ`): `f` is `.fan`, `l` is `.lam`, `prin(f) ↔ prin(l)`.
Creates `l₁, l₂ : .lam` and `dv, db : .fan`. -/
def stepFanLam (g : Net) (f l : NodeId) : Net :=
  let g0 := (g.kill f).kill l
  let (g1, l₁) := g0.alloc .lam
  let (g2, l₂) := g1.alloc .lam
  let (g3, dv) := g2.alloc .fan
  let (g4, db) := g3.alloc .fan
  -- Internal wiring of the 4 new nodes:
  -- var(l₁) ↔ aux1(dv), var(l₂) ↔ aux2(dv), body(l₁) ↔ aux1(db), body(l₂) ↔ aux2(db)
  let g5 := ((((g4.wire ⟨l₁, .aux1⟩ ⟨dv, .aux1⟩).wire ⟨l₂, .aux1⟩ ⟨dv, .aux2⟩).wire
    ⟨l₁, .aux2⟩ ⟨db, .aux1⟩).wire ⟨l₂, .aux2⟩ ⟨db, .aux2⟩)
  splice4 g g5
    ⟨f, .aux1⟩ ⟨f, .aux2⟩ ⟨l, .aux1⟩ ⟨l, .aux2⟩
    ⟨l₁, .prin⟩ ⟨l₂, .prin⟩ ⟨dv, .prin⟩ ⟨db, .prin⟩

/-- Rule 4 (`Δ` — `@`): `f` is `.fan`, `a` is `.app`, `prin(f) ↔ prin(a)`.
Creates `a₁, a₂ : .app` and `dr, da : .fan`. -/
def stepFanApp (g : Net) (f a : NodeId) : Net :=
  let g0 := (g.kill f).kill a
  let (g1, a₁) := g0.alloc .app
  let (g2, a₂) := g1.alloc .app
  let (g3, dr) := g2.alloc .fan
  let (g4, da) := g3.alloc .fan
  -- Internal wiring:
  -- res(a₁) ↔ aux1(dr), res(a₂) ↔ aux2(dr), arg(a₁) ↔ aux1(da), arg(a₂) ↔ aux2(da)
  let g5 := ((((g4.wire ⟨a₁, .aux1⟩ ⟨dr, .aux1⟩).wire ⟨a₂, .aux1⟩ ⟨dr, .aux2⟩).wire
    ⟨a₁, .aux2⟩ ⟨da, .aux1⟩).wire ⟨a₂, .aux2⟩ ⟨da, .aux2⟩)
  splice4 g g5
    ⟨f, .aux1⟩ ⟨f, .aux2⟩ ⟨a, .aux1⟩ ⟨a, .aux2⟩
    ⟨a₁, .prin⟩ ⟨a₂, .prin⟩ ⟨dr, .prin⟩ ⟨da, .prin⟩

/-- Rule 5 (`ε` — `λ`/`@`/`Δ`): `e` is `.era`, `u` is a 3-port node, `prin(e) ↔ prin(u)`. -/
def stepEraNode (g : Net) (e u : NodeId) : Net :=
  let g0 := (g.kill e).kill u
  let (g1, e₁) := g0.alloc .era
  let (g2, e₂) := g1.alloc .era
  splice2 g g2 ⟨u, .aux1⟩ ⟨u, .aux2⟩ ⟨e₁, .prin⟩ ⟨e₂, .prin⟩

/-- Rule 6 (`ε` — `ε`): `e₁`, `e₂` are `.era`, `prin(e₁) ↔ prin(e₂)`. -/
def stepEraEra (g : Net) (e₁ e₂ : NodeId) : Net :=
  (g.kill e₁).kill e₂

/-- Dispatch one interaction step on an active pair `(u, v)` connected `prin ↔ prin`. -/
def stepPair (g : Net) (u v : NodeId) : Option Net :=
  match g.kindOf u, g.kindOf v with
  | .app, .lam => some (stepAppLam g u v)
  | .lam, .app => some (stepAppLam g v u)
  | .fan, .fan => some (stepFanFan g u v)
  | .fan, .lam => some (stepFanLam g u v)
  | .lam, .fan => some (stepFanLam g v u)
  | .fan, .app => some (stepFanApp g u v)
  | .app, .fan => some (stepFanApp g v u)
  | .era, .lam => some (stepEraNode g u v)
  | .lam, .era => some (stepEraNode g v u)
  | .era, .app => some (stepEraNode g u v)
  | .app, .era => some (stepEraNode g v u)
  | .era, .fan => some (stepEraNode g u v)
  | .fan, .era => some (stepEraNode g v u)
  | .era, .era => some (stepEraEra g u v)
  | _, _       => none

/-- Is `(u, v)` an active (interacting) principal-to-principal pair in `g`? -/
def isActivePair (g : Net) (u v : NodeId) : Bool :=
  u != v &&
  g.get ⟨u, .prin⟩ == ⟨v, .prin⟩ &&
  g.get ⟨v, .prin⟩ == ⟨u, .prin⟩ &&
  (g.stepPair u v).isSome

/-! ### Translation from Closed `Term` to `Net` -/

/-- Connect `src` (`var(lam)`) to a list of variable-occurrence endpoints using
`.era` (0 occurrences), direct wire (1 occurrence), or a tree of `.fan` nodes (`≥ 2`). -/
def wireFanTree (g : Net) (src : Endpoint) : List Endpoint → Net
  | []      =>
    let (g1, e) := g.alloc .era
    g1.wire src ⟨e, .prin⟩
  | [p]     => g.wire src p
  | p :: ps =>
    let (g1, f) := g.alloc .fan
    let g2 := (g1.wire src ⟨f, .prin⟩).wire ⟨f, .aux1⟩ p
    wireFanTree g2 ⟨f, .aux2⟩ ps

/-- Append `p` to the `n`-th slot of `occs`. -/
def addOcc (n : Nat) (p : Endpoint) : List (List Endpoint) → List (List Endpoint)
  | [] => []
  | xs :: rest =>
    match n with
    | 0     => (p :: xs) :: rest
    | k + 1 => xs :: addOcc k p rest

/-- Build a λ-term connected to `parent`, collecting variable-occurrence endpoints per binder. -/
def buildTerm (g : Net) (parent : Endpoint) :
    Term → List (List Endpoint) → Net × List (List Endpoint)
  | .var n, occs => (g, addOcc n parent occs)
  | .lam b, occs =>
    let (g1, l) := g.alloc .lam
    let g2 := g1.wire parent ⟨l, .prin⟩
    let (g3, occs1) := buildTerm g2 ⟨l, .aux2⟩ b ([] :: occs)
    match occs1 with
    | varOccs :: occs2 => (wireFanTree g3 ⟨l, .aux1⟩ varOccs, occs2)
    | [] => (g3, [])
  | .app f a, occs =>
    let (g1, ap) := g.alloc .app
    let g2 := g1.wire parent ⟨ap, .aux1⟩
    let (g3, occs1) := buildTerm g2 ⟨ap, .prin⟩ f occs
    buildTerm g3 ⟨ap, .aux2⟩ a occs1

/-- Translate a closed λ-term `t` into its unlabeled interaction net (node `0` is `.root`). -/
def termToNet (t : Term) : Net :=
  let g0 : Net := { nodes := [{ kind := .root }] }
  (buildTerm g0 ⟨0, .prin⟩ t []).1

/-! ### Needed (Head-Spine) Redex Search, Reduction Driver, and Readback -/

/-- Find the leftmost-outermost needed active pair reachable from endpoint `e` with fan
branch stack `bs`, using `fuel` to guarantee termination on arbitrary nets. -/
def findRedexAux (g : Net) : Nat → Endpoint → List Bool → Option (NodeId × NodeId)
  | 0, _, _ => none
  | fuel + 1, e, bs =>
    match g.kindOf e.node, e.port with
    | .lam, .prin =>
      -- Enter body of λ
      findRedexAux g fuel (g.get ⟨e.node, .aux2⟩) bs
    | .lam, .aux1 =>
      -- Reached a bound variable (normal neutral head)
      none
    | .app, .aux1 =>
      -- Arrived at result of `@`: check if `fn(@)` forms an active pair, else search `fn` then `arg`
      let fn := g.get ⟨e.node, .prin⟩
      if fn.port == .prin && g.isActivePair e.node fn.node then
        some (e.node, fn.node)
      else
        match findRedexAux g fuel fn bs with
        | some pair => some pair
        | none => findRedexAux g fuel (g.get ⟨e.node, .aux2⟩) bs
    | .fan, .aux1 =>
      let pr := g.get ⟨e.node, .prin⟩
      if pr.port == .prin && g.isActivePair e.node pr.node then
        some (e.node, pr.node)
      else
        findRedexAux g fuel pr (false :: bs)
    | .fan, .aux2 =>
      let pr := g.get ⟨e.node, .prin⟩
      if pr.port == .prin && g.isActivePair e.node pr.node then
        some (e.node, pr.node)
      else
        findRedexAux g fuel pr (true :: bs)
    | .fan, .prin =>
      -- Pop branch from stack
      match bs with
      | false :: bs' => findRedexAux g fuel (g.get ⟨e.node, .aux1⟩) bs'
      | true  :: bs' => findRedexAux g fuel (g.get ⟨e.node, .aux2⟩) bs'
      | [] => none
    | _, _ => none

/-- Find the next needed active pair from `.root`. -/
def findRedex (g : Net) (walkFuel : Nat) : Option (NodeId × NodeId) :=
  findRedexAux g walkFuel (g.get ⟨0, .prin⟩) []

/-- Perform up to `steps` needed reduction steps on `g`. -/
def reduceNeeded (g : Net) : Nat → Nat → Net
  | 0, _ => g
  | steps + 1, walkFuel =>
    match findRedex g walkFuel with
    | none => g
    | some (u, v) =>
      match g.stepPair u v with
      | none => g
      | some g' => reduceNeeded g' steps walkFuel

/-- Look up the innermost enclosing binder `(l, bsLam)` matching `lamId` with exact stack `bs`. -/
def lookupBinderExact (lamId : NodeId) (bs : List Bool) : List (NodeId × List Bool) → Nat → Option Nat
  | [], _ => none
  | (l, bsLam) :: rest, idx =>
    if l == lamId && bsLam == bs then some idx
    else lookupBinderExact lamId bs rest (idx + 1)

/-- Look up the innermost enclosing binder `(l, bsLam)` matching `lamId` with `bsLam` a suffix of `bs`. -/
def lookupBinderSuffix (lamId : NodeId) (bs : List Bool) : List (NodeId × List Bool) → Nat → Option Nat
  | [], _ => none
  | (l, bsLam) :: rest, idx =>
    if l == lamId && bsLam.isSuffixOf bs then some idx
    else lookupBinderSuffix lamId bs rest (idx + 1)

/-- Look up the de Bruijn index of binder `(lamId, bs)` in the binder stack:
prefers an exact stack match (for shared depth-1 binders), falling back to a suffix match
(for depth-0 binders whose variable is used inside a depth-1 box). -/
def lookupBinder (lamId : NodeId) (bs : List Bool) (binders : List (NodeId × List Bool))
    (idx : Nat) : Option Nat :=
  match lookupBinderExact lamId bs binders idx with
  | some k => some k
  | none => lookupBinderSuffix lamId bs binders idx

/-- Read back a λ-term from endpoint `e` with fan branch stack `bs` and binder stack `binders`. -/
def readbackAux (g : Net) :
    Nat → Endpoint → List Bool → List (NodeId × List Bool) → Option Term
  | 0, _, _, _ => none
  | fuel + 1, e, bs, binders =>
    match g.kindOf e.node, e.port with
    | .lam, .prin =>
      match readbackAux g fuel (g.get ⟨e.node, .aux2⟩) bs ((e.node, bs) :: binders) with
      | some body => some (.lam body)
      | none => none
    | .lam, .aux1 =>
      match lookupBinder e.node bs binders 0 with
      | some idx => some (.var idx)
      | none => none
    | .app, .aux1 =>
      match readbackAux g fuel (g.get ⟨e.node, .prin⟩) bs binders with
      | some f =>
        match readbackAux g fuel (g.get ⟨e.node, .aux2⟩) bs binders with
        | some a => some (.app f a)
        | none => none
      | none => none
    | .fan, .aux1 =>
      readbackAux g fuel (g.get ⟨e.node, .prin⟩) (false :: bs) binders
    | .fan, .aux2 =>
      readbackAux g fuel (g.get ⟨e.node, .prin⟩) (true :: bs) binders
    | .fan, .prin =>
      match bs with
      | false :: bs' => readbackAux g fuel (g.get ⟨e.node, .aux1⟩) bs' binders
      | true  :: bs' => readbackAux g fuel (g.get ⟨e.node, .aux2⟩) bs' binders
      | [] => none
    | _, _ => none

/-- Read back the λ-term represented by `g` from node `0` (`.root`). -/
def readback (g : Net) (fuel : Nat) : Option Term :=
  readbackAux g fuel (g.get ⟨0, .prin⟩) [] []

/-- End-to-end fuel-bounded evaluator on `Term`. -/
def evalTerm (t : Term) (steps walkFuel rbFuel : Nat) : Option Term :=
  let g := termToNet t
  let g' := reduceNeeded g steps walkFuel
  readback g' rbFuel

end Net

end EAL1
end LambdaEval
