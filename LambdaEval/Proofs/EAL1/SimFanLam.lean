import LambdaEval.Proofs.EAL1.SimFanFan

/-!
# `EAL1State` is preserved by `Δ-λ` commutation (`stepFanLam`)

A `fan+` `f` (color `c`) meets a depth-1 `λ` `l`. The step allocates `l₀ = N`, `l₁ = N+1`
(copies of `l`), `dv = N+2` (`fan-`, shares the variable) and `db = N+3` (`fan+`, shares the body),
all of color `c` and depth 1.

Ghost data after the step:
- **wire labels** (`wlabFL`): the wire into copy `l_b` carries `wlab x_b ++ wlab ⟨f, prin⟩`
  (the label of the old path `x_b → f → l`); the four internal wires carry `[]`;
- **binder stacks** (`mapCB`): an entry `(l, (c, b) :: cs)` becomes `(l_b, cs)`.

The proof is a forward simulation of `LReadbackIn` derivations (the readback term `u` is
unchanged) plus a reverse simulation of `RBSub` paths (to transport the path invariants).
The only genuinely new pops (at `dv`) are controlled by `d1_exact` (strong form) and the box
confinement invariant `d1_conf`.
-/

namespace LambdaEval
namespace EAL1

open Net

/-- `omega` after unfolding the `NodeId` abbreviation (which `omega` does not see through). -/
macro "nomega" : tactic => `(tactic| ((try simp only [NodeId] at *); omega))

namespace FL

open FF (bp bp_false bp_true)

/-- Index offset of copy `b`. -/
def bn (b : Bool) : Nat := if b then 1 else 0

@[simp] theorem bn_false : bn false = 0 := rfl
@[simp] theorem bn_true : bn true = 1 := rfl

theorem bn_lt (b : Bool) : bn b < 2 := by cases b <;> decide

/-- The four boundary ports of the active pair, in `stepCommute` order. -/
def bnd (f l : NodeId) : Nat → Endpoint
  | 0 => ⟨f, .aux1⟩
  | 1 => ⟨f, .aux2⟩
  | 2 => ⟨l, .aux1⟩
  | _ => ⟨l, .aux2⟩

/-- Where an old endpoint is re-attached after the step. -/
def phiFL (N : Nat) (f l : NodeId) (x : Endpoint) : Endpoint :=
  if x = ⟨f, .aux1⟩ then ⟨N, .prin⟩
  else if x = ⟨f, .aux2⟩ then ⟨N + 1, .prin⟩
  else if x = ⟨l, .aux1⟩ then ⟨N + 2, .prin⟩
  else if x = ⟨l, .aux2⟩ then ⟨N + 3, .prin⟩
  else x

/-- Extra label appended to every wire that used to enter `f`'s auxiliary ports. -/
def extF (g : Net) (wlab : Endpoint → Label) (f : NodeId) (x : Endpoint) : Label :=
  if x = ⟨f, .aux1⟩ ∨ x = ⟨f, .aux2⟩ ∨ g.get x = ⟨f, .aux1⟩ ∨ g.get x = ⟨f, .aux2⟩ then
    wlab ⟨f, .prin⟩
  else []

/-- New wire labels. -/
def wlabFL (g : Net) (wlab : Endpoint → Label) (f l : NodeId) (e : Endpoint) : Label :=
  if e.node < g.nodes.length then wlab e ++ extF g wlab f e
  else if e.port = .prin then
    wlab (bnd f l (e.node - g.nodes.length)) ++ extF g wlab f (bnd f l (e.node - g.nodes.length))
  else []

/-- New colors: the four new nodes inherit the color of `f`. -/
def colorFL (g : Net) (color : NodeId → Nat) (f : NodeId) (i : NodeId) : Nat :=
  if i < g.nodes.length then color i else color f

/-- New colored binder stacks. -/
def mapE (N : Nat) (l : NodeId) (p : NodeId × List (Nat × Bool)) : NodeId × List (Nat × Bool) :=
  if p.1 = l then
    match p.2 with
    | (_, b) :: s => (N + bn b, s)
    | [] => p
  else p

def mapCB (N : Nat) (l : NodeId) (cb : List (NodeId × List (Nat × Bool))) :
    List (NodeId × List (Nat × Bool)) :=
  cb.map (mapE N l)

@[simp] theorem mapCB_nil (N : Nat) (l : NodeId) : mapCB N l [] = [] := rfl

@[simp] theorem mapCB_cons (N : Nat) (l : NodeId) (p) (cb : List (NodeId × List (Nat × Bool))) :
    mapCB N l (p :: cb) = mapE N l p :: mapCB N l cb := rfl

theorem mapE_ne {N : Nat} {l n : NodeId} (s : List (Nat × Bool)) (h : n ≠ l) :
    mapE N l (n, s) = (n, s) := by simp [mapE, h]

theorem mapE_l {N : Nat} {l : NodeId} (c : Nat) (b : Bool) (s : List (Nat × Bool)) :
    mapE N l (l, (c, b) :: s) = (N + bn b, s) := by simp [mapE]

/-! ### Lookups through `mapCB` -/

theorem lookup_mapCB_other {N : Nat} {l n : NodeId} (hnl : n ≠ l) (hN0 : n ≠ N) (hN1 : n ≠ N + 1) :
    ∀ cb : List (NodeId × List (Nat × Bool)), (mapCB N l cb).lookup n = cb.lookup n
  | [] => rfl
  | (m, s) :: cb => by
    by_cases hm : m = l
    · subst hm
      have hrec := lookup_mapCB_other hnl hN0 hN1 cb
      cases s with
      | nil =>
        simp only [mapCB_cons, mapE, ↓reduceIte, List.lookup]
        simp [beq_false_of_ne hnl, hrec]
      | cons hd s =>
        obtain ⟨c, b⟩ := hd
        rw [mapCB_cons, mapE_l]
        have h1 : n ≠ N + bn b := by cases b <;> simp [bn] <;> nomega
        simp only [List.lookup, beq_false_of_ne h1, beq_false_of_ne hnl, hrec]
    · rw [mapCB_cons, mapE_ne s hm]
      simp only [List.lookup]
      by_cases hnm : n = m
      · simp [hnm]
      · simp [beq_false_of_ne hnm, lookup_mapCB_other hnl hN0 hN1 cb]

theorem lookup_mapCB_l {N : Nat} {l : NodeId} {c : Nat} {b : Bool} {s : List (Nat × Bool)} :
    ∀ cb : List (NodeId × List (Nat × Bool)), (∀ p ∈ cb, p.1 < N) →
      cb.lookup l = some ((c, b) :: s) → (mapCB N l cb).lookup (N + bn b) = some s
  | [], _, h => by simp [List.lookup] at h
  | (m, t) :: cb, hlt, h => by
    have hmN : m < N := hlt (m, t) (by simp)
    by_cases hm : l = m
    · subst hm
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      subst h
      rw [mapCB_cons, mapE_l]
      simp [List.lookup]
    · simp only [List.lookup, beq_false_of_ne hm] at h
      rw [mapCB_cons, mapE_ne t (Ne.symm hm)]
      have hne : N + bn b ≠ m := by nomega
      simp only [List.lookup, beq_false_of_ne hne]
      exact lookup_mapCB_l cb (fun p hp => hlt p (by simp [hp])) h

/-- Erased binder stacks: exact lookups for a `λ` other than `l`, `N`, `N+1` are unchanged. -/
theorem lookupBinderExact_mapCB_other {N : Nat} {l n : NodeId} (hnl : n ≠ l) (hN0 : n ≠ N)
    (hN1 : n ≠ N + 1) (bs : List Bool) :
    ∀ (cb : List (NodeId × List (Nat × Bool))) (k : Nat),
      lookupBinderExact n bs (eraseBinders (mapCB N l cb)) k =
        lookupBinderExact n bs (eraseBinders cb) k
  | [], _ => rfl
  | (m, s) :: cb, k => by
    have hrec := lookupBinderExact_mapCB_other hnl hN0 hN1 bs cb (k + 1)
    by_cases hm : m = l
    · subst hm
      cases s with
      | nil =>
        simp only [mapCB_cons, mapE, ↓reduceIte, eraseBinders, List.map_cons, lookupBinderExact]
        simp only [eraseBinders] at hrec
        simp [beq_false_of_ne (Ne.symm hnl), hrec]
      | cons hd s =>
        obtain ⟨c, b⟩ := hd
        rw [mapCB_cons, mapE_l]
        have h1 : N + bn b ≠ n := by cases b <;> simp [bn] <;> nomega
        simp only [eraseBinders, List.map_cons, lookupBinderExact, beq_false_of_ne h1,
          beq_false_of_ne (Ne.symm hnl), Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        simpa only [eraseBinders] using hrec
    · rw [mapCB_cons, mapE_ne s hm]
      simp only [eraseBinders, List.map_cons, lookupBinderExact]
      simp only [eraseBinders] at hrec
      rw [hrec]

/-- Erased binder stacks: suffix lookups for a `λ` other than `l`, `N`, `N+1` are unchanged. -/
theorem lookupBinderSuffix_mapCB_other {N : Nat} {l n : NodeId} (hnl : n ≠ l) (hN0 : n ≠ N)
    (hN1 : n ≠ N + 1) (bs : List Bool) :
    ∀ (cb : List (NodeId × List (Nat × Bool))) (k : Nat),
      lookupBinderSuffix n bs (eraseBinders (mapCB N l cb)) k =
        lookupBinderSuffix n bs (eraseBinders cb) k
  | [], _ => rfl
  | (m, s) :: cb, k => by
    have hrec := lookupBinderSuffix_mapCB_other hnl hN0 hN1 bs cb (k + 1)
    by_cases hm : m = l
    · subst hm
      cases s with
      | nil =>
        simp only [mapCB_cons, mapE, ↓reduceIte, eraseBinders, List.map_cons, lookupBinderSuffix]
        simp only [eraseBinders] at hrec
        simp [beq_false_of_ne (Ne.symm hnl), hrec]
      | cons hd s =>
        obtain ⟨c, b⟩ := hd
        rw [mapCB_cons, mapE_l]
        have h1 : N + bn b ≠ n := by cases b <;> simp [bn] <;> nomega
        simp only [eraseBinders, List.map_cons, lookupBinderSuffix, beq_false_of_ne h1,
          beq_false_of_ne (Ne.symm hnl), Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        simpa only [eraseBinders] using hrec
    · rw [mapCB_cons, mapE_ne s hm]
      simp only [eraseBinders, List.map_cons, lookupBinderSuffix]
      simp only [eraseBinders] at hrec
      rw [hrec]

/-- Erased binder stacks: lookups for a `λ` other than `l`, `N`, `N+1` are unchanged. -/
theorem lookupBinder_mapCB_other {N : Nat} {l n : NodeId} (hnl : n ≠ l) (hN0 : n ≠ N)
    (hN1 : n ≠ N + 1) (bs : List Bool) (cb : List (NodeId × List (Nat × Bool))) (k : Nat) :
    lookupBinder n bs (eraseBinders (mapCB N l cb)) k = lookupBinder n bs (eraseBinders cb) k := by
  simp only [lookupBinder, lookupBinderExact_mapCB_other hnl hN0 hN1 bs cb k,
    lookupBinderSuffix_mapCB_other hnl hN0 hN1 bs cb k]

theorem lookupBinderExact_isSome_of_mem {l : NodeId} {bs : List Bool} :
    ∀ {binders : List (NodeId × List Bool)} (k : Nat), (l, bs) ∈ binders →
      ∃ idx, lookupBinderExact l bs binders k = some idx
  | [], _, h => by cases h
  | (m, t) :: rest, k, h => by
    simp only [lookupBinderExact]
    by_cases hc : (m == l && t == bs) = true
    · exact ⟨k, by simp [hc]⟩
    · have hf : (m == l && t == bs) = false := by
        cases hv : (m == l && t == bs); rfl; exact absurd hv hc
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp h with h1 | h2
      · simp only [Prod.mk.injEq] at h1
        exact absurd (by simp [h1.1, h1.2]) hc
      · exact lookupBinderExact_isSome_of_mem (k + 1) h2

theorem lookupBinderExact_mapCB_l {N : Nat} {l : NodeId} {c : Nat} {b : Bool} {s : List (Nat × Bool)} :
    ∀ (cb : List (NodeId × List (Nat × Bool))) (k : Nat),
      (∀ p ∈ cb, p.1 < N) →
      (∀ t, (l, t) ∈ cb → ∃ b' t', t = (c, b') :: t') →
      lookupBinderExact (N + bn b) (s.map Prod.snd) (eraseBinders (mapCB N l cb)) k =
        lookupBinderExact l (b :: s.map Prod.snd) (eraseBinders cb) k
  | [], _, _, _ => rfl
  | (m, t) :: cb, k, hlt, hall => by
    have hmN : m < N := hlt (m, t) (by simp)
    have hrec := lookupBinderExact_mapCB_l (l := l) (c := c) (b := b) (s := s) cb (k + 1)
      (fun p hp => hlt p (by simp [hp])) (fun t' ht' => hall t' (by simp [ht']))
    by_cases hm : m = l
    · subst hm
      obtain ⟨b', t', rfl⟩ := hall t (by simp)
      rw [mapCB_cons, mapE_l]
      simp only [eraseBinders, List.map_cons, lookupBinderExact]
      have hcond :
          ((N + bn b' == N + bn b) && (t'.map Prod.snd == s.map Prod.snd)) =
          ((m == m) && (b' :: t'.map Prod.snd == b :: s.map Prod.snd)) := by
        by_cases hbb : b' = b
        · subst hbb; simp
        · have hne : N + bn b' ≠ N + bn b := by cases b' <;> cases b <;> simp [bn] at hbb ⊢
          simp [beq_false_of_ne hne, hbb]
      rw [hcond]
      split
      · rfl
      · simpa only [eraseBinders] using hrec
    · rw [mapCB_cons, mapE_ne t hm]
      have hne : m ≠ N + bn b := by nomega
      simp only [eraseBinders, List.map_cons, lookupBinderExact, beq_false_of_ne hne,
        beq_false_of_ne hm, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      simpa only [eraseBinders] using hrec

/-- Erased binder stacks: exact lookup of `l` with branch `b` on top becomes lookup of copy
`N + bn b`, provided `(l, (c, b) :: s) ∈ cb` and every `l`-entry starts with `(c, _)`. -/
theorem lookupBinder_mapCB_l {N : Nat} {l : NodeId} {c : Nat} {b : Bool} {s : List (Nat × Bool)}
    (cb : List (NodeId × List (Nat × Bool))) (k : Nat)
    (hlt : ∀ p ∈ cb, p.1 < N)
    (hall : ∀ t, (l, t) ∈ cb → ∃ b' t', t = (c, b') :: t')
    (hmem : (l, (c, b) :: s) ∈ cb) :
    lookupBinder (N + bn b) (s.map Prod.snd) (eraseBinders (mapCB N l cb)) k =
      lookupBinder l (b :: s.map Prod.snd) (eraseBinders cb) k := by
  have heq := lookupBinderExact_mapCB_l (b := b) (s := s) cb k hlt hall
  have hmem_e : (l, b :: s.map Prod.snd) ∈ eraseBinders cb :=
    List.mem_map.mpr ⟨(l, (c, b) :: s), hmem, rfl⟩
  obtain ⟨idx, hidx⟩ := lookupBinderExact_isSome_of_mem k hmem_e
  simp only [lookupBinder, heq, hidx]

theorem lookupCBinder_mapCB_other {N : Nat} {l n : NodeId} (hnl : n ≠ l) (hN0 : n ≠ N)
    (hN1 : n ≠ N + 1) (cs : List (Nat × Bool)) :
    ∀ cb : List (NodeId × List (Nat × Bool)),
      lookupCBinder n cs (mapCB N l cb) = lookupCBinder n cs cb
  | [] => rfl
  | (m, s) :: cb => by
    have hrec := lookupCBinder_mapCB_other hnl hN0 hN1 cs cb
    by_cases hm : m = l
    · subst hm
      cases s with
      | nil =>
        simp only [mapCB_cons, mapE, ↓reduceIte, lookupCBinder]
        simp [beq_false_of_ne (Ne.symm hnl), hrec]
      | cons hd s =>
        obtain ⟨c, b⟩ := hd
        rw [mapCB_cons, mapE_l]
        have h1 : N + bn b ≠ n := by cases b <;> simp [bn] <;> nomega
        simp only [lookupCBinder, beq_false_of_ne h1, beq_false_of_ne (Ne.symm hnl),
          Bool.false_and, Bool.false_eq_true, ↓reduceIte, hrec]
    · rw [mapCB_cons, mapE_ne s hm]
      simp only [lookupCBinder, hrec]

theorem mem_keys_mapCB {N : Nat} {l n : NodeId} (hnl : n ≠ l) (hN0 : n ≠ N) (hN1 : n ≠ N + 1)
    (cb : List (NodeId × List (Nat × Bool))) :
    n ∈ (mapCB N l cb).map Prod.fst ↔ n ∈ cb.map Prod.fst := by
  induction cb with
  | nil => simp
  | cons p cb ih =>
    obtain ⟨m, s⟩ := p
    rw [mapCB_cons, List.map_cons, List.map_cons, List.mem_cons, List.mem_cons, ih]
    by_cases hm : m = l
    · subst hm
      cases s with
      | nil => simp [mapE]
      | cons hd s =>
        obtain ⟨c, b⟩ := hd
        rw [mapE_l]
        have h1 : n ≠ N + bn b := by cases b <;> simp [bn] <;> nomega
        simp [h1, hnl]
    · rw [mapE_ne s hm]

/-! ## Context of a `stepFanLam` step -/

structure Ctx (g : Net) (d : NodeId → Bool) (f l : NodeId) : Prop where
  wf : g.WellFormed
  pol : PolNet g d
  hf : g.kindOf f = .fan
  hl : g.kindOf l = .lam
  ne : f ≠ l
  pr : g.get ⟨f, .prin⟩ = ⟨l, .prin⟩
  df : d f = true

namespace Ctx

variable {g : Net} {d : NodeId → Bool} {f l : NodeId}

theorem ltf (c : Ctx g d f l) : f < g.nodes.length :=
  c.wf.active_of_kindOf_ne_dead (by rw [c.hf]; decide)

theorem ltl (c : Ctx g d f l) : l < g.nodes.length :=
  c.wf.active_of_kindOf_ne_dead (by rw [c.hl]; decide)

theorem actf (c : Ctx g d f l) (p : Port) : g.Active ⟨f, p⟩ :=
  ⟨c.ltf, by cases p <;> simp [c.hf, NodeKind.hasPort]⟩

theorem actl (c : Ctx g d f l) (p : Port) : g.Active ⟨l, p⟩ :=
  ⟨c.ltl, by cases p <;> simp [c.hl, NodeKind.hasPort]⟩

theorem pr' (c : Ctx g d f l) : g.get ⟨l, .prin⟩ = ⟨f, .prin⟩ := by
  rw [← c.pr, c.wf.symm _ (c.actf .prin)]

theorem get_inj (c : Ctx g d f l) {x y : Endpoint} (hx : g.Active x) (hy : g.Active y)
    (h : g.get x = g.get y) : x = y := by
  rw [← c.wf.symm x hx, h, c.wf.symm y hy]

theorem pol_target (c : Ctx g d f l) {x : Endpoint} (hx : g.Active x)
    (hneg : epPol g d x = false) : epPol g d (g.get x) = true := by
  rw [c.pol x hx, hneg]; rfl

/-- `f.prin`, `l.aux2` are the only negative ports of the pair; `f.aux_b`, `l.prin`, `l.aux1`
are positive. -/
theorem pol_faux (c : Ctx g d f l) (b : Bool) : epPol g d ⟨f, bp b⟩ = true := by
  cases b <;> simp [bp, epPol, c.hf, c.df]

theorem pol_fprin (c : Ctx g d f l) : epPol g d ⟨f, .prin⟩ = false := by
  simp [epPol, c.hf, c.df]

theorem pol_l2 (c : Ctx g d f l) : epPol g d ⟨l, .aux2⟩ = false := by
  simp [epPol, c.hl]

/-- A positive endpoint on `f` or `l` is `f.aux_b`, `l.prin` or `l.aux1`. -/
theorem pos_cases (c : Ctx g d f l) {y : Endpoint} (hp : epPol g d y = true)
    (h : y.node = f ∨ y.node = l) :
    (∃ b, y = ⟨f, bp b⟩) ∨ y = ⟨l, .prin⟩ ∨ y = ⟨l, .aux1⟩ := by
  obtain ⟨n, p⟩ := y
  simp only at h
  rcases h with rfl | rfl
  · cases p with
    | prin => simp [epPol, c.hf, c.df] at hp
    | aux1 => exact Or.inl ⟨false, rfl⟩
    | aux2 => exact Or.inl ⟨true, rfl⟩
  · cases p with
    | prin => exact Or.inr (Or.inl rfl)
    | aux1 => exact Or.inr (Or.inr rfl)
    | aux2 => simp [epPol, c.hl] at hp

/-- A wire into `l.prin` comes from `f.prin`. -/
theorem eq_fprin_of_get (c : Ctx g d f l) {x : Endpoint} (hx : g.Active x)
    (h : g.get x = ⟨l, .prin⟩) : x = ⟨f, .prin⟩ :=
  c.get_inj hx (c.actf .prin) (by rw [h, c.pr])

/-! ### The new net -/

abbrev g' (_c : Ctx g d f l) : Net := g.stepFanLam f l

theorem step_eq (g : Net) (f l : NodeId) : g.stepFanLam f l = stepCommute g f l .lam := rfl

def spec (c : Ctx g d f l) : RelabelSpec g (stepCommute g f l .lam) f l :=
  stepCommute_spec c.wf c.ne c.hf c.hl (Or.inl rfl) c.pr

theorem spec_k (c : Ctx g d f l) : c.spec.k = 4 := by
  simp [spec, stepCommute_spec]

theorem len' (c : Ctx g d f l) : (g.stepFanLam f l).nodes.length = g.nodes.length + 4 := by
  rw [step_eq, c.spec.len_eq, c.spec_k]

theorem spec_boundary (c : Ctx g d f l) (j : Nat) (hj : j < c.spec.k) :
    c.spec.boundary ⟨j, hj⟩ = bnd f l j := by
  have hj4 : j < 4 := c.spec_k ▸ hj
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by nomega
  all_goals simp [spec, stepCommute_spec, bnd]

theorem spec_φ (c : Ctx g d f l) (x : Endpoint) : c.spec.φ x = phiFL g.nodes.length f l x := by
  have hk := c.spec_k
  have hb : ∀ j (hj : j < c.spec.k), x = bnd f l j →
      c.spec.φ x = ⟨g.nodes.length + j, .prin⟩ := by
    intro j hj hx
    rw [hx, ← c.spec_boundary j hj, c.spec.φ_boundary]
  have hfl1 : (⟨f, .aux1⟩ : Endpoint) ≠ ⟨l, .aux1⟩ := fun h => c.ne (congrArg Endpoint.node h)
  have hfl2 : (⟨f, .aux1⟩ : Endpoint) ≠ ⟨l, .aux2⟩ := fun h => c.ne (congrArg Endpoint.node h)
  have hfl3 : (⟨f, .aux2⟩ : Endpoint) ≠ ⟨l, .aux1⟩ := fun h => c.ne (congrArg Endpoint.node h)
  have hfl4 : (⟨f, .aux2⟩ : Endpoint) ≠ ⟨l, .aux2⟩ := fun h => c.ne (congrArg Endpoint.node h)
  by_cases h0 : x = ⟨f, .aux1⟩
  · rw [hb 0 (by omega) (by rw [h0]; rfl), h0]; simp [phiFL]
  by_cases h1 : x = ⟨f, .aux2⟩
  · rw [hb 1 (by omega) (by rw [h1]; rfl), h1]; simp [phiFL]
  by_cases h2 : x = ⟨l, .aux1⟩
  · rw [hb 2 (by omega) (by rw [h2]; rfl), h2]; simp [phiFL, Ne.symm c.ne]
  by_cases h3 : x = ⟨l, .aux2⟩
  · rw [hb 3 (by omega) (by rw [h3]; rfl), h3]; simp [phiFL, Ne.symm c.ne]
  rw [c.spec.φ_other]
  · simp [phiFL, h0, h1, h2, h3]
  intro ⟨j, hj⟩ hx
  rw [c.spec_boundary j hj] at hx
  have hj4 : j < 4 := hk ▸ hj
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by nomega
  · exact h0 hx
  · exact h1 hx
  · exact h2 hx
  · exact h3 hx

theorem kind_old (c : Ctx g d f l) {i : NodeId} (hi : i < g.nodes.length) (hf : i ≠ f) (hl : i ≠ l) :
    (g.stepFanLam f l).kindOf i = g.kindOf i := by
  rw [step_eq, c.spec.kind_old i hi]; simp [hf, hl]

theorem kind_f (c : Ctx g d f l) : (g.stepFanLam f l).kindOf f = .dead := by
  rw [step_eq, c.spec.kind_old f c.ltf]; simp

theorem kind_l (c : Ctx g d f l) : (g.stepFanLam f l).kindOf l = .dead := by
  rw [step_eq, c.spec.kind_old l c.ltl]; simp

theorem kind_new (c : Ctx g d f l) (j : Nat) (hj : j < 4) :
    (g.stepFanLam f l).kindOf (g.nodes.length + j) = if j < 2 then .lam else .fan := by
  have hj' : j < c.spec.k := c.spec_k ▸ hj
  rw [step_eq, c.spec.kind_new ⟨j, hj'⟩]
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by nomega
  all_goals rfl

theorem kind_N (c : Ctx g d f l) (b : Bool) :
    (g.stepFanLam f l).kindOf (g.nodes.length + bn b) = .lam := by
  rw [c.kind_new _ (by cases b <;> decide)]; cases b <;> rfl

theorem kind_dv (c : Ctx g d f l) : (g.stepFanLam f l).kindOf (g.nodes.length + 2) = .fan := by
  rw [c.kind_new 2 (by decide)]; rfl

theorem kind_db (c : Ctx g d f l) : (g.stepFanLam f l).kindOf (g.nodes.length + 3) = .fan := by
  rw [c.kind_new 3 (by decide)]; rfl

theorem kind_big (c : Ctx g d f l) {i : NodeId} (hi : g.nodes.length + 4 ≤ i) :
    (g.stepFanLam f l).kindOf i = .dead := by
  unfold kindOf getNode
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [c.len']; omega)]
  rfl

/-- Old live nodes of the new net. -/
theorem live (c : Ctx g d f l) {i : NodeId} (hi : i < g.nodes.length)
    (h : (g.stepFanLam f l).kindOf i ≠ .dead) :
    i ≠ f ∧ i ≠ l ∧ (g.stepFanLam f l).kindOf i = g.kindOf i := by
  have hf : i ≠ f := fun h' => h (by rw [h']; exact c.kind_f)
  have hl : i ≠ l := fun h' => h (by rw [h']; exact c.kind_l)
  exact ⟨hf, hl, c.kind_old hi hf hl⟩

theorem wf' (c : Ctx g d f l) : (g.stepFanLam f l).WellFormed :=
  stepFanLam_wellFormed c.wf c.ne c.hf c.hl c.pr

theorem active_old (c : Ctx g d f l) {y : Endpoint} (hy : g.Active y) (hf : y.node ≠ f)
    (hl : y.node ≠ l) : (g.stepFanLam f l).Active y :=
  ⟨by rw [c.len']; have := hy.1; nomega, by rw [c.kind_old hy.1 hf hl]; exact hy.2⟩

theorem get_old (c : Ctx g d f l) {y : Endpoint} (hy : (g.stepFanLam f l).Active y)
    (hlt : y.node < g.nodes.length) :
    (g.stepFanLam f l).get y = phiFL g.nodes.length f l (g.get y) := by
  have h := c.spec.get_ext y (by rw [← step_eq]; exact hy) (Or.inl hlt)
  rw [step_eq, h, c.spec_φ, c.spec.ψ_other]
  intro j hj
  have := congrArg Endpoint.node hj
  simp only at this; nomega

theorem get_new_prin (c : Ctx g d f l) (j : Nat) (hj : j < 4) :
    (g.stepFanLam f l).get ⟨g.nodes.length + j, .prin⟩ = phiFL g.nodes.length f l (g.get (bnd f l j)) := by
  have hj' : j < c.spec.k := c.spec_k ▸ hj
  have hA : (g.stepFanLam f l).Active ⟨g.nodes.length + j, .prin⟩ := by
    refine ⟨by rw [c.len']; nomega, ?_⟩
    rw [c.kind_new j hj]; split <;> rfl
  have h := c.spec.get_ext _ (by rw [← step_eq]; exact hA) (Or.inr rfl)
  rw [step_eq, h, c.spec_φ]
  congr 2
  rw [show (⟨g.nodes.length + j, .prin⟩ : Endpoint) = ⟨g.nodes.length + (⟨j, hj'⟩ : Fin c.spec.k).val, .prin⟩
    from rfl, c.spec.ψ_new, c.spec_boundary]

theorem get_int (c : Ctx g d f l) (j : Fin 4) (p : Port) (hnp : p ≠ .prin) :
    ∃ j' : Fin 4, ∃ p' : Port, commuteIntGet j p = some (j', p') ∧ p' ≠ .prin ∧
      (g.stepFanLam f l).get ⟨g.nodes.length + j.val, p⟩ = ⟨g.nodes.length + j'.val, p'⟩ := by
  have hk4 := c.spec_k
  have hhas : (c.spec.newKind ⟨j.val, hk4.symm ▸ j.isLt⟩).hasPort p = true := by
    simp only [spec, stepCommute_spec]
    fin_cases j <;> cases p <;> rfl
  obtain ⟨⟨j'v, hj'⟩, p', hint, hnp', _, hget⟩ := c.spec.int_spec ⟨j.val, hk4.symm ▸ j.isLt⟩ p hnp hhas
  refine ⟨⟨j'v, hk4 ▸ hj'⟩, p', ?_, hnp', by rw [step_eq]; exact hget⟩
  simpa [spec, stepCommute_spec] using hint

theorem get_int' (c : Ctx g d f l) (j : Fin 4) (p : Port) (hnp : p ≠ .prin) (j' : Fin 4) (p' : Port)
    (h : commuteIntGet j p = some (j', p')) :
    (g.stepFanLam f l).get ⟨g.nodes.length + j.val, p⟩ = ⟨g.nodes.length + j'.val, p'⟩ := by
  obtain ⟨j'', p'', h', -, hg⟩ := c.get_int j p hnp
  rw [h] at h'
  simp only [Option.some.injEq, Prod.mk.injEq] at h'
  rw [hg, h'.1, h'.2]

/-- Copy `b`'s variable port is wired to `dv`'s `b`-auxiliary port. -/
theorem get_copy1 (c : Ctx g d f l) (b : Bool) :
    (g.stepFanLam f l).get ⟨g.nodes.length + bn b, .aux1⟩ = ⟨g.nodes.length + 2, bp b⟩ := by
  cases b
  · exact c.get_int' ⟨0, by decide⟩ .aux1 (by decide) ⟨2, by decide⟩ .aux1 rfl
  · exact c.get_int' ⟨1, by decide⟩ .aux1 (by decide) ⟨2, by decide⟩ .aux2 rfl

/-- Copy `b`'s body port is wired to `db`'s `b`-auxiliary port. -/
theorem get_copy2 (c : Ctx g d f l) (b : Bool) :
    (g.stepFanLam f l).get ⟨g.nodes.length + bn b, .aux2⟩ = ⟨g.nodes.length + 3, bp b⟩ := by
  cases b
  · exact c.get_int' ⟨0, by decide⟩ .aux2 (by decide) ⟨3, by decide⟩ .aux1 rfl
  · exact c.get_int' ⟨1, by decide⟩ .aux2 (by decide) ⟨3, by decide⟩ .aux2 rfl

theorem get_dv (c : Ctx g d f l) (b : Bool) :
    (g.stepFanLam f l).get ⟨g.nodes.length + 2, bp b⟩ = ⟨g.nodes.length + bn b, .aux1⟩ := by
  cases b
  · exact c.get_int' ⟨2, by decide⟩ .aux1 (by decide) ⟨0, by decide⟩ .aux1 rfl
  · exact c.get_int' ⟨2, by decide⟩ .aux2 (by decide) ⟨1, by decide⟩ .aux1 rfl

theorem get_db (c : Ctx g d f l) (b : Bool) :
    (g.stepFanLam f l).get ⟨g.nodes.length + 3, bp b⟩ = ⟨g.nodes.length + bn b, .aux2⟩ := by
  cases b
  · exact c.get_int' ⟨3, by decide⟩ .aux1 (by decide) ⟨0, by decide⟩ .aux2 rfl
  · exact c.get_int' ⟨3, by decide⟩ .aux2 (by decide) ⟨1, by decide⟩ .aux2 rfl

end Ctx


/-! ### Endpoint map, extra labels, new labels and colors -/

theorem phi_out {N : Nat} {f l : NodeId} {y : Endpoint} (h1 : y.node ≠ f) (h2 : y.node ≠ l) :
    phiFL N f l y = y := by
  obtain ⟨n, p⟩ := y
  simp only at h1 h2
  simp [phiFL, h1, h2]

theorem phi_faux {N : Nat} {f l : NodeId} (b : Bool) :
    phiFL N f l ⟨f, bp b⟩ = ⟨N + bn b, .prin⟩ := by
  cases b <;> simp [phiFL]

theorem phi_l1 {N : Nat} {f l : NodeId} (hne : f ≠ l) :
    phiFL N f l ⟨l, .aux1⟩ = ⟨N + 2, .prin⟩ := by
  simp [phiFL, Ne.symm hne]

theorem phi_l2 {N : Nat} {f l : NodeId} (hne : f ≠ l) :
    phiFL N f l ⟨l, .aux2⟩ = ⟨N + 3, .prin⟩ := by
  simp [phiFL, Ne.symm hne]

theorem extF_nil {g : Net} {wlab : Endpoint → Label} {f : NodeId} {y : Endpoint}
    (h1 : ∀ b, y ≠ ⟨f, bp b⟩) (h2 : ∀ b, g.get y ≠ ⟨f, bp b⟩) : extF g wlab f y = [] := by
  unfold extF
  split
  · rename_i h
    exfalso
    rcases h with h | h | h | h
    · exact h1 false h
    · exact h1 true h
    · exact h2 false h
    · exact h2 true h
  · rfl

theorem extF_get {g : Net} {wlab : Endpoint → Label} {f : NodeId} {y : Endpoint} {b : Bool}
    (h : g.get y = ⟨f, bp b⟩) : extF g wlab f y = wlab ⟨f, .prin⟩ := by
  unfold extF
  split
  · rfl
  · rename_i h'
    exact absurd (by cases b <;> simp [h]) h'

theorem extF_self {g : Net} {wlab : Endpoint → Label} {f : NodeId} (b : Bool) :
    extF g wlab f ⟨f, bp b⟩ = wlab ⟨f, .prin⟩ := by
  unfold extF
  split
  · rfl
  · rename_i h'
    exact absurd (by cases b <;> simp) h'

theorem wlabFL_old {g : Net} {wlab : Endpoint → Label} {f l : NodeId} {y : Endpoint}
    (h : y.node < g.nodes.length) : wlabFL g wlab f l y = wlab y ++ extF g wlab f y := by
  simp [wlabFL, h]

theorem wlabFL_new {g : Net} {wlab : Endpoint → Label} {f l : NodeId} (j : Nat) :
    wlabFL g wlab f l ⟨g.nodes.length + j, .prin⟩ = wlab (bnd f l j) ++ extF g wlab f (bnd f l j) := by
  have : ¬ (g.nodes.length + j < g.nodes.length) := by omega
  simp [wlabFL, this]

theorem wlabFL_int {g : Net} {wlab : Endpoint → Label} {f l : NodeId} (j : Nat) {p : Port}
    (hp : p ≠ .prin) : wlabFL g wlab f l ⟨g.nodes.length + j, p⟩ = [] := by
  have : ¬ (g.nodes.length + j < g.nodes.length) := by omega
  simp [wlabFL, this, hp]

theorem colorFL_old {g : Net} {color : NodeId → Nat} {f i : NodeId} (h : i < g.nodes.length) :
    colorFL g color f i = color i := by simp [colorFL, h]

theorem colorFL_new {g : Net} {color : NodeId → Nat} {f : NodeId} (j : Nat) :
    colorFL g color f (g.nodes.length + j) = color f := by
  have : ¬ (g.nodes.length + j < g.nodes.length) := by omega
  simp [colorFL, this]

theorem bn_inj {b b' : Bool} (h : bn b = bn b') : b = b' := by
  cases b <;> cases b' <;> simp_all

theorem bp_inj {b b' : Bool} (h : bp b = bp b') : b = b' := by
  cases b <;> cases b' <;> simp_all [bp]

/-! ### `LReadbackIn` / `RBSub` fan steps indexed by a branch bit -/

theorem LReadbackIn.fan_aux_bp {g : Net} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {e : Endpoint} {acc cs bs u} (b : Bool)
    (hk : g.kindOf e.node = .fan) (hp : e.port = bp b) (hn : color e.node ∉ cs.map Prod.fst)
    (h : LReadbackIn g color wlab (g.get ⟨e.node, .prin⟩) (acc ++ wlab ⟨e.node, .prin⟩)
      ((color e.node, b) :: cs) bs u) :
    LReadbackIn g color wlab e acc cs bs u := by
  cases b
  · exact .fan_aux1 hk hp hn h
  · exact .fan_aux2 hk hp hn h

theorem LReadbackIn.fan_prin_bp {g : Net} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {e : Endpoint} {acc cs bs u} (b : Bool) {col : Nat}
    (hk : g.kindOf e.node = .fan) (hp : e.port = .prin) (hc : color e.node = col)
    (h : LReadbackIn g color wlab (g.get ⟨e.node, bp b⟩) (acc ++ wlab ⟨e.node, bp b⟩) cs bs u) :
    LReadbackIn g color wlab e acc ((col, b) :: cs) bs u := by
  cases b
  · exact .fan_prin_false hk hp hc h
  · exact .fan_prin_true hk hp hc h

theorem RBSub.fan_aux_bp {g : Net} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {e₀ : Endpoint} {acc₀ cs₀ cb₀ inFn₀} {e : Endpoint} {acc cs cb inFn} (b : Bool)
    (h : RBSub g color wlab e₀ acc₀ cs₀ cb₀ inFn₀ e acc cs cb inFn)
    (hk : g.kindOf e.node = .fan) (hp : e.port = bp b) (hn : color e.node ∉ cs.map Prod.fst) :
    RBSub g color wlab e₀ acc₀ cs₀ cb₀ inFn₀
      (g.get ⟨e.node, .prin⟩) (acc ++ wlab ⟨e.node, .prin⟩) ((color e.node, b) :: cs) cb inFn := by
  cases b
  · exact .fan_aux1 h hk hp hn
  · exact .fan_aux2 h hk hp hn

theorem FanWalk.aux_bp {g : Net} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {e₀ : Endpoint} {cs₀} {e : Endpoint} {suf cs} (b : Bool)
    (h : FanWalk g color wlab e₀ cs₀ e suf cs)
    (hk : g.kindOf e.node = .fan) (hp : e.port = bp b) (hn : color e.node ∉ cs.map Prod.fst) :
    FanWalk g color wlab e₀ cs₀
      (g.get ⟨e.node, .prin⟩) (suf ++ wlab ⟨e.node, .prin⟩) ((color e.node, b) :: cs) := by
  cases b
  · exact .aux1 h hk hp hn
  · exact .aux2 h hk hp hn

namespace Ctx

variable {g : Net} {d : NodeId → Bool} {f l : NodeId}

theorem root_ne_f (c : Ctx g d f l) : (0 : NodeId) ≠ f := fun h => by
  have := c.hf; rw [← h, c.wf.root_kind] at this; cases this

theorem root_ne_l (c : Ctx g d f l) : (0 : NodeId) ≠ l := fun h => by
  have := c.hl; rw [← h, c.wf.root_kind] at this; cases this

theorem rootA (c : Ctx g d f l) : g.Active ⟨0, .prin⟩ :=
  ⟨c.wf.root_pos, by simp [c.wf.root_kind, NodeKind.hasPort]⟩

theorem root_neg (c : Ctx g d f l) : epPol g d ⟨0, .prin⟩ = false := by
  simp [epPol, c.wf.root_kind]

/-- Ports of a `λ`/`@`/`fan` node are active. -/
theorem actK (c : Ctx g d f l) {n : NodeId} {k : NodeKind} (hk : g.kindOf n = k)
    (hk' : k = .lam ∨ k = .app ∨ k = .fan) (p : Port) : g.Active ⟨n, p⟩ := by
  refine ⟨c.wf.active_of_kindOf_ne_dead (by rw [hk]; rcases hk' with rfl | rfl | rfl <;> decide), ?_⟩
  rw [hk]; rcases hk' with rfl | rfl | rfl <;> cases p <;> rfl

theorem root_start_ne (c : Ctx g d f l) : g.get ⟨0, .prin⟩ ≠ ⟨l, .prin⟩ := fun h => by
  have := c.eq_fprin_of_get c.rootA h
  exact c.root_ne_f (congrArg Endpoint.node this)

/-- Classification of the target of a departing negative endpoint. -/
theorem get_class (c : Ctx g d f l) {x : Endpoint} (hx : g.Active x) (hneg : epPol g d x = false)
    (hcl : (x.node ≠ f ∧ x.node ≠ l) ∨ x = ⟨l, .aux2⟩) :
    ((g.get x).node ≠ f ∧ (g.get x).node ≠ l) ∨ (∃ b, g.get x = ⟨f, bp b⟩) ∨
      g.get x = ⟨l, .aux1⟩ := by
  have hpos := c.pol_target hx hneg
  by_cases hn : (g.get x).node = f ∨ (g.get x).node = l
  · rcases c.pos_cases hpos hn with ⟨b, hb⟩ | hb | hb
    · exact Or.inr (Or.inl ⟨b, hb⟩)
    · exfalso
      have := c.eq_fprin_of_get hx hb
      rcases hcl with ⟨h1, _⟩ | h
      · exact h1 (congrArg Endpoint.node this)
      · rw [h] at this; simp at this
    · exact Or.inr (Or.inr hb)
  · simp only [not_or] at hn
    exact Or.inl hn

theorem not_faux_of_out {x : Endpoint} (hcl : (x.node ≠ f ∧ x.node ≠ l) ∨ x = ⟨l, .aux2⟩)
    (hne : f ≠ l) : ∀ b, x ≠ ⟨f, bp b⟩ := by
  intro b h
  rcases hcl with ⟨h1, _⟩ | h'
  · exact h1 (by rw [h])
  · rw [h'] at h; simp at h; exact hne h.1.symm

end Ctx

/-! ## Old-net reachability lemmas -/

section Old

variable {g : Net} {d : NodeId → Bool} {f l : NodeId}
  {color : NodeId → Nat} {wlab : Endpoint → Label}

/-- At a reachable `f.aux_b`, `color f` is fresh (the readback passes through `f`). -/
theorem cond_f (c : Ctx g d f l) {u₀ : LTerm}
    (hrb : LReadbackIn g color wlab (g.get ⟨0, .prin⟩) (wlab ⟨0, .prin⟩) [] [] u₀)
    {b : Bool} {A cs cb inFn} (hR : RBReach g color wlab ⟨f, bp b⟩ A cs cb inFn) :
    color f ∉ cs.map Prod.fst := by
  obtain ⟨u, hLR⟩ := LReadbackIn.of_rbSub hR hrb
  cases hLR with
  | lam_prin hk _ _ => simp [c.hf] at hk
  | lam_var hk _ _ => simp [c.hf] at hk
  | app hk _ _ _ => simp [c.hf] at hk
  | fan_aux1 _ _ hn _ => exact hn
  | fan_aux2 _ _ hn _ => exact hn
  | fan_prin_false _ hp _ _ => cases b <;> simp [bp] at hp
  | fan_prin_true _ hp _ _ => cases b <;> simp [bp] at hp

/-- The only way into `l.prin` is through `f`. -/
theorem into_lprin (c : Ctx g d f l) {s : Endpoint} {A₀ cs₀ cb₀ inFn₀ acc cs cb inFn}
    (h : RBSub g color wlab s A₀ cs₀ cb₀ inFn₀ ⟨l, .prin⟩ acc cs cb inFn)
    (hs : s ≠ ⟨l, .prin⟩) :
    ∃ b cs' A, cs = (color f, b) :: cs' ∧ acc = A ++ wlab ⟨f, .prin⟩ ∧
      RBSub g color wlab s A₀ cs₀ cb₀ inFn₀ ⟨f, bp b⟩ A cs' cb inFn := by
  generalize ht : (⟨l, .prin⟩ : Endpoint) = t at h
  cases h with
  | refl => exact absurd ht.symm hs
  | lam_prin _ hk _ =>
    have := c.eq_fprin_of_get (c.actK hk (Or.inl rfl) _) ht.symm
    simp at this
  | app_fn _ hk _ =>
    have := c.eq_fprin_of_get (c.actK hk (Or.inr (Or.inl rfl)) _) ht.symm
    simp only [Endpoint.mk.injEq, and_true] at this
    rw [this, c.hf] at hk; cases hk
  | app_arg _ hk _ =>
    have := c.eq_fprin_of_get (c.actK hk (Or.inr (Or.inl rfl)) _) ht.symm
    simp at this
  | @fan_aux1 e acc' cs' cb' inFn' hsub hk hp hn =>
    have := c.eq_fprin_of_get (c.actK hk (Or.inr (Or.inr rfl)) _) ht.symm
    simp only [Endpoint.mk.injEq, and_true] at this
    have he : e = ⟨f, bp false⟩ := by
      obtain ⟨n, p⟩ := e; simp only at this hp; subst this hp; rfl
    subst he
    exact ⟨false, cs', acc', rfl, rfl, hsub⟩
  | @fan_aux2 e acc' cs' cb' inFn' hsub hk hp hn =>
    have := c.eq_fprin_of_get (c.actK hk (Or.inr (Or.inr rfl)) _) ht.symm
    simp only [Endpoint.mk.injEq, and_true] at this
    have he : e = ⟨f, bp true⟩ := by
      obtain ⟨n, p⟩ := e; simp only at this hp; subst this hp; rfl
    subst he
    exact ⟨true, cs', acc', rfl, rfl, hsub⟩
  | fan_prin_false _ hk _ _ =>
    have := c.eq_fprin_of_get (c.actK hk (Or.inr (Or.inr rfl)) _) ht.symm
    simp at this
  | fan_prin_true _ hk _ _ =>
    have := c.eq_fprin_of_get (c.actK hk (Or.inr (Or.inr rfl)) _) ht.symm
    simp at this

/-- A reachable `l.prin` state: its stack is `(color f, b) :: cs'` with `color f ∉ cs'`. -/
theorem lprin_cs (c : Ctx g d f l) {u₀ : LTerm}
    (hrb : LReadbackIn g color wlab (g.get ⟨0, .prin⟩) (wlab ⟨0, .prin⟩) [] [] u₀)
    {acc cs cb inFn} (hR : RBReach g color wlab ⟨l, .prin⟩ acc cs cb inFn) :
    ∃ b cs' A, cs = (color f, b) :: cs' ∧ color f ∉ cs'.map Prod.fst ∧
      acc = A ++ wlab ⟨f, .prin⟩ ∧ RBReach g color wlab ⟨f, bp b⟩ A cs' cb inFn := by
  obtain ⟨b, cs', A, h1, h2, h3⟩ := into_lprin c hR c.root_start_ne
  exact ⟨b, cs', A, h1, cond_f c hrb h3, h2, h3⟩

/-- Paths out of a `λ` principal port start with the `λ` step. -/
theorem first_step_lam {n : NodeId} (hk : g.kindOf n = .lam)
    {A₀ cs₀ cb₀ inFn₀ e acc cs cb inFn}
    (h : RBSub g color wlab ⟨n, .prin⟩ A₀ cs₀ cb₀ inFn₀ e acc cs cb inFn) :
    (e = ⟨n, .prin⟩ ∧ acc = A₀ ∧ cs = cs₀ ∧ cb = cb₀ ∧ inFn = inFn₀) ∨
      RBSub g color wlab (g.get ⟨n, .aux2⟩) (wlab ⟨n, .aux2⟩) cs₀ ((n, cs₀) :: cb₀) false
        e acc cs cb inFn := by
  induction h with
  | refl => exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩
  | lam_prin _ hk' hp' ih =>
    rcases ih with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ih
    · exact Or.inr .refl
    · exact Or.inr (.lam_prin ih hk' hp')
  | app_fn _ hk' hp' ih =>
    rcases ih with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ih
    · simp [hk] at hk'
    · exact Or.inr (.app_fn ih hk' hp')
  | app_arg _ hk' hp' ih =>
    rcases ih with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ih
    · simp [hk] at hk'
    · exact Or.inr (.app_arg ih hk' hp')
  | fan_aux1 _ hk' hp' hn ih =>
    rcases ih with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ih
    · simp [hk] at hk'
    · exact Or.inr (.fan_aux1 ih hk' hp' hn)
  | fan_aux2 _ hk' hp' hn ih =>
    rcases ih with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ih
    · simp [hk] at hk'
    · exact Or.inr (.fan_aux2 ih hk' hp' hn)
  | fan_prin_false _ hk' hp' hc ih =>
    rcases ih with ⟨rfl, rfl, h, rfl, rfl⟩ | ih
    · simp [hk] at hk'
    · exact Or.inr (.fan_prin_false ih hk' hp' hc)
  | fan_prin_true _ hk' hp' hc ih =>
    rcases ih with ⟨rfl, rfl, h, rfl, rfl⟩ | ih
    · simp [hk] at hk'
    · exact Or.inr (.fan_prin_true ih hk' hp' hc)

/-- Every binder entry of a reachable state was pushed at a reachable `λ` principal port, and
the state lies in that `λ`'s body. -/
theorem el_global {t : Endpoint} {acc cs cb inFn}
    (hR : RBReach g color wlab t acc cs cb inFn) :
    ∀ n st, (n, st) ∈ cb → g.kindOf n = .lam ∧ ∃ acc' cb' inFn',
      RBReach g color wlab ⟨n, .prin⟩ acc' st cb' inFn' ∧
      RBSub g color wlab (g.get ⟨n, .aux2⟩) (wlab ⟨n, .aux2⟩) st ((n, st) :: cb') false
        t acc cs cb inFn := by
  induction hR with
  | refl => intro n st h; simp at h
  | @lam_prin e acc cs cb inFn hsub hk hp ih =>
    intro n st h
    rcases List.mem_cons.mp h with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have he : e = ⟨e.node, .prin⟩ := by obtain ⟨n, p⟩ := e; simp only at hp; rw [hp]
      refine ⟨hk, acc, cb, inFn, he ▸ hsub, .refl⟩
    · obtain ⟨hk', acc', cb', inFn', h1, h2⟩ := ih n st h
      exact ⟨hk', acc', cb', inFn', h1, .lam_prin h2 hk hp⟩
  | app_fn _ hk hp ih =>
    intro n st h
    obtain ⟨hk', acc', cb', inFn', h1, h2⟩ := ih n st h
    exact ⟨hk', acc', cb', inFn', h1, .app_fn h2 hk hp⟩
  | app_arg _ hk hp ih =>
    intro n st h
    obtain ⟨hk', acc', cb', inFn', h1, h2⟩ := ih n st h
    exact ⟨hk', acc', cb', inFn', h1, .app_arg h2 hk hp⟩
  | fan_aux1 _ hk hp hn ih =>
    intro n st h
    obtain ⟨hk', acc', cb', inFn', h1, h2⟩ := ih n st h
    exact ⟨hk', acc', cb', inFn', h1, .fan_aux1 h2 hk hp hn⟩
  | fan_aux2 _ hk hp hn ih =>
    intro n st h
    obtain ⟨hk', acc', cb', inFn', h1, h2⟩ := ih n st h
    exact ⟨hk', acc', cb', inFn', h1, .fan_aux2 h2 hk hp hn⟩
  | fan_prin_false _ hk hp hc ih =>
    intro n st h
    obtain ⟨hk', acc', cb', inFn', h1, h2⟩ := ih n st h
    exact ⟨hk', acc', cb', inFn', h1, .fan_prin_false h2 hk hp hc⟩
  | fan_prin_true _ hk hp hc ih =>
    intro n st h
    obtain ⟨hk', acc', cb', inFn', h1, h2⟩ := ih n st h
    exact ⟨hk', acc', cb', inFn', h1, .fan_prin_true h2 hk hp hc⟩

/-- Relative version: a binder entry is old or was pushed along the path. -/
theorem el_rel {s : Endpoint} {A₀ cs₀ cb₀ inFn₀} {t : Endpoint} {acc cs cb inFn}
    (h : RBSub g color wlab s A₀ cs₀ cb₀ inFn₀ t acc cs cb inFn) :
    ∀ n st, (n, st) ∈ cb → (n, st) ∈ cb₀ ∨ ∃ acc' cb' inFn',
      RBSub g color wlab s A₀ cs₀ cb₀ inFn₀ ⟨n, .prin⟩ acc' st cb' inFn' := by
  induction h with
  | refl => intro n st h; exact Or.inl h
  | @lam_prin e acc cs cb inFn hsub hk hp ih =>
    intro n st h
    rcases List.mem_cons.mp h with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have he : e = ⟨e.node, .prin⟩ := by obtain ⟨n, p⟩ := e; simp only at hp; rw [hp]
      exact Or.inr ⟨acc, cb, inFn, he ▸ hsub⟩
    · exact ih n st h
  | app_fn _ _ _ ih => exact ih
  | app_arg _ _ _ ih => exact ih
  | fan_aux1 _ _ _ _ ih => exact ih
  | fan_aux2 _ _ _ _ ih => exact ih
  | fan_prin_false _ _ _ _ ih => exact ih
  | fan_prin_true _ _ _ _ ih => exact ih

theorem keys_lt (c : Ctx g d f l) {t : Endpoint} {acc cs cb inFn}
    (hR : RBReach g color wlab t acc cs cb inFn) : ∀ p ∈ cb, p.1 < g.nodes.length := by
  intro ⟨n, st⟩ h
  have hk := (el_global hR n st h).1
  exact c.wf.active_of_kindOf_ne_dead (by rw [hk]; decide)

theorem lookup_mem {l : NodeId} {st : List (Nat × Bool)} :
    ∀ {cb : List (NodeId × List (Nat × Bool))}, cb.lookup l = some st → (l, st) ∈ cb
  | [], h => by simp [List.lookup] at h
  | (m, t) :: cb, h => by
    by_cases hm : l = m
    · subst hm
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      subst h; simp
    · simp only [List.lookup, beq_false_of_ne hm] at h
      exact List.mem_cons_of_mem _ (lookup_mem h)

end Old


theorem bp_ne_prin (b : Bool) : bp b ≠ .prin := by cases b <;> simp [bp]

/-! ## Forward simulation of the colored, labeled readback -/

section Forward

variable {g : Net} {d : NodeId → Bool} {f l : NodeId}
  {color : NodeId → Nat} {wlab : Endpoint → Label}

/-- Motive of the forward simulation (guarded by reachability, which supplies the invariants). -/
def FwdMot (g : Net) (color : NodeId → Nat) (wlab : Endpoint → Label) (f l : NodeId)
    (e : Endpoint) (acc : Label) (cs : List (Nat × Bool)) (bs : List (NodeId × List Bool))
    (u : LTerm) : Prop :=
  ∀ cb inFn, bs = eraseBinders cb → RBReach g color wlab e acc cs cb inFn →
    (e.node ≠ f → e.node ≠ l →
      LReadbackIn (g.stepFanLam f l) (colorFL g color f) (wlabFL g wlab f l) e acc cs
        (eraseBinders (mapCB g.nodes.length l cb)) u) ∧
    (∀ b, e = ⟨f, bp b⟩ →
      LReadbackIn (g.stepFanLam f l) (colorFL g color f) (wlabFL g wlab f l)
        ⟨g.nodes.length + bn b, .prin⟩ (acc ++ wlab ⟨f, .prin⟩) cs
        (eraseBinders (mapCB g.nodes.length l cb)) u) ∧
    (∀ b cs', e = ⟨l, .prin⟩ → cs = (color f, b) :: cs' →
      LReadbackIn (g.stepFanLam f l) (colorFL g color f) (wlabFL g wlab f l)
        ⟨g.nodes.length + bn b, .prin⟩ acc cs'
        (eraseBinders (mapCB g.nodes.length l cb)) u) ∧
    (e = ⟨l, .aux1⟩ →
      LReadbackIn (g.stepFanLam f l) (colorFL g color f) (wlabFL g wlab f l)
        ⟨g.nodes.length + 2, .prin⟩ acc cs (eraseBinders (mapCB g.nodes.length l cb)) u)

/-- Departure along an old wire `x → g.get x`, rewired to `x' → g'.get x'`. -/
theorem depart (c : Ctx g d f l) {x x' : Endpoint} (hx : g.Active x) (hneg : epPol g d x = false)
    (hcl : (x.node ≠ f ∧ x.node ≠ l ∧ x' = x) ∨
      (x = ⟨l, .aux2⟩ ∧ x' = ⟨g.nodes.length + 3, .prin⟩))
    {P : Label} {cs cb inFn u}
    (hR : RBReach g color wlab (g.get x) (P ++ wlab x) cs cb inFn)
    (hm : FwdMot g color wlab f l (g.get x) (P ++ wlab x) cs (eraseBinders cb) u) :
    LReadbackIn (g.stepFanLam f l) (colorFL g color f) (wlabFL g wlab f l)
      ((g.stepFanLam f l).get x') (P ++ wlabFL g wlab f l x') cs
      (eraseBinders (mapCB g.nodes.length l cb)) u := by
  have hcl' : (x.node ≠ f ∧ x.node ≠ l) ∨ x = ⟨l, .aux2⟩ := by
    rcases hcl with ⟨h1, h2, _⟩ | ⟨h, _⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr h
  have hget : (g.stepFanLam f l).get x' = phiFL g.nodes.length f l (g.get x) := by
    rcases hcl with ⟨h1, h2, rfl⟩ | ⟨rfl, rfl⟩
    · exact c.get_old (c.active_old hx h1 h2) hx.1
    · exact c.get_new_prin 3 (by decide)
  have hw : wlabFL g wlab f l x' = wlab x ++ extF g wlab f x := by
    rcases hcl with ⟨_, _, rfl⟩ | ⟨rfl, rfl⟩
    · exact wlabFL_old hx.1
    · exact wlabFL_new 3
  have hnf := Ctx.not_faux_of_out hcl' c.ne
  obtain ⟨m1, m2, _, m4⟩ := hm cb inFn rfl hR
  rw [hget, hw]
  rcases c.get_class hx hneg hcl' with ⟨o1, o2⟩ | ⟨b, hb⟩ | hb
  · rw [phi_out o1 o2, extF_nil hnf (fun b h => o1 (by rw [h])), List.append_nil]
    exact m1 o1 o2
  · rw [hb, phi_faux, extF_get hb, ← List.append_assoc]
    exact m2 b hb
  · rw [hb, phi_l1 c.ne,
      extF_nil hnf (fun b h => c.ne (congrArg Endpoint.node (hb.symm.trans h)).symm),
      List.append_nil]
    exact m4 hb

theorem lt_of_kind (c : Ctx g d f l) {n : NodeId} {k : NodeKind} (hk : g.kindOf n = k)
    (hk' : k ≠ .dead) : n < g.nodes.length :=
  c.wf.active_of_kindOf_ne_dead (by rw [hk]; exact hk')

/-- Forward simulation: every colored labeled readback derivation of `g` (from a reachable state)
transports to `stepFanLam f l`, with the same labeled term. -/
theorem forward (c : Ctx g d f l) {K : Nat} {dp : NodeId → Bool} {ty : Endpoint → PortType}
    {u₀ : LTerm} {Done : List Label}
    (hs : EAL1State g K d dp ty color wlab u₀ Done) (hdpl : dp l = true)
    {e acc cs bs u} (h : LReadbackIn g color wlab e acc cs bs u) :
    FwdMot g color wlab f l e acc cs bs u := by
  have hrb := hs.readback
  induction h with
  | @lam_prin e acc cs binders body hk hp hrec ih =>
    intro cb inFn hbs hR
    subst hbs
    have hR1 := RBSub.lam_prin hR hk hp
    have hxA : g.Active ⟨e.node, .aux2⟩ := c.actK hk (Or.inl rfl) _
    have hneg : epPol g d ⟨e.node, .aux2⟩ = false := by simp [epPol, hk]
    have hlt := lt_of_kind c hk (by decide)
    refine ⟨fun h1 h2 => ?_, fun b he => ?_, fun b cs' he hcs => ?_, fun he => ?_⟩
    · refine LReadbackIn.lam_prin ((c.kind_old hlt h1 h2).trans hk) hp ?_
      have := depart c hxA hneg (Or.inl ⟨h1, h2, rfl⟩) (P := []) hR1 ih
      rw [mapCB_cons, mapE_ne cs h2] at this
      exact this
    · have := congrArg Endpoint.node he; simp only at this; rw [this, c.hf] at hk; cases hk
    · subst he hcs
      obtain ⟨b₀, cs₀, A, hcs₀, hn, _, _⟩ := lprin_cs c hrb hR
      simp only [List.cons.injEq, Prod.mk.injEq, true_and] at hcs₀
      obtain ⟨rfl, rfl⟩ := hcs₀
      refine LReadbackIn.lam_prin (c.kind_N b) rfl ?_
      dsimp only
      rw [c.get_copy2 b, wlabFL_int (bn b) (by decide : Port.aux2 ≠ .prin)]
      refine LReadbackIn.fan_aux_bp b c.kind_db rfl (by rw [colorFL_new]; exact hn) ?_
      dsimp only
      rw [colorFL_new]
      have := depart c hxA hneg (Or.inr ⟨rfl, rfl⟩) (P := []) hR1 ih
      rw [mapCB_cons, mapE_l] at this
      exact this
    · rw [he] at hp; cases hp
  | @lam_var e acc cs binders idx hk hp hlook =>
    intro cb inFn hbs hR
    subst hbs
    have hlt := lt_of_kind c hk (by decide)
    refine ⟨fun h1 h2 => ?_, fun b he => ?_, fun b cs' he _ => ?_, fun he => ?_⟩
    · refine LReadbackIn.lam_var ((c.kind_old hlt h1 h2).trans hk) hp ?_
      rw [lookupBinder_mapCB_other h2 (by nomega) (by nomega)]
      exact hlook
    · have := congrArg Endpoint.node he; simp only at this; rw [this, c.hf] at hk; cases hk
    · rw [he] at hp; cases hp
    · subst he
      have hd1 := hs.d1_exact l acc cs cb inFn c.hl hdpl hR
      obtain ⟨_, acc', cb', inFn', hRl, _⟩ := el_global hR l cs hd1
      obtain ⟨b, cs', _, rfl, _, _, _⟩ := lprin_cs c hrb hRl
      have hall : ∀ t, (l, t) ∈ cb → ∃ b' t', t = (color f, b') :: t' := by
        intro t ht
        obtain ⟨_, _, _, _, hRt, _⟩ := el_global hR l t ht
        obtain ⟨b', t', _, hteq, _, _, _⟩ := lprin_cs c hrb hRt
        exact ⟨b', t', hteq⟩
      refine LReadbackIn.fan_prin_bp b c.kind_dv rfl (colorFL_new 2) ?_
      dsimp only
      rw [c.get_dv b, wlabFL_int 2 (bp_ne_prin b), List.append_nil]
      refine LReadbackIn.lam_var (c.kind_N b) rfl ?_
      dsimp only
      rw [lookupBinder_mapCB_l cb 0 (keys_lt c hR) hall hd1]
      exact hlook
  | @app e acc cs binders fn ar hk hp hf ha ihf iha =>
    intro cb inFn hbs hR
    subst hbs
    have hlt := lt_of_kind c hk (by decide)
    refine ⟨fun h1 h2 => ?_, fun b he => ?_, fun b cs' he _ => ?_, fun he => ?_⟩
    · have hpA : g.Active ⟨e.node, .prin⟩ := c.actK hk (Or.inr (Or.inl rfl)) _
      have haA : g.Active ⟨e.node, .aux2⟩ := c.actK hk (Or.inr (Or.inl rfl)) _
      have hpn : epPol g d ⟨e.node, .prin⟩ = false := by simp [epPol, hk]
      have han : epPol g d ⟨e.node, .aux2⟩ = false := by simp [epPol, hk]
      exact LReadbackIn.app ((c.kind_old hlt h1 h2).trans hk) hp
        (depart c hpA hpn (Or.inl ⟨h1, h2, rfl⟩) (P := []) (RBSub.app_fn hR hk hp) ihf)
        (depart c haA han (Or.inl ⟨h1, h2, rfl⟩) (P := []) (RBSub.app_arg hR hk hp) iha)
    · have := congrArg Endpoint.node he; simp only at this; rw [this, c.hf] at hk; cases hk
    · have := congrArg Endpoint.node he; simp only at this; rw [this, c.hl] at hk; cases hk
    · have := congrArg Endpoint.node he; simp only at this; rw [this, c.hl] at hk; cases hk
  | @fan_aux1 e acc cs binders u hk hp hnot hrec ih =>
    intro cb inFn hbs hR
    subst hbs
    have hR1 := RBSub.fan_aux1 hR hk hp hnot
    have hlt := lt_of_kind c hk (by decide)
    refine ⟨fun h1 h2 => ?_, fun b he => ?_, fun b cs' he _ => ?_, fun he => ?_⟩
    · have hpos := (RBReach.active_and_pol_true c.wf c.pol hR).2
      have hde : d e.node = true := by simpa [epPol, hk, hp] using hpos
      have hxA : g.Active ⟨e.node, .prin⟩ := c.actK hk (Or.inr (Or.inr rfl)) _
      have hneg : epPol g d ⟨e.node, .prin⟩ = false := by simp [epPol, hk, hde]
      refine LReadbackIn.fan_aux1 ((c.kind_old hlt h1 h2).trans hk) hp
        (by rw [colorFL_old hlt]; exact hnot) ?_
      rw [colorFL_old hlt]
      exact depart c hxA hneg (Or.inl ⟨h1, h2, rfl⟩) (P := acc) hR1 ih
    · subst he
      have hb : b = false := by cases b <;> simp_all [bp]
      subst hb
      have := (ih cb inFn rfl hR1).2.2.1 false cs c.pr rfl
      exact this
    · rw [he] at hp; cases hp
    · have := congrArg Endpoint.node he; simp only at this; rw [this, c.hl] at hk; cases hk
  | @fan_aux2 e acc cs binders u hk hp hnot hrec ih =>
    intro cb inFn hbs hR
    subst hbs
    have hR1 := RBSub.fan_aux2 hR hk hp hnot
    have hlt := lt_of_kind c hk (by decide)
    refine ⟨fun h1 h2 => ?_, fun b he => ?_, fun b cs' he _ => ?_, fun he => ?_⟩
    · have hpos := (RBReach.active_and_pol_true c.wf c.pol hR).2
      have hde : d e.node = true := by simpa [epPol, hk, hp] using hpos
      have hxA : g.Active ⟨e.node, .prin⟩ := c.actK hk (Or.inr (Or.inr rfl)) _
      have hneg : epPol g d ⟨e.node, .prin⟩ = false := by simp [epPol, hk, hde]
      refine LReadbackIn.fan_aux2 ((c.kind_old hlt h1 h2).trans hk) hp
        (by rw [colorFL_old hlt]; exact hnot) ?_
      rw [colorFL_old hlt]
      exact depart c hxA hneg (Or.inl ⟨h1, h2, rfl⟩) (P := acc) hR1 ih
    · subst he
      have hb : b = true := by cases b <;> simp_all [bp]
      subst hb
      have := (ih cb inFn rfl hR1).2.2.1 true cs c.pr rfl
      exact this
    · rw [he] at hp; cases hp
    · have := congrArg Endpoint.node he; simp only at this; rw [this, c.hl] at hk; cases hk
  | @fan_prin_false e acc col cs binders u hk hp hc hrec ih =>
    intro cb inFn hbs hR
    subst hbs
    have hR1 := RBSub.fan_prin_false hR hk hp hc
    have hlt := lt_of_kind c hk (by decide)
    refine ⟨fun h1 h2 => ?_, fun b he => ?_, fun b cs' he _ => ?_, fun he => ?_⟩
    · have hpos := (RBReach.active_and_pol_true c.wf c.pol hR).2
      have hde : d e.node = false := by simpa [epPol, hk, hp] using hpos
      have hxA : g.Active ⟨e.node, .aux1⟩ := c.actK hk (Or.inr (Or.inr rfl)) _
      have hneg : epPol g d ⟨e.node, .aux1⟩ = false := by simp [epPol, hk, hde]
      exact LReadbackIn.fan_prin_false ((c.kind_old hlt h1 h2).trans hk) hp
        (by rw [colorFL_old hlt]; exact hc)
        (depart c hxA hneg (Or.inl ⟨h1, h2, rfl⟩) (P := acc) hR1 ih)
    · rw [he] at hp; exact absurd hp (bp_ne_prin b)
    · have := congrArg Endpoint.node he; simp only at this; rw [this, c.hl] at hk; cases hk
    · rw [he] at hp; cases hp
  | @fan_prin_true e acc col cs binders u hk hp hc hrec ih =>
    intro cb inFn hbs hR
    subst hbs
    have hR1 := RBSub.fan_prin_true hR hk hp hc
    have hlt := lt_of_kind c hk (by decide)
    refine ⟨fun h1 h2 => ?_, fun b he => ?_, fun b cs' he _ => ?_, fun he => ?_⟩
    · have hpos := (RBReach.active_and_pol_true c.wf c.pol hR).2
      have hde : d e.node = false := by simpa [epPol, hk, hp] using hpos
      have hxA : g.Active ⟨e.node, .aux2⟩ := c.actK hk (Or.inr (Or.inr rfl)) _
      have hneg : epPol g d ⟨e.node, .aux2⟩ = false := by simp [epPol, hk, hde]
      exact LReadbackIn.fan_prin_true ((c.kind_old hlt h1 h2).trans hk) hp
        (by rw [colorFL_old hlt]; exact hc)
        (depart c hxA hneg (Or.inl ⟨h1, h2, rfl⟩) (P := acc) hR1 ih)
    · rw [he] at hp; exact absurd hp (bp_ne_prin b)
    · have := congrArg Endpoint.node he; simp only at this; rw [this, c.hl] at hk; cases hk
    · rw [he] at hp; cases hp

/-- The `readback` field after `stepFanLam`. -/
theorem readback_root (c : Ctx g d f l) {K : Nat} {dp : NodeId → Bool}
    {ty : Endpoint → PortType} {u : LTerm} {Done : List Label}
    (hs : EAL1State g K d dp ty color wlab u Done) (hdpl : dp l = true) :
    LReadbackIn (g.stepFanLam f l) (colorFL g color f) (wlabFL g wlab f l)
      ((g.stepFanLam f l).get ⟨0, .prin⟩) (wlabFL g wlab f l ⟨0, .prin⟩) [] [] u :=
  depart c c.rootA c.root_neg (Or.inl ⟨c.root_ne_f, c.root_ne_l, rfl⟩) (P := []) (cb := [])
    (inFn := false) .refl (forward c hs hdpl hs.readback)

end Forward


/-! ## Reverse simulation: paths of `stepFanLam f l` are paths of `g` -/

/-- Endpoint/stack correspondence between new and old states (fan-walk level). -/
inductive WRel (N : Nat) (f l : NodeId) (c : Nat) :
    Endpoint → List (Nat × Bool) → Endpoint → List (Nat × Bool) → Prop
  | out {e : Endpoint} {cs} : e.node ≠ f → e.node ≠ l → e.node < N → WRel N f l c e cs e cs
  | lprin {cs} (b : Bool) : WRel N f l c ⟨N + bn b, .prin⟩ cs ⟨l, .prin⟩ ((c, b) :: cs)
  | dvprin {cs} : WRel N f l c ⟨N + 2, .prin⟩ cs ⟨l, .aux1⟩ cs
  | laux1 {cs} (b : Bool) : WRel N f l c ⟨N + bn b, .aux1⟩ cs ⟨l, .aux1⟩ ((c, b) :: cs)

/-- Full readback-state correspondence: either a `WRel` state with the same label, mapped binder
stack and flag, or a state at `db.aux_b` just after entering copy `b` (old side: still at `l.prin`). -/
def Rel (N : Nat) (f l : NodeId) (c : Nat) (e' : Endpoint) (acc' : Label)
    (cs' : List (Nat × Bool)) (cb' : List (NodeId × List (Nat × Bool))) (inFn' : Bool)
    (e : Endpoint) (acc : Label) (cs : List (Nat × Bool))
    (cb : List (NodeId × List (Nat × Bool))) (inFn : Bool) : Prop :=
  (WRel N f l c e' cs' e cs ∧ acc' = acc ∧ cb' = mapCB N l cb ∧ inFn' = inFn) ∨
  (∃ b, e' = ⟨N + 3, bp b⟩ ∧ acc' = [] ∧ e = ⟨l, .prin⟩ ∧ cs = (c, b) :: cs' ∧
    cb' = (N + bn b, cs') :: mapCB N l cb ∧ inFn' = false)

section Reverse

variable {g : Net} {d : NodeId → Bool} {f l : NodeId}
  {color : NodeId → Nat} {wlab : Endpoint → Label} {u₀ : LTerm}

/-- Crossing a rewired wire: the old continuation is a short fan walk. -/
theorem cross (c : Ctx g d f l)
    (hrb : LReadbackIn g color wlab (g.get ⟨0, .prin⟩) (wlab ⟨0, .prin⟩) [] [] u₀)
    {x x' : Endpoint} (hx : g.Active x) (hneg : epPol g d x = false)
    (hcl : (x.node ≠ f ∧ x.node ≠ l ∧ x' = x) ∨
      (x = ⟨l, .aux2⟩ ∧ x' = ⟨g.nodes.length + 3, .prin⟩))
    {A cs cb inFn} (hR : RBReach g color wlab (g.get x) A cs cb inFn) :
    ∃ t s cst, FanWalk g color wlab (g.get x) cs t s cst ∧
      wlab x ++ s = wlabFL g wlab f l x' ∧
      WRel g.nodes.length f l (color f) ((g.stepFanLam f l).get x') cs t cst := by
  have hcl' : (x.node ≠ f ∧ x.node ≠ l) ∨ x = ⟨l, .aux2⟩ := by
    rcases hcl with ⟨h1, h2, _⟩ | ⟨h, _⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr h
  have hget : (g.stepFanLam f l).get x' = phiFL g.nodes.length f l (g.get x) := by
    rcases hcl with ⟨h1, h2, rfl⟩ | ⟨rfl, rfl⟩
    · exact c.get_old (c.active_old hx h1 h2) hx.1
    · exact c.get_new_prin 3 (by decide)
  have hw : wlabFL g wlab f l x' = wlab x ++ extF g wlab f x := by
    rcases hcl with ⟨_, _, rfl⟩ | ⟨rfl, rfl⟩
    · exact wlabFL_old hx.1
    · exact wlabFL_new 3
  have hnf := Ctx.not_faux_of_out hcl' c.ne
  rw [hget, hw]
  rcases c.get_class hx hneg hcl' with ⟨o1, o2⟩ | ⟨b, hb⟩ | hb
  · refine ⟨g.get x, [], cs, .nil, ?_, ?_⟩
    · rw [extF_nil hnf (fun b h => o1 (by rw [h]))]
    · rw [phi_out o1 o2]
      exact .out o1 o2 (c.wf.target_active x hx).1
  · rw [hb] at hR
    have hn := cond_f c hrb hR
    have hwk := FanWalk.aux_bp b (FanWalk.nil (g := g) (color := color) (wlab := wlab)
      (e := ⟨f, bp b⟩) (cs := cs)) c.hf rfl hn
    dsimp only at hwk
    rw [c.pr, List.nil_append] at hwk
    refine ⟨⟨l, .prin⟩, wlab ⟨f, .prin⟩, (color f, b) :: cs, by rw [hb]; exact hwk, ?_, ?_⟩
    · rw [extF_get hb]
    · rw [hb, phi_faux]; exact .lprin b
  · refine ⟨g.get x, [], cs, .nil, ?_, ?_⟩
    · rw [extF_nil hnf (fun b h => c.ne (congrArg Endpoint.node (hb.symm.trans h)).symm)]
    · rw [hb, phi_l1 c.ne]; exact .dvprin

theorem cross_rel (c : Ctx g d f l)
    (hrb : LReadbackIn g color wlab (g.get ⟨0, .prin⟩) (wlab ⟨0, .prin⟩) [] [] u₀)
    {x x' : Endpoint} (hx : g.Active x) (hneg : epPol g d x = false)
    (hcl : (x.node ≠ f ∧ x.node ≠ l ∧ x' = x) ∨
      (x = ⟨l, .aux2⟩ ∧ x' = ⟨g.nodes.length + 3, .prin⟩))
    {s₀ : Endpoint} {A₀ cs₀ cb₀ inFn₀} {P cs cb inFn}
    (hR₀ : RBReach g color wlab s₀ A₀ cs₀ cb₀ inFn₀)
    (hsub : RBSub g color wlab s₀ A₀ cs₀ cb₀ inFn₀ (g.get x) (P ++ wlab x) cs cb inFn) :
    ∃ e acc cs₁ cb₁ inFn₁,
      Rel g.nodes.length f l (color f) ((g.stepFanLam f l).get x') (P ++ wlabFL g wlab f l x')
        cs (mapCB g.nodes.length l cb) inFn e acc cs₁ cb₁ inFn₁ ∧
      RBSub g color wlab s₀ A₀ cs₀ cb₀ inFn₀ e acc cs₁ cb₁ inFn₁ := by
  obtain ⟨t, s, cst, hwk, hlab, hwr⟩ := cross c hrb hx hneg hcl (RBSub.trans hR₀ hsub)
  refine ⟨t, P ++ wlab x ++ s, cst, cb, inFn, Or.inl ⟨hwr, ?_, rfl, rfl⟩,
    RBSub.trans hsub (FF.FanWalk.toRBSub hwk _ cb inFn)⟩
  rw [← hlab, List.append_assoc]

theorem reverse (c : Ctx g d f l)
    (hrb : LReadbackIn g color wlab (g.get ⟨0, .prin⟩) (wlab ⟨0, .prin⟩) [] [] u₀)
    {e₀' : Endpoint} {acc₀' cs₀' cb₀' inFn₀'} {e₀ : Endpoint} {acc₀ cs₀ cb₀ inFn₀}
    (hR₀ : RBReach g color wlab e₀ acc₀ cs₀ cb₀ inFn₀)
    (hrel₀ : Rel g.nodes.length f l (color f) e₀' acc₀' cs₀' cb₀' inFn₀' e₀ acc₀ cs₀ cb₀ inFn₀)
    {e' : Endpoint} {acc' cs' cb' inFn'}
    (h : RBSub (g.stepFanLam f l) (colorFL g color f) (wlabFL g wlab f l)
      e₀' acc₀' cs₀' cb₀' inFn₀' e' acc' cs' cb' inFn') :
    ∃ e acc cs cb inFn,
      Rel g.nodes.length f l (color f) e' acc' cs' cb' inFn' e acc cs cb inFn ∧
      RBSub g color wlab e₀ acc₀ cs₀ cb₀ inFn₀ e acc cs cb inFn := by
  induction h with
  | refl => exact ⟨_, _, _, _, _, hrel₀, .refl⟩
  | @lam_prin e' acc' cs' cb' inFn' _ hk' hp' ih =>
    obtain ⟨e, acc, cs, cb, inFn, hrel, hsub⟩ := ih
    rcases hrel with ⟨hw, rfl, rfl, rfl⟩ | ⟨b, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases hw with
      | out h1 h2 hlt =>
        have hk : g.kindOf e'.node = .lam := (c.kind_old hlt h1 h2).symm.trans hk'
        have hs1 := RBSub.lam_prin hsub hk hp'
        have hxA : g.Active ⟨e'.node, .aux2⟩ := c.actK hk (Or.inl rfl) _
        have hneg : epPol g d ⟨e'.node, .aux2⟩ = false := by simp [epPol, hk]
        have := cross_rel c hrb hxA hneg (Or.inl ⟨h1, h2, rfl⟩) (P := []) hR₀ hs1
        simp only [List.nil_append, mapCB_cons, mapE_ne _ h2] at this
        exact this
      | lprin b =>
        refine ⟨_, _, _, _, _, Or.inr ⟨b, ?_, ?_, rfl, rfl, rfl, rfl⟩, hsub⟩
        · exact c.get_copy2 b
        · exact wlabFL_int _ (by decide)
      | dvprin => rw [c.kind_dv] at hk'; cases hk'
      | laux1 b => cases hp'
    · rw [c.kind_db] at hk'; cases hk'
  | @app_fn e' acc' cs' cb' inFn' _ hk' hp' ih =>
    obtain ⟨e, acc, cs, cb, inFn, hrel, hsub⟩ := ih
    rcases hrel with ⟨hw, rfl, rfl, rfl⟩ | ⟨b, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases hw with
      | out h1 h2 hlt =>
        have hk : g.kindOf e'.node = .app := (c.kind_old hlt h1 h2).symm.trans hk'
        have hs1 := RBSub.app_fn hsub hk hp'
        have hxA : g.Active ⟨e'.node, .prin⟩ := c.actK hk (Or.inr (Or.inl rfl)) _
        have hneg : epPol g d ⟨e'.node, .prin⟩ = false := by simp [epPol, hk]
        have := cross_rel c hrb hxA hneg (Or.inl ⟨h1, h2, rfl⟩) (P := []) hR₀ hs1
        simp only [List.nil_append] at this
        exact this
      | lprin b => rw [c.kind_N] at hk'; cases hk'
      | dvprin => rw [c.kind_dv] at hk'; cases hk'
      | laux1 b => rw [c.kind_N] at hk'; cases hk'
    · rw [c.kind_db] at hk'; cases hk'
  | @app_arg e' acc' cs' cb' inFn' _ hk' hp' ih =>
    obtain ⟨e, acc, cs, cb, inFn, hrel, hsub⟩ := ih
    rcases hrel with ⟨hw, rfl, rfl, rfl⟩ | ⟨b, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases hw with
      | out h1 h2 hlt =>
        have hk : g.kindOf e'.node = .app := (c.kind_old hlt h1 h2).symm.trans hk'
        have hs1 := RBSub.app_arg hsub hk hp'
        have hxA : g.Active ⟨e'.node, .aux2⟩ := c.actK hk (Or.inr (Or.inl rfl)) _
        have hneg : epPol g d ⟨e'.node, .aux2⟩ = false := by simp [epPol, hk]
        have := cross_rel c hrb hxA hneg (Or.inl ⟨h1, h2, rfl⟩) (P := []) hR₀ hs1
        simp only [List.nil_append] at this
        exact this
      | lprin b => rw [c.kind_N] at hk'; cases hk'
      | dvprin => rw [c.kind_dv] at hk'; cases hk'
      | laux1 b => rw [c.kind_N] at hk'; cases hk'
    · rw [c.kind_db] at hk'; cases hk'
  | @fan_aux1 e' acc' cs' cb' inFn' _ hk' hp' hn' ih =>
    obtain ⟨e, acc, cs, cb, inFn, hrel, hsub⟩ := ih
    rcases hrel with ⟨hw, rfl, rfl, rfl⟩ | ⟨b, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases hw with
      | out h1 h2 hlt =>
        have hk : g.kindOf e'.node = .fan := (c.kind_old hlt h1 h2).symm.trans hk'
        rw [colorFL_old hlt] at hn' ⊢
        have hpos := (RBReach.active_and_pol_true c.wf c.pol (RBSub.trans hR₀ hsub)).2
        have hde : d e'.node = true := by simpa [epPol, hk, hp'] using hpos
        have hs1 := RBSub.fan_aux1 hsub hk hp' hn'
        have hxA : g.Active ⟨e'.node, .prin⟩ := c.actK hk (Or.inr (Or.inr rfl)) _
        have hneg : epPol g d ⟨e'.node, .prin⟩ = false := by simp [epPol, hk, hde]
        exact cross_rel c hrb hxA hneg (Or.inl ⟨h1, h2, rfl⟩) (P := acc') hR₀ hs1
      | lprin b => rw [c.kind_N] at hk'; cases hk'
      | dvprin => cases hp'
      | laux1 b => rw [c.kind_N] at hk'; cases hk'
    · have hb : b = false := by cases b <;> simp_all [bp]
      subst hb
      have hs1 := RBSub.lam_prin hsub c.hl rfl
      have hxA : g.Active ⟨l, .aux2⟩ := c.actl _
      have := cross_rel c hrb hxA c.pol_l2 (Or.inr ⟨rfl, rfl⟩) (P := []) hR₀ hs1
      simp only [List.nil_append, mapCB_cons, mapE_l] at this
      dsimp only
      rw [colorFL_new]
      exact this
  | @fan_aux2 e' acc' cs' cb' inFn' _ hk' hp' hn' ih =>
    obtain ⟨e, acc, cs, cb, inFn, hrel, hsub⟩ := ih
    rcases hrel with ⟨hw, rfl, rfl, rfl⟩ | ⟨b, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases hw with
      | out h1 h2 hlt =>
        have hk : g.kindOf e'.node = .fan := (c.kind_old hlt h1 h2).symm.trans hk'
        rw [colorFL_old hlt] at hn' ⊢
        have hpos := (RBReach.active_and_pol_true c.wf c.pol (RBSub.trans hR₀ hsub)).2
        have hde : d e'.node = true := by simpa [epPol, hk, hp'] using hpos
        have hs1 := RBSub.fan_aux2 hsub hk hp' hn'
        have hxA : g.Active ⟨e'.node, .prin⟩ := c.actK hk (Or.inr (Or.inr rfl)) _
        have hneg : epPol g d ⟨e'.node, .prin⟩ = false := by simp [epPol, hk, hde]
        exact cross_rel c hrb hxA hneg (Or.inl ⟨h1, h2, rfl⟩) (P := acc') hR₀ hs1
      | lprin b => rw [c.kind_N] at hk'; cases hk'
      | dvprin => cases hp'
      | laux1 b => rw [c.kind_N] at hk'; cases hk'
    · have hb : b = true := by cases b <;> simp_all [bp]
      subst hb
      have hs1 := RBSub.lam_prin hsub c.hl rfl
      have hxA : g.Active ⟨l, .aux2⟩ := c.actl _
      have := cross_rel c hrb hxA c.pol_l2 (Or.inr ⟨rfl, rfl⟩) (P := []) hR₀ hs1
      simp only [List.nil_append, mapCB_cons, mapE_l] at this
      dsimp only
      rw [colorFL_new]
      exact this
  | @fan_prin_false e' acc' col cs' cb' inFn' _ hk' hp' hc' ih =>
    obtain ⟨e, acc, cs, cb, inFn, hrel, hsub⟩ := ih
    rcases hrel with ⟨hw, rfl, rfl, rfl⟩ | ⟨b, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases hw with
      | out h1 h2 hlt =>
        have hk : g.kindOf e'.node = .fan := (c.kind_old hlt h1 h2).symm.trans hk'
        rw [colorFL_old hlt] at hc'
        have hpos := (RBReach.active_and_pol_true c.wf c.pol (RBSub.trans hR₀ hsub)).2
        have hde : d e'.node = false := by simpa [epPol, hk, hp'] using hpos
        have hs1 := RBSub.fan_prin_false hsub hk hp' hc'
        have hxA : g.Active ⟨e'.node, .aux1⟩ := c.actK hk (Or.inr (Or.inr rfl)) _
        have hneg : epPol g d ⟨e'.node, .aux1⟩ = false := by simp [epPol, hk, hde]
        exact cross_rel c hrb hxA hneg (Or.inl ⟨h1, h2, rfl⟩) (P := acc') hR₀ hs1
      | lprin b => rw [c.kind_N] at hk'; cases hk'
      | dvprin =>
        rw [colorFL_new] at hc'
        subst hc'
        refine ⟨_, _, _, _, _, Or.inl ⟨?_, ?_, rfl, rfl⟩, hsub⟩
        · have hdv : (g.stepFanLam f l).get ⟨g.nodes.length + 2, .aux1⟩ =
              ⟨g.nodes.length + bn false, .aux1⟩ := c.get_dv false
          dsimp only
          rw [hdv]
          exact .laux1 false
        · rw [wlabFL_int 2 (by decide), List.append_nil]
      | laux1 b => rw [c.kind_N] at hk'; cases hk'
    · exact absurd hp' (bp_ne_prin b)
  | @fan_prin_true e' acc' col cs' cb' inFn' _ hk' hp' hc' ih =>
    obtain ⟨e, acc, cs, cb, inFn, hrel, hsub⟩ := ih
    rcases hrel with ⟨hw, rfl, rfl, rfl⟩ | ⟨b, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases hw with
      | out h1 h2 hlt =>
        have hk : g.kindOf e'.node = .fan := (c.kind_old hlt h1 h2).symm.trans hk'
        rw [colorFL_old hlt] at hc'
        have hpos := (RBReach.active_and_pol_true c.wf c.pol (RBSub.trans hR₀ hsub)).2
        have hde : d e'.node = false := by simpa [epPol, hk, hp'] using hpos
        have hs1 := RBSub.fan_prin_true hsub hk hp' hc'
        have hxA : g.Active ⟨e'.node, .aux2⟩ := c.actK hk (Or.inr (Or.inr rfl)) _
        have hneg : epPol g d ⟨e'.node, .aux2⟩ = false := by simp [epPol, hk, hde]
        exact cross_rel c hrb hxA hneg (Or.inl ⟨h1, h2, rfl⟩) (P := acc') hR₀ hs1
      | lprin b => rw [c.kind_N] at hk'; cases hk'
      | dvprin =>
        rw [colorFL_new] at hc'
        subst hc'
        refine ⟨_, _, _, _, _, Or.inl ⟨?_, ?_, rfl, rfl⟩, hsub⟩
        · have hdv : (g.stepFanLam f l).get ⟨g.nodes.length + 2, .aux2⟩ =
              ⟨g.nodes.length + bn true, .aux1⟩ := c.get_dv true
          dsimp only
          rw [hdv]
          exact .laux1 true
        · rw [wlabFL_int 2 (by decide), List.append_nil]
      | laux1 b => rw [c.kind_N] at hk'; cases hk'
    · exact absurd hp' (bp_ne_prin b)

/-- Reachable states of the new net correspond to reachable states of the old net. -/
theorem reach_rev (c : Ctx g d f l)
    (hrb : LReadbackIn g color wlab (g.get ⟨0, .prin⟩) (wlab ⟨0, .prin⟩) [] [] u₀)
    {e' : Endpoint} {acc' cs' cb' inFn'}
    (h : RBReach (g.stepFanLam f l) (colorFL g color f) (wlabFL g wlab f l) e' acc' cs' cb' inFn') :
    ∃ e acc cs cb inFn,
      Rel g.nodes.length f l (color f) e' acc' cs' cb' inFn' e acc cs cb inFn ∧
      RBReach g color wlab e acc cs cb inFn := by
  obtain ⟨e₀, acc₀, cs₀, cb₀, inFn₀, hrel₀, hsub₀⟩ :=
    cross_rel c hrb c.rootA c.root_neg (Or.inl ⟨c.root_ne_f, c.root_ne_l, rfl⟩) (P := [])
      (cs := []) (cb := []) (inFn := false) (RBSub.refl) RBSub.refl
  obtain ⟨e, acc, cs, cb, inFn, hrel, hsub⟩ := reverse c hrb hsub₀ hrel₀ h
  exact ⟨e, acc, cs, cb, inFn, hrel, RBSub.trans hsub₀ hsub⟩

/-- Reverse simulation of fan walks from a `WRel`-related reachable start. -/
theorem fw_rev (c : Ctx g d f l)
    (hrb : LReadbackIn g color wlab (g.get ⟨0, .prin⟩) (wlab ⟨0, .prin⟩) [] [] u₀)
    {s₀' s₀ : Endpoint} {cs₀' cs₀} (hw₀ : WRel g.nodes.length f l (color f) s₀' cs₀' s₀ cs₀)
    {A cb inFn} (hR₀ : RBReach g color wlab s₀ A cs₀ cb inFn)
    {t' : Endpoint} {suf' cst'}
    (h : FanWalk (g.stepFanLam f l) (colorFL g color f) (wlabFL g wlab f l) s₀' cs₀' t' suf' cst') :
    ∃ t suf cst, FanWalk g color wlab s₀ cs₀ t suf cst ∧ suf = suf' ∧
      WRel g.nodes.length f l (color f) t' cst' t cst := by
  induction h with
  | nil => exact ⟨s₀, [], cs₀, .nil, rfl, hw₀⟩
  | @aux1 e' suf' cs' _ hk' hp' hn' ih =>
    obtain ⟨t, suf, cst, hwk, rfl, hw⟩ := ih
    cases hw with
    | out h1 h2 hlt =>
      have hk : g.kindOf e'.node = .fan := (c.kind_old hlt h1 h2).symm.trans hk'
      rw [colorFL_old hlt] at hn' ⊢
      have hRe := RBSub.trans hR₀ (FF.FanWalk.toRBSub hwk A cb inFn)
      have hpos := (RBReach.active_and_pol_true c.wf c.pol hRe).2
      have hde : d e'.node = true := by simpa [epPol, hk, hp'] using hpos
      have hw1 := FanWalk.aux1 hwk hk hp' hn'
      have hxA : g.Active ⟨e'.node, .prin⟩ := c.actK hk (Or.inr (Or.inr rfl)) _
      have hneg : epPol g d ⟨e'.node, .prin⟩ = false := by simp [epPol, hk, hde]
      obtain ⟨t2, s2, cst2, hwk2, hlab, hw2⟩ := cross c hrb hxA hneg (Or.inl ⟨h1, h2, rfl⟩)
        (RBSub.trans hR₀ (FF.FanWalk.toRBSub hw1 A cb inFn))
      refine ⟨t2, _, cst2, FF.FanWalk.trans hw1 hwk2, ?_, hw2⟩
      rw [← hlab, List.append_assoc]
    | lprin b => rw [c.kind_N] at hk'; cases hk'
    | dvprin => cases hp'
    | laux1 b => rw [c.kind_N] at hk'; cases hk'
  | @aux2 e' suf' cs' _ hk' hp' hn' ih =>
    obtain ⟨t, suf, cst, hwk, rfl, hw⟩ := ih
    cases hw with
    | out h1 h2 hlt =>
      have hk : g.kindOf e'.node = .fan := (c.kind_old hlt h1 h2).symm.trans hk'
      rw [colorFL_old hlt] at hn' ⊢
      have hRe := RBSub.trans hR₀ (FF.FanWalk.toRBSub hwk A cb inFn)
      have hpos := (RBReach.active_and_pol_true c.wf c.pol hRe).2
      have hde : d e'.node = true := by simpa [epPol, hk, hp'] using hpos
      have hw1 := FanWalk.aux2 hwk hk hp' hn'
      have hxA : g.Active ⟨e'.node, .prin⟩ := c.actK hk (Or.inr (Or.inr rfl)) _
      have hneg : epPol g d ⟨e'.node, .prin⟩ = false := by simp [epPol, hk, hde]
      obtain ⟨t2, s2, cst2, hwk2, hlab, hw2⟩ := cross c hrb hxA hneg (Or.inl ⟨h1, h2, rfl⟩)
        (RBSub.trans hR₀ (FF.FanWalk.toRBSub hw1 A cb inFn))
      refine ⟨t2, _, cst2, FF.FanWalk.trans hw1 hwk2, ?_, hw2⟩
      rw [← hlab, List.append_assoc]
    | lprin b => rw [c.kind_N] at hk'; cases hk'
    | dvprin => cases hp'
    | laux1 b => rw [c.kind_N] at hk'; cases hk'
  | @prin_false e' suf' col cs' _ hk' hp' hc' ih =>
    obtain ⟨t, suf, cst, hwk, rfl, hw⟩ := ih
    cases hw with
    | out h1 h2 hlt =>
      have hk : g.kindOf e'.node = .fan := (c.kind_old hlt h1 h2).symm.trans hk'
      rw [colorFL_old hlt] at hc'
      have hRe := RBSub.trans hR₀ (FF.FanWalk.toRBSub hwk A cb inFn)
      have hpos := (RBReach.active_and_pol_true c.wf c.pol hRe).2
      have hde : d e'.node = false := by simpa [epPol, hk, hp'] using hpos
      have hw1 := FanWalk.prin_false hwk hk hp' hc'
      have hxA : g.Active ⟨e'.node, .aux1⟩ := c.actK hk (Or.inr (Or.inr rfl)) _
      have hneg : epPol g d ⟨e'.node, .aux1⟩ = false := by simp [epPol, hk, hde]
      obtain ⟨t2, s2, cst2, hwk2, hlab, hw2⟩ := cross c hrb hxA hneg (Or.inl ⟨h1, h2, rfl⟩)
        (RBSub.trans hR₀ (FF.FanWalk.toRBSub hw1 A cb inFn))
      refine ⟨t2, _, cst2, FF.FanWalk.trans hw1 hwk2, ?_, hw2⟩
      rw [← hlab, List.append_assoc]
    | lprin b => rw [c.kind_N] at hk'; cases hk'
    | dvprin =>
      rw [colorFL_new] at hc'
      subst hc'
      refine ⟨_, _, _, hwk, ?_, ?_⟩
      · rw [wlabFL_int 2 (by decide), List.append_nil]
      · have hdv : (g.stepFanLam f l).get ⟨g.nodes.length + 2, .aux1⟩ =
            ⟨g.nodes.length + bn false, .aux1⟩ := c.get_dv false
        dsimp only
        rw [hdv]
        exact .laux1 false
    | laux1 b => rw [c.kind_N] at hk'; cases hk'
  | @prin_true e' suf' col cs' _ hk' hp' hc' ih =>
    obtain ⟨t, suf, cst, hwk, rfl, hw⟩ := ih
    cases hw with
    | out h1 h2 hlt =>
      have hk : g.kindOf e'.node = .fan := (c.kind_old hlt h1 h2).symm.trans hk'
      rw [colorFL_old hlt] at hc'
      have hRe := RBSub.trans hR₀ (FF.FanWalk.toRBSub hwk A cb inFn)
      have hpos := (RBReach.active_and_pol_true c.wf c.pol hRe).2
      have hde : d e'.node = false := by simpa [epPol, hk, hp'] using hpos
      have hw1 := FanWalk.prin_true hwk hk hp' hc'
      have hxA : g.Active ⟨e'.node, .aux2⟩ := c.actK hk (Or.inr (Or.inr rfl)) _
      have hneg : epPol g d ⟨e'.node, .aux2⟩ = false := by simp [epPol, hk, hde]
      obtain ⟨t2, s2, cst2, hwk2, hlab, hw2⟩ := cross c hrb hxA hneg (Or.inl ⟨h1, h2, rfl⟩)
        (RBSub.trans hR₀ (FF.FanWalk.toRBSub hw1 A cb inFn))
      refine ⟨t2, _, cst2, FF.FanWalk.trans hw1 hwk2, ?_, hw2⟩
      rw [← hlab, List.append_assoc]
    | lprin b => rw [c.kind_N] at hk'; cases hk'
    | dvprin =>
      rw [colorFL_new] at hc'
      subst hc'
      refine ⟨_, _, _, hwk, ?_, ?_⟩
      · rw [wlabFL_int 2 (by decide), List.append_nil]
      · have hdv : (g.stepFanLam f l).get ⟨g.nodes.length + 2, .aux2⟩ =
            ⟨g.nodes.length + bn true, .aux1⟩ := c.get_dv true
        dsimp only
        rw [hdv]
        exact .laux1 true
    | laux1 b => rw [c.kind_N] at hk'; cases hk'

end Reverse


/-! ## Inversion of the state correspondence -/

theorem rel_cases {N : Nat} {f l : NodeId} {c' : Nat} {e' : Endpoint} {acc' cs' cb' inFn'}
    {e : Endpoint} {acc cs cb inFn}
    (h : Rel N f l c' e' acc' cs' cb' inFn' e acc cs cb inFn) :
    (e'.node < N ∧ e'.node ≠ f ∧ e'.node ≠ l ∧ e' = e ∧ acc' = acc ∧ cs' = cs ∧
      cb' = mapCB N l cb ∧ inFn' = inFn) ∨
    (∃ b, e' = ⟨N + bn b, .prin⟩ ∧ e = ⟨l, .prin⟩ ∧ acc' = acc ∧ cs = (c', b) :: cs' ∧
      cb' = mapCB N l cb ∧ inFn' = inFn) ∨
    (e' = ⟨N + 2, .prin⟩ ∧ e = ⟨l, .aux1⟩ ∧ acc' = acc ∧ cs' = cs ∧
      cb' = mapCB N l cb ∧ inFn' = inFn) ∨
    (∃ b, e' = ⟨N + bn b, .aux1⟩ ∧ e = ⟨l, .aux1⟩ ∧ acc' = acc ∧ cs = (c', b) :: cs' ∧
      cb' = mapCB N l cb ∧ inFn' = inFn) ∨
    (∃ b, e' = ⟨N + 3, bp b⟩ ∧ acc' = [] ∧ e = ⟨l, .prin⟩ ∧ cs = (c', b) :: cs' ∧
      cb' = (N + bn b, cs') :: mapCB N l cb ∧ inFn' = false) := by
  rcases h with ⟨hw, h1, h2, h3⟩ | h
  · cases hw with
    | out o1 o2 o3 => exact Or.inl ⟨o3, o1, o2, rfl, h1, rfl, h2, h3⟩
    | lprin b => exact Or.inr (Or.inl ⟨b, rfl, rfl, h1, rfl, h2, h3⟩)
    | dvprin => exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h1, rfl, h2, h3⟩))
    | laux1 b => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, rfl, rfl, h1, rfl, h2, h3⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

theorem rel_out {N : Nat} {f l : NodeId} {c' : Nat} {e' : Endpoint} {acc' cs' cb' inFn'}
    {e : Endpoint} {acc cs cb inFn}
    (h : Rel N f l c' e' acc' cs' cb' inFn' e acc cs cb inFn) (hlt : e'.node < N) :
    e'.node ≠ f ∧ e'.node ≠ l ∧ e' = e ∧ acc' = acc ∧ cs' = cs ∧ cb' = mapCB N l cb ∧
      inFn' = inFn := by
  rcases rel_cases h with ⟨_, h1, h2, h3⟩ | ⟨b, he, -⟩ | ⟨he, -⟩ | ⟨b, he, -⟩ | ⟨b, he, -⟩
  · exact ⟨h1, h2, h3⟩
  all_goals (subst he; dsimp only at hlt; nomega)

/-- The old endpoint of a `WRel`-related new endpoint. -/
def oldE (N : Nat) (l : NodeId) (t : Endpoint) : Endpoint :=
  if t.node < N then t
  else if t.port = .prin ∧ t.node ≠ N + 2 then ⟨l, .prin⟩ else ⟨l, .aux1⟩

theorem wrel_oldE {N : Nat} {f l : NodeId} {c' : Nat} {t : Endpoint} {cs' e cs}
    (h : WRel N f l c' t cs' e cs) : e = oldE N l t := by
  cases h with
  | out _ _ hlt => simp [oldE, hlt]
  | lprin b =>
    have h1 : ¬ (N + bn b < N) := by omega
    have h2 : bn b ≠ 2 := by cases b <;> simp
    simp [oldE, h1, h2]
  | dvprin =>
    have h1 : ¬ (N + 2 < N) := by omega
    simp [oldE, h1]
  | laux1 b =>
    have h1 : ¬ (N + bn b < N) := by omega
    simp [oldE, h1]

theorem idc_old {g : Net} {dp : NodeId → Bool} {i : NodeId} (h : i < g.nodes.length) :
    isDepth1Commute g dp i = dp i := by simp [isDepth1Commute, h]

theorem idc_lt {g : Net} {dp : NodeId → Bool} {i : NodeId} (h : isDepth1Commute g dp i = false) :
    i < g.nodes.length := by
  unfold isDepth1Commute at h
  split at h
  · assumption
  · cases h

theorem fdc_old {g : Net} {d : NodeId → Bool} {i : NodeId} (h : i < g.nodes.length) :
    fanDirCommute g d i = d i := by
  have h2 : i ≠ g.nodes.length + 2 := by nomega
  have h3 : i ≠ g.nodes.length + 3 := by nomega
  simp [fanDirCommute, h2, h3]

theorem fdc_dv {g : Net} {d : NodeId → Bool} : fanDirCommute g d (g.nodes.length + 2) = false := by
  simp [fanDirCommute]

theorem fdc_db {g : Net} {d : NodeId → Bool} : fanDirCommute g d (g.nodes.length + 3) = true := by
  simp [fanDirCommute]

theorem fanwalk_lam {g : Net} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {e₀ : Endpoint} {cs₀ t suf cs} (h : FanWalk g color wlab e₀ cs₀ t suf cs)
    (hk : g.kindOf e₀.node = .lam) : t = e₀ := by
  induction h with
  | nil => rfl
  | aux1 _ hk' _ _ ih => rw [ih, hk] at hk'; cases hk'
  | aux2 _ hk' _ _ ih => rw [ih, hk] at hk'; cases hk'
  | prin_false _ hk' _ _ ih => rw [ih, hk] at hk'; cases hk'
  | prin_true _ hk' _ _ ih => rw [ih, hk] at hk'; cases hk'

/-! ## The invariant fields after `stepFanLam` -/

section Fields

variable {g : Net} {d : NodeId → Bool} {f l : NodeId}
  {color : NodeId → Nat} {wlab : Endpoint → Label}
  {K : Nat} {dp : NodeId → Bool} {ty : Endpoint → PortType} {u : LTerm} {Done : List Label}

theorem wrel_lfp (c : Ctx g d f l) {t' : Endpoint} {cs' t cs}
    (hw : WRel g.nodes.length f l (color f) t' cs' t cs)
    (hL : isLamOrFanPlus (g.stepFanLam f l) (fanDirCommute g d) t') : isLamOrFanPlus g d t := by
  cases hw with
  | out h1 h2 hlt =>
    simpa only [isLamOrFanPlus, c.kind_old hlt h1 h2, fdc_old hlt] using hL
  | lprin b => exact Or.inl ⟨c.hl, rfl⟩
  | dvprin =>
    exfalso
    rcases hL with ⟨hk, _⟩ | ⟨_, hd, _⟩
    · dsimp only at hk; rw [c.kind_dv] at hk; cases hk
    · dsimp only at hd; rw [fdc_dv] at hd; cases hd
  | laux1 b =>
    exfalso
    rcases hL with ⟨_, hp⟩ | ⟨hk, _⟩
    · cases hp
    · dsimp only at hk; rw [c.kind_N] at hk; cases hk

theorem f_color_lt (c : Ctx g d f l) (hs : EAL1State g K d dp ty color wlab u Done) :
    ∀ f', (g.stepFanLam f l).kindOf f' = .fan → colorFL g color f f' < K := by
  intro f' hk
  by_cases hlt : f' < g.nodes.length
  · obtain ⟨_, _, hk'⟩ := c.live hlt (by rw [hk]; decide)
    rw [colorFL_old hlt]; exact hs.color_lt f' (hk'.symm.trans hk)
  · simp only [colorFL, hlt, ↓reduceIte]; exact hs.color_lt f c.hf

theorem extF_symm (c : Ctx g d f l) {y : Endpoint} (hy : g.Active y) :
    extF g wlab f (g.get y) = extF g wlab f y := by
  unfold extF
  rw [c.wf.symm y hy]
  have : (g.get y = ⟨f, .aux1⟩ ∨ g.get y = ⟨f, .aux2⟩ ∨ y = ⟨f, .aux1⟩ ∨ y = ⟨f, .aux2⟩) ↔
      (y = ⟨f, .aux1⟩ ∨ y = ⟨f, .aux2⟩ ∨ g.get y = ⟨f, .aux1⟩ ∨ g.get y = ⟨f, .aux2⟩) := by tauto
  simp only [this]

theorem wlabFL_phi (c : Ctx g d f l) {z : Endpoint} (hz : z.node < g.nodes.length)
    (h1 : z ≠ ⟨f, .prin⟩) (h2 : z ≠ ⟨l, .prin⟩) :
    wlabFL g wlab f l (phiFL g.nodes.length f l z) = wlab z ++ extF g wlab f z := by
  obtain ⟨n, p⟩ := z
  by_cases hnf : n = f
  · subst hnf
    cases p with
    | prin => exact absurd rfl h1
    | aux1 =>
      rw [show (⟨n, .aux1⟩ : Endpoint) = ⟨n, bp false⟩ from rfl, phi_faux, wlabFL_new]; rfl
    | aux2 =>
      rw [show (⟨n, .aux2⟩ : Endpoint) = ⟨n, bp true⟩ from rfl, phi_faux, wlabFL_new]; rfl
  by_cases hnl : n = l
  · subst hnl
    cases p with
    | prin => exact absurd rfl h2
    | aux1 => rw [phi_l1 c.ne, wlabFL_new]; rfl
    | aux2 => rw [phi_l2 c.ne, wlabFL_new]; rfl
  · rw [phi_out hnf hnl, wlabFL_old hz]

theorem f_wlab_symm (c : Ctx g d f l) (hsymm : ∀ e, g.Active e → wlab (g.get e) = wlab e) :
    ∀ e, (g.stepFanLam f l).Active e →
      wlabFL g wlab f l ((g.stepFanLam f l).get e) = wlabFL g wlab f l e := by
  have key : ∀ y : Endpoint, g.Active y → y ≠ ⟨f, .prin⟩ → y ≠ ⟨l, .prin⟩ →
      wlabFL g wlab f l (phiFL g.nodes.length f l (g.get y)) = wlab y ++ extF g wlab f y := by
    intro y hy h1 h2
    have hgy := c.wf.target_active y hy
    rw [wlabFL_phi c hgy.1, hsymm y hy, extF_symm c hy]
    · intro h; apply h2
      have := c.wf.symm y hy; rw [h, c.pr] at this; exact this.symm
    · intro h; apply h1
      have := c.wf.symm y hy; rw [h, c.pr'] at this; exact this.symm
  intro e he
  by_cases hlt : e.node < g.nodes.length
  · obtain ⟨h1, h2, hk⟩ := c.live hlt (fun h => by
      have := he.2; rw [h] at this; simp [NodeKind.hasPort] at this)
    have hA : g.Active e := ⟨hlt, by rw [← hk]; exact he.2⟩
    rw [c.get_old he hlt, wlabFL_old hlt]
    exact key e hA (fun h => h1 (by rw [h])) (fun h => h2 (by rw [h]))
  · obtain ⟨n, p⟩ := e
    simp only at hlt
    have hj : n < g.nodes.length + 4 := by
      by_contra h'
      have := he.2; dsimp only at this
      rw [c.kind_big (by nomega)] at this; simp [NodeKind.hasPort] at this
    obtain ⟨j, hj4, rfl⟩ : ∃ j, j < 4 ∧ n = g.nodes.length + j :=
      ⟨n - g.nodes.length, by nomega, by nomega⟩
    by_cases hp : p = .prin
    · subst hp
      rw [c.get_new_prin j hj4, wlabFL_new j]
      obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by nomega
      · exact key _ (c.actf _) (by simp [bnd]) (by simp [bnd, c.ne])
      · exact key _ (c.actf _) (by simp [bnd]) (by simp [bnd, c.ne])
      · exact key _ (c.actl _) (by simp [bnd, Ne.symm c.ne]) (by simp [bnd])
      · exact key _ (c.actl _) (by simp [bnd, Ne.symm c.ne]) (by simp [bnd])
    · obtain ⟨j', p', -, hp', hget⟩ := c.get_int ⟨j, hj4⟩ p hp
      dsimp only at hget
      rw [hget, wlabFL_int _ hp', wlabFL_int _ hp]

theorem f_d1_exact (c : Ctx g d f l) (hs : EAL1State g K d dp ty color wlab u Done)
    (hdpl : dp l = true) :
    ∀ l' acc cs cb inFn, (g.stepFanLam f l).kindOf l' = .lam → isDepth1Commute g dp l' = true →
      RBReach (g.stepFanLam f l) (colorFL g color f) (wlabFL g wlab f l) ⟨l', .aux1⟩ acc cs cb inFn →
      (l', cs) ∈ cb := by
  intro l' acc cs cb inFn hk hdp hR
  obtain ⟨e, acc₀, cs₀, cb₀, inFn₀, hrel, hRo⟩ := reach_rev c hs.readback hR
  rcases rel_cases hrel with ⟨hlt, h1, h2, rfl, rfl, rfl, rfl, rfl⟩ | ⟨b, he, -⟩ | ⟨he, -⟩ |
      ⟨b, he, rfl, rfl, rfl, rfl, rfl⟩ | ⟨b, he, -⟩
  · dsimp only at hlt h1 h2
    have hk0 : g.kindOf l' = .lam := (c.kind_old hlt h1 h2).symm.trans hk
    have hdp0 : dp l' = true := by rwa [idc_old hlt] at hdp
    have hm := hs.d1_exact l' _ _ _ _ hk0 hdp0 hRo
    exact List.mem_map.mpr ⟨(l', cs), hm, mapE_ne cs h2⟩
  · simp at he
  · simp at he
  · simp only [Endpoint.mk.injEq, and_true] at he
    subst he
    have hm := hs.d1_exact l _ _ _ _ c.hl hdpl hRo
    exact List.mem_map.mpr ⟨(l, (color f, b) :: cs), hm, mapE_l (color f) b cs⟩
  · simp only [Endpoint.mk.injEq] at he
    rw [he.1, c.kind_db] at hk; cases hk

theorem f_d1_conf (c : Ctx g d f l) (hs : EAL1State g K d dp ty color wlab u Done)
    (hdpl : dp l = true) :
    ∀ l' acc₀ cs₀ cb₀ inFn₀ x accx csx cbx inFnx acc cb inFn,
      (g.stepFanLam f l).kindOf l' = .lam → isDepth1Commute g dp l' = true →
      RBReach (g.stepFanLam f l) (colorFL g color f) (wlabFL g wlab f l)
        ⟨l', .prin⟩ acc₀ cs₀ cb₀ inFn₀ →
      RBSub (g.stepFanLam f l) (colorFL g color f) (wlabFL g wlab f l)
        ((g.stepFanLam f l).get ⟨l', .aux2⟩) (wlabFL g wlab f l ⟨l', .aux2⟩) cs₀
        ((l', cs₀) :: cb₀) false x accx csx cbx inFnx →
      isDepth1Commute g dp x.node = false →
      RBSub (g.stepFanLam f l) (colorFL g color f) (wlabFL g wlab f l)
        x accx csx cbx inFnx ⟨l', .aux1⟩ acc cs₀ cb inFn → False := by
  intro l' acc₀ cs₀ cb₀ inFn₀ x accx csx cbx inFnx acc cb inFn hk hdp hR h1 hdx h2
  have hrb := hs.readback
  have hxlt := idc_lt hdx
  have hdx0 : dp x.node = false := by rwa [idc_old hxlt] at hdx
  obtain ⟨e₀, a₀, s₀, b₀, i₀, hrel, hRo⟩ := reach_rev c hrb hR
  rcases rel_cases hrel with ⟨hlt, o1, o2, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨b, he, rfl, rfl, rfl, rfl, rfl⟩ | ⟨he, -⟩ | ⟨b, he, -⟩ | ⟨b, he, -⟩
  · dsimp only at hlt o1 o2
    have hk0 : g.kindOf l' = .lam := (c.kind_old hlt o1 o2).symm.trans hk
    have hdp0 : dp l' = true := by rwa [idc_old hlt] at hdp
    have hxA : g.Active ⟨l', .aux2⟩ := c.actK hk0 (Or.inl rfl) _
    have hneg : epPol g d ⟨l', .aux2⟩ = false := by simp [epPol, hk0]
    have hRS : RBReach g color wlab (g.get ⟨l', .aux2⟩) ([] ++ wlab ⟨l', .aux2⟩) cs₀
        ((l', cs₀) :: b₀) false := RBSub.trans hRo (RBSub.lam_prin .refl hk0 rfl)
    obtain ⟨t₁, a₁, s₁, c₁, i₁, hrel₁, hsub₁⟩ :=
      cross_rel c hrb hxA hneg (Or.inl ⟨o1, o2, rfl⟩) (P := []) hRS .refl
    simp only [List.nil_append, mapCB_cons, mapE_ne _ o2] at hrel₁
    obtain ⟨tx, ax, sx, cx, ix, hrelx, hsubx⟩ := reverse c hrb (RBSub.trans hRS hsub₁) hrel₁ h1
    obtain ⟨x1, x2, rfl, rfl, rfl, rfl, rfl⟩ := rel_out hrelx hxlt
    have hRx := RBSub.trans (RBSub.trans hRS hsub₁) hsubx
    obtain ⟨t₂, a₂, s₂, c₂, i₂, hrel₂, hsub₂⟩ :=
      reverse c hrb hRx (Or.inl ⟨.out x1 x2 hxlt, rfl, rfl, rfl⟩) h2
    obtain ⟨-, -, rfl, rfl, rfl, -, rfl⟩ := rel_out hrel₂ hlt
    exact hs.d1_conf l' _ _ _ _ _ _ _ _ _ _ _ _ hk0 hdp0 hRo (RBSub.trans hsub₁ hsubx) hdx0 hsub₂
  · simp only [Endpoint.mk.injEq, and_true] at he
    subst he
    rw [c.get_copy2 b, wlabFL_int _ (by decide)] at h1
    obtain ⟨tx, ax, sx, cx, ix, hrelx, hsubx⟩ :=
      reverse c hrb hRo (Or.inr ⟨b, rfl, rfl, rfl, rfl, rfl, rfl⟩) h1
    obtain ⟨x1, x2, rfl, rfl, rfl, rfl, rfl⟩ := rel_out hrelx hxlt
    have hbody : RBSub g color wlab (g.get ⟨l, .aux2⟩) (wlab ⟨l, .aux2⟩) ((color f, b) :: cs₀)
        ((l, (color f, b) :: cs₀) :: b₀) false x accx csx cx inFnx := by
      rcases first_step_lam c.hl hsubx with ⟨hx, -⟩ | h
      · exact absurd (congrArg Endpoint.node hx) x2
      · exact h
    obtain ⟨t₂, a₂, s₂, c₂, i₂, hrel₂, hsub₂⟩ :=
      reverse c hrb (RBSub.trans hRo hsubx) (Or.inl ⟨.out x1 x2 hxlt, rfl, rfl, rfl⟩) h2
    rcases rel_cases hrel₂ with ⟨hlt2, -⟩ | ⟨b', he2, -⟩ | ⟨he2, -⟩ |
        ⟨b', he2, rfl, rfl, rfl, -⟩ | ⟨b', he2, -⟩
    · dsimp only at hlt2; nomega
    · simp at he2
    · simp at he2
    · simp only [Endpoint.mk.injEq, and_true] at he2
      have hbb : b = b' := bn_inj (Nat.add_left_cancel he2)
      subst hbb
      exact hs.d1_conf l _ _ _ _ _ _ _ _ _ _ _ _ c.hl hdpl hRo hbody hdx0 hsub₂
    · simp only [Endpoint.mk.injEq] at he2
      have := he2.1; cases b <;> simp at this
  · simp only [Endpoint.mk.injEq, and_true] at he
    rw [he, c.kind_dv] at hk; cases hk
  · simp at he
  · simp only [Endpoint.mk.injEq] at he
    exact absurd he.2 (fun h => bp_ne_prin b h.symm)

theorem no_lprin_base (c : Ctx g d f l) {s : Endpoint} {A₀ cs₀ cb₀ inFn₀}
    (hbal : ∀ e acc cs cb inFn, RBSub g color wlab s A₀ cs₀ cb₀ inFn₀ e acc cs cb inFn →
      ∃ pfx, cs = pfx ++ cs₀)
    (hsne : s ≠ ⟨l, .prin⟩) {acc cb inFn}
    (h : RBSub g color wlab s A₀ cs₀ cb₀ inFn₀ ⟨l, .prin⟩ acc cs₀ cb inFn) : False := by
  obtain ⟨b, cs', A, hcs, -, hsub⟩ := into_lprin c h hsne
  obtain ⟨pfx, hp⟩ := hbal _ _ _ _ _ hsub
  have h1 := congrArg List.length hcs
  have h2 := congrArg List.length hp
  simp only [List.length_cons, List.length_append] at h1 h2
  omega

theorem no_laux1_base (c : Ctx g d f l) (hs : EAL1State g K d dp ty color wlab u Done)
    (hdpl : dp l = true) {s : Endpoint} {A₀ cs₀ cb₀ inFn₀}
    (hRs : RBReach g color wlab s A₀ cs₀ cb₀ inFn₀)
    (hbal : ∀ e acc cs cb inFn, RBSub g color wlab s A₀ cs₀ cb₀ inFn₀ e acc cs cb inFn →
      ∃ pfx, cs = pfx ++ cs₀)
    (hsne : s ≠ ⟨l, .prin⟩)
    (hent : ∀ acc cb inFn, (l, cs₀) ∈ cb₀ →
      RBSub g color wlab s A₀ cs₀ cb₀ inFn₀ ⟨l, .aux1⟩ acc cs₀ cb inFn → False)
    {acc cb inFn} (h : RBSub g color wlab s A₀ cs₀ cb₀ inFn₀ ⟨l, .aux1⟩ acc cs₀ cb inFn) :
    False := by
  have hd1 := hs.d1_exact l acc cs₀ cb inFn c.hl hdpl (RBSub.trans hRs h)
  rcases el_rel h l cs₀ hd1 with hmem | ⟨acc', cb', inFn', hsub⟩
  · exact hent _ _ _ hmem h
  · exact no_lprin_base c hbal hsne hsub

/-- Shared conclusion of the two `d0_balanced` fields. -/
theorem d0_finish (c : Ctx g d f l) (hs : EAL1State g K d dp ty color wlab u Done)
    (hdpl : dp l = true) {s : Endpoint} {A₀ cs₀ cb₀ inFn₀}
    (hRs : RBReach g color wlab s A₀ cs₀ cb₀ inFn₀)
    (hbal : ∀ e acc cs cb inFn, RBSub g color wlab s A₀ cs₀ cb₀ inFn₀ e acc cs cb inFn →
      ∃ pfx, cs = pfx ++ cs₀)
    (hsne : s ≠ ⟨l, .prin⟩)
    (hent : ∀ acc cb inFn, (l, cs₀) ∈ cb₀ →
      RBSub g color wlab s A₀ cs₀ cb₀ inFn₀ ⟨l, .aux1⟩ acc cs₀ cb inFn → False)
    {e' : Endpoint} {acc' cs' cb' inFn'} {e : Endpoint} {acc cs cb inFn}
    (hrel : Rel g.nodes.length f l (color f) e' acc' cs' cb' inFn' e acc cs cb inFn)
    (hpath : RBSub g color wlab s A₀ cs₀ cb₀ inFn₀ e acc cs cb inFn) :
    ∃ pfx, cs' = pfx ++ cs₀ := by
  have pop : ∀ b, cs = (color f, b) :: cs' → (e = ⟨l, .prin⟩ ∨ e = ⟨l, .aux1⟩) →
      ∃ pfx, cs' = pfx ++ cs₀ := by
    intro b hcs he
    obtain ⟨pfx, hp⟩ := hbal _ _ _ _ _ hpath
    rw [hcs] at hp
    cases pfx with
    | nil =>
      exfalso
      rw [List.nil_append] at hp
      rw [hcs, hp] at hpath
      rcases he with rfl | rfl
      · exact no_lprin_base c hbal hsne hpath
      · exact no_laux1_base c hs hdpl hRs hbal hsne hent hpath
    | cons q pfx =>
      rw [List.cons_append, List.cons.injEq] at hp
      exact ⟨pfx, hp.2⟩
  rcases rel_cases hrel with ⟨-, -, -, -, -, rfl, -, -⟩ | ⟨b, -, he, -, hcs, -, -⟩ |
      ⟨-, -, -, rfl, -, -⟩ | ⟨b, -, he, -, hcs, -, -⟩ | ⟨b, -, -, he, hcs, -, -⟩
  · exact hbal _ _ _ _ _ hpath
  · exact pop b hcs (Or.inl he)
  · exact hbal _ _ _ _ _ hpath
  · exact pop b hcs (Or.inr he)
  · exact pop b hcs (Or.inl he)

theorem f_d0_lam (c : Ctx g d f l) (hs : EAL1State g K d dp ty color wlab u Done)
    (hdpl : dp l = true) :
    ∀ l' acc₀ cs₀ cb₀ inFn₀ e acc cs cb inFn,
      (g.stepFanLam f l).kindOf l' = .lam → isDepth1Commute g dp l' = false →
      RBReach (g.stepFanLam f l) (colorFL g color f) (wlabFL g wlab f l)
        ⟨l', .prin⟩ acc₀ cs₀ cb₀ inFn₀ →
      RBSub (g.stepFanLam f l) (colorFL g color f) (wlabFL g wlab f l)
        ((g.stepFanLam f l).get ⟨l', .aux2⟩) (wlabFL g wlab f l ⟨l', .aux2⟩) cs₀
        ((l', cs₀) :: cb₀) false e acc cs cb inFn →
      ∃ pfx, cs = pfx ++ cs₀ := by
  intro l' acc₀ cs₀ cb₀ inFn₀ e acc cs cb inFn hk hdp hR hsub
  have hrb := hs.readback
  have hlt := idc_lt hdp
  obtain ⟨e₀, a₀, s₀, b₀, i₀, hrel, hRo⟩ := reach_rev c hrb hR
  obtain ⟨o1, o2, rfl, rfl, rfl, rfl, rfl⟩ := rel_out hrel hlt
  dsimp only at o1 o2
  have hk0 : g.kindOf l' = .lam := (c.kind_old hlt o1 o2).symm.trans hk
  have hdp0 : dp l' = false := by rwa [idc_old hlt] at hdp
  have hxA : g.Active ⟨l', .aux2⟩ := c.actK hk0 (Or.inl rfl) _
  have hneg : epPol g d ⟨l', .aux2⟩ = false := by simp [epPol, hk0]
  have hRS : RBReach g color wlab (g.get ⟨l', .aux2⟩) ([] ++ wlab ⟨l', .aux2⟩) cs₀
      ((l', cs₀) :: b₀) false := RBSub.trans hRo (RBSub.lam_prin .refl hk0 rfl)
  obtain ⟨t₁, a₁, s₁, c₁, i₁, hrel₁, hsub₁⟩ :=
    cross_rel c hrb hxA hneg (Or.inl ⟨o1, o2, rfl⟩) (P := []) hRS .refl
  simp only [List.nil_append, mapCB_cons, mapE_ne _ o2] at hrel₁
  obtain ⟨t, a, s', cbt, it, hrelt, hsubt⟩ := reverse c hrb (RBSub.trans hRS hsub₁) hrel₁ hsub
  refine d0_finish c hs hdpl hRS
    (fun e acc cs cb inFn h => hs.d0_balanced_lam l' _ _ _ _ e acc cs cb inFn hk0 hdp0 hRo h)
    (fun h => o1 (congrArg Endpoint.node (c.eq_fprin_of_get hxA h))) ?_ hrelt
    (RBSub.trans hsub₁ hsubt)
  intro acc cb inFn hmem h
  rcases List.mem_cons.mp hmem with h' | h'
  · simp only [Prod.mk.injEq] at h'; exact o2 h'.1.symm
  · obtain ⟨-, accl, cbl, inFnl, hRl, hbody⟩ := el_global hRo l cs₀ h'
    exact hs.d1_conf l accl cs₀ cbl inFnl ⟨l', .prin⟩ _ _ _ _ acc cb inFn c.hl hdpl hRl hbody
      hdp0 (RBSub.trans (RBSub.lam_prin .refl hk0 rfl) h)

theorem f_d0_app (c : Ctx g d f l) (hs : EAL1State g K d dp ty color wlab u Done)
    (hdpl : dp l = true) :
    ∀ ap acc₀ cs₀ cb₀ inFn₀ e acc cs cb inFn,
      (g.stepFanLam f l).kindOf ap = .app → isDepth1Commute g dp ap = false →
      RBReach (g.stepFanLam f l) (colorFL g color f) (wlabFL g wlab f l)
        ⟨ap, .aux1⟩ acc₀ cs₀ cb₀ inFn₀ →
      RBSub (g.stepFanLam f l) (colorFL g color f) (wlabFL g wlab f l)
        ((g.stepFanLam f l).get ⟨ap, .aux2⟩) (wlabFL g wlab f l ⟨ap, .aux2⟩) cs₀ cb₀ false
        e acc cs cb inFn →
      ∃ pfx, cs = pfx ++ cs₀ := by
  intro ap acc₀ cs₀ cb₀ inFn₀ e acc cs cb inFn hk hdp hR hsub
  have hrb := hs.readback
  have hlt := idc_lt hdp
  obtain ⟨e₀, a₀, s₀, b₀, i₀, hrel, hRo⟩ := reach_rev c hrb hR
  obtain ⟨o1, o2, rfl, rfl, rfl, rfl, rfl⟩ := rel_out hrel hlt
  dsimp only at o1 o2
  have hk0 : g.kindOf ap = .app := (c.kind_old hlt o1 o2).symm.trans hk
  have hdp0 : dp ap = false := by rwa [idc_old hlt] at hdp
  have hxA : g.Active ⟨ap, .aux2⟩ := c.actK hk0 (Or.inr (Or.inl rfl)) _
  have hneg : epPol g d ⟨ap, .aux2⟩ = false := by simp [epPol, hk0]
  have hRS : RBReach g color wlab (g.get ⟨ap, .aux2⟩) ([] ++ wlab ⟨ap, .aux2⟩) cs₀ b₀ false :=
    RBSub.trans hRo (RBSub.app_arg .refl hk0 rfl)
  obtain ⟨t₁, a₁, s₁, c₁, i₁, hrel₁, hsub₁⟩ :=
    cross_rel c hrb hxA hneg (Or.inl ⟨o1, o2, rfl⟩) (P := []) hRS .refl
  simp only [List.nil_append] at hrel₁
  obtain ⟨t, a, s', cbt, it, hrelt, hsubt⟩ := reverse c hrb (RBSub.trans hRS hsub₁) hrel₁ hsub
  refine d0_finish c hs hdpl hRS
    (fun e acc cs cb inFn h => hs.d0_balanced_app ap _ _ _ _ e acc cs cb inFn hk0 hdp0 hRo h)
    (fun h => o1 (congrArg Endpoint.node (c.eq_fprin_of_get hxA h))) ?_ hrelt
    (RBSub.trans hsub₁ hsubt)
  intro acc cb inFn hmem h
  obtain ⟨-, accl, cbl, inFnl, hRl, hbody⟩ := el_global hRo l cs₀ hmem
  exact hs.d1_conf l accl cs₀ cbl inFnl ⟨ap, .aux1⟩ _ _ _ _ acc cb inFn c.hl hdpl hRl hbody
    hdp0 (RBSub.trans (RBSub.app_arg .refl hk0 rfl) h)

theorem f_io (c : Ctx g d f l) (hs : EAL1State g K d dp ty color wlab u Done) :
    ∀ l' col, (g.stepFanLam f l).kindOf l' = .lam → isDepth1Commute g dp l' = false → col < K →
      (∀ e acc cs cb inFn,
        RBReach (g.stepFanLam f l) (colorFL g color f) (wlabFL g wlab f l) e acc cs cb inFn →
        (g.stepFanLam f l).kindOf e.node = .fan → (e.port = .aux1 ∨ e.port = .aux2) →
        colorFL g color f e.node = col → l' ∈ cb.map Prod.fst) ∨
      (∀ acc cs cb inFn csLam pfx,
        RBReach (g.stepFanLam f l) (colorFL g color f) (wlabFL g wlab f l)
          ⟨l', .aux1⟩ acc cs cb inFn →
        lookupCBinder l' cs cb = some csLam →
        cs = pfx ++ csLam → col ∉ pfx.map Prod.fst) := by
  intro l' col hk hdp hcol
  have hrb := hs.readback
  have hlt := idc_lt hdp
  obtain ⟨o1, o2, hk'⟩ := c.live hlt (by rw [hk]; decide)
  have hk0 := hk'.symm.trans hk
  have hdp0 : dp l' = false := by rwa [idc_old hlt] at hdp
  have hN0 : l' ≠ g.nodes.length := by nomega
  have hN1 : l' ≠ g.nodes.length + 1 := by nomega
  rcases hs.inside_or_outside l' col hk0 hdp0 hcol with hA | hB
  · left
    intro e acc cs cb inFn hR hke hport hce
    obtain ⟨eo, ao, so, cbo, io, hrel, hRo⟩ := reach_rev c hrb hR
    rcases rel_cases hrel with ⟨hlt', h1, h2, rfl, rfl, rfl, rfl, rfl⟩ | ⟨b, rfl, -⟩ |
        ⟨rfl, -⟩ | ⟨b, rfl, -⟩ | ⟨b, rfl, -, rfl, rfl, rfl, -⟩
    · rw [mem_keys_mapCB o2 hN0 hN1]
      exact hA _ _ _ _ _ hRo ((c.kind_old hlt' h1 h2).symm.trans hke) hport
        (by rwa [colorFL_old hlt'] at hce)
    · rcases hport with h | h <;> cases h
    · rcases hport with h | h <;> cases h
    · dsimp only at hke; rw [c.kind_N] at hke; cases hke
    · obtain ⟨b', cs'', A, hcs, -, -, hRf⟩ := lprin_cs c hrb hRo
      have hc : color f = col := by rw [← hce]; dsimp only; rw [colorFL_new]
      have := hA ⟨f, bp b'⟩ A cs'' cbo _ hRf c.hf (by cases b' <;> simp [bp]) hc
      simp only [List.map_cons, List.mem_cons]
      right
      rw [mem_keys_mapCB o2 hN0 hN1]
      exact this
  · right
    intro acc cs cb inFn csLam pfx hR hlook hcs
    obtain ⟨eo, ao, so, cbo, io, hrel, hRo⟩ := reach_rev c hrb hR
    obtain ⟨-, -, rfl, rfl, rfl, rfl, rfl⟩ := rel_out hrel hlt
    rw [lookupCBinder_mapCB_other o2 hN0 hN1] at hlook
    exact hB _ _ _ _ _ _ hRo hlook hcs

theorem f_fn_lam (c : Ctx g d f l) (hs : EAL1State g K d dp ty color wlab u Done) :
    ∀ l₁ l₂ acc cs₁ cb₁ cs₂ cb₂,
      (g.stepFanLam f l).kindOf l₁ = .lam → (g.stepFanLam f l).kindOf l₂ = .lam →
      RBReach (g.stepFanLam f l) (colorFL g color f) (wlabFL g wlab f l)
        ⟨l₁, .prin⟩ acc cs₁ cb₁ true →
      RBReach (g.stepFanLam f l) (colorFL g color f) (wlabFL g wlab f l)
        ⟨l₂, .prin⟩ acc cs₂ cb₂ true →
      l₁ = l₂ := by
  intro l₁ l₂ acc cs₁ cb₁ cs₂ cb₂ hk1 hk2 hR1 hR2
  have hrb := hs.readback
  have cls : ∀ {l' : NodeId} {cs cb}, (g.stepFanLam f l).kindOf l' = .lam →
      RBReach (g.stepFanLam f l) (colorFL g color f) (wlabFL g wlab f l)
        ⟨l', .prin⟩ acc cs cb true →
      (g.kindOf l' = .lam ∧ ∃ cso cbo, RBReach g color wlab ⟨l', .prin⟩ acc cso cbo true) ∨
      (∃ b, l' = g.nodes.length + bn b ∧ ∃ cso cbo,
        RBReach g color wlab ⟨l, .prin⟩ acc ((color f, b) :: cso) cbo true) := by
    intro l' cs cb hk hR
    obtain ⟨eo, ao, so, cbo, io, hrel, hRo⟩ := reach_rev c hrb hR
    rcases rel_cases hrel with ⟨hlt, h1, h2, rfl, rfl, rfl, -, rfl⟩ |
        ⟨b, he, rfl, rfl, rfl, -, rfl⟩ | ⟨he, -⟩ | ⟨b, he, -⟩ | ⟨b, he, -⟩
    · dsimp only at hlt h1 h2
      exact Or.inl ⟨(c.kind_old hlt h1 h2).symm.trans hk, _, _, hRo⟩
    · simp only [Endpoint.mk.injEq, and_true] at he
      exact Or.inr ⟨b, he, _, _, hRo⟩
    · simp only [Endpoint.mk.injEq, and_true] at he; rw [he, c.kind_dv] at hk; cases hk
    · simp at he
    · simp only [Endpoint.mk.injEq] at he
      exact absurd he.2 (fun h => bp_ne_prin b h.symm)
  have hll : ∀ {l' : NodeId}, g.kindOf l' = .lam → l' ≠ l → l' ≠ l := fun _ h => h
  rcases cls hk1 hR1 with ⟨hk01, cso1, cbo1, hRo1⟩ | ⟨b1, rfl, cso1, cbo1, hRo1⟩ <;>
    rcases cls hk2 hR2 with ⟨hk02, cso2, cbo2, hRo2⟩ | ⟨b2, rfl, cso2, cbo2, hRo2⟩
  · exact hs.fn_lam_unique _ _ _ _ _ _ _ hk01 hk02 hRo1 hRo2
  · exfalso
    have := hs.fn_lam_unique _ _ _ _ _ _ _ hk01 c.hl hRo1 hRo2
    subst this
    obtain ⟨_, h2, _⟩ := c.live (lt_of_kind c hk01 (by decide)) (by rw [hk1]; decide)
    exact h2 rfl
  · exfalso
    have := hs.fn_lam_unique _ _ _ _ _ _ _ c.hl hk02 hRo1 hRo2
    subst this
    obtain ⟨_, h2, _⟩ := c.live (lt_of_kind c hk02 (by decide)) (by rw [hk2]; decide)
    exact h2 rfl
  · obtain ⟨b1', cs1', A1, hcs1, -, hacc1, hRf1⟩ := lprin_cs c hrb hRo1
    obtain ⟨b2', cs2', A2, hcs2, -, hacc2, hRf2⟩ := lprin_cs c hrb hRo2
    simp only [List.cons.injEq, Prod.mk.injEq, true_and] at hcs1 hcs2
    obtain ⟨rfl, rfl⟩ := hcs1
    obtain ⟨rfl, rfl⟩ := hcs2
    have hA : A1 = A2 := List.append_cancel_right (hacc1.symm.trans hacc2)
    subst hA
    cases b1 <;> cases b2
    · rfl
    · exact (hs.fn_fan_disjoint f _ _ _ _ _ c.hf c.df hRf1 hRf2).elim
    · exact (hs.fn_fan_disjoint f _ _ _ _ _ c.hf c.df hRf2 hRf1).elim
    · rfl

theorem f_fn_fan (c : Ctx g d f l) (hs : EAL1State g K d dp ty color wlab u Done) :
    ∀ f' acc cs₁ cb₁ cs₂ cb₂,
      (g.stepFanLam f l).kindOf f' = .fan → fanDirCommute g d f' = true →
      RBReach (g.stepFanLam f l) (colorFL g color f) (wlabFL g wlab f l)
        ⟨f', .aux1⟩ acc cs₁ cb₁ true →
      RBReach (g.stepFanLam f l) (colorFL g color f) (wlabFL g wlab f l)
        ⟨f', .aux2⟩ acc cs₂ cb₂ true →
      False := by
  intro f' acc cs₁ cb₁ cs₂ cb₂ hk hd hR1 hR2
  have hrb := hs.readback
  obtain ⟨eo, ao, so, cbo, io, hrel, hRo⟩ := reach_rev c hrb hR1
  rcases rel_cases hrel with ⟨hlt, h1, h2, rfl, rfl, rfl, -, rfl⟩ | ⟨b, he, -⟩ | ⟨he, -⟩ |
      ⟨b, he, -⟩ | ⟨b, -, -, -, -, -, hin⟩
  · dsimp only at hlt h1 h2
    obtain ⟨eo2, ao2, so2, cbo2, io2, hrel2, hRo2⟩ := reach_rev c hrb hR2
    obtain ⟨-, -, rfl, rfl, rfl, -, rfl⟩ := rel_out hrel2 hlt
    exact hs.fn_fan_disjoint f' _ _ _ _ _ ((c.kind_old hlt h1 h2).symm.trans hk)
      (by rwa [fdc_old hlt] at hd) hRo hRo2
  · simp at he
  · simp at he
  · simp only [Endpoint.mk.injEq, and_true] at he; rw [he, c.kind_N] at hk; cases hk
  · cases hin

theorem f_cofan (c : Ctx g d f l) (hs : EAL1State g K d dp ty color wlab u Done) :
    ∀ dv acc₁ cs₁ cb₁ inFn₁ suf₁ t₁ cs₁' acc₂ cs₂ cb₂ inFn₂ suf₂ t₂ cs₂',
      (g.stepFanLam f l).kindOf dv = .fan → fanDirCommute g d dv = false →
      RBReach (g.stepFanLam f l) (colorFL g color f) (wlabFL g wlab f l)
        ⟨dv, .prin⟩ acc₁ ((colorFL g color f dv, false) :: cs₁) cb₁ inFn₁ →
      FanWalk (g.stepFanLam f l) (colorFL g color f) (wlabFL g wlab f l)
        ((g.stepFanLam f l).get ⟨dv, .aux1⟩) cs₁ t₁ suf₁ cs₁' →
      RBReach (g.stepFanLam f l) (colorFL g color f) (wlabFL g wlab f l)
        ⟨dv, .prin⟩ acc₂ ((colorFL g color f dv, true) :: cs₂) cb₂ inFn₂ →
      FanWalk (g.stepFanLam f l) (colorFL g color f) (wlabFL g wlab f l)
        ((g.stepFanLam f l).get ⟨dv, .aux2⟩) cs₂ t₂ suf₂ cs₂' →
      wlabFL g wlab f l ⟨dv, .aux1⟩ ++ suf₁ = wlabFL g wlab f l ⟨dv, .aux2⟩ ++ suf₂ →
      t₁ ≠ t₂ ∧ ¬ (isLamOrFanPlus (g.stepFanLam f l) (fanDirCommute g d) t₁ ∧
        isLamOrFanPlus (g.stepFanLam f l) (fanDirCommute g d) t₂) := by
  intro dv acc₁ cs₁ cb₁ inFn₁ suf₁ t₁ cs₁' acc₂ cs₂ cb₂ inFn₂ suf₂ t₂ cs₂' hk hd hR1 hw1 hR2 hw2 heq
  have hrb := hs.readback
  by_cases hlt : dv < g.nodes.length
  · obtain ⟨h1, h2, hk'⟩ := c.live hlt (by rw [hk]; decide)
    have hk0 := hk'.symm.trans hk
    have hd0 : d dv = false := by rwa [fdc_old hlt] at hd
    rw [colorFL_old hlt] at hR1 hR2
    have side : ∀ (b : Bool) {acc cs cb inFn t suf cs'},
        RBReach g color wlab ⟨dv, .prin⟩ acc ((color dv, b) :: cs) cb inFn →
        FanWalk (g.stepFanLam f l) (colorFL g color f) (wlabFL g wlab f l)
          ((g.stepFanLam f l).get ⟨dv, bp b⟩) cs t suf cs' →
        ∃ tq sufo cso, FanWalk g color wlab (g.get ⟨dv, bp b⟩) cs tq sufo cso ∧
          wlab ⟨dv, bp b⟩ ++ sufo = wlabFL g wlab f l ⟨dv, bp b⟩ ++ suf ∧
          WRel g.nodes.length f l (color f) t cs' tq cso := by
      intro b acc cs cb inFn t suf cs' hRo hw
      have hxA : g.Active ⟨dv, bp b⟩ := c.actK hk0 (Or.inr (Or.inr rfl)) _
      have hneg : epPol g d ⟨dv, bp b⟩ = false := by cases b <;> simp [epPol, hk0, hd0, bp]
      have hS : RBReach g color wlab (g.get ⟨dv, bp b⟩) (acc ++ wlab ⟨dv, bp b⟩) cs cb inFn := by
        cases b
        · exact RBSub.fan_prin_false hRo hk0 rfl rfl
        · exact RBSub.fan_prin_true hRo hk0 rfl rfl
      obtain ⟨t₀, s₀, cst₀, hwk₀, hlab, hwr⟩ := cross c hrb hxA hneg (Or.inl ⟨h1, h2, rfl⟩) hS
      obtain ⟨tq, sufo, cso, hwk, hsuf, hwr2⟩ :=
        fw_rev c hrb hwr (RBSub.trans hS (FF.FanWalk.toRBSub hwk₀ _ cb inFn)) hw
      refine ⟨tq, s₀ ++ sufo, cso, FF.FanWalk.trans hwk₀ hwk, ?_, hwr2⟩
      rw [← List.append_assoc, hlab, hsuf]
    obtain ⟨eo1, ao1, so1, cbo1, io1, hrel1, hRo1⟩ := reach_rev c hrb hR1
    obtain ⟨-, -, rfl, rfl, rfl, -, rfl⟩ := rel_out hrel1 hlt
    obtain ⟨eo2, ao2, so2, cbo2, io2, hrel2, hRo2⟩ := reach_rev c hrb hR2
    obtain ⟨-, -, rfl, rfl, rfl, -, rfl⟩ := rel_out hrel2 hlt
    obtain ⟨tq1, sufo1, cso1, hwk1, hl1, hwr1⟩ := side false hRo1 hw1
    obtain ⟨tq2, sufo2, cso2, hwk2, hl2, hwr2⟩ := side true hRo2 hw2
    have heq' : wlab ⟨dv, .aux1⟩ ++ sufo1 = wlab ⟨dv, .aux2⟩ ++ sufo2 :=
      hl1.trans (heq.trans hl2.symm)
    obtain ⟨hne, hnot⟩ := hs.cofan_disjoint dv _ _ _ _ _ tq1 cso1 _ _ _ _ _ tq2 cso2 hk0 hd0
      hRo1 hwk1 hRo2 hwk2 heq'
    refine ⟨fun ht => hne ?_, fun ⟨l1, l2⟩ => hnot ⟨wrel_lfp c hwr1 l1, wrel_lfp c hwr2 l2⟩⟩
    subst ht
    rw [wrel_oldE hwr1, wrel_oldE hwr2]
  · have hj : dv < g.nodes.length + 4 := by
      by_contra h'; rw [c.kind_big (by nomega)] at hk; cases hk
    obtain ⟨j, hj4, rfl⟩ : ∃ j, j < 4 ∧ dv = g.nodes.length + j :=
      ⟨dv - g.nodes.length, by nomega, by nomega⟩
    obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by nomega
    · rw [c.kind_new 0 (by decide)] at hk; simp at hk
    · rw [c.kind_new 1 (by decide)] at hk; simp at hk
    · have g1 : (g.stepFanLam f l).get ⟨g.nodes.length + 2, .aux1⟩ =
          ⟨g.nodes.length + bn false, .aux1⟩ := c.get_dv false
      have g2 : (g.stepFanLam f l).get ⟨g.nodes.length + 2, .aux2⟩ =
          ⟨g.nodes.length + bn true, .aux1⟩ := c.get_dv true
      rw [g1] at hw1
      rw [g2] at hw2
      have e1 := fanwalk_lam hw1 (c.kind_N false)
      have e2 := fanwalk_lam hw2 (c.kind_N true)
      subst e1 e2
      refine ⟨by simp, fun ⟨l1, _⟩ => ?_⟩
      rcases l1 with ⟨_, hp⟩ | ⟨hk1, _⟩
      · cases hp
      · dsimp only at hk1; rw [c.kind_N false] at hk1; cases hk1
    · rw [fdc_db] at hd; cases hd

theorem f_fan_zero (c : Ctx g d f l) (hs : EAL1State g K d dp ty color wlab u Done) :
    ∀ f' p₁ p₂ acc cs cb inFn cs',
      (g.stepFanLam f l).kindOf f' = .fan → fanDirCommute g d f' = true →
      p₁ ≠ .prin → p₂ ≠ .prin → p₁ ≠ p₂ →
      RBReach (g.stepFanLam f l) (colorFL g color f) (wlabFL g wlab f l) ⟨f', p₁⟩ acc cs cb inFn →
      FanWalk (g.stepFanLam f l) (colorFL g color f) (wlabFL g wlab f l)
        ⟨f', p₁⟩ cs ⟨f', p₂⟩ [] cs' → False := by
  intro f' p₁ p₂ acc cs cb inFn cs' hk hd hp1 hp2 hne hR hw
  have hrb := hs.readback
  by_cases hlt : f' < g.nodes.length
  · obtain ⟨eo, ao, so, cbo, io, hrel, hRo⟩ := reach_rev c hrb hR
    obtain ⟨o1, o2, rfl, rfl, rfl, -, rfl⟩ := rel_out hrel hlt
    obtain ⟨tq, sufo, cso, hwk, hlab, hwr⟩ := fw_rev c hrb (.out o1 o2 hlt) hRo hw
    have h1 : tq = ⟨f', p₂⟩ := by rw [wrel_oldE hwr]; simp [oldE, hlt]
    subst h1
    exact hs.fan_no_zero_cycle f' p₁ p₂ _ _ _ _ _ ((c.kind_old hlt o1 o2).symm.trans hk)
      (by rwa [fdc_old hlt] at hd) hp1 hp2 hne hRo (hlab ▸ hwk)
  · have hj : f' < g.nodes.length + 4 := by
      by_contra h'; rw [c.kind_big (by nomega)] at hk; cases hk
    obtain ⟨j, hj4, rfl⟩ : ∃ j, j < 4 ∧ f' = g.nodes.length + j :=
      ⟨f' - g.nodes.length, by nomega, by nomega⟩
    obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by nomega
    · rw [c.kind_new 0 (by decide)] at hk; simp at hk
    · rw [c.kind_new 1 (by decide)] at hk; simp at hk
    · rw [fdc_dv] at hd; cases hd
    · -- `f' = db = N + 3`: no `FanWalk` step can arrive at `⟨N + 3, p₂⟩` because its neighbor is a `.lam`.
      have hne_ep : (⟨g.nodes.length + 3, p₁⟩ : Endpoint) ≠ ⟨g.nodes.length + 3, p₂⟩ :=
        fun h => hne (congrArg Endpoint.port h)
      have htar_lam : ∀ {p : Port}, p ≠ .prin →
          (g.stepFanLam f l).kindOf ((g.stepFanLam f l).get ⟨g.nodes.length + 3, p⟩).node = .lam := by
        intro p hp
        cases p with
        | prin => exact absurd rfl hp
        | aux1 => have h := c.get_db false; simp only [bp_false] at h; rw [h]; exact c.kind_N false
        | aux2 => have h := c.get_db true; simp only [bp_true] at h; rw [h]; exact c.kind_N true
      have hnot_from_fan : ∀ {e : Endpoint} {q : Port},
          (g.stepFanLam f l).kindOf e.node = .fan →
          (g.stepFanLam f l).get ⟨e.node, q⟩ ≠ ⟨g.nodes.length + 3, p₂⟩ := by
        intro e q hke hget
        have heA : (g.stepFanLam f l).Active ⟨e.node, q⟩ :=
          ⟨c.wf'.active_of_kindOf_ne_dead (by rw [hke]; decide), by rw [hke]; cases q <;> rfl⟩
        have hsym := c.wf'.symm ⟨e.node, q⟩ heA
        rw [hget] at hsym
        have hkl := htar_lam hp2
        rw [hsym] at hkl
        dsimp only at hkl; rw [hke] at hkl; cases hkl
      generalize ht : (⟨g.nodes.length + 3, p₂⟩ : Endpoint) = t at hw
      generalize hsuf : ([] : Label) = suf at hw
      cases hw with
      | nil => exact hne_ep ht.symm
      | aux1 _ hke _ _ => exact hnot_from_fan hke ht.symm
      | aux2 _ hke _ _ => exact hnot_from_fan hke ht.symm
      | prin_false _ hke _ _ => exact hnot_from_fan hke ht.symm
      | prin_true _ hke _ _ => exact hnot_from_fan hke ht.symm

end Fields

end FL

/-! ## Main theorem: `EAL1State` is preserved by `stepFanLam` -/

/-- `Δ`-`λ` commutation preserves the complete ghost invariant, with the same readback term `u`.
The typing ghost becomes `tyFanLam g ty S T` for the types `S → T` of the copied `λ`. -/
theorem EAL1State.stepFanLam {g : Net} {K : Nat} {d dp : NodeId → Bool}
    {ty : Endpoint → PortType} {color : NodeId → Nat} {wlab : Endpoint → Label}
    {u : LTerm} {Done : List Label}
    (hs : EAL1State g K d dp ty color wlab u Done)
    {f l : NodeId} (hact : g.isActivePair f l = true)
    (hf : g.kindOf f = .fan) (hl : g.kindOf l = .lam) :
    ∃ ty', EAL1State (g.stepFanLam f l) K (fanDirCommute g d) (isDepth1Commute g dp) ty'
      (FL.colorFL g color f) (FL.wlabFL g wlab f l) u Done := by
  have hne : f ≠ l := by
    unfold Net.isActivePair at hact; simp only [Bool.and_eq_true, bne_iff_ne] at hact
    exact hact.1.1.1
  have hpr : g.get ⟨f, .prin⟩ = ⟨l, .prin⟩ := by
    unfold Net.isActivePair at hact; simp only [Bool.and_eq_true, beq_iff_eq] at hact
    exact hact.1.1.2
  have hdf : d f = true := by
    have hlt : f < g.nodes.length := hs.wf.active_of_kindOf_ne_dead (by rw [hf]; decide)
    have h1 := hs.pol ⟨f, .prin⟩ ⟨hlt, by simp [hf, NodeKind.hasPort]⟩
    rw [hpr] at h1; simp only [epPol, hf, hl] at h1
    cases hd : d f <;> simp [hd] at h1; rfl
  have hdpl : dp l = true := hs.typed.fanLam_isDepth1 hact hf hl
  have c : FL.Ctx g d f l := ⟨hs.wf, hs.pol, hf, hl, hne, hpr, hdf⟩
  obtain ⟨S, T, hty⟩ := EAL1Typed.stepFanLam hs.wf hs.typed hact hf hl
  exact ⟨tyFanLam g ty S T,
    { wf := c.wf'
      pol := PolNet.stepFanLam hs.wf hs.pol hact hf hl
      typed := hty
      color_lt := FL.f_color_lt c hs
      wlab_symm := FL.f_wlab_symm c hs.wlab_symm
      readback := FL.readback_root c hs hdpl
      wellLabeled := hs.wellLabeled
      d1_exact := FL.f_d1_exact c hs hdpl
      d1_conf := FL.f_d1_conf c hs hdpl
      d0_balanced_lam := FL.f_d0_lam c hs hdpl
      d0_balanced_app := FL.f_d0_app c hs hdpl
      inside_or_outside := FL.f_io c hs
      fn_lam_unique := FL.f_fn_lam c hs
      fn_fan_disjoint := FL.f_fn_fan c hs
      cofan_disjoint := FL.f_cofan c hs
      fan_no_zero_cycle := FL.f_fan_zero c hs }⟩

end EAL1
end LambdaEval
