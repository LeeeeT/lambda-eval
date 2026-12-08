import LambdaEval.Proofs.EAL1.NetStepWF

/-!
# Node-ID Isomorphism, 1-Step Diamond Property, and Needed Optimality

Establishes:
1. `NetIso g₁ g₂`: node-ID isomorphism preserving `.root = 0`, `kindOf`, and `get` on live nodes,
   along with invariance of `isActivePair`, `readbackAux`, and `readback`.
2. `StepSpec` (`RelabelSpec` / `AnnihSpec`): uniform algebraic view of all 6 interaction rules.
3. `stepPair_iso`, `stepPair_symm_iso`, and `stepPair_commute` (1-step diamond up to `NetIso`).
4. `FindRedexRel` (fuel-free needed-redex walk) and `needed_steps_le_any`:
   any reduction sequence `g →^N g_f` to a needed-normal net `g_f` upper-bounds `reduceNeeded`
   by `≤ N` steps, ending at a net isomorphic to `g_f`.
-/

namespace LambdaEval
namespace EAL1
namespace Net

/-! ### Section 1: Node-ID Isomorphism (`NetIso`) -/

/-- Node-ID isomorphism between two nets on their live (`kindOf ≠ .dead`) nodes,
fixing node `0` (`.root`). -/
structure NetIso (g₁ g₂ : Net) where
  fwd : NodeId → NodeId
  bwd : NodeId → NodeId
  root_fwd : fwd 0 = 0
  root_bwd : bwd 0 = 0
  fwd_lt : ∀ i, i < g₁.nodes.length → g₁.kindOf i ≠ .dead → fwd i < g₂.nodes.length
  bwd_lt : ∀ j, j < g₂.nodes.length → g₂.kindOf j ≠ .dead → bwd j < g₁.nodes.length
  bwd_fwd : ∀ i, i < g₁.nodes.length → g₁.kindOf i ≠ .dead → bwd (fwd i) = i
  fwd_bwd : ∀ j, j < g₂.nodes.length → g₂.kindOf j ≠ .dead → fwd (bwd j) = j
  kind_fwd : ∀ i, i < g₁.nodes.length → g₁.kindOf i ≠ .dead → g₂.kindOf (fwd i) = g₁.kindOf i
  kind_bwd : ∀ j, j < g₂.nodes.length → g₂.kindOf j ≠ .dead → g₁.kindOf (bwd j) = g₂.kindOf j
  get_fwd : ∀ e : Endpoint, g₁.Active e →
    g₂.get ⟨fwd e.node, e.port⟩ = ⟨fwd (g₁.get e).node, (g₁.get e).port⟩
  get_bwd : ∀ e : Endpoint, g₂.Active e →
    g₁.get ⟨bwd e.node, e.port⟩ = ⟨bwd (g₂.get e).node, (g₂.get e).port⟩

namespace NetIso

def mapEp {g₁ g₂ : Net} (iso : NetIso g₁ g₂) (e : Endpoint) : Endpoint :=
  ⟨iso.fwd e.node, e.port⟩

def unmapEp {g₁ g₂ : Net} (iso : NetIso g₁ g₂) (e : Endpoint) : Endpoint :=
  ⟨iso.bwd e.node, e.port⟩

def refl (g : Net) : NetIso g g where
  fwd := id
  bwd := id
  root_fwd := rfl
  root_bwd := rfl
  fwd_lt _ hi _ := hi
  bwd_lt _ hj _ := hj
  bwd_fwd _ _ _ := rfl
  fwd_bwd _ _ _ := rfl
  kind_fwd _ _ _ := rfl
  kind_bwd _ _ _ := rfl
  get_fwd _ _ := rfl
  get_bwd _ _ := rfl

def symm {g₁ g₂ : Net} (iso : NetIso g₁ g₂) : NetIso g₂ g₁ where
  fwd := iso.bwd
  bwd := iso.fwd
  root_fwd := iso.root_bwd
  root_bwd := iso.root_fwd
  fwd_lt := iso.bwd_lt
  bwd_lt := iso.fwd_lt
  bwd_fwd := iso.fwd_bwd
  fwd_bwd := iso.bwd_fwd
  kind_fwd := iso.kind_bwd
  kind_bwd := iso.kind_fwd
  get_fwd := iso.get_bwd
  get_bwd := iso.get_fwd

def trans {g₁ g₂ g₃ : Net} (iso₁ : NetIso g₁ g₂) (iso₂ : NetIso g₂ g₃) : NetIso g₁ g₃ where
  fwd i := iso₂.fwd (iso₁.fwd i)
  bwd k := iso₁.bwd (iso₂.bwd k)
  root_fwd := by simp [iso₁.root_fwd, iso₂.root_fwd]
  root_bwd := by simp [iso₂.root_bwd, iso₁.root_bwd]
  fwd_lt i hi hki :=
    iso₂.fwd_lt _ (iso₁.fwd_lt i hi hki) (by rw [iso₁.kind_fwd i hi hki]; exact hki)
  bwd_lt k hk hkk :=
    iso₁.bwd_lt _ (iso₂.bwd_lt k hk hkk) (by rw [iso₂.kind_bwd k hk hkk]; exact hkk)
  bwd_fwd i hi hki := by
    rw [iso₂.bwd_fwd _ (iso₁.fwd_lt i hi hki) (by rw [iso₁.kind_fwd i hi hki]; exact hki),
        iso₁.bwd_fwd i hi hki]
  fwd_bwd k hk hkk := by
    rw [iso₁.fwd_bwd _ (iso₂.bwd_lt k hk hkk) (by rw [iso₂.kind_bwd k hk hkk]; exact hkk),
        iso₂.fwd_bwd k hk hkk]
  kind_fwd i hi hki := by
    rw [iso₂.kind_fwd _ (iso₁.fwd_lt i hi hki) (by rw [iso₁.kind_fwd i hi hki]; exact hki),
        iso₁.kind_fwd i hi hki]
  kind_bwd k hk hkk := by
    rw [iso₁.kind_bwd _ (iso₂.bwd_lt k hk hkk) (by rw [iso₂.kind_bwd k hk hkk]; exact hkk),
        iso₂.kind_bwd k hk hkk]
  get_fwd e he := by
    have hki : g₁.kindOf e.node ≠ .dead := fun hk => by
      have hp := he.2; rw [hk] at hp; cases e.port <;> simp [NodeKind.hasPort] at hp
    have he2 : g₂.Active ⟨iso₁.fwd e.node, e.port⟩ :=
      ⟨iso₁.fwd_lt _ he.1 hki, by rw [iso₁.kind_fwd _ he.1 hki]; exact he.2⟩
    rw [iso₂.get_fwd _ he2, iso₁.get_fwd e he]
  get_bwd e he := by
    have hkk : g₃.kindOf e.node ≠ .dead := fun hk => by
      have hp := he.2; rw [hk] at hp; cases e.port <;> simp [NodeKind.hasPort] at hp
    have he2 : g₂.Active ⟨iso₂.bwd e.node, e.port⟩ :=
      ⟨iso₂.bwd_lt _ he.1 hkk, by rw [iso₂.kind_bwd _ he.1 hkk]; exact he.2⟩
    rw [iso₁.get_bwd _ he2, iso₂.get_bwd e he]

/-- Build an identity `NetIso` when two nets agree on length, `kindOf` on live nodes,
and `get` on active endpoints. -/
def ofId {g₁ g₂ : Net}
    (hlen : g₁.nodes.length = g₂.nodes.length)
    (hkind : ∀ i, i < g₁.nodes.length → g₁.kindOf i = g₂.kindOf i)
    (hget : ∀ e, g₁.Active e → g₁.get e = g₂.get e) : NetIso g₁ g₂ where
  fwd := id
  bwd := id
  root_fwd := rfl
  root_bwd := rfl
  fwd_lt _ hi _ := hlen ▸ hi
  bwd_lt _ hj _ := hlen.symm ▸ hj
  bwd_fwd _ _ _ := rfl
  fwd_bwd _ _ _ := rfl
  kind_fwd i hi _ := (hkind i hi).symm
  kind_bwd j hj _ := hkind j (hlen.symm ▸ hj)
  get_fwd e he := (hget e he).symm
  get_bwd e he := by
    have he1 : g₁.Active e := ⟨hlen.symm ▸ he.1, by rw [hkind e.node (hlen.symm ▸ he.1)]; exact he.2⟩
    exact hget e he1

theorem active_ne_dead {g : Net} {e : Endpoint} (he : g.Active e) :
    g.kindOf e.node ≠ .dead := fun hk => by
  have hp := he.2; rw [hk] at hp; cases e.port <;> simp [NodeKind.hasPort] at hp

theorem active_fwd {g₁ g₂ : Net} (iso : NetIso g₁ g₂) {e : Endpoint} (he : g₁.Active e) :
    g₂.Active (iso.mapEp e) :=
  ⟨iso.fwd_lt _ he.1 (active_ne_dead he), by
    dsimp [mapEp]; rw [iso.kind_fwd _ he.1 (active_ne_dead he)]; exact he.2⟩

theorem active_bwd {g₁ g₂ : Net} (iso : NetIso g₁ g₂) {e : Endpoint} (he : g₂.Active e) :
    g₁.Active (iso.unmapEp e) :=
  ⟨iso.bwd_lt _ he.1 (active_ne_dead he), by
    dsimp [unmapEp]; rw [iso.kind_bwd _ he.1 (active_ne_dead he)]; exact he.2⟩

theorem fwd_inj {g₁ g₂ : Net} (iso : NetIso g₁ g₂) {i j : NodeId}
    (hi : i < g₁.nodes.length) (hki : g₁.kindOf i ≠ .dead)
    (hj : j < g₁.nodes.length) (hkj : g₁.kindOf j ≠ .dead)
    (heq : iso.fwd i = iso.fwd j) : i = j := by
  rw [← iso.bwd_fwd i hi hki, ← iso.bwd_fwd j hj hkj, heq]

theorem isActivePair_fwd {g₁ g₂ : Net} (h₁ : g₁.WellFormed) (iso : NetIso g₁ g₂) {u v : NodeId}
    (hact : g₁.isActivePair u v = true) :
    g₂.isActivePair (iso.fwd u) (iso.fwd v) = true := by
  unfold isActivePair at hact ⊢
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hact ⊢
  rcases hact with ⟨⟨⟨hne, huv⟩, hvu⟩, hsome⟩
  have hku_ne : g₁.kindOf u ≠ .dead := by
    intro hk; unfold stepPair at hsome; rw [hk] at hsome; cases g₁.kindOf v <;> simp at hsome
  have hkv_ne : g₁.kindOf v ≠ .dead := by
    intro hk; unfold stepPair at hsome; rw [hk] at hsome; cases g₁.kindOf u <;> simp at hsome
  have hu_lt := h₁.active_of_kindOf_ne_dead hku_ne
  have hv_lt := h₁.active_of_kindOf_ne_dead hkv_ne
  have huA : g₁.Active ⟨u, .prin⟩ := ⟨hu_lt, by cases hk : g₁.kindOf u <;> simp [hk, NodeKind.hasPort] at hku_ne ⊢⟩
  have hvA : g₁.Active ⟨v, .prin⟩ := ⟨hv_lt, by cases hk : g₁.kindOf v <;> simp [hk, NodeKind.hasPort] at hkv_ne ⊢⟩
  refine ⟨⟨⟨fun heq => hne (iso.fwd_inj hu_lt hku_ne hv_lt hkv_ne heq), ?_⟩, ?_⟩, ?_⟩
  · have := iso.get_fwd ⟨u, .prin⟩ huA
    rw [huv] at this; exact this
  · have := iso.get_fwd ⟨v, .prin⟩ hvA
    rw [hvu] at this; exact this
  · unfold stepPair at hsome ⊢
    rw [iso.kind_fwd u hu_lt hku_ne, iso.kind_fwd v hv_lt hkv_ne]
    cases hk1 : g₁.kindOf u <;> cases hk2 : g₁.kindOf v <;> simp [hk1, hk2] at hsome ⊢

theorem lookupBinderExact_map {g₁ g₂ : Net} (iso : NetIso g₁ g₂)
    (l : NodeId) (hl : l < g₁.nodes.length) (hkl : g₁.kindOf l ≠ .dead) (bs : List Bool) :
    ∀ (binders : List (NodeId × List Bool)) (idx : Nat),
      (∀ p ∈ binders, p.1 < g₁.nodes.length ∧ g₁.kindOf p.1 ≠ .dead) →
      lookupBinderExact (iso.fwd l) bs (binders.map fun p => (iso.fwd p.1, p.2)) idx =
        lookupBinderExact l bs binders idx
  | [], _, _ => rfl
  | (b, bbs) :: rest, idx, hB => by
    have hb := hB (b, bbs) (List.Mem.head _)
    have hrest : ∀ p ∈ rest, p.1 < g₁.nodes.length ∧ g₁.kindOf p.1 ≠ .dead :=
      fun p hp => hB p (List.Mem.tail _ hp)
    simp only [List.map_cons, lookupBinderExact]
    have hbeq : (iso.fwd b == iso.fwd l) = (b == l) := by
      cases hbl : (b == l)
      · simp only [beq_eq_false_iff_ne] at hbl ⊢
        exact fun heq => hbl (iso.fwd_inj hb.1 hb.2 hl hkl heq)
      · simp only [beq_iff_eq] at hbl ⊢; rw [hbl]
    rw [hbeq]
    split
    · rfl
    · exact lookupBinderExact_map iso l hl hkl bs rest (idx + 1) hrest

theorem lookupBinderSuffix_map {g₁ g₂ : Net} (iso : NetIso g₁ g₂)
    (l : NodeId) (hl : l < g₁.nodes.length) (hkl : g₁.kindOf l ≠ .dead) (bs : List Bool) :
    ∀ (binders : List (NodeId × List Bool)) (idx : Nat),
      (∀ p ∈ binders, p.1 < g₁.nodes.length ∧ g₁.kindOf p.1 ≠ .dead) →
      lookupBinderSuffix (iso.fwd l) bs (binders.map fun p => (iso.fwd p.1, p.2)) idx =
        lookupBinderSuffix l bs binders idx
  | [], _, _ => rfl
  | (b, bbs) :: rest, idx, hB => by
    have hb := hB (b, bbs) (List.Mem.head _)
    have hrest : ∀ p ∈ rest, p.1 < g₁.nodes.length ∧ g₁.kindOf p.1 ≠ .dead :=
      fun p hp => hB p (List.Mem.tail _ hp)
    simp only [List.map_cons, lookupBinderSuffix]
    have hbeq : (iso.fwd b == iso.fwd l) = (b == l) := by
      cases hbl : (b == l)
      · simp only [beq_eq_false_iff_ne] at hbl ⊢
        exact fun heq => hbl (iso.fwd_inj hb.1 hb.2 hl hkl heq)
      · simp only [beq_iff_eq] at hbl ⊢; rw [hbl]
    rw [hbeq]
    split
    · rfl
    · exact lookupBinderSuffix_map iso l hl hkl bs rest (idx + 1) hrest

theorem lookupBinder_map {g₁ g₂ : Net} (iso : NetIso g₁ g₂)
    (l : NodeId) (hl : l < g₁.nodes.length) (hkl : g₁.kindOf l ≠ .dead) (bs : List Bool)
    (binders : List (NodeId × List Bool)) (idx : Nat)
    (hB : ∀ p ∈ binders, p.1 < g₁.nodes.length ∧ g₁.kindOf p.1 ≠ .dead) :
    lookupBinder (iso.fwd l) bs (binders.map fun p => (iso.fwd p.1, p.2)) idx =
      lookupBinder l bs binders idx := by
  simp only [lookupBinder, lookupBinderExact_map iso l hl hkl bs binders idx hB,
    lookupBinderSuffix_map iso l hl hkl bs binders idx hB]

theorem readbackAux_eq {g₁ g₂ : Net} (h₁ : g₁.WellFormed) (iso : NetIso g₁ g₂) :
    ∀ (fuel : Nat) (e : Endpoint) (bs : List Bool) (binders : List (NodeId × List Bool)),
      g₁.Active e →
      (∀ p ∈ binders, p.1 < g₁.nodes.length ∧ g₁.kindOf p.1 ≠ .dead) →
      readbackAux g₂ fuel (iso.mapEp e) bs (binders.map fun p => (iso.fwd p.1, p.2)) =
        readbackAux g₁ fuel e bs binders
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, e, bs, binders, he, hB => by
    have hke_ne := active_ne_dead he
    have hk_eq : g₂.kindOf (iso.mapEp e).node = g₁.kindOf e.node := iso.kind_fwd e.node he.1 hke_ne
    unfold readbackAux
    dsimp only [mapEp] at hk_eq ⊢
    rw [hk_eq]
    cases hk : g₁.kindOf e.node <;> cases hp : e.port <;> dsimp only
    · -- lam, prin
      have ha2 : g₁.Active ⟨e.node, .aux2⟩ := ⟨he.1, by simp [hk, NodeKind.hasPort]⟩
      have hget := iso.get_fwd ⟨e.node, .aux2⟩ ha2
      change (match readbackAux g₂ fuel (g₂.get ⟨iso.fwd e.node, .aux2⟩) bs
          ((iso.fwd e.node, bs) :: binders.map fun p => (iso.fwd p.1, p.2)) with
          | some body => some (Term.lam body) | none => none) = _
      rw [hget]
      have hB' : ∀ p ∈ ((e.node, bs) :: binders), p.1 < g₁.nodes.length ∧ g₁.kindOf p.1 ≠ .dead := by
        intro p hp'; rcases List.mem_cons.mp hp' with rfl | hp'
        · exact ⟨he.1, hke_ne⟩
        · exact hB p hp'
      have ih := readbackAux_eq h₁ iso fuel (g₁.get ⟨e.node, .aux2⟩) bs ((e.node, bs) :: binders)
        (h₁.target_active _ ha2) hB'
      simp only [List.map_cons, mapEp] at ih
      rw [ih]
      rfl
    · -- lam, aux1
      rw [lookupBinder_map iso e.node he.1 hke_ne bs binders 0 hB]
    · -- app, aux1
      have hap : g₁.Active ⟨e.node, .prin⟩ := ⟨he.1, by simp [hk, NodeKind.hasPort]⟩
      have ha2 : g₁.Active ⟨e.node, .aux2⟩ := ⟨he.1, by simp [hk, NodeKind.hasPort]⟩
      rw [iso.get_fwd ⟨e.node, .prin⟩ hap, iso.get_fwd ⟨e.node, .aux2⟩ ha2]
      have ih1 := readbackAux_eq h₁ iso fuel (g₁.get ⟨e.node, .prin⟩) bs binders (h₁.target_active _ hap) hB
      have ih2 := readbackAux_eq h₁ iso fuel (g₁.get ⟨e.node, .aux2⟩) bs binders (h₁.target_active _ ha2) hB
      simp only [mapEp] at ih1 ih2
      rw [ih1, ih2]
    · -- fan, prin
      cases bs with
      | nil => rfl
      | cons b bs' =>
        cases b
        · have ha1 : g₁.Active ⟨e.node, .aux1⟩ := ⟨he.1, by simp [hk, NodeKind.hasPort]⟩
          rw [iso.get_fwd ⟨e.node, .aux1⟩ ha1]
          exact readbackAux_eq h₁ iso fuel (g₁.get ⟨e.node, .aux1⟩) bs' binders (h₁.target_active _ ha1) hB
        · have ha2 : g₁.Active ⟨e.node, .aux2⟩ := ⟨he.1, by simp [hk, NodeKind.hasPort]⟩
          rw [iso.get_fwd ⟨e.node, .aux2⟩ ha2]
          exact readbackAux_eq h₁ iso fuel (g₁.get ⟨e.node, .aux2⟩) bs' binders (h₁.target_active _ ha2) hB
    · -- fan, aux1
      have hap : g₁.Active ⟨e.node, .prin⟩ := ⟨he.1, by simp [hk, NodeKind.hasPort]⟩
      rw [iso.get_fwd ⟨e.node, .prin⟩ hap]
      exact readbackAux_eq h₁ iso fuel (g₁.get ⟨e.node, .prin⟩) (false :: bs) binders (h₁.target_active _ hap) hB
    · -- fan, aux2
      have hap : g₁.Active ⟨e.node, .prin⟩ := ⟨he.1, by simp [hk, NodeKind.hasPort]⟩
      rw [iso.get_fwd ⟨e.node, .prin⟩ hap]
      exact readbackAux_eq h₁ iso fuel (g₁.get ⟨e.node, .prin⟩) (true :: bs) binders (h₁.target_active _ hap) hB
    all_goals rfl

theorem readback_eq {g₁ g₂ : Net} (h₁ : g₁.WellFormed) (iso : NetIso g₁ g₂) (fuel : Nat) :
    readback g₂ fuel = readback g₁ fuel := by
  unfold readback
  have hrA : g₁.Active ⟨0, .prin⟩ := ⟨h₁.root_pos, by simp [h₁.root_kind, NodeKind.hasPort]⟩
  have hget := iso.get_fwd ⟨0, .prin⟩ hrA
  rw [iso.root_fwd] at hget
  rw [hget]
  simpa [mapEp] using readbackAux_eq h₁ iso fuel (g₁.get ⟨0, .prin⟩) [] []
    (h₁.target_active _ hrA) (by intro _ hp; cases hp)

end NetIso

/-! ### Section 2: Path Shortcutting (`follow`) and Uniform `StepSpec` -/

/-- Membership test for a 4-endpoint internal set `{p1, p2, q1, q2}`. -/
def inQuad (p1 p2 q1 q2 z : Endpoint) : Bool :=
  z == p1 || z == p2 || z == q1 || z == q2

/-- Follow an edge function `σ` while alternating with an internal involution `τ` inside `inI`. -/
def follow (σ : Endpoint → Endpoint) (inI : Endpoint → Bool) (τ : Endpoint → Endpoint) :
    Nat → Endpoint → Endpoint
  | 0, x => σ x
  | fuel + 1, x =>
    let y := σ x
    if inI y then follow σ inI τ fuel (τ y) else y

/-- Characterization of a non-annihilating step (`stepEraEra`, `stepEraNode`, `stepFanLam`,
`stepFanApp`): kills `{u, v}`, allocates `k ∈ {0, 2, 4}` fresh nodes, wires internal ports
via `intGet`, and conjugates external/boundary ports by `φ` / `ψ`. -/
structure RelabelSpec (g g' : Net) (u v : NodeId) where
  k : Nat
  len_eq : g'.nodes.length = g.nodes.length + k
  newKind : Fin k → NodeKind
  newKind_ne_dead : ∀ j, newKind j ≠ .dead
  newKind_ne_root : ∀ j, newKind j ≠ .root
  kind_old : ∀ i, i < g.nodes.length →
    g'.kindOf i = if i = u ∨ i = v then .dead else g.kindOf i
  kind_new : ∀ j : Fin k, g'.kindOf (g.nodes.length + j.val) = newKind j
  intGet : Fin k → Port → Option (Fin k × Port)
  int_spec : ∀ (j : Fin k) (p : Port), p ≠ .prin → (newKind j).hasPort p = true →
    ∃ j' p', intGet j p = some (j', p') ∧ p' ≠ .prin ∧ (newKind j').hasPort p' = true ∧
      g'.get ⟨g.nodes.length + j.val, p⟩ = ⟨g.nodes.length + j'.val, p'⟩
  boundary : Fin k → Endpoint
  boundary_inj : Function.Injective boundary
  boundary_active : ∀ j, g.Active (boundary j)
  boundary_node : ∀ j, (boundary j).node = u ∨ (boundary j).node = v
  boundary_ne_prin : ∀ j, (boundary j).port ≠ .prin
  boundary_cover : ∀ x, g.Active x → (x.node = u ∨ x.node = v) →
    x ≠ ⟨u, .prin⟩ → x ≠ ⟨v, .prin⟩ → ∃ j, boundary j = x
  φ : Endpoint → Endpoint
  ψ : Endpoint → Endpoint
  φ_boundary : ∀ j, φ (boundary j) = ⟨g.nodes.length + j.val, .prin⟩
  φ_other : ∀ x, (∀ j, x ≠ boundary j) → φ x = x
  ψ_new : ∀ j, ψ ⟨g.nodes.length + j.val, .prin⟩ = boundary j
  ψ_other : ∀ y, (∀ j : Fin k, y ≠ ⟨g.nodes.length + j.val, .prin⟩) → ψ y = y
  get_ext : ∀ y, g'.Active y → (y.node < g.nodes.length ∨ y.port = .prin) →
    g'.get y = φ (g.get (ψ y))

/-- Characterization of an annihilating step (`stepAppLam`, `stepFanFan`): kills `{u, v}`,
allocates `0` nodes, and shortcuts wires across `{p1, p2, q1, q2}` via `follow ... 2`. -/
structure AnnihSpec (g g' : Net) (u v : NodeId) where
  len_eq : g'.nodes.length = g.nodes.length
  kind_eq : ∀ i, g'.kindOf i = if i = u ∨ i = v then .dead else g.kindOf i
  p1 : Endpoint
  p2 : Endpoint
  q1 : Endpoint
  q2 : Endpoint
  hp1 : g.Active p1
  hp2 : g.Active p2
  hq1 : g.Active q1
  hq2 : g.Active q2
  h12 : p1 ≠ p2
  h1q1 : p1 ≠ q1
  h1q2 : p1 ≠ q2
  h2q1 : p2 ≠ q1
  h2q2 : p2 ≠ q2
  hq12 : q1 ≠ q2
  p1_node : p1.node = u
  p2_node : p2.node = u
  q1_node : q1.node = v
  q2_node : q2.node = v
  p1_np : p1.port ≠ .prin
  p2_np : p2.port ≠ .prin
  q1_np : q1.port ≠ .prin
  q2_np : q2.port ≠ .prin
  active_iff : ∀ e, g'.Active e ↔ (e.node ≠ u ∧ e.node ≠ v ∧ g.Active e)
  get_eq : ∀ e, g'.Active e →
    g'.get e = follow g.get (inQuad p1 p2 q1 q2) (pairInv p1 p2 q1 q2) 2 e

/-- Every interaction step is either a `RelabelSpec` (Rules 3–6) or an `AnnihSpec` (Rules 1–2). -/
inductive StepSpec (g g' : Net) (u v : NodeId) where
  | relabel (r : RelabelSpec g g' u v)
  | annih (a : AnnihSpec g g' u v)

/-- Any `StepSpec` preserves `kindOf` outside `{u, v}` and `get` on edges whose endpoints lie
outside `{u, v}`. -/
theorem StepSpec.kindOf_other {g g' : Net} {u v : NodeId} (sp : StepSpec g g' u v)
    {i : NodeId} (hi : i < g.nodes.length) (hiu : i ≠ u) (hiv : i ≠ v) :
    g'.kindOf i = g.kindOf i := by
  cases sp with
  | relabel r => rw [r.kind_old i hi]; simp [hiu, hiv]
  | annih a => rw [a.kind_eq i]; simp [hiu, hiv]

theorem StepSpec.len_le {g g' : Net} {u v : NodeId} (sp : StepSpec g g' u v) :
    g.nodes.length ≤ g'.nodes.length := by
  cases sp with
  | relabel r => rw [r.len_eq]; exact Nat.le_add_right _ _
  | annih a => rw [a.len_eq]

theorem StepSpec.active_of_other {g g' : Net} {u v : NodeId} (sp : StepSpec g g' u v)
    {e : Endpoint} (he : g.Active e) (heu : e.node ≠ u) (hev : e.node ≠ v) :
    g'.Active e :=
  ⟨Nat.lt_of_lt_of_le he.1 sp.len_le, by rw [sp.kindOf_other he.1 heu hev]; exact he.2⟩

theorem StepSpec.get_untouched {g g' : Net} {u v : NodeId} (sp : StepSpec g g' u v)
    {e : Endpoint} (he : g.Active e)
    (heu : e.node ≠ u) (hev : e.node ≠ v)
    (htu : (g.get e).node ≠ u) (htv : (g.get e).node ≠ v) :
    g'.get e = g.get e := by
  have he' := sp.active_of_other he heu hev
  cases sp with
  | relabel r =>
    rw [r.get_ext e he' (Or.inl he.1)]
    have hψ : r.ψ e = e := r.ψ_other e (fun j h' => by
      have hnd := congrArg Endpoint.node h'; dsimp at hnd
      have hlt : (e.node : Nat) < g.nodes.length := he.1
      dsimp [NodeId] at hlt hnd; omega)
    rw [hψ]
    exact r.φ_other (g.get e) (fun j h' => by
      rcases r.boundary_node j with hbu | hbv
      · exact htu (by rw [h', hbu])
      · exact htv (by rw [h', hbv]))
  | annih a =>
    rw [a.get_eq e he']
    unfold follow
    dsimp only
    have hin : inQuad a.p1 a.p2 a.q1 a.q2 (g.get e) = false := by
      have h1 : g.get e ≠ a.p1 := fun h' => htu (by rw [h', a.p1_node])
      have h2 : g.get e ≠ a.p2 := fun h' => htu (by rw [h', a.p2_node])
      have h3 : g.get e ≠ a.q1 := fun h' => htv (by rw [h', a.q1_node])
      have h4 : g.get e ≠ a.q2 := fun h' => htv (by rw [h', a.q2_node])
      simp [inQuad, h1, h2, h3, h4]
    simp [hin]

/-! ### `StepSpec` Instances for All 6 Rules -/

def stepEraEra_spec {g : Net} (_h : g.WellFormed) {u v : NodeId}
    (_hne : u ≠ v) (hku : g.kindOf u = .era) (hkv : g.kindOf v = .era)
    (_huv : g.get ⟨u, .prin⟩ = ⟨v, .prin⟩) :
    RelabelSpec g (stepEraEra g u v) u v :=
  { k := 0
    len_eq := by simp [stepEraEra]
    newKind := Fin.elim0
    newKind_ne_dead := fun j => j.elim0
    newKind_ne_root := fun j => j.elim0
    kind_old := fun i _ => by
      unfold stepEraEra
      by_cases hiv : i = v
      · subst hiv; simp [kindOf_kill_same]
      · rw [kindOf_kill_ne _ (Ne.symm hiv)]
        by_cases hiu : i = u
        · subst hiu; simp [hiv, kindOf_kill_same]
        · rw [kindOf_kill_ne _ (Ne.symm hiu)]; simp [hiu, hiv]
    kind_new := fun j => j.elim0
    intGet := fun j => j.elim0
    int_spec := fun j => j.elim0
    boundary := Fin.elim0
    boundary_inj := fun j => j.elim0
    boundary_active := fun j => j.elim0
    boundary_node := fun j => j.elim0
    boundary_ne_prin := fun j => j.elim0
    boundary_cover := fun x hx huv' hxu hxv => by
      exfalso
      rcases huv' with h' | h'
      · have hp : x.port = .prin := by
          have hp2 := hx.2; rw [h', hku] at hp2
          cases hpt : x.port with | prin => rfl | aux1 => simp [hpt, NodeKind.hasPort] at hp2 | aux2 => simp [hpt, NodeKind.hasPort] at hp2
        apply hxu; cases x; simp only at h' hp; subst h'; subst hp; rfl
      · have hp : x.port = .prin := by
          have hp2 := hx.2; rw [h', hkv] at hp2
          cases hpt : x.port with | prin => rfl | aux1 => simp [hpt, NodeKind.hasPort] at hp2 | aux2 => simp [hpt, NodeKind.hasPort] at hp2
        apply hxv; cases x; simp only at h' hp; subst h'; subst hp; rfl
    φ := id
    ψ := id
    φ_boundary := fun j => j.elim0
    φ_other := fun _ _ => rfl
    ψ_new := fun j => j.elim0
    ψ_other := fun _ _ => rfl
    get_ext := fun y hy _ => by
      unfold stepEraEra at hy ⊢
      rw [active_kill, active_kill] at hy
      rcases hy with ⟨hyv, hyu, _⟩
      rw [get_kill_ne _ (Ne.symm hyv), get_kill_ne _ (Ne.symm hyu)]
      rfl
  }

def stepEraNode_spec {g : Net} (h : g.WellFormed) {e u : NodeId}
    (hne : e ≠ u) (hke : g.kindOf e = .era)
    (hku : g.kindOf u = .lam ∨ g.kindOf u = .app ∨ g.kindOf u = .fan)
    (_heu : g.get ⟨e, .prin⟩ = ⟨u, .prin⟩) :
    RelabelSpec g (stepEraNode g e u) e u := by
  have hu_lt : u < g.nodes.length :=
    h.active_of_kindOf_ne_dead (by rcases hku with h' | h' | h' <;> simp [h'])
  have huA1 : g.Active ⟨u, .aux1⟩ :=
    ⟨hu_lt, by rcases hku with h' | h' | h' <;> simp [h', NodeKind.hasPort]⟩
  have huA2 : g.Active ⟨u, .aux2⟩ :=
    ⟨hu_lt, by rcases hku with h' | h' | h' <;> simp [h', NodeKind.hasPort]⟩
  set g0 := (g.kill e).kill u
  set g1 := (g0.alloc .era).1
  set g2 := (g1.alloc .era).1
  have hg0_len : g0.nodes.length = g.nodes.length := by simp [g0]
  have hg1_len : g1.nodes.length = g.nodes.length + 1 := by simp [g1, hg0_len]
  have hg2_len : g2.nodes.length = g.nodes.length + 2 := by simp [g2, hg1_len]
  have hn0_id : (g0.alloc .era).2 = g.nodes.length := by simp [hg0_len]
  have hn1_id : (g1.alloc .era).2 = g.nodes.length + 1 := by simp [hg1_len]
  have hstep_eq : stepEraNode g e u =
      splice2 g g2 ⟨u, .aux1⟩ ⟨u, .aux2⟩ ⟨g.nodes.length, .prin⟩ ⟨g.nodes.length + 1, .prin⟩ := by
    unfold stepEraNode; dsimp only; rw [hn0_id, hn1_id]
  have hkg2_n0 : g2.kindOf g.nodes.length = .era := by
    unfold g2; rw [kindOf_alloc_old g1 .era (by rw [hg1_len]; exact Nat.lt_succ_self _)]
    unfold g1; rw [← hg0_len]; exact kindOf_alloc_new g0 .era
  have hkg2_n1 : g2.kindOf (g.nodes.length + 1) = .era := by
    unfold g2; rw [← hg1_len]; exact kindOf_alloc_new g1 .era
  have hkg2_old : ∀ i, i < g.nodes.length → g2.kindOf i = g0.kindOf i := by
    intro i hi
    unfold g2; rw [kindOf_alloc_old g1 .era (by rw [hg1_len]; exact Nat.lt_succ_of_lt hi)]
    unfold g1; exact kindOf_alloc_old g0 .era (by rw [hg0_len]; exact hi)
  have hg2_get_old : ∀ x : Endpoint, x.node < g.nodes.length → x.node ≠ e → x.node ≠ u →
      g2.get x = g.get x := by
    intro x hlt hxe hxu
    unfold g2; rw [get_alloc_old g1 .era (by rw [hg1_len]; exact Nat.lt_succ_of_lt hlt)]
    unfold g1; rw [get_alloc_old g0 .era (by rw [hg0_len]; exact hlt)]
    unfold g0; rw [get_kill_ne _ (Ne.symm hxu), get_kill_ne _ (Ne.symm hxe)]
  let o0 : Endpoint := ⟨u, .aux1⟩
  let o1 : Endpoint := ⟨u, .aux2⟩
  let n0 : Endpoint := ⟨g.nodes.length, .prin⟩
  let n1 : Endpoint := ⟨g.nodes.length + 1, .prin⟩
  have ho_ne : o0 ≠ o1 := by intro h'; dsimp [o0, o1] at h'; cases h'
  have hn_ne : n0 ≠ n1 := fun h' => Nat.ne_of_lt (Nat.lt_succ_self g.nodes.length) (congrArg Endpoint.node h')
  have hget := get_splice2 (gNew := g2) h (o0 := o0) (o1 := o1) huA1 huA2 ho_ne
    (n0 := n0) (n1 := n1)
    (by simp [n0, hg2_len]) (by simp [n1, hg2_len]) hn_ne
    (fun x _ hxlt => ⟨fun h' => Nat.ne_of_lt hxlt (congrArg Endpoint.node h'),
                      fun h' => Nat.ne_of_lt (Nat.lt_succ_of_lt hxlt) (congrArg Endpoint.node h')⟩)
    (by rw [hg2_len]; exact Nat.le_add_right _ _)
  let bnd : Fin 2 → Endpoint := fun j => match j.val with | 0 => o0 | _ => o1
  let φ : Endpoint → Endpoint := fun x => if x = o0 then n0 else if x = o1 then n1 else x
  let ψ : Endpoint → Endpoint := fun y => if y = n0 then o0 else if y = n1 then o1 else y
  refine {
    k := 2
    len_eq := by rw [hstep_eq, splice2_length, hg2_len]
    newKind := fun _ => .era
    newKind_ne_dead := fun _ => by decide
    newKind_ne_root := fun _ => by decide
    kind_old := fun i hi => by
      rw [hstep_eq, kindOf_splice2, hkg2_old i hi]
      unfold g0
      by_cases hiu : i = u
      · subst hiu; simp [kindOf_kill_same]
      · rw [kindOf_kill_ne _ (Ne.symm hiu)]
        by_cases hie : i = e
        · subst hie; simp [hiu, kindOf_kill_same]
        · rw [kindOf_kill_ne _ (Ne.symm hie)]; simp [hie, hiu]
    kind_new := fun j => by
      rw [hstep_eq, kindOf_splice2]
      fin_cases j
      · simpa using hkg2_n0
      · simpa using hkg2_n1
    intGet := fun _ _ => none
    int_spec := fun _ p hp hport => by
      cases p with
      | prin => exact absurd rfl hp
      | aux1 => simp [NodeKind.hasPort] at hport
      | aux2 => simp [NodeKind.hasPort] at hport
    boundary := bnd
    boundary_inj := fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp only [bnd] at hij ⊢ <;>
        first | rfl | exact absurd hij ho_ne | exact absurd hij ho_ne.symm
    boundary_active := fun j => by fin_cases j <;> simp [bnd, o0, o1, huA1, huA2]
    boundary_node := fun j => by fin_cases j <;> simp [bnd, o0, o1]
    boundary_ne_prin := fun j => by fin_cases j <;> simp [bnd, o0, o1]
    boundary_cover := fun x hx heu' hxe0 hxu0 => by
      rcases heu' with h' | h'
      · exfalso
        have hp : x.port = .prin := by
          have hp2 := hx.2; rw [h', hke] at hp2
          cases hpt : x.port with | prin => rfl | aux1 => simp [hpt, NodeKind.hasPort] at hp2 | aux2 => simp [hpt, NodeKind.hasPort] at hp2
        apply hxe0; cases x; simp only at h' hp; subst h'; subst hp; rfl
      · cases x with | mk nd pt =>
          simp only at h'; subst h'
          cases pt with
          | prin => exact absurd rfl hxu0
          | aux1 => exact ⟨⟨0, by decide⟩, rfl⟩
          | aux2 => exact ⟨⟨1, by decide⟩, rfl⟩
    φ := φ
    ψ := ψ
    φ_boundary := fun j => by
      fin_cases j
      · simp [φ, bnd, n0]
      · simp [φ, bnd, n1, ho_ne.symm]
    φ_other := fun x hx => by
      have h0 := hx ⟨0, by decide⟩
      have h1 := hx ⟨1, by decide⟩
      simp [φ, bnd] at h0 h1 ⊢
      simp [h0, h1]
    ψ_new := fun j => by
      fin_cases j
      · simp [ψ, bnd, n0]
      · simp [ψ, bnd, n1, hn_ne.symm]
    ψ_other := fun y hy => by
      have h0 := hy ⟨0, by decide⟩
      have h1 := hy ⟨1, by decide⟩
      dsimp only at h0 h1
      simp only [Nat.add_zero] at h0
      simp [ψ, n0, n1, h0, h1]
    get_ext := fun y hy _ => by
      rw [hstep_eq] at hy ⊢
      rw [hget y]
      by_cases hy0 : y = n0
      · subst hy0; simp [φ, ψ]
      · by_cases hy1 : y = n1
        · subst hy1; simp [φ, ψ, hn_ne.symm]
        · have hy_lt : y.node < g.nodes.length := by
            have hlt : (y.node : Nat) < g.nodes.length + 2 := by
              have := hy.1; rw [splice2_length, hg2_len] at this; exact this
            have hne0 : y.node ≠ g.nodes.length := by
              intro h'
              have hp2 := hy.2; rw [kindOf_splice2, h', hkg2_n0] at hp2
              have hp : y.port = .prin := by
                cases hpt : y.port with | prin => rfl | aux1 => simp [hpt, NodeKind.hasPort] at hp2 | aux2 => simp [hpt, NodeKind.hasPort] at hp2
              apply hy0; cases y; simp only at h' hp; subst h'; subst hp; rfl
            have hne1 : y.node ≠ g.nodes.length + 1 := by
              intro h'
              have hp2 := hy.2; rw [kindOf_splice2, h', hkg2_n1] at hp2
              have hp : y.port = .prin := by
                cases hpt : y.port with | prin => rfl | aux1 => simp [hpt, NodeKind.hasPort] at hp2 | aux2 => simp [hpt, NodeKind.hasPort] at hp2
              apply hy1; cases y; simp only at h' hp; subst h'; subst hp; rfl
            have hlt' : y.node < g.nodes.length + 2 := hlt
            exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt') hne1)) hne0
          have hy_old_k : g0.kindOf y.node = (splice2 g g2 o0 o1 n0 n1).kindOf y.node := by
            rw [kindOf_splice2, hkg2_old y.node hy_lt]
          have hy_ne_u : y.node ≠ u := fun h' => by
            have hp2 := hy.2; rw [← hy_old_k, h'] at hp2
            simp [g0, kindOf_kill_same, NodeKind.hasPort] at hp2
          have hy_ne_e : y.node ≠ e := fun h' => by
            have hp2 := hy.2; rw [← hy_old_k, h'] at hp2
            unfold g0 at hp2; rw [kindOf_kill_ne _ (Ne.symm hne), kindOf_kill_same] at hp2
            simp [NodeKind.hasPort] at hp2
          have hyA : g.Active y := by
            refine ⟨hy_lt, ?_⟩
            have hp2 := hy.2; rw [← hy_old_k] at hp2
            unfold g0 at hp2; rw [kindOf_kill_ne _ (Ne.symm hy_ne_u), kindOf_kill_ne _ (Ne.symm hy_ne_e)] at hp2
            exact hp2
          have hψy : ψ y = y := by simp [ψ, hy0, hy1]
          rw [hψy]
          simp only [hy0, hy1, ↓reduceIte]
          by_cases hg0' : g.get y = o0
          · have hy_eq : y = g.get o0 := by rw [← hg0', h.symm y hyA]
            have hne0 : g.get o0 ≠ o0 := fun h' => hy_ne_u (by rw [hy_eq, h'])
            have hne1 : g.get o0 ≠ o1 := fun h' => hy_ne_u (by rw [hy_eq, h'])
            rw [hg0']
            simp only [φ, hy_eq, hne0, hne1, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
          · by_cases hg1' : g.get y = o1
            · have hy_eq : y = g.get o1 := by rw [← hg1', h.symm y hyA]
              have hne0 : g.get o1 ≠ o0 := fun h' => hy_ne_u (by rw [hy_eq, h'])
              have hne1 : g.get o1 ≠ o1 := fun h' => hy_ne_u (by rw [hy_eq, h'])
              have hne01 : y ≠ g.get o0 := fun h' => hg0' (by rw [h', h.symm o0 huA1])
              rw [hg1']; rw [hy_eq] at hne01
              simp only [φ, ho_ne.symm, hy_eq, hne0, hne1, hne01, ne_eq, not_false_eq_true,
                and_self, false_and, ↓reduceIte]
            · have hne0 : y ≠ g.get o0 := fun h' => hg0' (by rw [h', h.symm o0 huA1])
              have hne1 : y ≠ g.get o1 := fun h' => hg1' (by rw [h', h.symm o1 huA2])
              simp only [hne0, hne1, false_and, ↓reduceIte]
              rw [hg2_get_old y hy_lt hy_ne_e hy_ne_u]
              simp only [φ, hg0', hg1', ↓reduceIte]
  }

/-- Internal wiring table for the 4 newly allocated nodes of `stepCommute` (`stepFanLam`/`stepFanApp`). -/
def commuteIntGet : Fin 4 → Port → Option (Fin 4 × Port)
  | ⟨0, _⟩, .aux1 => some (⟨2, by decide⟩, .aux1)
  | ⟨2, _⟩, .aux1 => some (⟨0, by decide⟩, .aux1)
  | ⟨1, _⟩, .aux1 => some (⟨2, by decide⟩, .aux2)
  | ⟨2, _⟩, .aux2 => some (⟨1, by decide⟩, .aux1)
  | ⟨0, _⟩, .aux2 => some (⟨3, by decide⟩, .aux1)
  | ⟨3, _⟩, .aux1 => some (⟨0, by decide⟩, .aux2)
  | ⟨1, _⟩, .aux2 => some (⟨3, by decide⟩, .aux2)
  | ⟨3, _⟩, .aux2 => some (⟨1, by decide⟩, .aux2)
  | _, _ => none

def stepCommute_spec {g : Net} (h : g.WellFormed) {f u : NodeId} {k : NodeKind}
    (hne : f ≠ u) (hkf : g.kindOf f = .fan) (hku : g.kindOf u = k)
    (hk : k = .lam ∨ k = .app)
    (_hfu : g.get ⟨f, .prin⟩ = ⟨u, .prin⟩) :
    RelabelSpec g (stepCommute g f u k) f u := by
  have hk_port : ∀ p : Port, k.hasPort p = true := by
    intro p; rcases hk with rfl | rfl <;> cases p <;> rfl
  have hk_ne_dead : k ≠ .dead := by rcases hk with rfl | rfl <;> decide
  have hk_ne_root : k ≠ .root := by rcases hk with rfl | rfl <;> decide
  have hf_lt : f < g.nodes.length := h.active_of_kindOf_ne_dead (by simp [hkf])
  have hu_lt : u < g.nodes.length := h.active_of_kindOf_ne_dead (by rw [hku]; exact hk_ne_dead)
  have hfA1 : g.Active ⟨f, .aux1⟩ := ⟨hf_lt, by simp [hkf, NodeKind.hasPort]⟩
  have hfA2 : g.Active ⟨f, .aux2⟩ := ⟨hf_lt, by simp [hkf, NodeKind.hasPort]⟩
  have huA1 : g.Active ⟨u, .aux1⟩ := ⟨hu_lt, by rw [hku]; exact hk_port .aux1⟩
  have huA2 : g.Active ⟨u, .aux2⟩ := ⟨hu_lt, by rw [hku]; exact hk_port .aux2⟩
  set g0 := (g.kill f).kill u
  set g1 := (g0.alloc k).1
  set g2 := (g1.alloc k).1
  set g3 := (g2.alloc .fan).1
  set g4 := (g3.alloc .fan).1
  have hg0_len : g0.nodes.length = g.nodes.length := by simp [g0]
  have hg1_len : g1.nodes.length = g.nodes.length + 1 := by simp [g1, hg0_len]
  have hg2_len : g2.nodes.length = g.nodes.length + 2 := by simp [g2, hg1_len]
  have hg3_len : g3.nodes.length = g.nodes.length + 3 := by simp [g3, hg2_len]
  have hg4_len : g4.nodes.length = g.nodes.length + 4 := by simp [g4, hg3_len]
  have hu1_id : (g0.alloc k).2 = g.nodes.length := by simp [hg0_len]
  have hu2_id : (g1.alloc k).2 = g.nodes.length + 1 := by simp [hg1_len]
  have hd1_id : (g2.alloc .fan).2 = g.nodes.length + 2 := by simp [hg2_len]
  have hd2_id : (g3.alloc .fan).2 = g.nodes.length + 3 := by simp [hg3_len]
  let id0 : Nat := g.nodes.length
  let id1 : Nat := g.nodes.length + 1
  let id2 : Nat := g.nodes.length + 2
  let id3 : Nat := g.nodes.length + 3
  set g5 := ((((g4.wire ⟨id0, .aux1⟩ ⟨id2, .aux1⟩).wire ⟨id1, .aux1⟩ ⟨id2, .aux2⟩).wire
    ⟨id0, .aux2⟩ ⟨id3, .aux1⟩).wire ⟨id1, .aux2⟩ ⟨id3, .aux2⟩)
  have hg5_len : g5.nodes.length = g.nodes.length + 4 := by simp [g5, hg4_len]
  have hkg5 : ∀ i, g5.kindOf i = g4.kindOf i := fun i => by simp [g5]
  let o0 : Endpoint := ⟨f, .aux1⟩
  let o1 : Endpoint := ⟨f, .aux2⟩
  let o2 : Endpoint := ⟨u, .aux1⟩
  let o3 : Endpoint := ⟨u, .aux2⟩
  let n0 : Endpoint := ⟨id0, .prin⟩
  let n1 : Endpoint := ⟨id1, .prin⟩
  let n2 : Endpoint := ⟨id2, .prin⟩
  let n3 : Endpoint := ⟨id3, .prin⟩
  have hstep_eq : stepCommute g f u k = splice4 g g5 o0 o1 o2 o3 n0 n1 n2 n3 := by
    unfold stepCommute; dsimp only; rw [hu1_id, hu2_id, hd1_id, hd2_id]
  have hkg4_id0 : g4.kindOf id0 = k := by
    unfold g4; rw [kindOf_alloc_old g3 .fan (by rw [hg3_len]; dsimp [id0, NodeId]; omega)]
    unfold g3; rw [kindOf_alloc_old g2 .fan (by rw [hg2_len]; dsimp [id0, NodeId]; omega)]
    unfold g2; rw [kindOf_alloc_old g1 k (by rw [hg1_len]; dsimp [id0, NodeId]; omega)]
    unfold g1; dsimp [id0]; rw [← hg0_len]; exact kindOf_alloc_new g0 k
  have hkg4_id1 : g4.kindOf id1 = k := by
    unfold g4; rw [kindOf_alloc_old g3 .fan (by rw [hg3_len]; dsimp [id1, NodeId]; omega)]
    unfold g3; rw [kindOf_alloc_old g2 .fan (by rw [hg2_len]; dsimp [id1, NodeId]; omega)]
    unfold g2; dsimp [id1]; rw [← hg1_len]; exact kindOf_alloc_new g1 k
  have hkg4_id2 : g4.kindOf id2 = .fan := by
    unfold g4; rw [kindOf_alloc_old g3 .fan (by rw [hg3_len]; dsimp [id2, NodeId]; omega)]
    unfold g3; dsimp [id2]; rw [← hg2_len]; exact kindOf_alloc_new g2 .fan
  have hkg4_id3 : g4.kindOf id3 = .fan := by
    unfold g4; dsimp [id3]; rw [← hg3_len]; exact kindOf_alloc_new g3 .fan
  have hkg4_old : ∀ i, i < g.nodes.length → g4.kindOf i = g0.kindOf i := by
    intro i hi
    have hi' : (i : Nat) < g.nodes.length := hi
    unfold g4; rw [kindOf_alloc_old g3 .fan (by rw [hg3_len]; exact Nat.lt_trans hi' (Nat.lt_add_of_pos_right (by decide)))]
    unfold g3; rw [kindOf_alloc_old g2 .fan (by rw [hg2_len]; exact Nat.lt_trans hi' (Nat.lt_add_of_pos_right (by decide)))]
    unfold g2; rw [kindOf_alloc_old g1 k (by rw [hg1_len]; exact Nat.lt_succ_of_lt hi')]
    unfold g1; exact kindOf_alloc_old g0 k (by rw [hg0_len]; exact hi')
  have hg4_get_old : ∀ x : Endpoint, x.node < g.nodes.length → x.node ≠ f → x.node ≠ u →
      g4.get x = g.get x := by
    intro x hlt hxf hxu
    unfold g4; rw [get_alloc_old g3 .fan (by rw [hg3_len]; exact Nat.lt_trans hlt (Nat.lt_add_of_pos_right (by decide)))]
    unfold g3; rw [get_alloc_old g2 .fan (by rw [hg2_len]; exact Nat.lt_trans hlt (Nat.lt_add_of_pos_right (by decide)))]
    unfold g2; rw [get_alloc_old g1 k (by rw [hg1_len]; exact Nat.lt_succ_of_lt hlt)]
    unfold g1; rw [get_alloc_old g0 k (by rw [hg0_len]; exact hlt)]
    unfold g0; rw [get_kill_ne _ (Ne.symm hxu), get_kill_ne _ (Ne.symm hxf)]
  have hlt0 : id0 < g4.nodes.length := by rw [hg4_len]; dsimp [id0]; omega
  have hlt1 : id1 < g4.nodes.length := by rw [hg4_len]; dsimp [id1]; omega
  have hlt2 : id2 < g4.nodes.length := by rw [hg4_len]; dsimp [id2]; omega
  have hlt3 : id3 < g4.nodes.length := by rw [hg4_len]; dsimp [id3]; omega
  have h_wire_get : ∀ x : Endpoint, g5.get x =
      if x = ⟨id1, .aux2⟩ then ⟨id3, .aux2⟩
      else if x = ⟨id3, .aux2⟩ then ⟨id1, .aux2⟩
      else if x = ⟨id0, .aux2⟩ then ⟨id3, .aux1⟩
      else if x = ⟨id3, .aux1⟩ then ⟨id0, .aux2⟩
      else if x = ⟨id1, .aux1⟩ then ⟨id2, .aux2⟩
      else if x = ⟨id2, .aux2⟩ then ⟨id1, .aux1⟩
      else if x = ⟨id0, .aux1⟩ then ⟨id2, .aux1⟩
      else if x = ⟨id2, .aux1⟩ then ⟨id0, .aux1⟩
      else g4.get x := by
    intro x
    unfold g5
    have hwire_step : ∀ (m : Net) (a b : Endpoint), a.node < m.nodes.length → b.node < m.nodes.length →
        a ≠ b → (m.wire a b).get x = if x = a then b else if x = b then a else m.get x := by
      intro m a b ha hb hab
      by_cases hxa : x = a
      · subst hxa; rw [get_wire_left m ha hab]; simp
      · by_cases hxb : x = b
        · subst hxb; rw [get_wire_right m hb]; simp [hxa]
        · rw [get_wire_ne m (Ne.symm hxa) (Ne.symm hxb)]; simp [hxa, hxb]
    rw [hwire_step _ ⟨id1, .aux2⟩ ⟨id3, .aux2⟩ (by simp [hlt1]) (by simp [hlt3]) (by intro h'; have := congrArg Endpoint.node h'; dsimp [id1, id3, NodeId] at this; omega)]
    rw [hwire_step _ ⟨id0, .aux2⟩ ⟨id3, .aux1⟩ (by simp [hlt0]) (by simp [hlt3]) (by intro h'; have := congrArg Endpoint.node h'; dsimp [id0, id3, NodeId] at this; omega)]
    rw [hwire_step _ ⟨id1, .aux1⟩ ⟨id2, .aux2⟩ (by simp [hlt1]) (by simp [hlt2]) (by intro h'; have := congrArg Endpoint.node h'; dsimp [id1, id2, NodeId] at this; omega)]
    rw [hwire_step _ ⟨id0, .aux1⟩ ⟨id2, .aux1⟩ hlt0 hlt2 (by intro h'; have := congrArg Endpoint.node h'; dsimp [id0, id2, NodeId] at this; omega)]
  have ho01 : o0 ≠ o1 := by intro h'; dsimp [o0, o1] at h'; cases h'
  have ho02 : o0 ≠ o2 := fun h' => hne (congrArg Endpoint.node h')
  have ho03 : o0 ≠ o3 := fun h' => hne (congrArg Endpoint.node h')
  have ho12 : o1 ≠ o2 := fun h' => hne (congrArg Endpoint.node h')
  have ho13 : o1 ≠ o3 := fun h' => hne (congrArg Endpoint.node h')
  have ho23 : o2 ≠ o3 := by intro h'; dsimp [o2, o3] at h'; cases h'
  have hn01 : n0 ≠ n1 := fun h' => by have := congrArg Endpoint.node h'; dsimp [n0, n1, id0, id1, NodeId] at this; omega
  have hn02 : n0 ≠ n2 := fun h' => by have := congrArg Endpoint.node h'; dsimp [n0, n2, id0, id2, NodeId] at this; omega
  have hn03 : n0 ≠ n3 := fun h' => by have := congrArg Endpoint.node h'; dsimp [n0, n3, id0, id3, NodeId] at this; omega
  have hn12 : n1 ≠ n2 := fun h' => by have := congrArg Endpoint.node h'; dsimp [n1, n2, id1, id2, NodeId] at this; omega
  have hn13 : n1 ≠ n3 := fun h' => by have := congrArg Endpoint.node h'; dsimp [n1, n3, id1, id3, NodeId] at this; omega
  have hn23 : n2 ≠ n3 := fun h' => by have := congrArg Endpoint.node h'; dsimp [n2, n3, id2, id3, NodeId] at this; omega
  have hfresh : ∀ e, g.Active e → e.node < g.nodes.length → e ≠ n0 ∧ e ≠ n1 ∧ e ≠ n2 ∧ e ≠ n3 := by
    intro e _ hlt
    have hlt' : (e.node : Nat) < g.nodes.length := hlt
    dsimp [NodeId] at hlt'
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h'; have := congrArg Endpoint.node h'; dsimp [n0, n1, n2, n3, id0, id1, id2, id3, NodeId] at this; omega)
  have hget := get_splice4 (gNew := g5) h (o0 := o0) (o1 := o1) (o2 := o2) (o3 := o3)
    hfA1 hfA2 huA1 huA2 ho01 ho02 ho03 ho12 ho13 ho23
    (n0 := n0) (n1 := n1) (n2 := n2) (n3 := n3)
    (by rw [hg5_len]; dsimp [n0, id0, NodeId]; omega)
    (by rw [hg5_len]; dsimp [n1, id1, NodeId]; omega)
    (by rw [hg5_len]; dsimp [n2, id2, NodeId]; omega)
    (by rw [hg5_len]; dsimp [n3, id3, NodeId]; omega)
    hn01 hn02 hn03 hn12 hn13 hn23 hfresh (by rw [hg5_len]; omega)
  let nk : Fin 4 → NodeKind := fun j => match j.val with | 0 => k | 1 => k | _ => .fan
  let bnd : Fin 4 → Endpoint := fun j => match j.val with | 0 => o0 | 1 => o1 | 2 => o2 | _ => o3
  let φ : Endpoint → Endpoint := fun x =>
    if x = o0 then n0 else if x = o1 then n1 else if x = o2 then n2 else if x = o3 then n3 else x
  let ψ : Endpoint → Endpoint := fun y =>
    if y = n0 then o0 else if y = n1 then o1 else if y = n2 then o2 else if y = n3 then o3 else y
  have hi01 : id0 ≠ id1 := by dsimp [id0, id1]; omega
  have hi02 : id0 ≠ id2 := by dsimp [id0, id2]; omega
  have hi03 : id0 ≠ id3 := by dsimp [id0, id3]; omega
  have hi12 : id1 ≠ id2 := by dsimp [id1, id2]; omega
  have hi13 : id1 ≠ id3 := by dsimp [id1, id3]; omega
  have hi23 : id2 ≠ id3 := by dsimp [id2, id3]; omega
  have hget_aux : ∀ (j : Fin 4) (p : Port), p ≠ .prin →
      (splice4 g g5 o0 o1 o2 o3 n0 n1 n2 n3).get ⟨g.nodes.length + j.val, p⟩ =
        g5.get ⟨g.nodes.length + j.val, p⟩ := by
    intro j p hp
    rw [hget]
    have hge : g.nodes.length ≤ g.nodes.length + j.val := Nat.le_add_right _ _
    have hyn0 : (⟨g.nodes.length + j.val, p⟩ : Endpoint) ≠ n0 := fun h' => hp (congrArg Endpoint.port h')
    have hyn1 : (⟨g.nodes.length + j.val, p⟩ : Endpoint) ≠ n1 := fun h' => hp (congrArg Endpoint.port h')
    have hyn2 : (⟨g.nodes.length + j.val, p⟩ : Endpoint) ≠ n2 := fun h' => hp (congrArg Endpoint.port h')
    have hyn3 : (⟨g.nodes.length + j.val, p⟩ : Endpoint) ≠ n3 := fun h' => hp (congrArg Endpoint.port h')
    have hyg0 : (⟨g.nodes.length + j.val, p⟩ : Endpoint) ≠ g.get o0 := fun h' => by
      have h1 := (h.target_active o0 hfA1).1; rw [← h'] at h1; exact Nat.not_lt.mpr hge h1
    have hyg1 : (⟨g.nodes.length + j.val, p⟩ : Endpoint) ≠ g.get o1 := fun h' => by
      have h1 := (h.target_active o1 hfA2).1; rw [← h'] at h1; exact Nat.not_lt.mpr hge h1
    have hyg2 : (⟨g.nodes.length + j.val, p⟩ : Endpoint) ≠ g.get o2 := fun h' => by
      have h1 := (h.target_active o2 huA1).1; rw [← h'] at h1; exact Nat.not_lt.mpr hge h1
    have hyg3 : (⟨g.nodes.length + j.val, p⟩ : Endpoint) ≠ g.get o3 := fun h' => by
      have h1 := (h.target_active o3 huA2).1; rw [← h'] at h1; exact Nat.not_lt.mpr hge h1
    simp only [hyn0, hyn1, hyn2, hyn3, hyg0, hyg1, hyg2, hyg3, false_and, ↓reduceIte]
  refine {
    k := 4
    len_eq := by rw [hstep_eq, splice4_length, hg5_len]
    newKind := nk
    newKind_ne_dead := fun j => by fin_cases j <;> simp [nk, hk_ne_dead]
    newKind_ne_root := fun j => by fin_cases j <;> simp [nk, hk_ne_root]
    kind_old := fun i hi => by
      rw [hstep_eq, kindOf_splice4, hkg5, hkg4_old i hi]
      unfold g0
      by_cases hiu : i = u
      · subst hiu; simp [kindOf_kill_same]
      · rw [kindOf_kill_ne _ (Ne.symm hiu)]
        by_cases hif : i = f
        · subst hif; simp [hiu, kindOf_kill_same]
        · rw [kindOf_kill_ne _ (Ne.symm hif)]; simp [hif, hiu]
    kind_new := fun j => by
      rw [hstep_eq, kindOf_splice4, hkg5]
      fin_cases j
      · simpa [nk, id0] using hkg4_id0
      · simpa [nk, id1] using hkg4_id1
      · simpa [nk, id2] using hkg4_id2
      · simpa [nk, id3] using hkg4_id3
    intGet := commuteIntGet
    int_spec := fun j p hp _ => by
      rw [hstep_eq]
      fin_cases j <;> cases p
      · exact absurd rfl hp
      · refine ⟨⟨2, by decide⟩, .aux1, rfl, by decide, by simp [nk, NodeKind.hasPort], ?_⟩
        rw [hget_aux ⟨0, by decide⟩ .aux1 hp, h_wire_get]; simp [id0, id1, id2, id3, hi01, hi03]
      · refine ⟨⟨3, by decide⟩, .aux1, rfl, by decide, by simp [nk, NodeKind.hasPort], ?_⟩
        rw [hget_aux ⟨0, by decide⟩ .aux2 hp, h_wire_get]; simp [id0, id1, id2, id3, hi01, hi03]
      · exact absurd rfl hp
      · refine ⟨⟨2, by decide⟩, .aux2, rfl, by decide, by simp [nk, NodeKind.hasPort], ?_⟩
        rw [hget_aux ⟨1, by decide⟩ .aux1 hp, h_wire_get]; simp [id0, id1, id2, id3, hi13]
      · refine ⟨⟨3, by decide⟩, .aux2, rfl, by decide, by simp [nk, NodeKind.hasPort], ?_⟩
        rw [hget_aux ⟨1, by decide⟩ .aux2 hp, h_wire_get]; simp [id0, id1, id2, id3]
      · exact absurd rfl hp
      · refine ⟨⟨0, by decide⟩, .aux1, rfl, by decide, by simp [nk, hk_port], ?_⟩
        rw [hget_aux ⟨2, by decide⟩ .aux1 hp, h_wire_get]; simp [id0, id1, id2, id3, hi02.symm, hi12.symm, hi23]
      · refine ⟨⟨1, by decide⟩, .aux1, rfl, by decide, by simp [nk, hk_port], ?_⟩
        rw [hget_aux ⟨2, by decide⟩ .aux2 hp, h_wire_get]; simp [id0, id1, id2, id3, hi02.symm, hi12.symm, hi23]
      · exact absurd rfl hp
      · refine ⟨⟨0, by decide⟩, .aux2, rfl, by decide, by simp [nk, hk_port], ?_⟩
        rw [hget_aux ⟨3, by decide⟩ .aux1 hp, h_wire_get]; simp [id0, id1, id2, id3]
      · refine ⟨⟨1, by decide⟩, .aux2, rfl, by decide, by simp [nk, hk_port], ?_⟩
        rw [hget_aux ⟨3, by decide⟩ .aux2 hp, h_wire_get]; simp [id0, id1, id2, id3, hi13.symm]
    boundary := bnd
    boundary_inj := fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp only [bnd] at hij ⊢ <;>
        first | rfl
              | exact absurd hij ho01 | exact absurd hij ho02 | exact absurd hij ho03
              | exact absurd hij ho12 | exact absurd hij ho13 | exact absurd hij ho23
              | exact absurd hij ho01.symm | exact absurd hij ho02.symm | exact absurd hij ho03.symm
              | exact absurd hij ho12.symm | exact absurd hij ho13.symm | exact absurd hij ho23.symm
    boundary_active := fun j => by fin_cases j <;> simp [bnd, o0, o1, o2, o3, hfA1, hfA2, huA1, huA2]
    boundary_node := fun j => by fin_cases j <;> simp [bnd, o0, o1, o2, o3]
    boundary_ne_prin := fun j => by fin_cases j <;> simp [bnd, o0, o1, o2, o3]
    boundary_cover := fun x _ hfu' hxf0 hxu0 => by
      rcases hfu' with h' | h'
      · cases x with | mk nd pt =>
          simp only at h'; subst h'
          cases pt with
          | prin => exact absurd rfl hxf0
          | aux1 => exact ⟨⟨0, by decide⟩, rfl⟩
          | aux2 => exact ⟨⟨1, by decide⟩, rfl⟩
      · cases x with | mk nd pt =>
          simp only at h'; subst h'
          cases pt with
          | prin => exact absurd rfl hxu0
          | aux1 => exact ⟨⟨2, by decide⟩, rfl⟩
          | aux2 => exact ⟨⟨3, by decide⟩, rfl⟩
    φ := φ
    ψ := ψ
    φ_boundary := fun j => by
      fin_cases j
      · simp [φ, bnd, n0, id0]
      · simp [φ, bnd, n1, id1, ho01.symm]
      · simp [φ, bnd, n2, id2, ho02.symm, ho12.symm]
      · simp [φ, bnd, n3, id3, ho03.symm, ho13.symm, ho23.symm]
    φ_other := fun x hx => by
      have h0 := hx ⟨0, by decide⟩; have h1 := hx ⟨1, by decide⟩
      have h2 := hx ⟨2, by decide⟩; have h3 := hx ⟨3, by decide⟩
      simp [bnd] at h0 h1 h2 h3
      simp [φ, h0, h1, h2, h3]
    ψ_new := fun j => by
      fin_cases j
      · simp [ψ, bnd, n0, id0]
      · simp [ψ, bnd, n1, id1, hn01.symm]
      · simp [ψ, bnd, n2, id2, hn02.symm, hn12.symm]
      · simp [ψ, bnd, n3, id3, hn03.symm, hn13.symm, hn23.symm]
    ψ_other := fun y hy => by
      have h0 := hy ⟨0, by decide⟩; have h1 := hy ⟨1, by decide⟩
      have h2 := hy ⟨2, by decide⟩; have h3 := hy ⟨3, by decide⟩
      dsimp only at h0 h1 h2 h3
      simp only [Nat.add_zero] at h0
      simp [ψ, n0, n1, n2, n3, id0, id1, id2, id3, h0, h1, h2, h3]
    get_ext := fun y hy hyext => by
      rw [hstep_eq] at hy ⊢
      rw [hget y]; dsimp only
      by_cases hy0 : y = n0
      · subst hy0; simp [φ, ψ]
      · by_cases hy1 : y = n1
        · subst hy1; simp [φ, ψ, hn01.symm]
        · by_cases hy2 : y = n2
          · subst hy2; simp [φ, ψ, hn02.symm, hn12.symm]
          · by_cases hy3 : y = n3
            · subst hy3; simp [φ, ψ, hn03.symm, hn13.symm, hn23.symm]
            · have hy_lt : y.node < g.nodes.length := by
                rcases hyext with hlt | hpr
                · exact hlt
                · have hlt4 : (y.node : Nat) < g.nodes.length + 4 := by
                    have := hy.1; rw [splice4_length, hg5_len] at this; exact this
                  have hne0 : y.node ≠ id0 := fun h' => hy0 (by cases y; simp only at h' hpr; subst h'; subst hpr; rfl)
                  have hne1 : y.node ≠ id1 := fun h' => hy1 (by cases y; simp only at h' hpr; subst h'; subst hpr; rfl)
                  have hne2 : y.node ≠ id2 := fun h' => hy2 (by cases y; simp only at h' hpr; subst h'; subst hpr; rfl)
                  have hne3 : y.node ≠ id3 := fun h' => hy3 (by cases y; simp only at h' hpr; subst h'; subst hpr; rfl)
                  exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp
                    (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp
                      (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp
                        (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt4) hne3)) hne2)) hne1)) hne0
              have hy_old_k : g0.kindOf y.node = (splice4 g g5 o0 o1 o2 o3 n0 n1 n2 n3).kindOf y.node := by
                rw [kindOf_splice4, hkg5, hkg4_old y.node hy_lt]
              have hy_ne_u : y.node ≠ u := fun h' => by
                have hp2 := hy.2; rw [← hy_old_k, h'] at hp2
                simp [g0, kindOf_kill_same, NodeKind.hasPort] at hp2
              have hy_ne_f : y.node ≠ f := fun h' => by
                have hp2 := hy.2; rw [← hy_old_k, h'] at hp2
                unfold g0 at hp2; rw [kindOf_kill_ne _ (Ne.symm hne), kindOf_kill_same] at hp2
                simp [NodeKind.hasPort] at hp2
              have hyA : g.Active y := by
                refine ⟨hy_lt, ?_⟩
                have hp2 := hy.2; rw [← hy_old_k] at hp2
                unfold g0 at hp2; rw [kindOf_kill_ne _ (Ne.symm hy_ne_u), kindOf_kill_ne _ (Ne.symm hy_ne_f)] at hp2
                exact hp2
              have hψy : ψ y = y := by simp [ψ, hy0, hy1, hy2, hy3]
              rw [hψy]
              simp only [hy0, hy1, hy2, hy3, ↓reduceIte]
              have hy_ne_o : y ≠ o0 ∧ y ≠ o1 ∧ y ≠ o2 ∧ y ≠ o3 :=
                ⟨fun h' => hy_ne_f (congrArg Endpoint.node h'), fun h' => hy_ne_f (congrArg Endpoint.node h'),
                 fun h' => hy_ne_u (congrArg Endpoint.node h'), fun h' => hy_ne_u (congrArg Endpoint.node h')⟩
              by_cases hg0 : g.get y = o0
              · have hy_eq : y = g.get o0 := by rw [← hg0, h.symm y hyA]
                rw [hg0]; rw [hy_eq] at hy_ne_o
                simp only [φ, hy_eq, hy_ne_o.1, hy_ne_o.2.1, hy_ne_o.2.2.1, hy_ne_o.2.2.2,
                  ne_eq, not_false_eq_true, and_self, ↓reduceIte]
              · have hne_g0 : y ≠ g.get o0 := fun h' => hg0 (by rw [h', h.symm o0 hfA1])
                by_cases hg1 : g.get y = o1
                · have hy_eq : y = g.get o1 := by rw [← hg1, h.symm y hyA]
                  rw [hg1]; rw [hy_eq] at hy_ne_o hne_g0
                  simp only [φ, ho01.symm, hy_eq, hne_g0, hy_ne_o.1, hy_ne_o.2.1, hy_ne_o.2.2.1, hy_ne_o.2.2.2,
                    ne_eq, not_false_eq_true, and_self, false_and, ↓reduceIte]
                · have hne_g1 : y ≠ g.get o1 := fun h' => hg1 (by rw [h', h.symm o1 hfA2])
                  by_cases hg2 : g.get y = o2
                  · have hy_eq : y = g.get o2 := by rw [← hg2, h.symm y hyA]
                    rw [hg2]; rw [hy_eq] at hy_ne_o hne_g0 hne_g1
                    simp only [φ, ho02.symm, ho12.symm, hy_eq, hne_g0, hne_g1,
                      hy_ne_o.1, hy_ne_o.2.1, hy_ne_o.2.2.1, hy_ne_o.2.2.2,
                      ne_eq, not_false_eq_true, and_self, false_and, ↓reduceIte]
                  · have hne_g2 : y ≠ g.get o2 := fun h' => hg2 (by rw [h', h.symm o2 huA1])
                    by_cases hg3 : g.get y = o3
                    · have hy_eq : y = g.get o3 := by rw [← hg3, h.symm y hyA]
                      rw [hg3]; rw [hy_eq] at hy_ne_o hne_g0 hne_g1 hne_g2
                      simp only [φ, ho03.symm, ho13.symm, ho23.symm, hy_eq, hne_g0, hne_g1, hne_g2,
                        hy_ne_o.1, hy_ne_o.2.1, hy_ne_o.2.2.1, hy_ne_o.2.2.2,
                        ne_eq, not_false_eq_true, and_self, false_and, ↓reduceIte]
                    · have hne_g3 : y ≠ g.get o3 := fun h' => hg3 (by rw [h', h.symm o3 huA2])
                      simp only [hne_g0, hne_g1, hne_g2, hne_g3, false_and, ↓reduceIte]
                      rw [h_wire_get y]
                      have hy_not_new : y.node ≠ id0 ∧ y.node ≠ id1 ∧ y.node ≠ id2 ∧ y.node ≠ id3 := by
                        have hlt : (y.node : Nat) < g.nodes.length := hy_lt
                        dsimp [NodeId] at hlt
                        refine ⟨?_, ?_, ?_, ?_⟩ <;> (dsimp [id0, id1, id2, id3, NodeId]; omega)
                      have hni : y ≠ ⟨id1, .aux2⟩ ∧ y ≠ ⟨id3, .aux2⟩ ∧ y ≠ ⟨id0, .aux2⟩ ∧ y ≠ ⟨id3, .aux1⟩ ∧
                          y ≠ ⟨id1, .aux1⟩ ∧ y ≠ ⟨id2, .aux2⟩ ∧ y ≠ ⟨id0, .aux1⟩ ∧ y ≠ ⟨id2, .aux1⟩ := by
                        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                          (intro h'; have := congrArg Endpoint.node h'; dsimp at this;
                           first | exact hy_not_new.1 this | exact hy_not_new.2.1 this
                                 | exact hy_not_new.2.2.1 this | exact hy_not_new.2.2.2 this)
                      simp only [hni.1, hni.2.1, hni.2.2.1, hni.2.2.2.1,
                        hni.2.2.2.2.1, hni.2.2.2.2.2.1, hni.2.2.2.2.2.2.1, hni.2.2.2.2.2.2.2, ↓reduceIte]
                      rw [hg4_get_old y hy_lt hy_ne_f hy_ne_u]
                      simp only [φ, hg0, hg1, hg2, hg3, ↓reduceIte]
  }

/-- `resolvePartner` agrees with `follow ... 2` on every external neighbor of `{p1, p2, q1, q2}`. -/
theorem resolvePartner_eq_follow {g : Net} (h : g.WellFormed)
    {p1 p2 q1 q2 x : Endpoint}
    (hp1 : g.Active p1) (hp2 : g.Active p2) (hq1 : g.Active q1) (hq2 : g.Active q2)
    (h12 : p1 ≠ p2) (h1q1 : p1 ≠ q1) (h1q2 : p1 ≠ q2)
    (h2q1 : p2 ≠ q1) (h2q2 : p2 ≠ q2) (hq12 : q1 ≠ q2)
    (hx_in : x = p1 ∨ x = p2 ∨ x = q1 ∨ x = q2)
    (hgx_out : g.get x ≠ p1 ∧ g.get x ≠ p2 ∧ g.get x ≠ q1 ∧ g.get x ≠ q2) :
    resolvePartner g p1 p2 q1 q2 (pairInv p1 p2 q1 q2 x) =
      some (follow g.get (inQuad p1 p2 q1 q2) (pairInv p1 p2 q1 q2) 2 (g.get x)) := by
  have hxA : g.Active x := by rcases hx_in with rfl | rfl | rfl | rfl <;> assumption
  have hin_x : inQuad p1 p2 q1 q2 x = true := by rcases hx_in with rfl | rfl | rfl | rfl <;> simp [inQuad]
  have hτ_in : ∀ z, (z = p1 ∨ z = p2 ∨ z = q1 ∨ z = q2) →
      (pairInv p1 p2 q1 q2 z = p1 ∨ pairInv p1 p2 q1 q2 z = p2 ∨
       pairInv p1 p2 q1 q2 z = q1 ∨ pairInv p1 p2 q1 q2 z = q2) := by
    rintro z (rfl | rfl | rfl | rfl) <;> simp [pairInv, h12.symm, h1q1.symm, h1q2.symm, h2q1, h2q2.symm, hq12.symm]
  have hhop : ∀ z, (z = p1 ∨ z = p2 ∨ z = q1 ∨ z = q2) →
      (if z = p1 then some (g.get q1)
       else if z = q1 then some (g.get p1)
       else if z = p2 then some (g.get q2)
       else if z = q2 then some (g.get p2)
       else none) = some (g.get (pairInv p1 p2 q1 q2 z)) := by
    rintro z (rfl | rfl | rfl | rfl) <;> simp [pairInv, h12.symm, h1q1.symm, h1q2.symm, h2q1, h2q2.symm, hq12.symm]
  -- Evaluate `follow ... 2 (g.get x)`
  unfold follow
  dsimp only
  rw [h.symm x hxA, hin_x]
  simp only [↓reduceIte]
  unfold follow
  dsimp only
  set e1 := g.get (pairInv p1 p2 q1 q2 x)
  by_cases he1 : e1 = p1 ∨ e1 = p2 ∨ e1 = q1 ∨ e1 = q2
  · have hin1 : inQuad p1 p2 q1 q2 e1 = true := by rcases he1 with he | he | he | he <;> simp [inQuad, he]
    rw [hin1]; simp only [↓reduceIte]
    unfold follow
    rcases resolvePartner_spec h hp1 hp2 hq1 hq2 h12 h1q1 h1q2 h2q1 h2q2 hq12 hx_in hgx_out with
      ⟨b, hres, _, _, _, _, _⟩
    -- Unfold `resolvePartner` to see it equals `some (g.get (pairInv ... e1))`
    have hres2 : resolvePartner g p1 p2 q1 q2 (pairInv p1 p2 q1 q2 x) =
        if !inQuad p1 p2 q1 q2 (g.get (pairInv p1 p2 q1 q2 e1)) then
          some (g.get (pairInv p1 p2 q1 q2 e1))
        else
          match (if g.get (pairInv p1 p2 q1 q2 e1) = p1 then some (g.get q1)
                 else if g.get (pairInv p1 p2 q1 q2 e1) = q1 then some (g.get p1)
                 else if g.get (pairInv p1 p2 q1 q2 e1) = p2 then some (g.get q2)
                 else if g.get (pairInv p1 p2 q1 q2 e1) = q2 then some (g.get p2) else none) with
          | none => none
          | some e3 => if !inQuad p1 p2 q1 q2 e3 then some e3 else none := by
      unfold resolvePartner; dsimp only
      have h1 : (e1 == p1 || e1 == p2 || e1 == q1 || e1 == q2) = true := hin1
      change (if !(e1 == p1 || e1 == p2 || e1 == q1 || e1 == q2) = true then some e1 else _) = _
      simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_true]
      rw [hhop e1 he1]; rfl
    -- Wait: we know `e2 := g.get (pairInv ... e1)` is NOT in `inQuad`! Let's prove it directly:
    have hb0_in := hτ_in x hx_in
    have hb0A : g.Active (pairInv p1 p2 q1 q2 x) := by rcases hb0_in with h' | h' | h' | h' <;> (rw [h']; assumption)
    have hb1_in := hτ_in e1 he1
    have hb1A : g.Active (pairInv p1 p2 q1 q2 e1) := by rcases hb1_in with h' | h' | h' | h' <;> (rw [h']; assumption)
    have hnot_in2 : inQuad p1 p2 q1 q2 (g.get (pairInv p1 p2 q1 q2 e1)) = false := by
      -- Since `resolvePartner` returned `some b`, let's just check all 4 cases of `g.get (τ e1) ∈ I`:
      have hne_x : e1 ≠ x := fun h' => by
        have := h.symm _ hb0A; rw [show g.get (pairInv p1 p2 q1 q2 x) = x from h'] at this
        rcases hb0_in with h1 | h1 | h1 | h1
        · exact hgx_out.1 (this.trans h1)
        · exact hgx_out.2.1 (this.trans h1)
        · exact hgx_out.2.2.1 (this.trans h1)
        · exact hgx_out.2.2.2 (this.trans h1)
      have hne_b0 : e1 ≠ pairInv p1 p2 q1 q2 x := h.no_self_loop _ hb0A
      have hb1_ne_e1 : pairInv p1 p2 q1 q2 e1 ≠ e1 := by
        rcases he1 with h' | h' | h' | h' <;> simp [h', pairInv, h12.symm, h1q1, h1q1.symm, h1q2.symm, h2q1, h2q2, h2q2.symm, hq12.symm]
      have hττ : ∀ z, (z = p1 ∨ z = p2 ∨ z = q1 ∨ z = q2) → pairInv p1 p2 q1 q2 (pairInv p1 p2 q1 q2 z) = z := by
        rintro z (rfl | rfl | rfl | rfl) <;> simp [pairInv, h12.symm, h1q1.symm, h1q2.symm, h2q1, h2q2.symm, hq12.symm]
      have hb1_ne_x : pairInv p1 p2 q1 q2 e1 ≠ x := fun h' => hne_b0 (by rw [← hττ e1 he1, h'])
      have hb1_ne_b0 : pairInv p1 p2 q1 q2 e1 ≠ pairInv p1 p2 q1 q2 x := fun h' => hne_x (by rw [← hττ e1 he1, h', hττ x hx_in])
      -- Now `g.get b1` cannot be any of `{x, b0, e1, b1}`, which exhausts `{p1, p2, q1, q2}`!
      have hne1 : g.get (pairInv p1 p2 q1 q2 e1) ≠ x := fun h' => by
        have := h.symm _ hb1A; rw [h'] at this
        rcases hb1_in with h1 | h1 | h1 | h1
        · exact hgx_out.1 (this.trans h1)
        · exact hgx_out.2.1 (this.trans h1)
        · exact hgx_out.2.2.1 (this.trans h1)
        · exact hgx_out.2.2.2 (this.trans h1)
      have hne2 : g.get (pairInv p1 p2 q1 q2 e1) ≠ pairInv p1 p2 q1 q2 x := fun h' =>
        hb1_ne_e1 (by rw [← h.symm _ hb1A, h'])
      have hne3 : g.get (pairInv p1 p2 q1 q2 e1) ≠ e1 := fun h' =>
        hb1_ne_b0 (by rw [← h.symm _ hb1A, h', h.symm _ hb0A])
      have hne4 : g.get (pairInv p1 p2 q1 q2 e1) ≠ pairInv p1 p2 q1 q2 e1 := h.no_self_loop _ hb1A
      cases hq : inQuad p1 p2 q1 q2 (g.get (pairInv p1 p2 q1 q2 e1))
      · rfl
      · exfalso
        simp only [inQuad, Bool.or_eq_true, beq_iff_eq] at hq
        rcases hx_in with rfl | rfl | rfl | rfl <;> rcases he1 with he | he | he | he <;>
          simp [pairInv, he, h12.symm, h1q1.symm, h1q2.symm, h2q1, h2q2.symm, hq12.symm] at hq hne_x hne_b0 hne1 hne2 hne3 hne4 <;>
          rcases hq with ((h' | h') | h') | h' <;>
          first | exact hne1 h' | exact hne2 h' | exact hne3 h' | exact hne4 h'
    rw [hres2, hnot_in2]; simp
  · push Not at he1
    have hin1 : inQuad p1 p2 q1 q2 e1 = false := by simp [inQuad, he1.1, he1.2.1, he1.2.2.1, he1.2.2.2]
    rw [hin1]; simp only [Bool.false_eq_true, ↓reduceIte]
    unfold resolvePartner; dsimp only
    change (if !(e1 == p1 || e1 == p2 || e1 == q1 || e1 == q2) = true then some e1 else _) = some e1
    have h1 : (e1 == p1 || e1 == p2 || e1 == q1 || e1 == q2) = false := hin1
    simp [h1]

def annihilate2_spec {g : Net} (h : g.WellFormed) {u v : NodeId} {p1 p2 q1 q2 : Endpoint}
    (hne : u ≠ v)
    (hku : g.kindOf u = .lam ∨ g.kindOf u = .app ∨ g.kindOf u = .fan)
    (hkv : g.kindOf v = .lam ∨ g.kindOf v = .app ∨ g.kindOf v = .fan)
    (_huv : g.get ⟨u, .prin⟩ = ⟨v, .prin⟩)
    (hp_set : (p1 = ⟨u, .aux1⟩ ∧ p2 = ⟨u, .aux2⟩) ∨ (p1 = ⟨u, .aux2⟩ ∧ p2 = ⟨u, .aux1⟩))
    (hq_set : (q1 = ⟨v, .aux1⟩ ∧ q2 = ⟨v, .aux2⟩) ∨ (q1 = ⟨v, .aux2⟩ ∧ q2 = ⟨v, .aux1⟩)) :
    AnnihSpec g (annihilate2 g u v p1 p2 q1 q2) u v := by
  have hu_lt : u < g.nodes.length :=
    h.active_of_kindOf_ne_dead (by rcases hku with h' | h' | h' <;> simp [h'])
  have hv_lt : v < g.nodes.length :=
    h.active_of_kindOf_ne_dead (by rcases hkv with h' | h' | h' <;> simp [h'])
  have huA1 : g.Active ⟨u, .aux1⟩ := ⟨hu_lt, by rcases hku with h' | h' | h' <;> simp [h', NodeKind.hasPort]⟩
  have huA2 : g.Active ⟨u, .aux2⟩ := ⟨hu_lt, by rcases hku with h' | h' | h' <;> simp [h', NodeKind.hasPort]⟩
  have hvA1 : g.Active ⟨v, .aux1⟩ := ⟨hv_lt, by rcases hkv with h' | h' | h' <;> simp [h', NodeKind.hasPort]⟩
  have hvA2 : g.Active ⟨v, .aux2⟩ := ⟨hv_lt, by rcases hkv with h' | h' | h' <;> simp [h', NodeKind.hasPort]⟩
  have hp1A : g.Active p1 := by rcases hp_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hp2A : g.Active p2 := by rcases hp_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hq1A : g.Active q1 := by rcases hq_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hq2A : g.Active q2 := by rcases hq_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have h12 : p1 ≠ p2 := by rcases hp_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (intro h'; cases h')
  have hq12 : q1 ≠ q2 := by rcases hq_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (intro h'; cases h')
  have hp1_node : p1.node = u := by rcases hp_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hp2_node : p2.node = u := by rcases hp_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hq1_node : q1.node = v := by rcases hq_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hq2_node : q2.node = v := by rcases hq_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have h1q1 : p1 ≠ q1 := fun h' => hne (by rw [← hp1_node, ← hq1_node, h'])
  have h1q2 : p1 ≠ q2 := fun h' => hne (by rw [← hp1_node, ← hq2_node, h'])
  have h2q1 : p2 ≠ q1 := fun h' => hne (by rw [← hp2_node, ← hq1_node, h'])
  have h2q2 : p2 ≠ q2 := fun h' => hne (by rw [← hp2_node, ← hq2_node, h'])
  have hkind : ∀ i, (annihilate2 g u v p1 p2 q1 q2).kindOf i =
      if i = u ∨ i = v then .dead else g.kindOf i := by
    intro i; rw [kindOf_annihilate2]
    by_cases hiv : i = v
    · subst hiv; simp [kindOf_kill_same]
    · rw [kindOf_kill_ne _ (Ne.symm hiv)]
      by_cases hiu : i = u
      · subst hiu; simp [hiv, kindOf_kill_same]
      · rw [kindOf_kill_ne _ (Ne.symm hiu)]; simp [hiu, hiv]
  have hact : ∀ e, (annihilate2 g u v p1 p2 q1 q2).Active e ↔ (e.node ≠ u ∧ e.node ≠ v ∧ g.Active e) := by
    intro e; unfold Active; rw [annihilate2_length, hkind]
    by_cases heu : e.node = u
    · simp [heu, NodeKind.hasPort]
    · by_cases hev : e.node = v
      · simp [heu, hev, NodeKind.hasPort]
      · simp [heu, hev]
  refine {
    len_eq := annihilate2_length g u v p1 p2 q1 q2
    kind_eq := hkind
    p1 := p1
    p2 := p2
    q1 := q1
    q2 := q2
    hp1 := hp1A
    hp2 := hp2A
    hq1 := hq1A
    hq2 := hq2A
    h12 := h12
    h1q1 := h1q1
    h1q2 := h1q2
    h2q1 := h2q1
    h2q2 := h2q2
    hq12 := hq12
    p1_node := hp1_node
    p2_node := hp2_node
    q1_node := hq1_node
    q2_node := hq2_node
    p1_np := by rcases hp_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (intro h'; cases h')
    p2_np := by rcases hp_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (intro h'; cases h')
    q1_np := by rcases hq_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (intro h'; cases h')
    q2_np := by rcases hq_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (intro h'; cases h')
    active_iff := hact
    get_eq := fun e he => by
      rcases (hact e).mp he with ⟨heu, hev, heA⟩
      have hlt_p1 : (g.get p1).node < g.nodes.length := (h.target_active p1 hp1A).1
      have hlt_p2 : (g.get p2).node < g.nodes.length := (h.target_active p2 hp2A).1
      have hlt_q1 : (g.get q1).node < g.nodes.length := (h.target_active q1 hq1A).1
      have hlt_q2 : (g.get q2).node < g.nodes.length := (h.target_active q2 hq2A).1
      have hgn_p12 := h.get_ne_of_ne hp1A hp2A h12
      have hgn_p1q1 := h.get_ne_of_ne hp1A hq1A h1q1
      have hgn_p1q2 := h.get_ne_of_ne hp1A hq2A h1q2
      have hgn_p2q1 := h.get_ne_of_ne hp2A hq1A h2q1
      have hgn_p2q2 := h.get_ne_of_ne hp2A hq2A h2q2
      have hgn_q1q2 := h.get_ne_of_ne hq1A hq2A hq12
      have he_out : e ≠ p1 ∧ e ≠ p2 ∧ e ≠ q1 ∧ e ≠ q2 :=
        ⟨fun h' => heu (by rw [← hp1_node, ← h']), fun h' => heu (by rw [← hp2_node, ← h']),
         fun h' => hev (by rw [← hq1_node, ← h']), fun h' => hev (by rw [← hq2_node, ← h'])⟩
      unfold annihilate2; dsimp only
      rw [get_connectAnnihilate g _ (Or.inr (Or.inr (Or.inr rfl))) h12 h1q1 h1q2 h2q1 h2q2 hq12 (by simp [hlt_q2])]
      rw [get_connectAnnihilate g _ (Or.inr (Or.inr (Or.inl rfl))) h12 h1q1 h1q2 h2q1 h2q2 hq12 (by simp [hlt_q1])]
      rw [get_connectAnnihilate g _ (Or.inr (Or.inl rfl)) h12 h1q1 h1q2 h2q1 h2q2 hq12 (by simp [hlt_p2])]
      rw [get_connectAnnihilate g _ (Or.inl rfl) h12 h1q1 h1q2 h2q1 h2q2 hq12 (by simp [hlt_p1])]
      rw [get_kill_ne _ (Ne.symm hev), get_kill_ne _ (Ne.symm heu)]
      by_cases h1 : g.get e = p1
      · have heq : e = g.get p1 := by rw [← h1, h.symm e heA]
        rw [heq] at he_out
        have hrf := resolvePartner_eq_follow h hp1A hp2A hq1A hq2A h12 h1q1 h1q2 h2q1 h2q2 hq12 (Or.inl rfl) he_out
        simp [heq, hgn_p12, hgn_p1q1, hgn_p1q2, he_out.1, he_out.2.1, he_out.2.2.1, he_out.2.2.2, hrf]
      · have hne1 : e ≠ g.get p1 := fun h' => h1 (by rw [h', h.symm p1 hp1A])
        by_cases h2 : g.get e = p2
        · have heq : e = g.get p2 := by rw [← h2, h.symm e heA]
          rw [heq] at he_out
          have hrf := resolvePartner_eq_follow h hp1A hp2A hq1A hq2A h12 h1q1 h1q2 h2q1 h2q2 hq12 (Or.inr (Or.inl rfl)) he_out
          simp [heq, hgn_p12.symm, hgn_p2q1, hgn_p2q2, he_out.1, he_out.2.1, he_out.2.2.1, he_out.2.2.2, hrf]
        · have hne2 : e ≠ g.get p2 := fun h' => h2 (by rw [h', h.symm p2 hp2A])
          by_cases h3 : g.get e = q1
          · have heq : e = g.get q1 := by rw [← h3, h.symm e heA]
            rw [heq] at he_out
            have hrf := resolvePartner_eq_follow h hp1A hp2A hq1A hq2A h12 h1q1 h1q2 h2q1 h2q2 hq12 (Or.inr (Or.inr (Or.inl rfl))) he_out
            simp [heq, hgn_p1q1.symm, hgn_p2q1.symm, hgn_q1q2, he_out.1, he_out.2.1, he_out.2.2.1, he_out.2.2.2, hrf]
          · have hne3 : e ≠ g.get q1 := fun h' => h3 (by rw [h', h.symm q1 hq1A])
            by_cases h4 : g.get e = q2
            · have heq : e = g.get q2 := by rw [← h4, h.symm e heA]
              rw [heq] at he_out
              have hrf := resolvePartner_eq_follow h hp1A hp2A hq1A hq2A h12 h1q1 h1q2 h2q1 h2q2 hq12 (Or.inr (Or.inr (Or.inr rfl))) he_out
              simp [heq, hgn_p1q2.symm, hgn_p2q2.symm, hgn_q1q2.symm, he_out.1, he_out.2.1, he_out.2.2.1, he_out.2.2.2, hrf]
            · have hne4 : e ≠ g.get q2 := fun h' => h4 (by rw [h', h.symm q2 hq2A])
              simp only [hne1, hne2, hne3, hne4, false_and, ↓reduceIte]
              unfold follow; dsimp only
              have hin : inQuad p1 p2 q1 q2 (g.get e) = false := by simp [inQuad, h1, h2, h3, h4]
              simp [hin]
  }

/-- Symmetric `RelabelSpec`: swap `(u, v)`. -/
def RelabelSpec.swap {g g' : Net} {u v : NodeId} (r : RelabelSpec g g' u v) :
    RelabelSpec g g' v u where
  k := r.k
  len_eq := r.len_eq
  newKind := r.newKind
  newKind_ne_dead := r.newKind_ne_dead
  newKind_ne_root := r.newKind_ne_root
  kind_old := fun i hi => by rw [r.kind_old i hi]; simp [or_comm]
  kind_new := r.kind_new
  intGet := r.intGet
  int_spec := r.int_spec
  boundary := r.boundary
  boundary_inj := r.boundary_inj
  boundary_active := r.boundary_active
  boundary_node := fun j => (r.boundary_node j).symm
  boundary_ne_prin := r.boundary_ne_prin
  boundary_cover := fun x hx hvu hxv hxu => r.boundary_cover x hx hvu.symm hxu hxv
  φ := r.φ
  ψ := r.ψ
  φ_boundary := r.φ_boundary
  φ_other := r.φ_other
  ψ_new := r.ψ_new
  ψ_other := r.ψ_other
  get_ext := r.get_ext

/-- Symmetric `AnnihSpec`: swap `(u, v)` and `(p1, p2) ↔ (q1, q2)`. -/
def AnnihSpec.swap {g g' : Net} {u v : NodeId} (a : AnnihSpec g g' u v) :
    AnnihSpec g g' v u where
  len_eq := a.len_eq
  kind_eq := fun i => by rw [a.kind_eq i]; simp [or_comm]
  p1 := a.q1
  p2 := a.q2
  q1 := a.p1
  q2 := a.p2
  hp1 := a.hq1
  hp2 := a.hq2
  hq1 := a.hp1
  hq2 := a.hp2
  h12 := a.hq12
  h1q1 := a.h1q1.symm
  h1q2 := a.h2q1.symm
  h2q1 := a.h1q2.symm
  h2q2 := a.h2q2.symm
  hq12 := a.h12
  p1_node := a.q1_node
  p2_node := a.q2_node
  q1_node := a.p1_node
  q2_node := a.p2_node
  p1_np := a.q1_np
  p2_np := a.q2_np
  q1_np := a.p1_np
  q2_np := a.p2_np
  active_iff := fun e => by rw [a.active_iff e]; tauto
  get_eq := fun e he => by
    rw [a.get_eq e he]
    have hin : inQuad a.p1 a.p2 a.q1 a.q2 = inQuad a.q1 a.q2 a.p1 a.p2 := by
      funext z; simp [inQuad, Bool.or_comm, Bool.or_left_comm]
    have hτ : pairInv a.p1 a.p2 a.q1 a.q2 = pairInv a.q1 a.q2 a.p1 a.p2 := by
      funext z
      unfold pairInv
      by_cases h1 : z = a.p1
      · subst h1; simp [a.h1q1]
      · by_cases h2 : z = a.q1
        · subst h2; simp [h1]
        · by_cases h3 : z = a.p2
          · subst h3; simp [h1, h2, a.h2q2]
          · by_cases h4 : z = a.q2
            · subst h4; simp [h1, h2, h3]
            · simp [h1, h2, h3, h4]
    rw [hin, hτ]

/-- Every valid `stepPair` admits a `StepSpec`. -/
def stepPair_spec {g g' : Net} (h : g.WellFormed) {u v : NodeId}
    (hact : g.isActivePair u v = true) (hstep : g.stepPair u v = some g') :
    StepSpec g g' u v := by
  unfold isActivePair at hact
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hact
  rcases hact with ⟨⟨⟨hne, huv⟩, hvu⟩, _⟩
  unfold stepPair at hstep
  split at hstep
  · cases hstep
    exact .annih (annihilate2_spec h hne (Or.inr (Or.inl ‹_›)) (Or.inl ‹_›) huv (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩))
  · cases hstep
    exact .annih (annihilate2_spec h (Ne.symm hne) (Or.inr (Or.inl ‹_›)) (Or.inl ‹_›) hvu (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)).swap
  · cases hstep
    exact .annih (annihilate2_spec h hne (Or.inr (Or.inr ‹_›)) (Or.inr (Or.inr ‹_›)) huv (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩))
  · cases hstep
    exact .relabel (stepCommute_spec h hne ‹_› ‹_› (Or.inl rfl) huv)
  · cases hstep
    exact .relabel (stepCommute_spec h (Ne.symm hne) ‹_› ‹_› (Or.inl rfl) hvu).swap
  · cases hstep
    exact .relabel (stepCommute_spec h hne ‹_› ‹_› (Or.inr rfl) huv)
  · cases hstep
    exact .relabel (stepCommute_spec h (Ne.symm hne) ‹_› ‹_› (Or.inr rfl) hvu).swap
  · cases hstep
    exact .relabel (stepEraNode_spec h hne ‹_› (Or.inl ‹_›) huv)
  · cases hstep
    exact .relabel (stepEraNode_spec h (Ne.symm hne) ‹_› (Or.inl ‹_›) hvu).swap
  · cases hstep
    exact .relabel (stepEraNode_spec h hne ‹_› (Or.inr (Or.inl ‹_›)) huv)
  · cases hstep
    exact .relabel (stepEraNode_spec h (Ne.symm hne) ‹_› (Or.inr (Or.inl ‹_›)) hvu).swap
  · cases hstep
    exact .relabel (stepEraNode_spec h hne ‹_› (Or.inr (Or.inr ‹_›)) huv)
  · cases hstep
    exact .relabel (stepEraNode_spec h (Ne.symm hne) ‹_› (Or.inr (Or.inr ‹_›)) hvu).swap
  · cases hstep
    exact .relabel (stepEraEra_spec h hne ‹_› ‹_› huv)
  · cases hstep

/-! ### Section 3: `NetIso` Preservation, Symmetry, and 1-Step Diamond -/

/-- `follow` commutes with any endpoint bijection preserving `σ`, `inI`, and `τ`. -/
theorem follow_map {σ₁ σ₂ : Endpoint → Endpoint} {in₁ in₂ : Endpoint → Bool}
    {τ₁ τ₂ : Endpoint → Endpoint} {f : Endpoint → Endpoint}
    (hσ : ∀ x, σ₂ (f x) = f (σ₁ x))
    (hin : ∀ x, in₂ (f x) = in₁ x)
    (hτ : ∀ x, in₁ x = true → τ₂ (f x) = f (τ₁ x)) :
    ∀ fuel x, follow σ₂ in₂ τ₂ fuel (f x) = f (follow σ₁ in₁ τ₁ fuel x)
  | 0, x => hσ x
  | fuel + 1, x => by
    unfold follow
    dsimp only
    rw [hσ x, hin (σ₁ x)]
    cases h1 : in₁ (σ₁ x)
    · simp
    · simp only [↓reduceIte, hτ (σ₁ x) h1]
      exact follow_map hσ hin hτ fuel (τ₁ (σ₁ x))

/-- `follow` commutes with a partial map `f` on active endpoints (used for `NetIso` and `Annih × Relabel`). -/
theorem follow_map_on {σ₁ σ₂ : Endpoint → Endpoint} {in₁ in₂ : Endpoint → Bool}
    {τ₁ τ₂ : Endpoint → Endpoint} {f : Endpoint → Endpoint} {P : Endpoint → Prop}
    (hP_σ : ∀ x, P x → P (σ₁ x))
    (hP_τ : ∀ x, P x → in₁ x = true → P (τ₁ x))
    (hσ : ∀ x, P x → σ₂ (f x) = f (σ₁ x))
    (hin : ∀ x, P x → in₂ (f x) = in₁ x)
    (hτ : ∀ x, P x → in₁ x = true → τ₂ (f x) = f (τ₁ x)) :
    ∀ fuel x, P x → follow σ₂ in₂ τ₂ fuel (f x) = f (follow σ₁ in₁ τ₁ fuel x)
  | 0, x, hx => hσ x hx
  | fuel + 1, x, hx => by
    unfold follow
    dsimp only
    have hy : P (σ₁ x) := hP_σ x hx
    rw [hσ x hx, hin (σ₁ x) hy]
    cases h1 : in₁ (σ₁ x)
    · simp
    · simp only [↓reduceIte, hτ (σ₁ x) hy h1]
      exact follow_map_on hP_σ hP_τ hσ hin hτ fuel (τ₁ (σ₁ x)) (hP_τ (σ₁ x) hy h1)

/-- Stepping `(u, v)` vs `(v, u)` produces isomorphic nets (with identity node IDs). -/
def stepPair_symm_iso {g g₁ g₂ : Net} (h : g.WellFormed) {u v : NodeId}
    (hact : g.isActivePair u v = true)
    (h1 : g.stepPair u v = some g₁) (h2 : g.stepPair v u = some g₂) :
    NetIso g₁ g₂ := by
  unfold isActivePair at hact
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hact
  rcases hact with ⟨⟨⟨hne, huv⟩, hvu⟩, _⟩
  unfold stepPair at h1 h2
  split at h1
  · simp_all only [Option.some.injEq]; subst h1; subst h2; exact NetIso.refl _
  · simp_all only [Option.some.injEq]; subst h1; subst h2; exact NetIso.refl _
  · simp_all only [Option.some.injEq]; subst h1; subst h2
    let a1 := annihilate2_spec h hne (Or.inr (Or.inr ‹_›)) (Or.inr (Or.inr ‹_›)) huv (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
    let a2 := (annihilate2_spec h hne.symm (Or.inr (Or.inr ‹_›)) (Or.inr (Or.inr ‹_›)) hvu (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)).swap
    change NetIso (annihilate2 g u v _ _ _ _) (annihilate2 g v u _ _ _ _)
    exact NetIso.ofId (by rw [a1.len_eq, a2.len_eq])
      (fun i _ => by rw [a1.kind_eq i, a2.kind_eq i])
      (fun e he => by
        have he2 : (annihilate2 g v u ⟨v, .aux1⟩ ⟨v, .aux2⟩ ⟨u, .aux1⟩ ⟨u, .aux2⟩).Active e := by
          rw [a2.active_iff]; exact (a1.active_iff e).mp he
        rw [a1.get_eq e he, a2.get_eq e he2]; rfl)
  · simp_all only [Option.some.injEq]; subst h1; subst h2; exact NetIso.refl _
  · simp_all only [Option.some.injEq]; subst h1; subst h2; exact NetIso.refl _
  · simp_all only [Option.some.injEq]; subst h1; subst h2; exact NetIso.refl _
  · simp_all only [Option.some.injEq]; subst h1; subst h2; exact NetIso.refl _
  · simp_all only [Option.some.injEq]; subst h1; subst h2; exact NetIso.refl _
  · simp_all only [Option.some.injEq]; subst h1; subst h2; exact NetIso.refl _
  · simp_all only [Option.some.injEq]; subst h1; subst h2; exact NetIso.refl _
  · simp_all only [Option.some.injEq]; subst h1; subst h2; exact NetIso.refl _
  · simp_all only [Option.some.injEq]; subst h1; subst h2; exact NetIso.refl _
  · simp_all only [Option.some.injEq]; subst h1; subst h2; exact NetIso.refl _
  · simp_all only [Option.some.injEq]; subst h1; subst h2
    let r1 := stepEraEra_spec h hne ‹_› ‹_› huv
    let r2 := (stepEraEra_spec h hne.symm ‹_› ‹_› hvu).swap
    have hlen1 : (stepEraEra g u v).nodes.length = g.nodes.length := by simp [stepEraEra]
    have hlen2 : (stepEraEra g v u).nodes.length = g.nodes.length := by simp [stepEraEra]
    exact NetIso.ofId (by rw [hlen1, hlen2])
      (fun i hi => by rw [hlen1] at hi; rw [r1.kind_old i hi, r2.kind_old i hi])
      (fun e he => by
        have hlt : e.node < g.nodes.length := hlen1 ▸ he.1
        have he2 : (stepEraEra g v u).Active e := by
          refine ⟨hlen2.symm ▸ hlt, ?_⟩
          rw [r2.kind_old e.node hlt, ← r1.kind_old e.node hlt]; exact he.2
        have h1' := r1.get_ext e he (Or.inl hlt)
        have h2' := r2.get_ext e he2 (Or.inl hlt)
        change _ = g.get e at h1' h2'
        rw [h1', h2'])
  · cases h1

/-- Build a `NetIso g₁ g₂` from `get_fwd` alone when `g₁.WellFormed`. -/
def NetIso.mkOfFwd {g₁ g₂ : Net} (h₁ : g₁.WellFormed)
    (fwd bwd : NodeId → NodeId)
    (root_fwd : fwd 0 = 0) (root_bwd : bwd 0 = 0)
    (fwd_lt : ∀ i, i < g₁.nodes.length → g₁.kindOf i ≠ .dead → fwd i < g₂.nodes.length)
    (bwd_lt : ∀ j, j < g₂.nodes.length → g₂.kindOf j ≠ .dead → bwd j < g₁.nodes.length)
    (bwd_fwd : ∀ i, i < g₁.nodes.length → g₁.kindOf i ≠ .dead → bwd (fwd i) = i)
    (fwd_bwd : ∀ j, j < g₂.nodes.length → g₂.kindOf j ≠ .dead → fwd (bwd j) = j)
    (kind_fwd : ∀ i, i < g₁.nodes.length → g₁.kindOf i ≠ .dead → g₂.kindOf (fwd i) = g₁.kindOf i)
    (kind_bwd : ∀ j, j < g₂.nodes.length → g₂.kindOf j ≠ .dead → g₁.kindOf (bwd j) = g₂.kindOf j)
    (get_fwd : ∀ e : Endpoint, g₁.Active e →
      g₂.get ⟨fwd e.node, e.port⟩ = ⟨fwd (g₁.get e).node, (g₁.get e).port⟩) :
    NetIso g₁ g₂ where
  fwd := fwd; bwd := bwd
  root_fwd := root_fwd; root_bwd := root_bwd
  fwd_lt := fwd_lt; bwd_lt := bwd_lt
  bwd_fwd := bwd_fwd; fwd_bwd := fwd_bwd
  kind_fwd := kind_fwd; kind_bwd := kind_bwd
  get_fwd := get_fwd
  get_bwd := fun e he => by
    have hke : g₂.kindOf e.node ≠ .dead := NetIso.active_ne_dead he
    have he1 : g₁.Active ⟨bwd e.node, e.port⟩ :=
      ⟨bwd_lt e.node he.1 hke, by rw [kind_bwd e.node he.1 hke]; exact he.2⟩
    have ht1 := h₁.target_active _ he1
    have hgf := get_fwd ⟨bwd e.node, e.port⟩ he1
    dsimp only at hgf
    rw [fwd_bwd e.node he.1 hke] at hgf
    rw [hgf]; dsimp only
    rw [bwd_fwd _ ht1.1 (NetIso.active_ne_dead ht1)]

/-- Helper: build `NetIso g₁' g₂'` from two matching `RelabelSpec`s over `iso : NetIso g₁ g₂`. -/
def relabel_iso {g₁ g₂ g₁' g₂' : Net} {u₁ v₁ u₂ v₂ : NodeId}
    (h₁ : g₁.WellFormed) (h₁' : g₁'.WellFormed) (_h₂ : g₂.WellFormed) (iso : NetIso g₁ g₂)
    (hu : u₂ = iso.fwd u₁) (hv : v₂ = iso.fwd v₁)
    (hu_lt : u₁ < g₁.nodes.length) (hku : g₁.kindOf u₁ ≠ .dead)
    (hv_lt : v₁ < g₁.nodes.length) (hkv : g₁.kindOf v₁ ≠ .dead)
    (r₁ : RelabelSpec g₁ g₁' u₁ v₁) (r₂ : RelabelSpec g₂ g₂' u₂ v₂)
    (hk : r₁.k = r₂.k)
    (hnk : ∀ j : Fin r₁.k, r₂.newKind ⟨j.val, hk ▸ j.isLt⟩ = r₁.newKind j)
    (hint : ∀ (j : Fin r₁.k) (p : Port),
      (r₂.intGet ⟨j.val, hk ▸ j.isLt⟩ p).map (fun q => (q.1.val, q.2)) =
        (r₁.intGet j p).map (fun q => (q.1.val, q.2)))
    (hbnd : ∀ j : Fin r₁.k, r₂.boundary ⟨j.val, hk ▸ j.isLt⟩ = iso.mapEp (r₁.boundary j)) :
    NetIso g₁' g₂' := by
  let fwd' : NodeId → NodeId := fun i =>
    if i < g₁.nodes.length then iso.fwd i else g₂.nodes.length + (i - g₁.nodes.length)
  let bwd' : NodeId → NodeId := fun j =>
    if j < g₂.nodes.length then iso.bwd j else g₁.nodes.length + (j - g₂.nodes.length)
  have hu2_lt : u₂ < g₂.nodes.length := hu ▸ iso.fwd_lt u₁ hu_lt hku
  have hv2_lt : v₂ < g₂.nodes.length := hv ▸ iso.fwd_lt v₁ hv_lt hkv
  have hku2 : g₂.kindOf u₂ ≠ .dead := by rw [hu, iso.kind_fwd u₁ hu_lt hku]; exact hku
  have hkv2 : g₂.kindOf v₂ ≠ .dead := by rw [hv, iso.kind_fwd v₁ hv_lt hkv]; exact hkv
  have hu1_bwd : iso.bwd u₂ = u₁ := by rw [hu, iso.bwd_fwd u₁ hu_lt hku]
  have hv1_bwd : iso.bwd v₂ = v₁ := by rw [hv, iso.bwd_fwd v₁ hv_lt hkv]
  have hfwd_old : ∀ i, i < g₁.nodes.length → fwd' i = iso.fwd i := fun i hi => by simp [fwd', hi]
  have hfwd_new : ∀ d, fwd' (g₁.nodes.length + d) = g₂.nodes.length + d := fun d => by
    simp [fwd', Nat.not_lt.mpr (Nat.le_add_right _ _)]
  have hbwd_old : ∀ j, j < g₂.nodes.length → bwd' j = iso.bwd j := fun j hj => by simp [bwd', hj]
  have hbwd_new : ∀ d, bwd' (g₂.nodes.length + d) = g₁.nodes.length + d := fun d => by
    simp [bwd', Nat.not_lt.mpr (Nat.le_add_right _ _)]
  have hfwd_lt : ∀ i, i < g₁'.nodes.length → g₁'.kindOf i ≠ .dead → fwd' i < g₂'.nodes.length := by
    intro i hi hki
    rw [r₁.len_eq] at hi; rw [r₂.len_eq]
    by_cases hlt : i < g₁.nodes.length
    · rw [hfwd_old i hlt]
      rw [r₁.kind_old i hlt] at hki
      have hne : ¬ (i = u₁ ∨ i = v₁) := fun h' => hki (by simp [h'])
      simp only [hne, ↓reduceIte] at hki
      exact Nat.lt_of_lt_of_le (iso.fwd_lt i hlt hki) (Nat.le_add_right _ _)
    · have hge : g₁.nodes.length ≤ i := Nat.le_of_not_lt hlt
      have hd : i - g₁.nodes.length < r₁.k := Nat.sub_lt_left_of_lt_add hge hi
      have heq : i = g₁.nodes.length + (i - g₁.nodes.length) := (Nat.add_sub_of_le hge).symm
      rw [heq, hfwd_new]; rw [hk] at hd; exact Nat.add_lt_add_left hd _
  have hbwd_lt : ∀ j, j < g₂'.nodes.length → g₂'.kindOf j ≠ .dead → bwd' j < g₁'.nodes.length := by
    intro j hj hkj
    rw [r₂.len_eq] at hj; rw [r₁.len_eq]
    by_cases hlt : j < g₂.nodes.length
    · rw [hbwd_old j hlt]
      rw [r₂.kind_old j hlt] at hkj
      have hne : ¬ (j = u₂ ∨ j = v₂) := fun h' => hkj (by simp [h'])
      simp only [hne, ↓reduceIte] at hkj
      exact Nat.lt_of_lt_of_le (iso.bwd_lt j hlt hkj) (Nat.le_add_right _ _)
    · have hge : g₂.nodes.length ≤ j := Nat.le_of_not_lt hlt
      have hd : j - g₂.nodes.length < r₂.k := Nat.sub_lt_left_of_lt_add hge hj
      have heq : j = g₂.nodes.length + (j - g₂.nodes.length) := (Nat.add_sub_of_le hge).symm
      rw [heq, hbwd_new]; rw [← hk] at hd; exact Nat.add_lt_add_left hd _
  have hkind_fwd : ∀ i, i < g₁'.nodes.length → g₁'.kindOf i ≠ .dead → g₂'.kindOf (fwd' i) = g₁'.kindOf i := by
    intro i hi hki
    rw [r₁.len_eq] at hi
    by_cases hlt : i < g₁.nodes.length
    · rw [hfwd_old i hlt]
      rw [r₁.kind_old i hlt] at hki ⊢
      have hne : ¬ (i = u₁ ∨ i = v₁) := fun h' => hki (by simp [h'])
      simp only [hne, ↓reduceIte] at hki ⊢
      have hlt2 := iso.fwd_lt i hlt hki
      rw [r₂.kind_old _ hlt2]
      have hne2 : ¬ (iso.fwd i = u₂ ∨ iso.fwd i = v₂) := by
        rintro (h' | h')
        · exact hne (Or.inl (iso.fwd_inj hlt hki hu_lt hku (h'.trans hu)))
        · exact hne (Or.inr (iso.fwd_inj hlt hki hv_lt hkv (h'.trans hv)))
      simp only [hne2, ↓reduceIte]
      exact iso.kind_fwd i hlt hki
    · have hge : g₁.nodes.length ≤ i := Nat.le_of_not_lt hlt
      have hd : i - g₁.nodes.length < r₁.k := Nat.sub_lt_left_of_lt_add hge hi
      let j : Fin r₁.k := ⟨i - g₁.nodes.length, hd⟩
      have heq : i = g₁.nodes.length + j.val := (Nat.add_sub_of_le hge).symm
      rw [heq, hfwd_new j.val, r₁.kind_new j, r₂.kind_new ⟨j.val, hk ▸ j.isLt⟩, hnk j]
  have hkind_bwd : ∀ j, j < g₂'.nodes.length → g₂'.kindOf j ≠ .dead → g₁'.kindOf (bwd' j) = g₂'.kindOf j := by
    intro j hj hkj
    rw [r₂.len_eq] at hj
    by_cases hlt : j < g₂.nodes.length
    · rw [hbwd_old j hlt]
      rw [r₂.kind_old j hlt] at hkj ⊢
      have hne : ¬ (j = u₂ ∨ j = v₂) := fun h' => hkj (by simp [h'])
      simp only [hne, ↓reduceIte] at hkj ⊢
      have hlt1 := iso.bwd_lt j hlt hkj
      rw [r₁.kind_old _ hlt1]
      have hne1 : ¬ (iso.bwd j = u₁ ∨ iso.bwd j = v₁) := by
        rintro (h' | h')
        · apply hne; left; rw [hu, ← h', iso.fwd_bwd j hlt hkj]
        · apply hne; right; rw [hv, ← h', iso.fwd_bwd j hlt hkj]
      simp only [hne1, ↓reduceIte]
      exact iso.kind_bwd j hlt hkj
    · have hge : g₂.nodes.length ≤ j := Nat.le_of_not_lt hlt
      have hd : j - g₂.nodes.length < r₂.k := Nat.sub_lt_left_of_lt_add hge hj
      let j₁ : Fin r₁.k := ⟨j - g₂.nodes.length, hk.symm ▸ hd⟩
      have heq : j = g₂.nodes.length + j₁.val := (Nat.add_sub_of_le hge).symm
      rw [heq, hbwd_new j₁.val, r₁.kind_new j₁, r₂.kind_new ⟨j₁.val, hk ▸ j₁.isLt⟩, hnk j₁]
  have hφ_comm : ∀ x, g₁.Active x →
      r₂.φ (iso.mapEp x) = ⟨fwd' (r₁.φ x).node, (r₁.φ x).port⟩ := by
    intro x hx
    by_cases hbx : ∃ j : Fin r₁.k, x = r₁.boundary j
    · rcases hbx with ⟨j, rfl⟩
      rw [r₁.φ_boundary j, ← hbnd j, r₂.φ_boundary ⟨j.val, hk ▸ j.isLt⟩]
      dsimp only; rw [hfwd_new j.val]
    · push Not at hbx
      rw [r₁.φ_other x hbx]
      have hnb2 : ∀ j₂ : Fin r₂.k, iso.mapEp x ≠ r₂.boundary j₂ := by
        intro j₂ heq
        let j₁ : Fin r₁.k := ⟨j₂.val, hk.symm ▸ j₂.isLt⟩
        have hb2 : r₂.boundary j₂ = iso.mapEp (r₁.boundary j₁) := hbnd j₁
        rw [hb2] at heq
        apply hbx j₁
        have hbnA := r₁.boundary_active j₁
        have hnd := iso.fwd_inj hx.1 (NetIso.active_ne_dead hx) hbnA.1 (NetIso.active_ne_dead hbnA)
          (congrArg Endpoint.node heq)
        have hpt := congrArg Endpoint.port heq
        rcases x with ⟨xn, xp⟩
        cases hbj : r₁.boundary j₁ with
        | mk bn bp =>
          simp only [hbj, NetIso.mapEp] at hnd hpt
          subst hnd; subst hpt; rfl
      rw [r₂.φ_other _ hnb2]
      dsimp [NetIso.mapEp]; rw [hfwd_old x.node hx.1]
  exact NetIso.mkOfFwd h₁' fwd' bwd'
    (by rw [hfwd_old 0 h₁.root_pos, iso.root_fwd])
    (by rw [hbwd_old 0 _h₂.root_pos, iso.root_bwd])
    hfwd_lt hbwd_lt
    (fun i hi hki => by
      rw [r₁.len_eq] at hi
      by_cases hlt : i < g₁.nodes.length
      · rw [hfwd_old i hlt]
        rw [r₁.kind_old i hlt] at hki
        have hne : ¬ (i = u₁ ∨ i = v₁) := fun h' => hki (by simp [h'])
        simp only [hne, ↓reduceIte] at hki
        rw [hbwd_old _ (iso.fwd_lt i hlt hki), iso.bwd_fwd i hlt hki]
      · have hge : g₁.nodes.length ≤ i := Nat.le_of_not_lt hlt
        have heq : i = g₁.nodes.length + (i - g₁.nodes.length) := (Nat.add_sub_of_le hge).symm
        rw [heq, hfwd_new, hbwd_new])
    (fun j hj hkj => by
      rw [r₂.len_eq] at hj
      by_cases hlt : j < g₂.nodes.length
      · rw [hbwd_old j hlt]
        rw [r₂.kind_old j hlt] at hkj
        have hne : ¬ (j = u₂ ∨ j = v₂) := fun h' => hkj (by simp [h'])
        simp only [hne, ↓reduceIte] at hkj
        rw [hfwd_old _ (iso.bwd_lt j hlt hkj), iso.fwd_bwd j hlt hkj]
      · have hge : g₂.nodes.length ≤ j := Nat.le_of_not_lt hlt
        have heq : j = g₂.nodes.length + (j - g₂.nodes.length) := (Nat.add_sub_of_le hge).symm
        rw [heq, hbwd_new, hfwd_new])
    hkind_fwd hkind_bwd
    (fun e he => by
      have hke := NetIso.active_ne_dead he
      have he2 : g₂'.Active ⟨fwd' e.node, e.port⟩ :=
        ⟨hfwd_lt e.node he.1 hke, by rw [hkind_fwd e.node he.1 hke]; exact he.2⟩
      by_cases hlt : e.node < g₁.nodes.length
      · -- Old active endpoint outside `{u₁, v₁}`
        have he1A : g₁.Active e := by
          refine ⟨hlt, ?_⟩
          have hp := he.2; rw [r₁.kind_old e.node hlt] at hp
          by_cases huv' : e.node = u₁ ∨ e.node = v₁
          · simp [huv', NodeKind.hasPort] at hp
          · simp [huv'] at hp; exact hp
        have hlt2 : fwd' e.node < g₂.nodes.length := by
          rw [hfwd_old e.node hlt]; exact iso.fwd_lt e.node hlt (NetIso.active_ne_dead he1A)
        rw [r₁.get_ext e he (Or.inl hlt), r₂.get_ext _ he2 (Or.inl hlt2)]
        have hψ1 : r₁.ψ e = e := r₁.ψ_other e (fun j h' => by
          have hnd := congrArg Endpoint.node h'; dsimp at hnd
          exact Nat.not_lt.mpr (Nat.le_add_right _ _) (hnd ▸ hlt))
        have hψ2 : r₂.ψ ⟨fwd' e.node, e.port⟩ = ⟨iso.fwd e.node, e.port⟩ := by
          rw [hfwd_old e.node hlt]
          exact r₂.ψ_other _ (fun j h' => by
            have hnd := congrArg Endpoint.node h'; dsimp at hnd
            exact Nat.not_lt.mpr (Nat.le_add_right _ _)
              (hnd ▸ iso.fwd_lt e.node hlt (NetIso.active_ne_dead he1A)))
        rw [hψ1, hψ2, iso.get_fwd e he1A]
        exact hφ_comm (g₁.get e) (h₁.target_active e he1A)
      · -- New node `g₁.nodes.length + j`
        have hge : g₁.nodes.length ≤ e.node := Nat.le_of_not_lt hlt
        have hd : e.node - g₁.nodes.length < r₁.k :=
          Nat.sub_lt_left_of_lt_add hge (by rw [← r₁.len_eq]; exact he.1)
        let j : Fin r₁.k := ⟨e.node - g₁.nodes.length, hd⟩
        have he_eq : e.node = g₁.nodes.length + j.val := (Nat.add_sub_of_le hge).symm
        cases hp : e.port with
        | prin =>
          have he_ep : e = ⟨g₁.nodes.length + j.val, .prin⟩ := by
            cases e; dsimp only at he_eq hp; rw [he_eq, hp]
          rw [hp] at he2
          rw [r₁.get_ext e he (Or.inr hp), r₂.get_ext _ he2 (Or.inr rfl)]
          rw [he_ep]; dsimp only
          rw [hfwd_new j.val, r₁.ψ_new j, r₂.ψ_new ⟨j.val, hk ▸ j.isLt⟩, hbnd j]
          dsimp only [NetIso.mapEp]
          rw [iso.get_fwd _ (r₁.boundary_active j)]
          exact hφ_comm _ (h₁.target_active _ (r₁.boundary_active j))
        | aux1 | aux2 =>
          have hnp : e.port ≠ .prin := by rw [hp]; decide
          have hport1 : (r₁.newKind j).hasPort e.port = true := by
            have := he.2; rw [he_eq, r₁.kind_new j] at this; exact this
          have hport2 : (r₂.newKind ⟨j.val, hk ▸ j.isLt⟩).hasPort e.port = true := by
            rw [hnk j]; exact hport1
          rcases r₁.int_spec j e.port hnp hport1 with ⟨j₁', p₁', hi1, _, _, hget1⟩
          rcases r₂.int_spec ⟨j.val, hk ▸ j.isLt⟩ e.port hnp hport2 with ⟨j₂', p₂', hi2, _, _, hget2⟩
          have hmap := hint j e.port
          rw [hi1, hi2] at hmap
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
          rcases hmap with ⟨hj_eq, hp_eq⟩
          rw [hp] at hget1 hget2
          have he_mk : e = ⟨g₁.nodes.length + j.val, e.port⟩ := by
            cases e; dsimp only at he_eq; rw [he_eq]
          rw [he_mk, hp]; dsimp only
          rw [hfwd_new j.val, hget1, hget2]; dsimp only
          rw [hfwd_new j₁'.val, hj_eq, hp_eq])

/-- Helper: build `NetIso g₁' g₂'` from two matching `AnnihSpec`s over `iso : NetIso g₁ g₂`. -/
def annih_iso {g₁ g₂ g₁' g₂' : Net} {u₁ v₁ u₂ v₂ : NodeId}
    (h₁ : g₁.WellFormed) (h₁' : g₁'.WellFormed) (iso : NetIso g₁ g₂)
    (hu : u₂ = iso.fwd u₁) (hv : v₂ = iso.fwd v₁)
    (hu_lt : u₁ < g₁.nodes.length) (hku : g₁.kindOf u₁ ≠ .dead)
    (hv_lt : v₁ < g₁.nodes.length) (hkv : g₁.kindOf v₁ ≠ .dead)
    (a₁ : AnnihSpec g₁ g₁' u₁ v₁) (a₂ : AnnihSpec g₂ g₂' u₂ v₂)
    (hp1 : a₂.p1 = iso.mapEp a₁.p1) (hp2 : a₂.p2 = iso.mapEp a₁.p2)
    (hq1 : a₂.q1 = iso.mapEp a₁.q1) (hq2 : a₂.q2 = iso.mapEp a₁.q2) :
    NetIso g₁' g₂' := by
  have hne_fwd : ∀ i, i < g₁.nodes.length → g₁.kindOf i ≠ .dead →
      (i ≠ u₁ ∧ i ≠ v₁) → (iso.fwd i ≠ u₂ ∧ iso.fwd i ≠ v₂) := by
    intro i hi hki ⟨hiu, hiv⟩
    exact ⟨fun h' => hiu (iso.fwd_inj hi hki hu_lt hku (h'.trans hu)),
           fun h' => hiv (iso.fwd_inj hi hki hv_lt hkv (h'.trans hv))⟩
  have hne_bwd : ∀ j, j < g₂.nodes.length → g₂.kindOf j ≠ .dead →
      (j ≠ u₂ ∧ j ≠ v₂) → (iso.bwd j ≠ u₁ ∧ iso.bwd j ≠ v₁) := by
    intro j hj hkj ⟨hju, hjv⟩
    exact ⟨fun h' => hju (by rw [hu, ← h', iso.fwd_bwd j hj hkj]),
           fun h' => hjv (by rw [hv, ← h', iso.fwd_bwd j hj hkj])⟩
  exact NetIso.mkOfFwd h₁' iso.fwd iso.bwd iso.root_fwd iso.root_bwd
    (fun i hi hki => by
      rw [a₁.len_eq] at hi; rw [a₂.len_eq]
      rw [a₁.kind_eq i] at hki
      have hne : ¬ (i = u₁ ∨ i = v₁) := fun h' => hki (by simp [h'])
      simp only [hne, ↓reduceIte] at hki
      exact iso.fwd_lt i hi hki)
    (fun j hj hkj => by
      rw [a₂.len_eq] at hj; rw [a₁.len_eq]
      rw [a₂.kind_eq j] at hkj
      have hne : ¬ (j = u₂ ∨ j = v₂) := fun h' => hkj (by simp [h'])
      simp only [hne, ↓reduceIte] at hkj
      exact iso.bwd_lt j hj hkj)
    (fun i hi hki => by
      rw [a₁.len_eq] at hi; rw [a₁.kind_eq i] at hki
      have hne : ¬ (i = u₁ ∨ i = v₁) := fun h' => hki (by simp [h'])
      simp only [hne, ↓reduceIte] at hki
      exact iso.bwd_fwd i hi hki)
    (fun j hj hkj => by
      rw [a₂.len_eq] at hj; rw [a₂.kind_eq j] at hkj
      have hne : ¬ (j = u₂ ∨ j = v₂) := fun h' => hkj (by simp [h'])
      simp only [hne, ↓reduceIte] at hkj
      exact iso.fwd_bwd j hj hkj)
    (fun i hi hki => by
      rw [a₁.len_eq] at hi; rw [a₁.kind_eq i] at hki ⊢
      have hne : ¬ (i = u₁ ∨ i = v₁) := fun h' => hki (by simp [h'])
      simp only [hne, ↓reduceIte] at hki ⊢
      push Not at hne
      have hne2 := hne_fwd i hi hki hne
      rw [a₂.kind_eq]; simp only [hne2.1, hne2.2, or_self, ↓reduceIte]
      exact iso.kind_fwd i hi hki)
    (fun j hj hkj => by
      rw [a₂.len_eq] at hj; rw [a₂.kind_eq j] at hkj ⊢
      have hne : ¬ (j = u₂ ∨ j = v₂) := fun h' => hkj (by simp [h'])
      simp only [hne, ↓reduceIte] at hkj ⊢
      push Not at hne
      have hne1 := hne_bwd j hj hkj hne
      rw [a₁.kind_eq]; simp only [hne1.1, hne1.2, or_self, ↓reduceIte]
      exact iso.kind_bwd j hj hkj)
    (fun e he => by
      rcases (a₁.active_iff e).mp he with ⟨heu, hev, heA⟩
      have hne2 := hne_fwd e.node heA.1 (NetIso.active_ne_dead heA) ⟨heu, hev⟩
      have he2 : g₂'.Active (iso.mapEp e) := (a₂.active_iff _).mpr ⟨hne2.1, hne2.2, iso.active_fwd heA⟩
      rw [a₁.get_eq e he]
      change g₂'.get (iso.mapEp e) = iso.mapEp _
      rw [a₂.get_eq (iso.mapEp e) he2]
      have hin_eq : ∀ x, g₁.Active x →
          inQuad a₂.p1 a₂.p2 a₂.q1 a₂.q2 (iso.mapEp x) = inQuad a₁.p1 a₁.p2 a₁.q1 a₁.q2 x := by
        intro x hx
        have heq_iff : ∀ y, g₁.Active y → (iso.mapEp x == iso.mapEp y) = (x == y) := by
          intro y hy
          cases hxy : (x == y)
          · simp only [beq_eq_false_iff_ne] at hxy ⊢
            intro hm; apply hxy
            have hnd := iso.fwd_inj hx.1 (NetIso.active_ne_dead hx) hy.1 (NetIso.active_ne_dead hy)
              (congrArg Endpoint.node hm)
            have hpt := congrArg Endpoint.port hm
            cases x; cases y; simp only [NetIso.mapEp] at hnd hpt; subst hnd; subst hpt; rfl
          · simp only [beq_iff_eq] at hxy ⊢; rw [hxy]
        simp only [inQuad, hp1, hp2, hq1, hq2,
          heq_iff _ a₁.hp1, heq_iff _ a₁.hp2, heq_iff _ a₁.hq1, heq_iff _ a₁.hq2]
      have hτ_eq : ∀ x, g₁.Active x → inQuad a₁.p1 a₁.p2 a₁.q1 a₁.q2 x = true →
          pairInv a₂.p1 a₂.p2 a₂.q1 a₂.q2 (iso.mapEp x) = iso.mapEp (pairInv a₁.p1 a₁.p2 a₁.q1 a₁.q2 x) := by
        intro x _ hin
        simp only [inQuad, Bool.or_eq_true, beq_iff_eq] at hin
        rcases hin with ((rfl | rfl) | rfl) | rfl
        · rw [← hp1]; simp [pairInv, hq1]
        · rw [← hp2]; simp [pairInv, a₁.h12.symm, a₁.h2q1, a₂.h12.symm, a₂.h2q1, hq2]
        · rw [← hq1]; simp [pairInv, a₁.h1q1.symm, a₂.h1q1.symm, hp1]
        · rw [← hq2]; simp [pairInv, a₁.h1q2.symm, a₁.hq12.symm, a₁.h2q2.symm,
                a₂.h1q2.symm, a₂.hq12.symm, a₂.h2q2.symm, hp2]
      have hP_τ : ∀ x, g₁.Active x → inQuad a₁.p1 a₁.p2 a₁.q1 a₁.q2 x = true →
          g₁.Active (pairInv a₁.p1 a₁.p2 a₁.q1 a₁.q2 x) := by
        intro x _ hin
        simp only [inQuad, Bool.or_eq_true, beq_iff_eq] at hin
        rcases hin with ((rfl | rfl) | rfl) | rfl
        · simp [pairInv, a₁.hq1]
        · simp [pairInv, a₁.h12.symm, a₁.h2q1, a₁.hq2]
        · simp [pairInv, a₁.h1q1.symm, a₁.hp1]
        · simp [pairInv, a₁.h1q2.symm, a₁.hq12.symm, a₁.h2q2.symm, a₁.hp2]
      exact follow_map_on (fun x hx => h₁.target_active x hx) hP_τ
        (fun x hx => iso.get_fwd x hx) hin_eq hτ_eq 2 e heA)

/-- Isomorphic nets take isomorphic steps under `stepPair`. -/
theorem stepPair_iso {g₁ g₂ g₁' : Net} (h₁ : g₁.WellFormed) (h₂ : g₂.WellFormed)
    (iso : NetIso g₁ g₂) {u v : NodeId}
    (hact : g₁.isActivePair u v = true) (hstep : g₁.stepPair u v = some g₁') :
    ∃ g₂', g₂.stepPair (iso.fwd u) (iso.fwd v) = some g₂' ∧ Nonempty (NetIso g₁' g₂') := by
  have hact2 := iso.isActivePair_fwd h₁ hact
  have h1'WF := stepPair_wellFormed h₁ hact hstep
  unfold isActivePair at hact
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hact
  rcases hact with ⟨⟨⟨hne, huv⟩, hvu⟩, _⟩
  unfold isActivePair at hact2
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hact2
  rcases hact2 with ⟨⟨⟨hne2, huv2⟩, hvu2⟩, _⟩
  have hku_ne : g₁.kindOf u ≠ .dead := by
    intro hk; unfold stepPair at hstep; rw [hk] at hstep; cases g₁.kindOf v <;> simp at hstep
  have hkv_ne : g₁.kindOf v ≠ .dead := by
    intro hk; unfold stepPair at hstep; rw [hk] at hstep; cases g₁.kindOf u <;> simp at hstep
  have hu_lt := h₁.active_of_kindOf_ne_dead hku_ne
  have hv_lt := h₁.active_of_kindOf_ne_dead hkv_ne
  have hkfu := iso.kind_fwd u hu_lt hku_ne
  have hkfv := iso.kind_fwd v hv_lt hkv_ne
  unfold stepPair at hstep ⊢
  rw [hkfu, hkfv]
  split at hstep
  · cases hstep
    exact ⟨_, rfl, ⟨annih_iso h₁ h1'WF iso rfl rfl hu_lt hku_ne hv_lt hkv_ne
      (annihilate2_spec h₁ hne (Or.inr (Or.inl ‹_›)) (Or.inl ‹_›) huv (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩))
      (annihilate2_spec h₂ hne2 (Or.inr (Or.inl (hkfu.trans ‹_›))) (Or.inl (hkfv.trans ‹_›)) huv2 (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩))
      rfl rfl rfl rfl⟩⟩
  · cases hstep
    exact ⟨_, rfl, ⟨annih_iso h₁ h1'WF iso rfl rfl hu_lt hku_ne hv_lt hkv_ne
      (annihilate2_spec h₁ hne.symm (Or.inr (Or.inl ‹_›)) (Or.inl ‹_›) hvu (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)).swap
      (annihilate2_spec h₂ hne2.symm (Or.inr (Or.inl (hkfv.trans ‹_›))) (Or.inl (hkfu.trans ‹_›)) hvu2 (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)).swap
      rfl rfl rfl rfl⟩⟩
  · cases hstep
    exact ⟨_, rfl, ⟨annih_iso h₁ h1'WF iso rfl rfl hu_lt hku_ne hv_lt hkv_ne
      (annihilate2_spec h₁ hne (Or.inr (Or.inr ‹_›)) (Or.inr (Or.inr ‹_›)) huv (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩))
      (annihilate2_spec h₂ hne2 (Or.inr (Or.inr (hkfu.trans ‹_›))) (Or.inr (Or.inr (hkfv.trans ‹_›))) huv2 (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩))
      rfl rfl rfl rfl⟩⟩
  · cases hstep
    exact ⟨_, rfl, ⟨relabel_iso h₁ h1'WF h₂ iso rfl rfl hu_lt hku_ne hv_lt hkv_ne
      (stepCommute_spec h₁ hne ‹_› ‹_› (Or.inl rfl) huv)
      (stepCommute_spec h₂ hne2 (hkfu.trans ‹_›) (hkfv.trans ‹_›) (Or.inl rfl) huv2)
      rfl (fun _ => rfl) (fun _ _ => rfl) (fun j => by fin_cases j <;> rfl)⟩⟩
  · cases hstep
    exact ⟨_, rfl, ⟨relabel_iso h₁ h1'WF h₂ iso rfl rfl hu_lt hku_ne hv_lt hkv_ne
      (stepCommute_spec h₁ hne.symm ‹_› ‹_› (Or.inl rfl) hvu).swap
      (stepCommute_spec h₂ hne2.symm (hkfv.trans ‹_›) (hkfu.trans ‹_›) (Or.inl rfl) hvu2).swap
      rfl (fun _ => rfl) (fun _ _ => rfl) (fun j => by fin_cases j <;> rfl)⟩⟩
  · cases hstep
    exact ⟨_, rfl, ⟨relabel_iso h₁ h1'WF h₂ iso rfl rfl hu_lt hku_ne hv_lt hkv_ne
      (stepCommute_spec h₁ hne ‹_› ‹_› (Or.inr rfl) huv)
      (stepCommute_spec h₂ hne2 (hkfu.trans ‹_›) (hkfv.trans ‹_›) (Or.inr rfl) huv2)
      rfl (fun _ => rfl) (fun _ _ => rfl) (fun j => by fin_cases j <;> rfl)⟩⟩
  · cases hstep
    exact ⟨_, rfl, ⟨relabel_iso h₁ h1'WF h₂ iso rfl rfl hu_lt hku_ne hv_lt hkv_ne
      (stepCommute_spec h₁ hne.symm ‹_› ‹_› (Or.inr rfl) hvu).swap
      (stepCommute_spec h₂ hne2.symm (hkfv.trans ‹_›) (hkfu.trans ‹_›) (Or.inr rfl) hvu2).swap
      rfl (fun _ => rfl) (fun _ _ => rfl) (fun j => by fin_cases j <;> rfl)⟩⟩
  · cases hstep
    exact ⟨_, rfl, ⟨relabel_iso h₁ h1'WF h₂ iso rfl rfl hu_lt hku_ne hv_lt hkv_ne
      (stepEraNode_spec h₁ hne ‹_› (Or.inl ‹_›) huv)
      (stepEraNode_spec h₂ hne2 (hkfu.trans ‹_›) (Or.inl (hkfv.trans ‹_›)) huv2)
      rfl (fun _ => rfl) (fun _ _ => rfl) (fun j => by fin_cases j <;> rfl)⟩⟩
  · cases hstep
    exact ⟨_, rfl, ⟨relabel_iso h₁ h1'WF h₂ iso rfl rfl hu_lt hku_ne hv_lt hkv_ne
      (stepEraNode_spec h₁ hne.symm ‹_› (Or.inl ‹_›) hvu).swap
      (stepEraNode_spec h₂ hne2.symm (hkfv.trans ‹_›) (Or.inl (hkfu.trans ‹_›)) hvu2).swap
      rfl (fun _ => rfl) (fun _ _ => rfl) (fun j => by fin_cases j <;> rfl)⟩⟩
  · cases hstep
    exact ⟨_, rfl, ⟨relabel_iso h₁ h1'WF h₂ iso rfl rfl hu_lt hku_ne hv_lt hkv_ne
      (stepEraNode_spec h₁ hne ‹_› (Or.inr (Or.inl ‹_›)) huv)
      (stepEraNode_spec h₂ hne2 (hkfu.trans ‹_›) (Or.inr (Or.inl (hkfv.trans ‹_›))) huv2)
      rfl (fun _ => rfl) (fun _ _ => rfl) (fun j => by fin_cases j <;> rfl)⟩⟩
  · cases hstep
    exact ⟨_, rfl, ⟨relabel_iso h₁ h1'WF h₂ iso rfl rfl hu_lt hku_ne hv_lt hkv_ne
      (stepEraNode_spec h₁ hne.symm ‹_› (Or.inr (Or.inl ‹_›)) hvu).swap
      (stepEraNode_spec h₂ hne2.symm (hkfv.trans ‹_›) (Or.inr (Or.inl (hkfu.trans ‹_›))) hvu2).swap
      rfl (fun _ => rfl) (fun _ _ => rfl) (fun j => by fin_cases j <;> rfl)⟩⟩
  · cases hstep
    exact ⟨_, rfl, ⟨relabel_iso h₁ h1'WF h₂ iso rfl rfl hu_lt hku_ne hv_lt hkv_ne
      (stepEraNode_spec h₁ hne ‹_› (Or.inr (Or.inr ‹_›)) huv)
      (stepEraNode_spec h₂ hne2 (hkfu.trans ‹_›) (Or.inr (Or.inr (hkfv.trans ‹_›))) huv2)
      rfl (fun _ => rfl) (fun _ _ => rfl) (fun j => by fin_cases j <;> rfl)⟩⟩
  · cases hstep
    exact ⟨_, rfl, ⟨relabel_iso h₁ h1'WF h₂ iso rfl rfl hu_lt hku_ne hv_lt hkv_ne
      (stepEraNode_spec h₁ hne.symm ‹_› (Or.inr (Or.inr ‹_›)) hvu).swap
      (stepEraNode_spec h₂ hne2.symm (hkfv.trans ‹_›) (Or.inr (Or.inr (hkfu.trans ‹_›))) hvu2).swap
      rfl (fun _ => rfl) (fun _ _ => rfl) (fun j => by fin_cases j <;> rfl)⟩⟩
  · cases hstep
    exact ⟨_, rfl, ⟨relabel_iso h₁ h1'WF h₂ iso rfl rfl hu_lt hku_ne hv_lt hkv_ne
      (stepEraEra_spec h₁ hne ‹_› ‹_› huv)
      (stepEraEra_spec h₂ hne2 (hkfu.trans ‹_›) (hkfv.trans ‹_›) huv2)
      rfl (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)⟩⟩
  · cases hstep

/-! ### Section 4: 1-Step Diamond Property (`stepPair_commute`) -/

/-- Two non-identical active pairs in a well-formed net are vertex-disjoint. -/
theorem activePairs_disjoint {g : Net} (h : g.WellFormed) {u₁ v₁ u₂ v₂ : NodeId}
    (h1 : g.isActivePair u₁ v₁ = true) (h2 : g.isActivePair u₂ v₂ = true)
    (hne : ¬ ((u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂))) :
    u₁ ≠ u₂ ∧ u₁ ≠ v₂ ∧ v₁ ≠ u₂ ∧ v₁ ≠ v₂ := by
  unfold isActivePair at h1 h2
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h1 h2
  rcases h1 with ⟨⟨⟨_, huv1⟩, hvu1⟩, _⟩
  rcases h2 with ⟨⟨⟨_, huv2⟩, hvu2⟩, _⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq; subst heq
    have hv : v₁ = v₂ := congrArg Endpoint.node (huv1.symm.trans huv2)
    exact hne (Or.inl ⟨rfl, hv⟩)
  · intro heq; subst heq
    have hv : v₁ = u₂ := congrArg Endpoint.node (huv1.symm.trans hvu2)
    exact hne (Or.inr ⟨rfl, hv⟩)
  · intro heq; subst heq
    have hu : u₁ = v₂ := congrArg Endpoint.node (hvu1.symm.trans huv2)
    exact hne (Or.inr ⟨hu, rfl⟩)
  · intro heq; subst heq
    have hu : u₁ = u₂ := congrArg Endpoint.node (hvu1.symm.trans hvu2)
    exact hne (Or.inl ⟨hu, rfl⟩)

/-- A disjoint active pair `(u₂, v₂)` remains active after stepping `(u₁, v₁)`. -/
theorem isActivePair_step_other {g g₁ : Net} (h : g.WellFormed) {u₁ v₁ u₂ v₂ : NodeId}
    (h1 : g.isActivePair u₁ v₁ = true) (h2 : g.isActivePair u₂ v₂ = true)
    (hdisj : u₁ ≠ u₂ ∧ u₁ ≠ v₂ ∧ v₁ ≠ u₂ ∧ v₁ ≠ v₂)
    (hstep : g.stepPair u₁ v₁ = some g₁) :
    g₁.isActivePair u₂ v₂ = true ∧ g₁.kindOf u₂ = g.kindOf u₂ ∧ g₁.kindOf v₂ = g.kindOf v₂ := by
  have sp := stepPair_spec h h1 hstep
  unfold isActivePair at h2 ⊢
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h2 ⊢
  rcases h2 with ⟨⟨⟨hne2, huv2⟩, hvu2⟩, hsome2⟩
  have hku2_ne : g.kindOf u₂ ≠ .dead := by
    intro hk; unfold stepPair at hsome2; rw [hk] at hsome2; cases g.kindOf v₂ <;> simp at hsome2
  have hkv2_ne : g.kindOf v₂ ≠ .dead := by
    intro hk; unfold stepPair at hsome2; rw [hk] at hsome2; cases g.kindOf u₂ <;> simp at hsome2
  have hu2_lt := h.active_of_kindOf_ne_dead hku2_ne
  have hv2_lt := h.active_of_kindOf_ne_dead hkv2_ne
  have hu2A : g.Active ⟨u₂, .prin⟩ :=
    ⟨hu2_lt, by cases hk : g.kindOf u₂ <;> simp [hk, NodeKind.hasPort] at hku2_ne ⊢⟩
  have hv2A : g.Active ⟨v₂, .prin⟩ :=
    ⟨hv2_lt, by cases hk : g.kindOf v₂ <;> simp [hk, NodeKind.hasPort] at hkv2_ne ⊢⟩
  have hku2' : g₁.kindOf u₂ = g.kindOf u₂ := sp.kindOf_other hu2_lt hdisj.1.symm hdisj.2.2.1.symm
  have hkv2' : g₁.kindOf v₂ = g.kindOf v₂ := sp.kindOf_other hv2_lt hdisj.2.1.symm hdisj.2.2.2.symm
  have huv2' : g₁.get ⟨u₂, .prin⟩ = ⟨v₂, .prin⟩ := by
    rw [sp.get_untouched hu2A hdisj.1.symm hdisj.2.2.1.symm
      (by rw [huv2]; exact hdisj.2.1.symm) (by rw [huv2]; exact hdisj.2.2.2.symm), huv2]
  have hvu2' : g₁.get ⟨v₂, .prin⟩ = ⟨u₂, .prin⟩ := by
    rw [sp.get_untouched hv2A hdisj.2.1.symm hdisj.2.2.2.symm
      (by rw [hvu2]; exact hdisj.1.symm) (by rw [hvu2]; exact hdisj.2.2.1.symm), hvu2]
  refine ⟨⟨⟨⟨hne2, huv2'⟩, hvu2'⟩, ?_⟩, hku2', hkv2'⟩
  unfold stepPair at hsome2 ⊢
  rw [hku2', hkv2']
  cases hk1 : g.kindOf u₂ <;> cases hk2 : g.kindOf v₂ <;> simp [hk1, hk2] at hsome2 ⊢

/-- Matching `StepSpec`s for the same active pair `(u, v)` in two nets that agree on
`kindOf u` and `kindOf v`. -/
inductive SameRuleSpec (g₁ g₂ g₁' g₂' : Net) (u v : NodeId) where
  | relabel (r₁ : RelabelSpec g₁ g₁' u v) (r₂ : RelabelSpec g₂ g₂' u v)
      (hk : r₁.k = r₂.k)
      (hnk : ∀ j : Fin r₁.k, r₂.newKind ⟨j.val, hk ▸ j.isLt⟩ = r₁.newKind j)
      (hint : ∀ (j : Fin r₁.k) (p : Port),
        (r₂.intGet ⟨j.val, hk ▸ j.isLt⟩ p).map (fun q => (q.1.val, q.2)) =
          (r₁.intGet j p).map (fun q => (q.1.val, q.2)))
      (hbnd : ∀ j : Fin r₁.k, r₂.boundary ⟨j.val, hk ▸ j.isLt⟩ = r₁.boundary j)
  | annih (a₁ : AnnihSpec g₁ g₁' u v) (a₂ : AnnihSpec g₂ g₂' u v)
      (hp1 : a₂.p1 = a₁.p1) (hp2 : a₂.p2 = a₁.p2) (hq1 : a₂.q1 = a₁.q1) (hq2 : a₂.q2 = a₁.q2)

def sameRule_spec {g₁ g₂ g₁' g₂' : Net} (h₁ : g₁.WellFormed) (h₂ : g₂.WellFormed) {u v : NodeId}
    (hact1 : g₁.isActivePair u v = true) (hact2 : g₂.isActivePair u v = true)
    (hku_eq : g₂.kindOf u = g₁.kindOf u) (hkv_eq : g₂.kindOf v = g₁.kindOf v)
    (hstep1 : g₁.stepPair u v = some g₁') (hstep2 : g₂.stepPair u v = some g₂') :
    SameRuleSpec g₁ g₂ g₁' g₂' u v := by
  unfold isActivePair at hact1 hact2
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hact1 hact2
  rcases hact1 with ⟨⟨⟨hne, huv1⟩, hvu1⟩, _⟩
  rcases hact2 with ⟨⟨⟨_, huv2⟩, hvu2⟩, _⟩
  unfold stepPair at hstep1 hstep2
  split at hstep1
  · cases hstep1; rw [hku_eq, hkv_eq, ‹g₁.kindOf u = _›, ‹g₁.kindOf v = _›] at hstep2; cases hstep2
    exact .annih
      (annihilate2_spec h₁ hne (Or.inr (Or.inl ‹_›)) (Or.inl ‹_›) huv1 (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩))
      (annihilate2_spec h₂ hne (Or.inr (Or.inl (hku_eq.trans ‹_›))) (Or.inl (hkv_eq.trans ‹_›)) huv2 (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩))
      rfl rfl rfl rfl
  · cases hstep1; rw [hku_eq, hkv_eq, ‹g₁.kindOf u = _›, ‹g₁.kindOf v = _›] at hstep2; cases hstep2
    exact .annih
      (annihilate2_spec h₁ hne.symm (Or.inr (Or.inl ‹_›)) (Or.inl ‹_›) hvu1 (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)).swap
      (annihilate2_spec h₂ hne.symm (Or.inr (Or.inl (hkv_eq.trans ‹_›))) (Or.inl (hku_eq.trans ‹_›)) hvu2 (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)).swap
      rfl rfl rfl rfl
  · cases hstep1; rw [hku_eq, hkv_eq, ‹g₁.kindOf u = _›, ‹g₁.kindOf v = _›] at hstep2; cases hstep2
    exact .annih
      (annihilate2_spec h₁ hne (Or.inr (Or.inr ‹_›)) (Or.inr (Or.inr ‹_›)) huv1 (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩))
      (annihilate2_spec h₂ hne (Or.inr (Or.inr (hku_eq.trans ‹_›))) (Or.inr (Or.inr (hkv_eq.trans ‹_›))) huv2 (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩))
      rfl rfl rfl rfl
  · cases hstep1; rw [hku_eq, hkv_eq, ‹g₁.kindOf u = _›, ‹g₁.kindOf v = _›] at hstep2; cases hstep2
    exact .relabel
      (stepCommute_spec h₁ hne ‹_› ‹_› (Or.inl rfl) huv1)
      (stepCommute_spec h₂ hne (hku_eq.trans ‹_›) (hkv_eq.trans ‹_›) (Or.inl rfl) huv2)
      rfl (fun _ => rfl) (fun _ _ => rfl) (fun j => by fin_cases j <;> rfl)
  · cases hstep1; rw [hku_eq, hkv_eq, ‹g₁.kindOf u = _›, ‹g₁.kindOf v = _›] at hstep2; cases hstep2
    exact .relabel
      (stepCommute_spec h₁ hne.symm ‹_› ‹_› (Or.inl rfl) hvu1).swap
      (stepCommute_spec h₂ hne.symm (hkv_eq.trans ‹_›) (hku_eq.trans ‹_›) (Or.inl rfl) hvu2).swap
      rfl (fun _ => rfl) (fun _ _ => rfl) (fun j => by fin_cases j <;> rfl)
  · cases hstep1; rw [hku_eq, hkv_eq, ‹g₁.kindOf u = _›, ‹g₁.kindOf v = _›] at hstep2; cases hstep2
    exact .relabel
      (stepCommute_spec h₁ hne ‹_› ‹_› (Or.inr rfl) huv1)
      (stepCommute_spec h₂ hne (hku_eq.trans ‹_›) (hkv_eq.trans ‹_›) (Or.inr rfl) huv2)
      rfl (fun _ => rfl) (fun _ _ => rfl) (fun j => by fin_cases j <;> rfl)
  · cases hstep1; rw [hku_eq, hkv_eq, ‹g₁.kindOf u = _›, ‹g₁.kindOf v = _›] at hstep2; cases hstep2
    exact .relabel
      (stepCommute_spec h₁ hne.symm ‹_› ‹_› (Or.inr rfl) hvu1).swap
      (stepCommute_spec h₂ hne.symm (hkv_eq.trans ‹_›) (hku_eq.trans ‹_›) (Or.inr rfl) hvu2).swap
      rfl (fun _ => rfl) (fun _ _ => rfl) (fun j => by fin_cases j <;> rfl)
  · cases hstep1; rw [hku_eq, hkv_eq, ‹g₁.kindOf u = _›, ‹g₁.kindOf v = _›] at hstep2; cases hstep2
    exact .relabel
      (stepEraNode_spec h₁ hne ‹_› (Or.inl ‹_›) huv1)
      (stepEraNode_spec h₂ hne (hku_eq.trans ‹_›) (Or.inl (hkv_eq.trans ‹_›)) huv2)
      rfl (fun _ => rfl) (fun _ _ => rfl) (fun j => by fin_cases j <;> rfl)
  · cases hstep1; rw [hku_eq, hkv_eq, ‹g₁.kindOf u = _›, ‹g₁.kindOf v = _›] at hstep2; cases hstep2
    exact .relabel
      (stepEraNode_spec h₁ hne.symm ‹_› (Or.inl ‹_›) hvu1).swap
      (stepEraNode_spec h₂ hne.symm (hkv_eq.trans ‹_›) (Or.inl (hku_eq.trans ‹_›)) hvu2).swap
      rfl (fun _ => rfl) (fun _ _ => rfl) (fun j => by fin_cases j <;> rfl)
  · cases hstep1; rw [hku_eq, hkv_eq, ‹g₁.kindOf u = _›, ‹g₁.kindOf v = _›] at hstep2; cases hstep2
    exact .relabel
      (stepEraNode_spec h₁ hne ‹_› (Or.inr (Or.inl ‹_›)) huv1)
      (stepEraNode_spec h₂ hne (hku_eq.trans ‹_›) (Or.inr (Or.inl (hkv_eq.trans ‹_›))) huv2)
      rfl (fun _ => rfl) (fun _ _ => rfl) (fun j => by fin_cases j <;> rfl)
  · cases hstep1; rw [hku_eq, hkv_eq, ‹g₁.kindOf u = _›, ‹g₁.kindOf v = _›] at hstep2; cases hstep2
    exact .relabel
      (stepEraNode_spec h₁ hne.symm ‹_› (Or.inr (Or.inl ‹_›)) hvu1).swap
      (stepEraNode_spec h₂ hne.symm (hkv_eq.trans ‹_›) (Or.inr (Or.inl (hku_eq.trans ‹_›))) hvu2).swap
      rfl (fun _ => rfl) (fun _ _ => rfl) (fun j => by fin_cases j <;> rfl)
  · cases hstep1; rw [hku_eq, hkv_eq, ‹g₁.kindOf u = _›, ‹g₁.kindOf v = _›] at hstep2; cases hstep2
    exact .relabel
      (stepEraNode_spec h₁ hne ‹_› (Or.inr (Or.inr ‹_›)) huv1)
      (stepEraNode_spec h₂ hne (hku_eq.trans ‹_›) (Or.inr (Or.inr (hkv_eq.trans ‹_›))) huv2)
      rfl (fun _ => rfl) (fun _ _ => rfl) (fun j => by fin_cases j <;> rfl)
  · cases hstep1; rw [hku_eq, hkv_eq, ‹g₁.kindOf u = _›, ‹g₁.kindOf v = _›] at hstep2; cases hstep2
    exact .relabel
      (stepEraNode_spec h₁ hne.symm ‹_› (Or.inr (Or.inr ‹_›)) hvu1).swap
      (stepEraNode_spec h₂ hne.symm (hkv_eq.trans ‹_›) (Or.inr (Or.inr (hku_eq.trans ‹_›))) hvu2).swap
      rfl (fun _ => rfl) (fun _ _ => rfl) (fun j => by fin_cases j <;> rfl)
  · cases hstep1; rw [hku_eq, hkv_eq, ‹g₁.kindOf u = _›, ‹g₁.kindOf v = _›] at hstep2; cases hstep2
    exact .relabel
      (stepEraEra_spec h₁ hne ‹_› ‹_› huv1)
      (stepEraEra_spec h₂ hne (hku_eq.trans ‹_›) (hkv_eq.trans ‹_›) huv2)
      rfl (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
  · cases hstep1

/-- Core 3-hop prefix lemma for composing two disjoint `follow ... 2` shortcuts. -/
theorem follow_in₁_step {σ : Endpoint → Endpoint} {in₁ in₂ : Endpoint → Bool}
    {τ₁ τ₂ : Endpoint → Endpoint}
    (hdisj : ∀ z, in₁ z = true → in₂ z = false)
    {z : Endpoint} (h_exits : in₁ (follow σ in₁ τ₁ 2 z) = false)
    {k : Nat} {res : Endpoint}
    (hcont : ∀ m, k ≤ m →
      (if in₂ (follow σ in₁ τ₁ 2 z) then
         follow σ (fun w => in₁ w || in₂ w) (fun w => if in₁ w then τ₁ w else τ₂ w)
           m (τ₂ (follow σ in₁ τ₁ 2 z))
       else follow σ in₁ τ₁ 2 z) = res) :
    ∀ m, k + 3 ≤ m →
      follow σ (fun w => in₁ w || in₂ w) (fun w => if in₁ w then τ₁ w else τ₂ w) m z = res := by
  intro m hm
  obtain ⟨m1, rfl⟩ : ∃ m1, m = m1 + 1 := ⟨m - 1, by omega⟩
  rw [follow]
  cases h0 : in₁ (σ z)
  · have hf : follow σ in₁ τ₁ 2 z = σ z := by rw [follow]; simp [h0]
    rw [hf] at hcont
    cases h0b : in₂ (σ z)
    · simp only [h0, h0b, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      simpa [h0b] using hcont k (Nat.le_refl k)
    · simp only [h0, h0b, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      simpa [h0b] using hcont m1 (by omega)
  · simp only [h0, Bool.true_or, ↓reduceIte]
    obtain ⟨m2, rfl⟩ : ∃ m2, m1 = m2 + 1 := ⟨m1 - 1, by omega⟩
    rw [follow]
    cases h1 : in₁ (σ (τ₁ (σ z)))
    · have hf : follow σ in₁ τ₁ 2 z = σ (τ₁ (σ z)) := by
        rw [follow]; simp only [h0, ↓reduceIte]; rw [follow]; simp [h1]
      rw [hf] at hcont
      cases h1b : in₂ (σ (τ₁ (σ z)))
      · simp only [h1, h1b, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        simpa [h1b] using hcont k (Nat.le_refl k)
      · simp only [h1, h1b, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        simpa [h1b] using hcont m2 (by omega)
    · simp only [h1, Bool.true_or, ↓reduceIte]
      obtain ⟨m3, rfl⟩ : ∃ m3, m2 = m3 + 1 := ⟨m2 - 1, by omega⟩
      have hf : follow σ in₁ τ₁ 2 z = σ (τ₁ (σ (τ₁ (σ z)))) := by
        rw [follow]; simp only [h0, ↓reduceIte]; rw [follow]; simp only [h1, ↓reduceIte]; rfl
      rw [hf] at h_exits hcont
      rw [follow]
      cases h2b : in₂ (σ (τ₁ (σ (τ₁ (σ z)))))
      · simp only [h_exits, h2b, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        simpa [h2b] using hcont k (Nat.le_refl k)
      · simp only [h_exits, h2b, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        simpa [h2b] using hcont m3 (by omega)

/-- Case 1 of 1-step diamond: `Relabel × Relabel` commutes up to swapping fresh node ID blocks. -/
def commute_relabel_relabel {g g₁ g₂ g₁₂ g₂₁ : Net} {u₁ v₁ u₂ v₂ : NodeId}
    (h : g.WellFormed) (h₁₂ : g₁₂.WellFormed)
    (hu₁ : u₁ < g.nodes.length) (hv₁ : v₁ < g.nodes.length)
    (hu₂ : u₂ < g.nodes.length) (hv₂ : v₂ < g.nodes.length)
    (hdisj : u₁ ≠ u₂ ∧ u₁ ≠ v₂ ∧ v₁ ≠ u₂ ∧ v₁ ≠ v₂)
    (r₁ : RelabelSpec g g₁ u₁ v₁) (r₂₁ : RelabelSpec g₂ g₂₁ u₁ v₁)
    (hk1 : r₁.k = r₂₁.k)
    (hnk1 : ∀ j : Fin r₁.k, r₂₁.newKind ⟨j.val, hk1 ▸ j.isLt⟩ = r₁.newKind j)
    (hint1 : ∀ (j : Fin r₁.k) (p : Port),
      (r₂₁.intGet ⟨j.val, hk1 ▸ j.isLt⟩ p).map (fun q => (q.1.val, q.2)) =
        (r₁.intGet j p).map (fun q => (q.1.val, q.2)))
    (hbnd1 : ∀ j : Fin r₁.k, r₂₁.boundary ⟨j.val, hk1 ▸ j.isLt⟩ = r₁.boundary j)
    (r₂ : RelabelSpec g g₂ u₂ v₂) (r₁₂ : RelabelSpec g₁ g₁₂ u₂ v₂)
    (hk2 : r₂.k = r₁₂.k)
    (hnk2 : ∀ j : Fin r₂.k, r₁₂.newKind ⟨j.val, hk2 ▸ j.isLt⟩ = r₂.newKind j)
    (hint2 : ∀ (j : Fin r₂.k) (p : Port),
      (r₁₂.intGet ⟨j.val, hk2 ▸ j.isLt⟩ p).map (fun q => (q.1.val, q.2)) =
        (r₂.intGet j p).map (fun q => (q.1.val, q.2)))
    (hbnd2 : ∀ j : Fin r₂.k, r₁₂.boundary ⟨j.val, hk2 ▸ j.isLt⟩ = r₂.boundary j) :
    NetIso g₁₂ g₂₁ := by
  let N := g.nodes.length
  let k1 := r₁.k
  let k2 := r₂.k
  have hlen1 : g₁.nodes.length = N + k1 := r₁.len_eq
  have hlen2 : g₂.nodes.length = N + k2 := r₂.len_eq
  have hlen12 : g₁₂.nodes.length = N + k1 + k2 := by rw [r₁₂.len_eq, hlen1, ← hk2]
  have hlen21 : g₂₁.nodes.length = N + k2 + k1 := by rw [r₂₁.len_eq, hlen2, ← hk1]
  let fwd : NodeId → NodeId := fun i =>
    if i < N then i
    else if i < N + k1 then N + k2 + (i - N)
    else N + (i - (N + k1))
  let bwd : NodeId → NodeId := fun j =>
    if j < N then j
    else if j < N + k2 then N + k1 + (j - N)
    else N + (j - (N + k2))
  have hfwd_old : ∀ i, i < N → fwd i = i := fun i hi => by simp [fwd, hi]
  have hfwd_b1 : ∀ d, d < k1 → fwd (N + d) = N + k2 + d := fun d hd => by
    have h1 : ¬ (N + d < N) := Nat.not_lt.mpr (Nat.le_add_right _ _)
    have h2 : N + d < N + k1 := Nat.add_lt_add_left hd N
    simp [fwd, h1, h2]
  have hfwd_b2 : ∀ d, fwd (N + k1 + d) = N + d := fun d => by
    have h1 : ¬ (N + k1 + d < N) := Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right N k1) (Nat.le_add_right _ _))
    have h2 : ¬ (N + k1 + d < N + k1) := Nat.not_lt.mpr (Nat.le_add_right _ _)
    simp [fwd, h1, h2]
  have hbwd_old : ∀ j, j < N → bwd j = j := fun j hj => by simp [bwd, hj]
  have hbwd_b2 : ∀ d, d < k2 → bwd (N + d) = N + k1 + d := fun d hd => by
    have h1 : ¬ (N + d < N) := Nat.not_lt.mpr (Nat.le_add_right _ _)
    have h2 : N + d < N + k2 := Nat.add_lt_add_left hd N
    simp [bwd, h1, h2]
  have hbwd_b1 : ∀ d, bwd (N + k2 + d) = N + d := fun d => by
    have h1 : ¬ (N + k2 + d < N) := Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right N k2) (Nat.le_add_right _ _))
    have h2 : ¬ (N + k2 + d < N + k2) := Nat.not_lt.mpr (Nat.le_add_right _ _)
    simp [bwd, h1, h2]
  have hb1_ne_b2 : ∀ (j₁ : Fin k1) (j₂ : Fin k2), r₁.boundary j₁ ≠ r₂.boundary j₂ := by
    intro j₁ j₂ heq
    rcases r₁.boundary_node j₁ with h1 | h1 <;> rcases r₂.boundary_node j₂ with h2 | h2
    · exact hdisj.1 (by rw [← h1, ← h2, heq])
    · exact hdisj.2.1 (by rw [← h1, ← h2, heq])
    · exact hdisj.2.2.1 (by rw [← h1, ← h2, heq])
    · exact hdisj.2.2.2 (by rw [← h1, ← h2, heq])
  have hkind12_old : ∀ i, i < N →
      g₁₂.kindOf i = if i = u₁ ∨ i = v₁ ∨ i = u₂ ∨ i = v₂ then .dead else g.kindOf i := by
    intro i hi
    rw [r₁₂.kind_old i (by rw [hlen1]; exact Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))]
    rw [r₁.kind_old i hi]
    by_cases h1 : i = u₁ ∨ i = v₁ <;> by_cases h2 : i = u₂ ∨ i = v₂ <;> simp [h1, h2]
  have hkind21_old : ∀ i, i < N →
      g₂₁.kindOf i = if i = u₁ ∨ i = v₁ ∨ i = u₂ ∨ i = v₂ then .dead else g.kindOf i := by
    intro i hi
    rw [r₂₁.kind_old i (by rw [hlen2]; exact Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))]
    rw [r₂.kind_old i hi]
    by_cases h1 : i = u₁ ∨ i = v₁ <;> by_cases h2 : i = u₂ ∨ i = v₂ <;> simp [h1, h2]
  have hkind12_b1 : ∀ j : Fin k1, g₁₂.kindOf (N + j.val) = r₁.newKind j := by
    intro j
    have hlt1 : N + j.val < g₁.nodes.length := by rw [hlen1]; exact Nat.add_lt_add_left j.isLt N
    rw [r₁₂.kind_old (N + j.val) hlt1]
    have hne2 : ¬ (N + j.val = u₂ ∨ N + j.val = v₂) := by
      rintro (h' | h')
      · exact absurd (by rw [h']; exact hu₂) (Nat.not_lt.mpr (Nat.le_add_right N j.val))
      · exact absurd (by rw [h']; exact hv₂) (Nat.not_lt.mpr (Nat.le_add_right N j.val))
    simp only [hne2, ↓reduceIte]; exact r₁.kind_new j
  have hkind12_b2 : ∀ j : Fin k2, g₁₂.kindOf (N + k1 + j.val) = r₂.newKind j := by
    intro j
    have h := r₁₂.kind_new ⟨j.val, hk2 ▸ j.isLt⟩
    rw [hlen1, hnk2 j] at h; exact h
  have hkind21_b2 : ∀ j : Fin k2, g₂₁.kindOf (N + j.val) = r₂.newKind j := by
    intro j
    have hlt2 : N + j.val < g₂.nodes.length := by rw [hlen2]; exact Nat.add_lt_add_left j.isLt N
    rw [r₂₁.kind_old (N + j.val) hlt2]
    have hne1 : ¬ (N + j.val = u₁ ∨ N + j.val = v₁) := by
      rintro (h' | h')
      · exact absurd (by rw [h']; exact hu₁) (Nat.not_lt.mpr (Nat.le_add_right N j.val))
      · exact absurd (by rw [h']; exact hv₁) (Nat.not_lt.mpr (Nat.le_add_right N j.val))
    simp only [hne1, ↓reduceIte]; exact r₂.kind_new j
  have hkind21_b1 : ∀ j : Fin k1, g₂₁.kindOf (N + k2 + j.val) = r₁.newKind j := by
    intro j
    have h := r₂₁.kind_new ⟨j.val, hk1 ▸ j.isLt⟩
    rw [hlen2, hnk1 j] at h; exact h
  -- Commutation of boundary relabellings `r₁₂.φ ∘ r₁.φ` vs `r₂₁.φ ∘ r₂.φ` under `fwd`:
  have hφ_comm : ∀ x, g.Active x →
      r₂₁.φ (r₂.φ x) = ⟨fwd (r₁₂.φ (r₁.φ x)).node, (r₁₂.φ (r₁.φ x)).port⟩ := by
    intro x hx
    by_cases hb1 : ∃ j : Fin k1, x = r₁.boundary j
    · rcases hb1 with ⟨j, rfl⟩
      rw [r₁.φ_boundary j]
      have hnb12 : ∀ j₂ : Fin r₁₂.k, (⟨N + j.val, .prin⟩ : Endpoint) ≠ r₁₂.boundary j₂ := by
        intro j₂ heq
        have hbn := r₁₂.boundary_active j₂
        have he2 : r₁₂.boundary j₂ = r₂.boundary ⟨j₂.val, hk2.symm ▸ j₂.isLt⟩ := hbnd2 ⟨j₂.val, hk2.symm ▸ j₂.isLt⟩
        rw [he2] at heq
        have hlt := (r₂.boundary_active ⟨j₂.val, hk2.symm ▸ j₂.isLt⟩).1
        have hnd := congrArg Endpoint.node heq; dsimp only at hnd
        exact Nat.not_lt.mpr (Nat.le_add_right N j.val) (by rw [hnd]; exact hlt)
      rw [r₁₂.φ_other _ hnb12]
      have hnb2 : ∀ j₂ : Fin k2, r₁.boundary j ≠ r₂.boundary j₂ := fun j₂ => hb1_ne_b2 j j₂
      rw [r₂.φ_other _ hnb2]
      rw [← hbnd1 j, r₂₁.φ_boundary ⟨j.val, hk1 ▸ j.isLt⟩, hlen2]
      dsimp only; rw [hfwd_b1 j.val j.isLt]
    · push Not at hb1
      rw [r₁.φ_other x hb1]
      by_cases hb2 : ∃ j : Fin k2, x = r₂.boundary j
      · rcases hb2 with ⟨j, rfl⟩
        rw [r₂.φ_boundary j]
        have hnb21 : ∀ j₁ : Fin r₂₁.k, (⟨N + j.val, .prin⟩ : Endpoint) ≠ r₂₁.boundary j₁ := by
          intro j₁ heq
          have he1 : r₂₁.boundary j₁ = r₁.boundary ⟨j₁.val, hk1.symm ▸ j₁.isLt⟩ := hbnd1 ⟨j₁.val, hk1.symm ▸ j₁.isLt⟩
          rw [he1] at heq
          have hlt := (r₁.boundary_active ⟨j₁.val, hk1.symm ▸ j₁.isLt⟩).1
          have hnd := congrArg Endpoint.node heq; dsimp only at hnd
          exact Nat.not_lt.mpr (Nat.le_add_right N j.val) (by rw [hnd]; exact hlt)
        rw [r₂₁.φ_other _ hnb21]
        rw [← hbnd2 j, r₁₂.φ_boundary ⟨j.val, hk2 ▸ j.isLt⟩, hlen1]
        dsimp only; rw [hfwd_b2 j.val]
      · push Not at hb2
        rw [r₂.φ_other x hb2]
        have hnb12 : ∀ j₂ : Fin r₁₂.k, x ≠ r₁₂.boundary j₂ := fun j₂ => by
          rw [hbnd2 ⟨j₂.val, hk2.symm ▸ j₂.isLt⟩]; exact hb2 _
        have hnb21 : ∀ j₁ : Fin r₂₁.k, x ≠ r₂₁.boundary j₁ := fun j₁ => by
          rw [hbnd1 ⟨j₁.val, hk1.symm ▸ j₁.isLt⟩]; exact hb1 _
        rw [r₁₂.φ_other x hnb12, r₂₁.φ_other x hnb21]
        rw [hfwd_old x.node hx.1]
  have hfwd_lt : ∀ i, i < g₁₂.nodes.length → g₁₂.kindOf i ≠ .dead → fwd i < g₂₁.nodes.length := by
    intro i hi _
    rw [hlen12] at hi; rw [hlen21]
    by_cases h1 : i < N
    · rw [hfwd_old i h1]; exact Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.le_add_right N k2) (Nat.le_add_right _ _))
    · by_cases h2 : i < N + k1
      · have hge := Nat.le_of_not_lt h1
        have hd := Nat.sub_lt_left_of_lt_add hge h2
        rw [(Nat.add_sub_of_le hge).symm, hfwd_b1 _ hd]; exact Nat.add_lt_add_left hd _
      · have hge := Nat.le_of_not_lt h2
        have hd := Nat.sub_lt_left_of_lt_add hge hi
        rw [(Nat.add_sub_of_le hge).symm, hfwd_b2 _]
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hd N) (Nat.le_add_right _ _)
  have hbwd_lt : ∀ j, j < g₂₁.nodes.length → g₂₁.kindOf j ≠ .dead → bwd j < g₁₂.nodes.length := by
    intro j hj _
    rw [hlen21] at hj; rw [hlen12]
    by_cases h1 : j < N
    · rw [hbwd_old j h1]; exact Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.le_add_right N k1) (Nat.le_add_right _ _))
    · by_cases h2 : j < N + k2
      · have hge := Nat.le_of_not_lt h1
        have hd := Nat.sub_lt_left_of_lt_add hge h2
        rw [(Nat.add_sub_of_le hge).symm, hbwd_b2 _ hd]; exact Nat.add_lt_add_left hd _
      · have hge := Nat.le_of_not_lt h2
        have hd := Nat.sub_lt_left_of_lt_add hge hj
        rw [(Nat.add_sub_of_le hge).symm, hbwd_b1 _]
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hd N) (Nat.le_add_right _ _)
  have hkind_fwd : ∀ i, i < g₁₂.nodes.length → g₁₂.kindOf i ≠ .dead → g₂₁.kindOf (fwd i) = g₁₂.kindOf i := by
    intro i hi _
    rw [hlen12] at hi
    by_cases h1 : i < N
    · rw [hfwd_old i h1, hkind12_old i h1, hkind21_old i h1]
    · by_cases h2 : i < N + k1
      · have hge := Nat.le_of_not_lt h1
        have hd := Nat.sub_lt_left_of_lt_add hge h2
        let j : Fin k1 := ⟨i - N, hd⟩
        have heq : i = N + j.val := (Nat.add_sub_of_le hge).symm
        rw [heq, hfwd_b1 j.val j.isLt, hkind12_b1 j, hkind21_b1 j]
      · have hge := Nat.le_of_not_lt h2
        have hd := Nat.sub_lt_left_of_lt_add hge hi
        let j : Fin k2 := ⟨i - (N + k1), hd⟩
        have heq : i = N + k1 + j.val := (Nat.add_sub_of_le hge).symm
        rw [heq, hfwd_b2 j.val, hkind12_b2 j, hkind21_b2 j]
  have hkind_bwd : ∀ j, j < g₂₁.nodes.length → g₂₁.kindOf j ≠ .dead → g₁₂.kindOf (bwd j) = g₂₁.kindOf j := by
    intro j hj _
    rw [hlen21] at hj
    by_cases h1 : j < N
    · rw [hbwd_old j h1, hkind12_old j h1, hkind21_old j h1]
    · by_cases h2 : j < N + k2
      · have hge := Nat.le_of_not_lt h1
        have hd := Nat.sub_lt_left_of_lt_add hge h2
        let j' : Fin k2 := ⟨j - N, hd⟩
        have heq : j = N + j'.val := (Nat.add_sub_of_le hge).symm
        rw [heq, hbwd_b2 j'.val j'.isLt, hkind12_b2 j', hkind21_b2 j']
      · have hge := Nat.le_of_not_lt h2
        have hd := Nat.sub_lt_left_of_lt_add hge hj
        let j' : Fin k1 := ⟨j - (N + k2), hd⟩
        have heq : j = N + k2 + j'.val := (Nat.add_sub_of_le hge).symm
        rw [heq, hbwd_b1 j'.val, hkind12_b1 j', hkind21_b1 j']
  exact NetIso.mkOfFwd h₁₂ fwd bwd
    (hfwd_old 0 h.root_pos) (hbwd_old 0 h.root_pos)
    hfwd_lt hbwd_lt
    (fun i hi _ => by
      rw [hlen12] at hi
      by_cases h1 : i < N
      · rw [hfwd_old i h1, hbwd_old i h1]
      · by_cases h2 : i < N + k1
        · have hge := Nat.le_of_not_lt h1
          have hd := Nat.sub_lt_left_of_lt_add hge h2
          rw [(Nat.add_sub_of_le hge).symm, hfwd_b1 _ hd, hbwd_b1 _]
        · have hge := Nat.le_of_not_lt h2
          have hd := Nat.sub_lt_left_of_lt_add hge hi
          rw [(Nat.add_sub_of_le hge).symm, hfwd_b2 _, hbwd_b2 _ hd])
    (fun j hj _ => by
      rw [hlen21] at hj
      by_cases h1 : j < N
      · rw [hbwd_old j h1, hfwd_old j h1]
      · by_cases h2 : j < N + k2
        · have hge := Nat.le_of_not_lt h1
          have hd := Nat.sub_lt_left_of_lt_add hge h2
          rw [(Nat.add_sub_of_le hge).symm, hbwd_b2 _ hd, hfwd_b2 _]
        · have hge := Nat.le_of_not_lt h2
          have hd := Nat.sub_lt_left_of_lt_add hge hj
          rw [(Nat.add_sub_of_le hge).symm, hbwd_b1 _, hfwd_b1 _ hd])
    hkind_fwd hkind_bwd
    (fun e he => by
      have hke := NetIso.active_ne_dead he
      have he21 : g₂₁.Active ⟨fwd e.node, e.port⟩ :=
        ⟨hfwd_lt e.node he.1 hke, by rw [hkind_fwd e.node he.1 hke]; exact he.2⟩
      have he_lt12 : e.node < N + k1 + k2 := hlen12 ▸ he.1
      by_cases h1 : e.node < N
      · -- Old node outside `{u₁, v₁, u₂, v₂}`
        have he_old : ¬ (e.node = u₁ ∨ e.node = v₁ ∨ e.node = u₂ ∨ e.node = v₂) ∧ g.Active e := by
          have hp := he.2; rw [hkind12_old e.node h1] at hp
          by_cases hdead : e.node = u₁ ∨ e.node = v₁ ∨ e.node = u₂ ∨ e.node = v₂
          · simp [hdead, NodeKind.hasPort] at hp
          · simp [hdead] at hp; exact ⟨hdead, h1, hp⟩
        have he1A : g₁.Active e := by
          refine ⟨by rw [hlen1]; exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _), ?_⟩
          rw [r₁.kind_old e.node h1]
          have hne1 : ¬ (e.node = u₁ ∨ e.node = v₁) := fun h' => he_old.1 (by tauto)
          simp [hne1, he_old.2.2]
        have he2A : g₂.Active e := by
          refine ⟨by rw [hlen2]; exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _), ?_⟩
          rw [r₂.kind_old e.node h1]
          have hne2 : ¬ (e.node = u₂ ∨ e.node = v₂) := fun h' => he_old.1 (by tauto)
          simp [hne2, he_old.2.2]
        rw [hfwd_old e.node h1] at he21 ⊢
        rw [r₁₂.get_ext e he (Or.inl (by rw [hlen1]; exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)))]
        rw [r₂₁.get_ext e he21 (Or.inl (by rw [hlen2]; exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)))]
        have hψ12 : r₁₂.ψ e = e := r₁₂.ψ_other e (fun j h' => by
          have hnd := congrArg Endpoint.node h'; dsimp at hnd; rw [hlen1] at hnd
          exact Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right N k1) (Nat.le_add_right _ _)) (hnd ▸ h1))
        have hψ21 : r₂₁.ψ e = e := r₂₁.ψ_other e (fun j h' => by
          have hnd := congrArg Endpoint.node h'; dsimp at hnd; rw [hlen2] at hnd
          exact Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right N k2) (Nat.le_add_right _ _)) (hnd ▸ h1))
        have hψ1 : r₁.ψ e = e := r₁.ψ_other e (fun j h' => by
          have hnd := congrArg Endpoint.node h'; dsimp at hnd
          exact Nat.not_lt.mpr (Nat.le_add_right _ _) (hnd ▸ h1))
        have hψ2 : r₂.ψ e = e := r₂.ψ_other e (fun j h' => by
          have hnd := congrArg Endpoint.node h'; dsimp at hnd
          exact Nat.not_lt.mpr (Nat.le_add_right _ _) (hnd ▸ h1))
        rw [hψ12, hψ21, r₁.get_ext e he1A (Or.inl h1), r₂.get_ext e he2A (Or.inl h1), hψ1, hψ2]
        exact hφ_comm (g.get e) (h.target_active e he_old.2)
      · by_cases h2 : e.node < N + k1
        · -- Block 1: `[N, N + k1)` in `g₁₂`, mapped to `[N + k2, N + k2 + k1)` in `g₂₁`
          have hge := Nat.le_of_not_lt h1
          have hd := Nat.sub_lt_left_of_lt_add hge h2
          let j : Fin k1 := ⟨e.node - N, hd⟩
          have he_eq : e.node = N + j.val := (Nat.add_sub_of_le hge).symm
          have he1A : g₁.Active e := by
            refine ⟨by rw [hlen1]; exact h2, ?_⟩
            rw [he_eq, r₁.kind_new j]
            have := he.2; rw [he_eq, hkind12_b1 j] at this; exact this
          cases hp : e.port with
          | prin =>
            have he_ep : e = ⟨N + j.val, .prin⟩ := by cases e; dsimp only at he_eq hp; rw [he_eq, hp]
            rw [hp] at he21
            rw [r₁₂.get_ext e he (Or.inr hp), r₂₁.get_ext _ he21 (Or.inr rfl)]
            rw [he_ep]; dsimp only
            rw [hfwd_b1 j.val j.isLt]
            have hψ12 : r₁₂.ψ ⟨N + j.val, .prin⟩ = ⟨N + j.val, .prin⟩ := r₁₂.ψ_other _ (fun j₂ h' => by
              have hnd := congrArg Endpoint.node h'; dsimp at hnd; rw [hlen1] at hnd
              exact Nat.not_lt.mpr (Nat.le_add_right (N + k1) j₂.val) (hnd ▸ Nat.add_lt_add_left j.isLt N))
            rw [hψ12]
            have hψ21 : r₂₁.ψ ⟨N + k2 + j.val, .prin⟩ = r₁.boundary j := by
              rw [← hlen2, r₂₁.ψ_new ⟨j.val, hk1 ▸ j.isLt⟩, hbnd1 j]
            rw [hψ21]
            have hbA : g₂.Active (r₁.boundary j) := by
              have hb1A := r₁.boundary_active j
              refine ⟨by rw [hlen2]; exact Nat.lt_of_lt_of_le hb1A.1 (Nat.le_add_right _ _), ?_⟩
              rw [r₂.kind_old _ hb1A.1]
              have hne2 : ¬ ((r₁.boundary j).node = u₂ ∨ (r₁.boundary j).node = v₂) := by
                rcases r₁.boundary_node j with hb | hb <;> rw [hb] <;>
                  rintro (h' | h') <;> first | exact hdisj.1 h' | exact hdisj.2.1 h' | exact hdisj.2.2.1 h' | exact hdisj.2.2.2 h'
              simp [hne2, hb1A.2]
            have hlt_b : (r₁.boundary j).node < N := (r₁.boundary_active j).1
            rw [r₁.get_ext ⟨N + j.val, .prin⟩ (he_ep ▸ he1A) (Or.inr rfl), r₁.ψ_new j]
            rw [r₂.get_ext (r₁.boundary j) hbA (Or.inl hlt_b)]
            have hψ2 : r₂.ψ (r₁.boundary j) = r₁.boundary j := r₂.ψ_other _ (fun j₂ h' => by
              have hnd := congrArg Endpoint.node h'; dsimp at hnd
              exact Nat.not_lt.mpr (Nat.le_add_right _ _) (hnd ▸ hlt_b))
            rw [hψ2]
            exact hφ_comm _ (h.target_active _ (r₁.boundary_active j))
          | aux1 | aux2 =>
            have hnp : e.port ≠ .prin := by rw [hp]; decide
            have hport1 : (r₁.newKind j).hasPort e.port = true := by
              have := he.2; rw [he_eq, hkind12_b1 j] at this; exact this
            have hport21 : (r₂₁.newKind ⟨j.val, hk1 ▸ j.isLt⟩).hasPort e.port = true := by
              rw [hnk1 j]; exact hport1
            rcases r₁.int_spec j e.port hnp hport1 with ⟨j₁', p₁', hi1, _, _, hget1⟩
            rcases r₂₁.int_spec ⟨j.val, hk1 ▸ j.isLt⟩ e.port hnp hport21 with ⟨j₂', p₂', hi2, _, _, hget2⟩
            have hmap := hint1 j e.port
            rw [hi1, hi2] at hmap
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
            rcases hmap with ⟨hj_eq, hp_eq⟩
            rw [hlen2] at hget2
            -- In `g₁₂`, `e.node = N + j < g₁.nodes.length`, so `g₁₂.get e = r₁₂.φ (g₁.get e) = g₁.get e`!
            have hget12 : g₁₂.get e = g₁.get e := by
              rw [r₁₂.get_ext e he (Or.inl (by rw [hlen1]; exact h2))]
              have hψ12 : r₁₂.ψ e = e := r₁₂.ψ_other e (fun j₂ h' => by
                have hnd := congrArg Endpoint.node h'; dsimp at hnd; rw [hlen1] at hnd
                exact Nat.not_lt.mpr (Nat.le_add_right (N + k1) j₂.val) (hnd ▸ h2))
              rw [hψ12]
              have hge1 : g₁.get e = ⟨N + j₁'.val, p₁'⟩ := by
                have he_mk : e = ⟨N + j.val, e.port⟩ := by cases e; dsimp only at he_eq; rw [he_eq]
                rw [he_mk]; exact hget1
              rw [hge1]
              exact r₁₂.φ_other _ (fun j₂ h' => by
                have he2 : r₁₂.boundary j₂ = r₂.boundary ⟨j₂.val, hk2.symm ▸ j₂.isLt⟩ := hbnd2 ⟨j₂.val, hk2.symm ▸ j₂.isLt⟩
                rw [he2] at h'
                have hlt := (r₂.boundary_active ⟨j₂.val, hk2.symm ▸ j₂.isLt⟩).1
                have hnd := congrArg Endpoint.node h'; dsimp only at hnd
                exact Nat.not_lt.mpr (Nat.le_add_right N j₁'.val) (by rw [hnd]; exact hlt))
            rw [hp] at hget1 hget2
            have he_mk : e = ⟨N + j.val, e.port⟩ := by cases e; dsimp only at he_eq; rw [he_eq]
            rw [hget12, he_mk, hp]; dsimp only
            rw [hfwd_b1 j.val j.isLt, hget1, hget2]; dsimp only
            rw [hfwd_b1 j₁'.val j₁'.isLt, hj_eq, hp_eq]
        · -- Block 2: `[N + k1, N + k1 + k2)` in `g₁₂`, mapped to `[N, N + k2)` in `g₂₁`
          have hge := Nat.le_of_not_lt h2
          have hd := Nat.sub_lt_left_of_lt_add hge he_lt12
          let j : Fin k2 := ⟨e.node - (N + k1), hd⟩
          have he_eq : e.node = N + k1 + j.val := (Nat.add_sub_of_le hge).symm
          have he2A : g₂.Active ⟨N + j.val, e.port⟩ := by
            refine ⟨by rw [hlen2]; exact Nat.add_lt_add_left j.isLt N, ?_⟩
            rw [r₂.kind_new j]
            have := he.2; rw [he_eq, hkind12_b2 j] at this; exact this
          cases hp : e.port with
          | prin =>
            have he_ep : e = ⟨N + k1 + j.val, .prin⟩ := by cases e; dsimp only at he_eq hp; rw [he_eq, hp]
            rw [hp] at he21
            rw [r₁₂.get_ext e he (Or.inr hp), r₂₁.get_ext _ he21 (Or.inr rfl)]
            rw [he_ep]; dsimp only
            rw [hfwd_b2 j.val]
            have hψ12 : r₁₂.ψ ⟨N + k1 + j.val, .prin⟩ = r₂.boundary j := by
              rw [← hlen1, r₁₂.ψ_new ⟨j.val, hk2 ▸ j.isLt⟩, hbnd2 j]
            rw [hψ12]
            have hψ21 : r₂₁.ψ ⟨N + j.val, .prin⟩ = ⟨N + j.val, .prin⟩ := r₂₁.ψ_other _ (fun j₁ h' => by
              have hnd := congrArg Endpoint.node h'; dsimp at hnd; rw [hlen2] at hnd
              exact Nat.not_lt.mpr (Nat.le_add_right (N + k2) j₁.val) (hnd ▸ Nat.add_lt_add_left j.isLt N))
            rw [hψ21]
            have hbA : g₁.Active (r₂.boundary j) := by
              have hb2A := r₂.boundary_active j
              refine ⟨by rw [hlen1]; exact Nat.lt_of_lt_of_le hb2A.1 (Nat.le_add_right _ _), ?_⟩
              rw [r₁.kind_old _ hb2A.1]
              have hne1 : ¬ ((r₂.boundary j).node = u₁ ∨ (r₂.boundary j).node = v₁) := by
                rcases r₂.boundary_node j with hb | hb <;> rw [hb] <;>
                  rintro (h' | h') <;> first | exact hdisj.1 h'.symm | exact hdisj.2.1 h'.symm | exact hdisj.2.2.1 h'.symm | exact hdisj.2.2.2 h'.symm
              simp [hne1, hb2A.2]
            have hlt_b : (r₂.boundary j).node < N := (r₂.boundary_active j).1
            rw [r₂.get_ext ⟨N + j.val, .prin⟩ (hp ▸ he2A) (Or.inr rfl), r₂.ψ_new j]
            rw [r₁.get_ext (r₂.boundary j) hbA (Or.inl hlt_b)]
            have hψ1 : r₁.ψ (r₂.boundary j) = r₂.boundary j := r₁.ψ_other _ (fun j₁ h' => by
              have hnd := congrArg Endpoint.node h'; dsimp at hnd
              exact Nat.not_lt.mpr (Nat.le_add_right _ _) (hnd ▸ hlt_b))
            rw [hψ1]
            exact hφ_comm _ (h.target_active _ (r₂.boundary_active j))
          | aux1 | aux2 =>
            have hnp : e.port ≠ .prin := by rw [hp]; decide
            have hport2 : (r₂.newKind j).hasPort e.port = true := by
              have := he.2; rw [he_eq, hkind12_b2 j] at this; exact this
            have hport12 : (r₁₂.newKind ⟨j.val, hk2 ▸ j.isLt⟩).hasPort e.port = true := by
              rw [hnk2 j]; exact hport2
            rcases r₂.int_spec j e.port hnp hport2 with ⟨j₂', p₂', hi2, _, _, hget2⟩
            rcases r₁₂.int_spec ⟨j.val, hk2 ▸ j.isLt⟩ e.port hnp hport12 with ⟨j₁', p₁', hi1, _, _, hget1⟩
            have hmap := hint2 j e.port
            rw [hi1, hi2] at hmap
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
            rcases hmap with ⟨hj_eq, hp_eq⟩
            rw [hlen1] at hget1
            -- In `g₂₁`, `N + j < g₂.nodes.length`, so `g₂₁.get ⟨N + j, e.port⟩ = g₂.get ⟨N + j, e.port⟩`!
            have hget21 : g₂₁.get ⟨N + j.val, e.port⟩ = g₂.get ⟨N + j.val, e.port⟩ := by
              have he21' : g₂₁.Active ⟨N + j.val, e.port⟩ := by
                have := he21; rw [he_eq, hfwd_b2 j.val] at this; exact this
              rw [r₂₁.get_ext _ he21' (Or.inl (by rw [hlen2]; exact Nat.add_lt_add_left j.isLt N))]
              have hψ21 : r₂₁.ψ ⟨N + j.val, e.port⟩ = ⟨N + j.val, e.port⟩ := r₂₁.ψ_other _ (fun j₁ h' => by
                have hnd := congrArg Endpoint.node h'; dsimp at hnd; rw [hlen2] at hnd
                exact Nat.not_lt.mpr (Nat.le_add_right (N + k2) j₁.val) (hnd ▸ Nat.add_lt_add_left j.isLt N))
              rw [hψ21, hget2]
              exact r₂₁.φ_other _ (fun j₁ h' => by
                have he1 : r₂₁.boundary j₁ = r₁.boundary ⟨j₁.val, hk1.symm ▸ j₁.isLt⟩ := hbnd1 ⟨j₁.val, hk1.symm ▸ j₁.isLt⟩
                rw [he1] at h'
                have hlt := (r₁.boundary_active ⟨j₁.val, hk1.symm ▸ j₁.isLt⟩).1
                have hnd := congrArg Endpoint.node h'; dsimp only at hnd
                exact Nat.not_lt.mpr (Nat.le_add_right N j₂'.val) (by rw [hnd]; exact hlt))
            rw [hp] at hget1 hget2 hget21
            have he_mk : e = ⟨N + k1 + j.val, e.port⟩ := by cases e; dsimp only at he_eq; rw [he_eq]
            rw [he_mk, hp]; dsimp only
            rw [hfwd_b2 j.val, hget1, hget21, hget2]; dsimp only
            rw [hfwd_b2 j₁'.val, hj_eq, hp_eq])

/-- Case 2 of 1-step diamond: `Annih × Relabel` commutes with identity node IDs (`NetIso.ofId`). -/
def commute_annih_relabel {g g₁ g₂ g₁₂ g₂₁ : Net} {u₁ v₁ u₂ v₂ : NodeId}
    (h : g.WellFormed)
    (hu₁ : u₁ < g.nodes.length) (hv₁ : v₁ < g.nodes.length)
    (hu₂ : u₂ < g.nodes.length) (hv₂ : v₂ < g.nodes.length)
    (huv₂ : g.get ⟨u₂, .prin⟩ = ⟨v₂, .prin⟩)
    (hu₂A : g.Active ⟨u₂, .prin⟩) (hv₂A : g.Active ⟨v₂, .prin⟩)
    (hdisj : u₁ ≠ u₂ ∧ u₁ ≠ v₂ ∧ v₁ ≠ u₂ ∧ v₁ ≠ v₂)
    (a₁ : AnnihSpec g g₁ u₁ v₁) (a₂₁ : AnnihSpec g₂ g₂₁ u₁ v₁)
    (hp1 : a₂₁.p1 = a₁.p1) (hp2 : a₂₁.p2 = a₁.p2) (hq1 : a₂₁.q1 = a₁.q1) (hq2 : a₂₁.q2 = a₁.q2)
    (r₂ : RelabelSpec g g₂ u₂ v₂) (r₁₂ : RelabelSpec g₁ g₁₂ u₂ v₂)
    (hk2 : r₂.k = r₁₂.k)
    (hnk2 : ∀ j : Fin r₂.k, r₁₂.newKind ⟨j.val, hk2 ▸ j.isLt⟩ = r₂.newKind j)
    (hint2 : ∀ (j : Fin r₂.k) (p : Port),
      (r₁₂.intGet ⟨j.val, hk2 ▸ j.isLt⟩ p).map (fun q => (q.1.val, q.2)) =
        (r₂.intGet j p).map (fun q => (q.1.val, q.2)))
    (hbnd2 : ∀ j : Fin r₂.k, r₁₂.boundary ⟨j.val, hk2 ▸ j.isLt⟩ = r₂.boundary j) :
    NetIso g₁₂ g₂₁ := by
  let N := g.nodes.length
  let k2 := r₂.k
  have hlen1 : g₁.nodes.length = N := a₁.len_eq
  have hlen2 : g₂.nodes.length = N + k2 := r₂.len_eq
  have hlen12 : g₁₂.nodes.length = N + k2 := by rw [r₁₂.len_eq, hlen1, ← hk2]
  have hlen21 : g₂₁.nodes.length = N + k2 := by rw [a₂₁.len_eq, hlen2]
  have hkind : ∀ i, i < g₁₂.nodes.length → g₁₂.kindOf i = g₂₁.kindOf i := by
    intro i hi
    rw [hlen12] at hi
    by_cases hlt : i < N
    · rw [r₁₂.kind_old i (by rw [hlen1]; exact hlt), a₁.kind_eq i]
      rw [a₂₁.kind_eq i, r₂.kind_old i hlt]
      by_cases h1 : i = u₁ ∨ i = v₁ <;> by_cases h2 : i = u₂ ∨ i = v₂ <;> simp [h1, h2]
    · have hge := Nat.le_of_not_lt hlt
      have hd := Nat.sub_lt_left_of_lt_add hge hi
      let j : Fin k2 := ⟨i - N, hd⟩
      have heq : i = N + j.val := (Nat.add_sub_of_le hge).symm
      have hne1 : ¬ (N + j.val = u₁ ∨ N + j.val = v₁) := by
        rintro (h' | h')
        · exact Nat.not_lt.mpr (Nat.le_add_right N j.val) (by rw [h']; exact hu₁)
        · exact Nat.not_lt.mpr (Nat.le_add_right N j.val) (by rw [h']; exact hv₁)
      rw [heq, a₂₁.kind_eq, if_neg hne1, r₂.kind_new j]
      have h12 := r₁₂.kind_new ⟨j.val, hk2 ▸ j.isLt⟩
      rw [hlen1, hnk2 j] at h12; exact h12
  have hφ_eq : ∀ x, r₁₂.φ x = r₂.φ x := by
    intro x
    by_cases hb : ∃ j : Fin k2, x = r₂.boundary j
    · rcases hb with ⟨j, rfl⟩
      rw [r₂.φ_boundary j, ← hbnd2 j, r₁₂.φ_boundary ⟨j.val, hk2 ▸ j.isLt⟩, hlen1]
    · push Not at hb
      rw [r₂.φ_other x hb]
      exact r₁₂.φ_other x (fun j₂ => by rw [hbnd2 ⟨j₂.val, hk2.symm ▸ j₂.isLt⟩]; exact hb _)
  have hψ_eq : ∀ y, r₁₂.ψ y = r₂.ψ y := by
    intro y
    by_cases hn : ∃ j : Fin k2, y = ⟨N + j.val, .prin⟩
    · rcases hn with ⟨j, rfl⟩
      rw [r₂.ψ_new j, ← hbnd2 j]
      have h12 := r₁₂.ψ_new ⟨j.val, hk2 ▸ j.isLt⟩
      rw [hlen1] at h12; exact h12
    · push Not at hn
      rw [r₂.ψ_other y hn]
      exact r₁₂.ψ_other y (fun j₂ => by rw [hlen1]; exact hn ⟨j₂.val, Nat.lt_of_lt_of_eq j₂.isLt hk2.symm⟩)
  have hI1_ne_bnd : ∀ z, inQuad a₁.p1 a₁.p2 a₁.q1 a₁.q2 z = true → ∀ j : Fin k2, z ≠ r₂.boundary j := by
    intro z hz j heq
    simp only [inQuad, Bool.or_eq_true, beq_iff_eq] at hz
    have hzn : z.node = u₁ ∨ z.node = v₁ := by
      rcases hz with ((rfl | rfl) | rfl) | rfl
      · exact Or.inl a₁.p1_node
      · exact Or.inl a₁.p2_node
      · exact Or.inr a₁.q1_node
      · exact Or.inr a₁.q2_node
    rcases hzn with h1 | h1 <;> rcases r₂.boundary_node j with h2 | h2
    · exact hdisj.1 (by rw [← h1, ← h2, heq])
    · exact hdisj.2.1 (by rw [← h1, ← h2, heq])
    · exact hdisj.2.2.1 (by rw [← h1, ← h2, heq])
    · exact hdisj.2.2.2 (by rw [← h1, ← h2, heq])
  have hφ_I1 : ∀ z, inQuad a₁.p1 a₁.p2 a₁.q1 a₁.q2 z = true → r₂.φ z = z :=
    fun z hz => r₂.φ_other z (hI1_ne_bnd z hz)
  have hφ_in_iff : ∀ z, g.Active z →
      inQuad a₁.p1 a₁.p2 a₁.q1 a₁.q2 (r₂.φ z) = inQuad a₁.p1 a₁.p2 a₁.q1 a₁.q2 z := by
    intro z _
    by_cases hz : inQuad a₁.p1 a₁.p2 a₁.q1 a₁.q2 z = true
    · rw [hφ_I1 z hz]
    · have hzf : inQuad a₁.p1 a₁.p2 a₁.q1 a₁.q2 z = false := Bool.eq_false_iff.mpr hz
      rw [hzf]
      by_cases hb : ∃ j : Fin k2, z = r₂.boundary j
      · rcases hb with ⟨j, rfl⟩
        rw [r₂.φ_boundary j]
        have h1 : (⟨N + j.val, .prin⟩ : Endpoint) ≠ a₁.p1 := fun h' => by have hnd := congrArg Endpoint.node h'; dsimp only at hnd; exact Nat.not_lt.mpr (Nat.le_add_right N j.val) (by rw [hnd]; exact a₁.hp1.1)
        have h2 : (⟨N + j.val, .prin⟩ : Endpoint) ≠ a₁.p2 := fun h' => by have hnd := congrArg Endpoint.node h'; dsimp only at hnd; exact Nat.not_lt.mpr (Nat.le_add_right N j.val) (by rw [hnd]; exact a₁.hp2.1)
        have h3 : (⟨N + j.val, .prin⟩ : Endpoint) ≠ a₁.q1 := fun h' => by have hnd := congrArg Endpoint.node h'; dsimp only at hnd; exact Nat.not_lt.mpr (Nat.le_add_right N j.val) (by rw [hnd]; exact a₁.hq1.1)
        have h4 : (⟨N + j.val, .prin⟩ : Endpoint) ≠ a₁.q2 := fun h' => by have hnd := congrArg Endpoint.node h'; dsimp only at hnd; exact Nat.not_lt.mpr (Nat.le_add_right N j.val) (by rw [hnd]; exact a₁.hq2.1)
        simp [inQuad, N, h1, h2, h3, h4]
      · push Not at hb; rw [r₂.φ_other z hb, hzf]
  -- `S2 := {x | g.Active x ∧ x ≠ ⟨u₂, .prin⟩ ∧ x ≠ ⟨v₂, .prin⟩}` is preserved by `g.get` and `pairInv` on `I₁`,
  -- and `g₂.get (r₂.φ x) = r₂.φ (g.get x)` for all `x ∈ S2`!
  let S2 (x : Endpoint) : Prop := g.Active x ∧ x ≠ ⟨u₂, .prin⟩ ∧ x ≠ ⟨v₂, .prin⟩
  have hS2_get : ∀ x, S2 x → S2 (g.get x) := by
    intro x ⟨hxA, hxu, hxv⟩
    have hnp := h.aux_ne_prin huv₂ hu₂A hv₂A hxA hxu hxv
    exact ⟨h.target_active x hxA, hnp.1, hnp.2⟩
  have hS2_τ : ∀ x, S2 x → inQuad a₁.p1 a₁.p2 a₁.q1 a₁.q2 x = true → S2 (pairInv a₁.p1 a₁.p2 a₁.q1 a₁.q2 x) := by
    intro x _ hin
    simp only [inQuad, Bool.or_eq_true, beq_iff_eq] at hin
    have hI_S2 : ∀ w, (w = a₁.p1 ∨ w = a₁.p2 ∨ w = a₁.q1 ∨ w = a₁.q2) → S2 w := by
      rintro w (rfl | rfl | rfl | rfl)
      · exact ⟨a₁.hp1, fun h' => hdisj.1 (a₁.p1_node.symm.trans (congrArg Endpoint.node h')), fun h' => hdisj.2.1 (a₁.p1_node.symm.trans (congrArg Endpoint.node h'))⟩
      · exact ⟨a₁.hp2, fun h' => hdisj.1 (a₁.p2_node.symm.trans (congrArg Endpoint.node h')), fun h' => hdisj.2.1 (a₁.p2_node.symm.trans (congrArg Endpoint.node h'))⟩
      · exact ⟨a₁.hq1, fun h' => hdisj.2.2.1 (a₁.q1_node.symm.trans (congrArg Endpoint.node h')), fun h' => hdisj.2.2.2 (a₁.q1_node.symm.trans (congrArg Endpoint.node h'))⟩
      · exact ⟨a₁.hq2, fun h' => hdisj.2.2.1 (a₁.q2_node.symm.trans (congrArg Endpoint.node h')), fun h' => hdisj.2.2.2 (a₁.q2_node.symm.trans (congrArg Endpoint.node h'))⟩
    rcases hin with ((rfl | rfl) | rfl) | rfl
    · simp only [pairInv, ↓reduceIte]; exact hI_S2 _ (Or.inr (Or.inr (Or.inl rfl)))
    · simp only [pairInv, a₁.h12.symm, a₁.h2q1, ↓reduceIte]; exact hI_S2 _ (Or.inr (Or.inr (Or.inr rfl)))
    · simp only [pairInv, a₁.h1q1.symm, ↓reduceIte]; exact hI_S2 _ (Or.inl rfl)
    · simp only [pairInv, a₁.h1q2.symm, a₁.hq12.symm, a₁.h2q2.symm, ↓reduceIte]; exact hI_S2 _ (Or.inr (Or.inl rfl))
  have hS2_g2 : ∀ x, S2 x → g₂.get (r₂.φ x) = r₂.φ (g.get x) := by
    intro x ⟨hxA, hxu, hxv⟩
    by_cases hb : ∃ j : Fin k2, x = r₂.boundary j
    · rcases hb with ⟨j, rfl⟩
      rw [r₂.φ_boundary j]
      have hact2 : g₂.Active ⟨N + j.val, .prin⟩ :=
        ⟨by rw [hlen2]; exact Nat.add_lt_add_left j.isLt N, by
          rw [r₂.kind_new j]
          cases hk' : r₂.newKind j with
          | dead => exact absurd hk' (r₂.newKind_ne_dead j)
          | root => exact absurd hk' (r₂.newKind_ne_root j)
          | lam | app | fan | era => rfl⟩
      rw [r₂.get_ext _ hact2 (Or.inr rfl), r₂.ψ_new j]
    · push Not at hb
      rw [r₂.φ_other x hb]
      have hne2 : x.node ≠ u₂ ∧ x.node ≠ v₂ := by
        constructor
        · intro h'; rcases r₂.boundary_cover x hxA (Or.inl h') hxu hxv with ⟨j, hj⟩; exact hb j hj.symm
        · intro h'; rcases r₂.boundary_cover x hxA (Or.inr h') hxu hxv with ⟨j, hj⟩; exact hb j hj.symm
      have hact2 : g₂.Active x :=
        ⟨by rw [hlen2]; exact Nat.lt_of_lt_of_le hxA.1 (Nat.le_add_right _ _),
         by rw [r₂.kind_old x.node hxA.1]; simp [hne2.1, hne2.2, hxA.2]⟩
      rw [r₂.get_ext x hact2 (Or.inl hxA.1)]
      have hψx : r₂.ψ x = x := r₂.ψ_other x (fun j h' => by
        have hnd := congrArg Endpoint.node h'; dsimp only at hnd
        exact Nat.not_lt.mpr (Nat.le_add_right N j.val) (by rw [← hnd]; exact hxA.1))
      rw [hψx]
  exact NetIso.ofId (by rw [hlen12, hlen21]) hkind (fun e he12 => by
    have he21 : g₂₁.Active e := ⟨by rw [hlen21, ← hlen12]; exact he12.1, by rw [← hkind e.node he12.1]; exact he12.2⟩
    rw [a₂₁.get_eq e he21, hp1, hp2, hq1, hq2]
    by_cases hlt : e.node < N
    · -- Old endpoint outside `{u₁, v₁, u₂, v₂}`
      have hne1 : e.node ≠ u₁ ∧ e.node ≠ v₁ := by
        rcases (a₂₁.active_iff e).mp he21 with ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
      have hne2 : e.node ≠ u₂ ∧ e.node ≠ v₂ := by
        have hp := he12.2; rw [r₁₂.kind_old e.node (by rw [hlen1]; exact hlt)] at hp
        constructor
        · intro h'; simp [h', NodeKind.hasPort] at hp
        · intro h'; simp [h', NodeKind.hasPort] at hp
      have heA : g.Active e := by
        have hp := he12.2; rw [r₁₂.kind_old e.node (by rw [hlen1]; exact hlt), a₁.kind_eq e.node] at hp
        simp [hne1.1, hne1.2, hne2.1, hne2.2] at hp; exact ⟨hlt, hp⟩
      have he1A : g₁.Active e := (a₁.active_iff e).mpr ⟨hne1.1, hne1.2, heA⟩
      have hψ12 : r₁₂.ψ e = e := r₁₂.ψ_other e (fun j h' => by
        have hnd := congrArg Endpoint.node h'; dsimp only at hnd; rw [hlen1] at hnd
        exact Nat.not_lt.mpr (Nat.le_add_right N j.val) (by rw [← hnd]; exact hlt))
      rw [r₁₂.get_ext e he12 (Or.inl (by rw [hlen1]; exact hlt)), hψ12, hφ_eq, a₁.get_eq e he1A]
      have hφe : r₂.φ e = e := r₂.φ_other e (fun j h' => by
        rcases r₂.boundary_node j with h2 | h2
        · exact hne2.1 (by rw [h', h2])
        · exact hne2.2 (by rw [h', h2]))
      have hS2e : S2 e := ⟨heA, fun h' => hne2.1 (congrArg Endpoint.node h'), fun h' => hne2.2 (congrArg Endpoint.node h')⟩
      have hcomm := follow_map_on (f := r₂.φ) (P := S2) hS2_get hS2_τ hS2_g2
        (fun x hx => hφ_in_iff x hx.1) (fun x _ hin => by rw [hφ_I1 x hin, hφ_I1 _ (by
          simp only [inQuad, Bool.or_eq_true, beq_iff_eq] at hin ⊢
          rcases hin with ((rfl | rfl) | rfl) | rfl <;>
            simp [pairInv, a₁.h12.symm, a₁.h1q1.symm, a₁.h1q2.symm, a₁.h2q1, a₁.h2q2.symm, a₁.hq12.symm])])
        2 e hS2e
      rw [hφe] at hcomm; exact hcomm.symm
    · -- New node `N + j`
      have hge := Nat.le_of_not_lt hlt
      have hd : e.node - N < k2 := Nat.sub_lt_left_of_lt_add hge (hlen12 ▸ he12.1)
      let j : Fin k2 := ⟨e.node - N, hd⟩
      have he_eq : e.node = N + j.val := (Nat.add_sub_of_le hge).symm
      cases hp : e.port with
      | prin =>
        have he_ep : e = ⟨N + j.val, .prin⟩ := by cases e; dsimp only at he_eq hp; rw [he_eq, hp]
        rw [r₁₂.get_ext e he12 (Or.inr hp), hφ_eq, hψ_eq, he_ep, r₂.ψ_new j]
        have hb1A : g₁.Active (r₂.boundary j) := by
          have hbA := r₂.boundary_active j
          refine (a₁.active_iff _).mpr ⟨?_, ?_, hbA⟩
          · intro h'; rcases r₂.boundary_node j with hb | hb <;> rw [hb] at h'
            · exact hdisj.1 h'.symm
            · exact hdisj.2.1 h'.symm
          · intro h'; rcases r₂.boundary_node j with hb | hb <;> rw [hb] at h'
            · exact hdisj.2.2.1 h'.symm
            · exact hdisj.2.2.2 h'.symm
        rw [a₁.get_eq _ hb1A]
        have hS2b : S2 (r₂.boundary j) :=
          ⟨r₂.boundary_active j,
           fun h' => r₂.boundary_ne_prin j (congrArg Endpoint.port h'),
           fun h' => r₂.boundary_ne_prin j (congrArg Endpoint.port h')⟩
        have hcomm := follow_map_on (f := r₂.φ) (P := S2) hS2_get hS2_τ hS2_g2
          (fun x hx => hφ_in_iff x hx.1) (fun x _ hin => by rw [hφ_I1 x hin, hφ_I1 _ (by
            simp only [inQuad, Bool.or_eq_true, beq_iff_eq] at hin ⊢
            rcases hin with ((rfl | rfl) | rfl) | rfl <;>
              simp [pairInv, a₁.h12.symm, a₁.h1q1.symm, a₁.h1q2.symm, a₁.h2q1, a₁.h2q2.symm, a₁.hq12.symm])])
          2 (r₂.boundary j) hS2b
        rw [r₂.φ_boundary j] at hcomm
        exact hcomm.symm
      | aux1 | aux2 =>
        have hnp : e.port ≠ .prin := by rw [hp]; decide
        have hport2 : (r₂.newKind j).hasPort e.port = true := by
          have := he12.2; rw [he_eq] at this
          have h12 := r₁₂.kind_new ⟨j.val, hk2 ▸ j.isLt⟩; rw [hlen1, hnk2 j] at h12
          rw [h12] at this; exact this
        have hport12 : (r₁₂.newKind ⟨j.val, hk2 ▸ j.isLt⟩).hasPort e.port = true := by
          rw [hnk2 j]; exact hport2
        rcases r₂.int_spec j e.port hnp hport2 with ⟨j₂', p₂', hi2, _, _, hget2⟩
        rcases r₁₂.int_spec ⟨j.val, hk2 ▸ j.isLt⟩ e.port hnp hport12 with ⟨j₁', p₁', hi1, _, _, hget1⟩
        have hmap := hint2 j e.port
        rw [hi1, hi2] at hmap
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
        rcases hmap with ⟨hj_eq, hp_eq⟩
        rw [hlen1] at hget1
        have he_mk : e = ⟨N + j.val, e.port⟩ := by cases e; dsimp only at he_eq; rw [he_eq]
        rw [he_mk, hget1]
        unfold follow; dsimp only
        rw [hget2]
        have hnotIn : inQuad a₁.p1 a₁.p2 a₁.q1 a₁.q2 ⟨g.nodes.length + j₂'.val, p₂'⟩ = false := by
          have h1 : (⟨g.nodes.length + j₂'.val, p₂'⟩ : Endpoint) ≠ a₁.p1 := fun h' => by have hnd := congrArg Endpoint.node h'; dsimp only at hnd; exact Nat.not_lt.mpr (Nat.le_add_right _ _) (by rw [hnd]; exact a₁.hp1.1)
          have h2 : (⟨g.nodes.length + j₂'.val, p₂'⟩ : Endpoint) ≠ a₁.p2 := fun h' => by have hnd := congrArg Endpoint.node h'; dsimp only at hnd; exact Nat.not_lt.mpr (Nat.le_add_right _ _) (by rw [hnd]; exact a₁.hp2.1)
          have h3 : (⟨g.nodes.length + j₂'.val, p₂'⟩ : Endpoint) ≠ a₁.q1 := fun h' => by have hnd := congrArg Endpoint.node h'; dsimp only at hnd; exact Nat.not_lt.mpr (Nat.le_add_right _ _) (by rw [hnd]; exact a₁.hq1.1)
          have h4 : (⟨g.nodes.length + j₂'.val, p₂'⟩ : Endpoint) ≠ a₁.q2 := fun h' => by have hnd := congrArg Endpoint.node h'; dsimp only at hnd; exact Nat.not_lt.mpr (Nat.le_add_right _ _) (by rw [hnd]; exact a₁.hq2.1)
          simp [inQuad, N, h1, h2, h3, h4]
        simp [hnotIn, hj_eq, hp_eq, N])

/-- Case 3 of 1-step diamond: `Annih × Annih` commutes with identity node IDs (`NetIso.ofId`). -/
def commute_annih_annih {g g₁ g₂ g₁₂ g₂₁ : Net} {u₁ v₁ u₂ v₂ : NodeId}
    (h : g.WellFormed) (h₁ : g₁.WellFormed) (h₂ : g₂.WellFormed)
    (h₁₂ : g₁₂.WellFormed) (h₂₁ : g₂₁.WellFormed)
    (hdisj : u₁ ≠ u₂ ∧ u₁ ≠ v₂ ∧ v₁ ≠ u₂ ∧ v₁ ≠ v₂)
    (a₁ : AnnihSpec g g₁ u₁ v₁) (a₂₁ : AnnihSpec g₂ g₂₁ u₁ v₁)
    (hp1 : a₂₁.p1 = a₁.p1) (hp2 : a₂₁.p2 = a₁.p2) (hq1 : a₂₁.q1 = a₁.q1) (hq2 : a₂₁.q2 = a₁.q2)
    (a₂ : AnnihSpec g g₂ u₂ v₂) (a₁₂ : AnnihSpec g₁ g₁₂ u₂ v₂)
    (hr1 : a₁₂.p1 = a₂.p1) (hr2 : a₁₂.p2 = a₂.p2) (hs1 : a₁₂.q1 = a₂.q1) (hs2 : a₁₂.q2 = a₂.q2) :
    NetIso g₁₂ g₂₁ := by
  let in₁ := inQuad a₁.p1 a₁.p2 a₁.q1 a₁.q2
  let in₂ := inQuad a₂.p1 a₂.p2 a₂.q1 a₂.q2
  let τ₁ := pairInv a₁.p1 a₁.p2 a₁.q1 a₁.q2
  let τ₂ := pairInv a₂.p1 a₂.p2 a₂.q1 a₂.q2
  have hdisj_in : ∀ z, in₁ z = true → in₂ z = false := by
    intro z hz
    simp only [in₁, inQuad, Bool.or_eq_true, beq_iff_eq] at hz
    have hzn : z.node = u₁ ∨ z.node = v₁ := by
      rcases hz with ((rfl | rfl) | rfl) | rfl
      · exact Or.inl a₁.p1_node
      · exact Or.inl a₁.p2_node
      · exact Or.inr a₁.q1_node
      · exact Or.inr a₁.q2_node
    have h1 : z ≠ a₂.p1 := fun h' => by rcases hzn with h | h <;> rw [h', a₂.p1_node] at h <;> first | exact hdisj.1 h.symm | exact hdisj.2.2.1 h.symm
    have h2 : z ≠ a₂.p2 := fun h' => by rcases hzn with h | h <;> rw [h', a₂.p2_node] at h <;> first | exact hdisj.1 h.symm | exact hdisj.2.2.1 h.symm
    have h3 : z ≠ a₂.q1 := fun h' => by rcases hzn with h | h <;> rw [h', a₂.q1_node] at h <;> first | exact hdisj.2.1 h.symm | exact hdisj.2.2.2 h.symm
    have h4 : z ≠ a₂.q2 := fun h' => by rcases hzn with h | h <;> rw [h', a₂.q2_node] at h <;> first | exact hdisj.2.1 h.symm | exact hdisj.2.2.2 h.symm
    simp [in₂, inQuad, h1, h2, h3, h4]
  have hdisj_in' : ∀ z, in₂ z = true → in₁ z = false := fun z hz => by
    cases h1 : in₁ z
    · rfl
    · exact absurd hz (by rw [hdisj_in z h1]; decide)
  have hτ1_in1 : ∀ y, in₁ y = true → in₂ (τ₁ y) = false := fun y hy => by
    apply hdisj_in
    simp only [in₁, inQuad, Bool.or_eq_true, beq_iff_eq] at hy ⊢
    rcases hy with ((rfl | rfl) | rfl) | rfl <;>
      simp [τ₁, pairInv, a₁.h12.symm, a₁.h1q1.symm, a₁.h1q2.symm, a₁.h2q1, a₁.h2q2.symm, a₁.hq12.symm]
  have hτ2_in2 : ∀ y, in₂ y = true → in₁ (τ₂ y) = false := fun y hy => by
    apply hdisj_in'
    simp only [in₂, inQuad, Bool.or_eq_true, beq_iff_eq] at hy ⊢
    rcases hy with ((rfl | rfl) | rfl) | rfl <;>
      simp [τ₂, pairInv, a₂.h12.symm, a₂.h1q1.symm, a₂.h1q2.symm, a₂.h2q1, a₂.h2q2.symm, a₂.hq12.symm]
  -- Helper: `g₁.Active z → in₁ (g₁.get z) = false` (since `h₁.target_active` gives `node ≠ u₁, v₁`).
  have hexit1 : ∀ z, g₁.Active z → in₁ (follow g.get in₁ τ₁ 2 z) = false := by
    intro z hz
    rw [← a₁.get_eq z hz]
    have ht := (a₁.active_iff _).mp (h₁.target_active z hz)
    have h1 : g₁.get z ≠ a₁.p1 := fun h' => ht.1 (by rw [h', a₁.p1_node])
    have h2 : g₁.get z ≠ a₁.p2 := fun h' => ht.1 (by rw [h', a₁.p2_node])
    have h3 : g₁.get z ≠ a₁.q1 := fun h' => ht.2.1 (by rw [h', a₁.q1_node])
    have h4 : g₁.get z ≠ a₁.q2 := fun h' => ht.2.1 (by rw [h', a₁.q2_node])
    simp [in₁, inQuad, h1, h2, h3, h4]
  have hexit2 : ∀ z, g₂.Active z → in₂ (follow g.get in₂ τ₂ 2 z) = false := by
    intro z hz
    rw [← a₂.get_eq z hz]
    have ht := (a₂.active_iff _).mp (h₂.target_active z hz)
    have h1 : g₂.get z ≠ a₂.p1 := fun h' => ht.1 (by rw [h', a₂.p1_node])
    have h2 : g₂.get z ≠ a₂.p2 := fun h' => ht.1 (by rw [h', a₂.p2_node])
    have h3 : g₂.get z ≠ a₂.q1 := fun h' => ht.2.1 (by rw [h', a₂.q1_node])
    have h4 : g₂.get z ≠ a₂.q2 := fun h' => ht.2.1 (by rw [h', a₂.q2_node])
    simp [in₂, inQuad, h1, h2, h3, h4]
  -- Relate `follow g₁.get in₂ τ₂ 2 e` to `follow (follow g.get in₁ τ₁ 2) in₂ τ₂ 2 e`!
  have hfollow_g1_eq : ∀ fuel z, g₁.Active z →
      follow g₁.get in₂ τ₂ fuel z = follow (follow g.get in₁ τ₁ 2) in₂ τ₂ fuel z := by
    intro fuel
    induction fuel with
    | zero => intro z hz; exact a₁.get_eq z hz
    | succ n ih =>
      intro z hz
      rw [follow, follow]
      rw [a₁.get_eq z hz]
      cases hin2 : in₂ (follow g.get in₁ τ₁ 2 z)
      · simp [in₁, τ₁]
      · simp only [↓reduceIte]
        have hτ2A : g₁.Active (τ₂ (follow g.get in₁ τ₁ 2 z)) := by
          simp only [in₂, inQuad, Bool.or_eq_true, beq_iff_eq] at hin2
          have hI2_A : ∀ w, (w = a₂.p1 ∨ w = a₂.p2 ∨ w = a₂.q1 ∨ w = a₂.q2) → g₁.Active w := by
            rintro w (rfl | rfl | rfl | rfl)
            · exact hr1 ▸ a₁₂.hp1
            · exact hr2 ▸ a₁₂.hp2
            · exact hs1 ▸ a₁₂.hq1
            · exact hs2 ▸ a₁₂.hq2
          rcases hin2 with ((h' | h') | h') | h'
          · rw [h']; simp only [τ₂, pairInv, ↓reduceIte]; exact hI2_A _ (Or.inr (Or.inr (Or.inl rfl)))
          · rw [h']; simp only [τ₂, pairInv, a₂.h12.symm, a₂.h2q1, ↓reduceIte]; exact hI2_A _ (Or.inr (Or.inr (Or.inr rfl)))
          · rw [h']; simp only [τ₂, pairInv, a₂.h1q1.symm, ↓reduceIte]; exact hI2_A _ (Or.inl rfl)
          · rw [h']; simp only [τ₂, pairInv, a₂.h1q2.symm, a₂.hq12.symm, a₂.h2q2.symm, ↓reduceIte]; exact hI2_A _ (Or.inr (Or.inl rfl))
        exact ih _ hτ2A
  have hfollow_g2_eq : ∀ fuel z, g₂.Active z →
      follow g₂.get in₁ τ₁ fuel z = follow (follow g.get in₂ τ₂ 2) in₁ τ₁ fuel z := by
    intro fuel
    induction fuel with
    | zero => intro z hz; exact a₂.get_eq z hz
    | succ n ih =>
      intro z hz
      rw [follow, follow]
      rw [a₂.get_eq z hz]
      cases hin1 : in₁ (follow g.get in₂ τ₂ 2 z)
      · simp [in₂, τ₂]
      · simp only [↓reduceIte]
        have hτ1A : g₂.Active (τ₁ (follow g.get in₂ τ₂ 2 z)) := by
          simp only [in₁, inQuad, Bool.or_eq_true, beq_iff_eq] at hin1
          have hI1_A : ∀ w, (w = a₁.p1 ∨ w = a₁.p2 ∨ w = a₁.q1 ∨ w = a₁.q2) → g₂.Active w := by
            rintro w (rfl | rfl | rfl | rfl)
            · exact hp1 ▸ a₂₁.hp1
            · exact hp2 ▸ a₂₁.hp2
            · exact hq1 ▸ a₂₁.hq1
            · exact hq2 ▸ a₂₁.hq2
          rcases hin1 with ((h' | h') | h') | h'
          · rw [h']; simp only [τ₁, pairInv, ↓reduceIte]; exact hI1_A _ (Or.inr (Or.inr (Or.inl rfl)))
          · rw [h']; simp only [τ₁, pairInv, a₁.h12.symm, a₁.h2q1, ↓reduceIte]; exact hI1_A _ (Or.inr (Or.inr (Or.inr rfl)))
          · rw [h']; simp only [τ₁, pairInv, a₁.h1q1.symm, ↓reduceIte]; exact hI1_A _ (Or.inl rfl)
          · rw [h']; simp only [τ₁, pairInv, a₁.h1q2.symm, a₁.hq12.symm, a₁.h2q2.symm, ↓reduceIte]; exact hI1_A _ (Or.inr (Or.inl rfl))
        exact ih _ hτ1A
  -- Now prove `g₁₂.get e = walk₁₂ 9 e` and `g₂₁.get e = walk₂₁ 9 e`, and `walk₁₂ = walk₂₁`!
  have hkind : ∀ i, i < g₁₂.nodes.length → g₁₂.kindOf i = g₂₁.kindOf i := by
    intro i _
    rw [a₁₂.kind_eq i, a₁.kind_eq i, a₂₁.kind_eq i, a₂.kind_eq i]
    by_cases h1 : i = u₁ ∨ i = v₁ <;> by_cases h2 : i = u₂ ∨ i = v₂ <;> simp [h1, h2]
  exact NetIso.ofId (by rw [a₁₂.len_eq, a₁.len_eq, a₂₁.len_eq, a₂.len_eq]) hkind (fun e he12 => by
    have he21 : g₂₁.Active e :=
      ⟨by rw [a₂₁.len_eq, a₂.len_eq, ← a₁.len_eq, ← a₁₂.len_eq]; exact he12.1,
       by rw [← hkind e.node he12.1]; exact he12.2⟩
    rcases (a₁₂.active_iff e).mp he12 with ⟨heu2, hev2, he1A⟩
    rcases (a₂₁.active_iff e).mp he21 with ⟨heu1, hev1, he2A⟩
    rw [a₁₂.get_eq e he12, hr1, hr2, hs1, hs2, hfollow_g1_eq 2 e he1A]
    rw [a₂₁.get_eq e he21, hp1, hp2, hq1, hq2, hfollow_g2_eq 2 e he2A]
    -- Apply `follow_in₁_step` 3 times on both sides (all intermediate points are active in `g₁` / `g₂`!):
    let walk12 := follow g.get (fun w => in₁ w || in₂ w) (fun w => if in₁ w then τ₁ w else τ₂ w)
    let walk21 := follow g.get (fun w => in₂ w || in₁ w) (fun w => if in₂ w then τ₂ w else τ₁ w)
    have hwalk_eq : walk12 = walk21 := by
      have hin_comm : (fun w => in₁ w || in₂ w) = (fun w => in₂ w || in₁ w) := by
        funext w; exact Bool.or_comm _ _
      have hτ_comm : ∀ w, (in₁ w || in₂ w) = true →
          (if in₁ w then τ₁ w else τ₂ w) = (if in₂ w then τ₂ w else τ₁ w) := by
        intro w hw
        cases h1 : in₁ w
        · simp only [h1, Bool.false_or] at hw; simp [h1, hw]
        · simp [h1, hdisj_in w h1]
      -- Prove `walk12 n x = walk21 n x` by induction on `n`
      funext n x
      induction n generalizing x with
      | zero => rfl
      | succ k ih =>
        unfold walk12 walk21 follow; dsimp only
        rw [Bool.or_comm (in₂ (g.get x)) (in₁ (g.get x))]
        cases hor : (in₁ (g.get x) || in₂ (g.get x))
        · simp
        · simp only [↓reduceIte, hτ_comm _ hor]; exact ih _
    have hlhs : follow (follow g.get in₁ τ₁ 2) in₂ τ₂ 2 e = walk12 9 e := by
      have hstep : ∀ m, 6 + 3 ≤ m → walk12 m e = follow (follow g.get in₁ τ₁ 2) in₂ τ₂ 2 e := by
        apply follow_in₁_step hdisj_in (hexit1 e he1A)
        intro m hm
        show (if in₂ (follow g.get in₁ τ₁ 2 e) then walk12 m (τ₂ (follow g.get in₁ τ₁ 2 e))
              else follow g.get in₁ τ₁ 2 e) = follow (follow g.get in₁ τ₁ 2) in₂ τ₂ 2 e
        conv_rhs => rw [follow]
        cases hy1 : in₂ (follow g.get in₁ τ₁ 2 e)
        · simp
        · simp only [↓reduceIte]
          have hz2A : g₁.Active (τ₂ (follow g.get in₁ τ₁ 2 e)) := by
            simp only [in₂, inQuad, Bool.or_eq_true, beq_iff_eq] at hy1
            rcases hy1 with ((h' | h') | h') | h' <;> rw [h']
            · simp only [τ₂, pairInv, ↓reduceIte]; exact hs1 ▸ a₁₂.hq1
            · simp only [τ₂, pairInv, a₂.h12.symm, a₂.h2q1, ↓reduceIte]; exact hs2 ▸ a₁₂.hq2
            · simp only [τ₂, pairInv, a₂.h1q1.symm, ↓reduceIte]; exact hr1 ▸ a₁₂.hp1
            · simp only [τ₂, pairInv, a₂.h1q2.symm, a₂.hq12.symm, a₂.h2q2.symm, ↓reduceIte]; exact hr2 ▸ a₁₂.hp2
          apply follow_in₁_step hdisj_in (hexit1 _ hz2A) _ m (by omega)
          intro m' hm'
          show (if in₂ (follow g.get in₁ τ₁ 2 (τ₂ (follow g.get in₁ τ₁ 2 e))) then
                walk12 m' (τ₂ (follow g.get in₁ τ₁ 2 (τ₂ (follow g.get in₁ τ₁ 2 e))))
                else follow g.get in₁ τ₁ 2 (τ₂ (follow g.get in₁ τ₁ 2 e))) =
              follow (follow g.get in₁ τ₁ 2) in₂ τ₂ 1 (τ₂ (follow g.get in₁ τ₁ 2 e))
          conv_rhs => rw [follow]
          cases hy2 : in₂ (follow g.get in₁ τ₁ 2 (τ₂ (follow g.get in₁ τ₁ 2 e)))
          · simp
          · simp only [↓reduceIte]
            have hz3A : g₁.Active (τ₂ (follow g.get in₁ τ₁ 2 (τ₂ (follow g.get in₁ τ₁ 2 e)))) := by
              simp only [in₂, inQuad, Bool.or_eq_true, beq_iff_eq] at hy2
              rcases hy2 with ((h' | h') | h') | h' <;> rw [h']
              · simp only [τ₂, pairInv, ↓reduceIte]; exact hs1 ▸ a₁₂.hq1
              · simp only [τ₂, pairInv, a₂.h12.symm, a₂.h2q1, ↓reduceIte]; exact hs2 ▸ a₁₂.hq2
              · simp only [τ₂, pairInv, a₂.h1q1.symm, ↓reduceIte]; exact hr1 ▸ a₁₂.hp1
              · simp only [τ₂, pairInv, a₂.h1q2.symm, a₂.hq12.symm, a₂.h2q2.symm, ↓reduceIte]; exact hr2 ▸ a₁₂.hp2
            have hy3 : in₂ (follow g.get in₁ τ₁ 2 (τ₂ (follow g.get in₁ τ₁ 2 (τ₂ (follow g.get in₁ τ₁ 2 e))))) = false := by
              have ht := (a₁₂.active_iff _).mp (h₁₂.target_active e he12)
              have hget12 := a₁₂.get_eq e he12
              rw [hr1, hr2, hs1, hs2, hfollow_g1_eq 2 e he1A] at hget12
              conv_rhs at hget12 => rw [follow]
              simp only [hy1, ↓reduceIte] at hget12
              conv_rhs at hget12 => rw [follow]
              simp only [hy2, ↓reduceIte] at hget12
              conv_rhs at hget12 => rw [follow]
              rw [← hget12]
              have h1 : g₁₂.get e ≠ a₂.p1 := fun h' => ht.1 (by rw [h', a₂.p1_node])
              have h2 : g₁₂.get e ≠ a₂.p2 := fun h' => ht.1 (by rw [h', a₂.p2_node])
              have h3 : g₁₂.get e ≠ a₂.q1 := fun h' => ht.2.1 (by rw [h', a₂.q1_node])
              have h4 : g₁₂.get e ≠ a₂.q2 := fun h' => ht.2.1 (by rw [h', a₂.q2_node])
              simp [in₂, inQuad, h1, h2, h3, h4]
            apply follow_in₁_step hdisj_in (hexit1 _ hz3A) _ m' (by omega)
            intro _ _
            simp [hy3]; rfl
      exact (hstep 9 (Nat.le_refl 9)).symm
    have hrhs : follow (follow g.get in₂ τ₂ 2) in₁ τ₁ 2 e = walk21 9 e := by
      have hstep : ∀ m, 6 + 3 ≤ m → walk21 m e = follow (follow g.get in₂ τ₂ 2) in₁ τ₁ 2 e := by
        apply follow_in₁_step hdisj_in' (hexit2 e he2A)
        intro m hm
        show (if in₁ (follow g.get in₂ τ₂ 2 e) then walk21 m (τ₁ (follow g.get in₂ τ₂ 2 e))
              else follow g.get in₂ τ₂ 2 e) = follow (follow g.get in₂ τ₂ 2) in₁ τ₁ 2 e
        conv_rhs => rw [follow]
        cases hy1 : in₁ (follow g.get in₂ τ₂ 2 e)
        · simp
        · simp only [↓reduceIte]
          have hz2A : g₂.Active (τ₁ (follow g.get in₂ τ₂ 2 e)) := by
            simp only [in₁, inQuad, Bool.or_eq_true, beq_iff_eq] at hy1
            rcases hy1 with ((h' | h') | h') | h' <;> rw [h']
            · simp only [τ₁, pairInv, ↓reduceIte]; exact hq1 ▸ a₂₁.hq1
            · simp only [τ₁, pairInv, a₁.h12.symm, a₁.h2q1, ↓reduceIte]; exact hq2 ▸ a₂₁.hq2
            · simp only [τ₁, pairInv, a₁.h1q1.symm, ↓reduceIte]; exact hp1 ▸ a₂₁.hp1
            · simp only [τ₁, pairInv, a₁.h1q2.symm, a₁.hq12.symm, a₁.h2q2.symm, ↓reduceIte]; exact hp2 ▸ a₂₁.hp2
          apply follow_in₁_step hdisj_in' (hexit2 _ hz2A) _ m (by omega)
          intro m' hm'
          show (if in₁ (follow g.get in₂ τ₂ 2 (τ₁ (follow g.get in₂ τ₂ 2 e))) then
                walk21 m' (τ₁ (follow g.get in₂ τ₂ 2 (τ₁ (follow g.get in₂ τ₂ 2 e))))
                else follow g.get in₂ τ₂ 2 (τ₁ (follow g.get in₂ τ₂ 2 e))) =
              follow (follow g.get in₂ τ₂ 2) in₁ τ₁ 1 (τ₁ (follow g.get in₂ τ₂ 2 e))
          conv_rhs => rw [follow]
          cases hy2 : in₁ (follow g.get in₂ τ₂ 2 (τ₁ (follow g.get in₂ τ₂ 2 e)))
          · simp
          · simp only [↓reduceIte]
            have hz3A : g₂.Active (τ₁ (follow g.get in₂ τ₂ 2 (τ₁ (follow g.get in₂ τ₂ 2 e)))) := by
              simp only [in₁, inQuad, Bool.or_eq_true, beq_iff_eq] at hy2
              rcases hy2 with ((h' | h') | h') | h' <;> rw [h']
              · simp only [τ₁, pairInv, ↓reduceIte]; exact hq1 ▸ a₂₁.hq1
              · simp only [τ₁, pairInv, a₁.h12.symm, a₁.h2q1, ↓reduceIte]; exact hq2 ▸ a₂₁.hq2
              · simp only [τ₁, pairInv, a₁.h1q1.symm, ↓reduceIte]; exact hp1 ▸ a₂₁.hp1
              · simp only [τ₁, pairInv, a₁.h1q2.symm, a₁.hq12.symm, a₁.h2q2.symm, ↓reduceIte]; exact hp2 ▸ a₂₁.hp2
            have hy3 : in₁ (follow g.get in₂ τ₂ 2 (τ₁ (follow g.get in₂ τ₂ 2 (τ₁ (follow g.get in₂ τ₂ 2 e))))) = false := by
              have ht := (a₂₁.active_iff _).mp (h₂₁.target_active e he21)
              have hget21 := a₂₁.get_eq e he21
              rw [hp1, hp2, hq1, hq2, hfollow_g2_eq 2 e he2A] at hget21
              conv_rhs at hget21 => rw [follow]
              simp only [hy1, ↓reduceIte] at hget21
              conv_rhs at hget21 => rw [follow]
              simp only [hy2, ↓reduceIte] at hget21
              conv_rhs at hget21 => rw [follow]
              rw [← hget21]
              have h1 : g₂₁.get e ≠ a₁.p1 := fun h' => ht.1 (by rw [h', a₁.p1_node])
              have h2 : g₂₁.get e ≠ a₁.p2 := fun h' => ht.1 (by rw [h', a₁.p2_node])
              have h3 : g₂₁.get e ≠ a₁.q1 := fun h' => ht.2.1 (by rw [h', a₁.q1_node])
              have h4 : g₂₁.get e ≠ a₁.q2 := fun h' => ht.2.1 (by rw [h', a₁.q2_node])
              simp [in₁, inQuad, h1, h2, h3, h4]
            apply follow_in₁_step hdisj_in' (hexit2 _ hz3A) _ m' (by omega)
            intro _ _
            simp [hy3]; rfl
      exact (hstep 9 (Nat.le_refl 9)).symm
    rw [hlhs, hrhs, hwalk_eq])

/-- **1-Step Diamond Property (up to `NetIso`)**: any two disjoint active pairs in a well-formed
net commute in 1 step each to isomorphic nets. -/
theorem stepPair_commute {g g₁ g₂ : Net} (h : g.WellFormed) {u₁ v₁ u₂ v₂ : NodeId}
    (h1 : g.isActivePair u₁ v₁ = true) (h2 : g.isActivePair u₂ v₂ = true)
    (hne : ¬ ((u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂)))
    (hstep1 : g.stepPair u₁ v₁ = some g₁) (hstep2 : g.stepPair u₂ v₂ = some g₂) :
    g₁.isActivePair u₂ v₂ = true ∧ g₂.isActivePair u₁ v₁ = true ∧
    ∃ g₁₂ g₂₁, g₁.stepPair u₂ v₂ = some g₁₂ ∧ g₂.stepPair u₁ v₁ = some g₂₁ ∧
      Nonempty (NetIso g₁₂ g₂₁) := by
  have hdisj := activePairs_disjoint h h1 h2 hne
  have hdisj' : u₂ ≠ u₁ ∧ u₂ ≠ v₁ ∧ v₂ ≠ u₁ ∧ v₂ ≠ v₁ :=
    ⟨hdisj.1.symm, hdisj.2.2.1.symm, hdisj.2.1.symm, hdisj.2.2.2.symm⟩
  have ⟨hact12, hku2_eq, hkv2_eq⟩ := isActivePair_step_other h h1 h2 hdisj hstep1
  have ⟨hact21, hku1_eq, hkv1_eq⟩ := isActivePair_step_other h h2 h1 hdisj' hstep2
  have h1WF := stepPair_wellFormed h h1 hstep1
  have h2WF := stepPair_wellFormed h h2 hstep2
  have hsome12 : (g₁.stepPair u₂ v₂).isSome = true := by
    unfold isActivePair at hact12; simp only [Bool.and_eq_true] at hact12; exact hact12.2
  have hsome21 : (g₂.stepPair u₁ v₁).isSome = true := by
    unfold isActivePair at hact21; simp only [Bool.and_eq_true] at hact21; exact hact21.2
  rcases Option.isSome_iff_exists.mp hsome12 with ⟨g₁₂, hstep12⟩
  rcases Option.isSome_iff_exists.mp hsome21 with ⟨g₂₁, hstep21⟩
  have h12WF := stepPair_wellFormed h1WF hact12 hstep12
  have h21WF := stepPair_wellFormed h2WF hact21 hstep21
  -- Extract bounds and principal-port witnesses for both active pairs in `g`:
  have hact_info : ∀ {u v : NodeId} {g' : Net}, g.isActivePair u v = true → g.stepPair u v = some g' →
      u < g.nodes.length ∧ v < g.nodes.length ∧ g.get ⟨u, .prin⟩ = ⟨v, .prin⟩ ∧
      g.Active ⟨u, .prin⟩ ∧ g.Active ⟨v, .prin⟩ := by
    intro u v g' hact hs
    unfold isActivePair at hact
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hact
    have hku : g.kindOf u ≠ .dead := by
      intro hk; unfold stepPair at hs; rw [hk] at hs; cases g.kindOf v <;> simp at hs
    have hkv : g.kindOf v ≠ .dead := by
      intro hk; unfold stepPair at hs; rw [hk] at hs; cases g.kindOf u <;> simp at hs
    have hu_lt := h.active_of_kindOf_ne_dead hku
    have hv_lt := h.active_of_kindOf_ne_dead hkv
    exact ⟨hu_lt, hv_lt, hact.1.1.2,
      ⟨hu_lt, by cases hk : g.kindOf u <;> simp [hk, NodeKind.hasPort] at hku ⊢⟩,
      ⟨hv_lt, by cases hk : g.kindOf v <;> simp [hk, NodeKind.hasPort] at hkv ⊢⟩⟩
  rcases hact_info h1 hstep1 with ⟨hu1, hv1, huv1, hu1A, hv1A⟩
  rcases hact_info h2 hstep2 with ⟨hu2, hv2, huv2, hu2A, hv2A⟩
  refine ⟨hact12, hact21, g₁₂, g₂₁, hstep12, hstep21, ?_⟩
  have sr1 := sameRule_spec h h2WF h1 hact21 hku1_eq hkv1_eq hstep1 hstep21
  have sr2 := sameRule_spec h h1WF h2 hact12 hku2_eq hkv2_eq hstep2 hstep12
  cases sr1 with
  | relabel r₁ r₂₁ hk1 hnk1 hint1 hbnd1 =>
    cases sr2 with
    | relabel r₂ r₁₂ hk2 hnk2 hint2 hbnd2 =>
      exact ⟨commute_relabel_relabel h h12WF hu1 hv1 hu2 hv2 hdisj
        r₁ r₂₁ hk1 hnk1 hint1 hbnd1 r₂ r₁₂ hk2 hnk2 hint2 hbnd2⟩
    | annih a₂ a₁₂ hp1 hp2 hq1 hq2 =>
      exact ⟨(commute_annih_relabel h hu2 hv2 hu1 hv1 huv1 hu1A hv1A hdisj'
        a₂ a₁₂ hp1 hp2 hq1 hq2 r₁ r₂₁ hk1 hnk1 hint1 hbnd1).symm⟩
  | annih a₁ a₂₁ hp1 hp2 hq1 hq2 =>
    cases sr2 with
    | relabel r₂ r₁₂ hk2 hnk2 hint2 hbnd2 =>
      exact ⟨commute_annih_relabel h hu1 hv1 hu2 hv2 huv2 hu2A hv2A hdisj
        a₁ a₂₁ hp1 hp2 hq1 hq2 r₂ r₁₂ hk2 hnk2 hint2 hbnd2⟩
    | annih a₂ a₁₂ hr1 hr2 hs1 hs2 =>
      exact ⟨commute_annih_annih h h1WF h2WF h12WF h21WF hdisj
        a₁ a₂₁ hp1 hp2 hq1 hq2 a₂ a₁₂ hr1 hr2 hs1 hs2⟩

/-! ### Section 5: Fuel-Free Needed Walk (`FindRedexRel`) and Needed Optimality -/

/-- Fuel-free big-step specification of `findRedexAux`, tracking entered `lam` binders so that
every `.lam.aux1` variable leaf is self-certified to be bound by an enclosing entered `.lam`. -/
inductive FindRedexRel (g : Net) :
    List NodeId → Endpoint → List Bool → Option (NodeId × NodeId) → Prop
  | lam_prin {lams e bs res} :
      g.kindOf e.node = .lam → e.port = .prin →
      FindRedexRel g (e.node :: lams) (g.get ⟨e.node, .aux2⟩) bs res →
      FindRedexRel g lams e bs res
  | lam_var {lams e bs} :
      g.kindOf e.node = .lam → e.port = .aux1 →
      e.node ∈ lams →
      FindRedexRel g lams e bs none
  | app_active {lams e bs} :
      g.kindOf e.node = .app → e.port = .aux1 →
      (g.get ⟨e.node, .prin⟩).port = .prin →
      g.isActivePair e.node (g.get ⟨e.node, .prin⟩).node = true →
      FindRedexRel g lams e bs (some (e.node, (g.get ⟨e.node, .prin⟩).node))
  | app_fn_some {lams e bs p} :
      g.kindOf e.node = .app → e.port = .aux1 →
      ¬ ((g.get ⟨e.node, .prin⟩).port = .prin ∧ g.isActivePair e.node (g.get ⟨e.node, .prin⟩).node = true) →
      FindRedexRel g lams (g.get ⟨e.node, .prin⟩) bs (some p) →
      FindRedexRel g lams e bs (some p)
  | app_fn_none {lams e bs res} :
      g.kindOf e.node = .app → e.port = .aux1 →
      ¬ ((g.get ⟨e.node, .prin⟩).port = .prin ∧ g.isActivePair e.node (g.get ⟨e.node, .prin⟩).node = true) →
      FindRedexRel g lams (g.get ⟨e.node, .prin⟩) bs none →
      FindRedexRel g lams (g.get ⟨e.node, .aux2⟩) bs res →
      FindRedexRel g lams e bs res
  | fan_aux1_active {lams e bs} :
      g.kindOf e.node = .fan → e.port = .aux1 →
      (g.get ⟨e.node, .prin⟩).port = .prin →
      g.isActivePair e.node (g.get ⟨e.node, .prin⟩).node = true →
      FindRedexRel g lams e bs (some (e.node, (g.get ⟨e.node, .prin⟩).node))
  | fan_aux1_step {lams e bs res} :
      g.kindOf e.node = .fan → e.port = .aux1 →
      ¬ ((g.get ⟨e.node, .prin⟩).port = .prin ∧ g.isActivePair e.node (g.get ⟨e.node, .prin⟩).node = true) →
      FindRedexRel g lams (g.get ⟨e.node, .prin⟩) (false :: bs) res →
      FindRedexRel g lams e bs res
  | fan_aux2_active {lams e bs} :
      g.kindOf e.node = .fan → e.port = .aux2 →
      (g.get ⟨e.node, .prin⟩).port = .prin →
      g.isActivePair e.node (g.get ⟨e.node, .prin⟩).node = true →
      FindRedexRel g lams e bs (some (e.node, (g.get ⟨e.node, .prin⟩).node))
  | fan_aux2_step {lams e bs res} :
      g.kindOf e.node = .fan → e.port = .aux2 →
      ¬ ((g.get ⟨e.node, .prin⟩).port = .prin ∧ g.isActivePair e.node (g.get ⟨e.node, .prin⟩).node = true) →
      FindRedexRel g lams (g.get ⟨e.node, .prin⟩) (true :: bs) res →
      FindRedexRel g lams e bs res
  | fan_prin_false {lams e bs res} :
      g.kindOf e.node = .fan → e.port = .prin →
      FindRedexRel g lams (g.get ⟨e.node, .aux1⟩) bs res →
      FindRedexRel g lams e (false :: bs) res
  | fan_prin_true {lams e bs res} :
      g.kindOf e.node = .fan → e.port = .prin →
      FindRedexRel g lams (g.get ⟨e.node, .aux2⟩) bs res →
      FindRedexRel g lams e (true :: bs) res

/-- Depth-indexed version of `FindRedexRel` for bridging to fuel-bounded `findRedexAux`. -/
inductive FindRedexDepth (g : Net) :
    Nat → List NodeId → Endpoint → List Bool → Option (NodeId × NodeId) → Prop
  | lam_prin {d lams e bs res} :
      g.kindOf e.node = .lam → e.port = .prin →
      FindRedexDepth g d (e.node :: lams) (g.get ⟨e.node, .aux2⟩) bs res →
      FindRedexDepth g (d + 1) lams e bs res
  | lam_var {d lams e bs} :
      g.kindOf e.node = .lam → e.port = .aux1 →
      e.node ∈ lams →
      FindRedexDepth g (d + 1) lams e bs none
  | app_active {d lams e bs} :
      g.kindOf e.node = .app → e.port = .aux1 →
      (g.get ⟨e.node, .prin⟩).port = .prin →
      g.isActivePair e.node (g.get ⟨e.node, .prin⟩).node = true →
      FindRedexDepth g (d + 1) lams e bs (some (e.node, (g.get ⟨e.node, .prin⟩).node))
  | app_fn_some {d lams e bs p} :
      g.kindOf e.node = .app → e.port = .aux1 →
      ¬ ((g.get ⟨e.node, .prin⟩).port = .prin ∧ g.isActivePair e.node (g.get ⟨e.node, .prin⟩).node = true) →
      FindRedexDepth g d lams (g.get ⟨e.node, .prin⟩) bs (some p) →
      FindRedexDepth g (d + 1) lams e bs (some p)
  | app_fn_none {d lams e bs res} :
      g.kindOf e.node = .app → e.port = .aux1 →
      ¬ ((g.get ⟨e.node, .prin⟩).port = .prin ∧ g.isActivePair e.node (g.get ⟨e.node, .prin⟩).node = true) →
      FindRedexDepth g d lams (g.get ⟨e.node, .prin⟩) bs none →
      FindRedexDepth g d lams (g.get ⟨e.node, .aux2⟩) bs res →
      FindRedexDepth g (d + 1) lams e bs res
  | fan_aux1_active {d lams e bs} :
      g.kindOf e.node = .fan → e.port = .aux1 →
      (g.get ⟨e.node, .prin⟩).port = .prin →
      g.isActivePair e.node (g.get ⟨e.node, .prin⟩).node = true →
      FindRedexDepth g (d + 1) lams e bs (some (e.node, (g.get ⟨e.node, .prin⟩).node))
  | fan_aux1_step {d lams e bs res} :
      g.kindOf e.node = .fan → e.port = .aux1 →
      ¬ ((g.get ⟨e.node, .prin⟩).port = .prin ∧ g.isActivePair e.node (g.get ⟨e.node, .prin⟩).node = true) →
      FindRedexDepth g d lams (g.get ⟨e.node, .prin⟩) (false :: bs) res →
      FindRedexDepth g (d + 1) lams e bs res
  | fan_aux2_active {d lams e bs} :
      g.kindOf e.node = .fan → e.port = .aux2 →
      (g.get ⟨e.node, .prin⟩).port = .prin →
      g.isActivePair e.node (g.get ⟨e.node, .prin⟩).node = true →
      FindRedexDepth g (d + 1) lams e bs (some (e.node, (g.get ⟨e.node, .prin⟩).node))
  | fan_aux2_step {d lams e bs res} :
      g.kindOf e.node = .fan → e.port = .aux2 →
      ¬ ((g.get ⟨e.node, .prin⟩).port = .prin ∧ g.isActivePair e.node (g.get ⟨e.node, .prin⟩).node = true) →
      FindRedexDepth g d lams (g.get ⟨e.node, .prin⟩) (true :: bs) res →
      FindRedexDepth g (d + 1) lams e bs res
  | fan_prin_false {d lams e bs res} :
      g.kindOf e.node = .fan → e.port = .prin →
      FindRedexDepth g d lams (g.get ⟨e.node, .aux1⟩) bs res →
      FindRedexDepth g (d + 1) lams e (false :: bs) res
  | fan_prin_true {d lams e bs res} :
      g.kindOf e.node = .fan → e.port = .prin →
      FindRedexDepth g d lams (g.get ⟨e.node, .aux2⟩) bs res →
      FindRedexDepth g (d + 1) lams e (true :: bs) res

theorem FindRedexDepth.to_rel {g : Net} {d lams e bs res}
    (h : FindRedexDepth g d lams e bs res) : FindRedexRel g lams e bs res := by
  induction h with
  | lam_prin hk hp _ ih => exact .lam_prin hk hp ih
  | lam_var hk hp hm => exact .lam_var hk hp hm
  | app_active hk hp hpr hact => exact .app_active hk hp hpr hact
  | app_fn_some hk hp hna _ ih => exact .app_fn_some hk hp hna ih
  | app_fn_none hk hp hna _ _ ih1 ih2 => exact .app_fn_none hk hp hna ih1 ih2
  | fan_aux1_active hk hp hpr hact => exact .fan_aux1_active hk hp hpr hact
  | fan_aux1_step hk hp hna _ ih => exact .fan_aux1_step hk hp hna ih
  | fan_aux2_active hk hp hpr hact => exact .fan_aux2_active hk hp hpr hact
  | fan_aux2_step hk hp hna _ ih => exact .fan_aux2_step hk hp hna ih
  | fan_prin_false hk hp _ ih => exact .fan_prin_false hk hp ih
  | fan_prin_true hk hp _ ih => exact .fan_prin_true hk hp ih

theorem FindRedexDepth.to_findRedexAux {g : Net} {d lams e bs res}
    (h : FindRedexDepth g d lams e bs res) :
    ∀ fuel, d ≤ fuel → findRedexAux g fuel e bs = res := by
  induction h with
  | lam_prin hk hp _ ih =>
    intro fuel hle; obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    unfold findRedexAux; rw [hk, hp]; exact ih f (by omega)
  | lam_var hk hp _ =>
    intro fuel hle; obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    unfold findRedexAux; rw [hk, hp]
  | app_active hk hp hpr hact =>
    intro fuel hle; obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    unfold findRedexAux; rw [hk, hp]; simp [hpr, hact]
  | @app_fn_some _ _ e _ _ hk hp hna _ ih =>
    intro fuel hle; obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    unfold findRedexAux; rw [hk, hp]; dsimp only
    have hb : ((g.get ⟨e.node, .prin⟩).port == .prin && g.isActivePair e.node (g.get ⟨e.node, .prin⟩).node) = false := by
      cases h1 : ((g.get ⟨e.node, .prin⟩).port == .prin && g.isActivePair e.node (g.get ⟨e.node, .prin⟩).node)
      · rfl
      · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at h1; exact hna h1
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    rw [ih f (by omega)]
  | @app_fn_none _ _ e _ _ hk hp hna _ _ ih1 ih2 =>
    intro fuel hle; obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    unfold findRedexAux; rw [hk, hp]; dsimp only
    have hb : ((g.get ⟨e.node, .prin⟩).port == .prin && g.isActivePair e.node (g.get ⟨e.node, .prin⟩).node) = false := by
      cases h1 : ((g.get ⟨e.node, .prin⟩).port == .prin && g.isActivePair e.node (g.get ⟨e.node, .prin⟩).node)
      · rfl
      · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at h1; exact hna h1
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    rw [ih1 f (by omega)]; exact ih2 f (by omega)
  | fan_aux1_active hk hp hpr hact =>
    intro fuel hle; obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    unfold findRedexAux; rw [hk, hp]; simp [hpr, hact]
  | @fan_aux1_step _ _ e _ _ hk hp hna _ ih =>
    intro fuel hle; obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    unfold findRedexAux; rw [hk, hp]; dsimp only
    have hb : ((g.get ⟨e.node, .prin⟩).port == .prin && g.isActivePair e.node (g.get ⟨e.node, .prin⟩).node) = false := by
      cases h1 : ((g.get ⟨e.node, .prin⟩).port == .prin && g.isActivePair e.node (g.get ⟨e.node, .prin⟩).node)
      · rfl
      · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at h1; exact hna h1
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    exact ih f (by omega)
  | fan_aux2_active hk hp hpr hact =>
    intro fuel hle; obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    unfold findRedexAux; rw [hk, hp]; simp [hpr, hact]
  | @fan_aux2_step _ _ e _ _ hk hp hna _ ih =>
    intro fuel hle; obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    unfold findRedexAux; rw [hk, hp]; dsimp only
    have hb : ((g.get ⟨e.node, .prin⟩).port == .prin && g.isActivePair e.node (g.get ⟨e.node, .prin⟩).node) = false := by
      cases h1 : ((g.get ⟨e.node, .prin⟩).port == .prin && g.isActivePair e.node (g.get ⟨e.node, .prin⟩).node)
      · rfl
      · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at h1; exact hna h1
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    exact ih f (by omega)
  | fan_prin_false hk hp _ ih =>
    intro fuel hle; obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    unfold findRedexAux; rw [hk, hp]; exact ih f (by omega)
  | fan_prin_true hk hp _ ih =>
    intro fuel hle; obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    unfold findRedexAux; rw [hk, hp]; exact ih f (by omega)

/-- `FindRedexRel` is deterministic. -/
theorem FindRedexRel.det {g : Net} {lams e bs r₁ r₂}
    (h1 : FindRedexRel g lams e bs r₁) (h2 : FindRedexRel g lams e bs r₂) : r₁ = r₂ := by
  induction h1 generalizing r₂ with
  | lam_prin hk hp _ ih =>
    cases h2 with
    | lam_prin _ _ h2' => exact ih h2'
    | lam_var _ hp2 _ => rw [hp] at hp2; cases hp2
    | _ => simp_all
  | lam_var hk hp _ =>
    cases h2 with
    | lam_var _ _ _ => rfl
    | lam_prin _ hp2 _ => rw [hp] at hp2; cases hp2
    | _ => simp_all
  | app_active hk hp hpr hact =>
    cases h2 with
    | app_active _ _ _ _ => rfl
    | app_fn_some _ _ hna _ => exact absurd ⟨hpr, hact⟩ hna
    | app_fn_none _ _ hna _ _ => exact absurd ⟨hpr, hact⟩ hna
    | _ => simp_all
  | app_fn_some hk hp hna _ ih =>
    cases h2 with
    | app_active _ _ hpr hact => exact absurd ⟨hpr, hact⟩ hna
    | app_fn_some _ _ _ h2' => exact ih h2'
    | app_fn_none _ _ _ h2' _ => exact absurd (ih h2') (by simp)
    | _ => simp_all
  | app_fn_none hk hp hna _ _ ih1 ih2 =>
    cases h2 with
    | app_active _ _ hpr hact => exact absurd ⟨hpr, hact⟩ hna
    | app_fn_some _ _ _ h2' => exact absurd (ih1 h2') (by simp)
    | app_fn_none _ _ _ _ h2' => exact ih2 h2'
    | _ => simp_all
  | fan_aux1_active hk hp hpr hact =>
    cases h2 with
    | fan_aux1_active _ _ _ _ => rfl
    | fan_aux1_step _ _ hna _ => exact absurd ⟨hpr, hact⟩ hna
    | _ => simp_all
  | fan_aux1_step hk hp hna _ ih =>
    cases h2 with
    | fan_aux1_active _ _ hpr hact => exact absurd ⟨hpr, hact⟩ hna
    | fan_aux1_step _ _ _ h2' => exact ih h2'
    | _ => simp_all
  | fan_aux2_active hk hp hpr hact =>
    cases h2 with
    | fan_aux2_active _ _ _ _ => rfl
    | fan_aux2_step _ _ hna _ => exact absurd ⟨hpr, hact⟩ hna
    | _ => simp_all
  | fan_aux2_step hk hp hna _ ih =>
    cases h2 with
    | fan_aux2_active _ _ hpr hact => exact absurd ⟨hpr, hact⟩ hna
    | fan_aux2_step _ _ _ h2' => exact ih h2'
    | _ => simp_all
  | fan_prin_false hk hp _ ih =>
    cases h2 with
    | fan_prin_false _ _ h2' => exact ih h2'
    | _ => simp_all
  | fan_prin_true hk hp _ ih =>
    cases h2 with
    | fan_prin_true _ _ h2' => exact ih h2'
    | _ => simp_all

/-- Every pair returned by `FindRedexRel` is an active pair in `g`. -/
theorem FindRedexRel.isActivePair {g : Net} {lams e bs u v}
    (h : FindRedexRel g lams e bs (some (u, v))) : g.isActivePair u v = true := by
  generalize hres : (some (u, v) : Option (NodeId × NodeId)) = r at h
  induction h generalizing u v with
  | app_active _ _ _ hact => cases hres; exact hact
  | fan_aux1_active _ _ _ hact => cases hres; exact hact
  | fan_aux2_active _ _ _ hact => cases hres; exact hact
  | lam_prin _ _ _ ih => exact ih hres
  | app_fn_some _ _ _ _ ih => exact ih hres
  | app_fn_none _ _ _ _ _ _ ih2 => exact ih2 hres
  | fan_aux1_step _ _ _ _ ih => exact ih hres
  | fan_aux2_step _ _ _ _ ih => exact ih hres
  | fan_prin_false _ _ _ ih => exact ih hres
  | fan_prin_true _ _ _ ih => exact ih hres
  | lam_var _ _ _ => cases hres

/-- `FindRedexRel` is invariant under `NetIso`. -/
theorem FindRedexRel.iso {g₁ g₂ : Net} (h₁ : g₁.WellFormed) (h₂ : g₂.WellFormed)
    (iso : NetIso g₁ g₂) {lams e bs res}
    (he : g₁.Active e)
    (hrel : FindRedexRel g₁ lams e bs res) :
    FindRedexRel g₂ (lams.map iso.fwd) (iso.mapEp e) bs
      (res.map fun p => (iso.fwd p.1, iso.fwd p.2)) := by
  induction hrel with
  | @lam_prin _ e _ _ hk hp _ ih =>
    have hke : g₁.kindOf e.node ≠ .dead := by rw [hk]; decide
    have hk2 : g₂.kindOf (iso.mapEp e).node = .lam := by dsimp [NetIso.mapEp]; rw [iso.kind_fwd _ he.1 hke, hk]
    have ha2 : g₁.Active ⟨e.node, .aux2⟩ := ⟨he.1, by simp [hk, NodeKind.hasPort]⟩
    have hget := iso.get_fwd _ ha2
    have hrec := ih (h₁.target_active _ ha2)
    exact FindRedexRel.lam_prin hk2 hp (by simpa [List.map_cons, NetIso.mapEp, hget] using hrec)
  | @lam_var _ e _ hk hp hm =>
    have hke : g₁.kindOf e.node ≠ .dead := by rw [hk]; decide
    have hk2 : g₂.kindOf (iso.mapEp e).node = .lam := by dsimp [NetIso.mapEp]; rw [iso.kind_fwd _ he.1 hke, hk]
    exact .lam_var hk2 hp (List.mem_map_of_mem hm)
  | @app_active _ e _ hk hp hpr hact =>
    have hke : g₁.kindOf e.node ≠ .dead := by rw [hk]; decide
    have hk2 : g₂.kindOf (iso.mapEp e).node = .app := by dsimp [NetIso.mapEp]; rw [iso.kind_fwd _ he.1 hke, hk]
    have hap : g₁.Active ⟨e.node, .prin⟩ := ⟨he.1, by simp [hk, NodeKind.hasPort]⟩
    have hget := iso.get_fwd _ hap
    have hact2 := iso.isActivePair_fwd h₁ hact
    have hpr2 : (g₂.get ⟨(iso.mapEp e).node, .prin⟩).port = .prin := by dsimp [NetIso.mapEp]; rw [hget]; exact hpr
    have hact2' : g₂.isActivePair (iso.mapEp e).node (g₂.get ⟨(iso.mapEp e).node, .prin⟩).node = true := by
      dsimp [NetIso.mapEp]; rw [hget]; exact hact2
    simpa [NetIso.mapEp, hget] using FindRedexRel.app_active hk2 hp hpr2 hact2'
  | @app_fn_some _ e _ _ hk hp hna _ ih =>
    have hke : g₁.kindOf e.node ≠ .dead := by rw [hk]; decide
    have hk2 : g₂.kindOf (iso.mapEp e).node = .app := by dsimp [NetIso.mapEp]; rw [iso.kind_fwd _ he.1 hke, hk]
    have hap : g₁.Active ⟨e.node, .prin⟩ := ⟨he.1, by simp [hk, NodeKind.hasPort]⟩
    have hget := iso.get_fwd _ hap
    have hna2 : ¬ ((g₂.get ⟨(iso.mapEp e).node, .prin⟩).port = .prin ∧
        g₂.isActivePair (iso.mapEp e).node (g₂.get ⟨(iso.mapEp e).node, .prin⟩).node = true) := by
      rintro ⟨hpr2, hact2⟩
      dsimp [NetIso.mapEp] at hpr2 hact2; rw [hget] at hpr2 hact2; dsimp only at hpr2 hact2
      have hact1 := iso.symm.isActivePair_fwd h₂ hact2
      dsimp only [NetIso.symm] at hact1
      have ht := h₁.target_active _ hap
      rw [iso.bwd_fwd _ he.1 hke, iso.bwd_fwd _ ht.1 (NetIso.active_ne_dead ht)] at hact1
      exact hna ⟨hpr2, hact1⟩
    have hrec := ih (h₁.target_active _ hap)
    have hstep := FindRedexRel.app_fn_some hk2 hp hna2 (by simpa [NetIso.mapEp, hget] using hrec)
    simpa [Option.map_some] using hstep
  | @app_fn_none _ e _ _ hk hp hna _ _ ih1 ih2 =>
    have hke : g₁.kindOf e.node ≠ .dead := by rw [hk]; decide
    have hk2 : g₂.kindOf (iso.mapEp e).node = .app := by dsimp [NetIso.mapEp]; rw [iso.kind_fwd _ he.1 hke, hk]
    have hap : g₁.Active ⟨e.node, .prin⟩ := ⟨he.1, by simp [hk, NodeKind.hasPort]⟩
    have ha2 : g₁.Active ⟨e.node, .aux2⟩ := ⟨he.1, by simp [hk, NodeKind.hasPort]⟩
    have hgetp := iso.get_fwd _ hap
    have hget2 := iso.get_fwd _ ha2
    have hna2 : ¬ ((g₂.get ⟨(iso.mapEp e).node, .prin⟩).port = .prin ∧
        g₂.isActivePair (iso.mapEp e).node (g₂.get ⟨(iso.mapEp e).node, .prin⟩).node = true) := by
      rintro ⟨hpr2, hact2⟩
      dsimp [NetIso.mapEp] at hpr2 hact2; rw [hgetp] at hpr2 hact2; dsimp only at hpr2 hact2
      have hact1 := iso.symm.isActivePair_fwd h₂ hact2
      dsimp only [NetIso.symm] at hact1
      have ht := h₁.target_active _ hap
      rw [iso.bwd_fwd _ he.1 hke, iso.bwd_fwd _ ht.1 (NetIso.active_ne_dead ht)] at hact1
      exact hna ⟨hpr2, hact1⟩
    exact FindRedexRel.app_fn_none hk2 hp hna2
      (by simpa [NetIso.mapEp, hgetp] using ih1 (h₁.target_active _ hap))
      (by simpa [NetIso.mapEp, hget2] using ih2 (h₁.target_active _ ha2))
  | @fan_aux1_active _ e _ hk hp hpr hact =>
    have hke : g₁.kindOf e.node ≠ .dead := by rw [hk]; decide
    have hk2 : g₂.kindOf (iso.mapEp e).node = .fan := by dsimp [NetIso.mapEp]; rw [iso.kind_fwd _ he.1 hke, hk]
    have hap : g₁.Active ⟨e.node, .prin⟩ := ⟨he.1, by simp [hk, NodeKind.hasPort]⟩
    have hget := iso.get_fwd _ hap
    have hact2 := iso.isActivePair_fwd h₁ hact
    have hpr2 : (g₂.get ⟨(iso.mapEp e).node, .prin⟩).port = .prin := by dsimp [NetIso.mapEp]; rw [hget]; exact hpr
    have hact2' : g₂.isActivePair (iso.mapEp e).node (g₂.get ⟨(iso.mapEp e).node, .prin⟩).node = true := by
      dsimp [NetIso.mapEp]; rw [hget]; exact hact2
    simpa [NetIso.mapEp, hget] using FindRedexRel.fan_aux1_active hk2 hp hpr2 hact2'
  | @fan_aux1_step _ e _ _ hk hp hna _ ih =>
    have hke : g₁.kindOf e.node ≠ .dead := by rw [hk]; decide
    have hk2 : g₂.kindOf (iso.mapEp e).node = .fan := by dsimp [NetIso.mapEp]; rw [iso.kind_fwd _ he.1 hke, hk]
    have hap : g₁.Active ⟨e.node, .prin⟩ := ⟨he.1, by simp [hk, NodeKind.hasPort]⟩
    have hget := iso.get_fwd _ hap
    have hna2 : ¬ ((g₂.get ⟨(iso.mapEp e).node, .prin⟩).port = .prin ∧
        g₂.isActivePair (iso.mapEp e).node (g₂.get ⟨(iso.mapEp e).node, .prin⟩).node = true) := by
      rintro ⟨hpr2, hact2⟩
      dsimp [NetIso.mapEp] at hpr2 hact2; rw [hget] at hpr2 hact2; dsimp only at hpr2 hact2
      have hact1 := iso.symm.isActivePair_fwd h₂ hact2
      dsimp only [NetIso.symm] at hact1
      have ht := h₁.target_active _ hap
      rw [iso.bwd_fwd _ he.1 hke, iso.bwd_fwd _ ht.1 (NetIso.active_ne_dead ht)] at hact1
      exact hna ⟨hpr2, hact1⟩
    exact FindRedexRel.fan_aux1_step hk2 hp hna2
      (by simpa [NetIso.mapEp, hget] using ih (h₁.target_active _ hap))
  | @fan_aux2_active _ e _ hk hp hpr hact =>
    have hke : g₁.kindOf e.node ≠ .dead := by rw [hk]; decide
    have hk2 : g₂.kindOf (iso.mapEp e).node = .fan := by dsimp [NetIso.mapEp]; rw [iso.kind_fwd _ he.1 hke, hk]
    have hap : g₁.Active ⟨e.node, .prin⟩ := ⟨he.1, by simp [hk, NodeKind.hasPort]⟩
    have hget := iso.get_fwd _ hap
    have hact2 := iso.isActivePair_fwd h₁ hact
    have hpr2 : (g₂.get ⟨(iso.mapEp e).node, .prin⟩).port = .prin := by dsimp [NetIso.mapEp]; rw [hget]; exact hpr
    have hact2' : g₂.isActivePair (iso.mapEp e).node (g₂.get ⟨(iso.mapEp e).node, .prin⟩).node = true := by
      dsimp [NetIso.mapEp]; rw [hget]; exact hact2
    simpa [NetIso.mapEp, hget] using FindRedexRel.fan_aux2_active hk2 hp hpr2 hact2'
  | @fan_aux2_step _ e _ _ hk hp hna _ ih =>
    have hke : g₁.kindOf e.node ≠ .dead := by rw [hk]; decide
    have hk2 : g₂.kindOf (iso.mapEp e).node = .fan := by dsimp [NetIso.mapEp]; rw [iso.kind_fwd _ he.1 hke, hk]
    have hap : g₁.Active ⟨e.node, .prin⟩ := ⟨he.1, by simp [hk, NodeKind.hasPort]⟩
    have hget := iso.get_fwd _ hap
    have hna2 : ¬ ((g₂.get ⟨(iso.mapEp e).node, .prin⟩).port = .prin ∧
        g₂.isActivePair (iso.mapEp e).node (g₂.get ⟨(iso.mapEp e).node, .prin⟩).node = true) := by
      rintro ⟨hpr2, hact2⟩
      dsimp [NetIso.mapEp] at hpr2 hact2; rw [hget] at hpr2 hact2; dsimp only at hpr2 hact2
      have hact1 := iso.symm.isActivePair_fwd h₂ hact2
      dsimp only [NetIso.symm] at hact1
      have ht := h₁.target_active _ hap
      rw [iso.bwd_fwd _ he.1 hke, iso.bwd_fwd _ ht.1 (NetIso.active_ne_dead ht)] at hact1
      exact hna ⟨hpr2, hact1⟩
    exact FindRedexRel.fan_aux2_step hk2 hp hna2
      (by simpa [NetIso.mapEp, hget] using ih (h₁.target_active _ hap))
  | @fan_prin_false _ e _ _ hk hp _ ih =>
    have hke : g₁.kindOf e.node ≠ .dead := by rw [hk]; decide
    have hk2 : g₂.kindOf (iso.mapEp e).node = .fan := by dsimp [NetIso.mapEp]; rw [iso.kind_fwd _ he.1 hke, hk]
    have ha1 : g₁.Active ⟨e.node, .aux1⟩ := ⟨he.1, by simp [hk, NodeKind.hasPort]⟩
    have hget := iso.get_fwd _ ha1
    exact FindRedexRel.fan_prin_false hk2 hp (by simpa [NetIso.mapEp, hget] using ih (h₁.target_active _ ha1))
  | @fan_prin_true _ e _ _ hk hp _ ih =>
    have hke : g₁.kindOf e.node ≠ .dead := by rw [hk]; decide
    have hk2 : g₂.kindOf (iso.mapEp e).node = .fan := by dsimp [NetIso.mapEp]; rw [iso.kind_fwd _ he.1 hke, hk]
    have ha2 : g₁.Active ⟨e.node, .aux2⟩ := ⟨he.1, by simp [hk, NodeKind.hasPort]⟩
    have hget := iso.get_fwd _ ha2
    exact FindRedexRel.fan_prin_true hk2 hp (by simpa [NetIso.mapEp, hget] using ih (h₁.target_active _ ha2))

theorem FindRedexRel.iso_root {g₁ g₂ : Net} (h₁ : g₁.WellFormed) (h₂ : g₂.WellFormed)
    (iso : NetIso g₁ g₂) {res}
    (hrel : FindRedexRel g₁ [] (g₁.get ⟨0, .prin⟩) [] res) :
    FindRedexRel g₂ [] (g₂.get ⟨0, .prin⟩) [] (res.map fun p => (iso.fwd p.1, iso.fwd p.2)) := by
  have hrA : g₁.Active ⟨0, .prin⟩ := ⟨h₁.root_pos, by simp [h₁.root_kind, NodeKind.hasPort]⟩
  have hget := iso.get_fwd ⟨0, .prin⟩ hrA
  rw [iso.root_fwd] at hget
  simpa [NetIso.mapEp, hget] using FindRedexRel.iso h₁ h₂ iso (h₁.target_active _ hrA) hrel

/-- Persistence of `FindRedexRel` under ANY active pair `(p, q)` disjoint from the returned redex.
Every node visited along the walk is untouched by `stepPair p q`, so the exact same derivation
survives verbatim in `g'`. -/
theorem FindRedexRel.step_other {g g' : Net} (h : g.WellFormed) {p q : NodeId}
    (hact : g.isActivePair p q = true) (hstep : g.stepPair p q = some g')
    {lams e bs res}
    (hrel : FindRedexRel g lams e bs res)
    (hlams : ∀ l ∈ lams, l ≠ p ∧ l ≠ q)
    (he : g.Active e)
    (hprin : e.port = .prin → e.node ≠ p ∧ e.node ≠ q)
    (hres : ∀ u v, res = some (u, v) → u ≠ p ∧ u ≠ q ∧ v ≠ p ∧ v ≠ q) :
    (e.node ≠ p ∧ e.node ≠ q) ∧
    FindRedexRel g' lams e bs res ∧
    (res = none → ∀ rbFuel binders, readbackAux g' rbFuel e bs binders = readbackAux g rbFuel e bs binders) := by
  have sp := stepPair_spec h hact hstep
  have hact_uv : g.get ⟨p, .prin⟩ = ⟨q, .prin⟩ ∧ g.get ⟨q, .prin⟩ = ⟨p, .prin⟩ := by
    unfold Net.isActivePair at hact; simp only [Bool.and_eq_true, beq_iff_eq] at hact
    exact ⟨hact.1.1.2, hact.1.2⟩
  have hact_symm : g.isActivePair q p = true := by
    unfold Net.isActivePair at hact ⊢
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hact ⊢
    refine ⟨⟨⟨hact.1.1.1.symm, hact.1.2⟩, hact.1.1.2⟩, ?_⟩
    have hsome := hact.2
    unfold stepPair at hsome ⊢
    cases h1 : g.kindOf p <;> cases h2 : g.kindOf q <;> simp [h1, h2] at hsome ⊢
  -- Helper: if a port `e_out` has `e_out.port ≠ .prin`,
  -- then its target `g.get e_out` cannot have `.port = .prin` and `.node ∈ {p, q}`!
  have haux_target_prin : ∀ {e_out : Endpoint}, g.Active e_out → e_out.port ≠ .prin →
      (g.get e_out).port = .prin → (g.get e_out).node ≠ p ∧ (g.get e_out).node ≠ q := by
    intro e_out heA hnp htp
    constructor
    · intro hp_eq
      have hge : g.get e_out = ⟨p, .prin⟩ := by cases h1 : g.get e_out; simp only [h1] at hp_eq htp; subst hp_eq; subst htp; rfl
      have := h.symm e_out heA; rw [hge, hact_uv.1] at this
      exact hnp (congrArg Endpoint.port this.symm)
    · intro hq_eq
      have hge : g.get e_out = ⟨q, .prin⟩ := by cases h1 : g.get e_out; simp only [h1] at hq_eq htp; subst hq_eq; subst htp; rfl
      have := h.symm e_out heA; rw [hge, hact_uv.2] at this
      exact hnp (congrArg Endpoint.port this.symm)
  -- Helper: if `e.node` is NOT active with `g.get ⟨e.node, .prin⟩`, then `e.node ∉ {p, q}` AND
  -- if `(g.get ⟨e.node, .prin⟩).port = .prin`, then its node is ALSO `∉ {p, q}`!
  have hna_disj : ∀ {nd : NodeId}, g.Active ⟨nd, .prin⟩ →
      ¬ ((g.get ⟨nd, .prin⟩).port = .prin ∧ g.isActivePair nd (g.get ⟨nd, .prin⟩).node = true) →
      (nd ≠ p ∧ nd ≠ q) ∧
      ((g.get ⟨nd, .prin⟩).port = .prin → (g.get ⟨nd, .prin⟩).node ≠ p ∧ (g.get ⟨nd, .prin⟩).node ≠ q) := by
    intro nd hndA hna
    have hnd_ne : nd ≠ p ∧ nd ≠ q := by
      constructor
      · intro h'; subst h'; apply hna; rw [hact_uv.1]; exact ⟨rfl, hact⟩
      · intro h'; subst h'; apply hna; rw [hact_uv.2]; exact ⟨rfl, hact_symm⟩
    refine ⟨hnd_ne, fun htp => ⟨?_, ?_⟩⟩
    · intro hp_eq
      have hge : g.get ⟨nd, .prin⟩ = ⟨p, .prin⟩ := by cases h1 : g.get ⟨nd, .prin⟩; simp only [h1] at hp_eq htp; subst hp_eq; subst htp; rfl
      have := h.symm _ hndA; rw [hge, hact_uv.1] at this
      exact hnd_ne.2 (congrArg Endpoint.node this.symm)
    · intro hq_eq
      have hge : g.get ⟨nd, .prin⟩ = ⟨q, .prin⟩ := by cases h1 : g.get ⟨nd, .prin⟩; simp only [h1] at hq_eq htp; subst hq_eq; subst htp; rfl
      have := h.symm _ hndA; rw [hge, hact_uv.2] at this
      exact hnd_ne.1 (congrArg Endpoint.node this.symm)
  -- Helper: if `nd ∉ {p, q}` and `(g.get ⟨nd, .prin⟩).node ∉ {p, q}` and `hna`, then `hna` holds in `g'` too!
  have hna_pres : ∀ {nd : NodeId}, g.Active ⟨nd, .prin⟩ →
      nd ≠ p → nd ≠ q → (g.get ⟨nd, .prin⟩).node ≠ p → (g.get ⟨nd, .prin⟩).node ≠ q →
      ¬ ((g.get ⟨nd, .prin⟩).port = .prin ∧ g.isActivePair nd (g.get ⟨nd, .prin⟩).node = true) →
      ¬ ((g'.get ⟨nd, .prin⟩).port = .prin ∧ g'.isActivePair nd (g'.get ⟨nd, .prin⟩).node = true) := by
    intro nd hndA hnp hnq htp htq hna
    have hget' : g'.get ⟨nd, .prin⟩ = g.get ⟨nd, .prin⟩ := sp.get_untouched hndA hnp hnq htp htq
    rw [hget']
    rintro ⟨hpr, hact'⟩
    apply hna; refine ⟨hpr, ?_⟩
    have htA := h.target_active _ hndA
    have hget_back : g'.get ⟨(g.get ⟨nd, .prin⟩).node, .prin⟩ = g.get ⟨(g.get ⟨nd, .prin⟩).node, .prin⟩ := by
      have ht_pr : g.Active ⟨(g.get ⟨nd, .prin⟩).node, .prin⟩ :=
        ⟨htA.1, by have h2 := htA.2; rw [hpr] at h2; exact h2⟩
      have hback : g.get ⟨(g.get ⟨nd, .prin⟩).node, .prin⟩ = ⟨nd, .prin⟩ := by
        have h1 : g.get ⟨nd, .prin⟩ = ⟨(g.get ⟨nd, .prin⟩).node, .prin⟩ := by
          cases h2 : g.get ⟨nd, .prin⟩; simp only [h2] at hpr; rw [hpr]
        rw [← h1, h.symm _ hndA]
      exact sp.get_untouched ht_pr htp htq (by rw [hback]; exact hnp) (by rw [hback]; exact hnq)
    unfold Net.isActivePair at hact' ⊢
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hact' ⊢
    rw [hget', hget_back] at hact'
    refine ⟨⟨⟨hact'.1.1.1, hact'.1.1.2⟩, hact'.1.2⟩, ?_⟩
    have hsome' := hact'.2
    unfold stepPair at hsome' ⊢
    rw [sp.kindOf_other hndA.1 hnp hnq, sp.kindOf_other htA.1 htp htq] at hsome'
    dsimp only at hsome'
    cases h1 : g.kindOf nd <;> cases h2 : g.kindOf (g.get ⟨nd, .prin⟩).node <;> simp [h1, h2] at hsome' ⊢
  induction hrel with
  | @lam_prin lams e bs _ hk hp _ ih =>
    have hne := hprin hp
    have ha2 : g.Active ⟨e.node, .aux2⟩ := ⟨he.1, by simp [hk, NodeKind.hasPort]⟩
    have hlams' : ∀ l ∈ (e.node :: lams), l ≠ p ∧ l ≠ q := by
      intro l hl; rcases List.mem_cons.mp hl with rfl | hl; exact hne; exact hlams l hl
    have ⟨htne, hrec, hrb⟩ := ih hlams' (h.target_active _ ha2) (haux_target_prin ha2 (fun h' => by cases h')) hres
    have hget' := sp.get_untouched ha2 hne.1 hne.2 htne.1 htne.2
    have hk' : g'.kindOf e.node = .lam := by rw [sp.kindOf_other he.1 hne.1 hne.2, hk]
    refine ⟨hne, .lam_prin hk' hp (hget'.symm ▸ hrec), fun hnone rbFuel binders => ?_⟩
    cases rbFuel with
    | zero => rfl
    | succ f => unfold readbackAux; rw [hk', hk, hp]; dsimp only; rw [hget', hrb hnone f _]
  | @lam_var lams e bs hk hp hm =>
    have hne := hlams e.node hm
    have hk' : g'.kindOf e.node = .lam := by rw [sp.kindOf_other he.1 hne.1 hne.2, hk]
    refine ⟨hne, .lam_var hk' hp hm, fun _ rbFuel binders => ?_⟩
    cases rbFuel with
    | zero => rfl
    | succ f => unfold readbackAux; rw [hk', hk, hp]
  | @app_active lams e bs hk hp hpr hact0 =>
    have ⟨hnp, hnq, hvp, hvq⟩ := hres _ _ rfl
    have hap : g.Active ⟨e.node, .prin⟩ := ⟨he.1, by simp [hk, NodeKind.hasPort]⟩
    have hget' := sp.get_untouched hap hnp hnq hvp hvq
    have ⟨hact0', _, _⟩ := isActivePair_step_other h hact hact0 ⟨hnp.symm, hvp.symm, hnq.symm, hvq.symm⟩ hstep
    have hrel' : FindRedexRel g' lams e bs (some (e.node, (g'.get ⟨e.node, .prin⟩).node)) :=
      .app_active (by rw [sp.kindOf_other he.1 hnp hnq, hk]) hp (by rw [hget']; exact hpr) (by rw [hget']; exact hact0')
    rw [hget'] at hrel'
    exact ⟨⟨hnp, hnq⟩, hrel', fun hnone => by cases hnone⟩
  | @app_fn_some lams e bs _ hk hp hna _ ih =>
    have hap : g.Active ⟨e.node, .prin⟩ := ⟨he.1, by simp [hk, NodeKind.hasPort]⟩
    have ⟨hne, htp⟩ := hna_disj hap hna
    have ⟨htne, hrec, _⟩ := ih hlams (h.target_active _ hap) htp hres
    have hget' := sp.get_untouched hap hne.1 hne.2 htne.1 htne.2
    exact ⟨hne, .app_fn_some (by rw [sp.kindOf_other he.1 hne.1 hne.2, hk]) hp
      (hna_pres hap hne.1 hne.2 htne.1 htne.2 hna) (hget'.symm ▸ hrec), fun hnone => by cases hnone⟩
  | @app_fn_none lams e bs _ hk hp hna _ _ ih1 ih2 =>
    have hap : g.Active ⟨e.node, .prin⟩ := ⟨he.1, by simp [hk, NodeKind.hasPort]⟩
    have ha2 : g.Active ⟨e.node, .aux2⟩ := ⟨he.1, by simp [hk, NodeKind.hasPort]⟩
    have ⟨hne, htp⟩ := hna_disj hap hna
    have ⟨htne1, hrec1, hrb1⟩ := ih1 hlams (h.target_active _ hap) htp (by intro _ _ h'; cases h')
    have ⟨htne2, hrec2, hrb2⟩ := ih2 hlams (h.target_active _ ha2) (haux_target_prin ha2 (fun h' => by cases h')) hres
    have hgetp' := sp.get_untouched hap hne.1 hne.2 htne1.1 htne1.2
    have hget2' := sp.get_untouched ha2 hne.1 hne.2 htne2.1 htne2.2
    have hk' : g'.kindOf e.node = .app := by rw [sp.kindOf_other he.1 hne.1 hne.2, hk]
    refine ⟨hne, .app_fn_none hk' hp
      (hna_pres hap hne.1 hne.2 htne1.1 htne1.2 hna) (hgetp'.symm ▸ hrec1) (hget2'.symm ▸ hrec2),
      fun hnone rbFuel binders => ?_⟩
    cases rbFuel with
    | zero => rfl
    | succ f => unfold readbackAux; rw [hk', hk, hp]; dsimp only; rw [hgetp', hget2', hrb1 rfl f _, hrb2 hnone f _]
  | @fan_aux1_active lams e bs hk hp hpr hact0 =>
    have ⟨hnp, hnq, hvp, hvq⟩ := hres _ _ rfl
    have hap : g.Active ⟨e.node, .prin⟩ := ⟨he.1, by simp [hk, NodeKind.hasPort]⟩
    have hget' := sp.get_untouched hap hnp hnq hvp hvq
    have ⟨hact0', _, _⟩ := isActivePair_step_other h hact hact0 ⟨hnp.symm, hvp.symm, hnq.symm, hvq.symm⟩ hstep
    have hrel' : FindRedexRel g' lams e bs (some (e.node, (g'.get ⟨e.node, .prin⟩).node)) :=
      .fan_aux1_active (by rw [sp.kindOf_other he.1 hnp hnq, hk]) hp (by rw [hget']; exact hpr) (by rw [hget']; exact hact0')
    rw [hget'] at hrel'
    exact ⟨⟨hnp, hnq⟩, hrel', fun hnone => by cases hnone⟩
  | @fan_aux1_step lams e bs _ hk hp hna _ ih =>
    have hap : g.Active ⟨e.node, .prin⟩ := ⟨he.1, by simp [hk, NodeKind.hasPort]⟩
    have ⟨hne, htp⟩ := hna_disj hap hna
    have ⟨htne, hrec, hrb⟩ := ih hlams (h.target_active _ hap) htp hres
    have hget' := sp.get_untouched hap hne.1 hne.2 htne.1 htne.2
    have hk' : g'.kindOf e.node = .fan := by rw [sp.kindOf_other he.1 hne.1 hne.2, hk]
    refine ⟨hne, .fan_aux1_step hk' hp
      (hna_pres hap hne.1 hne.2 htne.1 htne.2 hna) (hget'.symm ▸ hrec),
      fun hnone rbFuel binders => ?_⟩
    cases rbFuel with
    | zero => rfl
    | succ f => unfold readbackAux; rw [hk', hk, hp]; dsimp only; rw [hget', hrb hnone f _]
  | @fan_aux2_active lams e bs hk hp hpr hact0 =>
    have ⟨hnp, hnq, hvp, hvq⟩ := hres _ _ rfl
    have hap : g.Active ⟨e.node, .prin⟩ := ⟨he.1, by simp [hk, NodeKind.hasPort]⟩
    have hget' := sp.get_untouched hap hnp hnq hvp hvq
    have ⟨hact0', _, _⟩ := isActivePair_step_other h hact hact0 ⟨hnp.symm, hvp.symm, hnq.symm, hvq.symm⟩ hstep
    have hrel' : FindRedexRel g' lams e bs (some (e.node, (g'.get ⟨e.node, .prin⟩).node)) :=
      .fan_aux2_active (by rw [sp.kindOf_other he.1 hnp hnq, hk]) hp (by rw [hget']; exact hpr) (by rw [hget']; exact hact0')
    rw [hget'] at hrel'
    exact ⟨⟨hnp, hnq⟩, hrel', fun hnone => by cases hnone⟩
  | @fan_aux2_step lams e bs _ hk hp hna _ ih =>
    have hap : g.Active ⟨e.node, .prin⟩ := ⟨he.1, by simp [hk, NodeKind.hasPort]⟩
    have ⟨hne, htp⟩ := hna_disj hap hna
    have ⟨htne, hrec, hrb⟩ := ih hlams (h.target_active _ hap) htp hres
    have hget' := sp.get_untouched hap hne.1 hne.2 htne.1 htne.2
    have hk' : g'.kindOf e.node = .fan := by rw [sp.kindOf_other he.1 hne.1 hne.2, hk]
    refine ⟨hne, .fan_aux2_step hk' hp
      (hna_pres hap hne.1 hne.2 htne.1 htne.2 hna) (hget'.symm ▸ hrec),
      fun hnone rbFuel binders => ?_⟩
    cases rbFuel with
    | zero => rfl
    | succ f => unfold readbackAux; rw [hk', hk, hp]; dsimp only; rw [hget', hrb hnone f _]
  | @fan_prin_false lams e bs _ hk hp _ ih =>
    have hne := hprin hp
    have ha1 : g.Active ⟨e.node, .aux1⟩ := ⟨he.1, by simp [hk, NodeKind.hasPort]⟩
    have ⟨htne, hrec, hrb⟩ := ih hlams (h.target_active _ ha1) (haux_target_prin ha1 (fun h' => by cases h')) hres
    have hget' := sp.get_untouched ha1 hne.1 hne.2 htne.1 htne.2
    have hk' : g'.kindOf e.node = .fan := by rw [sp.kindOf_other he.1 hne.1 hne.2, hk]
    refine ⟨hne, .fan_prin_false hk' hp (hget'.symm ▸ hrec), fun hnone rbFuel binders => ?_⟩
    cases rbFuel with
    | zero => rfl
    | succ f => unfold readbackAux; rw [hk', hk, hp]; dsimp only; rw [hget', hrb hnone f _]
  | @fan_prin_true lams e bs _ hk hp _ ih =>
    have hne := hprin hp
    have ha2 : g.Active ⟨e.node, .aux2⟩ := ⟨he.1, by simp [hk, NodeKind.hasPort]⟩
    have ⟨htne, hrec, hrb⟩ := ih hlams (h.target_active _ ha2) (haux_target_prin ha2 (fun h' => by cases h')) hres
    have hget' := sp.get_untouched ha2 hne.1 hne.2 htne.1 htne.2
    have hk' : g'.kindOf e.node = .fan := by rw [sp.kindOf_other he.1 hne.1 hne.2, hk]
    refine ⟨hne, .fan_prin_true hk' hp (hget'.symm ▸ hrec), fun hnone rbFuel binders => ?_⟩
    cases rbFuel with
    | zero => rfl
    | succ f => unfold readbackAux; rw [hk', hk, hp]; dsimp only; rw [hget', hrb hnone f _]

theorem FindRedexRel.step_other_root {g g' : Net} (h : g.WellFormed) {p q u v : NodeId}
    (hact : g.isActivePair p q = true) (hstep : g.stepPair p q = some g')
    (hrel : FindRedexRel g [] (g.get ⟨0, .prin⟩) [] (some (u, v)))
    (hne : ¬ ((p = u ∧ q = v) ∨ (p = v ∧ q = u))) :
    FindRedexRel g' [] (g'.get ⟨0, .prin⟩) [] (some (u, v)) := by
  have hact_uv := hrel.isActivePair
  have hdisj := activePairs_disjoint h hact hact_uv hne
  have hrA : g.Active ⟨0, .prin⟩ := ⟨h.root_pos, by simp [h.root_kind, NodeKind.hasPort]⟩
  have hp0 : p ≠ 0 := fun h0 => by
    subst h0; unfold Net.isActivePair at hact; simp only [Bool.and_eq_true] at hact
    have hsome := hact.2; unfold stepPair at hsome; rw [h.root_kind] at hsome
    cases g.kindOf q <;> simp at hsome
  have hq0 : q ≠ 0 := fun h0 => by
    subst h0; unfold Net.isActivePair at hact; simp only [Bool.and_eq_true] at hact
    have hsome := hact.2; unfold stepPair at hsome; rw [h.root_kind] at hsome
    cases g.kindOf p <;> simp at hsome
  have hact_g : g.get ⟨p, .prin⟩ = ⟨q, .prin⟩ ∧ g.get ⟨q, .prin⟩ = ⟨p, .prin⟩ := by
    unfold Net.isActivePair at hact; simp only [Bool.and_eq_true, beq_iff_eq] at hact; exact ⟨hact.1.1.2, hact.1.2⟩
  have hprin : (g.get ⟨0, .prin⟩).port = .prin → (g.get ⟨0, .prin⟩).node ≠ p ∧ (g.get ⟨0, .prin⟩).node ≠ q := by
    intro hpr
    constructor
    · intro hp_eq
      have hge : g.get ⟨0, .prin⟩ = ⟨p, .prin⟩ := by cases h1 : g.get ⟨0, .prin⟩; simp only [h1] at hp_eq hpr; subst hp_eq; subst hpr; rfl
      have := h.symm _ hrA; rw [hge, hact_g.1] at this
      exact hq0 (congrArg Endpoint.node this)
    · intro hq_eq
      have hge : g.get ⟨0, .prin⟩ = ⟨q, .prin⟩ := by cases h1 : g.get ⟨0, .prin⟩; simp only [h1] at hq_eq hpr; subst hq_eq; subst hpr; rfl
      have := h.symm _ hrA; rw [hge, hact_g.2] at this
      exact hp0 (congrArg Endpoint.node this)
  have ⟨htne, hrec, _⟩ := FindRedexRel.step_other h hact hstep hrel (by intro _ hm; cases hm)
    (h.target_active _ hrA) hprin (by intro u' v' heq; cases heq; exact ⟨hdisj.1.symm, hdisj.2.2.1.symm, hdisj.2.1.symm, hdisj.2.2.2.symm⟩)
  have sp := stepPair_spec h hact hstep
  have hget0 := sp.get_untouched hrA hp0.symm hq0.symm htne.1 htne.2
  rw [hget0]; exact hrec

/-- If `g` is already needed-normal (`FindRedexRel ... none`), ANY active-pair step in `g`
(necessarily on unreachable garbage) preserves both `FindRedexRel ... none` and `readback`. -/
theorem FindRedexRel.step_other_root_none {g g' : Net} (h : g.WellFormed) {p q : NodeId}
    (hact : g.isActivePair p q = true) (hstep : g.stepPair p q = some g')
    (hrel : FindRedexRel g [] (g.get ⟨0, .prin⟩) [] none) :
    FindRedexRel g' [] (g'.get ⟨0, .prin⟩) [] none ∧
    ∀ rbFuel, readback g' rbFuel = readback g rbFuel := by
  have hrA : g.Active ⟨0, .prin⟩ := ⟨h.root_pos, by simp [h.root_kind, NodeKind.hasPort]⟩
  have hp0 : p ≠ 0 := fun h0 => by
    subst h0; unfold Net.isActivePair at hact; simp only [Bool.and_eq_true] at hact
    have hsome := hact.2; unfold stepPair at hsome; rw [h.root_kind] at hsome
    cases g.kindOf q <;> simp at hsome
  have hq0 : q ≠ 0 := fun h0 => by
    subst h0; unfold Net.isActivePair at hact; simp only [Bool.and_eq_true] at hact
    have hsome := hact.2; unfold stepPair at hsome; rw [h.root_kind] at hsome
    cases g.kindOf p <;> simp at hsome
  have hact_g : g.get ⟨p, .prin⟩ = ⟨q, .prin⟩ ∧ g.get ⟨q, .prin⟩ = ⟨p, .prin⟩ := by
    unfold Net.isActivePair at hact; simp only [Bool.and_eq_true, beq_iff_eq] at hact; exact ⟨hact.1.1.2, hact.1.2⟩
  have hprin : (g.get ⟨0, .prin⟩).port = .prin → (g.get ⟨0, .prin⟩).node ≠ p ∧ (g.get ⟨0, .prin⟩).node ≠ q := by
    intro hpr
    constructor
    · intro hp_eq
      have hge : g.get ⟨0, .prin⟩ = ⟨p, .prin⟩ := by cases h1 : g.get ⟨0, .prin⟩; simp only [h1] at hp_eq hpr; subst hp_eq; subst hpr; rfl
      have := h.symm _ hrA; rw [hge, hact_g.1] at this
      exact hq0 (congrArg Endpoint.node this)
    · intro hq_eq
      have hge : g.get ⟨0, .prin⟩ = ⟨q, .prin⟩ := by cases h1 : g.get ⟨0, .prin⟩; simp only [h1] at hq_eq hpr; subst hq_eq; subst hpr; rfl
      have := h.symm _ hrA; rw [hge, hact_g.2] at this
      exact hp0 (congrArg Endpoint.node this)
  have ⟨htne, hrec, hrb⟩ := FindRedexRel.step_other h hact hstep hrel (by intro _ hm; cases hm)
    (h.target_active _ hrA) hprin (by intro _ _ h'; cases h')
  have sp := stepPair_spec h hact hstep
  have hget0 := sp.get_untouched hrA hp0.symm hq0.symm htne.1 htne.2
  refine ⟨by rw [hget0]; exact hrec, fun rbFuel => ?_⟩
  unfold readback; rw [hget0]; exact hrb rfl rbFuel []

/-! ### Multi-Step Net Reduction (`NetSteps`) and Needed Optimality -/

/-- Exact `n`-step arbitrary interaction-net reduction sequence. -/
inductive NetSteps : Nat → Net → Net → Prop
  | zero (g : Net) : NetSteps 0 g g
  | step {n : Nat} {g g₁ g₂ : Net} {u v : NodeId} :
      g.isActivePair u v = true → g.stepPair u v = some g₁ →
      NetSteps n g₁ g₂ → NetSteps (n + 1) g g₂

theorem NetSteps.wellFormed {n : Nat} {g₁ g₂ : Net}
    (hs : NetSteps n g₁ g₂) (h : g₁.WellFormed) : g₂.WellFormed := by
  induction hs with
  | zero _ => exact h
  | step hact hstep _ ih => exact ih (stepPair_wellFormed h hact hstep)

theorem NetSteps.size_le {n : Nat} {g₁ g₂ : Net} (hs : NetSteps n g₁ g₂) :
    g₂.size ≤ g₁.size + 4 * n := by
  induction hs with
  | zero _ => simp
  | step _ hstep _ ih =>
    have h1 := stepPair_size_le hstep
    omega

/-- Transport a `NetSteps n` reduction sequence across a `NetIso`. -/
theorem NetSteps.iso {n : Nat} {g₁ g₂ h₁ : Net}
    (h1WF : g₁.WellFormed) (h2WF : h₁.WellFormed)
    (hs : NetSteps n g₁ g₂) (iso : NetIso g₁ h₁) :
    ∃ h₂, NetSteps n h₁ h₂ ∧ Nonempty (NetIso g₂ h₂) := by
  induction hs generalizing h₁ with
  | zero _ => exact ⟨h₁, .zero h₁, ⟨iso⟩⟩
  | step hact hstep rest ih =>
    have hact2 := iso.isActivePair_fwd h1WF hact
    rcases stepPair_iso h1WF h2WF iso hact hstep with ⟨h₁', hstep2, ⟨iso'⟩⟩
    rcases ih (stepPair_wellFormed h1WF hact hstep) (stepPair_wellFormed h2WF hact2 hstep2) iso' with
      ⟨h₂, hrest2, ⟨iso2⟩⟩
    exact ⟨h₂, .step hact2 hstep2 hrest2, ⟨iso2⟩⟩

/-- **Residual-Shortening Lemma:** if `g` reduces in `n` steps (in any order) to a needed-normal
net `g_f`, and `(u, v)` is the needed redex of `g` (`g →_{u,v} g₁`), then `n ≥ 1` and `g₁`
reduces in `n - 1` steps to a net isomorphic to `g_f`. -/
theorem residual_shorten :
    ∀ {n : Nat} {g g₁ g_f : Net} {u v : NodeId},
      g.WellFormed →
      NetSteps n g g_f →
      FindRedexRel g_f [] (g_f.get ⟨0, .prin⟩) [] none →
      FindRedexRel g [] (g.get ⟨0, .prin⟩) [] (some (u, v)) →
      g.stepPair u v = some g₁ →
      1 ≤ n ∧ ∃ g_f', NetSteps (n - 1) g₁ g_f' ∧ Nonempty (NetIso g_f g_f')
  | 0, g, _, g_f, _, _, _, hs, hnorm, hred, _ => by
    cases hs
    exact absurd (hred.det hnorm) (by simp)
  | k + 1, g, g₁, g_f, u, v, hWF, hs, hnorm, hred, hstep => by
    cases hs with
    | @step _ _ h _ p q hact_pq hstep_pq hrest =>
      have hact_uv := hred.isActivePair
      have h1WF := stepPair_wellFormed hWF hact_uv hstep
      have hhWF := stepPair_wellFormed hWF hact_pq hstep_pq
      by_cases hsame : (p = u ∧ q = v) ∨ (p = v ∧ q = u)
      · -- Same active pair contracted at step 1!
        have hiso : NetIso h g₁ := by
          by_cases hdir : p = u ∧ q = v
          · rcases hdir with ⟨rfl, rfl⟩
            rw [hstep] at hstep_pq; cases hstep_pq; exact NetIso.refl g₁
          · have hrev : p = v ∧ q = u := hsame.resolve_left hdir
            rcases hrev with ⟨rfl, rfl⟩
            exact stepPair_symm_iso hWF hact_pq hstep_pq hstep
        rcases hrest.iso hhWF h1WF hiso with ⟨g_f', hsteps', ⟨iso_f⟩⟩
        exact ⟨Nat.succ_pos k, g_f', hsteps', ⟨iso_f⟩⟩
      · -- Disjoint active pairs: commute step 1 with `(u, v)` and apply IH!
        have hred_h := FindRedexRel.step_other_root hWF hact_pq hstep_pq hred hsame
        have ⟨hact_12, hact_21, h', g₁', hstep_h', hstep_g1', ⟨iso_mid⟩⟩ :=
          stepPair_commute hWF hact_pq hact_uv hsame hstep_pq hstep
        have ⟨hk_pos, g_f'', hrest'', ⟨iso_f''⟩⟩ :=
          residual_shorten hhWF hrest hnorm hred_h hstep_h'
        have hh'WF := stepPair_wellFormed hhWF hact_12 hstep_h'
        have hg1'WF := stepPair_wellFormed h1WF hact_21 hstep_g1'
        rcases hrest''.iso hh'WF hg1'WF iso_mid with ⟨g_f', hrest', ⟨iso_f'⟩⟩
        have htotal : NetSteps ((k - 1) + 1) g₁ g_f' := .step hact_21 hstep_g1' hrest'
        rw [Nat.sub_add_cancel hk_pos] at htotal
        exact ⟨Nat.succ_pos k, g_f', htotal, ⟨iso_f''.trans iso_f'⟩⟩

/-- Any multi-step reduction starting from a needed-normal net preserves `readback`. -/
theorem readback_netSteps_of_findRedex_none {n : Nat} {g g_f : Net}
    (hWF : g.WellFormed) (hs : NetSteps n g g_f)
    (hnorm : FindRedexRel g [] (g.get ⟨0, .prin⟩) [] none) :
    ∀ rbFuel, readback g_f rbFuel = readback g rbFuel := by
  induction hs with
  | zero _ => intro _; rfl
  | step hact hstep _ ih =>
    have ⟨hnorm', hrb⟩ := FindRedexRel.step_other_root_none hWF hact hstep hnorm
    intro rbFuel
    rw [ih (stepPair_wellFormed hWF hact hstep) hnorm' rbFuel, hrb rbFuel]

/-- **Needed Optimality (`reduceNeeded_of_netSteps`):**
If `g` reduces in `n` steps (in ANY order!) to a needed-normal net `g_f`, and every net reachable
from `g` in `≤ n` steps has a `FindRedexDepth` derivation of depth `≤ walkFuel`, then
`reduceNeeded g budget walkFuel` (for every `budget ≥ n`):
1. is reachable from `g` in `m ≤ n` needed steps,
2. is needed-normal (`FindRedexRel ... none`), and
3. has the exact same `readback` as `g_f` for every `rbFuel`. -/
theorem reduceNeeded_of_netSteps :
    ∀ {n budget walkFuel : Nat} {g g_f : Net},
      n ≤ budget →
      g.WellFormed →
      NetSteps n g g_f →
      FindRedexRel g_f [] (g_f.get ⟨0, .prin⟩) [] none →
      (∀ k g', k ≤ n → NetSteps k g g' →
        ∃ d res, d ≤ walkFuel ∧ FindRedexDepth g' d [] (g'.get ⟨0, .prin⟩) [] res) →
      (∃ m, m ≤ n ∧ NetSteps m g (reduceNeeded g budget walkFuel)) ∧
      FindRedexRel (reduceNeeded g budget walkFuel) []
        ((reduceNeeded g budget walkFuel).get ⟨0, .prin⟩) [] none ∧
      ∀ rbFuel, readback (reduceNeeded g budget walkFuel) rbFuel = readback g_f rbFuel
  | n, budget, walkFuel, g, g_f, hle, hWF, hsteps, hnorm, hdepth => by
    rcases hdepth 0 g (Nat.zero_le n) (.zero g) with ⟨d, res, hd, hfd⟩
    have hfr : findRedex g walkFuel = res := hfd.to_findRedexAux walkFuel hd
    cases res with
    | none =>
      have hred_eq : reduceNeeded g budget walkFuel = g := by
        cases budget with
        | zero => rfl
        | succ b => unfold reduceNeeded; rw [hfr]
      rw [hred_eq]
      refine ⟨⟨0, Nat.zero_le n, .zero g⟩, hfd.to_rel, fun rbFuel => ?_⟩
      exact (readback_netSteps_of_findRedex_none hWF hsteps hfd.to_rel rbFuel).symm
    | some p =>
      rcases p with ⟨u, v⟩
      have hact_uv := hfd.to_rel.isActivePair
      have hsome : (g.stepPair u v).isSome = true := by
        unfold Net.isActivePair at hact_uv; simp only [Bool.and_eq_true] at hact_uv; exact hact_uv.2
      rcases Option.isSome_iff_exists.mp hsome with ⟨g₁, hstep⟩
      have ⟨hn_pos, g_f', hsteps', ⟨iso_f⟩⟩ :=
        residual_shorten hWF hsteps hnorm hfd.to_rel hstep
      obtain ⟨b, rfl⟩ : ∃ b, budget = b + 1 := ⟨budget - 1, by omega⟩
      have hred_eq : reduceNeeded g (b + 1) walkFuel = reduceNeeded g₁ b walkFuel := by
        conv_lhs => unfold reduceNeeded
        rw [hfr]; dsimp only; rw [hstep]
      rw [hred_eq]
      have hdepth' : ∀ k g', k ≤ n - 1 → NetSteps k g₁ g' →
          ∃ d' res', d' ≤ walkFuel ∧ FindRedexDepth g' d' [] (g'.get ⟨0, .prin⟩) [] res' := by
        intro k g' hk hsk
        exact hdepth (k + 1) g' (by omega) (.step hact_uv hstep hsk)
      have h1WF := stepPair_wellFormed hWF hact_uv hstep
      have hgf'WF := hsteps'.wellFormed h1WF
      have hnorm' : FindRedexRel g_f' [] (g_f'.get ⟨0, .prin⟩) [] none := by
        simpa using FindRedexRel.iso_root (hsteps.wellFormed hWF) hgf'WF iso_f hnorm
      rcases reduceNeeded_of_netSteps (n := n - 1) (budget := b) (by omega) h1WF hsteps' hnorm' hdepth' with
        ⟨⟨m', hm', hsm'⟩, hnorm_out, hrb_out⟩
      refine ⟨⟨m' + 1, by omega, .step hact_uv hstep hsm'⟩, hnorm_out, fun rbFuel => ?_⟩
      rw [hrb_out rbFuel, ← iso_f.readback_eq (hsteps.wellFormed hWF) rbFuel]

end Net
end EAL1
end LambdaEval
