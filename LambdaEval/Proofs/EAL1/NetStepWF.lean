import LambdaEval.Proofs.EAL1.NetWF

/-!
# Preservation of `Net.WellFormed` Under All 6 Interaction Rules

Proves exact `get` characterizations for `splice2`, `splice4`, and `annihilate2`,
and uses them to establish `stepPair_wellFormed` for all 6 interaction-net rules.
-/

namespace LambdaEval
namespace EAL1
namespace Net

/-! ### Helper: `kindOf` invariance for splicing primitives -/

@[simp] theorem kindOf_connectAnnihilate (g acc : Net) (p1 p2 q1 q2 x : Endpoint) (i : NodeId) :
    (connectAnnihilate g acc p1 p2 q1 q2 x).kindOf i = acc.kindOf i := by
  unfold connectAnnihilate
  dsimp only
  split
  · rfl
  · split <;> simp

@[simp] theorem kindOf_annihilate2 (g : Net) (u v : NodeId) (p1 p2 q1 q2 : Endpoint) (i : NodeId) :
    (annihilate2 g u v p1 p2 q1 q2).kindOf i = ((g.kill u).kill v).kindOf i := by
  simp [annihilate2]

@[simp] theorem kindOf_connectSplice4 (g acc : Net)
    (o0 o1 o2 o3 n0 n1 n2 n3 o n : Endpoint) (i : NodeId) :
    (connectSplice4 g acc o0 o1 o2 o3 n0 n1 n2 n3 o n).kindOf i = acc.kindOf i := by
  unfold connectSplice4
  dsimp only
  split <;> simp

@[simp] theorem kindOf_splice4 (g gNew : Net)
    (o0 o1 o2 o3 n0 n1 n2 n3 : Endpoint) (i : NodeId) :
    (splice4 g gNew o0 o1 o2 o3 n0 n1 n2 n3).kindOf i = gNew.kindOf i := by
  simp [splice4]

@[simp] theorem kindOf_connectSplice2 (g acc : Net) (o0 o1 n0 n1 o n : Endpoint) (i : NodeId) :
    (connectSplice2 g acc o0 o1 n0 n1 o n).kindOf i = acc.kindOf i := by
  unfold connectSplice2
  dsimp only
  split <;> simp

@[simp] theorem kindOf_splice2 (g gNew : Net) (o0 o1 n0 n1 : Endpoint) (i : NodeId) :
    (splice2 g gNew o0 o1 n0 n1).kindOf i = gNew.kindOf i := by
  simp [splice2]

/-! ### Active-Pair Helper Lemmas -/

theorem WellFormed.active_of_kindOf_ne_dead {g : Net} (_h : g.WellFormed) {u : NodeId}
    (hk : g.kindOf u ≠ .dead) : u < g.nodes.length := by
  by_cases hlt : u < g.nodes.length
  · exact hlt
  · exfalso
    apply hk
    unfold kindOf
    rw [getNode_eq_dead g (Nat.le_of_not_lt hlt)]

theorem WellFormed.get_ne_of_ne {g : Net} (h : g.WellFormed) {e₁ e₂ : Endpoint}
    (h₁ : g.Active e₁) (h₂ : g.Active e₂) (hne : e₁ ≠ e₂) : g.get e₁ ≠ g.get e₂ := by
  intro heq
  apply hne
  rw [← h.symm e₁ h₁, ← h.symm e₂ h₂, heq]

theorem WellFormed.aux_ne_prin {g : Net} (h : g.WellFormed) {u v : NodeId}
    (huv : g.get ⟨u, .prin⟩ = ⟨v, .prin⟩)
    (hu : g.Active ⟨u, .prin⟩) (_hv : g.Active ⟨v, .prin⟩)
    {e : Endpoint} (he : g.Active e) (hneu : e ≠ ⟨u, .prin⟩) (hnev : e ≠ ⟨v, .prin⟩) :
    g.get e ≠ ⟨u, .prin⟩ ∧ g.get e ≠ ⟨v, .prin⟩ := by
  have hvu : g.get ⟨v, .prin⟩ = ⟨u, .prin⟩ := by
    rw [← huv, h.symm _ hu]
  constructor
  · intro heq
    apply hnev
    rw [← h.symm e he, heq, huv]
  · intro heq
    apply hneu
    rw [← h.symm e he, heq, hvu]

/-! ### Rule 6: `stepEraEra` preserves `WellFormed` -/

theorem stepEraEra_wellFormed {g : Net} (h : g.WellFormed) {u v : NodeId}
    (hne : u ≠ v) (hku : g.kindOf u = .era) (hkv : g.kindOf v = .era)
    (huv : g.get ⟨u, .prin⟩ = ⟨v, .prin⟩) :
    (stepEraEra g u v).WellFormed := by
  have hu_lt : u < g.nodes.length := h.active_of_kindOf_ne_dead (by simp [hku])
  have hv_lt : v < g.nodes.length := h.active_of_kindOf_ne_dead (by simp [hkv])
  have hu0 : u ≠ 0 := fun h0 => by subst h0; rw [h.root_kind] at hku; cases hku
  have hv0 : v ≠ 0 := fun h0 => by subst h0; rw [h.root_kind] at hkv; cases hkv
  have huA : g.Active ⟨u, .prin⟩ := ⟨hu_lt, by simp [hku, NodeKind.hasPort]⟩
  have hvA : g.Active ⟨v, .prin⟩ := ⟨hv_lt, by simp [hkv, NodeKind.hasPort]⟩
  unfold stepEraEra
  refine {
    root_pos := by simp [h.root_pos]
    root_kind := by rw [kindOf_kill_ne _ hv0, kindOf_kill_ne _ hu0, h.root_kind]
    root_unique := fun i hi hki => by
      simp only [kill_length] at hi
      by_cases hiv : i = v
      · subst hiv; rw [kindOf_kill_same] at hki; cases hki
      · rw [kindOf_kill_ne _ (Ne.symm hiv)] at hki
        by_cases hiu : i = u
        · subst hiu; rw [kindOf_kill_same] at hki; cases hki
        · rw [kindOf_kill_ne _ (Ne.symm hiu)] at hki
          exact h.root_unique i hi hki
    target_active := fun e he => by
      rw [active_kill, active_kill] at he ⊢
      rcases he with ⟨hev, heu, heA⟩
      have htA := h.target_active e heA
      have hne_p := h.aux_ne_prin huv huA hvA heA
        (fun heq => heu (congrArg Endpoint.node heq))
        (fun heq => hev (congrArg Endpoint.node heq))
      rw [get_kill_ne _ (Ne.symm hev), get_kill_ne _ (Ne.symm heu)]
      refine ⟨?_, ?_, htA⟩
      · intro htv
        have hp : (g.get e).port = .prin := by
          have hp2 := htA.2
          rw [htv, hkv] at hp2
          cases hpt : (g.get e).port with
          | prin => rfl
          | aux1 => simp [hpt, NodeKind.hasPort] at hp2
          | aux2 => simp [hpt, NodeKind.hasPort] at hp2
        apply hne_p.2
        cases hge : g.get e with
        | mk n p => simp only [hge] at htv hp; subst htv; subst hp; rfl
      · intro htu
        have hp : (g.get e).port = .prin := by
          have hp2 := htA.2
          rw [htu, hku] at hp2
          cases hpt : (g.get e).port with
          | prin => rfl
          | aux1 => simp [hpt, NodeKind.hasPort] at hp2
          | aux2 => simp [hpt, NodeKind.hasPort] at hp2
        apply hne_p.1
        cases hge : g.get e with
        | mk n p => simp only [hge] at htu hp; subst htu; subst hp; rfl
    no_self_loop := fun e he => by
      rw [active_kill, active_kill] at he
      rcases he with ⟨hev, heu, heA⟩
      rw [get_kill_ne _ (Ne.symm hev), get_kill_ne _ (Ne.symm heu)]
      exact h.no_self_loop e heA
    symm := fun e he => by
      rw [active_kill, active_kill] at he
      rcases he with ⟨hev, heu, heA⟩
      have htA := h.target_active e heA
      have hne_p := h.aux_ne_prin huv huA hvA heA
        (fun heq => heu (congrArg Endpoint.node heq))
        (fun heq => hev (congrArg Endpoint.node heq))
      have htv : (g.get e).node ≠ v := by
        intro htv
        have hp : (g.get e).port = .prin := by
          have hp2 := htA.2
          rw [htv, hkv] at hp2
          cases hpt : (g.get e).port with
          | prin => rfl
          | aux1 => simp [hpt, NodeKind.hasPort] at hp2
          | aux2 => simp [hpt, NodeKind.hasPort] at hp2
        apply hne_p.2
        cases hge : g.get e with
        | mk n p => simp only [hge] at htv hp; subst htv; subst hp; rfl
      have htu : (g.get e).node ≠ u := by
        intro htu
        have hp : (g.get e).port = .prin := by
          have hp2 := htA.2
          rw [htu, hku] at hp2
          cases hpt : (g.get e).port with
          | prin => rfl
          | aux1 => simp [hpt, NodeKind.hasPort] at hp2
          | aux2 => simp [hpt, NodeKind.hasPort] at hp2
        apply hne_p.1
        cases hge : g.get e with
        | mk n p => simp only [hge] at htu hp; subst htu; subst hp; rfl
      rw [get_kill_ne _ (Ne.symm hev), get_kill_ne _ (Ne.symm heu),
          get_kill_ne _ (Ne.symm htv), get_kill_ne _ (Ne.symm htu)]
      exact h.symm e heA
  }

/-! ### Exact `get` Characterization of `splice2` and `stepEraNode_wellFormed` -/

/-- Exact edge lookup after one `connectSplice2` call. -/
theorem get_connectSplice2 (g acc : Net) {o0 o1 n0 n1 o n : Endpoint}
    (hn : n.node < acc.nodes.length) (hnbr : (g.get o).node < acc.nodes.length)
    (hne_nnbr : n ≠ g.get o) (x : Endpoint) :
    (connectSplice2 g acc o0 o1 n0 n1 o n).get x =
      if x = n then (if g.get o = o0 then n0 else if g.get o = o1 then n1 else g.get o)
      else if x = g.get o ∧ g.get o ≠ o0 ∧ g.get o ≠ o1 then n
      else acc.get x := by
  unfold connectSplice2
  dsimp only
  by_cases his : g.get o = o0 ∨ g.get o = o1
  · have hb : (g.get o == o0 || g.get o == o1) = true := by
      rcases his with h | h <;> simp [h]
    have hnot : ¬ (g.get o ≠ o0 ∧ g.get o ≠ o1) := by
      rcases his with h | h <;> simp [h]
    simp only [hb, ↓reduceIte]
    by_cases hxn : x = n
    · subst hxn; rw [get_setPort_same _ hn]; simp
    · rw [get_setPort_ne _ (Ne.symm hxn)]
      simp [hxn, hnot]
  · push Not at his
    have hb : (g.get o == o0 || g.get o == o1) = false := by simp [his.1, his.2]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    by_cases hxn : x = n
    · subst hxn
      rw [get_setPort_ne _ (Ne.symm hne_nnbr), get_setPort_same _ hn]
      simp
    · by_cases hxnbr : x = g.get o
      · subst hxnbr
        rw [get_setPort_same _ (by simp [hnbr])]
        simp [hxn, his.1, his.2]
      · rw [get_setPort_ne _ (Ne.symm hxnbr), get_setPort_ne _ (Ne.symm hxn)]
        simp [hxn, hxnbr]

/-- Exact edge lookup after `splice2 g gNew o0 o1 n0 n1`. -/
theorem get_splice2 {g gNew : Net} {o0 o1 n0 n1 : Endpoint}
    (hWF : g.WellFormed)
    (ho0 : g.Active o0) (ho1 : g.Active o1) (ho_ne : o0 ≠ o1)
    (hn0 : n0.node < gNew.nodes.length) (hn1 : n1.node < gNew.nodes.length) (hn_ne : n0 ≠ n1)
    (hfresh : ∀ e, g.Active e → e.node < g.nodes.length → e ≠ n0 ∧ e ≠ n1)
    (hlen : g.nodes.length ≤ gNew.nodes.length)
    (x : Endpoint) :
    (splice2 g gNew o0 o1 n0 n1).get x =
      if x = n0 then (if g.get o0 = o0 then n0 else if g.get o0 = o1 then n1 else g.get o0)
      else if x = n1 then (if g.get o1 = o0 then n0 else if g.get o1 = o1 then n1 else g.get o1)
      else if x = g.get o0 ∧ g.get o0 ≠ o0 ∧ g.get o0 ≠ o1 then n0
      else if x = g.get o1 ∧ g.get o1 ≠ o0 ∧ g.get o1 ≠ o1 then n1
      else gNew.get x := by
  have ht0 := hWF.target_active o0 ho0
  have ht1 := hWF.target_active o1 ho1
  have hgt0_ne_n := hfresh (g.get o0) ht0 ht0.1
  have hgt1_ne_n := hfresh (g.get o1) ht1 ht1.1
  have hgt_ne : g.get o0 ≠ g.get o1 := hWF.get_ne_of_ne ho0 ho1 ho_ne
  unfold splice2
  rw [get_connectSplice2 g _ (by simp [hn1]) (by simp; exact Nat.lt_of_lt_of_le ht1.1 hlen)
        (Ne.symm hgt1_ne_n.2)]
  rw [get_connectSplice2 g _ hn0 (Nat.lt_of_lt_of_le ht0.1 hlen) (Ne.symm hgt0_ne_n.1)]
  by_cases hx0 : x = n0
  · subst hx0; simp [hn_ne, hgt1_ne_n.1.symm]
  · by_cases hx1 : x = n1
    · subst hx1; simp [hx0]
    · by_cases hxg0 : x = g.get o0
      · subst hxg0; simp [hx0, hx1, hgt_ne]
      · simp [hx0, hx1, hxg0]

/-- Rule 5 (`ε` — `λ`/`@`/`Δ`) preserves `WellFormed`. -/
theorem stepEraNode_wellFormed {g : Net} (h : g.WellFormed) {e u : NodeId}
    (hne : e ≠ u) (hke : g.kindOf e = .era)
    (hku : g.kindOf u = .lam ∨ g.kindOf u = .app ∨ g.kindOf u = .fan)
    (heu : g.get ⟨e, .prin⟩ = ⟨u, .prin⟩) :
    (stepEraNode g e u).WellFormed := by
  have he_lt : e < g.nodes.length := h.active_of_kindOf_ne_dead (by simp [hke])
  have hu_lt : u < g.nodes.length :=
    h.active_of_kindOf_ne_dead (by rcases hku with h' | h' | h' <;> simp [h'])
  have he0 : e ≠ 0 := fun h0 => by subst h0; rw [h.root_kind] at hke; cases hke
  have hu0 : u ≠ 0 := fun h0 => by
    subst h0; rcases hku with h' | h' | h' <;> (rw [h.root_kind] at h'; cases h')
  have heA : g.Active ⟨e, .prin⟩ := ⟨he_lt, by simp [hke, NodeKind.hasPort]⟩
  have huA0 : g.Active ⟨u, .prin⟩ :=
    ⟨hu_lt, by rcases hku with h' | h' | h' <;> simp [h', NodeKind.hasPort]⟩
  have huA1 : g.Active ⟨u, .aux1⟩ :=
    ⟨hu_lt, by rcases hku with h' | h' | h' <;> simp [h', NodeKind.hasPort]⟩
  have huA2 : g.Active ⟨u, .aux2⟩ :=
    ⟨hu_lt, by rcases hku with h' | h' | h' <;> simp [h', NodeKind.hasPort]⟩
  unfold stepEraNode
  dsimp only
  set g0 := (g.kill e).kill u
  set g1 := (g0.alloc .era).1
  set g2 := (g1.alloc .era).1
  have hg0_len : g0.nodes.length = g.nodes.length := by simp [g0]
  have hg1_len : g1.nodes.length = g.nodes.length + 1 := by simp [g1, hg0_len]
  have hg2_len : g2.nodes.length = g.nodes.length + 2 := by simp [g2, hg1_len]
  have hn0_id : (g0.alloc .era).2 = g.nodes.length := by simp [hg0_len]
  have hn1_id : (g1.alloc .era).2 = g.nodes.length + 1 := by simp [hg1_len]
  rw [hn0_id, hn1_id]
  let o0 : Endpoint := ⟨u, .aux1⟩
  let o1 : Endpoint := ⟨u, .aux2⟩
  let n0 : Endpoint := ⟨g.nodes.length, .prin⟩
  let n1 : Endpoint := ⟨g.nodes.length + 1, .prin⟩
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
  have ho_ne : o0 ≠ o1 := by intro h'; dsimp only [o0, o1] at h'; cases h'
  have hn_ne : n0 ≠ n1 := fun h' => Nat.ne_of_lt (Nat.lt_succ_self g.nodes.length) (congrArg Endpoint.node h')
  have ho0_ne_p : o0 ≠ ⟨u, .prin⟩ := by intro h'; dsimp only [o0] at h'; cases h'
  have ho1_ne_p : o1 ≠ ⟨u, .prin⟩ := by intro h'; dsimp only [o1] at h'; cases h'
  have hget := get_splice2 (gNew := g2) h (o0 := o0) (o1 := o1) huA1 huA2 ho_ne
    (n0 := n0) (n1 := n1)
    (by simp [n0, hg2_len]) (by simp [n1, hg2_len]) hn_ne
    (fun x _ hxlt => ⟨fun h' => Nat.ne_of_lt hxlt (congrArg Endpoint.node h'),
                      fun h' => Nat.ne_of_lt (Nat.lt_succ_of_lt hxlt) (congrArg Endpoint.node h')⟩)
    (by rw [hg2_len]; exact Nat.le_add_right _ _)
  let φ : Endpoint → Endpoint := fun x => if x = o0 then n0 else if x = o1 then n1 else x
  let ψ : Endpoint → Endpoint := fun y => if y = n0 then o0 else if y = n1 then o1 else y
  have hactive_iff : ∀ y : Endpoint,
      (splice2 g g2 o0 o1 n0 n1).Active y ↔
        (y = n0 ∨ y = n1 ∨ (y.node ≠ e ∧ y.node ≠ u ∧ g.Active y)) := by
    intro y
    unfold Active
    rw [splice2_length, kindOf_splice2, hg2_len]
    by_cases hy0 : y.node = g.nodes.length
    · rw [hy0, hkg2_n0]
      cases y with | mk nd p =>
        simp only at hy0; subst hy0
        cases p <;> simp [n0, n1, NodeKind.hasPort]
    · by_cases hy1 : y.node = g.nodes.length + 1
      · rw [hy1, hkg2_n1]
        cases y with | mk nd p =>
          simp only at hy1; subst hy1
          cases p <;> simp [n0, n1, NodeKind.hasPort]
      · have hlt_iff : y.node < g.nodes.length + 2 ↔ y.node < g.nodes.length := by
          constructor
          · intro hlt; exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) hy1)) hy0
          · intro hlt; exact Nat.lt_trans hlt (Nat.lt_add_of_pos_right (by decide))
        constructor
        · rintro ⟨hlt, hp⟩
          have hlt' := hlt_iff.mp hlt
          rw [hkg2_old y.node hlt'] at hp
          have hne_u : y.node ≠ u := fun h' => by
            subst h'; simp [g0, kindOf_kill_same, NodeKind.hasPort] at hp
          have hne_e : y.node ≠ e := fun h' => by
            subst h'; unfold g0 at hp
            rw [kindOf_kill_ne _ (Ne.symm hne), kindOf_kill_same] at hp
            simp [NodeKind.hasPort] at hp
          unfold g0 at hp
          rw [kindOf_kill_ne _ (Ne.symm hne_u), kindOf_kill_ne _ (Ne.symm hne_e)] at hp
          exact Or.inr (Or.inr ⟨hne_e, hne_u, hlt', hp⟩)
        · rintro (rfl | rfl | ⟨hne_e, hne_u, hlt', hp⟩)
          · exact absurd rfl hy0
          · exact absurd rfl hy1
          · refine ⟨hlt_iff.mpr hlt', ?_⟩
            rw [hkg2_old y.node hlt']
            unfold g0
            rw [kindOf_kill_ne _ (Ne.symm hne_u), kindOf_kill_ne _ (Ne.symm hne_e)]
            exact hp
  have hS_cases : ∀ x : Endpoint,
      (g.Active x ∧ x ≠ ⟨e, .prin⟩ ∧ x ≠ ⟨u, .prin⟩) ↔
        (x = o0 ∨ x = o1 ∨ (x.node ≠ e ∧ x.node ≠ u ∧ g.Active x)) := by
    intro x
    constructor
    · rintro ⟨hxA, hxe0, hxu0⟩
      by_cases hxe : x.node = e
      · exfalso
        have hp : x.port = .prin := by
          have hp2 := hxA.2; rw [hxe, hke] at hp2
          cases hpt : x.port with
          | prin => rfl | aux1 => simp [hpt, NodeKind.hasPort] at hp2 | aux2 => simp [hpt, NodeKind.hasPort] at hp2
        apply hxe0; cases x; simp only at hxe hp; subst hxe; subst hp; rfl
      · by_cases hxu : x.node = u
        · cases x with | mk nd p =>
            simp only at hxu; subst hxu
            cases p with
            | prin => exact absurd rfl hxu0
            | aux1 => exact Or.inl rfl
            | aux2 => exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨hxe, hxu, hxA⟩)
    · rintro (rfl | rfl | ⟨hxe, hxu, hxA⟩)
      · exact ⟨huA1, fun h' => hne (congrArg Endpoint.node h').symm, ho0_ne_p⟩
      · exact ⟨huA2, fun h' => hne (congrArg Endpoint.node h').symm, ho1_ne_p⟩
      · exact ⟨hxA, fun h' => hxe (congrArg Endpoint.node h'), fun h' => hxu (congrArg Endpoint.node h')⟩
  have hS_get : ∀ {x}, (g.Active x ∧ x ≠ ⟨e, .prin⟩ ∧ x ≠ ⟨u, .prin⟩) →
      (g.Active (g.get x) ∧ g.get x ≠ ⟨e, .prin⟩ ∧ g.get x ≠ ⟨u, .prin⟩) := by
    intro x ⟨hxA, hxe0, hxu0⟩
    have hnp := h.aux_ne_prin heu heA huA0 hxA hxe0 hxu0
    exact ⟨h.target_active x hxA, hnp.1, hnp.2⟩
  have hψ_mem : ∀ {y}, (splice2 g g2 o0 o1 n0 n1).Active y →
      (g.Active (ψ y) ∧ ψ y ≠ ⟨e, .prin⟩ ∧ ψ y ≠ ⟨u, .prin⟩) := by
    intro y hy
    rw [hactive_iff] at hy
    rw [hS_cases]
    rcases hy with rfl | rfl | ⟨hye, hyu, hyA⟩
    · simp [ψ]
    · simp [ψ, Ne.symm hn_ne]
    · have h0 : y ≠ n0 := fun h' => Nat.ne_of_lt hyA.1 (congrArg Endpoint.node h')
      have h1 : y ≠ n1 := fun h' => Nat.ne_of_lt (Nat.lt_succ_of_lt hyA.1) (congrArg Endpoint.node h')
      simp [ψ, h0, h1, hye, hyu, hyA]
  have hφ_mem : ∀ {x}, (g.Active x ∧ x ≠ ⟨e, .prin⟩ ∧ x ≠ ⟨u, .prin⟩) →
      (splice2 g g2 o0 o1 n0 n1).Active (φ x) := by
    intro x hx
    rw [hS_cases] at hx
    rw [hactive_iff]
    rcases hx with rfl | rfl | ⟨hxe, hxu, hxA⟩
    · simp [φ]
    · simp [φ, Ne.symm ho_ne]
    · have h0 : x ≠ o0 := fun h' => hxu (congrArg Endpoint.node h')
      have h1 : x ≠ o1 := fun h' => hxu (congrArg Endpoint.node h')
      simp [φ, h0, h1, hxe, hxu, hxA]
  have hφψ : ∀ {y}, (splice2 g g2 o0 o1 n0 n1).Active y → φ (ψ y) = y := by
    intro y hy
    rw [hactive_iff] at hy
    rcases hy with rfl | rfl | ⟨_, hyu, hyA⟩
    · simp [φ, ψ]
    · simp [φ, ψ, Ne.symm hn_ne, Ne.symm ho_ne]
    · have hn0 : y ≠ n0 := fun h' => Nat.ne_of_lt hyA.1 (congrArg Endpoint.node h')
      have hn1 : y ≠ n1 := fun h' => Nat.ne_of_lt (Nat.lt_succ_of_lt hyA.1) (congrArg Endpoint.node h')
      have ho0 : y ≠ o0 := fun h' => hyu (congrArg Endpoint.node h')
      have ho1 : y ≠ o1 := fun h' => hyu (congrArg Endpoint.node h')
      simp [φ, ψ, hn0, hn1, ho0, ho1]
  have hψφ : ∀ {x}, (g.Active x ∧ x ≠ ⟨e, .prin⟩ ∧ x ≠ ⟨u, .prin⟩) → ψ (φ x) = x := by
    intro x hx
    rw [hS_cases] at hx
    rcases hx with rfl | rfl | ⟨_, hxu, hxA⟩
    · simp [φ, ψ]
    · simp [φ, ψ, Ne.symm hn_ne, Ne.symm ho_ne]
    · have hn0 : x ≠ n0 := fun h' => Nat.ne_of_lt hxA.1 (congrArg Endpoint.node h')
      have hn1 : x ≠ n1 := fun h' => Nat.ne_of_lt (Nat.lt_succ_of_lt hxA.1) (congrArg Endpoint.node h')
      have ho0 : x ≠ o0 := fun h' => hxu (congrArg Endpoint.node h')
      have ho1 : x ≠ o1 := fun h' => hxu (congrArg Endpoint.node h')
      simp [φ, ψ, hn0, hn1, ho0, ho1]
  have hconj : ∀ {y}, (splice2 g g2 o0 o1 n0 n1).Active y →
      (splice2 g g2 o0 o1 n0 n1).get y = φ (g.get (ψ y)) := by
    intro y hy
    rw [hget y]
    rw [hactive_iff] at hy
    rcases hy with rfl | rfl | ⟨hye, hyu, hyA⟩
    · simp [φ, ψ]
    · simp [φ, ψ, Ne.symm hn_ne]
    · have hn0 : y ≠ n0 := fun h' => Nat.ne_of_lt hyA.1 (congrArg Endpoint.node h')
      have hn1 : y ≠ n1 := fun h' => Nat.ne_of_lt (Nat.lt_succ_of_lt hyA.1) (congrArg Endpoint.node h')
      have hψy : ψ y = y := by simp [ψ, hn0, hn1]
      rw [hψy]
      simp only [hn0, hn1, ↓reduceIte]
      by_cases hg0' : g.get y = o0
      · have hy_eq : y = g.get o0 := by rw [← hg0', h.symm y hyA]
        have hne0 : g.get o0 ≠ o0 := fun h' => hyu (by rw [hy_eq, h'])
        have hne1 : g.get o0 ≠ o1 := fun h' => hyu (by rw [hy_eq, h'])
        rw [hg0']
        simp only [φ, hy_eq, hne0, hne1, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      · by_cases hg1' : g.get y = o1
        · have hy_eq : y = g.get o1 := by rw [← hg1', h.symm y hyA]
          have hne0 : g.get o1 ≠ o0 := fun h' => hyu (by rw [hy_eq, h'])
          have hne1 : g.get o1 ≠ o1 := fun h' => hyu (by rw [hy_eq, h'])
          have hne01 : y ≠ g.get o0 := fun h' => hg0' (by rw [h', h.symm o0 huA1])
          rw [hg1']
          rw [hy_eq] at hne01
          simp only [φ, Ne.symm ho_ne, hy_eq, hne0, hne1, hne01, ne_eq, not_false_eq_true,
            and_self, false_and, ↓reduceIte]
        · have hne0 : y ≠ g.get o0 := fun h' => hg0' (by rw [h', h.symm o0 huA1])
          have hne1 : y ≠ g.get o1 := fun h' => hg1' (by rw [h', h.symm o1 huA2])
          simp only [hne0, hne1, false_and, ↓reduceIte]
          rw [hg2_get_old y hyA.1 hye hyu]
          simp only [φ, hg0', hg1', ↓reduceIte]
  refine {
    root_pos := by rw [splice2_length, hg2_len]; exact Nat.lt_trans h.root_pos (Nat.lt_add_of_pos_right (by decide))
    root_kind := by
      rw [kindOf_splice2, hkg2_old 0 h.root_pos]
      unfold g0; rw [kindOf_kill_ne _ hu0, kindOf_kill_ne _ he0, h.root_kind]
    root_unique := fun i hi hki => by
      rw [splice2_length, hg2_len] at hi
      rw [kindOf_splice2] at hki
      by_cases hi1 : i = g.nodes.length + 1
      · subst hi1; rw [hkg2_n1] at hki; cases hki
      · by_cases hi0 : i = g.nodes.length
        · subst hi0; rw [hkg2_n0] at hki; cases hki
        · have hlt : i < g.nodes.length :=
            Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hi1)) hi0
          rw [hkg2_old i hlt] at hki
          by_cases hiu : i = u
          · subst hiu; simp [g0, kindOf_kill_same] at hki
          · by_cases hie : i = e
            · subst hie; unfold g0 at hki; rw [kindOf_kill_ne _ (Ne.symm hiu), kindOf_kill_same] at hki; cases hki
            · unfold g0 at hki; rw [kindOf_kill_ne _ (Ne.symm hiu), kindOf_kill_ne _ (Ne.symm hie)] at hki
              exact h.root_unique i hlt hki
    target_active := fun y hy => by
      rw [hconj hy]; exact hφ_mem (hS_get (hψ_mem hy))
    no_self_loop := fun y hy => by
      rw [hconj hy]
      intro heq
      apply h.no_self_loop (ψ y) (hψ_mem hy).1
      have := congrArg ψ heq
      rwa [hψφ (hS_get (hψ_mem hy))] at this
    symm := fun y hy => by
      have hty : (splice2 g g2 o0 o1 n0 n1).Active (φ (g.get (ψ y))) := hφ_mem (hS_get (hψ_mem hy))
      rw [hconj hy, hconj hty, hψφ (hS_get (hψ_mem hy)), h.symm (ψ y) (hψ_mem hy).1, hφψ hy]
  }

/-! ### Exact `get` Characterization of `splice4` -/

/-- Exact edge lookup after one `connectSplice4` call. -/
theorem get_connectSplice4 (g acc : Net) {o0 o1 o2 o3 n0 n1 n2 n3 o n : Endpoint}
    (hn : n.node < acc.nodes.length) (hnbr : (g.get o).node < acc.nodes.length)
    (hne_nnbr : n ≠ g.get o) (x : Endpoint) :
    (connectSplice4 g acc o0 o1 o2 o3 n0 n1 n2 n3 o n).get x =
      if x = n then
        (if g.get o = o0 then n0 else if g.get o = o1 then n1
         else if g.get o = o2 then n2 else if g.get o = o3 then n3 else g.get o)
      else if x = g.get o ∧ g.get o ≠ o0 ∧ g.get o ≠ o1 ∧ g.get o ≠ o2 ∧ g.get o ≠ o3 then n
      else acc.get x := by
  unfold connectSplice4
  dsimp only
  by_cases his : g.get o = o0 ∨ g.get o = o1 ∨ g.get o = o2 ∨ g.get o = o3
  · have hb : (g.get o == o0 || g.get o == o1 || g.get o == o2 || g.get o == o3) = true := by
      rcases his with h | h | h | h <;> simp [h]
    have hnot : ¬ (g.get o ≠ o0 ∧ g.get o ≠ o1 ∧ g.get o ≠ o2 ∧ g.get o ≠ o3) := by
      rcases his with h | h | h | h <;> simp [h]
    simp only [hb, ↓reduceIte]
    by_cases hxn : x = n
    · subst hxn; rw [get_setPort_same _ hn]; simp
    · rw [get_setPort_ne _ (Ne.symm hxn)]
      simp [hxn, hnot]
  · push Not at his
    rcases his with ⟨h0, h1, h2, h3⟩
    have hb : (g.get o == o0 || g.get o == o1 || g.get o == o2 || g.get o == o3) = false := by
      simp [h0, h1, h2, h3]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    by_cases hxn : x = n
    · subst hxn
      rw [get_setPort_ne _ (Ne.symm hne_nnbr), get_setPort_same _ hn]
      simp
    · by_cases hxnbr : x = g.get o
      · subst hxnbr
        rw [get_setPort_same _ (by simp [hnbr])]
        simp [hxn, h0, h1, h2, h3]
      · rw [get_setPort_ne _ (Ne.symm hxnbr), get_setPort_ne _ (Ne.symm hxn)]
        simp [hxn, hxnbr]

/-- Exact edge lookup after `splice4 g gNew o0 o1 o2 o3 n0 n1 n2 n3`. -/
theorem get_splice4 {g gNew : Net} {o0 o1 o2 o3 n0 n1 n2 n3 : Endpoint}
    (hWF : g.WellFormed)
    (ho0 : g.Active o0) (ho1 : g.Active o1) (ho2 : g.Active o2) (ho3 : g.Active o3)
    (ho01 : o0 ≠ o1) (ho02 : o0 ≠ o2) (ho03 : o0 ≠ o3)
    (ho12 : o1 ≠ o2) (ho13 : o1 ≠ o3) (ho23 : o2 ≠ o3)
    (hn0 : n0.node < gNew.nodes.length) (hn1 : n1.node < gNew.nodes.length)
    (hn2 : n2.node < gNew.nodes.length) (hn3 : n3.node < gNew.nodes.length)
    (hn01 : n0 ≠ n1) (hn02 : n0 ≠ n2) (hn03 : n0 ≠ n3)
    (hn12 : n1 ≠ n2) (hn13 : n1 ≠ n3) (hn23 : n2 ≠ n3)
    (hfresh : ∀ e, g.Active e → e.node < g.nodes.length → e ≠ n0 ∧ e ≠ n1 ∧ e ≠ n2 ∧ e ≠ n3)
    (hlen : g.nodes.length ≤ gNew.nodes.length)
    (x : Endpoint) :
    (splice4 g gNew o0 o1 o2 o3 n0 n1 n2 n3).get x =
      let map4 (e : Endpoint) : Endpoint :=
        if e = o0 then n0 else if e = o1 then n1 else if e = o2 then n2 else if e = o3 then n3 else e
      if x = n0 then map4 (g.get o0)
      else if x = n1 then map4 (g.get o1)
      else if x = n2 then map4 (g.get o2)
      else if x = n3 then map4 (g.get o3)
      else if x = g.get o0 ∧ g.get o0 ≠ o0 ∧ g.get o0 ≠ o1 ∧ g.get o0 ≠ o2 ∧ g.get o0 ≠ o3 then n0
      else if x = g.get o1 ∧ g.get o1 ≠ o0 ∧ g.get o1 ≠ o1 ∧ g.get o1 ≠ o2 ∧ g.get o1 ≠ o3 then n1
      else if x = g.get o2 ∧ g.get o2 ≠ o0 ∧ g.get o2 ≠ o1 ∧ g.get o2 ≠ o2 ∧ g.get o2 ≠ o3 then n2
      else if x = g.get o3 ∧ g.get o3 ≠ o0 ∧ g.get o3 ≠ o1 ∧ g.get o3 ≠ o2 ∧ g.get o3 ≠ o3 then n3
      else gNew.get x := by
  have ht0 := hWF.target_active o0 ho0
  have ht1 := hWF.target_active o1 ho1
  have ht2 := hWF.target_active o2 ho2
  have ht3 := hWF.target_active o3 ho3
  have hf0 := hfresh (g.get o0) ht0 ht0.1
  have hf1 := hfresh (g.get o1) ht1 ht1.1
  have hf2 := hfresh (g.get o2) ht2 ht2.1
  have hf3 := hfresh (g.get o3) ht3 ht3.1
  have hg01 := hWF.get_ne_of_ne ho0 ho1 ho01
  have hg02 := hWF.get_ne_of_ne ho0 ho2 ho02
  have hg03 := hWF.get_ne_of_ne ho0 ho3 ho03
  have hg12 := hWF.get_ne_of_ne ho1 ho2 ho12
  have hg13 := hWF.get_ne_of_ne ho1 ho3 ho13
  have hg23 := hWF.get_ne_of_ne ho2 ho3 ho23
  unfold splice4
  rw [get_connectSplice4 g _ (by simp [hn3]) (by simp; exact Nat.lt_of_lt_of_le ht3.1 hlen) (Ne.symm hf3.2.2.2)]
  rw [get_connectSplice4 g _ (by simp [hn2]) (by simp; exact Nat.lt_of_lt_of_le ht2.1 hlen) (Ne.symm hf2.2.2.1)]
  rw [get_connectSplice4 g _ (by simp [hn1]) (by simp; exact Nat.lt_of_lt_of_le ht1.1 hlen) (Ne.symm hf1.2.1)]
  rw [get_connectSplice4 g _ hn0 (Nat.lt_of_lt_of_le ht0.1 hlen) (Ne.symm hf0.1)]
  by_cases hx0 : x = n0
  · subst hx0; simp [hn01, hn02, hn03, hf1.1.symm, hf2.1.symm, hf3.1.symm]
  · by_cases hx1 : x = n1
    · subst hx1; simp [hx0, hn12, hn13, hf2.2.1.symm, hf3.2.1.symm]
    · by_cases hx2 : x = n2
      · subst hx2; simp [hx0, hx1, hn23, hf3.2.2.1.symm]
      · by_cases hx3 : x = n3
        · subst hx3; simp [hx0, hx1, hx2]
        · by_cases hxg0 : x = g.get o0
          · subst hxg0; simp [hx0, hx1, hx2, hx3, hg01, hg02, hg03]
          · by_cases hxg1 : x = g.get o1
            · subst hxg1; simp [hx0, hx1, hx2, hx3, hxg0, hg12, hg13]
            · by_cases hxg2 : x = g.get o2
              · subst hxg2; simp [hx0, hx1, hx2, hx3, hxg0, hxg1, hg23]
              · simp [hx0, hx1, hx2, hx3, hxg0, hxg1, hxg2]

/-! ### Rules 3 & 4: `stepFanLam` and `stepFanApp` preserve `WellFormed` -/

private def stepCommute (g : Net) (f u : NodeId) (k : NodeKind) : Net :=
  let g0 := (g.kill f).kill u
  let (g1, u₁) := g0.alloc k
  let (g2, u₂) := g1.alloc k
  let (g3, d₁) := g2.alloc .fan
  let (g4, d₂) := g3.alloc .fan
  let g5 := ((((g4.wire ⟨u₁, .aux1⟩ ⟨d₁, .aux1⟩).wire ⟨u₂, .aux1⟩ ⟨d₁, .aux2⟩).wire
    ⟨u₁, .aux2⟩ ⟨d₂, .aux1⟩).wire ⟨u₂, .aux2⟩ ⟨d₂, .aux2⟩)
  splice4 g g5
    ⟨f, .aux1⟩ ⟨f, .aux2⟩ ⟨u, .aux1⟩ ⟨u, .aux2⟩
    ⟨u₁, .prin⟩ ⟨u₂, .prin⟩ ⟨d₁, .prin⟩ ⟨d₂, .prin⟩

private theorem stepCommute_wellFormed {g : Net} (h : g.WellFormed) {f u : NodeId} {k : NodeKind}
    (hne : f ≠ u) (hkf : g.kindOf f = .fan) (hku : g.kindOf u = k)
    (hk : k = .lam ∨ k = .app)
    (hfu : g.get ⟨f, .prin⟩ = ⟨u, .prin⟩) :
    (stepCommute g f u k).WellFormed := by
  have hk_port : ∀ p : Port, k.hasPort p = true := by
    intro p; rcases hk with rfl | rfl <;> cases p <;> rfl
  have hk_ne_dead : k ≠ .dead := by rcases hk with rfl | rfl <;> decide
  have hk_ne_root : k ≠ .root := by rcases hk with rfl | rfl <;> decide
  have hf_lt : f < g.nodes.length := h.active_of_kindOf_ne_dead (by simp [hkf])
  have hu_lt : u < g.nodes.length := h.active_of_kindOf_ne_dead (by rw [hku]; exact hk_ne_dead)
  have hf0 : f ≠ 0 := fun h0 => by subst h0; rw [h.root_kind] at hkf; cases hkf
  have hu0 : u ≠ 0 := fun h0 => by subst h0; rw [h.root_kind] at hku; exact hk_ne_root hku.symm
  have hfA0 : g.Active ⟨f, .prin⟩ := ⟨hf_lt, by simp [hkf, NodeKind.hasPort]⟩
  have hfA1 : g.Active ⟨f, .aux1⟩ := ⟨hf_lt, by simp [hkf, NodeKind.hasPort]⟩
  have hfA2 : g.Active ⟨f, .aux2⟩ := ⟨hf_lt, by simp [hkf, NodeKind.hasPort]⟩
  have huA0 : g.Active ⟨u, .prin⟩ := ⟨hu_lt, by rw [hku]; exact hk_port .prin⟩
  have huA1 : g.Active ⟨u, .aux1⟩ := ⟨hu_lt, by rw [hku]; exact hk_port .aux1⟩
  have huA2 : g.Active ⟨u, .aux2⟩ := ⟨hu_lt, by rw [hku]; exact hk_port .aux2⟩
  unfold stepCommute
  dsimp only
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
  rw [hu1_id, hu2_id, hd1_id, hd2_id]
  let id0 : Nat := g.nodes.length
  let id1 : Nat := g.nodes.length + 1
  let id2 : Nat := g.nodes.length + 2
  let id3 : Nat := g.nodes.length + 3
  set g5 := ((((g4.wire ⟨id0, .aux1⟩ ⟨id2, .aux1⟩).wire ⟨id1, .aux1⟩ ⟨id2, .aux2⟩).wire
    ⟨id0, .aux2⟩ ⟨id3, .aux1⟩).wire ⟨id1, .aux2⟩ ⟨id3, .aux2⟩)
  have hg5_len : g5.nodes.length = g.nodes.length + 4 := by simp [g5, hg4_len]
  have hkg5 : ∀ i, g5.kindOf i = g4.kindOf i := fun i => by simp [g5]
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
  -- Helper for `get` on `g5`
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
  let o0 : Endpoint := ⟨f, .aux1⟩
  let o1 : Endpoint := ⟨f, .aux2⟩
  let o2 : Endpoint := ⟨u, .aux1⟩
  let o3 : Endpoint := ⟨u, .aux2⟩
  let n0 : Endpoint := ⟨id0, .prin⟩
  let n1 : Endpoint := ⟨id1, .prin⟩
  let n2 : Endpoint := ⟨id2, .prin⟩
  let n3 : Endpoint := ⟨id3, .prin⟩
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
  let IntPort (y : Endpoint) : Prop :=
    y = ⟨id0, .aux1⟩ ∨ y = ⟨id2, .aux1⟩ ∨ y = ⟨id1, .aux1⟩ ∨ y = ⟨id2, .aux2⟩ ∨
    y = ⟨id0, .aux2⟩ ∨ y = ⟨id3, .aux1⟩ ∨ y = ⟨id1, .aux2⟩ ∨ y = ⟨id3, .aux2⟩
  let ExtPort (y : Endpoint) : Prop :=
    y = n0 ∨ y = n1 ∨ y = n2 ∨ y = n3 ∨ (y.node ≠ f ∧ y.node ≠ u ∧ g.Active y)
  have hactive_iff : ∀ y : Endpoint,
      (splice4 g g5 o0 o1 o2 o3 n0 n1 n2 n3).Active y ↔ (IntPort y ∨ ExtPort y) := by
    intro y
    unfold Active
    rw [splice4_length, kindOf_splice4, hg5_len, hkg5]
    by_cases h0 : y.node = id0
    · rw [h0, hkg4_id0]
      cases y with | mk nd p =>
        simp only at h0; subst h0
        cases p <;> simp [IntPort, ExtPort, n0, hk_port, id0]
    · by_cases h1 : y.node = id1
      · rw [h1, hkg4_id1]
        cases y with | mk nd p =>
          simp only at h1; subst h1
          cases p <;> simp [IntPort, ExtPort, n1, hk_port, id1]
      · by_cases h2 : y.node = id2
        · rw [h2, hkg4_id2]
          cases y with | mk nd p =>
            simp only at h2; subst h2
            cases p <;> simp [IntPort, ExtPort, n2, NodeKind.hasPort, id2]
        · by_cases h3 : y.node = id3
          · rw [h3, hkg4_id3]
            cases y with | mk nd p =>
              simp only at h3; subst h3
              cases p <;> simp [IntPort, ExtPort, n3, NodeKind.hasPort, id3]
          · have hlt_iff : y.node < g.nodes.length + 4 ↔ y.node < g.nodes.length := by
              dsimp [id0, id1, id2, id3, NodeId] at h0 h1 h2 h3 ⊢; omega
            have hnotInt : ¬ IntPort y := by
              rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
                first | exact h0 rfl | exact h1 rfl | exact h2 rfl | exact h3 rfl
            constructor
            · rintro ⟨hlt, hp⟩
              have hlt' := hlt_iff.mp hlt
              rw [hkg4_old y.node hlt'] at hp
              have hne_u : y.node ≠ u := fun h' => by
                subst h'; simp [g0, kindOf_kill_same, NodeKind.hasPort] at hp
              have hne_f : y.node ≠ f := fun h' => by
                subst h'; unfold g0 at hp
                rw [kindOf_kill_ne _ (Ne.symm hne), kindOf_kill_same] at hp
                simp [NodeKind.hasPort] at hp
              unfold g0 at hp
              rw [kindOf_kill_ne _ (Ne.symm hne_u), kindOf_kill_ne _ (Ne.symm hne_f)] at hp
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hne_f, hne_u, hlt', hp⟩))))
            · rintro (hI | hE)
              · exact absurd hI hnotInt
              · rcases hE with rfl | rfl | rfl | rfl | ⟨hne_f, hne_u, hlt', hp⟩
                · exact absurd rfl h0
                · exact absurd rfl h1
                · exact absurd rfl h2
                · exact absurd rfl h3
                · refine ⟨hlt_iff.mpr hlt', ?_⟩
                  rw [hkg4_old y.node hlt']
                  unfold g0
                  rw [kindOf_kill_ne _ (Ne.symm hne_u), kindOf_kill_ne _ (Ne.symm hne_f)]
                  exact hp
  -- On `IntPort`, `g'.get` simply swaps the 4 internal pairs.
  have hget_int_eq_g5 : ∀ {y}, IntPort y →
      (splice4 g g5 o0 o1 o2 o3 n0 n1 n2 n3).get y = g5.get y := by
    intro y hy
    rw [hget y]
    have hy_ge : g.nodes.length ≤ y.node := by
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp [id0, id1, id2, id3] <;> omega
    have hy_np : y.port ≠ .prin := by
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (intro h'; cases h')
    have hyn0 : y ≠ n0 := fun h' => hy_np (congrArg Endpoint.port h')
    have hyn1 : y ≠ n1 := fun h' => hy_np (congrArg Endpoint.port h')
    have hyn2 : y ≠ n2 := fun h' => hy_np (congrArg Endpoint.port h')
    have hyn3 : y ≠ n3 := fun h' => hy_np (congrArg Endpoint.port h')
    have hyg0 : y ≠ g.get o0 := fun h' => by
      have h1 := (h.target_active o0 hfA1).1; rw [← h'] at h1; exact Nat.not_lt.mpr hy_ge h1
    have hyg1 : y ≠ g.get o1 := fun h' => by
      have h1 := (h.target_active o1 hfA2).1; rw [← h'] at h1; exact Nat.not_lt.mpr hy_ge h1
    have hyg2 : y ≠ g.get o2 := fun h' => by
      have h1 := (h.target_active o2 huA1).1; rw [← h'] at h1; exact Nat.not_lt.mpr hy_ge h1
    have hyg3 : y ≠ g.get o3 := fun h' => by
      have h1 := (h.target_active o3 huA2).1; rw [← h'] at h1; exact Nat.not_lt.mpr hy_ge h1
    simp only [hyn0, hyn1, hyn2, hyn3, hyg0, hyg1, hyg2, hyg3, false_and, ↓reduceIte]
  have hint_props : ∀ {y}, IntPort y →
      IntPort ((splice4 g g5 o0 o1 o2 o3 n0 n1 n2 n3).get y) ∧
      (splice4 g g5 o0 o1 o2 o3 n0 n1 n2 n3).get y ≠ y ∧
      (splice4 g g5 o0 o1 o2 o3 n0 n1 n2 n3).get
        ((splice4 g g5 o0 o1 o2 o3 n0 n1 n2 n3).get y) = y := by
    intro y hy
    have hi01 : id0 ≠ id1 := by dsimp [id0, id1]; omega
    have hi02 : id0 ≠ id2 := by dsimp [id0, id2]; omega
    have hi03 : id0 ≠ id3 := by dsimp [id0, id3]; omega
    have hi12 : id1 ≠ id2 := by dsimp [id1, id2]; omega
    have hi13 : id1 ≠ id3 := by dsimp [id1, id3]; omega
    have hi23 : id2 ≠ id3 := by dsimp [id2, id3]; omega
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 : (splice4 g g5 o0 o1 o2 o3 n0 n1 n2 n3).get ⟨id0, .aux1⟩ = ⟨id2, .aux1⟩ := by
        rw [hget_int_eq_g5 (Or.inl rfl), h_wire_get]; simp [hi01, hi03]
      have h2 : (splice4 g g5 o0 o1 o2 o3 n0 n1 n2 n3).get ⟨id2, .aux1⟩ = ⟨id0, .aux1⟩ := by
        rw [hget_int_eq_g5 (Or.inr (Or.inl rfl)), h_wire_get]; simp [hi02.symm, hi12.symm, hi23]
      exact ⟨by rw [h1]; exact Or.inr (Or.inl rfl), by rw [h1]; intro h'; exact hi02 (congrArg Endpoint.node h').symm, by rw [h1, h2]⟩
    · have h1 : (splice4 g g5 o0 o1 o2 o3 n0 n1 n2 n3).get ⟨id2, .aux1⟩ = ⟨id0, .aux1⟩ := by
        rw [hget_int_eq_g5 (Or.inr (Or.inl rfl)), h_wire_get]; simp [hi02.symm, hi12.symm, hi23]
      have h2 : (splice4 g g5 o0 o1 o2 o3 n0 n1 n2 n3).get ⟨id0, .aux1⟩ = ⟨id2, .aux1⟩ := by
        rw [hget_int_eq_g5 (Or.inl rfl), h_wire_get]; simp [hi01, hi03]
      exact ⟨by rw [h1]; exact Or.inl rfl, by rw [h1]; intro h'; exact hi02 (congrArg Endpoint.node h'), by rw [h1, h2]⟩
    · have h1 : (splice4 g g5 o0 o1 o2 o3 n0 n1 n2 n3).get ⟨id1, .aux1⟩ = ⟨id2, .aux2⟩ := by
        rw [hget_int_eq_g5 (Or.inr (Or.inr (Or.inl rfl))), h_wire_get]; simp [hi13]
      have h2 : (splice4 g g5 o0 o1 o2 o3 n0 n1 n2 n3).get ⟨id2, .aux2⟩ = ⟨id1, .aux1⟩ := by
        rw [hget_int_eq_g5 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), h_wire_get]; simp [hi02.symm, hi12.symm, hi23]
      exact ⟨by rw [h1]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl))), by rw [h1]; intro h'; exact hi12 (congrArg Endpoint.node h').symm, by rw [h1, h2]⟩
    · have h1 : (splice4 g g5 o0 o1 o2 o3 n0 n1 n2 n3).get ⟨id2, .aux2⟩ = ⟨id1, .aux1⟩ := by
        rw [hget_int_eq_g5 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), h_wire_get]; simp [hi02.symm, hi12.symm, hi23]
      have h2 : (splice4 g g5 o0 o1 o2 o3 n0 n1 n2 n3).get ⟨id1, .aux1⟩ = ⟨id2, .aux2⟩ := by
        rw [hget_int_eq_g5 (Or.inr (Or.inr (Or.inl rfl))), h_wire_get]; simp [hi13]
      exact ⟨by rw [h1]; exact Or.inr (Or.inr (Or.inl rfl)), by rw [h1]; intro h'; exact hi12 (congrArg Endpoint.node h'), by rw [h1, h2]⟩
    · have h1 : (splice4 g g5 o0 o1 o2 o3 n0 n1 n2 n3).get ⟨id0, .aux2⟩ = ⟨id3, .aux1⟩ := by
        rw [hget_int_eq_g5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), h_wire_get]; simp [hi01, hi03]
      have h2 : (splice4 g g5 o0 o1 o2 o3 n0 n1 n2 n3).get ⟨id3, .aux1⟩ = ⟨id0, .aux2⟩ := by
        rw [hget_int_eq_g5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), h_wire_get]; simp
      exact ⟨by rw [h1]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), by rw [h1]; intro h'; exact hi03 (congrArg Endpoint.node h').symm, by rw [h1, h2]⟩
    · have h1 : (splice4 g g5 o0 o1 o2 o3 n0 n1 n2 n3).get ⟨id3, .aux1⟩ = ⟨id0, .aux2⟩ := by
        rw [hget_int_eq_g5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), h_wire_get]; simp
      have h2 : (splice4 g g5 o0 o1 o2 o3 n0 n1 n2 n3).get ⟨id0, .aux2⟩ = ⟨id3, .aux1⟩ := by
        rw [hget_int_eq_g5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), h_wire_get]; simp [hi01, hi03]
      exact ⟨by rw [h1]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by rw [h1]; intro h'; exact hi03 (congrArg Endpoint.node h'), by rw [h1, h2]⟩
    · have h1 : (splice4 g g5 o0 o1 o2 o3 n0 n1 n2 n3).get ⟨id1, .aux2⟩ = ⟨id3, .aux2⟩ := by
        rw [hget_int_eq_g5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), h_wire_get]; simp
      have h2 : (splice4 g g5 o0 o1 o2 o3 n0 n1 n2 n3).get ⟨id3, .aux2⟩ = ⟨id1, .aux2⟩ := by
        rw [hget_int_eq_g5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))), h_wire_get]; simp [hi13.symm]
      exact ⟨by rw [h1]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))), by rw [h1]; intro h'; exact hi13 (congrArg Endpoint.node h').symm, by rw [h1, h2]⟩
    · have h1 : (splice4 g g5 o0 o1 o2 o3 n0 n1 n2 n3).get ⟨id3, .aux2⟩ = ⟨id1, .aux2⟩ := by
        rw [hget_int_eq_g5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))), h_wire_get]; simp [hi13.symm]
      have h2 : (splice4 g g5 o0 o1 o2 o3 n0 n1 n2 n3).get ⟨id1, .aux2⟩ = ⟨id3, .aux2⟩ := by
        rw [hget_int_eq_g5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), h_wire_get]; simp
      exact ⟨by rw [h1]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), by rw [h1]; intro h'; exact hi13 (congrArg Endpoint.node h'), by rw [h1, h2]⟩
  -- On `ExtPort`, `g'.get` is conjugate to `g.get` via `φ` / `ψ`.
  let φ : Endpoint → Endpoint := fun x =>
    if x = o0 then n0 else if x = o1 then n1 else if x = o2 then n2 else if x = o3 then n3 else x
  let ψ : Endpoint → Endpoint := fun y =>
    if y = n0 then o0 else if y = n1 then o1 else if y = n2 then o2 else if y = n3 then o3 else y
  have hS_cases : ∀ x : Endpoint,
      (g.Active x ∧ x ≠ ⟨f, .prin⟩ ∧ x ≠ ⟨u, .prin⟩) ↔
        (x = o0 ∨ x = o1 ∨ x = o2 ∨ x = o3 ∨ (x.node ≠ f ∧ x.node ≠ u ∧ g.Active x)) := by
    intro x
    constructor
    · rintro ⟨hxA, hxf0, hxu0⟩
      by_cases hxf : x.node = f
      · cases x with | mk nd p =>
          simp only at hxf; subst hxf
          cases p with
          | prin => exact absurd rfl hxf0
          | aux1 => exact Or.inl rfl
          | aux2 => exact Or.inr (Or.inl rfl)
      · by_cases hxu : x.node = u
        · cases x with | mk nd p =>
            simp only at hxu; subst hxu
            cases p with
            | prin => exact absurd rfl hxu0
            | aux1 => exact Or.inr (Or.inr (Or.inl rfl))
            | aux2 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hxf, hxu, hxA⟩)))
    · rintro (rfl | rfl | rfl | rfl | ⟨hxf, hxu, hxA⟩)
      · exact ⟨hfA1, (by intro h'; dsimp [o0] at h'; cases h'), fun h' => hne (congrArg Endpoint.node h')⟩
      · exact ⟨hfA2, (by intro h'; dsimp [o1] at h'; cases h'), fun h' => hne (congrArg Endpoint.node h')⟩
      · exact ⟨huA1, fun h' => hne (congrArg Endpoint.node h').symm, (by intro h'; dsimp [o2] at h'; cases h')⟩
      · exact ⟨huA2, fun h' => hne (congrArg Endpoint.node h').symm, (by intro h'; dsimp [o3] at h'; cases h')⟩
      · exact ⟨hxA, fun h' => hxf (congrArg Endpoint.node h'), fun h' => hxu (congrArg Endpoint.node h')⟩
  have hS_get : ∀ {x}, (g.Active x ∧ x ≠ ⟨f, .prin⟩ ∧ x ≠ ⟨u, .prin⟩) →
      (g.Active (g.get x) ∧ g.get x ≠ ⟨f, .prin⟩ ∧ g.get x ≠ ⟨u, .prin⟩) := by
    intro x ⟨hxA, hxf0, hxu0⟩
    have hnp := h.aux_ne_prin hfu hfA0 huA0 hxA hxf0 hxu0
    exact ⟨h.target_active x hxA, hnp.1, hnp.2⟩
  have hψ_mem : ∀ {y}, ExtPort y →
      (g.Active (ψ y) ∧ ψ y ≠ ⟨f, .prin⟩ ∧ ψ y ≠ ⟨u, .prin⟩) := by
    intro y hy
    rw [hS_cases]
    rcases hy with rfl | rfl | rfl | rfl | ⟨hyf, hyu, hyA⟩
    · simp [ψ]
    · simp [ψ, hn01.symm]
    · simp [ψ, hn02.symm, hn12.symm]
    · simp [ψ, hn03.symm, hn13.symm, hn23.symm]
    · have hf' := hfresh y hyA hyA.1
      simp [ψ, hf'.1, hf'.2.1, hf'.2.2.1, hf'.2.2.2, hyf, hyu, hyA]
  have hφ_mem : ∀ {x}, (g.Active x ∧ x ≠ ⟨f, .prin⟩ ∧ x ≠ ⟨u, .prin⟩) → ExtPort (φ x) := by
    intro x hx
    rw [hS_cases] at hx
    rcases hx with rfl | rfl | rfl | rfl | ⟨hxf, hxu, hxA⟩
    · simp [φ, ExtPort]
    · simp [φ, ExtPort, ho01.symm]
    · simp [φ, ExtPort, ho02.symm, ho12.symm]
    · simp [φ, ExtPort, ho03.symm, ho13.symm, ho23.symm]
    · have h0 : x ≠ o0 := fun h' => hxf (congrArg Endpoint.node h')
      have h1 : x ≠ o1 := fun h' => hxf (congrArg Endpoint.node h')
      have h2 : x ≠ o2 := fun h' => hxu (congrArg Endpoint.node h')
      have h3 : x ≠ o3 := fun h' => hxu (congrArg Endpoint.node h')
      simp [φ, ExtPort, h0, h1, h2, h3, hxf, hxu, hxA]
  have hφψ : ∀ {y}, ExtPort y → φ (ψ y) = y := by
    intro y hy
    rcases hy with rfl | rfl | rfl | rfl | ⟨hyf, hyu, hyA⟩
    · simp [φ, ψ]
    · simp [φ, ψ, hn01.symm, ho01.symm]
    · simp [φ, ψ, hn02.symm, hn12.symm, ho02.symm, ho12.symm]
    · simp [φ, ψ, hn03.symm, hn13.symm, hn23.symm, ho03.symm, ho13.symm, ho23.symm]
    · have hf' := hfresh y hyA hyA.1
      have h0 : y ≠ o0 := fun h' => hyf (congrArg Endpoint.node h')
      have h1 : y ≠ o1 := fun h' => hyf (congrArg Endpoint.node h')
      have h2 : y ≠ o2 := fun h' => hyu (congrArg Endpoint.node h')
      have h3 : y ≠ o3 := fun h' => hyu (congrArg Endpoint.node h')
      simp [φ, ψ, hf'.1, hf'.2.1, hf'.2.2.1, hf'.2.2.2, h0, h1, h2, h3]
  have hψφ : ∀ {x}, (g.Active x ∧ x ≠ ⟨f, .prin⟩ ∧ x ≠ ⟨u, .prin⟩) → ψ (φ x) = x := by
    intro x hx
    rw [hS_cases] at hx
    rcases hx with rfl | rfl | rfl | rfl | ⟨hxf, hxu, hxA⟩
    · simp [φ, ψ]
    · simp [φ, ψ, hn01.symm, ho01.symm]
    · simp [φ, ψ, hn02.symm, hn12.symm, ho02.symm, ho12.symm]
    · simp [φ, ψ, hn03.symm, hn13.symm, hn23.symm, ho03.symm, ho13.symm, ho23.symm]
    · have hf' := hfresh x hxA hxA.1
      have h0 : x ≠ o0 := fun h' => hxf (congrArg Endpoint.node h')
      have h1 : x ≠ o1 := fun h' => hxf (congrArg Endpoint.node h')
      have h2 : x ≠ o2 := fun h' => hxu (congrArg Endpoint.node h')
      have h3 : x ≠ o3 := fun h' => hxu (congrArg Endpoint.node h')
      simp [φ, ψ, hf'.1, hf'.2.1, hf'.2.2.1, hf'.2.2.2, h0, h1, h2, h3]
  have hconj : ∀ {y}, ExtPort y →
      (splice4 g g5 o0 o1 o2 o3 n0 n1 n2 n3).get y = φ (g.get (ψ y)) := by
    intro y hy
    rw [hget y]
    dsimp only
    rcases hy with rfl | rfl | rfl | rfl | ⟨hyf, hyu, hyA⟩
    · simp [φ, ψ]
    · simp [φ, ψ, hn01.symm]
    · simp [φ, ψ, hn02.symm, hn12.symm]
    · simp [φ, ψ, hn03.symm, hn13.symm, hn23.symm]
    · have hf' := hfresh y hyA hyA.1
      have hψy : ψ y = y := by simp [ψ, hf'.1, hf'.2.1, hf'.2.2.1, hf'.2.2.2]
      rw [hψy]
      simp only [hf'.1, hf'.2.1, hf'.2.2.1, hf'.2.2.2, ↓reduceIte]
      have hy_ne_o : y ≠ o0 ∧ y ≠ o1 ∧ y ≠ o2 ∧ y ≠ o3 :=
        ⟨fun h' => hyf (congrArg Endpoint.node h'), fun h' => hyf (congrArg Endpoint.node h'),
         fun h' => hyu (congrArg Endpoint.node h'), fun h' => hyu (congrArg Endpoint.node h')⟩
      by_cases hg0 : g.get y = o0
      · have hy_eq : y = g.get o0 := by rw [← hg0, h.symm y hyA]
        rw [hg0]
        rw [hy_eq] at hy_ne_o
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
                have hlt : (y.node : Nat) < g.nodes.length := hyA.1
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
              rw [hg4_get_old y hyA.1 hyf hyu]
              simp only [φ, hg0, hg1, hg2, hg3, ↓reduceIte]
  refine {
    root_pos := by rw [splice4_length, hg5_len]; exact Nat.lt_trans h.root_pos (Nat.lt_add_of_pos_right (by decide))
    root_kind := by
      rw [kindOf_splice4, hkg5, hkg4_old 0 h.root_pos]
      unfold g0; rw [kindOf_kill_ne _ hu0, kindOf_kill_ne _ hf0, h.root_kind]
    root_unique := fun i hi hki => by
      rw [splice4_length, hg5_len] at hi
      rw [kindOf_splice4, hkg5] at hki
      by_cases hi3 : i = id3
      · subst hi3; rw [hkg4_id3] at hki; cases hki
      · by_cases hi2 : i = id2
        · subst hi2; rw [hkg4_id2] at hki; cases hki
        · by_cases hi1 : i = id1
          · subst hi1; rw [hkg4_id1] at hki; exact absurd hki hk_ne_root
          · by_cases hi0 : i = id0
            · subst hi0; rw [hkg4_id0] at hki; exact absurd hki hk_ne_root
            · have hlt : i < g.nodes.length := by
                have hi' : (i : Nat) < g.nodes.length + 4 := hi
                dsimp [id0, id1, id2, id3] at hi0 hi1 hi2 hi3; omega
              rw [hkg4_old i hlt] at hki
              by_cases hiu : i = u
              · subst hiu; simp [g0, kindOf_kill_same] at hki
              · by_cases hif : i = f
                · subst hif; unfold g0 at hki; rw [kindOf_kill_ne _ (Ne.symm hiu), kindOf_kill_same] at hki; cases hki
                · unfold g0 at hki; rw [kindOf_kill_ne _ (Ne.symm hiu), kindOf_kill_ne _ (Ne.symm hif)] at hki
                  exact h.root_unique i hlt hki
    target_active := fun y hy => by
      rw [hactive_iff] at hy ⊢
      rcases hy with hI | hE
      · exact Or.inl (hint_props hI).1
      · rw [hconj hE]; exact Or.inr (hφ_mem (hS_get (hψ_mem hE)))
    no_self_loop := fun y hy => by
      rw [hactive_iff] at hy
      rcases hy with hI | hE
      · exact (hint_props hI).2.1
      · rw [hconj hE]
        intro heq
        apply h.no_self_loop (ψ y) (hψ_mem hE).1
        have := congrArg ψ heq
        rwa [hψφ (hS_get (hψ_mem hE))] at this
    symm := fun y hy => by
      rw [hactive_iff] at hy
      rcases hy with hI | hE
      · exact (hint_props hI).2.2
      · have hty : ExtPort (φ (g.get (ψ y))) := hφ_mem (hS_get (hψ_mem hE))
        rw [hconj hE, hconj hty, hψφ (hS_get (hψ_mem hE)), h.symm (ψ y) (hψ_mem hE).1, hφψ hE]
  }

/-- Rule 3 (`Δ` — `λ`) preserves `WellFormed`. -/
theorem stepFanLam_wellFormed {g : Net} (h : g.WellFormed) {f l : NodeId}
    (hne : f ≠ l) (hkf : g.kindOf f = .fan) (hkl : g.kindOf l = .lam)
    (hfl : g.get ⟨f, .prin⟩ = ⟨l, .prin⟩) :
    (stepFanLam g f l).WellFormed :=
  stepCommute_wellFormed h hne hkf hkl (Or.inl rfl) hfl

/-- Rule 4 (`Δ` — `@`) preserves `WellFormed`. -/
theorem stepFanApp_wellFormed {g : Net} (h : g.WellFormed) {f a : NodeId}
    (hne : f ≠ a) (hkf : g.kindOf f = .fan) (hka : g.kindOf a = .app)
    (hfa : g.get ⟨f, .prin⟩ = ⟨a, .prin⟩) :
    (stepFanApp g f a).WellFormed :=
  stepCommute_wellFormed h hne hkf hka (Or.inr rfl) hfa

/-! ### Rules 1 & 2: `annihilate2`, `stepAppLam`, and `stepFanFan` preserve `WellFormed` -/

/-- The pairing involution on `{p1, p2, q1, q2}` (`p1 ↔ q1`, `p2 ↔ q2`). -/
private def pairInv (p1 p2 q1 q2 x : Endpoint) : Endpoint :=
  if x = p1 then q1 else if x = q1 then p1 else if x = p2 then q2 else if x = q2 then p2 else x

private lemma resolvePartner_spec {g : Net} (h : g.WellFormed)
    {p1 p2 q1 q2 : Endpoint}
    (hp1 : g.Active p1) (hp2 : g.Active p2) (hq1 : g.Active q1) (hq2 : g.Active q2)
    (h12 : p1 ≠ p2) (h1q1 : p1 ≠ q1) (h1q2 : p1 ≠ q2)
    (h2q1 : p2 ≠ q1) (h2q2 : p2 ≠ q2) (hq12 : q1 ≠ q2)
    {x : Endpoint}
    (hx_in : x = p1 ∨ x = p2 ∨ x = q1 ∨ x = q2)
    (hgx_out : g.get x ≠ p1 ∧ g.get x ≠ p2 ∧ g.get x ≠ q1 ∧ g.get x ≠ q2) :
    ∃ b : Endpoint,
      resolvePartner g p1 p2 q1 q2 (pairInv p1 p2 q1 q2 x) = some b ∧
      g.Active b ∧
      (b ≠ p1 ∧ b ≠ p2 ∧ b ≠ q1 ∧ b ≠ q2) ∧
      b ≠ g.get x ∧
      (g.get b = p1 ∨ g.get b = p2 ∨ g.get b = q1 ∨ g.get b = q2) ∧
      resolvePartner g p1 p2 q1 q2 (pairInv p1 p2 q1 q2 (g.get b)) = some (g.get x) := by
  let IsInt (z : Endpoint) : Prop := z = p1 ∨ z = p2 ∨ z = q1 ∨ z = q2
  let τ := pairInv p1 p2 q1 q2
  have hisB_true : ∀ z, IsInt z → (z == p1 || z == p2 || z == q1 || z == q2) = true := by
    rintro z (rfl | rfl | rfl | rfl) <;> simp
  have hisB_false : ∀ z, ¬ IsInt z → (z == p1 || z == p2 || z == q1 || z == q2) = false := by
    intro z hnot
    have h1 : z ≠ p1 := fun h' => hnot (Or.inl h')
    have h2 : z ≠ p2 := fun h' => hnot (Or.inr (Or.inl h'))
    have h3 : z ≠ q1 := fun h' => hnot (Or.inr (Or.inr (Or.inl h')))
    have h4 : z ≠ q2 := fun h' => hnot (Or.inr (Or.inr (Or.inr h')))
    simp [h1, h2, h3, h4]
  have hact_int : ∀ z, IsInt z → g.Active z := by
    rintro z (rfl | rfl | rfl | rfl)
    · exact hp1
    · exact hp2
    · exact hq1
    · exact hq2
  have hτ_props : ∀ z, IsInt z → IsInt (τ z) ∧ τ z ≠ z ∧ τ (τ z) = z := by
    rintro z (rfl | rfl | rfl | rfl)
    · exact ⟨by simp [IsInt, τ, pairInv], by simp [τ, pairInv, h1q1.symm], by simp [τ, pairInv, h1q1.symm]⟩
    · exact ⟨by simp [IsInt, τ, pairInv, h12.symm, h2q1], by simp [τ, pairInv, h12.symm, h2q1, h2q2.symm], by simp [τ, pairInv, h12.symm, h2q1, h2q2.symm, h1q2.symm, hq12.symm]⟩
    · exact ⟨by simp [IsInt, τ, pairInv, h1q1.symm], by simp [τ, pairInv, h1q1, h1q1.symm], by simp [τ, pairInv, h1q1.symm]⟩
    · exact ⟨by simp [IsInt, τ, pairInv, h1q2.symm, hq12.symm, h2q2.symm], by simp [τ, pairInv, h1q2.symm, hq12.symm, h2q2, h2q2.symm], by simp [τ, pairInv, h1q2.symm, hq12.symm, h2q2.symm, h12.symm, h2q1]⟩
  have hhop : ∀ z, IsInt z →
      (if z = p1 then some (g.get q1)
       else if z = q1 then some (g.get p1)
       else if z = p2 then some (g.get q2)
       else if z = q2 then some (g.get p2)
       else none) = some (g.get (τ z)) := by
    rintro z (rfl | rfl | rfl | rfl) <;> simp [τ, pairInv, h12.symm, h1q1.symm, h1q2.symm, h2q1, h2q2.symm, hq12.symm]
  have hgx_notInt : ¬ IsInt (g.get x) := by
    rintro (h' | h' | h' | h')
    · exact hgx_out.1 h'
    · exact hgx_out.2.1 h'
    · exact hgx_out.2.2.1 h'
    · exact hgx_out.2.2.2 h'
  have hxA : g.Active x := hact_int x hx_in
  let b0 := τ x
  have hb0_props := hτ_props x hx_in
  have hb0_in : IsInt b0 := hb0_props.1
  have hb0_ne_x : b0 ≠ x := hb0_props.2.1
  have hτ_b0 : τ b0 = x := hb0_props.2.2
  have hb0A : g.Active b0 := hact_int b0 hb0_in
  let e1 := g.get b0
  have he1A : g.Active e1 := h.target_active b0 hb0A
  by_cases he1_in : IsInt e1
  · -- 2-hop case: `e1 ∈ I \ {x, b0}`
    have he1_ne_x : e1 ≠ x := fun heq => hgx_notInt (by rw [← heq]; dsimp [e1]; rw [h.symm b0 hb0A]; exact hb0_in)
    have he1_ne_b0 : e1 ≠ b0 := h.no_self_loop b0 hb0A
    let b1 := τ e1
    have hb1_props := hτ_props e1 he1_in
    have hb1_in : IsInt b1 := hb1_props.1
    have hb1_ne_e1 : b1 ≠ e1 := hb1_props.2.1
    have hτ_b1 : τ b1 = e1 := hb1_props.2.2
    have hb1A : g.Active b1 := hact_int b1 hb1_in
    have hb1_ne_x : b1 ≠ x := fun heq => he1_ne_b0 (by rw [← hτ_b1, heq])
    have hb1_ne_b0 : b1 ≠ b0 := fun heq => he1_ne_x (by rw [← hτ_b1, heq, hτ_b0])
    -- Exhaustiveness: every element of `I` is one of `{x, b0, e1, b1}`
    have hcover : ∀ z, IsInt z → z = x ∨ z = b0 ∨ z = e1 ∨ z = b1 := by
      intro z hz
      -- Check by splitting `x` and `e1` over the 4 elements of `I`
      rcases hx_in with rfl | rfl | rfl | rfl
      · have hb0_eq : b0 = q1 := by simp [b0, τ, pairInv]
        rcases he1_in with h' | h' | h' | h'
        · exact absurd h' he1_ne_x
        · have hb1_eq : b1 = q2 := by simp [b1, h', τ, pairInv, h12.symm, h2q1]
          rcases hz with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl h'.symm))
          · exact Or.inr (Or.inl hb0_eq.symm)
          · exact Or.inr (Or.inr (Or.inr hb1_eq.symm))
        · exact absurd (h'.trans hb0_eq.symm) he1_ne_b0
        · have hb1_eq : b1 = p2 := by simp [b1, h', τ, pairInv, h1q2.symm, hq12.symm, h2q2.symm]
          rcases hz with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr hb1_eq.symm))
          · exact Or.inr (Or.inl hb0_eq.symm)
          · exact Or.inr (Or.inr (Or.inl h'.symm))
      · have hb0_eq : b0 = q2 := by simp [b0, τ, pairInv, h12.symm, h2q1]
        rcases he1_in with h' | h' | h' | h'
        · have hb1_eq : b1 = q1 := by simp [b1, h', τ, pairInv]
          rcases hz with rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inl h'.symm))
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr hb1_eq.symm))
          · exact Or.inr (Or.inl hb0_eq.symm)
        · exact absurd h' he1_ne_x
        · have hb1_eq : b1 = p1 := by simp [b1, h', τ, pairInv, h1q1.symm]
          rcases hz with rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inr hb1_eq.symm))
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl h'.symm))
          · exact Or.inr (Or.inl hb0_eq.symm)
        · exact absurd (h'.trans hb0_eq.symm) he1_ne_b0
      · have hb0_eq : b0 = p1 := by simp [b0, τ, pairInv, h1q1.symm]
        rcases he1_in with h' | h' | h' | h'
        · exact absurd (h'.trans hb0_eq.symm) he1_ne_b0
        · have hb1_eq : b1 = q2 := by simp [b1, h', τ, pairInv, h12.symm, h2q1]
          rcases hz with rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inl hb0_eq.symm)
          · exact Or.inr (Or.inr (Or.inl h'.symm))
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr hb1_eq.symm))
        · exact absurd h' he1_ne_x
        · have hb1_eq : b1 = p2 := by simp [b1, h', τ, pairInv, h1q2.symm, hq12.symm, h2q2.symm]
          rcases hz with rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inl hb0_eq.symm)
          · exact Or.inr (Or.inr (Or.inr hb1_eq.symm))
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl h'.symm))
      · have hb0_eq : b0 = p2 := by simp [b0, τ, pairInv, h1q2.symm, hq12.symm, h2q2.symm]
        rcases he1_in with h' | h' | h' | h'
        · have hb1_eq : b1 = q1 := by simp [b1, h', τ, pairInv]
          rcases hz with rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inl h'.symm))
          · exact Or.inr (Or.inl hb0_eq.symm)
          · exact Or.inr (Or.inr (Or.inr hb1_eq.symm))
          · exact Or.inl rfl
        · exact absurd (h'.trans hb0_eq.symm) he1_ne_b0
        · have hb1_eq : b1 = p1 := by simp [b1, h', τ, pairInv, h1q1.symm]
          rcases hz with rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inr hb1_eq.symm))
          · exact Or.inr (Or.inl hb0_eq.symm)
          · exact Or.inr (Or.inr (Or.inl h'.symm))
          · exact Or.inl rfl
        · exact absurd h' he1_ne_x
    let e2 := g.get b1
    have he2A : g.Active e2 := h.target_active b1 hb1A
    have he2_notInt : ¬ IsInt e2 := by
      intro hin
      rcases hcover e2 hin with h' | h' | h' | h'
      · exact hgx_notInt (by rw [← h']; dsimp [e2]; rw [h.symm b1 hb1A]; exact hb1_in)
      · exact hb1_ne_e1 (by rw [← h.symm b1 hb1A, show g.get b1 = b0 from h'])
      · exact hb1_ne_b0 (by rw [← h.symm b1 hb1A, show g.get b1 = e1 from h', h.symm b0 hb0A])
      · exact h.no_self_loop b1 hb1A h'
    have hge2 : g.get e2 = b1 := h.symm b1 hb1A
    have hres_fwd : resolvePartner g p1 p2 q1 q2 b0 = some e2 := by
      unfold resolvePartner
      dsimp only
      change (if !(e1 == p1 || e1 == p2 || e1 == q1 || e1 == q2) = true then some e1 else _) = some e2
      simp only [hisB_true e1 he1_in, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_true]
      rw [hhop e1 he1_in]
      dsimp only
      change (if !(e2 == p1 || e2 == p2 || e2 == q1 || e2 == q2) = true then some e2 else _) = some e2
      simp [hisB_false e2 he2_notInt]
    have hres_bwd : resolvePartner g p1 p2 q1 q2 (τ (g.get e2)) = some (g.get x) := by
      rw [hge2, hτ_b1]
      unfold resolvePartner
      dsimp only
      have hge1 : g.get e1 = b0 := h.symm b0 hb0A
      simp only [hge1, hisB_true b0 hb0_in, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [hhop b0 hb0_in]
      dsimp only
      simp [hτ_b0, hisB_false (g.get x) hgx_notInt]
    exact ⟨e2, hres_fwd, he2A,
      ⟨fun h' => he2_notInt (Or.inl h'), fun h' => he2_notInt (Or.inr (Or.inl h')),
       fun h' => he2_notInt (Or.inr (Or.inr (Or.inl h'))), fun h' => he2_notInt (Or.inr (Or.inr (Or.inr h')))⟩,
      fun heq => hb1_ne_x (by rw [← hge2, heq, h.symm x hxA]),
      by rw [hge2]; exact hb1_in,
      hres_bwd⟩
  · -- 1-hop case: `e1 ∉ I`
    have hge1 : g.get e1 = b0 := h.symm b0 hb0A
    have hres_fwd : resolvePartner g p1 p2 q1 q2 b0 = some e1 := by
      unfold resolvePartner
      dsimp only
      change (if !(e1 == p1 || e1 == p2 || e1 == q1 || e1 == q2) = true then some e1 else _) = some e1
      simp [hisB_false e1 he1_in]
    have hres_bwd : resolvePartner g p1 p2 q1 q2 (τ (g.get e1)) = some (g.get x) := by
      rw [hge1, hτ_b0]
      unfold resolvePartner
      dsimp only
      simp [hisB_false (g.get x) hgx_notInt]
    exact ⟨e1, hres_fwd, he1A,
      ⟨fun h' => he1_in (Or.inl h'), fun h' => he1_in (Or.inr (Or.inl h')),
       fun h' => he1_in (Or.inr (Or.inr (Or.inl h'))), fun h' => he1_in (Or.inr (Or.inr (Or.inr h')))⟩,
      fun heq => hb0_ne_x (by rw [← hge1, heq, h.symm x hxA]),
      by rw [hge1]; exact hb0_in,
      hres_bwd⟩

/-- Exact edge lookup after one `connectAnnihilate` call. -/
theorem get_connectAnnihilate (g acc : Net) {p1 p2 q1 q2 x : Endpoint}
    (hx_in : x = p1 ∨ x = p2 ∨ x = q1 ∨ x = q2)
    (h12 : p1 ≠ p2) (h1q1 : p1 ≠ q1) (h1q2 : p1 ≠ q2)
    (h2q1 : p2 ≠ q1) (h2q2 : p2 ≠ q2) (hq12 : q1 ≠ q2)
    (hnbr : (g.get x).node < acc.nodes.length) (e : Endpoint) :
    (connectAnnihilate g acc p1 p2 q1 q2 x).get e =
      if e = g.get x ∧ g.get x ≠ p1 ∧ g.get x ≠ p2 ∧ g.get x ≠ q1 ∧ g.get x ≠ q2 then
        match resolvePartner g p1 p2 q1 q2 (pairInv p1 p2 q1 q2 x) with
        | some b => b
        | none => acc.get e
      else acc.get e := by
  have hpart : (if x = p1 then q1 else if x = q1 then p1 else if x = p2 then q2 else p2) =
      pairInv p1 p2 q1 q2 x := by
    rcases hx_in with rfl | rfl | rfl | rfl <;>
      simp [pairInv, h12.symm, h1q1.symm, h1q2.symm, h2q1, h2q2.symm, hq12.symm]
  unfold connectAnnihilate
  dsimp only
  rw [hpart]
  by_cases his : g.get x = p1 ∨ g.get x = p2 ∨ g.get x = q1 ∨ g.get x = q2
  · have hb : (g.get x == p1 || g.get x == p2 || g.get x == q1 || g.get x == q2) = true := by
      rcases his with h' | h' | h' | h' <;> simp [h']
    have hnot : ¬ (g.get x ≠ p1 ∧ g.get x ≠ p2 ∧ g.get x ≠ q1 ∧ g.get x ≠ q2) := by
      rcases his with h' | h' | h' | h' <;> simp [h']
    simp [hb, hnot]
  · push Not at his
    rcases his with ⟨h1, h2, h3, h4⟩
    have hb : (g.get x == p1 || g.get x == p2 || g.get x == q1 || g.get x == q2) = false := by
      simp [h1, h2, h3, h4]
    simp only [hb, Bool.false_eq_true, ↓reduceIte, h1, h2, h3, h4, ne_eq, not_false_eq_true, and_self, and_true]
    cases hres : resolvePartner g p1 p2 q1 q2 (pairInv p1 p2 q1 q2 x) with
    | none => simp
    | some b =>
      dsimp only
      by_cases he : e = g.get x
      · subst he; rw [get_setPort_same _ hnbr]; simp
      · rw [get_setPort_ne _ (Ne.symm he)]; simp [he]

/-- General `WellFormed` preservation for `annihilate2` on two 3-port nodes `u ≠ v`
connected `prin ↔ prin`. Covers both `stepAppLam` (Rule 1) and `stepFanFan` (Rule 2). -/
theorem annihilate2_wellFormed {g : Net} (h : g.WellFormed) {u v : NodeId}
    {p1 p2 q1 q2 : Endpoint}
    (hne : u ≠ v)
    (hku : g.kindOf u = .lam ∨ g.kindOf u = .app ∨ g.kindOf u = .fan)
    (hkv : g.kindOf v = .lam ∨ g.kindOf v = .app ∨ g.kindOf v = .fan)
    (huv : g.get ⟨u, .prin⟩ = ⟨v, .prin⟩)
    (hp_set : (p1 = ⟨u, .aux1⟩ ∧ p2 = ⟨u, .aux2⟩) ∨ (p1 = ⟨u, .aux2⟩ ∧ p2 = ⟨u, .aux1⟩))
    (hq_set : (q1 = ⟨v, .aux1⟩ ∧ q2 = ⟨v, .aux2⟩) ∨ (q1 = ⟨v, .aux2⟩ ∧ q2 = ⟨v, .aux1⟩)) :
    (annihilate2 g u v p1 p2 q1 q2).WellFormed := by
  have hu_lt : u < g.nodes.length :=
    h.active_of_kindOf_ne_dead (by rcases hku with h' | h' | h' <;> simp [h'])
  have hv_lt : v < g.nodes.length :=
    h.active_of_kindOf_ne_dead (by rcases hkv with h' | h' | h' <;> simp [h'])
  have hu0 : u ≠ 0 := fun h0 => by
    subst h0; rcases hku with h' | h' | h' <;> (rw [h.root_kind] at h'; cases h')
  have hv0 : v ≠ 0 := fun h0 => by
    subst h0; rcases hkv with h' | h' | h' <;> (rw [h.root_kind] at h'; cases h')
  have huA0 : g.Active ⟨u, .prin⟩ :=
    ⟨hu_lt, by rcases hku with h' | h' | h' <;> simp [h', NodeKind.hasPort]⟩
  have hvA0 : g.Active ⟨v, .prin⟩ :=
    ⟨hv_lt, by rcases hkv with h' | h' | h' <;> simp [h', NodeKind.hasPort]⟩
  have huA1 : g.Active ⟨u, .aux1⟩ :=
    ⟨hu_lt, by rcases hku with h' | h' | h' <;> simp [h', NodeKind.hasPort]⟩
  have huA2 : g.Active ⟨u, .aux2⟩ :=
    ⟨hu_lt, by rcases hku with h' | h' | h' <;> simp [h', NodeKind.hasPort]⟩
  have hvA1 : g.Active ⟨v, .aux1⟩ :=
    ⟨hv_lt, by rcases hkv with h' | h' | h' <;> simp [h', NodeKind.hasPort]⟩
  have hvA2 : g.Active ⟨v, .aux2⟩ :=
    ⟨hv_lt, by rcases hkv with h' | h' | h' <;> simp [h', NodeKind.hasPort]⟩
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
  have hmem_uv : ∀ z : Endpoint,
      (z.node = u ∨ z.node = v) → z ≠ ⟨u, .prin⟩ → z ≠ ⟨v, .prin⟩ →
      (z = p1 ∨ z = p2 ∨ z = q1 ∨ z = q2) := by
    intro z huv' hzu hzv
    rcases huv' with h' | h'
    · cases z with | mk nd pt =>
        simp only at h'; subst h'
        cases pt with
        | prin => exact absurd rfl hzu
        | aux1 => rcases hp_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
        | aux2 => rcases hp_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inr (Or.inl rfl); exact Or.inl rfl
    · cases z with | mk nd pt =>
        simp only at h'; subst h'
        cases pt with
        | prin => exact absurd rfl hzv
        | aux1 => rcases hq_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))
        | aux2 => rcases hq_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inr (Or.inr (Or.inr rfl)); exact Or.inr (Or.inr (Or.inl rfl))
  have hint_ne_prin : ∀ z, (z = p1 ∨ z = p2 ∨ z = q1 ∨ z = q2) →
      z ≠ ⟨u, .prin⟩ ∧ z ≠ ⟨v, .prin⟩ := by
    rintro z (rfl | rfl | rfl | rfl)
    · rcases hp_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨(by intro h'; cases h'), fun h' => hne (congrArg Endpoint.node h')⟩
    · rcases hp_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨(by intro h'; cases h'), fun h' => hne (congrArg Endpoint.node h')⟩
    · rcases hq_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨fun h' => hne (congrArg Endpoint.node h').symm, (by intro h'; cases h')⟩
    · rcases hq_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨fun h' => hne (congrArg Endpoint.node h').symm, (by intro h'; cases h')⟩
  have hactive_iff : ∀ e : Endpoint,
      (annihilate2 g u v p1 p2 q1 q2).Active e ↔ (e.node ≠ u ∧ e.node ≠ v ∧ g.Active e) := by
    intro e
    unfold Active
    rw [annihilate2_length, kindOf_annihilate2]
    have hk : ((g.kill u).kill v).kindOf e.node = if e.node = v then .dead else if e.node = u then .dead else g.kindOf e.node := by
      by_cases hev : e.node = v
      · subst hev; simp [kindOf_kill_same]
      · rw [kindOf_kill_ne _ (Ne.symm hev)]
        by_cases heu : e.node = u
        · subst heu; simp [hev, kindOf_kill_same]
        · rw [kindOf_kill_ne _ (Ne.symm heu)]; simp [hev, heu]
    rw [hk]
    constructor
    · rintro ⟨hlt, hp⟩
      by_cases hev : e.node = v
      · simp [hev, NodeKind.hasPort] at hp
      · by_cases heu : e.node = u
        · simp [heu, NodeKind.hasPort] at hp
        · simp [hev, heu] at hp
          exact ⟨heu, hev, hlt, hp⟩
    · rintro ⟨heu, hev, hlt, hp⟩
      simp [heu, hev, hlt, hp]
  -- Exact `get` lookup on any active endpoint `e` of `annihilate2 g u v p1 p2 q1 q2`:
  have hget_ext : ∀ {e : Endpoint}, e.node ≠ u → e.node ≠ v → g.Active e →
      (annihilate2 g u v p1 p2 q1 q2).get e =
        if g.get e = p1 ∨ g.get e = p2 ∨ g.get e = q1 ∨ g.get e = q2 then
          match resolvePartner g p1 p2 q1 q2 (pairInv p1 p2 q1 q2 (g.get e)) with
          | some b => b
          | none => g.get e
        else g.get e := by
    intro e heu hev heA
    have hg0_len : ((g.kill u).kill v).nodes.length = g.nodes.length := by simp
    have hlt_p1 : (g.get p1).node < g.nodes.length := (h.target_active p1 hp1A).1
    have hlt_p2 : (g.get p2).node < g.nodes.length := (h.target_active p2 hp2A).1
    have hlt_q1 : (g.get q1).node < g.nodes.length := (h.target_active q1 hq1A).1
    have hlt_q2 : (g.get q2).node < g.nodes.length := (h.target_active q2 hq2A).1
    have hgn_p12 : g.get p1 ≠ g.get p2 := h.get_ne_of_ne hp1A hp2A h12
    have hgn_p1q1 : g.get p1 ≠ g.get q1 := h.get_ne_of_ne hp1A hq1A h1q1
    have hgn_p1q2 : g.get p1 ≠ g.get q2 := h.get_ne_of_ne hp1A hq2A h1q2
    have hgn_p2q1 : g.get p2 ≠ g.get q1 := h.get_ne_of_ne hp2A hq1A h2q1
    have hgn_p2q2 : g.get p2 ≠ g.get q2 := h.get_ne_of_ne hp2A hq2A h2q2
    have hgn_q1q2 : g.get q1 ≠ g.get q2 := h.get_ne_of_ne hq1A hq2A hq12
    have he_notInt : e ≠ p1 ∧ e ≠ p2 ∧ e ≠ q1 ∧ e ≠ q2 :=
      ⟨fun h' => heu (by rw [← hp1_node, ← h']), fun h' => heu (by rw [← hp2_node, ← h']),
       fun h' => hev (by rw [← hq1_node, ← h']), fun h' => hev (by rw [← hq2_node, ← h'])⟩
    unfold annihilate2
    dsimp only
    rw [get_connectAnnihilate g _ (Or.inr (Or.inr (Or.inr rfl))) h12 h1q1 h1q2 h2q1 h2q2 hq12 (by simp [hlt_q2])]
    rw [get_connectAnnihilate g _ (Or.inr (Or.inr (Or.inl rfl))) h12 h1q1 h1q2 h2q1 h2q2 hq12 (by simp [hlt_q1])]
    rw [get_connectAnnihilate g _ (Or.inr (Or.inl rfl)) h12 h1q1 h1q2 h2q1 h2q2 hq12 (by simp [hlt_p2])]
    rw [get_connectAnnihilate g _ (Or.inl rfl) h12 h1q1 h1q2 h2q1 h2q2 hq12 (by simp [hlt_p1])]
    rw [get_kill_ne _ (Ne.symm hev), get_kill_ne _ (Ne.symm heu)]
    by_cases h1 : g.get e = p1
    · have heq : e = g.get p1 := by rw [← h1, h.symm e heA]
      rw [h1]; rw [heq] at he_notInt
      simp [heq, hgn_p12, hgn_p1q1, hgn_p1q2, he_notInt.1, he_notInt.2.1, he_notInt.2.2.1, he_notInt.2.2.2]
    · have hne1 : e ≠ g.get p1 := fun h' => h1 (by rw [h', h.symm p1 hp1A])
      by_cases h2 : g.get e = p2
      · have heq : e = g.get p2 := by rw [← h2, h.symm e heA]
        rw [h2]; rw [heq] at he_notInt
        simp [heq, hgn_p12.symm, hgn_p2q1, hgn_p2q2, he_notInt.1, he_notInt.2.1, he_notInt.2.2.1, he_notInt.2.2.2]
      · have hne2 : e ≠ g.get p2 := fun h' => h2 (by rw [h', h.symm p2 hp2A])
        by_cases h3 : g.get e = q1
        · have heq : e = g.get q1 := by rw [← h3, h.symm e heA]
          rw [h3]; rw [heq] at he_notInt
          simp [heq, hgn_p1q1.symm, hgn_p2q1.symm, hgn_q1q2, he_notInt.1, he_notInt.2.1, he_notInt.2.2.1, he_notInt.2.2.2]
        · have hne3 : e ≠ g.get q1 := fun h' => h3 (by rw [h', h.symm q1 hq1A])
          by_cases h4 : g.get e = q2
          · have heq : e = g.get q2 := by rw [← h4, h.symm e heA]
            rw [h4]; rw [heq] at he_notInt
            simp [heq, hgn_p1q2.symm, hgn_p2q2.symm, hgn_q1q2.symm, he_notInt.1, he_notInt.2.1, he_notInt.2.2.1, he_notInt.2.2.2]
          · have hne4 : e ≠ g.get q2 := fun h' => h4 (by rw [h', h.symm q2 hq2A])
            simp [h1, h2, h3, h4, hne1, hne2, hne3, hne4]
  -- Helper: any active `z` outside `I ∪ {⟨u,.prin⟩, ⟨v,.prin⟩}` has `z.node ≠ u ∧ z.node ≠ v`.
  have hnot_uv : ∀ z, (z ≠ p1 ∧ z ≠ p2 ∧ z ≠ q1 ∧ z ≠ q2) →
      z ≠ ⟨u, .prin⟩ → z ≠ ⟨v, .prin⟩ → z.node ≠ u ∧ z.node ≠ v := by
    intro z hnot hzu hzv
    constructor
    · intro h'
      rcases hmem_uv z (Or.inl h') hzu hzv with rfl | rfl | rfl | rfl
      · exact hnot.1 rfl
      · exact hnot.2.1 rfl
      · exact hnot.2.2.1 rfl
      · exact hnot.2.2.2 rfl
    · intro h'
      rcases hmem_uv z (Or.inr h') hzu hzv with rfl | rfl | rfl | rfl
      · exact hnot.1 rfl
      · exact hnot.2.1 rfl
      · exact hnot.2.2.1 rfl
      · exact hnot.2.2.2 rfl
  refine {
    root_pos := by rw [annihilate2_length]; exact h.root_pos
    root_kind := by
      rw [kindOf_annihilate2, kindOf_kill_ne _ hv0, kindOf_kill_ne _ hu0, h.root_kind]
    root_unique := fun i hi hki => by
      rw [annihilate2_length] at hi
      rw [kindOf_annihilate2] at hki
      by_cases hiv : i = v
      · subst hiv; rw [kindOf_kill_same] at hki; cases hki
      · rw [kindOf_kill_ne _ (Ne.symm hiv)] at hki
        by_cases hiu : i = u
        · subst hiu; rw [kindOf_kill_same] at hki; cases hki
        · rw [kindOf_kill_ne _ (Ne.symm hiu)] at hki
          exact h.root_unique i hi hki
    target_active := fun e he => by
      rw [hactive_iff] at he ⊢
      rcases he with ⟨heu, hev, heA⟩
      rw [hget_ext heu hev heA]
      by_cases hin : g.get e = p1 ∨ g.get e = p2 ∨ g.get e = q1 ∨ g.get e = q2
      · simp only [hin, ↓reduceIte]
        have hgge_out : g.get (g.get e) ≠ p1 ∧ g.get (g.get e) ≠ p2 ∧
            g.get (g.get e) ≠ q1 ∧ g.get (g.get e) ≠ q2 := by
          rw [h.symm e heA]
          exact ⟨fun h' => heu (by rw [← hp1_node, ← h']), fun h' => heu (by rw [← hp2_node, ← h']),
                 fun h' => hev (by rw [← hq1_node, ← h']), fun h' => hev (by rw [← hq2_node, ← h'])⟩
        rcases resolvePartner_spec h hp1A hp2A hq1A hq2A h12 h1q1 h1q2 h2q1 h2q2 hq12 hin hgge_out with
          ⟨b, hres, hbA, hb_out, _, hgb_in, _⟩
        rw [hres]
        dsimp only
        have hgbA : g.Active (g.get b) := h.target_active b hbA
        have hgb_np := hint_ne_prin (g.get b) hgb_in
        have hb_np := h.aux_ne_prin huv huA0 hvA0 hgbA hgb_np.1 hgb_np.2
        rw [h.symm b hbA] at hb_np
        have hbuv := hnot_uv b hb_out hb_np.1 hb_np.2
        exact ⟨hbuv.1, hbuv.2, hbA⟩
      · simp only [hin, ↓reduceIte]
        push Not at hin
        have hnp := h.aux_ne_prin huv huA0 hvA0 heA
          (fun h' => heu (congrArg Endpoint.node h'))
          (fun h' => hev (congrArg Endpoint.node h'))
        have huv' := hnot_uv (g.get e) hin hnp.1 hnp.2
        exact ⟨huv'.1, huv'.2, h.target_active e heA⟩
    no_self_loop := fun e he => by
      rw [hactive_iff] at he
      rcases he with ⟨heu, hev, heA⟩
      rw [hget_ext heu hev heA]
      by_cases hin : g.get e = p1 ∨ g.get e = p2 ∨ g.get e = q1 ∨ g.get e = q2
      · simp only [hin, ↓reduceIte]
        have hgge_out : g.get (g.get e) ≠ p1 ∧ g.get (g.get e) ≠ p2 ∧
            g.get (g.get e) ≠ q1 ∧ g.get (g.get e) ≠ q2 := by
          rw [h.symm e heA]
          exact ⟨fun h' => heu (by rw [← hp1_node, ← h']), fun h' => heu (by rw [← hp2_node, ← h']),
                 fun h' => hev (by rw [← hq1_node, ← h']), fun h' => hev (by rw [← hq2_node, ← h'])⟩
        rcases resolvePartner_spec h hp1A hp2A hq1A hq2A h12 h1q1 h1q2 h2q1 h2q2 hq12 hin hgge_out with
          ⟨b, hres, _, _, hb_ne, _, _⟩
        rw [hres]
        dsimp only
        rwa [h.symm e heA] at hb_ne
      · simp only [hin, ↓reduceIte]
        exact h.no_self_loop e heA
    symm := fun e he => by
      rw [hactive_iff] at he
      rcases he with ⟨heu, hev, heA⟩
      rw [hget_ext heu hev heA]
      by_cases hin : g.get e = p1 ∨ g.get e = p2 ∨ g.get e = q1 ∨ g.get e = q2
      · simp only [hin, ↓reduceIte]
        have hgge_out : g.get (g.get e) ≠ p1 ∧ g.get (g.get e) ≠ p2 ∧
            g.get (g.get e) ≠ q1 ∧ g.get (g.get e) ≠ q2 := by
          rw [h.symm e heA]
          exact ⟨fun h' => heu (by rw [← hp1_node, ← h']), fun h' => heu (by rw [← hp2_node, ← h']),
                 fun h' => hev (by rw [← hq1_node, ← h']), fun h' => hev (by rw [← hq2_node, ← h'])⟩
        rcases resolvePartner_spec h hp1A hp2A hq1A hq2A h12 h1q1 h1q2 h2q1 h2q2 hq12 hin hgge_out with
          ⟨b, hres, hbA, hb_out, _, hgb_in, hres_bwd⟩
        rw [hres]
        dsimp only
        have hgbA : g.Active (g.get b) := h.target_active b hbA
        have hgb_np := hint_ne_prin (g.get b) hgb_in
        have hb_np := h.aux_ne_prin huv huA0 hvA0 hgbA hgb_np.1 hgb_np.2
        rw [h.symm b hbA] at hb_np
        have hbuv := hnot_uv b hb_out hb_np.1 hb_np.2
        rw [hget_ext hbuv.1 hbuv.2 hbA]
        simp only [hgb_in, ↓reduceIte, hres_bwd, h.symm e heA]
      · simp only [hin, ↓reduceIte]
        push Not at hin
        have hnp := h.aux_ne_prin huv huA0 hvA0 heA
          (fun h' => heu (congrArg Endpoint.node h'))
          (fun h' => hev (congrArg Endpoint.node h'))
        have huv' := hnot_uv (g.get e) hin hnp.1 hnp.2
        rw [hget_ext huv'.1 huv'.2 (h.target_active e heA), h.symm e heA]
        have he_notInt : ¬ (e = p1 ∨ e = p2 ∨ e = q1 ∨ e = q2) := by
          rintro (rfl | rfl | rfl | rfl)
          · exact heu hp1_node
          · exact heu hp2_node
          · exact hev hq1_node
          · exact hev hq2_node
        simp [he_notInt]
  }

/-- Rule 1 (`@` — `λ`) preserves `WellFormed`. -/
theorem stepAppLam_wellFormed {g : Net} (h : g.WellFormed) {a l : NodeId}
    (hne : a ≠ l) (hka : g.kindOf a = .app) (hkl : g.kindOf l = .lam)
    (hal : g.get ⟨a, .prin⟩ = ⟨l, .prin⟩) :
    (stepAppLam g a l).WellFormed :=
  annihilate2_wellFormed h hne (Or.inr (Or.inl hka)) (Or.inl hkl) hal
    (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)

/-- Rule 2 (`Δ` — `Δ`) preserves `WellFormed`. -/
theorem stepFanFan_wellFormed {g : Net} (h : g.WellFormed) {f₁ f₂ : NodeId}
    (hne : f₁ ≠ f₂) (hk1 : g.kindOf f₁ = .fan) (hk2 : g.kindOf f₂ = .fan)
    (hf12 : g.get ⟨f₁, .prin⟩ = ⟨f₂, .prin⟩) :
    (stepFanFan g f₁ f₂).WellFormed :=
  annihilate2_wellFormed h hne (Or.inr (Or.inr hk1)) (Or.inr (Or.inr hk2)) hf12
    (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)

/-! ### Combined Preservation Theorem for All 6 Rules -/

/-- Every valid interaction step preserves `Net.WellFormed`. -/
theorem stepPair_wellFormed {g g' : Net} (h : g.WellFormed) {u v : NodeId}
    (hact : g.isActivePair u v = true) (hstep : g.stepPair u v = some g') :
    g'.WellFormed := by
  unfold isActivePair at hact
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hact
  rcases hact with ⟨⟨⟨hne, huv⟩, hvu⟩, _⟩
  unfold stepPair at hstep
  split at hstep
  · cases hstep; exact stepAppLam_wellFormed h hne ‹_› ‹_› huv
  · cases hstep; exact stepAppLam_wellFormed h (Ne.symm hne) ‹_› ‹_› hvu
  · cases hstep; exact stepFanFan_wellFormed h hne ‹_› ‹_› huv
  · cases hstep; exact stepFanLam_wellFormed h hne ‹_› ‹_› huv
  · cases hstep; exact stepFanLam_wellFormed h (Ne.symm hne) ‹_› ‹_› hvu
  · cases hstep; exact stepFanApp_wellFormed h hne ‹_› ‹_› huv
  · cases hstep; exact stepFanApp_wellFormed h (Ne.symm hne) ‹_› ‹_› hvu
  · cases hstep; exact stepEraNode_wellFormed h hne ‹_› (Or.inl ‹_›) huv
  · cases hstep; exact stepEraNode_wellFormed h (Ne.symm hne) ‹_› (Or.inl ‹_›) hvu
  · cases hstep; exact stepEraNode_wellFormed h hne ‹_› (Or.inr (Or.inl ‹_›)) huv
  · cases hstep; exact stepEraNode_wellFormed h (Ne.symm hne) ‹_› (Or.inr (Or.inl ‹_›)) hvu
  · cases hstep; exact stepEraNode_wellFormed h hne ‹_› (Or.inr (Or.inr ‹_›)) huv
  · cases hstep; exact stepEraNode_wellFormed h (Ne.symm hne) ‹_› (Or.inr (Or.inr ‹_›)) hvu
  · cases hstep; exact stepEraEra_wellFormed h hne ‹_› ‹_› huv
  · cases hstep

/-- Any pair returned by `findRedexAux` is an active pair in `g`. -/
theorem findRedexAux_isActivePair (g : Net) :
    ∀ fuel e bs u v, findRedexAux g fuel e bs = some (u, v) → g.isActivePair u v = true
  | 0, _, _, _, _, h => by cases h
  | fuel + 1, e, bs, u, v, h => by
    unfold findRedexAux at h
    split at h
    · exact findRedexAux_isActivePair g fuel _ _ u v h
    · cases h
    · dsimp only at h
      split at h
      · cases h; simp_all
      · cases hrec : findRedexAux g fuel (g.get ⟨e.node, .prin⟩) bs with
        | some p =>
          rw [hrec] at h; cases h
          exact findRedexAux_isActivePair g fuel _ _ u v hrec
        | none =>
          rw [hrec] at h
          exact findRedexAux_isActivePair g fuel _ _ u v h
    · dsimp only at h
      split at h
      · cases h; simp_all
      · exact findRedexAux_isActivePair g fuel _ _ u v h
    · dsimp only at h
      split at h
      · cases h; simp_all
      · exact findRedexAux_isActivePair g fuel _ _ u v h
    · split at h
      · exact findRedexAux_isActivePair g fuel _ _ u v h
      · exact findRedexAux_isActivePair g fuel _ _ u v h
      · cases h
    · cases h

/-- Any pair returned by `findRedex` is an active pair in `g`. -/
theorem findRedex_isActivePair (g : Net) {walkFuel u v}
    (h : findRedex g walkFuel = some (u, v)) : g.isActivePair u v = true :=
  findRedexAux_isActivePair g walkFuel (g.get ⟨0, .prin⟩) [] u v h

/-- `reduceNeeded` preserves `Net.WellFormed`. -/
theorem reduceNeeded_wellFormed :
    ∀ steps walkFuel {g : Net}, g.WellFormed → (reduceNeeded g steps walkFuel).WellFormed
  | 0, _, _, h => h
  | steps + 1, walkFuel, g, h => by
    unfold reduceNeeded
    cases hfr : findRedex g walkFuel with
    | none => exact h
    | some p =>
      rcases p with ⟨u, v⟩
      dsimp only
      cases hsp : g.stepPair u v with
      | none => exact h
      | some g' =>
        dsimp only
        exact reduceNeeded_wellFormed steps walkFuel
          (stepPair_wellFormed h (findRedex_isActivePair g hfr) hsp)

end Net
end EAL1
end LambdaEval
