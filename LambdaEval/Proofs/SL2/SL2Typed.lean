import LambdaEval.Proofs.SL2.StepWF
import LambdaEval.Proofs.SL2.SimWire
import LambdaEval.Defs.Fragments

/-!
# Typed SL₂ Nets

A ghost typing of every port: a depth (`false` = depth 0, `true` = depth 1) and an EAL type.
Linked ports have *compatible* types: equal, or the two sides of a box boundary,
`(0, !A) ~ (1, A)`. Compatibility is an equivalence relation (`Compat.trans`), whose classes are
`{(0, !A), (1, A)}` and singletons.

Each node constrains its own ports (`NodeOK`): `λ`/`@` as in `EAL1Typed`, a `Δ⁰` carries one
`!A` on all ports at its own depth, a `Δ¹` or a selector carries one depth-1 type on all ports.

The consequences for active pairs (`Typed.beta_dp`, `Typed.copier_dp`, `Typed.atom_not_term`,
`Typed.promote_dp`) are the depth facts the simulation theorems assume:
* a β pair has equal depths;
* a `Δ¹` or a selector meets only depth-1 `λ`/`@`;
* an atom fan (depth-1 `Δ⁰`) never meets a `λ`/`@`;
* a depth-0 `Δ⁰` meets only depth-1 `λ`/`@` (promotion).
-/

set_option linter.unusedSectionVars false

namespace LambdaEval
namespace SL2
namespace Net

/-- A port type: depth and EAL type. -/
abbrev PT := Bool × EALType

/-- Compatibility across a link. -/
def Compat (s t : PT) : Prop :=
  s = t ∨ (s.1 = false ∧ t.1 = true ∧ s.2 = .bang t.2) ∨ (s.1 = true ∧ t.1 = false ∧ t.2 = .bang s.2)

theorem Compat.refl (s : PT) : Compat s s := Or.inl rfl

theorem Compat.symm {s t : PT} (h : Compat s t) : Compat t s := by
  rcases h with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr ⟨h.2.1, h.1, h.2.2⟩)
  · exact Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2⟩)

theorem Compat.trans {s m t : PT} (h1 : Compat s m) (h2 : Compat m t) : Compat s t := by
  obtain ⟨sd, sA⟩ := s
  obtain ⟨md, mA⟩ := m
  obtain ⟨td, tA⟩ := t
  unfold Compat at *
  simp only [Prod.mk.injEq] at *
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases h2 with ⟨rfl, rfl⟩ | ⟨h, rfl, h'⟩ | ⟨h, rfl, h'⟩ <;> simp_all

/-- What a node of kind `k` and depth `d` asks of its ports `p`, `a1`, `a2`. -/
def NodeOK : Kind → Bool → PT → PT → PT → Prop
  | .lam, d, p, a1, a2 => ∃ A B, p = (d, .arr A B) ∧ a1 = (d, A) ∧ a2 = (d, B)
  | .app, d, p, a1, a2 => ∃ A B, p = (d, .arr A B) ∧ a1 = (d, B) ∧ a2 = (d, A)
  | .fan false, d, p, a1, a2 => ∃ A, p = (d, .bang A) ∧ a1 = p ∧ a2 = p
  | .fan true, d, p, a1, a2 => d = true ∧ ∃ A, p = (true, A) ∧ a1 = p ∧ a2 = p
  | .sel _, d, p, a1, _ => d = true ∧ ∃ A, p = (true, A) ∧ a1 = p
  | .wire, _, p, a1, _ => a1 = p
  | _, _, _, _, _ => True

/-- A typed net: compatible links and well-typed nodes. -/
structure Typed (g : Net) (dp : NodeId → Bool) (ty : Endpoint → PT) : Prop where
  edge : ∀ e, g.Active e → Compat (ty e) (ty (g.get e))
  node : ∀ i, i < g.size → NodeOK (g.kind i) (dp i) (ty (P i)) (ty (A1 i)) (ty (A2 i))

variable {g : Net} {dp : NodeId → Bool} {ty : Endpoint → PT}

/-- The types of two linked principal ports are compatible. -/
theorem Typed.prin {u v : NodeId} (ht : Typed g dp ty) (hg : g.WellFormed)
    (hu : g.kind u ≠ .dead) (hu' : g.kind u ≠ .era) (hpr : g.get (P u) = P v) :
    Compat (ty (P u)) (ty (P v)) := by
  have := ht.edge (P u) ⟨lt_size_of_kind' hg hu, by
    cases h : g.kind u <;> simp_all [Kind.hasPort, P]⟩
  rwa [hpr] at this

private theorem arr_ne_bang {A B C : EALType} : EALType.arr A B ≠ .bang C := by intro h; cases h

/-- **β pairs have equal depths.** -/
theorem Typed.beta_dp (ht : Typed g dp ty) (hg : g.WellFormed) {a l : NodeId}
    (ha : g.kind a = .app) (hl : g.kind l = .lam) (hpr : g.get (P a) = P l) : dp a = dp l := by
  have hc := ht.prin hg (by rw [ha]; decide) (by rw [ha]; decide) hpr
  obtain ⟨A, B, h1, -, -⟩ := (by simpa [ha, NodeOK] using ht.node a (lt_size_of_kind' hg (by rw [ha]; decide)) :
    ∃ A B, ty (P a) = (dp a, .arr A B) ∧ _)
  obtain ⟨C, D, h2, -, -⟩ := (by simpa [hl, NodeOK] using ht.node l (lt_size_of_kind' hg (by rw [hl]; decide)) :
    ∃ A B, ty (P l) = (dp l, .arr A B) ∧ _)
  rw [h1, h2] at hc
  rcases hc with h | h | h
  · exact (Prod.mk.inj h).1
  · simp at h
  · simp at h

/-- The principal type of a `λ` or `@`. -/
theorem Typed.term_prin (ht : Typed g dp ty) (hg : g.WellFormed) {x : NodeId}
    (hx : g.kind x = .lam ∨ g.kind x = .app) : ∃ A B, ty (P x) = (dp x, .arr A B) := by
  rcases hx with hx | hx
  · obtain ⟨A, B, h, -⟩ := (by simpa [hx, NodeOK] using ht.node x (lt_size_of_kind' hg (by rw [hx]; decide)) :
      ∃ A B, ty (P x) = (dp x, .arr A B) ∧ _)
    exact ⟨A, B, h⟩
  · obtain ⟨A, B, h, -⟩ := (by simpa [hx, NodeOK] using ht.node x (lt_size_of_kind' hg (by rw [hx]; decide)) :
      ∃ A B, ty (P x) = (dp x, .arr A B) ∧ _)
    exact ⟨A, B, h⟩

/-- **A `Δ¹` or a selector meets only depth-1 `λ`/`@`.** -/
theorem Typed.copier_dp (ht : Typed g dp ty) (hg : g.WellFormed) {f x : NodeId}
    (hf : g.kind f = .fan true ∨ ∃ b, g.kind f = .sel b) (hx : g.kind x = .lam ∨ g.kind x = .app)
    (hpr : g.get (P f) = P x) : dp f = true ∧ dp x = true := by
  have hfd : g.kind f ≠ .dead ∧ g.kind f ≠ .era := by
    rcases hf with hf | ⟨b, hf⟩ <;> rw [hf] <;> exact ⟨by simp, by simp⟩
  have hc := ht.prin hg hfd.1 hfd.2 hpr
  have hn := ht.node f (lt_size_of_kind' hg hfd.1)
  obtain ⟨hd, S, hS⟩ : dp f = true ∧ ∃ S, ty (P f) = (true, S) := by
    rcases hf with hf | ⟨b, hf⟩
    · rw [hf] at hn; obtain ⟨h1, S, h2, -⟩ := hn; exact ⟨h1, S, h2⟩
    · rw [hf] at hn; obtain ⟨h1, S, h2, -⟩ := hn; exact ⟨h1, S, h2⟩
  obtain ⟨A, B, hx'⟩ := ht.term_prin hg hx
  rw [hS, hx'] at hc
  refine ⟨hd, ?_⟩
  rcases hc with h | h | h
  · exact (Prod.mk.inj h).1.symm
  · simp at h
  · simp at h

/-- **An atom fan never meets a `λ` or an `@`.** -/
theorem Typed.atom_not_term (ht : Typed g dp ty) (hg : g.WellFormed) {f x : NodeId}
    (hf : g.kind f = .fan false) (hdf : dp f = true) (hx : g.kind x = .lam ∨ g.kind x = .app)
    (hpr : g.get (P f) = P x) : False := by
  have hc := ht.prin hg (by rw [hf]; decide) (by rw [hf]; decide) hpr
  have hn := ht.node f (lt_size_of_kind' hg (by rw [hf]; decide))
  rw [hf] at hn
  obtain ⟨C, hC, -⟩ := hn
  obtain ⟨A, B, hx'⟩ := ht.term_prin hg hx
  rw [hC, hx', hdf] at hc
  rcases hc with h | h | h
  · simp at h
  · simp at h
  · simp at h

/-- **A depth-0 `Δ⁰` meets only depth-1 `λ`/`@`** (promotion). -/
theorem Typed.promote_dp (ht : Typed g dp ty) (hg : g.WellFormed) {f x : NodeId}
    (hf : g.kind f = .fan false) (hx : g.kind x = .lam ∨ g.kind x = .app)
    (hpr : g.get (P f) = P x) : dp f = false ∧ dp x = true := by
  cases hdf : dp f with
  | true => exact absurd (ht.atom_not_term hg hf hdf hx hpr) id
  | false =>
    refine ⟨rfl, ?_⟩
    have hc := ht.prin hg (by rw [hf]; decide) (by rw [hf]; decide) hpr
    have hn := ht.node f (lt_size_of_kind' hg (by rw [hf]; decide))
    rw [hf] at hn
    obtain ⟨C, hC, -⟩ := hn
    obtain ⟨A, B, hx'⟩ := ht.term_prin hg hx
    rw [hC, hx', hdf] at hc
    rcases hc with h | h | h
    · simp at h
    · exact h.2.1
    · simp at h

/-! ## Preservation, generically -/

section Replace

variable {D : List NodeId} {K : List Kind} {I bm : List (Endpoint × Endpoint)}

/-- **`replace` preserves typing** if the new nodes are well typed, the internal wires are
compatible, and every new boundary port is compatible with the dead port it replaces. -/
theorem Typed.replace (hg : g.WellFormed) (ok : ReplaceOK g D K I bm) (ht : Typed g dp ty)
    {dp' : NodeId → Bool} {ty' : Endpoint → PT}
    (hold : ∀ e, e.node < g.size → e.node ∉ D → ty' e = ty e)
    (hdold : ∀ i, i < g.size → i ∉ D → dp' i = dp i)
    (hnode : ∀ i, g.size ≤ i → i < g.size + K.length →
      NodeOK (K.getD (i - g.size) .dead) (dp' i) (ty' (P i)) (ty' (A1 i)) (ty' (A2 i)))
    (hI : ∀ p ∈ I, Compat (ty' p.1) (ty' p.2))
    (hbm : ∀ p ∈ bm, Compat (ty p.1) (ty' p.2)) :
    Typed (g.replace D K I bm) dp' ty' := by
  have hknd := ok.keys_nodup
  have hvnd : (bm.map Prod.snd).Nodup := (List.nodup_append.mp ok.new_nodup).2.1
  have hind : (iEnds I).Nodup := (List.nodup_append.mp ok.new_nodup).1
  have hget_bm : ∀ o m, (o, m) ∈ bm → (g.replace D K I bm).get m = imgB bm (g.get o) := by
    intro o m hmem
    have hnew := ok.vals_new _ hmem
    exact replace_get_bm hnew.1
      (lookupI_eq_none (new_not_iEnds_of_bm ok (List.mem_map.mpr ⟨_, hmem, rfl⟩)))
      (revB_eq_of_mem hvnd hmem)
  -- the image of an old neighbour `y` of an active port `x`
  have himg : ∀ x, g.Active x → (x.node ∉ D ∨ x ∈ bm.map Prod.fst) →
      Compat (ty x) (ty' (imgB bm (g.get x))) := by
    intro x hx hxD
    have hc := ht.edge x hx
    have hy := hg.target_active x hx
    rcases nbr_cases hg ok hx hxD with hk | hnd
    · obtain ⟨⟨y, m⟩, hp, hy'⟩ := List.mem_map.mp hk
      simp only at hy'
      rw [← hy', imgB_of_mem hknd hp]
      rw [← hy'] at hc
      exact hc.trans (hbm _ hp)
    · rw [imgB_of_not_key (fun hk => hnd (key_node_mem ok hk)), hold _ hy.1 hnd]
      exact hc
  refine ⟨?_, ?_⟩
  · intro e he
    rcases (replace_active_iff ok e).mp he with ⟨hlt, hD, hga⟩ | hnew
    · rw [replace_get_old hlt, hold e hlt hD]
      exact himg e hga (Or.inl hD)
    · rcases ok.new_cover e hnew with hi | hv
      · obtain ⟨⟨a, b⟩, hp, hab⟩ := List.mem_flatMap.mp hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
        rcases hab with rfl | rfl
        · rw [replace_get_internal hnew.1 (lookupI_fst hind hp)]; exact hI _ hp
        · rw [replace_get_internal hnew.1 (lookupI_snd hind hp)]; exact (hI _ hp).symm
      · obtain ⟨⟨o, m⟩, hp, hm⟩ := List.mem_map.mp hv
        simp only at hm; subst hm
        rw [hget_bm _ _ hp]
        have ho : o ∈ bm.map Prod.fst := List.mem_map.mpr ⟨_, hp, rfl⟩
        exact (hbm _ hp).symm.trans (himg o (key_active ok ho) (Or.inr ho))
  · intro i hi
    rw [replace_size] at hi
    rw [replace_kind]
    by_cases hD : i ∈ D
    · rw [if_pos hD]; trivial
    · rw [if_neg hD]
      by_cases hle : g.size ≤ i
      · rw [if_pos hle]; exact hnode i hle hi
      · rw [if_neg hle]
        have hlt := Nat.lt_of_not_le hle
        rw [hdold i hlt hD, hold (P i) hlt hD, hold (A1 i) hlt hD, hold (A2 i) hlt hD]
        exact ht.node i hlt

end Replace

/-- **Removing a wire preserves typing**: its two ports carry one type. -/
theorem Typed.elimWire (hg : g.WellFormed) (ht : Typed g dp ty) {w : NodeId}
    (hw : g.kind w = .wire) : Typed (g.elimWire w) dp ty := by
  have hwlt : w < g.size := lt_size_of_kind' hg (by rw [hw]; decide)
  have hPa : g.Active (P w) := ⟨hwlt, by simp [P, hw, Kind.hasPort]⟩
  have hAa : g.Active (A1 w) := ⟨hwlt, by simp [A1, hw, Kind.hasPort]⟩
  have hwty : ty (A1 w) = ty (P w) := by
    have := ht.node w hwlt; rw [hw] at this; exact this
  -- the two neighbours `a`, `b` of the wire are compatible
  have hab : Compat (ty (g.get (P w))) (ty (g.get (A1 w))) := by
    have h1 := ht.edge _ hPa
    have h2 := ht.edge _ hAa
    rw [hwty] at h2
    exact h1.symm.trans h2
  refine ⟨?_, ?_⟩
  · intro e he
    have hga := ((elimWire_active_iff w e).mp he).1
    rw [elimWire_get]
    split
    · exact ht.edge e hga
    · split
      · rename_i _ h; rw [h]; exact hab
      · split
        · rename_i _ _ h; rw [h]; exact hab.symm
        · exact ht.edge e hga
  · intro i hi
    rw [elimWire_size] at hi
    rw [elimWire_kind]
    split
    · trivial
    · exact ht.node i hi

/-! ## Preservation, rule by rule -/

/-- Types for the ports of new nodes (numbered from `g.size`), `ty` elsewhere. -/
def tyX (g : Net) (ty : Endpoint → PT) (f : Nat → Port → PT) : Endpoint → PT :=
  fun e => if g.size ≤ e.node then f (e.node - g.size) e.port else ty e

theorem tyX_old {f : Nat → Port → PT} {e : Endpoint} (h : e.node < g.size) : tyX g ty f e = ty e := by
  simp [tyX, Nat.not_le.mpr h]

theorem tyX_new {f : Nat → Port → PT} (j : Nat) (p : Port) :
    tyX g ty f ⟨g.size + j, p⟩ = f j p := by
  simp [tyX]

theorem node_lt (hg : g.WellFormed) {i : NodeId} {k : Kind} (h : g.kind i = k) (hk : k ≠ .dead) :
    i < g.size := lt_size_of_kind' hg (by rw [h]; exact hk)

/-- The node typing of a `λ`. -/
theorem Typed.lam_ports (ht : Typed g dp ty) (hg : g.WellFormed) {l : NodeId} (hl : g.kind l = .lam) :
    ∃ A B, ty (P l) = (dp l, .arr A B) ∧ ty (A1 l) = (dp l, A) ∧ ty (A2 l) = (dp l, B) := by
  have := ht.node l (node_lt hg hl (by decide)); rw [hl] at this; exact this

theorem Typed.app_ports (ht : Typed g dp ty) (hg : g.WellFormed) {a : NodeId} (ha : g.kind a = .app) :
    ∃ A B, ty (P a) = (dp a, .arr A B) ∧ ty (A1 a) = (dp a, B) ∧ ty (A2 a) = (dp a, A) := by
  have := ht.node a (node_lt hg ha (by decide)); rw [ha] at this; exact this

/-- A fan or a selector carries one type on all its ports. -/
theorem Typed.copier_ports (ht : Typed g dp ty) (hg : g.WellFormed) {f : NodeId}
    (hf : (∃ c, g.kind f = .fan c) ∨ ∃ b, g.kind f = .sel b) :
    ty (A1 f) = ty (P f) ∧ ((∃ c, g.kind f = .fan c) → ty (A2 f) = ty (P f)) := by
  rcases hf with ⟨c, hf⟩ | ⟨b, hf⟩
  · have := ht.node f (node_lt hg hf (by simp)); rw [hf] at this
    cases c
    · obtain ⟨A, h1, h2, h3⟩ := this; exact ⟨h2, fun _ => h3⟩
    · obtain ⟨-, A, h1, h2, h3⟩ := this; exact ⟨h2, fun _ => h3⟩
  · have := ht.node f (node_lt hg hf (by simp)); rw [hf] at this
    obtain ⟨-, A, h1, h2⟩ := this
    exact ⟨h2, fun ⟨c, hc⟩ => by rw [hf] at hc; cases hc⟩

theorem Typed.wire2 {h : Net} (hh : h.WellFormed) (ht : Typed h dp ty) {n : NodeId}
    (h1 : h.kind n = .wire) (h2 : h.kind (n+1) = .wire) :
    Typed ((h.elimWire n).elimWire (n+1)) dp ty := by
  refine Typed.elimWire (elimWire_wf hh h1) (Typed.elimWire hh ht h1) ?_
  rw [elimWire_kind, if_neg (Nat.succ_ne_self n)]; exact h2

/-- **β preserves typing.** -/
theorem Typed.stepBeta (hg : g.WellFormed) (ht : Typed g dp ty) {a l : NodeId}
    (ha : g.kind a = .app) (hl : g.kind l = .lam) (hp : g.PairHyp a l) {dp' : NodeId → Bool}
    (hdold : ∀ i, i < g.size → i ∉ [a, l] → dp' i = dp i) :
    ∃ ty', Typed (g.stepBeta a l) dp' ty' := by
  obtain ⟨hne, hpr, hpr'⟩ := hp
  have hne' := Ne.symm hne
  obtain ⟨hal, ha0⟩ := nd_of_kind hg ha (by simp)
  obtain ⟨hll, hl0⟩ := nd_of_kind hg hl (by simp)
  have ok : ReplaceOK g [a, l] [.wire, .wire] []
      [(A1 a, P g.size), (A2 l, A1 g.size), (A2 a, P (g.size+1)), (A1 l, A1 (g.size+1))] := by
    replace_ok
  have hD : ∀ d ∈ [a, l], d < g.size := by simp [hal, hll]
  obtain ⟨A, B, hPa, h1a, h2a⟩ := ht.app_ports hg ha
  obtain ⟨A', B', hPl, h1l, h2l⟩ := ht.lam_ports hg hl
  have hc := ht.prin hg (by rw [ha]; decide) (by rw [ha]; decide) hpr
  rw [hPa, hPl] at hc
  obtain ⟨hd, rfl, rfl⟩ : dp a = dp l ∧ A = A' ∧ B = B' := by
    rcases hc with h | h | h
    · simp only [Prod.mk.injEq, EALType.arr.injEq] at h; exact ⟨h.1, h.2.1, h.2.2⟩
    · simp at h
    · simp at h
  let ty' := tyX g ty (fun j _ => if j = 0 then (dp a, B) else (dp a, A))
  refine ⟨ty', Typed.wire2 (replace_wf hg ok) ?_ (by rw [← Nat.add_zero g.size, replace_kind_new hD]; rfl)
    (replace_kind_new hD 1)⟩
  refine Typed.replace hg ok ht (fun e he _ => tyX_old he) hdold ?_ (by simp) ?_
  · intro i hi hi'
    obtain ⟨j, rfl⟩ : ∃ j, i = g.size + j := ⟨i - g.size, by omega⟩
    have hj : j < 2 := by simp at hi'; omega
    simp only [Nat.add_sub_cancel_left, P, A1, A2, ty', tyX_new]
    interval_cases j <;> simp [NodeOK]
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · rw [h1a]; simp [ty', tyX, P, Compat.refl]
    · rw [h2l]; simp [ty', tyX, A1, hd, Compat.refl]
    · rw [h2a]; simp [ty', tyX, P, Compat.refl]
    · rw [h1l]; simp [ty', tyX, A1, hd, Compat.refl]

@[simp] theorem tyX_P (f : Nat → Port → PT) (j : Nat) : tyX g ty f (P (g.size + j)) = f j .prin :=
  tyX_new j _
@[simp] theorem tyX_A1 (f : Nat → Port → PT) (j : Nat) : tyX g ty f (A1 (g.size + j)) = f j .aux1 :=
  tyX_new j _
@[simp] theorem tyX_A2 (f : Nat → Port → PT) (j : Nat) : tyX g ty f (A2 (g.size + j)) = f j .aux2 :=
  tyX_new j _
@[simp] theorem tyX_P0 (f : Nat → Port → PT) : tyX g ty f (P g.size) = f 0 .prin := tyX_new 0 _
@[simp] theorem tyX_A10 (f : Nat → Port → PT) : tyX g ty f (A1 g.size) = f 0 .aux1 := tyX_new 0 _
@[simp] theorem tyX_A20 (f : Nat → Port → PT) : tyX g ty f (A2 g.size) = f 0 .aux2 := tyX_new 0 _

/-- Both auxiliary ports of a `λ`/`@` have depth `dp x`. -/
theorem Typed.term_aux (ht : Typed g dp ty) (hg : g.WellFormed) {x : NodeId}
    (hx : g.kind x = .lam ∨ g.kind x = .app) :
    (∃ T, ty (A1 x) = (dp x, T)) ∧ ∃ T, ty (A2 x) = (dp x, T) := by
  rcases hx with hx | hx
  · obtain ⟨A, B, -, h1, h2⟩ := ht.lam_ports hg hx; exact ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
  · obtain ⟨A, B, -, h1, h2⟩ := ht.app_ports hg hx; exact ⟨⟨_, h1⟩, ⟨_, h2⟩⟩

/-- **Copying a `λ`/`@` (by `Δ¹` or by promotion) preserves typing.** -/
theorem Typed.stepCopy (hg : g.WellFormed) (ht : Typed g dp ty) {f x : NodeId} {c : Bool}
    (hf : g.kind f = .fan c) (hx : g.kind x = .lam ∨ g.kind x = .app) (hp : g.PairHyp f x)
    {dp' : NodeId → Bool} (hdold : ∀ i, i < g.size → i ∉ [f, x] → dp' i = dp i)
    (hdnew : ∀ j : Nat, j < 4 → dp' (g.size + j) = true) :
    ∃ ty', Typed (g.stepCopy f x) dp' ty' := by
  have ok := copy_ok' hg hf rfl hx hp.pu hp.ne
  have hdx : dp x = true := by
    cases c
    · exact (ht.promote_dp hg hf hx hp.pu).2
    · exact (ht.copier_dp hg (Or.inl hf) hx hp.pu).2
  obtain ⟨hA1f, hA2f⟩ := ht.copier_ports hg (Or.inl ⟨c, hf⟩)
  have hA2f := hA2f ⟨c, hf⟩
  have hc := ht.prin hg (by rw [hf]; simp) (by rw [hf]; simp) hp.pu
  obtain ⟨⟨T1, h1⟩, ⟨T2, h2⟩⟩ := ht.term_aux hg hx
  have hnx := ht.node x (node_lt hg rfl (by rcases hx with hx | hx <;> rw [hx] <;> decide))
  let ty' := tyX g ty (fun j p => if j < 2 then ty ⟨x, p⟩ else if j = 2 then ty (A1 x) else ty (A2 x))
  refine ⟨ty', Typed.replace hg ok ht (fun e he _ => tyX_old he) hdold ?_ ?_ ?_⟩
  · intro i hi hi'
    obtain ⟨j, rfl⟩ : ∃ j, i = g.size + j := ⟨i - g.size, by omega⟩
    have hj : j < 4 := by simp at hi'; omega
    rw [Nat.add_sub_cancel_left, hdnew j hj]
    rw [hdx] at hnx
    interval_cases j
    · simpa [ty', tyX, P, A1, A2] using hnx
    · simpa [ty', tyX, P, A1, A2] using hnx
    · simp [ty', tyX, P, A1, A2, NodeOK]; exact ⟨T1, by simpa [A1, hdx] using h1⟩
    · simp [ty', tyX, P, A1, A2, NodeOK]; exact ⟨T2, by simpa [A2, hdx] using h2⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp [ty', tyX, A1, A2, Compat.refl]
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · simp only [ty', tyX_P0]; rw [hA1f]; simpa [P] using hc
    · simp only [ty', tyX_P]; rw [hA2f]; simpa [P] using hc
    · simp [ty', Compat.refl]
    · simp [ty', Compat.refl]

/-- **Annihilation preserves typing.** -/
theorem Typed.stepAnn (hg : g.WellFormed) (ht : Typed g dp ty) {f h : NodeId}
    (hf : g.kind f = .fan true) (hh : g.kind h = .fan true) (hp : g.PairHyp f h)
    {dp' : NodeId → Bool} (hdold : ∀ i, i < g.size → i ∉ [f, h] → dp' i = dp i) :
    ∃ ty', Typed (g.stepAnn f h) dp' ty' := by
  obtain ⟨hne, hpr, hpr'⟩ := hp
  have hne' := Ne.symm hne
  obtain ⟨hfl, hf0⟩ := nd_of_kind hg hf (by simp)
  obtain ⟨hhl, hh0⟩ := nd_of_kind hg hh (by simp)
  have ok : ReplaceOK g [f, h] [.wire, .wire] []
      [(A1 f, P g.size), (A1 h, A1 g.size), (A2 f, P (g.size+1)), (A2 h, A1 (g.size+1))] := by
    replace_ok
  have hD : ∀ d ∈ [f, h], d < g.size := by simp [hfl, hhl]
  obtain ⟨hA1f, hA2f⟩ := ht.copier_ports hg (Or.inl ⟨true, hf⟩)
  obtain ⟨hA1h, hA2h⟩ := ht.copier_ports hg (Or.inl ⟨true, hh⟩)
  have hA2f := hA2f ⟨_, hf⟩
  have hA2h := hA2h ⟨_, hh⟩
  have hc := ht.prin hg (by rw [hf]; simp) (by rw [hf]; simp) hpr
  let ty' := tyX g ty (fun _ _ => ty (P f))
  refine ⟨ty', Typed.wire2 (replace_wf hg ok) ?_ (by rw [← Nat.add_zero g.size, replace_kind_new hD]; rfl)
    (replace_kind_new hD 1)⟩
  refine Typed.replace hg ok ht (fun e he _ => tyX_old he) hdold ?_ (by simp) ?_
  · intro i hi hi'
    obtain ⟨j, rfl⟩ : ∃ j, i = g.size + j := ⟨i - g.size, by omega⟩
    have hj : j < 2 := by simp at hi'; omega
    simp only [Nat.add_sub_cancel_left, ty', tyX_P, tyX_A1, tyX_A2]
    interval_cases j <;> simp [NodeOK]
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp only [ty', tyX_P0, tyX_A10, tyX_P, tyX_A1]
    · rw [hA1f]; exact Compat.refl _
    · rw [hA1h]; exact hc.symm
    · rw [hA2f]; exact Compat.refl _
    · rw [hA2h]; exact hc.symm

/-- **Commutation preserves typing**: each copy keeps its original's types. -/
theorem Typed.stepComm (hg : g.WellFormed) (ht : Typed g dp ty) {f h : NodeId} {c d : Bool}
    (hf : g.kind f = .fan c) (hh : g.kind h = .fan d) (hp : g.PairHyp f h)
    {dp' : NodeId → Bool} (hdold : ∀ i, i < g.size → i ∉ [f, h] → dp' i = dp i)
    (hdf : ∀ j : Nat, j < 2 → dp' (g.size + j) = dp f) (hdh : ∀ j : Nat, 2 ≤ j → j < 4 → dp' (g.size + j) = dp h) :
    ∃ ty', Typed (g.stepComm f h) dp' ty' := by
  obtain ⟨hne, hpr, hpr'⟩ := hp
  have hne' := Ne.symm hne
  obtain ⟨hfl, hf0⟩ := nd_of_kind hg hf (by simp)
  obtain ⟨hhl, hh0⟩ := nd_of_kind hg hh (by simp)
  obtain ⟨hA1f, hA2f⟩ := ht.copier_ports hg (Or.inl ⟨c, hf⟩)
  obtain ⟨hA1h, hA2h⟩ := ht.copier_ports hg (Or.inl ⟨d, hh⟩)
  have hA2f := hA2f ⟨_, hf⟩
  have hA2h := hA2h ⟨_, hh⟩
  have hc := ht.prin hg (by rw [hf]; simp) (by rw [hf]; simp) hpr
  have hnf := ht.node f hfl
  have hnh := ht.node h hhl
  rw [hA1f, hA2f] at hnf
  rw [hA1h, hA2h] at hnh
  unfold Net.stepComm
  rw [hf, hh]
  have ok : ReplaceOK g [f, h] [.fan c, .fan c, .fan d, .fan d]
      [(A1 (g.size+2), A1 g.size), (A2 (g.size+2), A1 (g.size+1)), (A1 (g.size+3), A2 g.size),
        (A2 (g.size+3), A2 (g.size+1))]
      [(A1 f, P (g.size+2)), (A2 f, P (g.size+3)), (A1 h, P g.size), (A2 h, P (g.size+1))] := by
    replace_ok
  let ty' := tyX g ty (fun j _ => if j < 2 then ty (P f) else ty (P h))
  refine ⟨ty', Typed.replace hg ok ht (fun e he _ => tyX_old he) hdold ?_ ?_ ?_⟩
  · intro i hi hi'
    obtain ⟨j, rfl⟩ : ∃ j, i = g.size + j := ⟨i - g.size, by omega⟩
    have hj : j < 4 := by simp at hi'; omega
    simp only [Nat.add_sub_cancel_left, ty', tyX_P, tyX_A1, tyX_A2]
    interval_cases j
    · rw [hdf 0 (show (0:Nat) < 2 by decide)]; simpa [hf] using hnf
    · rw [hdf 1 (show (1:Nat) < 2 by decide)]; simpa [hf] using hnf
    · rw [hdh 2 (show (2:Nat) ≤ 2 by decide) (show (2:Nat) < 4 by decide)]; simpa [hh] using hnh
    · rw [hdh 3 (show (2:Nat) ≤ 3 by decide) (show (3:Nat) < 4 by decide)]; simpa [hh] using hnh
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp [ty', hc.symm]
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp [ty', hA1f, hA2f, hA1h, hA2h, hc, hc.symm]

/-- Split a `∀ p ∈ [..], _` over an explicit list. -/
macro "fa_simp" : tactic => `(tactic| simp only [List.forall_mem_cons, List.not_mem_nil,
  IsEmpty.forall_iff, forall_const, implies_true, and_true])

/-- The new nodes of a gadget, numbered from `g.size`. -/
theorem new_index {i : Nat} {K : List Kind} (hi : g.size ≤ i) (hi' : i < g.size + K.length) :
    ∃ j, i = g.size + j ∧ j < K.length := by
  exact ⟨i - g.size, (Nat.add_sub_cancel' hi).symm, Nat.sub_lt_left_of_lt_add hi hi'⟩

/-- A copier's ports all carry its principal type (unfolded form). -/
theorem Typed.fan_ports (ht : Typed g dp ty) (hg : g.WellFormed) {f : NodeId} {c : Bool}
    (hf : g.kind f = .fan c) :
    ty ⟨f, .aux1⟩ = ty ⟨f, .prin⟩ ∧ ty ⟨f, .aux2⟩ = ty ⟨f, .prin⟩ := by
  obtain ⟨h1, h2⟩ := ht.copier_ports hg (Or.inl ⟨c, hf⟩)
  exact ⟨h1, h2 ⟨c, hf⟩⟩

theorem Typed.sel_ports (ht : Typed g dp ty) (hg : g.WellFormed) {s : NodeId} {b : Bool}
    (hs : g.kind s = .sel b) :
    dp s = true ∧ (∃ S, ty ⟨s, .prin⟩ = (true, S)) ∧ ty ⟨s, .aux1⟩ = ty ⟨s, .prin⟩ := by
  have := ht.node s (node_lt hg hs (by simp)); rw [hs] at this
  obtain ⟨h1, S, h2, h3⟩ := this
  exact ⟨h1, ⟨S, h2⟩, h3⟩

/-- **Erasure preserves typing.** -/
theorem Typed.stepErase (hg : g.WellFormed) (ht : Typed g dp ty) {e x : NodeId}
    (he : g.kind e = .era) (hx : g.kind x ≠ .dead ∧ g.kind x ≠ .root ∧ g.kind x ≠ .wire)
    (hp : g.PairHyp e x) {dp' : NodeId → Bool}
    (hdold : ∀ i, i < g.size → i ∉ [e, x] → dp' i = dp i) :
    ∃ ty', Typed (g.stepErase e x) dp' ty' := by
  obtain ⟨hne, hpr, hpr'⟩ := hp
  have hne' := Ne.symm hne
  obtain ⟨hel, he0⟩ := nd_of_kind hg he (by simp)
  obtain ⟨hxl, hx0⟩ := nd_of_kind hg rfl ⟨hx.1, hx.2.1⟩
  let ty' := tyX g ty (fun j _ => if j = 0 then ty (A1 x) else ty (A2 x))
  refine ⟨ty', ?_⟩
  unfold Net.stepErase
  cases hk : g.kind x <;> rw [hk] at hx <;> (try exact absurd rfl hx.2.2) <;>
    simp only [hk] <;>
    refine Typed.replace hg (by replace_ok) ht (fun e he _ => tyX_old he) hdold ?_ (by simp) ?_ <;>
    (try (intro i hi hi'; obtain ⟨j, rfl, hj⟩ := new_index hi hi'; simp only [List.length_cons, List.length_nil] at hj
          interval_cases j <;> simp [NodeOK])) <;>
    (fa_simp; try and_intros) <;> (try simp [ty', tyX, A1, A2, P, Compat.refl])

/-- **A selector copying a `λ`/`@` preserves typing.** -/
theorem Typed.stepSelCopy (hg : g.WellFormed) (ht : Typed g dp ty) {s x : NodeId} {b : Bool}
    (hs : g.kind s = .sel b) (hx : g.kind x = .lam ∨ g.kind x = .app) (hp : g.PairHyp s x)
    {dp' : NodeId → Bool} (hdold : ∀ i, i < g.size → i ∉ [s, x] → dp' i = dp i)
    (hdnew : ∀ j : Nat, j < 3 → dp' (g.size + j) = true) :
    ∃ ty', Typed (g.stepSelCopy s x b) dp' ty' := by
  obtain ⟨hne, hpr, hpr'⟩ := hp
  have hne' := Ne.symm hne
  obtain ⟨hsl, hs0⟩ := nd_of_kind hg hs (by simp)
  obtain ⟨-, hdx⟩ := ht.copier_dp hg (Or.inr ⟨b, hs⟩) hx hpr
  obtain ⟨-, -, hA1s⟩ := ht.sel_ports hg hs
  have hc := ht.prin hg (by rw [hs]; simp) (by rw [hs]; simp) hpr
  simp only [P] at hc
  obtain ⟨⟨T1, h1⟩, ⟨T2, h2⟩⟩ := ht.term_aux hg hx
  have hnx := ht.node x (node_lt hg rfl (by rcases hx with hx | hx <;> rw [hx] <;> decide))
  rw [hdx] at hnx h1 h2
  simp only [A1, A2] at h1 h2
  let ty' := tyX g ty (fun j p => if j = 0 then ty ⟨x, p⟩ else if j = 1 then ty (A1 x) else ty (A2 x))
  refine ⟨ty', ?_⟩
  unfold Net.stepSelCopy
  rcases hx with hx | hx <;> obtain ⟨hxl, hx0⟩ := nd_of_kind hg hx (by simp) <;> rw [hx] <;>
    rw [hx] at hnx <;>
    refine Typed.replace hg (by replace_ok) ht (fun e he _ => tyX_old he) hdold ?_ ?_ ?_
  all_goals first
    | (intro i hi hi'; obtain ⟨j, rfl, hj⟩ := new_index hi hi'; simp only [List.length_cons, List.length_nil] at hj
       rw [Nat.add_sub_cancel_left, hdnew j hj]
       interval_cases j
       · simpa [ty', tyX, P, A1, A2] using hnx
       · simp [ty', tyX, P, A1, A2, NodeOK, h1]
       · simp [ty', tyX, P, A1, A2, NodeOK, h2])
    | (fa_simp; and_intros <;> simp [ty', tyX, A1, A2, P, Compat.refl, hA1s, hc])

/-- **A selector meeting a `Δ¹` picks a branch; typing is preserved.** -/
theorem Typed.stepSelPick (hg : g.WellFormed) (ht : Typed g dp ty) {s f : NodeId} {b : Bool}
    (hs : g.kind s = .sel b) (hf : g.kind f = .fan true) (hp : g.PairHyp s f)
    {dp' : NodeId → Bool} (hdold : ∀ i, i < g.size → i ∉ [s, f] → dp' i = dp i) :
    ∃ ty', Typed (g.stepSelPick s f b) dp' ty' := by
  obtain ⟨hne, hpr, hpr'⟩ := hp
  have hne' := Ne.symm hne
  obtain ⟨hsl, hs0⟩ := nd_of_kind hg hs (by simp)
  obtain ⟨hfl, hf0⟩ := nd_of_kind hg hf (by simp)
  have hD : ∀ d ∈ [s, f], d < g.size := by simp [hsl, hfl]
  obtain ⟨-, -, hA1s⟩ := ht.sel_ports hg hs
  obtain ⟨hA1f, hA2f⟩ := ht.fan_ports hg hf
  have hc := ht.prin hg (by rw [hs]; simp) (by rw [hs]; simp) hpr
  simp only [P] at hc
  let ty' := tyX g ty (fun j _ => if j = 0 then ty (P s) else ty (P f))
  refine ⟨ty', ?_⟩
  unfold Net.stepSelPick
  cases b <;>
  · refine Typed.elimWire (replace_wf hg (by replace_ok))
      (Typed.replace hg (by replace_ok) ht (fun e he _ => tyX_old he) hdold ?_ (by simp) ?_)
      (by rw [← Nat.add_zero g.size, replace_kind_new hD]; rfl)
    · intro i hi hi'; obtain ⟨j, rfl, hj⟩ := new_index hi hi'; simp only [List.length_cons, List.length_nil] at hj
      interval_cases j <;> simp [NodeOK]
    · fa_simp; and_intros <;> simp [ty', tyX, A1, A2, P, branch, Compat.refl, hA1s, hA1f, hA2f, hc,
        hc.symm]

/-- **A selector crossing a `Δ⁰` preserves typing**: the new `Δ⁰` keeps the old one's depth,
the new selectors are at depth 1. -/
theorem Typed.stepSelComm (hg : g.WellFormed) (ht : Typed g dp ty) {s f : NodeId} {b : Bool}
    (hs : g.kind s = .sel b) (hf : g.kind f = .fan false) (hp : g.PairHyp s f)
    {dp' : NodeId → Bool} (hdold : ∀ i, i < g.size → i ∉ [s, f] → dp' i = dp i)
    (hdf : dp' g.size = dp f) (hds : ∀ j : Nat, 1 ≤ j → j < 3 → dp' (g.size + j) = true) :
    ∃ ty', Typed (g.stepSelComm s f b) dp' ty' := by
  obtain ⟨hne, hpr, hpr'⟩ := hp
  have hne' := Ne.symm hne
  obtain ⟨hsl, hs0⟩ := nd_of_kind hg hs (by simp)
  obtain ⟨hfl, hf0⟩ := nd_of_kind hg hf (by simp)
  obtain ⟨-, ⟨S, hS⟩, hA1s⟩ := ht.sel_ports hg hs
  obtain ⟨hA1f, hA2f⟩ := ht.fan_ports hg hf
  have hnf := ht.node f hfl
  rw [hf] at hnf
  obtain ⟨A, hA, -, -⟩ := hnf
  simp only [P] at hA
  have hc := ht.prin hg (by rw [hs]; simp) (by rw [hs]; simp) hpr
  simp only [P] at hc
  have ok : ReplaceOK g [s, f] [.fan false, .sel b, .sel b]
      [(A1 g.size, A1 (g.size+1)), (A2 g.size, A1 (g.size+2))]
      [(A1 s, P g.size), (A1 f, P (g.size+1)), (A2 f, P (g.size+2))] := by
    replace_ok
  let ty' := tyX g ty (fun j _ => if j = 0 then ty (P f) else ty (P s))
  refine ⟨ty', Typed.replace hg ok ht (fun e he _ => tyX_old he) hdold ?_ ?_ ?_⟩
  · intro i hi hi'; obtain ⟨j, rfl, hj⟩ := new_index hi hi'; simp only [List.length_cons, List.length_nil] at hj
    interval_cases j
    · simp [ty', tyX, P, A1, A2, NodeOK, hdf, hA]
    · rw [hds 1 (by decide) (by decide)]; simp [ty', tyX, P, A1, A2, NodeOK, hS]
    · rw [hds 2 (by decide) (by decide)]; simp [ty', tyX, P, A1, A2, NodeOK, hS]
  · fa_simp; and_intros <;> simp [ty', tyX, A1, A2, P, hc.symm]
  · fa_simp; and_intros <;> simp [ty', tyX, A1, A2, P, hA1s, hA1f, hA2f, hc, hc.symm]

/-- **Two selectors meeting preserve typing.** -/
theorem Typed.stepSelSel (hg : g.WellFormed) (ht : Typed g dp ty) {s t : NodeId} {b c : Bool}
    (hs : g.kind s = .sel b) (htk : g.kind t = .sel c) (hp : g.PairHyp s t)
    {dp' : NodeId → Bool} (hdold : ∀ i, i < g.size → i ∉ [s, t] → dp' i = dp i) :
    ∃ ty', Typed (g.stepSelSel s t b c) dp' ty' := by
  obtain ⟨hne, hpr, hpr'⟩ := hp
  have hne' := Ne.symm hne
  obtain ⟨hsl, hs0⟩ := nd_of_kind hg hs (by simp)
  obtain ⟨htl, ht0⟩ := nd_of_kind hg htk (by simp)
  have hD : ∀ d ∈ [s, t], d < g.size := by simp [hsl, htl]
  obtain ⟨-, -, hA1s⟩ := ht.sel_ports hg hs
  obtain ⟨-, -, hA1t⟩ := ht.sel_ports hg htk
  have hc := ht.prin hg (by rw [hs]; simp) (by rw [hs]; simp) hpr
  simp only [P] at hc
  let ty' := tyX g ty (fun j _ => if j = 0 then ty (P s) else ty (P t))
  refine ⟨ty', ?_⟩
  unfold Net.stepSelSel
  split
  · refine Typed.elimWire (replace_wf hg (by replace_ok))
      (Typed.replace hg (by replace_ok) ht (fun e he _ => tyX_old he) hdold ?_ (by simp) ?_)
      (by rw [← Nat.add_zero g.size, replace_kind_new hD]; rfl)
    · intro i hi hi'; obtain ⟨j, rfl, hj⟩ := new_index hi hi'; simp only [List.length_cons, List.length_nil] at hj
      interval_cases j; simp [NodeOK]
    · fa_simp; and_intros <;> simp [ty', tyX, A1, A2, P, hA1s, hA1t, hc.symm, Compat.refl]
  · refine Typed.replace hg (by replace_ok) ht (fun e he _ => tyX_old he) hdold ?_ (by simp) ?_
    · intro i hi hi'; obtain ⟨j, rfl, hj⟩ := new_index hi hi'; simp only [List.length_cons, List.length_nil] at hj
      interval_cases j <;> simp [NodeOK]
    · fa_simp; and_intros <;> simp [ty', tyX, A1, A2, P, hA1s, hA1t, Compat.refl]

/-- **Garbage collection preserves typing.** -/
theorem Typed.garbage (hg : g.WellFormed) (ht : Typed g dp ty) {e : NodeId} {g' : Net}
    (he : g.kind e = .era) (h : g.garbage e = some g') {dp' : NodeId → Bool}
    (hdold : ∀ i, i < g.size → dp' i = dp i) (hdn : dp' g.size = true) :
    ∃ ty', Typed g' dp' ty' := by
  obtain ⟨hel, he0⟩ := nd_of_kind hg he (by simp)
  have hPe : g.Active (P e) := ⟨hel, by simp [P, he, Kind.hasPort]⟩
  have hsym := hg.symm _ hPe
  have hta := hg.target_active _ hPe
  unfold Net.garbage at h
  generalize hgt : g.get (P e) = t at h hsym hta
  obtain ⟨x, q⟩ := t
  simp only at h
  split at h
  · cases h
  rename_i hc
  simp only [not_or] at hc
  obtain ⟨hq, hne⟩ := hc
  have hne' := Ne.symm hne
  have hxl := hta.1
  have hx0 : x ≠ 0 := by
    rintro rfl; have := hta.2; cases q <;> simp_all [hg.root_kind, Kind.hasPort]
  have hD : ∀ d ∈ [e, x], d < g.size := by simp [hel, hxl]
  have hdold' : ∀ i, i < g.size → i ∉ [e, x] → dp' i = dp i := fun i hi _ => hdold i hi
  have hfan : ∀ c, g.kind x = .fan c → ty ⟨x, .aux1⟩ = ty ⟨x, .prin⟩ ∧ ty ⟨x, .aux2⟩ = ty ⟨x, .prin⟩ :=
    fun c hk => ht.fan_ports hg hk
  have hfan1 : g.kind x = .fan true → ∃ S, ty ⟨x, .prin⟩ = (true, S) := by
    intro hk; have := ht.node x hxl; rw [hk] at this; obtain ⟨-, S, h1, -⟩ := this; exact ⟨S, h1⟩
  let ty' := tyX g ty (fun j _ => if j = 0 then ty (P x) else ty (A2 x))
  refine ⟨ty', ?_⟩
  split at h <;> cases h <;> rename_i hk <;> simp only [Endpoint.mk.injEq] at * <;>
    (try subst_vars)
  · obtain ⟨h1, h2⟩ := hfan _ hk
    refine Typed.elimWire (replace_wf hg (by replace_ok))
      (Typed.replace hg (by replace_ok) ht (fun e he _ => tyX_old he) hdold' ?_ (by simp) ?_)
      (by rw [← Nat.add_zero g.size, replace_kind_new hD]; rfl)
    · intro i hi hi'; obtain ⟨j, rfl, hj⟩ := new_index hi hi'
      simp only [List.length_cons, List.length_nil] at hj
      interval_cases j; simp [NodeOK, ty', tyX, P, A1]
    · fa_simp; and_intros <;> simp [ty', tyX, P, A1, A2, Compat.refl, h1, h2]
  · obtain ⟨h1, h2⟩ := hfan _ hk
    refine Typed.elimWire (replace_wf hg (by replace_ok))
      (Typed.replace hg (by replace_ok) ht (fun e he _ => tyX_old he) hdold' ?_ (by simp) ?_)
      (by rw [← Nat.add_zero g.size, replace_kind_new hD]; rfl)
    · intro i hi hi'; obtain ⟨j, rfl, hj⟩ := new_index hi hi'
      simp only [List.length_cons, List.length_nil] at hj
      interval_cases j; simp [NodeOK, ty', tyX, P, A1]
    · fa_simp; and_intros <;> simp [ty', tyX, P, A1, A2, Compat.refl, h1, h2]
  · obtain ⟨h1, h2⟩ := hfan _ hk
    obtain ⟨S, hS⟩ := hfan1 hk
    refine Typed.replace hg (by replace_ok) ht (fun e he _ => tyX_old he) hdold' ?_ (by simp) ?_
    · intro i hi hi'; obtain ⟨j, rfl, hj⟩ := new_index hi hi'
      simp only [List.length_cons, List.length_nil] at hj
      interval_cases j; simp [NodeOK, ty', tyX, P, A1, hdn, hS]
    · fa_simp; and_intros <;> simp [ty', tyX, P, A1, A2, Compat.refl, h1, h2]
  · obtain ⟨h1, h2⟩ := hfan _ hk
    obtain ⟨S, hS⟩ := hfan1 hk
    refine Typed.replace hg (by replace_ok) ht (fun e he _ => tyX_old he) hdold' ?_ (by simp) ?_
    · intro i hi hi'; obtain ⟨j, rfl, hj⟩ := new_index hi hi'
      simp only [List.length_cons, List.length_nil] at hj
      interval_cases j; simp [NodeOK, ty', tyX, P, A1, hdn, hS]
    · fa_simp; and_intros <;> simp [ty', tyX, P, A1, A2, Compat.refl, h1, h2]
  · refine Typed.replace hg (by replace_ok) ht (fun e he _ => tyX_old he) hdold' ?_ (by simp) ?_
    · intro i hi hi'; obtain ⟨j, rfl, hj⟩ := new_index hi hi'
      simp only [List.length_cons, List.length_nil] at hj
      interval_cases j; simp [NodeOK]
    · fa_simp; simp [ty', tyX, P, Compat.refl]
  · refine Typed.replace hg (by replace_ok) ht (fun e he _ => tyX_old he) hdold' ?_ (by simp) ?_
    · intro i hi hi'; obtain ⟨j, rfl, hj⟩ := new_index hi hi'
      simp only [List.length_cons, List.length_nil] at hj
      interval_cases j <;> simp [NodeOK]
    · fa_simp; and_intros <;> simp [ty', tyX, P, A2, Compat.refl]

/-! ## The evaluator preserves typability -/

/-- Depths after `stepPair u v`: old nodes keep theirs; copies made by a commutation keep their
original's; the `Δ⁰` rebuilt by a selector crossing keeps the old one's; all else is depth 1. -/
def stepDp (g : Net) (dp : NodeId → Bool) (u v : NodeId) : NodeId → Bool := fun i =>
  if i < g.size then dp i else
  match g.kind u, g.kind v with
  | .fan _, .fan _ => if i < g.size + 2 then dp u else dp v
  | .sel _, .fan false => if i = g.size then dp v else true
  | .fan false, .sel _ => if i = g.size then dp u else true
  | _, _ => true

theorem stepDp_old {u v i : NodeId} (hi : i < g.size) : stepDp g dp u v i = dp i := by
  simp [stepDp, hi]

theorem stepDp_ff {u v i : NodeId} {c d : Bool} (hu : g.kind u = .fan c) (hv : g.kind v = .fan d)
    (hi : g.size ≤ i) : stepDp g dp u v i = if i < g.size + 2 then dp u else dp v := by
  unfold stepDp; rw [if_neg (Nat.not_lt.mpr hi), hu, hv]

theorem stepDp_sf {u v i : NodeId} {b : Bool} (hu : g.kind u = .sel b) (hv : g.kind v = .fan false)
    (hi : g.size ≤ i) : stepDp g dp u v i = if i = g.size then dp v else true := by
  unfold stepDp; rw [if_neg (Nat.not_lt.mpr hi), hu, hv]

theorem stepDp_fs {u v i : NodeId} {b : Bool} (hu : g.kind u = .fan false) (hv : g.kind v = .sel b)
    (hi : g.size ≤ i) : stepDp g dp u v i = if i = g.size then dp u else true := by
  unfold stepDp; rw [if_neg (Nat.not_lt.mpr hi), hu, hv]

/-- **One interaction preserves typing.** -/
theorem Typed.stepPair (hg : g.WellFormed) (ht : Typed g dp ty) {u v : NodeId} {g' : Net}
    (hact : g.isActivePair u v = true) (h : g.stepPair u v = some g') :
    ∃ ty', Typed g' (stepDp g dp u v) ty' := by
  have hp := PairHyp.of_active hact
  have hq := hp.symm
  have hold : ∀ i, i < g.size → ∀ D : List NodeId, i ∉ D → stepDp g dp u v i = dp i :=
    fun i hi _ _ => stepDp_old hi
  unfold Net.stepPair at h
  split at h <;> (try cases h) <;> rename_i hu hv
  all_goals first
    | exact ht.stepBeta hg hu hv hp (hold · · _)
    | exact ht.stepBeta hg hv hu hq (hold · · _)
    | exact ht.stepCopy hg hu (by simp [hv]) hp (hold · · _)
        (fun j hj => by simp [stepDp, hu, hv])
    | exact ht.stepCopy hg hv (by simp [hu]) hq (hold · · _)
        (fun j hj => by simp [stepDp, hu, hv])
    | exact ht.stepAnn hg hu hv hp (hold · · _)
    | exact ht.stepComm hg hu hv hp (hold · · _)
        (fun j hj => by
          rw [stepDp_ff (i := g.size + j) hu hv (by omega),
            if_pos (show g.size + j < g.size + 2 by omega)])
        (fun j hj hj' => by
          rw [stepDp_ff (i := g.size + j) hu hv (by omega),
            if_neg (show ¬ (g.size + j < g.size + 2) by omega)])
    | exact ht.stepErase hg hu (by simp [hv]) hp (hold · · _)
    | exact ht.stepErase hg hv (by simp [hu]) hq (hold · · _)
    | exact ht.stepSelCopy hg hu (by simp [hv]) hp (hold · · _)
        (fun j hj => by simp [stepDp, hu, hv])
    | exact ht.stepSelCopy hg hv (by simp [hu]) hq (hold · · _)
        (fun j hj => by simp [stepDp, hu, hv])
    | exact ht.stepSelPick hg hu hv hp (hold · · _)
    | exact ht.stepSelPick hg hv hu hq (hold · · _)
    | exact ht.stepSelComm hg hu hv hp (hold · · _) (by rw [stepDp_sf hu hv le_rfl, if_pos rfl])
        (fun j hj hj' => by
          rw [stepDp_sf (i := g.size + j) hu hv (by omega),
            if_neg (show ¬ (g.size + j = g.size) by omega)])
    | exact ht.stepSelComm hg hv hu hq (hold · · _) (by rw [stepDp_fs hu hv le_rfl, if_pos rfl])
        (fun j hj hj' => by
          rw [stepDp_fs (i := g.size + j) hu hv (by omega),
            if_neg (show ¬ (g.size + j = g.size) by omega)])
    | exact ht.stepSelSel hg hu hv hp (hold · · _)

/-- A net with some typing. -/
def Typable (g : Net) : Prop := ∃ dp ty, Typed g dp ty

theorem Typable.eagerAt (hg : g.WellFormed) (ht : g.Typable) {i : NodeId} {g' : Net}
    (h : g.eagerAt i = some g') : g'.Typable := by
  obtain ⟨dp, ty, ht⟩ := ht
  unfold Net.eagerAt at h
  dsimp only at h
  by_cases h1 : isEager (g.kind i) = true
  · rw [if_pos h1] at h
    by_cases h2 : (g.get (P i)).port = .prin ∧ g.isActivePair i (g.get (P i)).node = true
    · rw [if_pos h2] at h
      obtain ⟨ty', h'⟩ := ht.stepPair hg h2.2 h
      exact ⟨_, _, h'⟩
    · rw [if_neg h2] at h
      by_cases h3 : g.kind i = .era
      · rw [if_pos h3] at h
        obtain ⟨ty', h'⟩ := ht.garbage hg h3 h (dp' := fun j => if j < g.size then dp j else true)
          (fun j hj => by simp [hj]) (by simp)
        exact ⟨_, _, h'⟩
      · rw [if_neg h3] at h; cases h
  · rw [if_neg h1] at h; cases h

theorem Typable.eagerOnce (hg : g.WellFormed) (ht : g.Typable) {g' : Net}
    (h : g.eagerOnce = some g') : g'.Typable := by
  unfold Net.eagerOnce at h
  cases hf : (List.range g.size).find? (fun i => (g.eagerAt i).isSome) with
  | none => rw [hf] at h; cases h
  | some i => rw [hf] at h; exact ht.eagerAt hg h

theorem Typable.eagerAll : ∀ (fuel : Nat) {g : Net}, g.WellFormed → g.Typable →
    (Net.eagerAll fuel g).Typable
  | 0, _, _, ht => ht
  | fuel + 1, g, hg, ht => by
    unfold Net.eagerAll
    cases h : g.eagerOnce with
    | none => exact ht
    | some g' => exact Typable.eagerAll fuel (eagerOnce_wf hg h) (ht.eagerOnce hg h)

/-- **The evaluator preserves typability.** -/
theorem Typable.run (eagerFuel walk : Nat) :
    ∀ (steps : Nat) {g : Net}, g.WellFormed → g.Typable → (run eagerFuel walk steps g).1.Typable
  | 0, _, hg, ht => Typable.eagerAll _ hg ht
  | steps + 1, g, hg, ht => by
    have hg1 := eagerAll_wf eagerFuel hg
    have ht1 := Typable.eagerAll eagerFuel hg ht
    unfold Net.run
    dsimp only
    cases hr : (Net.eagerAll eagerFuel g).findRedex walk with
    | none => exact ht1
    | some p =>
      obtain ⟨u, v⟩ := p
      have hact := findRedexAux_active _ _ _ _ u v hr
      dsimp only
      cases hs : (Net.eagerAll eagerFuel g).stepPair u v with
      | none => exact ht1
      | some g' =>
        obtain ⟨dp, ty, ht1⟩ := ht1
        obtain ⟨ty', h'⟩ := ht1.stepPair hg1 hact hs
        exact Typable.run eagerFuel walk steps (stepPair_wf hg1 hact hs) ⟨_, _, h'⟩

end Net
end SL2
end LambdaEval
