import LambdaEval.Proofs.SL2.Net
import Mathlib.Data.List.Nodup

/-!
# Well-Formedness of the Generic SL₂ Rewrites

`replace` preserves `WellFormed` under the side conditions `ReplaceOK` (every boundary port of a
killed node is mapped to exactly one new port, every new port is used exactly once, and the
non-boundary ports of killed nodes only link among themselves). `elimWire` preserves it for a
live wire node.
-/

set_option linter.deprecated false

local macro "nomega" : tactic => `(tactic| ((try simp only [LambdaEval.SL2.NodeId] at *); omega))

namespace LambdaEval
namespace SL2
namespace Net

/-! ## Lookup lemmas -/

theorem lookupB_eq_of_mem {bm : List (Endpoint × Endpoint)} {o m : Endpoint}
    (hnd : (bm.map Prod.fst).Nodup) (hmem : (o, m) ∈ bm) : lookupB bm o = some m := by
  induction bm with
  | nil => cases hmem
  | cons p rest ih =>
    obtain ⟨o', m'⟩ := p
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [lookupB]
    rcases List.mem_cons.mp hmem with h | h
    · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp
    · have hne : o' ≠ o := by
        intro he; subst he; exact hnd.1 (List.mem_map.mpr ⟨_, h, rfl⟩)
      simp [hne, ih hnd.2 h]

theorem lookupB_eq_none {bm : List (Endpoint × Endpoint)} {o : Endpoint}
    (h : o ∉ bm.map Prod.fst) : lookupB bm o = none := by
  induction bm with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨o', m'⟩ := p
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [lookupB, Ne.symm h.1, ite_false]
    exact ih h.2

theorem lookupB_some_mem {bm : List (Endpoint × Endpoint)} {o m : Endpoint}
    (h : lookupB bm o = some m) : (o, m) ∈ bm := by
  induction bm with
  | nil => cases h
  | cons p rest ih =>
    obtain ⟨o', m'⟩ := p
    simp only [lookupB] at h
    split at h
    · cases h; rename_i he; subst he; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem revB_eq_of_mem {bm : List (Endpoint × Endpoint)} {o m : Endpoint}
    (hnd : (bm.map Prod.snd).Nodup) (hmem : (o, m) ∈ bm) : revB bm m = some o := by
  induction bm with
  | nil => cases hmem
  | cons p rest ih =>
    obtain ⟨o', m'⟩ := p
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [revB]
    rcases List.mem_cons.mp hmem with h | h
    · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp
    · have hne : m' ≠ m := by
        intro he; subst he; exact hnd.1 (List.mem_map.mpr ⟨_, h, rfl⟩)
      simp [hne, ih hnd.2 h]

theorem revB_eq_none {bm : List (Endpoint × Endpoint)} {m : Endpoint}
    (h : m ∉ bm.map Prod.snd) : revB bm m = none := by
  induction bm with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨o', m'⟩ := p
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [revB, Ne.symm h.1, ite_false]
    exact ih h.2

/-- Both endpoints of every internal wire, in order. -/
def iEnds (I : List (Endpoint × Endpoint)) : List Endpoint := I.flatMap fun p => [p.1, p.2]

theorem lookupI_eq_none {I : List (Endpoint × Endpoint)} {e : Endpoint}
    (h : e ∉ iEnds I) : lookupI I e = none := by
  induction I with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨a, b⟩ := p
    simp only [iEnds, List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons,
      not_or] at h
    simp only [lookupI, Ne.symm h.1, ite_false, Ne.symm h.2.1, ite_false]
    exact ih h.2.2

theorem lookupI_fst {I : List (Endpoint × Endpoint)} {a b : Endpoint}
    (hnd : (iEnds I).Nodup) (hmem : (a, b) ∈ I) : lookupI I a = some b := by
  induction I with
  | nil => cases hmem
  | cons p rest ih =>
    obtain ⟨a', b'⟩ := p
    simp only [iEnds, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, not_or] at hnd
    simp only [lookupI]
    rcases List.mem_cons.mp hmem with h | h
    · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp
    · have ha : a ∈ iEnds rest := List.mem_flatMap.mpr ⟨_, h, by simp⟩
      have h1 : a' ≠ a := fun he => hnd.1.2 (he ▸ ha)
      have h2 : b' ≠ a := fun he => hnd.2.1 (he ▸ ha)
      simp [h1, h2, ih hnd.2.2 h]

theorem lookupI_snd {I : List (Endpoint × Endpoint)} {a b : Endpoint}
    (hnd : (iEnds I).Nodup) (hmem : (a, b) ∈ I) : lookupI I b = some a := by
  induction I with
  | nil => cases hmem
  | cons p rest ih =>
    obtain ⟨a', b'⟩ := p
    simp only [iEnds, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, not_or] at hnd
    simp only [lookupI]
    rcases List.mem_cons.mp hmem with h | h
    · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      simp [hnd.1.1]
    · have hb : b ∈ iEnds rest := List.mem_flatMap.mpr ⟨_, h, by simp⟩
      have h1 : a' ≠ b := fun he => hnd.1.2 (he ▸ hb)
      have h2 : b' ≠ b := fun he => hnd.2.1 (he ▸ hb)
      simp [h1, h2, ih hnd.2.2 h]

theorem lookupI_some {I : List (Endpoint × Endpoint)} {e m : Endpoint}
    (h : lookupI I e = some m) : (e, m) ∈ I ∨ (m, e) ∈ I := by
  induction I with
  | nil => cases h
  | cons p rest ih =>
    obtain ⟨a, b⟩ := p
    simp only [lookupI] at h
    split at h
    · cases h; rename_i he; subst he; exact Or.inl List.mem_cons_self
    · split at h
      · cases h; simp_all
      · rcases ih h with h' | h'
        · exact Or.inl (List.mem_cons_of_mem _ h')
        · exact Or.inr (List.mem_cons_of_mem _ h')

/-! ## Side conditions for `replace` -/

/-- Endpoint `e` is a port of one of the newly allocated nodes. -/
def NewActive (g : Net) (K : List Kind) (e : Endpoint) : Prop :=
  g.size ≤ e.node ∧ e.node < g.size + K.length ∧
    (K.getD (e.node - g.size) .dead).hasPort e.port = true

structure ReplaceOK (g : Net) (D : List NodeId) (K : List Kind)
    (I : List (Endpoint × Endpoint)) (bm : List (Endpoint × Endpoint)) : Prop where
  dead_lt : ∀ d ∈ D, d < g.size
  dead_ne_root : ∀ d ∈ D, d ≠ 0
  kinds_ok : ∀ k ∈ K, k ≠ .dead ∧ k ≠ .root
  keys_nodup : (bm.map Prod.fst).Nodup
  keys_active : ∀ p ∈ bm, g.Active p.1 ∧ p.1.node ∈ D
  vals_new : ∀ p ∈ bm, g.NewActive K p.2
  ends_new : ∀ e ∈ iEnds I, g.NewActive K e
  new_nodup : (iEnds I ++ bm.map Prod.snd).Nodup
  new_cover : ∀ e, g.NewActive K e → e ∈ iEnds I ∨ e ∈ bm.map Prod.snd
  internal_ne : ∀ p ∈ I, p.1 ≠ p.2
  closed : ∀ q, g.Active q → q.node ∈ D → q ∉ bm.map Prod.fst →
    (g.get q).node ∈ D ∧ g.get q ∉ bm.map Prod.fst

variable {g : Net} {D : List NodeId} {K : List Kind} {I bm : List (Endpoint × Endpoint)}

theorem replace_size : (g.replace D K I bm).size = g.size + K.length := rfl

theorem replace_kind (i : NodeId) :
    (g.replace D K I bm).kind i =
      if i ∈ D then .dead else if g.size ≤ i then K.getD (i - g.size) .dead else g.kind i := rfl

theorem replace_get_old {e : Endpoint} (he : e.node < g.size) :
    (g.replace D K I bm).get e = imgB bm (g.get e) := by
  simp [get, replace, Nat.not_le.mpr he]

theorem replace_get_internal {e m : Endpoint} (he : g.size ≤ e.node)
    (hm : lookupI I e = some m) : (g.replace D K I bm).get e = m := by
  simp [get, replace, he, hm]

theorem replace_get_bm {e o : Endpoint} (he : g.size ≤ e.node)
    (hI : lookupI I e = none) (ho : revB bm e = some o) :
    (g.replace D K I bm).get e = imgB bm (g.get o) := by
  simp [get, replace, he, hI, ho]

theorem imgB_of_not_key {y : Endpoint} (h : y ∉ bm.map Prod.fst) : imgB bm y = y := by
  simp [imgB, lookupB_eq_none h]

theorem imgB_of_mem (hnd : (bm.map Prod.fst).Nodup) {o m : Endpoint} (h : (o, m) ∈ bm) :
    imgB bm o = m := by
  simp [imgB, lookupB_eq_of_mem hnd h]

theorem newActive_node_ge {e : Endpoint} (h : g.NewActive K e) : g.size ≤ e.node := h.1

theorem replace_active_iff (ok : ReplaceOK g D K I bm) (e : Endpoint) :
    (g.replace D K I bm).Active e ↔
      (e.node < g.size ∧ e.node ∉ D ∧ g.Active e) ∨ g.NewActive K e := by
  unfold Active NewActive
  rw [replace_size, replace_kind]
  constructor
  · rintro ⟨hlt, hp⟩
    by_cases hD : e.node ∈ D
    · simp [hD, Kind.hasPort] at hp
    · rw [if_neg hD] at hp
      by_cases hle : g.size ≤ e.node
      · rw [if_pos hle] at hp; exact Or.inr ⟨hle, hlt, hp⟩
      · rw [if_neg hle] at hp; exact Or.inl ⟨Nat.lt_of_not_le hle, hD, Nat.lt_of_not_le hle, hp⟩
  · rintro (⟨hlt, hD, -, hp⟩ | ⟨hle, hlt, hp⟩)
    · refine ⟨Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _), ?_⟩
      rw [if_neg hD, if_neg (Nat.not_le.mpr hlt)]; exact hp
    · refine ⟨hlt, ?_⟩
      have hD : e.node ∉ D := fun hm => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (ok.dead_lt _ hm) hle)
      rw [if_neg hD, if_pos hle]; exact hp

theorem key_node_mem (ok : ReplaceOK g D K I bm) {o : Endpoint} (h : o ∈ bm.map Prod.fst) :
    o.node ∈ D := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  exact (ok.keys_active p hp).2

theorem key_active (ok : ReplaceOK g D K I bm) {o : Endpoint} (h : o ∈ bm.map Prod.fst) :
    g.Active o := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  exact (ok.keys_active p hp).1

/-- The old neighbour of a non-boundary endpoint outside `D` is outside `D` or a boundary port. -/
theorem nbr_cases (hg : g.WellFormed) (ok : ReplaceOK g D K I bm) {x : Endpoint}
    (hx : g.Active x) (hxD : x.node ∉ D ∨ x ∈ bm.map Prod.fst) :
    g.get x ∈ bm.map Prod.fst ∨ (g.get x).node ∉ D := by
  by_cases hk : g.get x ∈ bm.map Prod.fst
  · exact Or.inl hk
  · refine Or.inr fun hD => ?_
    have hy := hg.target_active x hx
    obtain ⟨h1, h2⟩ := ok.closed _ hy hD hk
    rw [hg.symm x hx] at h1 h2
    rcases hxD with h | h
    · exact h h1
    · exact h2 h

theorem new_not_iEnds_of_bm (ok : ReplaceOK g D K I bm) {e : Endpoint}
    (h : e ∈ bm.map Prod.snd) : e ∉ iEnds I := fun hi =>
  (List.nodup_append.mp ok.new_nodup).2.2 _ hi _ h rfl

theorem replace_wf (hg : g.WellFormed) (ok : ReplaceOK g D K I bm) :
    (g.replace D K I bm).WellFormed := by
  have hknd := ok.keys_nodup
  have hvnd : (bm.map Prod.snd).Nodup := (List.nodup_append.mp ok.new_nodup).2.1
  have hind : (iEnds I).Nodup := (List.nodup_append.mp ok.new_nodup).1
  have hkey_old : ∀ o ∈ bm.map Prod.fst, o.node < g.size := fun o h =>
    ok.dead_lt _ (key_node_mem ok h)
  -- external endpoints are never keys
  have hext_nk : ∀ x : Endpoint, x.node ∉ D → x ∉ bm.map Prod.fst := fun x hx hk =>
    hx (key_node_mem ok hk)
  -- get of a boundary value
  have hget_bm : ∀ o e, (o, e) ∈ bm →
      (g.replace D K I bm).get e = imgB bm (g.get o) := by
    intro o e hmem
    have hnew := ok.vals_new _ hmem
    exact replace_get_bm hnew.1
      (lookupI_eq_none (new_not_iEnds_of_bm ok (List.mem_map.mpr ⟨_, hmem, rfl⟩)))
      (revB_eq_of_mem hvnd hmem)
  -- the far end of a key: a new port or an external endpoint, with the reverse link
  have hfar : ∀ o ∈ bm.map Prod.fst,
      (g.replace D K I bm).Active (imgB bm (g.get o)) ∧ imgB bm (g.get o) ≠ imgB bm o ∧
        (g.replace D K I bm).get (imgB bm (g.get o)) = imgB bm o := by
    intro o ho
    have hoa := key_active ok ho
    have hy := hg.target_active o hoa
    rcases nbr_cases hg ok hoa (Or.inr ho) with hk | hnd
    · obtain ⟨⟨y', m2⟩, hp, hy'⟩ := List.mem_map.mp hk
      simp only at hy'; subst hy'
      rw [imgB_of_mem hknd hp]
      have hnew := ok.vals_new _ hp
      refine ⟨(replace_active_iff ok _).mpr (Or.inr hnew), ?_, ?_⟩
      · obtain ⟨⟨o', m⟩, hpo, hoo⟩ := List.mem_map.mp ho
        simp only at hoo; subst hoo
        rw [imgB_of_mem hknd hpo]
        intro hm; subst hm
        have := List.inj_on_of_nodup_map hvnd hp hpo rfl
        simp only [Prod.mk.injEq, and_true] at this
        exact hg.no_self_loop _ hoa this
      · rw [hget_bm _ _ hp, hg.symm o hoa]
    · rw [imgB_of_not_key (fun hk => hnd (key_node_mem ok hk))]
      refine ⟨(replace_active_iff ok _).mpr (Or.inl ⟨hy.1, hnd, hy⟩), ?_, ?_⟩
      · obtain ⟨⟨o', m⟩, hpo, hoo⟩ := List.mem_map.mp ho
        simp only at hoo; subst hoo
        rw [imgB_of_mem hknd hpo]
        intro hm
        have h1 := hy.1; have h2 : g.size ≤ m.node := (ok.vals_new _ hpo).1
        rw [hm] at h1; nomega
      · rw [replace_get_old hy.1, hg.symm o hoa]
  -- all three link properties at once
  have hall : ∀ e, (g.replace D K I bm).Active e →
      (g.replace D K I bm).Active ((g.replace D K I bm).get e) ∧
      (g.replace D K I bm).get e ≠ e ∧
      (g.replace D K I bm).get ((g.replace D K I bm).get e) = e := by
    intro e he
    rcases (replace_active_iff ok e).mp he with ⟨hlt, hD, hga⟩ | hnew
    · rw [replace_get_old hlt]
      rcases nbr_cases hg ok hga (Or.inl hD) with hk | hnd
      · obtain ⟨⟨y, m⟩, hp, hy⟩ := List.mem_map.mp hk
        simp only at hy
        rw [← hy, imgB_of_mem hknd hp]
        have hnew := ok.vals_new _ hp
        refine ⟨(replace_active_iff ok _).mpr (Or.inr hnew), ?_, ?_⟩
        · intro hme; have h2 : g.size ≤ m.node := hnew.1; rw [hme] at h2; nomega
        · rw [hget_bm _ _ hp, hy, hg.symm e hga, imgB_of_not_key (hext_nk e hD)]
      · have hya := hg.target_active e hga
        rw [imgB_of_not_key (fun hk => hnd (key_node_mem ok hk))]
        refine ⟨(replace_active_iff ok _).mpr (Or.inl ⟨hya.1, hnd, hya⟩),
          hg.no_self_loop e hga, ?_⟩
        rw [replace_get_old hya.1, hg.symm e hga, imgB_of_not_key (hext_nk e hD)]
    · rcases ok.new_cover e hnew with hi | hv
      · obtain ⟨⟨a, b⟩, hp, hab⟩ := List.mem_flatMap.mp hi
        have hne := ok.internal_ne _ hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hab hne
        have hfst := lookupI_fst hind hp
        have hsnd := lookupI_snd hind hp
        have hbe : a ∈ iEnds I ∧ b ∈ iEnds I :=
          ⟨List.mem_flatMap.mpr ⟨_, hp, by simp⟩, List.mem_flatMap.mpr ⟨_, hp, by simp⟩⟩
        rcases hab with rfl | rfl
        · have hb := ok.ends_new _ hbe.2
          rw [replace_get_internal hnew.1 hfst]
          exact ⟨(replace_active_iff ok _).mpr (Or.inr hb), Ne.symm hne,
            replace_get_internal hb.1 hsnd⟩
        · have ha := ok.ends_new _ hbe.1
          rw [replace_get_internal hnew.1 hsnd]
          exact ⟨(replace_active_iff ok _).mpr (Or.inr ha), hne,
            replace_get_internal ha.1 hfst⟩
      · obtain ⟨⟨o, m⟩, hp, hm⟩ := List.mem_map.mp hv
        simp only at hm; subst hm
        have ho : o ∈ bm.map Prod.fst := List.mem_map.mpr ⟨_, hp, rfl⟩
        obtain ⟨h1, h2, h3⟩ := hfar o ho
        rw [imgB_of_mem hknd hp] at h2 h3
        rw [hget_bm _ _ hp]
        exact ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_, ?_, fun e he => (hall e he).1, fun e he => (hall e he).2.1,
    fun e he => (hall e he).2.2⟩
  · rw [replace_size]; exact Nat.lt_of_lt_of_le hg.root_pos (Nat.le_add_right _ _)
  · rw [replace_kind, if_neg (fun h => ok.dead_ne_root 0 h rfl),
      if_neg (Nat.not_le.mpr hg.root_pos)]; exact hg.root_kind
  · intro i hi
    rw [replace_kind] at hi
    split at hi
    · cases hi
    · split at hi
      · rename_i hle
        by_cases hlt : i - g.size < K.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] at hi
          exact absurd hi (ok.kinds_ok _ (List.getElem_mem hlt)).2
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hi
          cases hi
      · exact hg.root_unique i hi
  · intro i hi
    rw [replace_size] at hi
    have hD : i ∉ D := fun h => by have := ok.dead_lt _ h; nomega
    rw [replace_kind, if_neg hD, if_pos (by nomega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by nomega)]
    rfl

/-! ## `elimWire` -/

theorem elimWire_kind (w i : NodeId) :
    (g.elimWire w).kind i = if i = w then .dead else g.kind i := by
  simp [elimWire, Function.update_apply]

theorem elimWire_size (w : NodeId) : (g.elimWire w).size = g.size := rfl

theorem elimWire_get (w : NodeId) (e : Endpoint) :
    (g.elimWire w).get e =
      if g.get (P w) = A1 w then g.get e
      else if e = g.get (P w) then g.get (A1 w)
      else if e = g.get (A1 w) then g.get (P w) else g.get e := rfl

theorem elimWire_active_iff (w : NodeId) (e : Endpoint) :
    (g.elimWire w).Active e ↔ g.Active e ∧ e.node ≠ w := by
  unfold Active
  rw [elimWire_size, elimWire_kind]
  by_cases h : e.node = w
  · simp [h, Kind.hasPort]
  · simp [h]

theorem elimWire_wf (hg : g.WellFormed) {w : NodeId} (hw : g.kind w = .wire) :
    (g.elimWire w).WellFormed := by
  have hwlt : w < g.size := by
    by_contra h; have := hg.dead_above w (Nat.le_of_not_lt h); rw [hw] at this; cases this
  have hPa : g.Active (P w) := ⟨hwlt, by simp [P, hw, Kind.hasPort]⟩
  have hAa : g.Active (A1 w) := ⟨hwlt, by simp [A1, hw, Kind.hasPort]⟩
  -- the only active ports of `w` are `P w` and `A1 w`
  have hports : ∀ e, g.Active e → e.node = w → e = P w ∨ e = A1 w := by
    intro e he hn
    obtain ⟨n, p⟩ := e
    simp only at hn; subst hn
    have := he.2; simp only [hw] at this
    cases p <;> simp_all [P, A1, Kind.hasPort]
  have hall : ∀ e, (g.elimWire w).Active e →
      (g.elimWire w).Active ((g.elimWire w).get e) ∧ (g.elimWire w).get e ≠ e ∧
      (g.elimWire w).get ((g.elimWire w).get e) = e := by
    intro e he
    obtain ⟨hea, hen⟩ := (elimWire_active_iff w e).mp he
    have hya := hg.target_active e hea
    -- the old neighbour of a port outside `w` that is not `a`/`b` avoids `w`
    by_cases hloop : g.get (P w) = A1 w
    · have hyw : (g.get e).node ≠ w := by
        intro hyn
        rcases hports _ hya hyn with h | h
        · apply hen; have := congrArg g.get h; rw [hg.symm e hea, hloop] at this
          rw [this]; rfl
        · apply hen; have := congrArg g.get h
          rw [hg.symm e hea, ← hloop, hg.symm _ hPa] at this; rw [this]; rfl
      simp only [elimWire_get, hloop, if_true]
      refine ⟨(elimWire_active_iff w _).mpr ⟨hya, hyw⟩, hg.no_self_loop e hea, hg.symm e hea⟩
    · have hbP : g.get (A1 w) ≠ P w := by
        intro h; apply hloop; rw [← h, hg.symm _ hAa]
      have haA := hg.target_active _ hPa
      have hbA := hg.target_active _ hAa
      have ha_w : (g.get (P w)).node ≠ w := by
        intro hn
        rcases hports _ haA hn with h | h
        · exact hg.no_self_loop _ hPa h
        · exact hloop h
      have hb_w : (g.get (A1 w)).node ≠ w := by
        intro hn
        rcases hports _ hbA hn with h | h
        · exact hbP h
        · exact hg.no_self_loop _ hAa h
      have hab : g.get (P w) ≠ g.get (A1 w) := by
        intro h; have := congrArg g.get h; rw [hg.symm _ hPa, hg.symm _ hAa] at this
        cases this
      simp only [elimWire_get, hloop, if_false]
      by_cases hea' : e = g.get (P w)
      · subst hea'
        simp only [if_true, if_neg (Ne.symm hab)]
        exact ⟨(elimWire_active_iff w _).mpr ⟨hbA, hb_w⟩, Ne.symm hab, trivial⟩
      · by_cases heb : e = g.get (A1 w)
        · subst heb
          simp only [if_true, if_neg hea', if_neg hab]
          exact ⟨(elimWire_active_iff w _).mpr ⟨haA, ha_w⟩, hab, by simp⟩
        · simp only [if_neg hea', if_neg heb]
          have hyw : (g.get e).node ≠ w := by
            intro hyn
            rcases hports _ hya hyn with h | h
            · apply hea'; rw [← h, hg.symm e hea]
            · apply heb; rw [← h, hg.symm e hea]
          have hy1 : g.get e ≠ g.get (P w) := by
            intro h; have := congrArg g.get h; rw [hg.symm e hea, hg.symm _ hPa] at this
            exact hen (this ▸ rfl)
          have hy2 : g.get e ≠ g.get (A1 w) := by
            intro h; have := congrArg g.get h; rw [hg.symm e hea, hg.symm _ hAa] at this
            exact hen (this ▸ rfl)
          simp only [if_neg hy1, if_neg hy2]
          exact ⟨(elimWire_active_iff w _).mpr ⟨hya, hyw⟩, hg.no_self_loop e hea, hg.symm e hea⟩
  have hw0 : w ≠ 0 := by intro h; subst h; rw [hg.root_kind] at hw; cases hw
  refine ⟨hg.root_pos, ?_, ?_, ?_, fun e he => (hall e he).1, fun e he => (hall e he).2.1,
    fun e he => (hall e he).2.2⟩
  · rw [elimWire_kind, if_neg (Ne.symm hw0)]; exact hg.root_kind
  · intro i hi
    rw [elimWire_kind] at hi
    split at hi
    · cases hi
    · exact hg.root_unique i hi
  · intro i hi
    rw [elimWire_kind]
    split
    · rfl
    · exact hg.dead_above i hi

end Net
end SL2
end LambdaEval
