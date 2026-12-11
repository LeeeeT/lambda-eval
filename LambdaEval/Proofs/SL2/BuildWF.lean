import LambdaEval.Proofs.SL2.StepWF
import LambdaEval.Defs.Fragments

/-!
# Well-Formedness of the Initial Net

`termToNet` builds the net by `push` and `wire`. The intermediate nets are well-formed except at
a finite set `O` of *open* ports (`PreWF g O`); a closed term closes every open port.
-/

set_option linter.deprecated false

namespace LambdaEval
namespace SL2
namespace Net

local macro "nomega" : tactic => `(tactic| ((try simp only [LambdaEval.SL2.NodeId] at *); omega))

variable {g : Net}

/-- Well-formed except that the ports in `O` are not linked yet. -/
structure PreWF (g : Net) (O : List Endpoint) : Prop where
  root_pos : 0 < g.size
  root_kind : g.kind 0 = .root
  root_unique : ∀ i, g.kind i = .root → i = 0
  dead_above : ∀ i, g.size ≤ i → g.kind i = .dead
  open_nodup : O.Nodup
  open_active : ∀ o ∈ O, g.Active o
  target_active : ∀ e, g.Active e → e ∉ O → g.Active (g.get e) ∧ g.get e ∉ O
  no_self_loop : ∀ e, g.Active e → e ∉ O → g.get e ≠ e
  symm : ∀ e, g.Active e → e ∉ O → g.get (g.get e) = e

theorem PreWF.wf (h : g.PreWF []) : g.WellFormed :=
  ⟨h.root_pos, h.root_kind, h.root_unique, h.dead_above,
    fun e he => (h.target_active e he List.not_mem_nil).1,
    fun e he => h.no_self_loop e he List.not_mem_nil, fun e he => h.symm e he List.not_mem_nil⟩

theorem PreWF.perm {O O' : List Endpoint} (h : g.PreWF O) (hp : O.Perm O') : g.PreWF O' := by
  have hm : ∀ x, x ∈ O ↔ x ∈ O' := fun x => hp.mem_iff
  exact ⟨h.root_pos, h.root_kind, h.root_unique, h.dead_above, hp.nodup_iff.mp h.open_nodup,
    fun o ho => h.open_active o ((hm o).mpr ho),
    fun e he hn => by
      obtain ⟨h1, h2⟩ := h.target_active e he (fun c => hn ((hm e).mp c))
      exact ⟨h1, fun c => h2 ((hm _).mpr c)⟩,
    fun e he hn => h.no_self_loop e he (fun c => hn ((hm e).mp c)),
    fun e he hn => h.symm e he (fun c => hn ((hm e).mp c))⟩

/-- The ports a node of kind `k` has, in order. -/
def portsOf (i : NodeId) (k : Kind) : List Endpoint :=
  [P i, A1 i, A2 i].filter fun e => k.hasPort e.port

theorem mem_portsOf {i : NodeId} {k : Kind} {e : Endpoint} :
    e ∈ portsOf i k ↔ e.node = i ∧ k.hasPort e.port = true := by
  obtain ⟨n, p⟩ := e
  unfold portsOf
  cases p <;> simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, P, A1, A2,
    Endpoint.mk.injEq] <;> constructor <;> intro h <;>
    (try rcases h with ⟨⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩, h3⟩) <;> (try rcases h with ⟨h1, h2⟩) <;>
    simp_all

theorem portsOf_nodup (i : NodeId) (k : Kind) : (portsOf i k).Nodup :=
  List.Nodup.filter _ (by simp [P, A1, A2])

theorem push_kind (k : Kind) (i : NodeId) :
    (g.push k).kind i = if i = g.size then k else g.kind i := by
  simp [push, Function.update_apply]

theorem push_size (k : Kind) : (g.push k).size = g.size + 1 := rfl

theorem push_get (k : Kind) (e : Endpoint) : (g.push k).get e = g.get e := rfl

theorem push_active_iff {k : Kind} {e : Endpoint} (hg : ∀ i, g.size ≤ i → g.kind i = .dead) :
    (g.push k).Active e ↔ g.Active e ∨ e ∈ portsOf g.size k := by
  unfold Active
  rw [push_size, push_kind, mem_portsOf]
  by_cases h : e.node = g.size
  · simp only [h, if_true]
    constructor
    · rintro ⟨-, hp⟩; exact Or.inr ⟨trivial, hp⟩
    · rintro (⟨hl, -⟩ | ⟨-, hp⟩)
      · exact absurd hl (Nat.lt_irrefl _)
      · exact ⟨Nat.lt_succ_self _, hp⟩
  · simp only [h, if_false, false_and, or_false]
    constructor
    · rintro ⟨hl, hp⟩
      refine ⟨by nomega, hp⟩
    · rintro ⟨hl, hp⟩; exact ⟨by nomega, hp⟩

theorem PreWF.push (h : g.PreWF O) {k : Kind} (hk : k ≠ .dead ∧ k ≠ .root) :
    (g.push k).PreWF (O ++ portsOf g.size k) := by
  have hfresh : ∀ o ∈ O, o.node ≠ g.size := fun o ho he => by
    have := (h.open_active o ho).1; rw [he] at this; exact Nat.lt_irrefl _ this
  have hnew : ∀ e, g.Active e → e.node ≠ g.size := fun e he hn => by
    have := he.1; rw [hn] at this; exact Nat.lt_irrefl _ this
  refine ⟨by rw [push_size]; nomega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [push_kind, if_neg (by have := h.root_pos; nomega)]; exact h.root_kind
  · intro i hi; rw [push_kind] at hi; split at hi
    · exact absurd hi hk.2
    · exact h.root_unique i hi
  · intro i hi; rw [push_size] at hi; rw [push_kind, if_neg (by nomega)]
    exact h.dead_above i (by nomega)
  · refine List.nodup_append.mpr ⟨h.open_nodup, portsOf_nodup _ _, ?_⟩
    intro a ha b hb hab; subst hab
    exact hfresh a ha (mem_portsOf.mp hb).1
  · intro o ho
    rw [push_active_iff h.dead_above]
    rcases List.mem_append.mp ho with ho | ho
    · exact Or.inl (h.open_active o ho)
    · exact Or.inr ho
  · intro e he hn
    rw [push_active_iff h.dead_above] at he
    simp only [List.mem_append, not_or] at hn
    rcases he with he | he
    · obtain ⟨h1, h2⟩ := h.target_active e he hn.1
      rw [push_get, push_active_iff h.dead_above]
      refine ⟨Or.inl h1, ?_⟩
      simp only [List.mem_append, not_or]
      exact ⟨h2, fun c => hnew _ h1 (mem_portsOf.mp c).1⟩
    · exact absurd he hn.2
  · intro e he hn
    rw [push_active_iff h.dead_above] at he
    simp only [List.mem_append, not_or] at hn
    rcases he with he | he
    · exact h.no_self_loop e he hn.1
    · exact absurd he hn.2
  · intro e he hn
    rw [push_active_iff h.dead_above] at he
    simp only [List.mem_append, not_or] at hn
    rcases he with he | he
    · simp only [push_get]; exact h.symm e he hn.1
    · exact absurd he hn.2

theorem wire_get (a b e : Endpoint) :
    (g.wire a b).get e = if e = b then a else if e = a then b else g.get e := by
  simp only [wire, setPort, get, Function.update_apply]

theorem PreWF.wire (h : g.PreWF O) {a b : Endpoint} (ha : a ∈ O) (hb : b ∈ O) (hab : a ≠ b) :
    (g.wire a b).PreWF ((O.erase a).erase b) := by
  have hnd := h.open_nodup
  have hmem : ∀ x, x ∈ (O.erase a).erase b ↔ x ∈ O ∧ x ≠ a ∧ x ≠ b := by
    intro x
    rw [List.Nodup.mem_erase_iff (hnd.erase a), List.Nodup.mem_erase_iff hnd]
    tauto
  have hact : ∀ e, (g.wire a b).Active e ↔ g.Active e := fun e => Iff.rfl
  refine ⟨h.root_pos, h.root_kind, h.root_unique, h.dead_above, (hnd.erase a).erase b,
    fun o ho => h.open_active o ((hmem o).mp ho).1, ?_, ?_, ?_⟩
  all_goals intro e he hn
  all_goals rw [hmem] at hn
  all_goals simp only [not_and_or, not_not, ne_eq] at hn
  · by_cases h1 : e = b
    · subst h1; rw [wire_get, if_pos rfl]; refine ⟨h.open_active _ ha, ?_⟩; rw [hmem]; simp
    · by_cases h2 : e = a
      · subst h2; rw [wire_get, if_neg h1, if_pos rfl]; refine ⟨h.open_active _ hb, ?_⟩
        rw [hmem]; simp
      · have hn' : e ∉ O := by rcases hn with hn | hn | hn <;> simp_all
        rw [wire_get, if_neg h1, if_neg h2]
        obtain ⟨h3, h4⟩ := h.target_active e he hn'
        refine ⟨h3, ?_⟩; rw [hmem]; exact fun c => h4 c.1
  · by_cases h1 : e = b
    · subst h1; rw [wire_get, if_pos rfl]; exact hab
    · by_cases h2 : e = a
      · subst h2; rw [wire_get, if_neg h1, if_pos rfl]; exact Ne.symm hab
      · have hn' : e ∉ O := by rcases hn with hn | hn | hn <;> simp_all
        rw [wire_get, if_neg h1, if_neg h2]; exact h.no_self_loop e he hn'
  · by_cases h1 : e = b
    · subst h1; rw [wire_get a e e, if_pos rfl, wire_get, if_neg hab, if_pos rfl]
    · by_cases h2 : e = a
      · subst h2; rw [wire_get e b e, if_neg h1, if_pos rfl, wire_get, if_pos rfl]
      · have hn' : e ∉ O := by rcases hn with hn | hn | hn <;> simp_all
        have hne1 : g.get e ≠ b := fun c => (h.target_active e he hn').2 (c ▸ hb)
        have hne2 : g.get e ≠ a := fun c => (h.target_active e he hn').2 (c ▸ ha)
        rw [wire_get a b e, if_neg h1, if_neg h2, wire_get, if_neg hne1, if_neg hne2]
        exact h.symm e he hn'

theorem PreWF.wire_of_perm (h : g.PreWF O) {a b : Endpoint} {O' : List Endpoint}
    (hp : O.Perm (a :: b :: O')) : (g.wire a b).PreWF O' := by
  have h' := h.perm hp
  have hnd := h'.open_nodup
  have hab : a ≠ b := by intro c; subst c; simp at hnd
  have := h'.wire (a := a) (b := b) (by simp) (by simp) hab
  simpa [List.erase_cons_head] using this

theorem PreWF.push_perm (h : g.PreWF O) {k : Kind} (hk : k ≠ .dead ∧ k ≠ .root) :
    (g.push k).PreWF (portsOf g.size k ++ O) :=
  (h.push hk).perm List.perm_append_comm

theorem portsOf_lam (n : NodeId) : portsOf n .lam = [P n, A1 n, A2 n] := rfl
theorem portsOf_app (n : NodeId) : portsOf n .app = [P n, A1 n, A2 n] := rfl
theorem portsOf_fan (n : NodeId) (b : Bool) : portsOf n (.fan b) = [P n, A1 n, A2 n] := rfl
theorem portsOf_era (n : NodeId) : portsOf n .era = [P n] := rfl

theorem wireTree_wf : ∀ (ps : List Endpoint) {g : Net} {src : Endpoint} {R : List Endpoint},
    g.PreWF (src :: ps ++ R) → (wireTree g src ps).PreWF R
  | [], g, src, R, h => by
    have h1 := h.push_perm (k := .era) (by simp)
    rw [portsOf_era] at h1
    exact h1.wire_of_perm (List.Perm.swap _ _ _)
  | [p], g, src, R, h => by
    exact h.wire_of_perm (List.Perm.refl _)
  | p :: q :: ps, g, src, R, h => by
    unfold wireTree
    have h1 := h.push_perm (k := .fan false) (by simp)
    rw [portsOf_fan] at h1
    have h2 := h1.wire_of_perm (a := src) (b := P g.size)
      (O' := A1 g.size :: A2 g.size :: p :: q :: ps ++ R) (by
        simp only [List.cons_append]
        exact List.perm_iff_count.mpr fun x => by
          simp only [List.count_cons, List.count_append, List.count_nil, beq_iff_eq]; omega)
    have h3 := h2.wire_of_perm (a := A1 g.size) (b := p)
      (O' := A2 g.size :: q :: ps ++ R) (by
        simp only [List.cons_append]
        exact List.perm_iff_count.mpr fun x => by
          simp only [List.count_cons, List.count_append, List.count_nil, beq_iff_eq]; omega)
    exact wireTree_wf (q :: ps) h3

theorem flatten_addOcc (p : Endpoint) : ∀ (i : Nat) (occs : List (List Endpoint)), i < occs.length →
    (addOcc p i occs).flatten.Perm (p :: occs.flatten)
  | _, [], h => by simp at h
  | 0, xs :: rest, _ => by simp [addOcc]
  | i + 1, xs :: rest, h => by
    simp only [addOcc, List.flatten_cons]
    have := flatten_addOcc p i rest (by simpa using h)
    exact (List.Perm.append_left xs this).trans List.perm_middle

theorem length_addOcc (p : Endpoint) : ∀ (i : Nat) (occs : List (List Endpoint)),
    (addOcc p i occs).length = occs.length
  | i, [] => by cases i <;> rfl
  | 0, xs :: rest => rfl
  | i + 1, xs :: rest => by simp [addOcc, length_addOcc p i rest]

theorem build_wf : ∀ (t : Term) {g : Net} {out : Endpoint} {occs : List (List Endpoint)}
    {R : List Endpoint}, t.ClosedAt occs.length → g.PreWF (out :: occs.flatten ++ R) →
    (build g out occs t).1.PreWF ((build g out occs t).2.flatten ++ R) ∧
      (build g out occs t).2.length = occs.length
  | .var i, g, out, occs, R, hc, h => by
    simp only [build]
    refine ⟨h.perm ?_, length_addOcc _ _ _⟩
    exact (List.Perm.append_right R (flatten_addOcc out i occs hc)).symm
  | .lam b, g, out, occs, R, hc, h => by
    simp only [build]
    have h1 := h.push_perm (k := .lam) (by simp)
    rw [portsOf_lam] at h1
    have h2 := h1.wire_of_perm (a := out) (b := P g.size)
      (O' := A2 g.size :: ([] :: occs).flatten ++ (A1 g.size :: R)) (by
        simp only [List.cons_append, List.flatten_cons, List.nil_append]
        exact List.perm_iff_count.mpr fun x => by
          simp only [List.count_cons, List.count_append, List.count_nil, beq_iff_eq]; omega)
    obtain ⟨hb, hl⟩ := build_wf b (occs := [] :: occs) hc h2
    generalize build ((g.push .lam).wire out (P g.size)) (A2 g.size) ([] :: occs) b = r at hb hl
    obtain ⟨g2, occs2⟩ := r
    simp only [List.length_cons] at hl hb ⊢
    cases occs2 with
    | nil => simp at hl
    | cons hd tl =>
      simp only [List.headD_cons, List.tail_cons, List.length_cons] at hl ⊢
      refine ⟨wireTree_wf _ (hb.perm ?_), by omega⟩
      simp only [List.flatten_cons, List.cons_append]
      exact List.perm_iff_count.mpr fun x => by
        simp only [List.count_cons, List.count_append, List.count_nil, beq_iff_eq, List.count_reverse]; omega
  | .app f a, g, out, occs, R, hc, h => by
    simp only [build]
    have h1 := h.push_perm (k := .app) (by simp)
    rw [portsOf_app] at h1
    have h2 := h1.wire_of_perm (a := out) (b := A1 g.size)
      (O' := P g.size :: occs.flatten ++ (A2 g.size :: R)) (by
        simp only [List.cons_append]
        exact List.perm_iff_count.mpr fun x => by
          simp only [List.count_cons, List.count_append, List.count_nil, beq_iff_eq]; omega)
    obtain ⟨hf, hfl⟩ := build_wf f hc.1 h2
    generalize build ((g.push .app).wire out (A1 g.size)) (P g.size) occs f = r at hf hfl
    obtain ⟨g2, occs2⟩ := r
    simp only at hf hfl ⊢
    have h3 : g2.PreWF (A2 g.size :: occs2.flatten ++ R) := hf.perm (by
      exact List.perm_iff_count.mpr fun x => by
        simp only [List.count_cons, List.count_append, List.count_nil, beq_iff_eq]; omega)
    obtain ⟨ha, hal⟩ := build_wf a (by rw [hfl]; exact hc.2) h3
    exact ⟨ha, hal.trans hfl⟩

theorem empty_preWF : empty.PreWF [P 0] := by
  refine ⟨by decide, by simp [empty], ?_, ?_, by simp, ?_, ?_, ?_, ?_⟩
  · intro i hi; simp only [empty] at hi; split at hi
    · assumption
    · cases hi
  · intro i hi; simp only [empty] at hi ⊢; rw [if_neg (by nomega)]
  · intro o ho; simp at ho; subst ho; exact ⟨by decide, by simp [empty, P, Kind.hasPort]⟩
  all_goals intro e he hn
  all_goals obtain ⟨n, p⟩ := e
  all_goals obtain ⟨hl, hp⟩ := he
  all_goals simp only [empty] at hl hp
  all_goals have : n = 0 := by nomega
  all_goals subst this
  all_goals cases p <;> simp_all [Kind.hasPort, P]

theorem termToNet_wf {t : Term} (hc : t.ClosedAt 0) : (termToNet t).WellFormed := by
  have h := build_wf t (g := empty) (out := P 0) (occs := []) (R := []) hc
    (by simpa using empty_preWF)
  unfold termToNet
  obtain ⟨h1, h2⟩ := h
  generalize build empty (P 0) [] t = r at h1 h2
  obtain ⟨g', occs'⟩ := r
  simp only [List.length_nil, List.length_eq_zero_iff] at h2
  subst h2
  exact PreWF.wf (by simpa using h1)

end Net
end SL2
end LambdaEval
