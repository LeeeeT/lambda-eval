import LambdaEval.Proofs.EAL1.Net

/-!
# Structural Well-Formedness & Size Bounds for `EAL₁` Interaction Nets

Proves:
- Low-level lemmas for `Net.get`, `Net.setPort`, `Net.wire`, `Net.alloc`, `Net.kill`.
- `WellFormed` preservation for all 6 rewrite rules (`stepPair_wellFormed`).
- Size bound per step (`stepPair_size_le : g'.size ≤ g.size + 4`).
- `termToNet_wellFormed` and `termToNet_size_le` for all closed terms `t`.
-/

namespace LambdaEval
namespace EAL1
namespace Net

/-! ### Low-Level `Node` & `Net` Accessor Lemmas -/

@[simp] theorem getPort_setPort_same (nd : Node) (p : Port) (e : Endpoint) :
    (nd.setPort p e).getPort p = e := by
  cases p <;> rfl

theorem getPort_setPort_ne (nd : Node) {p q : Port} (h : p ≠ q) (e : Endpoint) :
    (nd.setPort p e).getPort q = nd.getPort q := by
  cases p <;> cases q <;> first | rfl | exact absurd rfl h

@[simp] theorem kind_setPort (nd : Node) (p : Port) (e : Endpoint) :
    (nd.setPort p e).kind = nd.kind := by
  cases p <;> rfl

theorem getNode_eq_getElem (g : Net) {i : NodeId} (hi : i < g.nodes.length) :
    g.getNode i = g.nodes[i] := by
  unfold getNode
  rw [List.getD_eq_getElem _ _ hi]

theorem getNode_eq_dead (g : Net) {i : NodeId} (hi : g.nodes.length ≤ i) :
    g.getNode i = { kind := .dead } := by
  unfold getNode
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]
  rfl

@[simp] theorem setNode_length (g : Net) (i : NodeId) (nd : Node) :
    (g.setNode i nd).nodes.length = g.nodes.length :=
  List.length_set

theorem getNode_setNode_same (g : Net) {i : NodeId} (hi : i < g.nodes.length) (nd : Node) :
    (g.setNode i nd).getNode i = nd := by
  rw [getNode_eq_getElem _ (by simp [hi])]
  simp [setNode]

theorem getNode_setNode_ne (g : Net) {i j : NodeId} (h : i ≠ j) (nd : Node) :
    (g.setNode i nd).getNode j = g.getNode j := by
  by_cases hj : j < g.nodes.length
  · rw [getNode_eq_getElem _ (by simp [hj]), getNode_eq_getElem _ hj]
    simp [setNode, List.getElem_set_ne h]
  · have hj' : g.nodes.length ≤ j := Nat.le_of_not_lt hj
    rw [getNode_eq_dead _ (by simp; exact hj'), getNode_eq_dead _ hj']

@[simp] theorem setPort_length (g : Net) (e t : Endpoint) :
    (g.setPort e t).nodes.length = g.nodes.length :=
  setNode_length _ _ _

@[simp] theorem kindOf_setPort (g : Net) (e t : Endpoint) (i : NodeId) :
    (g.setPort e t).kindOf i = g.kindOf i := by
  unfold kindOf setPort
  by_cases hi : i = e.node
  · subst hi
    by_cases hlt : e.node < g.nodes.length
    · rw [getNode_setNode_same _ hlt, kind_setPort]
    · have hge : g.nodes.length ≤ e.node := Nat.le_of_not_lt hlt
      rw [getNode_eq_dead _ (by simp; exact hge), getNode_eq_dead _ hge]
  · rw [getNode_setNode_ne _ (Ne.symm hi)]

@[simp] theorem active_setPort (g : Net) (e t x : Endpoint) :
    (g.setPort e t).Active x ↔ g.Active x := by
  simp [Active]

theorem get_setPort_same (g : Net) {e : Endpoint} (he : e.node < g.nodes.length) (t : Endpoint) :
    (g.setPort e t).get e = t := by
  unfold get setPort
  rw [getNode_setNode_same _ he, getPort_setPort_same]

theorem get_setPort_ne (g : Net) {e x : Endpoint} (hne : e ≠ x) (t : Endpoint) :
    (g.setPort e t).get x = g.get x := by
  unfold get setPort
  by_cases hn : e.node = x.node
  · by_cases hlt : x.node < g.nodes.length
    · have he : e.node < g.nodes.length := hn ▸ hlt
      rw [← hn, getNode_setNode_same _ he]
      have hp : e.port ≠ x.port := by
        intro hp
        apply hne
        cases e; cases x; simp at hn hp; subst hn; subst hp; rfl
      rw [getPort_setPort_ne _ hp, hn]
    · have hge : g.nodes.length ≤ x.node := Nat.le_of_not_lt hlt
      rw [getNode_eq_dead _ (by simp; exact hge), getNode_eq_dead _ hge]
  · rw [getNode_setNode_ne _ hn]

@[simp] theorem wire_length (g : Net) (e₁ e₂ : Endpoint) :
    (g.wire e₁ e₂).nodes.length = g.nodes.length := by
  simp [wire]

@[simp] theorem kindOf_wire (g : Net) (e₁ e₂ : Endpoint) (i : NodeId) :
    (g.wire e₁ e₂).kindOf i = g.kindOf i := by
  simp [wire]

@[simp] theorem active_wire (g : Net) (e₁ e₂ x : Endpoint) :
    (g.wire e₁ e₂).Active x ↔ g.Active x := by
  simp [Active]

theorem get_wire_left (g : Net) {e₁ e₂ : Endpoint} (h₁ : e₁.node < g.nodes.length)
    (hne : e₁ ≠ e₂) : (g.wire e₁ e₂).get e₁ = e₂ := by
  unfold wire
  rw [get_setPort_ne _ (Ne.symm hne), get_setPort_same _ h₁]

theorem get_wire_right (g : Net) {e₁ e₂ : Endpoint} (h₂ : e₂.node < g.nodes.length) :
    (g.wire e₁ e₂).get e₂ = e₁ := by
  unfold wire
  exact get_setPort_same _ (by simp [h₂]) _

theorem get_wire_ne (g : Net) {e₁ e₂ x : Endpoint} (h₁ : e₁ ≠ x) (h₂ : e₂ ≠ x) :
    (g.wire e₁ e₂).get x = g.get x := by
  unfold wire
  rw [get_setPort_ne _ h₂, get_setPort_ne _ h₁]

@[simp] theorem alloc_snd (g : Net) (k : NodeKind) :
    (g.alloc k).2 = g.nodes.length := rfl

@[simp] theorem alloc_length (g : Net) (k : NodeKind) :
    (g.alloc k).1.nodes.length = g.nodes.length + 1 := by
  simp [alloc]

theorem getNode_alloc_old (g : Net) (k : NodeKind) {i : NodeId} (hi : i < g.nodes.length) :
    (g.alloc k).1.getNode i = g.getNode i := by
  have hi' : i < (g.alloc k).1.nodes.length := by rw [alloc_length]; exact Nat.lt_succ_of_lt hi
  rw [getNode_eq_getElem _ hi', getNode_eq_getElem _ hi]
  simp [alloc, List.getElem_append_left hi]

theorem getNode_alloc_new (g : Net) (k : NodeKind) :
    (g.alloc k).1.getNode g.nodes.length = { kind := k } := by
  have hi' : g.nodes.length < (g.alloc k).1.nodes.length := by rw [alloc_length]; exact Nat.lt_succ_self _
  rw [getNode_eq_getElem _ hi']
  simp [alloc]

theorem kindOf_alloc_old (g : Net) (k : NodeKind) {i : NodeId} (hi : i < g.nodes.length) :
    (g.alloc k).1.kindOf i = g.kindOf i := by
  simp [kindOf, getNode_alloc_old g k hi]

theorem kindOf_alloc_new (g : Net) (k : NodeKind) :
    (g.alloc k).1.kindOf g.nodes.length = k := by
  simp [kindOf, getNode_alloc_new]

theorem get_alloc_old (g : Net) (k : NodeKind) {e : Endpoint} (he : e.node < g.nodes.length) :
    (g.alloc k).1.get e = g.get e := by
  simp [get, getNode_alloc_old g k he]

@[simp] theorem kill_length (g : Net) (i : NodeId) :
    (g.kill i).nodes.length = g.nodes.length :=
  setNode_length _ _ _

theorem kindOf_kill_same (g : Net) (i : NodeId) :
    (g.kill i).kindOf i = .dead := by
  unfold kindOf kill
  by_cases hi : i < g.nodes.length
  · rw [getNode_setNode_same _ hi]
  · have hge : g.nodes.length ≤ i := Nat.le_of_not_lt hi
    rw [getNode_eq_dead _ (by simp; exact hge)]

theorem kindOf_kill_ne (g : Net) {i j : NodeId} (h : i ≠ j) :
    (g.kill i).kindOf j = g.kindOf j := by
  unfold kindOf kill
  rw [getNode_setNode_ne _ h]

theorem get_kill_ne (g : Net) {i : NodeId} {e : Endpoint} (h : i ≠ e.node) :
    (g.kill i).get e = g.get e := by
  unfold get kill
  rw [getNode_setNode_ne _ h]

theorem active_kill (g : Net) (i : NodeId) (e : Endpoint) :
    (g.kill i).Active e ↔ e.node ≠ i ∧ g.Active e := by
  unfold Active
  rw [kill_length]
  by_cases h : e.node = i
  · subst h
    simp [kindOf_kill_same, NodeKind.hasPort]
  · rw [kindOf_kill_ne _ (Ne.symm h)]
    simp [h]

/-! ### Step Size Bounds -/

@[simp] theorem connectAnnihilate_length (g acc : Net) (p1 p2 q1 q2 x : Endpoint) :
    (connectAnnihilate g acc p1 p2 q1 q2 x).nodes.length = acc.nodes.length := by
  unfold connectAnnihilate
  dsimp only
  split
  · rfl
  · split <;> simp

@[simp] theorem annihilate2_length (g : Net) (u v : NodeId) (p1 p2 q1 q2 : Endpoint) :
    (annihilate2 g u v p1 p2 q1 q2).nodes.length = g.nodes.length := by
  simp [annihilate2]

@[simp] theorem connectSplice4_length (g acc : Net)
    (old0 old1 old2 old3 new0 new1 new2 new3 o n : Endpoint) :
    (connectSplice4 g acc old0 old1 old2 old3 new0 new1 new2 new3 o n).nodes.length =
      acc.nodes.length := by
  unfold connectSplice4
  dsimp only
  split <;> simp

@[simp] theorem splice4_length (g gNew : Net) (old0 old1 old2 old3 new0 new1 new2 new3 : Endpoint) :
    (splice4 g gNew old0 old1 old2 old3 new0 new1 new2 new3).nodes.length = gNew.nodes.length := by
  simp [splice4]

@[simp] theorem connectSplice2_length (g acc : Net) (old0 old1 new0 new1 o n : Endpoint) :
    (connectSplice2 g acc old0 old1 new0 new1 o n).nodes.length = acc.nodes.length := by
  unfold connectSplice2
  dsimp only
  split <;> simp

@[simp] theorem splice2_length (g gNew : Net) (old0 old1 new0 new1 : Endpoint) :
    (splice2 g gNew old0 old1 new0 new1).nodes.length = gNew.nodes.length := by
  simp [splice2]

theorem stepPair_size_le {g g' : Net} {u v : NodeId} (h : g.stepPair u v = some g') :
    g'.size ≤ g.size + 4 := by
  unfold size
  unfold stepPair at h
  cases hku : g.kindOf u <;> cases hkv : g.kindOf v <;>
    simp only [hku, hkv, Option.some.injEq, reduceCtorEq] at h
  all_goals
    subst h
    simp only [stepAppLam, stepFanFan, stepFanLam, stepFanApp, stepEraNode, stepEraEra,
      annihilate2_length, splice4_length, splice2_length, wire_length, alloc_length, kill_length]
    omega

/-! ### `termToNet` Size Bound -/

theorem wireFanTree_size_le (g : Net) (src : Endpoint) (ps : List Endpoint) :
    (wireFanTree g src ps).size ≤ g.size + max 1 ps.length := by
  induction ps generalizing g src with
  | nil =>
    simp [wireFanTree, size]
  | cons p ps ih =>
    cases ps with
    | nil =>
      simp [wireFanTree, size]
    | cons p2 ps' =>
      simp only [wireFanTree]
      have h := ih ((g.alloc .fan).1.wire src ⟨(g.alloc .fan).2, .prin⟩ |>.wire
        ⟨(g.alloc .fan).2, .aux1⟩ p) ⟨(g.alloc .fan).2, .aux2⟩
      simp only [size, wire_length, alloc_length, List.length_cons] at h ⊢
      omega

theorem addOcc_total_len (n : Nat) (p : Endpoint) (occs : List (List Endpoint)) :
    (addOcc n p occs).foldl (fun acc xs => acc + xs.length) 0 ≤
      occs.foldl (fun acc xs => acc + xs.length) 0 + 1 := by
  have aux : ∀ (m : Nat) (init : Nat) (ls : List (List Endpoint)),
      (addOcc m p ls).foldl (fun acc xs => acc + xs.length) init ≤
        ls.foldl (fun acc xs => acc + xs.length) init + 1 := by
    intro m init ls
    induction ls generalizing m init with
    | nil => simp [addOcc]
    | cons xs rest ih =>
      cases m with
      | zero =>
        simp only [addOcc, List.foldl_cons, List.length_cons]
        have hmono : ∀ (l : List (List Endpoint)) (a b : Nat), a ≤ b →
            l.foldl (fun acc xs => acc + xs.length) a ≤
              l.foldl (fun acc xs => acc + xs.length) b := by
          intro l
          induction l with
          | nil => intro a b h; exact h
          | cons y ys ihy =>
            intro a b h
            exact ihy (a + y.length) (b + y.length) (by omega)
        have hshift : ∀ (l : List (List Endpoint)) (a : Nat),
            l.foldl (fun acc xs => acc + xs.length) (a + 1) =
              l.foldl (fun acc xs => acc + xs.length) a + 1 := by
          intro l
          induction l with
          | nil => intro a; rfl
          | cons y ys ihy =>
            intro a
            simp only [List.foldl_cons]
            have : a + 1 + y.length = (a + y.length) + 1 := by omega
            rw [this, ihy]
        have : init + (xs.length + 1) = (init + xs.length) + 1 := by omega
        rw [this, hshift]
      | succ k =>
        simp only [addOcc, List.foldl_cons]
        exact ih k (init + xs.length)
  exact aux n 0 occs

theorem buildTerm_occs_length (g : Net) (parent : Endpoint) (t : Term)
    (occs : List (List Endpoint)) :
    (buildTerm g parent t occs).2.length = occs.length := by
  induction t generalizing g parent occs with
  | var n =>
    simp only [buildTerm]
    induction occs generalizing n with
    | nil => simp [addOcc]
    | cons xs rest ih =>
      cases n with
      | zero => rfl
      | succ k => simp [addOcc, ih k]
  | lam b ih =>
    simp only [buildTerm]
    have h := ih (((g.alloc .lam).1).wire parent ⟨(g.alloc .lam).2, .prin⟩)
      ⟨(g.alloc .lam).2, .aux2⟩ ([] :: occs)
    cases hbt : buildTerm (((g.alloc .lam).1).wire parent ⟨(g.alloc .lam).2, .prin⟩)
        ⟨(g.alloc .lam).2, .aux2⟩ b ([] :: occs) with
    | mk g3 occs1 =>
      rw [hbt] at h
      cases occs1 with
      | nil => simp at h
      | cons v rest =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h
        exact h
  | app f a ihf iha =>
    simp only [buildTerm]
    have hf := ihf (((g.alloc .app).1).wire parent ⟨(g.alloc .app).2, .aux1⟩)
      ⟨(g.alloc .app).2, .prin⟩ occs
    have ha := iha (buildTerm (((g.alloc .app).1).wire parent ⟨(g.alloc .app).2, .aux1⟩)
      ⟨(g.alloc .app).2, .prin⟩ f occs).1 ⟨(g.alloc .app).2, .aux2⟩
      (buildTerm (((g.alloc .app).1).wire parent ⟨(g.alloc .app).2, .aux1⟩)
      ⟨(g.alloc .app).2, .prin⟩ f occs).2
    omega

theorem foldl_add_shift (ls : List (List Endpoint)) (a : Nat) :
    ls.foldl (fun acc xs => acc + xs.length) a =
      a + ls.foldl (fun acc xs => acc + xs.length) 0 := by
  induction ls generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (a + x.length), ih x.length]
    omega

theorem buildTerm_size_bound (g : Net) (parent : Endpoint) (t : Term)
    (occs : List (List Endpoint)) :
    (buildTerm g parent t occs).1.size +
      (buildTerm g parent t occs).2.foldl (fun acc xs => acc + xs.length) 0 ≤
      g.size + occs.foldl (fun acc xs => acc + xs.length) 0 + 2 * t.size := by
  induction t generalizing g parent occs with
  | var n =>
    simp only [buildTerm, Term.size]
    have h := addOcc_total_len n parent occs
    omega
  | lam b ih =>
    simp only [buildTerm, Term.size]
    set g2 := ((g.alloc .lam).1).wire parent ⟨(g.alloc .lam).2, .prin⟩
    have hg2 : g2.size = g.size + 1 := by simp [g2, size]
    have hih := ih g2 ⟨(g.alloc .lam).2, .aux2⟩ ([] :: occs)
    have hlen := buildTerm_occs_length g2 ⟨(g.alloc .lam).2, .aux2⟩ b ([] :: occs)
    cases hbt : buildTerm g2 ⟨(g.alloc .lam).2, .aux2⟩ b ([] :: occs) with
    | mk g3 occs1 =>
      rw [hbt] at hih hlen
      cases occs1 with
      | nil => simp at hlen
      | cons v rest =>
        simp only [List.foldl_cons, List.length_nil, Nat.add_zero, Nat.zero_add] at hih
        rw [foldl_add_shift rest v.length] at hih
        have hw := wireFanTree_size_le g3 ⟨(g.alloc .lam).2, .aux1⟩ v
        dsimp only
        omega
  | app f a ihf iha =>
    simp only [buildTerm, Term.size]
    set g2 := ((g.alloc .app).1).wire parent ⟨(g.alloc .app).2, .aux1⟩
    have hg2 : g2.size = g.size + 1 := by simp [g2, size]
    have hf := ihf g2 ⟨(g.alloc .app).2, .prin⟩ occs
    cases hbf : buildTerm g2 ⟨(g.alloc .app).2, .prin⟩ f occs with
    | mk g3 occs1 =>
      rw [hbf] at hf
      have ha := iha g3 ⟨(g.alloc .app).2, .aux2⟩ occs1
      dsimp only at hf ⊢
      omega

theorem termToNet_size_le (t : Term) : (termToNet t).size ≤ 2 * t.size + 1 := by
  unfold termToNet
  have h := buildTerm_size_bound { nodes := [{ kind := .root }] } ⟨0, .prin⟩ t []
  simp only [size, List.length_singleton, List.foldl_nil] at h ⊢
  omega

/-! ### Partial Well-Formedness & `termToNet_wellFormed` -/

/-- Partial well-formedness: `WellFormed` on all active endpoints outside `U`,
while every endpoint in `U` is active (reserved to be wired later). -/
structure PartialWF (g : Net) (U : Endpoint → Prop) : Prop where
  root_pos : 0 < g.nodes.length
  root_kind : g.kindOf 0 = .root
  root_unique : ∀ i, i < g.nodes.length → g.kindOf i = .root → i = 0
  unwired_active : ∀ e, U e → g.Active e
  wired_target_active : ∀ e, g.Active e → ¬ U e → g.Active (g.get e) ∧ ¬ U (g.get e)
  wired_no_self : ∀ e, g.Active e → ¬ U e → g.get e ≠ e
  wired_symm : ∀ e, g.Active e → ¬ U e → g.get (g.get e) = e

theorem PartialWF.toWellFormed {g : Net} (h : g.PartialWF (fun _ => False)) : g.WellFormed where
  root_pos := h.root_pos
  root_kind := h.root_kind
  root_unique := h.root_unique
  target_active e he := (h.wired_target_active e he id).1
  no_self_loop e he := h.wired_no_self e he id
  symm e he := h.wired_symm e he id

theorem PartialWF.congr {g : Net} {U₁ U₂ : Endpoint → Prop}
    (h : g.PartialWF U₁) (heq : ∀ e, U₁ e ↔ U₂ e) : g.PartialWF U₂ where
  root_pos := h.root_pos
  root_kind := h.root_kind
  root_unique := h.root_unique
  unwired_active e he := h.unwired_active e ((heq e).mpr he)
  wired_target_active e he hnu := by
    have h1 := h.wired_target_active e he (fun hu => hnu ((heq e).mp hu))
    exact ⟨h1.1, fun hu => h1.2 ((heq _).mpr hu)⟩
  wired_no_self e he hnu := h.wired_no_self e he (fun hu => hnu ((heq e).mp hu))
  wired_symm e he hnu := h.wired_symm e he (fun hu => hnu ((heq e).mp hu))

theorem partialWF_init :
    PartialWF { nodes := [{ kind := .root }] } (fun e => e = ⟨0, .prin⟩) where
  root_pos := by simp
  root_kind := rfl
  root_unique i hi _ := by simp at hi; omega
  unwired_active e he := by
    subst he
    exact ⟨by simp, rfl⟩
  wired_target_active e he hnu := by
    rcases he with ⟨hlt, hp⟩
    simp at hlt
    have he0 : e.node = 0 := by omega
    cases e with
    | mk n p =>
      simp only at he0
      subst he0
      cases p with
      | prin => exact absurd rfl hnu
      | aux1 => simp [kindOf, getNode, NodeKind.hasPort] at hp
      | aux2 => simp [kindOf, getNode, NodeKind.hasPort] at hp
  wired_no_self e he hnu := by
    rcases he with ⟨hlt, hp⟩
    simp at hlt
    cases e with
    | mk n p =>
      have : n = 0 := by omega
      subst this
      cases p with
      | prin => exact absurd rfl hnu
      | aux1 => simp [kindOf, getNode, NodeKind.hasPort] at hp
      | aux2 => simp [kindOf, getNode, NodeKind.hasPort] at hp
  wired_symm e he hnu := by
    rcases he with ⟨hlt, hp⟩
    simp at hlt
    cases e with
    | mk n p =>
      have : n = 0 := by omega
      subst this
      cases p with
      | prin => exact absurd rfl hnu
      | aux1 => simp [kindOf, getNode, NodeKind.hasPort] at hp
      | aux2 => simp [kindOf, getNode, NodeKind.hasPort] at hp

theorem PartialWF.alloc {g : Net} {U : Endpoint → Prop} (h : g.PartialWF U)
    {k : NodeKind} (hk : k ≠ .root) :
    (g.alloc k).1.PartialWF (fun e => U e ∨ (e.node = g.nodes.length ∧ k.hasPort e.port = true)) where
  root_pos := by rw [alloc_length]; omega
  root_kind := by rw [kindOf_alloc_old g k h.root_pos, h.root_kind]
  root_unique i hi hki := by
    rw [alloc_length] at hi
    by_cases hlt : i < g.nodes.length
    · rw [kindOf_alloc_old g k hlt] at hki
      exact h.root_unique i hlt hki
    · have heq : i = g.nodes.length := by omega
      subst heq
      rw [kindOf_alloc_new] at hki
      exact absurd hki hk
  unwired_active e he := by
    rcases he with hu | ⟨hn, hp⟩
    · have ha := h.unwired_active e hu
      exact ⟨by rw [alloc_length]; exact Nat.lt_succ_of_lt ha.1,
             by rw [kindOf_alloc_old g k ha.1]; exact ha.2⟩
    · exact ⟨by rw [alloc_length, hn]; exact Nat.lt_succ_self _,
             by rw [hn, kindOf_alloc_new]; exact hp⟩
  wired_target_active e he hnu := by
    rcases he with ⟨hlt, hp⟩
    rw [alloc_length] at hlt
    have hlt' : e.node < g.nodes.length := by
      by_cases hlt' : e.node < g.nodes.length
      · exact hlt'
      · have heq : e.node = g.nodes.length :=
          Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) (Nat.le_of_not_lt hlt')
        rw [heq, kindOf_alloc_new] at hp
        exact absurd (Or.inr ⟨heq, hp⟩) hnu
    rw [kindOf_alloc_old g k hlt'] at hp
    have hnu1 : ¬ U e := fun hu => hnu (Or.inl hu)
    have ht := h.wired_target_active e ⟨hlt', hp⟩ hnu1
    rw [get_alloc_old g k hlt']
    refine ⟨⟨by rw [alloc_length]; exact Nat.lt_succ_of_lt ht.1.1,
             by rw [kindOf_alloc_old g k ht.1.1]; exact ht.1.2⟩, ?_⟩
    rintro (hu | ⟨hn, _⟩)
    · exact ht.2 hu
    · exact Nat.ne_of_lt ht.1.1 hn
  wired_no_self e he hnu := by
    rcases he with ⟨hlt, hp⟩
    rw [alloc_length] at hlt
    have hlt' : e.node < g.nodes.length := by
      by_cases hlt' : e.node < g.nodes.length
      · exact hlt'
      · have heq : e.node = g.nodes.length :=
          Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) (Nat.le_of_not_lt hlt')
        rw [heq, kindOf_alloc_new] at hp
        exact absurd (Or.inr ⟨heq, hp⟩) hnu
    rw [kindOf_alloc_old g k hlt'] at hp
    rw [get_alloc_old g k hlt']
    exact h.wired_no_self e ⟨hlt', hp⟩ (fun hu => hnu (Or.inl hu))
  wired_symm e he hnu := by
    rcases he with ⟨hlt, hp⟩
    rw [alloc_length] at hlt
    have hlt' : e.node < g.nodes.length := by
      by_cases hlt' : e.node < g.nodes.length
      · exact hlt'
      · have heq : e.node = g.nodes.length :=
          Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) (Nat.le_of_not_lt hlt')
        rw [heq, kindOf_alloc_new] at hp
        exact absurd (Or.inr ⟨heq, hp⟩) hnu
    rw [kindOf_alloc_old g k hlt'] at hp
    have ht := h.wired_target_active e ⟨hlt', hp⟩ (fun hu => hnu (Or.inl hu))
    rw [get_alloc_old g k hlt', get_alloc_old g k ht.1.1]
    exact h.wired_symm e ⟨hlt', hp⟩ (fun hu => hnu (Or.inl hu))

theorem PartialWF.wire {g : Net} {U : Endpoint → Prop} (h : g.PartialWF U)
    {e₁ e₂ : Endpoint} (hu₁ : U e₁) (hu₂ : U e₂) (hne : e₁ ≠ e₂) :
    (g.wire e₁ e₂).PartialWF (fun e => U e ∧ e ≠ e₁ ∧ e ≠ e₂) where
  root_pos := by rw [wire_length]; exact h.root_pos
  root_kind := by rw [kindOf_wire]; exact h.root_kind
  root_unique i hi hki := by
    rw [wire_length] at hi
    rw [kindOf_wire] at hki
    exact h.root_unique i hi hki
  unwired_active e he := by
    rw [active_wire]
    exact h.unwired_active e he.1
  wired_target_active e he hnu := by
    rw [active_wire] at he ⊢
    by_cases h1 : e = e₁
    · subst h1
      rw [get_wire_left g (h.unwired_active e hu₁).1 hne]
      exact ⟨h.unwired_active e₂ hu₂, fun h' => h'.2.2 rfl⟩
    · by_cases h2 : e = e₂
      · subst h2
        rw [get_wire_right g (h.unwired_active e hu₂).1]
        exact ⟨h.unwired_active e₁ hu₁, fun h' => h'.2.1 rfl⟩
      · have hnu' : ¬ U e := fun hu => hnu ⟨hu, h1, h2⟩
        rw [get_wire_ne g (Ne.symm h1) (Ne.symm h2)]
        have ht := h.wired_target_active e he hnu'
        exact ⟨ht.1, fun h' => ht.2 h'.1⟩
  wired_no_self e he hnu := by
    rw [active_wire] at he
    by_cases h1 : e = e₁
    · subst h1
      rw [get_wire_left g (h.unwired_active e hu₁).1 hne]
      exact Ne.symm hne
    · by_cases h2 : e = e₂
      · subst h2
        rw [get_wire_right g (h.unwired_active e hu₂).1]
        exact hne
      · rw [get_wire_ne g (Ne.symm h1) (Ne.symm h2)]
        exact h.wired_no_self e he (fun hu => hnu ⟨hu, h1, h2⟩)
  wired_symm e he hnu := by
    rw [active_wire] at he
    by_cases h1 : e = e₁
    · subst h1
      rw [get_wire_left g (h.unwired_active e hu₁).1 hne,
          get_wire_right g (h.unwired_active e₂ hu₂).1]
    · by_cases h2 : e = e₂
      · subst h2
        rw [get_wire_right g (h.unwired_active e hu₂).1,
            get_wire_left g (h.unwired_active e₁ hu₁).1 hne]
      · have hnu' : ¬ U e := fun hu => hnu ⟨hu, h1, h2⟩
        have ht := h.wired_target_active e he hnu'
        have hne1 : e₁ ≠ g.get e := fun heq => ht.2 (heq ▸ hu₁)
        have hne2 : e₂ ≠ g.get e := fun heq => ht.2 (heq ▸ hu₂)
        rw [get_wire_ne g (Ne.symm h1) (Ne.symm h2), get_wire_ne g hne1 hne2]
        exact h.wired_symm e he hnu'

theorem PartialWF.wireFanTree {g : Net} {U : Endpoint → Prop} (h : g.PartialWF U)
    {src : Endpoint} {ps : List Endpoint}
    (hsrc : U src) (hps : ∀ p ∈ ps, U p)
    (hsrc_not_mem : src ∉ ps) (hnd : ps.Nodup) :
    (Net.wireFanTree g src ps).PartialWF (fun e => U e ∧ e ≠ src ∧ e ∉ ps) := by
  induction ps generalizing g U src with
  | nil =>
    simp only [Net.wireFanTree]
    have ha := h.alloc (k := .era) (by decide)
    have hsrc' : U src ∨ (src.node = g.nodes.length ∧ NodeKind.era.hasPort src.port = true) :=
      Or.inl hsrc
    have he' : U ⟨g.nodes.length, .prin⟩ ∨
        (g.nodes.length = g.nodes.length ∧ NodeKind.era.hasPort .prin = true) :=
      Or.inr ⟨rfl, rfl⟩
    have hne : src ≠ ⟨g.nodes.length, .prin⟩ := fun heq =>
      Nat.ne_of_lt (h.unwired_active src hsrc).1 (congrArg Endpoint.node heq)
    have hw := ha.wire hsrc' he' hne
    refine hw.congr fun e => ?_
    constructor
    · rintro ⟨hu | ⟨hn, hp⟩, hne1, hne2⟩
      · exact ⟨hu, hne1, List.not_mem_nil⟩
      · cases e with
        | mk n p =>
          simp only at hn
          subst hn
          cases p with
          | prin => exact absurd rfl hne2
          | aux1 => simp [NodeKind.hasPort] at hp
          | aux2 => simp [NodeKind.hasPort] at hp
    · rintro ⟨hu, hne1, _⟩
      refine ⟨Or.inl hu, hne1, fun heq => ?_⟩
      exact Nat.ne_of_lt (h.unwired_active e hu).1 (congrArg Endpoint.node heq)
  | cons p rest ih =>
    cases rest with
    | nil =>
      simp only [Net.wireFanTree]
      have hpU : U p := hps p (by simp)
      have hne : src ≠ p := fun heq => hsrc_not_mem (heq ▸ by simp)
      have hw := h.wire hsrc hpU hne
      refine hw.congr fun e => ?_
      simp
    | cons p2 rest' =>
      simp only [Net.wireFanTree]
      have hpU : U p := hps p (by simp)
      have hnd_cons := List.nodup_cons.mp hnd
      have hp_not_rest : p ∉ p2 :: rest' := hnd_cons.1
      have hnd_rest : (p2 :: rest').Nodup := hnd_cons.2
      have ha := h.alloc (k := .fan) (by decide)
      set f := g.nodes.length
      have hne_src_f : src ≠ ⟨f, .prin⟩ := fun heq =>
        Nat.ne_of_lt (h.unwired_active src hsrc).1 (congrArg Endpoint.node heq)
      have hw1 := ha.wire (Or.inl hsrc) (Or.inr ⟨rfl, rfl⟩) hne_src_f
      have hne_f_p : ⟨f, .aux1⟩ ≠ p := fun heq =>
        Nat.ne_of_lt (h.unwired_active p hpU).1 (congrArg Endpoint.node heq).symm
      have hf1U : (U ⟨f, .aux1⟩ ∨ (f = f ∧ NodeKind.fan.hasPort .aux1 = true)) ∧
          (⟨f, .aux1⟩ : Endpoint) ≠ src ∧ (⟨f, .aux1⟩ : Endpoint) ≠ ⟨f, .prin⟩ :=
        ⟨Or.inr ⟨rfl, rfl⟩,
         fun heq => Nat.ne_of_lt (h.unwired_active src hsrc).1 (congrArg Endpoint.node heq).symm,
         by intro h; cases h⟩
      have hpU' : (U p ∨ (p.node = f ∧ NodeKind.fan.hasPort p.port = true)) ∧
          p ≠ src ∧ p ≠ ⟨f, .prin⟩ :=
        ⟨Or.inl hpU,
         fun heq => hsrc_not_mem (heq ▸ by simp),
         fun heq => Nat.ne_of_lt (h.unwired_active p hpU).1 (congrArg Endpoint.node heq)⟩
      have hw2 := hw1.wire hf1U hpU' hne_f_p
      have hih := ih hw2 (src := ⟨f, .aux2⟩)
        (by
          refine ⟨⟨Or.inr ⟨rfl, rfl⟩, ?_, (by intro h; cases h)⟩, ⟨(by intro h; cases h), ?_⟩⟩
          · intro heq
            exact Nat.ne_of_lt (h.unwired_active src hsrc).1 (congrArg Endpoint.node heq).symm
          · intro heq
            exact Nat.ne_of_lt (h.unwired_active p hpU).1 (congrArg Endpoint.node heq).symm)
        (fun q hq => by
          have hqU : U q := hps q (by simp [hq])
          have hqlt : q.node < f := (h.unwired_active q hqU).1
          refine ⟨⟨Or.inl hqU, ?_, ?_⟩, ?_, ?_⟩
          · intro heq; exact hsrc_not_mem (heq ▸ by simp [hq])
          · intro heq; exact Nat.ne_of_lt hqlt (congrArg Endpoint.node heq)
          · intro heq; exact Nat.ne_of_lt hqlt (congrArg Endpoint.node heq)
          · intro heq; exact hp_not_rest (heq ▸ hq))
        (fun hmem =>
          Nat.ne_of_lt (h.unwired_active ⟨f, .aux2⟩ (hps _ (by simp [hmem]))).1 rfl)
        hnd_rest
      refine hih.congr fun e => ?_
      constructor
      · rintro ⟨⟨⟨hu | ⟨hn, _⟩, hne_src, hne_fp⟩, hne_fa1, hne_p⟩, hne_fa2, hnot_rest⟩
        · exact ⟨hu, hne_src, by simp [hne_p, hnot_rest]⟩
        · cases e with
          | mk n pt =>
            simp only at hn
            subst hn
            cases pt with
            | prin => exact absurd rfl hne_fp
            | aux1 => exact absurd rfl hne_fa1
            | aux2 => exact absurd rfl hne_fa2
      · rintro ⟨hu, hne_src, hnot_mem⟩
        have hlt : e.node < f := (h.unwired_active e hu).1
        have hne_p : e ≠ p := fun heq => hnot_mem (heq ▸ by simp)
        have hnot_rest : e ∉ p2 :: rest' := fun hm => hnot_mem (by simp [hm])
        refine ⟨⟨⟨Or.inl hu, hne_src, fun heq => Nat.ne_of_lt hlt (congrArg Endpoint.node heq)⟩,
          fun heq => Nat.ne_of_lt hlt (congrArg Endpoint.node heq), hne_p⟩,
          fun heq => Nat.ne_of_lt hlt (congrArg Endpoint.node heq), hnot_rest⟩

theorem mem_flatten_addOcc {n : Nat} {p : Endpoint} {occs : List (List Endpoint)}
    (hn : n < occs.length) (e : Endpoint) :
    e ∈ (addOcc n p occs).flatten ↔ e = p ∨ e ∈ occs.flatten := by
  induction occs generalizing n with
  | nil => simp at hn
  | cons xs rest ih =>
    cases n with
    | zero =>
      simp [addOcc, List.flatten_cons]
    | succ k =>
      simp only [addOcc, List.flatten_cons, List.mem_append, List.length_cons] at hn ⊢
      rw [ih (by omega)]
      tauto

theorem nodup_flatten_addOcc {n : Nat} {p : Endpoint} {occs : List (List Endpoint)}
    (hn : n < occs.length) (hp : p ∉ occs.flatten) (hnd : occs.flatten.Nodup) :
    (addOcc n p occs).flatten.Nodup := by
  induction occs generalizing n with
  | nil => simp at hn
  | cons xs rest ih =>
    cases n with
    | zero =>
      simp only [addOcc, List.flatten_cons, List.cons_append]
      exact List.nodup_cons.mpr ⟨hp, hnd⟩
    | succ k =>
      simp only [addOcc, List.flatten_cons, List.length_cons] at hn hp hnd ⊢
      have hp1 : p ∉ xs := fun h => hp (List.mem_append_left _ h)
      have hp2 : p ∉ rest.flatten := fun h => hp (List.mem_append_right _ h)
      have hnd_app := List.nodup_append.mp hnd
      have hih := ih (Nat.lt_of_succ_lt_succ hn) hp2 hnd_app.2.1
      refine List.nodup_append.mpr ⟨hnd_app.1, hih, ?_⟩
      intro x hx y hy heq
      subst heq
      rw [mem_flatten_addOcc (Nat.lt_of_succ_lt_succ hn)] at hy
      rcases hy with rfl | hy
      · exact hp1 hx
      · exact hnd_app.2.2 x hx x hy rfl

theorem buildTerm_partialWF {g : Net} {parent : Endpoint} {t : Term}
    {occs : List (List Endpoint)} {extra : Endpoint → Prop}
    (hc : t.ClosedAt occs.length)
    (hp_not_mem : parent ∉ occs.flatten)
    (hp_not_extra : ¬ extra parent)
    (hoccs_not_extra : ∀ e ∈ occs.flatten, ¬ extra e)
    (hnd : occs.flatten.Nodup)
    (hWF : g.PartialWF (fun e => e = parent ∨ e ∈ occs.flatten ∨ extra e)) :
    let res := buildTerm g parent t occs
    res.2.length = occs.length ∧
    res.2.flatten.Nodup ∧
    (∀ e ∈ res.2.flatten, ¬ extra e) ∧
    res.1.PartialWF (fun e => e ∈ res.2.flatten ∨ extra e) := by
  induction t generalizing g parent occs extra with
  | var n =>
    simp only [Term.ClosedAt] at hc
    simp only [buildTerm]
    have hlen : (addOcc n parent occs).length = occs.length :=
      buildTerm_occs_length g parent (.var n) occs
    refine ⟨hlen, nodup_flatten_addOcc hc hp_not_mem hnd, ?_, ?_⟩
    · intro e he
      rw [mem_flatten_addOcc hc] at he
      rcases he with rfl | he
      · exact hp_not_extra
      · exact hoccs_not_extra e he
    · refine hWF.congr fun e => ?_
      rw [mem_flatten_addOcc hc]
      tauto
  | lam b ih =>
    simp only [Term.ClosedAt] at hc
    simp only [buildTerm]
    set l := g.nodes.length
    have halloc := hWF.alloc (k := .lam) (by decide)
    have hne_pl : parent ≠ ⟨l, .prin⟩ := fun heq =>
      Nat.ne_of_lt (hWF.unwired_active parent (Or.inl rfl)).1 (congrArg Endpoint.node heq)
    have hwire := halloc.wire (Or.inl (Or.inl rfl)) (Or.inr ⟨rfl, rfl⟩) hne_pl
    let extra' : Endpoint → Prop := fun e => e = ⟨l, .aux1⟩ ∨ extra e
    have hWF2 : ((g.alloc .lam).1.wire parent ⟨l, .prin⟩).PartialWF
        (fun e => e = ⟨l, .aux2⟩ ∨ e ∈ ([] :: occs).flatten ∨ extra' e) := by
      refine hwire.congr fun e => ?_
      simp only [List.flatten_cons, List.nil_append, extra']
      constructor
      · rintro ⟨(rfl | hm | he) | ⟨hn, _⟩, hne1, hne2⟩
        · exact absurd rfl hne1
        · exact Or.inr (Or.inl hm)
        · exact Or.inr (Or.inr (Or.inr he))
        · cases e with
          | mk n pt =>
            simp only at hn; subst hn
            cases pt with
            | prin => exact absurd rfl hne2
            | aux1 => exact Or.inr (Or.inr (Or.inl rfl))
            | aux2 => exact Or.inl rfl
      · rintro (rfl | hm | rfl | he)
        · exact ⟨Or.inr ⟨rfl, rfl⟩,
            fun h => Nat.ne_of_lt (hWF.unwired_active parent (Or.inl rfl)).1 (congrArg Endpoint.node h).symm,
            by intro h; cases h⟩
        · have hlt := (hWF.unwired_active e (Or.inr (Or.inl hm))).1
          exact ⟨Or.inl (Or.inr (Or.inl hm)),
            fun h => hp_not_mem (h ▸ hm),
            fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h)⟩
        · exact ⟨Or.inr ⟨rfl, rfl⟩,
            fun h => Nat.ne_of_lt (hWF.unwired_active parent (Or.inl rfl)).1 (congrArg Endpoint.node h).symm,
            by intro h; cases h⟩
        · have hlt := (hWF.unwired_active e (Or.inr (Or.inr he))).1
          exact ⟨Or.inl (Or.inr (Or.inr he)),
            fun h => hp_not_extra (h ▸ he),
            fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h)⟩
    have hl2_not_mem : ⟨l, .aux2⟩ ∉ ([] :: occs).flatten := by
      simp only [List.flatten_cons, List.nil_append]
      intro hm
      exact Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inl hm))).1 rfl
    have hl2_not_extra' : ¬ extra' ⟨l, .aux2⟩ := by
      rintro (h | he)
      · cases h
      · exact Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inr he))).1 rfl
    have hoccs_not_extra' : ∀ e ∈ ([] :: occs).flatten, ¬ extra' e := by
      simp only [List.flatten_cons, List.nil_append]
      intro e hm
      rintro (rfl | he)
      · exact Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inl hm))).1 rfl
      · exact hoccs_not_extra e hm he
    have hih := ih (extra := extra') (by simpa using hc) hl2_not_mem hl2_not_extra'
      hoccs_not_extra' (by simpa using hnd) hWF2
    simp only [alloc_snd]
    cases hbt : buildTerm ((g.alloc .lam).1.wire parent ⟨l, .prin⟩) ⟨l, .aux2⟩ b ([] :: occs) with
    | mk g3 occs1 =>
      rw [hbt] at hih
      rcases hih with ⟨hlen1, hnd1, hne1, hWF3⟩
      cases occs1 with
      | nil => simp at hlen1
      | cons varOccs occs2 =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen1
        simp only [List.flatten_cons] at hnd1 hne1 hWF3
        have hnd_app := List.nodup_append.mp hnd1
        have hl1_not_var : ⟨l, .aux1⟩ ∉ varOccs := fun hm =>
          hne1 ⟨l, .aux1⟩ (List.mem_append_left _ hm) (Or.inl rfl)
        have hft := hWF3.wireFanTree (src := ⟨l, .aux1⟩) (ps := varOccs)
          (Or.inr (Or.inl rfl))
          (fun p hp => Or.inl (List.mem_append_left _ hp))
          hl1_not_var hnd_app.1
        refine ⟨hlen1, hnd_app.2.1, ?_, ?_⟩
        · intro e he hex
          exact hne1 e (List.mem_append_right _ he) (Or.inr hex)
        · refine hft.congr fun e => ?_
          constructor
          · rintro ⟨hmem | (rfl | hex), hne_l1, hnot_v⟩
            · rcases List.mem_append.mp hmem with hv | ho
              · exact absurd hv hnot_v
              · exact Or.inl ho
            · exact absurd rfl hne_l1
            · exact Or.inr hex
          · rintro (ho | hex)
            · refine ⟨Or.inl (List.mem_append_right _ ho), ?_, ?_⟩
              · intro heq; subst heq; exact hne1 _ (List.mem_append_right _ ho) (Or.inl rfl)
              · intro hv; exact hnd_app.2.2 e hv e ho rfl
            · refine ⟨Or.inr (Or.inr hex), ?_, ?_⟩
              · intro heq; subst heq
                exact Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inr hex))).1 rfl
              · intro hv; exact hne1 e (List.mem_append_left _ hv) (Or.inr hex)
  | app f a ihf iha =>
    simp only [Term.ClosedAt] at hc
    simp only [buildTerm]
    set ap := g.nodes.length
    have halloc := hWF.alloc (k := .app) (by decide)
    have hne_pap : parent ≠ ⟨ap, .aux1⟩ := fun heq =>
      Nat.ne_of_lt (hWF.unwired_active parent (Or.inl rfl)).1 (congrArg Endpoint.node heq)
    have hwire := halloc.wire (Or.inl (Or.inl rfl)) (Or.inr ⟨rfl, rfl⟩) hne_pap
    let extra_f : Endpoint → Prop := fun e => e = ⟨ap, .aux2⟩ ∨ extra e
    have hWF2 : ((g.alloc .app).1.wire parent ⟨ap, .aux1⟩).PartialWF
        (fun e => e = ⟨ap, .prin⟩ ∨ e ∈ occs.flatten ∨ extra_f e) := by
      refine hwire.congr fun e => ?_
      simp only [extra_f]
      constructor
      · rintro ⟨(rfl | hm | he) | ⟨hn, _⟩, hne1, hne2⟩
        · exact absurd rfl hne1
        · exact Or.inr (Or.inl hm)
        · exact Or.inr (Or.inr (Or.inr he))
        · cases e with
          | mk n pt =>
            simp only at hn; subst hn
            cases pt with
            | prin => exact Or.inl rfl
            | aux1 => exact absurd rfl hne2
            | aux2 => exact Or.inr (Or.inr (Or.inl rfl))
      · rintro (rfl | hm | rfl | he)
        · exact ⟨Or.inr ⟨rfl, rfl⟩,
            fun h => Nat.ne_of_lt (hWF.unwired_active parent (Or.inl rfl)).1 (congrArg Endpoint.node h).symm,
            by intro h; cases h⟩
        · have hlt := (hWF.unwired_active e (Or.inr (Or.inl hm))).1
          exact ⟨Or.inl (Or.inr (Or.inl hm)),
            fun h => hp_not_mem (h ▸ hm),
            fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h)⟩
        · exact ⟨Or.inr ⟨rfl, rfl⟩,
            fun h => Nat.ne_of_lt (hWF.unwired_active parent (Or.inl rfl)).1 (congrArg Endpoint.node h).symm,
            by intro h; cases h⟩
        · have hlt := (hWF.unwired_active e (Or.inr (Or.inr he))).1
          exact ⟨Or.inl (Or.inr (Or.inr he)),
            fun h => hp_not_extra (h ▸ he),
            fun h => Nat.ne_of_lt hlt (congrArg Endpoint.node h)⟩
    have hap0_not_mem : ⟨ap, .prin⟩ ∉ occs.flatten := fun hm =>
      Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inl hm))).1 rfl
    have hap0_not_ef : ¬ extra_f ⟨ap, .prin⟩ := by
      rintro (h | he)
      · cases h
      · exact Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inr he))).1 rfl
    have hoccs_not_ef : ∀ e ∈ occs.flatten, ¬ extra_f e := by
      intro e hm
      rintro (rfl | he)
      · exact Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inl hm))).1 rfl
      · exact hoccs_not_extra e hm he
    have hres_f := ihf (extra := extra_f) hc.1 hap0_not_mem hap0_not_ef hoccs_not_ef hnd hWF2
    simp only [alloc_snd]
    cases hbf : buildTerm ((g.alloc .app).1.wire parent ⟨ap, .aux1⟩) ⟨ap, .prin⟩ f occs with
    | mk g3 occs1 =>
      rw [hbf] at hres_f
      rcases hres_f with ⟨hlen1, hnd1, hne1, hWF3⟩
      have hap2_not_mem : ⟨ap, .aux2⟩ ∉ occs1.flatten := fun hm =>
        hne1 ⟨ap, .aux2⟩ hm (Or.inl rfl)
      have hap2_not_extra : ¬ extra ⟨ap, .aux2⟩ := fun he =>
        Nat.ne_of_lt (hWF.unwired_active _ (Or.inr (Or.inr he))).1 rfl
      have hoccs1_not_extra : ∀ e ∈ occs1.flatten, ¬ extra e := fun e hm he =>
        hne1 e hm (Or.inr he)
      have hWF3' : g3.PartialWF (fun e => e = ⟨ap, .aux2⟩ ∨ e ∈ occs1.flatten ∨ extra e) := by
        refine hWF3.congr fun e => ?_
        simp only [extra_f]
        tauto
      have hres_a := iha (extra := extra) (hlen1 ▸ hc.2) hap2_not_mem hap2_not_extra
        hoccs1_not_extra hnd1 hWF3'
      rcases hres_a with ⟨hlen2, hnd2, hne2, hWF4⟩
      exact ⟨hlen2.trans hlen1, hnd2, hne2, hWF4⟩

/-- For every closed term `t`, `termToNet t` is structurally well-formed. -/
theorem termToNet_wellFormed {t : Term} (hc : t.Closed) : (termToNet t).WellFormed := by
  unfold termToNet
  have hWF0 : PartialWF { nodes := [{ kind := .root }] }
      (fun e => e = ⟨0, .prin⟩ ∨ e ∈ ([] : List (List Endpoint)).flatten ∨ False) := by
    refine partialWF_init.congr fun e => ?_
    simp
  have h := buildTerm_partialWF (extra := fun _ => False) (occs := []) hc
    (by simp) (by simp) (by simp) (by simp) hWF0
  rcases h with ⟨hlen, _, _, hWF1⟩
  have heq : (buildTerm { nodes := [{ kind := .root }] } ⟨0, .prin⟩ t []).2 = [] :=
    List.eq_nil_of_length_eq_zero hlen
  apply PartialWF.toWellFormed
  refine hWF1.congr fun e => ?_
  simp [heq]


end Net
end EAL1
end LambdaEval
