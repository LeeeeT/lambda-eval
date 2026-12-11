import LambdaEval.Proofs.SL2.ATerm

/-!
# The Initial Net Is Typed

For an annotated term `a` with `AT [] a (false, A)` (from an EAL₁ derivation, `IsEALTypable.toAT`),
`termToNet a.erase` is `Typed` with the depth marking `buildDp … a.toD` used by `termToNet_rb`.

The proof follows `build_wf`: intermediate nets satisfy `TPre`, typing except at the open ports.
The port types are threaded through the construction (`setNode` types each new node).
-/

set_option linter.deprecated false

namespace LambdaEval
namespace SL2
namespace Net

local macro "nomega" : tactic => `(tactic| ((try simp only [LambdaEval.SL2.NodeId] at *); omega))

variable {g : Net} {dp : NodeId → Bool} {ty : Endpoint → PT} {O : List Endpoint}

/-- Typed except at the open ports `O`. -/
structure TPre (g : Net) (dp : NodeId → Bool) (ty : Endpoint → PT) (O : List Endpoint) : Prop where
  edge : ∀ e, g.Active e → e ∉ O → Compat (ty e) (ty (g.get e))
  node : ∀ i, i < g.size → NodeOK (g.kind i) (dp i) (ty (P i)) (ty (A1 i)) (ty (A2 i))

theorem TPre.typed (h : TPre g dp ty []) : Typed g dp ty :=
  ⟨fun e he => h.edge e he List.not_mem_nil, h.node⟩

theorem TPre.mono {O' : List Endpoint} (h : TPre g dp ty O) (hO : ∀ x, x ∈ O → x ∈ O') :
    TPre g dp ty O' :=
  ⟨fun e he hn => h.edge e he (fun c => hn (hO e c)), h.node⟩

/-- Types for the three ports of node `n`. -/
def setNode (ty : Endpoint → PT) (n : NodeId) (p a1 a2 : PT) : Endpoint → PT := fun e =>
  if e.node = n then (match e.port with | .prin => p | .aux1 => a1 | .aux2 => a2) else ty e

@[simp] theorem setNode_P (n : NodeId) (p a1 a2 : PT) : setNode ty n p a1 a2 (P n) = p := by
  simp [setNode, P]
@[simp] theorem setNode_A1 (n : NodeId) (p a1 a2 : PT) : setNode ty n p a1 a2 (A1 n) = a1 := by
  simp [setNode, A1]
@[simp] theorem setNode_A2 (n : NodeId) (p a1 a2 : PT) : setNode ty n p a1 a2 (A2 n) = a2 := by
  simp [setNode, A2]
theorem setNode_ne {n : NodeId} {p a1 a2 : PT} {e : Endpoint} (h : e.node ≠ n) :
    setNode ty n p a1 a2 e = ty e := by simp [setNode, h]

theorem TPre.push (h : TPre g dp ty O) (hw : g.PreWF O) {k : Kind} {p a1 a2 : PT}
    (hk : NodeOK k (dp g.size) p a1 a2) {O' : List Endpoint} (hO : ∀ x, x ∈ O → x ∈ O')
    (hnew : ∀ x, x ∈ portsOf g.size k → x ∈ O') :
    TPre (g.push k) dp (setNode ty g.size p a1 a2) O' := by
  refine ⟨fun e he hn => ?_, fun i hi => ?_⟩
  · rw [push_active_iff hw.dead_above] at he
    rcases he with he | he
    · have hnO : e ∉ O := fun c => hn (hO e c)
      have ht := hw.target_active e he hnO
      rw [push_get, setNode_ne (Nat.ne_of_lt he.1), setNode_ne (Nat.ne_of_lt ht.1.1)]
      exact h.edge e he hnO
    · exact absurd (hnew e he) hn
  · rw [push_size] at hi
    rw [push_kind]
    by_cases hi' : i = g.size
    · subst hi'; simpa using hk
    · rw [if_neg hi', setNode_ne (by simp [P]; exact hi'), setNode_ne (by simp [A1]; exact hi'),
        setNode_ne (by simp [A2]; exact hi')]
      exact h.node i (by nomega)

theorem TPre.wire (h : TPre g dp ty O) {a b : Endpoint} (hc : Compat (ty a) (ty b))
    {O' : List Endpoint} (hO : ∀ x, x ∈ O → x ≠ a → x ≠ b → x ∈ O') :
    TPre (g.wire a b) dp ty O' := by
  refine ⟨fun e he hn => ?_, fun i hi => ?_⟩
  · have he' : g.Active e := he
    rw [wire_get]
    by_cases hb : e = b
    · subst hb; rw [if_pos rfl]; exact hc.symm
    · rw [if_neg hb]
      by_cases ha : e = a
      · subst ha; rw [if_pos rfl]; exact hc
      · rw [if_neg ha]; exact h.edge e he' (fun c => hn (hO e c ha hb))
  · exact h.node i hi

/-! ## Variable trees -/

theorem wireTree_typed : ∀ (ps : List Endpoint) {g : Net} {src : Endpoint} {R : List Endpoint}
    {ty : Endpoint → PT}, g.PreWF (src :: ps ++ R) → TPre g dp ty (src :: ps ++ R) →
    (∀ p ∈ ps, Compat (ty src) (ty p)) →
    (2 ≤ ps.length → ∃ D C, ty src = (D, .bang C) ∧
      ∀ i, g.size ≤ i → i < (wireTree g src ps).size → dp i = D) →
    ∃ ty', (∀ e, e.node < g.size → ty' e = ty e) ∧ TPre (wireTree g src ps) dp ty' R
  | [], g, src, R, ty, hw, h, _, _ => by
    have hs : src.node < g.size := (hw.open_active src (by simp)).1
    refine ⟨setNode ty g.size (ty src) (ty src) (ty src), fun e he => setNode_ne (Nat.ne_of_lt he), ?_⟩
    simp only [wireTree]
    refine (h.push hw (k := .era) (p := ty src) (a1 := ty src) (a2 := ty src) trivial
      (O' := P g.size :: src :: R) (fun x hx => by simp at hx ⊢; tauto)
      (fun x hx => by simp [portsOf_era] at hx; simp [hx])).wire ?_ (fun x hx h1 h2 => ?_)
    · rw [setNode_ne (Nat.ne_of_lt hs), setNode_P]; exact Compat.refl _
    · simp at hx; rcases hx with rfl | rfl | hx
      · exact absurd rfl h2
      · exact absurd rfl h1
      · exact hx
  | [p], g, src, R, ty, hw, h, hc, _ => by
    refine ⟨ty, fun _ _ => rfl, ?_⟩
    simp only [wireTree]
    exact h.wire (hc p (by simp)) (fun x hx h1 h2 => by
      simp at hx; rcases hx with rfl | rfl | hx
      · exact absurd rfl h1
      · exact absurd rfl h2
      · exact hx)
  | p :: q :: ps, g, src, R, ty, hw, h, hc, hb => by
    obtain ⟨D, C, hD, hdp⟩ := hb (by simp)
    have hs : src.node < g.size := (hw.open_active src (by simp)).1
    have hp : p.node < g.size := (hw.open_active p (by simp)).1
    have hdn : dp g.size = D := hdp _ (Nat.le_refl _) (by
      have := wireTree_size_le (q :: ps) (((g.push (.fan false)).wire src (P g.size)).wire (A1 g.size) p)
        (A2 g.size)
      simp only [wireTree, wire_size, push_size] at this ⊢; nomega)
    let ty1 := setNode ty g.size (ty src) (ty src) (ty src)
    have h1 := hw.push_perm (k := .fan false) (by simp)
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
    have t1 : TPre (g.push (.fan false)) dp ty1 ([P g.size, A1 g.size, A2 g.size] ++ (src :: p :: q :: ps ++ R)) :=
      h.push hw (by rw [hdn, hD]; exact ⟨C, rfl, rfl, rfl⟩) (fun x hx => by simp at hx ⊢; tauto)
        (fun x hx => by simp [portsOf_fan] at hx ⊢; tauto)
    have t2 := t1.wire (a := src) (b := P g.size)
      (by simp only [ty1]; rw [setNode_ne (Nat.ne_of_lt hs), setNode_P]; exact Compat.refl _)
      (O' := A1 g.size :: A2 g.size :: p :: q :: ps ++ R)
      (fun x hx h1 h2 => by simp at hx ⊢; tauto)
    have t3 := t2.wire (a := A1 g.size) (b := p)
      (by simp only [ty1]; rw [setNode_A1, setNode_ne (Nat.ne_of_lt hp)]; exact hc p (by simp))
      (O' := A2 g.size :: (q :: ps) ++ R)
      (fun x hx h1 h2 => by simp at hx ⊢; tauto)
    have hsz : (wireTree g src (p :: q :: ps)).size =
        (wireTree (((g.push (.fan false)).wire src (P g.size)).wire (A1 g.size) p) (A2 g.size)
          (q :: ps)).size := rfl
    obtain ⟨ty', hfr, ht'⟩ := wireTree_typed (q :: ps) h3 t3
      (fun x hx => by
        have hx' : x.node < g.size := (hw.open_active x (by simp at hx ⊢; tauto)).1
        simp only [ty1]; rw [setNode_A2, setNode_ne (Nat.ne_of_lt hx')]
        exact hc x (by simp at hx ⊢; tauto))
      (fun hl => ⟨D, C, by simp only [ty1]; rw [setNode_A2, hD], fun i hi hi' =>
        hdp i (by simp only [wire_size, push_size] at hi; nomega) (by rw [hsz]; exact hi')⟩)
    refine ⟨ty', fun e he => ?_, ht'⟩
    rw [hfr e (by simp only [wire_size, push_size]; nomega)]
    exact setNode_ne (Nat.ne_of_lt he)

/-! ## Occurrence counts of `build` -/

theorem build_occ_count : ∀ (t : Term) (g : Net) (out : Endpoint) (occs : List (List Endpoint))
    (j : Nat), t.ClosedAt occs.length → j < occs.length →
    ((build g out occs t).2.getD j []).length = (occs.getD j []).length + occ t j
  | .var i, g, out, occs, j, hc, hj => by
    simp only [Term.ClosedAt] at hc
    simp only [build, occ]; rw [addOcc_getD]
    by_cases h : j = i
    · subst h; simp [hc]
    · simp [h, Ne.symm h]
  | .lam b, g, out, occs, j, hc, hj => by
    simp only [build, occ]; rw [tail_getD]
    rw [build_occ_count b _ _ ([] :: occs) (j + 1) hc (by simp; omega)]
    simp
  | .app f a, g, out, occs, j, hc, hj => by
    simp only [build, occ]
    rw [build_occ_count a _ _ _ j (by rw [build_length]; exact hc.2) (by rw [build_length]; exact hj),
      build_occ_count f _ _ _ j hc.1 hj]
    omega

/-! ## The induction over `build` -/

set_option maxHeartbeats 2000000 in
/-- **`build` types its net**: starting from a net typed except at the open ports, with `out` of
the parent type `s` and every recorded occurrence compatible with its binder, the built net is
typed except at the remaining open ports. Types of old nodes do not change. -/
theorem build_typed (dp : NodeId → Bool) : ∀ (a : ATerm) (g : Net) (out : Endpoint)
    (occs : List (List Endpoint)) (R : List Endpoint) (Γ : List PT) (ty : Endpoint → PT) (s : PT),
    g.PreWF (out :: occs.flatten ++ R) →
    a.erase.ClosedAt occs.length →
    Γ.length = occs.length →
    AT Γ a s → ty out = s →
    TPre g dp ty (out :: occs.flatten ++ R) →
    (∀ j p x, p ∈ occs.getD j [] → Γ[j]? = some x → Compat x (ty p)) →
    (∀ i, g.size ≤ i → i < (build g out occs a.erase).1.size →
      dp i = buildDp g out occs a.toD (fun _ => false) i) →
    ∃ ty', (∀ e, e.node < g.size → ty' e = ty e) ∧
      TPre (build g out occs a.erase).1 dp ty' ((build g out occs a.erase).2.flatten ++ R) ∧
      (∀ j p x, p ∈ (build g out occs a.erase).2.getD j [] → Γ[j]? = some x → Compat x (ty' p))
  | .var i, g, out, occs, R, Γ, ty, s, hw, hc, hl, hat, hs, ht, hocc, _ => by
    simp only [ATerm.erase, Term.ClosedAt] at hc
    cases hat with
    | var h1 h2 =>
      refine ⟨ty, fun _ _ => rfl, ?_, ?_⟩
      · simp only [ATerm.erase, build]
        have hp := List.Perm.append_right R (flatten_addOcc out i occs hc)
        exact ht.mono fun x hx => hp.mem_iff.mpr (by simpa using hx)
      · intro j p x hp hx
        simp only [ATerm.erase, build] at hp
        rw [addOcc_getD] at hp
        split at hp
        · rename_i hji
          obtain ⟨rfl, -⟩ := hji
          rcases List.mem_cons.mp hp with rfl | hp
          · rw [h1] at hx; cases hx; rw [hs]; exact h2
          · exact hocc _ _ _ hp hx
        · exact hocc _ _ _ hp hx
  | .lam d A B b, g, out, occs, R, Γ, ty, s, hw, hc, hl, hat, hs, ht, hocc, hdp => by
    cases hat with
    | lam hC _ hb hbang =>
    simp only [ATerm.erase, Term.ClosedAt] at hc
    simp only [ATerm.erase, build_lam_eq] at hdp ⊢
    have hout : out.node < g.size := (hw.open_active out (by simp)).1
    have hocc_lt : ∀ p ∈ occs.flatten, p.node < g.size := fun p hp =>
      (hw.open_active p (by simp [hp])).1
    have h1 := hw.push_perm (k := .lam) (by simp)
    rw [portsOf_lam] at h1
    have h2 := h1.wire_of_perm (a := out) (b := P g.size)
      (O' := A2 g.size :: ([] :: occs).flatten ++ (A1 g.size :: R)) (by
        simp only [List.cons_append, List.flatten_cons, List.nil_append]
        exact List.perm_iff_count.mpr fun x => by
          simp only [List.count_cons, List.count_append, List.count_nil, beq_iff_eq]; omega)
    have hwf := build_wf b.erase (occs := [] :: occs) (R := A1 g.size :: R) hc h2
    have hs2 := build_size_le b.erase ((g.push .lam).wire out (P g.size)) (A2 g.size) ([] :: occs)
    have hcnt := build_occ_count b.erase ((g.push .lam).wire out (P g.size)) (A2 g.size)
      ([] :: occs) 0 hc (by simp)
    have hdI := buildDp_indep b.toD ((g.push .lam).wire out (P g.size)) (A2 g.size) ([] :: occs)
    rw [ATerm.toD_erase] at hdI
    have hdpdef : ∀ m, buildDp g out occs (ATerm.lam d A B b).toD (fun _ => false) m =
        if (build ((g.push .lam).wire out (P g.size)) (A2 g.size) ([] :: occs) b.erase).1.size ≤ m ∧
          m < (build g out occs (.lam b.erase)).1.size then d
        else buildDp ((g.push .lam).wire out (P g.size)) (A2 g.size) ([] :: occs) b.toD
          (Function.update (fun _ => false) g.size d) m := by
      intro m; simp only [ATerm.toD, buildDp, ATerm.toD_erase]
    simp only [build_lam_eq] at hdpdef
    have hs3 := wireTree_size_le
      ((build ((g.push .lam).wire out (P g.size)) (A2 g.size) ([] :: occs) b.erase).2.headD []).reverse
      (build ((g.push .lam).wire out (P g.size)) (A2 g.size) ([] :: occs) b.erase).1 (A1 g.size)
    simp only [wire_size, push_size] at hs2 hdI
    have hdn' : dp g.size = d := by
      rw [hdp _ (Nat.le_refl _) (by nomega)]
      simp only [ATerm.toD]; exact buildDp_root_lam ..
    have hdpb : ∀ i, g.size + 1 ≤ i →
        i < (build ((g.push .lam).wire out (P g.size)) (A2 g.size) ([] :: occs) b.erase).1.size →
        dp i = buildDp ((g.push .lam).wire out (P g.size)) (A2 g.size) ([] :: occs) b.toD
          (fun _ => false) i := by
      intro i hi hi'
      rw [hdp i (by nomega) (by nomega)]
      simp only [ATerm.toD, buildDp, ATerm.toD_erase, build_lam_eq]
      rw [if_neg (by rintro ⟨h, -⟩; nomega)]
      exact hdI _ _ i hi hi'
    have hdfan : ∀ i,
        (build ((g.push .lam).wire out (P g.size)) (A2 g.size) ([] :: occs) b.erase).1.size ≤ i →
        i < (wireTree (build ((g.push .lam).wire out (P g.size)) (A2 g.size) ([] :: occs) b.erase).1
          (A1 g.size) ((build ((g.push .lam).wire out (P g.size)) (A2 g.size) ([] :: occs)
            b.erase).2.headD []).reverse).size → dp i = d := by
      intro i hi hi'
      rw [hdp i (by nomega) hi']
      simp only [ATerm.toD, buildDp, ATerm.toD_erase, build_lam_eq]
      rw [if_pos ⟨hi, hi'⟩]
    let ty1 := setNode ty g.size (d, .arr A B) (d, A) (d, B)
    have t1 : TPre (g.push .lam) dp ty1 ([P g.size, A1 g.size, A2 g.size] ++ (out :: occs.flatten ++ R)) :=
      ht.push hw (by rw [hdn']; exact ⟨A, B, rfl, rfl, rfl⟩) (fun x hx => by simp at hx ⊢ <;> grind)
        (fun x hx => by simp [portsOf_lam] at hx ⊢ <;> grind)
    have t2 := t1.wire (a := out) (b := P g.size)
      (by simp only [ty1]; rw [setNode_ne (Nat.ne_of_lt hout), setNode_P, hs]; exact hC.symm)
      (O' := A2 g.size :: ([] :: occs).flatten ++ (A1 g.size :: R))
      (fun x hx h1 h2 => by simp at hx ⊢ <;> grind)
    obtain ⟨ty2, hfr2, ht2, hocc2⟩ := build_typed dp b ((g.push .lam).wire out (P g.size)) (A2 g.size)
      ([] :: occs) (A1 g.size :: R) ((d, A) :: Γ) ty1 (d, B) h2 hc (by simp [hl]) hb
      (by simp [ty1]) t2
      (fun j p x hp hx => by
        cases j with
        | zero => simp at hp
        | succ j =>
          simp only [List.getD_cons_succ] at hp
          simp only [List.getElem?_cons_succ] at hx
          have hpl := hocc_lt p (mem_flatten_getD.mpr ⟨j, hp⟩)
          simp only [ty1]; rw [setNode_ne (Nat.ne_of_lt hpl)]
          exact hocc j p x hp hx)
      (by simpa [wire_size, push_size] using hdpb)
    simp only [wire_size, push_size] at hfr2
    generalize hr : build ((g.push .lam).wire out (P g.size)) (A2 g.size) ([] :: occs) b.erase = r2
      at hwf hs2 hs3 hcnt ht2 hocc2 hdfan
    obtain ⟨g2, occs2⟩ := r2
    simp only at hwf hs2 hs3 hcnt ht2 hocc2 hdfan ⊢
    obtain ⟨hwf, hlen2⟩ := hwf
    simp only [List.length_cons] at hlen2
    obtain ⟨hd, tl, rfl⟩ : ∃ hd tl, occs2 = hd :: tl := by
      cases occs2 with
      | nil => simp at hlen2
      | cons x y => exact ⟨x, y, rfl⟩
    simp only [List.headD_cons, List.tail_cons, List.length_cons, List.getD_cons_zero,
      List.length_nil, Nat.zero_add] at hdfan hcnt hs3 ⊢
    have hw3 : g2.PreWF (A1 g.size :: hd.reverse ++ (tl.flatten ++ R)) := hwf.perm (by
      simp only [List.flatten_cons, List.cons_append]
      exact List.perm_iff_count.mpr fun x => by
        simp only [List.count_cons, List.count_append, List.count_nil, beq_iff_eq,
          List.count_reverse]; omega)
    have hA1 : ty2 (A1 g.size) = (d, A) := by
      rw [hfr2 _ (by simp [A1])]; simp [ty1]
    obtain ⟨ty3, hfr3, ht3⟩ := wireTree_typed hd.reverse hw3
      (ht2.mono fun x hx => by simp at hx ⊢ <;> grind)
      (fun p hp => by rw [hA1]; exact hocc2 0 p (d, A) (by simpa using hp) rfl)
      (fun h2l => by
        have : 2 ≤ occ b.erase 0 := by rw [← hcnt]; simpa using h2l
        obtain ⟨C, rfl⟩ := hbang this
        exact ⟨d, C, hA1, hdfan⟩)
    refine ⟨ty3, fun e he => ?_, ht3, fun j p x hp hx => ?_⟩
    · rw [hfr3 e (by nomega), hfr2 e (by nomega)]
      simp only [ty1]; exact setNode_ne (Nat.ne_of_lt he)
    · have hpt : p ∈ tl.flatten := mem_flatten_getD.mpr ⟨j, hp⟩
      have hpl : p.node < g2.size := (hwf.open_active p (by simp [hpt])).1
      rw [hfr3 p hpl]
      exact hocc2 (j + 1) p x (by simpa using hp) (by simpa using hx)
  | .app d A B f a, g, out, occs, R, Γ, ty, s, hw, hc, hl, hat, hs, ht, hocc, hdp => by
    cases hat with
    | app hC _ hf ha =>
    simp only [ATerm.erase, Term.ClosedAt] at hc
    simp only [ATerm.erase, build_app_eq] at hdp ⊢
    have hout : out.node < g.size := (hw.open_active out (by simp)).1
    have hocc_lt : ∀ p ∈ occs.flatten, p.node < g.size := fun p hp =>
      (hw.open_active p (by simp [hp])).1
    have h1 := hw.push_perm (k := .app) (by simp)
    rw [portsOf_app] at h1
    have h2 := h1.wire_of_perm (a := out) (b := A1 g.size)
      (O' := P g.size :: occs.flatten ++ (A2 g.size :: R)) (by
        simp only [List.cons_append]
        exact List.perm_iff_count.mpr fun x => by
          simp only [List.count_cons, List.count_append, List.count_nil, beq_iff_eq]; omega)
    have hwf := build_wf f.erase hc.1 h2
    have hlf := build_length f.erase ((g.push .app).wire out (A1 g.size)) (P g.size) occs
    have hs2 := build_size_le f.erase ((g.push .app).wire out (A1 g.size)) (P g.size) occs
    have hdIf := buildDp_indep f.toD ((g.push .app).wire out (A1 g.size)) (P g.size) occs
    rw [ATerm.toD_erase] at hdIf
    have hdpdef : ∀ i, buildDp g out occs (ATerm.app d A B f a).toD (fun _ => false) i =
        buildDp (build ((g.push .app).wire out (A1 g.size)) (P g.size) occs f.erase).1 (A2 g.size)
          (build ((g.push .app).wire out (A1 g.size)) (P g.size) occs f.erase).2 a.toD
          (buildDp ((g.push .app).wire out (A1 g.size)) (P g.size) occs f.toD
            (Function.update (fun _ => false) g.size d)) i := by
      intro i; simp only [ATerm.toD, buildDp, ATerm.toD_erase]
    have hdn0 : ∀ hb : g.size < (build g out occs (.app f.erase a.erase)).1.size, dp g.size = d := by
      intro hb
      rw [hdp _ (Nat.le_refl _) (by simpa [build_app_eq] using hb)]
      simp only [ATerm.toD]; exact buildDp_root_app ..
    have IHf := build_typed dp f ((g.push .app).wire out (A1 g.size)) (P g.size) occs
      (A2 g.size :: R) Γ
    simp only [build_app_eq] at hdn0
    generalize hr : build ((g.push .app).wire out (A1 g.size)) (P g.size) occs f.erase = r2
      at hwf hlf hs2 hdIf IHf hdp hdpdef hdn0
    obtain ⟨g2, occs2⟩ := r2
    simp only [wire_size, push_size] at hwf hlf hs2 hdIf IHf hdp hdpdef hdn0 ⊢
    have hs3 := build_size_le a.erase g2 (A2 g.size) occs2
    have hdOa := buildDp_out a.toD g2 (A2 g.size) occs2
    have hdIa := buildDp_indep a.toD g2 (A2 g.size) occs2
    rw [ATerm.toD_erase] at hdOa hdIa
    have hdn := hdn0 (by nomega)
    let ty1 := setNode ty g.size (d, .arr A B) (d, B) (d, A)
    have t1 : TPre (g.push .app) dp ty1 ([P g.size, A1 g.size, A2 g.size] ++ (out :: occs.flatten ++ R)) :=
      ht.push hw (by rw [hdn]; exact ⟨A, B, rfl, rfl, rfl⟩) (fun x hx => by simp at hx ⊢ <;> grind)
        (fun x hx => by simp [portsOf_app] at hx ⊢ <;> grind)
    have t2 := t1.wire (a := out) (b := A1 g.size)
      (by simp only [ty1]; rw [setNode_ne (Nat.ne_of_lt hout), setNode_A1, hs]; exact hC.symm)
      (O' := P g.size :: occs.flatten ++ (A2 g.size :: R))
      (fun x hx h1 h2 => by simp at hx ⊢ <;> grind)
    obtain ⟨ty2, hfr2, ht2, hocc2⟩ := IHf ty1 (d, .arr A B) h2 hc.1 hl hf (by simp [ty1]) t2
      (fun j p x hp hx => by
        have hpl := hocc_lt p (mem_flatten_getD.mpr ⟨j, hp⟩)
        simp only [ty1]; rw [setNode_ne (Nat.ne_of_lt hpl)]
        exact hocc j p x hp hx)
      (fun i hi hi' => by
        rw [hdp i (by nomega) (by nomega), hdpdef, hdOa _ i (Or.inl hi')]
        exact hdIf _ _ i hi hi')
    obtain ⟨hwf, -⟩ := hwf
    have h3 : g2.PreWF (A2 g.size :: occs2.flatten ++ R) := hwf.perm (by
      exact List.perm_iff_count.mpr fun x => by
        simp only [List.count_cons, List.count_append, beq_iff_eq]; omega)
    have hA2 : ty2 (A2 g.size) = (d, A) := by
      rw [hfr2 _ (by simp [A2])]; simp [ty1]
    obtain ⟨ty3, hfr3, ht3, hocc3⟩ := build_typed dp a g2 (A2 g.size) occs2 R Γ ty2 (d, A) h3
      (by rw [hlf]; exact hc.2) (by rw [hlf]; exact hl) ha hA2
      (ht2.mono fun x hx => by simp at hx ⊢ <;> grind) hocc2
      (fun i hi hi' => by rw [hdp i (by nomega) hi', hdpdef]; exact hdIa _ _ i hi hi')
    refine ⟨ty3, fun e he => ?_, ht3, hocc3⟩
    rw [hfr3 e (by nomega), hfr2 e (by nomega)]
    simp only [ty1]; exact setNode_ne (Nat.ne_of_lt he)

/-- **The initial net of an annotated term is typed**, with `termToNet_rb`'s depth marking. -/
theorem termToNet_typed (a : ATerm) (A : EALType) (hat : AT [] a (false, A))
    (hc : a.erase.ClosedAt 0) :
    ∃ ty, Typed (termToNet a.erase) (buildDp empty (P 0) [] a.toD (fun _ => false)) ty := by
  have t0 : TPre empty (buildDp empty (P 0) [] a.toD (fun _ => false)) (fun _ => (false, A))
      (P 0 :: ([] : List (List Endpoint)).flatten ++ []) := by
    refine ⟨fun e he hn => ?_, fun i hi => ?_⟩
    · obtain ⟨n, p⟩ := e
      obtain ⟨hl, hp⟩ := he
      simp only [empty] at hl hp
      have : n = 0 := by nomega
      subst this
      cases p <;> simp_all [Kind.hasPort, P]
    · simp only [empty] at hi ⊢
      have : i = 0 := by nomega
      subst this; simp [NodeOK]
  obtain ⟨ty', -, ht, -⟩ := build_typed _ a empty (P 0) [] [] [] (fun _ => (false, A)) (false, A)
    (by simpa using empty_preWF) hc rfl hat rfl t0 (by simp) (fun i _ _ => rfl)
  have hl := build_length a.erase empty (P 0) []
  unfold termToNet
  generalize build empty (P 0) [] a.erase = r at ht hl
  obtain ⟨g', occs'⟩ := r
  simp only [List.length_nil, List.length_eq_zero_iff] at hl
  subst hl
  exact ⟨ty', (by simpa using ht : TPre g' _ ty' []).typed⟩

/-! ## The initial state of an EAL₁ term -/

theorem closedAt_of_occ : ∀ (t : Term) (k : Nat), (∀ i, k ≤ i → occ t i = 0) → t.ClosedAt k
  | .var n, k, h => by
    simp only [Term.ClosedAt]
    by_contra c
    have := h n (by omega); simp [occ] at this
  | .lam b, k, h => by
    simp only [Term.ClosedAt]
    exact closedAt_of_occ b (k + 1) fun i hi => by
      have := h (i - 1) (by omega)
      simp only [occ] at this; rwa [show i - 1 + 1 = i by omega] at this
  | .app f a, k, h => by
    simp only [Term.ClosedAt]
    exact ⟨closedAt_of_occ f k fun i hi => by have := h i hi; simp only [occ] at this; omega,
      closedAt_of_occ a k fun i hi => by have := h i hi; simp only [occ] at this; omega⟩

theorem IsEALTypable.closed {d : ℕ∞} {t : Term} (h : IsEALTypable d t) : t.ClosedAt 0 := by
  obtain ⟨A, hA⟩ := h
  exact closedAt_of_occ t 0 fun i _ => hA.occ_out i (by simp)

/-- **Initial state of an EAL₁-typable term**: a monotone depth marking `d` of `t` under which
`termToNet t` is typed and reads back to `t`. -/
theorem init_EAL1 {t : Term} (h : IsEALTypable 1 t) (wlab : Endpoint → EAL1.Label) (acc : EAL1.Label) :
    ∃ d : DTerm, d.erase = t ∧ d.Mono false ∧
      (∃ ty, Typed (termToNet t) (buildDp empty (P 0) [] d (fun _ => false)) ty) ∧
      ∃ u, RB (termToNet t) (fun i => i) (buildDp empty (P 0) [] d (fun _ => false)) wlab
        ((termToNet t).get (P 0)) acc {} [] u ∧ u.erase = t := by
  have hc := IsEALTypable.closed h
  obtain ⟨a, A, ha, hat⟩ := IsEALTypable.toAT h
  subst ha
  have hm : a.toD.Mono false := hat.mono
  refine ⟨a.toD, ATerm.toD_erase a, hm, termToNet_typed a A hat hc, ?_⟩
  obtain ⟨u, hu, he⟩ := termToNet_rb wlab a.toD (by rw [ATerm.toD_erase]; exact hc) hm acc
  rw [ATerm.toD_erase] at hu he
  exact ⟨u, hu, he⟩

end Net
end SL2
end LambdaEval
