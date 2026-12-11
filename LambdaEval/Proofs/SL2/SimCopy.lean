import LambdaEval.Proofs.SL2.SimTermDead

/-!
# Readback Through a `Δ¹` Copy of a `λ`

A `Δ¹` `f` meets a depth-1 `λ` `x`. The step makes copies `nᵢ = size + i` of `x`, a `Δ¹`
`v = size + 2` on the variable side and a `Δ¹` `w = size + 3` on the body side, both with the
origin of `f`.

The proof is a direct simulation of `RB` derivations, by induction on the read-back term:

- outside the pair, configurations and hops are unchanged; a port that used to face an auxiliary
  port of `f` now carries the label of `f.prin` as well (`wlabCL`);
- an old crossing `f.auxᵢ → x.prin` (push `(o, i)`, snapshot `(x, S·(o,i))`) becomes
  `nᵢ.prin` (snapshot `(nᵢ, S)`) followed by `w.auxᵢ` (push `(o, i)`): the body is read with the
  same stack;
- a binder entry `(x, C·(o, b))` becomes `(n_b, C)` (`mapCL`);
- a variable occurrence of `x` (lookup at stack `T`) becomes a pop at `v` and a lookup of `n_b`.
  Because `x` has depth 1 the lookup is exact, so `T = C·(o, b)` is the found snapshot; the exact
  first pass of the executable lookup finds the same index after the map.
-/

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace LambdaEval
namespace SL2
namespace Net

open EAL1 (Label LTerm)

local macro "nomega" : tactic => `(tactic| ((try simp only [LambdaEval.SL2.NodeId] at *); omega))

variable {g : Net} {orig : NodeId → Nat} {dp : NodeId → Bool} {wlab : Endpoint → Label}

/-! ## Generic facts -/

theorem Hops.eq_of_term {c c' : Cfg} (h : Hops g orig dp wlab c c')
    (hk : g.kind c.1.node = .lam ∨ g.kind c.1.node = .app) : c' = c := by
  rcases Relation.ReflTransGen.cases_head h with h | ⟨c₁, hh, -⟩
  · exact h.symm
  · rcases hk with hk | hk
    · exact absurd hk (Hop.kind_ok hh).2.2.1
    · exact absurd hk (Hop.kind_ok hh).2.2.2

theorem TermRB.kind_term {e acc cs bs u} (h : TermRB g orig dp wlab e acc cs bs u) :
    g.kind e.node = .lam ∨ g.kind e.node = .app := by
  cases h with
  | lam_prin hk => exact Or.inl hk
  | lam_var hk => exact Or.inl hk
  | app hk => exact Or.inr hk

/-- No readback starts at the body port of a `λ`. -/
theorem RB.not_lam_aux2 {e acc cs bs u} (h : RB g orig dp wlab e acc cs bs u)
    (hk : g.kind e.node = .lam) (hp : e.port = .aux2) : False := by
  obtain ⟨e', acc', cs', hh, ht⟩ := RB.iff_hops.mp h
  have := Hops.eq_of_term hh (Or.inl hk)
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, -, -⟩ := this
  cases ht with
  | lam_prin _ hp' => rw [hp] at hp'; cases hp'
  | lam_var _ hp' => rw [hp] at hp'; cases hp'
  | app hk' => rw [hk] at hk'; cases hk'

/-- An exact labelled match gives a match of the executable exact pass, no later. -/
theorem lookupExactL_strip {l : NodeId} {T : LStks} :
    ∀ {bs : List (NodeId × LStks)} {i idx : Nat}, lookupExactL l T bs i = some idx →
      ∃ j, lookupExact l T.bools.strip (stripBs bs) i = some j
  | [], _, _, h => by simp [lookupExactL] at h
  | (l', E) :: rest, i, idx, h => by
    unfold lookupExactL at h
    simp only [stripBs, List.map_cons]
    unfold lookupExact
    by_cases hb : l' = l ∧ E.bools.strip = T.bools.strip
    · exact ⟨i, by rw [if_pos hb]⟩
    · rw [if_neg hb]
      split at h
      · rename_i hm; exact absurd ⟨hm.1, by rw [hm.2]⟩ hb
      · exact lookupExactL_strip h

/-- With an exact labelled match, the executable lookup is its exact pass. -/
theorem lookupBinder_exact {l : NodeId} {T : LStks} {bs : List (NodeId × LStks)} {idx : Nat}
    (hl : lookupBinder l T.bools.strip (stripBs bs) = some idx)
    (hx : lookupExactL l T bs 0 = some idx) :
    lookupExact l T.bools.strip (stripBs bs) 0 = some idx := by
  obtain ⟨j, hj⟩ := lookupExactL_strip hx
  unfold lookupBinder at hl; rw [hj] at hl ⊢; exact hl

/-! ### Binder maps that only touch one node -/

section BsMap

variable {x l : NodeId} {m : NodeId × LStks → NodeId × LStks}

theorem lookupExactL_map (hm : ∀ p, p.1 ≠ x → m p = p) (hl : ∀ p, (m p).1 = l → p.1 = l)
    (hlx : l ≠ x) {st : LStks} :
    ∀ {bs : List (NodeId × LStks)} {i : Nat},
      lookupExactL l st (bs.map m) i = lookupExactL l st bs i
  | [], _ => rfl
  | p :: rest, i => by
    simp only [List.map_cons]
    unfold lookupExactL
    by_cases hp : p.1 = x
    · have h1 : ¬ ((m p).1 = l ∧ (m p).2 = st) := fun h => hlx (by rw [← hp, hl p h.1])
      have h2 : ¬ (p.1 = l ∧ p.2 = st) := fun h => hlx (by rw [← hp, h.1])
      rw [if_neg h1, if_neg h2]; exact lookupExactL_map hm hl hlx
    · rw [hm p hp]; split
      · rfl
      · exact lookupExactL_map hm hl hlx

theorem lookupExact_map (hm : ∀ p, p.1 ≠ x → m p = p) (hl : ∀ p, (m p).1 = l → p.1 = l)
    (hlx : l ≠ x) {st : Stks} :
    ∀ {bs : List (NodeId × LStks)} {i : Nat},
      lookupExact l st (stripBs (bs.map m)) i = lookupExact l st (stripBs bs) i
  | [], _ => rfl
  | p :: rest, i => by
    simp only [stripBs, List.map_cons, List.map_map] at *
    unfold lookupExact
    by_cases hp : p.1 = x
    · have h1 : ¬ ((m p).1 = l ∧ (m p).2.bools.strip = st) := fun h => hlx (by rw [← hp, hl p h.1])
      have h2 : ¬ (p.1 = l ∧ p.2.bools.strip = st) := fun h => hlx (by rw [← hp, h.1])
      rw [if_neg h1, if_neg h2]
      have := lookupExact_map hm hl hlx (st := st) (bs := rest) (i := i + 1)
      simpa [stripBs, List.map_map] using this
    · rw [hm p hp]; split
      · rfl
      · have := lookupExact_map hm hl hlx (st := st) (bs := rest) (i := i + 1)
        simpa [stripBs, List.map_map] using this

theorem lookupSuffix_map (hm : ∀ p, p.1 ≠ x → m p = p) (hl : ∀ p, (m p).1 = l → p.1 = l)
    (hlx : l ≠ x) {st : Stks} :
    ∀ {bs : List (NodeId × LStks)} {i : Nat},
      lookupSuffix l st (stripBs (bs.map m)) i = lookupSuffix l st (stripBs bs) i
  | [], _ => rfl
  | p :: rest, i => by
    simp only [stripBs, List.map_cons, List.map_map] at *
    unfold lookupSuffix
    by_cases hp : p.1 = x
    · have h1 : ¬ ((m p).1 = l ∧ (m p).2.bools.strip.s0 <:+ st.s0 ∧
          (m p).2.bools.strip.s1 <:+ st.s1) := fun h => hlx (by rw [← hp, hl p h.1])
      have h2 : ¬ (p.1 = l ∧ p.2.bools.strip.s0 <:+ st.s0 ∧ p.2.bools.strip.s1 <:+ st.s1) :=
        fun h => hlx (by rw [← hp, h.1])
      rw [if_neg h1, if_neg h2]
      have := lookupSuffix_map hm hl hlx (st := st) (bs := rest) (i := i + 1)
      simpa [stripBs, List.map_map] using this
    · rw [hm p hp]; split
      · rfl
      · have := lookupSuffix_map hm hl hlx (st := st) (bs := rest) (i := i + 1)
        simpa [stripBs, List.map_map] using this

theorem lookupBinder_map (hm : ∀ p, p.1 ≠ x → m p = p) (hl : ∀ p, (m p).1 = l → p.1 = l)
    (hlx : l ≠ x) {st : Stks} {bs : List (NodeId × LStks)} :
    lookupBinder l st (stripBs (bs.map m)) = lookupBinder l st (stripBs bs) := by
  unfold lookupBinder
  rw [lookupExact_map hm hl hlx, lookupSuffix_map hm hl hlx]

end BsMap

/-! ## The `Δ¹ ⋈ λ` copy -/

/-- Copy number `i`. -/
def cpN (g : Net) (i : Bool) : NodeId := g.size + bi i

def cpI (g : Net) : List (Endpoint × Endpoint) :=
  [(A1 g.size, A1 (g.size+2)), (A1 (g.size+1), A2 (g.size+2)),
   (A2 g.size, A1 (g.size+3)), (A2 (g.size+1), A2 (g.size+3))]

def cpBM (g : Net) (f x : NodeId) : List (Endpoint × Endpoint) :=
  [(A1 f, P g.size), (A2 f, P (g.size+1)), (A1 x, P (g.size+2)), (A2 x, P (g.size+3))]

/-- The net after a copy of a node of kind `k`. -/
def cpNet (g : Net) (f x : NodeId) (k : Kind) : Net :=
  g.replace [f, x] [k, k, .fan true, .fan true] (cpI g) (cpBM g f x)

theorem stepCopy_eq {f x : NodeId} {k : Kind} (hx : g.kind x = k) :
    g.stepCopy f x = cpNet g f x k := by
  unfold stepCopy cpNet; rw [hx]; rfl

/-- Extra label on a port that used to face an auxiliary port of `f`. -/
def extF (g : Net) (wlab : Endpoint → Label) (f : NodeId) (q : Endpoint) : Label :=
  if g.get q = A1 f ∨ g.get q = A2 f then wlab (P f) else []

def wlabCL (g : Net) (wlab : Endpoint → Label) (f x : NodeId) (e : Endpoint) : Label :=
  if e.node < g.size then wlab e ++ extF g wlab f e
  else if e = P (g.size+2) then wlab (A1 x) ++ extF g wlab f (A1 x)
  else if e = P (g.size+3) then wlab (A2 x) ++ extF g wlab f (A2 x)
  else []

/-- The two new `Δ¹` get the origin of the copier. -/
def origCp (g : Net) (orig : NodeId → Nat) (f : NodeId) (i : NodeId) : Nat :=
  if i = g.size + 2 ∨ i = g.size + 3 then orig f else orig i

/-- Binder entries of `x` move to the copy named by their top entry, which is dropped. -/
def mapCL (g : Net) (x : NodeId) (p : NodeId × LStks) : NodeId × LStks :=
  if p.1 = x then
    match p.2.s1 with
    | (_, b) :: r => (cpN g b, { p.2 with s1 := r })
    | [] => p
  else p

/-- Binder lists of old derivations: old nodes, and every entry of `x` has an `o`-entry on top. -/
def BsOK (g : Net) (o : Nat) (x : NodeId) (bs : List (NodeId × LStks)) : Prop :=
  ∀ p ∈ bs, p.1 < g.size ∧ (p.1 = x → ∃ (C : LStks) (b : Bool), p.2 = C.push true (o, b))

theorem mapCL_of_ne {x : NodeId} {p : NodeId × LStks} (h : p.1 ≠ x) : mapCL g x p = p := by
  unfold mapCL; rw [if_neg h]

theorem mapCL_fst {x l : NodeId} (hl : l < g.size) {p : NodeId × LStks}
    (h : (mapCL g x p).1 = l) : p.1 = l := by
  unfold mapCL at h
  split at h
  · split at h
    · simp only [cpN] at h; nomega
    · exact h
  · exact h

theorem mapCL_push {x : NodeId} (C : LStks) (o : Nat) (b : Bool) :
    mapCL g x (x, C.push true (o, b)) = (cpN g b, C) := by
  unfold mapCL; simp [LStks.push]

theorem cpN_inj {b b' : Bool} (h : cpN g b = cpN g b') : b = b' := by
  cases b <;> cases b' <;> simp_all [cpN, bi]

theorem cpN_ge (b : Bool) : g.size ≤ cpN g b := by simp [cpN]

theorem LStks.strip_push_iff {C C' : LStks} {o : Nat} {b b' : Bool} :
    (C'.push true (o, b')).bools.strip = (C.push true (o, b)).bools.strip ↔
      b' = b ∧ C'.bools.strip = C.bools.strip := by
  simp [LStks.bools, Net.Stks.strip, LStks.push, LStks.all]

/-- The exact labelled lookup of an occurrence of `x` becomes that of the copy. -/
theorem lookupExactL_mapCL {x : NodeId} {o : Nat} {C : LStks} {b : Bool} :
    ∀ {bs : List (NodeId × LStks)} {i : Nat}, BsOK g o x bs →
      lookupExactL (cpN g b) C (bs.map (mapCL g x)) i = lookupExactL x (C.push true (o, b)) bs i
  | [], _, _ => rfl
  | p :: rest, i, hok => by
    simp only [List.map_cons]
    have hrest : BsOK g o x rest := fun q hq => hok q (List.mem_cons_of_mem _ hq)
    obtain ⟨hpl, hpx⟩ := hok p (List.mem_cons_self ..)
    unfold lookupExactL
    have key : ((mapCL g x p).1 = cpN g b ∧ (mapCL g x p).2 = C) ↔
        (p.1 = x ∧ p.2 = C.push true (o, b)) := by
      by_cases hp : p.1 = x
      · obtain ⟨C', b', hC'⟩ := hpx hp
        obtain ⟨p1, p2⟩ := p
        simp only at hp hC'; subst hp hC'
        rw [mapCL_push]
        simp only [true_and]
        constructor
        · rintro ⟨h1, rfl⟩; rw [cpN_inj h1]
        · intro h; obtain ⟨rfl, h2⟩ := LStks.push_inj h; simp at h2; exact ⟨by rw [h2], rfl⟩
      · rw [mapCL_of_ne hp]
        constructor
        · rintro ⟨h1, -⟩; have := cpN_ge (g := g) b; nomega
        · rintro ⟨h1, -⟩; exact absurd h1 hp
    by_cases h : p.1 = x ∧ p.2 = C.push true (o, b)
    · rw [if_pos (key.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (key.mp h')), if_neg h]
      exact lookupExactL_mapCL hrest

/-- The executable exact pass, likewise. -/
theorem lookupExact_mapCL {x : NodeId} {o : Nat} {C : LStks} {b : Bool} :
    ∀ {bs : List (NodeId × LStks)} {i : Nat}, BsOK g o x bs →
      lookupExact (cpN g b) C.bools.strip (stripBs (bs.map (mapCL g x))) i =
        lookupExact x (C.push true (o, b)).bools.strip (stripBs bs) i
  | [], _, _ => rfl
  | p :: rest, i, hok => by
    have hrest : BsOK g o x rest := fun q hq => hok q (List.mem_cons_of_mem _ hq)
    obtain ⟨hpl, hpx⟩ := hok p (List.mem_cons_self ..)
    simp only [stripBs, List.map_cons]
    unfold lookupExact
    have key : ((mapCL g x p).1 = cpN g b ∧ (mapCL g x p).2.bools.strip = C.bools.strip) ↔
        (p.1 = x ∧ p.2.bools.strip = (C.push true (o, b)).bools.strip) := by
      by_cases hp : p.1 = x
      · obtain ⟨C', b', hC'⟩ := hpx hp
        obtain ⟨p1, p2⟩ := p
        simp only at hp hC'; subst hp hC'
        rw [mapCL_push]
        simp only [true_and, LStks.strip_push_iff]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨cpN_inj h1, h2⟩
        · rintro ⟨rfl, h2⟩; exact ⟨rfl, h2⟩
      · rw [mapCL_of_ne hp]
        constructor
        · rintro ⟨h1, -⟩; have := cpN_ge (g := g) b; nomega
        · rintro ⟨h1, -⟩; exact absurd h1 hp
    by_cases h : p.1 = x ∧ p.2.bools.strip = (C.push true (o, b)).bools.strip
    · rw [if_pos (key.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (key.mp h')), if_neg h]
      have := lookupExact_mapCL (C := C) (b := b) (i := i + 1) hrest
      simpa [stripBs, List.map_map] using this

theorem lookupExactL_found {l : NodeId} {st : LStks} :
    ∀ {bs : List (NodeId × LStks)} {i idx : Nat}, lookupExactL l st bs i = some idx →
      ∃ p ∈ bs, p.1 = l ∧ p.2 = st
  | [], _, _, h => by simp [lookupExactL] at h
  | (l', st') :: rest, i, idx, h => by
    unfold lookupExactL at h
    split at h
    · rename_i hc; exact ⟨_, List.mem_cons_self .., hc.1, hc.2⟩
    · obtain ⟨p, hp, hq⟩ := lookupExactL_found h
      exact ⟨p, List.mem_cons_of_mem _ hp, hq⟩

structure CLCtx (g : Net) (f x : NodeId) : Prop where
  wf : g.WellFormed
  hf : g.kind f = .fan true
  hx : g.kind x = .lam
  pair : g.PairHyp f x

/-- Old configurations and their images. A configuration at `x.aux2` has no derivation. -/
inductive CLR (g : Net) (wlab : Endpoint → Label) (f x : NodeId) : Cfg → Cfg → Prop
  | out {e a cs} : e.node ≠ f → e.node ≠ x → CLR g wlab f x (e, a, cs) (e, a, cs)
  | entF {i a cs} : CLR g wlab f x (branch f i, a, cs) (P (cpN g i), a ++ wlab (P f), cs)
  | var {a cs} : CLR g wlab f x (A1 x, a, cs) (P (g.size + 2), a, cs)
  | body {a cs c'} : CLR g wlab f x (A2 x, a, cs) c'

namespace CLCtx

variable {f x : NodeId} (C : CLCtx g f x)
include C

theorem f_lt : f < g.size := (nd_of_kind C.wf C.hf (by simp)).1
theorem x_lt : x < g.size := (nd_of_kind C.wf C.hx (by simp)).1
theorem ne : f ≠ x := C.pair.ne

theorem ok : ReplaceOK g [f, x] [.lam, .lam, .fan true, .fan true] (cpI g) (cpBM g f x) :=
  copy_ok' C.wf C.hf C.hx (Or.inl rfl) C.pair.pu C.pair.ne

theorem hD : ∀ d ∈ [f, x], d < g.size := by simp [C.f_lt, C.x_lt]

theorem kind_out {i : NodeId} (hi : i < g.size) (hf : i ≠ f) (hx : i ≠ x) :
    (cpNet g f x .lam).kind i = g.kind i := by
  unfold cpNet
  rw [replace_kind, if_neg (by simp [hf, hx]), if_neg (by nomega)]

theorem kind_n (i : Bool) : (cpNet g f x .lam).kind (cpN g i) = .lam := by
  unfold cpNet cpN; rw [replace_kind_new C.hD]; cases i <;> rfl

theorem kind_v : (cpNet g f x .lam).kind (g.size + 2) = .fan true := by
  unfold cpNet; rw [replace_kind_new C.hD]; rfl

theorem kind_w : (cpNet g f x .lam).kind (g.size + 3) = .fan true := by
  unfold cpNet; rw [replace_kind_new C.hD]; rfl

theorem get_old {q : Endpoint} (hq : q.node < g.size) :
    (cpNet g f x .lam).get q = imgB (cpBM g f x) (g.get q) := replace_get_old hq

theorem get_nA2 (i : Bool) : (cpNet g f x .lam).get (A2 (cpN g i)) = branch (g.size + 3) i := by
  unfold cpNet
  rw [replace_get_internal (m := branch (g.size + 3) i) (by simp [A2, cpN])]
  cases i <;> simp [lookupI, cpI, cpN, bi, A1, A2, branch]

theorem get_vB (b : Bool) : (cpNet g f x .lam).get (branch (g.size + 2) b) = A1 (cpN g b) := by
  unfold cpNet
  rw [replace_get_internal (m := A1 (cpN g b)) (by cases b <;> simp [A1, A2, branch])]
  cases b <;> simp [lookupI, cpI, cpN, bi, A1, A2, branch]

theorem get_wP : (cpNet g f x .lam).get (P (g.size + 3)) = imgB (cpBM g f x) (g.get (A2 x)) := by
  unfold cpNet
  exact replace_get_bm (by simp [P]) (by simp [lookupI, cpI, A1, A2, P])
    (by simp [revB, cpBM, A1, A2, P])

theorem img_branch (i : Bool) : imgB (cpBM g f x) (branch f i) = P (cpN g i) := by
  have hk := C.ok.keys_nodup
  cases i
  · exact imgB_of_mem hk (by simp [cpBM, branch, cpN, bi])
  · exact imgB_of_mem hk (by simp [cpBM, branch, cpN, bi])

theorem img_A1f : imgB (cpBM g f x) ⟨f, .aux1⟩ = P (cpN g false) :=
  imgB_of_mem C.ok.keys_nodup (by simp [cpBM, cpN, bi, A1])

theorem img_A2f : imgB (cpBM g f x) ⟨f, .aux2⟩ = P (cpN g true) :=
  imgB_of_mem C.ok.keys_nodup (by simp [cpBM, cpN, bi, A2])

theorem img_A1x : imgB (cpBM g f x) (A1 x) = P (g.size + 2) :=
  imgB_of_mem C.ok.keys_nodup (by simp [cpBM])

theorem img_out {y : Endpoint} (h1 : y.node ≠ f) (h2 : y.node ≠ x) : imgB (cpBM g f x) y = y :=
  imgB_out C.ok (by simp [h1, h2])

theorem wl_old {q : Endpoint} (hq : q.node < g.size) :
    wlabCL g wlab f x q = wlab q ++ extF g wlab f q := by
  unfold wlabCL; rw [if_pos hq]

theorem wl_wP : wlabCL g wlab f x (P (g.size + 3)) = wlab (A2 x) ++ extF g wlab f (A2 x) := by
  unfold wlabCL; rw [if_neg (by simp [P]), if_neg (by simp [P]), if_pos rfl]

theorem wl_nA2 (i : Bool) : wlabCL g wlab f x (A2 (cpN g i)) = [] := by
  unfold wlabCL; rw [if_neg (by simp [A2, cpN]), if_neg (by simp [A2, P]),
    if_neg (by simp [A2, P])]

theorem wl_vB (b : Bool) : wlabCL g wlab f x (branch (g.size + 2) b) = [] := by
  unfold wlabCL
  rw [if_neg (by rw [branch_node]; nomega), if_neg (by cases b <;> simp [branch, A1, A2, P]),
    if_neg (by cases b <;> simp [branch, A1, A2, P])]

theorem orig_v : origCp g orig f (g.size + 2) = orig f := by unfold origCp; simp
theorem orig_w : origCp g orig f (g.size + 3) = orig f := by unfold origCp; simp

theorem orig_old {i : NodeId} (hi : i < g.size) : origCp g orig f i = orig i := by
  unfold origCp; rw [if_neg (by nomega)]

/-- A port outside the pair does not face a principal port of the pair. -/
theorem get_ne_pair {q : Endpoint} (hq : g.Active q) (h1 : q.node ≠ f) (h2 : q.node ≠ x) :
    g.get q ≠ P f ∧ g.get q ≠ P x := by
  obtain ⟨-, hpu, hpv⟩ := C.pair
  constructor
  · intro h; have := C.wf.symm _ hq; rw [h, hpu] at this; rw [← this] at h2; exact h2 rfl
  · intro h; have := C.wf.symm _ hq; rw [h, hpv] at this; rw [← this] at h1; exact h1 rfl

/-- The image of an exit. -/
theorem R_get {q : Endpoint} (h1 : g.get q ≠ P f) (h2 : g.get q ≠ P x) (a : Label) (cs : LStks) :
    CLR g wlab f x (g.get q, a ++ wlab q, cs)
      (imgB (cpBM g f x) (g.get q), a ++ (wlab q ++ extF g wlab f q), cs) := by
  generalize hy : g.get q = y at h1 h2
  obtain ⟨n, p⟩ := y
  by_cases hnf : n = f
  · subst hnf
    cases p with
    | prin => exact absurd rfl h1
    | aux1 =>
      have e1 : extF g wlab n q = wlab (P n) := by
        unfold extF; rw [if_pos (Or.inl (by rw [hy]; rfl))]
      rw [e1, C.img_A1f, ← List.append_assoc]
      exact .entF (i := false)
    | aux2 =>
      have e1 : extF g wlab n q = wlab (P n) := by
        unfold extF; rw [if_pos (Or.inr (by rw [hy]; rfl))]
      rw [e1, C.img_A2f, ← List.append_assoc]
      exact .entF (i := true)
  have hext : extF g wlab f q = [] := by
    unfold extF; rw [if_neg]; rintro (h | h) <;> rw [hy] at h <;> simp [A1, A2] at h <;> exact hnf h.1
  rw [hext, List.append_nil]
  by_cases hnx : n = x
  · subst hnx
    cases p with
    | prin => exact absurd rfl h2
    | aux1 => rw [show (⟨n, .aux1⟩ : Endpoint) = A1 n from rfl, C.img_A1x]; exact .var
    | aux2 => exact .body
  · rw [C.img_out hnf hnx]; exact .out hnf hnx

/-- One hop from outside the pair. -/
theorem hop_out {e : Endpoint} {a : Label} {cs : LStks} {c₂ : Cfg} (he1 : e.node ≠ f)
    (he2 : e.node ≠ x) (hh : Hop g orig dp wlab (e, a, cs) c₂) :
    ∃ c₂', Hop (cpNet g f x .lam) (origCp g orig f) dp (wlabCL g wlab f x) (e, a, cs) c₂' ∧
      CLR g wlab f x c₂ c₂' := by
  have hl : e.node < g.size := by
    have := (Hop.kind_ok hh).2.1; exact lt_size_of_kind' C.wf this
  have hk := C.kind_out hl he1 he2
  have ho := C.orig_old (orig := orig) hl
  have hact : ∀ p, (g.kind e.node).hasPort p = true → g.Active ⟨e.node, p⟩ := fun p hp => ⟨hl, hp⟩
  have hR : ∀ p, (g.kind e.node).hasPort p = true → ∀ a' cs',
      CLR g wlab f x (g.get ⟨e.node, p⟩, a' ++ wlab ⟨e.node, p⟩, cs')
        ((cpNet g f x .lam).get ⟨e.node, p⟩, a' ++ wlabCL g wlab f x ⟨e.node, p⟩, cs') := by
    intro p hp a' cs'
    obtain ⟨n1, n2⟩ := C.get_ne_pair (hact p hp) he1 he2
    rw [C.get_old (q := ⟨e.node, p⟩) hl, C.wl_old (q := ⟨e.node, p⟩) hl]
    exact C.R_get n1 n2 a' cs'
  cases hh with
  | @fan_aux _ _ _ lvl b hk' he hn hz =>
    refine ⟨_, .fan_aux (by rw [hk]; exact hk') he (by rw [ho]; exact hn) (by rw [ho]; exact hz), ?_⟩
    rw [ho]; exact hR .prin (by rw [hk']; rfl) _ _
  | @fan_prin _ _ cs b hk' hp hd =>
    have h1 := Hop.fan_prin (g := cpNet g f x .lam) (orig := origCp g orig f) (dp := dp)
      (wlab := wlabCL g wlab f x) (e := e) (acc := a) (cs := cs) (b := b)
      (by rw [hk]; exact hk') hp hd
    rw [ho] at h1
    refine ⟨_, h1, ?_⟩
    have := hR (branch e.node b).port (by rw [hk']; cases b <;> rfl) a cs
    cases b <;> exact this
  | @sel_aux _ _ _ b hk' hp hn =>
    refine ⟨_, .sel_aux (by rw [hk]; exact hk') hp (by rw [ho]; exact hn), ?_⟩
    rw [ho]; exact hR .prin (by rw [hk']; rfl) _ _
  | @sel_prin _ _ cs b hk' hp hd =>
    have h1 := Hop.sel_prin (g := cpNet g f x .lam) (orig := origCp g orig f) (dp := dp)
      (wlab := wlabCL g wlab f x) (e := e) (acc := a) (cs := cs) (b := b)
      (by rw [hk]; exact hk') hp hd
    rw [ho] at h1
    exact ⟨_, h1, hR .aux1 (by rw [hk']; rfl) a cs⟩
  | wire_prin hk' hp =>
    exact ⟨_, .wire_prin (by rw [hk]; exact hk') hp, hR .aux1 (by rw [hk']; rfl) _ _⟩
  | wire_aux hk' hp =>
    exact ⟨_, .wire_aux (by rw [hk]; exact hk') hp, hR .prin (by rw [hk']; rfl) _ _⟩

/-- Hop chains, up to the term rule: either the end is related, or the chain crossed into `x`
through `f`. -/
theorem chain {bs : List (NodeId × LStks)} {u : LTerm}
    (Pterm : ∀ c c', CLR g wlab f x c c' → TermRB g orig dp wlab c.1 c.2.1 c.2.2 bs u →
      RB (cpNet g f x .lam) (origCp g orig f) dp (wlabCL g wlab f x) c'.1 c'.2.1 c'.2.2
        (bs.map (mapCL g x)) u)
    (Pcopy : ∀ (i : Bool) (a : Label) (cs : LStks), orig f ∉ cs.orig1 →
      TermRB g orig dp wlab (P x) (a ++ wlab (P f)) ((cs.fz (dp f)).push true (orig f, i)) bs u →
      RB (cpNet g f x .lam) (origCp g orig f) dp (wlabCL g wlab f x) (P (cpN g i))
        (a ++ wlab (P f)) cs (bs.map (mapCL g x)) u) :
    ∀ {c cT : Cfg}, Hops g orig dp wlab c cT → TermRB g orig dp wlab cT.1 cT.2.1 cT.2.2 bs u →
      ∀ {c'}, CLR g wlab f x c c' →
      RB (cpNet g f x .lam) (origCp g orig f) dp (wlabCL g wlab f x) c'.1 c'.2.1 c'.2.2
        (bs.map (mapCL g x)) u := by
  intro c cT hh ht
  induction hh using Relation.ReflTransGen.head_induction_on with
  | refl => intro c' hR; exact Pterm _ _ hR ht
  | @head c c₁ hh hrest ih =>
    intro c' hR
    cases hR with
    | out he1 he2 =>
      obtain ⟨c₂', hh', hR'⟩ := C.hop_out he1 he2 hh
      exact RB.of_hop hh' (ih hR')
    | @entF i a cs =>
      rcases Hop.fan_inv hh (by rw [branch_node]; exact C.hf) with ⟨b', he', hn, rfl⟩ | ⟨-, hp, -⟩
      · rw [branch_node] at he' hn
        have hb := branch_inj he'; subst hb
        rw [branch_node, C.pair.pu] at hrest
        have hT := Hops.eq_of_term hrest (Or.inl C.hx)
        subst hT
        exact Pcopy _ a cs (hn.1 rfl) ht
      · exact absurd hp (branch_port_ne_prin _ _)
    | var => exact absurd C.hx (Hop.kind_ok hh).2.2.1
    | body => exact absurd C.hx (Hop.kind_ok hh).2.2.1

theorem bsok_cons {o : Nat} {x l : NodeId} {S : LStks} {bs : List (NodeId × LStks)}
    (hok : BsOK g o x bs) (hl : l < g.size) (hx : l ≠ x) : BsOK g o x ((l, S) :: bs) := by
  intro p hp
  simp only [List.mem_cons] at hp
  rcases hp with rfl | hp
  · exact ⟨hl, fun h => absurd h hx⟩
  · exact hok p hp

/-- **The simulation.** -/
theorem sim (hdf : dp f = true) (hdx : dp x = true) (hdn : ∀ i, dp (cpN g i) = true)
    (hdv : dp (g.size + 2) = true) (hdw : dp (g.size + 3) = true) :
    ∀ (u : LTerm) {c c' : Cfg} {bs : List (NodeId × LStks)}, CLR g wlab f x c c' →
      BsOK g (orig f) x bs → RB g orig dp wlab c.1 c.2.1 c.2.2 bs u →
      RB (cpNet g f x .lam) (origCp g orig f) dp (wlabCL g wlab f x) c'.1 c'.2.1 c'.2.2
        (bs.map (mapCL g x)) u := by
  have hlam : g.kind x ≠ .app := by rw [C.hx]; simp
  have hA2x : g.get (A2 x) ≠ P f ∧ g.get (A2 x) ≠ P x := by
    obtain ⟨-, hpu, hpv⟩ := C.pair
    have ha : g.Active (A2 x) := ⟨C.x_lt, by simp [A2, C.hx, Kind.hasPort]⟩
    constructor
    · intro h; have := C.wf.symm _ ha; rw [h, hpu] at this; simp [A2, P] at this
    · intro h; have := C.wf.symm _ ha; rw [h, hpv] at this; simp [A2, P] at this
  -- the image of a sub-readback through port `q` of an outside term node
  have sub : ∀ {e : Endpoint} {k : Kind} (p : Port), g.kind e.node = k → k.hasPort p = true →
      e.node ≠ f → e.node ≠ x → ∀ S,
      CLR g wlab f x (g.get ⟨e.node, p⟩, wlab ⟨e.node, p⟩, S)
        ((cpNet g f x .lam).get ⟨e.node, p⟩, wlabCL g wlab f x ⟨e.node, p⟩, S) := by
    intro e k p hk hp he1 he2 S
    have hl : e.node < g.size := lt_size_of_kind' C.wf (by rw [hk]; rintro rfl; simp [Kind.hasPort] at hp)
    obtain ⟨n1, n2⟩ := C.get_ne_pair (q := ⟨e.node, p⟩) ⟨hl, by rw [hk]; exact hp⟩ he1 he2
    rw [C.get_old (q := ⟨e.node, p⟩) hl, C.wl_old (q := ⟨e.node, p⟩) hl]
    simpa using C.R_get n1 n2 [] S
  intro u
  induction u with
  | var l n =>
    intro c c' bs hR hok h
    obtain ⟨e', acc', cs', hh, ht⟩ := RB.iff_hops.mp h
    refine C.chain (cT := (e', acc', cs')) ?_ ?_ hh ht hR
    · intro c c' hR ht
      cases hR with
      | @out e a cs he1 he2 =>
        simp only at ht ⊢
        cases ht with
        | lam_var hk hp hl hlx =>
          have hlt := lt_size_of_kind' C.wf (by rw [hk]; simp)
          have hm : ∀ p, p.1 ≠ x → mapCL g x p = p := fun p h => mapCL_of_ne h
          have hfst : ∀ p, (mapCL g x p).1 = e.node → p.1 = e.node := fun p h => mapCL_fst hlt h
          exact .lam_var (by rw [C.kind_out hlt he1 he2]; exact hk) hp
            (by rw [lookupBinder_map hm hfst he2]; exact hl)
            (fun hd => by rw [lookupExactL_map hm hfst he2]; exact hlx hd)
      | entF => exact absurd (TermRB.kind_term ht) (by simp only [branch_node, C.hf]; simp)
      | @var a cs =>
        simp only at ht ⊢
        cases ht with
        | lam_var hk hp hl hlx =>
          have hx' := hlx hdx
          obtain ⟨p, hpm, hp1, hp2⟩ := lookupExactL_found hx'
          obtain ⟨C₀, b, hC⟩ := (hok p hpm).2 hp1
          rw [hp2] at hC; subst hC
          have hl0 := lookupBinder_exact hl hx'
          rw [← C.orig_v (orig := orig)]
          refine RB.fan_prin C.kind_v rfl hdv ?_
          rw [show (P (g.size + 2)).node = g.size + 2 from rfl, C.get_vB, C.wl_vB, List.append_nil]
          refine .lam_var (C.kind_n b) rfl ?_ (fun _ => by
            show lookupExactL (cpN g b) C₀ _ 0 = _
            rw [lookupExactL_mapCL hok]; exact hx')
          show lookupBinder (cpN g b) _ _ = _
          unfold lookupBinder; rw [lookupExact_mapCL hok]
          rw [show (A1 x).node = x from rfl] at hl0; rw [hl0]
      | body => simp only at ht; cases ht with
        | lam_var _ hp => cases hp
    · intro i a cs hn ht
      cases ht with
      | lam_var _ hp => cases hp
  | lam l b ih =>
    intro c c' bs hR hok h
    obtain ⟨e', acc', cs', hh, ht⟩ := RB.iff_hops.mp h
    refine C.chain (cT := (e', acc', cs')) ?_ ?_ hh ht hR
    · intro c c' hR ht
      cases hR with
      | @out e a cs he1 he2 =>
        simp only at ht ⊢
        cases ht with
        | lam_prin hk hp hb =>
          have hlt := lt_size_of_kind' C.wf (by rw [hk]; simp)
          refine .lam_prin (by rw [C.kind_out hlt he1 he2]; exact hk) hp ?_
          have := ih (sub .aux2 hk rfl he1 he2 (cs.fz (dp e.node)))
            (C.bsok_cons hok hlt he2) hb
          simpa [A2, mapCL_of_ne (g := g) (p := (e.node, cs.fz (dp e.node))) he2] using this
      | entF => exact absurd (TermRB.kind_term ht) (by simp only [branch_node, C.hf]; simp)
      | var => simp only at ht; cases ht with
        | lam_prin _ hp => cases hp
      | body => simp only at ht; cases ht with
        | lam_prin _ hp => cases hp
    · intro i a cs hn ht
      cases ht with
      | lam_prin hk hp hb =>
        simp only [show (P x).node = x from rfl, hdf, hdx, LStks.fz_true] at hb
        refine .lam_prin (C.kind_n i) rfl ?_
        rw [show (P (cpN g i)).node = cpN g i from rfl, hdn, LStks.fz_true, C.get_nA2, C.wl_nA2]
        refine .fan_aux (by rw [branch_node]; exact C.kind_w) (by rw [branch_node]) (fun _ => by
          rw [branch_node, C.orig_w]; exact hn) (fun h => by cases h) ?_
        rw [branch_node, C.get_wP, C.orig_w, hdw, LStks.fz_true, LStks.note_or_true,
          List.nil_append, C.wl_wP]
        have hok' : BsOK g (orig f) x ((x, cs.push true (orig f, i)) :: bs) := by
          intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact ⟨C.x_lt, fun _ => ⟨cs, i, rfl⟩⟩
          · exact hok p hp
        have := ih (c := (g.get (A2 x), [] ++ wlab (A2 x), cs.push true (orig f, i)))
          (C.R_get hA2x.1 hA2x.2 [] _) hok' (by simpa using hb)
        simpa [mapCL_push] using this
  | app l f₁ a₁ ihf iha =>
    intro c c' bs hR hok h
    obtain ⟨e', acc', cs', hh, ht⟩ := RB.iff_hops.mp h
    refine C.chain (cT := (e', acc', cs')) ?_ ?_ hh ht hR
    · intro c c' hR ht
      cases hR with
      | @out e a cs he1 he2 =>
        simp only at ht ⊢
        cases ht with
        | app hk hp hf ha =>
          have hlt := lt_size_of_kind' C.wf (by rw [hk]; simp)
          exact .app (by rw [C.kind_out hlt he1 he2]; exact hk) hp
            (ihf (sub .prin hk rfl he1 he2 _) hok hf) (iha (sub .aux2 hk rfl he1 he2 _) hok ha)
      | entF => exact absurd (TermRB.kind_term ht) (by simp only [branch_node, C.hf]; simp)
      | var => simp only at ht; cases ht with
        | app hk => exact absurd hk hlam
      | body => simp only at ht; cases ht with
        | app hk => exact absurd hk hlam
    · intro i a cs hn ht
      cases ht with
      | app hk => exact absurd hk hlam

/-- **`Δ¹ ⋈ λ` preserves the readback.** -/
theorem stepCopyLam_RB {u : LTerm} (hdf : dp f = true) (hdx : dp x = true)
    (hdn : ∀ i, dp (cpN g i) = true) (hdv : dp (g.size + 2) = true) (hdw : dp (g.size + 3) = true)
    (hrb : RB g orig dp wlab (g.get (P 0)) (wlab (P 0)) {} [] u) :
    RB (g.stepCopy f x) (origCp g orig f) dp (wlabCL g wlab f x) ((g.stepCopy f x).get (P 0))
      (wlabCL g wlab f x (P 0)) {} [] u := by
  rw [stepCopy_eq C.hx]
  have h0 : 0 < g.size := by have := C.wf.root_pos; nomega
  have hf0 := (nd_of_kind C.wf C.hf (by simp)).2
  have hx0 := (nd_of_kind C.wf C.hx (by simp)).2
  have hP0 : g.Active (P 0) := ⟨h0, by simp [P, C.wf.root_kind, Kind.hasPort]⟩
  obtain ⟨n1, n2⟩ := C.get_ne_pair hP0 (Ne.symm hf0) (Ne.symm hx0)
  have := C.sim hdf hdx hdn hdv hdw u (C.R_get n1 n2 [] {}) (bs := [])
    (fun p hp => by simp at hp) (by simpa using hrb)
  rw [C.get_old (q := P 0) h0, C.wl_old (q := P 0) h0]
  simpa using this

end CLCtx

end Net
end SL2
end LambdaEval
