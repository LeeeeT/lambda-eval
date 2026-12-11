import LambdaEval.Proofs.SL2.SimCopyApp

/-!
# Readback Through a Selector Copy

`S_b` `s` meets a depth-1 `λ` or `@` `x`. The step makes one copy `n = size` of `x` and selectors
`S_b` at `size + 1` (variable / result side) and `size + 2` (body / argument side), with the origin
of `s`. The proofs follow `SimCopy` and `SimCopyApp` with a single copy and a fixed branch:

- `λ`: a crossing `s.aux → x.prin` (push `(o, b)`, snapshot `(x, S·(o,b))`) becomes `n.prin`
  (snapshot `(n, S)`) and `(size+2).aux` (push `(o, b)`); binder entries `(x, C·(o,b))` become
  `(n, C)`; an occurrence of `x` pops `(o, b)` at `size+1` and looks up `n`.
- `@`: a read of `x` pops `(o, b)` at `s.prin`; the new read pops it at `size+1`, reads the
  function from `s`'s old kept port and the argument through `size+2`, which pushes `(o, b)` back.
-/

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace LambdaEval
namespace SL2
namespace Net

open EAL1 (Label LTerm)

local macro "nomega" : tactic => `(tactic| ((try simp only [LambdaEval.SL2.NodeId] at *); omega))

variable {g : Net} {orig : NodeId → Nat} {dp : NodeId → Bool} {wlab : Endpoint → Label}

def scpI (g : Net) : List (Endpoint × Endpoint) :=
  [(A1 g.size, A1 (g.size+1)), (A2 g.size, A1 (g.size+2))]

def scpBM (g : Net) (s x : NodeId) : List (Endpoint × Endpoint) :=
  [(A1 s, P g.size), (A1 x, P (g.size+1)), (A2 x, P (g.size+2))]

def scpNet (g : Net) (s x : NodeId) (k : Kind) (b : Bool) : Net :=
  g.replace [s, x] [k, .sel b, .sel b] (scpI g) (scpBM g s x)

theorem stepSelCopy_eq {s x : NodeId} {k : Kind} {b : Bool} (hx : g.kind x = k) :
    g.stepSelCopy s x b = scpNet g s x k b := by
  unfold stepSelCopy scpNet; rw [hx]; rfl

def origSCp (g : Net) (orig : NodeId → Nat) (s : NodeId) (i : NodeId) : Nat :=
  if i = g.size + 1 ∨ i = g.size + 2 then orig s else orig i

/-- Binder entries of `x` move to the copy, dropping their top entry. -/
def mapSC (n x : NodeId) (p : NodeId × LStks) : NodeId × LStks :=
  if p.1 = x then
    match p.2.s1 with
    | _ :: r => (n, { p.2 with s1 := r })
    | [] => p
  else p

def BsOKs (g : Net) (o : Nat) (b : Bool) (x : NodeId) (bs : List (NodeId × LStks)) : Prop :=
  ∀ p ∈ bs, p.1 < g.size ∧ (p.1 = x → ∃ C : LStks, p.2 = C.push true (o, b))

theorem mapSC_of_ne {n x : NodeId} {p : NodeId × LStks} (h : p.1 ≠ x) : mapSC n x p = p := by
  unfold mapSC; rw [if_neg h]

theorem mapSC_fst {x l : NodeId} (hl : l < g.size) {p : NodeId × LStks}
    (h : (mapSC g.size x p).1 = l) : p.1 = l := by
  unfold mapSC at h
  split at h
  · split at h
    · simp only at h; nomega
    · exact h
  · exact h

theorem mapSC_push {n x : NodeId} (C : LStks) (y : Ent) : mapSC n x (x, C.push true y) = (n, C) := by
  unfold mapSC; simp [LStks.push]

theorem lookupExactL_mapSC {x : NodeId} {o : Nat} {b : Bool} {C : LStks} :
    ∀ {bs : List (NodeId × LStks)} {i : Nat}, BsOKs g o b x bs →
      lookupExactL g.size C (bs.map (mapSC g.size x)) i = lookupExactL x (C.push true (o, b)) bs i
  | [], _, _ => rfl
  | p :: rest, i, hok => by
    simp only [List.map_cons]
    have hrest : BsOKs g o b x rest := fun q hq => hok q (List.mem_cons_of_mem _ hq)
    obtain ⟨hpl, hpx⟩ := hok p (List.mem_cons_self ..)
    unfold lookupExactL
    have key : ((mapSC g.size x p).1 = g.size ∧ (mapSC g.size x p).2 = C) ↔
        (p.1 = x ∧ p.2 = C.push true (o, b)) := by
      by_cases hp : p.1 = x
      · obtain ⟨C', hC'⟩ := hpx hp
        obtain ⟨p1, p2⟩ := p
        simp only at hp hC'; subst hp hC'
        rw [mapSC_push]
        simp only [true_and]
        constructor
        · rintro rfl; rfl
        · intro h; exact (LStks.push_inj h).1
      · rw [mapSC_of_ne hp]
        constructor
        · rintro ⟨h1, -⟩; nomega
        · rintro ⟨h1, -⟩; exact absurd h1 hp
    by_cases h : p.1 = x ∧ p.2 = C.push true (o, b)
    · rw [if_pos (key.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (key.mp h')), if_neg h]
      exact lookupExactL_mapSC hrest

theorem lookupExact_mapSC {x : NodeId} {o : Nat} {b : Bool} {C : LStks} :
    ∀ {bs : List (NodeId × LStks)} {i : Nat}, BsOKs g o b x bs →
      lookupExact g.size C.bools.strip (stripBs (bs.map (mapSC g.size x))) i =
        lookupExact x (C.push true (o, b)).bools.strip (stripBs bs) i
  | [], _, _ => rfl
  | p :: rest, i, hok => by
    have hrest : BsOKs g o b x rest := fun q hq => hok q (List.mem_cons_of_mem _ hq)
    obtain ⟨hpl, hpx⟩ := hok p (List.mem_cons_self ..)
    simp only [stripBs, List.map_cons]
    unfold lookupExact
    have key : ((mapSC g.size x p).1 = g.size ∧
          (mapSC g.size x p).2.bools.strip = C.bools.strip) ↔
        (p.1 = x ∧ p.2.bools.strip = (C.push true (o, b)).bools.strip) := by
      by_cases hp : p.1 = x
      · obtain ⟨C', hC'⟩ := hpx hp
        obtain ⟨p1, p2⟩ := p
        simp only at hp hC'; subst hp hC'
        rw [mapSC_push]
        simp only [true_and, LStks.strip_push_iff]
      · rw [mapSC_of_ne hp]
        constructor
        · rintro ⟨h1, -⟩; nomega
        · rintro ⟨h1, -⟩; exact absurd h1 hp
    by_cases h : p.1 = x ∧ p.2.bools.strip = (C.push true (o, b)).bools.strip
    · rw [if_pos (key.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (key.mp h')), if_neg h]
      have := lookupExact_mapSC (C := C) (i := i + 1) hrest
      simpa [stripBs, List.map_map] using this

/-- A readback entering a selector at its principal port pops it. -/
theorem RB.inv_sel_prin {s : NodeId} {b : Bool} {acc : Label} {cs : LStks} {bs u}
    (h : RB g orig dp wlab (P s) acc cs bs u) (hs : g.kind s = .sel b) :
    ∃ T₀, cs = T₀.push true (orig s, b) ∧
      RB g orig dp wlab (g.get (A1 s)) (acc ++ wlab (A1 s)) T₀ bs u := by
  generalize he : P s = e at h
  cases h with
  | lam_prin hk => subst he; rw [show (P s).node = s from rfl, hs] at hk; cases hk
  | lam_var hk => subst he; rw [show (P s).node = s from rfl, hs] at hk; cases hk
  | app hk => subst he; rw [show (P s).node = s from rfl, hs] at hk; cases hk
  | fan_aux hk => subst he; rw [show (P s).node = s from rfl, hs] at hk; cases hk
  | fan_prin hk => subst he; rw [show (P s).node = s from rfl, hs] at hk; cases hk
  | sel_aux _ hp => subst he; cases hp
  | sel_prin hk _ _ h' =>
    subst he; rw [show (P s).node = s from rfl, hs] at hk; cases hk; exact ⟨_, rfl, h'⟩
  | wire_prin hk => subst he; rw [show (P s).node = s from rfl, hs] at hk; cases hk
  | wire_aux hk => subst he; rw [show (P s).node = s from rfl, hs] at hk; cases hk

structure SXCtx (g : Net) (s x : NodeId) (b : Bool) (k : Kind) : Prop where
  wf : g.WellFormed
  hs : g.kind s = .sel b
  hx : g.kind x = k
  hk : k = .lam ∨ k = .app
  pair : g.PairHyp s x

namespace SXCtx

variable {s x : NodeId} {b : Bool} {k : Kind} (C : SXCtx g s x b k)
include C

theorem s_lt : s < g.size := (nd_of_kind C.wf C.hs (by simp)).1
theorem x_lt : x < g.size :=
  (nd_of_kind C.wf C.hx (by rcases C.hk with rfl | rfl <;> simp)).1

theorem ok : ReplaceOK g [s, x] [k, .sel b, .sel b] (scpI g) (scpBM g s x) := by
  obtain ⟨hne, hpr, hpr'⟩ := C.pair
  have hne' := Ne.symm hne
  obtain ⟨hsl, hs0⟩ := nd_of_kind C.wf C.hs (by simp)
  have hs := C.hs
  rcases C.hk with rfl | rfl <;>
    obtain ⟨hxl, hx0⟩ := nd_of_kind C.wf C.hx (by simp) <;> have hx := C.hx <;>
    unfold scpI scpBM <;> replace_ok

theorem hD : ∀ d ∈ [s, x], d < g.size := by simp [C.s_lt, C.x_lt]

theorem kind_out {i : NodeId} (hi : i < g.size) (h1 : i ≠ s) (h2 : i ≠ x) :
    (scpNet g s x k b).kind i = g.kind i := by
  unfold scpNet
  rw [replace_kind, if_neg (by simp [h1, h2]), if_neg (by nomega)]

theorem kind_n : (scpNet g s x k b).kind g.size = k := by
  unfold scpNet; rw [← Nat.add_zero g.size, replace_kind_new C.hD]; rfl

theorem kind_v : (scpNet g s x k b).kind (g.size + 1) = .sel b := by
  unfold scpNet; rw [replace_kind_new C.hD]; rfl

theorem kind_w : (scpNet g s x k b).kind (g.size + 2) = .sel b := by
  unfold scpNet; rw [replace_kind_new C.hD]; rfl

theorem get_old {q : Endpoint} (hq : q.node < g.size) :
    (scpNet g s x k b).get q = imgB (scpBM g s x) (g.get q) := replace_get_old hq

theorem get_nP : (scpNet g s x k b).get (P g.size) = imgB (scpBM g s x) (g.get (A1 s)) := by
  unfold scpNet
  exact replace_get_bm (by simp [P]) (by simp [lookupI, scpI, A1, A2, P])
    (by simp [revB, scpBM, A1, A2, P])

theorem get_nA2 : (scpNet g s x k b).get (A2 g.size) = A1 (g.size + 2) := by
  unfold scpNet
  rw [replace_get_internal (m := A1 (g.size + 2)) (by simp [A2])]
  simp [lookupI, scpI, A1, A2]

theorem get_vA : (scpNet g s x k b).get (A1 (g.size + 1)) = A1 g.size := by
  unfold scpNet
  rw [replace_get_internal (m := A1 g.size) (by simp [A1])]
  simp [lookupI, scpI, A1, A2]

theorem get_wP : (scpNet g s x k b).get (P (g.size + 2)) = imgB (scpBM g s x) (g.get (A2 x)) := by
  unfold scpNet
  exact replace_get_bm (by simp [P]) (by simp [lookupI, scpI, A1, A2, P])
    (by simp [revB, scpBM, A1, A2, P])

theorem img_A1s : imgB (scpBM g s x) (A1 s) = P g.size :=
  imgB_of_mem C.ok.keys_nodup (by simp [scpBM])

theorem img_A1x : imgB (scpBM g s x) (A1 x) = P (g.size + 1) :=
  imgB_of_mem C.ok.keys_nodup (by simp [scpBM])

theorem img_out {y : Endpoint} (h1 : y.node ≠ s) (h2 : y.node ≠ x) : imgB (scpBM g s x) y = y :=
  imgB_out C.ok (by simp [h1, h2])

theorem orig_v : origSCp g orig s (g.size + 1) = orig s := by unfold origSCp; simp
theorem orig_w : origSCp g orig s (g.size + 2) = orig s := by unfold origSCp; simp

theorem orig_old {i : NodeId} (hi : i < g.size) : origSCp g orig s i = orig i := by
  unfold origSCp; rw [if_neg (by nomega)]

theorem get_ne_pair {q : Endpoint} (hq : g.Active q) (h1 : q.node ≠ s) (h2 : q.node ≠ x) :
    g.get q ≠ P s ∧ g.get q ≠ P x := by
  obtain ⟨-, hpu, hpv⟩ := C.pair
  constructor
  · intro h; have := C.wf.symm _ hq; rw [h, hpu] at this; rw [← this] at h2; exact h2 rfl
  · intro h; have := C.wf.symm _ hq; rw [h, hpv] at this; rw [← this] at h1; exact h1 rfl

theorem A2x_ne : g.get (A2 x) ≠ P s ∧ g.get (A2 x) ≠ P x := by
  obtain ⟨-, hpu, hpv⟩ := C.pair
  have ha : g.Active (A2 x) := ⟨C.x_lt, by
    rcases C.hk with h | h <;> simp [A2, C.hx, h, Kind.hasPort]⟩
  constructor
  · intro h; have := C.wf.symm _ ha; rw [h, hpu] at this; simp [A2, P] at this
  · intro h; have := C.wf.symm _ ha; rw [h, hpv] at this; simp [A2, P] at this

theorem A1s_ne : g.get (A1 s) ≠ P s ∧ g.get (A1 s) ≠ P x := by
  obtain ⟨-, hpu, hpv⟩ := C.pair
  have ha : g.Active (A1 s) := ⟨C.s_lt, by simp [A1, C.hs, Kind.hasPort]⟩
  constructor
  · intro h; have := C.wf.symm _ ha; rw [h, hpu] at this; simp [A1, P] at this
  · intro h; have := C.wf.symm _ ha; rw [h, hpv] at this; simp [A1, P] at this

end SXCtx

/-! ## `S_b ⋈ λ` -/

def extS (g : Net) (wlab : Endpoint → Label) (s : NodeId) (q : Endpoint) : Label :=
  if g.get q = A1 s then wlab (P s) else []

def wlabSL (g : Net) (wlab : Endpoint → Label) (s x : NodeId) (e : Endpoint) : Label :=
  if e.node < g.size then wlab e ++ extS g wlab s e
  else if e = P (g.size + 2) then wlab (A2 x) ++ extS g wlab s (A2 x)
  else []

inductive SLR (g : Net) (wlab : Endpoint → Label) (s x : NodeId) : Cfg → Cfg → Prop
  | out {e a cs} : e.node ≠ s → e.node ≠ x → SLR g wlab s x (e, a, cs) (e, a, cs)
  | ent {a cs} : SLR g wlab s x (A1 s, a, cs) (P g.size, a ++ wlab (P s), cs)
  | var {a cs} : SLR g wlab s x (A1 x, a, cs) (P (g.size + 1), a, cs)
  | body {a cs c'} : SLR g wlab s x (A2 x, a, cs) c'
  | junk {a cs c'} : SLR g wlab s x (A2 s, a, cs) c'

namespace SXCtx

variable {s x : NodeId} {b : Bool} (C : SXCtx g s x b .lam)
include C

theorem wl_old {q : Endpoint} (hq : q.node < g.size) :
    wlabSL g wlab s x q = wlab q ++ extS g wlab s q := by
  unfold wlabSL; rw [if_pos hq]

theorem wl_wP : wlabSL g wlab s x (P (g.size + 2)) = wlab (A2 x) ++ extS g wlab s (A2 x) := by
  unfold wlabSL; simp [P]

theorem wl_nA2 : wlabSL g wlab s x (A2 g.size) = [] := by unfold wlabSL; simp [A2, P]

theorem wl_vA : wlabSL g wlab s x (A1 (g.size + 1)) = [] := by unfold wlabSL; simp [A1, P]

theorem L_get {q : Endpoint} (h1 : g.get q ≠ P s) (h2 : g.get q ≠ P x) (a : Label) (cs : LStks) :
    SLR g wlab s x (g.get q, a ++ wlab q, cs)
      (imgB (scpBM g s x) (g.get q), a ++ (wlab q ++ extS g wlab s q), cs) := by
  generalize hy : g.get q = y at h1 h2
  obtain ⟨n, p⟩ := y
  by_cases hns : n = s
  · subst hns
    cases p with
    | prin => exact absurd rfl h1
    | aux1 =>
      have e1 : extS g wlab n q = wlab (P n) := by unfold extS; rw [if_pos (by rw [hy]; rfl)]
      rw [e1, show (⟨n, .aux1⟩ : Endpoint) = A1 n from rfl, C.img_A1s, ← List.append_assoc]
      exact .ent
    | aux2 => exact .junk
  have hext : extS g wlab s q = [] := by
    unfold extS; rw [if_neg]; intro h; rw [hy] at h; simp [A1] at h; exact hns h.1
  rw [hext, List.append_nil]
  by_cases hnx : n = x
  · subst hnx
    cases p with
    | prin => exact absurd rfl h2
    | aux1 => rw [show (⟨n, .aux1⟩ : Endpoint) = A1 n from rfl, C.img_A1x]; exact .var
    | aux2 => exact .body
  · rw [C.img_out hns hnx]; exact .out hns hnx

theorem L_hop_out {e : Endpoint} {a : Label} {cs : LStks} {c₂ : Cfg} (he1 : e.node ≠ s)
    (he2 : e.node ≠ x) (hh : Hop g orig dp wlab (e, a, cs) c₂) :
    ∃ c₂', Hop (scpNet g s x .lam b) (origSCp g orig s) dp (wlabSL g wlab s x) (e, a, cs) c₂' ∧
      SLR g wlab s x c₂ c₂' := by
  have hl : e.node < g.size := by
    have := (Hop.kind_ok hh).2.1; exact lt_size_of_kind' C.wf this
  have hk := C.kind_out hl he1 he2
  have ho := C.orig_old (orig := orig) hl
  have hR : ∀ p, (g.kind e.node).hasPort p = true → ∀ a' cs',
      SLR g wlab s x (g.get ⟨e.node, p⟩, a' ++ wlab ⟨e.node, p⟩, cs')
        ((scpNet g s x .lam b).get ⟨e.node, p⟩, a' ++ wlabSL g wlab s x ⟨e.node, p⟩, cs') := by
    intro p hp a' cs'
    obtain ⟨n1, n2⟩ := C.get_ne_pair (q := ⟨e.node, p⟩) ⟨hl, hp⟩ he1 he2
    rw [C.get_old (q := ⟨e.node, p⟩) hl, C.wl_old (q := ⟨e.node, p⟩) hl]
    exact C.L_get n1 n2 a' cs'
  cases hh with
  | @fan_aux _ _ _ lvl b' hk' he hn hz =>
    refine ⟨_, .fan_aux (by rw [hk]; exact hk') he (by rw [ho]; exact hn) (by rw [ho]; exact hz), ?_⟩
    rw [ho]; exact hR .prin (by rw [hk']; rfl) _ _
  | @fan_prin _ _ cs b' hk' hp hd =>
    have h1 := Hop.fan_prin (g := scpNet g s x .lam b) (orig := origSCp g orig s) (dp := dp)
      (wlab := wlabSL g wlab s x) (e := e) (acc := a) (cs := cs) (b := b')
      (by rw [hk]; exact hk') hp hd
    rw [ho] at h1
    refine ⟨_, h1, ?_⟩
    have := hR (branch e.node b').port (by rw [hk']; cases b' <;> rfl) a cs
    cases b' <;> exact this
  | @sel_aux _ _ _ b' hk' hp hn =>
    refine ⟨_, .sel_aux (by rw [hk]; exact hk') hp (by rw [ho]; exact hn), ?_⟩
    rw [ho]; exact hR .prin (by rw [hk']; rfl) _ _
  | @sel_prin _ _ cs b' hk' hp hd =>
    have h1 := Hop.sel_prin (g := scpNet g s x .lam b) (orig := origSCp g orig s) (dp := dp)
      (wlab := wlabSL g wlab s x) (e := e) (acc := a) (cs := cs) (b := b')
      (by rw [hk]; exact hk') hp hd
    rw [ho] at h1
    exact ⟨_, h1, hR .aux1 (by rw [hk']; rfl) a cs⟩
  | wire_prin hk' hp =>
    exact ⟨_, .wire_prin (by rw [hk]; exact hk') hp, hR .aux1 (by rw [hk']; rfl) _ _⟩
  | wire_aux hk' hp =>
    exact ⟨_, .wire_aux (by rw [hk]; exact hk') hp, hR .prin (by rw [hk']; rfl) _ _⟩

theorem L_chain {bs : List (NodeId × LStks)} {u : LTerm}
    (Pterm : ∀ c c', SLR g wlab s x c c' → TermRB g orig dp wlab c.1 c.2.1 c.2.2 bs u →
      RB (scpNet g s x .lam b) (origSCp g orig s) dp (wlabSL g wlab s x) c'.1 c'.2.1 c'.2.2
        (bs.map (mapSC g.size x)) u)
    (Pcopy : ∀ (a : Label) (cs : LStks), orig s ∉ cs.orig1 →
      TermRB g orig dp wlab (P x) (a ++ wlab (P s)) ((cs.fz (dp s)).push true (orig s, b)) bs u →
      RB (scpNet g s x .lam b) (origSCp g orig s) dp (wlabSL g wlab s x) (P g.size)
        (a ++ wlab (P s)) cs (bs.map (mapSC g.size x)) u) :
    ∀ {c cT : Cfg}, Hops g orig dp wlab c cT → TermRB g orig dp wlab cT.1 cT.2.1 cT.2.2 bs u →
      ∀ {c'}, SLR g wlab s x c c' →
      RB (scpNet g s x .lam b) (origSCp g orig s) dp (wlabSL g wlab s x) c'.1 c'.2.1 c'.2.2
        (bs.map (mapSC g.size x)) u := by
  intro c cT hh ht
  induction hh using Relation.ReflTransGen.head_induction_on with
  | refl => intro c' hR; exact Pterm _ _ hR ht
  | @head c c₁ hh hrest ih =>
    intro c' hR
    cases hR with
    | out he1 he2 =>
      obtain ⟨c₂', hh', hR'⟩ := C.L_hop_out he1 he2 hh
      exact RB.of_hop hh' (ih hR')
    | @ent a cs =>
      rcases Hop.sel_inv hh C.hs with ⟨-, hn, rfl⟩ | ⟨hp, -⟩
      · rw [show (A1 s).node = s from rfl, C.pair.pu] at hrest
        have hT := Hops.eq_of_term hrest (Or.inl C.hx)
        subst hT
        exact Pcopy a cs hn ht
      · cases hp
    | var => exact absurd C.hx (Hop.kind_ok hh).2.2.1
    | body => exact absurd C.hx (Hop.kind_ok hh).2.2.1
    | junk =>
      rcases Hop.sel_inv hh C.hs with ⟨hp, -⟩ | ⟨hp, -⟩ <;> cases hp

theorem L_bsok_cons {o : Nat} {l : NodeId} {S : LStks} {bs : List (NodeId × LStks)}
    (hok : BsOKs g o b x bs) (hl : l < g.size) (hx : l ≠ x) : BsOKs g o b x ((l, S) :: bs) := by
  intro p hp
  simp only [List.mem_cons] at hp
  rcases hp with rfl | hp
  · exact ⟨hl, fun h => absurd h hx⟩
  · exact hok p hp

theorem L_sim (hds : dp s = true) (hdx : dp x = true) (hdn : dp g.size = true)
    (hdv : dp (g.size + 1) = true) (hdw : dp (g.size + 2) = true) :
    ∀ (u : LTerm) {c c' : Cfg} {bs : List (NodeId × LStks)}, SLR g wlab s x c c' →
      BsOKs g (orig s) b x bs → RB g orig dp wlab c.1 c.2.1 c.2.2 bs u →
      RB (scpNet g s x .lam b) (origSCp g orig s) dp (wlabSL g wlab s x) c'.1 c'.2.1 c'.2.2
        (bs.map (mapSC g.size x)) u := by
  have hlam : g.kind x ≠ .app := by rw [C.hx]; simp
  have sub : ∀ {e : Endpoint} {k : Kind} (p : Port), g.kind e.node = k → k.hasPort p = true →
      e.node ≠ s → e.node ≠ x → ∀ S,
      SLR g wlab s x (g.get ⟨e.node, p⟩, wlab ⟨e.node, p⟩, S)
        ((scpNet g s x .lam b).get ⟨e.node, p⟩, wlabSL g wlab s x ⟨e.node, p⟩, S) := by
    intro e k p hk hp he1 he2 S
    have hl : e.node < g.size := lt_size_of_kind' C.wf (by rw [hk]; rintro rfl; simp [Kind.hasPort] at hp)
    obtain ⟨n1, n2⟩ := C.get_ne_pair (q := ⟨e.node, p⟩) ⟨hl, by rw [hk]; exact hp⟩ he1 he2
    rw [C.get_old (q := ⟨e.node, p⟩) hl, C.wl_old (q := ⟨e.node, p⟩) hl]
    simpa using C.L_get n1 n2 [] S
  intro u
  induction u with
  | var l n =>
    intro c c' bs hR hok h
    obtain ⟨e', acc', cs', hh, ht⟩ := RB.iff_hops.mp h
    refine C.L_chain (cT := (e', acc', cs')) ?_ ?_ hh ht hR
    · intro c c' hR ht
      cases hR with
      | @out e a cs he1 he2 =>
        simp only at ht ⊢
        cases ht with
        | lam_var hk hp hl hlx =>
          have hlt := lt_size_of_kind' C.wf (by rw [hk]; simp)
          have hm : ∀ p, p.1 ≠ x → mapSC g.size x p = p := fun p h => mapSC_of_ne h
          have hfst : ∀ p, (mapSC g.size x p).1 = e.node → p.1 = e.node :=
            fun p h => mapSC_fst hlt h
          exact .lam_var (by rw [C.kind_out hlt he1 he2]; exact hk) hp
            (by rw [lookupBinder_map hm hfst he2]; exact hl)
            (fun hd => by rw [lookupExactL_map hm hfst he2]; exact hlx hd)
      | ent => exact absurd (TermRB.kind_term ht) (by simp only [show (A1 s).node = s from rfl, C.hs]; simp)
      | var =>
        simp only at ht ⊢
        cases ht with
        | lam_var hk hp hl hlx =>
          have hx' := hlx hdx
          obtain ⟨p, hpm, hp1, hp2⟩ := lookupExactL_found hx'
          obtain ⟨C₀, hC⟩ := (hok p hpm).2 hp1
          rw [hp2] at hC; subst hC
          have hl0 := lookupBinder_exact hl hx'
          rw [← C.orig_v (orig := orig)]
          refine RB.sel_prin C.kind_v rfl hdv ?_
          rw [show (P (g.size + 1)).node = g.size + 1 from rfl, C.get_vA, C.wl_vA, List.append_nil]
          refine .lam_var C.kind_n rfl ?_ (fun _ => by
            show lookupExactL g.size C₀ _ 0 = _
            rw [lookupExactL_mapSC hok]; exact hx')
          show lookupBinder g.size _ _ = _
          unfold lookupBinder; rw [lookupExact_mapSC hok]
          rw [show (A1 x).node = x from rfl] at hl0; rw [hl0]
      | body => simp only at ht; cases ht with
        | lam_var _ hp => cases hp
      | junk => exact absurd (TermRB.kind_term ht) (by simp only [show (A2 s).node = s from rfl, C.hs]; simp)
    · intro a cs hn ht
      cases ht with
      | lam_var _ hp => cases hp
  | lam l bd ih =>
    intro c c' bs hR hok h
    obtain ⟨e', acc', cs', hh, ht⟩ := RB.iff_hops.mp h
    refine C.L_chain (cT := (e', acc', cs')) ?_ ?_ hh ht hR
    · intro c c' hR ht
      cases hR with
      | @out e a cs he1 he2 =>
        simp only at ht ⊢
        cases ht with
        | lam_prin hk hp hb =>
          have hlt := lt_size_of_kind' C.wf (by rw [hk]; simp)
          refine .lam_prin (by rw [C.kind_out hlt he1 he2]; exact hk) hp ?_
          have := ih (sub .aux2 hk rfl he1 he2 (cs.fz (dp e.node)))
            (C.L_bsok_cons hok hlt he2) hb
          simpa [A2, mapSC_of_ne (n := g.size) (p := (e.node, cs.fz (dp e.node))) he2] using this
      | ent => exact absurd (TermRB.kind_term ht) (by simp only [show (A1 s).node = s from rfl, C.hs]; simp)
      | var => simp only at ht; cases ht with
        | lam_prin _ hp => cases hp
      | body => simp only at ht; cases ht with
        | lam_prin _ hp => cases hp
      | junk => exact absurd (TermRB.kind_term ht) (by simp only [show (A2 s).node = s from rfl, C.hs]; simp)
    · intro a cs hn ht
      cases ht with
      | lam_prin hk hp hb =>
        simp only [show (P x).node = x from rfl, hds, hdx, LStks.fz_true] at hb
        refine .lam_prin C.kind_n rfl ?_
        rw [show (P g.size).node = g.size from rfl, hdn, LStks.fz_true, C.get_nA2, C.wl_nA2]
        have hfr : origSCp g orig s (A1 (g.size + 2)).node ∉ cs.orig1 := by
          rw [show (A1 (g.size + 2)).node = g.size + 2 from rfl, C.orig_w]; exact hn
        refine .sel_aux C.kind_w rfl hfr ?_
        rw [show (A1 (g.size + 2)).node = g.size + 2 from rfl, C.get_wP, C.orig_w, hdw,
          LStks.fz_true, List.nil_append, C.wl_wP]
        have hok' : BsOKs g (orig s) b x ((x, cs.push true (orig s, b)) :: bs) := by
          intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact ⟨C.x_lt, fun _ => ⟨cs, rfl⟩⟩
          · exact hok p hp
        obtain ⟨n1, n2⟩ := C.A2x_ne
        have := ih (c := (g.get (A2 x), [] ++ wlab (A2 x), cs.push true (orig s, b)))
          (C.L_get n1 n2 [] _) hok' (by simpa using hb)
        simpa [mapSC_push] using this
  | app l f₁ a₁ ihf iha =>
    intro c c' bs hR hok h
    obtain ⟨e', acc', cs', hh, ht⟩ := RB.iff_hops.mp h
    refine C.L_chain (cT := (e', acc', cs')) ?_ ?_ hh ht hR
    · intro c c' hR ht
      cases hR with
      | @out e a cs he1 he2 =>
        simp only at ht ⊢
        cases ht with
        | app hk hp hf ha =>
          have hlt := lt_size_of_kind' C.wf (by rw [hk]; simp)
          exact .app (by rw [C.kind_out hlt he1 he2]; exact hk) hp
            (ihf (sub .prin hk rfl he1 he2 _) hok hf) (iha (sub .aux2 hk rfl he1 he2 _) hok ha)
      | ent => exact absurd (TermRB.kind_term ht) (by simp only [show (A1 s).node = s from rfl, C.hs]; simp)
      | var => simp only at ht; cases ht with
        | app hk => exact absurd hk hlam
      | body => simp only at ht; cases ht with
        | app hk => exact absurd hk hlam
      | junk => exact absurd (TermRB.kind_term ht) (by simp only [show (A2 s).node = s from rfl, C.hs]; simp)
    · intro a cs hn ht
      cases ht with
      | app hk => exact absurd hk hlam

/-- **`S_b ⋈ λ` preserves the readback.** -/
theorem stepSelCopyLam_RB {u : LTerm} (hds : dp s = true) (hdx : dp x = true)
    (hdn : dp g.size = true) (hdv : dp (g.size + 1) = true) (hdw : dp (g.size + 2) = true)
    (hrb : RB g orig dp wlab (g.get (P 0)) (wlab (P 0)) {} [] u) :
    RB (g.stepSelCopy s x b) (origSCp g orig s) dp (wlabSL g wlab s x)
      ((g.stepSelCopy s x b).get (P 0)) (wlabSL g wlab s x (P 0)) {} [] u := by
  rw [stepSelCopy_eq C.hx]
  have h0 : 0 < g.size := by have := C.wf.root_pos; nomega
  have hs0 := (nd_of_kind C.wf C.hs (by simp)).2
  have hx0 := (nd_of_kind C.wf C.hx (by simp)).2
  have hP0 : g.Active (P 0) := ⟨h0, by simp [P, C.wf.root_kind, Kind.hasPort]⟩
  obtain ⟨n1, n2⟩ := C.get_ne_pair hP0 (Ne.symm hs0) (Ne.symm hx0)
  have := C.L_sim hds hdx hdn hdv hdw u (C.L_get n1 n2 [] {}) (bs := [])
    (fun p hp => by simp at hp) (by simpa using hrb)
  rw [C.get_old (q := P 0) h0, C.wl_old (q := P 0) h0]
  simpa using this

end SXCtx

/-! ## `S_b ⋈ @` -/

def wlabSA (g : Net) (wlab : Endpoint → Label) (s x : NodeId) (e : Endpoint) : Label :=
  if e.node < g.size then wlab e
  else if e = P g.size then wlab (P x) ++ wlab (A1 s)
  else if e = P (g.size + 2) then wlab (A2 x)
  else []

inductive SAR (g : Net) (s x : NodeId) : Cfg → Cfg → Prop
  | out {e a cs} : e.node ≠ s → e.node ≠ x → SAR g s x (e, a, cs) (e, a, cs)
  | dead {a cs c'} : SAR g s x (A1 s, a, cs) c'
  | res {a cs} : SAR g s x (A1 x, a, cs) (P (g.size + 1), a, cs)
  | arg {a cs c'} : SAR g s x (A2 x, a, cs) c'
  | junk {a cs c'} : SAR g s x (A2 s, a, cs) c'

namespace SXCtx

variable {s x : NodeId} {b : Bool} (C : SXCtx g s x b .app)
include C

theorem wa_old {q : Endpoint} (hq : q.node < g.size) : wlabSA g wlab s x q = wlab q := by
  unfold wlabSA; rw [if_pos hq]

theorem wa_nP : wlabSA g wlab s x (P g.size) = wlab (P x) ++ wlab (A1 s) := by
  unfold wlabSA; simp [P]

theorem wa_wP : wlabSA g wlab s x (P (g.size + 2)) = wlab (A2 x) := by unfold wlabSA; simp [P]
theorem wa_nA2 : wlabSA g wlab s x (A2 g.size) = [] := by unfold wlabSA; simp [A2, P]
theorem wa_vA : wlabSA g wlab s x (A1 (g.size + 1)) = [] := by unfold wlabSA; simp [A1, P]

theorem A_get {y : Endpoint} (h1 : y ≠ P s) (h2 : y ≠ P x) (a : Label) (cs : LStks) :
    SAR g s x (y, a, cs) (imgB (scpBM g s x) y, a, cs) := by
  obtain ⟨n, p⟩ := y
  by_cases hns : n = s
  · subst hns
    cases p with
    | prin => exact absurd rfl h1
    | aux1 => exact .dead
    | aux2 => exact .junk
  by_cases hnx : n = x
  · subst hnx
    cases p with
    | prin => exact absurd rfl h2
    | aux1 => rw [show (⟨n, .aux1⟩ : Endpoint) = A1 n from rfl, C.img_A1x]; exact .res
    | aux2 => exact .arg
  · rw [C.img_out hns hnx]; exact .out hns hnx

theorem A_hop_out {e : Endpoint} {a : Label} {cs : LStks} {c₂ : Cfg} (he1 : e.node ≠ s)
    (he2 : e.node ≠ x) (hh : Hop g orig dp wlab (e, a, cs) c₂) :
    ∃ c₂', Hop (scpNet g s x .app b) (origSCp g orig s) dp (wlabSA g wlab s x) (e, a, cs) c₂' ∧
      SAR g s x c₂ c₂' := by
  have hl : e.node < g.size := by
    have := (Hop.kind_ok hh).2.1; exact lt_size_of_kind' C.wf this
  have hk := C.kind_out hl he1 he2
  have ho := C.orig_old (orig := orig) hl
  have hR : ∀ p, (g.kind e.node).hasPort p = true → ∀ a' cs',
      SAR g s x (g.get ⟨e.node, p⟩, a' ++ wlab ⟨e.node, p⟩, cs')
        ((scpNet g s x .app b).get ⟨e.node, p⟩, a' ++ wlabSA g wlab s x ⟨e.node, p⟩, cs') := by
    intro p hp a' cs'
    obtain ⟨n1, n2⟩ := C.get_ne_pair (q := ⟨e.node, p⟩) ⟨hl, hp⟩ he1 he2
    rw [C.get_old (q := ⟨e.node, p⟩) hl, C.wa_old (q := ⟨e.node, p⟩) hl]
    exact C.A_get n1 n2 _ cs'
  cases hh with
  | @fan_aux _ _ _ lvl b' hk' he hn hz =>
    refine ⟨_, .fan_aux (by rw [hk]; exact hk') he (by rw [ho]; exact hn) (by rw [ho]; exact hz), ?_⟩
    rw [ho]; exact hR .prin (by rw [hk']; rfl) _ _
  | @fan_prin _ _ cs b' hk' hp hd =>
    have h1 := Hop.fan_prin (g := scpNet g s x .app b) (orig := origSCp g orig s) (dp := dp)
      (wlab := wlabSA g wlab s x) (e := e) (acc := a) (cs := cs) (b := b')
      (by rw [hk]; exact hk') hp hd
    rw [ho] at h1
    refine ⟨_, h1, ?_⟩
    have := hR (branch e.node b').port (by rw [hk']; cases b' <;> rfl) a cs
    cases b' <;> exact this
  | @sel_aux _ _ _ b' hk' hp hn =>
    refine ⟨_, .sel_aux (by rw [hk]; exact hk') hp (by rw [ho]; exact hn), ?_⟩
    rw [ho]; exact hR .prin (by rw [hk']; rfl) _ _
  | @sel_prin _ _ cs b' hk' hp hd =>
    have h1 := Hop.sel_prin (g := scpNet g s x .app b) (orig := origSCp g orig s) (dp := dp)
      (wlab := wlabSA g wlab s x) (e := e) (acc := a) (cs := cs) (b := b')
      (by rw [hk]; exact hk') hp hd
    rw [ho] at h1
    exact ⟨_, h1, hR .aux1 (by rw [hk']; rfl) a cs⟩
  | wire_prin hk' hp =>
    exact ⟨_, .wire_prin (by rw [hk]; exact hk') hp, hR .aux1 (by rw [hk']; rfl) _ _⟩
  | wire_aux hk' hp =>
    exact ⟨_, .wire_aux (by rw [hk]; exact hk') hp, hR .prin (by rw [hk']; rfl) _ _⟩

theorem A_chain {bs : List (NodeId × LStks)} {u : LTerm}
    (Pterm : ∀ c c', SAR g s x c c' → c.2.2.orig1.Nodup →
      TermRB g orig dp wlab c.1 c.2.1 c.2.2 bs u →
      RB (scpNet g s x .app b) (origSCp g orig s) dp (wlabSA g wlab s x) c'.1 c'.2.1 c'.2.2 bs u) :
    ∀ {c cT : Cfg}, Hops g orig dp wlab c cT → TermRB g orig dp wlab cT.1 cT.2.1 cT.2.2 bs u →
      c.2.2.orig1.Nodup → ∀ {c'}, SAR g s x c c' →
      RB (scpNet g s x .app b) (origSCp g orig s) dp (wlabSA g wlab s x) c'.1 c'.2.1 c'.2.2 bs u := by
  intro c cT hh ht
  induction hh using Relation.ReflTransGen.head_induction_on with
  | refl => intro hn c' hR; exact Pterm _ _ hR hn ht
  | @head c c₁ hh hrest ih =>
    intro hn c' hR
    cases hR with
    | out he1 he2 =>
      obtain ⟨c₂', hh', hR'⟩ := C.A_hop_out he1 he2 hh
      exact RB.of_hop hh' (ih (Hop.nodup hh hn) hR')
    | dead =>
      exfalso
      rcases Hop.sel_inv hh C.hs with ⟨-, -, rfl⟩ | ⟨hp, -⟩
      · rw [show (A1 s).node = s from rfl, C.pair.pu] at hrest
        have hT := Hops.eq_of_term hrest (Or.inr C.hx)
        subst hT
        cases ht with
        | lam_prin hk => rw [show (P x).node = x from rfl, C.hx] at hk; cases hk
        | lam_var hk => rw [show (P x).node = x from rfl, C.hx] at hk; cases hk
        | app _ hp => cases hp
      · cases hp
    | res => exact absurd C.hx (Hop.kind_ok hh).2.2.2
    | arg => exact absurd C.hx (Hop.kind_ok hh).2.2.2
    | junk =>
      rcases Hop.sel_inv hh C.hs with ⟨hp, -⟩ | ⟨hp, -⟩ <;> cases hp

theorem A_sim (hdx : dp x = true) (hdn : dp g.size = true)
    (hdv : dp (g.size + 1) = true) (hdw : dp (g.size + 2) = true) :
    ∀ (u : LTerm) {c c' : Cfg} {bs : List (NodeId × LStks)}, SAR g s x c c' →
      c.2.2.orig1.Nodup → RB g orig dp wlab c.1 c.2.1 c.2.2 bs u →
      RB (scpNet g s x .app b) (origSCp g orig s) dp (wlabSA g wlab s x) c'.1 c'.2.1 c'.2.2 bs u := by
  have hnl : g.kind x ≠ .lam := by rw [C.hx]; simp
  have sub : ∀ {e : Endpoint} {k : Kind} (p : Port), g.kind e.node = k → k.hasPort p = true →
      e.node ≠ s → e.node ≠ x → ∀ S,
      SAR g s x (g.get ⟨e.node, p⟩, wlab ⟨e.node, p⟩, S)
        ((scpNet g s x .app b).get ⟨e.node, p⟩, wlabSA g wlab s x ⟨e.node, p⟩, S) := by
    intro e k p hk hp he1 he2 S
    have hl : e.node < g.size := lt_size_of_kind' C.wf (by rw [hk]; rintro rfl; simp [Kind.hasPort] at hp)
    obtain ⟨n1, n2⟩ := C.get_ne_pair (q := ⟨e.node, p⟩) ⟨hl, by rw [hk]; exact hp⟩ he1 he2
    rw [C.get_old (q := ⟨e.node, p⟩) hl, C.wa_old (q := ⟨e.node, p⟩) hl]
    exact C.A_get n1 n2 _ S
  have hks : ∀ {c : Cfg} {bs u}, c.1 = A1 s ∨ c.1 = A2 s →
      TermRB g orig dp wlab c.1 c.2.1 c.2.2 bs u → False := by
    intro c bs u hc ht
    have := TermRB.kind_term ht
    rcases hc with hc | hc <;> rw [hc] at this <;> simp [A1, A2, C.hs] at this
  intro u
  induction u with
  | var l n =>
    intro c c' bs hR hnd h
    obtain ⟨e', acc', cs', hh, ht⟩ := RB.iff_hops.mp h
    refine C.A_chain ?_ hh ht hnd hR
    intro c c' hR _ ht
    cases hR with
    | @out e a cs he1 he2 =>
      simp only at ht ⊢
      cases ht with
      | lam_var hk hp hl hlx =>
        have hlt := lt_size_of_kind' C.wf (by rw [hk]; simp)
        exact .lam_var (by rw [C.kind_out hlt he1 he2]; exact hk) hp hl hlx
    | dead => exact (hks (Or.inl rfl) ht).elim
    | junk => exact (hks (Or.inr rfl) ht).elim
    | res => simp only at ht; cases ht with
      | lam_var hk => exact absurd hk hnl
    | arg => simp only at ht; cases ht with
      | lam_var hk => exact absurd hk hnl
  | lam l bd ih =>
    intro c c' bs hR hnd h
    obtain ⟨e', acc', cs', hh, ht⟩ := RB.iff_hops.mp h
    refine C.A_chain ?_ hh ht hnd hR
    intro c c' hR hn ht
    cases hR with
    | @out e a cs he1 he2 =>
      simp only at ht hn ⊢
      cases ht with
      | lam_prin hk hp hb =>
        have hlt := lt_size_of_kind' C.wf (by rw [hk]; simp)
        refine .lam_prin (by rw [C.kind_out hlt he1 he2]; exact hk) hp ?_
        exact ih (sub .aux2 hk rfl he1 he2 _)
          (show (cs.fz (dp e.node)).orig1.Nodup by rw [LStks.orig1_fz]; exact hn) hb
    | dead => exact (hks (Or.inl rfl) ht).elim
    | junk => exact (hks (Or.inr rfl) ht).elim
    | res => simp only at ht; cases ht with
      | lam_prin hk => exact absurd hk hnl
    | arg => simp only at ht; cases ht with
      | lam_prin hk => exact absurd hk hnl
  | app l f₁ a₁ ihf iha =>
    intro c c' bs hR hnd h
    obtain ⟨e', acc', cs', hh, ht⟩ := RB.iff_hops.mp h
    refine C.A_chain ?_ hh ht hnd hR
    intro c c' hR hn ht
    cases hR with
    | @out e a cs he1 he2 =>
      simp only at ht hn ⊢
      cases ht with
      | app hk hp hf ha =>
        have hlt := lt_size_of_kind' C.wf (by rw [hk]; simp)
        have hn' : (cs.fz (dp e.node)).orig1.Nodup := by rw [LStks.orig1_fz]; exact hn
        exact .app (by rw [C.kind_out hlt he1 he2]; exact hk) hp
          (ihf (sub .prin hk rfl he1 he2 _) hn' hf) (iha (sub .aux2 hk rfl he1 he2 _) hn' ha)
    | dead => exact (hks (Or.inl rfl) ht).elim
    | junk => exact (hks (Or.inr rfl) ht).elim
    | @res a T =>
      simp only at ht hn ⊢
      cases ht with
      | app hk hp hf ha =>
        rw [show (A1 x).node = x from rfl, hdx, LStks.fz_true] at hf ha
        rw [C.pair.pv] at hf
        obtain ⟨T₀, rfl, hf'⟩ := RB.inv_sel_prin hf C.hs
        rw [LStks.orig1_push_true] at hn
        obtain ⟨hfresh, hn₀⟩ := List.nodup_cons.mp hn
        rw [← C.orig_v (orig := orig)]
        refine RB.sel_prin C.kind_v rfl hdv ?_
        rw [show (P (g.size + 1)).node = g.size + 1 from rfl, C.get_vA, C.wa_vA, List.append_nil]
        refine .app C.kind_n rfl ?_ ?_
        · rw [show (A1 g.size).node = g.size from rfl, hdn, LStks.fz_true, C.get_nP, C.wa_nP]
          obtain ⟨n1, n2⟩ := C.A1s_ne
          exact ihf (C.A_get n1 n2 _ _) hn₀ hf'
        · rw [show (A1 g.size).node = g.size from rfl, hdn, LStks.fz_true, C.get_nA2, C.wa_nA2]
          have hfr : origSCp g orig s (A1 (g.size + 2)).node ∉ T₀.orig1 := by
            rw [show (A1 (g.size + 2)).node = g.size + 2 from rfl, C.orig_w]; exact hfresh
          refine .sel_aux C.kind_w rfl hfr ?_
          rw [show (A1 (g.size + 2)).node = g.size + 2 from rfl, C.get_wP, C.orig_w, hdw,
            LStks.fz_true, List.nil_append, C.wa_wP]
          have hn1 : (T₀.push true (orig s, b)).orig1.Nodup := by
            rw [LStks.orig1_push_true]; exact List.nodup_cons.mpr ⟨hfresh, hn₀⟩
          obtain ⟨n1, n2⟩ := C.A2x_ne
          exact iha (C.A_get n1 n2 _ _) hn1 ha
    | arg => simp only at ht; cases ht with
      | app _ hp => cases hp

/-- **`S_b ⋈ @` preserves the readback.** -/
theorem stepSelCopyApp_RB {u : LTerm} (hdx : dp x = true)
    (hdn : dp g.size = true) (hdv : dp (g.size + 1) = true) (hdw : dp (g.size + 2) = true)
    (hrb : RB g orig dp wlab (g.get (P 0)) (wlab (P 0)) {} [] u) :
    RB (g.stepSelCopy s x b) (origSCp g orig s) dp (wlabSA g wlab s x)
      ((g.stepSelCopy s x b).get (P 0)) (wlabSA g wlab s x (P 0)) {} [] u := by
  rw [stepSelCopy_eq C.hx]
  have h0 : 0 < g.size := by have := C.wf.root_pos; nomega
  have hs0 := (nd_of_kind C.wf C.hs (by simp)).2
  have hx0 := (nd_of_kind C.wf C.hx (by simp)).2
  have hP0 : g.Active (P 0) := ⟨h0, by simp [P, C.wf.root_kind, Kind.hasPort]⟩
  obtain ⟨n1, n2⟩ := C.get_ne_pair hP0 (Ne.symm hs0) (Ne.symm hx0)
  rw [C.get_old (q := P 0) h0, C.wa_old (q := P 0) h0]
  exact C.A_sim hdx hdn hdv hdw u (C.A_get n1 n2 _ {}) (by simp [LStks.orig1, LStks.all]) hrb

end SXCtx

end Net
end SL2
end LambdaEval
