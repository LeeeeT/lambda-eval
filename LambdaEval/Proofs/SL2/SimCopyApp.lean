import LambdaEval.Proofs.SL2.SimCopy

/-!
# Readback Through a `Δ¹` Copy of an `@`

A `Δ¹` `f` faces the function port of a depth-1 `@` `x`. The step makes copies `nᵢ` of `x`, a
`Δ¹` `v = size + 2` on the result side and a `Δ¹` `w = size + 3` on the argument side, both with
the origin of `f`.

An old read of `x` (result port, stack `T`) pops `(o, b)` at `f.prin` on the function side, so
`T = T₀·(o, b)`. The new read pops `(o, b)` at `v`, reads `n_b` with `T₀`: the function directly
from `f`'s old branch `b`, the argument through `w.aux_b`, which pushes `(o, b)` back. The push is
fresh because stack origins are distinct (`orig1.Nodup`, an invariant of every derivation from the
root). Binder lists are unchanged. Paths entering `f` at an auxiliary port die at `x.prin`, old
and new.
-/

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace LambdaEval
namespace SL2
namespace Net

open EAL1 (Label LTerm)

local macro "nomega" : tactic => `(tactic| ((try simp only [LambdaEval.SL2.NodeId] at *); omega))

variable {g : Net} {orig : NodeId → Nat} {dp : NodeId → Bool} {wlab : Endpoint → Label}

theorem LStks.orig1_push_true (cs : LStks) (y : Ent) : (cs.push true y).orig1 = y.1 :: cs.orig1 := by
  simp [LStks.orig1, LStks.push, LStks.all]

/-- Hops keep stack origins distinct. -/
theorem Hop.nodup {c c' : Cfg} (h : Hop g orig dp wlab c c') (hn : c.2.2.orig1.Nodup) :
    c'.2.2.orig1.Nodup := by
  cases h with
  | @fan_aux _ _ cs lvl b _ _ hf =>
    rw [LStks.orig1_note]
    cases lvl
    · simpa [LStks.push, LStks.orig1_fz] using hn
    · simp only [LStks.orig1_push_true, LStks.orig1_fz]
      exact List.nodup_cons.mpr ⟨hf rfl, hn⟩
  | fan_prin => simp only [LStks.orig1_push_true] at hn; exact (List.nodup_cons.mp hn).2
  | sel_aux _ _ hf =>
    simp only [LStks.orig1_push_true, LStks.orig1_fz]
    exact List.nodup_cons.mpr ⟨hf, hn⟩
  | sel_prin => simp only [LStks.orig1_push_true] at hn; exact (List.nodup_cons.mp hn).2
  | wire_prin => simpa [LStks.orig1_fz] using hn
  | wire_aux => simpa [LStks.orig1_fz] using hn

/-- A readback entering a `Δ¹` at its principal port pops it. -/
theorem RB.inv_fan_prin {f : NodeId} {acc : Label} {cs : LStks} {bs u}
    (h : RB g orig dp wlab (P f) acc cs bs u) (hf : g.kind f = .fan true) :
    ∃ b T₀, cs = T₀.push true (orig f, b) ∧
      RB g orig dp wlab (g.get (branch f b)) (acc ++ wlab (branch f b)) T₀ bs u := by
  generalize he : P f = e at h
  cases h with
  | lam_prin hk => subst he; rw [show (P f).node = f from rfl, hf] at hk; cases hk
  | lam_var hk => subst he; rw [show (P f).node = f from rfl, hf] at hk; cases hk
  | app hk => subst he; rw [show (P f).node = f from rfl, hf] at hk; cases hk
  | @fan_aux e' acc' cs' bs' u' lvl b hk he' hn h' =>
    subst he; have := congrArg Endpoint.port he'
    cases b <;> simp [P, branch, A1, A2] at this
  | fan_prin _ _ _ h' => subst he; exact ⟨_, _, rfl, h'⟩
  | sel_aux hk => subst he; rw [show (P f).node = f from rfl, hf] at hk; cases hk
  | sel_prin hk => subst he; rw [show (P f).node = f from rfl, hf] at hk; cases hk
  | wire_prin hk => subst he; rw [show (P f).node = f from rfl, hf] at hk; cases hk
  | wire_aux hk => subst he; rw [show (P f).node = f from rfl, hf] at hk; cases hk

def wlabCA (g : Net) (wlab : Endpoint → Label) (f x : NodeId) (e : Endpoint) : Label :=
  if e.node < g.size then wlab e
  else if e = P g.size then wlab (P x) ++ wlab (A1 f)
  else if e = P (g.size + 1) then wlab (P x) ++ wlab (A2 f)
  else if e = P (g.size + 3) then wlab (A2 x)
  else []

structure CACtx (g : Net) (f x : NodeId) : Prop where
  wf : g.WellFormed
  hf : g.kind f = .fan true
  hx : g.kind x = .app
  pair : g.PairHyp f x

inductive CAR (g : Net) (f x : NodeId) : Cfg → Cfg → Prop
  | out {e a cs} : e.node ≠ f → e.node ≠ x → CAR g f x (e, a, cs) (e, a, cs)
  | dead {i a cs c'} : CAR g f x (branch f i, a, cs) c'
  | res {a cs} : CAR g f x (A1 x, a, cs) (P (g.size + 2), a, cs)
  | arg {a cs c'} : CAR g f x (A2 x, a, cs) c'

namespace CACtx

variable {f x : NodeId} (C : CACtx g f x)
include C

theorem f_lt : f < g.size := (nd_of_kind C.wf C.hf (by simp)).1
theorem x_lt : x < g.size := (nd_of_kind C.wf C.hx (by simp)).1

theorem ok : ReplaceOK g [f, x] [.app, .app, .fan true, .fan true] (cpI g) (cpBM g f x) :=
  copy_ok' C.wf C.hf C.hx (Or.inr rfl) C.pair.pu C.pair.ne

theorem hD : ∀ d ∈ [f, x], d < g.size := by simp [C.f_lt, C.x_lt]

theorem kind_out {i : NodeId} (hi : i < g.size) (hf : i ≠ f) (hx : i ≠ x) :
    (cpNet g f x .app).kind i = g.kind i := by
  unfold cpNet
  rw [replace_kind, if_neg (by simp [hf, hx]), if_neg (by nomega)]

theorem kind_n (i : Bool) : (cpNet g f x .app).kind (cpN g i) = .app := by
  unfold cpNet cpN; rw [replace_kind_new C.hD]; cases i <;> rfl

theorem kind_v : (cpNet g f x .app).kind (g.size + 2) = .fan true := by
  unfold cpNet; rw [replace_kind_new C.hD]; rfl

theorem kind_w : (cpNet g f x .app).kind (g.size + 3) = .fan true := by
  unfold cpNet; rw [replace_kind_new C.hD]; rfl

theorem get_old {q : Endpoint} (hq : q.node < g.size) :
    (cpNet g f x .app).get q = imgB (cpBM g f x) (g.get q) := replace_get_old hq

theorem get_nP (i : Bool) :
    (cpNet g f x .app).get (P (cpN g i)) = imgB (cpBM g f x) (g.get (branch f i)) := by
  unfold cpNet
  exact replace_get_bm (by simp [P, cpN]) (by cases i <;> simp [lookupI, cpI, cpN, bi, A1, A2, P])
    (by cases i <;> simp [revB, cpBM, cpN, bi, branch, A1, A2, P])

theorem get_nA2 (i : Bool) : (cpNet g f x .app).get (A2 (cpN g i)) = branch (g.size + 3) i := by
  unfold cpNet
  rw [replace_get_internal (m := branch (g.size + 3) i) (by simp [A2, cpN])]
  cases i <;> simp [lookupI, cpI, cpN, bi, A1, A2, branch]

theorem get_vB (b : Bool) : (cpNet g f x .app).get (branch (g.size + 2) b) = A1 (cpN g b) := by
  unfold cpNet
  rw [replace_get_internal (m := A1 (cpN g b)) (by cases b <;> simp [A1, A2, branch])]
  cases b <;> simp [lookupI, cpI, cpN, bi, A1, A2, branch]

theorem get_wP : (cpNet g f x .app).get (P (g.size + 3)) = imgB (cpBM g f x) (g.get (A2 x)) := by
  unfold cpNet
  exact replace_get_bm (by simp [P]) (by simp [lookupI, cpI, A1, A2, P])
    (by simp [revB, cpBM, A1, A2, P])

theorem img_A1x : imgB (cpBM g f x) (A1 x) = P (g.size + 2) :=
  imgB_of_mem C.ok.keys_nodup (by simp [cpBM])

theorem img_out {y : Endpoint} (h1 : y.node ≠ f) (h2 : y.node ≠ x) : imgB (cpBM g f x) y = y :=
  imgB_out C.ok (by simp [h1, h2])

theorem wl_old {q : Endpoint} (hq : q.node < g.size) : wlabCA g wlab f x q = wlab q := by
  unfold wlabCA; rw [if_pos hq]

theorem wl_nP (i : Bool) : wlabCA g wlab f x (P (cpN g i)) = wlab (P x) ++ wlab (branch f i) := by
  unfold wlabCA; cases i <;> simp [cpN, bi, P, branch]

theorem wl_wP : wlabCA g wlab f x (P (g.size + 3)) = wlab (A2 x) := by
  unfold wlabCA; simp [P]

theorem wl_nA2 (i : Bool) : wlabCA g wlab f x (A2 (cpN g i)) = [] := by
  unfold wlabCA; cases i <;> simp [cpN, bi, P, A2]

theorem wl_vB (b : Bool) : wlabCA g wlab f x (branch (g.size + 2) b) = [] := by
  unfold wlabCA; cases b <;> simp [P, A1, A2, branch]

theorem orig_v : origCp g orig f (g.size + 2) = orig f := by unfold origCp; simp
theorem orig_w : origCp g orig f (g.size + 3) = orig f := by unfold origCp; simp

theorem orig_old {i : NodeId} (hi : i < g.size) : origCp g orig f i = orig i := by
  unfold origCp; rw [if_neg (by nomega)]

theorem get_ne_pair {q : Endpoint} (hq : g.Active q) (h1 : q.node ≠ f) (h2 : q.node ≠ x) :
    g.get q ≠ P f ∧ g.get q ≠ P x := by
  obtain ⟨-, hpu, hpv⟩ := C.pair
  constructor
  · intro h; have := C.wf.symm _ hq; rw [h, hpu] at this; rw [← this] at h2; exact h2 rfl
  · intro h; have := C.wf.symm _ hq; rw [h, hpv] at this; rw [← this] at h1; exact h1 rfl

theorem R_get {y : Endpoint} (h1 : y ≠ P f) (h2 : y ≠ P x) (a : Label) (cs : LStks) :
    CAR g f x (y, a, cs) (imgB (cpBM g f x) y, a, cs) := by
  obtain ⟨n, p⟩ := y
  by_cases hnf : n = f
  · subst hnf
    cases p with
    | prin => exact absurd rfl h1
    | aux1 => exact .dead (i := false)
    | aux2 => exact .dead (i := true)
  by_cases hnx : n = x
  · subst hnx
    cases p with
    | prin => exact absurd rfl h2
    | aux1 => rw [show (⟨n, .aux1⟩ : Endpoint) = A1 n from rfl, C.img_A1x]; exact .res
    | aux2 => exact .arg
  · rw [C.img_out hnf hnx]; exact .out hnf hnx

theorem hop_out {e : Endpoint} {a : Label} {cs : LStks} {c₂ : Cfg} (he1 : e.node ≠ f)
    (he2 : e.node ≠ x) (hh : Hop g orig dp wlab (e, a, cs) c₂) :
    ∃ c₂', Hop (cpNet g f x .app) (origCp g orig f) dp (wlabCA g wlab f x) (e, a, cs) c₂' ∧
      CAR g f x c₂ c₂' := by
  have hl : e.node < g.size := by
    have := (Hop.kind_ok hh).2.1; exact lt_size_of_kind' C.wf this
  have hk := C.kind_out hl he1 he2
  have ho := C.orig_old (orig := orig) hl
  have hR : ∀ p, (g.kind e.node).hasPort p = true → ∀ a' cs',
      CAR g f x (g.get ⟨e.node, p⟩, a' ++ wlab ⟨e.node, p⟩, cs')
        ((cpNet g f x .app).get ⟨e.node, p⟩, a' ++ wlabCA g wlab f x ⟨e.node, p⟩, cs') := by
    intro p hp a' cs'
    obtain ⟨n1, n2⟩ := C.get_ne_pair (q := ⟨e.node, p⟩) ⟨hl, hp⟩ he1 he2
    rw [C.get_old (q := ⟨e.node, p⟩) hl, C.wl_old (q := ⟨e.node, p⟩) hl]
    exact C.R_get n1 n2 _ cs'
  cases hh with
  | @fan_aux _ _ _ lvl b hk' he hn hz =>
    refine ⟨_, .fan_aux (by rw [hk]; exact hk') he (by rw [ho]; exact hn) (by rw [ho]; exact hz), ?_⟩
    rw [ho]; exact hR .prin (by rw [hk']; rfl) _ _
  | @fan_prin _ _ cs b hk' hp hd =>
    have h1 := Hop.fan_prin (g := cpNet g f x .app) (orig := origCp g orig f) (dp := dp)
      (wlab := wlabCA g wlab f x) (e := e) (acc := a) (cs := cs) (b := b)
      (by rw [hk]; exact hk') hp hd
    rw [ho] at h1
    refine ⟨_, h1, ?_⟩
    have := hR (branch e.node b).port (by rw [hk']; cases b <;> rfl) a cs
    cases b <;> exact this
  | @sel_aux _ _ _ b hk' hp hn =>
    refine ⟨_, .sel_aux (by rw [hk]; exact hk') hp (by rw [ho]; exact hn), ?_⟩
    rw [ho]; exact hR .prin (by rw [hk']; rfl) _ _
  | @sel_prin _ _ cs b hk' hp hd =>
    have h1 := Hop.sel_prin (g := cpNet g f x .app) (orig := origCp g orig f) (dp := dp)
      (wlab := wlabCA g wlab f x) (e := e) (acc := a) (cs := cs) (b := b)
      (by rw [hk]; exact hk') hp hd
    rw [ho] at h1
    exact ⟨_, h1, hR .aux1 (by rw [hk']; rfl) a cs⟩
  | wire_prin hk' hp =>
    exact ⟨_, .wire_prin (by rw [hk]; exact hk') hp, hR .aux1 (by rw [hk']; rfl) _ _⟩
  | wire_aux hk' hp =>
    exact ⟨_, .wire_aux (by rw [hk]; exact hk') hp, hR .prin (by rw [hk']; rfl) _ _⟩

theorem chain {bs : List (NodeId × LStks)} {u : LTerm}
    (Pterm : ∀ c c', CAR g f x c c' → c.2.2.orig1.Nodup →
      TermRB g orig dp wlab c.1 c.2.1 c.2.2 bs u →
      RB (cpNet g f x .app) (origCp g orig f) dp (wlabCA g wlab f x) c'.1 c'.2.1 c'.2.2 bs u) :
    ∀ {c cT : Cfg}, Hops g orig dp wlab c cT → TermRB g orig dp wlab cT.1 cT.2.1 cT.2.2 bs u →
      c.2.2.orig1.Nodup → ∀ {c'}, CAR g f x c c' →
      RB (cpNet g f x .app) (origCp g orig f) dp (wlabCA g wlab f x) c'.1 c'.2.1 c'.2.2 bs u := by
  intro c cT hh ht
  induction hh using Relation.ReflTransGen.head_induction_on with
  | refl => intro hn c' hR; exact Pterm _ _ hR hn ht
  | @head c c₁ hh hrest ih =>
    intro hn c' hR
    cases hR with
    | out he1 he2 =>
      obtain ⟨c₂', hh', hR'⟩ := C.hop_out he1 he2 hh
      exact RB.of_hop hh' (ih (Hop.nodup hh hn) hR')
    | @dead i a cs =>
      exfalso
      rcases Hop.fan_inv hh (by rw [branch_node]; exact C.hf) with ⟨b', he', hn', rfl⟩ | ⟨-, hp, -⟩
      · rw [branch_node, C.pair.pu] at hrest
        have hT := Hops.eq_of_term hrest (Or.inr C.hx)
        subst hT
        cases ht with
        | lam_prin hk => rw [show (P x).node = x from rfl, C.hx] at hk; cases hk
        | lam_var hk => rw [show (P x).node = x from rfl, C.hx] at hk; cases hk
        | app _ hp => cases hp
      · exact absurd hp (branch_port_ne_prin _ _)
    | res => exact absurd C.hx (Hop.kind_ok hh).2.2.2
    | arg => exact absurd C.hx (Hop.kind_ok hh).2.2.2

/-- **The simulation.** -/
theorem sim (hdx : dp x = true) (hdn : ∀ i, dp (cpN g i) = true)
    (hdv : dp (g.size + 2) = true) (hdw : dp (g.size + 3) = true) :
    ∀ (u : LTerm) {c c' : Cfg} {bs : List (NodeId × LStks)}, CAR g f x c c' →
      c.2.2.orig1.Nodup → RB g orig dp wlab c.1 c.2.1 c.2.2 bs u →
      RB (cpNet g f x .app) (origCp g orig f) dp (wlabCA g wlab f x) c'.1 c'.2.1 c'.2.2 bs u := by
  have hnl : g.kind x ≠ .lam := by rw [C.hx]; simp
  have hA2x : g.get (A2 x) ≠ P f ∧ g.get (A2 x) ≠ P x := by
    obtain ⟨-, hpu, hpv⟩ := C.pair
    have ha : g.Active (A2 x) := ⟨C.x_lt, by simp [A2, C.hx, Kind.hasPort]⟩
    constructor
    · intro h; have := C.wf.symm _ ha; rw [h, hpu] at this; simp [A2, P] at this
    · intro h; have := C.wf.symm _ ha; rw [h, hpv] at this; simp [A2, P] at this
  have hBf : ∀ b, g.get (branch f b) ≠ P f ∧ g.get (branch f b) ≠ P x := by
    obtain ⟨-, hpu, hpv⟩ := C.pair
    intro b
    have ha : g.Active (branch f b) := ⟨by rw [branch_node]; exact C.f_lt, by
      rw [branch_node, C.hf]; cases b <;> rfl⟩
    constructor
    · intro h; have := C.wf.symm _ ha; rw [h, hpu] at this
      cases b <;> simp [branch, A1, A2, P] at this
    · intro h; have := C.wf.symm _ ha; rw [h, hpv] at this
      cases b <;> simp [branch, A1, A2, P] at this
  have sub : ∀ {e : Endpoint} {k : Kind} (p : Port), g.kind e.node = k → k.hasPort p = true →
      e.node ≠ f → e.node ≠ x → ∀ S,
      CAR g f x (g.get ⟨e.node, p⟩, wlab ⟨e.node, p⟩, S)
        ((cpNet g f x .app).get ⟨e.node, p⟩, wlabCA g wlab f x ⟨e.node, p⟩, S) := by
    intro e k p hk hp he1 he2 S
    have hl : e.node < g.size := lt_size_of_kind' C.wf (by rw [hk]; rintro rfl; simp [Kind.hasPort] at hp)
    obtain ⟨n1, n2⟩ := C.get_ne_pair (q := ⟨e.node, p⟩) ⟨hl, by rw [hk]; exact hp⟩ he1 he2
    rw [C.get_old (q := ⟨e.node, p⟩) hl, C.wl_old (q := ⟨e.node, p⟩) hl]
    exact C.R_get n1 n2 _ S
  intro u
  induction u with
  | var l n =>
    intro c c' bs hR hnd h
    obtain ⟨e', acc', cs', hh, ht⟩ := RB.iff_hops.mp h
    refine C.chain ?_ hh ht hnd hR
    intro c c' hR _ ht
    cases hR with
    | @out e a cs he1 he2 =>
      simp only at ht ⊢
      cases ht with
      | lam_var hk hp hl hlx =>
        have hlt := lt_size_of_kind' C.wf (by rw [hk]; simp)
        exact .lam_var (by rw [C.kind_out hlt he1 he2]; exact hk) hp hl hlx
    | dead => exact absurd (TermRB.kind_term ht) (by simp only [branch_node, C.hf]; simp)
    | res => simp only at ht; cases ht with
      | lam_var hk => exact absurd hk hnl
    | arg => simp only at ht; cases ht with
      | lam_var hk => exact absurd hk hnl
  | lam l b ih =>
    intro c c' bs hR hnd h
    obtain ⟨e', acc', cs', hh, ht⟩ := RB.iff_hops.mp h
    refine C.chain ?_ hh ht hnd hR
    intro c c' hR hn ht
    cases hR with
    | @out e a cs he1 he2 =>
      simp only at ht hn ⊢
      cases ht with
      | lam_prin hk hp hb =>
        have hlt := lt_size_of_kind' C.wf (by rw [hk]; simp)
        refine .lam_prin (by rw [C.kind_out hlt he1 he2]; exact hk) hp ?_
        exact ih (sub .aux2 hk rfl he1 he2 _) (show (cs.fz (dp e.node)).orig1.Nodup by rw [LStks.orig1_fz]; exact hn) hb
    | dead => exact absurd (TermRB.kind_term ht) (by simp only [branch_node, C.hf]; simp)
    | res => simp only at ht; cases ht with
      | lam_prin hk => exact absurd hk hnl
    | arg => simp only at ht; cases ht with
      | lam_prin hk => exact absurd hk hnl
  | app l f₁ a₁ ihf iha =>
    intro c c' bs hR hnd h
    obtain ⟨e', acc', cs', hh, ht⟩ := RB.iff_hops.mp h
    refine C.chain ?_ hh ht hnd hR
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
    | dead => exact absurd (TermRB.kind_term ht) (by simp only [branch_node, C.hf]; simp)
    | @res a T =>
      simp only at ht hn ⊢
      cases ht with
      | app hk hp hf ha =>
        rw [show (A1 x).node = x from rfl, hdx, LStks.fz_true] at hf ha
        rw [C.pair.pv] at hf
        obtain ⟨b, T₀, rfl, hf'⟩ := RB.inv_fan_prin hf C.hf
        rw [LStks.orig1_push_true] at hn
        obtain ⟨hfresh, hn₀⟩ := List.nodup_cons.mp hn
        rw [← C.orig_v (orig := orig)]
        refine RB.fan_prin C.kind_v rfl hdv ?_
        rw [show (P (g.size + 2)).node = g.size + 2 from rfl, C.get_vB, C.wl_vB, List.append_nil]
        refine .app (C.kind_n b) rfl ?_ ?_
        · rw [show (A1 (cpN g b)).node = cpN g b from rfl, hdn, LStks.fz_true, C.get_nP, C.wl_nP]
          exact ihf (C.R_get (hBf b).1 (hBf b).2 _ _) hn₀ hf'
        · rw [show (A1 (cpN g b)).node = cpN g b from rfl, hdn, LStks.fz_true, C.get_nA2, C.wl_nA2]
          refine .fan_aux (by rw [branch_node]; exact C.kind_w) (by rw [branch_node])
            (fun _ => by rw [branch_node, C.orig_w]; exact hfresh) (fun h => by cases h) ?_
          rw [branch_node, C.get_wP, C.orig_w, hdw, LStks.fz_true, LStks.note_or_true,
            List.nil_append, C.wl_wP]
          have hn1 : (T₀.push true (orig f, b)).orig1.Nodup := by
            rw [LStks.orig1_push_true]; exact List.nodup_cons.mpr ⟨hfresh, hn₀⟩
          exact iha (C.R_get hA2x.1 hA2x.2 _ _) hn1 ha
    | arg => simp only at ht; cases ht with
      | app _ hp => cases hp

/-- **`Δ¹ ⋈ @` preserves the readback.** -/
theorem stepCopyApp_RB {u : LTerm} (hdx : dp x = true)
    (hdn : ∀ i, dp (cpN g i) = true) (hdv : dp (g.size + 2) = true) (hdw : dp (g.size + 3) = true)
    (hrb : RB g orig dp wlab (g.get (P 0)) (wlab (P 0)) {} [] u) :
    RB (g.stepCopy f x) (origCp g orig f) dp (wlabCA g wlab f x) ((g.stepCopy f x).get (P 0))
      (wlabCA g wlab f x (P 0)) {} [] u := by
  rw [stepCopy_eq C.hx]
  have h0 : 0 < g.size := by have := C.wf.root_pos; nomega
  have hf0 := (nd_of_kind C.wf C.hf (by simp)).2
  have hx0 := (nd_of_kind C.wf C.hx (by simp)).2
  have hP0 : g.Active (P 0) := ⟨h0, by simp [P, C.wf.root_kind, Kind.hasPort]⟩
  obtain ⟨n1, n2⟩ := C.get_ne_pair hP0 (Ne.symm hf0) (Ne.symm hx0)
  rw [C.get_old (q := P 0) h0, C.wl_old (q := P 0) h0]
  exact C.sim hdx hdn hdv hdw u (C.R_get n1 n2 _ {}) (by simp [LStks.orig1, LStks.all]) hrb

end CACtx

end Net
end SL2
end LambdaEval
