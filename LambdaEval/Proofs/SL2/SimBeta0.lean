import LambdaEval.Proofs.SL2.Transplant

/-!
# Readback Through a Depth-0 β Step

`@ ⋈ λ` with both nodes of depth 0. As for depth 1 (`SimBeta.lean`), the redex becomes two wires
(of depth 1, so that `elimWire` removes them), and the old derivation is simulated by induction,
with `l`'s binder entries turned into substitution entries. The differences:

* the body was read on `cs.freeze.freeze` and is now read on `cs` itself: a `RB.transplant` two
  epochs down, which also makes the active part of `cs` active again in the body's first epoch;
* the lookup of `l` is not exact. The argument, stored as read at `a` on `cs.freeze`, is
  transplanted to the occurrence's stack. That stack has the same entries (`X = []`), a later
  epoch and more `Δ⁰` notes, and sits under the binders the body pushed in between.

The second transplant needs the hypothesis `Pristine0`, about the states reachable from the
argument and from the body at each visit of `a` reached from the root: the argument reaches
neither `a` nor `l`; nothing was pushed between `l` and an occurrence of its variable; no `λ` the
body enters is met by the argument; no depth-0 `Δ⁰` origin is met by both. The needed walk should
guarantee this, because it never enters the body of an active `λ` (`docs/EAL1_SIC_THEORY.md`,
§5c). That invariant is not formalized here.
-/

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace LambdaEval
namespace SL2
namespace Net

open EAL1 (Label LTerm)

local macro "nomega" : tactic => `(tactic| ((try simp only [LambdaEval.SL2.NodeId] at *); omega))

variable {g : Net} {orig : NodeId → Nat} {dp : NodeId → Bool} {wlab : Endpoint → Label}

/-- States reachable from `s₀` by moves. -/
def Reach (g : Net) (orig : NodeId → Nat) (dp : NodeId → Bool) (s₀ s : Endpoint × LStks) : Prop :=
  Relation.ReflTransGen (Child g orig dp) s s₀

/-- A depth-0 `Δ⁰` node. -/
def IsD0 (g : Net) (dp : NodeId → Bool) (i : NodeId) : Prop :=
  g.kind i = .fan false ∧ dp i = false

/-! ## The `vz` record along a path -/

theorem Child.vz {s s' : Endpoint × LStks} (h : Child g orig dp s' s) :
    s'.2.vz = s.2.vz ∨ (IsD0 g dp s.1.node ∧ s'.2.vz = orig s.1.node :: s.2.vz) := by
  cases h with
  | @fan_aux e cs lvl b hk he =>
    cases lvl <;> cases hd : dp e.node
    · right
      refine ⟨⟨hk, hd⟩, ?_⟩
      simp [LStks.note, LStks.push, LStks.freeze]
    · left; simp [LStks.note, LStks.push]
    · left; simp [LStks.note, LStks.push, LStks.freeze]
    · left; simp [LStks.note, LStks.push]
  | lam_prin => left; cases dp _ <;> rfl
  | app_f => left; cases dp _ <;> rfl
  | app_a => left; cases dp _ <;> rfl
  | fan_prin => left; rfl
  | sel_aux => left; cases dp _ <;> rfl
  | sel_prin => left; rfl
  | wire_prin => left; cases dp _ <;> rfl
  | wire_aux => left; cases dp _ <;> rfl

/-- Along a path the record grows by the origins of the depth-0 `Δ⁰`s crossed. -/
theorem Reach.vz {s₀ s : Endpoint × LStks} (h : Reach g orig dp s₀ s) :
    ∃ Z, s.2.vz = Z ++ s₀.2.vz ∧
      ∀ o ∈ Z, ∃ s'', Reach g orig dp s₀ s'' ∧ Reach g orig dp s'' s ∧ IsD0 g dp s''.1.node ∧
        orig s''.1.node = o := by
  unfold Reach at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], rfl, fun _ h => by cases h⟩
  | @head s s₁ hc hrest ih =>
    obtain ⟨Z, h1, h2⟩ := ih
    rcases hc.vz with h3 | ⟨hd, h3⟩
    · refine ⟨Z, by rw [h3, h1], fun o ho => ?_⟩
      obtain ⟨s'', r1, r2, r3, r4⟩ := h2 o ho
      exact ⟨s'', r1, Relation.ReflTransGen.head hc r2, r3, r4⟩
    · refine ⟨orig s₁.1.node :: Z, by rw [h3, h1]; rfl, fun o ho => ?_⟩
      rcases List.mem_cons.mp ho with rfl | ho
      · exact ⟨s₁, hrest, .single hc, hd, rfl⟩
      · obtain ⟨s'', r1, r2, r3, r4⟩ := h2 o ho
        exact ⟨s'', r1, Relation.ReflTransGen.head hc r2, r3, r4⟩

theorem Reach.epMono {s₀ s : Endpoint × LStks} (h : Reach g orig dp s₀ s) : EpMono s₀.2 s.2 := by
  unfold Reach at h
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with rfl | h
  · exact ⟨le_refl _, fun _ => ⟨rfl, rfl⟩⟩
  · exact TransGen.epMono h

theorem Reach.trans {s₀ s₁ s : Endpoint × LStks} (h1 : Reach g orig dp s₀ s₁)
    (h2 : Reach g orig dp s₁ s) : Reach g orig dp s₀ s :=
  Relation.ReflTransGen.trans h2 h1

theorem Reach.child {s₀ s s' : Endpoint × LStks} (h : Reach g orig dp s₀ s)
    (hc : Child g orig dp s' s) : Reach g orig dp s₀ s' :=
  Relation.ReflTransGen.head hc h

/-! ## Reachability in the two-wire net -/

section Wires

variable {a l : NodeId}

/-- A move of the two-wire net from a state the old net reaches, away from the redex, is an old
move. -/
theorem BetaCtx.child_old (c : BetaCtx g a l) {s₀ s s' : Endpoint × LStks}
    (hR : ∀ t, Reach g orig dp s₀ t → t.1.node < g.size ∧ t.1.node ≠ a ∧ t.1.node ≠ l)
    (hs : Reach g orig dp s₀ s) (hc : Child (betaWires g a l) orig dp s' s) :
    Child g orig dp s' s := by
  obtain ⟨e, cs⟩ := s
  obtain ⟨hlt, hsa, hsl⟩ := hR _ hs
  have hk : ∀ {k}, (betaWires g a l).kind e.node = k → g.kind e.node = k := fun h => by
    rwa [c.kind_old hlt hsa hsl] at h
  -- the old move with the same constructor lands outside the redex, so its image is itself
  have tgt : ∀ (q : Endpoint) (S : LStks), q.node = e.node → Child g orig dp (g.get q, S) (e, cs) →
      (betaWires g a l).get q = g.get q := by
    intro q S hq hco
    obtain ⟨-, h1, h2⟩ := hR _ (hs.child hco)
    rw [c.get_old (by rw [hq]; exact hlt), c.img_out ⟨h1, h2⟩]
  cases hc with
  | lam_prin hk1 hp =>
    have hco := Child.lam_prin (orig := orig) (dp := dp) (cs := cs) (hk hk1) hp
    rw [tgt (A2 e.node) _ rfl hco]; exact hco
  | app_f hk1 hp =>
    have hco := Child.app_f (orig := orig) (dp := dp) (cs := cs) (hk hk1) hp
    rw [tgt (P e.node) _ rfl hco]; exact hco
  | app_a hk1 hp =>
    have hco := Child.app_a (orig := orig) (dp := dp) (cs := cs) (hk hk1) hp
    rw [tgt (A2 e.node) _ rfl hco]; exact hco
  | fan_aux hk1 he =>
    have hco := Child.fan_aux (orig := orig) (dp := dp) (cs := cs) (hk hk1) he
    rw [tgt (P e.node) _ rfl hco]; exact hco
  | @fan_prin _ cs₀ b hk1 hp =>
    have hco := Child.fan_prin (orig := orig) (dp := dp) (cs := cs₀) (b := b) (hk hk1) hp
    rw [tgt (branch e.node b) _ (branch_node _ _) hco]; exact hco
  | sel_aux hk1 hp =>
    have hco := Child.sel_aux (orig := orig) (dp := dp) (cs := cs) (hk hk1) hp
    rw [tgt (P e.node) _ rfl hco]; exact hco
  | @sel_prin _ cs₀ b hk1 hp =>
    have hco := Child.sel_prin (orig := orig) (dp := dp) (cs := cs₀) (hk hk1) hp
    rw [tgt (A1 e.node) _ rfl hco]; exact hco
  | wire_prin hk1 hp =>
    have hco := Child.wire_prin (orig := orig) (dp := dp) (cs := cs) (hk hk1) hp
    rw [tgt (A1 e.node) _ rfl hco]; exact hco
  | wire_aux hk1 hp =>
    have hco := Child.wire_aux (orig := orig) (dp := dp) (cs := cs) (hk hk1) hp
    rw [tgt (P e.node) _ rfl hco]; exact hco

/-- Hence the two-wire net reaches only what the old net reaches. -/
theorem BetaCtx.reach_old (c : BetaCtx g a l) {s₀ s : Endpoint × LStks}
    (hR : ∀ t, Reach g orig dp s₀ t → t.1.node < g.size ∧ t.1.node ≠ a ∧ t.1.node ≠ l)
    (hs : Reach (betaWires g a l) orig dp s₀ s) : Reach g orig dp s₀ s := by
  unfold Reach at hs
  induction hs using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head s s₁ hc hrest ih => exact ih.child (c.child_old hR ih hc)

end Wires

/-! ## The hypotheses on a depth-0 redex -/

/-- The readback's starting state. -/
def rootSt (g : Net) : Endpoint × LStks := (g.get (P 0), {})

/-- What the needed walk guarantees about a depth-0 redex `a ⋈ l` when it fires, for every stack
`c0` at which the readback reaches `a`; the argument is read on `c0.freeze`, the body on
`c0.freeze.freeze`.

* `arg_out`: the argument reaches neither `a` nor `l`;
* `occ`: at an occurrence of the variable nothing has been pushed since `l` (`X = []`);
* `lam_sep`: no `λ` on a path from the body to an occurrence of the variable is met by the
  argument (not every `λ` the body enters: both may read one shared depth-0 `@`, `adv/lamsep.txt`);
* `d0_sep`: no depth-0 `Δ⁰` origin on a path from the body to an occurrence of the variable is
  met by the argument. (Not over everything the body reaches: body and argument may share an outer
  variable's contraction tree. Harness mode `pristine`: 738 terms, 618 depth-0 β steps.) -/
structure Pristine0 (g : Net) (orig : NodeId → Nat) (dp : NodeId → Bool) (a l : NodeId) : Prop where
  arg_out : ∀ c0, Reach g orig dp (rootSt g) (A1 a, c0) → ∀ t,
    Reach g orig dp (g.get (A2 a), c0.freeze) t → t.1.node < g.size ∧ t.1.node ≠ a ∧ t.1.node ≠ l
  occ : ∀ c0, Reach g orig dp (rootSt g) (A1 a, c0) → ∀ T,
    Reach g orig dp (g.get (A2 l), c0.freeze.freeze) (A1 l, T) → T.s1 = [] ∧ T.all = c0.all
  lam_sep : ∀ c0, Reach g orig dp (rootSt g) (A1 a, c0) → ∀ m T T' t,
    Reach g orig dp (g.get (A2 l), c0.freeze.freeze) (P m, T) → Reach g orig dp (P m, T) (A1 l, T') →
    g.kind m = .lam →
    Reach g orig dp (g.get (A2 a), c0.freeze) t → t.1.node ≠ m
  d0_sep : ∀ c0, Reach g orig dp (rootSt g) (A1 a, c0) → ∀ T t t',
    Reach g orig dp (g.get (A2 l), c0.freeze.freeze) t → Reach g orig dp t (A1 l, T) →
    IsD0 g dp t.1.node →
    Reach g orig dp (g.get (A2 a), c0.freeze) t' → IsD0 g dp t'.1.node →
    orig t.1.node ≠ orig t'.1.node

/-! ## The substitution environment -/

/-- As `BEnv`, for a depth-0 redex. An entry of `l` is `(l, c0.freeze.freeze)` for a visit of `a`
on `c0`, and holds the argument's new derivation on `c0.freeze`. A kept entry records that its
`λ` was entered from the body of every entry of `l` below it. -/
inductive BEnv0 (g : Net) (orig : NodeId → Nat) (dp : NodeId → Bool) (wlab : Endpoint → Label)
    (a l : NodeId) : List (NodeId × LStks) → List (NodeId × LStks) → (Nat → LTerm) → Prop
  | nil : BEnv0 g orig dp wlab a l [] [] LTerm.idS
  | keep {m : NodeId} {S T : LStks} {bs bs' : List (NodeId × LStks)} {σ : Nat → LTerm} :
      m ≠ l → g.kind m = .lam →
      (∀ S0 : LStks, (l, S0.freeze) ∈ bs → Reach g orig dp (g.get (A2 l), S0.freeze) (P m, T)) →
      BEnv0 g orig dp wlab a l bs bs' σ →
      BEnv0 g orig dp wlab a l ((m, S) :: bs) ((m, S) :: bs') (LTerm.liftS σ)
  | sub {c0 : LStks} {bs bs' : List (NodeId × LStks)} {σ : Nat → LTerm} {A : LTerm} :
      Reach g orig dp (rootSt g) (A1 a, c0) → (∀ q ∈ bs, q.2.ep ≤ c0.ep) →
      BEnv0 g orig dp wlab a l bs bs' σ →
      RB (betaWires g a l) orig dp (wlabBeta g wlab a l) (imgB (betaBM g a l) (g.get (A2 a)))
        (wlab (A2 a)) c0.freeze bs' A →
      BEnv0 g orig dp wlab a l ((l, c0.freeze.freeze) :: bs) bs'
        (LTerm.consS (A.addLabel [.under (wlab (P a))]) σ)

namespace BEnv0

variable {a l : NodeId}

theorem mem {bs bs' : List (NodeId × LStks)} {σ : Nat → LTerm}
    (E : BEnv0 g orig dp wlab a l bs bs' σ) : ∀ q ∈ bs', q ∈ bs := by
  induction E with
  | nil => intro q hq; exact hq
  | keep _ _ _ _ ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih q hq)
  | sub _ _ _ _ ih => intro q hq; exact List.mem_cons_of_mem _ (ih q hq)

theorem transfer {bs bs' : List (NodeId × LStks)} {σ : Nat → LTerm}
    (E : BEnv0 g orig dp wlab a l bs bs' σ) {m : NodeId} (hm : m ≠ l)
    (p : NodeId × LStks → Prop) [DecidablePred p] (hp : ∀ x, p x → x.1 = m) :
    (∀ j, firstIdx p bs 0 = some j → ∃ j', firstIdx p bs' 0 = some j' ∧ σ j = .var [] j') ∧
      (firstIdx p bs 0 = none → firstIdx p bs' 0 = none) := by
  induction E with
  | nil => exact ⟨fun j h => by simp [firstIdx] at h, fun _ => rfl⟩
  | @keep m' S T bs bs' σ _ _ _ _ ih =>
    rw [firstIdx_cons, firstIdx_cons]
    by_cases hx : p (m', S)
    · rw [if_pos hx, if_pos hx]
      exact ⟨fun j h => by cases h; exact ⟨0, rfl, rfl⟩, fun h => by cases h⟩
    · rw [if_neg hx, if_neg hx]
      refine ⟨fun j h => ?_, fun h => ?_⟩
      · cases h0 : firstIdx p bs 0 with
        | none => rw [h0] at h; cases h
        | some j0 =>
          rw [h0] at h; cases h
          obtain ⟨j', h1, h2⟩ := ih.1 j0 h0
          refine ⟨j' + 1, by rw [h1]; rfl, ?_⟩
          show (σ j0).shift 1 0 = _
          rw [h2]; rfl
      · cases h0 : firstIdx p bs 0 with
        | none => rw [ih.2 h0]; rfl
        | some j0 => rw [h0] at h; cases h
  | @sub c0 bs bs' σ A _ _ _ _ ih =>
    rw [firstIdx_cons, if_neg (fun h => hm (hp _ h).symm)]
    refine ⟨fun j h => ?_, fun h => ?_⟩
    · cases h0 : firstIdx p bs 0 with
      | none => rw [h0] at h; cases h
      | some j0 =>
        rw [h0] at h; cases h
        exact ih.1 j0 h0
    · cases h0 : firstIdx p bs 0 with
      | none => exact ih.2 h0
      | some j0 => rw [h0] at h; cases h

/-- The topmost entry of `l`, with the kept entries above it. -/
theorem occ {bs bs' : List (NodeId × LStks)} {σ : Nat → LTerm}
    (E : BEnv0 g orig dp wlab a l bs bs' σ) {x : LStks} (hx : (l, x) ∈ bs) :
    ∃ Bk c0 bs_r bs'_r A, bs = Bk ++ (l, c0.freeze.freeze) :: bs_r ∧ bs' = Bk ++ bs'_r ∧
      (∀ p ∈ Bk, p.1 ≠ l ∧ g.kind p.1 = .lam ∧
        ∃ T, Reach g orig dp (g.get (A2 l), c0.freeze.freeze) (P p.1, T)) ∧
      Reach g orig dp (rootSt g) (A1 a, c0) ∧ (∀ r ∈ bs'_r, r.2.ep ≤ c0.ep) ∧
      RB (betaWires g a l) orig dp (wlabBeta g wlab a l) (imgB (betaBM g a l) (g.get (A2 a)))
        (wlab (A2 a)) c0.freeze bs'_r A ∧
      σ Bk.length = (A.addLabel [.under (wlab (P a))]).shift Bk.length 0 := by
  revert hx
  induction E with
  | nil => intro hx; cases hx
  | @keep m S T bs bs' σ hml hk hR E' ih =>
    intro hx
    rcases List.mem_cons.mp hx with h | hx
    · exact absurd (congrArg Prod.fst h).symm hml
    obtain ⟨Bk, c0, bs_r, bs'_r, A, h1, h2, h3, h4, h5, h6, h7⟩ := ih hx
    refine ⟨(m, S) :: Bk, c0, bs_r, bs'_r, A, by rw [h1]; rfl, by rw [h2]; rfl, ?_, h4, h5, h6, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨hml, hk, T, hR c0.freeze (by rw [h1]; simp)⟩
      · exact h3 p hp
    · show (σ Bk.length).shift 1 0 = _
      rw [h7, LTerm.shift_shift0]; rfl
  | @sub c0 bs bs' σ A hr hle E' hA _ =>
    intro _
    exact ⟨[], c0, bs, bs', A, rfl, rfl, fun _ h => (by cases h), hr,
      fun r hr' => hle r (E'.mem r hr'), hA, by rw [List.length_nil, LTerm.shift_zero']; rfl⟩

end BEnv0

/-! ## The simulation -/

/-- Invariants of the current state: older snapshots are not later, the state descends from the
body start of every entry of `l`, and from the root. -/
def BHyp0 (g : Net) (orig : NodeId → Nat) (dp : NodeId → Bool) (l : NodeId)
    (bs : List (NodeId × LStks)) (s : Endpoint × LStks) : Prop :=
  (∀ q ∈ bs, q.2.ep ≤ s.2.ep) ∧
  (∀ S0 : LStks, (l, S0.freeze) ∈ bs → Reach g orig dp (g.get (A2 l), S0.freeze) s) ∧
  Reach g orig dp (rootSt g) s ∧
  (∀ B1 m S B2, bs = B1 ++ (m, S) :: B2 → m ≠ l → g.kind m = .lam → ∃ T,
    Reach g orig dp (P m, T) s ∧
    ∀ S0 : LStks, (l, S0.freeze) ∈ B2 → Reach g orig dp (g.get (A2 l), S0.freeze) (P m, T))

theorem BHyp0.child {l : NodeId} {bs : List (NodeId × LStks)} {s s' : Endpoint × LStks}
    (h : BHyp0 g orig dp l bs s) (hc : Child g orig dp s' s) : BHyp0 g orig dp l bs s' :=
  ⟨fun q hq => le_trans (h.1 q hq) hc.epMono.1, fun S0 hS => (h.2.1 S0 hS).child hc,
    h.2.2.1.child hc, fun B1 m S B2 he hml hk => by
      obtain ⟨T, r1, r2⟩ := h.2.2.2 B1 m S B2 he hml hk
      exact ⟨T, r1.child hc, r2⟩⟩

section Sim

variable {a l : NodeId}

/-- **The depth-0 β simulation.** -/
theorem beta0_sim (c : BetaCtx g a l) (hpr : Pristine0 g orig dp a l)
    (hda : dp a = false) (hdl : dp l = false)
    (hdn : dp g.size = true) (hdn1 : dp (g.size + 1) = true)
    (huniq : ∀ m, m ≠ a → g.kind m = .app → ∀ cs,
      Relation.ReflTransGen (Child g orig dp) (A1 m, cs) (g.get (P 0), {}) → ∀ bs b,
      ¬ RB g orig dp wlab (g.get (P m)) (wlab (P m)) (cs.fz (dp m)) bs (.lam (wlab (P a)) b))
    {e : Endpoint} {acc : Label} {cs : LStks} {bs : List (NodeId × LStks)} {u : LTerm}
    (h : RB g orig dp wlab e acc cs bs u) :
    BHyp0 g orig dp l bs (e, cs) → ∀ bs' σ, BEnv0 g orig dp wlab a l bs bs' σ →
      (e ≠ P l → RB (betaWires g a l) orig dp (wlabBeta g wlab a l) (imgB (betaBM g a l) e) acc cs
        bs' ((LTerm.lFullStep (wlab (P a)) u).psubst σ)) ∧
      (e = P l → ∀ c0, cs = c0.freeze → Reach g orig dp (rootSt g) (A1 a, c0) →
        (∀ q ∈ bs, q.2.ep ≤ c0.ep) →
        ∀ A, RB (betaWires g a l) orig dp (wlabBeta g wlab a l)
          (imgB (betaBM g a l) (g.get (A2 a))) (wlab (A2 a)) cs bs' A →
        ∃ B, u = .lam acc B ∧ RB (betaWires g a l) orig dp (wlabBeta g wlab a l)
          (imgB (betaBM g a l) (g.get (A2 l))) (wlab (A2 l)) cs.freeze bs'
          ((LTerm.lFullStep (wlab (P a)) B).psubst
            (LTerm.consS (A.addLabel [.under (wlab (P a))]) σ))) := by
  induction h with
  | @lam_prin e acc cs bs b hk hp hb ih =>
    intro hH bs' σ E
    obtain ⟨m, pt⟩ := e
    simp only at hp hk hb ih ⊢
    subst hp
    have hlt : m < g.size := lt_size_of_kind' c.wf (by rw [hk]; simp)
    have hma : m ≠ a := fun h => by rw [h, c.ha] at hk; cases hk
    have hc : Child g orig dp (g.get (A2 m), cs.fz (dp m)) (⟨m, .prin⟩, cs) :=
      Child.lam_prin (e := ⟨m, .prin⟩) hk rfl
    have hA2 : g.get (A2 m) ≠ P l := c.get_ne_Pl (act' c.wf (by simp [A2, hk, Kind.hasPort]))
      (by simp [A2, P])
    have hep : ∀ q ∈ (m, cs.fz (dp m)) :: bs, q.2.ep ≤ (cs.fz (dp m)).ep := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact le_refl _
      · exact (hH.child hc).1 q hq
    refine ⟨fun hne => ?_, fun he => ?_⟩
    · have hml : m ≠ l := fun h => hne (by rw [h]; rfl)
      have hBH : BHyp0 g orig dp l ((m, cs.fz (dp m)) :: bs) (g.get (A2 m), cs.fz (dp m)) := by
        refine ⟨hep, fun S0 hS => ?_, (hH.child hc).2.2.1, ?_⟩
        · rcases List.mem_cons.mp hS with h | hS
          · exact absurd (congrArg Prod.fst h).symm hml
          · exact (hH.child hc).2.1 S0 hS
        · intro B1 m' S' B2 he hml' hk'
          cases B1 with
          | nil =>
            simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at he
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
            exact ⟨cs, .single hc, fun S0 hS => hH.2.1 S0 hS⟩
          | cons x B1 =>
            simp only [List.cons_append, List.cons.injEq] at he
            exact (hH.child hc).2.2.2 B1 m' S' B2 he.2 hml' hk'
      have ih' := (ih hBH _ _ (BEnv0.keep (T := cs) hml hk (fun S0 hS => hH.2.1 S0 hS) E)).1 hA2
      rw [c.img_out ⟨hma, hml⟩]
      simp only [LTerm.lFullStep, LTerm.psubst_lam]
      refine .lam_prin (by rw [c.kind_old hlt hma hml]; exact hk) rfl ?_
      rw [c.get_old (x := A2 m) hlt, wlabBeta_old (x := A2 m) hlt]
      exact ih'
    · have hml : m = l := congrArg Endpoint.node he
      intro c0 hcs hr hle A hA
      have hfz : cs.fz (dp m) = c0.freeze.freeze := by rw [hml, hdl, hcs]; rfl
      have E2 : BEnv0 g orig dp wlab a l ((m, cs.fz (dp m)) :: bs) bs'
          (LTerm.consS (A.addLabel [.under (wlab (P a))]) σ) := by
        rw [hfz, hml]
        exact BEnv0.sub hr hle E (by rw [← hcs]; exact hA)
      have hBH : BHyp0 g orig dp l ((m, cs.fz (dp m)) :: bs) (g.get (A2 m), cs.fz (dp m)) := by
        refine ⟨hep, fun S0 hS => ?_, (hH.child hc).2.2.1, ?_⟩
        · rcases List.mem_cons.mp hS with h | hS
          · have h2 := congrArg Prod.snd h
            simp only at h2
            rw [h2, hml]; exact .refl
          · exact (hH.child hc).2.1 S0 hS
        · intro B1 m' S' B2 he hml' hk'
          cases B1 with
          | nil =>
            simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at he
            exact absurd (he.1.1 ▸ hml) hml'
          | cons x B1 =>
            simp only [List.cons_append, List.cons.injEq] at he
            exact (hH.child hc).2.2.2 B1 m' S' B2 he.2 hml' hk'
      have ih' := (ih hBH _ _ E2).1 hA2
      refine ⟨b, rfl, ?_⟩
      have hfz' : cs.fz (dp m) = cs.freeze := by rw [hml, hdl]; rfl
      rw [hfz', hml] at ih'
      exact ih'
  | @lam_var e acc cs bs idx hk hp hl hx =>
    intro hH bs' σ E
    obtain ⟨m, pt⟩ := e
    simp only at hp hk hl hx ⊢
    subst hp
    refine ⟨fun _ => ?_, fun he => absurd (congrArg Endpoint.port he) (by simp [P])⟩
    have hlt : m < g.size := lt_size_of_kind' c.wf (by rw [hk]; simp)
    have hma : m ≠ a := fun h => by rw [h, c.ha] at hk; cases hk
    simp only [LTerm.lFullStep, LTerm.psubst_var]
    by_cases hml : m = l
    · -- an occurrence of the contracted variable: transplant the argument
      rw [hml] at hl
      have hmem : ∃ x, (l, x) ∈ bs := by
        rw [lookupBinder_or, lookupExact_strip_eq, lookupSuffix_strip_eq] at hl
        cases h0 : firstIdx (fun p => p.1 = l ∧ p.2.bools.strip = cs.bools.strip) bs 0 with
        | some j =>
          obtain ⟨y, hy, hy1, -⟩ := firstIdx_mem h0
          exact ⟨y.2, by rw [← hy1]; exact hy⟩
        | none =>
          rw [h0, Option.none_or] at hl
          obtain ⟨y, hy, hy1, -⟩ := firstIdx_mem hl
          exact ⟨y.2, by rw [← hy1]; exact hy⟩
      obtain ⟨x, hx⟩ := hmem
      obtain ⟨Bk, c0, bs_r, bs'_r, A, h1, h2, hBk, hr, hle, hA, hσ⟩ := E.occ hx
      have hro : Reach g orig dp (g.get (A2 l), c0.freeze.freeze) (A1 l, cs) := by
        have := hH.2.1 c0.freeze (by rw [h1]; simp)
        rw [hml] at this; exact this
      obtain ⟨hs1, hall⟩ := hpr.occ c0 hr cs hro
      -- the lookup finds the topmost entry of `l`
      have hidx : idx = Bk.length := by
        have hpx : (l, c0.freeze.freeze).1 = l ∧
            (c0.freeze.freeze).bools.strip = cs.bools.strip := by
          refine ⟨rfl, ?_⟩
          rw [strip_eq, strip_eq, hall]; simp [LStks.all, LStks.freeze]
        have hex : firstIdx (fun p => p.1 = l ∧ p.2.bools.strip = cs.bools.strip) bs 0 =
            some Bk.length := by
          rw [h1, firstIdx_append, firstIdx_none (fun y hy h => (hBk y hy).1 h.1), Option.none_or]
          simp [firstIdx, hpx.2]
        rw [lookupBinder_or, lookupExact_strip_eq, hex, Option.some_or] at hl
        exact (Option.some.inj hl).symm
      -- the transplant
      obtain ⟨Z, hZ1, hZ2⟩ := hro.vz
      have hep : (c0.freeze.freeze).ep ≤ cs.ep := hro.epMono.1
      have hR := hpr.arg_out c0 hr
      have himg : imgB (betaBM g a l) (g.get (A2 a)) = g.get (A2 a) :=
        c.img_out ⟨(hR _ .refl).2.1, (hR _ .refl).2.2⟩
      have hTR : TRel ⟨c0.freeze.ep, [], 0, cs.ep - c0.freeze.ep, Z, c0.freeze.vz⟩
          c0.freeze cs := by
        refine ⟨?_, ?_, ?_, ⟨[], by simp, ?_⟩⟩
        · simp [hs1, LStks.freeze]
        · rw [hall]; simp [LStks.all, LStks.freeze]
        · simp only [LStks.freeze] at hep ⊢; omega
        · simp only at hZ1; rw [hZ1]; simp [LStks.freeze]
      have hO : TOut (betaWires g a l) orig dp Z Bk (g.get (A2 a), c0.freeze) := by
        intro s hs
        have hs' := c.reach_old hR hs
        obtain ⟨hslt, hsa, hsl⟩ := hR s hs'
        refine ⟨fun p hp hpn => ?_, fun lvl hkd hlv hd ho => ?_⟩
        · obtain ⟨-, hpk, -⟩ := hBk p hp
          obtain ⟨B1, B2', hB⟩ := List.append_of_mem hp
          have hsplit : bs = B1 ++ p :: (B2' ++ (l, c0.freeze.freeze) :: bs_r) := by
            rw [h1, hB]; simp
          obtain ⟨T', hT1, hT2⟩ := hH.2.2.2 B1 p.1 p.2 _ hsplit (hBk p hp).1 hpk
          have hT1' : Reach g orig dp (P p.1, T') (A1 l, cs) := by
            have := hT1; rw [hml] at this; exact this
          exact hpr.lam_sep c0 hr p.1 T' cs s (hT2 c0.freeze (by simp)) hT1' hpk hs' hpn.symm
        · rw [c.kind_old hslt hsa hsl, hlv] at hkd
          obtain ⟨s'', g1, g1', g2, g3⟩ := hZ2 _ ho
          exact hpr.d0_sep c0 hr cs s'' s g1 g1' g2 hs' ⟨hkd, hd⟩ g3
      rw [himg] at hA
      have hw := RB.transplant (B' := Bk) hA [] bs'_r cs [] rfl hTR .nil
        (fun r hr' => by have := hle r hr'; simp only [LStks.freeze]; omega) hO (le_refl _)
      simp only [List.nil_append, List.length_nil] at hw
      have hw2 := hw.addLabel (acc ++ [.under (wlab (P a))])
      have he : (⟨m, .aux1⟩ : Endpoint) = A1 l := by rw [hml]; rfl
      rw [he, c.img_A1l, hidx, hσ, h2, LTerm.shift_addLabel', EAL1.LTerm.addLabel_addLabel]
      refine .wire_aux c.kind_n1 rfl ?_
      rw [show (A1 (g.size + 1)).node = g.size + 1 from rfl, c.get_Pn1, wlabBeta_Pn1, hdn1,
        LStks.fz_true, ← List.append_assoc, himg]
      exact hw2
    · rw [c.img_out ⟨hma, hml⟩]
      rw [lookupBinder_or, lookupExact_strip_eq, lookupSuffix_strip_eq] at hl
      have tE := E.transfer hml (fun p => p.1 = m ∧ p.2.bools.strip = cs.bools.strip)
        (fun x h => h.1)
      have tS := E.transfer hml (fun p => p.1 = m ∧
        p.2.bools.strip.s0 <:+ cs.bools.strip.s0 ∧ p.2.bools.strip.s1 <:+ cs.bools.strip.s1)
        (fun x h => h.1)
      have tL := E.transfer hml (fun p => p.1 = m ∧ p.2 = cs) (fun x h => h.1)
      obtain ⟨j', hj', hσ⟩ : ∃ j', lookupBinder m cs.bools.strip (stripBs bs') = some j' ∧
          σ idx = .var [] j' := by
        rw [lookupBinder_or, lookupExact_strip_eq, lookupSuffix_strip_eq]
        cases h0 : firstIdx (fun p => p.1 = m ∧ p.2.bools.strip = cs.bools.strip) bs 0 with
        | some j =>
          rw [h0] at hl; cases hl
          obtain ⟨j', h1, h2⟩ := tE.1 _ h0
          exact ⟨j', by rw [h1]; rfl, h2⟩
        | none =>
          rw [h0, Option.none_or] at hl
          obtain ⟨j', h1, h2⟩ := tS.1 _ hl
          exact ⟨j', by rw [tE.2 h0, Option.none_or, h1], h2⟩
      rw [hσ]
      show RB _ _ _ _ _ _ _ _ (.var (acc ++ []) j')
      rw [List.append_nil]
      refine .lam_var (by rw [c.kind_old hlt hma hml]; exact hk) rfl hj' (fun hd => ?_)
      have := hx hd
      rw [lookupExactL_eq] at this ⊢
      obtain ⟨j'', h1, h2⟩ := tL.1 _ this
      rw [hσ] at h2
      cases h2
      exact h1
  | @app e acc cs bs f x hk hp hf hx ihf ihx =>
    intro hH bs' σ E
    obtain ⟨m, pt⟩ := e
    simp only at hp hk hf hx ihf ihx ⊢
    subst hp
    refine ⟨fun _ => ?_, fun he => absurd (congrArg Endpoint.port he) (by simp [P])⟩
    have hlt : m < g.size := lt_size_of_kind' c.wf (by rw [hk]; simp)
    have hml : m ≠ l := fun h => by rw [h, c.hl] at hk; cases hk
    have hcf : Child g orig dp (g.get (P m), cs.fz (dp m)) (⟨m, .aux1⟩, cs) :=
      Child.app_f (e := ⟨m, .aux1⟩) hk rfl
    have hcx : Child g orig dp (g.get (A2 m), cs.fz (dp m)) (⟨m, .aux1⟩, cs) :=
      Child.app_a (e := ⟨m, .aux1⟩) hk rfl
    have hX := (ihx (hH.child hcx) bs' σ E).1
      (c.get_ne_Pl (act' c.wf (by simp [A2, hk, Kind.hasPort])) (by simp [A2, P]))
    by_cases hma : m = a
    · subst hma
      have hgP : g.get (P m) = P l := c.pair.pu
      have hfz : cs.fz (dp m) = cs.freeze := by rw [hda]; rfl
      rw [hfz] at hX hcf ihf
      obtain ⟨B, rfl, hB⟩ := (ihf (hH.child hcf) bs' σ E).2 hgP cs rfl hH.2.2.1 hH.1 _ hX
      -- the body, read two epochs later in the old net, is read on `cs` itself
      have hTR : TRel ⟨cs.freeze.freeze.ep, cs.s1, 2, 0, [], []⟩ cs.freeze.freeze cs := by
        refine ⟨?_, ?_, ?_, ⟨cs.vz, by simp [LStks.freeze], by simp⟩⟩
        · simp [LStks.freeze]
        · simp [LStks.all, LStks.freeze]
        · simp [LStks.freeze]
      have hlate : ∀ r ∈ bs', r.2.ep < cs.freeze.freeze.ep := fun r hr => by
        have : r.2.ep ≤ cs.ep := hH.1 r (E.mem r hr)
        simp only [LStks.freeze]; omega
      have hO : TOut (betaWires g m l) orig dp [] []
          (imgB (betaBM g m l) (g.get (A2 l)), cs.freeze.freeze) := by
        intro s _
        exact ⟨fun p hp => by simp at hp, fun _ _ _ _ h => by simp at h⟩
      have hb2 := RB.transplant (B' := []) hB [] bs' cs [] rfl hTR .nil hlate hO (le_refl _)
      simp only [List.nil_append, List.length_nil, LTerm.shift_zero'] at hb2
      rw [lFullStep_app_redex, LTerm.psubst_addLabel, LTerm.substLBeta_psubst,
        LTerm.psubst_addLabel]
      rw [show (⟨m, .aux1⟩ : Endpoint) = A1 m from rfl, c.img_A1a]
      refine .wire_prin c.kind_n rfl ?_
      rw [show (P g.size).node = g.size from rfl, c.get_A1n, wlabBeta_A1n, hdn, LStks.fz_true,
        ← List.append_assoc]
      exact hb2.addLabel _
    · have hF := (ihf (hH.child hcf) bs' σ E).1
        (c.get_ne_Pl (act' c.wf (by simp [P, hk, Kind.hasPort]))
          (fun h => hma (congrArg Endpoint.node h)))
      rw [lFullStep_app_of _ _ _ _ (fun B heq => huniq m hma hk _ hH.2.2.1 _ B (heq ▸ hf)),
        LTerm.psubst_app, c.img_out ⟨hma, hml⟩]
      refine .app (by rw [c.kind_old hlt hma hml]; exact hk) rfl ?_ ?_
      · rw [c.get_old (x := P m) hlt, wlabBeta_old (x := P m) hlt]; exact hF
      · rw [c.get_old (x := A2 m) hlt, wlabBeta_old (x := A2 m) hlt]; exact hX
  | @fan_aux e acc cs bs u lvl b hk he hn hz hu ih =>
    intro hH bs' σ E
    have hlt : e.node < g.size := lt_size_of_kind' c.wf (by rw [hk]; simp)
    have hma : e.node ≠ a := fun h => by rw [h, c.ha] at hk; cases hk
    have hml : e.node ≠ l := fun h => by rw [h, c.hl] at hk; cases hk
    refine ⟨fun _ => ?_, fun he' => absurd (congrArg Endpoint.node he') hml⟩
    have ih' := (ih (hH.child (.fan_aux hk he)) bs' σ E).1
      (c.get_ne_Pl (act' c.wf (by simp [P, hk, Kind.hasPort]))
        (fun h => hma (congrArg Endpoint.node h)))
    rw [c.img_out ⟨hma, hml⟩]
    refine .fan_aux (by rw [c.kind_old hlt hma hml]; exact hk) he hn hz ?_
    rw [c.get_old (x := P e.node) hlt, wlabBeta_old (x := P e.node) hlt]; exact ih'
  | @fan_prin e acc cs bs u b hk hp hd hu ih =>
    intro hH bs' σ E
    have hlt : e.node < g.size := lt_size_of_kind' c.wf (by rw [hk]; simp)
    have hma : e.node ≠ a := fun h => by rw [h, c.ha] at hk; cases hk
    have hml : e.node ≠ l := fun h => by rw [h, c.hl] at hk; cases hk
    refine ⟨fun _ => ?_, fun he' => absurd (congrArg Endpoint.node he') hml⟩
    have hbl : (branch e.node b).node < g.size := by rw [branch_node]; exact hlt
    have ih' := (ih (hH.child (.fan_prin hk hp)) bs' σ E).1
      (c.get_ne_Pl (act' c.wf (by cases b <;> simp [branch, A1, A2, hk, Kind.hasPort]))
        (by cases b <;> simp [branch, A1, A2, P]))
    rw [c.img_out ⟨hma, hml⟩]
    refine .fan_prin (by rw [c.kind_old hlt hma hml]; exact hk) hp hd ?_
    rw [c.get_old hbl, wlabBeta_old hbl]; exact ih'
  | @sel_aux e acc cs bs u b hk hp hn hu ih =>
    intro hH bs' σ E
    have hlt : e.node < g.size := lt_size_of_kind' c.wf (by rw [hk]; simp)
    have hma : e.node ≠ a := fun h => by rw [h, c.ha] at hk; cases hk
    have hml : e.node ≠ l := fun h => by rw [h, c.hl] at hk; cases hk
    refine ⟨fun _ => ?_, fun he' => absurd (congrArg Endpoint.node he') hml⟩
    have ih' := (ih (hH.child (.sel_aux hk hp)) bs' σ E).1
      (c.get_ne_Pl (act' c.wf (by simp [P, hk, Kind.hasPort]))
        (fun h => hma (congrArg Endpoint.node h)))
    rw [c.img_out ⟨hma, hml⟩]
    refine .sel_aux (by rw [c.kind_old hlt hma hml]; exact hk) hp hn ?_
    rw [c.get_old (x := P e.node) hlt, wlabBeta_old (x := P e.node) hlt]; exact ih'
  | @sel_prin e acc cs bs u b hk hp hd hu ih =>
    intro hH bs' σ E
    have hlt : e.node < g.size := lt_size_of_kind' c.wf (by rw [hk]; simp)
    have hma : e.node ≠ a := fun h => by rw [h, c.ha] at hk; cases hk
    have hml : e.node ≠ l := fun h => by rw [h, c.hl] at hk; cases hk
    refine ⟨fun _ => ?_, fun he' => absurd (congrArg Endpoint.node he') hml⟩
    have ih' := (ih (hH.child (.sel_prin hk hp)) bs' σ E).1
      (c.get_ne_Pl (act' c.wf (by simp [A1, hk, Kind.hasPort])) (by simp [A1, P]))
    rw [c.img_out ⟨hma, hml⟩]
    refine .sel_prin (by rw [c.kind_old hlt hma hml]; exact hk) hp hd ?_
    rw [c.get_old (x := A1 e.node) hlt, wlabBeta_old (x := A1 e.node) hlt]; exact ih'
  | @wire_prin e acc cs bs u hk hp hu ih =>
    intro hH bs' σ E
    have hlt : e.node < g.size := lt_size_of_kind' c.wf (by rw [hk]; simp)
    have hma : e.node ≠ a := fun h => by rw [h, c.ha] at hk; cases hk
    have hml : e.node ≠ l := fun h => by rw [h, c.hl] at hk; cases hk
    refine ⟨fun _ => ?_, fun he' => absurd (congrArg Endpoint.node he') hml⟩
    have ih' := (ih (hH.child (.wire_prin hk hp)) bs' σ E).1
      (c.get_ne_Pl (act' c.wf (by simp [A1, hk, Kind.hasPort])) (by simp [A1, P]))
    rw [c.img_out ⟨hma, hml⟩]
    refine .wire_prin (by rw [c.kind_old hlt hma hml]; exact hk) hp ?_
    rw [c.get_old (x := A1 e.node) hlt, wlabBeta_old (x := A1 e.node) hlt]; exact ih'
  | @wire_aux e acc cs bs u hk hp hu ih =>
    intro hH bs' σ E
    have hlt : e.node < g.size := lt_size_of_kind' c.wf (by rw [hk]; simp)
    have hma : e.node ≠ a := fun h => by rw [h, c.ha] at hk; cases hk
    have hml : e.node ≠ l := fun h => by rw [h, c.hl] at hk; cases hk
    refine ⟨fun _ => ?_, fun he' => absurd (congrArg Endpoint.node he') hml⟩
    have ih' := (ih (hH.child (.wire_aux hk hp)) bs' σ E).1
      (c.get_ne_Pl (act' c.wf (by simp [P, hk, Kind.hasPort]))
        (fun h => hma (congrArg Endpoint.node h)))
    rw [c.img_out ⟨hma, hml⟩]
    refine .wire_aux (by rw [c.kind_old hlt hma hml]; exact hk) hp ?_
    rw [c.get_old (x := P e.node) hlt, wlabBeta_old (x := P e.node) hlt]; exact ih'

/-- The two-wire net reads back the contracted term. -/
theorem betaWires_RB0 (c : BetaCtx g a l) (hpr : Pristine0 g orig dp a l)
    (hda : dp a = false) (hdl : dp l = false)
    (hdn : dp g.size = true) (hdn1 : dp (g.size + 1) = true)
    (huniq : ∀ m, m ≠ a → g.kind m = .app → ∀ cs,
      Relation.ReflTransGen (Child g orig dp) (A1 m, cs) (g.get (P 0), {}) → ∀ bs b,
      ¬ RB g orig dp wlab (g.get (P m)) (wlab (P m)) (cs.fz (dp m)) bs (.lam (wlab (P a)) b))
    {u : LTerm} (hrb : RB g orig dp wlab (g.get (P 0)) (wlab (P 0)) {} [] u) :
    RB (betaWires g a l) orig dp (wlabBeta g wlab a l) ((betaWires g a l).get (P 0))
      ((wlabBeta g wlab a l) (P 0)) {} [] (LTerm.lFullStep (wlab (P a)) u) := by
  have h0 : (P 0).node < g.size := c.wf.root_pos
  have ha0 := (nd_of_kind c.wf c.ha (by simp)).2
  have hne : g.get (P 0) ≠ P l :=
    c.get_ne_Pl (act' c.wf (by simp [P, c.wf.root_kind, Kind.hasPort]))
      (fun h => ha0 (congrArg Endpoint.node h).symm)
  have := (beta0_sim c hpr hda hdl hdn hdn1 huniq hrb
    ⟨fun _ h => (by cases h), fun _ h => (by cases h), .refl,
      fun B1 _ _ _ he => absurd he (by cases B1 <;> simp)⟩ [] LTerm.idS .nil).1 hne
  rw [LTerm.psubst_idS] at this
  rw [c.get_old h0, wlabBeta_old h0]
  exact this

/-- **A depth-0 β step preserves the readback up to `lFullStep`**, given `Pristine0`. -/
theorem stepBeta0_RB (c : BetaCtx g a l) (hpr : Pristine0 g orig dp a l)
    (hda : dp a = false) (hdl : dp l = false)
    (hdn : dp g.size = true) (hdn1 : dp (g.size + 1) = true)
    (huniq : ∀ m, m ≠ a → g.kind m = .app → ∀ cs,
      Relation.ReflTransGen (Child g orig dp) (A1 m, cs) (g.get (P 0), {}) → ∀ bs b,
      ¬ RB g orig dp wlab (g.get (P m)) (wlab (P m)) (cs.fz (dp m)) bs (.lam (wlab (P a)) b))
    {u : LTerm} (hrb : RB g orig dp wlab (g.get (P 0)) (wlab (P 0)) {} [] u) :
    ∃ wlab', RB (g.stepBeta a l) orig dp wlab' ((g.stepBeta a l).get (P 0)) (wlab' (P 0)) {} []
      (LTerm.lFullStep (wlab (P a)) u) := by
  have hg1 := c.wires_wf
  have hk1 := c.kind_n
  have hk2 := c.kind_n1
  have hg2 := elimWire_wf hg1 hk1
  have hk2' : ((betaWires g a l).elimWire g.size).kind (g.size + 1) = .wire := by
    rw [elimWire_kind, if_neg (by nomega)]; exact hk2
  have r1 := betaWires_RB0 c hpr hda hdl hdn hdn1 huniq hrb
  have r2 := RB.transfer_root (elimWire_gadget hg1 hk1 hdn)
    (noterm_of_kind (In := (· = g.size)) (fun i hi => by subst hi; simp [hk1])) hg1
    (by have := c.wf.root_pos; nomega) r1
  have r3 := RB.transfer_root (elimWire_gadget hg2 hk2' hdn1)
    (noterm_of_kind (In := (· = g.size + 1)) (fun i hi => by subst hi; simp [hk2'])) hg2
    (by nomega) r2
  exact ⟨_, r3⟩

end Sim

end Net
end SL2
end LambdaEval
