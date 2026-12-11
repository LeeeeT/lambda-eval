import LambdaEval.Proofs.SL2.Weaken
import LambdaEval.Proofs.SL2.NoRepeat

/-!
# Readback Through a Depth-1 β Step

`@ ⋈ λ` with both nodes of depth 1 is a `replace` by two wires followed by `elimWire` twice.
The wire `n` joins the parent of `@` to the body of `λ` and carries the label
`[over α] ++ wlab (A2 l)`; the wire `n + 1` joins the occurrences of the variable to the argument
and carries `[under α] ++ wlab (A2 a)`, where `α = wlab (P a)`.

The simulation goes by induction on the old derivation. Binder entries of `l` become entries of a
substitution (`BEnv`): each holds the new-net derivation of the argument read at that visit. At an
occurrence, the lookup is exact (`l` has depth 1), so the occurrence's stack is the stack at `a`
and only the binder list differs: `RB.weaken` moves the stored derivation there. The capture
condition of `RB.weaken` comes from `RB.not_cycle`.
-/

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace LambdaEval
namespace SL2
namespace Net

open EAL1 (Label LTerm Letter)

local macro "nomega" : tactic => `(tactic| ((try simp only [LambdaEval.SL2.NodeId] at *); omega))

variable {g : Net} {orig : NodeId → Nat} {dp : NodeId → Bool} {wlab : Endpoint → Label}

/-! ## Label prefixes -/

/-- Prefixing the starting label prefixes the label of the result. -/
theorem RB.addLabel (p : Label) {e : Endpoint} {acc : Label} {cs : LStks}
    {bs : List (NodeId × LStks)} {u : LTerm} (h : RB g orig dp wlab e acc cs bs u) :
    RB g orig dp wlab e (p ++ acc) cs bs (u.addLabel p) := by
  induction h with
  | lam_prin hk hp hb _ => exact .lam_prin hk hp hb
  | lam_var hk hp hl hx => exact .lam_var hk hp hl hx
  | app hk hp hf ha _ _ => exact .app hk hp hf ha
  | fan_aux hk he hn hz _ ih => exact .fan_aux hk he hn hz (by rw [List.append_assoc]; exact ih)
  | fan_prin hk hp hd _ ih => exact .fan_prin hk hp hd (by rw [List.append_assoc]; exact ih)
  | sel_aux hk hp hn _ ih => exact .sel_aux hk hp hn (by rw [List.append_assoc]; exact ih)
  | sel_prin hk hp hd _ ih => exact .sel_prin hk hp hd (by rw [List.append_assoc]; exact ih)
  | wire_prin hk hp _ ih => exact .wire_prin hk hp (by rw [List.append_assoc]; exact ih)
  | wire_aux hk hp _ ih => exact .wire_aux hk hp (by rw [List.append_assoc]; exact ih)

/-! ## Moves keep the frozen part within an epoch -/

/-- What a move preserves: the epoch never decreases, and within an epoch the frozen part and the
`vz` record do not change. -/
def EpMono (S S' : LStks) : Prop :=
  S.ep ≤ S'.ep ∧ (S'.ep = S.ep → S'.fr = S.fr ∧ S'.vz = S.vz)

theorem EpMono.trans {S S' S'' : LStks} (h1 : EpMono S S') (h2 : EpMono S' S'') : EpMono S S'' :=
  ⟨le_trans h1.1 h2.1, fun he => by
    have e1 : S'.ep = S.ep := le_antisymm (he ▸ h2.1) h1.1
    have e2 : S''.ep = S'.ep := by omega
    rw [(h2.2 e2).1, (h2.2 e2).2, (h1.2 e1).1, (h1.2 e1).2]; exact ⟨rfl, rfl⟩⟩

theorem EpMono.fz (d : Bool) (S : LStks) : EpMono S (S.fz d) := by
  cases d
  · refine ⟨by simp [LStks.freeze], fun h => by simp [LStks.freeze] at h⟩
  · exact ⟨le_refl _, fun _ => ⟨rfl, rfl⟩⟩

theorem EpMono.push (S : LStks) (lvl : Bool) (x : Ent) : EpMono S (S.push lvl x) := by
  unfold LStks.push; split
  · exact ⟨le_refl _, fun _ => ⟨rfl, rfl⟩⟩
  · exact ⟨le_refl _, fun _ => ⟨rfl, rfl⟩⟩

theorem EpMono.pop (S : LStks) (x : Ent) : EpMono (S.push true x) S :=
  ⟨le_refl _, fun _ => ⟨rfl, rfl⟩⟩

/-- A `Δ⁰` note only happens together with a freeze. -/
theorem EpMono.fan_aux (S : LStks) (lvl d : Bool) (x : Ent) (o : Nat) :
    EpMono S (((S.fz d).push lvl x).note (lvl || d) o) := by
  cases lvl <;> cases d
  · refine ⟨by simp [LStks.note, LStks.push, LStks.freeze], fun h => ?_⟩
    simp [LStks.note, LStks.push, LStks.freeze] at h
  · simp only [Bool.or_true, LStks.note_true]; exact (EpMono.fz _ _).trans (EpMono.push _ _ _)
  · simp only [Bool.true_or, LStks.note_true]; exact (EpMono.fz _ _).trans (EpMono.push _ _ _)
  · simp only [Bool.or_true, LStks.note_true]; exact (EpMono.fz _ _).trans (EpMono.push _ _ _)

theorem Child.epMono {s s' : Endpoint × LStks} (h : Child g orig dp s' s) : EpMono s.2 s'.2 := by
  cases h with
  | lam_prin => exact EpMono.fz _ _
  | app_f => exact EpMono.fz _ _
  | app_a => exact EpMono.fz _ _
  | fan_aux => exact EpMono.fan_aux _ _ _ _ _
  | fan_prin => exact EpMono.pop _ _
  | sel_aux => exact (EpMono.fz _ _).trans (EpMono.push _ _ _)
  | sel_prin => exact EpMono.pop _ _
  | wire_prin => exact EpMono.fz _ _
  | wire_aux => exact EpMono.fz _ _

theorem TransGen.epMono {s s' : Endpoint × LStks}
    (h : Relation.TransGen (Child g orig dp) s' s) : EpMono s.2 s'.2 := by
  induction h with
  | single h => exact h.epMono
  | tail _ h ih => exact h.epMono.trans ih

/-- Two stacks with the same entries, epoch, frozen part and record are equal. -/
theorem LStks.eq_of' {S S' : LStks} (ha : S.all = S'.all) (he : S.ep = S'.ep) (hf : S.fr = S'.fr)
    (hv : S.vz = S'.vz) : S = S' := by
  obtain ⟨s1, fr, ep, vz⟩ := S; obtain ⟨s1', fr', ep', vz'⟩ := S'
  simp only [LStks.all] at ha hf he hv
  subst hf he hv
  rw [List.append_cancel_right ha]

/-! ## First-match lookups -/

/-- The first index (from `i`) whose entry satisfies `p`. -/
def firstIdx {α : Type} (p : α → Prop) [DecidablePred p] : List α → Nat → Option Nat
  | [], _ => none
  | x :: r, i => if p x then some i else firstIdx p r (i + 1)

theorem firstIdx_add {α : Type} (p : α → Prop) [DecidablePred p] :
    ∀ (L : List α) (i k : Nat), firstIdx p L (i + k) = (firstIdx p L i).map (· + k)
  | [], _, _ => rfl
  | x :: r, i, k => by
    unfold firstIdx
    split
    · rfl
    · rw [show i + k + 1 = (i + 1) + k by omega]; exact firstIdx_add p r (i + 1) k

theorem firstIdx_cons {α : Type} (p : α → Prop) [DecidablePred p] (x : α) (r : List α) :
    firstIdx p (x :: r) 0 = if p x then some 0 else (firstIdx p r 0).map (· + 1) := by
  rw [firstIdx]; split
  · rfl
  · rw [show (0 + 1) = 0 + 1 from rfl, firstIdx_add]

theorem lookupExact_strip_eq (m : NodeId) (st : Stks) :
    ∀ (L : List (NodeId × LStks)) (i : Nat),
      lookupExact m st (stripBs L) i = firstIdx (fun p => p.1 = m ∧ p.2.bools.strip = st) L i
  | [], _ => rfl
  | q :: r, i => by
    simp only [stripBs_cons, lookupExact, firstIdx]
    by_cases h : q.1 = m ∧ q.2.bools.strip = st
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, lookupExact_strip_eq m st r]

theorem lookupSuffix_strip_eq (m : NodeId) (st : Stks) :
    ∀ (L : List (NodeId × LStks)) (i : Nat),
      lookupSuffix m st (stripBs L) i = firstIdx (fun p => p.1 = m ∧
        p.2.bools.strip.s0 <:+ st.s0 ∧ p.2.bools.strip.s1 <:+ st.s1) L i
  | [], _ => rfl
  | q :: r, i => by
    simp only [stripBs_cons, lookupSuffix, firstIdx]
    by_cases h : q.1 = m ∧ q.2.bools.strip.s0 <:+ st.s0 ∧ q.2.bools.strip.s1 <:+ st.s1
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, lookupSuffix_strip_eq m st r]

theorem lookupExactL_eq (m : NodeId) (st : LStks) :
    ∀ (L : List (NodeId × LStks)) (i : Nat),
      lookupExactL m st L i = firstIdx (fun p => p.1 = m ∧ p.2 = st) L i
  | [], _ => rfl
  | q :: r, i => by
    simp only [lookupExactL, firstIdx]
    by_cases h : q.1 = m ∧ q.2 = st
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, lookupExactL_eq m st r]

theorem firstIdx_mem {α : Type} {p : α → Prop} [DecidablePred p] :
    ∀ {L : List α} {i j : Nat}, firstIdx p L i = some j → ∃ x ∈ L, p x
  | [], _, _, h => by simp [firstIdx] at h
  | x :: r, i, j, h => by
    unfold firstIdx at h
    split at h
    · exact ⟨x, List.mem_cons_self .., by assumption⟩
    · obtain ⟨y, hy, hp⟩ := firstIdx_mem h; exact ⟨y, List.mem_cons_of_mem _ hy, hp⟩

/-! ## Shifts -/

theorem LTerm.shift_zero' (t : LTerm) : t.shift 0 0 = t := by
  have : Term.shiftRen 0 0 = id := by funext k; simp [Term.shiftRen]
  rw [LTerm.shift, this, LTerm.rename_eq_psubst]
  exact LTerm.psubst_idS t

theorem LTerm.shift_shift0 (t : LTerm) (a b : Nat) : (t.shift a 0).shift b 0 = t.shift (a + b) 0 := by
  simp only [LTerm.shift, LTerm.rename_comp]
  apply LTerm.rename_ext; intro k; simp [Term.shiftRen]; omega

/-! ## `lFullStep` on applications that are not `α`-redexes -/

theorem lFullStep_app_of (α : Label) (acc : Label) (f x : LTerm) (hf : ∀ b, f ≠ .lam α b) :
    LTerm.lFullStep α (.app acc f x) = .app acc (LTerm.lFullStep α f) (LTerm.lFullStep α x) := by
  cases f with
  | lam lLam b =>
    have : lLam ≠ α := fun h => hf b (by rw [h])
    simp [LTerm.lFullStep, this]
  | var => rfl
  | app => rfl

theorem lFullStep_app_redex (α acc : Label) (b x : LTerm) :
    LTerm.lFullStep α (.app acc (.lam α b) x) =
      ((LTerm.lFullStep α b).substLBeta 0 ((LTerm.lFullStep α x).addLabel [.under α])).addLabel
        (acc ++ [.over α]) := by
  simp [LTerm.lFullStep]

/-! ## The two-wire net -/

def betaBM (g : Net) (a l : NodeId) : List (Endpoint × Endpoint) :=
  [(A1 a, P g.size), (A2 l, A1 g.size), (A2 a, P (g.size+1)), (A1 l, A1 (g.size+1))]

/-- The intermediate net: the redex replaced by two wires. -/
def betaWires (g : Net) (a l : NodeId) : Net := g.replace [a, l] [.wire, .wire] [] (betaBM g a l)

theorem stepBeta_eq (a l : NodeId) :
    g.stepBeta a l = ((betaWires g a l).elimWire g.size).elimWire (g.size + 1) := rfl

/-- Labels of the intermediate net. -/
def wlabBeta (g : Net) (wlab : Endpoint → Label) (a l : NodeId) (x : Endpoint) : Label :=
  if x = A1 g.size then [.over (wlab (P a))] ++ wlab (A2 l)
  else if x = P (g.size+1) then [.under (wlab (P a))] ++ wlab (A2 a)
  else wlab x

section BetaNet

variable {a l : NodeId}

/-- Facts about a `@ ⋈ λ` pair. -/
structure BetaCtx (g : Net) (a l : NodeId) : Prop where
  wf : g.WellFormed
  ha : g.kind a = .app
  hl : g.kind l = .lam
  pair : g.PairHyp a l

namespace BetaCtx

variable (c : BetaCtx g a l)
include c

theorem a_lt : a < g.size := (nd_of_kind c.wf c.ha (by simp)).1
theorem l_lt : l < g.size := (nd_of_kind c.wf c.hl (by simp)).1
theorem ne : a ≠ l := c.pair.ne

theorem ok : ReplaceOK g [a, l] [.wire, .wire] [] (betaBM g a l) := by
  obtain ⟨hne, hpr, hpr'⟩ := c.pair
  have hne' := Ne.symm hne
  obtain ⟨hal, ha0⟩ := nd_of_kind c.wf c.ha (by simp)
  obtain ⟨hll, hl0⟩ := nd_of_kind c.wf c.hl (by simp)
  have ha := c.ha; have hl := c.hl
  unfold betaBM
  replace_ok

theorem keys_nd : ((betaBM g a l).map Prod.fst).Nodup := c.ok.keys_nodup

theorem vals_nd : ((betaBM g a l).map Prod.snd).Nodup :=
  (List.nodup_append.mp c.ok.new_nodup).2.1

theorem img_A1a : imgB (betaBM g a l) (A1 a) = P g.size :=
  imgB_of_mem c.keys_nd (by simp [betaBM])

theorem img_A1l : imgB (betaBM g a l) (A1 l) = A1 (g.size + 1) :=
  imgB_of_mem c.keys_nd (by simp [betaBM])

theorem img_out {y : Endpoint} (hy : y.node ≠ a ∧ y.node ≠ l) : imgB (betaBM g a l) y = y := by
  apply imgB_of_not_key
  simp only [betaBM, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
  rintro (rfl | rfl | rfl | rfl) <;> simp_all [A1, A2]

theorem get_old {x : Endpoint} (hx : x.node < g.size) :
    (betaWires g a l).get x = imgB (betaBM g a l) (g.get x) := replace_get_old hx

theorem get_A1n : (betaWires g a l).get (A1 g.size) = imgB (betaBM g a l) (g.get (A2 l)) :=
  replace_get_bm (by simp [A1]) (lookupI_eq_none (by simp [iEnds]))
    (revB_eq_of_mem c.vals_nd (by simp [betaBM]))

theorem get_Pn1 : (betaWires g a l).get (P (g.size + 1)) = imgB (betaBM g a l) (g.get (A2 a)) :=
  replace_get_bm (by simp [P]) (lookupI_eq_none (by simp [iEnds]))
    (revB_eq_of_mem c.vals_nd (by simp [betaBM, A1, A2, P]))

theorem hD : ∀ d ∈ [a, l], d < g.size := by simp [c.a_lt, c.l_lt]

theorem kind_n : (betaWires g a l).kind g.size = .wire := by
  rw [← Nat.add_zero g.size]; exact replace_kind_new c.hD 0

theorem kind_n1 : (betaWires g a l).kind (g.size + 1) = .wire := replace_kind_new c.hD 1

theorem kind_old {i : NodeId} (hi : i < g.size) (ha : i ≠ a) (hl : i ≠ l) :
    (betaWires g a l).kind i = g.kind i := by
  show (g.replace _ _ _ _).kind i = _
  rw [replace_kind, if_neg (by simp [ha, hl]), if_neg (by nomega)]

theorem wires_wf : (betaWires g a l).WellFormed := replace_wf c.wf c.ok

end BetaCtx

theorem wlabBeta_old {a l : NodeId} {x : Endpoint} (hx : x.node < g.size) :
    wlabBeta g wlab a l x = wlab x := by
  unfold wlabBeta
  have h1 : x ≠ A1 g.size := fun e => by rw [e] at hx; exact Nat.lt_irrefl _ hx
  have h2 : x ≠ P (g.size+1) := fun e => by rw [e] at hx; simp [P] at hx
  simp [h1, h2]

theorem wlabBeta_A1n {a l : NodeId} :
    wlabBeta g wlab a l (A1 g.size) = [.over (wlab (P a))] ++ wlab (A2 l) := by
  simp [wlabBeta]

theorem wlabBeta_Pn1 {a l : NodeId} :
    wlabBeta g wlab a l (P (g.size + 1)) = [.under (wlab (P a))] ++ wlab (A2 a) := by
  simp [wlabBeta, A1, P]

end BetaNet

/-! ## The substitution environment -/

/-- What every binder entry satisfies relative to the older entries: epochs grow towards the
head, strictly at a depth-0 binder, and a depth-1 entry is an accessible state that descends from
every older depth-1 entry. -/
def EntOK (g : Net) (orig : NodeId → Nat) (dp : NodeId → Bool) (bs : List (NodeId × LStks))
    (p : NodeId × LStks) : Prop :=
  (∀ q ∈ bs, q.2.ep ≤ p.2.ep) ∧ (dp p.1 = false → ∀ q ∈ bs, q.2.ep < p.2.ep) ∧
  (dp p.1 = true → Acc (Child g orig dp) (P p.1, p.2) ∧
    ∀ q ∈ bs, dp q.1 = true → Relation.TransGen (Child g orig dp) (P p.1, p.2) (P q.1, q.2))

/-- `BEnv bs bs' σ`: the old binder list `bs` becomes `bs'` (entries of `l` removed); `σ` maps
an old index to the new term: a variable for a kept entry, the argument read at that visit for an
entry of `l`. -/
inductive BEnv (g : Net) (orig : NodeId → Nat) (dp : NodeId → Bool) (wlab : Endpoint → Label)
    (a l : NodeId) : List (NodeId × LStks) → List (NodeId × LStks) → (Nat → LTerm) → Prop
  | nil : BEnv g orig dp wlab a l [] [] LTerm.idS
  | keep {m : NodeId} {S : LStks} {bs bs' : List (NodeId × LStks)} {σ : Nat → LTerm} :
      m ≠ l → EntOK g orig dp bs (m, S) → BEnv g orig dp wlab a l bs bs' σ →
      BEnv g orig dp wlab a l ((m, S) :: bs) ((m, S) :: bs') (LTerm.liftS σ)
  | sub {S : LStks} {bs bs' : List (NodeId × LStks)} {σ : Nat → LTerm} {A : LTerm} :
      EntOK g orig dp bs (l, S) → BEnv g orig dp wlab a l bs bs' σ →
      RB (betaWires g a l) orig dp (wlabBeta g wlab a l) (imgB (betaBM g a l) (g.get (A2 a)))
        (wlab (A2 a)) S bs' A →
      BEnv g orig dp wlab a l ((l, S) :: bs) bs' (LTerm.consS (A.addLabel [.under (wlab (P a))]) σ)

namespace BEnv

variable {a l : NodeId}

theorem mem {bs bs' : List (NodeId × LStks)} {σ : Nat → LTerm}
    (E : BEnv g orig dp wlab a l bs bs' σ) : ∀ q ∈ bs', q ∈ bs := by
  induction E with
  | nil => intro q hq; exact hq
  | keep _ _ _ ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih q hq)
  | sub _ _ _ ih => intro q hq; exact List.mem_cons_of_mem _ (ih q hq)

/-- Lookups of other binders find the same entry, renumbered. -/
theorem transfer {bs bs' : List (NodeId × LStks)} {σ : Nat → LTerm}
    (E : BEnv g orig dp wlab a l bs bs' σ) {m : NodeId} (hm : m ≠ l)
    (p : NodeId × LStks → Prop) [DecidablePred p] (hp : ∀ x, p x → x.1 = m) :
    (∀ j, firstIdx p bs 0 = some j → ∃ j', firstIdx p bs' 0 = some j' ∧ σ j = .var [] j') ∧
      (firstIdx p bs 0 = none → firstIdx p bs' 0 = none) := by
  induction E with
  | nil => exact ⟨fun j h => by simp [firstIdx] at h, fun _ => rfl⟩
  | @keep m' S bs bs' σ _ _ _ ih =>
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
  | @sub S bs bs' σ A _ _ _ ih =>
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

/-- An exact occurrence of `l`: the entry holds a derivation of the argument on the occurrence's
stack, and the entries kept since then can be inserted by `RB.weaken`. -/
theorem occ {bs bs' : List (NodeId × LStks)} {σ : Nat → LTerm}
    (E : BEnv g orig dp wlab a l bs bs' σ) {T : LStks} {idx : Nat}
    (hx : lookupExactL l T bs 0 = some idx) (hep : ∀ q ∈ bs, q.2.ep ≤ T.ep) :
    ∃ Bx bt A, bs' = Bx ++ bt ∧
      σ idx = (A.addLabel [.under (wlab (P a))]).shift Bx.length 0 ∧
      RB (betaWires g a l) orig dp (wlabBeta g wlab a l) (imgB (betaBM g a l) (g.get (A2 a)))
        (wlab (A2 a)) T bt A ∧
      WeakOK dp T.ep Bx bt := by
  rw [lookupExactL_eq] at hx
  revert hep
  induction E generalizing idx with
  | nil => simp [firstIdx] at hx
  | @keep m S bs bs' σ hml hok E' ih =>
    intro hep
    rw [firstIdx_cons, if_neg (fun h => hml h.1)] at hx
    cases h0 : firstIdx (fun p => p.1 = l ∧ p.2 = T) bs 0 with
    | none => rw [h0] at hx; cases hx
    | some j =>
      rw [h0] at hx; cases hx
      obtain ⟨Bx, bt, A, h1, h2, h3, h4⟩ :=
        ih h0 (fun q hq => hep q (List.mem_cons_of_mem _ hq))
      obtain ⟨y, hy, hyl, hyT⟩ := firstIdx_mem h0
      have hS : S.ep ≤ T.ep := hep _ (List.mem_cons_self ..)
      have hTS : T.ep ≤ S.ep := by have := hok.1 y hy; rw [hyT] at this; exact this
      have hdm : dp m = true := by
        cases hd : dp m
        · have h5 : T.ep < S.ep := by have := hok.2.1 hd y hy; rw [hyT] at this; exact this
          omega
        · rfl
      refine ⟨(m, S) :: Bx, bt, A, by rw [h1]; rfl, ?_, h3, ?_⟩
      · show (σ j).shift 1 0 = _
        rw [h2, LTerm.shift_shift0]; rfl
      · refine ⟨?_, ?_, h4.late, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact hdm
          · exact h4.dp1 q hq
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · show S.ep = T.ep; omega
          · exact h4.ep q hq
        · intro q hq r hr hqr hep' hall
          rcases List.mem_cons.mp hq with rfl | hq
          · -- a kept depth-1 entry equal to an older one is a repeated state
            have hr' : r ∈ bs := E'.mem r (by rw [h1]; exact List.mem_append_right _ hr)
            have hdr : dp r.1 = true := by rw [← hqr]; exact hdm
            obtain ⟨hacc, htr⟩ := hok.2.2 hdm
            have ht := htr r hr' hdr
            have hmono := TransGen.epMono ht
            obtain ⟨hf, hv⟩ := hmono.2 hep'
            have hSr : S = r.2 := LStks.eq_of' hall hep' hf hv
            have hstate : (P r.1, r.2) = (P m, S) := by rw [← hqr, hSr]
            rw [hstate] at ht
            exact acc_not_transGen_self hacc ht
          · exact h4.ne q hq r hr hqr hep' hall
  | @sub S bs bs' σ A hok E' hA ih =>
    intro hep
    rw [firstIdx_cons] at hx
    by_cases hST : S = T
    · rw [if_pos ⟨rfl, hST⟩] at hx; cases hx
      subst hST
      refine ⟨[], bs', A, rfl, by rw [List.length_nil, LTerm.shift_zero']; rfl, hA, ?_⟩
      exact ⟨fun _ h => (by cases h), fun _ h => (by cases h),
        fun q hq => hok.1 q (E'.mem q hq), fun _ h => (by cases h)⟩
    · rw [if_neg (fun h => hST h.2)] at hx
      cases h0 : firstIdx (fun p => p.1 = l ∧ p.2 = T) bs 0 with
      | none => rw [h0] at hx; cases hx
      | some j =>
        rw [h0] at hx; cases hx
        exact ih h0 (fun q hq => hep q (List.mem_cons_of_mem _ hq))

end BEnv

/-! ## The simulation -/

/-- Invariants of the current state: older snapshots are not later, and every depth-1 entry is an
ancestor state. -/
def BHyp (g : Net) (orig : NodeId → Nat) (dp : NodeId → Bool) (bs : List (NodeId × LStks))
    (s : Endpoint × LStks) : Prop :=
  (∀ q ∈ bs, q.2.ep ≤ s.2.ep) ∧
  (∀ q ∈ bs, dp q.1 = true → Relation.TransGen (Child g orig dp) s (P q.1, q.2)) ∧
  Relation.ReflTransGen (Child g orig dp) s (g.get (P 0), {})

theorem BHyp.child {bs : List (NodeId × LStks)} {s s' : Endpoint × LStks}
    (h : BHyp g orig dp bs s) (hc : Child g orig dp s' s) : BHyp g orig dp bs s' :=
  ⟨fun q hq => le_trans (h.1 q hq) hc.epMono.1, fun q hq hd => .head hc (h.2.1 q hq hd),
    .head hc h.2.2⟩

theorem act' (hg : g.WellFormed) {x : Endpoint} (h : (g.kind x.node).hasPort x.port = true) :
    g.Active x :=
  ⟨lt_size_of_kind' hg (fun hd => by rw [hd] at h; cases h), h⟩

section Sim

variable {a l : NodeId}

theorem BetaCtx.get_ne_Pl (c : BetaCtx g a l) {q : Endpoint} (hq : g.Active q) (hqa : q ≠ P a) :
    g.get q ≠ P l := by
  intro he; have := congrArg g.get he; rw [c.wf.symm _ hq, c.pair.pv] at this
  exact hqa this

/-- **The depth-1 β simulation.** -/
theorem beta1_sim (c : BetaCtx g a l) (hda : dp a = true) (hdl : dp l = true)
    (hdn : dp g.size = true) (hdn1 : dp (g.size + 1) = true)
    (huniq : ∀ m, m ≠ a → g.kind m = .app → ∀ cs,
      Relation.ReflTransGen (Child g orig dp) (A1 m, cs) (g.get (P 0), {}) → ∀ bs b,
      ¬ RB g orig dp wlab (g.get (P m)) (wlab (P m)) (cs.fz (dp m)) bs (.lam (wlab (P a)) b))
    {e : Endpoint} {acc : Label} {cs : LStks} {bs : List (NodeId × LStks)} {u : LTerm}
    (h : RB g orig dp wlab e acc cs bs u) :
    BHyp g orig dp bs (e, cs) → ∀ bs' σ, BEnv g orig dp wlab a l bs bs' σ →
      (e ≠ P l → RB (betaWires g a l) orig dp (wlabBeta g wlab a l) (imgB (betaBM g a l) e) acc cs
        bs' ((LTerm.lFullStep (wlab (P a)) u).psubst σ)) ∧
      (e = P l → ∀ A, RB (betaWires g a l) orig dp (wlabBeta g wlab a l)
          (imgB (betaBM g a l) (g.get (A2 a))) (wlab (A2 a)) cs bs' A →
        ∃ B, u = .lam acc B ∧ RB (betaWires g a l) orig dp (wlabBeta g wlab a l)
          (imgB (betaBM g a l) (g.get (A2 l))) (wlab (A2 l)) cs bs'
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
    have hacc : Acc (Child g orig dp) (⟨m, .prin⟩, cs) := (RB.lam_prin (e := ⟨m, .prin⟩) (acc := acc) hk rfl hb).acc
    have hc : Child g orig dp (g.get (A2 m), cs.fz (dp m)) (⟨m, .prin⟩, cs) := Child.lam_prin (e := ⟨m, .prin⟩) hk rfl
    have hBH : BHyp g orig dp ((m, cs.fz (dp m)) :: bs) (g.get (A2 m), cs.fz (dp m)) := by
      refine ⟨fun q hq => ?_, fun q hq hd => ?_, (hH.child hc).2.2⟩
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact le_refl _
        · exact (hH.child hc).1 q hq
      · rcases List.mem_cons.mp hq with rfl | hq
        · simp only at hd ⊢
          have hc' := hc
          rw [hd] at hc' ⊢
          exact .single hc'
        · exact (hH.child hc).2.1 q hq hd
    have hEnt : EntOK g orig dp bs (m, cs.fz (dp m)) := by
      refine ⟨fun q hq => (hH.child hc).1 q hq, fun hd q hq => ?_, fun hd => ?_⟩
      · simp only at hd ⊢; rw [hd]; simp only [LStks.fz_false, LStks.freeze]
        have := hH.1 q hq; simp only at this; omega
      · simp only at hd ⊢; rw [hd]; exact ⟨hacc, hH.2.1⟩
    have hA2 : g.get (A2 m) ≠ P l := c.get_ne_Pl (act' c.wf (by simp [A2, hk, Kind.hasPort]))
      (by simp [A2, P])
    refine ⟨fun hne => ?_, fun he => ?_⟩
    · have hml : m ≠ l := fun h => hne (by rw [h]; rfl)
      have ih' := (ih hBH _ _ (BEnv.keep hml hEnt E)).1 hA2
      rw [c.img_out ⟨hma, hml⟩]
      simp only [LTerm.lFullStep, LTerm.psubst_lam]
      refine .lam_prin (by rw [c.kind_old hlt hma hml]; exact hk) rfl ?_
      rw [c.get_old (x := A2 m) hlt, wlabBeta_old (x := A2 m) hlt]
      exact ih'
    · have hml : m = l := congrArg Endpoint.node he
      intro A hA
      have E2 : BEnv g orig dp wlab a l ((m, cs.fz (dp m)) :: bs) bs'
          (LTerm.consS (A.addLabel [.under (wlab (P a))]) σ) := by
        rw [hml] at hEnt ⊢
        exact BEnv.sub hEnt E (by rw [hdl]; exact hA)
      have ih' := (ih hBH _ _ E2).1 hA2
      refine ⟨b, rfl, ?_⟩
      rw [hml, hdl] at ih'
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
    · -- an occurrence of the contracted variable: continue into the argument
      have hx' : lookupExactL l cs bs 0 = some idx := by
        rw [← hml]; exact hx (by rw [hml]; exact hdl)
      have he : (⟨m, .aux1⟩ : Endpoint) = A1 l := by rw [hml]; rfl
      rw [he, c.img_A1l]
      obtain ⟨Bx, bt, A, h1, h2, h3, h4⟩ := E.occ hx' hH.1
      have hw := RB.weaken h4 h3 [] rfl (le_refl _)
      simp only [List.nil_append, List.length_nil] at hw
      have hw2 := hw.addLabel (acc ++ [.under (wlab (P a))])
      rw [h1, h2, LTerm.shift_addLabel', EAL1.LTerm.addLabel_addLabel]
      refine .wire_aux c.kind_n1 rfl ?_
      rw [show (A1 (g.size + 1)).node = g.size + 1 from rfl, c.get_Pn1, wlabBeta_Pn1, hdn1,
        LStks.fz_true, ← List.append_assoc]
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
    have hcf : Child g orig dp (g.get (P m), cs.fz (dp m)) (⟨m, .aux1⟩, cs) := Child.app_f (e := ⟨m, .aux1⟩) hk rfl
    have hcx : Child g orig dp (g.get (A2 m), cs.fz (dp m)) (⟨m, .aux1⟩, cs) := Child.app_a (e := ⟨m, .aux1⟩) hk rfl
    have hX := (ihx (hH.child hcx) bs' σ E).1
      (c.get_ne_Pl (act' c.wf (by simp [A2, hk, Kind.hasPort])) (by simp [A2, P]))
    by_cases hma : m = a
    · subst hma
      have hgP : g.get (P m) = P l := c.pair.pu
      simp only [hda, LStks.fz_true] at hX ihf hcf
      obtain ⟨B, rfl, hB⟩ := (ihf (hH.child hcf) bs' σ E).2 hgP _ hX
      rw [lFullStep_app_redex, LTerm.psubst_addLabel, LTerm.substLBeta_psubst,
        LTerm.psubst_addLabel]
      rw [show (⟨m, .aux1⟩ : Endpoint) = A1 m from rfl, c.img_A1a]
      refine .wire_prin c.kind_n rfl ?_
      rw [show (P g.size).node = g.size from rfl, c.get_A1n, wlabBeta_A1n, hdn, LStks.fz_true,
        ← List.append_assoc]
      exact hB.addLabel _
    · have hF := (ihf (hH.child hcf) bs' σ E).1
        (c.get_ne_Pl (act' c.wf (by simp [P, hk, Kind.hasPort]))
          (fun h => hma (congrArg Endpoint.node h)))
      rw [lFullStep_app_of _ _ _ _ (fun B heq => huniq m hma hk _ hH.2.2 _ B (heq ▸ hf)),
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

end Sim

/-! ## The β step -/

section Step

variable {a l : NodeId}

/-- The two-wire net reads back the contracted term. -/
theorem betaWires_RB (c : BetaCtx g a l) (hda : dp a = true) (hdl : dp l = true)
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
  have := (beta1_sim c hda hdl hdn hdn1 huniq hrb
    ⟨fun _ h => (by cases h), fun _ h => (by cases h), .refl⟩ [] LTerm.idS .nil).1 hne
  rw [LTerm.psubst_idS] at this
  rw [c.get_old h0, wlabBeta_old h0]
  exact this

/-- **A depth-1 β step preserves the readback up to `lFullStep`.** -/
theorem stepBeta1_RB (c : BetaCtx g a l) (hda : dp a = true) (hdl : dp l = true)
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
  have r1 := betaWires_RB c hda hdl hdn hdn1 huniq hrb
  have r2 := RB.transfer_root (elimWire_gadget hg1 hk1 hdn)
    (noterm_of_kind (In := (· = g.size)) (fun i hi => by subst hi; simp [hk1])) hg1
    (by have := c.wf.root_pos; nomega) r1
  have r3 := RB.transfer_root (elimWire_gadget hg2 hk2' hdn1)
    (noterm_of_kind (In := (· = g.size + 1)) (fun i hi => by subst hi; simp [hk2'])) hg2
    (by nomega) r2
  exact ⟨_, r3⟩

end Step

end Net
end SL2
end LambdaEval
