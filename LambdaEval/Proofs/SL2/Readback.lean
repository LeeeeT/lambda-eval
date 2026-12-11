import LambdaEval.Proofs.SL2.Net
import LambdaEval.Proofs.EAL1.Labeled

/-!
# Labelled Readback for SL₂

`RB g orig dp wlab e acc cs bs u` is a big-step readback of `g` from endpoint `e` that
produces the labelled term `u`. It carries two stacks of `(origin, branch)` entries, one per fan
level. `orig` is a ghost origin for every fan and selector node; it is not stored in the net.

* A fan of level `c` entered at an auxiliary port pushes `(orig f, b)` on stack `c`; entered at
  its principal port it pops an entry, whose origin must be `orig f`.
* A selector `S_b` behaves as a level-1 fan whose branch `1 − b` is dead: it pushes or pops
  `(orig s, b)` on stack 1.
* Pushes on stack 1 require the origin to be fresh on that stack (`Nodup`).

`RB.readbackAux` shows that the executable readback (which forgets origins and labels)
computes the erasure of `u`.
-/

namespace LambdaEval
namespace SL2

open EAL1 (Label LTerm)

/-- A stack entry: ghost origin and branch. -/
abbrev Ent := Nat × Bool

/-- An executable stack without the epoch marker. -/
def Net.Stks.strip (st : Net.Stks) : Net.Stks := ⟨[], st.s1⟩


/-- Labelled branch stacks. Only level-1 fans and selectors push or pop (`Δ⁰` is transparent going
up). The entries are split into an *active* part `s1`, which pops may reach, and a *frozen* part
`fr` below it. Entering a depth-0 node freezes the whole stack and increments the epoch `ep`. -/
structure LStks where
  s1 : List Ent := []
  fr : List Ent := []
  ep : Nat := 0
  /-- Ghost record: origins of the depth-0 `Δ⁰`s crossed so far. -/
  vz : List Nat := []
  deriving DecidableEq

namespace LStks

/-- Push on the active part; a level-0 fan pushes nothing. -/
def push (cs : LStks) (lvl : Bool) (x : Ent) : LStks :=
  if lvl then { cs with s1 := x :: cs.s1 } else cs

/-- Freeze every entry and start a new epoch. -/
def freeze (cs : LStks) : LStks := ⟨[], cs.s1 ++ cs.fr, cs.ep + 1, cs.vz⟩

/-- Record the crossing of a depth-0 `Δ⁰` with origin `o` (unless `c`). -/
def note (cs : LStks) (c : Bool) (o : Nat) : LStks := if c then cs else { cs with vz := o :: cs.vz }

/-- The stack seen by a node of ghost depth `d`: depth-0 nodes freeze it. -/
def fz (d : Bool) (cs : LStks) : LStks := if d then cs else cs.freeze

/-- All entries, active first. -/
def all (cs : LStks) : List Ent := cs.s1 ++ cs.fr

/-- The executable view: all entries, origins included, with the active/frozen split forgotten. The
epoch is recorded as `s0 = replicate ep true` (`strip` drops it again). -/
def bools (cs : LStks) : Net.Stks := ⟨List.replicate cs.ep true, cs.all⟩

/-- All origins. -/
def orig1 (cs : LStks) : List Nat := cs.all.map Prod.fst

@[simp] theorem fz_true (cs : LStks) : cs.fz true = cs := rfl
@[simp] theorem note_true (cs : LStks) (o : Nat) : cs.note true o = cs := rfl
@[simp] theorem note_or_true (cs : LStks) (d : Bool) (o : Nat) : cs.note (true || d) o = cs := rfl
@[simp] theorem note_or_true' (cs : LStks) (c : Bool) (o : Nat) : cs.note (c || true) o = cs := by
  cases c <;> rfl
@[simp] theorem all_note (cs : LStks) (c : Bool) (o : Nat) : (cs.note c o).all = cs.all := by
  unfold note; split <;> rfl
@[simp] theorem s1_note (cs : LStks) (c : Bool) (o : Nat) : (cs.note c o).s1 = cs.s1 := by
  unfold note; split <;> rfl
@[simp] theorem fr_note (cs : LStks) (c : Bool) (o : Nat) : (cs.note c o).fr = cs.fr := by
  unfold note; split <;> rfl
@[simp] theorem ep_note (cs : LStks) (c : Bool) (o : Nat) : (cs.note c o).ep = cs.ep := by
  unfold note; split <;> rfl
@[simp] theorem orig1_note (cs : LStks) (c : Bool) (o : Nat) : (cs.note c o).orig1 = cs.orig1 := by
  unfold note; split <;> rfl
@[simp] theorem bools_note (cs : LStks) (c : Bool) (o : Nat) : (cs.note c o).bools = cs.bools := by
  unfold note; split <;> rfl
@[simp] theorem fz_false (cs : LStks) : cs.fz false = cs.freeze := rfl

@[simp] theorem all_freeze (cs : LStks) : cs.freeze.all = cs.all := by
  simp [freeze, all]

@[simp] theorem orig1_freeze (cs : LStks) : cs.freeze.orig1 = cs.orig1 := by
  simp [orig1]

theorem orig1_fz (d : Bool) (cs : LStks) : (cs.fz d).orig1 = cs.orig1 := by
  cases d <;> simp

theorem bools_push (cs : LStks) (lvl : Bool) (x : Ent) :
    (cs.push lvl x).bools = cs.bools.push lvl x := by
  cases lvl <;> rfl

theorem pop_bools_push (cs : LStks) (x : Ent) :
    (cs.push true x).bools.pop true = some (x.2, cs.bools) := rfl

theorem bools_fz_strip (d : Bool) (cs : LStks) : (cs.fz d).bools.strip = cs.bools.strip := by
  cases d <;> simp [bools, Net.Stks.strip]

theorem bools_push_strip (cs : LStks) (lvl : Bool) (x : Ent) :
    (cs.push lvl x).bools.strip = cs.bools.strip.push lvl x := by
  cases lvl <;> rfl

end LStks

/-- The executable binder list of a list of labelled snapshots: branches only, no epochs. -/
def stripBs (bs : List (NodeId × LStks)) : List (NodeId × Net.Stks) :=
  bs.map fun p => (p.1, p.2.bools.strip)

/-- Exact binder lookup on labelled snapshots: origins, split and epoch must all agree. -/
def lookupExactL (l : NodeId) (st : LStks) : List (NodeId × LStks) → Nat → Option Nat
  | [], _ => none
  | (l', st') :: rest, i => if l' = l ∧ st' = st then some i else lookupExactL l st rest (i + 1)

namespace Net

/-- Labelled big-step readback. -/
inductive RB (g : Net) (orig : NodeId → Nat) (dp : NodeId → Bool) (wlab : Endpoint → Label) :
    Endpoint → Label → LStks → List (NodeId × LStks) → LTerm → Prop where
  | lam_prin {e acc cs bs b} :
      g.kind e.node = .lam → e.port = .prin →
      RB g orig dp wlab (g.get (A2 e.node)) (wlab (A2 e.node)) (cs.fz (dp e.node))
        ((e.node, cs.fz (dp e.node)) :: bs) b →
      RB g orig dp wlab e acc cs bs (.lam acc b)
  | lam_var {e acc cs bs idx} :
      g.kind e.node = .lam → e.port = .aux1 →
      lookupBinder e.node cs.bools.strip (stripBs bs) = some idx →
      (dp e.node = true → lookupExactL e.node cs bs 0 = some idx) →
      RB g orig dp wlab e acc cs bs (.var acc idx)
  | app {e acc cs bs f a} :
      g.kind e.node = .app → e.port = .aux1 →
      RB g orig dp wlab (g.get (P e.node)) (wlab (P e.node)) (cs.fz (dp e.node)) bs f →
      RB g orig dp wlab (g.get (A2 e.node)) (wlab (A2 e.node)) (cs.fz (dp e.node)) bs a →
      RB g orig dp wlab e acc cs bs (.app acc f a)
  | fan_aux {e acc cs bs u} {lvl b : Bool} :
      g.kind e.node = .fan lvl → e = branch e.node b →
      (lvl = true → orig e.node ∉ cs.orig1) →
      (lvl = false → dp e.node = false → orig e.node ∉ cs.vz) →
      RB g orig dp wlab (g.get (P e.node)) (acc ++ wlab (P e.node))
        (((cs.fz (dp e.node)).push lvl (orig e.node, b)).note (lvl || dp e.node) (orig e.node)) bs u →
      RB g orig dp wlab e acc cs bs u
  | fan_prin {e acc cs bs u} {b : Bool} :
      g.kind e.node = .fan true → e.port = .prin → dp e.node = true →
      RB g orig dp wlab (g.get (branch e.node b)) (acc ++ wlab (branch e.node b)) cs bs u →
      RB g orig dp wlab e acc (cs.push true (orig e.node, b)) bs u
  | sel_aux {e acc cs bs u} {b : Bool} :
      g.kind e.node = .sel b → e.port = .aux1 →
      orig e.node ∉ cs.orig1 →
      RB g orig dp wlab (g.get (P e.node)) (acc ++ wlab (P e.node))
        ((cs.fz (dp e.node)).push true (orig e.node, b)) bs u →
      RB g orig dp wlab e acc cs bs u
  | sel_prin {e acc cs bs u} {b : Bool} :
      g.kind e.node = .sel b → e.port = .prin → dp e.node = true →
      RB g orig dp wlab (g.get (A1 e.node)) (acc ++ wlab (A1 e.node)) cs bs u →
      RB g orig dp wlab e acc (cs.push true (orig e.node, b)) bs u
  | wire_prin {e acc cs bs u} :
      g.kind e.node = .wire → e.port = .prin →
      RB g orig dp wlab (g.get (A1 e.node)) (acc ++ wlab (A1 e.node)) (cs.fz (dp e.node)) bs u →
      RB g orig dp wlab e acc cs bs u
  | wire_aux {e acc cs bs u} :
      g.kind e.node = .wire → e.port = .aux1 →
      RB g orig dp wlab (g.get (P e.node)) (acc ++ wlab (P e.node)) (cs.fz (dp e.node)) bs u →
      RB g orig dp wlab e acc cs bs u

theorem branch_node (i : NodeId) (b : Bool) : (branch i b).node = i := by cases b <;> rfl

theorem branch_port_ne_prin (i : NodeId) (b : Bool) : (branch i b).port ≠ .prin := by
  cases b <;> simp [branch, A1, A2]

theorem branch_inj {i : NodeId} {b c : Bool} (h : branch i b = branch i c) : b = c := by
  cases b <;> cases c <;> simp_all [branch, A1, A2]

/-- Fuel monotonicity of the executable readback. -/
theorem readbackAux_mono (g : Net) (orig : NodeId → Nat) :
    ∀ {fuel : Nat} {e st bs t}, g.readbackAux orig fuel e st bs = some t →
      g.readbackAux orig (fuel + 1) e st bs = some t
  | 0, _, _, _, _, h => by simp [readbackAux] at h
  | fuel + 1, e, st, bs, t, h => by
    unfold readbackAux at h ⊢
    split at h <;> rename_i hk
    all_goals first
      | (simp only [Option.map_eq_some_iff] at h ⊢
         obtain ⟨b, hb, rfl⟩ := h
         exact ⟨b, readbackAux_mono g orig hb, rfl⟩)
      | exact h
      | (split at h
         · rename_i f a hf ha
           rw [readbackAux_mono g orig hf, readbackAux_mono g orig ha]
           exact h
         · cases h)
      | exact readbackAux_mono g orig h
      | (revert h
         rcases hpop : Stks.pop _ _ with _ | ⟨b, st'⟩
         · intro h; cases h
         · dsimp only
           intro h
           first
             | exact readbackAux_mono g orig h
             | (split at h
                · rw [if_pos (by assumption)]; exact readbackAux_mono g orig h
                · cases h))
      | cases h

theorem readbackAux_mono_le (g : Net) {orig : NodeId → Nat} {fuel fuel' : Nat} (hle : fuel ≤ fuel') {e st bs t}
    (h : g.readbackAux orig fuel e st bs = some t) : g.readbackAux orig fuel' e st bs = some t := by
  induction hle with
  | refl => exact h
  | step _ ih => exact readbackAux_mono g orig ih

/-- The executable readback computes the erasure of any labelled readback, given enough fuel. -/
theorem RB.to_readbackAux {g : Net} {orig : NodeId → Nat} {dp : NodeId → Bool} {wlab : Endpoint → Label}
    (hnw : ∀ i, g.kind i ≠ .wire)
    {e acc cs bs u} (h : RB g orig dp wlab e acc cs bs u) :
    ∃ N, ∀ fuel, N ≤ fuel → g.readbackAux orig fuel e cs.bools.strip (stripBs bs) = some u.erase := by
  induction h with
  | wire_prin hk => exact absurd hk (hnw _)
  | wire_aux hk => exact absurd hk (hnw _)
  | @lam_prin e acc cs bs b hk hp _ ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨N + 1, fun fuel hf => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hN' := hN f (by omega)
    simp only [stripBs, List.map_cons, LStks.bools_fz_strip] at hN'
    unfold readbackAux; rw [hk, hp]
    simp [stripBs] at hN' ⊢
    simp [hN', EAL1.LTerm.erase]
  | lam_var hk hp hl hlx =>
    refine ⟨1, fun fuel hf => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    unfold readbackAux; rw [hk, hp]
    simp [hl, EAL1.LTerm.erase]
  | app hk hp _ _ ihf iha =>
    obtain ⟨Nf, hNf⟩ := ihf
    obtain ⟨Na, hNa⟩ := iha
    refine ⟨max Nf Na + 1, fun fuel hf => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have h1 := hNf f (by omega)
    have h2 := hNa f (by omega)
    rw [LStks.bools_fz_strip] at h1 h2
    unfold readbackAux; rw [hk, hp]
    simp [h1, h2, EAL1.LTerm.erase]
  | @fan_aux e acc cs bs u lvl b hk he _ _ _ ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨N + 1, fun fuel hf => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hN' := hN f (by omega)
    rw [LStks.bools_note, LStks.bools_push_strip, LStks.bools_fz_strip] at hN'
    unfold readbackAux; rw [hk]
    cases b
    · rw [show e.port = .aux1 by rw [he]; rfl]; exact hN'
    · rw [show e.port = .aux2 by rw [he]; rfl]; exact hN'
  | @fan_prin e acc cs bs u b hk hp _ _ ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨N + 1, fun fuel hf => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    unfold readbackAux; rw [hk, hp]
    exact hN f (by omega)
  | @sel_aux e acc cs bs u b hk hp _ _ ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨N + 1, fun fuel hf => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hN' := hN f (by omega)
    rw [LStks.bools_push_strip, LStks.bools_fz_strip] at hN'
    unfold readbackAux; rw [hk, hp]; exact hN'
  | @sel_prin e acc cs bs u b hk hp _ _ ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨N + 1, fun fuel hf => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    unfold readbackAux; rw [hk, hp]
    rw [show (cs.push true (orig e.node, b)).bools.strip.pop true = some (b, cs.bools.strip) from rfl]
    simp only [if_true]
    exact hN f (by omega)

/-! ## Transparent hops

Fan and selector rules move the readback without producing a term constructor. `RB` is a chain of
such hops followed by one term rule (`RB.iff_hops`). -/

/-- A readback configuration: the endpoint being entered, the pending label, and the stacks. -/
abbrev Cfg := Endpoint × Label × LStks

/-- One transparent hop through a fan or a selector. -/
inductive Hop (g : Net) (orig : NodeId → Nat) (dp : NodeId → Bool) (wlab : Endpoint → Label) :
    Cfg → Cfg → Prop where
  | fan_aux {e acc cs} {lvl b : Bool} :
      g.kind e.node = .fan lvl → e = branch e.node b →
      (lvl = true → orig e.node ∉ cs.orig1) →
      (lvl = false → dp e.node = false → orig e.node ∉ cs.vz) →
      Hop g orig dp wlab (e, acc, cs)
        (g.get (P e.node), acc ++ wlab (P e.node),
          ((cs.fz (dp e.node)).push lvl (orig e.node, b)).note (lvl || dp e.node) (orig e.node))
  | fan_prin {e acc cs} {b : Bool} :
      g.kind e.node = .fan true → e.port = .prin → dp e.node = true →
      Hop g orig dp wlab (e, acc, cs.push true (orig e.node, b))
        (g.get (branch e.node b), acc ++ wlab (branch e.node b), cs)
  | sel_aux {e acc cs} {b : Bool} :
      g.kind e.node = .sel b → e.port = .aux1 →
      orig e.node ∉ cs.orig1 →
      Hop g orig dp wlab (e, acc, cs)
        (g.get (P e.node), acc ++ wlab (P e.node), (cs.fz (dp e.node)).push true (orig e.node, b))
  | sel_prin {e acc cs} {b : Bool} :
      g.kind e.node = .sel b → e.port = .prin → dp e.node = true →
      Hop g orig dp wlab (e, acc, cs.push true (orig e.node, b))
        (g.get (A1 e.node), acc ++ wlab (A1 e.node), cs)
  | wire_prin {e acc cs} :
      g.kind e.node = .wire → e.port = .prin →
      Hop g orig dp wlab (e, acc, cs) (g.get (A1 e.node), acc ++ wlab (A1 e.node), cs.fz (dp e.node))
  | wire_aux {e acc cs} :
      g.kind e.node = .wire → e.port = .aux1 →
      Hop g orig dp wlab (e, acc, cs) (g.get (P e.node), acc ++ wlab (P e.node), cs.fz (dp e.node))

/-- Zero or more hops. -/
abbrev Hops (g : Net) (orig : NodeId → Nat) (dp : NodeId → Bool) (wlab : Endpoint → Label) : Cfg → Cfg → Prop :=
  Relation.ReflTransGen (Hop g orig dp wlab)

/-- A term rule at the end of a hop chain, with its sub-readbacks. -/
inductive TermRB (g : Net) (orig : NodeId → Nat) (dp : NodeId → Bool) (wlab : Endpoint → Label) :
    Endpoint → Label → LStks → List (NodeId × LStks) → LTerm → Prop where
  | lam_prin {e acc cs bs b} :
      g.kind e.node = .lam → e.port = .prin →
      RB g orig dp wlab (g.get (A2 e.node)) (wlab (A2 e.node)) (cs.fz (dp e.node))
        ((e.node, cs.fz (dp e.node)) :: bs) b →
      TermRB g orig dp wlab e acc cs bs (.lam acc b)
  | lam_var {e acc cs bs idx} :
      g.kind e.node = .lam → e.port = .aux1 →
      lookupBinder e.node cs.bools.strip (stripBs bs) = some idx →
      (dp e.node = true → lookupExactL e.node cs bs 0 = some idx) →
      TermRB g orig dp wlab e acc cs bs (.var acc idx)
  | app {e acc cs bs f a} :
      g.kind e.node = .app → e.port = .aux1 →
      RB g orig dp wlab (g.get (P e.node)) (wlab (P e.node)) (cs.fz (dp e.node)) bs f →
      RB g orig dp wlab (g.get (A2 e.node)) (wlab (A2 e.node)) (cs.fz (dp e.node)) bs a →
      TermRB g orig dp wlab e acc cs bs (.app acc f a)

theorem TermRB.toRB {g : Net} {orig : NodeId → Nat} {dp : NodeId → Bool} {wlab : Endpoint → Label}
    {e acc cs bs u} (h : TermRB g orig dp wlab e acc cs bs u) : RB g orig dp wlab e acc cs bs u := by
  cases h with
  | lam_prin hk hp hb => exact .lam_prin hk hp hb
  | lam_var hk hp hl hlx => exact .lam_var hk hp hl hlx
  | app hk hp hf ha => exact .app hk hp hf ha

theorem RB.of_hop {g : Net} {orig : NodeId → Nat} {dp : NodeId → Bool} {wlab : Endpoint → Label} {c c' : Cfg}
    (h : Hop g orig dp wlab c c') {bs u} (h' : RB g orig dp wlab c'.1 c'.2.1 c'.2.2 bs u) :
    RB g orig dp wlab c.1 c.2.1 c.2.2 bs u := by
  cases h with
  | fan_aux hk he hn hz => exact .fan_aux hk he hn hz h'
  | fan_prin hk hp hd => exact .fan_prin hk hp hd h'
  | sel_aux hk hp hn => exact .sel_aux hk hp hn h'
  | sel_prin hk hp hd => exact .sel_prin hk hp hd h'
  | wire_prin hk hp => exact .wire_prin hk hp h'
  | wire_aux hk hp => exact .wire_aux hk hp h'

theorem RB.of_hops {g : Net} {orig : NodeId → Nat} {dp : NodeId → Bool} {wlab : Endpoint → Label} {c c' : Cfg}
    (h : Hops g orig dp wlab c c') {bs u} (h' : RB g orig dp wlab c'.1 c'.2.1 c'.2.2 bs u) :
    RB g orig dp wlab c.1 c.2.1 c.2.2 bs u := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact h'
  | head hh _ ih => exact RB.of_hop hh ih

/-- `RB` is exactly a hop chain followed by a term rule. -/
theorem RB.iff_hops {g : Net} {orig : NodeId → Nat} {dp : NodeId → Bool} {wlab : Endpoint → Label}
    {e acc cs bs u} : RB g orig dp wlab e acc cs bs u ↔
      ∃ e' acc' cs', Hops g orig dp wlab (e, acc, cs) (e', acc', cs') ∧
        TermRB g orig dp wlab e' acc' cs' bs u := by
  constructor
  · intro h
    induction h with
    | lam_prin hk hp hb => exact ⟨_, _, _, .refl, .lam_prin hk hp hb⟩
    | lam_var hk hp hl hlx => exact ⟨_, _, _, .refl, .lam_var hk hp hl hlx⟩
    | app hk hp hf ha => exact ⟨_, _, _, .refl, .app hk hp hf ha⟩
    | fan_aux hk he hn hz _ ih =>
      obtain ⟨e', acc', cs', hh, ht⟩ := ih
      exact ⟨e', acc', cs', .head (.fan_aux hk he hn hz) hh, ht⟩
    | fan_prin hk hp hd _ ih =>
      obtain ⟨e', acc', cs', hh, ht⟩ := ih
      exact ⟨e', acc', cs', .head (.fan_prin hk hp hd) hh, ht⟩
    | sel_aux hk hp hn _ ih =>
      obtain ⟨e', acc', cs', hh, ht⟩ := ih
      exact ⟨e', acc', cs', .head (.sel_aux hk hp hn) hh, ht⟩
    | sel_prin hk hp hd _ ih =>
      obtain ⟨e', acc', cs', hh, ht⟩ := ih
      exact ⟨e', acc', cs', .head (.sel_prin hk hp hd) hh, ht⟩
    | wire_prin hk hp _ ih =>
      obtain ⟨e', acc', cs', hh, ht⟩ := ih
      exact ⟨e', acc', cs', .head (.wire_prin hk hp) hh, ht⟩
    | wire_aux hk hp _ ih =>
      obtain ⟨e', acc', cs', hh, ht⟩ := ih
      exact ⟨e', acc', cs', .head (.wire_aux hk hp) hh, ht⟩
  · rintro ⟨e', acc', cs', hh, ht⟩
    exact RB.of_hops (c' := (e', acc', cs')) hh ht.toRB

/-! ## Transfer along a net change that keeps term nodes

If every hop chain of `g` between endpoints a term rule can see is matched by a hop chain of
`g'`, and term nodes, their outgoing links and their labels are unchanged, then `RB` transfers
from `g` to `g'`. Each non-β rule proves the hop-chain hypothesis locally. -/

/-- Endpoints that a term rule reads from: a `λ` principal or variable port, or an `@` result
port. -/
def IsTermEp (g : Net) (e : Endpoint) : Prop :=
  (g.kind e.node = .lam ∧ (e.port = .prin ∨ e.port = .aux1)) ∨
    (g.kind e.node = .app ∧ e.port = .aux1)

theorem RB.transfer {g g' : Net} {orig orig' : NodeId → Nat} {dp : NodeId → Bool} {wlab wlab' : Endpoint → Label}
    (S : Endpoint → Prop)
    (hterm : ∀ e, S e → IsTermEp g e → g'.kind e.node = g.kind e.node)
    (hlink : ∀ e, S e → IsTermEp g e → ∀ p, p ≠ e.port →
      g'.get ⟨e.node, p⟩ = g.get ⟨e.node, p⟩ ∧ wlab' ⟨e.node, p⟩ = wlab ⟨e.node, p⟩ ∧
      S (g.get ⟨e.node, p⟩))
    (hhops : ∀ e acc cs e' acc' cs', S e → Hops g orig dp wlab (e, acc, cs) (e', acc', cs') →
      IsTermEp g e' → Hops g' orig' dp wlab' (e, acc, cs) (e', acc', cs') ∧ S e') :
    ∀ {u e acc cs bs}, S e → RB g orig dp wlab e acc cs bs u → RB g' orig' dp wlab' e acc cs bs u := by
  intro u
  induction u with
  | var l n =>
    intro e acc cs bs hS h
    obtain ⟨e', acc', cs', hh, ht⟩ := RB.iff_hops.mp h
    cases ht with
    | lam_var hk hp hl hlx =>
      have hte : IsTermEp g e' := Or.inl ⟨hk, Or.inr hp⟩
      obtain ⟨hh', -⟩ := hhops _ _ _ _ _ _ hS hh hte
      exact RB.iff_hops.mpr ⟨_, _, _, hh', .lam_var (by rw [hterm _ (hhops _ _ _ _ _ _ hS hh hte).2 hte]; exact hk) hp hl hlx⟩
  | lam l b ih =>
    intro e acc cs bs hS h
    obtain ⟨e', acc', cs', hh, ht⟩ := RB.iff_hops.mp h
    cases ht with
    | lam_prin hk hp hb =>
      have hte : IsTermEp g e' := Or.inl ⟨hk, Or.inl hp⟩
      obtain ⟨hh', hS'⟩ := hhops _ _ _ _ _ _ hS hh hte
      obtain ⟨hg, hw, hS2⟩ := hlink e' hS' hte .aux2 (by rw [hp]; decide)
      refine RB.iff_hops.mpr ⟨_, _, _, hh', .lam_prin (by rw [hterm _ hS' hte]; exact hk) hp ?_⟩
      have := ih hS2 hb
      simp only [A2] at hg hw this ⊢
      rw [hg, hw]; exact this
  | app l f a ihf iha =>
    intro e acc cs bs hS h
    obtain ⟨e', acc', cs', hh, ht⟩ := RB.iff_hops.mp h
    cases ht with
    | app hk hp hf ha =>
      have hte : IsTermEp g e' := Or.inr ⟨hk, hp⟩
      obtain ⟨hh', hS'⟩ := hhops _ _ _ _ _ _ hS hh hte
      obtain ⟨hg1, hw1, hS1⟩ := hlink e' hS' hte .prin (by rw [hp]; decide)
      obtain ⟨hg2, hw2, hS2⟩ := hlink e' hS' hte .aux2 (by rw [hp]; decide)
      have h1 := ihf hS1 hf
      have h2 := iha hS2 ha
      simp only [P, A2] at hg1 hw1 hg2 hw2 h1 h2 ⊢
      refine RB.iff_hops.mpr ⟨_, _, _, hh', .app (by rw [hterm _ hS' hte]; exact hk) hp ?_ ?_⟩
      · simp only [P]; rw [hg1, hw1]; exact h1
      · simp only [A2]; rw [hg2, hw2]; exact h2

/-! ## Hop chains through a local gadget

`InHops g In c c'` is a hop chain whose configurations, except the last one, all sit on nodes
inside the gadget `In`. A net change only inside `In` preserves hop chains between outside
endpoints as soon as every chain that enters the gadget and leaves it again is matched. -/

/-- A hop chain staying inside `In` until its last configuration. -/
inductive InHops (g : Net) (orig : NodeId → Nat) (dp : NodeId → Bool) (wlab : Endpoint → Label) (In : NodeId → Prop) :
    Cfg → Cfg → Prop where
  | last {c c'} : In c.1.node → Hop g orig dp wlab c c' → InHops g orig dp wlab In c c'
  | cons {c c' c''} : In c.1.node → Hop g orig dp wlab c c' → In c'.1.node →
      InHops g orig dp wlab In c' c'' → InHops g orig dp wlab In c c''

theorem InHops.hops {g : Net} {orig : NodeId → Nat} {dp : NodeId → Bool} {wlab : Endpoint → Label}
    {In : NodeId → Prop} {c c' : Cfg} (h : InHops g orig dp wlab In c c') : Hops g orig dp wlab c c' := by
  induction h with
  | last _ hh => exact .single hh
  | cons _ hh _ _ ih => exact .head hh ih

/-- Split a hop chain from inside the gadget to an outside configuration at its first exit. -/
theorem Hops.first_exit {g : Net} {orig : NodeId → Nat} {dp : NodeId → Bool} {wlab : Endpoint → Label}
    {In : NodeId → Prop} [DecidablePred In] {c c' : Cfg}
    (h : Hops g orig dp wlab c c') (hin : In c.1.node) (hout : ¬ In c'.1.node) :
    ∃ y, InHops g orig dp wlab In c y ∧ ¬ In y.1.node ∧ Hops g orig dp wlab y c' := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd hin hout
  | @head c₀ c₁ hh hrest ih =>
    by_cases h1 : In c₁.1.node
    · obtain ⟨y, hy, hyo, hyr⟩ := ih h1
      exact ⟨y, .cons hin hh h1 hy, hyo, hyr⟩
    · exact ⟨c₁, .last hin hh, h1, hrest⟩

/-- Local hypotheses for a net change confined to the gadget `In`. -/
structure GadgetOK (g g' : Net) (orig orig' : NodeId → Nat) (dp : NodeId → Bool) (wlab wlab' : Endpoint → Label)
    (In : NodeId → Prop) : Prop where
  /-- Live nodes of `g` are allocated. -/
  size_of_kind : ∀ i, g.kind i ≠ .dead → i < g.size
  /-- Outside nodes keep their kind and origin. -/
  kind_eq : ∀ i, ¬ In i → g'.kind i = g.kind i
  orig_eq : ∀ i, ¬ In i → orig' i = orig i
  /-- An outside port whose old target is outside keeps its target and label. -/
  get_out : ∀ x : Endpoint, g.Active x → ¬ In x.node → ¬ In (g.get x).node →
    g'.get x = g.get x ∧ wlab' x = wlab x
  /-- Every old chain that leaves outside port `x` into the gadget and comes out again is matched
  by a new chain from `x`'s new target, with `x`'s new label. -/
  through : ∀ (x : Endpoint) acc cs y, g.Active x → ¬ In x.node → In (g.get x).node →
    InHops g orig dp wlab In (g.get x, acc ++ wlab x, cs) y → ¬ In y.1.node →
    Hops g' orig' dp wlab' (g'.get x, acc ++ wlab' x, cs) y

namespace GadgetOK

variable {g g' : Net} {orig orig' : NodeId → Nat} {dp : NodeId → Bool} {wlab wlab' : Endpoint → Label}
  {In : NodeId → Prop} [DecidablePred In]

/-- A hop leaving an outside node goes through one of its ports `x`. -/
theorem hop_out (G : GadgetOK g g' orig orig' dp wlab wlab' In) {c c' : Cfg}
    (h : Hop g orig dp wlab c c') (hc : ¬ In c.1.node) :
    ∃ x : Endpoint, g.Active x ∧ x.node = c.1.node ∧ c'.1 = g.get x ∧ c'.2.1 = c.2.1 ++ wlab x ∧
      Hop g' orig' dp wlab' c (g'.get x, c.2.1 ++ wlab' x, c'.2.2) := by
  have hact : ∀ (x : Endpoint) (k : Kind), g.kind x.node = k → k.hasPort x.port = true →
      g.Active x := fun x k hk hp =>
    ⟨G.size_of_kind _ (by rw [hk]; intro h; subst h; simp [Kind.hasPort] at hp),
      by rw [hk]; exact hp⟩
  cases h with
  | @fan_aux e acc cs lvl b hk he hn hz =>
    simp only at hc
    refine ⟨P e.node, hact _ _ hk rfl, rfl, rfl, rfl, ?_⟩
    rw [← G.orig_eq _ hc]
    exact .fan_aux (by rw [G.kind_eq _ hc]; exact hk) he (by rw [G.orig_eq _ hc]; exact hn)
      (by rw [G.orig_eq _ hc]; exact hz)
  | @fan_prin e acc cs b hk hp hd =>
    refine ⟨branch e.node b, hact _ (.fan true) (by rw [branch_node]; exact hk)
      (by cases b <;> rfl), branch_node _ _, rfl, rfl, ?_⟩
    have := Hop.fan_prin (g := g') (orig := orig') (wlab := wlab') (acc := acc) (cs := cs)
      (b := b) (e := e) (by rw [G.kind_eq _ hc]; exact hk) hp hd
    rw [G.orig_eq _ hc] at this
    exact this
  | @sel_aux e acc cs b hk hp hn =>
    simp only at hc
    refine ⟨P e.node, hact _ _ hk rfl, rfl, rfl, rfl, ?_⟩
    rw [← G.orig_eq _ hc]
    exact .sel_aux (by rw [G.kind_eq _ hc]; exact hk) hp (by rw [G.orig_eq _ hc]; exact hn)
  | @sel_prin e acc cs b hk hp hd =>
    refine ⟨A1 e.node, hact _ _ hk rfl, rfl, rfl, rfl, ?_⟩
    have := Hop.sel_prin (g := g') (orig := orig') (wlab := wlab') (acc := acc) (cs := cs)
      (b := b) (e := e) (by rw [G.kind_eq _ hc]; exact hk) hp hd
    rw [G.orig_eq _ hc] at this
    exact this
  | wire_prin hk hp =>
    exact ⟨A1 _, hact _ _ hk rfl, rfl, rfl, rfl, .wire_prin (by rw [G.kind_eq _ hc]; exact hk) hp⟩
  | wire_aux hk hp =>
    exact ⟨P _, hact _ _ hk rfl, rfl, rfl, rfl, .wire_aux (by rw [G.kind_eq _ hc]; exact hk) hp⟩

/-- Chains ending outside: from an outside start they transfer; from an inside start they first
leave the gadget, and the rest transfers. -/
theorem hops_aux (G : GadgetOK g g' orig orig' dp wlab wlab' In) {c' : Cfg} (hend : ¬ In c'.1.node) :
    ∀ {c : Cfg}, Hops g orig dp wlab c c' →
      (¬ In c.1.node → Hops g' orig' dp wlab' c c') ∧
      (In c.1.node → ∃ y, InHops g orig dp wlab In c y ∧ ¬ In y.1.node ∧ Hops g' orig' dp wlab' y c') := by
  intro c h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨fun _ => .refl, fun h => absurd h hend⟩
  | @head c₀ c₁ hh hrest ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · obtain ⟨x, hxa, hxn, hc1, hc1a, hstep⟩ := G.hop_out hh h0
      have hx : ¬ In x.node := by rw [hxn]; exact h0
      obtain ⟨c1e, c1a, c1s⟩ := c₁
      obtain ⟨c0e, c0a, c0s⟩ := c₀
      simp only at hc1 hc1a hstep; subst hc1 hc1a
      by_cases h1 : In (g.get x).node
      · obtain ⟨y, hy, hyo, hyr⟩ := ih2 h1
        exact .head hstep ((G.through x c0a c1s y hxa hx h1 hy hyo).trans hyr)
      · obtain ⟨hg, hw⟩ := G.get_out x hxa hx h1
        rw [hg, hw] at hstep
        exact .head hstep (ih1 h1)
    · by_cases h1 : In c₁.1.node
      · obtain ⟨y, hy, hyo, hyr⟩ := ih2 h1
        exact ⟨y, .cons h0 hh h1 hy, hyo, hyr⟩
      · exact ⟨c₁, .last h0 hh, h1, ih1 h1⟩

/-- Hop chains between outside configurations transfer. -/
theorem hops (G : GadgetOK g g' orig orig' dp wlab wlab' In) {c c' : Cfg}
    (h : Hops g orig dp wlab c c') (hc : ¬ In c.1.node) (hc' : ¬ In c'.1.node) :
    Hops g' orig' dp wlab' c c' :=
  (G.hops_aux hc' h).1 hc

end GadgetOK

/-- **Readback transfer for a gadget without term nodes.** The readback seen through any outside
port is unchanged. -/
theorem RB.transfer_gadget {g g' : Net} {orig orig' : NodeId → Nat} {dp : NodeId → Bool}
    {wlab wlab' : Endpoint → Label} {In : NodeId → Prop} [DecidablePred In]
    (G : GadgetOK g g' orig orig' dp wlab wlab' In) (hnoterm : ∀ e, IsTermEp g e → ¬ In e.node) :
    ∀ {u x acc cs bs}, g.Active x → ¬ In x.node → RB g orig dp wlab (g.get x) (acc ++ wlab x) cs bs u →
      RB g' orig' dp wlab' (g'.get x) (acc ++ wlab' x) cs bs u := by
  have hhops : ∀ x acc cs e' acc' cs', g.Active x → ¬ In x.node →
      Hops g orig dp wlab (g.get x, acc ++ wlab x, cs) (e', acc', cs') → ¬ In e'.node →
      Hops g' orig' dp wlab' (g'.get x, acc ++ wlab' x, cs) (e', acc', cs') := by
    intro x acc cs e' acc' cs' hxa hx hh he'
    by_cases hin : In (g.get x).node
    · obtain ⟨y, hy, hyo, hyr⟩ := Hops.first_exit (c := (g.get x, acc ++ wlab x, cs)) hh hin he'
      exact (G.through x acc cs y hxa hx hin hy hyo).trans (G.hops hyr hyo he')
    · obtain ⟨hg, hw⟩ := G.get_out x hxa hx hin
      rw [hg, hw]; exact G.hops hh hin he'
  have hsub : ∀ {u : LTerm} {e' x : Endpoint} {cs : LStks} {bs : List (NodeId × LStks)},
      g.Active x → ¬ In e'.node → x.node = e'.node →
      (∀ {acc cs bs}, g.Active x → ¬ In x.node → RB g orig dp wlab (g.get x) (acc ++ wlab x) cs bs u →
        RB g' orig' dp wlab' (g'.get x) (acc ++ wlab' x) cs bs u) →
      RB g orig dp wlab (g.get x) (wlab x) cs bs u → RB g' orig' dp wlab' (g'.get x) (wlab' x) cs bs u := by
    intro u e' x cs bs hxa he' hxn ih h
    have := ih (acc := []) hxa (by rw [hxn]; exact he') (by simpa using h)
    simpa using this
  have hact : ∀ (x : Endpoint) (k : Kind), g.kind x.node = k → k.hasPort x.port = true →
      g.Active x := fun x k hk hp =>
    ⟨G.size_of_kind _ (by rw [hk]; intro h; subst h; simp [Kind.hasPort] at hp),
      by rw [hk]; exact hp⟩
  intro u
  induction u with
  | var l n =>
    intro x acc cs bs hxa hx h
    obtain ⟨e', acc', cs', hh, ht⟩ := RB.iff_hops.mp h
    cases ht with
    | lam_var hk hp hl hlx =>
      have he' := hnoterm _ (Or.inl ⟨hk, Or.inr hp⟩)
      exact RB.iff_hops.mpr ⟨_, _, _, hhops _ _ _ _ _ _ hxa hx hh he',
        .lam_var (by rw [G.kind_eq _ he']; exact hk) hp hl hlx⟩
  | lam l b ih =>
    intro x acc cs bs hxa hx h
    obtain ⟨e', acc', cs', hh, ht⟩ := RB.iff_hops.mp h
    cases ht with
    | lam_prin hk hp hb =>
      have he' := hnoterm _ (Or.inl ⟨hk, Or.inl hp⟩)
      exact RB.iff_hops.mpr ⟨_, _, _, hhops _ _ _ _ _ _ hxa hx hh he',
        .lam_prin (by rw [G.kind_eq _ he']; exact hk) hp
          (hsub (hact _ _ hk rfl) he' rfl ih hb)⟩
  | app l f a ihf iha =>
    intro x acc cs bs hxa hx h
    obtain ⟨e', acc', cs', hh, ht⟩ := RB.iff_hops.mp h
    cases ht with
    | app hk hp hf ha =>
      have he' := hnoterm _ (Or.inr ⟨hk, hp⟩)
      exact RB.iff_hops.mpr ⟨_, _, _, hhops _ _ _ _ _ _ hxa hx hh he',
        .app (by rw [G.kind_eq _ he']; exact hk) hp (hsub (hact _ _ hk rfl) he' rfl ihf hf)
          (hsub (hact _ _ hk rfl) he' rfl iha ha)⟩

end Net
end SL2
end LambdaEval
