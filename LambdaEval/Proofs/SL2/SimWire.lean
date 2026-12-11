import LambdaEval.Proofs.SL2.Readback
import LambdaEval.Proofs.SL2.WF

/-!
# Readback Through Wire Elimination

Removing a transparent wire node `w` preserves the readback seen through every outside port. The
port that pointed into `w` takes the label of the wire's far side appended to its own.
-/

set_option linter.deprecated false

namespace LambdaEval
namespace SL2
namespace Net

open EAL1 (Label LTerm)

variable {g : Net} {orig : NodeId → Nat} {dp : NodeId → Bool} {wlab : Endpoint → Label}

theorem lt_size_of_kind' (hg : g.WellFormed) {i : NodeId} (h : g.kind i ≠ .dead) : i < g.size := by
  by_contra hc; exact h (hg.dead_above i (Nat.le_of_not_lt hc))

/-- Hops leaving a wire node. -/
theorem Hop.wire_inv {e : Endpoint} {acc : Label} {cs : LStks} {c' : Cfg}
    (h : Hop g orig dp wlab (e, acc, cs) c') (hk : g.kind e.node = .wire) :
    (e.port = .prin ∧ c' = (g.get (A1 e.node), acc ++ wlab (A1 e.node), cs.fz (dp e.node))) ∨
    (e.port = .aux1 ∧ c' = (g.get (P e.node), acc ++ wlab (P e.node), cs.fz (dp e.node))) := by
  cases h with
  | fan_aux hk' => rw [hk] at hk'; cases hk'
  | fan_prin hk' => rw [hk] at hk'; cases hk'
  | sel_aux hk' => rw [hk] at hk'; cases hk'
  | sel_prin hk' => rw [hk] at hk'; cases hk'
  | wire_prin _ hp => exact Or.inl ⟨hp, rfl⟩
  | wire_aux _ hp => exact Or.inr ⟨hp, rfl⟩

/-- The new labels after eliminating wire `w`. -/
def wlabElim (g : Net) (wlab : Endpoint → Label) (w : NodeId) (x : Endpoint) : Label :=
  if g.get x = P w then wlab x ++ wlab (A1 w)
  else if g.get x = A1 w then wlab x ++ wlab (P w) else wlab x

theorem elimWire_gadget (hg : g.WellFormed) {w : NodeId} (hw : g.kind w = .wire) (hdw : dp w = true) :
    GadgetOK g (g.elimWire w) orig orig dp wlab (wlabElim g wlab w) (· = w) := by
  have hwlt : w < g.size := by
    by_contra h; have := hg.dead_above w (Nat.le_of_not_lt h); rw [hw] at this; cases this
  have hPa : g.Active (P w) := ⟨hwlt, by simp [P, hw, Kind.hasPort]⟩
  have hAa : g.Active (A1 w) := ⟨hwlt, by simp [A1, hw, Kind.hasPort]⟩
  -- an outside port pointing at `P w` / `A1 w` is the wire's neighbour
  have hx_of : ∀ x : Endpoint, g.Active x → ∀ p : Endpoint, g.Active p → g.get x = p →
      g.get p = x := fun x hx p _ h => by rw [← h, hg.symm x hx]
  -- the targets of the wire's ports, and that the wire is not a loop when entered from outside
  have hwp : ∀ y : Endpoint, g.Active y → y.node = w → y = P w ∨ y = A1 w := by
    intro y hy hn
    obtain ⟨n, p⟩ := y
    simp only at hn; subst hn
    have := hy.2; rw [hw] at this
    cases p <;> simp_all [P, A1, Kind.hasPort]
  have hPA : g.get (P w) ≠ A1 w → g.get (A1 w) ≠ P w := fun h c => h (by rw [← c, hg.symm _ hAa])
  refine ⟨fun i hi => lt_size_of_kind' hg hi, fun i hi => ?_, fun _ _ => rfl, ?_, ?_⟩
  · simp only [elimWire_kind, if_neg hi]
  · intro x _ hx hy
    have hne1 : g.get x ≠ P w := fun h => hy (by rw [h]; rfl)
    have hne2 : g.get x ≠ A1 w := fun h => hy (by rw [h]; rfl)
    refine ⟨?_, by simp [wlabElim, hne1, hne2]⟩
    rw [elimWire_get]
    split
    · rfl
    · have h1 : x ≠ g.get (P w) := fun h => hne1 (by rw [h, hg.symm _ hPa])
      have h2 : x ≠ g.get (A1 w) := fun h => hne2 (by rw [h, hg.symm _ hAa])
      rw [if_neg h1, if_neg h2]
  · intro x acc cs y hxa hx hin hy hyo
    have hxw : x.node ≠ w := hx
    -- the first hop leaves the wire
    have hfirst : ∀ {c'}, Hop g orig dp wlab (g.get x, acc ++ wlab x, cs) c' →
        (g.get x = P w ∧ c' = (g.get (A1 w), acc ++ wlab x ++ wlab (A1 w), cs)) ∨
        (g.get x = A1 w ∧ c' = (g.get (P w), acc ++ wlab x ++ wlab (P w), cs)) := by
      intro c' h
      have hk : g.kind (g.get x).node = .wire := by rw [show (g.get x).node = w from hin]; exact hw
      have hdx : dp (g.get x).node = true := by rw [show (g.get x).node = w from hin]; exact hdw
      rcases Hop.wire_inv h hk with ⟨hp, hc⟩ | ⟨hp, hc⟩ <;> rw [hdx, LStks.fz_true] at hc
      · left
        have : g.get x = P w := by
          rcases hgx : g.get x with ⟨n, p⟩
          rw [hgx] at hin hp; simp only at hin hp; subst hin hp; rfl
        refine ⟨this, ?_⟩; rw [hc, this]; rfl
      · right
        have : g.get x = A1 w := by
          rcases hgx : g.get x with ⟨n, p⟩
          rw [hgx] at hin hp; simp only at hin hp; subst hin hp; rfl
        refine ⟨this, ?_⟩; rw [hc, this]; rfl
    -- after one hop we are outside
    have hnl : g.get (P w) ≠ A1 w ∨ True := Or.inr trivial
    cases hy with
    | last _ hh =>
      rcases hfirst hh with ⟨hgx, rfl⟩ | ⟨hgx, rfl⟩
      · have ha : g.get (P w) = x := by rw [← hgx, hg.symm _ hxa]
        have hloop : g.get (P w) ≠ A1 w := fun h => hxw (by rw [← ha, h]; rfl)
        have hb : x ≠ g.get (A1 w) := fun h => by
          have := congrArg g.get h; rw [hg.symm _ hAa, hgx] at this; cases this
        rw [elimWire_get, if_neg hloop, if_pos ha.symm]
        simp only [wlabElim, hgx, if_true, List.append_assoc]; exact .refl
      · have hb : g.get (A1 w) = x := by rw [← hgx, hg.symm _ hxa]
        have hloop : g.get (P w) ≠ A1 w := fun h => by
          have := congrArg g.get h; rw [hg.symm _ hPa, hb] at this; exact hxw (by rw [← this]; rfl)
        have ha : x ≠ g.get (P w) := fun h => by
          have := congrArg g.get h; rw [hg.symm _ hPa, hgx] at this; cases this
        rw [elimWire_get, if_neg hloop, if_neg ha, if_pos hb.symm]
        have hAP : A1 w ≠ P w := by simp [A1, P]
        simp only [wlabElim, hgx, hAP, if_false, if_true, List.append_assoc]
        exact .refl
    | cons _ hh hin' _ =>
      exfalso
      rcases hfirst hh with ⟨hgx, rfl⟩ | ⟨hgx, rfl⟩
      · have ha : g.get (P w) = x := by rw [← hgx, hg.symm _ hxa]
        rcases hwp _ (hg.target_active _ hAa) hin' with h | h
        · have := congrArg g.get h; rw [hg.symm _ hAa, ha] at this; exact hxw (by rw [← this]; rfl)
        · exact hg.no_self_loop _ hAa h
      · have hb : g.get (A1 w) = x := by rw [← hgx, hg.symm _ hxa]
        rcases hwp _ (hg.target_active _ hPa) hin' with h | h
        · exact hg.no_self_loop _ hPa h
        · have := congrArg g.get h; rw [hg.symm _ hPa, hb] at this; exact hxw (by rw [← this]; rfl)

end Net
end SL2
end LambdaEval
