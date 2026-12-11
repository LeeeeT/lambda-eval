import LambdaEval.Proofs.SL2.SimSelCopy

/-!
# Copies by a `Δ⁰`

`Δ⁰ ⋈ @`: the function port of the `@` node `x` faces the principal port of the `Δ⁰` `f`. No
readback reaches `x`: its result port needs a readback of its function port, which would enter a
`Δ⁰` at its principal port, and no rule does that. No readback crosses `f` either: crossing it
from an auxiliary port lands on the function port of `x`, which no rule leaves. So the copy only
rewrites dead nodes.
-/

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace LambdaEval
namespace SL2
namespace Net

open EAL1 (Label LTerm)

local macro "nomega" : tactic => `(tactic| ((try simp only [LambdaEval.SL2.NodeId] at *); omega))

variable {g : Net} {orig : NodeId → Nat} {dp : NodeId → Bool} {wlab : Endpoint → Label}

/-- **`Δ⁰ ⋈ @` preserves the readback.** -/
theorem stepCopy0App_RB {f x : NodeId} (hg : g.WellFormed) (hf : g.kind f = .fan false)
    (hx : g.kind x = .app) (hp : g.PairHyp f x) {u : LTerm}
    (hrb : RB g orig dp wlab (g.get (P 0)) (wlab (P 0)) {} [] u) :
    RB (g.stepCopy f x) orig dp wlab ((g.stepCopy f x).get (P 0)) (wlab (P 0)) {} [] u := by
  rw [stepCopy_eq hx]
  have ok : ReplaceOK g [f, x] [.app, .app, .fan true, .fan true] (cpI g) (cpBM g f x) :=
    copy_ok' hg hf hx (Or.inr rfl) hp.pu hp.ne
  obtain ⟨hfl, hf0⟩ := nd_of_kind hg hf (by simp)
  obtain ⟨hxl, hx0⟩ := nd_of_kind hg hx (by simp)
  -- every hop from inside the gadget stays inside
  have G : GadgetOK g (cpNet g f x .app) orig orig dp wlab wlab (InRep g [f, x] 4) := by
    refine replace_gadget (K := [.app, .app, .fan true, .fan true]) hg ok (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => True) ?_ (fun _ _ _ _ _ _ => trivial)
    rintro ⟨z, a, cs⟩ c' c₂ - hin hh
    refine ⟨c', .refl, fun _ => trivial, fun hout => ?_⟩
    exfalso; apply hout
    obtain ⟨h1, h2, -, h4⟩ := Hop.kind_ok hh
    rcases hin with hm | ⟨hle, -⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with hm | hm
      · -- a hop from `f` is a `Δ⁰` crossing to the function port of `x`
        cases hh with
        | fan_aux => have := hp.pu; simp only [P] at this; exact Or.inl (by simp [hm, P, this])
        | fan_prin hk => rw [hm, hf] at hk; cases hk
        | sel_aux hk => rw [hm, hf] at hk; cases hk
        | sel_prin hk => rw [hm, hf] at hk; cases hk
        | wire_prin hk => rw [hm, hf] at hk; cases hk
        | wire_aux hk => rw [hm, hf] at hk; cases hk
      · exact absurd (by rw [hm]; exact hx) h4
    · exact absurd (hg.dead_above _ hle) h2
  refine RB.transfer_root' G (fun z hz hin => ?_) hg ?_ hrb
  · rcases hin with hm | ⟨hle, -⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with hn | hn
      · exfalso
        rcases hz with ⟨hk, -⟩ | ⟨hk, -⟩ <;> rw [hn, hf] at hk <;> cases hk
      · rcases hz with ⟨hk, -⟩ | ⟨hk, hzp⟩
        · rw [hn, hx] at hk; cases hk
        · right; left
          refine ⟨hk, hzp, Or.inr ?_⟩
          rw [hn, hp.pv]; exact ⟨hf, rfl⟩
    · exfalso
      rcases hz with ⟨hk, -⟩ | ⟨hk, -⟩ <;> rw [hg.dead_above _ hle] at hk <;> cases hk
  · simp only [InRep, List.mem_cons, List.not_mem_nil, or_false, not_or, not_and, not_lt]
    exact ⟨⟨Ne.symm hf0, Ne.symm hx0⟩, fun h => by have := hg.root_pos; nomega⟩

end Net
end SL2
end LambdaEval
