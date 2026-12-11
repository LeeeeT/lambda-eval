import LambdaEval.Proofs.SL2.SimGarbage

/-!
# Readback Through Rules That Kill a Term Node

`ε ⋈ λ`, `ε ⋈ @` and the `@`-garbage rule kill a `λ`/`@` node `x` without moving any other term
node. No readback derivation uses `x`:

- `λ`'s variable port needs `x` on the binder list, and `x`'s principal port is never entered;
- `@`'s result port needs a readback of the function port, which faces the eraser;
- the other ports of `x` are linked only to the eraser, which no chain can leave.

`RB.transfer_gadget'` generalizes `RB.transfer_gadget` to gadgets with such dead term endpoints.
-/

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace LambdaEval
namespace SL2
namespace Net

open EAL1 (Label LTerm)

local macro "nomega" : tactic => `(tactic| ((try simp only [LambdaEval.SL2.NodeId] at *); omega))

variable {g : Net} {orig : NodeId → Nat} {dp : NodeId → Bool} {wlab : Endpoint → Label}

theorem lookupSuffix_none {l : NodeId} {st : Stks} :
    ∀ {bs : List (NodeId × Stks)} {i : Nat}, l ∉ bs.map Prod.fst → lookupSuffix l st bs i = none
  | [], _, _ => rfl
  | (l', st') :: rest, i, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    unfold lookupSuffix
    rw [if_neg (fun hc => h.1 hc.1.symm)]
    exact lookupSuffix_none h.2

theorem lookupExact_none {l : NodeId} {st : Stks} :
    ∀ {bs : List (NodeId × Stks)} {i : Nat}, l ∉ bs.map Prod.fst → lookupExact l st bs i = none
  | [], _, _ => rfl
  | (l', st') :: rest, i, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    unfold lookupExact
    rw [if_neg (fun hc => h.1 hc.1.symm)]
    exact lookupExact_none h.2

theorem lookupBinder_none {l : NodeId} {st : Stks} {bs : List (NodeId × Stks)}
    (h : l ∉ bs.map Prod.fst) : lookupBinder l st bs = none := by
  unfold lookupBinder; rw [lookupExact_none h]; exact lookupSuffix_none h

/-- Readback never starts at an eraser. -/
theorem RB.not_era {e : Endpoint} {acc cs bs u} (h : RB g orig dp wlab e acc cs bs u)
    (hk : g.kind e.node = .era) : False := by
  cases h with
  | lam_prin hk' => rw [hk] at hk'; cases hk'
  | lam_var hk' => rw [hk] at hk'; cases hk'
  | app hk' => rw [hk] at hk'; cases hk'
  | fan_aux hk' => rw [hk] at hk'; cases hk'
  | fan_prin hk' => rw [hk] at hk'; cases hk'
  | sel_aux hk' => rw [hk] at hk'; cases hk'
  | sel_prin hk' => rw [hk] at hk'; cases hk'
  | wire_prin hk' => rw [hk] at hk'; cases hk'
  | wire_aux hk' => rw [hk] at hk'; cases hk'

/-- No readback starts at the principal port of a `Δ⁰`. -/
theorem RB.not_fan0_prin {e : Endpoint} {acc cs bs u} (h : RB g orig dp wlab e acc cs bs u)
    (hk : g.kind e.node = .fan false) (hp : e.port = .prin) : False := by
  cases h with
  | lam_prin hk' => rw [hk] at hk'; cases hk'
  | lam_var hk' => rw [hk] at hk'; cases hk'
  | app hk' => rw [hk] at hk'; cases hk'
  | fan_aux _ he' =>
    have := congrArg Endpoint.port he'
    rw [hp] at this; exact branch_port_ne_prin _ _ this.symm
  | fan_prin hk' => rw [hk] at hk'; cases hk'
  | sel_aux hk' => rw [hk] at hk'; cases hk'
  | sel_prin hk' => rw [hk] at hk'; cases hk'
  | wire_prin hk' => rw [hk] at hk'; cases hk'
  | wire_aux hk' => rw [hk] at hk'; cases hk'

/-- Kinds no hop leaves. -/
def NoHop (k : Kind) : Prop := k = .era ∨ k = .lam ∨ k = .app

/-- A hop goes to the target of a port of its node. -/
theorem Hop.via_port (hsz : ∀ i, g.kind i ≠ .dead → i < g.size) {c c₂ : Cfg}
    (h : Hop g orig dp wlab c c₂) :
    ∃ q : Endpoint, g.Active q ∧ q.node = c.1.node ∧ c₂.1 = g.get q := by
  have hact : ∀ (q : Endpoint) (k : Kind), g.kind q.node = k → k.hasPort q.port = true →
      g.Active q := fun q k hk hp =>
    ⟨hsz _ (by rw [hk]; intro h; subst h; simp [Kind.hasPort] at hp), by rw [hk]; exact hp⟩
  cases h with
  | fan_aux hk => exact ⟨P _, hact _ _ hk rfl, rfl, rfl⟩
  | @fan_prin e acc cs b hk hp =>
    exact ⟨branch e.node b, hact _ (.fan true) (by rw [branch_node]; exact hk) (by cases b <;> rfl),
      branch_node _ _, rfl⟩
  | sel_aux hk => exact ⟨P _, hact _ _ hk rfl, rfl, rfl⟩
  | sel_prin hk => exact ⟨A1 _, hact _ _ hk rfl, rfl, rfl⟩
  | wire_prin hk => exact ⟨A1 _, hact _ _ hk rfl, rfl, rfl⟩
  | wire_aux hk => exact ⟨P _, hact _ _ hk rfl, rfl, rfl⟩

theorem Hop.not_nohop {c c₂ : Cfg} (h : Hop g orig dp wlab c c₂) : ¬ NoHop (g.kind c.1.node) := by
  obtain ⟨z, a, cs⟩ := c
  obtain ⟨h1, -, h3, h4⟩ := Hop.kind_ok h
  rintro (h' | h' | h') <;> simp_all

/-- How a term endpoint inside the gadget is unusable. -/
def DeadTerm (g : Net) (In : NodeId → Prop) (e : Endpoint) : Prop :=
  (g.kind e.node = .lam ∧ e.port = .aux1) ∨
  (g.kind e.node = .app ∧ e.port = .aux1 ∧ (g.kind (g.get (P e.node)).node = .era ∨
    (g.kind (g.get (P e.node)).node = .fan false ∧ (g.get (P e.node)).port = .prin))) ∨
  (∀ y, g.Active y → g.get y = e → In y.node ∧ NoHop (g.kind y.node))

/-- No chain from an outside port lands on an endpoint all of whose linked ports are inside
no-hop nodes. -/
theorem Hops.not_land {In : NodeId → Prop} (hsz : ∀ i, g.kind i ≠ .dead → i < g.size)
    {x : Endpoint} {a a' : Label} {cs cs' : LStks} {e' : Endpoint}
    (hxa : g.Active x) (hx : ¬ In x.node)
    (hh : Hops g orig dp wlab (g.get x, a, cs) (e', a', cs'))
    (hc : ∀ y, g.Active y → g.get y = e' → In y.node ∧ NoHop (g.kind y.node)) : False := by
  rcases Relation.ReflTransGen.cases_tail hh with h | ⟨c, -, hl⟩
  · have := congrArg (·.1) h; simp only at this
    exact hx (hc x hxa this.symm).1
  · obtain ⟨q, hqa, hqn, hq⟩ := Hop.via_port hsz hl
    simp only at hq
    have := (hc q hqa hq.symm).2
    rw [hqn] at this
    exact Hop.not_nohop hl this


/-- **Readback transfer for a gadget whose term endpoints are dead.** -/
theorem RB.transfer_gadget' {g g' : Net} {orig orig' : NodeId → Nat} {dp : NodeId → Bool}
    {wlab wlab' : Endpoint → Label} {In : NodeId → Prop} [DecidablePred In]
    (G : GadgetOK g g' orig orig' dp wlab wlab' In)
    (hterm : ∀ e, IsTermEp g e → In e.node → DeadTerm g In e) :
    ∀ {u x acc cs bs}, (∀ l ∈ bs.map Prod.fst, ¬ In l) → g.Active x → ¬ In x.node →
      RB g orig dp wlab (g.get x) (acc ++ wlab x) cs bs u →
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
  have hact : ∀ (x : Endpoint) (k : Kind), g.kind x.node = k → k.hasPort x.port = true →
      g.Active x := fun x k hk hp =>
    ⟨G.size_of_kind _ (by rw [hk]; intro h; subst h; simp [Kind.hasPort] at hp),
      by rw [hk]; exact hp⟩
  intro u
  induction u with
  | var l n =>
    intro x acc cs bs hbs hxa hx h
    obtain ⟨e', acc', cs', hh, ht⟩ := RB.iff_hops.mp h
    cases ht with
    | lam_var hk hp hl hlx =>
      by_cases he' : In e'.node
      · exfalso
        rcases hterm _ (Or.inl ⟨hk, Or.inr hp⟩) he' with ⟨-, -⟩ | ⟨hk2, -⟩ | hc
        · rw [lookupBinder_none (fun hm => hbs _ (by simpa [stripBs, List.map_map] using hm) he')]
            at hl
          cases hl
        · rw [hk] at hk2; cases hk2
        · exact Hops.not_land G.size_of_kind hxa hx hh hc
      exact RB.iff_hops.mpr ⟨_, _, _, hhops _ _ _ _ _ _ hxa hx hh he',
        .lam_var (by rw [G.kind_eq _ he']; exact hk) hp hl hlx⟩
  | lam l b ih =>
    intro x acc cs bs hbs hxa hx h
    obtain ⟨e', acc', cs', hh, ht⟩ := RB.iff_hops.mp h
    cases ht with
    | lam_prin hk hp hb =>
      by_cases he' : In e'.node
      · exfalso
        rcases hterm _ (Or.inl ⟨hk, Or.inl hp⟩) he' with ⟨-, hp2⟩ | ⟨hk2, -⟩ | hc
        · rw [hp] at hp2; cases hp2
        · rw [hk] at hk2; cases hk2
        · exact Hops.not_land G.size_of_kind hxa hx hh hc
      have hbs' : ∀ l' ∈ ((e'.node, cs'.fz (dp e'.node)) :: bs).map Prod.fst, ¬ In l' := by
        intro l' hl'
        simp only [List.map_cons, List.mem_cons] at hl'
        rcases hl' with rfl | hl'
        · exact he'
        · exact hbs _ hl'
      have hA := hact (A2 e'.node) _ hk rfl
      have := ih (acc := []) hbs' hA he' (by simpa using hb)
      exact RB.iff_hops.mpr ⟨_, _, _, hhops _ _ _ _ _ _ hxa hx hh he',
        .lam_prin (by rw [G.kind_eq _ he']; exact hk) hp (by simpa using this)⟩
  | app l f a ihf iha =>
    intro x acc cs bs hbs hxa hx h
    obtain ⟨e', acc', cs', hh, ht⟩ := RB.iff_hops.mp h
    cases ht with
    | app hk hp hf ha =>
      by_cases he' : In e'.node
      · exfalso
        rcases hterm _ (Or.inr ⟨hk, hp⟩) he' with ⟨hk2, -⟩ | ⟨-, -, hke⟩ | hc
        · rw [hk] at hk2; cases hk2
        · rcases hke with hke | ⟨hke, hpe⟩
          · exact RB.not_era hf hke
          · exact RB.not_fan0_prin hf hke hpe
        · exact Hops.not_land G.size_of_kind hxa hx hh hc
      have hf' := ihf (acc := []) hbs (hact (P e'.node) _ hk rfl) he' (by simpa using hf)
      have ha' := iha (acc := []) hbs (hact (A2 e'.node) _ hk rfl) he' (by simpa using ha)
      exact RB.iff_hops.mpr ⟨_, _, _, hhops _ _ _ _ _ _ hxa hx hh he',
        .app (by rw [G.kind_eq _ he']; exact hk) hp (by simpa using hf') (by simpa using ha')⟩

/-- Readback transfer from the root through such a gadget. -/
theorem RB.transfer_root' {g g' : Net} {orig orig' : NodeId → Nat} {dp : NodeId → Bool}
    {wlab wlab' : Endpoint → Label} {In : NodeId → Prop} [DecidablePred In]
    (G : GadgetOK g g' orig orig' dp wlab wlab' In)
    (hterm : ∀ e, IsTermEp g e → In e.node → DeadTerm g In e)
    (hg : g.WellFormed) (h0 : ¬ In 0) {u : LTerm}
    (h : RB g orig dp wlab (g.get (P 0)) (wlab (P 0)) {} [] u) :
    RB g' orig' dp wlab' (g'.get (P 0)) (wlab' (P 0)) {} [] u := by
  have hact : g.Active (P 0) := ⟨hg.root_pos, by simp [P, hg.root_kind, Kind.hasPort]⟩
  have := RB.transfer_gadget' G hterm (acc := []) (bs := []) (by simp) hact h0 (by simpa using h)
  simpa using this

section NoHopGadget

variable {D : List NodeId} {K : List Kind} {bm : List (Endpoint × Endpoint)}

/-- A `replace` killing only erasers and term nodes: no chain crosses it. -/
theorem replace_gadget_nohop (hg : g.WellFormed) (ok : ReplaceOK g D K [] bm)
    (hD : ∀ i ∈ D, NoHop (g.kind i)) :
    GadgetOK g (g.replace D K [] bm) orig orig dp wlab wlab (InRep g D K.length) := by
  refine ⟨fun i hi => lt_size_of_kind' hg hi, fun i hi => ?_, fun _ _ => rfl, ?_, ?_⟩
  · simp only [InRep, not_or, not_and, not_lt] at hi
    rw [replace_kind, if_neg hi.1]
    split
    · rename_i hle
      rw [hg.dead_above i hle, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by
        have := hi.2 hle; nomega)]; rfl
    · rfl
  · intro x hxa hx hy
    simp only [InRep, not_or] at hy
    exact ⟨by rw [replace_get_old hxa.1]; exact imgB_out ok hy.1, rfl⟩
  · intro x acc cs y hxa hx hin hy hyo
    exfalso
    obtain ⟨c', hh, -⟩ := InHops.first hy
    have hk := Hop.not_nohop hh
    simp only at hk
    rcases hin with hm | ⟨hle, -⟩
    · exact hk (hD _ hm)
    · obtain ⟨-, h2, -⟩ := Hop.kind_ok hh
      exact h2 (hg.dead_above _ hle)

end NoHopGadget

/-- The only port linked to a port `q` whose partner is `P e` is `P e`. -/
theorem linked_only (hg : g.WellFormed) {e : NodeId} {q : Endpoint} (hPe : g.Active (P e))
    (hq : g.get (P e) = q) : ∀ y, g.Active y → g.get y = q → y = P e := by
  intro y hy hyq
  have h1 := hg.symm _ hy
  have h2 := hg.symm _ hPe
  rw [hyq] at h1; rw [hq] at h2; rw [← h1, h2]

/-- **`ε ⋈ λ` and `ε ⋈ @` preserve the readback.** -/
theorem stepErase_term_RB {e x : NodeId} (hg : g.WellFormed) (he : g.kind e = .era)
    (hx : g.kind x = .lam ∨ g.kind x = .app) (hp : g.PairHyp e x) {u : LTerm}
    (hrb : RB g orig dp wlab (g.get (P 0)) (wlab (P 0)) {} [] u) :
    RB (g.stepErase e x) orig dp wlab ((g.stepErase e x).get (P 0)) (wlab (P 0)) {} [] u := by
  obtain ⟨hne, hpr, hpr'⟩ := hp
  have hne' := Ne.symm hne
  obtain ⟨hel, he0⟩ := nd_of_kind hg he (by simp)
  have hPe : g.Active (P e) := ⟨hel, by simp [P, he, Kind.hasPort]⟩
  have hxl : x < g.size := by rcases hx with h | h <;> exact (nd_of_kind hg h (by simp)).1
  have hx0 : x ≠ 0 := by rcases hx with h | h <;> exact (nd_of_kind hg h (by simp)).2
  have ok : ReplaceOK g [e, x] [.era, .era] [] [(A1 x, P g.size), (A2 x, P (g.size+1))] := by
    rcases hx with hk | hk <;> replace_ok
  have hD : ∀ i ∈ [e, x], NoHop (g.kind i) := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact Or.inl he
    · rcases hx with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  have G := replace_gadget_nohop (orig := orig) (dp := dp) (wlab := wlab) hg ok hD
  have r := RB.transfer_root' G (fun z hz hin => by
      rcases hin with hm | ⟨hle, -⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with hn | hn
        · exfalso
          rcases hz with ⟨hk, -⟩ | ⟨hk, -⟩ <;> rw [hn, he] at hk <;> cases hk
        · rcases hz with ⟨hk, hp | hp⟩ | ⟨hk, hp⟩
          · right; right
            intro y hy hyz
            have hzq : z = P x := by obtain ⟨n, p⟩ := z; simp_all [P]
            have := linked_only hg hPe hpr y hy (by rw [hyz, hzq])
            subst this
            exact ⟨Or.inl (by simp [P]), Or.inl he⟩
          · exact Or.inl ⟨hk, hp⟩
          · right; left
            refine ⟨hk, hp, Or.inl ?_⟩
            rw [hn, hpr']; exact he
      · exfalso
        rcases hz with ⟨hk, -⟩ | ⟨hk, -⟩ <;> rw [hg.dead_above _ hle] at hk <;> cases hk)
    hg (by simp only [InRep, List.mem_cons, List.not_mem_nil, or_false, not_or, not_and,
      not_lt]; exact ⟨⟨Ne.symm he0, Ne.symm hx0⟩, fun h => by have := hg.root_pos; nomega⟩) hrb
  rcases hx with hk | hk <;> simp only [stepErase, hk] <;> exact r

/-- **The `@`-garbage rule preserves the readback**: an eraser on the result port of `@` becomes
erasers on its function and argument ports. -/
theorem garbageApp_RB {e x : NodeId} (hg : g.WellFormed) (he : g.kind e = .era)
    (hx : g.kind x = .app) (hpe : g.get (P e) = A1 x) (hxe : x ≠ e)
    (ok : ReplaceOK g [e, x] [.era, .era] [] [(P x, P g.size), (A2 x, P (g.size+1))])
    {u : LTerm} (hrb : RB g orig dp wlab (g.get (P 0)) (wlab (P 0)) {} [] u) :
    RB (g.replace [e, x] [.era, .era] [] [(P x, P g.size), (A2 x, P (g.size+1))]) orig dp wlab
      ((g.replace [e, x] [.era, .era] [] [(P x, P g.size), (A2 x, P (g.size+1))]).get (P 0))
      (wlab (P 0)) {} [] u := by
  obtain ⟨hel, he0⟩ := nd_of_kind hg he (by simp)
  obtain ⟨hxl, hx0⟩ := nd_of_kind hg hx (by simp)
  have hPe : g.Active (P e) := ⟨hel, by simp [P, he, Kind.hasPort]⟩
  have hD : ∀ i ∈ [e, x], NoHop (g.kind i) := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact Or.inl he
    · exact Or.inr (Or.inr hx)
  have G := replace_gadget_nohop (orig := orig) (dp := dp) (wlab := wlab) hg ok hD
  exact RB.transfer_root' G (fun z hz hin => by
      rcases hin with hm | ⟨hle, -⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with hn | hn
        · exfalso
          rcases hz with ⟨hk, -⟩ | ⟨hk, -⟩ <;> rw [hn, he] at hk <;> cases hk
        · rcases hz with ⟨hk, -⟩ | ⟨hk, hp⟩
          · rw [hn, hx] at hk; cases hk
          · right; right
            intro y hy hyz
            have hzq : z = A1 x := by obtain ⟨n, p⟩ := z; simp_all [A1]
            have := linked_only hg hPe hpe y hy (by rw [hyz, hzq])
            subst this
            exact ⟨Or.inl (by simp [P]), Or.inl he⟩
      · exfalso
        rcases hz with ⟨hk, -⟩ | ⟨hk, -⟩ <;> rw [hg.dead_above _ hle] at hk <;> cases hk)
    hg (by simp only [InRep, List.mem_cons, List.not_mem_nil, or_false, not_or, not_and,
      not_lt]; exact ⟨⟨Ne.symm he0, Ne.symm hx0⟩, fun h => by have := hg.root_pos; nomega⟩) hrb

/-- **Every garbage rule preserves the readback.** -/
theorem garbage_RB_all (hg : g.WellFormed) {e : NodeId} {g' : Net} (he : g.kind e = .era)
    (h : g.garbage e = some g')
    (hd1 : ∀ i, g.kind i = .fan true → dp i = true) (hdn : dp g.size = true) {u : LTerm}
    (hrb : RB g orig dp wlab (g.get (P 0)) (wlab (P 0)) {} [] u) :
    ∃ orig' dp' wlab', (∀ i, dp' i = dp i ∨ g'.kind i = .dead) ∧
      RB g' orig' dp' wlab' (g'.get (P 0)) (wlab' (P 0)) {} [] u := by
  by_cases hnapp : g.kind (g.get (P e)).node = .app
  · obtain ⟨hel, he0⟩ := nd_of_kind hg he (by simp)
    have hPe : g.Active (P e) := ⟨hel, by simp [P, he, Kind.hasPort]⟩
    have hsym := hg.symm _ hPe
    have hta := hg.target_active _ hPe
    unfold garbage at h
    generalize ht : g.get (P e) = t at h hsym hta hnapp
    obtain ⟨x, q⟩ := t
    simp only at h hnapp
    split at h
    · cases h
    rename_i hc
    simp only [not_or] at hc
    obtain ⟨hq, hne⟩ := hc
    have hne' := Ne.symm hne
    have hxl := hta.1
    have hx0 : x ≠ 0 := by
      rintro rfl; have := hta.2; cases q <;> simp_all [hg.root_kind, Kind.hasPort]
    split at h <;> cases h <;> rename_i hk <;> rw [hk] at hnapp <;> try cases hnapp
    exact ⟨_, _, _, fun _ => Or.inl rfl, garbageApp_RB hg he hk ht hne (by replace_ok) hrb⟩
  · exact garbage_RB hg he h hnapp hd1 hdn hrb

end Net
end SL2
end LambdaEval
