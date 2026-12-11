import LambdaEval.Proofs.SL2.Readback

/-!
# The Walk Finds a Redex

If the readback of the root contains a β-redex, the walk `findRedexAux` returns an active pair
(given enough fuel). So when the evaluator stops because the walk found nothing (and the walk did
not run out of fuel), the readback is β-normal.

The walk follows the readback's moves: it ignores origins and binder lists, and keeps only the
bits of the level-1 stack. At an `@`, the function part starts at `g.get (P @)`; on the way to a
`λ`, a readback path leaves only principal ports until it first arrives at one, and the walk checks
every such arrival for an active pair.
-/

namespace LambdaEval
namespace Term

/-- `t` contains a β-redex. -/
inductive HasRedex : Term → Prop
  | beta (b a : Term) : HasRedex (.app (.lam b) a)
  | lam {b : Term} : HasRedex b → HasRedex (.lam b)
  | appL {f : Term} (a : Term) : HasRedex f → HasRedex (.app f a)
  | appR (f : Term) {a : Term} : HasRedex a → HasRedex (.app f a)

theorem HasRedex.of_step {t t' : Term} (h : BetaStep t t') : HasRedex t := by
  induction h with
  | beta b a => exact .beta b a
  | lam _ ih => exact .lam ih
  | appL _ ih => exact .appL _ ih
  | appR _ ih => exact .appR _ ih

theorem isNormal_of_not_hasRedex {t : Term} (h : ¬ HasRedex t) : IsNormal t :=
  fun _ hs => h (HasRedex.of_step hs)

end Term

namespace SL2
namespace Net

open EAL1 (Label LTerm)

variable {g : Net} {orig : NodeId → Nat} {dp : NodeId → Bool} {wlab : Endpoint → Label}

/-- The walk's stack carries the bits of the readback's level-1 entries. -/
def WRel (st : Stks) (cs : LStks) : Prop := st.s1.map Prod.snd = cs.all.map Prod.snd

theorem WRel.fz {st : Stks} {cs : LStks} (h : WRel st cs) (d : Bool) : WRel st (cs.fz d) := by
  cases d <;> simpa [WRel] using h

theorem WRel.push {st : Stks} {cs : LStks} (h : WRel st cs) (lvl : Bool) (o o' : Nat) (b : Bool)
    (c : Bool) (o'' : Nat) :
    WRel (st.push lvl (o, b)) ((cs.push lvl (o', b)).note c o'') := by
  cases lvl <;> simpa [WRel, Stks.push, LStks.push, LStks.all] using h

theorem WRel.pop {st : Stks} {cs : LStks} {x : Ent} (h : WRel st (cs.push true x)) :
    ∃ st', st.pop true = some (x.2, st') ∧ WRel st' cs := by
  unfold WRel at h
  rcases hs : st.s1 with _ | ⟨y, r⟩
  · rw [hs] at h; simp [LStks.push, LStks.all] at h
  · rw [hs] at h
    simp only [LStks.push, LStks.all, if_true, List.cons_append, List.map_cons,
      List.cons.injEq] at h
    refine ⟨{ st with s1 := r }, ?_, ?_⟩
    · simp [Stks.pop, hs, h.1]
    · simpa [WRel, LStks.all] using h.2

theorem ep_eq_P {e : Endpoint} (h : e.port = .prin) : e = P e.node := by
  cases e; simp_all [P]

/-- Two nodes facing at their principal ports, the first an `@`, fan or selector and the second a
`λ`, level-1 fan or selector, are an active pair. -/
theorem active_of_facing (hg : g.WellFormed) {x y : NodeId}
    (hx : g.kind x = .app ∨ (∃ l, g.kind x = .fan l) ∨ (∃ b, g.kind x = .sel b))
    (hy : g.kind y = .lam ∨ g.kind y = .fan true ∨ (∃ b, g.kind y = .sel b))
    (hxy : g.get (P x) = P y) : g.isActivePair x y = true := by
  have hxa : g.Active (P x) := by
    refine ⟨Nat.lt_of_not_le fun h => ?_, ?_⟩
    · have := hg.dead_above x h
      rcases hx with hx | ⟨l, hx⟩ | ⟨b, hx⟩ <;> rw [hx] at this <;> cases this
    · rcases hx with hx | ⟨l, hx⟩ | ⟨b, hx⟩ <;> simp [P, hx, Kind.hasPort]
  have hyx : g.get (P y) = P x := by rw [← hxy, hg.symm _ hxa]
  have hne : x ≠ y := by
    rintro rfl; exact hg.no_self_loop _ hxa hxy
  unfold isActivePair
  simp only [hxy, hyx, beq_self_eq_true, bne_iff_ne, ne_eq, hne, not_false_eq_true,
    Bool.true_and, Bool.and_true, decide_true]
  rcases hx with hx | ⟨l, hx⟩ | ⟨b, hx⟩ <;> rcases hy with hy | hy | ⟨c, hy⟩ <;>
    (try cases l) <;> (try cases b) <;> (try cases c) <;> simp [stepPair, hx, hy, hne]

/-- An endpoint at which a readback starts is either principal (and then of a `λ`, level-1 fan or
selector, if the readback is a `λ`) or auxiliary. -/
theorem RB.prin_kind (hnw : ∀ i, g.kind i ≠ .wire) {e acc cs bs u}
    (h : RB g orig dp wlab e acc cs bs u) (hp : e.port = .prin) (hl : ∃ b, u.erase = .lam b) :
    g.kind e.node = .lam ∨ g.kind e.node = .fan true ∨ (∃ b, g.kind e.node = .sel b) := by
  cases h with
  | lam_prin hk => exact Or.inl hk
  | lam_var hk hq => rw [hq] at hp; cases hp
  | app => obtain ⟨b, hb⟩ := hl; simp [EAL1.LTerm.erase] at hb
  | fan_aux hk he => rw [he] at hp; exact absurd hp (branch_port_ne_prin _ _)
  | fan_prin hk => exact Or.inr (Or.inl hk)
  | sel_aux hk hq => rw [hq] at hp; cases hp
  | sel_prin hk => exact Or.inr (Or.inr ⟨_, hk⟩)
  | wire_prin hk => exact absurd hk (hnw _)
  | wire_aux hk => exact absurd hk (hnw _)

/-- **From an auxiliary port, a readback reaching a `λ` passes an active pair**, which the walk
reports. -/
theorem RB.walk_lam (hg : g.WellFormed) (hnw : ∀ i, g.kind i ≠ .wire) {e acc cs bs u}
    (h : RB g orig dp wlab e acc cs bs u) (hp : e.port ≠ .prin) (hl : ∃ b, u.erase = .lam b) :
    ∃ N, ∀ fuel, N ≤ fuel → ∀ st, WRel st cs → (g.findRedexAux fuel e st).isSome := by
  induction h with
  | lam_prin _ hq => exact absurd hq hp
  | lam_var => obtain ⟨b, hb⟩ := hl; simp [EAL1.LTerm.erase] at hb
  | app => obtain ⟨b, hb⟩ := hl; simp [EAL1.LTerm.erase] at hb
  | fan_prin _ hq => exact absurd hq hp
  | sel_prin _ hq => exact absurd hq hp
  | wire_prin hk => exact absurd hk (hnw _)
  | wire_aux hk => exact absurd hk (hnw _)
  | @fan_aux e acc cs bs u lvl b hk he _ _ hr ih =>
    by_cases hpr : (g.get (P e.node)).port = .prin
    · have hk' := hr.prin_kind hnw hpr hl
      have hact := active_of_facing hg (Or.inr (Or.inl ⟨lvl, hk⟩)) hk'
        (ep_eq_P hpr)
      refine ⟨1, fun fuel hf st _ => ?_⟩
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      unfold findRedexAux; rw [hk]
      cases b
      · rw [show e.port = .aux1 by rw [he]; rfl]; simp [hpr, hact]
      · rw [show e.port = .aux2 by rw [he]; rfl]; simp [hpr, hact]
    · obtain ⟨N, hN⟩ := ih hpr hl
      refine ⟨N + 1, fun fuel hf st hst => ?_⟩
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      have := hN f (by omega) _ ((hst.fz (dp e.node)).push lvl 0 (orig e.node) b _ _)
      unfold findRedexAux; rw [hk]
      cases b
      · rw [show e.port = .aux1 by rw [he]; rfl]; simp [hpr, this]
      · rw [show e.port = .aux2 by rw [he]; rfl]; simp [hpr, this]
  | @sel_aux e acc cs bs u b hk hq _ hr ih =>
    by_cases hpr : (g.get (P e.node)).port = .prin
    · have hk' := hr.prin_kind hnw hpr hl
      have hact := active_of_facing hg (Or.inr (Or.inr ⟨b, hk⟩)) hk'
        (ep_eq_P hpr)
      refine ⟨1, fun fuel hf st _ => ?_⟩
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      unfold findRedexAux; rw [hk, hq]; simp [hpr, hact]
    · obtain ⟨N, hN⟩ := ih hpr hl
      refine ⟨N + 1, fun fuel hf st hst => ?_⟩
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      have := hN f (by omega) _ (by
        simpa using (hst.fz (dp e.node)).push true 0 (orig e.node) b true 0)
      unfold findRedexAux; rw [hk, hq]; simp [hpr, this]

/-- **If the readback contains a β-redex, the walk returns an active pair**, given enough fuel. -/
theorem RB.walk_some (hg : g.WellFormed) (hnw : ∀ i, g.kind i ≠ .wire) {e acc cs bs u}
    (h : RB g orig dp wlab e acc cs bs u) (hr : u.erase.HasRedex) :
    ∃ N, ∀ fuel, N ≤ fuel → ∀ st, WRel st cs → (g.findRedexAux fuel e st).isSome := by
  induction h with
  | wire_prin hk => exact absurd hk (hnw _)
  | wire_aux hk => exact absurd hk (hnw _)
  | lam_var => simp [EAL1.LTerm.erase] at hr; cases hr
  | @lam_prin e acc cs bs b hk hp _ ih =>
    simp only [EAL1.LTerm.erase] at hr
    cases hr with
    | lam hb =>
      obtain ⟨N, hN⟩ := ih hb
      refine ⟨N + 1, fun fuel hf st hst => ?_⟩
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      unfold findRedexAux; rw [hk, hp]
      exact hN f (by omega) st (hst.fz _)
  | @app e acc cs bs f a hk hp hf ha ihf iha =>
    simp only [EAL1.LTerm.erase] at hr
    -- the walk at `e`, once the function part is known to report a pair
    have hfn : ∀ fuel st, (g.findRedexAux fuel (g.get (P e.node)) st).isSome →
        (g.findRedexAux (fuel + 1) e st).isSome := by
      intro fuel st h1
      unfold findRedexAux; rw [hk, hp]; dsimp only
      split
      · rfl
      · obtain ⟨r, hr'⟩ := Option.isSome_iff_exists.mp h1
        simp [hr']
    generalize hfe : f.erase = fe at hr
    generalize hae : a.erase = ae at hr
    cases hr with
    | beta b' a' =>
      by_cases hpr : (g.get (P e.node)).port = .prin
      · have hact := active_of_facing hg (Or.inl hk) (hf.prin_kind hnw hpr ⟨_, hfe⟩)
          (ep_eq_P hpr)
        refine ⟨1, fun fuel hfu st _ => ?_⟩
        obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
        unfold findRedexAux; rw [hk, hp]; simp [hpr, hact]
      · obtain ⟨N, hN⟩ := hf.walk_lam hg hnw hpr ⟨_, hfe⟩
        refine ⟨N + 1, fun fuel hfu st hst => ?_⟩
        obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
        exact hfn f st (hN f (by omega) st (hst.fz _))
    | appL _ h1 =>
      obtain ⟨N, hN⟩ := ihf (hfe ▸ h1)
      refine ⟨N + 1, fun fuel hfu st hst => ?_⟩
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      exact hfn f st (hN f (by omega) st (hst.fz _))
    | appR _ h1 =>
      obtain ⟨N, hN⟩ := iha (hae ▸ h1)
      refine ⟨N + 1, fun fuel hfu st hst => ?_⟩
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      have h2 := hN f (by omega) st (hst.fz _)
      unfold findRedexAux; rw [hk, hp]; dsimp only
      split
      · rfl
      · split
        · rfl
        · exact h2
  | @fan_aux e acc cs bs u lvl b hk he _ _ _ ih =>
    obtain ⟨N, hN⟩ := ih hr
    refine ⟨N + 1, fun fuel hf st hst => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have := hN f (by omega) _ ((hst.fz (dp e.node)).push lvl 0 (orig e.node) b _ _)
    unfold findRedexAux; rw [hk]
    cases b
    · rw [show e.port = .aux1 by rw [he]; rfl]; dsimp only; split
      · rfl
      · exact this
    · rw [show e.port = .aux2 by rw [he]; rfl]; dsimp only; split
      · rfl
      · exact this
  | @fan_prin e acc cs bs u b hk hp _ _ ih =>
    obtain ⟨N, hN⟩ := ih hr
    refine ⟨N + 1, fun fuel hf st hst => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨st', hpop, hst'⟩ := WRel.pop hst
    unfold findRedexAux; rw [hk, hp]; simp only [hpop]
    exact hN f (by omega) st' hst'
  | @sel_aux e acc cs bs u b hk hq _ _ ih =>
    obtain ⟨N, hN⟩ := ih hr
    refine ⟨N + 1, fun fuel hf st hst => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have := hN f (by omega) _ (by
      simpa using (hst.fz (dp e.node)).push true 0 (orig e.node) b true 0)
    unfold findRedexAux; rw [hk, hq]; dsimp only; split
    · rfl
    · exact this
  | @sel_prin e acc cs bs u b hk hp _ _ ih =>
    obtain ⟨N, hN⟩ := ih hr
    refine ⟨N + 1, fun fuel hf st hst => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨st', hpop, hst'⟩ := WRel.pop hst
    unfold findRedexAux; rw [hk, hp]; simp only [hpop, if_true]
    exact hN f (by omega) st' hst'

/-- **When the walk finds nothing with enough fuel, the readback is β-normal.** -/
theorem RB.normal_of_walk_none (hg : g.WellFormed) (hnw : ∀ i, g.kind i ≠ .wire) {acc u}
    (h : RB g orig dp wlab (g.get (P 0)) acc {} [] u) :
    ∃ N, ∀ fuel, N ≤ fuel → g.findRedex fuel = none → IsNormal u.erase := by
  by_cases hr : u.erase.HasRedex
  · obtain ⟨N, hN⟩ := h.walk_some hg hnw hr
    refine ⟨N, fun fuel hf hn => ?_⟩
    have := hN fuel hf {} (by simp [WRel, LStks.all])
    unfold findRedex at hn; rw [hn] at this; cases this
  · exact ⟨0, fun _ _ _ => Term.isNormal_of_not_hasRedex hr⟩

end Net
end SL2
end LambdaEval
