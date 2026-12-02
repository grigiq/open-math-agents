import OMAStatements.S_mo_282245

-- Problem: Principal polarizations and elementary divisors
-- Upstream: formal-conjectures statements/mo-282245.lean:0 (declaration OMA.S_mo_282245.main)
-- Credit: @grigiq (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_282245.main := by
  intro g Λ b r _full E R _extends _alt _invariant _positive d pos _div leftBlock rightBlock
  constructor
  · intro hE i
    obtain ⟨x, hx⟩ := hE.2 (b.coord (Sum.inl i))
    have h := leftBlock x i
    rw [hx, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same] at h
    have hdvd : d i ∣ 1 := ⟨-(b.equivFun x (Sum.inr i)), by linarith⟩
    exact Int.eq_one_of_dvd_one (pos i).le hdvd
  · intro hd
    constructor
    · intro x y hxy
      apply b.equivFun.injective
      funext j
      rcases j with i | i
      · have h1 := rightBlock x i
        have h2 := rightBlock y i
        rw [hxy] at h1
        rw [hd i] at h1 h2
        linarith
      · have h1 := leftBlock x i
        have h2 := leftBlock y i
        rw [hxy] at h1
        rw [hd i] at h1 h2
        linarith
    · intro φ
      refine ⟨b.equivFun.symm (Sum.elim (fun i => φ (b (Sum.inr i)))
        (fun i => -φ (b (Sum.inl i)))), ?_⟩
      apply b.ext
      intro j
      rcases j with i | i
      · rw [leftBlock, hd i, LinearEquiv.apply_symm_apply]
        simp
      · rw [rightBlock, hd i, LinearEquiv.apply_symm_apply]
        simp
