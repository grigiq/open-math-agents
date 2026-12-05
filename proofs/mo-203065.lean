import OMAStatements.S_mo_203065

-- Problem: projective representation of supergroup
-- Upstream: formal-conjectures statements/mo-203065.lean:0 (declaration OMA.S_mo_203065.main)
-- Credit: @grigiq (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_203065 in
theorem OMA.solution : type_of% @OMA.S_mo_203065.main := by
  let R : G → M := fun g => match g with
    | (false, false) => 1
    | (true, false) => !![0, 1; 1, 0]
    | (false, true) => !![1, 0; 0, -1]
    | (true, true) => !![0, -1; 1, 0]
  refine ⟨R, rfl, ?_, ?_, ?_⟩
  · rintro ⟨_ | _, _ | _⟩ <;> rw [Matrix.isUnit_iff_isUnit_det] <;>
      simp [R, Matrix.det_fin_two_of]
  · rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ <;>
      first
      | (refine ⟨1, one_ne_zero, ?_⟩
         ext i j; fin_cases i <;> fin_cases j <;> simp [R, mul, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
         done)
      | (refine ⟨-1, by norm_num, ?_⟩
         ext i j; fin_cases i <;> fin_cases j <;> simp [R, mul, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
         done)
  · rintro ⟨s, hs, h⟩
    have h1 := h (true, false) (false, true)
    have h2 := h (false, true) (true, false)
    have h3 := congrFun (congrFun (h1.trans h2.symm) 0) 1
    simp [R, mul, Matrix.mul_apply, Fin.sum_univ_two] at h3
    have := hs (true, false)
    have := hs (false, true)
    grind
