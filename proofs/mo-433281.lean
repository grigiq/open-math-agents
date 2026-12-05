import OMAStatements.S_mo_433281
import Mathlib

open OMA.S_mo_433281

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_433281.main) := by
  intro h
  obtain ⟨e, -⟩ := h ℚ (ℕ →₀ ℚ) 0 (ExteriorAlgebra ℚ (ℕ →₀ ℚ))
  have hinj : Function.Injective
      (ExteriorAlgebra.ι ℚ : (ℕ →₀ ℚ) →ₗ[ℚ] ExteriorAlgebra ℚ (ℕ →₀ ℚ)) :=
    ExteriorAlgebra.ι_leftInverse.injective
  have hC : Cardinal.aleph0 ≤ Module.rank ℚ (ExteriorAlgebra ℚ (ℕ →₀ ℚ)) := by
    have := LinearMap.rank_le_of_injective _ hinj
    simpa [rank_finsupp_self] using this
  exact ne_of_gt (rank_lt_rank_dual hC)
    (e.trans (LinearMap.ringLmapEquivSelf _ ℚ _)).rank_eq
