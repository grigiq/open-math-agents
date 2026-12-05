import OMAStatements.S_mo_379955
import Mathlib

open OMA.S_mo_379955

theorem OMA.solution : type_of% @OMA.S_mo_379955.main := by
  refine ⟨BoundedContinuousFunction ℕ ℝ, inferInstance, inferInstance, inferInstance,
    fun n => BoundedContinuousFunction.evalCLM ℝ n, fun t n => Real.sin (n * t), ?_, ?_, ?_, ?_⟩
  · intro n
    exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  · funext n; simp
  · intro t
    refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun n : ℕ => Real.sin (n * t))
      continuous_of_discreteTopology 1 (fun n => by
        rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _), fun n => ?_⟩
    rfl
  · rintro ⟨v, hv⟩
    have hd : ∀ n : ℕ, deriv (fun t : ℝ => Real.sin (n * t)) 0 = n := by
      intro n
      have h := ((hasDerivAt_id (0:ℝ)).const_mul (n:ℝ)).sin
      simpa using h.deriv
    obtain ⟨n, hn⟩ := exists_nat_gt ‖v‖
    have h1 := hv n
    rw [hd n] at h1
    have h2 : ‖v n‖ ≤ ‖v‖ := BoundedContinuousFunction.norm_coe_le_norm v n
    have h3 : (BoundedContinuousFunction.evalCLM ℝ n) v = v n := rfl
    rw [h3] at h1
    rw [← h1, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)] at h2
    linarith
