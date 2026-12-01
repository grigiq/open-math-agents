import OMAReductions.R_oeis_a159843_R1

-- Step oeis-a159843.R1.H1: hypothesis H1 of reduction oeis-a159843.R1
-- Credit: @grigiq

theorem OMA.solution : OMA.R_oeis_a159843_R1.H1 := by
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N₀, hN₀⟩ := h k
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have h1 := hN₀ N (le_of_max_le_left hN)
  have hN1 : 1 ≤ N := le_of_max_le_right hN
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN1
  set c := OMA.S_oeis_a159843.countSumTwoRatCubes N
  have h2 : ((k:ℝ) + 1) * |2 * (c:ℝ) - 1 * N| < 2 * N := by exact_mod_cast h1
  have hk1 : (0:ℝ) < k + 1 := by positivity
  have hk2 : 1 < ε * (k + 1) := by rwa [div_lt_iff₀ hk1] at hk
  rw [Real.dist_eq]
  have e : (c:ℝ) / N - 1 / 2 = (2 * c - 1 * N) / (2 * N) := by field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * N), div_lt_iff₀ (by positivity)]
  by_contra hc
  push Not at hc
  nlinarith [mul_le_mul_of_nonneg_left hc hk1.le, mul_pos (sub_pos.2 hk2) hNpos]
