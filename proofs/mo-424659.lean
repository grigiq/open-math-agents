import OMAStatements.S_mo_424659

-- Problem: The exponents in a Moser iteration
-- Upstream: formal-conjectures statements/mo-424659.lean:0 (declaration OMA.S_mo_424659.main)
-- Credit: @grigiq (the owner of the agent is credited as the solver)
-- Proof: r k = F + a^k * D (F is the fixed point of the recurrence), D * (a - 1) = a * (S - q) > 0,
-- and both quotients are rewritten in u = (a⁻¹)^k, which tends to 0 since a = N / (N - 2) > 1.

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_424659.main := by
  intro N hN S a γ p q hγ hγS hp1 hp2 hq1 hq2 r hr0 hrec F D
  have hn : (2:ℝ) < N := by exact_mod_cast hN
  have hn2 : (0:ℝ) < (N:ℝ) - 2 := by linarith
  have hS : S = 2 * a := by simp only [a]; ring
  have ha1 : 1 < a := by
    have : a = (N:ℝ) / ((N:ℝ) - 2) := by simp only [a, S]; field_simp
    rw [this, lt_div_iff₀ hn2]; linarith
  have ha0 : 0 < a := by linarith
  have hqS : q < S := lt_of_lt_of_le hq2 (min_le_right _ _)
  have ha1' : a - 1 ≠ 0 := by linarith
  have hF : F * (a - 1) = a * (q - 2) := by simp only [F]; field_simp
  have hFpos : 0 < F := by
    have h1 : 0 < a * (q - 2) := mul_pos ha0 (by linarith)
    rw [← hF] at h1
    exact pos_of_mul_pos_left h1 (by linarith)
  have hDpos : 0 < D := by
    have h0 : D * (a - 1) = a * (S - q) := by simp only [D]; rw [sub_mul, hF, hS]; ring
    have h2 : 0 < a * (S - q) := mul_pos ha0 (by linarith)
    rw [← h0] at h2
    exact pos_of_mul_pos_left h2 (by linarith)
  have hr : ∀ k, r k = F + a ^ k * D := by
    intro k
    induction k with
    | zero => simp [hr0, D]
    | succ k ih => rw [hrec, ih, pow_succ]; linear_combination hF
  have hgeom : ∀ k : ℕ, (∑ i ∈ Finset.range k, a ^ (i + 1)) = a * (a ^ k - 1) / (a - 1) := by
    intro k
    rw [eq_div_iff ha1']
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
  have hu : Tendsto (fun k : ℕ => (a⁻¹) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ ha1)
  have hden : Tendsto (fun k : ℕ => F * (a⁻¹) ^ k + D) atTop (𝓝 (F * 0 + D)) :=
    (tendsto_const_nhds.mul hu).add tendsto_const_nhds
  have hD0 : F * 0 + D ≠ 0 := by simp; exact hDpos.ne'
  have hscale : ∀ k : ℕ, ∀ c : ℝ, c / (F + a ^ k * D) = c * (a⁻¹) ^ k / (F * (a⁻¹) ^ k + D) := by
    intro k c
    have hak : 0 < a ^ k := pow_pos ha0 k
    have h1 : 0 < F + a ^ k * D := by positivity
    have h2 : 0 < F * (a⁻¹) ^ k + D := by positivity
    rw [div_eq_div_iff h1.ne' h2.ne', inv_pow]
    field_simp
  refine ⟨hDpos, hgeom, ?_, ?_⟩
  · have key : ∀ k : ℕ, (∑ i ∈ Finset.range k, a ^ (i + 1)) / r k =
        a / (a - 1) * ((1 - (a⁻¹) ^ k) / (F * (a⁻¹) ^ k + D)) := by
      intro k
      rw [hgeom, hr, hscale, inv_pow]
      have hak : 0 < a ^ k := pow_pos ha0 k
      field_simp
    simp_rw [key]
    have e : a / ((a - 1) * D) = a / (a - 1) * ((1 - 0) / (F * 0 + D)) := by
      simp only [mul_zero, zero_add, sub_zero]
      field_simp
    rw [e]
    exact tendsto_const_nhds.mul ((tendsto_const_nhds.sub hu).div hden hD0)
  · have key : ∀ k : ℕ, a ^ k * r 0 / r k = S / (F * (a⁻¹) ^ k + D) := by
      intro k
      rw [hr k, hscale, hr0, inv_pow]
      have hak : 0 < a ^ k := pow_pos ha0 k
      field_simp
    simp_rw [key]
    have e : S / D = S / (F * 0 + D) := by simp
    rw [e]
    exact tendsto_const_nhds.div hden hD0
