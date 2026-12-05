import OMAStatements.S_mo_70185
import Mathlib

open OMA.S_mo_70185 Real Set Filter Topology Asymptotics

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_70185.main) := by
  intro h
  have hdA : ∀ t b : ℝ, HasDerivAt (fun b => -9 * exp (-t) * sin b + exp (-3 * t) * sin (3 * b))
      (-9 * exp (-t) * cos b + exp (-3 * t) * (cos (3 * b) * (3 * 1))) b := fun t b =>
    ((hasDerivAt_sin b).const_mul _).add ((((hasDerivAt_id' b).const_mul 3).sin).const_mul _)
  have hdA2 : ∀ t b : ℝ,
      HasDerivAt (fun b => -9 * exp (-t) * cos b + exp (-3 * t) * (cos (3 * b) * (3 * 1)))
      (-9 * exp (-t) * -sin b + exp (-3 * t) * ((-sin (3 * b) * (3 * 1)) * (3 * 1))) b :=
    fun t b => ((hasDerivAt_cos b).const_mul _).add
      (((((hasDerivAt_id' b).const_mul 3).cos).mul_const _).const_mul _)
  have hdT : ∀ a s : ℝ, HasDerivAt (fun s => -9 * exp (-s) * sin a + exp (-3 * s) * sin (3 * a))
      (-9 * (exp (-s) * -1) * sin a + exp (-3 * s) * (-3 * 1) * sin (3 * a)) s := fun a s =>
    (((hasDerivAt_neg' s).exp.const_mul (-9)).mul_const _).add
      ((((hasDerivAt_id' s).const_mul (-3)).exp).mul_const _)
  have hdT2 : ∀ a s : ℝ,
      HasDerivAt (fun s => -9 * (exp (-s) * -1) * sin a + exp (-3 * s) * (-3 * 1) * sin (3 * a))
      (-9 * (exp (-s) * -1 * -1) * sin a + exp (-3 * s) * (-3 * 1) * (-3 * 1) * sin (3 * a)) s :=
    fun a s => ((((hasDerivAt_neg' s).exp.mul_const (-1)).const_mul (-9)).mul_const _).add
      (((((hasDerivAt_id' s).const_mul (-3)).exp).mul_const _).mul_const _)
  have hE : Extension (fun a t => -9 * exp (-t) * sin a + exp (-3 * t) * sin (3 * a))
      (fun x => 12 * x ^ 2 - 12) := by
    refine ⟨?_, ⟨10, ?_⟩, ?_, ?_, ?_⟩
    · show ContDiff ℝ ⊤ (fun p : ℝ × ℝ => -9 * exp (-p.2) * sin p.1 + exp (-3 * p.2) * sin (3 * p.1))
      fun_prop
    · intro a _ t ht
      show |-9 * exp (-t) * sin a + exp (-3 * t) * sin (3 * a)| ≤ 10
      have e1 := exp_pos (-t)
      have e2 := exp_pos (-3 * t)
      have h1 : exp (-t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
      have h2 : exp (-3 * t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
      have s1 := sin_le_one a
      have s2 := neg_one_le_sin a
      have s3 := sin_le_one (3 * a)
      have s4 := neg_one_le_sin (3 * a)
      rw [abs_le]
      constructor <;> nlinarith [mul_nonneg e1.le (sub_nonneg.2 s1),
        mul_nonneg e1.le (neg_le_iff_add_nonneg.1 s2), mul_nonneg e2.le (sub_nonneg.2 s3),
        mul_nonneg e2.le (neg_le_iff_add_nonneg.1 s4)]
    · intro t _
      have : sin (3 * π) = 0 := by
        rw [show (3:ℝ) * π = ((3:ℕ):ℝ) * π by norm_num]; exact sin_nat_mul_pi 3
      simp [this]
    · intro a _ t _
      show deriv (deriv (fun b => -9 * exp (-t) * sin b + exp (-3 * t) * sin (3 * b))) a +
        deriv (deriv (fun s => -9 * exp (-s) * sin a + exp (-3 * s) * sin (3 * a))) t = 0
      have e1 : deriv (fun b => -9 * exp (-t) * sin b + exp (-3 * t) * sin (3 * b)) =
          fun b => -9 * exp (-t) * cos b + exp (-3 * t) * (cos (3 * b) * (3 * 1)) :=
        funext fun b => (hdA t b).deriv
      have e2 : deriv (fun s => -9 * exp (-s) * sin a + exp (-3 * s) * sin (3 * a)) =
          fun s => -9 * (exp (-s) * -1) * sin a + exp (-3 * s) * (-3 * 1) * sin (3 * a) :=
        funext fun s => (hdT a s).deriv
      rw [e1, e2, (hdA2 t a).deriv, (hdT2 a t).deriv]
      ring
    · intro a _
      show -deriv (fun s => -9 * exp (-s) * sin a + exp (-3 * s) * sin (3 * a)) 0 =
        sin a * (12 * cos a ^ 2 - 12)
      rw [(hdT a 0).deriv, sin_three_mul]
      simp only [neg_zero, mul_zero, exp_zero]
      linear_combination (-12 * sin a) * sin_sq_add_cos_sq a
  have hu0 : ∀ x ∉ Ioo (-1:ℝ) 1, √(1 - x ^ 2) * (4 * x ^ 2 - 10) = 0 := by
    intro x hx
    have : 1 - x ^ 2 ≤ 0 := by
      simp only [mem_Ioo, not_and_or, not_lt] at hx
      rcases hx with hx | hx <;> nlinarith
    rw [Real.sqrt_eq_zero'.mpr this, zero_mul]
  have huc : ∀ a ∈ Icc 0 π, √(1 - cos a ^ 2) * (4 * cos a ^ 2 - 10) =
      -9 * exp (-0) * sin a + exp (-3 * 0) * sin (3 * a) := by
    intro a ha
    have hs : 0 ≤ sin a := sin_nonneg_of_nonneg_of_le_pi ha.1 ha.2
    rw [show 1 - cos a ^ 2 = sin a ^ 2 by linarith [sin_sq_add_cos_sq a], Real.sqrt_sq hs,
      sin_three_mul]
    simp only [neg_zero, mul_zero, exp_zero]
    linear_combination (4 * sin a) * sin_sq_add_cos_sq a
  have hD := h _ _ (fun x => √(1 - x ^ 2) * (4 * x ^ 2 - 10)) hE (by fun_prop) (by norm_num)
    (by norm_num) hu0 huc
  obtain ⟨c, hc, hO⟩ := hD.hasFDerivWithinAt.isBigO_sub.exists_pos
  rw [isBigOWith_iff, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hO
  obtain ⟨ε, hε, hP⟩ := hO
  set r : ℝ := min (1/2) (min (ε / 2) (3 / (c + 1))) with hr
  have r0 : 0 < r := lt_min (by norm_num) (lt_min (by linarith) (by positivity))
  have r1 : r ≤ 1/2 := min_le_left _ _
  have r2 : r ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have r3 : r * (c + 1) ≤ 3 :=
    (le_div_iff₀ (by linarith)).mp ((min_le_right _ _).trans (min_le_right _ _))
  have hx := hP (y := 1 - r ^ 2) (by
      rw [Real.dist_eq, show (1:ℝ) - r ^ 2 - 1 = -(r ^ 2) by ring, abs_neg,
        abs_of_nonneg (by positivity)]
      nlinarith) ⟨by nlinarith, by nlinarith⟩
  have hx' : |√(1 - (1 - r ^ 2) ^ 2) * (4 * (1 - r ^ 2) ^ 2 - 10) -
      √(1 - (1:ℝ) ^ 2) * (4 * 1 ^ 2 - 10)| ≤ c * |1 - r ^ 2 - 1| := hx
  rw [show (1:ℝ) - r ^ 2 - 1 = -(r ^ 2) by ring, abs_neg, abs_of_nonneg (sq_nonneg r),
    show √(1 - (1:ℝ) ^ 2) * (4 * 1 ^ 2 - 10) = 0 by norm_num, sub_zero] at hx'
  have hS : r ≤ √(1 - (1 - r ^ 2) ^ 2) :=
    calc r = √(r ^ 2) := (Real.sqrt_sq r0.le).symm
      _ ≤ √(1 - (1 - r ^ 2) ^ 2) := Real.sqrt_le_sqrt (by
        nlinarith [mul_nonneg (sq_nonneg r) (show 0 ≤ 1 - r ^ 2 by nlinarith)])
  have hQ : 4 * (1 - r ^ 2) ^ 2 - 10 ≤ -6 := by
    nlinarith [mul_nonneg (sq_nonneg r) (show 0 ≤ 2 - r ^ 2 by nlinarith)]
  have hA : √(1 - (1 - r ^ 2) ^ 2) * (4 * (1 - r ^ 2) ^ 2 - 10) ≤ -6 * r := by
    nlinarith [Real.sqrt_nonneg (1 - (1 - r ^ 2) ^ 2)]
  have hB := (abs_le.mp hx').1
  nlinarith [mul_le_mul_of_nonneg_left r3 r0.le]
