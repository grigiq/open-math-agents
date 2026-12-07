import OMAStatements.S_mo_240321
import Mathlib

open MeasureTheory Filter Topology
open OMA.S_mo_240321

namespace C240321
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- ultrafilter limit of a bounded sequence of complex numbers -/
noncomputable def ulimC (s : ℕ → ℂ) : ℂ := limUnder (hyperfilter ℕ : Filter ℕ) s

lemma ulimC_tendsto (s : ℕ → ℂ) (C : ℝ) (hs : ∀ k, ‖s k‖ ≤ C) :
    Tendsto s (hyperfilter ℕ : Filter ℕ) (𝓝 (ulimC s)) := by
  have hK : IsCompact (Metric.closedBall (0:ℂ) C) := isCompact_closedBall _ _
  obtain ⟨x, -, hx⟩ := hK.ultrafilter_le_nhds (Ultrafilter.map s (hyperfilter ℕ))
    (by
      rw [Ultrafilter.coe_map]
      exact Filter.le_principal_iff.2 (Filter.mem_map.2 (Filter.univ_mem' fun k => by simpa using hs k)))
  have : Tendsto s (hyperfilter ℕ : Filter ℕ) (𝓝 x) := hx
  exact tendsto_nhds_limUnder ⟨x, this⟩

/-- the ultrafilter limit functional -/
noncomputable def ulim (f : ℕ → StrongDual ℂ E) (hf : ∀ k, ‖f k‖ ≤ 1) : StrongDual ℂ E :=
  LinearMap.mkContinuous
    { toFun := fun x => ulimC (fun k => f k x)
      map_add' := by
        intro x y
        have h1 := ulimC_tendsto (fun k => f k x) ‖x‖ (fun k => by
          simpa using (f k).le_of_opNorm_le (hf k) x)
        have h2 := ulimC_tendsto (fun k => f k y) ‖y‖ (fun k => by
          simpa using (f k).le_of_opNorm_le (hf k) y)
        have h3 := ulimC_tendsto (fun k => f k (x + y)) ‖x + y‖ (fun k => by
          simpa using (f k).le_of_opNorm_le (hf k) (x + y))
        refine tendsto_nhds_unique h3 ?_
        simpa using h1.add h2
      map_smul' := by
        intro c x
        have h1 := ulimC_tendsto (fun k => f k x) ‖x‖ (fun k => by
          simpa using (f k).le_of_opNorm_le (hf k) x)
        have h3 := ulimC_tendsto (fun k => f k (c • x)) ‖c • x‖ (fun k => by
          simpa using (f k).le_of_opNorm_le (hf k) (c • x))
        refine tendsto_nhds_unique h3 ?_
        simpa using h1.const_mul c }
    1 (by
      intro x
      have h1 := ulimC_tendsto (fun k => f k x) ‖x‖ (fun k => by
          simpa using (f k).le_of_opNorm_le (hf k) x)
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      exact le_of_tendsto' (h1.norm) (fun k => by simpa using (f k).le_of_opNorm_le (hf k) x))

lemma ulim_apply (f : ℕ → StrongDual ℂ E) (hf : ∀ k, ‖f k‖ ≤ 1) (x : E) :
    Tendsto (fun k => f k x) (hyperfilter ℕ : Filter ℕ) (𝓝 (ulim f hf x)) :=
  ulimC_tendsto (fun k => f k x) ‖x‖ (fun k => by simpa using (f k).le_of_opNorm_le (hf k) x)

end

theorem not_withoutOrder {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (mul : A →L[ℂ] A →L[ℂ] A) (ν : A → ℝ) (hν0 : ∀ a, 0 ≤ ν a)
    (h1 : ∀ a b, ‖mul a b‖ ≤ ν a * ‖b‖) (h2 : ∀ a b, ‖mul a b‖ ≤ ‖a‖ * ν b)
    (e : ℕ → A) (ℓ : ℕ → StrongDual ℂ A) (he : ∀ k, ‖e k‖ ≤ 1) (hℓ : ∀ k, ‖ℓ k‖ ≤ 1)
    (hν : Tendsto (fun k => ν (e k)) atTop (𝓝 0))
    (hℓe : ∀ j k, k ≤ j → ℓ j (e k) = 1) :
    ¬ IsWithoutOrder (fun m n => firstArensProduct mul m n) := by
  -- evaluation functionals at e k
  let ev : ℕ → StrongDual ℂ (StrongDual ℂ A) := fun k => ContinuousLinearMap.apply ℂ ℂ (e k)
  have hev : ∀ k, ‖ev k‖ ≤ 1 := fun k =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun φ => by
      simp only [ev, ContinuousLinearMap.apply_apply, one_mul]
      calc ‖φ (e k)‖ ≤ ‖φ‖ * ‖e k‖ := φ.le_opNorm _
        _ ≤ ‖φ‖ * 1 := by gcongr; exact he k
        _ = ‖φ‖ := mul_one _)
  let m := ulim ev hev
  let χ := ulim ℓ hℓ
  -- m kills L1-bounded functionals
  have hkill : ∀ ψ : StrongDual ℂ A, (∃ C, ∀ a, ‖ψ a‖ ≤ C * ν a) → m ψ = 0 := by
    rintro ψ ⟨C, hC⟩
    have ht := ulim_apply ev hev ψ
    have h0 : Tendsto (fun k => ev k ψ) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have : Tendsto (fun k => C * ν (e k)) atTop (𝓝 0) := by simpa using hν.const_mul C
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) this
      simpa [ev] using hC (e k)
    have h0' := h0.mono_left (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
    exact (tendsto_nhds_unique ht h0')
  have hχe : ∀ k, χ (e k) = 1 := by
    intro k
    have ht := ulim_apply ℓ hℓ (e k)
    have h1 : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), ℓ j (e k) = 1 := by
      have : ∀ᶠ j in (atTop : Filter ℕ), ℓ j (e k) = 1 :=
        eventually_atTop.2 ⟨k, fun j hj => hℓe j k hj⟩
      exact (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le) this
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (h1.mono fun j hj => hj.symm))
  have hmχ : m χ = 1 := by
    have ht := ulim_apply ev hev χ
    simp only [ev, ContinuousLinearMap.apply_apply, hχe] at ht
    exact (tendsto_nhds_unique ht tendsto_const_nhds)
  have hm0 : m ≠ 0 := by
    intro h; rw [h] at hmχ; simp at hmχ
  -- norms of mul a
  intro hW
  rcases hW with hW | hW
  · apply hm0
    apply hW m
    intro y
    ext φ
    show m (((ContinuousLinearMap.compL ℂ A (StrongDual ℂ A) ℂ y).comp
      (((ContinuousLinearMap.compL ℂ A A ℂ).flip.comp mul).flip)) φ) = 0
    apply hkill
    refine ⟨‖y‖ * ‖φ‖, fun a => ?_⟩
    show ‖y (φ.comp (mul a))‖ ≤ _
    calc ‖y (φ.comp (mul a))‖ ≤ ‖y‖ * ‖φ.comp (mul a)‖ := y.le_opNorm _
      _ ≤ ‖y‖ * (‖φ‖ * ‖mul a‖) := by gcongr; exact φ.opNorm_comp_le _
      _ ≤ ‖y‖ * (‖φ‖ * ν a) := by
        gcongr
        exact ContinuousLinearMap.opNorm_le_bound _ (hν0 a) (h1 a)
      _ = ‖y‖ * ‖φ‖ * ν a := by ring
  · apply hm0
    apply hW m
    intro y
    ext φ
    show y (((ContinuousLinearMap.compL ℂ A (StrongDual ℂ A) ℂ m).comp
      (((ContinuousLinearMap.compL ℂ A A ℂ).flip.comp mul).flip)) φ) = 0
    have : ((ContinuousLinearMap.compL ℂ A (StrongDual ℂ A) ℂ m).comp
      (((ContinuousLinearMap.compL ℂ A A ℂ).flip.comp mul).flip)) φ = 0 := by
      ext a
      show m (φ.comp (mul a)) = 0
      apply hkill
      refine ⟨‖φ‖ * ‖a‖, fun b => ?_⟩
      show ‖φ (mul a b)‖ ≤ _
      calc ‖φ (mul a b)‖ ≤ ‖φ‖ * ‖mul a b‖ := φ.le_opNorm _
        _ ≤ ‖φ‖ * (‖a‖ * ν b) := by gcongr; exact h2 a b
        _ = _ := by ring
    rw [this, map_zero]



abbrev G := AddCircle (1:ℝ)

noncomputable abbrev μ : Measure G := haarProb G

lemma haarProb_eq : μ = volume := by
  have h := Measure.addHaarMeasure_unique (volume : Measure G) ⊤
  show Measure.addHaarMeasure ⊤ = volume
  rw [h]
  simp [AddCircle.measure_univ]

instance : IsProbabilityMeasure μ := by
  rw [haarProb_eq]; constructor; simp [AddCircle.measure_univ]

noncomputable abbrev A := Lp ℂ ⊤ μ

lemma mp (x : G) : MeasurePreserving (fun y : G => x - y) μ μ :=
  Measure.measurePreserving_sub_left μ x

lemma ae_norm_le (a : A) : ∀ᵐ y ∂μ, ‖a y‖ ≤ ‖a‖ := by
  filter_upwards [ae_le_eLpNormEssSup (μ := μ) (f := (a : G → ℂ))] with y hy
  have hfin : eLpNorm (a : G → ℂ) ⊤ μ ≠ ⊤ := Lp.eLpNorm_ne_top a
  calc ‖a y‖ = (‖a y‖ₑ).toReal := (toReal_enorm _).symm
    _ ≤ (eLpNormEssSup (a : G → ℂ) μ).toReal :=
        ENNReal.toReal_mono (by rwa [← eLpNorm_exponent_top]) hy
    _ = ‖a‖ := by rw [Lp.norm_def, eLpNorm_exponent_top]

lemma ae_norm_le_sub (a : A) (x : G) : ∀ᵐ y ∂μ, ‖a (x - y)‖ ≤ ‖a‖ :=
  (mp x).quasiMeasurePreserving.ae (p := fun z => ‖a z‖ ≤ ‖a‖) (ae_norm_le a)

lemma integrable_of_A (a : A) : Integrable (a : G → ℂ) μ := (Lp.memLp a).integrable le_top

noncomputable def convFun (f g : G → ℂ) (x : G) : ℂ := ∫ y, f y * g (x - y) ∂μ

lemma convFun_eq (f g : G → ℂ) :
    convFun f g = convolution f g (ContinuousLinearMap.mul ℂ ℂ) μ := by
  ext x; simp [convFun, convolution_def]

lemma L1_le (a : A) : ∫ y, ‖a y‖ ∂μ ≤ ‖a‖ := by
  calc ∫ y, ‖a y‖ ∂μ ≤ ∫ _y, ‖a‖ ∂μ :=
        integral_mono_ae (integrable_of_A a).norm (integrable_const _) (ae_norm_le a)
    _ = ‖a‖ := by simp

lemma bound1 (a b : A) (x : G) : ‖convFun a b x‖ ≤ (∫ y, ‖a y‖ ∂μ) * ‖b‖ := by
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le ((integrable_of_A a).norm.mul_const _) ?_
  filter_upwards [ae_norm_le_sub b x] with y hy
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)

lemma bound2 (a b : A) (x : G) : ‖convFun a b x‖ ≤ ‖a‖ * ∫ y, ‖b y‖ ∂μ := by
  have : ∫ y, ‖b (x - y)‖ ∂μ = ∫ y, ‖b y‖ ∂μ :=
    integral_sub_left_eq_self (fun y => ‖b y‖) μ x
  rw [← this, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (((integrable_of_A b).norm.comp_sub_left x).const_mul _) ?_
  filter_upwards [ae_norm_le a] with y hy
  rw [norm_mul]; exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)

lemma memLp_conv (a b : A) : MemLp (convFun a b) ⊤ μ := by
  refine memLp_top_of_bound ?_ ((∫ y, ‖a y‖ ∂μ) * ‖b‖) (Eventually.of_forall (bound1 a b))
  rw [convFun_eq]
  exact (Integrable.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) (integrable_of_A a)
    (integrable_of_A b)).aestronglyMeasurable

lemma convFun_congr_left {f f' g : G → ℂ} (h : f =ᵐ[μ] f') : convFun f g = convFun f' g := by
  ext x; apply integral_congr_ae; filter_upwards [h] with y hy; simp [hy]

lemma convFun_congr_right {f g g' : G → ℂ} (h : g =ᵐ[μ] g') : convFun f g = convFun f g' := by
  ext x; apply integral_congr_ae
  filter_upwards [(mp x).quasiMeasurePreserving.ae h] with y hy; simp [hy]

lemma integrable_prod (a b : A) (x : G) : Integrable (fun y => a y * b (x - y)) μ := by
  refine Integrable.of_bound ?_ (‖a‖ * ‖b‖) ?_
  · exact (Lp.aestronglyMeasurable a).mul
      ((Lp.aestronglyMeasurable b).comp_measurePreserving (mp x))
  · filter_upwards [ae_norm_le a, ae_norm_le_sub b x] with y h1 h2
    rw [norm_mul]; exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)

lemma convFun_add_left (a a' b : A) : convFun (⇑(a + a')) b = convFun a b + convFun a' b := by
  rw [convFun_congr_left (Lp.coeFn_add a a')]
  ext x; simp only [convFun, Pi.add_apply, add_mul]
  exact integral_add (integrable_prod a b x) (integrable_prod a' b x)

lemma convFun_smul_left (c : ℂ) (a b : A) : convFun (⇑(c • a)) b = c • convFun a b := by
  rw [convFun_congr_left (Lp.coeFn_smul c a)]
  ext x; simp only [convFun, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

lemma convFun_add_right (a b b' : A) : convFun a ⇑(b + b') = convFun a b + convFun a b' := by
  rw [convFun_congr_right (Lp.coeFn_add b b')]
  ext x; simp only [convFun, Pi.add_apply, mul_add]
  exact integral_add (integrable_prod a b x) (integrable_prod a b' x)

lemma convFun_smul_right (c : ℂ) (a b : A) : convFun a ⇑(c • b) = c • convFun a b := by
  rw [convFun_congr_right (Lp.coeFn_smul c b)]
  ext x; simp only [convFun, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
  exact integral_const_mul c _

noncomputable def convL : A →ₗ[ℂ] A →ₗ[ℂ] A :=
  LinearMap.mk₂ ℂ (fun a b => (memLp_conv a b).toLp _)
    (fun a a' b => by
      rw [← MemLp.toLp_add]
      exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => congrFun (convFun_add_left a a' b) x))
    (fun c a b => by
      rw [← MemLp.toLp_const_smul]
      exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => congrFun (convFun_smul_left c a b) x))
    (fun a b b' => by
      rw [← MemLp.toLp_add]
      exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => congrFun (convFun_add_right a b b') x))
    (fun c a b => by
      rw [← MemLp.toLp_const_smul]
      exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => congrFun (convFun_smul_right c a b) x))

lemma norm_toLp_le (a b : A) (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ x, ‖convFun a b x‖ ≤ C) :
    ‖(memLp_conv a b).toLp _‖ ≤ C := by
  have := Lp.norm_le_of_ae_bound (f := (memLp_conv a b).toLp _) hC0 (by
    filter_upwards [MemLp.coeFn_toLp (memLp_conv a b)] with x hx
    rw [hx]; exact hC x)
  simpa using this

noncomputable def conv : A →L[ℂ] A →L[ℂ] A :=
  LinearMap.mkContinuous₂ convL 1 (fun a b => by
    have h := norm_toLp_le a b (‖a‖ * ‖b‖) (by positivity) (fun x =>
      (bound1 a b x).trans (mul_le_mul_of_nonneg_right (L1_le a) (norm_nonneg _)))
    show ‖(memLp_conv a b).toLp _‖ ≤ 1 * ‖a‖ * ‖b‖
    rw [one_mul]; exact h)

lemma conv_ae (a b : A) : (conv a b : G → ℂ) =ᵐ[μ] fun x => ∫ y, a y * b (x - y) ∂μ :=
  MemLp.coeFn_toLp (memLp_conv a b)

noncomputable def ν (a : A) : ℝ := ∫ y, ‖a y‖ ∂μ

lemma ν_nonneg (a : A) : 0 ≤ ν a := integral_nonneg fun _ => norm_nonneg _

lemma h1 (a b : A) : ‖conv a b‖ ≤ ν a * ‖b‖ :=
  norm_toLp_le a b _ (mul_nonneg (ν_nonneg a) (norm_nonneg _)) (bound1 a b)

lemma h2 (a b : A) : ‖conv a b‖ ≤ ‖a‖ * ν b :=
  norm_toLp_le a b _ (mul_nonneg (norm_nonneg _) (ν_nonneg b)) (bound2 a b)


noncomputable def r (k : ℕ) : ℝ := 1 / (4 * ((k:ℝ) + 1))

def U (k : ℕ) : Set G := Metric.closedBall (0:G) (r k)

lemma measure_U (k : ℕ) : μ (U k) = ENNReal.ofReal (1 / (2 * ((k:ℝ) + 1))) := by
  rw [haarProb_eq, U, AddCircle.volume_closedBall]
  congr 1
  have hk : (0:ℝ) < (k:ℝ) + 1 := by positivity
  rw [min_eq_right]
  · unfold r; field_simp; ring
  · unfold r; rw [mul_one_div, div_le_one (by positivity)]; linarith

lemma real_U (k : ℕ) : μ.real (U k) = 1 / (2 * ((k:ℝ) + 1)) := by
  rw [measureReal_def, measure_U, ENNReal.toReal_ofReal (by positivity)]

lemma real_U_pos (k : ℕ) : 0 < μ.real (U k) := by rw [real_U]; positivity

lemma U_meas (k : ℕ) : MeasurableSet (U k) := Metric.isClosed_closedBall.measurableSet

lemma U_anti {j k : ℕ} (h : k ≤ j) : U j ⊆ U k := by
  apply Metric.closedBall_subset_closedBall
  unfold r
  apply one_div_le_one_div_of_le (by positivity)
  have : (k:ℝ) ≤ j := by exact_mod_cast h
  linarith

noncomputable def e (k : ℕ) : A := indicatorConstLp ⊤ (U_meas k) (measure_ne_top μ _) (1:ℂ)

lemma e_norm (k : ℕ) : ‖e k‖ ≤ 1 := by
  have := norm_indicatorConstLp_le (p := ⊤) (μ := μ) (hs := U_meas k)
    (hμs := measure_ne_top μ _) (c := (1:ℂ))
  unfold e; simpa using this

lemma ν_e (k : ℕ) : ν (e k) = μ.real (U k) := by
  unfold ν e
  rw [integral_congr_ae (g := (U k).indicator (fun _ => (1:ℝ))) ?_]
  · rw [integral_indicator_const _ (U_meas k)]; simp
  · filter_upwards [indicatorConstLp_coeFn (p := ⊤) (μ := μ) (hs := U_meas k)
      (hμs := measure_ne_top μ _) (c := (1:ℂ))] with y hy
    rw [hy]
    by_cases h : y ∈ U k <;> simp [h]

lemma ν_e_tendsto : Tendsto (fun k => ν (e k)) atTop (𝓝 0) := by
  simp only [ν_e, real_U]
  have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h2 := this.const_mul (1/2)
  simp only [mul_zero] at h2
  refine h2.congr (fun k => ?_)
  field_simp

noncomputable def ℓlin (k : ℕ) : A →ₗ[ℂ] ℂ where
  toFun a := ((μ.real (U k))⁻¹ : ℂ) * ∫ y in U k, a y ∂μ
  map_add' a b := by
    rw [← mul_add, ← integral_add (integrable_of_A a).integrableOn (integrable_of_A b).integrableOn]
    congr 1
    exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add a b))
  map_smul' c a := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c a))]
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
    ring

noncomputable def ℓ (k : ℕ) : StrongDual ℂ A :=
  LinearMap.mkContinuous (ℓlin k) 1 (fun a => by
    show ‖((μ.real (U k))⁻¹ : ℂ) * ∫ y in U k, a y ∂μ‖ ≤ 1 * ‖a‖
    rw [norm_mul, one_mul]
    have hb := norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top μ (U k))
      (ae_restrict_of_ae (ae_norm_le a))
    have hp := real_U_pos k
    have : ‖((μ.real (U k))⁻¹ : ℂ)‖ = (μ.real (U k))⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
    rw [this]
    calc (μ.real (U k))⁻¹ * ‖∫ y in U k, a y ∂μ‖ ≤ (μ.real (U k))⁻¹ * (‖a‖ * μ.real (U k)) := by
          gcongr
      _ = ‖a‖ := by field_simp)

lemma ℓ_norm (k : ℕ) : ‖ℓ k‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

lemma ℓ_e (j k : ℕ) (h : k ≤ j) : ℓ j (e k) = 1 := by
  show ((μ.real (U j))⁻¹ : ℂ) * ∫ y in U j, e k y ∂μ = 1
  have : ∫ y in U j, e k y ∂μ = ∫ _y in U j, (1:ℂ) ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (indicatorConstLp_coeFn (p := ⊤) (μ := μ) (hs := U_meas k)
      (hμs := measure_ne_top μ _) (c := (1:ℂ))), ae_restrict_mem (U_meas j)] with y hy hyj
    rw [show (e k : G → ℂ) y = _ from hy, Set.indicator_of_mem (U_anti h hyj)]
  rw [this, setIntegral_const]
  have hp := real_U_pos j
  simp only [Complex.real_smul, mul_one]
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hp.ne', Complex.ofReal_one]


end C240321

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_240321.main) := by
  intro h
  have hc : IsLinftyConvolution (G := C240321.G) C240321.conv := fun f g => C240321.conv_ae f g
  exact C240321.not_withoutOrder C240321.conv C240321.ν C240321.ν_nonneg C240321.h1 C240321.h2
    C240321.e C240321.ℓ C240321.e_norm C240321.ℓ_norm C240321.ν_e_tendsto C240321.ℓ_e
    (h C240321.G C240321.conv hc)
