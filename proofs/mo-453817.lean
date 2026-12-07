import OMAStatements.S_mo_453817

open scoped InnerProductSpace
open Filter Topology

namespace D453817
open OMA.S_mo_453817

universe u

abbrev L2 : Type u := lp (fun _ : ULift.{u} ℕ => ℂ) 2

noncomputable def bas : HilbertBasis (ULift.{u} ℕ) ℂ L2.{u} := default

instance sepL2 : TopologicalSpace.SeparableSpace L2.{u} := by
  have h1 : TopologicalSpace.IsSeparable (Set.range bas.{u}) := (Set.countable_range _).isSeparable
  have h3 := (h1.span (R := ℂ)).closure
  have hc : closure ((Submodule.span ℂ (Set.range bas.{u})) : Set L2.{u}) = Set.univ := by
    rw [← Submodule.topologicalClosure_coe, bas.dense_span]
    rfl
  rw [hc] at h3
  exact TopologicalSpace.isSeparable_univ_iff.mp h3

noncomputable def f (n : ℕ) : L2.{u} := bas (ULift.up n)

lemma f_on : Orthonormal ℂ f.{u} := bas.orthonormal.comp _ (fun _ _ h => ULift.up_injective h)

lemma f_inner (i j : ℕ) : ⟪f.{u} i, f j⟫_ℂ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp f_on i j

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

noncomputable def refl (d : E) : E →L[ℂ] E :=
  1 - (innerSL ℂ d).smulRight d

lemma refl_apply (d v : E) : refl d v = v - ⟪d, v⟫_ℂ • d := by
  simp [refl]

lemma refl_refl (d : E) (hd : ⟪d, d⟫_ℂ = 2) (v : E) : refl d (refl d v) = v := by
  rw [refl_apply d (refl d v), refl_apply, inner_sub_right, inner_smul_right, hd]
  module

lemma star_refl (d : E) : star (refl d) = refl d := by
  apply ContinuousLinearMap.ext; intro v
  apply ext_inner_left ℂ; intro w
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    refl_apply, refl_apply, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_conj_symm]
  ring

lemma refl_mem (d : E) (hd : ⟪d, d⟫_ℂ = 2) : refl d ∈ unitary (E →L[ℂ] E) := by
  have hsq : refl d * refl d = 1 := by
    ext v
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply]
    exact refl_refl d hd v
  rw [Unitary.mem_iff, star_refl]
  exact ⟨hsq, hsq⟩

noncomputable def dd (k : ℕ) : L2.{u} := f (2 * k) - f (2 * k + 1)

lemma dd_inner (k : ℕ) : ⟪dd.{u} k, dd k⟫_ℂ = 2 := by
  simp only [dd, inner_sub_left, inner_sub_right, f_inner]
  simp
  norm_num

lemma coef_tendsto (v : L2.{u}) : Tendsto (fun i => ⟪f.{u} i, v⟫_ℂ) atTop (𝓝 0) := by
  have hs : Summable fun i => ‖⟪f.{u} i, v⟫_ℂ‖ ^ 2 := Orthonormal.inner_products_summable v f_on
  have h2 := hs.tendsto_atTop_zero.sqrt
  simp only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] at h2
  exact tendsto_zero_iff_norm_tendsto_zero.mpr h2

lemma refl_tendsto (v : L2.{u}) : Tendsto (fun k => refl (dd.{u} k) v) atTop (𝓝 v) := by
  have hc : Tendsto (fun k => ⟪dd.{u} k, v⟫_ℂ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
    have h2 : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
    have := ((coef_tendsto v).comp h1).sub ((coef_tendsto v).comp h2)
    simp only [sub_zero] at this
    refine this.congr fun k => ?_
    simp [dd, Function.comp]
  have hn : ∀ k, ‖dd.{u} k‖ ≤ 2 := by
    intro k
    calc ‖dd.{u} k‖ ≤ ‖f.{u} (2 * k)‖ + ‖f.{u} (2 * k + 1)‖ := norm_sub_le _ _
      _ = 2 := by rw [f_on.1, f_on.1]; norm_num
  have hz : Tendsto (fun k => ⟪dd.{u} k, v⟫_ℂ • dd k) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k => 2 * ‖⟪dd.{u} k, v⟫_ℂ‖) (fun k => ?_) ?_
    · rw [norm_smul]
      have := hn k
      nlinarith [norm_nonneg ⟪dd.{u} k, v⟫_ℂ]
    · simpa using (hc.norm.const_mul 2)
  have := (tendsto_const_nhds (x := v)).sub hz
  simp only [sub_zero] at this
  refine this.congr fun k => ?_
  rw [refl_apply]

noncomputable abbrev K : Submodule ℂ L2.{u} :=
  (Submodule.span ℂ (Set.range fun k : ℕ => f.{u} (2 * k))).topologicalClosure

lemma K_even (k : ℕ) : f.{u} (2 * k) ∈ K.{u} :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)

lemma K_odd (k : ℕ) : f.{u} (2 * k + 1) ∈ K.{u}ᗮ := by
  have hle : K.{u} ≤ (ℂ ∙ f.{u} (2 * k + 1))ᗮ := by
    refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _)
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, f_inner]
    simp only [ite_eq_right_iff]
    omega
  rw [Submodule.mem_orthogonal]
  intro w hw
  have := (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (hle hw)
  rw [inner_eq_zero_symm]
  exact this

noncomputable abbrev P : L2.{u} →L[ℂ] L2.{u} := K.{u}.starProjection

lemma lower (k : ℕ) : 1 ≤ ‖refl (dd.{u} k) * P * refl (dd k) - P‖ := by
  have h1 : refl (dd.{u} k) (f (2 * k)) = f (2 * k + 1) := by
    rw [refl_apply]
    have : ⟪dd.{u} k, f (2 * k)⟫_ℂ = 1 := by
      simp only [dd, inner_sub_left, f_inner]
      simp
    rw [this, one_smul, dd]
    abel
  have h2 : P.{u} (f (2 * k + 1)) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff _).mpr (K_odd k)
  have h3 : P.{u} (f (2 * k)) = f (2 * k) :=
    Submodule.starProjection_eq_self_iff.mpr (K_even k)
  have hval : (refl (dd.{u} k) * P * refl (dd k) - P) (f (2 * k)) = - f (2 * k) := by
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, h1, h2, h3, map_zero]
    simp
  have := (refl (dd.{u} k) * P * refl (dd k) - P).le_opNorm (f (2 * k))
  rw [hval, norm_neg, f_on.1] at this
  simpa using this

end D453817

open D453817 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453817.main) := by
  intro h
  obtain ⟨-, h2, -⟩ := h L2
  let Pm : OMA.S_mo_453817.B L2 := P
  have hcont : Continuous[OMA.S_mo_453817.strong L2, inferInstance]
      (fun u : OMA.S_mo_453817.U L2 => (OMA.S_mo_453817.project L2 u).val Pm) := by
    have c1 : Continuous[OMA.S_mo_453817.strong L2, OMA.S_mo_453817.quotientStrong L2]
        (OMA.S_mo_453817.project L2) := continuous_coinduced_rng
    have c2 : Continuous[OMA.S_mo_453817.pointNorm L2, inferInstance]
        (fun q : OMA.S_mo_453817.PU L2 => q.val Pm) :=
      continuous_iInf_dom (i := Pm) continuous_induced_dom
    rw [h2] at c2
    exact @Continuous.comp _ _ _ (OMA.S_mo_453817.strong L2) (OMA.S_mo_453817.quotientStrong L2) _ _ _ c2 c1
  let us : ℕ → OMA.S_mo_453817.U L2 := fun k => ⟨refl (dd k), refl_mem _ (dd_inner k)⟩
  have hus : Tendsto us atTop (@nhds _ (OMA.S_mo_453817.strong L2) 1) := by
    rw [nhds_induced, tendsto_comap_iff]
    rw [PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
    intro x
    exact refl_tendsto x
  have ht := (@Continuous.tendsto _ _ (OMA.S_mo_453817.strong L2) _ _ hcont 1).comp hus
  have hP : (OMA.S_mo_453817.project L2 1).val Pm = Pm := by
    simp [OMA.S_mo_453817.project, OMA.S_mo_453817.conjugation]
  rw [hP] at ht
  have hk : ∀ k, (OMA.S_mo_453817.project L2 (us k)).val Pm = refl (dd k) * P * refl (dd k) := by
    intro k
    simp [OMA.S_mo_453817.project, OMA.S_mo_453817.conjugation, us, Pm, star_refl]
  have ht2 := tendsto_iff_norm_sub_tendsto_zero.mp ht
  have := (ht2.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))).exists
  obtain ⟨k, hk1⟩ := this
  simp only [Function.comp, hk] at hk1
  have := lower k
  linarith
