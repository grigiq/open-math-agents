import OMAStatements.S_mo_422815

open MeasureTheory Set Filter
open scoped ENNReal

namespace D422815
open OMA.S_mo_422815

/-- bump of mass one on `[j h, (j+1) h]` -/
noncomputable def bump (h : ℝ) (j : ℕ) : ℝ → ℝ :=
  Set.indicator (Icc (j * h) ((j + 1) * h)) (fun _ => 1 / h)

noncomputable def M' (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  sSup {v | ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ Metric.ball (0:ℝ) 1 ∧
    v = (∫ y in Metric.ball x r, |f y|) ^ (2:ℕ) / r}

lemma maximal_eq (f : ℝ → ℝ) (x : ℝ) : maximal (E := ℝ) 1 f x = M' f x := by
  unfold maximal M' dom
  congr 1
  ext v
  constructor
  · rintro ⟨r, hr, hb, rfl⟩
    refine ⟨r, hr, hb, ?_⟩
    rw [Module.finrank_self, pow_one, show (1 + 1 : ℝ) = 2 by norm_num, Real.rpow_two]
  · rintro ⟨r, hr, hb, rfl⟩
    refine ⟨r, hr, hb, ?_⟩
    rw [Module.finrank_self, pow_one, show (1 + 1 : ℝ) = 2 by norm_num, Real.rpow_two]

lemma bump_nonneg {h : ℝ} (hh : 0 < h) (j : ℕ) (y : ℝ) : 0 ≤ bump h j y := by
  unfold bump
  exact Set.indicator_nonneg (fun _ _ => by positivity) y

lemma bump_le {h : ℝ} (hh : 0 < h) (j : ℕ) (y : ℝ) : bump h j y ≤ 1 / h := by
  unfold bump
  by_cases hy : y ∈ Icc ((j:ℝ) * h) ((j + 1) * h)
  · rw [Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem hy]; positivity

lemma bump_abs {h : ℝ} (hh : 0 < h) (j : ℕ) : (fun y => |bump h j y|) = bump h j := by
  funext y; exact abs_of_nonneg (bump_nonneg hh j y)

lemma integrable_bump {h : ℝ} (j : ℕ) : Integrable (bump h j) (volume : Measure ℝ) := by
  unfold bump
  exact (integrableOn_const (by simp [Real.volume_Icc])).integrable_indicator measurableSet_Icc

lemma integral_bump {h : ℝ} (hh : 0 < h) (j : ℕ) : ∫ y, bump h j y = 1 := by
  unfold bump
  rw [integral_indicator_const _ measurableSet_Icc]
  simp only [Measure.real, Real.volume_Icc, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by nlinarith)]
  field_simp
  ring

lemma setIntegral_bump_le {h : ℝ} (hh : 0 < h) (j : ℕ) (s : Set ℝ) :
    ∫ y in s, bump h j y ≤ 1 := by
  rw [← integral_bump hh j]
  exact setIntegral_le_integral (integrable_bump j) (Eventually.of_forall (bump_nonneg hh j))

lemma setIntegral_bump_eq {h : ℝ} (hh : 0 < h) (j : ℕ) (s : Set ℝ)
    (hs : Icc ((j:ℝ) * h) ((j + 1) * h) ⊆ s) : ∫ y in s, bump h j y = 1 := by
  rw [← integral_bump hh j]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  unfold bump
  exact Set.indicator_of_notMem (fun h' => hy (hs h')) _

lemma setIntegral_bump_ball_le {h : ℝ} (hh : 0 < h) (j : ℕ) (x r : ℝ) (hr : 0 < r) :
    ∫ y in Metric.ball x r, bump h j y ≤ 1 / h * (2 * r) := by
  have := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure ℝ)) (f := bump h j)
    (s := Metric.ball x r) (C := 1 / h) measure_ball_lt_top
    (fun y _ => by rw [Real.norm_eq_abs, abs_of_nonneg (bump_nonneg hh j y)]; exact bump_le hh j y)
  have hv : (volume : Measure ℝ).real (Metric.ball x r) = 2 * r := by
    simp only [Measure.real, Real.volume_ball]
    rw [ENNReal.toReal_ofReal (by linarith)]
  rw [hv] at this
  exact (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at this)

lemma M'_nonneg (f : ℝ → ℝ) (x : ℝ) : 0 ≤ M' f x := by
  unfold M'
  apply Real.sSup_nonneg
  rintro v ⟨r, hr, -, rfl⟩
  positivity

lemma M'_bump_ge {h : ℝ} (hh : 0 < h) (j : ℕ) (x r : ℝ) (hr : 0 < r)
    (hb : Metric.ball x r ⊆ Metric.ball (0:ℝ) 1)
    (hs : Icc ((j:ℝ) * h) ((j + 1) * h) ⊆ Metric.ball x r) : 1 / r ≤ M' (bump h j) x := by
  unfold M'
  rw [bump_abs hh]
  apply le_csSup
  · refine ⟨2 / h, ?_⟩
    rintro v ⟨r', hr', -, rfl⟩
    have h1 := setIntegral_bump_le hh j (Metric.ball x r')
    have h2 := setIntegral_bump_ball_le hh j x r' hr'
    have h0 : 0 ≤ ∫ y in Metric.ball x r', bump h j y :=
      setIntegral_nonneg measurableSet_ball (fun y _ => bump_nonneg hh j y)
    set I := ∫ y in Metric.ball x r', bump h j y
    rw [div_le_iff₀ hr']
    have : 1 / h * (2 * r') = 2 / h * r' := by ring
    rw [this] at h2
    nlinarith
  · refine ⟨r, hr, hb, ?_⟩
    rw [setIntegral_bump_eq hh j _ hs]
    ring

lemma harmonic_lower (n i : ℕ) (hni : n ≤ i) :
    8 * (n:ℝ) * ∑ k ∈ Finset.range n, 1 / ((k:ℝ) + 1) ≤
      ∑ j ∈ Finset.range i, 16 * (n:ℝ) / ((i:ℝ) + 1 - j) := by
  have hrefl : ∑ j ∈ Finset.range i, 16 * (n:ℝ) / ((i:ℝ) + 1 - j) =
      ∑ j ∈ Finset.range i, 16 * (n:ℝ) / ((j:ℝ) + 2) := by
    rw [← Finset.sum_range_reflect (fun j : ℕ => 16 * (n:ℝ) / ((j:ℝ) + 2)) i]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    congr 1
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hrefl, Finset.mul_sum]
  calc ∑ k ∈ Finset.range n, 8 * (n:ℝ) * (1 / ((k:ℝ) + 1))
      ≤ ∑ k ∈ Finset.range n, 16 * (n:ℝ) / ((k:ℝ) + 2) := by
        apply Finset.sum_le_sum
        intro k _
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : (0:ℝ) ≤ n := by positivity
        have : (0:ℝ) ≤ k := by positivity
        nlinarith
    _ ≤ ∑ j ∈ Finset.range i, 16 * (n:ℝ) / ((j:ℝ) + 2) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hni)
        intro j _ _
        positivity

lemma sum_M'_ge (n : ℕ) (hn : 1 ≤ n) (x : ℝ) (hx : x ∈ Ioo (1/16 : ℝ) (1/8)) :
    8 * (n:ℝ) * ∑ k ∈ Finset.range n, 1 / ((k:ℝ) + 1) ≤
      ∑ j ∈ Finset.range (2 * n), M' (bump (1 / (16 * n)) j) x := by
  set h : ℝ := 1 / (16 * n) with hhdef
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have hh : 0 < h := by positivity
  obtain ⟨hx1, hx2⟩ := hx
  have hxh : x / h = 16 * n * x := by rw [hhdef]; field_simp
  set i := ⌊x / h⌋₊ with hi
  have hxpos : 0 ≤ x / h := by positivity
  have hi1 : (i:ℝ) ≤ x / h := Nat.floor_le hxpos
  have hi2 : x / h < i + 1 := Nat.lt_floor_add_one _
  have hni : n ≤ i := by
    apply Nat.le_floor
    rw [hxh]; nlinarith
  have hi2n : i < 2 * n := by
    have : (i:ℝ) < 2 * n := by rw [hxh] at hi1; nlinarith
    exact_mod_cast this
  have hih : (i:ℝ) * h ≤ x := by rwa [le_div_iff₀ hh] at hi1
  have hih2 : x < ((i:ℝ) + 1) * h := by rwa [div_lt_iff₀ hh] at hi2
  have hnh : (n:ℝ) * h = 1 / 16 := by rw [hhdef]; field_simp
  calc 8 * (n:ℝ) * ∑ k ∈ Finset.range n, 1 / ((k:ℝ) + 1)
      ≤ ∑ j ∈ Finset.range i, 16 * (n:ℝ) / ((i:ℝ) + 1 - j) := harmonic_lower n i hni
    _ ≤ ∑ j ∈ Finset.range i, M' (bump h j) x := by
        apply Finset.sum_le_sum
        intro j hj
        rw [Finset.mem_range] at hj
        have hji : (j:ℝ) + 1 ≤ i := by exact_mod_cast hj
        have hr : 0 < ((i:ℝ) + 1 - j) * h := by
          apply mul_pos _ hh; linarith
        have heq : 16 * (n:ℝ) / ((i:ℝ) + 1 - j) = 1 / (((i:ℝ) + 1 - j) * h) := by
          rw [hhdef]; field_simp
        rw [heq]
        apply M'_bump_ge hh j x _ hr
        · intro z hz
          rw [Metric.mem_ball, Real.dist_eq] at hz ⊢
          have hi2n' : (i:ℝ) + 1 ≤ 2 * n := by exact_mod_cast hi2n
          have : ((i:ℝ) + 1 - j) * h ≤ 2 * n * h := by
            have : (0:ℝ) ≤ j := by positivity
            nlinarith
          rw [abs_lt] at hz ⊢
          constructor <;> nlinarith
        · intro y hy
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          obtain ⟨hy1, hy2⟩ := hy
          have : ((j:ℝ) + 1) * h ≤ i * h := by nlinarith
          constructor <;> nlinarith
    _ ≤ ∑ j ∈ Finset.range (2 * n), M' (bump h j) x := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi2n.le)
        intro j _ _
        exact M'_nonneg _ _

end D422815

open MeasureTheory Set Filter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_422815.main) := by
  intro hmain
  obtain ⟨X, N, ⟨hcore, -, C1, hC1, hweak⟩, -, C, hC, p, hp, hM⟩ :=
    hmain ℝ (by rw [Module.finrank_self]; norm_num) 1 one_pos
  choose hf hmem hbd using hM
  have tri : ∀ x y : X, N (x + y) ≤ N x + N y := by
    letI : Norm X := ⟨N⟩
    exact fun x y => hcore.norm_triangle x y
  have hN0 : N 0 = 0 := by
    letI : Norm X := ⟨N⟩
    exact (hcore.norm_eq_zero_iff 0).2 rfl
  have hp0 : 0 ≤ p := by rcases hp with rfl | rfl <;> norm_num
  obtain ⟨n, hn, hn1⟩ := ((Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop
    (8 * C1 * C)).and (eventually_ge_atTop 1)).exists
  set H := ∑ k ∈ Finset.range n, 1 / ((k:ℝ) + 1) with hH
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn1
  set h : ℝ := 1 / (16 * n) with hhdef
  have hh : 0 < h := by positivity
  let F : ℕ → ℝ → ℝ := fun j => D422815.bump h j
  have hint : ∀ j, Integrable (F j) (OMA.S_mo_422815.μ (E := ℝ)) := fun j =>
    (D422815.integrable_bump (h := h) j).restrict
  let el : ℕ → X := fun j => ⟨AEEqFun.mk (OMA.S_mo_422815.maximal 1 (F j)) (hf (F j) (hint j)),
    hmem (F j) (hint j)⟩
  have hel : ∀ j, N (el j) ≤ C := by
    intro j
    refine (hbd (F j) (hint j)).trans ?_
    have hI : ∫ x, |F j x| ∂(OMA.S_mo_422815.μ (E := ℝ)) ≤ 1 := by
      have : ∫ x, |F j x| ∂(OMA.S_mo_422815.μ (E := ℝ)) =
          ∫ y in Metric.ball (0:ℝ) 1, D422815.bump h j y := by
        show ∫ x, |D422815.bump h j x| ∂((volume : Measure ℝ).restrict (Metric.ball 0 1)) = _
        rw [D422815.bump_abs hh]
      rw [this]; exact D422815.setIntegral_bump_le hh j _
    have hI0 : 0 ≤ ∫ x, |F j x| ∂(OMA.S_mo_422815.μ (E := ℝ)) :=
      integral_nonneg (fun _ => abs_nonneg _)
    have : (∫ x, |F j x| ∂(OMA.S_mo_422815.μ (E := ℝ))) ^ p ≤ 1 := Real.rpow_le_one hI0 hI hp0
    nlinarith
  let G : X := ∑ j ∈ Finset.range (2 * n), el j
  have hNG : N G ≤ (2 * n : ℕ) * C := by
    have key : ∀ m : ℕ, N (∑ j ∈ Finset.range m, el j) ≤ m * C := by
      intro m
      induction m with
      | zero => simp [hN0]
      | succ m ih =>
        rw [Finset.sum_range_succ]
        refine (tri _ _).trans ?_
        push_cast
        linarith [hel m]
    exact key _
  have hae : ((G : OMA.S_mo_422815.Classes (E := ℝ)) : ℝ → ℝ) =ᵐ[OMA.S_mo_422815.μ (E := ℝ)]
      fun x => ∑ j ∈ Finset.range (2 * n), OMA.S_mo_422815.maximal 1 (F j) x := by
    have key : ∀ m : ℕ, (((∑ j ∈ Finset.range m, el j : X) : OMA.S_mo_422815.Classes (E := ℝ)) :
        ℝ → ℝ) =ᵐ[OMA.S_mo_422815.μ (E := ℝ)]
        fun x => ∑ j ∈ Finset.range m, OMA.S_mo_422815.maximal 1 (F j) x := by
      intro m
      induction m with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, Submodule.coe_zero]
        exact AEEqFun.coeFn_zero
      | succ m ih =>
        simp only [Finset.sum_range_succ, Submodule.coe_add]
        filter_upwards [AEEqFun.coeFn_add (((∑ j ∈ Finset.range m, el j : X) :
          OMA.S_mo_422815.Classes (E := ℝ))) ((el m : X) : OMA.S_mo_422815.Classes (E := ℝ)), ih,
          AEEqFun.coeFn_mk (OMA.S_mo_422815.maximal 1 (F m)) (hf (F m) (hint m))] with x h1 h2 h3
        rw [h1, Pi.add_apply, h2]
        congr 1
    exact key _
  set t : ℝ := 4 * n * H with ht
  have hHpos : 0 < H := by linarith [show (0:ℝ) ≤ 8 * C1 * C by positivity]
  have htpos : 0 < t := by positivity
  have hw := hweak G t htpos
  unfold OMA.S_mo_422815.weakLevel at hw
  have hset : Ioo (1/16 : ℝ) (1/8) ⊆ {x | t < |∑ j ∈ Finset.range (2 * n),
      OMA.S_mo_422815.maximal 1 (F j) x|} := by
    intro x hx
    have := D422815.sum_M'_ge n hn1 x hx
    simp only [D422815.maximal_eq] at *
    show t < |∑ j ∈ Finset.range (2 * n), D422815.M' (D422815.bump h j) x|
    rw [← hH] at this
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    have : 0 < 8 * (n:ℝ) * H - t := by rw [ht]; nlinarith
    linarith
  have hmeq : (OMA.S_mo_422815.μ (E := ℝ)) {x | t < |(G : OMA.S_mo_422815.Classes (E := ℝ)) x|} =
      (OMA.S_mo_422815.μ (E := ℝ)) {x | t < |∑ j ∈ Finset.range (2 * n),
        OMA.S_mo_422815.maximal 1 (F j) x|} := by
    apply measure_congr
    filter_upwards [hae] with x hx
    change (t < |(G : OMA.S_mo_422815.Classes (E := ℝ)) x|) =
      (t < |∑ j ∈ Finset.range (2 * n), OMA.S_mo_422815.maximal 1 (F j) x|)
    rw [hx]
  have hμ : (OMA.S_mo_422815.μ (E := ℝ)) = (volume : Measure ℝ).restrict (Metric.ball 0 1) := rfl
  have hfin : (OMA.S_mo_422815.μ (E := ℝ)) {x | t < |∑ j ∈ Finset.range (2 * n),
        OMA.S_mo_422815.maximal 1 (F j) x|} ≠ ⊤ := by
    rw [hμ, Measure.restrict_apply' measurableSet_ball]
    exact ((measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top).ne
  have hIoo : (OMA.S_mo_422815.μ (E := ℝ)) (Ioo (1/16 : ℝ) (1/8)) = ENNReal.ofReal (1/16) := by
    rw [hμ, Measure.restrict_apply measurableSet_Ioo]
    rw [Set.inter_eq_left.2]
    · rw [Real.volume_Ioo]; norm_num
    · intro y hy
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      obtain ⟨h1, h2⟩ := hy
      constructor <;> linarith
  have hlow : (1/16 : ℝ) ≤ ((OMA.S_mo_422815.μ (E := ℝ)) {x | t < |(G : OMA.S_mo_422815.Classes (E := ℝ)) x|}).toReal := by
    rw [hmeq]
    have := ENNReal.toReal_mono hfin (hIoo.symm.le.trans (measure_mono hset))
    rwa [ENNReal.toReal_ofReal (by norm_num)] at this
  have hNG' : N G ≤ 2 * n * C := by exact_mod_cast hNG
  have : t * (1/16) ≤ C1 * (2 * n * C) := by
    calc t * (1/16) ≤ t * ((OMA.S_mo_422815.μ (E := ℝ)) {x | t < |(G : OMA.S_mo_422815.Classes (E := ℝ)) x|}).toReal :=
          mul_le_mul_of_nonneg_left hlow htpos.le
      _ ≤ C1 * N G := hw
      _ ≤ C1 * (2 * n * C) := mul_le_mul_of_nonneg_left hNG' hC1.le
  rw [ht] at this
  have : n * H ≤ n * (8 * C1 * C) := by nlinarith
  have := le_of_mul_le_mul_left this hnpos
  linarith
