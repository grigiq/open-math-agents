import OMAStatements.S_mo_336218
import Mathlib



open Polynomial

namespace M336

universe u

def k0 : Type u := ULift.{u} (ZMod 2)
noncomputable instance fieldk0 : Field k0 := inferInstanceAs (Field (ULift.{u} (ZMod 2)))
instance fintypek0 : Fintype k0 := inferInstanceAs (Fintype (ULift.{u} (ZMod 2)))
instance deck0 : DecidableEq k0 := inferInstanceAs (DecidableEq (ULift.{u} (ZMod 2)))
noncomputable def ek0 : k0.{u} ≃+* ZMod 2 := ULift.ringEquiv
instance charPk0 : CharP k0.{u} 2 := charP_of_injective_ringHom (f := ek0.symm.toRingHom) (by exact ek0.symm.injective) 2
abbrev W : Type u := WittVector 2 k0.{u}

noncomputable def eW : W ≃+* ℤ_[2] :=
  (RingEquiv.ofBijective (WittVector.map ek0.toRingHom)
    ⟨WittVector.map_injective _ ek0.injective,
     WittVector.map_surjective _ ek0.surjective⟩).trans (WittVector.equiv 2)
abbrev K : Type u := FractionRing W.{u}
abbrev Kb : Type u := AlgebraicClosure K.{u}


noncomputable def eK : K ≃+* ℚ_[2] :=
  IsFractionRing.ringEquivOfRingEquiv eW

lemma eK_alg (w : W) : eK (algebraMap W K w) = ((eW w : ℤ_[2]) : ℚ_[2]) := by
  simp [eK]

noncomputable instance normedFieldK : NormedField K := NormedField.induced K ℚ_[2] eK eK.injective

lemma normK (x : K) : ‖x‖ = ‖eK x‖ := rfl

noncomputable instance : NontriviallyNormedField K where
  toNormedField := normedFieldK
  non_trivial := ⟨eK.symm (2⁻¹ : ℚ_[2]), by
    rw [normK, RingEquiv.apply_symm_apply, norm_inv, show (2:ℚ_[2]) = ((2:ℕ):ℚ_[2]) by norm_num, Padic.norm_p]; norm_num⟩

noncomputable instance (priority := 10000) uniK : UniformSpace K := PseudoMetricSpace.toUniformSpace
noncomputable instance (priority := 10000) topK : TopologicalSpace K := UniformSpace.toTopologicalSpace



instance : IsUltrametricDist K := ⟨fun x y z => by
  simp only [dist_eq_norm, normK, map_sub]
  have := (IsUltrametricDist.dist_triangle_max (eK x) (eK y) (eK z))
  simpa [dist_eq_norm] using this⟩

noncomputable def isoK : K ≃ᵢ ℚ_[2] where
  toEquiv := eK.toEquiv
  isometry_toFun := AddMonoidHomClass.isometry_of_norm eK.toRingHom.toAddMonoidHom (fun x => rfl)

instance : CompleteSpace K := isoK.completeSpace

lemma norm_alg_le_one (w : W) : ‖algebraMap W K w‖ ≤ 1 := by
  rw [normK, eK_alg]
  exact PadicInt.norm_le_one _

lemma exists_of_norm_le_one (c : K) (hc : ‖c‖ ≤ 1) : ∃ w : W, algebraMap W K w = c := by
  rw [normK] at hc
  obtain ⟨w, hw⟩ := eW.surjective (⟨eK c, hc⟩ : ℤ_[2])
  refine ⟨w, eK.injective ?_⟩
  rw [eK_alg, hw]

/-- the spectral norm on Kbar -/
noncomputable abbrev N (x : Kb) : ℝ := spectralNorm K Kb x

lemma N_mul (x y : Kb) : N (x * y) = N x * N y := by
  have := map_mul (spectralMulAlgNorm K Kb) x y
  simpa only [spectralMulAlgNorm_def] using this

lemma N_add (x y : Kb) : N (x + y) ≤ max (N x) (N y) := isNonarchimedean_spectralNorm x y

lemma N_nonneg (x : Kb) : 0 ≤ N x := spectralNorm_nonneg x

lemma N_alg (k : K) : N (algebraMap K Kb k) = ‖k‖ := spectralNorm_extends k

lemma N_one : N 1 = 1 := spectralNorm_one

lemma N_neg (x : Kb) : N (-x) = N x := spectralNorm_neg (Algebra.IsAlgebraic.isAlgebraic x)

lemma N_pow (x : Kb) (n : ℕ) : N (x ^ n) = N x ^ n := by
  induction n with
  | zero => simp [N_one]
  | succ n ih => rw [pow_succ, N_mul, ih, pow_succ]

lemma N_le_one_iff (y : Kb) : N y ≤ 1 ↔ ∀ n, ‖(minpoly K y).coeff n‖ ≤ 1 :=
  spectralValue_le_one_iff (minpoly.monic (Algebra.IsAlgebraic.isAlgebraic y).isIntegral)


lemma N_sum_le {ι : Type*} (s : Finset ι) (f : ι → Kb) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ i ∈ s, N (f i) ≤ B) : N (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rw [show N 0 = 0 from spectralNorm_zero]; exact hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (N_add _ _).trans (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma N_zero : N 0 = 0 := spectralNorm_zero

lemma N_algW (w : W) : N (algebraMap W Kb w) ≤ 1 := by
  rw [IsScalarTower.algebraMap_apply W K Kb, N_alg]; exact norm_alg_le_one w

lemma N_le_one_of_integral (x : Kb) (hx : IsIntegral W x) : N x ≤ 1 := by
  obtain ⟨f, hf, hfx⟩ := hx
  by_contra hlt'
  have hlt := not_le.mp hlt'
  set d := f.natDegree
  have hsum := hf.as_sum
  have h0 : aeval x f = 0 := hfx
  rw [hsum] at h0
  simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C] at h0
  have hxd : x ^ d = -∑ i ∈ Finset.range d, algebraMap W Kb (f.coeff i) * x ^ i := by
    rw [eq_neg_iff_add_eq_zero]; exact h0
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · rw [h] at hxd; simp at hxd
    · exact h
  have hle : N (∑ i ∈ Finset.range d, algebraMap W Kb (f.coeff i) * x ^ i) ≤ N x ^ (d - 1) := by
    apply N_sum_le _ _ _ (pow_nonneg (N_nonneg x) _)
    intro i hi
    rw [N_mul, N_pow]
    have hi' : i ≤ d - 1 := by simp at hi; omega
    calc N (algebraMap W Kb (f.coeff i)) * N x ^ i ≤ 1 * N x ^ i :=
          mul_le_mul_of_nonneg_right (N_algW _) (pow_nonneg (N_nonneg x) _)
      _ = N x ^ i := one_mul _
      _ ≤ N x ^ (d - 1) := pow_le_pow_right₀ hlt.le hi'
  have h1 : N (x ^ d) = N x ^ d := N_pow x d
  rw [hxd, N_neg] at h1
  have : N x ^ d ≤ N x ^ (d - 1) := h1 ▸ hle
  have h2 : N x ^ (d - 1) < N x ^ d := pow_lt_pow_right₀ hlt (by omega)
  linarith

lemma integral_of_N_le_one (y : Kb) (hy : N y ≤ 1) : IsIntegral W y := by
  rw [N_le_one_iff] at hy
  have hl : minpoly K y ∈ Polynomial.lifts (algebraMap W K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    obtain ⟨w, hw⟩ := exists_of_norm_le_one _ (hy n)
    exact ⟨w, hw⟩
  have hm : (minpoly K y).Monic := minpoly.monic (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hm
  refine ⟨q, hqm, ?_⟩
  have : aeval y (q.map (algebraMap W K)) = 0 := by rw [hq]; exact minpoly.aeval K y
  rwa [Polynomial.aeval_map_algebraMap] at this

lemma N_two : N 2 = 1 / 2 := by
  have : (2 : Kb) = algebraMap K Kb 2 := (map_ofNat _ 2).symm
  rw [this, N_alg, normK, map_ofNat, show (2:ℚ_[2]) = ((2:ℕ):ℚ_[2]) by norm_num, Padic.norm_p]
  norm_num

lemma W_frob (w : W) : ‖algebraMap W K (w ^ 2 - w)‖ < 1 := by
  rw [normK, eK_alg]
  set z := eW w
  have hz : eW (w ^ 2 - w) = z ^ 2 - z := by rw [map_sub, map_pow]
  rw [hz]
  have hmem : z ^ 2 - z ∈ IsLocalRing.maximalIdeal ℤ_[2] := by
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_pow]
    generalize PadicInt.toZMod z = t
    revert t; decide
  have := (PadicInt.mem_nonunits (z := z ^ 2 - z)).mp hmem
  exact_mod_cast this


lemma natDeg_X1 {R : Type*} [CommRing R] [Nontrivial R] : (X + 1 : R[X]).natDegree = 1 := by
  rw [← C_1, natDegree_X_add_C]




lemma two_prime : Prime (2 : W) := by
  have h : eW (2 : W) = (2 : ℤ_[2]) := map_ofNat _ 2
  have hp : Prime (2 : ℤ_[2]) := by
    have := PadicInt.prime_p (p := 2); exact_mod_cast this
  rw [← h] at hp
  exact (MulEquiv.prime_iff eW.toMulEquiv).mp hp

lemma two_not_mem_sq : (2 : W) ∉ (Ideal.span {(2 : W)}) ^ 2 := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  rintro ⟨w, hw⟩
  have h2 : (2 : W) ≠ 0 := two_prime.ne_zero
  have : (2 : W) * (1 - 2 * w) = 0 := by linear_combination hw
  rcases mul_eq_zero.mp this with h | h
  · exact h2 h
  · have h1 : (2 : W) * w = 1 := by linear_combination -h
    have hu : IsUnit (2 : W) := ⟨⟨2, w, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
    exact two_prime.not_unit hu

noncomputable def P (a : ℕ) : W[X] := (cyclotomic (2 ^ (a + 1)) W).comp (X + 1)

lemma P_map (a : ℕ) : P a = ((cyclotomic (2 ^ (a + 1)) ℤ).comp (X + 1)).map (Int.castRingHom W) := by
  simp [P, Polynomial.map_comp, map_cyclotomic]

lemma P_eis (a : ℕ) : (P a).IsEisensteinAt (Ideal.span {(2 : W)}) := by
  have hZ := cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt 2 a
  have hmon : ((cyclotomic (2 ^ (a + 1)) ℤ).comp (X + 1)).Monic :=
    (cyclotomic.monic _ ℤ).comp (monic_X_add_C 1) (by rw [natDeg_X1]; norm_num)
  have hdeg : (P a).natDegree = ((cyclotomic (2 ^ (a + 1)) ℤ).comp (X + 1)).natDegree := by
    rw [P_map]; exact hmon.natDegree_map _
  refine ⟨?_, ?_, ?_⟩
  · rw [P_map, (hmon.map _).leadingCoeff]
    intro h; rw [Ideal.mem_span_singleton] at h; exact two_prime.not_unit (isUnit_of_dvd_one h)
  · intro n hn
    rw [hdeg] at hn
    have := hZ.mem hn
    rw [Ideal.mem_span_singleton] at this
    obtain ⟨k, hk⟩ := this
    rw [P_map, coeff_map, hk, Ideal.mem_span_singleton]
    exact ⟨(k : W), by simp⟩
  · have h0 : ((cyclotomic (2 ^ (a + 1)) ℤ).comp (X + 1)).coeff 0 = 2 := by
      rw [coeff_zero_eq_eval_zero, eval_comp]; simp [eval_one_cyclotomic_prime_pow]
    rw [P_map, coeff_map, h0]
    simpa using two_not_mem_sq

lemma P_monic (a : ℕ) : (P a).Monic := (cyclotomic.monic _ W).comp (monic_X_add_C 1) (by rw [natDeg_X1]; norm_num)

lemma P_deg_pos (a : ℕ) : 0 < (P a).natDegree := by
  rw [P, natDegree_comp, natDeg_X1, natDegree_cyclotomic, mul_one]
  exact Nat.totient_pos.mpr (by positivity)

lemma P_irr (a : ℕ) : Irreducible (P a) := by
  have hprime : (Ideal.span {(2 : W)}).IsPrime := (Ideal.span_singleton_prime two_prime.ne_zero).mpr two_prime
  refine (P_eis a).irreducible hprime (P_monic a).isPrimitive ?_
  rw [P, natDegree_comp, natDeg_X1, natDegree_cyclotomic, mul_one]
  exact Nat.totient_pos.mpr (by positivity)
  


instance torsW : Module.IsTorsionFree W Kb := .trans_faithfulSMul W K Kb

open IntermediateField in
lemma minpoly_pi (a : ℕ) (π : Kb) (hπ : aeval π (P a) = 0) : minpoly W π = P a := by
  have hint : IsIntegral W π := ⟨P a, P_monic a, hπ⟩
  have hdvd : minpoly W π ∣ P a := minpoly.isIntegrallyClosed_dvd hint hπ
  have hirr : Irreducible (minpoly W π) := (minpoly.prime_of_isIntegrallyClosed hint).irreducible
  exact eq_of_monic_of_associated (minpoly.monic hint) (P_monic a)
    (hirr.associated_of_dvd (P_irr a) hdvd)

lemma two_pow_mul_mem (L : IntermediateField K Kb) (B : PowerBasis K L) (z : L) :
    ∃ m : ℕ, (2 : W) ^ m • z ∈ Algebra.adjoin W ({B.gen} : Set L) := by
  classical
  obtain ⟨⟨b, hb⟩, hbi⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors W)
    (Finset.univ : Finset (Fin B.dim)) (fun i => B.basis.repr z i)
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  obtain ⟨m, u, hu⟩ := WittVector.exists_eq_pow_p_mul' b hb0
  refine ⟨m, ?_⟩
  have hz : z = ∑ i, B.basis.repr z i • B.gen ^ (i : ℕ) := by
    conv_lhs => rw [← B.basis.sum_repr z]
    simp [B.basis_eq_pow]
  have key : (b : W) • z ∈ Algebra.adjoin W ({B.gen} : Set L) := by
    rw [hz, Finset.smul_sum]
    refine Subalgebra.sum_mem _ (fun i _ => ?_)
    obtain ⟨r, hr⟩ := hbi i (Finset.mem_univ i)
    have : (b : W) • (B.basis.repr z i • B.gen ^ (i : ℕ)) = r • B.gen ^ (i : ℕ) := by
      rw [← smul_assoc, ← hr]
      exact algebraMap_smul K r _
    rw [this]
    exact Subalgebra.smul_mem _ (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) _) _
  have h2 : ((2 : ℕ) : W) = 2 := Nat.cast_ofNat
  rw [h2] at hu
  have hub : ((u⁻¹ : Units W) : W) * b = 2 ^ m := by
    rw [hu, mul_comm, mul_assoc, Units.mul_inv, mul_one]
  have : (2 : W) ^ m • z = ((u⁻¹ : Units W) : W) • ((b : W) • z) := by
    rw [smul_smul, hub]
  rw [this]
  exact Subalgebra.smul_mem _ key _


lemma N_smulW (w : W) (y : Kb) : N (w • y) ≤ N y := by
  rw [Algebra.smul_def, N_mul]
  exact mul_le_of_le_one_left (N_nonneg y) (N_algW w)

lemma N_aeval_le_one (x : Kb) (hx : N x ≤ 1) (R : W[X]) : N (aeval x R) ≤ 1 := by
  rw [aeval_eq_sum_range]
  apply N_sum_le _ _ _ zero_le_one
  intro i _
  exact (N_smulW _ _).trans (by rw [N_pow]; exact pow_le_one₀ (N_nonneg x) hx)

lemma N_lt_one_of_eis (x : Kb) (f : W[X]) (hf : f.Monic) (hd : 0 < f.natDegree)
    (hc : ∀ i < f.natDegree, f.coeff i ∈ Ideal.span {(2 : W)}) (hx : aeval x f = 0) : N x < 1 := by
  have hxle : N x ≤ 1 := N_le_one_of_integral x ⟨f, hf, hx⟩
  set d := f.natDegree
  have h0 : aeval x f = 0 := hx
  rw [hf.as_sum] at h0
  simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C] at h0
  have hxd : x ^ d = -∑ i ∈ Finset.range d, algebraMap W Kb (f.coeff i) * x ^ i := by
    rw [eq_neg_iff_add_eq_zero]; exact h0
  have hle : N (x ^ d) ≤ 1 / 2 := by
    rw [hxd, N_neg]
    apply N_sum_le _ _ _ (by norm_num)
    intro i hi
    simp only [Finset.mem_range] at hi
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp (hc i hi)
    rw [← hw, map_mul, N_mul, N_mul, show algebraMap W Kb 2 = 2 from map_ofNat _ 2, N_two]
    have h1 := N_algW w
    have h2 : N x ^ i ≤ 1 := pow_le_one₀ (N_nonneg x) hxle
    rw [N_pow]
    have := mul_le_mul h1 h2 (pow_nonneg (N_nonneg x) _) zero_le_one
    nlinarith [N_nonneg (algebraMap W Kb w), pow_nonneg (N_nonneg x) i]
  by_contra hge
  have hge' : 1 ≤ N x := not_lt.mp hge
  rw [N_pow] at hle
  have : 1 ≤ N x ^ d := one_le_pow₀ hge'
  linarith

open IntermediateField in
lemma res_F2 (a : ℕ) (α : Kb) (hα : IsPrimitiveRoot α (2 ^ (a + 1))) (c : Kb)
    (hc : c ∈ K⟮α⟯) (hcN : N c ≤ 1) :
    ∃ w : W, N (c - algebraMap W Kb w) < 1 := by
  set π := α - 1 with hπdef
  have hπP : aeval π (P a) = 0 := by
    rw [P, aeval_comp]
    simp only [map_add, aeval_X, map_one, hπdef, sub_add_cancel]
    rw [aeval_def, ← eval_map, map_cyclotomic]
    exact hα.isRoot_cyclotomic (by positivity)
  have hπint : IsIntegral W π := ⟨P a, P_monic a, hπP⟩
  have hπK : IsIntegral K π := hπint.tower_top
  let B := IntermediateField.adjoin.powerBasis hπK
  have hαL : α ∈ K⟮π⟯ := by
    have : α = π + 1 := by rw [hπdef]; ring
    rw [this]; exact add_mem (mem_adjoin_simple_self K π) (one_mem _)
  have hcL : c ∈ K⟮π⟯ := (IntermediateField.adjoin_simple_le_iff.mpr hαL) hc
  let z : K⟮π⟯ := ⟨c, hcL⟩
  have : IsScalarTower W K⟮π⟯ Kb := IsScalarTower.of_algebraMap_eq (fun x => rfl)
  have hinj : Function.Injective (IsScalarTower.toAlgHom W K⟮π⟯ Kb) := (algebraMap K⟮π⟯ Kb).injective
  have hzint : IsIntegral W z :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom W K⟮π⟯ Kb) hinj).mp (integral_of_N_le_one c hcN)
  have hgen : (IsScalarTower.toAlgHom W K⟮π⟯ Kb) B.gen = π := rfl
  have hgen_int : IsIntegral W B.gen :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom W K⟮π⟯ Kb) hinj).mp (by rw [hgen]; exact hπint)
  have hmin : minpoly W B.gen = P a := by
    rw [← minpoly_pi a π hπP]
    exact (minpoly.algHom_eq (IsScalarTower.toAlgHom W K⟮π⟯ Kb) hinj B.gen).symm.trans
      (congrArg (minpoly W) hgen)
  have hei : (minpoly W B.gen).IsEisensteinAt (Ideal.span {(2 : W)}) := hmin ▸ P_eis a
  obtain ⟨m, hm⟩ := two_pow_mul_mem K⟮π⟯ B z
  have hmem := mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt two_prime hgen_int hzint hm hei
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨Q, hQ⟩ := hmem
  have hcQ : c = aeval π Q := by
    have h1 : (IsScalarTower.toAlgHom W K⟮π⟯ Kb) ((aeval B.gen) Q) = c := by
      rw [show (aeval B.gen) Q = z from hQ]; rfl
    rw [← h1, ← Polynomial.aeval_algHom_apply, hgen]
  refine ⟨Q.coeff 0, ?_⟩
  have hdiff : c - algebraMap W Kb (Q.coeff 0) = π * aeval π Q.divX := by
    have hQ' : aeval π Q = π * aeval π Q.divX + algebraMap W Kb (Q.coeff 0) := by
      conv_lhs => rw [← X_mul_divX_add Q]
      simp only [map_add, map_mul, aeval_X, aeval_C]
    rw [hcQ, hQ']; ring
  have hNπ : N π < 1 := by
    refine N_lt_one_of_eis π (P a) (P_monic a) ?_ ?_ hπP
    · exact P_deg_pos a
    · intro i hi; exact (P_eis a).mem hi
  rw [hdiff, N_mul]
  have hNd : N (aeval π Q.divX) ≤ 1 := N_aeval_le_one π (le_of_lt hNπ) _
  calc N π * N (aeval π Q.divX) ≤ N π * 1 := mul_le_mul_of_nonneg_left hNd (N_nonneg π)
    _ < 1 := by rw [mul_one]; exact hNπ


lemma N_inv (x : Kb) (hx : x ≠ 0) : N x⁻¹ = (N x)⁻¹ := by
  have h := N_mul x x⁻¹
  rw [mul_inv_cancel₀ hx, N_one] at h
  exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h.symm)

/-- the valuation ring -/
def O : Subring Kb where
  carrier := {y | N y ≤ 1}
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_setOf_eq] at *; rw [N_mul]; exact mul_le_one₀ hx (N_nonneg y) hy
  one_mem' := by simp only [Set.mem_setOf_eq, N_one, le_refl]
  add_mem' {x y} hx hy := (N_add x y).trans (max_le hx hy)
  zero_mem' := by simp only [Set.mem_setOf_eq, N_zero]; norm_num
  neg_mem' {x} hx := by simp only [Set.mem_setOf_eq, N_neg] at *; exact hx

lemma mem_O (y : Kb) : y ∈ O ↔ N y ≤ 1 := Iff.rfl

def mO : Ideal O where
  carrier := {y | N (y : Kb) < 1}
  add_mem' {x y} hx hy := lt_of_le_of_lt (N_add _ _) (max_lt hx hy)
  zero_mem' := by simp only [Set.mem_setOf_eq, ZeroMemClass.coe_zero, N_zero]; norm_num
  smul_mem' c x hx := by
    simp only [Set.mem_setOf_eq, smul_eq_mul, Subring.coe_mul] at *
    rw [N_mul]
    calc N c * N x ≤ 1 * N x := mul_le_mul_of_nonneg_right c.2 (N_nonneg _)
      _ < 1 := by rw [one_mul]; exact hx

lemma mem_mO (y : O) : y ∈ mO ↔ N (y : Kb) < 1 := Iff.rfl

instance mO_max : mO.IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => ?_, fun J x hJ hx hxJ => ?_⟩
  · have : N ((1 : O) : Kb) < 1 := h
    simp [N_one] at this
  · have hx1 : N (x : Kb) = 1 := le_antisymm x.2 (not_lt.mp hx)
    have hx0 : (x : Kb) ≠ 0 := by intro h0; rw [h0, N_zero] at hx1; norm_num at hx1
    have hinv : (x : Kb)⁻¹ ∈ O := by rw [mem_O, N_inv _ hx0, hx1]; norm_num
    have : (1 : O) = ⟨(x : Kb)⁻¹, hinv⟩ * x := Subtype.ext (by simp [hx0])
    rw [this]; exact J.mul_mem_left _ hxJ

abbrev R := O ⧸ mO

noncomputable instance fieldR : Field R := Ideal.Quotient.field mO

lemma R_two : (2 : R) = 0 := by
  have : (2 : R) = Ideal.Quotient.mk mO 2 := (map_ofNat _ 2).symm
  rw [this, Ideal.Quotient.eq_zero_iff_mem, mem_mO]
  rw [show ((2 : O) : Kb) = 2 from map_ofNat O.subtype 2, N_two]; norm_num

instance : CharP R 2 := by
  have := CharTwo.of_one_ne_zero_of_two_eq_zero (R := R) one_ne_zero R_two
  infer_instance

lemma mk_eq_iff (x y : O) : Ideal.Quotient.mk mO x = Ideal.Quotient.mk mO y ↔ N ((x : Kb) - y) < 1 := by
  rw [Ideal.Quotient.eq, mem_mO]; rfl


lemma N_sum_lt_one {ι : Type*} (s : Finset ι) (f : ι → Kb) (h : ∀ i ∈ s, N (f i) < 1) :
    N (∑ i ∈ s, f i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, N_zero]; norm_num
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (N_add _ _) (max_lt (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma N_eq_one_of_pow (x : Kb) (m : ℕ) (hm : m ≠ 0) (hx : x ^ m = 1) : N x = 1 := by
  have h := N_pow x m
  rw [hx, N_one] at h
  exact ((pow_eq_one_iff_of_nonneg (N_nonneg x) hm).mp h.symm)

lemma N_natCast_odd (m : ℕ) (hm : Odd m) : N (m : Kb) = 1 := by
  rw [show (m : Kb) = algebraMap K Kb (m : K) from (map_natCast _ m).symm, N_alg, normK, map_natCast]
  rw [Padic.norm_natCast_eq_one_iff]
  exact (Nat.coprime_two_left).mpr hm

lemma N_one_sub_root (m : ℕ) (hm : Odd m) (ω : Kb) (hω : ω ^ m = 1) (hne : ω ≠ 1) :
    ¬ N (ω - 1) < 1 := by
  intro ht
  have hm0 : m ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero hm)
  have hNω : N ω = 1 := N_eq_one_of_pow ω m hm0 hω
  have hsum0 : ∑ i ∈ Finset.range m, ω ^ i = 0 := by
    have h := geom_sum_mul ω m
    rw [hω, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)
  have hsplit : ∑ i ∈ Finset.range m, ω ^ i = (m : Kb) + ∑ i ∈ Finset.range m, (ω ^ i - 1) := by
    rw [Finset.sum_sub_distrib]; simp
  have hsmall : N (∑ i ∈ Finset.range m, (ω ^ i - 1)) < 1 := by
    apply N_sum_lt_one
    intro i _
    rw [← geom_sum_mul, N_mul, mul_comm]
    have hg : N (∑ j ∈ Finset.range i, ω ^ j) ≤ 1 :=
      N_sum_le _ _ _ zero_le_one (fun j _ => by rw [N_pow, hNω, one_pow])
    calc N (ω - 1) * N (∑ j ∈ Finset.range i, ω ^ j) ≤ N (ω - 1) * 1 :=
          mul_le_mul_of_nonneg_left hg (N_nonneg _)
      _ < 1 := by rw [mul_one]; exact ht
  have hmeq : (m : Kb) = -∑ i ∈ Finset.range m, (ω ^ i - 1) := by
    rw [eq_neg_iff_add_eq_zero, ← hsplit, hsum0]
  have := N_natCast_odd m hm
  rw [hmeq, N_neg] at this
  linarith

lemma N_sq_sub_self (c : Kb) (w : W) (h : N (c - algebraMap W Kb w) < 1) : N (c ^ 2 - c) < 1 := by
  set z := c - algebraMap W Kb w
  have hc : c = algebraMap W Kb w + z := by simp [z]
  have e : c ^ 2 - c = algebraMap W Kb (w ^ 2 - w) + ((2 * algebraMap W Kb w - 1) * z + z * z) := by
    rw [hc]; simp only [map_sub, map_pow]; ring
  rw [e]
  have h1 : N (algebraMap W Kb (w ^ 2 - w)) < 1 := by
    rw [IsScalarTower.algebraMap_apply W K Kb, N_alg]; exact W_frob w
  have h2w : N (2 * algebraMap W Kb w - 1) ≤ 1 := by
    have : 2 * algebraMap W Kb w - 1 = algebraMap W Kb (2 * w - 1) := by
      rw [map_sub, map_mul, map_one, map_ofNat]
    rw [this]; exact N_algW _
  have h2 : N ((2 * algebraMap W Kb w - 1) * z + z * z) < 1 := by
    refine lt_of_le_of_lt (N_add _ _) (max_lt ?_ ?_)
    · rw [N_mul]
      calc N (2 * algebraMap W Kb w - 1) * N z ≤ 1 * N z := mul_le_mul_of_nonneg_right h2w (N_nonneg _)
        _ < 1 := by rw [one_mul]; exact h
    · rw [N_mul]
      calc N z * N z ≤ 1 * N z := mul_le_mul_of_nonneg_right h.le (N_nonneg _)
        _ < 1 := by rw [one_mul]; exact h
  exact lt_of_le_of_lt (N_add _ _) (max_lt h1 h2)

lemma one_le_mprod (s : Multiset ℝ) (h : ∀ x ∈ s, 1 ≤ x) : 1 ≤ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons]
    have ha := h a (Multiset.mem_cons_self a s)
    have hs := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    nlinarith

lemma N_multiset_prod (s : Multiset Kb) : N s.prod = (s.map N).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [N_one]
  | cons a s ih => rw [Multiset.prod_cons, N_mul, ih, Multiset.map_cons, Multiset.prod_cons]

lemma coeff_prod_le (s : Multiset Kb) (hs : ∀ ρ ∈ s, N ρ ≤ 1) (j : ℕ) :
    N ((s.map (fun ρ => X - C ρ)).prod.coeff j) ≤ 1 := by
  induction s using Multiset.induction_on generalizing j with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs <;> simp [N_one, N_zero]
  | cons a s ih =>
    have ih' := ih (fun ρ hρ => hs ρ (Multiset.mem_cons_of_mem hρ))
    have ha := hs a (Multiset.mem_cons_self a s)
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm]
    rcases j with _ | j
    · rw [mul_coeff_zero]; simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, mul_neg]
      rw [N_neg, N_mul]; exact mul_le_one₀ (ih' 0) (N_nonneg _) ha
    · rw [coeff_mul_X_sub_C, sub_eq_add_neg]
      refine (N_add _ _).trans (max_le (ih' j) ?_)
      rw [N_neg, N_mul]; exact mul_le_one₀ (ih' _) (N_nonneg _) ha


open IntermediateField in
lemma frob_root (a m : ℕ) (hm : Odd m) (α β : Kb) (hα : IsPrimitiveRoot α (2 ^ (a + 1)))
    (hβ : β ^ m = 1) : aeval (β ^ 2) (minpoly K⟮α⟯ β) = 0 := by
  have hm0 : m ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero hm)
  set A := K⟮α⟯
  have hβint : IsIntegral A β := Algebra.IsIntegral.isIntegral β
  set g := minpoly A β
  set gK := g.map (algebraMap A Kb) with hgK
  have hmon : gK.Monic := (minpoly.monic hβint).map _
  have hsplit : gK.Splits := IsAlgClosed.splits gK
  have hgK0 : gK ≠ 0 := hmon.ne_zero
  -- roots are m-th roots of unity
  have hdvd : g ∣ X ^ m - 1 := minpoly.dvd A β (by simp [hβ])
  have hroots : ∀ ρ ∈ gK.roots, ρ ^ m = 1 := by
    intro ρ hρ
    have hr : gK.IsRoot ρ := (mem_roots hgK0).mp hρ
    have hd : gK ∣ X ^ m - 1 := by
      have := Polynomial.map_dvd (algebraMap A Kb) hdvd; simpa using this
    have := eval_eq_zero_of_dvd_of_eval_eq_zero hd hr
    simpa [sub_eq_zero] using this
  have hNroots : ∀ ρ ∈ gK.roots, N ρ ≤ 1 := fun ρ hρ => (N_eq_one_of_pow ρ m hm0 (hroots ρ hρ)).le
  have hprod := hsplit.eq_prod_roots_of_monic hmon
  have hcoeffN : ∀ j, N (gK.coeff j) ≤ 1 := by
    intro j; rw [hprod]; exact coeff_prod_le _ hNroots j
  -- each coefficient satisfies c^2 ≡ c
  have hcoeff_frob : ∀ j, N ((gK.coeff j) ^ 2 - gK.coeff j) < 1 := by
    intro j
    have hmem : gK.coeff j ∈ A := by
      rw [hgK, coeff_map]; exact (g.coeff j).2
    obtain ⟨w, hw⟩ := res_F2 a α hα _ hmem (hcoeffN j)
    exact N_sq_sub_self _ w hw
  -- lift to O
  have hl : gK ∈ Polynomial.lifts O.subtype := by
    rw [lifts_iff_coeff_lifts]
    intro j; exact ⟨⟨gK.coeff j, hcoeffN j⟩, rfl⟩
  obtain ⟨gO, hgO⟩ := hl
  set gR := gO.map (Ideal.Quotient.mk mO)
  have hβN : N β = 1 := N_eq_one_of_pow β m hm0 hβ
  let β' : O := ⟨β, hβN.le⟩
  have heval : ∀ y : O, ((gO.eval y : O) : Kb) = gK.eval (y : Kb) := by
    intro y
    rw [← hgO, coe_mapRingHom, eval_map]
    exact (eval₂_hom O.subtype y).symm
  have hβroot : gK.eval β = 0 := by
    rw [hgK, eval_map, ← aeval_def]; exact minpoly.aeval A β
  have h1 : gR.eval (Ideal.Quotient.mk mO β') = 0 := by
    rw [eval_map, eval₂_hom]
    have : gO.eval β' = 0 := Subtype.ext (by rw [heval]; exact hβroot)
    rw [this, map_zero]
  have hfrob : gR.map (frobenius R 2) = gR := by
    ext j
    rw [coeff_map, frobenius_def]
    simp only [gR, coeff_map]
    rw [← map_pow, mk_eq_iff]
    have := hcoeff_frob j
    rw [← hgO, coe_mapRingHom, coeff_map] at this
    convert this using 3 <;> simp
  have h2 : gR.eval ((Ideal.Quotient.mk mO β') ^ 2) = 0 := by
    have e := map_frobenius_expand (p := 2) gR
    rw [map_expand, hfrob] at e
    have := congrArg (eval (Ideal.Quotient.mk mO β')) e
    rw [expand_eval, eval_pow, h1] at this
    simpa using this
  have hsmall : N (gK.eval (β ^ 2)) < 1 := by
    rw [← map_pow, eval_map, eval₂_hom, Ideal.Quotient.eq_zero_iff_mem,
      mem_mO, heval] at h2
    simpa using h2
  rw [hsplit.eval_eq_prod_roots_of_monic hmon, N_multiset_prod] at hsmall
  -- some root is close to β^2
  have hex : ∃ ρ ∈ gK.roots, N (β ^ 2 - ρ) < 1 := by
    by_contra hcon
    push_neg at hcon
    have : 1 ≤ ((gK.roots.map (fun ρ => β ^ 2 - ρ)).map N).prod := by
      rw [Multiset.map_map]
      apply one_le_mprod
      intro x hx
      obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.mp hx
      exact hcon ρ hρ
    linarith
  obtain ⟨ρ, hρ, hρN⟩ := hex
  have hρβ : ρ = β ^ 2 := by
    by_contra hne
    have hβ2 : β ^ 2 ≠ 0 := pow_ne_zero _ (by rintro rfl; rw [N_zero] at hβN; norm_num at hβN)
    set ω := ρ * (β ^ 2)⁻¹
    have hωm : ω ^ m = 1 := by
      rw [mul_pow, inv_pow, hroots ρ hρ, ← pow_mul, mul_comm 2 m, pow_mul, hβ, one_pow, inv_one, one_mul]
    have hω1 : ω ≠ 1 := by
      intro h; apply hne
      rw [← mul_inv_cancel₀ hβ2] at h
      exact mul_right_cancel₀ (inv_ne_zero hβ2) h
    apply N_one_sub_root m hm ω hωm hω1
    have : ω - 1 = -((β ^ 2 - ρ) * (β ^ 2)⁻¹) := by
      simp only [ω]
      rw [sub_mul, mul_inv_cancel₀ hβ2]; ring
    rw [this, N_neg, N_mul, N_inv _ hβ2, N_pow, hβN]
    simpa using hρN
  have hr : gK.IsRoot ρ := (mem_roots hgK0).mp hρ
  rw [hρβ] at hr
  rw [aeval_def, ← eval_map]
  exact hr


instance charZeroK : CharZero K := (eK : K →+* ℚ_[2]).charZero

instance charZeroKb : CharZero Kb := charZero_of_injective_algebraMap (algebraMap K Kb).injective

lemma exists_prim (n : ℕ) (hn : 0 < n) : ∃ ζ : Kb, IsPrimitiveRoot ζ n := by
  have : NeZero (n : Kb) := ⟨by exact_mod_cast hn.ne'⟩
  have hdeg : (cyclotomic n Kb).degree ≠ 0 := by
    rw [degree_cyclotomic]; exact_mod_cast (Nat.totient_pos.mpr hn).ne'
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (cyclotomic n Kb) hdeg
  exact ⟨ζ, (isRoot_cyclotomic_iff).mp hζ⟩

set_option maxHeartbeats 1000000 in
open IntermediateField in
/-- level lemma: zeta prim. root of order 2^(a+1) * o (o odd); u ≡ 1 mod 2^(a+1), u ≡ 2 mod o. -/
lemma level_root (a o : ℕ) (ho : Odd o) (ζ : Kb) (hζ : IsPrimitiveRoot ζ (2 ^ (a + 1) * o)) (u : ℕ)
    (hu1 : u ≡ 1 [MOD 2 ^ (a + 1)]) (hu2 : u ≡ 2 [MOD o]) : aeval (ζ ^ u) (minpoly K ζ) = 0 := by
  have ho0 : o ≠ 0 := by rintro rfl; exact Nat.not_odd_zero ho
  have hcop : Nat.Coprime (2 ^ (a + 1)) o := Nat.Coprime.pow_left _ ((Nat.coprime_two_left).mpr ho)
  have hpowL : ∀ i j : ℕ, i ≡ j [MOD 2 ^ (a + 1) * o] → ζ ^ i = ζ ^ j := fun i j h => by
    have key : ∀ k, ζ ^ k = ζ ^ (k % (2 ^ (a + 1) * o)) := fun k => by
      conv_lhs => rw [← Nat.mod_add_div k (2 ^ (a + 1) * o), pow_add, pow_mul, hζ.pow_eq_one,
        one_pow, mul_one]
    rw [key i, key j, h]
  obtain ⟨α, hαdef⟩ : ∃ α, α = ζ ^ o := ⟨_, rfl⟩
  obtain ⟨β, hβdef⟩ : ∃ β, β = ζ ^ (2 ^ (a + 1)) := ⟨_, rfl⟩
  have hα : IsPrimitiveRoot α (2 ^ (a + 1)) := by
    rw [hαdef]
    have := hζ.pow_of_dvd ho0 (dvd_mul_left o _)
    rwa [Nat.mul_div_cancel _ (Nat.pos_of_ne_zero ho0)] at this
  have hβ : β ^ o = 1 := by rw [hβdef, ← pow_mul, hζ.pow_eq_one]
  -- CRT exponents
  obtain ⟨e, he1, he2⟩ : ∃ e, e ≡ 1 [MOD 2 ^ (a + 1)] ∧ e ≡ 0 [MOD o] :=
    let c := Nat.chineseRemainder hcop 1 0; ⟨c, c.2.1, c.2.2⟩
  obtain ⟨e', he1', he2'⟩ : ∃ e, e ≡ 0 [MOD 2 ^ (a + 1)] ∧ e ≡ 1 [MOD o] :=
    let c := Nat.chineseRemainder hcop 0 1; ⟨c, c.2.1, c.2.2⟩
  obtain ⟨x, hx⟩ : o ∣ e := (Nat.modEq_zero_iff_dvd).mp he2
  obtain ⟨y, hy⟩ : 2 ^ (a + 1) ∣ e' := (Nat.modEq_zero_iff_dvd).mp he1'
  have hcrt : ∀ i j : ℕ, i ≡ j [MOD 2 ^ (a + 1)] → i ≡ j [MOD o] → i ≡ j [MOD 2 ^ (a + 1) * o] := fun i j h1 h2 =>
    (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
  have hαx : α ^ x = ζ ^ e := by rw [hαdef, ← pow_mul, hx]
  have hβy : β ^ y = ζ ^ e' := by rw [hβdef, ← pow_mul, hy]
  have hβ2y : (β ^ 2) ^ y = ζ ^ (e' * 2) := by
    rw [← pow_mul, mul_comm 2 y, pow_mul, hβy, ← pow_mul]
  have hζ1 : ζ = α ^ x * β ^ y := by
    rw [hαx, hβy, ← pow_add]
    conv_lhs => rw [← pow_one ζ]
    apply hpowL
    apply hcrt
    · exact (Nat.ModEq.add he1 he1').symm.trans (by simp [Nat.ModEq])
    · exact (Nat.ModEq.add he2 he2').symm.trans (by simp [Nat.ModEq])
  have hζu : ζ ^ u = α ^ x * (β ^ 2) ^ y := by
    rw [hαx, hβ2y, ← pow_add]
    apply hpowL
    apply hcrt
    · have : e + e' * 2 ≡ 1 + 0 * 2 [MOD 2 ^ (a + 1)] := Nat.ModEq.add he1 (Nat.ModEq.mul_right 2 he1')
      exact hu1.trans (by simpa using this.symm)
    · have : e + e' * 2 ≡ 0 + 1 * 2 [MOD o] := Nat.ModEq.add he2 (Nat.ModEq.mul_right 2 he2')
      exact hu2.trans (by simpa using this.symm)
  -- the A-homomorphism
  set A := K⟮α⟯
  have hβA : IsIntegral A β := Algebra.IsIntegral.isIntegral β
  let pb := IntermediateField.adjoin.powerBasis hβA
  have hroot : aeval (β ^ 2) (minpoly A pb.gen) = 0 := by
    rw [IntermediateField.adjoin.powerBasis_gen, minpoly_gen]
    exact frob_root a o ho α β hα hβ
  let φ := pb.lift (β ^ 2) hroot
  have hφβ : φ (AdjoinSimple.gen A β) = β ^ 2 := pb.lift_gen _ hroot
  -- zeta inside A⟮β⟯
  let αA : A⟮β⟯ := algebraMap A A⟮β⟯ ⟨α, mem_adjoin_simple_self K α⟩
  have hαA : (αA : Kb) = α := rfl
  have hφα : φ αA = α := by simp [αA, AlgHom.commutes]
  let ζA : A⟮β⟯ := αA ^ x * (AdjoinSimple.gen A β) ^ y
  have hζA : (ζA : Kb) = ζ := by simp [ζA, hαA, hζ1]
  have hφζ : φ ζA = ζ ^ u := by
    rw [hζu]; simp only [ζA, map_mul, map_pow, hφα, hφβ]
  -- conclude
  have : IsScalarTower K A⟮β⟯ Kb := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower K A A⟮β⟯ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let φK : A⟮β⟯ →ₐ[K] Kb := φ.restrictScalars K
  have h0 : aeval ζA (minpoly K ζ) = 0 := by
    apply (algebraMap A⟮β⟯ Kb).injective
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply, show algebraMap A⟮β⟯ Kb ζA = ζ from hζA]
    exact minpoly.aeval K ζ
  have := congrArg φK h0
  rw [← Polynomial.aeval_algHom_apply, map_zero] at this
  rw [← hφζ]; exact this


def oddProd (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, (2 * i + 1)

lemma oddProd_odd (n : ℕ) : Odd (oddProd n) := by
  unfold oddProd
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_range_succ]; exact ih.mul (by exact odd_two_mul_add_one n)

lemma oddProd_mono {i j : ℕ} (h : i ≤ j) : oddProd i ∣ oddProd j :=
  Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_subset_range.mpr h)

lemma dvd_oddProd (m : ℕ) (hm : Odd m) : m ∣ oddProd ((m + 1) / 2) := by
  obtain ⟨i, rfl⟩ := hm
  have : (2 * i + 1 + 1) / 2 = i + 1 := by omega
  rw [this, oddProd, Finset.prod_range_succ]
  exact dvd_mul_left _ _

def Lv (n : ℕ) : ℕ := 2 ^ (n + 1) * oddProd n

lemma Lv_pos (n : ℕ) : 0 < Lv n := Nat.mul_pos (by positivity) (oddProd_odd n).pos

lemma Lv_mono {i j : ℕ} (h : i ≤ j) : Lv i ∣ Lv j :=
  Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 (by omega)) (oddProd_mono h)

lemma cop (n : ℕ) : Nat.Coprime (2 ^ (n + 1)) (oddProd n) :=
  Nat.Coprime.pow_left _ ((Nat.coprime_two_left).mpr (oddProd_odd n))

def uu (n : ℕ) : ℕ := Nat.chineseRemainder (cop n) 1 2

lemma uu1 (n : ℕ) : uu n ≡ 1 [MOD 2 ^ (n + 1)] := (Nat.chineseRemainder (cop n) 1 2).2.1
lemma uu2 (n : ℕ) : uu n ≡ 2 [MOD oddProd n] := (Nat.chineseRemainder (cop n) 1 2).2.2

lemma pow_uu_eq {i j : ℕ} (h : i ≤ j) (ξ : Kb) (hξ : ξ ^ Lv i = 1) : ξ ^ uu j = ξ ^ uu i := by
  have hmod : uu j ≡ uu i [MOD Lv i] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul (cop i)).mp
    constructor
    · exact ((uu1 j).of_dvd (Nat.pow_dvd_pow 2 (by omega))).trans (uu1 i).symm
    · exact ((uu2 j).of_dvd (oddProd_mono h)).trans (uu2 i).symm
  have key : ∀ k, ξ ^ k = ξ ^ (k % Lv i) := fun k => by
    conv_lhs => rw [← Nat.mod_add_div k (Lv i), pow_add, pow_mul, hξ, one_pow, mul_one]
  rw [key (uu j), key (uu i), hmod]

noncomputable def zz (n : ℕ) : Kb := Classical.choose (exists_prim (Lv n) (Lv_pos n))
lemma zz_spec (n : ℕ) : IsPrimitiveRoot (zz n) (Lv n) := Classical.choose_spec (exists_prim (Lv n) (Lv_pos n))

open IntermediateField

lemma zz_int (n : ℕ) : IsIntegral K (zz n) := Algebra.IsIntegral.isIntegral _

noncomputable def tau (n : ℕ) : K⟮zz n⟯ →ₐ[K] Kb :=
  (adjoin.powerBasis (zz_int n)).lift (zz n ^ uu n) (by
    rw [adjoin.powerBasis_gen, minpoly_gen]
    exact level_root n (oddProd n) (oddProd_odd n) (zz n) (zz_spec n) (uu n) (uu1 n) (uu2 n))

lemma tau_gen (n : ℕ) : tau n (AdjoinSimple.gen K (zz n)) = zz n ^ uu n :=
  PowerBasis.lift_gen _ _ _

lemma mem_of_pow (n : ℕ) (ξ : Kb) (hξ : ξ ^ Lv n = 1) : ∃ k, zz n ^ k = ξ := by
  have : NeZero (Lv n) := ⟨(Lv_pos n).ne'⟩
  obtain ⟨k, -, hk⟩ := (zz_spec n).eq_pow_of_pow_eq_one hξ
  exact ⟨k, hk⟩

lemma mem_F (n : ℕ) (ξ : Kb) (hξ : ξ ^ Lv n = 1) : ξ ∈ K⟮zz n⟯ := by
  obtain ⟨k, rfl⟩ := mem_of_pow n ξ hξ
  exact pow_mem (mem_adjoin_simple_self K _) k

lemma tau_apply (n : ℕ) (ξ : Kb) (hξ : ξ ^ Lv n = 1) : (tau n ⟨ξ, mem_F n ξ hξ⟩ : Kb) = ξ ^ uu n := by
  obtain ⟨k, hk⟩ := mem_of_pow n ξ hξ
  have : (⟨ξ, mem_F n ξ hξ⟩ : K⟮zz n⟯) = (AdjoinSimple.gen K (zz n)) ^ k := by
    apply Subtype.ext; simp [hk]
  rw [this, map_pow, tau_gen, ← pow_mul, mul_comm, pow_mul, hk]

lemma F_mono : Monotone (fun n => K⟮zz n⟯) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [adjoin_simple_le_iff]
  apply mem_F
  obtain ⟨c, hc⟩ := Lv_mono (Nat.le_succ n)
  rw [hc, pow_mul, (zz_spec n).pow_eq_one, one_pow]

lemma F_le {i j : ℕ} (h : i ≤ j) : K⟮zz i⟯ ≤ K⟮zz j⟯ := F_mono h

lemma tau_le (i j : ℕ) (hij : i ≤ j) :
    (tau j).comp (IntermediateField.inclusion (F_le hij)) = tau i := by
  apply adjoin_algHom_ext
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  have hxi : zz i ^ Lv i = 1 := (zz_spec i).pow_eq_one
  have hxj : zz i ^ Lv j = 1 := by
    obtain ⟨c, hc⟩ := Lv_mono hij; rw [hc, pow_mul, hxi, one_pow]
  rw [AlgHom.comp_apply]
  have e1 : IntermediateField.inclusion (F_le hij) ⟨zz i, subset_adjoin K _ rfl⟩ = ⟨zz i, mem_F j _ hxj⟩ := rfl
  rw [e1, tau_apply j _ hxj, pow_uu_eq hij _ hxi]
  have e2 : (⟨zz i, subset_adjoin K _ rfl⟩ : K⟮zz i⟯) = AdjoinSimple.gen K (zz i) := rfl
  rw [e2, tau_gen]

lemma tau_compat (i j : ℕ) (h : (K⟮zz i⟯).toSubalgebra ≤ (K⟮zz j⟯).toSubalgebra) :
    tau i = (tau j).comp (Subalgebra.inclusion h) := by
  ext x
  have hi := le_max_left i j
  have hj := le_max_right i j
  have a1 := congrArg (fun f => f x) (tau_le i (max i j) hi)
  have a2 := congrArg (fun f => f (Subalgebra.inclusion h x)) (tau_le j (max i j) hj)
  simp only [AlgHom.comp_apply] at a1 a2
  rw [AlgHom.comp_apply, ← a1, ← a2]
  rfl

lemma F_dir : Directed (· ≤ ·) (fun n => (K⟮zz n⟯).toSubalgebra) :=
  (Monotone.directed_le (fun _ _ h => F_le h))

noncomputable def Fsup : IntermediateField K Kb := ⨆ n, K⟮zz n⟯

noncomputable def tauSup : Fsup →ₐ[K] Kb :=
  Subalgebra.iSupLift (fun n => (K⟮zz n⟯).toSubalgebra) F_dir tau tau_compat
    Fsup.toSubalgebra (toSubalgebra_iSup_of_directed (Monotone.directed_le (fun _ _ h => F_le h))).le

lemma le_Fsup (n : ℕ) : K⟮zz n⟯ ≤ Fsup := le_iSup (fun n => K⟮zz n⟯) n

lemma tauSup_apply (n : ℕ) (ξ : Kb) (hξ : ξ ^ Lv n = 1) :
    (tauSup ⟨ξ, le_Fsup n (mem_F n ξ hξ)⟩ : Kb) = ξ ^ uu n := by
  have := Subalgebra.iSupLift_inclusion (K := fun n => (K⟮zz n⟯).toSubalgebra) (dir := F_dir)
    (f := tau) (hf := tau_compat) (T := Fsup.toSubalgebra)
    (hT := (toSubalgebra_iSup_of_directed (Monotone.directed_le (fun _ _ h => F_le h))).le)
    (i := n) ⟨ξ, mem_F n ξ hξ⟩ (le_Fsup n)
  rw [← tau_apply n ξ hξ, ← this]
  rfl

lemma zz_int' (s : Kb) : IsIntegral K s := Algebra.IsIntegral.isIntegral s

set_option synthInstance.maxHeartbeats 400000 in
lemma exists_sigma0 : ∃ σ : Kb ≃ₐ[K] Kb, ∀ n (ξ : Kb), ξ ^ Lv n = 1 → σ ξ = ξ ^ uu n := by
  have hK' : ∀ s : Kb, IsIntegral K s ∧ ((minpoly K s).map (algebraMap K Kb)).Splits :=
    fun s => ⟨zz_int' s, IsAlgClosed.splits _⟩
  obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_of_splits hK' tauSup
  refine ⟨AlgEquiv.ofBijective φ (Algebra.IsAlgebraic.algHom_bijective φ), fun n ξ hξ => ?_⟩
  rw [AlgEquiv.ofBijective_apply, ← tauSup_apply n ξ hξ, ← hφ]
  rfl


lemma pow_congr_mod (ξ : Kb) (L : ℕ) (hξ : ξ ^ L = 1) (a b : ℕ) (h : a ≡ b [MOD L]) : ξ ^ a = ξ ^ b := by
  have key : ∀ k, ξ ^ k = ξ ^ (k % L) := fun k => by
    conv_lhs => rw [← Nat.mod_add_div k L, pow_add, pow_mul, hξ, one_pow, mul_one]
  rw [key a, key b, h]

lemma exists_sigma : ∃ σ : Kb ≃ₐ[K] Kb, (∀ m (ξ : Kb), Odd m → ξ ^ m = 1 → σ ξ = ξ ^ 2) ∧
    (∀ k (ξ : Kb), ξ ^ (2 ^ k) = 1 → σ ξ = ξ) := by
  obtain ⟨σ, hσ⟩ := exists_sigma0
  refine ⟨σ, fun m ξ hm hξ => ?_, fun k ξ hξ => ?_⟩
  · set n := (m + 1) / 2
    obtain ⟨c, hc⟩ := dvd_oddProd m hm
    have h1 : ξ ^ oddProd n = 1 := by rw [hc, pow_mul, hξ, one_pow]
    have h2 : ξ ^ Lv n = 1 := by rw [Lv, mul_comm, pow_mul, h1, one_pow]
    rw [hσ n ξ h2]
    exact pow_congr_mod ξ _ h1 _ _ (uu2 n)
  · have h1 : ξ ^ 2 ^ (k + 1) = 1 := by rw [pow_succ, pow_mul, hξ, one_pow]
    have h2 : ξ ^ Lv k = 1 := by rw [Lv, pow_mul, h1, one_pow]
    rw [hσ k ξ h2]
    exact (pow_congr_mod ξ _ h1 _ _ (uu1 k)).trans (pow_one ξ)

lemma N_sigma (σ : Kb ≃ₐ[K] Kb) (y : Kb) : N (σ y) = N y := (spectralNorm_eq_of_equiv σ y).symm

/-- the map W → R -/
noncomputable def psiO : W →+* O := (algebraMap W Kb).codRestrict O (fun w => N_algW w)
noncomputable def psi : W →+* R := (Ideal.Quotient.mk mO).comp psiO

lemma psi_frob (w : W) : psi w ^ 2 = psi w := by
  have e : psi w = Ideal.Quotient.mk mO ⟨algebraMap W Kb w, N_algW w⟩ := rfl
  rw [e, ← map_pow, mk_eq_iff]
  have h : algebraMap W Kb (w ^ 2 - w) = (algebraMap W Kb w) ^ 2 - algebraMap W Kb w := by simp
  have := W_frob w
  rw [← N_alg, ← IsScalarTower.algebraMap_apply W K Kb, h] at this
  simpa using this

lemma resid_periodic (x : Kb) (hx : N x ≤ 1) : ∃ r, 0 < r ∧ N (x ^ (2 ^ r) - x) < 1 := by
  classical
  obtain ⟨f, hf, hfx⟩ := integral_of_N_le_one x hx
  let x' : O := ⟨x, hx⟩
  set xb := Ideal.Quotient.mk mO x'
  set fb := f.map psi
  have hfb0 : fb ≠ 0 := (hf.map psi).ne_zero
  have hroot0 : fb.eval xb = 0 := by
    have h1 : (f.map psiO).eval x' = 0 := by
      apply Subtype.ext
      have : (((f.map psiO).eval x' : O) : Kb) = aeval x f := by
        rw [eval_map, aeval_def]
        exact hom_eval₂ f psiO O.subtype x'
      rw [this]; exact hfx
    rw [show fb = (f.map psiO).map (Ideal.Quotient.mk mO) by rw [Polynomial.map_map]; rfl]
    rw [eval_map, eval₂_hom, h1, map_zero]
  have hfix : fb.map (frobenius R 2) = fb := by
    ext j; rw [coeff_map, frobenius_def]; simp only [fb, coeff_map]; exact psi_frob _
  have hsq : ∀ y : R, fb.eval y = 0 → fb.eval (y ^ 2) = 0 := by
    intro y hy
    have e := map_frobenius_expand (p := 2) fb
    rw [map_expand, hfix] at e
    have := congrArg (eval y) e
    rw [expand_eval, eval_pow, hy] at this
    simpa using this
  have hall : ∀ i : ℕ, fb.eval (xb ^ (2 ^ i)) = 0 := by
    intro i
    induction i with
    | zero => simpa using hroot0
    | succ i ih => rw [pow_succ, pow_mul]; exact hsq _ ih
  let F : ℕ → fb.roots.toFinset := fun i => ⟨xb ^ (2 ^ i), by
    rw [Multiset.mem_toFinset, mem_roots hfb0]; exact hall i⟩
  obtain ⟨i, j, hij, hF⟩ := Finite.exists_ne_map_eq_of_infinite F
  have hFij : xb ^ (2 ^ i) = xb ^ (2 ^ j) := by have := congrArg Subtype.val hF; exact this
  -- wlog i < j
  have key : ∀ i j : ℕ, i < j → xb ^ (2 ^ i) = xb ^ (2 ^ j) → xb ^ (2 ^ (j - i)) = xb := by
    intro i j hlt h
    have hinj : Function.Injective (iterateFrobenius R 2 i) := (iterateFrobenius R 2 i).injective
    apply hinj
    rw [iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_add, Nat.sub_add_cancel hlt.le]
    exact h.symm
  obtain ⟨r, hr, hrx⟩ : ∃ r, 0 < r ∧ xb ^ (2 ^ r) = xb := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨j - i, by omega, key i j h hFij⟩
    · exact ⟨i - j, by omega, key j i h hFij.symm⟩
  refine ⟨r, hr, ?_⟩
  have : Ideal.Quotient.mk mO (x' ^ (2 ^ r)) = Ideal.Quotient.mk mO x' := by rw [map_pow]; exact hrx
  rw [mk_eq_iff] at this
  simpa [x'] using this


lemma exists_close_root (x : Kb) (M : ℕ) (hM : 0 < M) (h : N (x ^ M - 1) < 1) :
    ∃ ω : Kb, ω ^ M = 1 ∧ N (x - ω) < 1 := by
  classical
  set p : Kb[X] := X ^ M - 1
  have hmon : p.Monic := monic_X_pow_sub_C 1 hM.ne'
  have hsplit : p.Splits := IsAlgClosed.splits p
  have hev : p.eval x = x ^ M - 1 := by simp [p]
  rw [← hev, hsplit.eval_eq_prod_roots_of_monic hmon, N_multiset_prod] at h
  by_contra hcon
  push_neg at hcon
  have : 1 ≤ ((p.roots.map (fun ω => x - ω)).map N).prod := by
    rw [Multiset.map_map]
    apply one_le_mprod
    intro t ht
    obtain ⟨ω, hω, rfl⟩ := Multiset.mem_map.mp ht
    have hr : p.IsRoot ω := (mem_roots hmon.ne_zero).mp hω
    have hω1 : ω ^ M = 1 := by
      have := hr.eq_zero; simp only [p, eval_sub, eval_pow, eval_X, eval_one] at this
      exact sub_eq_zero.mp this
    exact hcon ω hω1
  linarith

lemma lift_root (x : Kb) (hx : N x ≤ 1) :
    N x < 1 ∨ ∃ M ω, Odd M ∧ ω ^ M = 1 ∧ N (x - ω) < 1 := by
  obtain ⟨r, hr, h⟩ := resid_periodic x hx
  by_cases hx1 : N x < 1
  · exact Or.inl hx1
  right
  have hN : N x = 1 := le_antisymm hx (not_lt.mp hx1)
  have h2r : 2 ≤ 2 ^ r := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have hodd : Odd (2 ^ r - 1) := by
    have : Even (2 ^ r) := (Nat.even_pow.mpr ⟨even_two, hr.ne'⟩)
    exact Nat.Even.sub_odd (by omega) this odd_one
  have hfac : x ^ (2 ^ r) - x = x * (x ^ (2 ^ r - 1) - 1) := by
    have : 2 ^ r = (2 ^ r - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  rw [hfac, N_mul, hN, one_mul] at h
  obtain ⟨ω, hω, hxω⟩ := exists_close_root x _ (by omega) h
  exact ⟨_, ω, hodd, hω, hxω⟩

lemma N_lt_of_terms (a b : Kb) (ha : N a < 1) (hb : N b < 1) : N (a + b) < 1 :=
  lt_of_le_of_lt (N_add a b) (max_lt ha hb)

lemma sigma_frob (σ : Kb ≃ₐ[K] Kb) (hσ : ∀ m (ξ : Kb), Odd m → ξ ^ m = 1 → σ ξ = ξ ^ 2)
    (x : Kb) (hx : N x ≤ 1) : N (σ x - x ^ 2) < 1 := by
  rcases lift_root x hx with h | ⟨M, ω, hM, hω, hxω⟩
  · rw [sub_eq_add_neg]
    apply N_lt_of_terms
    · rw [N_sigma]; exact h
    · rw [N_neg, N_pow]
      calc N x ^ 2 ≤ N x ^ 1 := pow_le_pow_of_le_one (N_nonneg x) hx (by norm_num)
        _ < 1 := by rw [pow_one]; exact h
  · set z := x - ω
    have hxz : x = ω + z := by simp [z]
    have hσω : σ ω = ω ^ 2 := hσ M ω hM hω
    have hNω : N ω = 1 := N_eq_one_of_pow ω M (by rintro rfl; exact Nat.not_odd_zero hM) hω
    have e : σ x - x ^ 2 = σ z + (-(2 * ω) * z + -(z * z)) := by
      rw [hxz, map_add, hσω]; ring
    rw [e]
    have hz : N z < 1 := hxω
    apply N_lt_of_terms
    · rw [N_sigma]; exact hz
    apply N_lt_of_terms
    · rw [N_mul, N_neg, N_mul, N_two, hNω]
      nlinarith [N_nonneg z]
    · rw [N_neg, N_mul]; nlinarith [N_nonneg z]

lemma frob_package : ∃ σ : Kb ≃ₐ[K] Kb,
    (∀ x : Kb, IsIntegral W x → ∃ m : ℕ, 0 < m ∧ ∃ y : Kb, IsIntegral W y ∧
      (σ x - x ^ 2) ^ m = (2 : Kb) * y) ∧
    (∀ (n : ℕ) (z : Kb), z ^ (2 ^ n) = 1 → σ z = z) := by
  obtain ⟨σ, hodd, h2⟩ := exists_sigma
  refine ⟨σ, fun x hx => ?_, h2⟩
  have ht := sigma_frob σ hodd x (N_le_one_of_integral x hx)
  set t := σ x - x ^ 2
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) ht
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, pow_zero] at hm; norm_num at hm
    · exact h
  refine ⟨m, hm0, t ^ m * 2⁻¹, integral_of_N_le_one _ ?_, ?_⟩
  · have h2 : (2 : Kb) ≠ 0 := two_ne_zero
    rw [N_mul, N_inv _ h2, N_two, N_pow]
    have : N t ^ m * (1 / 2)⁻¹ = N t ^ m * 2 := by norm_num
    rw [this]; linarith
  · field_simp


open OMA.S_mo_336218 WeierstrassCurve

lemma card_k0 : Nat.card k0 = 2 := by rw [Nat.card_congr ek0.toEquiv, Nat.card_zmod]

noncomputable def E0 : WeierstrassCurve W := ⟨1, -4, 0, -1, 0⟩

lemma E0_Δ : E0.Δ = 289 := by
  simp only [E0, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

lemma isUnit_289 : IsUnit (289 : W) := by
  have h : eW (289 : W) = (289 : ℤ_[2]) := map_ofNat _ 289
  have hu : IsUnit (289 : ℤ_[2]) := by
    rw [PadicInt.isUnit_iff]
    have := PadicInt.norm_natCast_eq_one_iff (p := 2) (n := 289)
    simpa using this.mpr (by norm_num)
  rw [← h] at hu
  exact (isUnit_map_iff eW _).mp hu

instance E0_ell : E0.IsElliptic := ⟨by rw [E0_Δ]; exact isUnit_289⟩

noncomputable abbrev E1 := E0.map (WittVector.constantCoeff (p := 2) (R := k0))

lemma E1_coeffs : E1.{u}.a₁ = 1 ∧ E1.{u}.a₂ = 0 ∧ E1.{u}.a₃ = 0 ∧ E1.{u}.a₄ = 1 ∧ E1.{u}.a₆ = 0 := by
  simp only [E1, E0, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_one, map_neg, map_zero, map_ofNat]
  decide

lemma E1_card : Nat.card E1.{u}.toAffine.Point = 4 := by
  obtain ⟨h1, h2, h3, h4, h6⟩ := E1_coeffs
  have hS : ∀ xy : k0.{u} × k0.{u}, E1.{u}.toAffine.Nonsingular xy.1 xy.2 ↔
      xy ∈ ({(0, 0), (1, 0), (1, 1)} : Finset (k0.{u} × k0.{u})) := by
    intro xy
    rw [Affine.nonsingular_iff', Affine.equation_iff']
    simp only [WeierstrassCurve.toAffine]
    rw [h1, h2, h3, h4, h6]
    revert xy; decide
  rw [Nat.card_congr (Affine.nonsingularPointEquiv E1.{u}.toAffine)]
  have e : WithZero {xy : k0.{u} × k0.{u} // E1.{u}.toAffine.Nonsingular xy.1 xy.2} ≃
      Option {xy : k0.{u} × k0.{u} // xy ∈ ({(0, 0), (1, 0), (1, 1)} : Finset (k0.{u} × k0.{u}))} :=
    Equiv.optionCongr (Equiv.subtypeEquivRight hS)
  refine (Nat.card_congr e).trans ?_
  rw [Nat.card_eq_fintype_card]
  rfl


noncomputable instance decKb : DecidableEq Kb := Classical.decEq _

noncomputable abbrev Ek := E0.baseChange Kb

lemma Ek_coeffs : Ek.{u}.a₁ = 1 ∧ Ek.{u}.a₂ = -4 ∧ Ek.{u}.a₃ = 0 ∧ Ek.{u}.a₄ = -1 ∧ Ek.{u}.a₆ = 0 := by
  simp only [Ek, E0, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_one, map_neg,
    map_zero, map_ofNat]
  simp

abbrev G := Ek.toAffine.Point

lemma two_ne : (2 : Kb) ≠ 0 := two_ne_zero
lemma four_ne : (4 : Kb) ≠ 0 := by norm_num

lemma ns_iff (x y : Kb) : Ek.toAffine.Nonsingular x y ↔ (y ^ 2 + x * y = x ^ 3 - 4 * x ^ 2 - x) ∧
    (y - (3 * x ^ 2 - 8 * x - 1) ≠ 0 ∨ 2 * y + x ≠ 0) := by
  obtain ⟨h1, h2, h3, h4, h6⟩ := Ek_coeffs
  rw [Affine.nonsingular_iff', Affine.equation_iff]
  simp only [WeierstrassCurve.toAffine]
  rw [h1, h2, h3, h4, h6]
  constructor
  · rintro ⟨he, hn⟩
    refine ⟨by linear_combination he, ?_⟩
    rcases hn with hn | hn
    · left; intro h; apply hn; linear_combination h
    · right; intro h; apply hn; linear_combination h
  · rintro ⟨he, hn⟩
    refine ⟨by linear_combination he, ?_⟩
    rcases hn with hn | hn
    · left; intro h; apply hn; linear_combination h
    · right; intro h; apply hn; linear_combination h

lemma ns1 : Ek.toAffine.Nonsingular 0 0 := (ns_iff 0 0).mpr ⟨by ring, Or.inl (by norm_num)⟩
lemma ns2 : Ek.toAffine.Nonsingular 4 (-2) := (ns_iff _ _).mpr ⟨by ring, Or.inl (by norm_num)⟩
lemma ns3 : Ek.toAffine.Nonsingular (-1/4) (1/8) := (ns_iff _ _).mpr ⟨by ring, Or.inl (by norm_num)⟩

noncomputable def P1 : G := .some _ _ ns1
noncomputable def P2 : G := .some _ _ ns2
noncomputable def P3 : G := .some _ _ ns3

lemma negY_eq (x y : Kb) : Ek.toAffine.negY x y = -y - x := by
  simp only [Affine.negY, WeierstrassCurve.toAffine]; rw [Ek_coeffs.1, Ek_coeffs.2.2.1]; ring

lemma two_tors (P : G) : 2 • P = 0 ↔ P = 0 ∨ P = P1 ∨ P = P2 ∨ P = P3 := by
  constructor
  · intro hP
    rcases P with _ | ⟨x, y, h⟩
    · left; rfl
    right
    rw [two_nsmul] at hP
    by_cases hy : y = Ek.toAffine.negY x y
    · rw [negY_eq] at hy
      have hy2 : 2 * y + x = 0 := by linear_combination hy
      have he := ((ns_iff x y).mp h).1
      have hx : x * (x - 4) * (4 * x + 1) = 0 := by linear_combination (-4) * he + (2 * y + x) * hy2
      have hyx : y = -x / 2 := by field_simp; linear_combination hy2
      rcases mul_eq_zero.mp hx with hx | hx
      · rcases mul_eq_zero.mp hx with hx | hx
        · left; subst hx; have : y = 0 := by rw [hyx]; ring
          subst this; rfl
        · right; left
          have hx4 : x = 4 := by linear_combination hx
          subst hx4; have : y = -2 := by rw [hyx]; ring
          subst this; rfl
      · right; right
        have hx4 : x = -1/4 := by linear_combination hx / 4
        subst hx4; have : y = 1/8 := by rw [hyx]; ring
        subst this; rfl
    · exfalso
      rw [Affine.Point.add_some (by rintro ⟨-, h'⟩; exact hy h')] at hP
      exact Affine.Point.some_ne_zero _ hP
  · have key : ∀ (x y : Kb) (h : Ek.toAffine.Nonsingular x y), y = Ek.toAffine.negY x y →
        2 • (Affine.Point.some x y h : G) = 0 := by
      intro x y h hy
      rw [two_nsmul]; exact Affine.Point.add_self_of_Y_eq hy
    rintro (rfl | rfl | rfl | rfl)
    · simp
    · exact key _ _ _ (by rw [negY_eq]; ring)
    · exact key _ _ _ (by rw [negY_eq]; ring)
    · exact key _ _ _ (by rw [negY_eq]; ring)


noncomputable abbrev G2 := torsionPoints G (2 ^ 1)

lemma mem_G2 (P : G) : P ∈ G2 ↔ P = 0 ∨ P = P1 ∨ P = P2 ∨ P = P3 := by
  show (2 ^ 1) • P = 0 ↔ _
  rw [pow_one]; exact two_tors P

lemma P_ne : (0 : G) ≠ P1 ∧ (0 : G) ≠ P2 ∧ (0 : G) ≠ P3 ∧ P1 ≠ P2 ∧ P1 ≠ P3 ∧ P2 ≠ P3 := by
  refine ⟨(Affine.Point.some_ne_zero _).symm, (Affine.Point.some_ne_zero _).symm,
    (Affine.Point.some_ne_zero _).symm, ?_, ?_, ?_⟩ <;>
  · intro h
    simp only [P1, P2, P3, Affine.Point.some.injEq] at h
    norm_num at h

noncomputable def enum : Fin 4 → G2 :=
  ![⟨0, (mem_G2 _).mpr (Or.inl rfl)⟩, ⟨P1, (mem_G2 _).mpr (Or.inr (Or.inl rfl))⟩,
    ⟨P2, (mem_G2 _).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩, ⟨P3, (mem_G2 _).mpr (Or.inr (Or.inr (Or.inr rfl)))⟩]

lemma enum_bij : Function.Bijective enum := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := P_ne
  constructor
  · intro i j hij
    have hv := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> simp [enum] at hv ⊢ <;> first | exact h01 hv | exact h02 hv | exact h03 hv | exact h12 hv | exact h13 hv | exact h23 hv | exact h01 hv.symm | exact h02 hv.symm | exact h03 hv.symm | exact h12 hv.symm | exact h13 hv.symm | exact h23 hv.symm
  · rintro ⟨P, hP⟩
    rcases (mem_G2 P).mp hP with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

lemma card_G2 : Nat.card G2 = 4 := by
  rw [← Nat.card_eq_of_bijective enum enum_bij]; simp

instance : Finite G2 := Nat.finite_of_card_ne_zero (by rw [card_G2]; norm_num)

instance fact21 : Fact (Nat.Prime (2 ^ 1)) := ⟨by norm_num⟩

noncomputable instance modG2 : Module (ZMod (2 ^ 1)) G2 :=
  AddCommGroup.zmodModule (fun P => Subtype.ext P.2)

noncomputable def bG : (Fin 2 → ZMod (2 ^ 1)) ≃+ G2.{u} := by
  have hfin : Module.finrank (ZMod (2 ^ 1)) G2.{u} = 2 := by
    have : Module.Finite (ZMod (2 ^ 1)) G2.{u} := Module.Finite.of_finite
    have : Fintype G2.{u} := Fintype.ofFinite _
    have h := Module.card_eq_pow_finrank (K := ZMod (2 ^ 1)) (V := G2.{u})
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, card_G2, Nat.card_zmod] at h
    have h' : (2 : ℕ) ^ 2 = 2 ^ Module.finrank (ZMod (2 ^ 1)) G2.{u} := by simpa using h
    exact (Nat.pow_right_injective (le_refl 2) h').symm
  have : Module.Finite (ZMod (2 ^ 1)) G2.{u} := Module.Finite.of_finite
  have hc : Module.finrank (ZMod (2 ^ 1)) (Fin 2 → ZMod (2 ^ 1)) = Module.finrank (ZMod (2 ^ 1)) G2.{u} := by
    rw [Module.finrank_fin_fun, hfin]
  exact (LinearEquiv.ofFinrankEq (Fin 2 → ZMod (2 ^ 1)) G2.{u} hc).toAddEquiv

lemma map_fix (σ : Kb ≃ₐ[K] Kb) (P : G) (hP : P ∈ G2) :
    Affine.Point.map (W' := E0.toAffine) σ.toAlgHom P = P := by
  rcases (mem_G2 P).mp hP with rfl | rfl | rfl | rfl
  · rfl
  all_goals
    simp only [P1, P2, P3, Affine.Point.map_some, Affine.Point.some.injEq]
    simp [map_ofNat, map_neg, map_div₀]


lemma trace_zero (σ : Kb ≃ₐ[K] Kb) (b : (Fin 2 → ZMod (2 ^ 1)) ≃+ G2) :
    torsionTrace (2 ^ 1) (Affine.Point.map (W' := E0.toAffine) σ.toAlgHom) b = 0 := by
  have hact : torsionAction (2 ^ 1) (Affine.Point.map (W' := E0.toAffine) σ.toAlgHom) =
      AddMonoidHom.id _ := by
    ext P; exact map_fix σ P.1 P.2
  unfold torsionTrace
  rw [hact]
  simp only [AddMonoidHom.id_apply, AddEquiv.symm_apply_apply]
  simp [Matrix.trace]
  decide

theorem disproof_of (σ : Kb.{u} ≃ₐ[K.{u}] Kb.{u}) (hF : IsArithmeticFrobenius (R := W.{u}) 2 (Nat.card k0.{u}) σ)
    (hC : FixesCyclotomicRoots 2 σ) : ¬ (type_of% @OMA.S_mo_336218.main.{u}) := by
  intro h
  have := h 2 k0.{u} E0.{u} σ hF hC 1 one_pos bG.{u}
  rw [trace_zero, E1_card, card_k0] at this
  revert this
  decide


open OMA.S_mo_336218 in
theorem disproof_final : ¬ (type_of% @OMA.S_mo_336218.main) := by
  obtain ⟨σ, hF, hC⟩ := frob_package
  apply disproof_of σ
  · intro x hx
    obtain ⟨m, hm, y, hy, h⟩ := hF x hx
    refine ⟨m, hm, y, hy, ?_⟩
    rw [card_k0]; push_cast; exact h
  · exact hC

end M336

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336218.main) := M336.disproof_final
