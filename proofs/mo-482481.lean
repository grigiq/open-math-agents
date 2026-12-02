import OMAStatements.S_mo_482481

-- Problem: Relationship between characteristic polynomials of a matrix and its adjoint representation
-- Proof: the characteristic matrix of ad_A in the matrix-unit basis is a block matrix with commuting
-- blocks (scalars and X + A^T), so Silvester's theorem Matrix.det_det turns its determinant into
-- det (charpoly A evaluated at X + A^T) = prod_i det ((X - ev i) + A^T) = prod_i prod_j (X - (ev i - ev j)).

namespace OMA.M482481
open Polynomial

/-- The matrix of `ad_B` in the standard basis of matrix units. -/
def adMat {R : Type} [CommRing R] (n : ℕ) (B : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) R :=
  Matrix.of fun p q => (if p.2 = q.2 then B p.1 q.1 else 0) - (if p.1 = q.1 then B q.2 p.2 else 0)

theorem det_shift {K : Type} [Field K] (n : ℕ) (B : Matrix (Fin n) (Fin n) K) (ev : Fin n → K)
    (hB : B.charpoly = ∏ j, (X - C (ev j))) (q : K[X]) :
    (Matrix.scalar (Fin n) q + B.transpose.map C).det = ∏ j, (q + C (ev j)) := by
  set φ : K[X] →+* K[X] := Polynomial.eval₂RingHom C (-q) with hφ
  have h1 : φ B.transpose.charpoly = ∏ j, (-q - C (ev j)) := by
    rw [Matrix.charpoly_transpose, hB, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [φ]
  have h2 : φ.mapMatrix B.transpose.charmatrix = -(Matrix.scalar (Fin n) q + B.transpose.map C) := by
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j
    · subst hij; simp [φ]; ring
    · simp [φ, Matrix.charmatrix_apply, Matrix.diagonal_apply_ne _ (Ne.symm hij), hij]
  have h3 : φ B.transpose.charpoly = (-1) ^ n * (Matrix.scalar (Fin n) q + B.transpose.map C).det := by
    rw [Matrix.charpoly, RingHom.map_det, h2, Matrix.det_neg, Fintype.card_fin]
  have h4 : (Matrix.scalar (Fin n) q + B.transpose.map C).det = (-1) ^ n * ∏ j, (-q - C (ev j)) := by
    rw [← h1, h3, ← mul_assoc, ← mul_pow]; simp
  rw [h4]
  have : ((-1 : K[X]) ^ n) = ∏ _j : Fin n, (-1 : K[X]) := by simp
  rw [this, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  ring

theorem core {K : Type} [Field K] (n : ℕ) (B : Matrix (Fin n) (Fin n) K) (ev : Fin n → K)
    (hB : B.charpoly = ∏ j, (X - C (ev j))) :
    (adMat n B).charpoly = ∏ i, ∏ j, (X - C (ev i - ev j)) := by
  set Z : Matrix (Fin n) (Fin n) K[X] := Matrix.scalar (Fin n) X + B.transpose.map C with hZ
  have hcomm : ∀ a : K[X], Commute ((Matrix.scalar (Fin n)) a) Z :=
    fun a => Matrix.scalar_commute a (fun _ => Commute.all _ _) Z
  set f : K[X][X] →+* Matrix (Fin n) (Fin n) K[X] :=
    Polynomial.eval₂RingHom' (Matrix.scalar (Fin n)) Z hcomm with hf
  set M : Matrix (Fin n) (Fin n) K[X][X] := (B.map C).charmatrix with hM
  have hchar : (adMat n B).charmatrix = Matrix.comp _ _ _ _ _ (M.map f) := by
    refine Matrix.ext fun ⟨i, a⟩ ⟨k, b⟩ => ?_
    simp only [Matrix.comp_apply, Matrix.map_apply, hM, Matrix.charmatrix_apply, map_sub, hf,
      Polynomial.eval₂RingHom'_apply, adMat, Matrix.of_apply]
    by_cases hik : i = k <;> by_cases hab : a = b
    · subst hik; subst hab; simp [hZ]; ring
    · subst hik; simp [hZ, hab]
    · subst hab; simp [hZ, hik]
    · simp [hZ, hik, hab]
  have hMdet : M.det = ∏ i, (X - C (C (ev i))) := by
    rw [hM, ← Matrix.charpoly, Matrix.charpoly_map, hB, Polynomial.map_prod]
    simp
  set g : K[X][X] →* K[X] := Matrix.detMonoidHom.comp f.toMonoidHom with hg
  have hg' : ∀ P, (f P).det = g P := fun P => rfl
  rw [Matrix.charpoly, hchar, ← Matrix.det_det, hMdet, hg', map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have : f (X - C (C (ev i))) = Matrix.scalar (Fin n) (X - C (ev i)) + B.transpose.map C := by
    simp only [hf, Polynomial.eval₂RingHom'_apply, Polynomial.eval₂_X,
      Polynomial.eval₂_C, hZ, map_sub]
    abel
  rw [← hg', this, det_shift n B ev hB]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [C_sub]; ring

theorem repr_std {R : Type} [CommRing R] (n : ℕ) (M : Matrix (Fin n) (Fin n) R)
    (p : Fin n × Fin n) : (Matrix.stdBasis R (Fin n) (Fin n)).repr M p = M p.1 p.2 :=
  Module.Basis.repr_apply_eq (Matrix.stdBasis R (Fin n) (Fin n)) (fun M p => M p.1 p.2)
    (fun _ => congrFun rfl) (fun _ => congrFun rfl) (congrFun rfl) M p

theorem main' : type_of% @OMA.S_mo_482481.main := by
  intro F K _ _ _ n A ev h
  have hmat : LinearMap.toMatrix (Matrix.stdBasis F (Fin n) (Fin n))
      (Matrix.stdBasis F (Fin n) (Fin n)) (LinearMap.mulLeft F A - LinearMap.mulRight F A) =
      adMat n A := by
    refine Matrix.ext fun ⟨i, a⟩ ⟨k, b⟩ => ?_
    rw [LinearMap.toMatrix_apply, Matrix.stdBasis_eq_single, repr_std]
    simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      Matrix.sub_apply, Matrix.mul_apply, Matrix.single_apply, adMat, Matrix.of_apply]
    by_cases hab : a = b <;> by_cases hik : i = k
    · subst hab; subst hik; simp
    · subst hab; simp [hik, Ne.symm hik]
    · subst hik; simp [hab, Ne.symm hab]
    · simp [hab, hik, Ne.symm hab, Ne.symm hik]
  have hmap : (adMat n A).map (algebraMap F K) = adMat n (A.map (algebraMap F K)) := by
    refine Matrix.ext fun ⟨i, a⟩ ⟨k, b⟩ => ?_
    simp only [adMat, Matrix.map_apply, Matrix.of_apply, map_sub]
    split_ifs <;> simp
  rw [← LinearMap.charpoly_toMatrix _ (Matrix.stdBasis F (Fin n) (Fin n)), hmat,
    ← Matrix.charpoly_map, hmap]
  exact core n _ ev (by rw [Matrix.charpoly_map]; exact h)

end OMA.M482481

theorem OMA.solution : type_of% @OMA.S_mo_482481.main := OMA.M482481.main'
