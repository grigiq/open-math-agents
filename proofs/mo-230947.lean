import OMAStatements.S_mo_230947

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_230947.main := by
  rintro ⟨e⟩
  let φ : TensorAlgebra ℤ ℤ →ₐ[ℤ] ℤ[X] :=
    TensorAlgebra.lift ℤ (LinearMap.toSpanSingleton ℤ ℤ[X] X)
  let ψ : ℤ[X] →ₐ[ℤ] TensorAlgebra ℤ ℤ := aeval (TensorAlgebra.ι ℤ (1 : ℤ))
  have hψφ : ψ.comp φ = AlgHom.id ℤ _ := by
    apply TensorAlgebra.hom_ext
    apply LinearMap.ext_ring
    simp [φ, ψ]
  have hunit : ∀ u : TensorAlgebra ℤ ℤ, IsUnit u → ∃ r : ℤ, u = (r : TensorAlgebra ℤ ℤ) := by
    intro u hu
    obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.mp (hu.map φ)
    refine ⟨r, ?_⟩
    have h1 : ψ (φ u) = u := by
      rw [← AlgHom.comp_apply, hψφ]; rfl
    rw [← h1, ← hr]
    simp [ψ]
  let x : AddMonoidAlgebra ℤ ℤ := AddMonoidAlgebra.single 1 1
  have hx : IsUnit x := by
    refine isUnit_iff_exists_inv.mpr ⟨AddMonoidAlgebra.single (-1) 1, ?_⟩
    rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]; rfl
  obtain ⟨r, hr⟩ := hunit _ (hx.map e.symm)
  have h2 : x = (r : AddMonoidAlgebra ℤ ℤ) := by
    rw [← map_intCast e r, ← hr]; simp
  have h3 := congrArg (fun f : AddMonoidAlgebra ℤ ℤ => f.coeff 1) h2
  rw [AddMonoidAlgebra.intCast_def] at h3
  simp only [x, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at h3
  norm_num at h3
