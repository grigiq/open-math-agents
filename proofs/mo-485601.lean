import OMAStatements.S_mo_485601
import Mathlib

-- Problem: Hodge decomposition for a finite-dimensional complex (MathOverflow 485601)
-- Upstream: formal-conjectures statements/mo-485601.lean (declaration OMA.S_mo_485601.main)
-- Credit: @grigiq (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_485601.main := by
  intro V _ _ _ d hdd δ L
  have dd : ∀ x, d (d x) = 0 := fun x => LinearMap.congr_fun hdd x
  have harm : ∀ h, L h = 0 → d h = 0 ∧ δ h = 0 := by
    intro h hL
    have e : inner ℝ (L h) h = inner ℝ (δ h) (δ h) + inner ℝ (d h) (d h) := by
      simp only [L, LinearMap.add_apply, LinearMap.comp_apply, inner_add_left]
      rw [← LinearMap.adjoint_inner_right d (δ h) h, LinearMap.adjoint_inner_left d h (d h)]
    rw [hL, inner_zero_left] at e
    have h1 := real_inner_self_nonneg (x := δ h)
    have h2 := real_inner_self_nonneg (x := d h)
    constructor
    · exact (inner_self_eq_zero (𝕜 := ℝ)).mp (by linarith)
    · exact (inner_self_eq_zero (𝕜 := ℝ)).mp (by linarith)
  have kerδ : ∀ h, δ h = 0 ↔ h ∈ (LinearMap.range d).orthogonal := by
    intro h
    rw [Submodule.mem_orthogonal]
    constructor
    · rintro hh _ ⟨y, rfl⟩
      rw [← LinearMap.adjoint_inner_right]; simp [δ] at hh; simp [hh]
    · intro hh
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      rw [LinearMap.adjoint_inner_right]
      exact hh _ ⟨_, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp [L, dd]
  · intro z hz
    simp [L, hz]
  · intro z hz
    set K := LinearMap.range d
    obtain ⟨y, hy⟩ : (K.orthogonalProjectionOnto z : V) ∈ K := Submodule.coe_mem _
    have hδ1 : δ (z - d y) = 0 := by
      rw [kerδ, hy]
      exact Submodule.sub_starProjection_mem_orthogonal z
    refine ⟨z - d y, ⟨?_, y, by abel⟩, ?_⟩
    · have hd : d (z - d y) = 0 := by simp [hz, dd]
      simp [L, hd, hδ1]
    · rintro h ⟨hL, y', rfl⟩
      obtain ⟨hd, hδ⟩ := harm h hL
      have hw : δ (d y' - d y) = 0 := by
        have : d y' - d y = (h + d y' - d y) - h := by abel
        rw [this, map_sub, hδ1, hδ, sub_zero]
      rw [kerδ] at hw
      have h0 : d y' - d y = 0 :=
        (inner_self_eq_zero (𝕜 := ℝ)).mp
          ((Submodule.mem_orthogonal _ _).mp hw _ ⟨y' - y, map_sub d y' y⟩)
      rw [add_sub_assoc, h0, add_zero]
