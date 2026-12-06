import OMAStatements.S_mo_303716
import Mathlib

-- Problem: Is Videla's solution of Hilbert's tenth problem for rational functions over field of characteristic 2 wrong?
-- Upstream: formal-conjectures statements/mo-303716.lean:0 (declaration OMA.S_mo_303716.main)
-- Credit: @grigiq (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_303716.main := by
  intro hall
  have hne0 : ∀ p : (ZMod 2)[X], p.eval 0 ≠ 0 → (algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) p) ≠ 0 := by
    intro p hp h
    rw [map_eq_zero_iff _ (IsFractionRing.injective (ZMod 2)[X] (RatFunc (ZMod 2)))] at h
    exact hp (by rw [h]; simp)
  have : CharP (RatFunc (ZMod 2)) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (RatFunc (ZMod 2))).injective 2
  have h2 : (2 : RatFunc (ZMod 2)) = 0 := by exact_mod_cast CharP.cast_eq_zero (RatFunc (ZMod 2)) 2
  have h3 : (3 : RatFunc (ZMod 2)) = 1 := by linear_combination h2
  have h4 : (4 : RatFunc (ZMod 2)) = 0 := by linear_combination 2 * h2
  have h5 : (5 : RatFunc (ZMod 2)) = 1 := by linear_combination 2 * h2
  have h6 : (6 : RatFunc (ZMod 2)) = 0 := by linear_combination 3 * h2
  have h7 : (7 : RatFunc (ZMod 2)) = 1 := by linear_combination 3 * h2
  have h8 : (8 : RatFunc (ZMod 2)) = 0 := by linear_combination 4 * h2
  have h9 : (9 : RatFunc (ZMod 2)) = 1 := by linear_combination 4 * h2
  have h10 : (10 : RatFunc (ZMod 2)) = 0 := by linear_combination 5 * h2
  have h11 : (11 : RatFunc (ZMod 2)) = 1 := by linear_combination 5 * h2
  have h12 : (12 : RatFunc (ZMod 2)) = 0 := by linear_combination 6 * h2
  set T : RatFunc (ZMod 2) := RatFunc.X with hT
  have hT0 : T ≠ 0 := RatFunc.X_ne_zero
  have hD1 : (1 + T^4 + T^6 : RatFunc (ZMod 2)) ≠ 0 := by
    have := hne0 (1 + X^4 + X^6) (by simp)
    simpa [hT, RatFunc.algebraMap_X] using this
  have hD2 : (1 + T^2 + T^6 : RatFunc (ZMod 2)) ≠ 0 := by
    have := hne0 (1 + X^2 + X^6) (by simp)
    simpa [hT, RatFunc.algebraMap_X] using this
  have hD3 : (1 + T^8 + T^12 : RatFunc (ZMod 2)) ≠ 0 := by
    have := hne0 (1 + X^8 + X^12) (by simp)
    simpa [hT, RatFunc.algebraMap_X] using this
  have hD4 : (1 + T^4 + T^12 : RatFunc (ZMod 2)) ≠ 0 := by
    have := hne0 (1 + X^4 + X^12) (by simp)
    simpa [hT, RatFunc.algebraMap_X] using this
  have hD5 : (1 + T + T^3 : RatFunc (ZMod 2)) ≠ 0 := by
    have := hne0 (1 + X + X^3) (by simp)
    simpa [hT, RatFunc.algebraMap_X] using this
  have hD6 : (1 + T^2 + T^3 : RatFunc (ZMod 2)) ≠ 0 := by
    have := hne0 (1 + X^2 + X^3) (by simp)
    simpa [hT, RatFunc.algebraMap_X] using this
  have key := (hall (ZMod 2) ((T^2 * (1 + T^4 + T^12)) / (1 + T^8 + T^12))).2
    ⟨(T + T^5 + T^6 + T^7) / (1 + T^4 + T^6), (1 + T + T^2 + T^6) / (T * (1 + T^2 + T^6)),
      T^3 / (1 + T^2 + T^3), 1 / (1 + T + T^3), ?_, ?_, ?_, ?_⟩
  rotate_left
  · simp only [← hT]
    field_simp
    ring_nf
    simp only [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, mul_zero, add_zero, mul_one, zero_add]
  · simp only [← hT]
    field_simp
    ring_nf
    simp only [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, mul_zero, add_zero, mul_one, zero_add]
  · simp only [← hT]
    field_simp
    ring_nf
    simp only [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, mul_zero, add_zero, mul_one, zero_add]
  · simp only [← hT]
    field_simp
    ring_nf
    simp only [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, mul_zero, add_zero, mul_one, zero_add]
  obtain ⟨n, hn, h⟩ := key
  rw [div_eq_iff hD3] at h
  have hp : X^2 * (1 + X^4 + X^12 : (ZMod 2)[X]) = X^(2^n) * (1 + X^8 + X^12) := by
    apply IsFractionRing.injective (ZMod 2)[X] (RatFunc (ZMod 2))
    simp only [map_mul, map_pow, map_add, map_one, RatFunc.algebraMap_X]
    exact h
  have hc := congrArg (fun p => Polynomial.coeff p 6) hp
  simp only [coeff_X_pow_mul', coeff_add, coeff_one, coeff_X_pow] at hc
  rcases n with _ | _ | _ | n
  · omega
  · simp at hc
  · simp at hc
  · have : ¬ (2 ^ (n + 3) ≤ 6) := by
      have : 2 ^ (n + 3) = 8 * 2 ^ n := by ring
      have := Nat.one_le_two_pow (n := n)
      omega
    simp [this] at hc
