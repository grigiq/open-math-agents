import OMAReductions.R_oeis_a078173_R1

-- Step oeis-a078173.R1.H2: hypothesis H2 of reduction oeis-a078173.R1

open OMA.S_oeis_a078173

theorem OMA.solution : OMA.R_oeis_a078173_R1.H2 := by
  unfold OMA.R_oeis_a078173_R1.H2
  intro n hn
  refine ⟨⟨1, 2 * n + 1, by omega, by omega, by omega, by ring⟩, ?_⟩
  rintro s ⟨r, t, hr, hrs, hst, h⟩
  by_contra hc
  push Not at hc
  rcases Nat.lt_or_ge r 2 with hr2 | hr2
  · obtain rfl : r = 1 := by omega
    have e : ((s : ℤ) - n) * ((t : ℤ) - n) = n * n + n := by
      have : (s : ℤ) * t = n * (1 + s + t) := by exact_mod_cast (by simpa using h)
      nlinarith
    have hs : (n : ℤ) + 1 ≤ (s : ℤ) - n := by omega
    have ht : (n : ℤ) + 1 ≤ (t : ℤ) - n := by omega
    nlinarith [mul_le_mul hs ht (by omega) (by omega)]
  · have a : n * (r + s + t) ≤ n * (3 * t) := Nat.mul_le_mul_left n (by omega)
    have b : 2 * (2 * n + 1) * t ≤ r * s * t := Nat.mul_le_mul_right t (Nat.mul_le_mul hr2 hc)
    nlinarith
