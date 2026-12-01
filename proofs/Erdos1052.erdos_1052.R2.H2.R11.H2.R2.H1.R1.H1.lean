import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R2_H1_R1

-- Step Erdos1052.erdos_1052.R2.H2.R11.H2.R2.H1.R1.H1
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R2_H1_R1.H1 := by
  intro a p hp hdvd h8
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h7 : p % 8 = 7 := by omega
  have hz : ((2:ZMod p))^a = -1 := by
    have : ((2^a+1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
    push_cast at this
    exact eq_neg_of_add_eq_zero_left this
  obtain ⟨y, hy⟩ := (ZMod.exists_sq_eq_two_iff hp2).2 (Or.inr h7)
  have hsq : IsSquare (-1 : ZMod p) := ⟨y^a, by rw [← hz, hy]; ring⟩
  have := (ZMod.exists_sq_eq_neg_one_iff (p := p)).1 hsq
  omega
