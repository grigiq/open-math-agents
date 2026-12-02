import OMAStatements.S_oeis_a261931

open OMA.S_oeis_a261931

theorem build_length (k : ℕ) : (build k).length = 2 * k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [build, step, ih]; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a261931.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h2 : 2 * (k + 1) / 2 = k + 1 := by omega
  have h3 : 2 * (k + 1) = (build k).length := by rw [build_length]; ring
  rw [a261931, h2, build, step]
  simp only [List.append_assoc]
  rw [h3, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
  rfl
