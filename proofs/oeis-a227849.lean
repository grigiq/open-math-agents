import OMAStatements.S_oeis_a227849

open OMA.S_oeis_a227849

theorem OMA.solution : type_of% @OMA.S_oeis_a227849.main := by
  intro n
  unfold a
  generalize 3 * n ^ 2 = m
  split_ifs <;> omega
