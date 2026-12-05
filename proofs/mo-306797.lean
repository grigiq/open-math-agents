import OMAStatements.S_mo_306797
import Mathlib

open OMA.S_mo_306797 CongruenceSubgroup UpperHalfPlane

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306797.main) := by
  intro h
  apply h 1 0 one_pos
  refine ⟨1, fun n => if n = 0 then 1 else 0, ?_, ?_, ?_⟩
  · intro h1
    have h2 := congrArg (fun f : ModularForm (Gamma1 1) 0 => f UpperHalfPlane.I) h1
    simp [ModularForm.one_coe_eq_one] at h2
  · intro n
    rw [ModularForm.one_coe_eq_one, qExpansion_one, PowerSeries.coeff_one]
    by_cases hn : n = 0 <;> simp [hn]
  · refine ⟨2, fun p hp _ => ?_⟩
    have : p ≠ 0 := by omega
    simp [this]
