import OMAStatements.S_oeis_a306746
import Mathlib

namespace OMA.P_a306746

open OMA.S_oeis_a306746

lemma no_two (m : ℕ) (P : Finset ℕ) (hP : IsGoldbugSet m P) (hc : P.card = 2) : False := by
  obtain ⟨hpr, hfac, hne, hlo, hhi⟩ := hP
  set q := P.max' hne with hqdef
  have hqP : q ∈ P := P.max'_mem hne
  obtain ⟨p, hpP, hpq⟩ := Finset.exists_mem_ne (by omega : 1 < P.card) q
  have hsub : ({p, q} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hpP
    · exact hqP
  have hEq : ({p, q} : Finset ℕ) = P :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hc, Finset.card_pair hpq])
  have hall : ∀ r ∈ P, r = p ∨ r = q := by
    intro r hr
    rw [← hEq] at hr
    simpa using hr
  have hlt : ∀ x ∈ P, x < m := fun x hx => lt_of_le_of_lt (P.le_max' x hx) hhi
  have hpm : p < m := hlt p hpP
  have hp2 : 2 ≤ p := (hpr p hpP).1.two_le
  have hq2 : 2 ≤ q := (hpr q hqP).1.two_le
  have hprod : (∏ x ∈ P, (2 * m - x)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro x hx
    have := hlt x hx
    omega
  have hNdvd : (2 * m - p) ∣ ∏ x ∈ P, (2 * m - x) := Finset.dvd_prod_of_mem _ hpP
  -- every prime factor of a divisor of 2m - p is q
  have hfq : ∀ t, t ∣ 2 * m - p → t ≠ 1 → q ∣ t := by
    intro t ht ht1
    obtain ⟨r, hr, hrt⟩ := Nat.exists_prime_and_dvd ht1
    have hrN : r ∣ 2 * m - p := hrt.trans ht
    have hrP : r ∈ P := hfac (Nat.mem_primeFactors.mpr ⟨hr, hrN.trans hNdvd, hprod⟩)
    rcases hall r hrP with rfl | rfl
    · exfalso
      apply (hpr r hpP).2
      have : r ∣ (2 * m - r) + r := dvd_add hrN dvd_rfl
      rwa [Nat.sub_add_cancel (by omega)] at this
    · exact hrt
  have hN1 : 2 * m - p ≠ 1 := by omega
  obtain ⟨t, ht⟩ := hfq _ dvd_rfl hN1
  have ht1 : t ≠ 1 := by
    intro h
    rw [h, mul_one] at ht
    omega
  have htd : t ∣ 2 * m - p := ⟨q, by rw [ht, mul_comm]⟩
  obtain ⟨s, hs⟩ := hfq t htd ht1
  have hNpos : 0 < 2 * m - p := by omega
  have hqq : q * q ≤ 2 * m - p := by
    have : q * q ∣ 2 * m - p := ⟨s, by rw [ht, hs, mul_assoc]⟩
    exact Nat.le_of_dvd hNpos this
  have h4 : q * q + p ≤ 2 * m := by omega
  have hq3 : q ≤ 3 := by nlinarith
  interval_cases q <;> omega

end OMA.P_a306746

theorem OMA.solution : type_of% @OMA.S_oeis_a306746.main := by
  intro m ⟨⟨P, hP, hc⟩, _⟩
  exact OMA.P_a306746.no_two m P hP hc
