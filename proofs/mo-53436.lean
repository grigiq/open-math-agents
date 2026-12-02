import OMAStatements.S_mo_53436
import Mathlib

namespace OMA.P_mo53436

open Filter
open scoped Topology

lemma lower_card (a b : ℕ → ℝ) (σ : Equiv.Perm ℕ) (A B : ℝ → ℕ) (L : ℝ) (hL : 0 < L)
    (ha : StrictMono a) (hb : StrictMono b)
    (hA : ∀ L i, a i < L ↔ i < A L) (hB : ∀ L i, b i < L ↔ i < B L) :
    (OMA.S_mo_53436.hits σ (min (A (L / 2)) (B (L / 2)))).card ≤
      OMA.S_mo_53436.sumCount a b σ A L := by
  classical
  unfold OMA.S_mo_53436.sumCount OMA.S_mo_53436.hits
  apply Finset.card_le_card_of_injOn (fun i => a i + b (σ i))
  · intro i hi
    simp only [Finset.coe_filter, Finset.mem_range, lt_min_iff, Set.mem_ofPred_eq] at hi
    obtain ⟨⟨h1, h2⟩, h3⟩ := hi
    have e1 := (hA (L / 2) i).mpr h1
    have e2 := (hB (L / 2) i).mpr h2
    simp only [Finset.coe_image, Finset.coe_filter, Finset.mem_range]
    refine ⟨i, ⟨(hA L i).mp (by linarith), ?_⟩, rfl⟩
    rw [h3]; linarith
  · intro i hi j hj hij
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj
    simp only at hij
    rw [hi.2, hj.2] at hij
    exact (ha.add hb).injective hij

lemma upper_card (a b : ℕ → ℝ) (σ : Equiv.Perm ℕ) (A : ℝ → ℕ) (L : ℝ) :
    OMA.S_mo_53436.sumCount a b σ A L ≤ A L := by
  classical
  unfold OMA.S_mo_53436.sumCount
  exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp))

end OMA.P_mo53436

open Filter in
theorem OMA.solution : type_of% @OMA.S_mo_53436.main := by
  intro a b σ A B α hα ha hb _ _ hA hB hAt hBt hd
  obtain ⟨d, hd0, hd⟩ := hd
  have h2 : Tendsto (fun L : ℝ => L / 2) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  have hA2 := hAt.comp h2
  have hB2 := hBt.comp h2
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd0
  have h2a : 0 < (2 : ℝ) ^ α := by positivity
  refine ⟨1 / (2 * 2 ^ α * d), 2, by positivity, by norm_num, ?_⟩
  filter_upwards [(tendsto_order.1 hA2).1 (1 / 2) (by norm_num),
    (tendsto_order.1 hB2).1 (1 / 2) (by norm_num),
    (tendsto_order.1 hAt).2 2 (by norm_num), eventually_gt_atTop (0 : ℝ)] with L e1 e2 e3 hL
  simp only [Function.comp] at e1 e2
  have hP : 0 < L ^ α := Real.rpow_pos_of_pos hL α
  have hQ : (L / 2) ^ α = L ^ α / 2 ^ α := Real.div_rpow hL.le (by norm_num) α
  have hQ0 : 0 < (L / 2) ^ α := by positivity
  have hu : (OMA.S_mo_53436.sumCount a b σ A L : ℝ) ≤ A L := by
    exact_mod_cast OMA.P_mo53436.upper_card a b σ A L
  constructor
  · set m := min (A (L / 2)) (B (L / 2)) with hm
    have hc := OMA.P_mo53436.lower_card a b σ A B L hL ha hb hA hB
    have hdm := hd m
    have hmA : (1 / 2) * (L / 2) ^ α < (A (L / 2) : ℝ) := by
      rw [lt_div_iff₀ hQ0] at e1; linarith
    have hmB : (1 / 2) * (L / 2) ^ α < (B (L / 2) : ℝ) := by
      rw [lt_div_iff₀ hQ0] at e2; linarith
    have hmR : (1 / 2) * (L / 2) ^ α < (m : ℝ) := by
      rw [hm, Nat.cast_min]; exact lt_min hmA hmB
    have hdR : (m : ℝ) ≤ d * ((OMA.S_mo_53436.hits σ m).card : ℝ) := by exact_mod_cast hdm
    have hcR : ((OMA.S_mo_53436.hits σ m).card : ℝ) ≤ OMA.S_mo_53436.sumCount a b σ A L := by
      exact_mod_cast hc
    rw [hQ] at hmR
    have key : L ^ α / 2 ^ α < 2 * (d * (OMA.S_mo_53436.sumCount a b σ A L : ℝ)) := by
      nlinarith [mul_le_mul_of_nonneg_left hcR hdpos.le]
    rw [div_lt_iff₀ h2a] at key
    rw [show 1 / (2 * 2 ^ α * (d : ℝ)) * L ^ α = L ^ α / (2 * 2 ^ α * d) by ring,
      div_le_iff₀ (by positivity)]
    linarith
  · rw [div_lt_iff₀ hP] at e3
    linarith
