import OMAStatements.S_mo_70357

-- Problem: Lower bounding the maximum size of sets in a set family with union promise
-- Upstream: formal-conjectures statements/mo-70357.lean:0 (declaration OMA.S_mo_70357.main)
-- Credit: @grigiq (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P_mo70357

open Finset

lemma build (n m k s : ℕ) (hn : 0 < n) (hm : 0 < m) (hk : k ≤ m) (C : Finset (Fin n))
    (h : C.card * k ≤ m * s) : ∃ S : Fin m → Finset (Fin n), (∀ i, (S i).card ≤ s) ∧
      ∀ x ∈ C, k ≤ (univ.filter (fun i => x ∈ S i)).card := by
  classical
  set a := C.card with ha
  let e : ℕ → Fin n := fun j => if hj : j < a then ((C.equivFin.symm ⟨j, hj⟩ : C) : Fin n)
    else ⟨0, hn⟩
  refine ⟨fun i => ((range (a * k)).filter (fun l => l % m = i.val)).image (fun l => e (l / k)),
    ?_, ?_⟩
  · intro i
    refine (card_image_le).trans ?_
    have : ((range (a * k)).filter (fun l => l % m = i.val)).card ≤ (range s).card := by
      apply card_le_card_of_injOn (fun l => l / m)
      · intro l hl
        simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hl
        simp only [coe_range, Set.mem_Iio]
        rw [Nat.div_lt_iff_lt_mul hm]
        nlinarith [hl.1]
      · intro l1 hl1 l2 hl2 heq
        simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hl1 hl2
        simp only at heq
        rw [← Nat.div_add_mod l1 m, ← Nat.div_add_mod l2 m, heq, hl1.2, hl2.2]
    simpa using this
  · intro x hx
    obtain ⟨j, hjx⟩ : ∃ j : Fin a, ((C.equivFin.symm j : C) : Fin n) = x :=
      ⟨C.equivFin ⟨x, hx⟩, by simp⟩
    have hej : e j.val = x := by simp only [e, dif_pos j.isLt]; exact hjx
    let row : ℕ → Fin m := fun c => ⟨(j.val * k + c) % m, Nat.mod_lt _ hm⟩
    have hsub : (range k).image row ⊆ univ.filter (fun i => x ∈
        ((range (a * k)).filter (fun l => l % m = i.val)).image (fun l => e (l / k))) := by
      intro i hi
      simp only [mem_image, mem_range] at hi
      obtain ⟨c, hc, rfl⟩ := hi
      simp only [mem_filter, mem_univ, true_and, mem_image, mem_range]
      refine ⟨j.val * k + c, ⟨?_, rfl⟩, ?_⟩
      · have := j.isLt
        have : (j.val + 1) * k ≤ a * k := Nat.mul_le_mul_right _ this
        nlinarith
      · have hk0 : 0 < k := by omega
        have : (j.val * k + c) / k = j.val := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk0, Nat.div_eq_of_lt hc, zero_add]
        rw [this, hej]
    have hinj : Set.InjOn row ↑(range k) := by
      intro c1 hc1 c2 hc2 heq
      simp only [coe_range, Set.mem_Iio] at hc1 hc2
      simp only [row, Fin.mk.injEq] at heq
      have h1 : c1 % m = c2 % m := Nat.ModEq.add_left_cancel' (j.val * k) heq
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    have := card_le_card hsub
    rw [card_image_of_injOn hinj, card_range] at this
    exact this

lemma comb (n m t : ℕ) (hn : 0 < n) (hm : 0 < m) (htm : t ≤ m) (A B : Finset (Fin n)) (s : ℕ) :
    (∃ S : Fin m → Finset (Fin n), (∀ i, (S i).card ≤ s) ∧
      ∀ I : Finset (Fin m), t ≤ I.card → A ⊆ I.biUnion S ∨ B ⊆ I.biUnion S) ↔
      (t = 0 → A = ∅ ∨ B = ∅) ∧ min A.card B.card * (m - t + 1) ≤ m * s := by
  classical
  constructor
  · rintro ⟨S, hS, hcov⟩
    have h0 : t = 0 → A = ∅ ∨ B = ∅ := by
      intro ht
      rcases hcov ∅ (by simp [ht]) with h | h
      · left; simpa using h
      · right; simpa using h
    refine ⟨h0, ?_⟩
    by_cases ht : t = 0
    · rcases h0 ht with h | h <;> simp [h]
    set r : Fin n → ℕ := fun x => (univ.filter (fun i => x ∈ S i)).card with hr
    have pair : ∀ x ∈ A, ∀ y ∈ B, m - t + 1 ≤ r x + r y := by
      intro x hx y hy
      set I := univ.filter (fun i => ¬ (x ∈ S i ∨ y ∈ S i)) with hI
      have hIc : I.card < t := by
        by_contra hlt
        push_neg at hlt
        rcases hcov I hlt with h | h
        · obtain ⟨i, hi, hxi⟩ := mem_biUnion.1 (h hx)
          simp [hI] at hi
          exact hi.1 hxi
        · obtain ⟨i, hi, hyi⟩ := mem_biUnion.1 (h hy)
          simp [hI] at hi
          exact hi.2 hyi
      have e1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
        (fun i => x ∈ S i ∨ y ∈ S i)
      rw [card_univ, Fintype.card_fin] at e1
      have e2 : (univ.filter (fun i => x ∈ S i ∨ y ∈ S i)).card ≤ r x + r y := by
        rw [filter_or]; exact card_union_le _ _
      rw [← hI] at e1
      omega
    -- double counting
    have total : ∑ x ∈ A ∪ B, r x ≤ m * s := by
      have : ∑ x ∈ A ∪ B, r x = ∑ i : Fin m, ((A ∪ B).filter (fun x => x ∈ S i)).card := by
        simp only [hr, card_filter]
        exact sum_comm
      rw [this]
      calc ∑ i : Fin m, ((A ∪ B).filter (fun x => x ∈ S i)).card ≤ ∑ _i : Fin m, s := by
            apply sum_le_sum
            intro i _
            refine le_trans (card_le_card ?_) (hS i)
            intro x hx
            exact (mem_filter.1 hx).2
        _ = m * s := by simp
    by_cases hA : A = ∅
    · simp [hA]
    by_cases hB : B = ∅
    · simp [hB]
    obtain ⟨x0, hx0, hx0min⟩ := exists_min_image A r (nonempty_iff_ne_empty.2 hA)
    obtain ⟨y0, hy0, hy0min⟩ := exists_min_image B r (nonempty_iff_ne_empty.2 hB)
    have hab := pair x0 hx0 y0 hy0
    set k := m - t + 1 with hk
    have hAB : ∀ x ∈ A ∩ B, k ≤ r x := by
      intro x hx
      have := pair x (mem_inter.1 hx).1 x (mem_inter.1 hx).2
      -- r x + r x ≥ k is not enough; use the union bound directly
      by_contra hlt
      push_neg at hlt
      set I := univ.filter (fun i => x ∉ S i) with hI
      have e1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
        (fun i => x ∈ S i)
      rw [card_univ, Fintype.card_fin, ← hI] at e1
      have hrx : r x = (univ.filter (fun i => x ∈ S i)).card := rfl
      have hIt : t ≤ I.card := by omega
      rcases hcov I hIt with h | h
      · obtain ⟨i, hi, hxi⟩ := mem_biUnion.1 (h (mem_inter.1 hx).1)
        simp [hI] at hi
        exact hi hxi
      · obtain ⟨i, hi, hxi⟩ := mem_biUnion.1 (h (mem_inter.1 hx).2)
        simp [hI] at hi
        exact hi hxi
    have hsplit : ∑ x ∈ A ∪ B, r x =
        ∑ x ∈ A \ B, r x + ∑ x ∈ B \ A, r x + ∑ x ∈ A ∩ B, r x := by
      have d1 : A ∪ B = (A \ B) ∪ (B \ A ∪ A ∩ B) := by
        ext z; simp only [mem_union, mem_sdiff, mem_inter]; tauto
      rw [d1, sum_union, sum_union, add_assoc]
      · rw [disjoint_left]; intro z hz1 hz2
        simp only [mem_sdiff, mem_inter] at hz1 hz2; tauto
      · rw [disjoint_left]; intro z hz1 hz2
        simp only [mem_sdiff, mem_union, mem_inter] at hz1 hz2; tauto
    have s1 : (A \ B).card * r x0 ≤ ∑ x ∈ A \ B, r x :=
      card_nsmul_le_sum _ _ _ (fun x hx => hx0min x (mem_sdiff.1 hx).1)
    have s2 : (B \ A).card * r y0 ≤ ∑ x ∈ B \ A, r x :=
      card_nsmul_le_sum _ _ _ (fun x hx => hy0min x (mem_sdiff.1 hx).1)
    have s3 : (A ∩ B).card * k ≤ ∑ x ∈ A ∩ B, r x :=
      card_nsmul_le_sum _ _ _ hAB
    have cA : (A \ B).card + (A ∩ B).card = A.card := card_sdiff_add_card_inter A B
    have cB : (B \ A).card + (A ∩ B).card = B.card := by
      rw [inter_comm]; exact card_sdiff_add_card_inter B A
    have hmin : min A.card B.card * k ≤
        (A \ B).card * r x0 + (B \ A).card * r y0 + (A ∩ B).card * k := by
      set p := (A \ B).card
      set q := (B \ A).card
      set c := (A ∩ B).card
      rw [← cA, ← cB]
      rcases le_total p q with hpq | hpq
      · rw [min_eq_left (by omega)]
        have : p * k ≤ p * (r x0 + r y0) := Nat.mul_le_mul_left _ hab
        have : p * r y0 ≤ q * r y0 := Nat.mul_le_mul_right _ hpq
        nlinarith
      · rw [min_eq_right (by omega)]
        have : q * k ≤ q * (r x0 + r y0) := Nat.mul_le_mul_left _ hab
        have : q * r x0 ≤ p * r x0 := Nat.mul_le_mul_right _ hpq
        nlinarith
    omega
  · rintro ⟨h0, hk⟩
    by_cases ht : t = 0
    · refine ⟨fun _ => ∅, fun _ => by simp, fun I _ => ?_⟩
      rcases h0 ht with h | h
      · left; simp [h]
      · right; simp [h]
    obtain ⟨C, hC, hCk⟩ : ∃ C, (C = A ∨ C = B) ∧ C.card * (m - t + 1) ≤ m * s := by
      rcases le_total A.card B.card with h | h
      · exact ⟨A, Or.inl rfl, by rwa [min_eq_left h] at hk⟩
      · exact ⟨B, Or.inr rfl, by rwa [min_eq_right h] at hk⟩
    obtain ⟨S, hS, hSC⟩ := build n m (m - t + 1) s hn hm (by omega) C hCk
    refine ⟨S, hS, fun I hI => ?_⟩
    have hcovC : C ⊆ I.biUnion S := by
      intro x hx
      have h1 := hSC x hx
      by_contra hno
      have hdisj : Disjoint I (univ.filter (fun i => x ∈ S i)) := by
        rw [disjoint_left]
        intro i hi hi2
        exact hno (mem_biUnion.2 ⟨i, hi, (mem_filter.1 hi2).2⟩)
      have := card_union_of_disjoint hdisj
      have h2 : (I ∪ univ.filter (fun i => x ∈ S i)).card ≤ m := by
        simpa using card_le_univ (I ∪ univ.filter (fun i => x ∈ S i))
      omega
    rcases hC with rfl | rfl
    · exact Or.inl hcovC
    · exact Or.inr hcovC

end OMA.P_mo70357

theorem OMA.solution : type_of% @OMA.S_mo_70357.main := by
  intro n m hn hm ε hε0 hε1 A B s t
  have hceil : ∀ k : ℕ, (ε * (m : ℝ) ≤ (k : ℝ) ↔ t ≤ k) := fun k => (Nat.ceil_le).symm
  have htm : t ≤ m := by
    show ⌈ε * (m : ℝ)⌉₊ ≤ m
    rw [Nat.ceil_le]
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  rw [← OMA.P_mo70357.comb n m t hn hm htm A B s]
  constructor
  · rintro ⟨S, hS, hcov⟩
    exact ⟨S, hS, fun I hI => hcov I ((hceil _).2 hI)⟩
  · rintro ⟨S, hS, hcov⟩
    exact ⟨S, hS, fun I hI => hcov I ((hceil _).1 hI)⟩
