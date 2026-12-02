import OMAStatements.S_mo_264161

-- Problem: Covering the units of Z/nZ with small multiples of elements from a certain subset
-- Upstream: formal-conjectures statements/mo-264161.lean:0 (declaration OMA.S_mo_264161.main)
-- Credit: @grigiq (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
namespace OMA.P_mo264161

open OMA.S_mo_264161

lemma part1 (n t : ℕ) [NeZero n] (B : Finset (ZMod n)ˣ) (hB : Avoids n t B) (q L : ℕ)
    (hq : 2 ≤ q) (hqn : q.Coprime n) (hL : q ^ L ≤ t) : (L + 1) * B.card ≤ n.totient := by
  classical
  set u : (ZMod n)ˣ := ZMod.unitOfCoprime q hqn with hu
  have key : ∀ i j : ℕ, i < j → j ≤ L → ∀ a ∈ B, ∀ b ∈ B, u ^ i * a ≠ u ^ j * b := by
    intro i j hij hjL a ha b hb h
    have h2 : a = u ^ (j - i) * b := by
      have : u ^ j = u ^ i * u ^ (j - i) := by rw [← pow_add]; congr 1; omega
      rw [this, mul_assoc] at h
      exact mul_left_cancel h
    apply hB a ha b hb (q ^ (j - i)) ?_ ?_
    · rw [h2]; simp [hu, ZMod.coe_unitOfCoprime]
    · exact Nat.one_lt_pow (by omega) (by omega)
    · exact le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hL
  have hinj : Set.InjOn (fun x : ℕ × (ZMod n)ˣ => u ^ x.1 * x.2)
      ↑(Finset.range (L + 1) ×ˢ B) := by
    rintro ⟨i, a⟩ hx ⟨j, b⟩ hy hxy
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hx hy
    simp only at hxy
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hxy (key i j h (by omega) a hx.2 b hy.2)
    · subst h
      have := mul_left_cancel hxy
      rw [this]
    · exact absurd hxy.symm (key j i h (by omega) b hy.2 a hx.2)
  have := Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) hinj
  rw [Finset.card_product, Finset.card_range, Finset.card_univ,
    ZMod.card_units_eq_totient] at this
  exact this

lemma totient_large (C n : ℕ) (hn : (2 * C) ^ (2 * C) < n) : C ≤ n.totient := by
  by_contra hlt
  push_neg at hlt
  have hn0 : n ≠ 0 := by omega
  have hC : 1 ≤ C := by omega
  have hpp : ∀ p ∈ n.primeFactors, p ^ n.factorization p < 2 * C := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hk : 0 < n.factorization p :=
      hpr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hdvd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
    have h1 : (p ^ n.factorization p).totient ≤ n.totient :=
      Nat.le_of_dvd (Nat.totient_pos.2 (Nat.pos_of_ne_zero hn0)) (Nat.totient_dvd_of_dvd hdvd)
    obtain ⟨k, hk'⟩ : ∃ k, n.factorization p = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hk).symm⟩
    rw [hk'] at h1 ⊢
    rw [Nat.totient_prime_pow_succ hpr] at h1
    have h2 := hpr.two_le
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 2 := ⟨p - 2, by omega⟩
    have e : m + 2 - 1 = m + 1 := by omega
    rw [e] at h1
    have : (m + 2) ^ (k + 1) ≤ 2 * ((m + 2) ^ k * (m + 1)) := by
      rw [pow_succ]
      nlinarith [Nat.zero_le ((m + 2) ^ k * m)]
    omega
  have hsub : n.primeFactors ⊆ Finset.range (2 * C) := by
    intro p hp
    have := hpp p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hk : 0 < n.factorization p :=
      hpr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have : p ≤ p ^ n.factorization p := Nat.le_self_pow (by omega) p
    rw [Finset.mem_range]
    omega
  have hcard : n.primeFactors.card ≤ 2 * C := by
    simpa using Finset.card_le_card hsub
  have hprod : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rfl
  have h1 : ∏ p ∈ n.primeFactors, p ^ n.factorization p ≤ (2 * C) ^ n.primeFactors.card :=
    Finset.prod_le_pow_card _ _ _ (fun p hp => (hpp p hp).le)
  have h2 : (2 * C) ^ n.primeFactors.card ≤ (2 * C) ^ (2 * C) :=
    Nat.pow_le_pow_right (by omega) hcard
  omega

lemma chain (j : ℕ) : ∀ q : ℕ, 2 ^ (j + 1) ≤ q - 1 → ∃ s : Finset ℕ, s.card = j + 1 ∧
    ∀ p ∈ s, p.Prime ∧ p < q ∧ (q - 1) / 2 ^ (j + 1) < p := by
  induction j with
  | zero =>
    intro q hq
    simp only [zero_add, pow_one] at hq ⊢
    obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul ((q - 1) / 2) (by omega)
    refine ⟨{p}, by simp, ?_⟩
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    exact ⟨hp, by omega, h1⟩
  | succ j ih =>
    intro q hq
    have hm : 2 ^ (j + 1) ≤ (q - 1) / 2 := by
      rw [pow_succ] at hq
      omega
    have hpos : 0 < 2 ^ (j + 1) := by positivity
    obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul ((q - 1) / 2) (by omega)
    obtain ⟨s, hs, hs'⟩ := ih ((q - 1) / 2 + 1) (by simpa using hm)
    have hps : p ∉ s := by
      intro h
      have := (hs' p h).2.1
      omega
    have hdiv : (q - 1) / 2 ^ (j + 1 + 1) = (q - 1) / 2 / 2 ^ (j + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
    refine ⟨insert p s, by rw [Finset.card_insert_of_notMem hps, hs], ?_⟩
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · refine ⟨hp, by omega, ?_⟩
      have : (q - 1) / 2 / 2 ^ (j + 1) ≤ (q - 1) / 2 := Nat.div_le_self _ _
      omega
    · obtain ⟨h1', h2', h3'⟩ := hs' x hx
      refine ⟨h1', by omega, ?_⟩
      rw [Nat.add_sub_cancel] at h3'
      rw [hdiv]
      exact h3'

lemma totient_prod_ge (s : Finset ℕ) : ∏ p ∈ s, p.totient ≤ (∏ p ∈ s, p).totient := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    calc a.totient * ∏ p ∈ s, p.totient ≤ a.totient * (∏ p ∈ s, p).totient :=
          Nat.mul_le_mul_left _ ih
      _ ≤ _ := Nat.totient_super_multiplicative _ _

lemma part2 (K : ℕ) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 13 ≤ n → ∀ B : Finset (ZMod n)ˣ,
    1 ≤ n.totient / 2 - 2 → Avoids n (n.totient / 2 - 2) B → K * B.card ≤ n := by
  classical
  obtain ⟨A, hAdef⟩ : ∃ A, A = 2 ^ (K + 2) := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = 6 * A ^ (K + 1) + 2 := ⟨_, rfl⟩
  obtain ⟨C, hCdef⟩ : ∃ C, C = 2 * Q ^ K + 4 := ⟨_, rfl⟩
  refine ⟨(2 * C) ^ (2 * C) + 1, ?_⟩
  intro n hN h13 B ht hB
  have : NeZero n := ⟨by omega⟩
  have hex : ∃ p, p.Prime ∧ ¬ p ∣ n := by
    obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (n + 1)
    exact ⟨p, hp2, fun h => by have := Nat.le_of_dvd (by omega) h; omega⟩
  have hq : (Nat.find hex).Prime ∧ ¬ (Nat.find hex) ∣ n := Nat.find_spec hex
  have hqmin : ∀ p, p < Nat.find hex → p.Prime → p ∣ n := by
    intro p hp hpr
    by_contra h
    exact Nat.find_min hex hp ⟨hpr, h⟩
  generalize Nat.find hex = q at hq hqmin
  have hbound : 2 * q ^ K + 4 ≤ n.totient := by
    by_cases hqQ : q < Q
    · have h1 : C ≤ n.totient := totient_large C n (by omega)
      have h2 : q ^ K ≤ Q ^ K := Nat.pow_le_pow_left hqQ.le K
      omega
    · push_neg at hqQ
      have hA1 : 1 ≤ A := by rw [hAdef]; exact Nat.one_le_two_pow
      have hAA : A ≤ A ^ (K + 1) := Nat.le_self_pow (by omega) A
      have hP : 2 * 2 ^ (K + 1) = A := by rw [hAdef, pow_succ 2 (K + 1)]; ring
      have hqA : A + 2 ≤ q := by omega
      obtain ⟨s, hs, hs'⟩ := chain K q (by omega)
      have hdvd : ∏ p ∈ s, p ∣ n :=
        Finset.prod_primes_dvd n (fun p hp => (hs' p hp).1.prime)
          (fun p hp => hqmin p (hs' p hp).2.1 (hs' p hp).1)
      have h1 : (∏ p ∈ s, p).totient ≤ n.totient :=
        Nat.le_of_dvd (Nat.totient_pos.2 (by omega)) (Nat.totient_dvd_of_dvd hdvd)
      have h2 := totient_prod_ge s
      obtain ⟨M, hMdef⟩ : ∃ M, M = (q - 1) / 2 ^ (K + 1) := ⟨_, rfl⟩
      have h3 : M ^ (K + 1) ≤ ∏ p ∈ s, p.totient := by
        rw [← hs]
        apply Finset.pow_card_le_prod
        intro p hp
        rw [Nat.totient_prime (hs' p hp).1]
        have := (hs' p hp).2.2
        omega
      have hMA : q ≤ M * A := by
        have e1 := Nat.div_add_mod (q - 1) (2 ^ (K + 1))
        have e2 := Nat.mod_lt (q - 1) (by positivity : 0 < 2 ^ (K + 1))
        rw [← hMdef] at e1
        have : M * A = 2 * (2 ^ (K + 1) * M) := by rw [← hP]; ring
        rw [this]
        generalize 2 ^ (K + 1) * M = X at *
        generalize 2 ^ (K + 1) = P at *
        omega
      have h5 : q ^ (K + 1) ≤ (M * A) ^ (K + 1) := Nat.pow_le_pow_left hMA _
      rw [mul_pow] at h5
      have h6 : q ^ K * (6 * A ^ (K + 1)) ≤ q ^ (K + 1) := by
        rw [pow_succ q K]
        exact Nat.mul_le_mul_left _ (by omega)
      have h7 : (6 * q ^ K) * A ^ (K + 1) ≤ M ^ (K + 1) * A ^ (K + 1) := by
        calc (6 * q ^ K) * A ^ (K + 1) = q ^ K * (6 * A ^ (K + 1)) := by ring
          _ ≤ _ := h6.trans h5
      have h8 : 6 * q ^ K ≤ M ^ (K + 1) := Nat.le_of_mul_le_mul_right h7 (by positivity)
      have h9 : 1 ≤ q ^ K := Nat.one_le_pow _ _ (by omega)
      omega
  have hcop : q.Coprime n := (Nat.Prime.coprime_iff_not_dvd hq.1).2 hq.2
  have h1 := part1 n (n.totient / 2 - 2) B hB q K hq.1.two_le hcop (by omega)
  have h2 := Nat.totient_le n
  calc K * B.card ≤ (K + 1) * B.card := Nat.mul_le_mul_right _ (by omega)
    _ ≤ n.totient := h1
    _ ≤ n := h2

end OMA.P_mo264161

theorem OMA.solution : type_of% @OMA.S_mo_264161.main := by
  refine ⟨fun n t h13 _ _ B hB q L hq hqn hL => ?_, fun K => OMA.P_mo264161.part2 K⟩
  have : NeZero n := ⟨by omega⟩
  exact OMA.P_mo264161.part1 n t B hB q L hq hqn hL
