import OMAStatements.S_mo_148816

-- Problem: Best convergence rate for convolutions on ZMod p
-- Upstream: formal-conjectures statements/mo-148816.lean:0 (declaration OMA.S_mo_148816.main)
-- Credit: @grigiq (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P_mo148816

open OMA.S_mo_148816 Finset

section general

variable {p : ℕ} [NeZero p]

lemma conv_single (μ : ZMod p → ℝ) : conv (Pi.single 0 1) μ = μ := by
  funext x
  unfold conv
  rw [Finset.sum_eq_single 0]
  · simp
  · intro y _ hy
    simp [Pi.single_apply, hy]
  · simp

lemma sum_shift (g : ZMod p → ℝ) (y : ZMod p) : ∑ x, g (x - y) = ∑ x, g x :=
  Fintype.sum_equiv (Equiv.subRight y) _ _ (fun _ => rfl)

lemma sum_shift' (g : ZMod p → ℝ) (x : ZMod p) : ∑ y, g (x - y) = ∑ y, g y :=
  Fintype.sum_equiv (Equiv.subLeft x) _ _ (fun _ => rfl)

lemma sum_conv (f g : ZMod p → ℝ) : ∑ x, conv f g x = (∑ x, f x) * (∑ x, g x) := by
  unfold conv
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.mul_sum, sum_shift]

lemma sum_lawSum (μ : ZMod p → ℝ) (hμ : ∑ x, μ x = 1) : ∀ n, ∑ x, lawSum μ n x = 1
  | 0 => by simp [lawSum]
  | n + 1 => by
    show ∑ x, conv (lawSum μ n) μ x = 1
    rw [sum_conv, sum_lawSum μ hμ n, hμ, one_mul]

lemma l1_conv (f g : ZMod p → ℝ) :
    ∑ x, |conv f g x| ≤ (∑ x, |f x|) * (∑ x, |g x|) := by
  unfold conv
  calc ∑ x, |∑ y, f y * g (x - y)| ≤ ∑ x, ∑ y, |f y| * |g (x - y)| := by
        apply Finset.sum_le_sum
        intro x _
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        apply Finset.sum_congr rfl
        intro y _
        rw [abs_mul]
    _ = (∑ x, |f x|) * (∑ x, |g x|) := by
        rw [Finset.sum_comm, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro y _
        rw [← Finset.mul_sum, sum_shift (fun z => |g z|) y]

lemma sum_unif : ∑ _y : ZMod p, unif p _y = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  simp [unif, ZMod.card, hp]

lemma conv_unif_right (f : ZMod p → ℝ) (x : ZMod p) :
    conv f (unif p) x = (∑ y, f y) * (1 / p) := by
  unfold conv unif
  rw [Finset.sum_mul]

lemma conv_unif_left (g : ZMod p → ℝ) (x : ZMod p) :
    conv (unif p) g x = (1 / p) * (∑ y, g y) := by
  unfold conv unif
  rw [← Finset.mul_sum, sum_shift' g x]

lemma key (μ : ZMod p → ℝ) (hμ : ∑ x, μ x = 1) (n : ℕ) (x : ZMod p) :
    lawSum μ (n + 1) x - unif p x =
      conv (fun y => lawSum μ n y - unif p y) (fun y => μ y - unif p y) x := by
  have hexp : conv (fun y => lawSum μ n y - unif p y) (fun y => μ y - unif p y) x =
      conv (lawSum μ n) μ x - conv (lawSum μ n) (unif p) x - conv (unif p) μ x
        + conv (unif p) (unif p) x := by
    unfold conv
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    ring
  show conv (lawSum μ n) μ x - unif p x = _
  rw [hexp, conv_unif_right, conv_unif_left, conv_unif_left, sum_lawSum μ hμ n, hμ, sum_unif]
  unfold unif
  ring

lemma l1_bound (μ : ZMod p → ℝ) (hμ : ∑ x, μ x = 1) (n : ℕ) (hn : 1 ≤ n) :
    ∑ x, |lawSum μ n x - unif p x| ≤ (∑ x, |μ x - unif p x|) ^ n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h1 : lawSum μ 1 = μ := conv_single μ
    rw [h1, pow_one]
  | succ n hn ih =>
    have hnn : 0 ≤ ∑ x, |μ x - unif p x| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    calc ∑ x, |lawSum μ (n + 1) x - unif p x|
        = ∑ x, |conv (fun y => lawSum μ n y - unif p y) (fun y => μ y - unif p y) x| := by
          apply Finset.sum_congr rfl
          intro x _
          rw [key μ hμ n x]
      _ ≤ (∑ x, |lawSum μ n x - unif p x|) * (∑ x, |μ x - unif p x|) := l1_conv _ _
      _ ≤ (∑ x, |μ x - unif p x|) ^ n * (∑ x, |μ x - unif p x|) :=
          mul_le_mul_of_nonneg_right ih hnn
      _ = (∑ x, |μ x - unif p x|) ^ (n + 1) := by rw [pow_succ]

end general

lemma sum2 (f : ZMod 2 → ℝ) : ∑ x, f x = f 0 + f 1 := Fin.sum_univ_two f

lemma law2 (δ : ℝ) (n : ℕ) :
    lawSum (fun x : ZMod 2 => if x = 0 then 1 / 2 + δ else 1 / 2 - δ) n 0
        = 1 / 2 + (2 * δ) ^ n / 2 ∧
    lawSum (fun x : ZMod 2 => if x = 0 then 1 / 2 + δ else 1 / 2 - δ) n 1
        = 1 / 2 - (2 * δ) ^ n / 2 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hm : (0 : ZMod 2) - 1 = 1 := by decide
  have hs : (1 : ZMod 2) - 1 = 0 := by decide
  induction n with
  | zero =>
    constructor
    · simp [lawSum]
      norm_num
    · simp [lawSum, h10]
  | succ n ih =>
    obtain ⟨ih0, ih1⟩ := ih
    show conv _ _ 0 = _ ∧ conv _ _ 1 = _
    unfold conv
    rw [sum2, sum2, hm, hs, ih0, ih1]
    simp only [sub_zero, if_neg h10, ↓reduceIte]
    constructor <;> ring

theorem main_proof :
    (∀ (p : ℕ) [NeZero p] (μ : ZMod p → ℝ), (∀ x, 0 ≤ μ x) → ∑ x, μ x = 1 → ∀ n, 1 ≤ n →
      tv (lawSum μ n) (unif p) ≤ (2 * tv μ (unif p)) ^ n / 2) ∧
    (∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 / 2 → ∃ μ : ZMod 2 → ℝ, (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1 ∧
      tv μ (unif 2) = δ ∧ ∀ n, tv (lawSum μ n) (unif 2) = (2 * δ) ^ n / 2) := by
  constructor
  · intro p _ μ _ hμ n hn
    unfold tv
    have h := l1_bound μ hμ n hn
    have h2 : 2 * ((∑ x, |μ x - unif p x|) / 2) = ∑ x, |μ x - unif p x| := by ring
    rw [h2]
    linarith
  · intro δ hδ0 hδ1
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have hu : ∀ x, unif 2 x = 1 / 2 := by
      intro x
      simp [unif]
    refine ⟨fun x : ZMod 2 => if x = 0 then 1 / 2 + δ else 1 / 2 - δ, ?_, ?_, ?_, ?_⟩
    · intro x
      dsimp only
      split_ifs <;> linarith
    · rw [sum2]
      simp only [if_neg h10, ↓reduceIte]
      ring
    · unfold tv
      rw [sum2, hu, hu]
      simp only [if_neg h10, ↓reduceIte]
      have e1 : 1 / 2 + δ - 1 / 2 = δ := by ring
      have e2 : 1 / 2 - δ - 1 / 2 = -δ := by ring
      rw [e1, e2, abs_neg, abs_of_nonneg hδ0]
      ring
    · intro n
      obtain ⟨h0, h1⟩ := law2 δ n
      unfold tv
      rw [sum2, hu, hu, h0, h1]
      have hpow : 0 ≤ (2 * δ) ^ n := pow_nonneg (by linarith) n
      have e1 : 1 / 2 + (2 * δ) ^ n / 2 - 1 / 2 = (2 * δ) ^ n / 2 := by ring
      have e2 : 1 / 2 - (2 * δ) ^ n / 2 - 1 / 2 = -((2 * δ) ^ n / 2) := by ring
      rw [e1, e2, abs_neg, abs_of_nonneg (by linarith)]
      ring

end OMA.P_mo148816

theorem OMA.solution : type_of% @OMA.S_mo_148816.main := OMA.P_mo148816.main_proof
