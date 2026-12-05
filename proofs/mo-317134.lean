import OMAStatements.S_mo_317134

theorem OMA.solution : type_of% @OMA.S_mo_317134.main := by
  intro n A B hA hB hAne hBne R hR
  constructor
  · intro hdisj
    dsimp only
    have hpos : ∀ x, 0 < Metric.infDist x A + Metric.infDist x B := by
      intro x
      by_cases hx : x ∈ A
      · have := (hB.isClosed.notMem_iff_infDist_pos hBne).mp (Set.disjoint_left.mp hdisj hx)
        linarith [Metric.infDist_nonneg (x := x) (s := A)]
      · have := (hA.isClosed.notMem_iff_infDist_pos hAne).mp hx
        linarith [Metric.infDist_nonneg (x := x) (s := B)]
    have hB1 : ∀ y ∈ B, Metric.infDist y A / (Metric.infDist y A + Metric.infDist y B) = 1 := by
      intro y hy
      have := hpos y
      rw [Metric.infDist_zero_of_mem hy, add_zero] at this ⊢
      exact div_self this.ne'
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply isEmbedding_graph
      refine continuous_const.mul (Continuous.div (Metric.continuous_infDist_pt A)
        ((Metric.continuous_infDist_pt A).add (Metric.continuous_infDist_pt B)) ?_)
      intro x; exact (hpos x).ne'
    · intro x hx
      simp [Metric.infDist_zero_of_mem hx]
    · intro y hy
      rw [hB1 y hy, mul_one]
    · intro x hx y hy
      rw [Prod.dist_eq]
      refine le_trans ?_ (le_max_right _ _)
      rw [hB1 y hy, Metric.infDist_zero_of_mem hx, zero_div, mul_zero, mul_one, Real.dist_eq,
        zero_sub, abs_neg, abs_of_pos hR]
  · rintro ⟨-, h1, h2, -⟩
    rw [Set.disjoint_left]
    intro x hxA hxB
    have := h1 x hxA
    have := h2 x hxB
    linarith
