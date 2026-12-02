import OMAStatements.S_mo_89077

-- Problem: An arithmetic criterion for the closure of polynomial roots (MathOverflow 89077)
-- Proof: test p a b r holds iff p has a root in the open sup-norm box of radius r around (a, b)
-- (compactness for one direction, density of rational points for the other); the closure
-- statement then follows from boxes with rational centres and radii forming a basis.

namespace OMA.M89077
open OMA.S_mo_89077 Metric

noncomputable def phi : RatI →+* ℂ where
  toFun z := ⟨(z.re : ℝ), (z.im : ℝ)⟩
  map_one' := by apply Complex.ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' z w := by apply Complex.ext <;> simp <;> ring
  map_zero' := by apply Complex.ext <;> simp
  map_add' z w := by apply Complex.ext <;> simp

noncomputable def F (p : Polynomial ℤ) (x : ℝ × ℝ) : ℝ :=
  Complex.normSq ((p.map (Int.castRingHom ℂ)).eval (⟨x.1, x.2⟩ : ℂ))

theorem F_cont (p : Polynomial ℤ) : Continuous (F p) := by
  have h : (fun x : ℝ × ℝ => (⟨x.1, x.2⟩ : ℂ)) = fun x => (x.1 : ℂ) + (x.2 : ℂ) * Complex.I := by
    funext x; apply Complex.ext <;> simp
  have hc : Continuous (fun x : ℝ × ℝ => (⟨x.1, x.2⟩ : ℂ)) := by rw [h]; fun_prop
  exact Complex.continuous_normSq.comp ((Polynomial.continuous _).comp hc)

theorem root_iff (p : Polynomial ℤ) (x : ℝ × ℝ) : root p x ↔ F p x = 0 := by
  simp [root, F]

theorem F_cast (p : Polynomial ℤ) (u v : ℚ) :
    F p ((u : ℝ), (v : ℝ)) = (((qEval p u v).re ^ 2 + (qEval p u v).im ^ 2 : ℚ) : ℝ) := by
  have h1 : phi (qEval p u v) = (p.map (Int.castRingHom ℂ)).eval (⟨(u : ℝ), (v : ℝ)⟩ : ℂ) := by
    rw [qEval, Polynomial.hom_eval₂, Polynomial.eval_map]
    have h2 : phi.comp (Int.castRingHom RatI) = Int.castRingHom ℂ := RingHom.ext_int _ _
    have h3 : phi ⟨u, v⟩ = (⟨(u : ℝ), (v : ℝ)⟩ : ℂ) := rfl
    rw [h2, h3]
  unfold F
  rw [← h1, Complex.normSq_apply]
  simp [phi]
  ring

theorem dist_cast (u v a b : ℚ) :
    dist ((u : ℝ), (v : ℝ)) ((a : ℝ), (b : ℝ)) = ((max |u - a| |v - b| : ℚ) : ℝ) := by
  simp [Prod.dist_eq, Real.dist_eq]

theorem test_iff (p : Polynomial ℤ) (a b r : ℚ) :
    test p a b r ↔ ∃ w : ℝ × ℝ, dist w ((a : ℝ), (b : ℝ)) < r ∧ F p w = 0 := by
  set c : ℝ × ℝ := ((a : ℝ), (b : ℝ)) with hc
  constructor
  · rintro ⟨s, hs0, hsr, h⟩
    by_contra hne
    push Not at hne
    have hK : IsCompact (closedBall c (s : ℝ)) := isCompact_closedBall c s
    have hs0' : (0 : ℝ) ≤ s := by exact_mod_cast hs0.le
    have hKne : (closedBall c (s : ℝ)).Nonempty := ⟨c, mem_closedBall_self hs0'⟩
    obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn hKne (F_cont p).continuousOn
    have hwr : dist w c < r := lt_of_le_of_lt (mem_closedBall.1 hw) (by exact_mod_cast hsr)
    have hwpos : 0 < F p w :=
      lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm (hne w hwr))
    obtain ⟨ε, hε0, hεm⟩ := exists_rat_btwn hwpos
    obtain ⟨u, v, huv, hF⟩ := h ε (by exact_mod_cast hε0)
    have hmem : ((u : ℝ), (v : ℝ)) ∈ closedBall c (s : ℝ) := by
      rw [mem_closedBall, hc, dist_cast]
      exact_mod_cast huv.le
    have h4 := hmin hmem
    have h5 : F p ((u : ℝ), (v : ℝ)) < ε := by
      rw [F_cast]; exact_mod_cast hF
    simp only [Set.mem_ofPred_eq] at h4
    linarith
  · rintro ⟨w, hw, hF⟩
    obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn hw
    have hs0 : (0 : ℝ) < s := lt_of_le_of_lt dist_nonneg hs1
    refine ⟨s, by exact_mod_cast hs0, by exact_mod_cast hs2, fun ε hε => ?_⟩
    have hopen : IsOpen (ball c (s : ℝ) ∩ {z | F p z < ε}) :=
      isOpen_ball.inter (isOpen_lt (F_cont p) continuous_const)
    have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
    have hmem : w ∈ ball c (s : ℝ) ∩ {z | F p z < ε} := ⟨hs1, by simp [hF, hε']⟩
    have hdense : DenseRange (Prod.map (fun q : ℚ => (q : ℝ)) (fun q : ℚ => (q : ℝ))) :=
      Rat.denseRange_cast.prodMap Rat.denseRange_cast
    obtain ⟨⟨u, v⟩, huv1, huv2⟩ := hdense.exists_mem_open hopen ⟨w, hmem⟩
    refine ⟨u, v, ?_, ?_⟩
    · have := mem_ball.1 huv1
      simp only [Prod.map] at this
      rw [hc, dist_cast] at this
      exact_mod_cast this
    · have : F p ((u : ℝ), (v : ℝ)) < ε := huv2
      rw [F_cast] at this
      exact_mod_cast this

theorem main' : ∀ (S : Set (Polynomial ℤ)) (q : Polynomial ℤ),
    {x | root q x} ⊆ closure {x | ∃ p ∈ S, root p x} ↔
    ∀ a b r : ℚ, test q a b r → ∃ p ∈ S, test p a b r := by
  intro S q
  constructor
  · intro h a b r hq
    obtain ⟨w, hw, hFw⟩ := (test_iff q a b r).1 hq
    have hwc := h ((root_iff q w).2 hFw)
    obtain ⟨y, hy, p, hpS, hpy⟩ :=
      mem_closure_iff.1 hwc (ball ((a : ℝ), (b : ℝ)) (r : ℝ)) isOpen_ball hw
    exact ⟨p, hpS, (test_iff p a b r).2 ⟨y, hy, (root_iff p y).1 hpy⟩⟩
  · intro h z hz
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hdense : DenseRange (Prod.map (fun q : ℚ => (q : ℝ)) (fun q : ℚ => (q : ℝ))) :=
      Rat.denseRange_cast.prodMap Rat.denseRange_cast
    obtain ⟨⟨a, b⟩, hab⟩ := hdense.exists_mem_open (isOpen_ball (x := z) (ε := ε / 2))
      ⟨z, mem_ball_self (half_pos hε)⟩
    have hab' : dist z ((a : ℝ), (b : ℝ)) < ε / 2 := by
      rw [dist_comm]; exact mem_ball.1 hab
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hab'
    have hq : test q a b r := (test_iff q a b r).2 ⟨z, hr1, (root_iff q z).1 hz⟩
    obtain ⟨p, hpS, hp⟩ := h a b r hq
    obtain ⟨y, hy, hFy⟩ := (test_iff p a b r).1 hp
    refine ⟨y, ⟨p, hpS, (root_iff p y).2 hFy⟩, ?_⟩
    calc dist z y ≤ dist z ((a : ℝ), (b : ℝ)) + dist ((a : ℝ), (b : ℝ)) y := dist_triangle _ _ _
      _ < ε := by rw [dist_comm ((a : ℝ), (b : ℝ)) y]; linarith

end OMA.M89077

theorem OMA.solution : type_of% @OMA.S_mo_89077.main := OMA.M89077.main'
