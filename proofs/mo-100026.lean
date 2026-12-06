import OMAStatements.S_mo_100026
import Mathlib

-- Problem: Are all the smooth fibers in a fibration always homeomorphic?
-- Upstream: formal-conjectures statements/mo-100026.lean:0 (declaration OMA.S_mo_100026.main)
-- Credit: @grigiq (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section
namespace B100026

abbrev E := Fin 2 → ℂ

def Rel (q : E × OnePoint ℂ) : Prop :=
  (∀ z : ℂ, q.2 = (z : OnePoint ℂ) → q.1 1 = z * q.1 0) ∧ (q.2 = OnePoint.infty → q.1 0 = 0)

def Bl : Type := {q : E × OnePoint ℂ // Rel q}

instance : TopologicalSpace Bl := instTopologicalSpaceSubtype

instance : T2Space Bl := by unfold Bl; infer_instance

/-- affine coordinate of the line -/
def fin1 (w : OnePoint ℂ) : ℂ := w.elim 0 id
/-- coordinate at infinity -/
def fin2 (w : OnePoint ℂ) : ℂ := w.elim 0 (fun z => z⁻¹)
/-- inverse of fin2 -/
noncomputable def sig (s : ℂ) : OnePoint ℂ := by
  classical
  exact if s = 0 then OnePoint.infty else ((s⁻¹ : ℂ) : OnePoint ℂ)

lemma fin1_cont : ContinuousOn fin1 {w | w ≠ OnePoint.infty} := by
  intro w hw
  induction w using OnePoint.rec with
  | infty => exact absurd rfl hw
  | coe z =>
    apply ContinuousAt.continuousWithinAt
    rw [OnePoint.continuousAt_coe]
    exact continuous_id.continuousAt

lemma fin2_cont : ContinuousOn fin2 {w | w ≠ ((0 : ℂ) : OnePoint ℂ)} := by
  intro w hw
  apply ContinuousAt.continuousWithinAt
  induction w using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty', Filter.coclosedCompact_eq_cocompact,
      ← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  | coe z =>
    rw [OnePoint.continuousAt_coe]
    have hz : z ≠ 0 := fun h => hw (by rw [h])
    exact continuousAt_inv₀ hz

lemma sig_cont : Continuous sig := by
  rw [continuous_iff_continuousAt]
  intro s
  by_cases hs : s = 0
  · subst hs
    have h0 : sig 0 = OnePoint.infty := by simp [sig]
    rw [ContinuousAt, h0, ← nhdsNE_sup_pure (0 : ℂ), tendsto_sup]
    refine ⟨?_, ?_⟩
    · have : Tendsto (fun s : ℂ => ((s⁻¹ : ℂ) : OnePoint ℂ)) (𝓝[≠] 0) (𝓝 OnePoint.infty) := by
        have h1 := OnePoint.tendsto_coe_infty (X := ℂ)
        rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at h1
        exact h1.comp tendsto_inv₀_nhdsNE_zero
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : s ≠ 0 := hs
      simp [sig, hs']
    · rw [tendsto_pure_left]
      intro t ht
      rw [h0]
      exact mem_of_mem_nhds ht
  · have : (fun s : ℂ => ((s⁻¹ : ℂ) : OnePoint ℂ)) =ᶠ[𝓝 s] sig := by
      filter_upwards [isOpen_ne.mem_nhds hs] with t ht
      simp [sig, ht]
    refine ContinuousAt.congr ?_ this
    exact OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hs)

noncomputable def phi1 : OpenPartialHomeomorph Bl E where
  toFun x := ![x.1.1 0, fin1 x.1.2]
  invFun y := ⟨(![y 0, y 0 * y 1], ((y 1 : ℂ) : OnePoint ℂ)), by
    refine ⟨fun z hz => ?_, fun h => absurd h (OnePoint.coe_ne_infty _)⟩
    have : y 1 = z := OnePoint.coe_injective hz
    simp [this, mul_comm]⟩
  source := {x | x.1.2 ≠ OnePoint.infty}
  target := univ
  map_source' := fun _ _ => mem_univ _
  map_target' := fun y _ => by
    show ((y 1 : ℂ) : OnePoint ℂ) ≠ OnePoint.infty
    exact OnePoint.coe_ne_infty _
  left_inv' := by
    rintro ⟨⟨p, w⟩, h⟩ hx
    obtain ⟨h1, h2⟩ := h
    change w ≠ _ at hx
    induction w using OnePoint.rec with
    | infty => exact absurd rfl hx
    | coe z =>
      have := h1 z rfl
      simp only at this
      apply Subtype.ext
      simp only [fin1, OnePoint.elim_some, id]
      ext i
      · fin_cases i <;> simp [this, mul_comm]
      · rfl
  right_inv' := by
    intro y _
    ext i; fin_cases i <;> simp [fin1]
  open_source := by
    have : IsOpen {w : OnePoint ℂ | w ≠ OnePoint.infty} := isOpen_ne
    exact this.preimage (continuous_snd.comp continuous_subtype_val)
  open_target := isOpen_univ
  continuousOn_toFun := by
    apply continuousOn_pi.2
    intro i
    fin_cases i
    · exact ((continuous_apply 0).comp (continuous_fst.comp continuous_subtype_val)).continuousOn
    · exact fin1_cont.comp (continuous_snd.comp continuous_subtype_val).continuousOn
        (fun x hx => hx)
  continuousOn_invFun := by
    apply Continuous.continuousOn
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · apply continuous_pi; intro i; fin_cases i
      · exact continuous_apply 0
      · exact (continuous_apply 0).mul (continuous_apply 1)
    · exact OnePoint.continuous_coe.comp (continuous_apply 1)

noncomputable def phi2 : OpenPartialHomeomorph Bl E where
  toFun x := ![fin2 x.1.2, x.1.1 1]
  invFun y := ⟨(![y 0 * y 1, y 1], sig (y 0)), by
    by_cases h : y 0 = 0
    · refine ⟨fun z hz => ?_, fun _ => by simp [h]⟩
      simp [sig, h] at hz
    · refine ⟨fun z hz => ?_, fun hz => ?_⟩
      · simp only [sig, h, if_false] at hz
        have := OnePoint.coe_injective hz
        subst this
        simp [h]
      · simp [sig, h] at hz⟩
  source := {x | x.1.2 ≠ ((0 : ℂ) : OnePoint ℂ)}
  target := univ
  map_source' := fun _ _ => mem_univ _
  map_target' := fun y _ => by
    change sig (y 0) ≠ _
    by_cases h : y 0 = 0
    · simp [sig, h]
    · simp [sig, h]
  left_inv' := by
    rintro ⟨⟨p, w⟩, h⟩ hx
    obtain ⟨h1, h2⟩ := h
    change w ≠ _ at hx
    induction w using OnePoint.rec with
    | infty =>
      have := h2 rfl
      simp only at this
      apply Subtype.ext
      simp only [fin2, OnePoint.elim_infty]
      ext i
      · fin_cases i <;> simp [this]
      · simp [sig]
    | coe z =>
      have hz : z ≠ 0 := fun h => hx (by rw [h])
      have := h1 z rfl
      simp only at this
      apply Subtype.ext
      simp only [fin2, OnePoint.elim_some]
      ext i
      · fin_cases i
        · simp [this, hz]
        · simp
      · simp [sig, hz]
  right_inv' := by
    intro y _
    ext i; fin_cases i
    · by_cases h : y 0 = 0 <;> simp [fin2, sig, h]
    · simp
  open_source := by
    have : IsOpen {w : OnePoint ℂ | w ≠ ((0 : ℂ) : OnePoint ℂ)} := isOpen_ne
    exact this.preimage (continuous_snd.comp continuous_subtype_val)
  open_target := isOpen_univ
  continuousOn_toFun := by
    apply continuousOn_pi.2
    intro i
    fin_cases i
    · exact fin2_cont.comp (continuous_snd.comp continuous_subtype_val).continuousOn
        (fun x hx => hx)
    · exact ((continuous_apply 1).comp (continuous_fst.comp continuous_subtype_val)).continuousOn
  continuousOn_invFun := by
    apply Continuous.continuousOn
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · apply continuous_pi; intro i; fin_cases i
      · exact (continuous_apply 0).mul (continuous_apply 1)
      · exact continuous_apply 1
    · exact sig_cont.comp (continuous_apply 0)

open Classical in
noncomputable instance : ChartedSpace E Bl where
  atlas := {phi1, phi2}
  chartAt x := if x.1.2 = OnePoint.infty then phi2 else phi1
  mem_chart_source x := by
    by_cases h : x.1.2 = OnePoint.infty
    · simp only [h, if_true]; show x.1.2 ≠ _; rw [h]; exact OnePoint.infty_ne_coe _
    · simp only [h, if_false]; exact h
  chart_mem_atlas x := by
    by_cases h : x.1.2 = OnePoint.infty <;> simp [h]

open Classical in
lemma chartAt_def (x : Bl) :
    chartAt E x = if x.1.2 = OnePoint.infty then phi2 else phi1 := rfl

lemma phi1_symm_apply (y : E) : (phi1.symm y).1 =
    (![y 0, y 0 * y 1], ((y 1 : ℂ) : OnePoint ℂ)) := rfl

lemma phi2_symm_apply (y : E) : (phi2.symm y).1 =
    (![y 0 * y 1, y 1], sig (y 0)) := rfl

lemma phi1_apply (x : Bl) : phi1 x = ![x.1.1 0, fin1 x.1.2] := rfl
lemma phi2_apply (x : Bl) : phi2 x = ![fin2 x.1.2, x.1.1 1] := rfl

lemma phi1_source : phi1.source = {x | x.1.2 ≠ OnePoint.infty} := rfl
lemma phi2_source : phi2.source = {x | x.1.2 ≠ ((0 : ℂ) : OnePoint ℂ)} := rfl

lemma cd_inv1 : ContDiffOn ℂ ω (fun y : E => ![(y 1)⁻¹, y 0 * y 1]) {y | y 1 ≠ 0} := by
  apply contDiffOn_pi.2
  intro i; fin_cases i
  · exact ((contDiff_apply ℂ ℂ (1 : Fin 2)).contDiffOn).inv (fun y hy => hy)
  · exact ((contDiff_apply ℂ ℂ (0 : Fin 2)).mul (contDiff_apply ℂ ℂ (1 : Fin 2))).contDiffOn

lemma cd_inv2 : ContDiffOn ℂ ω (fun y : E => ![y 0 * y 1, (y 0)⁻¹]) {y | y 0 ≠ 0} := by
  apply contDiffOn_pi.2
  intro i; fin_cases i
  · exact ((contDiff_apply ℂ ℂ (0 : Fin 2)).mul (contDiff_apply ℂ ℂ (1 : Fin 2))).contDiffOn
  · exact ((contDiff_apply ℂ ℂ (0 : Fin 2)).contDiffOn).inv (fun y hy => hy)

instance : IsManifold 𝓘(ℂ, E) ω Bl := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  change e ∈ ({phi1, phi2} : Set _) at he
  change e' ∈ ({phi1, phi2} : Set _) at he'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
    preimage_id, Function.comp_id, Function.id_comp]
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · refine contDiffOn_id.congr (fun y hy => ?_)
    simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
    exact phi1.right_inv (mem_univ _)
  · apply cd_inv1.congr_mono
    · intro y hy
      simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
      rfl
    · intro y hy
      have := hy.2
      simp only [mem_preimage, phi2_source, mem_setOf_eq] at this
      change ((y 1 : ℂ) : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ) at this
      exact fun h => this (by rw [h])
  · apply cd_inv2.congr_mono
    · intro y hy
      have := hy.2
      simp only [mem_preimage, phi1_source, mem_setOf_eq] at this
      change sig (y 0) ≠ _ at this
      have h0 : y 0 ≠ 0 := fun h => this (by simp [sig, h])
      simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
      ext i; fin_cases i
      · rfl
      · show fin1 (sig (y 0)) = (y 0)⁻¹
        simp [fin1, sig, h0]
    · intro y hy
      have := hy.2
      simp only [mem_preimage, phi1_source, mem_setOf_eq] at this
      change sig (y 0) ≠ _ at this
      exact fun h => this (by simp [sig, h])
  · refine contDiffOn_id.congr (fun y hy => ?_)
    simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
    exact phi2.right_inv (mem_univ _)

instance : SecondCountableTopology Bl := by
  apply ChartedSpace.secondCountable_of_countable_cover E (s := {phi1.symm 0, phi2.symm 0})
  · apply eq_univ_of_forall
    intro x
    simp only [mem_insert_iff, mem_singleton_iff, iUnion_iUnion_eq_or_left, iUnion_iUnion_eq_left,
      mem_union]
    have c1 : chartAt E (phi1.symm 0) = phi1 := by
      rw [chartAt_def]; simp [phi1_symm_apply]
    have c2 : chartAt E (phi2.symm 0) = phi2 := by
      rw [chartAt_def]; simp [phi2_symm_apply, sig]
    rw [c1, c2, phi1_source, phi2_source]
    by_cases h : x.1.2 = OnePoint.infty
    · right; show x.1.2 ≠ _; rw [h]; exact OnePoint.infty_ne_coe _
    · left; exact h
  · exact (countable_singleton _).insert _



section Helpers
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

lemma cmd_of (φ : Bl → V) (x : Bl)
    (hd : ContDiffAt ℂ ω (φ ∘ (chartAt E x).symm) (chartAt E x x)) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, V) ω φ x := by
  rw [contMDiffAt_iff]
  refine ⟨?_, ?_⟩
  · have h1 : ContinuousAt ((φ ∘ (chartAt E x).symm) ∘ (chartAt E x)) x :=
      hd.continuousAt.comp ((chartAt E x).continuousAt (mem_chart_source E x))
    apply h1.congr
    filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x)] with z hz
    simp [(chartAt E x).left_inv hz]
  · simp only [mfld_simps]
    exact hd.contDiffWithinAt

lemma mfd_eq (φ : Bl → V) (x : Bl) (h : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, V) ω φ x) :
    mfderiv 𝓘(ℂ, E) 𝓘(ℂ, V) φ x = fderiv ℂ (φ ∘ (chartAt E x).symm) (chartAt E x x) := by
  rw [(h.mdifferentiableAt (by simp)).mfderiv]
  simp only [mfld_simps, writtenInExtChartAt, fderivWithin_univ]
  rfl

lemma surj_of {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {G : E → F} {h : F → E}
    {y : F} {e : E} (hey : h y = e) (hG : DifferentiableAt ℂ G e) (hh : DifferentiableAt ℂ h y)
    (hGh : ∀ᶠ v in 𝓝 y, G (h v) = v) : Function.Surjective (fderiv ℂ G e) := by
  subst hey
  have h1 := hG.hasFDerivAt.comp y hh.hasFDerivAt
  have h2 : HasFDerivAt (G ∘ h) (ContinuousLinearMap.id ℂ F) y :=
    (hasFDerivAt_id y).congr_of_eventuallyEq hGh
  have h3 := h1.unique h2
  intro v
  refine ⟨fderiv ℂ h y v, ?_⟩
  have := congrArg (fun L : F →L[ℂ] F => L v) h3
  simpa using this

end Helpers

lemma fin2_sig (s : ℂ) : fin2 (sig s) = s := by
  by_cases h : s = 0
  · simp [fin2, sig, h]
  · simp [fin2, sig, h]

def fB (x : Bl) : E := x.1.1

lemma cd1 : ContDiff ℂ ω (fun y : E => ![y 0, y 0 * y 1]) := by
  apply contDiff_pi.2; intro i; fin_cases i
  · exact contDiff_apply ℂ ℂ (0 : Fin 2)
  · exact (contDiff_apply ℂ ℂ (0 : Fin 2)).mul (contDiff_apply ℂ ℂ (1 : Fin 2))

lemma cd2 : ContDiff ℂ ω (fun y : E => ![y 0 * y 1, y 1]) := by
  apply contDiff_pi.2; intro i; fin_cases i
  · exact (contDiff_apply ℂ ℂ (0 : Fin 2)).mul (contDiff_apply ℂ ℂ (1 : Fin 2))
  · exact contDiff_apply ℂ ℂ (1 : Fin 2)

lemma fB_phi1 : fB ∘ phi1.symm = fun y : E => ![y 0, y 0 * y 1] := rfl
lemma fB_phi2 : fB ∘ phi2.symm = fun y : E => ![y 0 * y 1, y 1] := rfl

lemma chart_of_ne (x : Bl) (h : x.1.2 ≠ OnePoint.infty) : chartAt E x = phi1 := by
  rw [chartAt_def, if_neg h]
lemma chart_of_eq (x : Bl) (h : x.1.2 = OnePoint.infty) : chartAt E x = phi2 := by
  rw [chartAt_def, if_pos h]

lemma fB_smooth : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω fB := by
  intro x
  apply cmd_of
  by_cases h : x.1.2 = OnePoint.infty
  · rw [chart_of_eq x h, fB_phi2]; exact cd2.contDiffAt
  · rw [chart_of_ne x h, fB_phi1]; exact cd1.contDiffAt

lemma rel1 (x : Bl) (z : ℂ) (h : x.1.2 = (z : OnePoint ℂ)) : x.1.1 1 = z * x.1.1 0 :=
  x.2.1 z h
lemma rel2 (x : Bl) (h : x.1.2 = OnePoint.infty) : x.1.1 0 = 0 := x.2.2 h

/-- on the first chart, `p 1 = v * p 0` -/
lemma eq_chart1 (z : Bl) (hz : z.1.2 ≠ OnePoint.infty) : z.1.1 1 = fin1 z.1.2 * z.1.1 0 := by
  obtain ⟨⟨p, w⟩, hr⟩ := z
  induction w using OnePoint.rec with
  | infty => exact absurd rfl hz
  | coe c => exact hr.1 c rfl

lemma eq_chart2 (z : Bl) (hz : z.1.2 ≠ ((0 : ℂ) : OnePoint ℂ)) :
    z.1.1 0 = fin2 z.1.2 * z.1.1 1 := by
  obtain ⟨⟨p, w⟩, hr⟩ := z
  induction w using OnePoint.rec with
  | infty =>
    have h0 := hr.2 rfl
    simp only at h0
    simp [fin2, h0]
  | coe c =>
    have hc : c ≠ 0 := fun h => hz (by simp [h])
    have := hr.1 c rfl
    simp only at this
    simp [fin2, this, hc]

open OMA.S_mo_100026 in
lemma fe_eq (x : Bl) : fiberEquations (n := 2) fB x = fun z => fB z - fB x := by
  funext z
  simp [fiberEquations, chartAt_self_eq]

open OMA.S_mo_100026 in
lemma germs_refl {r : ℕ} (x : Bl) (g : Bl → (Fin r → ℂ)) : germsGeneratedBy (m := 2) x g g := by
  intro i
  refine ⟨fun j _ => if j = i then 1 else 0, fun j => contMDiffAt_const, ?_⟩
  exact Eventually.of_forall (fun z => by simp [ite_mul, Finset.sum_ite_eq'])

lemma fin1_comp : (fun z : Bl => fin1 z.1.2) ∘ phi1.symm = fun y : E => y 1 := rfl
lemma fin2_comp : (fun z : Bl => fin2 z.1.2) ∘ phi2.symm = fun y : E => y 0 := by
  funext y; exact fin2_sig (y 0)

lemma cmd_fin1 (x : Bl) (h : x.1.2 ≠ OnePoint.infty) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω (fun z : Bl => fin1 z.1.2) x := by
  apply cmd_of
  rw [chart_of_ne x h, fin1_comp]
  exact (contDiff_apply ℂ ℂ (1 : Fin 2)).contDiffAt

lemma cmd_fin2 (x : Bl) (h : x.1.2 = OnePoint.infty) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω (fun z : Bl => fin2 z.1.2) x := by
  apply cmd_of
  rw [chart_of_eq x h, fin2_comp]
  exact (contDiff_apply ℂ ℂ (0 : Fin 2)).contDiffAt

open OMA.S_mo_100026 in
lemma srf_a (x : Bl) (h0 : x.1.1 = 0) (h : x.1.2 ≠ OnePoint.infty) :
    smoothReducedFiberAt (m := 2) (n := 2) fB x := by
  have hx0 : x.1.1 0 = 0 := by rw [h0]; rfl
  have hx1 : x.1.1 1 = 0 := by rw [h0]; rfl
  have hcmd : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Fin 1 → ℂ) ω (fun z : Bl => fun _ : Fin 1 => z.1.1 0) x := by
    apply cmd_of
    rw [chart_of_ne x h]
    show ContDiffAt ℂ ω (fun y : E => fun _ : Fin 1 => y 0) _
    exact (contDiff_pi.2 (fun _ => contDiff_apply ℂ ℂ (0 : Fin 2))).contDiffAt
  refine ⟨1, fun z _ => z.1.1 0, by funext i; simp [hx0], hcmd, ?_, ?_, ?_⟩
  · rw [mfd_eq _ _ hcmd, chart_of_ne x h]
    refine surj_of (y := fun _ => 0) (h := fun a => ![a 0, fin1 x.1.2]) ?_ ?_ ?_ ?_
    · ext i; fin_cases i
      · show (0 : ℂ) = x.1.1 0; rw [hx0]
      · rfl
    · exact differentiableAt_pi.2 (fun _ => differentiableAt_apply (0 : Fin 2) _)
    · apply differentiableAt_pi.2; intro i; fin_cases i
      · exact (differentiableAt_apply (0 : Fin 1) _)
      · exact differentiableAt_const _
    · exact Eventually.of_forall (fun v => by funext i; fin_cases i; rfl)
  · intro i
    refine ⟨![fun _ => 1, fun _ => 0], fun j => by fin_cases j <;> exact contMDiffAt_const, ?_⟩
    refine Eventually.of_forall (fun z => ?_)
    rw [fe_eq]
    simp [Fin.sum_univ_two, fB, hx0]
  · intro i
    fin_cases i
    · refine ⟨fun _ _ => 1, fun j => contMDiffAt_const, Eventually.of_forall (fun z => ?_)⟩
      rw [fe_eq]
      simp [fB, hx0]
    · refine ⟨fun _ z => fin1 z.1.2, fun j => cmd_fin1 x h, ?_⟩
      have hs : phi1.source ∈ 𝓝 x := phi1.open_source.mem_nhds h
      filter_upwards [hs] with z hz
      rw [fe_eq]
      simp [fB, hx1, eq_chart1 z hz]

open OMA.S_mo_100026 in
lemma srf_b (x : Bl) (h0 : x.1.1 = 0) (h : x.1.2 = OnePoint.infty) :
    smoothReducedFiberAt (m := 2) (n := 2) fB x := by
  have hx0 : x.1.1 0 = 0 := by rw [h0]; rfl
  have hx1 : x.1.1 1 = 0 := by rw [h0]; rfl
  have hcmd : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Fin 1 → ℂ) ω (fun z : Bl => fun _ : Fin 1 => z.1.1 1) x := by
    apply cmd_of
    rw [chart_of_eq x h]
    show ContDiffAt ℂ ω (fun y : E => fun _ : Fin 1 => y 1) _
    exact (contDiff_pi.2 (fun _ => contDiff_apply ℂ ℂ (1 : Fin 2))).contDiffAt
  have hsrc : x.1.2 ≠ ((0 : ℂ) : OnePoint ℂ) := by rw [h]; exact OnePoint.infty_ne_coe _
  refine ⟨1, fun z _ => z.1.1 1, by funext i; simp [hx1], hcmd, ?_, ?_, ?_⟩
  · rw [mfd_eq _ _ hcmd, chart_of_eq x h]
    refine surj_of (y := fun _ => 0) (h := fun a => ![fin2 x.1.2, a 0]) ?_ ?_ ?_ ?_
    · ext i; fin_cases i
      · rfl
      · show (0 : ℂ) = x.1.1 1; rw [hx1]
    · exact differentiableAt_pi.2 (fun _ => differentiableAt_apply (1 : Fin 2) _)
    · apply differentiableAt_pi.2; intro i; fin_cases i
      · exact differentiableAt_const _
      · exact (differentiableAt_apply (0 : Fin 1) _)
    · exact Eventually.of_forall (fun v => by funext i; fin_cases i; rfl)
  · intro i
    refine ⟨![fun _ => 0, fun _ => 1], fun j => by fin_cases j <;> exact contMDiffAt_const, ?_⟩
    refine Eventually.of_forall (fun z => ?_)
    rw [fe_eq]
    simp [Fin.sum_univ_two, fB, hx1]
  · intro i
    fin_cases i
    · refine ⟨fun _ z => fin2 z.1.2, fun j => cmd_fin2 x h, ?_⟩
      have hs : phi2.source ∈ 𝓝 x := phi2.open_source.mem_nhds hsrc
      filter_upwards [hs] with z hz
      rw [fe_eq]
      simp [fB, hx0, eq_chart2 z hz]
    · refine ⟨fun _ _ => 1, fun j => contMDiffAt_const, Eventually.of_forall (fun z => ?_)⟩
      rw [fe_eq]
      simp [fB, hx1]

lemma fB_cont : Continuous fB := continuous_fst.comp continuous_subtype_val

lemma cmd_sub (x : Bl) (c : E) : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω (fun z : Bl => fB z - c) x := by
  apply cmd_of
  by_cases h : x.1.2 = OnePoint.infty
  · rw [chart_of_eq x h]
    show ContDiffAt ℂ ω (fun y : E => (fB ∘ phi2.symm) y - c) _
    rw [fB_phi2]; exact (cd2.sub contDiff_const).contDiffAt
  · rw [chart_of_ne x h]
    show ContDiffAt ℂ ω (fun y : E => (fB ∘ phi1.symm) y - c) _
    rw [fB_phi1]; exact (cd1.sub contDiff_const).contDiffAt

lemma surj_gen (x : Bl) (h0 : x.1.1 ≠ 0) (c : E) :
    Function.Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (fun z : Bl => fB z - c) x) := by
  rw [mfd_eq _ _ (cmd_sub x c)]
  by_cases h : x.1.2 = OnePoint.infty
  · have hx0 : x.1.1 0 = 0 := rel2 x h
    have hx1 : x.1.1 1 ≠ 0 := by
      intro h1; apply h0; ext i; fin_cases i
      · exact hx0
      · exact h1
    rw [chart_of_eq x h]
    show Function.Surjective (fderiv ℂ (fun y : E => (fB ∘ phi2.symm) y - c) (phi2 x))
    rw [fB_phi2]
    refine surj_of (y := fB x - c)
      (h := fun v : E => ![(v 0 + c 0) / (v 1 + c 1), v 1 + c 1]) ?_ ?_ ?_ ?_
    · ext i; fin_cases i
      · show ((x.1.1 - c) 0 + c 0) / ((x.1.1 - c) 1 + c 1) = fin2 x.1.2
        rw [h]; simp [fin2, hx0]
      · show (x.1.1 - c) 1 + c 1 = x.1.1 1
        simp
    · exact ((cd2.sub contDiff_const).differentiable (by simp)) _
    · apply differentiableAt_pi.2; intro i; fin_cases i
      · show DifferentiableAt ℂ (fun v : E => (v 0 + c 0) / (v 1 + c 1)) _
        have : (fun v : E => (v 0 + c 0) / (v 1 + c 1)) = fun v => (v 0 + c 0) * (v 1 + c 1)⁻¹ := by
          funext v; rw [div_eq_mul_inv]
        rw [this]
        exact ((differentiableAt_apply 0 _).add_const _).mul
          (((differentiableAt_apply 1 _).add_const _).inv (by simpa [fB] using hx1))
      · show DifferentiableAt ℂ (fun v : E => v 1 + c 1) _
        exact (differentiableAt_apply 1 _).add_const _
    · have hcont : Continuous (fun v : E => v 1 + c 1) :=
        (continuous_apply 1).add continuous_const
      have : ∀ᶠ v : E in 𝓝 (fB x - c), v 1 + c 1 ≠ 0 :=
        hcont.continuousAt.eventually_ne (by simpa [fB] using hx1)
      filter_upwards [this] with v hv
      ext i; fin_cases i
      · simp only [Pi.sub_apply]
        show (v 0 + c 0) / (v 1 + c 1) * (v 1 + c 1) - c 0 = v 0
        field_simp; ring
      · show (v 1 + c 1) - c 1 = v 1
        ring
  · have hr := eq_chart1 x h
    have hx0 : x.1.1 0 ≠ 0 := by
      intro h1; apply h0; ext i; fin_cases i
      · exact h1
      · show x.1.1 1 = 0
        rw [hr, h1, mul_zero]
    rw [chart_of_ne x h]
    show Function.Surjective (fderiv ℂ (fun y : E => (fB ∘ phi1.symm) y - c) (phi1 x))
    rw [fB_phi1]
    refine surj_of (y := fB x - c)
      (h := fun v : E => ![v 0 + c 0, (v 1 + c 1) / (v 0 + c 0)]) ?_ ?_ ?_ ?_
    · ext i; fin_cases i
      · show (x.1.1 - c) 0 + c 0 = x.1.1 0
        simp
      · show ((x.1.1 - c) 1 + c 1) / ((x.1.1 - c) 0 + c 0) = fin1 x.1.2
        simp only [Pi.sub_apply, sub_add_cancel]
        rw [hr]; field_simp
    · exact ((cd1.sub contDiff_const).differentiable (by simp)) _
    · apply differentiableAt_pi.2; intro i; fin_cases i
      · show DifferentiableAt ℂ (fun v : E => v 0 + c 0) _
        exact (differentiableAt_apply 0 _).add_const _
      · show DifferentiableAt ℂ (fun v : E => (v 1 + c 1) / (v 0 + c 0)) _
        have : (fun v : E => (v 1 + c 1) / (v 0 + c 0)) = fun v => (v 1 + c 1) * (v 0 + c 0)⁻¹ := by
          funext v; rw [div_eq_mul_inv]
        rw [this]
        exact ((differentiableAt_apply 1 _).add_const _).mul
          (((differentiableAt_apply 0 _).add_const _).inv (by simpa [fB] using hx0))
    · have hcont : Continuous (fun v : E => v 0 + c 0) :=
        (continuous_apply 0).add continuous_const
      have : ∀ᶠ v : E in 𝓝 (fB x - c), v 0 + c 0 ≠ 0 :=
        hcont.continuousAt.eventually_ne (by simpa [fB] using hx0)
      filter_upwards [this] with v hv
      ext i; fin_cases i
      · show (v 0 + c 0) - c 0 = v 0
        ring
      · show (v 0 + c 0) * ((v 1 + c 1) / (v 0 + c 0)) - c 1 = v 1
        field_simp; ring

open OMA.S_mo_100026 in
lemma srf_c (x : Bl) (h0 : x.1.1 ≠ 0) : smoothReducedFiberAt (m := 2) (n := 2) fB x := by
  refine ⟨2, fun z => fB z - fB x, by simp, cmd_sub x (fB x), surj_gen x h0 (fB x), ?_, ?_⟩
  · rw [fe_eq]; exact germs_refl x _
  · rw [fe_eq]; exact germs_refl x _

open OMA.S_mo_100026 in
lemma srf (x : Bl) : smoothReducedFiberAt (m := 2) (n := 2) fB x := by
  by_cases h0 : x.1.1 = 0
  · by_cases h : x.1.2 = OnePoint.infty
    · exact srf_b x h0 h
    · exact srf_a x h0 h
  · exact srf_c x h0

lemma preimage_compact (K : Set E) (hK : IsCompact K) : IsCompact (fB ⁻¹' K) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  set A1 : Set E := Metric.closedBall 0 (max R 1) ∩ (fun y : E => ![y 0, y 0 * y 1]) ⁻¹' K
  set A2 : Set E := Metric.closedBall 0 (max R 1) ∩ (fun y : E => ![y 0 * y 1, y 1]) ⁻¹' K
  have hA1 : IsCompact A1 := (isCompact_closedBall 0 _).inter_right (hK.isClosed.preimage cd1.continuous)
  have hA2 : IsCompact A2 := (isCompact_closedBall 0 _).inter_right (hK.isClosed.preimage cd2.continuous)
  have hB1 : IsCompact (phi1.symm '' A1) :=
    hA1.image_of_continuousOn (phi1.continuousOn_symm.mono (fun y _ => mem_univ y))
  have hB2 : IsCompact (phi2.symm '' A2) :=
    hA2.image_of_continuousOn (phi2.continuousOn_symm.mono (fun y _ => mem_univ y))
  refine (hB1.union hB2).of_isClosed_subset (hK.isClosed.preimage fB_cont) ?_
  intro x hx
  have hxR : ‖x.1.1‖ ≤ R := by
    have := hR hx
    rw [mem_closedBall_zero_iff] at this
    exact this
  have hR0 : 0 ≤ R := le_trans (norm_nonneg _) hxR
  have h0 : ‖x.1.1 0‖ ≤ max R 1 := le_trans (norm_le_pi_norm x.1.1 0) (le_trans hxR (le_max_left _ _))
  have h1 : ‖x.1.1 1‖ ≤ max R 1 := le_trans (norm_le_pi_norm x.1.1 1) (le_trans hxR (le_max_left _ _))
  have hK1 : fB (phi1.symm (phi1 x)) ∈ K → (phi1 x) ∈ A1 ∨ True := fun _ => Or.inr trivial
  clear hK1
  obtain ⟨⟨p, w⟩, hr⟩ := x
  induction w using OnePoint.rec with
  | infty =>
    right
    have hs : (⟨(p, OnePoint.infty), hr⟩ : Bl) ∈ phi2.source := by
      show OnePoint.infty ≠ _; exact OnePoint.infty_ne_coe _
    refine ⟨phi2 ⟨(p, OnePoint.infty), hr⟩, ⟨?_, ?_⟩, phi2.left_inv hs⟩
    · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_trans zero_le_one (le_max_right _ _))]
      intro i; fin_cases i
      · show ‖fin2 OnePoint.infty‖ ≤ _
        simp [fin2]
      · exact h1
    · show (fB ∘ phi2.symm) (phi2 ⟨(p, OnePoint.infty), hr⟩) ∈ K
      simp only [Function.comp_apply, phi2.left_inv hs]
      exact hx
  | coe z =>
    by_cases hz : ‖z‖ ≤ 1
    · left
      have hs : (⟨(p, (z : OnePoint ℂ)), hr⟩ : Bl) ∈ phi1.source := by
        show (z : OnePoint ℂ) ≠ _; exact OnePoint.coe_ne_infty _
      refine ⟨phi1 ⟨(p, (z : OnePoint ℂ)), hr⟩, ⟨?_, ?_⟩, phi1.left_inv hs⟩
      · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_trans zero_le_one (le_max_right _ _))]
        intro i; fin_cases i
        · exact h0
        · show ‖fin1 (z : OnePoint ℂ)‖ ≤ _
          exact le_trans hz (le_max_right _ _)
      · show (fB ∘ phi1.symm) (phi1 ⟨(p, (z : OnePoint ℂ)), hr⟩) ∈ K
        simp only [Function.comp_apply, phi1.left_inv hs]
        exact hx
    · right
      replace hz : 1 < ‖z‖ := lt_of_not_ge hz
      have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
      have hs : (⟨(p, (z : OnePoint ℂ)), hr⟩ : Bl) ∈ phi2.source := by
        show (z : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ)
        exact fun h => hz0 (OnePoint.coe_injective h)
      refine ⟨phi2 ⟨(p, (z : OnePoint ℂ)), hr⟩, ⟨?_, ?_⟩, phi2.left_inv hs⟩
      · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_trans zero_le_one (le_max_right _ _))]
        intro i; fin_cases i
        · show ‖fin2 (z : OnePoint ℂ)‖ ≤ _
          simp only [fin2, OnePoint.elim_some, norm_inv]
          exact le_trans (inv_le_one_of_one_le₀ hz.le) (le_max_right _ _)
        · exact h1
      · show (fB ∘ phi2.symm) (phi2 ⟨(p, (z : OnePoint ℂ)), hr⟩) ∈ K
        simp only [Function.comp_apply, phi2.left_inv hs]
        exact hx

lemma fiber_sub (x x' : Bl) (h : x.1.1 = x'.1.1) (hne : x.1.1 ≠ 0) : x = x' := by
  obtain ⟨⟨p, w⟩, hr⟩ := x
  obtain ⟨⟨p', w'⟩, hr'⟩ := x'
  simp only at h hne
  subst h
  apply Subtype.ext
  simp only [Prod.mk.injEq, true_and]
  have key : ∀ (z : ℂ) (w'' : OnePoint ℂ), Rel (p, (z : OnePoint ℂ)) → Rel (p, w'') →
      w'' = (z : OnePoint ℂ) := by
    intro z w'' h1 h2
    have e1 := h1.1 z rfl
    simp only at e1
    have hp0 : p 0 ≠ 0 := by
      intro h0; apply hne; ext i; fin_cases i
      · exact h0
      · show p 1 = 0; rw [e1, h0, mul_zero]
    induction w'' using OnePoint.rec with
    | infty => exact absurd (h2.2 rfl) hp0
    | coe z' =>
      have e2 := h2.1 z' rfl
      simp only at e2
      have : z' = z := mul_right_cancel₀ hp0 (e2.symm.trans e1)
      rw [this]
  induction w using OnePoint.rec with
  | infty =>
    induction w' using OnePoint.rec with
    | infty => rfl
    | coe z' => exact key z' _ hr' hr
  | coe z => exact (key z w' hr hr').symm

lemma fB_surj : Function.Surjective fB := by
  intro y
  by_cases h : y 0 = 0
  · refine ⟨phi2.symm ![0, y 1], ?_⟩
    ext i; fin_cases i
    · show (0 : ℂ) * y 1 = y 0; simp [h]
    · rfl
  · refine ⟨phi1.symm ![y 0, y 1 / y 0], ?_⟩
    ext i; fin_cases i
    · rfl
    · show y 0 * (y 1 / y 0) = y 1; field_simp

def iota (w : OnePoint ℂ) : Bl := ⟨((0 : E), w), by
  refine ⟨fun z _ => by simp, fun _ => rfl⟩⟩

lemma iota_cont : Continuous iota :=
  Continuous.subtype_mk (continuous_const.prodMk continuous_id) _

lemma fiber_zero : fB ⁻¹' {0} = range iota := by
  ext x
  simp only [mem_preimage, mem_singleton_iff, mem_range]
  constructor
  · intro hx
    refine ⟨x.1.2, ?_⟩
    apply Subtype.ext
    exact Prod.ext hx.symm rfl
  · rintro ⟨w, rfl⟩; rfl

lemma fibers (y : E) : IsCompact (fB ⁻¹' {y}) ∧ IsConnected (fB ⁻¹' {y}) := by
  refine ⟨preimage_compact _ isCompact_singleton, ?_⟩
  by_cases hy : y = 0
  · subst hy
    rw [fiber_zero]
    exact isConnected_range iota_cont
  · obtain ⟨x, hx⟩ := fB_surj y
    refine ⟨⟨x, hx⟩, Set.Subsingleton.isPreconnected ?_⟩
    intro a ha b hb
    have ha' : a.1.1 = y := ha
    have hb' : b.1.1 = y := hb
    exact fiber_sub a b (ha'.trans hb'.symm) (ha' ▸ hy)

lemma not_homeo :
    ¬ Nonempty ({x : Bl // fB x = 0} ≃ₜ {x : Bl // fB x = ![1, 0]}) := by
  rintro ⟨e⟩
  have hne : (![1, 0] : E) ≠ 0 := by
    intro h; have := congrFun h 0; simp at this
  have hsub : ∀ a b : {x : Bl // fB x = ![1, 0]}, a = b := by
    intro a b
    apply Subtype.ext
    apply fiber_sub
    · exact a.2.trans b.2.symm
    · have : a.1.1.1 = ![1, 0] := a.2
      rw [this]; exact hne
  let a : {x : Bl // fB x = 0} := ⟨iota ((0 : ℂ) : OnePoint ℂ), rfl⟩
  let b : {x : Bl // fB x = 0} := ⟨iota OnePoint.infty, rfl⟩
  have hab : a ≠ b := by
    intro h
    have := congrArg (fun t : {x : Bl // fB x = 0} => t.1.1.2) h
    simp only [a, b, iota] at this
    exact OnePoint.coe_ne_infty _ this
  exact hab (e.injective (hsub _ _))

end B100026
end

theorem OMA.solution : type_of% @OMA.S_mo_100026.main := by
  refine ⟨2, 2, B100026.Bl, B100026.E, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, B100026.fB, B100026.fB_smooth, ?_, B100026.fB_surj, B100026.fibers,
    B100026.srf, 0, ![1, 0], ?_, B100026.not_homeo⟩
  · exact isProperMap_iff_isCompact_preimage.2
      ⟨B100026.fB_cont, fun K hK => B100026.preimage_compact K hK⟩
  · intro x hx
    have h0 : x.1.1 ≠ 0 := by
      have : x.1.1 = ![1, 0] := hx
      rw [this]; intro h; have := congrFun h 0; simp at this
    have := B100026.surj_gen x h0 0
    rwa [show (fun z => B100026.fB z - 0) = B100026.fB from funext fun z => sub_zero _] at this
