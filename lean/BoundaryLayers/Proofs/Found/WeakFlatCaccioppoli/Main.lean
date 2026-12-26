/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.Shared
import BoundaryLayers.Proofs.Found.FlatWeakTestApproximation.FlatTests
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Weak flat Caccioppoli. SLN L397–416, L459–474 and L8693–8707. -/

open MeasureTheory Set Filter Metric Function
open scoped ContDiff ENNReal NNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem norm_toLp_two {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {v : X → E} (hv : MemLp v 2 μ) : ‖hv.toLp v‖ = normLp 2 μ v := by
  rw [Lp.norm_toLp, normLp, ← toReal_eLpNorm, show exponent 2 = 2 by norm_num [exponent]]

private theorem pairing_toLp {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure X} {a v : X → E}
    (ha : MemLp a 2 μ) (hv : MemLp v 2 μ) :
    inner ℝ (ha.toLp a) (hv.toLp v) = ∫ x, inner ℝ (a x) (v x) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha.coeFn_toLp, hv.coeFn_toLp] with x hx hy
  rw [hx, hy]

private theorem pairing_tendsto {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure X} {a v : X → E} {w : ℕ → X → E}
    (ha : MemLp a 2 μ) (hv : MemLp v 2 μ) (hw : ∀ j, MemLp (w j) 2 μ)
    (h : Tendsto (fun j => normLp 2 μ (w j - v)) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, inner ℝ (a x) (w j x) ∂μ) atTop
      (𝓝 (∫ x, inner ℝ (a x) (v x) ∂μ)) := by
  have hl : Tendsto (fun j => (hw j).toLp (w j)) atTop (𝓝 (hv.toLp v)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    simpa only [← MemLp.toLp_sub, norm_toLp_two] using h
  have hc : Continuous (fun z : Lp E 2 μ => inner ℝ (ha.toLp a) z) :=
    continuous_const.inner continuous_id
  simpa only [Function.comp_def, pairing_toLp] using hc.continuousAt.tendsto.comp hl

private theorem cutoff_identity {q : ℕ} {flat : Bool} {bc : BoundaryCondition} {R r : ℝ}
    (hr : 0 < r) (hrR : r < R) {A : Coeff (q + 1) m} {f u v : Field (q + 1) m}
    {G W Z : FluxField (q + 1) m}
    (hP : PatchWeakEquation bc (flatRegion q flat) 0 R A f G u W) :
    let D := flatRegion q flat
    let K := D ∩ ball 0 R
    let μ := volume.restrict K
    MemLp (actOnGradient A W) 2 μ → MemLp f 2 μ → MemLp G 2 μ →
    HasWeakGradientOn K v Z →
    (bc = .dirichlet → HasWeakGradientOn (ball 0 R) (D.indicator v) (D.indicator Z)) →
    v =ᵐ[volume.restrict (K \ closedBall 0 r)] 0 →
    Z =ᵐ[volume.restrict (K \ closedBall 0 r)] 0 →
    (∫ x in K, inner ℝ (actOnGradient A W x) (Z x)) =
      (∫ x in K, inner ℝ (f x) (v x)) + ∫ x in K, inner ℝ (G x) (Z x) := by
  intro D K μ hA hf hG hv hvD hvs hZs
  obtain ⟨φ, hφ, hc⟩ := FlatWeakTestDensity.proof flat bc R r hr hrR v Z hv hvD hvs hZs
  have hc₁ : Tendsto (fun j => normLp 2 μ (φ j - v)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => lpNorm_nonneg) (fun _ => le_add_of_nonneg_right lpNorm_nonneg) hc
  have hc₂ : Tendsto (fun j => normLp 2 μ (gradVec (φ j) - Z)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => lpNorm_nonneg) (fun _ => le_add_of_nonneg_left lpNorm_nonneg) hc
  have h₁ := pairing_tendsto hA hv.2.1 (fun j => (hφ j).2.2.2) hc₂
  have h₂ := pairing_tendsto hf hv.1 (fun j => (hφ j).2.2.1) hc₁
  have h₃ := pairing_tendsto hG hv.2.1 (fun j => (hφ j).2.2.2) hc₂
  exact tendsto_nhds_unique h₁ ((h₂.add h₃).congr fun j =>
    (hP.2.2 (φ j) (hφ j).1 (hφ j).2.1).2.2.2.symm)

private theorem test_zero {φ : Field d m} {x : Point d} (hx : x ∉ tsupport φ) :
    φ x = 0 ∧ (∀ i, derivCoord i φ x = 0) ∧ gradVec φ x = 0 := by
  have he := notMem_tsupport_iff_eventuallyEq.mp hx
  have hd : fderiv ℝ φ x = 0 := by rw [he.fderiv_eq]; simp
  exact ⟨he.eq_of_nhds, fun i => by simp [derivCoord, hd], by ext p; simp [gradVec, vec, derivCoord, hd]⟩

private theorem weak_restrict {S T : Set (Point d)} (hT : MeasurableSet T) (hST : S ⊆ T)
    {u : Field d m} {W : FluxField d m} (h : HasWeakGradientOn T u W) :
    HasWeakGradientOn S u W := by
  have hμ := Measure.restrict_mono (μ := (volume : Measure (Point d))) hST le_rfl
  refine ⟨h.1.mono_measure hμ, h.2.1.mono_measure hμ, fun i φ hφ => ?_⟩
  obtain ⟨h₁, h₂, he⟩ := h.2.2 i φ ⟨hφ.1, hφ.2.1, fun hb => (hφ.2.2 hb).trans hST⟩
  have hz (x : Point d) (hx : x ∈ T \ S) := test_zero (φ := φ) (fun hp => hx.2 (hφ.2.2 rfl hp))
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hT hST (fun x hx => by
        rw [(hz x hx).2.1 i, inner_zero_right]),
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hT hST (fun x hx => by
        rw [(hz x hx).1, inner_zero_right])] at he
  exact ⟨h₁.mono_measure hμ, h₂.mono_measure hμ, he⟩

private theorem patch_restrict {bc : BoundaryCondition} {D : Set (Point d)} (hD : MeasurableSet D)
    {R s : ℝ} (hsR : s ≤ R) {A : Coeff d m} {f u : Field d m} {G W : FluxField d m}
    (h : PatchWeakEquation bc D 0 R A f G u W) : PatchWeakEquation bc D 0 s A f G u W := by
  have hb := ball_subset_ball (x := (0 : Point d)) hsR
  have hST := inter_subset_inter_right D hb
  have hT : MeasurableSet (D ∩ ball 0 R) := hD.inter measurableSet_ball
  refine ⟨weak_restrict hT hST h.1, fun hc => weak_restrict measurableSet_ball hb (h.2.1 hc),
    fun φ hφ hφs => ?_⟩
  obtain ⟨h₁, h₂, h₃, he⟩ := h.2.2 φ hφ (hφs.trans hb)
  have hz (x : Point d) (hx : x ∈ (D ∩ ball 0 R) \ (D ∩ ball 0 s)) :=
    test_zero (φ := φ) (fun hp => hx.2 ⟨hx.1.1, hφs hp⟩)
  unfold volumeLoad gradientPair at he
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hT hST (fun x hx => by
        rw [(hz x hx).2.2, inner_zero_right]),
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hT hST (fun x hx => by
        rw [(hz x hx).1, inner_zero_right]),
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hT hST (fun x hx => by
        rw [(hz x hx).2.2, inner_zero_right])] at he
  have hμ := Measure.restrict_mono (μ := (volume : Measure (Point d))) hST le_rfl
  exact ⟨h₁.mono_measure hμ, h₂.mono_measure hμ, h₃.mono_measure hμ, he⟩

private theorem radial_cutoff :
    ∃ L : ℝ, 0 < L ∧ ∀ {s R : ℝ}, 0 < s → s < R →
      ∃ η : Point d → ℝ, ContDiff ℝ ∞ η ∧
        (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧ (∀ x ∈ ball 0 s, η x = 1) ∧
        (∀ x ∉ closedBall 0 ((s + R) / 2), η x = 0) ∧
        ∀ x, ‖fderiv ℝ η x‖ ≤ L * (R - s)⁻¹ := by
  let g := Real.smoothTransition
  have hg : ContDiff ℝ ∞ g := Real.smoothTransition.contDiff
  have hg' := hg.continuous_fderiv (by simp)
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image hg').isBounded.exists_norm_le
  let C : ℝ≥0 := ⟨max 1 B, zero_le_one.trans (le_max_left _ _)⟩
  have hC : 0 < (C : ℝ) := zero_lt_one.trans_le (le_max_left _ _)
  have hLip : LipschitzWith C g := by
    apply lipschitzWith_of_nnnorm_fderiv_le (hg.differentiable (by simp))
    intro x
    change ‖fderiv ℝ g x‖ ≤ (C : ℝ)
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · exact (hB _ ⟨x, hx, rfl⟩).trans (le_max_right _ _)
    · have hc : fderiv ℝ g x = 0 := by
        by_cases hx0 : x < 0
        · have he : g =ᶠ[𝓝 x] (fun _ => 0) :=
            by
              filter_upwards [isOpen_Iio.mem_nhds (show x ∈ Iio (0 : ℝ) from hx0)] with y hy
              exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
          rw [he.fderiv_eq]; simp
        · have hx1 : 1 < x := lt_of_not_ge fun h => hx ⟨le_of_not_gt hx0, h⟩
          have he : g =ᶠ[𝓝 x] (fun _ => 1) :=
            by
              filter_upwards [isOpen_Ioi.mem_nhds (show x ∈ Ioi (1 : ℝ) from hx1)] with y hy
              exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
          rw [he.fderiv_eq]; simp
      simp [hc]
  refine ⟨2 * C, by positivity, fun {s R} hs hsR => ?_⟩
  let r := (s + R) / 2
  have hGap : 0 < r - s := by dsimp [r]; linarith
  let a : Point d → ℝ := fun x => (r - ‖x‖) / (r - s)
  let η := g ∘ a
  have hone (x : Point d) (hx : x ∈ ball 0 s) : η x = 1 := by
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ hGap, one_mul]
    have hn : ‖x‖ < s := mem_ball_zero_iff.mp hx
    linarith
  refine ⟨η, contDiff_iff_contDiffAt.2 fun x => ?_, fun x => ⟨Real.smoothTransition.nonneg _,
    Real.smoothTransition.le_one _⟩, hone, fun x hx => ?_, fun x => ?_⟩
  · by_cases hx : x = 0
    · subst x
      have he : η =ᶠ[𝓝 (0 : Point d)] (fun _ => 1) :=
        by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hs (x := (0 : Point d)))] with y hy
          exact hone y hy
      exact contDiffAt_const.congr_of_eventuallyEq he
    · apply hg.contDiffAt.comp x
      exact (contDiffAt_const.sub (contDiffAt_id.norm ℝ (by simpa using hx))).div
        contDiffAt_const hGap.ne'
  · apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge fun h =>
      hx (mem_closedBall_zero_iff.mpr h))) hGap.le
  · apply norm_fderiv_le_of_lip' ℝ (by positivity)
    refine Eventually.of_forall fun y => (hLip.norm_sub_le (a y) (a x)).trans ?_
    have ha : a y - a x = (r - s)⁻¹ * (‖x‖ - ‖y‖) := by dsimp [a]; ring
    rw [ha, norm_mul, Real.norm_eq_abs ((r - s)⁻¹), abs_of_pos (inv_pos.mpr hGap)]
    have h := (abs_norm_sub_norm_le x y)
    rw [← Real.norm_eq_abs, norm_sub_rev x y] at h
    have hh : (r - s)⁻¹ = 2 * (R - s)⁻¹ := by
      rw [show r - s = (R - s) / 2 by dsimp [r]; ring, inv_div]
      ring
    rw [hh]
    calc
      _ ≤ (C : ℝ) * (2 * (R - s)⁻¹ * ‖y - x‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) C.coe_nonneg
      _ = _ := by ring

private theorem inner_integrable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure X} {v w : X → E}
    (hv : MemLp v 2 μ) (hw : MemLp w 2 μ) :
    Integrable (fun x => inner ℝ (v x) (w x)) μ :=
  (L2.integrable_inner (hv.toLp v) (hw.toLp w)).congr <|
    by
      filter_upwards [hv.coeFn_toLp, hw.coeFn_toLp] with x hx hy
      rw [hx, hy]

private theorem boundedLp {X E F : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ E] {μ : Measure X} {v : X → E} {w : X → F}
    {C : ℝ} (hC : 0 ≤ C) (hv : MemLp v 2 μ) (hw : AEStronglyMeasurable w μ)
    (h : ∀ᵐ x ∂μ, ‖w x‖ ≤ C * ‖v x‖) :
    MemLp w 2 μ ∧ normLp 2 μ w ≤ C * normLp 2 μ v := by
  refine ⟨hv.of_le_mul hw h, ?_⟩
  have he : eLpNorm w 2 μ ≤ eLpNorm (C • v) 2 μ := by
    apply eLpNorm_mono_ae hw
    filter_upwards [h] with x hx
    simpa only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hC] using hx
  have ht := ENNReal.toReal_mono (hv.const_smul C).eLpNorm_ne_top he
  have ht' : normLp 2 μ w ≤ normLp 2 μ (C • v) := by
    simpa only [normLp, ← toReal_eLpNorm, show exponent 2 = 2 by norm_num [exponent]] using ht
  simpa only [normLp, lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs,
    abs_of_nonneg hC] using ht'

private theorem multiplierLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure (Point d)} {v : Point d → E} {a : Point d → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hv : MemLp v 2 μ) (ha : Continuous a) (h : ∀ x, ‖a x‖ ≤ C) :
    MemLp (a • v) 2 μ ∧ normLp 2 μ (a • v) ≤ C * normLp 2 μ v :=
  boundedLp hC hv (ha.aestronglyMeasurable.smul hv.aestronglyMeasurable)
    (.of_forall fun x => by
      change ‖a x • v x‖ ≤ _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg (v x)))

private def outer (a : Point d →L[ℝ] ℝ) (v : Value m) : Vec (Fin d × Fin m) :=
  vec fun (i, α) => a (basis i) * v α

private theorem norm_vec_le_sum {I : Type*} [Fintype I] (v : Vec I) :
    ‖v‖ ≤ ∑ i, ‖v i‖ := by
  let b := EuclideanSpace.basisFun I ℝ
  calc
    ‖v‖ = ‖∑ i, v i • b i‖ := congrArg norm (b.sum_repr v).symm
    _ ≤ ∑ i, ‖v i • b i‖ := norm_sum_le _ _
    _ = _ := Finset.sum_congr rfl fun i _ => by rw [norm_smul, b.orthonormal.norm_eq_one, mul_one]

private theorem measurable_vec {I : Type*} [Fintype I] {μ : Measure (Point d)}
    {v : Point d → Vec I} (h : ∀ i, AEMeasurable (fun x => v x i) μ) :
    AEStronglyMeasurable v μ :=
  (PiLp.continuous_toLp 2 (fun _ : I => ℝ)).measurable.comp_aemeasurable
    (AEMeasurable.of_eval h) |>.aestronglyMeasurable

private theorem outerLp {μ : Measure (Point d)}
    {v : Field d m} {η : Point d → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hv : MemLp v 2 μ) (ha : Continuous (fderiv ℝ η))
    (hd : ∀ x, ‖fderiv ℝ η x‖ ≤ L) :
    MemLp (fun x => (2 : ℝ) • outer (fderiv ℝ η x) (v x)) 2 μ ∧
      normLp 2 μ (fun x => (2 : ℝ) • outer (fderiv ℝ η x) (v x)) ≤
        (2 * ((d : ℝ) * m) * L) * normLp 2 μ v := by
  apply boundedLp (by positivity) hv
  · apply measurable_vec
    intro i
    exact aemeasurable_const.mul (((ha.clm_apply continuous_const).measurable.aemeasurable).mul
      ((PiLp.continuous_apply 2 _ i.2).measurable.comp_aemeasurable hv.aemeasurable))
  · refine .of_forall fun x => ?_
    rw [norm_smul, Real.norm_ofNat]
    have hh (i : Fin d) : ‖fderiv ℝ η x (basis i)‖ ≤ L := by
      have hbi : ‖basis i‖ = 1 := by simp [basis]
      simpa only [hbi, mul_one] using ((fderiv ℝ η x).le_opNorm (basis i)).trans
        (mul_le_mul_of_nonneg_right (hd x) (norm_nonneg _))
    calc
      _ ≤ 2 * ∑ i, ‖outer (fderiv ℝ η x) (v x) i‖ :=
        mul_le_mul_of_nonneg_left (norm_vec_le_sum _) (by norm_num)
      _ ≤ 2 * ∑ _i : Fin d × Fin m, L * ‖v x‖ := by
        gcongr with i
        change ‖fderiv ℝ η x (basis i.1) * v x i.2‖ ≤ _
        rw [norm_mul]
        exact mul_le_mul (hh i.1) (PiLp.norm_apply_le _ _) (norm_nonneg _) hL
      _ = _ := by simp [Fintype.card_prod, Nat.cast_mul]; ring

private theorem squared_cutoff_weak {K : Set (Point d)} {u : Field d m} {W : FluxField d m}
    (hw : HasWeakGradientOn K u W) {η : Point d → ℝ} (hη : ContDiff ℝ ∞ η)
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) {L : ℝ} (hL : 0 ≤ L)
    (hηd : ∀ x, ‖fderiv ℝ η x‖ ≤ L) :
    HasWeakGradientOn K (fun x => η x ^ 2 • u x)
      (fun x => η x • (η x • W x + (2 : ℝ) • outer (fderiv ℝ η x) (u x))) := by
  let μ := volume.restrict K
  let a : Point d → ℝ := fun x => η x ^ 2
  let v := a • u
  let Z : FluxField d m := fun x => η x • (η x • W x + (2 : ℝ) • outer (fderiv ℝ η x) (u x))
  have ha : ContDiff ℝ ∞ a := hη.pow 2
  have hηb (x : Point d) : ‖η x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hη01 x).1]
    exact (hη01 x).2
  have hab (x : Point d) : ‖a x‖ ≤ 1 := by
    simpa only [a, norm_pow, one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hηb x) 2
  have hX := (multiplierLp zero_le_one hw.2.1 hη.continuous hηb).1
  have hY := (outerLp hL hw.1 (hη.continuous_fderiv (by simp)) hηd).1
  have hZ : MemLp Z 2 μ := (multiplierLp zero_le_one (hX.add hY) hη.continuous hηb).1
  have hv : MemLp v 2 μ := (multiplierLp zero_le_one hw.1 ha.continuous hab).1
  refine ⟨hv, hZ, fun i φ hφ => ?_⟩
  have hda (x : Point d) : derivCoord i a x = 2 * η x * derivCoord i η x := by
    unfold derivCoord
    rw [((hη.differentiable (by simp) x).hasFDerivAt.pow 2).fderiv]
    simp [smul_eq_mul]
  have hi : ‖basis i‖ = 1 := by simp [basis]
  have hdb (x : Point d) : ‖derivCoord i a x‖ ≤ 2 * L := by
    have hj : ‖derivCoord i η x‖ ≤ L := by
      simpa only [derivCoord, hi, mul_one] using ((fderiv ℝ η x).le_opNorm (basis i)).trans
        (mul_le_mul_of_nonneg_right (hηd x) (norm_nonneg _))
    rw [hda, norm_mul, norm_mul, Real.norm_ofNat]
    simpa only [mul_one] using mul_le_mul
      (mul_le_mul_of_nonneg_left (hηb x) (by norm_num : (0 : ℝ) ≤ 2)) hj (norm_nonneg _) (by positivity)
  have hφa : EnergyTest .dirichlet K (a • φ) :=
    ⟨ha.smul hφ.1, HasCompactSupport.smul_left (f := a) hφ.2.1,
      fun hb => (tsupport_smul_subset_right a φ).trans (hφ.2.2 hb)⟩
  obtain ⟨_, hright, he⟩ := hw.2.2 i (a • φ) hφa
  have hφ₂ : MemLp φ 2 μ :=
    hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
  have hφd : MemLp (derivCoord i φ) 2 μ := by
    apply ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    apply hφ.2.1.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport φ)
    intro x hx
    exact by_contradiction fun h => hx ((test_zero h).2.1 i)
  have hc := (multiplierLp (by positivity : 0 ≤ 2 * L) hw.1
    ((ha.continuous_fderiv (by simp)).clm_apply continuous_const) hdb).1
  have hleft := inner_integrable hv hφd
  have hcross := inner_integrable hc hφ₂
  have hd (x : Point d) : derivCoord i (a • φ) x =
      a x • derivCoord i φ x + derivCoord i a x • φ x := by
    unfold derivCoord
    rw [((ha.differentiable (by simp) x).hasFDerivAt.smul
      (hφ.1.differentiable (by simp) x).hasFDerivAt).fderiv]
    rfl
  have hz (x : Point d) : fluxRow Z i x =
      a x • fluxRow W i x + derivCoord i a x • u x := by
    rw [hda]
    ext α
    simp only [Z, a, fluxRow, outer, vec, WithLp.ofLp_toLp, PiLp.smul_apply, PiLp.add_apply,
      smul_eq_mul, derivCoord]
    ring
  have hmove (c : ℝ) (b w : Value m) : inner ℝ b (c • w) = inner ℝ (c • b) w := by
    rw [real_inner_smul_left, real_inner_smul_right]
  change Integrable (fun x => inner ℝ (v x) (derivCoord i φ x)) μ ∧
    Integrable (fun x => inner ℝ (fluxRow Z i x) (φ x)) μ ∧ _
  have heq : (fun x => inner ℝ (fluxRow Z i x) (φ x)) =
      fun x => inner ℝ (fluxRow W i x) ((a • φ) x) +
        inner ℝ ((derivCoord i a • u) x) (φ x) := by
    funext x
    rw [hz, inner_add_left]
    change _ = inner ℝ (fluxRow W i x) (a x • φ x) + _
    rw [hmove]
    rfl
  refine ⟨hleft, heq ▸ hright.add hcross, ?_⟩
  simp only [hd, inner_add_right, hmove] at he
  change Integrable (fun x => inner ℝ (derivCoord i a x • u x) (φ x)) μ at hcross
  change (∫ x, inner ℝ (v x) (derivCoord i φ x) +
    inner ℝ (derivCoord i a x • u x) (φ x) ∂μ) =
    -(∫ x, inner ℝ (fluxRow W i x) ((a • φ) x) ∂μ) at he
  rw [integral_add hleft hcross] at he
  change (∫ x, inner ℝ (v x) (derivCoord i φ x) ∂μ) =
    -(∫ x, inner ℝ (fluxRow Z i x) (φ x) ∂μ)
  rw [heq]
  change _ = -(∫ x, inner ℝ (fluxRow W i x) ((a • φ) x) +
    inner ℝ (derivCoord i a x • u x) (φ x) ∂μ)
  rw [integral_add hright hcross]
  linarith only [he]

private theorem coefficientLp {K : Set (Point d)} (hK : MeasurableSet K) {M : ℝ} (hM : 0 ≤ M)
    {A : Coeff d m} (hA : ∀ i j α β, ContinuousOn (fun x => A x i j α β) K)
    (hAb : ScaledCoeffBound 0 1 K M A) {W : FluxField d m}
    (hW : MemLp W 2 (volume.restrict K)) :
    MemLp (actOnGradient A W) 2 (volume.restrict K) ∧
      normLp 2 (volume.restrict K) (actOnGradient A W) ≤
        ((d : ℝ) * m) ^ 2 * M * normLp 2 (volume.restrict K) W := by
  apply boundedLp (by positivity) hW
  · apply measurable_vec
    intro i
    change AEMeasurable (fun x => ∑ j, ∑ β, A x i.1 j i.2 β * W x (j, β)) _
    apply Finset.aemeasurable_fun_sum
    intro j _
    apply Finset.aemeasurable_fun_sum
    intro β _
    exact (aemeasurable_restrict_of_measurable_subtype hK
      (hA i.1 j i.2 β).domRestrict.measurable).mul
      ((PiLp.continuous_apply 2 _ (j, β)).measurable.comp_aemeasurable hW.aemeasurable)
  · filter_upwards [ae_restrict_mem (μ := volume) hK] with x hx
    have hentry (i j α β) : ‖A x i j α β * W x (j, β)‖ ≤ M * ‖W x‖ := by
      have hb : ‖A x i j α β‖ ≤ M := by simpa using hAb i j α β 0 (le_refl 0) x hx
      rw [norm_mul]
      exact mul_le_mul hb (PiLp.norm_apply_le (W x) (j, β)) (norm_nonneg _) hM
    calc
      _ ≤ ∑ i, ‖actOnGradient A W x i‖ := norm_vec_le_sum _
      _ ≤ ∑ _i : Fin d × Fin m, ∑ _j : Fin d, ∑ _β : Fin m, M * ‖W x‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        change ‖∑ j, ∑ β, A x i.1 j i.2 β * W x (j, β)‖ ≤ _
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => hentry _ j _ β))
      _ = _ := by simp [Fintype.card_prod, Nat.cast_mul]; ring

private theorem coefficient_coercive {A : Coeff d m} {ell : ℝ}
    (hA : Elliptic ell A) (x : Point d) (W : FluxField d m) :
    ell * ‖W x‖ ^ 2 ≤ inner ℝ (actOnGradient A W x) (W x) := by
  have h := (hA.2 x fun i α => W x (i, α)).1
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type]
  change ell * (∑ i, ∑ α, W x (i, α) ^ 2) ≤
    ∑ i, ∑ α, W x (i, α) * (∑ j, ∑ β, A x i j α β * W x (j, β))
  simp only [gradientNormSq] at h
  refine h.trans_eq ?_
  unfold energyForm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  simp only [Finset.mul_sum, mul_assoc]

private theorem coefficient_smul (A : Coeff d m) (x : Point d) (a : ℝ) (W : FluxField d m) :
    actOnGradient A (fun y => a • W y) x = a • actOnGradient A W x := by
  ext ⟨i, α⟩
  simp only [actOnGradient, vec, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => by ring

private theorem pairing_upper {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure X} {v w : X → E}
    (hv : MemLp v 2 μ) (hw : MemLp w 2 μ) :
    |∫ x, inner ℝ (v x) (w x) ∂μ| ≤ normLp 2 μ v * normLp 2 μ w := by
  rw [← pairing_toLp hv hw, ← norm_toLp_two hv, ← norm_toLp_two hw]
  exact abs_real_inner_le_norm _ _

private theorem integral_norm_squared {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure X} {v : X → E}
    (hv : MemLp v 2 μ) :
    (∫ x, ‖v x‖ ^ 2 ∂μ) = normLp 2 μ v ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, ← pairing_toLp hv hv]
  rw [real_inner_self_eq_norm_sq, norm_toLp_two]

private theorem absorb {ell B b n x y z F G : ℝ}
    (hell : 0 < ell) (hB : 0 ≤ B) (hb : 0 ≤ b) (hn : 0 ≤ n) (hx : 0 ≤ x)
    (hy : y ≤ b * n) (hz : z ≤ x + y) (hF : F ≤ n ^ 2) (hG : G ≤ n)
    (hz0 : 0 ≤ z) (h : ell * x ^ 2 ≤ F + G * z + B * x * y) :
    x ≤ max 1 ((2 + b + B * b) / ell) * n := by
  by_cases hxn : x ≤ n
  · exact hxn.trans (le_mul_of_one_le_left hn (le_max_left _ _))
  · have hnx := (lt_of_not_ge hxn).le
    have hx0 := hn.trans_lt (lt_of_not_ge hxn)
    have hz' : z ≤ (1 + b) * x := by
      have hy' := hy.trans (mul_le_mul_of_nonneg_left hnx hb)
      linarith only [hz, hy']
    have h1 := mul_le_mul_of_nonneg_left hnx hn
    have h2 := mul_le_mul_of_nonneg_right hG hz0
    have h3 := mul_le_mul_of_nonneg_left hz' hn
    have h4 := mul_le_mul_of_nonneg_left hy (mul_nonneg hB hx)
    have h5 : ell * x ^ 2 ≤ (2 + b + B * b) * n * x := by
      linear_combination h + hF + h1 + h2 + h3 + h4
    have h6 : x ≤ ((2 + b + B * b) / ell) * n := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hell).2
      apply le_of_mul_le_mul_right _ hx0
      linear_combination h5
    exact h6.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hn)

/-- SLN L459–474 and L8693–8707, with the volume and flux sources in the patch equation. -/
public theorem FlatWeakCaccioppoli.proof : FlatWeakCaccioppoli.Stmt := by
  intro q m ell M hell hM
  obtain ⟨L, hL, hcut⟩ := radial_cutoff (d := q + 1)
  let B : ℝ := ((((q + 1 : ℕ) : ℝ) * m) ^ 2) * M
  let b : ℝ := 2 * (((q + 1 : ℕ) : ℝ) * m) * L
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  refine ⟨max 1 ((2 + b + B * b) / ell), zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro flat bc R s A f u G W D μ hs hsR hA hAs hAb hf hG hP
  let K := D ∩ ball 0 R
  let S := D ∩ ball 0 s
  let r := (s + R) / 2
  let gap := R - s
  have hgap : 0 < gap := sub_pos.mpr hsR
  have hr : 0 < r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r]; linarith
  have hD : MeasurableSet D := by
    cases flat
    · exact (isOpen_lt continuous_const
        (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last q)).continuous).measurableSet
    · exact MeasurableSet.univ
  have hK : MeasurableSet K := hD.inter measurableSet_ball
  have hS : MeasurableSet S := hD.inter measurableSet_ball
  refine ⟨patch_restrict hD hsR.le hP, ?_⟩
  obtain ⟨η, hη, hη01, hη1, hη0, hηd⟩ := hcut hs hsR
  let X : FluxField (q + 1) m := fun x => η x • W x
  let Y : FluxField (q + 1) m := fun x => (2 : ℝ) • outer (fderiv ℝ η x) (u x)
  let Z : FluxField (q + 1) m := fun x => η x • (X x + Y x)
  let v : Field (q + 1) m := fun x => η x ^ 2 • u x
  let P := actOnGradient A X
  have hLgap : 0 ≤ L * gap⁻¹ := by positivity
  have hweak : HasWeakGradientOn K v Z := squared_cutoff_weak hP.1 hη hη01 hLgap hηd
  have hweakD (hc : bc = .dirichlet) :
      HasWeakGradientOn (ball 0 R) (D.indicator v) (D.indicator Z) := by
    have hw := squared_cutoff_weak (hP.2.1 hc) hη hη01 hLgap hηd
    convert hw using 1
    · funext x
      by_cases hx : x ∈ D <;> simp [v, hx]
    · funext x
      by_cases hx : x ∈ D
      · simp [Z, X, Y, hx]
      · have ho : outer (fderiv ℝ η x) (0 : Value m) = 0 := by
          ext i
          simp [outer, vec]
        simp [hx, ho]
  have hvs : v =ᵐ[volume.restrict (K \ closedBall 0 r)] 0 := by
    filter_upwards [ae_restrict_mem (μ := volume) (hK.diff measurableSet_closedBall)] with x hx
    simp [v, hη0 x hx.2]
  have hZs : Z =ᵐ[volume.restrict (K \ closedBall 0 r)] 0 := by
    filter_upwards [ae_restrict_mem (μ := volume) (hK.diff measurableSet_closedBall)] with x hx
    simp [Z, hη0 x hx.2]
  have hAco (i j α β) : ContinuousOn (fun x => A x i j α β) K := by
    obtain ⟨U, _, hU, hU'⟩ := hAs i j α β
    exact hU'.continuousOn.mono fun x hx => hU ⟨subset_closure hx.1, hx.2⟩
  have hAW := (coefficientLp hK hM hAco hAb hP.1.2.1).1
  have hid := cutoff_identity hr hrR hP hAW hf hG hweak hweakD hvs hZs
  have hηb (x : Point (q + 1)) : ‖η x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hη01 x).1]
    exact (hη01 x).2
  have hX : MemLp X 2 μ := (multiplierLp zero_le_one hP.1.2.1 hη.continuous hηb).1
  have hY := outerLp hLgap hP.1.1 (hη.continuous_fderiv (by simp)) hηd
  have hPnorm := coefficientLp hK hM hAco hAb hX
  have hvnorm : normLp 2 μ v ≤ normLp 2 μ u := by
    change normLp 2 μ ((fun x => η x ^ 2) • u) ≤ _
    simpa only [one_mul] using (multiplierLp zero_le_one hP.1.1 (hη.pow 2).continuous
      (fun x => by simpa only [norm_pow, one_pow] using
        pow_le_pow_left₀ (norm_nonneg _) (hηb x) 2)).2
  have hZnorm : normLp 2 μ Z ≤ normLp 2 μ X + normLp 2 μ Y := by
    have hz : normLp 2 μ Z ≤ normLp 2 μ (X + Y) := by
      change normLp 2 μ (η • (X + Y)) ≤ _
      simpa only [one_mul] using (multiplierLp zero_le_one (hX.add hY.1) hη.continuous hηb).2
    refine hz.trans ?_
    simpa only [normLp, show exponent 2 = 2 by norm_num [exponent]] using
      (lpNorm_add_le hX (by norm_num) (g := Y))
  have hpair (x : Point (q + 1)) : inner ℝ (actOnGradient A W x) (Z x) =
      inner ℝ (P x) (X x) + inner ℝ (P x) (Y x) := by
    have hp : P x = η x • actOnGradient A W x := coefficient_smul A x (η x) W
    change inner ℝ (actOnGradient A W x) (η x • (X x + Y x)) = _
    rw [real_inner_smul_right, ← real_inner_smul_left, ← hp, inner_add_right]
  simp_rw [hpair] at hid
  rw [integral_add (inner_integrable hPnorm.1 hX) (inner_integrable hPnorm.1 hY.1)] at hid
  have hco := integral_mono_ae
    (((memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).mp hX).const_mul ell)
    (inner_integrable hPnorm.1 hX)
    (.of_forall fun x => coefficient_coercive hA x X)
  rw [integral_const_mul, integral_norm_squared hX] at hco
  have h₁ := (le_abs_self _).trans ((pairing_upper hf hweak.1).trans
    (mul_le_mul_of_nonneg_left hvnorm lpNorm_nonneg))
  have h₂ := (le_abs_self _).trans (pairing_upper hG hweak.2.1)
  have h₃ := (neg_le_abs _).trans ((pairing_upper hPnorm.1 hY.1).trans
    (mul_le_mul_of_nonneg_right hPnorm.2 lpNorm_nonneg))
  have hE : ell * normLp 2 μ X ^ 2 ≤
      normLp 2 μ f * normLp 2 μ u + normLp 2 μ G * normLp 2 μ Z +
        B * normLp 2 μ X * normLp 2 μ Y := by
    change _ ≤ _ at hco
    dsimp [B]
    linear_combination hco + h₁ + h₂ + h₃ + hid
  let U := gap⁻¹ * normLp 2 μ u
  let F := gap * normLp 2 μ f
  let N := U + F + normLp 2 μ G
  have hU : 0 ≤ U := mul_nonneg (inv_nonneg.mpr hgap.le) lpNorm_nonneg
  have hF : 0 ≤ F := mul_nonneg hgap.le lpNorm_nonneg
  have hG0 : 0 ≤ normLp 2 μ G := lpNorm_nonneg
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hUN : U ≤ N := by dsimp [N]; linarith
  have hFN : F ≤ N := by dsimp [N]; linarith
  have hGN : normLp 2 μ G ≤ N := by dsimp [N]; linarith
  have hYN : normLp 2 μ Y ≤ b * N := by
    refine hY.2.trans ?_
    change (2 * (((q + 1 : ℕ) : ℝ) * m) * (L * gap⁻¹)) * normLp 2 μ u ≤ _
    calc
      _ = b * U := by dsimp [b, U]; ring
      _ ≤ b * N := mul_le_mul_of_nonneg_left hUN hb
  have hFN₂ : normLp 2 μ f * normLp 2 μ u ≤ N ^ 2 := by
    calc
      _ = F * U := by dsimp [F, U]; rw [mul_mul_mul_comm, mul_inv_cancel₀ hgap.ne', one_mul]
      _ ≤ N ^ 2 := by simpa only [pow_two] using mul_le_mul hFN hUN hU hN
  have hbound := absorb hell hB hb hN lpNorm_nonneg hYN hZnorm hFN₂ hGN lpNorm_nonneg hE
  have hsmallEq : W =ᵐ[volume.restrict S] X := by
    filter_upwards [ae_restrict_mem (μ := volume) hS] with x hx
    simp [X, hη1 x hx.2]
  have hsmall : normLp 2 (volume.restrict S) W ≤ normLp 2 μ X := by
    have hμ : volume.restrict S ≤ μ :=
      Measure.restrict_mono (inter_subset_inter_right D (ball_subset_ball hsR.le)) le_rfl
    simp only [normLp, ← toReal_eLpNorm, show exponent 2 = 2 by norm_num [exponent]]
    rw [eLpNorm_congr_ae hsmallEq]
    exact ENNReal.toReal_mono hX.eLpNorm_ne_top (eLpNorm_mono_measure X hμ)
  exact hsmall.trans hbound

end BoundaryLayers
