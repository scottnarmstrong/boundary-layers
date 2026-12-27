/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Expansion.HalfSpace
import BoundaryLayers.Proofs.Expansion.CenterGradient.Basic
import BoundaryLayers.Proofs.Expansion.CenterGradient.UnitBall
import BoundaryLayers.Proofs.Found.UnitBallWitnessAndSupportingCaps.Main
import BoundaryLayers.Proofs.Found.LocalPointwiseEstimates.Assembly
import BoundaryLayers.Proofs.Lip.Lipschitz.Assembly
import BoundaryLayers.Proofs.Rate.HigherEnergy.RateHigherLastFluxError
import all BoundaryLayers.Proofs.Lip.Comparison.Dilation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The gradient at the center of a ball for an equation with a source. Expansion paper, Lemma 6.4.
All balls are rescaled to the unit ball, and the radii are halved down to the unit scale. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology Pointwise

noncomputable section

namespace BoundaryLayers.CenterGradient

variable {d m : ℕ}

/-- The Lipschitz estimate at the center, uniformly in the radius. -/
private theorem lip_center (Ω : Domain d) (hd : 2 ≤ d) (ell M : ℝ) (hell : 0 < ell)
    (hM : 0 ≤ M) :
    ∃ L > 0, ∀ B : Coeff d m, Elliptic ell B → SmoothCoefficients B →
      CoefficientBound (2 * d + 6) M B → ∀ r : ℝ, 0 < r → ∀ h : Field d m,
      SmoothNear (Metric.closedBall 0 1) h →
      EqOn (ellipticOp (fun x => B (r • x)) h) (fun _ => 0) (Metric.ball 0 1) →
      ∀ i, ‖derivCoord i h 0‖ ≤ L * normLp 2 (volume.restrict (Metric.ball (0 : Point d) 1)) h := by
  obtain ⟨L, hL, hlip⟩ := LipPatchLipschitz.proof Ω hd m ell M hell hM
  refine ⟨L, hL, fun B hE hS hB r hr h hh heq i => ?_⟩
  have hcap : lipCap (univ : Set (Point d)) 0 1 = Metric.ball 0 1 := by simp [lipCap]
  have hosc : oscillating B r⁻¹ = fun x => B (r • x) := by
    funext x
    simp [oscillating]
  have hpatch : ConstantPatch .conormal (univ : Set (Point d)) (fun _ => 0) 0 1
      (oscillating B r⁻¹) 0 h := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hcap, closure_ball _ one_ne_zero]
      exact hh
    · rw [hcap, hosc]
      exact heq
    · simp [HasBoundaryCondition]
  have h0 : (0 : Point d) ∈ lipCap (closure (univ : Set (Point d))) 0 (1 / 2) := by
    simp [lipCap]
  have hres := (hlip B hE hS hB univ (fun _ => 0) (Or.inr (Or.inr rfl)) .conormal 0 1 r⁻¹ 0 h
    (by simp) ⟨one_pos, Or.inl le_rfl⟩ (inv_pos.mpr hr) hpatch).2.2 0 (by simp [LipShift])
  have hb := hres.2 0 h0
  simp only [hcap, sub_zero, norm_zero, mul_zero, add_zero, Real.one_rpow, one_mul] at hb
  refine le_trans ?_ hb
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  exact Finset.single_le_sum (f := fun i => ∑ α, (derivCoord i h 0 α) ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- The `L²` norm in the unit ball after a dilation by one half. -/
private theorem norm_half {u : Field d m} (hu : SmoothNear (Metric.closedBall 0 1) u) :
    MemLp (fun x => u ((2⁻¹ : ℝ) • x)) 2 (volume.restrict (Metric.ball (0 : Point d) 1)) ∧
      MemLp u 2 (volume.restrict (Metric.ball (0 : Point d) 1)) ∧
      normLp 2 (volume.restrict (Metric.ball (0 : Point d) 1)) (fun x => u ((2⁻¹ : ℝ) • x)) ≤
        Real.sqrt (2 ^ d) * normLp 2 (volume.restrict (Metric.ball (0 : Point d) 1)) u := by
  obtain ⟨U, hU, hsub, hcd⟩ := hu
  have hcont : ContinuousOn u (Metric.closedBall 0 1) := hcd.continuousOn.mono hsub
  have hmem (v : Field d m) (hv : ContinuousOn v (Metric.closedBall 0 1)) :
      MemLp v 2 (volume.restrict (Metric.ball (0 : Point d) 1)) := by
    have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Point d) 1)) :=
      ⟨by simpa using measure_ball_lt_top (μ := volume) (x := (0 : Point d)) (r := 1)⟩
    obtain ⟨b, hb⟩ := (isCompact_closedBall (0 : Point d) 1).exists_bound_of_continuousOn hv
    exact MemLp.of_bound ((hv.mono Metric.ball_subset_closedBall).aestronglyMeasurable
      measurableSet_ball) b ((ae_restrict_mem measurableSet_ball).mono fun x hx =>
        hb x (Metric.ball_subset_closedBall hx))
  have hmu := hmem u hcont
  have hmh : MemLp (fun x => u ((2⁻¹ : ℝ) • x)) 2 (volume.restrict (Metric.ball (0 : Point d) 1)) := by
    refine hmem _ (hcont.comp (continuous_const_smul _).continuousOn fun x hx => ?_)
    rw [mem_closedBall_zero_iff] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  refine ⟨hmh, hmu, ?_⟩
  refine (sq_le_sq₀ lpNorm_nonneg (mul_nonneg (Real.sqrt_nonneg _) lpNorm_nonneg)).mp ?_
  change normLp 2 (volume.restrict (Metric.ball (0 : Point d) 1)) (fun x => u ((2⁻¹ : ℝ) • x)) ^ 2 ≤
    (Real.sqrt (2 ^ d) * normLp 2 (volume.restrict (Metric.ball (0 : Point d) 1)) u) ^ 2
  rw [mul_pow, Real.sq_sqrt (by positivity), normLp_sq hmh, normLp_sq hmu,
    MeasureTheory.Measure.setIntegral_comp_smul_of_pos volume (fun x => ‖u x‖ ^ 2) _ (by norm_num : (0:ℝ) < 2⁻¹),
    smul_unitBall_of_pos (by norm_num : (0:ℝ) < 2⁻¹), finrank_euclideanSpace_fin, smul_eq_mul,
    inv_pow, inv_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact setIntegral_mono_set hmu.norm.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)
    (Metric.ball_subset_ball (by norm_num)).eventuallyLE

private theorem norm_bounded {u : Field d m} {b : ℝ} (hb : 0 ≤ b)
    (hu : MemLp u 2 (volume.restrict (Metric.ball (0 : Point d) 1)))
    (h : ∀ x ∈ Metric.ball (0 : Point d) 1, ‖u x‖ ≤ b) :
    normLp 2 (volume.restrict (Metric.ball (0 : Point d) 1)) u ≤
      Real.sqrt (volume.real (Metric.ball (0 : Point d) 1)) * b := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Point d) 1)) :=
    ⟨by simpa using measure_ball_lt_top (μ := volume) (x := (0 : Point d)) (r := 1)⟩
  refine (sq_le_sq₀ lpNorm_nonneg (mul_nonneg (Real.sqrt_nonneg _) hb)).mp ?_
  change normLp 2 (volume.restrict (Metric.ball (0 : Point d) 1)) u ^ 2 ≤
    (Real.sqrt (volume.real (Metric.ball (0 : Point d) 1)) * b) ^ 2
  rw [mul_pow, Real.sq_sqrt measureReal_nonneg, normLp_sq hu]
  refine (integral_mono_ae hu.norm.integrable_sq (integrable_const (b ^ 2)) ?_).trans (le_of_eq ?_)
  · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact pow_le_pow_left₀ (norm_nonneg _) (h x hx) 2
  · rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul]

end BoundaryLayers.CenterGradient

namespace BoundaryLayers

open CenterGradient

/-- The gradient at the center of a ball. Expansion paper, Lemma 6.4. -/
public theorem Expansion.CenterGradient.proof : Expansion.CenterGradient.Stmt := by
  intro d hd
  refine ⟨2 * d + 8, ?_⟩
  intro m ell hell M₀ hM
  obtain ⟨Ω, hΩ⟩ := UnitBallDomain.proof d hd
  obtain ⟨CE, hCE, hsolve⟩ := unit_solve (m := m) Ω hΩ hd ell M₀ hell hM
  obtain ⟨L, hL, hlip⟩ := lip_center (m := m) Ω hd ell M₀ hell hM
  obtain ⟨CL, hCL, hloc⟩ := LocalSmoothEstimate.proof (d := d) (m := m) Ω 1 hd ell M₀ hell hM
  let KG : ℝ := 1 + d * m * (d * m * M₀)
  have hKG : 0 ≤ KG := by positivity
  let Ce := CE * KG
  have hCe : 0 ≤ Ce := mul_nonneg hCE.le hKG
  let KF : ℝ := 1 + d * (m * d * m * 2 ^ (2 * d + 8) * M₀ * 2)
  have hKF : 0 ≤ KF := by positivity
  let Kd := 2 * L * (Real.sqrt (2 ^ d) + 1) * Ce
  have hKd : 0 ≤ Kd := by positivity
  let C3 := CL * ((4 : ℝ) ^ ((d : ℝ) / 2) * (Ce * 16) + KF)
  have hC3 : 0 ≤ C3 := by positivity
  let SV := Real.sqrt (volume.real (Metric.ball (0 : Point d) 1))
  have hSV : 0 ≤ SV := Real.sqrt_nonneg _
  refine ⟨L * SV + L * Ce + 2 * Kd + 2 * C3 + 1, by positivity, ?_⟩
  intro A hE hA hAb s z hs Φ X Y P N N' hΦ hX hY heq hbound hsmall i
  obtain ⟨hBE, hBS, hBC, hBb⟩ := translate hE hA hAb z
  set B : Coeff d m := fun x => A (x + z) with hBdef
  have hs0 : (0 : ℝ) < s := by linarith
  have h0s : (0 : Point d) ∈ Metric.closedBall (0 : Point d) s := by
    simpa using hs0.le
  have hP : 0 ≤ P := (norm_nonneg _).trans (hbound 0 h0s).1
  have hN : 0 ≤ N := (norm_nonneg _).trans (hbound 0 h0s).2.1
  have h02 : (0 : Point d) ∈ Metric.ball (0 : Point d) 2 := Metric.mem_ball_self two_pos
  have hN' : 0 ≤ N' := (norm_nonneg _).trans (hsmall 0 (Nat.zero_le _) 0 h02).1
  -- a common neighborhood
  obtain ⟨U, hU, hsU, hΦU, hXU, hYU⟩ : ∃ U : Set (Point d), IsOpen U ∧
      Metric.closedBall 0 s ⊆ U ∧ ContDiffOn ℝ ∞ Φ U ∧ (∀ j, ContDiffOn ℝ ∞ (X j) U) ∧
      ContDiffOn ℝ ∞ Y U := by
    obtain ⟨V, hV, hsV, hΦV⟩ := hΦ
    obtain ⟨W, hW, hsW, hYW⟩ := hY
    choose Z hZ hsZ hXZ using hX
    refine ⟨V ∩ W ∩ ⋂ j, Z j, (hV.inter hW).inter (isOpen_iInter_of_finite hZ),
      subset_inter (subset_inter hsV hsW) (subset_iInter hsZ),
      hΦV.mono (inter_subset_left.trans inter_subset_left),
      fun j => (hXZ j).mono (inter_subset_right.trans (iInter_subset _ j)),
      hYW.mono (inter_subset_left.trans inter_subset_right)⟩
  have hBsm : ∀ i j α β, ContDiff ℝ ∞ (fun y => B y i j α β) := hBS.2
  have hBsup : ∀ x i j α β, ‖B x i j α β‖ ≤ M₀ := by
    intro x i j α β
    simpa using hBb 0 (Nat.zero_le _) x i j α β
  let F : Fin d → Field d m := sourceFlux B X
  have hFU (i) : ContDiffOn ℝ ∞ (F i) U := contDiffOn_sourceFlux hBsm hXU i
  have hdF (i) : ContDiffOn ℝ ∞ (derivCoord i (F i)) U := HigherEnergy.coord_deriv hU (hFU i) i
  let f : Field d m := fun x => Y x + ∑ i, derivCoord i (F i) x
  have hfU : ContDiffOn ℝ ∞ f U := hYU.add (ContDiffOn.sum fun i _ => hdF i)
  -- the source flux is small
  have hXdiff (j) (y : Point d) (hy : y ∈ Metric.closedBall (0 : Point d) s) :
      ‖X j y - X j 0‖ ≤ N * ‖y‖ := by
    have h := (convex_closedBall (0 : Point d) s).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := X j) (C := N) (fun x hx => ((hXU j).contDiffAt (hU.mem_nhds (hsU hx))).differentiableAt
        (by simp)) (fun x hx => (hbound x hx).2.2 j) h0s hy
    simpa using h
  have hFb (i α) (y : Point d) (hy : y ∈ Metric.closedBall (0 : Point d) s) (r : ℝ)
      (hyr : ‖y‖ ≤ r) : |F i y α| ≤ d * m * M₀ * N * r := by
    change |∑ j, ∑ β, B y i j α β * (X j y - X j 0) β| ≤ _
    have hterm (j β) : |B y i j α β * (X j y - X j 0) β| ≤ M₀ * (N * r) := by
      rw [abs_mul]
      refine mul_le_mul (hBsup y i j α β) ?_ (abs_nonneg _) hM
      exact (PiLp.norm_apply_le (X j y - X j 0) β).trans
        ((hXdiff j y hy).trans (mul_le_mul_of_nonneg_left hyr hN))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (m * (M₀ * (N * r))) fun j _ => ?_).trans
      (le_of_eq (by simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact (Finset.sum_le_card_nsmul _ _ _ fun β _ => hterm j β).trans (by simp)
  -- solutions with zero boundary values, rescaled to the unit ball
  have hmapsU (r : ℝ) (hr : 0 ≤ r) (hrs : r ≤ s) (x : Point d)
      (hx : x ∈ Metric.closedBall (0 : Point d) 1) : r • x ∈ Metric.closedBall (0 : Point d) s := by
    rw [mem_closedBall_zero_iff] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg hr]
    exact (mul_le_of_le_one_right hr hx).trans hrs
  let S (r : ℝ) (u : Field d m) : Prop := SmoothNear (Metric.closedBall 0 1) u ∧
    EqOn (ellipticOp (fun x => B (r • x)) u) (fun x => r ^ 2 • f (r • x)) (Metric.ball 0 1) ∧
    normLp 2 (volume.restrict (Metric.ball (0 : Point d) 1)) u ≤ Ce * (r ^ 2 * N)
  have hex (r : ℝ) (hr : 2 ≤ r) (hrs : r ≤ s) : ∃ u, S r u := by
    have hr0 : 0 ≤ r := by linarith
    let V := (fun x : Point d => r • x) ⁻¹' U
    have hV : IsOpen V := hU.preimage (continuous_const_smul r)
    have hBV : Metric.closedBall (0 : Point d) 1 ⊆ V := fun x hx => hsU (hmapsU r hr0 hrs x hx)
    have hsm : ContDiff ℝ ∞ (fun x : Point d => r • x) := contDiff_const_smul r
    have hmt : MapsTo (fun x : Point d => r • x) V U := fun _ h => h
    let Yr : Field d m := fun x => r ^ 2 • Y (r • x)
    let G : FluxField d m := fun x => vec fun p => r * F p.1 (r • x) p.2
    have hYr : SmoothNear (Metric.closedBall 0 1) Yr :=
      ⟨V, hV, hBV, (hYU.comp hsm.contDiffOn hmt).const_smul (r ^ 2)⟩
    have hG : SmoothNear (Metric.closedBall 0 1) G :=
      ⟨V, hV, hBV, contDiffOn_euclidean.mpr fun p => contDiffOn_const.mul
        ((contDiffOn_euclidean.mp (hFU p.1) p.2).comp hsm.contDiffOn hmt)⟩
    have hbd : ∀ x ∈ Metric.ball (0 : Point d) 1,
        ‖Yr x‖ ≤ KG * (r ^ 2 * N) ∧ ‖G x‖ ≤ KG * (r ^ 2 * N) := by
      intro x hx
      have hxc := Metric.ball_subset_closedBall hx
      have hy := hmapsU r hr0 hrs x hxc
      have hyr : ‖r • x‖ ≤ r := by
        rw [norm_smul, Real.norm_of_nonneg hr0]
        exact mul_le_of_le_one_right hr0 (mem_closedBall_zero_iff.mp hxc)
      have hr2 : 0 ≤ r ^ 2 * N := by positivity
      constructor
      · rw [norm_smul, Real.norm_of_nonneg (sq_nonneg r)]
        refine (mul_le_mul_of_nonneg_left (hbound _ hy).2.1 (sq_nonneg r)).trans
          (le_mul_of_one_le_left hr2 ?_)
        exact le_add_of_nonneg_right (by positivity)
      · have hsum : ‖G x‖ ≤ ∑ p : Fin d × Fin m, |r * F p.1 (r • x) p.2| := by
          refine (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mp ?_
          rw [EuclideanSpace.real_norm_sq_eq]
          refine le_trans (Finset.sum_le_sum fun p _ => le_of_eq ?_)
            (Finset.sum_sq_le_sq_sum_of_nonneg fun p _ => abs_nonneg (r * F p.1 (r • x) p.2))
          rw [sq_abs]
          rfl
        refine hsum.trans ?_
        refine (Finset.sum_le_card_nsmul _ _ (r * (d * m * M₀ * N * r)) fun p _ => ?_).trans ?_
        · rw [abs_mul, abs_of_nonneg hr0]
          exact mul_le_mul_of_nonneg_left (hFb p.1 p.2 _ hy r hyr) hr0
        · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_mul]
          have e : (d : ℝ) * m * (r * (d * m * M₀ * N * r)) =
              (d * m * (d * m * M₀)) * (r ^ 2 * N) := by ring
          rw [e]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hr2
    have hBr : Elliptic ell (fun x => B (r • x)) := ⟨hBE.1, fun y ξ => hBE.2 (r • y) ξ⟩
    obtain ⟨u, hu, hueq, -, hun⟩ := hsolve (fun x => B (r • x)) hBr
      (fun i j α β => (hBsm i j α β).comp hsm) (fun x => hBsup (r • x)) Yr G _ hYr hG hbd
    refine ⟨u, hu, fun x hx => ?_, hun.trans (le_of_eq (by dsimp [Ce]; ring))⟩
    rw [hueq hx]
    change Yr x + fluxDiv G x = r ^ 2 • f (r • x)
    have hxV : x ∈ V := hBV (Metric.ball_subset_closedBall hx)
    have hdiv : fluxDiv G x = ∑ i, r ^ 2 • derivCoord i (F i) (r • x) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hrow : fluxRow G i = fun y => r • F i (r • y) := rfl
      have hd' : DifferentiableAt ℝ (F i) (r • x) :=
        ((hFU i).contDiffAt (hU.mem_nhds hxV)).differentiableAt (by simp)
      have h := (hd'.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul r)).const_smul r
      rw [hrow]
      unfold derivCoord
      rw [show (fun y => r • F i (r • y)) = r • (F i ∘ fun y => r • y) from rfl,
        show fderiv ℝ (r • (F i ∘ fun y => r • y)) x =
          r • (fderiv ℝ (F i) (r • x)).comp (r • ContinuousLinearMap.id ℝ (Point d)) from
          h.fderiv]
      simp [smul_smul, pow_two]
    rw [hdiv, ← Finset.smul_sum, ← smul_add]
  -- the last step, at the unit scale
  have hlast (r : ℝ) (hr : 2 ≤ r) (hr4 : r < 4) (hrs : r ≤ s) (u : Field d m) (hu : S r u) :
      ‖r⁻¹ • derivCoord i u 0‖ ≤ C3 * (N + N') := by
    obtain ⟨hus, hueq, hun⟩ := hu
    have hr0 : 0 < r := by linarith
    let ρ := r⁻¹
    have hρ : 0 < ρ := inv_pos.mpr hr0
    have hρ1 : ρ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hρr : ρ * r = 1 := inv_mul_cancel₀ hr0.ne'
    have hsub : closure ((univ : Set (Point d)) ∩ Metric.ball 0 ρ) ⊆ Metric.closedBall 0 1 := by
      rw [univ_inter]
      exact Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hρ1)
    have hsm : ContDiff ℝ ∞ (fun x : Point d => r • x) := contDiff_const_smul r
    have hsmall' (x : Point d) (hx : x ∈ Metric.ball (0 : Point d) ρ) : ‖r • x‖ < 1 := by
      rw [mem_ball_zero_iff] at hx
      rw [norm_smul, Real.norm_of_nonneg hr0.le]
      have := mul_lt_mul_of_pos_left hx hr0
      rwa [mul_comm r ρ, hρr] at this
    have hinU (x : Point d) (hx : x ∈ Metric.ball (0 : Point d) ρ) : r • x ∈ U := by
      refine hsU (mem_closedBall_zero_iff.mpr ?_)
      linarith [hsmall' x hx]
    let fr : Field d m := fun x => r ^ 2 • f (r • x)
    have hfr : SmoothNear (closure (univ : Set (Point d)) ∩ Metric.ball 0 ρ) fr := by
      refine ⟨(fun x : Point d => r • x) ⁻¹' U, hU.preimage (continuous_const_smul r), ?_,
        (hfU.comp hsm.contDiffOn fun _ h => h).const_smul (r ^ 2)⟩
      intro x hx
      exact hinU x hx.2
    let Fb := KF * N'
    have hfb (n : ℕ) (hn : n ≤ d + 6) (y : Point d) (hy : ‖y‖ < 1) :
        ‖iteratedFDeriv ℝ n f y‖ ≤ Fb := by
      have hy2 : y ∈ Metric.ball (0 : Point d) 2 := by
        rw [mem_ball_zero_iff]
        linarith
      have hyU : y ∈ U := hsU (mem_closedBall_zero_iff.mpr (by linarith))
      have htop : ((n : ℕ) : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
      have hYat : ContDiffAt ℝ n Y y := (hYU.contDiffAt (hU.mem_nhds hyU)).of_le htop
      have hdat (i) : ContDiffAt ℝ n (derivCoord i (F i)) y :=
        ((hdF i).contDiffAt (hU.mem_nhds hyU)).of_le htop
      have he : f = Y + fun x => ∑ i, derivCoord i (F i) x := rfl
      rw [he, iteratedFDeriv_add_apply hYat (ContDiffAt.sum fun i _ => hdat i)]
      refine (norm_add_le _ _).trans ?_
      have h1 := (hsmall n (by omega) y hy2).1
      have h2 : ‖iteratedFDeriv ℝ n (fun x => ∑ i, derivCoord i (F i) x) y‖ ≤
          d * ((m * d * m * 2 ^ (2 * d + 8) * M₀ * 2) * N') := by
        refine (norm_iteratedFDeriv_sum_le _ _ n y fun i _ => hdat i).trans ?_
        refine (Finset.sum_le_card_nsmul _ _ ((m * d * m * 2 ^ (2 * d + 8) * M₀ * 2) * N')
          fun i _ => ?_).trans (by simp)
        refine (norm_iteratedFDeriv_derivCoord ((hFU i).contDiffAt (hU.mem_nhds hyU)) i n).trans ?_
        exact norm_iteratedFDeriv_sourceFlux hU hBsm hXU hM (fun n hn x i j α β => hBb n hn x i j α β)
          hyU (fun q hq j => (hsmall q hq y hy2).2 j)
          (fun j => by simpa using (hsmall 0 (Nat.zero_le _) 0 h02).2 j) i (n + 1) (by omega)
      refine (add_le_add h1 h2).trans (le_of_eq ?_)
      dsimp [Fb, KF]
      ring
    have hco : ScaledCoeffBound (1 + d + 5) ρ (closure (univ : Set (Point d)) ∩ Metric.ball 0 ρ) M₀
        (fun x => B (r • x)) := by
      intro i j α β n hn x _
      have h := norm_iteratedFDeriv_scale isOpen_univ (hBsm i j α β).contDiffOn 1 hr0.le
        (x := x) (mem_univ _) n
      simp only [one_smul, abs_one, one_mul] at h
      refine (mul_le_mul_of_nonneg_left h (pow_nonneg hρ.le n)).trans ?_
      rw [← mul_assoc, ← mul_pow, hρr, one_pow, one_mul]
      exact hBb n (by omega) _ i j α β
    have hfbound : ScaledDerivBound (1 + d + 5) ρ
        (closure (univ : Set (Point d)) ∩ Metric.ball 0 ρ) (r ^ 2 * Fb) fr := by
      intro n hn x hx
      have h := norm_iteratedFDeriv_scale hU hfU (r ^ 2) hr0.le (x := x) (hinU x hx.2) n
      rw [abs_of_nonneg (sq_nonneg r)] at h
      refine (mul_le_mul_of_nonneg_left h (pow_nonneg hρ.le n)).trans ?_
      have e (a : ℝ) : ρ ^ n * (r ^ 2 * (r ^ n * a)) = (ρ * r) ^ n * (r ^ 2 * a) := by
        rw [mul_pow]; ring
      rw [e, hρr, one_pow, one_mul]
      exact mul_le_mul_of_nonneg_left (hfb n (by omega) _ (hsmall' x hx.2)) (sq_nonneg r)
    have hBr : Elliptic ell (fun x => B (r • x)) := ⟨hBE.1, fun y ξ => hBE.2 (r • y) ξ⟩
    have h := hloc univ (fun _ => 0) (Or.inr (Or.inr rfl)) .conormal 0 ρ (fun x => B (r • x)) fr 0 u
      (r ^ 2 * Fb) 0 (by simp) hρ (Or.inl (hρ1.trans one_le_two)) hBr (by positivity) le_rfl
      (fun i j α β => ⟨univ, isOpen_univ, subset_univ _, ((hBsm i j α β).comp hsm).contDiffOn⟩) hco
      (by
        obtain ⟨W, hW, hsW, hcd⟩ := hus
        exact ⟨W, hW, hsub.trans hsW, hcd⟩)
      hfr ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩ hfbound
      (by
        intro n _ x _
        have : iteratedFDeriv ℝ n (0 : Field d m) x = 0 := by
          rw [show (0 : Field d m) = fun _ => 0 from rfl, iteratedFDeriv_fun_zero]
          rfl
        simp [this])
      (fun x hx => hueq (Metric.ball_subset_ball hρ1 hx.2))
      (by simp [HasBoundaryCondition])
    obtain ⟨-, hder⟩ := h
    have h0 : (0 : Point d) ∈ closure (univ : Set (Point d)) ∩ Metric.ball 0 (ρ / 2) := by
      simp [hρ]
    have h1 := hder 1 le_rfl 0 h0
    simp only [univ_inter, mul_zero, add_zero, pow_one] at h1
    have e1 : ρ ^ 2 * (r ^ 2 * Fb) = Fb := by
      rw [← mul_assoc, ← mul_pow, hρr, one_pow, one_mul]
    have e2 : ρ ^ (-(d : ℝ) / 2) = r ^ ((d : ℝ) / 2) := by
      dsimp [ρ]
      rw [Real.inv_rpow hr0.le, neg_div, Real.rpow_neg hr0.le, inv_inv]
    rw [e1, e2] at h1
    have hun' : normLp 2 (volume.restrict (Metric.ball (0 : Point d) ρ)) u ≤ Ce * 16 * N := by
      have hmu := (norm_half hus).2.1
      have hle : volume.restrict (Metric.ball (0 : Point d) ρ) ≤
          volume.restrict (Metric.ball (0 : Point d) 1) :=
        Measure.restrict_mono (Metric.ball_subset_ball hρ1) le_rfl
      have hmρ := hmu.mono_measure hle
      have hmono : normLp 2 (volume.restrict (Metric.ball (0 : Point d) ρ)) u ≤
          normLp 2 (volume.restrict (Metric.ball (0 : Point d) 1)) u := by
        refine (sq_le_sq₀ lpNorm_nonneg lpNorm_nonneg).mp ?_
        change normLp 2 (volume.restrict (Metric.ball (0 : Point d) ρ)) u ^ 2 ≤
          normLp 2 (volume.restrict (Metric.ball (0 : Point d) 1)) u ^ 2
        rw [normLp_sq hmρ, normLp_sq hmu]
        exact integral_mono_measure hle (ae_of_all _ fun _ => sq_nonneg _) hmu.norm.integrable_sq
      refine hmono.trans (hun.trans ?_)
      have e16 : Ce * 16 * N = Ce * (16 * N) := by ring
      rw [e16]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hN) hCe
      nlinarith only [hr4, hr0]
    have h4 : r ^ ((d : ℝ) / 2) ≤ (4 : ℝ) ^ ((d : ℝ) / 2) :=
      Real.rpow_le_rpow hr0.le hr4.le (by positivity)
    have hD : ‖derivCoord i u 0‖ ≤ ‖iteratedFDeriv ℝ 1 u 0‖ := by
      have h1 : ‖basis i‖ = 1 := by simp [basis]
      have h := (fderiv ℝ u 0).le_opNorm (basis i)
      rw [h1, mul_one] at h
      rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero]
    rw [norm_smul, Real.norm_of_nonneg hρ.le]
    refine (mul_le_mul_of_nonneg_left hD hρ.le).trans (h1.trans ?_)
    have h5 : r ^ ((d : ℝ) / 2) * normLp 2 (volume.restrict (Metric.ball (0 : Point d) ρ)) u ≤
        (4 : ℝ) ^ ((d : ℝ) / 2) * (Ce * 16) * N := by
      rw [mul_assoc]
      exact mul_le_mul h4 hun' lpNorm_nonneg (by positivity)
    dsimp [C3]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hCL.le
    refine (add_le_add h5 le_rfl).trans ?_
    dsimp [Fb]
    have h6 : 0 ≤ (4 : ℝ) ^ ((d : ℝ) / 2) * (Ce * 16) * N' := by positivity
    have h7 : 0 ≤ KF * N := mul_nonneg hKF hN
    linear_combination h6 + h7
  -- one halving step
  have hstep (r : ℝ) (hr : 4 ≤ r) (u v : Field d m) (hu : S r u) (hv : S (r / 2) v) :
      ‖r⁻¹ • derivCoord i u 0 - (r / 2)⁻¹ • derivCoord i v 0‖ ≤ Kd * (r * N) := by
    obtain ⟨hus, hueq, hun⟩ := hu
    obtain ⟨hvs, hveq, hvn⟩ := hv
    have hr0 : 0 < r := by linarith
    obtain ⟨hmh, -, hhn⟩ := norm_half hus
    have hmv := (norm_half hvs).2.1
    let h : Field d m := fun x => u ((2⁻¹ : ℝ) • x) - v x
    obtain ⟨W, hW, hsW, hcu⟩ := hus
    obtain ⟨V, hV, hsV, hcv⟩ := hvs
    have hhalf (x : Point d) (hx : x ∈ Metric.closedBall (0 : Point d) 1) :
        (2⁻¹ : ℝ) • x ∈ Metric.closedBall (0 : Point d) 1 := by
      rw [mem_closedBall_zero_iff] at hx ⊢
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    have hsm : ContDiff ℝ ∞ (fun x : Point d => (2⁻¹ : ℝ) • x) := contDiff_const_smul _
    have huh : ContDiffOn ℝ ∞ (fun x => u ((2⁻¹ : ℝ) • x))
        ((fun x : Point d => (2⁻¹ : ℝ) • x) ⁻¹' W) := hcu.comp hsm.contDiffOn fun _ h => h
    have hhs : SmoothNear (Metric.closedBall 0 1) h :=
      ⟨_ ∩ V, (hW.preimage (continuous_const_smul _)).inter hV,
        subset_inter (fun x hx => hsW (hhalf x hx)) hsV,
        (huh.mono inter_subset_left).sub (hcv.mono inter_subset_right)⟩
    have hheq : EqOn (ellipticOp (fun x => B ((r / 2) • x)) h) (fun _ => 0) (Metric.ball 0 1) := by
      intro x hx
      have hxc := Metric.ball_subset_closedBall hx
      have hx2 : (2⁻¹ : ℝ) • x ∈ Metric.ball (0 : Point d) 1 := by
        rw [mem_ball_zero_iff] at hx ⊢
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith
      have hsmA (i j α β) : ContDiff ℝ ∞ (fun y => B ((r / 2) • y) i j α β) :=
        (hBsm i j α β).comp (contDiff_const_smul _)
      have hat1 : ContDiffAt ℝ ∞ (fun x => u ((2⁻¹ : ℝ) • x)) x :=
        huh.contDiffAt ((hW.preimage (continuous_const_smul _)).mem_nhds (hsW (hhalf x hxc)))
      have hat2 : ContDiffAt ℝ ∞ v x := hcv.contDiffAt (hV.mem_nhds (hsV hxc))
      rw [ellipticOp_sub (A := fun x => B ((r / 2) • x)) (fun i j α β => (hsmA i j α β).contDiffAt)
        hat1 hat2]
      have hco : (fun x => B ((r / 2) • x)) =
          (fun y => B (r • y)) ∘ fun y : Point d => (2⁻¹ : ℝ) • y := by
        funext y
        simp only [Function.comp_apply, smul_smul]
        rw [div_eq_mul_inv]
      have hdil := ellipticOp_dilation (A := fun y => B (r • y)) (u := u) (s := 2⁻¹) (x := x)
        (hcu.contDiffAt (hW.mem_nhds (hsW (hhalf x hxc))))
        (fun i j α β => ((hBsm i j α β).comp (contDiff_const_smul r)).contDiffAt)
      rw [← hco] at hdil
      change ellipticOp (fun x => B ((r / 2) • x)) (u ∘ fun y => (2⁻¹ : ℝ) • y) x -
        ellipticOp (fun x => B ((r / 2) • x)) v x = 0
      have e1 : (2⁻¹ : ℝ) ^ 2 * r ^ 2 = (r / 2) ^ 2 := by ring
      have e2 : r • (2⁻¹ : ℝ) • x = (r / 2) • x := by rw [smul_smul, div_eq_mul_inv]
      rw [hdil, hueq hx2, hveq hx]
      dsimp only
      rw [smul_smul, e1, e2, sub_self]
    have hb := hlip B hBE hBS (fun q hq => hBC q (by omega)) (r / 2) (by positivity) h hhs hheq i
    have hn : normLp 2 (volume.restrict (Metric.ball (0 : Point d) 1)) h ≤
        (Real.sqrt (2 ^ d) + 1) * (Ce * (r ^ 2 * N)) := by
      have htri : normLp 2 (volume.restrict (Metric.ball (0 : Point d) 1)) h ≤
          normLp 2 (volume.restrict (Metric.ball (0 : Point d) 1)) (fun x => u ((2⁻¹ : ℝ) • x)) +
          normLp 2 (volume.restrict (Metric.ball (0 : Point d) 1)) v := by
        have he : exponent 2 = 2 := by norm_num [exponent]
        unfold normLp
        rw [he]
        exact lpNorm_sub_le hmh (by norm_num)
      have h1 : normLp 2 (volume.restrict (Metric.ball (0 : Point d) 1)) v ≤ Ce * (r ^ 2 * N) := by
        refine hvn.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hN) hCe)
        exact pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h2 := hhn.trans (mul_le_mul_of_nonneg_left hun (Real.sqrt_nonneg _))
      linear_combination htri + h1 + h2
    have hder : derivCoord i h 0 = (2⁻¹ : ℝ) • derivCoord i u 0 - derivCoord i v 0 := by
      have h0 : (0 : Point d) ∈ Metric.closedBall (0 : Point d) 1 := Metric.mem_closedBall_self zero_le_one
      have hud : DifferentiableAt ℝ u ((2⁻¹ : ℝ) • (0 : Point d)) :=
        (hcu.contDiffAt (hW.mem_nhds (hsW (hhalf 0 h0)))).differentiableAt (by simp)
      have hvd : DifferentiableAt ℝ v 0 :=
        (hcv.contDiffAt (hV.mem_nhds (hsV h0))).differentiableAt (by simp)
      have huhd : DifferentiableAt ℝ (fun x => u ((2⁻¹ : ℝ) • x)) 0 :=
        (huh.contDiffAt ((hW.preimage (continuous_const_smul _)).mem_nhds
          (hsW (hhalf 0 h0)))).differentiableAt (by simp)
      have h1 := derivCoord_dilation (u := u) (s := 2⁻¹) (x := 0) hud i
      rw [smul_zero] at h1
      rw [← h1]
      unfold derivCoord
      rw [show h = fun x => u ((2⁻¹ : ℝ) • x) - v x from rfl, fderiv_fun_sub huhd hvd]
      rfl
    have e : r⁻¹ • derivCoord i u 0 - (r / 2)⁻¹ • derivCoord i v 0 =
        (2 / r) • derivCoord i h 0 := by
      rw [hder, smul_sub, smul_smul, inv_div]
      congr 2
      field_simp
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hn hL.le))
      (by positivity)).trans (le_of_eq ?_)
    dsimp [Kd]
    field_simp
  -- all radii
  have hall (n : ℕ) : ∀ r : ℝ, 2 ≤ r → r ≤ s → r < 2 ^ n * 4 → ∀ u, S r u →
      ‖r⁻¹ • derivCoord i u 0‖ ≤ 2 * Kd * (r * N) + C3 * (N + N') := by
    induction n with
    | zero =>
        intro r hr hrs h4 u hu
        refine (hlast r hr (by simpa using h4) hrs u hu).trans (le_add_of_nonneg_left ?_)
        have : 0 ≤ r := by linarith
        positivity
    | succ n ih =>
        intro r hr hrs h4 u hu
        have hr0 : 0 ≤ r := by linarith
        rcases lt_or_ge r 4 with h | h
        · exact (hlast r hr h hrs u hu).trans (le_add_of_nonneg_left (by positivity))
        obtain ⟨v, hv⟩ := hex (r / 2) (by linarith) (by linarith)
        have h1 := ih (r / 2) (by linarith) (by linarith) (by rw [pow_succ] at h4; linarith) v hv
        have h2 := hstep r h u v hu hv
        have h3 := norm_le_norm_add_norm_sub' (r⁻¹ • derivCoord i u 0)
          ((r / 2)⁻¹ • derivCoord i v 0)
        linear_combination h1 + h2 + h3
  -- the largest ball
  obtain ⟨u, hu⟩ := hex s (by linarith) le_rfl
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt s (one_lt_two (α := ℝ))
  have htop := hall n s (by linarith) le_rfl (by
    have : (0 : ℝ) ≤ 2 ^ n := by positivity
    linarith) u hu
  obtain ⟨hus, hueq, hun⟩ := hu
  let Lin : Field d m := fun y => ∑ j, y j • X j 0
  have hLin : ContDiff ℝ ∞ Lin :=
    ContDiff.sum fun j _ => ContDiff.smul
      (show ContDiff ℝ ∞ (fun y : Point d => y j) from contDiff_euclidean.mp contDiff_id j)
      contDiff_const
  have hLind (y : Point d) (k : Fin d) : derivCoord k Lin y = X k 0 := by
    let T : Point d →L[ℝ] Value m := ∑ j, (PiLp.proj 2 (fun _ : Fin d => ℝ) j).smulRight (X j 0)
    have hT : Lin = T := by
      funext w
      simp [Lin, T]
    unfold derivCoord
    rw [hT, T.fderiv]
    simp [T, basis, PiLp.single_apply]
  let Ψ : Field d m := fun y => Φ y + Lin y
  have hΨU : ContDiffOn ℝ ∞ Ψ U := hΦU.add hLin.contDiffOn
  have hΨd (y : Point d) (hy : y ∈ U) (k : Fin d) :
      derivCoord k Ψ y = derivCoord k Φ y + X k 0 := by
    rw [← hLind y k]
    unfold derivCoord
    rw [show Ψ = fun y => Φ y + Lin y from rfl, fderiv_fun_add
      ((hΦU.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))
      (hLin.differentiable (by simp) y)]
    rfl
  have hΨeq (x : Point d) (hx : x ∈ Metric.ball (0 : Point d) s) : ellipticOp B Ψ x = f x := by
    have hxU : x ∈ U := hsU (Metric.ball_subset_closedBall hx)
    have hdΦ (k : Fin d) : ContDiffOn ℝ ∞ (derivCoord k Φ) U := HigherEnergy.coord_deriv hU hΦU k
    let Q : Fin d → Field d m := fun k y => act (B y) (fun j => derivCoord j Φ y + X j y) k
    have hQ (k) : ContDiffOn ℝ ∞ (Q k) U := by
      refine contDiffOn_euclidean.mpr fun α => ?_
      change ContDiffOn ℝ ∞ (fun y => ∑ j, ∑ β, B y k j α β * (derivCoord j Φ y + X j y) β) U
      exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun β _ =>
        (hBsm k j α β).contDiffOn.mul (contDiffOn_euclidean.mp ((hdΦ j).add (hXU j)) β)
    have hrow (k : Fin d) : derivCoord k (flux B Ψ k) x =
        derivCoord k (Q k) x - derivCoord k (F k) x := by
      have he : flux B Ψ k =ᶠ[𝓝 x] fun y => Q k y - F k y := by
        filter_upwards [hU.mem_nhds hxU] with y hy
        ext α
        change (∑ j, ∑ β, B y k j α β * derivCoord j Ψ y β) =
          (∑ j, ∑ β, B y k j α β * (derivCoord j Φ y + X j y) β) -
            ∑ j, ∑ β, B y k j α β * (X j y - X j 0) β
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [hΨd y hy j]
        simp only [PiLp.add_apply, PiLp.sub_apply]
        ring
      unfold derivCoord
      rw [he.fderiv_eq, fderiv_fun_sub (((hQ k).contDiffAt (hU.mem_nhds hxU)).differentiableAt
        (by simp)) (((hFU k).contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp))]
      rfl
    have h := heq x hx
    change (∑ k, derivCoord k (Q k) x) = -Y x at h
    unfold ellipticOp
    simp only [hrow, Finset.sum_sub_distrib, h]
    change _ = Y x + ∑ i, derivCoord i (F i) x
    abel
  let Ψs : Field d m := fun x => Ψ (s • x)
  let h : Field d m := fun x => Ψs x - u x
  obtain ⟨W, hW, hsW, hcu⟩ := hus
  let V := (fun x : Point d => s • x) ⁻¹' U
  have hV : IsOpen V := hU.preimage (continuous_const_smul s)
  have hBV : Metric.closedBall (0 : Point d) 1 ⊆ V := fun x hx => hsU (hmapsU s hs0.le le_rfl x hx)
  have hΨs : ContDiffOn ℝ ∞ Ψs V :=
    hΨU.comp (contDiff_const_smul s).contDiffOn fun _ h => h
  have hhs : SmoothNear (Metric.closedBall 0 1) h :=
    ⟨V ∩ W, hV.inter hW, subset_inter hBV hsW,
      (hΨs.mono inter_subset_left).sub (hcu.mono inter_subset_right)⟩
  have hheq : EqOn (ellipticOp (fun x => B (s • x)) h) (fun _ => 0) (Metric.ball 0 1) := by
    intro x hx
    have hxc := Metric.ball_subset_closedBall hx
    have hxs : s • x ∈ Metric.ball (0 : Point d) s := by
      rw [mem_ball_zero_iff] at hx ⊢
      rw [norm_smul, Real.norm_of_nonneg hs0.le]
      exact mul_lt_of_lt_one_right hs0 hx
    rw [ellipticOp_sub (A := fun x => B (s • x))
      (fun i j α β => ((hBsm i j α β).comp (contDiff_const_smul s)).contDiffAt)
      (hΨs.contDiffAt (hV.mem_nhds (hBV hxc))) (hcu.contDiffAt (hW.mem_nhds (hsW hxc)))]
    have hdil := ellipticOp_dilation (A := B) (u := Ψ) (s := s) (x := x)
      (hΨU.contDiffAt (hU.mem_nhds (hBV hxc))) (fun i j α β => (hBsm i j α β).contDiffAt)
    change ellipticOp (B ∘ fun y => s • y) (Ψ ∘ fun y => s • y) x -
      ellipticOp (fun x => B (s • x)) u x = 0
    rw [hdil, hΨeq _ hxs, hueq hx, sub_self]
  have hb := hlip B hBE hBS (fun q hq => hBC q (by omega)) s hs0 h hhs hheq i
  let SX := ∑ j, ‖X j 0‖
  have hSX : 0 ≤ SX := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hmu := (norm_half ⟨W, hW, hsW, hcu⟩).2.1
  have hmΨ : SmoothNear (Metric.closedBall 0 1) Ψs := ⟨V, hV, hBV, hΨs⟩
  have hmΨ2 := (norm_half hmΨ).2.1
  have hΨn : normLp 2 (volume.restrict (Metric.ball (0 : Point d) 1)) Ψs ≤ SV * (P + s * SX) := by
    refine norm_bounded (by positivity) hmΨ2 fun x hx => ?_
    have hxc := Metric.ball_subset_closedBall hx
    have hy := hmapsU s hs0.le le_rfl x hxc
    refine (norm_add_le _ _).trans (add_le_add (hbound _ hy).1 ?_)
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (PiLp.norm_apply_le (s • x) j).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hs0.le]
    exact mul_le_of_le_one_right hs0.le (mem_closedBall_zero_iff.mp hxc)
  have hhn : normLp 2 (volume.restrict (Metric.ball (0 : Point d) 1)) h ≤
      SV * (P + s * SX) + Ce * (s ^ 2 * N) := by
    have he : exponent 2 = 2 := by norm_num [exponent]
    refine le_trans ?_ (add_le_add hΨn hun)
    unfold normLp
    rw [he]
    exact lpNorm_sub_le hmΨ2 (by norm_num)
  have hder : derivCoord i h 0 = s • (derivCoord i Φ 0 + X i 0) - derivCoord i u 0 := by
    have h0 : (0 : Point d) ∈ Metric.closedBall (0 : Point d) 1 := Metric.mem_closedBall_self zero_le_one
    have h0U : (0 : Point d) ∈ U := hsU h0s
    have hud : DifferentiableAt ℝ u 0 :=
      (hcu.contDiffAt (hW.mem_nhds (hsW h0))).differentiableAt (by simp)
    have hΨsd : DifferentiableAt ℝ Ψs 0 :=
      (hΨs.contDiffAt (hV.mem_nhds (hBV h0))).differentiableAt (by simp)
    have hΨ0 : DifferentiableAt ℝ Ψ (s • (0 : Point d)) := by
      rw [smul_zero]
      exact (hΨU.contDiffAt (hU.mem_nhds h0U)).differentiableAt (by simp)
    have h1 := derivCoord_dilation (u := Ψ) (s := s) (x := 0) hΨ0 i
    rw [smul_zero, hΨd 0 h0U i] at h1
    rw [← h1]
    unfold derivCoord
    rw [show h = fun x => Ψs x - u x from rfl, fderiv_fun_sub hΨsd hud]
    rfl
  have e : derivCoord i Φ 0 = s⁻¹ • derivCoord i h 0 + s⁻¹ • derivCoord i u 0 - X i 0 := by
    rw [hder, ← smul_add, sub_add_cancel, inv_smul_smul₀ hs0.ne', add_sub_cancel_right]
  have h1 : ‖s⁻¹ • derivCoord i h 0‖ ≤ L * SV * (P / s) + L * SV * SX + L * Ce * (s * N) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs0.le)]
    refine (mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hhn hL.le))
      (inv_nonneg.mpr hs0.le)).trans (le_of_eq ?_)
    field_simp
  have h2 : ‖X i 0‖ ≤ SX :=
    Finset.single_le_sum (f := fun j => ‖X j 0‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  have h3 : ‖derivCoord i Φ 0‖ ≤ (L * SV * (P / s) + L * SV * SX + L * Ce * (s * N)) +
      (2 * Kd * (s * N) + C3 * (N + N')) + SX := by
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 htop)) h2)
  refine h3.trans ?_
  have hNs : N ≤ s * N := le_mul_of_one_le_left hN (by linarith)
  have hPs : 0 ≤ P / s := div_nonneg hP hs0.le
  have hsN : 0 ≤ s * N := mul_nonneg hs0.le hN
  have t1 := mul_le_mul_of_nonneg_left hNs hC3
  have t2 : 0 ≤ (L * Ce + 2 * Kd + 2 * C3 + 1) * (P / s) := by positivity
  have t3 : 0 ≤ (L * Ce + 2 * Kd + 2 * C3) * SX := by positivity
  have t4 : 0 ≤ (L * SV + C3 + 1) * (s * N) := by positivity
  have t5 : 0 ≤ (L * SV + L * Ce + 2 * Kd + C3 + 1) * N' := by positivity
  linear_combination t1 + t2 + t3 + t4 + t5

end BoundaryLayers
