/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreen.DepthLimit
public import BoundaryLayers.Proofs.Regularity.ConeGreen.PairLimit
public import BoundaryLayers.Proofs.Regularity.RationalLimit.TailCalculus
import BoundaryLayers.Proofs.Regularity.RationalLimit.DirichletEnergy
import all BoundaryLayers.Proofs.Regularity.RationalLimit.DirichletTail
import BoundaryLayers.Proofs.Regularity.RationalLimit.Geometry
import BoundaryLayers.Proofs.Regularity.RationalLimit.Finite
import BoundaryLayers.Proofs.Regularity.BallExact.Finite
import all BoundaryLayers.Proofs.Regularity.RationalLimit.DirichletCompare
public import BoundaryLayers.Proofs.Regularity.BallSlope.Modes
import all BoundaryLayers.Proofs.Regularity.BallSlope.Decay

/-! Recovery of the finite Dirichlet potential from its gradient at a rational pole. -/

open Filter MeasureTheory Set
open scoped Topology

namespace BoundaryLayers.ConeGreen

open RationalLimit BallExact

variable {d m : ℕ}

/-- The dephased potential in a retained mode, recovered by the depth primitive. -/
@[expose] public noncomputable def dirichlet_pole_potential
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (R : ℕ) (n : Point d) (x : PhaseSeq d (PhaseVec (Fin m))) (j : PhaseMode d) (t : ℝ) :
    PhaseVec (Fin m) :=
  x j + ∫ s in 0..t, -phaseContractCLM n (phaseRotation n j s • ballDirichletGradient L R n x s j)

/-- Mode comparison in the absolute depth integral gives uniform convergence of the recovered
Dirichlet potential in each retained mode. -/
public theorem dirichlet_pole_potential_limit {A : Coeff d m} {ell : ℝ}
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (hA : SmoothCoefficients A) (he : Elliptic ell A) (hL : PhaseKernelRep A 1 0 L)
    (hac : ∀ g, (ell / 2) * ‖g‖ ^ 2 ≤ (inner ℂ g (L g)).re)
    {k : PhaseMode d} (hk : k ≠ 0) {v : LiftFunction d m} {f : Field d m}
    (hf : TorusSmooth f) (hv : DirichletLift A (direction k) f v)
    (x : PhaseSeq d (PhaseVec (Fin m))) (hx : ∀ j, x j = phaseSlice f j)
    (j : PhaseMode d) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ R t, 0 ≤ t →
        ‖dirichlet_pole_potential L R (direction k) x j t - phaseSlice (fun θ => v (θ, t)) j‖ ≤ e R := by
  let n := direction k
  let F := fun t => phaseE n v t j
  let G := fun R t => ballDirichletGradient L R n x t j
  let T := (phaseContractCLM (m := m) n).restrictScalars ℝ
  let S := fun t => phaseRotation n j t
  have hEll : 0 < ell / 2 := by have := he.1; positivity
  obtain ⟨hF, hG, hconv⟩ := dirichlet_mode_compare L hEll hac hA hL (direction_norm hk) hv x hx j
  obtain ⟨C, κ, hC, hκ, hB⟩ := dirichlet_mode_energy L hA he hL hk f hf x hx 0
  have htail (R : ℕ) (s : ℝ) (hs : 0 ≤ s) :
      (∫ t in Ioi s, ‖G R t‖ ^ 2) ≤ C * Real.exp (-(κ * s)) := by
    simpa only [G, n, pow_zero, inv_one, one_pow, mul_one] using hB R j s hs
  obtain ⟨hFi, _, _⟩ := tendsto_integral_depth hF hG hC hκ htail hconv
  have hGi (R : ℕ) : IntegrableOn (G R) (Ioi 0) :=
    (integrable_depth_tail (hG R) hC hκ (htail R) 0 le_rfl).1
  have hS : Continuous S := continuous_phaseRotation n j
  have hnorm (t : ℝ) : ‖S t‖ = 1 := norm_phaseRotation n j t
  have hrot {u : ℝ → PhaseGrad d m} (hu : IntegrableOn u (Ioi 0)) :
      IntegrableOn (fun t => S t • u t) (Ioi 0) := by
    refine hu.norm.mono' (hS.aestronglyMeasurable.smul hu.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun t => by rw [norm_smul, hnorm, one_mul]
  have hD := (dirichlet_mode_integral_error L hA he hL hac hk hf hv x hx j).const_mul ‖T‖
  simp only [mul_zero] at hD
  refine ⟨_, hD, fun R t ht => ?_⟩
  have hft := (exact_mode_integral hv (direction_norm hk) j (hrot hFi)).1 t ht
  change phaseSlice (fun θ => v (θ, t)) j = phaseSlice f j + ∫ s in 0..t, -T (S s • F s) at hft
  rw [hft]
  have hv' : IntegrableOn (fun s => -T (S s • F s)) (Ioi 0) := (T.integrable_comp (hrot hFi)).neg
  have hu' : IntegrableOn (fun s => -T (S s • G R s)) (Ioi 0) := (T.integrable_comp (hrot (hGi R))).neg
  change ‖(x j + ∫ s in 0..t, -T (S s • G R s)) -
    (phaseSlice f j + ∫ s in 0..t, -T (S s • F s))‖ ≤ _
  rw [hx, add_sub_add_left_eq_sub]
  refine (primitive_error_le hu' hv' ht).trans ?_
  rw [← integral_const_mul]
  refine integral_mono (hu'.sub hv').norm (((hGi R).sub hFi).norm.const_mul ‖T‖) fun s => ?_
  change ‖-T (S s • G R s) - -T (S s • F s)‖ ≤ ‖T‖ * ‖G R s - F s‖
  rw [neg_sub_neg, norm_sub_rev, ← map_sub, ← smul_sub]
  refine (T.le_opNorm _).trans_eq ?_
  rw [norm_smul, hnorm, one_mul]

/-- Rapid mode decay of the recovered finite potential, uniformly in depth and truncation. -/
public theorem dirichlet_pole_potential_rapid {A : Coeff d m} {ell : ℝ}
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (hA : SmoothCoefficients A) (he : Elliptic ell A) (hL : PhaseKernelRep A 1 0 L)
    (hac : ∀ g, (ell / 2) * ‖g‖ ^ 2 ≤ (inner ℂ g (L g)).re)
    {k : PhaseMode d} (hk : k ≠ 0) {f : Field d m} (hf : TorusSmooth f)
    (x : PhaseSeq d (PhaseVec (Fin m))) (hx : ∀ j, x j = phaseSlice f j) (N : ℕ) :
    ∃ C ≥ 0, ∀ R j t, 0 ≤ t →
      ‖dirichlet_pole_potential L R (direction k) x j t‖ ≤ C * ((1 + ‖lattice j‖) ^ N)⁻¹ := by
  let n := direction k
  let T := (phaseContractCLM (m := m) n).restrictScalars ℝ
  obtain ⟨C, κ, hC, hκ, hB⟩ := dirichlet_mode_energy L hA he hL hk f hf x hx N
  obtain ⟨C₀, hC₀, hxB⟩ := mode_rapid f hf N
  have hden : 0 < 1 - Real.exp (-(κ / 2)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  let M := Real.sqrt C / (1 - Real.exp (-(κ / 2)))
  have hM : 0 ≤ M := div_nonneg (Real.sqrt_nonneg _) hden.le
  refine ⟨C₀ + ‖T‖ * M, by positivity, fun R j t ht => ?_⟩
  let G := fun s => ballDirichletGradient L R n x s j
  let w := ((1 + ‖lattice j‖) ^ N)⁻¹
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hell : 0 < ell / 2 := by have := he.1; positivity
  obtain ⟨_, _, hState⟩ := state_regular L R n hell hac (direction_norm hk) x
  have hG : MemLp G 2 (volume.restrict (Ioi 0)) := by
    apply RationalLimit.eval_mem
    exact ((arrayExtend (modeBall d R) _).comp (finiteOps L R n).gradient).comp_memLp' hState
  obtain ⟨hi, hb⟩ := integrable_depth_tail hG (show 0 ≤ C * w ^ 2 by positivity) hκ (hB R j) 0 le_rfl
  have hGi : (∫ s in Ioi (0 : ℝ), ‖G s‖) ≤ M * w := by
    simp only [mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one] at hb
    rw [Real.sqrt_mul hC, Real.sqrt_sq hw] at hb
    simpa only [M, div_mul_eq_mul_div] using hb
  let Q := fun s => -T (phaseRotation n j s • G s)
  have hQi : IntegrableOn Q (Ioi 0) := by
    have hrot : IntegrableOn (fun s => phaseRotation n j s • G s) (Ioi 0) := by
      refine hi.norm.mono' ((continuous_phaseRotation n j).aestronglyMeasurable.smul hi.aestronglyMeasurable)
        (Eventually.of_forall fun s => ?_)
      rw [norm_smul, norm_phaseRotation, one_mul]
    exact (T.integrable_comp hrot).neg
  have hpt (s : ℝ) : ‖Q s‖ ≤ ‖T‖ * ‖G s‖ := by
    change ‖-T (phaseRotation n j s • G s)‖ ≤ _
    rw [norm_neg]
    exact (T.le_opNorm _).trans_eq (by rw [norm_smul, norm_phaseRotation, one_mul])
  change ‖x j + ∫ s in 0..t, Q s‖ ≤ (C₀ + ‖T‖ * M) * w
  refine (norm_add_le _ _).trans ?_
  rw [add_mul]
  apply add_le_add
  · rw [hx]
    exact hxB j
  · rw [intervalIntegral.integral_of_le ht]
    calc
      _ ≤ ∫ s in Ioc 0 t, ‖Q s‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ioi 0, ‖Q s‖ :=
        setIntegral_mono_set hQi.norm (Eventually.of_forall fun _ => norm_nonneg _)
          (Eventually.of_forall fun _ hs => Ioc_subset_Ioi_self hs)
      _ ≤ ‖T‖ * ∫ s in Ioi 0, ‖G s‖ := by
        rw [← integral_const_mul]
        exact integral_mono hQi.norm (hi.norm.const_mul ‖T‖) hpt
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hGi (norm_nonneg _)

/-- At every nonzero retained mode the dephased finite potential is the boundary value
plus the primitive of its dephased normal slope. -/
public theorem finite_potential_eq {R : ℕ} {S : Finset (PhaseMode d)} (hS : S ⊆ modeBall d R)
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (n : Point d) {Z : ℝ → ModeArray S (PhaseVec (Fin m)) × ModeArray S (PhaseVec (Fin m))}
    (hZ : ∀ t, HasDerivAt Z ((ballOps L R S n).generator (Z t)) t)
    (j : S) (t : ℝ) :
    phaseRotation n j t • (Z t).1 j =
      (Z 0).1 j + ∫ s in 0..t, phaseRotation n j s • (ballOps L R S n).slope (Z s) ⟨j, hS j.2⟩ := by
  let o := ballOps L R S n
  let jB : modeBall d R := ⟨j, hS j.2⟩
  let D := fun s => o.slope (Z s) jB
  let U := fun s => (Z s).1 j
  let μ := fun s => phaseRotation n j s
  let P := ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : S => PhaseVec (Fin m)) j).comp
    (ContinuousLinearMap.fst ℂ (ModeArray S (PhaseVec (Fin m))) (ModeArray S (PhaseVec (Fin m))))).restrictScalars ℝ
  have hd (s : ℝ) : HasDerivAt U ((Complex.I * (phaseA n j : ℂ)) • U s + D s) s := by
    rw [← BallSlope.modal_potential n L hS (Z s) j]
    exact P.hasFDerivAt.comp_hasDerivAt s (hZ s)
  have hrot (s : ℝ) : HasDerivAt μ (-(Complex.I * (phaseA n j : ℂ)) * μ s) s :=
    BallSlope.phaseFactor_deriv _ _
  have hdu (s : ℝ) : HasDerivAt (fun r => μ r • U r) (μ s • D s) s := by
    have h := (hrot s).smul (hd s)
    convert h using 1
    rw [smul_add, mul_comm (-(Complex.I * (phaseA n j : ℂ))), mul_smul, mul_neg, neg_smul, mul_smul]
    simp only [mul_smul]
    abel
  have hContZ : Continuous Z := continuous_iff_continuousAt.mpr fun s => (hZ s).continuousAt
  have hCont : Continuous (fun s => μ s • D s) :=
    (continuous_phaseRotation n j).smul
      ((PiLp.continuous_apply 2 _ jB).comp (o.slope.continuous.comp hContZ))
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hdu s)
    (hCont.intervalIntegrable (μ := volume) 0 t)
  have hμ : μ 0 = 1 := by simp [μ, phaseRotation]
  change μ t • U t = U 0 + ∫ s in 0..t, μ s • D s
  rw [heq, hμ, one_smul]
  abel

end BoundaryLayers.ConeGreen
