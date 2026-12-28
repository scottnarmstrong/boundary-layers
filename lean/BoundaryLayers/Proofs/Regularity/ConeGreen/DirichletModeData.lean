/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreen.PhaseEstimate
public import BoundaryLayers.Proofs.Regularity.ConeGreen.FluxTail
public import BoundaryLayers.Proofs.Regularity.ConeGreen.RotatedTail
import BoundaryLayers.Proofs.Regularity.RationalLimit.DirichletEnergy

/-! Depth convergence and bounds for the three parts of the Dirichlet modes. -/

open Filter MeasureTheory Set
open scoped Topology

namespace BoundaryLayers.ConeGreen

open RationalLimit

variable {d m : ℕ}

local notation "depth" => (volume.restrict (Ioi (0 : ℝ)))

@[expose] public noncomputable def modeDecay (N : ℕ) (j : PhaseMode d) : ℝ :=
  ((1 + ‖lattice j‖) ^ N)⁻¹

public theorem modeDecay_nonneg (N : ℕ) (j : PhaseMode d) : 0 ≤ modeDecay N j := by
  unfold modeDecay
  positivity

public structure PotentialDepth (u : ℝ → PhaseVec (Fin m)) (uR : ℕ → ℝ → PhaseVec (Fin m))
    (M : ℝ) : Prop where
  exact_meas : AEStronglyMeasurable u depth
  finite_meas : ∀ R, AEStronglyMeasurable (uR R) depth
  exact_bound : ∀ᵐ t ∂depth, ‖u t‖ ≤ M
  finite_bound : ∀ R, ∀ᵐ t ∂depth, ‖uR R t‖ ≤ M
  uniform_limit : ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ R in atTop, ∀ᵐ t ∂depth, ‖uR R t - u t‖ ≤ e R

public structure SquareDepth (p : ℝ → PhaseVec (Fin m)) (pR : ℕ → ℝ → PhaseVec (Fin m))
    (M : ℝ) : Prop where
  exact_mem : MemLp p 2 depth
  finite_mem : ∀ R, MemLp (pR R) 2 depth
  exact_bound : Real.sqrt (∫ t in Ioi (0 : ℝ), ‖p t‖ ^ 2) ≤ M
  finite_bound : ∀ R, Real.sqrt (∫ t in Ioi (0 : ℝ), ‖pR R t‖ ^ 2) ≤ M
  square_limit : Tendsto (fun R => ∫ t in Ioi (0 : ℝ), ‖pR R t - p t‖ ^ 2) atTop (𝓝 0)

public structure FluxDepth (q : ℝ → PhaseVec (Fin m)) (qR : ℕ → ℝ → PhaseVec (Fin m))
    (M B : ℝ) : Prop extends SquareDepth q qR B where
  exact_int : IntegrableOn q (Ioi 0)
  finite_int : ∀ R, IntegrableOn (qR R) (Ioi 0)
  exact_l1 : (∫ t in Ioi (0 : ℝ), ‖q t‖) ≤ M
  finite_l1 : ∀ R, (∫ t in Ioi (0 : ℝ), ‖qR R t‖) ≤ M
  l1_limit : Tendsto (fun R => ∫ t in Ioi (0 : ℝ), ‖qR R t - q t‖) atTop (𝓝 0)

variable {A : Coeff d m} {ell : ℝ}
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (hA : SmoothCoefficients A) (he : Elliptic ell A) (hL : PhaseKernelRep A 1 0 L)
    (hac : ∀ g, (ell / 2) * ‖g‖ ^ 2 ≤ (inner ℂ g (L g)).re)
    {k : PhaseMode d} (hk : k ≠ 0) {f : Field d m} (hf : TorusSmooth f)
    {v : LiftFunction d m} (hv : DirichletLift A (direction k) f v)
    (x : PhaseSeq d (PhaseVec (Fin m))) (hx : ∀ j, x j = phaseSlice f j)

include hA he hL hac hk hf hv hx

public theorem dirichlet_potential_depth (N : ℕ) :
    ∃ C ≥ 0, ∀ j, PotentialDepth (exactPhasePart (direction k) v j)
      (fun R => finitePhasePart L R (direction k) x j) (C * modeDecay N j) := by
  obtain ⟨C, hC, hB⟩ := phase_part_rapid L hA he hL hac hk hf x hx N
  refine ⟨C, hC, fun j => ?_⟩
  obtain ⟨e, he', hE⟩ := phase_part_limit L hA he hL hac hk hf hv x hx j
  have ha := ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := 0))
  refine ⟨exact_phase_measurable hv.1 j, fun R => finite_phase_measurable L R _ x j, ?_, ?_, e, he', ?_⟩
  · exact ha.mono fun t ht => phase_part_exact_bound he' hE (fun R t ht => hB R j t ht) (le_of_lt ht)
  · exact fun R => ha.mono fun t ht => hB R j t (le_of_lt ht)
  · exact Eventually.of_forall fun R => ha.mono fun t ht => hE R t (le_of_lt ht)

public theorem dirichlet_gradient_depth (N : ℕ) :
    ∃ C ≥ 0, ∀ j, SquareDepth
      (fun t => -rotatedContract (direction k) (direction k) j (fun s => phaseE (direction k) v s j) t)
      (fun R t => -rotatedContract (direction k) (direction k) j
        (fun s => ballDirichletGradient L R (direction k) x s j) t) (C * modeDecay N j) := by
  have hell : 0 < ell / 2 := by have := he.1; positivity
  obtain ⟨C, κ, hC, _, hB⟩ := dirichlet_mode_energy L hA he hL hk f hf x hx N
  let D := ‖phaseContractCLM (m := m) (direction k)‖ ^ 2 * C
  refine ⟨Real.sqrt (2 * D), Real.sqrt_nonneg _, fun j => ?_⟩
  obtain ⟨hp, hpR, hpL⟩ := dirichlet_mode_compare L hell hac hA hL (direction_norm hk) hv x hx j
  have hpm := (rotatedContract_memLp (direction k) (direction k) j hp).neg
  have hpRm R := (rotatedContract_memLp (direction k) (direction k) j (hpR R)).neg
  have hpLim := rotatedContract_square_limit (direction k) (direction k) j hp hpR hpL
  have hpB R :
      (∫ t in Ioi (0 : ℝ), ‖-rotatedContract (direction k) (direction k) j
        (fun s => ballDirichletGradient L R (direction k) x s j) t‖ ^ 2) ≤ D * modeDecay N j ^ 2 := by
    simp only [norm_neg]
    exact (rotatedContract_square_le (direction k) (direction k) j (hpR R)).trans (by
      have hb := hB R j 0 le_rfl
      simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at hb
      exact (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq (by simp only [D, modeDecay, mul_assoc]))
  have hl : Tendsto (fun R => ∫ t in Ioi (0 : ℝ),
      ‖-rotatedContract (direction k) (direction k) j (fun s => ballDirichletGradient L R (direction k) x s j) t -
        -rotatedContract (direction k) (direction k) j (fun s => phaseE (direction k) v s j) t‖ ^ 2)
        atTop (𝓝 0) := by
    simpa only [neg_sub_neg, norm_sub_rev] using hpLim
  refine ⟨hpm, hpRm, ?_, fun R => ?_, hl⟩
  · apply (Real.sqrt_le_sqrt (limit_square_bound hpm hpRm hpB hl)).trans_eq
    rw [← mul_assoc, Real.sqrt_mul (by positivity : 0 ≤ 2 * D), Real.sqrt_sq (modeDecay_nonneg _ _)]
  · apply (Real.sqrt_le_sqrt (hpB R)).trans
    rw [Real.sqrt_mul (by positivity : 0 ≤ D), Real.sqrt_sq (modeDecay_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith [show 0 ≤ D by positivity]))
      (modeDecay_nonneg _ _)

public theorem dirichlet_flux_depth (ω : Point d) :
    ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧ ∀ j, FluxDepth
      (rotatedContract (direction k) ω j (fun t => phaseQ A (direction k) v t j))
      (fun R => rotatedContract (direction k) ω j
        (fun t => ballDirichletFlux L R (direction k) x t j)) M B := by
  have hell : 0 < ell / 2 := by have := he.1; positivity
  have hq j := dirichlet_flux_compare L hell hac hA hL (direction_norm hk) hv x hx j
  obtain ⟨C, κ, hC, hκ, hB⟩ := dirichlet_flux_mode_tail L hA he hL hk hf x hx
    (fun R j => (dirichlet_mode_compare L hell hac hA hL (direction_norm hk) hv x hx j).2.1 R)
    (fun R j => (hq j).2.1 R)
  let D := ‖phaseContractCLM (m := m) ω‖ ^ 2 * C
  have hD : 0 ≤ D := by positivity
  refine ⟨Real.sqrt (2 * D) / (1 - Real.exp (-(κ / 2))), Real.sqrt (2 * D),
    div_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))),
    Real.sqrt_nonneg _, fun j => ?_⟩
  obtain ⟨hq₀, hqR, hqL⟩ := hq j
  have hqm := rotatedContract_memLp (direction k) ω j hq₀
  have hqRm R := rotatedContract_memLp (direction k) ω j (hqR R)
  have hl := rotatedContract_square_limit (direction k) ω j hq₀ hqR hqL
  have hb R := rotated_tail_bound (direction k) ω j (hqR R) (hB R j)
  have hb₀ R : (∫ t in Ioi (0 : ℝ), ‖rotatedContract (direction k) ω j
      (fun t => ballDirichletFlux L R (direction k) x t j) t‖ ^ 2) ≤ D := by
    simpa only [mul_zero, neg_zero, Real.exp_zero, mul_one] using hb R 0 le_rfl
  obtain ⟨hi, hiR, hqB, hqBR, hL₁⟩ := uniform_flux_depth hqm hqRm hD hκ hb hl
  refine ⟨⟨hqm, hqRm, Real.sqrt_le_sqrt (limit_square_bound hqm hqRm hb₀ hl),
    fun R => Real.sqrt_le_sqrt ((hb₀ R).trans (by linarith)), hl⟩, hi, hiR, hqB, hqBR, hL₁⟩

end BoundaryLayers.ConeGreen
