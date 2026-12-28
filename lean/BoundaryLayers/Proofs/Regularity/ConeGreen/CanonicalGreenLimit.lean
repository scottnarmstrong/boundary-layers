/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreen.FiniteGreenIntegral
public import BoundaryLayers.Proofs.Regularity.ConeGreen.ExactRotated
import BoundaryLayers.Proofs.Regularity.ConeGreen.ModeCross
import BoundaryLayers.Proofs.Regularity.BallSlope.Modes
import BoundaryLayers.Proofs.Regularity.ConeSum.Coefficients
import BoundaryLayers.Proofs.Cell.CellColumns.CellColumns
import BoundaryLayers.Proofs.Phase.WeightedSpectraAndLattice.WeightFacts

/-! Convergence of the canonical finite Dirichlet Green pairings. -/

open Filter MeasureTheory Set
open scoped Topology

namespace BoundaryLayers.ConeGreen

variable {d m : ℕ}

private theorem add_pair_integral_bound {a b : ℝ → ℝ} (ha : IntegrableOn a (Ioi 0))
    (hb : IntegrableOn b (Ioi 0)) {M N : ℝ}
    (hA : (∫ t in Ioi (0 : ℝ), ‖a t‖) ≤ M) (hB : (∫ t in Ioi (0 : ℝ), ‖b t‖) ≤ N) :
    (∫ t in Ioi (0 : ℝ), ‖a t + b t‖) ≤ M + N := by
  calc
    _ ≤ ∫ t in Ioi (0 : ℝ), ‖a t‖ + ‖b t‖ :=
      integral_mono (ha.add hb).norm (ha.norm.add hb.norm) fun t => norm_add_le _ _
    _ ≤ _ := by rw [integral_add ha.norm hb.norm]; exact add_le_add hA hB

public theorem canonical_dirichlet_green_limit {A : Coeff d m} {ell : ℝ}
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (hA : SmoothCoefficients A) (he : Elliptic ell A) (hL : PhaseKernelRep A 1 0 L)
    (hac : ∀ g, (ell / 2) * ‖g‖ ^ 2 ≤ (inner ℂ g (L g)).re)
    {k : PhaseMode d} (hk : k ≠ 0) {f f' : Field d m} (hf : TorusSmooth f) (hf' : TorusSmooth f')
    {v v' : LiftFunction d m} (hv : DirichletLift A (direction k) f v)
    (hv' : DirichletLift (adjoint A) (direction k) f' v')
    (x y : PhaseSeq d (PhaseVec (Fin m))) (hx : ∀ j, x j = phaseSlice f j)
    (hy : ∀ j, y j = phaseSlice f' j) (ω : Point d) :
    (∀ R j, IntegrableOn (finiteCrossMode (ContinuousLinearMap.adjoint L) L R (direction k) ω y x j) (Ioi 0)) ∧
    (∀ R j, IntegrableOn (finiteCrossMode L (ContinuousLinearMap.adjoint L) R (direction k) ω x y j) (Ioi 0)) ∧
    Tendsto (fun R => -(∑' j, ∫ t in Ioi (0 : ℝ), finiteGreenMode L R (direction k) ω x y j t)) atTop
      (𝓝 (layerGreen A (direction k) ω v v')) := by
  let K := ContinuousLinearMap.adjoint L
  let n := direction k
  have hn := RationalLimit.direction_norm hk
  have ha := CellAdjointCoefficients.proof d m ell A
  have hA' := ha.2.1 hA
  have he' := ha.1 he
  have hL' := ConeSum.adjointOperator hL
  have hac' := (BallSlope.accretive_adjoint L (M := ‖L‖) ⟨le_rfl, hac⟩).2
  obtain ⟨N, hN, _⟩ := PhaseWeightFacts.proof d
  have hSum : Summable (modeDecay (d := d) N) := by
    change Summable (fun j : PhaseMode d => ((1 + ‖lattice j‖) ^ N)⁻¹)
    simpa only [phaseWeight, zpow_neg, zpow_natCast, one_mul] using hN
  obtain ⟨U, hU₀, hU⟩ := dirichlet_potential_depth L hA he hL hac hk hf hv x hx N
  obtain ⟨U', hU'₀, hU'⟩ := dirichlet_potential_depth K hA' he' hL' hac' hk hf' hv' y hy N
  obtain ⟨P, _, hP⟩ := dirichlet_gradient_depth L hA he hL hac hk hf hv x hx N
  obtain ⟨P', _, hP'⟩ := dirichlet_gradient_depth K hA' he' hL' hac' hk hf' hv' y hy N
  obtain ⟨Q, B, _, _, hQ⟩ := dirichlet_flux_depth L hA he hL hac hk hf hv x hx ω
  obtain ⟨Q', B', _, _, hQ'⟩ := dirichlet_flux_depth K hA' he' hL' hac' hk hf' hv' y hy ω
  let a (j : PhaseMode d) (t : ℝ) := inner ℂ
    (exactPhasePart n v' j t + -rotatedContract n n j (fun s => phaseE n v' s j) t)
    (rotatedContract n ω j (fun s => phaseQ A n v s j) t)
  let b (j : PhaseMode d) (t : ℝ) := inner ℂ
    (exactPhasePart n v j t + -rotatedContract n n j (fun s => phaseE n v s j) t)
    (rotatedContract n ω j (fun s => phaseQ (adjoint A) n v' s j) t)
  let aR (R : ℕ) := finiteCrossMode K L R n ω y x
  let bR (R : ℕ) := finiteCrossMode L K R n ω x y
  have hcross (j : PhaseMode d) := mode_cross_limit (mul_nonneg hU'₀ (modeDecay_nonneg N j))
    (hU' j) (hP' j) (hQ j)
  have hcross' (j : PhaseMode d) := mode_cross_limit (mul_nonneg hU₀ (modeDecay_nonneg N j))
    (hU j) (hP j) (hQ' j)
  have hia (R : ℕ) (j : PhaseMode d) : IntegrableOn (aR R j) (Ioi 0) :=
    ((hcross j).2.1 R).1
  have hib (R : ℕ) (j : PhaseMode d) : IntegrableOn (bR R j) (Ioi 0) :=
    ((hcross' j).2.1 R).1
  refine ⟨hia, hib, ?_⟩
  let major (j : PhaseMode d) := (U' * Q + P' * B + U * Q' + P * B') * modeDecay N j
  have hMaj (j : PhaseMode d) :
      U' * modeDecay N j * Q + P' * modeDecay N j * B +
        (U * modeDecay N j * Q' + P * modeDecay N j * B') = major j := by
    dsimp [major]
    ring
  have hEq (j : PhaseMode d) :
      exactGreenMode A n ω v v' j =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun t => (a j t).re + (b j t).re := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    exact congrArg₂ (· + ·)
      (congrArg Complex.re (exact_rotated_pair (ω := ω) (A := A) (v := v) hv'.1 j ht).symm)
      (congrArg Complex.re (exact_rotated_pair (ω := ω) (A := adjoint A) (v := v') hv.1 j ht).symm)
  have hEqR (R : ℕ) (j : PhaseMode d) :
      finiteGreenMode L R n ω x y j = fun t => (aR R j t).re + (bR R j t).re := rfl
  refine dirichlet_green_limit_of_modes hA hA' hn hv.1 hv'.1 (B := major) ?_ (hSum.mul_left _) ?_ ?_ ?_
  · intro j
    exact ((re_mode_depth (hcross j).1.1).1.add (re_mode_depth (hcross' j).1.1).1).congr (hEq j).symm
  · intro R j
    rw [hEqR]
    apply (norm_integral_le_integral_norm _).trans
    exact (add_pair_integral_bound (re_mode_depth (hia R j)).1 (re_mode_depth (hib R j)).1
      ((re_mode_depth (hia R j)).2.trans ((hcross j).2.1 R).2)
      ((re_mode_depth (hib R j)).2.trans ((hcross' j).2.1 R).2)).trans_eq (hMaj j)
  · intro j
    rw [integral_congr_ae ((hEq j).mono fun t ht => congrArg norm ht)]
    exact (add_pair_integral_bound (re_mode_depth (hcross j).1.1).1 (re_mode_depth (hcross' j).1.1).1
      ((re_mode_depth (hcross j).1.1).2.trans (hcross j).1.2)
      ((re_mode_depth (hcross' j).1.1).2.trans (hcross' j).1.2)).trans_eq (hMaj j)
  · intro j
    have haL := re_mode_limit (hcross j).1.1 (fun R => hia R j) (hcross j).2.2
    have hbL := re_mode_limit (hcross' j).1.1 (fun R => hib R j) (hcross' j).2.2
    rw [integral_congr_ae (hEq j), integral_add
      (re_mode_depth (hcross j).1.1).1 (re_mode_depth (hcross' j).1.1).1]
    refine (haL.add hbL).congr' (Eventually.of_forall fun R => ?_)
    exact (integral_add (re_mode_depth (hia R j)).1 (re_mode_depth (hib R j)).1).symm

end BoundaryLayers.ConeGreen
