/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreen.PolePotential
import BoundaryLayers.Proofs.Regularity.RationalLimit.PhaseRemoval
import BoundaryLayers.Proofs.Regularity.RationalLayer.Decay
import BoundaryLayers.Proofs.Regularity.Ball.Layer

/-! Uniform convergence of the tangential Fourier contribution to the fixed-phase derivative. -/

open Filter
open scoped Topology

namespace BoundaryLayers.ConeGreen

open RationalLimit

variable {d m : ℕ}

@[expose] public noncomputable def exactPhasePart (n : Point d) (v : LiftFunction d m)
    (j : PhaseMode d) (t : ℝ) : PhaseVec (Fin m) :=
  (Complex.I * (phaseA n j : ℂ)) • phaseSlice (fun θ => v (θ, t)) j

@[expose] public noncomputable def finitePhasePart
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (R : ℕ) (n : Point d) (x : PhaseSeq d (PhaseVec (Fin m))) (j : PhaseMode d) (t : ℝ) :
    PhaseVec (Fin m) :=
  (Complex.I * (phaseA n j : ℂ)) • dirichlet_pole_potential L R n x j t

public theorem phase_part_limit {A : Coeff d m} {ell : ℝ}
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (hA : SmoothCoefficients A) (he : Elliptic ell A) (hL : PhaseKernelRep A 1 0 L)
    (hac : ∀ g, (ell / 2) * ‖g‖ ^ 2 ≤ (inner ℂ g (L g)).re)
    {k : PhaseMode d} (hk : k ≠ 0) {v : LiftFunction d m} {f : Field d m}
    (hf : TorusSmooth f) (hv : DirichletLift A (direction k) f v)
    (x : PhaseSeq d (PhaseVec (Fin m))) (hx : ∀ j, x j = phaseSlice f j)
    (j : PhaseMode d) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ R t, 0 ≤ t →
      ‖finitePhasePart L R (direction k) x j t - exactPhasePart (direction k) v j t‖ ≤ e R := by
  obtain ⟨a, ha, h⟩ := dirichlet_pole_potential_limit L hA he hL hac hk hf hv x hx j
  let c : ℂ := Complex.I * (phaseA (direction k) j : ℂ)
  refine ⟨fun R => ‖c‖ * a R, by simpa only [mul_zero] using ha.const_mul ‖c‖, ?_⟩
  intro R t ht
  change ‖c • _ - c • _‖ ≤ _
  rw [← smul_sub, norm_smul]
  exact mul_le_mul_of_nonneg_left (h R t ht) (norm_nonneg _)

public theorem phase_part_rapid {A : Coeff d m} {ell : ℝ}
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (hA : SmoothCoefficients A) (he : Elliptic ell A) (hL : PhaseKernelRep A 1 0 L)
    (hac : ∀ g, (ell / 2) * ‖g‖ ^ 2 ≤ (inner ℂ g (L g)).re)
    {k : PhaseMode d} (hk : k ≠ 0) {f : Field d m} (hf : TorusSmooth f)
    (x : PhaseSeq d (PhaseVec (Fin m))) (hx : ∀ j, x j = phaseSlice f j) (N : ℕ) :
    ∃ C ≥ 0, ∀ R j t, 0 ≤ t →
      ‖finitePhasePart L R (direction k) x j t‖ ≤ C * ((1 + ‖lattice j‖) ^ N)⁻¹ := by
  obtain ⟨C, hC, h⟩ := dirichlet_pole_potential_rapid L hA he hL hac hk hf x hx (N + 1)
  refine ⟨(2 * Real.pi) * C, by positivity, fun R j t ht => ?_⟩
  have hn := direction_norm hk
  have hα : ‖Complex.I * (phaseA (direction k) j : ℂ)‖ ≤
      (2 * Real.pi) * (1 + ‖lattice j‖) := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, phaseA, Real.norm_eq_abs]
    have hfreq := abs_real_inner_le_norm (direction k) (phaseFreq j)
    rw [hn, one_mul, Ball.phaseFreq_norm] at hfreq
    exact hfreq.trans (by gcongr; linarith)
  rw [finitePhasePart, norm_smul]
  refine (mul_le_mul hα (h R j t ht) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [pow_succ]
  have hp : 0 < 1 + ‖lattice j‖ := by positivity
  field_simp [hp.ne']

end BoundaryLayers.ConeGreen
