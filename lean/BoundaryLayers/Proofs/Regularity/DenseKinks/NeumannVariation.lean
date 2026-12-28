/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.DenseKinks.DirichletVariation
import BoundaryLayers.Proofs.Regularity.DenseKinks.DirichletInput
public import BoundaryLayers.Statements.Regularity.Limit
import BoundaryLayers.Proofs.Regularity.BallSlope.Geometry
import BoundaryLayers.Proofs.Regularity.RationalLimit.Geometry
import all BoundaryLayers.Proofs.Regularity.CellAnalytic.Main

/-! Neumann inputs and the quadratic first variation. -/

open scoped BigOperators

noncomputable section

namespace BoundaryLayers.DenseKinks

variable {d : ℕ}

/-- The Neumann input with its constant slow argument suppressed. -/
@[expose] public def neumannProfile (a : Point d → ℝ) (u : Point d)
    (i l : Fin d) : Field d 1 :=
  fun y => vec fun _ => denseNeumann a u (0, y) (i, l, 0)

private theorem neumannProfile_eq (a : Point d → ℝ) (u : Point d) (i l : Fin d) :
    neumannProfile a u i l = fun y => u l • dirichletProfile a (basis i) y := by
  funext y
  apply PiLp.ext
  intro α
  change -(u l * fderiv ℝ a y (basis i)) = u l * -(fderiv ℝ a y (basis i))
  ring

public theorem neumannProfile_smooth {a : Point d → ℝ} (ha : TorusSmooth a) (u : Point d)
    (i l : Fin d) : TorusSmooth (neumannProfile a u i l) := by
  rw [neumannProfile_eq]
  exact ⟨(dirichletProfile_smooth ha (basis i)).1.const_smul _,
    fun y z => congrArg (u l • ·) ((dirichletProfile_smooth ha (basis i)).2 y z)⟩

private theorem neumannProfile_slice {a : Point d → ℝ} (ha : TorusSmooth a) (u : Point d)
    (i l : Fin d) (j : PhaseMode d) :
    phaseSlice (neumannProfile a u i l) j 0 = -Complex.I * (phaseFreq j i : ℂ) * (u l : ℂ) *
      cellCoeff (fun y => (a y : ℂ)) j := by
  rw [neumannProfile_eq, CellAnalytic.slice_smul, PiLp.smul_apply, smul_eq_mul,
    dirichletProfile_slice ha, basis, EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul]
  ring

private theorem tangent_eval (ν ω : Point d) (i l : Fin d) :
    inner ℝ ω (tangent ν i l) = ν i * ω l - ν l * ω i := by
  simp [tangent, basis, inner_sub_right, real_inner_smul_right, EuclideanSpace.inner_single_right]

/-- The input current at a parallel mode of the identity coefficient, before
multiplication by the slow derivative's sign and imaginary unit. -/
public theorem neumann_input_parallel {a : Point d → ℝ} (ha : TorusSmooth a) (u : Point d)
    {k : PhaseMode d} (hk : k ≠ 0) (c : ℤ)
    {ω : Point d} (ho : inner ℝ (direction k) ω = 0) :
    let r := (c : ℝ) * (2 * Real.pi * ‖lattice k‖)
    phaseContract ω (tangentArray (direction k) (neumannProfile a u) (c • k)) 0 =
      -Complex.I * (r : ℂ) * (inner ℝ ω u : ℂ) * cellCoeff (fun y => (a y : ℂ)) (c • k) := by
  intro r
  let n := direction k
  have hn := RationalLimit.direction_norm hk
  have hf : phaseFreq (c • k) = r • n := by
    rw [BallSlope.slow_frequency c hk, smul_smul]
  unfold tangentArray
  simp only [← phaseContractCLM_apply]
  simp only [map_sum, phaseContractCLM_apply, BallExact.contract_normal, WithLp.ofLp_sum,
    Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, tangent_eval, neumannProfile_slice ha, hf,
    Complex.ofReal_sub, Complex.ofReal_mul]
  have hnn : ∑ i : Fin d, (n i : ℂ) ^ 2 = 1 := by
    have h : ∑ i : Fin d, n i ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, hn]
      norm_num
    exact_mod_cast h
  have hno : ∑ i : Fin d, (n i : ℂ) * (ω i : ℂ) = 0 := by
    have h : ∑ i : Fin d, n i * ω i = 0 := by
      simpa [n, PiLp.inner_apply, RCLike.inner_apply, mul_comm] using ho
    exact_mod_cast h
  have hwu : (inner ℝ ω u : ℂ) = ∑ l : Fin d, (ω l : ℂ) * (u l : ℂ) := by
    simp [PiLp.inner_apply, RCLike.inner_apply, Complex.ofReal_sum, mul_comm]
  rw [hwu]
  let A := cellCoeff (fun y => (a y : ℂ)) (c • k)
  have hsum (i : Fin d) :
      (∑ l : Fin d, ((n i : ℂ) * (ω l : ℂ) - (n l : ℂ) * (ω i : ℂ)) *
        (-Complex.I * ((r : ℂ) * (n i : ℂ)) * (u l : ℂ) * A)) =
      (-Complex.I * (r : ℂ) * (n i : ℂ) ^ 2 * A) *
        (∑ l : Fin d, (ω l : ℂ) * (u l : ℂ)) -
      (-Complex.I * (r : ℂ) * ((n i : ℂ) * (ω i : ℂ)) * A) *
        (∑ l : Fin d, (n l : ℂ) * (u l : ℂ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  change (∑ i : Fin d, ∑ l : Fin d, ((n i : ℂ) * (ω l : ℂ) - (n l : ℂ) * (ω i : ℂ)) *
      (-Complex.I * ((r : ℂ) * (n i : ℂ)) * (u l : ℂ) * A)) =
    -Complex.I * (r : ℂ) * (∑ l : Fin d, (ω l : ℂ) * (u l : ℂ)) * A
  simp_rw [hsum]
  rw [Finset.sum_sub_distrib]
  have hfirst :
      (∑ i : Fin d, (-Complex.I * (r : ℂ) * (n i : ℂ) ^ 2 * A) *
        ∑ l : Fin d, (ω l : ℂ) * (u l : ℂ)) =
      (-Complex.I * (r : ℂ) * A * ∑ l : Fin d, (ω l : ℂ) * (u l : ℂ)) *
        ∑ i : Fin d, (n i : ℂ) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsecond :
      (∑ i : Fin d, (-Complex.I * (r : ℂ) * ((n i : ℂ) * (ω i : ℂ)) * A) *
        ∑ l : Fin d, (n l : ℂ) * (u l : ℂ)) =
      (-Complex.I * (r : ℂ) * A * ∑ l : Fin d, (n l : ℂ) * (u l : ℂ)) *
        ∑ i : Fin d, (n i : ℂ) * (ω i : ℂ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hfirst, hsecond, hnn, hno]
  ring

/-- The Neumann Fourier product before insertion of the spatial prefactor. -/
public theorem neumann_variation_formula (a : Point d → ℝ) (b s : ℝ)
    {k : PhaseMode d} (hk : k ≠ 0) {X Y : PhaseMode d → PhaseVec (Fin 1)}
    (hX : ∀ c : ℤ, c ≠ 0 →
      let r := (c : ℝ) * (2 * Real.pi * ‖lattice k‖)
      X (c • k) 0 = -Complex.I * ((b / r : ℝ) : ℂ) * cellCoeff (fun y => (a y : ℂ)) (c • k))
    (hY : ∀ c : ℤ, c ≠ 0 →
      let r := (c : ℝ) * (2 * Real.pi * ‖lattice k‖)
      Y (c • k) 0 = -Complex.I * ((r * s : ℝ) : ℂ) * cellCoeff (fun y => (a y : ℂ)) (c • k)) :
    weightedPair k X Y = b * s * variationSum a k := by
  unfold weightedPair variationSum
  rw [← tsum_mul_left]
  apply tsum_congr
  intro c
  by_cases hc : c = 0
  · subst c
    simp only [zero_smul, Ball.phaseFreq_zero, norm_zero, zero_mul, mul_zero]
  · let r := (c : ℝ) * (2 * Real.pi * ‖lattice k‖)
    have hrc : r ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hc)
      (mul_ne_zero (by positivity) (by have := Ball.lattice_norm_ge hk; positivity))
    rw [PiLp.inner_apply, Fin.sum_univ_one, hX c hc, hY c hc, RCLike.inner_apply, Complex.sq_norm,
      Complex.normSq_apply]
    change _ = _
    simp only [map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]
    dsimp only [r] at hrc
    have hk' : ‖lattice k‖ ≠ 0 := by have := Ball.lattice_norm_ge hk; linarith
    have hc' : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
    field_simp [hrc, hk', hc', Real.pi_ne_zero]
    ring

end BoundaryLayers.DenseKinks
