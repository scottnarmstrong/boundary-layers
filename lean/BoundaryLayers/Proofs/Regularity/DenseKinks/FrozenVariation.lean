/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Points
import BoundaryLayers.Proofs.Regularity.DenseKinks.SphereFlow

/-! The first variation of the frozen Neumann cone in ambient coordinates. -/

open scoped BigOperators

noncomputable section

namespace BoundaryLayers.DenseKinks

variable {D : ℕ}

private theorem inner_sum_left' {ι : Type} (s : Finset ι) (f : ι → Point (D + 1))
    (x : Point (D + 1)) :
    inner ℝ (∑ i ∈ s, f i) x = ∑ i ∈ s, inner ℝ (f i) x :=
  sum_inner _ _ _

private theorem sum_coordinates (z : Point (D + 1)) :
    (∑ i, z i • basis i) = z := by
  classical
  apply PiLp.ext
  intro j
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, basis, PiLp.single_apply]
  simp

/-- The frozen sum of directional derivatives in the first variation is the
radial divergence from the paper, evaluated in ambient coordinates. -/
public theorem frozen_variation_formula (n z u : Point (D + 1)) (S : ℝ)
    (hn : ‖n‖ = 1) (hz : ‖z‖ = 1) (ho : inner ℝ n z = 0) :
    (∑ i, ∑ j, -n i * S *
      (tangent n i j j * inner ℝ z u + z j * inner ℝ (tangent n i j) u -
        z j * inner ℝ z u * inner ℝ z (tangent n i j))) =
      -(D : ℝ) * S * inner ℝ z u := by
  classical
  have hn₂ : ∑ i, n i ^ 2 = 1 := by rw [← EuclideanSpace.real_norm_sq_eq, hn, one_pow]
  have horth : ∑ i, n i * z i = 0 := by
    simpa [PiLp.inner_apply, RCLike.inner_apply, mul_comm] using ho
  have hsum (j : Fin (D + 1)) : (∑ i, n i • tangent n i j) = basis j - n j • n := by
    simp only [tangent, smul_sub, Finset.sum_sub_distrib, smul_smul]
    rw [← Finset.sum_smul, show (∑ i, n i * n i) = (∑ i, n i ^ 2) by simp only [pow_two],
      hn₂, one_smul]
    simp_rw [mul_comm (n _) (n j), ← smul_smul]
    rw [← Finset.smul_sum, sum_coordinates]
  have hsum' (j : Fin (D + 1)) :
      ∑ i, n i * tangent n i j j = 1 - n j ^ 2 := by
    have h := congrArg (fun x : Point (D + 1) => x j) (hsum j)
    simpa only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply,
      basis, PiLp.single_apply, ite_true, pow_two] using h
  have hcontract (x : Point (D + 1)) (j : Fin (D + 1)) :
      ∑ i, n i * inner ℝ (tangent n i j) x = inner ℝ (basis j - n j • n) x := by
    rw [← hsum, inner_sum_left']
    simp only [real_inner_smul_left]
  have h1 (j : Fin (D + 1)) :
      ∑ i, n i * (tangent n i j j * inner ℝ z u + z j * inner ℝ (tangent n i j) u -
        z j * inner ℝ z u * inner ℝ z (tangent n i j)) =
      (1 - n j ^ 2) * inner ℝ z u +
        z j * inner ℝ (basis j - n j • n) u -
        z j * inner ℝ z u * inner ℝ (basis j - n j • n) z := by
    simp_rw [← real_inner_comm z (tangent n _ j)]
    have hpt (i : Fin (D + 1)) :
        n i * (tangent n i j j * inner ℝ z u + z j * inner ℝ (tangent n i j) u -
          z j * inner ℝ z u * inner ℝ (tangent n i j) z) =
        (n i * tangent n i j j) * inner ℝ z u +
          z j * (n i * inner ℝ (tangent n i j) u) -
          (z j * inner ℝ z u) * (n i * inner ℝ (tangent n i j) z) := by ring
    simp only [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hsum', hcontract, hcontract]
  have h2 : (∑ j, z j • (basis j - n j • n)) = z := by
    simp only [smul_sub, Finset.sum_sub_distrib, smul_smul]
    rw [sum_coordinates, ← Finset.sum_smul]
    simp_rw [mul_comm (z _) (n _)]
    rw [horth, zero_smul, sub_zero]
  have h3 (x : Point (D + 1)) :
      (∑ j, z j * inner ℝ (basis j - n j • n) x) = inner ℝ z x := by
    conv_rhs => rw [← h2]
    simp only [inner_sum_left', real_inner_smul_left]
  have h4 : (∑ j : Fin (D + 1), (1 - n j ^ 2)) = (D : ℝ) := by
    rw [Finset.sum_sub_distrib, hn₂]
    simp
  calc
    _ = -S * ∑ j, ∑ i, n i *
          (tangent n i j j * inner ℝ z u + z j * inner ℝ (tangent n i j) u -
            z j * inner ℝ z u * inner ℝ z (tangent n i j)) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
      have h5 : (∑ j : Fin (D + 1), z j * inner ℝ z u * inner ℝ (basis j - n j • n) z) =
          inner ℝ z u * inner ℝ z z := by
        rw [← h3 z, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h4, h3, h5, real_inner_self_eq_norm_sq, hz, one_pow]
      ring

end BoundaryLayers.DenseKinks
