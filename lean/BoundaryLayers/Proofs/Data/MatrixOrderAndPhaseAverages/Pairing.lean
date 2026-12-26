/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Data.Pairing
import Mathlib.MeasureTheory.Function.L2Space

/-! Matrix duality and phase averaging for the effective boundary data. -/

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace BoundaryLayers

private theorem normalBlock_adjoint {d m : ℕ} (A : Coeff d m) (n θ : Point d) :
    normalBlock (adjoint A θ) n = (normalBlock (A θ) n).transpose := by
  ext α β
  simp only [normalBlock, adjoint, Matrix.of_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem inner_matrix_transpose {m : ℕ} (B : Block m) (x y : Value m) :
    inner ℝ (B.transpose.toEuclideanLin x) y = inner ℝ x (B.toEuclideanLin y) := by
  rw [real_inner_comm y (B.transpose.toEuclideanLin x)]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  change dotProduct (B.transpose.mulVec (fun β => x β)) (fun β => y β) =
    dotProduct (B.mulVec (fun β => y β)) (fun β => x β)
  rw [dotProduct_comm (B.transpose.mulVec _), dotProduct_comm (B.mulVec _)]
  exact Matrix.dotProduct_transpose_mulVec B _ _

-- SZ16 L2353–2367: solve the zero-conormal identity on the adjoint side.
private theorem solve_adjoint_columns {d m : ℕ} (B : Block m) (C : Fin d → Block m)
    (n : Point d) (X : Fin d → Value m) (hB : IsUnit B.det)
    (hBlock : ∑ j, n j • C j = B) (hFlux : ∑ j, (C j).toEuclideanLin (X j) = 0)
    (k : Fin d) :
    X k = ∑ j, (B⁻¹ * C j).toEuclideanLin (n j • X k - n k • X j) := by
  have hTangent :
      ∑ j, (C j).toEuclideanLin (n j • X k - n k • X j) = B.toEuclideanLin (X k) := by
    simp only [map_sub, map_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hFlux,
      smul_zero, sub_zero]
    rw [← hBlock]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  have hSolved := congrArg (fun x => (B⁻¹).toEuclideanLin x) hTangent
  rw [map_sum] at hSolved
  simp only [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    Matrix.nonsing_inv_mul _ hB, Matrix.toLpLin_one, LinearMap.id_apply] at hSolved
  exact hSolved.symm

private theorem normalBlock_columns {d m : ℕ} (H : Tensor d m) (n : Point d) :
    (∑ j, n j • (∑ i, n i • H j i)) = normalBlock H n := by
  ext α β
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, normalBlock, Matrix.of_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- SZ16 L2351–2407, with the spatial indices interchanged in the primal factor
at L2383–2407. Transposition in the pairing reverses the adjoint product. -/
public theorem DataNeumannPairing.proof : DataNeumannPairing.Stmt := by
  intro d m H n X M _ hDet
  let B := normalBlock H n
  let C : Fin d → Block m := fun j => (∑ i, n i • H j i).transpose
  let R := neumannPrefactor H n
  have hPrimal : ∑ j, n j • R j = 1 := by
    simp only [R, neumannPrefactor, ← smul_mul_assoc, ← Matrix.sum_mul,
      normalBlock_columns, Matrix.mul_nonsing_inv _ hDet]
  constructor
  · intro k
    change ∑ j, n j • (R j).toEuclideanLin (M k) = M k
    calc
      _ = (∑ j, n j • R j).toEuclideanLin (M k) := by
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
      _ = _ := by rw [hPrimal, Matrix.toLpLin_one, LinearMap.id_apply]
  intro hConormal
  have hBlock : ∑ j, n j • C j = B.transpose := by
    change ∑ j, n j • C j = (normalBlock H n).transpose
    rw [← normalBlock_columns H n, Matrix.transpose_sum]
    simp only [C, Matrix.transpose_smul]
  have hFlux : ∑ j, (C j).toEuclideanLin (X j) = 0 := by
    simp only [C, Matrix.transpose_sum, Matrix.transpose_smul, map_sum, map_smul,
      LinearMap.sum_apply, LinearMap.smul_apply]
    rw [Finset.sum_comm]
    exact hConormal
  have hAdjDet : IsUnit B.transpose.det := by
    rwa [Matrix.det_transpose]
  have hTranspose (j : Fin d) : (B.transpose⁻¹ * C j).transpose = R j := by
    simp only [R, neumannPrefactor, Matrix.transpose_mul, C, Matrix.transpose_transpose,
      ← Matrix.transpose_nonsing_inv, B]
  change (∑ k, inner ℝ (M k) (X k)) =
    ∑ j, ∑ k, inner ℝ ((R j).toEuclideanLin (M k)) (n j • X k - n k • X j)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  calc
    inner ℝ (M k) (X k) =
        ∑ j, inner ℝ (M k) ((B.transpose⁻¹ * C j).toEuclideanLin
          (n j • X k - n k • X j)) := by
      rw [← inner_sum, ← solve_adjoint_columns B.transpose C n X hAdjDet hBlock hFlux k]
    _ = _ := by simp only [← inner_matrix_transpose, hTranspose]

/-- AKMP L1030–1043 and L1598–1605. First remove the normal-block
normalization as a vector identity, then pair with the adjoint test. -/
public theorem DataDirichletPairing.proof : DataDirichletPairing.Stmt := by
  intro d m A H χstar V n g b _ hDet hIntegrable Q K h
  let B := normalBlock H n
  let F := dirichletIntegrand A H χstar V n g
  let L : Value m →L[ℝ] Value m := B.toEuclideanLin.toContinuousLinearMap
  have hVector : (fun θ => L (F θ)) = K := by
    funext θ
    change vec (B.mulVec ((B⁻¹ * (normalSlope χstar V n θ).transpose *
      normalBlock (A θ) n).mulVec (fun β => g θ β))) =
      vec ((Q θ).transpose.mulVec (fun β => g θ β))
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (B⁻¹), ← Matrix.mul_assoc B,
      Matrix.mul_nonsing_inv B hDet, Matrix.one_mul]
    simp only [Q, Matrix.transpose_mul, normalBlock_adjoint, Matrix.transpose_transpose]
  have hK : Integrable K (torus d) := by
    rw [← hVector]
    exact L.integrable_comp hIntegrable
  have hMean : L (average F) = average K := by
    rw [← hVector, average, average, L.integral_comp_comm hIntegrable]
  have hPair : h = fun θ => inner ℝ (K θ) b := by
    funext θ
    exact (inner_matrix_transpose (Q θ) (g θ) b).symm
  refine ⟨hK, hMean, ?_, ?_⟩
  · rw [hPair]
    exact hK.inner_const b
  · rw [hPair, average]
    simp only [real_inner_comm b _]
    rw [integral_inner hK, ← average, ← hMean, real_inner_comm _ b, normalBlock_adjoint]
    exact inner_matrix_transpose B.transpose (average F) b

-- SZ16 L2313–2331: exchange the array indices with the adjoint column indices.
private theorem neumann_column_pairing {d m : ℕ} (g : Vec (NeumannIndex d m))
    (X : Fin d → Value m) (D : Fin d → Fin m → NeumannIndex d m → ℝ) :
    inner ℝ g (vec fun p => ∑ k, ∑ β, X k β * D k β p) =
      ∑ k, inner ℝ (vec fun β => ∑ p, g p * D k β p) (X k) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, vec,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun p _ => by ring

/-- SZ16 L2313–2331. Integrate the finite sum of Neumann column pairings. -/
public theorem DataNeumannAverage.proof : DataNeumannAverage.Stmt := by
  intro d m A H χstar V n g X _ _ hIntegrable h
  let F := neumannMeanIntegrand χstar V n g
  have hPair : h = fun θ => ∑ k, inner ℝ (F k θ) (X k) := by
    funext θ
    let D : Fin d → Fin m → NeumannIndex d m → ℝ := fun k β p =>
      (fderiv ℝ (fun y => affine k β y + χstar k β y + V k β (y, 0))
        θ (tangent n p.1 p.2.1)) p.2.2
    simpa only [Fintype.sum_prod_type, F, neumannMeanIntegrand, D] using
      neumann_column_pairing (g θ) X D
  have hColumns (k : Fin d) : Integrable (fun θ => inner ℝ (F k θ) (X k)) (torus d) :=
    (hIntegrable k).inner_const (X k)
  rw [hPair]
  refine ⟨integrable_finsetSum Finset.univ (fun k _ => hColumns k), ?_⟩
  rw [average, integral_finsetSum Finset.univ (fun k _ => hColumns k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [real_inner_comm (X k) _]
  rw [integral_inner (hIntegrable k), ← average]
