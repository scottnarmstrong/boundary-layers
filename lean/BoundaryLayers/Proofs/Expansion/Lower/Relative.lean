/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Main.Expansion
public import BoundaryLayers.Defs.Main.BoundaryNorms
import BoundaryLayers.Proofs.Expansion.Main.Data
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! The relative error of the gradient. Expansion paper, Proposition 1.3. -/

open MeasureTheory Set Filter Metric
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.ExpLower

variable {d m : ℕ}

/-- Smooth periodic coefficients have bounds for finitely many derivatives. -/
public theorem exists_coefficientBound {A : Coeff d m} (hA : SmoothCoefficients A) (k : ℕ) :
    ∃ M : ℝ, CoefficientBound k M A := by
  have hcell : cell d ⊆ closedBall (0 : Point d) d := by
    intro y hy
    rw [mem_closedBall_zero_iff]
    have h : ‖y‖ ≤ ∑ i, ‖y i‖ := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr y]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, (EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one, mul_one]
      simp
    refine h.trans ((Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun i _ => ?_).trans_eq (by simp))
    rw [Real.norm_of_nonneg (hy i).1]
    exact (hy i).2.le
  have hbound : ∀ t : Fin (k + 1) × Fin d × Fin d × Fin m × Fin m, ∃ C : ℝ,
      ∀ y ∈ closedBall (0 : Point d) d,
        ‖iteratedFDeriv ℝ (t.1 : ℕ)
          (fun z => A z t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) y‖ ≤ C := fun t =>
    (isCompact_closedBall _ _).exists_bound_of_continuousOn
      ((hA.2 _ _ _ _).continuous_iteratedFDeriv (mod_cast le_top)).continuousOn
  choose C hC using hbound
  refine ⟨∑ t, |C t|, fun r hr y hy i j α β => ?_⟩
  refine (hC (⟨r, by omega⟩, i, j, α, β) y (hcell hy)).trans ((le_abs_self _).trans ?_)
  exact Finset.single_le_sum (f := fun t => |C t|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)

end BoundaryLayers.ExpLower

namespace BoundaryLayers

open ExpLower

/-- **The relative error of the gradient**, from the bounds in `L^r`. Expansion paper, Proposition 1.3. -/
public theorem Expansion.RelativeError.of_inputs (hLr : Expansion.LrBounds.Stmt) :
    Expansion.RelativeError.Stmt := by
  intro d m Ω col ell hd J σ
  obtain ⟨k, hk⟩ := hLr (m := m) Ω col ell hd J 1 σ
  refine ⟨k, fun M H Hs => ?_⟩
  obtain ⟨C, ε₁, hC, hε₁, hb⟩ := hk M H Hs
  refine ⟨C, ε₁, hC, hε₁, ?_⟩
  intro A χ hA hAs hM hχ f g N hf hg hNf hNg ε hε P hP E hE u hu r hr c₀ hc₀ hlo
  have hε0 := hε.1
  have hgrad := (hb A χ hA hAs hM hχ f g N hf hg hNf hNg ε hε P hP E hE u hu r hr).2 1 le_rfl le_rfl
  set e : Field d m := fun x => u x - approximation col ε J P E x with he
  have hnorm : eLpNorm (fderiv ℝ e) r (volume.restrict Ω.interior) =
      eLpNorm (iteratedFDeriv ℝ 1 e) r (volume.restrict Ω.interior) := by
    refine eLpNorm_congr_norm_ae (measurable_fderiv ℝ e).aestronglyMeasurable ?_
      (Eventually.of_forall fun x => (norm_iteratedFDeriv_one (𝕜 := ℝ) (f := e) (x := x)).symm)
    have : iteratedFDeriv ℝ 1 e =
        fun x => (continuousMultilinearCurryFin1 ℝ (Point d) (Value m)).symm (fderiv ℝ e x) := by
      funext x
      ext v
      simp
    rw [this]
    exact ((continuousMultilinearCurryFin1 ℝ (Point d) (Value m)).symm.continuous.comp_stronglyMeasurable
      (measurable_fderiv ℝ e).stronglyMeasurable).aestronglyMeasurable
  rw [hnorm]
  refine hgrad.trans ?_
  have hsplit : C * N * loss ε r * ε ^ ((J + 1) / 4 : ℝ) * ε ^ (r.toReal⁻¹ - (1 : ℕ) : ℝ) =
      (C * N / c₀ * loss ε r * ε ^ ((J + 1) / 4 : ℝ)) * (c₀ * ε ^ (r.toReal⁻¹ - 1 : ℝ)) := by
    rw [Nat.cast_one]
    field_simp
  rw [hsplit, ENNReal.ofReal_mul' (mul_nonneg hc₀.le (Real.rpow_nonneg hε0.le _))]
  exact mul_le_mul_right hlo _

end BoundaryLayers
