/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Bdry.Duality
public import BoundaryLayers.Proofs.Bdry.CoercivityMicroscopicH2AndGradientTrace.BdryExpansionTrace
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! Tangential contraction of the corrected gradient on the true boundary.
SZ16 L529–545, L556–557, L621–631 and L2335–2342. -/

open MeasureTheory Set Filter
open scoped ContDiff ENNReal

noncomputable section

namespace BoundaryLayers
namespace ExpansionTraceEstimate

open ExpansionEstimate

variable {d m : ℕ}

private def tangentialMap (n : Point d) :
    Vec (Fin d × Fin m) →ₗ[ℝ] Vec (NeumannIndex d m) where
  toFun v := vec fun (i, j, α) => n i * v (j, α) - n j * v (i, α)
  map_add' := by
    intro v w
    ext ⟨i, j, α⟩
    change n i * (v (j, α) + w (j, α)) - n j * (v (i, α) + w (i, α)) = _
    change _ = (n i * v (j, α) - n j * v (i, α)) + (n i * w (j, α) - n j * w (i, α))
    ring
  map_smul' := by
    intro c v
    ext ⟨i, j, α⟩
    change n i * (c * v (j, α)) - n j * (c * v (i, α)) =
      c * (n i * v (j, α) - n j * v (i, α))
    ring

private theorem tangent_array_eq (Ω : Domain d) (u : Field d m) (x : Point d) :
    bdryTangentialArray Ω u x = tangentialMap (m := m) (Ω.normal x) (gradVec u x) := by
  ext ⟨i, j, α⟩
  change (fderiv ℝ u x (_ • basis j - _ • basis i)) α =
    Ω.normal x i * (fderiv ℝ u x (basis j)) α -
      Ω.normal x j * (fderiv ℝ u x (basis i)) α
  rw [map_sub, map_smul, map_smul]
  rfl

private theorem tangential_norm (hd : 2 ≤ d) (n : Point d) (hn : ‖n‖ = 1) (v : Vec (Fin d × Fin m)) :
    ‖tangentialMap n v‖ ≤ (2 * (d : ℝ)) * ‖v‖ := by
  have hcoord (i : Fin d) : |n i| ≤ 1 := by
    simpa only [Real.norm_eq_abs, hn] using PiLp.norm_apply_le n i
  have hsq : ‖tangentialMap n v‖ ^ 2 ≤ ((2 * (d : ℝ)) * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq (tangentialMap n v), Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, ∑ α : Fin m,
          2 * (v (j, α) ^ 2 + v (i, α) ^ 2) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum fun α _ => ?_
        change (n i * v (j, α) - n j * v (i, α)) ^ 2 ≤ _
        have hc (k : Fin d) (a : ℝ) : (n k * a) ^ 2 ≤ a ^ 2 := by
          rw [mul_pow, ← sq_abs (n k)]
          apply mul_le_of_le_one_left (sq_nonneg _)
          simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg (n k)) (hcoord k) 2
        nlinarith [hc i (v (j, α)), hc j (v (i, α)),
          sq_nonneg (n i * v (j, α) + n j * v (i, α))]
      _ = 4 * (d : ℝ) * ‖v‖ ^ 2 := by
        have hv : (∑ i : Fin d, ∑ α : Fin m, v (i, α) ^ 2) = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [hv]
        ring
      _ ≤ _ := by
        have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
        have hd₀ : (0 : ℝ) ≤ d := by positivity
        have hp := mul_nonneg (mul_nonneg hd₀ (sub_nonneg.mpr hd₁)) (sq_nonneg ‖v‖)
        nlinarith only [hp]
  exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity) hsq

private theorem tangential_continuous {Ω : Domain d} {W : FluxField d m}
    (hW : ContinuousOn W (boundary Ω)) :
    ContinuousOn (fun x => tangentialMap (Ω.normal x) (W x)) (boundary Ω) := by
  have hn := smooth_continuous Ω.smoothNormal
  apply (PiLp.homeomorph 2 (fun _ : NeumannIndex d m => ℝ)).symm.continuous.comp_continuousOn
  apply continuousOn_pi.mpr
  rintro ⟨i, j, α⟩
  exact (((PiLp.proj (𝕜 := ℝ) 2 _ i).continuous.comp_continuousOn hn).mul
    ((PiLp.proj (𝕜 := ℝ) 2 _ (j, α)).continuous.comp_continuousOn hW)).sub
    (((PiLp.proj (𝕜 := ℝ) 2 _ j).continuous.comp_continuousOn hn).mul
      ((PiLp.proj (𝕜 := ℝ) 2 _ (i, α)).continuous.comp_continuousOn hW))

private theorem tangential_residual (Ω : Domain d) (U : Corrector d m) (u u₀ : Field d m)
    (x : Point d) :
    (bdryTangentialArray Ω u - bdryTangentialCorrected Ω U u₀) x =
      tangentialMap (Ω.normal x)
        ((gradVec u - bdryApply (fun k β => gradVec (U k β)) (gradVec u₀)) x) := by
  simp only [Pi.sub_apply, bdryTangentialCorrected, bdryApply, map_sub, map_sum,
    map_smul, tangent_array_eq]

private theorem tangential_bound (trace : BdryExpansionTrace.Stmt)
    (smoothing : BdrySmoothGradient.Stmt) : BdryTangentialTrace.Stmt := by
  intro d m Ω A ell ell₀ χ H Φ hd hA hH hAs hχ hΦ
  obtain ⟨CT, hCT, hT⟩ := trace Ω A ell ell₀ χ H Φ hd hA hH hAs hχ hΦ
  obtain ⟨CS, hCS, hS⟩ := smoothing Ω H ell₀ hd hH
  have hd₀ : 0 < d := by omega
  refine ⟨2 * (d : ℝ) * CT * (CS + 1), by positivity, ?_⟩
  intro ε U F u u₀ hp
  have ⟨hε, hε₁, hF, hu, hu₀, hU⟩ := hp
  obtain ⟨_, f, _, hf⟩ := hS ε .conormal F u₀ hε hε₁ hF hu₀
  have hfull := (hT ε (CS * normLp 2 (bulk Ω) F) .conormal U F u u₀ f hp hf).2
  let W := gradVec u - bdryApply (fun k β => gradVec (U k β)) (gradVec u₀)
  have hbc : boundary Ω ⊆ closure Ω.interior := frontier_subset_closure
  have hcont (u : Field d m) (hu : SmoothNear (closure Ω.interior) u) :
      ContinuousOn (gradVec u) (boundary Ω) := (smooth_continuous (grad_smooth hu)).mono hbc
  have hW : ContinuousOn W (boundary Ω) := by
    refine (hcont u hu.1).sub ?_
    apply continuousOn_finsetSum _ fun k _ => continuousOn_finsetSum _ fun β _ => ?_
    exact ((PiLp.proj (𝕜 := ℝ) 2 _ (k, β)).continuous.comp_continuousOn
      (hcont u₀ hu₀.1)).smul (hcont (U k β) (hU k β).1)
  have hmeas : AEStronglyMeasurable (fun x => tangentialMap (Ω.normal x) (W x)) (surface Ω) :=
    (tangential_continuous hW).aestronglyMeasurable
      (isClosed_frontier (s := Ω.interior)).measurableSet
  have hWlp : MemLp W 2 (surface Ω) := by
    simpa only [exponent, ENNReal.ofReal_ofNat] using hfull.1
  have hboundary : ∀ᵐ x ∂surface Ω, x ∈ boundary Ω :=
    ae_restrict_mem isClosed_frontier.measurableSet
  obtain ⟨_, _, _, hnormal⟩ := Ω.definingFunction
  have hbound := lp_dominated hmeas hWlp (show 0 ≤ 2 * (d : ℝ) by positivity) (by
    filter_upwards [hboundary] with x hx
    exact tangential_norm hd _ (hnormal x hx).2.1 (W x))
  have heq : (bdryTangentialArray Ω u - bdryTangentialCorrected Ω U u₀) =
      fun x => tangentialMap (Ω.normal x) (W x) := funext (tangential_residual Ω U u u₀)
  rw [heq]
  refine ⟨hbound.1, hbound.2.trans ?_⟩
  calc
    _ ≤ (2 * (d : ℝ)) * (Real.sqrt ε *
        (CT * bdryLog ε ^ 2 * (CS * normLp 2 (bulk Ω) F + normLp 2 (bulk Ω) F))) :=
      mul_le_mul_of_nonneg_left hfull.2 (by positivity)
    _ = _ := by ring

end ExpansionTraceEstimate

/-- Apply the full gradient trace with the smoothing constant proportional to the
source norm. The tangential derivative is the contraction in SZ16 L624–628. -/
public theorem BdryTangentialTrace.of_inputs (equation : BdryExpansionEquation.Stmt)
    (residual : BdryResidualBounds.Stmt) (dirichletFlux : BdryDirichletFluxTest.Stmt)
    (neumannFlux : BdryNeumannFluxTest.Stmt) (hH2 : GlobalSmoothH2.Stmt)
    (trace : DomainTrace.Stmt) (dirichletRem : BdryDirichletRemainder.Stmt)
    (neumannRem : BdryNeumannRemainder.Stmt) (smoothing : BdrySmoothGradient.Stmt) :
    BdryTangentialTrace.Stmt :=
  ExpansionTraceEstimate.tangential_bound
    (BdryExpansionTrace.of_inputs equation residual dirichletFlux neumannFlux hH2 trace
      dirichletRem neumannRem smoothing) smoothing

end BoundaryLayers
