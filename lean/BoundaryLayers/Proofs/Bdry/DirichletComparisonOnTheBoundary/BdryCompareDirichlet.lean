/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module
public import BoundaryLayers.Statements.Bdry.Comparison
public import BoundaryLayers.Statements.Bdry.Correctors
public import BoundaryLayers.Statements.Found.Estimates
public import BoundaryLayers.Statements.Lip.Boundary
import BoundaryLayers.Proofs.Bdry.DirichletComparisonOnTheBoundary.GraphTrace
import BoundaryLayers.Proofs.Bdry.DirichletComparisonOnTheBoundary.TraceJets
import BoundaryLayers.Proofs.Dio.TangentGraphQuadrature.GraphReplacement
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import BoundaryLayers.Proofs.Found.SurfaceGraphArea.Main
import BoundaryLayers.Proofs.Found.UnitBallWitnessAndSupportingCaps.Main
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.Rescaling.Rescaling
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Basic
public import BoundaryLayers.Defs.Bdry.Comparison
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import BoundaryLayers.Proofs.Bdry.DirichletComparisonOnTheBoundary.Analysis

import BoundaryLayers.Proofs.Bdry.DirichletComparisonOnTheBoundary.PointEstimate

open MeasureTheory Set Metric
open scoped ContDiff ENNReal Topology
noncomputable section
namespace BoundaryLayers
open DirichletComparison

/-- Boundary comparison with the physical Dirichlet layer on the supporting plane. -/
public theorem BdryCompareDirichlet.of_inputs (hrem : BdryDirichletRemainder.Stmt)
    (hlip : LipDirichletBoundary.Stmt) (hlocal : LocalSmoothEstimate.Stmt) :
    BdryCompareDirichlet.Stmt := by
  intro d m Ω A ell M χ H hd hE hA hχ hM
  let N := 1 + d + 5
  obtain ⟨P, hP, hPA⟩ := periodicJets
    (fun i : Fin d × Fin d × Fin m × Fin m => fun x => A x i.1 i.2.1 i.2.2.1 i.2.2.2)
    (fun i => hA.2 i.1 i.2.1 i.2.2.1 i.2.2.2)
    (fun i x z => congrArg (fun T : Tensor d m => T i.1 i.2.1 i.2.2.1 i.2.2.2) (hA.1 x z)) N
  obtain ⟨Q, hQ, hQχ⟩ := periodicJets (fun i : Fin d × Fin m => χ i.1 i.2)
    (fun i => (hχ i.1 i.2).1) (fun i => (hχ i.1 i.2).2.1) (N + 1)
  obtain ⟨J, hJ, hJr⟩ := hrem Ω A ell χ H hd hE hA hχ
  obtain ⟨ρ, Achart, hρ, _, hAo, hchart⟩ := DomainClassCharts.proof Ω hd
  obtain ⟨Ln, hLn, hNlip⟩ := normalLipschitz Ω
  let K := ∑ j ∈ Finset.range (N + 3), Achart j
  have hK : 0 ≤ K := Finset.sum_nonneg fun j _ => hAo j
  let B := Q + M
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨Bgrad, hBgrad', hsmallGrad⟩ :=
    smallMismatchGradient hlip hlocal Ω A hd hE hA hP hK hρ hB
  have hBgrad := hBgrad'.le
  let Bbase := 1 + P + B + J
  have hBbase : 0 ≤ Bbase := by dsimp [Bbase]; positivity
  let Dsmall := Bgrad + K * (P + B) + Ln
  let Dall := 1 + Dsmall + 2 * Bbase * (1 + 2 / ρ)
  have hDall : 0 ≤ Dall := by dsimp [Dall]; positivity
  let F := Real.sqrt (m : ℝ) * ((d : ℝ) ^ 3 * m * (4 * Bbase ^ 3 * Dall))
  refine ⟨1 + F, by positivity, ?_⟩
  intro ε U V p r hε hε₁ her hp hU
  let n := Ω.normal p
  let a := inner ℝ p n
  let D := halfSpace n a
  change (∀ k β, SmoothNear (closure D) (V k β) ∧
    EqOn (ellipticOp (oscillating A ε) (V k β)) 0 D ∧
    EqOn (V k β) (fun x => -ε • χ k β (ε⁻¹ • x)) (frontier D) ∧
    ScaledDerivBound (d + 8) ε (closure D) (M * ε) (V k β)) → _
  intro hV W y hy β
  let yp := p + project n (y - p)
  let w := Real.sqrt ε + min 1 (r ^ 2 / ε)
  change ‖bdryNormalFactor (oscillating A ε) U (Ω.normal y) β y -
    bdryNormalFactor (oscillating A ε) W n β yp‖ ≤ (1 + F) * w
  obtain ⟨hn, hsub, _⟩ := InwardHalfSpace.proof Ω hd p hp
  have hyn : ‖Ω.normal y‖ = 1 := (InwardHalfSpace.proof Ω hd y hy.1).1
  have hyD := closure_mono hsub (frontier_subset_closure hy.1)
  have hyp := affineProjection (p := p) hn y
  have hypD := frontier_subset_closure hyp
  let Aε := oscillating A ε
  have hAs (i j : Fin d) (α γ : Fin m) : ContDiff ℝ ∞ (fun x => Aε x i j α γ) :=
    fastSmooth (hA.2 i j α γ) ε
  have hAb : ScaledCoeffBound N ε univ P Aε := by
    intro i j α γ k hk x _
    have he := scaledPeriodic (hA.2 i j α γ) hε 1 k x
    simp only [one_smul, abs_one, one_mul] at he
    change ε ^ k * ‖iteratedFDeriv ℝ k (fun y => A (ε⁻¹ • y) i j α γ) x‖ ≤ P
    exact he.le.trans (hPA (i,j,α,γ) k hk (ε⁻¹ • x))
  let χε (k : Fin d) (β : Fin m) : Field d m := fun x => ε • χ k β (ε⁻¹ • x)
  have hχs k β : ContDiff ℝ ∞ (χε k β) := (fastSmooth (hχ k β).1 ε).const_smul ε
  have hχb k β : ScaledDerivBound (N + 1) ε univ (Q * ε) (χε k β) := by
    intro j hj x _
    change ε ^ j * ‖iteratedFDeriv ℝ j (fun x => ε • χ k β (ε⁻¹ • x)) x‖ ≤ Q * ε
    rw [scaledPeriodic (hχ k β).1 hε ε, abs_of_pos hε]
    exact (mul_le_mul_of_nonneg_left (hQχ (k, β) j hj _) hε.le).trans_eq (mul_comm _ _)
  let f (k : Fin d) : Field d m := fun x => χε k β x + V k β x
  have hfs k : SmoothNear (closure D) (f k) := by
    obtain ⟨T, hT, hs, hv⟩ := (hV k β).1
    exact ⟨T, hT, hs, (hχs k β).contDiffOn.add hv⟩
  have hfz k : EqOn (f k) 0 (frontier D) := by
    intro x hx
    change χε k β x + V k β x = 0
    rw [(hV k β).2.2.1 hx]
    simp [χε, neg_smul]
  have hfb k : ScaledDerivBound (N + 1) ε (closure D) (B * ε) (f k) := by
    intro j hj x hx
    have hs := (nearAt (hV k β).1 hx).of_le (show (j : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
    change ε ^ j * ‖iteratedFDeriv ℝ j (χε k β + V k β) x‖ ≤ _
    rw [iteratedFDeriv_add_apply ((hχs k β).contDiffAt.of_le (by simp)) hs]
    calc
      _ ≤ ε ^ j * (‖iteratedFDeriv ℝ j (χε k β) x‖ + ‖iteratedFDeriv ℝ j (V k β) x‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ ≤ Q * ε + M * ε := by
        rw [mul_add]
        exact add_le_add (hχb k β j hj x trivial) ((hV k β).2.2.2 j (by dsimp [N] at hj; omega) x hx)
      _ = _ := by dsimp [B]; ring
  clear hPA hQχ
  have hAnorm (x) i j α γ : |Aε x i j α γ| ≤ P :=
    by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hAb i j α γ 0 (by omega) x trivial
  have hnormal (i) : |Ω.normal y i| ≤ Bbase :=
    (PiLp.norm_apply_le (p := 2) (Ω.normal y) i).trans (by rw [hyn]; dsimp [Bbase]; linarith only [hP, hB, hJ])
  have hnormal' (i) : |n i| ≤ Bbase :=
    (PiLp.norm_apply_le (p := 2) n i).trans (by rw [hn]; dsimp [Bbase]; linarith only [hP, hB, hJ])
  have hPbase : P ≤ Bbase := by dsimp [Bbase]; linarith only [hP, hB, hJ]
  have hWb (x) (hx : x ∈ closure D) k j γ : |derivCoord j (W k β) x γ| ≤ Bbase := by
    have hf := (nearAt (hfs k) hx).differentiableAt (by simp)
    have hform : W k β = fun t => affine k β t + f k t := by funext t; simp [W, f, affineCell, χε, add_assoc]
    rw [hform, derivSumAt ((affineSmooth k β).differentiable (by simp) x) hf]
    have hf' := fderivOfScaled hε (fun j hj x hx => hfb k j (by omega) x hx) hx
    exact (abs_add_le _ _).trans ((add_le_add (affineCoord k j β γ x)
      ((fderivCoordBound _ _ _ _).trans hf')).trans (by dsimp [Bbase]; linarith only [hP, hB, hJ]))
  have hUb k j γ : |derivCoord j (U k β) y γ| ≤ Bbase := by
    let R := bdryRemainder χ U ε k β
    have hform : U k β = fun t => affine k β t + χε k β t + R t := by
      funext t
      simp [R, bdryRemainder, affineCell, χε]
    have hRy : DifferentiableAt ℝ R y :=
      (nearAt (nearSub (hU k β).1 (nearGlobal (affineCellSmooth hχ ε k β) _))
        (frontier_subset_closure hy.1)).differentiableAt (by simp)
    have hDaff := (affineSmooth k β).differentiable (by simp) y
    have hDχ := (hχs k β).differentiable (by simp) y
    have hgrad : |derivCoord j R y γ| ≤ J :=
      (PiLp.norm_apply_le (p := 2) (gradVec R y) (j, γ)).trans
        (hJr ε U hε hε₁ hU k β y (frontier_subset_closure hy.1)).2.1
    have hgradχ := (fderivCoordBound (χε k β) y j γ).trans
      (fderivOfScaled hε (fun j hj => hχb k β j (by omega)) (Set.mem_univ y))
    rw [hform]
    change |derivCoord j (fun t => (affine k β + χε k β) t + R t) y γ| ≤ _
    rw [derivSumAt (hDaff.add hDχ) hRy]
    change |derivCoord j (fun t => affine k β t + χε k β t) y γ + derivCoord j R y γ| ≤ _
    rw [derivSumAt hDaff hDχ]
    exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add (affineCoord k j β γ y) hgradχ)) hgrad).trans (by dsimp [Bbase, B]; linarith only [hP, hM]))
  clear hJr
  obtain ⟨E, h, hG, hchart⟩ := hchart Ω.interior Ω.normal (referenceClass Ω) p hp
  have hhh j (hj : j ≤ N + 2) z (hz : z ∈ ball (0 : Point (d - 1)) ρ) :
      ‖iteratedFDeriv ℝ j h z‖ ≤ K :=
    (hchart j z hz).trans (Finset.single_le_sum (fun k _ => hAo k)
      (Finset.mem_range.mpr (by omega)))
  have h₂ := hhh 2 (by omega)
  have hgradsmall (hr : r ^ 2 ≤ ε) (hrad : 2 * r ≤ ρ) (k j : Fin d) (γ : Fin m) :
      |derivCoord j (U k β) y γ - derivCoord j (W k β) yp γ| ≤
        Bgrad * (Real.sqrt ε + r ^ 2 / ε) + (B / ε) * ‖y - yp‖ := by
    let u := bdryRemainder χ U ε k β - V k β
    let g₀ : Field d m := fun x => (-ε) • χ k β (ε⁻¹ • x) - V k β x
    have hg₀ : g₀ = -f k := by funext t; simp [g₀, f, χε, neg_smul, neg_add_rev]; abel
    have hcol := columnDifference hε hA hχ hU k β
      (nearMono (hV k β).1 (closure_mono hsub)) ((hV k β).2.1.mono hsub)
    have hcol' : ClassicalDirichlet Ω Aε (-f k) u := by
      rw [← hg₀]; exact hcol
    have hgradEst := hsmallGrad ε r p y (f k) u hε hε₁ her hr hrad hp hy E h hG hhh
      (hfs k) (hfz k) (hfb k) hcol' (fun i j α γ => nearGlobal (hAs i j α γ) _) hAb
    have hdu : ‖fderiv ℝ u y‖ ≤ Bgrad * (Real.sqrt ε + r ^ 2 / ε) := by
      apply le_of_mul_le_mul_left _ hε
      refine hgradEst.trans_eq ?_
      have hw' : ε * (Real.sqrt ε + r ^ 2 / ε) = r ^ 2 + ε * Real.sqrt ε := by
        field_simp; ring
      rw [mul_left_comm ε, hw']
    have hUY : U k β = fun t => W k β t + u t := by
      funext t
      simp [W, u, bdryRemainder]
    have hWform : W k β = fun t => affine k β t + f k t := by
      funext t
      simp [W, f, affineCell, χε, add_assoc]
    have hdiffu := (nearAt hcol.1 (frontier_subset_closure hy.1)).differentiableAt (by simp)
    have hdiff := gradientDifference hn hε k j β γ hyD hypD (hfs k)
      (fun i hi => hfb k i (by dsimp [N]; omega)) hdiffu hdu
    rw [hUY, hWform]
    exact hdiff
  exact pointFactorBound hε her hρ hP hB hK hLn hBgrad hBbase hPbase hp hy hn E h hG h₂
    hAs (fun i j α γ l hl x hx => hAb i j α γ l (by dsimp [N]; omega) x hx)
    hAnorm hNlip hnormal hnormal' hUb (hWb yp hypD) hgradsmall

end BoundaryLayers
