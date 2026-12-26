/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Bdry.DirichletAndNeumannReductionsBeforeAveraging.Pairing
public import BoundaryLayers.Statements.Bdry.Expansion
import BoundaryLayers.Proofs.Cell.CellColumns.CellColumns
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.LagrangeMultipliers

/-! Dirichlet reduction by the adjoint gradient trace. AKMP L1018–1043,
KLS L1497–1536 and SZ17 L661–672. -/

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers

open BdryError

/-- The derivative of a zero trace is purely normal. The argument is that of
`BoundaryLayers/Proofs/Rate/PatchAveraging/RateMeanIdentification.lean`. -/
private theorem trace_deriv_normal {d m : ℕ} {Ω : Domain d} {φ : Field d m}
    {p : Point d} (hp : p ∈ boundary Ω) (hφ : ContDiffAt ℝ ∞ φ p)
    (hzero : EqOn φ 0 (boundary Ω)) (v : Point d) :
    fderiv ℝ φ p v = inner ℝ (Ω.normal p) v • fderiv ℝ φ p (Ω.normal p) := by
  obtain ⟨ρ, hρ, hinterior, hregular⟩ := Ω.definingFunction
  obtain ⟨hρp, hn, c, hc, hdρ⟩ := hregular p hp
  let n := Ω.normal p
  have hnn : inner ℝ n n = 1 := by rw [real_inner_self_eq_norm_sq, show ‖n‖ = 1 from hn]; norm_num
  have hslope : fderiv ℝ ρ p n = c := by rw [hdρ n, show inner ℝ (Ω.normal p) n = 1 from hnn, mul_one]
  have hnear : ∀ᶠ x in 𝓝 p, fderiv ℝ ρ x n ≠ 0 :=
    ((hρ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousAt.eventually_ne
      (hslope ▸ hc.ne')
  have hlevel : ∀ᶠ x in 𝓝 p, ρ x = ρ p → x ∈ boundary Ω := by
    filter_upwards [hnear] with x hx hxp
    have hxzero := hxp.trans hρp
    have hout : x ∉ Ω.interior := by rw [hinterior]; simp [hxzero]
    change x ∈ closure Ω.interior \ interior Ω.interior
    refine ⟨?_, fun hi => hout (interior_subset hi)⟩
    by_contra hclosure
    have hmin : IsLocalMin ρ x := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (show x ∈ (closure Ω.interior)ᶜ from hclosure)] with y hy
      have hy' : y ∉ Ω.interior := fun hi => hy (subset_closure hi)
      rw [hinterior] at hy'
      exact hxzero.trans_le (le_of_not_gt hy')
    exact hx (by rw [hmin.fderiv_eq_zero]; rfl)
  have htangent (w : Point d) (hw : inner ℝ n w = 0) : fderiv ℝ φ p w = 0 := by
    apply PiLp.ext
    intro i
    let L : Value m →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) i
    have hmin : IsLocalMinOn (fun x => L (φ x)) {x | ρ x = ρ p} p := by
      have heq : (fun x => L (φ x)) =ᶠ[𝓝[{x | ρ x = ρ p}] p] fun _ => 0 := by
        filter_upwards [hlevel.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hx'
        rw [hzero (hx hx')]
        exact L.map_zero
      rw [heq.isLocalMinOn_iff (show p ∈ {x | ρ x = ρ p} from rfl)]
      exact isLocalMinOn_const
    obtain ⟨a, b, hab, hrel⟩ := (IsLocalExtrOn.exists_multipliers_of_hasStrictFDerivAt_1d (Or.inl hmin))
      (hρ.hasStrictFDerivAt (by simp))
      (L.hasStrictFDerivAt.comp p (hφ.hasStrictFDerivAt (by simp)))
    have hb : b ≠ 0 := by
      intro hb
      have h := DFunLike.congr_fun hrel n
      have hac : a * c = 0 := by simpa [hb, hslope] using h
      exact hab (Prod.mk_eq_zero.mpr ⟨(mul_eq_zero.mp hac).resolve_right hc.ne', hb⟩)
    have h := DFunLike.congr_fun hrel w
    have hbw : b * L (fderiv ℝ φ p w) = 0 := by simpa [hdρ w, hw, n] using h
    exact (mul_eq_zero.mp hbw).resolve_left hb
  have hv : inner ℝ n (project n v) = 0 := by
    rw [project, inner_sub_right, real_inner_smul_right, hnn, mul_one, sub_self]
  have h := htangent _ hv
  rw [project, map_sub, map_smul, sub_eq_zero] at h
  exact h

variable {d m : ℕ}

private def conormalMap (A : Coeff d m) (n : Point d) (x : Point d) :
    Vec (Fin d × Fin m) →L[ℝ] Value m :=
  ∑ i, ∑ j, ∑ α, ∑ β, (n i * A x i j α β) •
    (PiLp.proj 2 (fun _ : Fin d × Fin m => ℝ) (j, β)).smulRight (basis α)

private theorem conormalMap_grad (A : Coeff d m) (n : Point d) (u : Field d m) (x : Point d) :
    conormalMap A n x (gradVec u x) = conormal A n u x := by
  classical
  apply PiLp.ext
  intro α
  simp [conormalMap, conormal, flux, gradVec, basis, _root_.sum_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, vec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro β _
  rw [Finset.sum_eq_single α]
  · simp [mul_assoc]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

private theorem entryBound {A : Coeff d m} (hA : SmoothCoefficients A) :
    ∃ B > 0, ∀ x i j α β, ‖A x i j α β‖ ≤ B := by
  classical
  let f (q : Fin d × Fin d × Fin m × Fin m) (x : Point d) := A x q.1 q.2.1 q.2.2.1 q.2.2.2
  have hb (q) : ∃ B ≥ 0, ∀ x, ‖f q x‖ ≤ B := by
    obtain ⟨B, hB, hbound⟩ := (TorusSmoothData.proof d (f q)
      ⟨hA.2 _ _ _ _, fun y z => congrArg (fun H : Tensor d m => H q.1 q.2.1 q.2.2.1 q.2.2.2)
        (hA.1 y z)⟩).2 0
    exact ⟨B, hB, fun x => hbound [] (by simp) x⟩
  choose C hC hbound using hb
  refine ⟨1 + ∑ q, C q, add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun q _ => hC q), ?_⟩
  intro x i j α β
  exact (hbound (i, j, α, β) x).trans
    ((Finset.single_le_sum (fun q _ => hC q) (Finset.mem_univ _)).trans (by linarith))

private theorem conormalMap_bound {A : Coeff d m} {B : ℝ}
    (hB : 0 ≤ B) (hb : ∀ x i j α β, ‖A x i j α β‖ ≤ B) :
    ∃ K > 0, ∀ ε n x, ‖n‖ = 1 →
      ‖conormalMap (oscillating A ε) n x‖ ≤ K := by
  let N (j : Fin d) (α β : Fin m) : ℝ :=
    ‖((PiLp.proj 2 (fun _ : Fin d × Fin m => ℝ) (j, β)).smulRight (basis α) :
      Vec (Fin d × Fin m) →L[ℝ] Value m)‖
  refine ⟨(∑ _i : Fin d, ∑ (j : Fin d), ∑ (α : Fin m), ∑ (β : Fin m), B * N j α β) + 1, by positivity, ?_⟩
  intro ε n x hn
  refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
  unfold conormalMap
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => ?_)
  rw [norm_smul, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hi : ‖n i‖ ≤ 1 := (PiLp.norm_apply_le n i).trans_eq hn
  exact (mul_le_mul hi (hb (ε⁻¹ • x) i j α β) (norm_nonneg _) zero_le_one).trans_eq (one_mul B)


private theorem grad_continuous {Ω : Domain d} {u : Field d m}
    (hu : SmoothNear (closure Ω.interior) u) : ContinuousOn (gradVec u) (boundary Ω) := by
  obtain ⟨S, hS, hsub, hs⟩ := hu
  have hD := (hs.continuousOn_fderiv_of_isOpen hS (by simp)).mono
    (frontier_subset_closure.trans hsub)
  apply (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin d × Fin m => ℝ)).comp_continuousOn
  apply continuousOn_pi.mpr
  intro i
  exact (PiLp.continuous_apply _ _ _).comp_continuousOn (hD.clm_apply continuousOn_const)

private theorem conormalMap_continuous {Ω : Domain d} {A : Coeff d m}
    (hA : SmoothCoeffNear (closure Ω.interior) A) :
    ContinuousOn (fun x => conormalMap A (Ω.normal x) x) (boundary Ω) := by
  unfold conormalMap

  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    continuousOn_finsetSum _ fun α _ => continuousOn_finsetSum _ fun β _ => ?_
  have hn : ContinuousOn (fun x => Ω.normal x i) (boundary Ω) :=
    (PiLp.continuous_apply _ _ _).comp_continuousOn (smoothContinuous Ω.smoothNormal)
  exact (hn.mul ((smoothContinuous (hA i j α β)).mono frontier_subset_closure)).smul
    continuousOn_const

private theorem leading_conormal (Ω : Domain d) (A : Coeff d m) (U : Corrector d m)
    {v : Field d m} {x : Point d} (hx : x ∈ boundary Ω)
    (hv : SmoothNear (closure Ω.interior) v) (hz : EqOn v 0 (boundary Ω)) :
    conormalMap A (Ω.normal x) x
      (bdryApply (fun k β => gradVec (U k β)) (gradVec v) x) =
      ∑ β, (fderiv ℝ v x (Ω.normal x) β) • bdryNormalFactor A U (Ω.normal x) β x := by
  obtain ⟨S, hS, hsub, hv⟩ := hv
  have hp := hv.contDiffAt (hS.mem_nhds (hsub (frontier_subset_closure hx)))
  have hcoord (k : Fin d) (β : Fin m) :
      gradVec v x (k, β) = Ω.normal x k * (fderiv ℝ v x (Ω.normal x) β) := by
    change (fderiv ℝ v x (basis k)) β = _
    rw [trace_deriv_normal hx hp hz]
    simp [basis, EuclideanSpace.inner_single_right]
  simp only [bdryApply, map_sum, map_smul, conormalMap_grad, hcoord, bdryNormalFactor,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun β _ => Finset.sum_congr rfl fun k _ => by
    rw [smul_smul, mul_comm])

/-- Dirichlet duality error from regularization, the adjoint gradient trace,
and the exact adjoint identity. AKMP L1018–1043 and KLS L1497–1536. -/
public theorem BdryDirichletDualityError.of_inputs (hsmooth : BdrySmoothGradient.Stmt)
    (htrace : BdryExpansionTrace.Stmt) (hdual : BdryDirichletDuality.Stmt) :
    BdryDirichletDualityError.Stmt := by
  intro d m Ω A H ell ell₀ χ Φ hd he he₀ hA hχ hΦ
  let Astar := adjoint A
  let Hstar : Tensor d m := fun i j => (H j i).transpose
  have hestar : Elliptic ell Astar := (CellAdjointCoefficients.proof d m ell A).1 he
  have he₀star : Elliptic ell₀ (fun _ => Hstar) :=
    (CellAdjointCoefficients.proof d m ell₀ (fun _ => H)).1 he₀
  have hAstar : SmoothCoefficients Astar := (CellAdjointCoefficients.proof d m ell A).2.1 hA
  obtain ⟨S, hS, hs⟩ := hsmooth Ω Hstar ell₀ hd he₀star
  obtain ⟨T, hT, ht⟩ := htrace Ω Astar ell ell₀ χ Hstar Φ hd hestar he₀star hAstar hχ hΦ
  obtain ⟨B, hB, hb⟩ := entryBound hAstar
  obtain ⟨K, hK, hk⟩ := conormalMap_bound hB.le hb
  refine ⟨K * T * (S + 1), by positivity, ?_⟩
  intro ε U g u F φ φ₀ hu hp
  obtain ⟨hε, hε₁, hF, hφ, hφ₀, hU⟩ := hp
  let Aε := oscillating Astar ε
  let R := gradVec φ - bdryApply (fun k β => gradVec (U k β)) (gradVec φ₀)
  let E := fun x => conormalMap Aε (Ω.normal x) x (R x)
  obtain ⟨_, f, _, hf⟩ := hs ε .dirichlet F φ₀ hε hε₁ hF hφ₀
  have hR := (ht ε (S * normLp 2 (bulk Ω) F) .dirichlet U F φ φ₀ f
    ⟨hε, hε₁, hF, hφ, hφ₀, hU⟩ hf).2
  have hRc : ContinuousOn R (boundary Ω) := by
    apply (grad_continuous hφ.1).sub
    unfold bdryApply
    refine continuousOn_finsetSum _ fun k _ => continuousOn_finsetSum _ fun β _ => ?_
    exact ((PiLp.continuous_apply _ _ _).comp_continuousOn (grad_continuous hφ₀.1)).smul
      (grad_continuous (hU k β).1)
  have hEc : ContinuousOn E (boundary Ω) :=
    (conormalMap_continuous (oscillatingSmooth hAstar ε _)).clm_apply hRc
  obtain ⟨hELp, hEnorm⟩ := normDomination (μ := surface Ω) hK.le
    (hEc.aestronglyMeasurable isClosed_frontier.measurableSet)
    (show MemLp R 2 (surface Ω) by simpa [exponent] using hR.1)
    ((boundaryAE Ω).mono fun x hx => ((conormalMap Aε (Ω.normal x) x).le_opNorm (R x)).trans
      (mul_le_mul_of_nonneg_right (hk ε _ _ (Ω.definingFunction.choose_spec.2.2 x hx).2.1)
        (norm_nonneg _)))
  obtain ⟨hg, hI, hJ, hEq⟩ := hdual Ω (oscillating A ε) g u F φ hd
    (oscillatingSmooth hA ε _) hF hu hφ
  obtain ⟨hiE, heE⟩ := pairing hg (show MemLp E 2 (surface Ω) by simpa [exponent] using hELp)
  let D := fun x => inner ℝ (g x) (conormal Aε (Ω.normal x) φ x)
  let J := bdryDirichletIntegrand Ω Aε U g φ₀
  have hdiff : (fun x => D x - inner ℝ (g x) (E x)) =ᵐ[surface Ω] J :=
    (boundaryAE Ω).mono fun x hx => by
      dsimp [D, E, R, J, bdryDirichletIntegrand]
      rw [map_sub, conormalMap_grad, leading_conormal Ω Aε U hx hφ₀.1 hφ₀.2.2.1, inner_sub_right]
      ring
  change Integrable D (surface Ω) at hJ
  have hpart := integral_congr_ae hdiff
  rw [integral_sub hJ hiE] at hpart
  refine ⟨hI, (hJ.sub hiE).congr hdiff, ?_⟩
  change |(∫ x, inner ℝ (u x) (F x) ∂bulk Ω) + ∫ x, J x ∂surface Ω| ≤ _
  change (∫ x, inner ℝ (u x) (F x) ∂bulk Ω) = -(∫ x, D x ∂surface Ω) at hEq
  rw [hEq, ← hpart]
  rw [show -(∫ x, D x ∂surface Ω) +
      ((∫ x, D x ∂surface Ω) - ∫ x, inner ℝ (g x) (E x) ∂surface Ω) =
      -(∫ x, inner ℝ (g x) (E x) ∂surface Ω) by ring, abs_neg]
  refine heE.trans (le_trans (mul_le_mul_of_nonneg_left hEnorm (normNonneg _ _)) ?_)
  have hRn := mul_le_mul_of_nonneg_left hR.2 (mul_nonneg (normNonneg (surface Ω) g) hK.le)
  convert hRn using 1 <;> ring

end BoundaryLayers
