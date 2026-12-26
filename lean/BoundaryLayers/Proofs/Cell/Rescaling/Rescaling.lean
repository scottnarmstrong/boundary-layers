/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Cell.Rescale
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Rescaled flux identities from SZ16 L744–754 and the pairing in PROOF §2.1–2.2. -/

open MeasureTheory
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers

private theorem smooth_derivCoord {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Point d → E}
    (hu : ContDiff ℝ ∞ u) (i : Fin d) :
    ContDiff ℝ ∞ (derivCoord i u) := by
  exact (hu.fderiv_right (by simp)).clm_apply contDiff_const

private theorem integrable_inner_of_compact_right {d m : ℕ} {u v : Field d m}
    (hu : Continuous u) (hv : Continuous v) (hv₀ : HasCompactSupport v) :
    Integrable (fun x => inner ℝ (u x) (v x)) := by
  apply (hu.inner hv).integrable_of_hasCompactSupport
  apply hv₀.mono
  intro x hx
  apply Function.mem_support.mpr
  intro h
  exact hx (by simp [h])

private theorem coord_inner_ibp {d m : ℕ} {u v : Field d m} (j : Fin d)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hv₀ : HasCompactSupport v) :
    (∫ x, inner ℝ (derivCoord j u x) (v x)) =
      -(∫ x, inner ℝ (u x) (derivCoord j v x)) := by
  have h := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (μ := (volume : Measure (Point d))) (B := innerSL ℝ) (v := basis j)
    (integrable_inner_of_compact_right (smooth_derivCoord hu j).continuous hv.continuous hv₀)
    (integrable_inner_of_compact_right hu.continuous (smooth_derivCoord hv j).continuous
      (HasCompactSupport.fderiv_apply ℝ hv₀ (basis j)))
    (integrable_inner_of_compact_right hu.continuous hv.continuous hv₀)
    (fun x _ => (hu.differentiable (by simp)) x : ∀ x ∈ tsupport v, DifferentiableAt ℝ u x)
    (fun x _ => (hv.differentiable (by simp)) x : ∀ x ∈ tsupport u, DifferentiableAt ℝ v x)
  change (∫ x, inner ℝ (u x) (derivCoord j v x)) =
    -(∫ x, inner ℝ (derivCoord j u x) (v x)) at h
  rw [h, neg_neg]


private theorem smooth_affine {d : ℕ} (a : Point d) (c : ℝ) :
    ContDiff ℝ ∞ (fun x : Point d => a + c • x) :=
  contDiff_const.add (contDiff_id.const_smul c)

private theorem derivCoord_affine {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Point d → E}
    (hu : Differentiable ℝ u) (a : Point d) (c : ℝ) (i : Fin d) (x : Point d) :
    derivCoord i (fun y => u (a + c • y)) x =
      c • derivCoord i u (a + c • x) := by
  have hR := ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul c).const_add a
  have h := (hu (a + c • x)).hasFDerivAt.comp x hR
  unfold derivCoord
  have hf : fderiv ℝ (fun y => u (a + c • y)) x =
      (fderiv ℝ u (a + c • x)).comp (c • ContinuousLinearMap.id ℝ (Point d)) :=
    h.fderiv
  rw [hf]
  simp

private theorem smooth_cellDerivs {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Point d → E}
    (hu : ContDiff ℝ ∞ u) (w : List (Fin d)) :
    ContDiff ℝ ∞ (cellDerivs w u) := by
  induction w with
  | nil => exact hu
  | cons i w ih => exact smooth_derivCoord ih i

private theorem cellDerivs_affine {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Point d → E}
    (hu : ContDiff ℝ ∞ u) (a : Point d) (c : ℝ) (w : List (Fin d)) :
    cellDerivs w (fun x => u (a + c • x)) =
      fun x => c ^ w.length • cellDerivs w u (a + c • x) := by
  induction w with
  | nil => simp [cellDerivs]
  | cons i w ih =>
    funext x
    simp only [cellDerivs, List.length_cons]
    rw [ih]
    have h := (smooth_cellDerivs hu w).differentiable (by simp)
    have hcomp := h.fun_comp
      ((smooth_affine a c).differentiable (by simp))
    have hsmul : derivCoord i (fun y => c ^ w.length • cellDerivs w u (a + c • y)) x =
        c ^ w.length • derivCoord i (fun y => cellDerivs w u (a + c • y)) x := by
      exact congrArg (fun L : Point d →L[ℝ] E => L (basis i))
        (((hcomp x).hasFDerivAt.const_smul (c ^ w.length)).fderiv)
    rw [hsmul, derivCoord_affine h, smul_smul, pow_succ]

/-- Affine rescaling of coordinate jets. SZ16 L752–753 and PROOF §2.3. -/
public theorem CellRescale.proof : CellRescale.Stmt := by
  intro d E _ _ f hf ε a hε
  refine ⟨hf.comp (smooth_affine a ε⁻¹), ?_, ?_⟩
  · intro w x
    exact congrFun (cellDerivs_affine hf a ε⁻¹ w) x
  · intro k B hB w hw x
    rw [congrFun (cellDerivs_affine hf a ε⁻¹ w) x, norm_smul,
      Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hε.le) _)]
    exact mul_le_mul_of_nonneg_left (hB w hw _) (pow_nonneg (inv_nonneg.mpr hε.le) _)


private theorem rescaled_div {d m : ℕ} {b : Fin d → Field d m}
    {Φ : Fin d → Fin d → Field d m} (hΦ : ∀ j i, TorusSmooth (Φ j i))
    (hdiv : ∀ i, cellDiv (fun j => Φ j i) = b i)
    (ε : ℝ) (a : Point d) (hε : 0 < ε) (i : Fin d) (x : Point d) :
    b i (a + ε⁻¹ • x) =
      ε • ∑ j, derivCoord j (fun y => Φ j i (a + ε⁻¹ • y)) x := by
  rw [← hdiv i]
  have hderiv (j : Fin d) :
      derivCoord j (fun y => Φ j i (a + ε⁻¹ • y)) x =
        ε⁻¹ • derivCoord j (Φ j i) (a + ε⁻¹ • x) :=
    derivCoord_affine ((hΦ j i).1.differentiable (by simp)) a ε⁻¹ j x
  simp_rw [hderiv]
  rw [← Finset.smul_sum, smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
  rfl

/-- SZ16 L744–746, rescaled and paired over the whole space as in PROOF §2.1–2.2. -/
public theorem CellRescaledDivPairing.proof : CellRescaledDivPairing.Stmt := by
  intro d m b Φ hΦ hdiv W hW ε a hε
  let U (j i : Fin d) : Field d m := fun x => Φ j i (a + ε⁻¹ • x)
  let P (i j : Fin d) (x : Point d) := inner ℝ (derivCoord j (U j i) x) (W i x)
  let Q (i j : Fin d) (x : Point d) := inner ℝ (U j i x) (derivCoord j (W i) x)
  have hU (j i : Fin d) : ContDiff ℝ ∞ (U j i) :=
    (hΦ j i).1.comp (smooth_affine a ε⁻¹)
  have hP (i j : Fin d) : Integrable (P i j) :=
    integrable_inner_of_compact_right (smooth_derivCoord (hU j i) j).continuous
      (hW i).1.continuous (hW i).2
  have hQ (i j : Fin d) : Integrable (Q i j) :=
    integrable_inner_of_compact_right (hU j i).continuous
      (smooth_derivCoord (hW i).1 j).continuous
      (HasCompactSupport.fderiv_apply ℝ (hW i).2 (basis j))
  have hpair (i j : Fin d) : (∫ x, P i j x) = -(∫ x, Q i j x) :=
    coord_inner_ibp j (hU j i) (hW i).1 (hW i).2
  have hF : (fun x => ∑ i, inner ℝ (b i (a + ε⁻¹ • x)) (W i x)) =
      fun x => ε * ∑ i, ∑ j, P i j x := by
    funext x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rescaled_div hΦ hdiv ε a hε i x, real_inner_smul_left, sum_inner]
  have hG : (fun x => ∑ j, ∑ i, inner ℝ (Φ j i (a + ε⁻¹ • x)) (derivCoord j (W i) x)) =
      fun x => ∑ i, ∑ j, Q i j x := by
    funext x
    exact Finset.sum_comm
  have hsumP (i : Fin d) : Integrable (fun x => ∑ j, P i j x) :=
    integrable_finsetSum _ fun j _ => hP i j
  have hsumQ (i : Fin d) : Integrable (fun x => ∑ j, Q i j x) :=
    integrable_finsetSum _ fun j _ => hQ i j
  dsimp only
  rw [hF, hG]
  refine ⟨(integrable_finsetSum _ fun i _ => hsumP i).const_mul ε,
    integrable_finsetSum _ fun i _ => hsumQ i, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hsumP i),
    integral_finsetSum _ (fun i _ => hsumQ i)]
  simp_rw [integral_finsetSum _ (fun j _ => hP _ j),
    integral_finsetSum _ (fun j _ => hQ _ j), hpair, Finset.sum_neg_distrib, mul_neg, neg_mul]

/-- SZ16 L749–754. The normal is fixed at the evaluation point. -/
public theorem CellTangentialFlux.proof : CellTangentialFlux.Stmt := by
  intro d m b Φ hΦ hdiv n a x ε hε
  let U (j i : Fin d) : Field d m := fun y => Φ j i (a + ε⁻¹ • y)
  let S (i j : Fin d) := n i • derivCoord j (U j i) x
  have hskew (j i : Fin d) : U j i = fun y => -U i j y := by
    funext y
    exact congrFun (hΦ j i).2 (a + ε⁻¹ • y)
  have hexpand (i j : Fin d) :
      fderiv ℝ (U j i) x (tangent n i j) = S i j + S j i := by
    unfold tangent
    rw [map_sub, map_smul, map_smul]
    change S i j - n j • derivCoord i (U j i) x = S i j + S j i
    have hneg : derivCoord i (U j i) x = -derivCoord i (U i j) x := by
      rw [hskew j i]
      unfold derivCoord
      rw [fderiv_fun_neg, neg_apply]
    rw [hneg, smul_neg, sub_neg_eq_add]
  change (∑ i, n i • b i (a + ε⁻¹ • x)) =
    (ε / 2) • ∑ i, ∑ j, fderiv ℝ (U j i) x (tangent n i j)
  simp_rw [hexpand, Finset.sum_add_distrib]
  have hswap : (∑ i, ∑ j, S j i) = ∑ i, ∑ j, S i j := Finset.sum_comm
  rw [hswap, ← two_smul ℝ, smul_smul]
  have hscale : ε / 2 * 2 = ε := by ring
  rw [hscale]
  calc
    (∑ i, n i • b i (a + ε⁻¹ • x)) =
        ∑ i, ε • (∑ j, S i j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [rescaled_div (fun j i => (hΦ j i).1) hdiv ε a hε i x, smul_comm (n i) ε,
        Finset.smul_sum]
    _ = ε • (∑ i, ∑ j, S i j) := Finset.smul_sum.symm

end BoundaryLayers
