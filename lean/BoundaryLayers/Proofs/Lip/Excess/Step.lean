/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module
public import BoundaryLayers.Proofs.Lip.Excess.Scales
public import BoundaryLayers.Statements.Lip.Comparison
public import BoundaryLayers.Statements.Found.Estimates
import BoundaryLayers.Proofs.Cell.Effective.Main
import BoundaryLayers.Proofs.Lip.Affine.Fits
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import BoundaryLayers.Proofs.Found.UnitBallWitnessAndSupportingCaps.Main
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.GraphCoordinates
import BoundaryLayers.Proofs.Cell.CellColumns.Main
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
/-! Constant-coefficient excess decay, SLN L9719–9762 and L9803–9827,
with the curved boundary data of PROOF §2.3. -/
open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology
noncomputable section
namespace BoundaryLayers
open LipExcessStep
variable {d m : ℕ}
private theorem chartProjection {D : Set (Point d)} {p ν : Point d} {ρ : ℝ}
    {E : Point (d - 1) →ₗᵢ[ℝ] Point d} {h : Point (d - 1) → ℝ}
    (hg : BoundaryGraph D p ν ρ E h) :
    let P := E.toContinuousLinearMap.adjoint
    ‖P‖ ≤ 1 ∧ ∀ x : Point d,
      x = p + E (P (x - p)) - (-inner ℝ (x - p) ν) • ν := by
  intro P
  have hP : ‖P‖ ≤ 1 := by
    simpa [P] using E.norm_toContinuousLinearMap_le
  refine ⟨hP, fun x => ?_⟩
  have horth (z : Point (d - 1)) : inner ℝ (E z) ν = 0 := by
    have hk : E z ∈ (LinearMap.range E.toLinearMap : Set (Point d)) := ⟨z, rfl⟩
    rwa [hg.2.1] at hk
  obtain ⟨⟨z, t⟩, hx⟩ := (inwardChart p ν E hg.1 hg.2.1).surjective x
  rw [inwardChart_apply] at hx
  have hx' : x - p = E z - t • ν := by rw [← hx]; abel
  have hz : P (x - p) = z := by
    apply ext_inner_right ℝ
    intro v
    rw [show P = E.toContinuousLinearMap.adjoint from rfl,
      ContinuousLinearMap.adjoint_inner_left, hx']
    have hv : inner ℝ ν (E v) = 0 := (real_inner_comm ..).trans (horth v)
    simp [inner_sub_left, real_inner_smul_left, hv, E.inner_map_map]
  have ht : -inner ℝ (x - p) ν = t := by
    simp [hx', inner_sub_left, real_inner_smul_left, horth, hg.1]
  rw [hz, ht, hx]
private theorem chartCompose {k : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : Point k → W} (hF : ContDiff ℝ ∞ F) (L : W →L[ℝ] Value m)
    (P : Point d →L[ℝ] Point k) (hP : ‖P‖ ≤ 1) (p x : Point d) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y => L (F (P (y - p)))) x‖ ≤
      ‖L‖ * ‖iteratedFDeriv ℝ j F (P (x - p))‖ := by
  let G := F ∘ P
  have hG : ContDiff ℝ ∞ G := hF.comp P.contDiff
  have hshift : ContDiff ℝ ∞ (fun y => G (y - p)) :=
    hG.comp (contDiff_id.sub contDiff_const)
  have h := L.norm_iteratedFDeriv_comp_left (n := j) (x := x) hshift.contDiffAt (by simp)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg L))
  simp only [sub_eq_add_neg, iteratedFDeriv_comp_add_right]
  rw [P.iteratedFDeriv_comp_right hF _ (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_one] using
    mul_le_mul_of_nonneg_left
      ((pow_le_one₀ (norm_nonneg P) hP : ‖P‖ ^ j ≤ 1)) (norm_nonneg _)
private theorem heightJet {k l : ℕ} {h : Point l → ℝ} {ρ a M : ℝ}
    (hh : ContDiff ℝ ∞ h) (h₀ : h 0 = 0) (h₁ : fderiv ℝ h 0 = 0)
    (ha : 0 < a) (haρ : a ≤ ρ) (ha₁ : a ≤ 1) (hM : 0 ≤ M)
    (hb : ∀ j ≤ max 2 k, ∀ z ∈ Metric.ball 0 ρ, ‖iteratedFDeriv ℝ j h z‖ ≤ M) :
    ScaledDerivBound k a (Metric.ball 0 a) (M * a ^ 2) h := by
  intro j hj z hz
  have hρ : 0 < ρ := ha.trans_le haρ
  have hzρ := Metric.ball_subset_ball haρ hz
  have hzle : ‖z‖ ≤ a := by simpa using (Metric.mem_ball.mp hz).le
  have h₂ (y : Point l) (hy : y ∈ Metric.ball 0 ρ) :
      ‖iteratedFDeriv ℝ 2 h y‖ ≤ M := hb 2 (le_max_left _ _) y hy
  have hd (y : Point l) (_ : y ∈ Metric.ball 0 ρ) :
      ContDiffAt ℝ 2 h y := hh.contDiffAt.of_le (by simp)
  rcases j with _ | _ | j
  · have h := taylorQuadratic (convex_ball _ _) (Metric.mem_ball_self hρ) hzρ hd h₂
    simp only [h₀, h₁, zero_apply, sub_zero, Real.norm_eq_abs] at h
    simpa [Real.norm_eq_abs] using h.trans
      (mul_le_mul_of_nonneg_left (by gcongr) hM : _ ≤ M * a ^ 2)
  · have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (f := fderiv ℝ h) (fun y hy => ((hd y hy).fderiv_right (m := 1)
          (by norm_num)).differentiableAt_one)
        (fun y hy => by rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact h₂ y hy)
        (convex_ball _ _) (Metric.mem_ball_self hρ) hzρ
    simp only [h₁, sub_zero] at h
    rw [pow_one, norm_iteratedFDeriv_one]
    calc
      _ ≤ a * (M * ‖z‖) := by gcongr
      _ ≤ a * (M * a) := by gcongr
      _ = _ := by ring
  · refine (mul_le_mul_of_nonneg_left (hb _ (hj.trans (le_max_right _ _)) z hzρ)
      (by positivity)).trans ?_
    calc
      _ ≤ a ^ 2 * M := mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one ha.le ha₁ (by omega)) hM
      _ = _ := mul_comm ..
private def normalSlope (l : ℕ) (a : Point l →L[ℝ] ℝ) : Point l :=
  (Real.sqrt (1 + ‖a‖ ^ 2))⁻¹ • (InnerProductSpace.toDual ℝ (Point l)).symm a
private theorem normalSlope_smooth (l : ℕ) : ContDiff ℝ ∞ (normalSlope l) := by
  let R := (InnerProductSpace.toDual ℝ (Point l)).symm
  have hR : ContDiff ℝ ∞ R := R.toContinuousLinearEquiv.contDiff
  have hF : ContDiff ℝ ∞ (fun a => 1 + inner ℝ (R a) (R a)) :=
    contDiff_const.add (hR.inner ℝ hR)
  have hpos (a) : 0 < 1 + inner ℝ (R a) (R a) := by
    rw [real_inner_self_eq_norm_sq]
    positivity
  have hG := (hF.sqrt fun a => (hpos a).ne').inv fun a => (Real.sqrt_pos.2 (hpos a)).ne'
  change ContDiff ℝ ∞ (fun a : StrongDual ℝ (Point l) =>
    (Real.sqrt (1 + ‖a‖ ^ 2))⁻¹ • R a)
  simpa only [real_inner_self_eq_norm_sq, R.norm_map, Pi.inv_apply] using hG.fun_smul hR
private theorem normalSlopeJet (l k : ℕ) {M : ℝ} (hM : 1 ≤ M) :
    ∃ K > 0, ∀ {h : Point l → ℝ} {ρ a : ℝ},
      ContDiff ℝ ∞ h → fderiv ℝ h 0 = 0 →
      0 < a → a ≤ ρ → a ≤ 1 →
      (∀ j ≤ max 1 k + 1, ∀ z ∈ Metric.ball 0 ρ, ‖iteratedFDeriv ℝ j h z‖ ≤ M) →
      ScaledDerivBound k a (Metric.ball 0 a) (K * a) (normalSlope l ∘ fderiv ℝ h) := by
  have hs := normalSlope_smooth l
  have hc (j : ℕ) : ∃ C, ∀ z ∈ Metric.closedBall (0 : Point l →L[ℝ] ℝ) M,
      ‖iteratedFDeriv ℝ j (normalSlope l) z‖ ≤ C :=
    (isCompact_closedBall _ _).exists_bound_of_continuousOn
      (hs.continuous_iteratedFDeriv (by simp)).continuousOn
  choose C hC using hc
  let Q := 1 + ∑ j ∈ Finset.range (max 1 k + 1), |C j|
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hq (j : ℕ) (hj : j ≤ max 1 k) (z) (hz : ‖z‖ ≤ M) :
      ‖iteratedFDeriv ℝ j (normalSlope l) z‖ ≤ Q := by
    have hs : |C j| ≤ ∑ j ∈ Finset.range (max 1 k + 1), |C j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_range.mpr (by omega))
    have hz' : z ∈ Metric.closedBall (0 : Point l →L[ℝ] ℝ) M := by simpa using hz
    exact (hC j z hz').trans ((le_abs_self _).trans (by dsimp [Q]; linarith))
  let K := (max 1 k).factorial * Q * M ^ (max 1 k)
  have hK : 0 < K := by have := Nat.factorial_pos (max 1 k); dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro h ρ a hh h₀ ha hρ ha₁ hb
  let F := normalSlope l ∘ fderiv ℝ h
  have hfd : ContDiff ℝ ∞ (fderiv ℝ h) := hh.fderiv_right (by simp)
  have hF : ContDiff ℝ ∞ F := hs.comp hfd
  have hder (j : ℕ) (hj : j ≤ max 1 k) (z : Point l) (hz : z ∈ Metric.ball 0 ρ) :
      ‖iteratedFDeriv ℝ j F z‖ ≤ K := by
    have hd (i : ℕ) (hi : i ≤ max 1 k) :
        ‖iteratedFDeriv ℝ i (fderiv ℝ h) z‖ ≤ M := by
      rw [norm_iteratedFDeriv_fderiv]
      exact hb _ (by omega) z hz
    have hn := norm_iteratedFDeriv_comp_le hs hfd (n := j) (by simp) z
      (fun i hi => hq i (hi.trans hj) _ (by simpa using hd 0 (by omega)))
      (fun i hi hij => (hd i (hij.trans hj)).trans
        (by simpa using pow_le_pow_right₀ hM hi : M ≤ M ^ i))
    exact hn.trans (by
      dsimp [K]
      gcongr)
  intro j hj z hz
  have hzρ := Metric.ball_subset_ball hρ hz
  cases j with
  | zero =>
    have hzero : F 0 = 0 := by simp [F, h₀, normalSlope]
    have hmean := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := F) (fun y _ => hF.differentiable (by simp) y)
      (fun y hy => by simpa using hder 1 (le_max_left _ _) y hy)
      (convex_ball _ _) (Metric.mem_ball_self (ha.trans_le hρ)) hzρ
    simp only [hzero, sub_zero] at hmean
    simpa [F] using hmean.trans (mul_le_mul_of_nonneg_left
      (by simpa using (Metric.mem_ball.mp hz).le) hK.le : _ ≤ K * a)
  | succ j =>
    calc
      _ ≤ a ^ (j + 1) * K := mul_le_mul_of_nonneg_left
        (hder _ (hj.trans (le_max_right _ _)) z hzρ) (by positivity)
      _ ≤ a * K := mul_le_mul_of_nonneg_right
        (by simpa using pow_le_pow_of_le_one ha.le ha₁ (show 1 ≤ j + 1 by omega)) hK.le
      _ = _ := mul_comm ..
private theorem chartFrontierPoint {D : Set (Point d)} {p ν x : Point d} {ρ a : ℝ}
    {E : Point (d - 1) →ₗᵢ[ℝ] Point d} {h : Point (d - 1) → ℝ}
    (hD : IsOpen D) (hρ : 0 < ρ) (hg : BoundaryGraph D p ν ρ E h)
    (ha : a ≤ ρ) (hx : x ∈ frontier D ∩ Metric.ball p a) :
    let z := E.toContinuousLinearMap.adjoint (x - p)
    z ∈ Metric.ball 0 a ∧ x = p + E z - h z • ν := by
  intro z
  obtain ⟨hP, hP'⟩ := chartProjection hg
  have hxnorm : ‖x - p‖ < a := by simpa only [Metric.mem_ball, dist_eq_norm] using hx.2
  have hza : z ∈ Metric.ball 0 a := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (E.toContinuousLinearMap.adjoint.le_opNorm_of_le (le_rfl : ‖x - p‖ ≤ ‖x - p‖)).trans_lt
      ((by simpa using mul_le_mul_of_nonneg_right hP (norm_nonneg (x - p)) :
        ‖E.toContinuousLinearMap.adjoint‖ * ‖x - p‖ ≤ ‖x - p‖).trans_lt hxnorm)
  let t := -inner ℝ (x - p) ν
  have hxt : |t| < ρ := by
    dsimp [t]
    rw [abs_neg]
    exact ((abs_real_inner_le_norm _ _).trans_lt (by simpa [hg.1] using hxnorm)).trans_le ha
  have hx' : x = p + E z - t • ν := hP' x
  have ht := (graph_frontier hD hρ hg (Metric.ball_subset_ball ha hza) (abs_lt.mp hxt)).mp
    (hx' ▸ hx.1)
  exact ⟨hza, hx'.trans (by rw [ht])⟩
private theorem chartNormalProjection {D : Set (Point d)} {p ν : Point d} {ρ : ℝ}
    {E : Point (d - 1) →ₗᵢ[ℝ] Point d} {h : Point (d - 1) → ℝ}
    (hD : IsOpen D) (hρ : 0 < ρ) (hg : BoundaryGraph D p ν ρ E h)
    {n : Point d → Point d}
    (hn : ∀ q ∈ frontier D, ‖n q‖ = 1 ∧ D ⊆ halfSpace (n q) (inner ℝ q (n q)))
    {z : Point (d - 1)} (hz : z ∈ Metric.ball 0 ρ) :
    E.toContinuousLinearMap.adjoint (n (p + E z - h z • ν)) =
      normalSlope (d - 1) (fderiv ℝ h z) := by
  apply ext_inner_left ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap,
    normalSlope, real_inner_smul_right, real_inner_comm _ w, InnerProductSpace.toDual_symm_apply]
  have hn' := graph_normal hD hρ hg hn hz w 0
  simp only [zero_smul, sub_zero] at hn'
  rw [← hn', ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 (by positivity)).ne', one_mul]
private theorem affineField_zero (B : Point d →L[ℝ] Value m) :
    affineField 0 0 B = fun x => B x := by
  funext x
  simp [affineField]
private def affineConormal (H : Tensor d m) (B : Point d →L[ℝ] Value m) :
    Point d →L[ℝ] Value m :=
  ∑ i, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight
    (vec fun α => ∑ j, ∑ β, H i j α β * B (basis j) β)
private theorem affineConormal_apply (H : Tensor d m) (p : Point d) (c : Value m)
    (B : Point d →L[ℝ] Value m) (v x : Point d) :
    affineConormal H B v = conormal (fun _ => H) v (affineField p c B) x := by
  simp only [affineConormal, sum_apply, ContinuousLinearMap.smulRight_apply,
    conormal, flux, derivCoord, (affineField_deriv p c B x).fderiv]
  rfl
private theorem affineConormal_norm (H : Tensor d m) (B : Point d →L[ℝ] Value m)
    {M : ℝ} (hM : 0 ≤ M) (hH : ∀ i j α β, ‖H i j α β‖ ≤ M) :
    ‖affineConormal H B‖ ≤ ((d : ℝ) ^ 2 * (m : ℝ) ^ 2 * M) * ‖B‖ := by
  let q (i : Fin d) : Value m := vec fun α => ∑ j, ∑ β, H i j α β * B (basis j) β
  have hentry (i : Fin d) (α : Fin m) : ‖q i α‖ ≤ d * (m * (M * ‖B‖)) := by
    change ‖∑ j, ∑ β, H i j α β * B (basis j) β‖ ≤ _
    calc
      _ ≤ ∑ j, ∑ β, ‖H i j α β * B (basis j) β‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _)
      _ ≤ ∑ _ : Fin d, ∑ _ : Fin m, M * ‖B‖ := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun β _ => ?_
        rw [norm_mul]
        refine mul_le_mul (hH ..) ((PiLp.norm_apply_le (p := 2) _ _).trans ?_)
          (norm_nonneg _) hM
        simpa [basis] using B.le_opNorm (basis j)
      _ = _ := by simp
  have hrow (i : Fin d) : ‖q i‖ ≤ m * (d * (m * (M * ‖B‖))) := by
    have he : q i = ∑ α : Fin m, q i α • basis α := by
      ext α
      simp [basis, Pi.single_apply]
    rw [he]
    exact (norm_sum_le _ _).trans (by
      calc
        _ ≤ ∑ _ : Fin m, d * (m * (M * ‖B‖)) := Finset.sum_le_sum fun α _ => by
          simpa [norm_smul, basis] using hentry i α
        _ = _ := by simp)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin d, m * (d * (m * (M * ‖B‖))) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact (mul_le_mul_of_nonneg_right
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
          simpa using PiLp.norm_apply_le (p := 2) x i) (norm_nonneg _)).trans
        (by simpa using hrow i)
    _ = _ := by simp; ring
private theorem graphAffineData {D : Set (Point d)} {p : Point d} {ρ a M K R : ℝ}
    {E : Point (d - 1) →ₗᵢ[ℝ] Point d} {h : Point (d - 1) → ℝ} {n : Point d → Point d}
    {H : Tensor d m} {c : Value m} {B : Point d →L[ℝ] Value m} {k : ℕ}
    (hD : IsOpen D) (hρ : 0 < ρ) (hg : BoundaryGraph D p (n p) ρ E h)
    (hs : ∀ q ∈ frontier D, ‖n q‖ = 1 ∧ D ⊆ halfSpace (n q) (inner ℝ q (n q)))
    (hb : ∀ j ≤ max 2 k, ∀ z ∈ Metric.ball 0 ρ, ‖iteratedFDeriv ℝ j h z‖ ≤ M)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hR : 0 ≤ R)
    (ha : 0 < a) (haρ : a ≤ ρ) (ha₁ : a ≤ 1)
    (hJ : ScaledDerivBound k a (Metric.ball 0 a) (K * a) (normalSlope (d - 1) ∘ fderiv ℝ h))
    (hQ : ‖affineConormal H B‖ ≤ R * ‖B‖)
    (hp : p ∈ frontier D) (bc : BoundaryCondition) (hL : LipAffine bc D n H p c B) :
    ∃ g : Field d m, ContDiff ℝ ∞ g ∧
      HasBoundaryCondition bc (frontier D ∩ Metric.ball p a) n (fun _ => H) (affineField p c B) (-g) ∧
      ScaledDerivBound k a (Metric.ball p a) ((M + R * K) * ‖B‖ *
        (match bc with | .dirichlet => a ^ 2 | .conormal => a)) g := by
  let P := E.toContinuousLinearMap.adjoint
  have hP := (chartProjection hg).1
  have hnear (x) (hx : x ∈ Metric.ball p a) : P (x - p) ∈ Metric.ball 0 a := by
    rw [Metric.mem_ball, dist_zero_right]
    have hnorm : ‖P (x - p)‖ ≤ ‖x - p‖ := P.le_opNorm_of_le (le_rfl : ‖x - p‖ ≤ ‖x - p‖) |>.trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hP (norm_nonneg (x - p)))
    exact hnorm.trans_lt (by simpa only [Metric.mem_ball, dist_eq_norm] using hx)
  cases bc with
  | dirichlet =>
    obtain ⟨hc, b, hb'⟩ := hL hp
    let L := (ContinuousLinearMap.id ℝ ℝ).smulRight (B (n p))
    have hL' : ‖L‖ ≤ ‖B‖ := by simpa [L, ContinuousLinearMap.norm_smulRight_apply, hg.1] using B.le_opNorm (n p)
    refine ⟨fun x => L (h (P (x - p))), ?_, ?_, ?_⟩
    · exact L.contDiff.comp (hg.2.2.1.comp (P.contDiff.comp (contDiff_id.sub contDiff_const)))
    · intro x hx
      have hx' := (chartFrontierPoint hD hρ hg haρ hx).2
      have ho : inner ℝ (E (P (x - p))) (n p) = 0 := by
        have hmem : E (P (x - p)) ∈ (LinearMap.range E.toLinearMap : Set (Point d)) := ⟨_, rfl⟩
        rwa [hg.2.1] at hmem
      have hd := hb' (E (P (x - p)))
      rw [ho, zero_smul] at hd
      have hsub : x - p = E (P (x - p)) - h (P (x - p)) • n p := by
        convert congrArg (fun y => y - p) hx' using 1
        abel
      change c + B (x - p) = -(h (P (x - p)) • B (n p))
      conv_lhs => rw [hc, zero_add, hsub, map_sub, map_smul, hd, zero_sub]
    · intro j hj x hx
      have hd := heightJet hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2.1 ha haρ ha₁ hM hb j hj _ (hnear x hx)
      calc
        _ ≤ ‖L‖ * (a ^ j * ‖iteratedFDeriv ℝ j h (P (x - p))‖) := by
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (chartCompose hg.2.2.1 L P hP p x j) (by positivity)
        _ ≤ ‖B‖ * (M * a ^ 2) := mul_le_mul hL' hd (by positivity) (norm_nonneg _)
        _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hR hK) (mul_nonneg (norm_nonneg B) (sq_nonneg a))]
  | conormal =>
    let Q := affineConormal H B
    have hzero : Q (n p) = 0 := by
      have hh := hL hp
      change conormal (fun _ => H) (n p) (fun x => B x) p = 0 at hh
      change affineConormal H B (n p) = 0
      rw [affineConormal_apply H (0 : Point d) (0 : Value m) B (n p) p]
      rwa [affineField_zero]
    let L := (-Q).comp E.toContinuousLinearMap
    have hL' : ‖L‖ ≤ R * ‖B‖ := by
      calc
        ‖L‖ ≤ ‖(-Q)‖ * ‖E.toContinuousLinearMap‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (R * ‖B‖) * 1 := mul_le_mul (by simpa only [norm_neg] using hQ)
          E.norm_toContinuousLinearMap_le (norm_nonneg _) (by positivity)
        _ = _ := mul_one _
    let F := normalSlope (d - 1) ∘ fderiv ℝ h
    have hF : ContDiff ℝ ∞ F := (normalSlope_smooth _).comp (hg.2.2.1.fderiv_right (by simp))
    refine ⟨fun x => L (F (P (x - p))), ?_, ?_, ?_⟩
    · exact L.contDiff.comp (hF.comp (P.contDiff.comp (contDiff_id.sub contDiff_const)))
    · intro x hx
      have ⟨hz, hx'⟩ := chartFrontierPoint hD hρ hg haρ hx
      have hnp : P (n x) = F (P (x - p)) := by
        have he := chartNormalProjection hD hρ hg hs (Metric.ball_subset_ball haρ hz)
        rwa [← hx'] at he
      have hdecomp := (chartProjection hg).2 (p + n x)
      simp only [add_sub_cancel_left] at hdecomp
      have hdecomp' : n x = E (P (n x)) - (-inner ℝ (n x) (n p)) • n p := by
        rw [add_sub_assoc, add_right_inj] at hdecomp
        exact hdecomp
      change conormal (fun _ => H) (n x) (affineField p c B) x = -L (F (P (x - p)))
      rw [← affineConormal_apply, ← hnp]
      change Q (n x) = -(-Q) (E (P (n x)))
      conv_lhs => rw [hdecomp', map_sub, map_smul, hzero, smul_zero, sub_zero]
      simp
    · intro j hj x hx
      calc
        _ ≤ ‖L‖ * (a ^ j * ‖iteratedFDeriv ℝ j F (P (x - p))‖) := by
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (chartCompose hF L P hP p x j) (by positivity)
        _ ≤ R * ‖B‖ * (K * a) := mul_le_mul hL' (hJ j hj _ (hnear x hx)) (by positivity) (by positivity)
        _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hM (norm_nonneg B)) ha.le]
private theorem affineSmooth (p : Point d) (c : Value m) (B : Point d →L[ℝ] Value m) :
    ContDiff ℝ ∞ (affineField p c B) :=
  contDiff_const.add (B.contDiff.comp (contDiff_id.sub contDiff_const))
private theorem subtractAffinePatch {D : Set (Point d)} {n : Point d → Point d}
    {p : Point d} {b a : ℝ} {H : Tensor d m} {f c : Value m}
    {v g : Field d m} {B : Point d →L[ℝ] Value m} {bc : BoundaryCondition}
    (hab : a ≤ b) (hv : ConstantPatch bc D n p b (fun _ => H) f v)
    (hg : HasBoundaryCondition bc (frontier D ∩ Metric.ball p a) n (fun _ => H)
      (affineField p c B) (-g)) :
    let w := v - affineField p c B
    SmoothNear (closure (lipCap D p a)) w ∧
      EqOn (ellipticOp (fun _ => H) w) (fun _ => f) (lipCap D p a) ∧
      HasBoundaryCondition bc (frontier D ∩ Metric.ball p a) n (fun _ => H) w g := by
  intro w
  obtain ⟨⟨U, hU, hsub, hvs⟩, hvF, hvG⟩ := hv
  have hsmall : lipCap D p a ⊆ lipCap D p b :=
    inter_subset_inter_right _ (Metric.ball_subset_ball hab)
  let q (i : Fin d) : Value m := vec fun α => ∑ j, ∑ β, H i j α β * B (basis j) β
  have hflux (i : Fin d) (x : Point d) (hx : x ∈ U) :
      flux (fun _ => H) w i x = flux (fun _ => H) v i x - q i := by
    have hd := (hvs.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    ext α
    change (∑ j, ∑ β, H i j α β * fderiv ℝ w x (basis j) β) =
      (∑ j, ∑ β, H i j α β * fderiv ℝ v x (basis j) β) - ∑ j, ∑ β, H i j α β * B (basis j) β
    have hw : fderiv ℝ w x = fderiv ℝ v x - B :=
      (hd.hasFDerivAt.sub (affineField_deriv p c B x)).fderiv
    simp only [hw, sub_apply, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]
  refine ⟨⟨U, hU, (closure_mono hsmall).trans hsub,
    hvs.sub (affineSmooth p c B).contDiffOn⟩, ?_, ?_⟩
  · intro x hx
    have hxU := hsub (subset_closure (hsmall hx))
    rw [← hvF (hsmall hx)]
    unfold ellipticOp
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hlocal : flux (fun _ => H) w i =ᶠ[𝓝 x] fun y => flux (fun _ => H) v i y - q i :=
      Filter.Eventually.mono (hU.mem_nhds hxU) (fun y hy => hflux i y hy)
    rw [derivCoord, hlocal.fderiv_eq, fderiv_sub_const]
    rfl
  · have hside : frontier D ∩ Metric.ball p a ⊆ frontier D ∩ Metric.ball p b :=
      inter_subset_inter_right _ (Metric.ball_subset_ball hab)
    cases bc with
    | dirichlet =>
      intro x hx
      change v x - affineField p c B x = g x
      rw [hvG (hside hx), hg hx]
      simp
    | conormal =>
      intro x hx
      have hxU : x ∈ U := hsub (Metric.isOpen_ball.closure_inter ⟨hx.1.1, (hside hx).2⟩)
      have he : conormal (fun _ => H) (n x) w x =
          conormal (fun _ => H) (n x) v x - affineConormal H B (n x) := by
        unfold conormal affineConormal
        simp only [hflux _ x hxU, smul_sub, Finset.sum_sub_distrib, sum_apply,
          ContinuousLinearMap.smulRight_apply]
        rfl
      rw [he, hvG x (hside hx), affineConormal_apply H p c B (n x) x, hg x hx]
      simp
private theorem taylorAdmissible {D : Set (Point d)} {n : Point d → Point d}
    {p : Point d} {b ρ : ℝ} {H : Tensor d m} {f : Value m} {v : Field d m}
    {bc : BoundaryCondition}
    (hD : IsOpen D) (hb : 0 < b) (hρ : 0 < ρ) (hv : ConstantPatch bc D n p b (fun _ => H) f v)
    (hgraph : p ∈ frontier D → ∃ E h, BoundaryGraph D p (n p) ρ E h) :
    LipAffine bc D n H p (v p) (fderiv ℝ v p) := by
  intro hp
  obtain ⟨E, h, hg⟩ := hgraph hp
  have hx : p ∈ frontier D ∩ Metric.ball p b := ⟨hp, Metric.mem_ball_self hb⟩
  cases bc with
  | conormal =>
    change conormal (fun _ => H) (n p) (fun x => fderiv ℝ v p x) p = 0
    have he : fderiv ℝ (fun x => fderiv ℝ v p x) p = fderiv ℝ v p :=
      (fderiv ℝ v p).fderiv
    have hh := hv.2.2 p hx
    change conormal (fun _ => H) (n p) v p = (0 : Value m) at hh
    simpa only [conormal, flux, derivCoord, he] using hh
  | dirichlet =>
    have hc := hv.2.2 hx
    let γ := fun z => p + E z - h z • n p
    have hγ₀ : γ 0 = p := by simp [γ, hg.2.2.2.1]
    have hγ : HasFDerivAt γ E.toContinuousLinearMap 0 := by
      have hd := (((hg.2.2.1.differentiable (by simp) 0).hasFDerivAt).smul_const (n p))
      rw [hg.2.2.2.2.1, ContinuousLinearMap.zero_smulRight] at hd
      change HasFDerivAt ((fun z => p + E.toContinuousLinearMap z) - fun z => h z • n p) _ _
      simpa only [sub_zero] using (E.toContinuousLinearMap.hasFDerivAt.const_add p).sub hd
    have hfront : ∀ᶠ z in 𝓝 0, γ z ∈ frontier D ∩ Metric.ball p b := by
      have hball := Metric.ball_mem_nhds (0 : Point (d - 1)) hρ
      have hcap := hγ.continuousAt (show Metric.ball p b ∈ 𝓝 (γ 0) by rw [hγ₀]; exact Metric.ball_mem_nhds _ hb)
      filter_upwards [hball, hcap] with z hz hz'
      have hh := abs_lt.mp (hg.2.2.2.2.2.1 z hz)
      exact ⟨(graph_frontier hD hρ hg hz ⟨by linarith, by linarith⟩).2 rfl, hz'⟩
    have hzero : (v ∘ γ) =ᶠ[𝓝 0] (fun _ => (0 : Value m)) :=
      hfront.mono fun z hz => hv.2.2 hz
    obtain ⟨U, hU, hsub, hvs⟩ := hv.1
    have hpU : p ∈ U := hsub (Metric.isOpen_ball.closure_inter ⟨hp.1, hx.2⟩)
    have hd := (hvs.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)
    have hcomp := (show DifferentiableAt ℝ v (γ 0) from hγ₀.symm ▸ hd).hasFDerivAt.comp 0 hγ
    have hfd₀ : fderiv ℝ (fun _ : Point (d - 1) => (0 : Value m)) 0 = 0 :=
      (hasFDerivAt_const (0 : Value m) (0 : Point (d - 1))).fderiv
    have he := hcomp.fderiv.symm.trans (hzero.fderiv_eq.trans hfd₀)
    rw [hγ₀] at he
    refine ⟨hc, fderiv ℝ v p (n p), fun x => ?_⟩
    have hxp := (chartProjection hg).2 (p + x)
    simp only [add_sub_cancel_left, add_sub_assoc, add_right_inj] at hxp
    have htangent := DFunLike.congr_fun he (E.toContinuousLinearMap.adjoint x)
    simp only [ContinuousLinearMap.comp_apply, zero_apply, LinearIsometry.coe_toContinuousLinearMap]
      at htangent
    conv_lhs => rw [hxp, map_sub, map_smul, htangent, zero_sub, neg_smul, neg_neg]
private theorem effectiveEntries {A : Coeff d m} {χ : Corrector d m} {M J : ℝ}
    (hM : 0 ≤ M) (hA : CoefficientBound 0 M A)
    (hχ : IsCorrector A χ) (hj : ∀ k β, CellJetBound 1 J (χ k β)) :
    ∀ i k α β, ‖effective A χ i k α β‖ ≤ d * (m * (M * (1 + J))) := by
  intro i k α β
  let L : Point d →L[ℝ] Value m :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).smulRight (basis β)
  have hd (j : Fin d) (y : Point d) :
      ‖derivCoord j (fun z => affine k β z + χ k β z) y‖ ≤ 1 + J := by
    change ‖fderiv ℝ (fun z => L z + χ k β z) y (basis j)‖ ≤ _
    rw [fderiv_fun_add (L.differentiable y) ((hχ k β).1.differentiable (by simp) y),
      L.fderiv, add_apply]
    have hL : ‖L (basis j)‖ ≤ 1 := by
      change ‖basis j k • basis β‖ ≤ _
      rw [norm_smul, show ‖basis β‖ = 1 by simp [basis], mul_one]
      exact (PiLp.norm_apply_le (p := 2) (basis j) k).trans_eq (by simp [basis])
    exact (norm_add_le _ _).trans (add_le_add hL (hj k β [j] (by simp) y))
  have hc : MeasurableSet (cell d) := by
    have he : cell d = ⋂ i, (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Ico 0 1 := by
      ext x
      simp [cell, EuclideanSpace.proj]
    rw [he]
    exact MeasurableSet.iInter fun i =>
      measurableSet_Ico.preimage (EuclideanSpace.proj i).continuous.measurable
  have hm := (TorusQuotientMeasure.proof d).2
  let : IsProbabilityMeasure (torus d) := ⟨hm⟩
  let K : ℝ := d * (m * (M * (1 + J)))
  change ‖∫ y, flux A (fun z => affine k β z + χ k β z) i y α ∂torus d‖ ≤ K
  have hmass : (torus d).real univ = 1 := by simp [Measure.real, hm]
  conv_rhs => rw [← mul_one K, ← hmass]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [ae_restrict_mem (μ := volume) hc] with y hy
  change ‖∑ j, ∑ γ, A y i j α γ * derivCoord j (fun z => affine k β z + χ k β z) y γ‖ ≤ K
  calc
    _ ≤ ∑ j, ∑ γ, ‖A y i j α γ * derivCoord j (fun z => affine k β z + χ k β z) y γ‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _)
    _ ≤ ∑ _ : Fin d, ∑ _ : Fin m, M * (1 + J) := by
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun γ _ => ?_
      rw [norm_mul]
      exact mul_le_mul (by simpa using hA 0 le_rfl y hy i j α γ)
        ((PiLp.norm_apply_le (p := 2) _ _).trans (hd j y)) (norm_nonneg _) hM
    _ = _ := by simp [K]
private theorem curvature_nonneg {D : Set (Point d)} {p : Point d} {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ lipCurvature D p r := by
  classical
  unfold lipCurvature
  split
  · exact le_rfl
  · exact hr
private theorem dilatedNotHalf {Ω : Domain d} {D : Set (Point d)} {l : ℝ} {z : Point d}
    (hz : D = dilatedDomain Ω l z) : ¬ ∃ ν s, ‖ν‖ = 1 ∧ D = halfSpace ν s := by
  obtain ⟨C, hC⟩ := Ω.bounded.exists_norm_le
  have hDb : ∀ x ∈ D, ‖x‖ ≤ |l| * C + ‖z‖ := by
    rw [hz]
    rintro _ ⟨x, hx, rfl⟩
    refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC x hx) (abs_nonneg _)
  rintro ⟨ν, s, hν, he⟩
  let t := max (max (|l| * C + ‖z‖) (-s)) 0 + 1
  have ht : 0 < t := by dsimp [t]; linarith [le_max_right (max (|l| * C + ‖z‖) (-s)) 0]
  have htC : |l| * C + ‖z‖ < t := by dsimp [t]; linarith [le_max_left (max (|l| * C + ‖z‖) (-s)) 0, le_max_left (|l| * C + ‖z‖) (-s)]
  have hts : -t < s := by dsimp [t]; linarith [le_max_left (max (|l| * C + ‖z‖) (-s)) 0, le_max_right (|l| * C + ‖z‖) (-s)]
  have hx : (-t) • ν ∈ D := by
    rw [he]
    change inner ℝ ((-t) • ν) ν < s
    simpa [real_inner_smul_left, hν] using hts
  have hbad := hDb _ hx
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht, hν, mul_one] at hbad
  exact (not_lt_of_ge hbad) htC
private theorem affineData {Ω : Domain d} (hd : 2 ≤ d) (k : ℕ) (M₀ : ℝ) (hM₀ : 0 ≤ M₀) :
    ∃ κ J : ℝ, 0 < κ ∧ κ ≤ 1 / 4 ∧ 0 ≤ J ∧
    ∀ {D : Set (Point d)} {n : Point d → Point d},
      InDomainClass Ω D n →
      ∀ {H : Tensor d m}, (∀ i j α β, ‖H i j α β‖ ≤ M₀) →
      ∀ {p : Point d} {r : ℝ} {bc : BoundaryCondition} {c : Value m}
        {B : Point d →L[ℝ] Value m},
        LipRadius D r → LipCenter bc D p r → LipAffine bc D n H p c B →
      let a := κ * r
      let W := J * ‖B‖ * lipCurvature D p r
      let G := match bc with | .dirichlet => W * r | .conormal => W
      ∃ g : Field d m, ContDiff ℝ ∞ g ∧
        HasBoundaryCondition bc (frontier D ∩ Metric.ball p a) n (fun _ => H)
          (affineField p c B) (-g) ∧ ScaledDerivBound k a (Metric.ball p a) G g := by
  obtain ⟨ρ, V, hρ, hρ₁, hV, hcharts⟩ := DomainClassCharts.proof Ω hd
  let T := 1 + ∑ j ∈ Finset.range (max 2 (max 1 k + 1) + 1), V j
  have hT : 1 ≤ T := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hV j)
  have hTV (j : ℕ) (hj : j ≤ max 2 (max 1 k + 1)) : V j ≤ T := by
    have he := Finset.single_le_sum (fun j _ => hV j)
      (Finset.mem_range.mpr (show j < max 2 (max 1 k + 1) + 1 by omega))
    dsimp [T]
    linarith
  obtain ⟨K, hK, hJ⟩ := normalSlopeJet (d - 1) k hT
  let R := (d : ℝ) ^ 2 * (m : ℝ) ^ 2 * M₀
  let J := T + R * K
  let κ := ρ / 4
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hκ₁ : κ ≤ 1 / 4 := by dsimp [κ]; linarith
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hJ₀ : 0 ≤ J := by dsimp [J]; positivity
  refine ⟨κ, J, hκ, hκ₁, hJ₀, ?_⟩
  intro D n hClass H hH p r bc c B hr hp hL a W G
  have ha : 0 < a := mul_pos hκ hr.1
  have har : a ≤ r := mul_le_of_le_one_left hr.1.le (by linarith)
  have hG : 0 ≤ G := by
    have hW : 0 ≤ W := mul_nonneg (mul_nonneg hJ₀ (norm_nonneg _)) (curvature_nonneg hr.1.le)
    cases bc <;> [exact mul_nonneg hW hr.1.le; exact hW]
  have zeroData (hb : HasBoundaryCondition bc (frontier D ∩ Metric.ball p a) n (fun _ => H)
      (affineField p c B) 0) :
      ∃ g : Field d m, ContDiff ℝ ∞ g ∧
        HasBoundaryCondition bc (frontier D ∩ Metric.ball p a) n (fun _ => H)
          (affineField p c B) (-g) ∧ ScaledDerivBound k a (Metric.ball p a) G g :=
    ⟨0, contDiff_const, by simpa only [neg_zero] using hb, by intro j _ x _; simpa using hG⟩
  obtain ⟨ho, _, _, _, hn, _⟩ := DomainClassBasic.proof Ω D n hd hClass
  classical
  by_cases hinter : Metric.ball p r ⊆ D
  · apply zeroData
    have hempty : frontier D ∩ Metric.ball p a = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hnD := hx.1.2
      rw [ho.interior_eq] at hnD
      exact hnD (hinter (Metric.ball_subset_ball har hx.2))
    rw [hempty]
    cases bc <;> simp [HasBoundaryCondition, EqOn]
  have hpf : p ∈ frontier D := hp.resolve_right (fun hp => hinter hp.2)
  rcases hClass with ⟨l, hl, z, hz, hnz⟩ | ⟨ν, hν, s, hDs, hns⟩ | hu
  · have hnoFlat := dilatedNotHalf hz
    have hr₁ : r ≤ 1 := hr.2.resolve_right (fun h => h.elim
      (fun h => hinter (by simp [h])) hnoFlat)
    have hcurv : lipCurvature D p r = r := by
      unfold lipCurvature
      split
      · rename_i hh
        exact False.elim (hh.elim hinter hnoFlat)
      · rfl
    have haρ : a ≤ ρ := by dsimp [a, κ]; nlinarith
    have ha₁ : a ≤ 1 := har.trans hr₁
    obtain ⟨E, h, hg, hbound⟩ := hcharts D n (Or.inl ⟨l, hl, z, hz, hnz⟩) p hpf
    have hjet := hJ hg.2.2.1 hg.2.2.2.2.1 ha haρ ha₁
      (fun j hj z hz => (hbound j z hz).trans (hTV _ (hj.trans (le_max_right _ _))))
    obtain ⟨g, hgs, hgb, hge⟩ := graphAffineData ho hρ hg hn
      (fun j hj z hz => (hbound j z hz).trans (hTV _ (by omega)))
      (by linarith : 0 ≤ T) hK.le hR ha haρ ha₁ hjet (affineConormal_norm H B hM₀ hH) hpf bc hL
    refine ⟨g, hgs, hgb, fun j hj x hx => (hge j hj x hx).trans ?_⟩
    dsimp [G, W]
    rw [hcurv]
    cases bc <;> dsimp
    · change J * ‖B‖ * a ^ 2 ≤ J * ‖B‖ * r * r
      calc
        _ ≤ J * ‖B‖ * r ^ 2 := by gcongr
        _ = _ := by ring
    · change J * ‖B‖ * a ≤ J * ‖B‖ * r
      gcongr
  · apply zeroData
    have hnormal : n p = ν := hns hpf
    have hlevel (x : Point d) (hx : x ∈ frontier D) : inner ℝ x ν = s := by
      rw [hDs] at hx
      exact frontier_lt_subset_eq (continuous_id.inner continuous_const) continuous_const hx
    cases bc with
    | dirichlet =>
      obtain ⟨hc, b, hb⟩ := hL hpf
      intro x hx
      change c + B (x - p) = 0
      rw [hc, hb, hnormal, inner_sub_left, hlevel x hx.1, hlevel p hpf, sub_self, zero_smul, add_zero]
    | conormal =>
      intro x hx
      change conormal (fun _ => H) (n x) (affineField p c B) x = (0 : Value m)
      rw [← affineConormal_apply, hns hx.1, ← hnormal, affineConormal_apply H 0 0]
      have hh := hL hpf
      change conormal (fun _ => H) (n p) (fun x => B x) p = 0 at hh
      rwa [affineField_zero]
  · exact False.elim (hinter (by simp [hu]))
private def bcWeight (bc : BoundaryCondition) (a G : ℝ) : ℝ :=
  match bc with | .dirichlet => G | .conormal => a * G
private theorem constantBound {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] (v₁ : F₁) (a : ℝ) (S : Set (Point d)) (k : ℕ) :
      ScaledDerivBound k a S ‖v₁‖ (fun _ => v₁) := by
  intro j _ x _
  cases j <;> simp [iteratedFDeriv_succ_const]
private theorem constantTensorLocal (hlocal : LocalSmoothEstimate.Stmt)
    (Ω : Domain d) (hd : 2 ≤ d) (ell M : ℝ) (hell : 0 < ell) (hM : 0 ≤ M) :
    ∃ L > 0, ∀ {D : Set (Point d)} {n : Point d → Point d} {p : Point d}
      {H : Tensor d m} {f c : Value m} {v g : Field d m} {B : Point d →L[ℝ] Value m}
      {bc : BoundaryCondition} {a b G : ℝ}, InDomainClass Ω D n → p ∈ closure D →
      0 < a → a ≤ b → (a ≤ 2 ∨ D = univ ∨ ∃ ν q, ‖ν‖ = 1 ∧ D = halfSpace ν q) →
      Elliptic ell (fun _ => H) → (∀ i j α β, ‖H i j α β‖ ≤ M) → 0 ≤ G →
      ConstantPatch bc D n p b (fun _ => H) f v → ContDiff ℝ ∞ g →
      HasBoundaryCondition bc (frontier D ∩ Metric.ball p a) n (fun _ => H) (affineField p c B) (-g) →
      ScaledDerivBound (2 + d + 5) a (Metric.ball p a) G g →
      let w := v - affineField p c B
      SmoothNear (closure (lipCap D p a)) w ∧
        ScaledDerivBound 2 a (closure D ∩ Metric.ball p (a / 2))
          (L * (a ^ (-(d : ℝ) / 2) * normLp 2 (volume.restrict (lipCap D p a)) w +
            a ^ 2 * ‖f‖ + bcWeight bc a G)) w := by
  obtain ⟨L, hL, hlocal⟩ := hlocal (m := m) Ω 2 hd ell M hell hM
  refine ⟨L, hL, ?_⟩
  intro D n p H f c v g B bc a b G hD hpc ha hab hR hEll hentries hG hv hgs hgl hgj w
  obtain ⟨hws, hwf, hwg⟩ := subtractAffinePatch hab hv hgl
  refine ⟨hws, ?_⟩
  have hcoeff : ScaledCoeffBound (2 + d + 5) a (closure D ∩ Metric.ball p a) M (fun _ => H) :=
    fun i j γ β l hl x hx => (constantBound (H i j γ β) a _ _ l hl x hx).trans (hentries ..)
  have hnear : SmoothCoeffNear (closure D ∩ Metric.ball p a) (fun _ => H) :=
    fun _ _ _ _ => ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
  have hf : SmoothPatch D p a (fun _ => f) := ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
  have hg : SmoothPatch D p a g := ⟨univ, isOpen_univ, subset_univ _, hgs.contDiffOn⟩
  have hjet : ScaledDerivBound (2 + d + 5) a (closure D ∩ Metric.ball p a) G g :=
    fun l hl x hx => hgj l hl x hx.2
  unfold bcWeight
  as_aux_lemma =>
    exact (hlocal D n hD bc p a (fun _ => H) (fun _ => f) g w ‖f‖ G
      hpc ha hR hEll (norm_nonneg _) hG hnear hcoeff hws hf hg (constantBound f a _ _) hjet hwf hwg).2
private theorem homogenizedDecay (hlocal : LocalSmoothEstimate.Stmt)
    (Ω : Domain d) (hd : 2 ≤ d) (ell M κ V : ℝ)
    (hell : 0 < ell) (hM : 0 ≤ M) (hκ : 0 < κ) (hκ₁ : κ ≤ 1 / 4) (hV : 0 ≤ V) :
    ∃ L > 0, ∀ {D : Set (Point d)} {n : Point d → Point d} {p : Point d}
      {H : Tensor d m} {f c : Value m} {v g : Field d m} {B : Point d →L[ℝ] Value m}
      {bc : BoundaryCondition} {r θ U₀ W : ℝ},
      InDomainClass Ω D n → p ∈ closure D → LipRadius D r →
      0 < θ → θ ≤ κ / 4 → 0 ≤ U₀ → 0 ≤ W →
      Elliptic ell (fun _ => H) → (∀ i j α β, ‖H i j α β‖ ≤ M) →
      ConstantPatch bc D n p (r / 4) (fun _ => H) f v →
      let a := κ * r
      let b := θ * r
      let G := match bc with | .dirichlet => W * r | .conormal => W
      ContDiff ℝ ∞ g →
      HasBoundaryCondition bc (frontier D ∩ Metric.ball p a) n (fun _ => H) (affineField p c B) (-g) →
      ScaledDerivBound (2 + d + 5) a (Metric.ball p a) G g →
      volume (lipCap D p b) ≤ ENNReal.ofReal (V * b ^ d) →
      MemLp (affineField p (v p) (fderiv ℝ v p)) 2 (volume.restrict (lipCap D p b)) →
      normLp 2 (volume.restrict (lipCap D p a)) (v - affineField p c B) ≤
        r ^ (1 + (d : ℝ) / 2) * U₀ →
      b ^ (-(1 + (d : ℝ) / 2)) * normLp 2 (volume.restrict (lipCap D p b))
        (v - affineField p (v p) (fderiv ℝ v p)) ≤
        θ * (V ^ (1 / 2 : ℝ) * κ⁻¹ ^ 2 * L * max 1 (κ ^ (-((d : ℝ) / 2)))) * (U₀ + r * ‖f‖ + W) := by
  obtain ⟨L, hL, hlocal⟩ := constantTensorLocal (m := m) hlocal Ω hd ell M hell hM
  refine ⟨L, hL, ?_⟩
  intro D n p H f c v g B bc r θ U₀ W hD hpc hr hθ hθκ hU₀ hW hEll hentries hv a b G
    hgs hgl hgj hvol hlv hwN
  have hrpos := hr.1
  let α : ℝ := (d : ℝ) / 2
  let σ := 1 + α
  let Q := V ^ (1 / 2 : ℝ) * κ⁻¹ ^ 2 * L * max 1 (κ ^ (-α))
  let F := r * ‖f‖
  let N := fun (z : ℝ) (w : Field d m) => normLp 2 (volume.restrict (lipCap D p z)) w
  let w := v - affineField p c B
  have hF : 0 ≤ F := mul_nonneg hr.1.le (norm_nonneg f)
  have ha : 0 < a := mul_pos hκ hrpos
  have hb : 0 < b := mul_pos hθ hrpos
  have ha₄ : a ≤ r / 4 := by dsimp [a]; nlinarith only [mul_le_mul_of_nonneg_right hκ₁ hrpos.le]
  have har : a ≤ r := ha₄.trans (by linarith)
  have hba : b ≤ a / 2 := by
    dsimp [a, b]
    linarith only [mul_le_mul_of_nonneg_right hθκ hrpos.le, mul_nonneg hκ.le hrpos.le]
  have hd₀ := DomainClassBasic.proof Ω D n hd hD
  have ho := hd₀.1
  have hconv := hd₀.2.2.1
  have hG : 0 ≤ G := by cases bc; exact mul_nonneg hW hrpos.le; exact hW
  obtain ⟨hws, hder⟩ := hlocal hD hpc ha ha₄
    (hr.2.imp_left fun h => har.trans (h.trans (by norm_num))) hEll hentries hG hv hgs hgl hgj
  have hapow : a ^ (-α) * r ^ σ = κ ^ (-α) * r := by
    dsimp [a]
    rw [Real.mul_rpow hκ.le hr.1.le, mul_assoc, ← Real.rpow_add hr.1,
      show -α + σ = 1 by dsimp [σ]; ring, Real.rpow_one]
  have hdataSize : bcWeight bc a G ≤ r * W := by
    unfold bcWeight
    cases bc with
    | dirichlet => exact (mul_comm _ _).le
    | conormal => exact mul_le_mul_of_nonneg_right har hW
  let Z := U₀ + F + W
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hlocsize : a ^ (-α) * N a w + a ^ 2 * ‖f‖ +
      bcWeight bc a G ≤ r * (max 1 (κ ^ (-α)) * Z) := by
    as_aux_lemma =>
      have hh : a ^ (-α) * N a w ≤ r * (κ ^ (-α) * U₀) := by
        refine (mul_le_mul_of_nonneg_left hwN (by positivity)).trans_eq ?_
        rw [← mul_assoc, hapow]; ring
      have hf' : a ^ 2 * ‖f‖ ≤ r * F := by
        dsimp [F]
        rw [← mul_assoc, ← pow_two]
        gcongr
      refine (add_le_add (add_le_add hh hf') hdataSize).trans ?_
      have hmax := le_max_left (1 : ℝ) (κ ^ (-α))
      have hmax' := le_max_right (1 : ℝ) (κ ^ (-α))
      dsimp [Z]
      nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmax' hU₀) hr.1.le,
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmax hF) hr.1.le,
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmax hW) hr.1.le]
  let Bv := fderiv ℝ v p
  let lv := affineField p (v p) Bv
  have hsmall : b ≤ r / 4 := (hba.trans (by linarith)).trans ha₄
  have hvp : DifferentiableAt ℝ v p := by
    obtain ⟨U, hU, hsub, hvs⟩ := hv.1
    have hpU := hsub (Metric.isOpen_ball.closure_inter ⟨hpc, Metric.mem_ball_self (by linarith)⟩)
    exact (hvs.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)
  have hHess (y : Point d) (hy : y ∈ closure D ∩ Metric.ball p b) :
      ‖iteratedFDeriv ℝ 2 w y‖ ≤ a⁻¹ ^ 2 * (L * (r * (max 1 (κ ^ (-α)) * Z))) := by
    have hbound := hder 2 (by norm_num) y ⟨hy.1, Metric.ball_subset_ball hba hy.2⟩
    rw [neg_div] at hbound
    have hh := hbound.trans (mul_le_mul_of_nonneg_left hlocsize hL.le)
    have hh' := (le_div_iff₀ (pow_pos ha 2)).2
      (show ‖iteratedFDeriv ℝ 2 w y‖ * a ^ 2 ≤ _ by simpa only [mul_comm] using hh)
    simpa [div_eq_mul_inv, inv_pow, mul_comm] using hh'
  change b ^ (-σ) * N b (v-lv) ≤ θ * Q * Z
  have hh := taylorCapNorm ho hconv hpc hb hV (by positivity) hvol hvp
    (by
      obtain ⟨U, ho, hs, hU⟩ := hws
      exact ⟨U, ho, (closure_mono (inter_subset_inter_right _ (Metric.ball_subset_ball
        (hba.trans (by linarith))))).trans hs, hU⟩)
    ((capMemLp ho hv.1 |>.mono_measure
      (Measure.restrict_mono (inter_subset_inter_right _ (Metric.ball_subset_ball hsmall)) le_rfl)).sub hlv) hHess
  refine hh.trans_eq ?_
  dsimp [Q, a, b]
  field_simp
/-- Excess decay and slope increment for the tangent-plane constraints of PROOF §2.3.
The comparison and local regularity inputs implement SLN L9719–9762 and L9803–9827. -/
public theorem LipExcessStep.of_inputs (hcomparison : LipOneStep.Stmt)
    (hlocal : LocalSmoothEstimate.Stmt) :
    LipExcessStep.Stmt := by
  intro d Ω hd m ell M hell hM
  let α : ℝ := (d : ℝ) / 2
  let σ : ℝ := 1 + α
  let k := 2 + d + 5
  obtain ⟨V₁, hV₁, V, hV, hvol⟩ := DomainCapVolume.proof Ω hd
  obtain ⟨A₀, hA₀, haf⟩ := LipAffineNorm.proof Ω hd
  obtain ⟨C₁, hC₁, cmp⟩ := hcomparison Ω hd m ell M hell hM
  obtain ⟨J₀, hJ₀, hcell⟩ := CellCorrectorBounds.proof d m 1 ell M hell hM
  obtain ⟨K, hK, henergy⟩ := CellHomogenizedEnergy.proof d m ell M hell hM
  let ell₀ := min ell K⁻¹
  have hell₀ : 0 < ell₀ := lt_min hell (inv_pos.mpr hK)
  let M₀ := (d : ℝ) * (m * (M * (1 + J₀)))
  have hM₀ : 0 ≤ M₀ := by dsimp [M₀]; positivity
  obtain ⟨κ, J, hκ, hκ₁, hJ, hdata⟩ := affineData (m := m) (Ω := Ω) hd k M₀ hM₀
  obtain ⟨L, hL, hdecay⟩ := homogenizedDecay (m := m) hlocal Ω hd ell₀ M₀ κ V hell₀ hM₀ hκ hκ₁ hV.le
  obtain ⟨ρ, _, hρ, _, _, hcharts⟩ := DomainClassCharts.proof Ω hd
  let V₀ := V ^ (1 / 2 : ℝ)
  let Q := V₀ * κ⁻¹ ^ 2 * L * max 1 (κ ^ (-α))
  have hQ : 0 < Q := mul_pos (by dsimp [V₀]; positivity) (zero_lt_one.trans_le (le_max_left ..))
  let θ := min (κ / 4) (min (1 / 32) (1 / (2 * Q)))
  have hθ : 0 < θ := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hθκ : θ ≤ κ / 4 := min_le_left ..
  have hθ₁ : θ < 1 / 16 := (min_le_right ..).trans_lt
    ((min_le_left ..).trans_lt (by norm_num))
  have hθQ : θ * Q ≤ 1 / 2 := by
    apply (le_div_iff₀ hQ).1
    rw [show (1 / 2) / Q = 1 / (2 * Q) by ring]
    exact (min_le_right ..).trans (min_le_right ..)
  let T := θ ^ (-σ) + θ * Q
  let K₁ := C₁ * (1 + V₀)
  let C := 1 + 2 * A₀ * θ ^ (-σ) + T * K₁ + θ * Q * (1 + J)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁, V₀]; positivity
  refine ⟨θ, C, hθ, hθ₁, by dsimp [C]; positivity, ?_⟩
  intro A hA hAs hAb χ χstar H hH D n hD bc p r ε f u hr hp hε hεr hu c c' B B' hfit hfit' hmin hmin'
  let a := κ * r
  let b := θ * r
  let X := lipExcess D p r u c B
  let Y := lipExcess D p b u c' B'
  let s := Real.sqrt (ε / r)
  let F := r * ‖f‖
  let δ := lipCurvature D p r
  let μ := fun z : ℝ => volume.restrict (lipCap D p z)
  let N := fun (z : ℝ) (w : Field d m) => normLp 2 (μ z) w
  let l := affineField p c B
  let l' := affineField p c' B'
  have ha : 0 < a := mul_pos hκ hr.1
  have hb : 0 < b := mul_pos hθ hr.1
  have ha₄ : a ≤ r / 4 := by dsimp [a]; nlinarith only [mul_le_mul_of_nonneg_right hκ₁ hr.1.le]
  have har : a ≤ r := ha₄.trans (by linarith [hr.1])
  have hba : b ≤ a / 2 := by
    dsimp [a, b]
    linarith [mul_le_mul_of_nonneg_right hθκ hr.1.le, mul_nonneg hκ.le hr.1.le]
  have hbr : b ≤ r := (hba.trans (by linarith)).trans har
  have hpc : p ∈ closure D := hp.elim (fun h => h.1)
    (fun h => subset_closure (h.2 (Metric.mem_ball_self hr.1)))
  have ho := (DomainClassBasic.proof Ω D n hd hD).1
  have hR (z : ℝ) (hz : z ≤ r) : z ≤ 2 ∨ D = univ ∨ ∃ ν q, ‖ν‖ = 1 ∧ D = halfSpace ν q :=
    hr.2.imp_left (fun h => hz.trans (h.trans (by norm_num)))
  have hvol' (z : ℝ) (hz : 0 < z) (hzr : z ≤ r) : volume (lipCap D p z) ≤ ENNReal.ofReal (V * z ^ d) :=
    (hvol D n hD p hpc z hz (hR z hzr)).2
  have hμ (z z' : ℝ) (h : z ≤ z') : μ z ≤ μ z' :=
    Measure.restrict_mono (inter_subset_inter_right _ (Metric.ball_subset_ball h)) le_rfl
  have hsum (z : ℝ) (w₁ w₂ : Field d m) (hw₁ : MemLp w₁ 2 (μ z)) :
      N z (w₁ + w₂) ≤ N z w₁ + N z w₂ := by
    simpa [N, normLp, exponent] using lpNorm_add_le hw₁ (by norm_num) (g := w₂)
  have hsub (z : ℝ) (w₁ w₂ : Field d m) (hw₁ : MemLp w₁ 2 (μ z)) :
      N z (w₁ - w₂) ≤ N z w₁ + N z w₂ := by
    simpa [N, normLp, exponent] using lpNorm_sub_le hw₁ (by norm_num) (g := w₂)
  have hpowX : r ^ σ * X = N r (u - l) := by
    change r ^ σ * (r ^ (-1 - (d : ℝ) / 2) * N r (u - l)) = _
    rw [show (-1 - (d : ℝ) / 2) = -σ by dsimp [σ, α]; ring, ← mul_assoc, ← Real.rpow_add hr.1, add_neg_cancel, Real.rpow_zero, one_mul]
  have hX : 0 ≤ X := mul_nonneg (Real.rpow_nonneg hr.1.le _) lpNorm_nonneg
  have hδ : 0 ≤ δ := curvature_nonneg hr.1.le
  have hs₁ : s ≤ 1 := Real.sqrt_le_one.mpr ((div_le_iff₀ hr.1).2 (by linarith))
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hF : 0 ≤ F := mul_nonneg hr.1.le (norm_nonneg f)
  have hcr : bc = .dirichlet → c = 0 := by
    intro hbc
    subst bc
    exact (hfit (hp.resolve_right (by rintro ⟨h, _⟩; cases h))).1
  obtain ⟨v, hv, _, huv⟩ := cmp A hA hAs hAb χ χstar H hH D n hD bc p r ε f u hr hp hε hεr hu c hcr
  have huvL : MemLp (u - v) 2 (μ (r / 4)) := by simpa [μ, exponent] using huv.1
  obtain ⟨hul, _⟩ := haf D n hD p r hpc hr c B
  have hum := capMemLp ho hu.1
  have hlu : MemLp (u - l) 2 (μ r) := hum.sub hul
  let D₀ := C₁ * s * (X + V₀ * ‖B‖ + F)
  have hV₀ : 0 ≤ V₀ := Real.rpow_nonneg hV.le _
  have hD₀ : 0 ≤ D₀ := mul_nonneg (mul_nonneg hC₁.le hs)
    (add_nonneg (add_nonneg hX (mul_nonneg hV₀ (norm_nonneg B))) hF)
  have hBnorm : N r (fun x => B (x - p)) ≤ V₀ * r ^ σ * ‖B‖ := by
    obtain ⟨hbl, _⟩ := haf D n hD p r hpc hr 0 B
    have hh := capPointwiseNorm ho hV.le (mul_nonneg hr.1.le (norm_nonneg B)) hr.1.le
      (hvol' r hr.1 le_rfl) (by simpa using hbl : MemLp (fun x => B (x - p)) 2 (μ r))
      (fun x hx => by
        rw [mul_comm]
        exact B.le_opNorm_of_le (by simpa only [Metric.mem_ball, dist_eq_norm] using hx.2.le))
    rw [show V₀ * r ^ σ * ‖B‖ = V₀ * r ^ α * (r * ‖B‖) by
      dsimp [σ]; rw [Real.rpow_add hr.1, Real.rpow_one]; ring]
    exact hh
  have hcmp : N (r / 4) (u - v) ≤ r ^ σ * D₀ := by
    as_aux_lemma =>
      have he : (fun x => u x - c) = (u - l) + fun x => B (x - p) := by
        funext x; change _ = u x - (c + B (x - p)) + B (x - p); abel
      have hh := (hsum r (u-l) (fun x => B (x - p)) hlu).trans
        (add_le_add_right hBnorm (N r (u-l)))
      rw [← he, ← hpowX] at hh
      have he' : r ^ (2 + (d : ℝ) / 2) * ‖f‖ = r ^ σ * F := by
        rw [show (2 + (d : ℝ) / 2) = σ + 1 by dsimp [σ, α]; ring,
          Real.rpow_add hr.1, Real.rpow_one]; ring
      refine huv.2.trans ?_
      change C₁ * s * (N r (fun x => u x - c) + _) ≤ _
      rw [he']
      refine (mul_le_mul_of_nonneg_left (add_le_add_left hh _) (by positivity)).trans_eq ?_
      dsimp [D₀]
      ring
  let w := v - l
  have hwN : N a w ≤ r ^ σ * (X + D₀) := by
    have he : w = (u - l) - (u - v) := by
      funext x; change v x - l x = u x - l x - (u x - v x); abel
    rw [he]
    refine (hsub a _ _ (hlu.mono_measure (hμ a r har))).trans ?_
    calc
      _ ≤ N r (u - l) + r ^ σ * D₀ := add_le_add (capNormRestrict har hlu)
        ((capNormRestrict ha₄ huvL).trans hcmp)
      _ = _ := by rw [← hpowX, mul_add]
  have hAb₀ : CoefficientBound 0 M A := fun j hj => hAb j (by omega)
  have hHid := hH.2.2.2.2.2.2.1
  have hentries : ∀ i j γ β, ‖H i j γ β‖ ≤ M₀ := by
    rw [hHid]
    exact effectiveEntries hM hAb₀ hH.1 (hcell A χ hA hAs (fun j hj => hAb j (by omega)) hH.1)
  have hEll : Elliptic ell₀ (fun _ => H) := by
    refine ⟨hell₀, fun y ξ => ?_⟩
    have hh := henergy A χ hA hAs hAb₀ hH.1 y ξ
    rw [← hHid] at hh
    have hξ : 0 ≤ gradientNormSq ξ := by unfold gradientNormSq; positivity
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left ..) hξ).trans hh.1,
      hh.2.trans (mul_le_mul_of_nonneg_right
        (le_inv_of_le_inv₀ hell₀ (min_le_right ..)) hξ)⟩
  let W := J * ‖B‖ * δ
  let Bv := fderiv ℝ v p
  let lv := affineField p (v p) Bv
  have hfitv : LipAffine bc D n H p (v p) Bv :=
    taylorAdmissible ho (by linarith [hr.1]) hρ hv (fun hp => by
      obtain ⟨E, h, hh, _⟩ := hcharts D n hD p hp
      exact ⟨E, h, hh⟩)
  obtain ⟨hlv, _⟩ := haf D n hD p b hpc ⟨hb, hr.2.imp_left (fun h => hbr.trans h)⟩ (v p) Bv
  have hsmall : b ≤ r / 4 := (hba.trans (by linarith)).trans ha₄
  obtain ⟨g, hgs, hgl, hgj⟩ := hdata hD hentries hr hp hfit
  let Z := X + D₀ + F + W
  have hvbound : b ^ (-σ) * N b (v-lv) ≤ θ * Q * Z := by
    exact hdecay (θ := θ) (U₀ := X + D₀) (W := W) hD hpc hr hθ hθκ
      (add_nonneg hX hD₀) (by dsimp [W]; positivity) hEll hentries hv
      hgs hgl hgj (hvol' b hb hbr) hlv hwN
  have hratio : b ^ (-σ) * r ^ σ = θ ^ (-σ) := by
    dsimp [b]
    rw [Real.mul_rpow hθ.le hr.1.le, mul_assoc, ← Real.rpow_add hr.1, neg_add_cancel,
      Real.rpow_zero, mul_one]
  have hY : Y ≤ θ ^ (-σ) * D₀ + θ * Q * Z := by
    as_aux_lemma =>
      have hminv : Y ≤ b ^ (-σ) * N b (u-lv) := by
        have h := hmin' (v p) Bv hfitv
        change Y ≤ b ^ (-1 - (d : ℝ) / 2) * N b (u-lv) at h
        rw [show (-1 - (d : ℝ) / 2) = -σ by dsimp [σ, α]; ring] at h
        exact h
      refine hminv.trans ?_
      have he : u - lv = (u-v) + (v-lv) := by funext x; change _ = u x - v x + (v x - lv x); simp
      rw [he]
      refine (mul_le_mul_of_nonneg_left (hsum b _ _ (huvL.mono_measure (hμ b _ hsmall))) (by positivity)).trans ?_
      rw [mul_add]
      apply add_le_add _ hvbound
      exact (mul_le_mul_of_nonneg_left ((capNormRestrict hsmall huvL).trans hcmp)
        (by positivity)).trans_eq (by rw [← mul_assoc, hratio])
  have hDlarge : D₀ ≤ K₁ * (s * (X + ‖B‖) + F) := by
    dsimp [K₁, D₀]
    nlinarith only [mul_nonneg (mul_nonneg hC₁.le hs) (mul_nonneg hV₀ hX),
      mul_nonneg (mul_nonneg hC₁.le hs) (norm_nonneg B),
      mul_nonneg (mul_nonneg hC₁.le (sub_nonneg.mpr hs₁)) hF,
      mul_nonneg (mul_nonneg hC₁.le hV₀) hF]
  refine ⟨?_, ?_⟩
  · rw [mul_assoc C r ‖f‖]
    change Y ≤ X / 2 + C * (s + δ) * (X + ‖B‖) + C * F
    apply combineErrors hX (norm_nonneg B) hδ hs hF (Real.rpow_nonneg hθ.le (-σ))
      (mul_nonneg hθ.le hQ.le) hJ hK₁ hθQ hDlarge hY
    dsimp [C, T]
    linarith only [mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hA₀.le) (Real.rpow_nonneg hθ.le (-σ))]
  · have hR' : LipRadius D b := ⟨hb, hr.2.imp_left (fun h => hbr.trans h)⟩
    have hYmin : N b (u-l') ≤ N b (u-l) := by
      have hh := hmin' c B hfit
      change b ^ (-1 - (d : ℝ) / 2) * N b (u-l') ≤ b ^ (-1 - (d : ℝ) / 2) * N b (u-l) at hh
      exact le_of_mul_le_mul_left hh (Real.rpow_pos_of_pos hb _)
    have hdiff : affineField p (c' - c) (B' - B) = (u-l) - (u-l') := by
      funext x; change c' - c + (B' (x-p) - B (x-p)) = u x - (c + B (x-p)) - (u x - (c' + B' (x-p))); abel
    have hnorm : N b (affineField p (c'-c) (B'-B)) ≤ 2 * (r ^ σ * X) := by
      rw [hdiff]
      exact (hsub b _ _ (hlu.mono_measure (hμ b _ hbr))).trans
        (by linarith [hYmin, capNormRestrict hbr hlu, hpowX])
    have hh := (haf D n hD p b hpc hR' (c'-c) (B'-B)).2
    rw [neg_div] at hh
    change ‖c' - c‖ + b * ‖B' - B‖ ≤ A₀ * b ^ (-α) * N b (affineField p (c'-c) (B'-B)) at hh
    have hmult : b * (2 * A₀ * θ ^ (-σ) * X) =
        A₀ * b ^ (-α) * (2 * (r ^ σ * X)) := by
      have he : b * b ^ (-σ) = b ^ (-α) := by
        calc
          _ = b ^ (1 + (-σ)) := by rw [Real.rpow_add hb, Real.rpow_one]
          _ = _ := by congr 1; dsimp [σ]; ring
      rw [← hratio, ← he]; ring
    have hbinc : ‖B' - B‖ ≤ 2 * A₀ * θ ^ (-σ) * X := by
      apply le_of_mul_le_mul_left _ hb
      rw [hmult]
      exact (le_add_of_nonneg_left (norm_nonneg _)).trans
        (hh.trans (mul_le_mul_of_nonneg_left hnorm (by positivity)))
    have hC' : 2 * A₀ * θ ^ (-σ) ≤ C := by
      dsimp [C]; linarith [mul_nonneg hT hK₁, mul_nonneg (mul_nonneg hθ.le hQ.le) (by positivity : 0 ≤ 1+J)]
    have htri : ‖B'‖ ≤ ‖B‖ + ‖B' - B‖ := by
      simpa [sub_add_cancel, add_comm] using norm_add_le (B'-B) B
    exact htri.trans (add_le_add_right (hbinc.trans (mul_le_mul_of_nonneg_right hC' hX)) _)
/-- Centered oscillation at every radius above the microscopic scale, SLN L9923–9943. -/
public theorem LipCenteredOscillation.of_inputs (hcomparison : LipOneStep.Stmt)
    (hlocal : LocalSmoothEstimate.Stmt) : LipCenteredOscillation.Stmt :=
  LipCenteredOscillation.from_step (LipExcessStep.of_inputs hcomparison hlocal) CellHasCells.proof
end BoundaryLayers
