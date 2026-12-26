/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Rate.BoundaryAverage
import BoundaryLayers.Proofs.Cell.CellColumns.Main
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.Effective.Main
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Geometry.Manifold.PartitionOfUnity
import BoundaryLayers.Proofs.Lift.Reconstruction.Reconstruction
import BoundaryLayers.Proofs.Rate.PatchGeometry.RatePatchReturn
import BoundaryLayers.Proofs.Rate.PatchGeometry.RatePatchFreeze
import BoundaryLayers.Proofs.Rate.PatchGeometry.RatePatchMean
import BoundaryLayers.Proofs.Rate.PatchGeometry.RatePatchCompare
import BoundaryLayers.Proofs.Rate.PatchAveraging.RatePatchAverage
import BoundaryLayers.Proofs.Rate.PatchAveraging.RateMeanIdentification
import BoundaryLayers.Proofs.Rate.PatchAveraging.RatePatchSum
public import BoundaryLayers.Statements.Rate.PatchTests
import BoundaryLayers.Proofs.Dio.TangentGraphQuadrature.GraphReplacement
import BoundaryLayers.Proofs.Dio.CertificateAndArithmeticTail.NormalArithmetic
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
public import BoundaryLayers.Statements.Rate.Problems
public import BoundaryLayers.Statements.Lift.Solve
public import BoundaryLayers.Statements.Lift.Physical
public import BoundaryLayers.Statements.Bdry.Comparison
import Mathlib.Analysis.Calculus.ContDiff.Bounds

import BoundaryLayers.Proofs.Rate.AverageDirichlet.LocalEstimates

/-! Whole-boundary Dirichlet averaging, AKMP L1489–1516 and L1566–1675. -/

open MeasureTheory Set Filter Function
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

noncomputable section

namespace BoundaryLayers
open RateAverageDirichlet

private theorem microContinuous {d m : ℕ} {Ω : Domain d} {A : Coeff d m} {ε : ℝ}
    {H : Tensor d m} {χ U : Corrector d m} {g : BoundaryInput d (Fin m)}
    (hA : SmoothCoefficients A) (hg : SmoothDatum g)
    (hU : IsBdryCorrector Ω .dirichlet (adjoint A) H χ ε U) (β : Fin m) :
    ContinuousOn (fun x => inner ℝ (diagonalDatum g ε x)
      (bdryNormalFactor (oscillating (adjoint A) ε) U (Ω.normal x) β x)) (boundary Ω) := by
  intro x hx
  have hn := smoothNear_at Ω.smoothNormal hx
  have hU' (i : Fin d) := smoothNear_at (hU i β).1 (frontier_subset_closure hx)
  have hθ : ContDiff ℝ ∞ (fun y : Point d => ε⁻¹ • y) := contDiff_id.const_smul _
  have hv (i j : Fin d) : ContDiffAt ℝ ∞ (derivCoord j (U i β)) x :=
    ((hU' i).fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiffAt_const
  have hfactor : ContDiffAt ℝ ∞
      (fun y => bdryNormalFactor (oscillating (adjoint A) ε) U (Ω.normal y) β y) x := by
    apply ContDiffAt.sum
    intro i _
    refine ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp x hn).smul ?_
    apply ContDiffAt.sum
    intro j _
    refine ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp x hn).smul ?_
    apply contDiffAt_euclidean.mpr
    intro γ
    change ContDiffAt ℝ ∞ (fun y => ∑ l, ∑ b, A (ε⁻¹ • y) l j b γ * derivCoord l (U i β) y b) x
    exact ContDiffAt.sum fun l _ => ContDiffAt.sum fun b _ =>
      (((hA.2 l j b γ).comp hθ).contDiffAt).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) b).contDiff.contDiffAt.comp x (hv i l))
  exact ((hg.1.continuous.comp (continuous_id.prodMk hθ.continuous)).continuousAt.inner
    hfactor.continuousAt).continuousWithinAt

private theorem microError {d m k : ℕ} {ε a D Q Cc L B : ℝ}
    {s t : Point d} {g g' u : Value m} {q : Fin m → Point d → ℝ}
    (hε : ε ∈ Ioc 0 1) (hea : ε ≤ a) (ha : a ≤ 1)
    (hD : 0 ≤ D) (hQ : 0 ≤ Q) (hCc : 0 ≤ Cc) (hL : 0 ≤ L)
    (hB : Cc * ((Real.log 2)⁻¹ + 9) + (m : ℝ) * Q * (3 * (1 + L)) +
      (2 + L * 9) * ((m : ℝ) * (2 ^ k * Q)) ≤ B)
    (hq : ∀ i, PhaseJet k Q (q i)) (hk : 1 ≤ k)
    (hu : ‖u - vec (fun γ => q γ t)‖ ≤ Cc * (Real.sqrt ε + min 1 ((3 * a) ^ 2 / ε)))
    (hg : ‖g‖ ≤ D) (hg' : ‖g'‖ ≤ D) (hslow : ‖g - g'‖ ≤ 3 * (1 + L) * D * a)
    (hphase : ‖s - t‖ ≤ L * (3 * a) ^ 2 / (2 * ε)) :
    |inner ℝ g u - ∑ γ, q γ s * g' γ| ≤
      B * D * (Real.sqrt ε * bdryLog ε + ratePatchWeight ε a) := by
  let c := vec (fun γ => q γ t)
  let K := fun θ => ∑ γ, q γ θ * g' γ
  let C := (m : ℝ) * (2 ^ k * Q)
  let e := Real.sqrt ε * bdryLog ε + ratePatchWeight ε a
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have ha₀ := hε.1.le.trans hea
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq₀ : 0 ≤ ratePatchWeight ε a := le_min zero_le_one (div_nonneg (sq_nonneg _) hε.1.le)
  have hEa : a ≤ ratePatchWeight ε a :=
    le_min ha ((le_div_iff₀ hε.1).mpr (by nlinarith [mul_le_mul_of_nonneg_left hea ha₀]))
  have hcap : min 1 ((3 * a) ^ 2 / ε) ≤ 9 * ratePatchWeight ε a := by
    rw [ratePatchWeight, mul_min_of_nonneg _ _ (by norm_num)]
    exact le_min ((min_le_left _ _).trans (by norm_num)) ((min_le_right _ _).trans (by ring_nf; rfl))
  have hlog : Real.log 2 ≤ bdryLog ε :=
    Real.log_le_log (by norm_num) (le_add_of_nonneg_right (inv_nonneg.mpr hε.1.le))
  have hE₁ : Real.sqrt ε ≤ (Real.log 2)⁻¹ * e := by
    rw [inv_mul_eq_div, le_div_iff₀ hlog₂]
    exact (mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg _)).trans (le_add_of_nonneg_right hq₀)
  have hE₂ : ratePatchWeight ε a ≤ e :=
    le_add_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg _) (hlog₂.le.trans hlog))
  have hK : PhaseJet k (C * D) K := by
    have h := PhaseJet.sum fun γ => (hq γ).mul
      (PhaseJet.const (k := k) (d := d) (c := g' γ) ((show |g' γ| ≤ ‖g'‖ by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le g' γ).trans hg'))
    simpa [K, C, mul_assoc] using h
  have heval : K t = inner ℝ g' c := by
    simp only [K, c, PiLp.inner_apply, vec, Real.inner_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hc : ‖c‖ ≤ m * Q := coordNorm _ _ (fun γ => (hq γ).bound _)
  have he₁ : |inner ℝ g u - inner ℝ g c| ≤ (Cc * ((Real.log 2)⁻¹ + 9)) * D * e := by
    rw [← inner_sub_right]
    calc
      _ ≤ D * (Cc * (Real.sqrt ε + min 1 ((3 * a) ^ 2 / ε))) :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul hg hu (norm_nonneg _) hD)
      _ ≤ D * (Cc * ((Real.log 2)⁻¹ * e + 9 * e)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (add_le_add hE₁ (hcap.trans (mul_le_mul_of_nonneg_left hE₂ (by norm_num)))) hCc) hD
      _ = _ := by ring
  have he₂ : |inner ℝ g c - K t| ≤ ((m : ℝ) * Q * (3 * (1 + L))) * D * e := by
    rw [heval, ← inner_sub_left]
    calc
      _ ≤ (3 * (1 + L) * D * a) * (m * Q) :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul hslow hc (norm_nonneg _) (by positivity))
      _ ≤ (3 * (1 + L) * D * e) * (m * Q) := by gcongr; exact hEa.trans hE₂
      _ = _ := by ring
  have he₃ : |K t - K s| ≤ ((2 + L * 9) * C) * D * e := by
    have hlip := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hK.1.1.differentiable (by simp) x)
      (fun x _ => by rw [← norm_iteratedFDeriv_one]; exact hK.2.2 1 hk x)
      (mem_univ s) (mem_univ t)
    have hsmall : |K t - K s| ≤ ((2 + L * 9) * C * D) * (a ^ 2 / ε) := by
      rw [Real.norm_eq_abs, norm_sub_rev t s] at hlip
      refine hlip.trans ?_
      calc
        _ ≤ C * D * (L * (3 * a) ^ 2 / (2 * ε)) := mul_le_mul_of_nonneg_left hphase (mul_nonneg hC hD)
        _ ≤ _ := by
          rw [mul_comm 2 ε, ← div_div]
          have hnon : 0 ≤ C * D * (a ^ 2 / ε) :=
            mul_nonneg (mul_nonneg hC hD) (div_nonneg (sq_nonneg _) hε.1.le)
          calc
            _ = (9 / 2 * L) * (C * D * (a ^ 2 / ε)) := by ring
            _ ≤ (2 + L * 9) * (C * D * (a ^ 2 / ε)) := mul_le_mul_of_nonneg_right (by linarith) hnon
            _ = _ := by ring
    have hbig : |K t - K s| ≤ ((2 + L * 9) * C * D) * 1 := by
      refine (abs_sub _ _).trans ((add_le_add (hK.bound t) (hK.bound s)).trans ?_)
      calc
        _ = 2 * (C * D) := by ring
        _ ≤ (2 + L * 9) * (C * D) := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hC hD)
        _ = _ := by ring
    have hmin : |K t - K s| ≤ ((2 + L * 9) * C * D) * ratePatchWeight ε a := by
      rw [ratePatchWeight, mul_min_of_nonneg _ _ (by positivity)]
      exact le_min hbig hsmall
    exact hmin.trans (mul_le_mul_of_nonneg_left hE₂ (by positivity))
  change |inner ℝ g u - K s| ≤ B * D * e
  calc
    _ ≤ _ := (abs_sub_le _ _ _).trans (add_le_add he₁
      ((abs_sub_le _ _ _).trans (add_le_add he₂ he₃)))
    _ = (Cc * ((Real.log 2)⁻¹ + 9) + (m : ℝ) * Q * (3 * (1 + L)) +
        (2 + L * 9) * C) * D * e := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB hD) (hq₀.trans hE₂)

private theorem physicalColumns {d m : ℕ} {A : Coeff d m} {χ : Corrector d m}
    {V : CylinderCorrector d m} {n : Point d} {a ε L : ℝ}
    (hLeaf : LiftLeafCalculus.Stmt) (hA : SmoothCoefficients (adjoint A))
    (hV : DirichletLayers A χ n V) (hε : 0 < ε) (hL : 0 ≤ L)
    (hv : ∀ i b θ t, 0 ≤ t → ‖V i b (θ, t)‖ ≤ L)
    (hjets : ∀ i b j, j < d + 8 → ∀ l θ t, 0 ≤ t →
      ‖iteratedFDeriv ℝ j (liftDeriv n l (V i b)) (θ, t)‖ ≤ L) :
    ∀ i b, let w := fun y => ε • liftLeaf n (ε⁻¹ * a) 0 (V i b) (ε⁻¹ • y)
      SmoothNear (closure (halfSpace n a)) w ∧
      EqOn (ellipticOp (oscillating (adjoint A) ε) w) 0 (halfSpace n a) ∧
      EqOn w (fun x => -ε • χ i b (ε⁻¹ • x)) (frontier (halfSpace n a)) ∧
      ScaledDerivBound (d + 8) ε (closure (halfSpace n a)) (((1 + (d : ℝ)^2) * L) * ε) w := by
  intro i b
  have h := scaledLeaf (k := d + 8) (a := a) (M := (1 + (d : ℝ)^2) * L) hLeaf hA hV.1 hε
    ((hV.2 i b).1) (fun θ t ht => (hv i b θ t ht).trans
      (le_mul_of_one_le_left hL (by nlinarith [sq_nonneg (d : ℝ)]))) (fun j hj θ t ht => by
    calc
      _ ≤ (d : ℝ) * ∑ _ : Fin d, L :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => hjets i b j hj l θ t ht) (by positivity)
      _ = (d : ℝ)^2 * L := by simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hL)
  simpa [neg_smul, smul_neg] using h

private theorem curvedMicro {d m k : ℕ} {Ω : Domain d} {A : Coeff d m}
    {χ U : Corrector d m} {V : CylinderCorrector d m} {g : BoundaryInput d (Fin m)}
    {p : Point d} {ρ ε a D Q Cc L B : ℝ} {β : Fin m}
    {E : Point (d - 1) →ₗᵢ[ℝ] Point d} {h : Point (d - 1) → ℝ}
    (hFlat : BdryFlatDirichletFactor.Stmt) (hA : SmoothCoefficients A)
    (hχ : IsCorrector (adjoint A) χ) (hp : p ∈ boundary Ω)
    (hV : DirichletLayers A χ (Ω.normal p) V) (hg : SmoothDatum g)
    (hε : ε ∈ Ioc 0 1) (hea : ε ≤ a) (ha : a ≤ 1) (haρ : 3 * a ≤ ρ)
    (hD : RateDatumBound Ω k g D) (hQ : 0 ≤ Q) (hCc : 0 ≤ Cc) (hL : 0 ≤ L)
    (hk : 1 ≤ k)
    (hB : Cc * ((Real.log 2)⁻¹ + 9) + (m : ℝ) * Q * (3 * (1 + L)) +
      (2 + L * 9) * ((m : ℝ) * (2 ^ k * Q)) ≤ B)
    (hgraph : BoundaryGraph Ω.interior p (Ω.normal p) ρ E h)
    (hH₂ : ∀ z ∈ Metric.ball 0 ρ, ‖iteratedFDeriv ℝ 2 h z‖ ≤ L)
    (hH₁ : ∀ z ∈ Metric.ball 0 ρ, ‖fderiv ℝ h z‖ ≤ L) :
    let n := Ω.normal p
    let Qp := fun θ => normalBlock (adjoint A θ) n * normalSlope χ V n θ
    let leaf : Corrector d m := fun i b y => ε • liftLeaf n (ε⁻¹ * inner ℝ p n) 0 (V i b) (ε⁻¹ • y)
    (∀ γ, PhaseJet k Q (fun θ => Qp θ γ β)) →
    (∀ y ∈ boundary Ω ∩ Metric.ball p (3 * a),
      ‖bdryNormalFactor (oscillating (adjoint A) ε) U (Ω.normal y) β y -
        bdryNormalFactor (oscillating (adjoint A) ε)
          (fun i b y => affineCell χ ε i b y + leaf i b y) n β (p + project n (y - p))‖ ≤
        Cc * (Real.sqrt ε + min 1 ((3 * a) ^ 2 / ε))) →
    ∀ y ∈ boundary Ω ∩ Metric.ball p (3 * a),
      |inner ℝ (diagonalDatum g ε y) (bdryNormalFactor (oscillating (adjoint A) ε) U (Ω.normal y) β y) -
        ∑ γ, Qp (ε⁻¹ • y) γ β * g (p, ε⁻¹ • y) γ| ≤
        B * D * (Real.sqrt ε * bdryLog ε + ratePatchWeight ε a) := by
  dsimp only
  intro hQp hcmp y hy
  let n := Ω.normal p
  have ha₀ : 0 < a := hε.1.trans_le hea
  obtain ⟨hcvr, _, hphase⟩ := DioGraphGeometry.proof Ω p ρ L E h hp
    ((by positivity : 0 < 3 * a).trans_le haρ) hL hgraph hH₂
  obtain ⟨z, hz, rfl⟩ := hcvr (3 * a) (by positivity) haρ hy
  let y := dioGraphPoint p n E h z
  let t := p + E z
  have orth : inner ℝ (E z) n = 0 := by
    have hz' : E z ∈ (LinearMap.range E.toLinearMap : Set (Point d)) := ⟨z, rfl⟩
    rwa [hgraph.2.1] at hz'
  have ht : inner ℝ t n = inner ℝ p n := by simp [t, inner_add_left, orth]
  have ht' : p + project n (y - p) = t := by
    rw [show y - p = E z - h z • n by dsimp [y, dioGraphPoint]; abel]
    unfold project
    have orth' : inner ℝ n (E z) = 0 := (real_inner_comm (E z) n).trans orth
    rw [inner_sub_right, real_inner_smul_right, orth', norm_unit_inner _ hgraph.1]
    simp [t]
  have hf := hFlat A χ V n (inner ℝ p n) ε hA hχ hV hε.1 t ht β
  change bdryNormalFactor (oscillating (adjoint A) ε)
      (fun i b y => affineCell χ ε i b y + ε • liftLeaf n (ε⁻¹ * inner ℝ p n) 0 (V i b) (ε⁻¹ • y))
      n β t =
        vec (fun γ => (normalBlock (adjoint A (ε⁻¹ • t)) n * normalSlope χ V n (ε⁻¹ • t)) γ β) at hf
  have hc := hcmp y hy
  change ‖_ - bdryNormalFactor _ _ n β (p + project n (y - p))‖ ≤ _ at hc
  rw [ht', hf] at hc
  let Qp : Fin m → Point d → ℝ := fun γ θ =>
    (normalBlock (adjoint A θ) n * normalSlope χ V n θ) γ β
  have hg₁ : ‖g (y, ε⁻¹ • y)‖ ≤ D := by simpa using (hD.2 y hy.1 _).2 0 (Nat.zero_le k)
  have hg₂ : ‖g (p, ε⁻¹ • y)‖ ≤ D := by simpa using (hD.2 p hp _).2 0 (Nat.zero_le k)
  have hslow := datumFreeze hg hD ha₀ haρ hL hgraph hH₂ hH₁ hp hy (ε⁻¹ • y)
  have hph : ‖ε⁻¹ • y - ε⁻¹ • t‖ ≤ L * (3 * a) ^ 2 / (2 * ε) := by
    refine ((hphase z (Metric.ball_subset_ball haρ hz) ε hε.1).1).trans ?_
    have hz₀ : ‖z‖ ≤ 3 * a := (show ‖z‖ < 3 * a by
      simpa [Metric.mem_ball, dist_zero_right] using hz).le
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg z) hz₀ 2) hL) (mul_nonneg (by norm_num) hε.1.le)
  exact microError (q := Qp) (s := ε⁻¹ • y) (t := ε⁻¹ • t)
    (g := g (y, ε⁻¹ • y)) (g' := g (p, ε⁻¹ • y))
    (u := bdryNormalFactor (oscillating (adjoint A) ε) U (Ω.normal y) β y)
    hε hea ha hD.1 hQ hCc hL hB hQp hk hc hg₁ hg₂ hslow hph

private theorem sumPatchIntegrals {d m : ℕ} (μ : Measure (Point d)) (S : Finset (Point d))
    (I Llim : Point d → ℝ) (w : Point d → Fin m → Point d → ℝ) (u l : Fin m → Point d → ℝ)
    (hI : I =ᵐ[μ] fun y => ∑ x ∈ S, ∑ β, w x β y * u β y)
    (hLim : Llim =ᵐ[μ] fun y => ∑ x ∈ S, ∑ β, w x β y * l β y)
    (hpatch : ∀ x ∈ S, ∀ β, Integrable (w x β * u β) μ ∧ Integrable (w x β * l β) μ) :
    Integrable I μ ∧ Integrable Llim μ ∧
      |(∫ y, I y ∂μ) - ∫ y, Llim y ∂μ| ≤ ∑ x ∈ S, ∑ β,
        |(∫ y, w x β y * u β y ∂μ) - ∫ y, w x β y * l β y ∂μ| := by
  classical
  have hI' (x) (hx : x ∈ S) := integrable_finsetSum Finset.univ (fun β _ => (hpatch x hx β).1)
  have hL' (x) (hx : x ∈ S) := integrable_finsetSum Finset.univ (fun β _ => (hpatch x hx β).2)
  refine ⟨(integrable_finsetSum S hI').congr (hI.symm),
    (integrable_finsetSum S hL').congr (hLim.symm), ?_⟩
  rw [integral_congr_ae (hI), integral_congr_ae (hLim)]
  have hIntI : (∫ y, ∑ x ∈ S, ∑ β, w x β y * u β y ∂μ) =
      ∑ x ∈ S, ∫ y, ∑ β, w x β y * u β y ∂μ :=
    integral_finsetSum S hI'
  have hIntL : (∫ y, ∑ x ∈ S, ∑ β, w x β y * l β y ∂μ) =
      ∑ x ∈ S, ∫ y, ∑ β, w x β y * l β y ∂μ :=
    integral_finsetSum S hL'
  rw [hIntI, hIntL, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x ∈ S, ∑ β,
        |(∫ y, w x β y * u β y ∂μ) - ∫ y, w x β y * l β y ∂μ| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
      have hι : (∫ y, ∑ β, w x β y * u β y ∂μ) =
          ∑ β, ∫ y, w x β y * u β y ∂μ :=
        integral_finsetSum Finset.univ (fun β _ => (hpatch x hx β).1)
      have hLimInt : (∫ y, ∑ β, w x β y * l β y ∂μ) =
          ∑ β, ∫ y, w x β y * l β y ∂μ :=
        integral_finsetSum Finset.univ (fun β _ => (hpatch x hx β).2)
      rw [hι, hLimInt, ← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _

/-- AKMP L1489–1516 and L1566–1675. Quantitative averaging against the
homogeneous Dirichlet test, conditional on the physical comparison inputs. -/
public theorem RateAverageDirichlet.of_inputs (hFinite : RateCoefficientFinite.Stmt)
    (hTests : RatePatchTests.Stmt) (hLeaf : LiftLeafCalculus.Stmt) (hSlab : LiftGradSlab.Stmt)
    (hEnergy : LiftHomogeneousEnergy.Stmt) (hValue : LiftDirichletValue.Stmt)
    (hCompare : BdryCompareDirichlet.Stmt) (hFlat : BdryFlatDirichletFactor.Stmt) :
    RateAverageDirichlet.Stmt := by
  classical
  intro d m Ω A H ell δ σ A₁ W B J χ χstar hd hm hAell hA hCells hσ hδ hδ' hδσ hA₁ hW _ hJ
  rcases hCells with ⟨_, hχ, _, _, _, _, _, _, ellH, _, hH, _⟩
  obtain ⟨hAdjE, hAdjS, _⟩ := CellAdjointCoefficients.proof d m ell A
  let α := 1 - δ
  have hα : 0 < α := by dsimp [α]; linarith
  have hα' : α < 1 := by dsimp [α]; linarith
  have hb : lowDimensionalBase d ≤ 1 / 2 := by unfold lowDimensionalBase; split <;> norm_num
  obtain ⟨N, hN⟩ := exists_nat_ge ((1 / 2 : ℝ) / δ)
  have hN' : lowDimensionalBase d - σ ≤ (N : ℝ) * δ := by
    linarith [(div_le_iff₀ hδ).mp hN]
  have hαexp : lowDimensionalBase d - σ ≤ (1 - δ) * α / 2 := by
    dsimp [α]; nlinarith [sq_nonneg δ]
  obtain ⟨Cs, hCs, hsum⟩ := RatePatchSum.proof d δ α σ A₁ W N hd hδ hδ' hα hα' hσ
    hA₁ hW (by linarith) hαexp hN'
  let k := 2 * N + d + 2
  obtain ⟨L, hL, hlayer⟩ := layerBounds hFinite hValue hEnergy hSlab hd (hAdjS hA)
    (hAdjE hAell) hχ (max k (d + 8))
  obtain ⟨Q, hQ, hq⟩ := phaseFactor hA hχ (K := k) hL.le
  let Q₁ := (m : ℝ) * (2 ^ k * Q)
  let M₀ := (1 + (d : ℝ) ^ 2) * L
  have hM₀ : 0 < M₀ := by dsimp [M₀]; positivity
  obtain ⟨Cc, hCc, hcompare⟩ := hCompare Ω (adjoint A) ell M₀ χstar
    (fun i j => (H j i).transpose) hd (hAdjE hAell) (hAdjS hA) hχ hM₀.le
  obtain ⟨Ct, hCt, hmod⟩ := effectiveModulus Ω H ellH (m * Q₁) hH (by dsimp [Q₁]; positivity)
  obtain ⟨rg, G, hrg, hrg₁, hG, hchart⟩ := DomainClassCharts.proof Ω hd
  have href : InDomainClass Ω Ω.interior Ω.normal :=
    Or.inl ⟨1, le_rfl, 0, by simp [dilatedDomain], fun x _ => by simp⟩
  obtain ⟨rt, Cw, hrt, hrt₁, hCw, hwt⟩ := hTests Ω H ellH N B hd hH
  let Gmax := 1 + G 1 + G 2 + ∑ j ∈ Finset.range (N + 1), G j
  have hGsum : 0 ≤ ∑ j ∈ Finset.range (N + 1), G j := Finset.sum_nonneg fun j _ => hG j
  have hGm : 0 ≤ Gmax := by dsimp [Gmax]; linarith [hG 1, hG 2]
  have hGj (j : ℕ) (hj : j ≤ N) : G j ≤ Gmax := by
    have := Finset.single_le_sum (fun j _ => hG j) (Finset.mem_range.mpr (by omega : j < N + 1))
    dsimp [Gmax]; linarith [hG 1, hG 2]
  obtain ⟨Cp, hCp, hpchain⟩ := patchChain Ω hd N Gmax α hGm hα hα'
  obtain ⟨Cv, hCv, hpull⟩ := DioPulledWeight.proof (d := d) N 3 Gmax (by norm_num) hGm
  let J₀ := 1 + ∑ j ∈ Finset.range (N + 1), J j
  let C₀ := 1 + Cv * J₀
  have hJ₀ : 0 < J₀ := by
    dsimp [J₀]; exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ => (hJ j).le)
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  let D₀ := 1 + Q₁ + Ct + Cc * ((Real.log 2)⁻¹ + 9) +
    (m : ℝ) * Q * (3 * (1 + Gmax)) + 2 * Q₁ + Q₁ * Gmax * 9
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hQ₁ : 0 ≤ Q₁ := by dsimp [Q₁]; positivity
  have hDC : 0 ≤ Cc * ((Real.log 2)⁻¹ + 9) := by positivity
  have hDQ : 0 ≤ (m : ℝ) * Q * (3 * (1 + Gmax)) := by positivity
  have hDG : 0 ≤ Q₁ * Gmax * 9 := by positivity
  have hD₀ : 0 < D₀ := by dsimp [D₀]; linarith
  have hD₀Q : Q₁ ≤ D₀ := by dsimp [D₀]; linarith
  have hD₀t : Ct ≤ D₀ := by dsimp [D₀]; linarith
  have hDB : Cc * ((Real.log 2)⁻¹ + 9) + (m : ℝ) * Q * (3 * (1 + Gmax)) +
      (2 + Gmax * 9) * Q₁ ≤ D₀ := by
    dsimp [D₀]
    nlinarith only [hCt, hQ₁]
  let r := min (rg / 3) rt
  have hr : 0 < r := lt_min (by positivity) hrt
  let ρ := min 1 ((r / A₁) ^ ((1 - δ) / 2)⁻¹)
  have hρ : 0 < ρ := lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos hr hA₁) _)
  refine ⟨k, α, ρ, Cp * D₀ * C₀ * (m : ℝ) * Cs * Real.sqrt Cw,
    hα, hα', hρ, min_le_left _ _, by positivity, ?_⟩
  intro ε D g gbar F φ U P ψ hε hg hD hdata hHolder hU htests
  dsimp only
  have hε₁ : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have hh : 0 < ε ^ (1 - δ) := Real.rpow_pos_of_pos hε.1 _
  have hpow : A₁ * Real.sqrt (ε ^ (1 - δ)) ≤ r := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hε.1.le]
    have he : 0 < (1 - δ) / 2 := by linarith
    rw [show (1 - δ) * (1 / 2 : ℝ) = (1 - δ) / 2 by ring]
    calc
      _ ≤ A₁ * (((r / A₁) ^ ((1 - δ) / 2)⁻¹) ^ ((1 - δ) / 2)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hε.1.le (hε.2.trans (min_le_right _ _)) he.le) hA₁.le
      _ = r := by
        rw [← Real.rpow_mul (div_nonneg hr.le hA₁.le), inv_mul_cancel₀ he.ne', Real.rpow_one]
        field_simp
  have hsmall : ε ≤ ε ^ (1 - δ) := by
    have hδ₁ : 1 - δ ≤ 1 := by linarith
    simpa using Real.rpow_le_rpow_of_exponent_ge hε.1 hε₁.2 hδ₁
  have ha (x) (hx : x ∈ P.centers) : ε ≤ P.scale x ∧ P.scale x ≤ r :=
    ⟨hsmall.trans (P.lower x), (P.upper x (P.center_mem x hx)).trans hpow⟩
  rcases htests with ⟨hF, hcF, hFs, hφ, hpart, hψ, hover, hmoment⟩
  obtain ⟨M, _, hM, hnorm⟩ := hwt univ _ A₁ P hh
    (fun x hx => (ha x hx).2.trans (min_le_right _ _)) hover .dirichlet F φ hF hcF hFs hφ
  let v₀ := fun x => fderiv ℝ φ x (Ω.normal x)
  have hv₀ : SmoothNear (boundary Ω) v₀ := by
    obtain ⟨O, hO, hφO, hφs⟩ := hφ.1
    obtain ⟨S, hS, hnO, hns⟩ := Ω.smoothNormal
    exact ⟨O ∩ S, hO.inter hS, fun x hx => ⟨hφO (frontier_subset_closure hx), hnO hx⟩,
      ((hφs.fderiv_of_isOpen hO (by simp)).mono inter_subset_left).clm_apply (hns.mono inter_subset_right)⟩
  obtain ⟨v, hv, hve⟩ := globally_smooth (Ω.bounded.isCompact_closure.of_isClosed_subset
    isClosed_frontier frontier_subset_closure) hv₀
  have hvb (x) (hx : x ∈ boundary Ω) : v x = v₀ x := (hve x hx).eq_of_nhds.symm
  have hVs (x) (hx : x ∈ boundary Ω) : ∃ V, DirichletLayers A χstar (Ω.normal x) V :=
    let ⟨_, V, hV, _, _⟩ := hdata.2 x hx; ⟨V, hV⟩
  choose V hV using hVs
  let Qp := fun p (hp : p ∈ boundary Ω) θ =>
    normalBlock (adjoint A θ) (Ω.normal p) * normalSlope χstar (V p hp) (Ω.normal p) θ
  let K := fun p hp β θ => ∑ γ, Qp p hp θ γ β * g (p, θ) γ
  have hQp (p) (hp : p ∈ boundary Ω) (γ β) : PhaseJet k Q (fun θ => Qp p hp θ γ β) :=
    hq _ _ (hV p hp) (fun i β j hj l θ =>
      (hlayer _ (hV p hp).1 i β _ ((hV p hp).2 i β).1).2 j
        (hj.trans (le_max_left _ _)) l θ 0 (le_refl 0)) γ β
  have hK (p) (hp : p ∈ boundary Ω) (β) : PhaseJet k (Q₁ * D) (K p hp β) := by
    have hpK := PhaseJet.sum fun γ => (hQp p hp γ β).mul
      (coordJet ⟨hg.1.comp (contDiff_const.prodMk contDiff_id), hg.2 p⟩ hD.1
        (fun j hj θ => (hD.2 p hp θ).2 j hj) γ)
    simpa [Q₁, mul_assoc] using hpK
  let Eff := rateEffectiveD Ω H gbar
  have hmean (p) (hp : p ∈ boundary Ω) :
      let f := fun θ => vec (fun β => K p hp β θ)
      Integrable f (torus d) ∧ Eff p = average f ∧
        rateLimitD Ω H gbar φ p = inner ℝ (Eff p) (v₀ p) :=
    (RateMeanIdentification.proof Ω A H χstar φ hφ.1).1 g gbar hdata hφ.2.2.1 p hp _ (hV p hp)
  have hmcoord (p) (hp : p ∈ boundary Ω) (β) : Eff p β = average (K p hp β) := by
    rw [(hmean p hp).2.1]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) β).integral_comp_comm (hmean p hp).1).symm
  have heff (p) (hp : p ∈ boundary Ω) : ‖Eff p‖ ≤ m * Q₁ * D := by
    rw [mul_assoc]
    exact coordNorm _ _ fun β => by
      rw [hmcoord p hp β, ← Real.norm_eq_abs]
      exact avg_bound fun θ => by simpa [Real.norm_eq_abs] using (hK p hp β).bound θ
  have hmods := hmod gbar D α hD.1 hα hα' hdata.1 heff hHolder
  let u := fun β x => inner ℝ (diagonalDatum g ε x)
    (bdryNormalFactor (oscillating (adjoint A) ε) U (Ω.normal x) β x)
  have hu (β) : ContinuousOn (u β) (boundary Ω) :=
    microContinuous hA hg hU β
  let w := fun x (β : Fin m) y => ψ x y * v y β
  have hpatch (x) (hx : x ∈ P.centers) (β : Fin m) :
      Integrable (w x β * u β) (surface Ω) ∧
      Integrable (w x β * fun y => Eff y β) (surface Ω) ∧
      |(∫ y, w x β y * u β y ∂surface Ω) - ∫ y, w x β y * Eff y β ∂surface Ω| ≤
        Cp * (P.scale x ^ (d - 1) * (C₀ * M x) * (D₀ * D) *
          ratePatchBudget ε (P.scale x) δ α N) := by
    let a := P.scale x
    let p := P.tangentPoint x
    let n := Ω.normal p
    obtain ⟨⟨hp, _⟩, hpx, hκa⟩ := P.witness x hx
    have ha₀ : 0 < a := hh.trans_le (P.lower x)
    have ha₁ : a ≤ 1 := (ha x hx).2.trans ((min_le_right _ _).trans hrt₁)
    have haρ : 3 * a ≤ rg := by linarith [(ha x hx).2.trans (show r ≤ rg / 3 from min_le_left _ _)]
    have hκa' : ε ^ (1 - δ) ≤ 2 * a * dioKappa n := by
      simpa [boundaryKappa, p, hp, n] using hκa
    have hκ : 0 < dioKappa n := by
      by_contra! h
      exact (not_lt_of_ge (hκa'.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) h))) hh
    have hdio := (DioKappaFacts.proof.2.2 n (hV p hp).1).1.mp hκ
    obtain ⟨E, h, hgraph, hjet⟩ := hchart Ω.interior Ω.normal href p hp
    let gph := dioGraphPoint p n E h
    have hH₂ (z) (hz : z ∈ Metric.ball 0 rg) : ‖iteratedFDeriv ℝ 2 h z‖ ≤ Gmax :=
      (hjet 2 z hz).trans (by dsimp [Gmax]; linarith [hG 1])
    have hH₁ (z) (hz : z ∈ Metric.ball 0 rg) : ‖fderiv ℝ h z‖ ≤ Gmax := by
      rw [← norm_iteratedFDeriv_one]
      exact (hjet 1 z hz).trans (by dsimp [Gmax]; linarith [hG 2])
    obtain ⟨_, honto, _⟩ :=
      DioGraphGeometry.proof Ω p rg Gmax E h hp hrg hGm hgraph hH₂
    obtain ⟨hψs, hψt, hψval, hψjet⟩ := hψ x hx
    have hsup : tsupport (ψ x) ⊆ Metric.ball p (3 * a) := fun y hy => by
      have hyx := hψt hy
      rw [Metric.mem_ball] at hyx ⊢
      linarith [dist_triangle y x p]
    have hJbd (j : ℕ) (hj : j ≤ N) : J j ≤ J₀ :=
      (Finset.single_le_sum (fun j _ => (hJ j).le)
        (Finset.mem_range.mpr (by omega : j < N + 1))).trans (le_add_of_nonneg_left zero_le_one)
    let proj : (Value m × Vec (Fin d × Fin m)) →L[ℝ] ℝ :=
      (EuclideanSpace.proj β).comp (ContinuousLinearMap.fst ℝ _ _)
    have hproj : ‖proj‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun b => (by simpa [proj] using (PiLp.norm_apply_le b.1 β).trans (norm_fst_le b)))
    have hvjet (j : ℕ) (hj : j ≤ N) (y)
        (hy : y ∈ boundary Ω ∩ Metric.ball x (a / 20)) :
        a ^ j * ‖iteratedFDeriv ℝ j (fun y => v y β) y‖ ≤ M x := by
      have he : (fun z => proj (rateTestWeight Ω .dirichlet φ z)) =ᶠ[𝓝 y] (fun z => v z β) :=
        (hve y hy.1).mono fun z hz => congrArg (fun q : Value m => q β) hz
      rw [(he.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds.symm]
      exact (mul_le_mul_of_nonneg_left
        ((proj.norm_iteratedFDeriv_comp_left (smoothNear_at (hM x hx).2.1 hy) (by simp)).trans
          (mul_le_of_le_one_left (norm_nonneg _) hproj)) (pow_nonneg ha₀.le _)).trans
        ((hM x hx).2.2 j hj y hy)
    have hws : tsupport (w x β) ⊆ Metric.ball p (3 * a) :=
      (tsupport_mul_subset_left (f := ψ x) (g := fun y => v y β)).trans hsup
    have hwb (y) (hy : y ∈ boundary Ω) : |w x β y| ≤ C₀ * M x := by
      by_cases hs : y ∈ tsupport (ψ x)
      · have hvb' : |v y β| ≤ M x := by
          simpa [Real.norm_eq_abs] using hvjet 0 (Nat.zero_le _) y ⟨hy, hψt hs⟩
        rw [show w x β y = ψ x y * v y β from rfl, abs_mul, abs_of_nonneg (hψval y).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hψval y).2).trans
          (hvb'.trans (le_mul_of_one_le_left (hM x hx).1 (by dsimp [C₀]; linarith [mul_nonneg hCv.le hJ₀.le])))
      · simpa [w, notMem_support.mp (fun hh => hs (subset_tsupport _ hh))] using
          mul_nonneg hC₀.le (hM x hx).1
    have ht (y) (hy : y ∈ gph '' univ ∩ tsupport (ψ x)) :
        y ∈ boundary Ω ∩ Metric.ball x (a / 20) := by
      obtain ⟨⟨z, _, rfl⟩, hy⟩ := hy
      have hz : z ∈ Metric.ball 0 rg := by
        rw [Metric.mem_ball, dist_zero_right]
        exact (graphDist hgraph.2.1 z).trans_lt ((Metric.mem_ball.mp (hsup hy)).trans_le haρ)
      exact ⟨honto ⟨z, hz, rfl⟩, hψt hy⟩
    obtain ⟨hηs, hηt, hηj⟩ := hpull p n E h a (M x) J₀ (ψ x) (fun y => v y β) ha₀ ha₁
      hJ₀.le (hM x hx).1 hgraph.1 hgraph.2.1 hgraph.2.2.1
      (fun j _ hj z hz => (hjet j z (Metric.ball_subset_ball haρ hz)).trans (hGj j hj))
      hψs hsup (fun j hj y _ => (hψjet j y).trans (hJbd j hj))
      ⟨univ, isOpen_univ, subset_univ _, ((EuclideanSpace.proj (𝕜 := ℝ) β).contDiff.comp hv).contDiffOn⟩
      (fun j hj y hy => hvjet j hj y (ht y hy))
    let leaf : Corrector d m := fun i b y =>
      ε • liftLeaf n (ε⁻¹ * inner ℝ p n) 0 (V p hp i b) (ε⁻¹ • y)
    have hflatBounds := physicalColumns (a := inner ℝ p n) hLeaf (hAdjS hA) (hV p hp) hε.1 hL.le
      (fun i b => (hlayer n (hV p hp).1 i b _ ((hV p hp).2 i b).1).1)
      (fun i b j hj =>
        (hlayer n (hV p hp).1 i b _ ((hV p hp).2 i b).1).2 j
          (le_trans (Nat.le_of_lt hj) (le_max_right _ _)))
    have hcmp := hcompare ε U leaf p (3 * a) hε.1 hε₁.2 (by linarith [(ha x hx).1])
      hp hU hflatBounds
    refine hpchain p rg ε δ a (D₀ * D) (C₀ * M x) (Eff p β) E h (w x β) (u β)
      (fun y => Eff y β) (K p hp β) hp hε₁ hδ hδ' (ha x hx).1 ha₁ haρ
      (mul_nonneg hD₀.le hD.1) (mul_nonneg hC₀.le (hM x hx).1)
      hgraph hH₂ hκ hκa' (hψs.continuous.mul ((EuclideanSpace.proj β).continuous.comp hv.continuous))
      hws hwb (hu β) ?_ ?_ (hmcoord p hp β) ?_ (hmods β).1 ?_ ⟨hηs, hηt, fun z => ?_⟩
    · exact curvedMicro (k := k) (β := β) (U := U) (B := D₀) (V := V p hp) hFlat hA hχ hp (hV p hp) hg hε₁ (ha x hx).1
        ha₁ haρ hD hQ.le hCc.le hGm (by dsimp [k]; omega) hDB hgraph hH₂ hH₁
        (fun γ => hQp p hp γ β) (fun y hy => hcmp y hy β)
    · exact ⟨(hK p hp β).1, mul_nonneg hD₀.le hD.1, fun j hj y =>
        ((hK p hp β).2.2 j hj y).trans (mul_le_mul_of_nonneg_right hD₀Q hD.1)⟩
    · rw [hmcoord p hp β, ← Real.norm_eq_abs]
      exact (avg_bound fun θ => by simpa [Real.norm_eq_abs] using (hK p hp β).bound θ).trans
        (mul_le_mul_of_nonneg_right hD₀Q hD.1)
    · filter_upwards [(hmods β).2 p hp hdio] with y hy hball
      exact (hy (Metric.ball_subset_ball (by linarith [haρ, hrg₁]) hball)).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hD₀t hD.1) (Real.rpow_nonneg dist_nonneg _))
    · exact (hηj N le_rfl z).trans (by dsimp [C₀]; rw [add_mul, one_mul]; linarith [(hM x hx).1])
  let I := bdryDirichletIntegrand Ω (oscillating (adjoint A) ε) U (diagonalDatum g ε) φ
  let Llim := rateLimitD Ω H gbar φ
  have hI (y) (hy : y ∈ boundary Ω) : I y = ∑ x ∈ P.centers, ∑ β, w x β y * u β y := by
    simp only [I, bdryDirichletIntegrand, inner_sum, real_inner_smul_right, w, u, hvb y hy,
      v₀, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hpart y hy, one_mul]
  have hLim (y) (hy : y ∈ boundary Ω) : Llim y = ∑ x ∈ P.centers, ∑ β, w x β y * Eff y β := by
    change rateLimitD Ω H gbar φ y = _
    rw [(hmean y hy).2.2, real_inner_comm]
    simp only [PiLp.inner_apply, Real.inner_apply, w, hvb y hy, mul_assoc,
      ← Finset.mul_sum, ← Finset.sum_mul, hpart y hy, one_mul]
  have haes : ∀ᵐ y ∂surface Ω, y ∈ boundary Ω := ae_restrict_mem isClosed_frontier.measurableSet
  obtain ⟨hII, hLL, hbound⟩ := sumPatchIntegrals (surface Ω) P.centers I Llim w u
    (fun β y => Eff y β) (haes.mono hI) (haes.mono hLim)
    (fun x hx β => ⟨(hpatch x hx β).1, (hpatch x hx β).2.1⟩)
  refine ⟨hII, hLL, ?_⟩
  have hquad : (∑ x ∈ P.centers, P.scale x ^ (d - 1) * M x ^ 2) ≤
      (Real.sqrt Cw * normLp 2 (bulk Ω) F) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hCw.le]; exact hnorm
  have hs := hsum P.centers P.scale M ε _ hε₁
    (mul_nonneg (Real.sqrt_nonneg _) (by unfold normLp lpNorm; exact ENNReal.toReal_nonneg))
    (fun x hx => ⟨P.lower x, P.upper x (P.center_mem x hx), (hM x hx).1⟩)
    P.tail hmoment hquad
  calc
    _ ≤ _ := hbound
    _ ≤ ∑ x ∈ P.centers, ∑ _ : Fin m,
        Cp * (P.scale x ^ (d - 1) * (C₀ * M x) * (D₀ * D) * ratePatchBudget ε (P.scale x) δ α N) :=
      Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun β _ => (hpatch x hx β).2.2
    _ = (Cp * D₀ * C₀ * m * D) * (∑ x ∈ P.centers,
        P.scale x ^ (d - 1) * M x * ratePatchBudget ε (P.scale x) δ α N) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by simp; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hs (mul_nonneg (by positivity : 0 ≤ Cp * D₀ * C₀ * (m : ℝ)) hD.1)).trans_eq (by ring)
end BoundaryLayers
