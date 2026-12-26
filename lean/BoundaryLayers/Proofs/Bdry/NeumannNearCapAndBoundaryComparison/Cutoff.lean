/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Bdry.Comparison
import BoundaryLayers.Proofs.Bdry.NeumannNearCapAndBoundaryComparison.SurfaceBounds
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Common near and far cutoff and its two dipole derivative estimates.
SZ16 L1826–1827, L1993–2009 and L2059–2076. -/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

/-- A smooth cutoff equal to one on the inner ball, supported strictly
inside the outer ball. SZ16 L1826–1827. -/
public theorem comparisonCutoff (d : ℕ) :
    ∃ M > 0, ∀ (p : Point d) (R : ℝ), 0 < R →
      ∃ η : Point d → ℝ, ContDiff ℝ ∞ η ∧
        (∀ y, η y ∈ Icc 0 1 ∧ ‖fderiv ℝ η y‖ ≤ M / R) ∧
        EqOn η 1 (Metric.closedBall p R) ∧ tsupport η ⊆ Metric.ball p (2 * R) ∧
        EqOn (fderiv ℝ η) 0 (Metric.ball p R ∪ (Metric.ball p (2 * R))ᶜ) := by
  let b : ContDiffBump (0 : Point d) := ⟨1, 3 / 2, one_pos, by norm_num⟩
  have hb : ContDiff ℝ ∞ (b : Point d → ℝ) := b.contDiff
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : Point d) (3 / 2)).bddAbove_image
    (hb.continuous_fderiv (by simp)).norm.continuousOn
  let M := 1 + max 0 L
  have hM : 0 < M := by dsimp [M]; positivity
  have hglob (x : Point d) : ‖fderiv ℝ (b : Point d → ℝ) x‖ ≤ M := by
    by_cases hx : x ∈ Metric.closedBall (0 : Point d) (3 / 2)
    · exact (hL (mem_image_of_mem _ hx)).trans (by dsimp [M]; linarith [le_max_right 0 L])
    · have hns : x ∉ tsupport (fderiv ℝ (b : Point d → ℝ)) :=
        fun h => hx (by simpa only [b.tsupport_eq] using tsupport_fderiv_subset ℝ h)
      rw [image_eq_zero_of_notMem_tsupport hns, norm_zero]
      exact hM.le
  refine ⟨M, hM, fun p R hR => ?_⟩
  let η : ContDiffBump p := ⟨R, 3 * R / 2, hR, by linarith⟩
  let T : Point d →L[ℝ] Point d := R⁻¹ • ContinuousLinearMap.id ℝ _
  have hη (x : Point d) : η x = b (T (x - p)) := by
    rw [η.apply, b.apply]
    have hratio : η.rOut / η.rIn = b.rOut / b.rIn := by
      change (3 * R / 2) / R = (3 / 2) / 1
      field_simp
    rw [hratio]
    simp [b, η, T]
  refine ⟨η, η.contDiff, ?_, ?_, ?_, ?_⟩
  · intro x
    refine ⟨⟨η.nonneg, η.le_one⟩, ?_⟩
    have hT : HasFDerivAt (fun y => T (y - p)) T x :=
      T.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const p)
    have hder := ((hb.differentiable (by simp) (T (x - p))).hasFDerivAt.comp x hT)
    have heq : fderiv ℝ (η : Point d → ℝ) x =
        (fderiv ℝ (b : Point d → ℝ) (T (x - p))).comp T := by
      rw [show (η : Point d → ℝ) = fun y => b (T (y - p)) from funext hη]
      exact hder.fderiv
    rw [heq]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hTn : ‖T‖ ≤ R⁻¹ := by
      rw [show T = R⁻¹ • ContinuousLinearMap.id ℝ (Point d) by rfl,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
      exact mul_le_of_le_one_right (inv_nonneg.mpr hR.le) ContinuousLinearMap.norm_id_le
    simpa only [div_eq_mul_inv] using
      mul_le_mul (hglob _) hTn (norm_nonneg T) hM.le
  · exact fun _ hx => η.one_of_mem_closedBall hx
  · rw [η.tsupport_eq]
    exact Metric.closedBall_subset_ball (by change 3 * R / 2 < 2 * R; linarith)
  · intro x hx
    rcases hx with hx | hx
    · have hBall : ∀ᶠ y in 𝓝 x, y ∈ Metric.ball p R := Metric.isOpen_ball.mem_nhds hx
      have hEq : (η : Point d → ℝ) =ᶠ[𝓝 x] fun _ => 1 :=
        hBall.mono (fun _ hy => η.one_of_mem_closedBall (Metric.ball_subset_closedBall hy))
      change fderiv ℝ (η : Point d → ℝ) x = 0
      exact hEq.fderiv_eq.trans (by simp)
    · have hns : x ∉ tsupport (fderiv ℝ (η : Point d → ℝ)) := fun h => hx (by
        have hh := tsupport_fderiv_subset (𝕜 := ℝ) h
        rw [η.tsupport_eq] at hh
        exact Metric.mem_ball.2 ((Metric.mem_closedBall.1 hh).trans_lt (by dsimp [η]; linarith)))
      exact image_eq_zero_of_notMem_tsupport hns

/-- Stack the derivative of a product of a scalar cutoff and a vector
field. SZ16 L1997–2004 and L2067–2072. -/
public theorem comparisonCutoffGradient {η : Point d → ℝ} {u : Field d m} {y : Point d}
    (hη : DifferentiableAt ℝ η y) (hu : DifferentiableAt ℝ u y) (c : Value m) :
    ‖gradVec (fun x => η x • (u x - c)) y‖ ≤
      |η y| * ‖gradVec u y‖ + Real.sqrt d * ‖fderiv ℝ η y‖ * ‖u y - c‖ := by
  let G : Vec (Fin d × Fin m) :=
    vec fun i => derivCoord i.1 η y * (u y - c) i.2
  have he : gradVec (fun x => η x • (u x - c)) y = η y • gradVec u y + G := by
    ext ⟨i, α⟩
    have hh := (hη.hasFDerivAt.smul (hu.hasFDerivAt.sub_const c)).fderiv
    change fderiv ℝ (fun x => η x • (u x - c)) y = _ at hh
    simp only [gradVec, derivCoord, hh, vec, PiLp.toLp_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, G]
    rfl
  have hG : ‖G‖ ≤ Real.sqrt d * ‖fderiv ℝ η y‖ * ‖u y - c‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), EuclideanSpace.real_norm_sq_eq G,
      EuclideanSpace.real_norm_sq_eq (u y - c), Fintype.sum_prod_type]
    have hcoord (i : Fin d) : ‖derivCoord i η y‖ ≤ ‖fderiv ℝ η y‖ := by
      simpa [derivCoord, basis] using (fderiv ℝ η y).le_opNorm (basis i)
    calc
      _ = ∑ i : Fin d, ∑ α : Fin m, (derivCoord i η y) ^ 2 * ((u y - c) α) ^ 2 := by
        simp [G, vec, mul_pow]
      _ ≤ ∑ _i : Fin d, ∑ α : Fin m, ‖fderiv ℝ η y‖ ^ 2 * ((u y - c) α) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun α _ => ?_
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        simpa only [Real.norm_eq_abs, sq_abs] using
          (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (hcoord i)
      _ = _ := by simp [Finset.mul_sum, ← mul_assoc]
  rw [he]
  exact (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs]; exact add_le_add_right hG _)

/-- Cutoff differentiation costs no extra distance singularity: where its
derivative is nonzero the target distance is at most three shell radii.
SZ16 L1999–2009 and L2067–2072. -/
public theorem comparisonCutoffKernel {η : Point d → ℝ} {u : Field d m}
    {x y p : Point d} {R M N : ℝ} (hR : 0 < R) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hxp : dist x p ≤ R / 2) (hxy : 0 < dist x y)
    (hη : DifferentiableAt ℝ η y) (hu : DifferentiableAt ℝ u y) (c : Value m)
    (hb : |η y| ≤ 1) (hd : ‖fderiv ℝ η y‖ ≤ M / R)
    (hz : y ∉ Metric.ball p (2 * R) → fderiv ℝ η y = 0)
    (hval : ‖u y - c‖ ≤ N * dist x y ^ (1 - (d : ℝ)))
    (hgrad : ‖gradVec u y‖ ≤ N * dist x y ^ (-(d : ℝ))) :
    ‖gradVec (fun z => η z • (u z - c)) y‖ ≤
      (N * (1 + 3 * Real.sqrt d * M)) * (dist x y ^ d)⁻¹ := by
  have hpow : dist x y ^ (-(d : ℝ)) = (dist x y ^ d)⁻¹ := by
    rw [Real.rpow_neg hxy.le, Real.rpow_natCast]
  have hpow' : dist x y ^ (1 - (d : ℝ)) = dist x y * (dist x y ^ d)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hxy, Real.rpow_one, hpow]
  rw [hpow] at hgrad
  rw [hpow'] at hval
  have h1 : |η y| * ‖gradVec u y‖ ≤ N * (dist x y ^ d)⁻¹ :=
    (mul_le_mul hb hgrad (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h2 : Real.sqrt d * ‖fderiv ℝ η y‖ * ‖u y - c‖ ≤
      (3 * Real.sqrt d * M) * (N * (dist x y ^ d)⁻¹) := by
    by_cases hy : y ∈ Metric.ball p (2 * R)
    · have hdist : dist x y ≤ 3 * R := by
        linarith [dist_triangle x p y, Metric.mem_ball.1 hy, dist_comm p y]
      calc
        _ ≤ Real.sqrt d * (M / R) * (N * (dist x y * (dist x y ^ d)⁻¹)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg _)) hval
            (norm_nonneg _) (by positivity)
        _ = (Real.sqrt d * (M / R)) * (N * (dist x y ^ d)⁻¹) * dist x y := by ring
        _ ≤ (Real.sqrt d * (M / R)) * (N * (dist x y ^ d)⁻¹) * (3 * R) :=
          mul_le_mul_of_nonneg_left hdist (by positivity)
        _ = _ := by field_simp
    · rw [hz hy, norm_zero, mul_zero, zero_mul]
      positivity
  apply (comparisonCutoffGradient hη hu c).trans
  calc
    _ ≤ N * (dist x y ^ d)⁻¹ + (3 * Real.sqrt d * M) * (N * (dist x y ^ d)⁻¹) :=
      add_le_add h1 h2
    _ = _ := by ring

/-- Replace the observation distance on a shell by its radius.
SZ16 L2114–2123. -/
public theorem comparisonShellPower (d : ℕ) (hd : 2 ≤ d) {R t : ℝ}
    (hR : 0 < R) (ht : R / 2 ≤ t) :
    t ^ (1 - (d : ℝ)) ≤ (2 : ℝ) ^ d * R ^ (1 - (d : ℝ)) ∧
      t ^ (-(d : ℝ)) ≤ (2 : ℝ) ^ d * R ^ (-(d : ℝ)) := by
  have ht' : 0 < t := (half_pos hR).trans_le ht
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h₁ : t ^ (1 - (d : ℝ)) ≤ (R / 2) ^ (1 - (d : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (half_pos hR) ht (by linarith)
  have h₂ : t ^ (-(d : ℝ)) ≤ (R / 2) ^ (-(d : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (half_pos hR) ht (by linarith)
  have hpow : (2 : ℝ) ^ (d : ℝ) = 2 ^ d := Real.rpow_natCast _ _
  refine ⟨h₁.trans ?_, h₂.trans ?_⟩
  · rw [Real.div_rpow hR.le (by norm_num), ← hpow, div_eq_mul_inv,
      ← Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ))]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity)
  · rw [Real.div_rpow hR.le (by norm_num), ← hpow, div_eq_mul_inv,
      ← Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), neg_neg, mul_comm]

/-- The far shell logarithm at the square-root scale is absorbed by the
microscopic logarithm. SZ16 L2129–2135. -/
public theorem comparisonShellLog {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let R := 16 * Real.sqrt ε
    R ≤ (16 / Real.log 2) * (Real.sqrt ε * bdryLog ε) ∧
      ε / R ≤ Real.sqrt ε ∧
      (ε / R) * Real.log (2 + R / ε) ≤
        (1 + Real.log 16 / Real.log 2) * (Real.sqrt ε * bdryLog ε) := by
  let R := 16 * Real.sqrt ε
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have hs1 : Real.sqrt ε ≤ 1 := by simpa using Real.sqrt_le_sqrt hε1
  have hs2 := Real.sq_sqrt hε.le
  have hεs : ε ≤ Real.sqrt ε := by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hs1)]
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : Real.log 2 ≤ bdryLog ε := Real.log_le_log (by norm_num) (by
    change 2 ≤ 2 + ε⁻¹
    linarith [inv_pos.mpr hε])
  have hR : 0 < R := by dsimp [R]; positivity
  have hdiv : ε / R ≤ Real.sqrt ε := by
    apply (div_le_iff₀ hR).2
    dsimp [R]
    nlinarith
  have hlog : Real.log (2 + R / ε) ≤ Real.log 16 + bdryLog ε := by
    have harg : 2 + R / ε ≤ 16 * (2 + ε⁻¹) := by
      have h : R ≤ 16 := by dsimp [R]; linarith
      have hh := div_le_div_of_nonneg_right h hε.le
      simp only [div_eq_mul_inv] at hh ⊢
      linarith
    exact (Real.log_le_log (by positivity) harg).trans_eq
      (Real.log_mul (by norm_num) (by positivity))
  refine ⟨?_, hdiv, ?_⟩
  · change R ≤ _
    calc
      _ = (16 / Real.log 2) * (Real.sqrt ε * Real.log 2) := by dsimp [R]; field_simp
      _ ≤ _ := by gcongr
  · have hlog0 : 0 ≤ Real.log (2 + R / ε) := Real.log_nonneg (by linarith [div_pos hR hε])
    have hh : Real.log 16 + bdryLog ε ≤ (1 + Real.log 16 / Real.log 2) * bdryLog ε := by
      have hh' : Real.log 16 ≤ Real.log 16 / Real.log 2 * bdryLog ε := calc
        _ = Real.log 16 / Real.log 2 * Real.log 2 := (div_mul_cancel₀ _ hl.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
      linarith
    calc
      _ ≤ Real.sqrt ε * Real.log (2 + R / ε) := mul_le_mul_of_nonneg_right hdiv hlog0
      _ ≤ Real.sqrt ε * ((1 + Real.log 16 / Real.log 2) * bdryLog ε) :=
        mul_le_mul_of_nonneg_left (hlog.trans hh) hs.le
      _ = _ := by ring

end BoundaryLayers
