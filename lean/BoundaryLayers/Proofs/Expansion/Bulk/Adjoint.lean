/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.Bulk.Energy
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! The solution for a load near one point, away from this point. Expansion paper, Lemma 5.1. -/

open MeasureTheory Set Filter Metric
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.ExpBulk

variable {d m : ℕ} (Ω : SmoothDomain d)

/-- A localized normalized load: `ρ f` divided by its `L²` norm `N`. It tests `f` from below. -/
public theorem exists_bump_load {f : Field d m} (hf : SmoothNear (closure Ω.interior) f)
    (y : Point d) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ (g : Field d m) (ρ : Point d → ℝ) (N : ℝ), 0 ≤ N ∧
      ρ = (fun z => (⟨a, b, ha, hab⟩ : ContDiffBump y) z) ∧
      g = (fun z => N⁻¹ • (ρ z • f z)) ∧
      N = normLp 2 (volume.restrict Ω.interior) (fun z => ρ z • f z) ∧
      SmoothNear (closure Ω.interior) g ∧
      normLp 2 (volume.restrict Ω.interior) g ≤ 1 ∧
      N ≤ (∫ z in Ω.interior, inner ℝ (f z) (g z)) ∧
      (∀ z, b ≤ Dist.dist z y → g z = 0) ∧
      normLp 2 (volume.restrict (Ω.interior ∩ ball y a)) f ≤ N := by
  set β : ContDiffBump y := ⟨a, b, ha, hab⟩ with hβ
  have hcpt := isCompact_closure_interior Ω
  have hmeas := (Collar.isOpen_domain Ω).measurableSet
  set ρf : Field d m := fun z => β z • f z with hρf
  set N := normLp 2 (volume.restrict Ω.interior) ρf with hN
  have hN0 : 0 ≤ N := normLp_nonneg' _
  have hfc := continuousOn_of_smoothNear hf
  have hρc : ContinuousOn ρf (closure Ω.interior) := β.continuous.continuousOn.smul hfc
  have hρm : MemLp ρf (exponent 2) (volume.restrict Ω.interior) :=
    memLp_of_continuousOn hcpt subset_closure hmeas hρc
  have hNsq : N ^ 2 = ∫ z in Ω.interior, ‖ρf z‖ ^ 2 := normLp_sq hρm.aestronglyMeasurable
  have hg : SmoothNear (closure Ω.interior) (fun z => N⁻¹ • (β z • f z)) := by
    obtain ⟨U, hU, hSU, h⟩ := hf
    have h1 : ContDiffOn ℝ ∞ (fun z => β z) U := β.contDiff.contDiffOn
    exact ⟨U, hU, hSU, (h1.smul h).const_smul N⁻¹⟩
  have hint : ∀ F : Point d → ℝ, ContinuousOn F (closure Ω.interior) →
      Integrable F (volume.restrict Ω.interior) :=
    fun F hF => (hF.integrableOn_compact hcpt).mono_set subset_closure
  refine ⟨fun z => N⁻¹ • (β z • f z), fun z => β z, N, hN0, rfl, rfl, rfl, hg, ?_, ?_, ?_, ?_⟩
  · refine normLp_le_of_sq_le
      (memLp_of_continuousOn hcpt subset_closure hmeas
        (continuousOn_of_smoothNear hg)).aestronglyMeasurable zero_le_one ?_
    have h1 : (fun z => ‖N⁻¹ • (β z • f z)‖ ^ 2) = fun z => (N⁻¹) ^ 2 * ‖ρf z‖ ^ 2 := by
      funext z
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [h1, integral_const_mul, ← hNsq, one_pow, inv_pow]
    exact inv_mul_le_one
  · have h1 : N ^ 2 ≤ ∫ z in Ω.interior, β z * ‖f z‖ ^ 2 := by
      rw [hNsq]
      refine integral_mono (integrable_sq hρm)
        (hint _ (β.continuous.continuousOn.mul (hfc.norm.pow 2))) fun z => ?_
      change ‖β z • f z‖ ^ 2 ≤ β z * ‖f z‖ ^ 2
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [sq]
      exact mul_le_of_le_one_left β.nonneg β.le_one
    have h2 : (∫ z in Ω.interior, inner ℝ (f z) (N⁻¹ • (β z • f z))) =
        N⁻¹ * ∫ z in Ω.interior, β z * ‖f z‖ ^ 2 := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [h2]
    rcases eq_or_lt_of_le hN0 with h | h
    · rw [← h]
      simp
    rw [inv_mul_eq_div, le_div_iff₀ h, ← sq]
    exact h1
  · intro z hz
    have : β z = 0 := β.zero_of_le_dist hz
    simp [this]
  · have hsub : Ω.interior ∩ ball y a ⊆ closure Ω.interior :=
      inter_subset_left.trans subset_closure
    have hm : MeasurableSet (Ω.interior ∩ ball y a) := hmeas.inter measurableSet_ball
    refine normLp_le_of_sq_le (memLp_of_continuousOn hcpt hsub hm hfc).aestronglyMeasurable hN0 ?_
    rw [hNsq]
    have h1 : (∫ z in Ω.interior ∩ ball y a, ‖f z‖ ^ 2) =
        ∫ z in Ω.interior ∩ ball y a, ‖ρf z‖ ^ 2 := by
      refine setIntegral_congr_fun hm fun z hz => ?_
      have : β z = 1 := β.one_of_mem_closedBall (ball_subset_closedBall hz.2)
      simp [hρf, this]
    rw [h1]
    exact setIntegral_mono_set (integrable_sq hρm) (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall inter_subset_left)

private theorem rpow_one_add_half {t : ℝ} (ht : 0 < t) (n : ℕ) :
    t ^ (1 + (n : ℝ) / 2) = t * √(t ^ n) := by
  rw [Real.rpow_add ht, Real.rpow_one, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul ht.le]
  ring_nf

/-- Lemma 5.1 from the local estimates and the solvability of the Dirichlet problem. -/
public theorem adjoint_bound (hlocal : Expansion.DomainLocal.Stmt)
    (hsolve : Expansion.DomainSolve.Stmt) : Expansion.AdjointBound.Stmt := by
  intro d m Ω hd ell M hell hM
  have hd1 : 1 ≤ d := by omega
  have hcpt := isCompact_closure_interior Ω
  have hmeas := (Collar.isOpen_domain Ω).measurableSet
  obtain ⟨CE, hCE, henergy⟩ := exists_energy Ω hd ell hell
  set R : ℝ := diam (closure Ω.interior) + 1 with hRdef
  have hR : 0 < R := by
    have := diam_nonneg (s := closure Ω.interior)
    positivity
  obtain ⟨CL, hCL, hloc⟩ := exists_local Ω hlocal hd ell M R hell hM hR m
  set om : ℝ := √(volume.real (ball (0 : Point d) 1)) with hom
  have hhom0 : 0 ≤ om := Real.sqrt_nonneg _
  set a34 : ℝ := √((3 / 4 : ℝ) ^ d) with ha34
  have ha34' : 0 < a34 := Real.sqrt_pos.2 (by positivity)
  set a32 : ℝ := √((1 / 32 : ℝ) ^ d) with ha32
  have ha32' : 0 < a32 := Real.sqrt_pos.2 (by positivity)
  -- the constants for the adjoint solution
  set K3 : ℝ := CL * (16 * CE) / (3 / 4 * a34) + CL * (16 * CE) / a34 with hK3
  have hK30 : 0 < K3 := by positivity
  set K4 : ℝ := 8 * K3 with hK4
  have hK40 : 0 < K4 := by positivity
  set K5 : ℝ := K4 * om + 1 with hK5
  have hK50 : 0 < K5 := by positivity
  set K6 : ℝ := CL * K5 * (32 / a32) + CL * K5 / a32 with hK6
  have hK60 : 0 < K6 := by positivity
  set C : ℝ := CE + (d * m : ℝ) * ((d * m : ℝ) * K6) + 128 * K6 + (d * m : ℝ) * K6 with hC
  have hC0 : 0 < C := by positivity
  have hdm : (0 : ℝ) ≤ d * m := by positivity
  refine ⟨C, hC0, ?_⟩
  intro B hB hBM x hx h₀ φ hh₀ hsupp hh₀1 hφ heq hφ0
  set δ := Ω.dist x with hδ
  have hδ0 : 0 < δ := dist_pos Ω hd1 hx
  have hh₀c : HasCompactSupport h₀ :=
    (isCompact_closedBall x (δ / 4)).of_isClosed_subset (isClosed_tsupport _)
      (hsupp.trans ball_subset_closedBall)
  have hh₀m : MemLp h₀ (exponent 2) volume := hh₀.continuous.memLp_of_hasCompactSupport hh₀c
  have hh₀S : SmoothNear (closure Ω.interior) h₀ :=
    ⟨univ, isOpen_univ, subset_univ _, hh₀.contDiffOn⟩
  have hh₀r : normLp 2 (volume.restrict Ω.interior) h₀ ≤ 1 :=
    (normLp_mono Measure.restrict_le_self hh₀m).trans hh₀1
  have hh₀0 : ∀ z : Point d, δ / 4 ≤ Dist.dist z x → h₀ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => absurd (mem_ball.1 (hsupp h)) (not_lt.2 hz)
  obtain ⟨z0, hz0, hxz⟩ := exists_nearest Ω hd1 x
  -- energy
  have hE := henergy B hB z0 hz0 (δ / 2) (half_pos hδ0) φ h₀ hφ hφ0 heq
    hh₀.continuous.aestronglyMeasurable (hh₀m.mono_measure Measure.restrict_le_self)
    (fun y _ hy => by
      refine hh₀0 y (le_of_not_gt fun h => hy ?_)
      rw [mem_ball]
      have := dist_triangle y x z0
      linarith) hh₀r
  have hgradm : MemLp (gradVec φ) (exponent 2) (volume.restrict Ω.interior) :=
    memLp_of_continuousOn hcpt subset_closure hmeas (continuousOn_gradVec hφ)
  refine ⟨⟨hgradm, hE.1.trans ?_⟩, fun y hy hxy => ?_⟩
  · have h1 : CE ≤ C := by
      rw [hC]
      have h2 : 0 ≤ (d * m : ℝ) * ((d * m : ℝ) * K6) + 128 * K6 + (d * m : ℝ) * K6 := by positivity
      linarith
    exact mul_le_mul h1 (by linarith) (by positivity) hC0.le
  set r := Dist.dist x y with hr
  have hr0 : 0 < r := by linarith
  have hrR : r ≤ R := by
    have := dist_le_diam_of_mem hcpt.isBounded (subset_closure hx) hy
    linarith
  obtain ⟨g, ρ, N, hN0, hρ, hg, hN, hgS, hg1, hlow, hgz, hup⟩ :=
    exists_bump_load Ω hφ y (a := r / 32) (b := r / 24) (by positivity) (by linarith)
  obtain ⟨ψ, hψ, hψeq, hψ0, -⟩ := hsolve Ω ell (fun _ => adj B) hd (elliptic_adj hB)
    (fun _ _ _ _ => ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩) g 0 hgS
    ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
  have hψ0' : ∀ p ∈ Ω.boundary, ψ p = 0 := fun p hp => hψ0 hp
  have hdual : N ≤ ∫ z in Ω.interior, ‖ψ z‖ * ‖h₀ z‖ := by
    have h1 := pairing Ω hd B hψ hφ hψ0'
    have h2 := pairing Ω hd (adj B) hφ hψ hφ0
    have h3 : (∫ z in Ω.interior, inner ℝ (φ z) (g z)) =
        ∫ z in Ω.interior, inner ℝ (ψ z) (h₀ z) := by
      have e1 : (∫ z in Ω.interior, inner ℝ (φ z) (ellipticOp (fun _ => adj B) ψ z)) =
          ∫ z in Ω.interior, inner ℝ (φ z) (g z) :=
        setIntegral_congr_fun hmeas fun z hz => by simp only [hψeq hz]
      have e2 : (∫ z in Ω.interior, inner ℝ (ψ z) (ellipticOp (fun _ => B) φ z)) =
          ∫ z in Ω.interior, inner ℝ (ψ z) (h₀ z) :=
        setIntegral_congr_fun hmeas fun z hz => by simp only [heq hz]
      rw [← e1, h2, ← e2, h1]
      exact setIntegral_congr_fun hmeas fun z _ => pair_adj B φ ψ z
    refine hlow.trans (h3.le.trans ((le_abs_self _).trans ?_))
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ?_ (Eventually.of_forall fun z => norm_inner_le_norm _ _)
    exact (((continuousOn_of_smoothNear hψ).norm.mul
      hh₀.continuous.norm.continuousOn).integrableOn_compact hcpt).mono_set subset_closure
  -- energy for the adjoint solution
  have hgr : ∀ z, r / 24 ≤ Dist.dist z y → g z = 0 := hgz
  have hEψ := henergy (adj B) (elliptic_adj hB) z0 hz0 r hr0 ψ g hψ hψ0' hψeq
    (memLp_of_continuousOn hcpt subset_closure hmeas
      (continuousOn_of_smoothNear hgS)).aestronglyMeasurable
    (memLp_of_continuousOn hcpt subset_closure hmeas (continuousOn_of_smoothNear hgS))
    (fun z _ hz => by
      refine hgr z (le_of_not_gt fun h => hz ?_)
      rw [mem_ball]
      have h1 := dist_triangle z y z0
      have h2 := dist_triangle y x z0
      rw [dist_comm y x] at h2
      linarith) hg1
  have hBadj : ∀ i j α β, |adj B i j α β| ≤ M := fun i j α β => hBM j i β α
  set a : ℝ := √(r ^ d) with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 (pow_pos hr0 d)
  have haa : a ^ 2 = r ^ d := Real.sq_sqrt (pow_nonneg hr0.le d)
  have hsqrt : ∀ c : ℝ, 0 ≤ c → √((c * r) ^ d) = √(c ^ d) * a := fun c hc => by
    rw [mul_pow, Real.sqrt_mul (pow_nonneg hc d)]
  set Nψ := normLp 2 (volume.restrict (Ω.interior ∩ ball x (3 / 4 * r))) ψ with hNψ
  have hNψb : Nψ ≤ 16 * CE * r ^ 2 := by
    have hsub : Ω.interior ∩ ball x (3 / 4 * r) ⊆ Ω.interior ∩ ball z0 (4 * r) := by
      refine inter_subset_inter_right _ (ball_subset_ball' ?_)
      linarith
    have h1 : Nψ ≤ normLp 2 (volume.restrict (Ω.interior ∩ ball z0 (4 * r))) ψ := by
      refine normLp_mono (Measure.restrict_mono hsub le_rfl) ?_
      exact memLp_of_continuousOn hcpt (inter_subset_left.trans subset_closure)
        (hmeas.inter measurableSet_ball) (continuousOn_of_smoothNear hψ)
    refine h1.trans (hEψ.2.trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg r)
  have hψloc : ∀ q ∈ closure Ω.interior, q ∈ ball x (r / 2) →
      ‖ψ q‖ ≤ K3 * r ^ 2 / a ∧ ‖fderiv ℝ ψ q‖ ≤ K3 * r / a := by
    intro q hq hqx
    have h := hloc (adj B) (elliptic_adj hB) hBadj x (subset_closure hx) (3 / 4 * r)
      (by positivity) (by linarith) ψ hψ hψ0' (fun z hz => by
        rw [hψeq hz.1]
        refine hgr z ?_
        have h1 := mem_ball.1 hz.2
        have h2 := dist_triangle x z y
        rw [dist_comm x z] at h2
        linarith) q hq (by
          have e : 2 * (3 / 4 * r) / 3 = r / 2 := by ring
          rwa [e])
    rw [hsqrt (3 / 4) (by norm_num), ← ha34, ← hNψ] at h
    constructor
    · refine h.1.trans ?_
      calc CL * (a34 * a)⁻¹ * Nψ ≤ CL * (a34 * a)⁻¹ * (16 * CE * r ^ 2) :=
            mul_le_mul_of_nonneg_left hNψb (by positivity)
        _ = (CL * (16 * CE) / a34) * r ^ 2 / a := by field_simp
        _ ≤ K3 * r ^ 2 / a := by
          gcongr
          exact le_add_of_nonneg_left (by positivity)
    · refine h.2.trans ?_
      calc CL * (3 / 4 * r * (a34 * a))⁻¹ * Nψ
          ≤ CL * (3 / 4 * r * (a34 * a))⁻¹ * (16 * CE * r ^ 2) :=
            mul_le_mul_of_nonneg_left hNψb (by positivity)
        _ = (CL * (16 * CE) / (3 / 4 * a34)) * r / a := by field_simp
        _ ≤ K3 * r / a := by
          gcongr
          exact le_add_of_nonneg_right (by positivity)
  have hψsmall : ∀ q ∈ Ω.interior, q ∈ ball x (δ / 4) → ‖ψ q‖ ≤ K4 * δ * r / a := by
    intro q hq hqx
    have hqx' := mem_ball.1 hqx
    have hqr : q ∈ ball x (r / 2) := by
      rw [mem_ball]
      linarith
    rcases le_or_gt (r / 8) δ with h | h
    · refine (hψloc q (subset_closure hq) hqr).1.trans ?_
      rw [hK4]
      refine div_le_div_of_nonneg_right ?_ ha0.le
      have h1 : r ^ 2 ≤ 8 * δ * r := by nlinarith only [h, hr0]
      exact (mul_le_mul_of_nonneg_left h1 hK30.le).trans (le_of_eq (by ring))
    · have hqδ : Ω.dist q ≤ 5 * δ / 4 := by
        have := dist_le_add Ω q x
        rw [← hδ] at this
        linarith
      have h1 := norm_le_mul_dist Ω hd1 hψ hψ0' (subset_closure hq) (G := K3 * r / a)
        (fun z hz hzq => by
          refine (hψloc z hz ?_).2
          rw [mem_ball]
          have h1 := mem_closedBall.1 hzq
          have h2 := dist_triangle z q x
          linarith)
      refine h1.trans ?_
      refine (mul_le_mul_of_nonneg_left hqδ (by positivity)).trans ?_
      rw [hK4, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ ha0.le
      have : 0 ≤ K3 * r * δ := by positivity
      nlinarith only [this]
  set b : ℝ := √(δ ^ d) with hb
  have hb0 : 0 < b := Real.sqrt_pos.2 (pow_pos hδ0 d)
  have hNb : N ≤ K5 * δ * b * r / a := by
    set U : Set (Point d) := Ω.interior ∩ ball x (δ / 4) with hU
    have hUc : U ⊆ closure Ω.interior := inter_subset_left.trans subset_closure
    have hUm : MeasurableSet U := hmeas.inter measurableSet_ball
    have h1 : (∫ z in Ω.interior, ‖ψ z‖ * ‖h₀ z‖) = ∫ z in U, ‖ψ z‖ * ‖h₀ z‖ := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hmeas inter_subset_left
        fun z hz => ?_
      rw [hh₀0 z (le_of_not_gt fun h => hz.2 ⟨hz.1, h⟩), norm_zero, mul_zero]
    have hψU : MemLp ψ (exponent 2) (volume.restrict U) :=
      memLp_of_continuousOn hcpt hUc hUm (continuousOn_of_smoothNear hψ)
    have h2 := integral_mul_le hψU (hh₀m.mono_measure (Measure.restrict_le_self (s := U)))
    have h3 : normLp 2 (volume.restrict U) h₀ ≤ 1 :=
      (normLp_mono Measure.restrict_le_self hh₀m).trans hh₀1
    have h4 : normLp 2 (volume.restrict U) ψ ≤ (K4 * δ * r / a) * √(volume.real U) := by
      refine normLp_le_of_bound ?_ hUm hψU.aestronglyMeasurable (by positivity)
        (fun z hz => hψsmall z hz.1 hz.2)
      exact ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right)
    have h5 : √(volume.real U) ≤ b * om := by
      rw [hb, hom, ← Real.sqrt_mul (pow_nonneg hδ0.le d)]
      refine Real.sqrt_le_sqrt ?_
      refine (measureReal_mono inter_subset_right measure_ball_lt_top.ne).trans ?_
      rw [volume_real_ball hd1 x (by positivity)]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by linarith) d) measureReal_nonneg
    calc N ≤ ∫ z in Ω.interior, ‖ψ z‖ * ‖h₀ z‖ := hdual
      _ ≤ normLp 2 (volume.restrict U) ψ * normLp 2 (volume.restrict U) h₀ := h1.le.trans h2
      _ ≤ ((K4 * δ * r / a) * (b * om)) * 1 :=
        mul_le_mul (h4.trans (mul_le_mul_of_nonneg_left h5 (by positivity))) h3
          (normLp_nonneg' _) (by positivity)
      _ = (K4 * om) * (δ * b * r / a) := by ring
      _ ≤ K5 * (δ * b * r / a) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
      _ = K5 * δ * b * r / a := by ring
  -- local bounds for the solution near `y`
  set Nφ := normLp 2 (volume.restrict (Ω.interior ∩ ball y (r / 32))) φ with hNφ
  have hNφb : Nφ ≤ K5 * δ * b * r / a := hup.trans hNb
  set X : ℝ := δ * b / r ^ d with hX
  have hX0 : 0 < X := by
    have := pow_pos hr0 d
    positivity
  have hφloc : ∀ q ∈ closure Ω.interior, q ∈ ball y (r / 48) →
      ‖φ q‖ ≤ K6 * X * r ∧ ‖fderiv ℝ φ q‖ ≤ K6 * X := by
    intro q hq hqy
    have h := hloc B hB hBM y hy (r / 32) (by positivity) (by linarith) φ hφ hφ0 (fun z hz => by
        rw [heq hz.1]
        refine hh₀0 z ?_
        have h1 := mem_ball.1 hz.2
        have h2 := dist_triangle x z y
        rw [dist_comm x z] at h2
        linarith) q hq (by
          refine ball_subset_ball ?_ hqy
          linarith)
    have e32 : r / 32 = 1 / 32 * r := by ring
    rw [← hNφ, e32, hsqrt (1 / 32) (by norm_num), ← ha32] at h
    constructor
    · refine h.1.trans ?_
      calc CL * (a32 * a)⁻¹ * Nφ ≤ CL * (a32 * a)⁻¹ * (K5 * δ * b * r / a) :=
            mul_le_mul_of_nonneg_left hNφb (by positivity)
        _ = (CL * K5 / a32) * X * r := by
          rw [hX, ← haa]
          field_simp
        _ ≤ K6 * X * r := by
          gcongr
          exact le_add_of_nonneg_left (by positivity)
    · refine h.2.trans ?_
      calc CL * (1 / 32 * r * (a32 * a))⁻¹ * Nφ
          ≤ CL * (1 / 32 * r * (a32 * a))⁻¹ * (K5 * δ * b * r / a) :=
            mul_le_mul_of_nonneg_left hNφb (by positivity)
        _ = (CL * K5 * (32 / a32)) * X := by
          rw [hX, ← haa]
          field_simp
        _ ≤ K6 * X := by
          gcongr
          exact le_add_of_nonneg_right (by positivity)
  have htarget : C * δ ^ (1 + (d : ℝ) / 2) * r ^ (-(d : ℝ)) = C * X := by
    rw [rpow_one_add_half hδ0, Real.rpow_neg hr0.le, Real.rpow_natCast, hX, hb]
    ring
  rw [htarget]
  have hyy : y ∈ ball y (r / 48) := mem_ball_self (by positivity)
  constructor
  · refine (norm_gradVec_le φ y).trans ?_
    refine (mul_le_mul_of_nonneg_left (hφloc y hy hyy).2 hdm).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hX0.le
    rw [hC]
    have h1 : (d * m : ℝ) * K6 ≤ (d * m : ℝ) * ((d * m : ℝ) * K6) + (d * m : ℝ) * K6 :=
      le_add_of_nonneg_left (by positivity)
    have h2 : 0 ≤ 128 * K6 := by positivity
    linarith
  · have hdy := dist_nonneg' Ω y
    have hfin : ∀ c : ℝ, c ≤ C → ‖φ y‖ ≤ c * X * Ω.dist y → ‖φ y‖ ≤ C * X * Ω.dist y :=
      fun c hc h => h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc hX0.le) hdy)
    have h0 : 0 ≤ CE + (d * m : ℝ) * ((d * m : ℝ) * K6) := by positivity
    have h1 : 0 ≤ (d * m : ℝ) * K6 := by positivity
    rcases le_or_gt (r / 128) (Ω.dist y) with h | h
    · refine hfin (128 * K6) (by rw [hC]; linarith) ?_
      refine (hφloc y hy hyy).1.trans ?_
      have h2 : r ≤ 128 * Ω.dist y := by linarith
      exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq (by ring))
    · have h2 := norm_le_mul_dist Ω hd1 hφ hφ0 hy (G := K6 * X) (fun z hz hzy => by
        refine (hφloc z hz ?_).2
        rw [mem_ball]
        have := mem_closedBall.1 hzy
        linarith)
      refine hfin K6 ?_ h2
      rw [hC]
      have h3 : 0 ≤ 127 * K6 := by positivity
      linarith

end BoundaryLayers.ExpBulk

namespace BoundaryLayers

/-- Expansion paper, Lemma 5.1. -/
public theorem Expansion.AdjointBound.of_inputs (hlocal : Expansion.DomainLocal.Stmt)
    (hsolve : Expansion.DomainSolve.Stmt) : Expansion.AdjointBound.Stmt :=
  ExpBulk.adjoint_bound hlocal hsolve

end BoundaryLayers
