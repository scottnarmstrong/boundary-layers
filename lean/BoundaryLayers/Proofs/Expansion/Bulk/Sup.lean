/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.Bulk.Adjoint
public import BoundaryLayers.Proofs.Expansion.Bulk.Dyadic
public import BoundaryLayers.Proofs.Found.LocalPointwiseEstimates.Assembly
public import BoundaryLayers.Proofs.Found.UnitBallWitnessAndSupportingCaps.Main

/-! The supremum of the solution for a source which is large near the boundary.
Expansion paper, Proposition 5.2. -/

open MeasureTheory Set Filter Metric
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.ExpBulk

variable {d m : ℕ} (Ω : SmoothDomain d)

/-- Green's identity with the cut-off, for `v` with boundary values and `φ` without. -/
private theorem split_cut {χ : Point d → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ Ω.interior) (B : Tensor d m) {v φ : Field d m}
    (hv : SmoothNear (closure Ω.interior) v) (hφ : SmoothNear (closure Ω.interior) φ) :
    (∫ y in Ω.interior, χ y * inner ℝ (v y) (ellipticOp (fun _ => adj B) φ y)) =
      (∫ y in Ω.interior, χ y * inner ℝ (φ y) (ellipticOp (fun _ => B) v y)) +
      (∫ y in Ω.interior,
        ∑ i, fderiv ℝ χ y (basis i) * inner ℝ (v y) (flux (fun _ => adj B) φ i y)) -
      ∫ y in Ω.interior,
        ∑ i, fderiv ℝ χ y (basis i) * inner ℝ (φ y) (flux (fun _ => B) v i y) := by
  have hcpt := isCompact_closure_interior Ω
  have hint : ∀ f : Point d → ℝ, ContinuousOn f (closure Ω.interior) →
      Integrable f (volume.restrict Ω.interior) :=
    fun f hf => (hf.integrableOn_compact hcpt).mono_set subset_closure
  have cχ : ContinuousOn χ (closure Ω.interior) := hχ.continuous.continuousOn
  have cQ : ∀ (A : Tensor d m) (w u : Field d m), SmoothNear (closure Ω.interior) w →
      SmoothNear (closure Ω.interior) u → Integrable (fun y =>
        ∑ i, fderiv ℝ χ y (basis i) * inner ℝ (w y) (flux (fun _ => A) u i y))
        (volume.restrict Ω.interior) := by
    intro A w u hw hu
    refine hint _ (continuousOn_finsetSum _ fun i _ => ?_)
    exact ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn.mul
      ((continuousOn_of_smoothNear hw).inner
        (continuousOn_of_smoothNear (smoothNear_flux A hu i)))
  have i1 := hint (fun y => χ y * pair (adj B) v φ y) (cχ.mul (continuousOn_pair _ hv hφ))
  have i2 := hint (fun y => χ y * pair B φ v y) (cχ.mul (continuousOn_pair _ hφ hv))
  rw [green_cut Ω hχ hχc hχs (adj B) hv hφ, green_cut Ω hχ hχc hχs B hφ hv,
    integral_add i1 (cQ (adj B) v φ hv hφ), integral_add i2 (cQ B φ v hφ hv)]
  have : (fun y => χ y * pair (adj B) v φ y) = fun y => χ y * pair B φ v y := by
    funext y
    rw [pair_adj]
  rw [this]
  ring

private theorem source_bound {τ t : ℝ} (hτ : 0 < τ) (ht : 0 < t) :
    τ / (τ + t) ^ 3 ≤ (t ^ 2)⁻¹ := by
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h1 : t ^ 2 ≤ (τ + t) ^ 2 := pow_le_pow_left₀ ht.le (by linarith) 2
  calc τ * t ^ 2 ≤ (τ + t) * (τ + t) ^ 2 :=
        mul_le_mul (by linarith) h1 (sq_nonneg t) (by positivity)
    _ = (τ + t) ^ 3 := by ring

private theorem rpow_one_add_half' {t : ℝ} (ht : 0 < t) (n : ℕ) :
    t ^ (1 + (n : ℝ) / 2) = t * √(t ^ n) := by
  rw [Real.rpow_add ht, Real.rpow_one, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul ht.le]
  ring_nf

/-- The duality estimate: the solution tested with loads near `x`. -/
private theorem exists_duality (hsolve : Expansion.DomainSolve.Stmt)
    (hadj : Expansion.AdjointBound.Stmt) (hd : 2 ≤ d) (ell M : ℝ) (hell : 0 < ell) (hM : 0 ≤ M)
    (m : ℕ) :
    ∃ C > 0, ∀ B : Tensor d m, Elliptic ell (fun _ => B) → (∀ i j α β, |B i j α β| ≤ M) →
    ∀ (τ Θ : ℝ) (F v : Field d m), 0 < τ → 0 ≤ Θ →
      SmoothNear (closure Ω.interior) v →
      EqOn (ellipticOp (fun _ => B) v) F Ω.interior → (∀ p ∈ Ω.boundary, ‖v p‖ ≤ Θ) →
      (∀ y ∈ Ω.interior, ‖F y‖ ≤ Θ * (τ / (τ + Ω.dist y) ^ 3)) →
      ∀ x ∈ Ω.interior, ∀ h₀ : Field d m, ContDiff ℝ ∞ h₀ →
        tsupport h₀ ⊆ ball x (Ω.dist x / 4) → normLp 2 volume h₀ ≤ 1 →
        (∫ y in Ω.interior, inner ℝ (v y) (h₀ y)) ≤ C * Θ * √(Ω.dist x ^ d) := by
  have hd1 : 1 ≤ d := by omega
  have hcpt := isCompact_closure_interior Ω
  have hmeas := (Collar.isOpen_domain Ω).measurableSet
  obtain ⟨CA, hCA, hA⟩ := hadj Ω hd ell M hell hM
  obtain ⟨CP, hCP, hP⟩ := Expansion.DomainPoincare.proof Ω hd
  obtain ⟨CS, hCS, hstrip⟩ := exists_strip_ball Ω hd
  obtain ⟨Cm, hCm, hmass⟩ := exists_mass Ω hd
  obtain ⟨col⟩ := Expansion.CollarExists.proof Ω hd
  obtain ⟨L, hL0, hL⟩ := exists_fderiv_cut Ω hd1
  obtain ⟨KV, hKV, hvol⟩ := exists_strip_volume Ω hd
  set om : ℝ := √(volume.real (ball (0 : Point d) 1)) with hom
  have hom0 : 0 ≤ om := Real.sqrt_nonneg _
  set C1 : ℝ := 8 * CP * CA * om + 2 ^ (d + 1) * (CA * Cm) with hC1
  set C3 : ℝ := d * L * (d * m * m * M) * (CA * (2 ^ (d + 1) * (3 * CS))) with hC3
  have hC10 : 0 < C1 := by
    have : 0 ≤ 8 * CP * CA * om := by positivity
    have : 0 < 2 ^ (d + 1) * (CA * Cm) := by positivity
    linarith
  have hC30 : 0 ≤ C3 := by positivity
  refine ⟨C1 + C3, by linarith, ?_⟩
  intro B hB hBM τ Θ F v hτ hΘ hv heq hvb hF x hx h₀ hh₀ hsupp hh₀1
  set δ := Ω.dist x with hδ
  have hδ0 : 0 < δ := dist_pos Ω hd1 hx
  set b : ℝ := √(δ ^ d) with hb
  have hb0 : 0 < b := Real.sqrt_pos.2 (pow_pos hδ0 d)
  have hh₀S : SmoothNear (closure Ω.interior) h₀ :=
    ⟨univ, isOpen_univ, subset_univ _, hh₀.contDiffOn⟩
  have hBadj : ∀ i j α β, |adj B i j α β| ≤ M := fun i j α β => hBM j i β α
  obtain ⟨φ, hφ, hφeq, hφ0, -⟩ := hsolve Ω ell (fun _ => adj B) hd (elliptic_adj hB)
    (fun _ _ _ _ => ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩) h₀ 0 hh₀S
    ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
  have hφ0' : ∀ p ∈ Ω.boundary, φ p = 0 := fun p hp => hφ0 hp
  obtain ⟨hφL, hφpt⟩ := hA (adj B) (elliptic_adj hB) hBadj x hx h₀ φ hh₀ hsupp hh₀1 hφ hφeq hφ0
  have hpow : δ ^ (1 + (d : ℝ) / 2) = δ * b := rpow_one_add_half' hδ0 d
  have hφpt' : ∀ y ∈ closure Ω.interior, δ / 2 ≤ Dist.dist x y →
      ‖gradVec φ y‖ ≤ CA * b * (δ * (Dist.dist x y ^ d)⁻¹) ∧
      ‖φ y‖ ≤ CA * b * (δ * (Dist.dist x y ^ d)⁻¹ * Ω.dist y) := by
    intro y hy hxy
    have h := hφpt y hy hxy
    rw [← hδ, hpow, Real.rpow_neg dist_nonneg, Real.rpow_natCast] at h
    exact ⟨h.1.trans (le_of_eq (by ring)), h.2.trans (le_of_eq (by ring))⟩
  obtain ⟨z0, hz0, hxz⟩ := exists_nearest Ω hd1 x
  have hFc : ContinuousOn (ellipticOp (fun _ => B) v) (closure Ω.interior) :=
    continuousOn_ellipticOp B hv
  have hφc := continuousOn_of_smoothNear hφ
  have cprod : IntegrableOn (fun y => ‖φ y‖ * ‖ellipticOp (fun _ => B) v y‖) Ω.interior :=
    ((hφc.norm.mul hFc.norm).integrableOn_compact hcpt).mono_set subset_closure
  -- the volume integral
  have hT1 : (∫ y in Ω.interior, ‖φ y‖ * ‖ellipticOp (fun _ => B) v y‖) ≤ C1 * Θ * b := by
    set U : Set (Point d) := Ω.interior ∩ ball x (δ / 2) with hU
    set S : Set (Point d) := Ω.interior \ ball x (δ / 2) with hS
    have hUm : MeasurableSet U := hmeas.inter measurableSet_ball
    have hSm : MeasurableSet S := hmeas.diff measurableSet_ball
    have hsplit : (∫ y in U, ‖φ y‖ * ‖ellipticOp (fun _ => B) v y‖) +
        (∫ y in S, ‖φ y‖ * ‖ellipticOp (fun _ => B) v y‖) =
        ∫ y in Ω.interior, ‖φ y‖ * ‖ellipticOp (fun _ => B) v y‖ :=
      integral_inter_add_sdiff measurableSet_ball cprod
    have hin : (∫ y in U, ‖φ y‖ * ‖ellipticOp (fun _ => B) v y‖) ≤
        8 * CP * CA * om * Θ * b := by
      have hUc : U ⊆ closure Ω.interior := inter_subset_left.trans subset_closure
      have hsub : U ⊆ Ω.interior ∩ ball z0 (2 * δ) := by
        refine inter_subset_inter_right _ (ball_subset_ball' ?_)
        linarith
      have hφU : MemLp φ (exponent 2) (volume.restrict U) :=
        memLp_of_continuousOn hcpt hUc hUm hφc
      have hP' := hP (m := m) z0 hz0 (2 * δ) (by positivity) φ
        (smoothNear_mono hφ (closure_mono inter_subset_left)) (fun p hp => hφ0' p hp.1)
      have hφn : normLp 2 (volume.restrict U) φ ≤ CP * (2 * δ) * (CA * δ) := by
        refine (normLp_mono (Measure.restrict_mono hsub le_rfl)
          (memLp_of_continuousOn hcpt (inter_subset_left.trans subset_closure)
            (hmeas.inter measurableSet_ball) hφc)).trans (hP'.2.trans ?_)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (normLp_mono (Measure.restrict_mono inter_subset_left le_rfl) hφL.1).trans hφL.2
      have hFU : ∀ y ∈ U, ‖ellipticOp (fun _ => B) v y‖ ≤ Θ * (4 / δ ^ 2) := by
        intro y hy
        rw [heq hy.1]
        refine (hF y hy.1).trans (mul_le_mul_of_nonneg_left ?_ hΘ)
        have h1 : δ / 2 ≤ Ω.dist y := by
          have h2 := dist_le_add Ω x y
          have h3 := mem_ball'.1 hy.2
          linarith
        refine (source_bound hτ (lt_of_lt_of_le (half_pos hδ0) h1)).trans ?_
        refine (inv_anti₀ (by positivity) (pow_le_pow_left₀ (half_pos hδ0).le h1 2)).trans
          (le_of_eq ?_)
        field_simp
        ring
      have hUfin : volume U ≠ (⊤ : ℝ≥0∞) :=
        ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right)
      have hsq : √(volume.real U) ≤ b * om := by
        rw [hb, hom, ← Real.sqrt_mul (pow_nonneg hδ0.le d)]
        refine Real.sqrt_le_sqrt ?_
        refine (measureReal_mono inter_subset_right measure_ball_lt_top.ne).trans ?_
        rw [volume_real_ball hd1 x (by positivity)]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (by linarith) d) measureReal_nonneg
      have hFm : MemLp (ellipticOp (fun _ => B) v) (exponent 2) (volume.restrict U) :=
        memLp_of_continuousOn hcpt hUc hUm hFc
      have hFn : normLp 2 (volume.restrict U) (ellipticOp (fun _ => B) v) ≤
          Θ * (4 / δ ^ 2) * (b * om) :=
        (normLp_le_of_bound hUfin hUm hFm.aestronglyMeasurable (by positivity) hFU).trans
          (mul_le_mul_of_nonneg_left hsq (by positivity))
      refine (integral_mul_le hφU hFm).trans ((mul_le_mul hφn hFn (normLp_nonneg' _)
        (by positivity)).trans (le_of_eq ?_))
      field_simp
      ring
    have hout : (∫ y in S, ‖φ y‖ * ‖ellipticOp (fun _ => B) v y‖) ≤
        2 ^ (d + 1) * (CA * Cm) * Θ * b := by
      have hSΩ : S ⊆ Ω.interior := sdiff_subset
      have hfar : ∀ y ∈ S, δ / 2 ≤ Dist.dist x y := fun y hy =>
        not_lt.1 (mem_ball'.not.1 hy.2)
      set c : ℝ := CA * b * Θ with hc
      have hc0 : 0 ≤ c := by positivity
      have h := integral_annuli Ω hd1 hSm hSΩ x (δ := δ) (Q := c * Cm) hδ0 (by positivity)
        (g := fun y => ‖φ y‖ * ‖ellipticOp (fun _ => B) v y‖)
        (h := fun y => c * source Ω τ y) (fun y _ => by positivity)
        (fun y _ => mul_nonneg hc0 (source_nonneg Ω hτ y))
        ((integrableOn_source Ω hτ hSΩ).const_mul c) (fun y hy => by
          refine ⟨hfar y hy, ?_⟩
          have hyc := subset_closure (s := Ω.interior) hy.1
          have h1 := (hφpt' y hyc (hfar y hy)).2
          have h2 : ‖ellipticOp (fun _ => B) v y‖ ≤ Θ * (τ / (τ + Ω.dist y) ^ 3) := by
            rw [heq hy.1]
            exact hF y hy.1
          have hdy := dist_nonneg' Ω y
          have h3 : 0 ≤ CA * b * (δ * (Dist.dist x y ^ d)⁻¹ * Ω.dist y) := by
            have := dist_nonneg (x := x) (y := y)
            positivity
          refine (mul_le_mul h1 h2 (norm_nonneg _) h3).trans (le_of_eq ?_)
          rw [hc]
          unfold source
          ring) (fun R hR => by
          rw [integral_const_mul, mul_assoc c]
          refine mul_le_mul_of_nonneg_left ?_ hc0
          refine le_trans ?_ (hmass x τ R hτ hR)
          exact setIntegral_mono_set (integrableOn_source Ω hτ inter_subset_left)
            (Eventually.of_forall fun y => source_nonneg Ω hτ y)
            (Eventually.of_forall (inter_subset_inter_left _ hSΩ)))
      exact h.trans (le_of_eq (by rw [hc]; ring))
    rw [← hsplit, hC1]
    refine (add_le_add hin hout).trans (le_of_eq (by ring))
  -- crude bounds, used only in the limit
  obtain ⟨Gv, hGv⟩ := hcpt.exists_bound_of_continuousOn (continuousOn_fderiv_of_smoothNear hv)
  obtain ⟨Gφ, hGφ⟩ := hcpt.exists_bound_of_continuousOn (continuousOn_fderiv_of_smoothNear hφ)
  have c3 : ContinuousOn (fun y => ∑ i, ‖flux (fun _ => B) v i y‖) (closure Ω.interior) :=
    continuousOn_finsetSum _ fun i _ => (continuousOn_of_smoothNear (smoothNear_flux B hv i)).norm
  obtain ⟨M3, hM3⟩ := hcpt.exists_bound_of_continuousOn c3
  have hxc := subset_closure (s := Ω.interior) hx
  have hGv0 : 0 ≤ Gv := (norm_nonneg _).trans (hGv x hxc)
  have hGφ0 : 0 ≤ Gφ := (norm_nonneg _).trans (hGφ x hxc)
  have hM30 : 0 ≤ M3 := (norm_nonneg _).trans (hM3 x hxc)
  set K2 : ℝ := L * (2 * Gφ) * M3 * (KV * 3) with hK2
  set K3 : ℝ := C3 * (2 * Gv) * b with hK3
  have hK20 : 0 ≤ K2 := by positivity
  have hK30 : 0 ≤ K3 := by positivity
  have key : ∀ s : ℝ, 0 < s → s < col.radius → 6 * s ≤ δ →
      (∫ y in Ω.interior, inner ℝ (v y) (h₀ y)) ≤ (C1 + C3) * Θ * b + (K2 + K3) * s := by
    intro s hs hsr hsδ
    have hχ := contDiff_cut Ω col hd1 hs hsr
    have hχc := hasCompactSupport_cut Ω hs
    have hχs := tsupport_cut_subset Ω hs
    have hid : (∫ y in Ω.interior, inner ℝ (v y) (h₀ y)) =
        ∫ y in Ω.interior, cut Ω s y * inner ℝ (v y) (ellipticOp (fun _ => adj B) φ y) := by
      refine setIntegral_congr_fun hmeas fun y hy => ?_
      change inner ℝ (v y) (h₀ y) =
        cut Ω s y * inner ℝ (v y) (ellipticOp (fun _ => adj B) φ y)
      rw [hφeq hy]
      by_cases h : h₀ y = 0
      · rw [h, inner_zero_right, mul_zero]
      have h1 := mem_ball'.1 (hsupp (subset_tsupport _ h))
      have h2 := dist_le_add Ω x y
      rw [cut_eq_one Ω hd1 hs hy (by linarith), one_mul]
    rw [hid, split_cut Ω hχ hχc hχs B hv hφ]
    have hdcut : ∀ y, ∀ i : Fin d, |fderiv ℝ (cut Ω s) y (basis i)| ≤ L / s := by
      intro y i
      have := (fderiv ℝ (cut Ω s) y).le_opNorm (basis i)
      rw [norm_basis, mul_one, Real.norm_eq_abs] at this
      exact this.trans (hL s hs y).1
    have hQ : ∀ (w : Field d m) (u : Fin d → Value m) (y : Point d) (W : ℝ), ‖w y‖ ≤ W →
        |∑ i, fderiv ℝ (cut Ω s) y (basis i) * inner ℝ (w y) (u i)| ≤
          L / s * W * ∑ i : Fin d, ‖u i‖ := by
      intro w u y W hW
      have hW0 : 0 ≤ W := (norm_nonneg _).trans hW
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul, mul_assoc]
      exact mul_le_mul (hdcut y i) ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right hW (norm_nonneg _))) (abs_nonneg _) (div_nonneg hL0 hs.le)
    -- where the gradient of the cut-off does not vanish
    have hsupp' : ∀ y, fderiv ℝ (cut Ω s) y ≠ 0 → Ω.dist y ≤ 2 * s := fun y h =>
      ((hL s hs y).2 h).2
    have hP1 : (∫ y in Ω.interior, cut Ω s y * inner ℝ (φ y) (ellipticOp (fun _ => B) v y)) ≤
        C1 * Θ * b := by
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le cprod (Eventually.of_forall fun y => ?_)).trans hT1
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cut_nonneg Ω s y)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (cut_le_one Ω s y)).trans
        (abs_real_inner_le_norm _ _)
    have hP3 : |∫ y in Ω.interior,
        ∑ i, fderiv ℝ (cut Ω s) y (basis i) * inner ℝ (φ y) (flux (fun _ => B) v i y)| ≤
        K2 * s := by
      refine (norm_setIntegral_le_strip Ω (t := 3 * s) (c := L * (2 * Gφ) * M3)
        fun y hy => ?_).trans ?_
      swap
      · rw [hK2]
        refine (mul_le_mul_of_nonneg_left (hvol _ (by positivity)) (by positivity)).trans
          (le_of_eq (by ring))
      have hyc := subset_closure (s := Ω.interior) hy
      by_cases hf : fderiv ℝ (cut Ω s) y = 0
      · simp only [hf, zero_apply, zero_mul, Finset.sum_const_zero, abs_zero]
        exact indicator_apply_nonneg fun _ => by positivity
      have hys : y ∈ strip Ω (3 * s) := ⟨hy, by have := hsupp' y hf; linarith⟩
      rw [indicator_of_mem hys]
      have hφy : ‖φ y‖ ≤ Gφ * (2 * s) :=
        (norm_le_mul_dist Ω hd1 hφ hφ0' hyc fun z hz _ => hGφ z hz).trans
          (mul_le_mul_of_nonneg_left (hsupp' y hf) hGφ0)
      refine (hQ φ (fun i => flux (fun _ => B) v i y) y _ hφy).trans ?_
      have h3 : ∑ i, ‖flux (fun _ => B) v i y‖ ≤ M3 := (le_abs_self _).trans (hM3 y hyc)
      refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_)
      field_simp
    have hP2 : (∫ y in Ω.interior,
        ∑ i, fderiv ℝ (cut Ω s) y (basis i) * inner ℝ (v y) (flux (fun _ => adj B) φ i y)) ≤
        C3 * Θ * b + K3 * s := by
      set W : ℝ := Θ + Gv * (2 * s) with hW
      have hW0 : 0 ≤ W := by positivity
      set c : ℝ := d * L * (d * m * m * M) * W / s with hc
      have hc0 : 0 ≤ c := by positivity
      set S : Set (Point d) := strip Ω (3 * s) with hS
      have hSm : MeasurableSet S := measurableSet_strip Ω _
      have hSΩ : S ⊆ Ω.interior := fun y hy => hy.1
      have hgm : IntegrableOn (fun y => ‖gradVec φ y‖) S :=
        ((continuousOn_gradVec hφ).norm.integrableOn_compact hcpt).mono_set
          (hSΩ.trans subset_closure)
      have hfar : ∀ y ∈ S, δ / 2 ≤ Dist.dist x y := by
        intro y hy
        have h1 := dist_le_add Ω x y
        have h2 := hy.2
        linarith
      have hSfin : volume S ≠ (⊤ : ℝ≥0∞) :=
        ne_top_of_le_ne_top (volume_interior_ne_top Ω) (measure_mono hSΩ)
      have hann : (∫ y in S, ‖gradVec φ y‖) ≤ 2 ^ (d + 1) * (CA * b * (CS * (3 * s))) := by
        refine integral_annuli Ω hd1 hSm hSΩ x (δ := δ) (h := fun _ => CA * b) hδ0
          (by positivity) (fun y _ => norm_nonneg _) (fun _ _ => by positivity)
          (integrableOn_const hSfin) (fun y hy => ?_) (fun R hR => ?_)
        · refine ⟨hfar y hy, ?_⟩
          refine (hφpt' y (subset_closure (hSΩ hy)) (hfar y hy)).1.trans (le_of_eq (by ring))
        · rw [setIntegral_const, smul_eq_mul]
          refine (mul_le_mul_of_nonneg_right (hstrip x R (3 * s) hR (by positivity))
            (by positivity)).trans (le_of_eq (by ring))
      have hbound : ∀ y ∈ Ω.interior,
          ‖∑ i, fderiv ℝ (cut Ω s) y (basis i) * inner ℝ (v y) (flux (fun _ => adj B) φ i y)‖ ≤
          S.indicator (fun y => c * ‖gradVec φ y‖) y := by
        intro y hy
        have hyc := subset_closure (s := Ω.interior) hy
        rw [Real.norm_eq_abs]
        by_cases hf : fderiv ℝ (cut Ω s) y = 0
        · simp only [hf, zero_apply, zero_mul, Finset.sum_const_zero, abs_zero]
          exact indicator_apply_nonneg fun _ => mul_nonneg hc0 (norm_nonneg _)
        have hys : y ∈ S := ⟨hy, by have := hsupp' y hf; linarith⟩
        rw [indicator_of_mem hys]
        have hvy : ‖v y‖ ≤ W := by
          obtain ⟨p, hp, hpd⟩ := exists_nearest Ω hd1 y
          have hsub := closedBall_subset Ω hd1 hy
          have h := (convex_closedBall y (Ω.dist y)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
            (f := v) (C := Gv) (x := p) (y := y)
            (fun z hz => differentiableAt_of_smoothNear hv (hsub hz))
            (fun z hz => hGv z (hsub hz))
            (by rw [mem_closedBall, dist_comm, hpd]) (mem_closedBall_self (dist_nonneg' Ω y))
          rw [← dist_eq_norm y p, hpd] at h
          have h1 := norm_le_norm_add_norm_sub' (v y) (v p)
          have h2 := mul_le_mul_of_nonneg_left (hsupp' y hf) hGv0
          have h3 := hvb p hp
          linarith
        refine (hQ v (fun i => flux (fun _ => adj B) φ i y) y _ hvy).trans ?_
        have h3 : ∑ i, ‖flux (fun _ => adj B) φ i y‖ ≤
            ∑ _i : Fin d, (d * m * m * M : ℝ) * ‖gradVec φ y‖ :=
          Finset.sum_le_sum fun i _ => norm_flux_le hM hBadj φ i y
        refine (mul_le_mul_of_nonneg_left h3 (mul_nonneg (div_nonneg hL0 hs.le) hW0)).trans
          (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc]
        ring
      have hint : Integrable (S.indicator fun y => c * ‖gradVec φ y‖)
          (volume.restrict Ω.interior) := by
        refine Integrable.indicator ?_ hSm
        exact (((continuousOn_gradVec hφ).norm.integrableOn_compact hcpt).mono_set
          subset_closure).const_mul c
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le hint
        (by filter_upwards [ae_restrict_mem hmeas] with y hy using hbound y hy)).trans ?_
      rw [setIntegral_indicator hSm, inter_eq_self_of_subset_right hSΩ, integral_const_mul]
      refine (mul_le_mul_of_nonneg_left hann hc0).trans (le_of_eq ?_)
      rw [hc, hW, hK3, hC3]
      field_simp
    have h3 := (abs_le.1 hP3).1
    linear_combination hP1 + hP2 + h3
  refine le_of_forall_pos_le_add fun e he => ?_
  set K : ℝ := K2 + K3 + 1 with hK
  have hK0 : 0 < K := by positivity
  set s : ℝ := min (min (col.radius / 2) (δ / 6)) (e / K) with hs
  have hs0 : 0 < s := lt_min (lt_min (half_pos col.radius_pos) (by positivity)) (div_pos he hK0)
  have h1 := key s hs0
    (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self col.radius_pos))
    (by
      have : s ≤ δ / 6 := (min_le_left _ _).trans (min_le_right _ _)
      linarith)
  have h2 : s * K ≤ e := (le_div_iff₀ hK0).1 (min_le_right _ _)
  have h3 : (K2 + K3) * s ≤ e := by
    refine le_trans ?_ h2
    rw [mul_comm s, hK]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hs0.le
  linarith

/-- Proposition 5.2 from the solvability, Lemma 5.1 and the local estimates in the whole
space. -/
public theorem bulk_sup (hsolve : Expansion.DomainSolve.Stmt)
    (hadj : Expansion.AdjointBound.Stmt) : Expansion.BulkSup.Stmt := by
  intro d hd
  refine ⟨d + 5, fun {m} Ω ell M hell hM => ?_⟩
  have hd1 : 1 ≤ d := by omega
  have hcpt := isCompact_closure_interior Ω
  have hmeas := (Collar.isOpen_domain Ω).measurableSet
  obtain ⟨CD, hCD, hdual⟩ := exists_duality Ω hsolve hadj hd ell M hell hM m
  obtain ⟨Ω0, -⟩ := UnitBallDomain.proof d hd
  obtain ⟨CL, hCL, hloc⟩ := LocalSmoothEstimate.proof (m := m) Ω0 0 hd ell M hell hM
  set a : ℝ := √((1 / 8 : ℝ) ^ d) with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 (by positivity)
  set C : ℝ := 1 + CL * (CD / a + 1) with hC
  have hC0 : 0 < C := by positivity
  refine ⟨C, hC0, ?_⟩
  intro B hB hBM τ Θ F v hτ hΘ hF hv heq hvb hFb x hx
  have hτ0 := hτ.1
  rcases mem_boundary_or_interior Ω hx with hxi | hxb
  swap
  · refine (hvb x hxb).trans (le_mul_of_one_le_left hΘ ?_)
    rw [hC]
    exact le_add_of_nonneg_right (by positivity)
  set δ := Ω.dist x with hδ
  have hδ0 : 0 < δ := dist_pos Ω hd1 hxi
  set b : ℝ := √(δ ^ d) with hb
  have hb0 : 0 < b := Real.sqrt_pos.2 (pow_pos hδ0 d)
  have hF0 : ∀ y ∈ Ω.interior, ‖F y‖ ≤ Θ * (τ / (τ + Ω.dist y) ^ 3) := by
    intro y hy
    have := hFb 0 (Nat.zero_le _) y hy
    rwa [norm_iteratedFDeriv_zero] at this
  have hballx : closedBall x (3 * δ / 16) ⊆ Ω.interior :=
    (closedBall_subset_ball (by linarith)).trans (ball_subset Ω hxi)
  -- the duality with a load built from `v`
  obtain ⟨g, ρ, N, hN0, hρ, hg, hN, hgS, hg1, hlow, hgz, hup⟩ :=
    exists_bump_load Ω hv x (a := δ / 8) (b := 3 * δ / 16) (by positivity) (by linarith)
  have hρsupp : tsupport ρ = closedBall x (3 * δ / 16) := by
    rw [hρ]
    exact ContDiffBump.tsupport_eq _
  have hgsupp : tsupport g ⊆ closedBall x (3 * δ / 16) := by
    rw [← hρsupp, hg]
    exact (tsupport_smul_subset_right (fun _ => N⁻¹) (fun z => ρ z • v z)).trans
      (tsupport_smul_subset_left ρ v)
  have hgd : ContDiff ℝ ∞ g := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ closedBall x (3 * δ / 16)
    · have hyc := subset_closure (s := Ω.interior) (hballx hy)
      obtain ⟨U, hU, hSU, h⟩ := hgS
      exact h.contDiffAt (hU.mem_nhds (hSU hyc))
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 fun h => hy (hgsupp h))
  have hg0 : ∀ y ∉ Ω.interior, g y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => hy (hballx (hgsupp h))
  have hgn : normLp 2 volume g ≤ 1 := by
    have h1 : volume.restrict Ω.interior ≤ volume := Measure.restrict_le_self
    rw [normLp_two hgd.continuous.aestronglyMeasurable,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω.interior)
        (fun y hy => by rw [hg0 y hy, norm_zero, zero_pow two_ne_zero]),
      ← normLp_two hgd.continuous.aestronglyMeasurable]
    exact hg1
  have hNb : N ≤ CD * Θ * b := by
    refine hlow.trans (hdual B hB hBM τ Θ F v hτ0 hΘ hv heq hvb hF0 x hxi g hgd ?_ hgn)
    exact hgsupp.trans (closedBall_subset_ball (by linarith))
  -- the local estimate in the ball around `x`
  set r : ℝ := δ / 8 with hr
  have hr0 : 0 < r := by positivity
  have hball : ball x r ⊆ Ω.interior :=
    (ball_subset_ball (by linarith)).trans (ball_subset Ω hxi)
  set F₀ : ℝ := Θ * (τ / (τ + δ / 2) ^ 3) with hF₀
  have hF₀0 : 0 ≤ F₀ := by positivity
  set z : Field d m := fun _ => 0 with hz
  have hzS : ∀ S : Set (Point d), SmoothNear S z :=
    fun S => ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
  have hzb : ∀ (k : ℕ) (S : Set (Point d)), ScaledDerivBound k r S 0 z := by
    intro k S j _ y _
    have : iteratedFDeriv ℝ j z y = 0 := by
      change iteratedFDeriv ℝ j (fun _ : Point d => (0 : Value m)) y = 0
      rw [iteratedFDeriv_fun_zero]
      rfl
    rw [this, norm_zero, mul_zero]
  have hcl : closure (univ : Set (Point d)) = univ := closure_univ
  have hFS : SmoothPatch univ x r F := by
    refine smoothNear_mono hF fun y hy => subset_closure (hball hy.2)
  have hFsc : ScaledDerivBound (0 + d + 5) r (closure univ ∩ ball x r) F₀ F := by
    intro j hj y hy
    have hyi := hball hy.2
    have hdy : δ / 2 ≤ Ω.dist y := by
      have h1 := dist_le_add Ω x y
      have h2 := mem_ball'.1 hy.2
      linarith
    have h1 := hFb j (by omega) y hyi
    refine (mul_le_mul_of_nonneg_left h1 (pow_nonneg hr0.le j)).trans ?_
    set t := Ω.dist y with ht
    have ht0 : 0 ≤ τ + δ / 2 := by positivity
    have h2 : (τ + δ / 2) ^ (3 + j) ≤ (τ + t) ^ (3 + j) :=
      pow_le_pow_left₀ ht0 (by linarith) _
    have h3 : r ^ j ≤ (τ + δ / 2) ^ j := pow_le_pow_left₀ hr0.le (by linarith) _
    have h4 : r ^ j * (τ / (τ + t) ^ (3 + j)) ≤ τ / (τ + δ / 2) ^ 3 := by
      have h5 : τ / (τ + t) ^ (3 + j) ≤ τ / (τ + δ / 2) ^ (3 + j) :=
        div_le_div_of_nonneg_left hτ0.le (by positivity) h2
      refine (mul_le_mul h3 h5 (div_nonneg hτ0.le (pow_nonneg (by linarith) _))
        (pow_nonneg ht0 _)).trans (le_of_eq ?_)
      have : τ + δ / 2 ≠ 0 := by positivity
      rw [pow_add]
      field_simp
    rw [hF₀]
    calc r ^ j * (Θ * (τ / (τ + t) ^ (3 + j))) = Θ * (r ^ j * (τ / (τ + t) ^ (3 + j))) := by ring
      _ ≤ Θ * (τ / (τ + δ / 2) ^ 3) := mul_le_mul_of_nonneg_left h4 hΘ
  have hBs : SmoothCoeffNear (closure univ ∩ ball x r) (fun _ => B) :=
    fun _ _ _ _ => ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
  have hBb : ScaledCoeffBound (0 + d + 5) r (closure univ ∩ ball x r) M (fun _ => B) := by
    intro i j α β l _ y _
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact hBM i j α β
    · rw [iteratedFDeriv_const_of_ne hl.ne']
      simpa using hM
  have hvS : SmoothNear (closure (univ ∩ ball x r)) v := by
    refine smoothNear_mono hv ?_
    rw [univ_inter]
    exact closure_mono hball
  have hres := (hloc univ (fun _ => 0) (Or.inr (Or.inr rfl)) .conormal x r (fun _ => B) F z v
    F₀ 0 (by simp) hr0 (Or.inr (Or.inl rfl)) hB hF₀0 le_rfl hBs hBb hvS hFS (hzS _) hFsc
    (hzb _ _) (fun y hy => heq (hball hy.2)) (by
      intro y hy
      rw [frontier_univ] at hy
      exact absurd hy.1 (notMem_empty y))).2
  have hxx : x ∈ closure (univ : Set (Point d)) ∩ ball x (r / 2) :=
    ⟨by simp, mem_ball_self (half_pos hr0)⟩
  have h0 := hres 0 le_rfl x hxx
  rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, univ_inter] at h0
  set N' := normLp 2 (volume.restrict (ball x r)) v with hN'
  have hN'N : N' ≤ N := by
    have : Ω.interior ∩ ball x (δ / 8) = ball x r := by
      rw [← hr, inter_eq_self_of_subset_right hball]
    rwa [this] at hup
  have h1 : r ^ (-(d : ℝ) / 2) * N' ≤ CD / a * Θ := by
    have e : r ^ (-(d : ℝ) / 2) = (a * b)⁻¹ := by
      rw [neg_div, Real.rpow_neg hr0.le, ha, hb, ← Real.sqrt_mul (by positivity), ← mul_pow,
        Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 2
      · rw [hr]
        ring
      · ring
    rw [e]
    refine (mul_le_mul_of_nonneg_left (hN'N.trans hNb) (by positivity)).trans (le_of_eq ?_)
    field_simp
  have h2 : r ^ 2 * F₀ ≤ Θ := by
    have h3 : r ^ 2 * (τ / (τ + δ / 2) ^ 3) ≤ 1 := by
      rw [mul_div_assoc', div_le_one (by positivity)]
      have h4 : (δ / 2) ^ 2 ≤ (τ + δ / 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h5 : r ^ 2 ≤ (δ / 2) ^ 2 := pow_le_pow_left₀ hr0.le (by linarith) 2
      calc r ^ 2 * τ ≤ (τ + δ / 2) ^ 2 * (τ + δ / 2) :=
            mul_le_mul (h5.trans h4) (by linarith) hτ0.le (by positivity)
        _ = (τ + δ / 2) ^ 3 := by ring
    calc r ^ 2 * F₀ = Θ * (r ^ 2 * (τ / (τ + δ / 2) ^ 3)) := by
          rw [hF₀]
          ring
      _ ≤ Θ * 1 := mul_le_mul_of_nonneg_left h3 hΘ
      _ = Θ := mul_one _
  refine h0.trans ?_
  change CL * (r ^ (-(d : ℝ) / 2) * N' + r ^ 2 * F₀ + r * 0) ≤ C * Θ
  rw [mul_zero, add_zero]
  refine (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hCL.le).trans ?_
  rw [hC]
  have : (1 + CL * (CD / a + 1)) * Θ = CL * (CD / a * Θ + Θ) + Θ := by ring
  rw [this]
  exact le_add_of_nonneg_right hΘ

end BoundaryLayers.ExpBulk

namespace BoundaryLayers

/-- Expansion paper, Proposition 5.2. -/
public theorem Expansion.BulkSup.of_inputs (hlocal : Expansion.DomainLocal.Stmt)
    (hsolve : Expansion.DomainSolve.Stmt) : Expansion.BulkSup.Stmt :=
  ExpBulk.bulk_sup hsolve (Expansion.AdjointBound.of_inputs hlocal hsolve)

end BoundaryLayers
