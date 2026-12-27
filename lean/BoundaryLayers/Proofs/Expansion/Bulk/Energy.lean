/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.Bulk.Green
public import BoundaryLayers.Proofs.Expansion.DomainGeometry.Poincare

/-! The energy identity, the energy bound and the local bounds for a constant tensor.
Expansion paper, Steps 1 and 2 of the proof of Lemma 5.1. -/

open MeasureTheory Set Filter Metric
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.ExpBulk

variable {d m : ℕ} (Ω : SmoothDomain d)

/-- The energy identity: the test function `w` vanishes on the boundary. -/
public theorem pairing (hd : 2 ≤ d) (B : Tensor d m) {w u : Field d m}
    (hw : SmoothNear (closure Ω.interior) w) (hu : SmoothNear (closure Ω.interior) u)
    (hw0 : ∀ p ∈ Ω.boundary, w p = 0) :
    (∫ y in Ω.interior, inner ℝ (w y) (ellipticOp (fun _ => B) u y)) =
      ∫ y in Ω.interior, pair B w u y := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨col⟩ := Expansion.CollarExists.proof Ω hd
  obtain ⟨K, hK, hstrip⟩ := exists_strip_volume Ω hd
  obtain ⟨L, hL0, hL⟩ := exists_fderiv_cut Ω hd1
  have hcpt := isCompact_closure_interior Ω
  set Lu := ellipticOp (fun _ => B) u with hLu
  have c1 : ContinuousOn (fun y => inner ℝ (w y) (Lu y)) (closure Ω.interior) :=
    (continuousOn_of_smoothNear hw).inner (continuousOn_ellipticOp B hu)
  have c2 := continuousOn_pair B hw hu
  have c3 : ContinuousOn (fun y => ∑ i, ‖flux (fun _ => B) u i y‖) (closure Ω.interior) :=
    continuousOn_finsetSum _ fun i _ => (continuousOn_of_smoothNear (smoothNear_flux B hu i)).norm
  obtain ⟨M1, hM1⟩ := hcpt.exists_bound_of_continuousOn c1
  obtain ⟨M2, hM2⟩ := hcpt.exists_bound_of_continuousOn c2
  obtain ⟨M3, hM3⟩ := hcpt.exists_bound_of_continuousOn c3
  obtain ⟨G, hG⟩ := hcpt.exists_bound_of_continuousOn (continuousOn_fderiv_of_smoothNear hw)
  obtain ⟨x0, hx0⟩ := Ω.nonempty
  have hx0' := subset_closure (s := Ω.interior) hx0
  have hM10 : 0 ≤ M1 := (norm_nonneg _).trans (hM1 x0 hx0')
  have hM20 : 0 ≤ M2 := (norm_nonneg _).trans (hM2 x0 hx0')
  have hM30 : 0 ≤ M3 := (norm_nonneg _).trans (hM3 x0 hx0')
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG x0 hx0')
  set D : ℝ := (∫ y in Ω.interior, inner ℝ (w y) (Lu y)) -
    ∫ y in Ω.interior, pair B w u y with hD
  set c : ℝ := M1 + M2 + L * (2 * G) * M3 with hc
  have hc0 : 0 ≤ c := by positivity
  have key : ∀ s : ℝ, 0 < s → s < col.radius → |D| ≤ c * (K * (3 * s)) := by
    intro s hs hsr
    have hχ := contDiff_cut Ω col hd1 hs hsr
    have hχc := hasCompactSupport_cut Ω hs
    have hχs := tsupport_cut_subset Ω hs
    have hg := green_cut Ω hχ hχc hχs B hw hu
    rw [← hLu] at hg
    have hmeas := (Collar.isOpen_domain Ω).measurableSet
    have hint : ∀ f : Point d → ℝ, ContinuousOn f (closure Ω.interior) →
        Integrable f (volume.restrict Ω.interior) :=
      fun f hf => (hf.integrableOn_compact hcpt).mono_set subset_closure
    set Q : Point d → ℝ := fun y =>
      ∑ i, fderiv ℝ (cut Ω s) y (basis i) * inner ℝ (w y) (flux (fun _ => B) u i y) with hQ
    have cχ : ContinuousOn (cut Ω s) (closure Ω.interior) := hχ.continuous.continuousOn
    have cQ : ContinuousOn Q (closure Ω.interior) := by
      refine continuousOn_finsetSum _ fun i _ => ?_
      exact ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn.mul
        ((continuousOn_of_smoothNear hw).inner
          (continuousOn_of_smoothNear (smoothNear_flux B hu i)))
    have i1 := hint _ c1
    have i2 := hint _ c2
    have i3 := hint (fun y => cut Ω s y * inner ℝ (w y) (Lu y)) (cχ.mul c1)
    have i4 := hint (fun y => cut Ω s y * pair B w u y) (cχ.mul c2)
    have i5 := hint Q cQ
    have i6 : Integrable (fun y => inner ℝ (w y) (Lu y) - cut Ω s y * inner ℝ (w y) (Lu y))
        (volume.restrict Ω.interior) := i1.sub i3
    have i7 : Integrable (fun y => pair B w u y - cut Ω s y * pair B w u y)
        (volume.restrict Ω.interior) := i2.sub i4
    have hsplit : D = ∫ y in Ω.interior,
        ((inner ℝ (w y) (Lu y) - cut Ω s y * inner ℝ (w y) (Lu y)) -
          (pair B w u y - cut Ω s y * pair B w u y) + Q y) := by
      have i8 : Integrable (fun y => (inner ℝ (w y) (Lu y) - cut Ω s y * inner ℝ (w y) (Lu y)) -
          (pair B w u y - cut Ω s y * pair B w u y)) (volume.restrict Ω.interior) := i6.sub i7
      rw [integral_add i8 i5, integral_sub i6 i7, integral_sub i1 i3, integral_sub i2 i4]
      rw [integral_add i4 i5] at hg
      rw [hD, hg]
      ring
    rw [hsplit]
    refine (norm_setIntegral_le_strip Ω (t := 3 * s) (c := c) fun y hy => ?_).trans
      (mul_le_mul_of_nonneg_left (hstrip _ (by positivity)) hc0)
    have hyc := subset_closure (s := Ω.interior) hy
    by_cases hy3 : y ∈ strip Ω (3 * s)
    · rw [indicator_of_mem hy3]
      have h0 := cut_nonneg Ω s y
      have h1 := cut_le_one Ω s y
      have hone : ∀ a M : ℝ, |a| ≤ M → |a - cut Ω s y * a| ≤ M := by
        intro a M ha
        rw [show a - cut Ω s y * a = (1 - cut Ω s y) * a by ring, abs_mul,
          abs_of_nonneg (by linarith)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans ha
      have b1 := hone _ M1 (hM1 y hyc)
      have b2 := hone _ M2 (hM2 y hyc)
      have b3 : |Q y| ≤ L * (2 * G) * M3 := by
        obtain ⟨hf1, hf2⟩ := hL s hs y
        by_cases hf : fderiv ℝ (cut Ω s) y = 0
        · simp only [hQ, hf, zero_apply, zero_mul, Finset.sum_const_zero, abs_zero]
          positivity
        have hwy : ‖w y‖ ≤ G * (2 * s) := by
          refine (norm_le_mul_dist Ω hd1 hw hw0 hyc fun z hz _ => hG z hz).trans ?_
          exact mul_le_mul_of_nonneg_left (hf2 hf).2 hG0
        have hterm : ∀ i : Fin d,
            |fderiv ℝ (cut Ω s) y (basis i) * inner ℝ (w y) (flux (fun _ => B) u i y)| ≤
              L * (2 * G) * ‖flux (fun _ => B) u i y‖ := by
          intro i
          have ha : |fderiv ℝ (cut Ω s) y (basis i)| ≤ L / s := by
            have := (fderiv ℝ (cut Ω s) y).le_opNorm (basis i)
            rw [norm_basis, mul_one, Real.norm_eq_abs] at this
            exact this.trans hf1
          have hb : |inner ℝ (w y) (flux (fun _ => B) u i y)| ≤
              G * (2 * s) * ‖flux (fun _ => B) u i y‖ :=
            (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right hwy (norm_nonneg _))
          rw [abs_mul]
          refine (mul_le_mul ha hb (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
          field_simp
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun i _ => hterm i).trans ?_)
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (le_abs_self _).trans (hM3 y hyc)
      refine (abs_add_le _ _).trans ?_
      rw [hc]
      exact add_le_add ((abs_sub _ _).trans (add_le_add b1 b2)) b3
    · rw [indicator_of_notMem hy3]
      have hfar : 3 * s ≤ Ω.dist y := le_of_not_gt fun h => hy3 ⟨hy, h⟩
      have h1 : cut Ω s y = 1 := cut_eq_one Ω hd1 hs hy (by linarith)
      have h2 : fderiv ℝ (cut Ω s) y = 0 := by
        by_contra h
        have := ((hL s hs y).2 h).2
        linarith
      simp [hQ, h1, h2]
  have hD0 : D = 0 := by
    by_contra h
    have hpos : 0 < |D| := abs_pos.2 h
    set a : ℝ := 3 * c * K with ha
    have ha0 : 0 ≤ a := by positivity
    set s : ℝ := min (col.radius / 2) (|D| / (2 * (a + 1))) with hs
    have hs0 : 0 < s := lt_min (half_pos col.radius_pos) (by positivity)
    have h1 := key s hs0 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self col.radius_pos))
    have h2 : s * (2 * (a + 1)) ≤ |D| := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have h3 : c * (K * (3 * s)) = a * s := by rw [ha]; ring
    nlinarith only [h1, h2, h3, hs0, mul_nonneg ha0 hs0.le, hpos]
  exact sub_eq_zero.1 hD0

/-- Energy bound for a source supported near a boundary point. -/
public theorem exists_energy (hd : 2 ≤ d) (ell : ℝ) (hell : 0 < ell) :
    ∃ C > 0, ∀ {m : ℕ} (B : Tensor d m), Elliptic ell (fun _ => B) →
    ∀ z ∈ Ω.boundary, ∀ s : ℝ, 0 < s → ∀ w g : Field d m,
      SmoothNear (closure Ω.interior) w → (∀ p ∈ Ω.boundary, w p = 0) →
      EqOn (ellipticOp (fun _ => B) w) g Ω.interior →
      AEStronglyMeasurable g (volume.restrict Ω.interior) →
      MemLp g (exponent 2) (volume.restrict Ω.interior) →
      (∀ y ∈ Ω.interior, y ∉ ball z (4 * s) → g y = 0) →
      normLp 2 (volume.restrict Ω.interior) g ≤ 1 →
      normLp 2 (volume.restrict Ω.interior) (gradVec w) ≤ C * s ∧
      normLp 2 (volume.restrict (Ω.interior ∩ ball z (4 * s))) w ≤ C * s ^ 2 := by
  obtain ⟨CP, hCP, hP⟩ := Expansion.DomainPoincare.proof Ω hd
  set C1 : ℝ := 4 * CP / ell with hC1
  refine ⟨C1 + 4 * CP * C1, by positivity, ?_⟩
  intro m B hB z hz s hs w g hw hw0 heq hgm hg hsupp hg1
  have hcpt := isCompact_closure_interior Ω
  have hmeas := (Collar.isOpen_domain Ω).measurableSet
  set U : Set (Point d) := Ω.interior ∩ ball z (4 * s) with hU
  have hUc : U ⊆ closure Ω.interior := inter_subset_left.trans subset_closure
  have hUm : MeasurableSet U := hmeas.inter measurableSet_ball
  have hgrad : MemLp (gradVec w) (exponent 2) (volume.restrict Ω.interior) :=
    memLp_of_continuousOn hcpt subset_closure hmeas (continuousOn_gradVec hw)
  have hwU : MemLp w (exponent 2) (volume.restrict U) :=
    memLp_of_continuousOn hcpt hUc hUm (continuousOn_of_smoothNear hw)
  have hle : volume.restrict U ≤ volume.restrict Ω.interior :=
    Measure.restrict_mono inter_subset_left le_rfl
  have hP' := hP (m := m) z hz (4 * s) (by positivity) w
    (smoothNear_mono hw (closure_mono inter_subset_left)) (fun p hp => hw0 p hp.1)
  set N := normLp 2 (volume.restrict Ω.interior) (gradVec w) with hN
  have hN0 : 0 ≤ N := normLp_nonneg' _
  have hwN : normLp 2 (volume.restrict U) w ≤ CP * (4 * s) * N :=
    hP'.2.trans (mul_le_mul_of_nonneg_left (normLp_mono hle hgrad) (by positivity))
  have henergy : ell * N ^ 2 ≤ CP * (4 * s) * N := by
    have h1 : ell * N ^ 2 ≤ ∫ y in Ω.interior, pair B w w y := by
      rw [hN, normLp_sq hgrad.aestronglyMeasurable, ← integral_const_mul]
      exact integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity)
        (((continuousOn_pair B hw hw).integrableOn_compact hcpt).mono_set subset_closure)
        (Eventually.of_forall fun y => ell_mul_le_pair hB w y)
    have h2 : (∫ y in Ω.interior, pair B w w y) = ∫ y in U, inner ℝ (w y) (g y) := by
      rw [← pairing Ω hd B hw hw hw0]
      have : (∫ y in Ω.interior, inner ℝ (w y) (ellipticOp (fun _ => B) w y)) =
          ∫ y in Ω.interior, inner ℝ (w y) (g y) :=
        setIntegral_congr_fun hmeas fun y hy => by simp only [heq hy]
      rw [this]
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hmeas inter_subset_left
        fun y hy => ?_
      rw [hsupp y hy.1 fun h => hy.2 ⟨hy.1, h⟩, inner_zero_right]
    have hgU := hg.mono_measure hle
    have h3 : (∫ y in U, inner ℝ (w y) (g y)) ≤ ∫ y in U, ‖w y‖ * ‖g y‖ := by
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le ?_ (Eventually.of_forall fun y => ?_)
      · exact MemLp.integrable_mul (p := 2) (q := 2) (by simpa [exponent] using hwU.norm)
          (by simpa [exponent] using hgU.norm)
      · exact abs_real_inner_le_norm _ _
    have h4 := integral_mul_le hwU hgU
    have h5 : normLp 2 (volume.restrict U) g ≤ 1 := (normLp_mono hle hg).trans hg1
    calc ell * N ^ 2 ≤ normLp 2 (volume.restrict U) w * normLp 2 (volume.restrict U) g := by
          rw [h2] at h1
          exact h1.trans (h3.trans h4)
      _ ≤ (CP * (4 * s) * N) * 1 := mul_le_mul hwN h5 (normLp_nonneg' _) (by positivity)
      _ = CP * (4 * s) * N := mul_one _
  have hNle : N ≤ C1 * s := by
    rcases eq_or_lt_of_le hN0 with h | h
    · rw [← h]
      positivity
    have h6 : ell * N ≤ CP * (4 * s) :=
      le_of_mul_le_mul_right (by rw [mul_assoc, ← sq]; exact henergy) h
    rw [hC1, div_mul_eq_mul_div, le_div_iff₀ hell]
    linarith
  have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
  constructor
  · refine hNle.trans (mul_le_mul_of_nonneg_right ?_ hs.le)
    exact le_add_of_nonneg_right (by positivity)
  · calc normLp 2 (volume.restrict U) w ≤ CP * (4 * s) * N := hwN
      _ ≤ CP * (4 * s) * (C1 * s) := mul_le_mul_of_nonneg_left hNle (by positivity)
      _ = (4 * CP * C1) * s ^ 2 := by ring
      _ ≤ (C1 + 4 * CP * C1) * s ^ 2 :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hs2

private theorem rpow_neg_half (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    t ^ (-(n : ℝ) / 2) = (√(t ^ n))⁻¹ := by
  rw [neg_div, Real.rpow_neg ht, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht]
  ring_nf

/-- Local bounds for solutions without source and with zero boundary values. -/
public theorem exists_local (hlocal : Expansion.DomainLocal.Stmt) (hd : 2 ≤ d) (ell M R : ℝ)
    (hell : 0 < ell) (hM : 0 ≤ M) (hR : 0 < R) (m : ℕ) :
    ∃ C > 0, ∀ (B : Tensor d m), Elliptic ell (fun _ => B) → (∀ i j α β, |B i j α β| ≤ M) →
    ∀ z ∈ closure Ω.interior, ∀ s : ℝ, 0 < s → s ≤ R → ∀ w : Field d m,
      SmoothNear (closure Ω.interior) w → (∀ p ∈ Ω.boundary, w p = 0) →
      EqOn (ellipticOp (fun _ => B) w) 0 (Ω.interior ∩ ball z s) →
      ∀ q ∈ closure Ω.interior, q ∈ ball z (2 * s / 3) →
        ‖w q‖ ≤ C * (√(s ^ d))⁻¹ * normLp 2 (volume.restrict (Ω.interior ∩ ball z s)) w ∧
        ‖fderiv ℝ w q‖ ≤
          C * (s * √(s ^ d))⁻¹ * normLp 2 (volume.restrict (Ω.interior ∩ ball z s)) w := by
  obtain ⟨k, hk⟩ := hlocal (m := m) Ω 1 hd
  obtain ⟨C, hC, h⟩ := hk ell M hell hM
  set c : ℝ := min (1 / 3) R⁻¹ with hc
  have hc0 : 0 < c := lt_min (by norm_num) (by positivity)
  set e : ℝ := √(c ^ d) with he
  have he0 : 0 < e := Real.sqrt_pos.2 (pow_pos hc0 d)
  refine ⟨C * (1 + c⁻¹) / e, by positivity, ?_⟩
  intro B hB hBM z hz s hs hsR w hw hw0 heq q hq hqz
  set t : ℝ := c * s with ht
  have ht0 : 0 < t := mul_pos hc0 hs
  have ht3 : t ≤ s / 3 := by
    have := mul_le_mul_of_nonneg_right (min_le_left (1 / 3 : ℝ) R⁻¹) hs.le
    rw [← hc] at this
    linarith
  have ht1 : t ≤ 1 := by
    refine (mul_le_mul (min_le_right (1 / 3 : ℝ) R⁻¹) hsR hs.le (by positivity)).trans ?_
    rw [inv_mul_cancel₀ hR.ne']
  have hball : ball q t ⊆ ball z s := by
    refine ball_subset_ball' ?_
    have := mem_ball.1 hqz
    linarith
  set F : Field d m := fun _ => 0 with hF
  have hFs : ∀ S : Set (Point d), SmoothNear S F :=
    fun S => ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
  have hFb : ∀ S : Set (Point d), ScaledDerivBound k t S 0 F := by
    intro S j _ x _
    have : iteratedFDeriv ℝ j F x = 0 := by
      change iteratedFDeriv ℝ j (fun _ : Point d => (0 : Value m)) x = 0
      rw [iteratedFDeriv_fun_zero]
      rfl
    rw [this, norm_zero, mul_zero]
  have hBs : SmoothCoeffNear (closure Ω.interior ∩ ball q t) (fun _ => B) :=
    fun _ _ _ _ => ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
  have hBb : ScaledCoeffBound k t (closure Ω.interior ∩ ball q t) M (fun _ => B) := by
    intro i j α β l _ x _
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact hBM i j α β
    · rw [iteratedFDeriv_const_of_ne hl.ne']
      simpa using hM
  have hres := h (fun _ => B) q t F F w 0 0 hq ht0 ht1 hB hBs hBb
    (smoothNear_mono hw (closure_mono inter_subset_left)) (hFs _) (hFs _) (hFb _) (hFb _)
    le_rfl le_rfl (fun y hy => heq ⟨hy.1, hball hy.2⟩) (fun p hp => hw0 p hp.1)
  have hqq : q ∈ closure Ω.interior ∩ ball q (t / 2) := ⟨hq, mem_ball_self (half_pos ht0)⟩
  set N := normLp 2 (volume.restrict (Ω.interior ∩ ball z s)) w with hN
  set N' := normLp 2 (volume.restrict (Ω.interior ∩ ball q t)) w with hN'
  have hNN : N' ≤ N := by
    refine normLp_mono (Measure.restrict_mono (inter_subset_inter_right _ hball) le_rfl) ?_
    exact memLp_of_continuousOn (isCompact_closure_interior Ω)
      (inter_subset_left.trans subset_closure)
      ((Collar.isOpen_domain Ω).measurableSet.inter measurableSet_ball)
      (continuousOn_of_smoothNear hw)
  have hN0 : 0 ≤ N := normLp_nonneg' _
  have hsd : 0 < √(s ^ d) := Real.sqrt_pos.2 (pow_pos hs d)
  have htd : √(t ^ d) = e * √(s ^ d) := by
    rw [he, ht, mul_pow, Real.sqrt_mul (pow_nonneg hc0.le d)]
  have hbound : C * (t ^ (-(d : ℝ) / 2) * N' + t ^ 2 * 0 + 0) ≤ C / e * (√(s ^ d))⁻¹ * N := by
    rw [rpow_neg_half t ht0.le d, htd, mul_zero, add_zero, add_zero]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNN (by positivity))
      hC.le).trans (le_of_eq ?_)
    field_simp
  have hci : 0 ≤ c⁻¹ := by positivity
  constructor
  · have h0 := hres 0 (by norm_num) q hqq
    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0
    refine (h0.trans hbound).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (by positivity)) hN0)
    gcongr
    exact le_mul_of_one_le_right hC.le (le_add_of_nonneg_right hci)
  · have h1 := hres 1 le_rfl q hqq
    rw [pow_one, norm_iteratedFDeriv_one] at h1
    have h2 : ‖fderiv ℝ w q‖ ≤ C / e * (√(s ^ d))⁻¹ * N / t := by
      rw [le_div_iff₀ ht0, mul_comm]
      exact h1.trans hbound
    refine h2.trans ?_
    have h3 : C / e * (√(s ^ d))⁻¹ * N / t = C * c⁻¹ / e * (s * √(s ^ d))⁻¹ * N := by
      rw [ht]
      field_simp
    rw [h3]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hN0
    gcongr
    linarith

end BoundaryLayers.ExpBulk
