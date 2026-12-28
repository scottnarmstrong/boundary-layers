/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Spaces
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Powers of the radius in `L^p`, the Gagliardo integral of a function whose differences are bounded by a power of the
increment, and the construction of weak derivatives by repeated integration by parts. -/

public section

open MeasureTheory Set Filter Module
open scoped ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

namespace SpacesSobolev

/-- The power `‖y‖ ^ e` cut off outside of the ball of radius `R`. -/
@[expose] def radial (D : ℕ) (R e : ℝ) (y : Point D) : ℝ := (Metric.ball (0 : Point D) R).indicator (fun z => ‖z‖ ^ e) y

theorem radial_nonneg (D : ℕ) (R e : ℝ) (y : Point D) : 0 ≤ radial D R e y :=
  indicator_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _

theorem radial_of_lt {D : ℕ} {R : ℝ} (e : ℝ) {y : Point D} (hy : ‖y‖ < R) : radial D R e y = ‖y‖ ^ e :=
  indicator_of_mem (by simpa using hy) _

theorem radial_measurable (D : ℕ) (R e : ℝ) : Measurable (radial D R e) :=
  (measurable_norm.pow_const _).indicator measurableSet_ball

theorem radial_memLp {D : ℕ} (hD : 1 ≤ D) (R : ℝ) {e p : ℝ} (hp : 0 < p) (he : 0 < D + e * p) :
    MemLp (radial D R e) (ENNReal.ofReal p) volume := by
  refine (integrable_norm_rpow_iff (radial_measurable D R e).aestronglyMeasurable (by simpa using hp)
    ENNReal.ofReal_ne_top).1 ?_
  rw [ENNReal.toReal_ofReal hp.le]
  have heq : (fun y => ‖radial D R e y‖ ^ p) =
      (Metric.ball (0 : Point D) R).indicator (fun z => ‖z‖ ^ (e * p)) := by
    funext y
    rw [Real.norm_of_nonneg (radial_nonneg _ _ _ _), radial]
    by_cases hy : y ∈ Metric.ball (0 : Point D) R
    · rw [indicator_of_mem hy, indicator_of_mem hy, ← Real.rpow_mul (norm_nonneg _)]
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, Real.zero_rpow hp.ne']
  rw [heq, integrable_indicator_iff measurableSet_ball]
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := -(e * p)) (by simpa using hD)
    (by rw [finrank_euclideanSpace_fin]; linarith) (Eventually.of_forall fun y => ?_)
    (measurable_norm.pow_const _).aestronglyMeasurable
  rw [neg_neg, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]

/-- The Gagliardo integral of a function whose differences are bounded by `M min (|h| ^ δ) 1` with `δ > θ`. -/
theorem gagliardo {D : ℕ} (hD : 1 ≤ D) {θ p δ : ℝ} (hθ : 0 < θ) (hθδ : θ < δ) (hp : 1 ≤ p) :
    ∃ A > 0, ∀ (E : Type) [NormedAddCommGroup E] (G : Point D → E) (M : ℝ), 0 ≤ M →
      (∀ h, eLpNorm (fun x => G (x + h) - G x) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (M * min (‖h‖ ^ δ) 1)) →
      ∫⁻ h : Point D, ENNReal.ofReal (‖h‖ ^ (-(D + θ * p))) *
        eLpNorm (fun x => G (x + h) - G x) (ENNReal.ofReal p) volume ^ p ≤ ENNReal.ofReal ((A * M) ^ p) := by
  have hp0 : 0 < p := by linarith
  have hδ : 0 < δ := hθ.trans hθδ
  set s : ℝ := D + θ * p with hs
  have hsD : (D : ℝ) < s := by
    have := mul_pos hθ hp0
    linarith
  set I : Point D → ℝ := fun h => ‖h‖ ^ (-s) * (min (‖h‖ ^ δ) 1) ^ p with hI
  have hm0 : ∀ h : Point D, 0 ≤ min (‖h‖ ^ δ) 1 := fun h =>
    le_min (Real.rpow_nonneg (norm_nonneg _) _) zero_le_one
  have hI0 : ∀ h, 0 ≤ I h := fun h =>
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (hm0 h) _)
  have hIm : Measurable I := (measurable_norm.pow_const _).mul
    (((measurable_norm.pow_const _).min measurable_const).pow_const _)
  have hIi : Integrable I volume := by
    have h1 : Integrable (fun h => radial D 1 (δ * p - s) h) volume := by
      have h := radial_memLp hD 1 (e := δ * p - s) (p := 1) one_pos (by
        have := mul_lt_mul_of_pos_right hθδ hp0
        linarith)
      rwa [ENNReal.ofReal_one, memLp_one_iff_integrable] at h
    have h2 : Integrable (fun h : Point D => (2 : ℝ) ^ s * (1 + ‖h‖) ^ (-s)) volume :=
      (integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; exact hsD)).const_mul _
    refine (h1.add h2).mono' hIm.aestronglyMeasurable (Eventually.of_forall fun h => ?_)
    rw [Real.norm_of_nonneg (hI0 h), Pi.add_apply]
    have hs0 : 0 ≤ s := (Nat.cast_nonneg D).trans hsD.le
    rcases lt_or_ge ‖h‖ 1 with hh | hh
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      rw [radial_of_lt _ hh]
      rcases eq_or_lt_of_le (norm_nonneg h) with h0 | h0
      · have : min (‖h‖ ^ δ) 1 = 0 := by
          rw [← h0, Real.zero_rpow hδ.ne', min_eq_left zero_le_one]
        rw [hI]
        dsimp only
        rw [this, Real.zero_rpow hp0.ne', mul_zero]
        exact Real.rpow_nonneg (norm_nonneg _) _
      calc I h ≤ ‖h‖ ^ (-s) * (‖h‖ ^ δ) ^ p :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hm0 h) (min_le_left _ _) hp0.le)
              (Real.rpow_nonneg (norm_nonneg _) _)
        _ = ‖h‖ ^ (δ * p - s) := by
            rw [← Real.rpow_mul h0.le, ← Real.rpow_add h0]
            ring_nf
    · refine le_add_of_nonneg_of_le (radial_nonneg _ _ _ _) ?_
      have h1 : I h ≤ ‖h‖ ^ (-s) := by
        refine mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg _) _) ?_
        exact Real.rpow_le_one (hm0 h) (min_le_right _ _) hp0.le
      refine h1.trans ?_
      calc ‖h‖ ^ (-s) ≤ ((1 + ‖h‖) / 2) ^ (-s) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
        _ = (2 : ℝ) ^ s * (1 + ‖h‖) ^ (-s) := by
            rw [Real.div_rpow (by positivity) zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]
  set J : ℝ := ∫ h, I h with hJ
  have hJ0 : 0 ≤ J := integral_nonneg hI0
  refine ⟨J ^ p⁻¹ + 1, by positivity, ?_⟩
  intro E _ G M hM hG
  have hpt : ∀ h : Point D, ENNReal.ofReal (‖h‖ ^ (-s)) *
      eLpNorm (fun x => G (x + h) - G x) (ENNReal.ofReal p) volume ^ p ≤
        ENNReal.ofReal (M ^ p) * ENNReal.ofReal (I h) := by
    intro h
    refine (mul_le_mul_right (ENNReal.rpow_le_rpow (hG h) hp0.le) _).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hM (hm0 h)) hp0.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hM _), Real.mul_rpow hM (hm0 h), hI]
    congr 1
    ring
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal hIi (Eventually.of_forall hI0), ← hJ,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hM _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hA : J ≤ (J ^ p⁻¹ + 1) ^ p := by
    calc J = (J ^ p⁻¹) ^ p := (Real.rpow_inv_rpow hJ0 hp0.ne').symm
      _ ≤ (J ^ p⁻¹ + 1) ^ p := Real.rpow_le_rpow (Real.rpow_nonneg hJ0 _) (by linarith) hp0.le
  rw [Real.mul_rpow (by positivity) hM, mul_comm]
  exact mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hM _)

variable {D : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivative of order `j` with its arguments in the reverse order. -/
@[expose] def revDeriv (F : Point D → V) (j : ℕ) (x : Point D) : Point D [×j]→L[ℝ] V :=
  ContinuousMultilinearMap.domDomCongrₗᵢ ℝ (Point D) V Fin.revPerm (iteratedFDeriv ℝ j F x)

theorem norm_revDeriv_sub (F : Point D → V) (j : ℕ) (x y : Point D) :
    ‖revDeriv F j x - revDeriv F j y‖ = ‖iteratedFDeriv ℝ j F x - iteratedFDeriv ℝ j F y‖ := by
  rw [revDeriv, revDeriv, ← map_sub, LinearIsometryEquiv.norm_map]

theorem norm_revDeriv (F : Point D → V) (j : ℕ) (x : Point D) :
    ‖revDeriv F j x‖ = ‖iteratedFDeriv ℝ j F x‖ := by
  rw [revDeriv, LinearIsometryEquiv.norm_map]

theorem revDeriv_apply (F : Point D → V) (j : ℕ) (x : Point D) (v : Fin j → Point D) :
    revDeriv F j x v = iteratedFDeriv ℝ j F x (fun l => v l.rev) := rfl

/-- The partial derivative of an iterated derivative, at a point where the function is smooth. -/
theorem fderiv_iterated_apply {F : Point D → V} {x : Point D} (hF : ContDiffAt ℝ ∞ F x) (j : ℕ)
    (w : Fin j → Point D) (u : Point D) :
    fderiv ℝ (fun y => iteratedFDeriv ℝ j F y w) x u = iteratedFDeriv ℝ (j + 1) F x (Fin.cons u w) := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ j F) x :=
    hF.differentiableAt_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top j)
  rw [fderiv_continuousMultilinear_apply_const_apply hd, iteratedFDeriv_succ_apply_left, Fin.cons_zero,
    Fin.tail_cons]

/-- If each step of integration by parts is allowed, then the classical derivatives are the weak ones. -/
theorem weak_of_parts (F : Point D → V) (k : ℕ)
    (hloc : ∀ j ≤ k, LocallyIntegrable (revDeriv F j) volume) (hF : LocallyIntegrable F volume)
    (hparts : ∀ j, j + 1 ≤ k → ∀ (w : Fin j → Point D) (u : Point D) (φ : Point D → ℝ), ContDiff ℝ ∞ φ →
      HasCompactSupport φ → ∫ x, fderiv ℝ φ x u • iteratedFDeriv ℝ j F x w =
        -∫ x, φ x • iteratedFDeriv ℝ (j + 1) F x (Fin.cons u w)) :
    ∀ j ≤ k, WeakDeriv j F (revDeriv F j) := by
  intro j hj
  refine ⟨hF, hloc j hj, ?_⟩
  induction j with
  | zero =>
    intro φ _ _ v
    simp [revDeriv_apply]
  | succ j ih =>
    intro φ hφ hφc v
    set u := v (Fin.last j) with hu
    set ψ : Point D → ℝ := fun x => fderiv ℝ φ x u with hψ
    have hfd : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by simp)
    have hψs : ContDiff ℝ ∞ ψ := hfd.clm_apply contDiff_const
    have hψc : HasCompactSupport ψ := hφc.fderiv_apply ℝ u
    have hφψ : ∀ x, iteratedFDeriv ℝ (j + 1) φ x v = iteratedFDeriv ℝ j ψ x (Fin.init v) := by
      intro x
      rw [iteratedFDeriv_succ_apply_right]
      have : ψ = (ContinuousLinearMap.apply ℝ ℝ u) ∘ fderiv ℝ φ := rfl
      rw [this, (ContinuousLinearMap.apply ℝ ℝ u).iteratedFDeriv_comp_left hfd.contDiffAt
        (by exact_mod_cast le_top)]
      rfl
    have hcons : (fun l : Fin (j + 1) => v l.rev) = Fin.cons u (fun l : Fin j => Fin.init v l.rev) := by
      funext l
      refine Fin.cases ?_ (fun i => ?_) l
      · simp [hu, Fin.rev_zero]
      · simp [Fin.rev_succ, Fin.init]
    simp only [hφψ]
    rw [ih (by omega) ψ hψs hψc (Fin.init v)]
    simp only [revDeriv_apply, hcons]
    rw [hψ]
    dsimp only
    rw [hparts j hj _ u φ hφ hφc, pow_succ, mul_neg_one, neg_smul, smul_neg]

end SpacesSobolev

end BoundaryLayers
