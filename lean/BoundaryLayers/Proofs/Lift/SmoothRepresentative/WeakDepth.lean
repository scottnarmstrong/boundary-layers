/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lift.Energy
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.PeriodicParts.PeriodicParts
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! Weak depth calculus for the Fourier representatives, SZ16 L1051–1059. -/

open Set Filter Metric MeasureTheory
open scoped ContDiff Topology Interval
noncomputable section

namespace BoundaryLayers
namespace LiftSmooth

private def DepthTest (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ ∃ a b : ℝ, 0 < a ∧ a < b ∧ Function.support φ ⊆ Ioo a b

private theorem depthTest_from_compact {φ : ℝ → ℝ} (hs : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hpos : tsupport φ ⊆ Ioi 0) : DepthTest φ := by
  refine ⟨hs, ?_⟩
  by_cases hne : (tsupport φ).Nonempty
  · obtain ⟨a, ha, ha'⟩ := hc.exists_isLeast hne
    obtain ⟨b, hb, hb'⟩ := hc.exists_isGreatest hne
    have ha₀ : 0 < a := hpos ha
    refine ⟨a / 2, b + 1, by positivity, ?_, ?_⟩
    · have := hb' ha
      linarith
    · intro x hx
      have hxt := subset_closure hx
      exact ⟨(by linarith [ha' hxt]), (by linarith [hb' hxt])⟩
  · refine ⟨1, 2, by norm_num, by norm_num, fun x hx => ?_⟩
    exact False.elim (hne ⟨x, subset_closure hx⟩)

private theorem DepthTest.compact {φ : ℝ → ℝ} (hφ : DepthTest φ) : HasCompactSupport φ := by
  obtain ⟨a, b, _, _, hs⟩ := hφ.2
  exact isCompact_Icc.of_isClosed_subset isClosed_closure
    (closure_minimal (hs.trans Ioo_subset_Icc_self) isClosed_Icc)

private theorem DepthTest.deriv_support {φ : ℝ → ℝ} {s : Set ℝ}
    (h : Function.support φ ⊆ s) : Function.support (deriv φ) ⊆ closure s := by
  intro x hx
  by_contra hn
  have he : φ =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with y hy
    exact Function.notMem_support.mp (fun hφ => hy (subset_closure (h hφ)))
  exact hx (by rw [he.deriv_eq]; simp)

private theorem depthTest_primitive {φ : ℝ → ℝ} (hφ : DepthTest φ)
    (hmean : ∫ x, φ x = 0) :
    ∃ ψ : ℝ → ℝ, DepthTest ψ ∧ deriv ψ = φ := by
  obtain ⟨a, b, ha, hab, hs⟩ := hφ.2
  let ψ : ℝ → ℝ := fun t => ∫ x in a..t, φ x
  have hint : Integrable φ volume := hφ.1.continuous.integrable_of_hasCompactSupport hφ.compact
  have hd (t : ℝ) : HasDerivAt ψ (φ t) t :=
    intervalIntegral.integral_hasDerivAt_right hint.intervalIntegrable
      hφ.1.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
      hφ.1.continuous.continuousAt
  have hder : deriv ψ = φ := funext fun t => (hd t).deriv
  have hsm : ContDiff ℝ ∞ ψ := contDiff_infty_iff_deriv.mpr
    ⟨fun t => (hd t).differentiableAt, hder.symm ▸ hφ.1⟩
  refine ⟨ψ, ⟨hsm, a, b, ha, hab, fun t ht => ?_⟩, hder⟩
  by_contra h
  apply ht
  change ∫ x in a..t, φ x = 0
  rcases not_and_or.mp h with hta | htb
  · have hle := le_of_not_gt hta
    rw [intervalIntegral.integral_of_ge hle]
    have he : Set.EqOn φ (fun _ => 0) (Ioc t a) := fun x hx =>
      Function.notMem_support.mp fun hx' => (not_lt_of_ge hx.2) (hs hx').1
    rw [setIntegral_congr_fun measurableSet_Ioc he, integral_zero, neg_zero]
  · have hle := le_of_not_gt htb
    rw [intervalIntegral.integral_of_le (hab.le.trans hle),
      setIntegral_eq_integral_of_forall_compl_eq_zero ?_, hmean]
    intro x hx
    exact Function.notMem_support.mp (fun hx' => hx ⟨(hs hx').1, (hs hx').2.le.trans hle⟩)

private theorem depth_test_mass : ∃ φ : ℝ → ℝ, DepthTest φ ∧ ∫ x, φ x = 1 := by
  let b : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hb : tsupport b ⊆ Ioi (0 : ℝ) := by
    rw [b.tsupport_eq]
    intro x hx
    have hh : |x - 1| ≤ 1 / 2 := by simpa [Real.dist_eq, b] using hx
    exact mem_Ioi.2 (by linarith [(abs_le.mp hh).1])
  have hp : 0 < ∫ x, b x := (b.contDiff (n := (⊤ : ℕ∞))).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (x := 1) b.hasCompactSupport (fun _ => b.nonneg)
    (by rw [b.one_of_mem_closedBall (by simp [b])]; norm_num)
  let M : ℝ := ∫ x, b x
  refine ⟨fun x => M⁻¹ * b x, ?_, ?_⟩
  · exact depthTest_from_compact (contDiff_const.mul b.contDiff)
      (b.hasCompactSupport.mul_left) ((tsupport_mul_subset_right).trans hb)
  · rw [integral_const_mul]
    exact inv_mul_cancel₀ hp.ne'

private theorem weak_depth_constant {f : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    (h : ∀ φ, DepthTest φ → ∫ x, f x * deriv φ x = 0) :
    ∃ c : ℝ, ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), f x = c := by
  obtain ⟨ρ, hρ, hmass⟩ := depth_test_mass
  let c := ∫ x, f x * ρ x
  refine ⟨c, ?_⟩
  rw [ae_restrict_iff' measurableSet_Ioi]
  have hl : LocallyIntegrableOn (fun x => f x - c) (Ioi (0 : ℝ)) volume :=
    (hf.sub (locallyIntegrable_const _)).locallyIntegrableOn _
  have hz := isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero hl
    (fun φ hsm hc hs => ?_)
  · exact hz.mono (fun x hx hx' => sub_eq_zero.mp (hx hx'))
  let M : ℝ := ∫ x, φ x
  let ψ (x : ℝ) := φ x - M * ρ x
  have hi (u : ℝ → ℝ) (hu : Continuous u) (hc : HasCompactSupport u) :
      Integrable (fun x => f x * u x) := by
    have hfu := hf.integrableOn_isCompact hc
    have hi := hfu.mul_continuousOn hu.continuousOn hc
    exact hi.integrable_of_forall_notMem_eq_zero (fun x hx =>
      mul_eq_zero_of_right _ (Function.notMem_support.mp fun h => hx (subset_closure h)))
  have hφi : Integrable φ volume := hsm.continuous.integrable_of_hasCompactSupport hc
  have hρi : Integrable ρ volume := hρ.1.continuous.integrable_of_hasCompactSupport hρ.compact
  have hψm : ∫ x, ψ x = 0 := by
    rw [integral_sub hφi (hρi.const_mul _), integral_const_mul, hmass, mul_one, sub_self]
  have hψs : ContDiff ℝ ∞ ψ := hsm.sub (contDiff_const.mul hρ.1)
  have hψc : HasCompactSupport ψ := hc.sub hρ.compact.mul_left
  have hψp : tsupport ψ ⊆ Ioi (0 : ℝ) :=
    (tsupport_sub φ (fun x => M * ρ x)).trans (union_subset hs (tsupport_mul_subset_right.trans (by
      obtain ⟨a, b, ha, _, hb⟩ := hρ.2
      exact (closure_minimal (hb.trans Ioo_subset_Icc_self) isClosed_Icc).trans
        (fun _ hx => ha.trans_le hx.1))))
  obtain ⟨η, hη, hd⟩ := depthTest_primitive (depthTest_from_compact hψs hψc hψp) hψm
  have he := h η hη
  rw [hd, show (fun x => f x * ψ x) = (fun x => f x * φ x - M * (f x * ρ x)) by
    funext x; dsimp [ψ]; ring] at he
  rw [integral_sub (hi φ hsm.continuous hc) ((hi ρ hρ.1.continuous hρ.compact).const_mul _),
    integral_const_mul] at he
  simp only [smul_eq_mul, mul_sub]
  rw [integral_sub (by simpa only [mul_comm] using hi φ hsm.continuous hc)
    (hφi.mul_const c), integral_mul_const]
  simpa only [mul_comm (φ _) (f _)] using he

private theorem local_intervalIntegrable {f : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    (a b : ℝ) : IntervalIntegrable f volume a b :=
  (hf.integrableOn_isCompact isCompact_uIcc).intervalIntegrable

private theorem primitive_depth_test {g φ : ℝ → ℝ} (hg : LocallyIntegrable g volume)
    (hφ : DepthTest φ) :
    (∫ x, (∫ y in (0 : ℝ)..x, g y) * deriv φ x) = -(∫ x, g x * φ x) := by
  obtain ⟨a, b, ha, hab, hs⟩ := hφ.2
  let P (t : ℝ) := ∫ y in (0 : ℝ)..t, g y
  have hb : a / 2 ≤ b + 1 := by linarith
  have hzero : (0 : ℝ) ∈ uIcc (min (a / 2) 0) (max (b + 1) 0) := by
    rw [uIcc_of_le (le_trans (min_le_right _ _) (le_max_right _ _))]
    exact ⟨min_le_right _ _, le_max_right _ _⟩
  have hac : AbsolutelyContinuousOnInterval P (a / 2) (b + 1) := by
    refine ((local_intervalIntegrable hg _ _).absolutelyContinuousOnInterval_intervalIntegral hzero).mono ?_
    rw [uIcc_of_le hb, uIcc_of_le (le_trans (min_le_right _ _) (le_max_right _ _))]
    exact Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)
  have hφac : AbsolutelyContinuousOnInterval φ (a / 2) (b + 1) :=
    (hφ.1.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).contDiffOn.absolutelyContinuousOnInterval
  have h₁ : φ (a / 2) = 0 := Function.notMem_support.mp fun h => by
    linarith [(hs h).1]
  have h₂ : φ (b + 1) = 0 := Function.notMem_support.mp fun h => by
    linarith [(hs h).2]
  have hparts := hac.integral_mul_deriv_eq_deriv_mul hφac
  rw [h₁, h₂, mul_zero, mul_zero, sub_zero, zero_sub] at hparts
  have he : (∫ y in a / 2..b + 1, deriv P y * φ y) = ∫ y in a / 2..b + 1, g y * φ y := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral hg] with y hy _
    rw [(hy 0).deriv]
  rw [he, intervalIntegral.integral_of_le hb, intervalIntegral.integral_of_le hb] at hparts
  have hd (x : ℝ) (hx : x ∉ Ioc (a / 2) (b + 1)) : deriv φ x = 0 :=
    Function.notMem_support.mp fun hx' =>
      have h := closure_minimal Ioo_subset_Icc_self isClosed_Icc (DepthTest.deriv_support hs hx')
      hx ⟨by linarith [h.1], by linarith [h.2]⟩
  have hφ₀ (x : ℝ) (hx : x ∉ Ioc (a / 2) (b + 1)) : φ x = 0 :=
    Function.notMem_support.mp fun hx' => hx ⟨by linarith [(hs hx').1], by linarith [(hs hx').2]⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hd x hx, mul_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hφ₀ x hx, mul_zero])]
    at hparts
  exact hparts

private theorem weak_depth_primitive {f g : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (h : ∀ φ, DepthTest φ →
      (∫ x, f x * deriv φ x) = -(∫ x, g x * φ x)) :
    ∃ c : ℝ, ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), c + (∫ y in (0 : ℝ)..x, g y) = f x := by
  let P (t : ℝ) := ∫ y in (0 : ℝ)..t, g y
  have hP : Continuous P := intervalIntegral.continuous_primitive (local_intervalIntegrable hg) 0
  have htest (φ : ℝ → ℝ) (hφ : DepthTest φ) :
      ∫ x, (f x - P x) * deriv φ x = 0 := by
    obtain ⟨a, b, _, _, hs⟩ := hφ.2
    have hds : Function.support (deriv φ) ⊆ Icc a b :=
      (DepthTest.deriv_support hs).trans (closure_minimal Ioo_subset_Icc_self isClosed_Icc)
    have hdc : Continuous (deriv φ) := ((contDiff_infty_iff_deriv.mp hφ.1).2).continuous
    have hi (F : ℝ → ℝ) (hF : LocallyIntegrable F volume) :
        Integrable (fun x => F x * deriv φ x) :=
      ((hF.integrableOn_isCompact isCompact_Icc).mul_continuousOn hdc.continuousOn isCompact_Icc)
        |>.integrable_of_forall_notMem_eq_zero (fun x hx =>
          mul_eq_zero_of_right _ (Function.notMem_support.mp (fun he => hx (hds he))))
    simp_rw [sub_mul]
    rw [integral_sub (hi f hf) (hi P hP.locallyIntegrable), h φ hφ,
      primitive_depth_test hg hφ, sub_self]
  obtain ⟨c, hc⟩ := weak_depth_constant (hf.sub hP.locallyIntegrable) htest
  exact ⟨c, hc.mono (fun x hx => (eq_add_of_sub_eq hx).symm)⟩


private theorem weak_depth_representatives (f : ℕ → ℝ → ℝ)
    (hf : ∀ j, LocallyIntegrable (f j) volume)
    (hweak : ∀ j φ, DepthTest φ →
      (∫ x, f j x * deriv φ x) = -(∫ x, f (j + 1) x * φ x)) :
    ∃ g : ℕ → ℝ → ℝ, (∀ j, Continuous (g j)) ∧
      (∀ j, g j =ᵐ[volume.restrict (Ioi (0 : ℝ))] f j) ∧
      (∀ j t, 0 ≤ t → HasDerivWithinAt (g j) (g (j + 1) t) (Ici 0) t) := by
  choose c hc using fun j => weak_depth_primitive (hf j) (hf (j + 1)) (hweak j)
  let g (j : ℕ) (t : ℝ) := c j + ∫ u in (0 : ℝ)..t, f (j + 1) u
  have hg (j : ℕ) : Continuous (g j) :=
    continuous_const.add (intervalIntegral.continuous_primitive (local_intervalIntegrable (hf _)) 0)
  refine ⟨g, hg, hc, fun j t ht => ?_⟩
  let p (x : ℝ) := c j + ∫ u in (0 : ℝ)..x, g (j + 1) u
  have he : EqOn (g j) p (Ici (0 : ℝ)) := by
    intro x hx
    have hh : g (j + 1) =ᵐ[volume.restrict (Ioc (0 : ℝ) x)] f (j + 1) := ae_restrict_of_ae_restrict_of_subset
      (show Ioc (0 : ℝ) x ⊆ Ioi 0 from fun _ h => h.1) (hc (j + 1))
    change c j + ∫ u in (0 : ℝ)..x, f (j + 1) u =
      c j + ∫ u in (0 : ℝ)..x, g (j + 1) u
    rw [intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx,
      integral_congr_ae hh.symm]
  have hd : HasDerivAt p (g (j + 1) t) t := by
    apply HasDerivAt.const_add
    exact intervalIntegral.integral_hasDerivAt_right ((hg _).intervalIntegrable _ _)
      (hg _).stronglyMeasurable.stronglyMeasurableAtFilter (hg _).continuousAt
  exact hd.hasDerivWithinAt.congr he (he ht)

private theorem lift_test_prod {d m : ℕ} {χ : Point d → Vec (Fin d × Fin m)}
    (hχ : TorusSmooth χ) {φ : ℝ → ℝ} (hφ : DepthTest φ)
    {i : Option (Fin d)} {W V : LiftLp d m} (hWV : LiftWeakStep i W V) :
    let ψ := fun z : Point d × ℝ => φ z.2 • χ z.1
    Integrable (fun z => inner ℝ (W z) (fderiv ℝ ψ z (liftAxis i))) (cylinderMeasure d) ∧
    Integrable (fun z => inner ℝ (V z) (ψ z)) (cylinderMeasure d) ∧
    (∫ z, inner ℝ (W z) (fderiv ℝ ψ z (liftAxis i)) ∂cylinderMeasure d) =
      -(∫ z, inner ℝ (V z) (ψ z) ∂cylinderMeasure d) := by
  have hψ : ContDiff ℝ ∞ (fun z : Point d × ℝ => φ z.2 • χ z.1) :=
    (hφ.1.comp contDiff_snd).smul (hχ.1.comp contDiff_fst)
  refine hWV _ ⟨univ, isOpen_univ, subset_univ _, hψ.contDiffOn⟩
    (fun t _ x k => ?_) ?_
  · change φ t • χ (x + lattice k) = φ t • χ x
    rw [hχ.2 x k]
  · obtain ⟨a, b, ha, _, hs⟩ := hφ.2
    refine ⟨a, b, ha, fun θ t ht => ?_⟩
    rw [Function.notMem_support.mp (fun he => ht (Ioo_subset_Icc_self (hs he))), zero_smul]

private theorem lift_test_prod_deriv {d m : ℕ} {χ : Point d → Vec (Fin d × Fin m)}
    (hχ : ContDiff ℝ ∞ χ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (i : Option (Fin d)) (z : Point d × ℝ) :
    fderiv ℝ (fun y : Point d × ℝ => φ y.2 • χ y.1) z (liftAxis i) =
      i.elim (deriv φ z.2 • χ z.1) (fun j => φ z.2 • fderiv ℝ χ z.1 (basis j)) := by
  have hφ' := ((hφ.differentiable (by simp) z.2).hasFDerivAt.comp z hasFDerivAt_snd)
  have hχ' := ((hχ.differentiable (by simp) z.1).hasFDerivAt.comp z hasFDerivAt_fst)
  have he : HasFDerivAt (fun y : Point d × ℝ => φ y.2 • χ y.1) _ z := hφ'.smul hχ'
  rw [he.fderiv]
  cases i with
  | none =>
    simp only [liftAxis, Option.elim_none, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply]
    change φ z.2 • fderiv ℝ χ z.1 0 + fderiv ℝ φ z.2 1 • χ z.1 = _
    rw [map_zero, smul_zero, zero_add]
    rfl
  | some j =>
    simp only [liftAxis, Option.elim_some, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply]
    change φ z.2 • fderiv ℝ χ z.1 (basis j) + fderiv ℝ φ z.2 0 • χ z.1 = _
    rw [map_zero, zero_smul, add_zero]

@[expose] public def liftMoment {d m : ℕ} (χ : Point d → Vec (Fin d × Fin m))
    (W : LiftLp d m) (t : ℝ) : ℝ :=
  ∫ x, inner ℝ (W (x, t)) (χ x) ∂torus d

private theorem lift_moment_depth {d m : ℕ} {χ : Point d → Vec (Fin d × Fin m)}
    (hχ : TorusSmooth χ) {W V : LiftLp d m} (hWV : LiftWeakStep none W V)
    {φ : ℝ → ℝ} (hφ : DepthTest φ) :
    (∫ t in Ioi (0 : ℝ), liftMoment χ W t * deriv φ t) =
      -(∫ t in Ioi (0 : ℝ), liftMoment χ V t * φ t) := by
  let : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩
  obtain ⟨h₁, h₂, h⟩ := lift_test_prod hχ hφ hWV
  simp_rw [lift_test_prod_deriv hχ.1 hφ.1 none, Option.elim_none,
    real_inner_smul_right] at h₁ h₂ h
  change Integrable _ ((torus d).prod (volume.restrict (Ioi 0))) at h₁ h₂
  have he₁ := integral_integral_symm
    (f := fun t x => deriv φ t * inner ℝ (W (x, t)) (χ x)) h₁.swap
  have he₂ := integral_integral_symm
    (f := fun t x => φ t * inner ℝ (V (x, t)) (χ x)) h₂.swap
  simpa only [integral_const_mul, liftMoment, mul_comm] using
    he₁.trans (h.trans (congrArg Neg.neg he₂.symm))

private theorem lift_moment_phase {d m : ℕ} {χ : Point d → Vec (Fin d × Fin m)}
    (hχ : TorusSmooth χ) {W V : LiftLp d m} {i : Fin d} (hWV : LiftWeakStep (some i) W V)
    {φ : ℝ → ℝ} (hφ : DepthTest φ) :
    (∫ t in Ioi (0 : ℝ), liftMoment (fun x => fderiv ℝ χ x (basis i)) W t * φ t) =
      -(∫ t in Ioi (0 : ℝ), liftMoment χ V t * φ t) := by
  let : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩
  obtain ⟨h₁, h₂, h⟩ := lift_test_prod hχ hφ hWV
  simp_rw [lift_test_prod_deriv hχ.1 hφ.1 (some i), Option.elim_some,
    real_inner_smul_right] at h₁ h₂ h
  change Integrable _ ((torus d).prod (volume.restrict (Ioi 0))) at h₁ h₂
  have he₁ := integral_integral_symm
    (f := fun t x => φ t * inner ℝ (W (x, t)) (fderiv ℝ χ x (basis i))) h₁.swap
  have he₂ := integral_integral_symm
    (f := fun t x => φ t * inner ℝ (V (x, t)) (χ x)) h₂.swap
  simpa only [integral_const_mul, liftMoment, mul_comm] using
    he₁.trans (h.trans (congrArg Neg.neg he₂.symm))


public theorem lift_moment_sq_bound {d m : ℕ} {χ : Point d → Vec (Fin d × Fin m)}
    (hχ : Continuous χ) {C : ℝ} (hC : ∀ x, ‖χ x‖ ≤ C) (W : LiftLp d m) :
    MemLp (liftMoment χ W) 2 (volume.restrict (Ioi (0 : ℝ))) ∧
    (∫ t in Ioi (0 : ℝ), liftMoment χ W t ^ 2) ≤
      C ^ 2 * ∫ z, ‖W z‖ ^ 2 ∂cylinderMeasure d := by
  let μ := torus d
  let ν := volume.restrict (Ioi (0 : ℝ))
  let : IsProbabilityMeasure μ := ⟨(TorusQuotientMeasure.proof d).2⟩
  let u (z : Point d × ℝ) := inner ℝ (W z) (χ z.1)
  have hW : MemLp (⇑W) 2 (μ.prod ν) := Lp.memLp W
  have hsm : AEStronglyMeasurable u (μ.prod ν) := hW.aestronglyMeasurable.inner
    (hχ.comp continuous_fst).aestronglyMeasurable
  have hu : MemLp u 2 (μ.prod ν) := hW.of_le_mul hsm (Eventually.of_forall fun z => by
    calc
      ‖u z‖ ≤ ‖W z‖ * ‖χ z.1‖ := abs_real_inner_le_norm _ _
      _ ≤ C * ‖W z‖ := by rw [mul_comm C]; exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
  have hf (p : Point d × ℝ → ℝ) (hp : AEStronglyMeasurable p (μ.prod ν)) :
      AEStronglyMeasurable (fun t => ∫ x, p (x, t) ∂μ) ν := hp.prod_swap.integral_prod_right'
  have hj := hu.integrable_sq.integral_prod_right
  have hle : ∀ᵐ t ∂ν, liftMoment χ W t ^ 2 ≤ ∫ x, u (x, t) ^ 2 ∂μ := by
    filter_upwards [hu.integrable_sq.prod_left_ae, hsm.prodMk_right] with t ht ht'
    have hu₂ : MemLp (fun x => u (x, t)) 2 μ := (memLp_two_iff_integrable_sq ht').2 ht
    have hc : ConvexOn ℝ univ (fun x : ℝ => x ^ 2) := (by decide : Even 2).convexOn_pow
    have he := hc.map_integral_le ((continuous_id.pow 2).continuousOn) isClosed_univ
      (Eventually.of_forall (fun _ => mem_univ _)) (hu₂.integrable (by norm_num)) ht
    exact he
  have hm : MemLp (liftMoment χ W) 2 ν := (memLp_two_iff_integrable_sq (hf u hsm)).2
    (hj.mono' ((hf u hsm).pow 2) (hle.mono fun t ht => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact ht))
  refine ⟨hm, ?_⟩
  calc
    _ ≤ ∫ t, ∫ x, u (x, t) ^ 2 ∂μ ∂ν := integral_mono_ae hm.integrable_sq hj hle
    _ = ∫ z, u z ^ 2 ∂(μ.prod ν) :=
      integral_integral_symm (f := fun t x => u (x, t) ^ 2) hu.integrable_sq.swap
    _ ≤ C ^ 2 * ∫ z, ‖W z‖ ^ 2 ∂cylinderMeasure d := by
      rw [← integral_const_mul]
      have hWI := (memLp_two_iff_integrable_sq_norm hW.aestronglyMeasurable).1 hW
      apply integral_mono_ae hu.integrable_sq (hWI.const_mul _)
      filter_upwards with z
      have hC₀ := (norm_nonneg (χ z.1)).trans (hC z.1)
      have hh : |u z| ≤ C * ‖W z‖ :=
        (abs_real_inner_le_norm _ _).trans (by rw [mul_comm C]; exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
      calc
        u z ^ 2 = |u z| ^ 2 := (sq_abs _).symm
        _ ≤ (C * ‖W z‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hh _
        _ = _ := mul_pow _ _ _




public theorem lift_moment_memLp {d m : ℕ} {χ : Point d → Vec (Fin d × Fin m)}
    (hχ : Continuous χ) {C : ℝ} (hC : ∀ x, ‖χ x‖ ≤ C) (W : LiftLp d m) :
    MemLp (liftMoment χ W) 2 (volume.restrict (Ioi (0 : ℝ))) :=
  (lift_moment_sq_bound hχ hC W).1

private theorem lift_depth_moments {d m : ℕ} (K : List (Option (Fin d)) → LiftLp d m)
    (hK : ∀ w, LiftWeakStep none (K w) (K (none :: w)))
    {χ : Point d → Vec (Fin d × Fin m)} (hχ : TorusSmooth χ)
    {C : ℝ} (hC : ∀ x, ‖χ x‖ ≤ C) (w : List (Option (Fin d))) :
    ∃ g : ℕ → ℝ → ℝ, (∀ j, Continuous (g j)) ∧
      (∀ j, g j =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        liftMoment χ (K (List.replicate j none ++ w))) ∧
      (∀ j t, 0 ≤ t → HasDerivWithinAt (g j) (g (j + 1) t) (Ici 0) t) := by
  let u (j : ℕ) := liftMoment χ (K (List.replicate j none ++ w))
  let f (j : ℕ) := (Ioi (0 : ℝ)).indicator (u j)
  have hm (j : ℕ) : MemLp (f j) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioi).2 (lift_moment_memLp hχ.1.continuous hC _)
  have hEq (j : ℕ) : f j =ᵐ[volume.restrict (Ioi (0 : ℝ))] u j :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht => indicator_of_mem ht _
  have h (j : ℕ) (φ : ℝ → ℝ) (hφ : DepthTest φ) :
      (∫ x, f j x * deriv φ x) = -(∫ x, f (j + 1) x * φ x) := by
    have he (k : ℕ) (v : ℝ → ℝ) :
        (∫ x, f k x * v x) = ∫ x in Ioi (0 : ℝ), u k x * v x := by
      rw [← integral_indicator measurableSet_Ioi]
      congr 1
      ext1 x
      by_cases hx : x ∈ Ioi (0 : ℝ) <;> simp [f, hx]
    rw [he, he]
    have hstep := lift_moment_depth hχ (hK (List.replicate j none ++ w)) hφ
    simpa only [u, List.replicate_succ, List.cons_append] using hstep
  obtain ⟨g, hg, hgu, hgd⟩ := weak_depth_representatives f
    (fun j => (hm j).locallyIntegrable (by norm_num)) h
  exact ⟨g, hg, fun j => (hgu j).trans (hEq j), hgd⟩


private theorem weakPhase_identify {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ))))
    (hg : MemLp g 2 (volume.restrict (Ioi (0 : ℝ))))
    (h : ∀ φ, DepthTest φ →
      (∫ t in Ioi (0 : ℝ), f t * φ t) = -(∫ t in Ioi (0 : ℝ), g t * φ t)) :
    g =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t => -f t := by
  let s := Ioi (0 : ℝ)
  have hs : MeasurableSet s := measurableSet_Ioi
  let F := s.indicator f
  let G := s.indicator g
  have hF : LocallyIntegrable F volume :=
    ((memLp_indicator_iff_restrict hs).2 hf).locallyIntegrable (by norm_num)
  have hG : LocallyIntegrable G volume :=
    ((memLp_indicator_iff_restrict hs).2 hg).locallyIntegrable (by norm_num)
  have he (φ u : ℝ → ℝ) :
      (∫ t, φ t * s.indicator u t) = ∫ t in s, u t * φ t := by
    rw [← integral_indicator hs]
    congr 1
    ext1 t
    by_cases ht : t ∈ s <;> simp [ht, mul_comm]
  have hzero := isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((hG.add hF).locallyIntegrableOn s) (fun φ hsm hc hpos => ?_)
  · change ∀ᵐ t ∂(volume.restrict s), g t = -f t
    rw [ae_restrict_iff' hs]
    filter_upwards [hzero] with t ht hts
    have ht' : G t + F t = 0 := ht hts
    rw [show (F t) = f t from indicator_of_mem hts _, show (G t) = g t from indicator_of_mem hts _]
      at ht'
    linarith
  · have hi {u : ℝ → ℝ} (hu : LocallyIntegrable u volume) :
        Integrable (fun x => φ x * u x) :=
      (hu.integrableOn_isCompact hc |>.continuousOn_mul hsm.continuous.continuousOn hc)
        |>.integrable_of_forall_notMem_eq_zero
          (fun x hx => mul_eq_zero_of_left (Function.notMem_support.mp fun hh => hx (subset_closure hh)) _)
    change (∫ x, φ x * (G x + F x)) = 0
    simp_rw [mul_add]
    rw [integral_add (hi hG) (hi hF), he, he, h φ (depthTest_from_compact hsm hc hpos), add_neg_cancel]

public theorem lift_moment_phase_ae {d m : ℕ}
    {χ : Point d → Vec (Fin d × Fin m)} (hχ : TorusSmooth χ)
    {W V : LiftLp d m} {i : Fin d} (hWV : LiftWeakStep (some i) W V) :
    liftMoment χ V =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t => -liftMoment (fun x => fderiv ℝ χ x (basis i)) W t := by
  obtain ⟨hder, hbound⟩ := TorusSmoothData.proof d χ hχ
  obtain ⟨C, _, hC⟩ := hbound 1
  exact weakPhase_identify
    (lift_moment_memLp (hder [i]).1.1.continuous (hC [i] (by simp)) W)
    (lift_moment_memLp hχ.1.continuous (hC [] (by simp)) V)
    (fun _ hφ => lift_moment_phase hχ hWV hφ)


@[expose] public def characterTest {d m : ℕ} (p : Fin d × Fin m) (k : Fin d → ℤ)
    (L : ℂ →L[ℝ] ℝ) (x : Point d) : Vec (Fin d × Fin m) :=
  L (cellCharacter (-k) x) • EuclideanSpace.single p (1 : ℝ)

public theorem characterTest_smooth {d m : ℕ} (p : Fin d × Fin m) (k : Fin d → ℤ)
    (L : ℂ →L[ℝ] ℝ) : TorusSmooth (characterTest p k L) := by
  obtain ⟨hs, _, _⟩ := TorusCharacterCalc.proof d (-k)
  refine ⟨(L.contDiff.comp hs.1).smul contDiff_const, fun x z => ?_⟩
  unfold characterTest
  rw [hs.2 x z]

public theorem characterTest_norm {d m : ℕ} (p : Fin d × Fin m) (k : Fin d → ℤ)
    (L : ℂ →L[ℝ] ℝ) (x : Point d) : ‖characterTest p k L x‖ ≤ ‖L‖ := by
  have hb : ‖EuclideanSpace.single p (1 : ℝ)‖ = 1 := by simp
  rw [characterTest, norm_smul, hb, mul_one]
  simpa only [(TorusCharacterCalc.proof d (-k)).2.1, mul_one] using L.le_opNorm (cellCharacter (-k) x)

/-- The real and imaginary parts of each Fourier mode admit compatible depth representatives. -/
public theorem lift_fourier_depth {d m : ℕ} (K : List (Option (Fin d)) → LiftLp d m)
    (hK : ∀ w, LiftWeakStep none (K w) (K (none :: w)))
    (p : Fin d × Fin m) (k : Fin d → ℤ) (L : ℂ →L[ℝ] ℝ) (w : List (Option (Fin d))) :
    ∃ g : ℕ → ℝ → ℝ, (∀ j, Continuous (g j)) ∧
      (∀ j, g j =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        liftMoment (characterTest p k L) (K (List.replicate j none ++ w))) ∧
      (∀ j t, 0 ≤ t → HasDerivWithinAt (g j) (g (j + 1) t) (Ici 0) t) :=
  lift_depth_moments K hK (characterTest_smooth p k L) (characterTest_norm p k L) w

/-- A unit-interval estimate, including the boundary point. -/
public theorem depth_uniform {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt f (g t) (Ici 0) t)
    (hfm : MemLp f 2 (volume.restrict (Ioi (0 : ℝ))))
    (hgm : MemLp g 2 (volume.restrict (Ioi (0 : ℝ))))
    (t : ℝ) (ht : 0 ≤ t) :
    f t ^ 2 ≤ 2 * (∫ x in Ioi (0 : ℝ), f x ^ 2) + ∫ x in Ioi (0 : ℝ), g x ^ 2 := by
  let ν := volume.restrict (Ioi (0 : ℝ))
  let B : ℝ := ∫ x, f x ^ 2 + g x ^ 2 ∂ν
  have hB : Integrable (fun x => f x ^ 2 + g x ^ 2) ν := hfm.integrable_sq.add hgm.integrable_sq
  have hle (s : ℝ) (hs : s ∈ Ioc t (t + 1)) : f t ^ 2 ≤ f s ^ 2 + B := by
    have hftc : (∫ x in t..s, 2 * f x * g x) = f s ^ 2 - f t ^ 2 := by
      apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs.1.le
        (hf.pow 2).continuousOn
      · intro x hx
        have hh := (hd x (ht.trans hx.1.le)).pow 2
        have hm := hh.mono (show Ioi x ⊆ Ici 0 from fun y hy => ht.trans (hx.1.le.trans hy.le))
        simpa [pow_one, mul_assoc] using hm
      · exact ((continuous_const.mul hf).mul hg).intervalIntegrable _ _
    have hlow : -B ≤ ∫ x in t..s, 2 * f x * g x := by
      rw [intervalIntegral.integral_of_le hs.1.le]
      have hi : IntegrableOn (fun x => 2 * f x * g x) (Ioc t s) volume :=
        ((continuous_const.mul hf).mul hg).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hj : IntegrableOn (fun x => -(f x ^ 2 + g x ^ 2)) (Ioc t s) volume :=
        ((hf.pow 2).add (hg.pow 2)).neg.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hm := integral_mono_ae hj hi (Eventually.of_forall fun x => by nlinarith [sq_nonneg (f x + g x)])
      rw [integral_neg] at hm
      have hsub : volume.restrict (Ioc t s) ≤ ν :=
        Measure.restrict_mono (fun x hx => ht.trans_lt hx.1) le_rfl
      exact (neg_le_neg (integral_mono_measure hsub (Eventually.of_forall fun x => by positivity) hB)).trans hm
    linarith
  have hi : IntegrableOn (fun s => f s ^ 2 + B) (Ioc t (t + 1)) volume :=
    ((hf.pow 2).add continuous_const).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hmono : (∫ _ in Ioc t (t + 1), f t ^ 2) ≤ ∫ s in Ioc t (t + 1), f s ^ 2 + B :=
    setIntegral_mono_on (integrable_const _) hi measurableSet_Ioc hle
  have hmass : (volume : Measure ℝ).real (Ioc t (t + 1)) = 1 := by
    simp [Measure.real, Real.volume_Ioc]
  have hfi : IntegrableOn (fun x => f x ^ 2) (Ioc t (t + 1)) volume :=
    (hf.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [setIntegral_const, hmass, one_smul, integral_add hfi (integrable_const _),
    setIntegral_const, hmass, one_smul] at hmono
  have hsub : volume.restrict (Ioc t (t + 1)) ≤ ν :=
    Measure.restrict_mono (fun x hx => ht.trans_lt hx.1) le_rfl
  have hI := integral_mono_measure hsub (Eventually.of_forall fun x => sq_nonneg (f x)) hfm.integrable_sq
  dsimp [B] at hmono
  rw [integral_add hfm.integrable_sq hgm.integrable_sq] at hmono
  linarith

end LiftSmooth
end BoundaryLayers
