/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Principal
import Mathlib.MeasureTheory.Integral.Prod
import all BoundaryLayers.Proofs.Regularity.SpacesNoKink.Weak
import all BoundaryLayers.Proofs.Regularity.Cone.Derivatives
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Polar integration. -/

open MeasureTheory Set Metric Function Filter Topology
open scoped ContDiff

namespace BoundaryLayers.Principal

variable {D : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
theorem polar_integral [Nontrivial (Point D)] (f : Point D → V) :
    ∫ x, f x =
    ∫ z : sphere (0 : Point D) 1 × Ioi (0 : ℝ), f ((z.2 : ℝ) • (z.1 : Point D))
        ∂((volume : Measure (Point D)).toSphere.prod (Measure.volumeIoiPow (D - 1))) := by
  let e := homeomorphUnitSphereProd (Point D)
  let μ := (volume : Measure (Point D))
  let g : sphere (0 : Point D) 1 × Ioi (0 : ℝ) → V := f ∘ Subtype.val ∘ e.symm
  have he := μ.measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin] at he
  calc
    _ = ∫ x : ({(0 : Point D)}ᶜ : Set (Point D)), f (x : Point D) ∂(μ.comap (↑)) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
    _ = ∫ z, g z ∂(μ.toSphere.prod (Measure.volumeIoiPow (D - 1))) := by
      rw [← he.integral_comp e.measurableEmbedding]
      simp [g, e]
    _ = _ := rfl

omit [CompleteSpace V] in
theorem polar_separated [Nontrivial (Point D)] (f : ℝ → ℝ) (g : Point D → V) :
    ∫ x : Point D, f ‖x‖ • g (‖x‖⁻¹ • x) =
      (∫ r in Ioi (0 : ℝ), (r ^ (D - 1)) * f r) •
        ∫ σ : sphere (0 : Point D) 1, g σ ∂(volume : Measure (Point D)).toSphere := by
  let μ := (volume : Measure (Point D)).toSphere
  let ν := Measure.volumeIoiPow (D - 1)
  rw [polar_integral]
  have he (z : sphere (0 : Point D) 1 × Ioi (0 : ℝ)) :
      ‖(z.2 : ℝ) • (z.1 : Point D)‖ = (z.2 : ℝ) := by
    have hz : ‖(z.1 : Point D)‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using z.1.property
    rw [norm_smul, Real.norm_of_nonneg z.2.property.le, hz, mul_one]
  have hdir (z : sphere (0 : Point D) 1 × Ioi (0 : ℝ)) :
      (z.2 : ℝ)⁻¹ • ((z.2 : ℝ) • (z.1 : Point D)) = (z.1 : Point D) := by
    rw [smul_smul, inv_mul_cancel₀ z.2.property.ne', one_smul]
  simp_rw [he, hdir]
  rw [← integral_prod_swap]
  change (∫ z : Ioi (0 : ℝ) × sphere (0 : Point D) 1, f z.1 • g z.2 ∂ν.prod μ) = _
  rw [integral_prod_smul (μ := ν) (ν := μ)
    (fun r : Ioi (0 : ℝ) => f r) (fun σ : sphere (0 : Point D) 1 => g σ)]
  congr 1
  dsimp only [ν]
  rw [Measure.volumeIoiPow]
  simp only [ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul]
  · rw [← integral_subtype_comap measurableSet_Ioi
        (fun r : ℝ => r ^ (D - 1) * f r)]
    apply integral_congr_ae
    exact Eventually.of_forall fun r => by
      dsimp only
      rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg r.property.le _), smul_eq_mul]
  · fun_prop

omit [CompleteSpace V] in
/-- A radial test against a mean-zero critical kernel has zero pairing at every truncation. -/
theorem radial_truncation_zero [Nontrivial (Point D)] (Θ : Point D → V)
    (hmean : ∫ σ : sphere (0 : Point D) 1, Θ σ ∂(volume : Measure (Point D)).toSphere = 0)
    (η : ℝ → ℝ) (ε : ℝ) :
    ∫ x : Point D in {x | ε < ‖x‖}, η ‖x‖ • (‖x‖ ^ D)⁻¹ • Θ (‖x‖⁻¹ • x) = 0 := by
  have hm : MeasurableSet {x : Point D | ε < ‖x‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  rw [← integral_indicator hm]
  let f := (Ioi ε).indicator (fun r : ℝ => η r * (r ^ D)⁻¹)
  have he : {x : Point D | ε < ‖x‖}.indicator
      (fun x => η ‖x‖ • (‖x‖ ^ D)⁻¹ • Θ (‖x‖⁻¹ • x)) =
      fun x => f ‖x‖ • Θ (‖x‖⁻¹ • x) := by
    funext x
    by_cases hx : ε < ‖x‖
    · rw [indicator_of_mem (show x ∈ {x : Point D | ε < ‖x‖} from hx),
        show f ‖x‖ = η ‖x‖ * (‖x‖ ^ D)⁻¹ from indicator_of_mem (show ‖x‖ ∈ Ioi ε from hx) _, smul_smul]
    · rw [indicator_of_notMem (show x ∉ {x : Point D | ε < ‖x‖} from hx),
        show f ‖x‖ = 0 from indicator_of_notMem (show ‖x‖ ∉ Ioi ε from hx) _, zero_smul]
  rw [he, polar_separated, hmean, smul_zero]

noncomputable def criticalKernel (a : Point D) (Θ : Point D → V) (x : Point D) : V :=
  (‖x - a‖ ^ D)⁻¹ • Θ (‖x - a‖⁻¹ • (x - a))

omit [CompleteSpace V] in
private theorem kernel_norm (a : Point D) {Θ : Point D → V} {S : ℝ}
    (hS : ∀ u, ‖u‖ = 1 → ‖Θ u‖ ≤ S) {x : Point D} (hx : x ≠ a) :
    ‖criticalKernel a Θ x‖ ≤ S * (‖x - a‖ ^ D)⁻¹ := by
  have hr := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hu : ‖‖x - a‖⁻¹ • (x - a)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  rw [criticalKernel, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right (hS _ hu) (by positivity)

omit [CompleteSpace V] in
private theorem kernel_measurable [Nontrivial (Point D)] (a : Point D) {Θ : Point D → V}
    (hΘ : ContinuousOn Θ (sphere 0 1)) :
    AEStronglyMeasurable (criticalKernel a Θ) volume := by
  have hnorm : Continuous (fun x : Point D => ‖x - a‖) := by fun_prop
  have hne (x : Point D) (hx : x ∈ ({a}ᶜ : Set (Point D))) : ‖x - a‖ ≠ 0 := by
    rw [norm_ne_zero_iff, sub_ne_zero]
    exact hx
  have hinv := hnorm.continuousOn.inv₀ hne
  have hang : ContinuousOn (fun x : Point D => ‖x - a‖⁻¹ • (x - a)) {a}ᶜ :=
    hinv.smul (continuous_id.sub (continuous_const (y := a))).continuousOn
  have hmap : MapsTo (fun x : Point D => ‖x - a‖⁻¹ • (x - a)) {a}ᶜ (sphere 0 1) := by
    intro x hx
    rw [mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hne x hx)]
  have hh : ContinuousOn (criticalKernel a Θ) {a}ᶜ := by
    exact (hinv.pow D).smul (hΘ.comp hang hmap) |>.congr fun x _ => by
      simp [criticalKernel]
  have hm := hh.aestronglyMeasurable (μ := volume) (measurableSet_singleton a).compl
  rwa [restrict_compl_singleton] at hm

omit [CompleteSpace V] in
private theorem centered_radial_truncation_zero [Nontrivial (Point D)] (a : Point D)
    (Θ : Point D → V)
    (hmean : ∫ σ : sphere (0 : Point D) 1, Θ σ ∂(volume : Measure (Point D)).toSphere = 0)
    (η : ℝ → ℝ) (ε : ℝ) :
    ∫ x : Point D in {x | ε < ‖x - a‖}, η ‖x - a‖ • criticalKernel a Θ x = 0 := by
  let f := {x : Point D | ε < ‖x‖}.indicator
    fun x => η ‖x‖ • (‖x‖ ^ D)⁻¹ • Θ (‖x‖⁻¹ • x)
  have hm : MeasurableSet {x : Point D | ε < ‖x - a‖} :=
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).measurableSet
  rw [← integral_indicator hm]
  have he : {x : Point D | ε < ‖x - a‖}.indicator
      (fun x => η ‖x - a‖ • criticalKernel a Θ x) = fun x => f (x - a) := by
    funext x
    by_cases hx : ε < ‖x - a‖
    · rw [indicator_of_mem (show x ∈ {x : Point D | ε < ‖x - a‖} from hx)]
      dsimp only [f]
      rw [indicator_of_mem (show x - a ∈ {x : Point D | ε < ‖x‖} from hx)]
      rfl
    · rw [indicator_of_notMem (show x ∉ {x : Point D | ε < ‖x - a‖} from hx)]
      dsimp only [f]
      rw [indicator_of_notMem (show x - a ∉ {x : Point D | ε < ‖x‖} from hx)]
  rw [he, integral_sub_right_eq_self f a]
  simpa only [f, integral_indicator (isOpen_lt continuous_const continuous_norm).measurableSet]
    using radial_truncation_zero Θ hmean η ε

omit [CompleteSpace V] in
/-- The hard truncations converge after subtracting the value of the test on the unit ball. -/
theorem critical_pairing_limit [Nontrivial (Point D)] (hD : 1 ≤ D) (a : Point D) {Θ : Point D → V}
    (hΘ : ContinuousOn Θ (sphere 0 1))
    (hmean : ∫ σ : sphere (0 : Point D) 1, Θ σ ∂(volume : Measure (Point D)).toSphere = 0)
    {S : ℝ} (hS₀ : 0 ≤ S) (hS : ∀ u, ‖u‖ = 1 → ‖Θ u‖ ≤ S)
    {φ : Point D → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    {M : ℝ} (_hM : 0 ≤ M) (hLip : ∀ x y, ‖φ x - φ y‖ ≤ M * ‖x - y‖) :
    ∃ p : V, Tendsto (fun ε : ℝ => ∫ x in {x | ε < ‖x - a‖}, φ x • criticalKernel a Θ x)
        (𝓝[>] 0) (𝓝 p) ∧
      ‖p‖ ≤ S * (M * (∫ x, SpacesNoKink.nearKernel (0 : Point D) (D - 1) 1 x) + ∫ x, ‖φ x‖) ∧
      p = (∫ x, (φ x - (closedBall a 1).indicator (fun _ => φ a) x) • criticalKernel a Θ x) ∧
      Integrable (fun x => (φ x - (closedBall a 1).indicator (fun _ => φ a) x) • criticalKernel a Θ x) volume := by
  let ψ x := φ x - (closedBall a 1).indicator (fun _ => φ a) x
  let g x := ψ x • criticalKernel a Θ x
  let K := SpacesNoKink.nearKernel a (D - 1) 1
  have hk : D - 1 < D := by omega
  have hK := SpacesNoKink.nearKernel_integrable hD hk a one_pos
  have hφi := hφ.integrable_of_hasCompactSupport (μ := volume) hφc
  have hgm : AEStronglyMeasurable g volume :=
    (hφ.aestronglyMeasurable.sub (aestronglyMeasurable_const.indicator measurableSet_closedBall)).smul
      (kernel_measurable a hΘ)
  let dom x := S * (M * K x + ‖φ x‖)
  have hdi : Integrable dom volume := ((hK.const_mul M).add hφi.norm).const_mul S
  have hdom : ∀ᵐ x ∂volume, ‖g x‖ ≤ dom x := by
    filter_upwards [Measure.ae_ne volume a] with x hx
    let r := ‖x - a‖
    have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
    have hstep := kernel_norm a hS hx
    rw [show g x = ψ x • criticalKernel a Θ x from rfl, norm_smul]
    apply (mul_le_mul_of_nonneg_left hstep (norm_nonneg _)).trans
    by_cases hball : x ∈ closedBall a 1
    · have hl := hLip x a
      change ‖ψ x‖ * (S * (r ^ D)⁻¹) ≤ S * (M * K x + ‖φ x‖)
      rw [show ψ x = φ x - φ a by simp [ψ, indicator_of_mem hball],
        show K x = r ^ (-((D - 1 : ℕ) : ℝ)) by
          simp only [K, SpacesNoKink.nearKernel, indicator_of_mem hball, r]]
      have he : r * (r ^ D)⁻¹ = r ^ (-((D - 1 : ℕ) : ℝ)) := by
        rw [Real.rpow_neg hr.le, Real.rpow_natCast,
          show r ^ D = r ^ (D - 1) * r by rw [← pow_succ]; congr 1; omega]
        field_simp
      calc
        _ ≤ (M * r) * (S * (r ^ D)⁻¹) := mul_le_mul_of_nonneg_right hl (by positivity)
        _ = S * (M * r ^ (-((D - 1 : ℕ) : ℝ))) := by rw [← he]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hS₀
    · have hr₁ : 1 ≤ r := (lt_of_not_ge (by simpa [mem_closedBall, dist_eq_norm] using hball)).le
      have hinv : (r ^ D)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hr₁)
      change ‖ψ x‖ * (S * (r ^ D)⁻¹) ≤ S * (M * K x + ‖φ x‖)
      rw [show ψ x = φ x by simp [ψ, indicator_of_notMem hball],
        show K x = 0 from indicator_of_notMem hball _, mul_zero, zero_add]
      calc
        _ ≤ ‖φ x‖ * (S * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv hS₀) (norm_nonneg _)
        _ = _ := by ring
  have hgi := hdi.mono' hgm hdom
  refine ⟨∫ x, g x, ?_, ?_, rfl, hgi⟩
  · have hlim : Tendsto (fun ε : ℝ => ∫ x in {x | ε < ‖x - a‖}, g x)
        (𝓝[>] 0) (𝓝 (∫ x, g x)) := by
      have heq (ε : ℝ) : (∫ x in {x : Point D | ε < ‖x - a‖}, g x) =
          ∫ x, {x : Point D | ε < ‖x - a‖}.indicator g x :=
        (integral_indicator ((isOpen_lt continuous_const
          (continuous_id.sub (continuous_const (y := a))).norm).measurableSet)).symm
      simp_rw [heq]
      apply tendsto_integral_filter_of_dominated_convergence dom
      · exact Eventually.of_forall fun ε => hgm.indicator
          ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).measurableSet)
      · exact Eventually.of_forall fun ε => hdom.mono fun x hx =>
          (norm_indicator_le_norm_self _ _).trans hx
      · exact hdi
      · filter_upwards [Measure.ae_ne volume a] with x hx
        apply tendsto_const_nhds.congr'
        have hr : 0 < ‖x - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
        filter_upwards [(nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0) (Iio_mem_nhds hr)] with ε hε
        exact (indicator_of_mem (show x ∈ {x : Point D | ε < ‖x - a‖} from hε) g).symm
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    let U := {x : Point D | ε < ‖x - a‖}
    have hcut : IntegrableOn (fun x => (closedBall a 1).indicator (fun _ => φ a) x •
        criticalKernel a Θ x) U volume := by
      let A := |φ a| * (S * (ε ^ D)⁻¹)
      have hA : 0 ≤ A := by positivity
      have hmu : (volume.restrict U) (closedBall a 1) ≠ ⊤ :=
        lt_top_iff_ne_top.mp (lt_of_le_of_lt
          (Measure.restrict_le_self (s := U) (μ := volume) (closedBall a 1)) measure_closedBall_lt_top)
      have hi : Integrable ((closedBall a 1).indicator fun _ => A) (volume.restrict U) :=
        (integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const hmu)
      have hm : MeasurableSet U := (isOpen_lt continuous_const
        (continuous_id.sub continuous_const).norm).measurableSet
      apply hi.mono' ((aestronglyMeasurable_const.indicator measurableSet_closedBall).smul
        ((kernel_measurable a hΘ).restrict))
      filter_upwards [ae_restrict_mem hm] with x hx
      change ‖(closedBall a 1).indicator (fun _ => φ a) x • criticalKernel a Θ x‖ ≤
        (closedBall a 1).indicator (fun _ => A) x
      by_cases hb : x ∈ closedBall a 1
      · rw [indicator_of_mem hb, indicator_of_mem hb, norm_smul, Real.norm_eq_abs]
        have hx' : ε < ‖x - a‖ := hx
        have hxa : x ≠ a := fun h => by simp [h, not_lt_of_ge hε.le] at hx'
        apply mul_le_mul_of_nonneg_left ((kernel_norm a hS hxa).trans ?_) (abs_nonneg _)
        apply mul_le_mul_of_nonneg_left _ hS₀
        exact inv_anti₀ (pow_pos hε _) (pow_le_pow_left₀ hε.le hx'.le _)
      · simp only [indicator_of_notMem hb, zero_smul, norm_zero, le_refl]
    have hzero : (∫ x in U, (closedBall a 1).indicator (fun _ => φ a) x •
        criticalKernel a Θ x) = 0 := by
      convert centered_radial_truncation_zero a Θ hmean
        ((Iic 1).indicator fun _ => φ a) ε using 2
      funext x
      congr 1
    have he : (fun x => φ x • criticalKernel a Θ x) = fun x => g x +
        (closedBall a 1).indicator (fun _ => φ a) x • criticalKernel a Θ x := by
      funext x
      simp only [g, ψ, sub_smul, sub_add_cancel]
    change (∫ x in U, g x) = ∫ x in U, φ x • criticalKernel a Θ x
    rw [he, integral_add hgi.integrableOn hcut, hzero, add_zero]
  · calc
      _ ≤ ∫ x, ‖g x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, dom x := integral_mono_ae hgi.norm hdi hdom
      _ = _ := by
        simp only [dom, integral_const_mul, integral_add (hK.const_mul M) hφi.norm,
          SpacesNoKink.nearKernel_integral a (D - 1) one_pos, Real.one_rpow, mul_one, K]

end BoundaryLayers.Principal
