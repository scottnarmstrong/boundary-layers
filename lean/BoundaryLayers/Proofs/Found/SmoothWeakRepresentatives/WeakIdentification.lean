/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Found.Problems
import BoundaryLayers.Proofs.Found.SmoothWeakRepresentatives.PatchTools
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import BoundaryLayers.Proofs.Found.SurfaceGraphArea.SurfaceArea
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Identification of weak derivatives and boundary densities in PROOF §1.2.
The boundary term uses the convention of SLN L13641–13665. -/

noncomputable section

open MeasureTheory Set Filter Function
open scoped ContDiff ENNReal Topology

namespace BoundaryLayers

variable {d m : ℕ}

public theorem scalar_test {η : Point d → ℝ} {S : Set (Point d)} (α : Fin m)
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ S) :
    EnergyTest .dirichlet S (fun x => η x • basis α) := by
  have hsub : support (fun x => η x • basis α) ⊆ support η :=
    fun x hx h => hx (by simp [h])
  exact ⟨hη.smul contDiff_const, hηc.mono hsub, fun _ => (closure_mono hsub).trans hηs⟩

public theorem deriv_scalar_test {η : Point d → ℝ} (hη : ContDiff ℝ ∞ η) (α : Fin m)
    (i : Fin d) (x : Point d) :
    derivCoord i (fun y => η y • basis α) x = derivCoord i η x • basis α := by
  rw [derivCoord, fderiv_smul_const (hη.differentiable (by simp) x)]
  rfl

public theorem inner_scalar_test (α : Fin m) (z : Value m) (a : ℝ) :
    inner ℝ z (a • basis α) = a * z α := by
  simp [basis, real_inner_smul_right, EuclideanSpace.inner_single_right]

public theorem identify_weak_gradient {S K : Set (Point d)} (hS : IsOpen S) (hK : IsCompact K)
    (hSK : S ⊆ K) {u v : Field d m} {W : FluxField d m}
    (hv : ContDiff ℝ ∞ v) (ha : v =ᵐ[volume.restrict S] u) (hw : HasWeakGradientOn S u W) :
    gradVec v =ᵐ[volume.restrict S] W := by
  have hc := classical_patch_gradient hS.measurableSet hK hSK (subset_univ _) isOpen_univ hv.contDiffOn
  let μ := (volume : Measure (Point d)).restrict S
  have he (i : Fin d) (α : Fin m) : ∀ᵐ x ∂μ, gradVec v x (i, α) = W x (i, α) := by
    let p := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d × Fin m => ℝ) (i, α)
    have hvp : MemLp (fun x => gradVec v x (i, α)) 2 μ := p.comp_memLp' hc.2.1
    have hwp : MemLp (fun x => W x (i, α)) 2 μ := p.comp_memLp' hw.2.1
    let g : Point d → ℝ := fun x => gradVec v x (i, α) - W x (i, α)
    have hi : LocallyIntegrableOn g S μ :=
      ((hvp.sub hwp).locallyIntegrable (by norm_num)).locallyIntegrableOn _
    have hz := hS.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi (fun η hη hηc hηs => by
      let φ : Field d m := fun x => η x • basis α
      have hφ := scalar_test α hη hηc hηs
      obtain ⟨_, hVi, hV⟩ := hc.2.2 i φ hφ
      obtain ⟨_, hWi, hW⟩ := hw.2.2 i φ hφ
      have hL : (∫ x in S, inner ℝ (v x) (derivCoord i φ x)) =
          ∫ x in S, inner ℝ (u x) (derivCoord i φ x) :=
        integral_congr_ae (ha.mono fun x hx => congrArg (fun z => inner ℝ z (derivCoord i φ x)) hx)
      have hR : (∫ x in S, inner ℝ (fluxRow (gradVec v) i x) (φ x)) =
          ∫ x in S, inner ℝ (fluxRow W i x) (φ x) := by linarith
      have hv' : Integrable (fun x => η x * gradVec v x (i, α)) μ := by
        simpa only [φ, inner_scalar_test, show ∀ x,
          fluxRow (gradVec v) i x α = gradVec v x (i, α) from fun _ => rfl] using hVi
      have hw' : Integrable (fun x => η x * W x (i, α)) μ := by
        simpa only [φ, inner_scalar_test, show ∀ x, fluxRow W i x α = W x (i, α) from fun _ => rfl]
          using hWi
      simp only [φ, inner_scalar_test, show ∀ Z : FluxField d m, ∀ x,
        fluxRow Z i x α = Z x (i, α) from fun _ _ => rfl] at hR
      simp only [g, smul_eq_mul, mul_sub, integral_sub hv' hw']
      exact sub_eq_zero.mpr hR)
    filter_upwards [hz, ae_restrict_mem hS.measurableSet] with x hx hs
    exact sub_eq_zero.mp (hx hs)
  have he' : ∀ᵐ x ∂μ, ∀ i α, gradVec v x (i, α) = W x (i, α) :=
    ae_all_iff.2 fun i => ae_all_iff.2 (he i)
  exact he'.mono fun x hx => by ext ⟨i, α⟩; exact hx i α

/-- Compactly supported scalar tests determine a continuous density wherever
the measure sees every ball. The support set need only carry the measure. -/
public theorem continuous_density_zero {μ : Measure (Point d)} {T U : Set (Point d)}
    {g : Point d → ℝ} (hU : IsOpen U) (hT : ∀ᵐ x ∂μ, x ∈ T)
    (hg : ContinuousOn g (T ∩ U))
    (hpos : ∀ x ∈ T ∩ U, ∀ ε > 0, 0 < μ (Metric.ball x ε))
    (htest : ∀ η : Point d → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ U →
      Integrable (fun x => η x * g x) μ ∧ (∫ x, η x * g x ∂μ) = 0) :
    EqOn g 0 (T ∩ U) := by
  intro x hx
  by_contra hn
  let b := g x
  have hb : 0 < b * g x := mul_self_pos.mpr hn
  have hnear : {y | 0 < b * g y} ∈ 𝓝[T ∩ U] x :=
    (continuousWithinAt_const.mul (hg x hx)) (Ioi_mem_nhds hb)
  obtain ⟨ε, hε, hεg⟩ := Metric.mem_nhdsWithin_iff.mp hnear
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hU x hx.2
  let r := min ε δ / 2
  have hr : 0 < r := half_pos (lt_min hε hδ)
  have hrε : r < ε := (div_lt_self (lt_min hε hδ) (by norm_num)).trans_le (min_le_left _ _)
  have hrδ : r < δ := (div_lt_self (lt_min hε hδ) (by norm_num)).trans_le (min_le_right _ _)
  let φ : ContDiffBump x := ⟨r / 2, r, half_pos hr, div_lt_self hr (by norm_num)⟩
  let η : Point d → ℝ := fun y => b * φ y
  have hηsupp : support η ⊆ support φ := fun y hy h => hy (by simp [η, h])
  have hφU : tsupport φ ⊆ U := by
    rw [φ.tsupport_eq]
    exact (Metric.closedBall_subset_ball hrδ).trans hδU
  have hηU : tsupport η ⊆ U := (closure_mono hηsupp).trans hφU
  obtain ⟨hint, heq⟩ := htest η (contDiff_const.mul φ.contDiff) (φ.hasCompactSupport.mono hηsupp) hηU
  have hnn : 0 ≤ᵐ[μ] fun y => η y * g y := by
    filter_upwards [hT] with y hy
    by_cases hyφ : y ∈ tsupport φ
    · have hycl : y ∈ Metric.closedBall x r := by simpa only [φ.tsupport_eq] using hyφ
      have hgy : 0 < b * g y := hεg ⟨Metric.closedBall_subset_ball hrε hycl,
        hy, hδU (Metric.closedBall_subset_ball hrδ hycl)⟩
      calc
        0 ≤ φ y * (b * g y) := mul_nonneg φ.nonneg hgy.le
        _ = η y * g y := by dsimp [η]; ring
    · simp [η, image_eq_zero_of_notMem_tsupport hyφ]
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp heq
  have ht₁ : ∀ᵐ y ∂μ, y ∉ Metric.ball x (r / 2) := by
    filter_upwards [hT, hzero] with y hy hzy hyb
    have hycl := Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith : r / 2 ≤ r) hyb)
    have hgy : 0 < b * g y := hεg ⟨Metric.closedBall_subset_ball hrε hycl,
      hy, hδU (Metric.closedBall_subset_ball hrδ hycl)⟩
    exact hgy.ne' (by simpa only [η, φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hyb),
      mul_one, Pi.zero_apply] using hzy)
  have hnull : μ {y | y ∈ Metric.ball x (r / 2)} = 0 := by
    simpa only [ae_iff, not_not] using ht₁
  exact (hpos x hx (r / 2) (half_pos hr)).ne' hnull

public theorem surface_pos_at_frontier (Ω : Domain d) (D : Set (Point d))
    (n : Point d → Point d) (hd : 2 ≤ d) (hclass : InDomainClass Ω D n)
    {x : Point d} (hx : x ∈ frontier D) {r : ℝ} (hr : 0 < r) :
    0 < domainSurface D (Metric.ball x r) := by
  obtain ⟨ρ, _, hρ, _, _, hc⟩ := DomainClassCharts.proof Ω hd
  obtain ⟨E, h, hg, _⟩ := hc D n hclass x hx
  let γ := fun z => x + E z - h z • n x
  let U := Metric.ball (0 : Point (d - 1)) ρ
  have hγ : Continuous γ := (continuous_const.add E.continuous).sub
    (hg.2.2.1.continuous.smul continuous_const)
  have hγ0 : γ 0 = x := by simp [γ, hg.2.2.2.1]
  have hN : U ∩ γ ⁻¹' Metric.ball x r ∈ 𝓝 (0 : Point (d - 1)) :=
    (Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage hγ)).mem_nhds
      ⟨Metric.mem_ball_self hρ, by simpa only [mem_preimage, hγ0] using Metric.mem_ball_self hr⟩
  let w := fun z => ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ h z‖ ^ 2))
  let μ := (volume : Measure (Point (d - 1))).restrict U
  have hw : μ ≤ μ.withDensity w := by
    have h1 (z : Point (d - 1)) : 1 ≤ w z := by
      have hsq : 1 ≤ Real.sqrt (1 + ‖fderiv ℝ h z‖ ^ 2) :=
        Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
      simpa only [w, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hsq
    have hle : μ.withDensity 1 ≤ μ.withDensity w :=
      withDensity_mono (Eventually.of_forall h1)
    exact (withDensity_one (μ := μ)).symm.le.trans hle
  have he := GraphSurfaceArea.proof D x (n x) ρ E h hd hρ hg
  have hle : (volume : Measure (Point (d - 1))) (U ∩ γ ⁻¹' Metric.ball x r) ≤
      domainSurface D (Metric.ball x r) := calc
    _ = volume.restrict U (γ ⁻¹' Metric.ball x r) := by
      rw [Measure.restrict_apply (hγ.measurable measurableSet_ball), inter_comm]
    _ ≤ (volume.restrict U).withDensity w (γ ⁻¹' Metric.ball x r) := hw _
    _ = (domainSurface D).restrict (γ '' U) (Metric.ball x r) := by
      rw [← he, Measure.map_apply hγ.measurable measurableSet_ball]
    _ ≤ _ := Measure.restrict_le_self _
  exact (Measure.measure_pos_of_mem_nhds volume hN).trans_le hle

public theorem continuous_boundary_normal (Ω : Domain d) (D : Set (Point d))
    (n : Point d → Point d) (hclass : InDomainClass Ω D n) : ContinuousOn n (frontier D) := by
  rcases hclass with ⟨s, hs, z, hD, hn⟩ | ⟨ν, _, a, _, hn⟩ | rfl
  · let e := (Homeomorph.smulOfNeZero s (zero_lt_one.trans_le hs).ne' :
        Point d ≃ₜ Point d).trans (Homeomorph.addRight z)
    have he : D = e '' Ω.interior := hD
    obtain ⟨U, _, hU, hC⟩ := Ω.smoothNormal
    have hc : Continuous (fun x : Point d => s⁻¹ • (x - z)) :=
      (continuous_id.sub continuous_const).const_smul s⁻¹
    refine (hC.continuousOn.comp hc.continuousOn ?_).congr hn
    intro x hx
    apply hU
    rw [he, ← e.image_frontier] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    change s⁻¹ • (s • y + z - z) ∈ frontier Ω.interior
    simpa [smul_smul, inv_mul_cancel₀ (zero_lt_one.trans_le hs).ne'] using hy
  · exact continuousOn_const.congr hn
  · simp

end BoundaryLayers
