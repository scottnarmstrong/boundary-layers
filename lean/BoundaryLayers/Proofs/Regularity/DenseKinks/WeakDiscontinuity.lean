/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Points
import BoundaryLayers.Proofs.Bdry.DirichletAndNeumannReductionsBeforeAveraging.Pairing
import BoundaryLayers.Proofs.Found.SurfaceGraphArea.Main

/-! A zero-mean weak test for discontinuity of the Neumann datum. -/

open MeasureTheory Filter Set
open scoped Topology ENNReal

noncomputable section

namespace BoundaryLayers.DenseKinks

/-- A nonzero limit of the scaled, zero-mean test pairings excludes continuity
of every surface-almost-everywhere representative. -/
public theorem weak_discontinuity_of_tests {D : ℕ} (hD : 1 ≤ D) {Ω : Domain (D + 1)}
    {gbar : Point (D + 1) → Vec (NeumannIndex (D + 1) 1)}
    {h : Field (D + 1) 1} (hh : WeakTangentialDatum Ω gbar h)
    {p : Point (D + 1)} {φ : ℝ → Field (D + 1) 1}
    {M V : ℝ} (hM : 0 ≤ M) (hV : V ≠ 0)
    (hφ : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) (φ r) ∧
      (∀ x ∉ Metric.ball p r, φ r x = 0) ∧
      (∀ x, ‖φ r x‖ ≤ M))
    (hmean : Tendsto (fun r : ℝ => (r ^ D)⁻¹ • ∫ x, φ r x ∂surface Ω)
      (𝓝[>] 0) (𝓝 0))
    (hlim : Tendsto (fun r => (r ^ D)⁻¹ * neumannBoundary Ω 0 gbar (φ r))
      (𝓝[>] 0) (𝓝 V)) :
    ∀ h', h' =ᵐ[surface Ω] h → ¬ ContinuousWithinAt h' (boundary Ω) p := by
  intro h' he hcont
  let μ := surface Ω
  let hd : 2 ≤ D + 1 := by omega
  let : IsFiniteMeasure μ := BdryError.surfaceFinite Ω hd
  obtain ⟨B, hB, hball⟩ := DomainSurfaceBall.proof Ω hd
  have hm (r : ℝ) (hr : 0 < r) : μ.real (Metric.ball p r) ≤ B * r ^ D := by
    have h := hball Ω.interior Ω.normal (BdryError.reference Ω) p r hr
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hAE : ∀ᵐ x ∂μ, x ∈ boundary Ω := BdryError.boundaryAE Ω
  let F (r : ℝ) := (r ^ D)⁻¹ * neumannBoundary Ω 0 gbar (φ r) -
    inner ℝ (h' p) ((r ^ D)⁻¹ • ∫ x, φ r x ∂μ)
  have hlimF : Tendsto F (𝓝[>] 0) (𝓝 V) := by
    have hsub := ((innerSL ℝ (h' p)).continuous.continuousAt.tendsto.comp hmean)
    change Tendsto (fun r : ℝ => inner ℝ (h' p) ((r ^ D)⁻¹ • ∫ x, φ r x ∂μ))
      (𝓝[>] 0) (𝓝 (inner ℝ (h' p) 0)) at hsub
    simpa only [F, inner_zero_right, sub_zero] using hlim.sub hsub
  have hzero : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ := ε / (2 * (B * M + 1))
    have hδ : 0 < δ := by positivity
    obtain ⟨ρ, hρ, hρ'⟩ := Metric.mem_nhdsWithin_iff.mp (hcont (Metric.ball_mem_nhds _ hδ))
    have hl : ∀ᶠ r : ℝ in 𝓝[>] 0, r < ρ := nhdsWithin_le_nhds (gt_mem_nhds hρ)
    filter_upwards [hφ, hl, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hφr hrρ hr
    obtain ⟨hs, hsupport, hsup⟩ := hφr
    have hφI : MemLp (φ r) ⊤ μ :=
      memLp_top_of_bound hs.continuous.aestronglyMeasurable M (Eventually.of_forall hsup)
    have h1 : Integrable (fun x => inner ℝ (h x) (φ r x)) μ := by
      have hL : MemLp (fun x => inner ℝ (h x) (φ r x)) ⊤ μ :=
        (innerSL ℝ).memLp_of_bilin ⊤ hh.1 hφI
      exact hL.integrable le_top
    have h2 : Integrable (fun x => inner ℝ (h' p) (φ r x)) μ :=
      ((innerSL ℝ (h' p)).integrable_comp (hφI.integrable le_top))
    have hmean' : (∫ x, inner ℝ (h' p) (φ r x) ∂μ) =
        inner ℝ (h' p) (∫ x, φ r x ∂μ) :=
      (innerSL ℝ (h' p)).integral_comp_comm (hφI.integrable le_top)
    have hf : (∫ x, inner ℝ (h' x - h' p) (φ r x) ∂μ) =
        neumannBoundary Ω 0 gbar (φ r) - inner ℝ (h' p) (∫ x, φ r x ∂μ) := by
      have heq : (fun x => inner ℝ (h' x - h' p) (φ r x)) =ᵐ[μ]
          (fun x => inner ℝ (h x) (φ r x) - inner ℝ (h' p) (φ r x)) :=
        he.mono fun x hx => by
          change inner ℝ (h' x - h' p) (φ r x) = _
          rw [hx, inner_sub_left]
      rw [integral_congr_ae heq, integral_sub h1 h2, hmean', hh.2 _ hs]
    let f (x : Point (D + 1)) := inner ℝ (h' x - h' p) (φ r x)
    have hRestrict : (∫ x, f x ∂μ) = ∫ x in Metric.ball p r, f x ∂μ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [f, hsupport x hx]).symm
    have hbound : ∀ᵐ x ∂μ.restrict (Metric.ball p r), ‖f x‖ ≤ δ * M := by
      have hae := (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mpr
        (hAE.mono fun x hx hxr => by
          have hxr' : x ∈ Metric.ball p ρ := Metric.ball_subset_ball hrρ.le hxr
          have hhx := hρ' ⟨hxr', hx⟩
          have hhx' : ‖h' x - h' p‖ ≤ δ := (by simpa only [mem_preimage, Metric.mem_ball,
              dist_eq_norm] using hhx : ‖h' x - h' p‖ < δ).le
          change ‖inner ℝ (h' x - h' p) (φ r x)‖ ≤ δ * M
          exact (norm_inner_le_norm _ _).trans
            (mul_le_mul hhx' (hsup x) (norm_nonneg _) hδ.le))
      exact hae
    have hmr : (μ.restrict (Metric.ball p r)).real univ ≤ B * r ^ D := by
      simpa only [Measure.real, Measure.restrict_apply_univ] using hm r hr
    have hi := (norm_integral_le_of_norm_le_const hbound).trans
      (mul_le_mul_of_nonneg_left hmr (mul_nonneg hδ.le hM))
    have hrD : 0 < r ^ D := pow_pos hr D
    rw [Real.dist_eq, sub_zero, show F r = (r ^ D)⁻¹ * ∫ x in Metric.ball p r, f x ∂μ by
      rw [← hRestrict, hf]
      simp only [F, real_inner_smul_right, mul_sub]]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hrD), ← Real.norm_eq_abs]
    calc
      (r ^ D)⁻¹ * ‖∫ x in Metric.ball p r, f x ∂μ‖ ≤ (r ^ D)⁻¹ * (δ * M * (B * r ^ D)) :=
        mul_le_mul_of_nonneg_left hi (by positivity)
      _ = δ * (B * M) := by field_simp
      _ < ε := by
        dsimp [δ]
        rw [div_mul_eq_mul_div]
        apply (div_lt_iff₀ (by positivity)).2
        have hp := mul_nonneg hε.le (mul_nonneg hB.le hM)
        nlinarith
  exact hV (tendsto_nhds_unique hlimF hzero)

end BoundaryLayers.DenseKinks
