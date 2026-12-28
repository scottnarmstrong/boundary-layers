/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Taylor.Chart
public import BoundaryLayers.Proofs.Regularity.Taylor.Series
public import BoundaryLayers.Proofs.Regularity.LocalForm.Main
public import BoundaryLayers.Proofs.Regularity.Points.Kernel
public import BoundaryLayers.Proofs.Regularity.Points.Means
public import BoundaryLayers.Proofs.Bdry.DirichletComparisonOnTheBoundary.Analysis

import all BoundaryLayers.Proofs.Regularity.MainStructure.Main
import all BoundaryLayers.Proofs.Regularity.Charts.Main
import all BoundaryLayers.Proofs.Regularity.LocalForm.ChartMean

/-! The boundary estimate for an abstract kernel. -/

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BoundaryLayers.Taylor

open LocalForm

variable {D : ℕ} {I : Type} [Fintype I]

private theorem phaseAction_diff_bound {d : ℕ} {f h : Point d → Vec (I × I)}
    {v : Point d → Vec I} (hf : Continuous f) (hh : Continuous h) (hv : Continuous v)
    {K : ℝ} (hK : 0 ≤ K) (hb : ∀ t, ‖f t - h t‖ ≤ K) :
    ‖phaseAction f v - phaseAction h v‖ ≤ K * √(∫ t, ‖v t‖ ^ 2 ∂torus d) := by
  have hi (F : Point d → Vec (I × I)) (hF : Continuous F) :
      Integrable (fun t => matrixContract (F t) (v t)) (torus d) :=
    PointExpansion.phase_integrable ((matrixContract.continuous.comp hF).clm_apply hv)
  have hvi := PointExpansion.phase_integrable hv.norm
  have h1 : ∀ t, ‖matrixContract (f t - h t) (v t)‖ ≤ K * ‖v t‖ := by
    intro t
    refine ((matrixContract (I := I) (J := I)).le_opNorm₂ (f t - h t) (v t)).trans ?_
    calc
      _ ≤ (1 * K) * ‖v t‖ := by gcongr <;> first | exact matrixContract_norm | exact hb t
      _ = _ := by rw [one_mul]
  have hEq : phaseAction f v - phaseAction h v = phaseAction (fun t => f t - h t) v := by
    unfold phaseAction
    rw [← integral_sub (hi f hf) (hi h hh)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => by simp [map_sub, sub_apply])
  rw [hEq, phaseAction]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono (hi _ (hf.sub hh)).norm
    (hvi.const_mul K) h1).trans ?_)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (integral_phase_le_l2 (fun _ => hv.norm.continuousOn) (fun _ => norm_nonneg _)) hK

private theorem phase_l2_le_chart {Ω : Domain (D + 1)} {U S : Set (Point D)}
    {ψ : Point D → Point (D + 1)} (hψ : BoundaryChart Ω U ψ) (hS : IsCompact S) (hSU : S ⊆ U)
    {g : BoundaryInput (D + 1) I} (hg : SmoothDatum g) (l : ℕ)
    {x : Point D} (hx : x ∈ S) :
    √(∫ t, ‖g (ψ x, t)‖ ^ 2 ∂torus (D + 1)) ≤ chartNorm ψ S g (l + 1) := by
  have hh := le_ciSup (chart_jet_majorant hψ.isOpen hψ.smooth hg hS hSU (l + 1)) ⟨x, hx⟩
  refine le_trans ?_ hh
  have h := Finset.single_le_sum (s := Finset.range (l + 2))
    (f := fun i => √(∫ t, ‖iteratedFDeriv ℝ i (fun y => g (ψ y, t)) x‖ ^ 2 ∂torus (D + 1)))
    (fun _ _ => Real.sqrt_nonneg _) (show 0 ∈ Finset.range (l + 2) by simp)
  simpa only [norm_iteratedFDeriv_zero] using h

@[expose] public def chartLip (S : Set (Point D)) (ψ : Point D → Point (D + 1)) : ℝ :=
  open Classical in
  if h : ∃ B ≥ (0 : ℝ), ∀ x ∈ S, ‖fderiv ℝ ψ x‖ ≤ B then Classical.choose h else 0

public theorem chartLip_nonneg (S : Set (Point D)) (ψ : Point D → Point (D + 1)) :
    0 ≤ chartLip S ψ := by
  classical
  unfold chartLip
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · rfl

public theorem chartLip_bound {Ω : Domain (D + 1)} {U S : Set (Point D)}
    {ψ : Point D → Point (D + 1)} (hψ : BoundaryChart Ω U ψ) (hS : IsCompact S) (hSU : S ⊆ U)
    (hconv : Convex ℝ S) {y y₀ : Point D} (hy : y ∈ S) (hy₀ : y₀ ∈ S) :
    ‖ψ y - ψ y₀‖ ≤ chartLip S ψ * ‖y - y₀‖ := by
  have hψ' : ContDiffOn ℝ ∞ (fderiv ℝ ψ) U := hψ.smooth.fderiv_of_isOpen hψ.isOpen (by simp)
  obtain ⟨M, hM⟩ := hS.bddAbove_image (hψ'.continuousOn.norm.mono hSU)
  have hh : ∃ B ≥ (0 : ℝ), ∀ x ∈ S, ‖fderiv ℝ ψ x‖ ≤ B :=
    ⟨max M 0, le_max_right _ _, fun x hx => (hM (mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩
  classical
  rw [chartLip, dite_eq_left hh]
  exact Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (hψ.smooth.contDiffAt (hψ.isOpen.mem_nhds (hSU hx))).differentiableAt (by simp))
    (Classical.choose_spec hh).2 hconv hy₀ hy

/-- An abstract cone kernel yields the flat and Taylor estimates with constants linear in its finite table. -/
public theorem boundary_estimate (D : ℕ) (hD : 1 ≤ D) (Ω : Domain (D + 1)) :
    ∃ (C : ℕ → ℝ) (C' : Set (Point D) → (Point D → Point (D + 1)) → ℕ → ℝ),
      (∀ l, 0 ≤ C l) ∧ (∀ S ψ l, 0 ≤ C' S ψ l) ∧
      ∀ (I : Type) [Fintype I] (T : ℕ → ℕ → ℝ)
        (e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)) K₀ B K,
        IsFrame e → KernelSeries (W := Vec (I × I)) T e K₀ B K →
        ∀ (g : BoundaryInput (D + 1) I) gbar v, SmoothDatum g → ContinuousDatum Ω gbar v →
          gbar =ᵐ[surface Ω] (fun x => kernelMean K g (Ω.normal x) x) →
          ∀ κ σ, 0 < κ → κ ≤ 1 → 0 < σ →
            ∃ G : Point (D + 1) → Vec I,
              (∀ U ψ, BoundaryChart (D := D) Ω U ψ → ContDiffOn ℝ ∞ (G ∘ ψ) U) ∧
              ∀ l : ℕ,
                (∀ x₀ ∈ diophantineSet Ω κ σ, ∀ x ∈ boundary Ω,
                  ‖v x - G x‖ ≤ (C l * kernelTable D σ l T) * (κ ^ l)⁻¹ *
                    ‖x - x₀‖ ^ (l + 1) * √(∫ θ, ‖g (x, θ)‖ ^ 2 ∂torus (D + 1))) ∧
                ∀ U S ψ, BoundaryChart Ω U ψ → IsCompact S → S ⊆ U →
                  (∀ j ≤ l + 1, ∀ y ∈ S,
                    ‖iteratedFDeriv ℝ j (G ∘ ψ) y‖ ≤ (C' S ψ l * kernelTable D σ l T) *
                      (κ ^ l)⁻¹ * chartNorm ψ S g (l + 1)) ∧
                  (Convex ℝ S → ∀ y₀ ∈ S, ψ y₀ ∈ diophantineSet Ω κ σ → ∀ y ∈ S,
                    ‖v (ψ y) - ∑ i ∈ Finset.range (l + 1),
                        ((Nat.factorial i : ℝ))⁻¹ • iteratedFDeriv ℝ i (G ∘ ψ) y₀ (fun _ => y - y₀)‖ ≤
                      (C' S ψ l * kernelTable D σ l T) * (κ ^ l)⁻¹ *
                        ‖y - y₀‖ ^ (l + 1) * chartNorm ψ S g (l + 1)) := by
  obtain ⟨c, hc, hKern⟩ := smooth_kernel D (by omega)
  obtain ⟨L, hL, hLip⟩ := DirichletComparison.normalLipschitz Ω
  let C l := c l * L ^ (l + 1)
  let C' S ψ l := chartCost Ω S ψ l * c l + C l * chartLip S ψ ^ (l + 1)
  have hC l : 0 ≤ C l := mul_nonneg (hc _) (pow_nonneg hL _)
  have hC' S ψ l : 0 ≤ C' S ψ l := add_nonneg (mul_nonneg (chartCost_nonneg ..) (hc _))
    (mul_nonneg (hC _) (pow_nonneg (chartLip_nonneg ..) _))
  refine ⟨C, C', hC, hC', ?_⟩
  intro I _ T e K₀ B K he hK g gbar v hg hv hEq κ σ hκ hκ1 hσ
  have hcont := PointExpansion.kernelSeries_continuous he hK
  have hEq' := RegCharts.eqOn_of_continuousDatum hD Ω hv
    ⟨kernel_continuous hD RegLocalForm.proof RegCharts.proof he hK hg, hEq.symm⟩
  obtain ⟨J, hJ, hJb, hflat⟩ := hKern (Vec (I × I)) T e K₀ B K he hK κ σ hκ hκ1 hσ
  let G := chartAverage Ω J g
  have hG (U ψ) (hψ : BoundaryChart (D := D) Ω U ψ) : ContDiffOn ℝ ∞ (G ∘ ψ) U := chartAverage_smooth hψ hJ hg
  refine ⟨G, hG, fun l => ?_⟩
  let M := kernelTable D σ l T * (κ ^ l)⁻¹
  have hM : 0 ≤ M := mul_nonneg (kernelTable_nonneg _ _ _ _) (by positivity)
  have flat (x₀) (hx₀ : x₀ ∈ diophantineSet Ω κ σ) (x) (hx : x ∈ boundary Ω) :
      ‖v x - G x‖ ≤ C l * M * ‖x - x₀‖ ^ (l + 1) *
        √(∫ θ, ‖g (x, θ)‖ ^ 2 ∂torus (D + 1)) := by
    let n := Ω.normal x
    obtain ⟨_, _, _, hnorm⟩ := Ω.definingFunction
    have hn : ‖n‖ = 1 := (hnorm _ hx).2.1
    have hKc : Continuous (K n) := by
      rw [← continuousOn_univ]
      exact hcont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ _ => ⟨hn, mem_univ _⟩)
    have hJc : Continuous (fun θ => J (n, θ)) := by
      rw [← continuousOn_univ]
      exact hJ.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ _ => normal_mem hx)
    have hgx : Continuous (fun θ => g (x, θ)) :=
      hg.1.continuous.comp (continuous_const.prodMk continuous_id)
    have hKi := PointExpansion.phase_integrable ((matrixContract.continuous.comp hKc).clm_apply hgx)
    have hmean : phaseAction (K n) (fun t => g (x, t)) = kernelMean K g n x :=
      phaseAction_kernel hKi
    have hVe : v x = phaseAction (K n) (fun t => g (x, t)) :=
      (hEq' hx).trans hmean.symm
    rw [hVe]
    change ‖phaseAction (K n) (fun t => g (x, t)) -
      phaseAction (fun θ => J (n, θ)) (fun t => g (x, t))‖ ≤ _
    have hflat_nonneg : 0 ≤ c l * M * ‖n - Ω.normal x₀‖ ^ (l + 1) :=
      mul_nonneg (mul_nonneg (hc l) hM) (pow_nonneg (norm_nonneg _) _)
    have hh := phaseAction_diff_bound hKc hJc hgx hflat_nonneg (fun θ => by
        simpa only [M, mul_assoc] using hflat l n (Ω.normal x₀) θ hn (fun k => hx₀.2 k.1 k.2))
    refine hh.trans ?_
    have hl := hLip x hx x₀ hx₀.1
    rw [dist_eq_norm] at hl
    calc
      _ ≤ c l * M * (L * ‖x - x₀‖) ^ (l + 1) *
          √(∫ θ, ‖g (x, θ)‖ ^ 2 ∂torus (D + 1)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hl _) (mul_nonneg (hc l) hM))
          (Real.sqrt_nonneg _)
      _ = _ := by dsimp [C]; rw [mul_pow]; ring
  refine ⟨fun x₀ hx₀ x hx => by simpa only [M, mul_assoc] using flat x₀ hx₀ x hx, ?_⟩
  intro U S ψ hψ hS hSU
  have hcb (j : ℕ) (hj : j ≤ l + 1) (y : Point D) (hy : y ∈ S) :
      ‖iteratedFDeriv ℝ j (G ∘ ψ) y‖ ≤ chartCost Ω S ψ l * c l * M *
        chartNorm ψ S g (l + 1) := by
    have hh := chartAverage_bound hψ hS hSU hJ hg (K := c l * M) (mul_nonneg (hc _) hM)
      (fun i hi z hz => by simpa only [M, mul_assoc] using hJb l i hi z hz) j hj y hy
    simpa only [mul_assoc] using hh
  have hcost : chartCost Ω S ψ l * c l ≤ C' S ψ l :=
    le_add_of_nonneg_right (mul_nonneg (hC _) (pow_nonneg (chartLip_nonneg ..) _))
  have hnorm := LocalForm.chartNorm_nonneg hψ.isOpen hψ.smooth hg hS hSU (l + 1)
  refine ⟨fun j hj y hy => ?_, fun hconv y₀ hy₀ hDio y hy => ?_⟩
  · have hh := (hcb j hj y hy).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcost hM) hnorm)
    simpa only [M, mul_assoc] using hh
  · have hTaylor := chartTaylor hψ hSU (hG U ψ hψ) hconv hy₀ hy l
      (fun z hz => hcb (l + 1) le_rfl z hz)
    have hF := flat (ψ y₀) hDio (ψ y) (hψ.mapsTo y (hSU hy))
    have hcp := chartLip_bound hψ hS hSU hconv hy hy₀
    have hLp := phase_l2_le_chart hψ hS hSU hg l hy
    have hF' : ‖v (ψ y) - G (ψ y)‖ ≤
        (C l * chartLip S ψ ^ (l + 1)) * M * ‖y - y₀‖ ^ (l + 1) * chartNorm ψ S g (l + 1) := by
      refine hF.trans ?_
      calc
        _ ≤ C l * M * (chartLip S ψ * ‖y - y₀‖) ^ (l + 1) * chartNorm ψ S g (l + 1) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hcp _) (mul_nonneg (hC l) hM))
            hLp (Real.sqrt_nonneg _)
            (mul_nonneg (mul_nonneg (hC l) hM)
              (pow_nonneg (mul_nonneg (chartLip_nonneg _ _) (norm_nonneg _)) _))
        _ = _ := by rw [mul_pow]; ring
    refine (norm_sub_le_norm_sub_add_norm_sub _ (G (ψ y)) _).trans
      ((add_le_add hF' hTaylor).trans_eq ?_)
    dsimp [M, C']
    ring

end BoundaryLayers.Taylor
