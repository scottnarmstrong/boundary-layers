/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Main.Points
public import BoundaryLayers.Statements.Regularity.Point
public import BoundaryLayers.Statements.Regularity.Cones
import BoundaryLayers.Proofs.Regularity.Points.Data
import BoundaryLayers.Proofs.Regularity.Points.Geometry
import BoundaryLayers.Proofs.Regularity.Points.Kernel
import all BoundaryLayers.Proofs.Regularity.Points.Means
import all BoundaryLayers.Proofs.Regularity.MainStructure.Structure
import all BoundaryLayers.Proofs.Regularity.Charts.Main
import BoundaryLayers.Proofs.Regularity.Series.CapInverse
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Expansions of the homogenized data at the points with rational normal. -/

open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace BoundaryLayers.PointExpansion

variable {d D : ℕ} {ι : Type} [Fintype ι]

local instance phaseMeasure (d : ℕ) : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩

private theorem represent (hD : 1 ≤ D)
    {Ω : Domain (D + 1)} {g : BoundaryInput (D + 1) ι} {gbar v : Point (D + 1) → Vec ι}
    {C e K₀ B K} (he : IsFrame e) (hK : KernelSeries C e K₀ B (K : Point (D + 1) → _ → Vec (ι × ι)))
    (hg : SmoothDatum g) (hv : ContinuousDatum Ω gbar v)
    (hEq : gbar =ᵐ[surface Ω] fun x => kernelMean K g (Ω.normal x) x) :
    ∃ (C' : ℕ → ℕ → ℝ) (F₀ : _) (B' : _) (F : Point (D + 1) → Point (D + 1) → Vec ι),
      KernelSeries C' e F₀ B' F ∧ ∀ x ∈ boundary Ω, v x = average (F (Ω.normal x)) := by
  obtain ⟨X, hX, hXeq⟩ := exists_normal_inverse hD Ω
  obtain ⟨C', F₀, B', hF⟩ := absorb_datum he hK hg hX
  let F (n y) := LocalForm.matrixContract (K n y) (g (X n, y))
  refine ⟨C', F₀, B', F, hF, ?_⟩
  have hFc := kernelSeries_continuous he hF
  have hSphere : {n : Point (D + 1) | ‖n‖ = 1} = Metric.sphere 0 1 := by
    ext n
    simp
  have hsc : IsCompact {n : Point (D + 1) | ‖n‖ = 1} := hSphere ▸ isCompact_sphere 0 1
  have hAv := continuousOn_average hsc hFc
  obtain ⟨_, _, _, hunit⟩ := Ω.definingFunction
  have hun (x) (hx : x ∈ boundary Ω) : ‖Ω.normal x‖ = 1 := (hunit x hx).2.1
  obtain ⟨U, _, hU, hns⟩ := Ω.smoothNormal
  have hw : ContinuousDatum Ω gbar (fun x => average (F (Ω.normal x))) := by
    refine ⟨hAv.comp (hns.continuousOn.mono hU) (fun x hx => hun x hx), ?_⟩
    filter_upwards [hEq, ae_on_boundary Ω] with x hx hxb
    refine (kernelMean_eq_average (phase_integrable (continuous_phase hFc (hun x hxb))) ?_).symm.trans hx.symm
    intro y i
    rw [hXeq x hxb]
    rfl
  exact RegCharts.eqOn_of_continuousDatum hD Ω hv hw

private theorem extend_shell {b : Point D → Vec ι} (hb : ContDiffOn ℝ ∞ b (shell D)) :
    ∃ B : Point D → Vec ι, ContDiff ℝ ∞ B ∧ ∀ θ, ‖θ‖ = 1 → B θ = b θ := by
  let χ (θ : Point D) := Real.smoothTransition (4 * ‖θ‖ ^ 2 - 2) *
    Real.smoothTransition (4 - 2 * ‖θ‖ ^ 2)
  have hχ : ContDiff ℝ ∞ χ := by
    exact (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp
        (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ))))
  refine ⟨fun θ => χ θ • b θ, contDiff_iff_contDiffAt.mpr fun θ => ?_, fun θ hθ => ?_⟩
  · by_cases ht : θ ∈ shell D
    · exact hχ.contDiffAt.smul (hb.contDiffAt
        (((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).mem_nhds ht))
    apply (contDiffAt_const (c := (0 : Vec ι))).congr_of_eventuallyEq
    have he : ‖θ‖ ≤ 1 / 2 ∨ 2 ≤ ‖θ‖ := by
      simpa only [shell, mem_ofPred_eq, not_and_or, not_lt] using ht
    rcases he with h | h
    · have hev : ∀ᶠ z in 𝓝 θ, ‖z‖ < (2 : ℝ) / 3 :=
        continuous_norm.continuousAt.eventually_lt continuousAt_const (by linarith)
      filter_upwards [hev] with z hz
      have hle : 4 * ‖z‖ ^ 2 - 2 ≤ 0 := by nlinarith [norm_nonneg z]
      simp [χ, Real.smoothTransition.zero_of_nonpos hle]
    · have hev : ∀ᶠ z in 𝓝 θ, (3 : ℝ) / 2 < ‖z‖ :=
        continuousAt_const.eventually_lt continuous_norm.continuousAt (by linarith)
      filter_upwards [hev] with z hz
      have hle : 4 - 2 * ‖z‖ ^ 2 ≤ 0 := by nlinarith
      simp [χ, Real.smoothTransition.zero_of_nonpos hle]
  · have h₁ : Real.smoothTransition 2 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    norm_num [χ, hθ, h₁]

private theorem average_remainder {F : Point d → Vec ι} {P : ℕ → Point d → Vec ι}
    (hF : Integrable F (torus d)) (hP : ∀ i, Integrable (P i) (torus d))
    {b : ℝ} (l : ℕ)
    (hb : ∀ y, ‖F y - ∑ i ∈ Finset.range (l + 1), P i y‖ ≤ b) :
    ‖average F - ∑ i ∈ Finset.range (l + 1), average (P i)‖ ≤ b := by
  have hPi : Integrable (fun y => ∑ i ∈ Finset.range (l + 1), P i y) (torus d) :=
    integrable_finsetSum _ (fun i _ => hP i)
  unfold average
  rw [← integral_finsetSum _ (fun i _ => hP i), ← integral_sub hF hPi]
  simpa using norm_integral_le_of_norm_le_const (μ := torus d) (.of_forall hb)

private theorem rational_profiles {b : ℕ → Point D × Point (D + 1) → Vec ι}
    (hb : ∀ i, ContDiffOn ℝ ∞ (b i) (shell D ×ˢ univ))
    {Q : Point (D + 1) →L[ℝ] Point D} (v₀ : Vec ι)
    (hb₀ : ∀ θ, ‖θ‖ = 1 → (average fun y => b 0 (θ, y)) = v₀) :
    ∃ β : ℕ → Point (D + 1) → Vec ι, (∀ i, ContDiff ℝ ∞ (β i)) ∧
      (∀ w, β 0 w = v₀) ∧
      ∀ i w, ‖Q w‖ = 1 → β i w = average (fun y => b i (Q w, y)) := by
  have hs : IsOpen (shell D) := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hExt (i : ℕ) := extend_shell (smooth_phase_average hs (hb i))
  choose B hBs hBe using hExt
  let β : ℕ → Point (D + 1) → Vec ι
    | 0 => fun _ => v₀
    | i + 1 => B (i + 1) ∘ Q
  refine ⟨β, fun i => ?_, fun _ => rfl, fun i w hw => ?_⟩
  · cases i with
    | zero => exact contDiff_const
    | succ i => exact (hBs _).comp Q.contDiff
  · cases i with
    | zero => exact (hb₀ _ hw).symm
    | succ i => exact hBe (i + 1) (Q w) hw

private theorem nearPoint_eq_capPoint {ν w : Point (D + 1)} {r : ℝ}
    (e : Point D →ₗᵢ[ℝ] Point (D + 1)) (hν : ‖ν‖ = 1)
    (he : ∀ y, inner ℝ ν (e y) = 0) (hw : ‖w‖ = 1) (hw' : inner ℝ ν w = 0)
    (hr : 0 ≤ r) :
    ‖e.toContinuousLinearMap.adjoint w‖ = 1 ∧
      capPoint ν e (r • e.toContinuousLinearMap.adjoint w) = nearPoint ν w r := by
  have hq := Series.cap_coordinates hν he w
  rw [hw', zero_smul, zero_add] at hq
  have hθ : ‖e.toContinuousLinearMap.adjoint w‖ = 1 := by
    rw [← e.norm_map, hq, hw]
  refine ⟨hθ, ?_⟩
  rw [capPoint, nearPoint, norm_smul, Real.norm_of_nonneg hr, hθ, mul_one, map_smul, hq]

private theorem polar_average_bound {K : Point (D + 1) → Point (D + 1) → Vec ι}
    {b : ℕ → Point D × Point (D + 1) → Vec ι} {n : Point (D + 1)} {θ : Point D}
    (hK : Continuous (K n)) (hb : ∀ i, ContDiffOn ℝ ∞ (b i) (shell D ×ˢ univ))
    (hθ : ‖θ‖ = 1) {r M : ℝ} {l : ℕ}
    (hR : ∀ y, ‖K n y - ∑ i ∈ Finset.range (l + 1), r ^ i • b i (θ, y)‖ ≤ M) :
    ‖average (K n) - ∑ i ∈ Finset.range (l + 1), r ^ i • average (fun y => b i (θ, y))‖ ≤ M := by
  have hθs : θ ∈ shell D := by
    change (1 : ℝ) / 2 < ‖θ‖ ∧ ‖θ‖ < 2
    norm_num [hθ]
  have hin (i : ℕ) : Integrable (fun y => b i (θ, y)) (torus (D + 1)) := by
    apply phase_integrable
    rw [← continuousOn_univ]
    exact (hb i).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y _ => ⟨hθs, mem_univ y⟩)
  let P (i : ℕ) (y : Point (D + 1)) : Vec ι := r ^ i • b i (θ, y)
  have hPi (i : ℕ) : Integrable (P i) (torus (D + 1)) := (hin i).smul (r ^ i)
  have hs : (∑ i ∈ Finset.range (l + 1), r ^ i • average (fun y => b i (θ, y))) =
      ∑ i ∈ Finset.range (l + 1), average (P i) :=
    Finset.sum_congr rfl fun i _ => (integral_smul (r ^ i) (fun y => b i (θ, y))).symm
  rw [hs]
  exact average_remainder (phase_integrable hK) hPi l hR

private theorem rational_average (h : RegKernelExpansion.Stmt) (hD : 1 ≤ D)
    {Ω : Domain (D + 1)} {v : Point (D + 1) → Vec ι}
    {C e K₀ B K} (he : IsFrame e) (hK : KernelSeries C e K₀ B (K : Point (D + 1) → _ → Vec ι))
    (hv : ∀ x ∈ boundary Ω, v x = average (K (Ω.normal x))) :
    ∃ c : ℕ → ℝ, ∀ (k : Fin (D + 1) → ℤ), ∀ x₀ ∈ boundary Ω, PrimitiveVector k →
      Ω.normal x₀ = direction k → ∃ β : ℕ → Point (D + 1) → Vec ι,
      (∀ i, ContDiffOn ℝ ∞ (β i) {w | w ≠ 0}) ∧ (∀ w, β 0 w = v x₀) ∧
      ∀ l w r, ∀ x ∈ boundary Ω, ‖w‖ = 1 → inner ℝ (direction k) w = 0 → 0 < r → r ≤ 1 / 2 →
        Ω.normal x = nearPoint (direction k) w r →
        ‖v x - ∑ i ∈ Finset.range (l + 1), r ^ i • β i w‖ ≤ c l * ‖lattice k‖ ^ l * r ^ (l + 1) := by
  obtain ⟨c, h⟩ := h D C hD
  have hKc := kernelSeries_continuous he hK
  obtain ⟨hRat, _⟩ := h (Vec ι) e K₀ B K he hK
  obtain ⟨_, _, _, hu⟩ := Ω.definingFunction
  refine ⟨c, fun k x₀ hx₀ hk hx₀n => ?_⟩
  obtain ⟨b, hb, _, hb0, hbR⟩ := hRat k hk
  let Q := (e k).toContinuousLinearMap.adjoint
  have hzero (θ : Point D) (_ : ‖θ‖ = 1) : (average fun y => b 0 (θ, y)) = v x₀ := by
    simp only [hb0, hv x₀ hx₀, hx₀n]
  obtain ⟨β, hβ, hβ0, hβeq⟩ := rational_profiles hb (Q := Q) (v x₀) hzero
  refine ⟨β, fun i => (hβ i).contDiffOn, hβ0, ?_⟩
  intro l w r x hx hw hwo hr hr' hnx
  obtain ⟨hθ, hc⟩ := nearPoint_eq_capPoint (e k) (Series.norm_direction hk) (he k) hw hwo hr.le
  have hre : capPoint (direction k) (e k) (r • Q w) = Ω.normal x := hc.trans hnx.symm
  have hp (i : ℕ) := hβeq i w hθ
  simp only [hv x hx, hp]
  refine polar_average_bound (continuous_phase hKc (hu x hx).2.1) hb hθ (fun y => ?_)
  simpa only [hre] using hbR l r (Q w) y hr hr' hθ

public theorem _root_.BoundaryLayers.RegPointRational.of_inputs (h : RegKernelExpansion.Stmt) :
    RegPointRational.Stmt := by
  intro D m hD hm
  constructor
  · intro Ω ell A g χ χstar H gbar v hell hA hg hCells hData hv
    obtain ⟨_, _, _, _, _, he, hK, ha⟩ := dirichlet_series hD hm hell hA hCells hData
    obtain ⟨_, _, _, _, hF, hEq⟩ := represent hD he hK hg hv ha
    exact rational_average h hD he hF hEq
  · intro Ω ell A g χ χstar H gbar v hell hA hg hCells hData hv
    obtain ⟨_, _, _, _, _, he, hK, ha⟩ := neumann_series hD hm hell hA hCells hData
    obtain ⟨_, _, _, _, hF, hEq⟩ := represent hD he hK hg hv ha
    exact rational_average h hD he hF hEq

end BoundaryLayers.PointExpansion
