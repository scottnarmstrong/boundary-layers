/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Bdry.Expansion
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Calculus and (L^2) pairings for PROOF §§5.1–5.2.
The flux convention is SZ16 L3510–3524. -/

open MeasureTheory Set Filter
open scoped ContDiff ENNReal

noncomputable section

namespace BoundaryLayers.FluxTest

variable {d m : ℕ}
variable {T : Set (Point d)}

public theorem smoothCoord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Point d → E} (hT : IsOpen T) (hu : ContDiffOn ℝ ∞ u T) (i : Fin d) :
    ContDiffOn ℝ ∞ (derivCoord i u) T :=
  (hu.fderiv_of_isOpen hT (by simp)).clm_apply contDiffOn_const

public theorem mixedCoord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Point d → E} (hT : IsOpen T) (hu : ContDiffOn ℝ ∞ u T)
    {x : Point d} (hx : x ∈ T) (l i : Fin d) :
    derivCoord l (derivCoord i u) x = derivCoord i (derivCoord l u) x := by
  have hF := ((hu.fderiv_of_isOpen hT (m := ∞) (by simp)).contDiffAt
    (hT.mem_nhds hx)).differentiableAt (by simp)
  have he (j k : Fin d) :
      derivCoord j (derivCoord k u) x = fderiv ℝ (fderiv ℝ u) x (basis j) (basis k) := by
    change fderiv ℝ (fun y => fderiv ℝ u y (basis k)) x (basis j) = _ 
    simpa [derivCoord] using congrArg (· (basis j))
      (hF.hasFDerivAt.clm_apply (hasFDerivAt_const (basis k) x) |>.fderiv)
  rw [he, he]
  apply second_derivative_symmetric_of_eventually (f := u) _ hF.hasFDerivAt
  filter_upwards [hT.mem_nhds hx] with y hy
  exact ((hu.contDiffAt (hT.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt

public theorem skewCancel (S H : Fin d → Fin d → Value m)
    (hS : ∀ l i, S l i = -S i l) (hH : ∀ l i, H l i = H i l) :
    ∑ i, ∑ l, inner ℝ (S l i) (H l i) = 0 := by
  have hflip : (∑ i, ∑ l, inner ℝ (S l i) (H l i)) =
      -(∑ i, ∑ l, inner ℝ (S l i) (H l i)) := by
    nth_rw 1 [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib, ← inner_neg_left]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by
      rw [hS i l, hH i l]
  linarith

public theorem innerRows (B G : FluxField d m) (x : Point d) :
    inner ℝ (B x) (G x) = ∑ i, inner ℝ (fluxRow B i x) (fluxRow G i x) := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type]
  rfl

public theorem rowGrad (u : Field d m) (i : Fin d) :
    fluxRow (gradVec u) i = derivCoord i u := by
  ext x α
  rfl

public theorem normRow (B : FluxField d m) (i : Fin d) (x : Point d) :
    ‖fluxRow B i x‖ ≤ ‖B x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  exact Finset.single_le_sum (f := fun j : Fin d => ∑ α : Fin m, ‖B x (j, α)‖ ^ 2)
    (fun j _ => Finset.sum_nonneg fun α _ => sq_nonneg _) (Finset.mem_univ i)

public theorem normCoord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Point d → E) (i : Fin d) (x : Point d) :
    ‖derivCoord i u x‖ ≤ ‖fderiv ℝ u x‖ := by
  simpa [derivCoord, basis] using (fderiv ℝ u x).le_opNorm (basis i)

private theorem smoothFlux (A : Coeff d m) (u : Field d m) (ε : ℝ) (i : Fin d)
    (hA : SmoothCoefficients A) (hT : IsOpen T) (hu : ContDiffOn ℝ ∞ u T) :
    ContDiffOn ℝ ∞ (flux (oscillating A ε) u i) T := by
  have hscale : ContDiff ℝ ∞ (fun x : Point d => ε⁻¹ • x) :=
    contDiff_id.const_smul _
  apply contDiffOn_euclidean.mpr
  intro α
  change ContDiffOn ℝ ∞ (fun x => ∑ j, ∑ γ, A (ε⁻¹ • x) i j α γ * derivCoord j u x γ) T
  exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun γ _ =>
    ((hA.2 i j α γ).comp hscale).contDiffOn.mul
      ((contDiffOn_euclidean.mp (smoothCoord hT hu j)) γ)

public theorem defectOn (A : Coeff d m) (H : Tensor d m) (u : Field d m)
    (ε : ℝ) (k : Fin d) (β : Fin m)
    (hA : SmoothCoefficients A) (hT : IsOpen T) (hu : ContDiffOn ℝ ∞ u T) :
    ContDiffOn ℝ ∞ (fun x =>
      actOnGradient (oscillating A ε) (gradVec u) x - affineFlux H k β x) T := by
  apply contDiffOn_euclidean.mpr
  intro p
  change ContDiffOn ℝ ∞ (fun x => flux (oscillating A ε) u p.1 x p.2 - H p.1 k p.2 β) T
  exact ((contDiffOn_euclidean.mp (smoothFlux A u ε p.1 hA hT hu)) p.2).sub contDiffOn_const

public theorem defectDiv {Ω : Domain d} {A : Coeff d m} {H : Tensor d m}
    {U : Corrector d m} {ε : ℝ} {k : Fin d} {β : Fin m}
    (hA : SmoothCoefficients A) (hu : SmoothNear (closure Ω.interior) (U k β))
    (hp : EqOn (ellipticOp (oscillating A ε) (U k β)) 0 Ω.interior) :
    EqOn (fluxDiv (bdryFluxDefect A H U ε k β)) 0 Ω.interior := by
  obtain ⟨T, hT, hΩT, huT⟩ := hu
  intro x hx
  have hrow (i : Fin d) : fluxRow (bdryFluxDefect A H U ε k β) i =
      fun y => flux (oscillating A ε) (U k β) i y - vec (fun α => H i k α β) := by
    ext y α
    rfl
  have hf (i : Fin d) : DifferentiableAt ℝ (flux (oscillating A ε) (U k β) i) x :=
    ((smoothFlux A (U k β) ε i hA hT huT).contDiffAt
      (hT.mem_nhds (hΩT (subset_closure hx)))).differentiableAt (by simp)
  have hder (i : Fin d) : derivCoord i (fluxRow (bdryFluxDefect A H U ε k β) i) x =
      derivCoord i (flux (oscillating A ε) (U k β) i) x := by
    rw [hrow]
    change fderiv ℝ (flux (oscillating A ε) (U k β) i - (fun _ => vec fun α => H i k α β))
      x (basis i) = _
    rw [fderiv_sub (hf i) (differentiableAt_const _)]
    simp [derivCoord]
  simpa only [fluxDiv, hder, ellipticOp, Pi.zero_apply, neg_eq_zero] using hp hx

public theorem compactBulk (Ω : Domain d) : IsCompact (closure Ω.interior) :=
  Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, Ω.bounded.closure⟩

public theorem bulkAE (Ω : Domain d) (hΩ : IsOpen Ω.interior) :
    ∀ᵐ x ∂bulk Ω, x ∈ Ω.interior :=
  ae_restrict_mem hΩ.measurableSet

public theorem bulkMemLp {E : Type*} [NormedAddCommGroup E] {Ω : Domain d}
    {f : Point d → E} (hf : ContinuousOn f (closure Ω.interior)) :
    MemLp f 2 (bulk Ω) := by
  have hK := compactBulk Ω
  let : IsFiniteMeasure (volume.restrict (closure Ω.interior)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top (μ := volume)⟩
  obtain ⟨M, hM⟩ := hK.bddAbove_image hf.norm
  refine (MemLp.of_bound (p := 2) (hf.aestronglyMeasurable isClosed_closure.measurableSet)
    M ((ae_restrict_mem isClosed_closure.measurableSet).mono fun x hx =>
      hM (mem_image_of_mem _ hx))).mono_measure (Measure.restrict_mono subset_closure le_rfl)

public theorem normLpRestrict {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {s : Set X} {f : X → E} (hf : MemLp f 2 μ) :
    normLp 2 (μ.restrict s) f ≤ normLp 2 μ f := by
  simp only [normLp, exponent, ENNReal.ofReal_ofNat, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top
    (eLpNorm_mono_measure f Measure.restrict_le_self)

public theorem integralBound {X E F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedAddCommGroup F] {μ : Measure X}
    {f : X → E} {g : X → F} {p : X → ℝ} {M : ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hp : AEStronglyMeasurable p μ)
    (hM : 0 ≤ M) (hb : ∀ᵐ x ∂μ, ‖p x‖ ≤ M * (‖f x‖ * ‖g x‖)) :
    Integrable p μ ∧ |∫ x, p x ∂μ| ≤ M * normLp 2 μ f * normLp 2 μ g := by
  have hprod : Integrable (fun x => ‖f x‖ * ‖g x‖) μ := hf.norm.integrable_mul hg.norm
  have hmajorant := hprod.const_mul M
  refine ⟨hmajorant.mono' hp hb, ?_⟩
  have hcs : (∫ x, ‖f x‖ * ‖g x‖ ∂μ) ≤ normLp 2 μ f * normLp 2 μ g := by
    have htwo : (2 : ℝ).HolderConjugate 2 := by
      constructor <;> norm_num
    have hnorm (q : X → ℝ) (hq : MemLp q 2 μ) :
        normLp 2 μ q = (∫ x, ‖q x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
      rw [normLp, lpNorm_eq_integral_norm_rpow_toReal
          (by norm_num [exponent]) (by simp [exponent]) hq.aestronglyMeasurable]
      norm_num [exponent]
    unfold normLp at ⊢
    rw [← lpNorm_norm hf.aestronglyMeasurable, ← lpNorm_norm hg.aestronglyMeasurable]
    change _ ≤ normLp 2 μ (fun x => ‖f x‖) * normLp 2 μ (fun x => ‖g x‖)
    rw [hnorm _ hf.norm, hnorm _ hg.norm]
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using
      integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := fun x => ‖f x‖)
        (g := fun x => ‖g x‖) htwo (by simpa using hf.norm) (by simpa using hg.norm)
  calc
    |∫ x, p x ∂μ| ≤ ∫ x, ‖p x‖ ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm p
    _ ≤ ∫ x, M * (‖f x‖ * ‖g x‖) ∂μ :=
      integral_mono_ae (hmajorant.mono' hp hb).norm hmajorant hb
    _ ≤ M * normLp 2 μ f * normLp 2 μ g := by
      rw [integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left hcs hM

end BoundaryLayers.FluxTest
