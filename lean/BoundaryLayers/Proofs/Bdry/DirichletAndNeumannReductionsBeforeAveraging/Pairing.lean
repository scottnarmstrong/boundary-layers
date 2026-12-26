/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Bdry.Duality
import BoundaryLayers.Proofs.Found.SurfaceGraphArea.Main
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Surface pairings for the duality reductions of AKMP L1018–1043
and SZ16 L549–582 and L621–640. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

noncomputable section

namespace BoundaryLayers.BdryError

variable {d m : ℕ}

public theorem domainOpen (Ω : Domain d) : IsOpen Ω.interior := by
  obtain ⟨ρ, hρ, he, _⟩ := Ω.definingFunction
  rw [he]
  exact isOpen_lt hρ.continuous continuous_const

public theorem reference (Ω : Domain d) : InDomainClass Ω Ω.interior Ω.normal :=
  Or.inl ⟨1, le_rfl, 0, by simp [dilatedDomain], fun x _ => by simp⟩

public theorem boundaryAE (Ω : Domain d) : ∀ᵐ x ∂surface Ω, x ∈ boundary Ω :=
  ae_restrict_mem isClosed_frontier.measurableSet

public theorem surfaceFinite (Ω : Domain d) (hd : 2 ≤ d) : IsFiniteMeasure (surface Ω) := by
  have hcompact : IsCompact (boundary Ω) :=
    Ω.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨r, hr, hsub⟩ := hcompact.isBounded.subset_ball_lt 0 (0 : Point d)
  obtain ⟨C, _, hball⟩ := DomainSurfaceBall.proof Ω hd
  have hcover : (univ : Set (Point d)) ≤ᵐ[surface Ω] Metric.ball 0 r :=
    (boundaryAE Ω).mono fun _ hx _ => hsub hx
  exact ⟨(measure_mono_ae hcover).trans_lt
    ((hball Ω.interior Ω.normal (reference Ω) 0 r hr).trans_lt ENNReal.ofReal_lt_top)⟩

public theorem surfaceLp (Ω : Domain d) (hd : 2 ≤ d)
    {E : Type*} [NormedAddCommGroup E] {f : Point d → E}
    (hf : ContinuousOn f (boundary Ω)) : MemLp f 2 (surface Ω) := by
  let : IsFiniteMeasure (surface Ω) := surfaceFinite Ω hd
  have hcompact : IsCompact (boundary Ω) :=
    Ω.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨M, hM⟩ := (hcompact.image_of_continuousOn hf).isBounded.exists_norm_le
  have htop : MemLp f ⊤ (surface Ω) := memLp_top_of_bound (hf.aestronglyMeasurable isClosed_frontier.measurableSet)
    M ((boundaryAE Ω).mono fun x hx => hM _ ⟨x, hx, rfl⟩)
  exact htop.mono_exponent le_top

public theorem smoothContinuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Point d)} {f : Point d → E} (hf : SmoothNear S f) : ContinuousOn f S := by
  obtain ⟨U, _, hSU, hU⟩ := hf
  exact hU.continuousOn.mono hSU

public theorem oscillatingSmooth {A : Coeff d m} (hA : SmoothCoefficients A)
    (ε : ℝ) (S : Set (Point d)) : SmoothCoeffNear S (oscillating A ε) :=
  fun i j α β => ⟨univ, isOpen_univ, subset_univ _,
    ((hA.2 i j α β).comp (contDiff_id.const_smul ε⁻¹)).contDiffOn⟩

public theorem normNonneg {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (f : X → E) : 0 ≤ normLp 2 μ f := ENNReal.toReal_nonneg

public theorem pairing {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure (Point d)} {f g : Point d → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => inner ℝ (f x) (g x)) μ ∧
      |∫ x, inner ℝ (f x) (g x) ∂μ| ≤ normLp 2 μ f * normLp 2 μ g := by
  have heq : (fun x => inner ℝ (hf.toLp f x) (hg.toLp g x)) =ᵐ[μ]
      (fun x => inner ℝ (f x) (g x)) := by
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    rw [hx, hy]
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) _ _).congr heq, ?_⟩
  rw [← integral_congr_ae heq, ← L2.inner_def, normLp, normLp,
    show exponent 2 = 2 by norm_num [exponent], ← toReal_eLpNorm, ← toReal_eLpNorm,
    ← Lp.norm_toLp f hf, ← Lp.norm_toLp g hg]
  exact abs_real_inner_le_norm _ _

public theorem normDomination {E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {μ : Measure (Point d)} {f : Point d → E} {g : Point d → G}
    {C : ℝ} (hC : 0 ≤ C) (hf : AEStronglyMeasurable f μ) (hg : MemLp g 2 μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ C * ‖g x‖) :
    LpBound 2 μ f (C * normLp 2 μ g) := by
  have he : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖(C • g) x‖ := by
    simpa only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hC] using h

  have hex : exponent 2 = 2 := by norm_num [exponent]
  refine ⟨?_, ?_⟩
  · rw [hex]
    exact (hg.const_smul C).mono hf he
  have hnorm : normLp 2 μ f ≤ normLp 2 μ (C • g) := by
    simp only [normLp, hex]
    exact ENNReal.toReal_mono (hg.const_smul C).eLpNorm_ne_top (eLpNorm_mono_ae hf he)
  refine hnorm.trans_eq ?_
  simp only [normLp, hex, lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs,
    abs_of_nonneg hC]

end BoundaryLayers.BdryError
