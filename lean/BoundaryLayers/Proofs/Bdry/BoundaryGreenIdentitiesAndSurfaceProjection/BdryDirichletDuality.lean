/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Bdry.Duality
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.Main
import BoundaryLayers.Proofs.Found.SurfaceGraphArea.Main

/-! Adjoint Dirichlet duality. AKMP L394–403 and KLS L1497–1519. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem gradientPair_adjoint (A : Coeff d m) (W V : FluxField d m)
    (x : Point d) : gradientPair A W V x = gradientPair (adjoint A) V W x := by
  classical
  simp only [gradientPair, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, actOnGradient,
    adjoint, Matrix.transpose_apply]
  change (∑ a : Fin d × Fin m, V x a * (∑ j, ∑ β, A x a.1 j a.2 β * W x (j, β))) =
    ∑ b : Fin d × Fin m, W x b * (∑ i, ∑ α, A x i b.1 α b.2 * V x (i, α))
  simp only [Finset.mul_sum]
  calc
    _ = ∑ a : Fin d × Fin m, ∑ b : Fin d × Fin m,
        V x a * (A x a.1 b.1 a.2 b.2 * W x b) := by
      apply Finset.sum_congr rfl
      intro a _
      exact (Fintype.sum_prod_type (fun b : Fin d × Fin m =>
        V x a * (A x a.1 b.1 a.2 b.2 * W x b))).symm
    _ = ∑ b : Fin d × Fin m, ∑ a : Fin d × Fin m,
        W x b * (A x a.1 b.1 a.2 b.2 * V x a) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
    _ = _ := Finset.sum_congr rfl fun b _ => Fintype.sum_prod_type _

namespace BdryDuality

/-- The trace belongs to every finite-exponent surface space by compactness. -/
public theorem trace_memLp (Ω : Domain d) (hd : 2 ≤ d) {E : Type*} [NormedAddCommGroup E]
    {f : Point d → E} (hf : ContinuousOn f (boundary Ω)) (p : ℝ≥0∞) :
    MemLp f p (surface Ω) := by
  have href : InDomainClass Ω Ω.interior Ω.normal :=
    Or.inl ⟨1, le_rfl, 0, by simp [dilatedDomain], fun x _ => by simp⟩
  have hae : ∀ᵐ x ∂surface Ω, x ∈ boundary Ω :=
    ae_restrict_mem isClosed_frontier.measurableSet
  have hc : IsCompact (boundary Ω) :=
    Ω.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨r, hr, hsub⟩ := hc.isBounded.subset_ball_lt 0 (0 : Point d)
  obtain ⟨C, _, hball⟩ := DomainSurfaceBall.proof Ω hd
  have hcover : (univ : Set (Point d)) ≤ᵐ[surface Ω] Metric.ball 0 r :=
    hae.mono fun _ hx _ => hsub hx
  let : IsFiniteMeasure (surface Ω) := ⟨(measure_mono_ae hcover).trans_lt
    ((hball Ω.interior Ω.normal href 0 r hr).trans_lt ENNReal.ofReal_lt_top)⟩
  obtain ⟨M, hM⟩ := (hc.image_of_continuousOn hf).isBounded.exists_norm_le
  have htop : MemLp f ⊤ (surface Ω) :=
    memLp_top_of_bound (hf.aestronglyMeasurable isClosed_frontier.measurableSet) M
      (hae.mono fun x hx => hM _ ⟨x, hx, rfl⟩)
  exact htop.mono_exponent le_top

/-- Apply Green's identity to the primal field and to the adjoint test.
The bulk gradient pairings agree by the full transpose. -/
public theorem green (Ω : Domain d) (hd : 2 ≤ d) {A : Coeff d m} {u φ F : Field d m}
    (hA : SmoothCoeffNear (closure Ω.interior) A)
    (hu : SmoothNear (closure Ω.interior) u)
    (hφ : SmoothNear (closure Ω.interior) φ)
    (hLu : EqOn (ellipticOp A u) 0 Ω.interior)
    (hLφ : EqOn (ellipticOp (adjoint A) φ) F Ω.interior) :
    let I := fun x => inner ℝ (u x) (F x)
    let B := fun x => inner ℝ (conormal A (Ω.normal x) u x) (φ x)
    let Bstar := fun x => inner ℝ (conormal (adjoint A) (Ω.normal x) φ x) (u x)
    Integrable I (bulk Ω) ∧ Integrable B (surface Ω) ∧ Integrable Bstar (surface Ω) ∧
      (∫ x, I x ∂bulk Ω) + (∫ x, Bstar x ∂surface Ω) = ∫ x, B x ∂surface Ω := by
  have href : InDomainClass Ω Ω.interior Ω.normal :=
    Or.inl ⟨1, le_rfl, 0, by simp [dilatedDomain], fun x _ => by simp⟩
  have hAstar : SmoothCoeffNear (closure Ω.interior) (adjoint A) :=
    fun i j α β => hA j i β α
  obtain ⟨_, _, hB, hprimal⟩ :=
    DomainGreen.proof Ω Ω.interior Ω.normal hd href A u φ hA hu hφ (Or.inl Ω.bounded)
  obtain ⟨_, hIstar, hBstar, hadjoint⟩ :=
    DomainGreen.proof Ω Ω.interior Ω.normal hd href (adjoint A) φ u hAstar hφ hu
      (Or.inl Ω.bounded)
  obtain ⟨ρ, hρ, hD, _⟩ := Ω.definingFunction
  have hopen : IsOpen Ω.interior := hD ▸ isOpen_lt hρ.continuous continuous_const
  have hae : ∀ᵐ x ∂bulk Ω, x ∈ Ω.interior := ae_restrict_mem hopen.measurableSet
  have hzero : (fun x => inner ℝ (ellipticOp A u x) (φ x)) =ᵐ[bulk Ω] (fun _ => 0) :=
    hae.mono fun x hx => by
      change inner ℝ (ellipticOp A u x) (φ x) = 0
      rw [hLu hx]
      simp
  have hsource : (fun x => inner ℝ (ellipticOp (adjoint A) φ x) (u x)) =ᵐ[bulk Ω]
      (fun x => inner ℝ (u x) (F x)) :=
    hae.mono fun x hx => by
      change inner ℝ (ellipticOp (adjoint A) φ x) (u x) = inner ℝ (u x) (F x)
      rw [hLφ hx, real_inner_comm]
  refine ⟨hIstar.congr hsource, hB, hBstar, ?_⟩
  simp only [bulk] at hzero hsource
  rw [integral_congr_ae hzero, integral_zero, zero_add] at hprimal
  rw [integral_congr_ae hsource] at hadjoint
  change _ + (∫ x, _ ∂domainSurface Ω.interior) = ∫ x, _ ∂domainSurface Ω.interior
  unfold bulk
  rw [← hadjoint, ← hprimal]
  exact integral_congr_ae (Eventually.of_forall fun x =>
    (gradientPair_adjoint A (gradVec u) (gradVec φ) x).symm)

end BdryDuality

/-- The adjoint outward conormal gives the negative Dirichlet boundary pairing.
AKMP L394–397. -/
public theorem BdryDirichletDuality.proof : BdryDirichletDuality.Stmt := by
  intro d m Ω A g u F φ hd hA _ hu hφ
  obtain ⟨hsu, hLu, htrace⟩ := hu
  obtain ⟨hsφ, hLφ, hφtrace, _⟩ := hφ
  obtain ⟨hI, _, hBstar, hgreen⟩ := BdryDuality.green Ω hd hA hsu hsφ hLu hLφ
  have hae : ∀ᵐ x ∂surface Ω, x ∈ boundary Ω :=
    ae_restrict_mem isClosed_frontier.measurableSet
  obtain ⟨U, _, hsub, hU⟩ := hsu
  have huc : ContinuousOn u (boundary Ω) :=
    hU.continuousOn.mono (frontier_subset_closure.trans hsub)
  have hg : MemLp g 2 (surface Ω) :=
    (BdryDuality.trace_memLp Ω hd huc 2).ae_eq (hae.mono fun _ hx => htrace hx)
  have hzero : (fun x => inner ℝ (conormal A (Ω.normal x) u x) (φ x)) =ᵐ[surface Ω]
      (fun _ => 0) := hae.mono fun x hx => by
    have hz : φ x = 0 := hφtrace hx
    simp [hz]
  have hJ : (fun x => inner ℝ (conormal (adjoint A) (Ω.normal x) φ x) (u x)) =ᵐ[surface Ω]
      (fun x => inner ℝ (g x) (conormal (adjoint A) (Ω.normal x) φ x)) :=
    hae.mono fun x hx => by
      change inner ℝ (conormal (adjoint A) (Ω.normal x) φ x) (u x) =
        inner ℝ (g x) (conormal (adjoint A) (Ω.normal x) φ x)
      rw [htrace hx, real_inner_comm]
  refine ⟨hg, hI, hBstar.congr hJ, ?_⟩
  rw [integral_congr_ae hJ, integral_congr_ae hzero, integral_zero] at hgreen
  exact eq_neg_of_add_eq_zero_left hgreen

end BoundaryLayers
