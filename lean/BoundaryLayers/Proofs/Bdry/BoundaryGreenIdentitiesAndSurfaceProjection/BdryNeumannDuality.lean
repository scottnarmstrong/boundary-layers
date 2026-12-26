/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Bdry.Duality
public import BoundaryLayers.Statements.Found.Integration
import BoundaryLayers.Proofs.Bdry.BoundaryGreenIdentitiesAndSurfaceProjection.BdryDirichletDuality

/-! Adjoint Neumann duality. SZ16 L110–126 and L549–582.
The tangential field is the one in SZ17 L1303. -/

open Filter MeasureTheory Set
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private def datumSlice (i j : Fin d) : Vec (NeumannIndex d m) →L[ℝ] Value m :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun α => EuclideanSpace.proj (i, j, α))

private theorem tangential_slice (hGreen : TangentialGreen.Stmt) (Ω : Domain d)
    (hd : 2 ≤ d) (i j : Fin d) {g : Point d → Vec (NeumannIndex d m)} {φ : Field d m}
    (hg : SmoothNear (boundary Ω) g) (hφ : SmoothNear (boundary Ω) φ) :
    let T := fun x => tangent (Ω.normal x) i j
    let L : Vec (NeumannIndex d m) →L[ℝ] Value m := datumSlice i j
    let f := fun x => inner ℝ (L (fderiv ℝ g x (T x))) (φ x)
    let k := fun x => inner ℝ (L (g x)) (fderiv ℝ φ x (T x))
    Integrable f (surface Ω) ∧ Integrable k (surface Ω) ∧
      (∫ x, f x ∂surface Ω) = -(∫ x, k x ∂surface Ω) := by
  obtain ⟨U, hU, hsub, hUg⟩ := hg
  let L : Vec (NeumannIndex d m) →L[ℝ] Value m := datumSlice i j
  have hslice : SmoothNear (boundary Ω) (fun x => L (g x)) :=
    ⟨U, hU, hsub, L.contDiff.comp_contDiffOn hUg⟩
  obtain ⟨hf, hk, heq⟩ := hGreen Ω hd i j (fun x => L (g x)) φ hslice hφ
  have hae : ∀ᵐ x ∂surface Ω, x ∈ boundary Ω :=
    ae_restrict_mem isClosed_frontier.measurableSet
  have hderiv : (fun x => inner ℝ
      (fderiv ℝ (fun y => L (g y)) x (tangent (Ω.normal x) i j)) (φ x)) =ᵐ[surface Ω]
      (fun x => inner ℝ (L (fderiv ℝ g x (tangent (Ω.normal x) i j))) (φ x)) :=
    hae.mono fun x hx => by
      have hdiff : DifferentiableAt ℝ g x :=
        (hUg.contDiffAt (hU.mem_nhds (hsub hx))).differentiableAt (by simp)
      change inner ℝ (fderiv ℝ (L ∘ g) x (tangent (Ω.normal x) i j)) (φ x) = _
      rw [(L.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv]
      rfl
  exact ⟨hf.congr hderiv, hk, (integral_congr_ae hderiv).symm.trans heq⟩

private theorem tangential_pair (hGreen : TangentialGreen.Stmt) (Ω : Domain d)
    (hd : 2 ≤ d) {g : Point d → Vec (NeumannIndex d m)} {φ : Field d m}
    (hg : SmoothNear (boundary Ω) g) (hφ : SmoothNear (boundary Ω) φ) :
    let f := fun x => inner ℝ (TangentialDatum Ω g x) (φ x)
    let k := fun x => inner ℝ (g x) (bdryTangentialArray Ω φ x)
    Integrable f (surface Ω) ∧ Integrable k (surface Ω) ∧
      (∫ x, f x ∂surface Ω) = -(∫ x, k x ∂surface Ω) := by
  classical
  let T (a : Fin d × Fin d) x := tangent (Ω.normal x) a.1 a.2
  let L (a : Fin d × Fin d) : Vec (NeumannIndex d m) →L[ℝ] Value m := datumSlice a.1 a.2
  let f (a : Fin d × Fin d) x := inner ℝ (L a (fderiv ℝ g x (T a x))) (φ x)
  let k (a : Fin d × Fin d) x := inner ℝ (L a (g x)) (fderiv ℝ φ x (T a x))
  have h (a : Fin d × Fin d) : Integrable (f a) (surface Ω) ∧
      Integrable (k a) (surface Ω) ∧
      (∫ x, f a x ∂surface Ω) = -(∫ x, k a x ∂surface Ω) :=
    tangential_slice hGreen Ω hd a.1 a.2 hg hφ
  have hdatum (x : Point d) : TangentialDatum Ω g x =
      ∑ a, L a (fderiv ℝ g x (T a x)) := by
    ext α
    change _ = EuclideanSpace.proj α (∑ a, L a (fderiv ℝ g x (T a x)))
    rw [map_sum, Fintype.sum_prod_type]
    rfl
  have hf (x : Point d) : inner ℝ (TangentialDatum Ω g x) (φ x) = ∑ a, f a x := by
    rw [hdatum, sum_inner]
  have hk (x : Point d) : inner ℝ (g x) (bdryTangentialArray Ω φ x) = ∑ a, k a x := by
    simp only [k, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type]
    rfl
  simp only [hf, hk]
  refine ⟨integrable_finsetSum _ (fun a _ => (h a).1),
    integrable_finsetSum _ (fun a _ => (h a).2.1), ?_⟩
  rw [integral_finsetSum _ (fun a _ => (h a).1),
    integral_finsetSum _ (fun a _ => (h a).2.1), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ => (h a).2.2

private theorem centered_pair (Ω : Domain d) (hd : 2 ≤ d) {g₀ φ : Field d m}
    (hg₀ : ContinuousOn g₀ (boundary Ω)) (hφ : ContinuousOn φ (boundary Ω)) :
    Integrable (fun x => inner ℝ (centerSurface Ω g₀ x) (φ x)) (surface Ω) ∧
    Integrable (fun x => inner ℝ (g₀ x) (centerSurface Ω φ x)) (surface Ω) ∧
    (∫ x, inner ℝ (centerSurface Ω g₀ x) (φ x) ∂surface Ω) =
      ∫ x, inner ℝ (g₀ x) (centerSurface Ω φ x) ∂surface Ω := by
  have hg₀i := memLp_one_iff_integrable.mp (BdryDuality.trace_memLp Ω hd hg₀ 1)
  have hφi := memLp_one_iff_integrable.mp (BdryDuality.trace_memLp Ω hd hφ 1)
  have hp := memLp_one_iff_integrable.mp (BdryDuality.trace_memLp Ω hd (hg₀.inner (𝕜 := ℝ) hφ) 1)
  have hleft := hφi.const_inner (𝕜 := ℝ) (surfaceMean Ω g₀)
  have hright := hg₀i.inner_const (𝕜 := ℝ) (surfaceMean Ω φ)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [centerSurface, inner_sub_left, Pi.sub_def] using hp.sub hleft
  · simpa only [centerSurface, inner_sub_right, Pi.sub_def] using hp.sub hright
  simp only [centerSurface, inner_sub_left, inner_sub_right]
  rw [integral_sub hp hleft, integral_sub hp hright]
  congr 1
  rw [integral_inner hφi]
  calc
    _ = inner ℝ (surfaceMean Ω φ) (∫ x, g₀ x ∂surface Ω) := by
      simp only [surfaceMean, real_inner_smul_left]
      rw [real_inner_comm (∫ x, φ x ∂surface Ω) (∫ x, g₀ x ∂surface Ω)]
    _ = ∫ x, inner ℝ (surfaceMean Ω φ) (g₀ x) ∂surface Ω := (integral_inner hg₀i _).symm
    _ = _ := integral_congr_ae (Eventually.of_forall fun x => real_inner_comm _ _)


/-- Neumann duality with the derivative on the adjoint trace and the zeroth-order
datum paired against the surface-centered trace. SZ16 L549–582. -/
public theorem BdryNeumannDuality.of_inputs (hGreen : TangentialGreen.Stmt) :
    BdryNeumannDuality.Stmt := by
  intro d m Ω A g₀ u F φ g hd hA _ hg hg₀ hu hφ
  obtain ⟨hsu, hLu, hflux, _, _⟩ := hu
  obtain ⟨hsφ, hLφ, hφflux, _⟩ := hφ
  obtain ⟨hI, _, _, hgreen⟩ := BdryDuality.green Ω hd hA hsu hsφ hLu hLφ
  obtain ⟨U, _, hU, hg₀U⟩ := hg₀
  obtain ⟨W, hWo, hW, hφW⟩ := hsφ
  have hφnear : SmoothNear (boundary Ω) φ :=
    ⟨W, hWo, frontier_subset_closure.trans hW, hφW⟩
  have hφc := hφW.continuousOn.mono (frontier_subset_closure.trans hW)
  have hg₀c := hg₀U.continuousOn.mono hU
  obtain ⟨hT, hJ, htangent⟩ := tangential_pair hGreen Ω hd hg hφnear
  obtain ⟨V, _, hV, hgV⟩ := hg
  obtain ⟨hC, hK, hcenter⟩ := centered_pair Ω hd hg₀c hφc
  refine ⟨BdryDuality.trace_memLp Ω hd (hgV.continuousOn.mono hV) 2,
    BdryDuality.trace_memLp Ω hd hg₀c 2, hI, hJ, hK, ?_⟩
  have hae : ∀ᵐ x ∂surface Ω, x ∈ boundary Ω :=
    ae_restrict_mem isClosed_frontier.measurableSet
  have hzero : (fun x => inner ℝ (conormal (adjoint A) (Ω.normal x) φ x) (u x)) =ᵐ[surface Ω]
      (fun _ => 0) := hae.mono fun x hx => by
    have hz : conormal (adjoint A) (Ω.normal x) φ x = 0 := hφflux x hx
    simp [hz]
  have hB : (fun x => inner ℝ (conormal A (Ω.normal x) u x) (φ x)) =ᵐ[surface Ω]
      (fun x => inner ℝ (centerSurface Ω g₀ x) (φ x) +
        inner ℝ (TangentialDatum Ω g x) (φ x)) := hae.mono fun x hx => by
    change inner ℝ (conormal A (Ω.normal x) u x) (φ x) = _
    rw [hflux x hx, Pi.add_apply, inner_add_left]
  rw [integral_congr_ae hzero, integral_zero, add_zero, integral_congr_ae hB,
    integral_add hC hT, hcenter, htangent, add_comm] at hgreen
  exact hgreen

end BoundaryLayers
