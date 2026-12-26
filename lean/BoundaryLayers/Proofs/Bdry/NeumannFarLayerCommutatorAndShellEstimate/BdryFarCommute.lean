/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Bdry.Comparison
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.Main
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Moving the cutoff into the volume. SZ16 L2038–2046 and L2090–2113. -/

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem cutoff_smooth {K : Set (Point d)} {w : Field d m}
    {α : Point d → ℝ} (hw : SmoothNear K w) (hα : ContDiff ℝ ∞ α) (e : Value m) :
    SmoothNear K (fun x => α x • (w x - e)) := by
  obtain ⟨U, hU, hKU, hwU⟩ := hw
  exact ⟨U, hU, hKU, hα.contDiffOn.smul (hwU.sub contDiffOn_const)⟩

private theorem cutoff_deriv {w : Field d m} {α : Point d → ℝ} {x : Point d}
    (hw : DifferentiableAt ℝ w x) (hα : DifferentiableAt ℝ α x) (e : Value m) (i : Fin d) :
    derivCoord i (fun y => α y • (w y - e)) x =
      derivCoord i α x • (w x - e) + α x • derivCoord i w x := by
  have h := hα.hasFDerivAt.smul (hw.hasFDerivAt.sub_const e)
  change fderiv ℝ (α • fun y => w y - e) x (basis i) = _
  rw [h.fderiv]
  simp [derivCoord, add_comm]

private theorem smoothNear_differentiableAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set (Point d)} {f : Point d → E}
    (hf : SmoothNear K f) {x : Point d} (hx : x ∈ K) : DifferentiableAt ℝ f x := by
  obtain ⟨U, hU, hKU, hfU⟩ := hf
  exact (hfU.contDiffAt (hU.mem_nhds (hKU hx))).differentiableAt (by simp)

private theorem smoothNear_coord {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set (Point d)} {f : Point d → E}
    (hf : SmoothNear K f) (i : Fin d) : ContinuousOn (derivCoord i f) K := by
  obtain ⟨U, hU, hKU, hfU⟩ := hf
  exact (((hfU.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply
    contDiffOn_const).continuousOn).mono hKU

private theorem smoothNear_cont {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set (Point d)} {f : Point d → E}
    (hf : SmoothNear K f) : ContinuousOn f K := by
  obtain ⟨U, _, hKU, hfU⟩ := hf
  exact hfU.continuousOn.mono hKU

private theorem flux_cont {K : Set (Point d)} {A : Coeff d m} {u : Field d m}
    (hA : SmoothCoeffNear K A) (hu : SmoothNear K u) (i : Fin d) :
    ContinuousOn (flux A u i) K := by
  rw [← contDiffOn_zero (𝕜 := ℝ), contDiffOn_euclidean]
  intro a
  change ContDiffOn ℝ 0 (fun x => ∑ j, ∑ β, A x i j a β * derivCoord j u x β) K
  apply (contDiffOn_zero (𝕜 := ℝ)).2
  exact continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun β _ =>
    (smoothNear_cont (hA i j a β)).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) β).comp_continuousOn
        (smoothNear_coord hu j))

private theorem pair_rows (A : Coeff d m) (u w : Field d m) (x : Point d) :
    gradientPair A (gradVec u) (gradVec w) x =
      ∑ i, inner ℝ (flux A u i x) (derivCoord i w x) := by
  simp only [gradientPair, PiLp.inner_apply, Fintype.sum_prod_type]
  rfl

private theorem pair_adjoint (A : Coeff d m) (u w : Field d m) (x : Point d) :
    gradientPair (adjoint A) (gradVec w) (gradVec u) x =
      gradientPair A (gradVec u) (gradVec w) x := by
  let f (a b : Fin d × Fin m) := derivCoord a.1 u x a.2 * A x b.1 a.1 b.2 a.2 *
    derivCoord b.1 w x b.2
  calc
    _ = ∑ a : Fin d × Fin m, ∑ b : Fin d × Fin m, f a b := by
      simp only [pair_rows, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, flux, vec,
        adjoint, Matrix.transpose_apply, Fintype.sum_prod_type, f,
        Finset.mul_sum, mul_assoc]
    _ = ∑ b : Fin d × Fin m, ∑ a : Fin d × Fin m, f a b := Finset.sum_comm
    _ = _ := by
      simp only [pair_rows, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, flux, vec,
        Fintype.sum_prod_type, f, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro γ _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro β _
      ring

private def cutoffTerm (A : Coeff d m) (u w : Field d m) (α : Point d → ℝ) (e : Value m)
    (x : Point d) : ℝ :=
  ∑ i, derivCoord i α x * inner ℝ (w x - e) (flux A u i x)

private theorem pair_cutoff (A : Coeff d m) (u w : Field d m) (α : Point d → ℝ)
    (e : Value m) {x : Point d} (hw : DifferentiableAt ℝ w x)
    (hα : DifferentiableAt ℝ α x) :
    gradientPair A (gradVec u) (gradVec (fun y => α y • (w y - e))) x =
      cutoffTerm A u w α e x + α x * gradientPair A (gradVec u) (gradVec w) x := by
  simp only [pair_rows, cutoffTerm, cutoff_deriv hw hα, inner_add_right, real_inner_smul_right,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm]

private theorem cutoff_integrable (Ω : Domain d) {A : Coeff d m} {u w : Field d m}
    {α : Point d → ℝ} (e : Value m) (hA : SmoothCoeffNear (closure Ω.interior) A)
    (hu : SmoothNear (closure Ω.interior) u) (hw : SmoothNear (closure Ω.interior) w)
    (hα : ContDiff ℝ ∞ α) : Integrable (cutoffTerm A u w α e) (bulk Ω) := by
  have hα' : SmoothNear (closure Ω.interior) α :=
    ⟨univ, isOpen_univ, subset_univ _, hα.contDiffOn⟩
  have hc : ContinuousOn (cutoffTerm A u w α e) (closure Ω.interior) := by
    exact continuousOn_finsetSum _ fun i _ => (smoothNear_coord hα' i).mul
      (((smoothNear_cont hw).sub continuousOn_const).inner (flux_cont hA hu i))
  exact Integrable.mono_measure (hc.integrableOn_compact (μ := volume) Ω.bounded.isCompact_closure)
    (Measure.restrict_mono subset_closure le_rfl)

private theorem divergence_outside_support {G : FluxField d m} {x : Point d}
    (hx : x ∉ tsupport G) : fluxDiv G x = 0 := by
  have hG : G =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport G).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  simp only [fluxDiv, derivCoord]
  apply Finset.sum_eq_zero
  intro i _
  have hi : fluxRow G i =ᶠ[𝓝 x] 0 := by
    filter_upwards [hG] with y hy
    simp [fluxRow, hy, vec, Pi.zero_def]
  simp [hi.fderiv_eq]

/-- The outward conormal gives the positive cutoff term and the negative adjoint
cutoff term. SZ16 L2043–2045 and L2090–2113. -/
public theorem BdryFarCommute.proof : BdryFarCommute.Stmt := by
  intro d m Ω hd A u ψ G α c E hA hu hψ _ hα hz _ he he' hb
  let K := closure Ω.interior
  let U : Field d m := fun x => α x • (u x - E)
  let P : Field d m := fun x => α x • (ψ x - c)
  let I := cutoffTerm A u ψ α c
  let J := cutoffTerm (adjoint A) ψ u α E
  let g := gradientPair A (gradVec u) (gradVec P)
  let g' := gradientPair (adjoint A) (gradVec ψ) (gradVec U)
  have hA' : SmoothCoeffNear K (adjoint A) := fun i j a b => hA j i b a
  have ho : IsOpen Ω.interior := by
    obtain ⟨ρ, hρ, hset, _⟩ := Ω.definingFunction
    rw [hset]
    exact isOpen_lt hρ.continuous continuous_const
  have hΩ : InDomainClass Ω Ω.interior Ω.normal := by
    left
    exact ⟨1, le_rfl, 0, by simp [dilatedDomain], by simp [EqOn]⟩
  obtain ⟨hg, _, hbP, hgreen⟩ := DomainGreen.proof Ω Ω.interior Ω.normal hd hΩ
    A u P hA hu (cutoff_smooth hψ hα c) (Or.inl Ω.bounded)
  obtain ⟨hg', _, _, hgreen'⟩ := DomainGreen.proof Ω Ω.interior Ω.normal hd hΩ
    (adjoint A) ψ U hA' hψ (cutoff_smooth hu hα E) (Or.inl Ω.bounded)
  have hI := cutoff_integrable Ω c hA hu hψ hα
  have hJ := cutoff_integrable Ω E hA' hψ hu hα
  have hb_eq (x : Point d) : inner ℝ (conormal A (Ω.normal x) u x) (P x) =
      α x * inner ℝ (ψ x - c) (conormal A (Ω.normal x) u x) := by
    rw [show P x = α x • (ψ x - c) by rfl, real_inner_smul_right, real_inner_comm]
  simp_rw [hb_eq] at hbP hgreen
  have hf : (∫ x in Ω.interior, inner ℝ (ellipticOp A u x) (P x)) = 0 := by
    rw [← integral_zero (α := Point d) (G := ℝ) (μ := bulk Ω)]
    exact integral_congr_ae ((ae_restrict_mem ho.measurableSet).mono
      fun x hx => by simp [he hx])
  have hf' : (∫ x in Ω.interior, inner ℝ (ellipticOp (adjoint A) ψ x) (U x)) = 0 := by
    rw [← integral_zero (α := Point d) (G := ℝ) (μ := bulk Ω)]
    apply integral_congr_ae ((ae_restrict_mem ho.measurableSet).mono ?_)
    intro x hx
    change inner ℝ (ellipticOp (adjoint A) ψ x) (U x) = 0
    by_cases hs : x ∈ tsupport G
    · simp [U, hz hs]
    · simp [he' hx, divergence_outside_support hs]
  have hb' : (∫ x, inner ℝ (conormal (adjoint A) (Ω.normal x) ψ x) (U x) ∂surface Ω) = 0 := by
    rw [← integral_zero (α := Point d) (G := ℝ) (μ := surface Ω)]
    exact integral_congr_ae ((ae_restrict_mem isClosed_frontier.measurableSet).mono
      fun x hx => by simp [hb x hx])
  change (∫ x, g x ∂bulk Ω) = _ at hgreen
  change (∫ x, g' x ∂bulk Ω) = _ at hgreen'
  rw [hf, zero_add] at hgreen
  rw [hf', show domainSurface Ω.interior = surface Ω by rfl, hb', add_zero] at hgreen'
  have hsplit : (∫ x, (g x + J x) ∂bulk Ω) = ∫ x, (I x + g' x) ∂bulk Ω := by
    apply integral_congr_ae ((ae_restrict_mem ho.measurableSet).mono ?_)
    intro x hx
    have ha : DifferentiableAt ℝ α x := (ContDiff.differentiable hα (by simp)) x
    change g x + J x = I x + g' x
    dsimp only [g, g', U, P, I, J]
    rw [pair_cutoff _ _ _ _ _ (smoothNear_differentiableAt hψ (subset_closure hx)) ha,
      pair_cutoff _ _ _ _ _ (smoothNear_differentiableAt hu (subset_closure hx)) ha,
      pair_adjoint]
    ring
  change Integrable g (bulk Ω) at hg
  change Integrable g' (bulk Ω) at hg'
  change Integrable I (bulk Ω) at hI
  change Integrable J (bulk Ω) at hJ
  rw [integral_add hg hJ, integral_add hI hg', hgreen, hgreen', add_zero] at hsplit
  exact ⟨hbP, hI, hJ, eq_sub_of_add_eq hsplit⟩

end BoundaryLayers
