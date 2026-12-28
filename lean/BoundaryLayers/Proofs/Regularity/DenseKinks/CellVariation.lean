/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.DenseKinks.Setup
import all BoundaryLayers.Proofs.Regularity.CellAnalytic.Main
import all BoundaryLayers.Proofs.Regularity.Symbol.Exact
import all BoundaryLayers.Proofs.Phase.AccretiveWeightedOperator.WeightedOperator
import all BoundaryLayers.Proofs.Regularity.BallExact.Exact
import BoundaryLayers.Proofs.Phase.MovingCalculusAndModalGreen.MovingCalculus

/-! Differentiation of the scalar cell equation at the identity. -/

open Filter ContinuousLinearMap
open scoped ENNReal Topology

noncomputable section

namespace BoundaryLayers.DenseKinks

open CellAnalytic

variable {d : ℕ}

private theorem isotropic_kernel (a : Point d → ℝ) (j : PhaseMode d) (x : PhaseGrad d 1) :
    phaseKernel (Kink.isotropic a) j x =
      cellCoeff (fun y => (a y : ℂ)) j • x := by
  apply PiLp.ext
  rintro ⟨i, α⟩
  have hα : α = 0 := Subsingleton.elim _ _
  subst α
  rw [kernel_apply, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_one, PiLp.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp [Kink.isotropic]
  · intro l _ hl
    simp [Kink.isotropic, Ne.symm hl, cellCoeff, average]
  · simp

private theorem identity_kernel_rep :
    PhaseKernelRep (Kink.isotropic (fun _ : Point d => 1)) 1 0
      (ContinuousLinearMap.id ℂ (PhaseSeq d (PhaseGrad d 1))) := by
  intro j k x
  rw [ContinuousLinearMap.id_apply, isotropic_kernel]
  simp only [phaseWeight, zpow_zero, div_self one_ne_zero, one_smul]
  rw [RegShifted.coeff_const]
  by_cases h : k = j
  · subst k
    simp
  · rw [ite_eq_right (sub_ne_zero.mpr h), zero_smul, lp.single_apply_ne _ _ _ h]

private theorem kernel_family_rep {a : Point d → ℝ} (ha : TorusSmooth a)
    {L : PhaseSeq d (PhaseGrad d 1) →L[ℂ] PhaseSeq d (PhaseGrad d 1)}
    (hL : PhaseKernelRep (Kink.isotropic a) 1 0 L) (η : ℝ) :
    PhaseKernelRep (denseCoefficient a η) 1 0 (ContinuousLinearMap.id ℂ _ + η • L) := by
  intro j k x
  rw [← coefficient_affine, add_apply, smul_apply, lp.coeFn_add, Pi.add_apply,
    lp.coeFn_smul, Pi.smul_apply, identity_kernel_rep (d := d) j k x, hL,
    CellAnalytic.kernel_centered _ _ (isotropic_smooth ⟨contDiff_const, fun _ _ => rfl⟩)
      (isotropic_smooth ha) η 0]
  have h0 : affineFamily (Kink.isotropic (fun _ : Point d => 1)) (Kink.isotropic a) 0 =
      Kink.isotropic (fun _ : Point d => 1) := by
    funext y i j
    simp [affineFamily]
  rw [h0]
  simp only [phaseWeight, zpow_zero, div_self one_ne_zero, one_smul, sub_zero]

private theorem cell_spectra_firstVariation {a : Point d → ℝ} (ha : TorusSmooth a)
    {χ : ℝ → Corrector d 1}
    (hχ : ∀ᶠ η in 𝓝 0, IsCorrector (denseCoefficient a η) (χ η)) (l : Fin d) :
    let v : PhaseSeq d (PhaseGrad d 1) := lp.single 2 0 (EuclideanSpace.single (l, 0) 1)
    ∃ (L : PhaseSeq d (PhaseGrad d 1) →L[ℂ] PhaseSeq d (PhaseGrad d 1))
      (X : ℝ → PhaseSeq d (PhaseGrad d 1)),
      PhaseKernelRep (Kink.isotropic a) 1 0 L ∧ X 0 = v ∧
      HasDerivAt X (-cellProjection (L v)) 0 ∧
      ∀ᶠ η in 𝓝 0,
        (∀ k, k ≠ 0 → X η k = Complex.I • phaseNormal (phaseFreq k) (phaseSlice (χ η l 0) k)) ∧
        ∀ k, phaseSlice (cellFluxArray (denseCoefficient a η) (χ η) l 0) k =
          (X η + η • L (X η)) k := by
  intro v
  obtain ⟨L, hL⟩ := CellAnalytic.weighted_kernel (isotropic_smooth ha) 1 zero_le_one le_rfl 0
  let P : PhaseSeq d (PhaseGrad d 1) →L[ℂ] PhaseSeq d (PhaseGrad d 1) := cellProjection

  obtain ⟨X, hX, hXe⟩ := analytic_cell P (ContinuousLinearMap.id ℂ _) L 0 v
    cellProjection_idempotent cellProjection_symmetric zero_lt_one
    (fun x => by
      rw [one_mul, id_apply]
      exact (inner_self_eq_norm_sq (𝕜 := ℂ) x).ge)
  have hPv : P v = 0 := by
    apply lp.ext
    funext k
    by_cases hk : k = 0
    · subst k
      exact cellProjection_zero v
    · rw [cellProjection_nonzero _ hk, show v k = 0 from lp.single_apply_ne _ _ _ hk]
      have hzero : phaseContract (phaseFreq k) (0 : PhaseGrad d 1) = 0 := by
        ext i
        simp [phaseContract]
      rw [hzero]
      have hzero' : phaseNormal (phaseFreq k) (0 : PhaseVec (Fin 1)) = 0 := by
        ext i
        simp [phaseNormal]
      rw [hzero', smul_zero]
      rfl
  have hX0 : X 0 = v := by
    apply Eventually.self_of_nhds hXe v
    · rw [sub_self, map_zero]
    · rw [sub_self, add_apply, id_apply, smul_apply]
      convert hPv using 2
      apply lp.ext
      funext i
      change v i + (0 : ℝ) • (L v) i = v i
      rw [zero_smul, add_zero]
  have hrep : ∀ᶠ η in 𝓝 0,
      (∀ k, k ≠ 0 → X η k = Complex.I • phaseNormal (phaseFreq k) (phaseSlice (χ η l 0) k)) ∧
      (∀ k, phaseSlice (cellFluxArray (denseCoefficient a η) (χ η) l 0) k =
        (X η + η • L (X η)) k) ∧ X η - v = -η • P (L (X η)) := by
    filter_upwards [hχ, hXe] with η hχη hη
    let M : PhaseSeq d (PhaseGrad d 1) →L[ℂ] PhaseSeq d (PhaseGrad d 1) :=
      ContinuousLinearMap.id ℂ _ + η • L
    obtain ⟨Y, hY, hY₀, hdiv, hflux⟩ := weighted_cell_field _ _ one_pos M
      (coefficient_smooth ha η) (kernel_family_rep ha hL η) hχη l 0
    have hY' (k : PhaseMode d) (hk : k ≠ 0) :
        Y k = Complex.I • phaseNormal (phaseFreq k) (phaseSlice (χ η l 0) k) := by
      simpa [phaseWeight] using hY k hk
    have hP : P (Y - v) = Y - v := by
      apply lp.ext
      funext k
      by_cases hk : k = 0
      · subst k
        rw [cellProjection_zero, lp.coeFn_sub, Pi.sub_apply, hY₀]
        simp [v]
      · apply cellProjection_normal hk _ (Complex.I • phaseSlice (χ η l 0) k)
        rw [lp.coeFn_sub, Pi.sub_apply, show v k = 0 from lp.single_apply_ne _ _ _ hk,
          sub_zero, hY' k hk]
        exact ((normalMap (phaseFreq k)).map_smul _ _).symm
    have hF : P (M Y) = 0 := by
      apply lp.ext
      funext k
      by_cases hk : k = 0
      · subst k
        exact cellProjection_zero (M Y)
      · rw [cellProjection_nonzero _ hk, hdiv k]
        have hzero : phaseNormal (phaseFreq k) (0 : PhaseVec (Fin 1)) = 0 := by
          ext i
          simp [phaseNormal]
        rw [hzero, smul_zero]
        rfl
    have hXY : X η = Y := hη Y hP (by rw [sub_zero]; exact hF)
    rw [hXY]
    refine ⟨hY', fun k => ?_, ?_⟩
    · have h := hflux k
      simp only [M, phaseWeight, zpow_zero, one_smul, add_apply, id_apply, smul_apply] at h
      exact h.symm
    have hpY : P Y = Y - v := by rwa [map_sub, hPv, sub_zero] at hP
    have hf : P Y + η • P (L Y) = 0 := by
      simpa only [M, add_apply, id_apply, smul_apply, map_add, map_smul_of_tower] using hF
    rw [neg_smul, ← hpY, eq_neg_iff_add_eq_zero]
    exact hf
  have hderiv : HasDerivAt X (-P (L v)) 0 := by
    let Z : ℝ → PhaseSeq d (PhaseGrad d 1) := fun η => -P (L (X η))
    have hZ : AnalyticAt ℝ Z 0 :=
      (((P.comp L).restrictScalars ℝ).analyticAt _ |>.comp hX).neg
    have h := (((hasDerivAt_id (0 : ℝ)).fun_smul hZ.differentiableAt.hasDerivAt).const_add v)
    have h' : HasDerivAt (fun η => v + η • Z η) (-P (L v)) 0 := by
      simpa only [id_eq, one_smul, zero_smul, zero_add, add_zero, Z, hX0] using h
    refine h'.congr_of_eventuallyEq (hrep.mono fun η hη => ?_)
    change X η = v + η • Z η
    rw [show η • Z η = -η • P (L (X η)) by simp [Z, smul_neg, neg_smul], ← hη.2.2]
    abel
  exact ⟨L, X, hL, hX0, hderiv, hrep.mono fun η hη => ⟨hη.1, hη.2.1⟩⟩

/-- The first variation of each nonzero cell mode at the identity. -/
public theorem cell_mode_firstVariation {a : Point d → ℝ} (ha : TorusSmooth a)
    {χ : ℝ → Corrector d 1}
    (hχ : ∀ᶠ η in 𝓝 0, IsCorrector (denseCoefficient a η) (χ η))
    (l : Fin d) {j : PhaseMode d} (hj : j ≠ 0) :
    HasDerivAt (fun η => phaseSlice (χ η l 0) j 0)
      (Complex.I * ((phaseFreq j l / ‖phaseFreq j‖ ^ 2 : ℝ) : ℂ) *
        cellCoeff (fun y => (a y : ℂ)) j) 0 := by
  let P : PhaseSeq d (PhaseGrad d 1) →L[ℂ] PhaseSeq d (PhaseGrad d 1) := cellProjection
  let v : PhaseSeq d (PhaseGrad d 1) := lp.single 2 0 (EuclideanSpace.single (l, 0) 1)
  obtain ⟨L, X, hL, _, hderiv, hrep⟩ := cell_spectra_firstVariation ha hχ l
  let K := (recoverMode (m := 1) j).comp (lp.evalCLM ℂ (fun _ : PhaseMode d => PhaseGrad d 1) 2 j)
  let E := ((EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 1) 0).comp K).restrictScalars ℝ
  have hmode := E.hasFDerivAt.comp_hasDerivAt 0 hderiv
  have heq : (fun η => phaseSlice (χ η l 0) j 0) =ᶠ[𝓝 0] (E ∘ X) :=
    hrep.mono fun η hη => by
      change phaseSlice (χ η l 0) j 0 = recoverMode j (X η j) 0
      rw [hη.1 j hj, recoverMode_formula hj]
  apply (hmode.congr_of_eventuallyEq heq).congr_deriv
  change recoverMode j ((-P (L v)) j) 0 = _
  rw [lp.coeFn_neg, Pi.neg_apply, map_neg, PiLp.neg_apply, cellProjection_nonzero _ hj]
  have hvL : (L v) j = cellCoeff (fun y => (a y : ℂ)) j •
      EuclideanSpace.single (l, (0 : Fin 1)) 1 := by
    rw [hL, sub_zero, isotropic_kernel]
    simp [phaseWeight]
  rw [hvL, recoverMode, smul_apply, map_smul_of_tower, BallExact.normal_adjoint,
    BallExact.contract_normal, real_inner_self_eq_norm_sq]
  simp only [phaseContract, PiLp.smul_apply,
    PiLp.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single l]
  · have hj' := freq_lower hj
    simp only [eq_self, ite_true, mul_one, Complex.real_smul]
    push_cast
    have hnon : ‖phaseFreq j‖ ≠ 0 := by linarith
    field_simp [hnon]
  · intro i _ hi
    simp [hi]
  · simp

/-- The coefficient of the differentiated scalar cell flux at a nonzero mode. -/
public theorem cell_flux_firstVariation {a : Point d → ℝ} (ha : TorusSmooth a)
    {χ : ℝ → Corrector d 1}
    (hχ : ∀ᶠ η in 𝓝 0, IsCorrector (denseCoefficient a η) (χ η))
    (l i : Fin d) {j : PhaseMode d} (hj : j ≠ 0) :
    HasDerivAt (fun η => phaseSlice (fun y => vec fun row : Fin d × Fin 1 =>
      flux (denseCoefficient a η) (fun z => affine l 0 z + χ η l 0 z) row.1 y row.2) j (i, 0))
      (((if i = l then 1 else 0) - ((phaseFreq j i * phaseFreq j l / ‖phaseFreq j‖ ^ 2 : ℝ) : ℂ)) *
        cellCoeff (fun y => (a y : ℂ)) j) 0 := by
  classical
  let v : PhaseSeq d (PhaseGrad d 1) := lp.single 2 0 (EuclideanSpace.single (l, 0) 1)
  let P : PhaseSeq d (PhaseGrad d 1) →L[ℂ] PhaseSeq d (PhaseGrad d 1) := cellProjection
  obtain ⟨L, X, hL, hX0, hX, hrep⟩ := cell_spectra_firstVariation ha hχ l
  have hX' : HasDerivAt X (-P (L v)) 0 := hX
  have h0 : X 0 = v := hX0
  have hLX : HasDerivAt (fun η => L (X η)) (L (-P (L v))) 0 :=
    (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hX'
  have hadd := hX'.fun_add ((hasDerivAt_id (0 : ℝ)).fun_smul hLX)
  have hY : HasDerivAt (fun η => X η + η • L (X η)) (L v - P (L v)) 0 := by
    refine hadd.congr_deriv ?_
    rw [id_eq, zero_smul, one_smul, zero_add, h0]
    abel
  let K := (EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin d × Fin 1) (i, 0)).comp
    (lp.evalCLM ℂ (fun _ : PhaseMode d => PhaseGrad d 1) 2 j)
  have hmode := (K.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hY
  have heq : (fun η => phaseSlice (cellFluxArray (denseCoefficient a η) (χ η) l 0) j (i, 0)) =ᶠ[𝓝 0]
      (K.restrictScalars ℝ) ∘ (fun η => X η + η • L (X η)) :=
    hrep.mono fun η hη => congrArg (fun w : PhaseGrad d 1 => w (i, 0)) (hη.2 j)
  apply (hmode.congr_of_eventuallyEq heq).congr_deriv
  change (L v - P (L v)) j (i, 0) = _
  rw [lp.coeFn_sub, Pi.sub_apply, PiLp.sub_apply, cellProjection_nonzero _ hj]
  have hvL : (L v) j = cellCoeff (fun y => (a y : ℂ)) j •
      EuclideanSpace.single (l, (0 : Fin 1)) 1 := by
    rw [hL, sub_zero, isotropic_kernel]
    simp [phaseWeight]
  rw [hvL]
  simp only [phaseContract, phaseNormal, PiLp.toLp_apply, PiLp.smul_apply, PiLp.single_apply,
    smul_eq_mul, Complex.real_smul]
  rw [Finset.sum_eq_single l]
  · by_cases h : i = l <;> simp [h, div_eq_mul_inv] <;> ring
  · intro r _ hr
    simp [hr]
  · simp

end BoundaryLayers.DenseKinks
