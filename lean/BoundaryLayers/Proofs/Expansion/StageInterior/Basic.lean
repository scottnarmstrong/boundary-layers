/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.Stages.Basic
public import BoundaryLayers.Proofs.Expansion.JetCalculus.Conversion

import BoundaryLayers.Proofs.Cell.CellColumns.Main
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.Effective.Main

/-! Preparations for Steps 2 to 6 of Proposition 7.1: derivatives of averages over the cell, bounds for the
coefficient, the correctors and the homogenized tensor, and the vanishing of the cell function of order zero. -/

open MeasureTheory Set Filter Metric
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers.StageInterior

variable {d m : ℕ}

/-! ## Averages over the cell -/

public theorem torus_univ : torus d univ = 1 := (TorusQuotientMeasure.proof d).2

public theorem norm_average_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Point d → F} {B : ℝ}
    (h : ∀ y, ‖f y‖ ≤ B) : ‖average f‖ ≤ B := by
  have : IsProbabilityMeasure (torus d) := ⟨torus_univ⟩
  have := norm_integral_le_of_norm_le_const (μ := torus d) (Eventually.of_forall h)
  simpa [average] using this

private theorem fderiv_average_eventuallyEq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (Point d × Point d)} (hU : IsOpen U) {h : Point d × Point d → F} (hh : ContDiffOn ℝ ∞ h U)
    {O : Set (Point d)} (hO : IsOpen O) (hOU : ∀ x ∈ O, ∀ y, (x, y) ∈ U) {x : Point d} (hx : x ∈ O) :
    fderiv ℝ (fun x => average fun y => h (x, y)) =ᶠ[𝓝 x] fun x => average fun y =>
      (fderiv ℝ h (x, y)).comp (ContinuousLinearMap.inl ℝ (Point d) (Point d)) := by
  filter_upwards [hO.mem_nhds hx] with x' hx'
  exact (Stages.hasFDerivAt_average hU hh (hOU x' hx')).2.fderiv

private theorem contDiffOn_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (Point d × Point d)} (hU : IsOpen U) {h : Point d × Point d → F} (hh : ContDiffOn ℝ ∞ h U) :
    ContDiffOn ℝ ∞ (fun z => (fderiv ℝ h z).comp (ContinuousLinearMap.inl ℝ (Point d) (Point d))) U :=
  (hh.fderiv_of_isOpen hU (by simp)).clm_comp contDiffOn_const

public theorem contDiffOn_average {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (Point d × Point d)} (hU : IsOpen U) {h : Point d × Point d → F} (hh : ContDiffOn ℝ ∞ h U)
    {O : Set (Point d)} (hO : IsOpen O) (hOU : ∀ x ∈ O, ∀ y, (x, y) ∈ U) :
    ContDiffOn ℝ ∞ (fun x => average fun y => h (x, y)) O := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    intro x hx
    exact (Stages.continuousAt_average hU hh (hOU x hx)).continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hO]
    refine ⟨fun x hx =>
      (Stages.hasFDerivAt_average hU hh (hOU x hx)).2.differentiableAt.differentiableWithinAt, by simp, ?_⟩
    refine (ih (contDiffOn_slice hU hh)).congr fun x hx => ?_
    exact (fderiv_average_eventuallyEq hU hh hO hOU hx).self_of_nhds

/-- A bound for a derivative of all slices bounds the derivative of the average. -/
public theorem norm_iteratedFDeriv_average_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (Point d × Point d)} (hU : IsOpen U) {h : Point d × Point d → F} (hh : ContDiffOn ℝ ∞ h U)
    {O : Set (Point d)} (hO : IsOpen O) (hOU : ∀ x ∈ O, ∀ y, (x, y) ∈ U) {x : Point d} (hx : x ∈ O)
    (i : ℕ) {B : ℝ} (hB : ∀ y, ‖iteratedFDeriv ℝ i (fun x' => h (x', y)) x‖ ≤ B) :
    ‖iteratedFDeriv ℝ i (fun x => average fun y => h (x, y)) x‖ ≤ B := by
  induction i generalizing F with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact norm_average_le fun y => by simpa only [norm_iteratedFDeriv_zero] using hB y
  | succ i ih =>
    rw [← norm_iteratedFDeriv_fderiv,
      ((fderiv_average_eventuallyEq hU hh hO hOU hx).iteratedFDeriv ℝ i).self_of_nhds]
    refine ih (h := fun z => (fderiv ℝ h z).comp (ContinuousLinearMap.inl ℝ (Point d) (Point d)))
      (contDiffOn_slice hU hh) fun y => ?_
    have he : (fun x' => (fderiv ℝ h (x', y)).comp (ContinuousLinearMap.inl ℝ (Point d) (Point d))) =ᶠ[𝓝 x]
        fderiv ℝ (fun x' => h (x', y)) := by
      filter_upwards [hO.mem_nhds hx] with x' hx'
      have hd : DifferentiableAt ℝ h (x', y) :=
        (hh.contDiffAt (hU.mem_nhds (hOU x' hx' y))).differentiableAt (by simp)
      exact (hd.hasFDerivAt.comp x' (hasFDerivAt_prodMk_left (𝕜 := ℝ) x' y)).fderiv.symm
    rw [(he.iteratedFDeriv ℝ i).self_of_nhds, norm_iteratedFDeriv_fderiv]
    exact hB y

/-! ## The coefficient, the correctors and the homogenized tensor -/

/-- The bounds of the coefficient hold everywhere, by periodicity. -/
public theorem coeff_jet {A : Coeff d m} (hA : SmoothCoefficients A) {n : ℕ} {M : ℝ}
    (hM : CoefficientBound n M A) (i j : Fin d) (α β : Fin m) :
    JetBound (ContinuousLinearMap.id ℝ (Point d)) n univ (fun _ => M) (fun y => A y i j α β) := by
  rw [JetBound.id_iff]
  intro r hr y _
  set k : Fin d → ℤ := fun l => ⌊y l⌋
  have hy : y - lattice k ∈ cell d := by
    intro l
    have h1 : (y - lattice k) l = Int.fract (y l) := rfl
    rw [h1]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have key : ∀ a : Point d → ℝ, (∀ z, a (z + lattice k) = a z) →
      iteratedFDeriv ℝ r a y = iteratedFDeriv ℝ r a (y - lattice k) := by
    intro a ha
    have e : (fun z => a (z + lattice k)) = a := funext ha
    have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := a) r (lattice k) (y - lattice k)
    rwa [e, sub_add_cancel, eq_comm] at h
  have h2 := key (fun z => A z i j α β) fun z => by rw [hA.1 z k]
  rw [h2]
  exact hM r hr _ hy i j α β

public theorem corrector_jet (d m n : ℕ) {ell M : ℝ} (hell : 0 < ell) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ (A : Coeff d m) (χ : Corrector d m), Elliptic ell A → SmoothCoefficients A →
      CoefficientBound (n + d + 2) M A → IsCorrector A χ → ∀ k β,
      JetBound (ContinuousLinearMap.id ℝ (Point d)) n univ (fun _ => C) (χ k β) := by
  obtain ⟨C, hC, h⟩ := CellCorrectorBounds.proof d m n ell M hell hM
  refine ⟨max 1 (d : ℝ) ^ n * C, mul_pos (pow_pos (lt_max_of_lt_left one_pos) _) hC, ?_⟩
  intro A χ hE hA hB hχ k β
  exact JetBound.of_cellJetBound (hχ k β).1 (h A χ hE hA hB hχ k β)

/-- The homogenized tensor is elliptic and bounded, with constants which depend only on `d`, `m`, `ell`, `M`. -/
public theorem effective_const (d m : ℕ) {ell M : ℝ} (hell : 0 < ell) (hM : 0 ≤ M) :
    ∃ ell' > 0, ∃ M' ≥ 0, ∀ (A : Coeff d m) (χ : Corrector d m), Elliptic ell A → SmoothCoefficients A →
      CoefficientBound (1 + d + 2) M A → IsCorrector A χ →
      Elliptic ell' (fun _ => effective A χ) ∧ ∀ i k α β, |effective A χ i k α β| ≤ M' := by
  obtain ⟨J, hJ, hj⟩ := CellCorrectorBounds.proof d m 1 ell M hell hM
  obtain ⟨K, hK, hk⟩ := CellHomogenizedEnergy.proof d m ell M hell hM
  have h1 : 0 < 1 + K := by linarith
  have hp : 0 < min ell (1 + K)⁻¹ := lt_min hell (inv_pos.mpr h1)
  refine ⟨_, hp, (d : ℝ) * m * (M * (1 + J)), by positivity, fun A χ hE hA hB hχ => ?_⟩
  have hB0 : CoefficientBound 0 M A := fun r hr => hB r (hr.trans (Nat.zero_le _))
  constructor
  · refine ⟨hp, fun y ξ => ?_⟩
    have hh := hk A χ hE hA hB0 hχ y ξ
    have hsq : 0 ≤ gradientNormSq ξ := by unfold gradientNormSq; positivity
    have hi : K ≤ (min ell (1 + K)⁻¹)⁻¹ :=
      (by linarith : K ≤ 1 + K).trans (by simpa using inv_anti₀ hp (min_le_right ell (1 + K)⁻¹))
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hsq).trans hh.1,
      hh.2.trans (mul_le_mul_of_nonneg_right hi hsq)⟩
  · intro i k α β
    have : IsProbabilityMeasure (torus d) := ⟨torus_univ⟩
    have hf : ∀ y ∈ cell d, ‖flux A (fun z => affine k β z + χ k β z) i y α‖ ≤ (d : ℝ) * m * (M * (1 + J)) := by
      intro y hy
      have hcoord (j : Fin d) (b : Fin m) :
          |derivCoord j (fun z => affine k β z + χ k β z) y b| ≤ 1 + J := by
        have hdχ : DifferentiableAt ℝ (χ k β) y := ((hχ k β).1.differentiable (by simp)) y
        have haff : HasFDerivAt (affine (d := d) k β)
            ((EuclideanSpace.proj k : Point d →L[ℝ] ℝ).smulRight (BoundaryLayers.basis β)) y :=
          ((EuclideanSpace.proj k : Point d →L[ℝ] ℝ).smulRight (BoundaryLayers.basis β : Value m)).hasFDerivAt
        rw [← Real.norm_eq_abs]
        apply (PiLp.norm_apply_le _ b).trans
        unfold derivCoord
        rw [(show HasFDerivAt (fun z => affine k β z + χ k β z) _ y from haff.add hdχ.hasFDerivAt).fderiv,
          _root_.add_apply]
        refine (norm_add_le _ _).trans (add_le_add ?_ (hj A χ hE hA
          (fun r hr => hB r (by omega)) hχ k β [j] (by simp) y))
        rw [ContinuousLinearMap.smulRight_apply, norm_smul]
        have e1 : ‖(BoundaryLayers.basis β : Value m)‖ = 1 := by simp [BoundaryLayers.basis]
        rw [e1, mul_one]
        exact (PiLp.norm_apply_le (BoundaryLayers.basis j) k).trans_eq (by simp [BoundaryLayers.basis])
      change ‖∑ j, ∑ b, A y i j α b * derivCoord j (fun z => affine k β z + χ k β z) y b‖ ≤ _
      refine (norm_sum_le _ _).trans ?_
      have hsum : ∀ j : Fin d, ‖∑ b, A y i j α b * derivCoord j (fun z => affine k β z + χ k β z) y b‖ ≤
          (m : ℝ) * (M * (1 + J)) := by
        intro j
        refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _ (M * (1 + J))
          fun b _ => ?_).trans_eq (by simp))
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        have hA' : |A y i j α b| ≤ M := by
          simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hB0 0 le_rfl y hy i j α b
        exact mul_le_mul hA' (hcoord j b) (abs_nonneg _) hM
      refine (Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => hsum j).trans_eq ?_
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hae : ∀ᵐ y ∂torus d, ‖flux A (fun z => affine k β z + χ k β z) i y α‖ ≤
        (d : ℝ) * m * (M * (1 + J)) := by
      have hm : MeasurableSet (cell d) := by
        have : cell d = ⋂ l : Fin d, (fun y : Point d => y l) ⁻¹' Ico (0 : ℝ) 1 := by
          ext y
          simp [cell]
        rw [this]
        exact MeasurableSet.iInter fun l => measurableSet_Ico.preimage (PiLp.continuous_apply 2 _ l).measurable
      exact (ae_restrict_iff' hm).2 (Eventually.of_forall hf)
    have := norm_integral_le_of_norm_le_const (μ := torus d) hae
    simpa [effective, average, Real.norm_eq_abs] using this

/-! ## The cell function of order zero -/

private theorem ellipticOp_add {A : Coeff d m} (hA : SmoothCoefficients A) {u w : Field d m}
    (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) (x : Point d) :
    ellipticOp A (fun z => u z + w z) x = ellipticOp A u x + ellipticOp A w x := by
  have hflux : ∀ i, flux A (fun z => u z + w z) i = fun z => flux A u i z + flux A w i z := by
    intro i
    funext z
    have hd : ∀ j, derivCoord j (fun z => u z + w z) z = derivCoord j u z + derivCoord j w z := by
      intro j
      have h1 := (hu.differentiable (by simp) z).hasFDerivAt.add (hw.differentiable (by simp) z).hasFDerivAt
      unfold derivCoord
      rw [(show HasFDerivAt (fun z => u z + w z) _ z from h1).fderiv]
      rfl
    ext α
    simp [flux, vec, hd, mul_add, Finset.sum_add_distrib]
  have hdiff : ∀ (v : Field d m), ContDiff ℝ ∞ v → ∀ i, DifferentiableAt ℝ (flux A v i) x := by
    intro v hv i
    rw [differentiableAt_piLp]
    intro α
    have : ∀ j β, DifferentiableAt ℝ (fun z => A z i j α β * derivCoord j v z β) x := by
      intro j β
      have h1 : DifferentiableAt ℝ (fun z => A z i j α β) x := (hA.2 i j α β).differentiable (by simp) x
      have h2 : DifferentiableAt ℝ (fun z => derivCoord j v z β) x := by
        have h3 : ContDiff ℝ ∞ fun z => fderiv ℝ v z (BoundaryLayers.basis j) :=
          (hv.fderiv_right (by simp)).clm_apply contDiff_const
        exact ((differentiableAt_piLp 2).1 (h3.differentiable (by simp) x)) β
      exact h1.mul h2
    simp only [flux, vec]
    exact DifferentiableAt.fun_sum fun j _ => DifferentiableAt.fun_sum fun β _ => this j β
  unfold ellipticOp
  rw [← neg_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold derivCoord
  rw [hflux i, fderiv_fun_add (hdiff u hu i) (hdiff w hw i)]
  rfl

/-- A smooth periodic solution with mean zero of the homogeneous cell problem vanishes. -/
public theorem cell_unique {ell : ℝ} {A : Coeff d m} {χ : Corrector d m} (hd : 0 < d) (hE : Elliptic ell A)
    (hA : SmoothCoefficients A) (hχ : IsCorrector A χ) {w : Field d m} (hw : ContDiff ℝ ∞ w) (hp : Periodic w)
    (ha : average w = 0) (heq : ∀ y, ellipticOp A w y = 0) : w = 0 := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    funext y
    exact Subsingleton.elim _ _
  set k0 : Fin d := ⟨0, hd⟩
  set β0 : Fin m := ⟨0, hm⟩
  set χ' : Corrector d m := fun k β => if k = k0 ∧ β = β0 then fun z => χ k β z + w z else χ k β with hχ'
  have hcor : IsCorrector A χ' := by
    intro k β
    by_cases h : k = k0 ∧ β = β0
    · have e : χ' k β = fun z => χ k β z + w z := by simp only [hχ', ite_eq_left h]
      rw [e]
      obtain ⟨h1, h2, h3, h4, h5⟩ := hχ k β
      have hwi : Integrable w (torus d) := Stages.integrable_torus hw.continuous
      refine ⟨h1.add hw, fun y z => ?_, h3.add hwi, ?_, fun y => ?_⟩
      · exact congrArg₂ (· + ·) (h2 y z) (hp y z)
      · unfold average at h4 ha ⊢
        rw [integral_add h3 hwi, h4, ha, add_zero]
      · have haff : ContDiff ℝ ∞ (affine (d := d) k β) :=
          ((EuclideanSpace.proj k : Point d →L[ℝ] ℝ).smulRight (BoundaryLayers.basis β : Value m)).contDiff
        have e2 : (fun z => affine k β z + (χ k β z + w z)) = fun z => (affine k β z + χ k β z) + w z := by
          funext z
          rw [add_assoc]
        rw [e2, ellipticOp_add hA (haff.add h1) hw, h5 y, heq y, add_zero]
    · have e : χ' k β = χ k β := by simp only [hχ', ite_eq_right h]
      rw [e]
      exact hχ k β
  obtain ⟨χ₀, _, huniq⟩ := CellCorrectors.proof d m ell A hE hA
  have h := congrFun (congrFun ((huniq χ' hcor).trans (huniq χ hχ).symm) k0) β0
  funext y
  have h' := congrFun h y
  simp only [hχ', and_self, ite_true] at h'
  simpa using h'

end BoundaryLayers.StageInterior
