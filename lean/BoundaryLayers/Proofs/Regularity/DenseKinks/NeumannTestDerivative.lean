/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.DenseKinks.CellVariation
public import BoundaryLayers.Statements.Regularity.Limit
import BoundaryLayers.Proofs.Regularity.SlowBlock.Geometry
import BoundaryLayers.Proofs.Regularity.Ball.Modes
import all BoundaryLayers.Proofs.Regularity.DenseKinks.NeumannCurrent
import BoundaryLayers.Proofs.Regularity.BallSlope.Geometry
import all BoundaryLayers.Proofs.Regularity.DenseKinks.DirichletTestFamily
import all BoundaryLayers.Proofs.Regularity.CellAnalytic.Main
import all BoundaryLayers.Proofs.Regularity.Symbol.Exact
import all BoundaryLayers.Proofs.Cell.FirstFlux.FirstFlux
import all BoundaryLayers.Proofs.Cell.CellColumns.CellColumns

/-! First variation of the Neumann test flux. -/

open MeasureTheory Filter Set ContinuousLinearMap
open scoped Topology BigOperators

noncomputable section

namespace BoundaryLayers.DenseKinks

open CellAnalytic

variable {d : ℕ}

private theorem identity_corrector_zero {χ : Corrector d 1}
    (hc : IsCorrector (Kink.isotropic (fun _ : Point d => 1)) χ) : χ = 0 := by
  funext l β y
  have hb : β = 0 := Subsingleton.elim _ _
  subst β
  apply PiLp.ext
  intro i
  have hs : TorusSmooth (fun y => (χ l 0 y i : ℂ)) :=
    ⟨Complex.ofRealCLM.contDiff.comp ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (hc l 0).1),
      fun x j => congrArg (fun v : Value 1 => (v i : ℂ)) ((hc l 0).2.1 x j)⟩
  have hz (j : PhaseMode d) : cellCoeff (fun y => (χ l 0 y i : ℂ)) j = 0 :=
    congrArg (fun v : PhaseVec (Fin 1) => v i) (identity_cell_slice hc l j)
  have h := TorusFourierInversion.proof d _ hs y
  simp only [hz, zero_mul] at h
  exact_mod_cast h.unique (hasSum_zero : HasSum (fun _ : PhaseMode d => (0 : ℂ)) 0)

private theorem identity_affine_flux (l i : Fin d) (y : Point d) :
    flux (Kink.isotropic (fun _ : Point d => 1)) (affine l (0 : Fin 1)) i y =
      basis i l • basis (0 : Fin 1) := by
  apply PiLp.ext
  intro α
  simp only [flux, vec, PiLp.toLp_apply, Fin.sum_univ_one,
    Kink.isotropic, one_smul, Matrix.ite_apply, Matrix.zero_apply]
  rw [Finset.sum_eq_single i]
  · have ha : α = 0 := Subsingleton.elim _ _
    subst α
    rw [Matrix.one_apply_eq, ite_eq_left rfl, one_mul, affine_deriv]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- The effective tensor at the identity is the identity. -/
public theorem identity_effective_entry {a : Point d → ℝ}
    {χ χstar : Corrector d 1} {H : Tensor d 1}
    (hc : HasCells (denseCoefficient a 0) χ χstar H) (i l : Fin d) :
    H l i 0 0 = basis i l := by
  let A := Kink.isotropic (fun _ : Point d => 1)
  have hA : denseCoefficient a 0 = A := by simp [denseCoefficient, A]
  have hs : χstar = 0 := by
    apply identity_corrector_zero
    change IsCorrector A χstar
    rw [← hA, ← coefficient_adjoint a 0]
    exact hc.2.1
  have hH : (fun _ : Point d => effective A χstar) = adjoint (fun _ => H) := by
    rw [← hA, ← coefficient_adjoint a 0]
    exact hc.2.2.2.2.2.2.2.1
  let : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩
  have h := congrArg (fun T : Coeff d 1 => T 0 i l 0 0) hH
  rw [hs] at h
  simp only [effective, Matrix.of_apply, adjoint, Matrix.transpose_apply, Pi.zero_apply, add_zero,
    average] at h
  dsimp only [A] at h
  have ht : (torus d).real Set.univ = 1 := by simp [Measure.real, (TorusQuotientMeasure.proof d).2]
  simp only [identity_affine_flux, integral_const, ht, smul_eq_mul] at h
  by_cases hil : l = i <;> simpa [basis, hil] using h.symm

public theorem identity_neumannLiftDatum_zero {a : Point d → ℝ}
    {χ χstar : Corrector d 1} {H : Tensor d 1}
    (hc : HasCells (denseCoefficient a 0) χ χstar H) (n y : Point d) (l : Fin d) :
    neumannLiftDatum (denseCoefficient a 0) H χstar n l 0 y = 0 := by
  let A := Kink.isotropic (fun _ : Point d => 1)
  have hA : denseCoefficient a 0 = A := by simp [denseCoefficient, A]
  have hs : χstar = 0 := by
    apply identity_corrector_zero
    change IsCorrector A χstar
    rw [← hA, ← coefficient_adjoint a 0]
    exact hc.2.1
  have hH : (fun _ : Point d => effective A χstar) = adjoint (fun _ => H) := by
    rw [← hA, ← coefficient_adjoint a 0]
    exact hc.2.2.2.2.2.2.2.1
  let : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩
  have hflux (i : Fin d) : flux A (fun z => affine l 0 z + χstar l 0 z) i y 0 = H l i 0 0 := by
    have h := congrArg (fun T : Coeff d 1 => T 0 i l 0 0) hH
    rw [hs] at h ⊢
    simp only [effective, Matrix.of_apply, adjoint, Matrix.transpose_apply, Pi.zero_apply, add_zero,
      average] at h ⊢
    dsimp only [A] at h ⊢
    have ht : (torus d).real Set.univ = 1 := by simp [Measure.real, (TorusQuotientMeasure.proof d).2]
    simp only [identity_affine_flux, integral_const, ht, one_smul] at h ⊢
    exact h
  apply PiLp.ext
  intro β
  have hβ : β = 0 := Subsingleton.elim _ _
  subst β
  rw [neumannLiftDatum, coefficient_adjoint a 0, hA]
  simp [vec, hflux]

private theorem neumannLiftDatum_mode {a : Point d → ℝ} {η : ℝ}
    {χstar : Corrector d 1} {H : Tensor d 1}
    (hs : SmoothCoefficients (denseCoefficient a η))
    (hc : IsCorrector (denseCoefficient a η) χstar)
    (n : Point d) (l : Fin d) {j : PhaseMode d} (hj : j ≠ 0) :
    phaseSlice (neumannLiftDatum (denseCoefficient a η) H χstar n l 0) j 0 =
      -∑ i, (n i : ℂ) *
        phaseSlice (cellFluxArray (denseCoefficient a η) χstar l 0) j (i, 0) := by
  let A := denseCoefficient a η
  let F i := flux A (fun z => affine l 0 z + χstar l 0 z) i
  have hF (i : Fin d) : TorusSmooth (F i) :=
    corrected_flux_smooth CellAffineReduction.proof hs hc i l 0
  have hs' (i : Fin d) :
      TorusSmooth (fun y => (n i : ℂ) * ((H l i 0 0 : ℂ) - (F i y 0 : ℂ))) := by
    refine ⟨contDiff_const.mul (contDiff_const.sub (Complex.ofRealCLM.contDiff.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff.comp (hF i).1))), ?_⟩
    intro y z
    exact congrArg (fun v : Value 1 => (n i : ℂ) * ((H l i 0 0 : ℂ) - (v 0 : ℂ))) ((hF i).2 y z)
  change cellCoeff (fun y => (neumannLiftDatum A H χstar n l 0 y 0 : ℂ)) j = _
  have hpt (y : Point d) : (neumannLiftDatum A H χstar n l 0 y 0 : ℂ) =
      ∑ i, (n i : ℂ) * ((H l i 0 0 : ℂ) - (F i y 0 : ℂ)) := by
    simp only [neumannLiftDatum, vec, PiLp.toLp_apply, coefficient_adjoint, A, F, Complex.ofReal_sum,
      Complex.ofReal_mul, Complex.ofReal_sub]
  simp_rw [hpt]
  rw [RegShifted.coeff_sum Finset.univ _ hs', ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hH : TorusSmooth (fun _ : Point d => (H l i 0 0 : ℂ)) := ⟨contDiff_const, fun _ _ => rfl⟩
  have hF' : TorusSmooth (fun y => -(F i y 0 : ℂ)) := by
    refine ⟨(Complex.ofRealCLM.contDiff.comp ((EuclideanSpace.proj (𝕜 := ℝ) (ι :=
        Fin 1) 0).contDiff.comp (hF i).1)).neg,
      fun y z => ?_⟩
    exact congrArg (fun v : Value 1 => -(v 0 : ℂ)) ((hF i).2 y z)
  have hmul (g : Point d → ℂ) (r : ℂ) :
      cellCoeff (fun y => r * g y) j = r * cellCoeff g j := by
    unfold cellCoeff average
    simp only [mul_left_comm (cellCharacter (-j) _) r _, integral_const_mul]
  rw [hmul]
  simp_rw [sub_eq_add_neg]
  rw [RegShifted.coeff_add hH hF', RegShifted.coeff_const, ite_eq_right hj, zero_add]
  have hneg : cellCoeff (fun y => -(F i y 0 : ℂ)) j = -cellCoeff (fun y => (F i y 0 : ℂ)) j := by
    unfold cellCoeff average
    simp only [mul_neg, integral_neg]
  rw [hneg, mul_neg]
  rfl

/-- The first variation of the prescribed Neumann flux at a tangent normal,
evaluated at a nonzero parallel frequency. -/
public theorem neumann_test_flux_firstVariation {a : Point d → ℝ} (ha : TorusSmooth a)
    {χstar : ℝ → Corrector d 1} {H : ℝ → Tensor d 1}
    (hc : ∀ᶠ η in 𝓝 0, IsCorrector (denseCoefficient a η) (χstar η))
    {j : PhaseMode d} (hj : j ≠ 0) (l : Fin d) {ω : Point d}
    (hω : inner ℝ (phaseFreq j) ω = 0) :
    HasDerivAt (fun η => phaseSlice (neumannLiftDatum (denseCoefficient a η) (H η) (χstar η) ω l 0) j 0)
      (-(ω l : ℂ) * cellCoeff (fun y => (a y : ℂ)) j) 0 := by
  classical
  let q := phaseFreq j
  let T (η : ℝ) i := phaseSlice (cellFluxArray (denseCoefficient a η) (χstar η) l 0) j (i, 0)
  let D i := (((if i = l then 1 else 0) - ((q i * q l / ‖q‖ ^ 2 : ℝ) : ℂ))) *
    cellCoeff (fun y => (a y : ℂ)) j
  have h (i : Fin d) : HasDerivAt (fun η => T η i) (D i) 0 := cell_flux_firstVariation ha hc l i hj
  have hs := (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    (h i).const_mul (ω i : ℂ))).neg
  have heq :
      (fun η => phaseSlice (neumannLiftDatum (denseCoefficient a η) (H η) (χstar η) ω l 0) j 0) =ᶠ[𝓝 0]
      (fun η => -∑ i, (ω i : ℂ) * T η i) :=
    hc.mono fun η hη => neumannLiftDatum_mode (coefficient_smooth ha η) hη ω l hj
  apply (hs.congr_of_eventuallyEq heq).congr_deriv
  have horth : (∑ i, (ω i : ℂ) * (q i : ℂ)) = 0 := by
    have hor : ∑ i, ω i * q i = 0 := by simpa [q, PiLp.inner_apply, RCLike.inner_apply] using hω
    exact_mod_cast hor
  let a₀ := cellCoeff (fun y => (a y : ℂ)) j
  change -(∑ i, (ω i : ℂ) * D i) = -(ω l : ℂ) * a₀
  have hsum (i : Fin d) : (ω i : ℂ) * D i =
      (if i = l then (ω i : ℂ) * a₀ else 0) -
        (ω i : ℂ) * (q i : ℂ) * ((q l / ‖q‖ ^ 2 : ℝ) : ℂ) * a₀ := by
    dsimp only [D]
    simp only [Complex.ofReal_mul, div_eq_mul_inv]
    split_ifs <;> ring
  simp_rw [hsum]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), ← Finset.sum_mul,
    ← Finset.sum_mul, horth, zero_mul, zero_mul, sub_zero, neg_mul]

private theorem lift_test_mode_derivative {b : ℝ → Fin d → Fin d → Field d 1}
    {w₀ : Fin d → Fin d → Field d 1}
    (hb : ∀ η i j, TorusSmooth (b η i j)) (hw : ∀ i j, TorusSmooth (w₀ i j))
    (h : ∀ i j k, HasDerivAt (fun η => phaseSlice (b η i j) k) (phaseSlice (w₀ i j) k) 0)
    (ω : Point d) (j : PhaseMode d) :
    HasDerivAt (fun η => phaseSlice (liftTangentDatum ω (b η)) j 0)
      (phaseSlice (liftTangentDatum ω w₀) j 0) 0 := by
  let K : PhaseGrad d 1 →L[ℝ] ℂ :=
    ((EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 1) 0).comp
      ((Complex.I • ContinuousLinearMap.id ℂ _) ∘L phaseContractCLM (phaseFreq j))).restrictScalars ℝ
  have hder (i l : Fin d) : HasDerivAt
      (fun η => phaseNormal (tangent ω i l) (phaseSlice (b η i l) j))
      (phaseNormal (tangent ω i l) (phaseSlice (w₀ i l) j)) 0 :=
    ((normalMap (tangent ω i l)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      0 (h i l j)
  have hT : HasDerivAt (fun η => tangentArray ω (b η) j) (tangentArray ω w₀ j) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun l _ => hder i l
  have hK (w : Fin d → Fin d → Field d 1) (hw' : ∀ i l, TorusSmooth (w i l)) :
      K (tangentArray ω w j) = phaseSlice (liftTangentDatum ω w) j 0 := by
    rw [liftTangentDatum_slice ω hw']
    simp [K, phaseContractCLM_apply]
  refine ((K.hasFDerivAt.comp_hasDerivAt 0 hT).congr_deriv (hK w₀ hw)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun η => (hK (b η) (hb η)).symm

/-- The differentiated test gives the fraction in the Neumann first variation. -/
public theorem neumann_test_parallel_contraction {a : Point d → ℝ} (ha : TorusSmooth a)
    {χstar : ℝ → Corrector d 1} {H : ℝ → Tensor d 1}
    (hc : ∀ᶠ η in 𝓝 0, IsCorrector (denseCoefficient a η) (χstar η))
    {k : PhaseMode d} (hk : k ≠ 0) {c : ℤ} (hc₀ : c ≠ 0)
    (l : Fin d) {ω : Point d} (hω : ‖ω‖ = 1) (ho : inner ℝ (direction k) ω = 0)
    {b : ℝ → Fin d → Fin d → Field d 1}
    {w₀ : Fin d → Fin d → Field d 1}
    (hb : ∀ η i j, TorusSmooth (b η i j)) (hw : ∀ i j, TorusSmooth (w₀ i j))
    (hder : ∀ i j k, HasDerivAt (fun η => phaseSlice (b η i j) k) (phaseSlice (w₀ i j) k) 0)
    (hf : ∀ᶠ η in 𝓝 0, ∀ n θ, ‖n‖ = 1 →
      liftTangentDatum n (b η) θ = neumannLiftDatum (denseCoefficient a η) (H η) (χstar η) n l 0 θ) :
    let r := (c : ℝ) * (2 * Real.pi * ‖lattice k‖)
    phaseContract ω (tangentArray (direction k) w₀ (c • k)) 0 =
      -Complex.I * ((ω l / r : ℝ) : ℂ) * cellCoeff (fun y => (a y : ℂ)) (c • k) := by
  intro r
  let j := c • k
  have hj : j ≠ 0 := fun h => hc₀ ((RegSlowBlock.smul_mode_injective hk) (h.trans (zero_smul ℤ k).symm))
  have hr : r ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hc₀)
    (mul_ne_zero (by positivity) (by have := Ball.lattice_norm_ge hk; positivity))
  have hj' : phaseFreq j = r • direction k := by rw [BallSlope.slow_frequency c hk, smul_smul]
  have hωj : inner ℝ (phaseFreq j) ω = 0 := by rw [hj', real_inner_smul_left, ho, mul_zero]
  have h := lift_test_mode_derivative hb hw hder ω j
  have h' := neumann_test_flux_firstVariation (H := H) ha hc hj l hωj
  have heq : (fun η => phaseSlice (liftTangentDatum ω (b η)) j 0) =ᶠ[𝓝 0]
      (fun η => phaseSlice (neumannLiftDatum (denseCoefficient a η) (H η) (χstar η) ω l 0) j 0) :=
    hf.mono fun η hη => congrArg (fun g : Field d 1 => phaseSlice g j 0) (funext fun θ => hη ω θ hω)
  have hval := (h.congr_of_eventuallyEq heq.symm).unique h'
  rw [liftTangentDatum_slice ω hw, hj', tangent_contract_swap (r • direction k) ω w₀,
    tangent_contract_scale, smul_neg, PiLp.neg_apply, smul_smul, PiLp.smul_apply, smul_eq_mul] at hval
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  apply (mul_right_inj' (mul_ne_zero Complex.I_ne_zero hr')).mp
  rw [show (Complex.I * (r : ℂ)) * phaseContract ω (tangentArray (direction k) w₀ j) 0 =
    (ω l : ℂ) * cellCoeff (fun y => (a y : ℂ)) j from neg_inj.mp (by simpa only [neg_mul] using hval)]
  push_cast
  field_simp [hr']
  linear_combination ((ω l : ℂ) * cellCoeff (fun y => (a y : ℂ)) j) * Complex.I_sq

end BoundaryLayers.DenseKinks
