/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.DenseKinks.DirichletInput
public import BoundaryLayers.Proofs.Regularity.DenseKinks.EnergySeries
public import BoundaryLayers.Proofs.Regularity.DenseKinks.CellVariation
import all BoundaryLayers.Proofs.Regularity.CellAnalytic.Main
import all BoundaryLayers.Proofs.Regularity.Symbol.Exact
import all BoundaryLayers.Proofs.Regularity.DenseKinks.CellVariation
import all BoundaryLayers.Proofs.Regularity.BallExact.Exact

/-! The analytic Dirichlet test divided by its vanishing parameter. -/

open MeasureTheory Filter Set ContinuousLinearMap
open scoped Topology BigOperators

noncomputable section

namespace BoundaryLayers.DenseKinks

variable {d : ℕ}

/-- The Dirichlet test at the fixed normal. -/
@[expose] public def dirichletTest (ν : Point d) (χ : Corrector d 1) : Field d 1 :=
  fun θ => -∑ l, ν l • χ l 0 θ

public theorem dirichletTest_smooth (ν : Point d) {χ : Corrector d 1}
    (hχ : ∀ l, TorusSmooth (χ l 0)) : TorusSmooth (dirichletTest ν χ) := by
  refine ⟨(ContDiff.sum (fun i _ => (hχ i).1.const_smul (ν i))).neg, ?_⟩
  intro y z
  simp only [dirichletTest, fun i => (hχ i).2 y z]

private theorem dirichletTest_slice (ν : Point d) {χ : Corrector d 1}
    (hχ : ∀ l, TorusSmooth (χ l 0)) (j : PhaseMode d) :
    phaseSlice (dirichletTest ν χ) j = -∑ l, (ν l : ℂ) • phaseSlice (χ l 0) j := by
  apply PiLp.ext
  intro α
  change cellCoeff (fun θ => ((-(∑ l, ν l • χ l 0 θ) α : ℝ) : ℂ)) j = _
  simp only [PiLp.neg_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    Complex.ofReal_neg, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [show ∀ f : Point d → ℂ, cellCoeff (fun y => -f y) j = -cellCoeff f j from
    fun f => by simp only [cellCoeff, average, mul_neg, integral_neg]]
  have hs (i : Fin d) : TorusSmooth (fun θ => (ν i : ℂ) * (χ i 0 θ α : ℂ)) := by
    refine ⟨?_, fun y z => congrArg (fun v : Value 1 => (ν i : ℂ) * (v α : ℂ)) ((hχ i).2 y z)⟩
    exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.comp (hχ i).1))
  rw [RegShifted.coeff_sum Finset.univ _ hs]
  simp only [phaseSlice, PiLp.toLp_apply, cellCoeff, average, mul_left_comm (cellCharacter (-j) _) _ _,
      integral_const_mul]

public theorem dirichletTest_analytic (ν : Point d) {χ : ℝ → Corrector d 1} {η₀ : ℝ}
    (hs : ∀ η l, TorusSmooth (χ η l 0))
    (ha : ∀ l, AnalyticFamily η₀ (fun η => phaseSlice (χ η l 0))) :
    AnalyticFamily η₀ (fun η => phaseSlice (dirichletTest ν (χ η))) := by
  classical
  intro s
  choose B hB hrep using fun l => ha l s
  let X : ℝ → PhaseSeq d (PhaseVec (Fin 1)) := fun η => -∑ l, ν l • B l η
  refine ⟨X, (Finset.analyticAt_fun_sum Finset.univ fun l _ =>
    (hB l).const_smul (c := ν l)).neg, ?_⟩
  have hrep' := Filter.eventually_all.mpr hrep
  filter_upwards [hrep'] with η hη j
  rw [dirichletTest_slice ν (hs η) j]
  simp only [X, lp.coeFn_neg, Pi.neg_apply, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul,
    Pi.smul_apply, hη, smul_neg, Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_comm]
    rfl

private theorem identity_cell_slice {χ : Corrector d 1}
    (hχ : IsCorrector (Kink.isotropic (fun _ : Point d => 1)) χ) (l : Fin d) (j : PhaseMode d) :
    phaseSlice (χ l 0) j = 0 := by
  by_cases hj : j = 0
  · subst j
    apply PiLp.ext
    intro a
    rw [CellAnalytic.slice_mean (hχ l 0).2.2.1, (hχ l 0).2.2.2.1]
    simp
  · obtain ⟨Y, hY, _, hdiv, _⟩ := CellAnalytic.weighted_cell_field _
      χ one_pos (ContinuousLinearMap.id ℂ _)
      (isotropic_smooth ⟨contDiff_const, fun _ _ => rfl⟩) identity_kernel_rep hχ l 0
    specialize hdiv j
    rw [id_apply, hY j hj] at hdiv
    simp only [phaseWeight, zpow_zero, one_smul] at hdiv
    rw [← phaseContractCLM_apply, map_smul, phaseContractCLM_apply, BallExact.contract_normal,
      real_inner_self_eq_norm_sq, smul_smul] at hdiv
    have hpos := CellAnalytic.freq_lower hj
    exact (smul_eq_zero.mp hdiv).resolve_left (mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr (by positivity)))

/-- The divided Dirichlet test is analytic at zero in every Sobolev norm. -/
public theorem dirichletTest_divided {a : Point d → ℝ} (ha : TorusSmooth a)
    (ν : Point d) {χ : ℝ → Corrector d 1}
    (hc : ∀ᶠ η in 𝓝 0, IsCorrector (denseCoefficient a η) (χ η))
    (hs : ∀ η l, TorusSmooth (χ η l 0))
    (hχ : ∀ l, AnalyticFamily 0 (fun η => phaseSlice (χ η l 0))) :
    ∃ f : ℝ → Field d 1, (∀ η, TorusSmooth (f η)) ∧
      AnalyticFamily 0 (fun η => phaseSlice (f η)) ∧
      (∀ η, dirichletTest ν (χ η) = fun θ => η • f η θ) ∧
      (∀ j : PhaseMode d, j ≠ 0 → phaseSlice (f 0) j 0 =
        -Complex.I * ((inner ℝ ν (phaseFreq j) / ‖phaseFreq j‖ ^ 2 : ℝ) : ℂ) *
          cellCoeff (fun y => (a y : ℂ)) j) := by
  classical
  obtain ⟨p, hp, hp0, hpj⟩ := dirichlet_test_variation_exists ha ν
  let f : ℝ → Field d 1 := fun η => if η = 0 then p else fun θ => η⁻¹ • dirichletTest ν (χ η) θ
  have hzero : ∀ j, phaseSlice (dirichletTest ν (χ 0)) j = 0 := by
    have hc0 := hc.self_of_nhds
    have hcid : IsCorrector (Kink.isotropic (fun _ : Point d => 1)) (χ 0) := by
      simpa [denseCoefficient] using hc0
    intro j
    rw [dirichletTest_slice ν (hs 0) j]
    simp [fun l => identity_cell_slice hcid l j]
  have hfield : dirichletTest ν (χ 0) = 0 := by
    funext y
    apply PiLp.ext
    intro α
    have hs' : TorusSmooth (fun θ => (dirichletTest ν (χ 0) θ α : ℂ)) :=
      ⟨Complex.ofRealCLM.contDiff.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) α).contDiff.comp (dirichletTest_smooth ν (hs 0)).1),
        fun z j => congrArg (fun v : Value 1 => (v α : ℂ)) ((dirichletTest_smooth ν (hs 0)).2 z j)⟩
    have hh := TorusFourierInversion.proof d _ hs' y
    have hz (j : PhaseMode d) :
        cellCoeff (fun θ => (dirichletTest ν (χ 0) θ α : ℂ)) j = 0 :=
      congrArg (fun v : PhaseVec (Fin 1) => v α) (hzero j)
    simp only [hz, zero_mul] at hh
    have h := hh.unique (hasSum_zero : HasSum (fun _ : PhaseMode d => (0 : ℂ)) 0)
    exact_mod_cast h
  have hder' (j : PhaseMode d) (β : Fin 1) :
      HasDerivAt (fun η => phaseSlice (dirichletTest ν (χ η)) j β)
        (phaseSlice p j β) 0 := by
    have hb : β = 0 := Subsingleton.elim _ _
    subst β
    by_cases hj : j = 0
    · subst j
      have h0 : (fun η => phaseSlice (dirichletTest ν (χ η)) 0 0) =ᶠ[𝓝 0] (fun _ => (0 : ℂ)) :=
        hc.mono fun η hη => by
          have hm (l : Fin d) : phaseSlice (χ η l 0) 0 = 0 := by
            apply PiLp.ext
            intro i
            rw [CellAnalytic.slice_mean (hη l 0).2.2.1, (hη l 0).2.2.2.1]
            simp
          change phaseSlice (dirichletTest ν (χ η)) 0 0 = 0
          rw [dirichletTest_slice ν (hs η) 0]
          simp [hm]
      rw [hp0]
      exact (hasDerivAt_const 0 (0 : ℂ)).congr_of_eventuallyEq h0
    · have hmode := (HasDerivAt.fun_sum (u := Finset.univ) (fun l _ =>
        (cell_mode_firstVariation ha hc l hj).const_smul (ν l))).neg
      have heq : (fun η => phaseSlice (dirichletTest ν (χ η)) j 0) =
          fun η => -∑ l : Fin d, ν l • phaseSlice (χ η l 0) j 0 := by
        funext η
        rw [dirichletTest_slice ν (hs η) j]
        simp [Complex.real_smul]
      rw [heq]
      refine hmode.congr_deriv ?_
      rw [hpj j hj]
      simp only [Complex.real_smul, div_eq_mul_inv, Complex.ofReal_mul,
        Complex.ofReal_sum, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
  have hder (j : PhaseMode d) :
      HasDerivAt (fun η => phaseSlice (dirichletTest ν (χ η)) j) (phaseSlice p j) 0 := by
    let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℂ)).symm.toContinuousLinearMap
    exact E.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_pi.mpr (hder' j))
  have hAn := analyticFamily_divide (dirichletTest_analytic ν hs hχ) (funext hzero) hder
  refine ⟨f, fun η => ?_, ?_, fun η => ?_, fun j hj => ?_⟩
  · by_cases hη : η = 0
    · simpa [f, hη] using hp
    · simpa only [f, ite_eq_right hη] using
        (show TorusSmooth (fun θ => η⁻¹ • dirichletTest ν (χ η) θ) from
          ⟨(dirichletTest_smooth ν (hs η)).1.const_smul _, fun x j =>
            congrArg (η⁻¹ • ·) ((dirichletTest_smooth ν (hs η)).2 x j)⟩)
  · convert hAn using 1
    funext η j
    by_cases hη : η = 0
    · simp [f, hη]
    · simp only [f, ite_eq_right hη, CellAnalytic.slice_smul]
      exact (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm
  · funext θ
    by_cases hη : η = 0
    · rw [hη, hfield, zero_smul]
      rfl
    · simp only [f, ite_eq_right hη, smul_smul, mul_inv_cancel₀ hη, one_smul]
  · simpa [f] using hpj j hj

end BoundaryLayers.DenseKinks
