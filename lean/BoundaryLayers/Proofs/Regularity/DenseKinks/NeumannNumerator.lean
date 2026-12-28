/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.DenseKinks.NeumannFamilies
public import BoundaryLayers.Proofs.Regularity.DenseKinks.NeumannVariation
import all BoundaryLayers.Defs.Phase.Spectrum
import BoundaryLayers.Proofs.Regularity.DenseKinks.NeumannCurrent
import BoundaryLayers.Proofs.Regularity.DenseKinks.NeumannTestDerivative
import BoundaryLayers.Proofs.Regularity.DenseKinks.IdentityCurrent
import BoundaryLayers.Proofs.Regularity.DenseKinks.LayerLinearity
import BoundaryLayers.Proofs.Regularity.BallSlope.Geometry
import BoundaryLayers.Proofs.Regularity.RationalLimit.Geometry
import all BoundaryLayers.Proofs.Regularity.CellAnalytic.Main

/-! Analyticity and first variation of the quadratic Neumann numerator. -/

open Filter Set ContinuousLinearMap MeasureTheory
open scoped Topology BigOperators

noncomputable section

namespace BoundaryLayers.DenseKinks

variable {d : ℕ}

/-- The numerator after extraction of the scalar inverse symbol. -/
@[expose] public def neumannNumerator (k : PhaseMode d)
    (J J' : Point d → Vec (Fin d × Fin 1)) (ω e : Point d) : ℝ :=
  weightedPair k (fun j => phaseContract ω (phaseSlice J' j))
    (fun j => phaseContract e (phaseSlice J j))

private theorem numerator_congr_current {k : PhaseMode d}
    {J B C : Point d → Vec (Fin d × Fin 1)} {ω e : Point d}
    (h : ∀ c : ℤ, c ≠ 0 →
      phaseContract ω (phaseSlice B (c • k)) = phaseContract ω (phaseSlice C (c • k))) :
    neumannNumerator k J B ω e = neumannNumerator k J C ω e := by
  unfold neumannNumerator weightedPair
  apply tsum_congr
  intro c
  by_cases hc : c = 0
  · subst c
    simp only [zero_smul, Ball.phaseFreq_zero, norm_zero, zero_mul]
  · simp only [h c hc]

private theorem lift_neumann_scale_change {b z w : Fin d → Fin d → Field d 1}
    {r : ℝ} {n : Point d}
    (hzs : ∀ i j, TorusSmooth (z i j)) (hws : ∀ i j, TorusSmooth (w i j))
    (h : ∀ i j θ, b i j θ - z i j θ = r • w i j θ)
    (hz : liftTangentDatum n z = 0) :
    liftTangentDatum n b = liftTangentDatum n (fun i j θ => r • w i j θ) := by
  have heq : b = fun i j θ => z i j θ + r • w i j θ := by
    funext i j θ
    rw [← h]
    abel
  funext θ
  conv_lhs => rw [heq]
  unfold liftTangentDatum
  have hd (i j : Fin d) : fderiv ℝ (fun y => z i j y + r • w i j y) θ =
      fderiv ℝ (z i j) θ + fderiv ℝ (fun y => r • w i j y) θ :=
    fderiv_fun_add ((hzs i j).1.differentiable (by simp) θ)
      (((hws i j).1.const_smul r).differentiable (by simp) θ)
  simp_rw [hd, add_apply, Finset.sum_add_distrib]
  change liftTangentDatum n z θ + _ = _
  rw [hz]
  exact zero_add _

private theorem current_slice_smul (r : ℝ) (J : Point d → Vec (Fin d × Fin 1))
    (j : PhaseMode d) : phaseSlice (fun θ => r • J θ) j = (r : ℂ) • phaseSlice J j := by
  apply PiLp.ext
  intro p
  simp only [phaseSlice, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul,
    cellCoeff, average, mul_left_comm (cellCharacter (-j) _) (r : ℂ), integral_const_mul]

/-- A fixed choice of current families determines a quadratic numerator, analytic
in the parameter on the ellipticity interval, with the stated bilinear first variation. -/
public theorem neumann_numerator_families
    (hL : RegRationalLayer.Stmt) (hC : RegCellAnalytic.Stmt) (hA : RegTailAnalytic.Stmt)
    {D : ℕ} (hD : 1 ≤ D) {a : Point (D + 1) → ℝ} (ha : TorusSmooth a)
    (u : Point (D + 1)) {S : ℝ} (hS : ∀ y, |a y| ≤ S)
    {k : PhaseMode (D + 1)} (hk : PrimitiveVector k)
    {χ χstar : ℝ → Corrector (D + 1) 1} {H : ℝ → Tensor (D + 1) 1}
    (hc : ∀ η ∈ parameterInterval S, HasCells (denseCoefficient a η) (χ η) (χstar η) (H η))
    (l : Fin (D + 1)) :
    ∃ (b : ℝ → Fin (D + 1) → Fin (D + 1) → Field (D + 1) 1)
      (J J' : ℝ → Point (D + 1) → Vec (Fin (D + 1) × Fin 1)),
      (∀ η i j, TorusSmooth (b η i j)) ∧
      (∀ η ∈ parameterInterval S, ∀ n θ, ‖n‖ = 1 →
        liftTangentDatum n (b η) θ = neumannLiftDatum (denseCoefficient a η) (H η) (χstar η) n l 0 θ) ∧
      (∀ η ∈ parameterInterval S,
        LayerCurrent (denseCoefficient a η) (direction k) (neumannProfile a u) (J η) ∧
        LayerCurrent (denseCoefficient a η) (direction k) (b η) (J' η)) ∧
      ∀ ω, ‖ω‖ = 1 → inner ℝ (direction k) ω = 0 →
        ∀ e, inner ℝ (direction k) e = 0 →
          AnalyticOnNhd ℝ (fun η => neumannNumerator k (J η) (J' η) ω e) (parameterInterval S) ∧
          HasDerivAt (fun η => neumannNumerator k (J η) (J' η) ω e)
            (ω l * inner ℝ e u * variationSum a k) 0 ∧
          neumannNumerator k (J 0) (J' 0) ω e = 0 := by
  classical
  let I := parameterInterval S
  let A := denseCoefficient a
  let ν := direction k
  have hν := RationalLimit.direction_norm hk.1
  have h0 : (0 : ℝ) ∈ I := parameter_zero S
  have hlocal (η₀ : ℝ) (hη₀ : η₀ ∈ I) := local_neumann_test hC hD ha hS hc hη₀ l
  have hbex (η : I) : ∃ b : Fin (D + 1) → Fin (D + 1) → Field (D + 1) 1,
      (∀ i j, TorusSmooth (b i j)) ∧ ∀ n θ, ‖n‖ = 1 →
        liftTangentDatum n b θ = neumannLiftDatum (A η) (H η) (χstar η) n l 0 θ := by
    obtain ⟨b, hs, _, hb⟩ := hlocal η η.property
    exact ⟨b η, hs η, hb.self_of_nhds⟩
  choose b₀ hbs hbf using hbex
  let b (η : ℝ) : Fin (D + 1) → Fin (D + 1) → Field (D + 1) 1 :=
    if h : η ∈ I then b₀ ⟨η, h⟩ else 0
  have hb (η : ℝ) (i j : Fin (D + 1)) : TorusSmooth (b η i j) := by
    by_cases h : η ∈ I
    · simpa only [b, dite_eq_left h] using hbs ⟨η, h⟩ i j
    · simp only [b, dite_eq_right h]
      exact ⟨contDiff_const, fun _ _ => rfl⟩
  have hb' (η : ℝ) (hη : η ∈ I) (n : Point (D + 1)) (hn : ‖n‖ = 1) :
      liftTangentDatum n (b η) = neumannLiftDatum (A η) (H η) (χstar η) n l 0 := by
    funext θ
    simpa only [b, dite_eq_left hη] using hbf ⟨η, hη⟩ n θ hn
  obtain ⟨J, hJ, hJan⟩ := local_neumann_currents hL hA hD ha hS hk
    (fun _ => neumannProfile_smooth ha u)
  obtain ⟨J', hJ', _⟩ := local_neumann_currents hL hA hD ha hS hk hb
  have hJanalytic (η₀ : ℝ) (hη₀ : η₀ ∈ I) :=
    hJan η₀ hη₀ fun i j => analyticFamily_constant (neumannProfile_smooth ha u i j) η₀
  refine ⟨b, J, J', hb, fun η hη n θ hn => congrFun (hb' η hη n hn) θ,
    fun η hη => ⟨hJ η hη, hJ' η hη⟩, ?_⟩
  intro ω hω ho e he
  let F : ℝ → ℝ := fun η => neumannNumerator k (J η) (J' η) ω e
  have hFanalytic : AnalyticOnNhd ℝ F I := by
    intro η₀ hη₀
    obtain ⟨B, hB, hBan, hBflux⟩ := hlocal η₀ hη₀
    obtain ⟨K, hK, hKan⟩ := local_neumann_currents hL hA hD ha hS hk hB
    have hPa := analyticFamily_map (hKan η₀ hη₀ hBan) (phaseContractCLM ω)
    have hPb := analyticFamily_map (hJanalytic η₀ hη₀) (phaseContractCLM e)
    have hPair : AnalyticAt ℝ (fun η => neumannNumerator k (J η) (K η) ω e) η₀ :=
      weightedPair_analytic hk.1
        (by simpa only [phaseContractCLM_apply] using hPa)
        (by simpa only [phaseContractCLM_apply] using hPb)
    apply hPair.congr
    have hi : ∀ᶠ η in 𝓝 η₀, η ∈ I := (parameter_open S).mem_nhds hη₀
    filter_upwards [hi, hBflux] with η hη hBη
    apply numerator_congr_current
    intro c hc₀
    exact layer_current_from_flux (coefficient_smooth ha η) (coefficient_elliptic hS hη)
      hk.1 hc₀ ω (hB η) (hb η)
      ((funext (fun θ => hBη ν θ hν)).trans (hb' η hη ν hν).symm)
      ((funext (fun θ => hBη ω θ hω)).trans (hb' η hη ω hω).symm) (hK η hη) (hJ' η hη)
  obtain ⟨B, hB, hBan, hBflux⟩ := hlocal 0 h0
  obtain ⟨W, hW, hWan, hWscale, hWder⟩ := divide_neumann_test hB hBan
  obtain ⟨K, hK, hKan⟩ := local_neumann_currents hL hA hD ha hS hk hW
  have hKanalytic := hKan 0 h0 hWan
  have hzero (n : Point (D + 1)) (hn : ‖n‖ = 1) : liftTangentDatum n (B 0) = 0 := by
    funext θ
    rw [hBflux.self_of_nhds n θ hn, identity_neumannLiftDatum_zero (hc 0 h0)]
    rfl
  have hfact : ∀ᶠ η in 𝓝 0, ∀ c : ℤ, c ≠ 0 →
      phaseContract ω (phaseSlice (J' η) (c • k)) =
        η • phaseContract ω (phaseSlice (K η) (c • k)) := by
    have hi : ∀ᶠ η in 𝓝 0, η ∈ I := (parameter_open S).mem_nhds h0
    filter_upwards [hi, hBflux] with η hη hBη c hc₀
    have hcompare (n : Point (D + 1)) (hn : ‖n‖ = 1) :
        liftTangentDatum n (b η) = liftTangentDatum n (fun i j θ => η • W η i j θ) := by
      rw [hb' η hη n hn, ← funext (fun θ => hBη n θ hn)]
      exact lift_neumann_scale_change (hB 0) (hW η) (hWscale η) (hzero n hn)
    have hscale := layerCurrent_scale (coefficient_smooth ha η) (hW η) (hK η hη) η
    have hscaled (i j : Fin (D + 1)) : TorusSmooth (fun θ => η • W η i j θ) :=
      ⟨(hW η i j).1.const_smul _, fun x z => congrArg (η • ·) ((hW η i j).2 x z)⟩
    rw [layer_current_from_flux (coefficient_smooth ha η) (coefficient_elliptic hS hη)
      hk.1 hc₀ ω (hb η) hscaled (hcompare ν hν) (hcompare ω hω) (hJ' η hη) hscale,
      current_slice_smul]
    simp only [← phaseContractCLM_apply, map_smul, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  have hN₀ (c : ℤ) (hc₀ : c ≠ 0) :
      phaseContract ω (phaseSlice (K 0) (c • k)) 0 = -Complex.I *
        ((ω l / ((c : ℝ) * (2 * Real.pi * ‖lattice k‖)) : ℝ) : ℂ) *
          cellCoeff (fun y => (a y : ℂ)) (c • k) := by
    have hpar : project ν (phaseFreq (c • k)) = 0 := by
      rw [BallSlope.slow_frequency c hk.1]
      simp [ν, project, real_inner_smul_right, hν, smul_smul]
    have hid : A 0 = Kink.isotropic (fun _ : Point (D + 1) => 1) := by simp [A, denseCoefficient]
    rw [identity_current_slice hk.1 (hW 0) (hid ▸ hK 0 h0) c hpar]
    have hi : ∀ᶠ η in 𝓝 0, η ∈ I := (parameter_open S).mem_nhds h0
    exact neumann_test_parallel_contraction ha
      (hi.mono fun η hη => (coefficient_adjoint a η) ▸ (hc η hη).2.1)
      hk.1 hc₀ l hω ho hB (hW 0) hWder hBflux
  have hM₀ (c : ℤ) (_ : c ≠ 0) :
      phaseContract e (phaseSlice (J 0) (c • k)) 0 = -Complex.I *
        ((((c : ℝ) * (2 * Real.pi * ‖lattice k‖)) * inner ℝ e u : ℝ) : ℂ) *
          cellCoeff (fun y => (a y : ℂ)) (c • k) := by
    have hpar : project ν (phaseFreq (c • k)) = 0 := by
      rw [BallSlope.slow_frequency c hk.1]
      simp [ν, project, real_inner_smul_right, hν, smul_smul]
    have hid : A 0 = Kink.isotropic (fun _ : Point (D + 1) => 1) := by simp [A, denseCoefficient]
    rw [identity_current_slice hk.1 (neumannProfile_smooth ha u) (hid ▸ hJ 0 h0) c hpar]
    simp only [neumann_input_parallel ha u hk.1 c he, Complex.ofReal_mul, mul_assoc]
  have hKω : AnalyticFamily 0 (fun η j => phaseContract ω (phaseSlice (K η) j)) := by
    simpa only [phaseContractCLM_apply] using analyticFamily_map hKanalytic (phaseContractCLM ω)
  have hJe : AnalyticFamily 0 (fun η j => phaseContract e (phaseSlice (J η) j)) := by
    simpa only [phaseContractCLM_apply] using analyticFamily_map (hJanalytic 0 h0) (phaseContractCLM e)
  have hP := weightedPair_firstVariation (k := k) hk.1 hKω hJe
    (X := fun η j => η • phaseContract ω (phaseSlice (K η) j)) (Eventually.of_forall fun _ _ => rfl)
  have hEq : F =ᶠ[𝓝 0]
      (fun η => weightedPair k (fun j => η • phaseContract ω (phaseSlice (K η) j))
        (fun j => phaseContract e (phaseSlice (J η) j))) := by
    filter_upwards [hfact] with η hη
    unfold F neumannNumerator weightedPair
    apply tsum_congr
    intro c
    by_cases hc₀ : c = 0
    · subst c
      simp only [zero_smul, Ball.phaseFreq_zero, norm_zero, zero_mul]
    · simp only [hη c hc₀]
  refine ⟨hFanalytic, ?_, ?_⟩
  · have hD := (hP.congr_of_eventuallyEq hEq).congr_deriv
      (neumann_variation_formula a (ω l) (inner ℝ e u) hk.1 hN₀ hM₀)
    exact hD
  · change F 0 = 0
    rw [hEq.self_of_nhds]
    unfold weightedPair
    simp

end BoundaryLayers.DenseKinks
