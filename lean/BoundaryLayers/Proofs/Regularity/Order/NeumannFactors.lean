/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Order.Interfaces
import all BoundaryLayers.Proofs.Regularity.KernelNeumann.Main
import all BoundaryLayers.Proofs.Regularity.Order.Budgets

/-! Finite orders for the Neumann inputs and smooth factors. -/

open Filter Set Topology
open scoped ContDiff ENNReal Matrix.Norms.Elementwise

noncomputable section

namespace BoundaryLayers.Order

open KernelNeumann

variable {d m : ℕ}

theorem neumann_cell_bounds (d m : ℕ) (ell : ℝ) (hell : 0 < ell) :
    ∃ (J P : ℕ → ℝ → ℝ) (B : ℝ → ℝ), (∀ j t, 0 ≤ P j t) ∧
      ∀ (M : ℕ → ℝ) (A : Coeff d m) (χ χstar : Corrector d m) (H : Tensor d m),
        SmoothCoefficients A → Elliptic ell A → (∀ r, CoefficientBound r (M r) A) →
        HasCells A χ χstar H →
        ‖(show TensorCoordinates d m from H)‖ ≤ B (M (1 + d + 2)) ∧
        (∀ ξ, ell * gradientNormSq ξ ≤ energyForm (fun _ => H) (0 : Point d) ξ) ∧
        (∀ j k β, CellJetBound j (J j (M (j + d + 2))) (χstar k β)) ∧
        ∃ Φ, HasFluxPotential (adjoint A) (effective (adjoint A) χstar) χstar Φ ∧
          ∀ j l i k β, CellJetBound j (P j (M (j + d + 3 + d + 3))) (fun θ => (-1 / 2 : ℝ) • Φ l i k β θ) := by
  have hc (j : ℕ) (t : ℝ) := CellCorrectorBounds.proof d m j ell (max 0 t) hell (le_max_left ..)
  have hp (j : ℕ) (t : ℝ) := CellFluxDefectBounds.proof d m (j+d+3) ell
    (max 0 t) hell (le_max_left ..)
  choose J hJ hJb using hc
  choose Q hQ hQb using hp
  obtain ⟨D, hD, hΦ⟩ := CellFluxPotential.proof d m
  let B := fun t => (d : ℝ) * m * (max 0 t * (1 + J 1 t))
  refine ⟨J, fun j t => D j * Q j t, B, fun j t => mul_nonneg (hD j).le (hQ j t).le, ?_⟩
  intro M A χ χstar H hA he hM hC
  let M' (r : ℕ) := max 0 (M r)
  let t := M (1 + d + 2)
  obtain ⟨_, _, hE⟩ := CellHomogenizedEnergy.proof d m ell (max 0 t) hell (le_max_left ..)
  have hb r := coeffBound_mono (hM r) le_rfl (le_max_right 0 (M r))
  have hadj := CellAdjointCoefficients.proof d m ell A
  have hadjA := hadj.2.1 hA
  have hadjE := hadj.1 he
  have hadjM (r : ℕ) := hadj.2.2 r (M' r) (hb r)
  have hB : 0 ≤ B t := by
    have hJ₁ := (hJ 1 t).le
    dsimp only [B]
    positivity
  have hBt : CoefficientBound 0 (max 0 t) A := coeffBound_weaken (hb (1 + d + 2)) (Nat.zero_le _) le_rfl
  have hHJ := effective_entry_bound (le_max_left 0 t) (hJ 1 t).le hBt hC
    (hJb 1 t A χ he hA (hb _) hC.1)
  refine ⟨(pi_norm_le_iff_of_nonneg hB).2 fun i =>
    (pi_norm_le_iff_of_nonneg hB).2 fun j =>
      (pi_norm_le_iff_of_nonneg hB).2 fun α => (pi_norm_le_iff_of_nonneg hB).2 fun β => by
        simpa [Real.norm_eq_abs, B] using hHJ i j α β,
    ?_, fun j => hJb j (M (j + d + 2)) (adjoint A) χstar hadjE hadjA (hadjM _) hC.2.1, ?_⟩
  · intro ξ
    rw [hC.2.2.2.2.2.2.1]
    exact (hE A χ he hA hBt hC.1 0 ξ).1
  · obtain ⟨Φ, hΦs, hΦj⟩ := hΦ (adjoint A) χstar hadjA hC.2.1
    refine ⟨Φ, hΦs, fun j l i k β => ?_⟩
    let L : Value m →L[ℝ] Value m := (-1 / 2 : ℝ) • ContinuousLinearMap.id ℝ _
    have hL : ‖L‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro x
      norm_num [L, norm_smul, Real.norm_eq_abs]
      linarith [norm_nonneg x]
    exact map_jet L ⟨(hΦs.1 l i k β).1, (hΦs.1 l i k β).2.1⟩
      (hΦj j (Q j (M (j + d + 3 + d + 3)))
        (hQb j (M (j + d + 3 + d + 3)) (adjoint A) χstar hadjE hadjA (hadjM _) hC.2.1) l i k β) hL

theorem neumann_input_bounds (d m : ℕ) :
    ∃ C : ℕ → ℝ, ∀ (P : ℕ → ℝ) (_hP : ∀ j, 0 ≤ P j), ∀ (w : Fin d → Fin d → Field d m),
      (∀ i j, TorusSmooth (w i j)) → (∀ r i j, CellJetBound r (P r) (w i j)) →
      ∃ (x : InputIndex d → PhaseSeq d (PhaseGrad d m)),
        (∀ a k, x a k = phaseNormal (inputBasis a) (phaseSlice (w a.1 a.2.1) k)) ∧
        ∀ (a : InputIndex d) (s : ℕ), ModeSobolev (s : ℤ) (x a) ∧ phaseNorm (s : ℤ) (x a) ≤ C s * P (s+d+2) := by
  have hs s := slice_bounds d (Fin m) s
  choose C hC h using hs
  refine ⟨C, ?_⟩
  intro P hP w hw hjet
  have h₀ (a : InputIndex d) := (PhaseSpectrumParseval.proof (w a.1 a.2.1)
    (hw a.1 a.2.1)).2.2 1 0 one_pos
  choose u hu _ using h₀
  let x (a : InputIndex d) := spectrumNormal a (u a)
  have hx (a : InputIndex d) (k : PhaseMode d) :
      x a k = phaseNormal (inputBasis a) (phaseSlice (w a.1 a.2.1) k) := by
    have hh := hu a k
    change phaseNormal (inputBasis a) (u a k) = _
    rw [hh]
    simp [phaseWeight]
  refine ⟨x, hx, ?_⟩
  intro a s
  have hn : ‖inputBasis a‖ = 1 := by unfold inputBasis; split <;> simp [basis]
  have he (k : PhaseMode d) : ‖x a k‖ = ‖phaseSlice (w a.1 a.2.1) k‖ := by
    rw [hx, BallExact.normal_norm, hn, one_mul]
  simpa only [ModeSobolev, phaseNorm, he] using h s (w a.1 a.2.1) (P (s+d+2))
    (hw a.1 a.2.1) (hjet _ _ _) (hP _)

theorem correctorGrad_bounds_explicit (d m : ℕ) (J : ℕ → ℝ) :
    ∀ (u : Field d m) (k : Fin d) (β : Fin m), TorusSmooth u →
      (∀ j, CellJetBound j (J j) u) →
      ContDiff ℝ ∞ (correctorGrad u k β) ∧
      (∀ j z, ‖iteratedFDeriv ℝ j (correctorGrad u k β) z‖ ≤ ‖encodeGrad d m‖ * (1 + max 1 (d : ℝ) ^ (j+1) * J (j+1))) ∧
      ∀ x, Periodic fun y => correctorGrad u k β (x, y) := by
  intro u k β hu huJ
  let P := ContinuousLinearMap.snd ℝ (Point d) (Point d)
  let F := fun y => fderiv ℝ u y
  have hF : ContDiff ℝ ∞ F := hu.1.fderiv_right (by simp)
  have hAff : ‖affineCLM k β‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simpa [affineCLM, norm_smul, basis] using PiLp.norm_apply_le x k
  let E := encodeGrad d m
  have hG : ContDiff ℝ ∞ (fun z => affineCLM k β + F (P z)) :=
    contDiff_const.add (hF.comp P.contDiff)
  refine ⟨E.contDiff.comp hG, fun j z => ?_, fun x y z => ?_⟩
  · have hj := (JetBound.id_iff.1 (JetBound.of_cellJetBound hu.1 (huJ (j+1))))
      (j+1) le_rfl z.2 (Set.mem_univ _)
    have hD : ‖iteratedFDeriv ℝ j F z.2‖ ≤ max 1 (d : ℝ) ^ (j+1) * J (j+1) := by
      rwa [norm_iteratedFDeriv_fderiv]
    have hP : ‖P‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro w
      simp [P, Prod.norm_def]
    have hcomp := affine_deriv_bound P hP F 0 isOpen_univ hF.contDiffOn j z (mem_univ _)
    simp only [add_zero] at hcomp
    have hcomp' := hcomp.trans hD
    change ‖iteratedFDeriv ℝ j (E ∘ fun z => affineCLM k β + F (P z)) z‖ ≤ _
    refine (E.norm_iteratedFDeriv_comp_left hG.contDiffAt (by simp)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    cases j with
    | zero =>
        simp only [norm_iteratedFDeriv_zero] at hcomp' ⊢
        exact (norm_add_le ..).trans (add_le_add hAff hcomp')
    | succ j =>
        rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (fun z => affineCLM k β + F (P z)) =
          fderiv ℝ (fun z => F (P z)) from funext fun _ => fderiv_const_add _ ,
          norm_iteratedFDeriv_fderiv]
        exact hcomp'.trans (le_add_of_nonneg_left zero_le_one)
  · have he : (fun y => u (y + lattice z)) = u := funext fun y => hu.2 y z
    unfold correctorGrad
    dsimp only
    rw [← fderiv_comp_add_right, he]

end BoundaryLayers.Order
