/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Analytic
public import BoundaryLayers.Statements.Regularity.Tail
public import BoundaryLayers.Proofs.Regularity.TailAnalytic.Affine
public import BoundaryLayers.Proofs.Regularity.TailAnalytic.Input
public import BoundaryLayers.Proofs.Regularity.TailAnalytic.Finite
public import BoundaryLayers.Proofs.Regularity.TailAnalytic.Limit
import BoundaryLayers.Proofs.Regularity.TailAnalytic.ModeBounds
import BoundaryLayers.Proofs.Regularity.TailAnalytic.Ident
import BoundaryLayers.Proofs.Phase.WeightedSpectraAndLattice.WeightFacts
import all BoundaryLayers.Proofs.Cell.FourierNorms.FourierNorms
import BoundaryLayers.Proofs.Regularity.RationalLimit.Geometry
import BoundaryLayers.Proofs.Regularity.RationalLimit.Main

/-! Analytic dependence of the rational layer outputs. -/

open Filter Set
open scoped Topology NNReal ENNReal

noncomputable section

namespace BoundaryLayers.TailAnalytic

variable {d m : ℕ}

local notation "Op" => PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)

private theorem weighted_majorant {s b : ℕ} {eps C : ℝ} (he : 0 < eps) (he₁ : eps ≤ 1)
    (hC : 0 ≤ C) (hbs : Summable (fun k : PhaseMode d => phaseWeight 1 (-(b : ℤ)) k)) :
    ∃ D : PhaseSeq d ℝ, (∀ j, 0 ≤ D j) ∧
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (u : F) (j : PhaseMode d),
        ‖phaseWeight eps (s + b : ℕ) j • u‖ ≤ C → ‖phaseWeight 1 s j • u‖ ≤ D j := by
  obtain ⟨_, _, hwt⟩ := PhaseWeightFacts.proof d
  obtain ⟨B, hB, hwt⟩ := hwt (s + b : ℕ) eps he he₁
  let f (j : PhaseMode d) := phaseWeight 1 (-(b : ℤ)) j
  have hf (j : PhaseMode d) : 0 ≤ f j := by dsimp [f, phaseWeight]; positivity
  have hf₁ (j : PhaseMode d) : f j ≤ 1 := by
    dsimp [f, phaseWeight]
    exact zpow_le_one_of_nonpos₀ (by nlinarith [norm_nonneg (lattice j)]) (by omega)
  have hsum : Summable (fun j => f j ^ 2) :=
    hbs.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => by
      rw [pow_two]
      exact mul_le_of_le_one_right (hf j) (hf₁ j))
  let D : PhaseSeq d ℝ := (B * C) • ⟨f, memℓp_two_of_summable_sq hf hsum⟩
  have hD (j : PhaseMode d) : D j = B * C * f j := rfl
  refine ⟨D, fun j => by
    rw [hD]
    exact mul_nonneg (mul_nonneg (zero_le_one.trans hB) hC) (hf j), ?_⟩
  intro F _ _ u j hu
  have hprod : f j * phaseWeight 1 (s + b : ℕ) j = phaseWeight 1 s j := by
    dsimp only [f, phaseWeight]
    rw [← zpow_add₀ (by positivity : 1 + (1 : ℝ) * ‖lattice j‖ ≠ 0)]
    congr 1
    omega
  calc
    _ = f j * ‖phaseWeight 1 (s + b : ℕ) j • u‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by unfold phaseWeight; positivity),
        Real.norm_of_nonneg (by unfold phaseWeight; positivity), ← mul_assoc, hprod]
    _ ≤ f j * (B * ‖phaseWeight eps (s + b : ℕ) j • u‖) := by
      apply mul_le_mul_of_nonneg_left _ (hf j)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by unfold phaseWeight; positivity),
        Real.norm_of_nonneg (hwt j).1.le, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hwt j).2.2 (norm_nonneg _)
    _ ≤ D j := by
      rw [hD, mul_comm (B * C)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (zero_le_one.trans hB)) (hf j)

open scoped Classical in
private theorem local_outputs (A B : Coeff d m) (hA : SmoothCoefficients A)
    (hB : SmoothCoefficients B) {ell a : ℝ} (he : Elliptic ell (affineFamily A B a))
    {k : PhaseMode d} (hk : k ≠ 0) {s b : ℕ}
    (hbs : Summable (fun k : PhaseMode d => phaseWeight 1 (-(b : ℤ)) k))
    (X : ℂ → PhaseSeq d (PhaseVec (Fin m))) (Y : ℂ → PhaseSeq d (PhaseGrad d m))
    (hX : AnalyticAt ℂ X (a : ℂ)) (hY : AnalyticAt ℂ Y (a : ℂ)) :
    let x z := unweight (s + b + 1) (X z)
    let y z := unweight (s + b + 1) (Y z)
    ∃ (L : ℂ → Op) (ρ : ℝ≥0) (W : PhaseSeq d ℝ),
      0 < ρ ∧ (∀ j, 0 ≤ W j) ∧
      (∀ eta : ℝ, PhaseKernelRep (affineFamily A B eta) 1 0 (L eta)) ∧
      (∀ R j, DifferentiableOn ℂ
        (fun z => phaseWeight 1 s j • ballTail (L z) R (direction k) (x z) j)
        (Metric.closedBall (a : ℂ) ρ)) ∧
      (∀ R j, DifferentiableOn ℂ
        (fun z => phaseWeight 1 s j • (if ∃ c : ℤ, j = c • k then
          ballCurrent (L z) R (direction k) (y z) j else 0)) (Metric.closedBall (a : ℂ) ρ)) ∧
      ∀ R z j, z ∈ Metric.closedBall (a : ℂ) ρ →
        ‖phaseWeight 1 s j • ballTail (L z) R (direction k) (x z) j‖ ≤ W j ∧
        ‖phaseWeight 1 s j • (if ∃ c : ℤ, j = c • k then
          ballCurrent (L z) R (direction k) (y z) j else 0)‖ ≤ W j := by
  intro x y
  let σ := s + b
  obtain ⟨eps, heps, heps₁, L, Ls, r, hr, M, M', hM, hM', hL, hco, hrep, hw⟩ :=
    affine_operators A B hA hB he σ
  have hXn : ∀ᶠ z in 𝓝 (a : ℂ), ‖X z‖ ≤ ‖X a‖ + 1 :=
    ((hX.continuousAt.norm).eventually (Iio_mem_nhds (by linarith : ‖X a‖ < ‖X a‖ + 1))).mono
      fun _ h => h.le
  have hYn : ∀ᶠ z in 𝓝 (a : ℂ), ‖Y z‖ ≤ ‖Y a‖ + 1 :=
    ((hY.continuousAt.norm).eventually (Iio_mem_nhds (by linarith : ‖Y a‖ < ‖Y a‖ + 1))).mono
      fun _ h => h.le
  obtain ⟨ρ₀, hρ, hρs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hX.eventually_analyticAt.and (hY.eventually_analyticAt.and
      (hXn.and (hYn.and (Metric.ball_mem_nhds (a : ℂ) hr)))))
  let ρ : ℝ≥0 := ⟨ρ₀, hρ.le⟩
  have hρ₀ : 0 < ρ := hρ
  let γ := 2 * Real.pi / ‖lattice k‖
  have hγ : 0 < γ := by
    have hk' : lattice k ≠ 0 := by
      intro h
      apply hk
      funext i
      have hi := congrArg (fun y : Point d => y i) h
      simpa [lattice, vec] using hi
    have := norm_pos_iff.mpr hk'
    dsimp [γ]
    positivity
  have hn := RationalLimit.direction_norm hk
  have he₄ : 0 < ell / 4 := by have := he.1; positivity
  obtain ⟨C, hC, hb⟩ := finite_weighted_bounds (d := d) (m := m) hn hγ he₄ hM' heps heps₁ σ
  let D' := C * max (‖X a‖ + 1) (‖Y a‖ + 1)
  have hD' : 0 ≤ D' := by dsimp [D']; positivity
  obtain ⟨W, hW, hWb⟩ := weighted_majorant (s := s) heps heps₁ hD' hbs
  have hXY (z : ℂ) (hz : z ∈ Metric.closedBall (a : ℂ) ρ) : AnalyticAt ℂ (x : ℂ → _) z ∧ AnalyticAt ℂ (y : ℂ →
      _) z := by
    exact ⟨((unweight (d := d) (F := PhaseVec (Fin m)) (σ + 1)).analyticAt _).comp (hρs hz).1,
      ((unweight (d := d) (F := PhaseGrad d m) (σ + 1)).analyticAt _).comp (hρs hz).2.1⟩
  have hfinite (R : ℕ) (j : PhaseMode d) (z : ℂ) (hz : z ∈ Metric.closedBall (a : ℂ) ρ) :
      AnalyticAt ℂ (fun z => ballTail (L z) R (direction k) (x z) j) z ∧
        AnalyticAt ℂ (fun z => ballCurrent (L z) R (direction k) (y z) j) z := by
    have hη : ∀ᶠ w in 𝓝 z, w ∈ Metric.ball (a : ℂ) r :=
      Metric.isOpen_ball.mem_nhds (hρs hz).2.2.2.2
    exact finite_outputs_analytic (hL z (mem_univ _)) he₄ hn
      (hη.mono fun w hw => (hco w hw).1) j (hXY z hz).1 (hXY z hz).2
  refine ⟨L, ρ, W, hρ₀, hW, hrep, ?_, ?_, ?_⟩
  · intro R j z hz
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact ((hfinite R j z hz).1.const_smul (c := (phaseWeight 1 s j : ℂ))).differentiableAt.differentiableWithinAt
  · intro R j
    by_cases hj : ∃ c : ℤ, j = c • k
    · simp only [ite_eq_left hj, RCLike.real_smul_eq_coe_smul (K := ℂ)]
      intro z hz
      exact ((hfinite R j z hz).2.const_smul (c := (phaseWeight 1 s j : ℂ))).differentiableAt.differentiableWithinAt
    · simp only [ite_eq_right hj, smul_zero]
      exact differentiableOn_const _
  · intro R z j hz
    have h := hρs hz
    obtain ⟨hacc, haccS⟩ := hco z h.2.2.2.2
    obtain ⟨ht, hq⟩ := hb (L z) (Ls z) R M hacc haccS
      (fun j _ hj => RationalLimit.phase_gap hk hj) (hw z) (x z) (X z) (y z) (Y z)
      (unweight_spec _ _) (unweight_spec _ _) j
    refine ⟨hWb _ j (ht.trans ?_), ?_⟩
    · exact mul_le_mul_of_nonneg_left (h.2.2.1.trans (le_max_left _ _)) hC
    · by_cases hj : ∃ c : ℤ, j = c • k
      · simp only [ite_eq_left hj]
        exact hWb _ j (hq.trans (mul_le_mul_of_nonneg_left (h.2.2.2.1.trans (le_max_right _ _)) hC))
      · simpa only [ite_eq_right hj, smul_zero, norm_zero] using hW j

open scoped Classical in
public theorem of_inputs (hl : RegRationalLimit.Stmt) : RegTailAnalytic.Stmt := by
  intro D m ell a A B k hD hA hB he hk
  obtain ⟨ell', _, hEll⟩ := eventually_elliptic A B hB he
  obtain ⟨b, hb, _⟩ := PhaseWeightFacts.proof (D + 1)
  constructor
  · intro f φ hf hfa hφ s
    obtain ⟨X, hX, hXe⟩ := complex_input hfa (s + b + 1)
    obtain ⟨L, ρ, W, hρ, hW, hrep, hd, _, hbound⟩ :=
      local_outputs A B hA hB he hk.1 hb X (fun _ => 0) hX analyticAt_const
    let x z := unweight (s + b + 1) (X z)
    have hreal : ∀ᶠ eta : ℝ in 𝓝 a, ∀ j,
        Tendsto (fun R => (phaseWeight 1 s j : ℂ) • ballTail (L eta) R (direction k) (x eta) j)
          atTop (𝓝 ((phaseWeight 1 s j : ℂ) • phaseSlice (φ eta) j)) := by
      filter_upwards [hXe, hEll, hφ] with eta hXe he' hφ j
      have hx (j : PhaseMode (D + 1)) : x eta j = phaseSlice (f eta) j := by
        have h := unweight_spec (s + b + 1) (X eta) j
        rw [hXe j] at h
        have hp : phaseWeight 1 (s + b + 1 : ℕ) j ≠ 0 := by unfold phaseWeight; positivity
        simpa only [inv_smul_smul₀ hp] using
          (congrArg ((phaseWeight 1 (s + b + 1 : ℕ) j)⁻¹ • ·) h).symm
      exact (exact_tail_limit hl hD (affineSmooth hA hB eta) he'
        (hrep eta) hk (hf eta) hφ hx j).const_smul _
    exact analytic_array_limit _ a hρ W hW hd (fun R z j hz => (hbound R z j hz).1)
      (fun eta j => (phaseWeight 1 s j : ℂ) • phaseSlice (φ eta) j)
      (by simpa only [Complex.coe_smul] using hreal)
  · intro g J hg hga hJ s
    obtain ⟨Y, hY, hYe⟩ := complex_tangent_input (direction k) g hga (s + b + 1)
    obtain ⟨L, ρ, W, hρ, hW, hrep, _, hq, hbound⟩ :=
      local_outputs A B hA hB he hk.1 hb (fun _ => 0) Y analyticAt_const hY
    let y z := unweight (s + b + 1) (Y z)
    have hreal : ∀ᶠ eta : ℝ in 𝓝 a, ∀ j,
        Tendsto (fun R => (phaseWeight 1 s j : ℂ) • (if ∃ c : ℤ, j = c • k then
          ballCurrent (L eta) R (direction k) (y eta) j else 0))
          atTop (𝓝 ((phaseWeight 1 s j : ℂ) • phaseSlice (J eta) j)) := by
      filter_upwards [hYe, hEll, hJ] with eta hYe he' hJ j
      have hy (j : PhaseMode (D + 1)) : y eta j = tangentArray (direction k) (g eta) j := by
        have h := unweight_spec (s + b + 1) (Y eta) j
        rw [hYe j] at h
        have hp : phaseWeight 1 (s + b + 1 : ℕ) j ≠ 0 := by unfold phaseWeight; positivity
        simpa only [inv_smul_smul₀ hp] using
          (congrArg ((phaseWeight 1 (s + b + 1 : ℕ) j)⁻¹ • ·) h).symm
      exact (exact_current_limit hl hD (affineSmooth hA hB eta) he'
        (hrep eta) hk (hg eta) hJ hy j).const_smul _
    exact analytic_array_limit _ a hρ W hW hq (fun R z j hz => (hbound R z j hz).2)
      (fun eta j => (phaseWeight 1 s j : ℂ) • phaseSlice (J eta) j)
      (by simpa only [Complex.coe_smul] using hreal)

end BoundaryLayers.TailAnalytic

namespace BoundaryLayers

public theorem RegTailAnalytic.of_inputs (h : RegRationalLimit.Stmt) : RegTailAnalytic.Stmt :=
  TailAnalytic.of_inputs h

public theorem RegTailAnalytic.proof : RegTailAnalytic.Stmt :=
  RegTailAnalytic.of_inputs RegRationalLimit.proof

end BoundaryLayers
