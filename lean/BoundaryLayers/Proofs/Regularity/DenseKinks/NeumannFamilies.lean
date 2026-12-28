/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.DenseKinks.DirichletDense
public import BoundaryLayers.Proofs.Regularity.DenseKinks.TestSynthesis
import BoundaryLayers.Proofs.Regularity.DenseKinks.LayerLinearity
import all BoundaryLayers.Proofs.Regularity.CellAnalytic.Main
import Mathlib.Analysis.Normed.Lp.lpHolder

/-! Local analytic families of Neumann potentials and currents. -/

open Filter Set ContinuousLinearMap
open scoped Topology ENNReal

noncomputable section

namespace BoundaryLayers.DenseKinks

variable {d : ℕ}

public theorem analyticFamily_map {F G : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {η₀ : ℝ} {X : ℝ → PhaseMode d → F}
    (hX : AnalyticFamily η₀ X) (L : F →L[ℂ] G) :
    AnalyticFamily η₀ (fun η j => L (X η j)) := by
  intro s
  obtain ⟨A, hA, h⟩ := hX s
  let Q : PhaseSeq d F →L[ℂ] PhaseSeq d G :=
    lp.mapCLM 2 (fun _ : PhaseMode d => L) (norm_nonneg L) (fun _ => le_rfl)
  refine ⟨fun η => Q (A η), ((Q.restrictScalars ℝ).analyticAt _).comp hA, ?_⟩
  filter_upwards [h] with η hη j
  change L (A η j) = _
  rw [hη j, map_smul]

public theorem local_neumann_currents
    (hL : RegRationalLayer.Stmt) (hA : RegTailAnalytic.Stmt)
    {D : ℕ} (hD : 1 ≤ D) {a : Point (D + 1) → ℝ} (ha : TorusSmooth a)
    {S : ℝ} (hS : ∀ y, |a y| ≤ S)
    {k : PhaseMode (D + 1)} (hk : PrimitiveVector k)
    {w : ℝ → Fin (D + 1) → Fin (D + 1) → Field (D + 1) 1}
    (hw : ∀ η i j, TorusSmooth (w η i j)) :
    ∃ J : ℝ → Point (D + 1) → Vec (Fin (D + 1) × Fin 1),
      (∀ η ∈ parameterInterval S, LayerCurrent (denseCoefficient a η) (direction k) (w η) (J η)) ∧
      ∀ η₀ ∈ parameterInterval S, (∀ i j, AnalyticFamily η₀ (fun η => phaseSlice (w η i j))) →
        AnalyticFamily η₀ (fun η => phaseSlice (J η)) := by
  classical
  have h (η : parameterInterval S) :
      ∃ J, LayerCurrent (denseCoefficient a η) (direction k) (w η) J :=
    ((hL D 1 (1 / 2) (denseCoefficient a η) k hD
      (coefficient_elliptic hS η.property) (coefficient_smooth ha _) hk).2 _ (hw _)).imp
        fun _ hJ => hJ.1
  choose J hJ using h
  let K : ℝ → Point (D + 1) → Vec (Fin (D + 1) × Fin 1) := fun η =>
    if hη : η ∈ parameterInterval S then J ⟨η, hη⟩ else 0
  have hK (η : ℝ) (hη : η ∈ parameterInterval S) :
      LayerCurrent (denseCoefficient a η) (direction k) (w η) (K η) := by
    simpa only [K, dite_eq_left hη] using hJ ⟨η, hη⟩
  refine ⟨K, hK, fun η₀ hη₀ hwan => ?_⟩
  let A₀ : Coeff (D + 1) 1 := Kink.isotropic (fun _ => 1)
  let A₁ : Coeff (D + 1) 1 := Kink.isotropic a
  have he : Elliptic (1 / 2) (affineFamily A₀ A₁ η₀) :=
    (coefficient_affine a η₀).symm ▸ coefficient_elliptic hS hη₀
  apply (hA D 1 (1 / 2) η₀ A₀ A₁ k hD
    (isotropic_smooth ⟨contDiff_const, fun _ _ => rfl⟩) (isotropic_smooth ha) he hk).2 w K hw hwan
  have hi : ∀ᶠ η in 𝓝 η₀, η ∈ parameterInterval S := (parameter_open S).mem_nhds hη₀
  filter_upwards [hi] with η hη
  rw [show affineFamily A₀ A₁ η = denseCoefficient a η from coefficient_affine a η]
  exact hK η hη

/-- The adjoint test potentials can be chosen analytically in a neighborhood of any admissible parameter. -/
public theorem local_neumann_test (hC : RegCellAnalytic.Stmt)
    {D : ℕ} (hD : 1 ≤ D) {a : Point (D + 1) → ℝ} (ha : TorusSmooth a)
    {S : ℝ} (hS : ∀ y, |a y| ≤ S)
    {χ χstar : ℝ → Corrector (D + 1) 1} {H : ℝ → Tensor (D + 1) 1}
    (hc : ∀ η ∈ parameterInterval S, HasCells (denseCoefficient a η) (χ η) (χstar η) (H η))
    {η₀ : ℝ} (hη₀ : η₀ ∈ parameterInterval S) (l : Fin (D + 1)) :
    ∃ b : ℝ → Fin (D + 1) → Fin (D + 1) → Field (D + 1) 1,
      (∀ η i j, TorusSmooth (b η i j)) ∧
      (∀ i j, AnalyticFamily η₀ (fun η => phaseSlice (b η i j))) ∧
      ∀ᶠ η in 𝓝 η₀, ∀ n θ, ‖n‖ = 1 →
        liftTangentDatum n (b η) θ = neumannLiftDatum (denseCoefficient a η) (H η) (χstar η) n l 0 θ := by
  classical
  let A₀ : Coeff (D + 1) 1 := Kink.isotropic (fun _ => 1)
  let A₁ : Coeff (D + 1) 1 := Kink.isotropic a
  have he : Elliptic (1 / 2) (affineFamily A₀ A₁ η₀) :=
    (coefficient_affine a η₀).symm ▸ coefficient_elliptic hS hη₀
  have hi : ∀ᶠ η in 𝓝 η₀, η ∈ parameterInterval S := (parameter_open S).mem_nhds hη₀
  have hcell : ∀ᶠ η in 𝓝 η₀, HasCells (affineFamily A₀ A₁ η) (χ η) (χstar η) (H η) :=
    hi.mono fun η hη => (coefficient_affine a η).symm ▸ hc η hη
  obtain ⟨b, hb⟩ := (hC (D + 1) 1 (1 / 2) η₀ A₀ A₁ χ χstar H (by omega)
    (isotropic_smooth ⟨contDiff_const, fun _ _ => rfl⟩) (isotropic_smooth ha) he hcell).2.2.2
  let g (η : ℝ) (i j : Fin (D + 1)) : Field (D + 1) 1 :=
    if TorusSmooth (b η l 0 i j) then b η l 0 i j else 0
  refine ⟨g, fun η i j => ?_, fun i j s => ?_, ?_⟩
  · by_cases hs : TorusSmooth (b η l 0 i j)
    · simpa only [g, ite_eq_left hs] using hs
    · simp only [g, ite_eq_right hs]
      exact ⟨contDiff_const, fun _ _ => rfl⟩
  · obtain ⟨X, hX, hrep⟩ := (hb l 0).1 i j s
    refine ⟨X, hX, ?_⟩
    filter_upwards [hrep, (hb l 0).2] with η hη hs k
    simpa only [g, ite_eq_left (hs.1 i j)] using hη k
  · filter_upwards [(hb l 0).2] with η hs n θ hn
    have heq : g η = b η l 0 := by
      funext i j
      simp only [g, ite_eq_left (hs.1 i j)]
    rw [heq, hs.2 n θ hn, coefficient_affine]

/-- Divide the change in a smooth Neumann input by the parameter, choosing its
spatially smooth first variation as the value at zero. -/
public theorem divide_neumann_test {b : ℝ → Fin d → Fin d → Field d 1}
    (hs : ∀ η i j, TorusSmooth (b η i j))
    (ha : ∀ i j, AnalyticFamily 0 (fun η => phaseSlice (b η i j))) :
    ∃ w : ℝ → Fin d → Fin d → Field d 1,
      (∀ η i j, TorusSmooth (w η i j)) ∧
      (∀ i j, AnalyticFamily 0 (fun η => phaseSlice (w η i j))) ∧
      (∀ η i j θ, b η i j θ - b 0 i j θ = η • w η i j θ) ∧
      ∀ i j k, HasDerivAt (fun η => phaseSlice (b η i j) k) (phaseSlice (w 0 i j) k) 0 := by
  choose W hW hder using fun i j => analyticFamily_derivative_field (ha i j)
  let w (η : ℝ) (i j : Fin d) : Field d 1 :=
    if η = 0 then W i j else fun θ => η⁻¹ • (b η i j θ - b 0 i j θ)
  refine ⟨w, fun η i j => ?_, fun i j => ?_, fun η i j θ => ?_, fun i j k => ?_⟩
  · by_cases hη : η = 0
    · simpa only [w, ite_eq_left hη] using hW i j
    · refine ⟨?_, ?_⟩
      · simp only [w, ite_eq_right hη]
        exact ((hs η i j).1.sub (hs 0 i j).1).const_smul _
      · intro y z
        simp only [w, ite_eq_right hη, (hs η i j).2 y z, (hs 0 i j).2 y z]
  · let X (η : ℝ) (k : PhaseMode d) := phaseSlice (b η i j) k - phaseSlice (b 0 i j) k
    have hX : AnalyticFamily 0 X := by
      intro s
      obtain ⟨A, hA, hA'⟩ := ha i j s
      obtain ⟨B, _, hB⟩ := analyticFamily_constant (hs 0 i j) 0 s
      refine ⟨fun η => A η - B 0, hA.sub analyticAt_const, ?_⟩
      have hB0 := hB.self_of_nhds
      filter_upwards [hA'] with η hη k
      simp only [lp.coeFn_sub, Pi.sub_apply, hη, hB0, smul_sub, X]
    have hz : X 0 = 0 := by funext k; simp [X]
    have hY (k : PhaseMode d) : HasDerivAt (fun η => X η k) (phaseSlice (W i j) k) 0 :=
      (hder i j k).sub_const _
    have hh := analyticFamily_divide hX hz hY
    convert hh using 1
    funext η k
    by_cases hη : η = 0
    · simp [w, hη]
    · rw [show w η i j = _ from ite_eq_right hη, CellAnalytic.slice_smul,
        CellAnalytic.slice_sub (hs η i j) (hs 0 i j), ite_eq_right hη]
      exact (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm
  · by_cases hη : η = 0
    · simp [hη]
    · simp only [w, ite_eq_right hη, smul_smul, mul_inv_cancel₀ hη, one_smul]
  · simpa [w] using hder i j k

end BoundaryLayers.DenseKinks
