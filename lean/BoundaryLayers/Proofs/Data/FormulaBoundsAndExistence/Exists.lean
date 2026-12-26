/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Data.Formula
public import BoundaryLayers.Statements.Lift.Solve
import BoundaryLayers.Proofs.Data.FormulaBoundsAndExistence.InputSizes
public import BoundaryLayers.Proofs.Data.FormulaBoundsAndExistence.Means
import BoundaryLayers.Proofs.Data.GoodSetsAndExponentReduction.Fiber
import BoundaryLayers.Proofs.Data.GoodSetsAndExponentReduction.Main
import BoundaryLayers.Proofs.Dio.SurfaceTails.Main

/-! Existence from the phase formulas in AKMP L1598–1607 and SZ16 L2383–2407.
The good locus has full surface measure by SZ16 L2722–2737. -/

open MeasureTheory Set
open scoped ContDiff ENNReal

noncomputable section

namespace BoundaryLayers

private theorem finite_coefficient_bound {d m : ℕ} (k : ℕ) (A : Coeff d m)
    (hA : SmoothCoefficients A) : ∃ M ≥ 0, CoefficientBound k M A := by
  obtain ⟨K, hK, hsub⟩ := dataCellCompact d
  have hbounded (r : Fin (k + 1)) (i j : Fin d) (α β : Fin m) :
      ∃ C : ℝ, ∀ y ∈ K, ‖iteratedFDeriv ℝ r.val (fun z => A z i j α β) y‖ ≤ C := by
    have hc := (hA.2 i j α β).continuous_iteratedFDeriv (by simp : (r.val : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    obtain ⟨C, hC⟩ := hK.bddAbove_image hc.norm.continuousOn
    exact ⟨C, fun y hy => hC (mem_image_of_mem _ hy)⟩
  choose C hC using hbounded
  let f : Fin (k + 1) × Fin d × Fin d × Fin m × Fin m → ℝ :=
    fun (r, i, j, α, β) => C r i j α β
  obtain ⟨M, hM⟩ := (finite_range f).bddAbove
  refine ⟨max M 0, le_max_right _ _, fun r hr y hy i j α β => ?_⟩
  exact (hC ⟨r, by omega⟩ i j α β y (hsub hy)).trans
    ((hM (mem_range_self (⟨r, by omega⟩, i, j, α, β))).trans (le_max_left _ _))

private theorem smooth_slice {d : ℕ} {ι : Type} [Fintype ι]
    {g : BoundaryInput d ι} (hg : SmoothDatum g) (x : Point d) :
    Continuous (fun θ => g (x, θ)) :=
  hg.1.continuous.comp (continuous_const.prodMk continuous_id)

private theorem assemble_data (hD : DataDirichletTwoPoint.Stmt)
    (hN : DataNeumannTwoPoint.Stmt) (hDL : LiftDirichletLayers.Stmt)
    (hNL : LiftNeumannLayers.Stmt) (hI : DataFiberIntegrable.Stmt)
    (hM : DataMeasurableFromPairs.Stmt) (hTail : ∀ d, DioBoundaryTail.Stmt (d := d)) :
    DataExists.Stmt := by
  intro d m hd hm Ω ℓ A χ χstar H he hs hc
  have hn (x : Point d) (hx : x ∈ boundary Ω) : ‖Ω.normal x‖ = 1 := by
    obtain ⟨ρ, _, _, hρ⟩ := Ω.definingFunction
    exact (hρ x hx).2.1
  obtain ⟨c, _, _, hinv⟩ := hc.2.2.2.2.2.2.2.2
  have hinv' (x : Point d) (hx : x ∈ boundary Ω) :=
    hinv (Ω.normal x) (hn x hx)
  have hγ : 0 < (1 / 4 : ℝ) := by norm_num
  have hae := ((hTail d hd Ω).2.1).mono fun _ hx => hx.2
  constructor
  · intro g hg
    have hv (x : Point d) : ∃ V : CylinderCorrector d m, x ∈ boundary Ω →
        DirichletLayers A χstar (Ω.normal x) V := by
      classical
      by_cases hx : x ∈ boundary Ω
      · obtain ⟨V, hV⟩ := hDL d m hd hm A ℓ χstar hs he hc.2.1 (Ω.normal x) (hn x hx)
        exact ⟨V, fun _ => hV⟩
      · exact ⟨0, fun h => (hx h).elim⟩
    choose V hV using hv
    let u := fun x => average (dirichletIntegrand A H χstar (V x) (Ω.normal x)
      (fun θ => g (x, θ)))
    obtain ⟨k, _, hk⟩ := hD d (1 / 4) hd hγ
    obtain ⟨M, _, hbound⟩ := finite_coefficient_bound k A hs
    obtain ⟨C, hC, hpair⟩ := hk m Ω ℓ M hm
    have hmem := (hM Ω hd u (1 / 4) (C * rmsC1 Ω g) hγ
      (mul_nonneg hC.le (Real.sqrt_nonneg _))
      (hpair A χ χstar H g V he hs hbound hc hg hV)).1
    refine ⟨u, hmem, fun x hx => ⟨hinv' x hx, V x, hV x hx, ?_, rfl⟩⟩
    exact (hI A H χstar hs hc.2.1 (Ω.normal x) (V x)).1 (hV x hx)
      (fun θ => g (x, θ)) (smooth_slice hg x)
  · intro g hg
    classical
    have hv (x : Point d) : ∃ V : CylinderCorrector d m, x ∈ boundary Ω →
        Diophantine (Ω.normal x) → NeumannLayers A H χstar (Ω.normal x) V := by
      by_cases hx : x ∈ boundary Ω ∧ Diophantine (Ω.normal x)
      · obtain ⟨V, hV⟩ := hNL d m hd hm A ℓ χ χstar H hs he hc (Ω.normal x) hx.2
        exact ⟨V, fun _ _ => hV⟩
      · exact ⟨0, fun h hn => (hx ⟨h, hn⟩).elim⟩
    choose V hV using hv
    let u := fun x => vec fun (j, k, α) => (neumannPrefactor H (Ω.normal x) j).mulVec
      (fun β => average (neumannMeanIntegrand χstar (V x) (Ω.normal x)
        (fun θ => g (x, θ)) k) β) α
    obtain ⟨k, _, hk⟩ := hN d (1 / 4) hd hγ
    obtain ⟨M, _, hbound⟩ := finite_coefficient_bound k A hs
    obtain ⟨C, hC, hpair⟩ := hk m Ω ℓ M hm
    have hu := (hM Ω hd u (1 / 4) (C * rmsC1 Ω g) hγ
      (mul_nonneg hC.le (Real.sqrt_nonneg _))
      (hpair A χ χstar H g V he hs hbound hc hg hV)).1
    refine ⟨u, hu, hae, fun x hx hgood => ⟨hinv' x hx, V x, hV x hx hgood, ?_, ?_⟩⟩
    · exact (hI A H χstar hs hc.2.1 (Ω.normal x) (V x)).2 (hV x hx hgood)
        (fun θ => g (x, θ)) (smooth_slice hg x)
    · intro j k α
      rfl

/-- The phase formulas supply essentially bounded data at the required boundary points. -/
public theorem DataExists.of_inputs (hTrace : DataLayerTrace.Stmt)
    (hEnergy : CellHomogenizedEnergy.Stmt) (hInverse : CellNormalInverse.Stmt)
    (hDL : LiftDirichletLayers.Stmt) (hNL : LiftNeumannLayers.Stmt) : DataExists.Stmt :=
  assemble_data (DataDirichletTwoPoint.of_inputs hTrace hEnergy hInverse)
    (DataNeumannTwoPoint.of_inputs hTrace hEnergy hInverse)
    hDL hNL DataFiberIntegrable.proof DataMeasurableFromPairs.proof (fun _ => DioBoundaryTail.proof)

end BoundaryLayers
