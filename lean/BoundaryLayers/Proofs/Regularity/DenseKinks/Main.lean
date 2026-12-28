/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.DenseKinks.NeumannWeak
public import BoundaryLayers.Proofs.Regularity.DenseKinks.NeumannDiscontinuity
import BoundaryLayers.Proofs.Regularity.DenseKinks.CellFamily
import all BoundaryLayers.Proofs.Regularity.DenseKinks.DirichletDense
import BoundaryLayers.Proofs.Regularity.RationalLimit.Geometry
import BoundaryLayers.Proofs.Main.Lipschitz.Assembly
import BoundaryLayers.Proofs.Rate.Classical.RateCoefficientFinite
import BoundaryLayers.Proofs.Kink.NoDifferentiableRepresentative.Sphere
import BoundaryLayers.Proofs.Found.UnitBallWitnessAndSupportingCaps.Main

/-! Kinks of the homogenized data at every rational normal. -/

open MeasureTheory Set
open scoped NNReal

noncomputable section

namespace BoundaryLayers.DenseKinks

private theorem neumann_discontinuous_except_countably
    (hcone : ConeData.Neumann.Stmt) (hslow : RegSlowSolution.Stmt)
    (hL : RegRationalLayer.Stmt) (hC : RegCellAnalytic.Stmt) (hA : RegTailAnalytic.Stmt)
    {D : ℕ} (hD : 1 ≤ D) {a : Point (D + 1) → ℝ} (ha : TorusSmooth a)
    {u : Point (D + 1)} {S : ℝ} (hS : ∀ y, |a y| ≤ S)
    (hac : ∀ k : PhaseMode (D + 1), k ≠ 0 → cellCoeff (fun x => (a x : ℂ)) k ≠ 0)
    (huc : ∀ k : PhaseMode (D + 1), k ≠ 0 → inner ℝ u (lattice k) ≠ 0)
    {χ χstar : ℝ → Corrector (D + 1) 1} {H : ℝ → Tensor (D + 1) 1}
    (hc : ∀ η ∈ parameterInterval S, HasCells (denseCoefficient a η) (χ η) (χstar η) (H η)) :
    ∃ Z : Set ℝ, Z.Countable ∧ ∀ η ∈ parameterInterval S, η ∉ Z →
      ∀ Ω : Domain (D + 1), Ω.interior = Metric.ball 0 1 →
        ∀ g : Point (D + 1) → Vec (NeumannIndex (D + 1) 1),
          NeumannData Ω (denseCoefficient a η) (H η) (χstar η) (denseNeumann a u) g →
          ∀ h, WeakTangentialDatum Ω g h →
            ∀ k, PrimitiveVector k →
              ∀ h', h' =ᵐ[surface Ω] h → ¬ ContinuousWithinAt h' (boundary Ω) (direction k) := by
  classical
  let K := {k : PhaseMode (D + 1) // PrimitiveVector k}
  have hd : 2 ≤ D + 1 := by omega
  have hH := dense_effective_analytic hC hD ha hS hc
  have hK (k : K) :=
    neumann_cone_family hcone hslow hL hC hA hD ha u hS k.property hc
  choose Q hQ hE using hK
  have hsym (η : ℝ) (hη : η ∈ parameterInterval S) := symmetric_cells (hc η hη)
  have hZ (k : K) :=
    frozen_neumann_except_countably hD ha ((abs_nonneg _).trans (hS 0)) k.property
      (hac k k.property.1) huc (RationalLimit.direction_norm k.property.1) hc hsym hH (hQ k)
  choose Z hZcount hZne using hZ
  refine ⟨⋃ k : K, Z k, countable_iUnion hZcount, ?_⟩
  intro η hη hz Ω hball g hg h hh k hk
  let j : K := ⟨k, hk⟩
  have hn := RationalLimit.direction_norm hk.1
  have he := coefficient_elliptic hS hη
  have hs := coefficient_smooth ha η
  have hgin := neumann_input_smooth ha u
  obtain ⟨r, hr⟩ := Lipschitz.Neumann.proof (D + 1) hd
  obtain ⟨M, _, hM⟩ := RateCoefficientFinite.proof (denseCoefficient a η) r hs
  obtain ⟨B, _, hB⟩ := hr 1 one_pos Ω (1 / 2) M
  obtain ⟨_, _, v, hvae, _, hvLip⟩ :=
    hB _ _ (χ η) (χstar η) (H η) g he hs hM hgin (hc η hη) hg
  let C : ℝ≥0 := Real.toNNReal (B * rmsC1 Ω (denseNeumann a u))
  have hvL : LipschitzOnWith C v (boundary Ω) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [dist_eq_norm]
      exact (hvLip x hx y hy).trans
        (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)
  have hv : ContinuousDatum Ω g v := ⟨hvL.continuousOn, hvae⟩
  obtain ⟨hb, hnor⟩ := KinkBallNormal.proof Ω hd hball
  have hx : direction k ∈ boundary Ω := by
    rw [hb, Metric.mem_sphere, dist_zero_right, hn]
  obtain ⟨ω, hω, ho, hne⟩ := hZne j η hη (fun h => hz (mem_iUnion.mpr ⟨j, h⟩))
  obtain ⟨E, hconeE, hEeq⟩ := hE j η hη Ω g v (direction k) hx (hnor _ hx) hg hv
  obtain ⟨ellH, _, heH, _⟩ := (hc η hη).2.2.2.2.2.2.2.2
  exact neumann_discontinuous_at hD hball hn hvL hv hh heH (hsym η hη) (fun l => Q j l η)
    hconeE hEeq hω ho hne

end BoundaryLayers.DenseKinks

namespace BoundaryLayers.KinksEverywhere

/-- The simultaneous kinks and discontinuity at all rational normals. -/
public theorem of_inputs
    (hD : ConeData.Dirichlet.Stmt) (hN : ConeData.Neumann.Stmt)
    (hslow : RegSlowSolution.Stmt) (hlayer : RegRationalLayer.Stmt)
    (hcell : RegCellAnalytic.Stmt) (htail : RegTailAnalytic.Stmt)
    (hdiff : Regularity.Differentiable.Stmt) : KinksEverywhere.Stmt := by
  intro D a u S hd ha hS hac huc
  obtain ⟨χ, χstar, H, hc, _, hχs⟩ := DenseKinks.dense_cells ha hS
  obtain ⟨ZD, hZD, hDir⟩ := DenseKinks.dirichlet_dense hD hslow hlayer hcell htail
    hd ha hS hac huc hc hχs
  obtain ⟨ZN, hZN, hNeu⟩ := DenseKinks.neumann_dense hN hslow hlayer hcell htail
    hd ha hS hac huc hc
  obtain ⟨ZW, hZW, hDisc⟩ := DenseKinks.neumann_discontinuous_except_countably hN hslow hlayer hcell htail
    hd ha hS hac huc hc
  refine ⟨UnitBallDomain.proof (D + 1) (by omega), DenseKinks.dirichlet_input_smooth ha u,
    DenseKinks.neumann_input_smooth ha u, (ZD ∪ ZN) ∪ ZW, (hZD.union hZN).union hZW, ?_⟩
  intro η hη hI
  have he := DenseKinks.coefficient_elliptic hS hI
  refine ⟨⟨1 / 2, he⟩, DenseKinks.coefficient_smooth ha η, χ η, χstar η, H η, hc η hI, ?_⟩
  intro Ω hball
  obtain ⟨gD, hgD, hDK⟩ := hDir η hI (fun hz => hη (Or.inl (Or.inl hz))) Ω hball
  obtain ⟨gN, hgN, hNK⟩ := hNeu η hI (fun hz => hη (Or.inl (Or.inr hz))) Ω hball
  obtain ⟨h, hh⟩ := DenseKinks.dense_neumann_weak hdiff hd hball he ha (hc η hI) hgN
  exact ⟨gD, gN, h, hgD, hgN, hh, fun k hk => ⟨hDK k hk, hNK k hk,
    hDisc η hI (fun hz => hη (Or.inr hz)) Ω hball gN hgN h hh k hk⟩⟩

end BoundaryLayers.KinksEverywhere
