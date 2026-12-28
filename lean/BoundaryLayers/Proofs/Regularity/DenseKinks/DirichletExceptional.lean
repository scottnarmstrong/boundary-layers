/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.DenseKinks.DirichletCone
public import BoundaryLayers.Proofs.Regularity.DenseKinks.DirichletVariation
import BoundaryLayers.Proofs.Regularity.Ball.Modes

/-! Counting the exceptional parameters for the Dirichlet energy. -/

open Set Filter
open scoped Topology

noncomputable section

namespace BoundaryLayers.DenseKinks

variable {d : ℕ}

/-- The calculated first variation makes the scalar Dirichlet energy nonzero
outside a countable set in the ellipticity interval. -/
public theorem dirichlet_energy_except_countably
    (hslow : RegSlowSolution.Stmt) {I : Set ℝ} (hI : IsPreconnected I)
    (hopen : IsOpen I) (h₀ : 0 ∈ I)
    {a : Point d → ℝ} (ha : TorusSmooth a) {u : Point d}
    {k : PhaseMode d} (hk : PrimitiveVector k) (hn : ‖direction k‖ = 1)
    (hak : cellCoeff (fun y => (a y : ℂ)) k ≠ 0) (huk : inner ℝ u (lattice k) ≠ 0)
    {ω : Point d} (hω : ‖ω‖ = 1) (ho : inner ℝ (direction k) ω = 0)
    {H : ℝ → Tensor d 1} {φ ψ : ℝ → Field d 1}
    (hH : ∀ η ∈ I, (∃ ell, Elliptic ell (fun _ => H η)) ∧ ∀ i j, H η i j = H η j i)
    (hplane : ∀ η ∈ I, PlaneFunction (direction k) (φ η) ∧ PlaneFunction (direction k) (ψ η))
    (hφ : ∀ η ∈ I, AnalyticFamily η (fun t => phaseSlice (φ t)))
    (hψ : ∀ η ∈ I, AnalyticFamily η (fun t => phaseSlice (ψ t)))
    {X : ℝ → PhaseMode d → PhaseVec (Fin 1)} (hX : AnalyticFamily 0 X)
    (hfactor : ∀ᶠ η in 𝓝 0, ∀ j, phaseSlice (ψ η) j = η • X η j)
    (htest : ∀ c : ℤ, c ≠ 0 → X 0 (c • k) 0 = -Complex.I *
      ((inner ℝ (direction k) (phaseFreq (c • k)) / ‖phaseFreq (c • k)‖ ^ 2 : ℝ) : ℂ) *
        cellCoeff (fun y => (a y : ℂ)) (c • k))
    (hdata : ∀ c : ℤ, c ≠ 0 → phaseSlice (φ 0) (c • k) 0 = -Complex.I *
      (inner ℝ (phaseFreq (c • k)) u : ℂ) * cellCoeff (fun y => (a y : ℂ)) (c • k)) :
    ∃ Z : Set ℝ, Z.Countable ∧ ∀ η ∈ I, η ∉ Z →
      ∃ N ≠ 0, ValueEnergy (H η) k (φ η) (ψ η) ω N := by
  let F : ℝ → ℝ := fun η => weightedPair k (phaseSlice (ψ η)) (phaseSlice (φ η))
  have hf : AnalyticOnNhd ℝ F I := fun η hη => weightedPair_analytic hk.1 (hψ η hη) (hφ η hη)
  have hd : HasDerivAt F (inner ℝ (direction k) u * variationSum a k) 0 := by
    rw [← dirichlet_variation_formula a u hk.1 htest hdata]
    exact weightedPair_firstVariation hk.1 hX (hφ 0 h₀) hfactor
  have hd₀ : inner ℝ (direction k) u * variationSum a k ≠ 0 := by
    have hkn : ‖lattice k‖ ≠ 0 := by
      have h := Ball.lattice_norm_ge hk.1
      linarith
    apply mul_ne_zero _ (variationSum_pos ha hk.1 hak).ne'
    rw [direction, real_inner_smul_left, real_inner_comm u (lattice k)]
    exact mul_ne_zero (inv_ne_zero hkn) huk
  have hnz : ¬ EqOn F 0 I := by
    intro heq
    have hi : ∀ᶠ η in 𝓝 0, η ∈ I := hopen.mem_nhds h₀
    have he : F =ᶠ[𝓝 0] 0 := hi.mono fun η hη => heq hη
    exact hd₀ ((hd.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const 0 (0 : ℝ)))
  refine ⟨{η ∈ I | F η = 0}, countable_analytic_zeros hI hf hnz, ?_⟩
  intro η hη hz
  obtain ⟨⟨ell, he⟩, hs⟩ := hH η hη
  obtain ⟨hφp, hψp⟩ := hplane η hη
  obtain ⟨R, hR, hE⟩ := dirichlet_scalar_energy hslow he hs hk hn hω ho hφp hψp
  refine ⟨R * F η, mul_ne_zero hR.ne' fun h => hz ⟨hη, h⟩, ?_⟩
  exact hE

end BoundaryLayers.DenseKinks
