/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Expansion.Estimates
public import BoundaryLayers.Proofs.Expansion.Parameters.Abstract
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Bounds for periodic data with a parameter, and linear combinations. Expansion paper, Section 4.3. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers.Parameters

variable {d m : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

public theorem isCompact_unitBox (d : ℕ) : IsCompact {y : Point d | ∀ i, y i ∈ Icc (0 : ℝ) 1} := by
  have h : IsCompact (univ.pi fun _ : Fin d => Icc (0 : ℝ) 1) := isCompact_univ_pi fun _ => isCompact_Icc
  have h2 := h.image (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.continuous
  convert h2 using 1
  ext y
  constructor
  · intro hy
    exact ⟨WithLp.ofLp y, fun i _ => hy i, rfl⟩
  · rintro ⟨x, hx, rfl⟩ i
    exact hx i (mem_univ i)

/-- A periodic smooth function has bounded derivatives, locally uniformly in the parameter. -/
public theorem periodic_bound {U : Set (Point d)} (hU : IsOpen U) {f : Point d × Point d → F}
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ univ)) (hp : ∀ p ∈ U, Periodic fun y => f (p, y)) {K : Set (Point d)}
    (hKU : K ⊆ U) (hK : IsCompact K) (n : ℕ) :
    ∃ M : ℝ, ∀ p ∈ K, ∀ y, ‖iteratedFDeriv ℝ n f (p, y)‖ ≤ M := by
  have hV : IsOpen (U ×ˢ (univ : Set (Point d))) := hU.prod isOpen_univ
  have hc : ContinuousOn (iteratedFDeriv ℝ n f) (U ×ˢ univ) := fun x hx =>
    (((hf.contDiffAt (hV.mem_nhds hx)).iteratedFDeriv_right (m := 0) (i := n)
      (by rw [zero_add]; exact_mod_cast le_top)).continuousAt).continuousWithinAt
  obtain ⟨M, hM⟩ := (hK.prod (isCompact_unitBox d)).exists_bound_of_continuousOn
    (hc.mono (prod_mono hKU (subset_univ _)))
  refine ⟨M, fun p hpK y => ?_⟩
  obtain ⟨z, hz, c, rfl⟩ := TorusCellRepresentative.proof d y
  have he : (fun x => f (x + (0, lattice c))) =ᶠ[𝓝 (p, z)] f := by
    filter_upwards [hV.mem_nhds (show (p, z) ∈ U ×ˢ univ from ⟨hKU hpK, mem_univ _⟩)] with x hx
    have := hp x.1 hx.1 x.2 c
    simpa [Prod.add_def] using this
  have h := (he.iteratedFDeriv ℝ n).eq_of_nhds
  rw [iteratedFDeriv_comp_add_right] at h
  have h' : iteratedFDeriv ℝ n f (p, z + lattice c) = iteratedFDeriv ℝ n f (p, z) := by
    simpa [Prod.add_def] using h
  rw [h']
  exact hM (p, z) ⟨hpK, fun i => Ico_subset_Icc_self (hz i)⟩

/-- The derivative with respect to the parameter of a periodic function is periodic. -/
public theorem periodic_paramD {U : Set (Point d)} (hU : IsOpen U) {f : Point d × Point d → F}
    (hp : ∀ p ∈ U, Periodic fun y => f (p, y)) (v : Point d) :
    ∀ p ∈ U, Periodic fun y => paramD v f (p, y) := by
  intro p hpU y c
  have he : (fun x => f (x + (0, lattice c))) =ᶠ[𝓝 (p, y)] f := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (hU.mem_nhds hpU)] with x hx
    have := hp x.1 hx x.2 c
    simpa [Prod.add_def] using this
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_right] at h
  have h' := congrArg (fun L => L (v, (0 : Point d))) h
  simpa [paramD, Prod.add_def] using h'

/-- The derivatives of a linear combination. -/
public theorem iteratedFDeriv_comb {E κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
    (c : κ → ℝ) (u : κ → E → F) (x : E) (hu : ∀ k, ContDiffAt ℝ ∞ (u k) x) (n : ℕ) :
    iteratedFDeriv ℝ n (fun y => ∑ k, c k • u k y) x = ∑ k, c k • iteratedFDeriv ℝ n (u k) x := by
  have hu' : ∀ k, ContDiffAt ℝ (n : ℕ∞ω) (u k) x := fun k => (hu k).of_le (by exact_mod_cast le_top)
  have h : ∀ k ∈ (Finset.univ : Finset κ), ContDiffAt ℝ (n : ℕ∞ω) (fun y => c k • u k y) x :=
    fun k _ => contDiffAt_const.smul (hu' k)
  rw [iteratedFDeriv_fun_sum_apply h]
  exact Finset.sum_congr rfl fun k _ => iteratedFDeriv_const_smul_apply' (hu' k)

/-- The action of a coefficient is linear in the gradient. -/
public theorem act_comb {κ : Type} [Fintype κ] (A : Tensor d m) (c : κ → ℝ) (G : κ → Fin d → Value m)
    (i : Fin d) : act A (fun j => ∑ k, c k • G k j) i = ∑ k, c k • act A (G k) i := by
  ext α
  simp only [act, vec, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm (γ := κ)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun β _ => by ring

end BoundaryLayers.Parameters
