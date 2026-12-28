/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Pole

/-! Slow rows of the layer generator at the pole. -/

noncomputable section

namespace BoundaryLayers.SlowColumns

open ContinuousLinearMap

variable {V U W G : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

omit [CompleteSpace W] [CompleteSpace G] in
public theorem adjoint_phase_slow (o : LayerOps U W G) {K : ℝ} (h : o.IsLayer K)
    (s : V →L[ℂ] U) (a : ℝ)
    (hp : ∀ v, o.phase (s v) = (Complex.I * (a : ℂ)) • s v) (u : U) :
    adjoint s (o.phase u) = (Complex.I * (a : ℂ)) • adjoint s u := by
  let μ : ℂ := Complex.I * (a : ℂ)
  have hμ : starRingEnd ℂ μ = -μ := by
    apply Complex.ext <;> simp [μ]
  apply ext_inner_left ℂ
  intro v
  rw [adjoint_inner_right, inner_smul_right, adjoint_inner_right]
  have hsk := h.skew (s v) u
  rw [hp, inner_smul_left] at hsk
  change starRingEnd ℂ μ * inner ℂ (s v) u = -inner ℂ (s v) (o.phase u) at hsk
  rw [hμ, neg_mul] at hsk
  exact (neg_injective hsk).symm

omit [CompleteSpace W] in
public theorem adjoint_tangent_slow (o : LayerOps U W G) (s : V →L[ℂ] U)
    (ρ : ℝ) (τ : V →L[ℂ] G)
    (ht : ∀ v, o.tangent (s v) = (ρ : ℂ) • τ v) :
    (adjoint s).comp (adjoint o.tangent) = (ρ : ℂ) • adjoint τ := by
  rw [← adjoint_comp, show o.tangent.comp s = (ρ : ℂ) • τ from ext ht]
  apply ContinuousLinearMap.ext
  intro g
  apply ext_inner_left ℂ
  intro v
  simp only [smul_apply, adjoint_inner_right, inner_smul_right,
    inner_smul_left, Complex.conj_ofReal]

public theorem generator_slow_flux (o : LayerOps U W G) {K : ℝ} (h : o.IsLayer K)
    (s : V →L[ℂ] U) (ρ a : ℝ) (τ : V →L[ℂ] G)
    (hp : ∀ v, o.phase (s v) = (Complex.I * (a : ℂ)) • s v)
    (ht : ∀ v, o.tangent (s v) = (ρ : ℂ) • τ v) (z : U × U) :
    adjoint s (o.generator z).2 =
      (Complex.I * (a : ℂ)) • adjoint s z.2 - (ρ : ℂ) • adjoint τ (o.flux z) := by
  change adjoint s (o.phase z.2 - adjoint o.tangent (o.flux z)) = _
  rw [map_sub, adjoint_phase_slow o h s a hp,
    show adjoint s (adjoint o.tangent (o.flux z)) =
      ((adjoint s).comp (adjoint o.tangent)) (o.flux z) from rfl,
    adjoint_tangent_slow o s ρ τ ht]
  rfl

public theorem other_slow_flux (o : LayerOps U W G) {K : ℝ} (h : o.IsLayer K)
    (s : V →L[ℂ] U) (ρ a a₀ : ℝ) (τ : V →L[ℂ] G)
    (hp : ∀ v, o.phase (s v) = (Complex.I * (a : ℂ)) • s v)
    (ht : ∀ v, o.tangent (s v) = (ρ : ℂ) • τ v)
    (Z : V × V →L[ℂ] U × U) (H : V × V →L[ℂ] U) (F : V × V →L[ℂ] G)
    (D : V × V →L[ℂ] V × V) (z : V × V)
    (hZ : ∀ w, (Z w).2 = (ρ : ℂ) • H w)
    (hF : o.flux (Z z) = (ρ : ℂ) • F z)
    (hI : o.generator (Z z) = Z ((Complex.I * (a₀ : ℂ)) • z + (ρ : ℂ) • D z))
    (hsep : a ≠ a₀) :
    adjoint s (Z z).2 = (ρ : ℂ) ^ 2 •
      ((Complex.I * (a : ℂ) - Complex.I * (a₀ : ℂ))⁻¹ •
        (adjoint s (H (D z)) + adjoint τ (F z))) := by
  let μ : ℂ := Complex.I * (a : ℂ)
  let ν : ℂ := Complex.I * (a₀ : ℂ)
  have hgap : μ - ν ≠ 0 := by
    intro hz
    have he := congrArg Complex.im (sub_eq_zero.mp hz)
    apply hsep
    simpa [μ, ν, Complex.mul_im] using he
  have hrow := generator_slow_flux o h s ρ a τ hp ht (Z z)
  rw [hI, hZ, hZ, hF] at hrow
  simp only [map_add, map_smul] at hrow
  change (ρ : ℂ) • (ν • adjoint s (H z) + (ρ : ℂ) • adjoint s (H (D z))) =
    μ • ((ρ : ℂ) • adjoint s (H z)) - (ρ : ℂ) • ((ρ : ℂ) • adjoint τ (F z)) at hrow
  have hd : (μ - ν) • ((ρ : ℂ) • adjoint s (H z)) =
      (ρ : ℂ) ^ 2 • (adjoint s (H (D z)) + adjoint τ (F z)) := by
    have he := congrArg (fun v : V => v + (ρ : ℂ) • ((ρ : ℂ) • adjoint τ (F z)) -
      (ρ : ℂ) • (ν • adjoint s (H z))) hrow
    calc
      _ = (μ • ((ρ : ℂ) • adjoint s (H z)) - (ρ : ℂ) • ((ρ : ℂ) • adjoint τ (F z))) +
          (ρ : ℂ) • ((ρ : ℂ) • adjoint τ (F z)) - (ρ : ℂ) • (ν • adjoint s (H z)) := by module
      _ = (ρ : ℂ) • (ν • adjoint s (H z) + (ρ : ℂ) • adjoint s (H (D z))) +
          (ρ : ℂ) • ((ρ : ℂ) • adjoint τ (F z)) - (ρ : ℂ) • (ν • adjoint s (H z)) := he.symm
      _ = _ := by module
  rw [hZ, map_smul, ← inv_smul_smul₀ hgap ((ρ : ℂ) • adjoint s (H z)), hd]
  rw [smul_comm]

end BoundaryLayers.SlowColumns
