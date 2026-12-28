/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SlowColumns.LiftEnergy
public import BoundaryLayers.Proofs.Regularity.SlowColumns.Bounds
import all BoundaryLayers.Proofs.Regularity.Layer.Family

/-! Derivative bounds for the normalized forcing in the slow-pair lemma. -/

noncomputable section

namespace BoundaryLayers.SlowColumns

open Set ContinuousLinearMap RegLayer
open scoped ContDiff

public theorem forcing_bounds (e : ℕ → ℕ) :
    ∃ es ef eg : ℕ → ℕ, ∀ (E V U W G : Type)
      [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
      [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
      [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] [FiniteDimensional ℂ W]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
      (S : Set E) (K : ℝ) (o : E → LayerOps U W G) (τ : E → V →L[ℂ] G),
      2 ≤ K → IsOpen S → (∀ x ∈ S, (o x).IsLayer K) →
      PowerBound S K e (fun x => (o x).normal) →
      PowerBound S K e (fun x => (o x).tangent) →
      PowerBound S K e (fun x => (o x).embed) →
      PowerBound S K e (fun x => (o x).coeff) →
      PowerBound S K e τ →
      PowerBound S K es (fun x => slopeForcing (o x) (τ x)) ∧
      PowerBound S K ef (fun x => fluxForcing (o x) (τ x)) ∧
      PowerBound S K eg (fun x => generatorForcing (o x) (τ x)) := by
  let eτ := eC e (fun _ => 0)
  let es := eC (eI (eC e (eC e e)) 1) (eC e (eC e eτ))
  let ef := eC e (eA eτ (eC e es))
  refine ⟨es, ef, (fun j => max (eC e es j) (sm (eC e ef) j)), ?_⟩
  intro E V U W G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S K o τ hK hS hl hn ht he hc hτ
  have hK0 : 0 < K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hNormal := pb_adjoint hn hS
  have hEmbed := pb_adjoint he hS
  have hTangent := pb_adjoint ht hS
  have hblock := pb_comp hNormal (pb_comp hc hn hS hK) hS hK
  have hi := pb_inverse (A := fun x => (o x).block) (m := 1) hblock hS hK
    (fun x hx => isUnit_block (hl x hx) hK0)
    (fun x hx => by simpa only [pow_one, ringInverse_eq_inverse] using norm_inverse_block (hl x hx) hK0)
  have hInv : PowerBound S K (eI (eC e (eC e e)) 1) (fun x => ContinuousLinearMap.inverse (o x).block) := by
    simpa only [ringInverse_eq_inverse] using hi
  have hτ' := pb_comp hτ
    (pb_const (S := S) (K := K) (fst ℂ V V) (ContinuousLinearMap.norm_fst_le ℂ V V)) hS hK
  have hs := pb_comp hInv (pb_comp hNormal (pb_comp hc hτ' hS hK) hS hK) hS hK
  have hs' : PowerBound S K es (fun x => slopeForcing (o x) (τ x)) := hs
  have hf := pb_comp hc (pb_sub hτ' (pb_comp hn hs' hS hK) hS hK) hS hK
  have hf' : PowerBound S K ef (fun x => fluxForcing (o x) (τ x)) := hf
  have hleft := pb_comp hEmbed hs' hS hK
  have hright := pb_comp hTangent hf' hS hK
  have hright' : PowerBound S K (sm (eC e ef)) (fun x => -((ContinuousLinearMap.adjoint (o x).tangent).comp
      (fluxForcing (o x) (τ x)))) :=
    pb_of_bd fun n => (pb_bd hright hK1 n).neg
  exact ⟨hs', hf', pb_prodCLM hS hK1 hleft hright'⟩

public theorem reduced_bounds (e : ℕ → ℕ) (m : ℕ) :
    ∃ ed : ℕ → ℕ, ∀ (E V U W G : Type)
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
      [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U] [FiniteDimensional ℂ U]
      [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] [FiniteDimensional ℂ W]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] [FiniteDimensional ℂ G]
      (S : Set E) (K : ℝ) (o : E → LayerOps U W G) (τ : E → V →L[ℂ] G)
      (s : V →L[ℂ] U) (L : E → V × V →L[ℂ] U × U),
      2 ≤ K → IsOpen S → (∀ x ∈ S, (o x).IsLayer K) → ‖s‖ ≤ 1 →
      PowerBound S K e (fun x => (o x).normal) →
      PowerBound S K e (fun x => (o x).tangent) →
      PowerBound S K e (fun x => (o x).phase) →
      PowerBound S K e (fun x => (o x).embed) →
      PowerBound S K e (fun x => (o x).coeff) →
      PowerBound S K e τ → PowerBound S K (fun j => e j + m) L →
      PowerBound S K ed (fun x => reducedGenerator (o x) (τ x) s (L x)) := by
  obtain ⟨eL, hLayer⟩ := RegLayerFamily.proof e
  obtain ⟨es, ef, _, hForce⟩ := forcing_bounds e
  let eN := eC eL (fun j => e j + m)
  let ep := eC (fun _ => 0) (eC e (eA eN es))
  let eq := sm (eC e (eA eN ef))
  refine ⟨fun j => max (ep j) (eq j), ?_⟩
  intro E V U W G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S K o τ s L hK hS hl hs
    hn ht hp he hc hτ hL
  have hK1 : 1 ≤ K := by linarith
  obtain ⟨hSlope, _, hFlux, _⟩ := hLayer E U W G o S K hK hS hl hn ht hp he hc
  obtain ⟨hSlopeF, hFluxF, _⟩ := hForce E V U W G S K o τ hK hS hl hn ht he hc hτ
  have hNS := pb_add (pb_comp hSlope hL hS hK) hSlopeF hS hK
  have hNF := pb_add (pb_comp hFlux hL hS hK) hFluxF hS hK
  have hSe : PowerBound S K (eA eN es) (fun x => normalizedSlope (o x) (τ x) (L x)) := hNS
  have hFe : PowerBound S K (eA eN ef) (fun x => normalizedFlux (o x) (τ x) (L x)) := hNF
  have hAdj : ‖ContinuousLinearMap.adjoint s‖ ≤ 1 := by
    rwa [LinearIsometryEquiv.norm_map]
  have hleft := pb_comp (pb_const (S := S) (K := K) _ hAdj)
    (pb_comp (pb_adjoint he hS) hSe hS hK) hS hK
  have hright := pb_comp (pb_adjoint hτ hS) hFe hS hK
  have hneg : PowerBound S K eq
      (fun x => -((ContinuousLinearMap.adjoint (τ x)).comp (normalizedFlux (o x) (τ x) (L x)))) :=
    pb_of_bd fun n => (pb_bd hright hK1 n).neg
  exact pb_prodCLM hS hK1 hleft hneg

public theorem poleFamily_dissipative_nonzero {σ E V F U W G : Type}
    [Fintype σ] [DecidableEq σ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] [FiniteDimensional ℂ W]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {K c C : ℝ} {e : ℕ → ℕ} {Θ : Set E} {slow : σ → V →L[ℂ] U} {fast : F →L[ℂ] U}
    {o : ℝ × E → LayerOps U W G} {a : σ → ℝ × E → ℝ}
    {τ : σ → ℝ × E → V →L[ℂ] G}
    (hK : 2 ≤ K) (h : PoleFamily K e Θ slow fast o a τ)
    (x : ℝ × E) (hx : x ∈ Ioo (-(K ^ e 0)⁻¹) (K ^ e 0)⁻¹ ×ˢ Θ) (hρ : x.1 ≠ 0)
    (j : σ) (Y : V × V →L[ℂ] Complement V F j)
    (he : liftEquation slow fast j (o x) (τ j x) (Complex.I * (a j x : ℂ)) (x.1 : ℂ) Y = 0)
    (hc : 0 ≤ c) (hcK : 2 * c ≤ (K ^ 4)⁻¹)
    (hD : ‖reducedGenerator (o x) (τ j x) (slow j) (normalizedCorrection slow fast j Y)‖ ≤ C)
    (hsmall : 2 * |x.1| * ‖normalizedCorrection slow fast j Y‖ ^ 2 *
      ‖reducedGenerator (o x) (τ j x) (slow j) (normalizedCorrection slow fast j Y)‖ ≤ c) :
    GraphDissipative c C
      (reducedGenerator (o x) (τ j x) (slow j) (normalizedCorrection slow fast j Y)) := by
  have hn (v : V) (w : W) : inner ℂ (τ j x v) ((o x).normal w) = 0 := by
    have horth := (h.layer x hx).orthogonal w (slow j v)
    rw [h.tangent_slow x hx j v, inner_smul_right] at horth
    exact inner_eq_zero_symm.mp ((mul_eq_zero.mp horth).resolve_left (Complex.ofReal_ne_zero.mpr hρ))
  exact lift_dissipative_nonzero slow fast j (o x) hK (h.layer x hx) h.split (a j x)
    (fun k => τ k x) Y hρ (h.phase_slow x hx j) (h.tangent_slow x hx)
    (h.τ_lower x hx j) hn (fun k hk v w => h.τ_τ x hx j k v w hk.symm) (h.τ_fast x hx j)
    he hc hcK hD hsmall

end BoundaryLayers.SlowColumns
