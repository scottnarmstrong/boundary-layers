/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SlowColumns.PhaseBounds
public import BoundaryLayers.Proofs.Regularity.SlowColumns.Family
import all BoundaryLayers.Proofs.Regularity.Layer.Family

/-! Derivative bounds for the reconstructed columns of the slow-pair lemma. -/

noncomputable section

namespace BoundaryLayers.SlowColumns

open Set ContinuousLinearMap RegLayer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem pb_gap_inverse {S : Set E} {K : ℝ} {e : ℕ → ℕ}
    (hK : 2 ≤ K) (hS : IsOpen S) {a₁ a₂ : E → ℝ}
    (h₁ : PowerBound S K e a₁) (h₂ : PowerBound S K e a₂)
    (hgap : ∀ x ∈ S, (K ^ 2)⁻¹ ≤ |a₁ x - a₂ x|) :
    ∃ eg, eg = (fun n => eI (eA e e) 2 n) ∧
      PowerBound S K eg (fun x => (Complex.I * (a₁ x : ℂ) - Complex.I * (a₂ x : ℂ))⁻¹) := by
  refine ⟨eI (eA e e) 2, rfl, ?_⟩
  let g (x : E) := Complex.I * (a₁ x : ℂ) - Complex.I * (a₂ x : ℂ)
  have hnorm (x : E) : ‖g x‖ = |a₁ x - a₂ x| := by
    rw [show g x = Complex.I * ((a₁ x - a₂ x : ℝ) : ℂ) by simp [g, mul_sub], norm_mul,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hpos (x : E) (hx : x ∈ S) : 0 < ‖g x‖ := by
    rw [hnorm]
    exact (by positivity : 0 < (K ^ 2)⁻¹).trans_le (hgap x hx)
  have hinv := pb_inverse (m := 2) (pb_sub (pb_phase hS h₁) (pb_phase hS h₂) hS hK) hS hK
    (fun x hx => isUnit_iff_ne_zero.mpr (norm_pos_iff.mp (hpos x hx))) (fun x hx => by
      rw [Ring.inverse_eq_inv, norm_inv, hnorm]
      exact (inv_anti₀ (by positivity) (hgap x hx)).trans_eq (inv_inv _))
  simpa only [Ring.inverse_eq_inv] using hinv

public theorem column_bounds (e el ed ex : ℕ → ℕ) :
    ∃ eb, ∀ (σ E V F U W G : Type) [Fintype σ] [DecidableEq σ]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
      [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
      [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U] [FiniteDimensional ℂ U]
      [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] [FiniteDimensional ℂ W]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] [FiniteDimensional ℂ G]
      (S : Set E) (K : ℝ) (slow : σ → V →L[ℂ] U) (fast : F →L[ℂ] U) (j : σ)
      (o : E → LayerOps U W G) (a : σ → E → ℝ) (τ : σ → E → V →L[ℂ] G)
      (L : E → V × V →L[ℂ] U × U) (D : E → V × V →L[ℂ] V × V) (X : E → V →L[ℂ] V),
      2 ≤ K → IsOpen S → PoleSplit slow fast → (Fintype.card σ : ℝ) ≤ K →
      (∀ x ∈ S, (o x).IsLayer K) →
      PowerBound S K e (fun x => (o x).normal) →
      PowerBound S K e (fun x => (o x).tangent) →
      PowerBound S K e (fun x => (o x).phase) →
      PowerBound S K e (fun x => (o x).embed) →
      PowerBound S K e (fun x => (o x).coeff) →
      (∀ k, PowerBound S K e (τ k)) → (∀ k, PowerBound S K e (a k)) →
      (∀ k ≠ j, ∀ x ∈ S, (K ^ 2)⁻¹ ≤ |a k x - a j x|) →
      PowerBound S K el L → PowerBound S K ed D → PowerBound S K ex X →
      PowerBound S K eb (fun x => potentialCorrection (L x) (X x)) ∧
      PowerBound S K eb (fun x => slowFluxCorrection slow j (o x) (fun k => τ k x)
        (fun k => a k x) (L x) (D x) (X x)) ∧
      PowerBound S K eb X ∧ PowerBound S K eb (fun x => fastFluxCorrection fast (L x) (X x)) := by
  classical
  obtain ⟨elayer, hLayer⟩ := RegLayerFamily.proof e
  obtain ⟨_, eflux, _, hForce⟩ := forcing_bounds e
  let z : ℕ → ℕ := fun _ => 0
  let eJ n := max 0 (ex n)
  let ep := eC z (eC el eJ)
  let er := eC z ep
  let eL := eC z el
  let eF := eA (eC elayer el) eflux
  let eTerm := eC z (eC (eI (eA e e) 2)
      (eC (eA (eC z (eC eL ed)) (eC e eF)) eJ))
  let eq n := eTerm n + 1
  let eb n := max (max (ep n) (eq n)) (max (ex n) (er n))
  refine ⟨eb, ?_⟩
  intro σ E V F U W G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    S K slow fast j o a τ L D X hK hS hsplit hcard hLay hn ht hp he hc hτ ha hg hL hD hX
  have hK1 : 1 ≤ K := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hsn (k : σ) : ‖slow k‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun v => by rw [hsplit.slow_norm, one_mul]
  have hsan (k : σ) : ‖ContinuousLinearMap.adjoint (slow k)‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]; exact hsn k
  have hfn : ‖fast‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun f => by rw [hsplit.fast_norm, one_mul]
  have hfan : ‖ContinuousLinearMap.adjoint fast‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
  have hJ := pb_prodCLM hS hK1
    (pb_const (S := S) (K := K) (ContinuousLinearMap.id ℂ V) norm_id_le) hX
  have hFst := pb_const (S := S) (K := K) (fst ℂ U U) (ContinuousLinearMap.norm_fst_le ℂ U U)
  have hSnd := pb_const (S := S) (K := K) (snd ℂ U U) (ContinuousLinearMap.norm_snd_le ℂ U U)
  have hP := pb_comp hFst (pb_comp hL hJ hS hK) hS hK
  have hR := pb_comp (pb_const (S := S) (K := K) _ hfan) (pb_comp hSnd (pb_comp hL hJ hS hK) hS hK) hS hK
  obtain ⟨_, _, hFlux, _⟩ := hLayer E U W G o S K hK hS hLay hn ht hp he hc
  obtain ⟨_, hF, _⟩ := hForce E V U W G S K o (τ j) hK hS hLay hn ht he hc (hτ j)
  have hNF : PowerBound S K eF (fun x => normalizedFlux (o x) (τ j x) (L x)) :=
    pb_add (pb_comp hFlux hL hS hK) hF hS hK
  let T (k : {k // k ≠ j}) (x : E) : V →L[ℂ] U :=
    (slow k.1).comp ((Complex.I * (a k.1 x : ℂ) - Complex.I * (a j x : ℂ))⁻¹ •
      ((((ContinuousLinearMap.adjoint (slow k.1)).comp (((snd ℂ U U).comp (L x)).comp (D x))) +
        (ContinuousLinearMap.adjoint (τ k.1 x)).comp (normalizedFlux (o x) (τ j x) (L x))).comp
          ((ContinuousLinearMap.id ℂ V).prod (X x))))
  have hT (k : {k // k ≠ j}) : PowerBound S K eTerm (T k) := by
    obtain ⟨_, hel, hg'⟩ := pb_gap_inverse hK hS (ha k.1) (ha j) (hg k.1 k.property)
    rw [hel] at hg'
    have h₁ := pb_comp (pb_const (S := S) (K := K) _ (hsan k.1))
      (pb_comp (pb_comp hSnd hL hS hK) hD hS hK) hS hK
    have h₂ := pb_comp (pb_adjoint (hτ k.1) hS) hNF hS hK
    exact pb_comp (pb_const (S := S) (K := K) _ (hsn k.1))
      (pb_smul_complex hS hK hg' (pb_comp (pb_add h₁ h₂ hS hK) hJ hS hK)) hS hK
  have hcard' : (Fintype.card {k // k ≠ j} : ℝ) ≤ K :=
    (by exact_mod_cast Fintype.card_le_of_injective Subtype.val Subtype.val_injective :
      (Fintype.card {k // k ≠ j} : ℝ) ≤ Fintype.card σ).trans hcard
  have hQ := pb_sum_card hK0 hcard' hS T hT
  have hQeq : (fun x => slowFluxCorrection slow j (o x) (fun k => τ k x) (fun k => a k x)
      (L x) (D x) (X x)) = fun x => ∑ k, T k x := by
    funext x
    apply ContinuousLinearMap.ext
    intro v
    simp [slowFluxCorrection, slowWrite, T, sum_apply, comp_apply, proj_apply]
  refine ⟨pb_mono hP hK1 (fun n => (le_max_left _ _).trans (le_max_left _ _)), ?_,
    pb_mono hX hK1 (fun n => (le_max_left _ _).trans (le_max_right _ _)),
    pb_mono hR hK1 (fun n => (le_max_right _ _).trans (le_max_right _ _))⟩
  rw [hQeq]
  exact pb_mono hQ hK1 (fun n => (le_max_right _ _).trans (le_max_left _ _))

end BoundaryLayers.SlowColumns
