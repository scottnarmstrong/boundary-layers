/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SlowColumns.Family
public import BoundaryLayers.Proofs.Regularity.SlowColumns.Polynomial
import all BoundaryLayers.Proofs.Regularity.Layer.Family

/-! Bounds for the full coefficient family in the slow-pair lemma. -/

noncomputable section

namespace BoundaryLayers.SlowColumns

open Set ContinuousLinearMap RegLayer

variable {σ V F : Type} [Fintype σ] [DecidableEq σ]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup F] [NormedSpace ℂ F]
  {j : σ}

local notation "LJ" => (V × V →L[ℂ] Complement V F j)
local instance : SeminormedAddCommGroup LJ := ContinuousLinearMap.toSeminormedAddCommGroup
local instance : NormedSpace ℂ LJ := ContinuousLinearMap.toNormedSpace
local instance : SeminormedAddCommGroup (LJ →L[ℂ] LJ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup
local instance : NormedSpace ℂ (LJ →L[ℂ] LJ) := ContinuousLinearMap.toNormedSpace

public theorem lift_coefficient_bounds (e : ℕ → ℕ) :
    ∃ ec : ℕ → ℕ, (∀ n, e n ≤ ec n) ∧
    ∀ (σ E V F U W G : Type) [Fintype σ] [DecidableEq σ]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
      [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
      [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U] [FiniteDimensional ℂ U]
      [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] [FiniteDimensional ℂ W]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] [FiniteDimensional ℂ G]
      (S : Set E) (K : ℝ) (slow : σ → V →L[ℂ] U) (fast : F →L[ℂ] U) (j : σ)
      (o : E → LayerOps U W G) (τ : E → V →L[ℂ] G) (μ ρ : E → ℂ),
      2 ≤ K → IsOpen S → PoleSplit slow fast → (Fintype.card σ : ℝ) ≤ K →
      (∀ x ∈ S, (o x).IsLayer K) →
      PowerBound S K e (fun x => (o x).normal) →
      PowerBound S K e (fun x => (o x).tangent) →
      PowerBound S K e (fun x => (o x).phase) →
      PowerBound S K e (fun x => (o x).embed) →
      PowerBound S K e (fun x => (o x).coeff) →
      PowerBound S K e τ → PowerBound S K e μ → PowerBound S K e ρ →
      PowerBound S K ec (fun x => liftConstant slow fast j (o x) (τ x) (μ x)) ∧
      operatorBound (X := V × V →L[ℂ] Complement V F j) S K ec (fun x =>
          liftLinear slow fast j (o x) (τ x) (μ x) (ρ x)) ∧
      bilinearBound (X := V × V →L[ℂ] Complement V F j) S K ec (fun x =>
          liftQuadratic slow fast j (o x) (τ x) (ρ x)) := by
  obtain ⟨el, hlayer⟩ := RegLayerFamily.proof e
  obtain ⟨_, _, eg, hforce⟩ := forcing_bounds e
  obtain ⟨ed, hred⟩ := reduced_bounds e 0
  let z : ℕ → ℕ := fun _ => 0
  let w : ℕ → ℕ := fun _ => 2
  let t := eA el (eC e z)
  let ep := eC z (eA (eC t z) eg)
  let eq := eA (eC z (eC t w)) (eC e ed)
  let eRows := fun n => max (eC z (eC e el) n) (sm (eC e el) n)
  let er := eC (sm e) (eC eRows w)
  let ec := fun n => max (max (e n) (ep n)) (max (eq n) (er n))
  refine ⟨ec, fun n => (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  intro σ E V F U W G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S K slow fast j o τ μ ρ
    hK hS hsplit hcard hLayer hn ht hp he hc hτ hμ hρ
  have hK0 : 0 ≤ K := by linarith
  have hK1 : 1 ≤ K := by linarith
  obtain ⟨hSlope, _, hFlux, hGen⟩ := hlayer E U W G o S K hK hS hLayer hn ht hp he hc
  obtain ⟨_, _, hG⟩ := hforce E V U W G S K o τ hK hS hLayer hn ht he hc hτ
  have hsn : ‖slow j‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun v => by rw [hsplit.slow_norm, one_mul]
  have hsan : ‖ContinuousLinearMap.adjoint (slow j)‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
  have hRead := pb_const (S := S) (K := K) (readComplement slow fast j) (norm_readComplement slow fast j hsplit)
  have hWriteN : ‖writeComplement slow fast j‖ ≤ K ^ 2 := by
    refine (norm_writeComplement slow fast j hsplit).trans ?_
    nlinarith
  have hWrite := pb_const_power (S := S) hK0 (writeComplement slow fast j) hWriteN
  have hZ : ‖normalizedCorrection slow fast j (0 : V × V →L[ℂ] Complement V F j)‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro v
    change ‖((0 : U), slow j v.2) + writeComplement slow fast j (0 : Complement V F j)‖ ≤ 1 * ‖v‖
    rw [map_zero, add_zero, one_mul, Prod.norm_mk, norm_zero, hsplit.slow_norm, max_eq_right (norm_nonneg _)]
    exact _root_.norm_snd_le _
  have hZero := pb_const (S := S) (K := K) (normalizedCorrection slow fast j (0 : V × V →L[ℂ] Complement V F j)) hZ
  have hId := pb_const (S := S) (K := K) (ContinuousLinearMap.id ℂ (U × U)) norm_id_le
  have hPh := pb_smul_complex (A := U × U →L[ℂ] U × U) hS hK hμ hId
  have hT := pb_sub hGen hPh hS hK
  have hP := pb_comp hRead (pb_add (pb_comp hT hZero hS hK) hG hS hK) hS hK
  have hA := pb_comp hRead (pb_comp hT hWrite hS hK) hS hK
  have hD := hred E V U W G S K o τ (slow j) (fun _ => normalizedCorrection slow fast j 0)
    hK hS hLayer hsn hn ht hp he hc hτ
    (pb_mono hZero hK1 (fun n => Nat.zero_le (e n + 0)))
  obtain ⟨eq', heq', hQ⟩ := pb_lift_linear _ _ _ hS hK _ _ ρ hA hD hρ
  have hsa := pb_const (S := S) (K := K) (ContinuousLinearMap.adjoint (slow j)) hsan
  have hLeft := pb_comp hsa (pb_comp (pb_adjoint he hS) hSlope hS hK) hS hK
  have hRight := pb_comp (pb_adjoint hτ hS) hFlux hS hK
  have hNeg : PowerBound S K (sm (eC e el))
      (fun x => -((ContinuousLinearMap.adjoint (τ x)).comp (o x).flux)) :=
    pb_of_bd fun n => (pb_bd hRight hK1 n).neg
  have hRows : PowerBound S K eRows (fun x => reducedRows (o x) (τ x) (slow j)) :=
    pb_prodCLM hS hK1 hLeft hNeg
  have hNR : PowerBound S K (sm e) (fun x => -ρ x) :=
    pb_of_bd fun n => (pb_bd hρ hK1 n).neg
  obtain ⟨er', her', hR⟩ := pb_lift_quadratic _ _ hS hK _ _
    (pb_comp hRows hWrite hS hK) hNR
  have hp' : PowerBound S K ep (fun x => liftConstant slow fast j (o x) (τ x) (μ x)) := by
    simp only [liftConstant, liftEquation, zero_smul, sub_zero]
    exact hP
  have hq' : operatorBound (X := V × V →L[ℂ] Complement V F j) S K eq (fun x =>
      liftLinear slow fast j (o x) (τ x) (μ x) (ρ x)) := by
    rw [heq'] at hQ
    exact hQ
  have hr' : bilinearBound (X := V × V →L[ℂ] Complement V F j) S K er (fun x =>
      liftQuadratic slow fast j (o x) (τ x) (ρ x)) := by
    rw [her'] at hR
    exact hR
  exact ⟨pb_mono hp' hK1 (fun n => (le_max_right _ _).trans (le_max_left _ _)),
    pb_mono hq' hK1 (fun n => (le_max_left _ _).trans (le_max_right _ _)),
    pb_mono hr' hK1 (fun n => (le_max_right _ _).trans (le_max_right _ _))⟩

end BoundaryLayers.SlowColumns
