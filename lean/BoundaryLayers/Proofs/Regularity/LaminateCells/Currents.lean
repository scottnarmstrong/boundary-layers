/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.LaminateCells.Pole
import all BoundaryLayers.Proofs.Kink.LaminateCellColumns.Cells
import all BoundaryLayers.Proofs.Regularity.RationalLayer.Main

/-! Single-entry potentials and their currents at the coordinate normal. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace BoundaryLayers.LaminateCells

variable {d : ℕ}

@[expose] public def potential (i k : Fin d) (σ : ℝ) :
    Fin d → Fin d → Field d 1 :=
  fun l j => if l = i ∧ j = k then Kink.profile i (fun s => σ * Kink.sine s) else 0

public theorem sine_deriv (s : ℝ) :
    HasDerivAt Kink.sine (2 * Real.pi * Kink.cosine s) s := by
  unfold Kink.sine Kink.cosine
  convert (Real.hasDerivAt_sin (2 * Real.pi * s)).comp s
    ((hasDerivAt_id s).const_mul (2 * Real.pi)) using 1
  · rfl
  · simp only [mul_one]
    ring

private theorem sine_smooth : ContDiff ℝ ∞ Kink.sine :=
  Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

private theorem sine_periodic : Function.Periodic Kink.sine 1 := by
  intro s
  unfold Kink.sine
  rw [mul_add, mul_one, Real.sin_add_two_pi]

public theorem potential_smooth (i k : Fin d) (σ : ℝ) (l j : Fin d) :
    TorusSmooth (potential i k σ l j) := by
  by_cases h : l = i ∧ j = k
  · rw [potential, ite_eq_left h]
    exact profile_torusSmooth i (contDiff_const.mul sine_smooth)
      (fun s => congrArg (σ * ·) (sine_periodic s))
  · rw [potential, ite_eq_right h]
    exact ⟨contDiff_const, fun _ _ => rfl⟩

public theorem potential_flux (i k : Fin d) (σ : ℝ) (n θ : Point d) :
    liftTangentDatum n (potential i k σ) θ =
      if k = i then 0 else (- (σ * (2 * Real.pi)) * n k) • Kink.profile i Kink.cosine θ := by
  classical
  unfold liftTangentDatum
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single k]
    · rw [potential, ite_eq_left ⟨rfl, rfl⟩, profile_smul]
      let P : Point d →L[ℝ] ℝ := EuclideanSpace.proj i
      have hD := (((sine_deriv (θ i)).const_mul σ).comp_hasFDerivAt θ P.hasFDerivAt).smul_const
        (basis (0 : Fin 1))
      change fderiv ℝ (fun y => (σ * Kink.sine (P y)) • basis (0 : Fin 1)) θ (tangent n i k) = _
      change HasFDerivAt (fun y => (σ * Kink.sine (P y)) • basis (0 : Fin 1)) _ θ at hD
      rw [hD.fderiv]
      change (σ * (2 * Real.pi * Kink.cosine (θ i)) * (tangent n i k) i) • basis (0 : Fin 1) = _
      rw [profile_smul]
      by_cases hki : k = i
      · subst k
        simp [tangent]
      · rw [ite_eq_right hki]
        have hk : (tangent n i k) i = -n k := by
          simp [tangent, basis, Ne.symm hki]
        rw [hk, smul_smul]
        congr 1
        ring
    · intro j _ hj
      simp [potential, hj]
    · simp
  · intro l _ hl
    simp [potential, hl]
  · simp

public theorem test_potential_flux (hd : 2 ≤ d) {η : ℝ} (hη : |η| < 1) {f : ℝ → ℝ}
    {H : Tensor d 1} (hf : ContDiff ℝ ∞ f)
    (hder : ∀ s, HasDerivAt f (√(1 - η ^ 2) / scalar η s - 1) s)
    (hH : Kink.CellProfile (⟨0, by omega⟩ : Fin d) f (√(1 - η ^ 2)) (columns ⟨0, by omega⟩ f) H)
    (n θ : Point d) (k : Fin d) :
    liftTangentDatum n (potential ⟨0, by omega⟩ k (η / (2 * Real.pi))) θ =
      neumannLiftDatum (laminate d hd η) H (columns ⟨0, by omega⟩ f) n k 0 θ := by
  rw [potential_flux, neumann_test_flux hd hη hf hder hH]
  rw [div_mul_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0)]

public theorem zero_neumann (A : Coeff d 1) (n : Point d) : NeumannLift A n 0 0 := by
  have hder (j : Fin d) : liftDeriv n j (0 : LiftFunction d 1) = 0 := by
    funext z
    simp [liftDeriv]
  have hflux (j : Fin d) : liftFlux A n (0 : LiftFunction d 1) j = 0 := by
    funext z
    ext α
    simp [liftFlux, hder, vec]
  have hlp (j : Fin d) (r : ℕ) :
      MemLp (iteratedFDeriv ℝ r (liftDeriv n j (0 : LiftFunction d 1))) 2 (cylinderMeasure d) := by
    rw [hder]
    have hzero : iteratedFDeriv ℝ r (0 : LiftFunction d 1) = 0 :=
      iteratedFDeriv_fun_zero
    rw [hzero]
    exact MemLp.zero (ε := (Point d × ℝ) [×r]→L[ℝ] Value 1)
  refine ⟨⟨⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩, fun _ _ _ _ => rfl, hlp⟩,
    ?_, MemLp.zero, ?_, integrable_zero _ _ _, ?_, ?_⟩
  · intro θ t _
    simp [hflux, liftDeriv]
  · intro j
    change MemLp (fun z => fderiv ℝ (fun _ : Point d × ℝ => (0 : Value 1)) z (basis j, 0))
      2 (cylinderMeasure d)
    simp only [fderiv_const_apply, zero_apply]
    exact MemLp.zero' (ε := Value 1)
  · simp [average]
  · intro θ
    simp [hflux]

public theorem potential_current (A : Coeff d 1) (i k : Fin d) (σ : ℝ) :
    LayerCurrent A (basis i) (potential i k σ) (boundaryCurrent (basis i) (potential i k σ)) := by
  have htrace : liftTangentDatum (basis i) (potential i k σ) = 0 := by
    funext θ
    rw [potential_flux]
    by_cases hki : k = i
    · simp [hki]
    · simp [hki, basis]
  have hlift : NeumannLift A (basis i) (liftTangentDatum (basis i) (potential i k σ)) 0 := by
    rw [htrace]
    exact zero_neumann A _
  have hflux (j : Fin d) : liftFlux A (basis i) (0 : LiftFunction d 1) j = 0 := by
    funext z
    ext α
    simp [liftFlux, liftDeriv, vec]
  refine ⟨⟨RationalLayer.boundaryCurrent_smooth _ (potential_smooth i k σ), ?_⟩, 0, hlift, ?_, ?_⟩
  · intro θ θ' he
    rw [inner_axis, inner_axis] at he
    have hp (l j : Fin d) : potential i k σ l j θ = potential i k σ l j θ' := by
      by_cases h : l = i ∧ j = k <;> simp [potential, h, Kink.profile, he]
    unfold boundaryCurrent
    simp only [hp]
  · intro θ j
    simp [hflux, IntegrableOn]
  · intro ψ _
    simp [hflux, vec]
    congr 1
    ext θ a
    simp


public theorem potential_current_entry (i k : Fin d) (σ : ℝ) (θ : Point d) (j : Fin d) :
    boundaryCurrent (basis i) (potential i k σ) θ (j, 0) =
      if k ≠ i ∧ j = k then σ * Kink.sine (θ i) else 0 := by
  classical
  change (∑ l, ∑ a, tangent (basis i) l a j * potential i k σ l a θ 0) = _
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single k]
    · rw [potential, ite_eq_left ⟨rfl, rfl⟩]
      by_cases hki : k = i
      · subst k
        simp [tangent]
      · by_cases hjk : j = k
        · subst j
          simp [hki, tangent, basis, Kink.profile, vec]
        · simp [hki, hjk, tangent, basis]
    · intro a _ ha
      simp [potential, ha]
    · simp
  · intro l _ hl
    simp [potential, hl]
  · simp

public theorem current_phaseContract (i k : Fin d) (σ : ℝ) (w : Point d) (j : PhaseMode d) :
    phaseContract w (phaseSlice (boundaryCurrent (basis i) (potential i k σ)) j) =
      (if k = i then 0 else (σ * w k : ℝ)) • phaseSlice (Kink.profile i Kink.sine) j := by
  classical
  ext α
  obtain rfl : α = 0 := Subsingleton.elim _ _
  change (∑ l, (w l : ℂ) * cellCoeff (fun θ =>
    (boundaryCurrent (basis i) (potential i k σ) θ (l, 0) : ℂ)) j) = _
  rw [Finset.sum_eq_single k]
  · by_cases hki : k = i
    · simp [potential_current_entry, hki, cellCoeff, average]
    · rw [ite_eq_right hki, PiLp.smul_apply]
      simp only [potential_current_entry, hki, ne_eq, not_false_eq_true, and_self, ite_true,
        cellCoeff, average, Complex.ofReal_mul]
      simp_rw [show ∀ θ : Point d, cellCharacter (-j) θ * ((σ : ℂ) * (Kink.sine (θ i) : ℂ)) =
        (σ : ℂ) * (cellCharacter (-j) θ * (Kink.sine (θ i) : ℂ)) from fun _ => by ring]
      rw [integral_const_mul]
      change _ = ((σ * w k : ℝ) : ℂ) *
        (∫ θ, cellCharacter (-j) θ * (Kink.sine (θ i) : ℂ) ∂torus d)
      push_cast
      ring
  · intro l _ hl
    simp [potential_current_entry, hl, cellCoeff, average]
  · simp

end BoundaryLayers.LaminateCells

