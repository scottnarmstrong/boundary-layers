/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.LocalForm.KernelMeanSeries
public import BoundaryLayers.Proofs.Regularity.LocalForm.Far
public import BoundaryLayers.Proofs.Regularity.LocalForm.Near

/-! Pointwise identities for the two parts of a localized cap in the local form. -/

open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BoundaryLayers.LocalForm

variable {D : ℕ} {I J : Type} [Fintype I] [Fintype J]

public theorem phaseAction_smul {d : ℕ} (a : ℝ) (f : Point d → Vec (I × J)) (g : Point d → Vec J) :
    phaseAction (fun t => a • f t) g = a • phaseAction f g := by
  simp only [phaseAction, map_smul, smul_apply, integral_smul]

public theorem phaseAction_zero {d : ℕ} (g : Point d → Vec J) :
    phaseAction (fun _ => (0 : Vec (I × J))) g = 0 := by
  simp [phaseAction]

/-- The extended far-mode formula agrees with multiplication by the remainder cutoff. -/
public theorem far_mode_formula {U S : Set (Point D)} {n : Point D → Point (D + 1)}
    {φ : Point D → ℝ} (hφS : Function.support φ ⊆ S) (hSU : S ⊆ U)
    (hu : ∀ y ∈ U, ‖n y‖ = 1) {ν : Point (D + 1)} (hν : ‖ν‖ = 1)
    {e : Point D →ₗᵢ[ℝ] Point (D + 1)} (he : ∀ s, ⟪ν, e s⟫ = 0)
    {a : Point D} {r t : ℝ}
    {B : (ℝ × Point D) × Point (D + 1) → Vec (I × J)}
    (hB : ∀ z ∈ polarDomain (Point D), 1 / 2 ≤ z.1 → ∀ θ, B (z, θ) = 0)
    {v : Point D → Point (D + 1) → Vec J} {R : Point D → Vec I}
    (hR : ∀ y, y ∈ U → 0 < ⟪ν, n y⟫ → project ν (n y) ≠ 0 →
      let p := (y, (ν, e.toContinuousLinearMap.adjoint), a, t)
      R y = phaseAction (fun θ => (farData n φ r p).1 • B ((farData n φ r p).2, θ)) (v y))
    (hR0 : ∀ y, y ∉ {z | z ∈ U ∧ 0 < ⟪ν, n z⟫ ∧ project ν (n z) ≠ 0} → R y = 0) :
    ∀ y, R y = (1 - t * radialCutoff r (‖y - a‖ ^ 2)) • φ y •
      phaseAction (fun θ => capCone ν e (fun z => B (z, θ)) (n y)) (v y) := by
  intro y
  let l := e.toContinuousLinearMap.adjoint
  let Z := project ν (n y)
  have hLν : l ν = 0 := by
    apply ext_inner_right ℝ
    intro w
    rw [show ⟪l ν, w⟫ = ⟪ν, e w⟫ by exact ContinuousLinearMap.adjoint_inner_left _ _ _,
      he, inner_zero_left]
  have hL : l Z = l (n y) := by simp [Z, project, hLν]
  have hrad : ‖l (n y)‖ = ‖Z‖ := adjoint_norm_project hν he _
  by_cases hy : y ∈ U
  · by_cases hpos : 0 < ⟪ν, n y⟫
    · by_cases hz : Z = 0
      · have hl0 : l (n y) = 0 := by rw [← hL, hz, map_zero]
        rw [hR0 y (fun h => h.2.2 hz)]
        have hzero (θ : Point (D + 1)) : capCone ν e (fun z => B (z, θ)) (n y) = 0 := by
          rw [capCone, ite_eq_left hpos]
          change cone 0 (fun z => B (z, θ)) (l (n y)) = _
          simp [hl0, cone]
        simp only [hzero, phaseAction_zero, smul_zero]
      · rw [hR y hy hpos hz]
        have hcap (θ : Point (D + 1)) := capCone_smooth_indicator hν (hu y hy) he
          (B := fun z => B (z, θ)) (fun z hz' hr' => hB z hz' hr' θ)
        simp only [hcap, cone, sub_zero]
        change phaseAction (fun θ => (φ y * (1 - t * radialCutoff r (‖y - a‖ ^ 2)) *
          Real.smoothTransition (4 * ⟪ν, n y⟫ - 2) * ‖Z‖) •
          B ((1 * ‖Z‖, ‖Z‖⁻¹ • l Z), θ)) (v y) = _
        simp only [one_mul, hL, ← hrad, phaseAction_smul, smul_smul]
        congr 1
        ring
    · rw [hR0 y (fun h => hpos h.2.1)]
      simp [capCone, hpos, phaseAction_zero]
  · have hφ0 : φ y = 0 := Function.notMem_support.mp (fun h => hy (hSU (hφS h)))
    rw [hR0 y (fun h => hy h.1), hφ0, zero_smul, smul_zero]

/-- The extended near-mode profile gives exactly the radially cut off cap in chart coordinates. -/
public theorem near_mode_formula {U : Set (Point D)} {n : Point D → Point (D + 1)}
    (hU : IsOpen U) (hn : ContDiffOn ℝ ∞ n U)
    {φ : Point D → ℝ} {a : Point D} (hν : ‖n a‖ = 1)
    {e : Point D →ₗᵢ[ℝ] Point (D + 1)} (he : ∀ s, ⟪n a, e s⟫ = 0)
    {r : ℝ} (hr : 0 < r)
    {B : (ℝ × Point D) × Point (D + 1) → Vec (I × J)}
    {v : Point D → Point (D + 1) → Vec J} {P : ℝ × Point D → Vec I}
    (hvalid : ∀ z ∈ polarDomain (Point D), z.1 ≤ r →
      (a, z.1 • z.2) ∈ segmentDomain U ∧ 0 < ⟪n a, n (a + z.1 • z.2)⟫)
    (hP : ∀ z ∈ polarDomain (Point D), z.1 ≤ r →
      let p := (z, a, e.toContinuousLinearMap.adjoint)
      P z = phaseAction (fun θ => (nearData n φ r p).1 • B ((nearData n φ r p).2, θ))
        (v (a + z.1 • z.2)))
    (hP0 : ∀ z ∈ polarDomain (Point D), r < z.1 → P z = 0) :
    ∀ y, cone a P y = radialCutoff r (‖y - a‖ ^ 2) • φ y •
      phaseAction (fun θ => capCone (n a) e (fun z => B (z, θ)) (n y)) (v y) := by
  intro y
  by_cases hy : y = a
  · subst y
    have hL : e.toContinuousLinearMap.adjoint (n a) = 0 := by
      apply norm_eq_zero.mp
      rw [adjoint_norm_project hν he]
      simp [project, hν]
    have hcap (θ : Point (D + 1)) : capCone (n a) e (fun z => B (z, θ)) (n a) = 0 := by
      simp [capCone, hL, cone]
    simp [cone, hcap, phaseAction_zero]
  let ρ := ‖y - a‖
  let s := ρ⁻¹ • (y - a)
  have hρ : 0 < ρ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
  have hz : (ρ, s) ∈ polarDomain (Point D) := Series.coneCoords_mem (sub_ne_zero.mpr hy)
  change ρ • P (ρ, s) = _
  by_cases hrρ : ρ ≤ r
  · have hy' : a + ρ • s = y := by
      dsimp [s]
      rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
      abel
    obtain ⟨hseg, hpos⟩ := hvalid _ hz hrρ
    rw [hP _ hz hrρ]
    let Z := centerVector n ((a, s), ρ)
    have hcap (θ : Point (D + 1)) :
        capCone (n a) e (fun z => B (z, θ)) (n y) =
          ρ • (‖Z‖ • B (capEval e.toContinuousLinearMap.adjoint ρ Z, θ)) := by
      have hh := capCone_center_formula hU hn hρ hν he hseg hpos (fun z => B (z, θ))
      rw [hy'] at hh
      exact hh
    change ρ • phaseAction (fun θ => (φ (a + ρ • s) * radialCutoff r (ρ ^ 2) * ‖Z‖) •
      B (capEval e.toContinuousLinearMap.adjoint ρ Z, θ)) (v (a + ρ • s)) = _
    rw [hy']
    simp only [hcap, phaseAction_smul, smul_smul]
    congr 1
    ring
  · have hχ := radialCutoff_zero hr (pow_le_pow_left₀ hr.le (le_of_not_ge hrρ) 2)
    rw [hP0 _ hz (lt_of_not_ge hrρ)]
    simp only [ρ, hχ, smul_zero, zero_smul]

end BoundaryLayers.LocalForm
