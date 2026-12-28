/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Points
import all BoundaryLayers.Proofs.Expansion.Support.DomainEnergy

/-! Tangent-plane integration by parts for tests supported away from the cone vertex. -/

open Set Filter MeasureTheory
open scoped Topology

noncomputable section

namespace BoundaryLayers.DenseKinks

variable {d : ℕ}

private theorem support_mul_right_subset {U V : Point d → ℝ} :
    tsupport (U * V) ⊆ tsupport V :=
  closure_minimal (fun x hx => subset_tsupport _ (by
    exact fun hz => hx (show U x * V x = 0 by rw [hz, mul_zero]))) (isClosed_tsupport _)

/-- The test times the homogeneous cone is smooth through the vertex because
the test vanishes in a neighborhood of that point. -/
public theorem cone_test_integration {G φ : Point d → ℝ}
    (hG : ContDiffOn ℝ 1 G ({0} : Set (Point d))ᶜ)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφ₀ : 0 ∉ tsupport φ)
    (w : Point d) :
    Integrable (fun x => G x * fderiv ℝ φ x w) ∧
      Integrable (fun x => fderiv ℝ G x w * φ x) ∧
      (∫ x, G x * fderiv ℝ φ x w) = -(∫ x, fderiv ℝ G x w * φ x) := by
  have hnear : ∀ᶠ x in 𝓝 (0 : Point d), x ∉ tsupport φ :=
    (isClosed_tsupport _).isOpen_compl.mem_nhds hφ₀
  have hprod : ContDiff ℝ 1 (G * φ) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = 0
    · subst x
      have h : (fun x : Point d => (0 : ℝ)) =ᶠ[𝓝 0] G * φ := by
        filter_upwards [hnear] with x hx
        simp [image_eq_zero_of_notMem_tsupport hx]
      exact contDiffAt_const.congr_of_eventuallyEq h.symm
    · exact ((hG x hx).contDiffAt (isOpen_compl_singleton.mem_nhds hx)).mul hφ.contDiffAt
  have hc : HasCompactSupport (G * φ) :=
    hφc.of_isClosed_subset (isClosed_tsupport _) support_mul_right_subset
  let L (x : Point d) := G x * fderiv ℝ φ x w
  let R (x : Point d) := fderiv ℝ G x w * φ x
  let M (x : Point d) := fderiv ℝ (G * φ) x w
  have hM : Integrable M :=
    ((hprod.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply (𝕜 := ℝ) w)
  have hLm : Continuous L := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 0
    · subst x
      have h : L =ᶠ[𝓝 0] 0 := by
        filter_upwards [hnear] with x hx
        simp [L, fderiv_of_notMem_tsupport ℝ hx]
      exact continuousAt_const.congr h.symm
    · exact ((hG.continuousOn x hx).continuousAt (isOpen_compl_singleton.mem_nhds hx)).mul
        ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousAt
  have hL : Integrable L :=
    hLm.integrable_of_hasCompactSupport ((hφc.fderiv_apply (𝕜 := ℝ) w).mul_left)
  have hEq (x : Point d) : M x = L x + R x := by
    by_cases hx : x = 0
    · subst x
      have h₀' : 0 ∉ tsupport (G * φ) := fun h => hφ₀ (support_mul_right_subset h)
      simp [M, L, R, fderiv_of_notMem_tsupport ℝ hφ₀, fderiv_of_notMem_tsupport ℝ h₀',
        image_eq_zero_of_notMem_tsupport hφ₀]
    · have hd := ((hG x hx).contDiffAt (isOpen_compl_singleton.mem_nhds hx)).differentiableAt one_ne_zero
      unfold M L R
      rw [(hd.hasFDerivAt.mul (hφ.differentiable one_ne_zero x).hasFDerivAt).fderiv]
      simp [mul_comm]
  have hR : Integrable R := by
    have heq : R = M - L := funext fun x => by rw [Pi.sub_apply, hEq]; ring
    rw [heq]
    exact hM.sub hL
  refine ⟨hL, hR, ?_⟩
  have hzero : (∫ x, M x) = 0 := Support.integral_fderiv_zero hprod hc w
  simp_rw [hEq] at hzero
  rw [integral_add hL hR, add_eq_zero_iff_eq_neg] at hzero
  exact hzero

end BoundaryLayers.DenseKinks
