/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Series.Poles
public import BoundaryLayers.Proofs.Regularity.Series.CapCone
public import BoundaryLayers.Proofs.Regularity.Series.Composition

/-! Bounds for pulling cap cones back to the shell for the series of cones. -/

open Set Metric Filter
open scoped ContDiff RealInnerProductSpace Topology

namespace BoundaryLayers.Series

variable {d : ℕ}

private noncomputable def unit (x : Point d) : Point d := ‖x‖⁻¹ • x

private theorem norm_unit {x : Point d} (hx : x ≠ 0) : ‖unit x‖ = 1 := by
  rw [unit, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private theorem shell_ne_zero {x : Point d} (hx : x ∈ shell d) : x ≠ 0 := by
  have hh : 1 / 2 < ‖x‖ := hx.1
  exact norm_pos_iff.mp (by linarith)

private theorem unit_smooth {d : ℕ} : ContDiffOn ℝ ∞ (unit : Point d → Point d) {0}ᶜ := by
  intro x hx
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  exact (((contDiffAt_norm ℝ (norm_pos_iff.mp hp)).inv hp.ne').smul contDiffAt_id).contDiffWithinAt

private theorem unit_bounds (d : ℕ) : ∃ A : ℕ → ℝ, (∀ j, 0 ≤ A j) ∧
    ∀ j x, x ∈ shell d → ‖iteratedFDeriv ℝ j unit x‖ ≤ A j := by
  let T := closedBall (0 : Point d) 2 ∩ {x | 1 / 2 ≤ ‖x‖}
  have hT : IsCompact T :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hsub : T ⊆ ({0}ᶜ : Set (Point d)) := by
    intro x hx he
    have hh : 1 / 2 ≤ ‖x‖ := hx.2
    have h : x = 0 := he
    norm_num [h] at hh
  have hsh : shell d ⊆ T := fun x hx => ⟨mem_closedBall_zero_iff.mpr hx.2.le, hx.1.le⟩
  have h (j : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ shell d, ‖iteratedFDeriv ℝ j unit x‖ ≤ A := by
    have hj : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
    have hcon : ContinuousOn (fun x : Point d => ‖iteratedFDeriv ℝ j unit x‖) T := by
      intro x hx
      have hs := unit_smooth.contDiffAt (isOpen_compl_singleton.mem_nhds (hsub hx))
      exact (ContinuousAt.norm (f := iteratedFDeriv ℝ j (unit : Point d → Point d))
        (hs.continuousAt_iteratedFDeriv hj)).continuousWithinAt
    obtain ⟨a, ha⟩ := hT.bddAbove_image hcon
    exact ⟨max 0 a, le_max_left _ _, fun x hx => (ha (mem_image_of_mem _ (hsh hx))).trans (le_max_right _ _)⟩
  choose A hA hB using h
  exact ⟨A, hA, hB⟩

variable {D : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem norm_adjoint_frame_le (e : Point D →ₗᵢ[ℝ] Point (D + 1)) :
    ‖e.toContinuousLinearMap.adjoint‖ ≤ 1 := by
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact e.toContinuousLinearMap.opNorm_le_bound zero_le_one fun y => by
    rw [LinearIsometry.coe_toContinuousLinearMap, e.norm_map, one_mul]

private theorem norm_chart_deriv_le (e : Point D →ₗᵢ[ℝ] Point (D + 1))
    {x : Point (D + 1)} (hx : x ∈ shell (D + 1)) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y => e.toContinuousLinearMap.adjoint (unit y)) x‖ ≤
      ‖iteratedFDeriv ℝ j unit x‖ := by
  have hdiff : ContDiffAt ℝ ∞ unit x :=
    unit_smooth.contDiffAt (isOpen_compl_singleton.mem_nhds (shell_ne_zero hx))
  have hj : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
  rw [show (fun y => e.toContinuousLinearMap.adjoint (unit y)) =
      e.toContinuousLinearMap.adjoint ∘ unit from rfl,
    e.toContinuousLinearMap.adjoint.iteratedFDeriv_comp_left hdiff hj]
  exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_adjoint_frame_le e))

private theorem tangential_norm_le (e : Point D →ₗᵢ[ℝ] Point (D + 1))
    {n : Point (D + 1)} (hn : ‖n‖ = 1) : ‖e.toContinuousLinearMap.adjoint n‖ ≤ 1 := by
  simpa only [hn, mul_one] using
    (e.toContinuousLinearMap.adjoint.le_opNorm n).trans
      (mul_le_mul_of_nonneg_right (norm_adjoint_frame_le e) (norm_nonneg n))

private theorem inner_pos_of_near {ν n : Point (D + 1)} (hν : ‖ν‖ = 1) (hn : ‖n‖ = 1)
    (hnear : ‖n - ν‖ < 1) : 0 < ⟪ν, n⟫ := by
  have h := norm_sub_sq_real n ν
  rw [hn, hν, real_inner_comm ν n] at h
  nlinarith [sq_nonneg (1 - ‖n - ν‖), mul_nonneg (norm_nonneg (n - ν)) (sub_nonneg.mpr hnear.le)]

private theorem pullback_cone_bound (D : ℕ) (hD : 1 ≤ D) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧
      ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
        (ν : Point (D + 1)) (e : Point D →ₗᵢ[ℝ] Point (D + 1)) (b : ℕ → ℝ)
        (B : ℝ × Point D → V) (x : Point (D + 1)),
        ‖ν‖ = 1 → (∀ y, ⟪ν, e y⟫ = 0) → ConeProfile b B → (∀ j, 0 ≤ b j) →
        x ∈ shell (D + 1) → 0 < ⟪ν, unit x⟫ →
        0 < ‖unit x - ν‖ →
        let f := fun z => capCone ν e B (unit z)
        let y := e.toContinuousLinearMap.adjoint (unit x)
        ContDiffAt ℝ ∞ f x ∧
          ∀ j, ‖iteratedFDeriv ℝ j f x‖ ≤
            C j * (∑ i ∈ Finset.range (j + 1), b i) * ‖y‖⁻¹ ^ j := by
  obtain ⟨A, hA, hAb⟩ := unit_bounds (D + 1)
  choose W hWpos hW using fun j : ℕ => RegConeDerivatives.proof D j hD
  let S (j : ℕ) := ∑ i ∈ Finset.range (j + 1), W i
  let Q (j : ℕ) := 1 + ∑ i ∈ Finset.range (j + 1), A i
  have hS (j : ℕ) : 0 ≤ S j := Finset.sum_nonneg fun i _ => (hWpos i).le
  have hQ (j : ℕ) : 1 ≤ Q j := by
    dsimp only [Q]
    linarith [Finset.sum_nonneg (s := Finset.range (j + 1)) (fun i _ => hA i)]
  refine ⟨fun j => (j.factorial : ℝ) * S j * Q j ^ j, fun j =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hS j)) (pow_nonneg (zero_le_one.trans (hQ j)) _), ?_⟩
  intro V _ _ ν e b B x hν he hB hb hx hix hnx f y
  have hnx' := norm_unit (shell_ne_zero hx)
  have hcap := capPoint_adjoint hν he hnx' hix
  have hy : y ≠ 0 := by
    intro hy
    have h := hcap
    change capPoint ν e y = unit x at h
    simp [hy, capPoint] at h
    simp [← h] at hnx
  have hy₀ : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hy₁ : ‖y‖ ≤ 1 := tangential_norm_le e hnx'
  let g := cone 0 B
  let φ := fun z => e.toContinuousLinearMap.adjoint (unit z)
  let U := shell (D + 1) ∩ φ ⁻¹' ({0}ᶜ : Set (Point D)) ∩ {z | 0 < ⟪ν, unit z⟫}
  have hφ' : ContDiffOn ℝ ∞ φ (shell (D + 1)) :=
    e.toContinuousLinearMap.adjoint.contDiff.comp_contDiffOn (normalize_contDiffOn_shell (D + 1))
  have ho₁ : IsOpen (shell (D + 1) ∩ φ ⁻¹' ({0}ᶜ : Set (Point D))) :=
    hφ'.continuousOn.isOpen_inter_preimage (isOpen_shell _) isOpen_compl_singleton
  have hinner : IsOpen {n : Point (D + 1) | 0 < ⟪ν, n⟫} :=
    isOpen_lt continuous_const (continuous_const.inner continuous_id)
  have ho₂ : IsOpen (shell (D + 1) ∩ {z | 0 < ⟪ν, unit z⟫}) :=
    ((normalize_contDiffOn_shell (D + 1)).continuousOn).isOpen_inter_preimage (isOpen_shell _) hinner
  have hU : IsOpen U := by
    have heq : U = (shell (D + 1) ∩ φ ⁻¹' {0}ᶜ) ∩ (shell (D + 1) ∩ {z | 0 < ⟪ν, unit z⟫}) := by
      ext z
      simp [U, and_left_comm, and_assoc]
    rw [heq]
    exact ho₁.inter ho₂
  have hxU : x ∈ U := ⟨⟨hx, hy⟩, hix⟩
  have hmap : MapsTo φ U {0}ᶜ := fun _ hz => hz.1.2
  have hφU := hφ'.mono (show U ⊆ shell (D + 1) from fun _ hz => hz.1.1)
  have heq : f =ᶠ[𝓝 x] g ∘ φ := Filter.mem_of_superset (hU.mem_nhds hxU) fun z hz => by
    have hh : 0 < ⟪ν, unit z⟫ := hz.2
    change capCone ν e B (unit z) = cone 0 B (e.toContinuousLinearMap.adjoint (unit z))
    rw [capCone, ite_eq_left hh]
  have hg (j : ℕ) := hW j V 0 b B hB
  refine ⟨((hg 0).1.comp hφU hmap).contDiffAt (hU.mem_nhds hxU) |>.congr_of_eventuallyEq heq, ?_⟩
  intro j
  rw [((heq.iteratedFDeriv ℝ j).eq_of_nhds)]
  let H := ∑ i ∈ Finset.range (j + 1), b i
  have hH : 0 ≤ H := Finset.sum_nonneg fun i _ => hb i
  refine (norm_iteratedFDeriv_comp_on hU isOpen_compl_singleton (hg j).1 hφU hmap hxU
    (A := S j * H * ‖y‖⁻¹ ^ j) (B := Q j) ?_ ?_).trans_eq ?_
  · intro i hi
    have hsum : (∑ l ∈ Finset.range (i + 1), b l) ≤ H :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (Nat.succ_le_succ hi))
        (fun l _ _ => hb l)
    have hWi : W i ≤ S j :=
      Finset.single_le_sum (f := W) (fun l _ => (hWpos l).le) (Finset.mem_range.mpr (by omega))
    have hpow : ‖y - 0‖ ^ (1 - (i : ℤ)) ≤ ‖y‖⁻¹ ^ j := by
      rw [sub_zero, zpow_sub₀ hy₀.ne', zpow_one, zpow_natCast, div_eq_mul_inv, ← inv_pow]
      exact (mul_le_of_le_one_left (by positivity) hy₁).trans
        (pow_le_pow_right₀ ((one_le_inv₀ hy₀).mpr hy₁) hi)
    have hs₁ : 0 ≤ ∑ l ∈ Finset.range (i + 1), b l := Finset.sum_nonneg fun l _ => hb l
    exact ((hg i).2.1 y hy).trans
      (mul_le_mul (mul_le_mul hWi hsum hs₁ (hS j)) hpow (by positivity) (mul_nonneg (hS j) hH))
  · intro i hi hij
    have hAi : A i ≤ Q j := by
      have h := Finset.single_le_sum (f := A) (fun k _ => hA k) (Finset.mem_range.mpr (by omega : i < j + 1))
      dsimp only [Q]
      linarith
    exact ((norm_chart_deriv_le e hx i).trans (hAb i x hx)).trans
      (hAi.trans (le_self_pow₀ (hQ j) (by omega)))
  · ring

end BoundaryLayers.Series
