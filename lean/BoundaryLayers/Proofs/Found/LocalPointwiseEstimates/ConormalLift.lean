/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Found.LocalPointwiseEstimates.DataBounds
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.GraphCoordinates
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual

/-! A lift of the conormal datum on a chart. SLN L8610–8629 and L8667–8674. -/

open Set Filter Function
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace BoundaryLayers.LocalPointwise

private theorem density_smooth {d : ℕ} :
    ContDiff ℝ ∞ (fun L : Point d →L[ℝ] ℝ => Real.sqrt (1 + ‖L‖ ^ 2)) := by
  let e := (InnerProductSpace.toDual ℝ (Point d)).symm
  have hs : ContDiff ℝ ∞ (fun L : Point d →L[ℝ] ℝ => ‖e L‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp e.toContinuousLinearEquiv.contDiff
  simp_rw [e.norm_map] at hs
  exact (contDiff_const.add hs).sqrt fun x => by positivity

private theorem finite_jet_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E} (hK : IsCompact K)
    {u : E → F} (hu : ContDiff ℝ ∞ u) (k : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ i ≤ k, ∀ x ∈ K, ‖iteratedFDeriv ℝ i u x‖ ≤ B := by
  have h (i : ℕ) : ∃ B : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ i u x‖ ≤ B :=
    hK.exists_bound_of_continuousOn (hu.continuous_iteratedFDeriv (by simp)).continuousOn
  choose B hB using h
  refine ⟨1 + ∑ i ∈ Finset.range (k+1), max 0 (B i), by
    have : 0 ≤ ∑ i ∈ Finset.range (k+1), max 0 (B i) := by positivity
    linarith, fun i hi x hx => ?_⟩
  exact (hB i x hx).trans ((le_max_right 0 _).trans
    ((Finset.single_le_sum (s := Finset.range (k+1)) (f := fun i => max 0 (B i)) (fun _ _ => le_max_left ..)
      (Finset.mem_range.mpr (by omega))).trans (by linarith)))

private theorem affine_precomp_bound {d e : ℕ} {u : Point e → ℝ} (hu : ContDiff ℝ ∞ u)
    (L : Point d →L[ℝ] Point e) (hL : ‖L‖ ≤ 1) (b x : Point d) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun x => u (L (x - b))) x‖ ≤
      ‖iteratedFDeriv ℝ k u (L (x - b))‖ := by
  rw [show (fun x => u (L (x - b))) = ((u ∘ L) ∘ fun x => x + (-b)) from
    funext fun x => by simp [Function.comp_def, sub_eq_add_neg]]
  change ‖iteratedFDeriv ℝ k (fun y => (u ∘ L) (y + -b)) x‖ ≤ _
  rw [iteratedFDeriv_comp_add_right, L.iteratedFDeriv_comp_right hu _ (by simp)]
  rw [← sub_eq_add_neg]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)

private theorem chart_density {d : ℕ} {D : Set (Point d)} {n : Point d → Point d}
    {b ν : Point d} {ρ R : ℝ} {E : Point (d - 1) →ₗᵢ[ℝ] Point d}
    {h : Point (d - 1) → ℝ} (hD : IsOpen D) (hρ : 0 < ρ) (hR : R ≤ ρ / 2)
    (hg : BoundaryGraph D b ν ρ E h)
    (hs : ∀ x ∈ frontier D, ‖n x‖ = 1 ∧ D ⊆ halfSpace (n x) (inner ℝ x (n x))) :
    ∃ L : Point d →L[ℝ] Point (d - 1), ‖L‖ ≤ 1 ∧
      (∀ x ∈ Metric.closedBall b R, L (x - b) ∈ Metric.ball 0 ρ) ∧
      ∀ x ∈ frontier D ∩ Metric.closedBall b R,
        Real.sqrt (1 + ‖fderiv ℝ h (L (x - b))‖ ^ 2) * inner ℝ ν (n x) = 1 := by
  let L := E.toContinuousLinearMap.adjoint
  have hL : ‖L‖ ≤ 1 := by
    calc
      ‖L‖ = ‖E.toContinuousLinearMap‖ := ContinuousLinearMap.adjoint.norm_map _
      _ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
        simp [E.norm_map]
  have hparam (z : Point (d - 1)) : inner ℝ (E z) ν = 0 := by
    have hz : E z ∈ (LinearMap.range E.toLinearMap : Set (Point d)) := ⟨z, rfl⟩
    rwa [hg.2.1] at hz
  have hLE (z : Point (d - 1)) : L (E z) = z := by
    apply ext_inner_left ℝ
    intro w
    exact (E.toContinuousLinearMap.adjoint_inner_right w (E z)).trans (E.inner_map_map _ _)
  have hLν : L ν = 0 := by
    apply ext_inner_left ℝ
    intro w
    exact (E.toContinuousLinearMap.adjoint_inner_right w ν).trans (by simp [hparam])
  have hLx (x : Point d) (hx : x ∈ Metric.closedBall b R) :
      L (x - b) ∈ Metric.ball 0 ρ := by
    rw [Metric.mem_ball, dist_zero_right]
    have hx' := Metric.mem_closedBall.mp hx
    rw [dist_eq_norm] at hx'
    exact ((L.le_opNorm (x - b)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hL).trans hx')).trans_lt (by linarith)
  refine ⟨L, hL, hLx, ?_⟩
  intro x hx
  let e := inwardChart b ν E hg.1 hg.2.1
  obtain ⟨⟨z,t⟩, rfl⟩ := e.surjective x
  have hex : e (z,t) = b + E z - t • ν := inwardChart_apply _ _ _ _ _ _ _
  have hez : L (e (z,t) - b) = z := by
    rw [hex, show b + E z - t • ν - b = E z - t • ν by abel,
      map_sub, map_smul, hLE, hLν]
    simp
  have hzx := hLx (e (z,t)) hx.2
  rw [hez] at hzx
  have htx : t ∈ Ioo (-ρ) ρ := by
    have hdist := Metric.mem_closedBall.mp hx.2
    rw [dist_eq_norm, hex, show b + E z - t • ν - b = E z - t • ν by abel] at hdist
    have hi := abs_real_inner_le_norm (E z - t • ν) ν
    rw [inner_sub_left, hparam, real_inner_smul_left, real_inner_self_eq_norm_sq, hg.1,
      one_pow, mul_one, zero_sub, abs_neg] at hi
    have := (show |t| ≤ ‖E z - t • ν‖ by simpa only [mul_one] using hi).trans hdist
    exact ⟨by linarith [(abs_le.mp this).1], by linarith [(abs_le.mp this).2]⟩
  have hy : t = h z := (graph_frontier hD hρ hg hzx htx).mp (hex ▸ hx.1)
  have hnorm := graph_normal hD hρ hg hs hzx 0 (-1)
  rw [hez, hex, hy]
  simpa using hnorm

/-- A bounded, smooth multiplier for the conormal lift, with the flat case
available at every radius. -/
public theorem conormalMultiplier {d : ℕ} (Ω : Domain d) (hd : 2 ≤ d) (k : ℕ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ 1 ≤ C ∧
      ∀ (D : Set (Point d)) (n : Point d → Point d), InDomainClass Ω D n →
      ∀ (b : Point d) (R : ℝ), b ∈ frontier D →
      (R ≤ ρ / 2 ∨ ∃ ν : Point d, ‖ν‖ = 1 ∧ EqOn n (fun _ => ν) (frontier D)) →
      ∃ (ν : Point d) (η : Point d → ℝ), ‖ν‖ = 1 ∧
        JetControl k 1 (Metric.closedBall b R) C η ∧
        ∀ x ∈ frontier D ∩ Metric.closedBall b R, η x * inner ℝ ν (n x) = 1 := by
  obtain ⟨ρ, M, hρ, hρ₁, hM, hcharts⟩ := DomainClassCharts.proof Ω hd
  let V := 1 + ∑ i ∈ Finset.range (k+2), M i
  have hV : 1 ≤ V := by
    have h := Finset.sum_nonneg (s := Finset.range (k+2)) (fun i _ => hM i)
    dsimp [V]; linarith
  let Y := fun L : Point (d - 1) →L[ℝ] ℝ => Real.sqrt (1 + ‖L‖ ^ 2)
  obtain ⟨B, hB, hY⟩ := finite_jet_bound
    (isCompact_closedBall (0 : Point (d - 1) →L[ℝ] ℝ) V) (u := Y) density_smooth k
  let C := k.factorial * B * V ^ k
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos k) hB)
    (one_le_pow₀ hV)
  refine ⟨ρ, C, hρ, hρ₁, hC, fun D n hD b R hb hR => ?_⟩
  rcases hR with hR | ⟨ν, hν, hn⟩
  swap
  · refine ⟨ν, fun _ => 1, hν, ?_, fun x hx => ?_⟩
    · simpa using (JetControl.const (k := k) (a := 1) (S := Metric.closedBall b R) (1 : ℝ)).mono
        le_rfl zero_le_one le_rfl Subset.rfl (by simpa using hC)
    · rw [hn hx.1, real_inner_self_eq_norm_sq, hν]
      norm_num
  obtain ⟨ho, _, _, _, hs, _⟩ := DomainClassBasic.proof Ω D n hd hD
  obtain ⟨E, h, hg, hh⟩ := hcharts D n hD b hb
  obtain ⟨L, hL, hLd, hLface⟩ := chart_density ho hρ hR hg hs
  let Q := fderiv ℝ h
  have hQs : ContDiff ℝ ∞ Q := contDiffOn_univ.mp
    (hg.2.2.1.contDiffOn.fderiv_of_isOpen isOpen_univ (by simp))
  let η := fun x => (Y ∘ Q) (L (x - b))
  have hYes : ContDiff ℝ ∞ (Y ∘ Q) := density_smooth.comp hQs
  refine ⟨n b, η, hg.1, ⟨⟨univ, isOpen_univ, subset_univ _,
    (hYes.comp (L.contDiff.comp (contDiff_id.sub contDiff_const))).contDiffOn⟩, ?_⟩, hLface⟩
  intro i hi x hx
  let z := L (x - b)
  have hz := hLd x hx
  have hMV (j : ℕ) (hj : j < k + 2) : M j ≤ V :=
    (Finset.single_le_sum (fun j _ => hM j) (Finset.mem_range.mpr hj)).trans (by dsimp [V]; linarith)
  have hQ (j : ℕ) (hj : j ≤ i) : ‖iteratedFDeriv ℝ j Q z‖ ≤ V := by
    rw [show Q = fderiv ℝ h from rfl, norm_iteratedFDeriv_fderiv]
    exact (hh (j+1) z hz).trans (hMV (j+1) (by omega))
  have hQV : Q z ∈ Metric.closedBall 0 V := by
    simpa using hQ 0 (Nat.zero_le _)
  have hb := norm_iteratedFDeriv_comp_le (n := i) density_smooth hQs (by simp) z
    (fun j hj => hY j (hj.trans hi) _ hQV)
    (fun j hj hji => (hQ j hji).trans (le_self_pow₀ hV (by omega)))
  simp only [one_pow, one_mul]
  refine (affine_precomp_bound hYes L hL b x i).trans (hb.trans ?_)
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hi) (by linarith))
    (pow_le_pow_right₀ hV hi) (by positivity) (by positivity)

end BoundaryLayers.LocalPointwise
