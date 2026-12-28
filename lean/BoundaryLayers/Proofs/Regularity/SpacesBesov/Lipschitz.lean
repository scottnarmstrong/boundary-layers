/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Spaces
import all BoundaryLayers.Proofs.Regularity.Cone.Derivatives
import Mathlib.Analysis.Normed.Group.Tannery

/-! Boundedness and differentiability of the series in (local). -/

open Set Filter
open scoped ContDiff Topology

namespace BoundaryLayers
namespace SpacesBesov

variable {D : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem cone_zero_far {a x : Point D} {b : ℕ → ℝ} {B : ℝ × Point D → V}
    (hB : ConeProfile b B) (hx : 1 ≤ ‖x - a‖) : cone a B x = 0 := by
  have hn := one_pos.trans_le hx
  have hm := Cone.polar_mem one_pos (norm_pos_iff.mp hn)
  rw [cone, hB.2.2 _ (by simpa only [Cone.polar, one_mul] using hm) hx, smul_zero]

private theorem cone_norm_uniform {a x : Point D} {b : ℕ → ℝ} {B : ℝ × Point D → V}
    (hD : 1 ≤ D) (hB : ConeProfile b B) : ‖cone a B x‖ ≤ b 0 := by
  have hb := Cone.profile_nonneg_of_dim hD hB 0
  rcases le_or_gt 1 ‖x - a‖ with hx | hx
  · simpa only [cone_zero_far hB hx, norm_zero] using hb
  · exact (Cone.cone_norm_le a x hB).trans (mul_le_of_le_one_right hb hx.le)

private theorem differentiableAt_tsum_lip {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace V] {M : ι → ℝ} {f : ι → E → V} {x : E}
    (hM : Summable M) (hM₀ : ∀ i, 0 ≤ M i)
    (hlip : ∀ i y z, ‖f i y - f i z‖ ≤ M i * ‖y - z‖) (hs : ∀ y, Summable (f · y))
    (hd : ∀ i, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun y => ∑' i, f i y) x := by
  let A i := fderiv ℝ (f i) x
  have hA i : ‖A i‖ ≤ M i :=
    norm_fderiv_le_of_lip' ℝ (hM₀ i) (Eventually.of_forall fun y => hlip i y x)
  have hAs : Summable A := hM.of_norm_bounded hA
  refine ⟨∑' i, A i, hasFDerivAt_iff_tendsto.mpr ?_⟩
  let r (y : E) (i : ι) := ‖y - x‖⁻¹ • (f i y - f i x - A i (y - x))
  have hr y i : ‖r y i‖ ≤ 2 * M i := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    calc
      _ ≤ ‖y - x‖⁻¹ * (M i * ‖y - x‖ + M i * ‖y - x‖) := by
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add (hlip i y x)
          (ContinuousLinearMap.le_of_opNorm_le _ (hA i) _))
      _ ≤ _ := by
        by_cases h : y = x
        · simp [h, hM₀ i]
        · rw [show M i * ‖y - x‖ + M i * ‖y - x‖ = ‖y - x‖ * (2 * M i) by ring,
            ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)), one_mul]
  have hlim (i : ι) : Tendsto (fun y => r y i) (𝓝 x) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [r, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))] using
      hasFDerivAt_iff_tendsto.mp (hd i).hasFDerivAt
  have ht := tendsto_tsum_of_dominated_convergence (hM.mul_left 2) hlim
    (Eventually.of_forall hr)
  have he y : (∑' i, r y i) =
      ‖y - x‖⁻¹ • ((∑' i, f i y) - (∑' i, f i x) - (∑' i, A i) (y - x)) := by
    have ha := (ContinuousLinearMap.apply ℝ V (y - x)).hasSum hAs.hasSum
    exact ((((hs y).hasSum.sub (hs x).hasSum).sub ha).const_smul ‖y - x‖⁻¹).tsum_eq
  rw [tsum_zero] at ht
  have ht' : Tendsto (fun y => ‖∑' i, r y i‖) (𝓝 x) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp ht
  simpa only [he, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))] using ht'

end SpacesBesov

open SpacesBesov in
public theorem RegSpaceLipschitz.proof : RegSpaceLipschitz.Stmt := by
  intro D L hD
  obtain ⟨K, hK, H⟩ := RegConeDerivatives.proof D 0 hD
  refine ⟨K + 2, by positivity, ?_⟩
  intro ι V _ _ _ _ c a b F₀ B F hF
  let f i := cone (a i) (B i)
  have h₀ j : 0 ≤ c j := (norm_nonneg _).trans (hF.bound j 0)
  have hb i := Cone.profile_nonneg_of_dim hD (hF.profile i)
  have hs x : HasSum (f · x) (F x - F₀ x) := hF.hasSum x
  have hnorm x : ‖F x - F₀ x‖ ≤ c 0 :=
    ((hs x).norm_le_of_bounded (hF.summable 0).hasSum
      (fun i => cone_norm_uniform hD (hF.profile i))).trans (hF.sum_le 0)
  have hbase x : ‖F₀ x‖ ≤ c 0 := by simpa using hF.bound 0 x
  let M i := K * (b i 0 + b i 1)
  have hM : Summable M := ((hF.summable 0).add (hF.summable 1)).mul_left K
  have hM₀ i : 0 ≤ M i := mul_nonneg hK.le (add_nonneg (hb i 0) (hb i 1))
  have hlip i : ∀ x y, ‖f i x - f i y‖ ≤ M i * ‖x - y‖ :=
    (H V (a i) (b i) (B i) (hF.profile i)).2.2
  have hF₀ : Differentiable ℝ F₀ := hF.smooth.differentiable (by simp)
  have hlip₀ x y : ‖F₀ x - F₀ y‖ ≤ c 1 * ‖x - y‖ := by
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ) (fun z _ => hF₀ z)
      (fun z _ => ?_) convex_univ (mem_univ y) (mem_univ x)
    simpa only [← norm_iteratedFDeriv_one] using hF.bound 1 z
  have hd i x (hx : x ≠ a i) : DifferentiableAt ℝ (f i) x :=
    (((H V (a i) (b i) (B i) (hF.profile i)).1).contDiffAt
      (isOpen_compl_singleton.mem_nhds hx)).differentiableAt (by simp)
  have he : (fun x => ∑' i, f i x) = F - F₀ := funext fun x => (hs x).tsum_eq
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    calc
      ‖F x‖ = ‖(F x - F₀ x) + F₀ x‖ := by rw [sub_add_cancel]
      _ ≤ c 0 + c 0 := (norm_add_le _ _).trans (add_le_add (hnorm x) (hbase x))
      _ ≤ (K + 2) * c 0 := by nlinarith [mul_nonneg hK.le (h₀ 0)]
  · intro x y
    have hh := ((hs x).sub (hs y)).norm_le_of_bounded
      (hM.hasSum.mul_right ‖x - y‖) (fun i => hlip i x y)
    have hsum : ∑' i, M i ≤ K * (c 0 + c 1) := by
      rw [tsum_mul_left, (hF.summable 0).tsum_add (hF.summable 1)]
      gcongr
      exacts [hF.sum_le 0, hF.sum_le 1]
    calc
      ‖F x - F y‖ = ‖((F x - F₀ x) - (F y - F₀ y)) + (F₀ x - F₀ y)‖ := by
        congr 1
        abel
      _ ≤ (∑' i, M i) * ‖x - y‖ + c 1 * ‖x - y‖ :=
        (norm_add_le _ _).trans (add_le_add hh (hlip₀ x y))
      _ ≤ (K + 2) * (c 0 + c 1) * ‖x - y‖ := by
        rw [← add_mul]
        gcongr
        linarith [h₀ 0, h₀ 1]
  · intro x hx
    have hh := differentiableAt_tsum_lip hM hM₀ hlip (fun y => (hs y).summable)
      (fun i => hd i x (fun hi => hx ⟨i, hi.symm⟩))
    rw [he] at hh
    simpa only [sub_add_cancel] using hh.add (hF₀ x)
  · intro i
    classical
    let g j : Point D → V := if j = i then 0 else f j
    have hg (y) : HasSum (g · y) (F y - F₀ y - f i y) := by
      have hh := (hs y).sub (hasSum_ite_eq i (f i y))
      convert hh using 1
      funext j
      by_cases hj : j = i <;> simp [g, hj]
    have hglip j y z : ‖g j y - g j z‖ ≤ M j * ‖y - z‖ := by
      by_cases hj : j = i
      · simpa only [g, ite_eq_left hj, Pi.zero_apply, sub_zero, norm_zero] using
          mul_nonneg (hM₀ j) (norm_nonneg (y - z))
      · simpa only [g, ite_eq_right hj] using hlip j y z
    have hgd j : DifferentiableAt ℝ (g j) (a i) := by
      by_cases hj : j = i
      · simp [g, hj]
      · simpa only [g, ite_eq_right hj] using hd j (a i) (fun h => hj (hF.centers h.symm))
    have hrest := differentiableAt_tsum_lip hM hM₀ hglip (fun y => (hg y).summable) hgd
    have hge : (fun y => ∑' j, g j y) = F - F₀ - f i := funext fun y => (hg y).tsum_eq
    rw [hge] at hrest
    have hr : DifferentiableAt ℝ (F - f i) (a i) := by
      convert hrest.add (hF₀ (a i)) using 1
      abel
    change DifferentiableAt ℝ F (a i) ↔ DifferentiableAt ℝ (f i) (a i)
    exact ⟨fun h => by simpa only [sub_sub_cancel] using h.sub hr,
      fun h => by simpa only [sub_add_cancel] using hr.add h⟩

end BoundaryLayers
