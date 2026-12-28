/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SpacesSharp.Series
import all BoundaryLayers.Proofs.Regularity.Cone.Derivatives

/-! The tangent at a conical point. -/

public section

open Asymptotics Filter Set
open scoped ContDiff Topology

namespace BoundaryLayers.SpacesSharp

variable {D : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private theorem radial_trace {b : ℕ → ℝ} {B : ℝ × Point D → V} (hB : ConeProfile b B)
    (u : Point D) (hu : ‖u‖ = 1) :
    ∃ v, ∀ r > 0, ‖B (r, u) - v‖ ≤ b 1 * r := by
  let L : ℝ →L[ℝ] ℝ × Point D := (ContinuousLinearMap.id ℝ ℝ).prod 0
  have hmem (r : ℝ) (hr : 0 < r) : (r, u) ∈ polarDomain (Point D) :=
    ⟨hr, by change 1 / 2 < ‖u‖ ∧ ‖u‖ < 2; rw [hu]; norm_num⟩
  have hnorm (r : ℝ) : ‖L r‖ = ‖r‖ := by simp [L, Prod.norm_def]
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simp [hnorm])
  have hder (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) : HasFDerivAt (fun t => B (t, u))
      ((fderiv ℝ B (r, u)).comp L) r := by
    have hb := (hB.1.contDiffAt (Cone.isOpen_polarDomain.mem_nhds (hmem r hr))).differentiableAt
      (by simp)
    have ht : HasFDerivAt (fun t => (t, u)) L r := by
      simpa [L] using (L.hasFDerivAt (x := r)).add_const (0, u)
    exact hb.hasFDerivAt.comp r ht
  have hbound (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) : ‖(fderiv ℝ B (r, u)).comp L‖ ≤ b 1 := by
    calc
      _ ≤ ‖fderiv ℝ B (r, u)‖ * ‖L‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ B (r, u)‖ := mul_le_of_le_one_right (norm_nonneg _) hL
      _ ≤ b 1 := by simpa only [norm_iteratedFDeriv_one] using hB.2.1 1 _ (hmem r hr)
  have hlip (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
      ‖B (r, u) - B (s, u)‖ ≤ b 1 * ‖r - s‖ :=
    (convex_Ioi (0 : ℝ)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun t ht => (hder t ht).hasFDerivWithinAt) hbound hs hr
  let l := 𝓝[>] (0 : ℝ)
  have hpos : ∀ᶠ r in l, 0 < r := self_mem_nhdsWithin
  have h0 : Tendsto (fun r : ℝ => r) l (𝓝 0) := nhdsWithin_le_nhds
  have hc : Cauchy (map (fun r : ℝ => B (r, u)) l) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    let δ := ε / (2 * (|b 1| + 1))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    refine ⟨(fun r : ℝ => B (r, u)) '' Ioo 0 δ, ?_, ?_⟩
    · rw [mem_map]
      filter_upwards [hpos, h0.eventually_lt_const hδ] with r hr hrd
      exact ⟨r, ⟨hr, hrd⟩, rfl⟩
    · rintro _ ⟨r, ⟨hr, hrd⟩, rfl⟩ _ ⟨s, ⟨hs, hsd⟩, rfl⟩
      rw [dist_eq_norm]
      have hdist : ‖r - s‖ ≤ δ := by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
      calc
        _ ≤ b 1 * ‖r - s‖ := hlip r s hr hs
        _ ≤ (|b 1| + 1) * δ := by gcongr; linarith [le_abs_self (b 1)]
        _ = ε / 2 := by dsimp [δ]; field_simp
        _ < ε := by linarith
  obtain ⟨v, hv⟩ := cauchy_map_iff_exists_tendsto.mp hc
  refine ⟨v, fun r hr => le_of_tendsto_of_tendsto ?_ ?_ (hpos.mono (fun s hs => hlip r s hr hs))⟩
  · exact (tendsto_const_nhds.sub hv).norm
  · simpa [Real.norm_eq_abs, abs_of_pos hr] using
      ((tendsto_const_nhds (x := r)).sub h0).norm.const_mul (b 1)

private theorem cone_tangent {b : ℕ → ℝ} {B : ℝ × Point D → V}
    (hB : ConeProfile b B) (a : Point D) :
    ∃ T : Point D → V, (∀ s ≥ (0 : ℝ), ∀ x, T (s • x) = s • T x) ∧
      (fun x => cone a B (a + x) - T x) =o[𝓝 0] fun x => x := by
  classical
  let trace (u : Point D) : V := if hu : ‖u‖ = 1 then (radial_trace hB u hu).choose else 0
  have htrace {u : Point D} (hu : ‖u‖ = 1) (r : ℝ) (hr : 0 < r) :
      ‖B (r, u) - trace u‖ ≤ b 1 * r := by
    dsimp only [trace]
    rw [dite_eq_left hu]
    exact (radial_trace hB u hu).choose_spec r hr
  let T (x : Point D) := ‖x‖ • trace (‖x‖⁻¹ • x)
  refine ⟨T, ?_, ?_⟩
  · intro s hs x
    rcases hs.eq_or_lt with rfl | hs
    · simp [T]
    by_cases hx : x = 0
    · simp [T, hx]
    have hdir : (s * ‖x‖)⁻¹ * s = ‖x‖⁻¹ := by
      field_simp [hs.ne', norm_ne_zero_iff.mpr hx]
    simp only [T, norm_smul, Real.norm_of_nonneg hs.le, smul_smul, hdir]
  · rw [isLittleO_iff]
    intro ε hε
    have h := (continuous_norm.continuousAt (x := (0 : Point D))).tendsto.const_mul (b 1)
    simp only [norm_zero, mul_zero] at h
    filter_upwards [h.eventually_lt_const hε] with x hx
    by_cases hzero : x = 0
    · simp [hzero, T, cone]
    have hp : 0 < ‖x‖ := norm_pos_iff.mpr hzero
    have hu : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp.ne']
    simp only [cone, T, add_sub_cancel_left, ← smul_sub, norm_smul, norm_norm]
    calc
      _ ≤ ‖x‖ * (b 1 * ‖x‖) := mul_le_mul_of_nonneg_left (htrace hu _ hp) hp.le
      _ ≤ ε * ‖x‖ := by rw [mul_comm ‖x‖]; gcongr

theorem series_tangent {ι : Type} {L : ℝ} {c : ℕ → ℝ} {a : ι → Point D} {b : ι → ℕ → ℝ}
    {F₀ F : Point D → V} {B : ι → ℝ × Point D → V} (hD : 1 ≤ D)
    (hs : ConeSeries L c a b F₀ B F) (x : Point D) (hx : ¬ DifferentiableAt ℝ F x) :
    ∃ (M : ℝ) (T : Point D → V), (∀ y z, ‖F y - F z‖ ≤ M * ‖y - z‖) ∧
      (∀ s ≥ (0 : ℝ), ∀ z, T (s • z) = s • T z) ∧
      (∀ A : Point D →L[ℝ] V, T ≠ A) ∧
      (fun z => F (x + z) - F x - T z) =o[𝓝 0] fun z => z := by
  classical
  obtain ⟨C, hC, hcone⟩ := RegConeDerivatives.proof D 1 hD
  let f i := cone (a i) (B i)
  let M i := C * (b i 0 + b i 1)
  have hM : Summable M := ((hs.summable 0).add (hs.summable 1)).mul_left C
  have hM₀ i : 0 ≤ M i := mul_nonneg hC.le (add_nonneg
    (Cone.profile_nonneg_of_dim hD (hs.profile i) 0) (Cone.profile_nonneg_of_dim hD (hs.profile i) 1))
  have hlip i : ∀ y z, ‖f i y - f i z‖ ≤ M i * ‖y - z‖ :=
    (hcone V (a i) (b i) (B i) (hs.profile i)).2.2
  have hF (y z : Point D) : ‖F y - F z‖ ≤ (c 1 + ∑' i, M i) * ‖y - z‖ := by
    have hbase : ‖F₀ y - F₀ z‖ ≤ c 1 * ‖y - z‖ := by
      apply Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ)
        (fun w _ => hs.smooth.differentiable (by simp) w) (fun w _ => ?_)
        convex_univ (mem_univ z) (mem_univ y)
      simpa only [norm_iteratedFDeriv_one] using hs.bound 1 w
    have hdiff := ((hs.hasSum y).sub (hs.hasSum z)).norm_le_of_bounded
      (hM.hasSum.mul_right ‖y - z‖) (fun i => hlip i y z)
    calc
      ‖F y - F z‖ = ‖(F₀ y - F₀ z) + ((F y - F₀ y) - (F z - F₀ z))‖ := by congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (by rw [add_mul]; exact add_le_add hbase hdiff)
  have hd i (hi : x ≠ a i) : DifferentiableAt ℝ (f i) x :=
    ((hcone V (a i) (b i) (B i) (hs.profile i)).1.contDiffAt
      (isOpen_compl_singleton.mem_nhds hi)).differentiableAt (by simp)
  have hF₀ := hs.smooth.differentiable (by simp) x
  have hcenter : x ∈ range a := by
    by_contra h
    have hdiff := differentiableAt_of_sum hM hM₀ hlip x
      (fun i => hd i (fun he => h ⟨i, he.symm⟩)) hs.hasSum
    have he : (fun y => (F y - F₀ y) + F₀ y) = F := funext fun y => sub_add_cancel _ _
    exact hx (he ▸ hdiff.add hF₀)
  obtain ⟨i, hi⟩ := hcenter
  let R (y : Point D) := F y - F₀ y - f i y
  have hR : DifferentiableAt ℝ R x := by
    apply differentiableAt_of_sum (ι := {j : ι // j ∉ ({i} : Finset ι)}) (hM.subtype _) (fun j => hM₀ j)
      (fun j => hlip j) x (fun j => hd j (fun he => j.property
          (Finset.mem_singleton.mpr (hs.centers (he.symm.trans hi.symm)))))
    intro y
    have hy : HasSum (fun j => f j y) (F y - F₀ y) := hs.hasSum y
    apply (Finset.hasSum_compl_iff (f := fun j => f j y) ({i} : Finset ι)).mpr
    simpa only [Finset.sum_singleton, R, sub_add_cancel] using hy
  have hreg : DifferentiableAt ℝ (fun y => R y + F₀ y) x := hR.add hF₀
  let A := fderiv ℝ (fun y => R y + F₀ y) x
  obtain ⟨T, hT, hsmall⟩ := cone_tangent (hs.profile i) (a i)
  have hsm := hasFDerivAt_iff_isLittleO_nhds_zero.mp hreg.hasFDerivAt
  have hfzero : f i x = 0 := by simp [f, ← hi, cone]
  have hsmall' : (fun z => f i (x + z) - T z) =o[𝓝 0] fun z => z := by
    rw [← hi]
    exact hsmall
  have herr : (fun z => F (x + z) - F x - (T z + A z)) =o[𝓝 0] fun z => z := by
    convert hsmall'.add hsm using 1
    funext z
    change _ = (f i (x + z) - T z) + (R (x + z) + F₀ (x + z) - (R x + F₀ x) - A z)
    dsimp only [R]
    rw [hfzero]
    abel
  refine ⟨_, fun z => T z + A z, hF, fun s hs z => ?_, fun P hP => ?_, herr⟩
  · change T (s • z) + A (s • z) = s • (T z + A z)
    rw [hT s hs, map_smul, smul_add]
  · exact hx (hasFDerivAt_iff_isLittleO_nhds_zero.mpr (by
      simpa only [← congrFun hP] using herr) : HasFDerivAt F P x).differentiableAt

end BoundaryLayers.SpacesSharp
