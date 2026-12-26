/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.Estimates
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Localized derivative bounds for PROOF §1.3. The volume and conormal scaling
is as in SLN L8667–8674. -/

open MeasureTheory Set Filter Function
open scoped ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.LocalPointwise

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem comp_bound_at {f : E → F} {g : F → G} {x : E} {k : ℕ}
    {C D : ℝ} (hf : ContDiffAt ℝ (k : ℕ∞ω) f x) (hg : ContDiffAt ℝ (k : ℕ∞ω) g (f x))
    (hC : ∀ i ≤ k, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ k (g ∘ f) x‖ ≤ k.factorial * C * D ^ k := by
  obtain ⟨s, hs, hxs, hfs⟩ := hf.contDiffOn' le_rfl (by simp)
  obtain ⟨t, ht, hxt, hgt⟩ := hg.contDiffOn' le_rfl (by simp)
  simp at hfs hgt
  let U := s ∩ f ⁻¹' t
  have hU : IsOpen U := hfs.continuousOn.isOpen_inter_preimage hs ht
  have hxU : x ∈ U := ⟨hxs, hxt⟩
  have hfU : ContDiffOn ℝ (k : ℕ∞ω) f U := hfs.mono inter_subset_left
  have h := norm_iteratedFDerivWithin_comp_le hgt hfU (n := k) (C := C) (D := D) le_rfl
    ht.uniqueDiffOn hU.uniqueDiffOn (fun _ hz => hz.2) hxU
    (fun i hi => by rw [iteratedFDerivWithin_of_isOpen i ht hxt]; exact hC i hi)
    (fun i hi hik => by rw [iteratedFDerivWithin_of_isOpen i hU hxU]; exact hD i hi hik)
  rwa [iteratedFDerivWithin_of_isOpen k hU hxU] at h

private theorem iteratedFDeriv_dilation (f : E → F) (k : ℕ) {a : ℝ} (ha : a ≠ 0)
    (x : E) :
    iteratedFDeriv ℝ k (fun y => f (a • y)) x = a ^ k • iteratedFDeriv ℝ k f (a • x) := by
  let e : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 a ha)
  have h := e.iteratedFDerivWithin_comp_right f (s := univ) uniqueDiffOn_univ
    (x := x) (mem_univ _) k
  simp only [preimage_univ, iteratedFDerivWithin_univ] at h
  change iteratedFDeriv ℝ k (fun y => f (a • y)) x = _ at h
  rw [h]
  ext v
  change iteratedFDeriv ℝ k f (a • x) (fun i => a • v i) = _
  rw [ContinuousMultilinearMap.map_smul_univ]
  simp

/-- Composition at two different scales, with the dilation performed before
using the chain rule. -/
public theorem scaled_comp {f : E → F} {g : F → G} {x : E} {k : ℕ} {a b C D : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hD₀ : 1 ≤ D)
    (hf : ContDiffAt ℝ (k : ℕ∞ω) f x) (hg : ContDiffAt ℝ (k : ℕ∞ω) g (f x))
    (hC : ∀ i ≤ k, a ^ i * ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hD : ∀ i, 0 < i → i ≤ k → b ^ i * ‖iteratedFDeriv ℝ i f x‖ ≤ a * D) :
    b ^ k * ‖iteratedFDeriv ℝ k (g ∘ f) x‖ ≤ k.factorial * C * D ^ k := by
  let y := b⁻¹ • x
  have hy : b • y = x := by simp [y, smul_smul, hb.ne']
  let f' : E → F := fun z => a⁻¹ • f (b • z)
  let g' : F → G := fun z => g (a • z)
  have hff : a • f' y = f x := by simp [f', smul_smul, ha.ne', hy]
  have hgf : g' ∘ f' = fun z => (g ∘ f) (b • z) := by
    funext z
    simp [g', f', smul_smul, ha.ne']
  have hf' : ContDiffAt ℝ (k : ℕ∞ω) (fun z : E => f (b • z)) y :=
    (show ContDiffAt ℝ (k : ℕ∞ω) f (b • y) by rwa [hy]).comp y
      (contDiff_id.const_smul b).contDiffAt
  have hg' : ContDiffAt ℝ (k : ℕ∞ω) g' (f' y) :=
    (show ContDiffAt ℝ (k : ℕ∞ω) g (a • f' y) by rwa [hff]).comp (f' y)
      (contDiff_id.const_smul a).contDiffAt
  have h := comp_bound_at (C := C) (D := D) (hf'.const_smul a⁻¹) hg' (fun i hi => by
    rw [show g' = fun z => g (a • z) from rfl, iteratedFDeriv_dilation g i ha.ne',
      norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos ha _), hff]
    exact hC i hi) (fun i hi hik => by
    change ‖iteratedFDeriv ℝ i f' y‖ ≤ D ^ i
    rw [show f' = fun z => a⁻¹ • f (b • z) from rfl,
      iteratedFDeriv_const_smul_apply' (hf'.of_le (by exact_mod_cast hik)),
      iteratedFDeriv_dilation f i hb.ne', norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), abs_of_pos (pow_pos hb _), hy]
    calc
      a⁻¹ * (b ^ i * ‖iteratedFDeriv ℝ i f x‖) ≤ a⁻¹ * (a * D) :=
        mul_le_mul_of_nonneg_left (hD i hi hik) (inv_nonneg.mpr ha.le)
      _ = D := by rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
      _ ≤ D ^ i := le_self_pow₀ hD₀ (by omega))
  change ‖iteratedFDeriv ℝ k (g' ∘ f') y‖ ≤ _ at h
  simpa only [hgf, iteratedFDeriv_dilation (g ∘ f) k hb.ne', norm_smul, Real.norm_eq_abs,
    abs_of_pos (pow_pos hb _), hy] using h

/-- The scaled Leibniz estimate for a scalar times a field. -/
public theorem scaled_smul_at {f : E → ℝ} {g : E → F} {x : E} {k : ℕ} {a B C : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B)
    (hf : ContDiffAt ℝ (k : ℕ∞ω) f x) (hg : ContDiffAt ℝ (k : ℕ∞ω) g x)
    (hfB : ∀ i ≤ k, a ^ i * ‖iteratedFDeriv ℝ i f x‖ ≤ B)
    (hgC : ∀ i ≤ k, a ^ i * ‖iteratedFDeriv ℝ i g x‖ ≤ C) :
    a ^ k * ‖iteratedFDeriv ℝ k (fun y => f y • g y) x‖ ≤ 2 ^ k * B * C := by
  let y := a⁻¹ • x
  have hy : a • y = x := by simp [y, smul_smul, ha.ne']
  let f' : E → ℝ := fun z => f (a • z)
  let g' : E → F := fun z => g (a • z)
  have hf' : ContDiffAt ℝ (k : ℕ∞ω) f' y :=
    (show ContDiffAt ℝ (k : ℕ∞ω) f (a • y) by rwa [hy]).comp y
      (contDiff_id.const_smul a).contDiffAt
  have hg' : ContDiffAt ℝ (k : ℕ∞ω) g' y :=
    (show ContDiffAt ℝ (k : ℕ∞ω) g (a • y) by rwa [hy]).comp y
      (contDiff_id.const_smul a).contDiffAt
  obtain ⟨s, hs, hys, hfs⟩ := hf'.contDiffOn' le_rfl (by simp)
  obtain ⟨t, ht, hyt, hgt⟩ := hg'.contDiffOn' le_rfl (by simp)
  simp at hfs hgt
  have hst := hs.inter ht
  have h := norm_iteratedFDerivWithin_smul_le (hfs.mono inter_subset_left)
    (hgt.mono inter_subset_right) hst.uniqueDiffOn (show y ∈ s ∩ t from ⟨hys, hyt⟩)
    (n := k) le_rfl
  simp_rw [iteratedFDerivWithin_of_isOpen _ hst ⟨hys, hyt⟩] at h
  have hb : ∀ i ≤ k, ‖iteratedFDeriv ℝ i f' y‖ ≤ B := by
    intro i hi
    simpa only [f', iteratedFDeriv_dilation f i ha.ne', norm_smul, Real.norm_eq_abs,
      abs_of_pos (pow_pos ha _), hy] using hfB i hi
  have hc : ∀ i ≤ k, ‖iteratedFDeriv ℝ i g' y‖ ≤ C := by
    intro i hi
    simpa only [g', iteratedFDeriv_dilation g i ha.ne', norm_smul, Real.norm_eq_abs,
      abs_of_pos (pow_pos ha _), hy] using hgC i hi
  have hs' : ‖iteratedFDeriv ℝ k (fun z => f' z • g' z) y‖ ≤ 2 ^ k * B * C := by
    refine h.trans (le_trans (b := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B * C)
      (Finset.sum_le_sum fun i hi => ?_) ?_)
    · have hik : i ≤ k := by simpa using Finset.mem_range.mp hi
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hb i hik) (by positivity))
        (hc (k - i) (Nat.sub_le ..)) (norm_nonneg _) (by positivity)
    · simp_rw [← Finset.sum_mul]
      have hchoose : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = 2 ^ k := by
        exact_mod_cast Nat.sum_range_choose k
      rw [hchoose]
  change ‖iteratedFDeriv ℝ k (fun z => (fun w => f w • g w) (a • z)) y‖ ≤ _ at hs'
  simpa only [iteratedFDeriv_dilation (fun w => f w • g w) k ha.ne', norm_smul, Real.norm_eq_abs,
    abs_of_pos (pow_pos ha _), hy] using hs'

/-- A continuous linear operation on a field costs its operator norm. -/
public theorem scaled_linear_at (L : F →L[ℝ] G) {u : E → F} {x : E} {k : ℕ}
    {a N : ℝ} (ha : 0 ≤ a) (hu : ContDiffAt ℝ (k : ℕ∞ω) u x)
    (hN : a ^ k * ‖iteratedFDeriv ℝ k u x‖ ≤ N) :
    a ^ k * ‖iteratedFDeriv ℝ k (L ∘ u) x‖ ≤ ‖L‖ * N := by
  calc
    _ ≤ a ^ k * (‖L‖ * ‖iteratedFDeriv ℝ k u x‖) :=
      mul_le_mul_of_nonneg_left (L.norm_iteratedFDeriv_comp_left hu le_rfl) (pow_nonneg ha _)
    _ = ‖L‖ * (a ^ k * ‖iteratedFDeriv ℝ k u x‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hN (norm_nonneg _)

public theorem scaled_derivCoord_at {d : ℕ} (i : Fin d) {u : Point d → F} {x : Point d}
    {k : ℕ} {a N : ℝ} (ha : 0 < a) (hu : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) u x)
    (hN : a ^ (k + 1) * ‖iteratedFDeriv ℝ (k + 1) u x‖ ≤ N) :
    a ^ k * ‖iteratedFDeriv ℝ k (derivCoord i u) x‖ ≤ a⁻¹ * N := by
  have hc := hu.contDiffOn' le_rfl (by simp)
  obtain ⟨U, hU, hx, huc⟩ := hc
  simp at huc
  have hfd : ContDiffOn ℝ (k : ℕ∞ω) (fderiv ℝ u) U :=
    huc.fderiv_of_isOpen hU (by exact_mod_cast (le_rfl : k + 1 ≤ k + 1))
  let L := ContinuousLinearMap.apply ℝ F (basis i)
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro T
    exact (T.le_opNorm (basis i)).trans_eq (by simp [basis])
  have hb : a ^ k * ‖iteratedFDeriv ℝ k (fderiv ℝ u) x‖ ≤ a⁻¹ * N := by
    rw [norm_iteratedFDeriv_fderiv]
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀' ha).2
    simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using hN
  exact (scaled_linear_at L ha.le (hfd.contDiffAt (hU.mem_nhds hx)) hb).trans
    (mul_le_of_le_one_left (by positivity [show 0 ≤ N from (by positivity : 0 ≤
      a ^ (k + 1) * ‖iteratedFDeriv ℝ (k + 1) u x‖).trans hN]) hL)

end BoundaryLayers.LocalPointwise
