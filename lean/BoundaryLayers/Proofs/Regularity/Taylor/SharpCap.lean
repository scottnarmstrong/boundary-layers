/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.KernelExpansion.ConeTerm
public import BoundaryLayers.Proofs.Regularity.LocalForm.Weighted

import all BoundaryLayers.Proofs.Regularity.KernelExpansion.ConeTerm
import all BoundaryLayers.Proofs.Regularity.Cone.Derivatives

/-! Sharp joint cap derivatives. -/

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace BoundaryLayers.Taylor

open KernelExpansion

variable {D : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

private abbrev H (D : ℕ) := Point D × Point (D + 1)
private abbrev Y (D : ℕ) := (ℝ × Point D) × Point (D + 1)

private def scale (A B : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (r : ℝ) : A × B →L[ℝ] A × B :=
  (r • ContinuousLinearMap.id ℝ A).prodMap (ContinuousLinearMap.id ℝ B)

private theorem scale_norm (A B : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {r R : ℝ} (hr : 0 ≤ r) (hR : 1 ≤ R)
    (h : r ≤ R) : ‖scale A B r‖ ≤ R := by
  refine ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hR) fun z => ?_
  change ‖(r • z.1, z.2)‖ ≤ _
  rw [Prod.norm_def, norm_smul, Real.norm_of_nonneg hr]
  exact max_le ((mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le z) (zero_le_one.trans hR)))
    ((norm_snd_le z).trans (le_mul_of_one_le_left (norm_nonneg _) hR))

private def radiusScale (D : ℕ) (r : ℝ) : Y D →L[ℝ] Y D :=
  (scale ℝ (Point D) r).prodMap (ContinuousLinearMap.id ℝ (Point (D + 1)))

private theorem radiusScale_norm {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ‖radiusScale D r‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  change ‖(scale ℝ (Point D) r z.1, z.2)‖ ≤ _
  rw [Prod.norm_def, one_mul]
  exact max_le (((scale ℝ (Point D) r).le_of_opNorm_le
    (scale_norm ℝ (Point D) hr.1 le_rfl hr.2) z.1).trans (by simp [norm_fst_le]))
    (norm_snd_le z)

private theorem radiusScale_maps {r : ℝ} (hr : 0 < r) :
    MapsTo (radiusScale D r) (polarDomain (Point D) ×ˢ univ)
      (polarDomain (Point D) ×ˢ univ) := by
  intro z hz
  exact ⟨⟨mul_pos hr hz.1.1, hz.1.2⟩, mem_univ _⟩

private theorem scaled_profile {b : Y D → W} {β : ℕ → ℝ} (hb : Profile b β)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    let f := b ∘ radiusScale D r
    ContDiffOn ℝ ∞ f (polarDomain (Point D) ×ˢ univ) ∧
      ∀ i z, z ∈ polarDomain (Point D) ×ˢ univ →
        ‖iteratedFDeriv ℝ i f z‖ ≤ β i := by
  intro f
  have hL := radiusScale_maps (D := D) hr
  refine ⟨hb.smooth.comp (radiusScale D r).contDiff.contDiffOn hL, ?_⟩
  intro i z hz
  have h := Cone.norm_comp_linear (radiusScale D r) isOpen_profileDomain hb.smooth (hL hz) i
  exact h.trans ((mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (radiusScale_norm ⟨hr.le, hr1⟩))).trans
    (hb.bound _ _ (hL hz)))

/-- Sharp joint jet bound at tangential vectors of length at most one. -/
private theorem base_sharp (D j : ℕ) (hD : 0 < D) :
    ∃ c ≥ (0 : ℝ), ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
      (b : Y D → W) (β : ℕ → ℝ), Profile b β → ∀ z : H D, z.1 ≠ 0 → ‖z.1‖ ≤ 1 →
      ‖iteratedFDeriv ℝ j (base b) z‖ ≤
        c * (∑ i ∈ Finset.range (j + 1), β i) * (‖z.1‖ * ‖z.1‖⁻¹ ^ j) := by
  obtain ⟨Q, hQ, hqb⟩ := coords_bound (D := D) j
  have hnorm : ∃ A ≥ (0 : ℝ), ∀ i ≤ j, ∀ u : Point D, ‖u‖ = 1 →
      ‖iteratedFDeriv ℝ i (norm : Point D → ℝ) u‖ ≤ A := by
    let S : Set (Point D) := {u | ‖u‖ = 1}
    have hS : IsCompact S := by
      have he : S = Metric.sphere (0 : Point D) 1 := by ext u; simp [S]
      rw [he]
      exact isCompact_sphere _ _
    have hb (i : ℕ) : ∃ A ≥ (0 : ℝ), ∀ u ∈ S, ‖iteratedFDeriv ℝ i (norm : Point D → ℝ) u‖ ≤ A := by
      have hc := (ContinuousOn.continuousOn_iteratedFDeriv (Cone.norm_smooth (E := Point D))
        Cone.isOpen_punctured (by exact_mod_cast (le_top : (i : ℕ∞) ≤ ⊤))).norm
      obtain ⟨A, hA⟩ := hS.bddAbove_image (hc.mono fun u hu =>
        norm_ne_zero_iff.mp (by simp [show ‖u‖ = 1 from hu]))
      exact ⟨max A 0, le_max_right _ _, fun u hu => (hA (mem_image_of_mem _ hu)).trans (le_max_left _ _)⟩
    choose A hA hb using hb
    exact ⟨∑ i ∈ Finset.range (j + 1), A i, Finset.sum_nonneg (fun i _ => hA i), fun i hi u hu =>
      (hb i u hu).trans (Finset.single_le_sum (fun i _ => hA i)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))⟩
  obtain ⟨A, hA, ha⟩ := hnorm
  refine ⟨(2 : ℝ) ^ j * A * j.factorial * Q ^ j, by positivity, ?_⟩
  intro W _ _ b β hb z hz hz1
  let r := ‖z.1‖
  have hr : 0 < r := norm_pos_iff.mpr hz
  let L := scale (Point D) (Point (D + 1)) r⁻¹
  let f := b ∘ radiusScale D r
  have hLz : ‖(L z).1‖ = 1 := by
    change ‖r⁻¹ • z.1‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      ← show r = ‖z.1‖ from rfl, inv_mul_cancel₀ hr.ne']
  have hz' : (L z).1 ≠ 0 := norm_ne_zero_iff.mp (by simp [hLz])
  have hf := scaled_profile hb hr hz1
  let U := {w : H D | w.1 ≠ 0}
  have hU : IsOpen U := isOpen_offAxis
  have hn : ContDiffOn ℝ ∞ (fun w : H D => ‖w.1‖) U :=
    Cone.norm_smooth.comp contDiff_fst.contDiffOn fun _ h => h
  have hs : ContDiffOn ℝ ∞ (base f) U := by
    rw [base_eq]
    exact (contDiff_fst.comp contDiff_fst).contDiffOn.smul hf.1 |>.comp coords_smooth coords_maps
  have hA' (i : ℕ) (hi : i ≤ j) :
      ‖iteratedFDeriv ℝ i (fun w : H D => ‖w.1‖) (L z)‖ ≤ A := by
    exact (Cone.norm_comp_linear (ContinuousLinearMap.fst ℝ (Point D) (Point (D + 1)))
      Cone.isOpen_punctured Cone.norm_smooth hz' i).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
        (ContinuousLinearMap.norm_fst_le ℝ _ _))).trans (ha i hi _ hLz))
  have hsum : 0 ≤ ∑ i ∈ Finset.range (j + 1), β i :=
    Finset.sum_nonneg fun i _ => hb.nonneg hD i
  have hb' (i : ℕ) (hi : i ≤ j) (p : Y D) (hp : p ∈ polarDomain (Point D) ×ˢ univ) :
      ‖iteratedFDeriv ℝ i f p‖ ≤ ∑ i ∈ Finset.range (j + 1), β i :=
    (hf.2 _ _ hp).trans (Finset.single_le_sum (fun k _ => hb.nonneg hD k)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
  have hbunit : ‖iteratedFDeriv ℝ j (base f) (L z)‖ ≤
      (2 : ℝ) ^ j * A * (j.factorial * (∑ i ∈ Finset.range (j + 1), β i) * Q ^ j) := by
    rw [base_eq, show radial f ∘ coords = (fun w : H D => ‖w.1‖ • f (coords w)) from by
      funext w; simp [radial, coords, Cone.polar]]
    change ‖iteratedFDeriv ℝ j (fun w : H D => ‖w.1‖ • f (coords w)) (L z)‖ ≤ _
    exact LocalForm.weighted_pullback_bound hU isOpen_profileDomain hn coords_smooth hf.1 coords_maps
      hz' hA hsum hQ hA' (fun i hi => hb' i hi _ (coords_maps hz'))
      (fun i hi hij => by simpa [hLz] using hqb (L z) hz' hLz.le i hi hij)
  have he : base b = fun w => r • base f (L w) := by
    funext w
    change ‖w.1‖ • b ((‖w.1‖, ‖w.1‖⁻¹ • w.1), w.2) =
      r • (‖r⁻¹ • w.1‖ • b ((r * ‖r⁻¹ • w.1‖, ‖r⁻¹ • w.1‖⁻¹ • (r⁻¹ • w.1)), w.2))
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), smul_smul,
      ← mul_assoc r, mul_inv_cancel₀ hr.ne', one_mul]
    have hi : (r⁻¹ * ‖w.1‖)⁻¹ * r⁻¹ = ‖w.1‖⁻¹ := by
      rw [mul_inv, inv_inv, mul_comm r, mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]
    rw [smul_smul, hi]
  have hLnorm : ‖L‖ ≤ r⁻¹ :=
    scale_norm _ _ (inv_nonneg.mpr hr.le) ((one_le_inv₀ hr).mpr hz1) le_rfl
  have hc : ContDiffAt ℝ ∞ (base f ∘ L) z :=
    (hs.contDiffAt (hU.mem_nhds hz')).comp z L.contDiff.contDiffAt
  rw [he]
  change ‖iteratedFDeriv ℝ j (fun w => r • (base f ∘ L) w) z‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hc.of_le (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))),
    norm_smul, Real.norm_of_nonneg hr.le]
  have hcomp := Cone.norm_comp_linear L hU hs hz' j
  refine (mul_le_mul_of_nonneg_left hcomp hr.le).trans ?_
  calc
    _ ≤ r * (((2 : ℝ) ^ j * A * (j.factorial * (∑ i ∈ Finset.range (j + 1), β i) * Q ^ j)) *
        r⁻¹ ^ j) := by gcongr
    _ = _ := by dsimp [r]; ring

/-- The cone jet has the sharp order of the tangential distance, also with phase derivatives. -/
public theorem cap_sharp (D j : ℕ) (hD : 0 < D) (hj : 1 ≤ j) :
    ∃ c ≥ (0 : ℝ), ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
      (ν : Point (D + 1)) (e : Point D →ₗᵢ[ℝ] Point (D + 1))
      (b : (ℝ × Point D) × Point (D + 1) → W) (β : ℕ → ℝ), ‖ν‖ = 1 →
      (∀ y, ⟪ν, e y⟫ = 0) → Profile b β → ∀ z ∈ good ν e, ∀ τ : ℝ, 0 < τ →
        (0 < ⟪ν, z.1⟫ → τ ≤ ‖tang e z.1‖) →
        ‖iteratedFDeriv ℝ j (term ν e b) z‖ ≤
          c * (∑ i ∈ Finset.range (j + 1), β i) * (τ⁻¹) ^ (j - 1) := by
  obtain ⟨c, hc, hbase⟩ := base_sharp D j hD
  refine ⟨c, hc, ?_⟩
  intro W _ _ ν e b β hν he hb z hz τ hτ hfar
  have hβ : 0 ≤ ∑ i ∈ Finset.range (j + 1), β i :=
    Finset.sum_nonneg fun i _ => hb.nonneg hD i
  have hnonneg : 0 ≤ c * (∑ i ∈ Finset.range (j + 1), β i) * (τ⁻¹) ^ (j - 1) := by positivity
  have hzero (h : term ν e b =ᶠ[𝓝 z] fun _ => 0) :
      ‖iteratedFDeriv ℝ j (term ν e b) z‖ = 0 := by
    rw [(h.iteratedFDeriv ℝ j).eq_of_nhds]
    cases j <;> simp
  rcases term_cases hν he hb hz with h | ⟨hp, ht, h⟩
  · rwa [hzero h]
  by_cases hbig : 1 / 2 < ‖tang e z.1‖
  · have hh : term ν e b =ᶠ[𝓝 z] fun _ => 0 := by
      refine h.trans ?_
      filter_upwards [(isOpen_lt continuous_const
        (show Continuous (fun x : Point (D + 1) × Point (D + 1) => ‖tang e x.1‖) by fun_prop)).mem_nhds hbig]
        with x hx
      exact base_zero hb (w := (tang e x.1, x.2)) (le_of_lt hx)
    rwa [hzero hh]
  let P := (tang e).prodMap (ContinuousLinearMap.id ℝ (Point (D + 1)))
  have hP : ‖P‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    change ‖(tang e x.1, x.2)‖ ≤ _
    rw [Prod.norm_def, one_mul]
    exact max_le (((tang e).le_of_opNorm_le (norm_tang e) x.1).trans (by simp [norm_fst_le]))
      (norm_snd_le x)
  have ht0 : 0 < ‖tang e z.1‖ := norm_pos_iff.mpr ht
  rw [(h.iteratedFDeriv ℝ j).eq_of_nhds]
  change ‖iteratedFDeriv ℝ j (base b ∘ P) z‖ ≤ _
  refine (Cone.norm_comp_linear P isOpen_offAxis (base_smooth hb) ht j).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hP)).trans ?_)
  have hh := hbase W b β hb (P z) ht (show ‖(P z).1‖ ≤ 1 from (not_lt.mp hbig).trans (by norm_num))
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hc hβ))
  change ‖tang e z.1‖ * (‖tang e z.1‖⁻¹) ^ j ≤ _
  have heq : ‖tang e z.1‖ * (‖tang e z.1‖⁻¹) ^ j = (‖tang e z.1‖⁻¹) ^ (j - 1) := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul, Nat.succ_sub_one]
  rw [heq]
  exact pow_le_pow_left₀ (inv_nonneg.mpr ht0.le) (inv_anti₀ hτ (hfar hp)) _

end BoundaryLayers.Taylor
