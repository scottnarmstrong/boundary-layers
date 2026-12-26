/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Rate.Convergence
import BoundaryLayers.Proofs.Found.InwardCollarAndStripGeometry.StripVolume
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.SpecificLimits.Basic

/-! The logarithmic collar estimate from SZ16 L3115–3138, in PROOF §6.4. -/

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem log_depth_bound {δ t s : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (ht : 0 < t) (ht₁ : t ≤ 1) (hts : t ≤ s) :
    1 + Real.log (2 + s⁻¹) ≤ (1 + 3 / δ) * t ^ (-δ) := by
  have hs := ht.trans_le hts
  have harg : 2 + s⁻¹ ≤ 3 * t⁻¹ := by
    have hi := inv_le_inv₀ hs ht |>.mpr hts
    have htinv := one_le_inv₀ ht |>.mpr ht₁
    linarith
  have hp : 0 < 3 * t⁻¹ := by positivity
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp δ)
  rw [Real.log_rpow hp] at hlog
  have hpow : (3 * t⁻¹) ^ δ ≤ 3 * t ^ (-δ) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (by positivity),
      Real.inv_rpow ht.le, Real.rpow_neg ht.le]
    gcongr
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hδ₁
  have hlarge : 1 ≤ t ^ (-δ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge ht ht₁ (show -δ ≤ 0 by linarith)
  have hm := Real.log_le_log (by positivity : 0 < 2 + s⁻¹) harg
  refine le_of_mul_le_mul_right ?_ hδ
  have hK : (1 + 3 / δ) * δ = δ + 3 := by rw [add_mul, one_mul, div_mul_cancel₀ _ hδ.ne']
  rw [mul_right_comm (1 + 3 / δ), hK]
  nlinarith [mul_le_mul_of_nonneg_left hm hδ.le, mul_le_mul_of_nonneg_left hlarge hδ.le]

private theorem depth_geometry (Ω : Domain d) (hd : 2 ≤ d) :
    (∀ x ∈ Ω.interior, 0 < bdryDepth Ω x) ∧
    ∀ t > 0, {x ∈ Ω.interior | bdryDepth Ω x < t} = boundaryStrip Ω.interior t := by
  have hclass : InDomainClass Ω Ω.interior Ω.normal :=
    Or.inl ⟨1, le_rfl, 0, by simp [dilatedDomain], by simp [EqOn]⟩
  obtain ⟨ho, _, _, hfront, _, _⟩ := DomainClassBasic.proof Ω Ω.interior Ω.normal hd hclass
  have hdim : Nontrivial (Point d) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by simpa using (show 0 < d by omega))
  have hb : (boundary Ω).Nonempty :=
    hfront (fun h => NormedSpace.unbounded_univ ℝ (Point d) (h ▸ Ω.bounded))
  constructor
  · intro x hx
    apply (infDist_pos_iff_notMem_closure hb).mp
    rw [boundary, isClosed_frontier.closure_eq, frontier, ho.interior_eq]
    exact fun h => h.2 hx
  · intro t ht
    ext x
    simp only [boundaryStrip, mem_ofPred_eq, bdryDepth, boundary, infDist]
    rw [← ENNReal.toReal_lt_toReal (infEDist_ne_top (show (frontier Ω.interior).Nonempty from hb)) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal ht.le]

private theorem ring_cover {t s : ℝ} (hs : 0 < s) (hst : s < t) :
    ∃ j : ℕ, t * (1 / 4 : ℝ) ^ (j + 1) ≤ s ∧ s < t * (1 / 4 : ℝ) ^ j := by
  have hl : Tendsto (fun j : ℕ => t * (1 / 4 : ℝ) ^ (j + 1)) atTop (𝓝 0) := by
    simp only [pow_succ]
    simpa only [mul_zero, zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 4 : ℝ))
        (by norm_num)).mul_const (1 / 4 : ℝ)).const_mul t
  have hex : ∃ j : ℕ, t * (1 / 4 : ℝ) ^ (j + 1) ≤ s :=
    ((hl.eventually (eventually_lt_nhds hs)).mono fun _ h => h.le).exists
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases hj : Nat.find hex with
  | zero => simpa using hst
  | succ j => exact lt_of_not_ge (Nat.find_min hex (by omega : j < Nat.find hex))

private theorem l2_of_square_bound {μ : Measure (Point d)} {u : Field d m} {M : ℝ}
    (hu : AEStronglyMeasurable u μ) (hM : 0 ≤ M)
    (h : (∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2) ∂μ) ≤ ENNReal.ofReal (M ^ 2)) :
    LpBound 2 μ u M := by
  have hnorm : eLpNorm u 2 μ ≤ ENNReal.ofReal M := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hu]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, ← ofReal_norm]
    simp_rw [← ENNReal.ofReal_pow (norm_nonneg _)]
    refine (ENNReal.rpow_le_rpow h (by norm_num : 0 ≤ (1 / 2 : ℝ))).trans_eq ?_
    rw [ENNReal.ofReal_pow hM, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have he : exponent 2 = 2 := by norm_num [exponent]
  unfold LpBound
  rw [he]
  refine ⟨hnorm.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  rw [normLp, he, ← toReal_eLpNorm, ← ENNReal.toReal_ofReal hM]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm


private theorem collar_square (Ω : Domain d) (hd : 2 ≤ d) {δ V : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ < 1 / 4) (hV : 0 < V) :
    ∃ A > 0, ∀ {D : Set (Point d)} {h B : ℝ} {u : Field d m},
      MeasurableSet D → D ⊆ Ω.interior → 0 < h → h ≤ 1 → 0 ≤ B →
      volume D ≤ ENNReal.ofReal (V * h * (1 + |Real.log h|)) →
      (∀ᵐ x ∂(volume.restrict D), ‖u x‖ ≤ B * (1 + Real.log (2 + (bdryDepth Ω x)⁻¹))) →
      (∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2) ∂(volume.restrict D)) ≤
        ENNReal.ofReal (A * h ^ (1 - 3 * δ) * B ^ 2) := by
  obtain ⟨C, hC, hstrip⟩ := FixedCollarVolume.proof Ω hd
  obtain ⟨hdepth, hstr⟩ := depth_geometry Ω hd
  let K := 1 + 3 / δ
  let r : ℝ := 1 / 4
  let q := r ^ (1 - 2 * δ)
  let J := C * r ^ (-2 * δ)
  have hr : 0 < r := by norm_num [r]
  have hr₁ : r < 1 := by norm_num [r]
  have hq : 0 ≤ q := by positivity
  have hq₁ : q < 1 := Real.rpow_lt_one hr.le hr₁ (by linarith)
  have hK : 0 < K := by dsimp [K]; positivity
  have hJ : 0 < J := by dsimp [J]; positivity
  refine ⟨K ^ 2 * (V * K + J * (1 - q)⁻¹), by positivity, ?_⟩
  intro D h B u hD hsub hh hh₁ hB hvol hu
  let μ := volume.restrict D
  let f := fun x => ENNReal.ofReal (‖u x‖ ^ 2)
  let W := (B * K) ^ 2 * h ^ (-2 * δ)
  have hW : 0 ≤ W := by positivity
  let E := {x | h ≤ bdryDepth Ω x}
  let R := fun j : ℕ => {x | h * r ^ (j + 1) ≤ bdryDepth Ω x ∧ bdryDepth Ω x < h * r ^ j}
  have hmeas : Measurable (bdryDepth Ω) := (continuous_infDist_pt (boundary Ω)).measurable
  have hE : MeasurableSet E := measurableSet_le measurable_const hmeas
  have hR (j : ℕ) : MeasurableSet (R j) :=
    (measurableSet_le measurable_const hmeas).inter (measurableSet_lt hmeas measurable_const)
  have hcover : ∀ᵐ x ∂μ, x ∈ E ∪ ⋃ j, R j := by
    filter_upwards [ae_restrict_mem hD] with x hx
    by_cases hxe : h ≤ bdryDepth Ω x
    · exact Or.inl hxe
    · obtain ⟨j, hj⟩ := ring_cover (hdepth x (hsub hx)) (lt_of_not_ge hxe)
      exact Or.inr (mem_iUnion.mpr ⟨j, hj⟩)
  have hconst {s : Set (Point d)} (hs : MeasurableSet s) {t : ℝ}
      (ht : 0 < t) (ht₁ : t ≤ 1) (hst : ∀ x ∈ s, t ≤ bdryDepth Ω x) :
      (∫⁻ x in s, f x ∂μ) ≤ ENNReal.ofReal ((B * K) ^ 2 * t ^ (-2 * δ)) * μ s := by
    rw [← setLIntegral_const]
    apply setLIntegral_mono_ae' hs
    filter_upwards [hu] with x hx hxs
    have hb := hx.trans (mul_le_mul_of_nonneg_left
      (log_depth_bound hδ (by linarith) ht ht₁ (hst x hxs)) hB)
    have heq : (B * (K * t ^ (-δ))) ^ 2 = (B * K) ^ 2 * t ^ (-2 * δ) := by
      rw [← mul_assoc, mul_pow, ← Real.rpow_mul_natCast ht.le]
      congr 2
      push_cast
      ring
    dsimp [f]
    rw [← heq]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hb _)
  have hmass : μ E ≤ ENNReal.ofReal (V * K * h ^ (1 - δ)) := by
    have hlog : 1 + |Real.log h| ≤ K * h ^ (-δ) := by
      rw [abs_of_nonpos (Real.log_nonpos hh.le hh₁), ← Real.log_inv]
      refine (add_le_add_right (Real.log_le_log (by positivity) (by linarith : h⁻¹ ≤ 2 + h⁻¹)) 1).trans ?_
      exact log_depth_bound hδ (by linarith) hh hh₁ le_rfl
    have heq : V * h * (K * h ^ (-δ)) = V * K * h ^ (1 - δ) := by
      rw [sub_eq_add_neg, Real.rpow_add hh, Real.rpow_one]
      ring
    exact ((measure_mono (subset_univ E)).trans_eq (Measure.restrict_apply_univ D)).trans (hvol.trans
      (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hlog (by positivity)).trans_eq heq)))
  have hout : (∫⁻ x in E, f x ∂μ) ≤ ENNReal.ofReal (W * (V * K) * h ^ (1 - δ)) := by
    calc
      _ ≤ ENNReal.ofReal W * ENNReal.ofReal (V * K * h ^ (1 - δ)) :=
        (hconst hE hh hh₁ fun _ hx => hx).trans (mul_le_mul_right hmass _)
      _ = _ := by rw [← ENNReal.ofReal_mul hW]; congr 1; ring
  have hring (j : ℕ) : (∫⁻ x in R j, f x ∂μ) ≤ ENNReal.ofReal (W * J * h) * (ENNReal.ofReal q) ^ j := by
    have ht : 0 < h * r ^ j := by positivity
    have ht' : 0 < h * r ^ (j + 1) := by positivity
    have ht₁ : h * r ^ (j + 1) ≤ 1 := by
      simpa using mul_le_mul hh₁ (pow_le_one₀ hr.le hr₁.le : r ^ (j + 1) ≤ 1)
        (by positivity) zero_le_one
    have hm : μ (R j) ≤ ENNReal.ofReal (C * (h * r ^ j)) := by
      rw [Measure.restrict_apply (hR j)]
      apply le_trans (measure_mono ?_) (hstrip _ ht)
      rw [← hstr _ ht]
      exact fun x hx => ⟨hsub hx.2, hx.1.2⟩
    calc
      _ ≤ ENNReal.ofReal ((B * K) ^ 2 * (h * r ^ (j + 1)) ^ (-2 * δ)) *
          ENNReal.ofReal (C * (h * r ^ j)) :=
        (hconst (hR j) ht' ht₁ fun _ hx => hx.1).trans (mul_le_mul_right hm _)
      _ = _ := by
        rw [← ENNReal.ofReal_pow hq, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hjpow : (r ^ j) ^ (-2 * δ) = (r ^ (-2 * δ)) ^ j := by
          rw [← Real.rpow_natCast_mul hr.le, mul_comm (j : ℝ), Real.rpow_mul_natCast hr.le]
        have hrpow : (r ^ (j + 1)) ^ (-2 * δ) = (r ^ (-2 * δ)) ^ j * r ^ (-2 * δ) := by
          rw [pow_succ r j, Real.mul_rpow (by positivity) hr.le, hjpow]
        have hqeq : q = r ^ (-2 * δ) * r := by
          dsimp [q]
          rw [show 1 - 2 * δ = -2 * δ + 1 by ring, Real.rpow_add hr, Real.rpow_one]
        rw [Real.mul_rpow hh.le (by positivity), hrpow, hqeq, mul_pow]
        dsimp [W, J]
        ring
  have hsum : (∑' j, ENNReal.ofReal (W * J * h) * (ENNReal.ofReal q) ^ j) =
      ENNReal.ofReal (W * J * h * (1 - q)⁻¹) := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 hq, ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hq₁),
      ← ENNReal.ofReal_mul (by positivity)]
  calc
    (∫⁻ x, f x ∂μ) = ∫⁻ x in E ∪ ⋃ j, R j, f x ∂μ := by
      rw [Measure.restrict_eq_self_of_ae_mem hcover]
    _ ≤ (∫⁻ x in E, f x ∂μ) + ∑' j, ∫⁻ x in R j, f x ∂μ :=
      (lintegral_union_le _ _ _).trans (add_le_add_right (lintegral_iUnion_le _ _) _)
    _ ≤ ENNReal.ofReal (W * (V * K) * h ^ (1 - δ)) +
        ENNReal.ofReal (W * J * h * (1 - q)⁻¹) := by
      rw [← hsum]
      exact add_le_add hout (ENNReal.tsum_le_tsum hring)
    _ ≤ ENNReal.ofReal (K ^ 2 * (V * K + J * (1 - q)⁻¹) * h ^ (1 - 3 * δ) * B ^ 2) := by
      have hle : h ≤ h ^ (1 - δ) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hh hh₁ (show 1 - δ ≤ 1 by linarith)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ W * (V * K) * h ^ (1 - δ) + W * J * h ^ (1 - δ) * (1 - q)⁻¹ := by gcongr
        _ = _ := by
          dsimp [W]
          rw [show 1 - 3 * δ = -2 * δ + (1 - δ) by ring, Real.rpow_add hh]
          ring

/-- The interior logarithmic estimate yields the required small norm on a
measurable collar. See SZ16 L3115–3138 and PROOF §6.4. -/
public theorem RateCollarError.proof : RateCollarError.Stmt := by
  intro d m Ω V δ σ hd hV hδ hδ₁ hσ
  obtain ⟨A, hA, hsq⟩ := collar_square (m := m) Ω hd hδ hδ₁ hV
  refine ⟨Real.sqrt A, Real.sqrt_pos.2 hA, ?_⟩
  intro D ε B u hD hsub hε hB h hvol hu hpt
  have hh : 0 < h := Real.rpow_pos_of_pos hε.1 _
  have hh₁ : h ≤ 1 := Real.rpow_le_one hε.1.le hε.2 (by linarith)
  have hμ : volume.restrict D ≤ bulk Ω := Measure.restrict_mono hsub le_rfl
  have hb := hsq hD hsub hh hh₁ hB hvol (ae_mono hμ hpt)
  apply l2_of_square_bound (hu.mono_measure hμ)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hε.1.le _)) hB)
  apply hb.trans (ENNReal.ofReal_le_ofReal ?_)
  have hp : 2 * (lowDimensionalBase d - σ) ≤ (1 - δ) * (1 - 3 * δ) := by
    have hbase : lowDimensionalBase d ≤ 1 / 2 := by
      unfold lowDimensionalBase
      split <;> norm_num
    nlinarith [sq_nonneg δ]
  have hs := Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2 hp
  rw [Real.rpow_mul hε.1.le, mul_comm (2 : ℝ), Real.rpow_mul hε.1.le, Real.rpow_two] at hs
  rw [mul_pow, mul_pow, Real.sq_sqrt hA.le]
  gcongr

end BoundaryLayers
