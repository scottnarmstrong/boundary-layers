/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Bdry.Comparison
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod

/-! Integration of the depth profile on a tangent half-ball. SZ16 L2122–2135. -/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace BoundaryLayers

private theorem depth_interval {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) :
    IntegrableOn (fun t => min 1 (ε / t)) (Ioo 0 R) ∧
      (∫ t in Ioo 0 R, min 1 (ε / t)) = ε * (1 + Real.log (R / ε)) := by
  let f := fun t : ℝ => min 1 (ε / t)
  have hR := hε.trans_le hεR
  have hi : IntegrableOn f (Ioo 0 R) := by
    refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) ?_)
      ((measurable_const.min (measurable_const.div measurable_id)).aestronglyMeasurable) ?_
    · rw [Real.volume_Ioo]
      exact ENNReal.ofReal_ne_top
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (Real.norm_of_nonneg (le_min zero_le_one (div_nonneg hε.le ht.1.le))).le.trans
        (min_le_left _ _)
  refine ⟨hi, ?_⟩
  have hwhole : IntervalIntegrable f volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le).2 hi
  have hleft : IntervalIntegrable f volume 0 ε :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hε.le).2
      (hi.mono_set fun _ ht => ⟨ht.1, ht.2.trans_le hεR⟩)
  have hright : IntervalIntegrable f volume ε R := hleft.symm.trans hwhole
  have ha : (∫ t in (0 : ℝ)..ε, f t) = ε := by
    rw [intervalIntegral.integral_of_le hε.le, ← restrict_Ioo_eq_restrict_Ioc]
    calc
      _ = ∫ _ in Ioo (0 : ℝ) ε, (1 : ℝ) :=
        setIntegral_congr_fun measurableSet_Ioo fun t ht =>
          min_eq_left ((le_div_iff₀ ht.1).2 (by simpa using ht.2.le))
      _ = ε := by simp [measureReal_def, Real.volume_Ioo, hε.le]
  have hb : (∫ t in ε..R, f t) = ε * Real.log (R / ε) := by
    calc
      _ = ∫ t in ε..R, ε * t⁻¹ := by
        rw [intervalIntegral.integral_of_le hεR, intervalIntegral.integral_of_le hεR]
        apply setIntegral_congr_fun measurableSet_Ioc
        intro t ht
        change min 1 (ε / t) = ε * t⁻¹
        rw [← div_eq_mul_inv]
        exact min_eq_right ((div_le_iff₀ (hε.trans ht.1)).2 (by simpa using ht.1.le))
      _ = _ := by rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hε hR]
  change (∫ t in Ioo 0 R, f t) = _
  rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hR.le,
    ← intervalIntegral.integral_add_adjacent_intervals hleft hright, ha, hb]
  ring

private theorem depth_coordinates {k : ℕ} (p n : Point (k + 1)) (hn : ‖n‖ = 1) :
    ∃ e : Point (k + 1) ≃ᵐ ℝ × (Fin k → ℝ),
      MeasurePreserving e volume (volume.prod volume) ∧
      (∀ x, (e x).1 = inner ℝ n (p - x)) ∧
      (∀ x j, |(e x).2 j| ≤ ‖x - p‖) := by
  let s : Set (Fin (k + 1)) := {0}
  let : Subsingleton s := ⟨fun a b => Subtype.ext (by
    have ha : a.val = 0 := a.property
    have hb : b.val = 0 := b.property
    exact ha.trans hb.symm)⟩
  have hb₀ : Orthonormal ℝ (s.domRestrict (fun _ => -n)) := by
    exact orthonormal_subsingleton_iff.mpr fun _ => by simpa using hn
  obtain ⟨b, hb⟩ := hb₀.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace, Fintype.card_fin])
  have hb0 : b 0 = -n := hb 0 (mem_singleton _)
  let tr := (Homeomorph.subRight p).toMeasurableEquiv
  let ofLp := (MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)).symm
  let split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
  let e := ((tr.trans b.measurableEquiv).trans ofLp).trans split
  have htr : MeasurePreserving tr volume volume := by
    refine ⟨tr.measurable, ?_⟩
    change Measure.map (fun x : Point (k + 1) => x - p) volume = volume
    simpa only [sub_eq_add_neg] using map_add_right_eq_self volume (-p)
  refine ⟨e, ((htr.trans b.measurePreserving_measurableEquiv).trans
    (PiLp.volume_preserving_ofLp _)).trans
      (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0), ?_, ?_⟩
  · intro x
    change b.repr (x - p) 0 = _
    rw [b.repr_apply_apply, hb0, inner_neg_left, ← inner_neg_right, neg_sub]
  · intro x j
    change |b.repr (x - p) ((0 : Fin (k + 1)).succAbove j)| ≤ _
    simpa only [Real.norm_eq_abs, LinearIsometryEquiv.norm_map] using
      (PiLp.norm_apply_le (b.repr (x - p)) ((0 : Fin (k + 1)).succAbove j))

/-- The transverse cross-section is bounded by a cube in an orthonormal frame. -/
public theorem BdryPlaneDepthMass.proof : BdryPlaneDepthMass.Stmt := by
  intro d hd
  cases d with
  | zero => omega
  | succ k =>
    let B := 1 + (Real.log 2)⁻¹
    have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨2 ^ k * B, by dsimp [B]; positivity, ?_⟩
    intro p n ε R hn hε hεR
    let H := halfSpace n (inner ℝ p n) ∩ Metric.ball p R
    let f := fun x : Point (k + 1) => min 1 (ε / inner ℝ n (p - x))
    let g := fun t : ℝ => min 1 (ε / t)
    let box := Set.pi univ (fun _ : Fin k => Ioo (-R) R)
    let μ : Measure (ℝ × (Fin k → ℝ)) := volume.prod volume
    let T := Ioo 0 R ×ˢ box
    obtain ⟨e, he, hdepth, htrans⟩ := depth_coordinates p n hn
    have hR := hε.trans_le hεR
    have hpos {x} (hx : x ∈ H) : 0 < inner ℝ n (p - x) := by
      have h := hx.1
      change inner ℝ x n < inner ℝ p n at h
      rw [inner_sub_right, real_inner_comm p n, real_inner_comm x n]
      exact sub_pos.mpr h
    have hsub : e '' H ⊆ T := by
      rintro y ⟨x, hx, rfl⟩
      have hdist : ‖x - p‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hx.2
      refine ⟨⟨(hdepth x).symm ▸ hpos hx, ?_⟩, ?_⟩
      · rw [hdepth]
        apply lt_of_le_of_lt (real_inner_le_norm _ _) 
        simpa [hn, norm_sub_rev] using hdist
      · intro j _
        exact abs_lt.mp ((htrans x j).trans_lt hdist)
    have hbox : volume box = ENNReal.ofReal (R - -R) ^ k := by
      simp [box, volume_pi_pi, Real.volume_Ioo]
    obtain ⟨hg, hgint⟩ := depth_interval hε hεR
    have hT : IntegrableOn (fun y : ℝ × (Fin k → ℝ) => g y.1) T μ := by
      rw [IntegrableOn, ← Measure.prod_restrict]
      have hc : IntegrableOn (fun _ : Fin k → ℝ => (1 : ℝ)) box :=
        integrableOn_const (by rw [hbox]; finiteness)
      simpa using hg.mul_prod hc
    have hfun : EqOn (fun y => g (e y).1) f univ := fun x _ => by
      simp [g, f, hdepth]
    have hcomp : (fun y => g (e y).1) = f := funext fun x => hfun (mem_univ x)
    have hind := (he.integrableOn_image e.measurableEmbedding).1 (hT.mono_set hsub)
    change IntegrableOn (fun y => g (e y).1) H at hind
    rw [hcomp] at hind
    refine ⟨hind, ?_⟩
    change (∫ x in H, f x) ≤ _
    have hlog : 1 + Real.log (R / ε) ≤ B * Real.log (2 + R / ε) := by
      have hq : 0 < R / ε := div_pos hR hε
      have hab := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
        (show 2 ≤ 2 + R / ε by linarith)
      have h1 : 1 ≤ (Real.log 2)⁻¹ * Real.log (2 + R / ε) := by
        rw [← div_eq_inv_mul, le_div_iff₀ h₂, one_mul]
        exact hab
      dsimp [B]
      rw [add_mul, one_mul, add_comm 1]
      exact add_le_add (Real.log_le_log hq (by linarith)) h1
    calc
      _ = ∫ y in e '' H, g y.1 ∂μ := by
        rw [he.setIntegral_image_emb e.measurableEmbedding, ← hcomp]
      _ ≤ ∫ y in T, g y.1 ∂μ := by
        apply setIntegral_mono_set hT _ (Filter.Eventually.of_forall hsub)
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod
          (MeasurableSet.pi countable_univ fun _ _ => measurableSet_Ioo))] with y hy
        exact le_min zero_le_one (div_nonneg hε.le hy.1.1.le)
      _ = ε * (1 + Real.log (R / ε)) * (2 * R) ^ k := by
        have heq := setIntegral_prod_mul (μ := (volume : Measure ℝ))
          (ν := (volume : Measure (Fin k → ℝ))) g (fun _ => (1 : ℝ)) (Ioo 0 R) box
        simp only [mul_one] at heq
        rw [heq, hgint, integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ, measureReal_def, hbox,
          ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith)]
        ring
      _ ≤ 2 ^ k * B * R ^ (k + 1 - 1) * ε * Real.log (2 + R / ε) := by
        calc
          _ ≤ ε * (B * Real.log (2 + R / ε)) * (2 * R) ^ k := by gcongr
          _ = _ := by rw [Nat.add_sub_cancel, mul_pow]; ring

end BoundaryLayers
