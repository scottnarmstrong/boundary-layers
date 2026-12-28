/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SpacesSharp.WeakScale
public import BoundaryLayers.Proofs.Regularity.SpacesSharp.WeakTests
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Lp estimates for the rescaled tests. -/

public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

namespace BoundaryLayers.SpacesSharp

variable {D : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem tendsto_volume_scaled_ball {a h : Point D} {R : ℝ} (hD : 1 ≤ D) :
    Tendsto (fun r : ℝ => volume (ball (a + r • h) (r * R))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hpow : Tendsto (fun r : ℝ => r ^ D) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_pow (by omega : D ≠ 0)] using hr.pow D
  have htop : volume (ball (0 : Point D) R) ≠ ⊤ := measure_ball_lt_top.ne
  have he := ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto _).comp hpow) (Or.inr htop)
  simp only [ENNReal.ofReal_zero, zero_mul] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr
  rw [comp_apply, Measure.addHaar_ball_mul_of_pos _ _ hr, finrank_euclideanSpace_fin]

omit [CompleteSpace V] in
private theorem pair_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point D → E} {g : Point D → V} {s : Set (Point D)} {p B : ℝ}
    (hp : 1 ≤ p) (hB : 0 ≤ B) (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) (hb : ∀ y, ‖g y‖ ≤ B * ‖f y‖)
    (hs : MeasurableSet s) (hz : ∀ y ∉ s, g y = 0) :
    ‖∫ y, g y‖ₑ ≤ ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) (volume.restrict s) *
      volume s ^ (1 - 1 / p) := by
  have he : ∫ y, g y = ∫ y in s, g y := by
    rw [← integral_indicator hs]
    congr 1
    exact (indicator_eq_self.mpr (support_subset_iff'.mpr hz)).symm
  have hp' : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hnorm : eLpNorm g 1 (volume.restrict s) ≤
      ENNReal.ofReal B * eLpNorm f 1 (volume.restrict s) := by
    have h := eLpNorm_mono_real (p := 1) (μ := volume.restrict s) hg.restrict hb
    change eLpNorm g 1 (volume.restrict s) ≤ eLpNorm (B • fun x => ‖f x‖) 1 (volume.restrict s) at h
    rwa [eLpNorm_const_smul, eLpNorm_norm f hf.restrict, Real.enorm_eq_ofReal_abs, abs_of_nonneg hB] at h
  rw [he]
  calc
    _ ≤ ∫⁻ y in s, ‖g y‖ₑ := enorm_integral_le_lintegral_enorm _
    _ = eLpNorm g 1 (volume.restrict s) := (eLpNorm_one_eq_lintegral_enorm hg.restrict).symm
    _ ≤ _ := hnorm.trans (by
      rw [mul_assoc]
      gcongr
      simpa only [ENNReal.toReal_one, div_one, ENNReal.toReal_ofReal (zero_le_one.trans hp),
        Measure.restrict_apply_univ] using eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp' hf.restrict)

omit [CompleteSpace V] in
theorem weak_blowup_pair_bound {k : ℕ} {F : Point D → V} {G : Point D → Point D [×k]→L[ℝ] V}
    (hG : WeakDeriv k F G) {φ : Point D → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (v : Fin k → Point D) (x : Point D) {p θ : ℝ} (hp : 1 ≤ p)
    (hk : (k : ℝ) + θ = 1 + D / p) :
    ∃ R > 0, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (h : Point D) (r : ℝ), 0 < r →
      ‖∫ z, iteratedFDeriv ℝ k φ z v • (blowup F x r (z + h) - blowup F x r z)‖ₑ ≤
        C * ENNReal.ofReal (r ^ (-θ)) *
          eLpNorm (fun y => G (y + r • h) - G y) (ENNReal.ofReal p) (volume.restrict (ball x (r * R))) := by
  obtain ⟨R, hR, hRs⟩ := hc.isCompact.isBounded.subset_ball_lt 0 (0 : Point D)
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hφ.continuous
  let C := ENNReal.ofReal (|M| * ∏ i, ‖v i‖) * volume (ball (0 : Point D) R) ^ (1 - 1 / p)
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hpow : 0 ≤ 1 - 1 / p := sub_nonneg.mpr ((div_le_iff₀ hp0).mpr (by simpa using hp))
  refine ⟨R, hR, C, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_lt_top_of_nonneg hpow measure_ball_lt_top.ne).ne, ?_⟩
  intro h r hr
  let f (y : Point D) := G (y + r • h) - G y
  let g (y : Point D) := scaledTest φ x r y • f y v
  have hf : AEStronglyMeasurable f volume :=
    (hG.2.1.aestronglyMeasurable.comp_measurePreserving (measurePreserving_add_right volume _)).sub
      hG.2.1.aestronglyMeasurable
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Point D) V v
  have hc' : Continuous (scaledTest φ x r) := by
    have := hφ.continuous
    unfold scaledTest
    fun_prop
  have hg : AEStronglyMeasurable g volume :=
    hc'.aestronglyMeasurable.smul (ev.continuous.comp_aestronglyMeasurable hf)
  have hb (y : Point D) : ‖g y‖ ≤ (|M| * ∏ i, ‖v i‖) * ‖f y‖ := by
    dsimp only [g]
    rw [norm_smul, mul_right_comm |M|, mul_assoc]
    exact mul_le_mul ((hM _).trans (le_abs_self _)) (ContinuousMultilinearMap.le_opNorm _ _)
      (norm_nonneg _) (abs_nonneg _)
  have hz (y : Point D) (hy : y ∉ ball x (r * R)) : g y = 0 := by
    have hx : r⁻¹ • (y - x) ∉ tsupport φ := by
      intro hm
      have hh := hRs hm
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
        inv_mul_eq_div] at hh
      exact hy (mem_ball_iff_norm.mpr (by simpa only [mul_comm r R] using (div_lt_iff₀ hr).mp hh))
    simp [g, scaledTest, image_eq_zero_of_notMem_tsupport hx]
  have hpB := pair_bound hp (by positivity : 0 ≤ |M| * ∏ i, ‖v i‖) hf hg hb measurableSet_ball hz
  rw [weak_blowup_pair_diff hG hφ hc v x h hr, enorm_smul]
  apply (mul_le_mul_right hpB _).trans_eq
  rw [Measure.addHaar_ball_mul_of_pos _ _ hr, finrank_euclideanSpace_fin,
    ENNReal.mul_rpow_of_nonneg _ _ hpow]
  simp only [← Real.rpow_natCast r D, ← Real.rpow_natCast r k]
  rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr (D : ℝ))]
  have hfac : ‖(-1 : ℝ) ^ k * r⁻¹ * (r ^ (D : ℝ))⁻¹ * r ^ (k : ℝ)‖ₑ *
      ENNReal.ofReal ((r ^ (D : ℝ)) ^ (1 - 1 / p)) = ENNReal.ofReal (r ^ (-θ)) := by
    rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (inv_nonneg.mpr hr.le), abs_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hr.le _)),
      abs_of_pos (Real.rpow_pos_of_pos hr (k : ℝ)), ← ENNReal.ofReal_mul (by positivity),
      ← Real.rpow_neg hr.le (D : ℝ), ← Real.rpow_neg_one r, ← Real.rpow_add hr, ← Real.rpow_add hr,
      ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
    congr 2
    rw [mul_sub, mul_one, mul_one_div]
    linarith
  rw [← hfac]
  dsimp only [C]
  ac_rfl

omit [CompleteSpace V] in
theorem weak_test_uniform {F T : Point D → V} {x : Point D} {M : ℝ}
    (hLip : ∀ y z, ‖F y - F z‖ ≤ M * ‖y - z‖)
    (hT : ∀ z, Tendsto (fun r => blowup F x r z) (𝓝[>] (0 : ℝ)) (𝓝 (T z)))
    {k : ℕ} {φ : Point D → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (v : Fin k → Point D)
    (h₀ : Point D) (hn : (∫ z, iteratedFDeriv ℝ k φ z v • (T (z + h₀) - T z)) ≠ 0) :
    ∃ ε > (0 : ℝ≥0∞), ∃ δ > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ h ∈ ball h₀ δ,
      ε ≤ ‖∫ z, iteratedFDeriv ℝ k φ z v • (blowup F x r (z + h) - blowup F x r z)‖ₑ := by
  let ψ (z : Point D) := iteratedFDeriv ℝ k φ z v
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Point D) ℝ v
  have hψ : Continuous ψ := ev.continuous.comp (hφ.continuous_iteratedFDeriv (by simp))
  have hψc : HasCompactSupport ψ := (hc.iteratedFDeriv k).comp_left (map_zero ev)
  let l := 𝓝[>] (0 : ℝ) ×ˢ 𝓝 h₀
  have hpos : ∀ᶠ a : ℝ × Point D in l, 0 < a.1 :=
    tendsto_fst.eventually (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
  have hnh : ∀ᶠ a : ℝ × Point D in l, ‖a.2 - h₀‖ < 1 :=
    tendsto_snd.eventually (show ∀ᶠ h in 𝓝 h₀, ‖h - h₀‖ < 1 from
      (Metric.eventually_nhds_iff_ball.mpr ⟨1, one_pos, fun y hy => by
        simpa only [mem_ball, dist_eq_norm] using hy⟩))
  let f (a : ℝ × Point D) (z : Point D) := ψ z • (blowup F x a.1 (z + a.2) - blowup F x a.1 z)
  let I := ∫ z, ψ z • (T (z + h₀) - T z)
  have hI : 0 < ‖I‖ := norm_pos_iff.mpr hn
  have hlim : Tendsto (fun a => ∫ z, f a z) l (𝓝 I) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z => ‖ψ z‖ * (|M| * (‖h₀‖ + 1))) ?_ ?_
      ((hψ.integrable_of_hasCompactSupport hψc).norm.mul_const _) ?_
    · have hF : Continuous F :=
        (LipschitzWith.of_dist_le' (K := M) fun y z => by simpa [dist_eq_norm] using hLip y z).continuous
      exact Eventually.of_forall fun a => (show Continuous (f a) by unfold f blowup; fun_prop).aestronglyMeasurable
    · filter_upwards [hpos, hnh] with a hr hh
      apply Eventually.of_forall
      intro z
      have ha : ‖a.2‖ ≤ ‖h₀‖ + 1 := by
        have hn := norm_add_le (a.2 - h₀) h₀
        rw [sub_add_cancel] at hn
        linarith
      rw [show f a z = ψ z • (blowup F x a.1 (z + a.2) - blowup F x a.1 z) from rfl, norm_smul]
      gcongr
      refine (blowup_lipschitz hLip x hr _ _).trans ?_
      rw [add_sub_cancel_left]
      exact (mul_le_mul_of_nonneg_right (le_abs_self M) (norm_nonneg _)).trans (by gcongr)
    · apply Eventually.of_forall
      intro z
      have hn₀ : Tendsto (fun a : ℝ × Point D => blowup F x a.1 z) l (𝓝 (T z)) :=
        (hT z).comp tendsto_fst
      have hn₁ : Tendsto (fun a : ℝ × Point D => blowup F x a.1 (z + h₀)) l (𝓝 (T (z + h₀))) :=
        (hT (z + h₀)).comp tendsto_fst
      have hvar : Tendsto (fun a : ℝ × Point D => blowup F x a.1 (z + a.2)) l (𝓝 (T (z + h₀))) := by
        rw [Metric.tendsto_nhds] at hn₁ ⊢
        intro ε hε
        have hv : Tendsto (fun a : ℝ × Point D => |M| * ‖a.2 - h₀‖) l (𝓝 0) := by
          have hs : Tendsto (Prod.snd : ℝ × Point D → Point D) l (𝓝 h₀) := tendsto_snd
          simpa using (hs.sub (tendsto_const_nhds (x := h₀))).norm.const_mul |M|
        filter_upwards [hpos, hn₁ (ε / 2) (by positivity), hv.eventually_lt_const (half_pos hε)]
          with a hr ha hb
        apply (dist_triangle _ (blowup F x a.1 (z + h₀)) _).trans_lt
        refine add_lt_add (?_ : dist _ _ < ε / 2) ha |>.trans_le (by linarith)
        rw [dist_eq_norm]
        apply (blowup_lipschitz hLip x hr _ _).trans_lt
        rw [add_sub_add_left_eq_sub]
        exact (mul_le_mul_of_nonneg_right (le_abs_self M) (norm_nonneg _)).trans_lt hb
      exact (hvar.sub hn₀).const_smul _
  have hev : ∀ᶠ a in l, ‖I‖ / 2 < ‖∫ z, f a z‖ :=
    hlim.norm.eventually_const_lt (by linarith)
  obtain ⟨pr, hpr, ph, hph, hprod⟩ := eventually_prod_iff.mp hev
  obtain ⟨δ, hδ, hδh⟩ := Metric.eventually_nhds_iff_ball.mp hph
  refine ⟨ENNReal.ofReal (‖I‖ / 2), ENNReal.ofReal_pos.mpr (half_pos hI), δ, hδ, ?_⟩
  filter_upwards [hpr] with r hr h hh
  have hh' := hprod hr (hδh h hh)
  exact (ENNReal.ofReal_le_ofReal hh'.le).trans_eq (ofReal_norm _)

end BoundaryLayers.SpacesSharp
