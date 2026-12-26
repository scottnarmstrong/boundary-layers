/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Bdry.Correctors
import BoundaryLayers.Proofs.Found.UnitBallWitnessAndSupportingCaps.Main
import BoundaryLayers.Proofs.Found.InwardCollarAndStripGeometry.StripVolume

/-! Half-power cap averages for the boundary comparison in SZ16 L2158–2161
and L2202–2213. -/

open MeasureTheory Set
open scoped ContDiff ENNReal

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem cap_measurable (Ω : Domain d) (q : Point d) (ε : ℝ) :
    MeasurableSet (Ω.interior ∩ Metric.ball q ε) := by
  obtain ⟨g, hg, heq, _⟩ := Ω.definingFunction
  exact (heq ▸ isOpen_lt hg.continuous continuous_const).measurableSet.inter
    Metric.isOpen_ball.measurableSet

/-- The inverse half-power of depth has a bounded normalized integral on
each microscopic cap. SZ16 L2158–2161 and PROOF §4.2. -/
public theorem comparisonCapDepth (Ω : Domain d) (hd : 2 ≤ d) :
    ∃ D > 0, ∀ q ∈ boundary Ω, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      let K := Ω.interior ∩ Metric.ball q ε
      let g := fun x => Real.sqrt (ε / bdryDepth Ω x)
      volume K ≠ ⊤ ∧ Integrable g (volume.restrict K) ∧
        (volume K).toReal⁻¹ * (∫ x in K, g x) ≤ D := by
  classical
  obtain ⟨ρ, hρ, W, hW, hstrip⟩ := LocalCollarVolume.proof Ω hd
  obtain ⟨c, hc, V, hV, hcap⟩ := DomainCapVolume.proof Ω hd
  have hclass : InDomainClass Ω Ω.interior Ω.normal :=
    Or.inl ⟨1, le_rfl, 0, by simp [dilatedDomain], by simp [EqOn]⟩
  let L := W + V / ρ
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨(V + 4 * L) / c, by positivity, ?_⟩
  intro q hq ε hε hε1
  let K := Ω.interior ∩ Metric.ball q ε
  let g := fun x => Real.sqrt (ε / bdryDepth Ω x)
  let F := fun x => ENNReal.ofReal (g x)
  have hK := cap_measurable Ω q ε
  have hboundary : (boundary Ω).Nonempty := ⟨q, hq⟩
  have hdepth : Continuous (bdryDepth Ω) := Metric.continuous_infDist_pt _
  have hg : Measurable g := Real.continuous_sqrt.measurable.comp
    (measurable_const.div hdepth.measurable)
  have hpos (x : Point d) (hx : x ∈ K) : 0 < bdryDepth Ω x := by
    apply (isClosed_frontier.notMem_iff_infDist_pos hboundary).1
    obtain ⟨l, hl, heq, _⟩ := Ω.definingFunction
    have hopen : IsOpen Ω.interior := heq ▸ isOpen_lt hl.continuous continuous_const
    intro h
    exact h.2 (hopen.interior_eq.symm ▸ hx.1)
  obtain ⟨hmin, hmax⟩ := hcap Ω.interior Ω.normal hclass q (frontier_subset_closure hq)
    ε hε (Or.inl (by linarith))
  have hfin : volume K ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmax
  have hlow : c * ε ^ d ≤ (volume K).toReal := by
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ c * ε ^ d)] using
      ENNReal.toReal_mono hfin hmin
  have hvolume : 0 < (volume K).toReal := lt_of_lt_of_le (by positivity) hlow
  have hsmall (a : ℝ) (ha : 0 < a) (haε : a ≤ ε) :
      volume (K ∩ {x | bdryDepth Ω x < a}) ≤ ENNReal.ofReal (L * a * ε ^ (d - 1)) := by
    by_cases har : a ≤ ρ
    · have hsub : K ∩ {x | bdryDepth Ω x < a} ⊆
          boundaryStrip Ω.interior a ∩ Metric.ball q ε := by
        intro x hx
        refine ⟨⟨hx.1.1, ?_⟩, hx.1.2⟩
        change Metric.infEDist x (boundary Ω) < ENNReal.ofReal a
        rw [← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hboundary)]
        exact (ENNReal.ofReal_lt_ofReal_iff ha).2 hx.2
      exact (measure_mono hsub).trans ((hstrip Ω.interior Ω.normal hclass q a ε ha haε har).trans
        (ENNReal.ofReal_le_ofReal (by gcongr; exact le_add_of_nonneg_right (by positivity))))
    · refine (measure_mono inter_subset_left).trans (hmax.trans (ENNReal.ofReal_le_ofReal ?_))
      have hVε : V * ε ≤ L * a := calc
        _ ≤ V := mul_le_of_le_one_right hV.le hε1
        _ = (V / ρ) * ρ := by field_simp
        _ ≤ (V / ρ) * a := mul_le_mul_of_nonneg_left (lt_of_not_ge har).le (by positivity)
        _ ≤ L * a := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hW.le) ha.le
      have hp : ε ^ d = ε ^ (d - 1) * ε := by
        nth_rw 1 [show d = d - 1 + 1 by omega]
        rw [pow_succ]
      rw [hp, mul_comm (ε ^ (d - 1)), ← mul_assoc]
      gcongr
  let Deep := K ∩ {x | g x ≤ 1}
  let Band (j : ℕ) := K ∩ {x | (2 : ℝ) ^ j < g x ∧ g x ≤ (2 : ℝ) ^ (j + 1)}
  have hcover : K ⊆ Deep ∪ ⋃ j, Band j := by
    intro x hx
    by_cases hxg : g x ≤ 1
    · exact Or.inl ⟨hx, hxg⟩
    · have hex : ∃ j : ℕ, g x ≤ (2 : ℝ) ^ j := by
        obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (g x) (by norm_num : (1 : ℝ) < 2)
        exact ⟨j, hj.le⟩
      refine Or.inr (mem_iUnion.mpr ?_)
      cases hj : Nat.find hex with
      | zero => exact (hxg (by simpa [hj] using Nat.find_spec hex)).elim
      | succ j =>
        exact ⟨j, hx, lt_of_not_ge (Nat.find_min hex (by omega)),
          by simpa [hj, Nat.succ_eq_add_one] using Nat.find_spec hex⟩
  have hdeep : (∫⁻ x in Deep, F x) ≤ ENNReal.ofReal (V * ε ^ d) := calc
    _ ≤ ∫⁻ _ in Deep, 1 := by
      apply setLIntegral_mono' (hK.inter (measurableSet_le hg measurable_const))
      intro x hx
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hx.2
    _ = volume Deep := by simp
    _ ≤ _ := (measure_mono inter_subset_left).trans hmax
  have hband (j : ℕ) : (∫⁻ x in Band j, F x) ≤
      ENNReal.ofReal (2 * L * ε ^ d) * (2⁻¹ : ℝ≥0∞) ^ j := by
    let a := ε / (2 : ℝ) ^ (2 * j)
    have ha : 0 < a := by dsimp [a]; positivity
    have haε : a ≤ ε :=
      div_le_self hε.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    have hsub : Band j ⊆ K ∩ {x | bdryDepth Ω x < a} := by
      intro x hx
      refine ⟨hx.1, (lt_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ (2 * j))).2 ?_⟩
      have hs := (pow_lt_pow_left₀ hx.2.1 (by positivity) (by decide : 2 ≠ 0))
      rw [show (g x) ^ 2 = ε / bdryDepth Ω x from Real.sq_sqrt (div_nonneg hε.le (hpos x hx.1).le),
        ← pow_mul, Nat.mul_comm j 2] at hs
      simpa [mul_comm] using (lt_div_iff₀ (hpos x hx.1)).1 hs
    have hmeas : MeasurableSet (Band j) :=
      hK.inter ((measurableSet_lt measurable_const hg).inter (measurableSet_le hg measurable_const))
    calc
      _ ≤ ∫⁻ _ in Band j, ENNReal.ofReal ((2 : ℝ) ^ (j + 1)) :=
        setLIntegral_mono' hmeas fun _ hx => ENNReal.ofReal_le_ofReal hx.2.2
      _ = ENNReal.ofReal ((2 : ℝ) ^ (j + 1)) * volume (Band j) := by simp
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (j + 1)) * ENNReal.ofReal (L * a * ε ^ (d - 1)) :=
        by gcongr; exact (measure_mono hsub).trans (hsmall a ha haε)
      _ = _ := by
        have ht : (2⁻¹ : ℝ≥0∞) ^ j = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ j) := by
          rw [ENNReal.ofReal_pow (by norm_num : 0 ≤ (2 : ℝ)⁻¹),
            ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2 : ℝ))]
          norm_num
        rw [ht, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hp : ε ^ d = ε ^ (d - 1) * ε := by
          nth_rw 1 [show d = d - 1 + 1 by omega]
          rw [pow_succ]
        dsimp [a]
        rw [hp, pow_succ (2 : ℝ), pow_mul, pow_succ (2 : ℝ) 1, inv_pow]
        field_simp
        rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have hF : (∫⁻ x in K, F x) ≤ ENNReal.ofReal ((V + 4 * L) * ε ^ d) := calc
    _ ≤ ∫⁻ x in Deep ∪ ⋃ j, Band j, F x := lintegral_mono_set hcover
    _ ≤ (∫⁻ x in Deep, F x) + ∫⁻ x in ⋃ j, Band j, F x := lintegral_union_le ..
    _ ≤ ENNReal.ofReal (V * ε ^ d) + ∑' j, ENNReal.ofReal (2 * L * ε ^ d) * (2⁻¹ : ℝ≥0∞) ^ j :=
      add_le_add hdeep ((lintegral_iUnion_le Band F).trans (ENNReal.tsum_le_tsum hband))
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two,
        ← show ENNReal.ofReal 2 = 2 by norm_num, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
  have hnonneg : 0 ≤ᵐ[volume.restrict K] g := ae_of_all _ fun _ => Real.sqrt_nonneg _
  have hi : Integrable g (volume.restrict K) :=
    (lintegral_ofReal_ne_top_iff_integrable hg.aestronglyMeasurable hnonneg).1
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hF)
  refine ⟨hfin, hi, ?_⟩
  have hintegral : (∫ x in K, g x) ≤ (V + 4 * L) * ε ^ d := by
    rw [integral_eq_lintegral_of_nonneg_ae hnonneg hi.aestronglyMeasurable]
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ (V + 4 * L) * ε ^ d)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hF
  change (volume K).toReal⁻¹ * (∫ x in K, g x) ≤ _
  rw [← div_eq_inv_mul]
  apply (div_le_iff₀ hvolume).2
  calc
    _ ≤ (V + 4 * L) * ε ^ d := hintegral
    _ = ((V + 4 * L) / c) * (c * ε ^ d) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)

/-- Integrate the half-power of the interior bound before estimating the
boundary gradient. SZ16 L2158–2161 and L2202–2213. -/
public theorem comparisonCapAverage (Ω : Domain d) (q : Point d) (ε r B D : ℝ)
    (u : Field d m) (hε : 0 < ε) (hr : 0 ≤ r) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hfin : volume (Ω.interior ∩ Metric.ball q ε) ≠ ⊤) :
    let K := Ω.interior ∩ Metric.ball q ε
    let f := fun x => Real.sqrt ‖gradVec u x‖
    let g := fun x => Real.sqrt (ε / bdryDepth Ω x)
    Integrable f (volume.restrict K) → Integrable g (volume.restrict K) →
    (volume K).toReal⁻¹ * (∫ x in K, g x) ≤ D →
    (∀ x ∈ K, 0 < bdryDepth Ω x ∧ ‖gradVec u x‖ ≤ B + r ^ 2 / bdryDepth Ω x) →
    ((volume K).toReal⁻¹ * ∫ x in K, f x) ^ 2 ≤ 2 * (B + D ^ 2 * (r ^ 2 / ε)) := by
  classical
  dsimp only
  let K := Ω.interior ∩ Metric.ball q ε
  let f := fun x => Real.sqrt ‖gradVec u x‖
  let g := fun x => Real.sqrt (ε / bdryDepth Ω x)
  change Integrable f (volume.restrict K) → Integrable g (volume.restrict K) → _
  intro hf hg havg hpoint
  let v := (volume K).toReal
  let b := r / Real.sqrt ε
  have hv : 0 ≤ v := ENNReal.toReal_nonneg
  have hb : 0 ≤ b := div_nonneg hr (Real.sqrt_nonneg _)
  let : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 hfin⟩
  have hmajor (x : Point d) (hx : x ∈ K) : f x ≤ Real.sqrt B + b * g x := by
    obtain ⟨hdepth, hestimate⟩ := hpoint x hx
    dsimp [f, b, g]
    calc
      _ ≤ Real.sqrt (B + r ^ 2 / bdryDepth Ω x) := Real.sqrt_le_sqrt hestimate
      _ ≤ Real.sqrt B + Real.sqrt (r ^ 2 / bdryDepth Ω x) := by
        apply Real.sqrt_le_iff.mpr
        constructor
        · positivity
        · nlinarith only [Real.sq_sqrt hB,
            Real.sq_sqrt (show 0 ≤ r ^ 2 / bdryDepth Ω x by positivity),
            mul_nonneg (Real.sqrt_nonneg B) (Real.sqrt_nonneg (r ^ 2 / bdryDepth Ω x))]
      _ = _ := by
        rw [Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr, Real.sqrt_div hε.le]
        field_simp [ne_of_gt (Real.sqrt_pos.2 hε), ne_of_gt (Real.sqrt_pos.2 hdepth)]
  have hI : (∫ x in K, f x) ≤ Real.sqrt B * v + b * (∫ x in K, g x) := by
    have hu := integral_mono_ae hf ((integrable_const (Real.sqrt B)).add (hg.const_mul b))
      ((ae_restrict_mem (cap_measurable Ω q ε)).mono hmajor)
    simp only [Pi.add_apply] at hu
    rw [integral_add (integrable_const (Real.sqrt B)) (hg.const_mul b),
      integral_const_mul, integral_const, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul] at hu
    simpa only [v, mul_comm (Real.sqrt B) (volume K).toReal] using hu
  have hbound : v⁻¹ * (∫ x in K, f x) ≤ Real.sqrt B + b * D := by
    by_cases hv0 : v = 0
    · simp [hv0, add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hb hD)]
    calc
      _ ≤ v⁻¹ * (Real.sqrt B * v + b * ∫ x in K, g x) :=
        mul_le_mul_of_nonneg_left hI (inv_nonneg.2 hv)
      _ = Real.sqrt B + b * (v⁻¹ * ∫ x in K, g x) := by
        rw [mul_add]
        congr 1
        · field_simp
        · ring
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left havg hb) _
  have hnonneg : 0 ≤ v⁻¹ * (∫ x in K, f x) :=
    mul_nonneg (inv_nonneg.2 hv) (integral_nonneg fun _ => Real.sqrt_nonneg _)
  have hb2 : b ^ 2 = r ^ 2 / ε := by rw [div_pow, Real.sq_sqrt hε.le]
  change (v⁻¹ * ∫ x in K, f x) ^ 2 ≤ _
  calc
    _ ≤ (Real.sqrt B + b * D) ^ 2 := pow_le_pow_left₀ hnonneg hbound 2
    _ ≤ 2 * ((Real.sqrt B) ^ 2 + (b * D) ^ 2) := by
      nlinarith only [sq_nonneg (Real.sqrt B - b * D)]
    _ = _ := by rw [Real.sq_sqrt hB, mul_pow, hb2, mul_comm (r ^ 2 / ε)]

end BoundaryLayers
