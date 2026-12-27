/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Main.Expansion
import BoundaryLayers.Proofs.Expansion.DomainGeometry.Strip
import BoundaryLayers.Proofs.Expansion.Collar.CollarFacts
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! All `L^r` norms of the error. Expansion paper, Section 9, proof of Corollary 1.2. -/

open MeasureTheory Set Filter Metric
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.ExpMain

variable {d m : ℕ}

private theorem lintegral_Ioo_ofReal_le {a b c : ℝ} (hab : a ≤ b) {φ ψ : ℝ → ℝ} {S : ℝ → ENNReal}
    (hS : ∀ t ∈ Ioc a b, S t ≤ ENNReal.ofReal (φ t)) (hφψ : ∀ t ∈ Ioc a b, φ t = ψ t)
    (hψ : ∀ t ∈ Ioc a b, 0 ≤ ψ t) (hint : IntervalIntegrable ψ volume a b)
    (hval : ∫ t in a..b, ψ t = c) : ∫⁻ t in Ioc a b, S t ≤ ENNReal.ofReal c := by
  have h1 : ∫⁻ t in Ioc a b, S t ≤ ∫⁻ t in Ioc a b, ENNReal.ofReal (ψ t) := by
    refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
    rw [← hφψ t ht]
    exact hS t ht
  refine h1.trans_eq ?_
  rw [← hval, intervalIntegral.integral_of_le hab, ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hint)]
  exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hψ)

/-- The layer cake computation for a function `h ≤ 1` whose level sets have measure at most `min V (K ε (1/t-1))`. -/
private theorem moment_bounds {X : Type*} [MeasurableSpace X] (μ : Measure X) {h : X → ℝ}
    (hm : Measurable h) (h0 : ∀ x, 0 ≤ h x) (h1 : ∀ x, h x ≤ 1) {V K ε : ℝ} (hV : 0 ≤ V)
    (hK : 0 ≤ K) (hε : 0 < ε) (hε1 : ε < 1) (huniv : μ univ ≤ ENNReal.ofReal V)
    (hlevel : ∀ t ∈ Ioo (0 : ℝ) 1, μ {x | t < h x} ≤ ENNReal.ofReal (K * ε * (t⁻¹ - 1))) :
    (∫⁻ x, ENNReal.ofReal (h x) ∂μ) ≤ ENNReal.ofReal (ε * (V + K * Real.log ε⁻¹)) ∧
      ∀ p : ℝ, 1 < p → (∫⁻ x, ENNReal.ofReal (h x ^ p) ∂μ) ≤ ENNReal.ofReal (K * ε / (p - 1)) := by
  have hzero : ∀ t : ℝ, 1 ≤ t → μ {x | t < h x} = 0 := by
    intro t ht
    have : {x | t < h x} = ∅ := by
      ext x
      simpa using (h1 x).trans ht
    rw [this, measure_empty]
  have hcake : ∀ p : ℝ, 0 < p → (∫⁻ x, ENNReal.ofReal (h x ^ p) ∂μ) =
      ENNReal.ofReal p * ∫⁻ t in Ioc (0 : ℝ) 1, μ {x | t < h x} * ENNReal.ofReal (t ^ (p - 1)) := by
    intro p hp
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ (Eventually.of_forall h0) hm.aemeasurable hp]
    congr 1
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ), lintegral_union measurableSet_Ioi
      (Ioc_disjoint_Ioi le_rfl)]
    have : ∫⁻ t in Ioi (1 : ℝ), μ {x | t < h x} * ENNReal.ofReal (t ^ (p - 1)) = 0 := by
      refine setLIntegral_eq_zero measurableSet_Ioi fun t ht => ?_
      rw [hzero t (le_of_lt ht), zero_mul, Pi.zero_apply]
    rw [this, add_zero]
  have hlev : ∀ t ∈ Ioc (0 : ℝ) 1, μ {x | t < h x} ≤ ENNReal.ofReal (K * ε * (t⁻¹ - 1)) := by
    intro t ht
    rcases ht.2.lt_or_eq with h2 | h2
    · exact hlevel t ⟨ht.1, h2⟩
    · rw [hzero t h2.ge]
      exact zero_le
  constructor
  · have hc := hcake 1 one_pos
    simp only [Real.rpow_one, sub_self, Real.rpow_zero, ENNReal.ofReal_one, mul_one, one_mul] at hc
    rw [hc, ← Ioc_union_Ioc_eq_Ioc hε.le hε1.le, lintegral_union measurableSet_Ioc
      (Ioc_disjoint_Ioc_of_le le_rfl)]
    have hA : ∫⁻ t in Ioc 0 ε, μ {x | t < h x} ≤ ENNReal.ofReal (ε * V) := by
      refine lintegral_Ioo_ofReal_le hε.le (φ := fun _ => V) (ψ := fun _ => V)
        (fun t _ => (measure_mono (subset_univ _)).trans huniv) (fun _ _ => rfl) (fun _ _ => hV)
        intervalIntegrable_const ?_
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hB : ∫⁻ t in Ioc ε 1, μ {x | t < h x} ≤ ENNReal.ofReal (K * ε * Real.log ε⁻¹) := by
      have hne : (0 : ℝ) ∉ uIcc ε 1 := by
        rw [uIcc_of_le hε1.le]
        exact fun h => (hε.trans_le h.1).false
      refine lintegral_Ioo_ofReal_le hε1.le (φ := fun t => K * ε * t⁻¹)
        (ψ := fun t => K * ε * t⁻¹) (fun t ht => ?_) (fun _ _ => rfl) (fun t ht => ?_) ?_ ?_
      · refine (hlev t ⟨hε.trans ht.1, ht.2⟩).trans (ENNReal.ofReal_le_ofReal ?_)
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      · have : 0 < t := hε.trans ht.1
        positivity
      · exact (intervalIntegral.intervalIntegrable_inv (fun t ht h => hne (h ▸ ht))
          continuousOn_id).const_mul _
      · rw [intervalIntegral.integral_const_mul, integral_inv hne, one_div]
    refine (add_le_add hA hB).trans_eq ?_
    have hlog : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg ((one_le_inv₀ hε).2 hε1.le)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  · intro p hp
    rw [hcake p (by linarith)]
    have hp1 : (-1 : ℝ) < p - 2 := by linarith
    have hp2 : (-1 : ℝ) < p - 1 := by linarith
    have hi1 : IntervalIntegrable (fun t : ℝ => t ^ (p - 2)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' hp1
    have hi2 : IntervalIntegrable (fun t : ℝ => t ^ (p - 1)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' hp2
    have hI : ∫⁻ t in Ioc (0 : ℝ) 1, μ {x | t < h x} * ENNReal.ofReal (t ^ (p - 1)) ≤
        ENNReal.ofReal (K * ε * (1 / (p - 1) - 1 / p)) := by
      refine lintegral_Ioo_ofReal_le zero_le_one (φ := fun t => K * ε * (t⁻¹ - 1) * t ^ (p - 1))
        (ψ := fun t => K * ε * (t ^ (p - 2) - t ^ (p - 1))) (fun t ht => ?_) (fun t ht => ?_)
        (fun t ht => ?_) ((hi1.sub hi2).const_mul _) ?_
      · have : 1 ≤ t⁻¹ := (one_le_inv₀ ht.1).2 ht.2
        rw [ENNReal.ofReal_mul (mul_nonneg (by positivity) (sub_nonneg.2 this))]
        exact mul_le_mul_left (hlev t ht) _
      · have e : t ^ (p - 2) = t⁻¹ * t ^ (p - 1) := by
          rw [show p - 2 = -1 + (p - 1) by ring, Real.rpow_add ht.1, Real.rpow_neg_one]
        rw [e]
        ring
      · have : t ^ (p - 1) ≤ t ^ (p - 2) :=
          Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith)
        exact mul_nonneg (by positivity) (sub_nonneg.2 this)
      · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi1 hi2,
          integral_rpow (Or.inl hp1), integral_rpow (Or.inl hp2),
          show p - 2 + 1 = p - 1 by ring, show p - 1 + 1 = p by ring, Real.one_rpow,
          Real.one_rpow, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), sub_zero]
    refine (mul_le_mul_right hI _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by linarith)]
    congr 1
    have : p - 1 ≠ 0 := by linarith
    have : p ≠ 0 := by linarith
    field_simp
    ring

/-- The weight `ε / (ε + dist)` in `L^r`, with a constant independent of `r`. -/
public theorem weight_norm (Ω : SmoothDomain d) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ r : ℝ≥0∞, 1 ≤ r →
      eLpNorm (fun x => ε / (ε + Ω.dist x)) r (volume.restrict Ω.interior) ≤
        ENNReal.ofReal (C * loss ε r * ε ^ r.toReal⁻¹) := by
  obtain ⟨CS, hCS, hstrip⟩ := Expansion.StripVolume.proof Ω hd
  obtain ⟨R, hR0, hR⟩ := Ω.bounded.subset_ball_lt 0 0
  obtain ⟨K, hKdef⟩ : ∃ K, K = CS * R ^ (d - 1) := ⟨_, rfl⟩
  have hK : 0 ≤ K := by rw [hKdef]; positivity
  have hfin : volume Ω.interior ≠ ⊤ := Ω.bounded.measure_lt_top.ne
  obtain ⟨V, hVdef⟩ : ∃ V, V = (volume Ω.interior).toReal := ⟨_, rfl⟩
  have hV : 0 ≤ V := hVdef ▸ ENNReal.toReal_nonneg
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = max 1 (max V K) := ⟨_, rfl⟩
  have hC1 : 1 ≤ C₀ := hC₀ ▸ le_max_left _ _
  have hVC : V ≤ C₀ := hC₀ ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hKC : K ≤ C₀ := hC₀ ▸ (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C₀, by linarith, fun ε hε r hr => ?_⟩
  have hε0 := hε.1
  obtain ⟨h, hh⟩ : ∃ h : Point d → ℝ, h = fun x => ε / (ε + Ω.dist x) := ⟨_, rfl⟩
  rw [← hh]
  have hden : ∀ x, 0 < ε + Ω.dist x := fun x => add_pos_of_pos_of_nonneg hε0 infDist_nonneg
  have hcont : Continuous h := hh ▸ continuous_const.div
    (continuous_const.add (continuous_infDist_pt _)) fun x => (hden x).ne'
  have h0 : ∀ x, 0 ≤ h x := fun x => hh ▸ div_nonneg hε0.le (hden x).le
  have h1 : ∀ x, h x ≤ 1 := fun x => by
    rw [hh]
    exact (div_le_one (hden x)).2 (le_add_of_nonneg_right infDist_nonneg)
  have hlog : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg ((one_le_inv₀ hε0).2 hε.2.le)
  by_cases htop : r = ⊤
  · rw [htop]
    have hb := eLpNorm_le_of_ae_bound (p := ⊤) (μ := volume.restrict Ω.interior) (f := h) (C := 1)
      hcont.aestronglyMeasurable (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (h0 x)]
        exact h1 x)
    simp only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, ENNReal.ofReal_one, mul_one] at hb
    refine hb.trans ?_
    simpa [loss] using hC1
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have hp1 : 1 ≤ r.toReal := by
    have := ENNReal.toReal_mono htop hr
    simpa using this
  have hp0 : 0 < r.toReal := by linarith
  have huniv : (volume.restrict Ω.interior) univ ≤ ENNReal.ofReal V := by
    rw [Measure.restrict_apply_univ, hVdef, ENNReal.ofReal_toReal hfin]
  have hlevel : ∀ t ∈ Ioo (0 : ℝ) 1, (volume.restrict Ω.interior) {x | t < h x} ≤
      ENNReal.ofReal (K * ε * (t⁻¹ - 1)) := by
    intro t ht
    have h2 : 0 < t⁻¹ - 1 := sub_pos.2 ((one_lt_inv₀ ht.1).2 ht.2)
    rw [Measure.restrict_apply (measurableSet_lt measurable_const hcont.measurable)]
    have hsub : {x | t < h x} ∩ Ω.interior ⊆
        {y ∈ Ω.interior ∩ ball 0 R | Ω.dist y < ε * (t⁻¹ - 1)} := by
      intro x hx
      refine ⟨⟨hx.2, hR hx.2⟩, ?_⟩
      have h3 : t < ε / (ε + Ω.dist x) := by
        have := hx.1
        rwa [hh] at this
      rw [lt_div_iff₀ (hden x)] at h3
      have h4 : ε + Ω.dist x < ε / t := by
        rw [lt_div_iff₀ ht.1, mul_comm]
        exact h3
      rw [mul_sub, mul_one, ← div_eq_mul_inv]
      linarith
    refine (measure_mono hsub).trans ((hstrip 0 R _ hR0 (mul_pos hε0 h2)).trans_eq ?_)
    rw [hKdef]
    congr 1
    ring
  obtain ⟨hM1, hMp⟩ := moment_bounds (volume.restrict Ω.interior) hcont.measurable h0 h1 hV hK
    hε0 hε.2 huniv hlevel
  obtain ⟨mr, hmr⟩ : ∃ mr, mr = if r = 1 then 1 + Real.log ε⁻¹
    else min (1 + Real.log ε⁻¹) (r.toReal - 1)⁻¹ := ⟨_, rfl⟩
  have hfirst : ε * (V + K * Real.log ε⁻¹) ≤ C₀ * ε * (1 + Real.log ε⁻¹) := by
    have : V + K * Real.log ε⁻¹ ≤ C₀ * (1 + Real.log ε⁻¹) := by
      rw [mul_add, mul_one]
      gcongr
    calc ε * (V + K * Real.log ε⁻¹) ≤ ε * (C₀ * (1 + Real.log ε⁻¹)) :=
          mul_le_mul_of_nonneg_left this hε0.le
      _ = C₀ * ε * (1 + Real.log ε⁻¹) := by ring
  have hmr0 : 0 ≤ mr ∧ (∫⁻ x, ENNReal.ofReal (h x ^ r.toReal) ∂(volume.restrict Ω.interior)) ≤
      ENNReal.ofReal (C₀ * ε * mr) := by
    by_cases hr1 : r = 1
    · rw [hmr, ite_eq_left hr1, hr1]
      simp only [ENNReal.toReal_one, Real.rpow_one]
      exact ⟨by linarith, hM1.trans (ENNReal.ofReal_le_ofReal hfirst)⟩
    have hp : 1 < r.toReal := by
      refine lt_of_le_of_ne hp1 fun h => hr1 ?_
      rw [← ENNReal.ofReal_toReal htop, ← h, ENNReal.ofReal_one]
    have hinv : 0 ≤ (r.toReal - 1)⁻¹ := inv_nonneg.2 (by linarith)
    rw [hmr, ite_eq_right hr1]
    refine ⟨le_min (by linarith) hinv, ?_⟩
    rw [mul_min_of_nonneg _ _ (mul_nonneg (by linarith) hε0.le), ENNReal.ofReal_min]
    refine le_min ?_ ?_
    · refine le_trans (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_)
        (hM1.trans (ENNReal.ofReal_le_ofReal hfirst))
      exact (Real.rpow_le_rpow_of_exponent_ge_of_imp (h0 x) (h1 x) hp.le
        (fun _ h => absurd h hp0.ne')).trans_eq (Real.rpow_one _)
    · refine (hMp _ hp).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [div_eq_mul_inv]
      gcongr
  have hloss : loss ε r = mr ^ r.toReal⁻¹ := by
    unfold loss
    rw [ite_eq_right htop, hmr]
    by_cases hr1 : r = 1
    · rw [ite_eq_left hr1, ite_eq_left hr1, hr1, ENNReal.toReal_one, inv_one, Real.rpow_one]
    · rw [ite_eq_right hr1, ite_eq_right hr1]
  have henorm : ∀ x, ‖h x‖ₑ ^ r.toReal = ENNReal.ofReal (h x ^ r.toReal) := fun x => by
    rw [Real.enorm_of_nonneg (h0 x), ENNReal.ofReal_rpow_of_nonneg (h0 x) hp0.le]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 htop hcont.aestronglyMeasurable]
  simp only [henorm, one_div]
  refine (ENNReal.rpow_le_rpow hmr0.2 (inv_nonneg.2 hp0.le)).trans ?_
  have hmr1 := hmr0.1
  have hC00 : 0 ≤ C₀ := by linarith
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (mul_nonneg hC00 hε0.le) hmr1)
    (inv_nonneg.2 hp0.le), hloss]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.mul_rpow (mul_nonneg hC00 hε0.le) hmr1, Real.mul_rpow hC00 hε0.le]
  have hCp : C₀ ^ r.toReal⁻¹ ≤ C₀ :=
    (Real.rpow_le_rpow_of_exponent_le hC1 (inv_le_one_of_one_le₀ hp1)).trans_eq (Real.rpow_one _)
  calc C₀ ^ r.toReal⁻¹ * ε ^ r.toReal⁻¹ * mr ^ r.toReal⁻¹
      ≤ C₀ * ε ^ r.toReal⁻¹ * mr ^ r.toReal⁻¹ := by
        have := Real.rpow_nonneg hε0.le r.toReal⁻¹
        have := Real.rpow_nonneg hmr1 r.toReal⁻¹
        gcongr
    _ = C₀ * mr ^ r.toReal⁻¹ * ε ^ r.toReal⁻¹ := by ring

end BoundaryLayers.ExpMain

namespace BoundaryLayers

public theorem Expansion.LrBounds.of_inputs (hB : Expansion.Bounds.Stmt) :
    Expansion.LrBounds.Stmt := by
  intro d m Ω col ell hd J a σ
  obtain ⟨k, hk⟩ := hB (m := m) Ω col ell hd J a σ
  refine ⟨k, fun M H Hs => ?_⟩
  obtain ⟨CB, ε₀, hCB, hε₀, h⟩ := hk M H Hs
  obtain ⟨Cw, hCw, hweight⟩ := ExpMain.weight_norm Ω hd
  have hfin : volume Ω.interior ≠ ⊤ := Ω.bounded.measure_lt_top.ne
  obtain ⟨V, hVdef⟩ : ∃ V, V = max 1 (volume Ω.interior).toReal := ⟨_, rfl⟩
  have hV1 : 1 ≤ V := hVdef ▸ le_max_left _ _
  have hVv : volume Ω.interior ≤ ENNReal.ofReal V := by
    rw [hVdef]
    exact (ENNReal.ofReal_toReal hfin).ge.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  refine ⟨CB * (Cw + V), min ε₀ 1, mul_pos hCB (by linarith), lt_min hε₀ one_pos, ?_⟩
  intro A χ hA hAs hAk hχ f g N hf hg hfN hgN ε hε P hP E hE u hu r hr err μ
  have hN : 0 ≤ N := by
    obtain ⟨x, hx⟩ := Ω.nonempty
    exact (norm_nonneg _).trans (hfN 0 (Nat.zero_le _) x (subset_closure hx) 0)
  have hε0 : 0 < ε := hε.1
  obtain ⟨-, hV, hpt⟩ := h A χ hA hAs hAk hχ f g N hf hg hfN hgN ε
    ⟨hε0, hε.2.trans_le (min_le_left _ _)⟩ P hP E hE u hu
  obtain ⟨b, hb⟩ : ∃ b, b = CB * N * ε ^ (((J : ℝ) + 1) / 4) := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by
    rw [hb]
    exact mul_nonneg (mul_nonneg hCB.le hN) (Real.rpow_nonneg hε0.le _)
  have hint : IsOpen Ω.interior := Collar.isOpen_domain Ω
  have hsm : ContDiffOn ℝ ∞ err Ω.interior := by
    have hterm : ∀ j ∈ Finset.range (J + 1), ContDiffOn ℝ ∞ (term col ε P E j) Ω.interior := by
      intro j hj
      obtain ⟨W, ⟨U, _, hsub, hW⟩, heq⟩ := hV j (by have := Finset.mem_range.1 hj; omega)
      exact (hW.mono (subset_closure.trans hsub)).congr fun x hx => (heq (subset_closure hx)).symm
    obtain ⟨U, _, hsub, hU⟩ := hu.smooth
    exact (hU.mono (subset_closure.trans hsub)).sub (ContDiffOn.sum hterm)
  have hmeas : ∀ i : ℕ, AEStronglyMeasurable (iteratedFDeriv ℝ i err) μ := by
    intro i
    have hcont : ContinuousOn (iteratedFDeriv ℝ i err) Ω.interior :=
      (hsm.continuousOn_iteratedFDerivWithin (m := i) (mod_cast le_top) hint.uniqueDiffOn).congr
        (fun x hx => (iteratedFDerivWithin_of_isOpen i hint hx).symm)
    exact hcont.aestronglyMeasurable hint.measurableSet
  have hr1 : r.toReal⁻¹ ≤ 1 := by
    by_cases htop : r = ⊤
    · simp [htop]
    · have := ENNReal.toReal_mono htop hr
      exact inv_le_one_of_one_le₀ (by simpa using this)
  refine ⟨?_, fun i hi1 hi => ?_⟩
  · have hbound : ∀ᵐ x ∂μ, ‖err x‖ ≤ b := by
      refine (ae_restrict_iff' hint.measurableSet).2 (Eventually.of_forall fun x hx => ?_)
      rw [hb]
      exact (hpt x hx).1.trans (mul_le_of_le_one_right (hb ▸ hb0) (min_le_left _ _))
    have hm : AEStronglyMeasurable err μ := hsm.continuousOn.aestronglyMeasurable hint.measurableSet
    refine (eLpNorm_le_of_ae_bound hm hbound).trans ?_
    have hμ : μ univ ^ r.toReal⁻¹ ≤ ENNReal.ofReal V := by
      refine (ENNReal.rpow_le_rpow (z := r.toReal⁻¹)
        ((Measure.restrict_apply_univ _).le.trans hVv)
        (inv_nonneg.2 ENNReal.toReal_nonneg)).trans ?_
      refine (ENNReal.rpow_le_rpow_of_exponent_le ?_ hr1).trans_eq (ENNReal.rpow_one _)
      exact ENNReal.one_le_ofReal.2 hV1
    refine (mul_le_mul_left hμ _).trans ?_
    rw [← ENNReal.ofReal_mul (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : V * b ≤ (Cw + V) * b := mul_le_mul_of_nonneg_right (by linarith) hb0
    rw [hb] at h1 ⊢
    linear_combination h1
  · have hbound : ∀ᵐ x ∂μ, ‖iteratedFDeriv ℝ i err x‖ ≤
        (b / ε ^ i) • (ε / (ε + Ω.dist x)) := by
      refine (ae_restrict_iff' hint.measurableSet).2 (Eventually.of_forall fun x hx => ?_)
      have h1 : (ε + Ω.dist x) * ε ^ (i - 1) * ‖iteratedFDeriv ℝ i err x‖ ≤ b :=
        hb ▸ (hpt x hx).2.1 i hi1 hi
      have hden : 0 < ε + Ω.dist x := add_pos_of_pos_of_nonneg hε0 infDist_nonneg
      have hpow : ε ^ i = ε ^ (i - 1) * ε := by rw [← pow_succ, Nat.sub_add_cancel hi1]
      have e : (b / ε ^ i) • (ε / (ε + Ω.dist x)) = b / ((ε + Ω.dist x) * ε ^ (i - 1)) := by
        rw [smul_eq_mul, hpow]
        field_simp
      rw [e, le_div_iff₀ (mul_pos hden (pow_pos hε0 _)), mul_comm]
      exact h1
    refine (eLpNorm_mono_ae_real (hmeas i) hbound).trans ?_
    rw [show (fun x => (b / ε ^ i) • (ε / (ε + Ω.dist x))) =
      (b / ε ^ i) • fun x => ε / (ε + Ω.dist x) from rfl, eLpNorm_const_smul]
    have hw := hweight ε ⟨hε0, hε.2.trans_le (min_le_right _ _)⟩ r hr
    refine (mul_le_mul_right hw _).trans ?_
    have hbi : 0 ≤ b / ε ^ i := div_nonneg hb0 (pow_nonneg hε0.le _)
    rw [Real.enorm_of_nonneg hbi, ← ENNReal.ofReal_mul hbi]
    refine ENNReal.ofReal_le_ofReal ?_
    have hloss : 0 ≤ loss ε r := by
      have hlog : 0 ≤ Real.log ε⁻¹ :=
        Real.log_nonneg ((one_le_inv₀ hε0).2 (hε.2.le.trans (min_le_right _ _)))
      unfold loss
      split_ifs with h1 h2
      · exact zero_le_one
      · linarith
      · refine Real.rpow_nonneg (le_min (by linarith) (inv_nonneg.2 ?_)) _
        have := ENNReal.toReal_mono h1 hr
        simpa using this
    have hX : 0 ≤ b / ε ^ i * (loss ε r * ε ^ r.toReal⁻¹) :=
      mul_nonneg hbi (mul_nonneg hloss (Real.rpow_nonneg hε0.le _))
    have h1 : Cw * (b / ε ^ i * (loss ε r * ε ^ r.toReal⁻¹)) ≤
        (Cw + V) * (b / ε ^ i * (loss ε r * ε ^ r.toReal⁻¹)) :=
      mul_le_mul_of_nonneg_right (by linarith) hX
    rw [Real.rpow_sub hε0, Real.rpow_natCast]
    rw [hb] at h1 ⊢
    refine le_trans (le_of_eq ?_) (h1.trans_eq ?_) <;> ring

end BoundaryLayers
