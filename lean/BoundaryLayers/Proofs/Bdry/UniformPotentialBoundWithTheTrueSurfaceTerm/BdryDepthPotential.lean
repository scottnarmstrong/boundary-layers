/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Bdry.Potential
public import BoundaryLayers.Statements.Found.Surface
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The weighted Newtonian integral in PROOF §5.2. The depth weight is the one
in KLS L786–791 and L797–803. -/

open MeasureTheory Set Metric
open scoped ENNReal

noncomputable section

namespace BoundaryLayers
namespace BdryPotentialTools

variable {d : ℕ}

/-- The reference domain is the unit dilation about zero. -/
public theorem referenceClass (Ω : Domain d) :
    InDomainClass Ω Ω.interior Ω.normal := by
  refine Or.inl ⟨1, le_rfl, 0, ?_, ?_⟩
  · simp [dilatedDomain]
  · intro x _
    simp

public theorem rpow_dist (hd : 1 ≤ d) (t : ℝ) (ht : 0 ≤ t) :
    t ^ (1 - (d : ℝ)) = (t ^ (d - 1))⁻¹ := by
  have he : (1 - (d : ℝ)) = -((d - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hd]
    simp
  rw [he, Real.rpow_neg ht, Real.rpow_natCast]

/-- Integrating the absolute Newtonian gradient on an ambient ball costs one
power of its radius. -/
public theorem radialBall (hd : 2 ≤ d) (x : Point d) (r : ℝ) :
    IntegrableOn (fun y => dist x y ^ (1 - (d : ℝ))) (ball x r) ∧
    (∫ y in ball x r, dist x y ^ (1 - (d : ℝ))) =
      ((d : ℝ) * volume.real (ball (0 : Point d) 1)) * max r 0 := by
  have hd' : 1 ≤ d := by omega
  have hdim : Module.finrank ℝ (Point d) = d := by simp
  have : Nontrivial (Point d) := Module.nontrivial_of_finrank_pos
    (R := ℝ) (by rw [hdim]; omega)
  let g : ℝ → ℝ := fun t => t ^ (1 - (d : ℝ))
  have hg (t : ℝ) (ht : 0 < t) :
      t ^ (d - 1) • g t = 1 := by
    simp only [g, smul_eq_mul, rpow_dist hd' t ht.le]
    exact mul_inv_cancel₀ (pow_ne_zero _ ht.ne')
  have h₀ : IntegrableOn (fun y : Point d => g ‖y‖) (ball 0 r) := by
    rw [integrableOn_fun_norm_addHaar volume, hdim]
    exact (integrableOn_const (measure_Ioo_lt_top.ne) :
      IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 r)).congr_fun
        (fun t ht => (hg t ht.1).symm) measurableSet_Ioo
  let F : Point d → ℝ := (ball x r).indicator (fun y => g (dist x y))
  have heq : (fun z : Point d => F (x + z)) =
      fun z => (Iio r).indicator g ‖z‖ := by
    funext z
    have hz : dist x (x + z) = ‖z‖ := by
      rw [dist_comm, dist_eq_norm, add_sub_cancel_left]
    simp [F, indicator, mem_ball, dist_comm (x + z) x, hz]
  have htrans := measurePreserving_add_left (volume : Measure (Point d)) x
  constructor
  · rw [← integrable_indicator_iff measurableSet_ball]
    change Integrable F
    refine (htrans.integrable_comp_emb
      (MeasurableEquiv.addLeft x).measurableEmbedding).mp ?_
    change Integrable (fun z : Point d => F (x + z))
    rw [heq]
    have hEq : (fun z : Point d => (Iio r).indicator g ‖z‖) =
        (ball (0 : Point d) r).indicator (fun z => g ‖z‖) := by
      funext z
      simp [indicator, mem_ball, dist_zero_right]
    rw [hEq, integrable_indicator_iff measurableSet_ball]
    exact h₀
  · rw [← integral_indicator measurableSet_ball]
    change (∫ y, F y) = _
    rw [← htrans.integral_comp (MeasurableEquiv.addLeft x).measurableEmbedding F]
    change (∫ z : Point d, F (x + z)) = _
    rw [heq, integral_fun_norm_addHaar volume, hdim]
    have hInd : EqOn (fun t : ℝ => t ^ (d - 1) • (Iio r).indicator g t)
        ((Iio r).indicator (fun _ => 1)) (Ioi 0) := by
      intro t ht
      by_cases hr : t < r
      · simpa [indicator, hr] using hg t ht
      · simp [indicator, hr]
    rw [setIntegral_congr_fun measurableSet_Ioi hInd, integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, inter_comm]
    show (d • volume.real (ball (0 : Point d) 1) •
      (∫ y in Ioo (0 : ℝ) r, (1 : ℝ))) = _
    rw [setIntegral_const, Real.volume_real_Ioo]
    simp [nsmul_eq_mul, mul_assoc]


/-- A single choice of dyadic endpoint suffices for both the depth and distance
sums. The last radius is at least one. -/
public theorem dyadicEndpoint {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) :
    ∃ N : ℕ, 1 ≤ (2 : ℝ) ^ N * a ∧
      (N : ℝ) + 1 ≤ (2 + (Real.log 2)⁻¹) * bdryLog a ∧ 1 ≤ bdryLog a := by
  have haInv : 1 ≤ a⁻¹ := (one_le_inv₀ ha).mpr ha₁
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlog : Real.log a⁻¹ ≤ bdryLog a :=
    Real.log_le_log (inv_pos.mpr ha) (by linarith)
  have hL : 1 ≤ bdryLog a := by
    rw [bdryLog, Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_three]
  let q := Real.log a⁻¹ / Real.log 2
  have hq : 0 ≤ q := div_nonneg (Real.log_nonneg haInv) hlog2.le
  refine ⟨⌈q⌉₊, ?_, ?_, hL⟩
  · apply (inv_le_iff_one_le_mul₀ ha).mp
    apply (Real.log_le_log_iff (inv_pos.mpr ha) (by positivity)).mp
    rw [Real.log_pow]
    exact (div_le_iff₀ hlog2).mp (Nat.le_ceil q)
  · calc
      (↑⌈q⌉₊ : ℝ) + 1 ≤ q + 2 := by linarith [Nat.ceil_lt_add_one hq]
      _ ≤ (2 + (Real.log 2)⁻¹) * bdryLog a := by
        have hm := mul_le_mul_of_nonneg_right hlog (inv_nonneg.mpr hlog2.le)
        dsimp [q]
        rw [div_eq_mul_inv, add_mul, mul_comm ((Real.log 2)⁻¹)]
        linarith

/-- Each successive ring costs at most `C * 2 ^ p`. Beyond the last
ring the kernel is bounded by one, so only the total mass is used. -/
public theorem criticalTail {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (t w : X → ℝ) (ht : Measurable t) (hw : Integrable w μ)
    (hw₀ : ∀ y, 0 ≤ w y) (p N : ℕ) {a C : ℝ}
    (ha : 0 < a) (hN : 1 ≤ (2 : ℝ) ^ N * a)
    (hball : ∀ r > 0, (∫ y in {y | t y < r}, w y ∂μ) ≤ C * r ^ p) :
    IntegrableOn (fun y => (t y ^ p)⁻¹ * w y) {y | a ≤ t y} μ ∧
      (∫ y in {y | a ≤ t y}, (t y ^ p)⁻¹ * w y ∂μ) ≤
        (N : ℝ) * (C * 2 ^ p) + ∫ y, w y ∂μ := by
  let f := fun y => (t y ^ p)⁻¹ * w y
  have hf_m {ν : Measure X} (h : ν ≤ μ) : AEStronglyMeasurable f ν :=
    (ht.pow_const p).inv.aestronglyMeasurable.mul (hw.aestronglyMeasurable.mono_measure h)
  have hpoint {b : ℝ} (hb : 0 < b) {y : X} (hy : b ≤ t y) :
      0 ≤ f y ∧ f y ≤ (b ^ p)⁻¹ * w y := by
    have hp : 0 < t y := hb.trans_le hy
    exact ⟨mul_nonneg (by positivity) (hw₀ y),
      mul_le_mul_of_nonneg_right
        (inv_anti₀ (pow_pos hb p) (pow_le_pow_left₀ hb.le hy _)) (hw₀ y)⟩
  have hkeep (b : ℝ) : MeasurableSet {y | b ≤ t y} := measurableSet_le measurable_const ht
  have hcut (b : ℝ) : MeasurableSet {y | t y < b} := measurableSet_lt ht measurable_const
  have hf : IntegrableOn f {y | a ≤ t y} μ := by
    refine (hw.const_mul (a ^ p)⁻¹).integrableOn.mono' (hf_m Measure.restrict_le_self) ?_
    filter_upwards [ae_restrict_mem (hkeep a)] with y hy
    have h := hpoint ha hy
    exact (Real.norm_of_nonneg h.1).trans_le h.2
  have hpart {s : Set X} (hs : MeasurableSet s) (hsₐ : s ⊆ {y | a ≤ t y})
      {b : ℝ} (hb : 0 < b) (hbs : ∀ y ∈ s, b ≤ t y) :
      (∫ y in s, f y ∂μ) ≤ (b ^ p)⁻¹ * ∫ y in s, w y ∂μ := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hf.mono_set hsₐ) (hw.const_mul _).integrableOn hs
      (fun y hy => (hpoint hb (hbs y hy)).2)
  let R := fun n : ℕ => (2 : ℝ) ^ n * a
  have hR (n : ℕ) : 0 < R n := by dsimp [R]; positivity
  have hstep (n : ℕ) : R (n + 1) = 2 * R n := by simp [R, pow_succ]; ring
  have hRa (n : ℕ) : a ≤ R n := by
    simpa [R] using mul_le_mul_of_nonneg_right
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)) ha.le
  let A := fun n => {y | a ≤ t y} ∩ {y | t y < R n}
  let S := fun n => {y | R n ≤ t y} ∩ {y | t y < R (n + 1)}
  have hS (n : ℕ) : MeasurableSet (S n) := (hkeep _).inter (hcut _)
  have hSsub (n : ℕ) : S n ⊆ {y | a ≤ t y} := fun y hy => (hRa n).trans hy.1
  have hring (n : ℕ) : (∫ y in S n, f y ∂μ) ≤ C * 2 ^ p := by
    calc
      (∫ y in S n, f y ∂μ) ≤ (R n ^ p)⁻¹ * ∫ y in S n, w y ∂μ :=
        hpart (hS n) (hSsub n) (hR n) (fun _ hy => hy.1)
      _ ≤ (R n ^ p)⁻¹ * (C * R (n + 1) ^ p) := by
        refine mul_le_mul_of_nonneg_left (?_ : _ ≤ _) (by positivity)
        exact (setIntegral_mono_set hw.integrableOn (.of_forall hw₀)
          (.of_forall fun _ hy => hy.2)).trans (hball _ (hR _))
      _ = C * 2 ^ p := by
        rw [hstep, mul_pow (2 : ℝ) (R n)]
        have hne : R n ^ p ≠ 0 := (pow_pos (hR n) _).ne'
        rw [show C * (2 ^ p * R n ^ p) = R n ^ p * (C * 2 ^ p) by ring,
          inv_mul_cancel_left₀ hne]
  have hsum (n : ℕ) : (∫ y in A n, f y ∂μ) ≤ (n : ℝ) * (C * 2 ^ p) := by
    induction n with
    | zero =>
      have he : A 0 = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        exact (not_lt_of_ge (show a ≤ t y from hy.1))
          (show t y < a from by simpa [R] using hy.2)
      simp [he]
    | succ n ih =>
      have hsplit : A (n + 1) = A n ∪ S n := by
        ext y
        simp only [A, S, mem_inter_iff, mem_union, mem_ofPred_eq]
        rw [hstep]
        have hle := hRa n
        have hpos := hR n
        constructor
        · intro hy
          by_cases h : t y < R n
          · exact Or.inl ⟨hy.1, h⟩
          · exact Or.inr ⟨le_of_not_gt h, hy.2⟩
        · rintro (hy | hy)
          · exact ⟨hy.1, by linarith [hy.2]⟩
          · exact ⟨hle.trans hy.1, hy.2⟩
      have hdis : Disjoint (A n) (S n) :=
        disjoint_left.mpr fun y hy hz => (not_lt_of_ge (show R n ≤ t y from hz.1)) hy.2
      rw [hsplit, setIntegral_union hdis (hS n)
        (hf.mono_set inter_subset_left) (hf.mono_set (hSsub n)), Nat.cast_succ]
      linarith [hring n]
  have hlast : {y | R N ≤ t y} ⊆ {y | a ≤ t y} := fun _ hy => (hRa N).trans hy
  have hsplit : {y | a ≤ t y} = A N ∪ {y | R N ≤ t y} := by
    ext y
    simp only [A, mem_union, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ha' => (lt_or_ge (t y) (R N)).imp (fun ht' => ⟨ha', ht'⟩) id,
      fun h => h.elim And.left ((hRa N).trans)⟩
  have hdis : Disjoint (A N) {y | R N ≤ t y} :=
    disjoint_left.mpr fun y hy hz => (not_lt_of_ge (show R N ≤ t y from hz)) hy.2
  refine ⟨hf, ?_⟩
  change (∫ y in {y | a ≤ t y}, f y ∂μ) ≤ _
  rw [hsplit, setIntegral_union hdis (hkeep _) (hf.mono_set inter_subset_left)
    (hf.mono_set hlast)]
  apply add_le_add (hsum N)
  calc
    (∫ y in {y | R N ≤ t y}, f y ∂μ) ≤ (R N ^ p)⁻¹ *
        ∫ y in {y | R N ≤ t y}, w y ∂μ :=
      hpart (hkeep _) hlast (hR N) (fun _ hy => hy)
    _ ≤ 1 * ∫ y, w y ∂μ := by
      exact mul_le_mul (inv_le_one_of_one_le₀ (one_le_pow₀ hN))
        (setIntegral_le_integral hw (.of_forall hw₀)) (integral_nonneg hw₀)
        (by norm_num)
    _ = ∫ y, w y ∂μ := one_mul _

/-- Exact Euclidean volume growth, expressed in real-valued measures. -/
public theorem ballVolume (x : Point d) {r : ℝ} (hr : 0 < r) :
    (volume : Measure (Point d)).real (ball x r) =
      (volume : Measure (Point d)).real (ball 0 1) * r ^ d := by
  simp [Measure.real, Measure.addHaar_ball_of_pos volume x hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _), mul_comm]

public theorem bulkFinite (Ω : Domain d) : IsFiniteMeasure (bulk Ω) :=
  isFiniteMeasure_restrict.mpr Ω.bounded.measure_lt_top.ne

private theorem weightMass {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (t : X → ℝ) (ht : Measurable t) (ht₀ : ∀ y, 0 ≤ t y)
    {C a : ℝ} (ha : 0 < a) (N : ℕ) (hN : 1 ≤ (2 : ℝ) ^ N * a)
    (hsmall : ∀ r > 0, μ.real {y | t y < r} ≤ C * r) (hmass : μ.real univ ≤ C) :
    (∫ y, min 1 (a / t y) ∂μ) ≤ C * a * (2 * ((N : ℝ) + 1)) := by
  let w := fun y => min 1 (a / t y)
  have hw₀ (y : X) : 0 ≤ w y := le_min zero_le_one (div_nonneg ha.le (ht₀ y))
  have hw : Integrable w μ := by
    refine (integrable_const (1 : ℝ)).mono'
      (measurable_const.min (measurable_const.div ht)).aestronglyMeasurable ?_
    exact .of_forall fun y => (Real.norm_of_nonneg (hw₀ y)).trans_le (min_le_left ..)
  let S := {y | t y < a}
  have hS : MeasurableSet S := measurableSet_lt ht measurable_const
  obtain ⟨hi, ho⟩ := criticalTail t (fun _ => (1 : ℝ)) ht (integrable_const _)
    (fun _ => zero_le_one) 1 N ha hN (by simpa [setIntegral_const] using hsmall)
  have hinner : (∫ y in S, w y ∂μ) ≤ C * a := by
    calc
      (∫ y in S, w y ∂μ) ≤ ∫ _ in S, (1 : ℝ) ∂μ :=
        setIntegral_mono_on hw.integrableOn (integrable_const _).integrableOn hS
          (fun _ _ => min_le_left ..)
      _ ≤ C * a := by simpa [S, setIntegral_const] using hsmall a ha
  have houter : (∫ y in Sᶜ, w y ∂μ) ≤ a * ((N : ℝ) * (C * 2) + μ.real univ) := by
    have he : Sᶜ = {y | a ≤ t y} := by ext y; simp [S, not_lt]
    rw [he]
    have hle := setIntegral_mono_on hw.integrableOn (hi.const_mul a)
      (measurableSet_le measurable_const ht) (fun y _ => by
        simp [w, div_eq_mul_inv])
    rw [integral_const_mul] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left (by simpa using ho) ha.le)
  change (∫ y, w y ∂μ) ≤ _
  rw [← integral_add_compl hS hw]
  calc
    _ ≤ C * a + a * ((N : ℝ) * (C * 2) + μ.real univ) := add_le_add hinner houter
    _ ≤ C * a * (2 * ((N : ℝ) + 1)) := by
      have h := mul_le_mul_of_nonneg_left hmass ha.le
      linarith only [h]

private theorem collarGrowth (Ω : Domain d) (hd : 2 ≤ d)
    (hfixed : FixedCollarVolume.Stmt) (hlocal : LocalCollarVolume.Stmt) :
    ∃ C > 0,
      (∀ s > 0, (bulk Ω).real {y | bdryDepth Ω y < s} ≤ C * s) ∧
      (bulk Ω).real univ ≤ C ∧
      ∀ x (r : ℝ), 0 < r →
        (∀ s > 0, ((bulk Ω).restrict (ball x r)).real {y | bdryDepth Ω y < s} ≤
          (C * r ^ (d - 1)) * s) ∧
        ((bulk Ω).restrict (ball x r)).real univ ≤ C * r ^ (d - 1) := by
  have hd' : 1 ≤ d := by omega
  have : Nontrivial (Point d) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by simpa using (show 0 < d by omega))
  have hclass := DomainClassBasic.proof Ω Ω.interior Ω.normal hd (referenceClass Ω)
  have hbnd : (boundary Ω).Nonempty :=
    hclass.2.2.2.1 (fun h => NormedSpace.unbounded_univ ℝ (Point d) (h ▸ Ω.bounded))
  let t := bdryDepth Ω
  have ht : Measurable t := (continuous_infDist_pt (boundary Ω)).measurable
  have hstrip {s : ℝ} (hs : 0 < s) :
      {y | t y < s} ∩ Ω.interior = boundaryStrip Ω.interior s := by
    ext y
    have hne := infEDist_ne_top (x := y) (s := frontier Ω.interior) hbnd
    simp only [mem_inter_iff, mem_ofPred_eq, t, bdryDepth, infDist, boundary, boundaryStrip]
    rw [← ENNReal.toReal_lt_toReal hne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hs.le]
    exact and_comm
  obtain ⟨Cf, hCf, hf⟩ := hfixed Ω hd
  obtain ⟨ρ, hρ, Cl, hCl, hl⟩ := hlocal Ω hd
  have := bulkFinite Ω
  let V := (volume : Measure (Point d)).real (ball 0 1)
  let M := (bulk Ω).real univ
  let C := 1 + Cf + Cl + V + V / ρ + M
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hVρ : 0 ≤ V / ρ := div_nonneg hV hρ.le
  have hCfC : Cf ≤ C := by dsimp [C]; linarith
  have hClC : Cl ≤ C := by dsimp [C]; linarith
  have hVC : V ≤ C := by dsimp [C]; linarith
  have hVρC : V / ρ ≤ C := by dsimp [C]; linarith
  have hMC : M ≤ C := by dsimp [C]; linarith
  have hC₀ : 0 ≤ C := hCf.le.trans hCfC
  have hf' (s : ℝ) (hs : 0 < s) : (bulk Ω).real {y | t y < s} ≤ Cf * s := by
    rw [bulk, measureReal_restrict_apply (measurableSet_lt ht measurable_const), hstrip hs]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hf s hs)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  refine ⟨C, hCf.trans_le hCfC, fun s hs => (hf' s hs).trans ?_, hMC, ?_⟩
  · exact mul_le_mul_of_nonneg_right hCfC hs.le
  intro x r hr
  let p := d - 1
  have hpow : r ^ d = r ^ p * r := by rw [show d = p + 1 by dsimp [p]; omega, pow_succ]
  have hball : (bulk Ω).real (ball x r) ≤ V * r ^ d := by
    rw [bulk, measureReal_restrict_apply measurableSet_ball, ← ballVolume x hr]
    exact measureReal_mono inter_subset_left
  have htotal : (bulk Ω).real (ball x r) ≤ M := measureReal_mono (subset_univ _)
  have hup (s : ℝ) : ((bulk Ω).restrict (ball x r)).real {y | t y < s} ≤
      (bulk Ω).real (ball x r) := by
    rw [measureReal_restrict_apply (measurableSet_lt ht measurable_const)]
    exact measureReal_mono inter_subset_right
  constructor
  · intro s hs
    by_cases hr₁ : r ≤ 1
    · by_cases hsr : s ≤ r
      · by_cases hsρ : s ≤ ρ
        · rw [measureReal_restrict_apply (measurableSet_lt ht measurable_const), bulk,
            measureReal_restrict_apply ((measurableSet_lt ht measurable_const).inter
              measurableSet_ball), inter_right_comm, hstrip hs]
          have h := hl Ω.interior Ω.normal (referenceClass Ω) x s r hs hsr hsρ
          have h' := (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
            (ENNReal.toReal_ofReal (by positivity))
          dsimp [Measure.real]
          calc
            _ ≤ Cl * s * r ^ p := h'
            _ ≤ C * s * r ^ p := by gcongr
            _ = C * r ^ p * s := by ring
        · refine (hup s).trans (hball.trans ?_)
          rw [hpow]
          have hVs : V ≤ C * s := by
            have h := mul_le_mul hVρC (le_of_not_ge hsρ) hρ.le hC₀
            rwa [div_mul_cancel₀ _ hρ.ne'] at h
          have h := mul_le_mul_of_nonneg_right hVs (pow_nonneg hr.le p)
          calc
            V * (r ^ p * r) ≤ V * r ^ p := by
              simpa [mul_assoc] using mul_le_mul_of_nonneg_left hr₁
                (mul_nonneg hV (pow_nonneg hr.le p))
            _ ≤ C * r ^ p * s := by linarith only [h]
      · refine (hup s).trans (hball.trans ?_)
        rw [hpow]
        have h := mul_le_mul (mul_le_mul_of_nonneg_right hVC (pow_nonneg hr.le p))
          (le_of_not_ge hsr) hr.le (mul_nonneg hC₀ (pow_nonneg hr.le p))
        simpa [mul_assoc] using h
    · rw [measureReal_restrict_apply (measurableSet_lt ht measurable_const)]
      refine (measureReal_mono inter_subset_left).trans ((hf' s hs).trans ?_)
      refine mul_le_mul_of_nonneg_right (hCfC.trans ?_) hs.le
      simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ (le_of_not_ge hr₁) (n := p))
        (by dsimp [C]; linarith : 0 ≤ C)
  · rw [measureReal_restrict_apply_univ]
    by_cases hr₁ : r ≤ 1
    · refine hball.trans ?_
      rw [hpow]
      have h := mul_le_mul_of_nonneg_left hr₁ (mul_nonneg hV (pow_nonneg hr.le p))
      rw [mul_one] at h
      exact (by simpa [mul_assoc] using h : V * (r ^ p * r) ≤ V * r ^ p).trans
        (mul_le_mul_of_nonneg_right hVC (pow_nonneg hr.le p))
    · refine htotal.trans (hMC.trans ?_)
      simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ (le_of_not_ge hr₁) (n := p))
        (by dsimp [C]; linarith : 0 ≤ C)

end BdryPotentialTools

open BdryPotentialTools

/-- The depth collar sum and the spatial ring sum in PROOF §5.2, using the
weight of KLS L786–791. -/
public theorem BdryDepthPotential.of_inputs (hfixed : FixedCollarVolume.Stmt)
    (hlocal : LocalCollarVolume.Stmt) : BdryDepthPotential.Stmt := by
  intro d Ω hd
  have hd' : 1 ≤ d := by omega
  obtain ⟨C, hC, hstrip, hmass, hlocalMass⟩ := collarGrowth Ω hd hfixed hlocal
  have := bulkFinite Ω
  let p := d - 1
  let V := (d : ℝ) * (volume : Measure (Point d)).real (ball 0 1)
  let K := 2 + (Real.log 2)⁻¹
  let W := 2 * C * K
  have hV : 0 ≤ V := mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  have hK : 0 < K := by
    dsimp [K]
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  refine ⟨1 + V + W * (K * 2 ^ p + 1), by positivity, ?_⟩
  intro x a ha ha₁
  let t := bdryDepth Ω
  let w := fun y => min 1 (a / t y)
  let L := bdryLog a
  have ht : Measurable t := (continuous_infDist_pt (boundary Ω)).measurable
  have hw₀ (y : Point d) : 0 ≤ w y :=
    le_min zero_le_one (div_nonneg ha.le infDist_nonneg)
  have hwm : Measurable w := measurable_const.min (measurable_const.div ht)
  have hw : Integrable w (bulk Ω) := by
    refine (integrable_const (1 : ℝ)).mono' hwm.aestronglyMeasurable ?_
    exact .of_forall fun y => (Real.norm_of_nonneg (hw₀ y)).trans_le (min_le_left ..)
  obtain ⟨N, hN, hNK, hL⟩ := dyadicEndpoint ha ha₁
  have hNK' : (N : ℝ) + 1 ≤ K * L := hNK
  have hwmass : (∫ y, w y ∂bulk Ω) ≤ W * a * L := by
    exact (weightMass (bulk Ω) t ht (fun _ => infDist_nonneg) ha N hN hstrip hmass).trans
      (calc
        C * a * (2 * ((N : ℝ) + 1)) ≤ C * a * (2 * (K * L)) := by gcongr
        _ = W * a * L := by dsimp [W]; ring)
  have hwball (r : ℝ) (hr : 0 < r) :
      (∫ y in ball x r, w y ∂bulk Ω) ≤ (W * a * L) * r ^ p := by
    obtain ⟨hs, hm⟩ := hlocalMass x r hr
    exact (weightMass ((bulk Ω).restrict (ball x r)) t ht (fun _ => infDist_nonneg)
      ha N hN hs hm).trans
      (calc
        C * r ^ p * a * (2 * ((N : ℝ) + 1)) ≤ C * r ^ p * a * (2 * (K * L)) := by gcongr
        _ = W * a * L * r ^ p := by dsimp [W]; ring)
  let f := fun y => dist x y ^ (1 - (d : ℝ)) * w y
  have hf₀ (y : Point d) : 0 ≤ f y :=
    mul_nonneg (Real.rpow_nonneg dist_nonneg _) (hw₀ y)
  have hfm : Measurable f :=
    by
      have heq : f = fun y => (dist x y ^ p)⁻¹ * w y := by
        funext y
        simp only [f, rpow_dist hd' _ dist_nonneg, p]
      rw [heq]
      exact ((continuous_const.dist continuous_id).measurable.pow_const p).inv.mul hwm
  have he : {y | a ≤ dist x y} = (ball x a)ᶜ := by
    ext y
    simp [mem_ball, dist_comm y x, not_lt]
  obtain ⟨hfar, hfarle⟩ :=
    criticalTail (dist x) w (continuous_const.dist continuous_id).measurable hw hw₀ p N
      ha hN (fun r hr => by simpa [ball, dist_comm] using hwball r hr)
  have hfEq : (fun y => (dist x y ^ p)⁻¹ * w y) = f :=
    funext fun y => by simp only [f, rpow_dist hd' _ dist_nonneg, p]
  rw [hfEq, he] at hfar hfarle
  obtain ⟨hrad, hrad_eq⟩ := radialBall hd x a
  have hrad' : IntegrableOn (fun y => dist x y ^ (1 - (d : ℝ))) (ball x a) (bulk Ω) :=
    hrad.mono_measure Measure.restrict_le_self
  have hpt (y : Point d) : f y ≤ dist x y ^ (1 - (d : ℝ)) :=
    mul_le_of_le_one_right (Real.rpow_nonneg dist_nonneg _) (min_le_left ..)
  have hnear : IntegrableOn f (ball x a) (bulk Ω) :=
    hrad'.mono' hfm.aestronglyMeasurable (.of_forall fun y =>
      (Real.norm_of_nonneg (hf₀ y)).trans_le (hpt y))
  have hnearle : (∫ y in ball x a, f y ∂bulk Ω) ≤ V * a := by
    refine (setIntegral_mono_on hnear hrad' measurableSet_ball (fun y _ => hpt y)).trans ?_
    rw [max_eq_left ha.le] at hrad_eq
    rw [← hrad_eq]
    exact integral_mono_measure
      (Measure.restrict_mono Subset.rfl Measure.restrict_le_self)
      (.of_forall fun _ => Real.rpow_nonneg dist_nonneg _) hrad
  have hf : Integrable f (bulk Ω) := by
    simpa [IntegrableOn] using hnear.union hfar
  refine ⟨hf, ?_⟩
  change (∫ y, f y ∂bulk Ω) ≤ _
  rw [← integral_add_compl measurableSet_ball hf]
  have hNL : (N : ℝ) ≤ K * L := by linarith
  have hL₀ : 0 ≤ L := le_trans zero_le_one hL
  have hL₂ : L ≤ L ^ 2 := by nlinarith
  calc
    _ ≤ V * a + (↑N * ((W * a * L) * 2 ^ p) + W * a * L) :=
      add_le_add hnearle (hfarle.trans (add_le_add_right hwmass _))
    _ ≤ (1 + V + W * (K * 2 ^ p + 1)) * a * L ^ 2 := by
      have h₁ := mul_le_mul_of_nonneg_right hNL
        (mul_nonneg (mul_nonneg (mul_nonneg hW ha.le) hL₀)
          (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p))
      have h₂ := mul_le_mul_of_nonneg_left hL₂ (mul_nonneg hW ha.le)
      have h₃ := mul_le_mul_of_nonneg_left (hL.trans hL₂) (mul_nonneg hV ha.le)
      have h₄ : 0 ≤ a * L ^ 2 := by positivity
      linarith only [h₁, h₂, h₃, h₄]

end BoundaryLayers
