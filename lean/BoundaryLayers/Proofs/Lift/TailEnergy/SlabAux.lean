/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lift.Decay
public import BoundaryLayers.Statements.Lift.Physical
import BoundaryLayers.Proofs.Lift.TailEnergy.TailAux
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! One-sided Taylor remainder for the interpolation in SZ17 L753–774.
The segment stays on the inward side of the base point as in PROOF §7.3. -/

open MeasureTheory Set Filter
open scoped ContDiff Topology BigOperators Matrix ENNReal

noncomputable section

namespace BoundaryLayers.SlabAux

private theorem oneSidedTaylor {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} {x y : E} (k : ℕ) {B : ℝ} (_hB : 0 ≤ B)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ f (x + t • y))
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (k + 1) f (x + t • y)‖ ≤ B) :
    ‖f (x + y) - ∑ j ∈ Finset.range (k + 1),
      (j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j f x (fun _ => y)‖ ≤ B * ‖y‖ ^ (k + 1) := by
  rw [map_add_eq_sum_add_integral_iteratedFDeriv
    (fun t ht => (hf t ht).of_le (by simp)), add_sub_cancel_left, norm_smul]
  have hfc : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hcoef : ‖(k.factorial : ℝ)⁻¹‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hfc.le)]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr k.factorial_ne_zero)
  have hI : ‖∫ t in (0 : ℝ)..1, (1 - t) ^ k •
      iteratedFDeriv ℝ (k + 1) f (x + t • y) (fun _ => y)‖ ≤ B * ‖y‖ ^ (k + 1) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t => (1 - t) ^ k • iteratedFDeriv ℝ (k + 1) f (x + t • y) (fun _ => y))
      (a := 0) (b := 1) (C := B * ‖y‖ ^ (k + 1)) ?_).trans_eq (by norm_num)
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr ht'.2) _)]
    have h1 := pow_le_one₀ (n := k) (sub_nonneg.mpr ht'.2) (by linarith [ht'.1])
    have h2 := (iteratedFDeriv ℝ (k + 1) f (x + t • y)).le_opNorm (fun _ => y)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h2
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans
      (h2.trans (mul_le_mul_of_nonneg_right (hb t ht') (by positivity)))
  exact (mul_le_of_le_one_left (norm_nonneg _) hcoef).trans hI

private theorem taylorMoments (k : ℕ) (j : Fin k) :
    ∃ c : Fin k → ℝ, ∀ q : Fin k,
      (∑ i, c i * ((i.val : ℝ) + 1) ^ q.val) = if q = j then 1 else 0 := by
  classical
  let t := fun i : Fin k => (i.val : ℝ) + 1
  have ht : Function.Injective t := by
    intro i l hil
    apply Fin.ext
    exact_mod_cast (add_right_cancel hil)
  let V := Matrix.vandermonde t
  have hdet : IsUnit V.det := isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr ht)
  let e : Fin k → ℝ := fun q => if q = j then 1 else 0
  refine ⟨e ᵥ* V⁻¹, ?_⟩
  intro q
  have h : (e ᵥ* V⁻¹) ᵥ* V = e := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hdet, Matrix.vecMul_one]
  simpa only [Matrix.vecMul, dotProduct, Matrix.vandermonde, Matrix.of_apply, t, V, e]
    using congrFun h q

private theorem taylorRecovery {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (k : ℕ) (j : Fin (k + 1)) :
    ∃ c : Fin (k + 1) → ℝ, ∀ (f : E → F) (x y : E) (B : ℝ), 0 ≤ B →
      ∀ (_hf : ∀ i : Fin (k + 1), ∀ t ∈ Icc (0 : ℝ) 1,
        ContDiffAt ℝ ∞ f (x + t • (((i.val : ℝ) + 1) • y)))
      (_hb : ∀ i : Fin (k + 1), ∀ t ∈ Icc (0 : ℝ) 1,
        ‖iteratedFDeriv ℝ (k + 1) f (x + t • (((i.val : ℝ) + 1) • y))‖ ≤ B),
      ‖((j.val.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ j.val f x (fun _ => y)‖ ≤
        ∑ i : Fin (k + 1), |c i| * (‖f (x + ((i.val : ℝ) + 1) • y)‖ +
          B * ‖((i.val : ℝ) + 1) • y‖ ^ (k + 1)) := by
  classical
  obtain ⟨c, hc⟩ := taylorMoments (k + 1) j
  refine ⟨c, ?_⟩
  intro f x y B hB hf hb
  let t : Fin (k + 1) → ℝ := fun i => (i.val : ℝ) + 1
  let P : Fin (k + 1) → F := fun q =>
    ((q.val.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ q.val f x (fun _ => y)
  let eval := fun i : Fin (k + 1) => ∑ q : Fin (k + 1), t i ^ q.val • P q
  have heval (i : Fin (k + 1)) :
      eval i = ∑ q ∈ Finset.range (k + 1), (q.factorial : ℝ)⁻¹ •
        iteratedFDeriv ℝ q f x (fun _ => t i • y) := by
    have h (q : ℕ) : (iteratedFDeriv ℝ q f x) (fun _ => t i • y) =
        t i ^ q • iteratedFDeriv ℝ q f x (fun _ => y) := by
      change (iteratedFDeriv ℝ q f x).toMultilinearMap (fun _ => t i • y) =
        t i ^ q • (iteratedFDeriv ℝ q f x).toMultilinearMap (fun _ => y)
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (iteratedFDeriv ℝ q f x).toMultilinearMap.map_smul_univ (fun _ => t i) (fun _ => y)
    simp_rw [h, smul_comm ((_: ℝ)⁻¹) (t i ^ _)]
    exact Fin.sum_univ_eq_sum_range
      (fun q => t i ^ q • ((q.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ q f x (fun _ => y))) (k + 1)
  have hid : P j = ∑ i, c i • eval i := by
    simp only [eval, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, hc, t]
    simp
  change ‖P j‖ ≤ _
  rw [hid]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hh := oneSidedTaylor (x := x) (y := t i • y) k hB (hf i) (hb i)
  rw [← heval i, norm_sub_rev] at hh
  change ‖eval i‖ ≤ ‖f (x + t i • y)‖ + B * ‖t i • y‖ ^ (k + 1)
  exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add (le_refl _) hh)


private theorem slabOptimize {X C a B A b ε : ℝ} (hC : 0 < C) (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hA : 0 ≤ A) (hb : 0 < b) (hε : 0 < ε) (hε₁ : ε < 1)
    (hloss : A / (A + b) ≤ ε) (hunif : X ≤ C * B)
    (hscale : ∀ h, 0 < h → h ≤ 1 → X ≤ C * (a / h ^ A + B * h ^ b)) :
    X ≤ 2 * C * a ^ (1 - ε) * B ^ ε := by
  rcases eq_or_lt_of_le hB with hBz | hBp
  · rw [← hBz, mul_zero] at hunif
    simpa [← hBz, Real.zero_rpow hε.ne'] using hunif
  rcases eq_or_lt_of_le ha with haz | hap
  · have hlim : Tendsto (fun h : ℝ => C * (B * h ^ b)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc := (Real.continuousAt_rpow_const 0 b (Or.inr hb.le)).tendsto
      simpa [Real.zero_rpow hb.ne'] using (hc.mono_left nhdsWithin_le_nhds).const_mul B |>.const_mul C
    have hle : ∀ᶠ h in 𝓝[>] (0 : ℝ), X ≤ C * (B * h ^ b) := by
      have hNH : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
        Ioo_mem_nhdsGT (by norm_num)
      filter_upwards [hNH] with h hh
      simpa [← haz] using hscale h hh.1 hh.2.le
    have := ge_of_tendsto hlim hle
    simpa [← haz, Real.zero_rpow (sub_pos.mpr hε₁).ne'] using this
  by_cases hBa : B ≤ a
  · have hh : B = B ^ (1 - ε) * B ^ ε := by
      rw [← Real.rpow_add hBp, sub_add_cancel, Real.rpow_one]
    refine hunif.trans ?_
    calc
      C * B = C * B ^ (1 - ε) * B ^ ε := by conv_lhs => rw [hh]; ring_nf
      _ ≤ _ := by
        have hpow := Real.rpow_le_rpow hB hBa (sub_nonneg.mpr hε₁.le)
        have hpos : 0 ≤ C * a ^ (1 - ε) * B ^ ε := by positivity
        calc
          _ ≤ C * a ^ (1 - ε) * B ^ ε := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow hC.le) (Real.rpow_nonneg hB _)
          _ ≤ _ := by linarith
  let r := a / B
  let h := r ^ (A + b)⁻¹
  have hr : 0 < r := div_pos hap hBp
  have hr₁ : r ≤ 1 := (div_le_iff₀ hBp).2 (by linarith)
  have hAb : 0 < A + b := by linarith
  have hh : 0 < h := Real.rpow_pos_of_pos hr _
  have hh₁ : h ≤ 1 := Real.rpow_le_one hr.le hr₁ (inv_nonneg.mpr hAb.le)
  have hterm : a / h ^ A = B * h ^ b := by
    apply (div_eq_iff (Real.rpow_pos_of_pos hh _).ne').2
    rw [mul_assoc, ← Real.rpow_add hh, add_comm b A]
    unfold h
    rw [← Real.rpow_mul hr.le, inv_mul_cancel₀ hAb.ne', Real.rpow_one]
    dsimp [r]
    field_simp
  rw [show a = B * r by dsimp [r]; field_simp, Real.mul_rpow hB hr.le]
  have hBpow : B ^ (1 - ε) * B ^ ε = B := by
    rw [← Real.rpow_add hBp, sub_add_cancel, Real.rpow_one]
  have he : 1 - ε ≤ (A + b)⁻¹ * b := by
    have hsum : (A + b)⁻¹ * A + (A + b)⁻¹ * b = 1 := by
      rw [← mul_add, inv_mul_cancel₀ hAb.ne']
    linarith [show (A + b)⁻¹ * A ≤ ε by simpa [div_eq_inv_mul] using hloss]
  have hp : h ^ b ≤ r ^ (1 - ε) := by
    unfold h
    rw [← Real.rpow_mul hr.le]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr₁ he
  calc
    X ≤ C * (a / h ^ A + B * h ^ b) := hscale h hh hh₁
    _ = 2 * C * B * h ^ b := by rw [hterm]; ring
    _ ≤ 2 * C * B * r ^ (1 - ε) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by
      conv_lhs => rw [← hBpow]
      ring

public abbrev Arg (d : ℕ) := Point d × ℝ

private theorem cellMeasurable (d : ℕ) : MeasurableSet (cell d) := by
  rw [show cell d = ⋂ i : Fin d, {x : Point d | x i ∈ Ico (0 : ℝ) 1} by
    ext x; simp [cell]]
  exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage
    (PiLp.continuous_apply 2 _ i).measurable

private def box (d : ℕ) (T : ℝ) : Set (Arg d) := cell d ×ˢ Ioo T (T + 1)

private theorem slabMeasure (d : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    (cylinderMeasure d).restrict {z | T < z.2 ∧ z.2 < T + 1} =
      volume.restrict (box d T) := by
  have hs : {z : Arg d | T < z.2 ∧ z.2 < T + 1} = univ ×ˢ Ioo T (T + 1) := by
    ext z; simp
  rw [cylinderMeasure, torus, Measure.prod_restrict, hs, ← Measure.volume_eq_prod,
    Measure.restrict_restrict (MeasurableSet.univ.prod measurableSet_Ioo)]
  congr 1
  ext z
  simp only [box, mem_inter_iff, mem_prod, mem_univ, true_and, mem_Ioi, mem_Ioo]
  have hp : T < z.2 → 0 < z.2 := fun h => hT.trans_lt h
  tauto

private theorem boxMeasure (d : ℕ) (T : ℝ) :
    volume (box d T) = 1 := by
  have hc : volume (cell d) = 1 := by
    simpa [torus] using (TorusQuotientMeasure.proof d).2
  rw [box, Measure.volume_eq_prod, Measure.prod_prod, hc, Real.volume_Ioo]
  norm_num

private def contract {d : ℕ} (θ : Point d) (t c : ℝ) (z : Arg d) : Arg d :=
  ((1 - c) • θ, t) + c • z

private theorem contractMap {d : ℕ} (θ : Point d) (t : ℝ) {c : ℝ} (hc : 0 < c) :
    Measure.map (contract θ t c) volume =
      ENNReal.ofReal ((c ^ (d + 1))⁻¹) • (volume : Measure (Arg d)) := by
  let _ : (volume : Measure (Arg d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  change Measure.map ((fun z : Arg d => ((1 - c) • θ, t) + z) ∘ (c • ·)) volume = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_addHaar_smul _ hc.ne', Measure.map_smul _ (by fun_prop),
    (measurePreserving_add_left volume ((1 - c) • θ, t)).map_eq]
  simp [Module.finrank_prod, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hc.le _))]

private theorem contractMapsTo {d : ℕ} {θ : Point d} (hθ : θ ∈ cell d)
    {t T c : ℝ} (ht : T ≤ t) (ht' : t ≤ T + 1 / 2) (hc : 0 < c) (hc' : c ≤ 1 / 2) :
    MapsTo (contract θ t c) (box d 0) (box d T) := by
  rintro ⟨η, s⟩ ⟨hη, hs⟩
  refine ⟨?_, ?_⟩
  · intro i
    have h1 := hθ i
    have h2 := hη i
    change (1 - c) * θ i + c * η i ∈ Ico (0 : ℝ) 1
    constructor
    · exact add_nonneg (mul_nonneg (by linarith) h1.1) (mul_nonneg hc.le h2.1)
    · nlinarith [mul_lt_mul_of_pos_left h1.2 (show 0 < 1 - c by linarith),
        mul_lt_mul_of_pos_left h2.2 hc]
  · change t + c * s ∈ Ioo T (T + 1)
    constructor
    · linarith [mul_pos hc hs.1]
    · nlinarith [mul_lt_mul_of_pos_left hs.2 hc]

private theorem contractMeasure {d : ℕ} {θ : Point d} (hθ : θ ∈ cell d)
    {t T c : ℝ} (ht : T ≤ t) (ht' : t ≤ T + 1 / 2) (hc : 0 < c) (hc' : c ≤ 1 / 2) :
    Measure.map (contract θ t c) (volume.restrict (box d 0)) ≤
      ENNReal.ofReal ((c ^ (d + 1))⁻¹) • volume.restrict (box d T) := by
  have hm : Measurable (contract θ t c) := by unfold contract; fun_prop
  have hB : MeasurableSet (box d T) := (cellMeasurable d).prod measurableSet_Ioo
  calc
    _ ≤ Measure.map (contract θ t c) (volume.restrict (contract θ t c ⁻¹' box d T)) :=
      Measure.map_mono (Measure.restrict_mono (contractMapsTo hθ ht ht' hc hc') le_rfl) hm
    _ = _ := by rw [← Measure.restrict_map hm hB, contractMap θ t hc, Measure.restrict_smul]


private theorem contractL1 {d : ℕ} {F : Type} [NormedAddCommGroup F]
    {f : Arg d → F} {θ : Point d} (hθ : θ ∈ cell d)
    {t T c a : ℝ} (ht : T ≤ t) (ht' : t ≤ T + 1 / 2) (hc : 0 < c) (hc' : c ≤ 1 / 2)
    (hf : MemLp f 2 (volume.restrict (box d T))) (ha : 0 ≤ a)
    (hfa : (∫ z in box d T, ‖f z‖ ^ 2) ≤ a ^ 2) :
    IntegrableOn (fun z => ‖f (contract θ t c z)‖) (box d 0) ∧
      (∫ z in box d 0, ‖f (contract θ t c z)‖) ≤ (c ^ (d + 1))⁻¹ * a := by
  let μ : Measure (Arg d) := volume.restrict (box d 0)
  let ν : Measure (Arg d) := volume.restrict (box d T)
  let D : ℝ := (c ^ (d + 1))⁻¹
  have hD : 0 ≤ D := by positivity
  have hD₁ : 1 ≤ D := one_le_inv₀ (pow_pos hc _) |>.2
    (pow_le_one₀ hc.le (by linarith))
  have hmap := contractMeasure hθ ht ht' hc hc'
  have hm : Measurable (contract θ t c) := by unfold contract; fun_prop
  have hfp : MemLp f 2 (Measure.map (contract θ t c) μ) :=
    (hf.smul_measure ENNReal.ofReal_ne_top).mono_measure hmap
  have hcomp := hfp.comp_of_map hm.aemeasurable
  have hμ : μ univ = 1 := by simp [μ, boxMeasure]
  let _ : IsFiniteMeasure μ := ⟨by rw [hμ]; simp⟩
  have hi : Integrable (fun z => ‖f (contract θ t c z)‖) μ :=
    hcomp.norm.integrable (by simp)
  refine ⟨hi, ?_⟩
  have hsq : (∫ z, ‖f (contract θ t c z)‖ ^ 2 ∂μ) ≤ D * a ^ 2 := by
    rw [← integral_map hm.aemeasurable
      ((memLp_two_iff_integrable_sq_norm hfp.aestronglyMeasurable).1 hfp).aestronglyMeasurable]
    refine (integral_mono_measure hmap (ae_of_all _ fun _ => sq_nonneg _)
      ?_).trans ?_
    · exact ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf).smul_measure
        ENNReal.ofReal_ne_top
    · rw [integral_smul_measure, ENNReal.toReal_ofReal hD, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left hfa hD
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f := fun z => ‖f (contract θ t c z)‖) (g := fun _ => 1)
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => zero_le_one)
    (by simpa using hcomp.norm) (memLp_const (1 : ℝ))
  have hh : (∫ z, ‖f (contract θ t c z)‖ ∂μ) ≤ Real.sqrt (∫ z, ‖f (contract θ t c z)‖ ^ 2 ∂μ) := by
    rw [Real.sqrt_eq_rpow]
    simpa [Real.rpow_two, measureReal_def, hμ] using hholder
  refine hh.trans ((Real.sqrt_le_sqrt hsq).trans ?_)
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (mul_nonneg hD ha)
  rw [Real.sq_sqrt (by positivity), mul_pow]
  nlinarith [mul_nonneg (mul_nonneg hD (sub_nonneg.mpr hD₁)) (sq_nonneg a)]

private theorem vecNormSum {ι : Type} [Fintype ι] (x : Vec ι) : ‖x‖ ≤ ∑ i, |x i| := by
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _

private theorem boxDirectionBound {d : ℕ} {θ η : Point d} (hθ : θ ∈ cell d)
    (hη : η ∈ cell d) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ‖((η - θ, s) : Arg d)‖ ≤ (d : ℝ) + 1 := by
  rw [Prod.norm_def, max_le_iff]
  constructor
  · refine (vecNormSum _).trans ?_
    calc
      _ ≤ ∑ i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        change |η i - θ i| ≤ 1
        exact abs_le.mpr ⟨by linarith [(hη i).1, (hθ i).2], by linarith [(hη i).2, (hθ i).1]⟩
      _ ≤ _ := by simp
  · rw [Real.norm_eq_abs, abs_of_pos hs.1]
    linarith [hs.2, Nat.cast_nonneg (α := ℝ) d]

private theorem normJetIterated {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (r k : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ k (iteratedFDeriv ℝ r f) x‖ =
      ‖iteratedFDeriv ℝ (k + r) f x‖ := by
  induction k generalizing r with
  | zero => rw [norm_iteratedFDeriv_zero, Nat.zero_add]
  | succ k ih =>
    rw [← norm_iteratedFDeriv_fderiv, fderiv_iteratedFDeriv]
    rw [LinearIsometryEquiv.norm_iteratedFDeriv_comp_left]
    rw [ih (r + 1), show k + (r + 1) = k + 1 + r by omega]


private theorem valueScale {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (d k : ℕ) :
    ∃ C > 0, ∀ (f : Arg d → F) (T B a : ℝ), 0 ≤ T → 0 ≤ B → 0 ≤ a →
    (∀ z : Arg d, 0 ≤ z.2 → ContDiffAt ℝ ∞ f z) →
    (∀ z : Arg d, 0 ≤ z.2 → ‖iteratedFDeriv ℝ (k + 1) f z‖ ≤ B) →
    (∀ t ≥ 0, Periodic (fun θ => f (θ, t))) →
    MemLp f 2 (volume.restrict (box d T)) →
    (∫ z in box d T, ‖f z‖ ^ 2) ≤ a ^ 2 →
    ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ θ t, T ≤ t → t ≤ T + 1 / 2 →
      ‖f (θ, t)‖ ≤ C * (a / h ^ (d + 1) + B * h ^ (k + 1)) := by
  obtain ⟨w, hw⟩ := taylorRecovery (E := Arg d) (F := F) k (0 : Fin (k + 1))
  let K : ℝ := 2 * (k + 1)
  let D : ℝ := d + 1
  let C : ℝ := 1 + (∑ i, |w i|) * (K ^ (d + 1) + D ^ (k + 1))
  have hK : 0 < K := by dsimp [K]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro f T B a hT hB ha hf hhigh hp hmem hfa h hh hh₁ θ t ht ht'
  obtain ⟨θ', hθ', z, hθ⟩ := TorusCellRepresentative.proof d θ
  rw [hθ, show f (θ' + lattice z, t) = f (θ', t) from hp t (hT.trans ht) θ' z]
  let c : Fin (k + 1) → ℝ := fun i => ((i.val : ℝ) + 1) * h / K
  have hc i : 0 < c i := by dsimp [c]; positivity
  have hck i : c i ≤ h / 2 := by
    have hi : (i.val : ℝ) + 1 ≤ k + 1 := by exact_mod_cast i.isLt
    unfold c K
    apply (div_le_iff₀ hK).2
    nlinarith [mul_le_mul_of_nonneg_right hi hh.le]
  have hc' i : c i ≤ 1 / 2 := (hck i).trans (by linarith)
  have hcl i : h / K ≤ c i := by
    apply (div_le_div_iff_of_pos_right hK).2
    unfold c at *
    nlinarith [Nat.cast_nonneg (α := ℝ) i.val]
  have hi (i : Fin (k + 1)) := contractL1 hθ' ht ht' (hc i) (hc' i) hmem ha hfa
  have hl i : (∫ z in box d 0, ‖f (contract θ' t (c i) z)‖) ≤
      K ^ (d + 1) * (a / h ^ (d + 1)) := by
    refine (hi i).2.trans ?_
    calc
      _ ≤ ((h / K) ^ (d + 1))⁻¹ * a := mul_le_mul_of_nonneg_right
        (inv_anti₀ (pow_pos (div_pos hh hK) _) (pow_le_pow_left₀ (div_nonneg hh.le hK.le) (hcl i) _)) ha
      _ = _ := by rw [div_pow, inv_div]; ring
  have hpoint (z : Arg d) (hz : z ∈ box d 0) : ‖f (θ', t)‖ ≤
      ∑ i, |w i| * (‖f (contract θ' t (c i) z)‖ + B * (D * h) ^ (k + 1)) := by
    let y : Arg d := (h / K) • (z.1 - θ', z.2)
    have hsample (i : Fin (k + 1)) :
        (θ', t) + ((i.val : ℝ) + 1) • y = contract θ' t (c i) z := by
      apply Prod.ext
      · change θ' + ((i.val : ℝ) + 1) • ((h / K) • (z.1 - θ')) =
          (1 - c i) • θ' + c i • z.1
        rw [smul_smul, smul_sub, sub_smul, one_smul]
        have heq : ((i.val : ℝ) + 1) * (h / K) = c i := by unfold c; ring
        rw [heq]; abel
      · change t + ((i.val : ℝ) + 1) * (h / K * z.2) = t + c i * z.2
        unfold c
        ring
    have hdepth (i : Fin (k + 1)) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        0 ≤ ((θ', t) + s • (((i.val : ℝ) + 1) • y)).2 := by
      change 0 ≤ t + s * (((i.val : ℝ) + 1) * ((h / K) * z.2))
      exact add_nonneg (hT.trans ht) (mul_nonneg hs.1 (mul_nonneg (by positivity)
        (mul_nonneg (div_nonneg hh.le hK.le) hz.2.1.le)))
    have hrec := hw f (θ', t) y B hB (fun i s hs => hf _ (hdepth i s hs))
      (fun i s hs => hhigh _ (hdepth i s hs))
    simp only [Fin.val_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
      hsample] at hrec
    refine hrec.trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (add_le_add le_rfl ?_) (abs_nonneg _))
    apply mul_le_mul_of_nonneg_left _ hB
    apply pow_le_pow_left₀ (norm_nonneg _) _ _
    have heq : ((i.val : ℝ) + 1) • y = c i • (z.1 - θ', z.2) := by
      unfold y c
      rw [smul_smul, ← mul_div_assoc]
    rw [heq, norm_smul, Real.norm_of_nonneg (hc i).le]
    exact (mul_le_mul ((hck i).trans (by linarith)) (boxDirectionBound hθ' hz.1 (by simpa only [zero_add] using hz.2))
      (norm_nonneg _) hh.le).trans_eq (mul_comm h D)
  let μ : Measure (Arg d) := volume.restrict (box d 0)
  have hμ : μ univ = 1 := by simp [μ, boxMeasure]
  let _ : IsFiniteMeasure μ := ⟨by rw [hμ]; simp⟩
  have hI (i : Fin (k + 1)) :
      Integrable (fun z => |w i| * (‖f (contract θ' t (c i) z)‖ + B * (D * h) ^ (k + 1))) μ :=
    ((hi i).1.add (integrable_const _)).const_mul _
  have hInt := integral_mono_ae (integrable_const (‖f (θ', t)‖))
    (integrable_finsetSum _ (fun i _ => hI i))
    (by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure (Arg d))) ((cellMeasurable d).prod measurableSet_Ioo)] with z hz
      exact hpoint z hz)
  change (∫ _ : Arg d, ‖f (θ', t)‖ ∂μ) ≤
    ∫ z, ∑ i, |w i| * (‖f (contract θ' t (c i) z)‖ + B * (D * h) ^ (k + 1)) ∂μ at hInt
  rw [integral_const, measureReal_def, hμ, ENNReal.toReal_one, one_smul,
    integral_finsetSum _ (fun i _ => hI i)] at hInt
  have hterm (i : Fin (k + 1)) :
      (∫ z, |w i| * (‖f (contract θ' t (c i) z)‖ + B * (D * h) ^ (k + 1)) ∂μ) ≤
        |w i| * (K ^ (d + 1) * (a / h ^ (d + 1)) + D ^ (k + 1) * (B * h ^ (k + 1))) := by
    rw [integral_const_mul, integral_add (hi i).1 (integrable_const _),
      integral_const, measureReal_def, hμ, ENNReal.toReal_one, one_smul]
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact add_le_add (hl i) (le_of_eq (by ring))
  refine hInt.trans ((Finset.sum_le_sum fun i _ => hterm i).trans ?_)
  rw [← Finset.sum_mul]
  dsimp [C]
  have h1 : 0 ≤ a / h ^ (d + 1) := by positivity
  have h2 : 0 ≤ B * h ^ (k + 1) := by positivity
  have h3 : 0 ≤ ∑ i, |w i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  nlinarith [mul_nonneg h1 (mul_nonneg h3 (pow_nonneg hD (k + 1))),
    mul_nonneg h2 (mul_nonneg h3 (pow_nonneg hK.le (d + 1)))]


private theorem derivativeScale {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (d k : ℕ) (hk : 1 ≤ k) {b : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1) :
    ∃ C > 0, ∀ (f : Arg d → F) (T S B L : ℝ), 0 ≤ T → 0 ≤ B → 0 ≤ L →
      (∀ z : Arg d, 0 ≤ z.2 → ContDiffAt ℝ ∞ f z) →
      (∀ z : Arg d, 0 ≤ z.2 → ‖iteratedFDeriv ℝ (k + 1) f z‖ ≤ B) →
      (∀ θ t, T ≤ t → t ≤ S → ‖f (θ,t)‖ ≤ L) →
      ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ θ t, T ≤ t → t + b ≤ S →
        ‖fderiv ℝ f (θ,t)‖ ≤ C / h * (L + B * h ^ (k + 1)) := by
  let j : Fin (k + 1) := ⟨1, by omega⟩
  obtain ⟨w, hw⟩ := taylorRecovery (E := Arg d) (F := F) k j
  let K : ℝ := k + 1
  let C : ℝ := (K / b) * (1 + ∑ i, |w i|)
  have hK : 0 < K := by dsimp [K]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro f T S B L hT hB hL hf hhigh hlo h hh hh₁ θ t ht ht'
  let D := fderiv ℝ f (θ,t)
  let c := h * b / K
  have hc : 0 < c := by positivity
  have hdir (u : Arg d) (hu : ‖u‖ ≤ 1) (hup : 0 ≤ u.2) :
      ‖D u‖ ≤ C / h * (L + B * h ^ (k + 1)) := by
    let y := c • u
    have hsamp (i : Fin (k + 1)) : 0 ≤ ((i.val : ℝ) + 1) * c ∧
        ((i.val : ℝ) + 1) * c ≤ h * b := by
      have hi : (i.val : ℝ) + 1 ≤ K := by dsimp [K]; exact_mod_cast i.isLt
      constructor
      · positivity
      · rw [show ((i.val : ℝ) + 1) * c = ((i.val : ℝ) + 1) / K * (h * b) by dsimp [c]; ring]
        exact mul_le_of_le_one_left (by positivity) ((div_le_iff₀ hK).2 (by simpa using hi))
    have htime (i : Fin (k + 1)) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        T ≤ ((θ,t) + s • (((i.val : ℝ) + 1) • y)).2 ∧
          ((θ,t) + s • (((i.val : ℝ) + 1) • y)).2 ≤ S := by
      have hu₂ : u.2 ≤ 1 := (le_abs_self _).trans ((show ‖u.2‖ ≤ ‖u‖ from norm_snd_le u).trans hu)
      have hsamp' := hsamp i
      change T ≤ t + s * (((i.val : ℝ) + 1) * (c * u.2)) ∧
        t + s * (((i.val : ℝ) + 1) * (c * u.2)) ≤ S
      constructor
      · exact ht.trans (le_add_of_nonneg_right (mul_nonneg hs.1 (mul_nonneg (by positivity) (mul_nonneg hc.le hup))))
      · have h1 : ((i.val : ℝ) + 1) * (c * u.2) ≤ h * b := by
          rw [← mul_assoc]
          exact (mul_le_of_le_one_right hsamp'.1 hu₂).trans hsamp'.2
        have h2 : s * (((i.val : ℝ) + 1) * (c * u.2)) ≤ b :=
          (mul_le_of_le_one_left (by positivity) hs.2).trans (h1.trans
            (mul_le_of_le_one_left hb.le hh₁))
        linarith
    have hrec := hw f (θ,t) y B hB
      (fun i s hs => hf _ (hT.trans (htime i s hs).1))
      (fun i s hs => hhigh _ (hT.trans (htime i s hs).1))
    have hrec' : c * ‖D u‖ ≤ ∑ i, |w i| *
        (‖f ((θ,t) + ((i.val : ℝ) + 1) • y)‖ +
          B * ‖((i.val : ℝ) + 1) • y‖ ^ (k + 1)) := by
      change ‖((1 : ℕ).factorial : ℝ)⁻¹ • iteratedFDeriv ℝ 1 f (θ,t) (fun _ => y)‖ ≤ _ at hrec
      simpa [D, y, norm_smul, Real.norm_of_nonneg hc.le] using hrec
    have hterm (i : Fin (k + 1)) :
        ‖f ((θ,t) + ((i.val : ℝ) + 1) • y)‖ +
          B * ‖((i.val : ℝ) + 1) • y‖ ^ (k + 1) ≤ L + B * h ^ (k + 1) := by
      have htime' := htime i 1 (by simp)
      rw [one_smul] at htime'
      apply add_le_add (hlo _ _ htime'.1 htime'.2)
      apply mul_le_mul_of_nonneg_left _ hB
      apply pow_le_pow_left₀ (norm_nonneg _) _ _
      unfold y
      rw [smul_smul, norm_smul, Real.norm_of_nonneg (hsamp i).1]
      exact (mul_le_of_le_one_right (hsamp i).1 hu).trans
        ((hsamp i).2.trans (mul_le_of_le_one_right hh.le hb₁))
    have hsum := hrec'.trans (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hterm i) (abs_nonneg _))
    rw [← Finset.sum_mul] at hsum
    apply (le_of_mul_le_mul_left ?_ hc)
    have hcalc : c * (C / h) = 1 + ∑ i, |w i| := by
      dsimp [c, C]; field_simp
    rw [← mul_assoc, hcalc]
    exact hsum.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hdir' (u : Arg d) (hu : ‖u‖ ≤ 1) :
      ‖D u‖ ≤ C / h * (L + B * h ^ (k + 1)) := by
    by_cases hup : 0 ≤ u.2
    · exact hdir u hu hup
    · have hh := hdir (-u) (by simpa using hu) (by simpa using le_of_not_ge hup)
      simpa only [map_neg, norm_neg] using hh
  change ‖D‖ ≤ _
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  by_cases hu : u = 0
  · simp [hu]
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hnorm : ‖‖u‖⁻¹ • u‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  have hx := hdir' (‖u‖⁻¹ • u) hnorm
  rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_eq_div] at hx
  exact (div_le_iff₀ hn).1 hx


private theorem jetScale {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (d k j A : ℕ) (hk : 1 ≤ k) (hj : j ≤ k + 1) {b : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1) :
    ∃ C > 0, ∀ (f : Arg d → F) (T S B a h : ℝ), 0 ≤ T → 0 ≤ B → 0 ≤ a →
      0 < h → h ≤ 1 →
      (∀ z : Arg d, 0 ≤ z.2 → ContDiffAt ℝ ∞ f z) →
      (∀ r ≤ k + 1 + j, ∀ z : Arg d, 0 ≤ z.2 → ‖iteratedFDeriv ℝ r f z‖ ≤ B) →
      (∀ θ t, T ≤ t → t ≤ S → ‖f (θ,t)‖ ≤ a / h ^ A + B * h ^ (k + 1)) →
      ∀ θ t, T ≤ t → t + j * b ≤ S →
        ‖iteratedFDeriv ℝ j f (θ,t)‖ ≤ C * (a / h ^ (A + j) + B * h ^ (k + 1 - j)) := by
  induction j with
  | zero =>
    refine ⟨1, one_pos, ?_⟩
    intro f T S B a h hT hB ha hh hh₁ hf hhigh hlo θ t ht ht'
    rw [norm_iteratedFDeriv_zero, Nat.add_zero, Nat.sub_zero, one_mul]
    exact hlo θ t ht (by simpa using ht')
  | succ j ih =>
    obtain ⟨C₁, hC₁, hprev⟩ := ih (by omega)
    obtain ⟨C₂, hC₂, hnext⟩ := derivativeScale (F := (Arg d) [×j]→L[ℝ] F) d k hk hb hb₁
    refine ⟨C₂ * (C₁ + 1), by positivity, ?_⟩
    intro f T S B a h hT hB ha hh hh₁ hf hhigh hlo θ t ht ht'
    let g := iteratedFDeriv ℝ j f
    let S' := S - j * b
    let L := C₁ * (a / h ^ (A + j) + B * h ^ (k + 1 - j))
    have hL : 0 ≤ L := by dsimp [L]; positivity
    have hg (z : Arg d) (hz : 0 ≤ z.2) : ContDiffAt ℝ ∞ g z :=
      (hf z hz).iteratedFDeriv_right (i := j) (m := ∞) (by simp)
    have hB' (z : Arg d) (hz : 0 ≤ z.2) : ‖iteratedFDeriv ℝ (k + 1) g z‖ ≤ B := by
      unfold g
      rw [normJetIterated]
      exact hhigh _ (by omega) z hz
    have hlow θ' t' (ht₁ : T ≤ t') (ht₂ : t' ≤ S') : ‖g (θ',t')‖ ≤ L :=
      hprev f T S B a h hT hB ha hh hh₁ hf
        (fun r hr z hz => hhigh r (by omega) z hz) hlo θ' t' ht₁
        (by dsimp [S'] at ht₂; linarith)
    have ht'' : t + b ≤ S' := by
      dsimp [S']
      push_cast at ht'
      linarith
    have hn := hnext g T S' B L hT hB hL hg hB' hlow h hh hh₁ θ t ht ht''
    rw [show ‖fderiv ℝ g (θ,t)‖ = ‖iteratedFDeriv ℝ (j + 1) f (θ,t)‖ from
      norm_fderiv_iteratedFDeriv] at hn
    refine hn.trans ?_
    let X := a / h ^ (A + j)
    let Y := B * h ^ (k + 1 - j)
    have hX : 0 ≤ X := by dsimp [X]; positivity
    have hY : 0 ≤ Y := by dsimp [Y]; positivity
    have hy : B * h ^ (k + 1) ≤ Y := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hh.le hh₁ (Nat.sub_le _ _)) hB
    calc
      _ ≤ C₂ / h * ((C₁ + 1) * (X + Y)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        dsimp [L]
        change C₁ * (X + Y) + B * h ^ (k + 1) ≤ (C₁ + 1) * (X + Y)
        linarith
      _ = _ := by
        have he₁ : h ^ (A + (j + 1)) = h ^ (A + j) * h := by rw [← pow_succ, Nat.add_assoc]
        have he₂ : h ^ (k + 1 - j) = h ^ (k + 1 - (j + 1)) * h := by
          rw [← pow_succ]
          congr 1
          omega
        dsimp [X, Y]
        rw [he₁, he₂]
        field_simp


/-- One-sided Taylor interpolation, SZ17 L753–774. The scale of the
Taylor formula is common to all the first-derivative steps. -/
public theorem slabEstimate {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (d j k : ℕ) (hk : 1 ≤ k) (hj : j < k + 1) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1)
    (hloss : ((d + 1 + j : ℕ) : ℝ) /
      (((d + 1 + j : ℕ) : ℝ) + ((k + 1 - j : ℕ) : ℝ)) ≤ ε)
    (hloss' : (j : ℝ) / ((j : ℝ) + ((k + 1 - j : ℕ) : ℝ)) ≤ ε) :
    ∃ C > 0, ∀ (f : Arg d → F) (T B a : ℝ), 0 ≤ T → 0 ≤ B → 0 ≤ a →
      (∀ z : Arg d, 0 ≤ z.2 → ContDiffAt ℝ ∞ f z) →
      (∀ r ≤ k + 1 + j, ∀ z : Arg d, 0 ≤ z.2 → ‖iteratedFDeriv ℝ r f z‖ ≤ B) →
      (∀ t ≥ 0, Periodic (fun θ => f (θ, t))) →
      MemLp f 2 ((cylinderMeasure d).restrict {z | T < z.2 ∧ z.2 < T + 1}) →
      (∫ z, ‖f z‖ ^ 2 ∂((cylinderMeasure d).restrict {z | T < z.2 ∧ z.2 < T + 1})) ≤ a ^ 2 →
      (∀ θ, ‖iteratedFDeriv ℝ j f (θ, T)‖ ≤ C * a ^ (1 - ε) * B ^ ε) ∧
      ∀ L : ℝ, 0 ≤ L →
        (∀ θ t, T ≤ t → t ≤ T + 1 → ‖f (θ,t)‖ ≤ L) →
        ∀ θ, ‖iteratedFDeriv ℝ j f (θ, T)‖ ≤ C * L ^ (1 - ε) * B ^ ε := by
  let b : ℝ := 1 / (2 * (j + 1))
  have hb : 0 < b := by dsimp [b]; positivity
  have hb₁ : b ≤ 1 := by
    dsimp [b]
    apply (div_le_iff₀ (by positivity)).2
    have h := Nat.cast_nonneg (α := ℝ) j
    linarith
  obtain ⟨C₀, hC₀, hval⟩ := valueScale (F := F) d k
  obtain ⟨C₁, hC₁, hjet⟩ := jetScale (F := F) d k j (d + 1) hk hj.le hb hb₁
  obtain ⟨C₂, hC₂, hjet'⟩ := jetScale (F := F) d k j 0 hk hj.le hb hb₁
  let D := 1 + C₀
  let C := 1 + C₁ * D + C₂
  have hD : 1 ≤ D := by dsimp [D]; linarith
  have hC : 0 < C := by dsimp [C, D]; positivity
  refine ⟨2 * C, by positivity, ?_⟩
  intro f T B a hT hB ha hf hhigh hp hmem hfa
  have hmem' := hmem
  rw [slabMeasure d hT] at hmem' hfa
  have hdepth : T + (j : ℝ) * b ≤ T + 1 / 2 := by
    dsimp [b]
    have h : 0 < 2 * ((j : ℝ) + 1) := by positivity
    have h' : (j : ℝ) / (2 * ((j : ℝ) + 1)) ≤ 1 / 2 :=
      (div_le_iff₀ h).2 (by linarith)
    linarith only [h', show (j : ℝ) * (1 / (2 * ((j : ℝ) + 1))) =
      (j : ℝ) / (2 * ((j : ℝ) + 1)) by ring]
  have hpos : 0 < ((k + 1 - j : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hj
  have hCge : 1 ≤ C := by
    dsimp [C]
    linarith [mul_nonneg hC₁.le (show 0 ≤ D by linarith), hC₂.le]
  have hunif θ : ‖iteratedFDeriv ℝ j f (θ,T)‖ ≤ C * B :=
    (hhigh j (by omega) _ hT).trans (le_mul_of_one_le_left hB hCge)
  constructor
  · intro θ
    apply slabOptimize hC ha hB (by positivity) hpos hε hε₁ hloss (hunif θ)
    intro h hh hh₁
    simp only [Real.rpow_natCast]
    have hval' θ' t' (ht : T ≤ t') (ht' : t' ≤ T + 1 / 2) :
        ‖f (θ',t')‖ ≤ (D * a) / h ^ (d + 1) + (D * B) * h ^ (k + 1) := by
      refine (hval f T B a hT hB ha hf (hhigh (k + 1) (by omega)) hp hmem' hfa h hh hh₁ θ' t' ht ht').trans ?_
      have hpos' : 0 ≤ a / h ^ (d + 1) + B * h ^ (k + 1) := by positivity
      calc
        _ ≤ D * (a / h ^ (d + 1) + B * h ^ (k + 1)) :=
          mul_le_mul_of_nonneg_right (by dsimp [D]; linarith) hpos'
        _ = _ := by ring
    have hj' := hjet f T (T + 1 / 2) (D * B) (D * a) h hT (by positivity) (by positivity)
      hh hh₁ hf (fun r hr z hz => (hhigh r hr z hz).trans (le_mul_of_one_le_left hB hD))
      hval' θ T le_rfl hdepth
    refine hj'.trans ?_
    calc
      _ = C₁ * D * (a / h ^ (d + 1 + j) + B * h ^ (k + 1 - j)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [hC₂.le]) (by positivity)
  · intro L hL hlo θ
    apply slabOptimize hC hL hB (Nat.cast_nonneg j) hpos hε hε₁ hloss' (hunif θ)
    intro h hh hh₁
    simp only [Real.rpow_natCast]
    have hj' := hjet' f T (T + 1 / 2) B L h hT hB hL hh hh₁ hf hhigh
      (fun θ' t' ht ht' => (hlo θ' t' ht (ht'.trans (by linarith))).trans
        (by simp only [pow_zero, div_one]; exact le_add_of_nonneg_right (by positivity)))
      θ T le_rfl hdepth
    rw [Nat.zero_add] at hj'
    have hC₂' : C₂ ≤ C := by
      dsimp [C]
      linarith [mul_nonneg hC₁.le (show 0 ≤ D by linarith)]
    exact hj'.trans (mul_le_mul_of_nonneg_right hC₂' (by positivity))

end BoundaryLayers.SlabAux

namespace BoundaryLayers
open TailAux
variable {d m : ℕ}
private theorem uniformJet (hslab : LiftGradSlab.Stmt) (d m R : ℕ) :
    ∃ D > 0, ∀ (n : Point d) (v : LiftFunction d m), LiftClass n v →
      ∀ B : ℝ, 0 ≤ B → liftGradJet n v (R + d + 3) ≤ B →
      ∀ r ≤ R, ∀ i θ t, 0 ≤ t → ‖iteratedFDeriv ℝ r (liftDeriv n i v) (θ,t)‖ ≤ D * B := by
  classical
  choose C hC hsl using fun r => hslab d r m
  let D : ℝ := 1 + ∑ r : Fin (R + 1), C r.val
  have hsum : 0 ≤ ∑ r : Fin (R + 1), C r.val := Finset.sum_nonneg fun r _ => (hC r.val).le
  refine ⟨D, by dsimp [D]; linarith, ?_⟩
  intro n v hv B hB₀ hB r hr i θ t ht
  have hjet := (jetMono (n := n) v (show r + d + 3 ≤ R + d + 3 by omega)).trans hB
  have hCr : C r ≤ D := by
    let a : Fin (R + 1) := ⟨r, by omega⟩
    have hle : C r ≤ ∑ q : Fin (R + 1), C q.val :=
      Finset.single_le_sum (f := fun q : Fin (R + 1) => C q.val)
        (fun q _ => (hC q.val).le) (Finset.mem_univ a)
    dsimp [D]; linarith
  exact (((hsl r n v hv).1 i θ t ht).trans (mul_le_mul_of_nonneg_left hjet (hC r).le)).trans
    (mul_le_mul_of_nonneg_right hCr hB₀)

private theorem slabRowEnergy {n : Point d} {v : LiftFunction d m} (hv : LiftClass n v)
    (μ : Measure (Point d × ℝ)) (hμ : μ ≤ cylinderMeasure d) (i : Fin d) :
    MemLp (liftDeriv n i v) 2 μ ∧
      (∫ z, ‖liftDeriv n i v z‖ ^ 2 ∂μ) ≤ normLp 2 μ (grad (n := n) v) ^ 2 := by
  have hW := (gradMem hv).mono_measure hμ
  have hr : MemLp (liftDeriv n i v) 2 μ :=
    MemLp.of_eval_piLp fun α => hW.eval_piLp (i, α)
  refine ⟨hr, ?_⟩
  rw [normLpTwoSq hW]
  refine integral_mono ((memLp_two_iff_integrable_sq_norm hr.aestronglyMeasurable).1 hr)
    ((memLp_two_iff_integrable_sq_norm hW.aestronglyMeasurable).1 hW) fun z => ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  change (∑ α : Fin m, ‖liftDeriv n i v z α‖ ^ 2) ≤
    ∑ j : Fin d, ∑ α : Fin m, ‖liftDeriv n j v z α‖ ^ 2
  exact Finset.single_le_sum (f := fun j : Fin d => ∑ α : Fin m, ‖liftDeriv n j v z α‖ ^ 2)
    (fun j _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- SZ17 L753–774. One-sided Taylor interpolation with order chosen
using only the spatial dimension, jet order, and interpolation loss. -/
public theorem LiftSlabInterpolation.of_inputs (hslab : LiftGradSlab.Stmt) :
    LiftSlabInterpolation.Stmt := by
  intro d j ε hε hε₁
  obtain ⟨k, hk⟩ := exists_nat_gt (((d + 1 + j : ℕ) : ℝ) / ε + j + 1)
  have hlarge : ((d + 1 + j : ℕ) : ℝ) / ε < k := by
    have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have hk₁ : 1 ≤ k := by
    have hn : 0 ≤ ((d + 1 + j : ℕ) : ℝ) / ε := by positivity
    have h : (1 : ℝ) < k := by linarith [Nat.cast_nonneg (α := ℝ) j]
    exact_mod_cast h.le
  have hj : j < k + 1 := by
    have hn : 0 ≤ ((d + 1 + j : ℕ) : ℝ) / ε := by positivity
    have h : (j : ℝ) < k + 1 := by linarith
    exact_mod_cast h
  have hlarge' : ((d + 1 + j : ℕ) : ℝ) < ε * k := by
    have := (div_lt_iff₀ hε).1 hlarge
    linarith
  have heq : (j : ℝ) + ((k + 1 - j : ℕ) : ℝ) = k + 1 := by
    exact_mod_cast Nat.add_sub_of_le hj.le
  have hloss : ((d + 1 + j : ℕ) : ℝ) /
      (((d + 1 + j : ℕ) : ℝ) + ((k + 1 - j : ℕ) : ℝ)) ≤ ε := by
    apply (div_le_iff₀ (by positivity)).2
    have hj' : (j : ℝ) ≤ ((d + 1 + j : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left j (d+1)
    nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hj')]
  have hloss' : (j : ℝ) / ((j : ℝ) + ((k + 1 - j : ℕ) : ℝ)) ≤ ε := by
    rw [heq]
    apply (div_le_iff₀ (by positivity)).2
    have hj' : (j : ℝ) ≤ ((d + 1 + j : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left j (d+1)
    nlinarith
  let R := k + 1 + j
  refine ⟨R + d + 3, ?_⟩
  intro m
  obtain ⟨D, hD, hjet⟩ := uniformJet hslab d m R
  obtain ⟨C, hC, hest⟩ := SlabAux.slabEstimate (F := Value m) d j k hk₁ hj hε hε₁ hloss hloss'
  refine ⟨C * D ^ ε, by positivity, ?_⟩
  intro n v hv T B hT hB₀ hB
  dsimp
  let μ := (cylinderMeasure d).restrict {z | T < z.2 ∧ z.2 < T + 1}
  let a := normLp 2 μ (grad (n := n) v)
  have hDb : 0 ≤ D * B := mul_nonneg hD.le hB₀
  have hh (i : Fin d) := hest (liftDeriv n i v) T (D * B) a hT hDb lpNorm_nonneg
    (fun z hz => nearAt (nearDirection hv.1 _) (z := z) hz)
    (fun r hr z hz => hjet n v hv B hB₀ hB r hr i z.1 z.2 hz)
    (directionPeriodic hv.1 hv.2.1 _)
    (slabRowEnergy hv μ Measure.restrict_le_self i).1
    (slabRowEnergy hv μ Measure.restrict_le_self i).2
  constructor
  · intro i θ
    have h := (hh i).1 θ
    rw [Real.mul_rpow hD.le hB₀] at h
    convert h using 1
    ring
  · intro L hL hlo i θ
    have h := (hh i).2 L hL (hlo i) θ
    rw [Real.mul_rpow hD.le hB₀] at h
    convert h using 1
    ring



end BoundaryLayers
