/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Phase.DyadicSummationAndAbstractDepthEstimate.ModulusSum
public import BoundaryLayers.Statements.Phase.Depth
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! NOTE §5, dyadic depths. -/

@[expose] public section

open MeasureTheory Set Function
open scoped ENNReal FourierTransform BigOperators

noncomputable section

namespace BoundaryLayers

private theorem central_bound {H : Type} [NormedAddCommGroup H]
    (E : ℝ → H) (hE : MemLp E 2 volume) :
    (∫ t in Ioo (-1 : ℝ) 1, ‖E t‖) ≤ Real.sqrt 2 * normLp 2 volume E := by
  let S := Ioo (-1 : ℝ) 1
  have hm : volume S = 2 := by simp [S, Real.volume_Ioo]; norm_num
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (μ := volume.restrict S) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (hE.restrict S).aestronglyMeasurable
  rw [Measure.restrict_apply_univ, hm,
    show 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = 1 / 2 by norm_num] at h
  have h' : eLpNorm E 1 (volume.restrict S) ≤ eLpNorm E 2 volume * (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) :=
    h.trans (by gcongr; exact Measure.restrict_le_self)
  have hR := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hE.eLpNorm_ne_top (by finiteness)) h'
  rw [← lpNorm_one_eq_integral_norm (hE.restrict S).aestronglyMeasurable, normLp]
  simpa [S, exponent, lpNorm, hE.aestronglyMeasurable,
    (hE.restrict S).aestronglyMeasurable, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    Real.sqrt_eq_rpow, mul_comm] using hR

private def annulus (j : ℕ) : Set ℝ :=
  {t | (2 : ℝ) ^ j ≤ |t| ∧ |t| < 2 * 2 ^ j}

private theorem annulus_cover : (⋃ j, annulus j) = (Ioo (-1 : ℝ) 1)ᶜ := by
  ext t
  simp only [mem_iUnion, annulus, mem_ofPred_eq, mem_compl_iff, mem_Ioo, ← abs_lt]
  constructor
  · rintro ⟨j, hj, _⟩
    have h : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    linarith
  · intro ht
    obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near (le_of_not_gt ht) (by norm_num : (1 : ℝ) < 2)
    exact ⟨j, hj, by simpa [pow_succ, mul_comm] using hj'⟩

private theorem annulus_measurable (j : ℕ) : MeasurableSet (annulus j) :=
  (isClosed_le continuous_const continuous_abs).measurableSet.inter
    (isOpen_lt continuous_abs continuous_const).measurableSet

private theorem annulus_disjoint : Pairwise (Disjoint on annulus) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro t hi hj
  change (2 : ℝ) ^ i ≤ |t| ∧ |t| < 2 * 2 ^ i at hi
  change (2 : ℝ) ^ j ≤ |t| ∧ |t| < 2 * 2 ^ j at hj
  rcases lt_or_gt_of_ne hij with h | h
  · have hh : (2 : ℝ) ^ (i + 1) ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) h
    rw [pow_succ] at hh
    linarith [hi.2, hj.1]
  · have hh : (2 : ℝ) ^ (j + 1) ≤ 2 ^ i := pow_le_pow_right₀ (by norm_num) h
    rw [pow_succ] at hh
    linarith [hj.2, hi.1]

private theorem modulus_nonneg (p u : ℝ) (hu : 0 ≤ u) :
    0 ≤ phaseModulus p u := le_min (Real.sqrt_nonneg _) (by positivity)

private theorem modulus_mono (p : ℝ) {u v : ℝ} (h : u ≤ v) :
    phaseModulus p u ≤ phaseModulus p v :=
  min_le_min_left _ (div_le_div_of_nonneg_right h (Real.sqrt_nonneg _))

private theorem sum_depth_modes {ι : Type} (c p : ι → ℝ) (hc : Summable c)
    (hc0 : ∀ k, 0 ≤ c k) (hp : ∀ k, 0 ≤ p k)
    (C : ℝ)
    (hmod : ∀ p : ℝ, 0 ≤ p →
      HasSum (fun j : ℕ => Real.sqrt (2 ^ j : ℝ) * phaseModulus p ((2 : ℝ) ^ j)⁻¹)
        (∑' j : ℕ, Real.sqrt (2 ^ j : ℝ) * phaseModulus p ((2 : ℝ) ^ j)⁻¹) ∧
      (∑' j : ℕ, Real.sqrt (2 ^ j : ℝ) * phaseModulus p ((2 : ℝ) ^ j)⁻¹) ≤ C) :
    let b := fun j : ℕ => ∑' k, c k *
      (Real.sqrt (2 ^ j : ℝ) * phaseModulus (p k) ((2 : ℝ) ^ j)⁻¹)
    Summable b ∧ (∑' j, b j) ≤ C * ∑' k, c k := by
  let w := fun (k : ι) (j : ℕ) => Real.sqrt (2 ^ j : ℝ) *
    phaseModulus (p k) ((2 : ℝ) ^ j)⁻¹
  have hw0 : ∀ k j, 0 ≤ w k j := fun k j =>
    mul_nonneg (Real.sqrt_nonneg _) (modulus_nonneg _ _ (by positivity))
  have hws : ∀ k, Summable (w k) := fun k => (hmod _ (hp k)).1.summable
  have hwb : ∀ k, (∑' j, w k j) ≤ C := fun k => (hmod _ (hp k)).2
  let a := fun (k : ι) (j : ℕ) => c k * w k j
  have ha0 : ∀ k j, 0 ≤ a k j := fun k j => mul_nonneg (hc0 k) (hw0 k j)
  have has : ∀ k, Summable (a k) := fun k => (hws k).mul_left _
  have hab : ∀ k, (∑' j, a k j) ≤ C * c k := by
    intro k
    dsimp [a]
    rw [(hws k).tsum_mul_left, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hwb k) (hc0 k)
  have hs : Summable (fun k => ∑' j, a k j) :=
    Summable.of_nonneg_of_le (fun k => tsum_nonneg (ha0 k)) hab (hc.mul_left C)
  have hprod : Summable (fun x : ι × ℕ => a x.1 x.2) :=
    (summable_prod_of_nonneg (fun x => ha0 x.1 x.2)).2 ⟨has, hs⟩
  have hswap : Summable (fun x : ℕ × ι => a x.2 x.1) :=
    (Equiv.prodComm ℕ ι).summable_iff.mpr hprod
  obtain ⟨_, hsum⟩ := (summable_prod_of_nonneg (fun x => ha0 x.2 x.1)).1 hswap
  change Summable (fun j => ∑' k, a k j) ∧ _
  refine ⟨hsum, ?_⟩
  change (∑' j, ∑' k, a k j) ≤ _
  have hex : (∑' j, ∑' k, a k j) = ∑' k, ∑' j, a k j := by
    exact Summable.tsum_comm hprod
  rw [hex, ← hc.tsum_mul_left]
  exact hs.tsum_le_tsum hab (hc.mul_left C)

private theorem modulus_summable {ι : Type} (c p : ι → ℝ) (hc : Summable c)
    (hc0 : ∀ k, 0 ≤ c k) (v : ℝ) (hv : 0 ≤ v) :
    Summable (fun k => c k * phaseModulus (p k) v) := by
  apply Summable.of_nonneg_of_le
    (fun k => mul_nonneg (hc0 k) (modulus_nonneg _ _ hv)) _ (hc.mul_left (Real.sqrt v))
  intro k
  have hb : phaseModulus (p k) v ≤ Real.sqrt v := by
    by_cases h : Real.sqrt (p k) ≤ Real.sqrt v
    · exact (min_le_left _ _).trans h
    · apply (min_le_right _ _).trans
      have hh : 0 < Real.sqrt (p k) := lt_of_le_of_lt (Real.sqrt_nonneg _) (lt_of_not_ge h)
      apply (div_le_iff₀ hh).2
      nlinarith [Real.sq_sqrt hv, Real.sqrt_nonneg v]
  simpa [mul_comm] using mul_le_mul_of_nonneg_left hb (hc0 k)

private theorem depth_bound {ι H : Type} [NormedAddCommGroup H]
    (E : ℝ → H) (hE : Integrable E) (hE2 : MemLp E 2 volume)
    (c p : ι → ℝ) (hc : Summable c) (hc0 : ∀ k, 0 ≤ c k)
    (hp : ∀ k, 0 ≤ p k) (B D K : ℝ) (hB : 0 < B) (hD : 0 < D) (hK : 0 < K)
    (hmod : ∀ p : ℝ, 0 ≤ p →
      HasSum (fun j : ℕ => Real.sqrt (2 ^ j : ℝ) * phaseModulus p ((2 : ℝ) ^ j)⁻¹)
        (∑' j : ℕ, Real.sqrt (2 ^ j : ℝ) * phaseModulus p ((2 : ℝ) ^ j)⁻¹) ∧
      (∑' j : ℕ, Real.sqrt (2 ^ j : ℝ) * phaseModulus p ((2 : ℝ) ^ j)⁻¹) ≤ K)
    (inc : ℝ → ℝ)
    (hdiff : ∀ u > 0, inc u ≤ D * ∑' k, c k * phaseModulus (p k) u)
    (hann : ∀ j : ℕ, (∫ t in annulus j, ‖E t‖) ≤
      B * Real.sqrt (2 ^ j : ℝ) * inc (4 * 2 ^ j)⁻¹) :
    (∫ t, ‖E t‖) ≤ (Real.sqrt 2 + B * D * K) *
      (normLp 2 volume E + ∑' k, c k) := by
  let w := fun j : ℕ => ∑' k, c k * (Real.sqrt (2 ^ j : ℝ) *
    phaseModulus (p k) ((2 : ℝ) ^ j)⁻¹)
  have ⟨hw, hwbound⟩ := sum_depth_modes c p hc hc0
    hp K hmod
  have hrow : ∀ j, (∫ t in annulus j, ‖E t‖) ≤ B * D * w j := by
    intro j
    let R : ℝ := 2 ^ j
    have hR : 0 < R := by dsimp [R]; positivity
    let u : ℝ := (4 * R)⁻¹
    have hu : 0 < u := by dsimp [u]; positivity
    have huv : u ≤ R⁻¹ := inv_anti₀ hR (by linarith)
    have hd := hdiff u hu
    have ha := hann j
    have hs := modulus_summable c p hc hc0
    have hsum := (hs u hu.le).tsum_le_tsum
      (fun k => mul_le_mul_of_nonneg_left (modulus_mono _ huv) (hc0 k))
      (hs R⁻¹ (by positivity))
    calc
      (∫ t in annulus j, ‖E t‖) ≤ B * Real.sqrt R *
          inc u := ha
      _ ≤ B * Real.sqrt R * (D * ∑' k, c k * phaseModulus (p k) R⁻¹) :=
        mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_left hsum hD.le)) (by positivity)
      _ = B * D * w j := by
        have he : w j = Real.sqrt R * ∑' k, c k * phaseModulus (p k) R⁻¹ := by
          rw [← (hs R⁻¹ (by positivity)).tsum_mul_left]
          apply tsum_congr
          intro k
          ring
        rw [he]
        ring
  have hi := hasSum_integral_iUnion annulus_measurable annulus_disjoint
    (hE.norm.integrableOn (s := ⋃ j, annulus j))
  have houter := hi.summable.tsum_le_tsum hrow (hw.mul_left (B * D))
  rw [hi.tsum_eq, hw.tsum_mul_left, annulus_cover] at houter
  have hnear := central_bound E hE2
  have hall := integral_add_compl (μ := volume) (s := Ioo (-1 : ℝ) 1) measurableSet_Ioo hE.norm
  have hnorm0 : 0 ≤ normLp 2 volume E := ENNReal.toReal_nonneg
  have hcSum0 : 0 ≤ ∑' k, c k := tsum_nonneg hc0
  rw [← hall]
  exact (add_le_add hnear (houter.trans (mul_le_mul_of_nonneg_left hwbound (by positivity)))).trans
    (by nlinarith [Real.sqrt_nonneg 2, mul_nonneg (Real.sqrt_nonneg 2) hcSum0,
      mul_nonneg (show 0 ≤ B * D * K by positivity) hnorm0])

public theorem PhaseAxisL1.of_inputs (hFourier : PhaseFourierL1L2.Stmt)
    (hDifference : PhaseAxisDifference.Stmt) (hAnnulus : PhaseDepthAnnulus.Stmt) :
    PhaseAxisL1.Stmt := by
  intro ell M hell hM
  obtain ⟨D, hD, hdiff⟩ := hDifference ell M hell hM
  obtain ⟨B, hB, hann⟩ := hAnnulus
  obtain ⟨K, hK, hmod⟩ := PhaseModulusSum.proof
  refine ⟨Real.sqrt 2 + B * D * K, by positivity, ?_⟩
  intro d m n hn hgood A hA f q E c hE hE2 heq hc hamp
  have hc0 : ∀ k, 0 ≤ c k := fun k => (by positivity :
    0 ≤ ‖f k‖ + ‖q k‖ + ‖(𝓕 E) 0 k‖ + ‖A ((𝓕 E) 0) k‖).trans (hamp 0 k)
  have hF := (hFourier E hE hE2).1
  let inc := fun u : ℝ => normLp 2 volume (fun τ => (𝓕 E) (τ + u) - (𝓕 E) τ)
  refine depth_bound E hE hE2 c (phaseP n) hc hc0 (fun k => norm_nonneg _)
    B D K hB hD hK hmod inc ?_ ?_
  · intro u hu
    exact (hdiff n hn hgood A hA f q (𝓕 E) c hF heq hc hamp u hu).2
  · intro j
    exact hann E hE hE2 (2 ^ j) (by positivity)

end BoundaryLayers
