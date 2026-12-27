/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Expansion.Estimates
public import BoundaryLayers.Statements.Cell.Fourier
import BoundaryLayers.Proofs.Cell.Fourier.Main
import all BoundaryLayers.Proofs.Cell.FourierNorms.FourierNorms
import BoundaryLayers.Proofs.Cell.FourierNorms.Synthesis
import all BoundaryLayers.Proofs.Cell.PeriodicParts.PeriodicParts
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The Fourier multiplier which inverts the derivatives in the directions orthogonal to `ν`, and the continuous
kernel of this multiplier composed with a negative power of `1 - Δ`. Expansion paper, (6.7). -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.WeightedEnergy

variable {d : ℕ}

/-- The symbol `-i (P k)_i / (2π |P k|²)`, where `P` is the projection orthogonal to `ν`. It vanishes at the free
modes. -/
@[expose] public def symbol (ν : Point d) (i : Fin d) (k : Fin d → ℤ) : ℂ :=
  -(((project ν (lattice k) i / (2 * Real.pi * ‖project ν (lattice k)‖ ^ 2) : ℝ) : ℂ) * Complex.I)

/-- The symbol of `1 - Δ`. -/
@[expose] public def damp (k : Fin d → ℤ) : ℝ := 1 + (2 * Real.pi * ‖lattice k‖) ^ 2

private theorem lattice_neg (k : Fin d → ℤ) : lattice (-k) = -lattice k := by
  ext i
  simp [lattice, vec]

private theorem project_neg (ν v : Point d) : project ν (-v) = -project ν v := by
  simp only [project, inner_neg_right, neg_smul]
  abel

private theorem inner_basis_right (v : Point d) (i : Fin d) : inner ℝ v (basis i) = v i := by
  simp [basis, EuclideanSpace.inner_single_right]

private theorem sum_mul_eq_inner (v w : Point d) : ∑ i, v i * w i = inner ℝ v w := by
  simp [PiLp.inner_apply, mul_comm]

private theorem inner_project (ν v : Point d) (hν : ‖ν‖ = 1) : inner ℝ (project ν v) ν = 0 := by
  simp only [project, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν,
    real_inner_comm ν v]
  ring

private theorem inner_project_self (ν v : Point d) (hν : ‖ν‖ = 1) :
    inner ℝ (project ν v) v = ‖project ν v‖ ^ 2 := by
  have h : v = project ν v + inner ℝ ν v • ν := by simp [project]
  conv_lhs => rw [h]
  rw [show project ν (project ν v + inner ℝ ν v • ν) = project ν v by rw [← h], inner_add_right,
    real_inner_smul_right, inner_project ν v hν, real_inner_self_eq_norm_sq]
  ring

/-- The symbol is bounded by the inverse of the gap. -/
public theorem norm_symbol_le {H T : ℝ} {σ : ℕ} {ν : Point d} (hH : 1 ≤ H) (hT : 1 ≤ T)
    (gap : ModeGap H σ ν T) (i : Fin d) (k : Fin d → ℤ) :
    ‖symbol ν i k‖ ≤ H * T * ‖lattice k‖ ^ σ := by
  have h0 : 0 ≤ H * T * ‖lattice k‖ ^ σ := by positivity
  by_cases hp : project ν (lattice k) = 0
  · simpa [symbol, hp] using h0
  have hn : 0 < ‖project ν (lattice k)‖ := norm_pos_iff.mpr hp
  have hk : 0 < ‖lattice k‖ := by
    refine norm_pos_iff.mpr fun h => hp ?_
    simp [project, h]
  have hS : 0 < H * T * ‖lattice k‖ ^ σ := by positivity
  have h1 : ‖symbol ν i k‖ = |project ν (lattice k) i| / (2 * Real.pi * ‖project ν (lattice k)‖ ^ 2) := by
    simp only [symbol, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div]
    rw [abs_of_pos (by positivity : 0 < 2 * Real.pi * ‖project ν (lattice k)‖ ^ 2)]
  have h2 : |project ν (lattice k) i| ≤ ‖project ν (lattice k)‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (project ν (lattice k)) i
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  calc ‖symbol ν i k‖ ≤ ‖project ν (lattice k)‖ / (1 * ‖project ν (lattice k)‖ ^ 2) := by
        rw [h1]; gcongr
    _ = ‖project ν (lattice k)‖⁻¹ := by field_simp
    _ ≤ _ := inv_le_of_inv_le₀ hS (gap k hp)

/-- The symbol inverts the derivatives orthogonal to `ν`, up to the free modes. -/
public theorem sum_symbol_mul (ν : Point d) (hν : ‖ν‖ = 1) (k : Fin d → ℤ) :
    ∑ i, symbol ν i k * cellSymbol k (basis i) = if project ν (lattice k) = 0 then 0 else 1 := by
  split_ifs with hp
  · simp [symbol, hp]
  have hn : 0 < ‖project ν (lattice k)‖ := norm_pos_iff.mpr hp
  have h (i : Fin d) : symbol ν i k * cellSymbol k (basis i) =
      ((project ν (lattice k) i * lattice k i / ‖project ν (lattice k)‖ ^ 2 : ℝ) : ℂ) := by
    have hr : project ν (lattice k) i / (2 * Real.pi * ‖project ν (lattice k)‖ ^ 2) * (2 * Real.pi * lattice k i) =
        project ν (lattice k) i * lattice k i / ‖project ν (lattice k)‖ ^ 2 := by
      field_simp
    rw [← hr]
    rw [symbol, cellSymbol, inner_basis_right,
      Complex.ofReal_mul (project ν (lattice k) i / (2 * Real.pi * ‖project ν (lattice k)‖ ^ 2))]
    generalize ((project ν (lattice k) i / (2 * Real.pi * ‖project ν (lattice k)‖ ^ 2) : ℝ) : ℂ) = a
    generalize ((2 * Real.pi * lattice k i : ℝ) : ℂ) = b
    linear_combination (-a * b) * Complex.I_mul_I
  simp only [h, ← Complex.ofReal_sum, ← Finset.sum_div, sum_mul_eq_inner]
  rw [inner_project_self ν _ hν, div_self (by positivity), Complex.ofReal_one]

/-- The symbol has no component along `ν`. -/
public theorem sum_normal_symbol (ν : Point d) (hν : ‖ν‖ = 1) (k : Fin d → ℤ) :
    ∑ i, symbol ν i k * (ν i : ℂ) = 0 := by
  have h (i : Fin d) : symbol ν i k * (ν i : ℂ) =
      -(((project ν (lattice k) i * ν i / (2 * Real.pi * ‖project ν (lattice k)‖ ^ 2) : ℝ) : ℂ) * Complex.I) := by
    simp only [symbol, Complex.ofReal_div, Complex.ofReal_mul]
    ring
  simp only [h, Finset.sum_neg_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.sum_div, sum_mul_eq_inner,
    inner_project ν _ hν]
  simp

private theorem symbol_neg (ν : Point d) (i : Fin d) (k : Fin d → ℤ) :
    symbol ν i (-k) = (starRingEnd ℂ) (symbol ν i k) := by
  simp only [symbol, lattice_neg, project_neg, norm_neg, PiLp.neg_apply, map_neg, map_mul, Complex.conj_ofReal,
    Complex.conj_I, neg_div, Complex.ofReal_neg]
  ring

private theorem damp_neg (k : Fin d → ℤ) : damp (-k) = damp k := by
  simp [damp, lattice_neg]

private theorem damp_pos (k : Fin d → ℤ) : 0 < damp k := by unfold damp; positivity

/-! ## The kernel -/

/-- The Fourier coefficients of the kernel. -/
@[expose] public def kernelCoeff (ν : Point d) (i : Fin d) (N : ℕ) (k : Fin d → ℤ) : ℂ :=
  symbol ν i k * (((damp k ^ N)⁻¹ : ℝ) : ℂ)

/-- The kernel of the multiplier `symbol ν i / damp ^ N`. -/
@[expose] public def kernel (ν : Point d) (i : Fin d) (N : ℕ) (x : Point d) : ℝ :=
  (∑' k, kernelCoeff ν i N k * cellCharacter k x).re

public theorem kernelCoeff_mul_damp (ν : Point d) (i : Fin d) (N : ℕ) (k : Fin d → ℤ) :
    kernelCoeff ν i N k * ((damp k : ℂ)) ^ N = symbol ν i k := by
  have h : ((damp k : ℂ)) ^ N ≠ 0 := pow_ne_zero _ (by exact_mod_cast (damp_pos k).ne')
  simp only [kernelCoeff, Complex.ofReal_inv, Complex.ofReal_pow]
  rw [mul_assoc, inv_mul_cancel₀ h, mul_one]

variable {H T : ℝ} {σ : ℕ} {ν : Point d}

public theorem kernelCoeff_summable (hH : 1 ≤ H) (hT : 1 ≤ T) (gap : ModeGap H σ ν T) (i : Fin d) :
    Summable fun k => ‖kernelCoeff ν i (σ + d) k‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    ((invWeight_summable d (σ + 2 * d) (by omega)).mul_left (H * T * 2 ^ (σ + d)))
  have hw : 0 < cellWeight k := cellWeight_pos k
  have hl : ‖lattice k‖ ≤ cellWeight k := by unfold cellWeight; linarith
  have hd : cellWeight k ^ 2 / 2 ≤ damp k := by
    have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have h1 : ‖lattice k‖ ^ 2 ≤ (2 * Real.pi * ‖lattice k‖) ^ 2 := by
      gcongr
      exact le_mul_of_one_le_left (norm_nonneg _) hpi
    unfold damp cellWeight
    nlinarith [sq_nonneg (1 - ‖lattice k‖)]
  have hd' : (damp k ^ (σ + d))⁻¹ ≤ 2 ^ (σ + d) * (cellWeight k)⁻¹ ^ (2 * (σ + d)) := by
    calc (damp k ^ (σ + d))⁻¹ ≤ ((cellWeight k ^ 2 / 2) ^ (σ + d))⁻¹ := by gcongr
      _ = _ := by rw [div_pow, inv_div, pow_mul, inv_pow, inv_pow, div_eq_mul_inv]
  have hs : ‖symbol ν i k‖ ≤ H * T * cellWeight k ^ σ :=
    (norm_symbol_le hH hT gap i k).trans (by gcongr)
  calc ‖kernelCoeff ν i (σ + d) k‖ = ‖symbol ν i k‖ * (damp k ^ (σ + d))⁻¹ := by
        rw [kernelCoeff, norm_mul, Complex.norm_real, Real.norm_of_nonneg]
        exact inv_nonneg.mpr (pow_nonneg (damp_pos k).le _)
    _ ≤ (H * T * cellWeight k ^ σ) * (2 ^ (σ + d) * (cellWeight k)⁻¹ ^ (2 * (σ + d))) := by
        have := damp_pos k
        gcongr
    _ = H * T * 2 ^ (σ + d) * (cellWeight k)⁻¹ ^ (σ + 2 * d) := by
        have h2 : cellWeight k ^ σ * (cellWeight k)⁻¹ ^ (2 * (σ + d)) = (cellWeight k)⁻¹ ^ (σ + 2 * d) := by
          rw [show 2 * (σ + d) = σ + (σ + 2 * d) by ring, pow_add (cellWeight k)⁻¹ σ, ← mul_assoc, ← mul_pow,
            mul_inv_cancel₀ hw.ne', one_pow, one_mul]
        rw [← h2]
        ring

private theorem norm_character (k : Fin d → ℤ) (x : Point d) : ‖cellCharacter k x‖ = 1 :=
  (TorusCharacterCalc.proof d k).2.1 x

private theorem kernel_terms_summable {i : Fin d} {N : ℕ} (hs : Summable fun k => ‖kernelCoeff ν i N k‖)
    (x : Point d) : Summable fun k => kernelCoeff ν i N k * cellCharacter k x :=
  Summable.of_norm (hs.congr fun k => by rw [norm_mul, norm_character, mul_one])

private theorem character_neg (k : Fin d → ℤ) (x : Point d) :
    cellCharacter (-k) x = (starRingEnd ℂ) (cellCharacter k x) := by
  rw [cellCharacter_exp, cellCharacter_exp, ← Complex.exp_conj, cellSymbol, cellSymbol, lattice_neg, inner_neg_left,
    map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

/-- The series of the kernel is real. -/
private theorem kernel_ofReal (i : Fin d) (N : ℕ) (x : Point d) :
    (kernel ν i N x : ℂ) = ∑' k, kernelCoeff ν i N k * cellCharacter k x := by
  refine Complex.conj_eq_iff_re.mp ?_
  rw [Complex.conj_tsum, ← (Equiv.neg (Fin d → ℤ)).tsum_eq]
  refine tsum_congr fun k => ?_
  rw [Equiv.neg_apply, map_mul, ← character_neg, neg_neg, kernelCoeff, symbol_neg, damp_neg, map_mul,
    Complex.conj_ofReal, Complex.conj_conj, kernelCoeff]

public theorem kernel_continuous {i : Fin d} {N : ℕ} (hs : Summable fun k => ‖kernelCoeff ν i N k‖) :
    Continuous (kernel ν i N) :=
  Complex.continuous_re.comp (continuous_tsum
    (fun k => continuous_const.mul (TorusCharacterCalc.proof d k).1.1.continuous) hs
    fun k x => by rw [norm_mul, norm_character, mul_one])

/-! ## The convolution with the kernel -/

private instance : IsFiniteMeasure (torus d) := ⟨by rw [(TorusQuotientMeasure.proof d).2]; simp⟩

/-- The average of a periodic function does not change under `x ↦ y - x`. -/
private theorem average_reflect {f : Point d → ℂ} (hf : Continuous f) (hp : Periodic f) (a : Point d) :
    average (fun y => f (a - y)) = average f := by
  obtain ⟨g, hg⟩ := TorusContinuousDescend.proof d f hf hp
  have hsub (x y : Point d) : cellQuotient (x - y) = cellQuotient x - cellQuotient y := by
    funext i
    simp [cellQuotient]
  have hq := (TorusQuotientMeasure.proof d).1
  have hmp : MeasurePreserving (fun x : UnitAddTorus (Fin d) => cellQuotient a - x) volume volume :=
    Measure.measurePreserving_sub_left volume (cellQuotient a)
  have hqa := hmp.comp hq
  unfold average
  calc ∫ y, f (a - y) ∂torus d = ∫ y, g (cellQuotient a - cellQuotient y) ∂torus d := by
        simp only [← hsub, hg]
    _ = ∫ x, g x := by
        rw [← hqa.map_eq]
        exact (integral_map hqa.measurable.aemeasurable g.continuous.aestronglyMeasurable).symm
    _ = ∫ y, f y ∂torus d := by
        rw [← hq.map_eq, integral_map hq.measurable.aemeasurable g.continuous.aestronglyMeasurable]
        simp only [hg]

private theorem character_sub (k : Fin d → ℤ) (x y : Point d) :
    cellCharacter k (y - x) = cellCharacter k y * cellCharacter (-k) x := by
  rw [cellCharacter_exp, cellCharacter_exp, cellCharacter_exp, ← Complex.exp_add]
  congr 1
  simp only [cellSymbol, lattice_neg, inner_sub_right, inner_neg_left]
  push_cast
  ring

private theorem average_character_mul {g : Point d → ℂ} (hg : TorusSmooth g) (k : Fin d → ℤ) (y : Point d) :
    ∫ x, cellCharacter k x * g (y - x) ∂torus d = cellCoeff g k * cellCharacter k y := by
  let G : Point d → ℂ := fun x => cellCharacter k (y - x) * g x
  have hG : Continuous G := ((TorusCharacterCalc.proof d k).1.1.continuous.comp (by fun_prop)).mul hg.1.continuous
  have hGp : Periodic G := fun x w => by
    have h1 : cellCharacter k (y - (x + lattice w)) = cellCharacter k (y - x) := by
      rw [show y - (x + lattice w) = y - x + lattice (-w) by rw [lattice_neg]; abel]
      exact (TorusCharacterCalc.proof d k).1.2 _ _
    simp only [G, h1, hg.2 x w]
  have h := average_reflect hG hGp y
  simp only [average, G, sub_sub_cancel] at h
  rw [h, cellCoeff, average, mul_comm, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change cellCharacter k (y - x) * g x = _
  rw [character_sub]
  ring

/-- The convolution of the kernel with a smooth periodic function is given by the product of the coefficients. -/
public theorem kernel_convolution {i : Fin d} {N : ℕ} (hs : Summable fun k => ‖kernelCoeff ν i N k‖)
    {g : Point d → ℂ} (hg : TorusSmooth g) (y : Point d) :
    ∫ x, (kernel ν i N x : ℂ) * g (y - x) ∂torus d =
      ∑' k, kernelCoeff ν i N k * cellCoeff g k * cellCharacter k y := by
  obtain ⟨B, hB, hgB⟩ := ((TorusSmoothData.proof d g hg).2 0)
  have hgB' (x : Point d) : ‖g x‖ ≤ B := hgB [] (by simp) x
  let F : (Fin d → ℤ) → Point d → ℂ := fun k x => kernelCoeff ν i N k * (cellCharacter k x * g (y - x))
  have hFc (k) : Continuous (F k) := continuous_const.mul
    ((TorusCharacterCalc.proof d k).1.1.continuous.mul (hg.1.continuous.comp (by fun_prop)))
  have hFb (k) (x : Point d) : ‖F k x‖ ≤ ‖kernelCoeff ν i N k‖ * B := by
    simp only [F, norm_mul, norm_character, one_mul]
    exact mul_le_mul_of_nonneg_left (hgB' _) (norm_nonneg _)
  have hFi (k) : Integrable (F k) (torus d) :=
    Integrable.of_bound (hFc k).aestronglyMeasurable (‖kernelCoeff ν i N k‖ * B) (.of_forall (hFb k))
  have hFs : Summable fun k => ∫ x, ‖F k x‖ ∂torus d := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _) (fun k => ?_)
      (hs.mul_right (B * (torus d).real univ))
    refine (integral_mono (hFi k).norm (integrable_const _) (hFb k)).trans (le_of_eq ?_)
    rw [integral_const, smul_eq_mul]
    ring
  have h := (hasSum_integral_of_summable_integral_norm hFi hFs).tsum_eq
  have hl (x : Point d) : (kernel ν i N x : ℂ) * g (y - x) = ∑' k, F k x := by
    rw [kernel_ofReal, ← tsum_mul_right]
    simp only [F, mul_assoc]
  simp only [hl]
  rw [← h]
  refine tsum_congr fun k => ?_
  simp only [F]
  rw [integral_const_mul, average_character_mul hg, mul_assoc]

/-- The convolution with the kernel multiplies the Fourier coefficients. -/
public theorem kernel_convolution_coeff {i : Fin d} {N : ℕ} (hs : Summable fun k => ‖kernelCoeff ν i N k‖)
    {g : Point d → ℂ} (hg : TorusSmooth g) :
    TorusSmooth (fun y => ∫ x, (kernel ν i N x : ℂ) * g (y - x) ∂torus d) ∧
      ∀ k, cellCoeff (fun y => ∫ x, (kernel ν i N x : ℂ) * g (y - x) ∂torus d) k =
        kernelCoeff ν i N k * cellCoeff g k := by
  have hw (n : ℕ) : Summable fun k => cellWeight k ^ n * ‖kernelCoeff ν i N k * cellCoeff g k‖ := by
    obtain ⟨B, -, hgB⟩ := ((TorusSmoothData.proof d g hg).2 (n + d + 2))
    obtain ⟨C, -, hC⟩ := TorusFourierDecay.proof d n
    have h1 := (hC g B hg hgB).1
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) (h1.mul_left (∑' k, ‖kernelCoeff ν i N k‖))
    · exact mul_nonneg (pow_nonneg (cellWeight_pos k).le _) (norm_nonneg _)
    · rw [norm_mul]
      have h2 : ‖kernelCoeff ν i N k‖ ≤ ∑' k, ‖kernelCoeff ν i N k‖ := hs.le_tsum k fun _ _ => norm_nonneg _
      have h3 : 0 ≤ cellWeight k ^ n * ‖cellCoeff g k‖ :=
        mul_nonneg (pow_nonneg (cellWeight_pos k).le _) (norm_nonneg _)
      calc cellWeight k ^ n * (‖kernelCoeff ν i N k‖ * ‖cellCoeff g k‖)
          = ‖kernelCoeff ν i N k‖ * (cellWeight k ^ n * ‖cellCoeff g k‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 h3
  have h := TorusFourierSynthesis.proof d (fun k => kernelCoeff ν i N k * cellCoeff g k) hw
  have he : (fun y => ∫ x, (kernel ν i N x : ℂ) * g (y - x) ∂torus d) =
      fun y => ∑' k, kernelCoeff ν i N k * cellCoeff g k * cellCharacter k y :=
    funext fun y => kernel_convolution hs hg y
  rw [he]
  exact ⟨h.1, h.2.1⟩

end BoundaryLayers.WeightedEnergy
