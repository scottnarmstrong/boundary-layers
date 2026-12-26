/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Phase.Bounds
public import BoundaryLayers.Statements.Phase.Dictionary
public import BoundaryLayers.Statements.Phase.SmallMode
public import BoundaryLayers.Statements.Phase.Weights
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import BoundaryLayers.Proofs.Phase.PotentialAndFullSignedLayerEstimate.BoundedPotential

/-! NOTE §§3–5, SZ17 L565–605 and L1218–1253. -/

open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace BoundaryLayers

private theorem weight_pos {d : ℕ} (s : ℤ) (k : PhaseMode d) :
    0 < phaseWeight 1 s k := by
  unfold phaseWeight
  positivity

private theorem phase_norm_nonneg {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    (s : ℤ) (u : PhaseMode d → F) : 0 ≤ phaseNorm s u := Real.sqrt_nonneg _

private theorem input_nonneg {d m : ℕ} (s : ℤ) (g : PhaseInput d m) :
    0 ≤ phaseInputNorm s g := by
  cases g with
  | inl f => exact phase_norm_nonneg _ _
  | inr w => exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => phase_norm_nonneg _ _

private theorem slice_summable (hs : PhaseSpectrumParseval.Stmt)
    {d : ℕ} {ι : Type} [Fintype ι] (f : Point d → Vec ι) (hf : TorusSmooth f) (s : ℤ) :
    Summable (fun k => (phaseWeight 1 s k * ‖phaseSlice f k‖)^2) := by
  obtain ⟨x, hx, _⟩ := (hs f hf).2.2 1 s (by norm_num)
  have h := (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  convert h using 1
  funext k
  rw [hx k, norm_smul, Real.norm_eq_abs, abs_of_pos (weight_pos s k)]
  norm_num [Real.rpow_natCast]

private theorem slice_mono (hs : PhaseSpectrumParseval.Stmt)
    {d : ℕ} {ι : Type} [Fintype ι] (f : Point d → Vec ι) (hf : TorusSmooth f)
    {s t : ℤ} (hst : s ≤ t) : phaseNorm s (phaseSlice f) ≤ phaseNorm t (phaseSlice f) := by
  apply Real.sqrt_le_sqrt
  apply Summable.tsum_le_tsum _ (slice_summable hs f hf s) (slice_summable hs f hf t)
  intro k
  have hw : phaseWeight 1 s k ≤ phaseWeight 1 t k := by
    unfold phaseWeight
    exact zpow_le_zpow_right₀ (by linarith [norm_nonneg (lattice k)]) hst
  exact pow_le_pow_left₀ (mul_nonneg (weight_pos s k).le (norm_nonneg _)) (mul_le_mul_of_nonneg_right hw (norm_nonneg _)) 2

private theorem input_mono (hs : PhaseSpectrumParseval.Stmt)
    {d m : ℕ} {A : Coeff d m} {n : Point d} {g : PhaseInput d m} {v : LiftFunction d m}
    (hv : PhaseSolves A n g v) {s t : ℤ} (hst : s ≤ t) :
    phaseInputNorm s g ≤ phaseInputNorm t g := by
  cases g with
  | inl f => exact slice_mono hs f hv.1 hst
  | inr w =>
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      slice_mono hs (w i j) (hv.1 i j) hst

private theorem modal_sum {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    (b : ℕ) (s : ℤ) (hs : Summable (fun k : PhaseMode d => phaseWeight 1 (-(b : ℤ)) k))
    (u : PhaseMode d → F) (B : ℝ) (hB : 0 ≤ B)
    (hu : ∀ k, phaseWeight 1 (s + b) k * ‖u k‖ ≤ B) :
    phaseNorm s u ≤ Real.sqrt (∑' k : PhaseMode d, (phaseWeight 1 (-(b : ℤ)) k)^2) * B := by
  let w := fun k : PhaseMode d => phaseWeight 1 (-(b : ℤ)) k
  have hw (k : PhaseMode d) : 0 < w k := weight_pos _ _
  have hw1 (k : PhaseMode d) : w k ≤ 1 := by
    change (1 + 1 * ‖lattice k‖) ^ (-(b : ℤ)) ≤ 1
    exact zpow_le_one_of_nonpos₀ (by linarith [norm_nonneg (lattice k)]) (by omega)
  have hsq : Summable (fun k => (w k)^2) :=
    hs.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => by
      nlinarith [mul_nonneg (hw k).le (sub_nonneg.mpr (hw1 k))])
  have hmode (k : PhaseMode d) : phaseWeight 1 s k * ‖u k‖ ≤ w k * B := by
    calc
      _ = w k * (phaseWeight 1 (s + b) k * ‖u k‖) := by
        rw [← mul_assoc]
        congr 1
        unfold w phaseWeight
        rw [← zpow_add₀ (by positivity : 1 + 1 * ‖lattice k‖ ≠ 0)]
        congr 1
        omega
      _ ≤ _ := mul_le_mul_of_nonneg_left (hu k) (hw k).le
  have hmajor : Summable (fun k => (w k * B)^2) := by
    simpa only [mul_pow] using hsq.mul_right (B^2)
  have hle (k : PhaseMode d) :
      (phaseWeight 1 s k * ‖u k‖)^2 ≤ (w k * B)^2 :=
    pow_le_pow_left₀ (mul_nonneg (weight_pos s k).le (norm_nonneg _)) (hmode k) 2
  have hsum := hmajor.of_nonneg_of_le (fun k => sq_nonneg _) hle
  unfold phaseNorm
  calc
    _ ≤ Real.sqrt (∑' k, (w k * B)^2) :=
      Real.sqrt_le_sqrt (hsum.tsum_le_tsum hle hmajor)
    _ = _ := by
      simp only [mul_pow, tsum_mul_right, Real.sqrt_mul (tsum_nonneg fun k => sq_nonneg (w k)),
        Real.sqrt_sq hB]
      rfl

private theorem layer_estimates
    (hpot : PhaseBoundedPotential.Stmt)
    (hl1 : PhaseGradientL1.Stmt) (htrace : PhaseTraceModes.Stmt)
    (henergy : PhaseWeightedEnergy.Stmt) (hspec : PhaseSpectrumParseval.Stmt)
    (hw : PhaseWeightFacts.Stmt) : PhaseLayerEstimates.Stmt := by
  intro d hd
  obtain ⟨loss₁, h₁⟩ := hl1 d hd
  obtain ⟨b, hb, _⟩ := hw d
  let loss := max loss₁ (b + 2)
  refine ⟨loss, fun s => ?_⟩
  obtain ⟨r₁, hr₁⟩ := h₁ s
  obtain ⟨r₂, hr₂⟩ := henergy d s hd
  obtain ⟨r₃, hr₃⟩ := htrace d (s + b) hd
  let r := max r₁ (max r₂ r₃)
  refine ⟨r, ?_⟩
  intro m ell M hm he hM
  obtain ⟨C₁, hC₁, h₁'⟩ := hr₁ m ell M hm he hM
  obtain ⟨C₂, hC₂, h₂'⟩ := hr₂ m ell M hm he hM
  obtain ⟨C₃, hC₃, h₃'⟩ := hr₃ m ell M hm he hM
  let K := Real.sqrt (∑' k : PhaseMode d, (phaseWeight 1 (-(b : ℤ)) k)^2)
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  refine ⟨C₁ + C₂ + K * C₃, by positivity, ?_⟩
  intro A hA hAe hAr n g v hn hv
  have hcb₁ : CoefficientBound r₁ M A := fun j hj => hAr j (le_trans hj (le_max_left _ _))
  have hcb₂ : CoefficientBound r₂ M A :=
    fun j hj => hAr j (le_trans hj (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hcb₃ : CoefficientBound r₃ M A :=
    fun j hj => hAr j (le_trans hj (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hlift : LiftClass n v := by
    cases g with
    | inl f => exact hv.2.1
    | inr w => exact hv.2.1
  let D := phaseInputNorm (s + loss) g
  have hD : 0 ≤ D := input_nonneg _ _
  have hle₁ : phaseInputNorm (s + loss₁) g ≤ D :=
    input_mono hspec hv (by dsimp [loss]; omega)
  have hle₂ : phaseInputNorm (s + 1) g ≤ D :=
    input_mono hspec hv (by dsimp [loss]; omega)
  have hle₃ : phaseInputNorm (s + b + 2) g ≤ D :=
    input_mono hspec hv (by dsimp [loss]; omega)
  obtain ⟨hmem₁, hn₁⟩ := h₁' A hA hAe hcb₁ n g v hn hv
  obtain ⟨hmem₂, hn₂⟩ := h₂' A hA hAe hcb₂ n g v hn hv
  have hn₁' := hn₁.trans (mul_le_mul_of_nonneg_left hle₁ hC₁.le)
  have hn₂' := hn₂.trans (mul_le_mul_of_nonneg_left hle₂ hC₂.le)
  have ht := h₃' A hA hAe hcb₃ n g v hn hv
  have hu (k : PhaseMode d) : phaseWeight 1 (s + b) k * ‖phaseU n v 0 k‖ ≤ C₃ * D := by
    calc
      _ ≤ phaseWeight 1 (s + b) k * (‖phaseU n v 0 k‖ + ‖phaseNormalizedFlux A n v k‖) :=
        mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (phaseU n v 0 k), norm_nonneg (phaseNormalizedFlux A n v k)]) (weight_pos _ _).le
      _ ≤ C₃ * phaseInputNorm (s + b + 2) g := ht k
      _ ≤ _ := mul_le_mul_of_nonneg_left hle₃ hC₃.le
  have hq (k : PhaseMode d) : phaseWeight 1 (s + b) k * ‖phaseNormalizedFlux A n v k‖ ≤ C₃ * D := by
    calc
      _ ≤ phaseWeight 1 (s + b) k * (‖phaseU n v 0 k‖ + ‖phaseNormalizedFlux A n v k‖) :=
        mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (phaseU n v 0 k), norm_nonneg (phaseNormalizedFlux A n v k)]) (weight_pos _ _).le
      _ ≤ C₃ * phaseInputNorm (s + b + 2) g := ht k
      _ ≤ _ := mul_le_mul_of_nonneg_left hle₃ hC₃.le
  have hu' := modal_sum b s hb _ _ (mul_nonneg hC₃.le hD) hu
  have hq' := modal_sum b s hb _ _ (mul_nonneg hC₃.le hD) hq
  have hi : Integrable (fun t => phaseNorm s (phaseE n v t)) (volume.restrict (Ioi (0 : ℝ))) :=
    memLp_one_iff_integrable.mp (by simpa [exponent] using hmem₁)
  have hI : (∫ z in Ioi (0 : ℝ), phaseNorm s (phaseE n v z)) ≤ C₁ * D := by
    unfold normLp at hn₁'
    rw [show exponent 1 = 1 by simp [exponent], lpNorm_one_eq_integral_norm hi.aestronglyMeasurable] at hn₁'
    simpa only [Real.norm_eq_abs, abs_of_nonneg (phase_norm_nonneg _ _)] using hn₁'
  have hC : C₁ * D + C₂ * D + K * (C₃ * D) = (C₁ + C₂ + K * C₃) * D := by ring
  change phaseNorm s (phaseU n v 0) ≤ K * (C₃ * D) at hu'
  change phaseNorm s (phaseNormalizedFlux A n v) ≤ K * (C₃ * D) at hq'
  refine ⟨⟨?_, ⟨hmem₁, ?_⟩, ⟨hmem₂, ?_⟩⟩, ?_⟩
  · intro t ht
    have h := hpot n v s hn.1 hlift hi t ht
    nlinarith [mul_nonneg hC₂.le hD]
  · linarith [mul_nonneg hC₂.le hD, mul_nonneg hK (mul_nonneg hC₃.le hD)]
  · linarith [mul_nonneg hC₁.le hD, mul_nonneg hK (mul_nonneg hC₃.le hD)]
  · linarith [mul_nonneg hC₁.le hD, mul_nonneg hC₂.le hD]

public theorem PhaseLayerEstimates.of_inputs
    (hl1 : PhaseGradientL1.Stmt) (htrace : PhaseTraceModes.Stmt)
    (henergy : PhaseWeightedEnergy.Stmt) (hspec : PhaseSpectrumParseval.Stmt)
    (hw : PhaseWeightFacts.Stmt) (hmov : PhaseMovingCalculus.Stmt) : PhaseLayerEstimates.Stmt :=
  layer_estimates (PhaseBoundedPotential.of_inputs hmov hspec) hl1 htrace henergy hspec hw

end BoundaryLayers
