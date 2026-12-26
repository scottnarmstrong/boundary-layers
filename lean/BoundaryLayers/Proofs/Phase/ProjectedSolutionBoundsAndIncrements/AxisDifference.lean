/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Phase.Axis
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! NOTE §5, translation increments.
The projected gradient comes from SZ17 L565–585 and L1218–1231. -/

open MeasureTheory Filter
open scoped BigOperators ENNReal

noncomputable section

namespace BoundaryLayers

private theorem modulus_bounds (p u : ℝ) (hu : 0 < u) :
    0 ≤ phaseModulus p u ∧ phaseModulus p u ≤ Real.sqrt u := by
  unfold phaseModulus
  refine ⟨le_min (Real.sqrt_nonneg _) (div_nonneg hu.le (Real.sqrt_nonneg _)), ?_⟩
  by_cases h : p ≤ u
  · exact (min_le_left _ _).trans (Real.sqrt_le_sqrt h)
  · have hs : Real.sqrt u ≤ Real.sqrt p := Real.sqrt_le_sqrt (le_of_not_ge h)
    have hpos : 0 < Real.sqrt p := Real.sqrt_pos.2 (lt_of_lt_of_le hu (le_of_not_ge h))
    refine (min_le_right _ _).trans ((div_le_iff₀ hpos).2 ?_)
    nlinarith [Real.sq_sqrt hu.le, mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg u)]

private theorem seq_le_sum {d : ℕ} {E : Type} [NormedAddCommGroup E]
    (x : PhaseSeq d E) (b : PhaseMode d → ℝ) (hs : Summable b)
    (hb : ∀ k, ‖x k‖ ≤ b k) :
    ‖x‖ ≤ ∑' k, b k := by
  have hn k : 0 ≤ b k := (norm_nonneg _).trans (hb k)
  apply lp.norm_le_of_forall_sum_le (by simp) (tsum_nonneg hn)
  intro s
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  calc
    ∑ k ∈ s, ‖x k‖ ^ 2 ≤ ∑ k ∈ s, b k ^ 2 := by
      gcongr with k
      exact hb k
    _ ≤ (∑ k ∈ s, b k) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg (fun k _ => hn k)
    _ ≤ (∑' k, b k) ^ 2 := by
      gcongr
      · exact Finset.sum_nonneg (fun k _ => hn k)
      · exact hs.sum_le_tsum s (fun k _ => hn k)

/-- The residuals at the translated frequency are bounded by the modal increments. -/
private theorem residual_bound {d m : ℕ} {n : Point d}
    {A : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)}
    {f q : PhaseMode d → PhaseVec (Fin m)} {G : ℝ → PhaseSeq d (PhaseGrad d m)}
    (heq : PhaseAxisEq n A f q G) (c : PhaseMode d → ℝ)
    (hc : ∀ τ k, ‖f k‖ + ‖q k‖ + ‖G τ k‖ + ‖A (G τ) k‖ ≤ c k)
    (τ u : ℝ) (D : PhaseMode d → ℝ) (hD : ∀ k, 0 ≤ D k)
    (hinc : ∀ k (x : PhaseGrad d m) (v w : PhaseVec (Fin m)),
      ‖phaseProj n k (τ + u) x - phaseProj n k τ x‖ ≤ D k * ‖x‖ ∧
      ‖phaseAxisF n k (τ + u) v - phaseAxisF n k τ v‖ ≤ D k * ‖v‖ ∧
      ‖phaseAxisR n k (τ + u) w - phaseAxisR n k τ w‖ ≤ D k * ‖w‖)
    (P : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (hP : ∀ x k, P x k = phaseProj n k (τ + u) (x k))
    (hs : Summable (fun k => c k * D k)) :
    ‖(G (τ + u) - G τ) - P (G (τ + u) - G τ)‖ ≤ ∑' k, c k * D k ∧
    ‖P (A (G (τ + u) - G τ))‖ ≤ ∑' k, c k * D k := by
  constructor
  · apply seq_le_sum _ _ hs
    intro k
    have he₁ := (heq τ k).1
    have he₂ := (heq (τ + u) k).1
    have hidentity :
        ((G (τ + u) - G τ) - P (G (τ + u) - G τ)) k =
          (phaseAxisF n k (τ + u) (f k) - phaseAxisF n k τ (f k)) +
          (phaseProj n k (τ + u) (G τ k) - phaseProj n k τ (G τ k)) := by
      rw [map_sub, ← he₁, ← he₂]
      change (G (τ + u) k - G τ k) - (P (G (τ + u)) k - P (G τ) k) = _
      rw [hP, hP]
      abel
    rw [hidentity]
    calc
      _ ≤ _ := norm_add_le _ _
      _ ≤ D k * ‖f k‖ + D k * ‖G τ k‖ :=
        add_le_add (hinc k (G τ k) (f k) (q k)).2.1 (hinc k (G τ k) (f k) (q k)).1
      _ ≤ c k * D k := by
        rw [← mul_add, mul_comm (c k)]
        apply mul_le_mul_of_nonneg_left _ (hD k)
        linarith [hc τ k, norm_nonneg (q k), norm_nonneg (A (G τ) k)]
  · apply seq_le_sum _ _ hs
    intro k
    have he₁ := (heq τ k).2
    have he₂ := (heq (τ + u) k).2
    have hidentity :
        P (A (G (τ + u) - G τ)) k =
          (phaseAxisR n k (τ + u) (q k) - phaseAxisR n k τ (q k)) -
          (phaseProj n k (τ + u) (A (G τ) k) - phaseProj n k τ (A (G τ) k)) := by
      rw [map_sub, map_sub, ← he₁, ← he₂]
      change P (A (G (τ + u))) k - P (A (G τ)) k = _
      rw [hP, hP]
      abel
    rw [hidentity]
    calc
      _ ≤ _ := norm_sub_le _ _
      _ ≤ D k * ‖q k‖ + D k * ‖A (G τ) k‖ :=
        add_le_add (hinc k (A (G τ) k) (f k) (q k)).2.2
          (hinc k (A (G τ) k) (f k) (q k)).1
      _ ≤ c k * D k := by
        rw [← mul_add, mul_comm (c k)]
        apply mul_le_mul_of_nonneg_left _ (hD k)
        linarith [hc τ k, norm_nonneg (f k), norm_nonneg (G τ k)]

/-- Summing the modal translation majorants in L². NOTE §5. -/
public theorem PhaseAxisDifference.of_inputs
    (hprojection : PhaseAxisProjection.Stmt) (hbound : PhaseProjectedBound.Stmt)
    (hincrement : PhaseAxisIncrement.Stmt) : PhaseAxisDifference.Stmt := by
  classical
  intro ell M hell hM
  obtain ⟨B, hB, hcoercive⟩ := hbound ell M hell hM
  obtain ⟨K, hK, hmode⟩ := hincrement
  refine ⟨2 * B * K, by positivity, ?_⟩
  intro d m n hn hp A hA f q G c hG heq hc hampl u hu
  have htwo : exponent 2 = 2 := by norm_num [exponent]
  have hc₀ k : 0 ≤ c k := by
    have h := hampl 0 k
    linarith [norm_nonneg (f k), norm_nonneg (q k), norm_nonneg (G 0 k),
      norm_nonneg (A (G 0) k)]
  choose D hD hDL hinc using fun k => hmode n hn k u hu (hp k)
  let a : PhaseMode d → ℝ := fun k => c k * phaseModulus (phaseP n k) u
  have ha₀ k : 0 ≤ a k := mul_nonneg (hc₀ k) (modulus_bounds _ _ hu).1
  have ha : Summable a := by
    apply Summable.of_nonneg_of_le ha₀ _ (hc.mul_right (Real.sqrt u))
    intro k
    exact mul_le_mul_of_nonneg_left (modulus_bounds _ _ hu).2 (hc₀ k)
  have hm (k : PhaseMode d) : MemLp (c k • D k) 2 volume := by
    have h := (hDL k).1.const_smul (c k)
    rwa [htwo] at h
  let V : PhaseMode d → Lp ℝ 2 (volume : Measure ℝ) := fun k =>
    (hm k).toLp (c k • D k)
  have hnV (k : PhaseMode d) : ‖V k‖ ≤ K * a k := by
    have hnorm := (hDL k).2
    rw [normLp, htwo] at hnorm
    change ‖(hm k).toLp (c k • D k)‖ ≤ _
    rw [Lp.norm_toLp, toReal_eLpNorm, lpNorm_const_smul]
    change ‖c k‖ * lpNorm (D k) 2 volume ≤ _
    rw [Real.norm_of_nonneg (hc₀ k)]
    calc
      _ ≤ c k * (K * phaseModulus (phaseP n k) u) :=
        mul_le_mul_of_nonneg_left hnorm (hc₀ k)
      _ = K * a k := by unfold a; ring
  have hsV : Summable (fun k => ‖V k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnV (ha.mul_left K)
  let S : Lp ℝ 2 (volume : Measure ℝ) := ∑' k, V k
  have hS : ‖S‖ ≤ K * ∑' k, a k := by
    calc
      ‖S‖ ≤ ∑' k, ‖V k‖ := norm_tsum_le_tsum_norm hsV
      _ ≤ ∑' k, K * a k := hsV.tsum_le_tsum hnV (ha.mul_left K)
      _ = _ := tsum_mul_left
  have hsum : ∀ᵐ τ ∂volume, HasSum (fun k => c k * D k τ) (S τ) := by
    have hev : ∀ᵐ τ ∂volume, ∀ k, V k τ = c k * D k τ :=
      ae_all_iff.2 (fun k => (hm k).coeFn_toLp)
    have hv := Lp.hasSum_coeFn_tsum
      (tsum_enorm_ne_top_iff_summable_norm.2 hsV)
    filter_upwards [hev, hv] with τ hτ hsum
    simpa only [hτ] using hsum
  have hδ : MemLp (fun τ => G (τ + u) - G τ) 2 volume :=
    (hG.comp_measurePreserving (measurePreserving_add_right volume u)).sub hG
  refine ⟨by simpa only [htwo] using hδ, ?_⟩
  rw [normLp, htwo, ← toReal_eLpNorm, ← Lp.norm_toLp _ hδ]
  have hδS : ‖hδ.toLp _‖ ≤ (2 * B) * ‖S‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hsum, hδ.coeFn_toLp] with τ hτ hδτ
    obtain ⟨P, hP, hPn, hPi, hPa⟩ := hprojection n hn hp (τ + u)
    have hres := residual_bound heq c hampl τ u (fun k => D k τ) (fun k => hD k τ)
      (fun k x v w => hinc k m τ x v w) P hP hτ.summable
    have hpoint := hcoercive _ A P hA hPn hPi hPa (G (τ + u) - G τ)
    rw [hδτ]
    calc
      _ ≤ B * (‖(G (τ + u) - G τ) - P (G (τ + u) - G τ)‖ +
          ‖P (A (G (τ + u) - G τ))‖) := hpoint
      _ ≤ B * ((∑' k, c k * D k τ) + ∑' k, c k * D k τ) :=
        mul_le_mul_of_nonneg_left (add_le_add hres.1 hres.2) hB.le
      _ = (2 * B) * S τ := by rw [hτ.tsum_eq]; ring
      _ ≤ (2 * B) * ‖S τ‖ :=
        mul_le_mul_of_nonneg_left (le_abs_self (S τ)) (by positivity)
  calc
    _ ≤ (2 * B) * ‖S‖ := hδS
    _ ≤ (2 * B) * (K * ∑' k, a k) :=
      mul_le_mul_of_nonneg_left hS (by positivity)
    _ = _ := by unfold a; ring

end BoundaryLayers
