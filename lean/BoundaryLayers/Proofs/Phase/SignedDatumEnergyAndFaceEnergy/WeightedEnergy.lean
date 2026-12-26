/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Phase.Weights
public import BoundaryLayers.Statements.Phase.Dictionary

/-! NOTE §3; SZ17 L1395–1428 and SZ16 L110–126. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem weight_pos (s : ℤ) (k : PhaseMode d) : 0 < phaseWeight 1 s k := by
  unfold phaseWeight
  positivity

private theorem weight_succ (s : ℤ) (k : PhaseMode d) :
    phaseWeight 1 (s + 1) k = phaseWeight 1 s k * (1 + ‖lattice k‖) := by
  simp only [phaseWeight, one_mul]
  rw [zpow_add₀ (by positivity : 1 + ‖lattice k‖ ≠ 0), zpow_one]

public theorem phaseEnergy_p_bound (n : Point d) (hn : ‖n‖ = 1) (k : PhaseMode d) :
    phaseP n k ≤ (4 * Real.pi) * (1 + ‖lattice k‖)^2 := by
  have h := norm_inner_le_norm (𝕜 := ℝ) n (phaseFreq k)
  rw [hn, one_mul] at h
  have hi : ‖inner ℝ n (phaseFreq k) • n‖ ≤ ‖phaseFreq k‖ := by
    rw [norm_smul, hn, mul_one]
    exact h
  have hp : phaseP n k ≤ 2 * ‖phaseFreq k‖ := by
    unfold phaseP project
    linarith [norm_sub_le (phaseFreq k) (inner ℝ n (phaseFreq k) • n)]
  rw [phaseFreq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hp
  nlinarith [norm_nonneg (lattice k), Real.pi_pos,
    mul_nonneg Real.pi_pos.le (sq_nonneg ‖lattice k‖),
    mul_nonneg Real.pi_pos.le (norm_nonneg (lattice k))]

private theorem tangent_symbol_le (n : Point d) (hn : ‖n‖ = 1) (k : PhaseMode d)
    (i j : Fin d) : ‖cellSymbol k (tangent n i j)‖ ≤ 2 * phaseP n k := by
  have ho : inner ℝ n (tangent n i j) = 0 := by
    simp [tangent, inner_sub_right, inner_smul_right, basis,
      EuclideanSpace.inner_single_right, mul_comm]
  have he : inner ℝ (phaseFreq k) (tangent n i j) =
      inner ℝ (project n (phaseFreq k)) (tangent n i j) := by
    simp [project, inner_sub_left, real_inner_smul_left, ho]
  have ht : ‖tangent n i j‖ ≤ 2 := by
    have h i := (PiLp.norm_apply_le n i).trans_eq hn
    refine (norm_sub_le _ _).trans ?_
    simp only [tangent, norm_smul, basis, EuclideanSpace.single, PiLp.norm_single,
      norm_one, mul_one] at *
    linarith [h i, h j]
  have hs : ‖cellSymbol k (tangent n i j)‖ =
      ‖inner ℝ (phaseFreq k) (tangent n i j)‖ := by
    simp [cellSymbol, phaseFreq, real_inner_smul_left]
  rw [hs, he]
  exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
    (by simpa [phaseP, mul_comm] using (mul_le_mul_of_nonneg_left ht
      (norm_nonneg (project n (phaseFreq k)))))

private theorem sq_summable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : ℤ} {u : PhaseMode d → F} {x : PhaseSeq d F}
    (hx : PhaseRep 1 s u x) :
    Summable (fun k => (phaseWeight 1 s k * ‖u k‖)^2) := by
  have h := (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  unfold PhaseRep at hx
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, hx, norm_smul,
    Real.norm_eq_abs, abs_of_pos (weight_pos s _)] using h

private theorem norm_sq_tsum {F : Type*} [NormedAddCommGroup F]
    (x : PhaseSeq d F) : ‖x‖^2 = ∑' k, ‖x k‖^2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x

private theorem scalar_spectrum (hp : PhaseSpectrumParseval.Stmt)
    (s : ℤ) (f : Field d m) (hf : TorusSmooth f) :
    ∃ x : PhaseSeq d ℝ, (∀ k, x k = phaseWeight 1 s k * ‖phaseSlice f k‖) ∧
      ‖x‖ = phaseNorm s (phaseSlice f) := by
  obtain ⟨u, hu, _⟩ := (hp f hf).2.2 1 s one_pos
  have h := sq_summable hu
  let a : PhaseMode d → ℝ := fun k => phaseWeight 1 s k * ‖phaseSlice f k‖
  have ha : Memℓp a 2 := by
    apply memℓp_gen
    simpa only [a, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs,
      sq_abs] using h
  let x : PhaseSeq d ℝ := ⟨a, ha⟩
  refine ⟨x, fun _ => rfl, ?_⟩
  have he : ‖x‖^2 = ∑' k, (phaseWeight 1 s k * ‖phaseSlice f k‖)^2 := by
    rw [norm_sq_tsum]
    apply tsum_congr
    intro k
    change ‖a k‖^2 = _
    simp [a, Real.norm_eq_abs, abs_of_pos (weight_pos s k)]
  rw [phaseNorm, ← he, Real.sqrt_sq (norm_nonneg _)]

private theorem trace_datum_bound (hp : PhaseSpectrumParseval.Stmt)
    (n : Point d) (hn : ‖n‖ = 1) (s : ℤ) (f : Field d m) (hf : TorusSmooth f) :
    phaseTraceEnergy n s (phaseSlice f) ≤
      Real.sqrt (4 * Real.pi) * phaseNorm (s + 1) (phaseSlice f) := by
  obtain ⟨x, hx, hnorm⟩ := scalar_spectrum hp (s + 1) f hf
  have hsum : Summable (fun k => (4 * Real.pi) * ‖x k‖^2) :=
    by
      have hh : Summable (fun k => ‖x k‖^2) := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      exact hh.mul_left _
  have hle (k : PhaseMode d) :
      phaseP n k * (phaseWeight 1 s k * ‖phaseSlice f k‖)^2 ≤
        (4 * Real.pi) * ‖x k‖^2 := by
    rw [hx, weight_succ, Real.norm_eq_abs, sq_abs]
    calc
      _ ≤ ((4 * Real.pi) * (1 + ‖lattice k‖)^2) *
          (phaseWeight 1 s k * ‖phaseSlice f k‖)^2 :=
        mul_le_mul_of_nonneg_right (phaseEnergy_p_bound n hn k) (sq_nonneg _)
      _ = _ := by ring
  have hs := Summable.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (sq_nonneg _)) hle hsum
  unfold phaseTraceEnergy
  calc
    _ ≤ Real.sqrt (∑' k, (4 * Real.pi) * ‖x k‖^2) :=
      Real.sqrt_le_sqrt (hs.tsum_le_tsum hle hsum)
    _ = _ := by rw [tsum_mul_left, ← norm_sq_tsum x, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (norm_nonneg _), hnorm]

private theorem flux_datum_bound (hp : PhaseSpectrumParseval.Stmt)
    (n : Point d) (hn : ‖n‖ = 1) (s : ℤ) (w : Fin d → Fin d → Field d m)
    (hw : ∀ i j, TorusSmooth (w i j)) (h : PhaseMode d → PhaseVec (Fin m))
    (hh : ∀ k, h k = ∑ i, ∑ j, cellSymbol k (tangent n i j) • phaseSlice (w i j) k) :
    phaseFluxEnergy n s h ≤
      2 * Real.sqrt (4 * Real.pi) * ∑ i, ∑ j, phaseNorm (s + 1) (phaseSlice (w i j)) := by
  classical
  choose x hx hnrm using fun i j => scalar_spectrum hp (s + 1) (w i j) (hw i j)
  let X : PhaseSeq d ℝ := ∑ i, ∑ j, x i j
  have hX (k : PhaseMode d) :
      X k = (phaseWeight 1 s k * (1 + ‖lattice k‖)) *
        ∑ i, ∑ j, ‖phaseSlice (w i j) k‖ := by
    simp only [X, lp.coeFn_sum, Finset.sum_apply, hx, weight_succ, Finset.mul_sum]
  have hXnorm : ‖X‖ ≤ ∑ i, ∑ j, phaseNorm (s + 1) (phaseSlice (w i j)) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (norm_sum_le _ _).trans (by simp [hnrm])
  have hle (k : PhaseMode d) :
      (phaseWeight 1 s k * ‖h k‖)^2 / phaseP n k ≤
        (16 * Real.pi) * ‖X k‖^2 := by
    have hp0 : 0 ≤ phaseP n k := norm_nonneg _
    rcases hp0.eq_or_lt with he | he
    · simp [← he]
      positivity
    have hw0 := (weight_pos s k).le
    have hx0 : 0 ≤ X k := by rw [hX]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hx0, hX, div_le_iff₀ he]
    have hnorm : ‖h k‖ ≤ 2 * phaseP n k * ∑ i, ∑ j, ‖phaseSlice (w i j) k‖ := by
      rw [hh, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (tangent_symbol_le n hn k i j) (norm_nonneg _)
    have hz : 0 ≤ ∑ i, ∑ j, ‖phaseSlice (w i j) k‖ := by positivity
    calc
      _ ≤ (phaseWeight 1 s k * (2 * phaseP n k *
          ∑ i, ∑ j, ‖phaseSlice (w i j) k‖))^2 := by
        gcongr
      _ = (4 * phaseP n k) * phaseP n k *
          (phaseWeight 1 s k * ∑ i, ∑ j, ‖phaseSlice (w i j) k‖)^2 := by ring
      _ ≤ (4 * ((4 * Real.pi) * (1 + ‖lattice k‖)^2)) * phaseP n k *
          (phaseWeight 1 s k * ∑ i, ∑ j, ‖phaseSlice (w i j) k‖)^2 := by
        gcongr
        exact phaseEnergy_p_bound n hn k
      _ = _ := by ring
  have hsum : Summable (fun k => (16 * Real.pi) * ‖X k‖^2) :=
    by
      have hh : Summable (fun k => ‖X k‖^2) := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          (lp.memℓp X).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      exact hh.mul_left _
  have hs := Summable.of_nonneg_of_le (fun k => div_nonneg (sq_nonneg _) (norm_nonneg _)) hle hsum
  unfold phaseFluxEnergy
  calc
    _ ≤ Real.sqrt (∑' k, (16 * Real.pi) * ‖X k‖^2) :=
      Real.sqrt_le_sqrt (hs.tsum_le_tsum hle hsum)
    _ = 2 * Real.sqrt (4 * Real.pi) * ‖X‖ := by
      rw [tsum_mul_left, ← norm_sq_tsum X, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (norm_nonneg _), show 16 * Real.pi = 4 * (4 * Real.pi) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      have h4 : Real.sqrt (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4]
    _ ≤ _ := mul_le_mul_of_nonneg_left hXnorm (by positivity)

public theorem PhaseWeightedEnergy.of_inputs (hc : PhaseEnergyCore.Stmt)
    (ht : PhaseTangentFourier.Stmt) (hp : PhaseSpectrumParseval.Stmt) :
    PhaseWeightedEnergy.Stmt := by
  intro d s hd
  obtain ⟨r, hr⟩ := hc d s hd
  refine ⟨r, ?_⟩
  intro m ell M hm hell hM
  obtain ⟨C, hC, hcore⟩ := hr m ell M hm hell hM
  refine ⟨C * (2 * Real.sqrt (4 * Real.pi)), by positivity, ?_⟩
  intro A hA hEll hB n g v hn hv
  cases g with
  | inl f =>
    obtain ⟨hf, hv, he, hface⟩ := hv
    have H := (hcore A hA hEll hB n v hn hv he).1
    have hEq : phaseU n v 0 = phaseSlice f := by
      unfold phaseU phaseMoving
      simp only [zero_smul, add_zero]
      rw [show (fun y => v (y, 0)) = f from funext hface]
    rw [hEq] at H
    refine ⟨H.1, H.2.trans ?_⟩
    have hb := trace_datum_bound hp n hn.1 s f hf
    change C * phaseTraceEnergy n s (phaseSlice f) ≤
      C * (2 * Real.sqrt (4 * Real.pi)) * phaseNorm (s + 1) (phaseSlice f)
    calc
      _ ≤ C * (Real.sqrt (4 * Real.pi) * phaseNorm (s + 1) (phaseSlice f)) :=
        mul_le_mul_of_nonneg_left hb hC.le
      _ ≤ _ := by unfold phaseNorm; nlinarith [Real.sqrt_nonneg (4 * Real.pi),
        mul_nonneg hC.le (mul_nonneg (Real.sqrt_nonneg (4 * Real.pi))
          (Real.sqrt_nonneg (∑' k, (phaseWeight 1 (s + 1) k * ‖phaseSlice f k‖)^2)))]
  | inr w =>
    obtain ⟨hw, hv, he, _, _, _, _, hface⟩ := hv
    have H := (hcore A hA hEll hB n v hn hv he).2
    have hEq : traceFlux A n v = liftTangentDatum n w := by
      funext y
      exact hface y
    refine ⟨H.1, H.2.trans ?_⟩
    have hb := flux_datum_bound hp n hn.1 s w hw (phaseSlice (traceFlux A n v))
      (fun k => by rw [hEq]; exact (ht n v w hv hw k).1)
    change C * phaseFluxEnergy n s (phaseSlice (traceFlux A n v)) ≤
      C * (2 * Real.sqrt (4 * Real.pi)) * ∑ i, ∑ j, phaseNorm (s + 1) (phaseSlice (w i j))
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hb hC.le

end BoundaryLayers
