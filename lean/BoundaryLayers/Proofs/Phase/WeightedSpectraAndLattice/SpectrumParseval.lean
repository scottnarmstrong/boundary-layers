/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Phase.Dictionary
import BoundaryLayers.Proofs.Cell.Fourier.Main
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Componentwise Parseval and weighted spectra, AKMP L444–468 and NOTE §3. -/

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace BoundaryLayers

variable {d : ℕ} {ι : Type} [Fintype ι]

private def component (i : ι) : Vec ι →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : ι => ℝ) i)

private theorem component_smooth {g : Point d → Vec ι} (hg : TorusSmooth g) (i : ι) :
    TorusSmooth (fun x => (g x i : ℂ)) :=
  ⟨(component i).contDiff.comp hg.1, fun x z => congrArg (component i) (hg.2 x z)⟩

private theorem slice_parseval {g : Point d → Vec ι} (hg : TorusSmooth g) :
    MemLp g 2 (torus d) ∧ phaseNorm 0 (phaseSlice g) = normLp 2 (torus d) g := by
  classical
  have h (i : ι) := TorusParseval.proof d _ (component_smooth hg i)
  have hnorm (x : Point d) : ‖g x‖ ^ 2 = ∑ i, ‖(g x i : ℂ)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Complex.norm_real]
  have hint : Integrable (fun x => ‖g x‖ ^ 2) (torus d) := by
    simpa only [hnorm] using integrable_finsetSum Finset.univ (fun i _ => (h i).1)
  have hm : MemLp g 2 (torus d) :=
    (memLp_two_iff_integrable_sq_norm hg.1.continuous.aestronglyMeasurable).2 hint
  refine ⟨hm, ?_⟩
  have hh := hasSum_sum (s := Finset.univ) (fun i _ => (h i).2)
  have hl (k : PhaseMode d) : ‖phaseSlice g k‖ ^ 2 =
      ∑ i, ‖cellCoeff (fun x => (g x i : ℂ)) k‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    rfl
  have hp : exponent 2 = 2 := by norm_num [exponent]
  rw [phaseNorm, normLp, hp,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hm.aestronglyMeasurable]
  simp only [phaseWeight, zpow_zero, one_mul, hl]
  rw [hh.tsum_eq]
  simp only [average]
  rw [← integral_finsetSum Finset.univ (fun i _ => (h i).1)]
  simp_rw [← hnorm]
  norm_num [Real.sqrt_eq_rpow, Real.rpow_two]

private theorem scaled_weight_bound (eps : ℝ) (s : ℤ) (he : 0 < eps) (k : PhaseMode d) :
    0 < phaseWeight eps s k ∧
      phaseWeight eps s k ≤ (max 1 eps) ^ s.natAbs * cellWeight k ^ s.natAbs := by
  have ha : 1 ≤ 1 + eps * ‖lattice k‖ := by linarith [mul_nonneg he.le (norm_nonneg (lattice k))]
  have hb : 1 + eps * ‖lattice k‖ ≤ max 1 eps * cellWeight k := by
    unfold cellWeight
    nlinarith [le_max_left 1 eps, mul_nonneg (sub_nonneg.mpr (le_max_right 1 eps))
      (norm_nonneg (lattice k))]
  unfold phaseWeight
  refine ⟨zpow_pos (by positivity) _, ?_⟩
  calc
    _ ≤ (1 + eps * ‖lattice k‖) ^ (s.natAbs : ℤ) :=
      zpow_le_zpow_right₀ ha (by omega)
    _ = (1 + eps * ‖lattice k‖) ^ s.natAbs := zpow_natCast _ _
    _ ≤ (max 1 eps * cellWeight k) ^ s.natAbs :=
      pow_le_pow_left₀ (by positivity) hb _
    _ = _ := mul_pow _ _ _

private theorem weighted_square_sum {g : Point d → Vec ι} (hg : TorusSmooth g)
    (eps : ℝ) (s : ℤ) (he : 0 < eps) :
    Summable (fun k => ‖phaseWeight eps s k • phaseSlice g k‖ ^ 2) := by
  classical
  let r := s.natAbs
  let C := (max 1 eps) ^ r
  have hs (i : ι) : Summable (fun k : PhaseMode d =>
      cellWeight k ^ r * ‖cellCoeff (fun x => (g x i : ℂ)) k‖) := by
    obtain ⟨B, -, hB⟩ := (TorusSmoothData.proof d _ (component_smooth hg i)).2 (r + d + 2)
    obtain ⟨D, -, hD⟩ := TorusFourierDecay.proof d r
    exact (hD _ B (component_smooth hg i) hB).1
  have hsq (i : ι) : Summable (fun k : PhaseMode d =>
      (phaseWeight eps s k * ‖cellCoeff (fun x => (g x i : ℂ)) k‖) ^ 2) := by
    let a (k : PhaseMode d) := cellWeight k ^ r * ‖cellCoeff (fun x => (g x i : ℂ)) k‖
    have ha (k) : 0 ≤ a k := by dsimp [a, cellWeight]; positivity
    have hsum : Summable a := hs i
    have hb (k) : a k ≤ ∑' j, a j := hsum.le_tsum k (fun j _ => ha j)
    refine (hsum.mul_left (C ^ 2 * ∑' j, a j)).of_nonneg_of_le (fun _ => sq_nonneg _) ?_
    intro k
    have hw := scaled_weight_bound eps s he k
    have hl : 0 ≤ phaseWeight eps s k * ‖cellCoeff (fun x => (g x i : ℂ)) k‖ :=
      mul_nonneg hw.1.le (norm_nonneg _)
    have hle : phaseWeight eps s k * ‖cellCoeff (fun x => (g x i : ℂ)) k‖ ≤ C * a k := by
      rw [show C * a k = (C * cellWeight k ^ r) * ‖cellCoeff (fun x => (g x i : ℂ)) k‖ by
        dsimp [a]; ring]
      exact mul_le_mul_of_nonneg_right hw.2 (norm_nonneg _)
    calc
      _ ≤ (C * a k) ^ 2 := pow_le_pow_left₀ hl hle 2
      _ = C ^ 2 * (a k * a k) := by ring
      _ ≤ C ^ 2 * ((∑' j, a j) * a k) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb k) (ha k)) (sq_nonneg _)
      _ = _ := by ring
  have ht := (hasSum_sum (s := Finset.univ) (fun i _ => (hsq i).hasSum)).summable
  convert ht using 1
  funext k
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i _
  change ‖phaseWeight eps s k • cellCoeff (fun x => (g x i : ℂ)) k‖ ^ 2 = _
  rw [norm_smul, Real.norm_of_nonneg (scaled_weight_bound eps s he k).1.le]

/-- Smooth slices have genuine weighted square-summable spectra. -/
public theorem PhaseSpectrumParseval.proof : PhaseSpectrumParseval.Stmt := by
  intro d ι _ g hg
  obtain ⟨hm, hp⟩ := slice_parseval hg
  refine ⟨hm, hp, ?_⟩
  intro eps s he
  let x : PhaseSeq d (PhaseVec ι) := ⟨_, memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using weighted_square_sum hg eps s he)⟩
  refine ⟨x, fun _ => rfl, ?_⟩
  intro heq
  subst eps
  have hx := (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x).tsum_eq
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hx
  rw [phaseNorm, ← Real.sqrt_sq (norm_nonneg x), ← hx]
  congr 1
  apply tsum_congr
  intro k
  change ‖phaseWeight 1 s k • phaseSlice g k‖ ^ 2 = (phaseWeight 1 s k * ‖phaseSlice g k‖) ^ 2
  rw [norm_smul, Real.norm_of_nonneg (scaled_weight_bound 1 s one_pos k).1.le]

end BoundaryLayers
