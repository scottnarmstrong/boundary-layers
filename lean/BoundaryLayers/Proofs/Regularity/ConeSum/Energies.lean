/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeSum.Geometry
import BoundaryLayers.Proofs.Regularity.Ball.Modes
import Mathlib.Analysis.PSeries

/-! The summable energy majorant. -/

noncomputable section

open Filter Topology

namespace BoundaryLayers.ConeSum

variable {d : ℕ}

public theorem lattice_smul_int (c : ℤ) (k : PhaseMode d) :
    lattice (c • k) = (c : ℝ) • lattice k := by
  ext i
  simp [lattice, vec]

public theorem norm_lattice_smul_int (c : ℤ) (k : PhaseMode d) :
    ‖lattice (c • k)‖ = |(c : ℝ)| * ‖lattice k‖ := by
  rw [lattice_smul_int, norm_smul, Real.norm_eq_abs]

private theorem norm_phaseFreq_smul_int (c : ℤ) (k : PhaseMode d) :
    ‖phaseFreq (c • k)‖ = (2 * Real.pi * ‖lattice k‖) * |(c : ℝ)| := by
  rw [phaseFreq, norm_smul, norm_lattice_smul_int, Real.norm_of_nonneg (by positivity)]
  ring

private theorem summable_weight : Summable (fun c : ℤ => ((1 + |(c : ℝ)|) ^ 2)⁻¹) := by
  have hs : Summable (fun c : ℤ => ((c : ℝ) ^ 2)⁻¹) := by
    simpa only [one_div] using (Real.summable_one_div_int_pow (p := 2)).mpr (by decide)
  apply Summable.of_nonneg_of_le (f := fun c : ℤ => ((c : ℝ) ^ 2)⁻¹ + (if c = 0 then 1 else 0))
  · intro c
    positivity
  · intro c
    by_cases hc : c = 0
    · simp [hc]
    · rw [ite_eq_right hc, add_zero]
      have hc' : 0 < |(c : ℝ)| := abs_pos.mpr (by exact_mod_cast hc)
      calc
        _ ≤ (|(c : ℝ)| ^ 2)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_left₀ hc'.le (by linarith) 2)
        _ = _ := by rw [sq_abs]
  · exact hs.add (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable

/-- A uniform inverse-cubic bound on one coefficient gives a summable energy majorant. -/
public theorem energySumLimit {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (k : PhaseMode d) (x y : ℕ → ℤ → F) (x₀ y₀ : ℤ → F)
    (S : ℕ → ℤ → F →L[ℂ] F) (S₀ : ℤ → F →L[ℂ] F)
    (hx : ∀ c, c ≠ 0 → Tendsto (fun R => x R c) atTop (𝓝 (x₀ c)))
    (hy : ∀ c, c ≠ 0 → Tendsto (fun R => y R c) atTop (𝓝 (y₀ c)))
    (hS : ∀ c, c ≠ 0 → Tendsto (fun R => S R c) atTop (𝓝 (S₀ c)))
    {a b B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hB : 0 ≤ B)
    (hbound : ∀ R c, c ∈ slowIndices R k →
      ‖x R c‖ ≤ a * ((1 + |(c : ℝ)|) ^ 3)⁻¹ ∧ ‖y R c‖ ≤ b ∧ ‖S R c‖ ≤ B) :
    Tendsto (fun R => ∑ c ∈ slowIndices R k,
        ‖phaseFreq (c • k)‖ * (inner ℂ (y R c) (S R c (x R c))).re) atTop
      (𝓝 (∑' c, ‖phaseFreq (c • k)‖ * (inner ℂ (y₀ c) (S₀ c (x₀ c))).re)) := by
  let C := 2 * Real.pi * ‖lattice k‖ * b * B * a
  refine slowSumLimit (majorant := fun c => C * ((1 + |(c : ℝ)|) ^ 2)⁻¹) ?_
    (summable_weight.mul_left C) (fun _ => by dsimp [C]; positivity) ?_ ?_
  · simp [Ball.phaseFreq_zero]
  · intro c hc
    exact ((Complex.continuous_re.tendsto _).comp
      ((hy c hc).inner ((continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
        ((hS c hc).prodMk_nhds (hx c hc))))).const_mul _
  · intro R c hc
    obtain ⟨hx', hy', hS'⟩ := hbound R c hc
    have hnorm : ‖S R c (x R c)‖ ≤ B * (a * ((1 + |(c : ℝ)|) ^ 3)⁻¹) :=
      ((S R c).le_opNorm _).trans (mul_le_mul hS' hx' (norm_nonneg _) hB)
    have hIn : |(inner ℂ (y R c) (S R c (x R c))).re| ≤
        b * (B * (a * ((1 + |(c : ℝ)|) ^ 3)⁻¹)) :=
      (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
        (mul_le_mul hy' hnorm (norm_nonneg _) hb))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _), norm_phaseFreq_smul_int]
    refine (mul_le_mul_of_nonneg_left hIn (by positivity)).trans ?_
    calc
      _ = C * (|(c : ℝ)| * ((1 + |(c : ℝ)|) ^ 3)⁻¹) := by dsimp [C]; ring
      _ ≤ C * ((1 + |(c : ℝ)|) ^ 2)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (by dsimp [C]; positivity)
        have hp : 0 < 1 + |(c : ℝ)| := by positivity
        field_simp
        nlinarith [abs_nonneg (c : ℝ)]

end BoundaryLayers.ConeSum
