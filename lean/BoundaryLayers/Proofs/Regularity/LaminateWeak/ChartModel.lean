/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.LaminateWeak.LocalProfiles
import BoundaryLayers.Proofs.Regularity.ConeHead.NormalChart
import BoundaryLayers.Proofs.Regularity.LaminateCells.Pole
import BoundaryLayers.Proofs.Regularity.Series.Poles
import all BoundaryLayers.Proofs.Regularity.Interpolation.Separation

/-! The polar model and the height weights in a cap chart. -/

open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace

noncomputable section

namespace BoundaryLayers.LaminateWeak

variable {D : ℕ}

def chartModel (hd : 2 ≤ D + 1) (e : Point D →ₗᵢ[ℝ] Point (D + 1)) (q : ℝ)
    (y : Point D) : Vec (NeumannIndex (D + 1) 1) :=
  vec fun (l, k, _) => if l = 0 ∧ k ≠ 0 then
    -q * (e y ⟨1, by omega⟩ * e y k / ‖y‖) else 0

theorem chartModel_cone (hd : 2 ≤ D + 1) (e : Point D →ₗᵢ[ℝ] Point (D + 1)) (q : ℝ) :
    ∃ b B, ConeProfile b B ∧ cone 0 B =ᶠ[𝓝 0] chartModel hd e q := by
  classical
  let B (z : ℝ × Point D) : Vec (NeumannIndex (D + 1) 1) :=
    LocalForm.radialCutoff (1 / 2) (z.1 ^ 2) •
      vec fun (l, k, _) => if l = 0 ∧ k ≠ 0 then -q * (e z.2 ⟨1, by omega⟩ * e z.2 k) else 0
  have hB : ContDiff ℝ ∞ B := by
    apply ((LocalForm.radialCutoff_smooth _).comp (contDiff_fst.pow 2)).smul
    apply (contDiff_piLp 2).2
    rintro ⟨l, k, α⟩
    change ContDiff ℝ ∞ (fun z : ℝ × Point D =>
      if l = 0 ∧ k ≠ 0 then -q * (e z.2 ⟨1, by omega⟩ * e z.2 k) else 0)
    split_ifs with h
    · exact contDiff_const.mul (((contDiff_piLp_apply (i := (⟨1, by omega⟩ : Fin (D + 1))) 2).comp
        (e.contDiff.comp contDiff_snd)).mul ((contDiff_piLp_apply (i := k) 2).comp
        (e.contDiff.comp contDiff_snd)))
    · exact contDiff_const
  have hzero (z : ℝ × Point D) (hz : 1 / 2 ≤ z.1) : B z = 0 := by
    dsimp only [B]
    rw [LocalForm.radialCutoff_zero (by norm_num) (pow_le_pow_left₀ (by norm_num) hz 2), zero_smul]
  let S : Set (ℝ × Point D) := Icc 0 1 ×ˢ Metric.closedBall 0 2
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hbd (j : ℕ) : ∃ C : ℝ, ∀ z ∈ polarDomain (Point D), ‖iteratedFDeriv ℝ j B z‖ ≤ C := by
    obtain ⟨C, hC⟩ := hS.bddAbove_image
      ((hB.continuous_iteratedFDeriv (by simp : (j : ℕ∞) ≤ ∞)).norm.continuousOn)
    refine ⟨max C 0, fun z hz => ?_⟩
    by_cases hz' : z.1 ≤ 1
    · exact (hC (mem_image_of_mem _ ⟨⟨hz.1.le, hz'⟩,
        by simpa [Metric.mem_closedBall, dist_zero_right] using hz.2.2.le⟩)).trans
        (le_max_left _ _)
    · have hev : B =ᶠ[𝓝 z] fun _ => 0 := by
        have ht : ∀ᶠ y : ℝ × Point D in 𝓝 z, 1 / 2 < y.1 :=
          continuousAt_fst.eventually (lt_mem_nhds (by linarith))
        exact ht.mono fun _ hy => hzero _ hy.le
      rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
      exact le_max_right _ _
  choose b hb using hbd
  refine ⟨b, B, ⟨hB.contDiffOn, hb, fun z _ hz => hzero z (by linarith)⟩, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : Point D) (by norm_num : (0 : ℝ) < 1 / 4)]
    with y hy
  have hr : ‖y‖ ≤ 1 / 4 := (show ‖y‖ < 1 / 4 by simpa [Metric.mem_ball, dist_zero_right] using hy).le
  by_cases hy₀ : y = 0
  · subst y
    ext ⟨l, k, α⟩
    simp [chartModel, cone, vec]
  have hp := norm_ne_zero_iff.mpr hy₀
  have hcut : LocalForm.radialCutoff (1 / 2) (‖y‖ ^ 2) = 1 :=
    LocalForm.radialCutoff_one (by norm_num) (pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2)
  ext ⟨l, k, α⟩
  simp only [cone, sub_zero, B, hcut, one_smul, PiLp.smul_apply, smul_eq_mul, chartModel, vec,
    WithLp.ofLp_toLp, map_smul]
  split_ifs
  · field_simp [hp]
  · exact mul_zero _

theorem cap_height_weight {T : Set {k : Fin (D + 1) → ℤ // PrimitiveVector k}}
    {a : T → Point D} {M : ℕ → ℝ} (hM : ∀ j, 0 ≤ M j) (i₀ : T)
    (hi₀ : ‖lattice i₀.1.1‖ = 1)
    (hsep : ∀ i, ‖direction i₀.1.1 - direction i.1.1‖ ≤ 2 * ‖a i₀ - a i‖) :
    let b (i : T) (j : ℕ) := M j * (‖lattice i.1.1‖ ^ (D + 4))⁻¹
    Summable fun i : {i // i ≠ i₀} => (b i 0 + b i 1 + b i 2) / ‖a i₀ - a i‖ := by
  dsimp only
  let I := {i : T // i ≠ i₀}
  let f (i : I) : {k : Fin (D + 1) → ℤ // PrimitiveVector k} := i.1.1
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (Subtype.ext h)
  let C := M 0 + M 1 + M 2
  have hC : 0 ≤ C := add_nonneg (add_nonneg (hM 0) (hM 1)) (hM 2)
  have hs := ((LocalForm.summable_height (D + 1)).comp_injective hf).mul_left (2 * C)
  refine hs.of_nonneg_of_le (fun i => ?_) (fun i => ?_)
  · exact div_nonneg
      (add_nonneg (add_nonneg (mul_nonneg (hM 0) (by positivity))
        (mul_nonneg (hM 1) (by positivity))) (mul_nonneg (hM 2) (by positivity))) (norm_nonneg _)
  · let N := ‖lattice (f i).1‖
    have hN : 0 < N := lt_of_lt_of_le zero_lt_one (Interpolation.one_le_norm_lattice (f i).2.1)
    have hne : i₀.1.1 ≠ (f i).1 := fun h => i.2 (Subtype.ext (Subtype.ext h.symm))
    have hgap := ((RegLatticeSeparation.proof _ _ _ i₀.1.2.1 (f i).2.1).1).resolve_left
      (fun h => hne (Series.primitive_direction_injective i₀.1.2 (f i).2 h))
    change (‖lattice i₀.1.1‖ * N)⁻¹ ≤ ‖direction i₀.1.1 - direction (f i).1‖ at hgap
    rw [hi₀, one_mul] at hgap
    have hdist : N⁻¹ ≤ 2 * ‖a i₀ - a i‖ := hgap.trans (hsep i)
    have hpos : 0 < ‖a i₀ - a i‖ := by linarith [inv_pos.mpr hN]
    change (M 0 * (N ^ (D + 4))⁻¹ + M 1 * (N ^ (D + 4))⁻¹ +
      M 2 * (N ^ (D + 4))⁻¹) / ‖a i₀ - a i‖ ≤ 2 * C * (N ^ (D + 3))⁻¹
    rw [← add_mul, ← add_mul, div_le_iff₀ hpos, show D + 4 = D + 3 + 1 by omega, pow_succ, mul_inv]
    calc
      C * ((N ^ (D + 3))⁻¹ * N⁻¹) ≤ C * ((N ^ (D + 3))⁻¹ * (2 * ‖a i₀ - a i‖)) := by gcongr
      _ = _ := by ring

end BoundaryLayers.LaminateWeak
