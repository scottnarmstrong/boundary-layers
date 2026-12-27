/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Main.Expansion
import BoundaryLayers.Proofs.Expansion.Flat.Domain
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! No limit at a flat piece with a rational normal. Expansion paper, Proposition 1.4(i), Section 10. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology

namespace BoundaryLayers

open Flat

public theorem Expansion.FlatNoLimit.proof : Expansion.FlatNoLimit.Stmt := by
  have hν : ‖(basis 0 : Point 2)‖ = 1 := by simp [basis]
  let g : TwoScale 2 1 := fun z =>
    (bump (basis 0) 1 z.1 * Real.cos (2 * Real.pi * z.2 0)) • basis 0
  have hg : SmoothDatum g := by
    have hc : ∀ i : Fin 2, ContDiff ℝ ∞ fun z : Point 2 × Point 2 => z.2 i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
    refine ⟨?_, fun x y k => ?_⟩
    · exact (((bump (basis 0) 1).contDiff.comp contDiff_fst).mul
        (ContDiff.cos (contDiff_const.mul (hc 0)))).smul contDiff_const
    · have h : 2 * Real.pi * (y + lattice k) 0 =
          2 * Real.pi * y 0 + (k 0 : ℝ) * (2 * Real.pi) := by
        change 2 * Real.pi * (y 0 + (k 0 : ℝ)) = _
        ring
      simp only [g, h, Real.cos_add_int_mul_two_pi]
  refine ⟨dom (basis 0) hν 1, g, x₀ (basis 0) 1, flatPiece_dom hν 1, hg, x₀_mem hν 1,
    fun u hu => ?_⟩
  have hharm : ∀ ε > 0, Harm (dom (basis 0) hν 1) (fun y => u ε y 0) := fun ε hε =>
    harm_of_field (hu ε hε).smooth (hu ε hε).equation
  have htrace : ∀ ε > 0, ∀ p ∈ (dom (basis 0) hν 1).boundary,
      u ε p 0 = bump (basis 0) 1 p * Real.cos (2 * Real.pi / ε) := by
    intro ε hε p hp
    rw [(hu ε hε).trace p hp]
    have h1 : (g (p, ε⁻¹ • p)) 0 =
        bump (basis 0) 1 p * Real.cos (2 * Real.pi * (ε⁻¹ * p 0)) := by
      simp [g, basis]
    rw [h1]
    by_cases h : bump (basis 0) 1 p = 0
    · rw [h, zero_mul, zero_mul]
    · have h2 := (bump_support hp h).1
      have h3 : inner ℝ p (basis 0 : Point 2) = p 0 := by
        simp [basis, EuclideanSpace.inner_single_right]
      have h4 : p 0 = 1 := by linarith
      rw [h4, mul_one, div_eq_mul_inv]
  set c := u 1 (x₀ (basis 0) 1) 0 with hc
  have hcpos : 0 < c := by
    have h := barrier hν 1 (hharm 1 one_pos) (fun p hp => by
      rw [htrace 1 one_pos p hp, div_one, Real.cos_two_pi, mul_one])
    exact h.1.trans_le h.2
  have hval : ∀ ε > 0, u ε (x₀ (basis 0) 1) 0 = Real.cos (2 * Real.pi / ε) * c := by
    intro ε hε
    have h := abs_le_of_harm ((hharm ε hε).sub ((hharm 1 one_pos).const_mul
      (Real.cos (2 * Real.pi / ε)))) (M := 0) (fun p hp => by
        rw [htrace ε hε p hp, htrace 1 one_pos p hp, div_one, Real.cos_two_pi, mul_one,
          mul_comm, sub_self, abs_zero]) _ (subset_closure (x₀_mem hν 1))
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h)
  rintro ⟨L, hL⟩
  have hseq : ∀ t : ℝ, 0 < t → Tendsto (fun n : ℕ => ((n : ℝ) + t)⁻¹) atTop (𝓝[>] 0) := by
    intro t ht
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · exact tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ t tendsto_natCast_atTop_atTop)
    · exact inv_pos.2 (by positivity : (0 : ℝ) < n + t)
  have hL0 : Tendsto (fun ε => u ε (x₀ (basis 0) 1) 0) (𝓝[>] 0) (𝓝 (L 0)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.tendsto L).comp hL
  have hlim : ∀ t : ℝ, 0 < t → L 0 = Real.cos (2 * Real.pi * t) * c := by
    intro t ht
    refine tendsto_nhds_unique (hL0.comp (hseq t ht)) (tendsto_const_nhds.congr fun n => ?_)
    have hn : (0 : ℝ) < n + t := by positivity
    rw [Function.comp_apply, hval _ (inv_pos.2 hn), div_inv_eq_mul,
      show 2 * Real.pi * ((n : ℝ) + t) = 2 * Real.pi * t + n * (2 * Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi]
  have h1 := hlim 1 one_pos
  have h2 := hlim (1 / 2) (by norm_num)
  rw [mul_one, Real.cos_two_pi] at h1
  rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi] at h2
  linarith

end BoundaryLayers
