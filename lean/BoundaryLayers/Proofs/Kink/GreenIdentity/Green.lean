/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Kink.Energy
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! Green identity for the scalar example. -/

open MeasureTheory Set
open scoped ENNReal ContDiff

noncomputable section

namespace BoundaryLayers

private theorem kinkGradMem {d : ℕ} {n : Point d} {v : LiftFunction d 1}
    (hv : LiftClass n v) : MemLp (Kink.grad n v) 2 (cylinderMeasure d) := by
  have h (i : Fin d) : MemLp (liftDeriv n i v) 2 (cylinderMeasure d) := by
    let L := (continuousMultilinearCurryFin0 ℝ (Point d × ℝ) (Value 1)).toContinuousLinearEquiv
    have hm := L.toContinuousLinearMap.comp_memLp'
      (show MemLp (iteratedFDeriv ℝ 0 (liftDeriv n i v)) 2 (cylinderMeasure d) from hv.2.2 i 0)
    simpa [L, Function.comp_def] using hm
  exact MemLp.of_eval_piLp fun i => (h i).eval_piLp 0

private theorem kinkInnerIntegral {d : ℕ} {f g : Point d × ℝ → Point d}
    (hf : MemLp f 2 (cylinderMeasure d)) (hg : MemLp g 2 (cylinderMeasure d)) :
    Integrable (fun z => inner ℝ (f z) (g z)) (cylinderMeasure d) ∧
      |∫ z, inner ℝ (f z) (g z) ∂cylinderMeasure d| ≤
        ‖hf.toLp f‖ * normLp 2 (cylinderMeasure d) g := by
  let F := hf.toLp f
  let G := hg.toLp g
  have hae : (fun z => inner ℝ (F z) (G z)) =ᵐ[cylinderMeasure d]
      (fun z => inner ℝ (f z) (g z)) :=
    hf.coeFn_toLp.comp₂ (inner ℝ) hg.coeFn_toLp
  refine ⟨(L2.integrable_inner F G).congr hae, ?_⟩
  rw [← integral_congr_ae hae, ← L2.inner_def]
  simpa [F, G, Lp.norm_toLp, normLp, exponent, lpNorm] using abs_real_inner_le_norm F G

public theorem KinkGreen.of_inputs (hc : KinkCompactGreen.Stmt)
    (ht : KinkTraceApprox.Stmt) : KinkGreen.Stmt := by
  intro d a M ha hp hM n hn v w hv hw he
  let f : Point d × ℝ → Point d := fun z => a (z.1 - z.2 • n) • Kink.grad n v z
  have hm := kinkGradMem hv
  have hphase : Continuous (fun z : Point d × ℝ => z.1 - z.2 • n) :=
    continuous_fst.sub (continuous_snd.smul continuous_const)
  have hf : MemLp f 2 (cylinderMeasure d) := by
    apply hm.of_le_mul (((ha.continuous.comp hphase).aestronglyMeasurable).smul
      hm.aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun z => by
      dsimp [f]
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
  have hi : Integrable (fun z => a (z.1 - z.2 • n) *
      inner ℝ (Kink.grad n v z) (Kink.grad n w z)) (cylinderMeasure d) := by
    simpa only [f, real_inner_smul_left] using (kinkInnerIntegral hf (kinkGradMem hw)).1
  obtain ⟨w₀, hw₀, htrace₀, _⟩ := ht n hn w hw 1 zero_lt_one
  have hface := (hc a ha hp n v w₀ hv hw₀ he).1
  simp only [htrace₀] at hface
  refine ⟨hface, ?_⟩
  let B := average (fun θ => Kink.face a n v θ * w (θ, 0) 0)
  change Kink.pairing a n v w = B
  have happ (ε : ℝ) (hε : 0 < ε) :
      |B - Kink.pairing a n v w| ≤ ‖hf.toLp f‖ * ε := by
    obtain ⟨u, hu, htrace, herr⟩ := ht n hn w hw ε hε
    obtain ⟨_, hui, hpair⟩ := hc a ha hp n v u hv hu he
    have hB : Kink.pairing a n v u = B := by
      simpa only [htrace, B] using hpair
    have hmem : MemLp (fun z => Kink.grad n u z - Kink.grad n w z) 2
        (cylinderMeasure d) := by
      simpa [exponent] using herr.1
    have hdiff : B - Kink.pairing a n v w =
        ∫ z, inner ℝ (f z) (Kink.grad n u z - Kink.grad n w z) ∂cylinderMeasure d := by
      rw [← hB, Kink.pairing, Kink.pairing, ← integral_sub hui hi]
      congr 1
      funext z
      simp only [f, real_inner_smul_left, inner_sub_right]
    rw [hdiff]
    exact (kinkInnerIntegral hf hmem).2.trans
      (mul_le_mul_of_nonneg_left herr.2 (norm_nonneg _))
  by_contra hne
  have hpos : 0 < |B - Kink.pairing a n v w| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  let ε := |B - Kink.pairing a n v w| / (‖hf.toLp f‖ + 1)
  have hden : 0 < ‖hf.toLp f‖ + 1 := by positivity
  have hε : 0 < ε := div_pos hpos hden
  have hlt : ‖hf.toLp f‖ * ε < |B - Kink.pairing a n v w| := calc
    _ < (‖hf.toLp f‖ + 1) * ε := mul_lt_mul_of_pos_right (by linarith) hε
    _ = _ := by dsimp [ε]; field_simp
  exact (not_lt_of_ge (happ ε hε)) hlt

end BoundaryLayers
