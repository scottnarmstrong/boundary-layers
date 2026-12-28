/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Tail
import BoundaryLayers.Proofs.Cell.Fourier.Main
import BoundaryLayers.Proofs.Cell.FourierNorms.Synthesis
import all BoundaryLayers.Proofs.Cell.PeriodicParts.PeriodicParts
import Mathlib.Analysis.Normed.Group.Tannery

/-! Synthesis of the Dirichlet tail from the limiting free coefficients. -/

open Filter
open scoped Topology

noncomputable section

namespace BoundaryLayers.RationalLimit

variable {d m : ℕ}

public theorem synthesize_tail (n : Point d) (v : LiftFunction d m)
    (c : PhaseMode d → PhaseVec (Fin m))
    (hv : ∀ t ≥ 0, TorusSmooth (fun θ => v (θ,t)))
    (hl : ∀ k, Tendsto (fun t => phaseSlice (fun θ => v (θ,t)) k) atTop (𝓝 (c k)))
    (hfree : ∀ k, project n (phaseFreq k) ≠ 0 → c k = 0)
    (hsum : ∀ r : ℕ, Summable (fun k => cellWeight k ^ r * ‖c k‖))
    (hdom : ∃ B : PhaseMode d → ℝ, Summable B ∧
      ∀ t ≥ 0, ∀ k, ‖phaseSlice (fun θ => v (θ,t)) k‖ ≤ B k) :
    ∃ φ : Field d m, TorusSmooth φ ∧
      (∀ θ, Tendsto (fun t => v (θ,t)) atTop (𝓝 (φ θ))) ∧
      (∀ θ θ', inner ℝ n θ = inner ℝ n θ' → φ θ = φ θ') ∧
      ∀ k, phaseSlice φ k = c k := by
  let z := fun (a : Fin m) (θ : Point d) => ∑' k : PhaseMode d, c k a * cellCharacter k θ
  have hs (a : Fin m) := TorusFourierSynthesis.proof d (fun k => c k a)
    (fun r => (hsum r).of_nonneg_of_le (fun k => by unfold cellWeight; positivity) (fun k =>
      mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (c k) a) (by unfold cellWeight; positivity)))
  obtain ⟨B, hB, hBdom⟩ := hdom
  have hlim (a : Fin m) (θ : Point d) :
      Tendsto (fun t : ℝ => (v (θ,t) a : ℂ)) atTop (𝓝 (z a θ)) := by
    have hts : Tendsto (fun t : ℝ => ∑' k : PhaseMode d,
        phaseSlice (fun x => v (x,t)) k a * cellCharacter k θ) atTop (𝓝 (z a θ)) := by
      apply tendsto_tsum_of_dominated_convergence hB
      · intro k
        exact (((PiLp.continuous_apply 2 (fun _ : Fin m => ℂ) a).tendsto (c k)).comp
          (hl k)).mul_const _
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht k
        rw [norm_mul, cellCharacter_exp, cellSymbol, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact (PiLp.norm_apply_le _ a).trans (hBdom t ht k)
    apply hts.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have h : TorusSmooth (fun y => (v (y,t) a : ℂ)) := by
      refine ⟨Complex.ofRealCLM.contDiff.comp ((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp (hv t ht).1),
        fun x k => congrArg (fun w : Value m => (w a : ℂ)) ((hv t ht).2 x k)⟩
    exact (TorusFourierInversion.proof d _ h θ).tsum_eq
  have hreal (a : Fin m) (θ : Point d) : (z a θ).im = 0 := by
    have hh := (Complex.continuous_im.tendsto (z a θ)).comp (hlim a θ)
    change Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 (z a θ).im) at hh
    exact tendsto_nhds_unique hh tendsto_const_nhds
  let φ : Field d m := fun θ => vec fun a => (z a θ).re
  refine ⟨φ, ⟨(contDiff_piLp 2).2 fun a => Complex.reCLM.contDiff.comp (hs a).1.1, ?_⟩,
    ?_, ?_, ?_⟩
  · intro θ k
    apply PiLp.ext
    intro a
    exact congrArg Complex.re ((hs a).1.2 θ k)
  · intro θ
    have hcoord : Tendsto (fun t : ℝ => fun a : Fin m => v (θ,t) a) atTop
        (𝓝 (fun a : Fin m => (z a θ).re)) := by
      apply tendsto_pi_nhds.mpr
      intro a
      exact (Complex.continuous_re.tendsto (z a θ)).comp (hlim a θ)
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).tendsto _).comp hcoord
  · intro θ θ' hθ
    apply PiLp.ext
    intro a
    apply congrArg Complex.re
    apply tsum_congr
    intro k
    by_cases hk : project n (phaseFreq k) = 0
    · have hf : phaseFreq k = (phaseA n k) • n := sub_eq_zero.mp hk
      have eqInner : inner ℝ (phaseFreq k) θ = inner ℝ (phaseFreq k) θ' := by
        rw [hf, real_inner_smul_left, real_inner_smul_left, hθ]
      have hchar (x : Point d) :
          cellCharacter k x = Complex.exp ((inner ℝ (phaseFreq k) x : ℝ) * Complex.I) := by
        rw [cellCharacter_exp, cellSymbol, phaseFreq, real_inner_smul_left]
      rw [hchar, hchar, eqInner]
    · simp [hfree k hk]
  · intro k
    apply PiLp.ext
    intro a
    change cellCoeff (fun θ => ((z a θ).re : ℂ)) k = c k a
    have hEq : (fun θ => ((z a θ).re : ℂ)) = z a := by
      funext θ
      apply Complex.ext
      · exact Complex.ofReal_re _
      · rw [Complex.ofReal_im, hreal]
    rw [hEq]
    exact (hs a).2.1 k

end BoundaryLayers.RationalLimit
