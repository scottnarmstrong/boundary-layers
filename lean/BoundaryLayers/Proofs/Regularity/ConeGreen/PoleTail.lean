/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Tail
public import BoundaryLayers.Proofs.Regularity.BallSlope.Flows
public import BoundaryLayers.Proofs.Regularity.BallSlope.Modes

/-! The boundary potential omitted by a fast flow at the pole. -/

open Filter Set ContinuousLinearMap
open scoped Topology

namespace BoundaryLayers.ConeGreen

open Ball BallSlope

variable {D m R : ℕ} (k : PhaseMode (D + 1))
  (L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m))

local notation "d₀" => D + 1
local notation "ν₀" => direction k
local notation "J" => nonzeroModes d₀ R
local notation "F" => activeModes R ν₀
local notation "U" => ModeArray J (PhaseVec (Fin m))
local notation "V" => ModeArray F (PhaseVec (Fin m))
local notation "ι" => (includeArray F J : V →L[ℂ] U)
local notation "π" => ContinuousLinearMap.adjoint ι

public theorem fast_pole_tail (x : PhaseSeq d₀ (PhaseVec (Fin m))) (v h : U)
    {b C : ℝ} (hb : 0 < b)
    (hdec : ∀ t ≥ 0, ‖evolve (ballOps L R J ν₀).generator (v, h) t‖ ≤ C * Real.exp (-(t * b)))
    (hproj : ∀ t, let z := evolve (ballOps L R J ν₀).generator (v, h) t
      (π z.1, π z.2) = ballState L R ν₀ x t ∧ z.2 = ι (π z.2))
    (j : slowModes R ν₀) :
    (arrayRestrict J _ x - v) ⟨j, slowModes_subset R ν₀ j.2⟩ = ballTail L R ν₀ x j := by
  let Z := evolve (ballOps L R J ν₀).generator (v, h)
  have hZ₀ : Tendsto Z atTop (𝓝 0) := decay_limit hb hdec
  let i : J := ⟨j, slowModes_subset R ν₀ j.2⟩
  let iB : modeBall d₀ R := ⟨j, nonzeroModes_subset _ _ i.2⟩
  let o := ballOps L R J ν₀
  let u := fun t => (Z t).1 i
  let E := (PiLp.proj (𝕜 := ℂ) 2 (fun _ : modeBall d₀ R => PhaseVec (Fin m)) iB).comp o.slope
  let w := fun t => E (Z t)
  have hder (t : ℝ) :
      HasDerivAt u ((Complex.I * (phaseA ν₀ j : ℂ)) • u t + w t) t := by
    let A := ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : J => PhaseVec (Fin m)) i).comp
      (ContinuousLinearMap.fst ℂ U U)).restrictScalars ℝ
    change HasDerivAt _ ((Complex.I * (phaseA ν₀ i : ℂ)) • (Z t).1 i + o.slope (Z t) iB) t
    rw [← modal_potential ν₀ L (nonzeroModes_subset _ _) (Z t) i]
    exact A.hasFDerivAt.comp_hasDerivAt t (evolve_deriv _ _ t)
  have hu0 : Tendsto u atTop (𝓝 0) := by
    have ha := ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : J => PhaseVec (Fin m)) i).continuous.tendsto 0).comp
      ((continuous_fst.tendsto (0 : U × U)).comp hZ₀)
    change Tendsto (⇑(PiLp.proj (𝕜 := ℂ) 2 (fun _ : J => PhaseVec (Fin m)) i) ∘ Prod.fst ∘ Z) atTop (𝓝 0)
    simpa only [Prod.fst_zero, map_zero] using ha
  have hwc : Continuous w :=
    E.continuous.comp (continuous_iff_continuousAt.mpr fun t => (evolve_deriv _ _ t).continuousAt)
  have hwB (t : ℝ) (ht : 0 ≤ t) : ‖w t‖ ≤ (‖E‖ * C) * Real.exp (-(t * b)) := by
    exact ((le_opNorm E (Z t)).trans (mul_le_mul_of_nonneg_left (hdec t ht) (norm_nonneg E))).trans_eq
      (mul_assoc _ _ _).symm
  have hi := integrate_dephased hb hwc hder hu0 hwB
  have hw (t : ℝ) : w t =
      arrayExtend (modeBall d₀ R) _ ((ballOps L R F ν₀).slope (ballState L R ν₀ x t)) j := by
    change o.slope (Z t) iB = _
    rw [extend_apply, dite_eq_left iB.2, ← (hproj t).1, ← slope_at_pole ν₀ L, ← (hproj t).2]
  rw [show u 0 = v i by simp only [u, Z, evolve_zero]] at hi
  simp_rw [hw] at hi
  rw [ballTail, hi, PiLp.sub_apply, Ball.restrict_apply, sub_eq_add_neg]

end BoundaryLayers.ConeGreen
