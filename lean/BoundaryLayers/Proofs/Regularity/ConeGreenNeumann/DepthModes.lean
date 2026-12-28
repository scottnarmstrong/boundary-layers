/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreenNeumann.PotentialModes
public import BoundaryLayers.Proofs.Regularity.ConeGreenNeumann.FieldModes
import BoundaryLayers.Proofs.Regularity.Ball.Layer

/-! The two contributions to the Neumann fixed-phase depth derivative. -/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace BoundaryLayers.ConeGreenNeumann

open Ball ConeGreen NeumannTrace RationalLimit

variable {D m : ℕ}

local notation "depth" => volume.restrict (Ioi (0 : ℝ))

private theorem squareNorm_sub_le {u v : ℝ → PhaseVec (Fin m)}
    (hu : MemLp u 2 depth) (hv : MemLp v 2 depth) :
    squareNorm (u - v) ≤ 2 * (squareNorm u + squareNorm v) := by
  have h := squareNorm_add_le hu hv.neg
  simpa only [squareNorm, Pi.neg_apply, norm_neg, sub_eq_add_neg] using h

private theorem sqrt_squareNorm_sub_le {u v : ℝ → PhaseVec (Fin m)}
    (hu : MemLp u 2 depth) (hv : MemLp v 2 depth)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hbu : Real.sqrt (squareNorm u) ≤ B) (hbv : Real.sqrt (squareNorm v) ≤ C) :
    Real.sqrt (squareNorm (u - v)) ≤ 2 * (B + C) := by
  have hpos (f : ℝ → PhaseVec (Fin m)) : 0 ≤ squareNorm f := integral_nonneg fun _ => sq_nonneg _
  have h₁ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hbu 2
  have h₂ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hbv 2
  rw [Real.sq_sqrt (hpos u)] at h₁
  rw [Real.sq_sqrt (hpos v)] at h₂
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by
    nlinarith [squareNorm_sub_le hu hv, mul_nonneg hB hC, sq_nonneg B, sq_nonneg C]⟩

public theorem SquareModeData.sub {u v : ℝ → PhaseVec (Fin m)}
    {uR vR : ℕ → ℝ → PhaseVec (Fin m)} {B C : ℝ}
    (hu : SquareModeData u uR B) (hv : SquareModeData v vR C) :
    SquareModeData (u - v) (fun R => uR R - vR R) (2 * (B + C)) := by
  have hB := (Real.sqrt_nonneg _).trans hu.limit_bound
  have hC := (Real.sqrt_nonneg _).trans hv.limit_bound
  refine ⟨hu.limit_mem.sub hv.limit_mem, fun R => (hu.finite_mem R).sub (hv.finite_mem R),
    sqrt_squareNorm_sub_le hu.limit_mem hv.limit_mem hB hC hu.limit_bound hv.limit_bound,
    fun R => sqrt_squareNorm_sub_le (hu.finite_mem R) (hv.finite_mem R) hB hC
      (hu.finite_bound R) (hv.finite_bound R), ?_⟩
  have h := (hu.error_limit.add hv.error_limit).const_mul 2
  simp only [add_zero, mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_ h
  refine Eventually.of_forall fun R => ?_
  have he : uR R - vR R - (u - v) = (uR R - u) - (vR R - v) := by abel
  rw [he]
  exact squareNorm_sub_le ((hu.finite_mem R).sub hu.limit_mem) ((hv.finite_mem R).sub hv.limit_mem)

@[expose] public def exactDepthMode (n : Point (D + 1)) (v : LiftFunction (D + 1) m)
    (j : PhaseMode (D + 1)) (t : ℝ) : PhaseVec (Fin m) :=
  (Complex.I * (phaseA n j : ℂ)) • phaseU n v t j - phaseContractCLM n (phaseE n v t j)

@[expose] public def finiteDepthMode
    (F : ∀ R, FastFamily (D + 1) m R)
    (L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m))
    (k : PhaseMode (D + 1)) (x : PhaseSeq (D + 1) (PhaseGrad (D + 1) m))
    (R : ℕ) (j : PhaseMode (D + 1)) (t : ℝ) : PhaseVec (Fin m) :=
  finitePotentialTerm F L k R j t - phaseContractCLM (direction k) (finiteGradient L R (direction k) x t j)

variable {k : PhaseMode (D + 1)}
variable {L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ]
  PhaseSeq (D + 1) (PhaseGrad (D + 1) m)}
variable {x : PhaseSeq (D + 1) (PhaseGrad (D + 1) m)}
variable {F : ∀ R, FastFamily (D + 1) m R}

local notation "ν" => direction k

public theorem finiteDepthMode_eq
    (hF : ∀ R, @FastFamily.Valid D m R (F R) k L x)
    {ε M : ℝ} (hε : 0 < ε) (hacc : PhaseAccretive ε M L) (hk : k ≠ 0)
    (R : ℕ) (j : modeBall (D + 1) R) (t : ℝ) :
    finiteDepthMode F L k x R j t = fixedDepth (ballOps L R (nonzeroModes (D + 1) R) ν)
      ((F R).state L ν t) j := by
  let o := ballOps L R (nonzeroModes (D + 1) R) ν
  have hG := congrArg (fun q : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) => q j.val)
    ((hF R).pole_gradient hk hε hacc t)
  change arrayExtend (modeBall (D + 1) R) _ (o.gradient ((F R).state L ν t)) j =
    finiteGradient L R ν x t j at hG
  rw [Ball.extend_apply, dite_eq_left j.2] at hG
  rw [ball_fixedDepth_coordinate L ν (direction_norm hk), hG]
  rfl

public theorem fixed_depth_square_data {A : Coeff (D + 1) m}
    {ell ε M : ℝ} (hε : 0 < ε) (hacc : PhaseAccretive ε M L)
    (hA : SmoothCoefficients A) (he : Elliptic ell A) (hL : PhaseKernelRep A 1 0 L)
    (hk : k ≠ 0) {g : Fin (D + 1) → Fin (D + 1) → Field (D + 1) m}
    (hg : ∀ i j, TorusSmooth (g i j))
    {v : LiftFunction (D + 1) m} (hv : NeumannLift A ν (liftTangentDatum ν g) v)
    (hx : ∀ j, x j = tangentArray ν g j)
    (hF : ∀ R, @FastFamily.Valid D m R (F R) k L x) :
    ∃ C ≥ 0, ∀ j, SquareModeData (exactDepthMode ν v j) (fun R => finiteDepthMode F L k x R j)
      (C * (1 + ‖lattice j‖)) := by
  obtain ⟨C, hC, hU⟩ := potential_mode_square_data hε hacc hA he hL hk hg hv hx hF
  obtain ⟨B, hB, hG⟩ := contracted_gradient_data L hε hacc hA he hL hk hg hv x hx
  refine ⟨2 * (C * (2 * Real.pi) + B), by positivity, fun j => ?_⟩
  obtain ⟨hU0, hUR, hUb, hURb, hUl⟩ := hU j
  have hP : SquareModeData (fun t => (Complex.I * (phaseA ν j : ℂ)) • phaseU ν v t j)
      (fun R => finitePotentialTerm F L k R j) (C * ‖Complex.I * (phaseA ν j : ℂ)‖) :=
    ⟨hU0, hUR, hUb, hURb, hUl⟩
  have h := hP.sub (hG j)
  have hα : ‖Complex.I * (phaseA ν j : ℂ)‖ ≤ (2 * Real.pi) * (1 + ‖lattice j‖) := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, phaseA, Real.norm_eq_abs]
    have hfreq := abs_real_inner_le_norm ν (phaseFreq j)
    rw [direction_norm hk, one_mul, phaseFreq_norm] at hfreq
    exact hfreq.trans (by gcongr; linarith)
  have hb : 2 * (C * ‖Complex.I * (phaseA ν j : ℂ)‖ + B) ≤
      2 * (C * (2 * Real.pi) + B) * (1 + ‖lattice j‖) := by
    calc
      _ ≤ 2 * (C * ((2 * Real.pi) * (1 + ‖lattice j‖)) + B * (1 + ‖lattice j‖)) := by
        gcongr
        calc
          B = B * 1 := (mul_one B).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (lattice j)]) hB
      _ = _ := by ring
  exact ⟨h.limit_mem, h.finite_mem, h.limit_bound.trans hb, fun R => (h.finite_bound R).trans hb, h.error_limit⟩

end BoundaryLayers.ConeGreenNeumann
