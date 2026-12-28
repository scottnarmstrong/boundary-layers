/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.RationalLimit.Integrability
public import BoundaryLayers.Proofs.Regularity.RationalLimit.DirichletCompare
public import BoundaryLayers.Proofs.Regularity.RationalLimit.NeumannCompare
import BoundaryLayers.Proofs.Regularity.RationalLimit.DirichletEnergy
import BoundaryLayers.Proofs.Regularity.RationalLimit.NeumannEnergy
import BoundaryLayers.Proofs.Regularity.RationalLimit.Geometry
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Convergence in absolute depth integral for the rational layers. -/

open Filter MeasureTheory Set
open scoped Topology

namespace BoundaryLayers.ConeGreen

variable {E : Type*} [NormedAddCommGroup E]

private theorem exact_tail_bound {f : ℝ → E} {g : ℕ → ℝ → E}
    (hf : MemLp f 2 (volume.restrict (Ioi 0)))
    (hg : ∀ R, MemLp (g R) 2 (volume.restrict (Ioi 0)))
    {C κ : ℝ} 
    (hb : ∀ R s, 0 ≤ s → (∫ t in Ioi s, ‖g R t‖ ^ 2) ≤ C * Real.exp (-(κ * s)))
    (hl : Tendsto (fun R => ∫ t in Ioi (0 : ℝ), ‖g R t - f t‖ ^ 2) atTop (𝓝 0)) :
    ∀ s : ℝ, 0 ≤ s → (∫ t in Ioi s, ‖f t‖ ^ 2) ≤ 2 * C * Real.exp (-(κ * s)) := by
  have hsq (s : ℝ) (hs : 0 ≤ s) (R : ℕ) :
      (∫ t in Ioi s, ‖f t‖ ^ 2) ≤ (∫ t in Ioi s, 2 * ‖g R t - f t‖ ^ 2 + 2 * ‖g R t‖ ^ 2) := by
    have hsub : Ioi s ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hs
    have hf0 : IntegrableOn (fun t => ‖f t‖ ^ 2) (Ioi (0 : ℝ)) :=
      hf.integrable_norm_pow (p := 2) (by decide)
    have hf' := hf0.mono_set hsub
    have hg0 : IntegrableOn (fun t => ‖g R t‖ ^ 2) (Ioi (0 : ℝ)) :=
      (hg R).integrable_norm_pow (p := 2) (by decide)
    have hg' := hg0.mono_set hsub
    have hd0 : IntegrableOn (fun t => ‖g R t - f t‖ ^ 2) (Ioi (0 : ℝ)) :=
      ((hg R).sub hf).integrable_norm_pow (p := 2) (by decide)
    have hd' := hd0.mono_set hsub
    refine integral_mono hf' ((hd'.const_mul 2).add (hg'.const_mul 2)) fun t => ?_
    have hn := norm_sub_le (g R t) (g R t - f t)
    rw [sub_sub_cancel] at hn
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans (add_sq_le.trans_eq (by ring))
  intro s hs
  have hlim := (hl.const_mul 2).add_const (2 * C * Real.exp (-(κ * s)))
  simp only [mul_zero, zero_add] at hlim
  apply ge_of_tendsto hlim (Eventually.of_forall fun R => ?_)
  exact (hsq s hs R).trans (by
    have hsub : Ioi s ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hs
    have hg0 : IntegrableOn (fun t => ‖g R t‖ ^ 2) (Ioi (0 : ℝ)) :=
      (hg R).integrable_norm_pow (p := 2) (by decide)
    have hg' := hg0.mono_set hsub
    have hd' : IntegrableOn (fun t => ‖g R t - f t‖ ^ 2) (Ioi (0 : ℝ)) :=
      ((hg R).sub hf).integrable_norm_pow (p := 2) (by decide)
    have hle := setIntegral_mono_set hd' (Eventually.of_forall fun t => sq_nonneg ‖g R t - f t‖)
      (Eventually.of_forall fun _ ht => hsub ht)
    rw [integral_add ((hd'.mono_set hsub).const_mul 2) (hg'.const_mul 2),
      integral_const_mul, integral_const_mul]
    linarith [hb R s hs])

private theorem error_tail_bound {f g : ℝ → E} {s a b : ℝ} (hs : 0 ≤ s)
    (hf : MemLp f 2 (volume.restrict (Ioi 0))) (hg : MemLp g 2 (volume.restrict (Ioi 0)))
    (hfB : (∫ t in Ioi s, ‖f t‖ ^ 2) ≤ a) (hgB : (∫ t in Ioi s, ‖g t‖ ^ 2) ≤ b) :
    (∫ t in Ioi s, ‖g t - f t‖ ^ 2) ≤ 2 * (a + b) := by
  have hsub : Ioi s ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hs
  have hf0 : IntegrableOn (fun t => ‖f t‖ ^ 2) (Ioi (0 : ℝ)) :=
    hf.integrable_norm_pow (p := 2) (by decide)
  have hf' := hf0.mono_set hsub
  have hg0 : IntegrableOn (fun t => ‖g t‖ ^ 2) (Ioi (0 : ℝ)) :=
    hg.integrable_norm_pow (p := 2) (by decide)
  have hg' := hg0.mono_set hsub
  have hd0 : IntegrableOn (fun t => ‖g t - f t‖ ^ 2) (Ioi (0 : ℝ)) :=
    (hg.sub hf).integrable_norm_pow (p := 2) (by decide)
  have hd' := hd0.mono_set hsub
  have hfg : IntegrableOn (fun t => 2 * ‖g t‖ ^ 2 + 2 * ‖f t‖ ^ 2) (Ioi s) :=
    (hg'.const_mul 2).add (hf'.const_mul 2)
  have hInt := integral_mono hd' hfg (fun t =>
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (g t) (f t)) 2).trans
      (add_sq_le.trans_eq (by ring)))
  rw [integral_add (hg'.const_mul 2) (hf'.const_mul 2), integral_const_mul, integral_const_mul] at hInt
  exact hInt.trans (by linarith)

/-- Square-integral convergence with uniformly exponential tails controls the absolute integral
of the error, hence also integrals of the error over all depth intervals at once. -/
public theorem tendsto_integral_norm_depth {f : ℝ → E} {g : ℕ → ℝ → E}
    (hf : MemLp f 2 (volume.restrict (Ioi 0)))
    (hg : ∀ R, MemLp (g R) 2 (volume.restrict (Ioi 0)))
    {C κ : ℝ} (hC : 0 ≤ C) (hκ : 0 < κ)
    (hb : ∀ R s, 0 ≤ s → (∫ t in Ioi s, ‖g R t‖ ^ 2) ≤ C * Real.exp (-(κ * s)))
    (hl : Tendsto (fun R => ∫ t in Ioi (0 : ℝ), ‖g R t - f t‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun R => ∫ t in Ioi (0 : ℝ), ‖g R t - f t‖) atTop (𝓝 0) := by
  let err (R : ℕ) (t : ℝ) := ‖g R t - f t‖
  have he (R : ℕ) : MemLp (err R) 2 (volume.restrict (Ioi 0)) := ((hg R).sub hf).norm
  have hfBound := exact_tail_bound hf hg hb hl
  have hErr (R : ℕ) (s : ℝ) (hs : 0 ≤ s) :
      (∫ t in Ioi s, ‖err R t‖ ^ 2) ≤ (6 * C) * Real.exp (-(κ * s)) := by
    simp only [err, Real.norm_of_nonneg (norm_nonneg _)]
    exact (error_tail_bound hs hf (hg R) (hfBound s hs) (hb R s hs)).trans_eq (by ring)
  have hq : Tendsto (fun R => ∫ t in Ioi (0 : ℝ), ‖err R t - (0 : ℝ → ℝ) t‖ ^ 2) atTop (𝓝 0) := by
    simpa only [err, Pi.zero_apply, sub_zero, Real.norm_of_nonneg (norm_nonneg _)] using hl
  have hZero : MemLp (0 : ℝ → ℝ) 2 (volume.restrict (Ioi 0)) := MemLp.zero
  have h := (RationalLimit.tendsto_integral_depth (g := err) hZero he (by positivity : 0 ≤ 6 * C)
    hκ hErr hq).2.2
  simpa only [Pi.zero_apply, MeasureTheory.integral_zero] using h

section Modes

open RationalLimit

variable {d m : ℕ} {A : Coeff d m} {ell : ℝ}
  (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
  (hA : SmoothCoefficients A) (he : Elliptic ell A) (hL : PhaseKernelRep A 1 0 L)
  (hac : ∀ g, (ell / 2) * ‖g‖ ^ 2 ≤ (inner ℂ g (L g)).re)
  {k : PhaseMode d} (hk : k ≠ 0) {v : LiftFunction d m}

include hA he hL hac hk

/-- The Dirichlet gradient in each mode converges in the absolute depth integral. -/
public theorem dirichlet_mode_integral_error {f : Field d m} (hf : TorusSmooth f)
    (hv : DirichletLift A (direction k) f v)
    (x : PhaseSeq d (PhaseVec (Fin m))) (hx : ∀ j, x j = phaseSlice f j)
    (j : PhaseMode d) :
    Tendsto (fun R => ∫ t in Ioi (0 : ℝ),
      ‖ballDirichletGradient L R (direction k) x t j - phaseE (direction k) v t j‖)
      atTop (𝓝 0) := by
  have hEll : 0 < ell / 2 := by have := he.1; positivity
  obtain ⟨hE, hG, hconv⟩ := dirichlet_mode_compare L hEll hac hA hL (direction_norm hk) hv x hx j
  obtain ⟨C, κ, hC, hκ, hB⟩ := dirichlet_mode_energy L hA he hL hk f hf x hx 0
  exact tendsto_integral_norm_depth hE hG hC hκ
    (fun R s hs => by simpa only [pow_zero, inv_one, one_pow, mul_one] using hB R j s hs) hconv

/-- The Neumann flux in each mode converges in the absolute depth integral. -/
public theorem neumann_mode_integral_error {g : Fin d → Fin d → Field d m} (hg : ∀ i j, TorusSmooth (g i j))
    (hv : NeumannLift A (direction k) (liftTangentDatum (direction k) g) v)
    (x : PhaseSeq d (PhaseGrad d m)) (hx : ∀ j, x j = tangentArray (direction k) g j)
    (j : PhaseMode d) :
    Tendsto (fun R => ∫ t in Ioi (0 : ℝ),
      ‖ballNeumannFlux L R (direction k) x t j - phaseQ A (direction k) v t j‖)
      atTop (𝓝 0) := by
  have hEll : 0 < ell / 2 := by have := he.1; positivity
  obtain ⟨hQ, hG, hconv⟩ := neumann_mode_compare L hEll hac hA hL (direction_norm hk) hg hv x hx j
  obtain ⟨C, κ, hC, hκ, hB⟩ := neumann_mode_energy L hA he hL hk hg x hx 0
  exact tendsto_integral_norm_depth hQ hG hC hκ
    (fun R s hs => by simpa only [pow_zero, inv_one, one_pow, mul_one] using hB R j s hs) hconv

end Modes

end BoundaryLayers.ConeGreen
