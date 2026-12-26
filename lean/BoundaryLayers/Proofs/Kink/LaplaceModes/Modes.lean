/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Kink.Profiles
public import BoundaryLayers.Statements.Kink.LayerBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Harmonic comparison modes. The lifted operator is the
projected derivative with inward depth (SZ17 L565–585). -/

open MeasureTheory Set
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers

private theorem extension_eq {d : ℕ} (i : Fin d) (n : Point d) (f : ℝ → ℝ)
    (z : Point d × ℝ) :
    Kink.extension i n f z =
      (Real.exp (-(2 * Real.pi * Kink.rho i n) * z.2) * f (z.1 i)) • (basis (0 : Fin 1)) := by
  ext k
  have : k = 0 := Fin.eq_zero k
  subst k
  simp [Kink.extension, Kink.profile, vec, basis]

private theorem extension_deriv {d : ℕ} (i j : Fin d) (n : Point d)
    (f g : ℝ → ℝ) (hf : ∀ r, HasDerivAt f (g r) r) :
    liftDeriv n j (Kink.extension i n f) =
      Kink.extension i n (fun r =>
        project n (basis j) i * g r + (2 * Real.pi * Kink.rho i n) * n j * f r) := by
  funext z
  let P : Point d × ℝ →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin d => ℝ) i).comp (ContinuousLinearMap.fst ℝ _ _)
  let T : Point d × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ _ _
  let a := 2 * Real.pi * Kink.rho i n
  have hP := (hf (P z)).comp_hasFDerivAt z P.hasFDerivAt
  have hT := ((T.hasFDerivAt (x := z)).const_mul (-a)).exp
  have hh := (hT.mul hP).smul_const (basis (0 : Fin 1))
  rw [liftDeriv, show Kink.extension i n f = _ from funext (extension_eq i n f)]
  change fderiv ℝ (fun y => ((fun x => Real.exp (-a * T x)) * (f ∘ ⇑P)) y • basis (0 : Fin 1)) z _ = _
  rw [hh.fderiv, extension_eq]
  simp [P, T, a, ContinuousLinearMap.comp_apply]
  ring

private theorem unit_flux {d : ℕ} (n : Point d) (v : LiftFunction d 1) (j : Fin d) :
    liftFlux (Kink.isotropic (fun _ => 1)) n v j = liftDeriv n j v := by
  funext z
  ext k
  have : k = 0 := Fin.eq_zero k
  subst k
  classical
  simp [liftFlux, Kink.isotropic, vec]
  have hh (x : Fin d) : (if j = x then (1 : Matrix (Fin 1) (Fin 1) ℝ) else 0) 0 0 *
      liftDeriv n x v z 0 = if x = j then liftDeriv n x v z 0 else 0 := by
    by_cases h : x = j
    · subst x
      simp
    · simp [h, Ne.symm h]
  simp [hh]

private theorem row_sums {d : ℕ} (i : Fin d) (n : Point d) (hn : ‖n‖ = 1)
    (hr : Kink.rho i n ^ 2 = 1 - n i ^ 2) :
    (∑ j, (project n (basis j) i)^2) = Kink.rho i n ^ 2 ∧
    (∑ j, n j * project n (basis j) i) = 0 ∧
    (∑ j, (n j)^2) = 1 := by
  classical
  have hs : ∑ j, (n j)^2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hn]
    norm_num
  have hc (j : Fin d) : project n (basis j) i =
      (if j = i then 1 else 0) - n j * n i := by
    simp [project, basis, EuclideanSpace.inner_single_right, PiLp.single_apply, eq_comm]
  have h1 : ∑ j : Fin d, (if j = i then (1 : ℝ) else 0) = 1 := by simp
  have h2 : ∑ j : Fin d, (if j = i then n j else 0) = n i := by simp
  refine ⟨?_, ?_, hs⟩
  · rw [hr]
    simp only [hc]
    calc
      _ = ∑ j : Fin d, ((if j = i then (1 : ℝ) else 0) -
          2 * n i * (if j = i then n j else 0) + (n i)^2 * (n j)^2) := by
            apply Finset.sum_congr rfl
            intro j _
            split_ifs <;> ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, h1, h2, hs]
        ring
  · simp only [hc, mul_sub, Finset.sum_sub_distrib]
    have he : (∑ j : Fin d, n j * (if j = i then (1 : ℝ) else 0)) = n i := by
      simp [mul_ite]
    rw [he]
    have he' : (∑ j : Fin d, n j * (n j * n i)) = n i * ∑ j, (n j)^2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [he', hs]
    ring

private theorem mode_equation {d : ℕ} (i : Fin d) (n : Point d)
    (f g : ℝ → ℝ) (hf : ∀ r, HasDerivAt f (g r) r)
    (hg : ∀ r, HasDerivAt g (-(2 * Real.pi)^2 * f r) r)
    (hs : (∑ j, (project n (basis j) i)^2) = Kink.rho i n ^ 2)
    (hc : (∑ j, n j * project n (basis j) i) = 0)
    (hn : (∑ j, (n j)^2) = 1) :
    LiftEquation (Kink.isotropic (fun _ => 1)) n (Kink.extension i n f) := by
  intro θ t _
  let a := 2 * Real.pi * Kink.rho i n
  have hd (j : Fin d) := extension_deriv i j n f g hf
  have hd₂ (j : Fin d) :
      liftDeriv n j (liftFlux (Kink.isotropic (fun _ => 1)) n (Kink.extension i n f) j) =
        Kink.extension i n (fun r => project n (basis j) i *
          (project n (basis j) i * (-(2 * Real.pi)^2 * f r) + a * n j * g r) +
          a * n j * (project n (basis j) i * g r + a * n j * f r)) := by
    rw [unit_flux, hd]
    exact extension_deriv i j n _ _ (fun r =>
      ((hg r).const_mul (project n (basis j) i)).add ((hf r).const_mul (a * n j)))
  ext k
  have : k = 0 := Fin.eq_zero k
  subst k
  simp only [hd₂, WithLp.ofLp_sum, Finset.sum_apply, extension_eq, PiLp.smul_apply,
    smul_eq_mul, basis, PiLp.single_apply, ite_true, mul_one, WithLp.ofLp_zero, Pi.zero_apply]
  change (∑ j : Fin d, Real.exp (-a * t) * _) = 0
  rw [← Finset.mul_sum]
  apply mul_eq_zero.mpr
  right
  calc
    _ = ∑ j : Fin d, ((-(2 * Real.pi)^2 * f (θ i)) * (project n (basis j) i)^2 +
          (2 * a * g (θ i)) * (n j * project n (basis j) i) +
          (a^2 * f (θ i)) * (n j)^2) := by
            apply Finset.sum_congr rfl
            intro j _
            unfold basis
            ring
    _ = 0 := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hs, hc, hn]
      dsimp [a, basis]
      ring

private theorem mode_face {d : ℕ} (i : Fin d) (n : Point d)
    (f g : ℝ → ℝ) (hf : ∀ r, HasDerivAt f (g r) r)
    (hc : (∑ j, n j * project n (basis j) i) = 0)
    (hn : (∑ j, (n j)^2) = 1) (θ : Point d) :
    Kink.face (fun _ => 1) n (Kink.extension i n f) θ =
      2 * Real.pi * Kink.rho i n * f (θ i) := by
  let a := 2 * Real.pi * Kink.rho i n
  simp [Kink.face, unit_flux, extension_deriv i _ n f g hf, extension_eq,
    WithLp.ofLp_sum, Finset.sum_apply, basis]
  calc
    _ = ∑ j : Fin d, (g (θ i) * (n j * project n (basis j) i) +
          (a * f (θ i)) * (n j)^2) := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp [a, basis]
      ring
    _ = _ := by
      simp [Finset.sum_add_distrib, ← Finset.mul_sum, hc, hn, a]

private theorem sine_deriv (r : ℝ) :
    HasDerivAt Kink.sine (2 * Real.pi * Kink.cosine r) r := by
  unfold Kink.sine Kink.cosine
  convert (Real.hasDerivAt_sin (2 * Real.pi * r)).comp r
    ((hasDerivAt_id r).const_mul (2 * Real.pi)) using 1 <;> first | rfl | ring

private theorem cosine_deriv (r : ℝ) :
    HasDerivAt Kink.cosine (-(2 * Real.pi) * Kink.sine r) r := by
  unfold Kink.sine Kink.cosine
  convert (Real.hasDerivAt_cos (2 * Real.pi * r)).comp r
    ((hasDerivAt_id r).const_mul (2 * Real.pi)) using 1 <;> first | rfl | ring

private theorem trig_data (f : ℝ → ℝ) (hf : f = Kink.sine ∨ f = Kink.cosine) :
    ContDiff ℝ ∞ f ∧ Function.Periodic f 1 ∧
    ∃ g : ℝ → ℝ, (∀ r, HasDerivAt f (g r) r) ∧
      (∀ r, HasDerivAt g (-(2 * Real.pi)^2 * f r) r) ∧
      (∀ r, (g r)^2 + (2 * Real.pi)^2 * (f r)^2 = (2 * Real.pi)^2) := by
  rcases hf with rfl | rfl
  · refine ⟨by unfold Kink.sine; fun_prop, ?_, _, sine_deriv, ?_, ?_⟩
    · intro r
      unfold Kink.sine
      rw [show 2 * Real.pi * (r + 1) = 2 * Real.pi * r + 2 * Real.pi by ring]
      exact Real.sin_periodic _
    · intro r
      convert (cosine_deriv r).const_mul (2 * Real.pi) using 1; ring
    · intro r
      unfold Kink.sine Kink.cosine
      linear_combination (2 * Real.pi)^2 * Real.sin_sq_add_cos_sq (2 * Real.pi * r)
  · refine ⟨by unfold Kink.cosine; fun_prop, ?_, _, cosine_deriv, ?_, ?_⟩
    · intro r
      unfold Kink.cosine
      rw [show 2 * Real.pi * (r + 1) = 2 * Real.pi * r + 2 * Real.pi by ring]
      exact Real.cos_periodic _
    · intro r
      convert (sine_deriv r).const_mul (-(2 * Real.pi)) using 1; ring
    · intro r
      unfold Kink.sine Kink.cosine
      linear_combination (2 * Real.pi)^2 * Real.sin_sq_add_cos_sq (2 * Real.pi * r)

private theorem energy_value (f g : ℝ → ℝ) (p : ℝ) (hf : Continuous f)
    (hg : Continuous g) (h : ∀ r, (g r)^2 + (2 * Real.pi)^2 * (f r)^2 = (2 * Real.pi)^2) :
    p / (4 * Real.pi) * (∫ r in (0 : ℝ)..1, (g r)^2) +
      Real.pi * p * (∫ r in (0 : ℝ)..1, (f r)^2) = Real.pi * p := by
  have hi : (∫ r in (0 : ℝ)..1, (g r)^2) +
      (2 * Real.pi)^2 * (∫ r in (0 : ℝ)..1, (f r)^2) = (2 * Real.pi)^2 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
    · simp [h]
    · exact (hg.pow 2).intervalIntegrable _ _
    · exact (continuous_const.mul (hf.pow 2)).intervalIntegrable _ _
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  linear_combination p * hi

/-- Harmonic comparison modes. -/
public theorem KinkHarmonicModes.of_inputs (he : KinkExtension.Stmt) (hr : KinkRho.Stmt) :
    KinkHarmonicModes.Stmt := by
  intro d i n hn hp f hf
  obtain ⟨hs, hper, g, hd, hd₂, htrig⟩ := trig_data f hf
  obtain ⟨hclass, htrace, henergy⟩ := he i n hn hp f hs hper
  obtain ⟨hrow, hcross, hnorm⟩ := row_sums i n hn (hr i n hn).1
  refine ⟨hclass, mode_equation i n f g hd hd₂ hrow hcross hnorm,
    fun θ => ⟨htrace θ, mode_face i n f g hd hcross hnorm θ⟩, ?_⟩
  rw [henergy]
  simp only [fun r => (hd r).deriv]
  exact energy_value f g _ hs.continuous
    (continuous_iff_continuousAt.mpr fun r => (hd₂ r).continuousAt) htrig

end BoundaryLayers
