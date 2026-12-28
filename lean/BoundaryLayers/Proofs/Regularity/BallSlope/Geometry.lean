/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Tail
public import BoundaryLayers.Proofs.Regularity.Ball.PoleData
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.RingTheory.PrincipalIdealDomain

/-! Slow frequencies and the derivative of the approach curve. -/

open Set Filter ContinuousLinearMap
open scoped Topology

namespace BoundaryLayers.BallSlope

open Ball

variable {d : ℕ}

public theorem nearPoint_zero (ν ω : Point d) : nearPoint ν ω 0 = ν := by simp [nearPoint]

public theorem nearPoint_deriv (ν ω : Point d) :
    HasDerivAt (nearPoint ν ω) ω 0 := by
  have hsq : HasDerivAt (fun r : ℝ => r ^ 2) 0 0 := by simpa [Pi.pow_def, id] using (hasDerivAt_id (0 : ℝ)).pow 2
  have hbase : HasDerivAt (fun r : ℝ => 1 - r ^ 2) 0 0 := by simpa using hsq.const_sub 1
  have hsqrt : HasDerivAt (fun r : ℝ => √(1 - r ^ 2)) 0 0 := by
    have hn : (1 : ℝ) - 0 ^ 2 ≠ 0 := by norm_num
    simpa only [zero_div] using hbase.sqrt hn
  change HasDerivAt (fun r => √(1 - r ^ 2) • ν + r • ω) ω 0
  simpa only [Pi.add_def, id_eq, zero_smul, one_smul, zero_add] using
    HasDerivAt.add (hsqrt.smul_const ν) ((hasDerivAt_id (0 : ℝ)).smul_const ω)

public theorem smooth_slope {ν : Point d} (ω : Point d) {f : Point d → ℂ}
    {A : Point d →L[ℝ] ℂ} (hf : HasFDerivAt f A ν) :
    Tendsto (fun r : ℝ => ((r⁻¹ : ℝ) : ℂ) * (f (nearPoint ν ω r) - f ν))
      (𝓝[>] 0) (𝓝 (A ω)) := by
  have hd := hf.comp_hasDerivAt_of_eq 0 (nearPoint_deriv ν ω) (nearPoint_zero ν ω).symm
  simpa only [nearPoint_zero, Function.comp_apply, zero_add, Complex.real_smul] using hd.tendsto_slope_zero_right

public theorem nearPoint_unit {ν ω : Point d} {r : ℝ}
    (hν : ‖ν‖ = 1) (hω : ‖ω‖ = 1) (hperp : inner ℝ ν ω = 0) (hr : |r| ≤ 1) :
    ‖nearPoint ν ω r‖ = 1 := by
  have hr' : 0 ≤ 1 - r ^ 2 := by nlinarith [abs_le.mp hr]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [nearPoint, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hperp,
    norm_smul, norm_smul, hν, hω, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hr', sq_abs]
  ring

private theorem lattice_zsmul (c : ℤ) (k : PhaseMode d) :
    lattice (c • k) = (c : ℝ) • lattice k := by
  ext i
  change (((c * k i : ℤ) : ℝ)) = (c : ℝ) * (k i : ℝ)
  exact Int.cast_mul _ _

public theorem slow_frequency (c : ℤ) {k : PhaseMode d} (hk : k ≠ 0) :
    phaseFreq (c • k) = (c : ℝ) • ((2 * Real.pi * ‖lattice k‖) • direction k) := by
  have hkn := ne_of_gt (zero_lt_one.trans_le (lattice_norm_ge hk))
  rw [phaseFreq, lattice_zsmul, direction, smul_smul, smul_smul, smul_smul]
  congr 1
  field_simp

private theorem scalar_of_primitive {k j : PhaseMode d} (hk : PrimitiveVector k) {s : ℝ}
    (h : lattice j = s • lattice k) : ∃ c : ℤ, j = c • k := by
  obtain ⟨b, hb⟩ := Finset.gcd_eq_sum_mul Finset.univ k
  rw [hk.2] at hb
  let c := ∑ i, j i * b i
  have hh (i : Fin d) : (j i : ℝ) = s * (k i : ℝ) :=
    congrArg (fun x : Point d => x i) h
  have hc : (c : ℝ) = s := by
    dsimp only [c]
    push_cast
    have hb' : (∑ i, (k i : ℝ) * (b i : ℝ)) = 1 := by exact_mod_cast hb.symm
    simp only [hh]
    simp only [mul_assoc]
    rw [← Finset.mul_sum, hb', mul_one]
  refine ⟨c, funext fun i => ?_⟩
  change j i = c * k i
  have hi : (j i : ℝ) = (c : ℝ) * (k i : ℝ) := by rw [hc, hh]
  exact_mod_cast hi

public theorem slow_indices_surj {D R : ℕ} {k j : PhaseMode (D + 1)} (hk : PrimitiveVector k)
    (hj : j ∈ slowModes R (direction k)) : ∃ c ∈ slowIndices R k, c • k = j := by
  have hj' := mem_slowModes.mp hj
  have hj0 := (mem_nonzeroModes.mp hj'.1).1
  have hjR := (mem_nonzeroModes.mp hj'.1).2
  have hproj := hj'.2
  rw [phaseFreq, project_smul, smul_eq_zero] at hproj
  have hp : project (direction k) (lattice j) = 0 :=
    hproj.resolve_left (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  have hlat := sub_eq_zero.mp hp
  rw [direction, smul_smul] at hlat
  obtain ⟨c, rfl⟩ := scalar_of_primitive hk hlat
  have hc : c ≠ 0 := by rintro rfl; exact hj0 (zero_smul ℤ k)
  rw [lattice_zsmul, norm_smul, Real.norm_eq_abs] at hjR
  have hb : |(c : ℝ)| ≤ R := (le_mul_of_one_le_right (abs_nonneg _) (lattice_norm_ge hk.1)).trans hjR
  have hb' : -(R : ℤ) ≤ c ∧ c ≤ (R : ℤ) := by exact_mod_cast abs_le.mp hb
  exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hb', hc, modeBall_mem.mpr
    (mem_nonzeroModes.mp hj'.1).2⟩, rfl⟩

public theorem project_deriv (ν ω v : Point d) :
    HasDerivAt (fun r => project (nearPoint ν ω r) v)
      (-(inner ℝ ω v • ν + inner ℝ ν v • ω)) 0 := by
  have h := nearPoint_deriv ν ω
  have hv := HasDerivAt.inner ℝ h (hasDerivAt_const (0 : ℝ) v)
  have hs := HasDerivAt.smul hv h
  have hd := HasDerivAt.const_sub v hs
  change HasDerivAt (fun r => v - inner ℝ (nearPoint ν ω r) v • nearPoint ν ω r) _ 0
  convert hd using 1
  rw [nearPoint_zero, inner_zero_right, zero_add, add_comm]

public theorem eventually_active {D R : ℕ} {ν ω : Point (D + 1)}
    (hω : ‖ω‖ = 1) (hperp : inner ℝ ν ω = 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), activeModes R (nearPoint ν ω r) = nonzeroModes (D + 1) R := by
  classical
  have hmode (j : PhaseMode (D + 1)) (hj : j ∈ nonzeroModes (D + 1) R) :
      ∀ᶠ r in 𝓝[>] (0 : ℝ), project (nearPoint ν ω r) (phaseFreq j) ≠ 0 := by
    let v := phaseFreq j
    have hd := project_deriv ν ω v
    by_cases hp : project ν v = 0
    · have hv : v = inner ℝ ν v • ν := sub_eq_zero.mp hp
      have hv0 : v ≠ 0 := by
        have hn : 0 < ‖v‖ := by
          rw [phaseFreq_norm]
          exact mul_pos (by positivity) (zero_lt_one.trans_le (lattice_norm_ge (mem_nonzeroModes.mp hj).1))
        exact norm_pos_iff.mp hn
      have hA : inner ℝ ν v ≠ 0 := by
        intro hh
        exact hv0 (by rw [hv, hh, zero_smul])
      have hωv : inner ℝ ω v = 0 := by
        conv_lhs => rw [hv]
        rw [real_inner_smul_right, ← real_inner_comm ω ν, hperp, mul_zero]
      have hω0 := norm_ne_zero_iff.mp (by rw [hω]; norm_num)
      have hne : -(inner ℝ ω v • ν + inner ℝ ν v • ω) ≠ 0 := by
        rw [hωv, zero_smul, zero_add, neg_ne_zero]
        exact smul_ne_zero hA hω0
      have hl := hd.tendsto_slope_zero_right.eventually_ne hne
      filter_upwards [hl] with r hr
      intro hpr
      change project (nearPoint ν ω r) v = 0 at hpr
      apply hr
      simp [nearPoint_zero, hp, hpr]
    · have hcont : ContinuousAt (fun r => project (nearPoint ν ω r) v) 0 := hd.continuousAt
      exact (hcont.eventually_ne (by simpa only [nearPoint_zero] using hp)).filter_mono nhdsWithin_le_nhds
  filter_upwards [(eventually_all_finset _).mpr hmode] with r hr
  exact activeModes_eq hr

end BoundaryLayers.BallSlope
