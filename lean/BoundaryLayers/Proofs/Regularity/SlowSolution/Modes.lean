/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Cones
public import BoundaryLayers.Proofs.Cell.Fourier.Main
import BoundaryLayers.Proofs.Regularity.Ball.Modes
import all BoundaryLayers.Proofs.Cell.PeriodicParts.PeriodicParts

/-! Frequencies of the slow boundary data. -/

namespace BoundaryLayers.SlowSolutionProof

variable {d : ℕ}

public theorem parallel_mode {k j : PhaseMode d} (hk : PrimitiveVector k)
    (h : ∃ a : ℝ, lattice j = a • lattice k) :
    ∃ c : ℤ, j = c • k := by
  obtain ⟨a, ha⟩ := h
  have hj (i : Fin d) : (j i : ℝ) = a * (k i : ℝ) := by
    exact congrArg (fun x : Point d => x i) ha
  have hex : ∃ i, k i ≠ 0 := by
    by_contra! hzero
    exact hk.1 (funext hzero)
  obtain ⟨i, hi⟩ := hex
  have hcross (l : Fin d) : k i * j l = j i * k l := by
    have hreal : (k i : ℝ) * (j l : ℝ) = (j i : ℝ) * (k l : ℝ) := by
      rw [hj i, hj l]
      ring
    exact_mod_cast hreal
  have hg := congrArg (Finset.univ.gcd : (Fin d → ℤ) → ℤ) (funext hcross)
  rw [Finset.gcd_mul_left, Finset.gcd_mul_left, hk.2, mul_one,
    ← Int.abs_eq_normalize, ← Int.abs_eq_normalize] at hg
  have hdvd : k i ∣ j i := by
    rw [← abs_dvd, ← dvd_abs, ← hg]
    exact dvd_mul_right _ _
  obtain ⟨c, hc⟩ := hdvd
  refine ⟨c, funext fun l => ?_⟩
  change j l = c * k l
  apply mul_left_cancel₀ hi
  calc
    k i * j l = j i * k l := hcross l
    _ = k i * (c * k l) := by rw [hc, mul_assoc]

public theorem scalar_plane_support {k j : PhaseMode d} (hk : PrimitiveVector k)
    {f : Point d → ℂ} (hf : PlaneFunction (direction k) f)
    (hj : ∀ c : ℤ, j ≠ c • k) : cellCoeff f j = 0 := by
  let z := project (direction k) (lattice j)
  have hn : ‖direction k‖ = 1 := Ball.direction_unit hk.1
  have hz : inner ℝ (direction k) z = 0 := by
    simp [z, project, inner_sub_right, real_inner_smul_right, hn]
  have hnz : z ≠ 0 := by
    intro he
    obtain ⟨c, hc⟩ := parallel_mode hk ⟨inner ℝ (direction k) (lattice j) * ‖lattice k‖⁻¹, by
      have h := sub_eq_zero.mp he
      simpa only [direction, smul_smul] using h⟩
    exact hj c hc
  have hF (x : Point d) : fderiv ℝ f x z = 0 := by
    have hEq : (fun t : ℝ => f (x + t • z)) = fun _ => f x := by
      funext t
      exact hf.2 _ _ (by simp [inner_add_right, real_inner_smul_right, hz])
    have hD : HasDerivAt (fun t : ℝ => x + t • z) z 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add x
    have hfx : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • z) := by
      simpa using (hf.1.1.differentiable (by simp) x).hasFDerivAt
    have h := hfx.comp_hasDerivAt 0 hD
    change HasDerivAt (fun t : ℝ => f (x + t • z)) (fderiv ℝ f x z) 0 at h
    rw [hEq] at h
    exact h.unique (hasDerivAt_const 0 (f x))
  have hfz := TorusFourierDerivative.proof d f hf.1 z j
  simp only [hF, cellCoeff, mul_zero, average, MeasureTheory.integral_zero] at hfz
  have hs : inner ℝ (lattice j) z = ‖z‖ ^ 2 := by
    have hl : lattice j = z + inner ℝ (direction k) (lattice j) • direction k :=
      (sub_add_cancel _ _).symm
    conv_lhs => rw [hl]
    simp [inner_add_left, real_inner_smul_left, hz]
  have hsym : cellSymbol j z ≠ 0 := by
    simp [cellSymbol, hs, hnz, Real.pi_ne_zero]
  exact (mul_eq_zero.mp hfz.symm).resolve_left hsym

public theorem lattice_int_smul (c : ℤ) (k : PhaseMode d) :
    lattice (c • k) = (c : ℝ) • lattice k := by
  ext i
  change ((c * k i : ℤ) : ℝ) = (c : ℝ) * (k i : ℝ)
  exact Int.cast_mul _ _

public theorem slow_freq_scaled (c : ℤ) (k : PhaseMode d) (ω : Point d) :
    ‖phaseFreq (c • k)‖ • slowFreq c ω = (-(2 * Real.pi * (c : ℝ) * ‖lattice k‖)) • ω := by
  rw [phaseFreq, lattice_int_smul, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi), slowFreq, smul_smul]
  have h : (Int.sign c : ℝ) * |(c : ℝ)| = (c : ℝ) := by
    exact_mod_cast Int.sign_mul_abs c
  congr 1
  linear_combination -(2 * Real.pi * ‖lattice k‖) * h

public theorem mode_index_injective {k : PhaseMode d} (hk : k ≠ 0) :
    Function.Injective (fun c : ℤ => c • k) := by
  have hki : ∃ i, k i ≠ 0 := by
    by_contra! h
    exact hk (funext h)
  obtain ⟨i, hi⟩ := hki
  intro a b hab
  have h : a * k i = b * k i := congrFun hab i
  exact mul_right_cancel₀ hi h

public theorem scalar_plane_series {k : PhaseMode d} (hk : PrimitiveVector k)
    {f : Point d → ℂ} (hf : PlaneFunction (direction k) f) (x : Point d) :
    HasSum (fun c : ℤ => cellCoeff f (c • k) * cellCharacter (c • k) x) (f x) := by
  let j : ℤ → PhaseMode d := fun c => c • k
  let a : PhaseMode d → ℂ := fun q => cellCoeff f q * cellCharacter q x
  have hzero (q : PhaseMode d) (hq : q ∉ Set.range j) : a q = 0 := by
    have hq' (c : ℤ) : q ≠ c • k := fun h => hq ⟨c, h.symm⟩
    change cellCoeff f q * cellCharacter q x = 0
    rw [scalar_plane_support hk hf hq', zero_mul]
  have hsum : HasSum a (f x) := TorusFourierInversion.proof d f hf.1 x
  change HasSum (a ∘ j) (f x)
  exact (Function.Injective.hasSum_iff (f := a) (a := f x) (g := j)
    (mode_index_injective hk.1) hzero).mpr hsum

public theorem boundary_character {k : PhaseMode d} (hk : k ≠ 0) (c : ℤ) (s : ℝ) :
    cellCharacter (c • k) (-s • direction k) =
      Complex.exp ((-(2 * Real.pi * (c : ℝ) * ‖lattice k‖ * s) : ℝ) * Complex.I) := by
  have hp : 0 < ‖lattice k‖ := zero_lt_one.trans_le (Ball.lattice_norm_ge hk)
  rw [cellCharacter_exp, cellSymbol, lattice_int_smul, direction, smul_smul,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  congr 2
  push_cast
  field_simp [hp.ne']

public theorem period_pos {k : PhaseMode d} (hk : k ≠ 0) : 0 < ‖lattice k‖⁻¹ :=
  inv_pos.mpr (zero_lt_one.trans_le (Ball.lattice_norm_ge hk))

public theorem boundary_character_circle {k : PhaseMode d} (hk : k ≠ 0) (c : ℤ) (s : ℝ) :
    cellCharacter (c • k) (-s • direction k) =
      fourier (-c) (s : AddCircle (‖lattice k‖⁻¹)) := by
  rw [boundary_character hk, fourier_coe_apply]
  congr 1
  push_cast
  rw [div_inv_eq_mul]
  ring

end BoundaryLayers.SlowSolutionProof
