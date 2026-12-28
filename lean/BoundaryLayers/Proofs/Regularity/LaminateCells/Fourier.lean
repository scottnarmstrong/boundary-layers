/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.LaminateCells.Pole
import all BoundaryLayers.Proofs.Phase.AccretiveWeightedOperator.WeightedOperator
import all BoundaryLayers.Proofs.Cell.PeriodicParts.PeriodicParts
import BoundaryLayers.Proofs.Regularity.ConeSum.Energies
import BoundaryLayers.Proofs.Regularity.Ball.Modes
import BoundaryLayers.Proofs.Regularity.Ball.Layer
import BoundaryLayers.Proofs.Regularity.SlowSolution.Modes
import BoundaryLayers.Proofs.Kink.CoordinateIntegrationAndTrig.CoordinateTrig

/-! The modes of the sine profile and its frequency-weighted pairings. -/

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace BoundaryLayers.LaminateCells


variable {d : ℕ}

private theorem axis_ne_neg (i : Fin d) : axis i ≠ -axis i := by
  intro h
  have hz := congrFun h i
  norm_num [axis] at hz

private def amplitudes (i : Fin d) (j : PhaseMode d) : ℂ :=
  if j = axis i then -Complex.I / 2 else Complex.I / 2

private theorem sine_poly (i : Fin d) :
    (fun y : Point d => (Kink.sine (y i) : ℂ)) =
      poly {axis i, -axis i} (amplitudes i) := by
  classical
  funext y
  rw [poly, Finset.sum_insert (by simpa using axis_ne_neg i), Finset.sum_singleton]
  have hneg : -axis i ≠ axis i := (axis_ne_neg i).symm
  simp only [amplitudes, ite_eq_right hneg, ite_true]
  have hplus : cellCharacter (axis i) y = Complex.exp ((2 * Real.pi * y i : ℝ) * Complex.I) := by
    rw [cellCharacter_exp, cellSymbol, lattice_axis, inner_axis]
  have hminus : cellCharacter (-axis i) y = Complex.exp (-((2 * Real.pi * y i : ℝ) * Complex.I)) := by
    rw [cellCharacter_exp, cellSymbol, Ball.lattice_neg, inner_neg_left, lattice_axis, inner_axis]
    push_cast
    congr 1
    ring
  rw [hplus, hminus, Kink.sine, Complex.ofReal_sin]
  unfold Complex.sin
  ring_nf

public theorem sine_slice_zero (i : Fin d) (j : PhaseMode d) (hp : j ≠ axis i) (hm : j ≠ -axis i) :
    phaseSlice (Kink.profile i Kink.sine) j = 0 := by
  classical
  ext β
  obtain rfl : β = 0 := Subsingleton.elim _ _
  change cellCoeff (fun y : Point d => (Kink.sine (y i) : ℂ)) j = 0
  rw [sine_poly, (poly_spec _ _).2]
  simp [hp, hm]

private theorem axis_mul_inj (i : Fin d) : Function.Injective (fun c : ℤ => c • axis i) := by
  intro c b h
  have h' := congrFun h i
  simpa [axis] using h'

private theorem complexProfile_smooth (i : Fin d) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f 1) :
    TorusSmooth (fun y : Point d => (f (y i) : ℂ)) := by
  have hs := profile_torusSmooth i hf hp
  refine ⟨Complex.ofRealCLM.contDiff.comp ((contDiff_piLp 2).1 hs.1 0), fun y z => ?_⟩
  exact congrArg (fun w : Value 1 => (w 0 : ℂ)) (hs.2 y z)

public theorem sine_weighted_pair (i : Fin d) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f 1) :
    (∑' c : ℤ, ‖phaseFreq (c • axis i)‖ *
      (inner ℂ (phaseSlice (Kink.profile i Kink.sine) (c • axis i))
        (phaseSlice (Kink.profile i f) (c • axis i))).re) =
      2 * Real.pi * (∫ s in (0 : ℝ)..1, Kink.sine s * f s) := by
  classical
  let j := axis i
  let b := fun z : PhaseMode d => cellCoeff (fun y : Point d => (f (y i) : ℂ)) z
  let S : Finset (PhaseMode d) := {j, -j}
  have hj : j ≠ -j := axis_ne_neg i
  have hp' := poly_pair S (amplitudes i) (complexProfile_smooth i hf hp)
  have hsin : poly S (amplitudes i) = (fun y : Point d => (Kink.sine (y i) : ℂ)) :=
    (sine_poly i).symm
  rw [hsin] at hp'
  have hsum :
      (∑ z ∈ S, (starRingEnd ℂ) (amplitudes i z) * b z) =
        (∫ s in (0 : ℝ)..1, Kink.sine s * f s : ℝ) := by
    have hsincont : Continuous Kink.sine :=
      Real.continuous_sin.comp (continuous_const.mul continuous_id)
    have hm := (KinkCoordinateAverage.proof i (fun s => Kink.sine s * f s)
      (hsincont.mul hf.continuous)).2
    rw [← hp', ← hm]
    unfold average
    rw [← integral_complex_ofReal]
    simp only [Complex.ofReal_mul, Complex.conj_ofReal]
  have hd (c : ℤ) :
      (phaseSlice (Kink.profile i Kink.sine) (c • j)) 0 =
        if c • j ∈ S then amplitudes i (c • j) else 0 := by
    change cellCoeff (fun y : Point d => (Kink.sine (y i) : ℂ)) (c • j) = _
    rw [sine_poly]
    exact (poly_spec S (amplitudes i)).2 _
  have hz (c : ℤ) (hc : c ∉ ({1, -1} : Finset ℤ)) :
      c • j ∉ S := by
    have hc' : c ≠ 1 ∧ c ≠ -1 := by simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hc
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · exact hc'.1 (axis_mul_inj i (by simpa using h : c • j = (1 : ℤ) • j))
    · exact hc'.2 (axis_mul_inj i (by simpa using h : c • j = (-1 : ℤ) • j))
  have hn : ‖lattice j‖ = 1 := by rw [lattice_axis]; simp [basis]
  have hinner (c : ℤ) :
      inner ℂ (phaseSlice (Kink.profile i Kink.sine) (c • j))
        (phaseSlice (Kink.profile i f) (c • j)) =
        (starRingEnd ℂ) (if c • j ∈ S then amplitudes i (c • j) else 0) * b (c • j) := by
    rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply]
    change b (c • j) * (starRingEnd ℂ) ((phaseSlice (Kink.profile i Kink.sine) (c • j)) 0) = _
    rw [hd, mul_comm]
  change (∑' c : ℤ, ‖phaseFreq (c • j)‖ *
    (inner ℂ (phaseSlice (Kink.profile i Kink.sine) (c • j))
      (phaseSlice (Kink.profile i f) (c • j))).re) = _
  have hfreq (c : ℤ) : ‖phaseFreq (c • j)‖ = 2 * Real.pi * |(c : ℝ)| := by
    rw [Ball.phaseFreq_norm, ConeSum.norm_lattice_smul_int, hn, mul_one]
  simp only [hinner, hfreq]
  rw [tsum_eq_sum (s := ({1, -1} : Finset ℤ))]
  · rw [Finset.sum_insert (by simp : (1 : ℤ) ∉ {(-1 : ℤ)}), Finset.sum_singleton]
    have hsum' := congrArg Complex.re hsum
    rw [Finset.sum_insert (by simpa using hj), Finset.sum_singleton] at hsum'
    simp only [Complex.add_re, Complex.ofReal_re] at hsum'
    rw [← hsum', mul_add]
    have hpS : j ∈ S := by simp [S]
    have hnS : -j ∈ S := by simp [S]
    simp only [one_smul, neg_one_smul, hpS, hnS, ite_true, Int.cast_one, Int.cast_neg,
      abs_one, abs_neg, mul_one]
  · intro c hc
    rw [ite_eq_right (hz c hc), map_zero, zero_mul, Complex.zero_re, mul_zero]


public theorem profile_axis_support (i : Fin d) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f 1)
    (j : PhaseMode d) (hj : ∀ c : ℤ, j ≠ c • axis i) :
    phaseSlice (Kink.profile i f) j = 0 := by
  have hplane : PlaneFunction (direction (axis i)) (fun θ : Point d => (f (θ i) : ℂ)) := by
    refine ⟨complexProfile_smooth i hf hp, fun θ θ' h => ?_⟩
    rw [direction_axis, inner_axis, inner_axis] at h
    exact congrArg (fun t : ℝ => (f t : ℂ)) h
  ext α
  obtain rfl : α = 0 := Subsingleton.elim _ _
  change cellCoeff (fun θ : Point d => (f (θ i) : ℂ)) j = 0
  exact SlowSolutionProof.scalar_plane_support (axis_primitive i) hplane hj

end BoundaryLayers.LaminateCells

