/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.DenseKinks.EnergySeries
public import BoundaryLayers.Statements.Regularity.Cones
import BoundaryLayers.Proofs.Regularity.SlowSolution.FluxData
import BoundaryLayers.Proofs.Regularity.SlowSolution.Mean
public import BoundaryLayers.Proofs.Regularity.Symbol.Scalar
import BoundaryLayers.Proofs.Regularity.Ball.Modes
import BoundaryLayers.Proofs.Phase.MovingCalculusAndModalGreen.MovingCalculus

/-! Uniqueness and scalar factorization of the slow Neumann energy. -/

open MeasureTheory ContinuousLinearMap
open scoped BigOperators

noncomputable section

namespace BoundaryLayers.DenseKinks

open SlowSolutionProof

variable {d m : ℕ}

private theorem slowFlux_mean_const {k : PhaseMode d} (hk : PrimitiveVector k)
    {ω : Point d} (hω : ‖ω‖ = 1)
    {J : Point d → Vec (Fin d × Fin m)} (hJ : PlaneFunction (direction k) J)
    (v : Value m) :
    slowMean k ω (fun x => inner ℝ (slowFlux (direction k) ω J x) v) = 0 := by
  let a : ℤ → PhaseVec (Fin m) := fun c => if c = 0 then WithLp.toLp 2 (fun i => (v i : ℂ)) else 0
  have ha : Summable fun c => ‖a c‖ := summable_of_ne_finset_zero (s := {0}) fun c hc => by
    simp_all [a]
  have hconst (x : AddCircle ‖lattice k‖⁻¹) : realVector (circleSeries a x) = v := by
    unfold circleSeries
    rw [tsum_eq_single 0 (fun c hc => by simp [a, hc])]
    apply PiLp.ext
    intro i
    simp [a, realVector, vec]
  rw [show (fun x => inner ℝ (slowFlux (direction k) ω J x) v) =
      fun x => inner ℝ (slowValue (direction k) ω (planeDivergence (direction k) ω J) x)
        (realVector (circleSeries a ((inner ℝ ω x : ℝ) : AddCircle ‖lattice k‖⁻¹))) by
    funext x
    rw [hconst, slowFlux_eq_planeValue hJ hω]]
  rw [slowMean_circle_pairing hk hω (planeDivergence_plane hJ) a ha]
  suffices h : (fun c : ℤ => (inner ℂ (phaseSlice (planeDivergence (direction k) ω J) (c • k)) (a c)).re) = 0 by
    rw [h]
    exact tsum_zero
  funext c
  by_cases hc : c = 0
  · subst c
    rw [planeDivergence_slice hk.1 ω hJ, zero_smul, Ball.phaseFreq_zero]
    simp
  · simp [a, hc]

/-- The Neumann energy does not depend on the additive normalization of its solution. -/
public theorem fluxEnergy_unique (hslow : RegSlowSolution.Stmt)
    {ell : ℝ} {H : Tensor d m} (he : Elliptic ell (fun _ => H))
    {k : PhaseMode d} (hk : PrimitiveVector k) {ω : Point d} (hω : ‖ω‖ = 1)
    (ho : inner ℝ (direction k) ω = 0)
    {J J' : Point d → Vec (Fin d × Fin m)} (hJ' : PlaneFunction (direction k) J')
    {E E' : ℝ} (hE : FluxEnergy H k J J' ω E) (hE' : FluxEnergy H k J J' ω E') :
    E = E' := by
  rcases hE with ⟨v, hv, hf, rfl⟩
  rcases hE' with ⟨w, hw, hf', rfl⟩
  obtain ⟨b, hb⟩ := ((hslow d m ell H k ω he hk hω ho).2.2 v w hv hw).2
    (fun x hx => (hf x hx).trans (hf' x hx).symm)
  have hinner (s : ℝ) :
      inner ℝ (slowFlux (direction k) ω J' (s • ω)) (v (s • ω)) =
        inner ℝ (slowFlux (direction k) ω J' (s • ω)) (w (s • ω)) +
          inner ℝ (slowFlux (direction k) ω J' (s • ω)) b := by
    have hx : inner ℝ (direction k) (s • ω) = 0 := by
      rw [real_inner_smul_right, ho, mul_zero]
    rw [hb _ hx.le, inner_add_right]
  have hcont : Continuous (slowFlux (direction k) ω J') := by
    rw [funext (slowFlux_eq_planeValue hJ' hω)]
    have hproj : Continuous (fun x : Point d => inner ℝ ω x) :=
      (innerSL ℝ ω).continuous
    exact (planeDivergence_plane hJ').1.1.continuous.comp
      (hproj.neg.smul continuous_const)
  obtain ⟨U, hU, hsub, hws⟩ := hw.smooth
  have hline (s : ℝ) : s • ω ∈ U := by
    apply hsub
    change inner ℝ (direction k) (s • ω) ≤ 0
    rw [real_inner_smul_right, ho, mul_zero]
  have hwcont : Continuous (fun s : ℝ => w (s • ω)) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    have hs : ContinuousAt (fun t : ℝ => t • ω) s :=
      (continuous_id.smul continuous_const).continuousAt
    exact (hws.contDiffAt (hU.mem_nhds (hline s))).continuousAt.comp (f := fun t : ℝ => t • ω) hs
  have hwint : IntervalIntegrable
      (fun s : ℝ => inner ℝ (slowFlux (direction k) ω J' (s • ω)) (w (s • ω))) volume 0 ‖lattice k‖⁻¹ :=
    ((hcont.comp (continuous_id.smul continuous_const)).inner hwcont).intervalIntegrable _ _
  have hbint : IntervalIntegrable
      (fun s : ℝ => inner ℝ (slowFlux (direction k) ω J' (s • ω)) b) volume 0 ‖lattice k‖⁻¹ :=
    ((hcont.comp (continuous_id.smul continuous_const)).inner continuous_const).intervalIntegrable _ _
  have hmean := slowFlux_mean_const hk hω hJ' b
  unfold slowMean at *
  rw [show (fun s : ℝ => inner ℝ (slowFlux (direction k) ω J' (s • ω)) (v (s • ω))) =
    (fun s : ℝ => inner ℝ (slowFlux (direction k) ω J' (s • ω)) (w (s • ω)) +
      inner ℝ (slowFlux (direction k) ω J' (s • ω)) b) from funext hinner,
    intervalIntegral.integral_add hwint hbint, mul_add, hmean, add_zero]

private theorem inverse_scalar_id {r : ℂ} (hr : r ≠ 0) (x : PhaseVec (Fin 1)) :
    ContinuousLinearMap.inverse (r • ContinuousLinearMap.id ℂ _) x = r⁻¹ • x := by
  let e : PhaseVec (Fin 1) ≃L[ℂ] PhaseVec (Fin 1) := ContinuousLinearEquiv.smulLeft (Units.mk0 r hr)
  rw [show r • ContinuousLinearMap.id ℂ (PhaseVec (Fin 1)) = ↑e by
    ext y
    rfl, ContinuousLinearMap.inverse_equiv]
  rfl

/-- The inverse scalar symbol is a common factor of the Neumann energy. -/
public theorem neumann_scalar_energy
    (hslow : RegSlowSolution.Stmt) {ell : ℝ} {H : Tensor d 1}
    (he : Elliptic ell (fun _ => H)) (hs : ∀ i j, H i j = H j i)
    {k : PhaseMode d} (hk : PrimitiveVector k) (hn : ‖direction k‖ = 1)
    {ω : Point d} (hω : ‖ω‖ = 1) (ho : inner ℝ (direction k) ω = 0)
    {J J' : Point d → Vec (Fin d × Fin 1)} (hJ : PlaneFunction (direction k) J)
    (hJ' : PlaneFunction (direction k) J') :
    let R := √(scalarForm H (direction k) (direction k) * scalarForm H ω ω -
      scalarForm H (direction k) ω ^ 2)
    FluxEnergy H k J J' ω
      (R⁻¹ * weightedPair k (fun j => phaseContract ω (phaseSlice J' j))
        (fun j => phaseContract ω (phaseSlice J j))) := by
  intro R
  let n := direction k
  have hR : 0 < R := Real.sqrt_pos.2 (scalarSymbol_pos he hs n ω hn hω ho)
  have hE := (hslow d 1 ell H k ω he hk hω ho).2.1 J J' hJ hJ'
  convert hE using 1
  unfold weightedPair
  rw [← tsum_mul_left]
  apply tsum_congr
  intro c
  by_cases hc : c = 0
  · subst c
    simp only [zero_smul, Ball.phaseFreq_zero, norm_zero, zero_mul, mul_zero]
  · have hsign : slowFreq c ω = ω ∨ slowFreq c ω = -ω := by
      rcases lt_or_gt_of_ne hc with hc' | hc'
      · exact Or.inl (by simp [slowFreq, Int.sign_eq_neg_one_of_neg hc'])
      · exact Or.inr (by simp [slowFreq, Int.sign_eq_one_of_pos hc'])
    have hσ : symbol (tensorMap H) n (slowFreq c ω) =
        (R : ℂ) • ContinuousLinearMap.id ℂ (PhaseVec (Fin 1)) := by
      rcases hsign with h | h
      · rw [h]
        exact symbol_tensorMap_scalar he hs n ω hn hω ho
      · rw [h, symbol_tensorMap_scalar_neg he hs n ω hn hω ho]
        exact symbol_tensorMap_scalar he hs n ω hn hω ho
    rw [hσ, inverse_scalar_id (Complex.ofReal_ne_zero.mpr hR.ne'), ← Complex.ofReal_inv]
    have hneg (x : PhaseGrad d 1) : phaseContract (-ω) x = -phaseContract ω x := by
      ext α
      simp [phaseContract, Finset.sum_neg_distrib]
    have hp (x y : PhaseVec (Fin 1)) :
        (inner ℂ (Complex.I • x) (((R⁻¹ : ℝ) : ℂ) • (Complex.I • y))).re =
          R⁻¹ * (inner ℂ x y).re := by
      rw [inner_smul_left, inner_smul_right, inner_smul_right, Complex.conj_I]
      have hmul (z : ℂ) : -Complex.I * ((R⁻¹ : ℂ) * (Complex.I * z)) = (R⁻¹ : ℂ) * z := by
        calc
          _ = -(Complex.I ^ 2) * ((R⁻¹ : ℂ) * z) := by ring
          _ = _ := by rw [Complex.I_sq, neg_neg, one_mul]
      rw [← Complex.ofReal_inv] at hmul
      rw [hmul, Complex.re_ofReal_mul]
    rcases hsign with h | h
    · rw [h, hp]
      ring
    · rw [h, hneg, hneg, smul_neg, smul_neg, smul_neg, inner_neg_left, inner_neg_right, neg_neg, hp]
      ring

end BoundaryLayers.DenseKinks
