/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Cones
public import BoundaryLayers.Proofs.Regularity.Symbol.Scalar
public import BoundaryLayers.Proofs.Regularity.Symbol.Continuity
import BoundaryLayers.Proofs.Regularity.Symbol.Main
import BoundaryLayers.Proofs.Regularity.SlowSolution.Decay
import BoundaryLayers.Proofs.Regularity.Ball.Layer
import BoundaryLayers.Proofs.Regularity.BallLimit.Arrays
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! The Fourier expressions for the angular energies. -/

open Set
open scoped InnerProductSpace

noncomputable section

namespace BoundaryLayers.ConeHead

variable {d m : ℕ}

@[expose] public section

def valueSeries (H : Tensor d m) (k : PhaseMode d) (φ ψ : Field d m) (w : Point d) : ℝ :=
  ∑' c : ℤ, ‖phaseFreq (c • k)‖ * (inner ℂ (phaseSlice ψ (c • k))
    (symbol (tensorMap H) (direction k) (slowFreq c w) (phaseSlice φ (c • k)))).re

def fluxSeries (H : Tensor d m) (k : PhaseMode d)
    (J J' : Point d → Vec (Fin d × Fin m)) (w : Point d) : ℝ :=
  ∑' c : ℤ, ‖phaseFreq (c • k)‖ *
    (inner ℂ (Complex.I • phaseContract (slowFreq c w) (phaseSlice J' (c • k)))
      ((symbol (tensorMap H) (direction k) (slowFreq c w)).inverse
        (Complex.I • phaseContract (slowFreq c w) (phaseSlice J (c • k))))).re

end

private theorem slowFreq_unit {c : ℤ} (hc : c ≠ 0) {w : Point d} (hw : ‖w‖ = 1) :
    ‖slowFreq c w‖ = 1 := by
  rcases lt_or_gt_of_ne hc with h | h <;>
    simp [slowFreq, Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, h, hw]

private theorem slowFreq_orthogonal (c : ℤ) {n w : Point d} (hw : inner ℝ n w = 0) :
    inner ℝ n (slowFreq c w) = 0 := by rw [slowFreq, real_inner_smul_right, hw, mul_zero]

private theorem mode_multiples_injective {k : PhaseMode d} (hk : PrimitiveVector k) :
    Function.Injective (fun c : ℤ => c • k) := by
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra! h
    exact hk.1 (funext h)
  intro c c' h
  have hh : c * k i = c' * k i := by
    simpa [Pi.smul_apply, zsmul_eq_mul] using congrFun h i
  exact mul_right_cancel₀ hi hh

private theorem coefficient_bound {ι : Type} [Fintype ι] {φ : Point d → Vec ι}
    (hφ : TorusSmooth φ) : ∃ M ≥ 0, ∀ j, ‖phaseSlice φ j‖ ≤ M := by
  have hsum : Summable (fun j => ‖phaseSlice φ j‖) := by
    simpa only [pow_zero, one_mul] using SlowSolutionProof.summable_phaseSlice hφ 0
  exact ⟨∑' j, ‖phaseSlice φ j‖, tsum_nonneg (fun _ => norm_nonneg _),
    fun j => hsum.le_tsum j (fun _ _ => norm_nonneg _)⟩

private theorem summable_weighted {ι : Type} [Fintype ι] {φ : Point d → Vec ι}
    (hφ : TorusSmooth φ) {k : PhaseMode d} (hk : PrimitiveVector k) :
    Summable (fun c : ℤ => ‖phaseFreq (c • k)‖ * ‖phaseSlice φ (c • k)‖) := by
  have hsum := ((SlowSolutionProof.summable_phaseSlice hφ 1).comp_injective
    (mode_multiples_injective hk)).mul_left (2 * Real.pi)
  refine hsum.of_nonneg_of_le (fun _ => by positivity) (fun c => ?_)
  rw [phaseFreq, norm_smul, Real.norm_of_nonneg (by positivity)]
  simp only [Function.comp_apply, pow_one, ← mul_assoc]
  gcongr
  exact le_add_of_nonneg_left zero_le_one

private theorem norm_phaseContract_le (ξ : Point d) (u : PhaseGrad d m) :
    ‖phaseContract ξ u‖ ≤ ‖ξ‖ * ‖u‖ := by
  rw [← BallLimit.adjoint_normalMap]
  exact ((normalMap ξ).adjoint.le_opNorm u).trans (by
    rw [ContinuousLinearMap.adjoint.norm_map]
    gcongr
    exact Ball.normalMap_norm_le ξ)

private theorem slowFreq_mapsTo (n : Point d) (c : ℤ) (hc : c ≠ 0) :
    MapsTo (slowFreq c) {w : Point d | ‖w‖ = 1 ∧ inner ℝ n w = 0}
      {w : Point d | ‖w‖ = 1 ∧ inner ℝ n w = 0} :=
  fun _ hw => ⟨slowFreq_unit hc hw.1, slowFreq_orthogonal c hw.2⟩

private theorem phaseFreq_zero : phaseFreq (0 : PhaseMode d) = 0 := by
  ext i
  simp [phaseFreq, lattice, vec]

private theorem continuous_slowFreq (c : ℤ) : Continuous (slowFreq (d := d) c) := by
  unfold slowFreq
  fun_prop

private theorem continuous_value_term {ell M : ℝ} {H : Tensor d m} (hell : 0 < ell)
    (hH : PhaseAccretive ell M (tensorMap H)) {n : Point d} (hn : ‖n‖ = 1)
    (c : ℤ) (hc : c ≠ 0) (u v : PhaseVec (Fin m)) :
    ContinuousOn (fun w => (inner ℂ v (symbol (tensorMap H) n (slowFreq c w) u)).re)
      {w | ‖w‖ = 1 ∧ inner ℝ n w = 0} := by
  let S := {w : Point d | ‖w‖ = 1 ∧ inner ℝ n w = 0}
  have hs : ContinuousOn (fun w => symbol (tensorMap H) n (slowFreq c w)) S :=
    (symbol_continuousOn ell M hell _ hH _ hn).comp (continuous_slowFreq c).continuousOn
      (slowFreq_mapsTo n c hc)
  have hu : ContinuousOn (fun w => symbol (tensorMap H) n (slowFreq c w) u) S :=
    hs.clm_apply continuousOn_const
  exact Complex.continuous_re.comp_continuousOn (continuousOn_const.inner hu)

/-- The Dirichlet energy is continuous in the unit tangent direction. -/
public theorem valueSeries_continuousOn {ell M : ℝ} {H : Tensor d m} (hell : 0 < ell)
    (hH : PhaseAccretive ell M (tensorMap H)) {k : PhaseMode d} (hk : PrimitiveVector k)
    (hn : ‖direction k‖ = 1) {φ ψ : Field d m} (hφ : TorusSmooth φ) (hψ : TorusSmooth ψ) :
    ContinuousOn (valueSeries H k φ ψ) {w | ‖w‖ = 1 ∧ inner ℝ (direction k) w = 0} := by
  let S := {w : Point d | ‖w‖ = 1 ∧ inner ℝ (direction k) w = 0}
  obtain ⟨a, ha, haB⟩ := RegSymbol.proof d m ell M hell
  obtain ⟨B, hB, hψB⟩ := coefficient_bound hψ
  let f (c : ℤ) (w : Point d) := ‖phaseFreq (c • k)‖ * (inner ℂ (phaseSlice ψ (c • k))
    (symbol (tensorMap H) (direction k) (slowFreq c w) (phaseSlice φ (c • k)))).re
  have hfc (c : ℤ) : ContinuousOn (f c) S := by
    by_cases hc : c = 0
    · simpa only [f, hc, zero_smul, phaseFreq_zero, norm_zero, zero_mul] using
        (continuousOn_const (c := (0 : ℝ)) (s := S))
    exact continuousOn_const.mul (continuous_value_term hell hH hn c hc _ _)
  have hnorm (c : ℤ) (w : Point d) (hw : w ∈ S) :
      ‖f c w‖ ≤ (B * a⁻¹) * (‖phaseFreq (c • k)‖ * ‖phaseSlice φ (c • k)‖) := by
    by_cases hc : c = 0
    · simp [f, hc, phaseFreq_zero]
    let V := symbol (tensorMap H) (direction k) (slowFreq c w)
    have hV : ‖V‖ ≤ a⁻¹ := (haB _ _ _ hH hn (slowFreq_unit hc hw.1) (slowFreq_orthogonal c hw.2)).2.2.1
    have hprod : ‖V (phaseSlice φ (c • k))‖ ≤ a⁻¹ * ‖phaseSlice φ (c • k)‖ :=
      (V.le_opNorm _).trans (mul_le_mul_of_nonneg_right hV (norm_nonneg _))
    calc
      ‖f c w‖ ≤ ‖phaseFreq (c • k)‖ * (‖phaseSlice ψ (c • k)‖ * ‖V (phaseSlice φ (c • k))‖) := by
        dsimp only [f]
        rw [norm_mul, norm_norm]
        exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)) (norm_nonneg _)
      _ ≤ ‖phaseFreq (c • k)‖ * (B * (a⁻¹ * ‖phaseSlice φ (c • k)‖)) := by gcongr; exact hψB _
      _ = _ := by ring
  exact continuousOn_tsum hfc ((summable_weighted hφ hk).mul_left _) hnorm

private theorem continuous_current (c : ℤ) (u : PhaseGrad d m) :
    Continuous (fun w => Complex.I • phaseContract (slowFreq c w) u) := by
  refine (continuous_const (y := Complex.I)).smul ?_
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro α
  change Continuous (fun w => ∑ i, ((slowFreq c w i : ℝ) : ℂ) * u (i, α))
  exact continuous_finsetSum _ fun i _ =>
    (Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ i).comp
      (continuous_slowFreq c))).mul continuous_const

private theorem continuous_flux_term {ell M : ℝ} {H : Tensor d m} (hell : 0 < ell)
    (hH : PhaseAccretive ell M (tensorMap H)) {n : Point d} (hn : ‖n‖ = 1)
    (c : ℤ) (hc : c ≠ 0) (u v : PhaseGrad d m) :
    ContinuousOn (fun w => (inner ℂ (Complex.I • phaseContract (slowFreq c w) v)
      ((symbol (tensorMap H) n (slowFreq c w)).inverse
        (Complex.I • phaseContract (slowFreq c w) u))).re)
      {w | ‖w‖ = 1 ∧ inner ℝ n w = 0} := by
  let S := {w : Point d | ‖w‖ = 1 ∧ inner ℝ n w = 0}
  have hs : ContinuousOn (fun w => (symbol (tensorMap H) n (slowFreq c w)).inverse) S :=
    (inverse_symbol_continuousOn ell M hell _ hH _ hn).comp (continuous_slowFreq c).continuousOn
      (slowFreq_mapsTo n c hc)
  have hu := hs.clm_apply (continuous_current c u).continuousOn
  exact Complex.continuous_re.comp_continuousOn ((continuous_current c v).continuousOn.inner hu)

/-- The Neumann energy is continuous in the unit tangent direction. -/
public theorem fluxSeries_continuousOn {ell M : ℝ} {H : Tensor d m} (hell : 0 < ell)
    (hH : PhaseAccretive ell M (tensorMap H)) {k : PhaseMode d} (hk : PrimitiveVector k)
    (hn : ‖direction k‖ = 1) {J J' : Point d → Vec (Fin d × Fin m)}
    (hJ : TorusSmooth J) (hJ' : TorusSmooth J') :
    ContinuousOn (fluxSeries H k J J') {w | ‖w‖ = 1 ∧ inner ℝ (direction k) w = 0} := by
  let S := {w : Point d | ‖w‖ = 1 ∧ inner ℝ (direction k) w = 0}
  obtain ⟨a, ha, haB⟩ := RegSymbol.proof d m ell M hell
  obtain ⟨B, hB, hJB⟩ := coefficient_bound hJ'
  let u (J₀ : Point d → Vec (Fin d × Fin m)) (c : ℤ) (w : Point d) :=
    Complex.I • phaseContract (slowFreq c w) (phaseSlice J₀ (c • k))
  let f (c : ℤ) (w : Point d) := ‖phaseFreq (c • k)‖ * (inner ℂ (u J' c w)
    ((symbol (tensorMap H) (direction k) (slowFreq c w)).inverse (u J c w))).re
  have hfc (c : ℤ) : ContinuousOn (f c) S := by
    by_cases hc : c = 0
    · simpa only [f, hc, zero_smul, phaseFreq_zero, norm_zero, zero_mul] using
        (continuousOn_const (c := (0 : ℝ)) (s := S))
    exact continuousOn_const.mul (continuous_flux_term hell hH hn c hc _ _)
  have hnorm (c : ℤ) (w : Point d) (hw : w ∈ S) :
      ‖f c w‖ ≤ (B * a⁻¹) * (‖phaseFreq (c • k)‖ * ‖phaseSlice J (c • k)‖) := by
    by_cases hc : c = 0
    · simp [f, hc, phaseFreq_zero]
    let V := (symbol (tensorMap H) (direction k) (slowFreq c w)).inverse
    have hξ := slowFreq_unit hc hw.1
    have hV : ‖V‖ ≤ a⁻¹ :=
      (haB _ _ _ hH hn hξ (slowFreq_orthogonal c hw.2)).2.2.2.1
    have hu (J₀ : Point d → Vec (Fin d × Fin m)) : ‖u J₀ c w‖ ≤ ‖phaseSlice J₀ (c • k)‖ := by
      simpa only [u, norm_smul, Complex.norm_I, one_mul, hξ] using
        norm_phaseContract_le (slowFreq c w) (phaseSlice J₀ (c • k))
    have hprod : ‖V (u J c w)‖ ≤ a⁻¹ * ‖phaseSlice J (c • k)‖ :=
      (V.le_opNorm _).trans (mul_le_mul hV (hu J) (norm_nonneg _) (by positivity))
    calc
      ‖f c w‖ ≤ ‖phaseFreq (c • k)‖ * (‖u J' c w‖ * ‖V (u J c w)‖) := by
        dsimp only [f]
        rw [norm_mul, norm_norm]
        exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)) (norm_nonneg _)
      _ ≤ ‖phaseFreq (c • k)‖ * (B * (a⁻¹ * ‖phaseSlice J (c • k)‖)) := by
        gcongr
        exact (hu J').trans (hJB _)
      _ = _ := by ring
  exact continuousOn_tsum hfc ((summable_weighted hJ hk).mul_left _) hnorm

public theorem valueSeries_even {ell : ℝ} {H : Tensor d 1}
    (hE : Elliptic ell (fun _ => H)) (hH : ∀ i j, H i j = H j i)
    {k : PhaseMode d} (hn : ‖direction k‖ = 1) (φ ψ : Field d 1)
    {w : Point d} (hw : ‖w‖ = 1) (hp : inner ℝ (direction k) w = 0) :
    valueSeries H k φ ψ (-w) = valueSeries H k φ ψ w := by
  apply tsum_congr
  intro c
  by_cases hc : c = 0
  · simp [hc, slowFreq]
  have hξ : slowFreq c (-w) = -slowFreq c w := by simp [slowFreq]
  rw [hξ, symbol_tensorMap_scalar_neg hE hH _ _ hn (slowFreq_unit hc hw) (slowFreq_orthogonal c hp)]

public theorem fluxSeries_even {ell : ℝ} {H : Tensor d 1}
    (hE : Elliptic ell (fun _ => H)) (hH : ∀ i j, H i j = H j i)
    {k : PhaseMode d} (hn : ‖direction k‖ = 1) (J J' : Point d → Vec (Fin d × Fin 1))
    {w : Point d} (hw : ‖w‖ = 1) (hp : inner ℝ (direction k) w = 0) :
    fluxSeries H k J J' (-w) = fluxSeries H k J J' w := by
  apply tsum_congr
  intro c
  by_cases hc : c = 0
  · simp [hc, slowFreq]
  have hξ : slowFreq c (-w) = -slowFreq c w := by simp [slowFreq]
  have hneg (v : PhaseGrad d 1) : phaseContract (-slowFreq c w) v = -phaseContract (slowFreq c w) v := by
    ext i
    simp [phaseContract, Finset.sum_neg_distrib]
  rw [hξ, symbol_tensorMap_scalar_neg hE hH _ _ hn (slowFreq_unit hc hw) (slowFreq_orthogonal c hp)]
  simp only [hneg, smul_neg, map_neg, inner_neg_left, inner_neg_right, neg_neg]

end BoundaryLayers.ConeHead
