/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.NeumannTrace.Modes
import all BoundaryLayers.Proofs.Regularity.KernelTools.Synthesis
import all BoundaryLayers.Proofs.Regularity.SlowSolution.Energies
import BoundaryLayers.Proofs.Regularity.SlowSolution.Uniqueness
public import BoundaryLayers.Proofs.Regularity.SlowSolution.RealField
import BoundaryLayers.Proofs.Regularity.BallSlope.Geometry
import all BoundaryLayers.Proofs.Regularity.RationalLimit.DirichletTail
import all BoundaryLayers.Proofs.Regularity.ConeSum.Current
import all BoundaryLayers.Proofs.Cell.Fourier.Fourier
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Fourier synthesis and phase derivative estimates for the trace. -/

open MeasureTheory Filter Set
open scoped Topology ContDiff

open Classical

noncomputable section

namespace BoundaryLayers.NeumannTrace

open SlowSolutionProof

variable {d m : ℕ}

local notation "V" => PhaseVec (Fin m)

private theorem char_eq (j : PhaseMode d) (y : Point d) :
    KernelTools.character j y = cellCharacter j y := by
  rw [KernelTools.character, cellCharacter_exp, cellSymbol, phaseFreq, real_inner_smul_left]

@[expose] public def synthesize (a : PhaseMode d → V) (x : Point d) : V :=
  ∑' j, Complex.exp ((inner ℝ (phaseFreq j) x : ℝ) * Complex.I) • a j

private theorem synthesize_eq (a : PhaseMode d → V) :
    synthesize a = fun x => ∑' j, KernelTools.character j x • a j := rfl

private theorem derivative_term (a : PhaseMode d → V) (i : ℕ) (j : PhaseMode d) (x : Point d) :
    ‖iteratedFDeriv ℝ i (fun y => KernelTools.character j y • a j) x‖ ≤
      ‖phaseFreq j‖ ^ i * ‖a j‖ := by
  let L := (ContinuousLinearMap.toSpanSingleton ℂ (a j)).restrictScalars ℝ
  have h := L.norm_iteratedFDeriv_comp_left (x := x) (KernelTools.contDiff_character j).contDiffAt
    (n := i) (by exact_mod_cast le_top)
  rw [ContinuousLinearMap.norm_restrictScalars, ContinuousLinearMap.norm_toSpanSingleton] at h
  rw [mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_left (KernelTools.norm_iteratedFDeriv_character j i x) (norm_nonneg _))

private theorem derivative_majorant (a : PhaseMode d → V) {s : ℕ} {A : ℝ}
    (_hA : 0 ≤ A) (ha : ∀ j, ‖a j‖ ≤ A * ((1 + ‖lattice j‖) ^ (s + d + 2))⁻¹)
    {i : ℕ} (hi : i ≤ s) (j : PhaseMode d) (x : Point d) :
    ‖iteratedFDeriv ℝ i (fun y => KernelTools.character j y • a j) x‖ ≤
      (A * (2 * Real.pi) ^ i) * ((1 + ‖lattice j‖) ^ (d + 2))⁻¹ := by
  refine (derivative_term a i j x).trans ?_
  have hfreq : ‖phaseFreq j‖ ^ i ≤ (2 * Real.pi) ^ i * (1 + ‖lattice j‖) ^ s := by
    rw [Ball.phaseFreq_norm, mul_pow]
    gcongr
    exact (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) hi)
  refine (mul_le_mul hfreq (ha j) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [add_assoc, pow_add, mul_inv]
  have hw : (1 + ‖lattice j‖) ^ s ≠ 0 := by positivity
  field_simp

public theorem synthesize_bound (a : PhaseMode d → V) {s : ℕ} {A : ℝ}
    (hA : 0 ≤ A) (ha : ∀ j, ‖a j‖ ≤ A * ((1 + ‖lattice j‖) ^ (s + d + 2))⁻¹) :
    ContDiff ℝ s (synthesize a) ∧
    ∀ i ≤ s, ∀ x, ‖iteratedFDeriv ℝ i (synthesize a) x‖ ≤
      (A * (2 * Real.pi) ^ i) * ∑' j : PhaseMode d, ((1 + ‖lattice j‖) ^ (d + 2))⁻¹ := by
  let f := fun j y => KernelTools.character j y • a j
  let b := fun (i : ℕ) (j : PhaseMode d) => (A * (2 * Real.pi) ^ i) * ((1 + ‖lattice j‖) ^ (d + 2))⁻¹
  have hf (j : PhaseMode d) : ContDiff ℝ (s : ℕ∞) (f j) :=
    ((KernelTools.contDiff_character j).smul contDiff_const).of_le (by exact_mod_cast le_top)
  have hb (i : ℕ) (_ : i ≤ (s : ℕ∞)) : Summable (b i) :=
    (KernelTools.summable_weight_inv d).mul_left _
  have hbd (i : ℕ) (j : PhaseMode d) (x : Point d) (h : i ≤ (s : ℕ∞)) :
      ‖iteratedFDeriv ℝ i (f j) x‖ ≤ b i j :=
    derivative_majorant a hA ha (by exact_mod_cast h) j x
  refine ⟨contDiff_tsum hf hb hbd, fun i hi x => ?_⟩
  rw [synthesize_eq, iteratedFDeriv_tsum_apply hf hb hbd (by exact_mod_cast hi), ← tsum_mul_left]
  exact tsum_of_norm_bounded (hb i (by exact_mod_cast hi)).hasSum fun j => hbd i j x (by exact_mod_cast hi)

private theorem synthesize_hasSum (a : PhaseMode d → V) (ha : Summable fun j => ‖a j‖) (x : Point d) :
    HasSum (fun j => KernelTools.character j x • a j) (synthesize a x) := by
  apply (Summable.of_norm_bounded ha ?_).hasSum
  intro j
  rw [norm_smul, char_eq, (TorusCharacterCalc.proof d j).2.1, one_mul]

public theorem synthesize_slice {f : Field d m} (hf : TorusSmooth f) (x : Point d) :
    synthesize (phaseSlice f) x = WithLp.toLp 2 (fun α => (f x α : ℂ)) := by
  have hsum : Summable (fun j => ‖phaseSlice f j‖) := by
    simpa only [pow_zero, one_mul] using summable_phaseSlice hf 0
  apply PiLp.ext
  intro α
  have h := (EuclideanSpace.proj (𝕜 := ℂ) α).hasSum (synthesize_hasSum _ hsum x)
  have h' := TorusFourierInversion.proof d _ (smooth_complex_component hf α) x
  apply h.unique (h'.congr_fun fun j => ?_)
  rw [char_eq]
  change cellCharacter j x * phaseSlice f j α = phaseSlice f j α * cellCharacter j x
  exact mul_comm _ _

@[expose] public def extendSlow (k : PhaseMode d) (a : ℤ → V) (j : PhaseMode d) : V :=
  if h : ∃ c : ℤ, j = c • k then a h.choose else 0

public theorem extendSlow_at {k : PhaseMode d} (hk : k ≠ 0) (a : ℤ → V) (c : ℤ) :
    extendSlow k a (c • k) = a c := by
  let h : ∃ q : ℤ, c • k = q • k := ⟨c, rfl⟩
  rw [extendSlow, dite_eq_left h]
  exact congrArg a (mode_index_injective hk h.choose_spec.symm)

public theorem extendSlow_hasSum {k : PhaseMode d} (hk : k ≠ 0) (a : ℤ → V)
    (ha : Summable fun j => ‖extendSlow k a j‖) (x : Point d) :
    HasSum (fun c : ℤ => Complex.exp ((inner ℝ (phaseFreq (c • k)) x : ℝ) * Complex.I) • a c)
      (synthesize (extendSlow k a) x) := by
  let j := fun c : ℤ => c • k
  let F := fun j => KernelTools.character j x • extendSlow k a j
  have h0 (i : PhaseMode d) (hi : i ∉ range j) : F i = 0 := by
    have hh : ¬ ∃ c : ℤ, i = c • k := fun ⟨c, hc⟩ => hi ⟨c, hc.symm⟩
    simp only [F, extendSlow, dite_eq_right hh, smul_zero]
  have h := (Function.Injective.hasSum_iff (f := F) (g := j)
    (mode_index_injective hk) h0).mpr (synthesize_hasSum _ ha x)
  simpa only [F, j, Function.comp_def, extendSlow_at hk, KernelTools.character] using h

private theorem traceMode_norm {ell : ℝ} {H : Tensor d m}
    (he : Elliptic ell (fun _ : Point d => H)) :
    ∃ B ≥ 0, ∀ k : PhaseMode d, PrimitiveVector k → ∀ w, ‖w‖ = 1 →
      inner ℝ (direction k) w = 0 → ∀ J : Point d → Vec (Fin d × Fin m), ∀ c : ℤ,
        ‖traceMode H k J w c‖ ≤ B * ‖phaseSlice J (c • k)‖ := by
  let T := tensorMap H
  have hT := tensorMap_accretive he
  obtain ⟨b, hb, hs⟩ := RegSymbol.proof d m ell ‖T‖ he.1
  refine ⟨b⁻¹, by positivity, fun k hk w hw hνw J c => ?_⟩
  rcases eq_or_ne c 0 with rfl | hc
  · rw [traceMode_zero, norm_zero]
    positivity
  have hnξ := slow_freq_unit hc hw
  have hsi := (hs T (direction k) (slowFreq c w) hT (Ball.direction_unit hk.1) hnξ
    (slow_freq_orth c hνw)).2.2.2.1
  have hq : ‖fluxMode k J w c‖ ≤ ‖phaseSlice J (c • k)‖ := by
    rw [fluxMode, norm_smul, Complex.norm_I, one_mul, ← BallLimit.adjoint_normalMap]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by
      rw [ContinuousLinearMap.adjoint.norm_map]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        ((Ball.normalMap_norm_le (m := m) _).trans_eq hnξ) (norm_nonneg _))
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hsi hq (norm_nonneg _) (by positivity))

public theorem traceMode_rapid {ell : ℝ} {H : Tensor d m}
    (he : Elliptic ell (fun _ : Point d => H)) {k : PhaseMode d} (hk : PrimitiveVector k)
    {J : Point d → Vec (Fin d × Fin m)} (hJ : PlaneFunction (direction k) J) (s : ℕ) :
    ∃ B ≥ 0, ∀ w, ‖w‖ = 1 → inner ℝ (direction k) w = 0 → ∀ j,
      ‖extendSlow k (traceMode H k J w) j‖ ≤ B * ((1 + ‖lattice j‖) ^ s)⁻¹ := by
  obtain ⟨B, hB, h⟩ := traceMode_norm he
  obtain ⟨Y, hY, _⟩ := (PhaseSpectrumParseval.proof J hJ.1).2.2 1 (s : ℤ) one_pos
  have hcoeff (j : PhaseMode d) : ‖phaseSlice J j‖ ≤ ‖Y‖ * ((1 + ‖lattice j‖) ^ s)⁻¹ := by
    have h := lp.norm_apply_le_norm two_ne_zero Y j
    rw [hY j, phaseWeight, one_mul, zpow_natCast, norm_smul, Real.norm_of_nonneg (by positivity)] at h
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact h
  refine ⟨B * ‖Y‖, by positivity, fun w hw hνw j => ?_⟩
  by_cases hj : ∃ c : ℤ, j = c • k
  · obtain ⟨c, rfl⟩ := hj
    rw [extendSlow_at hk.1, mul_assoc]
    exact (h k hk w hw hνw J c).trans (mul_le_mul_of_nonneg_left (hcoeff (c • k)) hB)
  · simp only [extendSlow, dite_eq_right hj, norm_zero]
    positivity



private theorem norm_summable {a : PhaseMode d → V} {A : ℝ}
    (ha : ∀ j, ‖a j‖ ≤ A * ((1 + ‖lattice j‖) ^ (d + 2))⁻¹) :
    Summable (fun j => ‖a j‖) :=
  ((KernelTools.summable_weight_inv d).mul_left A).of_nonneg_of_le (fun _ => norm_nonneg _) ha

private theorem circle_mul {p : ℝ} {a : ℤ → V} (ha : Summable (fun c => ‖a c‖))
    (z : ℂ) (x : AddCircle p) :
    circleSeries (fun c => z • a c) x = z • circleSeries a x :=
  ((circleSeries_hasSum ha x).const_smul z |>.congr_fun
    (fun c => smul_comm (fourier (-c) x) z (a c))).tsum_eq

private theorem trace_is_real {ell : ℝ} {H : Tensor d m} {k : PhaseMode d}
    (he : Elliptic ell (fun _ : Point d => H)) (hk : PrimitiveVector k)
    {w : Point d} (hw : ‖w‖ = 1) (hnw : inner ℝ (direction k) w = 0)
    {J : Point d → Vec (Fin d × Fin m)} (hJ : PlaneFunction (direction k) J) :
    ∀ (s : AddCircle (‖lattice k‖⁻¹)) α, (circleSeries (traceMode H k J w) s α).im = 0 := by
  let n := direction k
  let p := ‖lattice k‖⁻¹
  let : Fact (0 < p) := ⟨period_pos hk.1⟩
  let a := traceMode H k J w
  let b := fun c => -Complex.I • a c
  let T := tensorMap H
  let S := fun c => symbol T n (slowFreq c w)
  obtain ⟨K, hK, hnorm⟩ := traceMode_norm he
  have ha (r : ℕ) : Summable (fun c => cellWeight (c • k) ^ r * ‖a c‖) := by
    refine ((phase_rapid hJ.1 hk.1 r).mul_left K).of_nonneg_of_le
      (fun _ => by unfold cellWeight; positivity) fun c => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hnorm k hk w hw hnw J c) (by unfold cellWeight; positivity)
  have ha0 : Summable (fun c => ‖a c‖) := by simpa only [pow_zero, one_mul] using ha 0
  have hb (r : ℕ) : Summable (fun c => cellWeight (c • k) ^ r * ‖b c‖) := by
    simpa only [b, norm_smul, norm_neg, Complex.norm_I, one_mul] using ha r
  obtain ⟨v, hv, ht⟩ := slowSolution_from_coefficients he hk hw hnw b hb
  let f := planeDivergence n w J
  have hf := planeDivergence_plane (n := n) (e := w) hJ
  have hflux (c : ℤ) :
      (‖phaseFreq (c • k)‖ : ℂ) • S c (b c) = -Complex.I • phaseSlice f (c • k) := by
    rw [show phaseSlice f (c • k) = (‖phaseFreq (c • k)‖ : ℂ) • fluxMode k J w c from
      planeDivergence_slice hk.1 w hJ c]
    rcases eq_or_ne c 0 with rfl | hc
    · simp [Ball.phaseFreq_zero]
    obtain ⟨D, hD, hd⟩ := oneMode_dissipative he.1 (tensorMap_accretive he)
      (Ball.direction_unit hk.1) (slow_freq_unit hc hw) (slow_freq_orth c hnw)
    obtain ⟨_, _, hInv, _⟩ := forward_propagator hD hd
    change (‖phaseFreq (c • k)‖ : ℂ) • S c (-Complex.I • (S c).inverse (fluxMode k J w c)) = _
    have hInv' : (S c).IsInvertible := hInv
    rw [map_smul, hInv'.self_apply_inverse, smul_comm]
  have hz (x : Point d) (hx : inner ℝ n x = 0) : conormal (fun _ => H) n v x = 0 := by
    rw [(ht x hx).2]
    change realVector (circleSeries (fun c => (‖phaseFreq (c • k)‖ : ℂ) • S c (b c))
      ((inner ℝ w x : ℝ) : AddCircle p)) = 0
    simp_rw [hflux]
    rw [circle_mul (by simpa only [pow_zero, one_mul] using phase_rapid hf.1 hk.1 0)]
    apply PiLp.ext
    intro α
    change ((-Complex.I) * circleSeries (fun c => phaseSlice f (c • k))
      ((inner ℝ w x : ℝ) : AddCircle p) α).re = 0
    rw [phaseCircle_trace hk hf]
    simp [Complex.mul_re]
  obtain ⟨v₀, hv₀⟩ := slow_constant_of_zero_boundary he hk hw hnw hv (Or.inr hz)
  have hconst (s : AddCircle p) : realVector (-Complex.I • circleSeries a s) = v₀ := by
    induction s using Quotient.inductionOn with
    | h s =>
      have hx : inner ℝ n (s • w) = 0 := by rw [real_inner_smul_right, hnw, mul_zero]
      have hw' : inner ℝ w (s • w) = s := by simp [real_inner_smul_right, hw]
      have heq := (ht (s • w) hx).1
      rw [hv₀ _ hx.le, hw', circle_mul ha0] at heq
      exact heq.symm
  intro s α
  let Im : V →L[ℝ] ℝ := Complex.imCLM.comp ((EuclideanSpace.proj α).restrictScalars ℝ)
  have hIm (z : V) : Im z = realVector (-Complex.I • z) α := by
    change (z α).im = ((-Complex.I) * z α).re
    simp [Complex.mul_re]
  have hmean : (∫ s : AddCircle p, circleSeries a s ∂AddCircle.haarAddCircle) = 0 := by
    have h := circleSeries_coeff (p := p) ha0 0
    rw [neg_zero, fourierCoeff] at h
    simpa [a, traceMode_zero] using h
  have hi : Integrable (circleSeries (p := p) a) AddCircle.haarAddCircle :=
    (circleSeries_continuous ha0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hvmean := Im.integral_comp_comm hi
  rw [hmean, map_zero] at hvmean
  change (∫ s : AddCircle p, Im (circleSeries a s) ∂AddCircle.haarAddCircle) = 0 at hvmean
  simp_rw [hIm, hconst] at hvmean
  have hvz : v₀ α = 0 := by simpa using hvmean
  have hh := congrArg (fun z : Value m => z α) (hconst s)
  rw [hvz] at hh
  change ((-Complex.I) * circleSeries a s α).re = 0 at hh
  simpa [Complex.mul_re] using hh

public theorem correction {ell : ℝ} {H : Tensor d m} (he : Elliptic ell (fun _ : Point d => H))
    {k : PhaseMode d} (hk : PrimitiveVector k) {J : Point d → Vec (Fin d × Fin m)}
    (hJ : PlaneFunction (direction k) J) {w : Point d} (hw : ‖w‖ = 1) (hnw : inner ℝ (direction k) w = 0) :
    let a := extendSlow k (traceMode H k J w)
    let f := fun y => realVector (synthesize a y)
    PlaneFunction (direction k) f ∧
    (∀ θ, HasSum (fun c : ℤ => Complex.exp ((inner ℝ (phaseFreq (c • k)) θ : ℝ) * Complex.I) • traceMode H k J w c)
      (WithLp.toLp 2 fun α => (f θ α : ℂ))) ∧
    ∀ θ, WithLp.toLp 2 (fun α => (f θ α : ℂ)) = synthesize a θ := by
  intro a f
  obtain ⟨A, _, hA⟩ := traceMode_rapid he hk hJ (d + 2)
  have hsum := norm_summable (hA w hw hnw)
  have hslow (y : Point d) :
      synthesize a y = circleSeries (traceMode H k J w)
        ((-inner ℝ (direction k) y : ℝ) : AddCircle (‖lattice k‖⁻¹)) := by
    let s := -inner ℝ (direction k) y
    rw [← (extendSlow_hasSum hk.1 _ hsum y).tsum_eq, circleSeries]
    apply tsum_congr
    intro c
    have hc : KernelTools.character (c • k) y = cellCharacter (c • k) (-s • direction k) := by
      rw [← char_eq, KernelTools.character, KernelTools.character, BallSlope.slow_frequency c hk.1,
        real_inner_smul_right]
      simp only [real_inner_smul_left, real_inner_self_eq_norm_sq,
        Ball.direction_unit hk.1, one_pow, mul_one]
      simp [s]
      ring_nf
    rw [show Complex.exp ((inner ℝ (phaseFreq (c • k)) y : ℝ) * Complex.I) =
      KernelTools.character (c • k) y from rfl, hc, boundary_character_circle hk.1]
  have hf (θ : Point d) : WithLp.toLp 2 (fun α => (f θ α : ℂ)) = synthesize a θ := by
    apply PiLp.ext
    intro α
    change (((synthesize a θ) α).re : ℂ) = synthesize a θ α
    apply Complex.ext
    · rfl
    · rw [Complex.ofReal_im, hslow, trace_is_real he hk hw hnw hJ]
  have hs : ContDiff ℝ ∞ (synthesize a) := by
    rw [contDiff_infty]
    intro s
    obtain ⟨M, hM, h⟩ := traceMode_rapid he hk hJ (s + d + 2)
    exact (synthesize_bound _ hM (h w hw hnw)).1
  refine ⟨⟨⟨realVector_smooth hs, ?_⟩, ?_⟩, ?_, hf⟩
  · intro θ j
    apply congrArg realVector
    rw [synthesize_eq]
    apply tsum_congr
    intro i
    rw [KernelTools.character_periodic i θ j]
  · intro θ θ' h
    change realVector (synthesize a θ) = realVector (synthesize a θ')
    rw [hslow, hslow, h]
  · intro θ
    rw [hf θ]
    exact extendSlow_hasSum hk.1 _ hsum θ



public theorem phase_error {f f₀ φ : Field d m} (hf : TorusSmooth f) (hf₀ : TorusSmooth f₀)
    (a : PhaseMode d → V) (ha : Summable fun j => ‖a j‖)
    (hφ : ∀ y, WithLp.toLp 2 (fun α => (φ y α : ℂ)) = synthesize a y)
    {s : ℕ} {A : ℝ} (hA : 0 ≤ A)
    (hbound : ∀ j, ‖phaseSlice f j - phaseSlice f₀ j - a j‖ ≤
      A * ((1 + ‖lattice j‖) ^ (s + d + 2))⁻¹) :
    ∀ i ≤ s, ∀ x, ‖iteratedFDeriv ℝ i (fun y => f y - (f₀ y + φ y)) x‖ ≤
      (A * (2 * Real.pi) ^ i) * ∑' j : PhaseMode d, ((1 + ‖lattice j‖) ^ (d + 2))⁻¹ := by
  let b := fun j => phaseSlice f j - phaseSlice f₀ j - a j
  have hfS : Summable (fun j => ‖phaseSlice f j‖) := by
    simpa only [pow_zero, one_mul] using summable_phaseSlice hf 0
  have hf₀S : Summable (fun j => ‖phaseSlice f₀ j‖) := by
    simpa only [pow_zero, one_mul] using summable_phaseSlice hf₀ 0
  let rePi : V →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.pi fun α => Complex.reCLM.comp ((EuclideanSpace.proj α).restrictScalars ℝ)
  let R : V →L[ℝ] Value m :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.toContinuousLinearMap.comp rePi
  have hR (z : V) : R z = realVector z := rfl
  have hRnorm : ‖R‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul, hR]
    exact norm_realVector_le z
  have hRreal (v : Value m) : R (WithLp.toLp 2 (fun α => (v α : ℂ))) = v := by
    apply PiLp.ext
    intro i
    change ((v i : ℂ)).re = v i
    exact Complex.ofReal_re _
  have hpoint : (fun y => f y - (f₀ y + φ y)) = R ∘ synthesize b := by
    funext y
    have hsum := (((synthesize_hasSum _ hfS y).sub (synthesize_hasSum _ hf₀S y)).sub
      (synthesize_hasSum _ ha y)).congr_fun (g := fun j => KernelTools.character j y • b j)
        (fun j => by simp only [b, smul_sub])
    have he : synthesize b y = synthesize (phaseSlice f) y - synthesize (phaseSlice f₀) y - synthesize a y :=
      hsum.tsum_eq
    rw [Function.comp_apply, he, synthesize_slice hf, synthesize_slice hf₀, ← hφ, map_sub, map_sub,
      hRreal, hRreal, hRreal, sub_add_eq_sub_sub]
  obtain ⟨hb, h⟩ := synthesize_bound b hA hbound
  intro i hi x
  rw [hpoint]
  refine (R.norm_iteratedFDeriv_comp_left (x := x) hb.contDiffAt (by exact_mod_cast hi)).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) hRnorm).trans (h i hi x)

end BoundaryLayers.NeumannTrace
