/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.ConeTerms
import all BoundaryLayers.Proofs.Regularity.SlowSolution.Energies
import all BoundaryLayers.Proofs.Regularity.ConeHead.Energy
import all BoundaryLayers.Proofs.Regularity.DenseKinks.DirichletCone
import BoundaryLayers.Proofs.Regularity.DenseKinks.NeumannEnergy
import BoundaryLayers.Proofs.Regularity.SlowSolution.Main

/-! The complex Fourier sums for the slow boundary energies. -/

open ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section

namespace BoundaryLayers.ConeSeries

open SlowSolutionProof

variable {d m : ℕ}

private theorem circleSeries_smul {p : ℝ} {a : ℤ → PhaseVec (Fin m)}
    (ha : Summable fun c => ‖a c‖) (z : ℂ) (x : AddCircle p) :
    circleSeries (fun c => z • a c) x = z • circleSeries a x := by
  have hs : Summable (fun c => ‖z • a c‖) := by
    simpa only [norm_smul] using ha.mul_left ‖z‖
  apply (circleSeries_hasSum hs x).unique
  exact ((circleSeries_hasSum ha x).const_smul z).congr_fun
    (fun c => smul_comm (fourier (-c) x) z (a c))

private theorem rotated_plane_trace {k : PhaseMode d} (hk : PrimitiveVector k)
    {φ : Field d m} (hφ : PlaneFunction (direction k) φ) (s : ℝ) :
    realVector (circleSeries (fun c : ℤ => Complex.I • phaseSlice φ (c • k))
      (s : AddCircle ‖lattice k‖⁻¹)) = 0 := by
  have hsum : Summable (fun c : ℤ => ‖phaseSlice φ (c • k)‖) := by
    simpa only [pow_zero, one_mul] using phase_rapid hφ.1 hk.1 0
  rw [circleSeries_smul hsum]
  apply PiLp.ext
  intro α
  change (Complex.I * circleSeries (fun c : ℤ => phaseSlice φ (c • k))
    (s : AddCircle ‖lattice k‖⁻¹) α).re = 0
  rw [phaseCircle_trace hk hφ]
  simp [Complex.mul_re]

private theorem zero_traces {ell : ℝ} {H : Tensor d m}
    (hH : Elliptic ell (fun _ => H)) {k : PhaseMode d} (hk : PrimitiveVector k)
    {ω : Point d} (hω : ‖ω‖ = 1) (ho : inner ℝ (direction k) ω = 0) :
    ∃ w, SlowSolution H k ω w ∧ ∀ x, inner ℝ (direction k) x = 0 →
      w x = 0 ∧ conormal (fun _ => H) (direction k) w x = 0 := by
  obtain ⟨w, hw, ht⟩ := slowSolution_from_coefficients hH hk hω ho (fun _ => 0)
    (fun _ => by simp)
  have hzero : realVector (0 : PhaseVec (Fin m)) = 0 := by
    apply PiLp.ext
    intro α
    simp [realVector, vec]
  exact ⟨w, hw, fun x hx => by simpa [circleSeries, hzero] using ht x hx⟩

private theorem pairing_hasSum {k : PhaseMode d} (hk : PrimitiveVector k)
    {ω : Point d} (hω : ‖ω‖ = 1) {ψ : Field d m} (hψ : PlaneFunction (direction k) ψ)
    {a : ℤ → PhaseVec (Fin m)} (ha : Summable fun c => ‖a c‖)
    (hz : (slowMean k ω fun x => inner ℝ (slowValue (direction k) ω ψ x)
      (realVector (circleSeries (fun c => Complex.I • a c)
        ((inner ℝ ω x : ℝ) : AddCircle ‖lattice k‖⁻¹)))) = 0) :
    HasSum (fun c => inner ℂ (phaseSlice ψ (c • k)) (a c))
      (Complex.ofReal (∑' c, (inner ℂ (phaseSlice ψ (c • k)) (a c)).re)) := by
  obtain ⟨B, _, hB⟩ := ConeHead.coefficient_bound hψ.1
  have hs : Summable (fun c => inner ℂ (phaseSlice ψ (c • k)) (a c)) :=
    Summable.of_norm_bounded (ha.mul_left B) (fun c =>
    (norm_inner_le_norm (𝕜 := ℂ) (phaseSlice ψ (c • k)) (a c)).trans
      (mul_le_mul_of_nonneg_right (hB (c • k)) (norm_nonneg _)))
  rw [slowMean_circle_pairing hk hω hψ (fun c => Complex.I • a c)
    (by simpa only [norm_smul, Complex.norm_I, one_mul] using ha)] at hz
  simp only [inner_smul_right, Complex.I_mul_re, tsum_neg, neg_eq_zero] at hz
  convert hs.hasSum using 1
  exact Complex.ext (Complex.re_tsum hs).symm (by rw [Complex.ofReal_im, Complex.im_tsum hs, hz])

private theorem slice_weighted_symbol_summable {ell : ℝ} {H : Tensor d m}
    (hH : Elliptic ell (fun _ => H)) {k : PhaseMode d} (hk : PrimitiveVector k)
    {ω : Point d} (hω : ‖ω‖ = 1) (ho : inner ℝ (direction k) ω = 0)
    {φ : Field d m} (hφ : TorusSmooth φ) :
    Summable (fun c : ℤ => ‖(‖phaseFreq (c • k)‖ : ℂ) •
      symbol (tensorMap H) (direction k) (slowFreq c ω) (phaseSlice φ (c • k))‖) := by
  obtain ⟨b, hb, hs⟩ := RegSymbol.proof d m ell ‖tensorMap H‖ hH.1
  refine ((ConeHead.summable_weighted hφ hk).mul_left b⁻¹).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun c => ?_)
  rcases eq_or_ne c 0 with rfl | hc
  · simp [Ball.phaseFreq_zero]
  have hS := (hs _ _ _ (tensorMap_accretive hH) (Ball.direction_unit hk.1)
    (slow_freq_unit hc hω) (slow_freq_orth c ho)).2.2.1
  rw [norm_smul, Complex.norm_real, norm_norm, mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    ((le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hS (norm_nonneg _))) (norm_nonneg _)

private theorem traceMode_rapid {ell : ℝ} {H : Tensor d m} (hH : Elliptic ell (fun _ => H))
    {k : PhaseMode d} (hk : PrimitiveVector k) {ω : Point d}
    (hω : ‖ω‖ = 1) (ho : inner ℝ (direction k) ω = 0)
    {J : Point d → Vec (Fin d × Fin m)} (hJ : TorusSmooth J) (r : ℕ) :
    Summable fun c : ℤ => cellWeight (c • k) ^ r * ‖traceMode H k J ω c‖ := by
  obtain ⟨b, hb, hs⟩ := RegSymbol.proof d m ell ‖tensorMap H‖ hH.1
  refine ((phase_rapid hJ hk.1 r).mul_left b⁻¹).of_nonneg_of_le
    (fun _ => by unfold cellWeight; positivity) (fun c => ?_)
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by unfold cellWeight; positivity)
  rcases eq_or_ne c 0 with rfl | hc
  · have hzero : fluxMode k J ω 0 = 0 := by
      ext α
      simp [fluxMode, slowFreq, phaseContract]
    simp only [traceMode, hzero, map_zero, norm_zero]
    positivity
  have hξ := slow_freq_unit hc hω
  have hS := (hs _ _ _ (tensorMap_accretive hH) (Ball.direction_unit hk.1)
    hξ (slow_freq_orth c ho)).2.2.2.1
  have hq : ‖fluxMode k J ω c‖ ≤ ‖phaseSlice J (c • k)‖ := by
    simpa only [fluxMode, norm_smul, Complex.norm_I, one_mul, hξ] using
      ConeHead.norm_phaseContract_le (slowFreq c ω) (phaseSlice J (c • k))
  exact (le_opNorm _ _).trans (mul_le_mul hS hq (norm_nonneg _) (inv_nonneg.mpr hb.le))

private theorem traceMode_flux {ell : ℝ} {H : Tensor d m} (hH : Elliptic ell (fun _ => H))
    {k : PhaseMode d} (hk : PrimitiveVector k) {ω : Point d}
    (hω : ‖ω‖ = 1) (ho : inner ℝ (direction k) ω = 0)
    {J : Point d → Vec (Fin d × Fin m)} (hJ : PlaneFunction (direction k) J) (c : ℤ) :
    (‖phaseFreq (c • k)‖ : ℂ) •
      symbol (tensorMap H) (direction k) (slowFreq c ω) (traceMode H k J ω c) =
        phaseSlice (planeDivergence (direction k) ω J) (c • k) := by
  rw [planeDivergence_slice hk.1 ω hJ c]
  rcases eq_or_ne c 0 with rfl | hc
  · simp [Ball.phaseFreq_zero]
  obtain ⟨D, hD, hd⟩ := oneMode_dissipative hH.1 (tensorMap_accretive hH)
    (Ball.direction_unit hk.1) (slow_freq_unit hc hω) (slow_freq_orth c ho)
  obtain ⟨_, _, hInv, _⟩ := forward_propagator hD hd
  exact congrArg ((‖phaseFreq (c • k)‖ : ℂ) • ·) (hInv.self_apply_inverse (fluxMode k J ω c))

private theorem slowMean_congr {k : PhaseMode d} {ω : Point d}
    (ho : inner ℝ (direction k) ω = 0) {F G : Point d → ℝ}
    (h : ∀ x, inner ℝ (direction k) x = 0 → F x = G x) :
    slowMean k ω F = slowMean k ω G := by
  unfold slowMean
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  exact h _ (by rw [real_inner_smul_right, ho, mul_zero])

private theorem value_hasSum {ell : ℝ} {H : Tensor d m} (hH : Elliptic ell (fun _ => H))
    {k : PhaseMode d} (hk : PrimitiveVector k) {ω : Point d}
    (hω : ‖ω‖ = 1) (ho : inner ℝ (direction k) ω = 0) {φ ψ : Field d m}
    (hφ : PlaneFunction (direction k) φ) (hψ : PlaneFunction (direction k) ψ)
    {E : ℝ} (hE : ValueEnergy H k φ ψ ω E) :
    HasSum (valueTerm H k φ ψ ω) (E : ℂ) := by
  let a (c : ℤ) := phaseSlice φ (c • k)
  let q (c : ℤ) := (‖phaseFreq (c • k)‖ : ℂ) •
    symbol (tensorMap H) (direction k) (slowFreq c ω) (a c)
  -- The rotated coefficients turn the imaginary part into a real boundary problem.
  obtain ⟨w, hw, ht⟩ := slowSolution_from_coefficients hH hk hω ho (fun c => Complex.I • a c)
    (fun r => by simpa only [a, norm_smul, Complex.norm_I, one_mul] using phase_rapid hφ.1 hk.1 r)
  obtain ⟨w₀, hw₀, ht₀⟩ := zero_traces hH hk hω ho
  have huniq := (RegSlowSolution.proof d m ell H k ω hH hk hω ho).2.2
  have hzero : ValueEnergy H k (fun _ => 0) ψ ω 0 := by
    refine ⟨w₀, hw₀, fun x hx => (ht₀ x hx).1, ?_⟩
    rw [slowMean_congr ho (G := fun _ => 0) (fun x hx => by rw [(ht₀ x hx).2, inner_zero_right])]
    simp [slowMean]
  have hwEnergy : ValueEnergy H k (fun _ => 0) ψ ω
      (slowMean k ω fun x => inner ℝ (slowValue (direction k) ω ψ x)
        (conormal (fun _ => H) (direction k) w x)) :=
    ⟨w, hw, fun x hx => (ht x hx).1.trans (rotated_plane_trace hk hφ _), rfl⟩
  have hz := DenseKinks.valueEnergy_unique (fun v u hv hu => (huniq v u hv hu).1) ho hwEnergy hzero
  have hq : Summable fun c => ‖q c‖ := slice_weighted_symbol_summable hH hk hω ho hφ.1
  have hpair := pairing_hasSum hk hω hψ hq (hz := by
    rw [← hz]
    apply slowMean_congr ho
    intro x hx
    rw [(ht x hx).2]
    simp only [q, map_smul, smul_comm (‖phaseFreq (_ • k)‖ : ℂ) Complex.I])
  have hE' := DenseKinks.valueEnergy_unique (fun v u hv hu => (huniq v u hv hu).1) ho
    hE (slow_value_energy hH hk hω ho hφ hψ)
  rw [hE']
  change HasSum (fun c => valueTerm H k φ ψ ω c) _
  simpa only [q, a, inner_smul_right, smul_eq_mul, valueTerm, Complex.re_ofReal_mul] using hpair

private theorem flux_hasSum {ell : ℝ} {H : Tensor d m} (hH : Elliptic ell (fun _ => H))
    {k : PhaseMode d} (hk : PrimitiveVector k) {ω : Point d}
    (hω : ‖ω‖ = 1) (ho : inner ℝ (direction k) ω = 0)
    {J J' : Point d → Vec (Fin d × Fin m)}
    (hJ : PlaneFunction (direction k) J) (hJ' : PlaneFunction (direction k) J')
    {E : ℝ} (hE : FluxEnergy H k J J' ω E) :
    HasSum (fluxTerm H k J J' ω) (E : ℂ) := by
  let a := traceMode H k J ω
  obtain ⟨w, hw, ht⟩ := slowSolution_from_coefficients hH hk hω ho (fun c => Complex.I • a c)
    (fun r => by simpa only [norm_smul, Complex.norm_I, one_mul] using traceMode_rapid hH hk hω ho hJ.1 r)
  obtain ⟨w₀, hw₀, ht₀⟩ := zero_traces hH hk hω ho
  have hzero : FluxEnergy H k (fun _ => 0) J' ω 0 := by
    refine ⟨w₀, hw₀, fun x hx => (ht₀ x hx).2.trans ?_, ?_⟩
    · apply PiLp.ext
      intro α
      simp [slowFlux, slowValue, vec]
    · rw [slowMean_congr ho (G := fun _ => 0) (fun x hx => by rw [(ht₀ x hx).1, inner_zero_right])]
      simp [slowMean]
  have hwEnergy : FluxEnergy H k (fun _ => 0) J' ω
      (slowMean k ω fun x => inner ℝ (slowFlux (direction k) ω J' x) (w x)) := by
    refine ⟨w, hw, fun x hx => ?_, rfl⟩
    have hmode (c : ℤ) : (‖phaseFreq (c • k)‖ : ℂ) •
        symbol (tensorMap H) (direction k) (slowFreq c ω) (Complex.I • a c) =
          Complex.I • phaseSlice (planeDivergence (direction k) ω J) (c • k) := by
      rw [map_smul, smul_comm, traceMode_flux hH hk hω ho hJ]
    rw [(ht x hx).2, funext hmode, rotated_plane_trace hk (planeDivergence_plane hJ)]
    apply PiLp.ext
    intro α
    simp [slowFlux, slowValue, vec]
  have hz := DenseKinks.fluxEnergy_unique RegSlowSolution.proof hH hk hω ho hJ' hwEnergy hzero
  have ha : Summable fun c => ‖a c‖ := by
    simpa only [pow_zero, one_mul] using traceMode_rapid hH hk hω ho hJ.1 0
  have hpair := pairing_hasSum hk hω (planeDivergence_plane (e := ω) hJ') ha (hz := by
    rw [← hz]
    apply slowMean_congr ho
    intro x hx
    rw [← slowFlux_eq_planeValue hJ' hω, (ht x hx).1])
  have hterm (c : ℤ) :
      inner ℂ (phaseSlice (planeDivergence (direction k) ω J') (c • k)) (a c) =
        fluxTerm H k J J' ω c := by
    rw [planeDivergence_slice hk.1 ω hJ' c, inner_smul_left, Complex.conj_ofReal]
    rfl
  have hE' := DenseKinks.fluxEnergy_unique RegSlowSolution.proof hH hk hω ho hJ'
    hE (slow_flux_energy hH hk hω ho hJ hJ')
  rw [hE']
  change HasSum (fun c => fluxTerm H k J J' ω c) _
  simpa only [hterm, fluxTerm, fluxMode, traceMode, Complex.re_ofReal_mul] using hpair

/-- The Dirichlet cone series sums to the mean value energy. -/
public theorem valueTerm_hasSum {D m : ℕ} {ell : ℝ} {A : Coeff (D + 1) m}
    {χ χstar : Corrector (D + 1) m} {H : Tensor (D + 1) m}
    {f f' φ φ' : Field (D + 1) m} (_hD : 1 ≤ D) (_hA : Elliptic ell A)
    (_hs : SmoothCoefficients A) (hc : HasCells A χ χstar H)
    (_hf : TorusSmooth f) (_hf' : TorusSmooth f')
    {k : Fin (D + 1) → ℤ} (hk : PrimitiveVector k)
    (hφ : LayerLimit A (direction k) f φ) (hφ' : LayerLimit (adjoint A) (direction k) f' φ')
    {ω : Point (D + 1)} (hω : ‖ω‖ = 1) (ho : inner ℝ (direction k) ω = 0)
    {E : ℝ} (hE : ValueEnergy H k φ φ' ω E) :
    HasSum (valueTerm H k φ φ' ω) (E : ℂ) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hH, _⟩ := hc
  exact value_hasSum hH hk hω ho hφ.1 hφ'.1 hE

/-- The Neumann cone series sums to the mean flux energy. -/
public theorem fluxTerm_hasSum {D m : ℕ} {ell : ℝ} {A : Coeff (D + 1) m}
    {χ χstar : Corrector (D + 1) m} {H : Tensor (D + 1) m}
    {g g' : Fin (D + 1) → Fin (D + 1) → Field (D + 1) m}
    (_hD : 1 ≤ D) (_hA : Elliptic ell A) (_hs : SmoothCoefficients A)
    (hc : HasCells A χ χstar H)
    (_hg : ∀ i j, TorusSmooth (g i j)) (_hg' : ∀ i j, TorusSmooth (g' i j))
    {k : Fin (D + 1) → ℤ} (hk : PrimitiveVector k)
    {J J' : Point (D + 1) → Vec (Fin (D + 1) × Fin m)}
    (hJ : LayerCurrent A (direction k) g J) (hJ' : LayerCurrent (adjoint A) (direction k) g' J')
    {ω : Point (D + 1)} (hω : ‖ω‖ = 1) (ho : inner ℝ (direction k) ω = 0)
    {E : ℝ} (hE : FluxEnergy H k J J' ω E) :
    HasSum (fluxTerm H k J J' ω) (E : ℂ) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hH, _⟩ := hc
  exact flux_hasSum hH hk hω ho hJ.1 hJ'.1 hE

end BoundaryLayers.ConeSeries
