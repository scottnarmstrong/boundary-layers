/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreenNeumann.FiniteSlope
import BoundaryLayers.Proofs.Regularity.ConeGreen.Assembly
import BoundaryLayers.Proofs.Regularity.RationalLimit.Main
public import BoundaryLayers.Defs.Main.ConeTerms
import all BoundaryLayers.Proofs.Regularity.ConeSum.Neumann

public import BoundaryLayers.Statements.Regularity.Cones
public import BoundaryLayers.Statements.Regularity.Tail
import BoundaryLayers.Proofs.Regularity.ConeSum.NeumannPair
import BoundaryLayers.Proofs.Regularity.ConeSum.NeumannInputs
import BoundaryLayers.Proofs.Regularity.ConeSum.NeumannOutput
import BoundaryLayers.Proofs.Regularity.ConeSum.Current
import BoundaryLayers.Proofs.Regularity.ConeSum.Variation
import BoundaryLayers.Proofs.Phase.MovingCalculusAndModalGreen.MovingCalculus
import BoundaryLayers.Proofs.Regularity.BallExact.Modal
import BoundaryLayers.Proofs.Regularity.Ball.Layer
import BoundaryLayers.Proofs.Regularity.ConeSum.Finite
import BoundaryLayers.Proofs.Regularity.ConeSum.Coefficients
import BoundaryLayers.Proofs.Regularity.ConeSum.Energies
import BoundaryLayers.Proofs.Regularity.Series.CapGeometry
import BoundaryLayers.Proofs.Regularity.Main
import BoundaryLayers.Proofs.Regularity.BallLimit.Bound
import BoundaryLayers.Proofs.Regularity.BallLimit.Cauchy
import BoundaryLayers.Proofs.Regularity.Outputs.Main
import BoundaryLayers.Proofs.Regularity.Outputs.Diag
import BoundaryLayers.Proofs.Regularity.Series.Main
import BoundaryLayers.Proofs.Regularity.Symbol.Main
import BoundaryLayers.Proofs.Regularity.Symbol.Tensor
import BoundaryLayers.Proofs.Cell.CellColumns.CellColumns
import BoundaryLayers.Proofs.Expansion.Decay.Forced

/-! The Neumann cone slope. -/

noncomputable section

open Filter Topology

namespace BoundaryLayers.ConeGreenNeumann

open ConeSum ConeGreen

public theorem fixedGradient_slope {D m : ℕ} {ell M₀ : ℝ}
    (hD : 1 ≤ D) {A : Coeff (D + 1) m} (he : Elliptic ell A) (hA : SmoothCoefficients A)
    {χ χstar : Corrector (D + 1) m} {H : Tensor (D + 1) m} (hcell : HasCells A χ χstar H)
    {e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)} (he' : IsFrame e)
    {k : PhaseMode (D + 1)} (hk : PrimitiveVector k)
    {L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m)}
    (hacc : PhaseAccretive (ell / 2) M₀ L) (hrep : PhaseKernelRep A 1 0 L)
    {g g' : Fin (D + 1) → Fin (D + 1) → Field (D + 1) m}
    (hg : ∀ i j, TorusSmooth (g i j)) (hg' : ∀ i j, TorusSmooth (g' i j))
    {J J' : Point (D + 1) → Vec (Fin (D + 1) × Fin m)}
    (hJ : LayerCurrent A (direction k) g J) (hJ' : LayerCurrent (adjoint A) (direction k) g' J')
    {x y : PhaseSeq (D + 1) (PhaseGrad (D + 1) m)}
    (hx : ∀ j, x j = tangentArray (direction k) g j)
    (hy : ∀ j, y j = tangentArray (direction k) g' j)
    (hxs : ∀ s : ℕ, ModeSobolev s x)
    {U₀ : Point (D + 1) → PhaseSeq (D + 1) (PhaseGrad (D + 1) m)}
    (hU : ∀ n, ‖n‖ = 1 → Tendsto (fun R : ℕ => ballGradient L R n x) atTop (𝓝 (U₀ n)))
    {N N' : ∀ R, FastFamily (D + 1) m R}
    (hN : ∀ R, @FastFamily.Valid D m R (N R) k L x)
    (hN' : ∀ R, @FastFamily.Valid D m R (N' R) k (ContinuousLinearMap.adjoint L) y)
    {θ : Point D} (hθ : ‖θ‖ = 1) {a : ℝ}
    (ha : Tendsto (fun R => (fastLinear (k := k) (L := L) (x := x) (y := y) (N R) (N' R) (e k θ)).re)
      atTop (𝓝 a)) :
    let V (n : Point (D + 1)) := (inner ℂ y (U₀ n)).re
    Tendsto (fun r : ℝ => r⁻¹ • (V (capPoint (direction k) (e k) (r • θ)) - V (direction k)))
      (𝓝[>] 0) (𝓝 (a + ∑' c, (fluxTerm H k J J' (e k θ) c).re)) := by
  have hν := Series.norm_direction hk
  have hEll : 0 < ell / 2 := by have := he.1; positivity
  have hM₀ := (ContinuousLinearMap.opNorm_nonneg L).trans hacc.1
  obtain ⟨M', T, hT, hTrep, hH, hTH⟩ := shiftedFamily RegShiftedTensor.proof hEll hacc hA hrep hcell
  obtain ⟨b, p, q, hb, hpole⟩ := RegBallPole.proof D m (ell / 2) M₀ hD hEll hM₀
  have hAdj := CellAdjointCoefficients.proof (D + 1) m ell A
  obtain ⟨hxlim, hxB⟩ := currentLimit RegRationalLimit.proof hD hA he hrep hk hg hJ hx
  obtain ⟨hylim, hyB⟩ := currentLimit RegRationalLimit.proof hD (hAdj.2.1 hA) (hAdj.1 he)
    (adjointOperator hrep) hk hg' hJ' hy
  choose B hB0 hB using Decay.exists_coefficientBound hA
  let F : ℕ → Point (D + 1) → ℝ :=
    fun i n => (inner ℂ y (ballGradient L (2 ^ (i + 1)) (‖n‖⁻¹ • n) x)).re
  let V : Point (D + 1) → ℝ := fun n => (inner ℂ y (U₀ n)).re
  have hFU (n : Point (D + 1)) (hn : ‖n‖ = 1) :
      Tendsto (fun i => F i n) atTop (𝓝 (V n)) := by
    have h : Tendsto (fun R : ℕ => (inner ℂ y (ballGradient L R n x)).re) atTop (𝓝 (V n)) :=
      (Complex.continuous_re.tendsto _).comp ((tendsto_const_nhds (x := y)).inner (hU n hn))
    simp only [F, hn, inv_one, one_smul]
    exact h.comp ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℕ))).comp (tendsto_add_atTop_nat 1))
  obtain ⟨p', q', δ, hF, _, hFC⟩ :=
    fixedPairing (fun R n => ballGradient L R n) x y (fun R hR => (hpole L e R hacc he' hR).2) (by
      obtain ⟨r, hr⟩ := RegBallBound.proof (D + 1) 0
      obtain ⟨C, _, hC⟩ := hr m ell (B r) he.1 (hB0 r)
      refine ⟨C * phaseNorm 1 (⇑x), fun n hn => ?_⟩
      rw [RegOutputsAux.norm_eq_phaseNorm]
      exact (hC A L hA he (hB r) hrep n 2 hn).2 x (hxs 1)) (by
      intro N
      obtain ⟨r, s, hr⟩ := RegBallCauchy.proof (D + 1) 0 N
      obtain ⟨C, _, hC⟩ := hr m ell (B r) he.1 (hB0 r)
      refine ⟨C * phaseNorm s (⇑x), fun n R R' hn hR hRR' => ?_⟩
      rw [RegOutputsAux.norm_eq_phaseNorm, mul_right_comm]
      exact (hC A L hA he (hB r) hrep n R R' hn hR hRR').2 x (hxs s))
  let S (i : ℕ) (θ : Point D) :=
    ∑ c ∈ slowIndices (2 ^ (i + 1)) k, ‖phaseFreq (c • k)‖ *
      (inner ℂ (slowInput c (e k θ) (ballCurrent (ContinuousLinearMap.adjoint L) (2 ^ (i + 1)) (direction k) y (c • k)))
        (ContinuousLinearMap.inverse (symbol (T (2 ^ (i + 1)) (c • k)) (direction k) (slowFreq c (e k θ)))
          (slowInput c (e k θ) (ballCurrent L (2 ^ (i + 1)) (direction k) x (c • k))))).re
  obtain ⟨μ, hμ, hsym⟩ := RegSymbol.proof (D + 1) m (ell / 2) M' hEll
  have hS (θ : Point D) (hθ : ‖θ‖ = 1) :
      Tendsto (fun i => S i θ) atTop (𝓝 (currentEnergy k H J J' (e k θ))) := by
    have hw : ‖e k θ‖ = 1 := (e k).norm_map θ |>.trans hθ
    have hξ {c : ℤ} (hc : c ≠ 0) : ‖slowFreq c (e k θ)‖ = 1 := norm_slowFreq hc hw
    have hO (c : ℤ) : inner ℝ (direction k) (slowFreq c (e k θ)) = 0 := by
      simp [slowFreq, real_inner_smul_right, he' k θ]
    have hnorm {c : ℤ} (hc : c ≠ 0) (v : PhaseGrad (D + 1) m) : ‖slowInput c (e k θ) v‖ ≤ ‖v‖ := by
      rw [slowInput_apply, norm_smul, Complex.norm_I, one_mul, ← BallExact.normal_adjoint]
      exact (((normalMap (m := m) (slowFreq c (e k θ))).adjoint.le_opNorm v)).trans (by
        rw [ContinuousLinearMap.adjoint.norm_map]
        exact (mul_le_mul_of_nonneg_right (Ball.normalMap_norm_le _) (norm_nonneg _)).trans_eq
          (by rw [hξ hc, one_mul]))
    obtain ⟨a, ha⟩ := hxB 3
    obtain ⟨a', ha'⟩ := hyB 0
    have hLimit := energySumLimit k
      (fun R c => slowInput c (e k θ) (ballCurrent L R (direction k) x (c • k)))
      (fun R c => slowInput c (e k θ) (ballCurrent (ContinuousLinearMap.adjoint L) R (direction k) y (c • k)))
      (fun c => slowInput c (e k θ) (phaseSlice J (c • k))) (fun c => slowInput c (e k θ) (phaseSlice J' (c • k)))
      (fun R c => ContinuousLinearMap.inverse (symbol (T R (c • k)) (direction k) (slowFreq c (e k θ))))
      (fun c => ContinuousLinearMap.inverse (symbol (tensorMap H) (direction k) (slowFreq c (e k θ))))
      (fun c _ => ((slowInput c (e k θ)).continuous.tendsto _).comp (hxlim c))
      (fun c _ => ((slowInput c (e k θ)).continuous.tendsto _).comp (hylim c))
      (fun c hc => ((hsym _ _ _ hH hν (hξ hc) (hO c)).2.2.2.2.2
        (fun R => T R (c • k)) (fun R => hT R (c • k)) (hTH (c • k))).2)
      (le_max_right a 0) (le_max_right a' 0) (inv_nonneg.mpr hμ.le) (by
        intro R c hc
        have hc' := (Finset.mem_filter.mp hc).2.1
        refine ⟨?_, ?_, (hsym _ _ _ (hT R (c • k)) hν (hξ hc') (hO c)).2.2.2.1⟩
        · exact (hnorm hc' _).trans ((ha R c).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
        · exact (hnorm hc' _).trans ((ha' R c).trans
            (by simp : a' * ((1 + |(c : ℝ)|) ^ (0 : ℕ))⁻¹ ≤ max a' 0)))
    exact hLimit.comp ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℕ))).comp
      (tendsto_add_atTop_nat 1))
  have hSl : ∀ᶠ i : ℕ in atTop,
      Tendsto (fun r : ℝ => r⁻¹ • (F i (capPoint (direction k) (e k) (r • θ)) - F i (direction k)))
        (𝓝[>] 0) (𝓝 ((fastLinear (k := k) (L := L) (x := x) (y := y)
          (N (2 ^ (i + 1))) (N' (2 ^ (i + 1))) (e k θ)).re + S i θ)) := by
    filter_upwards [((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).comp
      (tendsto_add_atTop_nat 1)).eventually_ge_atTop ‖lattice k‖] with i hi
    change ‖lattice k‖ ≤ (2 : ℝ) ^ (i + 1) at hi
    have hw := ((e k).norm_map θ).trans hθ
    let R : ℕ := 2 ^ (i + 1)
    have hs := finite_slope RegSlowBlock.proof (hN R) (hN' R) hD hEll hacc hk
      (show ‖lattice k‖ ≤ R from by simpa [R] using hi)
      (fun c hc => hTrep R (c • k) (Finset.mem_filter.mp hc).2.2) hw (he' k θ)
    have h := (Complex.continuous_re.tendsto _).comp hs
    have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 / 2 :=
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0) (Iio_mem_nhds (by norm_num))
    have heq : ∀ᶠ r : ℝ in 𝓝[>] 0,
        ((r⁻¹ : ℂ) * (inner ℂ y (ballGradient L (2 ^ (i + 1)) (nearPoint (direction k) (e k θ) r) x) -
          inner ℂ y (ballGradient L (2 ^ (i + 1)) (direction k) x))).re =
          r⁻¹ • (F i (capPoint (direction k) (e k) (r • θ)) - F i (direction k)) := by
      filter_upwards [self_mem_nhdsWithin, hsmall] with r hr hr'
      change 0 < r at hr
      have hc := Series.norm_capPoint hν (he' k) (y := r • θ) (by
        rw [norm_smul, Real.norm_of_nonneg hr.le, hθ, mul_one]
        linarith)
      have hcap := capPoint_eq_nearPoint (k := k) (e k) hθ hr.le
      have hn := hc
      rw [hcap] at hn
      simp [F, hn, hν, hcap, Complex.mul_re, smul_eq_mul]
    simpa only [R, slowSlope, S, slowInput_apply, Complex.add_re, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using h.congr' heq
  have ha' := ha.comp ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℕ))).comp
    (tendsto_add_atTop_nat 1))
  have h := dyadic_slope hD hb he' hF hFC hFU hk hθ ha' (hS θ hθ) hSl
  simpa only [currentEnergy, fluxTerm, traceMode, fluxMode, slowInput_apply, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using h

end BoundaryLayers.ConeGreenNeumann
