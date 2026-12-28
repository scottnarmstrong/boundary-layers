/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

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
import BoundaryLayers.Proofs.Cell.CellColumns.CellColumns
import BoundaryLayers.Proofs.Expansion.Decay.Forced

/-! The Neumann cone slope. -/

noncomputable section

open Filter Topology

namespace BoundaryLayers

open ConeSum

private def slowInput {d m : ℕ} (c : ℤ) (ω : Point d) :
    PhaseGrad d m →L[ℂ] PhaseVec (Fin m) :=
  Complex.I • phaseContractCLM (slowFreq c ω)

private theorem slowInput_apply {d m : ℕ} (c : ℤ) (ω : Point d) (z : PhaseGrad d m) :
    slowInput c ω z = Complex.I • phaseContract (slowFreq c ω) z := by
  simp only [slowInput, smul_apply, phaseContractCLM_apply]

private def currentEnergy {d m : ℕ} (k : PhaseMode d) (H : Tensor d m)
    (J J' : Point d → Vec (Fin d × Fin m)) (ω : Point d) : ℝ :=
  ∑' c : ℤ, ‖phaseFreq (c • k)‖ *
    (inner ℂ (slowInput c ω (phaseSlice J' (c • k)))
      (ContinuousLinearMap.inverse (symbol (tensorMap H) (direction k) (slowFreq c ω))
        (slowInput c ω (phaseSlice J (c • k))))).re

private theorem fixedGradientCone {D m : ℕ} {ell M₀ : ℝ}
    (h1 : RegBallSlopeNeumann.Stmt) (h2 : RegRationalLimit.Stmt)
    (h3 : RegShiftedTensor.Stmt) (h4 : RegKernelExpansion.Stmt)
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
    (hU : ∀ n, ‖n‖ = 1 → Tendsto (fun R : ℕ => ballGradient L R n x) atTop (𝓝 (U₀ n))) :
    let V (n : Point (D + 1)) := (inner ℂ y (U₀ n)).re
    ∃ (L' : Point D →L[ℝ] ℝ) (C : ℝ), ∀ θ r, ‖θ‖ = 1 → 0 < r → r ≤ 1 / 2 →
      ‖V (capPoint (direction k) (e k) (r • θ)) -
        (V (direction k) + r * (L' θ + currentEnergy k H J J' (e k θ)))‖ ≤ C * r ^ 2 := by
  have hν := Series.norm_direction hk
  have hEll : 0 < ell / 2 := by have := he.1; positivity
  have hM₀ := (ContinuousLinearMap.opNorm_nonneg L).trans hacc.1
  obtain ⟨M', T, hT, hTrep, hH, hTH⟩ := shiftedFamily h3 hEll hacc hA hrep hcell
  obtain ⟨b, p, q, hb, hpole⟩ := RegBallPole.proof D m (ell / 2) M₀ hD hEll hM₀
  have hAdj := CellAdjointCoefficients.proof (D + 1) m ell A
  obtain ⟨hxlim, hxB⟩ := currentLimit h2 hD hA he hrep hk hg hJ hx
  obtain ⟨hylim, hyB⟩ := currentLimit h2 hD (hAdj.2.1 hA) (hAdj.1 he)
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
  obtain ⟨p', q', δ, hF, hF0, hFC⟩ :=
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
  have hSlopes (i : ℕ) (hi : ‖lattice k‖ ≤ (2 : ℝ) ^ (i + 1)) :=
    h1 D m (2 ^ (i + 1)) (ell / 2) M₀ L k (fun c => T (2 ^ (i + 1)) (c • k))
      x y hD hEll hacc hk (by simpa using hi)
      (fun c hc => hTrep _ _ (Finset.mem_filter.mp hc).2.2)
  classical
  let a : ℕ → Point (D + 1) →L[ℝ] ℂ :=
    fun i => if hi : ‖lattice k‖ ≤ (2 : ℝ) ^ (i + 1) then (hSlopes i hi).choose else 0
  let a' : ℕ → Point D →L[ℝ] ℝ :=
    fun i => Complex.reCLM.comp ((a i).comp (e k).toContinuousLinearMap)
  have hSl (θ : Point D) (hθ : ‖θ‖ = 1) : ∀ᶠ i : ℕ in atTop,
      Tendsto (fun r : ℝ => r⁻¹ • (F i (capPoint (direction k) (e k) (r • θ)) - F i (direction k)))
        (𝓝[>] 0) (𝓝 (a' i θ + S i θ)) := by
    filter_upwards [((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).comp
      (tendsto_add_atTop_nat 1)).eventually_ge_atTop ‖lattice k‖] with i hi
    change ‖lattice k‖ ≤ (2 : ℝ) ^ (i + 1) at hi
    have hw := ((e k).norm_map θ).trans hθ
    have h := (Complex.continuous_re.tendsto _).comp
      ((hSlopes i hi).choose_spec (e k θ) hw (he' k θ))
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
    simpa only [a', a, dite_eq_left hi, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      Complex.reCLM_apply, S, slowInput_apply, Complex.add_re, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using h.congr' heq
  exact ofDyadicPairings h4 hD hb he' hF hF0 hFC hFU hk hS hSl

/-- The first-order cone estimate for the boundary potential pairing. -/
public theorem RegConeNeumann.of_inputs (h1 : RegBallSlopeNeumann.Stmt)
    (h2 : RegRationalLimit.Stmt) (h3 : RegShiftedTensor.Stmt) (h4 : RegKernelExpansion.Stmt) :
    RegConeNeumann.Stmt := by
  intro D m ell A χ χstar H k g g' J J' hD he hA hcell hk hg hg' hJ hJ'
  have hd : 2 ≤ D + 1 := by omega
  have hν := Series.norm_direction hk
  obtain ⟨e, P, he', hP⟩ := frames D
  obtain ⟨M₀, L, hacc, hrep⟩ := coefficientOperator hA he
  obtain ⟨z, hz, hzs, hX⟩ := tangentInputs hg
  obtain ⟨z', hz', _, _⟩ := tangentInputs hg'
  let X (n : Point (D + 1)) := ∑ a, tangentCoeff a n • z a
  let Y : Point (D + 1) →L[ℝ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m) :=
    ∑ a, (tangentCoeff a).smulRight (z' a)
  have hY (n : Point (D + 1)) (j : PhaseMode (D + 1)) : Y n j = tangentArray n g' j := by
    simpa [Y, sum_apply] using hz' n j
  let x := X (direction k)
  let y := Y (direction k)
  have hxs (s : ℕ) : ModeSobolev s x := hX _ _
  choose B hB0 hB using Decay.exists_coefficientBound hA
  let M : ℕ → ℝ := fun s => max (B s) (max (phaseNorm s (⇑x)) (∑ a, phaseNorm s (⇑(z a))))
  have hMB (s : ℕ) : CoefficientBound s (M s) A := fun j hj z hz i l α β =>
    (hB s j hj z hz i l α β).trans (le_max_left _ _)
  have hM (s : ℕ) : 0 ≤ M s := (hB0 s).trans (le_max_left _ _)
  obtain ⟨C', hout⟩ := (RegOutputs.of_inputs RegBallPole.proof RegBallCauchy.proof
    RegBallBound.proof RegSeries.proof) D m ell M hD he.1
  have hOut (a : TangentIndex (D + 1)) :
      ∃ C K₀ B T, SphereSeries C e K₀ B T ∧
        ∀ n, ‖n‖ = 1 → Tendsto (fun R : ℕ => ballGradient L R n (z a)) atTop (𝓝 (T n)) := by
    refine ⟨C', (hout A L e hA he hMB hrep he').2 (z a) (fun s => ⟨hzs a s, ?_⟩)⟩
    have hsum : phaseNorm s (⇑(z a)) ≤ ∑ j, phaseNorm s (⇑(z j)) :=
      Finset.single_le_sum (f := fun j => phaseNorm s (⇑(z j)))
        (fun _ _ => by unfold phaseNorm; positivity) (Finset.mem_univ a)
    exact hsum.trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨U, B', hB', hU', hUb⟩ := combineNeumannOutputs h4 hD he' hk z hOut
  let U₀ (n : Point (D + 1)) := U n (direction k)
  have hU (n : Point (D + 1)) (hn : ‖n‖ = 1) :
      Tendsto (fun R : ℕ => ballGradient L R n x) atTop (𝓝 (U₀ n)) := hU' n hn (direction k)
  let V : Point (D + 1) → ℝ := fun n => (inner ℂ y (U₀ n)).re
  let E := currentEnergy k H J J'
  obtain ⟨L', C, hCone⟩ := fixedGradientCone h1 h2 h3 h4 hD he hA hcell he' hk hacc hrep
    hg hg' hJ hJ' (hz (direction k)) (hY (direction k)) hxs hU
  obtain ⟨Lvar, Cvar, hVar⟩ := normalVariation hν (e k) Y U hB' hUb
  refine ⟨V (direction k), L'.comp (P k) + Lvar, Cvar + C, ?_⟩
  intro ω r v hw ho hr hr' hn hv
  have hp := hP k hk ω ho
  have hPunit : ‖P k ω‖ = 1 := by
    calc
      _ = ‖e k (P k ω)‖ := ((e k).norm_map _).symm
      _ = 1 := by rw [hp, hw]
  have hcap := capPoint_eq_nearPoint (k := k) (e k) hPunit hr.le
  rw [hp] at hcap
  let n := nearPoint (direction k) ω r
  have hpair : (inner ℂ (Y n) (U n n)).re =
      average (fun θ => inner ℝ (liftTangentDatum n g' θ) (v (θ, 0))) :=
    neumannPair hd he hA hrep hn hg hg' hv (hz n) (hY n) (hU' n hn.1 n)
  have h := hCone (P k ω) r hPunit hr hr'
  rw [hcap, hp] at h
  have hvar := hVar (P k ω) r hPunit hr hr'
  simp only [hcap, hp] at hvar
  change ‖(inner ℂ (Y n) (U n n)).re - V n - r * Lvar ω‖ ≤ Cvar * r ^ 2 at hvar
  have hsum := (norm_add_le
    ((inner ℂ (Y n) (U n n)).re - V n - r * Lvar ω)
    (V n - (V (direction k) + r * (L' (P k ω) + E ω)))).trans (add_le_add hvar h)
  have heq :
      ((inner ℂ (Y n) (U n n)).re - V n - r * Lvar ω) +
        (V n - (V (direction k) + r * (L' (P k ω) + E ω))) =
      (inner ℂ (Y n) (U n n)).re -
        (V (direction k) + r * ((L'.comp (P k) + Lvar) ω + E ω)) := by
    simp only [add_apply, ContinuousLinearMap.comp_apply]
    ring
  rw [heq, hpair, ← add_mul] at hsum
  simpa only [Real.norm_eq_abs, E, currentEnergy, slowInput_apply, n] using hsum

end BoundaryLayers
