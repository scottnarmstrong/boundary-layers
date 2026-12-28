/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Main.Cones
public import BoundaryLayers.Statements.Regularity.Cones
import BoundaryLayers.Proofs.Regularity.ConePairing.Continuity
import BoundaryLayers.Proofs.Regularity.RationalLimit.Main
import BoundaryLayers.Proofs.Regularity.SlowSolution.Main
import BoundaryLayers.Proofs.Regularity.Symbol.Tensor
import BoundaryLayers.Proofs.Regularity.KernelExpansion.Main
import all BoundaryLayers.Proofs.Regularity.ConeSum.Dirichlet
public import BoundaryLayers.Statements.Regularity.Tail
import BoundaryLayers.Proofs.Regularity.ConeSum.Pairings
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

public import BoundaryLayers.Proofs.Regularity.ConeGreen.FiniteSlope
import BoundaryLayers.Proofs.Regularity.ConeGreen.ExactForm
import BoundaryLayers.Proofs.Regularity.ConeGreen.Assembly
import BoundaryLayers.Proofs.Regularity.ConeSeries.Main
import BoundaryLayers.Proofs.Regularity.Theorems

/-! Transfer of the identified finite Green slopes to the continuous Dirichlet pairing. -/

noncomputable section

open Filter Topology

namespace BoundaryLayers

open ConeSum

namespace ConeGreen

open Ball MeasureTheory Set

/-- The dyadic Green convergence statement with the finite states specified by their boundary,
evolution, gradient and flux identities. -/
public def DirichletGreenConvergence : Prop :=
  ∀ {D m : ℕ} {ell : ℝ} {A : Coeff (D + 1) m} {f f' : Field (D + 1) m}
    {v v' : LiftFunction (D + 1) m} {k : PhaseMode (D + 1)}
    {L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m)}
    {x y : PhaseSeq (D + 1) (PhaseVec (Fin m))},
    SmoothCoefficients A → Elliptic ell A → PhaseKernelRep A 1 0 L →
    (∀ g, (ell / 2) * ‖g‖ ^ 2 ≤ (inner ℂ g (L g)).re) → PrimitiveVector k →
    TorusSmooth f → TorusSmooth f' →
    DirichletLift A (direction k) f v → DirichletLift (adjoint A) (direction k) f' v' →
    (∀ j, x j = phaseSlice f j) → (∀ j, y j = phaseSlice f' j) →
    ∀ (ω : Point (D + 1)), ‖ω‖ = 1 → inner ℝ (direction k) ω = 0 →
    ∀ (z w : ∀ i : ℕ, let U := ModeArray (nonzeroModes (D + 1) (2 ^ (i + 1))) (PhaseVec (Fin m)); ℝ → U × U),
      (∀ᶠ i : ℕ in atTop, FiniteDirichletState L k x (z i) ∧
        FiniteDirichletState (ContinuousLinearMap.adjoint L) k y (w i)) →
      Tendsto (fun i : ℕ => (-∫ t in Ioi (0 : ℝ), mixedIntegrand
        (ballOps L (2 ^ (i + 1)) (nonzeroModes (D + 1) (2 ^ (i + 1))) (direction k))
        (ballOps (ContinuousLinearMap.adjoint L) (2 ^ (i + 1))
          (nonzeroModes (D + 1) (2 ^ (i + 1))) (direction k)) (normalArray ω) (z i t) (w i t)).re)
        atTop (𝓝 (layerGreen A (direction k) ω v v'))

/-- Assembly of the full Dirichlet expansion from convergence of its Galerkin Green forms. -/
public theorem assemble_dirichlet (hGreen : DirichletGreenConvergence) : ConeFormula.Dirichlet.Stmt := by
  have hLayer := RegRationalLayer.proof
  intro D m ell A χ χstar H f f' hD he hA hcell hf hf'
  have hd : 2 ≤ D + 1 := by omega
  obtain ⟨e, P, he', hP⟩ := frames D
  obtain ⟨M₀, L, hacc, hrep⟩ := coefficientOperator hA he
  have hEll : 0 < ell / 2 := by have := he.1; positivity
  have hM₀ := (ContinuousLinearMap.opNorm_nonneg L).trans hacc.1
  obtain ⟨x, hx, hxs⟩ := smoothArray hf
  obtain ⟨y, hy, _⟩ := smoothArray hf'
  choose B hB0 hB using Decay.exists_coefficientBound hA
  let M : ℕ → ℝ := fun s => max (B s) (phaseNorm s (⇑x))
  have hMB (s : ℕ) : CoefficientBound s (M s) A := fun j hj z hz i l α β =>
    (hB s j hj z hz i l α β).trans (le_max_left _ _)
  have hM (s : ℕ) : 0 ≤ M s := (hB0 s).trans (le_max_left _ _)
  obtain ⟨_, hout⟩ := (RegOutputs.of_inputs RegBallPole.proof RegBallCauchy.proof
    RegBallBound.proof RegSeries.proof) D m ell M hD he.1
  obtain ⟨_, _, U, hSeries, hU⟩ := (hout A L e hA he hMB hrep he').1 x
    (fun s => ⟨hxs s, le_max_right _ _⟩)
  let F : ℕ → Point (D + 1) → ℝ :=
    fun i n => (inner ℂ y (ballFlux L (2 ^ (i + 1)) (‖n‖⁻¹ • n) x)).re
  let V : Point (D + 1) → ℝ := fun n => (inner ℂ y (U n)).re
  have hcont : ContinuousOn V (Metric.sphere 0 1) :=
    Complex.continuous_re.comp_continuousOn (continuousOn_const.inner (ConePairing.sphereContinuous he' hSeries))
  refine ⟨V, hcont, ?_, ?_⟩
  · intro n v hn hv
    exact dirichletPair hd he hA hrep hn hf hf' hv hx hy (hU n hn.1)
  intro k hk
  have hν := Series.norm_direction hk
  obtain ⟨φ, hφ, _⟩ := (hLayer D m ell A k hD he hA hk).1 f hf
  have hAdj := CellAdjointCoefficients.proof (D + 1) m ell A
  obtain ⟨φ', hφ', _⟩ := (hLayer D m ell (adjoint A) k hD
    (hAdj.1 he) (hAdj.2.1 hA) hk).1 f' hf'
  obtain ⟨M', T, hT, hTrep, hH, hTH⟩ := shiftedFamily RegShiftedTensor.proof hEll hacc hA hrep hcell
  obtain ⟨b, p, q, hb, hpole⟩ := RegBallPole.proof D m (ell / 2) M₀ hD hEll hM₀
  obtain ⟨hxlim, hxB⟩ := tail_limit hA he hrep hk hD RegRationalLimit.proof hf hφ hx
  obtain ⟨hylim, hyB⟩ := tail_limit (hAdj.2.1 hA) (hAdj.1 he)
    (adjointOperator hrep) hk hD RegRationalLimit.proof hf' hφ' hy
  have hFU (n : Point (D + 1)) (hn : ‖n‖ = 1) :
      Tendsto (fun i => F i n) atTop (𝓝 (V n)) := by
    have h : Tendsto (fun R : ℕ => (inner ℂ y (ballFlux L R n x)).re) atTop (𝓝 (V n)) :=
      (Complex.continuous_re.tendsto _).comp ((tendsto_const_nhds (x := y)).inner (hU n hn))
    simp only [F, hn, inv_one, one_smul]
    exact h.comp ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℕ))).comp (tendsto_add_atTop_nat 1))
  obtain ⟨p', q', δ, hF, hF0, hFC⟩ :=
    fixedPairing (fun R n => ballFlux L R n) x y (fun R hR => (hpole L e R hacc he' hR).1) (by
      obtain ⟨r, hr⟩ := RegBallBound.proof (D + 1) 0
      obtain ⟨C, _, hC⟩ := hr m ell (M r) he.1 (hM r)
      refine ⟨C * phaseNorm 1 (⇑x), fun n hn => ?_⟩
      rw [RegOutputsAux.norm_eq_phaseNorm]
      exact (hC A L hA he (hMB r) hrep n 2 hn).1 x (hxs 1)) (by
      intro N
      obtain ⟨r, s, hr⟩ := RegBallCauchy.proof (D + 1) 0 N
      obtain ⟨C, _, hC⟩ := hr m ell (M r) he.1 (hM r)
      refine ⟨C * phaseNorm s (⇑x), fun n R R' hn hR hRR' => ?_⟩
      rw [RegOutputsAux.norm_eq_phaseNorm, mul_right_comm]
      exact (hC A L hA he (hMB r) hrep n R R' hn hR hRR').1 x (hxs s))
  let S (i : ℕ) (θ : Point D) :=
    ∑ c ∈ slowIndices (2 ^ (i + 1)) k, ‖phaseFreq (c • k)‖ *
      (inner ℂ (ballTail (ContinuousLinearMap.adjoint L) (2 ^ (i + 1)) (direction k) y (c • k))
        (symbol (T (2 ^ (i + 1)) (c • k)) (direction k) (slowFreq c (e k θ))
          (ballTail L (2 ^ (i + 1)) (direction k) x (c • k)))).re
  let E (ω : Point (D + 1)) :=
    ∑' c : ℤ, ‖phaseFreq (c • k)‖ *
      (inner ℂ (phaseSlice φ' (c • k))
        (symbol (tensorMap H) (direction k) (slowFreq c ω) (phaseSlice φ (c • k)))).re
  obtain ⟨μ, hμ, hsym⟩ := RegSymbol.proof (D + 1) m (ell / 2) M' hEll
  have hS (θ : Point D) (hθ : ‖θ‖ = 1) :
      Tendsto (fun i => S i θ) atTop (𝓝 (E (e k θ))) := by
    have hw : ‖e k θ‖ = 1 := (e k).norm_map θ |>.trans hθ
    have hξ {c : ℤ} (hc : c ≠ 0) : ‖slowFreq c (e k θ)‖ = 1 := norm_slowFreq hc hw
    have hO (c : ℤ) : inner ℝ (direction k) (slowFreq c (e k θ)) = 0 := by
      simp [slowFreq, real_inner_smul_right, he' k θ]
    obtain ⟨a, ha⟩ := hxB 3
    obtain ⟨a', ha'⟩ := hyB 0
    have hLimit := energySumLimit k
      (fun R c => ballTail L R (direction k) x (c • k))
      (fun R c => ballTail (ContinuousLinearMap.adjoint L) R (direction k) y (c • k))
      (fun c => phaseSlice φ (c • k)) (fun c => phaseSlice φ' (c • k))
      (fun R c => symbol (T R (c • k)) (direction k) (slowFreq c (e k θ)))
      (fun c => symbol (tensorMap H) (direction k) (slowFreq c (e k θ)))
      (fun c _ => hxlim (c • k)) (fun c _ => hylim (c • k))
      (fun c hc => ((hsym _ _ _ hH hν (hξ hc) (hO c)).2.2.2.2.2
        (fun R => T R (c • k)) (fun R => hT R (c • k)) (hTH (c • k))).1)
      (le_max_right a 0) (le_max_right a' 0) (inv_nonneg.mpr hμ.le) (by
        intro R c hc
        have hc' := (Finset.mem_filter.mp hc).2.1
        refine ⟨?_, ?_, (hsym _ _ _ (hT R (c • k)) hν (hξ hc') (hO c)).2.2.1⟩
        · calc
            _ ≤ a * ((1 + ‖lattice (c • k)‖) ^ 3)⁻¹ := ha R _
            _ ≤ max a 0 * ((1 + |(c : ℝ)|) ^ 3)⁻¹ := by
              rw [norm_lattice_smul_int]
              gcongr
              · exact le_max_left _ _
              · exact le_mul_of_one_le_right (abs_nonneg _) (Ball.lattice_norm_ge hk.1)
        · simpa using (ha' R (c • k)).trans (by simp : a' * ((1 + ‖lattice (c • k)‖) ^ (0 : ℕ))⁻¹ ≤ max a' 0))
    exact hLimit.comp ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℕ))).comp
      (tendsto_add_atTop_nat 1))
  have hSlopes (i : ℕ) (hi : ‖lattice k‖ ≤ (2 : ℝ) ^ (i + 1)) :=
    RegBallSlopeDirichlet.proof D m (2 ^ (i + 1)) (ell / 2) M₀ L k (fun c => T (2 ^ (i + 1)) (c • k))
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
        ((r⁻¹ : ℂ) * (inner ℂ y (ballFlux L (2 ^ (i + 1)) (nearPoint (direction k) (e k θ) r) x) -
          inner ℂ y (ballFlux L (2 ^ (i + 1)) (direction k) x))).re =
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
    simpa [a', a, hi, S, Complex.mul_re] using h.congr' heq
  have hHeight : ∀ᶠ i : ℕ in atTop, ‖lattice k‖ ≤ (2 : ℝ) ^ (i + 1) :=
    ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).comp
      (tendsto_add_atTop_nat 1)).eventually_ge_atTop _
  have hFinite (i : ℕ) (hi : ‖lattice k‖ ≤ (2 : ℝ) ^ (i + 1)) :=
    finite_dirichlet_slope (R := 2 ^ (i + 1)) x y RegSlowBlock.proof hD hEll hacc hk
      (by simpa using hi) (fun c hc => hTrep _ _ (Finset.mem_filter.mp hc).2.2)
  let z (i : ℕ) := if hi : ‖lattice k‖ ≤ (2 : ℝ) ^ (i + 1) then (hFinite i hi).choose else 0
  let w (i : ℕ) := if hi : ‖lattice k‖ ≤ (2 : ℝ) ^ (i + 1) then (hFinite i hi).choose_spec.choose else 0
  have hStates : ∀ᶠ i : ℕ in atTop, FiniteDirichletState L k x (z i) ∧
      FiniteDirichletState (ContinuousLinearMap.adjoint L) k y (w i) := by
    filter_upwards [hHeight] with i hi
    simpa only [z, w, dite_eq_left hi] using
      And.intro (hFinite i hi).choose_spec.choose_spec.1 (hFinite i hi).choose_spec.choose_spec.2.1
  obtain ⟨G, hG⟩ := dirichlet_linear_form hA he hk.1 hφ hφ'
  obtain ⟨_, v, hv, _⟩ := (show LayerLimit A (direction k) f φ from hφ)
  obtain ⟨_, v', hv', _⟩ := (show LayerLimit (adjoint A) (direction k) f' φ' from hφ')
  have haG (θ : Point D) (hθ : ‖θ‖ = 1) :
      Tendsto (fun i => a' i θ) atTop (𝓝 (G (e k θ))) := by
    have hw := ((e k).norm_map θ).trans hθ
    have ha₀ := hGreen hA he hrep hacc.2 hk hf hf' hv hv' hx hy (e k θ) hw (he' k θ) z w hStates
    rw [← hG v v' hv hv' (e k θ)] at ha₀
    refine ha₀.congr' ?_
    filter_upwards [hHeight] with i hi
    have ha₁ := (hSlopes i hi).choose_spec (e k θ) hw (he' k θ)
    have ha₂ := (hFinite i hi).choose_spec.choose_spec.2.2 (e k θ) hw (he' k θ)
    have heq := add_right_cancel (tendsto_nhds_unique ha₁ (by simpa only [Complex.ofReal_inv] using ha₂))
    simp only [a', a, dite_eq_left hi, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
    rw [heq]
    simp only [z, w, dite_eq_left hi, Complex.reCLM_apply]
  obtain ⟨L', C, hCone⟩ := ofDyadicPairings RegKernelExpansion.proof hD hb he' hF hF0 hFC hFU hk hS hSl
  obtain ⟨c, _, hcH, _⟩ := hcell.2.2.2.2.2.2.2.2
  refine ⟨φ, φ', hφ, hφ', E, G, C, hG, ?_⟩
  intro ω hw ho
  have hEnergy := (RegSlowSolution.proof (D + 1) m c H k ω hcH hk hw ho).1 φ φ' hφ.1 hφ'.1
  refine ⟨hEnergy, ConeSeries.valueTerm_hasSum hD he hA hcell hf hf' hk hφ hφ' hw ho hEnergy, ?_⟩
  intro r hr hr'
  have hp := hP k hk ω ho
  have hPunit : ‖P k ω‖ = 1 := by
    calc
      _ = ‖e k (P k ω)‖ := ((e k).norm_map _).symm
      _ = 1 := by rw [hp, hw]
  have hlimit := dyadic_slope hD hb he' hF hFC hFU hk hPunit
    (haG (P k ω) hPunit) (hS (P k ω) hPunit) (hSl (P k ω) hPunit)
  have h0 : capPoint (direction k) (e k) (0 : Point D) = direction k := by simp [capPoint]
  have hrem := remainder_of_identified_slope (u := fun s : ℝ => V (capPoint (direction k) (e k) (s • P k ω)))
      (a := L' (P k ω) + E (e k (P k ω))) (b := G (e k (P k ω)) + E (e k (P k ω))) (C := C)
    (fun r hr hs => by simpa only [zero_smul, h0] using hCone (P k ω) r hPunit hr hs)
    (by simpa only [zero_smul, h0] using hlimit) r hr hr'
  have hcap := capPoint_eq_nearPoint (k := k) (e k) hPunit hr.le
  rw [hp] at hcap
  rw [zero_smul, h0, hcap, hp] at hrem
  simpa only [Real.norm_eq_abs] using hrem

end ConeGreen
end BoundaryLayers
