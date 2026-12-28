/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Main.Cones
import BoundaryLayers.Proofs.Regularity.ConeGreenNeumann.FixedSlope
import BoundaryLayers.Proofs.Regularity.ConeGreenNeumann.LinearLimit
import BoundaryLayers.Proofs.Regularity.ConeGreenNeumann.VariationSlope
import BoundaryLayers.Proofs.Regularity.ConeGreen.ExactForm
import BoundaryLayers.Proofs.Regularity.ConeGreen.Assembly
import BoundaryLayers.Proofs.Regularity.ConeSeries.Main
import BoundaryLayers.Proofs.Regularity.Theorems

public import BoundaryLayers.Statements.Regularity.Cones
import BoundaryLayers.Proofs.Regularity.ConePairing.Continuity
import BoundaryLayers.Proofs.Regularity.RationalLimit.Main
import BoundaryLayers.Proofs.Regularity.SlowSolution.Main
import BoundaryLayers.Proofs.Regularity.Symbol.Tensor
import BoundaryLayers.Proofs.Regularity.KernelExpansion.Main
import all BoundaryLayers.Proofs.Regularity.ConeSum.Neumann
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

/-! The cone formula for the Neumann pairing. -/

noncomputable section

open Filter Topology

namespace BoundaryLayers

open ConeSum ConeGreen ConeGreenNeumann

private theorem identified_pair_slope {D m : ℕ} {ell M₀ : ℝ} (hD : 1 ≤ D)
    {A : Coeff (D + 1) m} (he : Elliptic ell A) (hA : SmoothCoefficients A)
    {χ χstar : Corrector (D + 1) m} {H : Tensor (D + 1) m} (hcell : HasCells A χ χstar H)
    {e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)} (he' : IsFrame e)
    {k : PhaseMode (D + 1)} (hk : PrimitiveVector k)
    {L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m)}
    (hacc : PhaseAccretive (ell / 2) M₀ L) (hrep : PhaseKernelRep A 1 0 L)
    {g g' : Fin (D + 1) → Fin (D + 1) → Field (D + 1) m}
    (hg : ∀ i j, TorusSmooth (g i j)) (hg' : ∀ i j, TorusSmooth (g' i j))
    {J J' : Point (D + 1) → Vec (Fin (D + 1) × Fin m)}
    (hJ : LayerCurrent A (direction k) g J) (hJ' : LayerCurrent (adjoint A) (direction k) g' J')
    (X Y : Point (D + 1) →L[ℝ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m))
    (hXspec : ∀ n j, X n j = tangentArray n g j) (hY : ∀ n j, Y n j = tangentArray n g' j)
    (hxs : ∀ s : ℕ, ModeSobolev s (X (direction k)))
    (U : Point (D + 1) → Point (D + 1) →L[ℝ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m))
    (hU' : ∀ n, ‖n‖ = 1 → ∀ w, Tendsto (fun R => ballGradient L R n (X w)) atTop (𝓝 (U n w)))
    {B' : ℝ} (hUb : ∀ θ r, ‖θ‖ = 1 → 0 < r → r ≤ 1 / 2 →
      ‖U (capPoint (direction k) (e k) (r • θ)) - U (direction k)‖ ≤ B' * r)
    {h : Point (D + 1) → ℝ} (hEq : ∀ n, ‖n‖ = 1 → (inner ℂ (Y n) (U n n)).re = h n)
    {Lex : Point (D + 1) →L[ℝ] ℝ}
    (hLex : ∀ v v', NeumannLift A (direction k) (liftTangentDatum (direction k) g) v →
      NeumannLift (adjoint A) (direction k) (liftTangentDatum (direction k) g') v' →
      ∀ w, Lex w = average (fun θ => inner ℝ (liftTangentDatum w g' θ) (v (θ, 0))) +
        average (fun θ => inner ℝ (v' (θ, 0)) (liftTangentDatum w g θ)) - layerGreen A (direction k) w v v')
    {ω : Point (D + 1)} (hw : ‖ω‖ = 1) (ho : inner ℝ (direction k) ω = 0)
    {θ : Point D} (hPunit : ‖θ‖ = 1) (hp : e k θ = ω) :
    Tendsto (fun r : ℝ => r⁻¹ • (h (nearPoint (direction k) ω r) - h (direction k)))
      (𝓝[>] 0) (𝓝 (Lex ω + currentEnergy k H J J' ω)) := by
  classical
  let x := X (direction k)
  let y := Y (direction k)
  let V := fun n => (inner ℂ y (U n (direction k))).re
  let E := currentEnergy k H J J'
  have hν := Series.norm_direction hk
  have hAdj := CellAdjointCoefficients.proof (D + 1) m ell A
  have hU (n : Point (D + 1)) (hn : ‖n‖ = 1) := hU' n hn (direction k)
  have hcenter : V (direction k) = h (direction k) := hEq _ hν
  have hJbase := hJ
  have hJbase' := hJ'
  obtain ⟨_, v, hv, _⟩ := hJbase
  obtain ⟨_, v', hv', _⟩ := hJbase'
  have hell : 0 < ell / 2 := by have := he.1; positivity
  have hF (R : ℕ) := exists_fastFamily (R := R) (x := x) hacc hell hk.1
  have hF' (R : ℕ) :=
    exists_fastFamily (R := R) (x := y) (BallSlope.accretive_adjoint L hacc) hell hk.1
  let N := fun R => (hF R).choose
  let N' := fun R => (hF' R).choose
  have hN (R : ℕ) : (N R).Valid k L x := (hF R).choose_spec
  have hN' (R : ℕ) : (N' R).Valid k (ContinuousLinearMap.adjoint L) y := (hF' R).choose_spec
  let n := nearPoint (direction k) ω
  have hcap (r : ℝ) (hr : 0 ≤ r) : capPoint (direction k) (e k) (r • θ) = n r := by
    simpa only [hp, n] using capPoint_eq_nearPoint (k := k) (e k) hPunit hr
  have hnorm (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1 / 2) : ‖n r‖ = 1 := by
    rw [← hcap r hr]
    apply Series.norm_capPoint hν (he' k)
    rw [norm_smul, Real.norm_of_nonneg hr, hPunit, mul_one]
    linarith
  let aV := (inner ℂ (Y (direction k)) (U (direction k) ω)).re +
    (inner ℂ (Y ω) (U (direction k) (direction k))).re
  have hVarR : Tendsto (fun R : ℕ =>
      (inner ℂ y (ballGradient L R (direction k) (X ω))).re +
      (inner ℂ (Y ω) (ballGradient L R (direction k) x)).re) atTop (𝓝 aV) := by
    exact ((Complex.continuous_re.tendsto _).comp
      (tendsto_const_nhds.inner (hU' (direction k) hν ω))).add
      ((Complex.continuous_re.tendsto _).comp
        (tendsto_const_nhds.inner (hU' (direction k) hν (direction k))))
  have hLin := finite_linear_with_variation_limit hell hacc hA (hAdj.2.1 hA) he (hAdj.1 he)
    hrep (adjointOperator hrep) hk.1 hg hg' hv hv' X Y hXspec hY hN hN' hw ho
  rw [← hLex v v' hv hv' ω] at hLin
  have hFixCoeff : Tendsto (fun R => (fastLinear (k := k) (L := L) (x := x) (y := y)
      (N R) (N' R) ω).re) atTop (𝓝 (Lex ω - aV)) := by
    exact (hLin.sub hVarR).congr (fun R => add_sub_cancel_right _ _)
  have hfix := fixedGradient_slope hD he hA hcell he' hk hacc hrep hg hg' hJ hJ'
    (hXspec (direction k)) (hY (direction k)) hxs hU hN hN' hPunit
    (by simpa only [hp] using hFixCoeff)
  have hEnergyEq : (∑' c, (fluxTerm H k J J' (e k θ) c).re) = E ω := by
    simp only [hp, E, fluxTerm, traceMode, fluxMode, currentEnergy, slowInput_apply, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hEnergyEq] at hfix
  have hright : Tendsto (fun r : ℝ => r⁻¹ • (V (n r) - V (direction k)))
      (𝓝[>] 0) (𝓝 (Lex ω - aV + E ω)) := by
    refine hfix.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with r hr
    rw [hcap r hr.le]
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 / 2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  have hUop : Tendsto (fun r : ℝ => U (n r)) (𝓝[>] 0) (𝓝 (U (direction k))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (g := fun r : ℝ => B' * r) (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)), hsmall] with r hr hr'
      simpa only [hcap r hr.le] using hUb θ r hPunit hr hr'.le
    · simpa only [mul_zero, id_eq] using
        (tendsto_id'.mpr (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).const_mul B'
  have hvright : Tendsto (fun r : ℝ => r⁻¹ • (h (n r) - V (n r))) (𝓝[>] 0) (𝓝 aV) := by
    refine (variation_slope Y U (ν := direction k) (w := ω) hUop).congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)), hsmall] with r hr hr'
    change r⁻¹ • ((inner ℂ (Y (n r)) (U (n r) (n r))).re - V (n r)) = _
    rw [hEq _ (hnorm r hr.le hr'.le)]
  change Tendsto (fun r : ℝ => r⁻¹ • (h (n r) - h (direction k)))
    (𝓝[>] 0) (𝓝 (Lex ω + E ω))
  have hsum := hright.add hvright
  rw [show Lex ω - aV + E ω + aV = Lex ω + E ω by ring] at hsum
  refine hsum.congr fun r => ?_
  rw [← smul_add, ← hcenter]
  congr 1
  ring

/-- The cone formula for the continuous Neumann pairing. -/
public theorem ConeFormula.Neumann.main : ConeFormula.Neumann.Stmt := by
  intro D m ell A χ χstar H g g' hD he hA hcell hg hg'
  have hd : 2 ≤ D + 1 := by omega
  obtain ⟨e, P, he', hP⟩ := frames D
  obtain ⟨M₀, L, hacc, hrep⟩ := coefficientOperator hA he
  obtain ⟨z, hz, hzs, hX⟩ := tangentInputs hg
  obtain ⟨z', hz', _, _⟩ := tangentInputs hg'
  let X : Point (D + 1) →L[ℝ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m) :=
    ∑ a, (tangentCoeff a).smulRight (z a)
  have hXspec (n : Point (D + 1)) (j : PhaseMode (D + 1)) : X n j = tangentArray n g j := by
    simpa [X, sum_apply] using hz n j
  let Y : Point (D + 1) →L[ℝ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m) :=
    ∑ a, (tangentCoeff a).smulRight (z' a)
  have hY (n : Point (D + 1)) (j : PhaseMode (D + 1)) : Y n j = tangentArray n g' j := by
    simpa [Y, sum_apply] using hz' n j
  choose B _ hB using Decay.exists_coefficientBound hA
  let M : ℕ → ℝ := fun s => max (B s) (∑ a, phaseNorm s (⇑(z a)))
  have hMB (s : ℕ) : CoefficientBound s (M s) A := fun j hj z hz i l α β =>
    (hB s j hj z hz i l α β).trans (le_max_left _ _)
  obtain ⟨C', hout⟩ := (RegOutputs.of_inputs RegBallPole.proof RegBallCauchy.proof
    RegBallBound.proof RegSeries.proof) D m ell M hD he.1
  have hOut (a : TangentIndex (D + 1)) :
      ∃ C K₀ B T, SphereSeries C e K₀ B T ∧
        ∀ n, ‖n‖ = 1 → Tendsto (fun R : ℕ => ballGradient L R n (z a)) atTop (𝓝 (T n)) := by
    refine ⟨C', (hout A L e hA he hMB hrep he').2 (z a) (fun s => ⟨hzs a s, ?_⟩)⟩
    have hsum : phaseNorm s (⇑(z a)) ≤ ∑ j, phaseNorm s (⇑(z j)) :=
      Finset.single_le_sum (f := fun j => phaseNorm s (⇑(z j)))
        (fun _ _ => by unfold phaseNorm; positivity) (Finset.mem_univ a)
    exact hsum.trans (le_max_right _ _)
  classical
  choose Cs Ks Bs Ts hSeries hlim using hOut
  let W (n w : Point (D + 1)) : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) :=
    ∑ a, tangentCoeff a w • Ts a n
  let h (n : Point (D + 1)) : ℝ := (inner ℂ (Y n) (W n n)).re
  have hW (n : Point (D + 1)) (hn : ‖n‖ = 1) (w : Point (D + 1)) :
      Tendsto (fun R : ℕ => ballGradient L R n (X w)) atTop (𝓝 (W n w)) := by
    have hl := tendsto_finsetSum Finset.univ fun a _ =>
      (tendsto_const_nhds (x := tangentCoeff a w)).smul (hlim a n hn)
    simpa [X, W, sum_apply, map_sum, ContinuousLinearMap.map_smul_of_tower] using hl
  have hWc : ContinuousOn (fun n => W n n) (Metric.sphere 0 1) := by
    exact (continuousOn_finsetSum _ fun a _ => (tangentCoeff a).continuous.continuousOn.smul
      (ConePairing.sphereContinuous he' (hSeries a)))
  refine ⟨h, Complex.continuous_re.comp_continuousOn (Y.continuous.continuousOn.inner hWc), ?_, ?_⟩
  · intro n v hn hv
    exact neumannPair hd he hA hrep hn hg hg' hv (hXspec n) (hY n) (hW n hn.1 n)
  intro k hk
  have hν := Series.norm_direction hk
  have hAdj := CellAdjointCoefficients.proof (D + 1) m ell A
  obtain ⟨J, hJ, _⟩ := (RegRationalLayer.proof D m ell A k hD he hA hk).2 g hg
  obtain ⟨J', hJ', _⟩ := (RegRationalLayer.proof D m ell (adjoint A) k hD
    (hAdj.1 he) (hAdj.2.1 hA) hk).2 g' hg'
  let x := X (direction k)
  let y := Y (direction k)
  have hxs (s : ℕ) : ModeSobolev s x := by
    simpa [x, X, sum_apply] using hX (direction k) s
  obtain ⟨U, B', hB', hUraw, hUb⟩ := combineNeumannOutputs RegKernelExpansion.proof hD he' hk z
    (fun a => ⟨Cs a, Ks a, Bs a, Ts a, hSeries a, hlim a⟩)
  have hU' (n : Point (D + 1)) (hn : ‖n‖ = 1) (w : Point (D + 1)) :
      Tendsto (fun R => ballGradient L R n (X w)) atTop (𝓝 (U n w)) := by
    simpa [X, sum_apply] using hUraw n hn w
  let U₀ (n : Point (D + 1)) := U n (direction k)
  have hU (n : Point (D + 1)) (hn : ‖n‖ = 1) :
      Tendsto (fun R : ℕ => ballGradient L R n x) atTop (𝓝 (U₀ n)) := hU' n hn (direction k)
  let V : Point (D + 1) → ℝ := fun n => (inner ℂ y (U₀ n)).re
  let E := currentEnergy k H J J'
  obtain ⟨L', C, hCone⟩ := fixedGradientCone RegBallSlopeNeumann.proof RegRationalLimit.proof
    RegShiftedTensor.proof RegKernelExpansion.proof hD he hA hcell he' hk hacc hrep
    hg hg' hJ hJ' (hXspec (direction k)) (hY (direction k)) hxs hU
  obtain ⟨Lvar, Cvar, hVar⟩ := normalVariation hν (e k) Y U hB' hUb
  have hEq (n : Point (D + 1)) (hn : ‖n‖ = 1) : (inner ℂ (Y n) (U n n)).re = h n := by
    unfold h
    rw [tendsto_nhds_unique (hU' n hn n) (hW n hn n)]
  have hcenter : V (direction k) = h (direction k) := hEq _ hν
  obtain ⟨Lex, hLex⟩ := neumann_linear_form hD hA he hk hg hg' hJ hJ'
  obtain ⟨c, _, hcH, _⟩ := hcell.2.2.2.2.2.2.2.2
  refine ⟨J, J', hJ, hJ', E, Lex, Cvar + C, hLex, ?_⟩
  intro ω hw ho
  have hE : FluxEnergy H k J J' ω (E ω) := by
    simpa only [E, currentEnergy, slowInput_apply] using
      (RegSlowSolution.proof (D + 1) m c H k ω hcH hk hw ho).2.1 J J' hJ.1 hJ'.1
  refine ⟨hE, ConeSeries.fluxTerm_hasSum hD he hA hcell hg hg' hk hJ hJ' hw ho hE, ?_⟩
  have hp := hP k hk ω ho
  have hPunit : ‖P k ω‖ = 1 := by
    calc
      _ = ‖e k (P k ω)‖ := ((e k).norm_map _).symm
      _ = 1 := by rw [hp, hw]
  let n := nearPoint (direction k) ω
  have hslope := identified_pair_slope hD he hA hcell he' hk hacc hrep hg hg' hJ hJ'
    X Y hXspec hY hxs U hU' hUb hEq hLex hw ho hPunit hp
  have hrem (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1 / 2) :
      ‖h (n r) - (h (direction k) + r * ((L'.comp (P k) + Lvar) ω + E ω))‖ ≤ (Cvar + C) * r ^ 2 := by
    have hc := capPoint_eq_nearPoint (k := k) (e k) hPunit hr.le
    rw [hp] at hc
    let n := nearPoint (direction k) ω r
    have hn : ‖n‖ = 1 := by
      change ‖nearPoint (direction k) ω r‖ = 1
      rw [← hc]
      apply Series.norm_capPoint hν (he' k)
      rw [norm_smul, Real.norm_of_nonneg hr.le, hPunit, mul_one]
      linarith
    have h := hCone (P k ω) r hPunit hr hr'
    rw [hc, hp] at h
    have hvar := hVar (P k ω) r hPunit hr hr'
    simp only [hc, hp] at hvar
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
    rw [heq, hEq n hn, hcenter, ← add_mul] at hsum
    exact hsum
  have hz : n 0 = direction k := BallSlope.nearPoint_zero _ _
  have hrm := remainder_of_identified_slope (u := fun r => h (n r))
    (by simpa only [hz] using hrem)
    (by simpa only [hz] using hslope)
  simpa only [Real.norm_eq_abs, hz] using hrm

end BoundaryLayers
