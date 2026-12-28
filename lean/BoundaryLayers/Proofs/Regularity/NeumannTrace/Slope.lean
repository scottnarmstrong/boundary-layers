/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.NeumannTrace.Limits
public import BoundaryLayers.Proofs.Regularity.NeumannTrace.Outputs
public import BoundaryLayers.Proofs.Regularity.NeumannTrace.Modes
import BoundaryLayers.Proofs.Regularity.Symbol.Tensor
import all BoundaryLayers.Proofs.Regularity.Outputs.Diag
import all BoundaryLayers.Proofs.Regularity.Points.Main
import all BoundaryLayers.Proofs.Regularity.ConeSum.Neumann
import BoundaryLayers.Proofs.Regularity.ConeSum.Current
import BoundaryLayers.Proofs.Regularity.RationalLimit.Main

/-! Passing the slow coefficients from finite cutoffs to the output slope. -/

open Set Filter Topology

noncomputable section

namespace BoundaryLayers.NeumannTrace

open Ball BallSlope ConeSum

variable {D m : ℕ}

local notation "d" => (D + 1)
local notation "P" => Point d
local notation "G" => PhaseGrad d m
local notation "V" => PhaseSeq d G

private theorem shifted_slope_data {ell M : ℝ}
    {L : V →L[ℂ] V} (hacc : PhaseAccretive ell M L) (hell : 0 < ell)
    {A : Coeff d m} (hA : SmoothCoefficients A)
    (hL : PhaseKernelRep A 1 0 L) {χ χstar : Corrector d m} {H : Tensor d m}
    (hcell : HasCells A χ χstar H) {k : PhaseMode d} (hk : PrimitiveVector k)
    {J : P → Vec (Fin d × Fin m)} (ω : P) (hω : ‖ω‖ = 1)
    (hνω : inner ℝ (direction k) ω = 0)
    (x : V) (hcur : ∀ c : ℤ, Tendsto (fun R => ballCurrent L R (direction k) x (c • k)) atTop
      (𝓝 (phaseSlice J (c • k)))) :
    ∃ T : ℕ → PhaseMode d → G →L[ℂ] G,
      (∀ R j, j ∈ modeBall d R → ShiftedTensor L R j (T R j)) ∧
      ∀ c : ℤ, c ≠ 0 →
        Tendsto (fun R => (symbol (T R (c • k)) (direction k) (slowFreq c ω)).inverse
          (Complex.I • phaseContract (slowFreq c ω) (ballCurrent L R (direction k) x (c • k)))) atTop
          (𝓝 (traceMode H k J ω c)) := by
  obtain ⟨M', T, hT, hTrep, hH, hTH⟩ := shiftedFamily RegShiftedTensor.proof hell hacc hA hL hcell
  refine ⟨T, hTrep, fun c hc => ?_⟩
  obtain ⟨μ, _, hsym⟩ := RegSymbol.proof d m ell M' hell
  have hn := Ball.direction_unit hk.1
  have hξ := norm_slowFreq hc hω
  have hperp : inner ℝ (direction k) (slowFreq c ω) = 0 := by simp [slowFreq, real_inner_smul_right, hνω]
  have hi := ((hsym _ _ _ hH hn hξ hperp).2.2.2.2.2
    (fun R => T R (c • k)) (fun R => hT R (c • k)) (hTH (c • k))).2
  have hf := ((slowInput c ω).continuous.tendsto _).comp (hcur c)
  have happ : Continuous (fun z : (PhaseVec (Fin m) →L[ℂ] PhaseVec (Fin m)) × PhaseVec (Fin m) =>
      z.1 z.2) := continuous_fst.clm_apply continuous_snd
  simpa only [Function.comp_def, slowInput_apply, traceMode, fluxMode] using
    (happ.tendsto _).comp (hi.prodMk_nhds hf)

private theorem dyadic_slope {ell ε M : ℝ} {L : V →L[ℂ] V}
    {A : Coeff d m} (hD : 1 ≤ D) (hA : SmoothCoefficients A) (he : Elliptic ell A)
    (hell : 0 < ε) (hacc : PhaseAccretive ε M L) (hL : PhaseKernelRep A 1 0 L)
    {e : PhaseMode d → Point D →ₗᵢ[ℝ] P} (he' : IsFrame e)
    (x : V) (hx : ∀ s : ℕ, ModeSobolev s x) {Y : P → V}
    (hY : ∀ n, ‖n‖ = 1 → Tendsto (fun R => ballGradient L R n x) atTop (𝓝 (Y n)))
    {k : PhaseMode d} (hk : PrimitiveVector k) (θ : Point D) (hθ : ‖θ‖ = 1) :
    let R := fun i : ℕ => 2 ^ (i + 1)
    let F := fun i n => ballGradient L (R i) (‖n‖⁻¹ • n) x
    ∃ (a : ℕ → V) (b : V),
      (∀ i, ‖lattice k‖ ≤ (2 : ℝ) ^ (i + 1) →
        Tendsto (fun r : ℝ => r⁻¹ • (F i (capPoint (direction k) (e k) (r • θ)) - F i (direction k)))
          (𝓝[>] 0) (𝓝 (a i))) ∧ Tendsto a atTop (𝓝 b) ∧
      Tendsto (fun r : ℝ => r⁻¹ • (Y (capPoint (direction k) (e k) (r • θ)) - Y (direction k)))
        (𝓝[>] 0) (𝓝 b) := by
  intro R F
  have hM := (ContinuousLinearMap.opNorm_nonneg L).trans hacc.1
  obtain ⟨b, p, q, hb, hpole⟩ := RegBallPole.proof D m ε M hD hell hM
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt ‖x‖ (one_lt_two (α := ℝ))
  have hP (i : ℕ) : PoleBound ((2 : ℝ) ^ (i + 1)) b (fun j => p j + a) (fun j t => q j t + a) e (F i) := by
    have hR : 2 ≤ R i := Nat.le_self_pow (Nat.succ_ne_zero i) 2
    have hc (B : V →L[ℂ] V) : ‖(ContinuousLinearMap.id ℝ V) (B x)‖ ≤ (R i : ℝ) ^ a * ‖B‖ := by
      rw [ContinuousLinearMap.id_apply, mul_comm]
      refine (B.le_opNorm x).trans (mul_le_mul_of_nonneg_left
        (ha.le.trans (pow_le_pow_left₀ zero_le_two (by exact_mod_cast hR) _)) (norm_nonneg _))
    simpa only [R, F, Nat.cast_pow, Nat.cast_ofNat, ContinuousLinearMap.id_apply] using
      RegOutputsAux.poleBound_eval ((hpole L e (R i) hacc he' hR).2) (ContinuousLinearMap.id ℝ V) x hc
  choose B hB0 hB using Decay.exists_coefficientBound hA
  have hC (N : ℕ) : ∃ C : ℝ, ∀ i n, ‖n‖ = 1 →
      ‖F (i + 1) n - F i n‖ ≤ C * (((2 : ℝ) ^ (i + 1)) ^ N)⁻¹ := by
    obtain ⟨r, s, hr⟩ := RegBallCauchy.proof d 0 N
    obtain ⟨C, _, hC⟩ := hr m ell (B r) he.1 (hB0 r)
    refine ⟨C * phaseNorm s x, fun i n hn => ?_⟩
    change ‖ballGradient L (R (i + 1)) (‖n‖⁻¹ • n) x - ballGradient L (R i) (‖n‖⁻¹ • n) x‖ ≤ _
    rw [hn, inv_one, one_smul, RegOutputsAux.norm_eq_phaseNorm, mul_right_comm]
    have hR1 : 1 ≤ R i := Nat.one_le_two_pow
    have hR2 : R i ≤ R (i + 1) := Nat.pow_le_pow_right two_pos (Nat.le_succ _)
    simpa only [R, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero] using
      (hC A L hA he (hB r) hL n (R i) (R (i + 1)) hn hR1 hR2).2 x (hx s)
  choose δ hδ using hC
  have hY' (n : P) (hn : ‖n‖ = 1) : Tendsto (fun i => F i n) atTop (𝓝 (Y n)) := by
    have hR : Tendsto R atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℕ))).comp (tendsto_add_atTop_nat 1)
    simpa only [F, hn, inv_one, one_smul, Function.comp_def] using (hY n hn).comp hR
  exact RegSeriesSlope.proof D b V e _ _ δ F Y hD hb he' hP hδ hY' k hk θ hθ

public theorem output_slow_slope {ell ε M : ℝ} {L : V →L[ℂ] V}
    {A : Coeff d m} (hD : 1 ≤ D) (hA : SmoothCoefficients A) (he : Elliptic ell A)
    (hell : 0 < ε) (hacc : PhaseAccretive ε M L) (hL : PhaseKernelRep A 1 0 L)
    {χ χstar : Corrector d m} {H : Tensor d m} (hcell : HasCells A χ χstar H)
    {e : PhaseMode d → Point D →ₗᵢ[ℝ] P} (he' : IsFrame e)
    {k : PhaseMode d} (hk : PrimitiveVector k) {g : Fin d → Fin d → Field d m}
    (hg : ∀ i j, TorusSmooth (g i j)) {J : P → Vec (Fin d × Fin m)}
    (hJ : LayerCurrent A (direction k) g J)
    {v₀ : LiftFunction d m} (hv₀ : NeumannLift A (direction k) (liftTangentDatum (direction k) g) v₀)
    (x : V) (hx : ∀ j, x j = tangentArray (direction k) g j) (hxs : ∀ s : ℕ, ModeSobolev s x)
    {Y : P → V} (hY : ∀ n, ‖n‖ = 1 → Tendsto (fun R => ballGradient L R n x) atTop (𝓝 (Y n)))
    (ω : P) (hω : ‖ω‖ = 1) (hνω : inner ℝ (direction k) ω = 0) (c : ℤ) (hc : c ≠ 0) :
    Tendsto (fun r : ℝ => r⁻¹ • Y (nearPoint (direction k) ω r) (c • k))
      (𝓝[>] 0) (𝓝 (-Complex.I • phaseNormal (‖phaseFreq (c • k)‖ • slowFreq c ω)
        (phaseSlice (fun y => v₀ (y, 0)) (c • k) + traceMode H k J ω c))) := by
  let ν := direction k
  let j := c • k
  let E := (lp.evalCLM ℂ (fun _ : PhaseMode d => G) 2 j).restrictScalars ℝ
  let θ := (e k).toContinuousLinearMap.adjoint ω
  have hν := direction_unit hk.1
  have hcap (r : ℝ) (hr : 0 ≤ r) : capPoint ν (e k) (r • θ) = nearPoint ν ω r :=
    (PointExpansion.nearPoint_eq_capPoint (e k) hν (he' k) hω hνω hr).2
  have hθ' : ‖θ‖ = 1 := (PointExpansion.nearPoint_eq_capPoint (e k) hν (he' k) hω hνω (r := 0) le_rfl).1
  obtain ⟨a, b, ha, hab, hb⟩ := dyadic_slope hD hA he hell hacc hL he' x hxs hY hk θ hθ'
  have hproj : project ν (phaseFreq j) = 0 := (projection_zero_iff hk).2 ⟨c, rfl⟩
  have hzero (R : ℕ) : ballGradient L R ν x j = 0 := by
    rw [ballGradient_mode, hproj, BallLimit.phaseNormal_zero_left, smul_zero]
  have hY₀ : Y ν j = 0 := by
    have h := (E.continuous.tendsto _).comp (hY ν hν)
    change Tendsto (fun R => ballGradient L R ν x j) atTop (𝓝 (Y ν j)) at h
    simp only [hzero] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  obtain ⟨hcur, _⟩ := currentLimit RegRationalLimit.proof hD hA he hL hk hg hJ hx
  obtain ⟨T, hT, hsym⟩ := shifted_slope_data hacc hell hA hL hcell hk ω hω hνω x hcur
  let B (R : ℕ) := -Complex.I • phaseNormal (‖phaseFreq j‖ • slowFreq c ω)
    (poleTrace L R ν x j + (symbol (T R j) ν (slowFreq c ω)).inverse
      (Complex.I • phaseContract (slowFreq c ω) (ballCurrent L R ν x j)))
  let Blim := -Complex.I • phaseNormal (‖phaseFreq j‖ • slowFreq c ω)
    (phaseSlice (fun y => v₀ (y, 0)) j + traceMode H k J ω c)
  have hj : j ≠ 0 := smul_ne_zero hc hk.1
  have hB : Tendsto B atTop (𝓝 Blim) := by
    have h := (poleTrace_limit L hell hacc hA he hL hk.1 hg hv₀ x hx hj).add (hsym c hc)
    exact (((normalMap (‖phaseFreq j‖ • slowFreq c ω)).continuous.tendsto _).comp h).const_smul (-Complex.I)
  let R := fun i : ℕ => 2 ^ (i + 1)
  have hR : Tendsto R atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℕ))).comp (tendsto_add_atTop_nat 1)
  have hidx : ∀ᶠ i : ℕ in atTop, ‖lattice k‖ ≤ (R i : ℝ) ∧ c ∈ slowIndices (R i) k := by
    filter_upwards [hR.eventually_ge_atTop ⌈‖lattice k‖⌉₊, hR.eventually_ge_atTop ⌈‖lattice j‖⌉₊,
      hR.eventually_ge_atTop c.natAbs] with i hkR hjR hcR
    refine ⟨(Nat.le_ceil _).trans (by exact_mod_cast hkR), Finset.mem_filter.mpr ⟨?_, hc, ?_⟩⟩
    · rw [Finset.mem_Icc]
      have h1 := Int.le_natAbs (a := c)
      have h2 := Int.le_natAbs (a := -c)
      rw [Int.natAbs_neg] at h2
      omega
    · exact modeBall_mem.mpr ((Nat.le_ceil _).trans (by exact_mod_cast hjR))
  have ha' : (fun i => E (a i)) =ᶠ[atTop] fun i => B (R i) := by
    filter_upwards [hidx] with i hi
    have hRi : ‖lattice k‖ ≤ (2 : ℝ) ^ (i + 1) := by simpa [R] using hi.1
    have hfin := (E.continuous.tendsto _).comp (ha i hRi)
    refine tendsto_nhds_unique hfin ?_
    apply (finite_slow_slope L hD hell hacc hk hi.1 x (fun c => T (R i) (c • k))
      (fun c hc => hT _ _ (Finset.mem_filter.mp hc).2.2) ω hω hνω c hi.2).congr'
    have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 / 2 :=
      nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num))
    filter_upwards [self_mem_nhdsWithin, hsmall] with r hr hr'
    have hr₀ : 0 < r := hr
    have hn : ‖nearPoint ν ω r‖ = 1 := nearPoint_unit hν hω hνω (by rw [abs_of_pos hr₀]; linarith)
    change r⁻¹ • ballGradient L (R i) (nearPoint ν ω r) x j = E (r⁻¹ •
      (ballGradient L (R i) (‖capPoint ν (e k) (r • θ)‖⁻¹ • capPoint ν (e k) (r • θ)) x -
        ballGradient L (R i) (‖ν‖⁻¹ • ν) x))
    have hν' : ‖ν‖ = 1 := hν
    rw [hcap r hr₀.le, hn, hν', inv_one, one_smul, one_smul, map_smul, map_sub]
    change _ = r⁻¹ • (ballGradient L (R i) (nearPoint ν ω r) x j - ballGradient L (R i) ν x j)
    rw [hzero, sub_zero]
  have hlim := ((E.continuous.tendsto b).comp hab).congr' ha'
  have hEq : E b = Blim := tendsto_nhds_unique hlim (hB.comp hR)
  have hfin := (E.continuous.tendsto b).comp hb
  rw [hEq] at hfin
  apply hfin.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr
  have hr₀ : 0 < r := hr
  change E (r⁻¹ • (Y (capPoint ν (e k) (r • θ)) - Y ν)) = _
  rw [hcap r hr₀.le, map_smul, map_sub]
  change r⁻¹ • (Y (nearPoint ν ω r) j - Y ν j) = _
  rw [hY₀, sub_zero]

end BoundaryLayers.NeumannTrace
