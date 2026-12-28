/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Tail
public import BoundaryLayers.Proofs.Regularity.ConeGreenNeumann.Family
public import BoundaryLayers.Proofs.Regularity.BallSlope.Asymptotics
public import BoundaryLayers.Proofs.Regularity.BallSlope.Reciprocity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The slope of the ball tangential-gradient output. -/

open Set Filter ContinuousLinearMap MeasureTheory
open scoped Topology

noncomputable section

namespace BoundaryLayers.ConeGreenNeumann

open Ball BallSlope ConeGreen

variable {D m R : ℕ} {ell M : ℝ} {k : PhaseMode (D + 1)}

local notation "ν" => direction k
local notation "J" => nonzeroModes (D + 1) R
local notation "S" => slowIndices R k
local notation "G" => PhaseSeq (D + 1) (PhaseGrad (D + 1) m)

variable {L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ]
  PhaseSeq (D + 1) (PhaseGrad (D + 1) m)}
variable {x y : PhaseSeq (D + 1) (PhaseGrad (D + 1) m)}
local notation "L'" => ContinuousLinearMap.adjoint L
local notation "Y" => (fun n => ContinuousLinearMap.inverse (forwardGraph (LayerOps.generator (ballOps L R J n))))

private theorem eventually_near {ω : Point (D + 1)} (hk : k ≠ 0)
    (hω : ‖ω‖ = 1) (hνω : inner ℝ ν ω = 0) {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ') :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), nearPoint ν ω r ∈ Metric.ball ν δ ∧
      nearPoint ν ω r ∈ Metric.ball ν δ' ∧ ‖nearPoint ν ω r‖ = 1 := by
  have hc := (nearPoint_deriv ν ω).continuousAt
  rw [ContinuousAt, nearPoint_zero] at hc
  have hnlim := hc.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hr1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < 1 :=
    nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one)
  filter_upwards [hnlim.eventually (Metric.ball_mem_nhds _ hδ),
    hnlim.eventually (Metric.ball_mem_nhds _ hδ'), self_mem_nhdsWithin, hr1] with r hr hr' hpos hsmall
  exact ⟨hr, hr', nearPoint_unit (direction_unit hk) hω hνω
    (by rw [abs_of_pos hpos]; exact hsmall.le)⟩

@[expose] public noncomputable def slowSlope
    (L : G →L[ℂ] G) (k : PhaseMode (D + 1)) (R : ℕ)
    (T : ℤ → PhaseGrad (D + 1) m →L[ℂ] PhaseGrad (D + 1) m) (x y : G) (ω : Point (D + 1)) : ℂ :=
  ∑ c ∈ slowIndices R k, (‖phaseFreq (c • k)‖ : ℂ) *
    inner ℂ (Complex.I • phaseContract (slowFreq c ω) (ballCurrent (ContinuousLinearMap.adjoint L) R (direction k) y (c • k)))
      ((symbol (T c) (direction k) (slowFreq c ω)).inverse
        (Complex.I • phaseContract (slowFreq c ω) (ballCurrent L R (direction k) x (c • k))))

private theorem slow_pair_slope (h1 : RegSlowBlock.Stmt)
    {F : FastFamily (D + 1) m R} {F' : FastFamily (D + 1) m R} (hF : @FastFamily.Valid D m R F k L x) (hF' : @FastFamily.Valid D m R F' k L' y)
    {T : ℤ → PhaseGrad (D + 1) m →L[ℂ] PhaseGrad (D + 1) m}
    (hD : 1 ≤ D) (hell : 0 < ell) (hL : PhaseAccretive ell M L)
    (hk : PrimitiveVector k) (hkR : ‖lattice k‖ ≤ R)
    (hT : ∀ c ∈ S, ShiftedTensor L R (c • k) (T c))
    {ω : Point (D + 1)} (hω : ‖ω‖ = 1) (hνω : inner ℝ ν ω = 0) :
    let ψ := fun n => neumannDatum (R := R) J (unitNormal n) L x - F.flux n
    let ψ' := fun n => neumannDatum (R := R) J (unitNormal n) L' y - F'.flux n
    let n := nearPoint ν ω
    Tendsto (fun r : ℝ => ((r⁻¹ : ℝ) : ℂ) * inner ℂ (ψ' (n r)) (Y (n r) (ψ (n r))))
      (𝓝[>] 0) (𝓝 (slowSlope L k R T x y ω)) := by
  intro ψ ψ' n
  classical
  let E := fun n => inner ℂ (ψ' n) (Y n (ψ n))
  have hnear := eventually_near hk.1 hω hνω hF.radius_pos hF'.radius_pos
  have ha : ∀ᶠ r in 𝓝[>] 0, activeModes R (n r) = J := eventually_active hω hνω
  have hr0 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨C, hC, hblock⟩ := h1 D m R ell M L k T hD hell hL hk hkR hT
  change Tendsto (fun r : ℝ => ((r⁻¹ : ℝ) : ℂ) * E (n r)) _ _
  let p := fun c : ℤ => ‖phaseFreq (c • k)‖
  let u := fun (c : ℤ) (r : ℝ) => r⁻¹ • arrayExtend J _ (ψ (n r)) (c • k)
  let w := fun (c : ℤ) (r : ℝ) => r⁻¹ • arrayExtend J _ (ψ' (n r)) (c • k)
  let u₀ := fun (c : ℤ) => Complex.I • phaseContract (slowFreq c ω) (ballCurrent L R ν x (c • k))
  let w₀ := fun (c : ℤ) => Complex.I • phaseContract (slowFreq c ω) (ballCurrent L' R ν y (c • k))
  have hu (c : ℤ) (hc : c ∈ S) : Tendsto (u c) (𝓝[>] 0) (𝓝 (p c • u₀ c)) := by
    have ht := hF.residual_limit hL hell hk.1 ω hω hνω c hc
    exact ht.congr (fun r => by
      change _ = r⁻¹ • (arrayExtend J _ (ψ (n r)) (c • k))
      rw [extend_apply, dite_eq_left (slowModes_subset R ν (slow_indices_mem hk.1 hc))])
  have hw (c : ℤ) (hc : c ∈ S) : Tendsto (w c) (𝓝[>] 0) (𝓝 (p c • w₀ c)) := by
    have ht := hF'.residual_limit (accretive_adjoint L hL) hell hk.1 ω hω hνω c hc
    exact ht.congr (fun r => by
      change _ = r⁻¹ • (arrayExtend J _ (ψ' (n r)) (c • k))
      rw [extend_apply, dite_eq_left (slowModes_subset R ν (slow_indices_mem hk.1 hc))])
  let term := fun (c c' : ℤ) (r : ℝ) => (r : ℂ) *
    inner ℂ (Ball.oneMode J (c • k) (w c r)) (Y (n r) (Ball.oneMode J (c' • k) (u c' r)))
  let B := fun c => (symbol (T c) ν (slowFreq c ω)).inverse
  let q := fun (c c' : ℤ) => if c = c' then (p c : ℂ)⁻¹ else 0
  have hterm (c : ℤ) (hc : c ∈ S) (c' : ℤ) (hc' : c' ∈ S) :
      Tendsto (term c c') (𝓝[>] 0) (𝓝 (q c c' * inner ℂ (p c • w₀ c) (B c (p c' • u₀ c')))) := by
    have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < C⁻¹ :=
      nhdsWithin_le_nhds (eventually_lt_nhds (inv_pos.mpr hC))
    apply slow_entry_limit (K := C) (hu c' hc') (hw c hc)
    filter_upwards [hr0, hsmall, ha] with r hr hr' hact
    let estimate (A : Finset (PhaseMode (D + 1))) : Prop :=
      ‖(r : ℂ) * inner ℂ (Ball.oneMode A (c • k) (w c r))
          ((forwardGraph (ballOps L R A (n r)).generator).inverse (Ball.oneMode A (c' • k) (u c' r))) -
        (if c = c' then (p c : ℂ)⁻¹ * inner ℂ (w c r) (B c (u c' r)) else 0)‖ ≤
          C * r * ‖w c r‖ * ‖u c' r‖
    have he₀ : estimate (activeModes R (n r)) :=
      (hblock ω hω hνω r hr hr'.le c hc c' hc' (w c r) (u c' r)).2
    have he : estimate J := hact ▸ he₀
    dsimp only [estimate] at he
    have hform : (if c = c' then (p c : ℂ)⁻¹ * inner ℂ (w c r) (B c (u c' r)) else 0) =
        q c c' * inner ℂ (w c r) (B c (u c' r)) := by
      by_cases h : c = c' <;> simp [q, h]
    rw [hform] at he
    exact he
  have hsum := tendsto_finsetSum S fun c hc => tendsto_finsetSum S fun c' hc' => hterm c hc c' hc'
  have hcollapse (c : ℤ) (hc : c ∈ S) :
      (∑ c' ∈ S, q c c' * inner ℂ (p c • w₀ c) (B c (p c' • u₀ c'))) =
        (p c : ℂ) * inner ℂ (w₀ c) (B c (u₀ c)) := by
    rw [Finset.sum_eq_single_of_mem c hc]
    · have h0 := (mem_nonzeroModes.mp (slowModes_subset R ν (slow_indices_mem hk.1 hc))).1
      have hp : 0 < p c := by
        dsimp only [p]
        rw [phaseFreq_norm]
        exact mul_pos (by positivity) (zero_lt_one.trans_le (lattice_norm_ge h0))
      have hp' : (p c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
      simp only [q, ite_true, ← Complex.coe_smul, map_smul, inner_smul_left, inner_smul_right,
        starRingEnd_apply]
      rw [show star (p c : ℂ) = (p c : ℂ) from Complex.conj_ofReal (p c)]
      field_simp
    · intro j hj hne
      simp [q, hne.symm]
  have hsum_eq : (∑ c ∈ S, ∑ c' ∈ S,
      q c c' * inner ℂ (p c • w₀ c) (B c (p c' • u₀ c'))) =
      ∑ c ∈ S, (p c : ℂ) * inner ℂ (w₀ c) (B c (u₀ c)) :=
    Finset.sum_congr rfl hcollapse
  rw [hsum_eq] at hsum
  apply hsum.congr'
  filter_upwards [hnear, hr0] with r hr hpos
  have hψsum : (r⁻¹ : ℝ) • ψ (n r) = ∑ c ∈ S, Ball.oneMode J (c • k) (u c r) := by
    have he := slow_sum hk (ψ (n r)) (hF.residual_supported _ hr.1)
    conv_lhs => rw [← he]
    simp only [u, Finset.smul_sum, ← Complex.coe_smul, map_smul]
  have hψsum' : (r⁻¹ : ℝ) • ψ' (n r) = ∑ c ∈ S, Ball.oneMode J (c • k) (w c r) := by
    have he := slow_sum hk (ψ' (n r)) (hF'.residual_supported _ hr.2.1)
    conv_lhs => rw [← he]
    simp only [w, Finset.smul_sum, ← Complex.coe_smul, map_smul]
  change (∑ c ∈ S, ∑ c' ∈ S, term c c' r) = ((r⁻¹ : ℝ) : ℂ) * E (n r)
  have hsum_pair :
      (∑ c ∈ S, ∑ c' ∈ S, term c c' r) = (r : ℂ) *
        inner ℂ (∑ c ∈ S, Ball.oneMode J (c • k) (w c r))
          (Y (n r) (∑ c ∈ S, Ball.oneMode J (c • k) (u c r))) := by
    dsimp only [term]
    rw [map_sum, sum_inner (𝕜 := ℂ), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [inner_sum (𝕜 := ℂ), Finset.mul_sum]
  rw [hsum_pair]
  rw [← hψsum, ← hψsum']
  simp only [E, ← Complex.coe_smul, map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply]
  rw [show star ((r⁻¹ : ℝ) : ℂ) = ((r⁻¹ : ℝ) : ℂ) from Complex.conj_ofReal (r⁻¹ : ℝ)]
  simp only [Complex.ofReal_inv]
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  field_simp



local notation "U" => ModeArray J (PhaseVec (Fin m))

@[expose] public noncomputable def fastLinear (F : FastFamily (D + 1) m R)
    (F' : FastFamily (D + 1) m R) (ω : Point (D + 1)) : ℂ :=
  let f := fun n => neumannDatum (R := R) J (unitNormal n) L x
  let f' := fun n => neumannDatum (R := R) J (unitNormal n) L' y
  let o := ballOps L R J ν
  let p := ballOps L' R J ν
  inner ℂ (fderiv ℝ f' ν ω) (F.value ν) + inner ℂ (F'.value ν) (fderiv ℝ f ν ω) -
    (-∫ t in Ioi (0 : ℝ), mixedIntegrand o p (normalArray ω) (F.state L ν t) (F'.state L' ν t))

private theorem fast_pair_deriv
    {F : FastFamily (D + 1) m R} {F' : FastFamily (D + 1) m R} (hF : @FastFamily.Valid D m R F k L x) (hF' : @FastFamily.Valid D m R F' k L' y)
    (hell : 0 < ell) (hL : PhaseAccretive ell M L) (hk : k ≠ 0)
    {ω : Point (D + 1)} (hω : ‖ω‖ = 1) (hνω : inner ℝ ν ω = 0) :
    let f := fun n => neumannDatum (R := R) J (unitNormal n) L x
    let f' := fun n => neumannDatum (R := R) J (unitNormal n) L' y
    let n := nearPoint ν ω
    HasDerivAt (fun r => inner ℂ (f' (n r)) (F.value (n r)) +
      inner ℂ (F'.value (n r)) (f (n r) - F.flux (n r))) (fastLinear (k := k) (L := L) (x := x) (y := y) F F' ω) 0 := by
  have hn := direction_unit hk
  have hnear : ∀ᶠ n in 𝓝 ν, n ∈ Metric.ball ν F.radius := Metric.ball_mem_nhds _ hF.radius_pos
  have hdec := hnear.mono hF.decay
  have hdec' := hF'.decay ν (Metric.mem_ball_self hF'.radius_pos)
  simp only [FastFamily.state, unitNormal_unit hn] at hdec'
  have h := neumann_fast_green (R := R) L hn hω hνω hell hL hF.value_diff hF.flux_diff
    hF'.value_diff hF.datum_diff hF'.datum_diff hF.datum_pole hF'.datum_pole
    (inv_pos.mpr hF.rate_pos) (inv_pos.mpr hF'.rate_pos) hF.bound_continuous hdec hdec'
  simpa only [fastLinear, FastFamily.state, unitNormal_unit hn] using h

private theorem finite_pair_split
    {F F' : FastFamily (D + 1) m R}
    (hF : @FastFamily.Valid D m R F k L x) (hF' : @FastFamily.Valid D m R F' k L' y)
    (hell : 0 < ell) (hL : PhaseAccretive ell M L) (hk : k ≠ 0)
    {ω : Point (D + 1)} (hω : ‖ω‖ = 1) (hνω : inner ℝ ν ω = 0) :
    let f := fun n => neumannDatum (R := R) J (unitNormal n) L x
    let f' := fun n => neumannDatum (R := R) J (unitNormal n) L' y
    let n := nearPoint ν ω
    ∀ᶠ r : ℝ in 𝓝[>] 0, inner ℂ y (ballGradient L R (n r) x) =
      (inner ℂ (f' (n r)) (F.value (n r)) +
        inner ℂ (F'.value (n r)) (f (n r) - F.flux (n r))) +
      inner ℂ (f' (n r) - F'.flux (n r)) (Y (n r) (f (n r) - F.flux (n r))) := by
  let f := fun n => neumannDatum (R := R) J (unitNormal n) L x
  let f' := fun n => neumannDatum (R := R) J (unitNormal n) L' y
  let ψ := fun n => f n - F.flux n
  let ψ' := fun n => f' n - F'.flux n
  let b := fun n => inner ℂ y (ballGradient L R n x)
  let b₀ := fun n => inner ℂ (f' n) (F.value n) + inner ℂ (F'.value n) (ψ n)
  let E := fun n => inner ℂ (ψ' n) (Y n (ψ n))
  let n := nearPoint ν ω
  have hnear := eventually_near hk hω hνω hF.radius_pos hF'.radius_pos
  have ha : ∀ᶠ r in 𝓝[>] 0, activeModes R (n r) = J := eventually_active hω hνω
  have heq : ∀ᶠ r in 𝓝[>] 0, b (n r) = b₀ (n r) + E (n r) := by
    filter_upwards [hnear, ha] with r hr hact
    obtain ⟨hr, hr', hnunit⟩ := hr
    have hspec : ∀ j ∈ J, project (n r) (phaseFreq j) ≠ 0 := by
      intro j hj
      have hm : j ∈ activeModes R (n r) := hact.symm ▸ hj
      exact (Finset.mem_filter.mp hm).2
    have hbpair : b (n r) = inner ℂ (f' (n r)) (Y (n r) (f (n r))) := by
      change inner ℂ y (ballGradient L R (n r) x) = _
      rw [ball_gradient_pairing L x y hact]
      have hn' : unitNormal (n r) = n r := unitNormal_unit hnunit
      simp only [f, f', hn']
      rfl
    have hp : Y (n r) (f (n r)) = F.value (n r) + Y (n r) (ψ (n r)) := by
      rw [hF.graph _ hr hnunit hact]
      change _ = Y (n r) (F.flux (n r)) + Y (n r) (f (n r) - F.flux (n r))
      rw [← map_add, add_sub_cancel]
    have hp' : inner ℂ (F'.flux (n r)) (Y (n r) (ψ (n r))) =
        inner ℂ (F'.value (n r)) (ψ (n r)) := by
      rw [hF'.graph _ hr' hnunit hact]
      exact inverse_graph_pairing hL hell hnunit (nonzeroModes_subset _ _) hspec _ _
    have hs : f' (n r) = F'.flux (n r) + ψ' (n r) := (add_sub_cancel (F'.flux (n r)) (f' (n r))).symm
    rw [hbpair, hp, inner_add_right]
    conv_lhs => arg 2; rw [hs, inner_add_left, hp']
    exact (add_assoc _ _ _).symm
  exact heq

public theorem finite_slope (h1 : RegSlowBlock.Stmt)
    {F : FastFamily (D + 1) m R} {F' : FastFamily (D + 1) m R} (hF : @FastFamily.Valid D m R F k L x) (hF' : @FastFamily.Valid D m R F' k L' y)
    {T : ℤ → PhaseGrad (D + 1) m →L[ℂ] PhaseGrad (D + 1) m}
    (hD : 1 ≤ D) (hell : 0 < ell) (hL : PhaseAccretive ell M L)
    (hk : PrimitiveVector k) (hkR : ‖lattice k‖ ≤ R)
    (hT : ∀ c ∈ S, ShiftedTensor L R (c • k) (T c))
    {ω : Point (D + 1)} (hω : ‖ω‖ = 1) (hνω : inner ℝ ν ω = 0) :
    Tendsto (fun r : ℝ => (r⁻¹ : ℂ) *
      (inner ℂ y (ballGradient L R (nearPoint ν ω r) x) - inner ℂ y (ballGradient L R ν x)))
      (𝓝[>] 0) (𝓝 (fastLinear (k := k) (L := L) (x := x) (y := y) F F' ω + slowSlope L k R T x y ω)) := by
  let f := fun n => neumannDatum (R := R) J (unitNormal n) L x
  let f' := fun n => neumannDatum (R := R) J (unitNormal n) L' y
  let ψ := fun n => f n - F.flux n
  let ψ' := fun n => f' n - F'.flux n
  let b := fun n => inner ℂ y (ballGradient L R n x)
  let b₀ := fun n => inner ℂ (f' n) (F.value n) + inner ℂ (F'.value n) (ψ n)
  let E := fun n => inner ℂ (ψ' n) (Y n (ψ n))
  let n := nearPoint ν ω
  have hψ₀ : ψ ν = 0 := sub_eq_zero.mpr hF.datum_pole
  have hb₀ : b ν = b₀ ν := by
    change inner ℂ y (ballGradient L R ν x) = inner ℂ (f' ν) (F.value ν) + inner ℂ (F'.value ν) (ψ ν)
    rw [hψ₀, inner_zero_right, add_zero]
    exact hF.pairing y
  have heq := finite_pair_split (D := D) (m := m) (R := R) hF hF' hell hL hk.1 hω hνω
  have hd := fast_pair_deriv (D := D) (m := m) (R := R) hF hF' hell hL hk.1 hω hνω
  change HasDerivAt (fun r => b₀ (n r))
    (fastLinear (k := k) (L := L) (x := x) (y := y) F F' ω) 0 at hd
  have hfast := hd.tendsto_slope_zero_right
  have hfast' : Tendsto (fun r : ℝ => ((r⁻¹ : ℝ) : ℂ) * (b₀ (n r) - b₀ ν))
      (𝓝[>] 0) (𝓝 (fastLinear (k := k) (L := L) (x := x) (y := y) F F' ω)) := by
    simpa only [n, nearPoint_zero, zero_add, Complex.real_smul] using hfast
  have hslow := slow_pair_slope h1 hF hF' hD hell hL hk hkR hT hω hνω
  refine (hfast'.add hslow).congr' ?_
  filter_upwards [heq] with r hr
  change ((r⁻¹ : ℝ) : ℂ) * (b₀ (n r) - b₀ ν) + ((r⁻¹ : ℝ) : ℂ) * E (n r) =
    (r⁻¹ : ℂ) * (b (n r) - b ν)
  change b (n r) = b₀ (n r) + E (n r) at hr
  rw [hr, hb₀, ← mul_add, ← Complex.ofReal_inv]
  congr 1
  abel

end BoundaryLayers.ConeGreenNeumann
