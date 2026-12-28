/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.BallSlope.NeumannData
import BoundaryLayers.Proofs.Regularity.Main
import all BoundaryLayers.Proofs.Regularity.BallExact.Exact
import all BoundaryLayers.Proofs.Regularity.Ball.Family
public import BoundaryLayers.Proofs.Regularity.RationalLimit.TailCalculus
import all BoundaryLayers.Proofs.Regularity.BallSlope.NeumannData

/-! The slow entries of the inverse graph acting on the residual flux. -/

open Filter Set ContinuousLinearMap
open scoped Topology

noncomputable section

namespace BoundaryLayers.NeumannTrace

open Ball BallSlope

variable {D m R : ℕ} {ell M : ℝ}
variable {k : PhaseMode (D + 1)}
variable (L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m))

local notation "ν" => direction k
local notation "S" => nonzeroModes (D + 1) R
local notation "F" => activeModes R ν
local notation "V" => PhaseVec (Fin m)
local notation "U" => ModeArray S V

private theorem inner_oneMode_left {d : ℕ} {A : Finset (PhaseMode d)} (j : A)
    (v : V) (w : ModeArray A V) : inner ℂ (Ball.oneMode A j.val v) w = inner ℂ v (w j) := by
  rw [← adjoint_inner_right, oneMode_adjoint_apply, extend_apply, dite_eq_left j.2]

private theorem norm_le_of_inner {v : V} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ w : V, ‖inner ℂ w v‖ ≤ B * ‖w‖) : ‖v‖ ≤ B := by
  by_cases hv : v = 0
  · simpa [hv] using hB
  have hh := h v
  rwa [← inner_self_re_eq_norm, inner_self_eq_norm_sq,
    pow_two, mul_le_mul_iff_left₀ (norm_pos_iff.mpr hv)] at hh

public theorem slow_inverse_limit (hD : 1 ≤ D) (hell : 0 < ell) (hL : PhaseAccretive ell M L)
    (hk : PrimitiveVector k) (hkR : ‖lattice k‖ ≤ R)
    (T : ℤ → PhaseGrad (D + 1) m →L[ℂ] PhaseGrad (D + 1) m)
    (hT : ∀ c ∈ slowIndices R k, ShiftedTensor L R (c • k) (T c))
    (ω : Point (D + 1)) (hω : ‖ω‖ = 1) (hνω : inner ℝ ν ω = 0)
    (p : ℝ → U) (q : ℤ → V)
    (hfast : ∀ᶠ r in 𝓝[>] (0 : ℝ), (includeArray F S : ModeArray F V →L[ℂ] U).adjoint (p r) = 0)
    (hslow : ∀ c (hc : c ∈ slowIndices R k),
      let j : S := ⟨c • k, slowModes_subset R ν (slow_indices_mem hk.1 hc)⟩
      Tendsto (fun r => r⁻¹ • p r j) (𝓝[>] 0) (𝓝 (‖phaseFreq (c • k)‖ • q c)))
    (c : ℤ) (hc : c ∈ slowIndices R k) :
    let j : S := ⟨c • k, slowModes_subset R ν (slow_indices_mem hk.1 hc)⟩
    Tendsto (fun r : ℝ =>
      (forwardGraph (ballOps L R S (nearPoint ν ω r)).generator).inverse (p r) j)
      (𝓝[>] 0) (𝓝 ((symbol (T c) ν (slowFreq c ω)).inverse (q c))) := by
  classical
  let n := nearPoint ν ω
  let I := slowIndices R k
  let j (a : ℤ) (ha : a ∈ I) : S := ⟨a • k, slowModes_subset R ν (slow_indices_mem hk.1 ha)⟩
  let Y (r : ℝ) := (forwardGraph (ballOps L R S (n r)).generator).inverse
  let B := (symbol (T c) ν (slowFreq c ω)).inverse
  let W (a : ℤ) (r : ℝ) := r⁻¹ • arrayExtend S V (p r) (a • k)
  have hW (a : ℤ) (ha : a ∈ I) :
      Tendsto (W a) (𝓝[>] 0) (𝓝 (‖phaseFreq (a • k)‖ • q a)) := by
    have hj : a • k ∈ S := (j a ha).2
    simpa only [W, extend_apply, dite_eq_left hj] using hslow a ha
  obtain ⟨C, hC, hblock⟩ := RegSlowBlock.proof D m R ell M L k T hD hell hL hk hkR hT
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r < C⁻¹ :=
    nhdsWithin_le_nhds (eventually_lt_nhds (inv_pos.mpr hC))
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hact : ∀ᶠ r in 𝓝[>] 0, activeModes R (n r) = S := eventually_active hω hνω
  let z (a : ℤ) (r : ℝ) := (r : ℂ) • arrayExtend S V (Y r (Ball.oneMode S (a • k) (W a r))) (c • k)
  let b (a : ℤ) (r : ℝ) := if c = a then (‖phaseFreq (c • k)‖ : ℂ)⁻¹ • B (W a r) else 0
  have hentry (a : ℤ) (ha : a ∈ I) : Tendsto (fun r => z a r - b a r) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hbnd : Tendsto (fun r => C * r * ‖W a r‖) (𝓝[>] 0) (𝓝 0) := by
      have hId : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using (hId.const_mul C).mul (hW a ha).norm
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hbnd
    filter_upwards [hsmall, hpos, hact] with r hr hr₀ hA
    refine norm_le_of_inner (by positivity) fun w => ?_
    let estimate (A : Finset (PhaseMode (D + 1))) :=
      ‖(r : ℂ) * inner ℂ (Ball.oneMode A (c • k) w)
          ((forwardGraph (ballOps L R A (n r)).generator).inverse
            (Ball.oneMode A (a • k) (W a r))) -
        (if c = a then (‖phaseFreq (c • k)‖ : ℂ)⁻¹ * inner ℂ w (B (W a r)) else 0)‖ ≤
        C * r * ‖w‖ * ‖W a r‖
    have hh : estimate (activeModes R (n r)) :=
      (hblock ω hω hνω r hr₀ hr.le c hc a ha w (W a r)).2
    have he : estimate S := hA ▸ hh
    dsimp only [estimate] at he
    have hj : c • k ∈ S := (j c hc).2
    rw [inner_oneMode_left (j c hc), ← BallLimit.extend_of_mem S _ hj] at he
    rw [inner_sub_right]
    change ‖inner ℂ w (z a r) - inner ℂ w (b a r)‖ ≤ _
    rw [show inner ℂ w (z a r) = (r : ℂ) *
        inner ℂ w (arrayExtend S V (Y r (Ball.oneMode S (a • k) (W a r))) (c • k)) from inner_smul_right ..]
    have hbb : inner ℂ w (b a r) =
        if c = a then (‖phaseFreq (c • k)‖ : ℂ)⁻¹ * inner ℂ w (B (W a r)) else 0 := by
      by_cases h : c = a <;> simp [b, h, inner_smul_right]
    rw [hbb, mul_right_comm]
    exact he
  have hpc : (‖phaseFreq (c • k)‖ : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    have hc₀ := (mem_nonzeroModes.mp (j c hc).2).1
    rw [phaseFreq_norm]
    exact mul_ne_zero (by positivity) (ne_of_gt (zero_lt_one.trans_le (lattice_norm_ge hc₀)))
  have htotal (a : ℤ) (ha : a ∈ I) :
      Tendsto (z a) (𝓝[>] 0) (𝓝 (if c = a then B (q c) else 0)) := by
    have htarget : Tendsto (b a) (𝓝[>] 0) (𝓝 (if c = a then B (q c) else 0)) := by
      by_cases h : c = a
      · subst a
        have hlim := ((B.continuous.tendsto _).comp (hW c hc)).const_smul (‖phaseFreq (c • k)‖ : ℂ)⁻¹
        rw [← Complex.coe_smul, map_smul, inv_smul_smul₀ hpc] at hlim
        simpa only [b, ite_true, Function.comp_apply] using hlim
      · simp [b, h]
    simpa only [sub_add_cancel, zero_add] using (hentry a ha).add htarget
  have hsum := tendsto_finsetSum I htotal
  rw [Finset.sum_eq_single_of_mem c hc (by intro a _ ha; simp [Ne.symm ha]), ite_eq_left rfl] at hsum
  apply hsum.congr'
  filter_upwards [hfast, hpos] with r hr hr₀
  change ∑ a ∈ I, z a r = Y r (p r) (j c hc)
  have hp := slow_sum hk (p r) hr
  have hp' : (r⁻¹ : ℂ) • p r = ∑ a ∈ I, Ball.oneMode S (a • k) (W a r) := by
    conv_lhs => rw [← hp]
    simp only [Finset.smul_sum, W, ← Complex.coe_smul, map_smul, Complex.ofReal_inv, I]
  have he : (arrayExtend S V (Y r ((r⁻¹ : ℂ) • p r)) (c • k)) =
      ∑ a ∈ I, arrayExtend S V (Y r (Ball.oneMode S (a • k) (W a r))) (c • k) := by
    simp only [hp', map_sum, lp.coeFn_sum, Finset.sum_apply]
  rw [← Finset.smul_sum, ← he, map_smul, map_smul]
  change (r : ℂ) • ((r : ℂ)⁻¹ • arrayExtend S V (Y r (p r)) (c • k)) = _
  rw [smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hr₀.ne'), BallLimit.extend_of_mem S _ (j c hc).2]


/-- The fast trace in a parallel mode is reconstructed from the depth derivative of the finite solution. -/
@[expose] public noncomputable def poleTrace {d m : ℕ}
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)) (R : ℕ)
    (n : Point d) (x : PhaseSeq d (PhaseGrad d m)) (j : PhaseMode d) : PhaseVec (Fin m) :=
  -(∫ t in Ioi (0 : ℝ), RationalLimit.phaseRotation n j t •
    arrayExtend (modeBall d R) _ ((ballOps L R (activeModes R n) n).slope (ballFluxState L R n x t)) j)

private theorem fast_trace_at_pole (x : PhaseSeq (D + 1) (PhaseGrad (D + 1) m))
    (hk : PrimitiveVector k) (hell : 0 < ell) (hL : PhaseAccretive ell M L)
    (v h : U) (C B : ℝ) (hB : 0 < B)
    (hdec : ∀ t ≥ 0, ‖evolve (ballOps L R S ν).generator (v, h) t‖ ≤ C * Real.exp (-(t * B⁻¹)))
    (hflux : ∀ t, (ballOps L R S ν).flux (evolve (ballOps L R S ν).generator (v, h) t) =
      (ballOps L R F ν).flux (ballFluxState L R ν x t))
    (c : ℤ) (hc : c ∈ slowIndices R k) :
    let j : S := ⟨c • k, slowModes_subset R ν (slow_indices_mem hk.1 hc)⟩
    v j = poleTrace L R ν x (c • k) := by
  let j : S := ⟨c • k, slowModes_subset R ν (slow_indices_mem hk.1 hc)⟩
  let jB : modeBall (D + 1) R := ⟨j, nonzeroModes_subset _ _ j.2⟩
  let o := ballOps L R S ν
  let o' := ballOps L R F ν
  let Z := evolve o.generator (v, h)
  let ev : U × U →L[ℂ] V := (PiLp.proj (𝕜 := ℂ) 2 _ j).comp (ContinuousLinearMap.fst ℂ U U)
  let W := (PiLp.proj (𝕜 := ℂ) 2 _ jB).comp o.slope
  have hder (t : ℝ) : HasDerivAt (fun t => ev (Z t))
      ((Complex.I * (phaseA ν j : ℂ)) • ev (Z t) + W (Z t)) t := by
    have hh := (ev.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (evolve_deriv o.generator (v, h) t)
    exact hh.congr_deriv (modal_potential ν L (nonzeroModes_subset _ _) (Z t) j)
  have hZ := decay_limit (inv_pos.mpr hB) hdec
  have hzero : Tendsto (fun t => ev (Z t)) atTop (𝓝 0) := by
    have ht := (ev.continuous.tendsto (0 : U × U)).comp hZ
    rw [map_zero] at ht
    exact ht
  have hw : Continuous (fun t => W (Z t)) :=
    W.continuous.comp (continuous_iff_continuousAt.mpr fun t =>
      (evolve_deriv o.generator (v, h) t).continuousAt)
  have hnorm (t : ℝ) (ht : 0 ≤ t) : ‖W (Z t)‖ ≤ ‖W‖ * C * Real.exp (-(t * B⁻¹)) :=
    ((W.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hdec t ht) (norm_nonneg _))).trans_eq
      (mul_assoc _ _ _).symm
  have hi := integrate_dephased (inv_pos.mpr hB) hw hder hzero hnorm
  have hgrad (t : ℝ) : o.gradient (Z t) = o'.gradient (ballFluxState L R ν x t) := by
    let B₀ := BallLimit.coeffB L (modeBall (D + 1) R)
    have hzero : B₀ (o.gradient (Z t) - o'.gradient (ballFluxState L R ν x t)) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact hflux t
    have hb := BallLimit.coeffB_accretive hL.2 (modeBall (D + 1) R)
      (o.gradient (Z t) - o'.gradient (ballFluxState L R ν x t))
    rw [hzero, inner_zero_right, Complex.zero_re] at hb
    have he : ‖o.gradient (Z t) - o'.gradient (ballFluxState L R ν x t)‖ = 0 := by
      by_contra! hne
      exact (not_lt_of_ge hb) (mul_pos hell (sq_pos_of_ne_zero hne))
    exact sub_eq_zero.mp (norm_eq_zero.mp he)
  have hpr : project ν (phaseFreq j) = 0 := (mem_slowModes.mp (slow_indices_mem hk.1 hc)).2
  have hn := direction_unit hk.1
  have hW (t : ℝ) :
      W (Z t) = arrayExtend (modeBall (D + 1) R) V (o'.slope (ballFluxState L R ν x t)) j := by
    have hjf : j.val ∉ F := fun hj => (BallLimit.mem_active.mp hj).2 hpr
    have he := congrArg (fun a : ModeArray (modeBall (D + 1) R) (PhaseGrad (D + 1) m) => a jB) (hgrad t)
    change (o.tangent (Z t).1 - o.normal (o.slope (Z t))) jB =
      (o'.tangent (ballFluxState L R ν x t).1 - o'.normal (o'.slope (ballFluxState L R ν x t))) jB at he
    have hmap : ∀ u : V, normalMap (0 : Point (D + 1)) u = 0 := by
      intro u
      change normalCLM 0 u = 0
      rw [map_zero, zero_apply]
    rw [PiLp.sub_apply, PiLp.sub_apply, tangent_apply, dite_eq_left j.2, hpr,
      hmap, smul_zero, tangent_apply, dite_eq_right hjf,
      zero_sub, zero_sub, neg_inj] at he
    change phaseNormal ν (W (Z t)) =
      phaseNormal ν (o'.slope (ballFluxState L R ν x t) jB) at he
    have hcon := congrArg (phaseContract ν) he
    rw [BallExact.contract_normal, BallExact.contract_normal, real_inner_self_eq_norm_sq, hn] at hcon
    rw [BallLimit.extend_of_mem _ _ jB.2]
    simpa only [one_pow, Complex.ofReal_one, one_smul] using hcon
  have heq : (∫ t in Ioi (0 : ℝ), RationalLimit.phaseRotation ν j t • W (Z t)) = -v j := by
    rw [show Z 0 = (v, h) from evolve_zero _ _] at hi
    exact hi
  change v j = poleTrace L R ν x j
  change v j = -(∫ t in Ioi (0 : ℝ), RationalLimit.phaseRotation ν j t •
    arrayExtend (modeBall (D + 1) R) V (o'.slope (ballFluxState L R ν x t)) j.val)
  simp_rw [← hW, heq, neg_neg]



/-- The gradient output is the tangential frequency times the Neumann potential, with the output convention. -/
public theorem ballGradient_mode {d m R : ℕ} (n : Point d)
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (x : PhaseSeq d (PhaseGrad d m)) (j : PhaseMode d) :
    ballGradient L R n x j = -Complex.I • phaseNormal (project n (phaseFreq j))
      (arrayExtend (activeModes R n) _ (ballFluxState L R n x 0).1 j) := by
  let A := activeModes R n
  let o := ballOps L R A n
  let X := (forwardGraph o.generator).inverse
  let f := o.tangent.adjoint (arrayRestrict _ _ x)
  have hv : (ballFluxState L R n x 0).1 = -(X f) := by
    simp only [ballFluxState, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero]
    exact map_neg X f
  change arrayExtend (modeBall d R) _ (o.tangent (X f)) j = _
  rw [hv]
  by_cases hj : j ∈ modeBall d R
  · rw [BallLimit.extend_of_mem _ _ hj, tangent_apply]
    by_cases ha : j ∈ A
    · rw [dite_eq_left ha, BallLimit.extend_of_mem _ _ ha, PiLp.neg_apply]
      change Complex.I • normalMap (project n (phaseFreq j)) (X f ⟨j, ha⟩) =
        -Complex.I • normalMap (project n (phaseFreq j)) (-(X f ⟨j, ha⟩))
      rw [map_neg, neg_smul, smul_neg, neg_neg]
    · rw [dite_eq_right ha, BallLimit.extend_of_notMem (activeModes R n) _ (show j ∉ activeModes R n from ha)]
      change 0 = -Complex.I • (normalMap (project n (phaseFreq j))) 0
      rw [map_zero, smul_zero]
  · have ha : j ∉ A := fun ha => hj (BallLimit.active_sub R n ha)
    rw [BallLimit.extend_of_notMem _ _ hj, BallLimit.extend_of_notMem _ _ ha]
    change 0 = -Complex.I • (normalMap (project n (phaseFreq j))) 0
    rw [map_zero, smul_zero]

public theorem finite_slow_slope (hD : 1 ≤ D) (hell : 0 < ell) (hL : PhaseAccretive ell M L)
    (hk : PrimitiveVector k) (hkR : ‖lattice k‖ ≤ R)
    (x : PhaseSeq (D + 1) (PhaseGrad (D + 1) m))
    (T : ℤ → PhaseGrad (D + 1) m →L[ℂ] PhaseGrad (D + 1) m)
    (hT : ∀ c ∈ slowIndices R k, ShiftedTensor L R (c • k) (T c))
    (ω : Point (D + 1)) (hω : ‖ω‖ = 1) (hνω : inner ℝ ν ω = 0)
    (c : ℤ) (hc : c ∈ slowIndices R k) :
    Tendsto (fun r : ℝ => r⁻¹ • ballGradient L R (nearPoint ν ω r) x (c • k))
      (𝓝[>] 0) (𝓝 (-Complex.I • phaseNormal (‖phaseFreq (c • k)‖ • slowFreq c ω)
        (poleTrace L R ν x (c • k) + (symbol (T c) ν (slowFreq c ω)).inverse
          (Complex.I • phaseContract (slowFreq c ω) (ballCurrent L R ν x (c • k)))))) := by
  let n := nearPoint ν ω
  let j : S := ⟨c • k, slowModes_subset R ν (slow_indices_mem hk.1 hc)⟩
  let f := fun n => neumannDatum (R := R) S (unitNormal n) L x
  let Y := fun n => (forwardGraph (ballOps L R S n).generator).inverse
  obtain ⟨δ, B, v, h, C, hδ, hB, hf, hv, hh, hfast, hh₀, hvY, hp, hC, hdec, hflux⟩ :=
    neumann_local (R := R) L k x hL hell hk.1
  have hn : ‖ν‖ = 1 := direction_unit hk.1
  have hnlim : Tendsto n (𝓝[>] 0) (𝓝 ν) := by
    have hcont := (nearPoint_deriv ν ω).continuousAt
    rw [ContinuousAt, nearPoint_zero] at hcont
    exact hcont.mono_left nhdsWithin_le_nhds
  have hnear := hnlim.eventually (Metric.ball_mem_nhds ν hδ)
  let p := fun r => f (n r) - h (n r)
  let q := fun a : ℤ => Complex.I • phaseContract (slowFreq a ω) (ballCurrent L R ν x (a • k))
  have hfast' : ∀ᶠ r : ℝ in 𝓝[>] 0, (includeArray F S : ModeArray F V →L[ℂ] U).adjoint (p r) = 0 :=
    hnear.mono fun r hr => hfast (n r) hr
  obtain ⟨_, hgen, hQ⟩ := layer_smooth_at (R := R) hn L hell hL
  have hres := neumann_residual_limit (R := R) L k x hk.1 hδ hB v h C hC hQ.continuousAt
    (continuousAt_evolve hgen.continuousAt (hv.continuousAt.prodMk hh.continuousAt)) hdec hflux
    ω hω hνω
  have hres' := slow_inverse_limit L hD hell hL hk hkR T hT ω hω hνω p q hfast' hres c hc
  have hvlim : Tendsto (fun r => v (n r) j) (𝓝[>] 0) (𝓝 (v ν j)) :=
    ((PiLp.continuous_apply 2 _ j).tendsto _).comp (hv.continuousAt.tendsto.comp hnlim)
  have hpole : v ν j = poleTrace L R ν x (c • k) := by
    refine fast_trace_at_pole L x hk hell hL (v ν) (h ν) (C ν) B hB ?_ ?_ c hc
    · intro t ht
      simpa only [unitNormal_unit hn] using hdec ν (Metric.mem_ball_self hδ) t ht
    · intro t
      simpa only [unitNormal_unit hn] using hflux t
  rw [hpole] at hvlim
  have hpot := hvlim.add hres'
  have hproj := slow_projection_limit hk.1 c ω hνω
  have hprod := ((normalCLM (d := D + 1) (m := m)).continuous.tendsto _).comp hproj
  have hap : Continuous (fun z : (V →L[ℂ] PhaseGrad (D + 1) m) × V => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have hout := ((hap.tendsto _).comp (hprod.prodMk_nhds hpot)).const_smul (-Complex.I)
  apply hout.congr'
  have ha : ∀ᶠ r in 𝓝[>] 0, activeModes R (n r) = S := eventually_active hω hνω
  have hr0 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hr1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < 1 :=
    nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one)
  filter_upwards [hnear, ha, hr0, hr1] with r hr hact hrpos hrsmall
  have hunit := nearPoint_unit hn hω hνω (by rw [abs_of_pos hrpos]; exact hrsmall.le)
  have hunit' : ‖n r‖ = 1 := hunit
  have hd : Y (n r) (f (n r)) = v (n r) + Y (n r) (p r) := by
    rw [hvY _ hr hunit hact]
    change _ = Y (n r) (h (n r)) + Y (n r) (f (n r) - h (n r))
    rw [← map_add, add_sub_cancel]
  have hcut : arrayExtend (activeModes R (n r)) V (ballFluxState L R (n r) x 0).1 (c • k) =
      Y (n r) (f (n r)) j := by
    have h0 : (ballFluxState L R (n r) x 0).1 =
        (forwardGraph (ballOps L R (activeModes R (n r)) (n r)).generator).inverse
          (neumannDatum (R := R) (activeModes R (n r)) (n r) L x) := by
      simp only [ballFluxState, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero]
      rfl
    rw [h0, hact]
    rw [BallLimit.extend_of_mem _ _ j.2]
    simp only [Y, f, unitNormal_unit hunit']
  rw [ballGradient_mode, hcut, hd]
  change -Complex.I • normalCLM (r⁻¹ • project (n r) (phaseFreq (c • k))) ((v (n r) + Y (n r) (p r)) j) =
    r⁻¹ • (-Complex.I • normalCLM (project (n r) (phaseFreq (c • k))) ((v (n r) + Y (n r) (p r)) j))
  rw [map_smul, smul_apply, smul_comm]

end BoundaryLayers.NeumannTrace
