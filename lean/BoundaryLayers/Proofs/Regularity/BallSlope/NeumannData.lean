/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.BallSlope.NeumannTools
public import BoundaryLayers.Proofs.Regularity.BallSlope.SlowModes
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The fast conormal trace and the current of its layer. -/

open Set Filter ContinuousLinearMap MeasureTheory
open scoped Topology ContDiff

namespace BoundaryLayers.BallSlope

open Ball

variable {D m R : ℕ} {ell M : ℝ}
  (L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m))
  (k : PhaseMode (D + 1))

local notation "d₀" => (D + 1)
local notation "ν₀" => direction k
local notation "J" => nonzeroModes d₀ R
local notation "F" => activeModes R ν₀
local notation "U" => ModeArray J (PhaseVec (Fin m))
local notation "V" => ModeArray F (PhaseVec (Fin m))
local notation "G" => ModeArray (modeBall d₀ R) (PhaseGrad d₀ m)
local notation "ι₀" => (includeArray F J : V →L[ℂ] U)
local notation "π₀" => ContinuousLinearMap.adjoint ι₀

@[expose] public noncomputable def neumannDatum {d m R : ℕ} (S : Finset (PhaseMode d)) (n : Point d)
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (x : PhaseSeq d (PhaseGrad d m)) : ModeArray S (PhaseVec (Fin m)) :=
  -ContinuousLinearMap.adjoint (ballOps L R S n).tangent (arrayRestrict _ _ x)

public theorem ball_gradient_pairing {d m R : ℕ} {S : Finset (PhaseMode d)} {n : Point d}
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (x y : PhaseSeq d (PhaseGrad d m)) (hS : activeModes R n = S) :
    inner ℂ y (ballGradient L R n x) =
      inner ℂ (neumannDatum (R := R) S n L y)
        ((forwardGraph (ballOps L R S n).generator).inverse (neumannDatum (R := R) S n L x)) := by
  rw [ballGradient_eq_of_graph L hS _ rfl]
  simp only [comp_apply, neumannDatum, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  simp only [arrayRestrict, adjoint_inner_left]

public theorem datum_restrict
    (x : PhaseSeq d₀ (PhaseGrad d₀ m)) (n : Point d₀) :
    π₀ (neumannDatum (R := R) J n L x) = neumannDatum (R := R) F n L x := by
  unfold neumannDatum
  rw [map_neg, ← comp_apply, ← adjoint_comp, tangent_include L R n (activeModes_subset R ν₀)]

public theorem datum_at_pole_supported (x : PhaseSeq d₀ (PhaseGrad d₀ m)) :
    neumannDatum (R := R) J ν₀ L x = ι₀ (π₀ (neumannDatum (R := R) J ν₀ L x)) := by
  have ht : (ballOps L R J ν₀).tangent = (ballOps L R F ν₀).tangent.comp π₀ :=
    ContinuousLinearMap.ext (tangent_at_pole ν₀ L)
  unfold neumannDatum
  rw [ht, adjoint_comp, adjoint_adjoint, comp_apply, ← map_neg, fast_restrict_include ν₀]

private theorem neumann_residual_limit
    (x : PhaseSeq d₀ (PhaseGrad d₀ m))
    (hk : k ≠ 0) {δ B : ℝ} (hδ : 0 < δ) (hB : 0 < B)
    (v h : Point d₀ → U) (C₀ : Point d₀ → ℝ) (hC₀ : ContinuousAt C₀ ν₀) :
    let o := fun n => ballOps L R J (unitNormal n)
    let Z := fun n t => evolve (o n).generator (v n, h n) t
    ContinuousAt (fun n => (o n).flux) ν₀ →
    (∀ t, ContinuousAt (fun n => Z n t) ν₀) →
    (∀ n ∈ Metric.ball ν₀ δ, ∀ t ≥ 0, ‖Z n t‖ ≤ C₀ n * Real.exp (-(t * B⁻¹))) →
    (∀ t, (o ν₀).flux (Z ν₀ t) = (ballOps L R F ν₀).flux (ballFluxState L R ν₀ x t)) →
    ∀ (w₀ : Point d₀), ‖w₀‖ = 1 → inner ℝ ν₀ w₀ = 0 →
      ∀ c (hc : c ∈ slowIndices R k),
      let j : J := ⟨c • k, slowModes_subset R ν₀ (slow_indices_mem hk hc)⟩
      let n := nearPoint ν₀ w₀
      let h₀ := fun n => neumannDatum (R := R) J (unitNormal n) L x
      Tendsto (fun r : ℝ => r⁻¹ • (h₀ (n r) - h (n r)) j)
        (𝓝[>] 0) (𝓝 (‖phaseFreq (c • k)‖ • (Complex.I • phaseContract (slowFreq c w₀)
          (ballCurrent L R ν₀ x (c • k))))) := by
  intro o Z hQ hZt hstate hPoleQ w₀ hw₀ hperp c hc
  dsimp only
  let h₀ := fun n => neumannDatum (R := R) J (unitNormal n) L x
  have hν : ‖ν₀‖ = 1 := direction_unit hk
  have hnδ := Metric.ball_mem_nhds ν₀ hδ
  let j : J := ⟨c • k, slowModes_subset R ν₀ (slow_indices_mem hk hc)⟩
  let jB : modeBall d₀ R := ⟨j, nonzeroModes_subset _ _ j.2⟩
  let n := nearPoint ν₀ w₀
  let β := fun s : Point d₀ => project (unitNormal s) (phaseFreq j.val)
  let a := fun s : Point d₀ => phaseA (unitNormal s) j.val
  let Q := fun s => (PiLp.proj (𝕜 := ℂ) 2 (fun _ : modeBall d₀ R => PhaseGrad d₀ m) jB).comp (o s).flux
  let χ := fun s (t : ℝ) => Complex.exp (-(Complex.I * ((a s * t : ℝ) : ℂ)))
  let q := fun s t => χ s t • Q s (Z s t)
  let current := fun s => x j + ∫ t in Ioi (0 : ℝ), q s t
  have hQ₀ : ContinuousAt Q ν₀ := continuousAt_const.clm_comp hQ
  have ha₀ : ContinuousAt a ν₀ := by
    have hnorm : ContinuousAt (unitNormal (d := d₀)) ν₀ := (unitNormal_contDiff (d := d₀)).continuousOn.continuousAt
      (isClosed_singleton.isOpen_compl.mem_nhds (by
        simp only [mem_compl_iff, mem_singleton_iff]
        exact norm_ne_zero_iff.mp (by rw [hν]; norm_num)))
    exact hnorm.inner (𝕜 := ℝ) continuousAt_const
  have hZc (s : Point d₀) : Continuous (Z s) :=
    continuous_iff_continuousAt.mpr fun t => (evolve_deriv (o s).generator (v s, h s) t).continuousAt
  have hq (s : Point d₀) : Continuous (q s) := by
    have hχ : Continuous (χ s) := by unfold χ; fun_prop
    exact hχ.smul ((Q s).continuous.comp (hZc s))
  have hq₀ (t : ℝ) : ContinuousAt (fun s => q s t) ν₀ := by
    have hχ : ContinuousAt (fun s => χ s t) ν₀ := by
      unfold χ
      fun_prop
    exact hχ.smul (hQ₀.clm_apply (hZt t))
  let C := fun s => ‖Q s‖ * C₀ s
  have hC : ContinuousAt C ν₀ := hQ₀.norm.mul hC₀
  have hqB (s : Point d₀) (hs : s ∈ Metric.ball ν₀ δ) (t : ℝ) (ht : 0 ≤ t) :
      ‖q s t‖ ≤ C s * Real.exp (-(t * B⁻¹)) := by
    have hχ : ‖χ s t‖ = 1 := by simp [χ, Complex.norm_exp, Complex.mul_re]
    rw [show ‖q s t‖ = ‖Q s (Z s t)‖ by simp only [q, norm_smul, hχ, one_mul]]
    exact ((le_opNorm _ _).trans (mul_le_mul_of_nonneg_left (hstate s hs t ht) (norm_nonneg _))).trans_eq
      (mul_assoc _ _ _).symm
  have hcur : ContinuousAt current ν₀ := by
    apply ContinuousAt.add continuousAt_const
    refine continuous_integral_decay (C := C ν₀ + 1) (inv_pos.mpr hB)
      (Eventually.of_forall hq) ?_ hq₀
    have hcB : ∀ᶠ s in 𝓝 ν₀, C s < C ν₀ + 1 :=
      hC.tendsto.eventually (eventually_lt_nhds (by linarith))
    filter_upwards [hnδ, hcB] with s hs hs' t ht
    exact (hqB s hs t ht).trans (mul_le_mul_of_nonneg_right hs'.le (Real.exp_pos _).le)
  have hcurbase : current ν₀ = ballCurrent L R ν₀ x j := by
    unfold current ballCurrent
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    change χ ν₀ t • (ballOps L R J (unitNormal ν₀)).flux (Z ν₀ t) jB =
      Complex.exp (-(Complex.I * ((phaseA ν₀ j.val * t : ℝ) : ℂ))) •
        arrayExtend (modeBall d₀ R) (PhaseGrad d₀ m)
          ((ballOps L R F ν₀).flux (ballFluxState L R ν₀ x t)) j.val
    rw [hPoleQ, Ball.extend_apply, dite_eq_left jB.2]
    simp only [χ, a, unitNormal_unit hν]
    rfl
  have hres (s : Point d₀) (hs : s ∈ Metric.ball ν₀ δ) :
      (h₀ s - h s) j = Complex.I • phaseContract (β s) (current s) := by
    let A := Complex.I • ContinuousLinearMap.adjoint (normalMap (m := m) (β s))
    let u := fun t => (Z s t).2 j
    let w := fun t => A (Q s (Z s t))
    have hd (t : ℝ) : HasDerivAt u ((Complex.I * (a s : ℂ)) • u t + w t) t := by
      have hm := modal_flux (unitNormal s) L (nonzeroModes_subset _ _) (Z s t) j
      change HasDerivAt u ((Complex.I * (a s : ℂ)) • u t +
        Complex.I • (ContinuousLinearMap.adjoint (normalMap (β s))) (Q s (Z s t))) t
      rw [BallLimit.adjoint_normalMap]
      change HasDerivAt u ((Complex.I * (a s : ℂ)) • u t +
        Complex.I • phaseContract (β s) ((o s).flux (Z s t) jB)) t
      have hm' : ((o s).generator (Z s t)).2 j = _ := hm
      rw [← hm']
      exact (((PiLp.proj (𝕜 := ℂ) 2 (fun _ : J => PhaseVec (Fin m)) j).comp
        (ContinuousLinearMap.snd ℂ U U)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
          (evolve_deriv (o s).generator (v s, h s) t)
    have hu : Tendsto u atTop (𝓝 0) := by
      let ev := (PiLp.proj (𝕜 := ℂ) 2 (fun _ : J => PhaseVec (Fin m)) j).comp
        (ContinuousLinearMap.snd ℂ U U)
      have he := (ev.continuous.tendsto 0).comp ((decay_limit (inv_pos.mpr hB) (hstate s hs)))
      rw [map_zero] at he
      exact he
    have hw := A.continuous.comp ((Q s).continuous.comp (hZc s))
    have hwb (t : ℝ) (ht : 0 ≤ t) : ‖w t‖ ≤ (‖A‖ * C s) * Real.exp (-(t * B⁻¹)) := by
      have hχ : ‖χ s t‖ = 1 := by simp [χ, Complex.norm_exp, Complex.mul_re]
      have hq' := hqB s hs t ht
      rw [show ‖q s t‖ = ‖Q s (Z s t)‖ by simp only [q, norm_smul, hχ, one_mul]] at hq'
      exact ((le_opNorm A _).trans (mul_le_mul_of_nonneg_left hq' (norm_nonneg A))).trans_eq
        (mul_assoc _ _ _).symm
    have hi := integrate_dephased (inv_pos.mpr hB) hw hd hu hwb
    have hInt : IntegrableOn (q s) (Ioi 0) := decay_integrable (inv_pos.mpr hB) (hq s) (hqB s hs)
    have happ (t : ℝ) : Complex.exp (-(Complex.I * ((a s * t : ℝ) : ℂ))) • w t = A (q s t) :=
      (map_smul A _ _).symm
    have hi' : (∫ t in Ioi (0 : ℝ), A (q s t)) = -u 0 :=
      (setIntegral_congr_fun measurableSet_Ioi (fun t _ => (happ t).symm)).trans hi
    rw [A.integral_comp_comm hInt] at hi'
    have hxj : h₀ s j = A (x j) := by
      unfold h₀ neumannDatum
      rw [PiLp.neg_apply, adjoint_ball_tangent (unitNormal s) L (nonzeroModes_subset _ _),
        Ball.restrict_apply, neg_smul, neg_neg]
      simp only [A, smul_apply, BallLimit.adjoint_normalMap]
      rfl
    have h0 : u 0 = h s j := by simp only [u, Z, evolve_zero]
    have hAcur : A (current s) = Complex.I • phaseContract (β s) (current s) := by
      simp only [A, smul_apply, BallLimit.adjoint_normalMap]
    rw [← hAcur]
    change (h₀ s - h s) j = A (x j + ∫ t in Ioi (0 : ℝ), q s t)
    rw [PiLp.sub_apply, hxj, map_add, hi', h0, sub_eq_add_neg]
  have hnlim : Tendsto n (𝓝[>] 0) (𝓝 ν₀) := by
    have hn := (nearPoint_deriv ν₀ w₀).continuousAt
    rw [ContinuousAt, nearPoint_zero] at hn
    exact hn.mono_left nhdsWithin_le_nhds
  have hβ : Tendsto (fun r : ℝ => r⁻¹ • β (n r)) (𝓝[>] 0)
      (𝓝 (‖phaseFreq (c • k)‖ • slowFreq c w₀)) := by
    apply (slow_projection_limit hk c w₀ hperp).congr'
    have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < 1 :=
      nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hsmall] with r hr hsmall
    have hnunit := nearPoint_unit hν hw₀ hperp (by rw [abs_of_pos hr]; exact hsmall.le)
    change _ = r⁻¹ • project (unitNormal (n r)) (phaseFreq j)
    rw [unitNormal_unit hnunit]
  have hcLim := hcur.tendsto.comp hnlim
  have hlim := (continuous_phaseContract (d := d₀) (m := m)).continuousAt.tendsto.comp
    (hβ.prodMk_nhds hcLim)
  have hlim' := hlim.const_smul Complex.I
  change Tendsto (fun r : ℝ => Complex.I • phaseContract (r⁻¹ • β (n r)) (current (n r)))
    (𝓝[>] 0) (𝓝 (Complex.I • phaseContract (‖phaseFreq (c • k)‖ • slowFreq c w₀) (current ν₀))) at hlim'
  rw [hcurbase, phaseContract_smul, smul_comm] at hlim'
  apply hlim'.congr'
  filter_upwards [hnlim.eventually hnδ] with r hr
  rw [hres _ hr, phaseContract_smul, smul_comm]

private theorem neumann_at_pole
    (x : PhaseSeq d₀ (PhaseGrad d₀ m))
    (hL : PhaseAccretive ell M L) (hell : 0 < ell) (hν : ‖ν₀‖ = 1)
    (P : V →L[ℂ] U) (X g : V →L[ℂ] V) (f : V)
    (hinv : ∀ u, (ballOps L R J ν₀).generator (ι₀ u + P u, ι₀ (X u)) =
      (ι₀ (g u) + P (g u), ι₀ (X (g u))))
    (hP : ∀ u, π₀ (P u) = 0)
    (hxF : X f = neumannDatum (R := R) F ν₀ L x) :
    let Z := evolve (ballOps L R J ν₀).generator (ι₀ f + P f, ι₀ (X f))
    Tendsto Z atTop (𝓝 0) →
    (∀ y : PhaseSeq d₀ (PhaseGrad d₀ m),
      inner ℂ y (ballGradient L R ν₀ x) =
        inner ℂ (neumannDatum (R := R) J ν₀ L y) (ι₀ f + P f)) ∧
    ∀ t, (ballOps L R J ν₀).flux (Z t) = (ballOps L R F ν₀).flux (ballFluxState L R ν₀ x t) := by
  intro Z hZ₀
  let Z' := evolve (ballOps L R F ν₀).generator (f, X f)
  have hZ (t : ℝ) : (π₀ (Z t).1, π₀ (Z t).2) = Z' t ∧ (Z t).2 = ι₀ (π₀ (Z t).2) :=
    restrict_evolve_at_pole ν₀ L P X g hinv hP f t
  have hZ'₀ : Tendsto Z' atTop (𝓝 0) := by
    have hpr : Continuous (fun z : U × U => (π₀ z.1, π₀ z.2)) :=
      ((π₀).continuous.comp continuous_fst).prodMk ((π₀).continuous.comp continuous_snd)
    have hlim := ((hpr.tendsto (0 : U × U)).comp hZ₀).congr (fun t => (hZ t).1)
    simpa only [Prod.fst_zero, Prod.snd_zero, map_zero, Prod.mk_zero_zero] using hlim
  obtain ⟨K, hK, hd⟩ := ball_dissipative hL hell hν
    ((activeModes_subset R ν₀).trans (nonzeroModes_subset _ _)) (fun j hj => (Finset.mem_filter.mp hj).2)
  have hgraph : X f = forwardGraph (ballOps L R F ν₀).generator f := by
    have hg := forward_unique hK hd (z := Z') (evolve_deriv _ _) hZ'₀
    have hz0 : Z' 0 = (f, X f) := evolve_zero _ _
    rwa [hz0] at hg
  have hfF : f = (forwardGraph (ballOps L R F ν₀).generator).inverse
      (neumannDatum (R := R) F ν₀ L x) := by
    rw [← hxF, hgraph, ((forward_facts hK hd).2.2.1 f).1]
  have hBall (t : ℝ) : Z' t = ballFluxState L R ν₀ x t := by
    change evolve (ballOps L R F ν₀).generator (f, X f) t = _
    rw [hxF, hfF]
    rfl
  constructor
  · intro y
    rw [ball_gradient_pairing L x y rfl, ← hfF, ← datum_restrict L k y ν₀]
    rw [inner_add_right, ← adjoint_inner_left (includeArray F J : V →L[ℂ] U)]
    have ho : inner ℂ (neumannDatum (R := R) J ν₀ L y) (P f) = 0 := by
      conv_lhs => arg 2; rw [datum_at_pole_supported L k y]
      rw [← adjoint_inner_right, hP, inner_zero_right]
    rw [ho, add_zero]
  · intro t
    rw [← hBall, ← (hZ t).1, ← flux_at_pole ν₀ L, ← (hZ t).2]

private theorem continuousAt_evolve {N E : Type} [TopologicalSpace N] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    {A : N → E →L[ℂ] E} {f : N → E} {n : N}
    (hA : ContinuousAt A n) (hf : ContinuousAt f n) (t : ℝ) :
    ContinuousAt (fun s => evolve (A s) (f s) t) n := by
  let h : N → E →L[ℂ] E := fun s => (t : ℂ) • A s
  have hc : ContinuousAt h n := hA.const_smul (t : ℂ)
  have he : ContinuousAt (fun s => NormedSpace.exp (h s)) n :=
    (NormedSpace.exp_analytic (𝕂 := ℂ) (h n)).continuousAt.comp hc
  exact he.clm_apply hf

private theorem continuousAt_frame_norm {N E E' : Type} [TopologicalSpace N]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']
    {n : N} (ι : E →L[ℂ] E') {P H : N → E →L[ℂ] E'} {X : N → E →L[ℂ] E}
    (hP : ContinuousAt P n) (hH : ContinuousAt H n) (hX : ContinuousAt X n) :
    ContinuousAt (fun s => ‖(ι + P s).prod (ι.comp (X s) + H s)‖) n := by
  have hp : ContinuousAt (fun s => ι + P s) n := continuousAt_const.add hP
  have hx : ContinuousAt (fun s => ι.comp (X s) + H s) n :=
    (continuousAt_const.clm_comp hX).add hH
  simpa only [opNorm_prod] using (hp.prodMk hx).norm

private theorem neumann_local (x : PhaseSeq d₀ (PhaseGrad d₀ m))
    (hL : PhaseAccretive ell M L) (hell : 0 < ell) (hk : k ≠ 0) :
    let h₀ := fun n => neumannDatum (R := R) J (unitNormal n) L x
    ∃ (δ B : ℝ) (v h : Point d₀ → U) (C : Point d₀ → ℝ), 0 < δ ∧ 0 < B ∧
      DifferentiableAt ℝ h₀ ν₀ ∧ DifferentiableAt ℝ v ν₀ ∧ DifferentiableAt ℝ h ν₀ ∧
      (∀ n ∈ Metric.ball ν₀ δ, π₀ (h₀ n - h n) = 0) ∧ h₀ ν₀ = h ν₀ ∧
      (∀ n ∈ Metric.ball ν₀ δ, ‖n‖ = 1 → activeModes R n = J →
        v n = (forwardGraph (ballOps L R J n).generator).inverse (h n)) ∧
      (∀ y : PhaseSeq d₀ (PhaseGrad d₀ m),
        inner ℂ y (ballGradient L R ν₀ x) =
          inner ℂ (neumannDatum (R := R) J (unitNormal ν₀) L y) (v ν₀)) ∧
      ContinuousAt C ν₀ ∧
      (∀ n ∈ Metric.ball ν₀ δ, ∀ t ≥ 0,
        ‖evolve (ballOps L R J (unitNormal n)).generator (v n, h n) t‖ ≤ C n * Real.exp (-(t * B⁻¹))) ∧
      (∀ t, (ballOps L R J (unitNormal ν₀)).flux
        (evolve (ballOps L R J (unitNormal ν₀)).generator (v ν₀, h ν₀) t) =
          (ballOps L R F ν₀).flux (ballFluxState L R ν₀ x t)) := by
  dsimp only
  obtain ⟨δ, B, hδ, hB, P, H, X, g, hP, hH, hX, hH0, hfast⟩ :=
    fast_frame (R := R) L k hell hL hk
  let o := fun n => ballOps L R J (unitNormal n)
  let h₀ := fun n => neumannDatum (R := R) J (unitNormal n) L x
  let f := fun n => (X n).inverse (π₀ (h₀ n))
  let v := fun n => ι₀ (f n) + P n (f n)
  let h := fun n => ι₀ (X n (f n)) + H n (f n)
  let Z := fun n t => evolve (o n).generator (v n, h n) t
  have hν : ‖ν₀‖ = 1 := direction_unit hk
  have hnν : unitNormal ν₀ = ν₀ := unitNormal_unit hν
  have hνδ : ν₀ ∈ Metric.ball ν₀ δ := Metric.mem_ball_self hδ
  have hnδ := Metric.isOpen_ball.mem_nhds hνδ
  obtain ⟨hT, _, _⟩ := layer_smooth_at (R := R) hν L hell hL
  have hXinv (n : Point d₀) (hn : n ∈ Metric.ball ν₀ δ) : (X n).IsInvertible :=
    coercive_invertible hB (hfast n hn).1
  let x₀ : G := arrayRestrict _ _ x
  have hh₀ : ContDiffAt ℝ ∞ h₀ ν₀ := by
    let ev := (ContinuousLinearMap.apply ℂ U x₀).restrictScalars ℝ
    exact (ev.contDiff.contDiffAt.comp ν₀ hT).neg
  have hi : ContDiffAt ℝ ∞ (fun n => (X n).inverse) ν₀ :=
    ((hXinv _ hνδ).contDiffAt_map_inverse (𝕜 := ℂ) (n := ∞)).restrict_scalars ℝ |>.comp ν₀
      (hX.contDiffAt hnδ)
  have hf : ContDiffAt ℝ ∞ f ν₀ := real_clm_apply hi (((π₀).restrictScalars ℝ).contDiff.contDiffAt.comp ν₀ hh₀)
  have hv : ContDiffAt ℝ ∞ v ν₀ := by
    exact (((ι₀).restrictScalars ℝ).contDiff.contDiffAt.comp ν₀ hf).add
      (real_clm_apply (hP.contDiffAt hnδ) hf)
  have hh : ContDiffAt ℝ ∞ h ν₀ := by
    exact (((ι₀).restrictScalars ℝ).contDiff.contDiffAt.comp ν₀ (real_clm_apply (hX.contDiffAt hnδ) hf)).add
      (real_clm_apply (hH.contDiffAt hnδ) hf)
  have hF (n : Point d₀) (hn : n ∈ Metric.ball ν₀ δ) : X n (f n) = π₀ (h₀ n) :=
    (hXinv n hn).self_apply_inverse _
  have hstate (n : Point d₀) (hn : n ∈ Metric.ball ν₀ δ) :
      let S : V →L[ℂ] U × U := (ι₀ + P n).prod ((ι₀).comp (X n) + H n)
      ∀ t ≥ 0, ‖Z n t‖ ≤ (‖S‖ * B * ‖f n‖) * Real.exp (-(t * B⁻¹)) := by
    dsimp only
    let S : V →L[ℂ] U × U := (ι₀ + P n).prod ((ι₀).comp (X n) + H n)
    exact fun t ht => evolve_bound (o n).generator (g n) S (hfast n hn).2.2.1
      (hfast n hn).2.2.2 (f n) t ht
  have hZ₀ (n : Point d₀) (hn : n ∈ Metric.ball ν₀ δ) : Tendsto (Z n) atTop (𝓝 0) :=
    decay_limit (inv_pos.mpr hB) (hstate n hn)
  have hvX (n : Point d₀) (hn : n ∈ Metric.ball ν₀ δ) (hnu : ‖n‖ = 1)
      (hact : activeModes R n = J) :
      v n = (forwardGraph (ballOps L R J n).generator).inverse (h n) := by
    have hspec : ∀ j ∈ J, project n (phaseFreq j) ≠ 0 := by
      intro j hj
      have hj' : j ∈ activeModes R n := hact.symm ▸ hj
      exact (Finset.mem_filter.mp hj').2
    obtain ⟨K, hK, hd⟩ := ball_dissipative hL hell hnu (nonzeroModes_subset _ _) hspec
    have h' := forward_unique hK hd (z := Z n) (fun t => by
      have hAeq : (o n).generator = (ballOps L R J n).generator := by simp only [o, unitNormal_unit hnu]
      rw [← hAeq]
      exact evolve_deriv (o n).generator (v n, h n) t) (hZ₀ n hn)
    have hz0 : Z n 0 = (v n, h n) := evolve_zero _ _
    rw [hz0] at h'
    change h n = (forwardGraph (ballOps L R J n).generator) (v n) at h'
    rw [h', ((forward_facts hK hd).2.2.1 (v n)).1]
  have hbaseh : h ν₀ = ι₀ (X ν₀ (f ν₀)) := by simp only [h, hH0, zero_apply, add_zero]
  have hbaseinv (u : V) : (ballOps L R J ν₀).generator (ι₀ u + P ν₀ u, ι₀ (X ν₀ u)) =
      (ι₀ (g ν₀ u) + P ν₀ (g ν₀ u), ι₀ (X ν₀ (g ν₀ u))) := by
    simpa only [hnν, hH0, zero_apply, add_zero] using (hfast ν₀ hνδ).2.2.1 u
  have hbasep (u : V) : π₀ (P ν₀ u) = 0 := (hfast ν₀ hνδ).2.1 u |>.1
  have hhbase : h₀ ν₀ = h ν₀ := by
    rw [hbaseh, hF _ hνδ]
    simpa only [h₀, hnν] using datum_at_pole_supported (R := R) L k x
  have hxF : X ν₀ (f ν₀) = neumannDatum (R := R) F ν₀ L x := by
    rw [hF _ hνδ]
    change π₀ (neumannDatum (R := R) J (unitNormal ν₀) L x) = _
    rw [hnν, datum_restrict]
  have hZbase : Z ν₀ = evolve (ballOps L R J ν₀).generator (ι₀ (f ν₀) + P ν₀ (f ν₀), ι₀ (X ν₀ (f ν₀))) := by
    change evolve (ballOps L R J (unitNormal ν₀)).generator (v ν₀, h ν₀) = _
    rw [hnν, hbaseh]
  have hZbase₀ := hZ₀ ν₀ hνδ
  rw [hZbase] at hZbase₀
  obtain ⟨hpair, hFlux⟩ := neumann_at_pole L k x hL hell hν (P ν₀) (X ν₀) (g ν₀)
    (f ν₀) hbaseinv hbasep hxF hZbase₀
  let S := fun s => (ι₀ + P s).prod ((ι₀).comp (X s) + H s)
  let C := fun s => ‖S s‖ * B * ‖f s‖
  have hSn : ContinuousAt (fun s => ‖S s‖) ν₀ :=
    continuousAt_frame_norm ι₀ (hP.contDiffAt hnδ).continuousAt
      (hH.contDiffAt hnδ).continuousAt (hX.contDiffAt hnδ).continuousAt
  have hC : ContinuousAt C ν₀ := (hSn.mul continuousAt_const).mul hf.continuousAt.norm
  refine ⟨δ, B, v, h, C, hδ, hB, hh₀.differentiableAt (by simp), hv.differentiableAt (by simp),
    hh.differentiableAt (by simp), ?_, hhbase, hvX, ?_, hC, hstate, ?_⟩
  · intro n hn
    change π₀ (h₀ n - (ι₀ (X n (f n)) + H n (f n))) = 0
    rw [map_sub, map_add, fast_restrict_include ν₀, (hfast n hn).2.1 (f n) |>.2,
      add_zero, hF _ hn, sub_self]
  · intro y
    simpa only [hnν, v] using hpair y
  · intro t
    change (ballOps L R J (unitNormal ν₀)).flux (Z ν₀ t) = _
    rw [hnν, hZbase]
    exact hFlux t

public theorem fast_neumann_data (x : PhaseSeq d₀ (PhaseGrad d₀ m))
    (hL : PhaseAccretive ell M L) (hell : 0 < ell) (hk : k ≠ 0) :
    let h₀ := fun n => neumannDatum (R := R) J (unitNormal n) L x
    ∃ (δ : ℝ) (v h : Point d₀ → U), 0 < δ ∧
      DifferentiableAt ℝ h₀ ν₀ ∧ DifferentiableAt ℝ v ν₀ ∧ DifferentiableAt ℝ h ν₀ ∧
      (∀ n ∈ Metric.ball ν₀ δ, π₀ (h₀ n - h n) = 0) ∧ h₀ ν₀ = h ν₀ ∧
      (∀ n ∈ Metric.ball ν₀ δ, ‖n‖ = 1 → activeModes R n = J →
        v n = (forwardGraph (ballOps L R J n).generator).inverse (h n)) ∧
      (∀ y : PhaseSeq d₀ (PhaseGrad d₀ m),
        inner ℂ y (ballGradient L R ν₀ x) =
          inner ℂ (neumannDatum (R := R) J (unitNormal ν₀) L y) (v ν₀)) ∧
      ∀ (w₀ : Point d₀), ‖w₀‖ = 1 → inner ℝ ν₀ w₀ = 0 →
        ∀ c (hc : c ∈ slowIndices R k),
        let j : J := ⟨c • k, slowModes_subset R ν₀ (slow_indices_mem hk hc)⟩
        Tendsto (fun r : ℝ => r⁻¹ • (h₀ (nearPoint ν₀ w₀ r) - h (nearPoint ν₀ w₀ r)) j)
          (𝓝[>] 0) (𝓝 (‖phaseFreq (c • k)‖ • (Complex.I • phaseContract (slowFreq c w₀)
            (ballCurrent L R ν₀ x (c • k))))) := by
  dsimp only
  obtain ⟨δ, B, v, h, C, hδ, hB, hf, hv, hh, hres, hpole, hgraph, hp, hC, hstate, hFlux⟩ :=
    neumann_local L k x hL hell hk
  obtain ⟨_, hA, hQ⟩ := layer_smooth_at (R := R) (direction_unit hk) L hell hL
  refine ⟨δ, v, h, hδ, hf, hv, hh, hres, hpole, hgraph, hp, ?_⟩
  exact neumann_residual_limit L k x hk hδ hB v h C hC hQ.continuousAt
    (continuousAt_evolve hA.continuousAt (hv.continuousAt.prodMk hh.continuousAt)) hstate hFlux

end BoundaryLayers.BallSlope
