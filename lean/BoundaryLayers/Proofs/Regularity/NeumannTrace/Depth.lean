/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.RationalLimit.NeumannEnergy
public import BoundaryLayers.Proofs.Regularity.BallExact.Modal
import all BoundaryLayers.Proofs.Regularity.RationalLimit.NeumannCompare
import all BoundaryLayers.Proofs.Regularity.RationalLimit.Compare
import BoundaryLayers.Proofs.Regularity.RationalLimit.Weighted
import BoundaryLayers.Proofs.Regularity.RationalLimit.Geometry
import BoundaryLayers.Proofs.Regularity.RationalLimit.Integrability
public import BoundaryLayers.Proofs.Regularity.RationalLimit.TailCalculus
import all BoundaryLayers.Proofs.Regularity.KernelTools.Synthesis
import BoundaryLayers.Proofs.Regularity.SlowSolution.ModalSlice
import all BoundaryLayers.Proofs.Phase.SignedWeightedBoundaryEnergy.EnergyCore
import all BoundaryLayers.Proofs.Lift.TailEnergy.TailAux

/-! Depth convergence of the finite Neumann gradients at a rational normal. -/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace BoundaryLayers.NeumannTrace

open RationalLimit BallExact BallLimit

variable {d m : ℕ}

@[expose] public def finiteGradient
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (R : ℕ) (n : Point d) (x : PhaseSeq d (PhaseGrad d m)) (t : ℝ) : PhaseSeq d (PhaseGrad d m) :=
  arrayExtend (modeBall d R) _ ((ballOps L R (activeModes R n) n).gradient (ballFluxState L R n x t))

private theorem gradient_memLp
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    {ell M : ℝ} (hell : 0 < ell) (hL : PhaseAccretive ell M L)
    (R : ℕ) {n : Point d} (hn : ‖n‖ = 1) (x : PhaseSeq d (PhaseGrad d m)) :
    MemLp (finiteGradient L R n x) 2 depthMeasure :=
  ((arrayExtend (modeBall d R) _).comp (finiteOps L R n).gradient).comp_memLp'
    (neumann_state_regular L R n hell hL.2 hn x).2.2

public theorem gradient_mode_compare {A : Coeff d m}
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    {ε M : ℝ} (hell : 0 < ε) (hacc : PhaseAccretive ε M L)
    (hA : SmoothCoefficients A) (hL : PhaseKernelRep A 1 0 L)
    {n : Point d} (hn : ‖n‖ = 1) {w : Fin d → Fin d → Field d m} (hw : ∀ i j, TorusSmooth (w i j))
    {v : LiftFunction d m} (hv : NeumannLift A n (liftTangentDatum n w) v)
    (x : PhaseSeq d (PhaseGrad d m)) (hx : ∀ j, x j = tangentArray n w j)
    (j : PhaseMode d) :
    MemLp (fun t => phaseE n v t j) 2 depthMeasure ∧
      (∀ R, MemLp (fun t => finiteGradient L R n x t j) 2 depthMeasure) ∧
      Tendsto (fun R => ∫ t in Ioi (0 : ℝ),
        ‖finiteGradient L R n x t j - phaseE n v t j‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨E, Q, hEL, hQL, hE, hQ, hQE⟩ := exact_spectra L hA hL hn hv.1 hv.2.1
  have hEj : MemLp (fun t => phaseE n v t j) 2 depthMeasure := by
    apply (eval_mem hEL j).ae_eq
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    exact hE t ht j
  refine ⟨hEj, fun R => eval_mem (gradient_memLp L hell hacc R hn x) j, ?_⟩
  have htail := (tail_limit hEL).const_mul (‖L‖ ^ 2 / ε ^ 2)
  simp only [mul_zero] at htail
  refine squeeze_zero' (Eventually.of_forall fun R => integral_nonneg fun t => sq_nonneg _) ?_ htail
  filter_upwards [eventually_ball j] with R hj
  let k : modeBall d R := ⟨j, hj⟩
  let o := finiteOps L R n
  let z := ballFluxState L R n x
  let P := arrayRestrict (modeBall d R) (PhaseGrad d m)
  let e := fun t => o.gradient (z t) - P (E t)
  obtain ⟨hs, hd, hm⟩ := neumann_state_regular L R n hell hacc.2 hn x
  have he : MemLp e 2 depthMeasure := (o.gradient.comp_memLp' hm).sub (P.comp_memLp' hEL)
  have hpoint : (fun t => e t k) =ᵐ[depthMeasure]
      (fun t => finiteGradient L R n x t j - phaseE n v t j) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    change (o.gradient (z t) - P (E t)) k = _ - _
    rw [PiLp.sub_apply, restrict_at, hE t ht, finiteGradient, extend_at _ k]
  have ha := (compare_depth L hA hn hv.1 hv.2.1 hell hacc.2 hEL hQL hE hQ hQE R hs hd hm
    (Or.inr (neumann_state_face L R n hw hv x hx))).1
  change squareIntegral (fun t => finiteGradient L R n x t j - phaseE n v t j) ≤ _
  rw [← norm_sq_integral_congr hpoint]
  exact (modal_square_le he k).trans ha

private theorem grad_le_flux
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    {ell M : ℝ} (hell : 0 < ell) (hacc : PhaseAccretive ell M L)
    (R : ℕ) (n : Point d) (x : PhaseSeq d (PhaseGrad d m)) (t : ℝ) :
    ‖finiteGradient L R n x t‖ ≤ ell⁻¹ * ‖ballNeumannFlux L R n x t‖ := by
  let B := modeBall d R
  let o := ballOps L R (activeModes R n) n
  let g := o.gradient (ballFluxState L R n x t)
  let q := o.flux (ballFluxState L R n x t)
  change ‖arrayExtend B _ g‖ ≤ ell⁻¹ * ‖arrayExtend B _ q‖
  rw [norm_extend, norm_extend, ← div_eq_inv_mul, le_div_iff₀ hell]
  by_cases hg : g = 0
  · simp [hg]
  have hb := coeffB_accretive hacc.2 B g
  have hinner := (Complex.re_le_norm _).trans (norm_inner_le_norm g q)
  have hc := hb.trans hinner
  rw [pow_two, ← mul_assoc, mul_comm ell ‖g‖, mul_assoc] at hc
  simpa only [mul_comm ell ‖g‖] using (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hg)).mp hc

private theorem finite_gradient_depth {A : Coeff d m}
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    {ell ε M : ℝ} (hell : 0 < ε) (hacc : PhaseAccretive ε M L)
    (hA : SmoothCoefficients A) (he : Elliptic ell A) (hL : PhaseKernelRep A 1 0 L)
    {k : PhaseMode d} (hk : k ≠ 0) {w : Fin d → Fin d → Field d m} (hw : ∀ i j, TorusSmooth (w i j))
    (x : PhaseSeq d (PhaseGrad d m)) (hx : ∀ j, x j = tangentArray (direction k) w j) :
    ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧ ∀ (R : ℕ) (j : PhaseMode d) (s : ℝ), 0 ≤ s →
      (∫ t in Ioi s, ‖finiteGradient L R (direction k) x t j‖ ^ 2) ≤ C * Real.exp (-(κ * s)) := by
  let n := direction k
  obtain ⟨C, κ, hC, hκ, hb⟩ := neumann_mode_energy L hA he hL hk hw x hx (d + 2)
  let W := fun j : PhaseMode d => ((1 + ‖lattice j‖) ^ (d + 2))⁻¹
  have hW : Summable W := KernelTools.summable_weight_inv d
  refine ⟨ε⁻¹ ^ 2 * C * ∑' j, W j, κ, by positivity, hκ, ?_⟩
  intro R j s hs
  let B := modeBall d R
  let o := ballOps L R (activeModes R n) n
  let q := fun t => o.flux (ballFluxState L R n x t)
  have hq (t : ℝ) :
      ‖ballNeumannFlux L R n x t‖ ^ 2 = ∑ i : B, ‖q t i‖ ^ 2 := by
    change ‖arrayExtend B _ (q t)‖ ^ 2 = _
    rw [norm_extend, PiLp.norm_sq_eq_of_L2]
  have hi (i : B) : IntegrableOn (fun t => ‖q t i‖ ^ 2) (Ioi s) := by
    have hm := (neumann_state_regular L R n hell hacc.2 (direction_norm hk) x).2.2
    have h := ((PiLp.proj (𝕜 := ℂ) 2 _ i).comp o.flux).comp_memLp' hm
    have hh : IntegrableOn (fun t => ‖q t i‖ ^ 2) (Ioi (0 : ℝ)) :=
      h.integrable_norm_pow (by norm_num)
    exact hh.mono_set (Ioi_subset_Ioi hs)
  have hj0 : IntegrableOn (fun t => ‖finiteGradient L R n x t j‖ ^ 2) (Ioi (0 : ℝ)) :=
    (eval_mem (gradient_memLp L hell hacc R (direction_norm hk) x) j).integrable_norm_pow (by norm_num)
  have hj := hj0.mono_set (Ioi_subset_Ioi hs)
  calc
    _ ≤ ∫ t in Ioi s, ε⁻¹ ^ 2 * ∑ i : B, ‖q t i‖ ^ 2 := by
      refine integral_mono hj ((integrable_finsetSum _ (fun i _ => hi i)).const_mul _) fun t => ?_
      rw [← hq, ← mul_pow]
      apply pow_le_pow_left₀ (norm_nonneg _) ((lp.norm_apply_le_norm two_ne_zero _ j).trans
        (grad_le_flux L hell hacc R n x t))
    _ = ε⁻¹ ^ 2 * ∑ i : B, ∫ t in Ioi s, ‖q t i‖ ^ 2 := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]
    _ ≤ ε⁻¹ ^ 2 * ∑ i : B, C * W i.val * Real.exp (-(κ * s)) := by
      gcongr with i
      have h := hb R i.val s hs
      have heq (t : ℝ) : q t i = ballNeumannFlux L R n x t i.val :=
        (extend_at (q t) i).symm
      simp_rw [heq]
      refine h.trans ?_
      change C * W i.val ^ 2 * _ ≤ _
      gcongr
      have hW0 : 0 ≤ W i.val := by dsimp [W]; positivity
      have hW1 : W i.val ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
      simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hW1 hW0
    _ = ε⁻¹ ^ 2 * C * (∑ i : B, W i.val) * Real.exp (-(κ * s)) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      ring
    _ ≤ _ := by
      rw [Finset.sum_coe_sort]
      gcongr
      exact hW.sum_le_tsum B (fun _ _ => by positivity)



public theorem gradient_integral_limit {A : Coeff d m}
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    {ell ε M : ℝ} (hell : 0 < ε) (hacc : PhaseAccretive ε M L)
    (hA : SmoothCoefficients A) (he : Elliptic ell A) (hL : PhaseKernelRep A 1 0 L)
    {k : PhaseMode d} (hk : k ≠ 0) {w : Fin d → Fin d → Field d m} (hw : ∀ i j, TorusSmooth (w i j))
    {v : LiftFunction d m} (hv : NeumannLift A (direction k) (liftTangentDatum (direction k) w) v)
    (x : PhaseSeq d (PhaseGrad d m)) (hx : ∀ j, x j = tangentArray (direction k) w j)
    (j : PhaseMode d) :
    let n := direction k
    let F := fun t => phaseRotation n j t • phaseE n v t j
    let G := fun R t => phaseRotation n j t • finiteGradient L R n x t j
    IntegrableOn F (Ioi 0) ∧ (∀ R, IntegrableOn (G R) (Ioi 0)) ∧
      Tendsto (fun R => ∫ t in Ioi (0 : ℝ), G R t) atTop (𝓝 (∫ t in Ioi (0 : ℝ), F t)) := by
  intro n F G
  obtain ⟨hf, hg, hcmp⟩ := gradient_mode_compare L hell hacc hA hL (direction_norm hk) hw hv x hx j
  obtain ⟨C, κ, hC, hκ, hdec⟩ := finite_gradient_depth L hell hacc hA he hL hk hw x hx
  have hρ := (continuous_phaseRotation n j).aestronglyMeasurable
    (μ := volume.restrict (Ioi (0 : ℝ)))
  have hF : MemLp F 2 depthMeasure :=
    hf.norm.mono' (hρ.smul hf.aestronglyMeasurable)
      (Eventually.of_forall fun t => by simp only [F, norm_smul, norm_phaseRotation, one_mul, n, le_refl])
  have hG (R : ℕ) : MemLp (G R) 2 depthMeasure :=
    (hg R).norm.mono' (hρ.smul (hg R).aestronglyMeasurable)
      (Eventually.of_forall fun t => by simp only [G, norm_smul, norm_phaseRotation, one_mul, n, le_refl])
  have hdec' (R : ℕ) (s : ℝ) (hs : 0 ≤ s) :
      (∫ t in Ioi s, ‖G R t‖ ^ 2) ≤ C * Real.exp (-(κ * s)) := by
    simpa only [G, norm_smul, norm_phaseRotation, one_mul] using hdec R j s hs
  have hdiff : Tendsto (fun R => ∫ t in Ioi (0 : ℝ), ‖G R t - F t‖ ^ 2) atTop (𝓝 0) := by
    simpa only [G, F, ← smul_sub, norm_smul, norm_phaseRotation, one_mul] using hcmp
  obtain ⟨hFi, _, hlim⟩ := tendsto_integral_depth hF hG hC hκ hdec' hdiff
  exact ⟨hFi, fun R => (integrable_depth_tail (hG R) hC hκ (hdec' R) 0 le_rfl).1, hlim⟩

private theorem tendsto_zero_of_depth_memLp {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {a : E} (hf : MemLp f 2 depthMeasure) (ha : Tendsto f atTop (𝓝 a)) : a = 0 := by
  by_contra! hn
  have hpos := norm_pos_iff.mpr hn
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (ha.norm.eventually (eventually_gt_nhds (show ‖a‖ / 2 < ‖a‖ by linarith)))
  let S := max T 0
  have h0 : IntegrableOn (fun t => ‖f t‖ ^ 2) (Ioi (0 : ℝ)) := hf.integrable_norm_pow (by norm_num)
  have h := h0.mono_set (Ioi_subset_Ioi (le_max_right T 0))
  have hi : IntegrableOn (fun _ : ℝ => (‖a‖ / 2) ^ 2) (Ioi S) := by
    refine h.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (by positivity) (hT t ((le_max_left T 0).trans ht.le)).le
  rcases (integrableOn_const_iff (C := (‖a‖ / 2) ^ 2)).mp hi with hz | hz
  · exact (pow_ne_zero _ (ne_of_gt (by positivity : 0 < ‖a‖ / 2))) (enorm_eq_zero.mp hz)
  · simp at hz

private theorem phase_dir_memLp {n : Point d} {A : Coeff d m} {b : Field d m} {v : LiftFunction d m}
    (hv : NeumannLift A n b v) (i : Fin d) (j : PhaseMode d) :
    MemLp (fun t => phaseSlice (fun y => fderiv ℝ v (y,t) (basis i, 0)) j) 2 depthMeasure := by
  let f := fun z => fderiv ℝ v z (basis i, 0)
  have hsm := TailAux.nearDirection hv.1.1 (basis i, 0)
  have hp := TailAux.directionPeriodic hv.1.1 hv.1.2.1 (basis i, 0)
  have hc (q : PhaseMode d) : ContinuousOn (fun t => phaseMoving 0 f t q) (Ioi 0) := by
    intro t ht
    have ht' : 0 < t := ht
    simpa only [phaseMoving, smul_zero, add_zero, f] using
      (SlowSolutionProof.phaseSlice_hasDerivAt hsm q ht'.le).continuousAt.continuousWithinAt
  obtain ⟨F, hF, hrep⟩ := moving_spectrum_mem ⟨hsm, hp⟩ (hv.2.2.2.1 i) 0 hc
  let E := lp.evalCLM ℂ (fun _ : PhaseMode d => PhaseVec (Fin m)) 2 j
  refine (E.comp_memLp' hF).ae_eq ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
  change F t j = _
  simpa only [phaseMoving, smul_zero, add_zero, f] using hrep t ht j

public theorem trace_limit_zero {n : Point d} {A : Coeff d m} {b : Field d m} {v : LiftFunction d m}
    (hv : NeumannLift A n b v) {j : PhaseMode d} (hj : j ≠ 0) {a : PhaseVec (Fin m)}
    (ha : Tendsto (fun t => phaseSlice (fun θ => v (θ,t)) j) atTop (𝓝 a)) : a = 0 := by
  have hi : ∃ i, j i ≠ 0 := by
    by_contra! hh
    exact hj (funext hh)
  obtain ⟨i, hi⟩ := hi
  have hsym : cellSymbol j (basis i) ≠ 0 := by
    unfold cellSymbol
    rw [show inner ℝ (lattice j) (basis i) = (j i : ℝ) by
      simp [basis, EuclideanSpace.inner_single_right, lattice, vec]]
    norm_num [hi, Real.pi_ne_zero]
  let L := (cellSymbol j (basis i)) • (ContinuousLinearMap.id ℂ (PhaseVec (Fin m)))
  have heq (t : ℝ) (ht : 0 ≤ t) :
      phaseSlice (fun y => fderiv ℝ v (y,t) (basis i, 0)) j =
        L (phaseSlice (fun θ => v (θ,t)) j) := by
    apply PiLp.ext
    intro α
    exact SlowSolutionProof.phaseSlice_theta_deriv hv.1.1 j ht (hv.1.2.1 t ht) α (basis i)
  have hm := phase_dir_memLp hv i j
  have hlim := ((L.continuous.tendsto _).comp ha).congr'
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => (heq t ht).symm)
  have hh := tendsto_zero_of_depth_memLp hm hlim
  exact (smul_eq_zero.mp (show cellSymbol j (basis i) • a = 0 from hh)).resolve_left hsym

end BoundaryLayers.NeumannTrace
