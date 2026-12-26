/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Phase.SmallMode
import BoundaryLayers.Proofs.Cell.Effective.Main
import BoundaryLayers.Proofs.Cell.PeriodicParts.PeriodicParts
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Lift.ForcedProfiles.Assembly
import BoundaryLayers.Proofs.Lift.TailEnergy.TailAux
import BoundaryLayers.Proofs.Phase.WeightedSpectraAndLattice.SpectrumParseval
public import BoundaryLayers.Statements.Phase.Dictionary
public import BoundaryLayers.Statements.Phase.Weights
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

open MeasureTheory Set Filter
open scoped Topology
open scoped ContDiff ENNReal

/-! NOTE §4. Normal-block estimate for the constant-coefficient probe.
The normal block is the one in AKMP L1030–1032. -/

noncomputable section

namespace BoundaryLayers

open scoped BigOperators

variable {d m : ℕ}

private theorem normal_real_bound (H : Tensor d m) (ell : ℝ)
    (hH : Elliptic ell (fun _ => H)) (n : Point d) (hn : ‖n‖ = 1)
    (x : Value m) :
    ‖x‖ ≤ ell⁻¹ * ‖vec ((normalBlock H n).mulVec fun i => x i)‖ := by
  obtain ⟨hu, hbound⟩ := CellNormalInverse.proof d m ell H hH.1
    (fun y ξ => (hH.2 y ξ).1) n hn
  have h := hbound (vec ((normalBlock H n).mulVec fun i => x i))
  change ‖vec ((normalBlock H n)⁻¹.mulVec ((normalBlock H n).mulVec
    fun i => x i))‖ ≤ _ at h
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] at h
  exact h

private theorem complex_norm_sq (x : PhaseVec (Fin m)) :
    ‖x‖ ^ 2 = ‖vec (fun i => (x i).re)‖ ^ 2 + ‖vec (fun i => (x i).im)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  change _ = (x i).re ^ 2 + (x i).im ^ 2
  ring

private theorem normal_complex_bound (H : Tensor d m) (ell : ℝ)
    (hH : Elliptic ell (fun _ => H)) (n : Point d) (hn : ‖n‖ = 1)
    (x : PhaseVec (Fin m)) :
    ‖x‖ ≤ ell⁻¹ * ‖phaseContract n (phaseTensor H (phaseNormal n x))‖ := by
  let y := phaseContract n (phaseTensor H (phaseNormal n x))
  have hre : vec (fun i => (y i).re) =
      vec ((normalBlock H n).mulVec fun i => (x i).re) := by
    ext α
    simp only [y, phaseContract, phaseTensor, phaseNormal, PiLp.toLp_apply,
      Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, vec, Matrix.mulVec, dotProduct, normalBlock, Matrix.of_apply]
    simp only [Finset.sum_mul, Finset.mul_sum]
    conv_lhs =>
      enter [2, i]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro β _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have him : vec (fun i => (y i).im) =
      vec ((normalBlock H n).mulVec fun i => (x i).im) := by
    ext α
    simp only [y, phaseContract, phaseTensor, phaseNormal, PiLp.toLp_apply,
      Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, vec, Matrix.mulVec, dotProduct, normalBlock, Matrix.of_apply]
    simp only [Finset.sum_mul, Finset.mul_sum]
    conv_lhs =>
      enter [2, i]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro β _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hr := normal_real_bound H ell hH n hn (vec fun i => (x i).re)
  have hi := normal_real_bound H ell hH n hn (vec fun i => (x i).im)
  change ‖vec (fun i => (x i).re)‖ ≤ ell⁻¹ * ‖vec ((normalBlock H n).mulVec fun i => (x i).re)‖ at hr
  rw [← hre] at hr
  change ‖vec (fun i => (x i).im)‖ ≤ ell⁻¹ * ‖vec ((normalBlock H n).mulVec fun i => (x i).im)‖ at hi
  rw [← him] at hi
  have hell := hH.1
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide)
  · positivity
  · rw [complex_norm_sq, mul_pow, complex_norm_sq y, mul_add]
    exact add_le_add (by rw [← mul_pow]; gcongr) (by rw [← mul_pow]; gcongr)

private theorem phaseNormal_norm (b : Point d) (x : PhaseVec (Fin m)) :
    ‖phaseNormal b x‖ = ‖b‖ * ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_mul]
  simp only [phaseNormal, PiLp.toLp_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs, Finset.mul_sum]

private theorem phaseContract_norm_le (b : Point d) (e : PhaseGrad d m) :
    ‖phaseContract b e‖ ≤ ‖b‖ * ‖e‖ := by
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq e,
    EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm (s := Finset.univ),
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro α _
  change ‖∑ i : Fin d, (b i : ℂ) * e (i, α)‖ ^ 2 ≤ _
  have h := norm_sum_le (Finset.univ : Finset (Fin d)) (fun i => (b i : ℂ) * e (i, α))
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h
  calc
    _ ≤ (∑ i : Fin d, |b i| * ‖e (i, α)‖) ^ 2 := by gcongr
    _ ≤ _ := by
      simpa only [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq
        (Finset.univ : Finset (Fin d)) (fun i => |b i|) (fun i => ‖e (i, α)‖)

private theorem phaseTensor_norm_le (H : Tensor d m) (M : ℝ) (hM : 0 ≤ M)
    (hb : CoefficientBound 0 M (fun _ => H)) (e : PhaseGrad d m) :
    ‖phaseTensor H e‖ ≤ ((d * m : ℕ) : ℝ) * M * ‖e‖ := by
  have hentry (a b : Fin d × Fin m) : |H a.1 b.1 a.2 b.2| ≤ M := by
    have h := hb 0 (by simp) 0 (by simp [cell]) a.1 b.1 a.2 b.2
    simpa [Real.norm_eq_abs] using h
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, mul_pow]
  have hrow (a : Fin d × Fin m) :
      ‖phaseTensor H e a‖ ^ 2 ≤ ((d * m : ℕ) : ℝ) * M ^ 2 * ‖e‖ ^ 2 := by
    have h := norm_sum_le (Finset.univ : Finset (Fin d × Fin m))
      (fun b => (H a.1 b.1 a.2 b.2 : ℂ) * e b)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h
    calc
      _ = ‖∑ b : Fin d × Fin m, (H a.1 b.1 a.2 b.2 : ℂ) * e b‖ ^ 2 := by
        simp [phaseTensor, Fintype.sum_prod_type]
      _ ≤ (∑ b : Fin d × Fin m, |H a.1 b.1 a.2 b.2| * ‖e b‖) ^ 2 := by gcongr
      _ ≤ (∑ b : Fin d × Fin m, |H a.1 b.1 a.2 b.2| ^ 2) * ‖e‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq e]
        exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ _ := by
        gcongr
        calc
          _ ≤ ∑ _b : Fin d × Fin m, M ^ 2 := by
            exact Finset.sum_le_sum fun b _ => by gcongr; exact hentry a b
          _ = _ := by simp
  calc
    _ ≤ ∑ _a : Fin d × Fin m, ((d * m : ℕ) : ℝ) * M ^ 2 * ‖e‖ ^ 2 :=
      Finset.sum_le_sum fun a _ => hrow a
    _ = _ := by simp; ring

private theorem contract_normal (a b : Point d) (x : PhaseVec (Fin m)) :
    phaseContract a (phaseNormal b x) = (inner ℝ a b) • x := by
  ext α
  simp only [phaseContract, phaseNormal, PiLp.toLp_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, WithLp.ofLp_smul, Pi.smul_apply, Complex.real_smul]
  simp only [Complex.ofReal_sum, Finset.sum_mul, Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem contract_sub_smul (a : Point d) (z : ℂ) (x y : PhaseGrad d m) :
    phaseContract a (z • x - y) = z • phaseContract a x - phaseContract a y := by
  ext α
  simp only [phaseContract, PiLp.toLp_apply, WithLp.ofLp_sub, Pi.sub_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem probe_gradient_controls (n b : Point d) (hn : ‖n‖ = 1)
    (hbn : inner ℝ n b = 0) (x y : PhaseVec (Fin m)) :
    let e := Complex.I • phaseNormal b x - phaseNormal n y
    ‖b‖ * ‖x‖ ≤ ‖e‖ ∧ ‖y‖ ≤ ‖e‖ := by
  dsimp
  have hnb : inner ℝ b n = 0 := by rw [real_inner_comm, hbn]
  have hnn : inner ℝ n n = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have hbb : inner ℝ b b = ‖b‖ ^ 2 := real_inner_self_eq_norm_sq _
  have hc := phaseContract_norm_le n (Complex.I • phaseNormal b x - phaseNormal n y)
  rw [contract_sub_smul, contract_normal, contract_normal, hbn, hnn, zero_smul,
    smul_zero, one_smul, zero_sub, norm_neg, hn, one_mul] at hc
  refine ⟨?_, hc⟩
  have hd := phaseContract_norm_le b (Complex.I • phaseNormal b x - phaseNormal n y)
  rw [contract_sub_smul, contract_normal, contract_normal, hbb, hnb, zero_smul,
    sub_zero, norm_smul, Complex.norm_I, one_mul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)] at hd
  by_cases hb : ‖b‖ = 0
  · simp [hb]
  · have hp : 0 < ‖b‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hb)
    apply le_of_mul_le_mul_left _ hp
    simpa only [pow_two, mul_assoc] using hd

private theorem tensor_sub_smul (H : Tensor d m) (z : ℂ) (x y : PhaseGrad d m) :
    phaseTensor H (z • x - y) = z • phaseTensor H x - phaseTensor H y := by
  ext a
  simp only [phaseTensor, PiLp.toLp_apply, WithLp.ofLp_sub, Pi.sub_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro β _
  ring

private theorem probe_gradient_derivative_bound (H : Tensor d m) (ell M : ℝ)
    (hH : Elliptic ell (fun _ => H)) (hM : 0 ≤ M)
    (hbound : CoefficientBound 0 M (fun _ => H)) (n b : Point d)
    (hn : ‖n‖ = 1) (hbn : inner ℝ n b = 0) (x y z : PhaseVec (Fin m))
    :
    let e := Complex.I • phaseNormal b x - phaseNormal n y
    let e' := Complex.I • phaseNormal b y - phaseNormal n z
    Complex.I • phaseContract b (phaseTensor H e) = phaseContract n (phaseTensor H e') →
    ‖e'‖ ≤ (1 + 2 * ell⁻¹ * ((d * m : ℕ) : ℝ) * M) * ‖b‖ * ‖e‖ := by
  intro e e' heq
  let K := ((d * m : ℕ) : ℝ) * M
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hell := hH.1
  have hy : ‖y‖ ≤ ‖e‖ := (probe_gradient_controls n b hn hbn x y).2
  have heq' : phaseContract n (phaseTensor H (phaseNormal n z)) =
      Complex.I • phaseContract n (phaseTensor H (phaseNormal b y)) -
      Complex.I • phaseContract b (phaseTensor H e) := by
    dsimp [e'] at heq
    rw [tensor_sub_smul H Complex.I (phaseNormal b y) (phaseNormal n z), contract_sub_smul n] at heq
    exact eq_sub_of_add_eq (by rw [add_comm, heq, sub_add_cancel])
  have hnz := normal_complex_bound H ell hH n hn z
  rw [heq'] at hnz
  have hfirst : ‖phaseContract n (phaseTensor H (phaseNormal b y))‖ ≤ K * ‖b‖ * ‖e‖ := by
    calc
      _ ≤ ‖n‖ * ‖phaseTensor H (phaseNormal b y)‖ := phaseContract_norm_le _ _
      _ ≤ K * ‖b‖ * ‖e‖ := by
        rw [hn, one_mul]
        apply (phaseTensor_norm_le H M hM hbound _).trans
        rw [phaseNormal_norm, ← mul_assoc]
        gcongr
  have hsecond : ‖phaseContract b (phaseTensor H e)‖ ≤ K * ‖b‖ * ‖e‖ := by
    calc
      _ ≤ ‖b‖ * ‖phaseTensor H e‖ := phaseContract_norm_le _ _
      _ ≤ _ := by
        rw [mul_comm K ‖b‖, mul_assoc]
        gcongr
        exact phaseTensor_norm_le H M hM hbound e
  have hz : ‖z‖ ≤ ell⁻¹ * (2 * K * ‖b‖ * ‖e‖) := by
    apply hnz.trans
    gcongr
    apply (norm_sub_le _ _).trans
    rw [norm_smul, norm_smul, Complex.norm_I, one_mul, one_mul]
    linarith
  calc
    ‖e'‖ ≤ ‖Complex.I • phaseNormal b y‖ + ‖phaseNormal n z‖ := norm_sub_le _ _
    _ = ‖b‖ * ‖y‖ + ‖z‖ := by rw [norm_smul, Complex.norm_I, one_mul, phaseNormal_norm,
      phaseNormal_norm, hn, one_mul]
    _ ≤ ‖b‖ * ‖e‖ + ell⁻¹ * (2 * K * ‖b‖ * ‖e‖) := by gcongr
    _ = _ := by dsimp [K]; ring

private def realProbeDatum (k : PhaseMode d) (β : PhaseVec (Fin m)) :
    Field d m := fun y => vec fun α => 2 * (cellCharacter k y * β α).re

private theorem realProbeDatum_smooth (k : PhaseMode d) (β : PhaseVec (Fin m)) :
    TorusSmooth (realProbeDatum k β) := by
  have hk := (TorusCharacterCalc.proof d k).1
  constructor
  · apply (PiLp.contDiff_toLp (p := 2)).comp
    apply contDiff_pi.mpr
    intro α
    exact contDiff_const.mul (Complex.reCLM.contDiff.comp (hk.1.mul contDiff_const))
  · intro y z
    unfold realProbeDatum
    rw [hk.2 y z]

private theorem average_char_product (j k : PhaseMode d) :
    average (fun y => cellCharacter (-j) y * cellCharacter k y) =
      if j = k then 1 else 0 := by
  classical
  have h := (orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin d))) j k
  rw [UnitAddTorus.mFourierLp, UnitAddTorus.mFourierLp, ContinuousMap.inner_toLp] at h
  simp only [← UnitAddTorus.mFourier_neg] at h
  unfold average cellCharacter
  change (∫ x, UnitAddTorus.mFourier k x * UnitAddTorus.mFourier (-j) x
    ∂(Measure.pi fun _ : Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle))) = _ at h
  have hvol : (Measure.pi fun _ : Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle)) =
      (volume : Measure (UnitAddTorus (Fin d))) := by
    change Measure.pi _ = Measure.pi _
    congr 1
    funext i
    exact (by simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := 1)).symm)
  rw [hvol] at h
  rw [← (TorusQuotientMeasure.proof d).1.map_eq] at h
  rw [integral_map (μ := torus d) (f := fun x => UnitAddTorus.mFourier k x * UnitAddTorus.mFourier (-j) x) (TorusQuotientMeasure.proof d).1.measurable.aemeasurable
    ((UnitAddTorus.mFourier k).continuous.mul (UnitAddTorus.mFourier (-j)).continuous).aestronglyMeasurable] at h
  simpa only [mul_comm] using h

private theorem char_product_integrable (j k : PhaseMode d) (c : ℂ) :
    Integrable (fun y => (cellCharacter (-j) y * cellCharacter k y) * c) (torus d) := by
  have hj := (TorusCharacterCalc.proof d (-j)).1
  have hk := (TorusCharacterCalc.proof d k).1
  have hs : TorusSmooth (fun y => (cellCharacter (-j) y * cellCharacter k y) * c) :=
    ⟨(hj.1.mul hk.1).mul contDiff_const, fun y z => by dsimp; rw [hj.2 y z, hk.2 y z]⟩
  exact ((TorusSmoothData.proof d _ hs).1 []).2

private theorem realProbeDatum_coeff (k j : PhaseMode d) (β : PhaseVec (Fin m)) (α : Fin m) :
    phaseSlice (realProbeDatum k β) j α =
      (if j = k then β α else 0) + (if j = -k then star (β α) else 0) := by
  classical
  change cellCoeff (fun y => ((2 * (cellCharacter k y * β α).re : ℝ) : ℂ)) j = _
  unfold cellCoeff
  have hpoint (y : Point d) :
      cellCharacter (-j) y * ((2 * (cellCharacter k y * β α).re : ℝ) : ℂ) =
        (cellCharacter (-j) y * cellCharacter k y) * β α +
        (cellCharacter (-j) y * cellCharacter (-k) y) * star (β α) := by
    have hneg : cellCharacter (-k) y = star (cellCharacter k y) :=
      UnitAddTorus.mFourier_neg
    rw [hneg]
    rw [← Complex.add_conj]
    rw [map_mul]
    simp only [starRingEnd_apply]
    ring
  simp_rw [hpoint]
  unfold average
  rw [integral_add (char_product_integrable j k _) (char_product_integrable j (-k) _),
    integral_mul_const, integral_mul_const]
  change average (fun y => cellCharacter (-j) y * cellCharacter k y) * β α +
    average (fun y => cellCharacter (-j) y * cellCharacter (-k) y) * star (β α) = _
  rw [average_char_product, average_char_product]
  split_ifs <;> simp

private theorem mode_ne_neg {k : PhaseMode d} (hk : k ≠ 0) : k ≠ -k := by
  intro h
  apply hk
  funext i
  have hi := congrFun h i
  change k i = -(k i) at hi
  change k i = 0
  omega

private theorem datum_coeff_self (k : PhaseMode d) (hk : k ≠ 0) (β : PhaseVec (Fin m)) :
    phaseSlice (realProbeDatum k β) k = β := by
  ext α
  rw [realProbeDatum_coeff]
  simp [mode_ne_neg hk]

private theorem datum_mean_zero (k : PhaseMode d) (hk : k ≠ 0) (β : PhaseVec (Fin m)) :
    CellUnknown (realProbeDatum k β) := by
  have hs := realProbeDatum_smooth k β
  have hi : Integrable (realProbeDatum k β) (torus d) :=
    ((TorusSmoothData.proof d _ hs).1 []).2
  refine ⟨hs, hi, ?_⟩
  ext α
  change (EuclideanSpace.proj α) (average (realProbeDatum k β)) = 0
  rw [average, ← (EuclideanSpace.proj α).integral_comp_comm hi]
  have h := realProbeDatum_coeff k 0 β α
  have hneg : (0 : PhaseMode d) ≠ -k := by simpa using hk
  simp only [ite_eq_right (Ne.symm hk), ite_eq_right hneg, add_zero] at h
  change cellCoeff (fun y => (realProbeDatum k β y α : ℂ)) 0 = 0 at h
  simp only [cellCoeff, neg_zero, cellCharacter, UnitAddTorus.mFourier_zero,
    ContinuousMap.one_apply, one_mul, average] at h
  have hreal := congrArg Complex.re h
  have hc : Integrable (fun y => (realProbeDatum k β y α : ℂ)) (torus d) :=
    by exact Complex.ofRealCLM.integrable_comp ((EuclideanSpace.proj (𝕜 := ℝ) α).integrable_comp hi)
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hc] at hreal
  exact hreal

private theorem constant_coeff_smooth (H : Tensor d m) :
    SmoothCoefficients (fun _ => H) := ⟨fun _ _ => rfl, fun _ _ _ _ => contDiff_const⟩

private theorem constant_coeff_bound (H : Tensor d m) (M : ℝ) (hM : 0 ≤ M)
    (h : CoefficientBound 0 M (fun _ => H)) (r : ℕ) :
    CoefficientBound r M (fun _ => H) := by
  intro j hj y hy i l α β
  cases j with
  | zero => exact h 0 (by simp) y hy i l α β
  | succ j => simp [iteratedFDeriv_succ_const, hM]

private theorem zero_flux_data : LiftFluxData (0 : Fin d → LiftFunction d m) := by
  refine fun i => ⟨⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩, fun _ _ _ _ => rfl,
    fun r => ?_⟩
  change MemLp (iteratedFDeriv ℝ r (fun _ : Point d × ℝ => (0 : Value m))) 2 (cylinderMeasure d)
  rw [iteratedFDeriv_fun_zero]
  exact MemLp.zero' (α := Point d × ℝ) (ε := (Point d × ℝ) [×r]→L[ℝ] Value m)
    (p := 2) (μ := cylinderMeasure d)

/-- Real lifted solutions realizing the two single-mode face data, before extracting
their Fourier coefficients. SZ17 L570–605 and L1218–1253. -/
private theorem real_probe_solutions (H : Tensor d m) (ell M : ℝ)
    (hd : 2 ≤ d) (hm : 0 < m) (hH : Elliptic ell (fun _ => H))
    (hM : 0 ≤ M) (hb : CoefficientBound 0 M (fun _ => H))
    (n : Point d) (hn : Diophantine n) (k : PhaseMode d) (hk : k ≠ 0)
    (β : PhaseVec (Fin m)) :
    ∃ vD vN : LiftFunction d m,
      DirichletLift (fun _ => H) n (realProbeDatum k β) vD ∧
      LiftClass n vN ∧ LiftEquation (fun _ => H) n vN ∧
      traceFlux (fun _ => H) n vN = realProbeDatum k (phaseP n k • β) := by
  obtain ⟨_, _, hsolve⟩ := LiftForcedSolve.proof d 0 hd m ell M hH.1 hM
  obtain ⟨vD, hD, _⟩ := hsolve (fun _ => H) hH (constant_coeff_smooth H) hb
    .dirichlet n hn.1 (by simp) (realProbeDatum k β) 0
      (realProbeDatum_smooth k β) (by simp) zero_flux_data
  obtain ⟨vN, hNclass, hNeq, _, _, hNface⟩ := LiftConormalSolve.proof d m hd hm
    (fun _ => H) ell (constant_coeff_smooth H) hH n hn
    (realProbeDatum k (phaseP n k • β)) 0 (datum_mean_zero k hk _) zero_flux_data
  refine ⟨vD, vN, ?_, hNclass, ?_, ?_⟩
  · simpa [LiftForced, DirichletLift, LiftEquation, zero_flux_data] using hD
  · simpa [LiftEquation] using hNeq
  · funext θ
    simpa [traceFlux, dataFaceFlux] using hNface θ

private def normalCLM (b : Point d) : PhaseVec (Fin m) →L[ℂ] PhaseGrad d m :=
  LinearMap.toContinuousLinearMap {
    toFun := phaseNormal b
    map_add' := by
      intro x y
      ext a
      exact mul_add _ _ _
    map_smul' := by
      intro z x
      ext a
      change (b a.1 : ℂ) * (z * x a.2) = z * ((b a.1 : ℂ) * x a.2)
      ring }

private def tensorCLM (H : Tensor d m) : PhaseGrad d m →L[ℂ] PhaseGrad d m :=
  LinearMap.toContinuousLinearMap {
    toFun := phaseTensor H
    map_add' := by
      intro x y
      ext a
      simp only [phaseTensor, PiLp.toLp_apply, WithLp.ofLp_add, Pi.add_apply,
        mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro z x
      ext a
      simp only [phaseTensor, PiLp.toLp_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro β _
      ring }

private theorem probe_gradient_hasDerivAt (n : Point d) (k : PhaseMode d)
    (u : ℝ → PhaseVec (Fin m)) (t : ℝ)
    (hu : DifferentiableAt ℝ u t) (hd : DifferentiableAt ℝ (deriv u) t) :
    HasDerivAt (phaseProbeE n k u)
      (Complex.I • phaseNormal (project n (phaseFreq k)) (deriv u t) -
        phaseNormal n (deriv (deriv u) t)) t := by
  have hb := ((normalCLM (m := m) (project n (phaseFreq k))).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hu.hasDerivAt
  have hn := ((normalCLM (m := m) n).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
  exact (hb.const_smul Complex.I).sub hn

private theorem probe_gradient_deriv_bound_at (H : Tensor d m) (ell M : ℝ)
    (hH : Elliptic ell (fun _ => H)) (hM : 0 ≤ M)
    (hb : CoefficientBound 0 M (fun _ => H)) (n : Point d) (hn : ‖n‖ = 1)
    (k : PhaseMode d) (u : ℝ → PhaseVec (Fin m)) (t : ℝ)
    (hu : DifferentiableAt ℝ u t) (hd : DifferentiableAt ℝ (deriv u) t)
    (heq : Complex.I • phaseContract (project n (phaseFreq k))
        (phaseTensor H (phaseProbeE n k u t)) =
      phaseContract n (deriv (fun t => phaseTensor H (phaseProbeE n k u t)) t)) :
    ‖deriv (phaseProbeE n k u) t‖ ≤
      (1 + 2 * ell⁻¹ * ((d * m : ℕ) : ℝ) * M) * phaseP n k * ‖phaseProbeE n k u t‖ := by
  have hder := probe_gradient_hasDerivAt n k u t hu hd
  have hq := ((tensorCLM H).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hder
  change HasDerivAt (fun t => phaseTensor H (phaseProbeE n k u t)) _ t at hq
  have hq' := hq.deriv
  change deriv _ t = phaseTensor H _ at hq'
  rw [hq'] at heq
  rw [hder.deriv]
  have horth : inner ℝ n (project n (phaseFreq k)) = 0 := by
    rw [project, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]
    ring
  exact probe_gradient_derivative_bound H ell M hH hM hb n _ hn horth
    (u t) (deriv u t) (deriv (deriv u) t) heq

private theorem phaseP_neg (n : Point d) (k : PhaseMode d) :
    phaseP n (-k) = phaseP n k := by
  have hlat : lattice (-k) = -lattice k := by ext i; exact Int.cast_neg (k i)
  have hs : project n (phaseFreq (-k)) = -project n (phaseFreq k) := by
    rw [phaseFreq, hlat, smul_neg, project, project, inner_neg_right, neg_smul, neg_sub_neg]
    simp [phaseFreq, neg_sub]
  simp only [phaseP, hs, norm_neg]

private theorem phaseP_pos (n : Point d) (hn : Diophantine n) (k : PhaseMode d) (hk : k ≠ 0) :
    0 < phaseP n k := by
  have hlat : lattice k ≠ 0 := by
    intro h
    apply hk
    funext i
    have hi := congrArg (fun x : Point d => x i) h
    change (k i : ℝ) = 0 at hi
    exact_mod_cast hi
  obtain ⟨κ, hκ, h⟩ := hn.2
  have hp : 0 < ‖project n (lattice k)‖ :=
    lt_of_lt_of_le (mul_pos hκ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hlat) _)) (h k hk)
  have hs : project n (phaseFreq k) = (2 * Real.pi) • project n (lattice k) := by
    simp [phaseFreq, project, real_inner_smul_right, smul_sub, smul_smul, mul_comm]
  rw [phaseP, hs, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  positivity

private theorem datum_coeff_norm (k j : PhaseMode d) (hk : k ≠ 0) (β : PhaseVec (Fin m)) :
    ‖phaseSlice (realProbeDatum k β) j‖ = if j = k ∨ j = -k then ‖β‖ else 0 := by
  classical
  by_cases h : j = k
  · subst j
    rw [datum_coeff_self k hk β]
    simp
  by_cases h' : j = -k
  · rw [ite_eq_left (Or.inr h')]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro α _
    rw [realProbeDatum_coeff]
    simp [h', Ne.symm (mode_ne_neg hk)]
  · rw [ite_eq_right (not_or.mpr ⟨h,h'⟩)]
    apply norm_eq_zero.mpr
    ext α
    simp [realProbeDatum_coeff, h, h']

private theorem datum_trace_energy (n : Point d) (k : PhaseMode d) (hk : k ≠ 0)
    (β : PhaseVec (Fin m)) :
    phaseTraceEnergy n 0 (phaseSlice (realProbeDatum k β)) =
      Real.sqrt (2 * phaseP n k * ‖β‖ ^ 2) := by
  classical
  unfold phaseTraceEnergy
  congr 1
  simp only [phaseWeight, zpow_zero, one_mul, datum_coeff_norm k _ hk β]
  rw [tsum_eq_sum (s := {k, -k})]
  · rw [Finset.sum_pair (mode_ne_neg hk)]
    simp [phaseP_neg]
    ring
  · intro j hj
    have hj' : ¬ (j = k ∨ j = -k) := by simpa using hj
    simp [hj']

private theorem datum_flux_energy (n : Point d) (hn : Diophantine n) (k : PhaseMode d)
    (hk : k ≠ 0) (β : PhaseVec (Fin m)) :
    phaseFluxEnergy n 0 (phaseSlice (realProbeDatum k (phaseP n k • β))) =
      Real.sqrt (2 * phaseP n k * ‖β‖ ^ 2) := by
  classical
  have hp := phaseP_pos n hn k hk
  unfold phaseFluxEnergy
  congr 1
  simp only [phaseWeight, zpow_zero, one_mul, datum_coeff_norm k _ hk (phaseP n k • β)]
  rw [tsum_eq_sum (s := {k, -k})]
  · rw [Finset.sum_pair (mode_ne_neg hk)]
    simp [phaseP_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hp]
    field_simp
    ring
  · intro j hj
    have hj' : ¬ (j = k ∨ j = -k) := by simpa using hj
    simp [hj']

private theorem gradient_slice_smooth (n : Point d) (v : LiftFunction d m)
    (hv : LiftClass n v) (t : ℝ) (ht : 0 ≤ t) :
    TorusSmooth (fun y => vec fun a : Fin d × Fin m => liftDeriv n a.1 v (y + t • n, t) a.2) := by
  have hrow (i : Fin d) : TorusSmooth (fun y => liftDeriv n i v (y, t)) :=
    TailAux.sliceSmooth (TailAux.nearDirection hv.1 _) (TailAux.directionPeriodic hv.1 hv.2.1 _) ht
  constructor
  · apply (PiLp.contDiff_toLp (p := 2)).comp
    apply contDiff_pi.mpr
    intro a
    exact (EuclideanSpace.proj a.2).contDiff.comp ((hrow a.1).1.comp (contDiff_id.add contDiff_const))
  · intro y z
    ext a
    change liftDeriv n a.1 v (y + lattice z + t • n, t) a.2 =
      liftDeriv n a.1 v (y + t • n, t) a.2
    rw [add_right_comm y]
    exact congrArg (fun x : Value m => x a.2) ((hrow a.1).2 (y + t • n) z)

private theorem constant_mode_flux (H : Tensor d m) (n : Point d) (v : LiftFunction d m)
    (hv : LiftClass n v) (k : PhaseMode d) (t : ℝ) (ht : 0 ≤ t) :
    phaseQ (fun _ => H) n v t k = phaseTensor H (phaseE n v t k) := by
  let g := fun y => vec fun a : Fin d × Fin m => liftDeriv n a.1 v (y + t • n, t) a.2
  have hs : TorusSmooth g := gradient_slice_smooth n v hv t ht
  have hcomp (a : Fin d × Fin m) :
      Integrable (fun y => cellCharacter (-k) y * (g y a : ℂ)) (torus d) := by
    have hch := (TorusCharacterCalc.proof d (-k)).1
    have hg : TorusSmooth (fun y => (g y a : ℂ)) :=
      ⟨Complex.ofRealCLM.contDiff.comp ((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp hs.1),
        fun y z => by dsimp; rw [hs.2 y z]⟩
    have hprod : TorusSmooth (fun y => cellCharacter (-k) y * (g y a : ℂ)) :=
      ⟨hch.1.mul hg.1, fun y z => by dsimp; rw [hch.2 y z, hs.2 y z]⟩
    exact ((TorusSmoothData.proof d _ hprod).1 []).2
  ext a
  change cellCoeff (fun y => ((∑ j, ∑ β, H a.1 j a.2 β * g y (j, β)) : ℝ)) k =
    ∑ j, ∑ β, (H a.1 j a.2 β : ℂ) * cellCoeff (fun y => (g y (j,β) : ℂ)) k
  unfold cellCoeff average
  push_cast
  simp_rw [Finset.mul_sum]
  have heq (j : Fin d) (β : Fin m) (y : Point d) :
      cellCharacter (-k) y * ((H a.1 j a.2 β : ℂ) * (g y (j, β) : ℂ)) =
        (H a.1 j a.2 β : ℂ) * (cellCharacter (-k) y * (g y (j, β) : ℂ)) := by ring
  simp_rw [heq]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul]
    · intro β _
      exact (hcomp (j,β)).const_mul _
  · intro j _
    exact integrable_finsetSum _ fun β _ => (hcomp (j,β)).const_mul _

private def unrotate (a t : ℝ) : ℂ := Complex.exp (-(a : ℂ) * Complex.I * (t : ℂ))

private theorem unrotate_smooth (a : ℝ) : ContDiff ℝ ∞ (unrotate a) := by
  unfold unrotate
  exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

private theorem unrotate_norm (a t : ℝ) : ‖unrotate a t‖ = 1 := by
  simp [unrotate, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private theorem unrotate_deriv (a t : ℝ) :
    HasDerivAt (unrotate a) (-(a : ℂ) * Complex.I * unrotate a t) t := by
  have hi : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  have h := (hi.const_mul (-(a : ℂ) * Complex.I)).cexp
  unfold unrotate
  simpa only [mul_one, mul_comm (Complex.exp _) _] using h

private theorem smoothNear_unrotate {ι : Type} [Fintype ι] (a : ℝ)
    (U : ℝ → PhaseVec ι) (hU : SmoothNear (Ici (0 : ℝ)) U) :
    SmoothNear (Ici (0 : ℝ)) (fun t => unrotate a t • U t) := by
  obtain ⟨O, hO, hs, hd⟩ := hU
  exact ⟨O, hO, hs, (unrotate_smooth a).contDiffOn.smul hd⟩

private theorem unrotate_gradient (n : Point d) (k : PhaseMode d)
    (U : ℝ → PhaseVec (Fin m)) (t : ℝ) (hU : DifferentiableAt ℝ U t) :
    phaseProbeE n k (fun t => unrotate (phaseA n k) t • U t) t =
      unrotate (phaseA n k) t •
        (Complex.I • phaseNormal (phaseFreq k) (U t) - phaseNormal n (deriv U t)) := by
  have hd := ((unrotate_deriv (phaseA n k) t).smul hU.hasDerivAt).deriv
  unfold phaseProbeE
  change deriv (fun t => unrotate (phaseA n k) t • U t) t = _ at hd
  rw [hd]
  ext a
  simp only [phaseNormal, WithLp.ofLp_sub, Pi.sub_apply,
    WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    project, phaseA, Complex.ofReal_sub, Complex.ofReal_mul]
  ring

private theorem unrotate_flux (n : Point d) (k : PhaseMode d)
    (Q : ℝ → PhaseGrad d m) (t : ℝ) (hQ : DifferentiableAt ℝ Q t)
    (heq : Complex.I • phaseContract (phaseFreq k) (Q t) = phaseContract n (deriv Q t)) :
    Complex.I • phaseContract (project n (phaseFreq k)) (unrotate (phaseA n k) t • Q t) =
      phaseContract n (deriv (fun t => unrotate (phaseA n k) t • Q t) t) := by
  have hd := ((unrotate_deriv (phaseA n k) t).smul hQ.hasDerivAt).deriv
  change deriv (fun t => unrotate (phaseA n k) t • Q t) t = _ at hd
  rw [hd]
  ext α
  have h := congrArg (fun x : PhaseVec (Fin m) => x α) heq
  simp only [phaseContract, PiLp.toLp_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul] at h
  simp only [phaseContract, PiLp.toLp_apply, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_sub, Pi.sub_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, project, phaseA,
    Complex.ofReal_sub, Complex.ofReal_mul, sub_mul, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  have h1 : (∑ i : Fin d, (phaseFreq k i : ℂ) * (unrotate (phaseA n k) t * Q t (i, α))) =
      unrotate (phaseA n k) t * ∑ i : Fin d, (phaseFreq k i : ℂ) * Q t (i, α) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [phaseA] at h1
  rw [h1]
  -- The remaining sums are scalar multiples of the normal contraction.
  simp_rw [show ∀ i : Fin d, ((n i : ℂ) * (unrotate (inner ℝ n (phaseFreq k)) t * deriv Q t (i, α))) =
    unrotate (inner ℝ n (phaseFreq k)) t * ((n i : ℂ) * deriv Q t (i, α)) from fun i => by ring]
  rw [← Finset.mul_sum, ← h]
  have h2 : (∑ i : Fin d, (↑(inner ℝ n (phaseFreq k)) * (n i : ℂ)) *
      (unrotate (inner ℝ n (phaseFreq k)) t * Q t (i, α))) =
      (↑(inner ℝ n (phaseFreq k)) * unrotate (inner ℝ n (phaseFreq k)) t) *
        ∑ i : Fin d, (n i : ℂ) * Q t (i, α) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h2]
  have h3 : (∑ i : Fin d, (n i : ℂ) *
      (-↑(inner ℝ n (phaseFreq k)) * Complex.I * unrotate (inner ℝ n (phaseFreq k)) t * Q t (i, α))) =
      (-↑(inner ℝ n (phaseFreq k)) * Complex.I * unrotate (inner ℝ n (phaseFreq k)) t) *
        ∑ i : Fin d, (n i : ℂ) * Q t (i, α) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h3]
  ring

private theorem smoothNear_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : SmoothNear (Ici (0 : ℝ)) f) {t : ℝ} (ht : 0 ≤ t) :
    ContDiffAt ℝ ∞ f t := by
  obtain ⟨O, ho, hs, hd⟩ := hf
  exact hd.contDiffAt (ho.mem_nhds (hs ht))

private theorem smoothNear_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : SmoothNear (Ici (0 : ℝ)) f) :
    SmoothNear (Ici (0 : ℝ)) (deriv f) := by
  obtain ⟨O, ho, hs, hd⟩ := hf
  exact ⟨O, ho, hs, hd.deriv_of_isOpen ho (by simp)⟩

private theorem unrotated_mode (moving : PhaseMovingCalculus.Stmt)
    (H : Tensor d m) (n : Point d) (hn : ‖n‖ = 1) (v : LiftFunction d m)
    (hv : LiftClass n v) (he : LiftEquation (fun _ => H) n v) (k : PhaseMode d) :
    let u := fun t => unrotate (phaseA n k) t • phaseU n v t k
    SmoothNear (Ici (0 : ℝ)) u ∧
      (∀ t ≥ 0, ‖phaseProbeE n k u t‖ = ‖phaseE n v t k‖) ∧
      (∀ t > 0, Complex.I • phaseContract (project n (phaseFreq k))
        (phaseTensor H (phaseProbeE n k u t)) =
        phaseContract n (deriv (fun t => phaseTensor H (phaseProbeE n k u t)) t)) ∧
      u 0 = phaseSlice (fun y => v (y, 0)) k ∧
      phaseContract n (phaseTensor H (phaseProbeE n k u 0)) = phaseSlice (traceFlux (fun _ => H) n v) k := by
  intro u
  obtain ⟨hU, hQ, hE, hdiv, hface, _⟩ := moving (fun _ => H) n v
    (constant_coeff_smooth H) hn hv he k
  have hgrad (t : ℝ) (ht : 0 ≤ t) :
      phaseProbeE n k u t = unrotate (phaseA n k) t • phaseE n v t k := by
    have h := unrotate_gradient n k (fun t => phaseU n v t k) t
      ((smoothNear_at hU ht).differentiableAt (by simp))
    rw [← hE t ht] at h
    exact h
  have hflux (t : ℝ) (ht : 0 ≤ t) :
      phaseTensor H (phaseProbeE n k u t) = unrotate (phaseA n k) t • phaseQ (fun _ => H) n v t k := by
    rw [hgrad t ht, constant_mode_flux H n v hv k t ht]
    exact (tensorCLM H).map_smul _ _
  refine ⟨smoothNear_unrotate _ _ hU, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [hgrad t ht, norm_smul, unrotate_norm, one_mul]
  · intro t ht
    have heq : (fun t => phaseTensor H (phaseProbeE n k u t)) =ᶠ[𝓝 t]
        (fun t => unrotate (phaseA n k) t • phaseQ (fun _ => H) n v t k) :=
      (eventually_gt_nhds ht).mono fun s hs => hflux s hs.le
    rw [hflux t ht.le, heq.deriv_eq]
    exact unrotate_flux n k (fun s => phaseQ (fun _ => H) n v s k) t
      ((smoothNear_at hQ ht.le).differentiableAt (by simp)) (hdiv t ht)
  · simp [u, unrotate, phaseU, phaseMoving]
  · rw [hflux 0 le_rfl]
    simpa [unrotate] using hface

private theorem lpBound_dominate {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {f : ℝ → E} {g : ℝ → F} {B : ℝ}
    (hg : LpBound 2 (volume.restrict (Ioi (0 : ℝ))) g B)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))))
    (hfg : ∀ t > 0, ‖f t‖ ≤ ‖g t‖) :
    LpBound 2 (volume.restrict (Ioi (0 : ℝ))) f B := by
  have hae := (ae_restrict_mem (μ := volume) measurableSet_Ioi).mono hfg
  refine ⟨hg.1.mono hf hae, ?_⟩
  apply le_trans _ hg.2
  unfold normLp
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hg.1.eLpNorm_ne_top (eLpNorm_mono_ae hf hae)

private theorem lpBound_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {B : ℝ} (hf : LpBound 2 (volume.restrict (Ioi (0 : ℝ))) f B)
    (a : ℝ) (ha : 0 ≤ a) :
    LpBound 2 (volume.restrict (Ioi (0 : ℝ))) (fun t => a • f t) (a * B) := by
  refine ⟨hf.1.const_smul a, ?_⟩
  unfold normLp
  change lpNorm (a • f) (exponent 2) (volume.restrict (Ioi 0)) ≤ a * B
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg ha]
  gcongr
  exact hf.2

private theorem smoothNear_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : ℝ → E} (hf : SmoothNear (Ici (0 : ℝ)) f) :
    AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))) :=
  (continuousOn_of_forall_continuousAt fun _ ht =>
    (smoothNear_at hf (le_of_lt ht)).continuousAt).aestronglyMeasurable measurableSet_Ioi

private theorem probe_gradient_smooth (n : Point d) (k : PhaseMode d)
    {u : ℝ → PhaseVec (Fin m)} (hu : SmoothNear (Ici (0 : ℝ)) u) :
    SmoothNear (Ici (0 : ℝ)) (phaseProbeE n k u) := by
  obtain ⟨O, ho, hs, hd⟩ := hu
  refine ⟨O, ho, hs, ?_⟩
  exact (((normalCLM (m := m) (project n (phaseFreq k))).restrictScalars ℝ).contDiff.comp_contDiffOn hd).const_smul
    Complex.I |>.sub (((normalCLM (m := m) n).restrictScalars ℝ).contDiff.comp_contDiffOn
      (hd.deriv_of_isOpen ho (by simp)))

private theorem mode_energy_bound (spectrum : PhaseSpectrumParseval.Stmt)
    (n : Point d) (v : LiftFunction d m) (hv : LiftClass n v) (k : PhaseMode d)
    (u : ℝ → PhaseVec (Fin m)) (hu : SmoothNear (Ici (0 : ℝ)) u)
    (hnorm : ∀ t ≥ 0, ‖phaseProbeE n k u t‖ = ‖phaseE n v t k‖) (B : ℝ)
    (hB : LpBound 2 (volume.restrict (Ioi (0 : ℝ))) (fun t => phaseNorm 0 (phaseE n v t)) B) :
    LpBound 2 (volume.restrict (Ioi (0 : ℝ))) (phaseProbeE n k u) B := by
  refine lpBound_dominate hB (smoothNear_ae (probe_gradient_smooth n k hu)) ?_
  intro t ht
  rw [hnorm t ht.le]
  obtain ⟨x, hx, hnormx⟩ := (spectrum _ (gradient_slice_smooth n v hv t ht.le)).2.2 1 0 (by norm_num)
  have h := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x k
  rw [hx k, hnormx rfl, phaseWeight] at h
  simp only [zpow_zero, one_smul] at h
  exact h.trans (le_abs_self _)

private theorem lp_sq {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ)))) :
    IntegrableOn (fun t => ‖f t‖ ^ 2) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), ‖f t‖ ^ 2) = normLp 2 (volume.restrict (Ioi 0)) f ^ 2 := by
  refine ⟨?_, ?_⟩
  · change Integrable (fun t => ‖f t‖ ^ 2) (volume.restrict (Ioi 0))
    simpa using (integrable_norm_rpow_iff hf.aestronglyMeasurable
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞))).2 hf
  · unfold normLp exponent
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
    rw [← one_div, ← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

private theorem depth_trace_bound {ι : Type} [Fintype ι] {f : ℝ → PhaseVec ι}
    (hf : SmoothNear (Ici (0 : ℝ)) f) (p : ℝ) (hp : 0 < p) (B D : ℝ)
    (hB : LpBound 2 (volume.restrict (Ioi (0 : ℝ))) f B)
    (hD : LpBound 2 (volume.restrict (Ioi (0 : ℝ))) (deriv f) D) :
    ‖f 0‖ ^ 2 ≤ 2 * p * B ^ 2 + p⁻¹ * D ^ 2 := by
  have hmem : MemLp f 2 (volume.restrict (Ioi 0)) := by simpa [exponent] using hB.1
  have hdmem : MemLp (deriv f) 2 (volume.restrict (Ioi 0)) := by simpa [exponent] using hD.1
  obtain ⟨hi, hnorm⟩ := lp_sq hmem
  obtain ⟨hdi, hdnorm⟩ := lp_sq hdmem
  have hI : (∫ t in Ioi (0 : ℝ), ‖f t‖ ^ 2) ≤ B ^ 2 := by
    rw [hnorm]; exact pow_le_pow_left₀ lpNorm_nonneg hB.2 2
  have hDI : (∫ t in Ioi (0 : ℝ), ‖deriv f t‖ ^ 2) ≤ D ^ 2 := by
    rw [hdnorm]; exact pow_le_pow_left₀ lpNorm_nonneg hD.2 2
  have hsub (s : ℝ) : Ioc 0 s ⊆ Ioi (0 : ℝ) := fun _ hx => hx.1
  have hpoint (s : ℝ) (hs : 0 ≤ s) : ‖f 0‖ ^ 2 ≤ ‖f s‖ ^ 2 + p * B ^ 2 + p⁻¹ * D ^ 2 := by
    let g := fun t => -(2 * inner ℝ (f t) (deriv f t))
    have hg (t : ℝ) (ht : t ∈ Icc 0 s) : HasDerivAt (fun t => -‖f t‖ ^ 2) (g t) t := by
      exact
        (((smoothNear_at hf ht.1).differentiableAt (by simp)).hasDerivAt.norm_sq.neg)
    have hc : ContinuousOn g (Icc 0 s) := by
      have ha : ContinuousOn f (Icc 0 s) := fun t ht =>
        (smoothNear_at hf ht.1).continuousAt.continuousWithinAt
      have hb : ContinuousOn (deriv f) (Icc 0 s) := fun t ht =>
        (smoothNear_at (smoothNear_deriv hf) ht.1).continuousAt.continuousWithinAt
      exact ((ha.inner hb).const_mul 2).neg
    have hgi := hc.intervalIntegrable_of_Icc (μ := volume) hs
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hg t (by rwa [uIcc_of_le hs] at ht)) hgi
    have hcmp : (∫ t in 0..s, g t) ≤
        ∫ t in 0..s, p * ‖f t‖ ^ 2 + p⁻¹ * ‖deriv f t‖ ^ 2 := by
      apply intervalIntegral.integral_mono_on hs hgi
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs).2
          (((hi.mono_set (hsub s)).const_mul p).add ((hdi.mono_set (hsub s)).const_mul p⁻¹)))
      intro t ht
      have hinner := abs_real_inner_le_norm (f t) (deriv f t)
      have hsq := sq_nonneg (p * ‖f t‖ - ‖deriv f t‖)
      dsimp [g]
      apply le_of_mul_le_mul_right _ hp
      have hinv : p⁻¹ * p = 1 := inv_mul_cancel₀ hp.ne'
      rw [add_mul, mul_right_comm p⁻¹, hinv, one_mul]
      nlinarith [mul_le_mul_of_nonneg_right (neg_abs_le (inner ℝ (f t) (deriv f t))) hp.le,
        mul_le_mul_of_nonneg_right hinner hp.le]
    rw [hFTC, intervalIntegral.integral_of_le hs, integral_add
      ((hi.mono_set (hsub s)).const_mul p) ((hdi.mono_set (hsub s)).const_mul p⁻¹),
      integral_const_mul, integral_const_mul] at hcmp
    have h1 := (setIntegral_mono_set hi (.of_forall fun _ => sq_nonneg _) (.of_forall (hsub s))).trans hI
    have h2 := (setIntegral_mono_set hdi (.of_forall fun _ => sq_nonneg _) (.of_forall (hsub s))).trans hDI
    linarith [mul_le_mul_of_nonneg_left h1 hp.le, mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hp.le)]
  have hp' : 0 ≤ p⁻¹ := inv_nonneg.mpr hp.le
  have hc : (∫ t in 0..p⁻¹, ‖f 0‖ ^ 2) ≤
      ∫ t in 0..p⁻¹, ‖f t‖ ^ 2 + (p * B ^ 2 + p⁻¹ * D ^ 2) := by
    apply intervalIntegral.integral_mono_on hp' intervalIntegrable_const
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hp').2 (hi.mono_set (hsub _))).add intervalIntegrable_const)
    intro t ht
    linarith [hpoint t ht.1]
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hp').2 (hi.mono_set (hsub _)))
    intervalIntegrable_const, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, smul_eq_mul, intervalIntegral.integral_of_le hp'] at hc
  have h1 := (setIntegral_mono_set hi (.of_forall fun _ => sq_nonneg _) (.of_forall (hsub p⁻¹))).trans hI
  apply le_of_mul_le_mul_left _ (inv_pos.mpr hp)
  have hm : p⁻¹ * p = 1 := inv_mul_cancel₀ hp.ne'
  nlinarith [hc, h1]

private theorem probe_bounds (H : Tensor d m) (ell M : ℝ) (hH : Elliptic ell (fun _ => H))
    (hM : 0 ≤ M) (hb : CoefficientBound 0 M (fun _ => H)) (n : Point d) (hn : Diophantine n)
    (k : PhaseMode d) (hk : k ≠ 0) (u : ℝ → PhaseVec (Fin m))
    (hu : SmoothNear (Ici (0 : ℝ)) u)
    (heq : ∀ t > 0, Complex.I • phaseContract (project n (phaseFreq k))
      (phaseTensor H (phaseProbeE n k u t)) =
      phaseContract n (deriv (fun t => phaseTensor H (phaseProbeE n k u t)) t))
    (B : ℝ) (hB : 0 ≤ B)
    (hE : LpBound 2 (volume.restrict (Ioi (0 : ℝ))) (phaseProbeE n k u) (B * Real.sqrt (phaseP n k))) :
    let L := 1 + 2 * ell⁻¹ * ((d * m : ℕ) : ℝ) * M
    let C := (2 + L) * B
    PhaseProbe H n k u ∧ PhaseProbeBound n k u C ∧ ‖u 0‖ ≤ C := by
  intro L C
  let p := phaseP n k
  let e := phaseProbeE n k u
  have hp : 0 < p := phaseP_pos n hn k hk
  have hell := hH.1
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hs := Real.sq_sqrt hp.le
  have hse := probe_gradient_smooth n k hu
  have horth : inner ℝ n (project n (phaseFreq k)) = 0 := by
    rw [project, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn.1]
    ring
  have hctrl (t : ℝ) : p * ‖u t‖ ≤ ‖e t‖ ∧ ‖deriv u t‖ ≤ ‖e t‖ :=
    probe_gradient_controls n _ hn.1 horth (u t) (deriv u t)
  have hU : LpBound 2 (volume.restrict (Ioi (0 : ℝ))) u (p⁻¹ * (B * Real.sqrt p)) :=
    lpBound_dominate (lpBound_scale hE p⁻¹ (inv_nonneg.mpr hp.le)) (smoothNear_ae hu)
      (fun t _ => by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)];
                     simpa [div_eq_inv_mul, mul_comm] using (le_div_iff₀' hp).2 (hctrl t).1)
  have hUd : LpBound 2 (volume.restrict (Ioi (0 : ℝ))) (deriv u) (B * Real.sqrt p) :=
    lpBound_dominate hE (smoothNear_ae (smoothNear_deriv hu)) (fun t _ => (hctrl t).2)
  have hEd : LpBound 2 (volume.restrict (Ioi (0 : ℝ))) (deriv e) (L * p * (B * Real.sqrt p)) :=
    lpBound_dominate (lpBound_scale hE (L * p) (mul_nonneg hL hp.le))
      (smoothNear_ae (smoothNear_deriv hse)) (fun t ht => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hL hp.le)]
        exact probe_gradient_deriv_bound_at H ell M hH hM hb n hn.1 k u t
          ((smoothNear_at hu ht.le).differentiableAt (by simp))
          ((smoothNear_at (smoothNear_deriv hu) ht.le).differentiableAt (by simp)) (heq t ht))
  have hC : B ≤ C := by dsimp [C]; nlinarith
  have hCL : L * B ≤ C := by dsimp [C]; nlinarith
  have hE0 := depth_trace_bound hse p hp _ _ hE hEd
  have hU0 := depth_trace_bound hu p hp _ _ hU hUd
  have hE0' : ‖e 0‖ ^ 2 ≤ (2 + L ^ 2) * B ^ 2 * p ^ 2 := by
    convert hE0 using 1
    rw [mul_pow, mul_pow, mul_pow, mul_pow, hs]
    field_simp
  have hU0' : ‖u 0‖ ^ 2 ≤ 3 * B ^ 2 := by
    convert hU0 using 1
    rw [mul_pow, mul_pow, hs]
    field_simp
    ring
  refine ⟨⟨hu, by simpa [exponent] using hU.1, by simpa [exponent] using hE.1,
    by simpa [exponent] using hEd.1, heq⟩, ⟨?_, ⟨hE.1, ?_⟩, ⟨hEd.1, ?_⟩⟩, ?_⟩
  · apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by dsimp [C]; positivity)
    apply hE0'.trans
    rw [mul_pow, show C = (2 + L) * B from rfl, mul_pow]
    gcongr
    nlinarith
  · exact hE.2.trans (by gcongr)
  · apply hEd.2.trans
    calc
      L * p * (B * Real.sqrt p) = (L * B) * p * Real.sqrt p := by ring
      _ ≤ C * p * Real.sqrt p := by gcongr
  · apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by dsimp [C]; positivity)
    apply hU0'.trans
    rw [show C = (2 + L) * B from rfl, mul_pow]
    gcongr
    nlinarith

/-- Constant-coefficient single-mode tests. NOTE §4, SZ17 L570–605 and L1218–1253. -/
public theorem PhaseProbeSolve.of_inputs (energy : PhaseEnergyCore.Stmt)
    (moving : PhaseMovingCalculus.Stmt) : PhaseProbeSolve.Stmt := by
  intro d m ell M hd hm hell hM
  obtain ⟨r, hr⟩ := energy d 0 hd
  obtain ⟨K, hK, henergy⟩ := hr m ell M hm hell hM
  let B := 2 * K
  let L := 1 + 2 * ell⁻¹ * ((d * m : ℕ) : ℝ) * M
  let C := (2 + L) * B
  have hB : 0 < B := by dsimp [B]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro H hH hb n k hn hk β hβ
  obtain ⟨vD, vN, hvD, hvN, heN, hfN⟩ := real_probe_solutions H ell M hd hm hH hM hb n hn k hk β
  obtain ⟨hsD, hnormD, hdivD, huD0, _⟩ := unrotated_mode moving H n hn.1 vD hvD.1 hvD.2.1 k
  obtain ⟨hsN, hnormN, hdivN, _, hqN0⟩ := unrotated_mode moving H n hn.1 vN hvN heN k
  let uD := fun t => unrotate (phaseA n k) t • phaseU n vD t k
  let uN := fun t => unrotate (phaseA n k) t • phaseU n vN t k
  have hfD : phaseU n vD 0 = phaseSlice (realProbeDatum k β) := by
    unfold phaseU phaseMoving
    simp only [zero_smul, add_zero, hvD.2.2]
  have hED := (henergy (fun _ => H) (constant_coeff_smooth H) hH
    (constant_coeff_bound H M hM hb r) n vD hn hvD.1 hvD.2.1).1
  have hEN := (henergy (fun _ => H) (constant_coeff_smooth H) hH
    (constant_coeff_bound H M hM hb r) n vN hn hvN heN).2
  rw [hfD, datum_trace_energy n k hk β] at hED
  rw [hfN, datum_flux_energy n hn k hk β] at hEN
  have hp := phaseP_pos n hn k hk
  have hsqrt : Real.sqrt (2 * phaseP n k * ‖β‖ ^ 2) ≤ 2 * Real.sqrt (phaseP n k) := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hp.le]
    have hβ2 := pow_le_pow_left₀ (norm_nonneg β) hβ 2
    nlinarith [mul_le_mul_of_nonneg_left hβ2 hp.le]
  have hle : K * Real.sqrt (2 * phaseP n k * ‖β‖ ^ 2) ≤ B * Real.sqrt (phaseP n k) := by
    dsimp [B]
    linarith [mul_le_mul_of_nonneg_left hsqrt hK.le]
  have hD := mode_energy_bound PhaseSpectrumParseval.proof n vD hvD.1 k uD hsD hnormD _
    ⟨hED.1, hED.2.trans hle⟩
  have hN := mode_energy_bound PhaseSpectrumParseval.proof n vN hvN k uN hsN hnormN _
    ⟨hEN.1, hEN.2.trans hle⟩
  obtain ⟨hPD, hBD, _⟩ := probe_bounds H ell M hH hM hb n hn k hk uD hsD hdivD B hB.le hD
  obtain ⟨hPN, hBN, hN0⟩ := probe_bounds H ell M hH hM hb n hn k hk uN hsN hdivN B hB.le hN
  refine ⟨uD, uN, hPD, hPN, hBD, hBN, ?_, ?_, hN0⟩
  · exact huD0.trans (by simp only [hvD.2.2]; exact datum_coeff_self k hk β)
  · exact hqN0.trans (by rw [hfN]; exact datum_coeff_self k hk _)

end BoundaryLayers
