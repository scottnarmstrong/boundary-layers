/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.BallLimit.Arrays
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Decaying solutions of a finite layer, written mode by mode, and their energy estimates. Used for
the energy graphs, the energy convergence and the rational tails. -/

open MeasureTheory Set Filter
open scoped BigOperators Topology

noncomputable section

namespace BoundaryLayers.BallLimit

variable {d m : ℕ}

/-- The tangential frequency of a mode. -/
public abbrev freq (n : Point d) (k : PhaseMode d) : Point d := project n (phaseFreq k)

/-- Potentials `v`, fluxes `η`, normal derivatives `w`, gradients `e` and coefficient fluxes `q` of
a decaying solution on the modes `T`. All relations are diagonal in the modes. -/
public structure Modal (n : Point d) (T : Finset (PhaseMode d))
    (v η w : PhaseMode d → ℝ → PhaseVec (Fin m))
    (e q : PhaseMode d → ℝ → PhaseGrad d m) : Prop where
  grad : ∀ k ∈ T, ∀ t, e k t = Complex.I • phaseNormal (freq n k) (v k t) - phaseNormal n (w k t)
  zero : ∀ k ∈ T, freq n k = 0 → ∀ t, v k t = 0 ∧ η k t = 0
  contr : ∀ k ∈ T, ∀ t, phaseContract n (q k t) = η k t
  dv : ∀ k ∈ T, freq n k ≠ 0 → ∀ t,
    HasDerivAt (v k) ((Complex.I * (phaseA n k : ℂ)) • v k t + w k t) t
  deta : ∀ k ∈ T, freq n k ≠ 0 → ∀ t, HasDerivAt (η k)
    ((Complex.I * (phaseA n k : ℂ)) • η k t + Complex.I • phaseContract (freq n k) (q k t)) t
  decay : ∃ C κ : ℝ, 0 < κ ∧ ∀ k ∈ T, ∀ t ≥ 0, ‖v k t‖ ≤ C * Real.exp (-(κ * t)) ∧
    ‖η k t‖ ≤ C * Real.exp (-(κ * t)) ∧ ‖e k t‖ ≤ C * Real.exp (-(κ * t)) ∧
    ‖q k t‖ ≤ C * Real.exp (-(κ * t))
  cont_e : ∀ k ∈ T, Continuous (e k)
  cont_q : ∀ k ∈ T, Continuous (q k)

public theorem sq_integrable {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (hf : Continuous f)
    {C κ : ℝ} (hκ : 0 < κ) (hb : ∀ t ≥ 0, ‖f t‖ ≤ C * Real.exp (-(κ * t))) :
    IntegrableOn (fun t => ‖f t‖ ^ 2) (Ioi 0) := by
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 (by positivity : 0 < 2 * κ)).const_mul
    (C ^ 2)) (hf.norm.pow 2).aestronglyMeasurable ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (hb t (le_of_lt ht)) 2).trans (le_of_eq ?_)
  rw [mul_pow, ← Real.exp_nat_mul]
  ring_nf

theorem tendsto_of_exp {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {C κ : ℝ} (hκ : 0 < κ)
    (hb : ∀ t ≥ 0, ‖f t‖ ≤ C * Real.exp (-(κ * t))) : Tendsto f atTop (𝓝 0) := by
  refine squeeze_zero_norm' ((eventually_ge_atTop 0).mono hb) ?_
  have h : Tendsto (fun t => Real.exp (-(κ * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hκ)
  simpa using h.const_mul C

theorem value_le_integral {f f' g : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hg : Continuous g) (hg0 : ∀ t, 0 ≤ g t) (hi : IntegrableOn g (Ioi 0))
    (h : ∀ t, -g t ≤ f' t) (hl : Tendsto f atTop (𝓝 0)) : f 0 ≤ ∫ t in Ioi 0, g t := by
  have hF (t : ℝ) : HasDerivAt (fun t => f t + ∫ s in (0 : ℝ)..t, g s) (f' t + g t) t :=
    (hf t).add (hg.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hm : Monotone (fun t => f t + ∫ s in (0 : ℝ)..t, g s) :=
    monotone_of_hasDerivAt_nonneg hF fun t => by
      change 0 ≤ f' t + g t
      linarith [h t]
  have hT : ∀ᶠ T in atTop, f 0 ≤ f T + ∫ t in Ioi 0, g t := by
    filter_upwards [eventually_ge_atTop 0] with T hT
    have h1 := hm hT
    simp only [intervalIntegral.integral_same, add_zero] at h1
    refine h1.trans (add_le_add le_rfl ?_)
    rw [intervalIntegral.integral_of_le hT]
    exact setIntegral_mono_set hi (Eventually.of_forall hg0)
      (Eventually.of_forall fun x (hx : x ∈ Ioc 0 T) => hx.1)
  have hl' := hl.add_const (∫ t in Ioi 0, g t)
  rw [zero_add] at hl'
  exact ge_of_tendsto hl' hT

theorem hasDerivAt_re_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {f g : ℝ → E} {f' g' : E} {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun t => (inner ℂ (f t) (g t)).re)
      ((inner ℂ (f t) g').re + (inner ℂ f' (g t)).re) t := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hf.inner ℂ hg)
  rwa [map_add] at h

theorem phase_cancel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (a : ℝ)
    (x y : E) : (inner ℂ x ((Complex.I * (a : ℂ)) • y)).re +
      (inner ℂ ((Complex.I * (a : ℂ)) • x) y).re = 0 := by
  rw [inner_smul_right, inner_smul_left]
  simp [Complex.mul_re]

variable {n : Point d} {T : Finset (PhaseMode d)} {v η w : PhaseMode d → ℝ → PhaseVec (Fin m)}
  {e q : PhaseMode d → ℝ → PhaseGrad d m}

public theorem inner_normal_tangent (hn : ‖n‖ = 1) (k : PhaseMode d) (x y : PhaseVec (Fin m)) :
    inner ℂ (phaseNormal n x) (phaseNormal (freq n k) y) = 0 := by
  have h0 : inner ℝ n (freq n k) = 0 := by
    change inner ℝ n (phaseFreq k - inner ℝ n (phaseFreq k) • n) = 0
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn]
    ring
  have h : phaseContract n (phaseNormal (freq n k) y) = 0 := by
    refine PiLp.ext fun j => ?_
    have hs : ∑ i, (n i : ℂ) * (freq n k i : ℂ) = 0 := by
      have := congrArg (fun r : ℝ => (r : ℂ)) h0
      simpa [PiLp.inner_apply, mul_comm] using this
    simp only [phaseContract, phaseNormal, PiLp.toLp_apply, ← mul_assoc, ← Finset.sum_mul, hs,
      zero_mul, PiLp.zero_apply]
  rw [inner_phaseNormal, h, inner_zero_right]

theorem norm_grad_sq (hn : ‖n‖ = 1) (h : Modal n T v η w e q) {k : PhaseMode d} (hk : k ∈ T)
    (t : ℝ) : ‖e k t‖ ^ 2 = (‖freq n k‖ * ‖v k t‖) ^ 2 + ‖w k t‖ ^ 2 := by
  have h0 : inner ℂ (Complex.I • phaseNormal (freq n k) (v k t)) (phaseNormal n (w k t)) = 0 := by
    rw [inner_smul_left, inner_eq_zero_symm.mp (inner_normal_tangent hn k _ _), mul_zero]
  rw [h.grad k hk t, norm_sub_sq (𝕜 := ℂ), h0, map_zero, mul_zero, sub_zero, norm_smul,
    Complex.norm_I, one_mul, norm_phaseNormal, norm_phaseNormal, hn, one_mul]

/-- The potential at the boundary is controlled by the energy. -/
public theorem potential_le (hn : ‖n‖ = 1) (h : Modal n T v η w e q) {k : PhaseMode d}
    (hk : k ∈ T) :
    ‖freq n k‖ * ‖v k 0‖ ^ 2 ≤ ∫ t in Ioi 0, ‖e k t‖ ^ 2 := by
  by_cases hb : freq n k = 0
  · rw [hb, norm_zero, zero_mul]
    exact integral_nonneg fun t => sq_nonneg _
  obtain ⟨C, κ, hκ, hd⟩ := h.decay
  have hder (t : ℝ) : HasDerivAt (fun t => ‖freq n k‖ * (inner ℂ (v k t) (v k t)).re)
      (‖freq n k‖ * (2 * (inner ℂ (v k t) (w k t)).re)) t := by
    refine ((hasDerivAt_re_inner (h.dv k hk hb t) (h.dv k hk hb t)).const_mul _).congr_deriv ?_
    have hsym (x y : PhaseVec (Fin m)) : (inner ℂ x y).re = (inner ℂ y x).re :=
      inner_re_symm (𝕜 := ℂ) x y
    rw [inner_add_left, inner_add_right, Complex.add_re, Complex.add_re,
      hsym (w k t) (v k t)]
    linear_combination ‖freq n k‖ * phase_cancel (phaseA n k) (v k t) (v k t)
  have hsq (t : ℝ) : (inner ℂ (v k t) (v k t)).re = ‖v k t‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) (v k t)
  have hl : Tendsto (fun t => ‖freq n k‖ * (inner ℂ (v k t) (v k t)).re) atTop (𝓝 0) := by
    have hv := (tendsto_of_exp hκ fun t ht => (hd k hk t ht).1).norm.pow 2
    simp only [hsq]
    simpa using hv.const_mul ‖freq n k‖
  have := value_le_integral hder ((h.cont_e k hk).norm.pow 2) (fun t => sq_nonneg _)
    (sq_integrable (h.cont_e k hk) hκ fun t ht => (hd k hk t ht).2.2.1) (fun t => by
      have h1 := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans
        (norm_inner_le_norm (𝕜 := ℂ) (v k t) (w k t)))
      have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (freq n k))
      change -‖e k t‖ ^ 2 ≤ _
      rw [norm_grad_sq hn h hk t]
      nlinarith [sq_nonneg (‖freq n k‖ * ‖v k t‖ - ‖w k t‖)]) hl
  rwa [hsq] at this

/-- The flux at the boundary is controlled by the energy of the coefficient flux. -/
public theorem flux_le (hn : ‖n‖ = 1) (h : Modal n T v η w e q) {k : PhaseMode d} (hk : k ∈ T) :
    ‖η k 0‖ ^ 2 / ‖freq n k‖ ≤ 2 * ∫ t in Ioi 0, ‖q k t‖ ^ 2 := by
  by_cases hb : freq n k = 0
  · rw [hb, norm_zero, div_zero]
    exact mul_nonneg zero_le_two (integral_nonneg fun t => sq_nonneg _)
  obtain ⟨C, κ, hκ, hd⟩ := h.decay
  have hp : 0 < ‖freq n k‖ := norm_pos_iff.mpr hb
  have hder (t : ℝ) : HasDerivAt (fun t => (inner ℂ (η k t) (η k t)).re / ‖freq n k‖)
      (2 * (inner ℂ (η k t) (Complex.I • phaseContract (freq n k) (q k t))).re /
        ‖freq n k‖) t := by
    refine ((hasDerivAt_re_inner (h.deta k hk hb t) (h.deta k hk hb t)).div_const _).congr_deriv ?_
    have hsym (x y : PhaseVec (Fin m)) : (inner ℂ x y).re = (inner ℂ y x).re :=
      inner_re_symm (𝕜 := ℂ) x y
    rw [inner_add_left, inner_add_right, Complex.add_re, Complex.add_re,
      hsym (Complex.I • phaseContract (freq n k) (q k t)) (η k t)]
    congr 1
    linear_combination phase_cancel (phaseA n k) (η k t) (η k t)
  have hsq (t : ℝ) : (inner ℂ (η k t) (η k t)).re = ‖η k t‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) (η k t)
  have hl : Tendsto (fun t => (inner ℂ (η k t) (η k t)).re / ‖freq n k‖) atTop (𝓝 0) := by
    have hv := (tendsto_of_exp hκ fun t ht => (hd k hk t ht).2.1).norm.pow 2
    simp only [hsq]
    simpa using hv.div_const ‖freq n k‖
  have hi := (sq_integrable (h.cont_q k hk) hκ fun t ht => (hd k hk t ht).2.2.2).const_mul 2
  have := value_le_integral hder (((h.cont_q k hk).norm.pow 2).const_mul 2)
    (fun t => mul_nonneg zero_le_two (sq_nonneg _)) hi (fun t => by
      have hη : ‖η k t‖ ≤ ‖q k t‖ := by
        rw [← h.contr k hk t]
        exact (norm_phaseContract_le _ _).trans (by rw [hn, one_mul])
      have hc : ‖Complex.I • phaseContract (freq n k) (q k t)‖ ≤ ‖freq n k‖ * ‖q k t‖ := by
        rw [norm_smul, Complex.norm_I, one_mul]
        exact norm_phaseContract_le _ _
      have h1 := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans
        (norm_inner_le_norm (𝕜 := ℂ) (η k t) (Complex.I • phaseContract (freq n k) (q k t))))
      have h2 : ‖η k t‖ * ‖Complex.I • phaseContract (freq n k) (q k t)‖ ≤
          ‖q k t‖ * (‖freq n k‖ * ‖q k t‖) := mul_le_mul hη hc (norm_nonneg _) (norm_nonneg _)
      change -(2 * ‖q k t‖ ^ 2) ≤ _
      rw [le_div_iff₀ hp]
      nlinarith) hl
  rw [hsq, integral_const_mul] at this
  exact this

/-- The energy identity of the whole array, integrated over the half line. -/
public theorem energy_eq (h : Modal n T v η w e q) :
    (∫ t in Ioi 0, ∑ k ∈ T, (inner ℂ (e k t) (q k t)).re) =
      ∑ k ∈ T, (inner ℂ (v k 0) (η k 0)).re := by
  obtain ⟨C, κ, hκ, hd⟩ := h.decay
  have hder (k : PhaseMode d) (hk : k ∈ T) (t : ℝ) :
      HasDerivAt (fun t => (inner ℂ (v k t) (η k t)).re) (-(inner ℂ (e k t) (q k t)).re) t := by
    by_cases hb : freq n k = 0
    · have h0 : (fun t => (inner ℂ (v k t) (η k t)).re) = fun _ => (0 : ℝ) := by
        funext s
        rw [(h.zero k hk hb s).1, inner_zero_left, Complex.zero_re]
      have h1 : inner ℂ (e k t) (q k t) = 0 := by
        rw [h.grad k hk t, hb, phaseNormal_zero_left, smul_zero, zero_sub, inner_neg_left,
          inner_phaseNormal, h.contr k hk t, (h.zero k hk hb t).2, inner_zero_right, neg_zero]
      rw [h0, h1, Complex.zero_re, neg_zero]
      exact hasDerivAt_const t 0
    refine (hasDerivAt_re_inner (h.dv k hk hb t) (h.deta k hk hb t)).congr_deriv ?_
    have h1 : inner ℂ (e k t) (q k t) =
        -(inner ℂ (v k t) (Complex.I • phaseContract (freq n k) (q k t))) -
          inner ℂ (w k t) (η k t) := by
      rw [h.grad k hk t, inner_sub_left, inner_phaseNormal n, h.contr k hk t, inner_smul_left,
        inner_phaseNormal, inner_smul_right, Complex.conj_I, neg_mul]
    rw [h1, inner_add_left, inner_add_right, Complex.add_re, Complex.add_re, Complex.sub_re,
      Complex.neg_re]
    linear_combination phase_cancel (phaseA n k) (v k t) (η k t)
  have hF (t : ℝ) : HasDerivAt (fun t => ∑ k ∈ T, (inner ℂ (v k t) (η k t)).re)
      (-∑ k ∈ T, (inner ℂ (e k t) (q k t)).re) t := by
    rw [← Finset.sum_neg_distrib]
    exact HasDerivAt.fun_sum fun k hk => hder k hk t
  have hl : Tendsto (fun t => ∑ k ∈ T, (inner ℂ (v k t) (η k t)).re) atTop (𝓝 0) := by
    have hk (k : PhaseMode d) (hk : k ∈ T) :
        Tendsto (fun t => (inner ℂ (v k t) (η k t)).re) atTop (𝓝 0) := by
      have h1 := (tendsto_of_exp hκ fun t ht => (hd k hk t ht).1).inner (𝕜 := ℂ)
        (tendsto_of_exp hκ fun t ht => (hd k hk t ht).2.1)
      rw [inner_zero_left] at h1
      exact (Complex.continuous_re.tendsto 0).comp h1
    simpa using tendsto_finsetSum T hk
  have hi : IntegrableOn (fun t => -∑ k ∈ T, (inner ℂ (e k t) (q k t)).re) (Ioi 0) := by
    refine (integrable_finsetSum T fun k hk => ?_).neg
    refine Integrable.mono' ((sq_integrable (h.cont_e k hk) hκ fun t ht => (hd k hk t ht).2.2.1).add
      (sq_integrable (h.cont_q k hk) hκ fun t ht => (hd k hk t ht).2.2.2))
      (Complex.continuous_re.comp ((h.cont_e k hk).inner (h.cont_q k hk))).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_)
    change _ ≤ ‖e k t‖ ^ 2 + ‖q k t‖ ^ 2
    nlinarith [two_mul_le_add_sq ‖e k t‖ ‖q k t‖, norm_nonneg (e k t), norm_nonneg (q k t)]
  have := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun t _ => hF t) hi hl
  rw [integral_neg] at this
  linarith

/-- The difference of two solutions is a solution. -/
public theorem Modal.sub {v' η' w' : PhaseMode d → ℝ → PhaseVec (Fin m)}
    {e' q' : PhaseMode d → ℝ → PhaseGrad d m} (h : Modal n T v η w e q)
    (h' : Modal n T v' η' w' e' q') :
    Modal n T (v - v') (η - η') (w - w') (e - e') (q - q') where
  grad k hk t := by
    have hsub (a : Point d) (x y : PhaseVec (Fin m)) :
        phaseNormal a (x - y) = phaseNormal a x - phaseNormal a y := by
      ext i
      simp [phaseNormal, mul_sub]
    simp only [Pi.sub_apply, hsub, h.grad k hk t, h'.grad k hk t, smul_sub]
    abel
  zero k hk hb t := by
    simp [(h.zero k hk hb t).1, (h.zero k hk hb t).2, (h'.zero k hk hb t).1,
      (h'.zero k hk hb t).2]
  contr k hk t := by
    have hsub (x y : PhaseGrad d m) :
        phaseContract n (x - y) = phaseContract n x - phaseContract n y := by
      ext i
      simp [phaseContract, mul_sub]
    simp only [Pi.sub_apply, hsub, h.contr k hk t, h'.contr k hk t]
  dv k hk hb t := by
    refine ((h.dv k hk hb t).sub (h'.dv k hk hb t)).congr_deriv ?_
    simp only [Pi.sub_apply, smul_sub]
    abel
  deta k hk hb t := by
    have hsub (a : Point d) (x y : PhaseGrad d m) :
        phaseContract a (x - y) = phaseContract a x - phaseContract a y := by
      ext i
      simp [phaseContract, mul_sub]
    refine ((h.deta k hk hb t).sub (h'.deta k hk hb t)).congr_deriv ?_
    simp only [Pi.sub_apply, hsub, smul_sub]
    abel
  decay := by
    obtain ⟨C, κ, hκ, hd⟩ := h.decay
    obtain ⟨C', κ', hκ', hd'⟩ := h'.decay
    refine ⟨|C| + |C'|, min κ κ', lt_min hκ hκ', fun k hk t ht => ?_⟩
    have key {E : Type} [NormedAddCommGroup E] (x y : E) (hx : ‖x‖ ≤ C * Real.exp (-(κ * t)))
        (hy : ‖y‖ ≤ C' * Real.exp (-(κ' * t))) :
        ‖x - y‖ ≤ (|C| + |C'|) * Real.exp (-(min κ κ' * t)) := by
      rw [add_mul]
      refine (norm_sub_le _ _).trans (add_le_add (hx.trans ?_) (hy.trans ?_))
      · refine mul_le_mul (le_abs_self _) (Real.exp_le_exp.mpr (neg_le_neg ?_))
          (Real.exp_pos _).le (abs_nonneg _)
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) ht
      · refine mul_le_mul (le_abs_self _) (Real.exp_le_exp.mpr (neg_le_neg ?_))
          (Real.exp_pos _).le (abs_nonneg _)
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) ht
    exact ⟨key _ _ (hd k hk t ht).1 (hd' k hk t ht).1,
      key _ _ (hd k hk t ht).2.1 (hd' k hk t ht).2.1,
      key _ _ (hd k hk t ht).2.2.1 (hd' k hk t ht).2.2.1,
      key _ _ (hd k hk t ht).2.2.2 (hd' k hk t ht).2.2.2⟩
  cont_e k hk := (h.cont_e k hk).sub (h'.cont_e k hk)
  cont_q k hk := (h.cont_q k hk).sub (h'.cont_q k hk)

/-- A solution on more modes is a solution on fewer modes. -/
public theorem Modal.mono {T' : Finset (PhaseMode d)} (h : Modal n T' v η w e q) (hT : T ⊆ T') :
    Modal n T v η w e q where
  grad k hk := h.grad k (hT hk)
  zero k hk := h.zero k (hT hk)
  contr k hk := h.contr k (hT hk)
  dv k hk := h.dv k (hT hk)
  deta k hk := h.deta k (hT hk)
  decay := by
    obtain ⟨C, κ, hκ, hd⟩ := h.decay
    exact ⟨C, κ, hκ, fun k hk => hd k (hT hk)⟩
  cont_e k hk := h.cont_e k (hT hk)
  cont_q k hk := h.cont_q k (hT hk)

/-- Multiplication by a real weight on every mode preserves solutions. -/
public theorem Modal.weight (h : Modal n T v η w e q) (c : PhaseMode d → ℝ) :
    Modal n T (fun k t => c k • v k t) (fun k t => c k • η k t) (fun k t => c k • w k t)
      (fun k t => c k • e k t) (fun k t => c k • q k t) where
  grad k hk t := by
    have hs (a : Point d) (r : ℝ) (x : PhaseVec (Fin m)) :
        phaseNormal a (r • x) = r • phaseNormal a x := by
      ext i
      simp [phaseNormal, mul_left_comm]
    rw [h.grad k hk t, smul_sub, hs, hs, smul_comm]
  zero k hk hb t := by simp [(h.zero k hk hb t).1, (h.zero k hk hb t).2]
  contr k hk t := by
    have hs (r : ℝ) (x : PhaseGrad d m) :
        phaseContract n (r • x) = r • phaseContract n x := by
      ext i
      simp [phaseContract, Finset.mul_sum, mul_left_comm]
    rw [hs, h.contr k hk t]
  dv k hk hb t := by
    refine ((h.dv k hk hb t).const_smul (c k)).congr_deriv ?_
    rw [smul_add, smul_comm]
  deta k hk hb t := by
    have hs (a : Point d) (r : ℝ) (x : PhaseGrad d m) :
        phaseContract a (r • x) = r • phaseContract a x := by
      ext i
      simp [phaseContract, Finset.mul_sum, mul_left_comm]
    refine ((h.deta k hk hb t).const_smul (c k)).congr_deriv ?_
    rw [smul_add, hs, smul_comm, smul_comm (c k) Complex.I]
  decay := by
    obtain ⟨C, κ, hκ, hd⟩ := h.decay
    refine ⟨(∑ k ∈ T, |c k|) * |C|, κ, hκ, fun k hk t ht => ?_⟩
    have key {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E)
        (hx : ‖x‖ ≤ C * Real.exp (-(κ * t))) :
        ‖c k • x‖ ≤ (∑ k ∈ T, |c k|) * |C| * Real.exp (-(κ * t)) := by
      rw [norm_smul, Real.norm_eq_abs, mul_assoc]
      refine mul_le_mul (Finset.single_le_sum (f := fun k => |c k|) (fun _ _ => abs_nonneg _) hk)
        (hx.trans ?_) (norm_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
    exact ⟨key _ (hd k hk t ht).1, key _ (hd k hk t ht).2.1, key _ (hd k hk t ht).2.2.1,
      key _ (hd k hk t ht).2.2.2⟩
  cont_e k hk := (h.cont_e k hk).const_smul (c k)
  cont_q k hk := (h.cont_q k hk).const_smul (c k)

end BoundaryLayers.BallLimit
