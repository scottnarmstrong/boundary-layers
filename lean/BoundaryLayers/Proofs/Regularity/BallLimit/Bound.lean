/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Limit
public import BoundaryLayers.Proofs.Regularity.BallLimit.Layer
import BoundaryLayers.Proofs.Regularity.BallLimit.Interp
import BoundaryLayers.Proofs.Phase.AccretiveWeightedOperator.WeightedOperator
import BoundaryLayers.Proofs.Phase.WeightedSpectraAndLattice.WeightFacts

/-! Bounds in every Sobolev norm for the outputs with finitely many modes, uniform in the number of
modes and in the normal. Used for the energy convergence and the rational tails. -/

open MeasureTheory Set
open scoped BigOperators

noncomputable section

namespace BoundaryLayers.BallLimit

variable {d m : ℕ}

/-- The Sobolev weight of order one. -/
public abbrev wt (k : PhaseMode d) : ℝ := 1 + ‖lattice k‖

public theorem wt_pos (k : PhaseMode d) : 0 < wt k := by
  unfold wt; positivity

public theorem wt_one_le (k : PhaseMode d) : 1 ≤ wt k :=
  le_add_of_nonneg_right (norm_nonneg _)

public theorem phaseWeight_one (s : ℕ) (k : PhaseMode d) : phaseWeight 1 (s : ℤ) k = wt k ^ s := by
  rw [phaseWeight, zpow_natCast, one_mul]

public theorem freq_le (n : Point d) (hn : ‖n‖ = 1) (k : PhaseMode d) :
    ‖freq n k‖ ≤ 2 * Real.pi * wt k := by
  have h : ‖freq n k‖ ≤ ‖phaseFreq k‖ := by
    have h0 : inner ℝ n (freq n k) = 0 := by
      change inner ℝ n (phaseFreq k - inner ℝ n (phaseFreq k) • n) = 0
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn]
      ring
    have h1 : phaseFreq k = freq n k + inner ℝ n (phaseFreq k) • n := by
      change _ = phaseFreq k - inner ℝ n (phaseFreq k) • n + inner ℝ n (phaseFreq k) • n
      rw [sub_add_cancel]
    have h2 : inner ℝ (freq n k) (inner ℝ n (phaseFreq k) • n) = 0 := by
      rw [inner_smul_right, real_inner_comm n (freq n k), h0, mul_zero]
    have h3 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h2
    rw [← h1] at h3
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [sq, sq, h3]
    exact le_add_of_nonneg_right (mul_self_nonneg _)
  refine h.trans ?_
  rw [phaseFreq, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

/-- The coefficient operator of order zero is bounded and accretive. -/
public theorem operator_zero (d : ℕ) : ∃ r : ℕ, ∀ (m : ℕ) (ell M : ℝ), 0 < ell → 0 ≤ M → ∃ K > 0,
    ∀ (A : Coeff d m) (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)),
      SmoothCoefficients A → Elliptic ell A → CoefficientBound r M A → PhaseKernelRep A 1 0 L →
      ‖L‖ ≤ K ∧ ∀ x, ell / 2 * ‖x‖ ^ 2 ≤ (inner ℂ x (L x)).re := by
  obtain ⟨r, h⟩ := PhaseWeightedOperator.proof d 0
  refine ⟨r, fun m ell M hell hM => ?_⟩
  obtain ⟨K, hK, ε, hε, -, h⟩ := h m ell M hell hM
  refine ⟨K, hK, fun A L hs he hb hL => ?_⟩
  obtain ⟨L₀, hac, hrep⟩ := h A he hs hb ε hε le_rfl
  have : L = L₀ := by
    refine lp.ext_continuousLinearMap (by norm_num) fun j => ContinuousLinearMap.ext fun x => ?_
    refine lp.ext (funext fun k => ?_)
    change L (lp.single 2 j x) k = L₀ (lp.single 2 j x) k
    rw [hL, hrep]
    simp [phaseWeight]
  rw [this]
  exact hac

/-- Conjugation of the coefficient by the weight. -/
theorem weighted_coeff {A : Coeff d m} {L Ls : PhaseSeq d (PhaseGrad d m) →L[ℂ]
      PhaseSeq d (PhaseGrad d m)} {ε : ℝ} {σ : ℤ} (hL : PhaseKernelRep A 1 0 L)
    (hLs : PhaseKernelRep A ε σ Ls) (hε : 0 < ε) (T : Finset (PhaseMode d))
    (x : ModeArray T (PhaseGrad d m)) (k : PhaseMode d) :
    Ls (arrayExtend T _ (WithLp.toLp 2 fun j => phaseWeight ε σ j.1 • x j)) k =
      phaseWeight ε σ k • L (arrayExtend T _ x) k := by
  have hx (y : ModeArray T (PhaseGrad d m)) :
      arrayExtend T _ y = ∑ j : T, lp.single 2 j.1 (y j) := by
    simp [arrayExtend, sum_apply]
  rw [hx, hx, map_sum, map_sum, lp.coeFn_sum, lp.coeFn_sum, Finset.sum_apply, Finset.sum_apply,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hLs, hL]
  have h1 : phaseWeight 1 0 k / phaseWeight 1 0 j.1 = 1 := by simp [phaseWeight]
  have hj : phaseWeight ε σ j.1 ≠ 0 :=
    (zpow_pos (by positivity) _).ne'
  rw [h1, one_smul]
  change _ • phaseKernel A (k - j.1) (phaseWeight ε σ j.1 • x j) = _
  rw [ContinuousLinearMap.map_smul_of_tower, smul_smul, div_mul_cancel₀ _ hj]

/-- The two boundary quantities of a solution bound each other. -/
public theorem two_sided {n : Point d} {T : Finset (PhaseMode d)}
    {v η w : PhaseMode d → ℝ → PhaseVec (Fin m)} {e q : PhaseMode d → ℝ → PhaseGrad d m}
    (hn : ‖n‖ = 1) (h : Modal n T v η w e q)
    (C : ModeArray T (PhaseGrad d m) →L[ℂ] ModeArray T (PhaseGrad d m)) {ell M : ℝ}
    (hell : 0 < ell) (hac : ∀ x, ell * ‖x‖ ^ 2 ≤ (inner ℂ x (C x)).re)
    (hb : ∀ x, ‖C x‖ ≤ M * ‖x‖)
    (hq : ∀ t, ∀ k : T, q k.1 t = C (WithLp.toLp 2 fun j : T => e j.1 t) k) :
    (∑ k ∈ T, ‖η k 0‖ ^ 2 / ‖freq n k‖) ≤
        4 * M ^ 4 / ell ^ 2 * ∑ k ∈ T, ‖freq n k‖ * ‖v k 0‖ ^ 2 ∧
      (∑ k ∈ T, ‖freq n k‖ * ‖v k 0‖ ^ 2) ≤
        1 / ell ^ 2 * ∑ k ∈ T, ‖η k 0‖ ^ 2 / ‖freq n k‖ ∧
      (∫ t in Ioi 0, ∑ k ∈ T, ‖e k t‖ ^ 2) ≤
        2 * M ^ 2 / ell ^ 2 * ∑ k ∈ T, ‖freq n k‖ * ‖v k 0‖ ^ 2 := by
  have hIeq : (∫ t in Ioi 0, ∑ k ∈ T, ‖e k t‖ ^ 2) =
      ∫ t in Ioi 0, ‖(WithLp.toLp 2 fun j : T => e j.1 t : ModeArray T (PhaseGrad d m))‖ ^ 2 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [PiLp.norm_sq_eq_of_L2]
    exact (Finset.sum_coe_sort T fun k => ‖e k t‖ ^ 2).symm
  rw [hIeq]
  set A := ∑ k ∈ T, ‖freq n k‖ * ‖v k 0‖ ^ 2 with hA
  set B := ∑ k ∈ T, ‖η k 0‖ ^ 2 / ‖freq n k‖ with hB
  set E : ℝ → ModeArray T (PhaseGrad d m) := fun t => WithLp.toLp 2 fun j : T => e j.1 t with hE
  set I := ∫ t in Ioi 0, ‖E t‖ ^ 2 with hI
  have hnorm (f : PhaseMode d → ℝ → PhaseGrad d m) (t : ℝ) :
      ‖(WithLp.toLp 2 fun j : T => f j.1 t : ModeArray T (PhaseGrad d m))‖ ^ 2 =
        ∑ k ∈ T, ‖f k t‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_coe_sort T fun k => ‖f k t‖ ^ 2
  obtain ⟨c, κ, hκ, hd⟩ := h.decay
  have hie (k) (hk : k ∈ T) := sq_integrable (h.cont_e k hk) hκ fun t ht => (hd k hk t ht).2.2.1
  have hiq (k) (hk : k ∈ T) := sq_integrable (h.cont_q k hk) hκ fun t ht => (hd k hk t ht).2.2.2
  have hIsum : I = ∑ k ∈ T, ∫ t in Ioi 0, ‖e k t‖ ^ 2 := by
    rw [hI, ← integral_finsetSum T hie]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => hnorm e t)
  have hIE : IntegrableOn (fun t => ‖E t‖ ^ 2) (Ioi 0) := by
    have h : (fun t => ‖E t‖ ^ 2) = fun t => ∑ k ∈ T, ‖e k t‖ ^ 2 := funext (hnorm e)
    rw [h]
    exact integrable_finsetSum T hie
  have hAI : A ≤ I := by
    rw [hIsum]
    exact Finset.sum_le_sum fun k hk => potential_le hn h hk
  have hqE (t : ℝ) : (∑ k ∈ T, ‖q k t‖ ^ 2) ≤ M ^ 2 * ‖E t‖ ^ 2 := by
    have h1 : (WithLp.toLp 2 fun j : T => q j.1 t : ModeArray T (PhaseGrad d m)) = C (E t) :=
      PiLp.ext fun k => hq t k
    rw [← hnorm q t, h1, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb _) 2
  have hBI : B ≤ 2 * M ^ 2 * I := by
    calc B ≤ ∑ k ∈ T, 2 * ∫ t in Ioi 0, ‖q k t‖ ^ 2 :=
          Finset.sum_le_sum fun k hk => flux_le hn h hk
      _ = 2 * ∫ t in Ioi 0, ∑ k ∈ T, ‖q k t‖ ^ 2 := by
          rw [← Finset.mul_sum, integral_finsetSum T hiq]
      _ ≤ 2 * ∫ t in Ioi 0, M ^ 2 * ‖E t‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (integral_mono (integrable_finsetSum T hiq)
            (hIE.const_mul _) hqE) zero_le_two
      _ = 2 * M ^ 2 * I := by rw [integral_const_mul, mul_assoc]
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => by positivity
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => by positivity
  have hI0 : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  have hpair : (∑ k ∈ T, (inner ℂ (v k 0) (η k 0)).re) ^ 2 ≤ A * B := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul T
      (fun _ _ => by positivity) (fun _ _ => by positivity) fun k hk => ?_
    by_cases h0 : freq n k = 0
    · rw [(h.zero k hk h0 0).1, inner_zero_left, Complex.zero_re, norm_zero]
      simp
    have hp : ‖freq n k‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    have h1 : |(inner ℂ (v k 0) (η k 0)).re| ≤ ‖v k 0‖ * ‖η k 0‖ :=
      (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) _ _)
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2
    refine h2.trans (le_of_eq ?_)
    field_simp
  have hco : ell * I ≤ ∑ k ∈ T, (inner ℂ (v k 0) (η k 0)).re := by
    rw [← energy_eq h, hI, ← integral_const_mul]
    have hi : IntegrableOn (fun t => ∑ k ∈ T, (inner ℂ (e k t) (q k t)).re) (Ioi 0) := by
      refine integrable_finsetSum T fun k hk => ?_
      refine Integrable.mono' ((hie k hk).add (hiq k hk))
        (Complex.continuous_re.comp
          ((h.cont_e k hk).inner (h.cont_q k hk))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => ?_)
      refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_)
      change _ ≤ ‖e k t‖ ^ 2 + ‖q k t‖ ^ 2
      nlinarith [two_mul_le_add_sq ‖e k t‖ ‖q k t‖, norm_nonneg (e k t), norm_nonneg (q k t)]
    refine integral_mono (hIE.const_mul _) hi fun t => ?_
    refine (hac (E t)).trans (le_of_eq ?_)
    rw [PiLp.inner_apply, Complex.re_sum,
      ← Finset.sum_coe_sort T fun k => (inner ℂ (e k t) (q k t)).re]
    exact Finset.sum_congr rfl fun k _ => by rw [← hq t k]
  clear_value I A B
  have hsq : (ell * I) ^ 2 ≤ A * B :=
    (pow_le_pow_left₀ (mul_nonneg hell.le hI0) hco 2).trans hpair
  have hIA : ell ^ 2 * I ≤ 2 * M ^ 2 * A := by
    rcases hI0.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]; positivity
    refine le_of_mul_le_mul_right ?_ h0
    calc ell ^ 2 * I * I = (ell * I) ^ 2 := by ring
      _ ≤ A * B := hsq
      _ ≤ A * (2 * M ^ 2 * I) := mul_le_mul_of_nonneg_left hBI hA0
      _ = 2 * M ^ 2 * A * I := by ring
  have hIB : ell ^ 2 * I ≤ B := by
    rcases hI0.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]; exact hB0
    refine le_of_mul_le_mul_right ?_ h0
    calc ell ^ 2 * I * I = (ell * I) ^ 2 := by ring
      _ ≤ A * B := hsq
      _ ≤ I * B := mul_le_mul_of_nonneg_right hAI hB0
      _ = B * I := mul_comm _ _
  have he : 0 < ell ^ 2 := pow_pos hell 2
  have hI3 : I ≤ 2 * M ^ 2 / ell ^ 2 * A := by
    rw [div_mul_eq_mul_div, le_div_iff₀ he, mul_comm I]
    exact hIA
  refine ⟨?_, ?_, hI3⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ he]
    calc B * ell ^ 2 ≤ 2 * M ^ 2 * I * ell ^ 2 := mul_le_mul_of_nonneg_right hBI he.le
      _ = 2 * M ^ 2 * (ell ^ 2 * I) := by ring
      _ ≤ 2 * M ^ 2 * (2 * M ^ 2 * A) := mul_le_mul_of_nonneg_left hIA (by positivity)
      _ = 4 * M ^ 4 * A := by ring
  · rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ he]
    calc A * ell ^ 2 ≤ I * ell ^ 2 := mul_le_mul_of_nonneg_right hAI he.le
      _ = ell ^ 2 * I := mul_comm _ _
      _ ≤ B := hIB

/-- The two boundary quantities of the finite layer bound each other in every weighted norm of
integral order. -/
public theorem weighted (d : ℕ) (σ : ℤ) : ∃ r : ℕ, ∀ (m : ℕ) (ell M : ℝ), 0 < ell → 0 ≤ M →
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (A : Coeff d m) (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)),
      SmoothCoefficients A → Elliptic ell A → CoefficientBound r M A → PhaseKernelRep A 1 0 L →
      ∀ (n : Point d) (R : ℕ), ‖n‖ = 1 →
      ∀ (v η w : PhaseMode d → ℝ → PhaseVec (Fin m)) (e q : PhaseMode d → ℝ → PhaseGrad d m),
        Modal n (modeBall d R) v η w e q →
        (∀ t, ∀ k ∈ modeBall d R,
          q k t = L (arrayExtend (modeBall d R) _ (WithLp.toLp 2 fun j => e j.1 t)) k) →
        (∑ k ∈ modeBall d R, (phaseWeight 1 σ k) ^ 2 * (‖η k 0‖ ^ 2 / ‖freq n k‖)) ≤
            C * ∑ k ∈ modeBall d R, (phaseWeight 1 σ k) ^ 2 * (‖freq n k‖ * ‖v k 0‖ ^ 2) ∧
          (∑ k ∈ modeBall d R, (phaseWeight 1 σ k) ^ 2 * (‖freq n k‖ * ‖v k 0‖ ^ 2)) ≤
            C * ∑ k ∈ modeBall d R, (phaseWeight 1 σ k) ^ 2 * (‖η k 0‖ ^ 2 / ‖freq n k‖) ∧
          (∫ t in Ioi 0, ∑ k ∈ modeBall d R, (phaseWeight 1 σ k) ^ 2 * ‖e k t‖ ^ 2) ≤
            C * ∑ k ∈ modeBall d R, (phaseWeight 1 σ k) ^ 2 * (‖freq n k‖ * ‖v k 0‖ ^ 2) := by
  obtain ⟨r, h⟩ := PhaseWeightedOperator.proof d σ
  refine ⟨r, fun m ell M hell hM => ?_⟩
  obtain ⟨K, hK, ε, hε, hε1, h⟩ := h m ell M hell hM
  obtain ⟨_, -, hw⟩ := PhaseWeightFacts.proof d
  obtain ⟨Cw, hCw, hw⟩ := hw σ ε hε hε1
  have hCw0 : 0 ≤ Cw := zero_le_one.trans hCw
  set C₀ : ℝ := 4 * K ^ 4 / (ell / 2) ^ 2 + 1 / (ell / 2) ^ 2 + 2 * K ^ 2 / (ell / 2) ^ 2 with hC₀
  have hC0 : 0 ≤ C₀ := by positivity
  refine ⟨Cw ^ 2 * (C₀ * Cw ^ 2), by positivity, ?_⟩
  intro A L hs he hbd hL n R hn v η w e q hmod hq
  obtain ⟨Ls, hac, hrep⟩ := h A he hs hbd ε hε le_rfl
  set T := modeBall d R
  set c : PhaseMode d → ℝ := fun k => phaseWeight ε σ k with hc
  have hc0 (k : PhaseMode d) : 0 < c k := (hw k).1
  have hts := two_sided hn (hmod.weight c) (coeffB Ls T) (ell := ell / 2) (M := K) (by positivity)
    (coeffB_accretive hac.2 T) (coeffB_norm hac.1 T) (fun t k => by
      rw [coeffB_apply]
      have h := weighted_coeff hL hrep hε T (WithLp.toLp 2 fun j : T => e j.1 t) k.1
      refine Eq.trans ?_ h.symm
      rw [hq t k.1 k.2])
  have key (f g : PhaseMode d → ℝ) (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k)
      (h : (∑ k ∈ T, c k ^ 2 * f k) ≤ C₀ * ∑ k ∈ T, c k ^ 2 * g k) :
      (∑ k ∈ T, (phaseWeight 1 σ k) ^ 2 * f k) ≤
        Cw ^ 2 * (C₀ * Cw ^ 2) * ∑ k ∈ T, (phaseWeight 1 σ k) ^ 2 * g k := by
    have h1 : (∑ k ∈ T, (phaseWeight 1 σ k) ^ 2 * f k) ≤ Cw ^ 2 * ∑ k ∈ T, c k ^ 2 * f k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zpow_nonneg (by positivity) _)
        (hw k).2.2 2) (hf k)
    have h2 : (∑ k ∈ T, c k ^ 2 * g k) ≤
        Cw ^ 2 * ∑ k ∈ T, (phaseWeight 1 σ k) ^ 2 * g k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hc0 k).le (hw k).2.1 2) (hg k)
    calc _ ≤ Cw ^ 2 * (C₀ * (Cw ^ 2 * ∑ k ∈ T, (phaseWeight 1 σ k) ^ 2 * g k)) :=
          h1.trans (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left h2 hC0))
            (sq_nonneg _))
      _ = _ := by ring
  have hη (k : PhaseMode d) : ‖c k • η k 0‖ ^ 2 / ‖freq n k‖ =
      c k ^ 2 * (‖η k 0‖ ^ 2 / ‖freq n k‖) := by
    rw [norm_smul, Real.norm_of_nonneg (hc0 k).le, mul_pow, mul_div_assoc]
  have hv (k : PhaseMode d) : ‖freq n k‖ * ‖c k • v k 0‖ ^ 2 =
      c k ^ 2 * (‖freq n k‖ * ‖v k 0‖ ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg (hc0 k).le, mul_pow]
    ring
  simp only [hη, hv] at hts
  have hf0 (k : PhaseMode d) : 0 ≤ ‖η k 0‖ ^ 2 / ‖freq n k‖ := by positivity
  have hg0 (k : PhaseMode d) : 0 ≤ ‖freq n k‖ * ‖v k 0‖ ^ 2 := by positivity
  have hS1 : 0 ≤ ∑ k ∈ T, c k ^ 2 * (‖freq n k‖ * ‖v k 0‖ ^ 2) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (hg0 k)
  have hS2 : 0 ≤ ∑ k ∈ T, c k ^ 2 * (‖η k 0‖ ^ 2 / ‖freq n k‖) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (hf0 k)
  have h1 : 0 ≤ 4 * K ^ 4 / (ell / 2) ^ 2 := by positivity
  have h2 : 0 ≤ 1 / (ell / 2) ^ 2 := by positivity
  have h3 : 0 ≤ 2 * K ^ 2 / (ell / 2) ^ 2 := by positivity
  refine ⟨key _ _ hf0 hg0 (hts.1.trans (mul_le_mul_of_nonneg_right (by linarith) hS1)),
    key _ _ hg0 hf0 (hts.2.1.trans (mul_le_mul_of_nonneg_right (by linarith) hS2)), ?_⟩
  have he (k : PhaseMode d) (t : ℝ) : ‖c k • e k t‖ ^ 2 = c k ^ 2 * ‖e k t‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (hc0 k).le, mul_pow]
  have h3' := hts.2.2
  simp only [he] at h3'
  obtain ⟨b, κ, hκ, hd⟩ := hmod.decay
  have hie (k) (hk : k ∈ T) := sq_integrable (hmod.cont_e k hk) hκ
    fun t ht => (hd k hk t ht).2.2.1
  have hint (f : PhaseMode d → ℝ) : IntegrableOn (fun t => ∑ k ∈ T, f k * ‖e k t‖ ^ 2) (Ioi 0) :=
    integrable_finsetSum T fun k hk => (hie k hk).const_mul _
  have h4 : (∫ t in Ioi 0, ∑ k ∈ T, (phaseWeight 1 σ k) ^ 2 * ‖e k t‖ ^ 2) ≤
      Cw ^ 2 * ∫ t in Ioi 0, ∑ k ∈ T, c k ^ 2 * ‖e k t‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono (hint _) ((hint _).const_mul _) fun t => ?_
    change _ ≤ Cw ^ 2 * ∑ k ∈ T, c k ^ 2 * ‖e k t‖ ^ 2
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_assoc (Cw ^ 2), ← mul_pow Cw]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zpow_nonneg (by positivity) _)
      (hw k).2.2 2) (sq_nonneg _)
  have h5 : (∑ k ∈ T, c k ^ 2 * (‖freq n k‖ * ‖v k 0‖ ^ 2)) ≤
      Cw ^ 2 * ∑ k ∈ T, (phaseWeight 1 σ k) ^ 2 * (‖freq n k‖ * ‖v k 0‖ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_assoc (Cw ^ 2), ← mul_pow Cw]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hc0 k).le (hw k).2.1 2) (hg0 k)
  have h6 := h3'.trans (mul_le_mul_of_nonneg_right
    (show 2 * K ^ 2 / (ell / 2) ^ 2 ≤ C₀ by linarith) hS1)
  refine (h4.trans (mul_le_mul_of_nonneg_left (h6.trans (mul_le_mul_of_nonneg_left h5 hC0))
    (sq_nonneg _))).trans (le_of_eq ?_)
  ring

/-- The same bounds with the half integral order `s + 1/2`, for the forward graph. -/
theorem half (d s : ℕ) : ∃ r : ℕ, ∀ (m : ℕ) (ell M : ℝ), 0 < ell → 0 ≤ M → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (A : Coeff d m) (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)),
      SmoothCoefficients A → Elliptic ell A → CoefficientBound r M A → PhaseKernelRep A 1 0 L →
      ∀ (n : Point d) (R : ℕ), ‖n‖ = 1 →
      (∀ u, (∑ k : activeModes R n, wt k.1 ^ (2 * s + 1) *
          (‖(forwardGraph (layer L R n).generator) u k‖ ^ 2 / ‖freq n k.1‖)) ≤
          C * ∑ k : activeModes R n, wt k.1 ^ (2 * s + 1) * (‖freq n k.1‖ * ‖u k‖ ^ 2)) ∧
      (∀ h, (∑ k : activeModes R n, wt k.1 ^ (2 * s + 1) *
            (‖freq n k.1‖ * ‖ContinuousLinearMap.inverse (forwardGraph (layer L R n).generator) h
                k‖ ^ 2)) ≤
          C * ∑ k : activeModes R n, wt k.1 ^ (2 * s + 1) * (‖h k‖ ^ 2 / ‖freq n k.1‖)) := by
  obtain ⟨r₁, h₁⟩ := weighted d (s : ℤ)
  obtain ⟨r₂, h₂⟩ := weighted d ((s + 1 : ℕ) : ℤ)
  obtain ⟨r₀, h₀⟩ := operator_zero d
  refine ⟨max r₀ (max r₁ r₂), fun m ell M hell hM => ?_⟩
  obtain ⟨C₁, hC₁, h₁⟩ := h₁ m ell M hell hM
  obtain ⟨C₂, hC₂, h₂⟩ := h₂ m ell M hell hM
  obtain ⟨K, hK, h₀⟩ := h₀ m ell M hell hM
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), fun A L hs he hbd hL n R hn => ?_⟩
  have hmono {r : ℕ} (h : r ≤ max r₀ (max r₁ r₂)) : CoefficientBound r M A :=
    fun j hj => hbd j (hj.trans h)
  obtain ⟨hLK, hac⟩ := h₀ A L hs he (hmono (le_max_left _ _)) hL
  set S := activeModes R n with hS
  have hp (k : S) : 0 < ‖freq n k.1‖ := norm_pos_iff.mpr (mem_active.mp k.2).2
  have hsum (f : PhaseMode d → ℝ) (hf : ∀ k ∈ modeBall d R, k ∉ S → f k = 0) :
      ∑ k ∈ modeBall d R, f k = ∑ k : S, f k.1 := by
    rw [Finset.sum_coe_sort S f]
    exact (Finset.sum_subset (active_sub R n) hf).symm
  -- The bounds at an integral order.
  have int (σ : ℕ) (C : ℝ) (hC : C ≤ max C₁ C₂) (u : ModeArray S (PhaseVec (Fin m)))
      (h : ∀ (v η w : PhaseMode d → ℝ → PhaseVec (Fin m)) (e q : PhaseMode d → ℝ → PhaseGrad d m),
        Modal n (modeBall d R) v η w e q →
        (∀ t, ∀ k ∈ modeBall d R,
          q k t = L (arrayExtend (modeBall d R) _ (WithLp.toLp 2 fun j => e j.1 t)) k) →
        (∑ k ∈ modeBall d R, (phaseWeight 1 (σ : ℤ) k) ^ 2 * (‖η k 0‖ ^ 2 / ‖freq n k‖)) ≤
            C * ∑ k ∈ modeBall d R, (phaseWeight 1 (σ : ℤ) k) ^ 2 * (‖freq n k‖ * ‖v k 0‖ ^ 2) ∧
          (∑ k ∈ modeBall d R, (phaseWeight 1 (σ : ℤ) k) ^ 2 * (‖freq n k‖ * ‖v k 0‖ ^ 2)) ≤
            C * ∑ k ∈ modeBall d R, (phaseWeight 1 (σ : ℤ) k) ^ 2 *
              (‖η k 0‖ ^ 2 / ‖freq n k‖)) :
      (∑ k : S, (wt k.1 ^ σ) ^ 2 * (‖(forwardGraph (layer L R n).generator) u k‖ ^ 2 / ‖freq n
          k.1‖)) ≤
          max C₁ C₂ * ∑ k : S, (wt k.1 ^ σ) ^ 2 * (‖freq n k.1‖ * ‖u k‖ ^ 2) ∧
        (∑ k : S, (wt k.1 ^ σ) ^ 2 * (‖freq n k.1‖ * ‖u k‖ ^ 2)) ≤
          max C₁ C₂ * ∑ k : S, (wt k.1 ^ σ) ^ 2 * (‖(forwardGraph (layer L R n).generator) u k‖ ^ 2
              / ‖freq n k.1‖) := by
    obtain ⟨v, η, w, e, q, hmod, hv, hη, hq⟩ :=
      exists_modal (R := R) hn (by positivity : 0 < ell / 2) hLK hac u
    have h := h v η w e q hmod hq
    have e1 : (∑ k ∈ modeBall d R, (phaseWeight 1 (σ : ℤ) k) ^ 2 * (‖η k 0‖ ^ 2 / ‖freq n k‖)) =
        ∑ k : S, (wt k.1 ^ σ) ^ 2 * (‖(forwardGraph (layer L R n).generator) u k‖ ^ 2 / ‖freq n
            k.1‖) := by
      rw [hsum]
      · exact Finset.sum_congr rfl fun k _ => by
          rw [phaseWeight_one, hη, extend_of_mem S _ k.2]
      · intro k _ hk
        rw [hη, extend_of_notMem _ _ hk, norm_zero, zero_pow two_ne_zero, zero_div, mul_zero]
    have e2 : (∑ k ∈ modeBall d R, (phaseWeight 1 (σ : ℤ) k) ^ 2 * (‖freq n k‖ * ‖v k 0‖ ^ 2)) =
        ∑ k : S, (wt k.1 ^ σ) ^ 2 * (‖freq n k.1‖ * ‖u k‖ ^ 2) := by
      rw [hsum]
      · exact Finset.sum_congr rfl fun k _ => by
          rw [phaseWeight_one, hv, extend_of_mem S _ k.2]
      · intro k _ hk
        rw [hv, extend_of_notMem _ _ hk, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
    rw [e1, e2] at h
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_right hC (Finset.sum_nonneg fun _ _ => by positivity)),
      h.2.trans (mul_le_mul_of_nonneg_right hC (Finset.sum_nonneg fun _ _ => by positivity))⟩
  have i₁ (u) := int s C₁ (le_max_left _ _) u
    (fun v η w e q hm hq =>
      have h := h₁ A L hs he (hmono ((le_max_left _ _).trans (le_max_right _ _))) hL n R hn v η w e
          q hm hq
      ⟨h.1, h.2.1⟩)
  have i₂ (u) := int (s + 1) C₂ (le_max_right _ _) u
    (fun v η w e q hm hq =>
      have h := h₂ A L hs he (hmono ((le_max_right _ _).trans (le_max_right _ _))) hL n R hn v η w
          e q hm hq
      ⟨h.1, h.2.1⟩)
  -- Interpolation between the orders `s` and `s + 1`.
  have hC : 0 ≤ max C₁ C₂ := hC₁.trans (le_max_left _ _)
  have interp (Y : ModeArray S (PhaseVec (Fin m)) →L[ℂ] ModeArray S (PhaseVec (Fin m)))
      (a b : ℝ → ℝ) (ha : ∀ p, 0 < p → 0 < a p) (fa fb : ℝ → ℝ → ℝ)
      (hfa : ∀ (p c x : ℝ), 0 < p → (c * a p * x) ^ 2 = c ^ 2 * fa p x)
      (hfb : ∀ (p c x : ℝ), 0 < p → (c * b p * x) ^ 2 = c ^ 2 * fb p x)
      (h1 : ∀ u, (∑ k : S, (wt k.1 ^ s) ^ 2 * fb ‖freq n k.1‖ ‖Y u k‖) ≤
        max C₁ C₂ * ∑ k : S, (wt k.1 ^ s) ^ 2 * fa ‖freq n k.1‖ ‖u k‖)
      (h2 : ∀ u, (∑ k : S, (wt k.1 ^ (s + 1)) ^ 2 * fb ‖freq n k.1‖ ‖Y u k‖) ≤
        max C₁ C₂ * ∑ k : S, (wt k.1 ^ (s + 1)) ^ 2 * fa ‖freq n k.1‖ ‖u k‖)
      (u : ModeArray S (PhaseVec (Fin m))) :
      (∑ k : S, wt k.1 ^ (2 * s + 1) * fb ‖freq n k.1‖ ‖Y u k‖) ≤
        max C₁ C₂ * ∑ k : S, wt k.1 ^ (2 * s + 1) * fa ‖freq n k.1‖ ‖u k‖ := by
    have h := weight_interp Y (α := fun k : S => wt k.1 ^ s * a ‖freq n k.1‖)
      (β := fun k : S => wt k.1 ^ s * b ‖freq n k.1‖) (δ := fun k : S => wt k.1)
      (fun k => mul_pos (pow_pos (wt_pos _) _) (ha _ (hp k))) (fun k => wt_pos _) hC
      (fun x => by
        simp only [hfa _ _ _ (hp _), hfb _ _ _ (hp _)]
        exact h1 x)
      (fun x => by
        have hpow (k : S) (c : ℝ) : wt k.1 * (wt k.1 ^ s * c) = wt k.1 ^ (s + 1) * c := by ring
        simp only [hpow, hfa _ _ _ (hp _), hfb _ _ _ (hp _)]
        exact h2 x) u
    have hpow (k : S) (c : ℝ) : (√(wt k.1) * (wt k.1 ^ s * c)) = (√(wt k.1) * wt k.1 ^ s) * c := by
      ring
    have hsq (k : S) : (√(wt k.1) * wt k.1 ^ s) ^ 2 = wt k.1 ^ (2 * s + 1) := by
      rw [mul_pow, Real.sq_sqrt (wt_pos _).le]
      ring
    simp only [hpow, hfa _ _ _ (hp _), hfb _ _ _ (hp _), hsq] at h
    exact h
  have hsq1 (p c x : ℝ) (hp : 0 < p) : (c * √p * x) ^ 2 = c ^ 2 * (p * x ^ 2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hp.le, mul_assoc]
  have hsq2 (p c x : ℝ) (hp : 0 < p) : (c * (√p)⁻¹ * x) ^ 2 = c ^ 2 * (x ^ 2 / p) := by
    rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hp.le]
    ring
  refine ⟨fun u => interp (forwardGraph (layer L R n).generator) Real.sqrt (fun p => (√p)⁻¹)
      (fun p hp => Real.sqrt_pos.mpr hp)
    (fun p x => p * x ^ 2) (fun p x => x ^ 2 / p) hsq1 hsq2 (fun u => (i₁ u).1)
    (fun u => (i₂ u).1) u, fun h => ?_⟩
  have hsurj (h) : (forwardGraph (layer L R n).generator)
      (ContinuousLinearMap.inverse (forwardGraph (layer L R n).generator) h) = h :=
    graph_surj (R := R) hn (by positivity : 0 < ell / 2) hLK hac h
  refine interp (ContinuousLinearMap.inverse (forwardGraph (layer L R n).generator))
      (fun p => (√p)⁻¹) Real.sqrt
    (fun p hp => inv_pos.mpr (Real.sqrt_pos.mpr hp)) (fun p x => x ^ 2 / p)
    (fun p x => p * x ^ 2) hsq2 hsq1 (fun u => ?_) (fun u => ?_) h
  · have := (i₁ (ContinuousLinearMap.inverse (forwardGraph (layer L R n).generator) u)).2
    rwa [hsurj] at this
  · have := (i₂ (ContinuousLinearMap.inverse (forwardGraph (layer L R n).generator) u)).2
    rwa [hsurj] at this

public theorem ballFlux_apply (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (R : ℕ) (n : Point d) (f : PhaseSeq d (PhaseVec (Fin m))) :
    ballFlux L R n f = arrayExtend (activeModes R n) _
      (forwardGraph (layer L R n).generator (arrayRestrict (activeModes R n) _ f)) := rfl

public theorem ballGradient_apply (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (R : ℕ) (n : Point d) (g : PhaseSeq d (PhaseGrad d m)) :
    ballGradient L R n g = arrayExtend (modeBall d R) _ ((layer L R n).tangent
      (ContinuousLinearMap.inverse (forwardGraph (layer L R n).generator)
        (ContinuousLinearMap.adjoint (layer L R n).tangent
          (arrayRestrict (modeBall d R) _ g)))) := rfl

public theorem ballGradient_of_mem
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (R : ℕ) (n : Point d) (g : PhaseSeq d (PhaseGrad d m)) {k : PhaseMode d}
    (hk : k ∈ modeBall d R) :
    ballGradient L R n g k = Complex.I • phaseNormal (freq n k)
      (arrayExtend (activeModes R n) _
        (ContinuousLinearMap.inverse (forwardGraph (layer L R n).generator)
          (ContinuousLinearMap.adjoint (layer L R n).tangent
            (arrayRestrict (modeBall d R) _ g))) k) := by
  rw [ballGradient_apply, extend_of_mem _ _ hk]
  exact tangent_apply _ ⟨k, hk⟩

/-- The conormal datum of a tangential field is controlled mode by mode. -/
public theorem datum_le (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (R : ℕ) (n : Point d) (g : PhaseSeq d (PhaseGrad d m)) (k : activeModes R n) :
    ‖ContinuousLinearMap.adjoint (layer L R n).tangent (arrayRestrict (modeBall d R) _ g) k‖ ≤
      ‖freq n k.1‖ * ‖g k.1‖ := by
  rw [adjoint_tangent, norm_neg, norm_smul, Complex.norm_I, one_mul,
    extend_of_mem _ _ (active_sub R n k.2), restrict_apply]
  exact norm_phaseContract_le _ _

/-- The Sobolev norm of an array supported on a finite set. -/
public theorem phaseNorm_finite {F : Type*} [NormedAddCommGroup F] (s : ℕ) (u : PhaseMode d → F)
    (S : Finset (PhaseMode d)) (h : ∀ k ∉ S, u k = 0) :
    phaseNorm (s : ℤ) u = √(∑ k ∈ S, (wt k ^ s * ‖u k‖) ^ 2) := by
  rw [phaseNorm, tsum_eq_sum (s := S)]
  · exact congrArg _ (Finset.sum_congr rfl fun k _ => by rw [phaseWeight_one])
  · intro k hk
    rw [h k hk, norm_zero, mul_zero, sq, mul_zero]

public theorem sum_le_phaseNorm {F : Type*} [NormedAddCommGroup F] (s : ℕ) (u : PhaseMode d → F)
    (hu : ModeSobolev (s : ℤ) u) (S : Finset (PhaseMode d)) :
    ∑ k ∈ S, (wt k ^ s * ‖u k‖) ^ 2 ≤ phaseNorm (s : ℤ) u ^ 2 := by
  rw [phaseNorm, Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
  unfold ModeSobolev at hu
  simp only [phaseWeight_one] at hu ⊢
  exact hu.sum_le_tsum S fun _ _ => sq_nonneg _

/-- Both outputs are bounded, with the loss of one derivative. -/
public theorem bound (d s : ℕ) : ∃ r : ℕ, ∀ (m : ℕ) (ell M : ℝ), 0 < ell → 0 ≤ M → ∃ C > 0,
    ∀ (A : Coeff d m) (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)),
      SmoothCoefficients A → Elliptic ell A → CoefficientBound r M A → PhaseKernelRep A 1 0 L →
      ∀ (n : Point d) (R : ℕ), ‖n‖ = 1 →
        (∀ f : PhaseSeq d (PhaseVec (Fin m)), ModeSobolev ((s + 1 : ℕ) : ℤ) f →
          phaseNorm (s : ℤ) (ballFlux L R n f) ≤ C * phaseNorm ((s + 1 : ℕ) : ℤ) f) ∧
        ∀ g : PhaseSeq d (PhaseGrad d m), ModeSobolev ((s + 1 : ℕ) : ℤ) g →
          phaseNorm (s : ℤ) (ballGradient L R n g) ≤ C * phaseNorm ((s + 1 : ℕ) : ℤ) g := by
  obtain ⟨r, h⟩ := half d s
  refine ⟨r, fun m ell M hell hM => ?_⟩
  obtain ⟨C₀, hC₀, h⟩ := h m ell M hell hM
  set C : ℝ := 2 * Real.pi * √C₀ + 1 with hCdef
  have hC : 0 < C := by positivity
  have hC2 : (2 * Real.pi) ^ 2 * C₀ ≤ C ^ 2 := by
    have : (2 * Real.pi * √C₀) ^ 2 = (2 * Real.pi) ^ 2 * C₀ := by
      rw [mul_pow, Real.sq_sqrt hC₀]
    rw [← this]
    exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) 2
  refine ⟨C, hC, fun A L hs he hbd hL n R hn => ?_⟩
  obtain ⟨h1, h2⟩ := h A L hs he hbd hL n R hn
  set S := activeModes R n with hS
  have hp (k : S) : 0 < ‖freq n k.1‖ := norm_pos_iff.mpr (mem_active.mp k.2).2
  have hpw (k : S) := freq_le n hn k.1
  -- The common conclusion.
  have final {F G : Type} [NormedAddCommGroup F] [NormedAddCommGroup G]
      (a : PhaseMode d → F) (b : PhaseMode d → G) (T : Finset (PhaseMode d))
      (hT : ∀ k ∉ T, a k = 0) (hb : ModeSobolev ((s + 1 : ℕ) : ℤ) b)
      (h : ∑ k ∈ T, (wt k ^ s * ‖a k‖) ^ 2 ≤
        (2 * Real.pi) ^ 2 * C₀ * ∑ k : S, (wt k.1 ^ (s + 1) * ‖b k.1‖) ^ 2) :
      phaseNorm (s : ℤ) a ≤ C * phaseNorm ((s + 1 : ℕ) : ℤ) b := by
    rw [phaseNorm_finite s a T hT]
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hC.le (Real.sqrt_nonneg _), h.trans ?_⟩
    rw [mul_pow C, Finset.sum_coe_sort S fun k => (wt k ^ (s + 1) * ‖b k‖) ^ 2]
    exact mul_le_mul hC2 (sum_le_phaseNorm _ b hb S)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  have step (x : ℝ) (k : S) : wt k.1 ^ (2 * s + 1) * (‖freq n k.1‖ * x ^ 2) ≤
      2 * Real.pi * (wt k.1 ^ (s + 1) * x) ^ 2 := by
    have h0 : 0 ≤ wt k.1 ^ (2 * s + 1) := pow_nonneg (wt_pos _).le _
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hpw k) (sq_nonneg x)) h0).trans
      (le_of_eq ?_)
    ring
  have low (x : ℝ) (hx : 0 ≤ x) (k : S) : (wt k.1 ^ s) ^ 2 * (‖freq n k.1‖ * x) ≤
      2 * Real.pi * (wt k.1 ^ (2 * s + 1) * x) := by
    have h0 : 0 ≤ (wt k.1 ^ s) ^ 2 := sq_nonneg _
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hpw k) hx) h0).trans
      (le_of_eq ?_)
    ring
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  refine ⟨fun f hf => ?_, fun g hg => ?_⟩
  · set u := arrayRestrict S _ f with hu
    set X := forwardGraph (layer L R n).generator
    refine final _ f S (fun k hk => by rw [ballFlux_apply, extend_of_notMem _ _ hk]) hf ?_
    have e : (∑ k ∈ S, (wt k ^ s * ‖ballFlux L R n f k‖) ^ 2) =
        ∑ k : S, (wt k.1 ^ s) ^ 2 * (‖freq n k.1‖ * (‖X u k‖ ^ 2 / ‖freq n k.1‖)) := by
      rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ballFlux_apply, extend_of_mem _ _ k.2, mul_pow, mul_div_cancel₀ _ (hp k).ne']
    rw [e]
    calc _ ≤ ∑ k : S, 2 * Real.pi * (wt k.1 ^ (2 * s + 1) * (‖X u k‖ ^ 2 / ‖freq n k.1‖)) :=
          Finset.sum_le_sum fun k _ => low _ (by positivity) k
      _ ≤ 2 * Real.pi * (C₀ * ∑ k : S, wt k.1 ^ (2 * s + 1) * (‖freq n k.1‖ * ‖u k‖ ^ 2)) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (h1 u) hpi
      _ ≤ 2 * Real.pi * (C₀ * ∑ k : S, 2 * Real.pi * (wt k.1 ^ (s + 1) * ‖f k.1‖) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun k _ => ?_) hC₀) hpi
          have : u k = f k.1 := restrict_apply _ _ _
          rw [this]
          exact step _ k
      _ = _ := by rw [← Finset.mul_sum]; ring
  · set y := ContinuousLinearMap.adjoint (layer L R n).tangent
      (arrayRestrict (modeBall d R) _ g) with hy
    set X := forwardGraph (layer L R n).generator with hX
    set u := ContinuousLinearMap.inverse X y with hu
    have hval (k : PhaseMode d) (hk : k ∈ modeBall d R) :
        ‖ballGradient L R n g k‖ = ‖freq n k‖ * ‖arrayExtend S _ u k‖ := by
      rw [ballGradient_of_mem L R n g hk, norm_smul, Complex.norm_I, one_mul, norm_phaseNormal]
    have hzero (k : PhaseMode d) (hk : k ∉ S) : ballGradient L R n g k = 0 := by
      by_cases hkT : k ∈ modeBall d R
      · rw [← norm_eq_zero, hval k hkT, extend_of_notMem _ _ hk, norm_zero, mul_zero]
      · rw [ballGradient_apply, extend_of_notMem _ _ hkT]
    refine final _ g S hzero hg ?_
    have e : (∑ k ∈ S, (wt k ^ s * ‖ballGradient L R n g k‖) ^ 2) =
        ∑ k : S, (wt k.1 ^ s) ^ 2 * (‖freq n k.1‖ * (‖freq n k.1‖ * ‖u k‖ ^ 2)) := by
      rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hval _ (active_sub R n k.2), extend_of_mem _ _ k.2]
      ring
    rw [e]
    calc _ ≤ ∑ k : S, 2 * Real.pi * (wt k.1 ^ (2 * s + 1) * (‖freq n k.1‖ * ‖u k‖ ^ 2)) :=
          Finset.sum_le_sum fun k _ => low _ (by positivity) k
      _ ≤ 2 * Real.pi * (C₀ * ∑ k : S, wt k.1 ^ (2 * s + 1) * (‖y k‖ ^ 2 / ‖freq n k.1‖)) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (h2 y) hpi
      _ ≤ 2 * Real.pi * (C₀ * ∑ k : S, 2 * Real.pi * (wt k.1 ^ (s + 1) * ‖g k.1‖) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun k _ => ?_) hC₀) hpi
          refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (wt_pos _).le _)) (step _ k)
          rw [div_le_iff₀ (hp k)]
          refine (pow_le_pow_left₀ (norm_nonneg _) (datum_le L R n g k) 2).trans (le_of_eq ?_)
          ring
      _ = _ := by rw [← Finset.mul_sum]; ring

end BoundaryLayers.BallLimit

namespace BoundaryLayers

public theorem RegBallBound.proof : RegBallBound.Stmt := by
  intro d s
  have h := BallLimit.bound d s
  simpa only [Nat.cast_add, Nat.cast_one] using h

end BoundaryLayers
