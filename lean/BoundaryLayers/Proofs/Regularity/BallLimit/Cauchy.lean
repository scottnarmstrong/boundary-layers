/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.BallLimit.Bound

/-! The outputs with `R` and with more than `R` modes differ by less than every power of `1 / R`.
Used for the energy convergence and the rational tails. -/

open MeasureTheory Set
open scoped BigOperators

noncomputable section

namespace BoundaryLayers.BallLimit

variable {d m : ℕ}

theorem mem_ball {R : ℕ} {k : PhaseMode d} : k ∈ modeBall d R ↔ ‖lattice k‖ ≤ R := by
  classical
  rw [modeBall, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  have hi : |(k i : ℝ)| ≤ (R : ℝ) := by
    have := PiLp.norm_apply_le (lattice k) i
    rw [Real.norm_eq_abs] at this
    exact this.trans h
  rw [abs_le] at hi
  rw [Finset.mem_Icc]
  exact_mod_cast hi

theorem ball_mono {R R' : ℕ} (h : R ≤ R') : modeBall d R ⊆ modeBall d R' := fun _ hk =>
  mem_ball.mpr ((mem_ball.mp hk).trans (by exact_mod_cast h))

theorem active_mono {R R' : ℕ} (h : R ≤ R') (n : Point d) : activeModes R n ⊆ activeModes R' n :=
  fun _ hk => mem_active.mpr ⟨ball_mono h (mem_active.mp hk).1, (mem_active.mp hk).2⟩

/-- A solution whose coefficient flux is the compressed coefficient up to an error, and whose
boundary pairing vanishes, is controlled by the error. -/
theorem error_bound {n : Point d} {T : Finset (PhaseMode d)}
    {v η w : PhaseMode d → ℝ → PhaseVec (Fin m)} {e q : PhaseMode d → ℝ → PhaseGrad d m}
    (hn : ‖n‖ = 1) (h : Modal n T v η w e q)
    (C : ModeArray T (PhaseGrad d m) →L[ℂ] ModeArray T (PhaseGrad d m)) {ell M : ℝ}
    (hell : 0 < ell) (hac : ∀ x, ell * ‖x‖ ^ 2 ≤ (inner ℂ x (C x)).re)
    (hb : ∀ x, ‖C x‖ ≤ M * ‖x‖)
    (hp : ∑ k ∈ T, (inner ℂ (v k 0) (η k 0)).re = 0)
    (g : ℝ → ℝ) (hg : IntegrableOn g (Ioi 0))
    (hρ : ∀ t, ‖C (WithLp.toLp 2 fun j : T => e j.1 t) - WithLp.toLp 2 fun j : T => q j.1 t‖ ^ 2
      ≤ g t) :
    (∑ k ∈ T, ‖freq n k‖ * ‖v k 0‖ ^ 2) ≤
        (1 / ell ^ 2 + 4 * M ^ 2 / ell ^ 2 + 4) * ∫ t in Ioi 0, g t ∧
      (∑ k ∈ T, ‖η k 0‖ ^ 2 / ‖freq n k‖) ≤
        (1 / ell ^ 2 + 4 * M ^ 2 / ell ^ 2 + 4) * ∫ t in Ioi 0, g t := by
  set E : ℝ → ModeArray T (PhaseGrad d m) := fun t => WithLp.toLp 2 fun j : T => e j.1 t with hE
  set Q : ℝ → ModeArray T (PhaseGrad d m) := fun t => WithLp.toLp 2 fun j : T => q j.1 t with hQ
  have hnorm (f : PhaseMode d → ℝ → PhaseGrad d m) (t : ℝ) :
      ‖(WithLp.toLp 2 fun j : T => f j.1 t : ModeArray T (PhaseGrad d m))‖ ^ 2 =
        ∑ k ∈ T, ‖f k t‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_coe_sort T fun k => ‖f k t‖ ^ 2
  obtain ⟨c, κ, hκ, hd⟩ := h.decay
  have hie (k) (hk : k ∈ T) := sq_integrable (h.cont_e k hk) hκ fun t ht => (hd k hk t ht).2.2.1
  have hiq (k) (hk : k ∈ T) := sq_integrable (h.cont_q k hk) hκ fun t ht => (hd k hk t ht).2.2.2
  have hIE : IntegrableOn (fun t => ‖E t‖ ^ 2) (Ioi 0) := by
    have h : (fun t => ‖E t‖ ^ 2) = fun t => ∑ k ∈ T, ‖e k t‖ ^ 2 := funext (hnorm e)
    rw [h]
    exact integrable_finsetSum T hie
  have hinner (t : ℝ) : (inner ℂ (E t) (Q t)).re = ∑ k ∈ T, (inner ℂ (e k t) (q k t)).re := by
    rw [PiLp.inner_apply, Complex.re_sum,
      ← Finset.sum_coe_sort T fun k => (inner ℂ (e k t) (q k t)).re]
  have hiEQ : IntegrableOn (fun t => (inner ℂ (E t) (Q t)).re) (Ioi 0) := by
    simp only [hinner]
    refine integrable_finsetSum T fun k hk => ?_
    refine Integrable.mono' ((hie k hk).add (hiq k hk))
      (Complex.continuous_re.comp ((h.cont_e k hk).inner (h.cont_q k hk))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_)
    change _ ≤ ‖e k t‖ ^ 2 + ‖q k t‖ ^ 2
    nlinarith [two_mul_le_add_sq ‖e k t‖ ‖q k t‖, norm_nonneg (e k t), norm_nonneg (q k t)]
  have hzero : (∫ t in Ioi 0, (inner ℂ (E t) (Q t)).re) = 0 := by
    simp only [hinner]
    rw [energy_eq h, hp]
  set I := ∫ t in Ioi 0, ‖E t‖ ^ 2 with hI
  set J := ∫ t in Ioi 0, g t with hJ
  have hg0 (t : ℝ) : 0 ≤ g t := (sq_nonneg _).trans (hρ t)
  have hJ0 : 0 ≤ J := integral_nonneg hg0
  have hpt (t : ℝ) : ell / 2 * ‖E t‖ ^ 2 ≤ (inner ℂ (E t) (Q t)).re + 1 / (2 * ell) * g t := by
    set ρ := C (E t) - Q t with hρdef
    have h1 : (inner ℂ (E t) (C (E t))).re = (inner ℂ (E t) (Q t)).re + (inner ℂ (E t) ρ).re := by
      rw [hρdef, inner_sub_right, Complex.sub_re]
      ring
    have h2 : (inner ℂ (E t) ρ).re ≤ ‖E t‖ * ‖ρ‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) _ _)
    have h3 : ‖E t‖ * ‖ρ‖ ≤ ell / 2 * ‖E t‖ ^ 2 + 1 / (2 * ell) * ‖ρ‖ ^ 2 := by
      have h0 : 0 ≤ 1 / (2 * ell) * (ell * ‖E t‖ - ‖ρ‖) ^ 2 := by positivity
      have h4 : 1 / (2 * ell) * (ell * ‖E t‖ - ‖ρ‖) ^ 2 =
          ell / 2 * ‖E t‖ ^ 2 + 1 / (2 * ell) * ‖ρ‖ ^ 2 - ‖E t‖ * ‖ρ‖ := by
        field_simp
        ring
      linarith
    have h5 : 1 / (2 * ell) * ‖ρ‖ ^ 2 ≤ 1 / (2 * ell) * g t :=
      mul_le_mul_of_nonneg_left (hρ t) (by positivity)
    have h6 := hac (E t)
    linarith
  have hIJ : I ≤ 1 / ell ^ 2 * J := by
    have h1 : ell / 2 * I ≤ 1 / (2 * ell) * J := by
      have h2 := integral_mono (hIE.const_mul (ell / 2)) (hiEQ.add (hg.const_mul (1 / (2 * ell))))
        hpt
      simp only [Pi.add_apply] at h2
      rw [integral_add hiEQ (hg.const_mul _), hzero, zero_add, integral_const_mul,
        integral_const_mul] at h2
      exact h2
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / ell)
    have e1 : 2 / ell * (ell / 2 * I) = I := by field_simp
    have e2 : 2 / ell * (1 / (2 * ell) * J) = 1 / ell ^ 2 * J := by field_simp
    rwa [e1, e2] at h3
  have hq (t : ℝ) : (∑ k ∈ T, ‖q k t‖ ^ 2) ≤ 2 * M ^ 2 * ‖E t‖ ^ 2 + 2 * g t := by
    rw [← hnorm q t]
    change ‖Q t‖ ^ 2 ≤ _
    have h1 : ‖Q t‖ ≤ M * ‖E t‖ + ‖C (E t) - Q t‖ := by
      have := norm_sub_le (C (E t)) (C (E t) - Q t)
      rw [sub_sub_cancel] at this
      exact this.trans (add_le_add (hb _) le_rfl)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 := add_sq_le (a := M * ‖E t‖) (b := ‖C (E t) - Q t‖)
    have h4 := hρ t
    change ‖C (E t) - Q t‖ ^ 2 ≤ g t at h4
    rw [mul_pow] at h3
    linarith
  have hA : (∑ k ∈ T, ‖freq n k‖ * ‖v k 0‖ ^ 2) ≤ I := by
    refine (Finset.sum_le_sum fun k hk => potential_le hn h hk).trans (le_of_eq ?_)
    rw [← integral_finsetSum T hie, hI]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => (hnorm e t).symm)
  have hB : (∑ k ∈ T, ‖η k 0‖ ^ 2 / ‖freq n k‖) ≤ 4 * M ^ 2 * I + 4 * J := by
    calc _ ≤ ∑ k ∈ T, 2 * ∫ t in Ioi 0, ‖q k t‖ ^ 2 :=
          Finset.sum_le_sum fun k hk => flux_le hn h hk
      _ = 2 * ∫ t in Ioi 0, ∑ k ∈ T, ‖q k t‖ ^ 2 := by
          rw [← Finset.mul_sum, integral_finsetSum T hiq]
      _ ≤ 2 * ∫ t in Ioi 0, (2 * M ^ 2 * ‖E t‖ ^ 2 + 2 * g t) :=
          mul_le_mul_of_nonneg_left (integral_mono (integrable_finsetSum T hiq)
            ((hIE.const_mul _).add (hg.const_mul _)) hq) zero_le_two
      _ = 4 * M ^ 2 * I + 4 * J := by
          rw [integral_add (hIE.const_mul _) (hg.const_mul _), integral_const_mul,
            integral_const_mul]
          ring
  clear_value I J
  have h1 : 0 ≤ 1 / ell ^ 2 * J := by positivity
  have h2 : 0 ≤ 4 * M ^ 2 / ell ^ 2 * J := by positivity
  have h3 : 4 * M ^ 2 * I ≤ 4 * M ^ 2 / ell ^ 2 * J := by
    refine (mul_le_mul_of_nonneg_left hIJ (by positivity)).trans (le_of_eq ?_)
    ring
  have h4 : (1 / ell ^ 2 + 4 * M ^ 2 / ell ^ 2 + 4) * J =
      1 / ell ^ 2 * J + 4 * M ^ 2 / ell ^ 2 * J + 4 * J := by ring
  constructor <;> linarith

/-- The boundary values of the solutions with `R` and with `R'` modes, when one of the two boundary
data agree on the modes of length at most `R`. -/
theorem compare (d N : ℕ) : ∃ r : ℕ, ∀ (m : ℕ) (ell M : ℝ), 0 < ell → 0 ≤ M →
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (A : Coeff d m) (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)),
      SmoothCoefficients A → Elliptic ell A → CoefficientBound r M A → PhaseKernelRep A 1 0 L →
      ∀ (n : Point d) (R R' : ℕ), ‖n‖ = 1 → 1 ≤ R → R ≤ R' →
      ∀ (u : ModeArray (activeModes R n) (PhaseVec (Fin m)))
        (u' : ModeArray (activeModes R' n) (PhaseVec (Fin m))),
        ((∀ k ∈ modeBall d R, arrayExtend (activeModes R n) _ u k =
            arrayExtend (activeModes R' n) _ u' k) ∨
          ∀ k ∈ modeBall d R,
            arrayExtend (activeModes R n) _ (forwardGraph (layer L R n).generator u) k =
            arrayExtend (activeModes R' n) _ (forwardGraph (layer L R' n).generator u') k) →
        let B := C * (((R : ℝ) ^ N)⁻¹) ^ 2 *
          ∑ k ∈ modeBall d R', (wt k ^ N) ^ 2 *
            (‖freq n k‖ * ‖arrayExtend (activeModes R' n) _ u' k‖ ^ 2)
        (∑ k ∈ modeBall d R, ‖freq n k‖ * ‖arrayExtend (activeModes R n) _ u k -
            arrayExtend (activeModes R' n) _ u' k‖ ^ 2) ≤ B ∧
        (∑ k ∈ modeBall d R,
          ‖arrayExtend (activeModes R n) _ (forwardGraph (layer L R n).generator u) k -
            arrayExtend (activeModes R' n) _ (forwardGraph (layer L R' n).generator u') k‖ ^ 2 /
              ‖freq n k‖) ≤ B := by
  obtain ⟨r₀, h₀⟩ := operator_zero d
  obtain ⟨r₁, h₁⟩ := weighted d (N : ℤ)
  refine ⟨max r₀ r₁, fun m ell M hell hM => ?_⟩
  obtain ⟨K, hK, h₀⟩ := h₀ m ell M hell hM
  obtain ⟨C₁, hC₁, h₁⟩ := h₁ m ell M hell hM
  set Cd : ℝ := 1 / (ell / 2) ^ 2 + 4 * K ^ 2 / (ell / 2) ^ 2 + 4 with hCd
  have hCd0 : 0 ≤ Cd := by positivity
  refine ⟨Cd * (K ^ 2 * C₁), by positivity,
    fun A L hs he hbd hL n R R' hn hR hRR u u' hag => ?_⟩
  intro B
  obtain ⟨hLK, hac⟩ := h₀ A L hs he (fun j hj => hbd j (hj.trans (le_max_left _ _))) hL
  have hell2 : 0 < ell / 2 := by positivity
  obtain ⟨v, η, w, e, q, hmod, hv, hη, hq⟩ := exists_modal (R := R) hn hell2 hLK hac u
  obtain ⟨v', η', w', e', q', hmod', hv', hη', hq'⟩ := exists_modal (R := R') hn hell2 hLK hac u'
  set T := modeBall d R with hT
  set T' := modeBall d R' with hT'
  have hTT : T ⊆ T' := ball_mono hRR
  have hΔ := hmod.sub (hmod'.mono hTT)
  have hI := (h₁ A L hs he (fun j hj => hbd j (hj.trans (le_max_right _ _))) hL n R' hn
    v' η' w' e' q' hmod' hq').2.2
  simp only [phaseWeight_one] at hI
  obtain ⟨c, κ, hκ, hd⟩ := hmod'.decay
  have hie (k) (hk : k ∈ T') :=
    sq_integrable (hmod'.cont_e k hk) hκ fun t ht => (hd k hk t ht).2.2.1
  set G : ℝ → ℝ := fun t => ∑ k ∈ T', (wt k ^ N) ^ 2 * ‖e' k t‖ ^ 2 with hG
  have hGi : IntegrableOn G (Ioi 0) := integrable_finsetSum T' fun k hk => (hie k hk).const_mul _
  set ρ : ℝ := (((R : ℝ) ^ N)⁻¹) ^ 2 with hρ
  have hρ0 : 0 ≤ ρ := sq_nonneg _
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  -- The part of the larger solution outside of the smaller ball.
  have herr (t : ℝ) : ‖coeffB L T (WithLp.toLp 2 fun j : T => (e - e') j.1 t) -
      WithLp.toLp 2 fun j : T => (q - q') j.1 t‖ ^ 2 ≤ K ^ 2 * ρ * G t := by
    set x : ModeArray T' (PhaseGrad d m) :=
      WithLp.toLp 2 fun j : T' => if j.1 ∈ T then 0 else e' j.1 t with hx
    set y : ModeArray T (PhaseGrad d m) := WithLp.toLp 2 fun j : T => e j.1 t with hy
    set z : ModeArray T (PhaseGrad d m) := WithLp.toLp 2 fun j : T => e' j.1 t with hz
    have hxz : arrayExtend T' _ x = arrayExtend T' _ (WithLp.toLp 2 fun j : T' => e' j.1 t) -
        arrayExtend T _ z := by
      refine lp.ext (funext fun k => ?_)
      rw [lp.coeFn_sub, Pi.sub_apply]
      by_cases hk : k ∈ T'
      · rw [extend_of_mem _ _ hk, extend_of_mem _ _ hk]
        change (if k ∈ T then 0 else e' k t) = e' k t - _
        split
        next h => rw [extend_of_mem _ _ h]; exact (sub_self _).symm
        next h => rw [extend_of_notMem _ _ h, sub_zero]
      · rw [extend_of_notMem _ _ hk, extend_of_notMem _ _ hk,
          extend_of_notMem _ _ fun h => hk (hTT h), sub_zero]
    have heq : coeffB L T (WithLp.toLp 2 fun j : T => (e - e') j.1 t) -
        (WithLp.toLp 2 fun j : T => (q - q') j.1 t) =
        arrayRestrict T _ (L (arrayExtend T' _ x)) := by
      have h1 : (WithLp.toLp 2 fun j : T => (e - e') j.1 t) = y - z := rfl
      refine PiLp.ext fun k => ?_
      rw [restrict_apply, h1, hxz, map_sub L, lp.coeFn_sub, Pi.sub_apply, map_sub,
        PiLp.sub_apply, PiLp.sub_apply, coeffB_apply, coeffB_apply]
      change _ - _ - (q k.1 t - q' k.1 t) = _
      rw [hq t k.1 k.2, hq' t k.1 (hTT k.2)]
      abel
    have hxG : ‖x‖ ^ 2 ≤ ρ * G t := by
      rw [PiLp.norm_sq_eq_of_L2, hG]
      dsimp only
      rw [Finset.mul_sum, ← Finset.sum_coe_sort T' fun k => ρ * ((wt k ^ N) ^ 2 * ‖e' k t‖ ^ 2)]
      refine Finset.sum_le_sum fun k _ => ?_
      change ‖if k.1 ∈ T then 0 else e' k.1 t‖ ^ 2 ≤ _
      split
      next h =>
        rw [norm_zero, zero_pow two_ne_zero]
        exact mul_nonneg hρ0 (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      next h =>
        have h1 : (R : ℝ) ≤ wt k.1 := by
          have : ¬‖lattice k.1‖ ≤ R := fun h' => h (mem_ball.mpr h')
          have := not_le.mp this
          unfold wt
          linarith
        have h2 : 1 ≤ ρ * (wt k.1 ^ N) ^ 2 := by
          rw [hρ, ← mul_pow, inv_mul_eq_div]
          refine one_le_pow₀ ((one_le_div (pow_pos hR0 _)).mpr ?_)
          exact pow_le_pow_left₀ hR0.le h1 N
        rw [← mul_assoc]
        exact le_mul_of_one_le_left (sq_nonneg _) h2
    have h1 : ‖arrayRestrict T _ (L (arrayExtend T' _ x))‖ ≤ K * ‖x‖ := by
      refine (ContinuousLinearMap.le_of_opNorm_le _ (norm_restrict_le T) _).trans ?_
      rw [one_mul, ← norm_extend T' x]
      exact L.le_of_opNorm_le hLK _
    rw [heq]
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left hxG (sq_nonneg _)
  have hpair : ∑ k ∈ T, (inner ℂ ((v - v') k 0) ((η - η') k 0)).re = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    simp only [Pi.sub_apply, hv, hv', hη, hη']
    rcases hag with h | h
    · rw [h k hk, sub_self, inner_zero_left, Complex.zero_re]
    · rw [h k hk, sub_self, inner_zero_right, Complex.zero_re]
  have h := error_bound hn hΔ (coeffB L T) hell2 (coeffB_accretive hac T) (coeffB_norm hLK T)
    hpair (fun t => K ^ 2 * ρ * G t) (hGi.const_mul _) herr
  simp only [Pi.sub_apply, hv, hv', hη, hη', integral_const_mul] at h
  have hfinal : Cd * (K ^ 2 * ρ * ∫ t in Ioi 0, G t) ≤ B := by
    simp only [hv'] at hI
    calc _ ≤ Cd * (K ^ 2 * ρ * (C₁ * ∑ k ∈ T', (wt k ^ N) ^ 2 *
          (‖freq n k‖ * ‖arrayExtend (activeModes R' n) _ u' k‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI
            (mul_nonneg (sq_nonneg _) hρ0)) hCd0
      _ = B := by simp only [B]; ring
  exact ⟨h.1.trans hfinal, h.2.trans hfinal⟩

/-- The difference of two outputs: the modes of length at most `R` and the other modes. -/
theorem assemble {G H : Type} [NormedAddCommGroup G] [NormedAddCommGroup H] {s N R R' : ℕ}
    (hR : 1 ≤ R) (hRR : R ≤ R') (out a a' : PhaseMode d → G)
    (f : PhaseMode d → H) (hf : ModeSobolev ((N + s + 2 : ℕ) : ℤ) f)
    (hout : ∀ k, out k = a' k - a k) (ha : ∀ k ∉ modeBall d R, a k = 0)
    (ha' : ∀ k ∉ modeBall d R', a' k = 0) {Cb Cc X : ℝ} (hCc : 0 ≤ Cc)
    (hb : ModeSobolev ((s + N + 1 : ℕ) : ℤ) f →
      phaseNorm ((s + N : ℕ) : ℤ) a' ≤ Cb * phaseNorm ((s + N + 1 : ℕ) : ℤ) f)
    (hX : X ≤ Cc * (((R : ℝ) ^ (N + s + 1))⁻¹) ^ 2 *
      (2 * Real.pi * phaseNorm ((N + s + 2 : ℕ) : ℤ) f ^ 2))
    (hin : ∑ k ∈ modeBall d R, (wt k ^ s * ‖out k‖) ^ 2 ≤
      2 * Real.pi * (2 * R) ^ (2 * s + 1) * X) :
    phaseNorm (s : ℤ) out ≤
      √((2 * Real.pi) ^ 2 * 2 ^ (2 * s + 1) * Cc + Cb ^ 2) * ((R : ℝ) ^ N)⁻¹ *
        phaseNorm ((N + s + 2 : ℕ) : ℤ) f := by
  set Z := phaseNorm ((N + s + 2 : ℕ) : ℤ) f with hZ
  have hZ0 : 0 ≤ Z := Real.sqrt_nonneg _
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (0 : ℝ) < R := by linarith
  set ρ : ℝ := (((R : ℝ) ^ N)⁻¹) ^ 2 with hρ
  have hρ0 : 0 ≤ ρ := sq_nonneg _
  have hmono : ∀ k : PhaseMode d, (wt k ^ (s + N + 1) * ‖f k‖) ^ 2 ≤
      (wt k ^ (N + s + 2) * ‖f k‖) ^ 2 := fun k => by
    refine pow_le_pow_left₀ (mul_nonneg (pow_nonneg (wt_pos _).le _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (wt_one_le _) (by omega)) (norm_nonneg _)) 2
  have hsum : Summable fun k => (wt k ^ (N + s + 2) * ‖f k‖) ^ 2 := by
    have h := hf
    unfold ModeSobolev at h
    simpa only [phaseWeight_one] using h
  have hf' : ModeSobolev ((s + N + 1 : ℕ) : ℤ) f := by
    unfold ModeSobolev
    simp only [phaseWeight_one]
    exact hsum.of_nonneg_of_le (fun _ => sq_nonneg _) hmono
  have hZ' : phaseNorm ((s + N + 1 : ℕ) : ℤ) f ≤ Z := by
    rw [hZ, phaseNorm, phaseNorm]
    refine Real.sqrt_le_sqrt ?_
    simp only [phaseWeight_one]
    exact (hsum.of_nonneg_of_le (fun _ => sq_nonneg _) hmono).tsum_le_tsum hmono hsum
  have hTT : modeBall d R ⊆ modeBall d R' := ball_mono hRR
  have hzero (k) (hk : k ∉ modeBall d R') : out k = 0 := by
    rw [hout, ha' k hk, ha k fun h => hk (hTT h), sub_zero]
  rw [phaseNorm_finite s out _ hzero]
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (inv_nonneg.mpr (pow_nonneg hR0.le _))) hZ0, ?_⟩
  have hC0 : 0 ≤ (2 * Real.pi) ^ 2 * 2 ^ (2 * s + 1) * Cc + Cb ^ 2 :=
    add_nonneg (mul_nonneg (by positivity) hCc) (sq_nonneg _)
  rw [mul_pow, mul_pow, Real.sq_sqrt hC0, ← hρ, ← Finset.sum_sdiff hTT]
  have hIn : ∑ k ∈ modeBall d R, (wt k ^ s * ‖out k‖) ^ 2 ≤
      (2 * Real.pi) ^ 2 * 2 ^ (2 * s + 1) * Cc * ρ * Z ^ 2 := by
    have hpow : (R : ℝ) ^ (2 * s + 1) * (((R : ℝ) ^ (N + s + 1))⁻¹) ^ 2 ≤ ρ := by
      have h1 : (((R : ℝ) ^ (N + s + 1))⁻¹) ^ 2 = ρ * (((R : ℝ) ^ (s + 1))⁻¹) ^ 2 := by
        rw [hρ, ← mul_pow, ← mul_inv, ← pow_add, add_assoc]
      have h2 : (R : ℝ) ^ (2 * s + 1) * (((R : ℝ) ^ (s + 1))⁻¹) ^ 2 ≤ 1 := by
        rw [inv_pow, ← pow_mul, ← div_eq_mul_inv, div_le_one (pow_pos hR0 _)]
        exact pow_le_pow_right₀ hR1 (by omega)
      rw [h1, mul_left_comm]
      exact mul_le_of_le_one_right hρ0 h2
    have h0 : 0 ≤ 2 * Real.pi * (2 * (R : ℝ)) ^ (2 * s + 1) := by positivity
    refine hin.trans ((mul_le_mul_of_nonneg_left hX h0).trans ?_)
    have e : 2 * Real.pi * (2 * (R : ℝ)) ^ (2 * s + 1) *
        (Cc * (((R : ℝ) ^ (N + s + 1))⁻¹) ^ 2 * (2 * Real.pi * Z ^ 2)) =
        ((2 * Real.pi) ^ 2 * 2 ^ (2 * s + 1) * Cc * Z ^ 2) *
          ((R : ℝ) ^ (2 * s + 1) * (((R : ℝ) ^ (N + s + 1))⁻¹) ^ 2) := by
      rw [mul_pow 2 (R : ℝ)]
      ring
    have e' : (2 * Real.pi) ^ 2 * 2 ^ (2 * s + 1) * Cc * ρ * Z ^ 2 =
        ((2 * Real.pi) ^ 2 * 2 ^ (2 * s + 1) * Cc * Z ^ 2) * ρ := by ring
    rw [e, e']
    exact mul_le_mul_of_nonneg_left hpow (mul_nonneg (mul_nonneg (by positivity) hCc)
      (sq_nonneg _))
  have hOut : ∑ k ∈ modeBall d R' \ modeBall d R, (wt k ^ s * ‖out k‖) ^ 2 ≤
      Cb ^ 2 * ρ * Z ^ 2 := by
    have h1 : ∑ k ∈ modeBall d R' \ modeBall d R, (wt k ^ s * ‖out k‖) ^ 2 ≤
        ρ * ∑ k ∈ modeBall d R', (wt k ^ (s + N) * ‖a' k‖) ^ 2 := by
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum fun k hk => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          fun _ _ _ => mul_nonneg hρ0 (sq_nonneg _))
      have hk' := (Finset.mem_sdiff.mp hk).2
      have hw : (R : ℝ) ≤ wt k := by
        have : ¬‖lattice k‖ ≤ R := fun h' => hk' (mem_ball.mpr h')
        have := not_le.mp this
        unfold wt
        linarith
      have h2 : 1 ≤ ρ * (wt k ^ N) ^ 2 := by
        rw [hρ, ← mul_pow, inv_mul_eq_div]
        refine one_le_pow₀ ((one_le_div (pow_pos hR0 _)).mpr ?_)
        exact pow_le_pow_left₀ hR0.le hw N
      rw [hout, ha k hk', sub_zero]
      have e : ρ * (wt k ^ (s + N) * ‖a' k‖) ^ 2 =
          (ρ * (wt k ^ N) ^ 2) * (wt k ^ s * ‖a' k‖) ^ 2 := by ring
      rw [e]
      exact le_mul_of_one_le_left (sq_nonneg _) h2
    have h2 := hb hf'
    rw [phaseNorm_finite (s + N) a' _ ha'] at h2
    have h3 : √(∑ k ∈ modeBall d R', (wt k ^ (s + N) * ‖a' k‖) ^ 2) ≤ |Cb| * Z :=
      h2.trans (mul_le_mul (le_abs_self _) hZ' (Real.sqrt_nonneg _) (abs_nonneg _))
    have h4 := (Real.sqrt_le_iff.mp h3).2
    rw [mul_pow, sq_abs] at h4
    refine h1.trans ((mul_le_mul_of_nonneg_left h4 hρ0).trans (le_of_eq ?_))
    ring
  refine (add_le_add hOut hIn).trans (le_of_eq ?_)
  ring

theorem cauchy (d s N : ℕ) : ∃ r s' : ℕ, ∀ (m : ℕ) (ell M : ℝ), 0 < ell → 0 ≤ M → ∃ C > 0,
    ∀ (A : Coeff d m) (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)),
      SmoothCoefficients A → Elliptic ell A → CoefficientBound r M A → PhaseKernelRep A 1 0 L →
      ∀ (n : Point d) (R R' : ℕ), ‖n‖ = 1 → 1 ≤ R → R ≤ R' →
        (∀ f : PhaseSeq d (PhaseVec (Fin m)), ModeSobolev (s' : ℤ) f →
          phaseNorm (s : ℤ) (ballFlux L R' n f - ballFlux L R n f :
              PhaseSeq d (PhaseVec (Fin m))) ≤
            C * ((R : ℝ) ^ N)⁻¹ * phaseNorm (s' : ℤ) f) ∧
        ∀ g : PhaseSeq d (PhaseGrad d m), ModeSobolev (s' : ℤ) g →
          phaseNorm (s : ℤ) (ballGradient L R' n g - ballGradient L R n g :
              PhaseSeq d (PhaseGrad d m)) ≤
            C * ((R : ℝ) ^ N)⁻¹ * phaseNorm (s' : ℤ) g := by
  obtain ⟨r₁, h₁⟩ := bound d (s + N)
  obtain ⟨r₂, h₂⟩ := compare d (N + s + 1)
  obtain ⟨r₃, h₃⟩ := weighted d ((N + s + 1 : ℕ) : ℤ)
  obtain ⟨r₀, h₀⟩ := operator_zero d
  refine ⟨max r₀ (max r₁ (max r₂ r₃)), N + s + 2, fun m ell M hell hM => ?_⟩
  obtain ⟨Cb, hCb, h₁⟩ := h₁ m ell M hell hM
  obtain ⟨C₂, hC₂, h₂⟩ := h₂ m ell M hell hM
  obtain ⟨C₃, hC₃, h₃⟩ := h₃ m ell M hell hM
  obtain ⟨K, -, h₀⟩ := h₀ m ell M hell hM
  set Cc : ℝ := C₂ * (1 + C₃) with hCc
  have hCc0 : 0 ≤ Cc := mul_nonneg hC₂ (by linarith)
  set C : ℝ := √((2 * Real.pi) ^ 2 * 2 ^ (2 * s + 1) * Cc + Cb ^ 2) with hC
  have hCpos : 0 < C := Real.sqrt_pos.mpr
    (add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) hCc0) (pow_pos hCb 2))
  refine ⟨C, hCpos, fun A L hs he hbd hL n R R' hn hR hRR => ?_⟩
  have hmono {r : ℕ} (h : r ≤ max r₀ (max r₁ (max r₂ r₃))) : CoefficientBound r M A :=
    fun j hj => hbd j (hj.trans h)
  obtain ⟨hLK, hac⟩ := h₀ A L hs he (hmono (le_max_left _ _)) hL
  have hb₁ := h₁ A L hs he
    (hmono ((le_max_left _ _).trans (le_max_right _ _))) hL n R' hn
  have hb₂ := h₂ A L hs he (hmono (((le_max_left _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _))) hL n R R' hn hR hRR
  have hb₃ := h₃ A L hs he (hmono (((le_max_right _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _))) hL n R' hn
  have hTT : modeBall d R ⊆ modeBall d R' := ball_mono hRR
  set S := activeModes R n with hS
  set S' := activeModes R' n with hS'
  have hwR (k : PhaseMode d) (hk : k ∈ modeBall d R) : wt k ≤ 2 * R := by
    have h1 := mem_ball.mp hk
    have h2 : (1 : ℝ) ≤ R := by exact_mod_cast hR
    unfold wt
    linarith
  have low (k : PhaseMode d) (hk : k ∈ modeBall d R) (x : ℝ) (hx : 0 ≤ x) :
      (wt k ^ s) ^ 2 * (‖freq n k‖ * x) ≤ 2 * Real.pi * (2 * R) ^ (2 * s + 1) * x := by
    have h1 : (wt k ^ s) ^ 2 * ‖freq n k‖ ≤ 2 * Real.pi * (2 * R) ^ (2 * s + 1) := by
      refine (mul_le_mul_of_nonneg_left (freq_le n hn k) (sq_nonneg _)).trans ?_
      have e : (wt k ^ s) ^ 2 * (2 * Real.pi * wt k) = 2 * Real.pi * wt k ^ (2 * s + 1) := by
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (wt_pos _).le (hwR k hk) _)
        (by positivity)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 hx
  -- The weighted boundary energy of the potential of the larger problem.
  have hsum {H : Type} [NormedAddCommGroup H] (f : PhaseMode d → H)
      (hf : ModeSobolev ((N + s + 2 : ℕ) : ℤ) f) (y : PhaseMode d → ℝ)
      (hy : ∀ k ∈ modeBall d R', y k ≤ 2 * Real.pi * (wt k ^ (N + s + 2) * ‖f k‖) ^ 2) :
      ∑ k ∈ modeBall d R', y k ≤ 2 * Real.pi * phaseNorm ((N + s + 2 : ℕ) : ℤ) f ^ 2 := by
    refine (Finset.sum_le_sum hy).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_le_phaseNorm _ f hf _) (by positivity)
  have step (k : PhaseMode d) (x : ℝ) : (wt k ^ (N + s + 1)) ^ 2 * (‖freq n k‖ * x ^ 2) ≤
      2 * Real.pi * (wt k ^ (N + s + 2) * x) ^ 2 := by
    have h0 : 0 ≤ (wt k ^ (N + s + 1)) ^ 2 := sq_nonneg _
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (freq_le n hn k)
      (sq_nonneg x)) h0).trans ?_
    have e : (wt k ^ (N + s + 1)) ^ 2 * (2 * Real.pi * wt k * x ^ 2) =
        2 * Real.pi * (x ^ 2 * wt k ^ (2 * (N + s + 1) + 1)) := by ring
    have e' : (wt k ^ (N + s + 2) * x) ^ 2 = x ^ 2 * wt k ^ (2 * (N + s + 2)) := by ring
    rw [e, e']
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (wt_one_le _) (by omega)) (sq_nonneg _)) (by positivity)
  refine ⟨fun f hf => ?_, fun g hg => ?_⟩
  · set u := arrayRestrict S _ f with hu
    set u' := arrayRestrict S' _ f with hu'
    have hval (U : Finset (PhaseMode d)) (k : PhaseMode d) (hk : k ∈ U) :
        arrayExtend U _ (arrayRestrict U _ f) k = f k := by
      rw [extend_of_mem _ _ hk, restrict_apply]
    have hag : ∀ k ∈ modeBall d R, arrayExtend S _ u k = arrayExtend S' _ u' k := by
      intro k hk
      by_cases h : k ∈ S
      · rw [hu, hu', hval S k h, hval S' k (active_mono hRR n h)]
      · have h' : k ∉ S' := fun h' => h (mem_active.mpr ⟨hk, (mem_active.mp h').2⟩)
        rw [extend_of_notMem _ _ h, extend_of_notMem _ _ h']
    have hcmp := (hb₂ u u' (Or.inl hag)).2
    have hA : (∑ k ∈ modeBall d R', (wt k ^ (N + s + 1)) ^ 2 *
        (‖freq n k‖ * ‖arrayExtend S' _ u' k‖ ^ 2)) ≤
        2 * Real.pi * phaseNorm ((N + s + 2 : ℕ) : ℤ) f ^ 2 := by
      refine hsum f hf _ fun k _ => ?_
      by_cases h : k ∈ S'
      · rw [hu', hval S' k h]
        exact step k _
      · rw [extend_of_notMem _ _ h, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
        positivity
    have hzero (U : Finset (PhaseMode d)) (x : ModeArray U (PhaseVec (Fin m)))
        (hU : U ⊆ modeBall d R) : ∀ k ∉ modeBall d R, arrayExtend U _ x k = 0 :=
      fun k hk => extend_of_notMem _ _ fun h => hk (hU h)
    refine assemble (s := s) (N := N) (R := R) (R' := R') hR hRR _
      (ballFlux L R n f) (ballFlux L R' n f) f hf (fun k => by rw [lp.coeFn_sub, Pi.sub_apply])
      (fun k hk => by
        rw [ballFlux_apply, extend_of_notMem _ _ fun h => hk (active_sub R n h)])
      (fun k hk => by
        rw [ballFlux_apply, extend_of_notMem _ _ fun h => hk (active_sub R' n h)])
      (Cc := Cc) hCc0 (X := ∑ k ∈ modeBall d R, ‖arrayExtend S _
          (forwardGraph (layer L R n).generator u) k -
        arrayExtend S' _ (forwardGraph (layer L R' n).generator u') k‖ ^ 2 / ‖freq n k‖)
      (hb₁.1 f) ?_ ?_
    · refine hcmp.trans (mul_le_mul (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) hA
        (Finset.sum_nonneg fun _ _ => by positivity) (mul_nonneg hCc0 (sq_nonneg _)))
      exact le_mul_of_one_le_right hC₂ (le_add_of_nonneg_right hC₃)
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [lp.coeFn_sub, Pi.sub_apply, ballFlux_apply, ballFlux_apply, norm_sub_rev, mul_pow]
      by_cases h0 : freq n k = 0
      · have h : k ∉ S := fun h => (mem_active.mp h).2 h0
        have h' : k ∉ S' := fun h => (mem_active.mp h).2 h0
        rw [extend_of_notMem _ _ h, extend_of_notMem _ _ h', sub_zero, norm_zero,
          zero_pow two_ne_zero, mul_zero, zero_div, mul_zero]
      have hp : ‖freq n k‖ ≠ 0 := norm_ne_zero_iff.mpr h0
      refine le_trans (le_of_eq ?_) (low k hk _ (by positivity))
      rw [mul_div_cancel₀ _ hp]
  · set y := ContinuousLinearMap.adjoint (layer L R n).tangent
      (arrayRestrict (modeBall d R) _ g) with hy
    set y' := ContinuousLinearMap.adjoint (layer L R' n).tangent
      (arrayRestrict (modeBall d R') _ g) with hy'
    set u := ContinuousLinearMap.inverse (forwardGraph (layer L R n).generator) y with hu
    set u' := ContinuousLinearMap.inverse (forwardGraph (layer L R' n).generator) y' with hu'
    have hell2 : 0 < ell / 2 := by positivity
    have hX : forwardGraph (layer L R n).generator u = y :=
      graph_surj (R := R) hn hell2 hLK hac y
    have hX' : forwardGraph (layer L R' n).generator u' = y' :=
      graph_surj (R := R') hn hell2 hLK hac y'
    have hyv (R₀ : ℕ) (k : PhaseMode d) (h : k ∈ activeModes R₀ n) :
        arrayExtend (activeModes R₀ n) _ (ContinuousLinearMap.adjoint (layer L R₀ n).tangent
          (arrayRestrict (modeBall d R₀) _ g)) k =
          -(Complex.I • phaseContract (freq n k) (g k)) := by
      rw [extend_of_mem _ _ h, adjoint_tangent, extend_of_mem _ _ (active_sub R₀ n h),
        restrict_apply]
    have hag : ∀ k ∈ modeBall d R, arrayExtend S _ y k = arrayExtend S' _ y' k := by
      intro k hk
      by_cases h : k ∈ S
      · rw [hy, hy', hyv R k h, hyv R' k (active_mono hRR n h)]
      · have h' : k ∉ S' := fun h' => h (mem_active.mpr ⟨hk, (mem_active.mp h').2⟩)
        rw [extend_of_notMem _ _ h, extend_of_notMem _ _ h']
    have hcmp := (hb₂ u u' (Or.inr (by rw [hX, hX']; exact hag))).1
    have hAB : (∑ k ∈ modeBall d R', (wt k ^ (N + s + 1)) ^ 2 *
          (‖freq n k‖ * ‖arrayExtend S' _ u' k‖ ^ 2)) ≤
        C₃ * ∑ k ∈ modeBall d R', (wt k ^ (N + s + 1)) ^ 2 *
          (‖arrayExtend S' _ y' k‖ ^ 2 / ‖freq n k‖) := by
      obtain ⟨v, η, w, e, q, hm, hv, hη, hq⟩ :=
        exists_modal (R := R') hn hell2 hLK hac u'
      have h := (hb₃ v η w e q hm hq).2.1
      simp only [phaseWeight_one, hv, hη, hX'] at h
      exact h
    have hB : (∑ k ∈ modeBall d R', (wt k ^ (N + s + 1)) ^ 2 *
          (‖arrayExtend S' _ y' k‖ ^ 2 / ‖freq n k‖)) ≤
        2 * Real.pi * phaseNorm ((N + s + 2 : ℕ) : ℤ) g ^ 2 := by
      refine hsum g hg _ fun k _ => ?_
      by_cases h : k ∈ S'
      · have hp : 0 < ‖freq n k‖ := norm_pos_iff.mpr (mem_active.mp h).2
        have h1 : ‖arrayExtend S' _ y' k‖ ≤ ‖freq n k‖ * ‖g k‖ := by
          rw [extend_of_mem _ _ h]
          exact datum_le L R' n g ⟨k, h⟩
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (step k _)
        rw [div_le_iff₀ hp]
        refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (le_of_eq ?_)
        ring
      · rw [extend_of_notMem _ _ h, norm_zero, zero_pow two_ne_zero, zero_div, mul_zero]
        positivity
    have hA := hAB.trans (mul_le_mul_of_nonneg_left hB hC₃)
    have hgrad (R₀ : ℕ) (k : PhaseMode d) (hk : k ∈ modeBall d R₀) :
        ballGradient L R₀ n g k = Complex.I • phaseNormal (freq n k)
          (arrayExtend (activeModes R₀ n) _
            (ContinuousLinearMap.inverse (forwardGraph (layer L R₀ n).generator)
              (ContinuousLinearMap.adjoint (layer L R₀ n).tangent
                (arrayRestrict (modeBall d R₀) _ g))) k) :=
      ballGradient_of_mem L R₀ n g hk
    have hout (R₀ : ℕ) (k : PhaseMode d) (hk : k ∉ modeBall d R₀) : ballGradient L R₀ n g k = 0 :=
        by
      rw [ballGradient_apply, extend_of_notMem _ _ hk]
    refine assemble (s := s) (N := N) (R := R) (R' := R') hR hRR _
      (ballGradient L R n g) (ballGradient L R' n g) g hg
      (fun k => by rw [lp.coeFn_sub, Pi.sub_apply]) (hout R) (hout R')
      (Cc := Cc) hCc0 (X := ∑ k ∈ modeBall d R, ‖freq n k‖ *
        ‖arrayExtend S _ u k - arrayExtend S' _ u' k‖ ^ 2)
      (hb₁.2 g) ?_ ?_
    · refine hcmp.trans ?_
      have e : Cc * (((R : ℝ) ^ (N + s + 1))⁻¹) ^ 2 *
            (2 * Real.pi * phaseNorm ((N + s + 2 : ℕ) : ℤ) g ^ 2) =
          C₂ * (((R : ℝ) ^ (N + s + 1))⁻¹) ^ 2 * ((1 + C₃) *
            (2 * Real.pi * phaseNorm ((N + s + 2 : ℕ) : ℤ) g ^ 2)) := by
        rw [hCc]
        ring
      rw [e]
      refine mul_le_mul_of_nonneg_left (hA.trans ?_) (mul_nonneg hC₂ (sq_nonneg _))
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [lp.coeFn_sub, Pi.sub_apply, hgrad R' k (hTT hk), hgrad R k hk, ← hy, ← hy', ← hu, ← hu']
      have hs' (x z : PhaseVec (Fin m)) : phaseNormal (freq n k) x - phaseNormal (freq n k) z =
          phaseNormal (freq n k) (x - z) := by
        ext i
        simp [phaseNormal, mul_sub]
      rw [← smul_sub, hs', norm_smul, Complex.norm_I, one_mul, norm_phaseNormal, norm_sub_rev,
        mul_pow, mul_pow, sq ‖freq n k‖, mul_assoc ‖freq n k‖]
      exact low k hk _ (by positivity)

end BoundaryLayers.BallLimit

namespace BoundaryLayers

public theorem RegBallCauchy.proof : RegBallCauchy.Stmt := by
  intro d s N
  exact BallLimit.cauchy d s N

end BoundaryLayers
