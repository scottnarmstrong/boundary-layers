/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Tail
import BoundaryLayers.Proofs.Regularity.Symbol.Exact
import BoundaryLayers.Proofs.Regularity.BallExact.Arrays
import BoundaryLayers.Proofs.Regularity.BallLimit.Arrays
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The homogenized matrices with the shifted frequencies `k - j`, `|k| ≤ R` (the matrices `A_{R,j}` of the paper):
they solve a coercive problem of finite dimension, and they converge to the homogenized matrix. -/

open Filter Topology

noncomputable section

namespace BoundaryLayers.RegShifted

variable {d m : ℕ}

/-- The gradients with the frequencies `k - j`, `k` in the ball and `k ≠ j`. -/
private def gradSum (R : ℕ) (j : PhaseMode d) :
    ((modeBall d R).erase j → PhaseVec (Fin m)) →ₗ[ℂ] PhaseSeq d (PhaseGrad d m) :=
  ∑ k : (modeBall d R).erase j,
    ((lp.singleContinuousLinearMap ℂ (fun _ : PhaseMode d => PhaseGrad d m) 2 k.1).toLinearMap.comp
      ((Complex.I • (normalMap (phaseFreq k.1 - phaseFreq j)).toLinearMap).comp (LinearMap.proj k)))

private theorem gradSum_apply (R : ℕ) (j : PhaseMode d) (c : (modeBall d R).erase j → PhaseVec (Fin m)) :
    gradSum R j c = ∑ k : (modeBall d R).erase j,
      lp.single 2 k.1 (Complex.I • phaseNormal (phaseFreq k.1 - phaseFreq j) (c k)) := by
  rw [gradSum, LinearMap.sum_apply]
  rfl

private theorem gradSum_mem (R : ℕ) (j : PhaseMode d) (c : (modeBall d R).erase j → PhaseVec (Fin m))
    (k : (modeBall d R).erase j) :
    gradSum R j c k.1 = Complex.I • phaseNormal (phaseFreq k.1 - phaseFreq j) (c k) := by
  classical
  rw [gradSum_apply, lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single k]
  · exact lp.single_apply_self _ _ _
  · intro q _ hq
    exact lp.single_apply_ne _ _ _ (fun h => hq (Subtype.ext h.symm))
  · simp

private theorem gradSum_notMem (R : ℕ) (j : PhaseMode d) (c : (modeBall d R).erase j → PhaseVec (Fin m))
    (k : PhaseMode d) (hk : k ∉ (modeBall d R).erase j) : gradSum R j c k = 0 := by
  classical
  rw [gradSum_apply, lp.coeFn_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun q _ => lp.single_apply_ne _ _ _ (fun h : k = q.1 => hk (h ▸ q.2))

private theorem inner_gradSum (R : ℕ) (j : PhaseMode d) (c : (modeBall d R).erase j → PhaseVec (Fin m))
    (F : PhaseSeq d (PhaseGrad d m))
    (hF : ∀ k ∈ modeBall d R, k ≠ j → phaseContract (phaseFreq k - phaseFreq j) (F k) = 0) :
    inner ℂ (gradSum R j c) F = 0 := by
  rw [gradSum_apply, sum_inner]
  refine Finset.sum_eq_zero fun k _ => ?_
  obtain ⟨hkj, hk⟩ := Finset.mem_erase.mp k.2
  rw [lp.inner_single_left, inner_smul_left, BallLimit.inner_phaseNormal, hF k.1 hk hkj, inner_zero_right,
    mul_zero]

/-- The solution of the problem with the shifted frequencies. -/
private theorem shifted_solution (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    {ell M : ℝ} (hell : 0 < ell) (hL : PhaseAccretive ell M L) (R : ℕ) (j : PhaseMode d) :
    ∃ Em : PhaseGrad d m →L[ℂ] PhaseSeq d (PhaseGrad d m), ∀ ζ,
      (∃ c, Em ζ = lp.single 2 j ζ + gradSum R j c) ∧
      (∀ c, inner ℂ (gradSum R j c) (L (Em ζ)) = 0) ∧
      (∀ k ∈ modeBall d R, k ≠ j → phaseContract (phaseFreq k - phaseFreq j) (L (Em ζ) k) = 0) := by
  classical
  let V : Submodule ℂ (PhaseSeq d (PhaseGrad d m)) := LinearMap.range (gradSum (m := m) R j)
  have : FiniteDimensional ℂ V := inferInstanceAs
    (FiniteDimensional ℂ (LinearMap.range (gradSum (m := m) R j)))
  let P := V.orthogonalProjectionOnto
  let AV : V →L[ℂ] V := P.comp (L.comp V.subtypeL)
  have hinner (v : V) (F : PhaseSeq d (PhaseGrad d m)) : inner ℂ v (P F) = inner ℂ (v : PhaseSeq d _) F :=
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left v F
  have hinj : Function.Injective AV.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h0 : inner ℂ (v : PhaseSeq d _) (L v) = 0 := by
      have h := hinner v (L v)
      rw [show P (L v) = 0 from hv, inner_zero_right] at h
      exact h.symm
    have h := hL.2 (v : PhaseSeq d (PhaseGrad d m))
    rw [h0, Complex.zero_re] at h
    have h2 : ‖(v : PhaseSeq d (PhaseGrad d m))‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h hell) (sq_nonneg _)
    exact Subtype.ext (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2))
  let eq : V ≃L[ℂ] V := (LinearEquiv.ofInjectiveEndo AV.toLinearMap hinj).toContinuousLinearEquiv
  have heq (v : V) : eq v = AV v := rfl
  let s := lp.singleContinuousLinearMap ℂ (fun _ : PhaseMode d => PhaseGrad d m) 2 j
  let D : PhaseGrad d m →L[ℂ] V := (eq.symm : V →L[ℂ] V).comp (P.comp (L.comp s))
  refine ⟨s - V.subtypeL.comp D, fun ζ => ?_⟩
  have hE : (s - V.subtypeL.comp D) ζ = lp.single 2 j ζ - (D ζ : PhaseSeq d (PhaseGrad d m)) := rfl
  have hAD : AV (D ζ) = P (L (lp.single 2 j ζ)) := by
    rw [← heq]
    exact eq.apply_symm_apply _
  have horth : ∀ c, inner ℂ (gradSum R j c) (L ((s - V.subtypeL.comp D) ζ)) = 0 := by
    intro c
    have h := hinner ⟨gradSum R j c, c, rfl⟩ (L ((s - V.subtypeL.comp D) ζ))
    have h0 : P (L ((s - V.subtypeL.comp D) ζ)) = 0 := by
      rw [hE, map_sub, map_sub]
      exact sub_eq_zero.mpr hAD.symm
    rw [h0, inner_zero_right] at h
    exact h.symm
  refine ⟨?_, horth, fun k hk hkj => ?_⟩
  · obtain ⟨c, hc⟩ := (D ζ).2
    refine ⟨-c, ?_⟩
    rw [hE, ← hc, map_neg, sub_eq_add_neg]
  · have hk' : k ∈ (modeBall d R).erase j := Finset.mem_erase.mpr ⟨hkj, hk⟩
    refine inner_self_eq_zero (𝕜 := ℂ).mp ?_
    set q := phaseContract (phaseFreq k - phaseFreq j) (L ((s - V.subtypeL.comp D) ζ) k) with hq
    have h := horth (Pi.single (⟨k, hk'⟩ : (modeBall d R).erase j) q)
    have hsingle : gradSum R j (Pi.single (⟨k, hk'⟩ : (modeBall d R).erase j) q) =
        lp.single 2 k (Complex.I • phaseNormal (phaseFreq k - phaseFreq j) q) := by
      rw [gradSum_apply, Finset.sum_eq_single (⟨k, hk'⟩ : (modeBall d R).erase j)]
      · rw [Pi.single_eq_same]
      · intro a _ ha
        rw [Pi.single_eq_of_ne ha]
        have h0 : phaseNormal (phaseFreq a.1 - phaseFreq j) (0 : PhaseVec (Fin m)) = 0 := by
          ext b
          simp [phaseNormal]
        rw [h0, smul_zero]
        exact map_zero (lp.singleContinuousLinearMap ℂ (fun _ : PhaseMode d => PhaseGrad d m) 2 a.1)
      · simp
    rw [hsingle, lp.inner_single_left, inner_smul_left, BallLimit.inner_phaseNormal, ← hq] at h
    exact (mul_eq_zero.mp h).resolve_left (by simp)

/-- A field with the conditions of `ShiftedTensor` is the sum of its mean and of an element of the gradients. -/
private theorem eq_single_add (R : ℕ) (j : PhaseMode d) (ζ : PhaseGrad d m) (E : PhaseSeq d (PhaseGrad d m))
    (χ : PhaseMode d → PhaseVec (Fin m)) (hj : E j = ζ)
    (hin : ∀ k ∈ modeBall d R, k ≠ j → E k = Complex.I • phaseNormal (phaseFreq k - phaseFreq j) (χ k))
    (hout : ∀ k ∉ modeBall d R, k ≠ j → E k = 0) :
    E = lp.single 2 j ζ + gradSum R j (fun k => χ k.1) := by
  classical
  apply lp.ext
  funext k
  rw [lp.coeFn_add, Pi.add_apply]
  by_cases hkj : k = j
  · subst hkj
    rw [lp.single_apply_self, gradSum_notMem R k _ k (by simp), add_zero, hj]
  · rw [lp.single_apply_ne _ _ _ hkj, zero_add]
    by_cases hk : k ∈ modeBall d R
    · rw [gradSum_mem R j _ ⟨k, Finset.mem_erase.mpr ⟨hkj, hk⟩⟩]
      exact hin k hk hkj
    · rw [gradSum_notMem R j _ k (fun h => hk (Finset.mem_of_mem_erase h)), hout k hk hkj]

/-- Coercivity gives uniqueness and the error estimate. -/
private theorem coercive_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ell M : ℝ} (hell : 0 < ell) {L : H →L[ℂ] H} (hL : PhaseAccretive ell M L) (x y : H)
    (h : inner ℂ x (L x) = inner ℂ x (L y)) : ‖x‖ ≤ M / ell * ‖y‖ := by
  have hM : 0 ≤ M := (norm_nonneg L).trans hL.1
  have h1 : ell * ‖x‖ ^ 2 ≤ ‖x‖ * (M * ‖y‖) := by
    refine (hL.2 x).trans ?_
    rw [h]
    exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (L.le_of_opNorm_le hL.1 y) (norm_nonneg _)))
  rcases (norm_nonneg x).eq_or_lt with hx | hx
  · rw [← hx]
    positivity
  · rw [div_mul_eq_mul_div, le_div_iff₀ hell]
    exact le_of_mul_le_mul_left (by nlinarith only [h1]) hx

private theorem shifted_exists (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    {ell M : ℝ} (hell : 0 < ell) (hL : PhaseAccretive ell M L) (R : ℕ) (j : PhaseMode d) :
    ∃ T, ShiftedTensor L R j T ∧ PhaseAccretive ell (M ^ 2 / ell) T ∧
      ∀ T', ShiftedTensor L R j T' → T' = T := by
  classical
  obtain ⟨Em, hEm⟩ := shifted_solution L hell hL R j
  let T : PhaseGrad d m →L[ℂ] PhaseGrad d m :=
    (lp.evalCLM ℂ (fun _ : PhaseMode d => PhaseGrad d m) 2 j).comp (L.comp Em)
  have hM : 0 ≤ M := (norm_nonneg L).trans hL.1
  have hEj (ζ : PhaseGrad d m) : Em ζ j = ζ := by
    obtain ⟨c, hc⟩ := (hEm ζ).1
    rw [hc, lp.coeFn_add, Pi.add_apply, lp.single_apply_self, gradSum_notMem R j c j (by simp), add_zero]
  have henergy (ζ : PhaseGrad d m) : inner ℂ (Em ζ) (L (Em ζ)) = inner ℂ ζ (T ζ) := by
    obtain ⟨c, hc⟩ := (hEm ζ).1
    refine (congrArg (fun z => inner ℂ z (L (Em ζ))) hc).trans ?_
    rw [inner_add_left, (hEm ζ).2.1 c, add_zero, lp.inner_single_left]
    rfl
  refine ⟨T, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro ζ
    obtain ⟨c, hc⟩ := (hEm ζ).1
    let χ : PhaseMode d → PhaseVec (Fin m) := fun k =>
      if h : k ∈ (modeBall d R).erase j then c ⟨k, h⟩ else 0
    refine ⟨Em ζ, χ, hEj ζ, fun k hk hkj => ?_, fun k hk hkj => ?_, rfl, (hEm ζ).2.2⟩
    · have hk' : k ∈ (modeBall d R).erase j := Finset.mem_erase.mpr ⟨hkj, hk⟩
      rw [hc, lp.coeFn_add, Pi.add_apply, lp.single_apply_ne _ _ _ hkj, zero_add,
        gradSum_mem R j c ⟨k, hk'⟩]
      simp only [χ, dite_eq_left hk']
    · rw [hc, lp.coeFn_add, Pi.add_apply, lp.single_apply_ne _ _ _ hkj, zero_add,
        gradSum_notMem R j c k (fun h => hk (Finset.mem_of_mem_erase h))]
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ζ => ?_
    have hE : ‖Em ζ‖ ≤ M / ell * ‖ζ‖ := by
      have h1 : ell * ‖Em ζ‖ ^ 2 ≤ ‖ζ‖ * (M * ‖Em ζ‖) := by
        refine (hL.2 (Em ζ)).trans ?_
        rw [henergy]
        exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left
            ((lp.norm_apply_le_norm two_ne_zero _ _).trans (L.le_of_opNorm_le hL.1 _)) (norm_nonneg _)))
      rcases (norm_nonneg (Em ζ)).eq_or_lt with hx | hx
      · rw [← hx]
        positivity
      · rw [div_mul_eq_mul_div, le_div_iff₀ hell]
        exact le_of_mul_le_mul_left (by nlinarith only [h1]) hx
    calc ‖T ζ‖ ≤ ‖L (Em ζ)‖ := lp.norm_apply_le_norm two_ne_zero _ _
      _ ≤ M * ‖Em ζ‖ := L.le_of_opNorm_le hL.1 _
      _ ≤ M * (M / ell * ‖ζ‖) := mul_le_mul_of_nonneg_left hE hM
      _ = M ^ 2 / ell * ‖ζ‖ := by ring
  · intro ζ
    have h := hL.2 (Em ζ)
    rw [henergy] at h
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) hell.le) h
    conv_lhs => rw [← hEj ζ]
    exact lp.norm_apply_le_norm two_ne_zero _ _
  · intro T' hT'
    ext1 ζ
    obtain ⟨E, χ, h1, h2, h3, h4, h5⟩ := hT' ζ
    have hE := eq_single_add R j ζ E χ h1 h2 h3
    obtain ⟨c, hc⟩ := (hEm ζ).1
    have hdiff : E - Em ζ = gradSum R j ((fun k => χ k.1) - c) := by
      rw [map_sub, hE, hc]
      abel
    have horth : inner ℂ (E - Em ζ) (L (E - Em ζ)) = inner ℂ (E - Em ζ) (L 0) := by
      rw [map_zero, inner_zero_right, map_sub L, inner_sub_right]
      rw [show inner ℂ (E - Em ζ) (L E) = 0 by rw [hdiff]; exact inner_gradSum R j _ _ h5,
        show inner ℂ (E - Em ζ) (L (Em ζ)) = 0 by rw [hdiff]; exact (hEm ζ).2.1 _, sub_zero]
    have h0 := coercive_bound hell hL _ _ horth
    rw [norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at h0
    change T' ζ = L (Em ζ) j
    rw [h4, h0]

private theorem tendsto_modeBall : Tendsto (modeBall d) atTop atTop := by
  classical
  refine tendsto_atTop_finset_of_monotone (fun a b h k hk => ?_) fun k => ?_
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_filter.mpr ⟨?_, h2.trans (Nat.cast_le.mpr h)⟩
    refine Fintype.mem_piFinset.mpr fun i => ?_
    have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp h1 i)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · exact (BallExact.eventually_ball k).exists

/-- Convergence on one basis element. -/
private theorem shifted_limit (A : Coeff d m) (χ χstar : Corrector d m) (H : Tensor d m)
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)) {ell M : ℝ} (hell : 0 < ell)
    (hac : PhaseAccretive ell M L) (hA : SmoothCoefficients A) (hL : PhaseKernelRep A 1 0 L)
    (hH : HasCells A χ χstar H) (j : PhaseMode d) (T : ℕ → PhaseGrad d m →L[ℂ] PhaseGrad d m)
    (hT : ∀ R, j ∈ modeBall d R → ShiftedTensor L R j (T R)) (i0 : Fin d) (β0 : Fin m) :
    Tendsto (fun R => T R (EuclideanSpace.single (i0, β0) 1)) atTop
      (𝓝 (tensorMap H (EuclideanSpace.single (i0, β0) 1))) := by
  classical
  set ζ : PhaseGrad d m := EuclideanSpace.single (i0, β0) 1 with hζ
  obtain ⟨E, c, hEj, hEk, hdiv, hmean⟩ := exact_field A χ χstar H L hA hL hH j i0 β0
  let P : ℕ → PhaseSeq d (PhaseGrad d m) := fun R => ∑ k ∈ modeBall d R, lp.single 2 k (E k)
  have hP : Tendsto P atTop (𝓝 E) :=
    (lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) E).comp tendsto_modeBall
  have hPapply (R : ℕ) (k : PhaseMode d) : P R k = if k ∈ modeBall d R then E k else 0 := by
    simp only [P, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_single]
    exact Finset.sum_pi_single k (fun q => E q) _
  choose Em hEm using fun R => shifted_solution L hell hac R j
  have hev : ∀ᶠ R in atTop, j ∈ modeBall d R := BallExact.eventually_ball j
  have herr : ∀ᶠ R in atTop, ‖Em R ζ - P R‖ ≤ M / ell * ‖E - P R‖ := by
    filter_upwards [hev] with R hR
    obtain ⟨c', hc'⟩ := (hEm R ζ).1
    have hPR : P R = lp.single 2 j ζ + gradSum R j (fun k => c k.1) := by
      refine eq_single_add R j ζ (P R) c ?_ (fun k hk hkj => ?_) (fun k hk _ => ?_)
      · rw [hPapply, ite_eq_left hR, hEj]
      · rw [hPapply, ite_eq_left hk, hEk k hkj]
      · rw [hPapply, ite_eq_right hk]
    have hD : Em R ζ - P R = gradSum R j (c' - fun k => c k.1) := by
      rw [map_sub, hPR, hc']
      abel
    have h1 : inner ℂ (Em R ζ - P R) (L (Em R ζ)) = 0 := by
      rw [hD]
      exact (hEm R ζ).2.1 _
    have h2 : inner ℂ (Em R ζ - P R) (L E) = 0 := by
      rw [hD]
      exact inner_gradSum R j _ _ fun k _ hkj => hdiv k hkj
    refine coercive_bound hell hac _ _ ?_
    rw [map_sub L (Em R ζ), map_sub L E, inner_sub_right, inner_sub_right, h1, h2]
  have h0 : Tendsto (fun R => ‖E - P R‖) atTop (𝓝 0) := by
    have := ((tendsto_const_nhds (x := E)).sub hP).norm
    rwa [sub_self, norm_zero] at this
  have hdiff : Tendsto (fun R => Em R ζ - P R) atTop (𝓝 0) :=
    squeeze_zero_norm' herr (by simpa only [mul_zero] using h0.const_mul (M / ell))
  have hEm' : Tendsto (fun R => Em R ζ) atTop (𝓝 E) := by
    simpa only [sub_add_cancel, zero_add] using hdiff.add hP
  have hlim := (((lp.evalCLM ℂ (fun _ : PhaseMode d => PhaseGrad d m) 2 j).comp L).continuous.tendsto E).comp hEm'
  have hval : ((lp.evalCLM ℂ (fun _ : PhaseMode d => PhaseGrad d m) 2 j).comp L) E = tensorMap H ζ := hmean
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [hev] with R hR
  obtain ⟨E', χ', h1, h2, h3, h4, h5⟩ := hT R hR ζ
  have hE' := eq_single_add R j ζ E' χ' h1 h2 h3
  obtain ⟨c', hc'⟩ := (hEm R ζ).1
  have hD : E' - Em R ζ = gradSum R j ((fun k => χ' k.1) - c') := by
    rw [map_sub, hE', hc']
    abel
  have horth : inner ℂ (E' - Em R ζ) (L (E' - Em R ζ)) = inner ℂ (E' - Em R ζ) (L 0) := by
    rw [map_zero, inner_zero_right, map_sub L, inner_sub_right]
    rw [show inner ℂ (E' - Em R ζ) (L E') = 0 by rw [hD]; exact inner_gradSum R j _ _ h5,
      show inner ℂ (E' - Em R ζ) (L (Em R ζ)) = 0 by rw [hD]; exact (hEm R ζ).2.1 _, sub_zero]
  have h := coercive_bound hell hac _ _ horth
  rw [norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at h
  change L (Em R ζ) j = T R ζ
  rw [h4, h]

private theorem tendsto_of_basis {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V]
    [NormedSpace ℂ V] (T : ℕ → EuclideanSpace ℂ ι →L[ℂ] V) (S : EuclideanSpace ℂ ι →L[ℂ] V)
    (h : ∀ i, Tendsto (fun R => T R (EuclideanSpace.single i 1)) atTop (𝓝 (S (EuclideanSpace.single i 1)))) :
    Tendsto T atTop (𝓝 S) := by
  have hbound (R : ℕ) : ‖T R - S‖ ≤ ∑ i, ‖(T R - S) (EuclideanSpace.single i 1)‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun x => ?_
    have hx : x = ∑ i, x i • EuclideanSpace.single i (1 : ℂ) := by
      have := (EuclideanSpace.basisFun ι ℂ).sum_repr x
      simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using this.symm
    conv_lhs => rw [hx]
    rw [map_sum, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [map_smul, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x i) (norm_nonneg _)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) hbound ?_
  have : Tendsto (fun R => ∑ i, ‖(T R - S) (EuclideanSpace.single i 1)‖) atTop (𝓝 (∑ _i : ι, (0 : ℝ))) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    have := ((h i).sub_const (S (EuclideanSpace.single i 1))).norm
    rwa [sub_self, norm_zero] at this
  simpa using this

end BoundaryLayers.RegShifted

namespace BoundaryLayers

open RegShifted in
public theorem RegShiftedTensor.proof : RegShiftedTensor.Stmt := by
  intro d m ell M hell
  refine ⟨M ^ 2 / ell, fun L hL => ⟨fun R j _ => shifted_exists L hell hL R j, ?_⟩⟩
  intro A χ χstar H j T hA hrep hH hT
  have hlim : Tendsto T atTop (𝓝 (tensorMap H)) :=
    tendsto_of_basis T _ fun a => shifted_limit A χ χstar H L hell hL hA hrep hH j T hT a.1 a.2
  have hacc : ∀ᶠ R in atTop, PhaseAccretive ell (M ^ 2 / ell) (T R) := by
    filter_upwards [BallExact.eventually_ball j] with R hR
    obtain ⟨T0, _, h0, huniq⟩ := shifted_exists L hell hL R j
    rw [huniq _ (hT R hR)]
    exact h0
  refine ⟨⟨le_of_tendsto hlim.norm (hacc.mono fun R h => h.1), fun x => ?_⟩, hlim⟩
  have happ : Tendsto (fun R => T R x) atTop (𝓝 (tensorMap H x)) :=
    ((ContinuousLinearMap.apply ℂ _ x).continuous.tendsto _).comp hlim
  exact ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (tendsto_const_nhds.inner happ))
    (hacc.mono fun R h => h.2 x)

end BoundaryLayers
