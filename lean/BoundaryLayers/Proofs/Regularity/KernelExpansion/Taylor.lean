/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Taylor bounds on lines, and derivatives of one variable of a function of two variables. -/

open Set
open scoped ContDiff Nat

namespace BoundaryLayers.KernelExpansion

variable {E G W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Taylor's formula at the left end of an interval, with a bound for the remainder. -/
public theorem taylor_interval {g : ℝ → W} {I : Set ℝ} (hI : IsOpen I) (hg : ContDiffOn ℝ ∞ g I)
    {a T M : ℝ} (hT : 0 < T) (hsub : Icc a (a + T) ⊆ I) (l : ℕ)
    (hM : ∀ t ∈ Icc a (a + T), ‖iteratedDeriv (l + 1) g t‖ ≤ M) :
    ‖g (a + T) - ∑ i ∈ Finset.range (l + 1), ((i ! : ℝ)⁻¹ * T ^ i) • iteratedDeriv i g a‖ ≤
      M * T ^ (l + 1) := by
  have hab : a ≤ a + T := by linarith
  have hu : UniqueDiffOn ℝ (Icc a (a + T)) := uniqueDiffOn_Icc (by linarith)
  have hat : ∀ (j : ℕ), ∀ t ∈ Icc a (a + T),
      iteratedDerivWithin j g (Icc a (a + T)) t = iteratedDeriv j g t := by
    intro j t ht
    exact iteratedDerivWithin_eq_iteratedDeriv hu
      ((hg.contDiffAt (hI.mem_nhds (hsub ht))).of_le (mod_cast le_top)) ht
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a ⟨le_rfl, hab⟩)
  have h := taylor_mean_remainder_bound (f := g) (n := l) (C := M) hab
    ((hg.mono hsub).of_le (WithTop.coe_le_coe.2 le_top)) (x := a + T) ⟨hab, le_rfl⟩
    (fun t ht => by rw [hat _ t ht]; exact hM t ht)
  rw [taylor_within_apply] at h
  simp only [add_sub_cancel_left] at h
  have hs : ∑ k ∈ Finset.range (l + 1), ((k ! : ℝ)⁻¹ * T ^ k) •
        iteratedDerivWithin k g (Icc a (a + T)) a =
      ∑ i ∈ Finset.range (l + 1), ((i ! : ℝ)⁻¹ * T ^ i) • iteratedDeriv i g a :=
    Finset.sum_congr rfl fun k _ => by rw [hat k a ⟨le_rfl, hab⟩]
  rw [hs] at h
  refine h.trans (div_le_self (by positivity) ?_)
  exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero l)

/-- Derivatives along a line are values of the derivatives of the function. -/
public theorem iteratedDeriv_line {f : E → W} {Ω : Set E} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (x v : E) (t : ℝ) (ht : x + t • v ∈ Ω) (i : ℕ) :
    iteratedDeriv i (fun s => f (x + s • v)) t = iteratedFDeriv ℝ i f (x + t • v) (fun _ => v) := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let f' : E → W := fun z => f (x + z)
  let Ω' : Set E := (fun z => x + z) ⁻¹' Ω
  have hΩ' : IsOpen Ω' := hΩ.preimage (by fun_prop)
  have hf' : ContDiffOn ℝ ∞ f' Ω' :=
    hf.comp (contDiffOn_const.add contDiffOn_id) (mapsTo_preimage _ _)
  have hL : IsOpen (L ⁻¹' Ω') := hΩ'.preimage L.continuous
  have htm : L t ∈ Ω' := by change x + t • v ∈ Ω; exact ht
  have h := L.iteratedFDerivWithin_comp_right (f := f') (s := Ω') hf' hΩ'.uniqueDiffOn
    hL.uniqueDiffOn (x := t) htm (i := i) (mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen i hL (show t ∈ L ⁻¹' Ω' from htm),
    iteratedFDerivWithin_of_isOpen i hΩ' htm] at h
  have he : (fun s => f (x + s • v)) = f' ∘ L := by
    funext s
    simp [f', L]
  rw [iteratedDeriv_eq_iteratedFDeriv, he, h, iteratedFDeriv_comp_add_left]
  simp [L]

/-- Taylor's formula on a segment, with a bound for the remainder. -/
public theorem taylor_segment {f : E → W} {Ω : Set E} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (x v : E) (hsub : ∀ t ∈ Icc (0 : ℝ) 1, x + t • v ∈ Ω) (l : ℕ) {M : ℝ}
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (l + 1) f (x + t • v)‖ ≤ M) :
    ‖f (x + v) - ∑ i ∈ Finset.range (l + 1), (i ! : ℝ)⁻¹ • iteratedFDeriv ℝ i f x (fun _ => v)‖ ≤
      M * ‖v‖ ^ (l + 1) := by
  let I : Set ℝ := (fun s => x + s • v) ⁻¹' Ω
  have hI : IsOpen I := hΩ.preimage (by fun_prop)
  have hg : ContDiffOn ℝ ∞ (fun s => f (x + s • v)) I :=
    hf.comp (contDiffOn_const.add (contDiffOn_id.smul contDiffOn_const)) (mapsTo_preimage _ _)
  have h := taylor_interval hI hg (a := 0) (T := 1) (M := M * ‖v‖ ^ (l + 1)) one_pos
    (by rw [zero_add]; exact hsub) l (fun t ht => by
      rw [zero_add] at ht
      rw [iteratedDeriv_line hΩ hf x v t (hsub t ht)]
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      rw [Finset.prod_const, Finset.card_fin]
      exact mul_le_mul_of_nonneg_right (hM t ht) (by positivity))
  have h0 : x + (0 : ℝ) • v ∈ Ω := hsub 0 (by simp)
  simp only [zero_add, one_pow, mul_one, one_smul] at h
  have hs : ∑ i ∈ Finset.range (l + 1), (i ! : ℝ)⁻¹ • iteratedDeriv i (fun s : ℝ => f (x + s • v)) 0 =
      ∑ i ∈ Finset.range (l + 1), (i ! : ℝ)⁻¹ • iteratedFDeriv ℝ i f x (fun _ => v) :=
    Finset.sum_congr rfl fun i _ => by rw [iteratedDeriv_line hΩ hf x v 0 h0, zero_smul, add_zero]
  rwa [hs] at h

/-- A scalar function smooth near zero has Taylor bounds on `[0, 1/2]`. -/
public theorem taylor_scalar {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioo (-1) 1)) (M : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ r ∈ Ioc (0 : ℝ) (1 / 2),
      |f r - ∑ p ∈ Finset.range (M + 1), ((p ! : ℝ)⁻¹ * iteratedDeriv p f 0) * r ^ p| ≤
        A * r ^ (M + 1) := by
  have hsub : Icc (0 : ℝ) (1 / 2) ⊆ Ioo (-1) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hc : ContinuousOn (iteratedDeriv (M + 1) f) (Icc (0 : ℝ) (1 / 2)) := by
    have h := hf.continuousOn_iteratedDerivWithin (m := M + 1) (WithTop.coe_le_coe.2 le_top)
      isOpen_Ioo.uniqueDiffOn
    exact (h.congr fun x hx => (iteratedDerivWithin_of_isOpen isOpen_Ioo hx).symm).mono hsub
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨A, (norm_nonneg _).trans (hA 0 ⟨le_rfl, by norm_num⟩), fun r hr => ?_⟩
  have hrs : Icc (0 : ℝ) (0 + r) ⊆ Icc (0 : ℝ) (1 / 2) := by
    rw [zero_add]; exact Icc_subset_Icc_right hr.2
  have h := taylor_interval isOpen_Ioo hf (a := 0) (T := r) (M := A) hr.1 (hrs.trans hsub) M
    (fun t ht => hA t (hrs ht))
  rw [zero_add, Real.norm_eq_abs] at h
  have hs : ∑ i ∈ Finset.range (M + 1), ((i ! : ℝ)⁻¹ * r ^ i) • iteratedDeriv i f 0 =
      ∑ p ∈ Finset.range (M + 1), ((p ! : ℝ)⁻¹ * iteratedDeriv p f 0) * r ^ p :=
    Finset.sum_congr rfl fun p _ => by rw [smul_eq_mul]; ring
  rwa [hs] at h

/-- A derivative in fixed directions is smooth. -/
public theorem eval_contDiffOn {F : E → W} {Ω : Set E} (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ ∞ F Ω)
    (i : ℕ) (m : Fin i → E) : ContDiffOn ℝ ∞ (fun z => iteratedFDeriv ℝ i F z m) Ω := fun z hz => by
  have h : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ i F) z :=
    (hF.contDiffAt (hΩ.mem_nhds hz)).iteratedFDeriv_right le_rfl
  exact (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => E) W m).contDiff.contDiffAt).comp z
    h).contDiffWithinAt

/-- The derivatives of a derivative in fixed directions are bounded by the derivatives of the added
order. -/
public theorem eval_bound {F : E → W} {Ω : Set E} (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ ∞ F Ω)
    (i : ℕ) (m : Fin i → E) (j : ℕ) (x : E) (hx : x ∈ Ω) :
    ‖iteratedFDeriv ℝ j (fun z => iteratedFDeriv ℝ i F z m) x‖ ≤
      (∏ k, ‖m k‖) * ‖iteratedFDeriv ℝ (i + j) F x‖ := by
  induction i generalizing j with
  | zero =>
    have he : (fun z => iteratedFDeriv ℝ 0 F z m) = F := funext fun z => iteratedFDeriv_zero_apply m
    rw [he, Finset.univ_eq_empty, Finset.prod_empty, one_mul, zero_add]
  | succ i ih =>
    let G : E → W := fun z => iteratedFDeriv ℝ i F z (Fin.tail m)
    have hG : ContDiffOn ℝ ∞ G Ω := eval_contDiffOn hΩ hF i (Fin.tail m)
    have he : EqOn (fun z => iteratedFDeriv ℝ (i + 1) F z m) (fun z => fderiv ℝ G z (m 0)) Ω := by
      intro z hz
      have h : DifferentiableAt ℝ (iteratedFDeriv ℝ i F) z :=
        ((hF.contDiffAt (hΩ.mem_nhds hz)).iteratedFDeriv_right (i := i) (m := ∞)
          le_rfl).differentiableAt (by simp)
      change iteratedFDeriv ℝ (i + 1) F z m = fderiv ℝ G z (m 0)
      rw [iteratedFDeriv_succ_apply_left]
      exact (fderiv_continuousMultilinear_apply_const_apply h (Fin.tail m) (m 0)).symm
    have hev := Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) he
    rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
    have hG' : ContDiffAt ℝ ∞ (fderiv ℝ G) x := (hG.contDiffAt (hΩ.mem_nhds hx)).fderiv_right le_rfl
    refine (norm_iteratedFDeriv_clm_apply_const (c := m 0) (n := j) hG' (mod_cast le_top)).trans ?_
    rw [norm_iteratedFDeriv_fderiv, Fin.prod_univ_succ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [show i + 1 + j = i + (j + 1) by omega]
    exact ih (Fin.tail m) (j + 1)

/-- The derivative in the first variable, expressed by the derivative in both. -/
public theorem slice_eq {F : E × G → W} {Ω : Set (E × G)} (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ ∞ F Ω)
    (x : E) (y : G) (h : (x, y) ∈ Ω) (i : ℕ) :
    iteratedFDeriv ℝ i (fun z => F (z, y)) x =
      (iteratedFDeriv ℝ i F (x, y)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inl ℝ E G) := by
  let L := ContinuousLinearMap.inl ℝ E G
  let F' : E × G → W := fun z => F ((0, y) + z)
  let Ω' : Set (E × G) := (fun z => (0, y) + z) ⁻¹' Ω
  have hΩ' : IsOpen Ω' := hΩ.preimage (by fun_prop)
  have hF' : ContDiffOn ℝ ∞ F' Ω' :=
    hF.comp (contDiffOn_const.add contDiffOn_id) (mapsTo_preimage _ _)
  have hL : IsOpen (L ⁻¹' Ω') := hΩ'.preimage L.continuous
  have he : (0, y) + L x = (x, y) := by simp [L]
  have htm : L x ∈ Ω' := by change (0, y) + L x ∈ Ω; rwa [he]
  have h' := L.iteratedFDerivWithin_comp_right (f := F') (s := Ω') hF' hΩ'.uniqueDiffOn
    hL.uniqueDiffOn (x := x) htm (i := i) (mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen i hL (show x ∈ L ⁻¹' Ω' from htm),
    iteratedFDerivWithin_of_isOpen i hΩ' htm] at h'
  have hc : (fun z => F (z, y)) = F' ∘ L := by
    funext z
    simp [F', L]
  rw [hc, h', iteratedFDeriv_comp_add_left, he]

end BoundaryLayers.KernelExpansion
