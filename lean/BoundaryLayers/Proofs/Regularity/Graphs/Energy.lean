/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Abstract
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! Energy graphs. -/

open Filter Set NormedSpace
open scoped Topology

noncomputable section

namespace BoundaryLayers.Graphs

variable {E F U : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [fdU : FiniteDimensional ℂ U]

private def flow (A : E →L[ℂ] E) (t : ℝ) (z : E) : E :=
  exp ((t : ℂ) • A) z

private theorem derivFlow (A : E →L[ℂ] E) (t : ℝ) (z : E) :
    HasDerivAt (fun r => flow A r z) (A (flow A t z)) t := by
  let := FiniteDimensional.complete ℂ E
  let ev := (ContinuousLinearMap.apply ℂ E z : (E →L[ℂ] E) →L[ℂ] E).restrictScalars ℝ
  exact ev.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' A t)

private def stable (A : E →L[ℂ] E) : Submodule ℂ E where
  carrier := {z | Tendsto (fun t => flow A t z) atTop (𝓝 0)}
  zero_mem' := by simp [flow]
  add_mem' {x y} hx hy := by simpa [flow, map_add] using hx.add hy
  smul_mem' r x hx := by simpa [flow] using hx.const_smul r

omit [FiniteDimensional ℂ E] in
private theorem commute_flow {A B : E →L[ℂ] E} (h : Commute A B) (t : ℝ) :
    Commute A (exp ((t : ℂ) • B)) :=
  (h.smul_right _).exp_right

omit [FiniteDimensional ℂ E] in
private theorem stable_map {A : E →L[ℂ] E} {z : E} (hz : z ∈ stable A) :
    A z ∈ stable A := by
  change Tendsto (fun t => flow A t (A z)) atTop (𝓝 0)
  have lim := (A.continuous.tendsto 0).comp hz
  rw [map_zero] at lim
  apply lim.congr
  intro t
  exact DFunLike.congr_fun (commute_flow (Commute.refl A) t).eq z

private theorem expTrunc (B : E →L[ℂ] E) (z : E) (n : ℕ) (hz : (B ^ n) z = 0)
    (t : ℝ) : exp ((t : ℂ) • B) z =
      ∑ k ∈ Finset.range n, ((k.factorial : ℂ)⁻¹ * (t : ℂ) ^ k) • (B ^ k) z := by
  let := FiniteDimensional.complete ℂ E
  have hs := (exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • B)).mapL
    (ContinuousLinearMap.apply ℂ E z)
  simp only [ContinuousLinearMap.apply_apply, smul_pow, smul_apply,
    smul_smul] at hs
  rw [← hs.tsum_eq]
  apply tsum_eq_sum
  intro k hk
  have hnk : n ≤ k := Nat.le_of_not_gt (by simpa using hk)
  have hpow : (B ^ k) z = 0 := by
    rw [← Nat.sub_add_cancel hnk, pow_add, mul_apply_eq_comp, hz, map_zero]
  rw [hpow, smul_zero]

omit [FiniteDimensional ℂ E] in
private theorem expMonomialDecay (μ : ℂ) (hμ : μ.re < 0) (k : ℕ) (z : E) :
    Tendsto (fun t : ℝ =>
      (Complex.exp ((t : ℂ) * μ) * ((k.factorial : ℂ)⁻¹ * (t : ℂ) ^ k)) • z) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hlim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) (-μ.re) (by linarith)
  have hlim' := hlim.const_mul (‖(k.factorial : ℂ)⁻¹‖ * ‖z‖)
  rw [mul_zero] at hlim'
  apply hlim'.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simp only [norm_smul, norm_mul, norm_pow, Complex.norm_exp, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg ht, Real.rpow_natCast, neg_neg]
  ring_nf

private theorem generalizedDecay (A : E →L[ℂ] E) (μ : ℂ) (z : E) (n : ℕ)
    (hμ : μ.re < 0) (hz : ((A - μ • 1) ^ n) z = 0) : z ∈ stable A := by
  let := FiniteDimensional.complete ℂ E
  let B := A - μ • 1
  have split (t : ℝ) : (t : ℂ) • A = ((t : ℂ) * μ) • 1 + (t : ℂ) • B := by
    rw [show B = A - μ • 1 from rfl, smul_sub, smul_smul, add_comm, sub_add_cancel]
  have formula (t : ℝ) : flow A t z =
      ∑ k ∈ Finset.range n,
        (Complex.exp ((t : ℂ) * μ) * ((k.factorial : ℂ)⁻¹ * (t : ℂ) ^ k)) • (B ^ k) z := by
    have hc : Commute (((t : ℂ) * μ) • (1 : E →L[ℂ] E)) ((t : ℂ) • B) :=
      (Commute.one_left _).smul_left _
    have hexp := algebraMap_exp_comm (𝔸 := E →L[ℂ] E) ((t : ℂ) * μ)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      ← Complex.exp_eq_exp_ℂ] at hexp
    rw [flow, split, exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hc
      ((expSeries_radius_eq_top ℂ (E →L[ℂ] E)).symm ▸ edist_lt_top _ _)
      ((expSeries_radius_eq_top ℂ (E →L[ℂ] E)).symm ▸ edist_lt_top _ _), ← hexp, mul_apply_eq_comp,
      smul_apply, one_apply_eq_self, expTrunc B z n hz, Finset.smul_sum]
    simp only [smul_smul]
  have lim := tendsto_finsetSum (Finset.range n)
    (fun k _ => expMonomialDecay μ hμ k ((B ^ k) z))
  rw [Finset.sum_const_zero] at lim
  exact lim.congr (fun t => (formula t).symm)

private def energy (s : ℝ) (z : U × U) : ℝ := s * (inner ℂ z.1 z.2).re

private def sizeSq (z : U × U) : ℝ := ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2

omit fdU in
private theorem noImaginary (K : ℝ) (hK : 0 < K) (M : U × U →L[ℂ] U × U)
    (hM : GraphDissipative K⁻¹ K M) (μ : ℂ) (hμ : μ.re = 0) (z : U × U)
    (hz : M z = μ • z) : z = 0 := by
  have h := hM.2 z
  have hconj : starRingEnd ℂ μ + μ = 0 := by
    apply Complex.ext <;> simp [hμ]
  have hleft : (inner ℂ (M z).1 z.2).re + (inner ℂ z.1 (M z).2).re = 0 := by
    rw [hz]
    change (inner ℂ (μ • z.1) z.2).re + (inner ℂ z.1 (μ • z.2)).re = 0
    rw [inner_smul_left, inner_smul_right,
      ← Complex.add_re, ← add_mul, hconj, zero_mul]
    rfl
  rw [hleft] at h
  have hsize : ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (inv_pos.mpr hK)
    linarith
  have hfst : ‖z.1‖ = 0 := by nlinarith [sq_nonneg ‖z.2‖, norm_nonneg z.1]
  have hsnd : ‖z.2‖ = 0 := by nlinarith [sq_nonneg ‖z.1‖, norm_nonneg z.2]
  exact Prod.ext (norm_eq_zero.mp hfst) (norm_eq_zero.mp hsnd)

private theorem stableSup (K : ℝ) (hK : 0 < K) (M : U × U →L[ℂ] U × U)
    (hM : GraphDissipative K⁻¹ K M) : stable M ⊔ stable (-M) = ⊤ := by
  let m := M.toLinearMap
  apply top_unique
  rw [← Module.End.iSup_maxGenEigenspace_eq_top m]
  refine iSup_le fun μ z hz => ?_
  obtain ⟨n, hn⟩ := (Module.End.mem_maxGenEigenspace m μ z).mp hz
  let B : U × U →L[ℂ] U × U := M - μ • 1
  have hn' : (B ^ n) z = 0 := by
    change (B ^ n).toLinearMap z = 0
    rw [ContinuousLinearMap.toLinearMap_pow]
    exact hn
  rcases lt_trichotomy μ.re 0 with hneg | hzero | hpos
  · exact (le_sup_left : stable M ≤ _) (generalizedDecay M μ z n hneg hn')
  · have hinj : Function.Injective B.toLinearMap := by
      apply (injective_iff_map_eq_zero B.toLinearMap).mpr
      intro w hw
      exact noImaginary K hK M hM μ hzero w (sub_eq_zero.mp hw)
    have hp : ∀ j : ℕ, Function.Injective (⇑(B.toLinearMap ^ j)) := by
      intro j
      induction j with
      | zero => exact fun _ _ h => h
      | succ j ih =>
        rw [pow_succ]
        exact ih.comp hinj
    have hz0 : z = 0 := (hp n) (hn.trans (map_zero _).symm)
    rw [hz0]
    exact Submodule.zero_mem _
  · apply (le_sup_right : stable (-M) ≤ _)
    apply generalizedDecay (-M) (-μ) z n (by simpa)
    rw [show -M - (-μ) • 1 = -B by
      change -M - (-μ) • 1 = -(M - μ • 1)
      have hsmul : (-μ) • (1 : U × U →L[ℂ] U × U) = -(μ • 1) := by
        ext w <;> simp
      rw [hsmul, sub_neg_eq_add, neg_sub, sub_eq_add_neg, add_comm],
      neg_pow, mul_apply_eq_comp, hn', map_zero]

omit [FiniteDimensional ℂ U]

private def energyRate (s : ℝ) (A : U × U →L[ℂ] U × U) (z : U × U) : ℝ :=
  s * ((inner ℂ (A z).1 z.2).re + (inner ℂ z.1 (A z).2).re)

private def Diss (s K : ℝ) (A : U × U →L[ℂ] U × U) : Prop :=
  ‖A‖ ≤ K ∧ ∀ z, energyRate s A z ≤ -(K⁻¹ * sizeSq z)

private theorem dissForward {K : ℝ} {M : U × U →L[ℂ] U × U}
    (h : GraphDissipative K⁻¹ K M) : Diss 1 K M :=
  ⟨h.1, by simpa only [energyRate, one_mul, sizeSq] using h.2⟩

private theorem dissBackward {K : ℝ} {M : U × U →L[ℂ] U × U}
    (h : GraphDissipative K⁻¹ K M) : Diss (-1) K (-M) := by
  refine ⟨(-M).opNorm_le_bound ((norm_nonneg M).trans h.1) (fun z => ?_), fun z => ?_⟩
  · change ‖-(M z)‖ ≤ K * ‖z‖
    rw [norm_neg]
    exact (M.le_opNorm z).trans (mul_le_mul_of_nonneg_right h.1 (norm_nonneg z))
  · change (-1) * ((inner ℂ (-(M z).1) z.2).re + (inner ℂ z.1 (-(M z).2)).re) ≤ _
    simpa only [sizeSq, inner_neg_left, inner_neg_right, Complex.neg_re, ← neg_add,
      neg_mul, one_mul, neg_neg] using h.2 z

private theorem energyDeriv {s : ℝ} {A : U × U →L[ℂ] U × U}
    {z : ℝ → U × U} {t : ℝ} (h : HasDerivAt z (A (z t)) t) :
    HasDerivAt (fun r => energy s (z r)) (energyRate s A (z t)) t := by
  have h₁ : HasDerivAt (fun r => (z r).1) (A (z t)).1 t := h.fst
  have h₂ : HasDerivAt (fun r => (z r).2) (A (z t)).2 t := h.snd
  have hi := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (h₁.inner ℂ h₂)
  simpa only [energy, energyRate, Function.comp_apply, Complex.reCLM_apply, Complex.add_re,
      add_comm] using hi.const_mul s

private theorem innerBound (x y : U) : |(inner ℂ x y).re| ≤ ‖x‖ * ‖y‖ :=
  (Complex.abs_re_le_norm _).trans (norm_inner_le_norm x y)

private theorem energyUpper {s : ℝ} (hs : |s| = 1) (z : U × U) :
    energy s z ≤ ‖z.1‖ * ‖z.2‖ := by
  calc
    energy s z ≤ |energy s z| := le_abs_self _
    _ = |(inner ℂ z.1 z.2).re| := by rw [energy, abs_mul, hs, one_mul]
    _ ≤ _ := innerBound _ _

private theorem sizeRateBound {A : U × U →L[ℂ] U × U} {K : ℝ} (hA : ‖A‖ ≤ K)
    (z : U × U) : -(4 * K * sizeSq z) ≤
      2 * (inner ℂ z.1 (A z).1).re + 2 * (inner ℂ z.2 (A z).2).re := by
  have ha : ‖A z‖ ≤ K * ‖z‖ :=
    (A.le_opNorm z).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg z))
  have h₁ := (neg_le_of_abs_le (innerBound z.1 (A z).1))
  have h₂ := (neg_le_of_abs_le (innerBound z.2 (A z).2))
  have h₃ := mul_le_mul_of_nonneg_left ((norm_fst_le (A z)).trans ha) (norm_nonneg z.1)
  have h₄ := mul_le_mul_of_nonneg_left ((norm_snd_le (A z)).trans ha) (norm_nonneg z.2)
  have hK := (norm_nonneg A).trans hA
  have hh : (‖z.1‖ + ‖z.2‖) * ‖z‖ ≤ 2 * sizeSq z := by
    rw [Prod.norm_def, mul_max_of_nonneg _ _ (by positivity : 0 ≤ ‖z.1‖ + ‖z.2‖)]
    exact max_le (by unfold sizeSq; nlinarith [sq_nonneg (‖z.1‖ - ‖z.2‖)])
      (by unfold sizeSq; nlinarith [sq_nonneg (‖z.1‖ - ‖z.2‖)])
  have hm := mul_le_mul_of_nonneg_left hh hK
  linarith only [h₁, h₂, h₃, h₄, hm, show
    K * ((‖z.1‖ + ‖z.2‖) * ‖z‖) = ‖z.1‖ * (K * ‖z‖) + ‖z.2‖ * (K * ‖z‖) by ring]

private theorem sizeDeriv {A : U × U →L[ℂ] U × U}
    {z : ℝ → U × U} {t : ℝ} (h : HasDerivAt z (A (z t)) t) :
    HasDerivAt (fun r => sizeSq (z r))
      (2 * (inner ℂ (z t).1 (A (z t)).1).re + 2 * (inner ℂ (z t).2 (A (z t)).2).re) t := by
  have h₁ : HasDerivAt (fun r => (z r).1) (A (z t)).1 t := h.fst
  have h₂ : HasDerivAt (fun r => (z r).2) (A (z t)).2 t := h.snd
  have aux {f : ℝ → U} {v : U} (hf : HasDerivAt f v t) :
      HasDerivAt (fun r => ‖f r‖ ^ 2) (2 * (inner ℂ (f t) v).re) t := by
    have hh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hf.inner ℂ hf)
    have hsym : (inner ℂ v (f t)).re = (inner ℂ (f t) v).re := inner_re_symm (𝕜 := ℂ) _ _
    convert hh using 1
    · funext r
      exact InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _
    · rw [Complex.reCLM_apply, Complex.add_re, hsym, two_mul]
  exact (aux h₁).add (aux h₂)

private def coefficient (K : ℝ) : ℝ := (4 * K ^ 2)⁻¹

private theorem coefficient_pos {K : ℝ} (hK : 0 < K) : 0 < coefficient K := by
  unfold coefficient
  positivity

private theorem antitoneHalfLine {f d : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) (hd : ∀ t > 0, HasDerivAt f (d t) t)
    (hs : ∀ t > 0, d t ≤ 0) : AntitoneOn f (Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _) hf
  · rw [interior_Ici]
    exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    exact fun t ht => (hd t ht).deriv.symm ▸ hs t ht

private theorem energy_cont (s : ℝ) : Continuous (energy s : U × U → ℝ) := by
  unfold energy
  fun_prop

omit [InnerProductSpace ℂ U] in
private theorem size_cont : Continuous (sizeSq : U × U → ℝ) := by
  unfold sizeSq
  fun_prop

private theorem antitoneGap {s K : ℝ} {A : U × U →L[ℂ] U × U} (hK : 0 < K)
    (hA : Diss s K A) {z : ℝ → U × U}
    (hc : ContinuousOn z (Ici 0)) (hd : ∀ t > 0, HasDerivAt z (A (z t)) t) :
    AntitoneOn (fun t => energy s (z t) - coefficient K * sizeSq (z t)) (Ici 0) := by
  have hcoef : coefficient K * (4 * K) = K⁻¹ := by
    unfold coefficient
    field_simp
  apply antitoneHalfLine ((energy_cont s).comp_continuousOn hc |>.sub
    ((size_cont.comp_continuousOn hc).const_mul _))
    (fun t ht => (energyDeriv (s := s) (hd t ht)).sub ((sizeDeriv (hd t ht)).const_mul _))
  intro t _
  have h₁ := hA.2 (z t)
  have h₂ := mul_le_mul_of_nonneg_left (sizeRateBound hA.1 (z t)) (coefficient_pos hK).le
  rw [show coefficient K * -(4 * K * sizeSq (z t)) = -(K⁻¹ * sizeSq (z t)) by
    rw [mul_neg, ← mul_assoc, hcoef]] at h₂
  linarith

private theorem coerciveLimit {s K : ℝ} {A : U × U →L[ℂ] U × U} (hK : 0 < K)
    (hA : Diss s K A) {z : ℝ → U × U}
    (hc : ContinuousOn z (Ici 0)) (hd : ∀ t > 0, HasDerivAt z (A (z t)) t)
    (hl : Tendsto z atTop (𝓝 0)) (t : ℝ) (ht : 0 ≤ t) :
    coefficient K * sizeSq (z t) ≤ energy s (z t) := by
  have he := (energy_cont s).tendsto (0 : U × U) |>.comp hl
  have hn := size_cont.tendsto (0 : U × U) |>.comp hl
  have hlim := he.sub (hn.const_mul (coefficient K))
  have hzero : energy s (0 : U × U) - coefficient K * sizeSq (0 : U × U) = 0 := by
    simp [energy, sizeSq]
  rw [hzero] at hlim
  apply sub_nonneg.mp
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop t] with r hr
  exact antitoneGap hK hA hc hd ht (ht.trans hr) hr

omit [FiniteDimensional ℂ E] in
private theorem flow_zero (A : E →L[ℂ] E) (z : E) : flow A 0 z = z := by
  simp [flow]

include fdU

private theorem coerciveStable {s K : ℝ} {A : U × U →L[ℂ] U × U} (hK : 0 < K)
    (hA : Diss s K A) {z : U × U} (hz : z ∈ stable A) :
    coefficient K * sizeSq z ≤ energy s z := by
  have h := coerciveLimit hK hA (fun t _ => (derivFlow A t z).continuousAt.continuousWithinAt)
    (fun t _ => derivFlow A t z) hz 0 le_rfl
  rwa [flow_zero] at h

omit [FiniteDimensional ℂ U] in
private theorem eqZeroOfEnergy {s K : ℝ} (hK : 0 < K) {z : U × U}
    (h : coefficient K * sizeSq z ≤ energy s z) (he : energy s z ≤ 0) : z = 0 := by
  have hz := nonpos_of_mul_nonpos_right (h.trans he) (coefficient_pos hK)
  unfold sizeSq at hz
  exact Prod.ext
    (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖z.2‖, norm_nonneg z.1]))
    (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖z.1‖, norm_nonneg z.2]))

private def firstProjection (S : Submodule ℂ (U × U)) : S →ₗ[ℂ] U :=
  (LinearMap.fst ℂ U U).comp S.subtype

private theorem firstProjection_injective {s K : ℝ} {A : U × U →L[ℂ] U × U}
    (hK : 0 < K) (hA : Diss s K A) : Function.Injective (firstProjection (stable A)) := by
  apply (injective_iff_map_eq_zero (firstProjection (stable A))).mpr
  intro z hz
  have hf : (z : U × U).1 = 0 := hz
  apply Subtype.ext
  exact eqZeroOfEnergy hK (coerciveStable hK hA z.property) (by simp [energy, hf])

private theorem stableDimensions {K : ℝ} {M : U × U →L[ℂ] U × U}
    (hK : 0 < K) (hM : GraphDissipative K⁻¹ K M) :
    Module.finrank ℂ (stable M) = Module.finrank ℂ U ∧
    Module.finrank ℂ (stable (-M)) = Module.finrank ℂ U := by
  have h₁ := LinearMap.finrank_le_finrank_of_injective
    (firstProjection_injective hK (dissForward hM))
  have h₂ := LinearMap.finrank_le_finrank_of_injective
    (firstProjection_injective hK (dissBackward hM))
  have h := Submodule.finrank_sup_add_finrank_inf_eq (stable M) (stable (-M))
  rw [stableSup K hK M hM, finrank_top, Module.finrank_prod] at h
  constructor <;> omega

private theorem graphOfStable {s K : ℝ} {A : U × U →L[ℂ] U × U}
    (hK : 0 < K) (hA : Diss s K A) (hd : Module.finrank ℂ (stable A) = Module.finrank ℂ U) :
    ∃ X : U →L[ℂ] U, GraphInvariant A X ∧ ∀ u, (u, X u) ∈ stable A := by
  let e := (LinearEquiv.ofInjectiveOfFinrankEq (firstProjection (stable A))
    (firstProjection_injective hK hA) hd).toContinuousLinearEquiv
  let X : U →L[ℂ] U := (ContinuousLinearMap.snd ℂ U U).comp
    ((stable A).subtypeL.comp e.symm.toContinuousLinearMap)
  have fst_e (u : U) : (e.symm u : U × U).1 = u := e.apply_symm_apply u
  have lift (u : U) : (u, X u) = (e.symm u : U × U) := Prod.ext (fst_e u).symm rfl
  have mem (u : U) : (u, X u) ∈ stable A := lift u ▸ (e.symm u).property
  refine ⟨X, fun u => ?_, mem⟩
  let w : stable A := ⟨A (u, X u), stable_map (mem u)⟩
  have hw : e w = (A (u, X u)).1 := rfl
  rw [← hw]
  change w.val.2 = (e.symm (e w) : U × U).2
  rw [e.symm_apply_apply]

omit [FiniteDimensional ℂ U] in
private theorem coordinateBounds {s K : ℝ} (hs : |s| = 1) (hK : 0 < K)
    {z : U × U} (h : coefficient K * sizeSq z ≤ energy s z) :
    ‖z.2‖ ≤ (coefficient K)⁻¹ * ‖z.1‖ ∧ ‖z.1‖ ≤ (coefficient K)⁻¹ * ‖z.2‖ := by
  have hc := coefficient_pos hK
  have hsz := h.trans (energyUpper hs z)
  have h₁ : coefficient K * ‖z.1‖ ^ 2 ≤ ‖z.1‖ * ‖z.2‖ :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg ‖z.2‖)) hc.le).trans hsz
  have h₂ : coefficient K * ‖z.2‖ ^ 2 ≤ ‖z.1‖ * ‖z.2‖ :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg ‖z.1‖)) hc.le).trans hsz
  constructor
  · rw [inv_mul_eq_div, le_div_iff₀ hc]
    by_cases hz : ‖z.2‖ = 0
    · simp [hz]
    · apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
      nlinarith only [h₂]
  · rw [inv_mul_eq_div, le_div_iff₀ hc]
    by_cases hz : ‖z.1‖ = 0
    · simp [hz]
    · apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
      nlinarith only [h₁]

private theorem boundedInverse (D : U →L[ℂ] U) {b : ℝ} (hb : 0 ≤ b)
    (hD : ∀ u, ‖u‖ ≤ b * ‖D u‖) :
    ∃ D' : U →L[ℂ] U, (∀ u, D' (D u) = u ∧ D (D' u) = u) ∧ ‖D'‖ ≤ b := by
  have hj : Function.Injective D.toLinearMap := (injective_iff_map_eq_zero D.toLinearMap).mpr
    fun u hu => norm_eq_zero.mp (le_antisymm (by simpa [show D u = 0 from hu] using hD u)
      (norm_nonneg _))
  let e := (LinearEquiv.ofInjectiveOfFinrankEq D.toLinearMap hj rfl).toContinuousLinearEquiv
  refine ⟨e.symm.toContinuousLinearMap, fun u => ⟨e.symm_apply_apply u, e.apply_symm_apply u⟩, ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ hb
  intro u
  have h := hD (e.symm u)
  rwa [show D (e.symm u) = u from e.apply_symm_apply u] at h

omit fdU in
private theorem graphEnergyDecay {s K : ℝ} {A : U × U →L[ℂ] U × U}
    (hK : 0 < K) (hs : |s| = 1) (hA : Diss s K A)
    {z : ℝ → U × U} (hc : ContinuousOn z (Ici 0))
    (hd : ∀ t > 0, HasDerivAt z (A (z t)) t) (t : ℝ) (ht : 0 ≤ t) :
    energy s (z t) ≤ Real.exp (-(t / K)) * energy s (z 0) := by
  let f := fun r : ℝ => Real.exp (r / K) * energy s (z r)
  have hf : ContinuousOn f (Ici 0) := by
    exact ((Real.continuous_exp.comp (continuous_id.div_const _)).continuousOn).mul
      ((energy_cont s).comp_continuousOn hc)
  have he (r : ℝ) : HasDerivAt (fun x : ℝ => Real.exp (x / K))
      (Real.exp (r / K) * K⁻¹) r := by
    simpa only [id_eq, one_div] using ((hasDerivAt_id r).div_const K).exp
  have d := antitoneHalfLine hf (fun r hr => (he r).mul (energyDeriv (s := s) (hd r hr))) (by
    intro r _
    have hj : energy s (z r) ≤ sizeSq (z r) := (energyUpper hs _).trans (by
      unfold sizeSq
      nlinarith [sq_nonneg (‖(z r).1‖ - ‖(z r).2‖)])
    have hh := mul_le_mul_of_nonneg_left hj (inv_pos.mpr hK).le
    have h := hA.2 (z r)
    convert mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (r / K)).le
      (show K⁻¹ * energy s (z r) + energyRate s A (z r) ≤ 0 by linarith) using 1; ring)
  have h := d (le_refl 0) ht ht
  change Real.exp (t / K) * energy s (z t) ≤ Real.exp (0 / K) * energy s (z 0) at h
  simpa only [zero_div, Real.exp_zero, one_mul, ← div_eq_inv_mul, Real.exp_neg] using
    (le_div_iff₀' (Real.exp_pos (t / K))).mpr (by simpa only [zero_div, Real.exp_zero, one_mul] using h)

omit [NormedAddCommGroup U] [InnerProductSpace ℂ U] fdU in
private theorem flowIntertwine (A : E →L[ℂ] E) (B : F →L[ℂ] F) (L : E →L[ℂ] F)
    (h : ∀ z, L (A z) = B (L z)) (t : ℝ) (z : E) :
    L (flow A t z) = flow B t (L z) := by
  let := FiniteDimensional.complete ℂ E
  let := FiniteDimensional.complete ℂ F
  have hp (n : ℕ) : L ((((t : ℂ) • A) ^ n) z) = (((t : ℂ) • B) ^ n) (L z) := by
    induction n with
    | zero => simp only [pow_zero, one_apply_eq_self]
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, smul_apply,
        smul_apply, map_smul, h, ih]
  have ha := ((exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • A)).mapL
    (ContinuousLinearMap.apply ℂ E z)).mapL L
  have hb := (exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • B)).mapL
    (ContinuousLinearMap.apply ℂ F (L z))
  simp only [ContinuousLinearMap.apply_apply, map_smul, hp] at ha hb
  exact ha.unique hb

omit [FiniteDimensional ℂ E] [NormedAddCommGroup U] [InnerProductSpace ℂ U] fdU in
private theorem stableFlow {A : E →L[ℂ] E} {z : E} (hz : z ∈ stable A) (r : ℝ) :
    flow A r z ∈ stable A := by
  let B := exp ((r : ℂ) • A)
  have hAB : Commute A B := commute_flow (Commute.refl A) r
  have hcomm (t : ℝ) : Commute (exp ((t : ℂ) • A)) B := (hAB.smul_left _).exp_left
  have h := (B.continuous.tendsto 0).comp hz
  rw [map_zero] at h
  exact h.congr (fun t => DFunLike.congr_fun (hcomm t).eq.symm z)

private def liftGraph (X : U →L[ℂ] U) : U →L[ℂ] U × U :=
  (ContinuousLinearMap.id ℂ U).prod X

omit fdU in
private theorem graphIntertwine {A : U × U →L[ℂ] U × U} {X : U →L[ℂ] U}
    (hX : GraphInvariant A X) (u : U) :
    liftGraph X (graphGenerator A X u) = A (liftGraph X u) :=
  Prod.ext rfl (hX u).symm

omit [InnerProductSpace ℂ U] fdU in
private theorem normSq_le_sizeSq (z : U × U) : ‖z‖ ^ 2 ≤ sizeSq z := by
  rw [Prod.norm_def, max_def]
  split <;> unfold sizeSq <;> nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]

omit fdU in
private theorem trajectoryBound {s K D : ℝ} {z : ℝ → U × U} {t : ℝ}
    (hK : 0 < K) (hD : 0 ≤ D)
    (h₁ : coefficient K * sizeSq (z t) ≤ energy s (z t))
    (h₂ : energy s (z t) ≤ Real.exp (-(t / K)) * energy s (z 0))
    (h₃ : energy s (z 0) ≤ coefficient K * D ^ 2) :
    ‖z t‖ ≤ D * Real.exp (-(t / (2 * K))) := by
  have h := (mul_le_mul_of_nonneg_left (normSq_le_sizeSq (z t)) (coefficient_pos hK).le).trans
    (h₁.trans (h₂.trans (mul_le_mul_of_nonneg_left h₃ (Real.exp_pos _).le)))
  have harg : -(t / (2 * K)) + -(t / (2 * K)) = -(t / K) := by field_simp; ring
  have hexp : Real.exp (-(t / (2 * K))) ^ 2 = Real.exp (-(t / K)) := by
    rw [pow_two, ← Real.exp_add, harg]
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  apply le_of_mul_le_mul_left _ (coefficient_pos hK)
  rw [mul_pow, hexp]
  convert h using 1; ring

private theorem graphPropagator {s K : ℝ} {A : U × U →L[ℂ] U × U} {X : U →L[ℂ] U}
    (hK : 0 < K) (hs : |s| = 1) (hA : Diss s K A) (hi : GraphInvariant A X)
    (hm : ∀ u, (u, X u) ∈ stable A) (t : ℝ) (ht : 0 ≤ t) :
    ‖exp ((t : ℂ) • graphGenerator A X)‖ ≤
      (coefficient K)⁻¹ * Real.exp (-(t / (2 * K))) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity [coefficient_pos hK])
  intro u
  let z := fun r => flow A r (u, X u)
  let b := (coefficient K)⁻¹
  have h₀ : coefficient K * sizeSq (u, X u) ≤ energy s (u, X u) :=
    coerciveStable hK hA (hm u)
  have hX : ‖X u‖ ≤ b * ‖u‖ := (coordinateBounds hs hK h₀).1
  have hj : energy s (z 0) ≤ coefficient K * (b * ‖u‖) ^ 2 := by
    change energy s (flow A 0 (u, X u)) ≤ _
    rw [flow_zero]
    calc
      energy s (u, X u) ≤ ‖u‖ * ‖X u‖ := energyUpper hs _
      _ ≤ ‖u‖ * (b * ‖u‖) := mul_le_mul_of_nonneg_left hX (norm_nonneg u)
      _ = _ := by dsimp [b]; field_simp [(coefficient_pos hK).ne']
  have hd := graphEnergyDecay hK hs hA
    (fun r _ => (derivFlow A r (u, X u)).continuousAt.continuousWithinAt)
    (fun r _ => derivFlow A r (u, X u)) t ht
  have hb := trajectoryBound hK (mul_nonneg (inv_nonneg.mpr (coefficient_pos hK).le) (norm_nonneg u))
    (coerciveStable hK hA (stableFlow (hm u) t)) hd hj
  have hl := flowIntertwine (graphGenerator A X) A (liftGraph X) (graphIntertwine hi) t u
  have hfst : exp ((t : ℂ) • graphGenerator A X) u = (z t).1 := congrArg Prod.fst hl
  rw [hfst]
  exact (norm_fst_le _).trans (hb.trans_eq (by ring))

omit fdU in
private theorem lowerEnergy {s K : ℝ} (hK : 0 < K) {u v : U}
    (h : coefficient K * sizeSq (u, v) ≤ energy s (u, v)) :
    coefficient K * ‖u‖ ^ 2 ≤ s * (inner ℂ u v).re :=
  (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg ‖v‖))
    (coefficient_pos hK).le).trans h

omit fdU in
private theorem differenceBound {K : ℝ} (hK : 0 < K) {u x y : U}
    (hx : coefficient K * ‖u‖ ^ 2 ≤ (inner ℂ u x).re)
    (hy : (inner ℂ u y).re ≤ -(coefficient K * ‖u‖ ^ 2)) :
    ‖u‖ ≤ (coefficient K)⁻¹ * ‖x - y‖ := by
  have h₁ : coefficient K * ‖u‖ ^ 2 ≤ (inner ℂ u (x - y)).re := by
    rw [inner_sub_right, Complex.sub_re]
    nlinarith only [hx, hy, mul_nonneg (coefficient_pos hK).le (sq_nonneg ‖u‖)]
  have h₂ : coefficient K * ‖u‖ ^ 2 ≤ ‖u‖ * ‖x - y‖ :=
    h₁.trans ((le_abs_self _).trans (innerBound _ _))
  have hc := coefficient_pos hK
  rw [inv_mul_eq_div, le_div_iff₀ hc]
  by_cases hz : ‖u‖ = 0
  · simp [hz]
  · apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
    nlinarith only [h₂]

omit fdU
private theorem expBound {K t : ℝ} (hK : 2 ≤ K) (ht : 0 ≤ t) :
    (coefficient K)⁻¹ * Real.exp (-(t / (2 * K))) ≤ K ^ 4 * Real.exp (-(t / K ^ 4)) := by
  have hK₀ : 0 < K := by linarith
  have hK₂ : 4 ≤ K ^ 2 := by nlinarith
  have h₁ : (coefficient K)⁻¹ ≤ K ^ 4 := by
    rw [coefficient, inv_inv, show (4 : ℕ) = 2 + 2 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_right hK₂ (sq_nonneg K)
  have h₂ : 2 * K ≤ K ^ 4 := by
    apply le_trans _ h₁
    rw [coefficient, inv_inv]
    nlinarith
  exact mul_le_mul h₁ (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left ht
    (by positivity : 0 < 2 * K) h₂))) (Real.exp_pos _).le (by positivity)

private theorem boundCoefficient {K : ℝ} (hK : 2 ≤ K) : (coefficient K)⁻¹ ≤ K ^ 4 := by
  simpa only [zero_div, neg_zero, Real.exp_zero, mul_one] using expBound hK (le_refl (0 : ℝ))

private theorem splitProof : RegGraphSplit.Stmt := by
  refine ⟨4, ?_⟩
  intro U _ _ _ K M hK hM
  have hK₀ : 0 < K := by linarith
  have hb := boundCoefficient hK
  have hβ := coefficient_pos hK₀
  have hc : (K ^ 4)⁻¹ ≤ coefficient K := by
    have h := one_div_le_one_div_of_le (inv_pos.mpr hβ) hb
    simpa only [one_div, inv_inv] using h
  obtain ⟨hd₁, hd₂⟩ := stableDimensions hK₀ hM
  obtain ⟨X, hX, hXm⟩ := graphOfStable hK₀ (dissForward hM) hd₁
  obtain ⟨Y, hY, hYm⟩ := graphOfStable hK₀ (dissBackward hM) hd₂
  have hXc (u : U) := coerciveStable hK₀ (dissForward hM) (hXm u)
  have hYc (u : U) := coerciveStable hK₀ (dissBackward hM) (hYm u)
  have hx (u : U) : coefficient K * ‖u‖ ^ 2 ≤ (inner ℂ u (X u)).re := by
    simpa only [one_mul] using lowerEnergy hK₀ (hXc u)
  have hy (u : U) : (inner ℂ u (Y u)).re ≤ -(coefficient K * ‖u‖ ^ 2) := by
    have h := lowerEnergy hK₀ (hYc u)
    linarith
  have bx (u : U) := coordinateBounds (s := 1) (abs_one) hK₀ (hXc u)
  have by' (u : U) := coordinateBounds (s := -1) (by rw [abs_neg, abs_one]) hK₀ (hYc u)
  obtain ⟨X', hXi, hXb⟩ := boundedInverse X (inv_nonneg.mpr hβ.le) (fun u => (bx u).2)
  obtain ⟨Y', hYi, hYb⟩ := boundedInverse Y (inv_nonneg.mpr hβ.le) (fun u => (by' u).2)
  obtain ⟨Z, hZi, hZb⟩ := boundedInverse (X - Y) (inv_nonneg.mpr hβ.le)
    (fun u => differenceBound hK₀ (hx u) (hy u))
  have hYinv : GraphInvariant M Y := by
    intro u
    have h := hY u
    change -(M (u, Y u)).2 = Y (-(M (u, Y u)).1) at h
    rw [map_neg] at h
    exact neg_injective h
  have hgen : graphGenerator (-M) Y = -graphGenerator M Y := by
    ext u
    rfl
  refine ⟨X, X', Y, Y', Z, hX, hYinv, fun u => ⟨(hXi u).1, (hXi u).2,
    (hYi u).1, (hYi u).2, (hZi u).1, (hZi u).2⟩, ?_, hXb.trans hb, ?_,
    hYb.trans hb, hZb.trans hb, ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound X (by positivity)
    exact fun u => (bx u).1.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg u))
  · apply ContinuousLinearMap.opNorm_le_bound Y (by positivity)
    exact fun u => (by' u).1.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg u))
  · intro u
    have h := mul_le_mul_of_nonneg_right hc (sq_nonneg ‖u‖)
    exact ⟨h.trans (hx u), (hy u).trans (neg_le_neg h)⟩
  · intro t ht
    have h := graphPropagator hK₀ (s := -1) (by rw [abs_neg, abs_one])
      (dissBackward hM) hY hYm t ht
    rw [hgen, smul_neg, ← neg_smul] at h
    exact ⟨(graphPropagator hK₀ abs_one (dissForward hM) hX hXm t ht).trans (expBound hK ht),
      h.trans (expBound hK ht)⟩

private theorem graphEigenNeg {K : ℝ} {M : U × U →L[ℂ] U × U} {X : U →L[ℂ] U}
    (hK : 0 < K) (hM : GraphDissipative K⁻¹ K M) (hX : GraphInvariant M X)
    (hJ : ∀ u, 0 ≤ (inner ℂ u (X u)).re) {μ : ℂ} {u : U} (hu : u ≠ 0)
    (he : graphGenerator M X u = μ • u) : μ.re < 0 := by
  have hm := graphIntertwine hX u
  rw [he, map_smul] at hm
  have h := hM.2 (u, X u)
  change (inner ℂ (M (u, X u)).1 (X u)).re + (inner ℂ u (M (u, X u)).2).re ≤
    -(K⁻¹ * (‖u‖ ^ 2 + ‖X u‖ ^ 2)) at h
  rw [← show μ • (u, X u) = M (u, X u) from hm] at h
  change (inner ℂ (μ • u) (X u)).re + (inner ℂ u (μ • X u)).re ≤ _ at h
  have hsum : starRingEnd ℂ μ + μ = (2 * μ.re : ℝ) := by
    apply Complex.ext <;> simp [two_mul]
  rw [inner_smul_left, inner_smul_right, ← Complex.add_re, ← add_mul, hsum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
  have hstrict : 0 < K⁻¹ * (‖u‖ ^ 2 + ‖X u‖ ^ 2) :=
    mul_pos (inv_pos.mpr hK) (add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr hu) _)
      (sq_nonneg _))
  by_contra! hn
  have hnonneg := mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hn) (hJ u)
  linarith

include fdU in
private theorem positiveGraphStable {K : ℝ} {M : U × U →L[ℂ] U × U} {X : U →L[ℂ] U}
    (hK : 0 < K) (hM : GraphDissipative K⁻¹ K M) (hX : GraphInvariant M X)
    (hJ : ∀ u, 0 ≤ (inner ℂ u (X u)).re) (u : U) : (u, X u) ∈ stable M := by
  let A := graphGenerator M X
  let a := A.toLinearMap
  have ha : stable A = ⊤ := by
    apply top_unique
    rw [← Module.End.iSup_maxGenEigenspace_eq_top a]
    refine iSup_le fun μ v hv => ?_
    by_cases hz : v = 0
    · rw [hz]
      exact Submodule.zero_mem _
    obtain ⟨n, hn⟩ := (Module.End.mem_maxGenEigenspace a μ v).mp hv
    have hμ : Module.End.HasGenEigenvalue a μ n := by
      apply Module.End.hasGenEigenvalue_iff.mpr
      rw [Submodule.ne_bot_iff]
      exact ⟨v, Module.End.mem_genEigenspace_nat.mpr hn, hz⟩
    obtain ⟨w, hw, hwne⟩ := (Module.End.hasEigenvalue_of_hasGenEigenvalue hμ).exists_hasEigenvector
    have hneg := graphEigenNeg hK hM hX hJ hwne (Module.End.mem_eigenspace_iff.mp hw)
    refine generalizedDecay A μ v n hneg ?_
    change ((A - μ • 1) ^ n).toLinearMap v = 0
    rw [ContinuousLinearMap.toLinearMap_pow]
    exact hn
  have hu : u ∈ stable A := ha.symm ▸ Submodule.mem_top
  change Tendsto (fun t => flow A t u) atTop (𝓝 0) at hu
  have h := ((liftGraph X).continuous.tendsto 0).comp hu
  rw [map_zero] at h
  exact h.congr (fun t => flowIntertwine A M (liftGraph X) (graphIntertwine hX) t u)

private theorem uniqueProof : RegGraphUnique.Stmt := by
  intro U _ _ _ K M X hK hM hX hJ z hc hd hl t ht
  have hK₀ : 0 < K := by linarith
  let w := fun r => flow M r ((z 0).1, X (z 0).1)
  have hwd (r : ℝ) : HasDerivAt w (M (w r)) r := derivFlow M r _
  have hwc : Continuous w := continuous_iff_continuousAt.mpr fun r => (hwd r).continuousAt
  have hwl : Tendsto w atTop (𝓝 0) := positiveGraphStable hK₀ hM hX hJ _
  let v := fun r => z r - w r
  have hvc : ContinuousOn v (Ici 0) := hc.sub hwc.continuousOn
  have hvd (r : ℝ) (hr : 0 < r) : HasDerivAt v (M (v r)) r := by
    change HasDerivAt v (M (z r - w r)) r
    rw [map_sub]
    exact (hd r hr).sub (hwd r)
  have hvl : Tendsto v atTop (𝓝 0) := by simpa only [sub_zero] using hl.sub hwl
  have hv0 : (v 0).1 = 0 := by
    change (z 0).1 - (flow M 0 ((z 0).1, X (z 0).1)).1 = 0
    rw [flow_zero, sub_self]
  have hA := dissForward hM
  have hm := antitoneHalfLine ((energy_cont 1).comp_continuousOn hvc)
    (fun r hr => energyDeriv (s := 1) (hvd r hr)) (fun r _ =>
      (hA.2 (v r)).trans (neg_nonpos.mpr (by unfold sizeSq; positivity)))
  have he : energy 1 (v t) ≤ 0 := (hm (le_refl 0) ht ht).trans (by simp [energy, hv0])
  have hv := eqZeroOfEnergy hK₀ (coerciveLimit hK₀ hA hvc hvd hvl t ht) he
  have hw : liftGraph X (flow (graphGenerator M X) t (z 0).1) = w t :=
    flowIntertwine _ _ _ (graphIntertwine hX) t _
  have hz : z t = w t := sub_eq_zero.mp hv
  rw [hz, ← hw]
  rfl

end BoundaryLayers.Graphs

namespace BoundaryLayers

public theorem RegGraphSplit.proof : RegGraphSplit.Stmt := Graphs.splitProof

public theorem RegGraphUnique.proof : RegGraphUnique.Stmt := Graphs.uniqueProof

end BoundaryLayers
