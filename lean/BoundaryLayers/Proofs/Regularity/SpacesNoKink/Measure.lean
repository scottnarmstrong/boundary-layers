/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Spaces
import all BoundaryLayers.Proofs.Regularity.SpacesNoKink.NoKink
import all BoundaryLayers.Proofs.Regularity.SpacesNoKink.Tangent
import all BoundaryLayers.Proofs.Regularity.SpacesNoKink.Weak
import BoundaryLayers.Proofs.Regularity.SpacesSharp.Differences
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! The integrable case and the annular tests for the derivatives of order `d`. -/

open Set Filter Metric MeasureTheory Topology
open scoped ContDiff ENNReal

namespace BoundaryLayers.SpacesNoKink

variable {D : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private noncomputable def pairing {j : ℕ} (F : Point D → V) (v : Fin j → Point D)
    (φ : Point D → ℝ) : V :=
  ∫ x, iteratedFDeriv ℝ j φ x v • F x

private theorem eval_continuous {j : ℕ} {φ : Point D → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (v : Fin j → Point D) : Continuous (fun x => iteratedFDeriv ℝ j φ x v) :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Point D) ℝ v).continuous.comp
    (hφ.continuous_iteratedFDeriv (by simp))

private theorem eval_compact {j : ℕ} {φ : Point D → ℝ} (hc : HasCompactSupport φ)
    (v : Fin j → Point D) : HasCompactSupport (fun x => iteratedFDeriv ℝ j φ x v) := by
  apply (hc.iteratedFDeriv (𝕜 := ℝ) j).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  exact subset_closure fun he => hx (by simp [he])

omit [CompleteSpace V] in
private theorem pairing_integrable {j : ℕ} {F : Point D → V} (hF : Continuous F)
    {φ : Point D → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (v : Fin j → Point D) :
    Integrable (fun x => iteratedFDeriv ℝ j φ x v • F x) volume :=
  ((eval_continuous hφ v).smul hF).integrable_of_hasCompactSupport (eval_compact hc v).smul_right

omit [CompleteSpace V] in
private theorem pairing_const (j : ℕ) (z : V) (v : Fin (j + 1) → Point D)
    {φ : Point D → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    pairing (fun _ => z) v φ = 0 := by
  let ψ : Point D → ℝ := fun x => iteratedFDeriv ℝ j φ x (Fin.tail v)
  have hψd : ∀ x, fderiv ℝ ψ x (v 0) = iteratedFDeriv ℝ (j + 1) φ x v := by
    intro x
    exact ((hφ.differentiable_iteratedFDeriv
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j)) x).iteratedFDeriv_succ_apply_left').symm
  have hi : Integrable (fun x => fderiv ℝ ψ x (v 0) • z) volume := by
    simp_rw [hψd]
    exact pairing_integrable continuous_const hφ hc v
  have hψDiff (x) : DifferentiableAt ℝ ψ x :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Point D) ℝ (Fin.tail v)).differentiableAt.comp x
      (hφ.differentiable_iteratedFDeriv (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j)) x)
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (f := ψ) (g := fun _ => z) (v := v 0) hi
    (by simp) (((eval_continuous hφ (Fin.tail v)).smul continuous_const).integrable_of_hasCompactSupport
      (eval_compact hc (Fin.tail v)).smul_right)
    (fun x _ => hψDiff x) (fun _ _ => differentiableAt_const _)
  have hh := congrArg Neg.neg h
  simpa [pairing, hψd] using hh.symm

private noncomputable def scaledTest (a : Point D) (r : ℝ) (φ : Point D → ℝ) (x : Point D) : ℝ :=
  φ (r⁻¹ • (x - a))

private theorem scaled_smooth (a : Point D) (r : ℝ) {φ : Point D → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (scaledTest a r φ) :=
  hφ.comp ((contDiff_id.sub contDiff_const).const_smul _)

private theorem support_scaled (a : Point D) (r : ℝ) (φ : Point D → ℝ) :
    tsupport (scaledTest a r φ) ⊆ (fun x => r⁻¹ • (x - a)) ⁻¹' tsupport φ := by
  have hcont : Continuous (fun x : Point D => r⁻¹ • (x - a)) := by fun_prop
  apply closure_minimal _ ((isClosed_tsupport φ).preimage hcont)
  intro x hx
  exact subset_closure hx

private theorem compact_scaled (a : Point D) {r : ℝ} (hr : 0 < r)
    {φ : Point D → ℝ} (hc : HasCompactSupport φ) : HasCompactSupport (scaledTest a r φ) := by
  have hcont : Continuous (fun x : Point D => a + r • x) := by fun_prop
  apply (hc.image hcont).of_isClosed_subset (isClosed_tsupport _)
  intro x hx
  have hp := support_scaled a r φ hx
  refine ⟨r⁻¹ • (x - a), hp, ?_⟩
  change a + r • (r⁻¹ • (x - a)) = x
  rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]

omit [CompleteSpace V] in
private theorem scaled_pairing (F : Point D → V) (a : Point D) {r : ℝ} (hr : 0 < r)
    (v : Fin (D + 1) → Point D) {φ : Point D → ℝ} :
    pairing F v (scaledTest a r φ) =
      pairing (fun x => r⁻¹ • F (a + r • x)) v φ := by
  let Q : Point D → V := fun x => iteratedFDeriv ℝ (D + 1) φ x v • F (a + r • x)
  have hd x : iteratedFDeriv ℝ (D + 1) (scaledTest a r φ) x v =
      (r⁻¹) ^ (D + 1) • iteratedFDeriv ℝ (D + 1) φ (r⁻¹ • (x - a)) v := by
    have h := affine_derivative_eval φ (D + 1) (-(r⁻¹ • a)) x r⁻¹
      (inv_ne_zero hr.ne') v
    have he (y : Point D) : -(r⁻¹ • a) + r⁻¹ • y = r⁻¹ • (y - a) := by
      rw [smul_sub, sub_eq_neg_add]
    simp only [he] at h
    exact h
  have heq x : F x = F (a + r • (r⁻¹ • (x - a))) := by
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  unfold pairing
  simp_rw [hd, smul_assoc]
  rw [integral_smul]
  have he : (fun x => iteratedFDeriv ℝ (D + 1) φ (r⁻¹ • (x - a)) v • F x) =
      fun x => Q (r⁻¹ • (x - a)) := by
    funext x
    exact congrArg (fun w => iteratedFDeriv ℝ (D + 1) φ (r⁻¹ • (x - a)) v • w) (heq x)
  rw [he, integral_sub_right_eq_self (fun x => Q (r⁻¹ • x)) a,
    Measure.integral_comp_inv_smul_of_nonneg volume Q hr.le, finrank_euclideanSpace_fin, smul_smul]
  have he₁ : r⁻¹ ^ (D + 1) * r ^ D = r⁻¹ := by
    rw [pow_succ, inv_pow, mul_right_comm, inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]
  rw [he₁, ← integral_smul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => smul_comm _ _ _

omit [CompleteSpace V] in
private theorem pairing_blowup (F : Point D → V) (hF : Continuous F)
    (a : Point D) {r : ℝ} (hr : 0 < r) (v : Fin (D + 1) → Point D)
    {φ : Point D → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    pairing (SpacesSharp.blowup F a r) v φ = pairing F v (scaledTest a r φ) := by
  have hg : Continuous (fun x => r⁻¹ • F (a + r • x)) := by fun_prop
  have h₁ := pairing_integrable hg hφ hc v
  have h₂ := pairing_integrable (F := fun _ => r⁻¹ • F a) continuous_const hφ hc v
  rw [scaled_pairing F a hr v]
  change (∫ x, iteratedFDeriv ℝ (D + 1) φ x v •
    (r⁻¹ • (F (a + r • x) - F a))) = _
  simp_rw [smul_sub]
  rw [integral_sub h₁ h₂]
  change pairing (fun x => r⁻¹ • F (a + r • x)) v φ -
    pairing (fun _ => r⁻¹ • F a) v φ = _
  rw [pairing_const D _ _ hφ hc, sub_zero]

private theorem scaled_small (a : Point D) {φ : Point D → ℝ} (hc : HasCompactSupport φ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), tsupport (scaledTest a r φ) ⊆ ball a δ := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn continuousOn_id
  have hzero : Tendsto (fun r : ℝ => r * M) (𝓝[>] 0) (𝓝 0) := by
    have hzero' : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_mul] using hzero'.mul_const M
  filter_upwards [self_mem_nhdsWithin, hzero.eventually_lt_const hδ] with r hr hsmall
  intro x hx
  have hpos : 0 < r := hr
  have hnorm : ‖x - a‖ = r * ‖r⁻¹ • (x - a)‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  rw [mem_ball, dist_eq_norm, hnorm]
  exact (mul_le_mul_of_nonneg_left (hM _ (support_scaled a r φ hx)) hpos.le).trans_lt hsmall

omit [CompleteSpace V] in
private theorem pairing_add {j : ℕ} {T : Point D → V} (hT : Continuous T)
    (v : Fin j → Point D) {φ ψ : Point D → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hφc : HasCompactSupport φ) (hψc : HasCompactSupport ψ) :
    pairing T v (φ + ψ) = pairing T v φ + pairing T v ψ := by
  unfold pairing
  have hd x := iteratedFDeriv_add_apply (x := x) (i := j)
    ((hφ.contDiffAt (x := x)).of_le (by simp : (j : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
    ((hψ.contDiffAt (x := x)).of_le (by simp : (j : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
  simp_rw [hd, add_apply, add_smul]
  exact integral_add (pairing_integrable hT hφ hφc v) (pairing_integrable hT hψ hψc v)

private theorem support_add_subset (φ ψ : Point D → ℝ) :
    tsupport (φ + ψ) ⊆ tsupport φ ∪ tsupport ψ := by
  apply closure_minimal _ ((isClosed_tsupport _).union (isClosed_tsupport _))
  intro x hx
  by_contra hn
  have hφ : x ∉ tsupport φ := fun h => hn (Or.inl h)
  have hψ : x ∉ tsupport ψ := fun h => hn (Or.inr h)
  apply hx
  simp [image_eq_zero_of_notMem_tsupport hφ, image_eq_zero_of_notMem_tsupport hψ]

omit [CompleteSpace V] in
private theorem pairing_limit {F T : Point D → V} {a : Point D} {M : ℝ}
    (hLip : ∀ x y, ‖F x - F y‖ ≤ M * ‖x - y‖)
    (hhom : ∀ s ≥ (0 : ℝ), ∀ x, T (s • x) = s • T x)
    (herr : (fun z => F (a + z) - F a - T z) =o[𝓝 0] fun z => z)
    (v : Fin (D + 1) → Point D) {φ : Point D → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    Tendsto (fun r => pairing F v (scaledTest a r φ)) (𝓝[>] (0 : ℝ)) (𝓝 (pairing T v φ)) := by
  have hFc : Continuous F := (LipschitzWith.of_dist_le' (f := F) (K := M) fun x y => by
    simpa only [dist_eq_norm] using hLip x y).continuous
  have hscaled (r : ℝ) : Continuous (SpacesSharp.blowup F a r) := by
    unfold SpacesSharp.blowup
    fun_prop
  have hder := eval_continuous hφ v
  let bound := fun x => ‖iteratedFDeriv ℝ (D + 1) φ x v‖ * (M * ‖x‖)
  have hbi : Integrable bound volume :=
    (hder.norm.mul (continuous_const.mul continuous_norm)).integrable_of_hasCompactSupport
      ((eval_compact hc v).norm.mul_right)
  have h0 r (hr : 0 < r) x : ‖SpacesSharp.blowup F a r x‖ ≤ M * ‖x‖ := by
    have hh := SpacesSharp.blowup_lipschitz hLip a hr x 0
    simpa [SpacesSharp.blowup, sub_zero] using hh
  have he : Tendsto (fun r => pairing (SpacesSharp.blowup F a r) v φ) (𝓝[>] (0 : ℝ))
      (𝓝 (pairing T v φ)) := by
    apply tendsto_integral_filter_of_dominated_convergence bound
    · exact Eventually.of_forall fun r => (hder.smul (hscaled r)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact Eventually.of_forall fun x => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (h0 r hr x) (norm_nonneg _)
    · exact hbi
    · exact Eventually.of_forall fun x => (SpacesSharp.tendsto_blowup hhom herr x).const_smul _
  exact he.congr' ((show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin).mono fun r hr =>
      pairing_blowup F hFc a hr v hφ hc)

omit [CompleteSpace V] in
private theorem unbounded_tangent_pairing {T : Point D → V} (hT : Continuous T)
    (hhom : ∀ s ≥ (0 : ℝ), ∀ x, T (s • x) = s • T x)
    (v : Fin (D + 1) → Point D) {φ : Point D → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hφ₀ : (0 : Point D) ∉ tsupport φ)
    (hφb : ∀ x, |φ x| ≤ 1) (hp : pairing T v φ ≠ 0) (N : ℝ) :
    ∃ ψ : Point D → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      (∀ x, |ψ x| ≤ 1) ∧ N < ‖pairing T v ψ‖ := by
  have hex (n : ℕ) : ∃ ψ : Point D → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      (0 : Point D) ∉ tsupport ψ ∧ (∀ x, |ψ x| ≤ 1) ∧ pairing T v ψ = n • pairing T v φ := by
    induction n with
    | zero =>
      refine ⟨0, contDiff_const, HasCompactSupport.zero, by simp, by simp, ?_⟩
      simp [pairing]
    | succ n ih =>
      obtain ⟨ψ, hψ, hψc, hψ₀, hψb, hψp⟩ := ih
      obtain ⟨δ, hδ, hδs⟩ := Metric.isOpen_iff.mp (isClosed_tsupport ψ).isOpen_compl 0 hψ₀
      obtain ⟨r, (hr : 0 < r), hrs⟩ := ((show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin).and
        (scaled_small (0 : Point D) hc hδ)).exists
      let χ := scaledTest (0 : Point D) r φ
      have hχ := scaled_smooth 0 r hφ
      have hχc := compact_scaled 0 hr hc
      have hχ₀ : (0 : Point D) ∉ tsupport χ := by
        intro hx
        have hh := support_scaled 0 r φ hx
        exact hφ₀ (by simpa using hh)
      have hχp : pairing T v χ = pairing T v φ := by
        rw [show χ = scaledTest 0 r φ from rfl, scaled_pairing T 0 hr v]
        unfold pairing
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          dsimp only
          rw [zero_add, hhom r hr.le, smul_smul r⁻¹ r, inv_mul_cancel₀ hr.ne', one_smul]
      refine ⟨ψ + χ, hψ.add hχ, hψc.add hχc, ?_, ?_, ?_⟩
      · exact fun hh => (support_add_subset ψ χ hh).elim hψ₀ hχ₀
      · intro x
        by_cases hx : x ∈ tsupport χ
        · have hψz := image_eq_zero_of_notMem_tsupport (hδs (hrs hx))
          simpa only [Pi.add_apply, hψz, zero_add] using (show |χ x| ≤ 1 from hφb (r⁻¹ • (x - 0)))
        · simpa only [Pi.add_apply, image_eq_zero_of_notMem_tsupport hx, add_zero] using hψb x
      · rw [pairing_add hT v hψ hχ hψc hχc, hψp, hχp, succ_nsmul]
  have hpos := norm_pos_iff.mpr hp
  obtain ⟨n, hn⟩ := exists_nat_gt (N / ‖pairing T v φ‖)
  obtain ⟨ψ, hψ, hψc, _, hψb, hψp⟩ := hex n
  refine ⟨ψ, hψ, hψc, hψb, ?_⟩
  rw [hψp, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact (div_lt_iff₀ hpos).mp hn

omit [CompleteSpace V] in
private theorem unit_directions {j : ℕ} (P : Point D [×j]→L[ℝ] V)
    {w : Fin j → Point D} (hw : P w ≠ 0) :
    ∃ v : Fin j → Point D, (∀ i, ‖v i‖ ≤ 1) ∧ P v ≠ 0 := by
  let M := 1 + ∑ i, ‖w i‖
  have hM : 0 < M := by positivity
  refine ⟨fun i => M⁻¹ • w i, ?_, ?_⟩
  · intro i
    have hi : ‖w i‖ ≤ M := (Finset.single_le_sum (fun k _ => norm_nonneg (w k))
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM.le), inv_mul_eq_div]
    exact (div_le_one hM).mpr hi
  · rw [ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_fin]
    exact smul_ne_zero (pow_ne_zero _ (inv_ne_zero hM.ne')) hw

private theorem nonzero_annular_pairing {T : Point D → V} (hD : 2 ≤ D)
    (hT : ContDiffOn ℝ ∞ T {0}ᶜ) (hhom : ∀ s ≥ (0 : ℝ), ∀ x, T (s • x) = s • T x)
    (hnon : ∀ A : Point D →L[ℝ] V, T ≠ A) :
    ∃ (φ : Point D → ℝ) (v : Fin (D + 1) → Point D),
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (0 : Point D) ∉ tsupport φ ∧
      (∀ x, |φ x| ≤ 1) ∧ (∀ i, ‖v i‖ ≤ 1) ∧ pairing T v φ ≠ 0 := by
  obtain ⟨x, hx, w, hw⟩ := nonzero_tangent_derivative hD hT hhom hnon (D + 1) (by omega)
  obtain ⟨u, hu, hn⟩ := unit_directions (iteratedFDeriv ℝ (D + 1) T x) hw
  let J := D + 1
  let v : Fin J → Point D := u ∘ Fin.rev
  have hrev : v ∘ Fin.rev = u := funext fun i => by simp [v]
  let P := iteratedFDeriv ℝ J T x u
  obtain ⟨ℓ, _, hℓ⟩ := exists_dual_vector ℝ P (norm_ne_zero_iff.mpr hn)
  let p : Point D → ℝ := fun y => ℓ (iteratedFDeriv ℝ J T y u)
  have hp : 0 < p x := by
    change 0 < ℓ P
    rw [hℓ]
    exact norm_pos_iff.mpr hn
  let U : Set (Point D) := {0}ᶜ
  have hU : IsOpen U := isOpen_compl_singleton
  have hpc : ContinuousAt p x :=
    ℓ.continuous.continuousAt.comp
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin J => Point D) V u).continuous.continuousAt.comp
        ((hT.contDiffAt (hU.mem_nhds hx)).continuousAt_iteratedFDeriv (by simp)))
  have hh : {y | y ∈ U ∧ 0 < p y} ∈ 𝓝 x :=
    inter_mem (hU.mem_nhds hx) (hpc (lt_mem_nhds hp))
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.mp hh
  let χ : ContDiffBump x := ⟨ρ / 4, ρ / 2, by positivity, by linarith⟩
  let φ : ContDiffBump x := ⟨ρ / 16, ρ / 8, by positivity, by linarith⟩
  have hφU : tsupport φ ⊆ ball x (ρ / 4) := by
    rw [φ.tsupport_eq]
    exact closedBall_subset_ball (by change ρ / 8 < ρ / 4; linarith)
  have hχU : tsupport χ ⊆ U := by
    rw [χ.tsupport_eq]
    intro y hy
    exact (hρU (closedBall_subset_ball (by change ρ / 2 < ρ; linarith) hy)).1
  let G (y : Point D) := χ y • T y
  have hG : ContDiff ℝ ∞ G := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ U
    · exact χ.contDiff.contDiffAt.smul (hT.contDiffAt (hU.mem_nhds hy))
    · have he : G =ᶠ[𝓝 y] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun hs => hy (hχU hs))] with z hz
        simp [G, hz]
      exact contDiffAt_const.congr_of_eventuallyEq he
  have hGc : HasCompactSupport G := χ.hasCompactSupport.smul_right
  have heq (y) (hy : y ∈ tsupport φ) : G =ᶠ[𝓝 y] T := by
    filter_upwards [χ.eventuallyEq_one_of_mem_ball (hφU hy)] with z hz
    simp [G, hz]
  have hGd (m) : Integrable (iteratedFDeriv ℝ m G) volume :=
    (hG.continuous_iteratedFDeriv (by simp)).integrable_of_hasCompactSupport (hGc.iteratedFDeriv m)
  have hpair : pairing T v φ = pairing G v φ := by
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    change iteratedFDeriv ℝ J (φ : Point D → ℝ) y v • T y =
      iteratedFDeriv ℝ J (φ : Point D → ℝ) y v • G y
    by_cases hy : y ∈ tsupport φ
    · rw [(heq y hy).eq_of_nhds]
    · have hy' : y ∉ tsupport (iteratedFDeriv ℝ J (φ : Point D → ℝ)) :=
        fun h => hy (tsupport_iteratedFDeriv_subset J h)
      simp [image_eq_zero_of_notMem_tsupport hy']
  have hP := pairing_of_steps G J (fun m _ => hGd m)
    (fun m _ => smooth_steps hG m) φ φ.contDiff φ.hasCompactSupport v
  change pairing G v φ = (-1 : ℝ) ^ J •
    ∫ y, φ y • iteratedFDeriv ℝ J G y (v ∘ Fin.rev) at hP
  rw [hrev] at hP
  let g (y : Point D) := φ y * ℓ (iteratedFDeriv ℝ J G y u)
  have hg : Continuous g := φ.continuous.mul (ℓ.continuous.comp
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin J => Point D) V u).continuous.comp
      (hG.continuous_iteratedFDeriv (by simp))))
  have hgc : HasCompactSupport g := φ.hasCompactSupport.mul_right
  have hgev (y) (hy : y ∈ tsupport φ) : ℓ (iteratedFDeriv ℝ J G y u) = p y := by
    rw [((heq y hy).iteratedFDeriv ℝ J).eq_of_nhds]
  have hφball : tsupport φ ⊆ ball x ρ :=
    hφU.trans (ball_subset_ball (by linarith))
  have hgn : 0 ≤ g := by
    intro y
    by_cases hy : y ∈ tsupport φ
    · exact mul_nonneg φ.nonneg ((hgev y hy).symm ▸ (hρU (hφball hy)).2.le)
    · simp [g, image_eq_zero_of_notMem_tsupport hy]
  have hgx : g x ≠ 0 := by
    have hxφ : x ∈ tsupport φ := by rw [φ.tsupport_eq]; exact mem_closedBall_self φ.rOut_pos.le
    change φ x * ℓ (iteratedFDeriv ℝ J G x u) ≠ 0
    rw [hgev x hxφ, φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le), one_mul]
    exact hp.ne'
  have hgi := hg.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) hgc hgn hgx
  have hint : Integrable (fun y => φ y • iteratedFDeriv ℝ J G y u) volume :=
    (φ.continuous.smul ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin J => Point D) V u).continuous.comp
      (hG.continuous_iteratedFDeriv (by simp)))).integrable_of_hasCompactSupport φ.hasCompactSupport.smul_right
  have hneI : (∫ y, φ y • iteratedFDeriv ℝ J G y u) ≠ 0 := by
    intro hnI
    have hh := ℓ.integral_comp_comm hint
    rw [hnI, map_zero] at hh
    exact hgi.ne' (by simpa [g, map_smul, smul_eq_mul] using hh)
  refine ⟨φ, v, φ.contDiff, φ.hasCompactSupport, (fun h => (show (0 : Point D) ≠ 0 from (hρU (hφball h)).1) rfl),
    fun y => by rw [abs_of_nonneg φ.nonneg]; exact φ.le_one, fun i => hu _, ?_⟩
  rw [hpair, hP]
  exact smul_ne_zero (pow_ne_zero _ (by norm_num)) hneI

private theorem integrable_without_kink (h2 : RegPowerSobolev.Stmt) (h3 : RegSobolevSum.Stmt)
    {ι : Type} [Countable ι] {L : ℝ} {c : ℕ → ℝ} {a : ι → Point D} {b : ι → ℕ → ℝ}
    {F₀ F : Point D → V} {B : ι → ℝ × Point D → V} (hD : 1 ≤ D)
    (h : ConeSeries L c a b F₀ B F) (hF : Differentiable ℝ F) :
    ∃ G, WeakDeriv (D + 1) F G ∧ Integrable G volume := by
  obtain ⟨C, _, hS⟩ := noKink_sobolev h2 h3 D L hD (D + 1) 0 1 le_rfl le_rfl (by norm_num)
    (by push_cast; linarith)
  obtain ⟨G, hG, _⟩ := hS ι V c a b F₀ B F h hF
  obtain ⟨hweak, hnorm⟩ := hG (D + 1) le_rfl
  have hnorm' : eLpNorm (G (D + 1)) 1 volume < ⊤ := by
    simpa only [ENNReal.ofReal_one] using hnorm.trans_lt ENNReal.ofReal_lt_top
  exact ⟨G (D + 1), hweak,
    memLp_one_iff_integrable.mp hnorm'⟩

private theorem kink_pairing {ι : Type} [Countable ι] {L : ℝ} {c : ℕ → ℝ} {a : ι → Point D}
    {b : ι → ℕ → ℝ} {F₀ F : Point D → V} {B : ι → ℝ × Point D → V} (hD : 2 ≤ D)
    (h : ConeSeries L c a b F₀ B F) (x₀ : Point D) (hx : ¬ DifferentiableAt ℝ F x₀)
    (r : ℝ) (hr : 0 < r) (N : ℝ) :
    ∃ (φ : Point D → ℝ) (v : Fin (D + 1) → Point D),
      ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ ball x₀ r ∧ (∀ x, |φ x| ≤ 1) ∧
      (∀ i, ‖v i‖ ≤ 1) ∧ N < ‖pairing F v φ‖ := by
  by_contra! hbound
  obtain ⟨T, M, hLip, hhom, hnon, hT, herr⟩ := smooth_series_tangent (by omega) h x₀ hx
  obtain ⟨φ, v, hφ, hφc, hφ₀, hφb, hv, hφp⟩ := nonzero_annular_pairing hD hT hhom hnon
  have hTc : Continuous T := by
    apply (LipschitzWith.of_dist_le' (f := T) (K := M) fun x y => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm]
    apply le_of_tendsto ((SpacesSharp.tendsto_blowup hhom herr x).sub
      (SpacesSharp.tendsto_blowup hhom herr y)).norm
    exact (show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin).mono fun s hs =>
        SpacesSharp.blowup_lipschitz hLip x₀ hs x y
  obtain ⟨ψ, hψ, hψc, hψb, hψp⟩ := unbounded_tangent_pairing hTc hhom v hφ hφc hφ₀ hφb hφp N
  have hlim := (pairing_limit hLip hhom herr v hψ hψc).norm
  have hle : ‖pairing T v ψ‖ ≤ N := by
    apply le_of_tendsto hlim
    filter_upwards [scaled_small x₀ hψc hr] with s hs
    exact hbound _ v (scaled_smooth x₀ s hψ) hs (fun x => hψb _) hv
  exact hψp.not_ge hle

end BoundaryLayers.SpacesNoKink

namespace BoundaryLayers

open SpacesNoKink in
public theorem RegSpaceMeasure.of_inputs (h2 : RegPowerSobolev.Stmt) (h3 : RegSobolevSum.Stmt) :
    RegSpaceMeasure.Stmt := by
  intro D ι V _ _ _ _ L c a b F₀ B F hD h
  exact ⟨integrable_without_kink h2 h3 (by omega) h, kink_pairing hD h⟩

end BoundaryLayers
