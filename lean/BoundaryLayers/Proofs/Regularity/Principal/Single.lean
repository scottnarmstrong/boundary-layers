/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Principal
import all BoundaryLayers.Proofs.Regularity.Principal.Mass
import all BoundaryLayers.Proofs.Regularity.Principal.Flux
import all BoundaryLayers.Proofs.Regularity.Principal.Decomposition
import all BoundaryLayers.Proofs.Regularity.Principal.Local
import all BoundaryLayers.Proofs.Regularity.Principal.Polar
import all BoundaryLayers.Proofs.Regularity.SpacesNoKink.Weak
import all BoundaryLayers.Proofs.Regularity.SpacesNoKink.Tangent
import all BoundaryLayers.Proofs.Regularity.Cone.Derivatives
import BoundaryLayers.Proofs.Regularity.ConeSpaces.Assembly

/-! The critical derivative of one cone. -/

open MeasureTheory Set Filter Metric Topology
open scoped ContDiff

namespace BoundaryLayers.Principal

variable {D : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private noncomputable def revTensor (j : ℕ) :
    (Point D [×j]→L[ℝ] V) ≃ₗᵢ[ℝ] (Point D [×j]→L[ℝ] V) :=
  ContinuousMultilinearMap.domDomCongrₗᵢ ℝ (Point D) V Fin.revPerm

private theorem rev_tail {j : ℕ} (v : Fin (j + 1) → Point D) :
    (v ∘ Fin.rev) 0 = v (Fin.last j) ∧ Fin.tail (v ∘ Fin.rev) = Fin.init v ∘ Fin.rev := by
  constructor
  · simp
  · funext i
    simp [Fin.init, Fin.tail, Fin.rev_succ]

omit [CompleteSpace V] in
private theorem signed_pairing_one_more {f : Point D → V} (j : ℕ)
    (hint : ∀ m ≤ j, Integrable (iteratedFDeriv ℝ m f) volume)
    (hstep : ∀ m < j, ∀ (φ : Point D → ℝ) (v : Point D), ContDiff ℝ ∞ φ →
      HasCompactSupport φ →
      ∫ x, fderiv ℝ φ x v • iteratedFDeriv ℝ m f x =
        -∫ x, φ x • fderiv ℝ (iteratedFDeriv ℝ m f) x v)
    (φ : Point D → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (v : Fin (j + 1) → Point D) :
    (-1 : ℝ) ^ (j + 1) • (∫ x, iteratedFDeriv ℝ (j + 1) φ x v • f x) =
      -(∫ x, fderiv ℝ φ x (v (Fin.last j)) • iteratedFDeriv ℝ j f x (Fin.init v ∘ Fin.rev)) := by
  let w := v (Fin.last j)
  let ψ : Point D → ℝ := fun x => fderiv ℝ φ x w
  have hψ : ContDiff ℝ ∞ ψ := (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  have he (x) : iteratedFDeriv ℝ (j + 1) φ x v = iteratedFDeriv ℝ j ψ x (Fin.init v) := by
    rw [iteratedFDeriv_succ_apply_right]
    exact (iteratedFDeriv_clm_apply_const_apply
      (hφ.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)) (by simp)).symm
  simp_rw [he]
  rw [SpacesNoKink.pairing_of_steps f j hint hstep ψ hψ (hc.fderiv_apply ℝ w), ← mul_smul,
    ← pow_add, show j + 1 + j = 2 * j + 1 by omega, pow_succ, pow_mul]
  norm_num [ψ, w]

private noncomputable def massOperator (H : Point D → V) (x : Point D) : Point D →L[ℝ] V :=
  (fderiv ℝ radialBump x).smulRight (H x)

private theorem mass_operator_bound (D : ℕ) (hD : 1 ≤ D) :
    ∃ C > 0, ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (H : Point D → V) (_hH : ContinuousOn H ({(0 : Point D)}ᶜ : Set (Point D)))
      (N : ℝ), 0 ≤ N →
      (∀ x ≠ 0, ‖H x‖ ≤ N * ‖x‖ ^ (-((D - 1 : ℕ) : ℝ))) →
      Integrable (massOperator H) volume ∧ ‖∫ x, massOperator H x‖ ≤ C * N := by
  let κ := radialBump (D := D)
  have hκ := radialBump_smooth (D := D)
  have hc := (radialBump_compact (D := D)).fderiv ℝ
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous (hκ.continuous_fderiv (by simp))
  let K := SpacesNoKink.nearKernel (0 : Point D) (D - 1) 1
  have hK := SpacesNoKink.nearKernel_integrable hD (by omega : D - 1 < D) (0 : Point D) one_pos
  let I := ∫ x, K x
  have hI : 0 ≤ I := integral_nonneg (SpacesNoKink.nearKernel_nonneg _ _ _)
  let C := 1 + (1 + |M|) * I
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro V _ _ _ H _hH N hN hb
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  let q := massOperator H
  have hm : AEStronglyMeasurable q volume := by
    apply measurable_off_point 0
    exact (isBoundedBilinearMap_smulRight : IsBoundedBilinearMap ℝ
      (fun p : (Point D →L[ℝ] ℝ) × V => p.1.smulRight p.2)).continuous.comp_continuousOn
      ((hκ.continuous_fderiv (by simp)).continuousOn.prodMk _hH)
  have hb' : ∀ᵐ x ∂volume, ‖q x‖ ≤ (1 + |M|) * N * K x := by
    filter_upwards [Measure.ae_ne volume (0 : Point D)] with x hx
    by_cases hx' : x ∈ closedBall (0 : Point D) 1
    · rw [show q x = (fderiv ℝ κ x).smulRight (H x) from rfl,
        ContinuousLinearMap.norm_smulRight_apply]
      change _ ≤ (1 + |M|) * N * (closedBall 0 1).indicator (fun x : Point D => ‖x - 0‖ ^ (-((D - 1 : ℕ) : ℝ))) x
      rw [indicator_of_mem hx', sub_zero, mul_assoc]
      exact mul_le_mul ((hM x).trans (by linarith [le_abs_self M])) (hb x hx) (norm_nonneg _) (by positivity)
    · have ho : IsOpen {x : Point D | (1 : ℝ) < ‖x‖} := isOpen_lt continuous_const continuous_norm
      have hx'' : (1 : ℝ) < ‖x‖ := by simpa [mem_closedBall_zero_iff] using hx'
      have he : κ =ᶠ[𝓝 x] 0 := by
        filter_upwards [ho.mem_nhds hx''] with y hy
        exact SpacesNoKink.cutoff_zero (by
          have hy' : (1 : ℝ) < ‖y‖ := hy
          linarith)
      have hd : fderiv ℝ κ x = 0 := by rw [he.fderiv_eq]; simp
      rw [show q x = (fderiv ℝ κ x).smulRight (H x) from rfl,
        ContinuousLinearMap.norm_smulRight_apply, hd]
      simp [K, SpacesNoKink.nearKernel, indicator_of_notMem hx']
  have hqi := (hK.const_mul ((1 + |M|) * N)).mono' hm hb'
  refine ⟨hqi, ?_⟩
  calc
    _ ≤ ∫ x, ‖q x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, (1 + |M|) * N * K x := integral_mono_ae hqi.norm (hK.const_mul _) hb'
    _ = ((1 + |M|) * I) * N := by rw [integral_const_mul]; ring
    _ ≤ C * N := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hN

omit [CompleteSpace V] in
private theorem trace_dilation {T : Point D → V} (hT : ContDiffOn ℝ ∞ T {0}ᶜ)
    (hHom : ∀ r > (0 : ℝ), ∀ x, T (r • x) = r • T x)
    (j : ℕ) (r : ℝ) (hr : 0 < r) (x : Point D) (hx : x ≠ 0) :
    iteratedFDeriv ℝ j T (r • x) = r ^ (1 - (j : ℤ)) • iteratedFDeriv ℝ j T x := by
  have he : (fun y => T (r • y)) = fun y => r • T y := funext (hHom r hr)
  have hs := hT.contDiffAt (isOpen_compl_singleton.mem_nhds hx)
  ext v
  have hh := SpacesNoKink.affine_derivative_eval T j 0 x r hr.ne' v
  simp only [zero_add] at hh
  rw [he, iteratedFDeriv_const_smul_apply' (hs.of_le (by simp)), smul_apply] at hh
  change (iteratedFDeriv ℝ j T (r • x)) v = r ^ (1 - (j : ℤ)) • (iteratedFDeriv ℝ j T x) v
  calc
    _ = (r ^ j)⁻¹ • (r ^ j • (iteratedFDeriv ℝ j T (r • x)) v) := by
      rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), one_smul]
    _ = _ := by
      rw [← hh, smul_smul, zpow_sub₀ hr.ne', zpow_one, zpow_natCast, div_eq_mul_inv, mul_comm r]

private theorem real_power_D {r : ℝ} (_hr : 0 < r) : (r ^ D)⁻¹ = r ^ (1 - ((D + 1 : ℕ) : ℤ)) := by
  have he : (1 : ℤ) - ((D + 1 : ℕ) : ℤ) = -(D : ℤ) := by push_cast; ring
  rw [he, zpow_neg, zpow_natCast]

omit [NormedSpace ℝ V] [CompleteSpace V] in
private theorem norm_bound_insert {H : Point D → V} {N : ℝ}
    (h : ∀ x ≠ 0, ‖H x‖ ≤ N * ‖x‖ ^ (1 - (D : ℤ))) (hD : 1 ≤ D) :
    ∀ x ≠ 0, ‖H x‖ ≤ N * ‖x‖ ^ (-((D - 1 : ℕ) : ℝ)) := by
  intro x hx
  have hne : (1 : ℤ) - D = -((D - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub hD, Nat.cast_one]
    ring
  have hh := h x hx
  rw [hne, ← Real.rpow_intCast] at hh
  push_cast at hh
  exact hh

private theorem shift_power {r : ℝ} (hr : 0 < r) (hD : 2 ≤ D) :
    r⁻¹ * r ^ (2 - (D : ℤ)) = r ^ (-((D - 1 : ℕ) : ℝ)) := by
  rw [← zpow_neg_one, ← zpow_add₀ hr.ne', ← Real.rpow_intCast]
  congr 1
  rw [Nat.cast_sub (by omega : 1 ≤ D)]
  push_cast
  ring

omit [CompleteSpace V] in
private theorem derivative_rd {T : Point D → V} (hT : ContDiffOn ℝ ∞ T {0}ᶜ) (j : ℕ) :
    ContDiffOn ℝ ∞ (iteratedFDeriv ℝ j T) {0}ᶜ := by
  intro x hx
  exact (((hT.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).iteratedFDeriv_right
    (by simp : (∞ : ℕ∞ω) + j ≤ ∞))).contDiffWithinAt

private theorem signed_pairing_cone (hD : 1 ≤ D) (a : Point D) {b : ℕ → ℝ}
    {B : ℝ × Point D → V} (hB : ConeProfile b B)
    (φ : Point D → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (v : Fin (D + 1) → Point D) :
    (-1 : ℝ) ^ (D + 1) • (∫ x, iteratedFDeriv ℝ (D + 1) φ x v • cone a B x) =
      -(∫ x, fderiv ℝ φ x (v (Fin.last D)) • iteratedFDeriv ℝ D (cone a B) x (Fin.init v ∘ Fin.rev)) :=
  signed_pairing_one_more (f := cone a B) D
    (fun m hm => SpacesNoKink.cone_integrable hD a hB m hm)
    (fun m hm ψ u hψ hψc => (RegConeWeak.proof D m hD (by omega) V a b B hB).2 ψ u hψ hψc)
    φ hφ hc v

omit [CompleteSpace V] in
private theorem cut_kernel_integrable [Nontrivial (Point D)] {Θ : Point D → V}
    (hΘ : ContinuousOn Θ (sphere 0 1)) {S : ℝ} (hS : 0 ≤ S)
    (hbd : ∀ u, ‖u‖ = 1 → ‖Θ u‖ ≤ S) {a : Point D} {ε : ℝ} (hε : 0 < ε)
    {φ : Point D → ℝ} (hφ : Integrable φ volume) :
    IntegrableOn (fun x => φ x • criticalKernel a Θ x) {x | ε < ‖x - a‖} volume := by
  let E := {x : Point D | ε < ‖x - a‖}
  have hm : MeasurableSet E := (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).measurableSet
  exact hφ.integrableOn.smul_bdd (S * (ε ^ D)⁻¹) (kernel_measurable a hΘ).restrict (by
    filter_upwards [ae_restrict_mem hm] with x hx
    have hx' : ε < ‖x - a‖ := hx
    have hxa : x ≠ a := fun e => by simp [e, not_lt_of_ge hε.le] at hx'
    exact (kernel_norm a hbd hxa).trans (mul_le_mul_of_nonneg_left
      (inv_anti₀ (pow_pos hε _) (pow_le_pow_left₀ hε.le hx'.le _)) hS))

/-- The pointwise kernel control used to sum the one-cone formulas. -/
structure CriticalPiece (N : ℝ) (a : Point D) (f : Point D → V)
    (G : Point D → Point D [×(D + 1)]→L[ℝ] V)
    (w : Point D [×(D + 1)]→L[ℝ] V) (Θ : Point D → Point D [×(D + 1)]→L[ℝ] V) : Prop where
  measurable : AEStronglyMeasurable G volume
  regular : ∀ᵐ x ∂volume, ‖G x‖ ≤ N * ‖x - a‖ ^ (-((D - 1 : ℕ) : ℝ))
  mass : ‖w‖ ≤ N
  angular : ∀ u, ‖u‖ = 1 → ‖Θ u‖ ≤ N
  smooth : ContinuousOn Θ (sphere 0 1)
  mean : ∫ σ : sphere (0 : Point D) 1, Θ σ ∂(volume : Measure (Point D)).toSphere = 0
  pairing : ∀ (φ : Point D → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ v : Fin (D + 1) → Point D,
    ∃ p : V, Tendsto (fun ε : ℝ => ∫ x in {x | ε < ‖x - a‖}, φ x • (criticalKernel a Θ x) v)
        (𝓝[>] 0) (𝓝 p) ∧
      (-1 : ℝ) ^ (D + 1) • (∫ x, iteratedFDeriv ℝ (D + 1) φ x v • f x) =
        (∫ x, φ x • G x v) + φ a • w v + p

private theorem smooth_test_lipschitz {φ : Point D → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y, ‖φ x - φ y‖ ≤ M * ‖x - y‖ := by
  obtain ⟨M, hM⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hφ.continuous_fderiv (by simp))
  refine ⟨max M 0, le_max_right _ _, fun x y => ?_⟩
  exact Convex.norm_image_sub_le_of_norm_fderiv_le
    (s := univ) (fun z _ => hφ.differentiable (by simp) z)
    (fun z _ => (hM z).trans (le_max_left _ _)) convex_univ (mem_univ _) (mem_univ _)

omit [CompleteSpace V] in
private theorem trace_kernel {T : Point D → V} (hT : ContDiffOn ℝ ∞ T {0}ᶜ)
    (hHom : ∀ r > (0 : ℝ), ∀ x, T (r • x) = r • T x)
    (v : Point D) {x : Point D} (hx : x ≠ 0) :
    fderiv ℝ (iteratedFDeriv ℝ D T) x v =
      criticalKernel 0 (fun y => fderiv ℝ (iteratedFDeriv ℝ D T) y v) x := by
  let r := ‖x‖
  let u := r⁻¹ • x
  have hr : 0 < r := norm_pos_iff.mpr hx
  have hu : u ≠ 0 := smul_ne_zero (inv_ne_zero hr.ne') hx
  have he : r • u = x := by dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have h := trace_dilation hT hHom (D + 1) r hr u hu
  rw [he] at h
  ext w
  have hv := congrArg (fun A : Point D [×(D + 1)]→L[ℝ] V => A (Fin.cons v w)) h
  rw [smul_apply, iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left,
    Fin.cons_zero, Fin.tail_cons, ← real_power_D hr] at hv
  simpa only [criticalKernel, sub_zero, smul_apply, r, u] using hv

omit [CompleteSpace V] in
private theorem local_remainder_bounds [Nontrivial (Point D)] {f T : Point D → V}
    (hD : 2 ≤ D) (hf : ContDiffOn ℝ ∞ f {0}ᶜ) (hT : ContDiffOn ℝ ∞ T {0}ᶜ)
    {N : ℝ} (hN : 0 ≤ N)
    (hb : ∀ j, j = D ∨ j = D + 1 → ∀ x ≠ 0,
      ‖iteratedFDeriv ℝ j f x - iteratedFDeriv ℝ j T x‖ ≤ N * ‖x‖ ^ (2 - (j : ℤ)))
    (v : Point D) :
    let R x := iteratedFDeriv ℝ D f x - iteratedFDeriv ℝ D T x
    let Q x := iteratedFDeriv ℝ (D + 1) f x - iteratedFDeriv ℝ (D + 1) T x
    (∀ x ≠ 0, fderiv ℝ R x v =
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (D + 1) => Point D) V (Q x) v) ∧
    (∀ x ≠ 0, ‖Q x‖ ≤ N * ‖x‖ ^ (-((D - 1 : ℕ) : ℝ))) ∧
    LocallyIntegrable R volume ∧ LocallyIntegrable (fun x => fderiv ℝ R x v) volume ∧
    LocallyIntegrable (fun x => ‖x‖⁻¹ * ‖R x‖) volume := by
  dsimp only
  let R x := iteratedFDeriv ℝ D f x - iteratedFDeriv ℝ D T x
  let Q x := iteratedFDeriv ℝ (D + 1) f x - iteratedFDeriv ℝ (D + 1) T x
  let c := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (D + 1) => Point D) V
  have hR : ContDiffOn ℝ ∞ R {0}ᶜ := (derivative_rd hf D).sub (derivative_rd hT D)
  have hQ : ContDiffOn ℝ ∞ Q {0}ᶜ := (derivative_rd hf (D + 1)).sub (derivative_rd hT (D + 1))
  have hder (x : Point D) (hx : x ≠ 0) : fderiv ℝ R x = c (Q x) := by
    have hdiff (F : Point D → V) (hF : ContDiffOn ℝ ∞ F {0}ᶜ) :
        DifferentiableAt ℝ (iteratedFDeriv ℝ D F) x :=
      ((derivative_rd hF D).contDiffAt (isOpen_compl_singleton.mem_nhds hx)).differentiableAt (by simp)
    rw [show R = iteratedFDeriv ℝ D f - iteratedFDeriv ℝ D T from rfl,
      fderiv_sub (hdiff f hf) (hdiff T hT), fderiv_iteratedFDeriv, fderiv_iteratedFDeriv]
    exact (c.toLinearEquiv.map_sub _ _).symm
  have hpowR : (2 : ℤ) - D = -((D - 2 : ℕ) : ℤ) := by rw [Nat.cast_sub hD, Nat.cast_ofNat]; ring
  have hpowQ : (2 : ℤ) - ((D + 1 : ℕ) : ℤ) = -((D - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ D)]
    push_cast
    ring
  have hQb (x : Point D) (hx : x ≠ 0) : ‖Q x‖ ≤ N * ‖x‖ ^ (-((D - 1 : ℕ) : ℝ)) := by
    have he := hb (D + 1) (Or.inr rfl) x hx
    rw [hpowQ, ← Real.rpow_intCast] at he
    push_cast at he
    exact he
  refine ⟨fun x hx => congrArg (fun m : Point D →L[ℝ] (Point D [×D]→L[ℝ] V) => m v) (hder x hx),
    hQb, ?_, ?_, ?_⟩
  · apply locallyIntegrable_of_kernel (by omega) 0 (by omega : D - 2 < D) hN
      (measurable_off_point 0 hR.continuousOn)
    filter_upwards [Measure.ae_ne volume (0 : Point D)] with x hx
    have he := hb D (Or.inl rfl) x hx
    rw [hpowR, ← Real.rpow_intCast] at he
    push_cast at he
    simpa only [sub_zero] using he
  · apply locallyIntegrable_of_kernel (by omega) 0 (by omega : D - 1 < D)
      (mul_nonneg (norm_nonneg v) hN)
    · exact measurable_off_point 0 ((hR.fderiv_of_isOpen (m := ∞) (isOpen_compl_singleton (x := (0 : Point D))) (by
        simp)).continuousOn.clm_apply
        continuousOn_const)
    · filter_upwards [Measure.ae_ne volume (0 : Point D)] with x hx
      rw [sub_zero, hder x hx]
      calc
        _ ≤ ‖c (Q x)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ _ := by
          rw [c.norm_map, mul_comm _ ‖v‖, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hQb x hx) (norm_nonneg v)
  · apply locallyIntegrable_of_kernel (by omega) 0 (by omega : D - 1 < D) hN
      (continuous_norm.measurable.inv.aestronglyMeasurable.mul (measurable_off_point 0 hR.continuousOn).norm)
    filter_upwards [Measure.ae_ne volume (0 : Point D)] with x hx
    change ‖‖x‖⁻¹ * ‖R x‖‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)), sub_zero]
    calc
      _ ≤ ‖x‖⁻¹ * (N * ‖x‖ ^ (2 - (D : ℤ))) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (norm_nonneg _))
        simpa only [sub_zero] using hb D (Or.inl rfl) x hx
      _ = _ := by rw [mul_left_comm, shift_power (norm_pos_iff.mpr hx) hD]

private theorem one_cone_identity_zero [Nontrivial (Point D)] (hD : 2 ≤ D)
    {b : ℕ → ℝ} {B : ℝ × Point D → V} (hB : ConeProfile b B)
    {N : ℝ} (hN : 0 ≤ N) {T : Point D → V} (hT : ContDiffOn ℝ ∞ T {0}ᶜ)
    (hHom : ∀ r > (0 : ℝ), ∀ x, T (r • x) = r • T x)
    (ht : ∀ x ≠ 0, ‖iteratedFDeriv ℝ D T x‖ ≤ N * ‖x‖ ^ (1 - (D : ℤ)))
    (hΘ : ∀ u, ‖u‖ = 1 → ‖iteratedFDeriv ℝ (D + 1) T u‖ ≤ N)
    (hb : ∀ j, j = D ∨ j = D + 1 → ∀ x ≠ 0,
      ‖iteratedFDeriv ℝ j (cone 0 B) x - iteratedFDeriv ℝ j T x‖ ≤ N * ‖x‖ ^ (2 - (j : ℤ)))
    (hmi : Integrable (massOperator (iteratedFDeriv ℝ D T)) volume)
    {φ : Point D → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (v : Fin (D + 1) → Point D) :
    let G x := revTensor (D + 1) (iteratedFDeriv ℝ (D + 1) (cone 0 B) x - iteratedFDeriv ℝ (D + 1) T x)
    let Θ x := revTensor (D + 1) (iteratedFDeriv ℝ (D + 1) T x)
    let c := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (D + 1) => Point D) V
    let w := revTensor (D + 1) (c.symm (-(∫ x, massOperator (iteratedFDeriv ℝ D T) x)))
    ∃ p : V, Tendsto (fun ε : ℝ => ∫ x in {x | ε < ‖x - 0‖}, φ x • (criticalKernel 0 Θ x) v)
        (𝓝[>] 0) (𝓝 p) ∧
      (-1 : ℝ) ^ (D + 1) • (∫ x, iteratedFDeriv ℝ (D + 1) φ x v • cone 0 B x) =
        (∫ x, φ x • G x v) + φ 0 • w v + p := by
  let f := cone (0 : Point D) B
  let H := iteratedFDeriv ℝ D T
  let R := iteratedFDeriv ℝ D f - H
  let Q := iteratedFDeriv ℝ (D + 1) f - iteratedFDeriv ℝ (D + 1) T
  let c := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (D + 1) => Point D) V
  let v₀ := v (Fin.last D)
  let u := Fin.init v ∘ Fin.rev
  let E : (Point D [×D]→L[ℝ] V) →L[ℝ] V := ContinuousMultilinearMap.apply ℝ _ V u
  let Θ₀ x := fderiv ℝ H x v₀
  have hDT := derivative_rd hT D
  have hF := Cone.cone_smooth 0 hB
  obtain ⟨hrd, _, hRi, hRdi, hRsi⟩ := local_remainder_bounds hD hF hT hN hb v₀
  have hHi : LocallyIntegrable H volume := by
    apply locallyIntegrable_of_kernel (by omega) 0 (by omega : D - 1 < D) hN
      (measurable_off_point 0 hDT.continuousOn)
    filter_upwards [Measure.ae_ne volume (0 : Point D)] with x hx
    simpa only [sub_zero] using norm_bound_insert ht (by omega) x hx
  have hΘs : ContinuousOn Θ₀ (sphere 0 1) := by
    apply (gradient_smooth_off hDT v₀).continuousOn.mono
    intro x hx
    have h : ‖x‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hx
    exact (show x ≠ 0 from (fun he => by have : x = 0 := he; simp [this] at h))
  have hΘb (x : Point D) (hx : ‖x‖ = 1) : ‖Θ₀ x‖ ≤ (N * ‖v₀‖) := by
    calc
      _ ≤ ‖fderiv ℝ H x‖ * ‖v₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right ((norm_fderiv_iteratedFDeriv (𝕜 := ℝ) (n := D) (f := T) (x := x)).trans_le
        (hΘ x hx)) (norm_nonneg _)
  obtain ⟨M, hM, hLip⟩ := smooth_test_lipschitz hφ hc
  obtain ⟨p, hp, _, hP⟩ := homogeneous_parts (by omega) hDT hHi (trace_dilation hT hHom D)
    v₀ hΘs (fun x hx => trace_kernel hT hHom v₀ hx) (mul_nonneg hN (norm_nonneg _)) hΘb hφ hc hM hLip
  have hparts := local_parts_puncture (by omega) 0 v₀ R
    (fun x hx => (((derivative_rd hF D).sub hDT).contDiffAt
      (isOpen_compl_singleton.mem_nhds hx)).differentiableAt (by simp))
    (show LocallyIntegrable R volume from hRi)
    (show LocallyIntegrable (fun x => fderiv ℝ R x v₀) volume from hRdi)
    (by simp only [sub_zero]; exact hRsi) φ hφ hc
  have htail := (rev_tail v).2
  have hhead := (rev_tail v).1
  have hθ (x : Point D) : E (Θ₀ x) = revTensor (D + 1) (iteratedFDeriv ℝ (D + 1) T x) v := by
    change (fderiv ℝ H x v₀) u = iteratedFDeriv ℝ (D + 1) T x (v ∘ Fin.rev)
    rw [iteratedFDeriv_succ_apply_left, hhead, htail]
  have hK (x : Point D) : E (criticalKernel 0 Θ₀ x) =
      criticalKernel 0 (fun x => revTensor (D + 1) (iteratedFDeriv ℝ (D + 1) T x)) x v := by
    change E (_ • Θ₀ _) = _
    rw [map_smul, hθ]
    rfl
  refine ⟨E p, ?_, ?_⟩
  · refine (E.continuous.tendsto p |>.comp hp).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hi := cut_kernel_integrable (a := 0) hΘs (mul_nonneg hN (norm_nonneg _)) hΘb hε
      (hφ.continuous.integrable_of_hasCompactSupport (μ := volume) hc)
    change E (∫ x in {x | ε < ‖x‖}, φ x • criticalKernel 0 Θ₀ x) = _
    simp only [sub_zero] at hi ⊢
    rw [← E.integral_comp_comm hi]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change E (φ x • criticalKernel 0 Θ₀ x) = _
      rw [map_smul, hK]
  · have hφd := show Continuous (fun x => fderiv ℝ φ x v₀) from
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hRφ : Integrable (fun x => fderiv ℝ φ x v₀ • R x) volume :=
        hRi.integrable_smul_left_of_hasCompactSupport hφd (hc.fderiv_apply ℝ v₀)
    have hHφ := hHi.integrable_smul_left_of_hasCompactSupport hφd (hc.fderiv_apply ℝ v₀)
    have hRφ' : Integrable (fun x => φ x • fderiv ℝ R x v₀) volume :=
        hRdi.integrable_smul_left_of_hasCompactSupport hφ.continuous hc
    have hsplit : (∫ x, fderiv ℝ φ x v₀ • iteratedFDeriv ℝ D f x u) =
        E ((∫ x, fderiv ℝ φ x v₀ • R x) + ∫ x, fderiv ℝ φ x v₀ • H x) := by
      rw [← integral_add hRφ hHφ]
      have hi : Integrable (fun x => fderiv ℝ φ x v₀ • R x + fderiv ℝ φ x v₀ • H x) volume := hRφ.add hHφ
      rw [← E.integral_comp_comm hi]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change _ = E (fderiv ℝ φ x v₀ • R x + fderiv ℝ φ x v₀ • H x)
        rw [← smul_add, show R x + H x = iteratedFDeriv ℝ D f x from sub_add_cancel _ _, map_smul]
        rfl
    have hreg : E (∫ x, φ x • fderiv ℝ R x v₀) =
        ∫ x, φ x • revTensor (D + 1) (Q x) v := by
      rw [← E.integral_comp_comm hRφ']
      apply integral_congr_ae
      filter_upwards [Measure.ae_ne volume (0 : Point D)] with x hx
      change E (φ x • fderiv ℝ R x v₀) = φ x • Q x (v ∘ Fin.rev)
      have hx' : fderiv ℝ R x v₀ = c (Q x) v₀ := hrd x hx
      rw [map_smul, hx']
      congr 1
      change c (Q x) v₀ u = Q x (v ∘ Fin.rev)
      have hv : (v ∘ Fin.rev) 0 = v₀ := hhead
      have hu : Fin.tail (v ∘ Fin.rev) = u := htail
      rw [← hv, ← hu]
      change Q x (Fin.cons ((v ∘ Fin.rev) 0) (Fin.tail (v ∘ Fin.rev))) = _
      rw [Fin.cons_self_tail]
    have hmass : E (-(∫ x, fderiv ℝ radialBump x v₀ • H x)) =
      (revTensor (D + 1) (c.symm (-(∫ x, massOperator H x)))) v := by
      change E (-∫ x, fderiv ℝ radialBump x v₀ • H x) =
        (c.symm (-(∫ x, massOperator H x))) (v ∘ Fin.rev)
      change _ = (-(∫ x, massOperator H x)) ((v ∘ Fin.rev) 0) (Fin.tail (v ∘ Fin.rev))
      rw [hhead, htail, neg_apply, ContinuousLinearMap.integral_apply hmi]
      rw [map_neg]
      rfl
    change (-1 : ℝ) ^ (D + 1) • (∫ x, iteratedFDeriv ℝ (D + 1) φ x v • cone 0 B x) =
      (∫ x, φ x • revTensor (D + 1) (Q x) v) +
        φ 0 • revTensor (D + 1) (c.symm (-(∫ x, massOperator H x))) v + E p
    rw [signed_pairing_cone (by omega) 0 hB φ hφ hc v, ← show v₀ = v (Fin.last D) from rfl,
      ← show u = Fin.init v ∘ Fin.rev from rfl, hsplit, ← map_neg, neg_add, hparts, neg_neg, hP,
      map_add, map_add, map_smul, hreg, hmass]
    abel

private theorem trace_mean_zero_tensor [Nontrivial (Point D)] (hD : 1 ≤ D)
    {T : Point D → V} (hT : ContDiffOn ℝ ∞ T {0}ᶜ)
    (hHom : ∀ r > (0 : ℝ), ∀ x, T (r • x) = r • T x) :
    ∫ σ : sphere (0 : Point D) 1, revTensor (D + 1) (iteratedFDeriv ℝ (D + 1) T σ)
        ∂(volume : Measure (Point D)).toSphere = 0 := by
  let S := sphere (0 : Point D) 1
  let Θ x := revTensor (D + 1) (iteratedFDeriv ℝ (D + 1) T x)
  have hS : S ⊆ ({0}ᶜ : Set (Point D)) := fun x hx => by
    have he : ‖x‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using (show x ∈ sphere (0 : Point D) 1 from hx)
    exact (show x ≠ 0 from (fun h => by have : x = 0 := h; simp [this] at he))
  have hΘ : ContinuousOn Θ S := (revTensor (D + 1)).continuous.comp_continuousOn
    ((derivative_rd hT (D + 1)).continuousOn.mono hS)
  have hΘi : Integrable (fun x : S => Θ x) (volume : Measure (Point D)).toSphere := by
    have hc : Continuous (fun x : S => Θ x) := continuousOn_iff_continuous_domRestrict.mp hΘ
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  ext v
  rw [ContinuousMultilinearMap.integral_apply hΘi]
  let H := iteratedFDeriv ℝ D T
  let v₀ := v (Fin.last D)
  let u := Fin.init v ∘ Fin.rev
  let E : (Point D [×D]→L[ℝ] V) →L[ℝ] V := ContinuousMultilinearMap.apply ℝ _ V u
  let A x := fderiv ℝ H x v₀
  have hA : ContinuousOn A S := (gradient_smooth_off (derivative_rd hT D) v₀).continuousOn.mono hS
  have hAi : Integrable (fun x : S => A x) (volume : Measure (Point D)).toSphere :=
    (continuousOn_iff_continuous_domRestrict.mp hA).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hEq (x : Point D) : Θ x v = E (A x) := by
    change iteratedFDeriv ℝ (D + 1) T x (v ∘ Fin.rev) = fderiv ℝ H x v₀ u
    rw [iteratedFDeriv_succ_apply_left, (rev_tail v).1, (rev_tail v).2]
  have hzero := derivative_mean_zero hD (derivative_rd hT D) (trace_dilation hT hHom D)
    v₀ A (fun x hx => trace_kernel hT hHom v₀ hx)
  change (∫ x : S, Θ x v ∂(volume : Measure (Point D)).toSphere) = _
  simp_rw [hEq]
  exact (E.integral_comp_comm hAi).trans (by rw [hzero, map_zero]; rfl)

theorem critical_cone_zero (D : ℕ) (hD : 2 ≤ D) :
    ∃ C > 0, ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (b : ℕ → ℝ) (B : ℝ × Point D → V), ConeProfile b B →
      ∃ G w Θ, CriticalPiece (C * ∑ i ∈ Finset.range (D + 3), b i) 0 (cone 0 B) G w Θ := by
  have : Nonempty (Fin D) := ⟨⟨0, by omega⟩⟩
  obtain ⟨R, hR, hr⟩ := difference_bounds D (by omega)
  obtain ⟨H, hH, ht⟩ := tangent_bounds D (by omega)
  obtain ⟨K, hK, hk⟩ := mass_operator_bound D (by omega)
  let C₁ := R D + R (D + 1) + H D + H (D + 1)
  have hC₁ : 0 < C₁ := by dsimp [C₁]; linarith [hR D, hR (D + 1), hH D, hH (D + 1)]
  let C := (1 + K) * C₁
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro V _ _ _ b B hB
  let S := ∑ i ∈ Finset.range (D + 3), b i
  have hb := Cone.profile_nonneg_of_dim (by omega : 1 ≤ D) hB
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => hb i
  let N := C₁ * S
  have hN : 0 ≤ N := mul_nonneg hC₁.le hS
  have hNC : N ≤ C * S := mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left hC₁.le (by linarith)) hS
  have hselect (j : ℕ) (hj : j ≤ D + 3) :
      (∑ i ∈ Finset.range j, b i) ≤ S :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj) (fun i _ _ => hb i)
  let T := homogeneousPart (0 : Point D) B
  let f := cone (0 : Point D) B
  have hT := homogeneousPart_smooth 0 hB
  have hF := Cone.cone_smooth 0 hB
  have hHom : ∀ r > (0 : ℝ), ∀ x, T (r • x) = r • T x := by
    intro r hr x
    simpa only [zero_add] using homogeneousPart_scale 0 B r hr x
  have htD (x : Point D) (hx : x ≠ 0) : ‖iteratedFDeriv ℝ D T x‖ ≤ N * ‖x‖ ^ (1 - (D : ℤ)) := by
    refine ((ht V 0 b B hB D x hx).trans ?_)
    rw [sub_zero]
    refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ (hselect _ (by omega))
      (Finset.sum_nonneg fun i _ => hb i) hC₁.le) (zpow_nonneg (norm_nonneg _) _)
    dsimp [C₁]
    linarith [hR D, hR (D + 1), hH (D + 1)]
  have htJ (x : Point D) (hx : ‖x‖ = 1) : ‖iteratedFDeriv ℝ (D + 1) T x‖ ≤ N := by
    have hx' : x ≠ 0 := fun he => by simp [he] at hx
    have hd := ht V 0 b B hB (D + 1) x hx'
    rw [sub_zero, hx, one_zpow, mul_one] at hd
    exact hd.trans (mul_le_mul (by dsimp [C₁]; linarith [hR D, hR (D + 1), hH D])
      (hselect _ (by omega)) (Finset.sum_nonneg fun i _ => hb i) hC₁.le)
  have hrD (j) (hj : j = D ∨ j = D + 1) (x : Point D) (hx : x ≠ 0) :
      ‖iteratedFDeriv ℝ j f x - iteratedFDeriv ℝ j T x‖ ≤ N * ‖x‖ ^ (2 - (j : ℤ)) := by
    have hj' : j ≤ D + 1 := hj.elim (fun h => by omega) (fun h => by omega)
    refine (hr V 0 b B hB j x hx).trans ?_
    rw [sub_zero]
    apply mul_le_mul_of_nonneg_right _ (zpow_nonneg (norm_nonneg _) _)
    refine mul_le_mul ?_ (hselect _ (by omega)) (Finset.sum_nonneg fun i _ => hb i) hC₁.le
    rcases hj with he | he <;> rw [he] <;> dsimp [C₁] <;>
      linarith [hR D, hR (D + 1), hH D, hH (D + 1)]
  obtain ⟨hmi, hmass⟩ := hk (Point D [×D]→L[ℝ] V) (iteratedFDeriv ℝ D T)
    (derivative_rd hT D).continuousOn N hN (norm_bound_insert htD (by omega))
  let c := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (D + 1) => Point D) V
  let G x := revTensor (D + 1) (iteratedFDeriv ℝ (D + 1) f x - iteratedFDeriv ℝ (D + 1) T x)
  let w := revTensor (D + 1) (c.symm (-(∫ x, massOperator (iteratedFDeriv ℝ D T) x)))
  let Θ x := revTensor (D + 1) (iteratedFDeriv ℝ (D + 1) T x)
  let J := D + 1
  have hG : ContDiffOn ℝ ∞ G {0}ᶜ :=
    ((revTensor (V := V) J).toContinuousLinearEquiv.contDiff (n := ∞)).contDiffOn.comp
      ((derivative_rd hF J).sub (derivative_rd hT J)) (mapsTo_univ _ _)
  have hΘsm : ContinuousOn Θ (sphere 0 1) := by
    apply ((revTensor J).continuous.comp_continuousOn (derivative_rd hT J).continuousOn).mono
    intro x hx
    have hn : ‖x‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hx
    exact (show x ≠ 0 from (fun he => by have : x = 0 := he; simp [this] at hn))
  refine ⟨G, w, Θ, measurable_off_point 0 hG.continuousOn, ?_, ?_, ?_, hΘsm,
    trace_mean_zero_tensor (by omega) hT hHom, ?_⟩
  · obtain ⟨_, hqb, _⟩ := local_remainder_bounds hD hF hT hN hrD 0
    filter_upwards [Measure.ae_ne volume (0 : Point D)] with x hx
    change ‖revTensor J _‖ ≤ _
    rw [sub_zero, (revTensor J).norm_map]
    exact (hqb x hx).trans (mul_le_mul_of_nonneg_right hNC (Real.rpow_nonneg (norm_nonneg _) _))
  · dsimp only [w]
    rw [(revTensor J).norm_map, c.symm.norm_map]
    change ‖-(∫ x, massOperator (iteratedFDeriv ℝ D T) x)‖ ≤ _
    rw [norm_neg]
    exact hmass.trans (by dsimp [C, N]; nlinarith)
  · intro u hu
    change ‖revTensor J _‖ ≤ _
    rw [(revTensor J).norm_map]
    exact (htJ u hu).trans hNC
  · intro φ hφ hc v
    exact one_cone_identity_zero hD hB hN hT hHom htD htJ hrD hmi hφ hc v

theorem critical_cone (D : ℕ) (hD : 2 ≤ D) :
    ∃ C > 0, ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (a : Point D) (b : ℕ → ℝ) (B : ℝ × Point D → V), ConeProfile b B →
      ∃ G w Θ, CriticalPiece (C * ∑ i ∈ Finset.range (D + 3), b i) a (cone a B) G w Θ := by
  obtain ⟨C, hC, hzero⟩ := critical_cone_zero D hD
  refine ⟨C, hC, ?_⟩
  intro V _ _ _ a b B hB
  obtain ⟨G, w, Θ, hGm, hGb, hw, hΘb, hΘc, hΘz, hpair⟩ := hzero V b B hB
  have hpres := measurePreserving_add_right (volume : Measure (Point D)) (-a)
  have hsub : MeasurePreserving (fun x : Point D => x - a) volume volume := by
    simpa only [sub_eq_add_neg] using hpres
  refine ⟨fun x => G (x - a), w, Θ, hGm.comp_quasiMeasurePreserving hsub.quasiMeasurePreserving,
    (by simpa only [sub_zero] using hsub.quasiMeasurePreserving.ae hGb), hw, hΘb, hΘc, hΘz, ?_⟩
  intro φ hφ hc v
  let ψ x := φ (x + a)
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_id.add contDiff_const)
  have hψc : HasCompactSupport ψ := hc.comp_homeomorph (Homeomorph.addRight a)
  obtain ⟨p, hp, he⟩ := hpair ψ hψ hψc v
  have hcone (x : Point D) : cone a B (x + a) = cone 0 B x := by
    simp only [cone, add_sub_cancel_right, sub_zero]
  have hleft : (∫ x, iteratedFDeriv ℝ (D + 1) φ x v • cone a B x) =
      ∫ x, iteratedFDeriv ℝ (D + 1) ψ x v • cone 0 B x := by
    rw [← integral_add_right_eq_self (fun x => iteratedFDeriv ℝ (D + 1) φ x v • cone a B x) a]
    simp_rw [hcone, ← iteratedFDeriv_comp_add_right]
    rfl
  have hright : (∫ x, φ x • G (x - a) v) = ∫ x, ψ x • G x v := by
    rw [← integral_add_right_eq_self (fun x => φ x • G (x - a) v) a]
    simp only [add_sub_cancel_right, ψ]
  have hcut (ε : ℝ) :
      (∫ x in {x | ε < ‖x - a‖}, φ x • (criticalKernel a Θ x) v) =
      ∫ x in {x | ε < ‖x - 0‖}, ψ x • (criticalKernel 0 Θ x) v := by
    let s := {x : Point D | ε < ‖x - a‖}
    let t := {x : Point D | ε < ‖x - 0‖}
    have hs : MeasurableSet s := measurableSet_lt measurable_const (continuous_id.sub continuous_const).norm.measurable
    have ht : MeasurableSet t := measurableSet_lt measurable_const (continuous_id.sub continuous_const).norm.measurable
    change ∫ x in s, _ = ∫ x in t, _
    rw [← integral_indicator hs, ← integral_indicator ht,
      ← integral_add_right_eq_self (s.indicator (fun x => φ x • (criticalKernel a Θ x) v)) a]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change s.indicator (fun y => φ y • (criticalKernel a Θ y) v) (x + a) = _
      by_cases hx : x ∈ t
      · have hx' : x + a ∈ s := by simpa [s, t] using hx
        rw [indicator_of_mem hx', indicator_of_mem hx]
        simp only [ψ, criticalKernel, add_sub_cancel_right, sub_zero]
      · have hx' : x + a ∉ s := by simpa [s, t] using hx
        rw [indicator_of_notMem hx', indicator_of_notMem hx]
  refine ⟨p, ?_, ?_⟩
  · simpa only [hcut] using hp
  · rw [hleft, hright, he]
    simp only [ψ, zero_add]

end BoundaryLayers.Principal
