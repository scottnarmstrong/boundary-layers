/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Charts.Main
public import BoundaryLayers.Proofs.Regularity.LocalForm.Geometry
public import BoundaryLayers.Proofs.Regularity.Series.CapInverse
public import BoundaryLayers.Defs.Main.Cones
import all BoundaryLayers.Proofs.Regularity.LocalForm.Geometry

/-! The boundary in normal coordinates. -/

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace BoundaryLayers.ConeHead

variable {D : ℕ} {Ω : Domain (D + 1)} {ν : Point (D + 1)}
  {e : Point D →ₗᵢ[ℝ] Point (D + 1)} {x₀ : Point (D + 1)}

/-- The local inverse of the normal in cap coordinates. -/
public theorem exists_normal_chart (hD : 1 ≤ D) (hx₀ : x₀ ∈ boundary Ω)
    (hn₀ : Ω.normal x₀ = ν) (hν : ‖ν‖ = 1) (he : ∀ y, ⟪ν, e y⟫ = 0) :
    ∃ (U : Set (Point D)) (ψ : Point D → Point (D + 1)), BoundaryChart Ω U ψ ∧
      0 ∈ U ∧ ψ 0 = x₀ ∧ ∀ y ∈ U, Ω.normal (ψ y) = capPoint ν e y := by
  obtain ⟨V, φ, hφ, a, ha, rfl⟩ := (RegCharts.proof D Ω hD).1 x₀ hx₀
  let n := Ω.normal ∘ φ
  have hna : n a = ν := hn₀
  obtain ⟨hns, _, hnu, hni⟩ := LocalForm.chartNormal_facts hφ
  let P := e.toContinuousLinearMap.adjoint
  let F := P ∘ n
  have hPν : P ν = 0 := norm_eq_zero.mp (le_antisymm
    ((Series.adjoint_norm_le_dist he ν).trans_eq (by simp)) (norm_nonneg _))
  have hFa : F a = 0 := by change P (n a) = 0; rw [hna, hPν]
  have hnAt (x : Point D) (hx : x ∈ V) : ContDiffAt ℝ ∞ n x :=
    (hns x hx).contDiffAt (hφ.isOpen.mem_nhds hx)
  have hnDer (x : Point D) (hx : x ∈ V) := (hnAt x hx).differentiableAt (by simp)
  have htangent (x : Point D) (hx : x ∈ V) (v : Point D) : ⟪n x, fderiv ℝ n x v⟫ = 0 := by
    have hsq : (fun z => ‖n z‖ ^ 2) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [hφ.isOpen.mem_nhds hx] with z hz
      simp [n, hnu z hz]
    have h := ((hnDer x hx).hasFDerivAt.norm_sq.congr_of_eventuallyEq hsq.symm).unique
      (hasFDerivAt_const (1 : ℝ) x)
    simpa [innerSL_apply_apply] using DFunLike.congr_fun h v
  let T (x : Point D) := P.comp (fderiv ℝ n x)
  have hTinj (x : Point D) (hx : x ∈ V) (hpos : 0 < ⟪ν, n x⟫) : Function.Injective (T x) := by
    apply (T x).toLinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro v hv
    change P (fderiv ℝ n x v) = 0 at hv
    have h := Series.cap_coordinates (e := e) hν he (fderiv ℝ n x v)
    rw [← show P = e.toContinuousLinearMap.adjoint from rfl, hv, map_zero, add_zero] at h
    have hz := htangent x hx v
    rw [← h, real_inner_smul_right] at hz
    have hpos' : 0 < ⟪n x, ν⟫ := by rwa [real_inner_comm]
    rw [(mul_eq_zero.mp hz).resolve_right hpos'.ne', zero_smul] at h
    exact hni x hx (h.symm.trans (map_zero _).symm)
  let Tinv (x : Point D) (hx : x ∈ V) (hp : 0 < ⟪ν, n x⟫) : Point D ≃L[ℝ] Point D :=
    (LinearEquiv.ofBijective (T x).toLinearMap
      ⟨hTinj x hx hp, ((T x).toLinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp
        (hTinj x hx hp)⟩).toContinuousLinearEquiv
  have hFAt (x : Point D) (hx : x ∈ V) : ContDiffAt ℝ ∞ F x :=
    P.contDiff.contDiffAt.comp x (hnAt x hx)
  have hFDer (x : Point D) (hx : x ∈ V) (hp : 0 < ⟪ν, n x⟫) :
      HasFDerivAt F (Tinv x hx hp : Point D →L[ℝ] Point D) x :=
    P.hasFDerivAt.comp x (hnDer x hx).hasFDerivAt
  have hpa : 0 < ⟪ν, n a⟫ := by simp [hna, hν]
  have hFs := hFAt a ha
  have hFd := hFDer a ha hpa
  let q := hFs.toOpenPartialHomeomorph F hFd (by simp)
  have haSrc : a ∈ q.source := hFs.mem_toOpenPartialHomeomorph_source hFd (by simp)
  have h0Tar : (0 : Point D) ∈ q.target := hFa ▸ q.map_source haSrc
  have hqa : q.symm 0 = a := by
    rw [← hFa]
    exact q.left_inv haSrc
  have hqs : ContDiffAt ℝ ∞ q.symm 0 := by
    rw [← hFa]
    exact hFs.to_localInverse hFd (by simp)
  have htarget : q.target ∈ 𝓝 (0 : Point D) := q.open_target.mem_nhds h0Tar
  have hsmall : ∀ᶠ y in 𝓝 (0 : Point D), q.symm y ∈ V ∧ 0 < ⟪ν, n (q.symm y)⟫ := by
    have hq := hqs.continuousAt
    have hmem : ∀ᶠ z in 𝓝 a, z ∈ V ∧ 0 < ⟪ν, n z⟫ := by
      refine Filter.Eventually.and (hφ.isOpen.mem_nhds ha) ?_
      have hh : ContinuousAt (fun z => ⟪ν, n z⟫) a :=
        continuousAt_const.inner (hnAt a ha).continuousAt
      exact hh.eventually (lt_mem_nhds hpa)
    rw [← hqa] at hmem
    exact hq.eventually hmem
  obtain ⟨W, hW, hWo, h0W⟩ := mem_nhds_iff.mp (inter_mem htarget hsmall)
  have hWS : W ⊆ q.target := fun y hy => (hW hy).1
  have hWV : MapsTo q.symm W V := fun y hy => (hW hy).2.1
  have hqW : ContDiffOn ℝ ∞ q.symm W := by
    intro y hy
    exact (q.contDiffAt_symm (hWS hy) (hFDer _ (hWV hy) (hW hy).2.2)
      (hFAt _ (hWV hy))).contDiffWithinAt
  refine ⟨W, φ ∘ q.symm, ?_, h0W, by simp [hqa], ?_⟩
  · refine ⟨hWo, hφ.smooth.comp hqW hWV, fun _ hy => hφ.mapsTo _ (hWV hy),
      fun _ hy _ hz h => q.symm.injOn (hWS hy) (hWS hz) (hφ.injOn (hWV hy) (hWV hz) h), ?_⟩
    intro y hy
    have hy' := hWo.mem_nhds hy
    have hdq := ((hqW y hy).contDiffAt hy').differentiableAt (by simp)
    have hdf := ((hφ.smooth _ (hWV hy)).contDiffAt
      (hφ.isOpen.mem_nhds (hWV hy))).differentiableAt (by simp)
    rw [fderiv_comp y hdf hdq]
    apply (hφ.immersion _ (hWV hy)).comp
    have hdn := ((hns _ (hWV hy)).contDiffAt
      (hφ.isOpen.mem_nhds (hWV hy))).differentiableAt (by simp)
    have hdf' : DifferentiableAt ℝ F (q.symm y) := P.differentiableAt.comp _ hdn
    have hEq : F ∘ q.symm =ᶠ[𝓝 y] id :=
      Filter.mem_of_superset hy' fun z hz => q.right_inv (hWS hz)
    have hder := (hdf'.hasFDerivAt.comp y hdq.hasFDerivAt).congr_of_eventuallyEq hEq.symm
    have hid := hder.unique (hasFDerivAt_id y)
    intro b c h
    have hb := DFunLike.congr_fun hid b
    have hc := DFunLike.congr_fun hid c
    exact hb.symm.trans ((congrArg (fderiv ℝ F (q.symm y)) h).trans hc)
  · intro y hy
    have hcoord : P (n (q.symm y)) = y := q.right_inv (hWS hy)
    have hcap := Series.capPoint_adjoint hν he (hnu _ (hWV hy)) (hW hy).2.2
    change capPoint ν e (P (n (q.symm y))) = n (q.symm y) at hcap
    rw [hcoord] at hcap
    exact hcap.symm

private theorem ray_coefficient_unique {G F : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : G → F} {θ : G} {P : F} {δ C : ℝ} (hθ : ‖θ‖ = 1) (hδ : 0 < δ)
    (h : ∀ r, 0 < r → r < δ → ‖f (r • θ) - f 0 - r • P‖ ≤ C * r ^ 2)
    (hf : DifferentiableAt ℝ f 0) : fderiv ℝ f 0 θ = P := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  have hlo := (Asymptotics.isLittleO_iff.mp hf.hasFDerivAt.isLittleO) (half_pos hε)
  have hc : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r < δ ∧ r < ε / (2 * (|C| + 1)) := by
    refine Filter.Eventually.and self_mem_nhdsWithin (Eventually.and ?_ ?_)
    · exact mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)
    · exact mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
  have hscale : Tendsto (fun r : ℝ => r • θ) (𝓝[>] 0) (𝓝 0) := by
    have hs : ContinuousAt (fun r : ℝ => r • θ) 0 :=
      (continuous_id.smul continuous_const).continuousAt
    simpa using (hs.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun r : ℝ => r • θ) (𝓝[>] 0) (𝓝 ((0 : ℝ) • θ)))
  obtain ⟨r, ⟨hr, hrδ, hre⟩, hrem⟩ := (hc.and (hscale.eventually hlo)).exists
  have hrem' : ‖f (r • θ) - f 0 - r • fderiv ℝ f 0 θ‖ ≤ ε / 2 * r := by
    simpa [norm_smul, Real.norm_of_nonneg hr.le, hθ] using hrem
  have hsum := norm_sub_le (f (r • θ) - f 0 - r • P)
    (f (r • θ) - f 0 - r • fderiv ℝ f 0 θ)
  rw [show f (r • θ) - f 0 - r • P - (f (r • θ) - f 0 - r • fderiv ℝ f 0 θ) =
    r • (fderiv ℝ f 0 θ - P) by rw [smul_sub]; abel] at hsum
  rw [norm_smul, Real.norm_of_nonneg hr.le] at hsum
  have hCa : C * r ≤ ε / 2 := by
    have ht := (lt_div_iff₀ (show 0 < 2 * (|C| + 1) by positivity)).mp hre
    have hCr := mul_le_mul_of_nonneg_right (le_abs_self C) hr.le
    linarith
  have hCr := mul_le_mul_of_nonneg_left hCa hr.le
  have hbound := hsum.trans (add_le_add (h r hr hrδ) hrem')
  simp only [zero_add]
  apply le_of_mul_le_mul_left _ hr
  nlinarith only [hCr, hbound]

variable {ι : Type} [Fintype ι]

/-- An expansion in a normal chart characterizes boundary differentiability. -/
public theorem differentiable_iff_linear {U : Set (Point D)} {ψ : Point D → Point (D + 1)}
    {v : Point (D + 1) → Vec ι} {E : Point (D + 1) → Vec ι}
    {L : Point (D + 1) →L[ℝ] Vec ι} {C δ : ℝ} (hD : 1 ≤ D)
    (hν : ‖ν‖ = 1) (he : ∀ y, ⟪ν, e y⟫ = 0)
    (hψ : BoundaryChart Ω U ψ) (h0 : 0 ∈ U) (hδ : 0 < δ)
    (h : ∀ θ r, ‖θ‖ = 1 → 0 < r → r < δ →
      ‖v (ψ (r • θ)) - v (ψ 0) - r • (L (e θ) + E (e θ))‖ ≤ C * r ^ 2) :
    DifferentiableWithinAt ℝ v (boundary Ω) (ψ 0) ↔
      ∃ M : Point (D + 1) →L[ℝ] Vec ι, ∀ w, ‖w‖ = 1 → ⟪ν, w⟫ = 0 → E w = M w := by
  rw [← (RegCharts.proof D Ω hD).2.1 (Vec ι) U ψ v hψ 0 h0]
  constructor
  · intro hf
    refine ⟨(fderiv ℝ (v ∘ ψ) 0).comp e.toContinuousLinearMap.adjoint - L, ?_⟩
    intro w hw hperp
    let θ := e.toContinuousLinearMap.adjoint w
    have hθe : e θ = w := by
      simpa only [hperp, zero_smul, zero_add] using Series.cap_coordinates (e := e) hν he w
    have hθ : ‖θ‖ = 1 := by rw [← e.norm_map θ, hθe, hw]
    have hh := ray_coefficient_unique (f := v ∘ ψ) hθ hδ (fun r => h θ r hθ) hf
    change fderiv ℝ (v ∘ ψ) 0 θ = L (e θ) + E (e θ) at hh
    change E w = fderiv ℝ (v ∘ ψ) 0 θ - L w
    rw [hθe] at hh
    rw [hh, add_sub_cancel_left]
  · rintro ⟨M, hM⟩
    let T := (L + M).comp e.toContinuousLinearMap
    refine (hasFDerivAt_iff_isLittleO.mpr (Asymptotics.isLittleO_iff.mpr
      (fun ε hε => ?_)) : HasFDerivAt (v ∘ ψ) T 0).differentiableAt
    have hδ' : 0 < min δ (ε / (|C| + 1)) := lt_min hδ (by positivity)
    filter_upwards [Metric.ball_mem_nhds (0 : Point D) hδ'] with y hy
    simp only [Metric.mem_ball, dist_zero_right, lt_min_iff] at hy
    by_cases hy0 : y = 0
    · simp [hy0]
    let r := ‖y‖
    let θ := r⁻¹ • y
    have hr : 0 < r := norm_pos_iff.mpr hy0
    have hθ : ‖θ‖ = 1 := by simp [θ, norm_smul, r, hy0]
    have hyθ : r • θ = y := by simp [θ, smul_smul, hr.ne']
    have hlin := hM (e θ) (by simpa using hθ) (he θ)
    have hb := h θ r hθ hr hy.1
    rw [hyθ, hlin, ← add_apply] at hb
    change ‖v (ψ y) - v (ψ 0) - r • T θ‖ ≤ C * r ^ 2 at hb
    rw [← map_smul, hyθ] at hb
    have hC : C * r ≤ ε := by
      have hh := (lt_div_iff₀ (show 0 < |C| + 1 by positivity)).mp hy.2
      linarith [mul_le_mul_of_nonneg_right (le_abs_self C) hr.le]
    simpa only [sub_zero, Function.comp_apply] using
      hb.trans (by nlinarith only [mul_le_mul_of_nonneg_right hC hr.le])

/-- A local normal-chart estimate with bounded coefficients gives the cone expansion. -/
public theorem coneExpansion_of_chart {k : Fin (D + 1) → ℤ}
    {U : Set (Point D)} {ψ : Point D → Point (D + 1)}
    {v : Point (D + 1) → Vec ι} {E : Point (D + 1) → Vec ι}
    {L : Point (D + 1) →L[ℝ] Vec ι} {C B M δ : ℝ} (hD : 1 ≤ D)
    (hν : ‖direction k‖ = 1) (he : ∀ y, ⟪direction k, e y⟫ = 0)
    (hψ : BoundaryChart Ω U ψ) (h0 : 0 ∈ U) (hx : ψ 0 = x₀)
    (hn : ∀ y ∈ U, Ω.normal (ψ y) = capPoint (direction k) e y)
    (hδ : 0 < δ) (hUδ : Metric.ball 0 δ ⊆ U)
    (hv : ∀ x ∈ boundary Ω, ‖v x‖ ≤ B)
    (hE : ∀ w, ‖w‖ = 1 → ⟪direction k, w⟫ = 0 → ‖E w‖ ≤ M)
    (h : ∀ θ r, ‖θ‖ = 1 → 0 < r → r < δ →
      ‖v (ψ (r • θ)) - v (ψ 0) - r • (L (e θ) + E (e θ))‖ ≤ C * r ^ 2) :
    ConeExpansion Ω v k x₀ E := by
  have hx₀ : x₀ ∈ boundary Ω := hx ▸ hψ.mapsTo _ h0
  have hB := (norm_nonneg _).trans (hv x₀ hx₀)
  have hinj : InjOn Ω.normal (boundary Ω) := by
    obtain ⟨c, hc, hb⟩ := LocalForm.normal_dist_lower Ω
    intro a ha b hb' hn'
    have hle := hb a ha b hb'
    rw [hn', sub_self, norm_zero] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hc)
      (norm_nonneg _)))
  refine ⟨⟨L, max C ((2 * B + ‖L‖ + max 0 M) / δ ^ 2), ?_⟩, ?_⟩
  · intro w r x hx' hw hp hr hr' hnx
    by_cases hrd : r < δ
    · let θ := e.toContinuousLinearMap.adjoint w
      have hθe : e θ = w := by
        simpa only [hp, zero_smul, zero_add] using Series.cap_coordinates (e := e) hν he w
      have hθ : ‖θ‖ = 1 := by rw [← e.norm_map θ, hθe, hw]
      have hz : r • θ ∈ U := hUδ (by
        simpa [norm_smul, Real.norm_of_nonneg hr.le, hθ] using hrd)
      have heq : x = ψ (r • θ) := by
        apply hinj hx' (hψ.mapsTo _ hz)
        rw [hnx, hn _ hz, capPoint, nearPoint, map_smul, hθe, norm_smul,
          Real.norm_of_nonneg hr.le, hθ, mul_one]
      rw [heq, ← hx, ← hθe]
      exact (h θ r hθ hr hrd).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg r))
    · have hrB : ‖r • (L w + E w)‖ ≤ ‖L‖ + max 0 M := by
        have hLw : ‖L w‖ ≤ ‖L‖ := by simpa [hw] using L.le_opNorm w
        have ha := (norm_add_le (L w) (E w)).trans
          (add_le_add hLw ((hE w hw hp).trans (le_max_right 0 M)))
        rw [norm_smul, Real.norm_of_nonneg hr.le]
        exact (mul_le_mul_of_nonneg_left ha hr.le).trans
          (mul_le_of_le_one_left (by positivity) (by linarith))
      have hbig : 2 * B + ‖L‖ + max 0 M ≤
          ((2 * B + ‖L‖ + max 0 M) / δ ^ 2) * r ^ 2 := by
        calc
          _ = ((2 * B + ‖L‖ + max 0 M) / δ ^ 2) * δ ^ 2 := by
            rw [div_mul_cancel₀ _ (pow_ne_zero _ hδ.ne')]
          _ ≤ _ := by gcongr; exact le_of_not_gt hrd
      have hbound := (norm_sub_le (v x - v x₀) (r • (L w + E w))).trans
        (add_le_add ((norm_sub_le (v x) (v x₀)).trans (add_le_add (hv x hx') (hv x₀ hx₀))) hrB)
      exact (hbound.trans (by linarith)).trans
        (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg r))
  · rw [← hx]
    exact differentiable_iff_linear hD hν he hψ h0 hδ h

end BoundaryLayers.ConeHead
