/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.LaminateWeak.ChartModel
import all BoundaryLayers.Proofs.Regularity.LaminateWeak.ChartModel
import all BoundaryLayers.Proofs.Regularity.LaminateWeak.SeriesGradient
import all BoundaryLayers.Proofs.Regularity.LaminateWeak.LocalProfiles
import all BoundaryLayers.Proofs.Regularity.MainStructure.Main
import all BoundaryLayers.Proofs.Regularity.DenseKinks.NeumannWeak
import all BoundaryLayers.Proofs.Regularity.Cone.Derivatives
import BoundaryLayers.Proofs.Regularity.Points.Data
import BoundaryLayers.Proofs.Regularity.Theorems
import BoundaryLayers.Proofs.Kink.NoDifferentiableRepresentative.Sphere
import BoundaryLayers.Proofs.Regularity.ConeHead.NormalChart
import BoundaryLayers.Proofs.Regularity.LaminateCells.Pole
import BoundaryLayers.Proofs.Regularity.KernelExpansion.ConeTerm

/-! The entrywise derivative estimate near the first coordinate vector. -/

open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace

noncomputable section

namespace BoundaryLayers.LaminateWeak

variable {D : ℕ}

def entryModel (hd : 2 ≤ D + 1) (q : ℝ) (x : Point (D + 1))
    (l k : Fin (D + 1)) : ℝ :=
  if l = 0 ∧ k ≠ 0 then -q * (x ⟨1, by omega⟩ * x k / axisDistance hd x) else 0

private theorem cap_model {e : Point D →ₗᵢ[ℝ] Point (D + 1)} (hd : 2 ≤ D + 1)
    (he : ∀ y, ⟪basis (0 : Fin (D + 1)), e y⟫ = 0) (q : ℝ) (x : Point (D + 1))
    (l k : Fin (D + 1)) :
    chartModel hd e q (KernelExpansion.tang e x) (l, k, 0) = entryModel hd q x l k := by
  have heq : e (KernelExpansion.tang e x) = x - x 0 • basis 0 := by
    have h := Series.cap_coordinates (e := e) (by simp [basis]) he x
    rw [LaminateCells.inner_axis] at h
    exact eq_sub_of_add_eq (by simpa [add_comm, KernelExpansion.tang] using h)
  have hr : ‖KernelExpansion.tang e x‖ = axisDistance hd x := by
    rw [← e.norm_map, heq]
    rfl
  have hj : (⟨1, by omega⟩ : Fin (D + 1)) ≠ 0 :=
    Fin.ne_of_val_ne (by change 1 ≠ 0; decide)
  change (if l = 0 ∧ k ≠ 0 then _ else _) = _
  rw [entryModel, hr, heq]
  split_ifs with h
  · simp [basis, hj, h.2]
  · rfl

private theorem cap_chart_radius {e : Point D →ₗᵢ[ℝ] Point (D + 1)}
    (hd : 2 ≤ D + 1) (he : ∀ y, ⟪basis (0 : Fin (D + 1)), e y⟫ = 0)
    (x : Point (D + 1)) : ‖KernelExpansion.tang e x‖ = axisDistance hd x := by
  have h := Series.cap_coordinates (e := e) (by simp [basis]) he x
  rw [LaminateCells.inner_axis] at h
  rw [← e.norm_map]
  unfold axisDistance
  congr 1
  exact eq_sub_of_add_eq (by simpa [add_comm, KernelExpansion.tang] using h)

theorem near_pole_rotation (hD : 1 ≤ D) (hd : 2 ≤ D + 1) {Ω : Domain (D + 1)}
    (hball : Ω.interior = Metric.ball 0 1)
    {ell : ℝ} {A : Coeff (D + 1) 1} {χ χstar H g gbar v}
    (he : Elliptic ell A) (hs : SmoothCoefficients A) (hg : SmoothDatum g)
    (hc : HasCells A χ χstar H) (hdata : NeumannData Ω A H χstar g gbar)
    (hv : ContinuousDatum Ω gbar v) {q C : ℝ}
    (hentries : ∀ x ∈ boundary Ω, 0 < x 0 → ∀ l k,
      |v x (l, k, 0) - entryModel hd q x l k| ≤ C * axisDistance hd x ^ 2) :
    ∃ δ > 0, ∃ M ≥ (0 : ℝ), ∀ x ∈ boundary Ω, Diophantine (Ω.normal x) →
      0 < x 0 → axisDistance hd x < δ → ∀ l k,
      |deriv (fun t => v (DenseKinks.sphereFlow l k t x) (l, k, 0)) 0 -
        deriv (fun t => entryModel hd q (DenseKinks.sphereFlow l k t x) l k) 0| ≤
          M * axisDistance hd x := by
  obtain ⟨hb, hn⟩ := KinkBallNormal.proof Ω hd hball
  obtain ⟨CK, E, K₀, B, K, hE, hK, ha⟩ :=
    PointExpansion.neumann_series hD one_pos he hs hc hdata
  have hV : ContinuousDatum Ω gbar (fun x => kernelMean K g (Ω.normal x) x) :=
    ⟨kernel_continuous hD RegLocalForm.proof RegCharts.proof hE hK hg, ha.symm⟩
  have hvK := (RegCharts.proof D Ω hD).2.2 _ gbar v _ hv hV
  let p : Point (D + 1) := basis 0
  let k₀ := LaminateCells.axis (0 : Fin (D + 1))
  have hk₀ := LaminateCells.axis_primitive (0 : Fin (D + 1))
  have hpk : direction k₀ = p := LaminateCells.direction_axis _
  have hp : ‖p‖ = 1 := by simp [p, basis]
  have hpb : p ∈ boundary Ω := by rw [hb, Metric.mem_sphere, dist_zero_right, hp]
  let e := E k₀
  have hep : ∀ y, ⟪p, e y⟫ = 0 := fun y => hpk ▸ hE k₀ y
  obtain ⟨W, ψ, hW, h0, hψ0, hN⟩ :=
    ConeHead.exists_normal_chart hD hpb (hn p hpb) hp hep
  let U := W ∩ Metric.ball 0 1
  have hu : BoundaryChart Ω U ψ :=
    ⟨hW.isOpen.inter Metric.isOpen_ball, hW.smooth.mono inter_subset_left,
      fun y hy => hW.mapsTo y hy.1, hW.injOn.mono inter_subset_left,
      fun y hy => hW.immersion y hy.1⟩
  have h0u : (0 : Point D) ∈ U := ⟨h0, Metric.mem_ball_self zero_lt_one⟩
  have hψ (y : Point D) (hy : y ∈ U) : ψ y = capPoint p e y :=
    (hn _ (hu.mapsTo y hy)).symm.trans (hN y hy.1)
  obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.mp (hu.isOpen.mem_nhds h0u)
  let φ : ContDiffBump (0 : Point D) :=
    ⟨R / 4, R / 2, by positivity, by linarith⟩
  have hφu : tsupport (φ : Point D → ℝ) ⊆ U := by
    rw [φ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by dsimp [φ]; linarith)).trans hRU
  obtain ⟨T, a, L, c, b, F₀, P, hb₀, haU, haPole, hF⟩ :=
    weighted_local_form D Ω U ψ φ hu φ.contDiff φ.hasCompactSupport hφu hE hK hg
  have h0φ : (0 : Point D) ∈ tsupport (φ : Point D → ℝ) := by
    rw [φ.tsupport_eq]
    exact Metric.mem_closedBall_self φ.rOut_pos.le
  obtain ⟨i₀, hik, hi₀⟩ := haPole 0 h0φ k₀ hk₀ (by rw [hψ0, hn _ hpb, hpk])
  have hiN : ‖lattice i₀.1.1‖ = 1 := by
    rw [hik, LaminateCells.lattice_axis]
    exact hp
  have hsep (i : T) : ‖direction i₀.1.1 - direction i.1.1‖ ≤ 2 * ‖a i₀ - a i‖ := by
    rw [hik, hpk, hi₀, ← (haU i).2, hn _ (hu.mapsTo _ (haU i).1), hψ _ (haU i).1,
      norm_sub_rev p, zero_sub, norm_neg]
    exact Series.dist_capPoint_le hp
      (show ‖a i‖ < 1 by simpa [Metric.mem_ball, dist_zero_right] using (haU i).1.2).le
  have hweight := cap_height_weight hb₀ i₀ hiN hsep
  obtain ⟨bP, P₀, hP₀, hmodel⟩ := chartModel_cone hd e q
  let F (y : Point D) := φ y • kernelMean K g (Ω.normal (ψ y)) (ψ y)
  have hFval (y : Point D) (hy : ‖y‖ < R / 4) :
      F y = v (ψ y) := by
    have hyu := hRU (show y ∈ Metric.ball 0 R by
      rw [Metric.mem_ball, dist_zero_right]
      linarith)
    dsimp only [F]
    rw [φ.one_of_mem_closedBall (by simpa [φ, Metric.mem_closedBall, dist_zero_right] using hy.le),
      one_smul, hvK (hu.mapsTo y hyu)]
  have hchartpos : ∀ᶠ y in 𝓝 (0 : Point D), 0 < ψ y 0 := by
    have hψc := ((hu.smooth 0 h0u).contDiffAt (hu.isOpen.mem_nhds h0u)).continuousAt
    apply ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (D + 1))).continuous.continuousAt.comp hψc).eventually
    rw [Function.comp_apply, hψ0]
    exact lt_mem_nhds (by simp [p, basis])
  have hcoords (y : Point D) (hy : y ∈ U) :
      KernelExpansion.tang e (ψ y) = y := by
    rw [hψ y hy, capPoint]
    change e.toContinuousLinearMap.adjoint (_ + _) = _
    rw [map_add, map_smul, show e.toContinuousLinearMap.adjoint p = 0 from
      norm_eq_zero.mp (by simpa [sub_self] using Series.adjoint_norm_le_dist hep p),
      smul_zero, zero_add]
    exact DFunLike.congr_fun e.adjoint_comp_self y
  have hFzero : F 0 = 0 := by
    rw [hFval 0 (by simpa using (show 0 < R / 4 by positivity)), hψ0]
    ext ⟨l, k, α⟩
    obtain rfl : α = 0 := Subsingleton.elim _ _
    have hr : axisDistance hd p = 0 := by simp [axisDistance, p, basis]
    have H := hentries p hpb (by simp [p, basis]) l k
    have hm : entryModel hd q p l k = 0 := by simp [entryModel, hr]
    simpa only [hm, sub_zero, hr, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, abs_nonpos_iff,
      PiLp.zero_apply] using H
  let m : ℝ := Real.sqrt (Fintype.card (NeumannIndex (D + 1) 1)) * |C|
  have hq : ∀ᶠ y in 𝓝 (a i₀),
      ‖F y - cone (a i₀) P₀ y - F (a i₀)‖ ≤ m * ‖y - a i₀‖ ^ 2 := by
    rw [hi₀]
    filter_upwards [hmodel, hchartpos, Metric.ball_mem_nhds 0 (show 0 < R / 4 by positivity)]
      with y hym hypos hy
    have hyr : ‖y‖ < R / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hy
    have hyu := hRU (show y ∈ Metric.ball 0 R by
      rw [Metric.mem_ball, dist_zero_right]
      linarith)
    rw [hym, hFzero, sub_zero, sub_zero, hFval y hyr]
    have hr : axisDistance hd (ψ y) = ‖y‖ := by rw [← cap_chart_radius hd hep, hcoords _ hyu]
    have hentry (l k : Fin (D + 1)) :
        |v (ψ y) (l, k, 0) - chartModel hd e q y (l, k, 0)| ≤ |C| * ‖y‖ ^ 2 := by
      rw [← hcoords y hyu, cap_model hd hep]
      rw [hcoords y hyu]
      exact (hentries _ (hu.mapsTo y hyu) hypos l k).trans (by
        rw [hr]
        gcongr
        exact le_abs_self _)
    apply (sq_le_sq₀ (norm_nonneg _) (by dsimp [m]; positivity)).mp
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    calc
      _ ≤ ∑ _ : NeumannIndex (D + 1) 1, (|C| * ‖y‖ ^ 2) ^ 2 := by
        apply Finset.sum_le_sum
        rintro ⟨l, k, α⟩ _
        obtain rfl : α = 0 := Subsingleton.elim _ _
        simpa only [PiLp.sub_apply, sq_abs] using
          pow_le_pow_left₀ (abs_nonneg _) (hentry l k) 2
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; ring
  obtain ⟨M, hM, hgrad⟩ := model_remainder_gradient hD hF i₀ hP₀ hweight hq
  obtain ⟨δ₀, hδ₀, hδmodel⟩ := Metric.mem_nhds_iff.mp hmodel
  let δ := min δ₀ (R / 4)
  have hδ : 0 < δ := lt_min hδ₀ (by positivity)
  refine ⟨δ, hδ, 2 * M, by positivity, fun x hx hDio hx₀ hxδ l k => ?_⟩
  let y := KernelExpansion.tang e x
  have hyδ : ‖y‖ < δ := (cap_chart_radius hd hep x).trans_lt hxδ
  have hyR := hyδ.trans_le (min_le_right δ₀ (R / 4))
  have hyu : y ∈ U := hRU (by rw [Metric.mem_ball, dist_zero_right]; linarith)
  have hxy : ψ y = x := by
    rw [hψ y hyu]
    exact Series.capPoint_adjoint hp hep (by simpa [hb, Metric.mem_sphere, dist_zero_right] using hx)
      (by simpa [p, LaminateCells.inner_axis] using hx₀)
  have hnot : ¬ RationalNormal Ω x := DenseKinks.diophantine_not_rational hDio
  have hyne (i : T) : y ≠ a i := by
    intro hi
    apply hnot
    exact ⟨i.1.1, i.1.2, by rw [← hxy, hi, (haU i).2]⟩
  have hny : y ≠ 0 := hi₀ ▸ hyne i₀
  obtain ⟨hFd, hbd⟩ := hgrad y hyne
  have hPd : DifferentiableAt ℝ (cone 0 P₀) y :=
    ((Cone.cone_smooth 0 hP₀).contDiffAt (isOpen_compl_singleton.mem_nhds hny)).differentiableAt (by simp)
  let z (t : ℝ) := DenseKinks.sphereFlow l k t x
  let w (t : ℝ) := KernelExpansion.tang e (z t)
  have hw0 : w 0 = y := by simp [w, z, y, DenseKinks.sphereFlow_zero]
  have hzder : HasDerivAt z (tangent x l k) 0 := by
    simpa only [DenseKinks.sphereFlow_zero] using DenseKinks.sphereFlow_hasDerivAt l k 0 x
  let u := KernelExpansion.tang e (tangent x l k)
  have hwder : HasDerivAt w u 0 :=
    (KernelExpansion.tang e).hasFDerivAt.comp_hasDerivAt 0 hzder
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ‖w t‖ < δ ∧ 0 < z t 0 := by
    have hwδ : ‖w 0‖ < δ := hw0.symm ▸ hyδ
    refine (hwder.continuousAt.norm.eventually (gt_mem_nhds hwδ)).and ?_
    apply ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (D + 1))).continuous.continuousAt.comp
      hzder.continuousAt).eventually
    simpa [z, DenseKinks.sphereFlow_zero] using (lt_mem_nhds hx₀ : Ioi 0 ∈ 𝓝 (x 0))
  have hfv : (fun t => F (w t)) =ᶠ[𝓝 0] (fun t => v (z t)) := by
    filter_upwards [hnear] with t ht
    have htR := ht.1.trans_le (min_le_right δ₀ (R / 4))
    have htu : w t ∈ U := hRU (by rw [Metric.mem_ball, dist_zero_right]; linarith)
    have hzB : z t ∈ boundary Ω := (DenseKinks.sphereFlow_boundary hd hball l k t).2 hx
    rw [hFval _ htR, hψ _ htu, show capPoint p e (w t) = z t from
      Series.capPoint_adjoint hp hep (by simpa [hb, Metric.mem_sphere, dist_zero_right] using hzB)
        (by simpa [p, LaminateCells.inner_axis] using ht.2)]
  have hfp : (fun t => cone 0 P₀ (w t) (l, k, 0)) =ᶠ[𝓝 0] (fun t => entryModel hd q (z t) l k) := by
    filter_upwards [hnear] with t ht
    rw [hδmodel (show w t ∈ Metric.ball 0 δ₀ by
      simpa [Metric.mem_ball, dist_zero_right] using ht.1.trans_le (min_le_left δ₀ (R / 4)))]
    exact cap_model hd hep q (z t) l k
  have hvder := ((EuclideanSpace.proj (𝕜 := ℝ) (l, k, (0 : Fin 1))).hasFDerivAt.comp y hFd.hasFDerivAt)
    |>.comp_hasDerivAt_of_eq 0 hwder hw0.symm
  have hpder := ((EuclideanSpace.proj (𝕜 := ℝ) (l, k, (0 : Fin 1))).hasFDerivAt.comp y hPd.hasFDerivAt)
    |>.comp_hasDerivAt_of_eq 0 hwder hw0.symm
  have hvcomp : (fun t => v (z t) (l, k, 0)) =ᶠ[𝓝 0] (fun t => F (w t) (l, k, 0)) :=
    hfv.symm.fun_comp fun v => v (l, k, 0)
  rw [(hvder.congr_of_eventuallyEq hvcomp).deriv,
    (hpder.congr_of_eventuallyEq hfp.symm).deriv]
  let G := fderiv ℝ F y - fderiv ℝ (cone 0 P₀) y
  have hG : ‖G‖ ≤ M * ‖y‖ := by simpa [G, hi₀] using hbd
  have hnorm : ‖x‖ = 1 := by simpa [hb, Metric.mem_sphere, dist_zero_right] using hx
  have hT : ‖tangent x l k‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs, show ‖basis l‖ = 1 by simp [basis],
      show ‖basis k‖ = 1 by simp [basis], mul_one]
    have h₁ := PiLp.norm_apply_le x l
    have h₂ := PiLp.norm_apply_le x k
    simp only [hnorm, Real.norm_eq_abs] at h₁ h₂
    linarith
  have hu₂ : ‖u‖ ≤ 2 :=
    (((KernelExpansion.tang e).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (KernelExpansion.norm_tang e))).trans hT
  change |G u (l, k, 0)| ≤ _
  calc
    _ ≤ ‖G u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (G u) (l, k, 0)
    _ ≤ ‖G‖ * ‖u‖ := G.le_opNorm _
    _ ≤ (M * ‖y‖) * 2 := mul_le_mul hG hu₂ (norm_nonneg _) (by positivity)
    _ = _ := by rw [show ‖y‖ = axisDistance hd x from cap_chart_radius hd hep x]; ring

end BoundaryLayers.LaminateWeak
