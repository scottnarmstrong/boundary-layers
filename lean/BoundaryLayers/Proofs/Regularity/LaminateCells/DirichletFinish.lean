/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Main.Points
public import BoundaryLayers.Statements.Main.Cones
public import BoundaryLayers.Proofs.Regularity.LaminateCells.FinishCommon
import all BoundaryLayers.Proofs.Regularity.DenseKinks.DirichletCone
import BoundaryLayers.Proofs.Kink.NoDifferentiableRepresentative.Sphere
import BoundaryLayers.Proofs.Found.UnitBallWitnessAndSupportingCaps.Main
import BoundaryLayers.Proofs.Phase.InputNormsAndTestSolvability.InputSolve
import BoundaryLayers.Proofs.Regularity.Theorems
import BoundaryLayers.Proofs.Regularity.BallSlope.Geometry
import BoundaryLayers.Proofs.Dio.SurfaceTails.Main
import all BoundaryLayers.Proofs.Regularity.MainStructure.Structure

/-! The hemisphere expansion from the full Dirichlet pairing formula. -/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace BoundaryLayers.LaminateCells

private theorem dirichlet_vertex_slope (h : ConeFormula.Dirichlet.Stmt)
    {D : ℕ} (hd : 2 ≤ D + 1) {η : ℝ} (hη : |η| < 1) (hη₀ : η ≠ 0)
    (Ω : Domain (D + 1)) (hball : Ω.interior = Metric.ball 0 1)
    {f : ℝ → ℝ} {H : Tensor (D + 1) 1}
    (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f 1)
    (hder : ∀ s, HasDerivAt f (√(1 - η ^ 2) / scalar η s - 1) s)
    (hc : HasCells (laminate (D + 1) hd η) (columns ⟨0, by omega⟩ f) (columns ⟨0, by omega⟩ f) H)
    (hH : Kink.CellProfile (⟨0, by omega⟩ : Fin (D + 1)) f (√(1 - η ^ 2))
      (columns ⟨0, by omega⟩ f) H)
    {gbar v : Field (D + 1) 1}
    (hgbar : DirichletData Ω (laminate (D + 1) hd η) H (columns ⟨0, by omega⟩ f)
      (kinkDirichlet (D + 1) hd) gbar)
    (hv : ContinuousDatum Ω gbar v) :
    let i : Fin (D + 1) := ⟨0, by omega⟩
    v (basis i) 0 = 0 ∧ ∀ w : Point (D + 1), ‖w‖ = 1 → w i = 0 →
      Tendsto (fun r => v (nearPoint (basis i) w r) 0 / r) (𝓝[>] 0)
        (𝓝 ((1 - √(1 - η ^ 2)) / (η * √√(1 - η ^ 2)))) := by
  intro i
  let a := √(1 - η ^ 2)
  let A := laminate (D + 1) hd η
  let χ := columns i f
  let g := Kink.profile i Kink.sine
  let q := Kink.profile i (fun s => -f s)
  let k := axis i
  have hD : 1 ≤ D := by omega
  obtain ⟨he, hs, ha, _, _⟩ := setup (D + 1) hd hη
  have hgs : ContDiff ℝ ∞ Kink.sine :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hgp : Function.Periodic Kink.sine 1 := by
    intro s
    unfold Kink.sine
    rw [mul_add, mul_one, Real.sin_add_two_pi]
  have hqp : Function.Periodic (fun s => -f s) 1 := fun s => congrArg Neg.neg (hp s)
  have hg := profile_torusSmooth i hgs hgp
  have hq := profile_torusSmooth i hf.neg hqp
  obtain ⟨P, hP, hPv, hPcone⟩ := h D 1 (1 - |η|) A χ χ H g q hD he hs hc hg hq
  obtain ⟨φ, ψ, hφ, hψ, E, L, C, hL, hE⟩ := hPcone k (axis_primitive i)
  obtain ⟨vg, hvg⟩ := axis_dirichlet A i hgs hgp
  obtain ⟨vq, hvq⟩ := axis_dirichlet (adjoint A) i hf.neg hqp
  have hLzero (w : Point (D + 1)) : L w = 0 := by
    rw [hL _ _ (direction_axis i ▸ vg) (direction_axis i ▸ vq), direction_axis, layerGreen]
    simp [hvg, hvq, average]
  have hrat := (RegRationalLayer.proof D 1 (1 - |η|) A k hD he hs (axis_primitive i)).1
  obtain ⟨p, _, hup⟩ := hrat g hg
  obtain ⟨p', _, huq⟩ := hrat q hq
  have hφeq : φ = g := (hup _ hφ).trans (hup _ (direction_axis i ▸ axis_layer A i hgs hgp)).symm
  have hψA : LayerLimit A (direction k) q ψ := by
    rw [show A = adjoint A from ha.symm]
    exact hψ
  have hψeq : ψ = q := (huq _ hψA).trans (huq _ (direction_axis i ▸ axis_layer A i hf.neg hqp)).symm
  have hlifts (n : Point (D + 1)) (hn : Diophantine n) :
      ∃ u, DirichletLift A n g u := by
    obtain ⟨u, hu⟩ := (PhaseInputSolve.proof (D + 1) 1 (1 - |η|) hd one_pos he.1 A n hs he hn).1 g hg
    exact ⟨u, hu.2⟩
  obtain ⟨M, _, hM⟩ := dirichlet_pair_bound i hη hf.neg hqp
  have hPzero : P (basis i) = 0 := by
    apply pairing_vertex hD hd hball i hP
    refine ⟨M, fun n hn => ?_⟩
    obtain ⟨u, hu⟩ := hlifts n hn
    rw [hPv n u hn hu]
    exact hM n u hn hu
  obtain ⟨hb, hn⟩ := KinkBallNormal.proof Ω hd hball
  let B := fun x : Point (D + 1) => x i / (1 + (a - 1) * (x i) ^ 2)
  have ha0 : 0 < a := effective_pos hη
  have ha1 : a ≤ 1 := (Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [sq_nonneg η]⟩)
  have hden (x : Point (D + 1)) (hx : x ∈ boundary Ω) : 0 < 1 + (a - 1) * (x i) ^ 2 := by
    have hxu : ‖x‖ = 1 := by simpa only [hb, Metric.mem_sphere, dist_zero_right] using hx
    have hxi := PiLp.norm_apply_le x i
    rw [hxu, Real.norm_eq_abs] at hxi
    have hsq : (x i) ^ 2 ≤ 1 := by
      exact (sq_le_one_iff_abs_le_one _).2 hxi
    nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hsq)]
  have hBc : ContinuousOn B (boundary Ω) := by
    unfold B
    refine (EuclideanSpace.proj i).continuous.continuousOn.div ?_ (fun x hx => (hden x hx).ne')
    fun_prop
  have hRep : EqOn (fun x => v x 0) (fun x => B x * P x) (boundary Ω) := by
    apply on_boundary_of_ae hD ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp_continuousOn hv.1)
      (hBc.mul (hb ▸ hP))
    filter_upwards [hv.2, ae_on_boundary Ω, (DioBoundaryTail.proof hd Ω).2.1] with x hx hxb hdio
    obtain ⟨u, hu⟩ := hlifts (Ω.normal x) hdio.2
    have hval := dirichlet_entry_formula hd hη hf hder hc hH hgbar hxb hdio.2 hu
    change v x 0 = B x * P x
    rw [hx]
    have hPv' := hPv _ u hdio.2 hu
    change P (Ω.normal x) = phasePair q (traceFlux A (Ω.normal x) u) at hPv'
    rw [hval]
    change B (Ω.normal x) * phasePair q (traceFlux A (Ω.normal x) u) = B x * P x
    rw [← hPv', hn x hxb]
  have hx₀ : basis i ∈ boundary Ω := by rw [hb, Metric.mem_sphere, dist_zero_right]; simp [basis]
  refine ⟨by simpa only [hPzero, mul_zero] using hRep hx₀, fun w hw hw₀ => ?_⟩
  have ho : inner ℝ (direction k) w = 0 := by rw [direction_axis, inner_axis, hw₀]
  obtain ⟨hVE, _, hrem⟩ := hE w hw ho
  rw [hφeq, hψeq] at hVE
  obtain ⟨c, _, heH, _⟩ := hc.2.2.2.2.2.2.2.2
  have hEq := DenseKinks.valueEnergy_unique
    (fun v₁ v₂ h₁ h₂ => ((RegSlowSolution.proof (D + 1) 1 c H k w heH
      (axis_primitive i) hw ho).2.2 v₁ v₂ h₁ h₂).1)
    ho hVE (dirichlet_energy hH heH hη hη₀ hf hp hder hw hw₀)
  have hquot := slope_limit (u := fun r => P (nearPoint (basis i) w r)) (a := E w) (C := C)
    (fun r hr hr' => by
      have hh := hrem r hr hr'
      rw [show direction k = basis i from direction_axis i, hPzero, hLzero, zero_add, zero_add] at hh
      exact hh)
  have hnear : Tendsto (nearPoint (basis i) w) (𝓝[>] 0) (𝓝 (basis i)) := by
    simpa [nearPoint] using
      ((BallSlope.nearPoint_deriv (basis i) w).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo 0 (1 / 2 : ℝ) :=
    (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
      (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num)))
  have hmem : ∀ᶠ r : ℝ in 𝓝[>] 0, nearPoint (basis i) w r ∈ boundary Ω := by
    filter_upwards [hsmall] with r hr
    exact near_mem hball hd hw hw₀ (by rw [abs_of_pos hr.1]; linarith [hr.2])
  have hBt := (hBc _ hx₀).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hnear, hmem⟩)
  have hresult : Tendsto (fun r => v (nearPoint (basis i) w r) 0 / r) (𝓝[>] 0)
      (𝓝 (B (basis i) * E w)) := (hBt.mul hquot).congr' (hmem.mono fun r hr => by
    have heq := hRep hr
    dsimp only at heq
    simp only [Function.comp_apply, heq, mul_div_assoc])
  have hB0 : B (basis i) = 1 / a := by
    unfold B
    simp only [show (basis i : Point (D + 1)) i = 1 by simp [basis], one_pow, mul_one]
    congr 1
    ring
  rw [hB0, hEq] at hresult
  have halg : 1 / a * (√a * ((1 - a) / η)) = (1 - a) / (η * √a) := by
    have hsqa := Real.sq_sqrt ha0.le
    have hroot : 0 < √a := Real.sqrt_pos.mpr ha0
    field_simp [ha0.ne', hroot.ne', hη₀]
    linear_combination (1 - a) * hsqa
  exact halg ▸ hresult

end BoundaryLayers.LaminateCells

namespace BoundaryLayers

open LaminateCells

public theorem Laminate.Dirichlet.of_inputs (h : ConeFormula.Dirichlet.Stmt) :
    Laminate.Dirichlet.Stmt := by
  intro d hd η hη₀ hη
  obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by omega⟩
  obtain ⟨he, hs, _, hg, _⟩ := setup (D + 1) hd hη
  obtain ⟨f, H, hf, hp, hder, hc, hH⟩ := cells hd hη
  refine ⟨UnitBallDomain.proof _ hd, ⟨_, he⟩, hs, hg, _, _, H, hc, fun Ω hball => ?_⟩
  obtain ⟨gbar, v, hgbar, hv⟩ := dirichlet_data hd Ω hη hc
  obtain ⟨hzv, hsl⟩ := LaminateCells.dirichlet_vertex_slope h hd hη
    (abs_pos.mp hη₀) Ω hball hf hp hder hc hH hgbar hv
  obtain ⟨L, C, hLC⟩ := dirichlet_cone_entries (by omega) hd Ω hball hη
    (abs_pos.mp hη₀) hf hp hder hc hH hgbar hv
  let F := fun (x : Point (D + 1)) (_ : Fin 1) =>
    v x 0 - (1 - √(1 - η ^ 2)) / (η * √√(1 - η ^ 2)) * axisDistance hd x
  have hF : ∀ j, ContinuousOn (fun x => F x j) (boundary Ω ∩ {x | 1 / 2 ≤ axisDistance hd x}) := by
    intro j
    have hh : Continuous (axisDistance hd : Point (D + 1) → ℝ) := by unfold axisDistance; fun_prop
    exact (((EuclideanSpace.proj (0 : Fin 1)).continuous.comp_continuousOn hv.1).sub
      (hh.const_mul _).continuousOn).mono inter_subset_left
  refine ⟨gbar, v, hgbar, hv, ?_⟩
  have hlocal : ∀ x ∈ boundary Ω, 0 < x ⟨0, by omega⟩ → axisDistance hd x ≤ 1 / 2 →
      ∀ j, |F x j| ≤ C * axisDistance hd x ^ 2 := by
    intro x hx hx₀ hr' j
    obtain ⟨hr₀, _, hz, hpolar⟩ := hemisphere_polar hd hball hx hx₀
    rcases hr₀.eq_or_lt with hz' | hr
    · have hxx := hz hz'.symm
      dsimp only [F]
      rw [← hz', hxx, hzv]
      simp
    · obtain ⟨w, hw, hw₀, _, hxw⟩ := hpolar hr
      have hL : L w 0 = 0 := LaminateCells.slope_unique v 0 ⟨0, by omega⟩ hzv
        (fun s hs hs' => hLC w s _ (LaminateCells.near_mem hball hd hw hw₀
          (by rw [abs_of_pos hs]; linarith)) hw hw₀ hs hs' rfl) (hsl w hw hw₀)
      have h := hLC w (axisDistance hd x) x hx hw hw₀ hr hr' hxw
      simpa only [F, hzv, hL, sub_zero, zero_add, mul_comm (axisDistance hd x)] using h
  obtain ⟨B, hB⟩ := LaminateCells.compact_patch hd hball F hF hlocal
  exact ⟨B, fun x hx hx₀ => hB x hx hx₀ 0⟩

end BoundaryLayers
