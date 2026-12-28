/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Main.Cones
public import BoundaryLayers.Statements.Regularity.Cones
import BoundaryLayers.Proofs.Regularity.ConeHead.DataExpansion
import BoundaryLayers.Proofs.Regularity.ConeHead.DirichletPairing
import BoundaryLayers.Proofs.Regularity.ConeHead.DataKernels
import BoundaryLayers.Proofs.Regularity.ConeHead.Energy
import BoundaryLayers.Proofs.Regularity.SlowSolution.OneMode
import BoundaryLayers.Proofs.Phase.InputNormsAndTestSolvability.InputSolve
import BoundaryLayers.Proofs.Phase.SmoothOutputsAndTangentialSymbols.FaceJet
import BoundaryLayers.Proofs.Cell.CellColumns.CellColumns
import all BoundaryLayers.Proofs.Regularity.KernelDirichlet.Factors
import all BoundaryLayers.Proofs.Lift.EnergyCore.EnergyCore

/-! The angular term of the homogenized Dirichlet datum. -/

open Set MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BoundaryLayers.ConeHead

variable {D m : ℕ} {ell : ℝ} {A : Coeff (D + 1) m}
  {χ χstar : Corrector (D + 1) m} {H : Tensor (D + 1) m}
  {k : PhaseMode (D + 1)}

private theorem test_smooth (hχ : IsCorrector (adjoint A) χstar) (β : Fin m) :
    TorusSmooth (fun y => -∑ l, direction k l • χstar l β y) := by
  refine ⟨(ContDiff.sum fun l _ => ((hχ l β).1.const_smul _)).neg, fun y z => ?_⟩
  simp only [(hχ _ β).2.1 y z]

private theorem inv_smooth (hInv : ∀ n, ‖n‖ = 1 → IsUnit (normalBlock H n).det)
    {e : Point D →ₗᵢ[ℝ] Point (D + 1)} (hν : ‖direction k‖ = 1)
    (he : ∀ y, ⟪direction k, e y⟫ = 0) (i j : Fin m) :
    ContDiffOn ℝ ∞ (fun z => (normalBlock H (capPoint (direction k) e z))⁻¹ i j)
      (Metric.ball 0 1) := by
  let n := capPoint (direction k) e
  have hs := Series.contDiffOn_capPoint (direction k) e
  have hcoord (l : Fin (D + 1)) : ContDiffOn ℝ ∞ (fun z => n z l) (Metric.ball 0 1) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (D + 1) => ℝ) l).contDiff.comp_contDiffOn hs
  refine KernelDirichlet.inverse_entry_smooth (B := normalBlock H ∘ n) (fun a b => ?_)
    (fun z hz => (hInv _ (Series.norm_capPoint hν he (by simpa using (Metric.mem_ball.mp hz).le))).ne_zero) i j
  change ContDiffOn ℝ ∞ (fun z => ∑ l, ∑ l', n z l * H l l' a b * n z l') (Metric.ball 0 1)
  exact ContDiffOn.sum fun l _ => ContDiffOn.sum fun l' _ =>
    ((hcoord l).mul contDiffOn_const).mul (hcoord l')

private theorem pair_slope (hD : 1 ≤ D) (hA : Elliptic ell A) (hs : SmoothCoefficients A)
    (hc : HasCells A χ χstar H) (hk : PrimitiveVector k) {f q φ φ' : Field (D + 1) m}
    (hf : TorusSmooth f) (hq : TorusSmooth q) (hφ : LayerLimit A (direction k) f φ)
    (hφ' : LayerLimit (adjoint A) (direction k) q φ')
    {e : Point D →ₗᵢ[ℝ] Point (D + 1)} (hν : ‖direction k‖ = 1)
    (he : ∀ y, ⟪direction k, e y⟫ = 0) {good : Set (Point D)}
    {v : Point D → LiftFunction (D + 1) m} {δ : ℝ} (hδ : 0 < δ)
    (hv : ∀ z, ‖z‖ < δ → z ∈ good → Diophantine (capPoint (direction k) e z) ∧
      DirichletLift A (capPoint (direction k) e z) f (v z))
    (h1 : RegConeDirichlet.Stmt) :
    ∃ a, ConeSlope good (fun z => phasePair q (traceFlux A (capPoint (direction k) e z) (v z)))
      a (fun θ => valueSeries H k φ φ' (e θ)) := by
  obtain ⟨a, L, C, h⟩ := h1 D m ell A χ χstar H k f q φ φ' hD hA hs hc hk hf hq hφ hφ'
  obtain ⟨c, hcp, hcH, _⟩ := hc.2.2.2.2.2.2.2.2
  have hcont := valueSeries_continuousOn hcp (SlowSolutionProof.tensorMap_accretive hcH) hk hν
    hφ.1.1 hφ'.1.1
  refine ⟨a, L.comp e.toContinuousLinearMap, ?_, min δ (1 / 2), lt_min hδ (by norm_num), C, ?_⟩
  · exact (L.comp e.toContinuousLinearMap).continuous.continuousOn.add
      (hcont.comp e.continuous.continuousOn (fun θ hθ => ⟨by simpa using hθ, he θ⟩))
  · intro θ r hθ hr hr' hgood
    have hnr : ‖r • θ‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr.le, hθ, mul_one]
    have heq : capPoint (direction k) e (r • θ) = nearPoint (direction k) (e θ) r := by
      rw [capPoint, nearPoint, hnr, map_smul]
    obtain ⟨hDio, hLift⟩ := hv (r • θ) (by rw [hnr]; exact (lt_min_iff.mp hr').1) hgood
    rw [heq] at hDio hLift
    dsimp only
    rw [heq]
    simpa only [phasePair, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      valueSeries, sub_sub, smul_eq_mul, Real.norm_eq_abs]
      using h (e θ) r (v (r • θ)) (by simpa using hθ) (he θ) hr (lt_min_iff.mp hr').2.le hDio hLift

private theorem scalar_symmetric (hA : adjoint A = A) (hm : m = 1) (hc : HasCells A χ χstar H) :
    ∀ i j, H i j = H j i := by
  subst m
  have hχeq : χstar = χ := hc.2.2.1 χstar (hA ▸ hc.2.1)
  have h := congrFun hc.2.2.2.2.2.2.2.1 0
  rw [hA, hχeq, ← hc.2.2.2.2.2.2.1] at h
  intro i j
  ext α β
  have hh := congrFun (congrFun (congrFun (congrFun h i) j) α) β
  simpa [adjoint, Subsingleton.elim β α] using hh

end BoundaryLayers.ConeHead

namespace BoundaryLayers

open ConeHead in
public theorem ConeData.Dirichlet.of_inputs (h1 : RegConeDirichlet.Stmt)
    (h3 : RegSlowSolution.Stmt) (h4 : RegRationalLayer.Stmt)
    (h5 : RegKernelExpansion.Stmt) : ConeData.Dirichlet.Stmt := by
  intro D m Ω ell A g χ χstar H gbar v k x₀ hD hA hs hg hc hData hv hk hx₀ hn₀
  let f : Field (D + 1) m := fun y => g (x₀, y)
  let q (β : Fin m) : Field (D + 1) m := fun y => -∑ l, direction k l • χstar l β y
  let ql (l : Fin (D + 1)) (β : Fin m) : Field (D + 1) m := fun y => -χstar l β y
  have hf : TorusSmooth f := ⟨hg.1.comp (contDiff_const.prodMk contDiff_id), hg.2 x₀⟩
  have hq (β : Fin m) : TorusSmooth (q β) := test_smooth hc.2.1 β
  have hql (l : Fin (D + 1)) (β : Fin m) : TorusSmooth (ql l β) := corrector_test_smooth hc.2.1 l β
  have hadj := CellAdjointCoefficients.proof (D + 1) m ell A
  obtain ⟨φ, hφ, _⟩ := (h4 D m ell A k hD hA hs hk).1 f hf
  have hratAdj := (h4 D m ell (adjoint A) k hD (hadj.1 hA) (hadj.2.1 hs) hk).1
  choose φ' hφ' _ using fun β => hratAdj (q β) (hq β)
  choose φl hφl _ using fun l β => hratAdj (ql l β) (hql l β)
  obtain ⟨c, hcp, hcH, hInv⟩ := hc.2.2.2.2.2.2.2.2
  let E₀ (w : Point (D + 1)) := vec fun β => valueSeries H k φ (φ' β) w
  let E (w : Point (D + 1)) := vec ((normalBlock H (direction k))⁻¹.mulVec (E₀ w))
  have hExpand : ConeExpansion Ω v k x₀ E := by
    by_cases hm : 0 < m
    · obtain ⟨_, e, _, _, K, he, hK, hKval⟩ := dirichlet_kernel hD hm hA hs hc
      have hrep := kernel_representation hD he hK hg hv (dirichlet_kernel_ae hD hData hKval)
      have hν := Series.norm_direction hk
      obtain ⟨U, ψ, hψ, h0, hx, hn⟩ := exists_normal_chart hD hx₀ hn₀ hν (he k)
      obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hψ.isOpen 0 h0
      let n := capPoint (direction k) (e k)
      let good := {y | Diophantine (Ω.normal (ψ y))}
      obtain ⟨u, hu⟩ : ∃ u : Point D → LiftFunction (D + 1) m,
          ∀ z, ‖z‖ < δ → z ∈ good → Diophantine (n z) ∧ DirichletLift A (n z) f (u z) := by
        have hs' (z) : ‖z‖ < δ → z ∈ good → ∃ u, Diophantine (n z) ∧ DirichletLift A (n z) f u := by
          intro hz hz'
          have hdz : Diophantine (n z) := by
            change Diophantine (Ω.normal (ψ z)) at hz'
            rw [hn z (hδU (by simpa using hz))] at hz'
            exact hz'
          obtain ⟨u, _, hu⟩ :=
            (PhaseInputSolve.proof (D + 1) m ell (by omega) hm hA.1 A (n z) hs hA hdz).1 f hf
          exact ⟨u, hdz, hu⟩
        classical
        choose u hu using hs'
        exact ⟨fun z => if h : ‖z‖ < δ ∧ z ∈ good then u z h.1 h.2 else 0,
          fun z hz hzg => by simpa [hz, hzg] using hu z hz hzg⟩
      let P (β : Fin m) (z : Point D) := phasePair (q β) (traceFlux A (n z) (u z))
      let P' (l : Fin (D + 1)) (β : Fin m) (z : Point D) := phasePair (ql l β) (traceFlux A (n z) (u z))
      choose a ha using fun β => pair_slope hD hA hs hc hk hf (hq β) hφ (hφ' β) hν (he k) hδ hu h1
      choose a' ha' using fun l β => pair_slope hD hA hs hc hk hf (hql l β)
        hφ (hφl l β) hν (he k) hδ hu h1
      choose M _ hM using finiteCoefficient (hadj.2.1 hs)
      obtain ⟨_, hcell⟩ := KernelDirichlet.cell_factor_bounds (D + 1) m ell M hA.1
      have hcellS (i j : Fin m) := (hcell (adjoint A) χstar (hadj.1 hA) (hadj.2.1 hs) hM hc.2.1 i j).1
      let cell (β : Fin m) (z : Point D) :=
        average fun y => ∑ b, KernelDirichlet.cellFactor (adjoint A) χstar β b (n z, y) * f y b
      let N (i β : Fin m) (z : Point D) := (normalBlock H (n z))⁻¹ i β
      let R := Metric.ball (0 : Point D) 1
      have hR : IsOpen R := Metric.isOpen_ball
      have hR0 : 0 ∈ R := Metric.mem_ball_self one_pos
      have hns := Series.contDiffOn_capPoint (direction k) (e k)
      have hcell' (β : Fin m) : ContDiffOn ℝ ∞ (cell β) R := by
        refine PointExpansion.smooth_phase_average hR
          (F := fun p => ∑ b, KernelDirichlet.cellFactor (adjoint A) χstar β b (n p.1, p.2) * f p.2 b) ?_
        refine ContDiffOn.sum fun b _ => ?_
        exact ((hcellS β b).comp_contDiffOn
          ((hns.comp contDiff_fst.contDiffOn (fun _ hz => hz.1)).prodMk contDiff_snd.contDiffOn)).mul
          (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) b).contDiff.comp (hf.1.comp contDiff_snd)).contDiffOn)
      have hn0 : n 0 = direction k := by simp [n, capPoint]
      let B₀ (β : Fin m) := cell β 0 + a β
      let F (i : Fin m) (z : Point D) := ∑ β, N i β z *
        (cell β z + P β z + ∑ l, (n z l - direction k l) * P' l β z)
      have hF (i : Fin m) : ConeSlope good (F i) (∑ β, N i β 0 * B₀ β)
          (fun θ => E (e k θ) i) := by
        have hlin (l : Fin (D + 1)) : ConeSlope good (fun z => n z l - direction k l) 0 0 := by
          have hl : ContDiffOn ℝ ∞ (fun z => n z l - direction k l) R :=
            ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (D + 1) => ℝ) l).contDiff.comp_contDiffOn hns).sub
              contDiffOn_const
          simpa only [hn0, sub_self] using ConeSlope.smooth (good := good) hR hR0 hl
        have hterm (β : Fin m) : ConeSlope good
            (fun z => cell β z + P β z + ∑ l, (n z l - direction k l) * P' l β z)
            (B₀ β) (fun θ => E₀ (e k θ) β) := by
          have hp (l : Fin (D + 1)) : ConeSlope good
              (fun z => (n z l - direction k l) * P' l β z) 0 0 := by
            change ConeSlope good (fun z => (n z l - direction k l) * P' l β z) 0 (fun _ => 0)
            have hpair : ConeSlope good (P' l β) (a' l β)
                (fun θ => valueSeries H k φ (φl l β) (e k θ)) := ha' l β
            simpa only [ContinuousLinearMap.mul_apply', zero_mul, mul_zero, Pi.zero_apply, add_zero]
              using (hlin l).mul hpair (ContinuousLinearMap.mul ℝ ℝ)
          have hsum := ConeSlope.sum (Finset.univ : Finset (Fin (D + 1))) (fun l _ => hp l)
          have hpre := ((ConeSlope.smooth (good := good) hR hR0 (hcell' β)).add (ha β)).add hsum
          convert hpre using 1
          · funext z
            simp only [Pi.add_apply, Finset.sum_apply]
            rfl
          · simp [B₀]
          · funext θ
            simp only [Pi.add_apply, Pi.zero_apply, Finset.sum_const_zero, add_zero, zero_add]
            rfl
        have hNs (β : Fin m) : ContDiffOn ℝ ∞ (N i β) R := inv_smooth hInv hν (he k) i β
        have hsum := ConeSlope.sum (Finset.univ : Finset (Fin m)) (fun β _ =>
          (ConeSlope.smooth (good := good) hR hR0 (hNs β)).mul (hterm β) (ContinuousLinearMap.mul ℝ ℝ))
        have hn0' (β : Fin m) : N i β 0 = (normalBlock H (direction k))⁻¹ i β := by simp [N, hn0]
        convert hsum using 1
        · funext z
          simp only [F, Finset.sum_apply, ContinuousLinearMap.mul_apply']
        · simp only [ContinuousLinearMap.mul_apply']
        · funext θ
          simp only [E, vec, PiLp.toLp_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
            ContinuousLinearMap.mul_apply', Pi.zero_apply, zero_mul, zero_add, hn0']
      let GF (z : Point D) := kernelMean K g (n z) (ψ 0)
      have hF' (i : Fin m) : ConeSlope good (fun z => GF z i) (∑ β, N i β 0 * B₀ β)
          (fun θ => E (e k θ) i) := by
        obtain ⟨L, hL⟩ := hF i
        refine ⟨L, hL.congr hδ (fun z hz hz' => ?_)⟩
        have hzU := hδU (by simpa using hz)
        obtain ⟨_, V, hV, _, _⟩ := hData.2 (ψ z) (hψ.mapsTo _ hzU)
        rw [hn z hzU] at hV
        obtain ⟨hDio, hLift⟩ := hu z hz hz'
        have hval := dirichlet_pairing (H := H) (by omega : 2 ≤ D + 1)
          hm hA hs hc.2.1 hDio hf hLift hV (i) (fun γ b => (hcellS γ b).continuous)
        have hqlinear (β : Fin m) : phasePair (q β) (traceFlux A (n z) (u z)) =
            ∑ l, direction k l * P' l β z := by
          unfold phasePair
          simp only [q, ql, P', ← Finset.sum_neg_distrib, ← smul_neg,
            sum_inner, real_inner_smul_left, average]
          rw [integral_finsetSum]
          · simp only [integral_const_mul, phasePair, average]
          · intro l _
            apply PointExpansion.phase_integrable
            exact continuous_const.mul ((hql l β).1.continuous.inner
              (PhaseFaceJet.proof A (n z) (u z) hs hLift.1).1.1.continuous)
        change average (fun y => ∑ b, K (n z) y (i, b) * g (ψ 0, y) b) = F i z
        rw [hx]
        simp_rw [hKval _ V hDio hV]
        change average (fun y => ∑ b, dirichletMultiplier A H χstar V (n z) y i b * f y b) = _
        rw [hval]
        refine Finset.sum_congr rfl fun β _ => congrArg (_ * ·) ?_
        rw [show P β z = ∑ l, direction k l * P' l β z from hqlinear β]
        simp only [sub_mul, Finset.sum_sub_distrib]
        change cell β z + ∑ l, n z l * P' l β z = _
        ring
      have hFvec := ConeSlope.coordinates (a := vec fun i => ∑ β, N i β 0 * B₀ β) hF'
      exact assemble_data_expansion hD hk he hK hg hv.1 hrep hψ h0 hx hn h5 hFvec
    · have hm0 : m = 0 := by omega
      subst m
      have hzero : ∀ x, v x = 0 := fun x => Subsingleton.elim _ _
      refine ⟨⟨0, 0, ?_⟩, ?_⟩
      · intro w r x hxb hw hp hr hr' hx
        have : E w = 0 := Subsingleton.elim _ _
        simp [hzero, this]
      · have hd : DifferentiableWithinAt ℝ v (boundary Ω) x₀ := by
          rw [funext hzero]
          exact differentiableWithinAt_const 0
        exact iff_of_true hd ⟨0, fun _ _ _ => Subsingleton.elim _ _⟩
  refine ⟨φ, φ', E₀, E, hφ, hφ', ?_, hExpand, ?_⟩
  · intro w hw hp
    exact ⟨fun β => (h3 (D + 1) m c H k w hcH hk hw hp).1 φ (φ' β) hφ.1 (hφ' β).1, rfl⟩
  · intro hm hsym
    have hHsym := scalar_symmetric hsym hm hc
    subst m
    have heven (w : Point (D + 1)) (hw : ‖w‖ = 1) (hp : ⟪direction k, w⟫ = 0) :
        E (-w) = E w := by
      have hh : E₀ (-w) = E₀ w := by
        apply PiLp.ext
        intro β
        exact valueSeries_even hcH hHsym (Series.norm_direction hk) φ (φ' β) hw hp
      simp [E, hh]
    exact hExpand.2.trans (linear_iff_zero_of_even heven)

end BoundaryLayers
