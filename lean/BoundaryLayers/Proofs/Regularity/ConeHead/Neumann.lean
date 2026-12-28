/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Main.Cones
public import BoundaryLayers.Statements.Regularity.Cones
import all BoundaryLayers.Proofs.Regularity.ConeHead.Dirichlet
import BoundaryLayers.Proofs.Regularity.ConeHead.NeumannPairing
import BoundaryLayers.Proofs.Regularity.ConeHead.DataExpansion
import BoundaryLayers.Proofs.Regularity.ConeHead.DataKernels
import BoundaryLayers.Proofs.Regularity.ConeHead.Energy
import BoundaryLayers.Proofs.Regularity.SlowSolution.OneMode
import BoundaryLayers.Proofs.Phase.InputNormsAndTestSolvability.InputSolve
import BoundaryLayers.Proofs.Trace.AveragedL2PhasePairing.PhasePair
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import all BoundaryLayers.Proofs.Regularity.MainStructure.Structure

/-! The angular term of the homogenized Neumann data. -/

open Set MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BoundaryLayers.ConeHead

variable {D m : ℕ} {ell : ℝ} {A : Coeff (D + 1) m}
  {χ χstar : Corrector (D + 1) m} {H : Tensor (D + 1) m}
  {k : PhaseMode (D + 1)}

private theorem flux_pair_slope (hD : 1 ≤ D) (hA : Elliptic ell A) (hs : SmoothCoefficients A)
    (hc : HasCells A χ χstar H) (hk : PrimitiveVector k)
    {f q : Fin (D + 1) → Fin (D + 1) → Field (D + 1) m}
    {J J' : Point (D + 1) → Vec (Fin (D + 1) × Fin m)}
    (hf : ∀ i j, TorusSmooth (f i j)) (hq : ∀ i j, TorusSmooth (q i j))
    (hJ : LayerCurrent A (direction k) f J) (hJ' : LayerCurrent (adjoint A) (direction k) q J')
    {e : Point D →ₗᵢ[ℝ] Point (D + 1)} (hν : ‖direction k‖ = 1)
    (he : ∀ y, ⟪direction k, e y⟫ = 0) {good : Set (Point D)}
    {v : Point D → LiftFunction (D + 1) m} {δ : ℝ} (hδ : 0 < δ)
    (hv : ∀ z, ‖z‖ < δ → z ∈ good → Diophantine (capPoint (direction k) e z) ∧
      NeumannLift A (capPoint (direction k) e z) (liftTangentDatum (capPoint (direction k) e z) f) (v z))
    (h2 : RegConeNeumann.Stmt) :
    ∃ a, ConeSlope good
      (fun z => phasePair (liftTangentDatum (capPoint (direction k) e z) q) (fun y => v z (y, 0)))
      a (fun θ => fluxSeries H k J J' (e θ)) := by
  obtain ⟨a, L, C, h⟩ := h2 D m ell A χ χstar H k f q J J' hD hA hs hc hk hf hq hJ hJ'
  obtain ⟨c, hcp, hcH, _⟩ := hc.2.2.2.2.2.2.2.2
  have hcont := fluxSeries_continuousOn hcp (SlowSolutionProof.tensorMap_accretive hcH) hk hν
    hJ.1.1 hJ'.1.1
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
      fluxSeries, sub_sub, smul_eq_mul, Real.norm_eq_abs]
      using h (e θ) r (v (r • θ)) (by simpa using hθ) (he θ) hr (lt_min_iff.mp hr').2.le hDio hLift

private theorem neumann_cell_smooth {e : Point D →ₗᵢ[ℝ] Point (D + 1)}
    (hχ : IsCorrector (adjoint A) χstar) {f : Point (D + 1) → Vec (NeumannIndex (D + 1) m)}
    (hf : TorusSmooth f) (l : Fin (D + 1)) (β : Fin m) :
    ContDiffOn ℝ ∞ (fun z => average fun y =>
      neumannMeanIntegrand χstar 0 (capPoint (direction k) e z) f l y β) (Metric.ball 0 1) := by
  refine PointExpansion.smooth_phase_average Metric.isOpen_ball
    (F := fun z => neumannMeanIntegrand χstar 0 (capPoint (direction k) e z.1) f l z.2 β) ?_
  let T := Metric.ball (0 : Point D) 1 ×ˢ (univ : Set (Point (D + 1)))
  let U (y : Point (D + 1)) := affine l β y + χstar l β y
  have hAff : ContDiff ℝ ∞ (affine l β : Field (D + 1) m) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (D + 1) => ℝ) l).contDiff.smul contDiff_const
  have hU : ContDiff ℝ ∞ U := hAff.add (hχ l β).1
  have hn := (Series.contDiffOn_capPoint (direction k) e).comp
    (contDiff_fst.contDiffOn (s := T)) (fun _ hz => hz.1)
  have hnco (i : Fin (D + 1)) :
      ContDiffOn ℝ ∞ (fun z : Point D × Point (D + 1) => capPoint (direction k) e z.1 i) T :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (D + 1) => ℝ) i).contDiff.comp_contDiffOn hn
  change ContDiffOn ℝ ∞ (fun z : Point D × Point (D + 1) =>
    neumannMeanIntegrand χstar 0 (capPoint (direction k) e z.1) f l z.2 β) T
  simp only [neumannMeanIntegrand, vec, PiLp.toLp_apply, Pi.zero_apply, add_zero]
  refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ContDiffOn.sum fun α _ => ?_
  have hT : ContDiffOn ℝ ∞
      (fun z : Point D × Point (D + 1) => tangent (capPoint (direction k) e z.1) i j) T :=
    ((hnco i).smul contDiffOn_const).sub ((hnco j).smul contDiffOn_const)
  have hd := ((hU.fderiv_right (by simp)).comp contDiff_snd).contDiffOn.clm_apply hT
  exact (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : NeumannIndex (D + 1) m => ℝ) (i, j, α)).contDiff.comp
    (hf.1.comp contDiff_snd)).contDiffOn).mul
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) α).contDiff.comp_contDiffOn hd)

private theorem prefactor_smooth (hInv : ∀ n, ‖n‖ = 1 → IsUnit (normalBlock H n).det)
    {e : Point D →ₗᵢ[ℝ] Point (D + 1)} (hν : ‖direction k‖ = 1)
    (he : ∀ y, ⟪direction k, e y⟫ = 0) (j : Fin (D + 1)) (α β : Fin m) :
    ContDiffOn ℝ ∞ (fun z => neumannPrefactor H (capPoint (direction k) e z) j α β)
      (Metric.ball 0 1) := by
  simp only [neumannPrefactor, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine ContDiffOn.sum fun γ _ => (ContDiffOn.sum fun i _ => ?_).mul (inv_smooth hInv hν he γ β)
  exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (D + 1) => ℝ) i).contDiff.comp_contDiffOn
      (Series.contDiffOn_capPoint _ _)).mul contDiffOn_const

end BoundaryLayers.ConeHead

namespace BoundaryLayers

open ConeHead in
public theorem ConeData.Neumann.of_inputs (h2 : RegConeNeumann.Stmt)
    (h3 : RegSlowSolution.Stmt) (h4 : RegRationalLayer.Stmt)
    (h5 : RegKernelExpansion.Stmt) : ConeData.Neumann.Stmt := by
  intro D m Ω ell A g χ χstar H gbar v k x₀ hD hA hs hg hc hData hv hk hx₀ hn₀
  let f : Point (D + 1) → Vec (NeumannIndex (D + 1) m) := fun y => g (x₀, y)
  have hf : TorusSmooth f := ⟨hg.1.comp (contDiff_const.prodMk contDiff_id), hg.2 x₀⟩
  obtain ⟨b, hb, hbV⟩ := neumann_potentials hs hc
  have hadj := CellAdjointCoefficients.proof (D + 1) m ell A
  obtain ⟨J, hJ, _⟩ := (h4 D m ell A k hD hA hs hk).2 _ (neumann_input_smooth hf)
  have hratAdj := (h4 D m ell (adjoint A) k hD (hadj.1 hA) (hadj.2.1 hs) hk).2
  choose J' hJ' _ using fun l β => hratAdj (b l β) (hb l β)
  obtain ⟨c, hcp, hcH, hInv⟩ := hc.2.2.2.2.2.2.2.2
  let E₀ (w : Point (D + 1)) (l : Fin (D + 1)) := vec fun β => fluxSeries H k J (J' l β) w
  let E (w : Point (D + 1)) := vec fun a : NeumannIndex (D + 1) m =>
    -(neumannPrefactor H (direction k) a.1).mulVec (E₀ w a.2.1) a.2.2
  have hExpand : ConeExpansion Ω v k x₀ E := by
    by_cases hm : 0 < m
    · obtain ⟨_, e, _, _, K, he, hK, hKval⟩ := neumann_kernel hD hm hA hs hc
      have hrep := kernel_representation hD he hK hg hv (neumann_kernel_ae hData hKval)
      have hν := Series.norm_direction hk
      obtain ⟨U, ψ, hψ, h0, hx, hn⟩ := exists_normal_chart hD hx₀ hn₀ hν (he k)
      obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hψ.isOpen 0 h0
      let n := capPoint (direction k) (e k)
      let good := {y | Diophantine (Ω.normal (ψ y))}
      obtain ⟨u, hu⟩ : ∃ u : Point D → LiftFunction (D + 1) m,
          ∀ z, ‖z‖ < δ → z ∈ good → Diophantine (n z) ∧
            NeumannLift A (n z) (liftTangentDatum (n z) (neumann_input f)) (u z) := by
        have hs' (z) : ‖z‖ < δ → z ∈ good → ∃ u, Diophantine (n z) ∧
            NeumannLift A (n z) (liftTangentDatum (n z) (neumann_input f)) u := by
          intro hz hz'
          have hdz : Diophantine (n z) := by
            change Diophantine (Ω.normal (ψ z)) at hz'
            rw [hn z (hδU (by simpa using hz))] at hz'
            exact hz'
          obtain ⟨u, _, hu⟩ :=
            (PhaseInputSolve.proof (D + 1) m ell (by omega) hm hA.1 A (n z) hs hA hdz).2 _
              (neumann_input_smooth hf)
          exact ⟨u, hdz, hu⟩
        classical
        choose u hu using hs'
        exact ⟨fun z => if h : ‖z‖ < δ ∧ z ∈ good then u z h.1 h.2 else 0,
          fun z hz hzg => by simpa [hz, hzg] using hu z hz hzg⟩
      let P (l : Fin (D + 1)) (β : Fin m) (z : Point D) :=
        phasePair (liftTangentDatum (n z) (b l β)) (fun y => u z (y, 0))
      choose a ha using fun l β =>
        flux_pair_slope hD hA hs hc hk (neumann_input_smooth hf) (hb l β) hJ (hJ' l β)
          hν (he k) hδ hu h2
      let cell (l : Fin (D + 1)) (β : Fin m) (z : Point D) : ℝ :=
        average fun y => neumannMeanIntegrand χstar 0 (n z) f l y β
      let N (j : Fin (D + 1)) (α β : Fin m) (z : Point D) := neumannPrefactor H (n z) j α β
      let R := Metric.ball (0 : Point D) 1
      have hR : IsOpen R := Metric.isOpen_ball
      have hR0 : 0 ∈ R := Metric.mem_ball_self one_pos
      have hn0 : n 0 = direction k := by simp [n, capPoint]
      let B₀ (l : Fin (D + 1)) (β : Fin m) : ℝ := cell l β 0 - a l β
      let F (j l : Fin (D + 1)) (α : Fin m) (z : Point D) :=
        ∑ β, N j α β z * (cell l β z - P l β z)
      let a₀ := vec fun a : NeumannIndex (D + 1) m => ∑ β, N a.1 a.2.2 β 0 * B₀ a.2.1 β
      have hF (j l : Fin (D + 1)) (α : Fin m) :
          ConeSlope good (F j l α) (a₀ (j, l, α)) (fun θ => E (e k θ) (j, l, α)) := by
        have hterm (β : Fin m) : ConeSlope good (fun z => cell l β z - P l β z)
            (B₀ l β) (fun θ => -E₀ (e k θ) l β) := by
          let neg : ℝ →L[ℝ] ℝ := -(ContinuousLinearMap.id ℝ ℝ)
          have hcS : ContDiffOn ℝ ∞ (cell l β) R :=
            neumann_cell_smooth (k := k) (e := e k) hc.2.1 hf l β
          have hP : ConeSlope good (P l β) (a l β) (fun θ => E₀ (e k θ) l β) := ha l β
          have h := (ConeSlope.smooth (good := good) hR hR0 hcS).add (hP.map neg)
          convert h using 1
          · funext z
            simp [neg, sub_eq_add_neg]
          · simp [B₀, neg, sub_eq_add_neg]
          · funext θ
            simp [neg]
        have hNs (β : Fin m) : ContDiffOn ℝ ∞ (N j α β) R := prefactor_smooth hInv hν (he k) j α β
        have hsum := ConeSlope.sum (Finset.univ : Finset (Fin m)) (fun β _ =>
          (ConeSlope.smooth (good := good) hR hR0 (hNs β)).mul (hterm β) (ContinuousLinearMap.mul ℝ ℝ))
        have hn0' (β : Fin m) :
            N j α β 0 = neumannPrefactor H (direction k) j α β := by simp [N, hn0]
        convert hsum using 1
        · funext z
          simp only [F, Finset.sum_apply, ContinuousLinearMap.mul_apply']
        · simp only [a₀, vec, PiLp.toLp_apply, ContinuousLinearMap.mul_apply']
        · funext θ
          simp only [E, vec, PiLp.toLp_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
            ContinuousLinearMap.mul_apply', Pi.zero_apply, zero_mul, zero_add, hn0',
            mul_neg, Finset.sum_neg_distrib]
      let GF (z : Point D) := kernelMean K g (n z) (ψ 0)
      have hF' (a : NeumannIndex (D + 1) m) :
          ConeSlope good (fun z => GF z a) (a₀ a) (fun θ => E (e k θ) a) := by
        obtain ⟨j, l, α⟩ := a
        obtain ⟨L, hL⟩ := hF j l α
        refine ⟨L, hL.congr hδ (fun z hz hz' => ?_)⟩
        have hzU := hδU (by simpa using hz)
        obtain ⟨hDio, hLift⟩ := hu z hz hz'
        have hDio' : Diophantine (Ω.normal (ψ z)) := hz'
        obtain ⟨_, V, hV, _, _⟩ := hData.2.2 (ψ z) (hψ.mapsTo _ hzU) hDio'
        rw [hn z hzU] at hV
        have hp (l : Fin (D + 1)) (β : Fin m) :=
          neumann_mean_pairing (H := H) (by omega : 2 ≤ D + 1) hm hA hs hc.2.1 hf hV hLift
            l β (hb l β) (hbV l β (n z))
        have hI (l : Fin (D + 1)) : Integrable (neumannMeanIntegrand χstar V (n z) f l) (torus (D + 1)) :=
          integrable_piLp_iff.mpr fun β => (hp l β).1
        obtain ⟨hi, hmean⟩ := TraceNeumannKernelFormula.proof χstar H V (n z) f hI
        have hker : GF z = average (fun y => vec fun o =>
            ∑ a, traceNeumannKernel χstar H V (n z) y o a * f y a) := by
          rw [show GF z = kernelMean K g (n z) (ψ 0) from rfl, hx]
          refine kernelMean_eq_average hi fun t i => ?_
          rw [hKval _ V hV t]
          rfl
        rw [hker, hmean]
        change (∑ β, N j α β z * average (neumannMeanIntegrand χstar V (n z) f l) β) =
          ∑ β, N j α β z * (cell l β z - P l β z)
        refine Finset.sum_congr rfl fun β _ => congrArg (_ * ·) ?_
        have hcoord : average (neumannMeanIntegrand χstar V (n z) f l) β =
            average (fun y => neumannMeanIntegrand χstar V (n z) f l y β) :=
          ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) β).integral_comp_comm (hI l)).symm
        rw [hcoord]
        exact (hp l β).2
      exact assemble_data_expansion hD hk he hK hg hv.1 hrep hψ h0 hx hn h5 (ConeSlope.coordinates hF')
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
  refine ⟨b, J, J', E₀, E, hb, fun l β n y _ => congrFun (hbV l β n) y, hJ, hJ', ?_, hExpand, ?_⟩
  · intro w hw hp
    exact ⟨fun l β => (h3 (D + 1) m c H k w hcH hk hw hp).2.1 J (J' l β) hJ.1 (hJ' l β).1, rfl⟩
  · intro hm hsym
    have hHsym := scalar_symmetric hsym hm hc
    subst m
    have heven (w : Point (D + 1)) (hw : ‖w‖ = 1) (hp : ⟪direction k, w⟫ = 0) :
        E (-w) = E w := by
      have hh (l : Fin (D + 1)) : E₀ (-w) l = E₀ w l := by
        apply PiLp.ext
        intro β
        exact fluxSeries_even hcH hHsym (Series.norm_direction hk) J (J' l β) hw hp
      simp [E, hh]
    exact hExpand.2.trans (linear_iff_zero_of_even heven)

end BoundaryLayers
