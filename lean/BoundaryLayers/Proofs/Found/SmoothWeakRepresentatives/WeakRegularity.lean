/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.WeakRegularity
public import BoundaryLayers.Statements.Found.FlatRegularity
public import BoundaryLayers.Statements.Found.Shared
import BoundaryLayers.Proofs.Found.SmoothWeakRepresentatives.LocalRepresentative
import BoundaryLayers.Proofs.Found.SmoothWeakRepresentatives.WeakIdentification
import BoundaryLayers.Proofs.Found.SmoothWeakRepresentatives.PatchTools
import Mathlib.MeasureTheory.Measure.OpenPos
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.Main
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import BoundaryLayers.Proofs.Found.ControlledWeakGraphTransport.GraphPatchTransport
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Weak and classical local equations, with the outward divergence formula
at SLN L13641–13665 and the weak conventions at SLN L539–572 and L611–637.
The smoothing and patch construction follow PROOF §§1.2–1.3. -/

noncomputable section

open MeasureTheory Set Filter Function
open scoped ContDiff ENNReal Topology

namespace BoundaryLayers

variable {d m : ℕ}

private def testFlux (Q : FluxField d m) (η : Point d → ℝ) : Field d m :=
  fun x => ∑ i, derivCoord i η x • fluxRow Q i x

private theorem row_smooth {U : Set (Point d)} {Q : FluxField d m}
    (hQ : ContDiffOn ℝ ∞ Q U) (i : Fin d) : ContDiffOn ℝ ∞ (fluxRow Q i) U :=
  contDiffOn_euclidean.2 fun α => contDiffOn_euclidean.1 hQ (i, α)

private theorem div_smooth {U : Set (Point d)} {Q : FluxField d m} (hU : IsOpen U)
    (hQ : ContDiffOn ℝ ∞ Q U) : ContDiffOn ℝ ∞ (fluxDiv Q) U :=
  ContDiffOn.sum fun i _ => scalar_deriv_smoothOn hU (row_smooth hQ i) i

private theorem gradient_flux_smooth {K : Set (Point d)} {A : Coeff d m} {v : Field d m}
    (hA : SmoothCoeffNear K A) (hv : ContDiff ℝ ∞ v) : SmoothNear K (actOnGradient A (gradVec v)) := by
  choose U hU hKU hs using hA
  let T := ⋂ i, ⋂ j, ⋂ α, ⋂ β, U i j α β
  have hT : IsOpen T := isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun α => isOpen_iInter_of_finite fun β => hU i j α β
  refine ⟨T, hT, fun x hx => by simpa only [T, mem_iInter] using
    (fun i j α β => hKU i j α β hx), ?_⟩
  have hgrad := contDiffOn_euclidean.1 (patch_grad_smoothOn hT hv.contDiffOn)
  apply contDiffOn_euclidean.2
  rintro ⟨i, α⟩
  change ContDiffOn ℝ ∞ (fun x => ∑ j, ∑ β, A x i j α β * gradVec v x (j, β)) T
  exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun β _ =>
    ((hs i j α β).mono fun _ hx =>
      mem_iInter.mp (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hx i) j) α) β).mul (hgrad (j, β))

private theorem fluxDiv_smul (Q : FluxField d m) (η : Point d → ℝ)
    (hQ : ContDiff ℝ ∞ Q) (hη : ContDiff ℝ ∞ η) (x : Point d) :
    fluxDiv (fun y => η y • Q y) x = η x • fluxDiv Q x + testFlux Q η x := by
  unfold fluxDiv testFlux
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change derivCoord i (fun y => η y • fluxRow Q i y) x = _
  have hi := (contDiffOn_univ.mp (row_smooth hQ.contDiffOn i)).differentiable (by simp) x
  simp [derivCoord, fderiv_fun_smul (hη.differentiable (by simp) x) hi, add_comm]

private theorem normalFlux_smul (n : Point d → Point d) (Q : FluxField d m)
    (η : Point d → ℝ) (x : Point d) :
    normalFlux n (fun y => η y • Q y) x = η x • normalFlux n Q x := by
  unfold normalFlux
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change n x i • (η x • fluxRow Q i x) = _
  rw [smul_comm]

private theorem inner_grad_scalar (Q : FluxField d m) {η : Point d → ℝ}
    (hη : ContDiff ℝ ∞ η) (α : Fin m) (x : Point d) :
    inner ℝ (Q x) (gradVec (fun y => η y • basis α) x) = testFlux Q η x α := by
  classical
  have hφ (i : Fin d) (β : Fin m) :
      gradVec (fun y => η y • basis α) x (i, β) =
        if β = α then derivCoord i η x else 0 := by
    change derivCoord i (fun y => η y • basis α) x β = _
    rw [deriv_scalar_test hη]
    by_cases hb : β = α <;> simp [basis, hb]
  simp [PiLp.inner_apply, Fintype.sum_prod_type, hφ, testFlux, WithLp.ofLp_sum, Finset.sum_apply,
    fluxRow, vec]

private theorem setIntegral_test {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : Set (Point d)} {D : Set (Point d)} {g : Point d → F}
    (hD : MeasurableSet D) (hg : ∀ x ∉ X, g x = 0) :
    (∫ x in D ∩ X, g x) = ∫ x in D, g x :=
  (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD inter_subset_left
    (fun x hx => hg x (fun h => hx.2 ⟨hx.1, h⟩))).symm

private theorem flux_test_identity (Ω : Domain d) (D : Set (Point d)) (n : Point d → Point d)
    (hd : 2 ≤ d) (hclass : InDomainClass Ω D n) (hD : IsOpen D)
    {X : Set (Point d)} {Q : FluxField d m} (hQ : ContDiff ℝ ∞ Q)
    {η : Point d → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ X)
    (α : Fin m) :
    Integrable (fun x => η x * normalFlux n Q x α) (domainSurface D) ∧
    Integrable (fun x => η x * fluxDiv Q x α) (volume.restrict (D ∩ X)) ∧
    (∫ x in D ∩ X, η x * fluxDiv Q x α) + (∫ x in D ∩ X, testFlux Q η x α) =
      ∫ x, η x * normalFlux n Q x α ∂domainSurface D := by
  let F : FluxField d m := fun x => η x • Q x
  have hFc : HasCompactSupport F := hηc.smul_right
  have hFs : SmoothNear (closure D) F :=
    ⟨univ, isOpen_univ, subset_univ _, (hη.smul hQ).contDiffOn⟩
  obtain ⟨hDi, hNi, he⟩ := DomainDivergence.proof Ω D n hd hclass F hFs (Or.inr hFc)
  let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) α
  have hNe : (P ∘ normalFlux n F) = (fun x => η x * normalFlux n Q x α) := by
    funext x
    change normalFlux n F x α = _
    rw [show normalFlux n F x = η x • normalFlux n Q x from normalFlux_smul n Q η x]
    rfl
  have hDe : (P ∘ fluxDiv F) = (fun x => η x * fluxDiv Q x α + testFlux Q η x α) := by
    funext x
    change fluxDiv F x α = _
    rw [show fluxDiv F x = _ from fluxDiv_smul Q η hQ hη x]
    rfl
  have hNi' : Integrable (P ∘ normalFlux n F) (domainSurface D) := P.integrable_comp hNi
  rw [hNe] at hNi'
  have hi₁ : Integrable (fun x => η x * fluxDiv Q x α) volume := by
    exact (hη.continuous.mul
      (contDiff_euclidean.1 (contDiffOn_univ.mp (div_smooth isOpen_univ hQ.contDiffOn)) α).continuous)
      |>.integrable_of_hasCompactSupport hηc.mul_right
  have hi₂ : Integrable (fun x => testFlux Q η x α) volume := by
    have (i : Fin d) : Integrable (fun x => derivCoord i η x * Q x (i, α)) volume := by
      apply ((contDiffOn_univ.mp (scalar_deriv_smoothOn isOpen_univ hη.contDiffOn i)).continuous.mul
        (contDiff_euclidean.1 hQ (i, α)).continuous).integrable_of_hasCompactSupport
      exact (hηc.fderiv_apply ℝ (basis i)).mul_right
    simpa only [testFlux, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      show ∀ i x, fluxRow Q i x α = Q x (i, α) from fun _ _ => rfl] using
      (integrable_finsetSum Finset.univ fun i _ => this i)
  have he' := congrArg P he
  rw [← P.integral_comp_comm hDi, ← P.integral_comp_comm hNi] at he'
  change (∫ x in D, (P ∘ fluxDiv F) x) = ∫ x, (P ∘ normalFlux n F) x ∂domainSurface D at he'
  rw [hDe, hNe, integral_add hi₁.restrict hi₂.restrict] at he'
  refine ⟨hNi', hi₁.restrict, ?_⟩
  rw [setIntegral_test hD.measurableSet (fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hηs h)), zero_mul]),
    setIntegral_test hD.measurableSet (fun x hx => ?_)]
  · exact he'
  · have hs : x ∉ tsupport η := fun h => hx (hηs h)
    simp [testFlux, derivCoord, fderiv_of_notMem_tsupport ℝ hs]

private theorem weak_test_flux {D X : Set (Point d)} {p : Point d} {r : ℝ}
    {A : Coeff d m} {f u v F : Field d m} {G W Q : FluxField d m}
    {bc : BoundaryCondition}
    (hX : X = Metric.ball p r) (hD : IsOpen D)
    (hweak : PatchWeakEquation bc D p r A f G u W)
    (hg : gradVec v =ᵐ[volume.restrict (D ∩ X)] W)
    (hQ : EqOn Q (actOnGradient A (gradVec v) - G) (D ∩ X))
    (hF : EqOn F f (D ∩ X)) (α : Fin m) {η : Point d → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ X)
    (hηD : bc = .dirichlet → tsupport η ⊆ D) :
    Integrable (fun x => η x * F x α) (volume.restrict (D ∩ X)) ∧
      (∫ x in D ∩ X, testFlux Q η x α) = ∫ x in D ∩ X, η x * F x α := by
  subst X
  let φ : Field d m := fun x => η x • basis α
  have hs : tsupport φ ⊆ tsupport η := (scalar_test α hη hηc Subset.rfl).2.2 rfl
  obtain ⟨hAi, hFi, hGi, he⟩ := hweak.2.2 φ
    ⟨hη.smul contDiff_const, (scalar_test α hη hηc Subset.rfl).2.1, fun h => hs.trans (hηD h)⟩
    (hs.trans hηs)
  let μ := (volume : Measure (Point d)).restrict (D ∩ Metric.ball p r)
  have hS : MeasurableSet (D ∩ Metric.ball p r) := hD.measurableSet.inter measurableSet_ball
  have hEq : (fun x => η x * F x α) =ᵐ[μ] fun x => inner ℝ (f x) (φ x) := by
    filter_upwards [ae_restrict_mem hS] with x hx
    rw [hF hx]
    exact (inner_scalar_test α _ _).symm
  refine ⟨hFi.congr hEq.symm, ?_⟩
  have hEq' : (fun x => testFlux Q η x α) =ᵐ[μ]
      fun x => gradientPair A W (gradVec φ) x - inner ℝ (G x) (gradVec φ x) := by
    filter_upwards [ae_restrict_mem hS, hg] with x hx hxg
    rw [← inner_grad_scalar Q hη, hQ hx]
    simp [φ, gradientPair, actOnGradient, hxg, inner_sub_left]
  rw [integral_congr_ae hEq', integral_sub hAi hGi, integral_congr_ae hEq,
    he, volumeLoad]
  ring

private theorem oneRow_smooth (i : Fin d) {v : Field d m} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun x => vec fun (j, α) => if j = i then v x α else 0 : FluxField d m) := by
  apply contDiff_euclidean.2
  rintro ⟨j, α⟩
  by_cases hj : j = i
  · simpa [vec, hj] using contDiff_euclidean.1 hv α
  · simpa [vec, hj] using (contDiff_const (c := (0 : ℝ)) :
      ContDiff ℝ ∞ (fun _ : Point d => (0 : ℝ)))

private theorem dirichlet_trace (Ω : Domain d) (D : Set (Point d)) (n : Point d → Point d)
    (hd : 2 ≤ d) (hclass : InDomainClass Ω D n) (hD : IsOpen D)
    {p : Point d} {r : ℝ} {u v : Field d m} {W : FluxField d m}
    (hv : ContDiff ℝ ∞ v)
    (ha : v =ᵐ[volume.restrict (D ∩ Metric.ball p r)] u)
    (hg : gradVec v =ᵐ[volume.restrict (D ∩ Metric.ball p r)] W)
    (hw : HasWeakGradientOn (Metric.ball p r) (D.indicator u) (D.indicator W)) :
    EqOn v 0 (frontier D ∩ Metric.ball p r) := by
  classical
  let X := Metric.ball p r
  have hnormal := continuous_boundary_normal Ω D n hclass
  have hmeasure : ∀ᵐ x ∂domainSurface D, x ∈ frontier D := ae_restrict_mem isClosed_frontier.measurableSet
  have hsupp (x) (hx : x ∈ frontier D ∩ X) (ε) (hε : 0 < ε) :=
    surface_pos_at_frontier Ω D n hd hclass hx.1 hε
  have hzero (i : Fin d) (α : Fin m) : EqOn (fun x => n x i * v x α) 0 (frontier D ∩ X) := by
    refine continuous_density_zero Metric.isOpen_ball hmeasure ?_ hsupp ?_
    · exact ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp_continuousOn (hnormal.mono inter_subset_left)).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) α).comp_continuousOn hv.continuous.continuousOn)
    · intro η hη hηc hηs
      let Q : FluxField d m := fun x => vec fun (j, β) => if j = i then v x β else 0
      have hQ : ContDiff ℝ ∞ Q := oneRow_smooth i hv
      have hrow (j : Fin d) : fluxRow Q j = if j = i then v else 0 := by
        by_cases hj : j = i <;> funext x <;> ext β <;> simp [Q, fluxRow, vec, WithLp.ofLp_toLp, hj]
      have ht : testFlux Q η = fun x => derivCoord i η x • v x := by
        funext x
        simp [testFlux, hrow, apply_ite (fun V : Field d m => V x), smul_ite]
      have hdiv : fluxDiv Q = derivCoord i v := by
        funext x
        unfold fluxDiv
        have hh (j : Fin d) : derivCoord j (fluxRow Q j) x =
            if j = i then derivCoord i v x else 0 := by
          by_cases hj : j = i <;> simp [hrow, hj, derivCoord]
        simp only [hh, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hN : normalFlux n Q = fun x => n x i • v x := by
        funext x
        simp [normalFlux, hrow, apply_ite (fun V : Field d m => V x), smul_ite]
      let φ : Field d m := fun x => η x • basis α
      obtain ⟨_, _, he⟩ := hw.2.2 i φ (scalar_test α hη hηc hηs)
      have hleft (z : Field d m) (ψ : Field d m) :
          (∫ x in X, inner ℝ (D.indicator z x) (ψ x)) =
            ∫ x in D ∩ X, inner ℝ (z x) (ψ x) := by
        rw [← Measure.restrict_restrict hD.measurableSet, ← integral_indicator hD.measurableSet]
        congr 1
        funext x
        by_cases h : x ∈ D <;> simp [h]
      have hrowW : fluxRow (D.indicator W) i = D.indicator (fluxRow W i) := by
        funext x
        ext β
        by_cases h : x ∈ D <;> simp [h, fluxRow, vec, WithLp.ofLp_toLp]
      rw [hrowW, hleft, hleft] at he
      have hV := integral_congr_ae (ha.mono fun x hx =>
        congrArg (fun z => inner ℝ z (derivCoord i φ x)) hx)
      have hG : (∫ x in D ∩ X, inner ℝ (fluxRow (gradVec v) i x) (φ x)) =
          ∫ x in D ∩ X, inner ℝ (fluxRow W i x) (φ x) :=
        integral_congr_ae (hg.mono fun x hx =>
          congrArg (fun z : Vec (Fin d × Fin m) => inner ℝ (vec fun β => z (i, β)) (φ x)) hx)
      rw [← hV, ← hG] at he
      simp only [φ, deriv_scalar_test hη, inner_scalar_test,
        show ∀ x, fluxRow (gradVec v) i x α = derivCoord i v x α from fun _ => rfl] at he
      obtain ⟨hi, _, hi'⟩ := flux_test_identity Ω D n hd hclass hD
        (X := X) hQ hη hηc hηs α
      rw [hN] at hi hi'
      rw [hdiv, ht] at hi'
      refine ⟨hi, ?_⟩
      have he' : (∫ x in D ∩ X, derivCoord i η x * v x α) =
          -(∫ x in D ∩ X, η x * derivCoord i v x α) := he
      simpa only [PiLp.smul_apply, smul_eq_mul, he', add_neg_cancel] using hi'.symm
  intro x hx
  have hn := (DomainClassBasic.proof Ω D n hd hclass).2.2.2.2.1 x hx.1 |>.1
  have hi : ∃ i, n x i ≠ 0 := by
    by_contra! h
    have h' : n x = 0 := by ext i; exact h i
    simp [h'] at hn
  obtain ⟨i, hi⟩ := hi
  ext α
  exact (mul_eq_zero.mp (hzero i α hx)).resolve_left hi

/-- The higher weak jets and chart transport supply the smooth representative.
Testing the original equation then identifies its classical bulk and boundary data. -/
public theorem WeakPatchSmooth.of_inputs (higher : FlatHigherJet.Stmt) : WeakPatchSmooth.Stmt := by
  classical
  intro d m Ω D n bc p r ell A f u G W hd hclass _ hr hA hAs hf hG hw
  obtain ⟨v, hv, ha⟩ := smooth_weak_values higher GraphPatchTransport.proof Ω D n bc p r ell A f u G W
    hd hclass hr hA hAs hf hG hw
  let X := Metric.ball p (r / 2)
  let S := D ∩ X
  let K := closure D ∩ Metric.closedBall p (r / 2)
  have hD := (DomainClassBasic.proof Ω D n hd hclass).1
  have hS : IsOpen S := hD.inter Metric.isOpen_ball
  have hK : IsCompact K := (isCompact_closedBall p (r / 2)).inter_left isClosed_closure
  have hSK : S ⊆ K := inter_subset_inter subset_closure Metric.ball_subset_closedBall
  have hKX : K ⊆ closure D ∩ Metric.ball p r :=
    inter_subset_inter_right _ (Metric.closedBall_subset_ball (by linarith))
  have hw' : PatchWeakEquation bc D p (r / 2) A f G u W :=
    restrict_patch_weak hD.measurableSet (Metric.ball_subset_ball (by linarith)) hw
  have hg := identify_weak_gradient hS hK hSK hv ha hw'.1
  have hAK : SmoothCoeffNear K A := fun i j α β => by
    obtain ⟨U, hU, hsub, hdiff⟩ := hAs i j α β
    exact ⟨U, hU, hKX.trans hsub, hdiff⟩
  obtain ⟨U, hU, hKU, hUs⟩ := gradient_flux_smooth hAK hv
  obtain ⟨V, hV, hKV, hVs⟩ := hG
  let P := actOnGradient A (gradVec v)
  have hQK : SmoothNear K (P - G) := ⟨U ∩ V, hU.inter hV,
    fun x hx => ⟨hKU hx, hKV (hKX hx)⟩, (hUs.mono inter_subset_left).sub (hVs.mono inter_subset_right)⟩
  obtain ⟨Q, hQ, _, VQ, hVQ, hKQ, heQ⟩ := smoothNear_localize hK hQK
  have hFK : SmoothNear K f := by
    obtain ⟨U, hU, hKU, hs⟩ := hf
    exact ⟨U, hU, hKX.trans hKU, hs⟩
  obtain ⟨F, hF, _, _, _, hKF, heF⟩ := smoothNear_localize hK hFK
  have hq (x) (hx : x ∈ S) : fluxDiv Q x = -ellipticOp A v x - fluxDiv G x := by
    unfold fluxDiv ellipticOp
    rw [neg_neg, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hE : fluxRow Q i =ᶠ[𝓝 x] fun y => flux A v i y - fluxRow G i y := by
      filter_upwards [hVQ.mem_nhds (hKQ (hSK hx))] with y hy
      have hQy : Q y = (P - G) y := heQ hy
      ext α
      exact congrArg (fun z : Vec (Fin d × Fin m) => z (i, α)) hQy
    have hP : DifferentiableAt ℝ (flux A v i) x :=
      ((row_smooth hUs i).contDiffAt (hU.mem_nhds (hKU (hSK hx)))).differentiableAt (by simp)
    have hG' : DifferentiableAt ℝ (fluxRow G i) x :=
      ((row_smooth hVs i).contDiffAt (hV.mem_nhds (hKV (hKX (hSK hx))))).differentiableAt (by simp)
    simp only [derivCoord, hE.fderiv_eq, fderiv_fun_sub hP hG', sub_apply]
  have hbulk (α : Fin m) : EqOn (fun x => (fluxDiv Q x + F x) α) 0 S := by
    have hmem : ∀ᵐ x ∂volume.restrict S, x ∈ S := ae_restrict_mem hS.measurableSet
    have hpos (x) (hx : x ∈ S ∩ S) (ε) (hε : 0 < ε) :
        0 < volume.restrict S (Metric.ball x ε) := by
      rw [Measure.restrict_apply measurableSet_ball]
      exact Measure.measure_pos_of_mem_nhds volume ((Metric.isOpen_ball.inter hS).mem_nhds
        ⟨Metric.mem_ball_self hε, hx.1⟩)
    have hct := (contDiff_euclidean.1
      ((contDiffOn_univ.mp (div_smooth isOpen_univ hQ.contDiffOn)).add hF) α).continuous
    have hh := continuous_density_zero hS hmem hct.continuousOn hpos (fun η hη hηc hηs => by
      have hηX : tsupport η ⊆ X := hηs.trans inter_subset_right
      obtain ⟨hFi, hweak⟩ := weak_test_flux (X := X) rfl hD hw' hg
        (fun _ hx => heQ (hKQ (hSK hx))) (fun _ hx => heF (hKF (hSK hx))) α hη hηc hηX
        (fun _ => hηs.trans inter_subset_left)
      obtain ⟨hNi, hDi, he⟩ := flux_test_identity Ω D n hd hclass hD hQ hη hηc hηX α
      have hN : (∫ x, η x * normalFlux n Q x α ∂domainSurface D) = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet
          (μ := Measure.euclideanHausdorffMeasure (d - 1))] with x hx
        have hη0 : η x = 0 := image_eq_zero_of_notMem_tsupport
          (fun ht => (disjoint_left.mp (disjoint_interior_frontier (s := D)))
            (show x ∈ interior D by rw [hD.interior_eq]; exact (hηs ht).1) hx)
        simp [hη0]
      have hsum : (fun x => η x * (fluxDiv Q x + F x) α) =
          ((fun x => η x * fluxDiv Q x α) + (fun x => η x * F x α)) :=
        funext fun x => by simp [mul_add]
      rw [hweak, hN] at he
      constructor
      · rw [hsum]
        exact hDi.add hFi
      · rw [hsum, integral_add' hDi hFi]
        exact he)
    exact fun x hx => hh ⟨hx, hx⟩
  have hEq : EqOn (fun x => fluxDiv Q x + F x) 0 S := by
    intro x hx
    ext α
    exact hbulk α hx
  refine ⟨v, ⟨univ, isOpen_univ, subset_univ _, hv.contDiffOn⟩, ha, hg, ?_, ?_⟩
  · intro x hx
    calc
      ellipticOp A v x = -fluxDiv Q x - fluxDiv G x := by rw [hq x hx]; abel
      _ = f x - fluxDiv G x := by
        rw [← eq_neg_of_add_eq_zero_right (hEq hx), heF (hKF (hSK hx))]
  · cases bc with
    | dirichlet => exact dirichlet_trace Ω D n hd hclass hD hv ha hg (hw'.2.1 rfl)
    | conormal =>
      have hn := continuous_boundary_normal Ω D n hclass
      have hC : ContinuousOn (normalFlux n Q) (frontier D) := by
        apply continuousOn_finsetSum
        intro i _
        exact ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp_continuousOn hn).smul
          (row_smooth hQ.contDiffOn i).continuousOn
      have hz (α : Fin m) : EqOn (fun x => normalFlux n Q x α) 0 (frontier D ∩ X) := by
        apply continuous_density_zero Metric.isOpen_ball (ae_restrict_mem isClosed_frontier.measurableSet)
          ((PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) α).comp_continuousOn (hC.mono inter_subset_left))
          (fun x hx _ hε => surface_pos_at_frontier Ω D n hd hclass hx.1 hε)
        intro η hη hηc hηs
        obtain ⟨hFi, hweak⟩ := weak_test_flux (X := X) rfl hD hw' hg
          (fun _ hx => heQ (hKQ (hSK hx))) (fun _ hx => heF (hKF (hSK hx))) α hη hηc hηs
          (fun hc => by cases hc)
        obtain ⟨hNi, hDi, hi⟩ := flux_test_identity Ω D n hd hclass hD hQ hη hηc hηs α
        refine ⟨hNi, ?_⟩
        change (∫ x, η x * normalFlux n Q x α ∂domainSurface D) = 0
        change (∫ x in D ∩ X, η x * fluxDiv Q x α) +
          (∫ x in D ∩ X, testFlux Q η x α) = _ at hi
        rw [← hi, hweak, ← integral_add hDi hFi]
        apply integral_eq_zero_of_ae
        filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
        have h0 : fluxDiv Q x + F x = 0 := hEq hx
        rw [← mul_add, ← PiLp.add_apply, h0]
        simp
      intro x hx
      have hqx : Q x = P x - G x := heQ (hKQ
        ⟨frontier_subset_closure hx.1, Metric.ball_subset_closedBall hx.2⟩)
      have hdiff : normalFlux n Q x = conormal A (n x) v x - normalFlux n G x := by
        unfold normalFlux conormal
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [← smul_sub]
        congr 1
        ext α
        exact congrArg (fun z : Vec (Fin d × Fin m) => z (i, α)) hqx
      have hzero : normalFlux n Q x = 0 := by ext α; exact hz α hx
      exact sub_eq_zero.mp (hdiff.symm.trans hzero)

end BoundaryLayers
