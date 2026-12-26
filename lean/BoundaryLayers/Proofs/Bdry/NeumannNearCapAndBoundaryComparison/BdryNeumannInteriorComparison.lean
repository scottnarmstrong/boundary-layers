/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Bdry.Comparison
public import BoundaryLayers.Statements.Lip.Bridge
import BoundaryLayers.Proofs.Bdry.NeumannNearCapAndBoundaryComparison.SurfaceBounds
import BoundaryLayers.Proofs.Bdry.NeumannNearCapAndBoundaryComparison.Columns
import BoundaryLayers.Proofs.Bdry.NeumannNearCapAndBoundaryComparison.Cutoff
import BoundaryLayers.Proofs.Bdry.NeumannNearCapAndBoundaryComparison.FarTangential
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import BoundaryLayers.Proofs.Found.SurfaceGraphArea.Main
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.Main
import BoundaryLayers.Proofs.Found.UnitBallWitnessAndSupportingCaps.Main
import BoundaryLayers.Proofs.Dio.TangentGraphQuadrature.GraphReplacement
import BoundaryLayers.Proofs.Bdry.NeumannFarLayerCommutatorAndShellEstimate.BdryFarCommute
import BoundaryLayers.Proofs.Bdry.NeumannFarLayerCommutatorAndShellEstimate.BdryFarLayerBound
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Smooth dipole testing with a common additive constant, for the near and far
terms of SZ16 L1813–1847 and L2036–2046. -/

open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem reference (Ω : Domain d) : InDomainClass Ω Ω.interior Ω.normal :=
  Or.inl ⟨1, le_rfl, 0, by simp [dilatedDomain], by simp [EqOn]⟩

private theorem interiorOpen (Ω : Domain d) : IsOpen Ω.interior := by
  obtain ⟨g, hg, heq, _⟩ := Ω.definingFunction
  exact heq ▸ isOpen_lt hg.continuous continuous_const

private theorem dipoleTest (Ω : Domain d) (hd : 2 ≤ d)
    (k : Fin d) (β : Fin m) {u : Field d m} {G : FluxField d m}
    (hu : SmoothNear (closure Ω.interior) u) (hG : ContDiff ℝ ∞ G)
    (hGΩ : tsupport G ⊆ Ω.interior) :
    (∫ x, inner ℝ (G x) (gradVec u x) ∂bulk Ω) =
      -(∫ x, inner ℝ (fluxDiv G x) (u x) ∂bulk Ω) := by
  classical
  -- Encode the given flux as the flux of a single affine column.
  let B : Coeff d m := fun x i j α γ => if j = k ∧ γ = β then G x (i, α) else 0
  let L : Point d →L[ℝ] Value m := (EuclideanSpace.proj (𝕜 := ℝ) k).smulRight (basis β)
  have hL : ContDiff ℝ ∞ (affine k β) := L.contDiff
  have hB : SmoothCoeffNear (closure Ω.interior) B := by
    intro i j α γ
    have h : ContDiff ℝ ∞ (fun x => B x i j α γ) := by
      by_cases hh : j = k ∧ γ = β
      · simpa only [B, ite_eq_left hh] using contDiff_euclidean.1 hG (i, α)
      · simp only [B, ite_eq_right hh]
        exact contDiff_const
    exact ⟨univ, isOpen_univ, subset_univ _, h.contDiffOn⟩
  have hflux (i : Fin d) : flux B (affine k β) i = fluxRow G i := by
    funext x
    ext α
    have hder (j : Fin d) : derivCoord j (affine k β) x = basis j k • basis β := by
      change fderiv ℝ L x (basis j) = _
      rw [L.fderiv]
      rfl
    change (∑ j, ∑ γ, B x i j α γ * derivCoord j (affine k β) x γ) = G x (i, α)
    have hs (j : Fin d) : (∑ γ, B x i j α γ * derivCoord j (affine k β) x γ) =
        if j = k then G x (i, α) else 0 := by
      by_cases hj : j = k
      · subst j
        simp [B, hder, basis]
      · simp [B, hj]
    simp [hs]
  have hop : ellipticOp B (affine k β) = -fluxDiv G := by
    funext x
    simp only [ellipticOp, hflux, fluxDiv, Pi.neg_apply]
  have hpair (x : Point d) :
      gradientPair B (gradVec (affine k β)) (gradVec u) x =
        inner ℝ (G x) (gradVec u x) := by
    have hb : actOnGradient B (gradVec (affine k β)) x = G x := by
      ext ⟨i, α⟩
      simpa only [actOnGradient, gradVec, flux, fluxRow, vec, PiLp.toLp_apply] using
        congrArg (fun (v : Value m) => v α) (congrFun (hflux i) x)
    simp only [gradientPair, hb]
  obtain ⟨_, _, _, heq⟩ := DomainGreen.proof Ω Ω.interior Ω.normal hd (reference Ω)
    B (affine k β) u hB ⟨univ, isOpen_univ, subset_univ _, hL.contDiffOn⟩ hu
    (Or.inl Ω.bounded)
  have hz (x : Point d) (hx : x ∈ boundary Ω) : G x = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    exact hx.2 ((interiorOpen Ω).interior_eq.symm ▸ hGΩ hs)
  have hboundary : (∫ x, inner ℝ (conormal B (Ω.normal x) (affine k β) x) (u x)
      ∂surface Ω) = 0 := by
    apply integral_eq_zero_of_ae ((ae_restrict_mem isClosed_frontier.measurableSet).mono ?_)
    intro x hx
    have hrow (i : Fin d) : fluxRow G i x = 0 := by
      ext α
      simp [fluxRow, hz x hx, vec]
    simp [conormal, hflux, hrow]
  change (∫ x, gradientPair B (gradVec (affine k β)) (gradVec u) x ∂bulk Ω) =
    (∫ x, inner ℝ (ellipticOp B (affine k β) x) (u x) ∂bulk Ω) +
      (∫ x, inner ℝ (conormal B (Ω.normal x) (affine k β) x) (u x) ∂surface Ω) at heq
  simpa only [hpair, hop, Pi.neg_apply, inner_neg_left, integral_neg, hboundary, add_zero] using heq

private theorem pairAdjoint (A : Coeff d m) (W V : FluxField d m) (x : Point d) :
    gradientPair (adjoint A) V W x = gradientPair A W V x := by
  simp only [gradientPair, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  change (∑ i : Fin d × Fin m, W x i *
      (∑ j : Fin d, ∑ β : Fin m, A x j i.1 β i.2 * V x (j, β))) =
    ∑ i : Fin d × Fin m, V x i * ∑ j : Fin d, ∑ β : Fin m, A x i.1 j i.2 β * W x (j, β)
  simp_rw [← Fintype.sum_prod_type', Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Test with the chosen smooth adjoint after subtracting its one constant.
The positive divergence source gives the negative interior pairing.
SZ16 L1813–1825 and L2036–2046. -/
public theorem comparisonDipoleGreen (Ω : Domain d) (hd : 2 ≤ d)
    (k : Fin d) (β : Fin m) {A : Coeff d m} {u ψ : Field d m} {G : FluxField d m}
    (c : Value m) (hA : SmoothCoeffNear (closure Ω.interior) A)
    (hu : SmoothNear (closure Ω.interior) u) (hψ : SmoothNear (closure Ω.interior) ψ)
    (hG : ContDiff ℝ ∞ G) (hGΩ : tsupport G ⊆ Ω.interior)
    (he : EqOn (ellipticOp A u) 0 Ω.interior)
    (heψ : EqOn (ellipticOp (adjoint A) ψ) (fluxDiv G) Ω.interior)
    (hbψ : HasBoundaryCondition .conormal (boundary Ω) Ω.normal (adjoint A) ψ 0) :
    Integrable (fun y => inner ℝ (conormal A (Ω.normal y) u y) (ψ y - c)) (surface Ω) ∧
      (∫ y, inner ℝ (conormal A (Ω.normal y) u y) (ψ y - c) ∂surface Ω) =
        -(∫ y, inner ℝ (G y) (gradVec u y) ∂bulk Ω) := by
  let w : Field d m := fun y => ψ y - c
  have hw : SmoothNear (closure Ω.interior) w := by
    obtain ⟨S, ho, hS, hs⟩ := hψ
    exact ⟨S, ho, hS, hs.sub contDiffOn_const⟩
  have hA' : SmoothCoeffNear (closure Ω.interior) (adjoint A) := fun i j α β => hA j i β α
  obtain ⟨_, _, hs, hP⟩ := DomainGreen.proof Ω Ω.interior Ω.normal hd (reference Ω)
    A u w hA hu hw (Or.inl Ω.bounded)
  obtain ⟨_, _, _, hQ⟩ := DomainGreen.proof Ω Ω.interior Ω.normal hd (reference Ω)
    (adjoint A) ψ u hA' hψ hu (Or.inl Ω.bounded)
  refine ⟨hs, ?_⟩
  change (∫ y, gradientPair A (gradVec u) (gradVec w) y ∂bulk Ω) =
    (∫ y, inner ℝ (ellipticOp A u y) (w y) ∂bulk Ω) +
      (∫ y, inner ℝ (conormal A (Ω.normal y) u y) (w y) ∂surface Ω) at hP
  change (∫ y, gradientPair (adjoint A) (gradVec ψ) (gradVec u) y ∂bulk Ω) =
    (∫ y, inner ℝ (ellipticOp (adjoint A) ψ y) (u y) ∂bulk Ω) +
      (∫ y, inner ℝ (conormal (adjoint A) (Ω.normal y) ψ y) (u y) ∂surface Ω) at hQ
  have hae : ∀ᵐ y ∂bulk Ω, y ∈ Ω.interior := ae_restrict_mem (interiorOpen Ω).measurableSet
  have hZ : (∫ y, inner ℝ (ellipticOp A u y) (w y) ∂bulk Ω) = 0 :=
    integral_eq_zero_of_ae (hae.mono fun y hy => by simp [he hy])
  have hZ' : (∫ y, inner ℝ (conormal (adjoint A) (Ω.normal y) ψ y) (u y) ∂surface Ω) = 0 :=
    integral_eq_zero_of_ae ((ae_restrict_mem isClosed_frontier.measurableSet).mono
      fun y hy => by simp [hbψ y hy])
  have hF : (∫ y, inner ℝ (ellipticOp (adjoint A) ψ y) (u y) ∂bulk Ω) =
      ∫ y, inner ℝ (fluxDiv G y) (u y) ∂bulk Ω :=
    integral_congr_ae (hae.mono fun y hy => by
      change inner ℝ (ellipticOp (adjoint A) ψ y) (u y) = inner ℝ (fluxDiv G y) (u y)
      rw [heψ hy])
  have hgrad : gradVec w =ᵐ[bulk Ω] gradVec ψ := by
    obtain ⟨S, hS, hΩ, hψS⟩ := hψ
    refine hae.mono fun y hy => ?_
    have hdiff := (hψS.contDiffAt (hS.mem_nhds (hΩ (subset_closure hy)))).differentiableAt
      (by simp)
    ext ⟨i, α⟩
    simp only [gradVec, derivCoord, vec, PiLp.toLp_apply, w,
      hdiff.hasFDerivAt.sub_const c |>.fderiv]
  have hpair : gradientPair A (gradVec u) (gradVec w) =ᵐ[bulk Ω]
      gradientPair A (gradVec u) (gradVec ψ) :=
    hgrad.mono fun y hy => congrArg (fun v => inner ℝ (actOnGradient A (gradVec u) y) v) hy
  rw [hZ, zero_add, integral_congr_ae hpair] at hP
  rw [hF, hZ', add_zero] at hQ
  simp only [pairAdjoint] at hQ
  change (∫ y, inner ℝ (conormal A (Ω.normal y) u y) (w y) ∂surface Ω) = _
  rw [← hP, hQ, dipoleTest Ω hd k β hu hG hGΩ, neg_neg]

/-- Shrink the unit-mass divergence tests inside the actual domain.
The adjoint and its constant are taken together for each test.
SZ16 L1813–1825 and L2140–2157. -/
public theorem comparisonDipolePoint (hdipole : LipSmoothDipole.Stmt)
    (Ω : Domain d) (A : Coeff d m) (ell : ℝ)
    (hd : 2 ≤ d) (hell : Elliptic ell A) (hA : SmoothCoefficients A) :
    ∃ ρ K C : ℝ, 0 < ρ ∧ 4 ≤ K ∧ 0 < C ∧
      ∀ (x : Point d) (ε w B : ℝ) (u : Field d m) (_k : Fin d) (_β : Fin m),
        x ∈ Ω.interior → 0 < ε → 0 < w → 0 ≤ B →
        SmoothNear (closure Ω.interior) u →
        EqOn (ellipticOp (oscillating A ε) u) 0 Ω.interior →
        (∀ (b : ℝ) (G : FluxField d m) (ψ : Field d m) (c : Value m),
          0 < b → b ≤ w → ContDiff ℝ ∞ G → tsupport G ⊆ Metric.ball x b →
          tsupport G ⊆ Ω.interior →
          ClassicalNeumann Ω (adjoint (oscillating A ε)) (fluxDiv G) 0 ψ →
          (∀ y ∈ closure Ω.interior, K * b ≤ dist x y →
            ‖ψ y - c‖ ≤ C * dist x y ^ (1 - (d : ℝ)) ∧
            ‖gradVec ψ y‖ ≤ C * dist x y ^ (-(d : ℝ))) →
          |∫ y, inner ℝ (conormal (oscillating A ε) (Ω.normal y) u y) (ψ y - c)
            ∂surface Ω| ≤ B) →
        ‖gradVec u x‖ ≤ B := by
  obtain ⟨ρ, K, C, hρ, hK, hC, hsolve⟩ := hdipole Ω ell A hd hell hA
  refine ⟨ρ, K, C, hρ, hK, hC, ?_⟩
  intro x ε w B u k β hx hε hw hB hu he hbound
  by_contra! hfail
  have hn : 0 < ‖gradVec u x‖ := hB.trans_lt hfail
  let e := ‖gradVec u x‖⁻¹ • gradVec u x
  have he' : ‖e‖ = 1 := by
    dsimp [e]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn.ne']
  have hei : inner ℝ e (gradVec u x) = ‖gradVec u x‖ := by
    dsimp [e]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
      inv_mul_cancel₀ hn.ne', one_mul]
  obtain ⟨U, hU, hΩ, hUs⟩ := hu
  have hgrad : ContDiffOn ℝ ∞ (gradVec u) U := by
    apply contDiffOn_euclidean.2
    rintro ⟨i, α⟩
    exact (contDiffOn_euclidean.1
      ((hUs.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const :
        ContDiffOn ℝ ∞ (derivCoord i u) U)) α
  have hgc := hgrad.continuousOn.continuousAt (hU.mem_nhds (hΩ (subset_closure hx)))
  let D := (B + ‖gradVec u x‖) / 2
  have hnear : {y | D < inner ℝ e (gradVec u y)} ∈ 𝓝 x :=
    (continuousAt_const.inner hgc).eventually (lt_mem_nhds (by
      change D < inner ℝ e (gradVec u x)
      rw [hei]
      dsimp [D]
      linarith))
  obtain ⟨s, hs, hball⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem hnear ((interiorOpen Ω).mem_nhds hx))
  let b := min s (min ρ w)
  have hb : 0 < b := lt_min hs (lt_min hρ hw)
  have hbρ : b ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
  have hbw : b ≤ w := (min_le_right _ _).trans (min_le_right _ _)
  have hball' : Metric.ball x b ⊆ {y | D < inner ℝ e (gradVec u y)} ∩ Ω.interior :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball
  let bump : ContDiffBump x := ⟨b / 4, b / 2, by positivity, by linarith⟩
  let f := bump.normed volume
  let G : FluxField d m := fun y => f y • e
  have hf : ContDiff ℝ ∞ f := bump.contDiff_normed
  have hG : ContDiff ℝ ∞ G := hf.smul contDiff_const
  have hfsub : tsupport f ⊆ Metric.ball x b := by
    rw [bump.tsupport_normed_eq (μ := volume)]
    exact Metric.closedBall_subset_ball (by change b / 2 < b; linarith)
  have hGsub : tsupport G ⊆ Metric.ball x b := by
    refine (closure_mono (show Function.support G ⊆ Function.support f from ?_)).trans hfsub
    intro y hy
    by_contra h
    exact hy (by simp [G, Function.notMem_support.mp h])
  have hGΩ : tsupport G ⊆ Ω.interior := fun y hy => (hball' (hGsub hy)).2
  obtain ⟨hLp, ψ, c, hψ, hψbound⟩ := hsolve x b ε G true (subset_closure hx)
    hb hbρ hε hG hGsub hGΩ
  change ClassicalNeumann Ω (adjoint (oscillating A ε)) (fluxDiv G) 0 ψ at hψ
  have hmass : (∫ y, f y ∂bulk Ω) = 1 := by
    rw [bulk, setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact bump.integral_normed
    · intro y hy
      exact image_eq_zero_of_notMem_tsupport (fun h => hy (hball' (hfsub h)).2)
  have hfn (y) : 0 ≤ f y := bump.nonneg_normed y
  have hnorm : normLp 1 (bulk Ω) G = 1 := by
    rw [normLp, show exponent 1 = 1 by norm_num [exponent],
      lpNorm_one_eq_integral_norm hLp.aestronglyMeasurable]
    simpa only [G, norm_smul, he', mul_one, Real.norm_of_nonneg (hfn _)] using hmass
  simp only [hnorm, mul_one] at hψbound
  have hAC : SmoothCoeffNear (closure Ω.interior) (oscillating A ε) :=
    fun i j α γ => ⟨univ, isOpen_univ, subset_univ _,
      ((hA.2 i j α γ).comp (contDiff_id.const_smul _)).contDiffOn⟩
  obtain ⟨_, hgreen⟩ := comparisonDipoleGreen Ω hd k β c hAC ⟨U, hU, hΩ, hUs⟩ hψ.1
    hG hGΩ he hψ.2.1 hψ.2.2.1
  have hupper := hbound b G ψ c hb hbw hG hGsub hGΩ hψ hψbound
  rw [hgreen, abs_neg] at hupper
  have h₁ : Integrable (fun y => D * f y) (bulk Ω) :=
    bump.integrable_normed.const_mul D |>.mono_measure Measure.restrict_le_self
  have h₂ : Integrable (fun y => inner ℝ (G y) (gradVec u y)) (bulk Ω) :=
    (((hG.continuous.continuousOn.inner (𝕜 := ℝ) hgrad.continuousOn).mono hΩ).integrableOn_compact
      Ω.bounded.isCompact_closure).mono_set subset_closure
  have hlow : (∫ y, D * f y ∂bulk Ω) ≤ ∫ y, inner ℝ (G y) (gradVec u y) ∂bulk Ω := by
    apply integral_mono_ae h₁ h₂
    apply ae_of_all
    intro y
    change D * f y ≤ inner ℝ (G y) (gradVec u y)
    rw [show G y = f y • e from rfl, real_inner_smul_left]
    by_cases h : y ∈ tsupport f
    · exact mul_comm D (f y) ▸ mul_le_mul_of_nonneg_left (hball' (hfsub h)).1.le (hfn y)
    · simp [image_eq_zero_of_notMem_tsupport h]
  rw [integral_const_mul, hmass, mul_one] at hlow
  have := hlow.trans ((le_abs_self _).trans hupper)
  dsimp [D] at this
  linarith

/-- Bound the far flat conormal by using the same adjoint and additive
constant in the commutator and in the shell estimate. SZ16 L2090–2136. -/
public theorem comparisonFarFlat (hd : 2 ≤ d) :
    ∃ C > 0, ∀ (Ω : Domain d) (A : Coeff d m) (v ψ : Field d m)
      (G : FluxField d m) (α : Point d → ℝ) (p n : Point d)
      (ε R L M N : ℝ) (c : Value m),
      ‖n‖ = 1 → 0 < ε → ε ≤ R → 0 ≤ L → 0 ≤ M → 0 ≤ N →
      let D := halfSpace n (inner ℝ p n)
      let S := Metric.ball p (2 * R) \ Metric.ball p R
      Ω.interior ⊆ D → closure Ω.interior ⊆ closure D →
      SmoothCoeffNear (closure Ω.interior) A →
      SmoothNear (closure D) v → SmoothNear (closure Ω.interior) ψ →
      ContDiff ℝ ∞ G → ContDiff ℝ ∞ α →
      EqOn α 0 (tsupport G) → EqOn (fderiv ℝ α) 0 (tsupport G) →
      EqOn (ellipticOp A v) 0 D →
      EqOn (ellipticOp (adjoint A) ψ) (fluxDiv G) Ω.interior →
      HasBoundaryCondition .conormal (boundary Ω) Ω.normal (adjoint A) ψ 0 →
      EqOn (fderiv ℝ α) 0 (Ω.interior \ S) →
      (∀ x ∈ Ω.interior ∩ S, ∀ i j γ β, |A x i j γ β| ≤ L) →
      (∀ x ∈ Ω.interior ∩ S, ‖fderiv ℝ α x‖ ≤ M / R ∧
        ‖ψ x - c‖ ≤ N * R ^ (1 - (d : ℝ)) ∧
        ‖gradVec ψ x‖ ≤ N * R ^ (-(d : ℝ))) →
      (∀ x ∈ D ∩ Metric.ball p (2 * R),
        ‖gradVec v x‖ ≤ L * min 1 (ε / inner ℝ n (p - x))) →
      Integrable (fun x => α x * inner ℝ (ψ x - c) (conormal A (Ω.normal x) v x))
        (surface Ω) ∧
      |∫ x, α x * inner ℝ (ψ x - c) (conormal A (Ω.normal x) v x) ∂surface Ω| ≤
        C * L ^ 2 * M * N * (ε / R) * Real.log (2 + R / ε) := by
  obtain ⟨C, hC, hfar⟩ := @BdryFarLayerBound.proof d m hd
  refine ⟨C, hC, ?_⟩
  intro Ω A v ψ G α p n ε R L M N c hn hε hεR hL hM hN
  dsimp only
  intro hΩ hclosure hA hv hψ hG hα hzero hd0 he heψ hbc hcut hcoef hshell hlayer
  let D := halfSpace n (inner ℝ p n)
  let E := volumeMean (D ∩ Metric.ball p (2 * R)) v
  have hv' : SmoothNear (closure Ω.interior) v := by
    obtain ⟨U, hU, hsub, h⟩ := hv
    exact ⟨U, hU, hclosure.trans hsub, h⟩
  obtain ⟨hi, _, _, heq⟩ := BdryFarCommute.proof Ω hd A v ψ G α c E hA hv' hψ hG hα
    hzero hd0 (he.mono hΩ) heψ hbc
  obtain ⟨_, _, _, hbound⟩ := hfar Ω A v ψ α p n ε R L M N c hn hε hεR hL hM hN
    hΩ hA hv hψ hα hcut hcoef hshell hlayer
  refine ⟨hi, ?_⟩
  rw [heq]
  exact (abs_sub _ _).trans hbound

/-- The exact inward graph identity gives a quadratic bound on the
primitive of the near conormal. The coefficient inside the flux is evaluated
along the whole normal segment. SZ16 L1863–1866 and L1885–1897. -/
public theorem comparisonGraphPrimitive (hflux : BdryGraphFlux.Stmt)
    (Ω : Domain d) (hd : 2 ≤ d) {p : Point d} (hp : p ∈ boundary Ω)
    {ρ H L : ℝ} (hρ : 0 < ρ) (hH : 0 ≤ H) (hL : 0 ≤ L)
    {E : Point (d - 1) →ₗᵢ[ℝ] Point d} {h : Point (d - 1) → ℝ}
    (hg : BoundaryGraph Ω.interior p (Ω.normal p) ρ E h)
    (hh : ∀ z ∈ Metric.ball 0 ρ, ‖iteratedFDeriv ℝ 2 h z‖ ≤ H)
    (Q : FluxField d m) :
    let n := Ω.normal p
    let D := halfSpace n (inner ℝ p n)
    let P := fun (z : Point (d - 1)) (t : ℝ) => p + E z - t • n
    let S := graphFluxPrimitive p n E h Q
    SmoothNear (closure D) Q → EqOn (fluxDiv Q) 0 D →
    (∀ z ∈ Metric.ball 0 ρ, normalFlux (fun _ => n) Q (P z 0) = 0) →
    (∀ x ∈ closure D, ∀ i, ‖fluxRow Q i x‖ ≤ L) →
    (∀ j, ContDiffOn ℝ ∞ (S j) (Metric.ball 0 ρ)) ∧
    ∀ z ∈ Metric.ball 0 ρ,
      (∀ j, ‖S j z‖ ≤ ((d : ℝ) * L * H / 2) * dist (P z (h z)) p ^ 2) ∧
      dioGraphJacobian h z • normalFlux Ω.normal Q (P z (h z)) =
        ∑ j, derivCoord j (S j) z := by
  dsimp only
  intro hQ hdiv hplane hbound
  let n := Ω.normal p
  let D := halfSpace n (inner ℝ p n)
  let P := fun (z : Point (d - 1)) (t : ℝ) => p + E z - t • n
  let S := graphFluxPrimitive p n E h Q
  obtain ⟨hn, _, hclose⟩ := InwardHalfSpace.proof Ω hd p hp
  obtain ⟨_, hface, hgeom⟩ := DioGraphGeometry.proof Ω p ρ H E h hp hρ hH hg hh
  obtain ⟨hsmooth, hidentity⟩ := hflux Ω hd p hp ρ E h hρ hg Q hQ hdiv hplane
  refine ⟨hsmooth, fun z hz => ⟨?_, (hidentity z hz).2⟩⟩
  have ho : inner ℝ (E z) n = 0 := by
    have hmem : E z ∈ LinearMap.range E.toLinearMap := ⟨z, rfl⟩
    change E z ∈ (LinearMap.range E.toLinearMap : Set (Point d)) at hmem
    rw [hg.2.1] at hmem
    exact hmem
  change ‖n‖ = 1 at hn
  have hinner (t : ℝ) : inner ℝ (P z t) n = inner ℝ p n - t := by
    simp [P, inner_sub_left, inner_add_left, real_inner_smul_left,
      ho, hn]
  have hheight : 0 ≤ h z := by
    have hy := hface ⟨z, hz, rfl⟩
    have hy' : inner ℝ (P z (h z)) n ≤ inner ℝ p n := hclose (frontier_subset_closure hy)
    rw [hinner] at hy'
    linarith
  have hquad : h z ≤ H * ‖z‖ ^ 2 / 2 := by
    have ht := (hgeom z hz 1 one_pos).1
    simp only [inv_one, one_smul, mul_one, dioGraphPoint] at ht
    change ‖p + E z - h z • n - (p + E z)‖ ≤ _ at ht
    rw [show p + E z - h z • n - (p + E z) = -(h z • n) by abel,
      norm_neg, norm_smul, Real.norm_of_nonneg hheight, hn, mul_one] at ht
    exact ht
  have hdist : ‖z‖ ^ 2 ≤ dist (P z (h z)) p ^ 2 := by
    rw [dist_eq_norm, show P z (h z) - p = E z - h z • n by dsimp [P]; abel,
      norm_sub_sq_real, real_inner_smul_right, ho, mul_zero, E.norm_map]
    linarith [sq_nonneg ‖h z • n‖]
  have hseg (t : ℝ) (ht : 0 ≤ t) : P z t ∈ closure D := by
    have hc : Continuous (P z) := continuous_const.sub (continuous_id.smul continuous_const)
    have hsub : P z '' Ioi (0 : ℝ) ⊆ D := by
      rintro y ⟨s, hs, rfl⟩
      change inner ℝ (P z s) n < inner ℝ p n
      rw [hinner]
      exact sub_lt_self _ hs
    have ht' : t ∈ closure (Ioi (0 : ℝ)) := by rw [closure_Ioi]; exact ht
    exact closure_mono hsub (mem_closure_image hc.continuousAt ht')
  intro j
  have hco (i : Fin d) : ‖E (basis j) i‖ ≤ 1 := calc
    _ ≤ ‖E (basis j)‖ := PiLp.norm_apply_le _ _
    _ = 1 := by rw [E.norm_map]; simp [basis]
  have he (t : ℝ) (ht : t ∈ uIoc 0 (h z)) :
      ‖∑ i, E (basis j) i • fluxRow Q i (P z t)‖ ≤ (d : ℝ) * L := by
    have ht' : 0 ≤ t := by
      rw [uIoc_of_le hheight] at ht
      exact ht.1.le
    calc
      _ ≤ ∑ i : Fin d, ‖E (basis j) i • fluxRow Q i (P z t)‖ := norm_sum_le ..
      _ ≤ ∑ _i : Fin d, L := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul]
        exact (mul_le_mul (hco i) (hbound _ (hseg t ht') i) (norm_nonneg _) zero_le_one).trans_eq
          (one_mul L)
      _ = _ := by simp
  change ‖S j z‖ ≤ _
  calc
    _ ≤ (d : ℝ) * L * |h z - 0| := intervalIntegral.norm_integral_le_of_norm_le_const he
    _ = ((d : ℝ) * L) * h z := by rw [sub_zero, abs_of_nonneg hheight]
    _ ≤ ((d : ℝ) * L) * (H * ‖z‖ ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left hquad (by positivity)
    _ = ((d : ℝ) * L * H / 2) * ‖z‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hdist (by positivity)

/-- Integrate the supported near conormal in graph coordinates and move
the derivative to the cutoff times the shifted adjoint. SZ16 L1936–1951 and
L1976–2004. -/
public theorem comparisonNearPair (Ω : Domain d) (hd : 2 ≤ d) (p : Point d)
    {ρ : ℝ} (hρ : 0 < ρ) (E : Point (d - 1) →ₗᵢ[ℝ] Point d)
    (h : Point (d - 1) → ℝ) (hg : BoundaryGraph Ω.interior p (Ω.normal p) ρ E h)
    (Q : FluxField d m) (w : Field d m) :
    let γ := dioGraphPoint p (Ω.normal p) E h
    let U := Metric.ball (0 : Point (d - 1)) ρ
    let S := graphFluxPrimitive p (Ω.normal p) E h Q
    let φ := w ∘ γ
    let F := fun y => inner ℝ (normalFlux Ω.normal Q y) (w y)
    Integrable F (surface Ω) →
    (∀ y ∈ boundary Ω, y ∉ γ '' U → F y = 0) →
    (∀ j, ContDiffOn ℝ ∞ (S j) U) →
    ContDiffOn ℝ ∞ φ U → tsupport φ ⊆ U → HasCompactSupport φ →
    (∀ z ∈ U, dioGraphJacobian h z • normalFlux Ω.normal Q (γ z) =
      ∑ j, derivCoord j (S j) z) →
    (∫ y, F y ∂surface Ω) = -∑ j, ∫ z, inner ℝ (S j z) (derivCoord j φ z) := by
  dsimp only
  intro hF hzero hS hφ hsub hc hidentity
  let γ := dioGraphPoint p (Ω.normal p) E h
  let U := Metric.ball (0 : Point (d - 1)) ρ
  let S := graphFluxPrimitive p (Ω.normal p) E h Q
  let φ := w ∘ γ
  let F := fun y => inner ℝ (normalFlux Ω.normal Q y) (w y)
  let a := fun j z => inner ℝ (derivCoord j (S j) z) (φ z)
  let b := fun j z => inner ℝ (S j z) (derivCoord j φ z)
  have hi (j) : Integrable (a j) ∧ Integrable (b j) ∧ (∫ z, a j z) = -(∫ z, b j z) :=
    comparisonGraphIntegrationByParts Metric.isOpen_ball (hS j) hφ hsub hc (basis j)
  have hpoint (z : Point (d - 1)) (hz : z ∈ U) :
      dioGraphJacobian h z * F (γ z) = ∑ j, a j z := by
    change dioGraphJacobian h z * inner ℝ (normalFlux Ω.normal Q (γ z)) (φ z) = _
    rw [← real_inner_smul_left, hidentity z hz, sum_inner]
  have hza (z : Point (d - 1)) (hz : z ∉ U) : (∑ j, a j z) = 0 := by
    have hφz : φ z = 0 := image_eq_zero_of_notMem_tsupport fun hw => hz (hsub hw)
    simp [a, hφz]
  change (∫ y, F y ∂surface Ω) = -∑ j, ∫ z, b j z
  calc
    _ = ∫ z in U, dioGraphJacobian h z * F (γ z) :=
      comparisonGraphPullback Ω hd p hρ E h hg F hF hzero
    _ = ∫ z in U, ∑ j, a j z := setIntegral_congr_fun Metric.isOpen_ball.measurableSet hpoint
    _ = ∫ z, ∑ j, a j z := setIntegral_eq_integral_of_forall_compl_eq_zero hza
    _ = ∑ j, ∫ z, a j z := integral_finsetSum _ fun j _ => (hi j).1
    _ = _ := by simp only [(hi _).2.2, Finset.sum_neg_distrib]

/-- The derivative of the near test is supported on the chart and dominated
by the dipole kernel. The graph primitive has a quadratic zero at the
tangent center. SZ16 L1982–2017. -/
public theorem comparisonNearBound (Ω : Domain d) (hd : 2 ≤ d)
    (p x : Point d) (hp : p ∈ boundary Ω) {ρ s R r A H M L : ℝ}
    (hρ : 0 < ρ) (hs : 0 < s) (hR : 0 < R) (hRρ : 2 * R < ρ)
    (hr : 0 ≤ r) (hrR : r ≤ R) (hxp : dist x p ≤ 2 * r)
    (hA : 0 ≤ A) (hH : 0 ≤ H) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (E : Point (d - 1) →ₗᵢ[ℝ] Point d) (h : Point (d - 1) → ℝ)
    (hg : BoundaryGraph Ω.interior p (Ω.normal p) ρ E h)
    (hh₂ : ∀ z ∈ Metric.ball 0 ρ, ‖iteratedFDeriv ℝ 2 h z‖ ≤ H)
    (hh₁ : ∀ z ∈ Metric.ball 0 ρ, ‖fderiv ℝ h z‖ ≤ M)
    (hflux : BdryGraphFlux.Stmt) (Q : FluxField d m) (w : Field d m)
    (hw : SmoothNear (boundary Ω) w)
    (hwsub : tsupport w ⊆ Metric.ball p (2 * R))
    (hfar : ∀ y ∈ boundary Ω, s ≤ dist x y)
    (hball : ∀ t > 0, surface Ω (Metric.ball x t) ≤ ENNReal.ofReal (A * t ^ (d - 1)))
    (hwgrad : ∀ y ∈ boundary Ω, ‖gradVec w y‖ ≤ L * (dist x y ^ d)⁻¹)
    (hQ : SmoothNear (closure (halfSpace (Ω.normal p) (inner ℝ p (Ω.normal p)))) Q)
    (hQdiv : EqOn (fluxDiv Q) 0 (halfSpace (Ω.normal p) (inner ℝ p (Ω.normal p))))
    (hQplane : ∀ z ∈ Metric.ball 0 ρ,
      normalFlux (fun _ => Ω.normal p) Q (p + E z - (0 : ℝ) • Ω.normal p) = 0)
    (B : ℝ) (hB : 0 ≤ B)
    (hQbound : ∀ y ∈ closure (halfSpace (Ω.normal p) (inner ℝ p (Ω.normal p))),
      ∀ i, ‖fluxRow Q i y‖ ≤ B)
    (hi : Integrable (fun y => inner ℝ (normalFlux Ω.normal Q y) (w y)) (surface Ω)) :
    |∫ y, inner ℝ (normalFlux Ω.normal Q y) (w y) ∂surface Ω| ≤
      (d - 1 : ℕ) * (((d : ℝ) * B * H / 2) * L * (1 + M)) *
        ((8 * (2 : ℝ) ^ d * A) * (r ^ 2 / s + R)) := by
  let γ := dioGraphPoint p (Ω.normal p) E h
  let U := Metric.ball (0 : Point (d - 1)) ρ
  let n := Ω.normal p
  let S := graphFluxPrimitive p n E h Q
  let φ := w ∘ γ
  let F := fun y => (Metric.ball p (2 * R) ∩ (Metric.ball x s)ᶜ).indicator
    (fun y => dist y p ^ 2 / dist x y ^ d) y
  let C := ((d : ℝ) * B * H / 2) * L * (1 + M)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨hcover, hface, _⟩ := DioGraphGeometry.proof Ω p ρ H E h hp hρ hH hg hh₂
  obtain ⟨hS, hidentity⟩ := comparisonGraphPrimitive hflux Ω hd hp hρ hH hB hg hh₂ Q
    hQ hQdiv hQplane hQbound
  have hn : ‖n‖ = 1 := hg.1
  have hγ (z : Point (d - 1)) : ‖z‖ ≤ dist (γ z) p := by
    have ho : inner ℝ (E z) n = 0 := by
      have hmem : E z ∈ (LinearMap.range E.toLinearMap : Set (Point d)) := ⟨z, rfl⟩
      rw [hg.2.1] at hmem
      exact hmem
    apply (sq_le_sq₀ (norm_nonneg _) dist_nonneg).1
    rw [dist_eq_norm, show γ z - p = E z - h z • n by dsimp [γ, dioGraphPoint]; abel,
      norm_sub_sq_real, real_inner_smul_right, ho, mul_zero, E.norm_map]
    linarith [sq_nonneg ‖h z • n‖]
  have hγsmooth : ContDiff ℝ ∞ γ :=
    (contDiff_const.add E.toContinuousLinearMap.contDiff).sub (hg.2.2.1.smul_const n)
  have hφ : ContDiffOn ℝ ∞ φ U := by
    obtain ⟨V, hV, hv, hwV⟩ := hw
    exact hwV.comp hγsmooth.contDiffOn (fun z hz => hv (hface ⟨z, hz, rfl⟩))
  have hφsub : tsupport φ ⊆ Metric.closedBall 0 (2 * R) := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro z hz
    have hz' : γ z ∈ tsupport w := subset_tsupport _ hz
    exact Metric.mem_closedBall.2 (by
      rw [dist_zero_right]
      exact (hγ z).trans (Metric.mem_ball.1 (hwsub hz')).le)
  have hsub : tsupport φ ⊆ U := hφsub.trans (Metric.closedBall_subset_ball hRρ)
  have hc : HasCompactSupport φ :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hφsub
  have hzero (y : Point d) (hy : y ∈ boundary Ω) (hy' : y ∉ γ '' U) :
      inner ℝ (normalFlux Ω.normal Q y) (w y) = 0 := by
    have hyw : y ∉ tsupport w := by
      intro hmem
      exact hy' (image_mono (Metric.ball_subset_ball hRρ.le)
        ((hcover (2 * R) (by positivity) hRρ.le) ⟨hy, hwsub hmem⟩))
    rw [image_eq_zero_of_notMem_tsupport hyw, inner_zero_right]
  have hpair := comparisonNearPair Ω hd p hρ E h hg Q w hi hzero hS hφ hsub hc
    (fun z hz => (hidentity z hz).2)
  obtain ⟨hFm, hF0, hFi, hFle⟩ := comparisonNearEnvelope hd (surface Ω) x p s R r A hs hR
    hr hA hxp hrR hball
  have hb (j : Fin (d - 1)) (z : Point (d - 1)) (hz : z ∈ U) :
      |inner ℝ (S j z) (derivCoord j φ z)| ≤ C * F (γ z) := by
    by_cases hmem : γ z ∈ tsupport w
    · have hy := hface ⟨z, hz, rfl⟩
      have hy' : γ z ∈ (Metric.ball x s)ᶜ :=
        fun h => (not_lt_of_ge (hfar (γ z) hy)) (by simpa [dist_comm] using Metric.mem_ball.1 h)
      have hFz : F (γ z) = dist (γ z) p ^ 2 / dist x (γ z) ^ d :=
        indicator_of_mem (show γ z ∈ Metric.ball p (2 * R) ∩ (Metric.ball x s)ᶜ from
          ⟨hwsub hmem, hy'⟩) _
      have hDγ : fderiv ℝ γ z (basis j) =
          E (basis j) - (fderiv ℝ h z (basis j)) • n := by
        have hdγ := ((E.toContinuousLinearMap.hasFDerivAt.const_add p).sub
          (((hg.2.2.1.differentiable (by simp) z).hasFDerivAt).smul_const n)).fderiv
        exact congrArg (fun L : Point (d - 1) →L[ℝ] Point d => L (basis j)) hdγ
      have hjnorm : ‖(basis j : Point (d - 1))‖ = 1 := by simp [basis]
      have hDγnorm : ‖fderiv ℝ γ z (basis j)‖ ≤ 1 + M := by
        rw [hDγ]
        refine (norm_sub_le _ _).trans ?_
        rw [E.norm_map, hjnorm, norm_smul, hn, mul_one]
        exact add_le_add_right (((fderiv ℝ h z).le_opNorm (basis j)).trans (by
          rw [hjnorm, mul_one]
          exact hh₁ z hz)) _
      have hwD : DifferentiableAt ℝ w (γ z) := by
        obtain ⟨V, hV, hv, hwV⟩ := hw
        exact (hwV.contDiffAt (hV.mem_nhds (hv hy))).differentiableAt (by simp)
      have hder : derivCoord j φ z = fderiv ℝ w (γ z) (fderiv ℝ γ z (basis j)) := by
        exact congrArg (fun L : Point (d - 1) →L[ℝ] Value m => L (basis j))
          (hwD.hasFDerivAt.comp z (hγsmooth.differentiable (by simp) z).hasFDerivAt).fderiv
      have hderle : ‖derivCoord j φ z‖ ≤ (1 + M) * (L * (dist x (γ z) ^ d)⁻¹) := by
        rw [hder]
        exact (comparisonStackNorm (fderiv ℝ w (γ z)) _).trans
          (mul_le_mul hDγnorm (hwgrad (γ z) hy) (norm_nonneg _) (by positivity))
      calc
        _ ≤ ‖S j z‖ * ‖derivCoord j φ z‖ := abs_real_inner_le_norm _ _
        _ ≤ ((d : ℝ) * B * H / 2 * dist (γ z) p ^ 2) *
            ((1 + M) * (L * (dist x (γ z) ^ d)⁻¹)) :=
          mul_le_mul ((hidentity z hz).1 j) hderle (norm_nonneg _) (by positivity)
        _ = _ := by rw [hFz]; dsimp [C]; ring
    · have he : φ =ᶠ[𝓝 z] (0 : Field (d - 1) m) := by
        filter_upwards [hγsmooth.continuous.continuousAt.preimage_mem_nhds
          ((isClosed_tsupport w).isOpen_compl.mem_nhds hmem)] with a ha
        exact image_eq_zero_of_notMem_tsupport (f := w) (x := γ a) ha
      have hz0 : derivCoord j φ z = 0 := by rw [derivCoord, he.fderiv_eq]; simp
      rw [hz0, inner_zero_right, abs_zero]
      exact mul_nonneg hC (hF0 _)
  have hterms (j : Fin (d - 1)) :
      |∫ z, inner ℝ (S j z) (derivCoord j φ z)| ≤ C * ∫ y, F y ∂surface Ω :=
    comparisonGraphTerm Ω hd p hρ E h hg F hFm hFi hF0 C hC (S j) φ j (hS j)
      hφ hsub hc (hb j)
  rw [hpair, abs_neg]
  calc
    _ ≤ ∑ j, |∫ z, inner ℝ (S j z) (derivCoord j φ z)| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _j : Fin (d - 1), C * ∫ y, F y ∂surface Ω := Finset.sum_le_sum fun j _ => hterms j
    _ = (d - 1 : ℕ) * (C * ∫ y, F y ∂surface Ω) := by simp
    _ ≤ _ := by
      change (↑(d - 1) : ℝ) * (C * ∫ y, F y ∂surface Ω) ≤
        (↑(d - 1) : ℝ) * C * ((8 * (2 : ℝ) ^ d * A) * (r ^ 2 / s + R))
      rw [mul_assoc (↑(d - 1) : ℝ) C]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hFle hC) (Nat.cast_nonneg _)

private theorem planeFrontier {n y : Point d} {a : ℝ}
    (hn : ‖n‖ = 1) (hy : inner ℝ y n = a) : y ∈ frontier (halfSpace n a) := by
  have ho : IsOpen (halfSpace n a) := isOpen_lt (continuous_id.inner continuous_const) continuous_const
  rw [frontier, ho.interior_eq]
  refine ⟨?_, ?_⟩
  · have hsub : (fun t : ℝ => y - t • n) '' Ioi (0 : ℝ) ⊆ halfSpace n a := by
      rintro z ⟨t, ht, rfl⟩
      change inner ℝ (y - t • n) n < a
      simpa [inner_sub_left, real_inner_smul_left, hy, hn] using (show 0 < t from ht)
    have ht : (0 : ℝ) ∈ closure (Ioi 0) := by rw [closure_Ioi]; exact le_rfl
    simpa using closure_mono hsub (mem_closure_image
      (continuous_const.sub (continuous_id.smul continuous_const)).continuousAt ht)
  · change ¬ inner ℝ y n < a
    rw [hy]
    exact lt_irrefl _

/-- Interior comparison on the microscopic cap. SZ16 L1813–1847,
L1936–2033, L2058–2157 and L2222–2269. -/
public theorem BdryNeumannInteriorComparison.of_inputs (hgraph : BdryGraphFlux.Stmt)
    (hdipole : LipSmoothDipole.Stmt) : BdryNeumannInteriorComparison.Stmt := by
  intro d m Ω A ell M χ H Φ hd hell hA hχ hΦ hM
  obtain ⟨L, hL, hcoef, hpot, hML, hQ⟩ := comparisonUniformFlux hA hΦ M hM
  obtain ⟨P, hP, hball⟩ := DomainSurfaceBall.proof Ω hd
  obtain ⟨ρ, J, hρ, _, hJ, hcharts⟩ := DomainClassCharts.proof Ω hd
  obtain ⟨Mcut, hMcut, hcut⟩ := comparisonCutoff d
  obtain ⟨_, K, N, _, hK, hN, hpoint⟩ := comparisonDipolePoint hdipole Ω A ell hd hell hA
  obtain ⟨Cf, hCf, hfarflat⟩ := @comparisonFarFlat d m hd
  let Cw := N * (1 + 3 * Real.sqrt d * Mcut)
  let Cn := (d - 1 : ℕ) * (((d : ℝ) * L * J 2 / 2) * Cw * (1 + J 1)) *
    (8 * (2 : ℝ) ^ d * P)
  let Cc := (d : ℝ) ^ 2 * L * Cw * ((2 : ℝ) ^ d * P) * 2
  let Ns := N * (2 : ℝ) ^ d
  let Cs := Cf * L ^ 2 * Mcut * Ns
  let cl := 1 + Real.log 16 / Real.log 2
  let C := 1 + Cn * (1 + 16 / Real.log 2) + Cc * (1 / Real.log 2) + Cs * cl
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hJ1 := hJ 1
  have hJ2 := hJ 2
  have hCn : 0 ≤ Cn := by dsimp [Cn, Cw]; positivity
  have hCc : 0 ≤ Cc := by dsimp [Cc, Cw]; positivity
  have hCs : 0 ≤ Cs := by dsimp [Cs, Ns]; positivity
  have hcl : 0 ≤ cl := by dsimp [cl]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  let ε₀ := (ρ / 64) ^ 2
  refine ⟨C, hC, ε₀, by dsimp [ε₀]; positivity, ?_⟩
  intro ε U V p r hε hε1 hε0 her hrs hp hU
  dsimp only
  intro hV q hq x hx k β
  let n := Ω.normal p
  let D := halfSpace n (inner ℝ p n)
  let v := V k β
  let Y := bdryRemainder χ U ε k β
  let z := Y - v
  let Q := flatTotalDefect A H χ ε k β v
  let a := oscillating A ε
  let δ := bdryDepth Ω x
  let R := 16 * Real.sqrt ε
  have hR : 0 < R := by dsimp [R]; positivity
  have hsr : Real.sqrt ε ≤ ρ / 64 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
    rw [Real.sq_sqrt hε.le]
    exact hε0
  have hRρ : 2 * R < ρ := by dsimp [R]; linarith
  have hεR : ε ≤ R := by dsimp [R]; linarith
  have hr : 0 ≤ r := hε.le.trans her
  have hrR : r ≤ R := by dsimp [R]; linarith
  have hxp : dist x p ≤ 2 * r := by
    linarith [dist_triangle x q p, Metric.mem_ball.1 hx.2, Metric.mem_ball.1 hq.2]
  have hxpR : dist x p ≤ R / 8 := by dsimp [R]; linarith
  have hδ : 0 < δ := by
    apply (isClosed_frontier.notMem_iff_infDist_pos ⟨p, hp⟩).1
    intro h
    exact h.2 ((interiorOpen Ω).interior_eq.symm ▸ hx.1)
  have hsface (y : Point d) (hy : y ∈ boundary Ω) : δ ≤ dist x y :=
    Metric.infDist_le_dist_of_mem hy
  obtain ⟨hn, hΩD, _⟩ := InwardHalfSpace.proof Ω hd p hp
  have hclosure : closure Ω.interior ⊆ closure D := closure_mono hΩD
  obtain ⟨hv, hveq, hvplane, hjet, hdecay⟩ := hV k β
  have hv' : SmoothNear (closure Ω.interior) v := by
    obtain ⟨S, hS, hsub, hs⟩ := hv
    exact ⟨S, hS, hclosure.trans hsub, hs⟩
  obtain ⟨hz, hzeq, hzbc, hYbc⟩ := comparisonColumn hε hA hχ hU k β v hv' (hveq.mono hΩD)
  obtain ⟨hQs, hQdiv⟩ := comparisonFlatDefect (H := H) hε hA hχ k β v D hv hveq
  have hvbound (y : Point d) (hy : y ∈ closure D) : ‖gradVec v y‖ ≤ M := by
    simpa using hjet 0 (by omega) y hy
  have hQbound (y : Point d) (hy : y ∈ closure D) (i : Fin d) : ‖fluxRow Q i y‖ ≤ L :=
    hQ v ε k β y (hvbound y hy) i
  obtain ⟨E, h, hg, hj⟩ := hcharts Ω.interior Ω.normal (reference Ω) p hp
  have hplane (y : Point (d - 1)) (_ : y ∈ Metric.ball 0 ρ) :
      normalFlux (fun _ => n) Q (p + E y - (0 : ℝ) • n) = 0 := by
    have ho : inner ℝ (E y) n = 0 := by
      have hmem : E y ∈ (LinearMap.range E.toLinearMap : Set (Point d)) := ⟨y, rfl⟩
      rw [hg.2.1] at hmem
      exact hmem
    change inner ℝ (E y) (Ω.normal p) = 0 at ho
    exact hvplane (planeFrontier hn (by simp [inner_add_left, ho]))
  have hballs (t : ℝ) (ht : 0 < t) : surface Ω (Metric.ball x t) ≤ ENNReal.ofReal (P * t ^ (d - 1)) :=
    hball Ω.interior Ω.normal (reference Ω) x t ht
  obtain ⟨η, hη, hηbd, hηone, hηsupp, hηder⟩ := hcut p R hR
  let α : Point d → ℝ := fun y => 1 - η y
  have hα : ContDiff ℝ ∞ α := contDiff_const.sub hη
  have hαder (y : Point d) : fderiv ℝ α y = -fderiv ℝ η y :=
    ((hη.differentiable (by simp) y).hasFDerivAt.const_sub 1).fderiv
  have hAC : SmoothCoeffNear (closure Ω.interior) a :=
    fun i j β γ => ⟨univ, isOpen_univ, subset_univ _,
      ((hA.2 i j β γ).comp (contDiff_id.const_smul _)).contDiffOn⟩
  have hK' : 0 < K := by linarith
  let w := min (δ / K) (R / (4 * K))
  have hw : 0 < w := lt_min (div_pos hδ hK') (div_pos hR (by positivity))
  let B := C * (Real.sqrt ε * bdryLog ε + r ^ 2 / δ)
  have hlogε : Real.log 2 ≤ bdryLog ε := Real.log_le_log (by norm_num) (by
    change 2 ≤ 2 + ε⁻¹
    linarith [inv_pos.mpr hε])
  have hlogε0 : 0 ≤ bdryLog ε := hlog.le.trans hlogε
  have hB : 0 ≤ B := by dsimp [B]; positivity
  apply hpoint x ε w B z k β hx.1 hε hw hB hz hzeq
  intro b G ψ c hb hbw hG hGb hGΩ hψ hψbd
  have hbδ : K * b ≤ δ := by
    have h := hbw.trans (min_le_left _ _)
    rw [le_div_iff₀ hK'] at h
    linarith
  have hbR : K * b ≤ R / 4 := by
    have h := hbw.trans (min_le_right _ _)
    rw [le_div_iff₀ (show 0 < 4 * K by positivity)] at h
    linarith
  have hbR' : b ≤ R / 4 := by nlinarith
  have hGinner : tsupport G ⊆ Metric.ball p R := by
    intro y hy
    apply Metric.mem_ball.2
    linarith [Metric.mem_ball.1 (hGb hy), dist_triangle y x p]
  have hαzero : EqOn α 0 (tsupport G) := by
    intro y hy
    simp [α, hηone (Metric.ball_subset_closedBall (hGinner hy))]
  have hαzero' : EqOn (fderiv ℝ α) 0 (tsupport G) := by
    intro y hy
    change fderiv ℝ α y = 0
    rw [hαder, hηder (Or.inl (hGinner hy)), Pi.zero_apply, neg_zero]
  let wp : Field d m := fun y => η y • (ψ y - c)
  let wf : Field d m := fun y => α y • (ψ y - c)
  obtain ⟨S, hS, hsub, hψS⟩ := hψ.1
  have hwp : SmoothNear (closure Ω.interior) wp :=
    ⟨S, hS, hsub, hη.contDiffOn.smul (hψS.sub contDiffOn_const)⟩
  have hwf : SmoothNear (boundary Ω) wf :=
    ⟨S, hS, frontier_subset_closure.trans hsub, hα.contDiffOn.smul (hψS.sub contDiffOn_const)⟩
  have hwpface : SmoothNear (boundary Ω) wp :=
    ⟨S, hS, frontier_subset_closure.trans hsub, hη.contDiffOn.smul (hψS.sub contDiffOn_const)⟩
  have hwpgrad (y : Point d) (hy : y ∈ boundary Ω) :
      ‖gradVec wp y‖ ≤ Cw * (dist x y ^ d)⁻¹ := by
    have hbd := hψbd y (frontier_subset_closure hy) (hbδ.trans (hsface y hy))
    exact comparisonCutoffKernel hR hMcut.le hN.le (by linarith) (hδ.trans_le (hsface y hy))
      (hη.differentiable (by simp) y)
      ((hψS.contDiffAt (hS.mem_nhds (hsub (frontier_subset_closure hy)))).differentiableAt (by simp))
      c (by rw [abs_of_nonneg (hηbd y).1.1]; exact (hηbd y).1.2) (hηbd y).2
      (fun hy => hηder (Or.inr hy)) hbd.1 hbd.2
  have hwfgrad (y : Point d) (hy : y ∈ boundary Ω) (_ : y ∉ Metric.ball x (R / 2)) :
      ‖gradVec wf y‖ ≤ Cw * (dist x y ^ d)⁻¹ := by
    have hbd := hψbd y (frontier_subset_closure hy) (hbδ.trans (hsface y hy))
    refine comparisonCutoffKernel (p := p) (x := x) (y := y) hR hMcut.le hN.le (by linarith) (hδ.trans_le (hsface y hy))
      (hα.differentiable (by simp) y)
      ((hψS.contDiffAt (hS.mem_nhds (hsub (frontier_subset_closure hy)))).differentiableAt (by simp))
      c ?_ ?_ ?_ hbd.1 hbd.2
    · change |1 - η y| ≤ 1
      rw [abs_of_nonneg (sub_nonneg.mpr (hηbd y).1.2)]
      linarith [(hηbd y).1.1]
    · rw [hαder, norm_neg]
      exact (hηbd y).2
    · intro hy
      rw [hαder, hηder (Or.inr hy), Pi.zero_apply, neg_zero]
  have hwfzero (y : Point d) (hy : y ∈ boundary Ω ∩ Metric.ball x (R / 2)) :
      fderiv ℝ wf y = 0 := by
    have hy' : y ∈ Metric.ball p R := Metric.mem_ball.2 (by
      linarith [Metric.mem_ball.1 hy.2, dist_triangle y x p])
    have he : wf =ᶠ[𝓝 y] (0 : Field d m) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy'] with z hz'
      simp [wf, α, hηone (Metric.ball_subset_closedBall hz')]
    rw [he.fderiv_eq]
    simp
  obtain ⟨_, _, hiNear, _⟩ := DomainGreen.proof Ω Ω.interior Ω.normal hd (reference Ω)
    a z wp hAC hz hwp (Or.inl Ω.bounded)
  have hiNear' : Integrable (fun y => inner ℝ (normalFlux Ω.normal Q y) (wp y)) (surface Ω) := by
    have hi := hiNear.neg
    apply hi.congr
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with y hy
    change -inner ℝ (conormal a (Ω.normal y) z y) (wp y) = _
    rw [hzbc y hy, inner_neg_left, neg_neg]
  have hnear := comparisonNearBound Ω hd p x hp hρ hδ hR hRρ hr hrR hxp hP.le
    (hJ 2) (hJ 1) (by dsimp [Cw]; positivity) E h hg (hj 2)
    (fun z hz => by simpa using hj 1 z hz) hgraph Q wp hwpface
    ((tsupport_smul_subset_left η (fun y => ψ y - c)).trans hηsupp) hsface hballs hwpgrad
    hQs hQdiv hplane L hL.le hQbound hiNear'
  obtain ⟨hic, hfarC⟩ := comparisonFarCell Ω hd hΦ k β wf x ε (R / 2) P L Cw hε
    (half_pos hR) hP.le hL.le (by dsimp [Cw]; positivity) hwf hballs
    (fun i j z => hpot z i j k β) hwfgrad hwfzero
  have hcutzero : EqOn (fderiv ℝ α) 0
      (Ω.interior \ (Metric.ball p (2 * R) \ Metric.ball p R)) := by
    intro y hy
    change fderiv ℝ α y = 0
    rw [hαder, hηder ?_, Pi.zero_apply, neg_zero]
    by_cases h : y ∈ Metric.ball p R
    · exact Or.inl h
    · exact Or.inr (fun hy' => hy.2 ⟨hy', h⟩)
  have hshell (y : Point d) (hy : y ∈ Ω.interior ∩
      (Metric.ball p (2 * R) \ Metric.ball p R)) :
      ‖fderiv ℝ α y‖ ≤ Mcut / R ∧
      ‖ψ y - c‖ ≤ Ns * R ^ (1 - (d : ℝ)) ∧
      ‖gradVec ψ y‖ ≤ Ns * R ^ (-(d : ℝ)) := by
    have hyR : R ≤ dist y p := le_of_not_gt hy.2.2
    have hyx : R / 2 ≤ dist x y := by linarith [dist_triangle y x p, dist_comm y x]
    have hbd := hψbd y (subset_closure hy.1) (by linarith)
    obtain ⟨hv', hg'⟩ := comparisonShellPower d hd hR hyx
    refine ⟨by rw [hαder, norm_neg]; exact (hηbd y).2, ?_, ?_⟩
    · exact hbd.1.trans (by dsimp [Ns]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hv' hN.le)
    · exact hbd.2.trans (by dsimp [Ns]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hg' hN.le)
  have hlayer (y : Point d) (hy : y ∈ D ∩ Metric.ball p (2 * R)) :
      ‖gradVec v y‖ ≤ L * min 1 (ε / inner ℝ n (p - y)) := by
    have hdepth : 0 < inner ℝ n (p - y) := by
      have h := hy.1
      change inner ℝ y n < inner ℝ p n at h
      rw [real_inner_comm, inner_sub_left]
      linarith
    rw [mul_min_of_nonneg _ _ hL.le, mul_one]
    exact le_min ((hvbound y (subset_closure hy.1)).trans hML)
      ((hdecay y hy.1).trans (mul_le_mul_of_nonneg_right hML (by positivity)))
  obtain ⟨hif, hfarF⟩ := hfarflat Ω a v ψ G α p n ε R L Mcut Ns c hn hε hεR hL.le
    hMcut.le (by dsimp [Ns]; positivity) hΩD hclosure hAC hv ⟨S,hS,hsub,hψS⟩
    hG hα hαzero hαzero' hveq hψ.2.1 hψ.2.2.1 hcutzero
    (fun y _ i j β γ => hcoef _ i j β γ) hshell hlayer
  let fn := fun y => inner ℝ (normalFlux Ω.normal Q y) (wp y)
  let fc := fun y => inner ℝ (-∑ i, Ω.normal y i • fluxDefect A H χ i k β (ε⁻¹ • y)) (wf y)
  let ff := fun y => α y * inner ℝ (ψ y - c) (conormal a (Ω.normal y) v y)
  have hsplit : (∫ y, inner ℝ (conormal a (Ω.normal y) z y) (ψ y - c) ∂surface Ω) =
      -(∫ y, fn y ∂surface Ω) + (∫ y, fc y ∂surface Ω) - ∫ y, ff y ∂surface Ω := by
    have hnI : Integrable (fun y => -fn y) (surface Ω) := hiNear'.neg
    have hcI : Integrable fc (surface Ω) := hic
    have hfI : Integrable ff (surface Ω) := hif
    have haddI : Integrable (fun y => -fn y + fc y) (surface Ω) := hnI.add hcI
    rw [← integral_neg, ← integral_add hnI hcI, ← integral_sub haddI hfI]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with y hy
    have hrow (i : Fin d) : fluxRow Q i y =
        fluxDefect A H χ i k β (ε⁻¹ • y) + flux a v i y := by ext γ; rfl
    change inner ℝ (conormal a (Ω.normal y) z y) (ψ y - c) = -fn y + fc y - ff y
    rw [hzbc y hy]
    change inner ℝ (-normalFlux Ω.normal Q y) (ψ y - c) = _
    simp only [fn, fc, ff, wp, wf, normalFlux, hrow, smul_add, Finset.sum_add_distrib,
      conormal, inner_neg_left, inner_add_left, real_inner_smul_right, α]
    rw [real_inner_comm (ψ y - c) (∑ i, Ω.normal y i • flux a v i y)]
    ring
  rw [hsplit]
  have hn' : |∫ y, fn y ∂surface Ω| ≤ Cn * (r ^ 2 / δ + R) := by
    dsimp [Cn]
    exact hnear.trans_eq (by ring)
  have hc' : |∫ y, fc y ∂surface Ω| ≤ Cc * (ε / R) := hfarC.trans_eq (by dsimp [Cc]; ring)
  have hf' : |∫ y, ff y ∂surface Ω| ≤ Cs * (ε / R) * Real.log (2 + R / ε) := hfarF
  obtain ⟨hRlog, hεR', hshelllog⟩ := comparisonShellLog hε hε1
  have hlogmul : ε / R ≤ (1 / Real.log 2) * (Real.sqrt ε * bdryLog ε) := by
    refine hεR'.trans ?_
    calc
      Real.sqrt ε = (1 / Real.log 2) * (Real.sqrt ε * Real.log 2) := by field_simp
      _ ≤ _ := by gcongr
  let t := Real.sqrt ε * bdryLog ε
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hrr : 0 ≤ r ^ 2 / δ := by positivity
  change |-(∫ y, fn y ∂surface Ω) + (∫ y, fc y ∂surface Ω) - ∫ y, ff y ∂surface Ω| ≤ B
  calc
    _ ≤ |-(∫ y, fn y ∂surface Ω) + ∫ y, fc y ∂surface Ω| + |∫ y, ff y ∂surface Ω| :=
      abs_sub _ _
    _ ≤ |∫ y, fn y ∂surface Ω| + |∫ y, fc y ∂surface Ω| + |∫ y, ff y ∂surface Ω| := by
      gcongr
      simpa only [abs_neg] using abs_add_le (-(∫ y, fn y ∂surface Ω)) (∫ y, fc y ∂surface Ω)
    _ ≤ Cn * (r ^ 2 / δ + R) + Cc * (ε / R) + Cs * ((ε / R) * Real.log (2 + R / ε)) := by
      rw [← mul_assoc]
      exact add_le_add (add_le_add hn' hc') hf'
    _ ≤ Cn * (r ^ 2 / δ + (16 / Real.log 2) * t) + Cc * ((1 / Real.log 2) * t) +
        Cs * (cl * t) := by
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add_right hRlog _) hCn)
        (mul_le_mul_of_nonneg_left hlogmul hCc)) (mul_le_mul_of_nonneg_left hshelllog hCs)
    _ ≤ B := by
      change _ ≤ C * (t + r ^ 2 / δ)
      dsimp only [C]
      nlinarith only [ht, hrr, mul_nonneg hCn ht,
        mul_nonneg (mul_nonneg hCn (div_nonneg (by norm_num : (0 : ℝ) ≤ 16) hlog.le)) hrr,
        mul_nonneg (mul_nonneg hCc (div_nonneg zero_le_one hlog.le)) hrr, mul_nonneg (mul_nonneg hCs hcl) hrr]

end BoundaryLayers
