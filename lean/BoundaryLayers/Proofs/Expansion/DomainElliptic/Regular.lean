/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.DomainElliptic.Weak
public import BoundaryLayers.Proofs.Expansion.JetCalculus.Product
import BoundaryLayers.Proofs.Found.SmoothWeakRepresentatives.Assembly
import BoundaryLayers.Proofs.Found.UnitBallWitnessAndSupportingCaps.Main

/-! Smoothness up to the boundary of a weak solution of the Dirichlet problem in a smooth bounded domain,
obtained from the smoothness in the whole space and in the half-space by the flattening shears.
Expansion paper, (I). -/

open MeasureTheory Set Filter Metric
open scoped BigOperators ContDiff ENNReal Topology

@[expose] public section

noncomputable section

namespace BoundaryLayers.DomainElliptic

variable {d m : ℕ}

/-- The global weak gradient identity. -/
def WeakGrad (w : Field d m) (W : FluxField d m) : Prop :=
  MemLp w 2 volume ∧ MemLp W 2 volume ∧
    ∀ (i : Fin d) (ψ : Field d m), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, inner ℝ (w x) (derivCoord i ψ x) = -∫ x, inner ℝ (fluxRow W i x) (ψ x)

private theorem setIntegral_eq_of_support {S K : Set (Point d)} (hK : K ⊆ S) {g : Point d → ℝ}
    (hg : ∀ x ∉ K, g x = 0) : ∫ x in S, g x = ∫ x, g x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hg x fun h => hx (hK h)

private theorem WeakGrad.on {w : Field d m} {W : FluxField d m} (h : WeakGrad w W)
    {S : Set (Point d)} (hS : MeasurableSet S) {w₀ : Field d m} {W₀ : FluxField d m}
    (hw : EqOn w₀ w S) (hW : EqOn W₀ W S) : HasWeakGradientOn S w₀ W₀ := by
  have hwa : w =ᵐ[volume.restrict S] w₀ := by
    filter_upwards [ae_restrict_mem hS] with x hx using (hw hx).symm
  have hWa : W =ᵐ[volume.restrict S] W₀ := by
    filter_upwards [ae_restrict_mem hS] with x hx using (hW hx).symm
  refine ⟨(h.1.restrict S).ae_eq hwa, (h.2.1.restrict S).ae_eq hWa, fun i φ hφ => ?_⟩
  have hsupp : tsupport φ ⊆ S := hφ.2.2 rfl
  have hd := contDiff_derivCoord hφ.1 i
  have h1 : Integrable (fun x => inner ℝ (w x) (derivCoord i φ x)) (volume.restrict S) :=
    integrable_inner_of_memLp (h.1.restrict S)
      ((memLp_test hd (hasCompactSupport_derivCoord hφ.2.1 i)).restrict S)
  have hr : MemLp (fluxRow W i) 2 volume := (rowL (m := m) i).comp_memLp' h.2.1
  have h2 : Integrable (fun x => inner ℝ (fluxRow W i x) (φ x)) (volume.restrict S) :=
    integrable_inner_of_memLp (hr.restrict S) ((memLp_test hφ.1 hφ.2.1).restrict S)
  have e1 : (fun x => inner ℝ (w x) (derivCoord i φ x)) =ᵐ[volume.restrict S]
      fun x => inner ℝ (w₀ x) (derivCoord i φ x) := by
    filter_upwards [hwa] with x hx
    rw [hx]
  have e2 : (fun x => inner ℝ (fluxRow W i x) (φ x)) =ᵐ[volume.restrict S]
      fun x => inner ℝ (fluxRow W₀ i x) (φ x) := by
    filter_upwards [hWa] with x hx
    have : fluxRow W i x = fluxRow W₀ i x := congrArg (rowL i) hx
    rw [this]
  refine ⟨h1.congr e1, h2.congr e2, ?_⟩
  rw [← integral_congr_ae e1, ← integral_congr_ae e2,
    setIntegral_eq_of_support (S := S) (K := tsupport φ) hsupp
      (g := fun x => inner ℝ (w x) (derivCoord i φ x)) (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport fun c => hx (tsupport_derivCoord_subset φ i c),
          inner_zero_right]),
    setIntegral_eq_of_support (S := S) (K := tsupport φ) hsupp
      (g := fun x => inner ℝ (fluxRow W i x) (φ x)) (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport hx, inner_zero_right])]
  exact h.2.2 i φ hφ.1 hφ.2.1

theorem gradientPair_eq (A : Coeff d m) (W V : FluxField d m) (x : Point d) :
    gradientPair A W V x =
      ∑ i, ∑ α, ∑ j, ∑ β, A x i j α β * W x (j, β) * V x (i, α) := by
  rw [gradientPair, PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => ?_
  have h : actOnGradient A W x (i, α) = ∑ j, ∑ β, A x i j α β * W x (j, β) := rfl
  rw [h, RCLike.inner_apply, conj_trivial, mul_comm, Finset.sum_mul]
  simp only [Finset.sum_mul]

private theorem eqOn_interior_data {Ω : SmoothDomain d} {G : Field d m} {S : Set (Point d)}
    (hS : S ⊆ closure Ω.interior) (hG : SmoothNear (closure Ω.interior) G) : SmoothNear S G := by
  obtain ⟨U, hU, hsU, h⟩ := hG
  exact ⟨U, hU, hS.trans hsU, h⟩

/-- Interior smoothness of the weak solution. -/
theorem regular_interior (Ω : SmoothDomain d) (hd : 2 ≤ d) {ell : ℝ} {B : Coeff d m}
    (hB : Elliptic ell B) (hBs : SmoothCoeffNear (closure Ω.interior) B) {G : Field d m}
    (hG : SmoothNear (closure Ω.interior) G) {w : Field d m} {W : FluxField d m}
    (hw : WeakGrad w W)
    (heq : ∀ φ : Field d m, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω.interior →
      Integrable (gradientPair B W (gradVec φ)) (volume.restrict Ω.interior) ∧
      ∫ x in Ω.interior, gradientPair B W (gradVec φ) x =
        ∫ x in Ω.interior, inner ℝ (G x) (φ x))
    {p : Point d} (hp : p ∈ Ω.interior) :
    ∃ ρ > 0, ∃ v : Field d m, ContDiffOn ℝ ∞ v (ball p ρ) ∧ ball p ρ ⊆ Ω.interior ∧
      v =ᵐ[volume.restrict (ball p ρ)] w ∧ EqOn (ellipticOp B v) G (ball p ρ) := by
  have hΩ := isOpen_interior Ω
  obtain ⟨Ω₀, -⟩ := UnitBallDomain.proof d hd
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ p hp
  have huniv : (univ : Set (Point d)) ∩ ball p r = ball p r := univ_inter _
  have hcu : closure (univ : Set (Point d)) ∩ ball p r = ball p r := by
    rw [closure_univ, univ_inter]
  have hsub : ball p r ⊆ closure Ω.interior := hball.trans subset_closure
  have hP : PatchWeakEquation .dirichlet univ p r B G 0 w W := by
    refine ⟨?_, fun _ => ?_, fun φ hφ hφb => ?_⟩
    · rw [huniv]
      exact hw.on measurableSet_ball (eqOn_refl _ _) (eqOn_refl _ _)
    · rw [indicator_univ, indicator_univ]
      exact hw.on measurableSet_ball (eqOn_refl _ _) (eqOn_refl _ _)
    rw [huniv]
    have hsΩ : tsupport φ ⊆ Ω.interior := hφb.trans hball
    obtain ⟨hi, he⟩ := heq φ hφ.1 hφ.2.1 hsΩ
    have hz1 : ∀ x ∉ tsupport φ, gradientPair B W (gradVec φ) x = 0 := fun x hx => by
      rw [gradientPair, gradVec_eq_zero_of_notMem hx, inner_zero_right]
    have hz2 : ∀ x ∉ tsupport φ, inner ℝ (G x) (φ x) = (0 : ℝ) := fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, inner_zero_right]
    have hGi : Integrable (fun x => inner ℝ (G x) (φ x)) (volume.restrict (ball p r)) := by
      obtain ⟨U, _, hsU, hGU⟩ := hG
      have hc : IsCompact (tsupport φ) := hφ.2.1
      have hcont : ContinuousOn (fun x => inner ℝ (G x) (φ x)) (tsupport φ) :=
        ((hGU.continuousOn.mono (hsΩ.trans (subset_closure.trans hsU)))).inner
          hφ.1.continuous.continuousOn
      have h := hcont.integrableOn_compact (μ := volume) hc
      exact (h.integrable_of_forall_notMem_eq_zero hz2).restrict
    refine ⟨(IntegrableOn.integrable_of_forall_notMem_eq_zero (s := Ω.interior) hi
      fun x hx => hz1 x fun h => hx (hsΩ h)).restrict, hGi, ?_, ?_⟩
    · simp
    have h0 : (∫ x in ball p r, inner ℝ ((0 : FluxField d m) x) (gradVec φ x)) = 0 := by simp
    rw [volumeLoad, h0, add_zero,
      setIntegral_eq_of_support (S := ball p r) hφb hz1,
      setIntegral_eq_of_support (S := ball p r) hφb hz2,
      ← setIntegral_eq_of_support (S := Ω.interior) hsΩ hz1,
      ← setIntegral_eq_of_support (S := Ω.interior) hsΩ hz2]
    exact he
  obtain ⟨v, hv, hvw, -, hve, -⟩ := WeakPatchSmooth.proof Ω₀ univ (fun _ => 0) .dirichlet p r ell B
    G w 0 W hd (Or.inr (Or.inr rfl)) (by rw [closure_univ]; trivial) hr hB
    (fun i j α β => by
      rw [hcu]
      obtain ⟨U, hU, hsU, h⟩ := hBs i j α β
      exact ⟨U, hU, hsub.trans hsU, h⟩)
    (by unfold SmoothPatch; rw [hcu]; exact eqOn_interior_data hsub hG)
    (by unfold SmoothPatch; exact ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩) hP
  obtain ⟨U, _, hsU, hvU⟩ := hv
  have hr2 : ball p (r / 2) ⊆ ball p r := ball_subset_ball (by linarith)
  refine ⟨r / 2, by positivity, v, hvU.mono ?_, hr2.trans hball, ?_, ?_⟩
  · refine Subset.trans ?_ hsU
    rw [closure_univ, univ_inter]
  · rwa [univ_inter] at hvw
  · intro x hx
    rw [hve (by rwa [univ_inter])]
    simp [fluxDiv, derivCoord, show ∀ i : Fin d, fluxRow (0 : FluxField d m) i = fun _ => 0 from
      fun i => rfl]

/-- The homeomorphism defined by a shear. -/
private def upHomeo (T : Shear d) : Point d ≃ₜ Point d where
  toFun := T.up
  invFun := T.down
  left_inv := T.down_up
  right_inv := T.up_down
  continuous_toFun := T.contDiff_up.continuous
  continuous_invFun := T.contDiff_down.continuous

private theorem integral_up (T : Shear d) (g : Point d → ℝ) : ∫ y, g (T.up y) = ∫ x, g x :=
  T.measurePreserving_up.integral_comp (upHomeo T).measurableEmbedding g

private def pullGrad (T : Shear d) (W : FluxField d m) : FluxField d m := fun z =>
  vec fun q => W (T.up z) q + T.grad z q.1 * ∑ l, T.ν l * W (T.up z) (l, q.2)

private theorem sum_jac_pullGrad (T : Shear d) (W : FluxField d m) (z : Point d) (l : Fin d)
    (β : Fin m) : ∑ j, T.jac z j l * pullGrad T W z (j, β) = W (T.up z) (l, β) := by
  set N := ∑ l, T.ν l * W (T.up z) (l, β) with hN
  have h0 : ∑ j, T.ν j * T.grad z j = 0 := by
    have h := T.inner_grad_ν z
    rw [PiLp.inner_apply] at h
    simpa using h
  have hp : ∀ j, pullGrad T W z (j, β) = W (T.up z) (j, β) + T.grad z j * N := fun j => rfl
  have hj : ∀ j, T.jac z j l = (if j = l then 1 else 0) - T.ν j * T.grad z l := fun j => by
    rw [Shear.jac, T.grad_apply]
  have hsum : ∑ j, T.ν j * (W (T.up z) (j, β) + T.grad z j * N) = N := by
    simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, h0, zero_mul,
      add_zero, hN]
  calc ∑ j, T.jac z j l * pullGrad T W z (j, β)
      = (W (T.up z) (l, β) + T.grad z l * N) -
          T.grad z l * ∑ j, T.ν j * (W (T.up z) (j, β) + T.grad z j * N) := by
        simp only [hp, hj, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by rw [hsum, add_sub_cancel_right]

private theorem memLp_pullGrad (T : Shear d) {W : FluxField d m} (hW : MemLp W 2 volume) :
    MemLp (pullGrad T W) 2 volume := by
  have hW' : MemLp (fun z => W (T.up z)) 2 volume := hW.comp_measurePreserving T.measurePreserving_up
  obtain ⟨K, hK⟩ := T.bound 1
  have hg : ∀ z j, |T.grad z j| ≤ |K| := by
    intro z j
    have h := PiLp.norm_apply_le (T.grad z) j
    rw [Real.norm_eq_abs, T.norm_grad, ← norm_iteratedFDeriv_one] at h
    exact h.trans ((hK z).trans (le_abs_self K))
  have hν : ∀ l, |T.ν l| ≤ 1 := by
    intro l
    have := PiLp.norm_apply_le T.ν l
    rwa [T.unit, Real.norm_eq_abs] at this
  have hgc : Continuous T.grad := (InnerProductSpace.toDual ℝ (Point d)).symm.continuous.comp
    (T.smooth.continuous_fderiv (by simp))
  have hm : AEStronglyMeasurable (pullGrad T W) volume := by
    have hc : ∀ q : Fin d × Fin m, AEMeasurable (fun z => W (T.up z) q) volume := fun q =>
      ((PiLp.continuous_apply 2 _ q).comp_aestronglyMeasurable
        hW'.aestronglyMeasurable).aemeasurable
    refine (PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable
      (AEMeasurable.aestronglyMeasurable (AEMeasurable.of_eval fun q => (hc q).add ?_))
    refine AEMeasurable.mul ?_ (Finset.aemeasurable_fun_sum _ fun l _ => (hc (l, q.2)).const_mul _)
    exact ((PiLp.continuous_apply 2 _ q.1).comp hgc).aemeasurable
  refine MemLp.of_le_mul (c := ∑ _q : Fin d × Fin m, (1 + |K| * d)) hW' hm
    (Eventually.of_forall fun z => ?_)
  have hcomp : ∀ q, |W (T.up z) q| ≤ ‖W (T.up z)‖ := fun q => by
    rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ q
  have hq : ∀ q : Fin d × Fin m, ‖pullGrad T W z q‖ ≤ (1 + |K| * d) * ‖W (T.up z)‖ := by
    intro q
    have h1 : |∑ l, T.ν l * W (T.up z) (l, q.2)| ≤ d * ‖W (T.up z)‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ l : Fin d, |T.ν l * W (T.up z) (l, q.2)| ≤ ‖W (T.up z)‖ := fun l => by
        rw [abs_mul]
        exact (mul_le_mul (hν l) (hcomp _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      exact (Finset.sum_le_sum fun l _ => this l).trans_eq (by simp)
    change |W (T.up z) q + T.grad z q.1 * ∑ l, T.ν l * W (T.up z) (l, q.2)| ≤ _
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, add_mul, one_mul, mul_assoc]
    exact add_le_add (hcomp q) (mul_le_mul (hg z _) h1 (abs_nonneg _) (abs_nonneg _))
  have hn : ‖pullGrad T W z‖ ≤ ∑ q, ‖pullGrad T W z q‖ := by
    have h := (EuclideanSpace.basisFun (Fin d × Fin m) ℝ).sum_repr (pullGrad T W z)
    conv_lhs => rw [← h]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    rw [norm_smul, (EuclideanSpace.basisFun (Fin d × Fin m) ℝ).norm_eq_one, mul_one,
      EuclideanSpace.basisFun_repr]
  rw [Finset.sum_mul]
  exact hn.trans (Finset.sum_le_sum fun q _ => hq q)

private theorem fderiv_comp_down (T : Shear d) {ψ : Field d m} (hψ : ContDiff ℝ ∞ ψ)
    (x v : Point d) : fderiv ℝ (fun x => ψ (T.down x)) x v =
      fderiv ℝ ψ (T.down x) v - fderiv ℝ T.a x v • fderiv ℝ ψ (T.down x) T.ν := by
  have hdown : HasFDerivAt T.down
      (ContinuousLinearMap.id ℝ (Point d) - (fderiv ℝ T.a x).smulRight T.ν) x :=
    (hasFDerivAt_id x).sub ((T.smooth.differentiable (by simp) x).hasFDerivAt.smul_const T.ν)
  have h1 := ((hψ.differentiable (by simp)) (T.down x)).hasFDerivAt.comp x hdown
  have h2 : HasFDerivAt (fun x => ψ (T.down x)) _ x := h1
  rw [h2.fderiv]
  simp [map_smul]

private theorem sum_basis_eq (T : Shear d) : ∑ l, T.ν l • (basis l : Point d) = T.ν := by
  have h := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr T.ν
  simpa [basis] using h

private theorem fderiv_fderiv_a_ν (T : Shear d) (i : Fin d) (x : Point d) :
    fderiv ℝ (fun x => fderiv ℝ T.a x (basis i)) x T.ν = 0 := by
  have hgs : ContDiff ℝ ∞ (fun x => fderiv ℝ T.a x (basis i)) :=
    (T.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ T.a (x + t • T.ν) (basis i))
      (fderiv ℝ (fun x => fderiv ℝ T.a x (basis i)) x T.ν) 0 := by
    have h2 : HasDerivAt (fun t : ℝ => x + t • T.ν) T.ν 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const T.ν).const_add x
    have h3 : HasFDerivAt (fun x => fderiv ℝ T.a x (basis i))
        (fderiv ℝ (fun x => fderiv ℝ T.a x (basis i)) x) (x + (0 : ℝ) • T.ν) := by
      simpa using (hgs.differentiable (by simp) x).hasFDerivAt
    exact h3.comp_hasDerivAt (0 : ℝ) h2
  have hc : (fun t : ℝ => fderiv ℝ T.a (x + t • T.ν) (basis i)) =
      fun _ => fderiv ℝ T.a x (basis i) := by
    funext t
    rw [← T.grad_apply, ← T.grad_apply, T.grad_along]
  rw [hc] at h1
  exact h1.unique (hasDerivAt_const _ _)

/-- The derivative of a test function at the image point, in divergence form. -/
private theorem derivCoord_down (T : Shear d) {ψ : Field d m} (hψ : ContDiff ℝ ∞ ψ) (i : Fin d)
    (x : Point d) : derivCoord i ψ (T.down x) = derivCoord i (fun x => ψ (T.down x)) x +
      ∑ l, T.ν l • derivCoord l (fun x => fderiv ℝ T.a x (basis i) • ψ (T.down x)) x := by
  have hθs : ContDiff ℝ ∞ (fun x => ψ (T.down x)) := hψ.comp T.contDiff_down
  have hgs : ContDiff ℝ ∞ (fun x => fderiv ℝ T.a x (basis i)) :=
    (T.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hθν : fderiv ℝ (fun x => ψ (T.down x)) x T.ν = fderiv ℝ ψ (T.down x) T.ν := by
    rw [fderiv_comp_down T hψ, T.fderiv_a_ν, zero_smul, sub_zero]
  have hχd : ∑ l, T.ν l • derivCoord l (fun x => fderiv ℝ T.a x (basis i) • ψ (T.down x)) x =
      fderiv ℝ T.a x (basis i) • fderiv ℝ ψ (T.down x) T.ν := by
    have h1 : ∑ l, T.ν l • derivCoord l (fun x => fderiv ℝ T.a x (basis i) • ψ (T.down x)) x =
        fderiv ℝ (fun x => fderiv ℝ T.a x (basis i) • ψ (T.down x)) x T.ν := by
      conv_rhs => rw [← sum_basis_eq T]
      simp [map_sum, derivCoord]
    have h2 := (hgs.differentiable (by simp) x).hasFDerivAt.smul
      (hθs.differentiable (by simp) x).hasFDerivAt
    have h3 : HasFDerivAt (fun x => fderiv ℝ T.a x (basis i) • ψ (T.down x)) _ x := h2
    rw [h1, h3.fderiv]
    simp [fderiv_fderiv_a_ν, hθν]
  rw [hχd, derivCoord, derivCoord, fderiv_comp_down T hψ]
  exact (sub_add_cancel _ _).symm

private theorem fluxRow_pullGrad (T : Shear d) (W : FluxField d m) (i : Fin d) (z : Point d) :
    fluxRow (pullGrad T W) i z =
      fluxRow W i (T.up z) + T.grad z i • ∑ l, T.ν l • fluxRow W l (T.up z) := by
  ext α
  simp [fluxRow, pullGrad, vec]

private theorem weakGrad_pull (T : Shear d) {w : Field d m} {W : FluxField d m}
    (h : WeakGrad w W) : WeakGrad (fun z => w (T.up z)) (pullGrad T W) := by
  refine ⟨h.1.comp_measurePreserving T.measurePreserving_up, memLp_pullGrad T h.2.1,
    fun i ψ hψ hψc => ?_⟩
  set θ : Field d m := fun x => ψ (T.down x) with hθ
  have hθs : ContDiff ℝ ∞ θ := hψ.comp T.contDiff_down
  have hθc : HasCompactSupport θ := hψc.comp_homeomorph (upHomeo T).symm
  set g : Point d → ℝ := fun x => fderiv ℝ T.a x (basis i) with hg
  have hgs : ContDiff ℝ ∞ g := (T.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  set χ : Field d m := fun x => g x • θ x with hχ
  have hχs : ContDiff ℝ ∞ χ := hgs.smul hθs
  have hχc : HasCompactSupport χ := by
    change HasCompactSupport (g • θ)
    exact HasCompactSupport.smul_left (f := g) hθc
  have hpt : ∀ x, derivCoord i ψ (T.down x) =
      derivCoord i θ x + ∑ l, T.ν l • derivCoord l χ x := derivCoord_down T hψ i
  have hint : ∀ {χ' : Field d m}, ContDiff ℝ ∞ χ' → HasCompactSupport χ' → ∀ l,
      Integrable (fun x => inner ℝ (w x) (derivCoord l χ' x)) volume := fun hs hc l =>
    integrable_inner_of_memLp h.1
      (memLp_test (contDiff_derivCoord hs l) (hasCompactSupport_derivCoord hc l))
  have hr : ∀ l : Fin d, MemLp (fluxRow W l) 2 volume := fun l =>
    (rowL (m := m) l).comp_memLp' h.2.1
  have hint' : ∀ {χ' : Field d m}, ContDiff ℝ ∞ χ' → HasCompactSupport χ' → ∀ l,
      Integrable (fun x => inner ℝ (fluxRow W l x) (χ' x)) volume := fun hs hc l =>
    integrable_inner_of_memLp (hr l) (memLp_test hs hc)
  have hsum1 : Integrable (fun x => ∑ l, T.ν l * inner ℝ (w x) (derivCoord l χ x)) volume :=
    integrable_finsetSum _ fun l _ => (hint hχs hχc l).const_mul _
  have hsum2 : Integrable (fun x => ∑ l, T.ν l * inner ℝ (fluxRow W l x) (χ x)) volume :=
    integrable_finsetSum _ fun l _ => (hint' hχs hχc l).const_mul _
  have hL : ∫ z, inner ℝ (w (T.up z)) (derivCoord i ψ z) =
      (∫ x, inner ℝ (w x) (derivCoord i θ x)) +
        ∑ l, T.ν l * ∫ x, inner ℝ (w x) (derivCoord l χ x) := by
    have h1 : ∫ z, inner ℝ (w (T.up z)) (derivCoord i ψ z) =
        ∫ x, inner ℝ (w x) (derivCoord i ψ (T.down x)) := by
      rw [← integral_up T fun x => inner ℝ (w x) (derivCoord i ψ (T.down x))]
      simp only [T.down_up]
    have h2 : (fun x => inner ℝ (w x) (derivCoord i ψ (T.down x))) = fun x =>
        inner ℝ (w x) (derivCoord i θ x) + ∑ l, T.ν l * inner ℝ (w x) (derivCoord l χ x) := by
      funext x
      rw [hpt, inner_add_right, inner_sum]
      simp only [real_inner_smul_right]
    rw [h1, h2, integral_add (hint hθs hθc i) hsum1,
      integral_finsetSum _ fun l _ => (hint hχs hχc l).const_mul _]
    simp only [integral_const_mul]
  have hR : ∫ z, inner ℝ (fluxRow (pullGrad T W) i z) (ψ z) =
      (∫ x, inner ℝ (fluxRow W i x) (θ x)) +
        ∑ l, T.ν l * ∫ x, inner ℝ (fluxRow W l x) (χ x) := by
    have h2 : ∀ z, g (T.up z) = T.grad z i := by
      intro z
      change fderiv ℝ T.a (z + T.a z • T.ν) (basis i) = _
      rw [← T.grad_apply, T.grad_along]
    have h1 : ∫ z, inner ℝ (fluxRow (pullGrad T W) i z) (ψ z) =
        ∫ x, inner ℝ (fluxRow W i x + g x • ∑ l, T.ν l • fluxRow W l x) (ψ (T.down x)) := by
      rw [← integral_up T fun x => inner ℝ (fluxRow W i x +
        g x • ∑ l, T.ν l • fluxRow W l x) (ψ (T.down x))]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [T.down_up, h2, fluxRow_pullGrad]
    have h3 : (fun x => inner ℝ (fluxRow W i x + g x • ∑ l, T.ν l • fluxRow W l x)
        (ψ (T.down x))) = fun x => inner ℝ (fluxRow W i x) (θ x) +
          ∑ l, T.ν l * inner ℝ (fluxRow W l x) (χ x) := by
      funext x
      rw [inner_add_left, real_inner_smul_left, sum_inner, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [real_inner_smul_left, hχ, real_inner_smul_right]
      ring
    rw [h1, h3, integral_add (hint' hθs hθc i) hsum2,
      integral_finsetSum _ fun l _ => (hint' hχs hχc l).const_mul _]
    simp only [integral_const_mul]
  have hsum : ∑ l, T.ν l * ∫ x, inner ℝ (w x) (derivCoord l χ x) =
      -∑ l, T.ν l * ∫ x, inner ℝ (fluxRow W l x) (χ x) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [h.2.2 l χ hχs hχc, mul_neg]
  rw [hL, hR, h.2.2 i θ hθs hθc, hsum, neg_add]

/-- Smoothness of the weak solution up to the boundary, with zero boundary values. -/
theorem regular_boundary (Ω : SmoothDomain d) (hd : 2 ≤ d) {ell : ℝ} {B : Coeff d m}
    (hB : Elliptic ell B) (hBs : SmoothCoeffNear (closure Ω.interior) B) {G : Field d m}
    (hG : SmoothNear (closure Ω.interior) G) {w : Field d m} {W : FluxField d m}
    (hw : WeakGrad w W) (hw0 : ∀ x ∉ Ω.interior, w x = 0) (hW0 : ∀ x ∉ Ω.interior, W x = 0)
    (heq : ∀ φ : Field d m, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω.interior →
      Integrable (gradientPair B W (gradVec φ)) (volume.restrict Ω.interior) ∧
      ∫ x in Ω.interior, gradientPair B W (gradVec φ) x =
        ∫ x in Ω.interior, inner ℝ (G x) (φ x))
    {p : Point d} (hp : p ∈ frontier Ω.interior) :
    ∃ ρ > 0, ∃ v : Field d m, ContDiffOn ℝ ∞ v (ball p ρ) ∧
      v =ᵐ[volume.restrict (Ω.interior ∩ ball p ρ)] w ∧
      EqOn (ellipticOp B v) G (Ω.interior ∩ ball p ρ) ∧
      EqOn v 0 (frontier Ω.interior ∩ ball p ρ) := by
  have hΩ := isOpen_interior Ω
  obtain ⟨Ω₀, -⟩ := UnitBallDomain.proof d hd
  obtain ⟨T, δ, hδ, hflat⟩ := exists_shear Ω hp
  set y := T.down p with hy
  have hupy : T.up y = p := T.up_down p
  set D := halfSpace T.ν 0 with hD
  have hDo : IsOpen D := isOpen_lt (continuous_id.inner continuous_const) continuous_const
  have hDc : InDomainClass Ω₀ D (fun _ => T.ν) :=
    Or.inr (Or.inl ⟨T.ν, T.unit, 0, rfl, fun _ _ => rfl⟩)
  obtain ⟨r, hr, hnear⟩ : ∃ r > 0, ∀ z ∈ ball y r, T.up z ∈ ball p δ := by
    have h : T.up ⁻¹' ball p δ ∈ 𝓝 y :=
      T.contDiff_up.continuous.continuousAt.preimage_mem_nhds
        (by rw [hupy]; exact ball_mem_nhds p hδ)
    exact Metric.mem_nhds_iff.1 h
  have hmem : ∀ z ∈ ball y r, (T.up z ∈ Ω.interior ↔ z ∈ D) := fun z hz => by
    have := hflat _ (hnear z hz)
    rwa [T.down_up] at this
  have hyD : y ∈ closure D := by
    have h1 : p ∈ closure (ball p δ ∩ Ω.interior) :=
      isOpen_ball.inter_closure ⟨mem_ball_self hδ, frontier_subset_closure hp⟩
    have h2 : MapsTo T.down (ball p δ ∩ Ω.interior) D := fun z hz => (hflat z hz.1).1 hz.2
    exact h2.closure T.contDiff_down.continuous h1
  have hmapΩ : MapsTo T.up (D ∩ ball y r) Ω.interior := fun z hz => (hmem z hz.2).2 hz.1
  have hmapc : MapsTo T.up (closure D ∩ ball y r) (closure Ω.interior) := by
    intro z hz
    have h1 : z ∈ closure (D ∩ ball y r) := by
      rw [inter_comm]
      exact isOpen_ball.inter_closure ⟨hz.2, hz.1⟩
    exact hmapΩ.closure T.contDiff_up.continuous h1
  have sup : ∀ Z : Set (Point d), SmoothNear Z T.up := fun Z =>
    ⟨univ, isOpen_univ, subset_univ _, T.contDiff_up.contDiffOn⟩
  have hBsm : ∀ i j α β, SmoothNear (closure D ∩ ball y r) (fun z => B (T.up z) i j α β) :=
    fun i j α β => (hBs i j α β).comp_mapsTo (sup _) hmapc
  have hGs : SmoothNear (closure D ∩ ball y r) (fun z => G (T.up z)) := hG.comp_mapsTo (sup _) hmapc
  have hAs : SmoothCoeffNear (closure D ∩ ball y r) (T.coeff B) := by
    intro i j α β
    have hfun : (fun z => T.coeff B z i j α β) =
        fun z => ∑ a, ∑ b, T.jac z i a * B (T.up z) a b α β * T.jac z j b := rfl
    rw [hfun]
    have hjac : ∀ a b, SmoothNear (closure D ∩ ball y r) (fun z => T.jac z a b) := fun a b =>
      ⟨univ, isOpen_univ, subset_univ _, (T.contDiff_jac a b).contDiffOn⟩
    exact SmoothNear.finset_sum _ fun a _ => SmoothNear.finset_sum _ fun b _ =>
      ((hjac i a).bilinear (hBsm a b α β) (ContinuousLinearMap.mul ℝ ℝ)).bilinear (hjac j b)
        (ContinuousLinearMap.mul ℝ ℝ)
  obtain ⟨K, hK⟩ := T.bound 1
  have hell := T.elliptic_coeff (W := K) (fun z => by
    rw [← norm_iteratedFDeriv_one]; exact hK z) hB
  have hw' := weakGrad_pull T hw
  set w' : Field d m := fun z => w (T.up z) with hw'def
  set W' := pullGrad T W with hW'def
  have hP : PatchWeakEquation .dirichlet D y r (T.coeff B) (fun z => G (T.up z)) 0 w' W' := by
    refine ⟨hw'.on (hDo.measurableSet.inter measurableSet_ball) (eqOn_refl _ _) (eqOn_refl _ _),
      fun _ => ?_, fun φ hφ hφb => ?_⟩
    · have h0 : ∀ z ∈ ball y r, z ∉ D → T.up z ∉ Ω.interior := fun z hz hzD h =>
        hzD ((hmem z hz).1 h)
      have h1 : EqOn (D.indicator w') w' (ball y r) := fun z hz => by
        by_cases hzD : z ∈ D
        · rw [indicator_of_mem hzD]
        · rw [indicator_of_notMem hzD]
          exact (hw0 _ (h0 z hz hzD)).symm
      have h2 : EqOn (D.indicator W') W' (ball y r) := fun z hz => by
        by_cases hzD : z ∈ D
        · rw [indicator_of_mem hzD]
        · rw [indicator_of_notMem hzD]
          have hW := hW0 _ (h0 z hz hzD)
          ext q
          simp [hW'def, pullGrad, vec, hW]
      have h3 : WeakGrad w' W' := hw'
      have h4 := h3.on (S := ball y r) measurableSet_ball (w₀ := D.indicator w')
        (W₀ := D.indicator W') h1 h2
      exact h4
    have hsD : tsupport φ ⊆ D := hφ.2.2 rfl
    set θ : Field d m := fun x => φ (T.down x) with hθ
    have hθs : ContDiff ℝ ∞ θ := hφ.1.comp T.contDiff_down
    have hθc : HasCompactSupport θ := hφ.2.1.comp_homeomorph (upHomeo T).symm
    have hθsupp : tsupport θ ⊆ Ω.interior := by
      intro x hx
      have h : T.down x ∈ tsupport φ := by
        have e : tsupport θ = (upHomeo T).symm ⁻¹' tsupport φ :=
          tsupport_comp_eq_preimage φ (upHomeo T).symm
        rw [e] at hx
        exact hx
      have := hmapΩ ⟨hsD h, hφb h⟩
      rwa [T.up_down] at this
    obtain ⟨hi, he⟩ := heq θ hθs hθc hθsupp
    have hgθ : ∀ z k α, gradVec θ (T.up z) (k, α) = ∑ i, T.jac z i k * gradVec φ z (i, α) := by
      intro z k α
      have hdown : HasFDerivAt T.down (ContinuousLinearMap.id ℝ (Point d) -
          (fderiv ℝ T.a (T.up z)).smulRight T.ν) (T.up z) :=
        (hasFDerivAt_id _).sub
          ((T.smooth.differentiable (by simp) _).hasFDerivAt.smul_const T.ν)
      have h1 := ((hφ.1.differentiable (by simp)) (T.down (T.up z))).hasFDerivAt.comp (T.up z) hdown
      have h2 : HasFDerivAt θ _ (T.up z) := h1
      have ha : fderiv ℝ T.a (T.up z) (basis k) = fderiv ℝ T.a z (basis k) := by
        change fderiv ℝ T.a (z + T.a z • T.ν) (basis k) = _
        rw [← T.grad_apply, ← T.grad_apply, T.grad_along]
      have hν : fderiv ℝ φ z T.ν = ∑ i, T.ν i • derivCoord i φ z := by
        have h := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr T.ν
        conv_lhs => rw [← h]
        simp [map_sum, derivCoord, basis]
      have h3 : derivCoord k θ (T.up z) =
          derivCoord k φ z - fderiv ℝ T.a z (basis k) • ∑ i, T.ν i • derivCoord i φ z := by
        rw [derivCoord, h2.fderiv, ← hν]
        simp [T.down_up, derivCoord, ha, map_smul]
      have h4 := congrArg (fun v : Value m => v α) h3
      simp only [PiLp.sub_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
        smul_eq_mul] at h4
      change derivCoord k θ (T.up z) α = ∑ i, T.jac z i k * derivCoord i φ z α
      rw [h4]
      simp only [Shear.jac, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    have hpair : ∀ z, gradientPair (T.coeff B) W' (gradVec φ) z =
        gradientPair B W (gradVec θ) (T.up z) := by
      intro z
      rw [gradientPair_eq, gradientPair_eq]
      simp only [hgθ, ← sum_jac_pullGrad T W z, ← hW'def]
      simp only [Shear.coeff, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
      have hrot : ∀ F : Fin d → Fin m → Fin d → Fin m → Fin d → Fin d → ℝ,
          (∑ i, ∑ α, ∑ j, ∑ β, ∑ a, ∑ b, F i α j β a b) =
            ∑ a, ∑ α, ∑ b, ∑ β, ∑ i, ∑ j, F i α j β a b := by
        intro F
        let e : (Fin d × Fin m × Fin d × Fin m × Fin d × Fin d) ≃
            (Fin d × Fin m × Fin d × Fin m × Fin d × Fin d) :=
          { toFun := fun q => (q.2.2.2.2.1, q.2.1, q.2.2.2.2.2, q.2.2.2.1, q.1, q.2.2.1)
            invFun := fun q => (q.2.2.2.2.1, q.2.1, q.2.2.2.2.2, q.2.2.2.1, q.1, q.2.2.1)
            left_inv := fun q => rfl
            right_inv := fun q => rfl }
        have := Equiv.sum_comp e (fun q => F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2)
        simpa only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk] using this.symm
      rw [hrot]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun α _ =>
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun β _ =>
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hz1 : ∀ x ∉ tsupport θ, gradientPair B W (gradVec θ) x = 0 := fun x hx => by
      rw [gradientPair, gradVec_eq_zero_of_notMem hx, inner_zero_right]
    have hz1' : ∀ z ∉ tsupport φ, gradientPair (T.coeff B) W' (gradVec φ) z = 0 := fun z hz => by
      rw [gradientPair, gradVec_eq_zero_of_notMem hz, inner_zero_right]
    have hz2 : ∀ x ∉ tsupport θ, inner ℝ (G x) (θ x) = (0 : ℝ) := fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, inner_zero_right]
    have hz2' : ∀ z ∉ tsupport φ, inner ℝ (G (T.up z)) (φ z) = (0 : ℝ) := fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport hz, inner_zero_right]
    have hIθ : Integrable (gradientPair B W (gradVec θ)) volume :=
      IntegrableOn.integrable_of_forall_notMem_eq_zero (s := Ω.interior) hi
        fun x hx => hz1 x fun h => hx (hθsupp h)
    have hI1 : Integrable (gradientPair (T.coeff B) W' (gradVec φ)) volume := by
      have h := (T.measurePreserving_up.integrable_comp_emb
        (upHomeo T).measurableEmbedding).2 hIθ
      exact h.congr (Eventually.of_forall fun z => (hpair z).symm)
    have hGθ : Integrable (fun x => inner ℝ (G x) (θ x)) volume := by
      obtain ⟨U, _, hsU, hGU⟩ := hG
      have hcont : ContinuousOn (fun x => inner ℝ (G x) (θ x)) (tsupport θ) :=
        ((hGU.continuousOn.mono (hθsupp.trans (subset_closure.trans hsU)))).inner
          hθs.continuous.continuousOn
      exact (hcont.integrableOn_compact (μ := volume) hθc).integrable_of_forall_notMem_eq_zero hz2
    have hI2 : Integrable (fun z => inner ℝ (G (T.up z)) (φ z)) volume := by
      have h := (T.measurePreserving_up.integrable_comp_emb
        (upHomeo T).measurableEmbedding).2 hGθ
      refine h.congr (Eventually.of_forall fun z => ?_)
      simp [hθ, T.down_up]
    have hsDb : tsupport φ ⊆ D ∩ ball y r := subset_inter hsD hφb
    refine ⟨hI1.restrict, hI2.restrict, by simp, ?_⟩
    have h0 : (∫ x in D ∩ ball y r, inner ℝ ((0 : FluxField d m) x) (gradVec φ x)) = 0 := by simp
    rw [volumeLoad, h0, add_zero, setIntegral_eq_of_support (S := D ∩ ball y r) hsDb hz1',
      setIntegral_eq_of_support (S := D ∩ ball y r) hsDb hz2']
    have e1 : ∫ z, gradientPair (T.coeff B) W' (gradVec φ) z =
        ∫ x, gradientPair B W (gradVec θ) x := by
      rw [← integral_up T (gradientPair B W (gradVec θ))]
      exact integral_congr_ae (Eventually.of_forall hpair)
    have e2 : ∫ z, inner ℝ (G (T.up z)) (φ z) = ∫ x, inner ℝ (G x) (θ x) := by
      rw [← integral_up T fun x => inner ℝ (G x) (θ x)]
      simp [hθ, T.down_up]
    rw [e1, e2, ← setIntegral_eq_of_support (S := Ω.interior) hθsupp hz1,
      ← setIntegral_eq_of_support (S := Ω.interior) hθsupp hz2]
    exact he
  obtain ⟨v, hv, hvw, -, hve, hvb⟩ := WeakPatchSmooth.proof Ω₀ D (fun _ => T.ν) .dirichlet y r _
    (T.coeff B) (fun z => G (T.up z)) w' 0 W' hd hDc hyD hr hell hAs
    (by unfold SmoothPatch; exact hGs)
    (by unfold SmoothPatch; exact ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩) hP
  obtain ⟨U, hU, hsU, hvU⟩ := hv
  have hyU : y ∈ U := hsU ⟨hyD, mem_ball_self (by positivity)⟩
  obtain ⟨ρ, hρ, hρU⟩ : ∃ ρ > 0, ∀ x ∈ ball p ρ,
      T.down x ∈ U ∧ T.down x ∈ ball y (r / 2) ∧ x ∈ ball p δ := by
    have h : T.down ⁻¹' (U ∩ ball y (r / 2)) ∩ ball p δ ∈ 𝓝 p :=
      inter_mem (T.contDiff_down.continuous.continuousAt.preimage_mem_nhds
        (inter_mem (hU.mem_nhds hyU) (ball_mem_nhds y (by positivity))))
        (ball_mem_nhds p hδ)
    obtain ⟨ρ, hρ, h⟩ := Metric.mem_nhds_iff.1 h
    exact ⟨ρ, hρ, fun x hx => ⟨(h hx).1.1, (h hx).1.2, (h hx).2⟩⟩
  have hmapD : ∀ x ∈ Ω.interior ∩ ball p ρ, T.down x ∈ D ∩ ball y (r / 2) := fun x hx =>
    ⟨(hflat x (hρU x hx.2).2.2).1 hx.1, (hρU x hx.2).2.1⟩
  have hvs : ContDiffOn ℝ ∞ (fun x => v (T.down x)) (ball p ρ) :=
    hvU.comp T.contDiff_down.contDiffOn fun x hx => (hρU x hx).1
  refine ⟨ρ, hρ, fun x => v (T.down x), hvs, ?_, ?_, ?_⟩
  · have h1 : ∀ᵐ z, z ∈ D ∩ ball y (r / 2) → v z = w' z :=
      (ae_restrict_iff' (hDo.measurableSet.inter measurableSet_ball)).1 hvw
    have h2 : ∀ᵐ x, T.down x ∈ D ∩ ball y (r / 2) → v (T.down x) = w' (T.down x) := by
      have hmp : MeasurePreserving T.down volume volume :=
        MeasurePreserving.symm (upHomeo T).toMeasurableEquiv T.measurePreserving_up
      exact hmp.quasiMeasurePreserving.ae h1
    refine (ae_restrict_iff' (hΩ.measurableSet.inter measurableSet_ball)).2 ?_
    filter_upwards [h2] with x hx hxm
    rw [hx (hmapD x hxm), hw'def]
    simp only [T.up_down]
  · intro x hx
    set U₁ := Ω.interior ∩ ball p ρ with hU₁
    have hU₁o : IsOpen U₁ := hΩ.inter isOpen_ball
    obtain ⟨V, hV, hxV, hBV⟩ : ∃ V : Set (Point d), IsOpen V ∧ x ∈ V ∧
        ∀ i j α β, ContDiffOn ℝ ∞ (fun z => B z i j α β) V := by
      refine ⟨U₁, hU₁o, hx, fun i j α β => ?_⟩
      obtain ⟨V, _, hsV, h⟩ := hBs i j α β
      exact h.mono fun z hz => hsV (subset_closure hz.1)
    have h := T.ellipticOp_coeff (A := B) (u := fun x => v (T.down x)) (hV.inter isOpen_ball)
      (fun i j α β => (hBV i j α β).mono inter_subset_left) (hvs.mono inter_subset_right)
      (y := T.down x) (by rw [T.up_down]; exact ⟨hxV, hx.2⟩)
    have hc : (fun x => v (T.down x)) ∘ T.up = v := funext fun z => by simp [T.down_up]
    rw [hc, T.up_down] at h
    rw [← h, hve (hmapD x hx)]
    simp [fluxDiv, derivCoord, show ∀ i : Fin d, fluxRow (0 : FluxField d m) i = fun _ => 0 from
      fun i => rfl, T.up_down]
  · intro x hx
    have hxd := hflat x (hρU x hx.2).2.2
    have hfr : T.down x ∈ frontier D := by
      rw [hDo.frontier_eq]
      have hx1 := hx.1
      rw [hΩ.frontier_eq] at hx1
      refine ⟨?_, fun h => hx1.2 (hxd.2 h)⟩
      have h1 : x ∈ closure (ball p δ ∩ Ω.interior) :=
        isOpen_ball.inter_closure ⟨(hρU x hx.2).2.2, hx1.1⟩
      have h2 : MapsTo T.down (ball p δ ∩ Ω.interior) D := fun z hz => (hflat z hz.1).1 hz.2
      exact h2.closure T.contDiff_down.continuous h1
    exact hvb ⟨hfr, (hρU x hx.2).2.1⟩

end BoundaryLayers.DomainElliptic
