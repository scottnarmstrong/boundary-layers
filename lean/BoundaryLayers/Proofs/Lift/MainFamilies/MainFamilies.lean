/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lift.Decay
public import BoundaryLayers.Statements.Lift.Recover
public import BoundaryLayers.Statements.Lift.Solve
import BoundaryLayers.Proofs.Cell.CellColumns.CellColumns
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.FirstFlux.Main
import BoundaryLayers.Proofs.Cell.ProjectedFourier.Main
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology RealInnerProductSpace

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}
private abbrev Arg (d : ℕ) := Point d × ℝ

private def closedCell (d : ℕ) : Set (Point d) :=
  WithLp.ofLp ⁻¹' (univ.pi fun _ => Icc 0 1)

private theorem compactCell (d : ℕ) : IsCompact (closedCell d) :=
  (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).isCompact_preimage.mpr
    (isCompact_univ_pi fun _ => isCompact_Icc)

private theorem mem_closedCell {θ : Point d} (hθ : θ ∈ cell d) : θ ∈ closedCell d :=
  mem_univ_pi.mpr fun i => Ico_subset_Icc_self (hθ i)

private theorem coefficient_zero {A : Coeff d m} (hA : SmoothCoefficients A) :
    ∃ M ≥ 0, CoefficientBound 0 M A := by
  let I := Fin d × Fin d × Fin m × Fin m
  have he (p : I) : ∃ b, ∀ x ∈ closedCell d, ‖A x p.1 p.2.1 p.2.2.1 p.2.2.2‖ ≤ b :=
    (compactCell d).exists_bound_of_continuousOn (hA.2 _ _ _ _).continuous.continuousOn
  choose b hb using he
  obtain ⟨M, hM⟩ := (finite_range b).bddAbove
  refine ⟨max 0 M, le_max_left .., fun k hk x hx i j α β => ?_⟩
  rw [Nat.eq_zero_of_le_zero hk, norm_iteratedFDeriv_zero]
  exact (hb (i,j,α,β) x (mem_closedCell hx)).trans
    ((hM (mem_range_self (i,j,α,β))).trans (le_max_right ..))

private theorem zero_flux : LiftFluxData (0 : Fin d → LiftFunction d m) := by
  refine fun i => ⟨⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩, fun _ _ _ _ => rfl,
    fun r => ?_⟩
  change MemLp (iteratedFDeriv ℝ r (fun _ : Arg d => (0 : Value m))) 2 (cylinderMeasure d)
  rw [iteratedFDeriv_fun_zero]
  exact MemLp.zero' (α := Arg d) (ε := Arg d [×r]→L[ℝ] Value m)
    (p := 2) (μ := cylinderMeasure d)

private theorem dirichlet_forced {A : Coeff d m} {n : Point d} {g : Field d m}
    {v : LiftFunction d m} :
    LiftForced .dirichlet A n g 0 v ↔ DirichletLift A n g v := by
  simp [LiftForced, DirichletLift, LiftEquation, zero_flux]

/-- The adjoint columns have trace minus the cell corrector.
AKMP L819–829 and L1598–1607, SZ17 L642–659. -/
public theorem LiftDirichletLayers.of_inputs
    (solve : LiftForcedSolve.Stmt) (unique : LiftForcedUnique.Stmt) :
    LiftDirichletLayers.Stmt := by
  intro d m hd _ A ℓ χ hA hEll hχ n hn
  obtain ⟨hEll', hA', _⟩ := CellAdjointCoefficients.proof d m ℓ A
  have hs := hA' hA
  have he := hEll' hEll
  obtain ⟨M, hM, hbound⟩ := coefficient_zero hs
  obtain ⟨_, _, hsolve⟩ := solve d 0 hd m ℓ M he.1 hM
  have hcol (k : Fin d) (β : Fin m) : ∃ v,
      DirichletLift (adjoint A) n (fun θ => -χ k β θ) v ∧
      ∀ W, DirichletLift (adjoint A) n (fun θ => -χ k β θ) W → EqOn W v (cylinder d) := by
    let g : Field d m := fun θ => -χ k β θ
    have hg : TorusSmooth g :=
      ⟨(hχ k β).1.neg, fun θ z => congrArg Neg.neg ((hχ k β).2.1 θ z)⟩
    obtain ⟨v, hv, _⟩ := hsolve (adjoint A) he hs hbound .dirichlet n hn
      (by simp) g 0 hg (by simp) zero_flux
    exact ⟨v, dirichlet_forced.mp hv, fun W hW =>
      unique d m (adjoint A) ℓ hs he .dirichlet n hn (by simp) g 0 W v
        (dirichlet_forced.mpr hW) hv⟩
  choose V hV using hcol
  exact ⟨V, hn, hV⟩

/-- The adjoint effective flux identity supplies the Neumann compatibility condition.
SZ16 L736–754 and L2222–2266. -/
private theorem neumann_datum {A : Coeff d m} {χ χstar : Corrector d m} {H : Tensor d m}
    (hA : SmoothCoefficients (adjoint A)) (hc : HasCells A χ χstar H)
    (n : Point d) (k : Fin d) (β : Fin m) :
    CellUnknown (neumannLiftDatum A H χstar n k β) := by
  let F : Fin d → Field d m := fun i =>
    fluxDefect (adjoint A) (effective (adjoint A) χstar) χstar i k β
  have hF : ∀ i, CellUnknown (F i) :=
    (CellFluxDefect.proof d m _ χstar hA hc.2.1 k β).1
  have hH (i : Fin d) (α : Fin m) : effective (adjoint A) χstar i k α β = H k i β α :=
    congrArg (fun B : Coeff d m => B 0 i k α β) hc.2.2.2.2.2.2.2.1
  have hd : neumannLiftDatum A H χstar n k β = fun θ => ∑ i, (-n i) • F i θ := by
    funext θ
    apply PiLp.ext
    intro α
    let L := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin m => ℝ) α
    change _ = L (∑ i, (-n i) • F i θ)
    rw [map_sum]
    simp only [neumannLiftDatum, L, map_smul, F, fluxDefect, map_sub, smul_eq_mul]
    change (∑ i, n i * (H k i β α - _)) = ∑ i, (-n i) * (_ - effective (adjoint A) χstar i k α β)
    simp only [hH]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [PiLp.proj_apply]
    ring
  rw [hd]
  have hi (i : Fin d) : Integrable (fun θ => (-n i) • F i θ) (torus d) :=
    by
      change Integrable ((fun _ : Point d => -n i) • F i) (torus d)
      exact (hF i).2.1.smul_of_top_right (memLp_top_const _)
  refine ⟨⟨ContDiff.sum fun i _ => contDiff_const.fun_smul (hF i).1.1,
    fun θ z => Finset.sum_congr rfl fun i _ => congrArg ((-n i) • ·) ((hF i).1.2 θ z)⟩,
    integrable_finsetSum _ fun i _ => hi i, ?_⟩
  unfold average
  rw [integral_finsetSum _ fun i _ => hi i]
  simp only [integral_smul, show ∀ i, (∫ θ, F i θ ∂torus d) = 0 from
    fun i => (hF i).2.2, smul_zero, Finset.sum_const_zero]

private theorem ae_depth : ∀ᵐ z ∂cylinderMeasure d, 0 < z.2 :=
  (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)).2
    (Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioi)

private theorem nearAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Arg d → E} (hf : SmoothNear (cylinder d) f) {z : Arg d} (hz : 0 ≤ z.2) :
    ContDiffAt ℝ ∞ f z := by
  obtain ⟨U, hU, hsub, h⟩ := hf
  exact h.contDiffAt (hU.mem_nhds (hsub hz))

private theorem nearDirection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Arg d → E} (hf : SmoothNear (cylinder d) f) (a : Arg d) :
    SmoothNear (cylinder d) (fun z => fderiv ℝ f z a) := by
  obtain ⟨U, hU, hsub, h⟩ := hf
  exact ⟨U, hU, hsub, (h.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const⟩

private theorem openEq {E : Type*} {f g : Arg d → E}
    (h : EqOn f g (cylinder d)) {z : Arg d} (hz : 0 < z.2) : f =ᶠ[𝓝 z] g :=
  Filter.Eventually.mono ((isOpen_lt continuous_const continuous_snd).mem_nhds
    (show z ∈ {z : Arg d | 0 < z.2} from hz)) fun _ (hx : 0 < _) => h hx.le

private theorem deriv_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : Arg d → E} (n : Point d) (i : Fin d) {z : Arg d}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    liftDeriv n i (u - v) z = liftDeriv n i u z - liftDeriv n i v z := by
  unfold liftDeriv
  rw [fderiv_sub hu hv]
  rfl

private theorem class_sub {u v : LiftFunction d m} {n : Point d}
    (hu : LiftClass n u) (hv : LiftClass n v) : LiftClass n (u - v) := by
  refine ⟨?_, ?_, fun i r => ?_⟩
  · obtain ⟨U, hU, hsubU, hUu⟩ := hu.1
    obtain ⟨V, hV, hsubV, hVv⟩ := hv.1
    exact ⟨U ∩ V, hU.inter hV, subset_inter hsubU hsubV,
      (hUu.mono inter_subset_left).sub (hVv.mono inter_subset_right)⟩
  · intro t ht θ a
    exact congrArg₂ Sub.sub (hu.2.1 t ht θ a) (hv.2.1 t ht θ a)
  · have he : EqOn (liftDeriv n i (u - v)) (liftDeriv n i u - liftDeriv n i v) (cylinder d) :=
      fun _ hz => deriv_sub n i ((nearAt hu.1 hz).differentiableAt (by simp))
        ((nearAt hv.1 hz).differentiableAt (by simp))
    refine (memLp_congr_ae ?_).mpr ((hu.2.2 i r).sub (hv.2.2 i r))
    filter_upwards [ae_depth (d := d)] with z hz
    rw [((openEq he hz).iteratedFDeriv ℝ r).eq_of_nhds]
    exact (iteratedFDeriv_sub_apply
      ((nearAt (nearDirection hu.1 (project n (basis i), -n i)) hz.le).of_le (by simp))
      ((nearAt (nearDirection hv.1 (project n (basis i), -n i)) hz.le).of_le (by simp)))

private theorem flux_differentiable {A : Coeff d m} {n : Point d} {v : LiftFunction d m}
    (hA : SmoothCoefficients A) (hv : LiftClass n v) (i : Fin d) {z : Arg d} (hz : 0 ≤ z.2) :
    DifferentiableAt ℝ (liftFlux A n v i) z := by
  apply ContDiffAt.differentiableAt (n := ∞) _ (by simp)
  apply contDiffAt_piLp' 2
  intro α
  change ContDiffAt ℝ ∞ (fun x : Arg d => ∑ j, ∑ β,
    A (x.1 - x.2 • n) i j α β * liftDeriv n j v x β) z
  exact ContDiffAt.sum fun j _ => ContDiffAt.sum fun β _ =>
    ((hA.2 i j α β).comp (contDiff_fst.sub (contDiff_snd.smul contDiff_const))).contDiffAt.mul
      ((contDiff_piLp_apply (p := 2) (i := β)).contDiffAt.comp z
        (nearAt (nearDirection hv.1 (project n (basis j), -n j)) hz))

private theorem conormal_unique (unique : LiftForcedUnique.Stmt)
    {A : Coeff d m} {ℓ : ℝ} (hA : SmoothCoefficients A) (hEll : Elliptic ℓ A)
    {n : Point d} (hn : Diophantine n) {b : Field d m} {u v : LiftFunction d m}
    (hu : NeumannLift A n b u) (hv : NeumannLift A n b v) : EqOn u v (cylinder d) := by
  have hflux (i : Fin d) : EqOn (liftFlux A n (u - v) i)
      (liftFlux A n u i - liftFlux A n v i) (cylinder d) := by
    intro z hz
    apply PiLp.ext
    intro α
    change (∑ j, ∑ β, A (z.1 - z.2 • n) i j α β * liftDeriv n j (u - v) z β) =
      (∑ j, ∑ β, A (z.1 - z.2 • n) i j α β * liftDeriv n j u z β) -
      (∑ j, ∑ β, A (z.1 - z.2 • n) i j α β * liftDeriv n j v z β)
    simp only [deriv_sub n _ ((nearAt hu.1.1 hz).differentiableAt (by simp))
      ((nearAt hv.1.1 hz).differentiableAt (by simp)), PiLp.sub_apply, mul_sub,
      Finset.sum_sub_distrib]
  have hw : LiftForced .conormal A n 0 0 (u - v) := by
    refine ⟨zero_flux, class_sub hu.1 hv.1, fun θ t ht => ?_, ?_⟩
    · have hrow (i : Fin d) : liftDeriv n i (liftFlux A n (u - v) i) (θ,t) =
          liftDeriv n i (liftFlux A n u i) (θ,t) - liftDeriv n i (liftFlux A n v i) (θ,t) := by
        rw [← deriv_sub n i (flux_differentiable hA hu.1 i ht.le)
          (flux_differentiable hA hv.1 i ht.le)]
        exact congrArg (fun D : Arg d →L[ℝ] Value m => D (project n (basis i), -n i))
          (openEq (hflux i) ht).fderiv_eq
      simp only [Pi.zero_apply, sub_zero, hrow, Finset.sum_sub_distrib, hu.2.1 θ t ht,
        hv.2.1 θ t ht]
    · obtain ⟨hi, ha, hface⟩ := hu.2.2.2.2
      obtain ⟨hi', ha', hface'⟩ := hv.2.2.2.2
      refine ⟨hi.sub hi', ?_, fun θ => ?_⟩
      · change (∫ θ, u (θ,0) - v (θ,0) ∂torus d) = 0
        rw [integral_sub hi hi', ← average, ← average, ha, ha', sub_zero]
      · have hr (i : Fin d) := hflux i (x := (θ,0)) (show 0 ≤ (0 : ℝ) from le_rfl)
        simp only [Pi.zero_apply, sub_zero, hr, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib,
          hface θ, hface' θ, sub_self]
  have hz : LiftForced .conormal A n 0 0 (0 : LiftFunction d m) := by
    have hd (i : Fin d) : liftDeriv n i (0 : LiftFunction d m) = 0 := by
      funext z
      simp [liftDeriv]
    have hf (i : Fin d) : liftFlux A n 0 i = 0 := by
      funext z
      apply PiLp.ext
      intro α
      change (∑ j, ∑ β, A (z.1-z.2 • n) i j α β * liftDeriv n j (0 : LiftFunction d m) z β) = 0
      simp [hd]
    have hclass : LiftClass n (0 : LiftFunction d m) :=
      ⟨⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩, fun _ _ _ _ => rfl, fun i r => by
        rw [hd]
        exact (zero_flux i).2.2 r⟩
    refine ⟨zero_flux, hclass, ?_, ?_⟩
    · intro θ t ht
      simp [hf, liftDeriv]
    · simp [hf, average]
  intro z hz'
  exact sub_eq_zero.mp (unique d m A ℓ hA hEll .conormal n hn.1 (fun _ => hn)
    0 0 (u - v) 0 hw hz hz')

private theorem measurable_near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] {f : Arg d → E} (hf : SmoothNear (cylinder d) f) :
    AEStronglyMeasurable f (cylinderMeasure d) := by
  have hs : MeasurableSet (cylinder d) := measurableSet_le measurable_const measurable_snd
  have he : (cylinderMeasure d).restrict (cylinder d) = cylinderMeasure d :=
    Measure.restrict_eq_self_of_ae_mem (ae_depth.mono fun _ h => h.le)
  obtain ⟨U, _, hsub, h⟩ := hf
  rw [← he]
  exact (h.continuousOn.mono hsub).aestronglyMeasurable hs

private theorem vertical_fderiv (n : Point d) (hn : ‖n‖ = 1) (v : LiftFunction d m) (z : Arg d) :
    fderiv ℝ v z (0, 1) = -(∑ i, n i • liftDeriv n i v z) := by
  have hn' : ∑ i, n i ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hn, one_pow]
  have he : (∑ i, n i • (project n (basis i), -n i)) = ((0, -1) : Arg d) := by
    apply Prod.ext
    · simp only [Prod.fst_sum, Prod.smul_fst, project, basis, EuclideanSpace.inner_single_right,
        conj_trivial, one_mul, smul_sub, Finset.sum_sub_distrib, smul_smul, ← pow_two]
      rw [sub_eq_zero, ← Finset.sum_smul, hn', one_smul]
      simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
        using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr n
    · simp [Prod.snd_sum, ← pow_two, hn']
  have h := congrArg (fderiv ℝ v z) he
  simp only [map_sum, map_smul] at h
  change (∑ i, n i • liftDeriv n i v z) = _ at h
  rw [show ((0, -1) : Arg d) = -((0, 1) : Arg d) by simp, map_neg] at h
  rw [h, neg_neg]

private theorem timeDerivative {v : LiftFunction d m} (hv : SmoothNear (cylinder d) v)
    (θ : Point d) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => v (θ, s)) (fderiv ℝ v (θ, t) (0, 1)) t := by
  have h : HasDerivAt (fun s : ℝ => (θ, s)) (0, 1) t :=
    (hasDerivAt_const t θ).prodMk (hasDerivAt_id t)
  exact ((nearAt hv ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t h

private theorem bounded_of_tail {n : Point d} {κ K : ℝ} (hn : ‖n‖ = 1) (hκ : 0 < κ)
    {v : LiftFunction d m} (hv : LiftClass n v)
    (hdec : ∀ i θ t, 0 ≤ t → ‖liftDeriv n i v (θ,t)‖ ≤ K * (1 + κ * t)⁻¹ ^ 2) :
    MemLp v ⊤ (cylinderMeasure d) := by
  let D := (∑ i, ‖n i‖) * K
  obtain ⟨C, hC⟩ := (compactCell d).exists_bound_of_continuousOn
    (contDiff_iff_contDiffAt.mpr (fun θ =>
      (nearAt hv.1 (z := (θ,0)) le_rfl).comp θ
        (contDiffAt_id.prodMk contDiffAt_const)) |>.continuous |>.continuousOn)
  refine memLp_top_of_bound (measurable_near hv.1) (C + D / κ) ?_
  filter_upwards [ae_depth (d := d)] with z hz
  obtain ⟨θ, hθ, k, he⟩ := TorusCellRepresentative.proof d z.1
  let p (s : ℝ) := D * (s / (1 + κ * s))
  have hden (s : ℝ) (hs : 0 ≤ s) : 0 < 1 + κ * s := by positivity
  have hp (s : ℝ) (hs : 0 ≤ s) : HasDerivAt p (D * (1 + κ * s)⁻¹ ^ 2) s := by
    have h := ((hasDerivAt_id s).div
      ((hasDerivAt_const s (1 : ℝ)).add ((hasDerivAt_id s).const_mul κ)) (hden s hs).ne').const_mul D
    change HasDerivAt p (D * ((1 * (1 + κ * s) - s * (0 + κ * 1)) / (1 + κ * s) ^ 2)) s at h
    convert h using 1
    field_simp [(hden s hs).ne']
    ring
  have hc : ContinuousOn (fun s => D * (1 + κ * s)⁻¹ ^ 2) (Icc 0 z.2) :=
    continuousOn_const.mul (((continuousOn_const.add (continuousOn_const.mul continuousOn_id) :
      ContinuousOn (fun s : ℝ => 1 + κ * s) (Icc 0 z.2)).inv₀
        (fun s hs => (hden s hs.1).ne')).pow 2)
  have hb (s : ℝ) (hs : 0 ≤ s) : ‖fderiv ℝ v (θ,s) (0,1)‖ ≤ D * (1 + κ * s)⁻¹ ^ 2 := by
    rw [vertical_fderiv n hn, norm_neg]
    unfold D
    rw [mul_assoc, Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hdec i θ s hs) (norm_nonneg _))
  have hI : IntervalIntegrable (fun s => D * (1 + κ * s)⁻¹ ^ 2) volume 0 z.2 :=
    hc.intervalIntegrable_of_Icc hz.le
  have hdist := norm_sub_le_integral_of_norm_deriv_le_of_le hz.le
    (fun s hs => (timeDerivative hv.1 θ hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (timeDerivative hv.1 θ hs.1.le).differentiableAt.differentiableWithinAt)
    (ae_of_all _ fun s hs => by rw [(timeDerivative hv.1 θ hs.1.le).deriv]; exact hb s hs.1.le) hI
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hp s ((uIcc_of_le hz.le ▸ hs).1)) hI, show p 0 = 0 by simp [p], sub_zero] at hdist
  have hD : 0 ≤ D := le_trans (norm_nonneg _) (by simpa using hb 0 le_rfl)
  have hpt : p z.2 ≤ D / κ := by
    have h : z.2 / (1 + κ * z.2) ≤ 1 / κ := by
      rw [div_le_div_iff₀ (hden _ hz.le) hκ]
      nlinarith
    simpa only [p, div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left h hD
  have hper : v (θ + lattice k,z.2) = v (θ,z.2) := hv.2.1 _ hz.le θ k
  change ‖v (z.1,z.2)‖ ≤ C + D / κ
  rw [he, hper]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add (hdist.trans hpt)
    (hC θ (mem_closedCell hθ)) |>.trans_eq (add_comm _ _))

private theorem tail_pointwise (tail : LiftTailEnergy.Stmt) (slab : LiftSlabInterpolation.Stmt)
    {A : Coeff d m} {ℓ : ℝ} (hd : 2 ≤ d) (hA : SmoothCoefficients A) (he : Elliptic ℓ A)
    {n : Point d} {κ : ℝ} (hn : ‖n‖ = 1) (hκ : 0 < κ) (hκ' : κ ≤ 1)
    (hgood : ∀ z : Fin d → ℤ, z ≠ 0 → κ * ‖lattice z‖ ^ (-2 : ℝ) ≤ ‖project n (lattice z)‖)
    {v : LiftFunction d m} (hv : LiftClass n v) (heq : LiftEquation A n v) :
    ∃ K : ℝ, ∀ i θ t, 0 ≤ t → ‖liftDeriv n i v (θ,t)‖ ≤ K * (1 + κ * t)⁻¹ ^ 2 := by
  obtain ⟨k, hk⟩ := slab d 0 (1/2) (by norm_num) (by norm_num)
  obtain ⟨C, hC, hslab⟩ := hk m
  let r := 8 * (4 + 1) + d + 6
  let B := max 0 (max (liftGradJet n v r) (liftGradJet n v k))
  have hr : liftGradJet n v r ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hk' : liftGradJet n v k ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hB : 0 ≤ B := le_max_left _ _
  obtain ⟨M, hM, hbound⟩ := coefficient_zero hA
  obtain ⟨D, hD, htail⟩ := tail d 4 hd m ℓ M B he.1 hM
  refine ⟨C * D ^ (1/2 : ℝ) * B ^ (1/2 : ℝ), fun i θ t ht => ?_⟩
  have hT := htail A he hA hbound n κ hn hκ hκ' hgood v hv heq hr t ht
  have hm : (cylinderMeasure d).restrict {z | t < z.2 ∧ z.2 < t + 1} ≤
      (cylinderMeasure d).restrict {z | t < z.2} :=
    Measure.restrict_mono (fun _ h => h.1) le_rfl
  have hnorm := (ENNReal.toReal_mono hT.1.eLpNorm_ne_top (eLpNorm_mono_measure _ hm)).trans hT.2
  have hL := (hslab n v hv t B ht hB hk').1 i θ
  simp only [norm_iteratedFDeriv_zero, show 1 - (1/2 : ℝ) = 1/2 by norm_num] at hL
  refine hL.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow ENNReal.toReal_nonneg hnorm (by norm_num : 0 ≤ (1/2 : ℝ))) hC.le)
    (Real.rpow_nonneg hB _)).trans_eq ?_)
  have hb : 0 ≤ 1 + κ * t := by positivity
  rw [Real.mul_rpow hD.le (Real.rpow_nonneg hb _), ← Real.rpow_mul hb]
  norm_num
  ring

local instance torusFinite (d : ℕ) : IsFiniteMeasure (torus d) :=
  ⟨by rw [(TorusQuotientMeasure.proof d).2]; simp⟩

private abbrev depthMeasure : Measure ℝ := volume.restrict (Ioi 0)

private theorem slice_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Arg d → E} (hf : SmoothNear (cylinder d) f) {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ ∞ (fun θ => f (θ,t)) :=
  contDiff_iff_contDiffAt.mpr fun θ =>
    (nearAt hf ht).comp θ (contDiffAt_id.prodMk contDiffAt_const)

private theorem phase_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Arg d → E} (hf : SmoothNear (cylinder d) f) (θ a : Point d) {t : ℝ}
    (ht : 0 ≤ t) :
    fderiv ℝ (fun x => f (x,t)) θ a = fderiv ℝ f (θ,t) (a,0) := by
  let L := (ContinuousLinearMap.id ℝ (Point d)).prod (0 : Point d →L[ℝ] ℝ)
  have hL : HasFDerivAt (fun x : Point d => (x,t)) L θ :=
    (hasFDerivAt_id θ).prodMk (hasFDerivAt_const t θ)
  exact congrArg (fun D : Point d →L[ℝ] E => D a)
    (((nearAt hf (z := (θ,t)) ht).differentiableAt (by simp)).hasFDerivAt.comp θ hL).fderiv

private theorem fiber_square {f : Arg d → ℂ} (hf : SmoothNear (cylinder d) f) {t : ℝ}
    (ht : 0 ≤ t) :
    normLp 2 (torus d) (fun θ => f (θ,t)) ^ 2 = ∫ θ, ‖f (θ,t)‖ ^ 2 ∂torus d := by
  have h := (slice_smooth hf ht).continuous.aestronglyMeasurable (μ := torus d)
  unfold normLp exponent
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) h]
  norm_num [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.sq_sqrt
    (integral_nonneg fun _ => sq_nonneg _)]

private theorem fiber_mem {f : Arg d → ℂ} (hf : SmoothNear (cylinder d) f)
    (hm : MemLp f 2 (cylinderMeasure d)) :
    MemLp (fun t => normLp 2 (torus d) (fun θ => f (θ,t))) 2 depthMeasure := by
  have hi := ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm).integral_prod_right
  let g := fun t => normLp 2 (torus d) (fun θ => f (θ,t))
  have he : g =ᵐ[depthMeasure] fun t => Real.sqrt (∫ θ, ‖f (θ,t)‖ ^ 2 ∂torus d) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    rw [← fiber_square hf ht.le, Real.sqrt_sq (by exact lpNorm_nonneg)]
  apply (memLp_two_iff_integrable_sq
    ((Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable).congr he.symm)).mpr
  refine hi.congr ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  exact (fiber_square hf ht.le).symm

private theorem mem_of_fiber {f : Arg d → ℂ} (hf : SmoothNear (cylinder d) f)
    (hm : MemLp (fun t => normLp 2 (torus d) (fun θ => f (θ,t))) 2 depthMeasure) :
    MemLp f 2 (cylinderMeasure d) := by
  apply (memLp_two_iff_integrable_sq_norm (measurable_near hf)).mpr
  apply (integrable_prod_iff' ((measurable_near hf).norm.pow 2)).mpr
  constructor
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact (((slice_smooth hf ht.le).continuous.norm.pow 2).continuousOn.integrableOn_compact
      (compactCell d)).mono_set fun _ hx => mem_closedCell hx
  · refine ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm).congr ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    change normLp 2 (torus d) (fun θ => f (θ,t)) ^ 2 = ∫ θ, ‖‖f (θ,t)‖ ^ 2‖ ∂torus d
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using fiber_square hf ht.le

private def phaseWord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    List (Fin d) → (Arg d → E) → Arg d → E
  | [], f => f
  | i :: w, f => fun z => fderiv ℝ (phaseWord w f) z (basis i, 0)

private theorem word_near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Arg d → E} (hf : SmoothNear (cylinder d) f) (w : List (Fin d)) :
    SmoothNear (cylinder d) (phaseWord w f) := by
  induction w with
  | nil => exact hf
  | cons i w ih => exact nearDirection ih (basis i,0)

private theorem word_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Arg d → E} (hf : SmoothNear (cylinder d) f) (w : List (Fin d)) {t : ℝ} (ht : 0 ≤ t) :
    cellDerivs w (fun θ => f (θ,t)) = fun θ => phaseWord w f (θ,t) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [cellDerivs, ih, phaseWord]
    exact funext fun θ => phase_deriv (word_near hf w) θ _ ht

private theorem word_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Arg d → E} (hf : SmoothNear (cylinder d) f) (w : List (Fin d))
    {z : Arg d} (hz : 0 < z.2) :
    phaseWord w f z = iteratedFDeriv ℝ w.length f z (fun j => (basis (w.get j), 0)) := by
  induction w generalizing z with
  | nil => simp [phaseWord, iteratedFDeriv_zero_apply]
  | cons i w ih =>
    have h : phaseWord w f =ᶠ[𝓝 z] fun x =>
        iteratedFDeriv ℝ w.length f x (fun j => (basis (w.get j), 0)) :=
      Filter.Eventually.mono ((isOpen_lt continuous_const continuous_snd).mem_nhds
        (show z ∈ {x : Arg d | 0 < x.2} from hz)) fun _ hx => ih hx
    change fderiv ℝ (phaseWord w f) z (basis i, 0) =
      iteratedFDeriv ℝ (w.length + 1) f z (fun j => (basis ((i :: w).get j), 0))
    rw [h.fderiv_eq]
    have hd := (nearAt hf hz.le).differentiableAt_iteratedFDeriv
      (m := w.length) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _))
    exact (hd.iteratedFDeriv_succ_apply_left' (m := fun j => (basis ((i :: w).get j), 0))).symm

private theorem projected_jets {v : LiftFunction d m} {n : Point d} (hn : ‖n‖ = 1)
    (hv : LiftClass n v) (i : Fin d) (r : ℕ) :
    MemLp (iteratedFDeriv ℝ r (fun z => fderiv ℝ v z (project n (basis i), 0)))
      2 (cylinderMeasure d) := by
  let G := fun j => liftDeriv n j v
  let a (j : Fin d) := n i * n j
  let S : LiftFunction d m := fun z => ∑ j, a j • G j z
  have he : (fun z => fderiv ℝ v z (project n (basis i), 0)) = G i - S := by
    funext z
    have h := map_sub (fderiv ℝ v z) (project n (basis i), -n i) ((-n i) • ((0,1) : Arg d))
    have harg : (project n (basis i), -n i) - (-n i) • ((0,1) : Arg d) =
        (project n (basis i), 0) := by ext <;> simp
    rw [harg, map_smul, vertical_fderiv n hn, smul_neg, neg_smul, neg_neg, Finset.smul_sum] at h
    simpa only [G, S, a, Pi.sub_apply, smul_smul, liftDeriv] using h
  rw [he]
  let J := fun j => iteratedFDeriv ℝ r (G j)
  have hS : MemLp (fun z => ∑ j, a j • J j z) 2 (cylinderMeasure d) :=
    memLp_finsetSum Finset.univ (f := fun j z => a j • J j z) fun j _ =>
      (hv.2.2 j r).const_smul (a j)
  refine (memLp_congr_ae ?_).mpr ((hv.2.2 i r).sub hS)
  filter_upwards [ae_depth (d := d)] with z hz
  have hd (j : Fin d) : ContDiffAt ℝ (r : ℕ∞ω) (G j) z :=
    (nearAt (nearDirection hv.1 (project n (basis j), -n j)) hz.le).of_le (by simp)
  have hds : ContDiffAt ℝ (r : ℕ∞ω) S z :=
    ContDiffAt.sum fun j _ => contDiffAt_const.fun_smul (hd j)
  rw [iteratedFDeriv_sub_apply (hd i) hds]
  change J i z - iteratedFDeriv ℝ r S z = J i z - ∑ j, a j • J j z
  congr 1
  unfold S
  rw [iteratedFDeriv_fun_sum_apply (fun j _ => contDiffAt_const.fun_smul (hd j))]
  exact Finset.sum_congr rfl fun j _ => iteratedFDeriv_const_smul_apply' (hd j)

private theorem near_linear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Arg d → E}
    (hf : SmoothNear (cylinder d) f) (L : E →L[ℝ] F) : SmoothNear (cylinder d) (L ∘ f) := by
  obtain ⟨U, hU, hsub, h⟩ := hf
  exact ⟨U, hU, hsub, L.contDiff.comp_contDiffOn h⟩

private theorem word_mem_complex {v : LiftFunction d m} {n : Point d} (hn : ‖n‖ = 1)
    (hv : LiftClass n v) (L : Value m →L[ℝ] ℂ) (j : Fin d) (w : List (Fin d)) :
    MemLp (phaseWord w (L ∘ fun z => fderiv ℝ v z (project n (basis j),0)))
      2 (cylinderMeasure d) := by
  let p : LiftFunction d m := fun z => fderiv ℝ v z (project n (basis j),0)
  have hp : SmoothNear (cylinder d) p := nearDirection hv.1 _
  let a : Fin w.length → Arg d := fun k => (basis (w.get k), 0)
  have hm : MemLp (fun z => ‖L‖ * ‖iteratedFDeriv ℝ w.length p z‖) 2 (cylinderMeasure d) :=
    (projected_jets hn hv j w.length).norm.const_smul ‖L‖
  refine MemLp.mono' (g := fun z => ‖L‖ * ‖iteratedFDeriv ℝ w.length p z‖) hm
    (measurable_near (word_near (near_linear hp L) w)) ?_
  filter_upwards [ae_depth (d := d)] with z hz
  rw [word_eval (near_linear hp L) w hz, L.iteratedFDeriv_comp_left (nearAt hp hz.le) (by simp)]
  change ‖L (iteratedFDeriv ℝ w.length p z a)‖ ≤ _
  refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  simpa [a, Prod.norm_def, basis, EuclideanSpace.single, PiLp.norm_single] using (ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ w.length p z) a)

private theorem full_phase {n : Point d} {κ : ℝ} (hn : ‖n‖ = 1) (hk : 0 < κ)
    (hgood : ∀ z : Fin d → ℤ, z ≠ 0 → κ * ‖lattice z‖ ^ (-2 : ℝ) ≤ ‖project n (lattice z)‖)
    {v : LiftFunction d m} (hv : LiftClass n v) (i : Fin d) :
    MemLp (fun z => fderiv ℝ v z (basis i, 0)) 2 (cylinderMeasure d) := by
  apply MemLp.of_eval_piLp
  intro α
  let L := Complex.ofRealCLM.comp (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin m => ℝ) α)
  let p (j : Fin d) : Arg d → ℂ := L ∘ fun z => fderiv ℝ v z (project n (basis j),0)
  let q : Arg d → ℂ := L ∘ fun z => fderiv ℝ v z (basis i,0)
  have hp j : SmoothNear (cylinder d) (p j) := near_linear (nearDirection hv.1 _) L
  have hq : SmoothNear (cylinder d) q := near_linear (nearDirection hv.1 _) L
  obtain ⟨C, hC, hcontrol⟩ := TorusTangentialControl.proof d 1
  let N (j : Fin d) (a : Fin (1 + 2) → Fin d) (t : ℝ) :=
    normLp 2 (torus d) (fun θ => phaseWord (List.ofFn a) (p j) (θ,t))
  have hN j a : MemLp (N j a) 2 depthMeasure :=
    fiber_mem (word_near (hp j) _) (word_mem_complex hn hv L j _)
  have hsum : MemLp (fun t => (C / κ) * ∑ j, ∑ a, N j a t) 2 depthMeasure :=
    (memLp_finsetSum Finset.univ (f := fun j t => ∑ a, N j a t) fun j _ =>
      memLp_finsetSum Finset.univ (f := N j) fun a _ => hN j a).const_smul (C / κ)
  have hbound (t : ℝ) (ht : 0 < t) :
      normLp 2 (torus d) (fun θ => q (θ,t)) ≤ (C / κ) * ∑ j, ∑ a, N j a t := by
    let u : Point d → ℂ := L ∘ fun θ => v (θ,t)
    have hu : TorusSmooth u := ⟨L.contDiff.comp (slice_smooth hv.1 ht.le),
      fun θ k => congrArg L (hv.2.1 t ht.le θ k)⟩
    have hd (θ x : Point d) : fderiv ℝ u θ x = L (fderiv ℝ v (θ,t) (x,0)) := by
      have h := (L.hasFDerivAt.comp θ ((slice_smooth hv.1 ht.le).differentiable
        (by simp) θ).hasFDerivAt).fderiv
      change fderiv ℝ u θ = _ at h
      rw [h]
      exact congrArg L (phase_deriv hv.1 θ x ht.le)
    have he : cellDerivs [i] (fun θ => u θ - average u) = fun θ => q (θ,t) := by
      funext θ
      change fderiv ℝ (fun θ => u θ - average u) θ (basis i) = _
      rw [fderiv_sub_const, hd]
      rfl
    have hr (j : Fin d) (a : Fin (1 + 2) → Fin d) :
        cellDerivs (List.ofFn a) (fun θ => fderiv ℝ u θ (project n (basis j))) =
          fun θ => phaseWord (List.ofFn a) (p j) (θ,t) := by
      rw [show (fun θ => fderiv ℝ u θ (project n (basis j))) = fun θ => p j (θ,t)
        from funext fun θ => hd θ _]
      exact word_slice (hp j) _ ht.le
    simpa only [he, hr, N] using hcontrol n κ hn hk hgood u hu [i] (by simp)
  have hqm : MemLp q 2 (cylinderMeasure d) := by
    apply mem_of_fiber hq
    refine hsum.mono' ?_ ?_
    · refine (Real.continuous_sqrt.comp_aestronglyMeasurable
        ((measurable_near hq).norm.pow 2).prod_swap.integral_prod_right').congr ?_
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      change √(∫ θ, ‖q (θ,t)‖ ^ 2 ∂torus d) = normLp 2 (torus d) (fun θ => q (θ,t))
      rw [← fiber_square hq ht.le]
      exact Real.sqrt_sq lpNorm_nonneg
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (show 0 ≤ normLp 2 (torus d) (fun θ => q (θ,t)) from lpNorm_nonneg)]
      exact hbound t ht
  convert Complex.reCLM.comp_memLp' hqm using 1
  funext z
  change _ = Complex.reCLM (L (fderiv ℝ v z (basis i,0)))
  simp [L]

/-- The homogeneous tail bounds the profile by depth integration. The Fourier
estimate controls the full phase gradient. AKMP L819–838, SZ16 L1020–1049,
and SZ17 L1230–1253. -/
public theorem LiftNeumannClass.of_inputs (tail : LiftTailEnergy.Stmt)
    (slab : LiftSlabInterpolation.Stmt) : LiftNeumannClass.Stmt := by
  intro d m hd _ A ℓ hA hEll n hn v hv heq
  obtain ⟨hunit, κ₀, hk₀, hgood₀⟩ := hn
  let κ := min κ₀ 1
  have hk : 0 < κ := lt_min hk₀ zero_lt_one
  have hgood z hz := (mul_le_mul_of_nonneg_right (min_le_left κ₀ 1)
    (Real.rpow_nonneg (norm_nonneg _) (-2 : ℝ))).trans (hgood₀ z hz)
  obtain ⟨K, hK⟩ := tail_pointwise tail slab hd hA hEll hunit hk (min_le_right _ _) hgood hv heq
  exact ⟨bounded_of_tail hunit hk hv hK, full_phase hunit hk hgood hv⟩

/-- Solve each mean-free adjoint conormal column in the energy class and
retain the exact boundary mean normalization. SZ16 L1039–1061 and L2222–2269. -/
public theorem LiftNeumannLayers.of_inputs
    (tail : LiftTailEnergy.Stmt) (slab : LiftSlabInterpolation.Stmt)
    (solve : LiftConormalSolve.Stmt) (unique : LiftForcedUnique.Stmt) : LiftNeumannLayers.Stmt := by
  intro d m hd hm A ℓ χ χstar H hA hEll hc n hn
  obtain ⟨hEll', hA', _⟩ := CellAdjointCoefficients.proof d m ℓ A
  have hs := hA' hA
  have he := hEll' hEll
  have hcol (k : Fin d) (β : Fin m) : ∃ v,
      NeumannLift (adjoint A) n (neumannLiftDatum A H χstar n k β) v ∧
      ∀ W, NeumannLift (adjoint A) n (neumannLiftDatum A H χstar n k β) W →
        EqOn W v (cylinder d) := by
    let b := neumannLiftDatum A H χstar n k β
    obtain ⟨v, hv, heq, hi, ha, hf⟩ := solve d m hd hm (adjoint A) ℓ hs he n hn b 0
      (neumann_datum hs hc n k β) zero_flux
    have hvEq : LiftEquation (adjoint A) n v := by simpa [LiftEquation] using heq
    obtain ⟨hb, hp⟩ := LiftNeumannClass.of_inputs tail slab d m hd hm
      (adjoint A) ℓ hs he n hn v hv hvEq
    have hvN : NeumannLift (adjoint A) n b v :=
      ⟨hv, hvEq, hb, hp, hi, ha, by simpa using hf⟩
    exact ⟨v, hvN, fun W hW => conormal_unique unique hs he hn hW hvN⟩
  choose V hV using hcol
  exact ⟨V, hn, hV⟩

end BoundaryLayers
