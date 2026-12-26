/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lip.Rate
public import BoundaryLayers.Statements.Lip.UniformInputs
public import BoundaryLayers.Statements.Found.Estimates
public import BoundaryLayers.Statements.Found.Loads
public import BoundaryLayers.Statements.Found.Poincare
public import BoundaryLayers.Statements.Found.Solvability
public import BoundaryLayers.Statements.Found.Trace
public import BoundaryLayers.Statements.Rate.Problems
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Found.ConvexPoincareAndHardy.PoincareHardy
import BoundaryLayers.Proofs.Cell.PeriodicParts.Main
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import BoundaryLayers.Proofs.Found.CoerciveGradientSpaceSolve.EnergySolve
import BoundaryLayers.Proofs.Lip.Cutoff.Main
public import BoundaryLayers.Proofs.Lip.FixedRate.TraceTest
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import BoundaryLayers.Proofs.Found.LocalizedScalarAndFluxLoads.Main
import BoundaryLayers.Proofs.Found.MultiplicativeTraces.Main
import BoundaryLayers.Proofs.Found.SmoothAndCompactEnergyDensity.Main

/-! The fixed-domain common-load estimate at the cutoff scale of SLN L2872–2888
and L3547–3557. The mean of the corrector is retained when both Neumann
solutions have zero volume mean, as in SZ16 L3485–3491 and L3725–3727. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.FixedRate

variable {d m : ℕ}

public theorem smooth_global {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Point d)} {f : Point d → E} (hf : ContDiff ℝ ∞ f) : SmoothNear S f :=
  ⟨univ, isOpen_univ, subset_univ _, hf.contDiffOn⟩

public theorem smooth_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Point d)} {f : Point d → E} (hf : SmoothNear S f) :
    SmoothNear S (fderiv ℝ f) := by
  obtain ⟨O, hO, hS, h⟩ := hf
  exact ⟨O, hO, hS, h.fderiv_of_isOpen hO (by simp)⟩

public theorem smooth_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Point d)} {f g : Point d → E} (hf : SmoothNear S f) (hg : SmoothNear S g) :
    SmoothNear S (f - g) := by
  obtain ⟨U, hU, hSU, hf⟩ := hf
  obtain ⟨V, hV, hSV, hg⟩ := hg
  exact ⟨U ∩ V, hU.inter hV, subset_inter hSU hSV,
    (hf.mono inter_subset_left).sub (hg.mono inter_subset_right)⟩

public theorem smooth_grad {S : Set (Point d)} {f : Field d m} (hf : SmoothNear S f) :
    SmoothNear S (gradVec f) := by
  obtain ⟨O, hO, hS, h⟩ := smooth_deriv hf
  exact ⟨O, hO, hS, (pack d m).contDiff.comp_contDiffOn h⟩

public theorem smooth_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (Ω : Domain d) {u : Point d → E} (hu : SmoothNear (closure Ω.interior) u) :
    MemLp u 2 (bulk Ω) := by
  obtain ⟨O, _, hO, h⟩ := hu
  have hc := h.continuousOn.mono hO
  have : IsFiniteMeasure (bulk Ω) := isFiniteMeasure_restrict.mpr Ω.bounded.measure_lt_top.ne
  obtain ⟨C, hC⟩ := Ω.bounded.isCompact_closure.bddAbove_image hc.norm
  have hm : AEStronglyMeasurable u (bulk Ω) :=
    (aemeasurable_restrict_of_measurable_subtype (referenceOpen Ω).measurableSet
      (hc.mono subset_closure).domRestrict.measurable).aestronglyMeasurable
  apply (memLp_const (p := 2) (μ := bulk Ω) (1 : ℝ)).of_le_mul hm
  filter_upwards [ae_restrict_mem (referenceOpen Ω).measurableSet] with x hx
  simpa using hC (mem_image_of_mem _ (subset_closure hx))

public theorem exponent_two : exponent 2 = 2 := by norm_num [exponent]

public theorem norm_le {E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {μ : Measure (Point d)} {u : Point d → E} {v : Point d → G} {C : ℝ}
    (hC : 0 ≤ C) (hu : AEStronglyMeasurable u μ) (hv : MemLp v 2 μ)
    (h : ∀ᵐ x ∂μ, ‖u x‖ ≤ C * ‖v x‖) :
    normLp 2 μ u ≤ C * normLp 2 μ v := by
  have he : ∀ᵐ x ∂μ, ‖u x‖ ≤ ‖(C • v) x‖ := by
    simpa only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hC] using h
  simp only [normLp, exponent_two]
  calc
    _ ≤ lpNorm (C • v) 2 μ := by
      simp only [← toReal_eLpNorm]
      exact ENNReal.toReal_mono (hv.const_smul C).eLpNorm_ne_top (eLpNorm_mono_ae hu he)
    _ = _ := by rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg hC]

public theorem norm_sub_le {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (Point d)} {f g : Point d → E}
    (hf : MemLp f 2 μ) (_hg : MemLp g 2 μ) :
    normLp 2 μ (f - g) ≤ normLp 2 μ f + normLp 2 μ g := by
  simpa only [normLp, exponent_two] using lpNorm_sub_le hf (by norm_num : 1 ≤ (2 : ℝ≥0∞)) (g := g)

public theorem norm_add_le {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (Point d)} {f g : Point d → E}
    (hf : MemLp f 2 μ) (_hg : MemLp g 2 μ) :
    normLp 2 μ (f + g) ≤ normLp 2 μ f + normLp 2 μ g := by
  simpa only [normLp, exponent_two] using lpNorm_add_le hf (by norm_num : 1 ≤ (2 : ℝ≥0∞)) (g := g)

public theorem average_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {μ : Measure (Point d)} [IsFiniteMeasure μ]
    {f : Point d → E} (hf : MemLp f 2 μ) :
    normLp 2 μ (fun _ => ⨍ x, f x ∂μ) ≤ normLp 2 μ f := by
  let c := ⨍ x, f x ∂μ
  have hc : MemLp (fun _ => c) 2 μ := memLp_const c
  let a := hc.toLp (fun _ => c)
  let b := hf.toLp f
  have he : inner ℝ a a = inner ℝ a b := by
    rw [(inner_toLp hc hc).2, (inner_toLp hc hf).2,
      integral_inner (integrable_const c), integral_inner (hf.integrable (by norm_num))]
    congr 1
    exact integral_average μ f
  have hb : ‖a‖ * ‖a‖ ≤ ‖a‖ * ‖b‖ := by
    rw [← real_inner_self_eq_norm_mul_norm, he]
    exact real_inner_le_norm _ _
  rw [← norm_toLp hc, ← norm_toLp hf]
  change ‖a‖ ≤ ‖b‖
  rcases eq_or_lt_of_le (norm_nonneg a) with h | h
  · rw [← h]
    exact norm_nonneg b
  · exact le_of_mul_le_mul_left hb h

public theorem deriv_bound (d m : ℕ) :
    ∃ K > 0, ∀ L : Point d →L[ℝ] Value m, ‖L‖ ≤ K * ‖pack d m L‖ := by
  have inj : Function.Injective (pack d m) := by
    intro L M he
    have hi (i : Fin d) : L (basis i) = M (basis i) := by
      apply WithLp.ofLp_injective 2
      funext α
      exact congrArg (fun w : Vec (Fin d × Fin m) => w (i, α)) he
    apply ContinuousLinearMap.coe_injective
    exact (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext (by
      intro i
      simpa [basis] using hi i)
  obtain ⟨K, hK, hk⟩ := (pack d m).toLinearMap.injective_iff_antilipschitz.mp inj
  refine ⟨K, by exact_mod_cast hK, fun L => ?_⟩
  have h := antilipschitzWith_iff_le_mul_dist.mp hk L 0
  simpa only [dist_zero_right, ContinuousLinearMap.coe_coe, map_zero] using h

public theorem flux_div_bound (d m : ℕ) :
    ∃ K > 0, ∀ (G : FluxField d m) (x : Point d), DifferentiableAt ℝ G x →
      ‖fluxDiv G x‖ ≤ K * ‖fderiv ℝ G x‖ := by
  let L : (Point d →L[ℝ] Vec (Fin d × Fin m)) →L[ℝ] Value m :=
    ∑ i, (row (m := m) i).comp (ContinuousLinearMap.apply ℝ _ (basis i))
  refine ⟨‖L‖ + 1, by positivity, fun G x hG => ?_⟩
  have he : fluxDiv G x = L (fderiv ℝ G x) := by
    unfold fluxDiv
    simp only [L, _root_.sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply]
    apply Finset.sum_congr rfl
    intro i _
    change fderiv ℝ ((row i) ∘ G) x (basis i) = _
    exact congrArg (fun D : Point d →L[ℝ] Value m => D (basis i))
      (((row i).hasFDerivAt).comp x hG.hasFDerivAt).fderiv
  rw [he]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))


public theorem effective_of_potential {A : Coeff d m} {H : Tensor d m}
    {χ : Corrector d m} {Φ : FluxPotential d m}
    (hΦ : HasFluxPotential A H χ Φ) : H = effective A χ := by
  have : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩
  funext i k
  ext α β
  let R (l : Fin d) := derivCoord l (Φ l i k β)
  have hint (l : Fin d) : Integrable (R l) (torus d) :=
    (TorusAverageDeriv.proof d (Φ l i k β) ⟨(hΦ.1 l i k β).1, (hΦ.1 l i k β).2.1⟩ l).1
  have hzero (l : Fin d) : (∫ x, R l x ∂torus d) = 0 :=
    (TorusAverageDeriv.proof d (Φ l i k β) ⟨(hΦ.1 l i k β).1, (hΦ.1 l i k β).2.1⟩ l).2
  have hflux (x : Point d) : flux A (fun z => affine k β z + χ k β z) i x α =
      (∑ l, R l x α) + H i k α β := by
    have he := congrArg (fun v : Value m => v α) (hΦ.2 i k β x)
    change flux A (fun z => affine k β z + χ k β z) i x α - H i k α β =
      (∑ l, R l x) α at he
    simp only [WithLp.ofLp_sum, Finset.sum_apply] at he
    linarith
  change H i k α β =
    ∫ x, flux A (fun z => affine k β z + χ k β z) i x α ∂torus d
  simp_rw [hflux]
  rw [integral_add (integrable_finsetSum _ (fun l _ => (hint l).eval_piLp α))
    (integrable_const _), integral_finsetSum _ (fun l _ => (hint l).eval_piLp α)]
  have h (l : Fin d) : (∫ x, R l x α ∂torus d) = 0 := by
    rw [← eval_integral_piLp (fun γ => (hint l).eval_piLp γ), hzero l]
    rfl
  simp only [h, Finset.sum_const_zero, integral_const, probReal_univ, one_smul, zero_add]

public theorem oscillating_smooth {A : Coeff d m} (hA : SmoothCoefficients A)
    (ε : ℝ) (S : Set (Point d)) : SmoothCoeffNear S (oscillating A ε) :=
  fun i j α β => smooth_global ((hA.2 i j α β).comp (contDiff_id.const_smul ε⁻¹))

public theorem constant_bound (H : Tensor d m) :
    ∃ M ≥ 0, ScaledCoeffBound 1 1 univ M (fun _ => H) := by
  let entries : Fin d × Fin d × Fin m × Fin m → ℝ :=
    fun i => ‖H i.1 i.2.1 i.2.2.1 i.2.2.2‖
  obtain ⟨M, hM⟩ := (finite_range entries).bddAbove
  refine ⟨max M 0, le_max_right _ _, fun i j α β k hk x _ => ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero]
    exact (hM (mem_range_self (f := entries) (i, j, α, β))).trans (le_max_left M 0)
  · simp

public theorem reference_ball (Ω : Domain d) (hd : 2 ≤ d) :
    ∃ p ∈ boundary Ω, ∃ R > 0, Ω.interior ⊆ Metric.ball p R := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hproper : Ω.interior ≠ univ := fun he =>
    NormedSpace.unbounded_univ ℝ (Point d) (he ▸ Ω.bounded : Bornology.IsBounded (univ : Set (Point d)))
  obtain ⟨p, hp⟩ := (DomainClassBasic.proof Ω Ω.interior Ω.normal hd (referenceClass Ω)).2.2.2.1 hproper
  obtain ⟨R, hR, hsub⟩ := Ω.bounded.subset_ball_lt 0 p
  exact ⟨p, hp, R, hR, hsub⟩

public theorem point_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Point d)} {v : Point d → E} (h : SmoothNear S v) {x : Point d} (hx : x ∈ S) :
    DifferentiableAt ℝ v x := by
  obtain ⟨O, hO, hS, h⟩ := h
  exact (h.contDiffAt (hO.mem_nhds (hS hx))).differentiableAt (by simp)

public theorem gradient_sub {u v : Field d m} {x : Point d}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    gradVec (u - v) x = gradVec u x - gradVec v x := by
  change pack d m (fderiv ℝ (u - v) x) =
    pack d m (fderiv ℝ u x) - pack d m (fderiv ℝ v x)
  rw [fderiv_sub hu hv, map_sub]

private theorem gradient_shift (u : Field d m) (a : Value m) :
    gradVec (fun x => u x - a) = gradVec u := by
  funext x
  change pack d m (fderiv ℝ (fun x => u x - a) x) = pack d m (fderiv ℝ u x)
  rw [fderiv_sub_const]

private theorem flux_shift (A : Coeff d m) (u : Field d m) (a : Value m) :
    flux A (fun x => u x - a) = flux A u := by
  funext i x
  simp only [flux, derivCoord, fderiv_sub_const]

public theorem solution (hSolve : SmoothEnergySolution.Stmt) (hLocal : SmoothLocalEnergy.Stmt)
    (Ω : Domain d) (hd : 2 ≤ d) (p : Point d) (hp : p ∈ boundary Ω) (R : ℝ) (hR : 0 < R)
    (hball : Ω.interior ⊆ Metric.ball p R)
    (A : Coeff d m) (ell M K : ℝ) (he : Elliptic ell A)
    (hs : SmoothCoeffNear (closure Ω.interior) A) (hM : ScaledCoeffBound 0 1 Ω.interior M A)
    (hK : 0 ≤ K) (bc : BoundaryCondition) (F : Field d m) (G : FluxField d m)
    (hF : SmoothNear (closure Ω.interior) F) (hG : SmoothNear (closure Ω.interior) G)
    (hcompat : bc = .conormal → (∫ x, F x ∂bulk Ω) = 0)
    (hload : BoundedEnergyLoad bc Ω.interior (volumeLoad Ω.interior F G) K) :
    ∃ u : Field d m, LipEnergy bc Ω.interior A F G u ∧
      EqOn (ellipticOp A u) (fun x => F x - fluxDiv G x) Ω.interior ∧
      (bc = .dirichlet → EqOn u 0 (boundary Ω)) ∧
      (bc = .conormal → ∀ x ∈ boundary Ω, conormal A (Ω.normal x) u x = normalFlux Ω.normal G x) ∧
      (bc = .conormal → (∫ x, u x ∂bulk Ω) = 0) ∧
      normLp 2 (bulk Ω) (gradVec u) ≤ K / ell := by
  have hclass := referenceClass Ω
  have hproper (x : Point d) (hx : x ∈ Ω.interior \ Metric.ball p R) : F x = 0 :=
    (hx.2 (hball hx.1)).elim
  obtain ⟨W, hEq, hW, _⟩ := EnergySolve.proof Ω.interior bc A ell M K (referenceOpen Ω)
    he hK hs hM (volumeLoad Ω.interior F G) hload
  obtain ⟨v, hv, _, hgrad, hvEq, hvbc, _⟩ := hSolve Ω Ω.interior Ω.normal hd hclass
    bc p R ell A F G W (frontier_subset_closure hp) (fun _ => hp) hR he hs hF hproper hG hcompat hEq
  let a := match bc with
    | .dirichlet => 0
    | .conormal => volumeMean Ω.interior v
  let u : Field d m := fun x => v x - a
  have hu := smooth_sub hv (smooth_global (contDiff_const (c := a)))
  have hug : gradVec u = gradVec v := gradient_shift v a
  have hgu : gradVec u =ᵐ[bulk Ω] W := hug ▸ hgrad
  have huflux := flux_shift A v a
  have hD (h : bc = .dirichlet) : EqOn u 0 (frontier Ω.interior) := by
    subst bc
    intro x hx
    have h := (show EqOn v 0 (frontier Ω.interior) from hvbc) hx
    change v x - 0 = 0
    rw [sub_zero, h]
    rfl
  have hN (h : bc = .conormal) (x : Point d) (hx : x ∈ boundary Ω) :
      conormal A (Ω.normal x) u x = normalFlux Ω.normal G x := by
    subst bc
    change (∑ i, Ω.normal x i • flux A u i x) = _
    change flux A u = flux A v at huflux
    rw [huflux]
    exact hvbc x hx
  have huE : EnergyGradient bc Ω.interior (gradVec u) :=
    (EnergyGradientLinear.proof Ω.interior bc).2.2.2 _ _ hEq.1 hgu
  have htest (ψ : Field d m) (hψ : EnergyTest bc Ω.interior ψ) :
      EnergyTest bc Ω.interior ψ ∧ MemLp ψ 2 (bulk Ω) ∧ MemLp (gradVec ψ) 2 (bulk Ω) :=
    ⟨hψ, smooth_mem Ω (smooth_global hψ.1), smooth_mem Ω (smooth_grad (smooth_global hψ.1))⟩
  refine ⟨u, ⟨hu, hLocal Ω Ω.interior Ω.normal hd hclass bc u hu hD, ?_, huE, ?_⟩,
    ?_, hD, hN, ?_, ?_⟩
  · intro ψ hpψ
    exact ⟨(inner_toLp (smooth_mem Ω hF) (htest ψ hpψ).2.1).1,
      (inner_toLp (smooth_mem Ω hG) (htest ψ hpψ).2.2).1⟩
  · intro ψ hpψ
    have hae : gradientPair A (gradVec u) (gradVec ψ) =ᵐ[bulk Ω]
        gradientPair A W (gradVec ψ) :=
      hgu.mono (fun x hx => by simp [gradientPair, actOnGradient, hx])
    exact ⟨(hEq.2 ψ hpψ).1.congr hae.symm, (integral_congr_ae hae).trans (hEq.2 ψ hpψ).2⟩
  · change flux A u = flux A v at huflux
    have heq : ellipticOp A u = ellipticOp A v := by
      funext x
      unfold ellipticOp
      rw [huflux]
    rwa [heq]
  · intro h
    subst bc
    have : IsFiniteMeasure (bulk Ω) := isFiniteMeasure_restrict.mpr Ω.bounded.measure_lt_top.ne
    have ha : a = (⨍ y, v y ∂bulk Ω) := by
      change volumeMean Ω.interior v = _
      rw [MeasureTheory.average_eq, volumeMean, bulk, Measure.real, Measure.restrict_apply_univ]
    simpa only [u, ha] using integral_sub_average (bulk Ω) v
  · have huM : MemLp (gradVec u) 2 (bulk Ω) := smooth_mem Ω (smooth_grad hu)
    have hWM : MemLp W 2 (bulk Ω) := hEq.1.1
    have heq : huM.toLp (gradVec u) = hWM.toLp W := by
      apply Lp.ext
      exact huM.coeFn_toLp.trans (hgu.trans hWM.coeFn_toLp.symm)
    rw [← norm_toLp huM, heq, norm_toLp hWM]
    exact hW


public theorem smooth_cell {χ : Corrector d m} {A : Coeff d m} (hχ : IsCorrector A χ)
    {ε : ℝ} {ζ : Point d → ℝ} {V : FluxField d m} {S : Set (Point d)}
    (hζ : SmoothNear S ζ) (hV : SmoothNear S V) :
    SmoothNear S (lipCellTerm χ ε ζ V) := by
  obtain ⟨U, hU, hSU, hζ⟩ := hζ
  obtain ⟨O, hO, hSO, hV⟩ := hV
  refine ⟨U ∩ O, hU.inter hO, subset_inter hSU hSO, ?_⟩
  apply ContDiffOn.const_smul
  apply (hζ.mono inter_subset_left).smul
  apply ContDiffOn.sum
  intro k _
  apply ContDiffOn.sum
  intro β _
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (k, β)).contDiff.comp_contDiffOn
    (hV.mono inter_subset_right)).smul
    (((hχ k β).1.comp (contDiff_id.const_smul ε⁻¹)).contDiffOn)

private theorem diameter_bound (Ω : Domain d) (p : Point d) {R : ℝ}
    (hball : Ω.interior ⊆ Metric.ball p R) {x y : Point d}
    (hx : x ∈ Ω.interior) (hy : y ∈ Ω.interior) : dist x y ≤ 2 * R := by
  have hx' := Metric.mem_ball.mp (hball hx)
  have hy' := Metric.mem_ball.mp (hball hy)
  rw [dist_comm y p] at hy'
  linarith [dist_triangle x p y]

public theorem poincare (hP : ConvexMeanPoincare.Stmt) (hD : CapZeroPoincare.Stmt)
    (Ω : Domain d) (hd : 2 ≤ d) :
    ∃ P > 0, ∀ (bc : BoundaryCondition) (u : Field d m),
      SmoothNear (closure Ω.interior) u →
      (bc = .dirichlet → EqOn u 0 (boundary Ω)) →
      normLp 2 (bulk Ω) u ≤ P * normLp 2 (bulk Ω) (gradVec u) +
        match bc with
        | .dirichlet => 0
        | .conormal => normLp 2 (bulk Ω) (fun _ => volumeMean Ω.interior u) := by
  obtain ⟨p, hp, R, hR, hball⟩ := reference_ball Ω hd
  obtain ⟨C, hC, hmean⟩ := hP hd
  obtain ⟨C₀, hC₀, hzero⟩ := hD hd
  let P := C * (2 * R) + C₀ * R
  have hP' : 0 < P := by dsimp [P]; positivity
  refine ⟨P, hP', fun bc u hu hu0 => ?_⟩
  have hg : 0 ≤ normLp 2 (bulk Ω) (gradVec u) := lpNorm_nonneg
  cases bc with
  | dirichlet =>
    have hi : Ω.interior ∩ Metric.ball p R = Ω.interior := inter_eq_left.mpr hball
    have hs : SmoothNear (closure (Ω.interior ∩ Metric.ball p R)) u := hi.symm ▸ hu
    have hb := (hzero Ω Ω.interior Ω.normal (referenceClass Ω) p hp R hR u hs
      ((hu0 rfl).mono inter_subset_left)).2.2
    rw [hi] at hb
    change normLp 2 (bulk Ω) u ≤ C₀ * R * normLp 2 (bulk Ω) (gradVec u) at hb
    simp only [add_zero]
    have hle : C₀ * R ≤ P := le_add_of_nonneg_left (mul_nonneg hC.le (by positivity))
    exact hb.trans (mul_le_mul_of_nonneg_right hle hg)
  | conormal =>
    have hB := (hmean Ω.interior (2 * R) (referenceOpen Ω) Ω.nonempty Ω.convex
      (by positivity) (fun _ hx _ hy => diameter_bound Ω p hball hx hy) u hu).2.2
    have : IsFiniteMeasure (bulk Ω) := isFiniteMeasure_restrict.mpr Ω.bounded.measure_lt_top.ne
    let c : Field d m := fun _ => volumeMean Ω.interior u
    have hc : MemLp c 2 (bulk Ω) := memLp_const _
    have hem : (u - c) + c = u := sub_add_cancel _ _
    have h := norm_add_le ((smooth_mem Ω hu).sub hc) hc
    rw [hem] at h
    have hle : C * (2 * R) ≤ P := le_add_of_nonneg_right (mul_nonneg hC₀.le hR.le)
    have hl : normLp 2 (bulk Ω) (u - c) ≤ P * normLp 2 (bulk Ω) (gradVec u) :=
      hB.2.trans (mul_le_mul_of_nonneg_right hle hg)
    exact h.trans (add_le_add hl le_rfl)

private theorem corrected_mean (Ω : Domain d) {u v z : Field d m}
    (hu : MemLp u 2 (bulk Ω)) (hv : MemLp v 2 (bulk Ω)) (hz : MemLp z 2 (bulk Ω))
    (hu0 : (∫ x, u x ∂bulk Ω) = 0) (hv0 : (∫ x, v x ∂bulk Ω) = 0) :
    normLp 2 (bulk Ω) (fun _ => volumeMean Ω.interior (u - v - z)) ≤
      normLp 2 (bulk Ω) z := by
  have : IsFiniteMeasure (bulk Ω) := isFiniteMeasure_restrict.mpr Ω.bounded.measure_lt_top.ne
  have he : volumeMean Ω.interior (u - v - z) = -volumeMean Ω.interior z := by
    change (volume Ω.interior).toReal⁻¹ • (∫ x, ((u - v) - z) x ∂bulk Ω) =
      -((volume Ω.interior).toReal⁻¹ • ∫ x, z x ∂bulk Ω)
    have heq := integral_sub ((hu.sub hv).integrable (by norm_num)) (hz.integrable (by norm_num))
    have hi := integral_sub (hu.integrable (by norm_num)) (hv.integrable (by norm_num))
    change (∫ x, (u - v - z) x ∂bulk Ω) =
      (∫ x, (u - v) x ∂bulk Ω) - ∫ x, z x ∂bulk Ω at heq
    change (∫ x, (u - v) x ∂bulk Ω) = _ at hi
    rw [heq, hi, hu0, hv0, sub_zero, zero_sub, smul_neg]
  rw [he, show (fun _ : Point d => -volumeMean Ω.interior z) =
    -(fun _ : Point d => volumeMean Ω.interior z) from rfl]
  have ha : volumeMean Ω.interior z = (⨍ x, z x ∂bulk Ω) := by
    rw [MeasureTheory.average_eq, volumeMean, bulk, Measure.real, Measure.restrict_apply_univ]
  simpa [normLp, ha] using average_norm hz

private theorem corrected_rate (hP : ConvexMeanPoincare.Stmt) (hD : CapZeroPoincare.Stmt)
    (hT : DomainTrace.Stmt) (Ω : Domain d) (hd : 2 ≤ d) (K : ℝ) (hK : 0 < K) :
    ∃ C > 0, ∀ (bc : BoundaryCondition) (u v z : Field d m) (ε B : ℝ),
      0 < ε → ε ≤ 1 → 0 ≤ B →
      SmoothNear (closure Ω.interior) u → SmoothNear (closure Ω.interior) v →
      SmoothNear (closure Ω.interior) z → EqOn z 0 (boundary Ω) →
      (bc = .dirichlet → EqOn (u - v) 0 (boundary Ω)) →
      (bc = .conormal → (∫ x, u x ∂bulk Ω) = 0 ∧ (∫ x, v x ∂bulk Ω) = 0) →
      LpBound 2 (bulk Ω) z (K * ε * B) →
      LpBound 2 (bulk Ω) (gradVec (u - v - z)) (K * Real.sqrt ε * B) →
      LpBound 2 (bulk Ω) (u - v) (C * Real.sqrt ε * B) ∧
      LpBound 2 (surface Ω) (u - v) (C * Real.sqrt ε * B) := by
  obtain ⟨P, hP', hp⟩ := poincare (m := m) hP hD Ω hd
  obtain ⟨D, hD', ht⟩ := hT Ω hd
  obtain ⟨J, hJ, hj⟩ := deriv_bound d m
  let L := P * K + K
  let T := D * (L * J * K + L ^ 2)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hT' : 0 ≤ T := by dsimp [T]; positivity
  let C := 1 + L + K + T
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro bc u v z ε B hε hε₁ hB hu hv hz hz0 hDir hNeu hzb hwb
  let w := u - v - z
  have hws := smooth_sub (smooth_sub hu hv) hz
  obtain ⟨hwM, hwD, hwS, hwtr⟩ := ht w hws
  have hgrad := norm_le hJ.le hwD.aestronglyMeasurable (smooth_mem Ω (smooth_grad hws))
    (Eventually.of_forall fun x => hj (fderiv ℝ w x))
  let a := Real.sqrt ε * B
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hεsq : ε ≤ Real.sqrt ε := by
    have h := Real.sqrt_le_one.mpr hε₁
    nlinarith [Real.sq_sqrt hε.le, Real.sqrt_nonneg ε,
      mul_nonneg (Real.sqrt_nonneg ε) (sub_nonneg.mpr h)]
  have hz' : normLp 2 (bulk Ω) z ≤ K * a := by
    apply hzb.2.trans
    calc
      K * ε * B ≤ K * Real.sqrt ε * B :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεsq hK.le) hB
      _ = K * a := by unfold a; ring
  have hw' : normLp 2 (bulk Ω) w ≤ L * a := by
    have hb := hp bc w hws (fun h x hx => by
      change (u - v) x - z x = 0
      rw [hDir h hx, hz0 hx]
      simp)
    have hgrad' : P * normLp 2 (bulk Ω) (gradVec w) ≤ (P * K) * a := by
      have hh := mul_le_mul_of_nonneg_left hwb.2 hP'.le
      convert hh using 1
      unfold a
      ring
    cases bc with
    | dirichlet =>
      simp only [add_zero] at hb
      exact hb.trans (hgrad'.trans (by dsimp [L]; nlinarith [mul_nonneg hK.le ha]))
    | conormal =>
      have hm := corrected_mean Ω (smooth_mem Ω hu) (smooth_mem Ω hv) (smooth_mem Ω hz)
        (hNeu rfl).1 (hNeu rfl).2
      exact hb.trans ((add_le_add hgrad' (hm.trans hz')).trans_eq (by dsimp [L]; ring))
  have hval := norm_add_le hwM (smooth_mem Ω hz)
  have hww : w + z = u - v := sub_add_cancel _ _
  rw [hww] at hval
  refine ⟨⟨by rw [exponent_two]; exact (smooth_mem Ω hu).sub (smooth_mem Ω hv), hval.trans ?_⟩, ?_⟩
  · calc
      _ ≤ L * a + K * a := add_le_add hw' hz'
      _ ≤ C * Real.sqrt ε * B := by
        have hh := mul_le_mul_of_nonneg_right (show L + K ≤ C by dsimp [C]; linarith) ha
        convert hh using 1 <;> unfold a <;> ring
  · have hae : u - v =ᵐ[surface Ω] w := by
      filter_upwards [ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure (d - 1))
        isClosed_frontier.measurableSet] with x hx
      change (u - v) x = (u - v) x - z x
      rw [hz0 hx, Pi.zero_apply, sub_zero]
    have hsd : MemLp (u - v) 2 (surface Ω) := (memLp_congr_ae hae.symm).mp hwS
    refine ⟨by rw [exponent_two]; exact hsd, ?_⟩
    have hde : normLp 2 (bulk Ω) (fderiv ℝ w) ≤ (J * K) * a := by
      have hh := mul_le_mul_of_nonneg_left hwb.2 hJ.le
      refine hgrad.trans (hh.trans_eq ?_)
      unfold a
      ring
    have hm : normLp 2 (surface Ω) w ^ 2 ≤ T * a ^ 2 := by
      have hprod : normLp 2 (bulk Ω) w * normLp 2 (bulk Ω) (fderiv ℝ w) ≤
          (L * a) * ((J * K) * a) :=
        mul_le_mul hw' hde lpNorm_nonneg (mul_nonneg hL ha)
      have hsq : normLp 2 (bulk Ω) w ^ 2 ≤ (L * a) ^ 2 := by
        gcongr
        exact (lpNorm_nonneg : 0 ≤ normLp 2 (bulk Ω) w)
      exact hwtr.trans ((mul_le_mul_of_nonneg_left (add_le_add hprod hsq) hD'.le).trans_eq
        (by dsimp [T]; ring))
    have hh : T ≤ C ^ 2 := by
      have hct : 1 + T ≤ C := by dsimp [C]; linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hct) (show 0 ≤ C + (1 + T) by
        dsimp [C]; positivity), sq_nonneg T]
    have hc : 0 ≤ C * a := by dsimp [C]; positivity
    have hnorm : normLp 2 (surface Ω) w ≤ C * a := by
      have he := hm.trans (mul_le_mul_of_nonneg_right hh (sq_nonneg a))
      nlinarith [sq_nonneg (normLp 2 (surface Ω) w - C * a),
        mul_nonneg hc (show 0 ≤ normLp 2 (surface Ω) w from lpNorm_nonneg)]
    have he : hsd.toLp (u - v) = hwS.toLp w := by
      apply Lp.ext
      exact hsd.coeFn_toLp.trans (hae.trans hwS.coeFn_toLp.symm)
    rw [← norm_toLp hsd, he, norm_toLp hwS]
    simpa only [a, mul_assoc] using hnorm


private theorem smooth_div {G : FluxField d m} {S : Set (Point d)} (hG : SmoothNear S G) :
    SmoothNear S (fluxDiv G) := by
  obtain ⟨O, hO, hS, hG⟩ := hG
  refine ⟨O, hO, hS, ContDiffOn.sum fun i _ => ?_⟩
  have hr : ContDiffOn ℝ ∞ (fluxRow G i) O := (row i).contDiff.comp_contDiffOn hG
  exact (hr.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const

private theorem derivative_rescale (h : LipCoefficientRescale.Stmt)
    {A : Coeff d m} {M ε : ℝ} (hM : 0 ≤ M) (hA : SmoothCoefficients A)
    (hB : CoefficientBound (2 * d + 6) M A) (hε : 0 < ε) :
    ScaledCoeffBound 1 ε univ M (oscillating A ε) := by
  have hb : CoefficientBound 1 M A :=
    fun k hk y hy i j α β => hB k (by omega) y hy i j α β
  simpa [div_self hε.ne'] using h 1 M A hM hA hb ε ε hε hε

private theorem coefficient_zero {S T : Set (Point d)} (hST : S ⊆ T)
    {A : Coeff d m} {k : ℕ} {r M : ℝ} (h : ScaledCoeffBound k r T M A) :
    ScaledCoeffBound 0 1 S M A := by
  intro i j α β s hs x hx
  interval_cases s
  simpa using h i j α β 0 (Nat.zero_le _) x (hST hx)

private theorem coefficient_on {S T : Set (Point d)} (hST : S ⊆ T)
    {A : Coeff d m} {k : ℕ} {r M : ℝ} (h : ScaledCoeffBound k r T M A) :
    ScaledCoeffBound k r S M A :=
  fun i j α β s hs x hx => h i j α β s hs x (hST hx)

/-- The common cutoff is chosen before the loads. These estimates also retain
the two bulk Hessian bounds needed for the trace limits. -/
public theorem smooth_estimates (hJet : RateCoefficientFinite.Stmt) (hRescale : LipCoefficientRescale.Stmt)
    (hCut : LipCutoffRate.Stmt) (hLoad : LocalizedVolumeLoad.Stmt)
    (hSolve : SmoothEnergySolution.Stmt) (hLocal : SmoothLocalEnergy.Stmt)
    (hP : ConvexMeanPoincare.Stmt) (hP₀ : CapZeroPoincare.Stmt)
    (hTrace : DomainTrace.Stmt) (hHess : GlobalSmoothH2.Stmt)
    (Ω : Domain d) (ell ell₀ : ℝ) (A : Coeff d m) (H : Tensor d m)
    (χ : Corrector d m) (Φ : FluxPotential d m)
    (hd : 2 ≤ d) (hA : Elliptic ell A) (hH : Elliptic ell₀ (fun _ => H))
    (hAs : SmoothCoefficients A) (hχ : IsCorrector A χ) (hΦ : HasFluxPotential A H χ Φ) :
    ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ ζ : Point d → ℝ, SmoothNear (closure Ω.interior) ζ ∧ EqOn ζ 0 (boundary Ω) ∧
        ∀ (bc : BoundaryCondition) (F : Field d m) (G : FluxField d m),
          SmoothNear (closure Ω.interior) F → SmoothNear (closure Ω.interior) G →
          (bc = .conormal → (∫ x, F x ∂bulk Ω) = 0) →
          ∃ u v : Field d m,
            LipEnergy bc Ω.interior (oscillating A ε) F G u ∧
            LipEnergy bc Ω.interior (fun _ => H) F G v ∧
            (bc = .conormal → (∫ x, u x ∂bulk Ω) = 0 ∧ (∫ x, v x ∂bulk Ω) = 0) ∧
            let B := normLp 2 (bulk Ω) F + normLp 2 (bulk Ω) G +
              normLp 2 (bulk Ω) (fderiv ℝ G)
            LpBound 2 (bulk Ω) (u - v) (C * Real.sqrt ε * B) ∧
            LpBound 2 (bulk Ω) (gradVec (u - v - lipCellTerm χ ε ζ (gradVec v)))
              (C * Real.sqrt ε * B) ∧
            LpBound 2 (surface Ω) (u - v) (C * Real.sqrt ε * B) ∧
            LpBound 2 (bulk Ω) u (C * B) ∧ LpBound 2 (bulk Ω) v (C * B) ∧
            LpBound 2 (bulk Ω) (gradVec u) (C * B) ∧
            LpBound 2 (bulk Ω) (gradVec v) (C * B) ∧
            LpBound 2 (bulk Ω) (hessian u) (C * ε⁻¹ * B) ∧
            LpBound 2 (bulk Ω) (hessian v) (C * B) := by
  obtain ⟨M, hM, hMc⟩ := hJet A (2 * d + 6) hAs
  obtain ⟨N, hN, hNc⟩ := constant_bound H
  obtain ⟨κ, K, _, _, hK, hcut⟩ := hCut Ω hd m ell M hA.1 hM.le
  obtain ⟨p, hp, R, hR, hball⟩ := reference_ball Ω hd
  obtain ⟨F₀, hF₀, hload⟩ := hLoad hd
  obtain ⟨J, hJ, hj⟩ := flux_div_bound d m
  obtain ⟨P, hP', hpoincare⟩ := poincare (m := m) hP hP₀ Ω hd
  obtain ⟨E, hE, hEbound⟩ := hHess (m := m) Ω ell M hd hA.1 hM.le
  obtain ⟨E₀, hE₀, hE₀bound⟩ := hHess (m := m) Ω ell₀ N hd hH.1 hN
  let L := (1 + F₀ * R) * (ell⁻¹ + ell₀⁻¹)
  have hL : 0 < L := by
    unfold L
    exact mul_pos (by positivity) (add_pos (inv_pos.mpr hA.1) (inv_pos.mpr hH.1))
  have hEr : 0 < (E : ℝ) := by exact_mod_cast hE
  have hE₀r : 0 < (E₀ : ℝ) := by exact_mod_cast hE₀
  let D := ((E : ℝ) + E₀) * (J + L + 3)
  have hD : 0 < D := by dsimp [D]; positivity
  let Q := K * (L + D)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  obtain ⟨T, hT, hfinish⟩ := corrected_rate (m := m) hP hP₀ hTrace Ω hd Q hQ
  let C := T + Q + P * L + L + D
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun ε hε₀ hε₁ => ?_⟩
  have hclass := referenceClass Ω
  obtain ⟨ζ, hζs, hζ0, _, _, hr⟩ := hcut A hA hAs hMc χ H hχ
    (effective_of_potential hΦ) Ω.interior Ω.normal hclass ε hε₀ hε₁
  have hζb : EqOn ζ 0 (boundary Ω) := hζ0.mono subset_union_left
  refine ⟨ζ, hζs, hζb, ?_⟩
  intro bc F G hFs hGs hmean
  let μ := bulk Ω
  let B := normLp 2 μ F + normLp 2 μ G + normLp 2 μ (fderiv ℝ G)
  have hF : MemLp F 2 μ := smooth_mem Ω hFs
  have hG : MemLp G 2 μ := smooth_mem Ω hGs
  have hGd : MemLp (fderiv ℝ G) 2 μ := smooth_mem Ω (smooth_deriv hGs)
  have hB : 0 ≤ B := add_nonneg (add_nonneg lpNorm_nonneg lpNorm_nonneg) lpNorm_nonneg
  have hsupport : EqOn F 0 (Ω.interior \ Metric.ball p R) :=
    fun x hx => (hx.2 (hball hx.1)).elim
  let b := F₀ * R * normLp 2 μ F + normLp 2 μ G
  have hb : 0 ≤ b := by
    dsimp [b]
    exact add_nonneg (mul_nonneg (mul_nonneg hF₀.le hR.le) lpNorm_nonneg) lpNorm_nonneg
  have hbB : b ≤ (1 + F₀ * R) * B := by
    dsimp [b, B]
    nlinarith [mul_nonneg (mul_nonneg hF₀.le hR.le) (show 0 ≤ normLp 2 μ G from lpNorm_nonneg),
      show 0 ≤ normLp 2 μ F from lpNorm_nonneg,
      mul_nonneg (show 0 ≤ 1 + F₀ * R by positivity)
        (show 0 ≤ normLp 2 μ (fderiv ℝ G) from lpNorm_nonneg)]
  have hload' := (hload Ω Ω.interior Ω.normal hclass bc p R (frontier_subset_closure hp)
    (fun _ => hp) hR F G hFs hsupport hmean hG).2.2
  have hAs' := oscillating_smooth hAs ε (closure Ω.interior)
  have hH' : SmoothCoeffNear (closure Ω.interior) (fun _ => H) :=
    fun i j α β => smooth_global contDiff_const
  have hAb := derivative_rescale hRescale hM.le hAs hMc hε₀
  have hAε : Elliptic ell (oscillating A ε) := ⟨hA.1, fun x ξ => hA.2 (ε⁻¹ • x) ξ⟩
  obtain ⟨u, hu, hue, huD, huB, huN, huG⟩ := solution hSolve hLocal Ω hd p hp R hR hball
    (oscillating A ε) ell M b hAε hAs' (coefficient_zero (subset_univ _) hAb) hb
    bc F G hFs hGs hmean hload'
  obtain ⟨v, hv, hve, hvD, hvB, hvN, hvG⟩ := solution hSolve hLocal Ω hd p hp R hR hball
    (fun _ => H) ell₀ N b hH hH' (coefficient_zero (subset_univ _) hNc) hb
    bc F G hFs hGs hmean hload'
  have huGrad : normLp 2 μ (gradVec u) ≤ L * B := by
    rw [div_eq_mul_inv] at huG
    refine huG.trans ((mul_le_mul_of_nonneg_right hbB (inv_nonneg.mpr hA.1.le)).trans ?_)
    dsimp [L]
    nlinarith only [mul_nonneg (inv_nonneg.mpr hH.1.le) (mul_nonneg (by positivity : 0 ≤ 1 + F₀ * R) hB)]
  have hvGrad : normLp 2 μ (gradVec v) ≤ L * B := by
    rw [div_eq_mul_inv] at hvG
    refine hvG.trans ((mul_le_mul_of_nonneg_right hbB (inv_nonneg.mpr hH.1.le)).trans ?_)
    dsimp [L]
    nlinarith only [mul_nonneg (inv_nonneg.mpr hA.1.le) (mul_nonneg (by positivity : 0 ≤ 1 + F₀ * R) hB)]
  have hdiv := smooth_mem Ω (smooth_div hGs)
  have hdivB := norm_le hJ.le hdiv.aestronglyMeasurable hGd
    ((ae_restrict_mem (μ := (volume : Measure (Point d))) (referenceOpen Ω).measurableSet).mono
      fun x hx => hj G x (point_diff hGs (subset_closure hx)))
  let f := F - fluxDiv G
  have hf : MemLp f 2 μ := hF.sub hdiv
  have hfB : normLp 2 μ f ≤ (1 + J) * B := by
    refine (norm_sub_le hF hdiv).trans ?_
    dsimp [B]
    nlinarith only [hdivB, show 0 ≤ normLp 2 μ (fderiv ℝ G) from lpNorm_nonneg,
      mul_nonneg (by positivity : 0 ≤ 1 + J) (show 0 ≤ normLp 2 μ G from lpNorm_nonneg),
      mul_nonneg hJ.le (show 0 ≤ normLp 2 μ F from lpNorm_nonneg)]
  have hfs : SmoothNear (closure Ω.interior) f := smooth_sub hFs (smooth_div hGs)
  have huH := hEbound Ω.interior Ω.normal hclass bc ε (oscillating A ε) f u G hε₀ hε₁
    hAε hAs' (coefficient_on (subset_univ _) hAb) hu.1 hfs hGs hue (by cases bc <;> first | exact huD rfl | exact huB rfl) hf hG hGd
    (smooth_mem Ω (smooth_grad hu.1))
  have hvH := hE₀bound Ω.interior Ω.normal hclass bc 1 (fun _ => H) f v G one_pos le_rfl
    hH hH' (coefficient_on (subset_univ _) hNc) hv.1 hfs hGs hve (by cases bc <;> first | exact hvD rfl | exact hvB rfl) hf hG hGd
    (smooth_mem Ω (smooth_grad hv.1))
  have hvH' : normLp 2 μ (hessian v) ≤ D * B := by
    refine hvH.2.trans ?_
    simp only [inv_one, one_mul]
    dsimp [D]
    have hh : normLp 2 μ f + normLp 2 μ (fderiv ℝ G) +
        (normLp 2 μ G + normLp 2 μ (gradVec v)) ≤
        (J + L + 3) * B := by
      have hG' : normLp 2 μ (fderiv ℝ G) + normLp 2 μ G ≤ B := by
        unfold B
        linarith [show 0 ≤ normLp 2 μ F from lpNorm_nonneg]
      linarith only [hfB, hvGrad, hG', hB]
    calc
      _ ≤ E₀ * ((J + L + 3) * B) := mul_le_mul_of_nonneg_left hh hE₀r.le
      _ ≤ _ := by
        have hh' := mul_nonneg hEr.le (show 0 ≤ (J + L + 3) * B by positivity)
        nlinarith only [hh']
  have hInv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε₀).2 hε₁
  have huH' : normLp 2 μ (hessian u) ≤ D * ε⁻¹ * B := by
    refine huH.2.trans ?_
    have hh : normLp 2 μ f + normLp 2 μ (fderiv ℝ G) +
        ε⁻¹ * (normLp 2 μ G + normLp 2 μ (gradVec u)) ≤
        ε⁻¹ * ((J + L + 3) * B) := by
      have hfirst : normLp 2 μ f + normLp 2 μ (fderiv ℝ G) ≤ (J + 2) * B := by
        have hGD : normLp 2 μ (fderiv ℝ G) ≤ B := by
          unfold B
          linarith [show 0 ≤ normLp 2 μ F from lpNorm_nonneg,
            show 0 ≤ normLp 2 μ G from lpNorm_nonneg]
        linarith only [hfB, hGD]
      have hGB : normLp 2 μ G + normLp 2 μ (gradVec u) ≤ (1 + L) * B := by
        have hG' : normLp 2 μ G ≤ B := by
          unfold B
          linarith [show 0 ≤ normLp 2 μ F from lpNorm_nonneg,
            show 0 ≤ normLp 2 μ (fderiv ℝ G) from lpNorm_nonneg]
        linarith only [hG', huGrad]
      have hnext := mul_le_mul_of_nonneg_left hGB (inv_nonneg.mpr hε₀.le)
      nlinarith only [hfirst, hnext,
        mul_nonneg (sub_nonneg.mpr hInv) (show 0 ≤ (J + 2) * B by positivity)]
    calc
      _ ≤ E * (ε⁻¹ * ((J + L + 3) * B)) := mul_le_mul_of_nonneg_left hh hEr.le
      _ ≤ _ := by
        dsimp [D]
        nlinarith only [mul_nonneg hE₀r.le
          (show 0 ≤ ε⁻¹ * ((J + L + 3) * B) by positivity)]
  let z := lipCellTerm χ ε ζ (gradVec v)
  have hz := smooth_cell (ε := ε) hχ hζs (smooth_grad hv.1)
  have hz0 : EqOn z 0 (boundary Ω) := fun x hx => by
    simp [z, lipCellTerm, show ζ x = 0 from hζb hx]
  have hb' : normLp 2 μ (gradVec v) + normLp 2 μ (hessian v) ≤ (L + D) * B := by
    linarith only [hvGrad, hvH']
  obtain ⟨hzb, hwb, _⟩ := hr bc (volumeLoad Ω.interior F G) u v hu.1 hv.1 hu.2.2.2 hv.2.2.2 (by simpa only [exponent_two] using hvH.1)
  have hzB : LpBound 2 μ z (Q * ε * B) := ⟨hzb.1, hzb.2.trans (by
    have hh := mul_le_mul_of_nonneg_left hb' (mul_nonneg hK.le hε₀.le)
    change K * ε * (normLp 2 μ (gradVec v) + normLp 2 μ (hessian v)) ≤ Q * ε * B
    refine hh.trans_eq ?_
    unfold Q
    ring)⟩
  have hwB : LpBound 2 μ (gradVec (u - v - z)) (Q * Real.sqrt ε * B) := ⟨hwb.1, hwb.2.trans (by
    have hh := mul_le_mul_of_nonneg_left hb' (mul_nonneg hK.le (Real.sqrt_nonneg ε))
    change K * Real.sqrt ε * (normLp 2 μ (gradVec v) + normLp 2 μ (hessian v)) ≤
      Q * Real.sqrt ε * B
    refine hh.trans_eq ?_
    unfold Q
    ring)⟩
  have huvN (h : bc = .conormal) : (∫ x, u x ∂μ) = 0 ∧ (∫ x, v x ∂μ) = 0 :=
    ⟨huN h, hvN h⟩
  have h0 (h : bc = .dirichlet) : EqOn (u - v) 0 (boundary Ω) := by
    intro x hx
    change u x - v x = 0
    exact sub_eq_zero.mpr ((huD h hx).trans (hvD h hx).symm)
  obtain ⟨hval, hsurf⟩ := hfinish bc u v z ε B hε₀ hε₁ hB hu.1 hv.1 hz hz0 h0 huvN hzB hwB
  have hVol (w : Field d m) (hw : SmoothNear (closure Ω.interior) w)
      (hwD : bc = .dirichlet → EqOn w 0 (boundary Ω))
      (hwN : bc = .conormal → (∫ x, w x ∂μ) = 0)
      (hwG : normLp 2 μ (gradVec w) ≤ L * B) : normLp 2 μ w ≤ P * L * B := by
    have he := hpoincare bc w hw hwD
    cases bc with
    | dirichlet =>
      change normLp 2 μ w ≤ P * normLp 2 μ (gradVec w) + 0 at he
      rw [add_zero] at he
      simpa only [mul_assoc] using he.trans (mul_le_mul_of_nonneg_left hwG hP'.le)
    | conormal =>
      have hzero : volumeMean Ω.interior w = 0 := by
        change (volume Ω.interior).toReal⁻¹ • (∫ x, w x ∂μ) = 0
        rw [hwN rfl, smul_zero]
      have hz' : normLp 2 μ (fun _ => volumeMean Ω.interior w) = 0 := by
        rw [hzero]
        exact lpNorm_fun_zero _ _
      change normLp 2 μ w ≤ P * normLp 2 μ (gradVec w) +
        normLp 2 μ (fun _ => volumeMean Ω.interior w) at he
      rw [hz', add_zero] at he
      simpa only [mul_assoc] using he.trans (mul_le_mul_of_nonneg_left hwG hP'.le)
  have hTC : T ≤ C := by dsimp [C]; nlinarith only [hT, hQ, hP', hL, hD, mul_nonneg hP'.le hL.le]
  have hQC : Q ≤ C := by dsimp [C]; nlinarith only [hT, hQ, hP', hL, hD, mul_nonneg hP'.le hL.le]
  have hLC : L ≤ C := by dsimp [C]; nlinarith only [hT, hQ, hP', hL, hD, mul_nonneg hP'.le hL.le]
  have hDC : D ≤ C := by dsimp [C]; nlinarith only [hT, hQ, hP', hL, hD, mul_nonneg hP'.le hL.le]
  have hPC : P * L ≤ C := by dsimp [C]; linarith only [hT, hQ, hL, hD]
  refine ⟨u, v, hu, hv, huvN, ⟨hval.1, hval.2.trans ?_⟩, ⟨hwB.1, hwB.2.trans ?_⟩,
    ⟨hsurf.1, hsurf.2.trans ?_⟩, ⟨by rw [exponent_two]; exact smooth_mem Ω hu.1, (hVol u hu.1 huD huN huGrad).trans ?_⟩,
    ⟨by rw [exponent_two]; exact smooth_mem Ω hv.1, (hVol v hv.1 hvD hvN hvGrad).trans ?_⟩,
    ⟨by rw [exponent_two]; exact smooth_mem Ω (smooth_grad hu.1), huGrad.trans ?_⟩,
    ⟨by rw [exponent_two]; exact smooth_mem Ω (smooth_grad hv.1), hvGrad.trans ?_⟩,
    ⟨huH.1, huH'.trans ?_⟩,
    ⟨hvH.1, hvH'.trans ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTC (Real.sqrt_nonneg ε)) hB
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQC (Real.sqrt_nonneg ε)) hB
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTC (Real.sqrt_nonneg ε)) hB
  · exact mul_le_mul_of_nonneg_right hPC hB
  · exact mul_le_mul_of_nonneg_right hPC hB
  · exact mul_le_mul_of_nonneg_right hLC hB
  · exact mul_le_mul_of_nonneg_right hLC hB
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDC (inv_nonneg.mpr hε₀.le)) hB
  · exact mul_le_mul_of_nonneg_right hDC hB

end BoundaryLayers.FixedRate

namespace BoundaryLayers

open FixedRate

public theorem LipFixedSmoothRate.of_inputs (hJet : RateCoefficientFinite.Stmt)
    (hSolve : SmoothEnergySolution.Stmt) (hHess : GlobalSmoothH2.Stmt) :
    LipFixedSmoothRate.Stmt := by
  intro d m Ω ell ell₀ A H χ Φ hd hA hH hAs hχ hΦ
  obtain ⟨C, hC, h⟩ := smooth_estimates hJet LipCoefficientRescale.proof LipCutoffRate.proof LocalizedVolumeLoad.proof hSolve SmoothLocalEnergy.proof
    ConvexMeanPoincare.proof CapZeroPoincare.proof DomainTrace.proof hHess Ω ell ell₀ A H χ Φ hd hA hH hAs hχ hΦ
  refine ⟨C, hC, fun ε hε hε₁ => ?_⟩
  obtain ⟨ζ, hs, h0, hζ⟩ := h ε hε hε₁
  exact ⟨ζ, hs, h0, fun bc F G hFs hGs hmean => by
    obtain ⟨u, v, hu, hv, hn, hb, hg, ht, _⟩ := hζ bc F G hFs hGs hmean
    exact ⟨u, v, hu, hv, hn, hb, hg, ht⟩⟩

end BoundaryLayers
