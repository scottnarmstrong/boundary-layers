/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Data.Regularity
public import BoundaryLayers.Statements.Data.Formula
public import BoundaryLayers.Statements.Data.Surface
public import BoundaryLayers.Statements.Lift.Physical
import BoundaryLayers.Proofs.Cell.CellColumns.CellColumns
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Data.GoodSetsAndExponentReduction.SobolevLower
import BoundaryLayers.Proofs.Data.MollificationInCharts.Main
import BoundaryLayers.Proofs.Data.MorreyAndAgreementAtGoodPoints.Main
import BoundaryLayers.Proofs.Dio.InverseMomentAndSampling.Main
import BoundaryLayers.Proofs.Dio.CertificateAndArithmeticTail.NormalArithmetic
import BoundaryLayers.Proofs.Lift.Reconstruction.Reconstruction
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.Matrix

/-! Effective data regularity from SZ17 L274–304, SZ16 L186–193 and L331–342,
and the planar fractional estimate in AKMP L1813. -/

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ} {ι : Type} [Fintype ι]

private theorem boundary_unit (Ω : Domain d) {x : Point d} (hx : x ∈ boundary Ω) :
    ‖Ω.normal x‖ = 1 := by
  obtain ⟨ρ, _, _, hρ⟩ := Ω.definingFunction
  exact (hρ x hx).2.1

private theorem boundary_normal_continuous (Ω : Domain d) :
    Continuous (fun x : boundary Ω => Ω.normal x) := by
  obtain ⟨U, _, hU, hn⟩ := Ω.smoothNormal
  exact continuousOn_iff_continuous_domRestrict.mp (hn.continuousOn.mono hU)

/-- Contract the lifted gradient with the unit normal, using the inward depth sign. SZ17 L731–739. -/
private theorem depth_trace_eq {n : Point d} (hn : ‖n‖ = 1)
    (v : LiftFunction d m) (θ : Point d) :
    fderiv ℝ v (θ, 0) (0, 1) = -(∑ i, n i • liftDeriv n i v (θ, 0)) := by
  have hi : inner ℝ n n = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have he : (∑ i, n i • (project n (basis i), -n i)) = ((0, -1) : Point d × ℝ) := by
    have h := sum_liftDirection n n
    simp only [liftDirection_basis] at h
    simpa only [liftDirection, project, hi, one_smul, sub_self] using h
  have h := congrArg (fderiv ℝ v (θ, 0)) he
  simp only [map_sum, map_smul] at h
  change (∑ i, n i • liftDeriv n i v (θ, 0)) = _ at h
  rw [show ((0, -1) : Point d × ℝ) = -((0, 1) : Point d × ℝ) by simp, map_neg] at h
  rw [h, neg_neg]

private theorem lift_trace_joint (hTrace : LiftDirichletTraceContinuous.Stmt)
    (hd : 2 ≤ d) (hm : 0 < m) (Ω : Domain d) {A : Coeff d m} {ℓ : ℝ}
    (hA : SmoothCoefficients A) (he : Elliptic ℓ A) {φ : Field d m}
    (hφ : TorusSmooth φ) (v : boundary Ω → LiftFunction d m)
    (hv : ∀ x : boundary Ω, DirichletLift A (Ω.normal x) φ (v x)) (i : Fin d) :
    Continuous (fun p : boundary Ω × Point d => liftDeriv (Ω.normal p.1) i (v p.1) (p.2, 0)) := by
  rw [continuous_iff_continuousAt]
  intro p
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := hTrace d m hd hm A ℓ hA he φ hφ (Ω.normal p.1) (v p.1)
    (boundary_unit Ω p.1.property) (hv p.1) (ε / 2) (by positivity)
  have hnorm : ∀ᶠ q : boundary Ω × Point d in 𝓝 p, ‖Ω.normal q.1 - Ω.normal p.1‖ < δ := by
    have h := ((boundary_normal_continuous Ω).comp continuous_fst).continuousAt (x := p)
    exact (Metric.tendsto_nhds.1 h δ hδ).mono fun _ hq => by simpa [dist_eq_norm] using hq
  obtain ⟨U, hU, hsub, hV⟩ := (hv p.1).1.1
  have hp : Continuous (fun θ : Point d => liftDeriv (Ω.normal p.1) i (v p.1) (θ, 0)) := by
    unfold liftDeriv
    have hF : Continuous (fun θ : Point d => fderiv ℝ (v p.1) (θ, 0)) :=
      continuousOn_univ.mp
        ((hV.continuousOn_fderiv_of_isOpen hU (by simp)).comp
          (continuous_id.prodMk continuous_const).continuousOn
          (fun θ _ => hsub (show (θ, (0 : ℝ)) ∈ cylinder d by simp [cylinder])))
    exact hF.clm_apply continuous_const
  have hphase : ∀ᶠ q : boundary Ω × Point d in 𝓝 p,
      dist (liftDeriv (Ω.normal p.1) i (v p.1) (q.2, 0))
        (liftDeriv (Ω.normal p.1) i (v p.1) (p.2, 0)) < ε / 2 :=
    Metric.tendsto_nhds.1 (hp.comp continuous_snd).continuousAt (ε / 2) (by positivity)
  filter_upwards [hnorm, hphase] with q hq hq'
  have hnear := hclose (Ω.normal q.1) (v q.1) (boundary_unit Ω q.1.property) hq (hv q.1) i q.2
  exact (dist_triangle _ (liftDeriv (Ω.normal p.1) i (v p.1) (q.2, 0)) _).trans_lt
    ((add_lt_add (by simpa [dist_eq_norm] using hnear) hq').trans_eq (by ring))

private theorem compact_cell (d : ℕ) : ∃ K : Set (Point d), IsCompact K ∧ cell d ⊆ K := by
  let e := PiLp.homeomorph 2 (fun _ : Fin d => ℝ)
  refine ⟨e ⁻¹' (univ.pi fun _ => Icc 0 1), ?_, ?_⟩
  · exact e.isCompact_preimage.mpr (isCompact_univ_pi fun _ => isCompact_Icc)
  · exact fun θ hθ => mem_univ_pi.mpr fun i => Ico_subset_Icc_self (hθ i)

private theorem dirichlet_formula_continuous (hTrace : LiftDirichletTraceContinuous.Stmt)
    (hd : 2 ≤ d) (hm : 0 < m) (Ω : Domain d) {A : Coeff d m} {ℓ : ℝ}
    {χ χstar : Corrector d m} {H : Tensor d m} {g : BoundaryInput d (Fin m)}
    {u : Field d m} (hA : SmoothCoefficients A) (he : Elliptic ℓ A)
    (hc : HasCells A χ χstar H) (hg : SmoothDatum g)
    (hu : DirichletData Ω A H χstar g u) : ContinuousOn u (boundary Ω) := by
  choose V hv using fun x : boundary Ω => (hu.2 x x.property).2
  let n : boundary Ω × Point d → Point d := fun p => Ω.normal p.1
  have hn : Continuous n := (boundary_normal_continuous Ω).comp continuous_fst
  have hn' (i : Fin d) : Continuous (fun p => n p i) := (PiLp.continuous_apply 2 _ i).comp hn
  obtain ⟨hea, hAa, _⟩ := CellAdjointCoefficients.proof d m ℓ A
  have hdepth (k : Fin d) (β : Fin m) :
      Continuous (fun p : boundary Ω × Point d => fderiv ℝ (V p.1 k β) (p.2, 0) (0, 1)) := by
    have hEq (p : boundary Ω × Point d) :=
      depth_trace_eq (boundary_unit Ω p.1.property) (V p.1 k β) p.2
    simp_rw [hEq]
    refine (continuous_finsetSum _ fun i _ => (hn' i).smul ?_).neg
    have hχ := hc.2.1 k β
    exact lift_trace_joint hTrace hd hm Ω (hAa hA) (hea he) ⟨hχ.1.neg, fun y z => by rw [hχ.2.1]⟩
      (fun x => V x k β) (fun x => ((hv x).1.2 k β).1) i
  have hslope (α β : Fin m) :
      Continuous (fun p : boundary Ω × Point d => normalSlope χstar (V p.1) (n p) p.2 α β) := by
    simp only [normalSlope, Matrix.add_apply, Matrix.of_apply]
    refine continuous_const.add (continuous_finsetSum _ fun k _ => (hn' k).mul ?_)
    have hc' := (((hc.2.1 k β).1.continuous_fderiv (by simp)).comp continuous_snd).clm_apply hn
    exact ((PiLp.continuous_apply 2 _ α).comp hc').sub
      ((PiLp.continuous_apply 2 _ α).comp (hdepth k β))
  have hblock : Continuous (fun p : boundary Ω × Point d => normalBlock H (n p)) := by
    refine continuous_matrix fun α β => ?_
    simp only [normalBlock, Matrix.of_apply]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((hn' i).mul continuous_const).mul (hn' j)
  obtain ⟨_, _, _, hinvertible⟩ := hc.2.2.2.2.2.2.2.2
  have hinv : Continuous (fun p : boundary Ω × Point d => (normalBlock H (n p))⁻¹) := by
    rw [continuous_iff_continuousAt]
    intro p
    exact (continuousAt_matrix_inv _ (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp
        (hinvertible _ (boundary_unit Ω p.1.property))))).comp hblock.continuousAt
  have hmicro (α β : Fin m) :
      Continuous (fun p : boundary Ω × Point d => normalBlock (A p.2) (n p) α β) := by
    simp only [normalBlock, Matrix.of_apply]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((hn' i).mul ((hA.2 i j α β).continuous.comp continuous_snd)).mul (hn' j)
  let F (p : boundary Ω × Point d) :=
    dirichletIntegrand A H χstar (V p.1) (n p) (fun θ => g (p.1, θ)) p.2
  have hF : Continuous F := by
    have hg' : Continuous (fun p : boundary Ω × Point d => g (p.1, p.2)) :=
      hg.1.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    unfold F dirichletIntegrand vec
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun α => ?_)
    simp only [Matrix.mulVec_apply_eq_sum, dirichletMultiplier, Matrix.mul_apply,
      Matrix.transpose_apply]
    exact continuous_finsetSum _ fun β _ =>
      (continuous_finsetSum _ fun i _ =>
        (continuous_finsetSum _ fun j _ => (hinv.matrix_elem α j).mul (hslope i j)).mul (hmicro i β)).mul
          ((PiLp.continuous_apply 2 _ β).comp hg')
  obtain ⟨K, hK, hcell⟩ := compact_cell d
  let : CompactSpace (boundary Ω) := isCompact_iff_compactSpace.mp
    (Ω.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
  obtain ⟨B, hB⟩ := (isCompact_univ.prod hK).bddAbove_image hF.norm.continuousOn
  let : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun x : boundary Ω => u x)
  simp only [funext fun x : boundary Ω => (hv x).2.2]
  exact continuous_of_dominated (F := fun x θ => F (x, θ)) (bound := fun _ => B)
    (fun x => (hv x).2.1.aestronglyMeasurable)
    (fun x => (ae_restrict_mem (μ := volume) (cell_measurable d)).mono fun θ hθ =>
      hB (mem_image_of_mem _ ⟨mem_univ x, hcell hθ⟩))
    (integrable_const _)
    (Eventually.of_forall fun θ => hF.comp (continuous_id.prodMk continuous_const))

private theorem coefficient_bound_mono {A : Coeff d m} {k K : ℕ} {M : ℝ}
    (hk : k ≤ K) (hA : CoefficientBound K M A) : CoefficientBound k M A :=
  fun r hr => hA r (hr.trans hk)

private theorem two_point_congr {Ω : Domain d} {γ B : ℝ} {u v : Point d → Vec ι}
    (hv : DataTwoPointBound Ω γ v B)
    (h : ∀ x ∈ boundary Ω, 0 < boundaryKappa Ω x → u x = v x) :
    DataTwoPointBound Ω γ u B := by
  refine ⟨fun x hx hκ => ?_, fun x hx hκ y hy hκ' => ?_⟩
  · rw [h x hx hκ]
    exact hv.1 x hx hκ
  · rw [h x hx hκ, h y hy hκ']
    exact hv.2 x hx hκ y hy hκ'

private theorem dirichlet_pairs
    {Ω : Domain d} {A : Coeff d m} {χstar : Corrector d m} {H : Tensor d m}
    {g : BoundaryInput d (Fin m)} {u : Field d m} {γ B : ℝ}
    (hu : DirichletData Ω A H χstar g u)
    (h : ∀ V : Point d → CylinderCorrector d m,
      (∀ x ∈ boundary Ω, DirichletLayers A χstar (Ω.normal x) (V x)) →
      DataTwoPointBound Ω γ (fun x => average
        (dirichletIntegrand A H χstar (V x) (Ω.normal x) (fun θ => g (x, θ)))) B) :
    DataTwoPointBound Ω γ u B := by
  have hw (x : Point d) : ∃ V : CylinderCorrector d m, ∀ hx : x ∈ boundary Ω,
      DirichletLayers A χstar (Ω.normal x) V ∧
        u x = average (dirichletIntegrand A H χstar V (Ω.normal x) (fun θ => g (x, θ))) := by
    by_cases hx : x ∈ boundary Ω
    · obtain ⟨_, V, hV, _, havg⟩ := hu.2 x hx
      exact ⟨V, fun _ => ⟨hV, havg⟩⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose V hV using hw
  exact two_point_congr (h V fun x hx => (hV x hx).1) fun x hx _ => (hV x hx).2

private theorem neumann_pairs
    {Ω : Domain d} {A : Coeff d m} {χstar : Corrector d m} {H : Tensor d m}
    {g : BoundaryInput d (NeumannIndex d m)} {u : Point d → Vec (NeumannIndex d m)} {γ B : ℝ}
    (hu : NeumannData Ω A H χstar g u)
    (h : ∀ V : Point d → CylinderCorrector d m,
      (∀ x ∈ boundary Ω, Diophantine (Ω.normal x) → NeumannLayers A H χstar (Ω.normal x) (V x)) →
      DataTwoPointBound Ω γ
        (fun x => vec fun (j, k, α) => (neumannPrefactor H (Ω.normal x) j).mulVec
          (fun β => average
            (neumannMeanIntegrand χstar (V x) (Ω.normal x) (fun θ => g (x, θ)) k) β) α) B) :
    DataTwoPointBound Ω γ u B := by
  classical
  have hw (x : Point d) : ∃ V : CylinderCorrector d m, x ∈ boundary Ω →
      Diophantine (Ω.normal x) → NeumannLayers A H χstar (Ω.normal x) V ∧
      ∀ j k α, u x (j, k, α) = (neumannPrefactor H (Ω.normal x) j).mulVec
        (fun β => average (neumannMeanIntegrand χstar V (Ω.normal x)
          (fun θ => g (x, θ)) k) β) α := by
    by_cases hx : x ∈ boundary Ω ∧ Diophantine (Ω.normal x)
    · obtain ⟨_, V, hV, _, havg⟩ := hu.2.2 x hx.1 hx.2
      exact ⟨V, fun _ _ => ⟨hV, havg⟩⟩
    · exact ⟨0, fun hb hd => (hx ⟨hb, hd⟩).elim⟩
  choose V hV using hw
  refine two_point_congr (h V fun x hx hκ => (hV x hx hκ).1) fun x hx hκ => ?_
  have hd : Diophantine (Ω.normal x) :=
    ((DioKappaFacts.proof.2.2 _ (boundary_unit Ω hx)).1).mp (by simpa [boundaryKappa, hx] using hκ)
  ext ⟨j, k, α⟩
  exact (hV x hx hd).2 j k α

private theorem sobolev_of_pairs (hWeak : DataWeakFromSmooth.Stmt)
    (Ω : Domain d) (hd : 2 ≤ d) (p P γ : ℝ)
    (hp : 1 ≤ p) (hpP : p ≤ P) (hP : 2 ≤ P) (hγ : 0 < γ) (hγP : γ * P < (d : ℝ) - 1) :
    ∃ C > 0, ∀ (u : Point d → Vec ι) (B : ℝ), 0 ≤ B → DataTwoPointBound Ω γ u B →
      BoundaryWOneBound Ω p u (C * B) := by
  obtain ⟨C, hC, happrox⟩ := DataChartMollify.proof Ω hd (ι := ι) P γ hP hγ hγP
  obtain ⟨D, hD, hlower⟩ := DataSobolevLower.proof Ω hd P p hp hpP
  refine ⟨D * (2 * C), by positivity, fun u B hB hu => ?_⟩
  obtain ⟨v, hv, hb, hmem, hlim⟩ := happrox u B hB hu
  have hW := hWeak Ω hd P (C * B) hP (mul_nonneg hC.le hB) u v hv hb hmem hlim
  simpa only [mul_assoc] using hlower u _ hW

/-- Both SZ17 estimates, with a common coefficient order and the given data witnesses. -/
public theorem DataQuantitativeSobolev.of_inputs (hSizes : DataInputSizes.Stmt)
    (hDir : DataDirichletTwoPoint.Stmt) (hNeu : DataNeumannTwoPoint.Stmt)
    (hWeak : DataWeakFromSmooth.Stmt) : DataQuantitativeSobolev.Stmt := by
  intro d p hd hp
  let P := max 2 p
  let γ := min (1 / 4) (((d : ℝ) - 1) / (2 * P))
  have hP : 2 ≤ P := le_max_left _ _
  have hpP : p ≤ P := le_max_right _ _
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hγ : 0 < γ :=
    lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hγP : γ * P < (d : ℝ) - 1 := by
    have h : γ ≤ ((d : ℝ) - 1) / (2 * P) := min_le_right _ _
    have hP' : 0 < 2 * P := by positivity
    have h' := (le_div_iff₀ hP').mp h
    nlinarith
  obtain ⟨kD, hkD, hD⟩ := hDir d γ hd hγ
  obtain ⟨kN, _, hN⟩ := hNeu d γ hd hγ
  refine ⟨max kD kN, hkD.trans_le (le_max_left _ _), fun m hm => ⟨?_, ?_⟩⟩
  · intro Ω ℓ M
    obtain ⟨B, hB, hpair⟩ := hD m Ω ℓ M hm
    obtain ⟨C, hC, hSob⟩ := sobolev_of_pairs (ι := Fin m) hWeak Ω hd p P γ hp hpP hP hγ hγP
    refine ⟨C * B, by positivity, fun A g χ χstar H u he hs hbound hg hc hu => ?_⟩
    obtain ⟨hsizes, _, _, _, _, hint, _⟩ := hSizes Ω hd g hg
    refine ⟨hsizes, hint, ?_⟩
    have hpairs := dirichlet_pairs hu fun V hV =>
      hpair A χ χstar H g V he hs (coefficient_bound_mono (le_max_left _ _) hbound) hc hg hV
    simpa only [mul_assoc] using hSob u (B * rmsC1 Ω g) (mul_nonneg hB.le (Real.sqrt_nonneg _)) hpairs
  · intro Ω ℓ M
    obtain ⟨B, hB, hpair⟩ := hN m Ω ℓ M hm
    obtain ⟨C, hC, hSob⟩ := sobolev_of_pairs (ι := NeumannIndex d m)
      hWeak Ω hd p P γ hp hpP hP hγ hγP
    refine ⟨C * B, by positivity, fun A g χ χstar H u he hs hbound hg hc hu => ?_⟩
    obtain ⟨hsizes, _, _, _, _, hint, _⟩ := hSizes Ω hd g hg
    refine ⟨hsizes, hint, ?_⟩
    have hpairs := neumann_pairs hu fun V hV =>
      hpair A χ χstar H g V he hs (coefficient_bound_mono (le_max_right _ _) hbound) hc hg hV
    simpa only [mul_assoc] using hSob u (B * rmsC1 Ω g) (mul_nonneg hB.le (Real.sqrt_nonneg _)) hpairs

private theorem sobolev_from_sz17 (hSizes : DataInputSizes.Stmt)
    {k K : ℕ} (hk : k ≤ K) (hd : 2 ≤ d)
    {IsData : Domain d → Coeff d m → Tensor d m → Corrector d m →
      BoundaryInput d ι → (Point d → Vec ι) → Prop}
    (hSob : SZ17SobolevEstimate ι d m IsData (d : ℝ) k)
    (Ω : Domain d) (ℓ q M : ℝ) (hq : 1 ≤ q) (hqd : q ≤ d) :
    ∃ C > 0, ∀ (A : Coeff d m) (g : BoundaryInput d ι) χ χstar H u,
      Elliptic ℓ A → SmoothCoefficients A → CoefficientBound K M A → SmoothDatum g →
      HasCells A χ χstar H → IsData Ω A H χstar g u →
      HasBoundaryC1Sizes Ω g ∧ BddAbove (c1Size Ω g '' cell d) ∧
        BoundaryWOneBound Ω q u (C * supC1 Ω g) := by
  obtain ⟨B, hB, hW⟩ := hSob Ω ℓ M
  obtain ⟨D, hD, hlower⟩ := DataSobolevLower.proof Ω hd d q hq hqd
  refine ⟨D * B, by positivity, fun A g χ χstar H u he hs hbound hg hc hu => ?_⟩
  obtain ⟨hsizes, hbdd, _, _, _, _, hrms⟩ := hSizes Ω hd g hg
  obtain ⟨huLp, G, hG, hGLp, hnorm⟩ :=
    hlower u _ (hW A g χ χstar H u he hs (coefficient_bound_mono hk hbound) hg hc hu).2.2
  refine ⟨hsizes, hbdd, huLp, G, hG, hGLp, hnorm.trans ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left hrms (mul_nonneg hD.le hB.le)

/-- SZ16 subcritical estimates and the planar norm with a fixed L² approximation. -/
public theorem DataSZ16Sobolev.of_inputs (hSizes : DataInputSizes.Stmt)
    (hDir : DataDirichletTwoPoint.Stmt) (hNeu : DataNeumannTwoPoint.Stmt)
    (hWeak : DataWeakFromSmooth.Stmt) (hFrac : DataFractionalFromSmooth.Stmt) :
    DataSZ16Sobolev.Stmt := by
  intro d hd
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨kW, hkW, hSob⟩ :=
    DataQuantitativeSobolev.of_inputs hSizes hDir hNeu hWeak d d hd (by linarith)
  have hγ : (0 : ℝ) < 1 / 8 := by norm_num
  obtain ⟨kF, _, hD⟩ := hDir d (1 / 8) hd hγ
  refine ⟨max kW kF, (Nat.le_of_lt hkW).trans (le_max_left _ _), fun m hm => ?_⟩
  obtain ⟨hDSob, hNSob⟩ := hSob m hm
  refine ⟨?_, ?_, ?_⟩
  · intro Ω ℓ q M hq hqd
    exact sobolev_from_sz17 hSizes (le_max_left _ _) hd hDSob Ω ℓ q M hq (by linarith)
  · intro _ Ω ℓ M
    obtain ⟨B, hB, hpair⟩ := hD m Ω ℓ M hm
    obtain ⟨C, hC, happ⟩ := DataChartMollify.proof Ω hd (ι := Fin m) 2 (1 / 8)
      le_rfl hγ (by linarith)
    have approximate (A : Coeff d m) (g : BoundaryInput d (Fin m)) χ χstar H u
        (he : Elliptic ℓ A) (hs : SmoothCoefficients A)
        (hbound : CoefficientBound (max kW kF) M A) (hg : SmoothDatum g)
        (hc : HasCells A χ χstar H) (hu : DirichletData Ω A H χstar g u) :=
      happ u (B * rmsC1 Ω g) (mul_nonneg hB.le (Real.sqrt_nonneg _))
        (dirichlet_pairs hu fun V hV =>
          hpair A χ χstar H g V he hs (coefficient_bound_mono (le_max_right _ _) hbound) hc hg hV)
    -- Choose the L² approximation before quantifying over fractional orders.
    choose v hv hb hmem hlim using approximate
    intro s hs
    obtain ⟨D, hD, hfrac⟩ := hFrac Ω hd (ι := Fin m) s hs.1 hs.2
    refine ⟨D * (C * B), by positivity, fun A g χ χstar H u he hs hbound hg hc hu => ?_⟩
    obtain ⟨hsizes, hbdd, _, _, _, _, hrms⟩ := hSizes Ω hd g hg
    obtain ⟨hw, hn⟩ := hfrac u (v A g χ χstar H u he hs hbound hg hc hu) _
      (mul_nonneg hC.le (mul_nonneg hB.le (Real.sqrt_nonneg _)))
      (hv A g χ χstar H u he hs hbound hg hc hu) (hb A g χ χstar H u he hs hbound hg hc hu)
      (hmem A g χ χstar H u he hs hbound hg hc hu) (hlim A g χ χstar H u he hs hbound hg hc hu)
    refine ⟨hsizes, hbdd, hw, hn.trans ?_⟩
    simp only [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hrms hB.le) hC.le) hD.le
  · intro Ω ℓ q M hq hqd
    exact sobolev_from_sz17 hSizes (le_max_left _ _) hd hNSob Ω ℓ q M hq (by linarith)

private theorem finite_coefficient_bound (k : ℕ) {A : Coeff d m}
    (hA : SmoothCoefficients A) : ∃ M, CoefficientBound k M A := by
  classical
  obtain ⟨K, hK, hsub⟩ := compact_cell d
  have hbounded (r : Fin (k + 1)) (i j : Fin d) (α β : Fin m) :
      ∃ C : ℝ, ∀ y ∈ K, ‖iteratedFDeriv ℝ r.val (fun z => A z i j α β) y‖ ≤ C := by
    have hc := (hA.2 i j α β).continuous_iteratedFDeriv (by simp : (r.val : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    obtain ⟨C, hC⟩ := hK.bddAbove_image hc.norm.continuousOn
    exact ⟨C, fun y hy => hC (mem_image_of_mem _ hy)⟩
  choose C hC using hbounded
  let f : Fin (k + 1) × Fin d × Fin d × Fin m × Fin m → ℝ :=
    fun (r, i, j, α, β) => C r i j α β
  obtain ⟨M, hM⟩ := (finite_range f).bddAbove
  exact ⟨M, fun r hr y hy i j α β => (hC ⟨r, by omega⟩ i j α β y (hsub hy)).trans
    (hM (mem_range_self (f := f) (⟨r, by omega⟩, i, j, α, β)))⟩

private theorem holder_continuous {Ω : Domain d} {u : Point d → Vec ι} {α B : ℝ}
    (ha : 0 < α) (hu : DataHolderBound Ω α u B) : ContinuousOn u (boundary Ω) := by
  apply Metric.continuousOn_iff.mpr
  intro x hx ε hε
  have h0 := (Real.continuousAt_rpow_const 0 α (Or.inr ha.le)).const_mul B
  obtain ⟨δ, hδ, hmod⟩ := Metric.continuousAt_iff.mp h0 ε hε
  refine ⟨δ, hδ, fun y hy hxy => ?_⟩
  have hsmall := hmod (by simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hxy :
    dist (dist y x) 0 < δ)
  rw [Real.dist_eq, Real.zero_rpow ha.ne', mul_zero, sub_zero] at hsmall
  rw [dist_eq_norm]
  exact (hu y hy x hx).trans_lt ((le_abs_self _).trans_lt hsmall)

private theorem ae_eqOn_boundary (Ω : Domain d) (hd : 2 ≤ d) {u v : Point d → Vec ι}
    (hu : ContinuousOn u (boundary Ω)) (hv : ContinuousOn v (boundary Ω))
    (he : u =ᵐ[surface Ω] v) : EqOn u v (boundary Ω) := by
  let S := {x | u x = v x}
  have hclosed : IsClosed (boundary Ω ∩ S) := isClosed_frontier.isClosed_eq hu hv
  obtain ⟨c, _, hsample⟩ := DioGoodSample.proof hd Ω
  intro x hx
  have hclosure : x ∈ closure (boundary Ω ∩ S) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨z, hz, hdist, _⟩ := hsample S he x hx (min ε 1)
      (lt_min hε zero_lt_one) (min_le_right _ _)
    exact ⟨z, hz, hdist.trans_le (min_le_left _ _)⟩
  rw [hclosed.closure_eq] at hclosure
  exact hclosure.2

private def HolderAt (Ω : Domain d) (u : Point d → Vec ι) (α B : ℝ) : Prop :=
  ∃ v, v =ᵐ[surface Ω] u ∧
    (∀ x ∈ boundary Ω, 0 < boundaryKappa Ω x → v x = u x) ∧ DataHolderBound Ω α v B

private theorem holder_at_mono {Ω : Domain d} {u : Point d → Vec ι} {α B D : ℝ}
    (h : HolderAt Ω u α B) (hBD : B ≤ D) : HolderAt Ω u α D := by
  obtain ⟨v, hv, hgood, hmod⟩ := h
  exact ⟨v, hv, hgood, fun x hx y hy => (hmod x hx y hy).trans
    (mul_le_mul_of_nonneg_right hBD (Real.rpow_nonneg dist_nonneg _))⟩

private theorem holder_common {Ω : Domain d} (hd : 2 ≤ d) {u : Point d → Vec ι} {B : ℝ → ℝ}
    (h : ∀ α, 0 < α → α < 1 → HolderAt Ω u α (B α)) :
    ∃ v, v =ᵐ[surface Ω] u ∧ (∀ x ∈ boundary Ω, 0 < boundaryKappa Ω x → v x = u x) ∧
      ∀ α, 0 < α → α < 1 → DataHolderBound Ω α v (B α) := by
  obtain ⟨v, hv, hgood, hhalf⟩ := h (1 / 2) (by norm_num) (by norm_num)
  refine ⟨v, hv, hgood, fun α hα hα1 x hx y hy => ?_⟩
  obtain ⟨w, hw, _, hαw⟩ := h α hα hα1
  have heq := ae_eqOn_boundary Ω hd (holder_continuous (by norm_num) hhalf)
    (holder_continuous hα hαw) (hv.trans hw.symm)
  rw [heq hx, heq hy]
  exact hαw x hx y hy

/-- SZ17 L302–304, with agreement on the whole Dirichlet boundary as in AKMP L1598–1607. -/
public theorem DataQuantitativeHolder.of_inputs (hDir : DataDirichletTwoPoint.Stmt)
    (hNeu : DataNeumannTwoPoint.Stmt)
    (hTrace : LiftDirichletTraceContinuous.Stmt) : DataQuantitativeHolder.Stmt := by
  intro d m hd hm Ω ℓ A χ χstar H he hs hc
  have estimate (α : ℝ) : ∃ C > 0, 0 < α → α < 1 →
      (∀ g u, SmoothDatum g → DirichletData Ω A H χstar g u → HolderAt Ω u α (C * rmsC1 Ω g)) ∧
      (∀ g u, SmoothDatum g → NeumannData Ω A H χstar g u → HolderAt Ω u α (C * rmsC1 Ω g)) := by
    by_cases hα : 0 < α ∧ α < 1
    · let γ := min (1 / 2) (1 - α) / 2
      have hmin : 0 < min (1 / 2) (1 - α) := lt_min (by norm_num) (sub_pos.mpr hα.2)
      have hγ : 0 < γ := half_pos hmin
      have hγ' : γ < min (1 / 2) (1 - α) := half_lt_self hmin
      obtain ⟨kD, _, hD⟩ := hDir d γ hd hγ
      obtain ⟨kN, _, hN⟩ := hNeu d γ hd hγ
      obtain ⟨M, hM⟩ := finite_coefficient_bound (max kD kN) hs
      obtain ⟨BD, hBD, hDpair⟩ := hD m Ω ℓ M hm
      obtain ⟨BN, hBN, hNpair⟩ := hN m Ω ℓ M hm
      obtain ⟨CD, hCD, hDhold⟩ := DataHolderFromPairs.proof Ω hd (ι := Fin m) α γ hα.1 hα.2 hγ hγ'
      obtain ⟨CN, hCN, hNhold⟩ := DataHolderFromPairs.proof Ω hd (ι := NeumannIndex d m) α γ hα.1 hα.2 hγ hγ'
      refine ⟨max (CD * BD) (CN * BN), (mul_pos hCD hBD).trans_le (le_max_left _ _),
        fun _ _ => ⟨?_, ?_⟩⟩
      · intro g u hg hu
        have hpair := dirichlet_pairs hu fun V hV =>
          hDpair A χ χstar H g V he hs (coefficient_bound_mono (le_max_left _ _) hM) hc hg hV
        have hrep : HolderAt Ω u α ((CD * BD) * rmsC1 Ω g) := by
          rw [mul_assoc]
          exact hDhold u (BD * rmsC1 Ω g) (mul_nonneg hBD.le (Real.sqrt_nonneg _)) hpair
        exact holder_at_mono hrep (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
      · intro g u hg hu
        have hpair := neumann_pairs hu fun V hV =>
          hNpair A χ χstar H g V he hs (coefficient_bound_mono (le_max_right _ _) hM) hc hg hV
        have hrep : HolderAt Ω u α ((CN * BN) * rmsC1 Ω g) := by
          rw [mul_assoc]
          exact hNhold u (BN * rmsC1 Ω g) (mul_nonneg hBN.le (Real.sqrt_nonneg _)) hpair
        exact holder_at_mono hrep (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
    · exact ⟨1, zero_lt_one, fun ha ha' => (hα ⟨ha, ha'⟩).elim⟩
  choose C hC hest using estimate
  refine ⟨C, fun α _ _ => hC α, ?_, ?_⟩
  · intro g u hg hu
    obtain ⟨v, hv, _, hmod⟩ := holder_common hd (B := fun α => C α * rmsC1 Ω g)
      fun α hα hα' => (hest α hα hα').1 g u hg hu
    have hvc := holder_continuous (by norm_num : 0 < (1 / 2 : ℝ))
      (hmod (1 / 2) (by norm_num) (by norm_num))
    exact ⟨v, hv, fun _ hx => ae_eqOn_boundary Ω hd hvc
      (dirichlet_formula_continuous hTrace hd hm Ω hs he hc hg hu) hv hx, hmod⟩
  · intro g u hg hu
    exact holder_common hd (B := fun α => C α * rmsC1 Ω g)
      fun α hα hα' => (hest α hα hα').2 g u hg hu

end BoundaryLayers
