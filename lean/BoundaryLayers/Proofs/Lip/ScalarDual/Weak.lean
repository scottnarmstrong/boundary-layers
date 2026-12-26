/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Lip.ScalarDual.Adjoint
public import BoundaryLayers.Statements.Lip.Boundary
public import BoundaryLayers.Statements.Lip.Bridge
public import BoundaryLayers.Statements.Rate.Convergence
public import BoundaryLayers.Statements.Found.Solvability
public import BoundaryLayers.Statements.Found.WeakRegularity
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.Main
import BoundaryLayers.Proofs.Found.SmoothAndCompactEnergyDensity.Main
import BoundaryLayers.Proofs.Found.SurfaceGraphArea.Main
import BoundaryLayers.Proofs.Rate.PatchGeometry.RatePatchCompare
import BoundaryLayers.Proofs.Cell.CellColumns.CellColumns
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Layercake

/-! Weak Neumann duality with a volume compensator, PROOF §§3.3 and 6.4.
The weak boundary functional uses SZ16 L150–158 and the normalization uses
SZ16 L3483–3486. This replaces the boundary representation of SZ16 L454–477. -/

open MeasureTheory MeasureTheory.Measure Set Filter TopologicalSpace
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem weakDomainOpen (Ω : Domain d) : IsOpen Ω.interior := by
  obtain ⟨ρ, hs, hΩ, _⟩ := Ω.definingFunction
  rw [hΩ]
  exact isOpen_lt hs.continuous continuous_const

private theorem weakDomainClass (Ω : Domain d) : InDomainClass Ω Ω.interior Ω.normal := by
  refine Or.inl ⟨1, le_rfl, 0, by simp [dilatedDomain], ?_⟩
  intro x _
  simp

private theorem weakFluxStack (D : Fin d → Field d m) :
    ∃ W : FluxField d m, fluxRow W = D := by
  refine ⟨fun x => vec (fun i => D i.1 x i.2), ?_⟩
  funext i x
  ext α
  rfl

private theorem weakPairStack (H : Tensor d m) (W : FluxField d m) (φ : Field d m) (x : Point d) :
    weakFluxPairing H (fluxRow W) φ x = gradientPair (fun _ => H) W (gradVec φ) x := by
  simp only [weakFluxPairing, gradientPair, actOnGradient, gradVec, fluxRow, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type, vec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun α _ =>
    Finset.sum_congr rfl fun β _ => by ring

private theorem weakInteriorTest {Ω : Domain d} {g : Point d → Vec (NeumannIndex d m)}
    {q : Field d m} {φ : Field d m} (hφ : tsupport φ ⊆ Ω.interior) :
    neumannBoundary Ω q g φ = 0 := by
  have hb : ∀ x ∈ boundary Ω, x ∉ tsupport φ := by
    intro x hx hs
    exact (disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr (weakDomainOpen Ω)).symm) (hφ hs) hx
  have h1 : (fun x => inner ℝ (q x) (φ x)) =ᵐ[surface Ω] fun _ => 0 := by
    filter_upwards [ae_restrict_mem (isClosed_frontier : IsClosed (boundary Ω)).measurableSet] with x hx
    simp [image_eq_zero_of_notMem_tsupport (hb x hx)]
  have h2 : (fun x => ∑ i, ∑ j, ∑ α, g x (i, j, α) *
      (fderiv ℝ φ x (tangent (Ω.normal x) i j)) α) =ᵐ[surface Ω] fun _ => 0 := by
    filter_upwards [ae_restrict_mem (isClosed_frontier : IsClosed (boundary Ω)).measurableSet] with x hx
    simp [fderiv_of_notMem_tsupport ℝ (hb x hx)]
  rw [neumannBoundary, integral_congr_ae h1, integral_congr_ae h2]
  simp

private theorem weakRestrictGradient {U V : Set (Point d)} (hUV : U ⊆ V)
    (_hU : MeasurableSet U) {u : Field d m} {W : FluxField d m}
    (hw : HasWeakGradientOn V u W) : HasWeakGradientOn U u W := by
  let hμ := Measure.restrict_mono_set volume hUV
  refine ⟨hw.1.mono_measure hμ, hw.2.1.mono_measure hμ, ?_⟩
  intro i φ hφ
  obtain ⟨h1, h2, he⟩ := hw.2.2 i φ ⟨hφ.1, hφ.2.1, fun _ =>
    (hφ.2.2 rfl).trans hUV⟩
  have hEq {f : Point d → ℝ} (hf : ∀ x ∉ U, f x = 0) :
      (∫ x in U, f x) = ∫ x in V, f x := by
    rw [← Measure.restrict_restrict_of_subset hUV]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero hf
  refine ⟨h1.mono_measure hμ, h2.mono_measure hμ, ?_⟩
  rw [hEq (fun x hx => by simp [derivCoord, fderiv_of_notMem_tsupport ℝ
      (fun hn => hx (hφ.2.2 rfl hn))]),
    hEq (fun x hx => by simp [image_eq_zero_of_notMem_tsupport
      (fun hn => hx (hφ.2.2 rfl hn))]), he]

private theorem weakLocalSmooth (hpatch : WeakPatchSmooth.Stmt)
    (hd : 2 ≤ d) {Ω : Domain d} {ell : ℝ} {H : Tensor d m}
    (hH : Elliptic ell (fun _ => H)) {u q : Field d m}
    {g : Point d → Vec (NeumannIndex d m)} {W : FluxField d m}
    (hW : HasWeakGradientOn Ω.interior u W)
    (hEq : ∀ φ : Field d m, SmoothNear (closure Ω.interior) φ →
      Integrable (gradientPair (fun _ => H) W (gradVec φ)) (bulk Ω) ∧
      (∫ x, gradientPair (fun _ => H) W (gradVec φ) x ∂bulk Ω) =
        neumannBoundary Ω q g φ)
    (x : Point d) (hx : x ∈ Ω.interior) :
    ∃ r > (0 : ℝ), ∃ v : Field d m,
      Metric.ball x r ⊆ Ω.interior ∧ ContDiffOn ℝ ∞ v (Metric.ball x r) ∧
        v =ᵐ[volume.restrict (Metric.ball x r)] u := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ((weakDomainOpen Ω).mem_nhds hx)
  have hclass : InDomainClass Ω (univ : Set (Point d)) 0 := Or.inr (Or.inr rfl)
  have hpatch' : PatchWeakEquation .conormal univ x r (fun _ => H) 0 0 u W := by
    unfold PatchWeakEquation
    simp only [univ_inter]
    refine ⟨weakRestrictGradient hball Metric.isOpen_ball.measurableSet hW,
      (fun h => nomatch h), ?_⟩
    intro φ hφ hsup
    obtain ⟨hi, he⟩ := hEq φ ⟨univ, isOpen_univ, subset_univ _, hφ.1.contDiffOn⟩
    rw [weakInteriorTest (hsup.trans hball)] at he
    refine ⟨hi.mono_measure (Measure.restrict_mono_set volume hball), by simp, by simp, ?_⟩
    have hzero (y : Point d) (hy : y ∉ Metric.ball x r) :
        gradientPair (fun _ => H) W (gradVec φ) y = 0 := by
      have hj : y ∉ tsupport φ := fun hs => hy (hsup hs)
      have heq : gradVec φ y = 0 := by
        ext i
        simp [gradVec, derivCoord, fderiv_of_notMem_tsupport ℝ hj, vec]
      simp [gradientPair, heq]
    have hsame : (∫ y in Metric.ball x r, gradientPair (fun _ => H) W (gradVec φ) y) =
        ∫ y, gradientPair (fun _ => H) W (gradVec φ) y ∂bulk Ω := by
      rw [bulk, ← Measure.restrict_restrict_of_subset hball]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero hzero
    simpa [volumeLoad] using hsame.trans he
  obtain ⟨v, hv, hae, _, _, _⟩ := hpatch Ω univ 0 .conormal x r ell (fun _ => H)
    0 u 0 W hd hclass (by simp) hr hH
    (fun _ _ _ _ => ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩)
    ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
    ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩ hpatch'
  have hv' : ContDiffOn ℝ ∞ v (Metric.ball x (r / 2)) := by
    obtain ⟨U, _, hU, hs⟩ := hv
    exact hs.mono (by simpa using hU)
  exact ⟨r / 2, by positivity, v, (Metric.ball_subset_ball (by linarith)).trans hball,
    hv', by simpa using hae⟩

private theorem glueInterior {Ω : Domain d} {u : Field d m}
    (hloc : ∀ x ∈ Ω.interior, ∃ r > (0 : ℝ), ∃ v : Field d m,
      Metric.ball x r ⊆ Ω.interior ∧ ContDiffOn ℝ ∞ v (Metric.ball x r) ∧
        v =ᵐ[volume.restrict (Metric.ball x r)] u) :
    ∃ v : Field d m, SmoothNear Ω.interior v ∧ v =ᵐ[bulk Ω] u := by
  classical
  have hx (x : Ω.interior) := hloc x x.2
  choose r hr f hf hc ha using hx
  let V := fun x : Ω.interior => Metric.ball (x : Point d) (r x)
  let v : Field d m := fun x => if h : x ∈ Ω.interior then f ⟨x, h⟩ x else 0
  have hmatch (x : Ω.interior) : EqOn v (f x) (V x) := by
    intro y hy
    have hmem : y ∈ Ω.interior := hf x hy
    let z : Ω.interior := ⟨y, hmem⟩
    have hz : y ∈ V z := Metric.mem_ball_self (hr z)
    have hi : IsOpen (V x ∩ V z) := Metric.isOpen_ball.inter Metric.isOpen_ball
    have he := (Measure.eqOn_open_of_ae_eq
      ((ha x).filter_mono (ae_mono (Measure.restrict_mono_set volume inter_subset_left)) |>.trans
        ((ha z).filter_mono (ae_mono (Measure.restrict_mono_set volume inter_subset_right))).symm)
      hi ((hc x).continuousOn.mono inter_subset_left)
      ((hc z).continuousOn.mono inter_subset_right)) ⟨hy, hz⟩
    simpa [v, hmem, z] using he.symm
  refine ⟨v, ⟨Ω.interior, weakDomainOpen Ω, subset_rfl, ?_⟩, ?_⟩
  · apply contDiffOn_of_locally_contDiffOn
    intro x hx
    let z : Ω.interior := ⟨x, hx⟩
    refine ⟨V z, Metric.isOpen_ball, Metric.mem_ball_self (hr z), ?_⟩
    exact ((hc z).congr (fun y hy => hmatch z hy)).mono inter_subset_right
  obtain ⟨I, hI, hcover⟩ := isOpen_iUnion_countable V (fun _ => Metric.isOpen_ball)
  have hunion : ⋃ x, V x = Ω.interior := by
    apply subset_antisymm
    · exact iUnion_subset hf
    · intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr _)⟩
  change v =ᵐ[volume.restrict Ω.interior] u
  rw [← hunion, ← hcover, Filter.EventuallyEq, ae_restrict_biUnion_iff _ hI]
  intro i _
  filter_upwards [ae_restrict_mem (show MeasurableSet (V i) from Metric.isOpen_ball.measurableSet), ha i] with y hy hey
  exact (hmatch i hy).trans hey

private theorem weakGradSmooth {U : Set (Point d)} {φ : Field d m}
    (hφ : SmoothNear U φ) : SmoothNear U (gradVec φ) := by
  obtain ⟨V, hV, hUV, h⟩ := hφ
  refine ⟨V, hV, hUV, contDiffOn_euclidean.mpr ?_⟩
  rintro ⟨i, α⟩
  exact contDiffOn_euclidean.mp ((h.fderiv_of_isOpen hV (by simp)).clm_apply contDiffOn_const) α

private theorem weakSmoothCont {U : Set (Point d)} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : Point d → E} (hv : SmoothNear U v) : ContinuousOn v U := by
  obtain ⟨V, _, h, hv⟩ := hv
  exact hv.continuousOn.mono h

private theorem weakGradientExterior {Ω : Domain d} {a : ℝ} {p : Point d}
    {ψ v : Field d m} {W : FluxField d m}
    (hv : SmoothNear (closure Ω.interior) v)
    (hψ : SmoothNear (closure Ω.interior \ Metric.closedBall p a) ψ)
    (hvg : gradVec v =ᵐ[bulk Ω] W)
    (hψg : gradVec ψ =ᵐ[volume.restrict (Ω.interior \ Metric.closedBall p a)] W) :
    EqOn (gradVec v) (gradVec ψ) (closure Ω.interior \ Metric.closedBall p a) := by
  let S := Metric.closedBall p a
  let U := Ω.interior \ S
  let T := closure Ω.interior \ S
  have hU : IsOpen U := (weakDomainOpen Ω).sdiff Metric.isClosed_closedBall
  have hUT : U ⊆ T := sdiff_subset_sdiff_left subset_closure
  have hTU : T ⊆ closure U := by
    intro x hx
    rw [mem_closure_iff]
    intro V hV hxV
    obtain ⟨z, hzV, hzΩ⟩ := mem_closure_iff.mp hx.1 (V ∩ Sᶜ)
      (hV.inter Metric.isClosed_closedBall.isOpen_compl) ⟨hxV, hx.2⟩
    exact ⟨z, hzV.1, hzΩ, hzV.2⟩
  have hvs := (weakSmoothCont (weakGradSmooth hv)).mono (sdiff_subset : T ⊆ closure Ω.interior)
  have hψs := weakSmoothCont (weakGradSmooth hψ)
  have hae : gradVec v =ᵐ[volume.restrict U] gradVec ψ :=
    (hvg.filter_mono (ae_mono (Measure.restrict_mono_set volume sdiff_subset))).trans hψg.symm
  exact (Measure.eqOn_open_of_ae_eq hae hU (hvs.mono hUT) (hψs.mono hUT)).of_subset_closure
    hvs hψs hUT hTU

private theorem smoothScalarAdjoint (hscalar : LipScalarOffGradient.Stmt)
    (hpatch : WeakPatchSmooth.Stmt)
    (hd : 2 ≤ d) (Ω : Domain d) (H : Tensor d m) (ell : ℝ)
    (hH : Elliptic ell (fun _ => H)) :
    ∃ C > (0 : ℝ), ∀ (p : Point d) (a : ℝ) (F : Field d m),
      p ∈ Ω.interior → 0 < a → ContDiff ℝ ∞ F → MemLp F 2 (bulk Ω) →
      EqOn F 0 (Ω.interior \ Metric.ball p a) →
      ∃ φ : Field d m, BdryTestSolution Ω .conormal (adjoint (fun _ => H))
        (rateAdjointSource Ω .conormal F) φ ∧
        ∀ y ∈ closure Ω.interior, 4 * a ≤ dist p y →
          ‖gradVec φ y‖ ≤ C * dist p y ^ (1 - (d : ℝ)) * normLp 1 (bulk Ω) F := by
  let A : Coeff d m := fun _ => H
  have hA : SmoothCoefficients A := ⟨fun _ _ => rfl, fun _ _ _ _ => contDiff_const⟩
  have hAa := (CellAdjointCoefficients.proof d m ell A).1 hH
  obtain ⟨C, hC, hs⟩ := hscalar Ω ell A hd hH hA
  refine ⟨C, hC, ?_⟩
  intro p a F hp ha hF hF2 hFs
  obtain ⟨ψ, W, hψ, hm, _, _, _, _, hgrad⟩ := hs p a 1 F (subset_closure hp) ha zero_lt_one hF2 hFs
  have hAeq : oscillating A 1 = A := rfl
  rw [hAeq] at hψ
  let f := fun x => F x - volumeMean Ω.interior F
  have hf : ContDiff ℝ ∞ f := hF.sub contDiff_const
  obtain ⟨R, hR, hcover⟩ := Ω.bounded.closure.subset_ball_lt 0 p
  have hlarge : closure Ω.interior ⊆ Metric.ball p (2 * R) :=
    hcover.trans (Metric.ball_subset_ball (by linarith))
  have hfull : Ω.interior ∩ Metric.ball p (2 * R) = Ω.interior :=
    inter_eq_left.mpr (subset_closure.trans hlarge)
  have hpatch' : PatchWeakEquation .conormal Ω.interior p (2 * R) (adjoint A) f 0 ψ W := by
    unfold PatchWeakEquation
    rw [hfull]
    refine ⟨by simpa only [hfull] using (hψ.1 p (2 * R) (by positivity)).1,
      (fun h => nomatch h), ?_⟩
    intro φ hφ _
    obtain ⟨hi, he⟩ := hψ.2.1.2 φ hφ
    refine ⟨hi, ?_, by simp, he⟩
    exact ((hf.continuous.inner hφ.1.continuous).continuousOn.integrableOn_compact
      Ω.bounded.isCompact_closure).mono_set subset_closure
  obtain ⟨φ, hφ, hva, hvg, hop, hbc⟩ := hpatch Ω Ω.interior Ω.normal .conormal p (2 * R)
    ell (adjoint A) f ψ 0 W hd (weakDomainClass Ω) (subset_closure hp) (by positivity) hAa
    (fun _ _ _ _ => ⟨univ, isOpen_univ, subset_univ _, contDiff_const.contDiffOn⟩)
    ⟨univ, isOpen_univ, subset_univ _, hf.contDiffOn⟩
    ⟨univ, isOpen_univ, subset_univ _, contDiff_const.contDiffOn⟩ hpatch'
  rw [show 2 * R / 2 = R by ring] at hφ hva hvg hop hbc
  have hRbulk : Ω.interior ∩ Metric.ball p R = Ω.interior :=
    inter_eq_left.mpr (subset_closure.trans hcover)
  have hRface : frontier Ω.interior ∩ Metric.ball p R = boundary Ω :=
    inter_eq_left.mpr (frontier_subset_closure.trans hcover)
  rw [SmoothPatch, inter_eq_left.mpr hcover] at hφ
  rw [hRbulk] at hva hvg hop
  rw [hRface] at hbc
  have hbulk : IsFiniteMeasure (volume.restrict Ω.interior) :=
    isFiniteMeasure_restrict.mpr Ω.bounded.measure_lt_top.ne
  have hψI : Integrable ψ (bulk Ω) := by
    have h := (hψ.1 p (2 * R) (by positivity)).1.1
    rw [hfull] at h
    exact h.integrable (by norm_num)
  have hφI : Integrable φ (bulk Ω) := hψI.congr hva.symm
  have hφmean : (∫ x, φ x ∂bulk Ω) = 0 := (integral_congr_ae hva).trans hm
  have hrow : ∀ i : Fin d, fluxRow (0 : FluxField d m) i = 0 := by
    intro i
    funext x
    ext α
    rfl
  have hzero : fluxDiv (0 : FluxField d m) = 0 := by
    funext x
    simp [fluxDiv, hrow, derivCoord]
  have hzero' : normalFlux Ω.normal (0 : FluxField d m) = 0 := by
    funext x
    simp [normalFlux, hrow]
  refine ⟨φ, ⟨hφ, by simpa [hzero, rateAdjointSource, f] using hop,
    by simpa [hzero'] using hbc, fun _ => ⟨hφI, hφmean⟩⟩, ?_⟩
  intro y hy hry
  have hext : y ∈ closure Ω.interior \ Metric.closedBall p a :=
    ⟨hy, by simp only [Metric.mem_closedBall, not_le, dist_comm y p]; linarith⟩
  rw [weakGradientExterior hφ hψ.2.2.1 hvg hψ.2.2.2 hext]
  exact hgrad y hy hry

/-- Annular integration with exponent (p) at most the surface dimension.
At the endpoint the sum costs the number of rings. At a strict exponent
the geometric series is bounded independently of the initial radius. -/
private theorem surfacePower (hd : 2 ≤ d) (Ω : Domain d) :
    ∃ C > (0 : ℝ), ∀ x ∈ Ω.interior,
      let δ := Metric.infDist x (boundary Ω)
      Integrable (fun y => dist x y ^ (1 - (d : ℝ))) (surface Ω) ∧
      (∫ y, dist x y ^ (1 - (d : ℝ)) ∂surface Ω) ≤ C * (1 + Real.log (2 + δ⁻¹)) ∧
      Integrable (fun y => dist x y ^ (3 / 2 - (d : ℝ))) (surface Ω) ∧
      (∫ y, dist x y ^ (3 / 2 - (d : ℝ)) ∂surface Ω) ≤ C := by
  obtain ⟨S, hS, hball⟩ := DomainSurfaceBall.proof Ω hd
  obtain ⟨R, hR, hcover⟩ := Ω.bounded.closure.subset_ball_lt 0 0
  let μ := surface Ω
  have hball' (x : Point d) (r : ℝ) (hr : 0 < r) :
      μ (Metric.ball x r) ≤ ENNReal.ofReal (S * r ^ (d - 1)) :=
    hball Ω.interior Ω.normal (weakDomainClass Ω) x r hr
  have hμ : IsFiniteMeasure μ := by
    constructor
    have he : μ univ = μ (Metric.ball 0 R) := by
      dsimp [μ, surface]
      rw [Measure.restrict_apply MeasurableSet.univ,
        Measure.restrict_apply Metric.isOpen_ball.measurableSet, univ_inter,
        inter_eq_right.mpr (show boundary Ω ⊆ Metric.ball 0 R from frontier_subset_closure.trans hcover)]
    rw [he]
    exact (hball' 0 R hR).trans_lt ENNReal.ofReal_lt_top
  let V := μ.real univ
  let B := S * 2 ^ (d - 1)
  let J := Real.sqrt 2
  have hJ : 1 < J := by dsimp [J]; rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let C := V + B * (Real.log 2)⁻¹ + B + B * J / (J - 1) + 1
  have hC : 0 < C := by dsimp [C, V, B]; positivity
  refine ⟨C, hC, ?_⟩
  intro x hx
  let δ := Metric.infDist x (boundary Ω)
  have hfaceNE : (boundary Ω).Nonempty := by
    have := DomainClassBasic.proof Ω Ω.interior Ω.normal hd (weakDomainClass Ω)
    exact this.2.2.2.1 (fun h => by
      have hb := Ω.bounded
      rw [h] at hb
      have : Nontrivial (Point d) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
      exact NormedSpace.unbounded_univ ℝ (Point d) hb)
  have hδ : 0 < δ := (isClosed_frontier : IsClosed (boundary Ω)).notMem_iff_infDist_pos hfaceNE |>.mp
    (fun hy => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr (weakDomainOpen Ω)).symm hx hy)
  let a := min δ 1
  have ha : 0 < a := lt_min hδ zero_lt_one
  have ha₁ : a ≤ 1 := min_le_right _ _
  have hδy : ∀ᵐ y ∂μ, a ≤ dist x y := by
    filter_upwards [ae_restrict_mem (isClosed_frontier : IsClosed (boundary Ω)).measurableSet] with y hy
    exact (min_le_left _ _).trans (Metric.infDist_le_dist_of_mem hy)
  let q := Real.log a⁻¹ / Real.log 2
  have hq : 0 ≤ q := div_nonneg (Real.log_nonneg ((one_le_inv₀ ha).2 ha₁)) hlog2.le
  let N := ⌈q⌉₊
  let t := fun n : ℕ => (2 : ℝ) ^ n * a
  have ht (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have hstep (n : ℕ) : t (n + 1) = 2 * t n := by simp [t, pow_succ]; ring
  have hN : 1 ≤ t N := by
    apply (inv_le_iff_one_le_mul₀ ha).mp
    apply (Real.log_le_log_iff (inv_pos.mpr ha) (by positivity)).mp
    rw [Real.log_pow]
    exact (div_le_iff₀ hlog2).mp (Nat.le_ceil q)
  have hN₂ : t N ≤ 2 := by
    have h := Nat.ceil_lt_add_one hq
    have hh : (N : ℝ) * Real.log 2 ≤ Real.log a⁻¹ + Real.log 2 := by
      have := mul_le_mul_of_nonneg_right h.le hlog2.le
      dsimp [N, q] at *
      simpa [add_mul, div_mul_cancel₀ _ hlog2.ne'] using this
    have he : (2 : ℝ) ^ N ≤ a⁻¹ * 2 := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_pow, Real.log_mul (inv_ne_zero ha.ne') (by norm_num)]
      exact hh
    dsimp [t]
    calc
      _ ≤ (a⁻¹ * 2) * a := mul_le_mul_of_nonneg_right he ha.le
      _ = 2 := by field_simp
  have hNlog : (N : ℝ) ≤ Real.log (2 + δ⁻¹) / Real.log 2 + 1 := by
    have haInv : a⁻¹ ≤ 2 + δ⁻¹ := by
      by_cases h : δ ≤ 1
      · rw [show a = δ from min_eq_left h]; linarith
      · rw [show a = 1 from min_eq_right (le_of_not_ge h), inv_one]
        linarith [inv_nonneg.mpr hδ.le]
    exact (Nat.ceil_lt_add_one hq).le.trans
      (add_le_add_left (div_le_div_of_nonneg_right (Real.log_le_log (inv_pos.mpr ha) haInv) hlog2.le) _)
  have hp (e : ℝ) (he : e = 1 - (d : ℝ) ∨ e = 3 / 2 - (d : ℝ)) :
      Integrable (fun y => dist x y ^ e) μ ∧
      (∫ y, dist x y ^ e ∂μ) ≤
        V + B * (if e = 1 - (d : ℝ) then (N : ℝ) else J / (J - 1)) := by
    have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have he₀ : e ≤ 0 := by rcases he with rfl | rfl <;> linarith
    let f := fun y => dist x y ^ e
    have hf : Integrable f μ := (integrable_const (a ^ e)).mono'
      ((continuous_const.dist continuous_id).measurable.pow_const _).aestronglyMeasurable
      (hδy.mono fun y hy => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg dist_nonneg _)]
        exact Real.rpow_le_rpow_of_nonpos ha hy he₀)
    let U := fun n => Metric.ball x (t n)
    have hUi (n : ℕ) : U n ⊆ U (n + 1) := by
      apply Metric.ball_subset_ball
      rw [hstep]
      linarith [ht n]
    have hquant (n : ℕ) :
        (∫ y in U (n + 1) \ U n, f y ∂μ) ≤ B * t n ^ (e + (d : ℝ) - 1) := by
      have hmeas : MeasurableSet (U (n + 1) \ U n) :=
        Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
      calc
        _ ≤ ∫ _ in U (n + 1) \ U n, t n ^ e ∂μ := by
          apply setIntegral_mono_on hf.integrableOn (integrable_const _).integrableOn hmeas
          intro y hy
          exact Real.rpow_le_rpow_of_nonpos (ht n)
            (by simpa [U, Metric.mem_ball, dist_comm x y] using hy.2) he₀
        _ = μ.real (U (n + 1) \ U n) * t n ^ e := setIntegral_const _
        _ ≤ (S * (t (n + 1)) ^ (d - 1)) * t n ^ e := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact (measureReal_mono sdiff_subset).trans
            (by
              have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hball' x _ (ht (n + 1)))
              simpa [U, Measure.real_def, ENNReal.toReal_ofReal (by positivity : 0 ≤ S * t (n + 1) ^ (d - 1))] using hh)
        _ = _ := by
          rw [hstep, mul_pow, ← Real.rpow_natCast (t n), Nat.cast_sub (by omega : 1 ≤ d)]
          have hpow : t n ^ ((d : ℝ) - 1) * t n ^ e =
              t n ^ (e + (d : ℝ) - 1) := by
            rw [← Real.rpow_add (ht n)]
            congr 1
            ring
          dsimp [B]
          rw [← hpow]
          ring_nf
    have hzero : (∫ y in U 0, f y ∂μ) = 0 := by
      apply integral_eq_zero_of_ae
      rw [Filter.EventuallyEq, ae_restrict_iff' (show MeasurableSet (U 0) from Metric.isOpen_ball.measurableSet)]
      exact hδy.mono fun y hy hy' => False.elim
        (not_lt_of_ge hy (by simpa [U, t, Metric.mem_ball, dist_comm x y] using hy'))
    have hsplit (n : ℕ) :
        (∫ y in U (n + 1), f y ∂μ) =
          (∫ y in U n, f y ∂μ) + ∫ y in U (n + 1) \ U n, f y ∂μ := by
      rw [setIntegral_sdiff Metric.isOpen_ball.measurableSet hf.integrableOn (hUi n)]
      ring
    have hsum (n : ℕ) : (∫ y in U n, f y ∂μ) ≤
        B * (if e = 1 - (d : ℝ) then (n : ℝ) else Real.sqrt (t n) / (J - 1)) := by
      induction n with
      | zero =>
        rw [hzero]
        split <;> positivity
      | succ n ih =>
        rw [hsplit n]
        by_cases h : e = 1 - (d : ℝ)
        · simp only [h, ite_true] at ih ⊢
          have hh := hquant n
          rw [h, show 1 - (d : ℝ) + (d : ℝ) - 1 = 0 by ring, Real.rpow_zero, mul_one] at hh
          push_cast
          linarith
        · simp only [h, ite_false] at ih ⊢
          have he' := he.resolve_left h
          have hh := hquant n
          rw [he', show 3 / 2 - (d : ℝ) + (d : ℝ) - 1 = (1 / 2 : ℝ) by ring,
            ← Real.sqrt_eq_rpow] at hh
          rw [hstep, Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
          change _ ≤ B * (J * Real.sqrt (t n) / (J - 1))
          have hiden : B * (J * Real.sqrt (t n) / (J - 1)) =
              B * (Real.sqrt (t n) / (J - 1)) + B * Real.sqrt (t n) := by
            field_simp [show J - 1 ≠ 0 by linarith]
            ring
          rw [hiden]
          exact add_le_add ih hh
    have htail : (∫ y in (U N)ᶜ, f y ∂μ) ≤ V := by
      calc
        _ ≤ ∫ _ in (U N)ᶜ, (1 : ℝ) ∂μ := by
          apply setIntegral_mono_on hf.integrableOn (integrable_const _).integrableOn
            Metric.isOpen_ball.measurableSet.compl
          intro y hy
          have hdist : t N ≤ dist x y := by simpa [U, Metric.mem_ball, dist_comm x y] using hy
          simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (hN.trans hdist) he₀
        _ ≤ V := by simpa [V, setIntegral_const] using
          (measureReal_mono (μ := μ) (subset_univ ((U N)ᶜ)))
    refine ⟨hf, ?_⟩
    rw [← integral_add_compl Metric.isOpen_ball.measurableSet hf]
    have heN := hsum N
    by_cases h : e = 1 - (d : ℝ)
    · simp only [h, ite_true] at heN ⊢
      linarith
    · simp only [h, ite_false] at heN ⊢
      have hs : Real.sqrt (t N) ≤ J := Real.sqrt_le_sqrt hN₂
      have hh : B * (Real.sqrt (t N) / (J - 1)) ≤ B * (J / (J - 1)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs (by linarith)) (by positivity)
      exact (add_le_add (heN.trans hh) htail).trans_eq (by ring)
  obtain ⟨hi, hcrit⟩ := hp (1 - (d : ℝ)) (Or.inl rfl)
  obtain ⟨hj, hsub⟩ := hp (3 / 2 - (d : ℝ)) (Or.inr rfl)
  simp only [ite_true] at hcrit
  simp only [show ¬ (3 / 2 - (d : ℝ) = 1 - (d : ℝ)) by linarith, ite_false] at hsub
  have hlog : 0 ≤ Real.log (2 + δ⁻¹) := Real.log_nonneg (by linarith [inv_nonneg.mpr hδ.le])
  refine ⟨hi, hcrit.trans ?_, hj, hsub.trans ?_⟩
  · have hb : 0 ≤ B := by dsimp [B]; positivity
    have h := mul_le_mul_of_nonneg_left hNlog hb
    change V + B * N ≤ C * (1 + Real.log (2 + δ⁻¹))
    dsimp only [C]
    rw [div_eq_mul_inv] at h
    calc
      _ ≤ V + B * (Real.log (2 + δ⁻¹) * (Real.log 2)⁻¹ + 1) := add_le_add_right h _
      _ = (V + B) + (B * (Real.log 2)⁻¹) * Real.log (2 + δ⁻¹) := by ring
      _ ≤ _ := by
        have h1 : V + B ≤ V + B * (Real.log 2)⁻¹ + B + B * J / (J - 1) + 1 := by
          linarith [show 0 ≤ B * (Real.log 2)⁻¹ by positivity, show 0 ≤ B * J / (J - 1) by positivity]
        have h2 : B * (Real.log 2)⁻¹ ≤ V + B * (Real.log 2)⁻¹ + B + B * J / (J - 1) + 1 := by
          linarith [show 0 ≤ V by positivity, show 0 ≤ B * J / (J - 1) by positivity]
        rw [mul_add, mul_one]
        exact add_le_add h1 (mul_le_mul_of_nonneg_right h2 hlog)
  · change V + B * (J / (J - 1)) ≤ C
    dsimp only [C]
    rw [mul_div_assoc]
    linarith [show 0 ≤ B * (Real.log 2)⁻¹ by positivity, show 0 ≤ B by positivity]

private theorem weakDepth (hd : 2 ≤ d) (Ω : Domain d) (x : Point d) (hx : x ∈ Ω.interior) :
    0 < Metric.infDist x (boundary Ω) := by
  have : Nontrivial (Point d) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hNE := (DomainClassBasic.proof Ω Ω.interior Ω.normal hd (weakDomainClass Ω)).2.2.2.1
    (fun h => NormedSpace.unbounded_univ ℝ (Point d) (h ▸ Ω.bounded))
  exact (isClosed_frontier : IsClosed (boundary Ω)).notMem_iff_infDist_pos hNE |>.mp
    (fun hy => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr (weakDomainOpen Ω)) hy hx)

private theorem rawKernel (hd : 2 ≤ d) {t : ℝ} (ht : 0 < t) :
    (if d = 2 then 1 + Real.log (2 + t⁻¹) else 1 + t ^ (2 - (d : ℝ))) ≤
      5 + 4 * t ^ (3 / 2 - (d : ℝ)) := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  by_cases h : d = 2
  · subst d
    simp only [ite_true, Nat.cast_ofNat]
    have hlog : Real.log (2 + t⁻¹) ≤ (2 + t⁻¹) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) :=
      Real.log_le_rpow_div (by positivity) (by norm_num)
    rw [← Real.sqrt_eq_rpow] at hlog
    have hs : Real.sqrt (2 + t⁻¹) ≤ 2 + Real.sqrt t⁻¹ := by
      have hsq : (Real.sqrt (2 + t⁻¹)) ^ 2 ≤ (2 + Real.sqrt t⁻¹) ^ 2 := by
        nlinarith [Real.sq_sqrt (show 0 ≤ 2 + t⁻¹ by positivity),
          Real.sq_sqrt (inv_nonneg.mpr ht.le), Real.sqrt_nonneg t⁻¹]
      exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity) hsq
    have he : Real.sqrt t⁻¹ = t ^ (3 / 2 - 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_mul ht.le]
      congr 1
      ring
    rw [he] at hs
    linarith [Real.rpow_nonneg ht.le (3 / 2 - 2)]
  · simp only [h, ite_false]
    have hpow : t ^ (2 - (d : ℝ)) ≤ 1 + t ^ (3 / 2 - (d : ℝ)) := by
      by_cases ht1 : t ≤ 1
      · exact (Real.rpow_le_rpow_of_exponent_ge ht ht1 (show 3 / 2 - (d : ℝ) ≤ 2 - (d : ℝ) by linarith)).trans (by linarith)
      · have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
        have ht' := (Real.rpow_le_rpow_of_nonpos zero_lt_one (le_of_not_ge ht1)
          (show 2 - (d : ℝ) ≤ 0 by linarith))
        rw [Real.one_rpow] at ht'
        linarith [Real.rpow_nonneg ht.le (3 / 2 - (d : ℝ))]
    linarith [Real.rpow_nonneg ht.le (3 / 2 - (d : ℝ))]

private theorem boundaryTangentialBound (Ω : Domain d) (φ : Field d m)
    (g : Point d → Vec (NeumannIndex d m)) (y : Point d) (hy : y ∈ boundary Ω) :
    |rateLimitN Ω g φ y| ≤ (2 * (d : ℝ) * d * m) * ‖g y‖ * ‖gradVec φ y‖ := by
  have hn := (Ω.definingFunction.choose_spec.2.2 y hy).2.1
  let n := Ω.normal y
  let W := gradVec φ y
  have hn' (i : Fin d) : |n i| ≤ 1 := by
    simpa only [Real.norm_eq_abs, hn] using PiLp.norm_apply_le (Ω.normal y) i
  have hw (i : Fin d) (α : Fin m) : |W (i, α)| ≤ ‖W‖ := PiLp.norm_apply_le W (i, α)
  have hterm (i j : Fin d) (α : Fin m) :
      |(fderiv ℝ φ y (tangent n i j)) α| ≤ 2 * ‖W‖ := by
    rw [tangent, map_sub, map_smul, map_smul]
    change |n i * W (j, α) - n j * W (i, α)| ≤ _
    calc
      _ ≤ |n i * W (j, α)| + |n j * W (i, α)| := abs_sub _ _
      _ ≤ 1 * ‖W‖ + 1 * ‖W‖ := by
        simp only [abs_mul]
        exact add_le_add
          (mul_le_mul (hn' i) (hw j α) (abs_nonneg _) zero_le_one)
          (mul_le_mul (hn' j) (hw i α) (abs_nonneg _) zero_le_one)
      _ = _ := by ring
  have he : rateLimitN Ω g φ y = ∑ i, ∑ j, ∑ α, g y (i, j, α) *
      (fderiv ℝ φ y (tangent n i j)) α := by
    simp [rateLimitN, bdryTangentialArray, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fintype.sum_prod_type, vec, n, mul_comm]
  rw [he]
  calc
    _ ≤ ∑ i, ∑ j, ∑ α, |g y (i, j, α) * (fderiv ℝ φ y (tangent n i j)) α| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, ∑ α : Fin m, ‖g y‖ * (2 * ‖W‖) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        Finset.sum_le_sum fun α _ => ?_
      rw [abs_mul]
      exact mul_le_mul (PiLp.norm_apply_le (g y) (i, j, α)) (hterm i j α)
        (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, W]; ring

private theorem weakCompatibility {Ω : Domain d} [IsFiniteMeasure (surface Ω)]
    {H : Tensor d m} {u q : Field d m} {g : Point d → Vec (NeumannIndex d m)}
    (hq : MemLp q ⊤ (surface Ω)) (hu : WeakNeumann Ω H 0 (neumannBoundary Ω q g) u) :
    (∫ y, q y ∂surface Ω) = 0 := by
  let c := ∫ y, q y ∂surface Ω
  have hw := (hu.2.2.2.choose_spec.2 (fun _ => c)
    ⟨univ, isOpen_univ, subset_univ _, contDiff_const.contDiffOn⟩).2.2
  have he : (∫ y, inner ℝ (q y) c ∂surface Ω) = 0 := by
    simpa [weakFluxPairing, derivCoord, neumannBoundary] using hw.symm
  rw [show (fun y => inner ℝ (q y) c) = (fun y => inner ℝ c (q y)) from
    funext fun y => real_inner_comm _ _] at he
  rw [integral_inner (hq.integrable (by simp)), real_inner_self_eq_norm_sq] at he
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg c])

/-- The weak boundary pairing with the raw term measured from the fixed anchor. -/
private theorem weakDualBound (hpair : RateWeakLimitPairing.Stmt)
    (hd : 2 ≤ d) {Ω : Domain d} [IsFiniteMeasure (surface Ω)]
    {H : Tensor d m} {u q F φ : Field d m} {g : Point d → Vec (NeumannIndex d m)}
    (hg : MemLp g ⊤ (surface Ω)) (hq : MemLp q ⊤ (surface Ω))
    (hu : WeakNeumann Ω H 0 (neumannBoundary Ω q g) u)
    (hF : SmoothNear (closure Ω.interior) F)
    (hφ : BdryTestSolution Ω .conormal (adjoint (fun _ => H))
      (rateAdjointSource Ω .conormal F) φ)
    (x : Point d) (c : Value m) {C A S : ℝ}
    (hC : 0 < C) (hA : 0 < A) (_hS : 0 < S)
    (hgrad : ∀ y ∈ boundary Ω, ‖gradVec φ y‖ ≤ C * dist x y ^ (1 - (d : ℝ)))
    (hval : ∀ y ∈ boundary Ω, ‖φ y - c‖ ≤ A * (5 + 4 * dist x y ^ (3 / 2 - (d : ℝ))))
    (hI : Integrable (fun y => dist x y ^ (1 - (d : ℝ))) (surface Ω))
    (hI' : Integrable (fun y => dist x y ^ (3 / 2 - (d : ℝ))) (surface Ω))
    (hIbound : (∫ y, dist x y ^ (1 - (d : ℝ)) ∂surface Ω) ≤
      S * (1 + Real.log (2 + (Metric.infDist x (boundary Ω))⁻¹)))
    (hIbound' : (∫ y, dist x y ^ (3 / 2 - (d : ℝ)) ∂surface Ω) ≤ S) :
    (∫ y, inner ℝ (u y) (F y) ∂bulk Ω) ≤
      (lpNorm q ⊤ (surface Ω) * A * (5 * (surface Ω).real univ + 4 * S) +
        (2 * (d : ℝ) * d * m) * lpNorm g ⊤ (surface Ω) * C *
          (S * (1 + Real.log (2 + (Metric.infDist x (boundary Ω))⁻¹)))) := by
  obtain ⟨_, _, hqi, he⟩ := hpair Ω H F φ q u g hd hF hq hg hu hφ
  have hqI := hq.integrable (by simp)
  have hz := weakCompatibility hq hu
  have hconst : (∫ y, inner ℝ (q y) c ∂surface Ω) = 0 := by
    rw [show (fun y => inner ℝ (q y) c) = (fun y => inner ℝ c (q y)) from
      funext fun y => real_inner_comm _ _]
    rw [integral_inner hqI, hz, inner_zero_right]
  have hdiff : (∫ y, inner ℝ (q y) (φ y) ∂surface Ω) =
      ∫ y, inner ℝ (q y) (φ y - c) ∂surface Ω := by
    simp_rw [inner_sub_right]
    rw [integral_sub hqi (hqI.inner_const _), hconst, sub_zero]
  have hraw : |∫ y, inner ℝ (q y) (φ y - c) ∂surface Ω| ≤
      lpNorm q ⊤ (surface Ω) * A * (5 * (surface Ω).real univ + 4 * S) := by
    have hInt := ((integrable_const (5 : ℝ)).add (hI'.const_mul 4)).const_mul
      (lpNorm q ⊤ (surface Ω) * A)
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hInt ?_).trans ?_
    · filter_upwards [ae_le_lpNorm_exponent_top hq,
        ae_restrict_mem (isClosed_frontier : IsClosed (boundary Ω)).measurableSet] with y hy hy'
      rw [Real.norm_eq_abs]
      change |inner ℝ (q y) (φ y - c)| ≤ lpNorm q ⊤ (surface Ω) * A *
        (5 + 4 * dist x y ^ (3 / 2 - (d : ℝ)))
      exact (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul hy (hval y hy') (norm_nonneg _) lpNorm_nonneg).trans_eq (by ring))
    · change (∫ y, (lpNorm q ⊤ (surface Ω) * A) *
          (5 + 4 * dist x y ^ (3 / 2 - (d : ℝ))) ∂surface Ω) ≤ _
      rw [integral_const_mul, integral_add (integrable_const _) (hI'.const_mul 4),
        integral_const, integral_const_mul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg lpNorm_nonneg hA.le)
  have htang : |∫ y, rateLimitN Ω g φ y ∂surface Ω| ≤
      (2 * (d : ℝ) * d * m) * lpNorm g ⊤ (surface Ω) * C *
        (S * (1 + Real.log (2 + (Metric.infDist x (boundary Ω))⁻¹))) := by
    have hg0 : 0 ≤ lpNorm g ⊤ (surface Ω) := lpNorm_nonneg
    have hInt := hI.const_mul ((2 * (d : ℝ) * d * m) * lpNorm g ⊤ (surface Ω) * C)
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hInt ?_).trans ?_
    · filter_upwards [ae_le_lpNorm_exponent_top hg,
        ae_restrict_mem (isClosed_frontier : IsClosed (boundary Ω)).measurableSet] with y hy hy'
      rw [Real.norm_eq_abs]
      exact (boundaryTangentialBound Ω φ g y hy').trans
        ((mul_le_mul (mul_le_mul_of_nonneg_left hy (by positivity)) (hgrad y hy')
          (norm_nonneg _) (by positivity)).trans_eq (by ring))
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hIbound (by positivity)
  rw [he, hdiff]
  linarith [le_abs_self (∫ y, inner ℝ (q y) (φ y - c) ∂surface Ω),
    neg_le_abs (∫ y, rateLimitN Ω g φ y ∂surface Ω)]

/-- Smooth interior representative and the weak logarithmic estimate,
using the scalar-source bound and a single anchor for the raw conormal. -/
public theorem LipWeakNeumannLog.of_inputs (hdipole : LipSmoothDipole.Stmt)
    (hoff : LipOffRepresentative.Stmt) (hpatch : WeakPatchSmooth.Stmt)
    (hanchor : LipScalarDecayToAnchor.Stmt) (hpair : RateWeakLimitPairing.Stmt) :
    LipWeakNeumannLog.Stmt := by
  intro d m Ω ell H hd hH
  obtain ⟨Cs, hCs, hsolve⟩ := smoothScalarAdjoint
    (LipScalarOffGradient.of_inputs hdipole hoff) hpatch hd Ω H ell hH
  obtain ⟨ρ, K, Ca, hρ, hK, hCa, hanchors⟩ := hanchor Ω hd
  obtain ⟨S, hS, hsurface⟩ := surfacePower hd Ω
  obtain ⟨B, _, hB⟩ := scalarDualMollifier (E := Value m) hd
  obtain ⟨Csurf, _, hsurf⟩ := RatePatchGeometry.surface_ball_bound Ω hd
  let _ := RatePatchGeometry.surface_finite Ω (C := Csurf) hsurf
  let Q := Ca * Cs * (5 * (surface Ω).real univ + 4 * S)
  let G := (2 * (d : ℝ) * d * m) * Cs * S
  refine ⟨Q + G + 1, by dsimp [Q, G]; positivity, ?_⟩
  intro g q u hg hq hu
  obtain ⟨D, hD, heq⟩ := hu.2.2.2
  obtain ⟨W, hWrow⟩ := weakFluxStack D
  have hW := (MainWeakGradientBridge.proof Ω u W).2 (hWrow ▸ hD)
  have hEq (φ : Field d m) (hφ : SmoothNear (closure Ω.interior) φ) :
      Integrable (gradientPair (fun _ => H) W (gradVec φ)) (bulk Ω) ∧
      (∫ x, gradientPair (fun _ => H) W (gradVec φ) x ∂bulk Ω) =
        neumannBoundary Ω q g φ := by
    have h := (heq φ hφ).2
    have ht : weakFluxPairing H D φ = gradientPair (fun _ => H) W (gradVec φ) :=
      funext fun x => by rw [← hWrow]; exact weakPairStack H W φ x
    rw [ht] at h
    simpa using h
  obtain ⟨v, hv, hva⟩ := glueInterior (weakLocalSmooth hpatch hd hH hW hEq)
  refine ⟨v, hv, hva, ?_⟩
  intro x hx
  dsimp only
  let δ := Metric.infDist x (boundary Ω)
  have hδ := weakDepth hd Ω x hx
  let L := 1 + Real.log (2 + δ⁻¹)
  have hL : 1 ≤ L := by
    dsimp [L]
    linarith [Real.log_nonneg (show 1 ≤ 2 + δ⁻¹ by linarith [inv_nonneg.mpr hδ.le])]
  let T := (Q + G + 1) * (lpNorm g ⊤ (surface Ω) + lpNorm q ⊤ (surface Ω)) * L
  change ‖v x‖ ≤ T
  have hg0 : 0 ≤ lpNorm g ⊤ (surface Ω) := lpNorm_nonneg
  have hq0 : 0 ≤ lpNorm q ⊤ (surface Ω) := lpNorm_nonneg
  have hT : 0 ≤ T := by dsimp [T, Q, G]; positivity
  by_contra! hbad
  obtain ⟨e, hen, hei⟩ := scalarDualDirection (v := v x) (by
    intro h
    rw [h, norm_zero] at hbad
    linarith)
  let s := (T + ‖v x‖) / 2
  have hTs : T < s := by dsimp [s]; linarith
  have hxs : s < inner ℝ e (v x) := by rw [hei]; dsimp [s]; linarith
  have hcv : ContinuousAt (fun y => inner ℝ e (v y)) x :=
    continuousAt_const.inner ((weakSmoothCont hv).continuousAt ((weakDomainOpen Ω).mem_nhds hx))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hcv (lt_mem_nhds hxs))
  obtain ⟨t, ht, htball⟩ := Metric.mem_nhds_iff.mp ((weakDomainOpen Ω).mem_nhds hx)
  have hKpos : 0 < K := by linarith
  obtain ⟨a, ha, hamin⟩ := exists_between (lt_min (lt_min hρ (show 0 < δ / K by positivity))
    (lt_min hr ht))
  have haρ : a ≤ ρ := (lt_min_iff.mp (lt_min_iff.mp hamin).1).1.le
  have haδ : K * a < δ := by
    have hh := (lt_div_iff₀ hKpos).mp (lt_min_iff.mp (lt_min_iff.mp hamin).1).2
    linarith
  have har : a ≤ r := (lt_min_iff.mp (lt_min_iff.mp hamin).2).1.le
  have hat : a ≤ t := (lt_min_iff.mp (lt_min_iff.mp hamin).2).2.le
  have hasub : Metric.ball x a ⊆ Ω.interior := (Metric.ball_subset_ball hat).trans htball
  let η := (scalarDualBump x ha).normed volume
  let F : Field d m := fun y => η y • e
  obtain ⟨hF, hFsup, hF2, _, hF1, _⟩ := hB Ω x a ha e hen hasub
  change normLp 1 (bulk Ω) F = 1 at hF1
  have hFs : EqOn F 0 (Ω.interior \ Metric.ball x a) := by
    intro y hy
    exact image_eq_zero_of_notMem_tsupport (fun hs => hy.2 (hFsup hs))
  obtain ⟨φ, hφ, hgrad⟩ := hsolve x a F hx ha hF hF2 hFs
  have hgrad' (y : Point d) (hy : y ∈ closure Ω.interior) (hr : 4 * a ≤ dist x y) :
      ‖gradVec φ y‖ ≤ Cs * dist x y ^ (1 - (d : ℝ)) := by
    simpa only [hF1, mul_one] using hgrad y hy hr
  obtain ⟨z, _, _, hanchor'⟩ := hanchors x (subset_closure hx)
  have hval := hanchor' a Cs φ ha haρ hCs.le (by
    obtain ⟨O, hO, hsub, h⟩ := hφ.1
    exact ⟨O, hO, sdiff_subset.trans hsub, h⟩) hgrad'
  have hdface (y : Point d) (hy : y ∈ boundary Ω) : K * a ≤ dist x y :=
    haδ.le.trans (Metric.infDist_le_dist_of_mem hy)
  have hgs (y : Point d) (hy : y ∈ boundary Ω) :
      ‖gradVec φ y‖ ≤ Cs * dist x y ^ (1 - (d : ℝ)) :=
    hgrad' y (frontier_subset_closure hy) ((mul_le_mul_of_nonneg_right hK ha.le).trans (hdface y hy))
  have hvs (y : Point d) (hy : y ∈ boundary Ω) :
      ‖φ y - φ z‖ ≤ (Ca * Cs) * (5 + 4 * dist x y ^ (3 / 2 - (d : ℝ))) :=
    (hval y (frontier_subset_closure hy) (hdface y hy)).trans
      (mul_le_mul_of_nonneg_left (rawKernel hd (hδ.trans_le (Metric.infDist_le_dist_of_mem hy)))
        (by positivity))
  obtain ⟨hI, hIbound, hI', hIbound'⟩ := hsurface x hx
  have hbound := weakDualBound hpair hd hg hq hu
    ⟨univ, isOpen_univ, subset_univ _, hF.contDiffOn⟩ hφ
    x (φ z) hCs (mul_pos hCa hCs) hS hgs hvs hI hI' hIbound hIbound'
  have hupper : (∫ y, inner ℝ (u y) (F y) ∂bulk Ω) ≤ T := by
    refine hbound.trans ?_
    change _ ≤ (Q + G + 1) * (lpNorm g ⊤ (surface Ω) + lpNorm q ⊤ (surface Ω)) * L
    have hQ : 0 ≤ Q := by dsimp [Q]; positivity
    have hG : 0 ≤ G := by dsimp [G]; positivity
    calc
      _ = Q * lpNorm q ⊤ (surface Ω) + G * lpNorm g ⊤ (surface Ω) * L := by
        dsimp [Q, G, L, δ]
        ring
      _ ≤ Q * lpNorm q ⊤ (surface Ω) * L + G * lpNorm g ⊤ (surface Ω) * L :=
        add_le_add_left (le_mul_of_one_le_right (mul_nonneg hQ hq0) hL) _
      _ ≤ _ := by
        rw [← add_mul]
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        nlinarith [mul_nonneg hQ hg0, mul_nonneg hG hq0]
  have hηI : Integrable η (bulk Ω) := (scalarDualBump x ha).integrable_normed.integrableOn
  have hlow : s ≤ ∫ y, inner ℝ (u y) (F y) ∂bulk Ω := by
    obtain ⟨hi, _, _, _⟩ := hpair Ω H F φ q u g hd
      ⟨univ, isOpen_univ, subset_univ _, hF.contDiffOn⟩ hq hg hu hφ
    calc
      s = ∫ y, s * η y ∂bulk Ω := by
        rw [integral_const_mul, scalarDualBump_mass x ha hasub, mul_one]
      _ ≤ _ := by
        apply integral_mono_ae (hηI.const_mul _) hi
        filter_upwards [hva] with y hy
        by_cases hy' : y ∈ Metric.ball x a
        · have hh := hball (Metric.ball_subset_ball har hy')
          change s < inner ℝ e (v y) at hh
          change s * η y ≤ inner ℝ (u y) (η y • e)
          rw [← hy, real_inner_smul_right, mul_comm s]
          have hh' : s ≤ inner ℝ (v y) e := hh.le.trans_eq (real_inner_comm _ _)
          exact mul_le_mul_of_nonneg_left hh' ((scalarDualBump x ha).nonneg_normed y)
        · have hz0 : η y = 0 := image_eq_zero_of_notMem_tsupport
            (fun hs => hy' (scalarDualBump_support x ha hs))
          change s * η y ≤ inner ℝ (u y) (η y • e)
          simp [hz0]
  exact (not_le_of_gt hTs) (hlow.trans hupper)

end BoundaryLayers
