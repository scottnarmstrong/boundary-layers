/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lip.Bridge
public import BoundaryLayers.Statements.Lip.Dual
public import BoundaryLayers.Statements.Found.WeakRegularity
public import BoundaryLayers.Statements.Rate.Problems
import BoundaryLayers.Proofs.Cell.CellColumns.CellColumns
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The smooth adjoint dipole for PROOF §§3.3 and 6.3.
SZ16 L110–126, L2091–2113 and L3471–3480 give the conormal and operator
conventions. SZ17 L147–175 and L505–509 give the coefficient conventions. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem continuousOn_gradVec {U : Set (Point d)} {u : Field d m}
    (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U) : ContinuousOn (gradVec u) U := by
  have hg : ContDiffOn ℝ ∞ (gradVec u) U := by
    apply contDiffOn_euclidean.2
    rintro ⟨i, α⟩
    exact contDiffOn_euclidean.1
      ((hu.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const) α
  exact hg.continuousOn

/-- Smooth the given representative on one patch containing the entire closure. -/
private theorem smooth_dipole (smooth : WeakPatchSmooth.Stmt) (Ω : Domain d)
    (hd : 2 ≤ d) (hclass : InDomainClass Ω Ω.interior Ω.normal)
    {p : Point d} (hp : p ∈ closure Ω.interior) {ell : ℝ}
    {B : Coeff d m} (he : Elliptic ell B) (hB : SmoothCoeffNear (closure Ω.interior) B)
    {H W : FluxField d m} {u : Field d m} (hH : ContDiff ℝ ∞ H)
    (hu : LocalEnergyRepresentative .conormal Ω.interior u W)
    (hW : EnergyEquation .conormal Ω.interior B (volumeLoad Ω.interior 0 H) W) :
    ∃ v : Field d m, SmoothNear (closure Ω.interior) v ∧
      v =ᵐ[bulk Ω] u ∧ gradVec v =ᵐ[bulk Ω] W ∧
      EqOn (ellipticOp B v) (fun x => -fluxDiv H x) Ω.interior ∧
      HasBoundaryCondition .conormal (boundary Ω) Ω.normal B v (normalFlux Ω.normal H) := by
  obtain ⟨R, hR, hcover⟩ := Ω.bounded.closure.subset_ball_lt 0 p
  have hlarge : closure Ω.interior ⊆ Metric.ball p (2 * R) :=
    hcover.trans (Metric.ball_subset_ball (by linarith))
  have hfull : Ω.interior ∩ Metric.ball p (2 * R) = Ω.interior :=
    inter_eq_left.mpr (subset_closure.trans hlarge)
  have hpos : 0 < 2 * R := by positivity
  have hpatch : PatchWeakEquation .conormal Ω.interior p (2 * R) B 0 H u W := by
    unfold PatchWeakEquation
    rw [hfull]
    refine ⟨by simpa only [hfull] using (hu p (2 * R) hpos).1, by simp, ?_⟩
    intro φ hφ _
    obtain ⟨hint, heq⟩ := hW.2 φ hφ
    refine ⟨hint, by simp, ?_, heq⟩
    have hg := continuousOn_gradVec isOpen_univ hφ.1.contDiffOn
    exact ((hH.continuous.continuousOn.inner (hg.mono (subset_univ _))).integrableOn_compact
      Ω.bounded.isCompact_closure).mono_set subset_closure
  have hpatchB : SmoothCoeffNear (closure Ω.interior ∩ Metric.ball p (2 * R)) B := by
    rw [inter_eq_left.mpr hlarge]
    exact hB
  obtain ⟨v, hv, hva, hvg, hop, hbc⟩ := smooth Ω Ω.interior Ω.normal .conormal p (2 * R)
    ell B 0 u H W hd hclass hp hpos he hpatchB
    ⟨univ, isOpen_univ, subset_univ _, contDiff_const.contDiffOn⟩
    ⟨univ, isOpen_univ, subset_univ _, hH.contDiffOn⟩ hpatch
  rw [mul_div_cancel_left₀ R (by norm_num : (2 : ℝ) ≠ 0)] at hv hva hvg hop hbc
  have hsmall : Ω.interior ∩ Metric.ball p R = Ω.interior :=
    inter_eq_left.mpr (subset_closure.trans hcover)
  have hface : frontier Ω.interior ∩ Metric.ball p R = boundary Ω :=
    inter_eq_left.mpr (frontier_subset_closure.trans hcover)
  rw [SmoothPatch, inter_eq_left.mpr hcover] at hv
  rw [hsmall] at hva hvg hop
  rw [hface] at hbc
  exact ⟨v, hv, hva, hvg, by simpa only [Pi.zero_apply, zero_sub] using hop, hbc⟩

private theorem eqOn_exterior {F : Type*} [TopologicalSpace F] [T2Space F]
    {D S : Set (Point d)} (hD : IsOpen D) (hS : IsClosed S) {v u : Point d → F}
    (hv : ContinuousOn v (closure D \ S)) (hu : ContinuousOn u (closure D \ S))
    (he : v =ᵐ[volume.restrict (D \ S)] u) : EqOn v u (closure D \ S) := by
  have hsub : D \ S ⊆ closure D \ S := sdiff_subset_sdiff_left subset_closure
  have hclosure : closure D \ S ⊆ closure (D \ S) := by
    intro x hx
    rw [mem_closure_iff]
    intro U hU hxU
    obtain ⟨y, hyU, hyD⟩ := mem_closure_iff.mp hx.1
      (U ∩ Sᶜ) (hU.inter hS.isOpen_compl) ⟨hxU, hx.2⟩
    exact ⟨y, hyU.1, hyD, hyU.2⟩
  have hEq := Measure.eqOn_open_of_ae_eq he (hD.sdiff hS) (hv.mono hsub) (hu.mono hsub)
  exact hEq.of_subset_closure hv hu hsub hclosure

/-- Subtract the volume mean and retain the gradient, the equation and the conormal. -/
private theorem normalize_dipole (Ω : Domain d) (hΩ : IsOpen Ω.interior)
    {B : Coeff d m} {v F : Field d m} (hv : SmoothNear (closure Ω.interior) v)
    (hop : EqOn (ellipticOp B v) F Ω.interior)
    (hbc : HasBoundaryCondition .conormal (boundary Ω) Ω.normal B v 0) :
    ClassicalNeumann Ω B F 0 (fun x => v x - volumeMean Ω.interior v) ∧
      gradVec (fun x => v x - volumeMean Ω.interior v) = gradVec v := by
  obtain ⟨U, hU, hsub, hvU⟩ := hv
  let b := volumeMean Ω.interior v
  let ψ : Field d m := fun x => v x - b
  have hfd (x : Point d) : fderiv ℝ ψ x = fderiv ℝ v x := fderiv_sub_const b
  have hflux (i : Fin d) : flux B ψ i = flux B v i := by
    funext x
    simp only [flux, derivCoord, hfd]
  have hgrad : gradVec ψ = gradVec v := by
    funext x
    simp only [gradVec, derivCoord, hfd]
  have hi : Integrable v (bulk Ω) :=
    ((hvU.continuousOn.mono hsub).integrableOn_compact
      Ω.bounded.isCompact_closure).mono_set subset_closure
  let : IsFiniteMeasure (bulk Ω) := isFiniteMeasure_restrict.mpr Ω.bounded.measure_lt_top.ne
  change ClassicalNeumann Ω B F 0 ψ ∧ gradVec ψ = gradVec v
  refine ⟨⟨⟨U, hU, hsub, hvU.sub contDiffOn_const⟩, ?_, ?_,
    hi.sub (integrable_const b), ?_⟩, hgrad⟩
  · intro x hx
    simpa only [ellipticOp, hflux] using hop hx
  · intro x hx
    simpa only [conormal, hflux] using hbc x hx
  · change (∫ x, (v x - b) ∂bulk Ω) = 0
    have hvol : (volume Ω.interior).toReal ≠ 0 :=
      (ENNReal.toReal_pos (hΩ.measure_pos volume Ω.nonempty).ne'
        Ω.bounded.measure_lt_top.ne).ne'
    have hreal : (bulk Ω).real univ = (volume Ω.interior).toReal := by
      rw [bulk, measureReal_restrict_apply_univ, Measure.real]
    rw [integral_sub hi (integrable_const b), integral_const, hreal]
    simp only [b, volumeMean, smul_smul, mul_inv_cancel₀ hvol, one_smul]
    exact sub_self _

private theorem fluxDiv_neg_pointwise (G : FluxField d m) (x : Point d) :
    fluxDiv (-G) x = -fluxDiv G x := by
  have hrow (i : Fin d) : fluxRow (-G) i = -fluxRow G i := by
    funext y
    ext α
    simp [fluxRow, vec]
  simp [fluxDiv, derivCoord, hrow, fderiv_neg]

/-- Use the same energy representative for the signed classical problem and its far estimates. -/
public theorem LipSmoothDipole.of_inputs (dipole : LipDipoleValue.Stmt)
    (smooth : WeakPatchSmooth.Stmt) (finite : RateCoefficientFinite.Stmt) :
    LipSmoothDipole.Stmt := by
  intro d m Ω ell A hd he hA
  have hclass : InDomainClass Ω Ω.interior Ω.normal := by
    left
    exact ⟨1, le_rfl, 0, by simp [dilatedDomain], fun x _ => by simp⟩
  have hΩ := (DomainClassBasic.proof Ω Ω.interior Ω.normal hd hclass).1
  obtain ⟨M, hM, hAM⟩ := finite A (2 * d + 6) hA
  obtain ⟨ρ, K, C, hρ, hK, hC, hDip⟩ := dipole Ω hd m ell M he.1 hM.le
  refine ⟨ρ, K, C, hρ, hK, hC, ?_⟩
  intro p a ε G positive hp ha haρ hε hG hball hsupport
  let B := adjoint (oscillating A ε)
  have heB : Elliptic ell B :=
    (CellAdjointCoefficients.proof d m ell (oscillating A ε)).1
      ⟨he.1, fun x ξ => he.2 (ε⁻¹ • x) ξ⟩
  have hscale : ContDiff ℝ ∞ (fun x : Point d => ε⁻¹ • x) :=
    contDiff_id.const_smul ε⁻¹
  have hsB : SmoothCoeffNear (closure Ω.interior) B := by
    intro i j α β
    exact ⟨univ, isOpen_univ, subset_univ _, ((hA.2 j i β α).comp hscale).contDiffOn⟩
  have solve (H : FluxField d m) (hH : ContDiff ℝ ∞ H)
      (hHb : tsupport H ⊆ Metric.ball p a) (hHs : tsupport H ⊆ Ω.interior) :
      ∃ (ψ : Field d m) (c : Value m),
        ClassicalNeumann Ω B (fun x => -fluxDiv H x) 0 ψ ∧
        ∀ y ∈ closure Ω.interior, K * a ≤ dist p y →
          ‖ψ y - c‖ ≤ C * (dist p y) ^ (1 - (d : ℝ)) * normLp 1 (bulk Ω) H ∧
          ‖gradVec ψ y‖ ≤ C * (dist p y) ^ (-(d : ℝ)) * normLp 1 (bulk Ω) H := by
    have hHc : HasCompactSupport H :=
      (isCompact_closedBall p a).of_isClosed_subset isClosed_closure
        (hHb.trans Metric.ball_subset_closedBall)
    have hz : EqOn H 0 (Ω.interior \ Metric.ball p a) :=
      fun _ hx => image_eq_zero_of_notMem_tsupport fun ht => hx.2 (hHb ht)
    obtain ⟨u, W, c, ⟨hu, hW, hus, hug⟩, _, _, hfar⟩ := hDip A he hA hAM Ω.interior
      Ω.normal hclass (Or.inl rfl) p a ε H hp ha (fun _ => haρ) hε
      (hH.continuous.memLp_of_hasCompactSupport hHc) hz
    obtain ⟨v, hvs, hva, hvg, hop, hbc⟩ :=
      smooth_dipole smooth Ω hd hclass hp heB hsB hH hu hW
    have hcon : HasBoundaryCondition .conormal (boundary Ω) Ω.normal B v 0 := by
      intro x hx
      have hxout : x ∉ Ω.interior := by
        intro hxD
        exact hx.2 (by simpa only [hΩ.interior_eq] using hxD)
      have hHx : H x = 0 := image_eq_zero_of_notMem_tsupport fun ht => hxout (hHs ht)
      have hzero (i : Fin d) : fluxRow H i x = 0 := by
        ext α
        simp [fluxRow, hHx, vec]
      exact (hbc x hx).trans (by simp [normalFlux, hzero])
    obtain ⟨hψ, hψg⟩ := normalize_dipole Ω hΩ hvs hop hcon
    have hout : Ω.interior \ Metric.closedBall p a ⊆ Ω.interior := sdiff_subset
    obtain ⟨U, hU, hUset, huU⟩ := hus
    obtain ⟨V, hV, hVset, hvV⟩ := hvs
    have hVout := (sdiff_subset : closure Ω.interior \ Metric.closedBall p a ⊆
      closure Ω.interior).trans hVset
    have hval := eqOn_exterior hΩ (S := Metric.closedBall p a) Metric.isClosed_closedBall
      (hvV.continuousOn.mono hVout) (huU.continuousOn.mono hUset)
      (ae_restrict_of_ae_restrict_of_subset hout hva)
    have hvgOutside : gradVec v =ᵐ[volume.restrict (Ω.interior \ Metric.closedBall p a)] W :=
      ae_restrict_of_ae_restrict_of_subset hout hvg
    have hgrad := eqOn_exterior hΩ (S := Metric.closedBall p a) Metric.isClosed_closedBall
      ((continuousOn_gradVec hV hvV).mono hVout) ((continuousOn_gradVec hU huU).mono hUset)
      (hvgOutside.trans hug.symm)
    refine ⟨_, c - volumeMean Ω.interior v, hψ, ?_⟩
    intro y hy hdist
    have hyout : y ∈ closure Ω.interior \ Metric.closedBall p a :=
      ⟨hy, fun hb => by
        have hle := Metric.mem_closedBall'.mp hb
        have h4 := mul_le_mul_of_nonneg_right hK ha.le
        linarith⟩
    constructor
    · rw [sub_sub_sub_cancel_right, hval hyout]
      exact (hfar y hy hdist).1
    · rw [hψg, hgrad hyout]
      exact (hfar y hy hdist).2
  have hGc : HasCompactSupport G :=
    (isCompact_closedBall p a).of_isClosed_subset isClosed_closure
      (hball.trans Metric.ball_subset_closedBall)
  let : IsFiniteMeasure (bulk Ω) := isFiniteMeasure_restrict.mpr Ω.bounded.measure_lt_top.ne
  refine ⟨hG.continuous.memLp_of_hasCompactSupport hGc, ?_⟩
  cases positive with
  | false => exact solve G hG hball hsupport
  | true =>
    obtain ⟨ψ, c, hψ, hb⟩ := solve (-G) hG.neg
      (by simpa only [tsupport_neg] using hball) (by simpa only [tsupport_neg] using hsupport)
    have hsign : (fun x => -fluxDiv (-G) x) = fluxDiv G := by
      funext x
      rw [fluxDiv_neg_pointwise, neg_neg]
    rw [hsign] at hψ
    exact ⟨ψ, c, hψ, by simpa only [normLp, lpNorm_neg] using hb⟩

end BoundaryLayers
