/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lip.Comparison
import BoundaryLayers.Proofs.Lip.Comparison.Cutoff
import BoundaryLayers.Proofs.Lip.Comparison.Dilation
public import BoundaryLayers.Statements.Lip.Rate
public import BoundaryLayers.Statements.Found.Solvability
import BoundaryLayers.Statements.Cell.Potentials
import BoundaryLayers.Defs.Cell.Torus
import BoundaryLayers.Proofs.Cell.CellColumns.CellColumns
import BoundaryLayers.Proofs.Cell.FirstFlux.Main
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import BoundaryLayers.Proofs.Found.SmoothAndCompactEnergyDensity.Main
import BoundaryLayers.Proofs.Found.EnergyRepresentativesAndTesting.Main
import BoundaryLayers.Proofs.Found.LocalizedScalarAndFluxLoads.Main
import BoundaryLayers.Proofs.Found.EnergyCutoffAndQuotientBounds.Main
import BoundaryLayers.Proofs.Lip.Cutoff.Coefficient
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! One-step comparison, PROOF §2.2 and SLN L8650–8675. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal NNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem oscillating_dilation (A : Coeff d m) {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) :
    (oscillating A ε ∘ fun x => s • x) = oscillating A (ε / s) := by
  funext x
  unfold oscillating
  rw [Function.comp_apply, smul_smul]
  congr 2
  field_simp

open LipComparison

private theorem near_gradVec_on {D : Set (Point d)} {v : Field d m}
    (hv : SmoothNear (closure D) v) : ContDiffOn ℝ ∞ (gradVec v) D := by
  obtain ⟨U, hU, hDU, hv⟩ := hv
  apply ContDiffOn.mono _ (subset_closure.trans hDU)
  refine contDiffOn_euclidean.mpr fun i => ?_
  exact contDiffOn_euclidean.mp
    ((hv.fderiv_of_isOpen hU (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))).clm_apply contDiffOn_const) i.2

private theorem compact_test_restrict {D U : Set (Point d)} (hD : IsOpen D)
    (hU : IsOpen U) (hUD : U ⊆ D) {F : Field d m}
    (hF : EnergyTest .dirichlet U F) :
    (∫ x in D, F x) = (∫ x in U, F x) ∧
    normLp 2 (volume.restrict D) F = normLp 2 (volume.restrict U) F := by
  have hzero : ∀ x ∉ U, F x = 0 := fun x hx =>
    Function.notMem_support.mp (fun hf => hx (hF.2.2 rfl (subset_closure hf)))
  have he : U.indicator F = F := funext fun x => by
    by_cases hx : x ∈ U
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, hzero x hx]
  refine ⟨setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet hUD
    (fun x hx => hzero x hx.2), ?_⟩
  rw [normLp, normLp, ← toReal_eLpNorm, ← toReal_eLpNorm, ← he,
    eLpNorm_indicator_eq_eLpNorm_restrict hU.measurableSet,
    Measure.restrict_restrict hU.measurableSet, inter_eq_left.mpr hUD, he]

/-- The duality estimate for prepared cutoff data at radius two. The constant is
selected before the periodic coefficient and cell columns. -/
private theorem estimate_local_comparison
    (hRate : LipLocalizedRate.Stmt) (hDefect : CellFluxDefectBounds.Stmt)
    (hPotential : CellFluxPotential.Stmt) (hTest : EnergyTestVolume.Stmt)
    (Ω : Domain d) (hd : 2 ≤ d) (ell M : ℝ) (hell : 0 < ell) (hM : 0 ≤ M) :
    ∃ K > 0, ∀ (A : Coeff d m) (H : Tensor d m) (χ χstar : Corrector d m),
      Elliptic ell A → SmoothCoefficients A → CoefficientBound (2 * d + 6) M A →
      HasCells A χ χstar H →
      ∀ (D : Set (Point d)) (n : Point d → Point d) (bc : BoundaryCondition) (p : Point d),
      InDomainClass Ω D n → IsOpen D → p ∈ closure D → (bc = .dirichlet → p ∈ frontier D) →
      ∀ ε, 0 < ε → ε ≤ 1 →
      let Aε := oscillating A ε
      let H₀ : Coeff d m := fun _ => H
      ∀ Mε M₀, SmoothCoeffNear (closure D) Aε → ScaledCoeffBound 0 1 D Mε Aε →
      SmoothCoeffNear (closure D) H₀ → ScaledCoeffBound 0 1 D M₀ H₀ →
      ∀ (P u v : Field d m) (X W V : FluxField d m) (B : ℝ), 0 ≤ B →
      SmoothNear (closure D) P → EqOn P 0 (D \ Metric.ball p 1) →
      (bc = .conormal → (∫ x in D, P x) = 0) →
      Integrable P (volume.restrict D) → LpBound 2 (volume.restrict D) P B →
      MemLp (actOnGradient Aε X) 2 (volume.restrict D) →
      MemLp (actOnGradient H₀ X) 2 (volume.restrict D) →
      LpBound 2 (volume.restrict D) X B →
      (∀ i, ContDiffOn ℝ ∞ (fluxRow X i) D ∧
        HasCompactSupport (D.indicator (fluxRow X i)) ∧ LpBound 2 (volume.restrict D) (fluxRow X i) B) →
      (∀ j i, LpBound 2 (volume.restrict D) (derivCoord j (fluxRow X i)) B) →
      EnergyEquation bc D Aε (volumeLoad D P (actOnGradient Aε X)) W →
      EnergyEquation bc D H₀ (volumeLoad D P (actOnGradient H₀ X)) V →
      LocalEnergyRepresentative bc D u W → LocalEnergyRepresentative bc D v V →
      ∀ F : Field d m, EnergyTest .dirichlet (lipCap D p (1 / 2)) F →
      (bc = .conormal → (∫ x in lipCap D p (1 / 2), F x) = 0) →
      |∫ x in lipCap D p (1 / 2), inner ℝ (u x - v x) (F x)| ≤
        K * Real.sqrt ε * B * normLp 2 (volume.restrict (lipCap D p (1 / 2))) F := by
  obtain ⟨κ, C, hκ, _, hC, hRate⟩ := hRate Ω hd m ell M hell hM
  obtain ⟨Cdef, hCdef, hDefect⟩ := hDefect d m (d + 3) ell M hell hM
  obtain ⟨Cpot, hCpot, hPotential⟩ := hPotential d m
  let BΦ := Cpot 0 * Cdef
  have hBΦ : 0 ≤ BΦ := (mul_pos (hCpot 0) hCdef).le
  refine ⟨(2 + 2 * (d * m : ℕ) * (d : ℝ) ^ 2 * BΦ) * C, by positivity, ?_⟩
  intro A H χ χstar hA hAs hAb hCells D n bc p hclass hD hp hpD ε hε hε₁ Aε H₀
    Mε M₀ hAε hAεb hH₀ hH₀b P u v X W V B hB hPs hP0 hPc hPint hPB hAX hHX hXB
    hrow hrow' hu hv huR hvR F hF hFc
  obtain ⟨hadjE, hadjS, hadjB⟩ := CellAdjointCoefficients.proof d m ell A
  have hχstar := hCells.2.1
  let Hstar := effective (adjoint A) χstar
  have hAdj : (fun _ : Point d => Hstar) = adjoint H₀ := hCells.2.2.2.2.2.2.2.1
  obtain ⟨Φ, hΦ, hΦB⟩ := hPotential (adjoint A) χstar (hadjS hAs) hχstar
  have hΦnorm (j i k : Fin d) (β : Fin m) (x : Point d) : ‖Φ j i k β x‖ ≤ BΦ := by
    have hjet := hΦB 0 Cdef (by
      simp only [zero_add]
      exact hDefect (adjoint A) χstar (hadjE hA) (hadjS hAs)
        (by simpa only [show d + 3 + d + 3 = 2 * d + 6 by omega] using hadjB _ _ hAb) hχstar) j i k β
    simpa only [cellDerivs, BΦ] using hjet [] (by simp) x
  obtain ⟨ζ, hζ, hζ0, hζB, hr⟩ := hRate (adjoint A) (hadjE hA) (hadjS hAs)
    (hadjB _ _ hAb) χstar Hstar hχstar rfl D n hclass ε hε hε₁
  let U := lipCap D p (1 / 2)
  have hF0 : EqOn F 0 (D \ Metric.ball p 1) := fun x hx =>
    Function.notMem_support.mp (fun hf => hx.2 (Metric.ball_subset_ball (by norm_num)
      (hF.2.2 rfl (subset_closure hf)).2))
  have hFS : SmoothNear (closure D) F := ⟨univ, isOpen_univ, subset_univ _, hF.1.contDiffOn⟩
  obtain ⟨hIntF, hNormF⟩ := compact_test_restrict hD (hD.inter Metric.isOpen_ball)
    (U := U) inter_subset_left hF
  have hFcD (hb : bc = .conormal) : (∫ x in D, F x) = 0 := hIntF.trans (hFc hb)
  obtain ⟨ψ, ψ₀, hψ, hψ₀, _, _, hV, _, hR, hZder, c, hc, hValue⟩ :=
    hr bc p F hp hpD hFS hF0 hFcD
  let R := fun x => actOnGradient (adjoint Aε) (gradVec ψ) x -
    actOnGradient (adjoint H₀) (gradVec ψ₀) x -
      lipCellFlux (adjoint A) Hstar χstar ε ζ (gradVec ψ₀) x
  rw [hAdj] at hψ₀ hR
  have hpair := comparison_pairing hTest hd hclass hp hpD hAε hAεb hH₀ hH₀b hPs hP0 hPc
    hFS hF0 hFcD hAX hHX hu hv huR hvR hψ hψ₀
  have hζS : ContDiffOn ℝ ∞ ζ D := by
    obtain ⟨O, _, hDO, hζO⟩ := hζ
    exact hζO.mono (subset_closure.trans hDO)
  have hc' : c = 0 ∨ (∫ x in D, P x) = 0 := by
    cases bc with
    | dirichlet => exact Or.inl (hc rfl)
    | conormal => exact Or.inr (hPc rfl)
  have hest := cutoff_dual_estimate hD hε hε₁ hκ hBΦ hB hC.le
    (lpNorm_nonneg (f := F) (p := exponent 2) (μ := volume.restrict D))
    hΦ hΦnorm hPB hPint hP0 hc' hValue (hζ0.mono subset_union_right)
    (fun x hx => hζB x (subset_closure hx)) (hζS.smul (near_gradVec_on hψ₀.1))
    hV hZder (show LpBound 2 (volume.restrict D) R _ from hR) hXB
    (fun i => (hrow i).1) (fun i => (hrow i).2.1) (fun i => (hrow i).2.2) hrow'
  have hsplit (x : Point d) : R x + lipCellFlux (adjoint A) (effective (adjoint A) χstar) χstar ε ζ (gradVec ψ₀) x =
      actOnGradient (adjoint Aε) (gradVec ψ) x - actOnGradient (adjoint H₀) (gradVec ψ₀) x :=
    sub_add_cancel _ _
  change _ ≤ _ * normLp 2 (volume.restrict D) F at hest
  rw [hNormF] at hest
  simp_rw [hsplit] at hest
  rw [← hpair] at hest
  rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet
    (show U ⊆ D from inter_subset_left) (fun x hx => by
      have hz := Function.notMem_support.mp (fun h => hx.2 (hF.2.2 rfl (subset_closure h)))
      rw [hz, inner_zero_right])]
  exact hest

private theorem actOnGradient_smooth {S : Set (Point d)} {X : FluxField d m}
    {A : Coeff d m} (hA : ∀ i j α β, ContDiff ℝ ∞ (fun x => A x i j α β))
    (hX : SmoothNear S X) : SmoothNear S (actOnGradient A X) := by
  obtain ⟨U, hU, hSU, hX⟩ := hX
  refine ⟨U, hU, hSU, contDiffOn_euclidean.mpr fun i => ?_⟩
  change ContDiffOn ℝ ∞ (fun x => ∑ j, ∑ β, A x i.1 j i.2 β * X x (j, β)) U
  exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun β _ =>
    (hA i.1 j i.2 β).contDiffOn.mul ((contDiffOn_euclidean.mp hX) (j, β))

private theorem near_cutoff_fields {D : Set (Point d)} {A : Coeff d m} {u : Field d m}
    {η : Point d → ℝ} {f : Value m} (hu : SmoothNear (closure D) u)
    (hη : ContDiff ℝ ∞ η) (hA : ∀ i j α β, ContDiff ℝ ∞ (fun x => A x i j α β)) :
    SmoothNear (closure D) (cutoffArray η u) ∧
    SmoothNear (closure D) (cutoffScalar η A u f) := by
  obtain ⟨U, hU, hDU, hu⟩ := hu
  have hη' (i : Fin d) : ContDiff ℝ ∞ (derivCoord i η) :=
    (hη.fderiv_right (by simp)).clm_apply contDiff_const
  have hu' (i : Fin d) : ContDiffOn ℝ ∞ (derivCoord i u) U :=
    (hu.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  have hq (i : Fin d) : ContDiffOn ℝ ∞ (flux A u i) U := by
    refine contDiffOn_euclidean.mpr fun α => ?_
    change ContDiffOn ℝ ∞ (fun x => ∑ j, ∑ β, A x i j α β * derivCoord j u x β) U
    exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun β _ =>
      (hA i j α β).contDiffOn.mul ((contDiffOn_euclidean.mp (hu' j)) β)
  refine ⟨⟨U, hU, hDU, contDiffOn_euclidean.mpr fun i => ?_⟩, ⟨U, hU, hDU, ?_⟩⟩
  · exact (hη' i.1).contDiffOn.mul ((contDiffOn_euclidean.mp hu) i.2)
  · exact (hη.contDiffOn.smul contDiffOn_const).sub
      (ContDiffOn.sum fun i _ => (hη' i).contDiffOn.smul (hq i))

private theorem cutoff_fields_zero {A : Coeff d m} {u : Field d m} {η : Point d → ℝ}
    {f : Value m} {x : Point d} (hx : x ∉ tsupport η) :
    cutoffArray η u x = 0 ∧ cutoffScalar η A u f x = 0 := by
  have hηz : η x = 0 := Function.notMem_support.mp (fun hs => hx (subset_closure hs))
  have hd : fderiv ℝ η x = 0 := fderiv_of_notMem_tsupport ℝ hx
  constructor
  · ext i
    change derivCoord i.1 η x * u x i.2 = 0
    simp [derivCoord, hd]
  · simp [cutoffScalar, hηz, derivCoord, hd]

private theorem compact_of_zero_off {E : Type*} [Zero E]
    {η : Point d → ℝ} {w : Point d → E} (hη : HasCompactSupport η)
    (hz : ∀ x ∉ tsupport η, w x = 0) : HasCompactSupport w :=
  HasCompactSupport.of_support_subset_isCompact hη
    (fun x hx => by
      by_contra hnot
      exact hx (hz x hnot))

private theorem gradVec_compact {u : Field d m} (hu : HasCompactSupport u) :
    HasCompactSupport (gradVec u) :=
  HasCompactSupport.of_support_subset_isCompact hu (fun x hx => by
    by_contra hn
    apply hx
    ext i
    change derivCoord i.1 u x i.2 = 0
    simp [derivCoord, fderiv_of_notMem_tsupport ℝ hn])

private theorem gradVec_smooth_near {S : Set (Point d)} {u : Field d m}
    (hu : SmoothNear S u) : SmoothNear S (gradVec u) := by
  obtain ⟨U, hU, hSU, hu⟩ := hu
  refine ⟨U, hU, hSU, contDiffOn_euclidean.mpr fun i => ?_⟩
  exact contDiffOn_euclidean.mp
    ((hu.fderiv_of_isOpen hU (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))).clm_apply contDiffOn_const) i.2

private theorem vec_norm_le_sum {ι : Type*} [Fintype ι] (w : Vec ι) :
    ‖w‖ ≤ ∑ i, |w i| := by
  classical
  have h : (∑ i, PiLp.single 2 i (w i)) = w := by
    ext i
    change PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℝ) i (∑ j, PiLp.single 2 j (w j)) = _
    rw [map_sum, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  calc
    ‖w‖ = ‖∑ i, PiLp.single 2 i (w i)‖ := congrArg norm h.symm
    _ ≤ ∑ i, ‖(PiLp.single 2 i (w i) : Vec ι)‖ := norm_sum_le Finset.univ (fun i => PiLp.single 2 i (w i))
    _ = ∑ i, |w i| := by simp [Real.norm_eq_abs]

private theorem cutoff_Lp_bounds {D : Set (Point d)} {p : Point d} (hD : IsOpen D)
    {A : Coeff d m} {u : Field d m} {η : Point d → ℝ} {f : Value m} {J M : ℝ}
    (hJ : 0 ≤ J) (hM : 0 ≤ M) (hu : SmoothNear (closure D) u)
    (hAs : ∀ i j α β, ContDiff ℝ ∞ (fun x => A x i j α β))
    (hAb : ∀ x ∈ D, ∀ i j α β, |A x i j α β| ≤ M)
    (hη : ContDiff ℝ ∞ η) (hηs : tsupport η ⊆ Metric.ball p 1)
    (hη₀ : ∀ x, |η x| ≤ 1) (hη₁ : ∀ i x, |derivCoord i η x| ≤ J)
    (hη₂ : ∀ j i x, |derivCoord j (derivCoord i η) x| ≤ J)
    (hu₂ : MemLp u 2 (volume.restrict (lipCap D p 1)))
    (hDu₂ : MemLp (gradVec u) 2 (volume.restrict (lipCap D p 1))) :
    let X := cutoffArray η u
    let P := cutoffScalar η A u f
    let U := lipCap D p 1
    let L := 1 + (d : ℝ) * m * J + J + J * m + (d : ℝ) * J * m * d * m * M
    let B := L * (normLp 2 (volume.restrict U) u + normLp 2 (volume.restrict U) (gradVec u) +
      normLp 2 (volume.restrict U) (fun _ => f))
    LpBound 2 (volume.restrict D) P B ∧ LpBound 2 (volume.restrict D) X B ∧
    (∀ i, LpBound 2 (volume.restrict D) (fluxRow X i) B) ∧
    (∀ j i, LpBound 2 (volume.restrict D) (derivCoord j (fluxRow X i)) B) := by
  intro X P U L B
  let g := fun x => ‖u x‖ + ‖gradVec u x‖ + ‖f‖
  let μ := volume.restrict D
  let ν := volume.restrict U
  have hU : IsOpen U := hD.inter Metric.isOpen_ball
  let : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.mpr ((measure_mono (show U ⊆ Metric.closedBall p 1 from
      inter_subset_right.trans Metric.ball_subset_closedBall)).trans_lt
        (isCompact_closedBall (x := p) (r := 1)).measure_lt_top).ne
  have hf : MemLp (fun _ : Point d => f) 2 ν := memLp_const f
  have hg : MemLp g 2 ν := (hu₂.norm.add hDu₂.norm).add (hf.norm)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hgB : LpBound 2 μ (U.indicator (L • g)) B := by
    have hμν : μ.restrict U = ν := by
      rw [Measure.restrict_restrict hU.measurableSet, inter_eq_left.mpr (show U ⊆ D from inter_subset_left)]
    constructor
    · rw [memLp_indicator_iff_restrict hU.measurableSet, hμν]
      have he : exponent 2 = 2 := by norm_num [exponent]
      rw [he]
      exact hg.const_smul L
    · simp only [normLp, ← toReal_eLpNorm, eLpNorm_indicator_eq_eLpNorm_restrict hU.measurableSet,
        hμν]
      rw [toReal_eLpNorm, lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg hL]
      apply mul_le_mul_of_nonneg_left _ hL
      have htwo : exponent 2 = 2 := by norm_num [exponent]
      simp only [htwo, normLp]
      calc
        lpNorm g 2 ν ≤ lpNorm (fun x => ‖u x‖ + ‖gradVec u x‖) 2 ν + lpNorm (fun _ => ‖f‖) 2 ν :=
          lpNorm_add_le (hu₂.norm.add hDu₂.norm) (by norm_num)
        _ ≤ _ := by
          rw [lpNorm_norm hf.aestronglyMeasurable]
          exact add_le_add_left (by
            have ht := lpNorm_add_le (g := fun x => ‖gradVec u x‖) hu₂.norm (by norm_num)
            change lpNorm (fun x => ‖u x‖ + ‖gradVec u x‖) 2 ν ≤ _ at ht
            simpa only [lpNorm_norm hu₂.aestronglyMeasurable, lpNorm_norm hDu₂.aestronglyMeasurable] using ht) _
  have hDom {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {w : Point d → E} (hw : SmoothNear (closure D) w)
      (hz : ∀ x ∉ tsupport η, w x = 0) (hb : ∀ x ∈ D, ‖w x‖ ≤ L * g x) :
      LpBound 2 μ w B := by
    obtain ⟨O, _, hDO, hw⟩ := hw
    have hm : ContinuousOn w D := hw.continuousOn.mono (subset_closure.trans hDO)
    refine lpBound_of_le (hm.aestronglyMeasurable hD.measurableSet) hgB ?_
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    by_cases hxp : x ∈ Metric.ball p 1
    · rw [indicator_of_mem (show x ∈ U from ⟨hx, hxp⟩)]
      change ‖w x‖ ≤ |L * g x|
      exact (hb x hx).trans (le_abs_self _)
    · rw [hz x (fun hh => hxp (hηs hh)), norm_zero]
      exact norm_nonneg _
  have hrowf (i : Fin d) : fluxRow X i = fun x => derivCoord i η x • u x := rfl
  have hrows (i : Fin d) : SmoothNear (closure D) (fluxRow X i) := by
    rw [hrowf]
    exact smoothNear_smul_constFun ((hη.fderiv_right (by simp)).clm_apply contDiff_const) hu
  have hrowK (i : Fin d) : tsupport (fluxRow X i) ⊆ tsupport η := by
    refine closure_minimal (fun x hx => ?_) isClosed_closure
    by_contra hn
    exact hx (by rw [hrowf]; simp [derivCoord, fderiv_of_notMem_tsupport ℝ hn])
  have hrowb (i : Fin d) (x : Point d) : ‖fluxRow X i x‖ ≤ J * ‖u x‖ := by
    rw [hrowf, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hη₁ i x) (norm_nonneg _)
  have hdu (j : Fin d) (x : Point d) : ‖derivCoord j u x‖ ≤ (m : ℝ) * ‖gradVec u x‖ := by
    refine (vec_norm_le_sum _).trans ?_
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun β _ =>
        show |derivCoord j u x β| ≤ ‖gradVec u x‖ from PiLp.norm_apply_le (gradVec u x) (j, β))
  have hq (i : Fin d) (x : Point d) (hx : x ∈ D) :
      ‖flux A u i x‖ ≤ (m : ℝ) * (d * (m * (M * ‖gradVec u x‖))) := by
    refine (vec_norm_le_sum _).trans ?_
    calc
      _ ≤ ∑ α : Fin m, ∑ j : Fin d, ∑ β : Fin m, M * ‖gradVec u x‖ := by
        refine Finset.sum_le_sum fun α _ => ?_
        change |∑ j, ∑ β, A x i j α β * derivCoord j u x β| ≤ _
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_)
        refine Finset.sum_le_sum fun β _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hAb x hx i j α β) (by
          change |gradVec u x (j, β)| ≤ ‖gradVec u x‖
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (gradVec u x) (j, β))
          (abs_nonneg _) hM
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hgu (x : Point d) : ‖u x‖ ≤ g x := by dsimp [g]; linarith [norm_nonneg (u x), norm_nonneg (gradVec u x), norm_nonneg f]
  have hgq (x : Point d) : ‖gradVec u x‖ ≤ g x := by dsimp [g]; linarith [norm_nonneg (u x), norm_nonneg (gradVec u x), norm_nonneg f]
  have hgf (x : Point d) : ‖f‖ ≤ g x := by dsimp [g]; linarith [norm_nonneg (u x), norm_nonneg (gradVec u x), norm_nonneg f]
  have hgg (x : Point d) : 0 ≤ g x := (norm_nonneg _).trans (hgu x)
  have hηDu := near_cutoff_fields (f := f) hu hη hAs
  refine ⟨hDom (E := Value m) hηDu.2 (fun x hx => (cutoff_fields_zero hx).2) ?_,
    hDom (E := Vec (Fin d × Fin m)) hηDu.1 (fun x hx => (cutoff_fields_zero (A := A) (f := f) hx).1) ?_,
    fun i => ?_,
    fun j i => ?_⟩
  · intro x hx
    unfold P cutoffScalar
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ ‖f‖ + ∑ i : Fin d, J * ((m : ℝ) * (d * (m * (M * ‖gradVec u x‖)))) := by
        refine add_le_add (mul_le_of_le_one_left (norm_nonneg _) (hη₀ x))
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hη₁ i x) (hq i x hx) (norm_nonneg _) hJ
      _ ≤ L * g x := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        let T := (d : ℝ) * J * m * d * m * M
        have hT : 0 ≤ T := by dsimp [T]; positivity
        have hLT : 1 + T ≤ L := by
          dsimp [L, T]
          linarith [show 0 ≤ (d : ℝ) * m * J by positivity, show 0 ≤ J * m by positivity]
        calc
          _ = ‖f‖ + T * ‖gradVec u x‖ := by dsimp [T]; ring
          _ ≤ g x + T * g x := add_le_add (hgf x) (mul_le_mul_of_nonneg_left (hgq x) hT)
          _ = (1 + T) * g x := by ring
          _ ≤ L * g x := mul_le_mul_of_nonneg_right hLT (hgg x)
  · intro x _
    refine (vec_norm_le_sum _).trans ?_
    calc
      _ ≤ ∑ _ : Fin d × Fin m, J * ‖u x‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [show X x i = derivCoord i.1 η x * u x i.2 from rfl, abs_mul]
        have hi : |u x i.2| ≤ ‖u x‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (u x) i.2
        exact mul_le_mul (hη₁ i.1 x) hi (abs_nonneg _) hJ
      _ ≤ L * g x := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_mul]
        rw [← mul_assoc]
        refine (mul_le_mul_of_nonneg_left (hgu x) (by positivity : 0 ≤ (d : ℝ) * m * J)).trans ?_
        apply mul_le_mul_of_nonneg_right _ (hgg x)
        dsimp [L]
        linarith [show 0 ≤ J * m by positivity, show 0 ≤ (d : ℝ) * J * m * d * m * M by positivity]
  · apply hDom (E := Value m) (w := fluxRow X i) (hrows i)
      (fun x hx => Function.notMem_support.mp
        (show x ∉ Function.support (fluxRow X i) from fun h => hx (hrowK i (subset_closure h))))
    intro x _
    refine (hrowb i x).trans ((mul_le_mul_of_nonneg_left (hgu x) hJ).trans ?_)
    apply mul_le_mul_of_nonneg_right _ (hgg x)
    dsimp [L]
    linarith [show 0 ≤ (d : ℝ) * m * J by positivity, show 0 ≤ J * m by positivity,
      show 0 ≤ (d : ℝ) * J * m * d * m * M by positivity]
  · obtain ⟨O, hO, hDO, hOrow⟩ := hrows i
    have hS : SmoothNear (closure D) (derivCoord j (fluxRow X i)) :=
      ⟨O, hO, hDO, (hOrow.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const⟩
    refine hDom (E := Value m) hS (fun x hx => by simp [derivCoord, fderiv_of_notMem_tsupport ℝ
      (fun h => hx (hrowK i h))]) ?_
    intro x hx
    have hd := (capSmoothNear_at hu (subset_closure hx)).differentiableAt (by simp)
    have hηd : DifferentiableAt ℝ (derivCoord i η) x :=
      (((hη.fderiv_right (by simp)).clm_apply contDiff_const : ContDiff ℝ ∞ (derivCoord i η)).differentiable (by simp)) x
    rw [hrowf, derivCoord, fderiv_fun_smul hηd hd]
    change ‖derivCoord i η x • derivCoord j u x + derivCoord j (derivCoord i η) x • u x‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hR := add_le_add (mul_le_mul (hη₁ i x) (hdu j x) (norm_nonneg _) hJ)
      (mul_le_mul_of_nonneg_right (hη₂ j i x) (norm_nonneg (u x)))
    refine hR.trans ?_
    calc
      _ ≤ J * (m * g x) + J * g x := add_le_add
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hgq x) (Nat.cast_nonneg m)) hJ)
        (mul_le_mul_of_nonneg_left (hgu x) hJ)
      _ = (J * m + J) * g x := by ring
      _ ≤ L * g x := by
        apply mul_le_mul_of_nonneg_right _ (hgg x)
        dsimp [L]
        linarith [show 0 ≤ (d : ℝ) * m * J by positivity,
          show 0 ≤ (d : ℝ) * J * m * d * m * M by positivity]

private theorem uniform_cutoff :
    ∃ J : ℝ, 0 < J ∧ ∀ p : Point d, ∃ η : Point d → ℝ,
      ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ Metric.ball p 1 ∧
      EqOn η 1 (Metric.ball p (3 / 4)) ∧ (∀ x, |η x| ≤ 1) ∧
      (∀ i x, |derivCoord i η x| ≤ J) ∧
      (∀ j i x, |derivCoord j (derivCoord i η) x| ≤ J) := by
  let σ : ContDiffBump (0 : Point d) := ⟨3 / 4, 7 / 8, by norm_num, by norm_num⟩
  have hσ : ContDiff ℝ ∞ σ := σ.contDiff
  have hσ' (i : Fin d) : ContDiff ℝ ∞ (derivCoord i σ) :=
    (hσ.fderiv_right (by simp)).clm_apply contDiff_const
  have hσc (i : Fin d) : HasCompactSupport (derivCoord i σ) := σ.hasCompactSupport.fderiv_apply ℝ _
  choose b hb using fun i => (hσ' i).continuous.bounded_above_of_compact_support (hσc i)
  have hs (j i : Fin d) : ContDiff ℝ ∞ (derivCoord j (derivCoord i σ)) :=
    ((hσ' i).fderiv_right (by simp)).clm_apply contDiff_const
  choose b' hb' using fun j i => (hs j i).continuous.bounded_above_of_compact_support
    ((hσc i).fderiv_apply ℝ _)
  let J := 1 + (∑ i, |b i|) + ∑ j : Fin d, ∑ i : Fin d, |b' j i|
  have hJ : 0 < J := by dsimp [J]; positivity
  refine ⟨J, hJ, fun p => ?_⟩
  let τ : ContDiffBump p := ⟨3 / 4, 7 / 8, by norm_num, by norm_num⟩
  have heq : (τ : Point d → ℝ) = fun x => σ (x - p) := by
    funext x
    simp only [ContDiffBump.apply, σ, τ, sub_zero]
  refine ⟨τ, τ.contDiff, τ.hasCompactSupport, ?_, ?_, ?_, ?_, ?_⟩
  · rw [τ.tsupport_eq]
    exact Metric.closedBall_subset_ball (by norm_num [τ])
  · intro x hx
    exact τ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  · intro x
    rw [abs_of_nonneg τ.nonneg]
    exact τ.le_one
  · intro i x
    rw [heq, derivCoord, fderiv_comp_sub]
    refine (hb i (x - p)).trans ((le_abs_self _).trans ?_)
    have hi := Finset.single_le_sum (f := fun l => |b l|)
      (fun l _ => abs_nonneg (b l)) (Finset.mem_univ i)
    dsimp [J]
    linarith [Finset.sum_nonneg (s := Finset.univ) (fun j _ =>
      Finset.sum_nonneg (s := Finset.univ) (fun i _ => abs_nonneg (b' j i)))]
  · intro j i x
    have he : derivCoord i τ = fun y => derivCoord i σ (y - p) := by
      funext y
      rw [heq, derivCoord, fderiv_comp_sub]
      rfl
    rw [he, derivCoord, fderiv_comp_sub]
    refine (hb' j i (x - p)).trans ((le_abs_self _).trans ?_)
    have hi := Finset.single_le_sum (f := fun l => |b' j l|)
      (fun l _ => abs_nonneg (b' j l)) (Finset.mem_univ i)
    have hj := Finset.single_le_sum
      (f := fun k : Fin d => ∑ l : Fin d, |b' k l|)
      (fun k _ => Finset.sum_nonneg (fun l _ => abs_nonneg (b' k l))) (Finset.mem_univ j)
    dsimp [J]
    linarith [Finset.sum_nonneg (s := Finset.univ) (fun k _ => abs_nonneg (b k))]

private def unitVolumeFactor (d : ℕ) : ℝ :=
  ((volume (Metric.ball (0 : Point d) 2)).toReal) ^ (1 / 2 : ℝ)

private theorem constant_L2_bound [Nonempty (Fin d)] (U : Set (Point d)) (p : Point d)
    (hU : U ⊆ Metric.ball p 2) (f : Value m) :
    normLp 2 (volume.restrict U) (fun _ => f) ≤ unitVolumeFactor d * ‖f‖ := by
  have hfin := (isCompact_closedBall (x := p) (r := 2)).measure_lt_top (μ := volume)
  have hb : volume (Metric.ball p 2) ≠ (∞ : ℝ≥0∞) :=
    ((measure_mono Metric.ball_subset_closedBall).trans_lt hfin).ne
  rw [normLp, lpNorm_const' (by norm_num [exponent]) (by simp [exponent]),
    Measure.real, Measure.restrict_apply_univ, mul_comm (‖f‖), unitVolumeFactor]
  have he : volume (Metric.ball p 2) = volume (Metric.ball (0 : Point d) 2) := by
    rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_ball]
  rw [← he]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa [exponent, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2), one_div] using
    Real.rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_mono hb (measure_mono hU))
      (by norm_num : 0 ≤ (1 / 2 : ℝ))

private theorem patch_congr_ball {D : Set (Point d)} {bc : BoundaryCondition}
    {p : Point d} {r : ℝ} {n : Point d → Point d} {A : Coeff d m} {f : Value m}
    {u v : Field d m}
    (he : EqOn v u (Metric.ball p r))
    (hop : EqOn (ellipticOp A u) (fun _ => f) (lipCap D p r))
    (hb : HasBoundaryCondition bc (frontier D ∩ Metric.ball p r) n A u 0) :
    EqOn (ellipticOp A v) (fun _ => f) (lipCap D p r) ∧
    HasBoundaryCondition bc (frontier D ∩ Metric.ball p r) n A v 0 := by
  have hf (i : Fin d) : EqOn (flux A v i) (flux A u i) (Metric.ball p r) := by
    intro x hx
    have hd := (he.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hx)).fderiv_eq (𝕜 := ℝ)
    simp [flux, derivCoord, hd]
  constructor
  · intro x hx
    unfold ellipticOp
    have hder (i : Fin d) : derivCoord i (flux A v i) x = derivCoord i (flux A u i) x :=
      congrArg (fun L : Point d →L[ℝ] Value m => L (basis i))
        ((hf i).eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hx.2)).fderiv_eq
    simp_rw [hder]
    exact hop hx
  · cases bc with
    | dirichlet => exact fun x hx => (he hx.2).trans (hb hx)
    | conormal =>
      intro x hx
      unfold conormal
      simp_rw [fun i => hf i hx.2]
      exact hb x hx

private theorem constant_coeff_bound (H : Tensor d m) :
    ∃ M₀, ∀ D : Set (Point d), ScaledCoeffBound 0 1 D M₀ (fun _ => H) := by
  let b : Fin d × Fin d × Fin m × Fin m → ℝ := fun i => |H i.1 i.2.1 i.2.2.1 i.2.2.2|
  refine ⟨∑ i, b i, fun D i j α β l hl x hx => ?_⟩
  have h0 : l = 0 := by omega
  subst l
  simpa [b, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
    Finset.single_le_sum (f := b) (fun i _ => abs_nonneg _) (Finset.mem_univ (i, j, α, β))

private theorem constantPatch_of_cutoff_solution
    {D : Set (Point d)} {n : Point d → Point d} {bc : BoundaryCondition} {p : Point d}
    {A H : Coeff d m} {f : Value m} {u v : Field d m} {η : Point d → ℝ} {ρ : ℝ}
    (hρ : (1 / 2 : ℝ) ≤ ρ) (hη : EqOn η 1 (Metric.ball p ρ))
    (hv : SmoothNear (closure D) v)
    (hop : EqOn (ellipticOp H v)
      (fun x => cutoffScalar η A u f x - fluxDiv (actOnGradient H (cutoffArray η u)) x) D)
    (hbc : HasBoundaryCondition bc (frontier D) n H v
      (match bc with | .dirichlet => 0 | .conormal => normalFlux n (actOnGradient H (cutoffArray η u)))) :
    ConstantPatch bc D n p (1 / 2) H f v := by
  let G := actOnGradient H (cutoffArray η u)
  have hη' {x : Point d} (hx : x ∈ Metric.ball p ρ) : fderiv ℝ η x = 0 := by
    have he : η =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
      exact hη hy
    rw [he.fderiv_eq]
    simp
  have hG {x : Point d} (hx : x ∈ Metric.ball p ρ) : G x = 0 := by
    ext i
    simp [G, actOnGradient, cutoffArray, derivCoord, hη' hx, vec]
  have hDiv {x : Point d} (hx : x ∈ Metric.ball p ρ) : fluxDiv G x = 0 := by
    have hrow (i : Fin d) : fluxRow G i =ᶠ[𝓝 x] (fun _ => (0 : Value m)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
      unfold fluxRow
      rw [hG hy]
      rfl
    unfold fluxDiv
    apply Finset.sum_eq_zero
    intro i _
    unfold derivCoord
    rw [(hrow i).fderiv_eq]
    simp
  obtain ⟨U, hU, hDU, hvU⟩ := hv
  refine ⟨⟨U, hU, (closure_mono inter_subset_left).trans hDU, hvU⟩, ?_, ?_⟩
  · intro x hx
    have hxp : x ∈ Metric.ball p ρ := Metric.ball_subset_ball hρ hx.2
    have he := hop hx.1
    simpa [G, hDiv hxp, cutoffScalar, hη hxp, derivCoord, hη' hxp] using he
  · cases bc with
    | dirichlet => exact hbc.mono inter_subset_left
    | conormal =>
      intro x hx
      have hxp : x ∈ Metric.ball p ρ := Metric.ball_subset_ball hρ hx.2
      have he := hbc x hx.1
      change conormal H (n x) v x = ∑ i, n x i • fluxRow G i x at he
      have hz (i : Fin d) : fluxRow G i x = 0 := by
        unfold fluxRow
        rw [hG hxp]
        rfl
      simpa only [hz, smul_zero, Finset.sum_const_zero, Pi.zero_apply] using he

private theorem constantPatch_add_const
    {D : Set (Point d)} {n : Point d → Point d} {bc : BoundaryCondition} {p : Point d}
    {r : ℝ} {A : Coeff d m} {f : Value m} {u : Field d m}
    (h : ConstantPatch bc D n p r A f u) (c : Value m) (hc : bc = .dirichlet → c = 0) :
    ConstantPatch bc D n p r A f (fun x => u x + c) := by
  obtain ⟨⟨U, hU, hDU, hu⟩, hop, hb⟩ := h
  have hflux : ∀ i, flux A (fun x => u x + c) i = flux A u i := by
    intro i
    funext x
    simp only [flux, derivCoord, fderiv_add_const]
  refine ⟨⟨U, hU, hDU, hu.add contDiffOn_const⟩, ?_, ?_⟩
  · intro x hx
    unfold ellipticOp
    simp_rw [hflux]
    exact hop hx
  · cases bc with
    | dirichlet => simpa only [hc rfl, add_zero] using hb
    | conormal =>
      intro x hx
      unfold conormal
      simp_rw [hflux]
      exact hb x hx

private theorem unit_comparison (hRate : LipLocalizedRate.Stmt)
    (hSolve : SmoothEnergySolution.Stmt)
    (Ω : Domain d) (hd : 2 ≤ d) (ell M : ℝ) (hell : 0 < ell) (hM : 0 ≤ M) :
    ∃ K > 0, ∀ (A : Coeff d m) (H : Tensor d m) (χ χstar : Corrector d m),
      Elliptic ell A → SmoothCoefficients A → CoefficientBound (2 * d + 6) M A → HasCells A χ χstar H →
      ∀ (D : Set (Point d)) (n : Point d → Point d) (bc : BoundaryCondition) (p : Point d),
        InDomainClass Ω D n → p ∈ closure D → (bc = .dirichlet → p ∈ frontier D) →
        ∀ ε, 0 < ε → ε ≤ 1 → ∀ (f : Value m) (u : Field d m),
        ConstantPatch bc D n p 2 (oscillating A ε) f u →
        ∃ v : Field d m, ConstantPatch bc D n p (1 / 2) (fun _ => H) f v ∧
          MemLp u 2 (volume.restrict (lipCap D p 2)) ∧
          LpBound 2 (volume.restrict (lipCap D p (1 / 2))) (u - v)
            (K * Real.sqrt ε * (normLp 2 (volume.restrict (lipCap D p 2)) u + ‖f‖)) := by
  let : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨J, hJ, hbump⟩ := uniform_cutoff (d := d)
  obtain ⟨Cca, hCca, hca⟩ := PatchCaccioppoli.proof (d := d) (m := m) ell M hd hell hM
  obtain ⟨C, hC, hpair⟩ := estimate_local_comparison (m := m) hRate CellFluxDefectBounds.proof
    CellFluxPotential.proof EnergyTestVolume.proof Ω hd ell M hell hM
  let L := 1 + (d : ℝ) * m * J + J + J * m + (d : ℝ) * J * m * d * m * M
  let S := unitVolumeFactor d
  have hL : 0 < L := by dsimp [L]; positivity
  have hS : 0 ≤ S := by unfold S unitVolumeFactor; positivity
  let Q := L * (1 + Cca + 2 * Cca * S + S)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  refine ⟨C * Q, mul_pos hC hQ, ?_⟩
  intro A H χ χstar hA hAs hAb hCells D n bc p hclass hp hpD ε hε hε₁ f u hu
  let Aε := oscillating A ε
  let H₀ : Coeff d m := fun _ => H
  have hD := (DomainClassBasic.proof Ω D n hd hclass).1
  have hAε : ∀ i j α β, ContDiff ℝ ∞ (fun x => Aε x i j α β) :=
    fun i j α β => (hAs.2 i j α β).comp (contDiff_id.const_smul ε⁻¹)
  have hAnear (S : Set (Point d)) : SmoothCoeffNear S Aε :=
    fun i j α β => ⟨univ, isOpen_univ, subset_univ _, (hAε i j α β).contDiffOn⟩
  have hAb0 : CoefficientBound 0 M A := fun k hk => hAb k (hk.trans (by omega))
  have hA0 : ScaledCoeffBound 0 1 D M Aε := fun i j α β k hk x _ => by
    simpa using LipCoefficientRescale.proof 0 M A hM hAs hAb0 ε 1 hε one_pos i j α β k hk x (mem_univ x)
  have hAvalue (x : Point d) (hx : x ∈ D) (i j : Fin d) (α β : Fin m) : |Aε x i j α β| ≤ M := by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hA0 i j α β 0 (by simp) x hx
  have hAca : ScaledCoeffBound 0 2 (lipCap D p 2) M Aε := fun i j α β k hk x hx => by
    have h0 : k = 0 := by omega
    subst k
    simpa using hA0 i j α β 0 (by simp) x hx.1
  have hbc0 : (match bc with | .dirichlet => (0 : Field d m) | .conormal => normalFlux n 0) = 0 := by
    cases bc
    · rfl
    · funext x
      have hr (i : Fin d) : fluxRow (0 : FluxField d m) i x = 0 := rfl
      simp [normalFlux, hr]
  have hdiv0 : fluxDiv (0 : FluxField d m) = 0 := by
    funext x
    have hr (i : Fin d) : fluxRow (0 : FluxField d m) i = 0 := rfl
    simp [fluxDiv, hr, derivCoord]
  obtain ⟨hu₂', _, _, hDu₂⟩ := hca Ω D n hclass bc p 2 Aε (fun _ => f) u 0
    (by norm_num) ⟨hA.1, fun y => hA.2 (ε⁻¹ • y)⟩ (hAnear _) hAca hu.1
    ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
    ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
    (by simpa only [Aε, lipCap, hdiv0, Pi.zero_apply, sub_zero] using hu.2.1)
    (by cases bc <;> simpa only [Aε, hbc0] using hu.2.2) 0 (fun _ => rfl)
  have hu₂ : MemLp u 2 (volume.restrict (lipCap D p 2)) := by simpa only [lipCap, sub_zero] using hu₂'
  obtain ⟨η, hη, hηc, hηs, hηone, hη₀, hη₁, hη₂⟩ := hbump p
  let θ : ContDiffBump p := ⟨5 / 4, 3 / 2, by norm_num, by norm_num⟩
  let u₀ := fun x => θ x • u x
  have hu₀ : SmoothNear (closure D) u₀ := smooth_localized hu.1 θ.contDiff
    (by rw [θ.tsupport_eq]; exact Metric.closedBall_subset_ball (by norm_num [θ]))
  have hu₀eq : EqOn u₀ u (Metric.ball p (5 / 4)) := fun x hx => by
    simp [u₀, θ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)]
  have hOp₀ := patch_congr_ball (hu₀eq.mono (Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 5 / 4)))
    (hu.2.1.mono (inter_subset_inter_right _ (Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2))))
    (show HasBoundaryCondition bc (frontier D ∩ Metric.ball p 1) n Aε u 0 from by
      cases bc
      · exact hu.2.2.mono (inter_subset_inter_right _ (Metric.ball_subset_ball (by norm_num)))
      · exact fun x hx => hu.2.2 x ⟨hx.1, Metric.ball_subset_ball (by norm_num) hx.2⟩)
  let U := lipCap D p 1
  let Vcap := lipCap D p (1 / 2)
  have hU : IsOpen U := hD.inter Metric.isOpen_ball
  have hUV : U ⊆ lipCap D p 2 :=
    inter_subset_inter_right _ (Metric.ball_subset_ball (by norm_num))
  have hUVa : u₀ =ᵐ[volume.restrict U] u := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    exact hu₀eq (Metric.ball_subset_ball (by norm_num) hx.2)
  have hDUa : gradVec u₀ =ᵐ[volume.restrict U] gradVec u := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    have he := (hu₀eq.eventuallyEq_of_mem
      (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by norm_num) hx.2))).fderiv_eq (𝕜 := ℝ)
    simp [gradVec, derivCoord, he]
  have hu₀₂ : MemLp u₀ 2 (volume.restrict U) :=
    (hu₂.mono_measure (Measure.restrict_mono_set _ hUV)).ae_eq hUVa.symm
  have hDuU : MemLp (gradVec u) 2 (volume.restrict U) := by
    simpa only [show exponent 2 = 2 by norm_num [exponent], show (2 : ℝ) / 2 = 1 by norm_num, lipCap, U] using hDu₂.1
  have hDu₀₂ := hDuU.ae_eq hDUa.symm
  have hbounds := cutoff_Lp_bounds hD hJ.le hM hu₀ hAε hAvalue hη hηs hη₀ hη₁ hη₂ hu₀₂ hDu₀₂
    (f := f)
  let X := cutoffArray η u₀
  let P := cutoffScalar η Aε u₀ f
  let B := L * (normLp 2 (volume.restrict U) u₀ + normLp 2 (volume.restrict U) (gradVec u₀) +
    normLp 2 (volume.restrict U) (fun _ => f))
  have hB : 0 ≤ B := mul_nonneg hL.le (add_nonneg (add_nonneg lpNorm_nonneg lpNorm_nonneg) lpNorm_nonneg)
  have hBn : B ≤ Q * (normLp 2 (volume.restrict (lipCap D p 2)) u + ‖f‖) := by
    have hnorm {E : Type} [NormedAddCommGroup E] (w z : Point d → E) (he : w =ᵐ[volume.restrict U] z) :
        normLp 2 (volume.restrict U) w = normLp 2 (volume.restrict U) z := by
      simp only [normLp, ← toReal_eLpNorm, eLpNorm_congr_ae he]
    have hsmall := (lpBound_restrict (U := U) hUV
      (show LpBound 2 (volume.restrict (lipCap D p 2)) u _ from ⟨
        by simpa [exponent] using hu₂, le_rfl⟩)).2
    have hconst := constant_L2_bound (lipCap D p 2) p inter_subset_right f
    have hconstU := constant_L2_bound U p (hUV.trans inter_subset_right) f
    have hGrad := hDu₂.2
    simp only [sub_zero, normLp, lpNorm_zero, add_zero, show (2 : ℝ) / 2 = 1 by norm_num] at hGrad
    change normLp 2 (volume.restrict U) (gradVec u) ≤
      Cca * ((2 : ℝ)⁻¹ * normLp 2 (volume.restrict (lipCap D p 2)) u +
        2 * normLp 2 (volume.restrict (lipCap D p 2)) (fun _ => f)) at hGrad
    dsimp [B, Q]
    rw [hnorm _ _ hUVa, hnorm _ _ hDUa]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hL.le
    have hcaN : 0 ≤ (Cca : ℝ) := by positivity
    have hnu : 0 ≤ normLp 2 (volume.restrict (lipCap D p 2)) u := lpNorm_nonneg
    change normLp 2 (volume.restrict (lipCap D p 2)) (fun _ => f) ≤ S * ‖f‖ at hconst
    change normLp 2 (volume.restrict U) (fun _ => f) ≤ S * ‖f‖ at hconstU
    let N := normLp 2 (volume.restrict (lipCap D p 2)) u
    have hg : normLp 2 (volume.restrict U) (gradVec u) ≤
        (Cca : ℝ) * (N / 2 + 2 * (S * ‖f‖)) := by
      refine hGrad.trans ?_
      apply mul_le_mul_of_nonneg_left _ hcaN
      linarith only [hconst]
    calc
      _ ≤ N + (Cca : ℝ) * (N / 2 + 2 * (S * ‖f‖)) + S * ‖f‖ :=
        add_le_add (add_le_add hsmall hg) hconstU
      _ ≤ _ := by
        change _ ≤ (1 + (Cca : ℝ) + 2 * Cca * S + S) * (N + ‖f‖)
        nlinarith only [mul_nonneg hcaN hnu, mul_nonneg (mul_nonneg hcaN hS) hnu,
          mul_nonneg hS hnu, mul_nonneg hcaN (norm_nonneg f), norm_nonneg f]
  have hData := near_cutoff_fields (f := f) hu₀ hη hAε
  have hPz : EqOn P 0 (D \ Metric.ball p 1) := fun x hx =>
    (cutoff_fields_zero (fun h => hx.2 (hηs h))).2
  have hPi : Integrable P (volume.restrict D) := (memLp_one_iff_integrable).mp
    (near_compact_Lp hD hData.2 (compact_of_zero_off hηc
      (fun x hx => (cutoff_fields_zero hx).2)) 1)
  have hPc (he : bc = .conormal) : (∫ x in D, P x) = 0 := by
    subst bc
    exact cutoff_compatibility hd hclass hD (hAnear _) hu₀ hη hηc hηs hOp₀.1 hOp₀.2 hPi
  have hH : ∀ i j α β, ContDiff ℝ ∞ (fun x : Point d => H₀ x i j α β) := fun _ _ _ _ => contDiff_const
  have hHnear : SmoothCoeffNear (closure D) H₀ :=
    fun _ _ _ _ => ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
  obtain ⟨M₀, hM₀⟩ := constant_coeff_bound H
  have hG₂ {T : Coeff d m} (hT : ∀ i j α β, ContDiff ℝ ∞ (fun x => T x i j α β)) :
      MemLp (actOnGradient T X) 2 (volume.restrict D) :=
    near_compact_Lp hD (actOnGradient_smooth hT hData.1) (compact_of_zero_off hηc
      (fun x hx => by ext i; simp [actOnGradient, (cutoff_fields_zero (A := Aε) (f := f) hx).1, vec])) 2
  obtain ⟨ell₀, _, heH, _⟩ := hCells.2.2.2.2.2.2.2.2
  obtain ⟨v, W, hv, hvR, hvE, hvOp, hvBC⟩ := solve_volume_comparison LocalizedVolumeLoad.proof hSolve
    hd hclass hD hp hpD heH hHnear (hM₀ D) P (actOnGradient H₀ X)
    hData.2 hPz hPc (actOnGradient_smooth hH hData.1) (hG₂ hH)
  let uη := fun x => η x • u₀ x
  have huη := smoothNear_smul_constFun hη hu₀
  have hcuη := compactSupport_cutoff hηc u₀
  have hDir (he : bc = .dirichlet) : EqOn uη 0 (frontier D) := by
    subst bc
    intro x hx
    by_cases hs : x ∈ tsupport η
    · simp [uη, show u₀ x = 0 from hOp₀.2 ⟨hx, hηs hs⟩]
    · simp [uη, Function.notMem_support.mp (fun h => hs (subset_closure h))]
  have hW := SmoothEnergyMembership.proof Ω D n hd hclass bc uη huη
    (Or.inr ⟨near_compact_Lp hD huη hcuη 2,
      near_compact_Lp hD (gradVec_smooth_near huη) (gradVec_compact hcuη) 2⟩) hDir
  have hTrialR := SmoothLocalEnergy.proof Ω D n hd hclass bc uη huη hDir
  have hTrial : EnergyEquation bc D Aε (volumeLoad D P (actOnGradient Aε X)) (gradVec uη) := by
    refine ⟨hW, fun φ hφ => ?_⟩
    have hφS : SmoothNear (closure D) φ := ⟨univ, isOpen_univ, subset_univ _, hφ.1.contDiffOn⟩
    have hφ₂ := near_compact_Lp hD (gradVec_smooth_near hφS) (gradVec_compact hφ.2.1) 2
    have hφb (he : bc = .dirichlet) : EqOn φ 0 (frontier D) := fun x hx =>
      Function.notMem_support.mp (fun h => by
        rw [frontier, hD.interior_eq] at hx
        exact hx.2 (hφ.2.2 he (subset_closure h)))
    have ht := cutoff_test hd hclass hD (hAnear _) hu₀ hφS hη hηc hηs hOp₀.1 hOp₀.2 hφb
      (l2_pairing (hG₂ hAε) hφ₂).1
    exact ⟨ht.1, ht.2.2⟩
  let w := (fun x => η x • u₀ x) - v
  have hw₂ := ((hTrialR p (1 / 2) (by norm_num)).1.1.sub ((hvR p (1 / 2) (by norm_num)).1.1))
  have hrow (i : Fin d) : ContDiffOn ℝ ∞ (fluxRow X i) D ∧
      HasCompactSupport (D.indicator (fluxRow X i)) ∧ LpBound 2 (volume.restrict D) (fluxRow X i) B := by
    obtain ⟨O, _, hDO, hXO⟩ := hData.1
    refine ⟨contDiffOn_euclidean.mpr (fun α =>
      ((contDiffOn_euclidean.mp hXO) (i, α)).mono (subset_closure.trans hDO)), ?_, hbounds.2.2.1 i⟩
    apply compact_of_zero_off hηc
    intro x hx
    have hXz : X x = 0 := (cutoff_fields_zero (A := Aε) (f := f) hx).1
    have hz : fluxRow X i x = 0 := by unfold fluxRow; rw [hXz]; rfl
    by_cases hxd : x ∈ D <;> simp [hxd, hz]
  have htest := hpair A H χ χstar hA hAs hAb hCells D n bc p hclass hD hp hpD ε hε hε₁ M M₀
    (hAnear _) hA0 hHnear (hM₀ D) P _ v X _ W B hB hData.2 hPz hPc hPi hbounds.1
    (hG₂ hAε) (hG₂ hH) hbounds.2.1 hrow hbounds.2.2.2 hTrial hvE hTrialR hvR
  have hne : Vcap.Nonempty := by
    obtain ⟨x, hx, hxp⟩ := Metric.mem_closure_iff.mp hp _ (by norm_num : (0 : ℝ) < 1 / 2)
    exact ⟨x, hx, Metric.mem_ball.mpr (by simpa only [dist_comm] using hxp)⟩
  obtain ⟨c, hc, hcB⟩ := l2_comparison_center CompactTestDensity.proof
    (hD.inter Metric.isOpen_ball) hne (Metric.isBounded_ball.subset inter_subset_right)
    (w := w) hw₂ (show 0 ≤ C * Real.sqrt ε * B by positivity)
    (fun F hF _ hFc => htest F hF hFc)
  have hpatch := constantPatch_of_cutoff_solution (bc := bc) (n := n) (by norm_num) hηone hv hvOp
    (by cases bc <;> exact hvBC)
  refine ⟨fun x => v x + c, constantPatch_add_const hpatch c hc, hu₂, ?_⟩
  have heq : (fun x => w x - c) =ᵐ[volume.restrict Vcap] (u - fun x => v x + c) := by
    filter_upwards [ae_restrict_mem (hD.inter Metric.isOpen_ball).measurableSet] with x hx
    simp [w, hηone (Metric.ball_subset_ball (by norm_num) hx.2),
      hu₀eq (Metric.ball_subset_ball (by norm_num) hx.2), sub_sub]
  refine ⟨hcB.1.ae_eq heq, ?_⟩
  have hh := hcB.2.trans (mul_le_mul_of_nonneg_left hBn (by positivity : 0 ≤ C * Real.sqrt ε))
  change normLp 2 (volume.restrict Vcap) (fun x => w x - c) ≤ _ at hh
  unfold normLp at hh ⊢
  rw [← toReal_eLpNorm, eLpNorm_congr_ae heq, toReal_eLpNorm] at hh
  convert hh using 1; ring

/-- The quarter-cap comparison, with dilation about the origin and the natural
comparison on a full interior ball. PROOF §2.2, SLN L8650–8675. -/
public theorem LipOneStep.of_inputs (hRate : LipLocalizedRate.Stmt)
    (hSolve : SmoothEnergySolution.Stmt) : LipOneStep.Stmt := by
  classical
  intro d Ω hd m ell M hell hM
  obtain ⟨K, hK, hunit⟩ := unit_comparison (m := m) hRate hSolve Ω hd ell M hell hM
  refine ⟨K * Real.sqrt 2, by positivity, ?_⟩
  intro A hA hAs hAb χ χstar H hCells D n hclass bc p r ε f u hr hcenter hε hεr hu c hc
  let I := Metric.ball p r ⊆ D
  let D₀ := if I then univ else D
  have hp : ¬I → p ∈ frontier D := fun h => hcenter.resolve_right (fun hp => h hp.2)
  have hbc : I → bc = .conormal := fun hi => (hcenter.resolve_left (fun hf => by
    rw [frontier, (DomainClassBasic.proof Ω D n hd hclass).1.interior_eq] at hf
    exact hf.2 (hi (Metric.mem_ball_self hr.1)))).1
  have hcl : InDomainClass Ω D₀ n := by
    by_cases hi : I
    · exact Or.inr (Or.inr (ite_eq_left hi))
    · simpa [D₀, hi] using hclass
  have hsets (ρ : ℝ) (hρ : ρ ≤ r) :
      lipCap D₀ p ρ = lipCap D p ρ ∧ frontier D₀ ∩ Metric.ball p ρ = frontier D ∩ Metric.ball p ρ := by
    by_cases hi : I
    · have hsub := (Metric.ball_subset_ball hρ).trans hi
      have hdis : frontier D ∩ Metric.ball p ρ = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
        rw [frontier, (DomainClassBasic.proof Ω D n hd hclass).1.interior_eq] at hx
        exact hx.1.2 (hsub hx.2)
      simp [D₀, hi, lipCap, inter_eq_right.mpr hsub, hdis]
    · simp [D₀, hi]
  have hr₀ : LipRadius D₀ r := by by_cases hi : I <;> simp_all [D₀, LipRadius]
  let s := r / 2
  have hs : 0 < s := half_pos hr.1
  let e : Point d ≃ₜ Point d := Homeomorph.smulOfNeZero s hs.ne'
  let D' := e ⁻¹' D₀
  let p' := e.symm p
  let w := fun x => u x - c
  have hw := constantPatch_add_const hu (-c) (fun hb => by simp [hc hb])
  have hw₀ : ConstantPatch bc D₀ n p r (oscillating A ε) f w := by
    simpa only [ConstantPatch, (hsets r le_rfl).1, (hsets r le_rfl).2, w, sub_eq_add_neg] using hw
  have hD₀ := (DomainClassBasic.proof Ω D₀ n hd hcl).1
  have hAε : SmoothCoeffNear (closure (lipCap D₀ p r)) (oscillating A ε) :=
    fun i j α β => ⟨univ, isOpen_univ, subset_univ _,
      ((hAs.2 i j α β).comp (contDiff_id.const_smul ε⁻¹)).contDiffOn⟩
  have hr₂ : r / s = 2 := by dsimp [s]; field_simp [hr.1.ne']
  have hs₄ : (r / 4) / s = 1 / 2 := by dsimp [s]; field_simp [hr.1.ne']; ring
  have hp' : p' ∈ closure D' := by
    rw [← e.preimage_closure]
    change e (e.symm p) ∈ closure D₀
    rw [e.apply_symm_apply]
    by_cases hi : I
    · simp [D₀, hi]
    · exact frontier_subset_closure (by simpa [D₀, hi] using hp hi)
  have hpD (hb : bc = .dirichlet) : p' ∈ frontier D' := by
    have hi : ¬I := fun hi => by cases hb.symm.trans (hbc hi)
    rw [← e.preimage_frontier]
    change e (e.symm p) ∈ frontier D₀
    simpa [D₀, hi] using hp hi
  have ht := ((LipDilation.proof D₀ n p bc _ w f r s hD₀ hr.1 hs hAε).mp hw₀).1
  rw [oscillating_dilation A hε hs, hr₂] at ht
  obtain ⟨v, hv, hwm, hV⟩ := hunit A H χ χstar hA hAs hAb hCells D' (n ∘ e) bc p'
    (domainClass_preimage_smul hd hcl hr₀) hp' hpD (ε / s) (div_pos hε hs)
    ((div_le_one₀ hs).mpr hεr) (s ^ 2 • f) (w ∘ e) ht
  let v₀ := v ∘ e.symm
  have hDin : e.symm ⁻¹' D' = D₀ := by ext x; simp [D']
  have hv₀ := ((LipDilation.proof D' (n ∘ e) p' bc (fun _ => H) v (s ^ 2 • f) (1 / 2) s⁻¹
    (hD₀.preimage e.continuous) (by norm_num) (inv_pos.mpr hs)
    (fun _ _ _ _ => ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩)).mp hv).1
  rw [inv_inv] at hv₀
  change ConstantPatch bc (e.symm ⁻¹' D') ((n ∘ e) ∘ e.symm) (s • p') ((1 / 2) / s⁻¹)
    (fun _ => H) ((s⁻¹) ^ 2 • s ^ 2 • f) v₀ at hv₀
  have hrestore : ConstantPatch bc D n p (r / 4) (fun _ => H) f v₀ := by
    rw [hDin, show s • p' = p from e.apply_symm_apply p, show (1 / 2 : ℝ) / s⁻¹ = r / 4 by
      rw [div_inv_eq_mul]; dsimp [s]; ring] at hv₀
    simpa only [ConstantPatch, (hsets (r / 4) (by linarith [hr.1])).1,
      (hsets (r / 4) (by linarith [hr.1])).2, Function.comp_assoc, e.self_comp_symm,
      Function.comp_id, smul_smul, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hs.ne'), one_smul] using hv₀
  have hcap (ρ : ℝ) : e ⁻¹' lipCap D₀ p ρ = lipCap D' p' (ρ / s) := lipCap_dilation D₀ p ρ hs
  have hum := memLp_dilation_back (hD₀.inter Metric.isOpen_ball).measurableSet hs
    (by simpa only [hcap, hr₂] using hwm : MemLp (w ∘ e) 2 (volume.restrict (e ⁻¹' lipCap D₀ p r)))
  have hcomp : (w - v₀) ∘ e = w ∘ e - v := by funext x; simp [v₀]
  have hvm := memLp_dilation_back (hD₀.inter Metric.isOpen_ball).measurableSet hs
    (by simpa only [hcap, hs₄, hcomp, show exponent 2 = 2 by norm_num [exponent]] using hV.1 : MemLp ((w - v₀) ∘ e) 2
      (volume.restrict (e ⁻¹' lipCap D₀ p (r / 4))))
  have hnorm (ρ : ℝ) (z : Field d m) :
      normLp 2 (volume.restrict (lipCap D₀ p ρ)) z =
        s ^ ((d : ℝ) / 2) * normLp 2 (volume.restrict (lipCap D' p' (ρ / s))) (z ∘ e) := by
    have hn := lipNorm_dilation (S := lipCap D₀ p ρ) (hD₀.inter Metric.isOpen_ball).measurableSet hs z
    change _ = _ * normLp 2 (volume.restrict (e ⁻¹' lipCap D₀ p ρ)) (z ∘ e) at hn
    rwa [hcap] at hn
  have hn1 := hnorm r w
  rw [hr₂] at hn1
  have hn2 := hnorm (r / 4) (w - v₀)
  rw [hs₄, hcomp] at hn2
  have hVb := mul_le_mul_of_nonneg_left hV.2 (Real.rpow_nonneg hs.le ((d : ℝ) / 2))
  rw [← hn2] at hVb
  have hsqrt : Real.sqrt (ε / s) = Real.sqrt 2 * Real.sqrt (ε / r) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    dsimp [s]
    ring
  have hpw : s ^ ((d : ℝ) / 2) * s ^ 2 ≤ r ^ (2 + (d : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hs, add_comm]
    exact Real.rpow_le_rpow hs.le (by dsimp [s]; linarith [hr.1]) (by positivity)
  rw [hsqrt, norm_smul, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hs)] at hVb
  have hfB := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpw (norm_nonneg f))
    (by positivity : 0 ≤ K * Real.sqrt 2 * Real.sqrt (ε / r))
  have hbnd : normLp 2 (volume.restrict (lipCap D₀ p (r / 4))) (w - v₀) ≤
      K * Real.sqrt 2 * Real.sqrt (ε / r) *
        (normLp 2 (volume.restrict (lipCap D₀ p r)) w + r ^ (2 + (d : ℝ) / 2) * ‖f‖) := by
    refine hVb.trans ?_
    rw [hn1]
    nlinarith only [hfB]
  refine ⟨fun x => v₀ x + c, constantPatch_add_const hrestore c hc, ?_, ?_⟩
  · change MemLp w 2 (volume.restrict (lipCap D₀ p r)) at hum
    rwa [(hsets r le_rfl).1] at hum
  · have heq : (u - fun x => v₀ x + c) = w - v₀ := by funext x; simp [w, sub_sub, add_comm]
    rw [heq, ← (hsets (r / 4) (by linarith [hr.1])).1, ← (hsets r le_rfl).1]
    exact ⟨by simpa only [show exponent 2 = 2 by norm_num [exponent], lipCap] using hvm, hbnd⟩

end BoundaryLayers
