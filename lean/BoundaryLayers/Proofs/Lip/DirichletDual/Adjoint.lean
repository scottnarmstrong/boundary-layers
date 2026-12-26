/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lip.Dual
public import BoundaryLayers.Statements.Lip.Iteration
public import BoundaryLayers.Statements.Found.Loads
public import BoundaryLayers.Statements.Found.Solvability
import BoundaryLayers.Proofs.Cell.CellColumns.CellColumns
import BoundaryLayers.Proofs.Lip.Cutoff.Coefficient
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import BoundaryLayers.Proofs.Found.CoerciveGradientSpaceSolve.EnergySolve
import BoundaryLayers.Proofs.Found.LocalizedScalarAndFluxLoads.Main
import BoundaryLayers.Proofs.Found.EnergyRepresentativesAndTesting.Main
import BoundaryLayers.Proofs.Found.ConvexPoincareAndHardy.PoincareHardy
import BoundaryLayers.Proofs.Found.SmoothAndCompactEnergyDensity.Main
import BoundaryLayers.Proofs.Found.UnitBallWitnessAndSupportingCaps.Main
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Localized scalar Dirichlet duality, PROOF §3.1. The energy pairing uses
SLN L580–591 and L611–637. The adjoint sign is that of AKMP L394–398. -/

open MeasureTheory Set Metric Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers
namespace DirichletDual

variable {d m : ℕ}

private theorem smoothGlobal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Point d)} {f : Point d → E} (hf : ContDiff ℝ ∞ f) : SmoothNear S f :=
  ⟨univ, isOpen_univ, subset_univ _, hf.contDiffOn⟩

public theorem reference (Ω : Domain d) : InDomainClass Ω Ω.interior Ω.normal :=
  Or.inl ⟨1, le_rfl, 0, by simp [dilatedDomain], fun _ _ => by simp⟩

public theorem pairTranspose (A : Coeff d m) (W V : FluxField d m) (x : Point d) :
    gradientPair (adjoint A) W V x = gradientPair A V W x := by
  let a (i j : Fin d × Fin m) := V x i * A x j.1 i.1 j.2 i.2 * W x j
  calc
    _ = ∑ i, ∑ j, a i j := by
      simp only [gradientPair, actOnGradient, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        adjoint, Matrix.transpose_apply, Fintype.sum_prod_type, vec, Finset.mul_sum, a, mul_assoc]
    _ = ∑ j, ∑ i, a i j := Finset.sum_comm
    _ = _ := by
      simp only [gradientPair, actOnGradient, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fintype.sum_prod_type, vec, Finset.mul_sum, a]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ =>
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => by ring

public theorem oscillatingSmooth {S : Set (Point d)} {A : Coeff d m}
    (hA : SmoothCoefficients A) (ε : ℝ) : SmoothCoeffNear S (oscillating A ε) :=
  fun i j α β => smoothGlobal ((hA.2 i j α β).comp (contDiff_id.const_smul ε⁻¹))

public theorem oscillatingBound
    {k : ℕ} {M ε : ℝ} {A : Coeff d m} (hM : 0 ≤ M) (hA : SmoothCoefficients A)
    (hB : CoefficientBound k M A) (hε : 0 < ε) :
    ScaledCoeffBound 0 1 univ M (oscillating A ε) := by
  have h := LipCoefficientRescale.proof 0 M A hM hA (fun j hj => hB j (hj.trans (Nat.zero_le _))) ε 1 hε one_pos
  simpa using h

private theorem eqZeroOff {S : Set (Point d)} {f : Field d m}
    (h : EnergyTest .dirichlet S f) (x : Point d) (hx : x ∉ S) : f x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun hs => hx (h.2.2 rfl hs))

private theorem replaceGradient {D : Set (Point d)} {u : Field d m} {W V : FluxField d m}
    (h : LocalEnergyRepresentative .dirichlet D u W) (hD : MeasurableSet D)
    (he : V =ᵐ[volume.restrict D] W) : LocalEnergyRepresentative .dirichlet D u V := by
  have changeWeak {U : Set (Point d)} {v : Field d m} {J K : FluxField d m}
      (hw : HasWeakGradientOn U v J) (hk : K =ᵐ[volume.restrict U] J) :
      HasWeakGradientOn U v K := by
    refine ⟨hw.1, hw.2.1.ae_eq hk.symm, fun i φ hφ => ?_⟩
    obtain ⟨h₁, h₂, h₃⟩ := hw.2.2 i φ hφ
    have hf : (fun x => inner ℝ (fluxRow K i x) (φ x)) =ᵐ[volume.restrict U]
        fun x => inner ℝ (fluxRow J i x) (φ x) := hk.mono fun x hx => by
      simp only [fluxRow, hx]
    exact ⟨h₁, h₂.congr hf.symm, h₃.trans (congrArg Neg.neg (integral_congr_ae hf).symm)⟩
  intro p r hr
  refine ⟨changeWeak (h p r hr).1 (ae_restrict_of_ae_restrict_of_subset inter_subset_left he),
    fun hb => changeWeak ((h p r hr).2 hb) ?_⟩
  apply (ae_eq_restrict_iff_indicator_ae_eq hD).mp
  rw [Measure.restrict_restrict hD]
  exact ae_restrict_of_ae_restrict_of_subset inter_subset_left he

private theorem normLp_nonneg' {E : Type*} [NormedAddCommGroup E]
    (p : ℝ) (μ : Measure (Point d)) (f : Point d → E) : 0 ≤ normLp p μ f := lpNorm_nonneg

private theorem solveScalar (hsmooth : SmoothEnergySolution.Stmt)
    (Ω : Domain d) (hd : 2 ≤ d) (ell : ℝ) (hell : 0 < ell) :
    ∃ C > 0, ∀ (D : Set (Point d)) (n : Point d → Point d), IsOpen D → InDomainClass Ω D n →
      ∀ (A : Coeff d m) (M : ℝ), Elliptic ell A → SmoothCoeffNear (closure D) A →
      ScaledCoeffBound 0 1 D M A → ∀ (p : Point d), p ∈ frontier D → ∀ r > 0,
        ∀ F : Field d m, ContDiff ℝ ∞ F → HasCompactSupport F → EqOn F 0 (D \ ball p r) →
        ∃ u : Field d m, LipEnergy .dirichlet D A F 0 u ∧ EqOn (ellipticOp A u) F D ∧
          EqOn u 0 (frontier D) ∧ MemLp F 1 (volume.restrict D) ∧
          normLp 2 (volume.restrict D) (gradVec u) ≤ C * r * normLp 2 (volume.restrict D) F := by
  obtain ⟨C, hC, load⟩ := LocalizedVolumeLoad.proof hd
  refine ⟨C / ell, div_pos hC hell, ?_⟩
  intro D n hD hclass A M hA hAs hAb p hp r hr F hF hFc hFs
  have hzero : MemLp (0 : FluxField d m) 2 (volume.restrict D) := MemLp.zero
  have hF₂ := (load Ω D n hclass .dirichlet p r (frontier_subset_closure hp) (fun _ => hp)
    hr F 0 (smoothGlobal hF) hFs (fun h => nomatch h) hzero).2
  let K := C * r * normLp 2 (volume.restrict D) F
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg hC.le hr.le) (normLp_nonneg' _ _ _)
  obtain ⟨W, hW, hbound, _⟩ := EnergySolve.proof D .dirichlet A ell M K hD hA hK hAs hAb
    (volumeLoad D F 0) (by simpa [K, normLp] using hF₂.2)
  obtain ⟨u, hu, hrep, hgrad, heq, hbdy, _⟩ :=
    hsmooth Ω D n hd hclass .dirichlet p r ell A F 0 W
      (frontier_subset_closure hp) (fun _ => hp) hr hA hAs (smoothGlobal hF) hFs
      (smoothGlobal contDiff_const) (fun h => nomatch h) hW
  have hw : EnergyEquation .dirichlet D A (volumeLoad D F 0) (gradVec u) := by
    refine ⟨(EnergyGradientLinear.proof D .dirichlet).2.2.2 W (gradVec u) hW.1 hgrad,
      fun φ hφ => ?_⟩
    obtain ⟨hint, hid⟩ := hW.2 φ hφ
    have he : gradientPair A (gradVec u) (gradVec φ) =ᵐ[volume.restrict D]
        gradientPair A W (gradVec φ) := hgrad.mono fun x hx => by
      simp only [gradientPair, actOnGradient, hx]
    exact ⟨hint.congr he.symm, (integral_congr_ae he).trans hid⟩
  refine ⟨u, ⟨hu, replaceGradient hrep hD.measurableSet hgrad, ?_, hw⟩, ?_, hbdy,
    hF.continuous.memLp_of_hasCompactSupport hFc, ?_⟩
  · intro φ hφ
    refine ⟨?_, by simp⟩
    exact (hF.continuous.inner hφ.1.continuous).integrable_of_hasCompactSupport
      (hFc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
        (fun x hx => subset_tsupport _ (fun h => hx (by simp [h]))) (isClosed_tsupport _)))
  · have hz (i : Fin d) : fluxRow (0 : FluxField d m) i = 0 := by
      ext x α
      simp [fluxRow, vec]
    simpa [fluxDiv, hz, derivCoord] using heq
  · calc
      _ = normLp 2 (volume.restrict D) W := by
        simp only [normLp, ← toReal_eLpNorm, eLpNorm_congr_ae hgrad]
      _ ≤ K / ell := hbound
      _ = _ := by simp only [K]; ring


private theorem expTwo : exponent 2 = 2 := by norm_num [exponent]

private theorem expOne : exponent 1 = 1 := by norm_num [exponent]

private theorem normRestrict {E : Type*} [NormedAddCommGroup E] {μ ν : Measure (Point d)}
    {p : ℝ} {f : Point d → E} (hf : MemLp f (exponent p) μ) (h : ν ≤ μ) :
    normLp p ν f ≤ normLp p μ f :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f h)

private theorem restrictPair {D U : Set (Point d)} (hU : MeasurableSet U) (hD : MeasurableSet D)
    (hUD : U ⊆ D) {H u : Field d m} (hH : EnergyTest .dirichlet U H) :
    (∫ x in D, inner ℝ (H x) (u x)) = ∫ x in U, inner ℝ (H x) (u x) := by
  have he : (volume.restrict D).restrict U = (volume : Measure (Point d)).restrict U := by
    rw [Measure.restrict_restrict hU, inter_eq_left.mpr hUD]
  rw [← he, ← integral_indicator hU]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hD] with x _
  by_cases hx : x ∈ U
  · exact (indicator_of_mem hx (fun x => inner ℝ (H x) (u x))).symm
  · simp [indicator_of_notMem hx, eqZeroOff hH x hx]

private theorem restrictLoadNorm {D U : Set (Point d)} (hU : MeasurableSet U)
    (hUD : U ⊆ D) {H : Field d m} (hH : EnergyTest .dirichlet U H) :
    normLp 2 (volume.restrict D) H = normLp 2 (volume.restrict U) H := by
  have he : U.indicator H = H := by
    ext x
    by_cases hx : x ∈ U
    · simp [hx]
    · simp [hx, eqZeroOff hH x hx]
  simp only [normLp, ← toReal_eLpNorm]
  rw [← he, eLpNorm_indicator_eq_eLpNorm_restrict hU, Measure.restrict_restrict hU,
    inter_eq_left.mpr hUD, he]

private theorem testNorm {U : Set (Point d)} (hU : IsOpen U) (hne : U.Nonempty)
    (hb : Bornology.IsBounded U) {u : Field d m} (hu : MemLp u 2 (volume.restrict U)) {K : ℝ}
    (hK : 0 ≤ K)
    (ht : ∀ H : Field d m, EnergyTest .dirichlet U H →
      |∫ x in U, inner ℝ (H x) (u x)| ≤ K * normLp 2 (volume.restrict U) H) :
    normLp 2 (volume.restrict U) u ≤ K := by
  let μ := volume.restrict U
  obtain ⟨φ, hφ, hlim⟩ := CompactTestDensity.proof U hU hne hb false u hu (by simp)
  let v := hu.toLp u
  let z := fun j => ((hφ j).2.1).toLp (φ j)
  have hz : Tendsto z atTop (𝓝 v) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    convert hlim using 1
    ext j
    change ‖z j - v‖ = normLp 2 μ (φ j - u)
    dsimp only [z, v]
    rw [← MemLp.toLp_sub, Lp.norm_toLp, normLp, expTwo, toReal_eLpNorm]
  have hnorm (j : ℕ) : ‖z j‖ = normLp 2 μ (φ j) := by
    dsimp only [z]
    rw [Lp.norm_toLp, normLp, expTwo, toReal_eLpNorm]
  have hpair (j : ℕ) : inner ℝ (z j) v = ∫ x, inner ℝ (φ j x) (u x) ∂μ := by
    rw [L2.inner_def]
    exact integral_congr_ae (((hφ j).2.1.coeFn_toLp).and hu.coeFn_toLp |>.mono
      fun x hx => congrArg₂ (inner ℝ) hx.1 hx.2)
  have hh := le_of_tendsto_of_tendsto ((hz.inner (tendsto_const_nhds (x := v))).abs)
    ((tendsto_const_nhds (x := K)).mul hz.norm) (Eventually.of_forall fun j => by
      change |inner ℝ (z j) v| ≤ K * ‖z j‖
      rw [hpair, hnorm]
      exact ht (φ j) (hφ j).1)
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), pow_two] at hh
  have hnormv : ‖v‖ = normLp 2 μ u := by
    dsimp only [v]
    rw [Lp.norm_toLp, normLp, expTwo, toReal_eLpNorm]
  rw [← hnormv]
  by_cases hv : ‖v‖ = 0
  · simpa [hv] using hK
  · exact le_of_mul_le_mul_right hh (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv))

private theorem normFderiv (u : Field d m) (x : Point d) :
    ‖fderiv ℝ u x‖ ≤ ‖gradVec u x‖ := by
  classical
  let A := fderiv ℝ u x
  refine A.opNorm_le_bound (norm_nonneg _) fun v => ?_
  have hv : (∑ i, v i • basis i) = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, basis] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq (A v), EuclideanSpace.real_norm_sq_eq v,
    EuclideanSpace.real_norm_sq_eq (gradVec u x), Fintype.sum_prod_type_right, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  have hcoord : A v j = ∑ i, v i * A (basis i) j := by
    nth_rw 1 [← hv]
    simp [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
  rw [hcoord, mul_comm]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

private theorem capDifference {D : Set (Point d)} (hc : Convex ℝ D)
    {p x y : Point d} {s K : ℝ} {u : Field d m} (hu : SmoothNear (closure D) u)
    (hK : ∀ z ∈ lipCap (closure D) p s, ‖gradVec u z‖ ≤ K)
    (hx : x ∈ lipCap (closure D) p s) (hy : y ∈ lipCap (closure D) p s) :
    ‖u y - u x‖ ≤ K * dist y x := by
  obtain ⟨U, hU, hDU, hus⟩ := hu
  rw [dist_eq_norm]
  exact Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hus.differentiableOn (by simp) z (hDU hz.1)).differentiableAt
      (hU.mem_nhds (hDU hz.1)))
    (fun z hz => (normFderiv u z).trans (hK z hz))
    (hc.closure.inter (convex_ball p s)) hx hy

private theorem capValue {D : Set (Point d)} (hD : IsOpen D) (hc : Convex ℝ D)
    {y : Point d} (hy : y ∈ closure D) {s c K : ℝ} (hs : 0 < s) (hc₀ : 0 < c)
    (hvol : ENNReal.ofReal (c * s ^ d) ≤ volume (lipCap D y s))
    {u : Field d m} (hu : SmoothNear (closure D) u)
    (hu₂ : MemLp u 2 (volume.restrict (lipCap D y s))) (hK₀ : 0 ≤ K)
    (hK : ∀ z ∈ lipCap (closure D) y s, ‖gradVec u z‖ ≤ K) :
    ‖u y‖ ≤ c ^ (-(1 / 2 : ℝ)) * s ^ (-(d : ℝ) / 2) *
      normLp 2 (volume.restrict (lipCap D y s)) u + K * s := by
  let S := lipCap D y s
  let μ := volume.restrict S
  have hS : MeasurableSet S := hD.measurableSet.inter measurableSet_ball
  have hfinite : volume S < ⊤ :=
    (measure_mono (inter_subset_right : S ⊆ ball y s)).trans_lt measure_ball_lt_top
  let : IsFiniteMeasure μ := ⟨by simpa only [μ, Measure.restrict_apply_univ] using hfinite⟩
  have hf : c * s ^ d ≤ μ.real univ := by
    simpa [μ, Measure.real, ENNReal.toReal_ofReal (by positivity : 0 ≤ c * s ^ d)] using
      ENNReal.toReal_mono hfinite.ne hvol
  let a := max 0 (‖u y‖ - K * s)
  have ha : 0 ≤ a := le_max_left _ _
  have hl : ∀ᵐ z ∂μ, ‖(fun _ : Point d => a) z‖ ≤ ‖u z‖ := by
    filter_upwards [ae_restrict_mem hS] with z hz
    have hdif := capDifference hc hu hK
      (show z ∈ lipCap (closure D) y s from ⟨subset_closure hz.1, hz.2⟩)
      ⟨hy, mem_ball_self hs⟩
    rw [Real.norm_eq_abs, abs_of_nonneg ha]
    apply max_le (norm_nonneg _)
    have hdist : dist y z ≤ s := by rw [dist_comm]; exact (mem_ball.mp hz.2).le
    have htriangle := norm_sub_norm_le (u y) (u z)
    linarith [mul_le_mul_of_nonneg_left hdist hK₀]
  have hLp : a * (μ.real univ) ^ (1 / 2 : ℝ) ≤ normLp 2 μ u := by
    have h := ENNReal.toReal_mono hu₂.eLpNorm_ne_top
      (eLpNorm_mono_ae (f := fun _ : Point d => a) (g := u)
        (memLp_const a (p := 2) (μ := μ)).aestronglyMeasurable hl)
    rw [toReal_eLpNorm, toReal_eLpNorm, lpNorm_const' (by norm_num) (by simp),
      Real.norm_eq_abs, abs_of_nonneg ha] at h
    simpa [μ, normLp, expTwo, one_div] using h
  have hpos : 0 < c * s ^ d := by positivity
  have hh := (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hpos.le hf (by norm_num : 0 ≤ (1/2 : ℝ))) ha).trans hLp
  have hrew : ((c * s ^ d) ^ (1 / 2 : ℝ))⁻¹ =
      c ^ (-(1 / 2 : ℝ)) * s ^ (-(d : ℝ) / 2) := by
    rw [← Real.rpow_neg hpos.le, Real.mul_rpow hc₀.le (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul hs.le,
      show (d : ℝ) * (-(1 / 2 : ℝ)) = -(d : ℝ) / 2 by ring]
  have hval := (le_div_iff₀ (Real.rpow_pos_of_pos hpos (1 / 2))).2 hh
  rw [div_eq_mul_inv, hrew, mul_comm] at hval
  linarith [le_max_right 0 (‖u y‖ - K * s)]

public theorem depth {D : Set (Point d)} (hD : IsOpen D) (hproper : D ≠ univ)
    {p : Point d} (hp : p ∈ D) :
    0 < infDist p (frontier D) ∧ ball p (infDist p (frontier D)) ⊆ D ∧
    ∃ q ∈ frontier D, dist p q = infDist p (frontier D) := by
  obtain ⟨q, hq, hdist⟩ := exists_mem_frontier_infDist_compl_eq_dist hp hproper
  have hsubset : frontier D ⊆ Dᶜ := by
    intro x hx
    simpa [frontier, hD.interior_eq] using hx.2
  have hd : infDist p (frontier D) = infDist p Dᶜ :=
    le_antisymm ((infDist_le_dist_of_mem hq).trans_eq hdist.symm)
      (infDist_le_infDist_of_subset hsubset ⟨q, hq⟩)
  rw [hd]
  exact ⟨(hD.isClosed_compl.notMem_iff_infDist_pos (nonempty_compl.mpr hproper)).1
    (by simpa using hp), ball_infDist_compl_subset, q, hq, hdist.symm⟩


private theorem scalarPair
    (Ω : Domain d) (D : Set (Point d)) (n : Point d → Point d) (hd : 2 ≤ d)
    (hc : InDomainClass Ω D n) {A : Coeff d m} {M : ℝ}
    (ha : SmoothCoeffNear (closure D) A) (hb : ScaledCoeffBound 0 1 D M A)
    (has : SmoothCoeffNear (closure D) (adjoint A)) (hbs : ScaledCoeffBound 0 1 D M (adjoint A))
    {q : Point d} (hq : q ∈ frontier D) {r : ℝ} (hr : 0 < r)
    {F H u v : Field d m} (hF : ContDiff ℝ ∞ F) (hH : ContDiff ℝ ∞ H)
    (hFs : EqOn F 0 (D \ ball q r)) (hHs : EqOn H 0 (D \ ball q r))
    (hu : LipEnergy .dirichlet D (adjoint A) F 0 u) (hv : LipEnergy .dirichlet D A H 0 v) :
    (∫ x in D, inner ℝ (H x) (u x)) = ∫ x in D, inner ℝ (F x) (v x) := by
  have h₁ := (EnergyTestVolume.proof Ω D n hd hc .dirichlet q r M A (frontier_subset_closure hq) (fun _ => hq)
    hr ha hb H u 0 (gradVec v) (gradVec u) (smoothGlobal hH) hHs (fun h => nomatch h)
    MemLp.zero hv.2.2.2 hu.2.2.2.1 hu.2.1).2.2.2
  have h₂ := (EnergyTestVolume.proof Ω D n hd hc .dirichlet q r M (adjoint A) (frontier_subset_closure hq)
    (fun _ => hq) hr has hbs F v 0 (gradVec u) (gradVec v) (smoothGlobal hF) hFs
    (fun h => nomatch h) MemLp.zero hu.2.2.2 hv.2.2.2.1 hv.2.1).2.2.2
  simp only [Pi.zero_apply, inner_zero_left, integral_zero, add_zero, pairTranspose] at h₁ h₂
  exact h₁.symm.trans h₂

private theorem zeroPatch {D : Set (Point d)} {n : Point d → Point d}
    {A : Coeff d m} {x : Point d} {r : ℝ} {u : Field d m}
    (hu : SmoothNear (closure D) u) (he : EqOn (ellipticOp A u) 0 (lipCap D x r))
    (hb : EqOn u 0 (frontier D)) : ConstantPatch .dirichlet D n x r A 0 u := by
  obtain ⟨U, hU, hDU, hu⟩ := hu
  exact ⟨⟨U, hU, (closure_mono inter_subset_left).trans hDU, hu⟩,
    he, hb.mono inter_subset_left⟩

private theorem scaledRadius {Ω : Domain d} {D : Set (Point d)} {b r L τ : ℝ}
    (hb : 0 < b) (hbτ : b ≤ τ * r) (hτ : 0 < τ) (hτ₁ : τ ≤ 1)
    (hτL : τ * L ≤ 1) (hr : LipRadius D r ∨ D = Ω.interior)
    (hfixed : D = Ω.interior → r ≤ L) : LipRadius D b := by
  refine ⟨hb, ?_⟩
  rcases hr with ⟨hr, hsmall | hflat⟩ | hΩ
  · exact Or.inl (hbτ.trans ((mul_le_of_le_one_left hr.le hτ₁).trans hsmall))
  · exact Or.inr hflat
  · exact Or.inl (hbτ.trans ((mul_le_mul_of_nonneg_left (hfixed hΩ) hτ.le).trans hτL))

end DirichletDual

open DirichletDual

/-- Localized scalar-source adjoint with its strong equation and off-support estimates.
The smooth cap tests and the small-depth estimate implement PROOF §3.1. -/
public theorem LipDirichletOffSource.of_inputs
    (hpatch : LipPatchLipschitz.Stmt)
    (hsmooth : SmoothEnergySolution.Stmt) :
    LipDirichletOffSource.Stmt := by
  intro d Ω hd m ell M hell hM
  obtain ⟨P, hP, poincare⟩ := CapZeroPoincare.proof hd
  obtain ⟨c, hc, _, _, volumeCap⟩ := DomainCapVolume.proof Ω hd
  obtain ⟨B, hB, patch⟩ := hpatch Ω hd m ell M hell hM
  obtain ⟨K, hK, solve⟩ := solveScalar (m := m) hsmooth Ω hd ell hell
  obtain ⟨R, hR, hΩR⟩ := Ω.bounded.subset_ball_lt 1 (0 : Point d)
  let L := 2 * (max 1 R)
  let τ := 1 / (8 * L)
  have hL : 1 ≤ L := by dsimp [L]; linarith [le_max_left (1 : ℝ) R]
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτL : τ * L = 1 / 8 := by dsimp [τ]; field_simp
  have hτ₈ : τ ≤ 1 / 8 := by nlinarith [mul_le_mul_of_nonneg_left hL hτ.le]
  let e : ℝ := -(d : ℝ) / 2
  let G := B * τ ^ e
  let J := c ^ (-(1 / 2 : ℝ)) * (τ / 2) ^ e
  let Q := B * τ ^ (-1 + e)
  let U := 2 * G + (J * (4 * P) + G) * (4 / τ)
  let V := U * (4 * K)
  let C := (J + Q) * V + Q * V
  have hG : 0 < G := by dsimp [G]; positivity
  have hJ : 0 < J := by dsimp [J]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hU : 0 < U := by dsimp [U]; positivity
  have hV : 0 < V := by dsimp [V]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro A hA hAs hAb D n hclass hproper p ε F hp hε δ hF
  obtain ⟨hD, _, hconv, _, _, _⟩ := DomainClassBasic.proof Ω D n hd hclass
  obtain ⟨hδ, hδball, q, hq, hpq⟩ := depth hD hproper hp
  have hadj := CellAdjointCoefficients.proof d m ell A
  have hA' : Elliptic ell (adjoint A) := hadj.1 hA
  have hAs' := hadj.2.1 hAs
  have hAb' := hadj.2.2 _ _ hAb
  let Bε := oscillating A ε
  have hEll : Elliptic ell Bε := ⟨hA.1, fun x => hA.2 (ε⁻¹ • x)⟩
  have hEll' : Elliptic ell (adjoint Bε) := ⟨hA'.1, fun x => hA'.2 (ε⁻¹ • x)⟩
  have hBs : SmoothCoeffNear (closure D) Bε := oscillatingSmooth hAs ε
  have hBs' : SmoothCoeffNear (closure D) (adjoint Bε) := oscillatingSmooth hAs' ε
  have hBb : ScaledCoeffBound 0 1 D M Bε := fun i j α β k hk x _ =>
    oscillatingBound hM hAs hAb hε i j α β k hk x (mem_univ _)
  have hBb' : ScaledCoeffBound 0 1 D M (adjoint Bε) := fun i j α β k hk x _ =>
    oscillatingBound hM hAs' hAb' hε i j α β k hk x (mem_univ _)
  have hFq : EqOn F 0 (D \ ball q (2 * δ)) := by
    intro x hx
    apply eqZeroOff hF
    intro hx'
    have hxδ := mem_ball.mp hx'
    exact hx.2 (mem_ball.mpr (by linarith [dist_triangle x p q]))
  obtain ⟨u, hu, huop, huz, hF₁, _⟩ := solve D n hD hclass (adjoint Bε)
    M hEll' hBs' hBb' q hq (2 * δ) (by positivity) F hF.1 hF.2.1 hFq
  refine ⟨u, hu, huop, huz, hF₁, ?_⟩
  intro y hy r hr hδr hrange
  let b := τ * r
  let s := b / 2
  let T := lipCap D y b
  have hb : 0 < b := mul_pos hτ hr
  have hs : 0 < s := half_pos hb
  have hb₈ : b ≤ r / 8 := by dsimp [b]; nlinarith [mul_le_mul_of_nonneg_right hτ₈ hr.le]
  have hbR : LipRadius D b :=
    scaledRadius (L := L) hb le_rfl hτ (by linarith) (by linarith only [hτL]) hrange (by
      intro hΩ
      have hpR := mem_ball.mp (hΩR (hΩ ▸ hp))
      have hyR : y ∈ closedBall (0 : Point d) R := by
        apply closure_minimal _ isClosed_closedBall hy
        rw [hΩ]
        exact hΩR.trans ball_subset_closedBall
      have hyR' := mem_closedBall.mp hyR
      dsimp [r, L]
      linarith [dist_triangle_right p y (0 : Point d), le_max_right (1 : ℝ) R])
  have hvol (x : Point d) (hx : x ∈ closure D) :
      ENNReal.ofReal (c * s ^ d) ≤ volume (lipCap D x s) :=
    (volumeCap D n hclass x hx s hs (hbR.2.imp_left (fun h => by dsimp [s]; linarith))).1
  have hSsub (x : Point d) : lipCap D x s ⊆ lipCap D x b :=
    inter_subset_inter_right _ (ball_subset_ball (by dsimp [s]; linarith))
  have hGscale : B * b ^ e = G * r ^ e := by
    rw [Real.mul_rpow hτ.le hr.le]
    dsimp [G]
    ring
  have hJscale : c ^ (-(1 / 2 : ℝ)) * s ^ e = J * r ^ e := by
    rw [show s = (τ / 2) * r by dsimp [s, b]; ring, Real.mul_rpow (by positivity) hr.le]
    dsimp [J]
    ring
  have hQscale : B * b ^ (-1 + e) = Q * r ^ (-1 + e) := by
    rw [Real.mul_rpow hτ.le hr.le]
    dsimp [Q]
    ring
  have hFq' : EqOn F 0 (D \ ball q (4 * r)) := by
    intro x hx
    apply hFq
    exact ⟨hx.1, fun h => hx.2 (ball_subset_ball (by linarith) h)⟩
  have hT : IsOpen T := hD.inter isOpen_ball
  have hTne : T.Nonempty := by
    obtain ⟨z, hz, hzy⟩ := Metric.mem_closure_iff.mp hy b hb
    exact ⟨z, hz, mem_ball.mpr (by simpa [dist_comm] using hzy)⟩
  have huT : MemLp u 2 (volume.restrict T) := (hu.2.1 y b hb).1.1
  have hFnorm : normLp 1 (volume.restrict D) F = ∫ x in D, ‖F x‖ := by
    rw [normLp, expOne, lpNorm_one_eq_integral_norm hF₁.aestronglyMeasurable]
  have hFnon : 0 ≤ normLp 1 (volume.restrict D) F := lpNorm_nonneg
  have hL₂ : normLp 2 (volume.restrict T) u ≤
      V * δ * (r * r ^ e) * normLp 1 (volume.restrict D) F := by
    apply testNorm hT hTne (isBounded_ball.subset inter_subset_right) huT (by positivity)
    intro H hH
    have hHq : EqOn H 0 (D \ ball q (4 * r)) := by
      intro x hx
      apply eqZeroOff hH
      intro hxt
      have hxy := mem_ball.mp hxt.2
      exact hx.2 (mem_ball.mpr (by
        linarith [dist_triangle x y q, dist_triangle y p q, dist_comm y p]))
    obtain ⟨v, hv, hvop, hvz, _, hvg⟩ := solve D n hD hclass Bε
      M hEll hBs hBb q hq (4 * r) (by positivity) H hH.1 hH.2.1 hHq
    let W := normLp 2 (volume.restrict D) (gradVec v)
    have hW : 0 ≤ W := lpNorm_nonneg
    have hW₂ : MemLp (gradVec v) 2 (volume.restrict D) := hv.2.2.2.1.choose
    have hvpoint (x : Point d) (hx : x ∈ ball p (δ / 4)) :
        ‖v x‖ ≤ U * δ * r ^ e * W := by
      have hxp := mem_ball.mp hx
      have hxD := hδball (ball_subset_ball (by linarith : δ / 4 ≤ δ) hx)
      have hxcl := subset_closure hxD
      have hvhom : EqOn (ellipticOp Bε v) 0 (lipCap D x b) := by
        intro z hz
        rw [hvop hz.1]
        apply eqZeroOff hH z
        intro hzT
        have hzx := mem_ball.mp hz.2
        have hzy := mem_ball.mp hzT.2
        have ht₁ : r ≤ dist z p + dist z y := dist_triangle_right p y z |>.trans_eq
          (by rw [dist_comm p z, dist_comm y z])
        linarith [dist_triangle z x p]
      have hvPatch := patch A hA hAs hAb D n hclass .dirichlet x b ε 0 v hxcl hbR hε
        (zeroPatch hv.1 hvhom hvz)
      have hgrad (z : Point d) (hz : z ∈ lipCap (closure D) x s) :
          ‖gradVec v z‖ ≤ G * r ^ e * W := by
        have hg := hvPatch.2.1 z hz
        simp only [norm_zero, mul_zero, add_zero] at hg
        calc
          _ ≤ B * (b ^ e * normLp 2 (volume.restrict (lipCap D x b)) (gradVec v)) := hg
          _ ≤ B * (b ^ e * W) := by
            gcongr
            exact normRestrict (by simpa [expTwo] using hW₂) (Measure.restrict_mono inter_subset_left le_rfl)
          _ = _ := by rw [← mul_assoc, hGscale]
      by_cases hshallow : δ ≤ b / 4
      · obtain ⟨_, _, z, hz, hxz⟩ := depth hD hproper hxD
        have hdist : dist x z ≤ 5 * δ / 4 := by
          rw [hxz]
          exact (infDist_le_infDist_add_dist (y := p)).trans (by dsimp [δ]; linarith)
        have hzs : z ∈ ball x s := mem_ball.mpr (by
          rw [dist_comm]
          dsimp [s]
          linarith)
        have hvdiff := capDifference hconv hv.1 hgrad ⟨frontier_subset_closure hz, hzs⟩
          ⟨hxcl, mem_ball_self hs⟩
        simp only [hvz hz, Pi.zero_apply, sub_zero] at hvdiff
        calc
          _ ≤ G * r ^ e * W * dist x z := hvdiff
          _ ≤ G * r ^ e * W * (2 * δ) := by gcongr; linarith
          _ ≤ U * δ * r ^ e * W := by
            have hUn : 2 * G ≤ U := le_add_of_nonneg_right (by positivity)
            calc
              _ = (2 * G) * δ * r ^ e * W := by ring
              _ ≤ _ := by gcongr
      · have hvp := (poincare Ω D n hclass q hq (4 * r) (by positivity) v
          (by obtain ⟨O, hO, hDO, hvO⟩ := hv.1
              exact ⟨O, hO, (closure_mono inter_subset_left).trans hDO, hvO⟩)
          (hvz.mono inter_subset_left)).2
        have hsball : lipCap D x s ⊆ D ∩ ball q (4 * r) := by
          intro z hz
          refine ⟨hz.1, mem_ball.mpr ?_⟩
          have hzx := mem_ball.mp hz.2
          dsimp [s] at hzx
          linarith [dist_triangle z x q, dist_triangle x p q]
        have hn : normLp 2 (volume.restrict (lipCap D x s)) v ≤ P * (4 * r) * W := by
          refine (normRestrict hvp.1 (Measure.restrict_mono hsball le_rfl)).trans (hvp.2.trans ?_)
          gcongr
          exact normRestrict (by simpa [expTwo] using hW₂) (Measure.restrict_mono inter_subset_left le_rfl)
        have hvalue := capValue hD hconv hxcl hs hc (hvol x hxcl) hv.1
          (hv.2.1 x s hs).1.1 (by positivity) hgrad
        rw [show -(d : ℝ) / 2 = e from rfl, hJscale] at hvalue
        have hrδ : r ≤ (4 / τ) * δ := by
          have hbδ : b ≤ 4 * δ := by
            have : b / 4 < δ := lt_of_not_ge hshallow
            linarith
          have hmul : r * τ ≤ 4 * δ := by simpa [b, mul_comm] using hbδ
          apply (le_div_iff₀ hτ).2 at hmul
          convert hmul using 1
          ring
        calc
          _ ≤ J * r ^ e * normLp 2 (volume.restrict (lipCap D x s)) v + G * r ^ e * W * s := hvalue
          _ ≤ J * r ^ e * (P * (4 * r) * W) + G * r ^ e * W * r := by
            gcongr
            dsimp [s]
            linarith
          _ = (J * (4 * P) + G) * r * r ^ e * W := by ring
          _ ≤ (J * (4 * P) + G) * ((4 / τ) * δ) * r ^ e * W := by gcongr
          _ ≤ U * δ * r ^ e * W := by
            have hUn : (J * (4 * P) + G) * (4 / τ) ≤ U := le_add_of_nonneg_left (by positivity)
            calc
              _ = ((J * (4 * P) + G) * (4 / τ)) * δ * r ^ e * W := by ring
              _ ≤ _ := by gcongr
    rw [← restrictPair hT.measurableSet hD.measurableSet inter_subset_left hH,
      scalarPair Ω D n hd hclass hBs hBb hBs' hBb' hq (by positivity : 0 < 4 * r)
        hF.1 hH.1 hFq' hHq hu hv, ← restrictLoadNorm hT.measurableSet inter_subset_left hH]
    have hbound := norm_integral_le_of_norm_le
      ((memLp_one_iff_integrable.mp hF₁).norm.const_mul (U * δ * r ^ e * W))
      (show ∀ᵐ x ∂volume.restrict D, ‖inner ℝ (F x) (v x)‖ ≤
        (U * δ * r ^ e * W) * ‖F x‖ from Eventually.of_forall fun x => by
        by_cases hx : x ∈ ball p (δ / 4)
        · rw [mul_comm _ ‖F x‖]
          exact (norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (hvpoint x hx) (norm_nonneg _))
        · simp [eqZeroOff hF x hx])
    rw [integral_const_mul, ← hFnorm] at hbound
    calc
      _ ≤ U * δ * r ^ e * W * normLp 1 (volume.restrict D) F := hbound
      _ ≤ U * δ * r ^ e * (K * (4 * r) * normLp 2 (volume.restrict D) H) *
          normLp 1 (volume.restrict D) F := by gcongr
      _ = _ := by dsimp [V]; ring
  have huhom : EqOn (ellipticOp (adjoint Bε) u) 0 T := by
    intro z hz
    rw [huop hz.1]
    apply eqZeroOff hF z
    intro hzp
    have hzb := mem_ball.mp hz.2
    have hzp' := mem_ball.mp hzp
    have ht : r ≤ dist z p + dist z y := dist_triangle_left p y z
    linarith
  have hgrad (z : Point d) (hz : z ∈ lipCap (closure D) y s) :
      ‖gradVec u z‖ ≤ Q * V * δ * r ^ (-(d : ℝ)) * normLp 1 (volume.restrict D) F := by
    have h := (patch (adjoint A) hA' hAs' hAb' D n hclass .dirichlet y b ε 0 u hy hbR hε
      (zeroPatch hu.1 huhom huz)).2.2 0 (fun _ _ => rfl) |>.2 z hz
    simp only [sub_zero, norm_zero, mul_zero, add_zero] at h
    calc
      _ ≤ B * (b ^ (-1 + e) * normLp 2 (volume.restrict T) u) := by
        simpa only [e, sub_eq_add_neg, neg_div] using h
      _ ≤ Q * r ^ (-1 + e) * (V * δ * (r * r ^ e) * normLp 1 (volume.restrict D) F) := by
        rw [← hQscale, mul_assoc B]
        gcongr
      _ = _ := by
        have heq : r ^ (-1 + e) * r * r ^ e = r ^ (-(d : ℝ)) := by
          nth_rw 2 [← Real.rpow_one r]
          rw [← Real.rpow_add hr, ← Real.rpow_add hr]
          congr 1
          dsimp [e]
          ring
        calc
          _ = Q * V * δ * (r ^ (-1 + e) * r * r ^ e) * normLp 1 (volume.restrict D) F := by ring
          _ = _ := by rw [heq]
  have hu₂ := (hu.2.1 y s hs).1.1
  have hvnorm := (normRestrict (by simpa [expTwo] using huT)
    (Measure.restrict_mono (hSsub y) le_rfl)).trans hL₂
  have hvalue := capValue hD hconv hy hs hc (hvol y hy) hu.1 hu₂
    (by positivity : 0 ≤ Q * V * δ * r ^ (-(d : ℝ)) * normLp 1 (volume.restrict D) F) hgrad
  refine ⟨?_, (hgrad y ⟨hy, mem_ball_self hs⟩).trans ?_⟩
  · rw [show -(d : ℝ) / 2 = e from rfl, hJscale] at hvalue
    have he₁ : r ^ e * (r * r ^ e) = r ^ (1 - (d : ℝ)) := by
      nth_rw 2 [← Real.rpow_one r]
      rw [← Real.rpow_add hr, ← Real.rpow_add hr]
      congr 1
      dsimp [e]
      ring
    have he₂ : r ^ (-(d : ℝ)) * r = r ^ (1 - (d : ℝ)) := by
      nth_rw 2 [← Real.rpow_one r]
      rw [← Real.rpow_add hr]
      congr 1
      ring
    calc
      _ ≤ J * r ^ e * normLp 2 (volume.restrict (lipCap D y s)) u +
          Q * V * δ * r ^ (-(d : ℝ)) * normLp 1 (volume.restrict D) F * s := hvalue
      _ ≤ J * r ^ e * (V * δ * (r * r ^ e) * normLp 1 (volume.restrict D) F) +
          Q * V * δ * r ^ (-(d : ℝ)) * normLp 1 (volume.restrict D) F * r := by
        gcongr
        dsimp [s]
        linarith
      _ = (J + Q) * V * δ * r ^ (1 - (d : ℝ)) * normLp 1 (volume.restrict D) F := by
        calc
          _ = J * V * δ * (r ^ e * (r * r ^ e)) * normLp 1 (volume.restrict D) F +
              Q * V * δ * (r ^ (-(d : ℝ)) * r) * normLp 1 (volume.restrict D) F := by ring
          _ = _ := by rw [he₁, he₂]; ring
      _ ≤ _ := by
        have hle : (J + Q) * V ≤ C := le_add_of_nonneg_right (by positivity)
        gcongr
  · have hle : Q * V ≤ C := le_add_of_nonneg_left (by positivity)
    gcongr

end BoundaryLayers
