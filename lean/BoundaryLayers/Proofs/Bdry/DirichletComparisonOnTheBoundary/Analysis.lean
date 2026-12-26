/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Bdry.Comparison
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.Rescaling.Rescaling
public import BoundaryLayers.Statements.Found.Estimates
import BoundaryLayers.Proofs.Found.UnitBallWitnessAndSupportingCaps.Main
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import BoundaryLayers.Statements.Lip.Boundary
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Basic
public import BoundaryLayers.Defs.Bdry.Comparison
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Rescaling and subtracting the Dirichlet columns of AKMP L1034–1069
and L1157–1170. -/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers.DirichletComparison

variable {d m : ℕ}

public theorem nearAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set (Point d)} {u : Point d → F} (hu : SmoothNear S u) {x : Point d} (hx : x ∈ S) :
    ContDiffAt ℝ ∞ u x := by
  obtain ⟨T, hT, he, hd⟩ := hu
  exact (hd x (he hx)).contDiffAt (hT.mem_nhds (he hx))

public theorem nearSub {S : Set (Point d)} {u v : Field d m}
    (hu : SmoothNear S u) (hv : SmoothNear S v) : SmoothNear S (u - v) := by
  obtain ⟨U, hU, hUS, hdu⟩ := hu
  obtain ⟨V, hV, hVS, hdv⟩ := hv
  exact ⟨U ∩ V, hU.inter hV, fun _ h => ⟨hUS h, hVS h⟩,
    (hdu.mono inter_subset_left).sub (hdv.mono inter_subset_right)⟩

public theorem nearMono {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S T : Set (Point d)} {u : Point d → F} (hu : SmoothNear S u) (h : T ⊆ S) :
    SmoothNear T u := by
  obtain ⟨W, hW, hSW, hu⟩ := hu
  exact ⟨W, hW, h.trans hSW, hu⟩

public theorem nearGlobal {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : Point d → F} (hu : ContDiff ℝ ∞ u) (S : Set (Point d)) : SmoothNear S u :=
  ⟨univ, isOpen_univ, subset_univ _, hu.contDiffOn⟩

public theorem periodicJets {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} [Fintype ι] (f : ι → Point d → F) (hs : ∀ i, ContDiff ℝ ∞ (f i))
    (hp : ∀ i, Periodic (f i)) (N : ℕ) :
    ∃ B ≥ 0, ∀ i j, j ≤ N → ∀ x, ‖iteratedFDeriv ℝ j (f i) x‖ ≤ B := by
  classical
  let K : Set (Point d) := {x | ∀ i, x i ∈ Icc (0 : ℝ) 1}
  have hc : IsCompact K := by
    have he : K = (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)) ⁻¹'
        (univ.pi fun _ : Fin d => Icc (0 : ℝ) 1) := by
      ext y
      simp only [K, mem_ofPred_eq, mem_preimage, mem_univ_pi]
      rfl
    rw [he]
    exact (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).isCompact_preimage.mpr
      (isCompact_univ_pi fun _ => isCompact_Icc)
  have h (i : ι × Fin (N + 1)) : ∃ B ≥ (0 : ℝ), ∀ x,
      ‖iteratedFDeriv ℝ (i.2 : ℕ) (f i.1) x‖ ≤ B := by
    obtain ⟨B, hB⟩ := hc.bddAbove_image ((hs i.1).continuous_iteratedFDeriv (by simp)).norm.continuousOn
    refine ⟨max 0 B, le_max_left _ _, fun x => ?_⟩
    obtain ⟨y, hy, z, rfl⟩ := TorusCellRepresentative.proof d x
    have he : (fun t => f i.1 (t + lattice z)) = f i.1 := funext fun t => hp i.1 t z
    rw [← iteratedFDeriv_comp_add_right, he]
    exact (hB (mem_image_of_mem _ (fun k => Ico_subset_Icc_self (hy k)))).trans (le_max_right _ _)
  choose B hB hj using h
  refine ⟨∑ i, B i, Finset.sum_nonneg (fun i _ => hB i), fun i j hji x => ?_⟩
  let k : ι × Fin (N + 1) := (i, ⟨j, Nat.lt_succ_of_le hji⟩)
  exact (hj k x).trans (Finset.single_le_sum (fun t _ => hB t) (Finset.mem_univ k))

public theorem affineSmooth (k : Fin d) (β : Fin m) : ContDiff ℝ ∞ (affine k β) :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.smul (contDiff_const (c := basis β))

public theorem fastSmooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Point d → F} (hf : ContDiff ℝ ∞ f) (ε : ℝ) :
    ContDiff ℝ ∞ (fun x => f (ε⁻¹ • x)) :=
  hf.comp (contDiff_id.const_smul ε⁻¹)

private theorem fluxSmooth {A : Coeff d m}
    (hA : ∀ i j α β, ContDiff ℝ ∞ (fun x => A x i j α β))
    {S : Set (Point d)} (hS : IsOpen S) {u : Field d m} (hu : ContDiffOn ℝ ∞ u S)
    (i : Fin d) : ContDiffOn ℝ ∞ (flux A u i) S := by
  apply contDiffOn_piLp' 2
  intro α
  change ContDiffOn ℝ ∞ (fun x => ∑ j, ∑ β, A x i j α β * derivCoord j u x β) S
  refine ContDiffOn.sum fun j _ => ContDiffOn.sum fun β _ => (hA i j α β).contDiffOn.mul ?_
  have hd : ContDiffOn ℝ ∞ (derivCoord j u) S :=
    (hu.fderiv_of_isOpen hS (by simp)).clm_apply contDiffOn_const
  exact (EuclideanSpace.proj (𝕜 := ℝ) β).contDiff.comp_contDiffOn hd

private theorem affineCellEquation {A : Coeff d m} {χ : Corrector d m}
    (hA : SmoothCoefficients A) (hχ : IsCorrector A χ) {ε : ℝ} (he : 0 < ε)
    (k : Fin d) (β : Fin m) (x : Point d) :
    ellipticOp (oscillating A ε) (affineCell χ ε k β) x = 0 := by
  let f : Field d m := fun z => affine k β z + χ k β z
  have hf : ContDiff ℝ ∞ f := (affineSmooth k β).add (hχ k β).1
  have hscale : affineCell χ ε k β = fun y => ε • f (ε⁻¹ • y) := by
    funext y
    simp only [affineCell, f, affine, smul_add, PiLp.smul_apply, smul_eq_mul, smul_smul]
    rw [← mul_assoc, mul_inv_cancel₀ he.ne', one_mul]
  have hder {g : Field d m} (hg : ContDiff ℝ ∞ g) (i : Fin d) (y : Point d) :
      derivCoord i (fun z => g (ε⁻¹ • z)) y = ε⁻¹ • derivCoord i g (ε⁻¹ • y) := by
    simpa [cellDerivs] using (CellRescale.proof d g hg ε 0 he).2.1 [i] y
  have hgrad i y : derivCoord i (affineCell χ ε k β) y = derivCoord i f (ε⁻¹ • y) := by
    rw [hscale]
    unfold derivCoord
    rw [fderiv_fun_const_smul ((fastSmooth hf ε).differentiable (by simp) y), smul_apply]
    change ε • derivCoord i (fun z => f (ε⁻¹ • z)) y = derivCoord i f (ε⁻¹ • y)
    rw [hder hf, smul_smul, mul_inv_cancel₀ he.ne', one_smul]
  have hflux i : flux (oscillating A ε) (affineCell χ ε k β) i =
      fun y => flux A f i (ε⁻¹ • y) := by
    funext y
    simp only [flux, oscillating, hgrad]
  have hfs i : ContDiff ℝ ∞ (flux A f i) :=
    contDiffOn_univ.mp (fluxSmooth hA.2 isOpen_univ hf.contDiffOn i)
  have hop : ellipticOp (oscillating A ε) (affineCell χ ε k β) x =
      ε⁻¹ • ellipticOp A f (ε⁻¹ • x) := by
    simp only [ellipticOp, hflux, hder (hfs _), Finset.smul_sum, smul_neg]
  rw [hop, (hχ k β).2.2.2.2, smul_zero]

private theorem equationSub {S : Set (Point d)} {A : Coeff d m}
    (hA : ∀ i j α β, ContDiff ℝ ∞ (fun x => A x i j α β))
    {u v : Field d m} (hu : SmoothNear S u) (hv : SmoothNear S v)
    {x : Point d} (hx : x ∈ S) :
    ellipticOp A (u - v) x = ellipticOp A u x - ellipticOp A v x := by
  obtain ⟨U, hU, hUS, hdu⟩ := hu
  obtain ⟨V, hV, hVS, hdv⟩ := hv
  have hgrad i : flux A (u - v) i =ᶠ[𝓝 x] flux A u i - flux A v i := by
    filter_upwards [(hU.inter hV).mem_nhds ⟨hUS hx, hVS hx⟩] with y hy
    have h₁ := ((hdu y hy.1).contDiffAt (hU.mem_nhds hy.1)).differentiableAt (by simp)
    have h₂ := ((hdv y hy.2).contDiffAt (hV.mem_nhds hy.2)).differentiableAt (by simp)
    ext α
    simp only [flux, vec, PiLp.toLp_apply, derivCoord, fderiv_sub h₁ h₂, sub_apply, Pi.sub_apply,
      PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have hd i : fderiv ℝ (flux A (u - v) i) x =
      fderiv ℝ (flux A u i) x - fderiv ℝ (flux A v i) x := by
    rw [(hgrad i).fderiv_eq, fderiv_sub
      ((((fluxSmooth hA hU hdu i) x (hUS hx)).contDiffAt (hU.mem_nhds (hUS hx))).differentiableAt (by simp))
      ((((fluxSmooth hA hV hdv i) x (hVS hx)).contDiffAt (hV.mem_nhds (hVS hx))).differentiableAt (by simp))]
  simp only [ellipticOp, derivCoord, hd, sub_apply, Finset.sum_sub_distrib]
  abel

public theorem affineCellSmooth {A : Coeff d m} {χ : Corrector d m} (hχ : IsCorrector A χ)
    (ε : ℝ) (k : Fin d) (β : Fin m) : ContDiff ℝ ∞ (affineCell χ ε k β) :=
  (affineSmooth k β).add ((fastSmooth (hχ k β).1 ε).const_smul ε)

public theorem columnDifference {Ω : Domain d} {A : Coeff d m} {H : Tensor d m}
    {χ U : Corrector d m} {ε : ℝ} (hε : 0 < ε)
    (hA : SmoothCoefficients A) (hχ : IsCorrector A χ)
    (hU : IsBdryCorrector Ω .dirichlet A H χ ε U) (k : Fin d) (β : Fin m)
    {v : Field d m} (hv : SmoothNear (closure Ω.interior) v)
    (hveq : EqOn (ellipticOp (oscillating A ε) v) 0 Ω.interior) :
    let g : Field d m := fun x => (-ε) • χ k β (ε⁻¹ • x) - v x
    ClassicalDirichlet Ω (oscillating A ε) g (bdryRemainder χ U ε k β - v) := by
  let u := bdryRemainder χ U ε k β
  have hac := nearGlobal (affineCellSmooth hχ ε k β) (closure Ω.interior)
  have hu : SmoothNear (closure Ω.interior) u := nearSub (hU k β).1 hac
  have hs (i j : Fin d) (α γ : Fin m) : ContDiff ℝ ∞
      (fun x => oscillating A ε x i j α γ) := fastSmooth (hA.2 i j α γ) ε
  refine ⟨nearSub hu hv, fun x hx => ?_, fun x hx => ?_⟩
  · change ellipticOp (oscillating A ε) (u - v) x = 0
    rw [equationSub hs hu hv (subset_closure hx), hveq hx, Pi.zero_apply, sub_zero,
      show u = U k β - affineCell χ ε k β from rfl,
      equationSub hs (hU k β).1 hac (subset_closure hx), (hU k β).2.1 hx,
      affineCellEquation hA hχ hε, Pi.zero_apply, sub_self]
  · have htrace : U k β x = affine k β x := (hU k β).2.2.1 hx
    change u x - v x = (-ε) • χ k β (ε⁻¹ • x) - v x
    rw [show u x = U k β x - affineCell χ ε k β x from rfl, affineCell, htrace, neg_smul]
    abel

end BoundaryLayers.DirichletComparison


/-! Microscopic Dirichlet cap estimate, AKMP L1170–1174 and L1298–1324,
using the fixed-scale smooth estimate on a cap of radius ε. -/

open Set Metric MeasureTheory
open scoped ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.DirichletComparison

variable {d m : ℕ}

public theorem microscopicGradient (hlocal : LocalSmoothEstimate.Stmt)
    (Ω : Domain d) (hd : 2 ≤ d) {ell B : ℝ} (hell : 0 < ell) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ (q : Point d) (ε : ℝ) (A : Coeff d m) (g u : Field d m)
      (K T : ℝ), q ∈ boundary Ω → 0 < ε → ε ≤ 1 → 0 ≤ K → 0 ≤ T →
      Elliptic ell A → SmoothCoeffNear (closure Ω.interior ∩ ball q ε) A →
      ScaledCoeffBound (1 + d + 5) ε (closure Ω.interior ∩ ball q ε) B A →
      SmoothNear (closure Ω.interior) u →
      SmoothPatch Ω.interior q ε g →
      ScaledDerivBound (1 + d + 5) ε (closure Ω.interior ∩ ball q ε) T g →
      EqOn (ellipticOp A u) 0 Ω.interior → EqOn u g (boundary Ω ∩ ball q ε) →
      (∀ x ∈ Ω.interior ∩ ball q ε, ‖u x‖ ≤ K) →
      ε * ‖fderiv ℝ u q‖ ≤ C * (K + T) := by
  obtain ⟨C, hC, hl⟩ := hlocal (m := m) Ω 1 hd ell B hell hB
  obtain ⟨_, _, V, hV, hvol⟩ := DomainCapVolume.proof Ω hd
  have hc : InDomainClass Ω Ω.interior Ω.normal :=
    .inl ⟨1, le_rfl, 0, by simp [dilatedDomain], by simp [EqOn]⟩
  obtain ⟨ρ, hρ, he, _⟩ := Ω.definingFunction
  have ho : IsOpen Ω.interior := by rw [he]; exact isOpen_lt hρ.continuous continuous_const
  refine ⟨C * (1 + V ^ (1 / 2 : ℝ)), by positivity, ?_⟩
  intro q ε A g u K T hq hε hε₁ hK hT hE hA hAb hu hg hgb heq hbc hval
  have hr : ε ≤ 2 := hε₁.trans (by norm_num)
  have hq' := frontier_subset_closure hq
  obtain ⟨U, hU, huS, huD⟩ := hu
  obtain ⟨huLp, huest⟩ := hl Ω.interior Ω.normal hc .dirichlet q ε A 0 g u 0 T
    hq' hε (.inl hr) hE le_rfl hT hA hAb
    ⟨U, hU, (closure_mono inter_subset_left).trans huS, huD⟩
    ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩ hg
    (by intro n _ y _; simp) hgb (heq.mono inter_subset_left) hbc
  let μ := volume.restrict (Ω.interior ∩ ball q ε)
  have ha : ∀ᵐ x ∂μ, ‖u x‖ ≤ K :=
    (ae_restrict_mem (ho.measurableSet.inter isOpen_ball.measurableSet)).mono hval
  have hel := eLpNorm_le_of_ae_bound (p := 2) huLp.aestronglyMeasurable ha
  rw [Measure.restrict_apply_univ,
    show (2 : ℝ≥0∞).toReal⁻¹ = 1 / 2 by norm_num] at hel
  have hcap := (hvol Ω.interior Ω.normal hc q hq' ε hε (.inl hr)).2
  have hLp : eLpNorm u 2 μ ≤ (ENNReal.ofReal (V * ε ^ d)) ^ (1 / 2 : ℝ) * ENNReal.ofReal K :=
    hel.trans (mul_le_mul' (ENNReal.rpow_le_rpow hcap (by norm_num)) le_rfl)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)] at hLp
  have hL₂ : normLp 2 μ u ≤ (V * ε ^ d) ^ (1 / 2 : ℝ) * K := by
    simpa [normLp, exponent, lpNorm, huLp.aestronglyMeasurable] using
      ENNReal.toReal_le_of_le_ofReal (by positivity) hLp
  have hscaled : ε ^ (-(d : ℝ) / 2) * normLp 2 μ u ≤ V ^ (1 / 2 : ℝ) * K := by
    calc
      _ ≤ ε ^ (-(d : ℝ) / 2) * ((V * ε ^ d) ^ (1 / 2 : ℝ) * K) :=
        mul_le_mul_of_nonneg_left hL₂ (by positivity)
      _ = _ := by
        rw [Real.mul_rpow hV.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hε.le]
        have he : ε ^ (-(d : ℝ) / 2) * ε ^ ((d : ℝ) * (1 / 2)) = 1 := by
          rw [← Real.rpow_add hε, show -(d : ℝ) / 2 + d * (1 / 2) = 0 by ring, Real.rpow_zero]
        linear_combination V ^ (1 / 2 : ℝ) * K * he
  have hpoint := huest 1 le_rfl q ⟨hq', mem_ball_self (by positivity)⟩
  simp only [pow_one, norm_iteratedFDeriv_one, mul_zero, add_zero] at hpoint
  calc
    _ ≤ C * (ε ^ (-(d : ℝ) / 2) * normLp 2 μ u + T) := hpoint
    _ ≤ C * (V ^ (1 / 2 : ℝ) * K + T) := by
      exact mul_le_mul_of_nonneg_left (show _ + T ≤ _ + T by gcongr) hC.le
    _ ≤ C * ((1 + V ^ (1 / 2 : ℝ)) * (K + T)) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      nlinarith [mul_nonneg (Real.rpow_nonneg hV.le (1 / 2 : ℝ)) hT]
    _ = _ := by ring

end BoundaryLayers.DirichletComparison


/-! The square-root split of the weighted Dirichlet trace, AKMP L1175–1296.
Surface-ball growth replaces the coordinate integrations in the paper. -/

open Set Filter Metric MeasureTheory
open scoped ENNReal Topology

noncomputable section

namespace BoundaryLayers.DirichletComparison

private theorem dyadicCover {t a : ℝ} (ht : 0 < t) (ha : 0 < a) :
    (t < a → ∃ j : ℕ, a / 2 ^ (j + 1) ≤ t ∧ t < a / 2 ^ j) ∧
    (a ≤ t → ∃ j : ℕ, a * 2 ^ j ≤ t ∧ t < a * 2 ^ (j + 1)) := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (a / t) (by norm_num : (1 : ℝ) < 2)
    have h' : ∃ k : ℕ, a / 2 ^ k ≤ t := ⟨k, (div_le_iff₀ (by positivity)).mpr
      (by simpa [mul_comm] using ((div_lt_iff₀ ht).mp hk).le)⟩
    have hp := Nat.find_spec h'
    have hn : Nat.find h' ≠ 0 := fun e => h.not_ge (by simpa [e] using hp)
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hn
    refine ⟨j, by simpa [hj] using hp, lt_of_not_ge (Nat.find_min h' ?_)⟩
    omega
  · intro h
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (t / a) (by norm_num : (1 : ℝ) < 2)
    have h' : ∃ j : ℕ, t < a * 2 ^ (j + 1) :=
      ⟨k, ((div_lt_iff₀ ha).mp hk).trans (by rw [pow_succ]; nlinarith [show 0 < a * 2 ^ k by positivity])⟩
    refine ⟨Nat.find h', ?_, Nat.find_spec h'⟩
    cases he : Nat.find h' with
    | zero => simpa using h
    | succ j => exact le_of_not_gt (Nat.find_min h' (by omega : j < Nat.find h'))

private theorem ringIntegral {d : ℕ} {μ : Measure (Point d)} {x : Point d}
    {S a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hball : ∀ r > 0, μ (ball x r) ≤ ENNReal.ofReal (S * r ^ (d - 1)))
    {w : Point d → ℝ}
    (hw : ∀ y, a ≤ dist x y → w y ≤ B) :
    (∫⁻ y in {y | a ≤ dist x y ∧ dist x y < 2 * a}, ENNReal.ofReal (w y) ∂μ) ≤
      ENNReal.ofReal (B * (S * (2 * a) ^ (d - 1))) := by
  let T : Set (Point d) := {y | a ≤ dist x y ∧ dist x y < 2 * a}
  have hT : MeasurableSet T :=
    (measurableSet_le measurable_const (continuous_const.dist continuous_id).measurable).inter
      (measurableSet_lt (continuous_const.dist continuous_id).measurable measurable_const)
  calc
    _ ≤ ∫⁻ _ in T, ENNReal.ofReal B ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hT] with y hy
      exact ENNReal.ofReal_le_ofReal (hw y hy.1)
    _ = ENNReal.ofReal B * μ T := by rw [lintegral_const, Measure.restrict_apply_univ]
    _ ≤ ENNReal.ofReal B * ENNReal.ofReal (S * (2 * a) ^ (d - 1)) := by
      gcongr
      exact (measure_mono (fun y hy => mem_ball.mpr (by rw [dist_comm]; exact hy.2))).trans
        (hball _ (by positivity))
    _ = _ := (ENNReal.ofReal_mul hB).symm

/-- The unweighted part of the Poisson integral has size at most a constant
times the square root of the scale. -/
public theorem splitTraceIntegral {d : ℕ} (hd : 2 ≤ d) {μ : Measure (Point d)} {x : Point d}
    {S R : ℝ} (hS : 0 ≤ S) (hR : 0 < R)
    (hball : ∀ r > 0, μ (ball x r) ≤ ENNReal.ofReal (S * r ^ (d - 1)))
    (hpos : ∀ᵐ y ∂μ, 0 < dist x y)
    (hw : Integrable (fun y => (dist x y) ^ (-(d : ℝ))) μ) :
    let w := fun y => (dist x y) ^ (-(d : ℝ)) * min (R ^ 2) (dist x y ^ 2)
    Integrable w μ ∧ (∫ y, w y ∂μ) ≤ 4 * S * 2 ^ (d - 1) * R := by
  dsimp only
  let w : Point d → ℝ := fun y => (dist x y) ^ (-(d : ℝ)) * min (R ^ 2) (dist x y ^ 2)
  have hw₀ (y) : 0 ≤ w y := by dsimp [w]; positivity
  have hwi : Integrable w μ := by
    apply (hw.mul_const (R ^ 2)).mono'
    · exact (((continuous_const.dist continuous_id).measurable.pow_const (-(d : ℝ))).mul
        (measurable_const.min ((continuous_const.dist continuous_id).measurable.pow_const (2 : ℕ)))).aestronglyMeasurable
    · exact .of_forall fun y => by
        rw [Real.norm_of_nonneg (hw₀ y)]
        exact mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.rpow_nonneg dist_nonneg _)
  refine ⟨hwi, ?_⟩
  let C := S * 2 ^ (d - 1) * R
  let small (j : ℕ) := R / 2 ^ (j + 1)
  let large (j : ℕ) := R * 2 ^ j
  let T (a : ℝ) := {y : Point d | a ≤ dist x y ∧ dist x y < 2 * a}
  let W := fun y => ENNReal.ofReal (w y)
  have hnear (j : ℕ) : (∫⁻ y in T (small j), W y ∂μ) ≤
      ENNReal.ofReal (C * (1 / 2 : ℝ) ^ j) := by
    let a := small j
    have ha : 0 < a := by dsimp [a, small]; positivity
    apply (ringIntegral ha (B := (a ^ (d - 2))⁻¹) (by positivity) hball ?_).trans
    · have he : a ^ (d - 1) = a ^ (d - 2) * a := by
        conv_lhs => rw [show d - 1 = (d - 2) + 1 by omega, pow_succ]
      rw [mul_pow, he, show (a ^ (d - 2))⁻¹ * (S * (2 ^ (d - 1) * (a ^ (d - 2) * a))) =
        S * 2 ^ (d - 1) * a by field_simp]
      apply ENNReal.ofReal_le_ofReal
      rw [div_pow, one_pow]
      have hsl : a ≤ R / 2 ^ j := by
        dsimp [a, small]
        apply div_le_div_of_nonneg_left hR.le (by positivity)
        rw [pow_succ]
        linarith [show 0 ≤ (2 : ℝ) ^ j by positivity]
      calc
        _ ≤ S * 2 ^ (d - 1) * (R / 2 ^ j) := by gcongr
        _ = _ := by unfold C; ring
    · intro y hy
      let t := dist x y
      have ht : 0 < t := ha.trans_le hy
      have he : t ^ d = t ^ (d - 2) * t ^ 2 := by
        conv_lhs => rw [show d = (d - 2) + 2 by omega, pow_add]
      calc
        w y ≤ t ^ (-(d : ℝ)) * t ^ 2 :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.rpow_nonneg ht.le _)
        _ = (t ^ (d - 2))⁻¹ := by
          rw [Real.rpow_neg ht.le, Real.rpow_natCast, he]
          field_simp
        _ ≤ _ := inv_anti₀ (by positivity) (pow_le_pow_left₀ ha.le hy _)
  have hfar (j : ℕ) : (∫⁻ y in T (large j), W y ∂μ) ≤
      ENNReal.ofReal (C * (1 / 2 : ℝ) ^ j) := by
    let a := large j
    have ha : 0 < a := by dsimp [a, large]; positivity
    apply (ringIntegral ha (B := (a ^ d)⁻¹ * R ^ 2) (by positivity) hball ?_).trans
    · have he : a ^ d = a ^ (d - 1) * a := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
      apply ENNReal.ofReal_le_ofReal
      rw [he, mul_pow (2 : ℝ) a, div_pow, one_pow]
      have hprod : (a ^ (d - 1) * a)⁻¹ * R ^ 2 * (S * (2 ^ (d - 1) * a ^ (d - 1))) =
          S * 2 ^ (d - 1) * (R ^ 2 / a) := by field_simp
      rw [hprod]
      dsimp [a, large, C]
      apply le_of_eq
      field_simp
    · intro y hy
      dsimp [w]
      refine (mul_le_mul_of_nonneg_left (min_le_left _ _)
        (Real.rpow_nonneg dist_nonneg _)).trans ?_
      rw [← Real.rpow_natCast a d, ← Real.rpow_neg ha.le]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos ha hy (neg_nonpos.mpr (Nat.cast_nonneg _))) (sq_nonneg R)
  let U := ⋃ j, T (small j)
  let V := ⋃ j, T (large j)
  have hcover : ∀ᵐ y ∂μ, y ∈ U ∪ V := by
    filter_upwards [hpos] with y hy
    obtain ⟨hn, hf⟩ := dyadicCover hy hR
    by_cases h : dist x y < R
    · obtain ⟨j, hj, hj'⟩ := hn h
      left
      refine mem_iUnion.mpr ⟨j, hj, ?_⟩
      change dist x y < 2 * (R / 2 ^ (j + 1))
      rw [pow_succ, show 2 * (R / (2 ^ j * 2)) = R / 2 ^ j by ring]
      exact hj'
    · obtain ⟨j, hj, hj'⟩ := hf (le_of_not_gt h)
      right
      refine mem_iUnion.mpr ⟨j, hj, ?_⟩
      change dist x y < 2 * (R * 2 ^ j)
      rw [pow_succ] at hj'
      convert hj' using 1; ring
  have hsum : (∑' j : ℕ, ENNReal.ofReal (C * (1 / 2 : ℝ) ^ j)) =
      ENNReal.ofReal (2 * C) := by
    have hC : 0 ≤ C := by dsimp [C]; positivity
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C),
      tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    congr 1
    ring
  have hbound : (∫⁻ y, W y ∂μ) ≤ ENNReal.ofReal (4 * C) := by
    calc
      _ = ∫⁻ y in U ∪ V, W y ∂μ := by
        rw [Measure.restrict_eq_self_of_ae_mem hcover]
      _ ≤ (∫⁻ y in U, W y ∂μ) + ∫⁻ y in V, W y ∂μ := lintegral_union_le _ _ _
      _ ≤ (∑' j, ∫⁻ y in T (small j), W y ∂μ) +
          ∑' j, ∫⁻ y in T (large j), W y ∂μ :=
        add_le_add (lintegral_iUnion_le _ _) (lintegral_iUnion_le _ _)
      _ ≤ ENNReal.ofReal (2 * C) + ENNReal.ofReal (2 * C) := by
        rw [← hsum]
        exact add_le_add (ENNReal.tsum_le_tsum hnear) (ENNReal.tsum_le_tsum hfar)
      _ = _ := by
        have hC : 0 ≤ C := by dsimp [C]; positivity
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  have hi := integral_eq_lintegral_of_nonneg_ae (.of_forall hw₀) hwi.aestronglyMeasurable
  rw [hi]
  convert ENNReal.toReal_le_of_le_ofReal (show 0 ≤ 4 * C by dsimp [C]; positivity) hbound using 1
  dsimp [C]
  ring

private theorem minDistBound {a r X Y Z : ℝ} (ha : 0 ≤ a) (_hr : 0 ≤ r)
    (hX : X ≤ 2 * r) (ht : Z ≤ X + Y) (hZ : 0 ≤ Z := by positivity)
    (_hY : 0 ≤ Y := by positivity) :
    min a (Z ^ 2) ≤ 8 * r ^ 2 + 2 * min a (Y ^ 2) := by
  by_cases h : a ≤ Y ^ 2
  · rw [min_eq_left h]
    linarith [min_le_left a (Z ^ 2), sq_nonneg r]
  · rw [min_eq_right (le_of_not_ge h)]
    have hb : Z ≤ 2 * r + Y := ht.trans (by linarith only [hX])
    exact (min_le_right _ _).trans ((pow_le_pow_left₀ hZ hb 2).trans
      (by nlinarith [sq_nonneg (2 * r - Y)]))

public theorem capValue {d m : ℕ} (hd : 2 ≤ d) {Ω : Domain d}
    {g u : Field d m} {C S B : ℝ}
    (hC : 0 ≤ C) (hS : 0 ≤ S) (hB : 0 ≤ B)
    (hball : ∀ (x : Point d) r, 0 < r → surface Ω (ball x r) ≤
      ENNReal.ofReal (S * r ^ (d - 1)))
    {ε r : ℝ} (hε : 0 < ε) {p q : Point d} (hq : q ∈ boundary Ω)
    (hqr : q ∈ ball p r) (her : ε ≤ r)
    (hg : ∀ y ∈ boundary Ω, ‖g y‖ ≤ B * min ε (dist p y ^ 2))
    (hu : ∀ x ∈ Ω.interior,
      let δ := infDist x (boundary Ω)
      let w := fun y : Point d => (dist x y) ^ (-(d : ℝ))
      Integrable (fun y => δ * w y) (surface Ω) ∧
      (∫ y, δ * w y ∂surface Ω) ≤ C ∧
      Integrable (fun y => δ * w y * ‖g y‖) (surface Ω) ∧
      ‖u x‖ ≤ C * (∫ y, δ * w y * ‖g y‖ ∂surface Ω)) :
    ∀ x ∈ Ω.interior ∩ ball q ε, ‖u x‖ ≤
      C * (8 * B * C * r ^ 2 + 8 * B * S * 2 ^ (d - 1) * (ε * Real.sqrt ε)) := by
  intro x hx
  let δ := infDist x (boundary Ω)
  let w := fun y : Point d => (dist x y) ^ (-(d : ℝ))
  have hδ : 0 < δ := (isClosed_frontier.notMem_iff_infDist_pos ⟨q, hq⟩).mp
    (disjoint_left.mp (disjoint_interior_frontier (s := Ω.interior)) (by
      obtain ⟨ρ, hρ, he, _⟩ := Ω.definingFunction
      have ho : IsOpen Ω.interior := by rw [he]; exact isOpen_lt hρ.continuous continuous_const
      simpa [ho.interior_eq] using hx.1))
  have hδle : δ ≤ ε := (infDist_le_dist_of_mem hq).trans (mem_ball.mp hx.2).le
  have hxr : dist x p ≤ 2 * r :=
    (dist_triangle x q p).trans (by linarith [mem_ball.mp hx.2, mem_ball.mp hqr])
  have hr : 0 ≤ r := hε.le.trans her
  obtain ⟨hδw, hmass, hgw, hval⟩ := hu x hx.1
  change Integrable (fun y => δ * w y) (surface Ω) at hδw
  have hw : Integrable w (surface Ω) := by
    refine (hδw.const_mul δ⁻¹).congr (.of_forall fun y => ?_)
    change δ⁻¹ * (δ * w y) = w y
    rw [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul]
  let R := Real.sqrt ε
  have hR : 0 < R := Real.sqrt_pos.2 hε
  have hRR : R ^ 2 = ε := Real.sq_sqrt hε.le
  have hae : ∀ᵐ y ∂surface Ω, y ∈ boundary Ω := ae_restrict_mem isClosed_frontier.measurableSet
  obtain ⟨hi, hbound⟩ := splitTraceIntegral hd hS hR (hball x)
    (hae.mono fun y hy => hδ.trans_le (infDist_le_dist_of_mem hy)) hw
  change Integrable (fun y => w y * min (R ^ 2) (dist x y ^ 2)) (surface Ω) at hi
  have hmajor (y) (hy : y ∈ boundary Ω) :
      δ * w y * ‖g y‖ ≤ (8 * B * r ^ 2) * (δ * w y) +
        (2 * B * δ) * (w y * min (R ^ 2) (dist x y ^ 2)) := by
    have hh := minDistBound hε.le hr hxr (by simpa only [dist_comm p x] using dist_triangle p x y) dist_nonneg dist_nonneg
    rw [hRR]
    have hmul : 0 ≤ δ * w y := mul_nonneg hδ.le (Real.rpow_nonneg dist_nonneg _)
    calc
      _ ≤ δ * w y * (B * min ε (dist p y ^ 2)) := mul_le_mul_of_nonneg_left (hg y hy) hmul
      _ ≤ δ * w y * (B * (8 * r ^ 2 + 2 * min ε (dist x y ^ 2))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hB) hmul
      _ = _ := by ring
  have hwi := integral_mono_ae hgw
    ((hδw.const_mul (8 * B * r ^ 2)).add (hi.const_mul (2 * B * δ)))
    (hae.mono hmajor)
  change (∫ y, δ * w y ∂surface Ω) ≤ C at hmass
  simp only [Pi.add_apply] at hwi
  rw [integral_add (hδw.const_mul _) (hi.const_mul _)] at hwi
  have h₁ : (∫ y, (8 * B * r ^ 2) * (δ * w y) ∂surface Ω) ≤ (8 * B * r ^ 2) * C := by
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hmass (by positivity)
  have h₂ : (∫ y, (2 * B * δ) * (w y * min (R ^ 2) (dist x y ^ 2)) ∂surface Ω) ≤
      (2 * B * δ) * (4 * S * 2 ^ (d - 1) * R) := by
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hbound (by positivity)
  refine hval.trans (mul_le_mul_of_nonneg_left (hwi.trans ?_) hC)
  calc
    _ ≤ (8 * B * r ^ 2) * C + (2 * B * δ) * (4 * S * 2 ^ (d - 1) * R) := add_le_add h₁ h₂
    _ ≤ (8 * B * r ^ 2) * C + (2 * B * ε) * (4 * S * 2 ^ (d - 1) * R) := by
      gcongr
    _ = _ := by dsimp [R]; ring

end BoundaryLayers.DirichletComparison


/-! Stability of the two normal contractions in AKMP L1030–1043 and
L1073–1084. -/

open Set Metric
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers.DirichletComparison

variable {d m : ℕ}

public theorem normalLipschitz (Ω : Domain d) :
    ∃ B ≥ (0 : ℝ), ∀ x ∈ boundary Ω, ∀ y ∈ boundary Ω,
      ‖Ω.normal x - Ω.normal y‖ ≤ B * dist x y := by
  have hc : IsCompact (boundary Ω) :=
    (isCompact_iff_isClosed_bounded.mpr ⟨isClosed_frontier,
      Ω.bounded.closure.subset frontier_subset_closure⟩)
  obtain ⟨S, hS, hh, hs⟩ := Ω.smoothNormal
  have hloc : LocallyLipschitzOn (boundary Ω) Ω.normal := by
    intro x hx
    have hd := (hs x (hh hx)).contDiffAt (hS.mem_nhds (hh hx))
    obtain ⟨L, T, hT, hL⟩ := (hd.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).exists_lipschitzOnWith
    exact ⟨L, T, mem_nhdsWithin_of_mem_nhds hT, hL⟩
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc hloc
  exact ⟨L, L.coe_nonneg, fun x hx y hy => by simpa [dist_eq_norm] using hL.dist_le_mul x hx y hy⟩

public theorem fderivCoordBound (u : Field d m) (x : Point d) (j : Fin d) (α : Fin m) :
    |derivCoord j u x α| ≤ ‖fderiv ℝ u x‖ := by
  refine (PiLp.norm_apply_le (p := 2) (derivCoord j u x) α).trans ?_
  simpa [derivCoord, basis] using (fderiv ℝ u x).le_opNorm (basis j)

public theorem fderivCoordSubBound (u v : Field d m) (x y : Point d) (j : Fin d) (α : Fin m) :
    |derivCoord j u x α - derivCoord j v y α| ≤ ‖fderiv ℝ u x - fderiv ℝ v y‖ := by
  let L := fderiv ℝ u x - fderiv ℝ v y
  calc
    _ ≤ ‖L (basis j)‖ := PiLp.norm_apply_le (p := 2) _ α
    _ ≤ _ := by simpa [basis] using L.le_opNorm (basis j)

private theorem mulDiff {x y u v B T C S : ℝ}
    (hx : |x| ≤ B) (hy : |v| ≤ C) (h₁ : |x - u| ≤ T) (h₂ : |y - v| ≤ S) :
    |x * y - u * v| ≤ B * S + T * C := by
  rw [show x * y - u * v = x * (y - v) + (x - u) * v by ring]
  exact (abs_add_le _ _).trans (by
    simp only [abs_mul]
    exact add_le_add (mul_le_mul hx h₂ (abs_nonneg _) ((abs_nonneg _).trans hx))
      (mul_le_mul h₁ hy (abs_nonneg _) ((abs_nonneg _).trans h₁)))

private theorem factorCoord (A : Coeff d m) (U : Corrector d m) (n : Point d)
    (β α : Fin m) (x : Point d) :
    bdryNormalFactor A U n β x α =
      ∑ k, ∑ i, ∑ j, ∑ γ, n k * n i * A x i j α γ * derivCoord j (U k β) x γ := by
  simp only [bdryNormalFactor, conormal, flux, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    vec, Finset.mul_sum]
  apply Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  apply Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun γ _ => ?_
  ring

public theorem factorDiff {A : Coeff d m} {U W : Corrector d m}
    {x y n v : Point d} {β : Fin m} {B T : ℝ} (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hn : ∀ k, |n k| ≤ B) (hv : ∀ k, |v k| ≤ B) (hnv : ∀ k, |n k - v k| ≤ T)
    (hAx : ∀ i j α γ, |A x i j α γ| ≤ B) (hAy : ∀ i j α γ, |A y i j α γ| ≤ B)
    (hAxy : ∀ i j α γ, |A x i j α γ - A y i j α γ| ≤ T)
    (_hU : ∀ k j γ, |derivCoord j (U k β) x γ| ≤ B)
    (hW : ∀ k j γ, |derivCoord j (W k β) y γ| ≤ B)
    (hUW : ∀ k j γ, |derivCoord j (U k β) x γ - derivCoord j (W k β) y γ| ≤ T) :
    ‖bdryNormalFactor A U n β x - bdryNormalFactor A W v β y‖ ≤
      Real.sqrt (m : ℝ) * ((d : ℝ) ^ 3 * m * (4 * B ^ 3 * T)) := by
  let Z := (d : ℝ) ^ 3 * m * (4 * B ^ 3 * T)
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hcoord (α : Fin m) :
      |(bdryNormalFactor A U n β x - bdryNormalFactor A W v β y) α| ≤ Z := by
    simp only [PiLp.sub_apply, factorCoord, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin d, ∑ _ : Fin d, ∑ _ : Fin d, ∑ _ : Fin m, 4 * B ^ 3 * T := by
        refine Finset.sum_le_sum fun k _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun γ _ => ?_
        have hprod := mulDiff (hn k) (hv i) (hnv k) (hnv i)
        have hnx : |n k * n i| ≤ B * B := by rw [abs_mul]; gcongr <;> [exact hn k; exact hn i]
        have hprod' := mulDiff hnx (hAy i j α γ) hprod (hAxy i j α γ)
        have hnx' : |n k * n i * A x i j α γ| ≤ B * B * B := by
          rw [abs_mul]
          exact mul_le_mul hnx (hAx i j α γ) (abs_nonneg _) (mul_nonneg hB hB)
        exact (mulDiff hnx' (hW k j γ) hprod' (hUW k j γ)).trans_eq (by ring)
      _ = _ := by simp [Z, nsmul_eq_mul]; ring
  change _ ≤ Real.sqrt (m : ℝ) * Z
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq hZ, ← Real.sqrt_mul (Nat.cast_nonneg m)]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _ : Fin m, Z ^ 2 := Finset.sum_le_sum fun α _ => by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hcoord α) 2
    _ = _ := by simp [nsmul_eq_mul]

end BoundaryLayers.DirichletComparison
