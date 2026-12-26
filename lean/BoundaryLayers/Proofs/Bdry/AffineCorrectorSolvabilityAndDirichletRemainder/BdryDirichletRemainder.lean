/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Bdry.Correctors
public import BoundaryLayers.Statements.Found.Estimates
public import BoundaryLayers.Statements.Lip.Boundary
import BoundaryLayers.Proofs.Cell.Rescaling.Rescaling
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Found.UnitBallWitnessAndSupportingCaps.Main
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem affine_smooth (k : Fin d) (β : Fin m) : ContDiff ℝ ∞ (affine k β) :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.smul (contDiff_const (c := basis β))

private theorem fast_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point d → E} (hf : ContDiff ℝ ∞ f) (ε : ℝ) :
    ContDiff ℝ ∞ (fun x => f (ε⁻¹ • x)) :=
  hf.comp (contDiff_id.const_smul ε⁻¹)

private theorem affineCell_eq_scaled (χ : Corrector d m) {ε : ℝ} (hε : 0 < ε)
    (k : Fin d) (β : Fin m) :
    affineCell χ ε k β = fun x => ε • (affine k β (ε⁻¹ • x) + χ k β (ε⁻¹ • x)) := by
  funext x
  simp only [affineCell, affine, smul_add, PiLp.smul_apply, smul_eq_mul, smul_smul]
  rw [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]

private theorem fast_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point d → E} (hf : ContDiff ℝ ∞ f) {ε : ℝ} (hε : 0 < ε)
    (i : Fin d) (x : Point d) :
    derivCoord i (fun y => f (ε⁻¹ • y)) x = ε⁻¹ • derivCoord i f (ε⁻¹ • x) := by
  have h := (CellRescale.proof d f hf ε 0 hε).2.1 [i] x
  simpa [cellDerivs] using h

private theorem flux_contDiffOn {S : Set (Point d)} (hS : IsOpen S) {A : Coeff d m}
    (hA : ∀ i j α β, ContDiff ℝ ∞ (fun x => A x i j α β))
    {u : Field d m} (hu : ContDiffOn ℝ ∞ u S) (i : Fin d) :
    ContDiffOn ℝ ∞ (flux A u i) S := by
  apply contDiffOn_piLp' 2
  intro α
  change ContDiffOn ℝ ∞ (fun x => ∑ j, ∑ β, A x i j α β * derivCoord j u x β) S
  refine ContDiffOn.sum fun j _ => ContDiffOn.sum fun β _ => (hA i j α β).contDiffOn.mul ?_
  have hderiv : ContDiffOn ℝ ∞ (derivCoord j u) S :=
    (hu.fderiv_of_isOpen hS (by simp)).clm_apply contDiffOn_const
  exact (EuclideanSpace.proj (𝕜 := ℝ) β).contDiff.comp_contDiffOn hderiv

private theorem affineCell_homogeneous {A : Coeff d m} (hA : SmoothCoefficients A)
    {χ : Corrector d m} (hχ : IsCorrector A χ) {ε : ℝ} (hε : 0 < ε)
    (k : Fin d) (β : Fin m) (x : Point d) :
    ellipticOp (oscillating A ε) (affineCell χ ε k β) x = 0 := by
  let v : Field d m := fun y => affine k β y + χ k β y
  have hv : ContDiff ℝ ∞ v := (affine_smooth k β).add (hχ k β).1
  have hgrad i y : derivCoord i (affineCell χ ε k β) y = derivCoord i v (ε⁻¹ • y) := by
    rw [affineCell_eq_scaled χ hε]
    change derivCoord i (fun z => ε • v (ε⁻¹ • z)) y = _
    unfold derivCoord
    rw [fderiv_fun_const_smul ((fast_smooth hv ε).differentiable (by simp) y),
      smul_apply]
    change ε • derivCoord i (fun z => v (ε⁻¹ • z)) y = _
    rw [fast_deriv hv hε, smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
    rfl
  have hflux i : flux (oscillating A ε) (affineCell χ ε k β) i =
      fun y => flux A v i (ε⁻¹ • y) := by
    funext y
    simp only [flux, oscillating, hgrad]
  have hf i : ContDiff ℝ ∞ (flux A v i) :=
    contDiffOn_univ.mp (flux_contDiffOn isOpen_univ hA.2 hv.contDiffOn i)
  have he : ellipticOp (oscillating A ε) (affineCell χ ε k β) x =
      ε⁻¹ • ellipticOp A v (ε⁻¹ • x) := by
    simp only [ellipticOp, hflux, fast_deriv (hf _) hε, Finset.smul_sum, smul_neg]
  rw [he, (hχ k β).2.2.2.2, smul_zero]

/-- The rescaled Dirichlet remainder has its microscopic trace and solves the homogeneous
equation. KLS L755–765 and AKMP L1034–1043. -/
private theorem BdryDirichletRemainder.classical {Ω : Domain d} {A : Coeff d m}
    {H : Tensor d m} {χ U : Corrector d m} {ε : ℝ} (hε : 0 < ε)
    (hA : SmoothCoefficients A) (hχ : IsCorrector A χ)
    (hU : IsBdryCorrector Ω .dirichlet A H χ ε U) (k : Fin d) (β : Fin m) :
    ClassicalDirichlet Ω (oscillating A ε) (fun x => (-ε) • χ k β (ε⁻¹ • x))
      (bdryRemainder χ U ε k β) := by
  obtain ⟨⟨S, hSo, hS, hUs⟩, hUeq, hUbc, _⟩ := hU k β
  have hac : ContDiff ℝ ∞ (affineCell χ ε k β) :=
    (affine_smooth k β).add ((fast_smooth (hχ k β).1 ε).const_smul ε)
  refine ⟨⟨S, hSo, hS, hUs.sub hac.contDiffOn⟩, ?_, ?_⟩
  · intro x hx
    have hxS := hS (subset_closure hx)
    have hflux (i : Fin d) : flux (oscillating A ε) (bdryRemainder χ U ε k β) i =ᶠ[𝓝 x]
        fun y => flux (oscillating A ε) (U k β) i y -
          flux (oscillating A ε) (affineCell χ ε k β) i y := by
      filter_upwards [hSo.mem_nhds hxS] with y hy
      have hu := (hUs.differentiableOn (by simp) y hy).differentiableAt (hSo.mem_nhds hy)
      ext α
      have hfd : fderiv ℝ (bdryRemainder χ U ε k β) y =
          fderiv ℝ (U k β) y - fderiv ℝ (affineCell χ ε k β) y :=
        fderiv_fun_sub hu (hac.differentiable (by simp) y)
      simp only [flux, vec, PiLp.toLp_apply, derivCoord, hfd, sub_apply,
        PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]
    have hA' i j α γ := fast_smooth (hA.2 i j α γ) ε
    have hd₁ i := ((flux_contDiffOn hSo hA' hUs i).differentiableOn
      (by simp) x hxS).differentiableAt (hSo.mem_nhds hxS)
    have hd₂ i := ((flux_contDiffOn hSo hA' hac.contDiffOn i).differentiableOn
      (by simp) x hxS).differentiableAt (hSo.mem_nhds hxS)
    have hderiv i : fderiv ℝ (flux (oscillating A ε) (bdryRemainder χ U ε k β) i) x =
        fderiv ℝ (flux (oscillating A ε) (U k β) i) x -
          fderiv ℝ (flux (oscillating A ε) (affineCell χ ε k β) i) x :=
      (hflux i).fderiv_eq.trans (fderiv_fun_sub (hd₁ i) (hd₂ i))
    have heq : ellipticOp (oscillating A ε) (bdryRemainder χ U ε k β) x =
        ellipticOp (oscillating A ε) (U k β) x -
          ellipticOp (oscillating A ε) (affineCell χ ε k β) x := by
      simp only [ellipticOp, derivCoord, hderiv,
        sub_apply, Finset.sum_sub_distrib]
      abel
    rw [heq, hUeq hx, affineCell_homogeneous hA hχ hε, sub_zero]
  · intro x hx
    have ht : U k β x = affine k β x := hUbc hx
    change _ = (-ε) • χ k β (ε⁻¹ • x)
    rw [bdryRemainder, affineCell, ht, neg_smul]
    abel

private theorem periodic_jet_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] (f : ι → Point d → E) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hp : ∀ i, Periodic (f i)) (k : ℕ) :
    ∃ B ≥ 0, ∀ i j, j ≤ k → ∀ x, ‖iteratedFDeriv ℝ j (f i) x‖ ≤ B := by
  classical
  let S : Set (Point d) := {x | ∀ i, x i ∈ Icc (0 : ℝ) 1}
  have hS : IsCompact S := by
    let coords := PiLp.homeomorph 2 (fun _ : Fin d => ℝ)
    have heq : S = coords ⁻¹' (univ.pi fun _ : Fin d => Icc (0 : ℝ) 1) := by
      ext x
      simp only [S, mem_ofPred_eq, mem_preimage, mem_univ_pi]
      rfl
    rw [heq]
    exact coords.isCompact_preimage.mpr (isCompact_univ_pi fun _ => isCompact_Icc)
  have hbound (a : ι × Fin (k + 1)) :
      ∃ b ≥ (0 : ℝ), ∀ x, ‖iteratedFDeriv ℝ (a.2 : ℕ) (f a.1) x‖ ≤ b := by
    have hc := ((hf a.1).continuous_iteratedFDeriv (m := (a.2 : ℕ)) (by simp)).norm
    obtain ⟨b, hb⟩ := hS.bddAbove_image hc.continuousOn
    refine ⟨max b 0, le_max_right _ _, fun x => ?_⟩
    obtain ⟨y, hy, z, rfl⟩ := TorusCellRepresentative.proof d x
    have hshift : (fun t => f a.1 (t + lattice z)) = f a.1 := funext fun t => hp a.1 t z
    rw [← iteratedFDeriv_comp_add_right, hshift]
    exact (hb ⟨y, fun i => ⟨(hy i).1, (hy i).2.le⟩, rfl⟩).trans (le_max_left _ _)
  choose b hb hbound using hbound
  refine ⟨∑ a, b a, Finset.sum_nonneg (fun a _ => hb a), fun i j hj x => ?_⟩
  let a : ι × Fin (k + 1) := (i, ⟨j, Nat.lt_succ_of_le hj⟩)
  exact (hbound a x).trans (Finset.single_le_sum (f := b)
    (fun t _ => hb t) (Finset.mem_univ a))

private theorem scaled_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point d → E} (hf : ContDiff ℝ ∞ f) {ε B : ℝ} (hε : 0 < ε) {j : ℕ}
    (x : Point d) (hB : ‖iteratedFDeriv ℝ j f (ε⁻¹ • x)‖ ≤ B) (a : ℝ) :
    ε ^ j * ‖iteratedFDeriv ℝ j (fun y => a • f (ε⁻¹ • y)) x‖ ≤ ‖a‖ * B := by
  rw [iteratedFDeriv_const_smul_apply' ((fast_smooth hf ε).of_le (by simp)).contDiffAt,
    iteratedFDeriv_comp_const_smul _ (hf.of_le (by simp))]
  simp only [norm_smul, Real.norm_eq_abs, abs_pow, abs_inv, abs_of_pos hε]
  rw [mul_left_comm (ε ^ j), ← mul_assoc (ε ^ j), ← mul_pow, mul_inv_cancel₀ hε.ne',
    one_pow, one_mul]
  exact mul_le_mul_of_nonneg_left hB (abs_nonneg a)

private theorem gradVec_le (u : Field d m) (x : Point d) :
    ‖gradVec u x‖ ≤ Real.sqrt (d * m : ℝ) * ‖fderiv ℝ u x‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (norm_nonneg (fderiv ℝ u x)),
    ← Real.sqrt_mul (by positivity : 0 ≤ (d * m : ℝ))]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _ : Fin d × Fin m, ‖fderiv ℝ u x‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have hi : ‖gradVec u x i‖ ≤ ‖fderiv ℝ u x‖ := by
        calc
          _ ≤ ‖derivCoord i.1 u x‖ := PiLp.norm_apply_le (p := 2) _ _
          _ ≤ _ := by
            simpa [derivCoord, basis, PiLp.norm_single] using
              (fderiv ℝ u x).le_opNorm (basis i.1)
      gcongr
    _ = _ := by simp [Fintype.card_prod, Nat.cast_mul]

private theorem cap_lp_bound {Ω : Domain d} {p : Point d} {r V B : ℝ}
    (hOpen : IsOpen Ω.interior) (hV : 0 ≤ V) (hB : 0 ≤ B)
    (hcap : volume (Ω.interior ∩ Metric.ball p r) ≤ ENNReal.ofReal V)
    {u : Field d m} (hu : MemLp u 2 (volume.restrict (Ω.interior ∩ Metric.ball p r)))
    (hbu : ∀ x ∈ Ω.interior, ‖u x‖ ≤ B) :
    normLp 2 (volume.restrict (Ω.interior ∩ Metric.ball p r)) u ≤ V ^ (1 / 2 : ℝ) * B := by
  have ha : ∀ᵐ x ∂volume.restrict (Ω.interior ∩ Metric.ball p r), ‖u x‖ ≤ B :=
    (ae_restrict_mem (hOpen.measurableSet.inter Metric.isOpen_ball.measurableSet)).mono
      (fun x hx => hbu x hx.1)
  have h := eLpNorm_le_of_ae_bound (p := 2) hu.aestronglyMeasurable ha
  rw [Measure.restrict_apply_univ, show (2 : ℝ≥0∞).toReal⁻¹ = 1 / 2 by norm_num] at h
  have hh : eLpNorm u 2 (volume.restrict (Ω.interior ∩ Metric.ball p r)) ≤
      (ENNReal.ofReal V) ^ (1 / 2 : ℝ) * ENNReal.ofReal B :=
    h.trans (mul_le_mul' (ENNReal.rpow_le_rpow hcap (by norm_num)) le_rfl)
  rw [ENNReal.ofReal_rpow_of_nonneg hV (by norm_num), ← ENNReal.ofReal_mul (by positivity)] at hh
  have ht := ENNReal.toReal_le_of_le_ofReal (mul_nonneg (Real.rpow_nonneg hV _) hB) hh
  simpa [normLp, exponent, lpNorm, hu.aestronglyMeasurable] using ht


/-- The microscopic gradient estimate from a bulk value bound at scale ε.
KLS L765–770 and PROOF §§1.3, 4.1. -/
private theorem BdryDirichletRemainder.gradient_of_value (hlocal : LocalSmoothEstimate.Stmt)
    (Ω : Domain d) (A : Coeff d m) (ell : ℝ) (χ : Corrector d m) (H : Tensor d m)
    (hd : 2 ≤ d) (hE : Elliptic ell A) (hA : SmoothCoefficients A) (hχ : IsCorrector A χ)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ (ε : ℝ) (U : Corrector d m), 0 < ε → ε ≤ 1 →
      IsBdryCorrector Ω .dirichlet A H χ ε U →
      ∀ k β, (∀ x ∈ Ω.interior, ‖bdryRemainder χ U ε k β x‖ ≤ B * ε) →
        ∀ x ∈ closure Ω.interior, ‖gradVec (bdryRemainder χ U ε k β) x‖ ≤ C := by
  obtain ⟨M, hM, hAj⟩ := periodic_jet_bound
    (fun a : Fin d × Fin d × Fin m × Fin m => fun x => A x a.1 a.2.1 a.2.2.1 a.2.2.2)
    (fun a => hA.2 a.1 a.2.1 a.2.2.1 a.2.2.2)
    (fun a x z => congrArg (fun T => T a.1 a.2.1 a.2.2.1 a.2.2.2) (hA.1 x z))
    (1 + d + 5)
  obtain ⟨Q, hQ, hχj⟩ := periodic_jet_bound (fun a : Fin d × Fin m => χ a.1 a.2)
    (fun a => (hχ a.1 a.2).1) (fun a => (hχ a.1 a.2).2.1) (1 + d + 5)
  obtain ⟨L, hL, hl⟩ := hlocal (m := m) Ω 1 hd ell M hE.1 hM
  obtain ⟨_, _, V, hV, hv⟩ := DomainCapVolume.proof Ω hd
  have hclass : InDomainClass Ω Ω.interior Ω.normal := by
    exact .inl ⟨1, le_rfl, 0, by simp [dilatedDomain], by simp [EqOn]⟩
  obtain ⟨ρ, hρ, heq, _⟩ := Ω.definingFunction
  have hOpen : IsOpen Ω.interior := by
    rw [heq]
    exact isOpen_lt hρ.continuous continuous_const
  let K := L * (V ^ (1 / 2 : ℝ) * B + Q)
  have hK : 0 ≤ K := by positivity
  refine ⟨1 + Real.sqrt (d * m : ℝ) * K, by positivity, ?_⟩
  intro ε U hε hε₁ hU k β hbu x hx
  let u := bdryRemainder χ U ε k β
  let g : Field d m := fun y => (-ε) • χ k β (ε⁻¹ • y)
  obtain ⟨⟨S, hSo, hS, hScont⟩, hPDE, hBC⟩ := BdryDirichletRemainder.classical hε hA hχ hU k β
  have hgs : ContDiff ℝ ∞ g := (fast_smooth (hχ k β).1 ε).const_smul (-ε)
  have hAs : SmoothCoeffNear (closure Ω.interior ∩ Metric.ball x ε) (oscillating A ε) :=
    fun i j α γ => ⟨univ, isOpen_univ, subset_univ _,
      (fast_smooth (hA.2 i j α γ) ε).contDiffOn⟩
  have hAb : ScaledCoeffBound (1 + d + 5) ε
      (closure Ω.interior ∩ Metric.ball x ε) M (oscillating A ε) := by
    intro i j α γ n hn y _
    simpa [oscillating] using scaled_jet (hA.2 i j α γ) hε y
      (hAj (i, j, α, γ) n hn (ε⁻¹ • y)) 1
  have hgb : ScaledDerivBound (1 + d + 5) ε
      (closure Ω.interior ∩ Metric.ball x ε) (ε * Q) g := by
    intro n hn y _
    simpa [g, abs_of_pos hε] using scaled_jet (hχ k β).1 hε y
      (hχj (k, β) n hn (ε⁻¹ • y)) (-ε)
  have hr : ε ≤ 2 := hε₁.trans (by norm_num)
  obtain ⟨huLp, huest⟩ := hl Ω.interior Ω.normal hclass .dirichlet x ε (oscillating A ε)
    0 g u 0 (ε * Q) hx hε (.inl hr) ⟨hE.1, fun y => hE.2 (ε⁻¹ • y)⟩ le_rfl
    (mul_nonneg hε.le hQ) hAs hAb
    ⟨S, hSo, (closure_mono inter_subset_left).trans hS, hScont⟩
    ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
    ⟨univ, isOpen_univ, subset_univ _, hgs.contDiffOn⟩
    (by intro n _ y _; simp) hgb (hPDE.mono inter_subset_left) (hBC.mono inter_subset_left)
  have hcap := (hv Ω.interior Ω.normal hclass x hx ε hε (.inl hr)).2
  have hlp := cap_lp_bound hOpen (by positivity : 0 ≤ V * ε ^ d)
    (mul_nonneg hB hε.le) hcap huLp hbu
  have hscaled : ε ^ (-(d : ℝ) / 2) * normLp 2
      (volume.restrict (Ω.interior ∩ Metric.ball x ε)) u ≤ V ^ (1 / 2 : ℝ) * B * ε := by
    calc
      _ ≤ ε ^ (-(d : ℝ) / 2) * ((V * ε ^ d) ^ (1 / 2 : ℝ) * (B * ε)) :=
        mul_le_mul_of_nonneg_left hlp (by positivity)
      _ = _ := by
        rw [Real.mul_rpow hV.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hε.le]
        have hcancel : ε ^ (-(d : ℝ) / 2) * ε ^ ((d : ℝ) * (1 / 2)) = 1 := by
          rw [← Real.rpow_add hε, show -(d : ℝ) / 2 + d * (1 / 2) = 0 by ring, Real.rpow_zero]
        linear_combination V ^ (1 / 2 : ℝ) * (B * ε) * hcancel
  have hxsmall : x ∈ closure Ω.interior ∩ Metric.ball x (ε / 2) :=
    ⟨hx, Metric.mem_ball_self (by positivity)⟩
  have hpoint := huest 1 le_rfl x hxsmall
  simp only [pow_one, norm_iteratedFDeriv_one, mul_zero, add_zero] at hpoint
  have hfd : ‖fderiv ℝ u x‖ ≤ K := by
    apply le_of_mul_le_mul_left _ hε
    calc
      _ ≤ L * (V ^ (1 / 2 : ℝ) * B * ε + ε * Q) :=
        hpoint.trans (mul_le_mul_of_nonneg_left (add_le_add_left hscaled _) hL.le)
      _ = _ := by dsimp [K]; ring
  exact ((gradVec_le u x).trans (mul_le_mul_of_nonneg_left hfd (Real.sqrt_nonneg _))).trans
    (le_add_of_nonneg_left zero_le_one)


/-- Uniform size of the microscopic trace for the Dirichlet remainder. KLS L755–767. -/
private theorem BdryDirichletRemainder.trace_bound {A : Coeff d m} {χ : Corrector d m}
    (hχ : IsCorrector A χ) :
    ∃ B ≥ 0, ∀ (ε : ℝ), 0 < ε → ∀ k β x, ‖(-ε) • χ k β (ε⁻¹ • x)‖ ≤ B * ε := by
  obtain ⟨B, hB, h⟩ := periodic_jet_bound (fun a : Fin d × Fin m => χ a.1 a.2)
    (fun a => (hχ a.1 a.2).1) (fun a => (hχ a.1 a.2).2.1) 0
  refine ⟨B, hB, fun ε hε k β x => ?_⟩
  simpa [abs_of_pos hε, mul_comm] using scaled_jet (hχ k β).1 hε x
    (h (k, β) 0 le_rfl (ε⁻¹ • x)) (-ε)

/-- A bounded datum in an integrable nonnegative weight. Used for the value and derivative
bounds in PROOF §§3.2, 4.1, with the factor of depth included in the weight. -/
private theorem BdryDirichletRemainder.weighted_integral {μ : Measure (Point d)}
    {g : Field d m} {w : Point d → ℝ} {B : ℝ} (hw : Integrable w μ)
    (hgw : Integrable (fun y => w y * ‖g y‖) μ)
    (hw₀ : ∀ y, 0 ≤ w y) (hg : ∀ y, ‖g y‖ ≤ B) :
    (∫ y, w y * ‖g y‖ ∂μ) ≤ B * ∫ y, w y ∂μ := by
  rw [← integral_const_mul]
  exact integral_mono hgw (hw.const_mul B) (fun y => by
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left (hg y) (hw₀ y))

/-- The bulk value bound for the Dirichlet remainder extends to the closed domain
by continuity. KLS L755–767 and PROOF §4.1. -/
private theorem BdryDirichletRemainder.value_on_closure {Ω : Domain d} {u : Field d m}
    {B : ℝ} (hu : SmoothNear (closure Ω.interior) u)
    (hB : ∀ x ∈ Ω.interior, ‖u x‖ ≤ B) (x : Point d) (hx : x ∈ closure Ω.interior) :
    ‖u x‖ ≤ B := by
  obtain ⟨S, _, hS, hc⟩ := hu
  exact le_on_closure hB (hc.continuousOn.norm.mono hS) continuousOn_const hx


/-- KLS L737–770 and AKMP L1034–1067. The weighted Dirichlet estimate gives
the interior bounds. Microscopic patches give the gradient bound up to the boundary. -/
public theorem BdryDirichletRemainder.of_inputs (hlip : LipDirichletBoundary.Stmt)
    (hlocal : LocalSmoothEstimate.Stmt) : BdryDirichletRemainder.Stmt := by
  intro d m Ω A ell χ H hd hE hA hχ
  obtain ⟨L, hL, hLip⟩ := hlip Ω ell A hd hE hA
  obtain ⟨B, hB, htrace⟩ := BdryDirichletRemainder.trace_bound hχ
  let Bv := L * (B * L)
  have hBv : 0 ≤ Bv := mul_nonneg hL.le (mul_nonneg hB hL.le)
  obtain ⟨Cg, hCg, hgrad⟩ :=
    BdryDirichletRemainder.gradient_of_value hlocal Ω A ell χ H hd hE hA hχ Bv hBv
  let C := max Cg Bv
  refine ⟨C, hCg.trans_le (le_max_left _ _), ?_⟩
  have hclass : InDomainClass Ω Ω.interior Ω.normal :=
    .inl ⟨1, le_rfl, 0, by simp [dilatedDomain], by simp [EqOn]⟩
  obtain ⟨hOpen, _, _, hfront, _⟩ := DomainClassBasic.proof Ω Ω.interior Ω.normal hd hclass
  have hSurface : (boundary Ω).Nonempty := by
    apply hfront
    intro hUniv
    obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Point d)).mp Ω.bounded
    let i : Fin d := ⟨0, by omega⟩
    have hy : (|r| + 1) • basis i ∈ Metric.closedBall (0 : Point d) r :=
      hr (by rw [hUniv]; trivial)
    have hnorm : ‖(|r| + 1) • basis i‖ = |r| + 1 := by
      simp [norm_smul, basis, PiLp.norm_single, abs_of_nonneg (by positivity : 0 ≤ |r| + 1)]
    rw [Metric.mem_closedBall, dist_zero_right, hnorm] at hy
    linarith [le_abs_self r]
  intro ε U hε hε₁ hU k β
  let u := bdryRemainder χ U ε k β
  let g : Field d m := fun y => (-ε) • χ k β (ε⁻¹ • y)
  have hcl := BdryDirichletRemainder.classical hε hA hχ hU k β
  obtain ⟨_, _, hLip⟩ := hLip ε g u hε hcl
  have hbounds (x : Point d) (hx : x ∈ Ω.interior) :
      ‖u x‖ ≤ Bv * ε ∧ ‖gradVec u x‖ ≤ Bv * (ε / bdryDepth Ω x) := by
    let δ := bdryDepth Ω x
    let w : Point d → ℝ := fun y => dist x y ^ (-(d : ℝ))
    have hδ : 0 < δ := (isClosed_frontier.notMem_iff_infDist_pos hSurface).mp (by
      rw [hOpen.frontier_eq]
      exact fun h => h.2 hx)
    have hw₀ y : 0 ≤ δ * w y := mul_nonneg hδ.le (Real.rpow_nonneg dist_nonneg _)
    obtain ⟨hw, hwL, hgw, huval, _, hderiv⟩ := hLip x hx
    have hwt : (∫ y, δ * w y * ‖g y‖ ∂surface Ω) ≤ (B * ε) * L :=
      (BdryDirichletRemainder.weighted_integral hw hgw hw₀ (htrace ε hε k β)).trans
        (mul_le_mul_of_nonneg_left hwL (mul_nonneg hB hε.le))
    refine ⟨?_, ?_⟩
    · calc
        _ ≤ L * ((B * ε) * L) := huval.trans (mul_le_mul_of_nonneg_left hwt hL.le)
        _ = Bv * ε := by dsimp [Bv]; ring
    · obtain ⟨_, hgdx⟩ := hderiv 0
      have hgdx' : ‖gradVec u x‖ ≤ L * ∫ y, w y * ‖g y‖ ∂surface Ω := by
        simpa only [sub_zero] using hgdx
      rw [← mul_div_assoc, le_div_iff₀ hδ]
      calc
        ‖gradVec u x‖ * δ ≤ (L * ∫ y, w y * ‖g y‖ ∂surface Ω) * δ :=
          mul_le_mul_of_nonneg_right hgdx' hδ.le
        _ = L * ∫ y, δ * w y * ‖g y‖ ∂surface Ω := by
          simp only [mul_assoc δ, integral_const_mul]
          ring
        _ ≤ L * ((B * ε) * L) := mul_le_mul_of_nonneg_left hwt hL.le
        _ = Bv * ε := by dsimp [Bv]; ring
  have hval x (hx : x ∈ Ω.interior) : ‖u x‖ ≤ Bv * ε := (hbounds x hx).1
  intro x hx
  exact ⟨(BdryDirichletRemainder.value_on_closure hcl.1 hval x hx).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le),
    (hgrad ε U hε hε₁ hU k β hval x hx).trans (le_max_left _ _),
    fun hxi => (hbounds x hxi).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (div_nonneg hε.le Metric.infDist_nonneg))⟩

end BoundaryLayers
