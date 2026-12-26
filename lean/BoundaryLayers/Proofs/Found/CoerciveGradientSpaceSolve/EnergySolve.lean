/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.EnergyCore
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The test-gradient completion and its variational equation.
SLN L558–565 and L629–637 give the Lax–Milgram argument for the Dirichlet
and Neumann forms. The full-entry bound also controls nonsymmetric tensors. -/

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal

namespace BoundaryLayers

variable {d m : ℕ}

private abbrev GradLp (D : Set (Point d)) (m : ℕ) :=
  Lp (Vec (Fin d × Fin m)) 2 (volume.restrict D)

private def testSpace (bc : BoundaryCondition) (D : Set (Point d)) (m : ℕ) :
    Submodule ℝ (Field d m) where
  carrier := {u | EnergyTest bc D u}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, fun _ => by simp⟩
  add_mem' := by
    intro u v hu hv
    change EnergyTest bc D u at hu
    change EnergyTest bc D v at hv
    exact ⟨hu.1.add hv.1, hu.2.1.add hv.2.1, fun hbc =>
      (tsupport_add u v).trans (union_subset (hu.2.2 hbc) (hv.2.2 hbc))⟩
  smul_mem' := by
    intro c u hu
    change EnergyTest bc D u at hu
    exact ⟨hu.1.const_smul c, HasCompactSupport.smul_left hu.2.1, fun hbc =>
      (tsupport_smul_subset_right (fun _ : Point d => c) u).trans (hu.2.2 hbc)⟩

private theorem gradVec_memLp {bc : BoundaryCondition} {D : Set (Point d)} {u : Field d m}
    (hu : EnergyTest bc D u) : MemLp (gradVec u) 2 (volume.restrict D) := by
  apply Continuous.memLp_of_hasCompactSupport
  · apply (PiLp.continuous_toLp 2 (fun _ : Fin d × Fin m => ℝ)).comp
    exact continuous_pi fun i => (PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) i.2).comp
      ((hu.1.continuous_fderiv (by simp)).clm_apply continuous_const)
  · refine hu.2.1.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ (isClosed_tsupport _))
    intro x hx
    by_contra hx'
    have hz : fderiv ℝ u x = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hx' (tsupport_fderiv_subset ℝ h))
    exact hx (by simp [gradVec, derivCoord, hz, vec, Pi.zero_def])

private theorem gradVec_add {u v : Field d m} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    gradVec (u + v) = gradVec u + gradVec v := by
  funext x
  apply WithLp.ofLp_injective 2
  ext ⟨i, α⟩
  simp [gradVec, derivCoord, vec,
    fderiv_add (hu.differentiable (by simp) x) (hv.differentiable (by simp) x)]

private theorem gradVec_smul {u : Field d m} (hu : ContDiff ℝ ∞ u) (c : ℝ) :
    gradVec (c • u) = c • gradVec u := by
  funext x
  apply WithLp.ofLp_injective 2
  ext ⟨i, α⟩
  simp [gradVec, derivCoord, vec, fderiv_const_smul (hu.differentiable (by simp) x)]

private def testGradient (bc : BoundaryCondition) (D : Set (Point d)) (m : ℕ) :
    testSpace bc D m →ₗ[ℝ] GradLp D m where
  toFun u := (gradVec_memLp u.property).toLp (gradVec u.val)
  map_add' u v := by
    refine (MemLp.toLp_congr _ _ ?_).trans (MemLp.toLp_add _ _)
    exact Filter.EventuallyEq.of_eq (gradVec_add u.property.1 v.property.1)
  map_smul' c u := by
    refine (MemLp.toLp_congr _ _ ?_).trans (MemLp.toLp_const_smul c _)
    exact Filter.EventuallyEq.of_eq (gradVec_smul u.property.1 c)

private abbrev gradientSpace (bc : BoundaryCondition) (D : Set (Point d)) (m : ℕ) :=
  (testGradient bc D m).range.topologicalClosure

private theorem energyGradient_iff {bc : BoundaryCondition} {D : Set (Point d)}
    {W : FluxField d m} :
    EnergyGradient bc D W ↔ ∃ hW : MemLp W 2 (volume.restrict D),
      hW.toLp W ∈ gradientSpace bc D m := by
  have hrange : ((testGradient bc D m).range : Set (GradLp D m)) =
      {v | ∃ φ : Field d m, EnergyTest bc D φ ∧
        ∃ hφ : MemLp (gradVec φ) 2 (volume.restrict D), v = hφ.toLp (gradVec φ)} := by
    ext v
    constructor
    · rintro ⟨φ, rfl⟩
      exact ⟨φ.val, φ.property, gradVec_memLp φ.property, rfl⟩
    · rintro ⟨φ, hφ, _, rfl⟩
      exact ⟨⟨φ, hφ⟩, rfl⟩
  unfold EnergyGradient
  simp only [← hrange, ← Submodule.topologicalClosure_coe, SetLike.mem_coe]

public theorem EnergyGradientLinear.proof : EnergyGradientLinear.Stmt := by
  intro d m D bc
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact energyGradient_iff.mpr ⟨MemLp.zero, (gradientSpace bc D m).zero_mem⟩
  · intro U V hU hV
    obtain ⟨hU, hUm⟩ := energyGradient_iff.mp hU
    obtain ⟨hV, hVm⟩ := energyGradient_iff.mp hV
    exact energyGradient_iff.mpr ⟨hU.add hV, (gradientSpace bc D m).add_mem hUm hVm⟩
  · intro a U hU
    obtain ⟨hU, hUm⟩ := energyGradient_iff.mp hU
    exact energyGradient_iff.mpr ⟨hU.const_smul a, (gradientSpace bc D m).smul_mem a hUm⟩
  · intro U V hU hVU
    obtain ⟨hU, hUm⟩ := energyGradient_iff.mp hU
    have hV := hU.ae_eq hVU.symm
    exact energyGradient_iff.mpr ⟨hV, (hV.toLp_congr hU hVU) ▸ hUm⟩

private theorem actOnGradient_bound {D : Set (Point d)} {A : Coeff d m} {M : ℝ}
    (hA : ScaledCoeffBound 0 1 D M A) (W : FluxField d m) {x : Point d} (hx : x ∈ D) :
    ‖actOnGradient A W x‖ ≤ ((d : ℝ) * m) ^ 2 * |M| * ‖W x‖ := by
  let C := (d : ℝ) * m
  have hcoord (i : Fin d) (α : Fin m) :
      ‖actOnGradient A W x (i, α)‖ ≤ C * (|M| * ‖W x‖) := by
    calc
      ‖actOnGradient A W x (i, α)‖
          ≤ ∑ j : Fin d, ∑ β : Fin m, ‖A x i j α β * W x (j, β)‖ := by
        change ‖∑ j : Fin d, ∑ β : Fin m, A x i j α β * W x (j, β)‖ ≤ _
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _)
      _ ≤ ∑ _j : Fin d, ∑ _β : Fin m, |M| * ‖W x‖ := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun β _ => ?_
        have hb : ‖A x i j α β‖ ≤ M := by
          simpa using hA i j α β 0 (le_refl 0) x hx
        rw [norm_mul]
        exact mul_le_mul (hb.trans (le_abs_self _)) (PiLp.norm_apply_le (W x) (j, β))
          (norm_nonneg _) (abs_nonneg _)
      _ = C * (|M| * ‖W x‖) := by simp [C, mul_assoc]
  let b := EuclideanSpace.basisFun (Fin d × Fin m) ℝ
  calc
    ‖actOnGradient A W x‖ =
        ‖∑ p, (actOnGradient A W x p) • b p‖ := by
      congr 1
      exact (b.sum_repr (actOnGradient A W x)).symm
    _ ≤ ∑ p, ‖(actOnGradient A W x p) • b p‖ := norm_sum_le _ _
    _ ≤ ∑ _p : Fin d × Fin m, C * (|M| * ‖W x‖) := by
      refine Finset.sum_le_sum fun p _ => ?_
      rw [norm_smul, b.orthonormal.norm_eq_one p, mul_one]
      exact hcoord p.1 p.2
    _ = C ^ 2 * |M| * ‖W x‖ := by
      simp [C, Fintype.card_prod, pow_two, mul_assoc]

private theorem actOnGradient_aestronglyMeasurable {D : Set (Point d)} {A : Coeff d m}
    (hD : IsOpen D) (hA : SmoothCoeffNear (closure D) A) {W : FluxField d m}
    (hW : AEStronglyMeasurable W (volume.restrict D)) :
    AEStronglyMeasurable (actOnGradient A W) (volume.restrict D) := by
  have hentry (i j : Fin d) (α β : Fin m) :
      AEMeasurable (fun x => A x i j α β) (volume.restrict D) := by
    obtain ⟨U, _, hU, hs⟩ := hA i j α β
    exact aemeasurable_restrict_of_measurable_subtype hD.measurableSet
      (hs.continuousOn.mono (subset_closure.trans hU)).domRestrict.measurable
  have hsum : AEMeasurable
      (fun x (p : Fin d × Fin m) => ∑ j, ∑ β, A x p.1 j p.2 β * W x (j, β))
      (volume.restrict D) := by
    apply AEMeasurable.of_eval
    intro p
    apply Finset.aemeasurable_fun_sum
    intro j _
    apply Finset.aemeasurable_fun_sum
    intro β _
    exact (hentry p.1 j p.2 β).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin d × Fin m => ℝ) (j, β)).measurable.comp_aemeasurable hW.aemeasurable)
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin d × Fin m => ℝ)).measurable.comp_aemeasurable
    hsum).aestronglyMeasurable

private theorem actOnGradient_ae_bound {D : Set (Point d)} {A : Coeff d m} {M : ℝ}
    (hD : IsOpen D) (hA : ScaledCoeffBound 0 1 D M A) (W : FluxField d m) :
    ∀ᵐ x ∂volume.restrict D, ‖actOnGradient A W x‖ ≤
      ((d : ℝ) * m) ^ 2 * |M| * ‖W x‖ :=
  (ae_restrict_mem hD.measurableSet).mono (fun _ hx => actOnGradient_bound hA W hx)

private theorem actOnGradient_memLp {D : Set (Point d)} {A : Coeff d m} {M : ℝ}
    (hD : IsOpen D) (hs : SmoothCoeffNear (closure D) A)
    (hb : ScaledCoeffBound 0 1 D M A) (W : GradLp D m) :
    MemLp (actOnGradient A W) 2 (volume.restrict D) :=
  (Lp.memLp W).of_le_mul (actOnGradient_aestronglyMeasurable hD hs (Lp.aestronglyMeasurable W))
    (actOnGradient_ae_bound hD hb W)

/-- The pointwise formula is linear on vectors at each point. -/
private def coeffAt (A : Coeff d m) (x : Point d) :
    Vec (Fin d × Fin m) →ₗ[ℝ] Vec (Fin d × Fin m) where
  toFun w := actOnGradient A (fun _ => w) x
  map_add' u v := by
    apply WithLp.ofLp_injective 2
    ext ⟨i, α⟩
    simp [actOnGradient, vec, mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    apply WithLp.ofLp_injective 2
    ext ⟨i, α⟩
    simp [actOnGradient, vec, Finset.mul_sum, mul_left_comm]

private def coeffOnLp {D : Set (Point d)} {A : Coeff d m} {M : ℝ}
    (hD : IsOpen D) (hs : SmoothCoeffNear (closure D) A)
    (hb : ScaledCoeffBound 0 1 D M A) : GradLp D m →L[ℝ] GradLp D m := by
  let h := actOnGradient_memLp hD hs hb
  let T : GradLp D m →ₗ[ℝ] GradLp D m :=
    { toFun := fun W => (h W).toLp (actOnGradient A W)
      map_add' := fun U V => by
        apply Lp.ext
        filter_upwards [(h (U + V)).coeFn_toLp, Lp.coeFn_add U V,
          Lp.coeFn_add ((h U).toLp _) ((h V).toLp _),
          (h U).coeFn_toLp, (h V).coeFn_toLp] with x huv hsum hout hu hv
        rw [huv, hout, Pi.add_apply, hu, hv]
        change coeffAt A x ((U + V) x) = coeffAt A x (U x) + coeffAt A x (V x)
        rw [hsum, Pi.add_apply, map_add]
      map_smul' := fun c U => by
        apply Lp.ext
        filter_upwards [(h (c • U)).coeFn_toLp, Lp.coeFn_smul c U,
          Lp.coeFn_smul c ((h U).toLp _), (h U).coeFn_toLp] with x hcu hsmul hout hu
        simp only [RingHom.id_apply]
        rw [hcu, hout, Pi.smul_apply, hu]
        change coeffAt A x ((c • U) x) = c • coeffAt A x (U x)
        rw [hsmul, Pi.smul_apply, map_smul] }
  let C : ℝ := ((d : ℝ) * m) ^ 2 * |M|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine T.mkContinuous C fun W => ?_
  change ‖(h W).toLp (actOnGradient A W)‖ ≤ C * ‖W‖
  rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_ofReal hC, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top W))
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (h W).aestronglyMeasurable
      (actOnGradient_ae_bound hD hb W) 2)

private theorem coeffOnLp_ae {D : Set (Point d)} {A : Coeff d m} {M : ℝ}
    (hD : IsOpen D) (hs : SmoothCoeffNear (closure D) A)
    (hb : ScaledCoeffBound 0 1 D M A) (W : GradLp D m) :
    ⇑(coeffOnLp hD hs hb W) =ᵐ[volume.restrict D] actOnGradient A W :=
  (actOnGradient_memLp hD hs hb W).coeFn_toLp

private def testIntoClosure (bc : BoundaryCondition) (D : Set (Point d)) (m : ℕ) :
    testSpace bc D m →ₗ[ℝ] gradientSpace bc D m :=
  (testGradient bc D m).codRestrict _ fun φ =>
    (testGradient bc D m).range.le_topologicalClosure ⟨φ, rfl⟩

private theorem testIntoClosure_dense (bc : BoundaryCondition) (D : Set (Point d)) (m : ℕ) :
    DenseRange (testIntoClosure bc D m) := by
  intro W
  apply closure_subtype.mpr
  rw [← Set.range_comp]
  exact W.property

private theorem norm_testGradient (bc : BoundaryCondition) (D : Set (Point d))
    (φ : testSpace bc D m) :
    ‖testIntoClosure bc D m φ‖ = normLp 2 (volume.restrict D) (gradVec φ.val) := by
  change ‖(gradVec_memLp φ.property).toLp (gradVec φ.val)‖ = _
  rw [Lp.norm_toLp, toReal_eLpNorm]
  simp [normLp, exponent]

private theorem exists_extendedLoad {bc : BoundaryCondition} {D : Set (Point d)}
    {ℓ : Field d m → ℝ} {K : ℝ} (hℓ : BoundedEnergyLoad bc D ℓ K) :
    ∃ L : gradientSpace bc D m →L[ℝ] ℝ,
      (∀ φ : testSpace bc D m, L (testIntoClosure bc D m φ) = ℓ φ.val) ∧
      ∀ W, ‖L W‖ ≤ K * ‖W‖ := by
  let f : testSpace bc D m →ₗ[ℝ] ℝ :=
    { toFun := fun φ => ℓ φ.val
      map_add' := fun u v => hℓ.1 u.val v.val u.property v.property
      map_smul' := fun c u => hℓ.2.1 c u.val u.property }
  let e := testIntoClosure bc D m
  have hb (φ : testSpace bc D m) : ‖f φ‖ ≤ K * ‖e φ‖ := by
    rw [norm_testGradient]
    exact hℓ.2.2 φ.val φ.property
  have hd := testIntoClosure_dense bc D m
  exact ⟨f.extendOfNorm e, LinearMap.extendOfNorm_eq hd ⟨K, hb⟩,
    LinearMap.norm_extendOfNorm_apply_le hd K hb⟩

private theorem coeffOnLp_pair {D : Set (Point d)} {A : Coeff d m} {M : ℝ}
    (hD : IsOpen D) (hs : SmoothCoeffNear (closure D) A)
    (hb : ScaledCoeffBound 0 1 D M A) (U V : GradLp D m) {W Z : FluxField d m}
    (hU : ⇑U =ᵐ[volume.restrict D] W) (hV : ⇑V =ᵐ[volume.restrict D] Z) :
    Integrable (gradientPair A W Z) (volume.restrict D) ∧
    inner ℝ (coeffOnLp hD hs hb U) V = ∫ x in D, gradientPair A W Z x := by
  have heq : (fun x => inner ℝ (coeffOnLp hD hs hb U x) (V x)) =ᵐ[volume.restrict D]
      gradientPair A W Z := by
    filter_upwards [coeffOnLp_ae hD hs hb U, hU, hV] with x hT hu hv
    simp [hT, hv, gradientPair, actOnGradient, hu]
  exact ⟨(L2.integrable_inner (𝕜 := ℝ) _ _).congr heq, integral_congr_ae heq⟩

private theorem gradientPair_coercive {ell : ℝ} {A : Coeff d m} (hA : Elliptic ell A)
    (W : FluxField d m) (x : Point d) :
    ell * inner ℝ (W x) (W x) ≤ gradientPair A W W x := by
  have hnorm : gradientNormSq (fun i α => W x (i, α)) = ‖W x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    rfl
  have hpair : energyForm A x (fun i α => W x (i, α)) = gradientPair A W W x := by
    simp only [energyForm, gradientPair, actOnGradient, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, vec, Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro α _
    apply Finset.sum_congr rfl
    intro β _
    ring
  rw [real_inner_self_eq_norm_sq, ← hnorm, ← hpair]
  exact (hA.2 x _).1

private theorem coeffOnLp_coercive {D : Set (Point d)} {A : Coeff d m} {M ell : ℝ}
    (hD : IsOpen D) (hs : SmoothCoeffNear (closure D) A)
    (hb : ScaledCoeffBound 0 1 D M A) (hA : Elliptic ell A) (U : GradLp D m) :
    ell * ‖U‖ ^ 2 ≤ inner ℝ (coeffOnLp hD hs hb U) U := by
  have h := coeffOnLp_pair hD hs hb U U Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul, h.2]
  exact integral_mono_ae ((L2.integrable_inner (𝕜 := ℝ) U U).const_mul ell) h.1
    (ae_of_all _ (gradientPair_coercive hA U))

public theorem EnergySolve.proof : EnergySolve.Stmt := by
  intro d m D bc A ell M K hD hell hK hs hb ℓ hℓ
  let S := gradientSpace bc D m
  let : CompleteSpace S :=
    (testGradient bc D m).range.isClosed_topologicalClosure.completeSpace_coe
  let T := coeffOnLp hD hs hb
  let B : S →L[ℝ] S →L[ℝ] ℝ :=
    (innerSL ℝ (E := GradLp D m)).bilinearComp (T.comp S.subtypeL) S.subtypeL
  have hB (u v : S) : B u v = inner ℝ (T u.val) v.val := rfl
  have hcoercive (u : S) : ell * ‖u‖ * ‖u‖ ≤ B u u := by
    rw [hB, mul_assoc, ← pow_two]
    exact coeffOnLp_coercive hD hs hb hell u.val
  have hcoer : IsCoercive B := ⟨ell, hell.1, hcoercive⟩
  obtain ⟨L, hLtest, hL⟩ := exists_extendedLoad hℓ
  let e := hcoer.continuousLinearEquivOfBilin
  let z := (InnerProductSpace.toDual ℝ S).symm L
  let u := e.symm z
  have hu (v : S) : B u v = L v := by
    rw [← hcoer.continuousLinearEquivOfBilin_apply]
    change inner ℝ (e (e.symm z)) v = L v
    rw [e.apply_symm_apply, InnerProductSpace.toDual_symm_apply]
  let W : FluxField d m := u.val
  have hW : MemLp W 2 (volume.restrict D) := Lp.memLp u.val
  have hWclass : hW.toLp W = u.val := Lp.toLp_coeFn _ _
  refine ⟨W, ⟨energyGradient_iff.mpr ⟨hW, hWclass ▸ u.property⟩, ?_⟩, ?_, ?_⟩
  · intro φ hφ
    let ψ : testSpace bc D m := ⟨φ, hφ⟩
    let v := testIntoClosure bc D m ψ
    have hp := coeffOnLp_pair hD hs hb u.val v.val Filter.EventuallyEq.rfl
      (gradVec_memLp hφ).coeFn_toLp
    exact ⟨hp.1, hp.2.symm.trans ((hB u v).symm.trans ((hu v).trans (hLtest ψ)))⟩
  · have hn : normLp 2 (volume.restrict D) W = ‖u‖ := by
      change normLp 2 (volume.restrict D) W = ‖u.val‖
      rw [← hWclass, Lp.norm_toLp, toReal_eLpNorm]
      simp [normLp, exponent]
    rw [hn]
    by_cases hz : ‖u‖ = 0
    · rw [hz]
      exact div_nonneg hK hell.1.le
    · have hpos : 0 < ‖u‖ := (norm_nonneg _).lt_of_ne' hz
      have hle : ell * ‖u‖ * ‖u‖ ≤ K * ‖u‖ :=
        (hcoercive u).trans ((hu u).trans_le ((le_abs_self _).trans (hL u)))
      exact (le_div_iff₀' hell.1).mpr ((mul_le_mul_iff_left₀ hpos).mp hle)
  · intro V hV
    obtain ⟨hv, hvm⟩ := energyGradient_iff.mp hV.1
    let v : S := ⟨hv.toLp V, hvm⟩
    have hvall : (B v : S → ℝ) = L := by
      apply (testIntoClosure_dense bc D m).equalizer (B v).continuous L.continuous
      funext ψ
      have hp := coeffOnLp_pair hD hs hb v.val (testIntoClosure bc D m ψ).val
        hv.coeFn_toLp (gradVec_memLp ψ.property).coeFn_toLp
      exact (hB _ _).trans (hp.2.trans ((hV.2 ψ.val ψ.property).2.trans (hLtest ψ).symm))
    have hve : z = e v := hcoer.unique_continuousLinearEquivOfBilin fun w =>
      (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)).trans (congrFun hvall w).symm
    have hvu : v = u := e.injective (hve.symm.trans (e.apply_symm_apply z).symm)
    exact hv.coeFn_toLp.symm.trans (show ⇑v.val =ᵐ[volume.restrict D] W by rw [hvu])

end BoundaryLayers
