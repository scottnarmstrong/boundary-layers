/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lift.Energy
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.Effective.Main
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Projected energy on the half-cylinder. SZ16 L883–901 uses Lax–Milgram,
L956–961 uses phase differences, and L983–1011 recovers depth derivatives
from the equation. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

private theorem finiteCoefficient {d m : ℕ} {A : Coeff d m}
    (hA : SmoothCoefficients A) (r : ℕ) : ∃ M ≥ 0, CoefficientBound r M A := by
  let box : Set (Fin d → ℝ) := univ.pi fun _ => Icc (0 : ℝ) 1
  let e := PiLp.homeomorph 2 (fun _ : Fin d => ℝ)
  let K := e ⁻¹' box
  have hK : IsCompact K := e.isCompact_preimage.mpr (isCompact_univ_pi fun _ => isCompact_Icc)
  have hb (p : Fin (r + 1) × Fin d × Fin d × Fin m × Fin m) :
      ∃ b : ℝ, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ p.1.val (fun y => A y p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) x‖ ≤ b := by
    have hc := (hA.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2).continuous_iteratedFDeriv
      (m := p.1.val) (by simp)
    obtain ⟨b, hb⟩ := hK.bddAbove_image hc.norm.continuousOn
    exact ⟨b, fun x hx => hb (mem_image_of_mem _ hx)⟩
  choose b hb using hb
  obtain ⟨M, hM⟩ := (Set.finite_range b).bddAbove
  refine ⟨max 0 M, le_max_left _ _, fun k hk x hx i j α β => ?_⟩
  let p : Fin (r + 1) × Fin d × Fin d × Fin m × Fin m := (⟨k, Nat.lt_succ_of_le hk⟩, i, j, α, β)
  exact (hb p x (mem_univ_pi.mpr fun l => Ico_subset_Icc_self (hx l))).trans
    ((hM (mem_range_self p)).trans (le_max_right _ _))

variable {d m : ℕ}

private theorem coefficient_bound_zero {A : Coeff d m} {M : ℝ}
    (hA : SmoothCoefficients A) (hM : CoefficientBound 0 M A) (x : Point d)
    (i j : Fin d) (α β : Fin m) : ‖A x i j α β‖ ≤ M := by
  obtain ⟨y, hy, z, rfl⟩ := TorusCellRepresentative.proof d x
  rw [hA.1 y z]
  simpa using hM 0 le_rfl y hy i j α β

private abbrev FluxVec (d m : ℕ) := Vec (Fin d × Fin m)

private def coefficientMap (A : Coeff d m) (x : Point d) : FluxVec d m →ₗ[ℝ] FluxVec d m where
  toFun w := actOnGradient A (fun _ => w) x
  map_add' u v := by
    apply PiLp.ext
    rintro ⟨i, α⟩
    simp [actOnGradient, vec, mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    apply PiLp.ext
    rintro ⟨i, α⟩
    simp [actOnGradient, vec, Finset.mul_sum, mul_left_comm]

private theorem coefficientMap_bound {A : Coeff d m} {M : ℝ} {x : Point d} (hM : 0 ≤ M)
    (hA : ∀ i j α β, ‖A x i j α β‖ ≤ M) (w : FluxVec d m) :
    ‖coefficientMap A x w‖ ≤ ((d : ℝ) * m) ^ 2 * M * ‖w‖ := by
  let c : ℝ := (d : ℝ) * m
  have hcoord (i : Fin d) (α : Fin m) :
      ‖coefficientMap A x w (i, α)‖ ≤ c * (M * ‖w‖) := by
    calc
      ‖coefficientMap A x w (i, α)‖ ≤
          ∑ j : Fin d, ∑ β : Fin m, ‖A x i j α β * w (j, β)‖ := by
        change ‖∑ j : Fin d, ∑ β : Fin m, A x i j α β * w (j, β)‖ ≤ _
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _)
      _ ≤ ∑ _j : Fin d, ∑ _β : Fin m, M * ‖w‖ := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun β _ => ?_
        rw [norm_mul]
        exact mul_le_mul (hA i j α β) (PiLp.norm_apply_le w (j, β)) (norm_nonneg _) hM
      _ = c * (M * ‖w‖) := by simp [c, mul_assoc]
  let b := EuclideanSpace.basisFun (Fin d × Fin m) ℝ
  calc
    ‖coefficientMap A x w‖ = ‖∑ p, (coefficientMap A x w p) • b p‖ := by
      congr 1
      exact (b.sum_repr (coefficientMap A x w)).symm
    _ ≤ ∑ p, ‖(coefficientMap A x w p) • b p‖ := norm_sum_le _ _
    _ ≤ ∑ _p : Fin d × Fin m, c * (M * ‖w‖) := by
      refine Finset.sum_le_sum fun p _ => ?_
      rw [norm_smul, b.orthonormal.norm_eq_one p, mul_one]
      exact hcoord p.1 p.2
    _ = _ := by simp [c, Fintype.card_prod, pow_two, mul_assoc]

private theorem coefficientMap_coercive {A : Coeff d m} {ℓ : ℝ}
    (hA : Elliptic ℓ A) (x : Point d) (w : FluxVec d m) :
    ℓ * inner ℝ w w ≤ inner ℝ (coefficientMap A x w) w := by
  have hn : gradientNormSq (fun i α => w (i, α)) = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    rfl
  have hp : energyForm A x (fun i α => w (i, α)) =
      inner ℝ (coefficientMap A x w) w := by
    simp only [energyForm, coefficientMap, LinearMap.coe_mk, AddHom.coe_mk, actOnGradient,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, vec, Fintype.sum_prod_type, Finset.mul_sum]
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
  rw [real_inner_self_eq_norm_sq, ← hn, ← hp]
  exact (hA.2 x _).1

private theorem liftAct_measurable {A : Coeff d m} (hA : SmoothCoefficients A)
    (n : Point d) (W : LiftLp d m) :
    AEStronglyMeasurable (liftAct A n W) (cylinderMeasure d) := by
  apply ((PiLp.continuous_toLp 2 (fun _ : Fin d × Fin m => ℝ)).measurable.comp_aemeasurable
    ?_).aestronglyMeasurable
  apply AEMeasurable.of_eval
  rintro ⟨i, α⟩
  apply Finset.aemeasurable_fun_sum
  intro j _
  apply Finset.aemeasurable_fun_sum
  intro β _
  exact (((hA.2 i j α β).continuous.comp
    (continuous_fst.sub (continuous_snd.smul continuous_const))).measurable.aemeasurable).mul
    ((PiLp.continuous_apply 2 (fun _ : Fin d × Fin m => ℝ) (j, β)).measurable.comp_aemeasurable
      (Lp.aestronglyMeasurable W).aemeasurable)

private theorem liftAct_memLp {A : Coeff d m} {M : ℝ} (hA : SmoothCoefficients A)
    (hM : 0 ≤ M) (hb : CoefficientBound 0 M A) (n : Point d) (W : LiftLp d m) :
    MemLp (liftAct A n W) 2 (cylinderMeasure d) :=
  (Lp.memLp W).of_le_mul (liftAct_measurable hA n W) (ae_of_all _ fun z =>
    coefficientMap_bound hM (coefficient_bound_zero hA hb (z.1 - z.2 • n)) (W z))

private def coefficientOnLp {A : Coeff d m} {M : ℝ} (hA : SmoothCoefficients A)
    (hM : 0 ≤ M) (hb : CoefficientBound 0 M A) (n : Point d) : LiftLp d m →L[ℝ] LiftLp d m := by
  let h := liftAct_memLp hA hM hb n
  let T : LiftLp d m →ₗ[ℝ] LiftLp d m :=
    { toFun := fun W => (h W).toLp (liftAct A n W)
      map_add' := fun U V => by
        apply Lp.ext
        filter_upwards [(h (U + V)).coeFn_toLp, Lp.coeFn_add U V,
          Lp.coeFn_add ((h U).toLp _) ((h V).toLp _), (h U).coeFn_toLp, (h V).coeFn_toLp]
          with z huv hsum hout hu hv
        rw [huv, hout, Pi.add_apply, hu, hv]
        change coefficientMap A (z.1 - z.2 • n) ((U + V) z) =
          coefficientMap A (z.1 - z.2 • n) (U z) + coefficientMap A (z.1 - z.2 • n) (V z)
        rw [hsum, Pi.add_apply, map_add]
      map_smul' := fun c U => by
        apply Lp.ext
        filter_upwards [(h (c • U)).coeFn_toLp, Lp.coeFn_smul c U,
          Lp.coeFn_smul c ((h U).toLp _), (h U).coeFn_toLp] with z hcu hsmul hout hu
        simp only [RingHom.id_apply]
        rw [hcu, hout, Pi.smul_apply, hu]
        change coefficientMap A (z.1 - z.2 • n) ((c • U) z) =
          c • coefficientMap A (z.1 - z.2 • n) (U z)
        rw [hsmul, Pi.smul_apply, map_smul] }
  let C : ℝ := ((d : ℝ) * m) ^ 2 * M
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine T.mkContinuous C fun W => ?_
  change ‖(h W).toLp (liftAct A n W)‖ ≤ C * ‖W‖
  rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_ofReal hC, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top W))
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (h W).aestronglyMeasurable (ae_of_all _ fun z =>
      coefficientMap_bound hM (coefficient_bound_zero hA hb (z.1 - z.2 • n)) (W z)) 2)

private theorem coefficientOnLp_ae {A : Coeff d m} {M : ℝ} (hA : SmoothCoefficients A)
    (hM : 0 ≤ M) (hb : CoefficientBound 0 M A) (n : Point d) (W : LiftLp d m) :
    ⇑(coefficientOnLp hA hM hb n W) =ᵐ[cylinderMeasure d] liftAct A n W :=
  (liftAct_memLp hA hM hb n W).coeFn_toLp

private theorem coefficientOnLp_pair {A : Coeff d m} {M : ℝ} (hA : SmoothCoefficients A)
    (hM : 0 ≤ M) (hb : CoefficientBound 0 M A) (n : Point d) (W Z : LiftLp d m) :
    Integrable (fun z => inner ℝ (liftAct A n W z) (Z z)) (cylinderMeasure d) ∧
      inner ℝ (coefficientOnLp hA hM hb n W) Z =
        ∫ z, inner ℝ (liftAct A n W z) (Z z) ∂cylinderMeasure d := by
  have heq : (fun z => inner ℝ (coefficientOnLp hA hM hb n W z) (Z z)) =ᵐ[cylinderMeasure d]
      (fun z => inner ℝ (liftAct A n W z) (Z z)) :=
    (coefficientOnLp_ae hA hM hb n W).mono fun z hz => congrArg (fun a => inner ℝ a (Z z)) hz
  exact ⟨(L2.integrable_inner (𝕜 := ℝ) _ _).congr heq, integral_congr_ae heq⟩

private theorem coefficientOnLp_coercive {A : Coeff d m} {M ℓ : ℝ} (hA : SmoothCoefficients A)
    (hM : 0 ≤ M) (hb : CoefficientBound 0 M A) (he : Elliptic ℓ A) (n : Point d) (W : LiftLp d m) :
    ℓ * ‖W‖ ^ 2 ≤ inner ℝ (coefficientOnLp hA hM hb n W) W := by
  have hp := coefficientOnLp_pair hA hM hb n W W
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul, hp.2]
  exact integral_mono_ae ((L2.integrable_inner (𝕜 := ℝ) W W).const_mul ℓ) hp.1
    (ae_of_all _ fun z => coefficientMap_coercive he (z.1 - z.2 • n) (W z))

private theorem energy_norm {ℓ : ℝ} (hℓ : 0 < ℓ) {g w : LiftLp d m}
    (h : ℓ * ‖w‖ ^ 2 ≤ inner ℝ g w) : ‖w‖ ≤ ℓ⁻¹ * ‖g‖ := by
  by_cases hw : ‖w‖ = 0
  · rw [hw]
    positivity
  have hp : 0 < ‖w‖ := (norm_nonneg _).lt_of_ne' hw
  have hb := h.trans ((Real.le_norm_self _).trans (norm_inner_le_norm g w))
  rw [pow_two, ← mul_assoc] at hb
  rw [← div_eq_inv_mul, le_div_iff₀ hℓ, mul_comm ‖w‖ ℓ]
  exact (mul_le_mul_iff_left₀ hp).mp hb

/-- The closed projected-gradient space carries the coercive variational solution. -/
public theorem LiftEnergySolve.energyCore : LiftEnergySolve.Stmt := by
  intro d m bc A ℓ hA he n G
  obtain ⟨M, hM, hb⟩ := finiteCoefficient hA 0
  let S := liftEnergySpace (m := m) bc n
  let : CompleteSpace S := Submodule.isClosed_topologicalClosure _ |>.completeSpace_coe
  let T := coefficientOnLp hA hM hb n
  let B : S →L[ℝ] S →L[ℝ] ℝ :=
    (innerSL ℝ (E := LiftLp d m)).bilinearComp (T.comp S.subtypeL) S.subtypeL
  have hB (u v : S) : B u v = inner ℝ (T u.val) v.val := rfl
  have hc (u : S) : ℓ * ‖u‖ * ‖u‖ ≤ B u u := by
    rw [hB, mul_assoc, ← pow_two]
    exact coefficientOnLp_coercive hA hM hb he n u.val
  have hcoer : IsCoercive B := ⟨ℓ, he.1, hc⟩
  let L : S →L[ℝ] ℝ := (innerSL ℝ G).comp S.subtypeL
  let e := hcoer.continuousLinearEquivOfBilin
  let u := e.symm ((InnerProductSpace.toDual ℝ S).symm L)
  have hu (v : S) : B u v = L v := by
    rw [← hcoer.continuousLinearEquivOfBilin_apply]
    change inner ℝ (e (e.symm _)) v = L v
    rw [e.apply_symm_apply, InnerProductSpace.toDual_symm_apply]
  refine ⟨u.val, ⟨u.property, ?_⟩, ?_, ?_⟩
  · intro Z hZ
    have hp := coefficientOnLp_pair hA hM hb n u.val Z
    exact ⟨hp.1, L2.integrable_inner (𝕜 := ℝ) G Z, hp.2.symm.trans (hu ⟨Z, hZ⟩)⟩
  · exact energy_norm he.1 ((coefficientOnLp_coercive hA hM hb he n u.val).trans_eq (hu u))
  · intro V hV
    let v : S := ⟨V, hV.1⟩
    have hv (w : S) : B v w = L w :=
      (coefficientOnLp_pair hA hM hb n V w.val).2.trans (hV.2 w.val w.property).2.2
    have hev : (InnerProductSpace.toDual ℝ S).symm L = e v :=
      hcoer.unique_continuousLinearEquivOfBilin fun w =>
        (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)).trans (hv w).symm
    exact congrArg Subtype.val (e.injective (hev.symm.trans (e.apply_symm_apply _).symm))

private abbrev TorusCylinder (d : ℕ) := UnitAddTorus (Fin d) × ℝ

private def torusCylinderMeasure (d : ℕ) : Measure (TorusCylinder d) :=
  volume.prod (volume.restrict (Ioi 0))
private def quotientCylinder (z : Point d × ℝ) : TorusCylinder d := (cellQuotient z.1, z.2)
private def cellSection (x : UnitAddTorus (Fin d)) : Point d :=
  vec fun i => (AddCircle.equivIco (1 : ℝ) 0 (x i) : ℝ)
private def sectionCylinder (z : TorusCylinder d) : Point d × ℝ := (cellSection z.1, z.2)

private theorem quotientCylinder_mp (d : ℕ) :
    MeasurePreserving (quotientCylinder (d := d)) (cylinderMeasure d) (torusCylinderMeasure d) := by
  let : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩
  exact (TorusQuotientMeasure.proof d).1.prod (MeasurePreserving.id _)

private theorem sectionCylinder_rightInverse (z : TorusCylinder d) :
    quotientCylinder (sectionCylinder z) = z := by
  apply Prod.ext
  · funext i
    exact AddCircle.coe_equivIco
  · rfl
private theorem cellSection_cell (x : UnitAddTorus (Fin d)) : cellSection x ∈ cell d := by
  intro i
  simpa [cellSection, vec] using (AddCircle.equivIco (1 : ℝ) 0 (x i)).property

private theorem sectionCylinder_leftInverse (z : Point d × ℝ) (hz : z.1 ∈ cell d) :
    sectionCylinder (quotientCylinder z) = z := by
  apply Prod.ext
  · apply PiLp.ext
    intro i
    exact AddCircle.equivIco_coe_of_mem (by simpa using hz i)
  · rfl

private theorem ae_cylinder_cell (d : ℕ) :
    ∀ᵐ z ∂cylinderMeasure d, z.1 ∈ cell d := by
  have h : MeasurableSet (cell d) := by
    change MeasurableSet {x : Point d | ∀ i : Fin d, x i ∈ Ico (0 : ℝ) 1}
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun i : Fin d =>
      (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable measurableSet_Ico)
  exact (Measure.quasiMeasurePreserving_fst (μ := torus d)
    (ν := volume.restrict (Ioi (0 : ℝ)))).ae (ae_restrict_mem h)

private theorem sectionCylinder_mp (d : ℕ) :
    MeasurePreserving (sectionCylinder (d := d)) (torusCylinderMeasure d) (cylinderMeasure d) := by
  have hs : Measurable (sectionCylinder (d := d)) := by
    apply Measurable.prodMk _ measurable_snd
    apply (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable.comp
    exact Measurable.of_eval fun i => measurable_subtype_coe.comp
      ((AddCircle.measurableEquivIco (1 : ℝ) 0).measurable.comp ((measurable_pi_apply i).comp measurable_fst))
  refine ⟨hs, ?_⟩
  have hq := quotientCylinder_mp d
  rw [← hq.map_eq, Measure.map_map hs hq.measurable]
  have hae : sectionCylinder ∘ quotientCylinder =ᵐ[cylinderMeasure d] id :=
    (ae_cylinder_cell d).mono sectionCylinder_leftInverse
  rw [Measure.map_congr hae, Measure.map_id]

private theorem cellQuotient_add (x y : Point d) :
    cellQuotient (x + y) = cellQuotient x + cellQuotient y := by
  funext i
  exact AddCircle.coe_add (1 : ℝ) (x i) (y i)

private theorem cellQuotient_eq (x y : Point d) (h : cellQuotient x = cellQuotient y) :
    ∃ z : Fin d → ℤ, x = y + lattice z := by
  obtain ⟨u, hu, a, hxu⟩ := TorusCellRepresentative.proof d x
  obtain ⟨v, hv, b, hyv⟩ := TorusCellRepresentative.proof d y
  have hperiod (c : Fin d → ℤ) : cellQuotient (lattice c) = 0 := by
    funext i
    exact (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨c i, by simp [lattice, vec]⟩
  have huv : u = v := by
    have hq : cellQuotient u = cellQuotient v := by
      simpa [hxu, hyv, cellQuotient_add, hperiod] using h
    have heq : quotientCylinder (u, 0) = quotientCylinder (v, 0) := Prod.ext hq rfl
    exact congrArg Prod.fst ((sectionCylinder_leftInverse (u, 0) hu).symm.trans
      ((congrArg sectionCylinder heq).trans (sectionCylinder_leftInverse (v, 0) hv)))
  refine ⟨a - b, ?_⟩
  apply PiLp.ext
  intro i
  have hx := congrArg (fun w : Point d => w i) hxu
  have hy := congrArg (fun w : Point d => w i) hyv
  change x i = u i + (a i : ℝ) at hx
  change y i = v i + (b i : ℝ) at hy
  change x i = y i + ((a i - b i : ℤ) : ℝ)
  rw [huv] at hx
  push_cast
  linarith

private def torusTranslation (a : Point d) : C(TorusCylinder d, TorusCylinder d) where
  toFun z := (cellQuotient a + z.1, z.2)
  continuous_toFun := by
    have h : Continuous (fun z : TorusCylinder d => cellQuotient a + z.1) :=
      (continuous_const (y := cellQuotient a)).add (continuous_fst :
        Continuous (Prod.fst : TorusCylinder d → UnitAddTorus (Fin d)))
    exact h.prodMk continuous_snd
private theorem torusTranslation_mp (a : Point d) :
    MeasurePreserving (torusTranslation a) (torusCylinderMeasure d) (torusCylinderMeasure d) := by
  change MeasurePreserving (Prod.map (fun x => cellQuotient a + x) id) _ _
  exact (measurePreserving_add_left volume (cellQuotient a)).prod (MeasurePreserving.id _)

private def phaseMap (a : Point d) : Point d × ℝ → Point d × ℝ :=
  sectionCylinder ∘ torusTranslation a ∘ quotientCylinder
private theorem phaseMap_mp (a : Point d) :
    MeasurePreserving (phaseMap a) (cylinderMeasure d) (cylinderMeasure d) :=
  (sectionCylinder_mp d).comp ((torusTranslation_mp a).comp (quotientCylinder_mp d))
private def phaseTranslate (a : Point d) : LiftLp d m →ₗᵢ[ℝ] LiftLp d m :=
  Lp.compMeasurePreservingₗᵢ ℝ (phaseMap a) (phaseMap_mp a)

private theorem phaseTranslate_smooth {f : Point d × ℝ → FluxVec d m}
    (hf : MemLp f 2 (cylinderMeasure d))
    (hp : ∀ t > 0, Periodic (fun x => f (x, t))) (a : Point d) :
    ⇑(phaseTranslate a (hf.toLp f)) =ᵐ[cylinderMeasure d] fun z => f (z.1 + a, z.2) := by
  let s := sectionCylinder ∘ torusTranslation a ∘ quotientCylinder
  have hs : MeasurePreserving s (cylinderMeasure d) (cylinderMeasure d) :=
    (sectionCylinder_mp d).comp ((torusTranslation_mp a).comp (quotientCylinder_mp d))
  refine (Lp.coeFn_compMeasurePreserving (hf.toLp f) hs).trans
    ((show ⇑(hf.toLp f) ∘ s =ᵐ[cylinderMeasure d] f ∘ s from
      hs.quasiMeasurePreserving.ae hf.coeFn_toLp).trans ?_)
  let : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩
  have ht : ∀ᵐ z ∂cylinderMeasure d, z.2 ∈ Ioi (0 : ℝ) :=
    (Measure.quasiMeasurePreserving_snd (μ := torus d)
      (ν := volume.restrict (Ioi (0 : ℝ)))).ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [ht] with z hz
  have hq : cellQuotient (s z).1 = cellQuotient (z.1 + a) := by
    rw [cellQuotient_add, add_comm]
    exact congrArg Prod.fst (sectionCylinder_rightInverse (torusTranslation a (quotientCylinder z)))
  obtain ⟨k, hk⟩ := cellQuotient_eq _ _ hq
  change f ((s z).1, z.2) = f (z.1 + a, z.2)
  exact (congrArg (fun x => f (x, z.2)) hk).trans (hp z.2 hz _ k)

private theorem phaseTranslate_continuous (W : LiftLp d m) :
    Continuous fun a : Point d => phaseTranslate a W := by
  let Wq := Lp.compMeasurePreserving sectionCylinder (sectionCylinder_mp d) W
  have hcq : Continuous (cellQuotient (d := d)) :=
    continuous_pi fun i => (AddCircle.continuous_mk' (p := (1 : ℝ))).comp
      (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i)
  have hct : Continuous (torusTranslation (d := d)) := by
    let F : C(Point d × TorusCylinder d, TorusCylinder d) :=
      ⟨fun p => (cellQuotient p.1 + p.2.1, p.2.2),
        ((hcq.comp continuous_fst).add (continuous_fst.comp continuous_snd)).prodMk
          (continuous_snd.comp continuous_snd)⟩
    exact F.curry.continuous
  let : IsLocallyFiniteMeasure (torusCylinderMeasure d) := by
    unfold torusCylinderMeasure
    infer_instance
  have ht := Continuous.compMeasurePreservingLp (f := fun _ : Point d => Wq)
    continuous_const hct torusTranslation_mp (by simp)
  let pull : Lp (FluxVec d m) 2 (torusCylinderMeasure d) →ₗᵢ[ℝ] LiftLp d m :=
    Lp.compMeasurePreservingₗᵢ ℝ quotientCylinder (quotientCylinder_mp d)
  convert pull.continuous.comp ht using 1
  funext a
  change Lp.compMeasurePreserving _ _ W =
    Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ W))
  unfold phaseMap
  rw [Lp.compMeasurePreserving_comp_apply W (sectionCylinder_mp d)
    ((torusTranslation_mp a).comp (quotientCylinder_mp d)),
    Lp.compMeasurePreserving_comp_apply Wq (torusTranslation_mp a) (quotientCylinder_mp d)]

private theorem phaseTranslate_add (a b : Point d) (W : LiftLp d m) :
    phaseTranslate a (phaseTranslate b W) = phaseTranslate (a + b) W := by
  have heq : phaseMap b ∘ phaseMap a = phaseMap (a + b) := by
    funext z
    change sectionCylinder (torusTranslation b
      (quotientCylinder (sectionCylinder (torusTranslation a (quotientCylinder z))))) =
      sectionCylinder (torusTranslation (a + b) (quotientCylinder z))
    rw [sectionCylinder_rightInverse]
    congr 1
    apply Prod.ext
    · change cellQuotient b + (cellQuotient a + cellQuotient z.1) =
        cellQuotient (a + b) + cellQuotient z.1
      rw [cellQuotient_add, ← add_assoc, add_comm (cellQuotient b)]
    · rfl
  change Lp.compMeasurePreserving (phaseMap a) (phaseMap_mp a)
    (Lp.compMeasurePreserving (phaseMap b) (phaseMap_mp b) W) =
      Lp.compMeasurePreserving (phaseMap (a + b)) (phaseMap_mp (a + b)) W
  rw [← Lp.compMeasurePreserving_comp_apply]
  have hc {f g : Point d × ℝ → Point d × ℝ}
      (hf : MeasurePreserving f (cylinderMeasure d) (cylinderMeasure d))
      (hg : MeasurePreserving g (cylinderMeasure d) (cylinderMeasure d)) (h : f = g) :
      Lp.compMeasurePreserving f hf W = Lp.compMeasurePreserving g hg W := by
    subst g
    rfl
  exact hc _ _ heq

private theorem phaseTranslate_zero (W : LiftLp d m) : phaseTranslate 0 W = W := by
  have heq : ⇑(phaseTranslate 0 W) =ᵐ[cylinderMeasure d]
      W ∘ sectionCylinder ∘ torusTranslation 0 ∘ quotientCylinder :=
    Lp.coeFn_compMeasurePreserving _ _
  apply Lp.ext
  refine heq.trans ((ae_cylinder_cell d).mono fun z hz => ?_)
  have hq0 : cellQuotient (0 : Point d) = 0 := by
    funext i
    change ((0 : ℝ) : UnitAddCircle) = 0
    exact AddCircle.coe_zero (1 : ℝ)
  have ht : torusTranslation 0 (quotientCylinder z) = quotientCylinder z := by
    apply Prod.ext
    · change cellQuotient (0 : Point d) + cellQuotient z.1 = cellQuotient z.1
      rw [hq0, zero_add]
    · rfl
  change W (sectionCylinder (torusTranslation 0 (quotientCylinder z))) = W z
  rw [ht, sectionCylinder_leftInverse z hz]

private theorem liftTest_translate {bc : BoundaryCondition} {v : LiftFunction d m}
    (hv : LiftTest bc v) (a : Point d) :
    LiftTest bc (fun z => v (z + (a, 0))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨U, hU, hc, hs⟩ := hv.1
    have hshift : ContDiff ℝ ∞ (fun z : Point d × ℝ => z + (a, 0)) :=
      contDiff_id.add contDiff_const
    refine ⟨_, hU.preimage hshift.continuous, fun z hz => hc ?_, hs.comp hshift.contDiffOn ?_⟩
    · change 0 ≤ z.2 + 0
      simpa [cylinder] using hz
    · exact mapsTo_preimage _ _
  · intro t ht x z
    change v ((x + lattice z) + a, t + 0) = v (x + a, t + 0)
    rw [add_zero, add_right_comm x]
    exact hv.2.1 t ht (x + a) z
  · obtain ⟨R, hR⟩ := hv.2.2.1
    exact ⟨R, fun θ t ht => hR (θ + a) (t + 0) (by simpa using ht)⟩
  · intro hb θ
    change v (θ + a, (0 : ℝ) + 0) = 0
    simpa using hv.2.2.2 hb (θ + a)

private theorem liftGradient_periodic {bc : BoundaryCondition} {v : LiftFunction d m}
    (hv : LiftTest bc v) (n : Point d) {t : ℝ} (ht : 0 < t) :
    Periodic (fun x => liftStack (fun i => liftDeriv n i v) (x, t)) := by
  intro x k
  have hOpen : IsOpen {z : Point d × ℝ | 0 < z.2} :=
    isOpen_lt continuous_const continuous_snd
  have hn : {z : Point d × ℝ | 0 < z.2} ∈ 𝓝 (x, t) := hOpen.mem_nhds ht
  have hloc : (fun z : Point d × ℝ => v (z + (lattice k, 0))) =ᶠ[𝓝 (x, t)] v :=
    Filter.mem_of_superset hn fun z hz => by
      change v (z.1 + lattice k, z.2 + 0) = v z
      rw [add_zero]
      exact hv.2.1 z.2 (le_of_lt hz) z.1 k
  have hfd := hloc.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_right, show (x, t) + (lattice k, (0 : ℝ)) = (x + lattice k, t) by
    ext <;> simp] at hfd
  exact congrArg (fun L : (Point d × ℝ) →L[ℝ] Value m =>
    vec (fun p : Fin d × Fin m => L (project n (basis p.1), -n p.1) p.2)) hfd

private theorem phaseTranslate_mem {bc : BoundaryCondition} {n : Point d} {W : LiftLp d m}
    (hW : W ∈ liftEnergySpace bc n) (a : Point d) :
    phaseTranslate a W ∈ liftEnergySpace bc n := by
  let P : Set (LiftLp d m) := {w | ∃ v : LiftFunction d m, LiftTest bc v ∧
    ∃ h : MemLp (liftStack (fun i => liftDeriv n i v)) 2 (cylinderMeasure d),
      w = h.toLp (liftStack (fun i => liftDeriv n i v))}
  let T := (phaseTranslate (m := m) a).toContinuousLinearMap
  have hT : Submodule.span ℝ P ∈ Module.End.invtSubmodule T := by
    rw [Module.End.mem_invtSubmodule_iff_map_le, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro W' ⟨U, ⟨v, hv, h, rfl⟩, rfl⟩
    apply Submodule.subset_span
    refine ⟨fun z => v (z + (a, 0)), liftTest_translate hv a, ?_⟩
    have heq (z : Point d × ℝ) :
        liftStack (fun i => liftDeriv n i (fun z => v (z + (a, 0)))) z =
          liftStack (fun i => liftDeriv n i v) (z.1 + a, z.2) := by
      rw [show (z.1 + a, z.2) = z + (a, 0) by ext <;> simp]
      exact congrArg (fun L : (Point d × ℝ) →L[ℝ] Value m =>
        vec (fun p : Fin d × Fin m => L (project n (basis p.1), -n p.1) p.2))
        (fderiv_comp_add_right (a, (0 : ℝ)))
    have hcoe := (phaseTranslate_smooth h (fun _ ht => liftGradient_periodic hv n ht) a).trans
      (ae_of_all _ fun z => (heq z).symm)
    have hmem := (Lp.memLp (T (h.toLp _))).ae_eq hcoe
    exact ⟨hmem, Lp.ext (hcoe.trans hmem.coeFn_toLp.symm)⟩
  exact Submodule.topologicalClosure_mem_invtSubmodule hT hW

private def phaseQuotient (i : Fin d) (h : ℝ) (W : LiftLp d m) : LiftLp d m :=
  h⁻¹ • (phaseTranslate (h • basis i) W - W)

private theorem phaseQuotient_mem {bc : BoundaryCondition} {n : Point d} {W : LiftLp d m}
    (hW : W ∈ liftEnergySpace bc n) (i : Fin d) (h : ℝ) :
    phaseQuotient i h W ∈ liftEnergySpace bc n :=
  Submodule.smul_mem _ _ (Submodule.sub_mem _ (phaseTranslate_mem hW _) hW)

private theorem phaseTranslate_pair (a : Point d) (W Z : LiftLp d m) :
    inner ℝ (phaseTranslate a W) Z = inner ℝ W (phaseTranslate (-a) Z) := by
  have h := (phaseTranslate (d := d) (m := m) a).inner_map_map W (phaseTranslate (-a) Z)
  rw [phaseTranslate_add, add_neg_cancel, phaseTranslate_zero] at h
  exact h

private def phaseCommutator (T : LiftLp d m →L[ℝ] LiftLp d m) (i : Fin d) (h : ℝ)
    (W : LiftLp d m) : LiftLp d m :=
  h⁻¹ • (phaseTranslate (h • basis i) (T W) - T (phaseTranslate (h • basis i) W))

/-- The quotient equation includes the commutator with the shifted coefficient. -/
private theorem phaseQuotient_equation {bc : BoundaryCondition} {n : Point d}
    (T : LiftLp d m →L[ℝ] LiftLp d m) {W F : LiftLp d m}
    (hW : ∀ Z ∈ liftEnergySpace bc n, inner ℝ (T W) Z = inner ℝ F Z)
    (i : Fin d) (h : ℝ) (Z : LiftLp d m) (hZ : Z ∈ liftEnergySpace bc n) :
    inner ℝ (T (phaseQuotient i h W)) Z =
      inner ℝ (phaseQuotient i h F - phaseCommutator T i h W) Z := by
  have hshift : inner ℝ (phaseTranslate (h • basis i) (T W)) Z =
      inner ℝ (phaseTranslate (h • basis i) F) Z := by
    rw [phaseTranslate_pair, phaseTranslate_pair]
    exact hW _ (phaseTranslate_mem hZ _)
  simp only [phaseQuotient, phaseCommutator, map_smul, map_sub, real_inner_smul_left, inner_sub_left]
  rw [hshift, hW Z hZ]
  ring

private theorem energyEquation_inner {bc : BoundaryCondition} {A : Coeff d m} {M : ℝ}
    (hA : SmoothCoefficients A) (hM : 0 ≤ M) (hb : CoefficientBound 0 M A) (n : Point d)
    {G W : LiftLp d m} (hW : LiftEnergyEq bc A n G W) (Z : LiftLp d m)
    (hZ : Z ∈ liftEnergySpace bc n) :
    inner ℝ (coefficientOnLp hA hM hb n W) Z = inner ℝ G Z :=
  (coefficientOnLp_pair hA hM hb n W Z).2.trans (hW.2 Z hZ).2.2

private theorem phaseQuotient_bound {bc : BoundaryCondition} {A : Coeff d m} {M ℓ : ℝ}
    (hA : SmoothCoefficients A) (hM : 0 ≤ M) (hb : CoefficientBound 0 M A) (he : Elliptic ℓ A)
    {n : Point d} {G W : LiftLp d m} (hW : LiftEnergyEq bc A n G W) (i : Fin d) (h : ℝ) :
    ‖phaseQuotient i h W‖ ≤ ℓ⁻¹ *
      ‖phaseQuotient i h G - phaseCommutator (coefficientOnLp hA hM hb n) i h W‖ := by
  let Z := phaseQuotient i h W
  have hZ := phaseQuotient_mem hW.1 i h
  have hid := phaseQuotient_equation _ (energyEquation_inner hA hM hb n hW) i h Z hZ
  exact energy_norm he.1 ((coefficientOnLp_coercive hA hM hb he n Z).trans_eq hid)

/-- The strong limit of quotient loads gives the weak limit of the energy quotients. -/
private theorem phaseQuotient_limit {bc : BoundaryCondition} {A : Coeff d m} {M ℓ : ℝ}
    (hA : SmoothCoefficients A) (hM : 0 ≤ M) (hb : CoefficientBound 0 M A) (he : Elliptic ℓ A)
    {n : Point d} {G W : LiftLp d m} (hW : LiftEnergyEq bc A n G W) (i : Fin d)
    {F : LiftLp d m}
    (hF : Tendsto (fun h => phaseQuotient i h G -
      phaseCommutator (coefficientOnLp hA hM hb n) i h W) (𝓝[≠] (0 : ℝ)) (𝓝 F)) :
    ∃ V, LiftEnergyEq bc A n F V ∧
      Tendsto (fun h => phaseQuotient i h W) (𝓝[≠] (0 : ℝ)) (𝓝 V) := by
  obtain ⟨V, hV, _, _⟩ := LiftEnergySolve.energyCore d m bc A ℓ hA he n F
  let T := coefficientOnLp hA hM hb n
  let L := fun h => phaseQuotient i h G - phaseCommutator T i h W
  have hdiff (h : ℝ) : ‖phaseQuotient i h W - V‖ ≤ ℓ⁻¹ * ‖L h - F‖ := by
    let Z := phaseQuotient i h W - V
    have hZ : Z ∈ liftEnergySpace bc n := Submodule.sub_mem _ (phaseQuotient_mem hW.1 i h) hV.1
    have hv := energyEquation_inner hA hM hb n hV Z hZ
    have hw := phaseQuotient_equation T (energyEquation_inner hA hM hb n hW) i h Z hZ
    have hid : inner ℝ (T Z) Z = inner ℝ (L h - F) Z := by
      change inner ℝ (T (phaseQuotient i h W - V)) Z = _
      rw [map_sub, inner_sub_left, inner_sub_left, hw, hv]
    exact energy_norm he.1 ((coefficientOnLp_coercive hA hM hb he n Z).trans_eq hid)
  have hlim : Tendsto (fun h => phaseQuotient i h W) (𝓝[≠] (0 : ℝ)) (𝓝 V) := by
    rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) hdiff (by
      have hzero : Tendsto (fun h => L h - F) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        simpa using hF.sub (tendsto_const_nhds (x := F))
      simpa using (tendsto_const_nhds (x := ℓ⁻¹)).mul hzero.norm)
  exact ⟨V, hV, hlim⟩

private def normalInsert (n : Point d) (u : Value m) : FluxVec d m :=
  vec fun p => n p.1 * u p.2
private def normalContract (n : Point d) (w : FluxVec d m) : Value m :=
  vec fun α => ∑ i, n i * w (i, α)

private theorem normalBlock_action (A : Coeff d m) (x : Point d) (n : Point d)
    (u : Value m) :
    normalContract n (coefficientMap A x (normalInsert n u)) =
      vec ((normalBlock (A x) n).mulVec fun α => u α) := by
  apply PiLp.ext
  intro α
  change (∑ i : Fin d, n i * ∑ j : Fin d, ∑ β : Fin m,
    A x i j α β * (n j * u β)) =
      ∑ β : Fin m, (∑ i : Fin d, ∑ j : Fin d, n i * A x i j α β * n j) * u β
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem normalBlock_solve
    {A : Coeff d m} {ℓ : ℝ} (hA : Elliptic ℓ A)
    (x : Point d) (n : Point d) (hn : ‖n‖ = 1) (b : Value m) :
    let u : Value m := vec (((normalBlock (A x) n)⁻¹).mulVec fun α => b α)
    normalContract n (coefficientMap A x (normalInsert n u)) = b ∧
      ‖u‖ ≤ ℓ⁻¹ * ‖b‖ := by
  have h := CellNormalInverse.proof d m ℓ (A x) hA.1
    (fun _ ξ => (hA.2 x ξ).1) n hn
  refine ⟨?_, h.2 b⟩
  dsimp only
  rw [normalBlock_action]
  change vec ((normalBlock (A x) n).mulVec (((normalBlock (A x) n)⁻¹).mulVec fun α => b α)) = b
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h.1, Matrix.one_mulVec]
  rfl

private theorem integral_sq_toLp {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure X} {f : X → E}
    (hf : MemLp f 2 μ) :
    (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖hf.toLp f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx => by
    change ‖f x‖ ^ 2 = inner ℝ (hf.toLp f x) (hf.toLp f x)
    rw [hx, real_inner_self_eq_norm_sq])

private theorem l2_average {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : Measure X} [SFinite μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {f : Y × X → E} (hf : AEStronglyMeasurable f (ν.prod μ))
    (hrow : ∀ y, MemLp (fun x => f (y, x)) 2 μ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᵐ y ∂ν, ‖(hrow y).toLp (fun x => f (y, x))‖ ≤ C) :
    ∃ hm : MemLp (fun x => ∫ y, f (y, x) ∂ν) 2 μ,
      ‖hm.toLp (fun x => ∫ y, f (y, x) ∂ν)‖ ≤ C := by
  let g := fun p : Y × X => ‖f p‖ ^ 2
  have hgm : AEStronglyMeasurable g (ν.prod μ) := hf.norm.pow 2
  have hgrow (y : Y) : Integrable (fun x => g (y, x)) μ :=
    (memLp_two_iff_integrable_sq_norm (hrow y).aestronglyMeasurable).mp (hrow y)
  have hbound : ∀ᵐ y ∂ν, (∫ x, ‖g (y, x)‖ ∂μ) ≤ C ^ 2 := by
    filter_upwards [hb] with y hy
    simp only [g, Real.norm_of_nonneg (sq_nonneg _)]
    rw [integral_sq_toLp (hrow y)]
    exact pow_le_pow_left₀ (norm_nonneg _) hy _
  have hgi : Integrable g (ν.prod μ) :=
    (integrable_prod_iff hgm).mpr ⟨ae_of_all _ hgrow,
      (integrable_const (C ^ 2)).mono' hgm.norm.integral_prod_right' (by
        filter_upwards [hbound] with y hy
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        exact hy)⟩
  have hfc : ∀ᵐ x ∂μ, AEStronglyMeasurable (fun y => f (y, x)) ν := hf.prodMk_right
  have hcol : ∀ᵐ x ∂μ, ‖∫ y, f (y, x) ∂ν‖ ^ 2 ≤ ∫ y, g (y, x) ∂ν := by
    filter_upwards [hfc, hgi.prod_left_ae] with x hx hgx
    have hmem := (memLp_two_iff_integrable_sq_norm hx).mpr hgx
    have hconv : ConvexOn ℝ univ (fun v : E => ‖v‖ ^ 2) :=
      (convexOn_norm (convex_univ (𝕜 := ℝ) (E := E))).pow (fun _ _ => norm_nonneg _) _
    exact hconv.map_integral_le (continuous_norm.pow 2).continuousOn isClosed_univ
      (ae_of_all _ fun _ => mem_univ _) (hmem.integrable (by simp)) hgx
  have hmean : AEStronglyMeasurable (fun x => ∫ y, f (y, x) ∂ν) μ := hf.prod_swap.integral_prod_right'
  have hgmean := hgi.integral_prod_right
  have him : Integrable (fun x => ‖∫ y, f (y, x) ∂ν‖ ^ 2) μ := by
    apply hgmean.mono' (hmean.norm.pow 2)
    filter_upwards [hcol] with x hx
    change ‖‖∫ y, f (y, x) ∂ν‖ ^ 2‖ ≤ _
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  have hm := (memLp_two_iff_integrable_sq_norm hmean).mpr him
  refine ⟨hm, le_of_pow_le_pow_left₀ two_ne_zero hC ?_⟩
  rw [← integral_sq_toLp hm]
  calc
    _ ≤ ∫ x, ∫ y, g (y, x) ∂ν ∂μ := integral_mono_ae him hgmean hcol
    _ = ∫ y, ∫ x, g (y, x) ∂μ ∂ν := integral_integral_swap hgi.swap
    _ ≤ ∫ _ : Y, C ^ 2 ∂ν := by
      apply integral_mono_ae hgi.integral_prod_left (integrable_const _)
      filter_upwards [hbound] with y hy
      simpa only [g, Real.norm_of_nonneg (sq_nonneg _)] using hy
    _ = C ^ 2 := by simp

private def depthInterior (d : ℕ) : Set (Point d × ℝ) := {z | 0 < z.2}
private theorem depthInterior_open (d : ℕ) : IsOpen (depthInterior d) :=
  isOpen_lt continuous_const continuous_snd
private theorem ae_depthInterior (d : ℕ) : ∀ᵐ z ∂cylinderMeasure d, z ∈ depthInterior d :=
  (Measure.quasiMeasurePreserving_snd (μ := torus d) (ν := volume.restrict (Ioi (0 : ℝ)))).ae
    (ae_restrict_mem measurableSet_Ioi)

private instance cylinderMeasure_sFinite (d : ℕ) : SFinite (cylinderMeasure d) := by
  let : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩
  unfold cylinderMeasure
  infer_instance

private def unitIntervalMeasure : Measure ℝ := volume.restrict (Ioc 0 1)
private instance : IsProbabilityMeasure unitIntervalMeasure where
  measure_univ := by simp [unitIntervalMeasure, Measure.restrict_apply, Real.volume_Ioc]

private theorem phase_average_measurable {g : Point d × ℝ → FluxVec d m}
    (hg : ContinuousOn g (depthInterior d)) (a : Point d) (c : ℝ) :
    AEStronglyMeasurable (fun p : ℝ × (Point d × ℝ) =>
      g (p.2.1 + (p.1 • a), p.2.2) - c • g p.2)
        (unitIntervalMeasure.prod (cylinderMeasure d)) := by
  let S := {p : ℝ × (Point d × ℝ) | p.2 ∈ depthInterior d}
  let μ := unitIntervalMeasure.prod (cylinderMeasure d)
  have hS : MeasurableSet S := (depthInterior_open d).measurableSet.preimage measurable_snd
  have hμ : μ.restrict S = μ := Measure.restrict_eq_self_of_ae_mem
    ((Measure.quasiMeasurePreserving_snd (μ := unitIntervalMeasure)
      (ν := cylinderMeasure d)).ae (ae_depthInterior d))
  change AEStronglyMeasurable _ μ
  rw [← hμ]
  apply ContinuousOn.aestronglyMeasurable _ hS
  have ht : Continuous (fun p : ℝ × (Point d × ℝ) => (p.2.1 + p.1 • a, p.2.2)) :=
    ((continuous_fst.comp continuous_snd).add (continuous_fst.smul continuous_const)).prodMk
      (continuous_snd.comp continuous_snd)
  have htS : MapsTo (fun p : ℝ × (Point d × ℝ) => (p.2.1 + p.1 • a, p.2.2)) S
      (depthInterior d) := fun _ hp => hp
  exact (hg.comp ht.continuousOn htS).sub
    ((hg.comp continuous_snd.continuousOn (fun _ hp => hp)).const_smul c)

private theorem phase_axisFTC {f : Point d × ℝ → FluxVec d m}
    (hf : ContDiffOn ℝ ∞ f (depthInterior d)) (i : Fin d) {h : ℝ} (hh : h ≠ 0)
    {z : Point d × ℝ} (hz : z ∈ depthInterior d) :
    (∫ s, fderiv ℝ f (z.1 + s • (h • basis i), z.2) (liftAxis (some i))
      ∂unitIntervalMeasure) = h⁻¹ • (f (z.1 + h • basis i, z.2) - f z) := by
  let v := liftAxis (some i)
  let p := fun s : ℝ => (z.1 + s • (h • basis i), z.2)
  have hp (s : ℝ) : HasDerivAt p (h • v) s := by
    change HasDerivAt (fun s => (z.1 + s • (h • basis i), z.2)) (h • basis i, h * 0) s
    rw [mul_zero]
    have hd := HasDerivAt.prodMk (((hasDerivAt_id s).smul_const (h • basis i)).const_add z.1)
      (hasDerivAt_const s z.2)
    simpa only [id_eq, one_smul] using hd
  have hmem (s : ℝ) : p s ∈ depthInterior d := hz
  have hd (s : ℝ) : HasDerivAt (fun a => f (p a))
      (h • fderiv ℝ f (p s) v) s := by
    have ht := (hf.differentiableOn (by simp)).differentiableAt
      ((depthInterior_open d).mem_nhds (hmem s))
    have hd := ht.hasFDerivAt.comp_hasDerivAt s (hp s)
    change HasDerivAt (f ∘ p) (fderiv ℝ f (p s) (h • v)) s at hd
    rw [map_smul] at hd
    exact hd
  have hc : Continuous fun s => fderiv ℝ f (p s) v := by
    have hs' : ContDiffOn ℝ ∞ (fderiv ℝ f) (depthInterior d) :=
      hf.fderiv_of_isOpen (depthInterior_open d) (by simp)
    have hc' : ContinuousOn (fun z => fderiv ℝ f z v) (depthInterior d) :=
      hs'.continuousOn.clm_apply continuousOn_const
    exact hc'.comp_continuous (continuous_iff_continuousAt.mpr fun s => (hp s).continuousAt)
      (fun s => hmem s)
  have hit := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((hc.const_smul h).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_smul, intervalIntegral.integral_of_le zero_le_one] at hit
  have heq := congrArg (fun w : FluxVec d m => h⁻¹ • w) hit
  simpa [p, unitIntervalMeasure, smul_smul, inv_mul_cancel₀ hh] using heq

private theorem phaseQuotient_smooth_bound {f g : Point d × ℝ → FluxVec d m}
    (hs : ContDiffOn ℝ ∞ f (depthInterior d)) (hf : MemLp f 2 (cylinderMeasure d))
    (hg : MemLp g 2 (cylinderMeasure d))
    (hpf : ∀ t > 0, Periodic (fun x => f (x, t))) (hpg : ∀ t > 0, Periodic (fun x => g (x, t)))
    (i : Fin d) (hfg : ∀ z ∈ depthInterior d, g z = fderiv ℝ f z (liftAxis (some i)))
    {h : ℝ} (hh : h ≠ 0) (c : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ s ∈ Ioc (0 : ℝ) 1,
      ‖phaseTranslate (s • (h • basis i)) (hg.toLp g) - c • hg.toLp g‖ ≤ C) :
    ‖phaseQuotient i h (hf.toLp f) - c • hg.toLp g‖ ≤ C := by
  let a := h • basis i
  let k := fun p : ℝ × (Point d × ℝ) => g (p.2.1 + p.1 • a, p.2.2) - c • g p.2
  let Y := fun s : ℝ => phaseTranslate (s • a) (hg.toLp g) - c • hg.toLp g
  have hY (s : ℝ) : ⇑(Y s) =ᵐ[cylinderMeasure d] fun z => k (s, z) := by
    filter_upwards [Lp.coeFn_sub (phaseTranslate (s • a) (hg.toLp g)) (c • hg.toLp g),
      Lp.coeFn_smul c (hg.toLp g), phaseTranslate_smooth hg hpg (s • a), hg.coeFn_toLp]
      with z hsub hsmul htr hgz
    change (phaseTranslate (s • a) (hg.toLp g) - c • hg.toLp g) z = _
    rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, htr, hgz]
  have hrow (s : ℝ) : MemLp (fun z => k (s, z)) 2 (cylinderMeasure d) :=
    (Lp.memLp (Y s)).ae_eq (hY s)
  have hYr (s : ℝ) : (hrow s).toLp (fun z => k (s, z)) = Y s :=
    Lp.ext ((hrow s).coeFn_toLp.trans (hY s).symm)
  have hgc : ContinuousOn g (depthInterior d) := by
    have hs' : ContDiffOn ℝ ∞ (fderiv ℝ f) (depthInterior d) :=
      hs.fderiv_of_isOpen (depthInterior_open d) (by simp)
    exact (hs'.continuousOn.clm_apply continuousOn_const).congr hfg
  obtain ⟨hm, hbound⟩ := l2_average (phase_average_measurable hgc a c) hrow hC
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hsc => by
      rw [hYr]
      exact hb s hsc)
  have hquot := Lp.coeFn_smul h⁻¹ (phaseTranslate a (hf.toLp f) - hf.toLp f)
  have hieq : ⇑(phaseQuotient i h (hf.toLp f) - c • hg.toLp g) =ᵐ[cylinderMeasure d]
      fun z => ∫ s, k (s, z) ∂unitIntervalMeasure := by
    filter_upwards [hquot, Lp.coeFn_sub (phaseTranslate a (hf.toLp f)) (hf.toLp f),
      phaseTranslate_smooth hf hpf a, hf.coeFn_toLp, hg.coeFn_toLp, Lp.coeFn_smul c (hg.toLp g),
      Lp.coeFn_sub (phaseQuotient i h (hf.toLp f)) (c • hg.toLp g), ae_depthInterior d]
      with z hq hsub htr hfz hgz hsmul hsub' hz
    have hcont : Continuous fun s : ℝ => g (z.1 + s • a, z.2) :=
      hgc.comp_continuous ((continuous_const.add (continuous_id.smul continuous_const)).prodMk
        continuous_const) (fun _ => hz)
    have hint : Integrable (fun s : ℝ => g (z.1 + s • a, z.2)) unitIntervalMeasure :=
      (hcont.intervalIntegrable 0 1).1
    have hFTC := phase_axisFTC hs i hh hz
    have hfgeq (s : ℝ) : g (z.1 + s • a, z.2) =
        fderiv ℝ f (z.1 + s • a, z.2) (liftAxis (some i)) := hfg _ hz
    change (phaseQuotient i h (hf.toLp f) - c • hg.toLp g) z = _
    rw [hsub', Pi.sub_apply, hsmul, Pi.smul_apply, hgz]
    change (h⁻¹ • (phaseTranslate a (hf.toLp f) - hf.toLp f)) z - _ = _
    rw [hq, Pi.smul_apply, hsub, Pi.sub_apply, htr, hfz]
    simp only [k]
    rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [show (fun s : ℝ => g (z.1 + s • a, z.2)) =
      (fun s => fderiv ℝ f (z.1 + s • a, z.2) (liftAxis (some i))) by exact funext hfgeq, hFTC]
  have heq := Lp.ext (hieq.trans hm.coeFn_toLp.symm)
  rwa [heq]

private theorem phaseQuotient_smooth_limit {f g : Point d × ℝ → FluxVec d m}
    (hs : ContDiffOn ℝ ∞ f (depthInterior d)) (hf : MemLp f 2 (cylinderMeasure d))
    (hg : MemLp g 2 (cylinderMeasure d))
    (hpf : ∀ t > 0, Periodic (fun x => f (x, t))) (hpg : ∀ t > 0, Periodic (fun x => g (x, t)))
    (i : Fin d) (hfg : ∀ z ∈ depthInterior d, g z = fderiv ℝ f z (liftAxis (some i))) :
    Tendsto (fun h => phaseQuotient i h (hf.toLp f)) (𝓝[≠] (0 : ℝ)) (𝓝 (hg.toLp g)) := by
  have hc : Continuous (fun s : ℝ => phaseTranslate (s • basis i) (hg.toLp g)) :=
    (phaseTranslate_continuous _).comp (continuous_id.smul continuous_const)
  have h0 := hc.continuousAt (x := (0 : ℝ))
  rw [Metric.continuousAt_iff] at h0
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := h0 (ε / 2) (by positivity)
  have hδ' : Metric.ball 0 δ ∈ 𝓝[≠] (0 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ)
  filter_upwards [hδ', self_mem_nhdsWithin] with h hdist hh
  have hq := phaseQuotient_smooth_bound hs hf hg hpf hpg i hfg hh 1 (by positivity : 0 ≤ ε / 2)
    (fun s hs => by
      have hd : dist (s * h) 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg hs.1.le]
        exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans_lt (by
          simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hdist)
      have := hb hd
      simpa [dist_eq_norm, mul_smul, phaseTranslate_zero] using this.le)
  simpa only [dist_eq_norm, one_smul] using hq.trans_lt (half_lt_self hε)

/-- Compact depth support gives square integrability over the phase cell. -/
private theorem compactDepth_memLp {f : Point d × ℝ → FluxVec d m} {a b : ℝ}
    (ha : 0 < a) (hf : ContinuousOn f (depthInterior d))
    (hs : ∀ z, z.2 ∉ Icc a b → f z = 0) :
    MemLp f 2 (cylinderMeasure d) := by
  let e := PiLp.homeomorph 2 (fun _ : Fin d => ℝ)
  let K := e ⁻¹' (univ.pi fun _ => Icc (0 : ℝ) 1)
  let S := K ×ˢ Icc a b
  have hK : IsCompact K := e.isCompact_preimage.mpr (isCompact_univ_pi fun _ => isCompact_Icc)
  have hS : IsCompact S := hK.prod isCompact_Icc
  have hsub : S ⊆ depthInterior d := fun _ hz => ha.trans_le hz.2.1
  have hmeasure : cylinderMeasure d S < (∞ : ℝ≥0∞) := by
    let : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩
    calc
      _ ≤ cylinderMeasure d (univ ×ˢ Icc a b) := measure_mono (fun _ hz => ⟨mem_univ _, hz.2⟩)
      _ ≤ volume (Icc a b) := by
        simp only [cylinderMeasure, Measure.prod_prod, measure_univ, one_mul]
        exact Measure.restrict_le_self _
      _ < (∞ : ℝ≥0∞) := isCompact_Icc.measure_lt_top
  let : IsFiniteMeasure ((cylinderMeasure d).restrict S) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hcon := hf.mono hsub
  obtain ⟨C, hC⟩ := hS.bddAbove_image hcon.norm
  have hm : MemLp f 2 ((cylinderMeasure d).restrict S) :=
    MemLp.of_bound (hcon.aestronglyMeasurable hS.measurableSet) C
      ((ae_restrict_mem hS.measurableSet).mono fun x hx => hC (mem_image_of_mem _ hx))
  refine ((memLp_indicator_iff_restrict hS.measurableSet).mpr hm).ae_eq ?_
  filter_upwards [ae_cylinder_cell d] with z hz
  by_cases ht : z.2 ∈ Icc a b
  · have hKz : z.1 ∈ K := mem_univ_pi.mpr fun i => Ico_subset_Icc_self (hz i)
    exact indicator_of_mem (show z ∈ S from ⟨hKz, ht⟩) _
  · rw [indicator_of_notMem (fun hzS : z ∈ S => ht hzS.2), hs z ht]

private theorem derivative_periodic {f : Point d × ℝ → FluxVec d m}
    (hp : ∀ t > 0, Periodic (fun x => f (x, t))) (v : Point d × ℝ) :
    ∀ t > 0, Periodic (fun x => fderiv ℝ f (x, t) v) := by
  intro t ht x k
  have he : (fun z : Point d × ℝ => f (z + (lattice k, 0))) =ᶠ[𝓝 (x, t)] f := by
    apply Filter.mem_of_superset ((depthInterior_open d).mem_nhds ht)
    intro z hz
    change f (z.1 + lattice k, z.2 + 0) = f z
    rw [add_zero]
    exact hp z.2 hz z.1 k
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_right, show (x, t) + (lattice k, (0 : ℝ)) = (x + lattice k, t) by
    ext <;> simp] at hd
  exact congrArg (fun L : (Point d × ℝ) →L[ℝ] FluxVec d m => L v) hd

/-- The sign in the weak phase derivative comes from the inverse translation. -/
private theorem phaseWeakStep (i : Fin d) {W V : LiftLp d m}
    (h : Tendsto (fun a => phaseQuotient i a W) (𝓝[≠] (0 : ℝ)) (𝓝 V)) :
    LiftWeakStep (some i) W V := by
  rintro ψ ⟨U, hU, hc, hs⟩ hp ⟨a, b, ha, hsupport⟩
  let g := fun z => fderiv ℝ ψ z (liftAxis (some i))
  have hs' : ContDiffOn ℝ ∞ ψ (depthInterior d) :=
    hs.mono fun z hz => hc (show 0 ≤ z.2 from (show 0 < z.2 from hz).le)
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ ψ) (depthInterior d) :=
    hs'.fderiv_of_isOpen (depthInterior_open d) (by simp)
  have hg' : ContinuousOn g (depthInterior d) := hd.continuousOn.clm_apply continuousOn_const
  have hψ := compactDepth_memLp ha hs'.continuousOn (fun z hz => hsupport z.1 z.2 hz)
  have hg := compactDepth_memLp ha hg' (fun z hz => by
    have hloc : (ψ : Point d × ℝ → FluxVec d m) =ᶠ[𝓝 z] 0 := by
      apply Filter.mem_of_superset ((isClosed_Icc.preimage continuous_snd).isOpen_compl.mem_nhds hz)
      exact fun y hy => hsupport y.1 y.2 hy
    change fderiv ℝ ψ z (liftAxis (some i)) = 0
    rw [hloc.fderiv_eq, fderiv_zero]
    rfl)
  let X := hψ.toLp ψ
  let Y := hg.toLp g
  have hpg := derivative_periodic (fun t ht => hp t ht.le) (liftAxis (some i))
  have hlim := phaseQuotient_smooth_limit hs' hψ hg (fun t ht => hp t ht.le) hpg i (fun _ _ => rfl)
  have hn : Tendsto (fun t : ℝ => -t) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    have ht : Tendsto (fun t : ℝ => -t) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
    have hm : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), t ∈ ({0} : Set ℝ)ᶜ := self_mem_nhdsWithin
    exact tendsto_nhdsWithin_iff.mpr ⟨ht.mono_left nhdsWithin_le_nhds,
      hm.mono fun x hx => show -x ≠ 0 from neg_ne_zero.mpr hx⟩
  have h1 : Tendsto (fun t => inner ℝ (phaseQuotient i t W) X) (𝓝[≠] (0 : ℝ))
      (𝓝 (inner ℝ V X)) := h.inner tendsto_const_nhds
  have h2 : Tendsto (fun t => -inner ℝ W (phaseQuotient i (-t) X)) (𝓝[≠] (0 : ℝ))
      (𝓝 (-inner ℝ W Y)) := (tendsto_const_nhds.inner (hlim.comp hn)).neg
  have heq (t : ℝ) : inner ℝ (phaseQuotient i t W) X =
      -inner ℝ W (phaseQuotient i (-t) X) := by
    simp only [phaseQuotient, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
      inner_sub_right, phaseTranslate_pair, neg_smul, inv_neg, inner_neg_right]
    ring
  have hpair := tendsto_nhds_unique h1 (h2.congr (fun t => (heq t).symm))
  have hWX : (fun z => inner ℝ (W z) (Y z)) =ᵐ[cylinderMeasure d]
      fun z => inner ℝ (W z) (g z) :=
    hg.coeFn_toLp.mono fun z hz => congrArg (inner ℝ (W z)) hz
  have hVX : (fun z => inner ℝ (V z) (X z)) =ᵐ[cylinderMeasure d]
      fun z => inner ℝ (V z) (ψ z) :=
    hψ.coeFn_toLp.mono fun z hz => congrArg (inner ℝ (V z)) hz
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) W Y).congr hWX,
    (L2.integrable_inner (𝕜 := ℝ) V X).congr hVX, ?_⟩
  rw [L2.inner_def, L2.inner_def, integral_congr_ae hWX, integral_congr_ae hVX] at hpair
  linarith

private theorem phaseTranslate_coefficient {A : Coeff d m} {M : ℝ}
    (hs : SmoothCoefficients A) (hm : 0 ≤ M) (hb : CoefficientBound 0 M A)
    (n a : Point d) (W : LiftLp d m) :
    ⇑(phaseTranslate a (coefficientOnLp hs hm hb n W)) =ᵐ[cylinderMeasure d]
      liftAct (fun x => A (x + a)) n (phaseTranslate a W) := by
  have he1 : ⇑(phaseTranslate a (coefficientOnLp hs hm hb n W)) =ᵐ[cylinderMeasure d]
      ⇑(coefficientOnLp hs hm hb n W) ∘ phaseMap a := Lp.coeFn_compMeasurePreserving _ _
  have he2 : ⇑(coefficientOnLp hs hm hb n W) ∘ phaseMap a =ᵐ[cylinderMeasure d]
      liftAct A n W ∘ phaseMap a :=
    (phaseMap_mp a).quasiMeasurePreserving.ae (coefficientOnLp_ae hs hm hb n W)
  have he3 : ⇑(phaseTranslate a W) =ᵐ[cylinderMeasure d] W ∘ phaseMap a :=
    Lp.coeFn_compMeasurePreserving _ _
  filter_upwards [he1, he2, he3] with z hu hv hw
  have hq : cellQuotient (phaseMap a z).1 = cellQuotient (z.1 + a) := by
    rw [cellQuotient_add, add_comm]
    exact congrArg Prod.fst (sectionCylinder_rightInverse (torusTranslation a (quotientCylinder z)))
  obtain ⟨k, hk⟩ := cellQuotient_eq _ _ hq
  have ht : (phaseMap a z).2 = z.2 := rfl
  have hx : ((z.1 + a) + lattice k - z.2 • n) = (z.1 - z.2 • n + a) + lattice k := by
    abel
  rw [hu, hv]
  unfold liftAct
  simp only [Function.comp_apply] at hw ⊢
  rw [hw, ht, hk, hx]
  unfold actOnGradient
  rw [hs.1]

private def coefficientQuotient (A : Coeff d m) (i : Fin d) (h : ℝ) : Coeff d m :=
  fun x j k α β => h⁻¹ * (A (x + h • basis i) j k α β - A x j k α β)

private theorem phaseCommutator_ae {A : Coeff d m} {M : ℝ}
    (hs : SmoothCoefficients A) (hm : 0 ≤ M) (hb : CoefficientBound 0 M A)
    (n : Point d) (i : Fin d) (h : ℝ) (W : LiftLp d m) :
    ⇑(phaseCommutator (coefficientOnLp hs hm hb n) i h W) =ᵐ[cylinderMeasure d]
      liftAct (coefficientQuotient A i h) n (phaseTranslate (h • basis i) W) := by
  let T := coefficientOnLp hs hm hb n
  let a := h • basis i
  let U := phaseTranslate a W
  filter_upwards [Lp.coeFn_smul h⁻¹ (phaseTranslate a (T W) - T U),
    Lp.coeFn_sub (phaseTranslate a (T W)) (T U), phaseTranslate_coefficient hs hm hb n a W,
    coefficientOnLp_ae hs hm hb n U] with z hsm hsub htr hT
  change (h⁻¹ • (phaseTranslate a (T W) - T U)) z = _
  rw [hsm, Pi.smul_apply, hsub, Pi.sub_apply, htr, hT]
  apply PiLp.ext
  rintro ⟨j, α⟩
  simp only [liftAct, actOnGradient, coefficientQuotient, vec, WithLp.ofLp_toLp,
    PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun β _ => ?_
  dsimp [U, a]
  ring

end BoundaryLayers
