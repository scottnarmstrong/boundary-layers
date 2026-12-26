/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Cell.Effective.EffectiveIdentity

import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.PeriodicParts.Main

/-! Separate lower and upper bounds for the effective energy (SLN L840–850,
KLS L485–499), and coercivity of the normal block (AKMP L1030–1032). -/

open MeasureTheory
open scoped ContDiff

noncomputable section

namespace BoundaryLayers

open scoped BigOperators

private theorem normal_energy {d m : ℕ} (H : Tensor d m) (n : Point d) (a : Value m) :
    energyForm (fun _ => H) 0 (fun i α => n i * a α) =
      inner ℝ a (vec ((normalBlock H n).mulVec fun α => a α)) := by
  classical
  simp only [energyForm, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.mulVec, dotProduct, normalBlock, Matrix.of_apply, vec, Finset.sum_mul]
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
    enter [2, α]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, α]
    rw [Finset.sum_comm]
  congr 1
  ext α
  congr 1
  ext β
  congr 1
  ext i
  congr 1
  ext j
  ring

private theorem normal_sq {d m : ℕ} (n : Point d) (a : Value m) :
    gradientNormSq (fun i α => n i * a α) = ‖n‖ ^ 2 * ‖a‖ ^ 2 := by
  simp only [gradientNormSq, EuclideanSpace.real_norm_sq_eq, mul_pow,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

public theorem EffectiveCell.normal_inverse : CellNormalInverse.Stmt := by
  intro d m ell H hell hH n hn
  let B := normalBlock H n
  have bound (a : Value m) : ell * ‖a‖ ≤ ‖vec (B.mulVec fun α => a α)‖ := by
    by_cases ha : a = 0
    · simp [ha]
    have hap : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have hc := hH 0 (fun i α => n i * a α)
    rw [normal_sq, hn, one_pow, one_mul, normal_energy] at hc
    have hs := hc.trans (real_inner_le_norm a (vec (B.mulVec fun α => a α)))
    apply le_of_mul_le_mul_left _ hap
    simpa only [sq, ← mul_assoc, mul_comm ‖a‖ ell] using hs
  have hB : IsUnit B.det := by
    apply B.isUnit_iff_isUnit_det.mp
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro a b hab
    have hz : B.mulVec (a - b) = 0 := by rw [Matrix.mulVec_sub, hab, sub_self]
    have hle := bound (vec (a - b))
    change ell * ‖vec (a - b)‖ ≤ ‖vec (B.mulVec (a - b))‖ at hle
    rw [hz] at hle
    have hvec : vec (a - b) = 0 := by
      apply norm_eq_zero.mp
      have hzero : vec (0 : Fin m → ℝ) = 0 := rfl
      rw [hzero, norm_zero] at hle
      exact le_antisymm (nonpos_of_mul_nonpos_right hle hell) (norm_nonneg _)
    exact sub_eq_zero.mp (WithLp.toLp_injective 2 hvec)
  refine ⟨hB, fun b => ?_⟩
  have hb := bound (vec (B⁻¹.mulVec fun α => b α))
  change ell * ‖vec (B⁻¹.mulVec fun α => b α)‖ ≤
    ‖vec (B.mulVec (B⁻¹.mulVec fun α => b α))‖ at hb
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hB, Matrix.one_mulVec] at hb
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀' hell).2 hb

open EffectiveCell

variable {d m : ℕ}

private theorem dot_cont {P Q : Point d → Index d m → ℝ}
    (hP : ∀ a, Continuous (fun y => P y a)) (hQ : ∀ a, Continuous (fun y => Q y a)) :
    Continuous (fun y => dot (P y) (Q y)) :=
  continuous_finsetSum _ fun a _ => (hP a).mul (hQ a)

private theorem integral_dot (P : Index d m → ℝ) {F : Point d → Index d m → ℝ}
    (hF : ∀ a, Continuous (fun y => F y a)) :
    (∫ y, dot P (F y) ∂torus d) = dot P (fun a => ∫ y, F y a ∂torus d) := by
  unfold dot
  rw [integral_finsetSum (f := fun a y => P a * F y a) _ fun a _ =>
    integrable_cell (continuous_const.mul (hF a))]
  simp_rw [integral_const_mul]

private theorem dot_weighted (P w : Index d m → ℝ) (F : Index d m → Index d m → ℝ) :
    dot P (fun a => ∑ b, w b * F b a) = ∑ b, w b * dot P (F b) := by
  simp only [dot, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  ring

private theorem dot_energy (A : Coeff d m) (y : Point d) (P : Index d m → ℝ) :
    dot P (applyTensor (A y) P) = energyForm A y (fun i α => P (i, α)) := by
  simp only [dot, applyTensor, Fintype.sum_prod_type, Finset.mul_sum, energyForm]
  conv_rhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => ?_
  ring

private theorem dot_norm (P : Index d m → ℝ) :
    dot P P = gradientNormSq (fun i α => P (i, α)) := by
  simp only [dot, gradientNormSq, Fintype.sum_prod_type, sq]

private theorem dot_nonneg (P : Index d m → ℝ) : 0 ≤ dot P P := by
  exact Finset.sum_nonneg fun a _ => mul_self_nonneg (P a)

private theorem weighted_corrector {A : Coeff d m} {χ : Corrector d m}
    (hχ : IsCorrector A χ) (P : Index d m → ℝ) :
    let u : Field d m := fun y => ∑ b, P b • χ b.1 b.2 y
    TorusSmooth u ∧ ∀ y a, P a + grad u y a = ∑ b, P b * columnGrad χ b y a := by
  classical
  dsimp only
  refine ⟨⟨ContDiff.sum fun b _ => (hχ b.1 b.2).1.const_smul (P b), ?_⟩, ?_⟩
  · intro y z
    simp_rw [(hχ _ _).2.1 y z]
  · intro y a
    have hd (b : Index d m) : DifferentiableAt ℝ (χ b.1 b.2) y :=
      (hχ b.1 b.2).1.differentiable (by simp) y
    have hs := fderiv_fun_sum (u := Finset.univ) (fun b _ => (hd b).const_smul (P b))
    have hgrad : grad (fun y => ∑ b, P b • χ b.1 b.2 y) y a =
        ∑ b, P b * grad (χ b.1 b.2) y a := by
      change (fderiv ℝ (fun x => ∑ b, (P b • χ b.1 b.2) x) y (basis a.1)) a.2 = _
      rw [hs]
      simp_rw [fderiv_const_smul (hd _)]
      simp only [sum_apply, smul_apply]
      change (EuclideanSpace.proj a.2) (∑ b, P b • fderiv ℝ (χ b.1 b.2) y (basis a.1)) = _
      simp only [map_sum, map_smul, smul_eq_mul]
      rfl
    rw [hgrad]
    simp only [columnGrad, unitGradient, mul_add, Finset.sum_add_distrib, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem flux_weighted {A : Coeff d m} {χ : Corrector d m} (hχ : IsCorrector A χ)
    (P : Index d m → ℝ) {G : Point d → Index d m → ℝ}
    (hG : ∀ y a, G y a = ∑ b, P b * columnGrad χ b y a) (y : Point d) (a : Index d m) :
    applyTensor (A y) (G y) a = ∑ b, P b * columnFlux A χ b a y := by
  simp only [columnFlux_eq hχ, applyTensor, hG, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  ring

private theorem cell_measurable (d : ℕ) : MeasurableSet (cell d) := by
  have heq : cell d = ⋂ i : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Set.Ico 0 1 := by
    ext x
    simp [cell]
  rw [heq]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Ico.preimage (EuclideanSpace.proj i).continuous.measurable

private theorem scaled_young {t M h : ℝ} (ht : 0 < t) (hh : |h| ≤ M) (p q : ℝ) :
    2 * (p * h * q) ≤ (M ^ 2 / t) * p ^ 2 + t * q ^ 2 := by
  have hh2 : h ^ 2 ≤ M ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg h) hh 2
  apply le_of_mul_le_mul_left _ ht
  have hm : t * ((M ^ 2 / t) * p ^ 2 + t * q ^ 2) = M ^ 2 * p ^ 2 + (t * q) ^ 2 := by
    field_simp
  rw [hm]
  nlinarith [sq_nonneg (t * q - p * h), mul_le_mul_of_nonneg_right hh2 (sq_nonneg p)]

private theorem upper_test {ell M t : ℝ} (ht : 0 < t)
    (hc : (Fintype.card (Index d m) : ℝ) * t ≤ ell)
    {H : Tensor d m} (hH : ∀ a b : Index d m, |H a.1 b.1 a.2 b.2| ≤ M)
    (P G : Index d m → ℝ) :
    2 * dot P (applyTensor H G) ≤
      ((Fintype.card (Index d m) : ℝ) * (M ^ 2 / t)) * dot P P + ell * dot G G := by
  calc
    _ = ∑ a, ∑ b, 2 * (P a * H a.1 b.1 a.2 b.2 * G b) := by
      simp only [dot, applyTensor, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    _ ≤ ∑ a, ∑ b, ((M ^ 2 / t) * P a ^ 2 + t * G b ^ 2) :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
        scaled_young ht (hH a b) (P a) (G b)
    _ = ((Fintype.card (Index d m) : ℝ) * (M ^ 2 / t)) * dot P P +
        ((Fintype.card (Index d m) : ℝ) * t) * dot G G := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        dot, sq, ← Finset.mul_sum, mul_assoc]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hc (dot_nonneg G)) _

/-- The lower bound uses the zero average of the corrector gradient. The upper bound
uses Young's inequality on the mixed pairing and the full coefficient bound. -/
public theorem CellHomogenizedEnergy.of_inputs (hDefect : CellFluxDefect.Stmt) :
    CellHomogenizedEnergy.Stmt := by
  intro d m ell M hell _hM
  let N : ℝ := Fintype.card (Index d m)
  let t := ell / (N + 1)
  let U := N * (M ^ 2 / t)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have ht : 0 < t := div_pos hell (by positivity)
  have hU : 0 ≤ U := mul_nonneg hN (div_nonneg (sq_nonneg M) ht.le)
  have hNt : N * t ≤ ell := by
    dsimp [t]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < N + 1)]
    linarith
  refine ⟨1 + U, by linarith, ?_⟩
  intro A χ hEll hA hB hχ y ξ
  let P : Index d m → ℝ := fun a => ξ a.1 a.2
  let u : Field d m := fun x => ∑ b : Index d m, P b • χ b.1 b.2 x
  let G (x : Point d) (a : Index d m) := P a + grad u x a
  let F (x : Point d) := applyTensor (A x) (G x)
  obtain ⟨hu, hG⟩ := weighted_corrector hχ P
  have hF (x : Point d) (a : Index d m) :
      F x a = ∑ b, P b * columnFlux A χ b a x := flux_weighted hχ P hG x a
  change TorusSmooth u at hu
  have cFlux b a := continuous_columnFlux hDefect hA hχ b a
  have cGrad (a : Index d m) : Continuous (fun x => grad u x a) := continuous_grad hu.1 a
  have cG (a : Index d m) : Continuous (fun x => G x a) := continuous_const.add (cGrad a)
  have cF (a : Index d m) : Continuous (fun x => F x a) := by
    simp_rw [hF]
    exact continuous_finsetSum _ fun b _ => continuous_const.mul (cFlux b a)
  have hAvg (a : Index d m) : (∫ x, F x a ∂torus d) = applyTensor (effective A χ) P a := by
    simp_rw [hF]
    rw [integral_finsetSum (f := fun b x => P b * columnFlux A χ b a x) _ fun b _ =>
      integrable_cell (continuous_const.mul (cFlux b a))]
    simp only [integral_const_mul, applyTensor, columnFlux, effective, Matrix.of_apply, average]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  have hEnergy : (∫ x, dot P (F x) ∂torus d) = energyForm (fun _ => effective A χ) y ξ := by
    rw [integral_dot (F := F) P cF]
    simp_rw [hAvg]
    exact dot_energy (fun _ => effective A χ) y P
  have hTest : (∫ x, dot (grad u x) (F x) ∂torus d) = 0 := by
    have hF' (x : Point d) : F x = fun a => ∑ b, P b * columnFlux A χ b a x :=
      funext (hF x)
    simp_rw [hF', dot_weighted]
    rw [integral_finsetSum (f := fun b x => P b *
      dot (grad u x) (fun a => columnFlux A χ b a x)) _ fun b _ =>
      integrable_cell (continuous_const.mul (dot_cont cGrad (cFlux b)))]
    simp_rw [integral_const_mul, column_test hDefect hA hχ _ hu, mul_zero, Finset.sum_const_zero]
  have hInsert (x : Point d) : dot (G x) (F x) = dot P (F x) + dot (grad u x) (F x) := by
    simp only [dot, G, add_mul, Finset.sum_add_distrib]
  have cPF : Continuous (fun x => dot P (F x)) := dot_cont (fun _ => continuous_const) cF
  have cGradF : Continuous (fun x => dot (grad u x) (F x)) := dot_cont cGrad cF
  have cGG : Continuous (fun x => dot (G x) (G x)) := dot_cont cG cG
  have hEq : (∫ x, dot (G x) (F x) ∂torus d) = energyForm (fun _ => effective A χ) y ξ := by
    simp_rw [hInsert]
    rw [integral_add (integrable_cell cPF) (integrable_cell cGradF), hEnergy, hTest, add_zero]
  have hMeanGrad (a : Index d m) : (∫ x, grad u x a ∂torus d) = 0 := by
    obtain ⟨hi, hz⟩ := TorusAverageDeriv.proof d u hu a.1
    change (∫ x, (EuclideanSpace.proj a.2) (derivCoord a.1 u x) ∂torus d) = 0
    rw [(EuclideanSpace.proj a.2).integral_comp_comm hi, ← average, hz, map_zero]
  have mass := (TorusQuotientMeasure.proof d).2
  let : IsFiniteMeasure (torus d) := ⟨by rw [mass]; exact ENNReal.one_lt_top⟩
  have intConst (c : ℝ) : (∫ _ : Point d, c ∂torus d) = c := by
    simp [integral_const, Measure.real, mass]
  have hSq : dot P P ≤ ∫ x, dot (G x) (G x) ∂torus d := by
    have hexpand (x : Point d) : dot (G x) (G x) =
        dot P P + 2 * dot P (grad u x) + dot (grad u x) (grad u x) := by
      simp only [dot, G, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    have cMixed : Continuous (fun x => dot P (grad u x)) :=
      dot_cont (P := fun _ => P) (fun _ => continuous_const) cGrad
    have cMixed₂ : Continuous (fun x => 2 * dot P (grad u x)) :=
      continuous_const.mul cMixed
    have cPartial : Continuous (fun x => dot P P + 2 * dot P (grad u x)) :=
      continuous_const.add cMixed₂
    have cGradGrad : Continuous (fun x => dot (grad u x) (grad u x)) :=
      dot_cont cGrad cGrad
    have hZero : (∫ x, dot P (grad u x) ∂torus d) = 0 := by
      rw [integral_dot P cGrad]
      simp [hMeanGrad, dot]
    simp_rw [hexpand]
    rw [integral_add (integrable_cell cPartial) (integrable_cell cGradGrad),
      integral_add (integrable_const (dot P P)) (integrable_cell cMixed₂),
      intConst, integral_const_mul, hZero, mul_zero, add_zero]
    exact le_add_of_nonneg_right (integral_nonneg fun x => dot_nonneg (grad u x))
  have cEll : Continuous (fun x => ell * dot (G x) (G x)) := continuous_const.mul cGG
  have hCoer : ell * (∫ x, dot (G x) (G x) ∂torus d) ≤
      energyForm (fun _ => effective A χ) y ξ := by
    rw [← hEq, ← integral_const_mul]
    have cGF : Continuous (fun x => dot (G x) (F x)) := dot_cont cG cF
    apply integral_mono (integrable_cell cEll) (integrable_cell cGF)
    intro x
    change ell * dot (G x) (G x) ≤ dot (G x) (applyTensor (A x) (G x))
    rw [dot_norm, dot_energy]
    exact (hEll.2 x _).1
  constructor
  · rw [← dot_norm P]
    exact (mul_le_mul_of_nonneg_left hSq hell.le).trans hCoer
  · have cLower : Continuous (fun x => 2 * dot P (F x)) := continuous_const.mul cPF
    have cUpper : Continuous (fun x => U * dot P P + ell * dot (G x) (G x)) :=
      continuous_const.add cEll
    have hYoung : (∫ x, 2 * dot P (F x) ∂torus d) ≤
        ∫ x, U * dot P P + ell * dot (G x) (G x) ∂torus d := by
      apply integral_mono_ae (integrable_cell cLower) (integrable_cell cUpper)
      filter_upwards [ae_restrict_mem (μ := volume) (cell_measurable d)] with x hx
      refine upper_test ht hNt (fun a b => ?_) P (G x)
      simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
        hB 0 le_rfl x hx a.1 b.1 a.2 b.2
    rw [integral_const_mul, hEnergy, integral_add (integrable_const (U * dot P P))
      (integrable_cell cEll), intConst, integral_const_mul] at hYoung
    rw [← dot_norm P]
    have hBound : energyForm (fun _ => effective A χ) y ξ ≤ U * dot P P := by linarith
    exact hBound.trans (mul_le_mul_of_nonneg_right (by linarith) (dot_nonneg P))

end BoundaryLayers
