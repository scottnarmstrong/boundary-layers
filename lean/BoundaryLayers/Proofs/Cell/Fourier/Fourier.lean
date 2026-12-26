/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Cell.Fourier
public import BoundaryLayers.Statements.Cell.Torus
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Log

/-!
# Fourier calculus on the unit cell

The periodic Fourier expansion and repeated differentiation occur in AKMP L421–468.
The cell and mean conventions are those of SZ17 L164–174 and SZ16 L162–164.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators ContDiff RealInnerProductSpace

namespace BoundaryLayers

private theorem integrable_torus_of_continuous {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] {f : Point d → E} (hf : Continuous f) :
    Integrable f (torus d) := by
  let K : Set (Fin d → ℝ) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hcompact := hK.image (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin d => ℝ))
  exact (hf.continuousOn.integrableOn_compact hcompact).mono_set
    (fun x hx => ⟨fun i => x i, fun i _ => ⟨(hx i).1, (hx i).2.le⟩, rfl⟩)

private theorem average_fderiv_eq_zero (havg : TorusAverageDeriv.Stmt.{0}) {d : ℕ}
    {f : Point d → ℂ} (hf : TorusSmooth f) (v : Point d) :
    average (fun x => fderiv ℝ f x v) = 0 := by
  have hv : (∑ i : Fin d, v i • basis i) = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, basis] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
  have hsum : (fun x => fderiv ℝ f x v) =
      fun x => ∑ i : Fin d, v i • derivCoord i f x := by
    funext x
    conv_lhs => rw [← hv]
    simp [derivCoord]
  rw [hsum, average, integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro i _
    rw [integral_smul]
    change v i • average (derivCoord i f) = 0
    rw [(havg d f hf i).2, smul_zero]
  · exact fun i _ => ((havg d f hf i).1).smul (v i)

private theorem cellSymbol_neg_frequency {d : ℕ} (z : Fin d → ℤ) (v : Point d) :
    cellSymbol (-z) v = -cellSymbol z v := by
  have hz : lattice (-z) = -lattice z := by
    ext i
    exact Int.cast_neg (z i)
  simp [cellSymbol, hz, mul_neg]

public theorem TorusFourierDerivative.of_inputs (havg : TorusAverageDeriv.Stmt.{0})
    (hchar : TorusCharacterCalc.Stmt) : TorusFourierDerivative.Stmt := by
  intro d u hu v z
  let c := cellCharacter (-z)
  have hc : TorusSmooth c := (hchar d (-z)).1
  have hp : TorusSmooth (fun x => c x * u x) :=
    ⟨hc.1.mul hu.1, fun y w => by simp only [hc.2 y w, hu.2 y w]⟩
  have hd (x : Point d) :
      fderiv ℝ (fun y => c y * u y) x v =
        c x * fderiv ℝ u x v - cellSymbol z v * (c x * u x) := by
    change fderiv ℝ (c * u) x v = _
    rw [fderiv_mul (hc.1.differentiable (by simp) x) (hu.1.differentiable (by simp) x)]
    simp only [add_apply, smul_apply,
      smul_eq_mul, c, (hchar d (-z)).2.2, cellSymbol_neg_frequency]
    ring
  have h₁ : Continuous (fun x => c x * fderiv ℝ u x v) :=
    hc.1.continuous.mul ((hu.1.continuous_fderiv (by simp)).clm_apply continuous_const)
  have h₂ : Continuous (fun x => cellSymbol z v * (c x * u x)) :=
    continuous_const.mul hp.1.continuous
  have hzero := average_fderiv_eq_zero havg hp v
  unfold average at hzero
  simp_rw [hd] at hzero
  rw [integral_sub (integrable_torus_of_continuous h₁) (integrable_torus_of_continuous h₂),
    integral_const_mul] at hzero
  exact sub_eq_zero.mp hzero

private def haarProduct (d : ℕ) : Measure (UnitAddTorus (Fin d)) :=
  Measure.pi fun _ : Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle)

private theorem haarProduct_eq_volume (d : ℕ) : haarProduct d = volume := by
  change Measure.pi _ = Measure.pi _
  congr 1
  funext i
  exact (by simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := 1)).symm)

private theorem cell_average_eq_haar {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    {g : UnitAddTorus (Fin d) → E} (hg : Continuous g) :
    average (fun x => g (cellQuotient x)) = ∫ y, g y ∂haarProduct d := by
  rw [haarProduct_eq_volume, ← (TorusQuotientMeasure.proof d).1.map_eq]
  exact (integral_map (TorusQuotientMeasure.proof d).1.measurable.aemeasurable
    hg.aestronglyMeasurable).symm

private theorem cellCoeff_eq_mFourierCoeff {d : ℕ}
    {u : Point d → ℂ} (f : C(UnitAddTorus (Fin d), ℂ))
    (hf : ∀ x, f (cellQuotient x) = u x) (z : Fin d → ℤ) :
    cellCoeff u z = UnitAddTorus.mFourierCoeff f z := by
  simp only [cellCoeff, UnitAddTorus.mFourierCoeff]
  change average (fun x => cellCharacter (-z) x * u x) =
    ∫ y, UnitAddTorus.mFourier (-z) y * f y ∂haarProduct d
  simp_rw [← hf]
  exact cell_average_eq_haar ((UnitAddTorus.mFourier (-z)).continuous.mul f.continuous)

public theorem TorusParseval.haar : TorusParseval.Stmt := by
  intro d u hu
  obtain ⟨f, hf⟩ := TorusContinuousDescend.proof d u hu.1.continuous hu.2
  let μ := haarProduct d
  let : IsFiniteMeasure μ := by
    dsimp only [μ]
    rw [haarProduct_eq_volume]
    infer_instance
  let F := f.toLp 2 μ ℂ
  have hcoef (z : Fin d → ℤ) : UnitAddTorus.mFourierCoeff F z = cellCoeff u z :=
    (UnitAddTorus.mFourierCoeff_toLp f z).trans (cellCoeff_eq_mFourierCoeff f hf z).symm
  have hnorm : (∫ y, ‖F y‖ ^ 2 ∂μ) = average (fun x => ‖u x‖ ^ 2) := by
    calc
      _ = ∫ y, ‖f y‖ ^ 2 ∂μ := by
        apply integral_congr_ae
        filter_upwards [f.coeFn_toAEEqFun μ] with y hy
        exact congrArg (fun a : ℂ => ‖a‖ ^ 2) hy
      _ = _ := by
        simp_rw [← hf]
        exact (cell_average_eq_haar (f.continuous.norm.pow 2)).symm
  refine ⟨integrable_torus_of_continuous (hu.1.continuous.norm.pow 2), ?_⟩
  have h : HasSum (fun z => ‖UnitAddTorus.mFourierCoeff F z‖ ^ 2)
      (∫ y, ‖F y‖ ^ 2 ∂μ) := UnitAddTorus.hasSum_sq_mFourierCoeff F
  simpa only [hcoef, hnorm] using h

private def latticeRadius {d : ℕ} (z : Fin d → ℤ) : ℕ :=
  1 + Finset.univ.sup (fun i => (z i).natAbs)

private theorem latticeRadius_pos {d : ℕ} (z : Fin d → ℤ) : 0 < latticeRadius z := by
  simp [latticeRadius]

private theorem coordinate_lt_radius {d : ℕ} (z : Fin d → ℤ) (i : Fin d) :
    (z i).natAbs < latticeRadius z := by
  have h := Finset.le_sup (s := Finset.univ) (f := fun i => (z i).natAbs) (Finset.mem_univ i)
  unfold latticeRadius
  omega

private theorem dyadic_shell_bound {d : ℕ} (s : Finset (Fin d → ℤ)) (j : ℕ) :
    ∑ z ∈ s.filter (fun z => Nat.log 2 (latticeRadius z) = j),
        ((latticeRadius z : ℝ) ^ (d + 2))⁻¹ ≤ (5 : ℝ) ^ d * (1 / 4 : ℝ) ^ j := by
  classical
  let t := s.filter (fun z => Nat.log 2 (latticeRadius z) = j)
  let R : ℤ := 2 ^ (j + 1)
  let box := Fintype.piFinset fun _ : Fin d => Finset.Icc (-R) R
  have hsub : t ⊆ box := by
    intro z hz
    have hj := (Finset.mem_filter.mp hz).2
    have hupper := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (latticeRadius z)
    rw [hj] at hupper
    apply Fintype.mem_piFinset.mpr
    intro i
    rw [Finset.mem_Icc, ← abs_le]
    have h : (z i).natAbs ≤ 2 ^ (j + 1) := (coordinate_lt_radius z i).le.trans hupper.le
    rw [Int.abs_eq_natAbs]
    change ((z i).natAbs : ℤ) ≤ (2 : ℤ) ^ (j + 1)
    exact_mod_cast h
  have hcard : (t.card : ℝ) ≤ (5 * (2 : ℝ) ^ j) ^ d := by
    have hR : 0 ≤ R := by positivity
    have hcount : ((Finset.Icc (-R) R).card : ℝ) = 2 * (2 : ℝ) ^ (j + 1) + 1 := by
      have h := Int.card_Icc_of_le (a := -R) (b := R) (by omega)
      have h' := congrArg (fun n : ℤ => (n : ℝ)) h
      push_cast at h'
      push_cast [R] at h'
      linarith
    have hj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    calc
      (t.card : ℝ) ≤ (box.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (2 * (2 : ℝ) ^ (j + 1) + 1) ^ d := by
        simp only [box, Fintype.card_piFinset_const, Nat.cast_pow, hcount]
      _ ≤ _ := by
        gcongr
        rw [pow_succ]
        linarith
  change ∑ z ∈ t, _ ≤ _
  calc
    _ ≤ ∑ _z ∈ t, (((2 : ℝ) ^ j) ^ (d + 2))⁻¹ := by
      refine Finset.sum_le_sum fun z hz => ?_
      have hj := (Finset.mem_filter.mp hz).2
      have h := Nat.pow_log_le_self 2 (latticeRadius_pos z).ne'
      rw [hj] at h
      have h' : (2 : ℝ) ^ j ≤ latticeRadius z := by exact_mod_cast h
      gcongr
    _ = (t.card : ℝ) * (((2 : ℝ) ^ j) ^ (d + 2))⁻¹ := by
      simp [nsmul_eq_mul]
    _ ≤ (5 * (2 : ℝ) ^ j) ^ d * (((2 : ℝ) ^ j) ^ (d + 2))⁻¹ := by
      gcongr
    _ = _ := by
      rw [mul_pow, pow_add, mul_assoc, ← div_eq_mul_inv]
      rw [div_mul_cancel_left₀ (by positivity : ((2 : ℝ) ^ j) ^ d ≠ 0)]
      rw [← pow_mul, Nat.mul_comm j 2, pow_mul, one_div, ← inv_pow]
      norm_num

private theorem summable_latticeRadius (d : ℕ) :
    Summable (fun z : Fin d → ℤ => ((latticeRadius z : ℝ) ^ (d + 2))⁻¹) := by
  classical
  let b : ℕ → ℝ := fun j => 5 ^ d * (1 / 4 : ℝ) ^ j
  have hb : Summable b :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).mul_left _
  refine summable_of_sum_le (fun _ => by positivity) (c := ∑' j, b j) fun s => ?_
  let shell := fun z : Fin d → ℤ => Nat.log 2 (latticeRadius z)
  let J := s.image shell
  calc
    _ = ∑ j ∈ J, ∑ z ∈ s.filter (fun z => shell z = j),
          ((latticeRadius z : ℝ) ^ (d + 2))⁻¹ := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun _ hz => Finset.mem_image_of_mem shell hz) _
    _ ≤ ∑ j ∈ J, b j := Finset.sum_le_sum fun j _ => dyadic_shell_bound s j
    _ ≤ _ := hb.sum_le_tsum J (fun _ _ => by dsimp [b]; positivity)

private theorem weight_le_radius {d : ℕ} (z : Fin d → ℤ) :
    cellWeight z ≤ (d + 1 : ℝ) * latticeRadius z := by
  have hv : (∑ i : Fin d, (lattice z) i • basis i) = lattice z := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, basis] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (lattice z)
  have hnorm : ‖lattice z‖ ≤ d * (latticeRadius z : ℝ) := by
    calc
      ‖lattice z‖ = ‖∑ i : Fin d, (lattice z) i • basis i‖ := by rw [hv]
      _ ≤ ∑ i : Fin d, ‖(lattice z) i • basis i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin d, (latticeRadius z : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        have hi := (coordinate_lt_radius z i).le
        have hb : ‖basis i‖ = 1 := by simp [basis]
        rw [norm_smul, hb, mul_one, Real.norm_eq_abs]
        change |(z i : ℝ)| ≤ _
        rw [← Int.cast_abs, Int.abs_eq_natAbs]
        exact_mod_cast hi
      _ = _ := by simp
  have hrad : (1 : ℝ) ≤ latticeRadius z := by exact_mod_cast latticeRadius_pos z
  unfold cellWeight
  linarith

private theorem norm_cellCoeff_le
    (hchar : TorusCharacterCalc.Stmt) {d : ℕ} {u : Point d → ℂ} {B : ℝ}
    (hB : ∀ x, ‖u x‖ ≤ B) (z : Fin d → ℤ) : ‖cellCoeff u z‖ ≤ B := by
  let : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩
  have h := norm_integral_le_of_norm_le_const (μ := torus d)
    (f := fun x => cellCharacter (-z) x * u x)
    (Filter.Eventually.of_forall fun x => by
      simpa [norm_mul, (hchar d (-z)).2.1] using hB x)
  simpa [cellCoeff, average, measureReal_def, (TorusQuotientMeasure.proof d).2] using h

private theorem repeated_coordinate_coeff (hderiv : TorusFourierDerivative.Stmt)
    {d : ℕ} {u : Point d → ℂ}
    (hu : TorusSmooth u) (i : Fin d) (z : Fin d → ℤ) (r : ℕ) :
    cellCoeff (cellDerivs (List.replicate r i) u) z =
      cellSymbol z (basis i) ^ r * cellCoeff u z := by
  induction r with
  | zero => simp [cellDerivs]
  | succ r ih =>
    rw [List.replicate_succ, cellDerivs]
    change cellCoeff (fun x => fderiv ℝ (cellDerivs (List.replicate r i) u) x (basis i)) z = _
    rw [hderiv d _ (((TorusSmoothData.proof d u hu).1 (List.replicate r i)).1), ih, pow_succ', mul_assoc]

private theorem coordinate_le_symbol {d : ℕ} (z : Fin d → ℤ) (i : Fin d) :
    ((z i).natAbs : ℝ) ≤ ‖cellSymbol z (basis i)‖ := by
  have hπ : 1 ≤ 2 * Real.pi := by linarith [Real.one_le_pi_div_two]
  have hi : inner ℝ (lattice z) (basis i) = (z i : ℝ) := by
    simp [basis, EuclideanSpace.inner_single_right, lattice, vec]
  rw [cellSymbol, hi, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi), ← Int.cast_abs, Int.abs_eq_natAbs]
  exact le_mul_of_one_le_left (by positivity) hπ

private theorem radius_pow_mul_coeff_le
    (hchar : TorusCharacterCalc.Stmt) (hderiv : TorusFourierDerivative.Stmt)
    {d r : ℕ} {u : Point d → ℂ} {B : ℝ}
    (hu : TorusSmooth u) (hB : CellJetBound r B u) (z : Fin d → ℤ) :
    (latticeRadius z : ℝ) ^ r * ‖cellCoeff u z‖ ≤ 2 ^ r * B := by
  let M : ℕ := Finset.univ.sup (fun i : Fin d => (z i).natAbs)
  have huB (x : Point d) : ‖u x‖ ≤ B := hB [] (Nat.zero_le r) x
  have hB₀ := (norm_nonneg (u 0)).trans (huB 0)
  by_cases hM : M = 0
  · have hR : latticeRadius z = 1 := by
      change 1 + M = 1
      rw [hM]
    rw [hR, Nat.cast_one, one_pow, one_mul]
    exact (norm_cellCoeff_le hchar huB z).trans
      (le_mul_of_one_le_left hB₀ (one_le_pow₀ (by norm_num)))
  · have hne : (Finset.univ : Finset (Fin d)).Nonempty := by
      by_contra hn
      exact hM (by simp [M, Finset.not_nonempty_iff_eq_empty.mp hn])
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup _ hne (fun i => (z i).natAbs)
    have hi : M = (z i).natAbs := hi
    have hM₁ : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hM
    have hrad : (latticeRadius z : ℝ) ≤ 2 * ‖cellSymbol z (basis i)‖ := by
      have hcoord := coordinate_le_symbol z i
      rw [← hi] at hcoord
      change ((1 + M : ℕ) : ℝ) ≤ _
      push_cast
      linarith
    have hrep := norm_cellCoeff_le hchar
      (fun x => hB (List.replicate r i) (by simp) x) z
    rw [repeated_coordinate_coeff hderiv hu, norm_mul, norm_pow] at hrep
    calc
      _ ≤ (2 * ‖cellSymbol z (basis i)‖) ^ r * ‖cellCoeff u z‖ := by gcongr
      _ = 2 ^ r * (‖cellSymbol z (basis i)‖ ^ r * ‖cellCoeff u z‖) := by
        rw [mul_pow, mul_assoc]
      _ ≤ _ := by gcongr

public theorem TorusFourierDecay.of_inputs (havg : TorusAverageDeriv.Stmt.{0})
    (hchar : TorusCharacterCalc.Stmt) : TorusFourierDecay.Stmt := by
  intro d k
  let r := k + d + 2
  let A : ℝ := (d + 1 : ℝ) ^ k * 2 ^ r
  let b : (Fin d → ℤ) → ℝ := fun z => ((latticeRadius z : ℝ) ^ (d + 2))⁻¹
  have hb : Summable b := summable_latticeRadius d
  have hb₀ (z : Fin d → ℤ) : 0 ≤ b z := by dsimp [b]; positivity
  refine ⟨A * (∑' z, b z) + 1, ?_, ?_⟩
  · have h : 0 ≤ ∑' z, b z := tsum_nonneg hb₀
    dsimp [A]
    positivity
  intro u B hu hB
  have hB₀ : 0 ≤ B := (norm_nonneg (u 0)).trans (hB [] (Nat.zero_le r) 0)
  let a : (Fin d → ℤ) → ℝ := fun z => cellWeight z ^ k * ‖cellCoeff u z‖
  change Summable a ∧ ∑' z, a z ≤ _
  have ha₀ (z : Fin d → ℤ) : 0 ≤ a z := by dsimp [a, cellWeight]; positivity
  have hle (z : Fin d → ℤ) : a z ≤ (A * B) * b z := by
    have hrad : (0 : ℝ) < latticeRadius z := by exact_mod_cast latticeRadius_pos z
    dsimp only [b]
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos hrad _)).2
    have hc := radius_pow_mul_coeff_le hchar
      (TorusFourierDerivative.of_inputs havg hchar) hu hB z
    calc
      _ ≤ ((d + 1 : ℝ) * latticeRadius z) ^ k * ‖cellCoeff u z‖ *
          (latticeRadius z : ℝ) ^ (d + 2) := by
        dsimp [a]
        gcongr
        · unfold cellWeight
          positivity
        · exact weight_le_radius z
      _ = (d + 1 : ℝ) ^ k * ((latticeRadius z : ℝ) ^ r * ‖cellCoeff u z‖) := by
        rw [mul_pow, show r = k + (d + 2) by simp [r, Nat.add_assoc], pow_add]
        ring
      _ ≤ (d + 1 : ℝ) ^ k * (2 ^ r * B) := by gcongr
      _ = _ := by rw [← mul_assoc]
  have hbound := hb.mul_left (A * B)
  have ha := hbound.of_nonneg_of_le ha₀ hle
  refine ⟨ha, (ha.tsum_le_tsum hle hbound).trans ?_⟩
  rw [tsum_mul_left]
  calc
    A * B * (∑' z, b z) = (A * (∑' z, b z)) * B := by ring
    _ ≤ _ := by gcongr; linarith

public theorem TorusFourierInversion.of_inputs
    (havg : TorusAverageDeriv.Stmt.{0}) (hchar : TorusCharacterCalc.Stmt) :
    TorusFourierInversion.Stmt := by
  intro d u hu x
  obtain ⟨f, hf⟩ := TorusContinuousDescend.proof d u hu.1.continuous hu.2
  obtain ⟨B, _, hB⟩ := (TorusSmoothData.proof d u hu).2 (0 + d + 2)
  obtain ⟨_, _, hC⟩ := TorusFourierDecay.of_inputs havg hchar d 0
  have hnorm : Summable (fun z => ‖cellCoeff u z‖) := by
    simpa only [pow_zero, one_mul] using (hC u B hu hB).1
  have hcoef (z : Fin d → ℤ) : UnitAddTorus.mFourierCoeff f z = cellCoeff u z :=
    (cellCoeff_eq_mFourierCoeff f hf z).symm
  have hs : Summable (UnitAddTorus.mFourierCoeff f) :=
    Summable.of_norm (by simpa only [hcoef] using hnorm)
  simpa only [hcoef, smul_eq_mul, cellCharacter, hf] using
    UnitAddTorus.hasSum_mFourier_series_apply_of_summable hs (cellQuotient x)

end BoundaryLayers
