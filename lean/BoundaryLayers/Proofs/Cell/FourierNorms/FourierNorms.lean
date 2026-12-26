/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Cell.Fourier
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.PeriodicParts.PeriodicParts
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Fourier estimates for periodic systems. SZ17 L753–766 and SLN L744–773.
See PROOF §§2, 7 and 8. -/

open MeasureTheory
open scoped BigOperators ContDiff ENNReal

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private def complexComponent (j : Fin m) : Value m →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin m => ℝ) j)

private theorem complexComponent_norm (j : Fin m) (v : Value m) :
    ‖complexComponent j v‖ = |v j| := by
  change ‖((v j : ℝ) : ℂ)‖ = |v j|
  rw [Complex.norm_real, Real.norm_eq_abs]

private theorem smooth_component {u : Field d m} (hu : TorusSmooth u) (j : Fin m) :
    TorusSmooth (fun x => complexComponent j (u x)) :=
  ⟨(complexComponent j).contDiff.comp hu.1, fun x z => congrArg _ (hu.2 x z)⟩

private theorem deriv_component {u : Field d m} (hu : TorusSmooth u) (i : Fin d) (j : Fin m) :
    derivCoord i (fun x => complexComponent j (u x)) =
      fun x => complexComponent j (derivCoord i u x) := by
  funext x
  unfold derivCoord
  change fderiv ℝ (complexComponent j ∘ u) x (basis i) = _
  rw [fderiv_comp x (complexComponent j).differentiableAt (hu.1.differentiable (by simp) x),
    (complexComponent j).fderiv]
  rfl

private theorem normLp_two_eq_sqrt {u : Field d m} (hu : Continuous u) :
    normLp 2 (torus d) u = Real.sqrt (average fun x => ‖u x‖ ^ 2) := by
  have hp : exponent 2 = 2 := by norm_num [exponent]
  rw [normLp, hp, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hu.aestronglyMeasurable, average, Real.sqrt_eq_rpow]
  norm_num

private theorem symbol_basis_norm (z : Fin d → ℤ) (i : Fin d) :
    ‖cellSymbol z (basis i)‖ = (2 * Real.pi) * |(z i : ℝ)| := by
  have hi : inner ℝ (lattice z) (basis i) = (z i : ℝ) := by
    simp [basis, EuclideanSpace.inner_single_right, lattice, vec]
  simp [cellSymbol, hi, Complex.norm_real, Real.norm_eq_abs]

private theorem symbol_sum_lower (z : Fin d → ℤ) (hz : z ≠ 0) :
    (2 * Real.pi) ^ 2 ≤ ∑ i, ‖cellSymbol z (basis i)‖ ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  have hzi : z i ≠ 0 := hi
  have hzi' : (1 : ℤ) ≤ |z i| := by
    have habs := abs_pos.mpr hzi
    omega
  have hreal : (1 : ℝ) ≤ |(z i : ℝ)| := by exact_mod_cast hzi'
  calc
    _ ≤ ‖cellSymbol z (basis i)‖ ^ 2 := by
      rw [symbol_basis_norm]
      have hp : 0 ≤ 2 * Real.pi := by positivity
      have hm := mul_le_mul_of_nonneg_left hreal hp
      rw [mul_one] at hm
      exact pow_le_pow_left₀ hp hm 2
    _ ≤ _ := Finset.single_le_sum (fun j _ => sq_nonneg ‖cellSymbol z (basis j)‖)
      (Finset.mem_univ i)

private theorem parseval_components
    (hP : TorusParseval.Stmt) {u : Field d m} (hu : TorusSmooth u) :
    Integrable (fun x => ‖u x‖ ^ 2) (torus d) ∧
    (∑ j, average fun x => ‖complexComponent j (u x)‖ ^ 2) =
      average (fun x => ‖u x‖ ^ 2) := by
  have hint (j : Fin m) :
      Integrable (fun x => ‖complexComponent j (u x)‖ ^ 2) (torus d) :=
    (hP d _ (smooth_component hu j)).1
  have hsum (x : Point d) :
      (∑ j, ‖complexComponent j (u x)‖ ^ 2) = ‖u x‖ ^ 2 := by
    simp [complexComponent_norm, sq_abs, EuclideanSpace.real_norm_sq_eq]
  constructor
  · simpa only [hsum] using integrable_finsetSum Finset.univ (fun j _ => hint j)
  · simp only [average]
    rw [← integral_finsetSum Finset.univ (fun j _ => hint j)]
    simp_rw [hsum]

private theorem scalar_poincare_sq
    (hP : TorusParseval.Stmt) (hD : TorusFourierDerivative.Stmt)
    (u : Point d → ℂ) (hu : TorusSmooth u)
    (hd : ∀ i, TorusSmooth (derivCoord i u)) (hzero : cellCoeff u 0 = 0) :
    (2 * Real.pi) ^ 2 * average (fun x => ‖u x‖ ^ 2) ≤
      ∑ i, average (fun x => ‖derivCoord i u x‖ ^ 2) := by
  classical
  have hl := (hP d u hu).2.mul_left ((2 * Real.pi) ^ 2)
  have hr := hasSum_sum (s := Finset.univ) (fun i _ => (hP d (derivCoord i u) (hd i)).2)
  rw [← hl.tsum_eq, ← hr.tsum_eq]
  apply hl.summable.tsum_le_tsum _ hr.summable
  intro z
  by_cases hz : z = 0
  · simp [hz, hzero]
    positivity
  · have hcoeff (i : Fin d) :
        cellCoeff (derivCoord i u) z = cellSymbol z (basis i) * cellCoeff u z :=
      hD d u hu (basis i) z
    conv_rhs => simp only [hcoeff, norm_mul, mul_pow, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (symbol_sum_lower z hz) (sq_nonneg _)

/-- Parseval and the nonzero integer frequencies yield the normalized cell Poincaré
inequality used in the cell energy estimate. SLN L744–773 and PROOF §8. -/
public theorem TorusPoincare.of_inputs
    (hP : TorusParseval.Stmt) (hD : TorusFourierDerivative.Stmt) :
    TorusPoincare.Stmt := by
  intro d m u hu
  rcases hu with ⟨hu, hint, hmean⟩
  have hd (i : Fin d) : TorusSmooth (derivCoord i u) :=
    ((TorusSmoothData.proof d (E := Value m) u hu).1 [i]).1
  have hzero (j : Fin m) : cellCoeff (fun x => complexComponent j (u x)) 0 = 0 := by
    simp only [cellCoeff, neg_zero, cellCharacter, UnitAddTorus.mFourier_zero,
      ContinuousMap.one_apply, one_mul, average]
    rw [(complexComponent j).integral_comp_comm hint]
    change complexComponent j (average u) = 0
    rw [hmean, map_zero]
  have hcomp (j : Fin m) :
      (2 * Real.pi) ^ 2 * average (fun x => ‖complexComponent j (u x)‖ ^ 2) ≤
        ∑ i, average (fun x => ‖complexComponent j (derivCoord i u x)‖ ^ 2) := by
    have hcd (i : Fin d) : TorusSmooth (derivCoord i (fun x => complexComponent j (u x))) := by
      rw [deriv_component hu]
      exact smooth_component (hd i) j
    simpa only [deriv_component hu] using
      scalar_poincare_sq hP hD _ (smooth_component hu j) hcd (hzero j)
  have hsq :
      (2 * Real.pi) ^ 2 * average (fun x => ‖u x‖ ^ 2) ≤
        average (fun x => ∑ i, ‖derivCoord i u x‖ ^ 2) := calc
    _ = ∑ j, (2 * Real.pi) ^ 2 * average (fun x => ‖complexComponent j (u x)‖ ^ 2) := by
      rw [← Finset.mul_sum, (parseval_components hP hu).2]
    _ ≤ ∑ j, ∑ i, average (fun x => ‖complexComponent j (derivCoord i u x)‖ ^ 2) :=
      Finset.sum_le_sum fun j _ => hcomp j
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [(parseval_components hP (hd _)).2]
      exact (integral_finsetSum Finset.univ fun i _ => (parseval_components hP (hd i)).1).symm
  have hm := (memLp_two_iff_integrable_sq_norm hu.1.continuous.aestronglyMeasurable).2
    (parseval_components hP hu).1
  refine ⟨by simpa only [show exponent 2 = 2 by norm_num [exponent]] using hm, ?_⟩
  rw [normLp_two_eq_sqrt hu.1.continuous, cellGradNorm]
  have hpi : 0 < 2 * Real.pi := by positivity
  apply (le_inv_mul_iff₀ hpi).2
  simpa only [Real.sqrt_mul (sq_nonneg (2 * Real.pi)), Real.sqrt_sq hpi.le] using
    Real.sqrt_le_sqrt hsq

private theorem cellWeight_pos (z : Fin d → ℤ) : 0 < cellWeight z := by
  unfold cellWeight
  positivity

private theorem cellWeight_one_le (z : Fin d → ℤ) : 1 ≤ cellWeight z :=
  le_add_of_nonneg_right (norm_nonneg _)

private def coordinateWeight (z : ℤ) : ℝ := 1 + |(z : ℝ)|

private theorem coordinateWeight_pos (z : ℤ) : 0 < coordinateWeight z := by
  unfold coordinateWeight
  positivity

private theorem coordinate_inv_summable (d : ℕ) :
    Summable (fun z : Fin d → ℤ => ∏ i, (coordinateWeight (z i))⁻¹ ^ 2) := by
  induction d with
  | zero => exact Summable.of_finite
  | succ d ih =>
    have h₁ : Summable (fun j : ℤ => (coordinateWeight j)⁻¹ ^ 2) := by
      have hp := (Real.summable_one_div_nat_add_rpow 1 2).2 (by norm_num)
      have hn : ∀ n : ℕ, 0 ≤ (n : ℝ) + 1 := fun n => by positivity
      rw [summable_int_iff_summable_nat_and_neg]
      simpa [coordinateWeight, add_comm, Real.rpow_natCast, one_div, inv_pow,
        abs_of_nonneg (hn _)] using And.intro hp hp
    have hprod := h₁.mul_of_nonneg ih
      (fun j => pow_nonneg (inv_nonneg.mpr (coordinateWeight_pos j).le) 2)
      (fun z => Finset.prod_nonneg fun i _ =>
        pow_nonneg (inv_nonneg.mpr (coordinateWeight_pos (z i)).le) 2)
    let cut (z : Fin (d + 1) → ℤ) := (z 0, Fin.tail z)
    have hcut : Function.Injective cut := by
      intro z y h
      funext i
      refine Fin.cases (congrArg Prod.fst h) (fun j => ?_) i
      exact congrFun (congrArg Prod.snd h) j
    simpa only [cut, Function.comp_def, Fin.tail, Fin.prod_univ_succ] using
      hprod.comp_injective hcut

private theorem invWeight_summable (d n : ℕ) (hn : 2 * d ≤ n) :
    Summable (fun z : Fin d → ℤ => (cellWeight z)⁻¹ ^ n) := by
  refine (coordinate_inv_summable d).of_nonneg_of_le
    (fun z => pow_nonneg (inv_nonneg.mpr (cellWeight_pos z).le) n) fun z => ?_
  have h₀ : 0 ≤ (cellWeight z)⁻¹ := inv_nonneg.mpr (cellWeight_pos z).le
  calc
    _ ≤ (cellWeight z)⁻¹ ^ (2 * d) :=
      pow_le_pow_of_le_one h₀ ((inv_le_one₀ (cellWeight_pos z)).2 (cellWeight_one_le z)) hn
    _ = ∏ _ : Fin d, (cellWeight z)⁻¹ ^ 2 := by simp [pow_mul]
    _ ≤ _ := Finset.prod_le_prod₀ (fun i _ => pow_nonneg h₀ 2) fun i _ => by
      refine pow_le_pow_left₀ h₀ (inv_anti₀ (coordinateWeight_pos (z i)) ?_) 2
      have hi : |(z i : ℝ)| ≤ ‖lattice z‖ := by
        simpa [lattice, vec, Real.norm_eq_abs] using PiLp.norm_apply_le (lattice z) i
      exact add_le_add_right hi 1

private theorem weight_pow_le (z : Fin d → ℤ) (p : ℕ) :
    cellWeight z ^ p ≤ ((d : ℝ) + 1) ^ p *
      (1 + ∑ i, ‖cellSymbol z (basis i)‖ ^ p) := by
  classical
  let b : Fin (d + 1) → ℝ :=
    Fin.cons (α := fun _ => ℝ) 1 (fun i => ‖cellSymbol z (basis i)‖)
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ b (Finset.univ_nonempty)
  have hb : 1 ≤ b j := hj 0 (Finset.mem_univ _)
  have hcoord (i : Fin d) : |(z i : ℝ)| ≤ b j := calc
    _ ≤ 1 * |(z i : ℝ)| := (one_mul _).symm.le
    _ ≤ ‖cellSymbol z (basis i)‖ := by
      rw [symbol_basis_norm]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) (abs_nonneg _)
    _ ≤ b j := hj i.succ (Finset.mem_univ _)
  have hlat : ‖lattice z‖ ≤ (d : ℝ) * b j := by
    let e := EuclideanSpace.basisFun (Fin d) ℝ
    calc
      _ = ‖∑ i, (z i : ℝ) • e i‖ := by
        congr 1
        exact (e.sum_repr (lattice z)).symm
      _ ≤ ∑ i, ‖(z i : ℝ) • e i‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin d, b j := Finset.sum_le_sum fun i _ => by
        simpa only [norm_smul, Real.norm_eq_abs, e.norm_eq_one, mul_one] using hcoord i
      _ = _ := by simp
  have hp : (b j) ^ p ≤ (1 + ∑ i, ‖cellSymbol z (basis i)‖ ^ p) := by
    have hn (i : Fin (d + 1)) : 0 ≤ b i := by
      refine Fin.cases ?_ (fun i => ?_) i <;> simp [b]
    have hsum := Finset.single_le_sum (fun i _ => pow_nonneg (hn i) p) (Finset.mem_univ j)
    simpa [b, Fin.sum_univ_succ] using hsum
  calc
    _ ≤ (((d : ℝ) + 1) * b j) ^ p :=
      pow_le_pow_left₀ (cellWeight_pos z).le (by unfold cellWeight; linarith) p
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hp (by positivity)

private theorem cellDerivs_component
    {u : Field d m} (hu : TorusSmooth u) (w : List (Fin d)) (j : Fin m) :
    cellDerivs w (fun x => complexComponent j (u x)) =
      fun x => complexComponent j (cellDerivs w u x) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [cellDerivs, ih]
    exact deriv_component ((TorusSmoothData.proof d u hu).1 w).1 i j

private theorem coeff_cellDerivs (hD : TorusFourierDerivative.Stmt)
    {u : Point d → ℂ} (hu : TorusSmooth u) (w : List (Fin d)) (z : Fin d → ℤ) :
    cellCoeff (cellDerivs w u) z =
      (w.map (fun i => cellSymbol z (basis i))).prod * cellCoeff u z := by
  induction w with
  | nil => simp [cellDerivs]
  | cons i w ih =>
    have h := hD d (cellDerivs w u) ((TorusSmoothData.proof d u hu).1 w).1 (basis i) z
    change cellCoeff (derivCoord i (cellDerivs w u)) z = _ at h
    rw [cellDerivs, h, ih, List.map_cons, List.prod_cons, mul_assoc]

private theorem component_square_le (hP : TorusParseval.Stmt)
    {u : Field d m} (hu : TorusSmooth u) (B : ℝ) (hB : LpBound 2 (torus d) u B) (j : Fin m) :
    average (fun x => ‖complexComponent j (u x)‖ ^ 2) ≤ B ^ 2 := by
  have hn := hB.2
  rw [normLp_two_eq_sqrt hu.1.continuous] at hn
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hn 2
  have hnonneg : 0 ≤ average (fun x => ‖u x‖ ^ 2) := integral_nonneg fun _ => sq_nonneg _
  rw [Real.sq_sqrt hnonneg] at hsq
  refine le_trans (integral_mono (hP d _ (smooth_component hu j)).1
    (parseval_components hP hu).1 ?_) hsq
  intro x
  change ‖complexComponent j (u x)‖ ^ 2 ≤ ‖u x‖ ^ 2
  rw [complexComponent_norm]
  exact pow_le_pow_left₀ (abs_nonneg _) (by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (u x) j) 2

private theorem weighted_squares
    (hD : TorusFourierDerivative.Stmt) (hP : TorusParseval.Stmt)
    {u : Field d m} {B : ℝ} (hu : TorusSmooth u) (s : ℕ)
    (hL : ∀ w : List (Fin d), w.length ≤ s → LpBound 2 (torus d) (cellDerivs w u) B)
    (j : Fin m) :
    let f := fun z => cellWeight z ^ s * ‖cellCoeff (fun x => complexComponent j (u x)) z‖
    Summable (fun z => f z ^ 2) ∧
      (∑' z, f z ^ 2) ≤ ((d : ℝ) + 1) ^ (2 * s) * ((d : ℝ) + 1) * B ^ 2 := by
  classical
  let v : Point d → ℂ := fun x => complexComponent j (u x)
  let A (z : Fin d → ℤ) := ‖cellCoeff v z‖ ^ 2
  let F (i : Fin d) (z : Fin d → ℤ) := ‖cellSymbol z (basis i)‖ ^ (2 * s) * A z
  let E (w : List (Fin d)) := average fun x => ‖complexComponent j (cellDerivs w u x)‖ ^ 2
  let K := ((d : ℝ) + 1) ^ (2 * s)
  have hsm (w : List (Fin d)) : TorusSmooth (cellDerivs w u) := ((TorusSmoothData.proof d u hu).1 w).1
  have hE (w : List (Fin d)) (hw : w.length ≤ s) : E w ≤ B ^ 2 :=
    component_square_le hP (hsm w) B (hL w hw) j
  have hA : HasSum A (E []) := (hP d v (smooth_component hu j)).2
  have hF (i : Fin d) : HasSum (F i) (E (List.replicate s i)) := by
    let w := List.replicate s i
    have h := (hP d _ (smooth_component (hsm w) j)).2
    rw [← cellDerivs_component hu w j] at h
    have he (z : Fin d → ℤ) : ‖cellCoeff (cellDerivs w v) z‖ ^ 2 = F i z := by
      rw [coeff_cellDerivs hD (smooth_component hu j)]
      simp [w, F, A, v, List.map_replicate, List.prod_replicate, mul_pow,
        ← pow_mul, Nat.mul_comm s 2]
    simpa only [E, w, v, he] using h
  have hsum := (hA.add (hasSum_sum (s := Finset.univ) (fun i _ => hF i))).mul_left K
  have hdom (z : Fin d → ℤ) :
      (cellWeight z ^ s * ‖cellCoeff v z‖) ^ 2 ≤ K * (A z + ∑ i, F i z) := by
    calc
      _ = cellWeight z ^ (2 * s) * A z := by rw [mul_pow, ← pow_mul, Nat.mul_comm]
      _ ≤ (K * (1 + ∑ i, ‖cellSymbol z (basis i)‖ ^ (2 * s))) * A z :=
        mul_le_mul_of_nonneg_right (weight_pow_le z (2 * s)) (sq_nonneg _)
      _ = _ := by simp only [F, Finset.sum_mul, add_mul, one_mul, mul_assoc]
  have hg := hsum.summable.of_nonneg_of_le (fun z => sq_nonneg _) hdom
  refine ⟨hg, (hg.tsum_le_tsum hdom hsum.summable).trans ?_⟩
  rw [hsum.tsum_eq]
  have hb : E [] ≤ B ^ 2 := hE [] (Nat.zero_le _)
  have hf : (∑ i : Fin d, E (List.replicate s i)) ≤ d * B ^ 2 := by
    simpa using (Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) =>
      hE (List.replicate s i) (by simp))
  calc
    _ ≤ K * (B ^ 2 + d * B ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hb hf) (by dsimp [K]; positivity)
    _ = _ := by dsimp [K]; ring

private theorem word_symbol_bound (z : Fin d → ℤ) (w : List (Fin d)) :
    ‖(w.map (fun i => cellSymbol z (basis i))).prod‖ ≤
      (2 * Real.pi * cellWeight z) ^ w.length := by
  induction w with
  | nil => simp
  | cons i w ih =>
    have hi : ‖cellSymbol z (basis i)‖ ≤ 2 * Real.pi * cellWeight z := by
      rw [symbol_basis_norm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (by simpa [lattice, vec, Real.norm_eq_abs] using
        PiLp.norm_apply_le (lattice z) i : |(z i : ℝ)| ≤ ‖lattice z‖).trans
        (le_add_of_nonneg_left zero_le_one)
    simp only [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ']
    exact mul_le_mul hi ih (norm_nonneg _) (by positivity [cellWeight_pos z])

private theorem memℓp_two_of_summable_sq {ι : Type*} {f : ι → ℝ} (hn : ∀ i, 0 ≤ f i)
    (hs : Summable fun i => f i ^ 2) : Memℓp f 2 := by
  have ht : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  exact memℓp_gen (by
    simpa only [ht, Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (hn _)] using hs)

/-- Sobolev control of coordinate jets by the weighted Parseval estimate and
Cauchy–Schwarz on the frequency lattice. SZ17 L753–766 and PROOF §7. -/
public theorem TorusSobolev.of_inputs
    (hD : TorusFourierDerivative.Stmt) (hP : TorusParseval.Stmt)
    (hI : TorusFourierInversion.Stmt) : TorusSobolev.Stmt := by
  intro d m k
  let s := k + d + 2
  let W := ((d : ℝ) + 1) ^ (2 * s) * ((d : ℝ) + 1)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  let g : lp (fun _ : Fin d → ℤ => ℝ) 2 := ⟨fun z => (cellWeight z)⁻¹ ^ (d + 2),
    memℓp_two_of_summable_sq (fun z => pow_nonneg (inv_nonneg.mpr (cellWeight_pos z).le) _)
      (by simpa only [pow_mul] using invWeight_summable d ((d + 2) * 2) (by omega))⟩
  let C := (2 * Real.pi) ^ k * (Real.sqrt W * ‖g‖)
  have hC₀ : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨Real.sqrt (m : ℝ) * C + 1, by positivity, ?_⟩
  intro u B hu hL w hw x
  have hB : 0 ≤ B := (lpNorm_nonneg (f := u) (p := exponent 2) (μ := torus d)).trans
    (hL [] (Nat.zero_le _)).2
  have hcomp (j : Fin m) : ‖complexComponent j (cellDerivs w u x)‖ ≤ C * B := by
    let v := fun y => complexComponent j (u y)
    let vw := cellDerivs w v
    have hv : TorusSmooth v := smooth_component hu j
    have hvw : TorusSmooth vw := ((TorusSmoothData.proof d v hv).1 w).1
    have hsq := weighted_squares hD hP hu s hL j
    let F (z : Fin d → ℤ) := cellWeight z ^ s * ‖cellCoeff v z‖
    have hF (z : Fin d → ℤ) : 0 ≤ F z := by dsimp [F]; positivity [cellWeight_pos z]
    let f : lp (fun _ : Fin d → ℤ => ℝ) 2 := ⟨F, memℓp_two_of_summable_sq hF hsq.1⟩
    have hnorm : ‖f‖ ≤ Real.sqrt W * B := by
      apply lp.norm_le_of_tsum_le (by norm_num) (by positivity)
      change (∑' z, ‖F z‖ ^ (2 : ℝ≥0∞).toReal) ≤ (Real.sqrt W * B) ^ (2 : ℝ≥0∞).toReal
      have ht : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
      rw [ht, Real.rpow_two, mul_pow, Real.sq_sqrt hW]
      simpa only [Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (hF _)] using hsq.2
    let A (z : Fin d → ℤ) := cellCoeff vw z * cellCharacter z x
    have hterm (z : Fin d → ℤ) : ‖A z‖ ≤ (2 * Real.pi) ^ k * (f z * g z) := by
      have hq : 1 ≤ 2 * Real.pi * cellWeight z := calc
        1 = (1 : ℝ) * 1 := by norm_num
        _ ≤ _ := mul_le_mul (by linarith [Real.pi_gt_three]) (cellWeight_one_le z)
          zero_le_one (by positivity)
      have hp := (word_symbol_bound z w).trans (pow_le_pow_right₀ hq hw)
      calc
        _ = ‖(w.map (fun i => cellSymbol z (basis i))).prod‖ * ‖cellCoeff v z‖ := by
          simp only [A, vw, coeff_cellDerivs hD hv, norm_mul, (TorusCharacterCalc.proof d z).2.1, mul_one]
        _ ≤ (2 * Real.pi * cellWeight z) ^ k * ‖cellCoeff v z‖ :=
          mul_le_mul_of_nonneg_right hp (norm_nonneg _)
        _ = _ := by
          change _ = (2 * Real.pi) ^ k *
            ((cellWeight z ^ s * ‖cellCoeff v z‖) * ((cellWeight z)⁻¹ ^ (d + 2)))
          rw [mul_pow, show s = k + (d + 2) by dsimp [s]; omega, pow_add, inv_pow]
          field_simp [(cellWeight_pos z).ne']
    have hsum := (lp.hasSum_inner (𝕜 := ℝ) f g).mul_left ((2 * Real.pi) ^ k)
    simp only [Real.inner_apply] at hsum
    have hA := hsum.summable.of_nonneg_of_le (fun z => norm_nonneg (A z)) hterm
    rw [← congrFun (cellDerivs_component hu w j) x]
    change ‖vw x‖ ≤ _
    rw [← (hI d vw hvw x).tsum_eq]
    calc
      _ ≤ ∑' z, ‖A z‖ := norm_tsum_le_tsum_norm hA
      _ ≤ (2 * Real.pi) ^ k * inner ℝ f g := (hA.tsum_le_tsum hterm hsum.summable).trans_eq
        hsum.tsum_eq
      _ ≤ (2 * Real.pi) ^ k * (‖f‖ * ‖g‖) :=
        mul_le_mul_of_nonneg_left (real_inner_le_norm f g) (by positivity)
      _ ≤ (2 * Real.pi) ^ k * ((Real.sqrt W * B) * ‖g‖) := by gcongr
      _ = _ := by dsimp [C]; ring
  calc
    ‖cellDerivs w u x‖ ≤ Real.sqrt (m : ℝ) * (C * B) := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
      rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
      calc
        _ ≤ ∑ _ : Fin m, (C * B) ^ 2 := Finset.sum_le_sum fun j _ => by
          have hj := pow_le_pow_left₀ (norm_nonneg _) (hcomp j) 2
          simpa only [complexComponent_norm, sq_abs] using hj
        _ = _ := by simp
    _ ≤ (Real.sqrt (m : ℝ) * C + 1) * B := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hB

end BoundaryLayers
