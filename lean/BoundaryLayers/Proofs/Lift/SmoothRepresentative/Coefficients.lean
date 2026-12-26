/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lift.Energy
public import BoundaryLayers.Proofs.Lift.SmoothRepresentative.WeakDepth
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.PeriodicParts.PeriodicParts
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Complex.RealDeriv


/-! Fourier coefficients of all-order weak jets, SZ16 L1051–1059. -/

open Set Filter MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section

namespace BoundaryLayers
namespace LiftSmooth

variable {d m : ℕ}

@[expose] public def rawCoeff (W : LiftLp d m) (p : Fin d × Fin m) (k : Fin d → ℤ) (t : ℝ) : ℂ :=
  cellCoeff (fun x => (W (x, t) p : ℂ)) k

private theorem cellSlice_integrable (W : LiftLp d m) :
    ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), Integrable (fun x => W (x, t)) (torus d) := by
  let : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩
  have hW : MemLp (⇑W) 2 ((torus d).prod (volume.restrict (Ioi (0 : ℝ)))) := Lp.memLp W
  have hsq := (memLp_two_iff_integrable_sq_norm hW.aestronglyMeasurable).1 hW
  filter_upwards [hsq.prod_left_ae, hW.aestronglyMeasurable.prodMk_right] with t ht hm
  exact ((memLp_two_iff_integrable_sq_norm hm).2 ht).integrable (by norm_num)

private theorem coeff_integrand (W : LiftLp d m) (p : Fin d × Fin m) (k : Fin d → ℤ)
    (t : ℝ) (hW : Integrable (fun x => W (x, t)) (torus d)) :
    Integrable (fun x => cellCharacter (-k) x * (W (x, t) p : ℂ)) (torus d) := by
  let L : Vec (Fin d × Fin m) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (EuclideanSpace.proj p)
  have hi : Integrable (fun x => L (W (x, t))) (torus d) := L.integrable_comp hW
  apply hi.mono ((TorusCharacterCalc.proof d (-k)).1.1.continuous.aestronglyMeasurable.mul
    hi.aestronglyMeasurable)
  filter_upwards with x
  change ‖cellCharacter (-k) x * L (W (x, t))‖ ≤ _
  rw [norm_mul, (TorusCharacterCalc.proof d (-k)).2.1, one_mul]

public theorem coeff_moment (W : LiftLp d m) (p : Fin d × Fin m) (k : Fin d → ℤ)
    (L : ℂ →L[ℝ] ℝ) :
    (fun t => L (rawCoeff W p k t)) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      liftMoment (characterTest p k L) W := by
  filter_upwards [cellSlice_integrable W] with t ht
  unfold rawCoeff cellCoeff average liftMoment
  rw [← L.integral_comp_comm (coeff_integrand W p k t ht)]
  apply integral_congr_ae
  filter_upwards with x
  rw [characterTest, real_inner_smul_right, EuclideanSpace.inner_single_right]
  simp only [one_mul, conj_trivial]
  change L (cellCharacter (-k) x * (W (x, t) p : ℂ)) = L (cellCharacter (-k) x) * W (x, t) p
  rw [mul_comm (cellCharacter (-k) x), ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]

private theorem characterTest_derivative (p : Fin d × Fin m) (k : Fin d → ℤ)
    (L : ℂ →L[ℝ] ℝ) (i : Fin d) :
    (fun x => fderiv ℝ (characterTest p k L) x (basis i)) =
      characterTest p k (L.comp (ContinuousLinearMap.mul ℝ ℂ (cellSymbol (-k) (basis i)))) := by
  funext x
  have h := (TorusCharacterCalc.proof d (-k)).1.1
  let B : ℂ →L[ℝ] Vec (Fin d × Fin m) := L.smulRight (EuclideanSpace.single p 1)
  have hb : characterTest p k L = B ∘ cellCharacter (-k) := rfl
  rw [hb, fderiv_comp x B.differentiable.differentiableAt (h.differentiable (by simp) x), ContinuousLinearMap.comp_apply,
    (TorusCharacterCalc.proof d (-k)).2.2, B.fderiv]
  rfl

public theorem coeff_phase {W V : LiftLp d m} {i : Fin d} (h : LiftWeakStep (some i) W V)
    (p : Fin d × Fin m) (k : Fin d → ℤ) :
    rawCoeff V p k =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t => cellSymbol k (basis i) * rawCoeff W p k t := by
  let L (R : ℂ →L[ℝ] ℝ) := R.comp (ContinuousLinearMap.mul ℝ ℂ (cellSymbol (-k) (basis i)))
  have h₁ (R : ℂ →L[ℝ] ℝ) :
      (fun t => R (rawCoeff V p k t)) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun t => -L R (rawCoeff W p k t) := by
    have hm := lift_moment_phase_ae (characterTest_smooth p k R) h
    rw [characterTest_derivative] at hm
    exact (coeff_moment V p k R).trans (hm.trans ((coeff_moment W p k (L R)).symm.neg))
  have hsym : cellSymbol (-k) (basis i) = -cellSymbol k (basis i) := by
    simp [cellSymbol, basis, EuclideanSpace.inner_single_right, lattice, vec]
  filter_upwards [h₁ Complex.reCLM, h₁ Complex.imCLM] with t hre him
  apply Complex.ext
  · simpa [L, hsym, neg_mul] using hre
  · simpa [L, hsym, neg_mul] using him

private theorem continuous_depth_unique {E : Type*} [TopologicalSpace E] [T2Space E]
    {f g : ℝ → E} (hf : Continuous f) (hg : Continuous g)
    (h : f =ᵐ[volume.restrict (Ioi (0 : ℝ))] g) : EqOn f g (Ici 0) := by
  rw [restrict_Ioi_eq_restrict_Ici] at h
  exact MeasureTheory.Measure.eqOn_of_ae_eq h hf.continuousOn hg.continuousOn
    (by rw [interior_Ici, closure_Ioi])

private theorem moment_uniform (K : List (Option (Fin d)) → LiftLp d m)
    (p : Fin d × Fin m) (k : Fin d → ℤ) (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ = 1)
    (w : List (Option (Fin d)))
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfe : f =ᵐ[volume.restrict (Ioi (0 : ℝ))] liftMoment (characterTest p k L) (K w))
    (hge : g =ᵐ[volume.restrict (Ioi (0 : ℝ))] liftMoment (characterTest p k L) (K (none :: w)))
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt f (g t) (Ici 0) t)
    (t : ℝ) (ht : 0 ≤ t) :
    |f t| ≤ 1 + 2 * (∫ z, ‖K w z‖ ^ 2 ∂cylinderMeasure d) +
      ∫ z, ‖K (none :: w) z‖ ^ 2 ∂cylinderMeasure d := by
  have hb (w' : List (Option (Fin d))) :=
    lift_moment_sq_bound (characterTest_smooth p k L).1.continuous (characterTest_norm p k L) (K w')
  have h := depth_uniform hf hg hd ((hb w).1.ae_eq hfe.symm)
    ((hb (none :: w)).1.ae_eq hge.symm) t ht
  have he₁ := integral_congr_ae (hfe.mono (fun _ h => congrArg (fun v : ℝ => v ^ 2) h))
  have he₂ := integral_congr_ae (hge.mono (fun _ h => congrArg (fun v : ℝ => v ^ 2) h))
  rw [he₁, he₂] at h
  have h₁ := (hb w).2
  have h₂ := (hb (none :: w)).2
  rw [hL, one_pow, one_mul] at h₁ h₂
  have hh : f t ^ 2 ≤ 2 * (∫ z, ‖K w z‖ ^ 2 ∂cylinderMeasure d) +
      ∫ z, ‖K (none :: w) z‖ ^ 2 ∂cylinderMeasure d := by linarith
  nlinarith [sq_nonneg (|f t| - 1), sq_abs (f t)]

/-- Continuous representatives for all jets of every Fourier coefficient. -/
public theorem coefficient_family (K : List (Option (Fin d)) → LiftLp d m)
    (hK : ∀ w i, LiftWeakStep i (K w) (K (i :: w))) :
    ∃ a : List (Option (Fin d)) → (Fin d × Fin m) → (Fin d → ℤ) → ℝ → ℂ,
      (∀ w p k, Continuous (a w p k)) ∧
      (∀ w p k, a w p k =ᵐ[volume.restrict (Ioi (0 : ℝ))] rawCoeff (K w) p k) ∧
      (∀ w p k t, 0 ≤ t → HasDerivWithinAt (a w p k) (a (none :: w) p k t) (Ici 0) t) ∧
      (∀ w p k i t, 0 ≤ t →
        a (some i :: w) p k t = cellSymbol k (basis i) * a w p k t) ∧
      (∀ w, ∃ C ≥ 0, ∀ p k t, 0 ≤ t → ‖a w p k t‖ ≤ C) := by
  choose r hr hre hrd using fun w p k =>
    lift_fourier_depth K (fun w => hK w none) p k Complex.reCLM w
  choose j hj hje hjd using fun w p k =>
    lift_fourier_depth K (fun w => hK w none) p k Complex.imCLM w
  let a w p k (t : ℝ) := (r w p k 0 t : ℂ) + (j w p k 0 t : ℂ) * Complex.I
  have hcont (w : List (Option (Fin d))) (p : Fin d × Fin m) (k : Fin d → ℤ) :
      Continuous (a w p k) := (Complex.continuous_ofReal.comp (hr w p k 0)).add
        ((Complex.continuous_ofReal.comp (hj w p k 0)).mul continuous_const)
  have hae (w : List (Option (Fin d))) (p : Fin d × Fin m) (k : Fin d → ℤ) :
      a w p k =ᵐ[volume.restrict (Ioi (0 : ℝ))] rawCoeff (K w) p k := by
    filter_upwards [hre w p k 0, hje w p k 0, coeff_moment (K w) p k Complex.reCLM,
      coeff_moment (K w) p k Complex.imCLM] with t h₁ h₂ h₃ h₄
    have h₁' : r w p k 0 t = (rawCoeff (K w) p k t).re := h₁.trans h₃.symm
    have h₂' : j w p k 0 t = (rawCoeff (K w) p k t).im := h₂.trans h₄.symm
    simp only [a, h₁', h₂', Complex.re_add_im]
  have hrnext (w : List (Option (Fin d))) (p : Fin d × Fin m) (k : Fin d → ℤ) :
      EqOn (r w p k 1) (r (none :: w) p k 0) (Ici 0) :=
    continuous_depth_unique (hr w p k 1) (hr (none :: w) p k 0)
      ((hre w p k 1).trans (hre (none :: w) p k 0).symm)
  have hjnext (w : List (Option (Fin d))) (p : Fin d × Fin m) (k : Fin d → ℤ) :
      EqOn (j w p k 1) (j (none :: w) p k 0) (Ici 0) :=
    continuous_depth_unique (hj w p k 1) (hj (none :: w) p k 0)
      ((hje w p k 1).trans (hje (none :: w) p k 0).symm)
  refine ⟨a, hcont, hae, ?_, ?_, ?_⟩
  · intro w p k t ht
    have h := (hrd w p k 0 t ht).ofReal_comp.add
      ((hjd w p k 0 t ht).ofReal_comp.mul_const Complex.I)
    rw [hrnext w p k ht, hjnext w p k ht] at h
    exact h
  · intro w p k i t ht
    apply continuous_depth_unique (hcont (some i :: w) p k)
      (continuous_const.mul (hcont w p k)) _ ht
    exact (hae _ _ _).trans ((coeff_phase (hK w (some i)) p k).trans
      ((hae w p k).symm.mono (fun _ h => congrArg (fun v => cellSymbol k (basis i) * v) h)))
  · intro w
    let B := 1 + 2 * (∫ z, ‖K w z‖ ^ 2 ∂cylinderMeasure d) +
      ∫ z, ‖K (none :: w) z‖ ^ 2 ∂cylinderMeasure d
    refine ⟨2 * B, by dsimp [B]; positivity, fun p k t ht => ?_⟩
    have h₁ := moment_uniform K p k Complex.reCLM Complex.reCLM_norm w
      (hr w p k 0) (hr w p k 1) (hre w p k 0) (hre w p k 1) (hrd w p k 0) t ht
    have h₂ := moment_uniform K p k Complex.imCLM Complex.imCLM_norm w
      (hj w p k 0) (hj w p k 1) (hje w p k 0) (hje w p k 1) (hjd w p k 0) t ht
    calc
      ‖a w p k t‖ ≤ ‖(r w p k 0 t : ℂ)‖ + ‖(j w p k 0 t : ℂ) * Complex.I‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]; dsimp [B]; linarith

/- The lattice counting argument is that of BoundaryLayers/Proofs/Cell/Fourier/Fourier.lean. -/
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

private theorem coordinate_le_symbol {d : ℕ} (z : Fin d → ℤ) (i : Fin d) :
    ((z i).natAbs : ℝ) ≤ ‖cellSymbol z (basis i)‖ := by
  have hπ : 1 ≤ 2 * Real.pi := by linarith [Real.one_le_pi_div_two]
  have hi : inner ℝ (lattice z) (basis i) = (z i : ℝ) := by
    simp [basis, EuclideanSpace.inner_single_right, lattice, vec]
  rw [cellSymbol, hi, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi), ← Int.cast_abs, Int.abs_eq_natAbs]
  exact le_mul_of_one_le_left (by positivity) hπ


public theorem rapid_bounds
    {a : List (Option (Fin d)) → (Fin d × Fin m) → (Fin d → ℤ) → ℝ → ℂ}
    (hphase : ∀ w p k i t, 0 ≤ t →
        a (some i :: w) p k t = cellSymbol k (basis i) * a w p k t)
    (hb : ∀ w, ∃ C ≥ 0, ∀ p k t, 0 ≤ t → ‖a w p k t‖ ≤ C)
    (w : List (Option (Fin d))) (n : ℕ) :
    ∃ B : (Fin d → ℤ) → ℝ, Summable B ∧
      ∀ p k t, 0 ≤ t → cellWeight k ^ n * ‖a w p k t‖ ≤ B k := by
  choose C hC hCb using hb
  let r := n + d + 2
  let M := C w + ∑ i : Fin d, C (List.replicate r (some i) ++ w)
  have hM : 0 ≤ M := add_nonneg (hC _) (Finset.sum_nonneg fun _ _ => hC _)
  have hwM : C w ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hC _)
  have hiM (i : Fin d) : C (List.replicate r (some i) ++ w) ≤ M :=
    (Finset.single_le_sum (f := fun i => C (List.replicate r (some i) ++ w))
      (fun i _ => hC _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left (hC _))
  have hrep (j : ℕ) (i : Fin d) (p : Fin d × Fin m) (k : Fin d → ℤ) (t : ℝ) (ht : 0 ≤ t) :
      a (List.replicate j (some i) ++ w) p k t =
        cellSymbol k (basis i) ^ j * a w p k t := by
    induction j with
    | zero => simp
    | succ j ih => rw [List.replicate_succ, List.cons_append, hphase _ _ _ _ _ ht,
        ih, pow_succ', mul_assoc]
  have hrad (p : Fin d × Fin m) (k : Fin d → ℤ) (t : ℝ) (ht : 0 ≤ t) :
      (latticeRadius k : ℝ) ^ r * ‖a w p k t‖ ≤ 2 ^ r * M := by
    let N : ℕ := Finset.univ.sup (fun i : Fin d => (k i).natAbs)
    by_cases hN : N = 0
    · have hR : latticeRadius k = 1 := by change 1 + N = 1; rw [hN]
      rw [hR, Nat.cast_one, one_pow, one_mul]
      exact ((hCb w p k t ht).trans hwM).trans
        (le_mul_of_one_le_left hM (one_le_pow₀ (by norm_num)))
    · have hn : (Finset.univ : Finset (Fin d)).Nonempty := by
        by_contra he
        exact hN (by simp [N, Finset.not_nonempty_iff_eq_empty.mp he])
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup _ hn (fun i => (k i).natAbs)
      have hi : N = (k i).natAbs := hi
      have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
      have hR : (latticeRadius k : ℝ) ≤ 2 * ‖cellSymbol k (basis i)‖ := by
        have hc := coordinate_le_symbol k i
        rw [← hi] at hc
        change ((1 + N : ℕ) : ℝ) ≤ _
        push_cast
        linarith
      have h := (hCb (List.replicate r (some i) ++ w) p k t ht).trans (hiM i)
      rw [hrep r i p k t ht, norm_mul, norm_pow] at h
      calc
        _ ≤ (2 * ‖cellSymbol k (basis i)‖) ^ r * ‖a w p k t‖ := by gcongr
        _ = 2 ^ r * (‖cellSymbol k (basis i)‖ ^ r * ‖a w p k t‖) := by rw [mul_pow, mul_assoc]
        _ ≤ _ := by gcongr
  let B (k : Fin d → ℤ) := ((d + 1 : ℝ) ^ n * 2 ^ r * M) * ((latticeRadius k : ℝ) ^ (d + 2))⁻¹
  refine ⟨B, (summable_latticeRadius d).mul_left _, fun p k t ht => ?_⟩
  have hp : (0 : ℝ) < latticeRadius k := by exact_mod_cast latticeRadius_pos k
  dsimp only [B]
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos hp _)).2
  calc
    _ ≤ ((d + 1 : ℝ) * latticeRadius k) ^ n * ‖a w p k t‖ *
        (latticeRadius k : ℝ) ^ (d + 2) := by
      have hw : 0 ≤ cellWeight k := by unfold cellWeight; positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hw (weight_le_radius k) n) (norm_nonneg _)) (pow_nonneg hp.le _)
    _ = (d + 1 : ℝ) ^ n * ((latticeRadius k : ℝ) ^ r * ‖a w p k t‖) := by
      dsimp [r]; rw [mul_pow, show n + d + 2 = n + (d + 2) by omega, pow_add]; ring
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hrad p k t ht) (by positivity)

end LiftSmooth
end BoundaryLayers
