/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.WeightedEnergy.Inverse
import BoundaryLayers.Proofs.Cell.Fourier.Main
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import all BoundaryLayers.Proofs.Cell.FourierNorms.FourierNorms
import all BoundaryLayers.Proofs.Phase.MovingCalculusAndModalGreen.MovingCalculus
import Mathlib.Analysis.Calculus.MeanValue

/-! The free part of the normal flux vanishes, the flux potential, and the free part of the solution.
Expansion paper, Lemma 6.3, Step 2. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.WeightedEnergy

variable {d m : ℕ} {ν : Point d}

public theorem Near.phaseD {W : LiftFunction d m} (hW : Near W) (ν : Point d) (i : Fin d) :
    Near (BoundaryLayers.phaseD ν i W) := hW.dir _

private theorem direction_split (ν : Point d) (i : Fin d) (L : Point d × ℝ →L[ℝ] Value m) :
    L (basis i, -ν i) = L (basis i, 0) + (-ν i) • L (0, 1) := by
  rw [← map_smul, ← map_add]
  simp

/-- The coefficients of `D f`. -/
public theorem coeff_phaseD {f : LiftFunction d m} (hf : Near f) (i : Fin d) (α : Fin m) (k : Fin d → ℤ) {t : ℝ}
    (ht : 0 ≤ t) : coeff (phaseD ν i f) α k t =
      cellSymbol k (basis i) * coeff f α k t - ν i * coeff (fun z => fderiv ℝ f z (0, 1)) α k t := by
  have h : phaseD ν i f = fun z => fderiv ℝ f z (basis i, 0) + (-ν i) • fderiv ℝ f z (0, 1) :=
    funext fun z => direction_split ν i (fderiv ℝ f z)
  rw [h, coeff_add (hf.dir _) ((hf.dir _).const_smul _) α k ht, coeff_dir hf _ α k ht, coeff_const_smul]
  push_cast
  ring

/-- The coefficients are differentiable in the depth. -/
public theorem coeff_hasDerivAt {f : LiftFunction d m} (hf : Near f) (α : Fin m) (k : Fin d → ℤ) {t : ℝ}
    (ht : 0 ≤ t) : HasDerivAt (coeff f α k) (coeff (fun z => fderiv ℝ f z (0, 1)) α k t) t := by
  have hg : SmoothNear (cylinder d) fun z => complexComponent α (f z) := (hf.clm (complexComponent α)).1
  have h := movingScalarDeriv (0 : Point d) hg k ht
  have h1 : movingScalar (0 : Point d) (fun z => complexComponent α (f z)) k = coeff f α k := by
    funext s
    simp only [movingScalar, smul_zero, add_zero]
    rfl
  have h2 : movingScalar (0 : Point d) (fun z => fderiv ℝ (fun z => complexComponent α (f z)) z (0, 1)) k t =
      coeff (fun z => fderiv ℝ f z (0, 1)) α k t := by
    simp only [movingScalar, smul_zero, add_zero]
    unfold coeff
    congr 1
    funext y
    have hd := (complexComponent α).hasFDerivAt.comp (y, t)
      (((hf.at (show (y, t) ∈ cylinder d from ht)).differentiableAt (by simp)).hasFDerivAt)
    exact congrArg (fun D : Point d × ℝ →L[ℝ] ℂ => D (0, 1)) hd.fderiv
  rw [h1, h2] at h
  exact h

/-- At a free mode the symbol of a derivative sees only the component along `ν`. -/
private theorem free_symbol_unit (hν : ‖ν‖ = 1) {k : Fin d → ℤ} (hk : project ν (lattice k) = 0) (v : Point d) :
    cellSymbol k v = cellSymbol k ν * (inner ℝ ν v : ℝ) := by
  have h : lattice k = inner ℝ ν (lattice k) • ν := sub_eq_zero.mp hk
  have h1 (w : Point d) : inner ℝ (lattice k) w = inner ℝ ν (lattice k) * inner ℝ ν w := by
    conv_lhs => rw [h, real_inner_smul_left]
  simp only [cellSymbol, h1, real_inner_self_eq_norm_sq, hν]
  push_cast
  ring

/-- A continuous function on the closed cylinder which vanishes at positive depth vanishes. -/
public theorem zero_of_pos {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Point d × ℝ → E}
    (hg : Near g) (h : ∀ y t, 0 < t → g (y, t) = 0) : EqOn g (fun _ => 0) (cylinder d) := by
  rintro ⟨y, t⟩ ht
  have hc : ContinuousOn (fun s => g (y, s)) (Ici 0) := fun s hs =>
    ((hg.at (show (y, s) ∈ cylinder d from hs)).continuousAt.comp (f := fun s : ℝ => (y, s))
      (by fun_prop)).continuousWithinAt
  have h1 : EqOn (fun s => g (y, s)) (fun _ => 0) (Ioi 0) := fun s hs => h y s hs
  exact h1.of_subset_closure hc continuousOn_const Ioi_subset_Ici_self (by rw [closure_Ioi]) ht

/-- One coefficient is bounded by the norm on one period. -/
private theorem coeff_sq_le {f : LiftFunction d m} (hf : Near f) (α : Fin m) (k : Fin d → ℤ) {t : ℝ} (ht : 0 ≤ t) :
    ‖coeff f α k t‖ ^ 2 ≤ average fun y => ‖f (y, t)‖ ^ 2 := by
  have hs := smooth_component (hf.slice ht) α
  obtain ⟨hi, hp⟩ := TorusParseval.proof d _ hs
  refine (le_hasSum hp k fun _ _ => sq_nonneg _).trans ?_
  refine integral_mono hi (((((hf.slice ht).1.continuous.norm).pow 2).continuousOn.integrableOn_compact
    compactCell).mono_set cellSubset) fun y => ?_
  change ‖complexComponent α (f (y, t))‖ ^ 2 ≤ ‖f (y, t)‖ ^ 2
  rw [complexComponent_norm]
  exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using PiLp.norm_apply_le (f (y, t)) α) 2

private instance : SFinite (torus d) := by unfold torus; infer_instance

/-- The free part of the normal flux vanishes, because it is transported and square integrable.
Expansion paper, Lemma 6.3, Step 2. -/
public theorem free_flux (hν : ‖ν‖ = 1) {F : Fin d → LiftFunction d m} (hF : ∀ i, Near (F i))
    (heq : ∀ y t, 0 < t → ∑ i, phaseD ν i (F i) (y, t) = 0)
    (hL : MemLp (fun z => ∑ i, ν i • F i z) 2 (cylinderMeasure d)) {k : Fin d → ℤ}
    (hk : project ν (lattice k) = 0) (α : Fin m) {t : ℝ} (ht : 0 ≤ t) :
    coeff (fun z => ∑ i, ν i • F i z) α k t = 0 := by
  have he : Near fun z => ∑ i, ν i • F i z := Near.sum _ fun i _ => (hF i).const_smul _
  let c : ℝ → ℂ := coeff (fun z => ∑ i, ν i • F i z) α k
  let lam : ℂ := cellSymbol k ν
  have hc (s : ℝ) (hs : 0 ≤ s) : c s = ∑ i, (ν i : ℂ) * coeff (F i) α k s := by
    change coeff _ α k s = _
    rw [coeff_sum _ (fun i _ => (hF i).const_smul _) α k hs]
    simp only [coeff_const_smul]
  -- the transport equation of the free mode
  have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivAt c (lam * c s) s := by
    have h1 := coeff_hasDerivAt he α k hs
    have h2 : coeff (fun z => fderiv ℝ (fun z => ∑ i, ν i • F i z) z (0, 1)) α k s =
        ∑ i, (ν i : ℂ) * coeff (fun z => fderiv ℝ (F i) z (0, 1)) α k s := by
      have h3 : EqOn (fun z => fderiv ℝ (fun z => ∑ i, ν i • F i z) z (0, 1))
          (fun z => ∑ i, ν i • fderiv ℝ (F i) z (0, 1)) (cylinder d) := by
        intro z hz
        have hdi (i : Fin d) : HasFDerivAt (fun z => ν i • F i z) (ν i • fderiv ℝ (F i) z) z :=
          (((hF i).at hz).differentiableAt (by simp)).hasFDerivAt.const_smul (ν i)
        dsimp only
        rw [(HasFDerivAt.fun_sum fun i _ => hdi i).fderiv]
        simp only [sum_apply, smul_apply]
      rw [coeff_congr h3 α k hs, coeff_sum _ (fun i _ => ((hF i).dir _).const_smul _) α k hs]
      simp only [coeff_const_smul]
    have h4 := coeff_congr (zero_of_pos (Near.sum Finset.univ fun i _ => (hF i).phaseD ν i) heq) α k hs
    rw [coeff_sum _ (fun i _ => (hF i).phaseD ν i) α k hs, coeff_zero] at h4
    simp only [coeff_phaseD (hF _) _ α k hs, Finset.sum_sub_distrib] at h4
    have h5 : ∑ i, cellSymbol k (basis i) * coeff (F i) α k s = lam * c s := by
      rw [hc s hs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [free_symbol_unit hν hk, show inner ℝ ν (basis i) = ν i by
        simp [basis, EuclideanSpace.inner_single_right]]
      ring
    rw [h2, ← sub_eq_zero.mp h4, h5] at h1
    exact h1
  have hp (s : ℝ) (hs : 0 ≤ s) : HasDerivAt (fun s : ℝ => Complex.exp (-(lam * s)) * c s) 0 s := by
    have h1 : HasDerivAt (fun s : ℝ => -(lam * (s : ℂ))) (-(lam * 1)) s :=
      ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul lam).neg
    have h2 := h1.cexp.mul (hd s hs)
    convert h2 using 1
    ring
  have hcst (s : ℝ) (hs : 0 ≤ s) : ‖c s‖ = ‖c 0‖ := by
    have h1 := constant_of_has_deriv_right_zero (f := fun s : ℝ => Complex.exp (-(lam * s)) * c s) (a := 0) (b := s)
      (fun x hx => (hp x hx.1).continuousAt.continuousWithinAt) (fun x hx => (hp x hx.1).hasDerivWithinAt) s
      ⟨hs, le_rfl⟩
    have h2 (x : ℝ) : ‖Complex.exp (-(lam * x))‖ = 1 := by
      have h3 : -(lam * (x : ℂ)) = ((-(2 * Real.pi * inner ℝ (lattice k) ν * x) : ℝ) : ℂ) * Complex.I := by
        simp only [lam, cellSymbol]
        push_cast
        ring
      rw [h3, Complex.norm_exp_ofReal_mul_I]
    have h4 := congrArg norm h1
    rwa [norm_mul, norm_mul, h2, h2, one_mul, one_mul] at h4
  -- a constant is square integrable on the half-line only if it is zero
  have hi : Integrable (fun s => ∫ y, ‖∑ i, ν i • F i (y, s)‖ ^ 2 ∂torus d) (volume.restrict (Ioi (0 : ℝ))) :=
    (show Integrable (fun z => ‖∑ i, ν i • F i z‖ ^ 2) ((torus d).prod (volume.restrict (Ioi 0))) from
      (memLp_two_iff_integrable_sq_norm hL.aestronglyMeasurable).mp hL).integral_prod_right
  have hci : Integrable (fun _ : ℝ => ‖c 0‖ ^ 2) (volume.restrict (Ioi (0 : ℝ))) := by
    refine hi.mono' aestronglyMeasurable_const ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← hcst s (le_of_lt hs)]
    exact coeff_sq_le he α k (le_of_lt hs)
  have h0 : ‖c 0‖ ^ 2 = 0 := by
    rcases integrable_const_iff.mp hci with h | h
    · exact h
    · have h1 := h.measure_univ_lt_top
      simp at h1
  have h1 : ‖c t‖ = 0 := by rw [hcst t ht]; exact pow_eq_zero_iff two_ne_zero |>.mp h0
  exact norm_eq_zero.mp h1

/-! ## The flux potential -/

/-- The inverses of a function without free part are a potential for it. -/
public theorem potential_div {H T : ℝ} {σ : ℕ} (hν : ‖ν‖ = 1) (hH : 1 ≤ H) (hT : 1 ≤ T) (gap : ModeGap H σ ν T)
    {e : LiftFunction d m} (he : Near e) {Ψ : Fin d → LiftFunction d m} (hΨ : ∀ i, IsInverse ν i e (Ψ i))
    (hfree : ∀ k, project ν (lattice k) = 0 → ∀ α t, 0 ≤ t → coeff e α k t = 0) :
    EqOn (fun z => ∑ i, phaseD ν i (Ψ i) z) e (cylinder d) ∧
      EqOn (fun z => ∑ i, ν i • Ψ i z) (fun _ => 0) (cylinder d) := by
  refine ⟨eqOn_of_coeff (Near.sum _ fun i _ => (hΨ i).1.phaseD ν i) he fun α k t ht => ?_,
    eqOn_of_coeff (Near.sum _ fun i _ => (hΨ i).1.const_smul _) (Near.const 0) fun α k t ht => ?_⟩
  · rw [coeff_sum _ (fun i _ => (hΨ i).1.phaseD ν i) α k ht]
    have h1 (i : Fin d) : coeff (phaseD ν i (Ψ i)) α k t = symbol ν i k * cellSymbol k (basis i) * coeff e α k t -
        symbol ν i k * ν i * coeff (fun z => fderiv ℝ e z (0, 1)) α k t := by
      rw [coeff_phaseD (hΨ i).1 i α k ht, (hΨ i).2 α k t ht, ((hΨ i).dir hH hT gap he (0, 1)).2 α k t ht]
      ring
    simp only [h1, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [sum_symbol_mul ν hν, sum_normal_symbol ν hν, zero_mul, sub_zero]
    split_ifs with hk
    · rw [hfree k hk α t ht, mul_zero]
    · rw [one_mul]
  · rw [coeff_sum _ (fun i _ => (hΨ i).1.const_smul _) α k ht, coeff_zero]
    have h1 (i : Fin d) : coeff (fun z => ν i • Ψ i z) α k t = symbol ν i k * ν i * coeff e α k t := by
      rw [coeff_const_smul, (hΨ i).2 α k t ht]
      ring
    simp only [h1, ← Finset.sum_mul]
    rw [sum_normal_symbol ν hν, zero_mul]

/-- After subtraction of the inverses of its derivatives only the free part of a function is left: it is constant in
the directions orthogonal to `ν`. -/
public theorem free_remainder (hν : ‖ν‖ = 1) {W : LiftFunction d m} (hW : Near W) {u : Fin d → LiftFunction d m}
    (hu : ∀ i, IsInverse ν i (phaseD ν i W) (u i)) {v : Point d} (hv : inner ℝ ν v = 0) :
    EqOn (fun z => fderiv ℝ (fun z => W z - ∑ i, u i z) z (v, 0)) (fun _ => 0) (cylinder d) := by
  have h0 : Near fun z => W z - ∑ i, u i z := hW.sub (Near.sum _ fun i _ => (hu i).1)
  refine eqOn_of_coeff (h0.dir _) (Near.const 0) fun α k t ht => ?_
  rw [coeff_dir h0 v α k ht, coeff_zero, coeff_sub hW (Near.sum _ fun i _ => (hu i).1) α k ht,
    coeff_sum _ (fun i _ => (hu i).1) α k ht]
  have h1 (i : Fin d) : coeff (u i) α k t = symbol ν i k * cellSymbol k (basis i) * coeff W α k t -
      symbol ν i k * ν i * coeff (fun z => fderiv ℝ W z (0, 1)) α k t := by
    rw [(hu i).2 α k t ht, coeff_phaseD hW i α k ht]
    ring
  simp only [h1, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [sum_symbol_mul ν hν, sum_normal_symbol ν hν]
  split_ifs with hk
  · rw [free_symbol_unit hν hk, hv]
    simp
  · simp

end BoundaryLayers.WeightedEnergy
