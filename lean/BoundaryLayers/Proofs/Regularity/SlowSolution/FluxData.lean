/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SlowSolution.Modes
import BoundaryLayers.Proofs.Regularity.SlowSolution.Decay
import all BoundaryLayers.Proofs.Regularity.Symbol.Exact
import BoundaryLayers.Proofs.Regularity.Ball.Modes

/-! Divergence of the slowly varying boundary current. -/

open ContinuousLinearMap
open scoped BigOperators

noncomputable section

namespace BoundaryLayers.SlowSolutionProof

variable {d m : ℕ}

@[expose] public def planeDivergence (n e : Point d) (J : Point d → Vec (Fin d × Fin m)) :
    Field d m := fun θ => vec fun α => ∑ i, e i * (-fderiv ℝ (fun y => J y (i, α)) θ n)

private theorem plane_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : Point d} {f : Point d → F} (hf : PlaneFunction n f) (v : Point d) :
    PlaneFunction n (fun x => fderiv ℝ f x v) := by
  have hl (x : Point d) : HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
    have hD : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hfx : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
      simpa using (hf.1.1.differentiable (by simp) x).hasFDerivAt
    exact hfx.comp_hasDerivAt 0 hD
  refine ⟨⟨(hf.1.1.fderiv_right (by simp)).clm_apply contDiff_const, fun x z => ?_⟩, ?_⟩
  · have heq : (fun t : ℝ => f (x + lattice z + t • v)) = fun t => f (x + t • v) := by
      funext t
      rw [show x + lattice z + t • v = (x + t • v) + lattice z by abel]
      exact hf.1.2 _ _
    have hd := hl (x + lattice z)
    rw [heq] at hd
    exact hd.unique (hl x)
  · intro x y he
    have heq : (fun t : ℝ => f (x + t • v)) = fun t => f (y + t • v) := by
      funext t
      exact hf.2 _ _ (by simp [inner_add_right, he])
    have hd := hl x
    rw [heq] at hd
    exact hd.unique (hl y)

public theorem planeDivergence_plane {n e : Point d} {J : Point d → Vec (Fin d × Fin m)}
    (hJ : PlaneFunction n J) : PlaneFunction n (planeDivergence n e J) := by
  have h (i : Fin d) (α : Fin m) :
      PlaneFunction n (fun x => fderiv ℝ (fun y => J y (i, α)) x n) := by
    have hc : PlaneFunction n (fun y => J y (i, α)) :=
      ⟨⟨(EuclideanSpace.proj (i, α) : Vec (Fin d × Fin m) →L[ℝ] ℝ).contDiff.comp hJ.1.1,
        fun x z => congrArg (fun a : Vec (Fin d × Fin m) => a (i, α)) (hJ.1.2 x z)⟩,
        fun x y hx => congrArg (fun a : Vec (Fin d × Fin m) => a (i, α)) (hJ.2 x y hx)⟩
    exact plane_deriv hc n
  refine ⟨⟨(contDiff_piLp 2).mpr fun α => ?_, fun x z => ?_⟩, fun x y hxy => ?_⟩
  · change ContDiff ℝ _ (fun x => ∑ i, e i * -fderiv ℝ (fun y => J y (i, α)) x n)
    exact ContDiff.sum fun i _ => contDiff_const.mul (h i α).1.1.neg
  · ext α
    dsimp [planeDivergence, vec]
    exact Finset.sum_congr rfl fun i _ => congrArg (fun a : ℝ => e i * -a) ((h i α).1.2 x z)
  · ext α
    dsimp [planeDivergence, vec]
    exact Finset.sum_congr rfl fun i _ => congrArg (fun a : ℝ => e i * -a) ((h i α).2 x y hxy)

public theorem slowFlux_eq_planeValue {n e : Point d} {J : Point d → Vec (Fin d × Fin m)}
    (hJ : PlaneFunction n J) (he : ‖e‖ = 1) (x : Point d) :
    slowFlux n e J x = slowValue n e (planeDivergence n e J) x := by
  let L := (innerSL ℝ e).smulRight (-n)
  have hL : L e = -n := by
    change inner ℝ e e • (-n) = -n
    simp [he]
  have hLa (y : Point d) : -(inner ℝ e y) • n = L y := by
    change -(inner ℝ e y) • n = inner ℝ e y • (-n)
    rw [neg_smul, smul_neg]
  ext α
  simp only [slowFlux, slowValue, planeDivergence, vec, PiLp.toLp_apply, hLa]
  change ∑ i, e i * fderiv ℝ (fun y => J (L y) (i, α)) x e =
    ∑ i, e i * (-fderiv ℝ (fun y => J y (i, α)) (L x) n)
  apply Finset.sum_congr rfl
  intro i _
  have h : ContDiff ℝ _ (fun y => J y (i, α)) := (EuclideanSpace.proj (i,
      α) : Vec (Fin d × Fin m) →L[ℝ] ℝ).contDiff.comp hJ.1.1
  have hd := ((h.differentiable (by simp) (L x)).hasFDerivAt.comp x L.hasFDerivAt).fderiv
  congr 1
  change fderiv ℝ ((fun y => J y (i, α)) ∘ L) x e = _
  rw [hd, comp_apply, hL, map_neg]

public theorem planeDivergence_slice {k : PhaseMode d} (hk : k ≠ 0)
    (e : Point d) {J : Point d → Vec (Fin d × Fin m)}
    (hJ : PlaneFunction (direction k) J) (c : ℤ) :
    phaseSlice (planeDivergence (direction k) e J) (c • k) =
      (‖phaseFreq (c • k)‖ : ℂ) •
        (Complex.I • phaseContract (slowFreq c e) (phaseSlice J (c • k))) := by
  let n := direction k
  let q := c • k
  ext α
  let u (i : Fin d) (y : Point d) : ℂ := (J y (i, α) : ℂ)
  let v (i : Fin d) (y : Point d) := fderiv ℝ (u i) y n
  have hu (i : Fin d) : TorusSmooth (u i) := smooth_complex_component hJ.1 (i, α)
  have hv (i : Fin d) : TorusSmooth (v i) := by
    have hplane : PlaneFunction n (u i) := ⟨hu i, fun x y h =>
      congrArg (fun a : Vec (Fin d × Fin m) => (a (i, α) : ℂ)) (hJ.2 x y h)⟩
    exact (plane_deriv hplane n).1
  have hpoint (y : Point d) : ((planeDivergence n e J y α : ℝ) : ℂ) =
      ∑ i : Fin d, (-(e i : ℂ)) * v i y := by
    simp only [planeDivergence, vec, PiLp.toLp_apply, Complex.ofReal_sum,
      Complex.ofReal_mul, Complex.ofReal_neg]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : ContDiff ℝ _ (fun y => J y (i, α)) :=
      (EuclideanSpace.proj (i, α) : Vec (Fin d × Fin m) →L[ℝ] ℝ).contDiff.comp hJ.1.1
    have hd := (Complex.ofRealCLM.hasFDerivAt.comp y
      (hs.differentiable (by simp) y).hasFDerivAt).fderiv
    change (e i : ℂ) * -((fderiv ℝ (fun y => J y (i, α)) y n : ℝ) : ℂ) =
      -(e i : ℂ) * fderiv ℝ (Complex.ofRealCLM ∘ (fun y => J y (i, α))) y n
    rw [hd, comp_apply]
    simp
  change cellCoeff (fun y => (planeDivergence n e J y α : ℂ)) q =
    (‖phaseFreq q‖ : ℂ) * (Complex.I * ∑ i, (slowFreq c e i : ℂ) * cellCoeff (u i) q)
  simp_rw [hpoint]
  rw [RegShifted.coeff_sum _ _ (fun i => ⟨contDiff_const.mul (hv i).1,
      fun x z => by rw [(hv i).2 x z]⟩)]
  have hterm (i : Fin d) : cellCoeff (fun y => -(e i : ℂ) * v i y) q =
      -(e i : ℂ) * cellCoeff (v i) q := by
    unfold cellCoeff average
    simp_rw [mul_left_comm (cellCharacter (-q) _)]
    exact MeasureTheory.integral_const_mul _ _
  have hcoef (i : Fin d) :
      cellCoeff (v i) q = cellSymbol q n * cellCoeff (u i) q :=
    TorusFourierDerivative.proof d _ (hu i) n q
  simp_rw [hterm, hcoef]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : 0 < ‖lattice k‖ := zero_lt_one.trans_le (Ball.lattice_norm_ge hk)
  have hn : inner ℝ (lattice k) n = ‖lattice k‖ := by
    dsimp [n]
    rw [direction, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hp.ne']
  have hsc : cellSymbol q n = ((2 * Real.pi * (c : ℝ) * ‖lattice k‖ : ℝ) : ℂ) * Complex.I := by
    simp only [cellSymbol, q, lattice_int_smul, real_inner_smul_left, hn]
    congr 2
    ring
  have hi : (‖phaseFreq q‖ * slowFreq c e i : ℝ) =
      -(2 * Real.pi * (c : ℝ) * ‖lattice k‖) * e i :=
    congrArg (fun x : Point d => x i) (slow_freq_scaled c k e)
  rw [hsc]
  have hi' : (‖phaseFreq q‖ : ℂ) * (slowFreq c e i : ℂ) =
      -(2 * (Real.pi : ℂ) * (c : ℂ) * (‖lattice k‖ : ℂ)) * (e i : ℂ) := by
    exact_mod_cast hi
  push_cast
  linear_combination -(Complex.I * cellCoeff (u i) q) * hi'

end BoundaryLayers.SlowSolutionProof
