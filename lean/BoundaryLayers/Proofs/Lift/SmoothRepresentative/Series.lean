/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lift.Energy
import BoundaryLayers.Proofs.Lift.SmoothRepresentative.Coefficients
import BoundaryLayers.Proofs.Cell.PeriodicParts.PeriodicParts
import BoundaryLayers.Proofs.Cell.FourierNorms.Synthesis
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! Summation and differentiation on the closed cylinder, SZ16 L1051–1059. -/

open Set Filter MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section

namespace BoundaryLayers
namespace LiftSmooth

variable {d m : ℕ}

private def openHalf (d : ℕ) : Set (Point d × ℝ) := univ ×ˢ Ioi 0
private theorem openHalf_open : IsOpen (openHalf d) := isOpen_univ.prod isOpen_Ioi
private theorem openHalf_convex : Convex ℝ (openHalf d) := convex_univ.prod (convex_Ioi _)
private theorem openHalf_closure : closure (openHalf d) = cylinder d := by
  rw [openHalf, closure_prod_eq, closure_univ, closure_Ioi]
  ext z
  simp [cylinder]

public theorem cylinder_unique : UniqueDiffOn ℝ (cylinder d) := by
  have h : cylinder d = univ ×ˢ Ici 0 := by ext z; simp [cylinder]
  rw [h]
  exact uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)

@[expose] public def axisDual (i : Option (Fin d)) : (Point d × ℝ) →L[ℝ] ℝ :=
  i.elim (ContinuousLinearMap.snd ℝ _ _) (fun j =>
    (EuclideanSpace.proj j).comp (ContinuousLinearMap.fst ℝ _ _))

private theorem axisDual_apply (i j : Option (Fin d)) :
    axisDual i (liftAxis j) = if i = j then 1 else 0 := by
  cases i <;> cases j <;> simp [axisDual, liftAxis, basis,
    ContinuousLinearMap.comp_apply, PiLp.proj_apply]

public theorem axis_expansion (z : Point d × ℝ) :
    ∑ i : Option (Fin d), axisDual i z • liftAxis i = z := by
  rw [Fintype.sum_option]
  have h : ∑ i : Fin d, z.1 i • basis i = z.1 := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, basis] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr z.1
  apply Prod.ext
  · simpa [axisDual, liftAxis, Prod.fst_sum] using h
  · simp [axisDual, liftAxis, Prod.snd_sum]

@[expose] public def jetLinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Option (Fin d) → E) : (Point d × ℝ) →L[ℝ] E :=
  ∑ i, (axisDual i).smulRight (v i)

public theorem jetLinear_axis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Option (Fin d) → E) (i : Option (Fin d)) :
    jetLinear v (liftAxis i) = v i := by
  classical
  simp only [jetLinear, sum_apply, ContinuousLinearMap.smulRight_apply,
    axisDual_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

private theorem linear_eq_jetLinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : (Point d × ℝ) →L[ℝ] E) : L = jetLinear (fun i => L (liftAxis i)) := by
  apply ContinuousLinearMap.ext
  intro z
  have h := congrArg L (axis_expansion z)
  simpa only [map_sum, map_smul, jetLinear, sum_apply,
    ContinuousLinearMap.smulRight_apply] using h.symm

public theorem jetLinear_smooth {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set D} {n : ℕ∞ω}
    {v : Option (Fin d) → D → E} (hv : ∀ i, ContDiffOn ℝ n (v i) s) :
    ContDiffOn ℝ n (fun z => jetLinear (fun i => v i z)) s := by
  have h (i : Option (Fin d)) : ContDiffOn ℝ n
      (fun z => (axisDual i).smulRight (v i z)) s :=
    ((ContinuousLinearMap.smulRightL ℝ (Point d × ℝ) E (axisDual i)).contDiff.comp_contDiffOn
      (hv i))
  simpa only [jetLinear, Finset.sum_apply] using
    (ContDiffOn.sum (s := Finset.univ) (fun i _ => h i))

public theorem jetLinear_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Option (Fin d) → E) :
    ‖jetLinear v‖ ≤ ∑ i, ‖axisDual i‖ * ‖v i‖ := by
  apply (norm_sum_le _ _).trans
  simp only [ContinuousLinearMap.norm_smulRight_apply, le_refl]

variable {a : List (Option (Fin d)) → (Fin d × Fin m) → (Fin d → ℤ) → ℝ → ℂ}

@[expose] public def mode (a : List (Option (Fin d)) → (Fin d × Fin m) → (Fin d → ℤ) → ℝ → ℂ)
    (w : List (Option (Fin d))) (p : Fin d × Fin m) (k : Fin d → ℤ) (z : Point d × ℝ) :=
  a w p k z.2 * cellCharacter k z.1

@[expose] public def synth (a : List (Option (Fin d)) → (Fin d × Fin m) → (Fin d → ℤ) → ℝ → ℂ)
    (w : List (Option (Fin d))) (p : Fin d × Fin m) (z : Point d × ℝ) : ℂ :=
  ∑' k, mode a w p k z

private theorem mode_derivative
    (hd : ∀ w p k t, 0 ≤ t → HasDerivWithinAt (a w p k) (a (none :: w) p k t) (Ici 0) t)
    (hp : ∀ w p k i t, 0 ≤ t → a (some i :: w) p k t = cellSymbol k (basis i) * a w p k t)
    (w : List (Option (Fin d))) (p : Fin d × Fin m) (k : Fin d → ℤ) (z : Point d × ℝ)
    (hz : z ∈ openHalf d) :
    HasFDerivAt (mode a w p k) (jetLinear (fun i => mode a (i :: w) p k z)) z := by
  have ht : 0 < z.2 := hz.2
  have ha := ((hd w p k z.2 ht.le).hasDerivAt (Ici_mem_nhds ht)).hasFDerivAt.comp z hasFDerivAt_snd
  have hc := (((TorusCharacterCalc.proof d k).1.1.differentiable (by simp) z.1).hasFDerivAt.comp
    z hasFDerivAt_fst)
  have hh : HasFDerivAt (mode a w p k) _ z := ha.mul hc
  apply hh.congr_fderiv
  refine (linear_eq_jetLinear _).trans ?_
  congr 1
  funext i
  cases i with
  | none =>
    change a w p k z.2 * fderiv ℝ (cellCharacter k) z.1 0 +
      cellCharacter k z.1 * (1 : ℝ) • a (none :: w) p k z.2 = _
    rw [map_zero, mul_zero, zero_add, one_smul]
    exact mul_comm _ _
  | some j =>
    change a w p k z.2 * fderiv ℝ (cellCharacter k) z.1 (basis j) +
      cellCharacter k z.1 * (0 : ℝ) • a (none :: w) p k z.2 = _
    rw [zero_smul, mul_zero, add_zero, (TorusCharacterCalc.proof d k).2.2, mode, hp _ _ _ _ _ ht.le]
    ring

private theorem mode_norm (w : List (Option (Fin d))) (p : Fin d × Fin m) (k : Fin d → ℤ)
    (z : Point d × ℝ) : ‖mode a w p k z‖ = ‖a w p k z.2‖ := by
  rw [mode, norm_mul, (TorusCharacterCalc.proof d k).2.1, mul_one]

public theorem synth_regular
    (hc : ∀ w p k, Continuous (a w p k))
    (hd : ∀ w p k t, 0 ≤ t → HasDerivWithinAt (a w p k) (a (none :: w) p k t) (Ici 0) t)
    (hp : ∀ w p k i t, 0 ≤ t → a (some i :: w) p k t = cellSymbol k (basis i) * a w p k t)
    (hb : ∀ w, ∃ C ≥ 0, ∀ p k t, 0 ≤ t → ‖a w p k t‖ ≤ C) :
    (∀ w p, ContDiffOn ℝ ∞ (synth a w p) (cylinder d)) ∧
      ∀ w p z, z ∈ cylinder d →
        HasFDerivWithinAt (synth a w p)
          (jetLinear (fun i => synth a (i :: w) p z)) (cylinder d) z := by
  choose B hBs hB using fun w => rapid_bounds hp hb w 0
  have hbound (w : List (Option (Fin d))) (p : Fin d × Fin m) (k : Fin d → ℤ)
      (z : Point d × ℝ) (hz : z ∈ cylinder d) : ‖mode a w p k z‖ ≤ B w k := by
    rw [mode_norm]
    simpa using hB w p k z.2 hz
  have hs (w : List (Option (Fin d))) (p : Fin d × Fin m) (z : Point d × ℝ) (hz : z ∈ cylinder d) :
      Summable (fun k => mode a w p k z) :=
    Summable.of_norm_bounded (hBs w) (fun k => hbound w p k z hz)
  have hcont (w : List (Option (Fin d))) (p : Fin d × Fin m) :
      ContinuousOn (synth a w p) (cylinder d) :=
    continuousOn_tsum (fun k => (((hc w p k).comp continuous_snd).mul
      ((TorusCharacterCalc.proof d k).1.1.continuous.comp continuous_fst)).continuousOn)
      (hBs w) (fun k z hz => hbound w p k z hz)
  have hsumD (w : List (Option (Fin d))) :
      Summable (fun k => ∑ i : Option (Fin d), ‖axisDual i‖ * B (i :: w) k) :=
    by
      have H (s : Finset (Option (Fin d))) : Summable (fun k => ∑ i ∈ s, ‖axisDual i‖ * B (i :: w) k) := by
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ih =>
          simpa only [Finset.sum_insert hi] using ((hBs (i :: w)).mul_left ‖axisDual i‖).add ih
      exact H Finset.univ
  have hDb (w : List (Option (Fin d))) (p : Fin d × Fin m) (k : Fin d → ℤ)
      (z : Point d × ℝ) (hz : z ∈ cylinder d) :
      ‖jetLinear (fun i => mode a (i :: w) p k z)‖ ≤ ∑ i, ‖axisDual i‖ * B (i :: w) k :=
    (jetLinear_norm _).trans (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hbound _ _ _ _ hz) (norm_nonneg _))
  have hDsum (w : List (Option (Fin d))) (p : Fin d × Fin m) (z : Point d × ℝ)
      (hz : z ∈ cylinder d) :
      (∑' k, jetLinear (fun i => mode a (i :: w) p k z)) =
        jetLinear (fun i => synth a (i :: w) p z) := by
    unfold jetLinear synth
    rw [Summable.tsum_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      exact ((ContinuousLinearMap.smulRightL ℝ (Point d × ℝ) ℂ (axisDual i)).map_tsum
        (hs (i :: w) p z hz)).symm
    · intro i _
      exact ((ContinuousLinearMap.smulRightL ℝ (Point d × ℝ) ℂ (axisDual i)).summable
        (hs (i :: w) p z hz))
  have hsub : openHalf d ⊆ cylinder d := by rw [← openHalf_closure]; exact subset_closure
  have hAt (w : List (Option (Fin d))) (p : Fin d × Fin m) (z : Point d × ℝ)
      (hz : z ∈ openHalf d) :
      HasFDerivAt (synth a w p) (jetLinear (fun i => synth a (i :: w) p z)) z := by
    have h := hasFDerivAt_tsum_of_isPreconnected (hsumD w) openHalf_open
      openHalf_convex.isPreconnected (fun k z hz => mode_derivative hd hp w p k z hz)
      (fun k z hz => hDb w p k z (hsub hz)) hz (hs w p z (hsub hz)) hz
    rw [hDsum w p z (hsub hz)] at h
    exact h
  have hWithin (w : List (Option (Fin d))) (p : Fin d × Fin m) (z : Point d × ℝ)
      (hz : z ∈ cylinder d) :
      HasFDerivWithinAt (synth a w p) (jetLinear (fun i => synth a (i :: w) p z)) (cylinder d) z := by
    rw [← openHalf_closure]
    apply hasFDerivWithinAt_closure_of_tendsto_fderiv
      (fun y hy => (hAt w p y hy).differentiableAt.differentiableWithinAt)
      openHalf_convex openHalf_open
    · intro y hy
      exact (hcont w p y (openHalf_closure ▸ hy)).mono hsub
    · have hC : ContinuousOn (fun y => jetLinear (fun i => synth a (i :: w) p y)) (cylinder d) := by
        have h (i : Option (Fin d)) : ContinuousOn
            (fun y => (axisDual i).smulRight (synth a (i :: w) p y)) (cylinder d) :=
          (ContinuousLinearMap.smulRightL ℝ _ ℂ (axisDual i)).continuous.comp_continuousOn (hcont _ _)
        simpa only [jetLinear, Finset.sum_apply] using continuousOn_finsetSum Finset.univ (fun i _ => h i)
      apply Filter.Tendsto.congr' _ ((hC z hz).mono hsub)
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hAt w p y hy).fderiv.symm
  refine ⟨?_, hWithin⟩
  have hnat (n : ℕ) : ∀ w p, ContDiffOn ℝ n (synth a w p) (cylinder d) := by
    induction n with
    | zero => exact fun w p => contDiffOn_zero.2 (hcont w p)
    | succ n ih =>
        intro w p
        push_cast
        apply (contDiffOn_succ_iff_fderivWithin cylinder_unique).2
        refine ⟨fun z hz => (hWithin w p z hz).differentiableWithinAt, by simp, ?_⟩
        apply (jetLinear_smooth (fun i => ih (i :: w) p)).congr
        intro z hz
        exact (hWithin w p z hz).fderivWithin (cylinder_unique z hz)
  exact fun w p => contDiffOn_iff_forall_nat_le.2 fun n _ => hnat n w p

public theorem synth_slice
    (hp : ∀ w p k i t, 0 ≤ t → a (some i :: w) p k t = cellSymbol k (basis i) * a w p k t)
    (hb : ∀ w, ∃ C ≥ 0, ∀ p k t, 0 ≤ t → ‖a w p k t‖ ≤ C)
    (w : List (Option (Fin d))) (p : Fin d × Fin m) (t : ℝ) (ht : 0 ≤ t) :
    TorusSmooth (fun x => synth a w p (x, t)) ∧
    ∀ k, cellCoeff (fun x => synth a w p (x, t)) k = a w p k t := by
  have h (n : ℕ) : Summable (fun k => cellWeight k ^ n * ‖a w p k t‖) := by
    obtain ⟨B, hB, hb'⟩ := rapid_bounds hp hb w n
    exact hB.of_nonneg_of_le (fun k => by unfold cellWeight; positivity) (fun k => hb' p k t ht)
  exact ⟨(TorusFourierSynthesis.proof d (fun k => a w p k t) h).1,
    (TorusFourierSynthesis.proof d (fun k => a w p k t) h).2.1⟩

end LiftSmooth
end BoundaryLayers
