/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Phase.Dictionary
import BoundaryLayers.Proofs.Cell.Fourier.Main
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import BoundaryLayers.Proofs.Phase.MultiplierEstimateAndKernelAction.KernelAction

/-! NOTE §§5, 6, using absolute Fourier expansion (AKMP L445–463). -/

open MeasureTheory Set
open scoped BigOperators ENNReal ContDiff

noncomputable section
namespace BoundaryLayers

variable {d m : ℕ}

private theorem weightTriangle (k l : PhaseMode d) :
    cellWeight (k + l) ≤ cellWeight k * cellWeight l := by
  have h : lattice (k + l) = lattice k + lattice l := by
    ext i
    simp [lattice, vec, Int.cast_add]
  unfold cellWeight
  rw [h]
  nlinarith [norm_add_le (lattice k) (lattice l), norm_nonneg (lattice k),
    norm_nonneg (lattice l), mul_nonneg (norm_nonneg (lattice k)) (norm_nonneg (lattice l))]

private theorem weightBound (s : ℤ) (k l : PhaseMode d) :
    phaseWeight 1 s k ≤ cellWeight l ^ s.natAbs * phaseWeight 1 s (k - l) := by
  have hp (j : PhaseMode d) : 0 < cellWeight j := by unfold cellWeight; positivity
  have h1 : cellWeight k ≤ cellWeight l * cellWeight (k - l) := by
    have h := weightTriangle l (k - l)
    rwa [show l + (k - l) = k by abel] at h
  have hn : cellWeight (-l) = cellWeight l := by
    have h : lattice (-l) = -lattice l := by
      ext i
      simp [lattice, vec]
    simp [cellWeight, h]
  have h2 : cellWeight (k - l) ≤ cellWeight l * cellWeight k := by
    simpa [sub_eq_add_neg, hn, mul_comm] using weightTriangle k (-l)
  simp only [phaseWeight, one_mul]
  change cellWeight k ^ s ≤ cellWeight l ^ s.natAbs * cellWeight (k - l) ^ s
  by_cases hs : 0 ≤ s
  · rw [← zpow_natCast, Int.natAbs_of_nonneg hs, ← mul_zpow]
    exact zpow_le_zpow_left₀ hs (hp k).le h1
  · have hs' : s ≤ 0 := le_of_not_ge hs
    rw [zpow_eq_inv_pow_natAbs _ hs', zpow_eq_inv_pow_natAbs _ hs']
    simp only [inv_pow]
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (hp _) _), ← div_eq_inv_mul,
      div_le_iff₀ (pow_pos (hp _) _)]
    simpa [mul_pow] using pow_le_pow_left₀ (hp _).le h2 s.natAbs

private theorem cellDerivsIterated (f : Point d → ℂ) (hf : ContDiff ℝ ∞ f)
    (w : List (Fin d)) (x : Point d) :
    cellDerivs w f x = iteratedFDeriv ℝ w.length f x (fun t => basis (w.get t)) := by
  induction w generalizing x with
  | nil => simp [cellDerivs, iteratedFDeriv_zero_apply]
  | cons i w ih =>
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ w.length f) x :=
      (hf.differentiable_iteratedFDeriv (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _))).differentiableAt
    change derivCoord i (cellDerivs w f) x =
      iteratedFDeriv ℝ (w.length + 1) f x (fun t => basis ((i :: w).get t))
    rw [hdiff.iteratedFDeriv_succ_apply_left', show cellDerivs w f = _ from funext ih]
    rfl

private theorem coeffJet (A : Coeff d m) (hA : SmoothCoefficients A)
    {r : ℕ} {M : ℝ} (hM : CoefficientBound r M A) (a b : Fin d × Fin m) :
    TorusSmooth (fun y => (A y a.1 b.1 a.2 b.2 : ℂ)) ∧
    CellJetBound r M (fun y => (A y a.1 b.1 a.2 b.2 : ℂ)) := by
  let f : Point d → ℝ := fun y => A y a.1 b.1 a.2 b.2
  let g : Point d → ℂ := Complex.ofRealCLM ∘ f
  have hf : TorusSmooth f :=
    ⟨hA.2 _ _ _ _, fun y z => congrArg (fun T : Tensor d m => T a.1 b.1 a.2 b.2) (hA.1 y z)⟩
  have hg : TorusSmooth g :=
    ⟨Complex.ofRealCLM.contDiff.comp hf.1, fun y z => congrArg Complex.ofReal (hf.2 y z)⟩
  refine ⟨hg, ?_⟩
  intro w hw x
  obtain ⟨y, hy, z, rfl⟩ := TorusCellRepresentative.proof d x
  change ‖cellDerivs w g (y + lattice z)‖ ≤ M
  rw [((TorusSmoothData.proof d g hg).1 w).1.2 y z, cellDerivsIterated g hg.1]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  have h := Complex.ofRealCLM.norm_iteratedFDeriv_comp_left (x := y) hf.1.contDiffAt
    (by simp : (w.length : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have hn : ‖Complex.ofRealCLM‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    simp
  have h' : ‖iteratedFDeriv ℝ w.length g y‖ ≤ M :=
    h.trans ((mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans (by simpa [f] using hM w.length hw y hy a.1 b.1 a.2 b.2))
  simpa [basis] using h'

private def kernelSize (A : Coeff d m) (l : PhaseMode d) : ℝ :=
  ∑ a : Fin d × Fin m, ∑ b : Fin d × Fin m,
    ‖cellCoeff (fun y => (A y a.1 b.1 a.2 b.2 : ℂ)) l‖

private theorem kernelBound (A : Coeff d m) (l : PhaseMode d) (v : PhaseGrad d m) :
    ‖phaseKernel A l v‖ ≤ kernelSize A l * ‖v‖ := by
  let u := phaseKernel A l v
  let B := EuclideanSpace.basisFun (Fin d × Fin m) ℂ
  have h : ‖u‖ ≤ ∑ a, ‖u a‖ := by
    calc
      ‖u‖ = ‖∑ a, u a • B a‖ := congrArg norm (B.sum_repr u).symm
      _ ≤ ∑ a, ‖u a • B a‖ := norm_sum_le _ _
      _ = _ := by simp [norm_smul, B.norm_eq_one]
  refine h.trans ?_
  simp only [kernelSize, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  change ‖∑ b : Fin d × Fin m, cellCoeff (fun y => (A y a.1 b.1 a.2 b.2 : ℂ)) l * v b‖ ≤ _
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v b) (norm_nonneg _)


private theorem shiftNorm (x : PhaseSeq d (PhaseGrad d m)) (l : PhaseMode d) :
    ∃ y : PhaseSeq d (PhaseGrad d m), (∀ k, y k = x (k - l)) ∧ ‖y‖ = ‖x‖ := by
  let E := Equiv.subRight l
  let y : PhaseSeq d (PhaseGrad d m) :=
    ⟨fun k => x (k - l), memℓp_gen (E.summable_iff.mpr ((lp.memℓp x).summable (by norm_num)))⟩
  refine ⟨y, fun _ => rfl, ?_⟩
  rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
  congr 1
  exact E.tsum_eq (fun k => ‖x k‖ ^ (2 : ℝ≥0∞).toReal)

private theorem phaseNormRep {u : PhaseMode d → PhaseGrad d m}
    {x : PhaseSeq d (PhaseGrad d m)} {s : ℤ} (hx : PhaseRep 1 s u x) :
    phaseNorm s u = ‖x‖ := by
  rw [phaseNorm, lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal), Real.sqrt_eq_rpow]
  norm_num
  congr 1
  apply tsum_congr
  intro k
  rw [hx k, norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < phaseWeight 1 s k from zpow_pos (by positivity) s)]

public theorem PhaseMultiplier.of_inputs (hSpectrum : PhaseSpectrumParseval.Stmt) :
    PhaseMultiplier.Stmt := by
  intro d s
  obtain ⟨D, hD, hdecay⟩ := TorusFourierDecay.proof d s.natAbs
  refine ⟨s.natAbs + d + 2, ?_⟩
  intro m M hM
  let N : ℝ := Fintype.card (Fin d × Fin m)
  refine ⟨1 + N * N * (D * M), by positivity, ?_⟩
  intro A hA hj e he
  let a (l : PhaseMode d) := cellWeight l ^ s.natAbs * kernelSize A l
  have hcoef (i j : Fin d × Fin m) :=
    hdecay _ M (coeffJet A hA hj i j).1 (coeffJet A hA hj i j).2
  have ha : Summable a := by
    simp only [a, kernelSize, Finset.mul_sum]
    exact summable_sum fun i _ => summable_sum fun j _ => (hcoef i j).1
  have haB : ∑' l, a l ≤ N * N * (D * M) := by
    simp only [a, kernelSize, Finset.mul_sum]
    rw [Summable.tsum_finsetSum (fun i _ => summable_sum fun j _ => (hcoef i j).1)]
    simp_rw [Summable.tsum_finsetSum (fun j _ => (hcoef _ j).1)]
    calc
      _ ≤ ∑ i : Fin d × Fin m, ∑ j : Fin d × Fin m, D * M :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hcoef i j).2
      _ = _ := by simp [N, mul_assoc]
  obtain ⟨x, hx, hxn⟩ := (hSpectrum e he).2.2 1 s (by norm_num)
  let f (l k : PhaseMode d) := phaseWeight 1 s k • phaseKernel A l (phaseSlice e (k - l))
  have hpos (k : PhaseMode d) : 0 < phaseWeight 1 s k :=
    zpow_pos (by positivity : 0 < 1 + 1 * ‖lattice k‖) s
  have ha0 l : 0 ≤ a l := by unfold a kernelSize cellWeight; positivity
  have hb l k : ‖f l k‖ ≤ a l * ‖x (k - l)‖ := by
    rw [hx (k - l), norm_smul, Real.norm_eq_abs, abs_of_pos (hpos _)]
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (hpos _)]
    calc
      _ ≤ phaseWeight 1 s k * (kernelSize A l * ‖phaseSlice e (k - l)‖) :=
        mul_le_mul_of_nonneg_left (kernelBound A l _) (hpos k).le
      _ ≤ (cellWeight l ^ s.natAbs * phaseWeight 1 s (k - l)) *
          (kernelSize A l * ‖phaseSlice e (k - l)‖) :=
        mul_le_mul_of_nonneg_right (weightBound s k l) (by unfold kernelSize; positivity)
      _ = _ := by unfold a; ring
  have hm l : Memℓp (f l) 2 := by
    obtain ⟨y, hy, _⟩ := shiftNorm x l
    apply Memℓp.mono' (lp.memℓp (a l • y))
    intro k
    simpa [lp.coeFn_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (ha0 l), hy k] using hb l k
  let v (l : PhaseMode d) : PhaseSeq d (PhaseGrad d m) := ⟨f l, hm l⟩
  have hv l : ‖v l‖ ≤ a l * ‖x‖ := by
    obtain ⟨y, hy, hyn⟩ := shiftNorm x l
    calc
      ‖v l‖ ≤ ‖a l • y‖ := by
        apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        intro k
        simpa [v, lp.coeFn_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (ha0 l), hy k] using hb l k
      _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ha0 l), hyn]
  have hsum := (ha.mul_right ‖x‖).of_norm_bounded hv
  let z := ∑' l, v l
  have hz : PhaseRep 1 s (phaseSlice (actOnGradient A e)) z := by
    intro k
    ext i
    let ev := (PiLp.proj 2 (fun _ : Fin d × Fin m => ℂ) i).comp
      (lp.evalCLM ℂ (fun _ : PhaseMode d => PhaseGrad d m) 2 k)
    have hh := ev.hasSum hsum.hasSum
    have hc := ((Equiv.subLeft k).hasSum_iff.mpr (phaseProductCoeff A hA e he k i)).mul_left
      (phaseWeight 1 s k : ℂ)
    change ev z = _
    apply hh.unique
    apply hc.congr_fun
    intro l
    change ev (v l) = (phaseWeight 1 s k : ℂ) * phaseKernel A (k - (k - l)) (phaseSlice e (k - l)) i
    rw [show k - (k - l) = l by abel]
    rfl
  rw [phaseNormRep hz, ← hxn rfl]
  calc
    ‖z‖ ≤ (∑' l, a l) * ‖x‖ := hsum.hasSum.norm_le_of_bounded (ha.hasSum.mul_right ‖x‖) hv
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

end BoundaryLayers
