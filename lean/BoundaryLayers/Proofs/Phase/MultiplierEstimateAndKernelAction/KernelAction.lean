/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Phase.Weights
import BoundaryLayers.Proofs.Cell.Fourier.Main
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.PeriodicParts.PeriodicParts

/-! NOTE §3, using the Fourier expansion of AKMP L445–463. -/

open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section
namespace BoundaryLayers

variable {d m : ℕ}

private theorem scalarProductCoeff {f g : Point d → ℂ}
    (hf : TorusSmooth f) (hg : TorusSmooth g) (k : PhaseMode d) :
    HasSum (fun j => cellCoeff f (k - j) * cellCoeff g j)
      (cellCoeff (fun y => f y * g y) k) := by
  obtain ⟨B, _, hj⟩ := (TorusSmoothData.proof d f hf).2 0
  obtain ⟨_, _, hd⟩ := TorusFourierDecay.proof d 0
  obtain ⟨G, _, hG⟩ := (TorusSmoothData.proof d g hg).2 (0 + d + 2)
  have hs : Summable (fun j => ‖cellCoeff g j‖) := by
    simpa using (hd g G hg hG).1
  let : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩
  let F (j : PhaseMode d) (y : Point d) :=
    cellCharacter (-k) y * (f y * (cellCoeff g j * cellCharacter j y))
  have hbound j y : ‖F j y‖ ≤ B * ‖cellCoeff g j‖ := by
    simp only [F, norm_mul, (TorusCharacterCalc.proof d _).2.1, mul_one, one_mul]
    exact mul_le_mul_of_nonneg_right (hj [] (by simp) y) (norm_nonneg _)
  have hi j : Integrable (F j) (torus d) :=
    Integrable.of_bound
      (((TorusCharacterCalc.proof d _).1.1.continuous.mul
        (hf.1.continuous.mul (continuous_const.mul
          (TorusCharacterCalc.proof d _).1.1.continuous))).aestronglyMeasurable)
      _ (Filter.Eventually.of_forall (hbound j))
  have hsum : Summable (fun j => ∫ y, ‖F j y‖ ∂torus d) := by
    apply Summable.of_nonneg_of_le (fun j => integral_nonneg fun _ => norm_nonneg _)
      (fun j => ?_) (hs.mul_left B)
    simpa only [integral_const, probReal_univ, one_smul] using integral_mono_of_nonneg (μ := torus d) (Filter.Eventually.of_forall fun y => norm_nonneg (F j y))
      (integrable_const (B * ‖cellCoeff g j‖)) (Filter.Eventually.of_forall (hbound j))
  have hpoint y := (TorusFourierInversion.proof d g hg y).mul_left
    (cellCharacter (-k) y * f y)
  have hpoint' y : HasSum (fun j => F j y) (cellCharacter (-k) y * (f y * g y)) := by
    rw [← mul_assoc]
    exact (hpoint y).congr_fun fun j => by simp only [F]; ring
  have hterm j : (∫ y, F j y ∂torus d) = cellCoeff f (k - j) * cellCoeff g j := by
    rw [cellCoeff, average, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with y
    have hc : cellCharacter (-(k - j)) y = cellCharacter (-k) y * cellCharacter j y := by
      rw [show -(k - j) = -k + j by abel, cellCharacter, UnitAddTorus.mFourier_add]
      rfl
    rw [hc]
    simp only [F]
    ring
  have h := hasSum_integral_of_summable_integral_norm hi hsum
  rw [show (∫ y, ∑' j, F j y ∂torus d) = cellCoeff (fun y => f y * g y) k by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => (hpoint' y).tsum_eq] at h
  exact h.congr_fun fun j => (hterm j).symm


private theorem coeffSmooth (A : Coeff d m) (hA : SmoothCoefficients A)
    (a b : Fin d × Fin m) :
    TorusSmooth (fun y => (A y a.1 b.1 a.2 b.2 : ℂ)) :=
  ⟨Complex.ofRealCLM.contDiff.comp (hA.2 _ _ _ _),
    fun y z => by dsimp only; rw [hA.1 y z]⟩

private theorem sliceSmooth {e : Point d → Vec (Fin d × Fin m)} (he : TorusSmooth e)
    (b : Fin d × Fin m) : TorusSmooth (fun y => (e y b : ℂ)) :=
  ⟨Complex.ofRealCLM.contDiff.comp ((contDiff_piLp_apply (p := 2) (i := b)).comp he.1),
    fun y z => by dsimp only; rw [he.2 y z]⟩

/-- The Fourier product identity, with summation in the input mode. -/
public theorem phaseProductCoeff (A : Coeff d m) (hA : SmoothCoefficients A)
    (e : Point d → Vec (Fin d × Fin m)) (he : TorusSmooth e) (k : PhaseMode d)
    (a : Fin d × Fin m) :
    HasSum (fun j => phaseKernel A (k - j) (phaseSlice e j) a)
      (phaseSlice (actOnGradient A e) k a) := by
  classical
  let f (b : Fin d × Fin m) (y : Point d) := (A y a.1 b.1 a.2 b.2 : ℂ)
  let g (b : Fin d × Fin m) (y : Point d) := (e y b : ℂ)
  have hf b : TorusSmooth (f b) := coeffSmooth A hA a b
  have hg b : TorusSmooth (g b) := sliceSmooth he b
  have h := hasSum_sum (s := Finset.univ) (fun b _ => scalarProductCoeff (hf b) (hg b) k)
  have heq : (∑ b, cellCoeff (fun y => f b y * g b y) k) =
      phaseSlice (actOnGradient A e) k a := by
    change _ = cellCoeff (fun y => (actOnGradient A e y a : ℂ)) k
    simp only [cellCoeff, average]
    rw [← integral_finsetSum]
    · apply integral_congr_ae
      filter_upwards with y
      rw [← Finset.mul_sum]
      congr 1
      simp [f, g, actOnGradient, vec, Fintype.sum_prod_type]
    · intro b _
      have hsm : TorusSmooth (fun y => cellCharacter (-k) y * (f b y * g b y)) :=
        ⟨(TorusCharacterCalc.proof d _).1.1.mul ((hf b).1.mul (hg b).1),
          fun y z => by dsimp only; rw [(TorusCharacterCalc.proof d _).1.2 y z, (hf b).2 y z, (hg b).2 y z]⟩
      exact ((TorusSmoothData.proof d _ hsm).1 []).2
  rw [heq] at h
  exact h.congr_fun fun j => by rfl

public theorem PhaseKernelAction.proof : PhaseKernelAction.Stmt := by
  intro d m A eps s hA heps L hL e he x hx k
  ext a
  let eval := (PiLp.proj 2 (fun _ : Fin d × Fin m => ℂ) a).comp
    ((lp.evalCLM ℂ (fun _ : PhaseMode d => PhaseGrad d m) 2 k).comp L)
  have h := eval.hasSum (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x)
  have hw (j : PhaseMode d) : phaseWeight eps s j ≠ 0 :=
    (zpow_pos (by positivity : 0 < 1 + eps * ‖lattice j‖) s).ne'
  have h' := (phaseProductCoeff A hA e he k a).mul_left (phaseWeight eps s k : ℂ)
  change eval x = (phaseWeight eps s k : ℂ) * phaseSlice (actOnGradient A e) k a
  apply h.unique
  apply h'.congr_fun
  intro j
  symm
  change ((phaseWeight eps s k : ℂ) * phaseKernel A (k - j) (phaseSlice e j) a) =
    L (lp.single 2 j (x j)) k a
  rw [hL, hx j]
  rw [ContinuousLinearMap.map_smul_of_tower, smul_smul]
  rw [div_mul_cancel₀ _ (hw j)]
  rfl

end BoundaryLayers
