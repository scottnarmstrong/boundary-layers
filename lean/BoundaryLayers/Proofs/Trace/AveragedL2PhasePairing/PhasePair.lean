/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Trace.Data
import BoundaryLayers.Proofs.Data.FormulaBoundsAndExistence.InputSizes
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Averaged phase pairing and the corrected Neumann mean.
The pairing uses the phase kernels and the Cauchy–Schwarz inequality. -/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Matrix

noncomputable section

namespace BoundaryLayers

private theorem lp2 {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : MemLp f (exponent 2) μ) :
    normLp 2 μ f = Real.sqrt (∫ t, f t ^ 2 ∂μ) := by
  have htwo : exponent 2 = 2 := by norm_num [exponent]
  rw [normLp, htwo, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp)
    (htwo ▸ hf).aestronglyMeasurable, Real.sqrt_eq_rpow]
  norm_num [Real.norm_eq_abs]

private theorem dom_lp {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f c : X → ℝ} {B : ℝ} (hc : LpBound 2 μ c B) (hf : AEStronglyMeasurable f μ)
    (hfc : ∀ᵐ θ ∂μ, ‖f θ‖ ≤ c θ) : LpBound 2 μ f B := by
  refine ⟨hc.1.mono' hf hfc, ?_⟩
  have hnorm := hfc.mono fun θ h => h.trans (le_abs_self _)
  exact (ENNReal.toReal_mono hc.1.eLpNorm_ne_top (eLpNorm_mono_ae hf hnorm)).trans hc.2

private theorem scale_lp {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} {B a : ℝ} (hf : LpBound 2 μ f B) (ha : 0 ≤ a) :
    LpBound 2 μ (fun x => a * f x) (a * B) := by
  refine ⟨hf.1.const_mul _, ?_⟩
  change lpNorm (a • f) (exponent 2) μ ≤ a * B
  rw [lpNorm_const_smul]
  change ‖a‖ * lpNorm f (exponent 2) μ ≤ a * B
  rw [Real.norm_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left hf.2 ha

private theorem pair_lp {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} {a b : ℝ} (hf : LpBound 2 μ f a) (hg : LpBound 2 μ g b) :
    Integrable (fun x => f x * g x) μ ∧ |∫ x, f x * g x ∂μ| ≤ a * b := by
  have hf' : MemLp f 2 μ := by simpa [exponent] using hf.1
  have hg' : MemLp g 2 μ := by simpa [exponent] using hg.1
  have hi : Integrable (fun x => f x * g x) μ := hf'.integrable_mul hg'
  refine ⟨hi, ?_⟩
  have h' := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := f) (g := g)
    Real.HolderConjugate.two_two (by simpa using hf') (by simpa using hg')
  have hcs : (∫ x, ‖f x‖ * ‖g x‖ ∂μ) ≤ normLp 2 μ f * normLp 2 μ g := by
    rw [lp2 hf.1, lp2 hg.1]
    simpa [Real.sqrt_eq_rpow, Real.norm_eq_abs, Real.rpow_natCast] using h'
  calc
    |∫ x, f x * g x ∂μ| ≤ ∫ x, ‖f x * g x‖ ∂μ := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := μ) (fun x => f x * g x))
    _ = ∫ x, ‖f x‖ * ‖g x‖ ∂μ := by simp only [norm_mul]
    _ ≤ _ := hcs
    _ ≤ a * b := mul_le_mul hf.2 hg.2 lpNorm_nonneg (lpNorm_nonneg.trans hf.2)

/-- Phase pairing by Cauchy–Schwarz, NOTE §2 and SZ17 L279–299. -/
public theorem TracePhasePair.proof : TracePhasePair.Stmt := by
  intro d Ω hd ι ι' _ _
  obtain ⟨L, hL, hslow⟩ := DataFormula.slow_difference Ω hd ι
  let C : ℝ := 1 + (Fintype.card ι' : ℝ) * Fintype.card ι * (1 + L)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro g K u B hg hB hu hk hkd
  let μ := torus d
  let c := c1Size Ω g
  let R := rmsC1 Ω g
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hsize := DataInputSizes.proof Ω hd g hg
  have hc : LpBound 2 μ c R := by
    have hmem : MemLp c 2 μ := (memLp_two_iff_integrable_sq
      hsize.2.2.1.aestronglyMeasurable).2 hsize.2.2.2.2.2.1
    have hc' : MemLp c (exponent 2) μ := by simpa [exponent] using hmem
    exact ⟨hc', (lp2 hc').le⟩
  have hcell : MeasurableSet (cell d) := by
    have heq : cell d = ⋂ i : Fin d, (fun θ : Point d => θ i) ⁻¹' Ico 0 1 := by
      ext θ
      simp [cell]
    rw [heq]
    exact MeasurableSet.iInter fun i => (PiLp.continuous_apply 2 _ i).measurable measurableSet_Ico
  have hae : ∀ᵐ θ ∂μ, θ ∈ cell d := ae_restrict_mem hcell
  have hgc (x : Point d) (j : ι) : Continuous (fun θ => g (x, θ) j) :=
    (PiLp.continuous_apply 2 _ j).comp (hg.1.continuous.comp (continuous_const.prodMk continuous_id))
  have hslice (x : Point d) (hx : x ∈ boundary Ω) (j : ι) :
      LpBound 2 μ (fun θ => g (x, θ) j) R := by
    apply dom_lp hc (hgc x j).aestronglyMeasurable
    filter_upwards [hae] with θ hθ
    exact (PiLp.norm_apply_le (g (x, θ)) j).trans (DataFormula.slice_sizes Ω hd g hg hθ hx).1
  have hdiff (x y : Point d) (hx : x ∈ boundary Ω) (hy : y ∈ boundary Ω) (j : ι) :
      LpBound 2 μ (fun θ => g (x, θ) j - g (y, θ) j) ((L * dist x y) * R) := by
    apply dom_lp (scale_lp hc (mul_nonneg hL dist_nonneg)) ((hgc x j).sub (hgc y j)).aestronglyMeasurable
    filter_upwards [hae] with θ hθ
    exact (PiLp.norm_apply_le (g (x, θ) - g (y, θ)) j).trans (hslow g hg θ hθ x hx y hy)
  have hterm (x : Point d) (hx : x ∈ boundary Ω) (hn : Diophantine (Ω.normal x)) (i : ι') (j : ι) :=
    pair_lp (hk x hx hn i j) (hslice x hx j)
  have hformula (x : Point d) (hx : x ∈ boundary Ω) (hn : Diophantine (Ω.normal x)) (i : ι') :
      u x i = ∑ j, ∫ θ, K x θ i j * g (x, θ) j ∂μ := by
    rw [hu x hx hn]
    unfold average
    rw [eval_integral_piLp (fun i => integrable_finsetSum _ (fun j _ => (hterm x hx hn i j).1)) i]
    exact integral_finsetSum _ (fun j _ => (hterm x hx hn i j).1)
  constructor
  · intro x hx hn
    have hcoord (i : ι') : |u x i| ≤ (Fintype.card ι : ℝ) * (B * R) := by
      rw [hformula x hx hn i]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (by
        simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
          (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (hterm x hx hn i j).2))
    refine (DataFormula.vec_norm_le _ _ hcoord).trans ?_
    change (Fintype.card ι' : ℝ) * ((Fintype.card ι : ℝ) * (B * R)) ≤ C * B * R
    dsimp [C]
    nlinarith [mul_nonneg (mul_nonneg hB hR) (mul_nonneg hL (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ι')) (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))))]
  · intro x hx hnx y hy hny
    have hcoord (i : ι') : |(u x - u y) i| ≤ (Fintype.card ι : ℝ) * ((B * dist x y) * R + B * ((L * dist x y) * R)) := by
      change |u x i - u y i| ≤ _
      rw [hformula x hx hnx i, hformula y hy hny i, ← Finset.sum_sub_distrib]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      have ht (j : ι) := pair_lp (hkd x hx hnx y hy hny i j) (hslice x hx j)
      have ht' (j : ι) := pair_lp (hk y hy hny i j) (hdiff x y hx hy j)
      calc
        _ ≤ ∑ j : ι, ((B * dist x y) * R + B * ((L * dist x y) * R)) := by
          apply Finset.sum_le_sum
          intro j _
          have he : (∫ θ, K x θ i j * g (x, θ) j ∂μ) - (∫ θ, K y θ i j * g (y, θ) j ∂μ) =
              (∫ θ, (K x θ i j - K y θ i j) * g (x, θ) j ∂μ) +
                (∫ θ, K y θ i j * (g (x, θ) j - g (y, θ) j) ∂μ) := by
            rw [← integral_sub (hterm x hx hnx i j).1 (hterm y hy hny i j).1,
                ← integral_add (ht j).1 (ht' j).1]
            apply integral_congr_ae
            exact Eventually.of_forall fun θ => by ring
          rw [he]
          exact (abs_add_le _ _).trans (add_le_add (ht j).2 (ht' j).2)
        _ = _ := by simp [nsmul_eq_mul]; ring
    refine (DataFormula.vec_norm_le _ _ hcoord).trans ?_
    change (Fintype.card ι' : ℝ) * ((Fintype.card ι : ℝ) * ((B * dist x y) * R + B * ((L * dist x y) * R))) ≤ (C * B * R) * dist x y
    dsimp [C]
    nlinarith [mul_nonneg (mul_nonneg hB hR) (dist_nonneg (x := x) (y := y))]

variable {d m : ℕ}

private theorem average_coord {ι : Type} [Fintype ι] {f : Point d → Vec ι}
    (hf : Integrable f (torus d)) (i : ι) :
    average f i = average (fun θ => f θ i) := by
  exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℝ) i).integral_comp_comm hf).symm

private def neumannPhase {χstar : Corrector d m} (H : Tensor d m)
    (V : CylinderCorrector d m) (n : Point d) (g : Point d → Vec (NeumannIndex d m))
    (θ : Point d) : Vec (NeumannIndex d m) :=
  vec fun (j, k, α) => (neumannPrefactor H n j).mulVec
    (fun β => neumannMeanIntegrand χstar V n g k θ β) α

private theorem neumann_phase_kernel (χstar : Corrector d m) (H : Tensor d m)
    (V : CylinderCorrector d m) (n : Point d) (g : Point d → Vec (NeumannIndex d m))
    (θ : Point d) (o : NeumannIndex d m) :
    neumannPhase (χstar := χstar) H V n g θ o =
      ∑ a, traceNeumannKernel χstar H V n θ o a * g θ a := by
  rcases o with ⟨j, k, α⟩
  simp only [neumannPhase, traceNeumannKernel, vec, Matrix.mulVec, dotProduct, neumannMeanIntegrand,
    WithLp.ofLp_toLp, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j' _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro α' _
  apply Finset.sum_congr rfl
  intro β _
  ring

private theorem neumann_phase_average (χstar : Corrector d m) (H : Tensor d m)
    (V : CylinderCorrector d m) (n : Point d) (g : Point d → Vec (NeumannIndex d m))
    (h : ∀ k, Integrable (neumannMeanIntegrand χstar V n g k) (torus d)) :
    Integrable (neumannPhase (χstar := χstar) H V n g) (torus d) ∧
    average (neumannPhase (χstar := χstar) H V n g) =
      vec fun (j, k, α) => (neumannPrefactor H n j).mulVec
        (fun β => average (neumannMeanIntegrand χstar V n g k) β) α := by
  have hi (j k : Fin d) (α β : Fin m) :
      Integrable (fun θ => neumannPrefactor H n j α β *
        neumannMeanIntegrand χstar V n g k θ β) (torus d) :=
    ((h k).eval_piLp β).const_mul _
  have hphase : Integrable (neumannPhase (χstar := χstar) H V n g) (torus d) := by
    apply Integrable.of_eval_piLp
    rintro ⟨j, k, α⟩
    change Integrable (fun θ => ∑ β, neumannPrefactor H n j α β *
      neumannMeanIntegrand χstar V n g k θ β) (torus d)
    exact integrable_finsetSum _ fun β _ => hi j k α β
  refine ⟨hphase, ?_⟩
  apply PiLp.ext
  rintro ⟨j, k, α⟩
  rw [average_coord hphase]
  simp only [neumannPhase, vec, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, average]
  rw [integral_finsetSum _ (fun β _ => hi j k α β)]
  apply Finset.sum_congr rfl
  intro β _
  rw [integral_const_mul]
  exact congrArg (neumannPrefactor H n j α β * ·) (average_coord (h k) β).symm

/-- Reassociate the corrected mean of SZ16 L2313–2331 and L2353–2367,
with the prefactor of NOTE §2 (compare SZ17 L1283–1291). -/
public theorem TraceNeumannKernelFormula.proof : TraceNeumannKernelFormula.Stmt := by
  intro d m χstar H V n g hg
  have hp := neumann_phase_average χstar H V n g hg
  have heq : (fun θ => vec fun o => ∑ a, traceNeumannKernel χstar H V n θ o a * g θ a) =
      neumannPhase (χstar := χstar) H V n g := by
    funext θ
    apply PiLp.ext
    intro o
    exact (neumann_phase_kernel χstar H V n g θ o).symm
  dsimp only
  rw [heq]
  exact hp

end BoundaryLayers
