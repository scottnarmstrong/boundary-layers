/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.LocalForm.Integral
public import BoundaryLayers.Proofs.Regularity.LocalForm.Bounds
public import BoundaryLayers.Proofs.Regularity.Series.Composition
public import BoundaryLayers.Proofs.Expansion.StageInterior.Basic
public import Mathlib.MeasureTheory.Function.L2Space

import all BoundaryLayers.Proofs.Regularity.LocalForm.Integral

/-! Bounds for the phase pairing in the local form. -/

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BoundaryLayers.LocalForm

variable {D d : ℕ} {I J : Type} [Fintype I] [Fintype J]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

private theorem chart_slice {U : Set (Point D)} {ψ : Point D → Point d}
    {g : BoundaryInput d J} (hψ : ContDiffOn ℝ ∞ ψ U) (hg : SmoothDatum g) :
    ContDiffOn ℝ ∞ (fun p : Point D × Point d => g (ψ p.1, p.2)) (U ×ˢ univ) :=
  hg.1.contDiffOn.comp ((hψ.comp contDiff_fst.contDiffOn fun _ h => h.1).prodMk
    contDiff_snd.contDiffOn) (mapsTo_univ _ _)

private theorem phase_compact (d : ℕ) :
    ∃ S : Set (Point d), IsCompact S ∧ ∀ᵐ t ∂torus d, t ∈ S := by
  refine ⟨Metric.closedBall 0 (d + 1 : ℝ), isCompact_closedBall _ _, ?_⟩
  have hm : MeasurableSet (cell d) := by
    simp only [cell, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage
      (PiLp.continuous_apply 2 _ i).measurable
  filter_upwards [ae_restrict_mem (μ := volume) hm] with t ht
  rw [Metric.mem_closedBall, dist_zero_right]
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    ∑ i, t i ^ 2 ≤ ∑ _ : Fin d, (1 : ℝ) := by
      exact Finset.sum_le_sum fun i _ => by
        have hi := ht i
        nlinarith [mul_nonneg hi.1 (sub_nonneg.mpr hi.2.le)]
    _ ≤ _ := by simp; nlinarith

private theorem l1_le_l2 {P : Type*} [MeasurableSpace P] {μ : Measure P}
    [IsProbabilityMeasure μ] {f : P → ℝ} (hf : MemLp f 2 μ) (hf0 : 0 ≤ᵐ[μ] f) :
    ∫ t, f t ∂μ ≤ √(∫ t, f t ^ 2 ∂μ) := by
  have h1 : MemLp (fun _ : P => (1 : ℝ)) 2 μ := memLp_const _
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ)
    (p := 2) (q := 2) (by norm_num [Real.holderConjugate_iff])
    hf0 (Filter.Eventually.of_forall fun _ => zero_le_one)
    (by simpa using hf) (by simpa using h1)
  simpa [Real.sqrt_eq_rpow] using h

/-- A localized phase pairing keeps the order of the slow derivative norm. -/
public theorem chart_mean_jet {U : Set (Point D)} {V : Set E} (_hU : IsOpen U) (hV : IsOpen V)
    {ψ : Point D → Point d} {g : BoundaryInput d J} (hψ : ContDiffOn ℝ ∞ ψ U)
    (hg : SmoothDatum g) {y : E → Point D} (hy : ContDiffOn ℝ ∞ y V) (hyU : MapsTo y V U)
    {M : E × Point d → Vec (I × J)} (hM : ContDiffOn ℝ ∞ M (V ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z => ∫ t, matrixContract (M (z, t)) (g (ψ (y z), t)) ∂torus d) V ∧
      ∀ j z, z ∈ V →
        iteratedFDeriv ℝ j (fun w => ∫ t, matrixContract (M (w, t)) (g (ψ (y w), t)) ∂torus d) z =
          ∫ t, iteratedFDeriv ℝ j (fun w => matrixContract (M (w, t)) (g (ψ (y w), t))) z ∂torus d := by
  have : IsProbabilityMeasure (torus d) := ⟨StageInterior.torus_univ⟩
  obtain ⟨S, hS, hμ⟩ := phase_compact d
  have hys : ContDiffOn ℝ ∞ (fun p : E × Point d => (y p.1, p.2)) (V ×ˢ univ) :=
    (hy.comp contDiff_fst.contDiffOn fun _ h => h.1).prodMk contDiff_snd.contDiffOn
  have hgs := (chart_slice hψ hg).comp hys (fun _ h => ⟨hyU h.1, mem_univ _⟩)
  exact smooth_average hV isOpen_univ hS (subset_univ _) hμ
    ((matrixContract.contDiff.comp_contDiffOn hM).clm_apply hgs)

private theorem scalar_phase_memLp {S : Set (Point d)} (hS : IsCompact S)
    (hμ : ∀ᵐ t ∂torus d, t ∈ S) {f : Point d → ℝ} (hf : ContinuousOn f S) :
    MemLp f 2 (torus d) := by
  have : IsProbabilityMeasure (torus d) := ⟨StageInterior.torus_univ⟩
  have hrestrict : (torus d).restrict S = torus d := Measure.restrict_eq_self_of_ae_mem hμ
  rw [← hrestrict]
  exact (memLp_two_iff_integrable_sq (hf.aestronglyMeasurable_of_isCompact hS hS.isClosed.measurableSet)).mpr
    ((hf.pow 2).integrableOn_compact hS)

private theorem chart_jet_continuous {U : Set (Point D)} (hU : IsOpen U) {ψ : Point D → Point d}
    {g : BoundaryInput d J} (hψ : ContDiffOn ℝ ∞ ψ U) (hg : SmoothDatum g) (j : ℕ) :
    ContinuousOn (fun z : Point D × Point d =>
      ‖iteratedFDeriv ℝ j (fun y => g (ψ y, z.2)) z.1‖) (U ×ˢ univ) :=
  (joint_partial_jet hU isOpen_univ (chart_slice hψ hg) j).norm

private theorem integral_phase_le_l2 {f : Point d → ℝ}
    (hf : ∀ (S : Set (Point d)), ContinuousOn f S) (h0 : ∀ t, 0 ≤ f t) :
    ∫ t, f t ∂torus d ≤ √(∫ t, f t ^ 2 ∂torus d) := by
  have : IsProbabilityMeasure (torus d) := ⟨StageInterior.torus_univ⟩
  obtain ⟨S, hS, hμ⟩ := phase_compact d
  exact l1_le_l2 (scalar_phase_memLp hS hμ (hf S)) (Filter.Eventually.of_forall h0)

private theorem continuous_slice {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {U : Set X} {V : Set Y} {f : X × Y → Z}
    (hf : ContinuousOn f (U ×ˢ V)) {x : X} (hx : x ∈ U) :
    ContinuousOn (fun t => f (x, t)) V := by
  let p : Y → X × Y := fun t => (x, t)
  have hp : Continuous p := continuous_const.prodMk continuous_id
  have hmap : MapsTo p V (U ×ˢ V) := fun _ ht => ⟨hx, ht⟩
  exact hf.comp hp.continuousOn hmap

private theorem chart_fixed_jet_continuous {U : Set (Point D)} (hU : IsOpen U)
    {ψ : Point D → Point d} {g : BoundaryInput d J} (hψ : ContDiffOn ℝ ∞ ψ U)
    (hg : SmoothDatum g) {x : Point D} (hx : x ∈ U) (i : ℕ) (S : Set (Point d)) :
    ContinuousOn (fun t => ‖iteratedFDeriv ℝ i (fun w => g (ψ w, t)) x‖) S := by
  let f : Point D × Point d → ℝ := fun p => ‖iteratedFDeriv ℝ i (fun w => g (ψ w, p.2)) p.1‖
  have hj : ContinuousOn f (U ×ˢ (univ : Set (Point d))) := chart_jet_continuous hU hψ hg i
  have hs : ContinuousOn (fun t => f (x, t)) univ := continuous_slice hj hx
  exact hs.mono (subset_univ S)

private theorem chart_integral_jet_bound {U : Set (Point D)} (hU : IsOpen U)
    {ψ : Point D → Point d} {g : BoundaryInput d J} (hψ : ContDiffOn ℝ ∞ ψ U)
    (hg : SmoothDatum g) {x : Point D} (hx : x ∈ U) (i : ℕ) :
    let f : Point d → ℝ := fun t => ‖iteratedFDeriv ℝ i (fun y => g (ψ y, t)) x‖
    (∫ t, f t ∂torus d) ≤ √(∫ t, f t ^ 2 ∂torus d) := by
  intro f
  have hf (S : Set (Point d)) : ContinuousOn f S :=
    chart_fixed_jet_continuous hU hψ hg hx i S
  have h0 (t : Point d) : 0 ≤ f t := norm_nonneg (iteratedFDeriv ℝ i (fun y => g (ψ y, t)) x)
  exact integral_phase_le_l2 hf h0

private theorem chart_jet_majorant {U : Set (Point D)} (hU : IsOpen U)
    {ψ : Point D → Point d} {g : BoundaryInput d J} (hψ : ContDiffOn ℝ ∞ ψ U)
    (hg : SmoothDatum g) {S : Set (Point D)} (hS : IsCompact S) (hSU : S ⊆ U) (j : ℕ) :
    BddAbove (range fun x : S =>
      ∑ i ∈ Finset.range (j + 1), √(∫ t, ‖iteratedFDeriv ℝ i (fun y => g (ψ y, t)) x.1‖ ^ 2 ∂torus d)) := by
  have : IsProbabilityMeasure (torus d) := ⟨StageInterior.torus_univ⟩
  obtain ⟨P, hP, hμ⟩ := phase_compact d
  have hB (i : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ S, ∀ t ∈ P,
      ‖iteratedFDeriv ℝ i (fun y => g (ψ y, t)) x‖ ≤ M := by
    obtain ⟨M, hM⟩ := (hS.prod hP).bddAbove_image
      ((chart_jet_continuous hU hψ hg i).mono (prod_mono hSU (subset_univ _)))
    exact ⟨max 0 M, le_max_left _ _, fun x hx t ht =>
      (hM (mem_image_of_mem _ (mk_mem_prod hx ht))).trans (le_max_right _ _)⟩
  choose M hM hB using hB
  refine ⟨∑ i ∈ Finset.range (j + 1), M i, ?_⟩
  rintro _ ⟨x, rfl⟩
  apply Finset.sum_le_sum
  intro i _
  rw [Real.sqrt_le_left (hM i)]
  have hcont := (chart_jet_continuous hU hψ hg i).comp
    (continuous_const.prodMk continuous_id).continuousOn
    (fun t (_ : t ∈ P) => ⟨hSU x.property, mem_univ t⟩)
  have hi := (scalar_phase_memLp hP hμ hcont).integrable_sq
  have he : (∫ _ : Point d, M i ^ 2 ∂torus d) = M i ^ 2 := by simp
  rw [← he]
  exact integral_mono_ae hi (integrable_const _) (hμ.mono fun t ht =>
    pow_le_pow_left₀ (norm_nonneg _) (hB i x x.property t ht) _)

public theorem chartNorm_nonneg {U S : Set (Point D)} (hU : IsOpen U)
    {ψ : Point D → Point d} {g : BoundaryInput d J} (hψ : ContDiffOn ℝ ∞ ψ U)
    (hg : SmoothDatum g) (hS : IsCompact S) (hSU : S ⊆ U) (j : ℕ) :
    0 ≤ chartNorm ψ S g j := by
  classical
  rcases S.eq_empty_or_nonempty with he | ⟨x, hx⟩
  · simp [chartNorm, he]
  · exact (Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)).trans
      (le_ciSup (chart_jet_majorant hU hψ hg hS hSU j) ⟨x, hx⟩)

omit [ProperSpace E] in
private theorem matrix_pair_jet {U : Set (Point D)} {V : Set E}
    (hU : IsOpen U) (hV : IsOpen V)
    {ψ : Point D → Point d} {g : BoundaryInput d J} (hψ : ContDiffOn ℝ ∞ ψ U)
    (hg : SmoothDatum g) {y : E → Point D} (hy : ContDiffOn ℝ ∞ y V) (hyU : MapsTo y V U)
    {M : E × Point d → Vec (I × J)} (hM : ContDiffOn ℝ ∞ M (V ×ˢ univ))
    {z : E} (hz : z ∈ V) {j : ℕ} {A B : ℝ} (hA : 0 ≤ A) (hB : 1 ≤ B)
    (hbM : ∀ i ≤ j, ∀ t, ‖iteratedFDeriv ℝ i (fun w => M (w, t)) z‖ ≤ A)
    (hby : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i y z‖ ≤ B ^ i) :
    ∀ t, ‖iteratedFDeriv ℝ j (fun w => matrixContract (M (w, t)) (g (ψ (y w), t))) z‖ ≤
      ((2 : ℝ) ^ j * A * j.factorial * B ^ j) *
        ∑ i ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ i (fun w => g (ψ w, t)) (y z)‖ := by
  let v (t : Point d) (w : Point D) := g (ψ w, t)
  let m (t : Point d) (w : E) := M (w, t)
  let q (t : Point d) := ∑ i ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ i (v t) (y z)‖
  let C := (2 : ℝ) ^ j * A * j.factorial * B ^ j
  have hv (t : Point d) : ContDiffOn ℝ ∞ (v t) U :=
    (chart_slice hψ hg).comp ((contDiff_id.prodMk contDiff_const).contDiffOn)
      (fun _ hx => ⟨hx, mem_univ t⟩)
  have hm (t : Point d) : ContDiffOn ℝ ∞ (m t) V :=
    hM.comp ((contDiff_id.prodMk contDiff_const).contDiffOn) (fun _ hx => ⟨hx, mem_univ t⟩)
  have hjet (t : Point d) (i : ℕ) (hi : i ≤ j) :
      ‖iteratedFDeriv ℝ i (v t ∘ y) z‖ ≤ i.factorial * q t * B ^ i := by
    apply Series.norm_iteratedFDeriv_comp_on hV hU (hv t) hy hyU hz
    · intro k hk
      have hk' : k ∈ Finset.range (j + 1) := Finset.mem_range.mpr (by omega)
      exact Finset.single_le_sum (f := fun k => ‖iteratedFDeriv ℝ k (v t) (y z)‖)
        (fun _ _ => norm_nonneg _) hk'
    · exact fun k hk hki => hby k hk (hki.trans hi)
  intro t
  change _ ≤ C * q t
  have hj : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
  have h := (matrixContract (I := I) (J := J)).norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
    (hm t) ((hv t).comp hy hyU) hV.uniqueDiffOn hz hj matrixContract_norm
  rw [iteratedFDerivWithin_of_isOpen j hV hz] at h
  refine h.trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * (A * (j.factorial * q t * B ^ j)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hii : i ≤ j := by simpa using hi
      rw [iteratedFDerivWithin_of_isOpen i hV hz, iteratedFDerivWithin_of_isOpen (j - i) hV hz, mul_assoc]
      gcongr
      · exact hbM i hii t
      · refine (hjet t (j - i) (Nat.sub_le _ _)).trans ?_
        have hfac : ((j - i).factorial : ℝ) ≤ j.factorial := by
          exact_mod_cast Nat.factorial_le (Nat.sub_le j i)
        have hqn : 0 ≤ q t := Finset.sum_nonneg fun _ _ => norm_nonneg _
        exact mul_le_mul (mul_le_mul_of_nonneg_right hfac hqn)
          (pow_le_pow_right₀ hB (Nat.sub_le j i)) (by positivity) (by positivity)
    _ = C * q t := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      dsimp [C]
      ring

/-- Uniform slow-jet bounds for the matrix factor and coordinate map give the required chart norm estimate. -/
public theorem chart_mean_bound {U S : Set (Point D)} {V : Set E}
    (hU : IsOpen U) (hV : IsOpen V) (hS : IsCompact S) (hSU : S ⊆ U)
    {ψ : Point D → Point d} {g : BoundaryInput d J} (hψ : ContDiffOn ℝ ∞ ψ U)
    (hg : SmoothDatum g) {y : E → Point D} (hy : ContDiffOn ℝ ∞ y V) (hyU : MapsTo y V U)
    {M : E × Point d → Vec (I × J)} (hM : ContDiffOn ℝ ∞ M (V ×ˢ univ))
    {z : E} (hz : z ∈ V) (hyS : y z ∈ S) {j : ℕ} {A B : ℝ} (hA : 0 ≤ A) (hB : 1 ≤ B)
    (hbM : ∀ i ≤ j, ∀ t, ‖iteratedFDeriv ℝ i (fun w => M (w, t)) z‖ ≤ A)
    (hby : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i y z‖ ≤ B ^ i) :
    ‖iteratedFDeriv ℝ j (fun w => ∫ t, matrixContract (M (w, t)) (g (ψ (y w), t)) ∂torus d) z‖ ≤
      ((2 : ℝ) ^ j * A * j.factorial * B ^ j) * chartNorm ψ S g j := by
  let v (t : Point d) (w : Point D) := g (ψ w, t)
  let q (t : Point d) := ∑ i ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ i (v t) (y z)‖
  let C := (2 : ℝ) ^ j * A * j.factorial * B ^ j
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hb := matrix_pair_jet hU hV hψ hg hy hyU hM hz hA hB hbM hby
  have : IsProbabilityMeasure (torus d) := ⟨StageInterior.torus_univ⟩
  obtain ⟨P, hP, hμ⟩ := phase_compact d
  have hqi (i : ℕ) : Integrable (fun t => ‖iteratedFDeriv ℝ i (v t) (y z)‖) (torus d) :=
    (scalar_phase_memLp hP hμ (chart_fixed_jet_continuous hU hψ hg (hyU hz) i P)).integrable
      (by norm_num)
  have hq : Integrable q (torus d) := integrable_finsetSum _ (fun i _ => hqi i)
  have hf : ContDiffOn ℝ ∞ (fun w : E × Point d =>
      matrixContract (M w) (g (ψ (y w.1), w.2))) (V ×ˢ univ) := by
    have hyprod : ContDiffOn ℝ ∞ (fun w : E × Point d => (y w.1, w.2)) (V ×ˢ univ) :=
      (hy.comp contDiff_fst.contDiffOn fun _ h => h.1).prodMk contDiff_snd.contDiffOn
    exact (matrixContract.contDiff.comp_contDiffOn hM).clm_apply
      ((chart_slice hψ hg).comp hyprod (fun _ h => ⟨hyU h.1, mem_univ _⟩))
  let p : Point d → E × Point d := fun t => (z, t)
  have hp : Continuous p := continuous_const.prodMk continuous_id
  have hmap : MapsTo p P (V ×ˢ (univ : Set (Point d))) := fun t _ => ⟨hz, mem_univ t⟩
  have hpt := (joint_partial_jet hV isOpen_univ hf j).norm.comp hp.continuousOn hmap
  have hpt' := (scalar_phase_memLp hP hμ hpt).integrable (by norm_num)
  rw [(chart_mean_jet hU hV hψ hg hy hyU hM).2 j z hz]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hpt' (hq.const_mul C) hb).trans ?_)
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have he : (∫ t, q t ∂torus d) =
      ∑ i ∈ Finset.range (j + 1), ∫ t, ‖iteratedFDeriv ℝ i (v t) (y z)‖ ∂torus d :=
    integral_finsetSum _ (fun i _ => hqi i)
  rw [he]
  exact (Finset.sum_le_sum fun i _ => chart_integral_jet_bound hU hψ hg (hyU hz) i).trans
    (le_ciSup (chart_jet_majorant hU hψ hg hS hSU j) ⟨y z, hyS⟩)

end BoundaryLayers.LocalForm
