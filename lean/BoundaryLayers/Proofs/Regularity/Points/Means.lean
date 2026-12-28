/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Main.Points
public import BoundaryLayers.Proofs.Regularity.LocalForm.Bounds
import all BoundaryLayers.Proofs.Regularity.LocalForm.ChartMean
import BoundaryLayers.Proofs.Regularity.KernelTools.Algebra
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Phase averages and smooth multiplication. -/

open Set Filter MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers.PointExpansion

variable {d D : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

local instance (d : ℕ) : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩

omit [NormedSpace ℝ W] in
public theorem phase_integrable {f : Point d → W} (hf : Continuous f) :
    Integrable f (torus d) := by
  obtain ⟨S, hS, ha⟩ := LocalForm.phase_compact d
  rw [← Measure.restrict_eq_self_of_ae_mem ha]
  exact hf.continuousOn.integrableOn_compact hS

omit [NormedSpace ℝ W] in
private theorem continuous_phase {K : Point d → Point d → W} {S : Set (Point d)}
    (hK : ContinuousOn (Function.uncurry K) (S ×ˢ univ)) {n : Point d} (hn : n ∈ S) :
    Continuous (K n) := by
  rw [← continuousOn_univ]
  exact hK.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ _ => ⟨hn, mem_univ _⟩)

public theorem continuousOn_average [CompleteSpace W] {K : Point d → Point d → W} {S : Set (Point d)}
    (hS : IsCompact S) (hK : ContinuousOn (Function.uncurry K) (S ×ˢ univ)) :
    ContinuousOn (fun n => average (K n)) S := by
  obtain ⟨P, hP, hPae⟩ := LocalForm.phase_compact d
  obtain ⟨M, hM⟩ := (hS.prod hP).bddAbove_image
    (hK.norm.mono (prod_mono_right (subset_univ P)))
  intro n hn
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => M)
  · filter_upwards [self_mem_nhdsWithin] with v hv
    exact (continuous_phase hK hv).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with v hv
    exact hPae.mono fun y hy => hM (mem_image_of_mem _ (mk_mem_prod hv hy))
  · exact integrable_const _
  · exact Eventually.of_forall fun y =>
      (hK.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hz => ⟨hz, mem_univ _⟩)) n hn

public theorem smooth_phase_average [CompleteSpace W] {F : Point D × Point d → W} {S : Set (Point D)}
    (hS : IsOpen S) (hF : ContDiffOn ℝ ∞ F (S ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun n => average fun y => F (n, y)) S := by
  obtain ⟨P, hP, hPae⟩ := LocalForm.phase_compact d
  exact (LocalForm.smooth_average hS isOpen_univ hP (subset_univ P) hPae hF).1

private theorem phase_deriv_bound {a : Point d × Point d → W}
    (ha : ContDiffOn ℝ ∞ a ({n | n ≠ 0} ×ˢ univ))
    (hp : ∀ x, Periodic fun y => a (x, y)) :
    ∃ c : ℕ → ℝ, ∀ j, ∀ z ∈ shell d ×ˢ univ, ‖iteratedFDeriv ℝ j a z‖ ≤ c j := by
  let box := (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)) ⁻¹' (univ.pi fun _ => Icc (0 : ℝ) 1)
  have hbox : IsCompact box := (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).isCompact_preimage.mpr
    (isCompact_univ_pi fun _ => isCompact_Icc)
  let T := Metric.closedBall (0 : Point d) 2 ∩ {x | (1 : ℝ) / 2 ≤ ‖x‖}
  have hT : IsCompact T := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hU : IsOpen ({n : Point d | n ≠ 0} ×ˢ (univ : Set (Point d))) :=
    isClosed_singleton.isOpen_compl.prod isOpen_univ
  have hsub : T ×ˢ box ⊆ {n : Point d | n ≠ 0} ×ˢ univ := by
    intro z hz
    refine ⟨fun h => ?_, mem_univ _⟩
    have hle : (1 : ℝ) / 2 ≤ ‖z.1‖ := hz.1.2
    rw [h, norm_zero] at hle
    linarith
  have hb (j : ℕ) : ∃ M : ℝ, ∀ z ∈ T ×ˢ box, ‖iteratedFDeriv ℝ j a z‖ ≤ M := by
    obtain ⟨M, hM⟩ := (hT.prod hbox).bddAbove_image
      ((ContinuousOn.continuousOn_iteratedFDeriv ha hU (by simp : (j : ℕ∞ω) ≤ ∞)).norm.mono hsub)
    exact ⟨M, fun z hz => hM (mem_image_of_mem _ hz)⟩
  choose c hc using hb
  refine ⟨c, fun j z hz => ?_⟩
  let k : Fin d → ℤ := fun i => ⌊z.2 i⌋
  let b : Point d := z.2 - lattice k
  have hb' : b ∈ box := by
    apply mem_univ_pi.mpr
    intro i
    change z.2 i - (⌊z.2 i⌋ : ℤ) ∈ Icc (0 : ℝ) 1
    exact ⟨by linarith [Int.floor_le (z.2 i)], by linarith [Int.lt_floor_add_one (z.2 i)]⟩
  have hTz : z.1 ∈ T := by
    refine ⟨?_, hz.1.1.le⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hz.1.2.le
  have heq : (fun w : Point d × Point d => a (w + (0, lattice k))) = a := by
    funext w
    obtain ⟨x, y⟩ := w
    simpa only [Prod.mk_add_mk, add_zero] using hp x y k
  have ht := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := a) j (0, lattice k) (z.1, b)
  rw [heq] at ht
  have hzb : (z.1, b) + (0, lattice k) = z := by simp [b]
  rw [hzb] at ht
  rw [← ht]
  exact hc j _ ⟨hTz, hb'⟩

public theorem absorb_datum {ι : Type} [Fintype ι] {C e K₀ B K} (he : IsFrame e)
    (hK : KernelSeries (D := D) (W := Vec (ι × ι)) C e K₀ B K)
    {g : BoundaryInput (D + 1) ι} (hg : SmoothDatum g) {X : Point (D + 1) → Point (D + 1)}
    (hX : ContDiffOn ℝ ∞ X {n | n ≠ 0}) :
    ∃ C' K₁ B₁, KernelSeries C' e K₁ B₁
      (fun n y => LocalForm.matrixContract (K n y) (g (X n, y))) := by
  let a := fun z : Point (D + 1) × Point (D + 1) =>
    (LocalForm.matrixContract (I := ι) (J := ι)).flip (g (X z.1, z.2))
  have hxs : ContDiffOn ℝ ∞ (fun z : Point (D + 1) × Point (D + 1) => (X z.1, z.2))
      ({n | n ≠ 0} ×ˢ univ) :=
    (hX.comp contDiff_fst.contDiffOn (fun _ hz => hz.1)).prodMk contDiff_snd.contDiffOn
  have ha : ContDiffOn ℝ ∞ a ({n | n ≠ 0} ×ˢ univ) :=
    (LocalForm.matrixContract (I := ι) (J := ι)).flip.contDiff.comp_contDiffOn (hg.1.comp_contDiffOn hxs)
  have hp (x) : Periodic fun y => a (x, y) := fun y k => by simp only [a, hg.2 (X x) y k]
  obtain ⟨c, hc⟩ := phase_deriv_bound ha hp
  obtain ⟨C', hAlg⟩ := RegKernelAlgebra.proof D C C c
  obtain ⟨_, hmul, _⟩ := hAlg (Vec (ι × ι)) (Vec ι) e he
  obtain ⟨K₁, B₁, h⟩ := hmul a K K₀ B
    (ha.mono fun z hz => ⟨fun h => by
      have hpos : (1 : ℝ) / 2 < ‖z.1‖ := hz.1.1
      rw [h, norm_zero] at hpos
      linarith, hz.2⟩) hc hp hK
  exact ⟨C', K₁, B₁, h⟩

end BoundaryLayers.PointExpansion
