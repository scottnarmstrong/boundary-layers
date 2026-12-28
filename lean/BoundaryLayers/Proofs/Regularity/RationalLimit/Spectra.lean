/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Phase.Dictionary
public import BoundaryLayers.Proofs.Data.AmbientComparisonEquationAndForcingBounds.Calculus
import all BoundaryLayers.Proofs.Phase.QualitativeRealDepthSpectra.DepthSpectra
import all BoundaryLayers.Proofs.Phase.MovingCalculusAndModalGreen.MovingCalculus
import all BoundaryLayers.Proofs.Regularity.BallExact.Modes
import all BoundaryLayers.Proofs.Regularity.BallLimit.Modal
import BoundaryLayers.Proofs.Phase.WeightedSpectraAndLattice.SpectrumParseval

/-! Square-integrable moving spectra at rational normals. -/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

noncomputable section

namespace BoundaryLayers.RationalLimit

open DataComparisonAux

variable {d m : ℕ}

public theorem moving_spectrum_mem {ι : Type} [Fintype ι] {f : Point d × ℝ → Vec ι}
    (hf : CylinderSmooth f) (hL : MemLp f 2 (cylinderMeasure d))
    (n : Point d) (hc : ∀ k, ContinuousOn (fun t => phaseMoving n f t k) (Ioi 0)) :
    ∃ F : ℝ → PhaseSeq d (PhaseVec ι), MemLp F 2 (volume.restrict (Ioi 0)) ∧
      ∀ t > 0, ∀ k, F t k = phaseMoving n f t k := by
  classical
  have hex (t : Ioi (0 : ℝ)) : ∃ x : PhaseSeq d (PhaseVec ι),
      (∀ k, x k = phaseMoving n f t k) ∧
      ‖x‖ = normLp 2 (torus d) (fun y => f (y + (t : ℝ) • n, t)) := by
    let g := fun y => f (y + (t : ℝ) • n, t)
    have hg : TorusSmooth g := movingSmooth hf n t.property.le
    obtain ⟨_, hn, hs⟩ := PhaseSpectrumParseval.proof g hg
    obtain ⟨x, hx, hN⟩ := hs 1 0 one_pos
    refine ⟨x, fun k => ?_, (hN rfl).trans hn⟩
    simpa only [PhaseRep, phaseMoving, g, phaseWeight, zpow_zero, one_smul] using hx k
  choose X hX using hex
  let F := fun t : ℝ => if h : 0 < t then X ⟨t, h⟩ else 0
  have hrep (t : ℝ) (ht : 0 < t) (k : PhaseMode d) : F t k = phaseMoving n f t k := by
    simpa only [F, dite_eq_left ht] using (hX ⟨t, ht⟩).1 k
  have hmeas (k : PhaseMode d) : StronglyMeasurable (fun t => F t k) := by
    apply Measurable.stronglyMeasurable
    have he : (Ioi (0 : ℝ)).piecewise (fun t => phaseMoving n f t k) (fun _ => 0) =
        fun t => F t k := by
      funext t
      by_cases ht : 0 < t
      · simpa only [Set.piecewise, show t ∈ Ioi (0 : ℝ) from ht, ite_true] using (hrep t ht k).symm
      · simp [F, ht]
    rw [← he]
    exact (hc k).measurable_piecewise continuous_const.continuousOn measurableSet_Ioi
  have hFm : StronglyMeasurable F := by
    apply stronglyMeasurable_of_tendsto (atTop : Filter (Finset (PhaseMode d)))
      (f := fun S t => ∑ k ∈ S, lp.single 2 k (F t k))
    · intro S
      exact Finset.stronglyMeasurable_fun_sum S (fun k _ =>
        (lp.isometry_single (p := 2) (E := fun _ : PhaseMode d =>
            PhaseVec ι) k).continuous.comp_stronglyMeasurable (hmeas k))
    · exact tendsto_pi_nhds.mpr fun t => lp.hasSum_single (by norm_num) (F t)
  refine ⟨F, (memLp_two_iff_integrable_sq_norm hFm.aestronglyMeasurable).2 ?_, hrep⟩
  have hi := ((memLp_two_iff_integrable_sq_norm hL.aestronglyMeasurable).1 hL).integral_prod_right
  refine hi.congr ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
  have hn : ‖F t‖ = normLp 2 (torus d) (fun y => f (y + t • n, t)) := by
    change 0 < t at ht
    simpa only [F, dite_eq_left ht] using (hX ⟨t, ht⟩).2
  have hg := movingSmooth hf n ht.le
  have hs := TailAux.sliceSmooth hf.smooth hf.periodic ht.le
  rw [hn, TailAux.normLpTwoSq (PhaseSpectrumParseval.proof _ hg).1]
  exact (averageTranslate (hs.1.continuous.norm.pow 2)
    (fun y z => congrArg (fun u => ‖u‖ ^ 2) (hs.2 y z)) (t • n)).symm

/-- A parallel mode has no normal flux, including when its normal frequency is nonzero. -/
public theorem free_conormal {A : Coeff d m} {n : Point d} {v : LiftFunction d m}
    (hA : SmoothCoefficients A) (hv : LiftClass n v) (he : LiftEquation A n v)
    {j : PhaseMode d} (hj : project n (phaseFreq j) = 0) :
    ∀ t ≥ 0, phaseContract n (phaseQ A n v t j) = 0 := by
  let N := fun t => phaseContractCLM n (phaseQ A n v t j)
  let H := fun t => (inner ℂ (N t) (N t)).re
  have hNlp : MemLp N 2 (volume.restrict (Ioi (0 : ℝ))) :=
    (phaseContractCLM n).comp_memLp' (phaseQ_memLp hA n hv j)
  obtain ⟨O, ho, hO, hQ⟩ := qSmooth hA n hv j
  have hNs : ContDiffOn ℝ ((⊤ : ℕ∞) : ℕ∞ω) N O :=
    (phaseContractCLM n).restrictScalars ℝ |>.contDiff.comp_contDiffOn hQ
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt N ((Complex.I * (phaseA n j : ℂ)) • N t) t := by
    have hdQ := (hQ.contDiffAt (ho.mem_nhds (hO ht.le))).differentiableAt (by simp)
    have hh := ((phaseContractCLM n).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hdQ.hasDerivAt
    refine hh.congr_deriv ?_
    change phaseContractCLM n (deriv (fun s => phaseQ A n v s j) t) = _
    rw [phaseContractCLM_apply, ← movingDivergence hA n hv he j ht,
      BallExact.contract_frequency, hj]
    have hzero (q : PhaseGrad d m) : phaseContract 0 q = 0 := by
      apply PiLp.ext
      intro i
      simp [phaseContract]
    rw [hzero, zero_add, smul_smul, ← phaseContractCLM_apply]
  have hD (t : ℝ) (ht : 0 < t) : HasDerivAt H 0 t := by
    refine (BallLimit.hasDerivAt_re_inner (hd t ht) (hd t ht)).congr_deriv ?_
    have hc := BallLimit.phase_cancel (phaseA n j) (N t) (N t)
    exact hc
  have hconst (t : ℝ) (ht : 0 < t) : H t = H 1 :=
    isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi _).isPreconnected
      (fun t ht => (hD t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hD t ht).deriv) ht (by norm_num)
  have heq (t : ℝ) : H t = ‖N t‖ ^ 2 := by
    simp [H, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  have hint : IntegrableOn H (Ioi 0) := by
    rw [funext heq]
    exact hNlp.integrable_norm_pow (p := 2) (by decide)
  have hlim := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
    (fun t ht => hD t ht) (integrable_zero _ _ _) hint
  have hlim' : Tendsto H atTop (𝓝 (H 1)) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht => (hconst t ht).symm)
  have h0 := tendsto_nhds_unique hlim' hlim
  have hz (t : ℝ) (ht : 0 < t) : N t = 0 := by
    have hh := (hconst t ht).trans h0
    rwa [heq, sq_eq_zero_iff, norm_eq_zero] at hh
  have hclose : EqOn N (fun _ => 0) (Ici (0 : ℝ)) := by
    apply Set.EqOn.of_subset_closure (s := Ioi (0 : ℝ)) hz
      (hNs.continuousOn.mono hO) continuousOn_const Ioi_subset_Ici_self
    rw [closure_Ioi]
  intro t ht
  simpa [N, phaseContractCLM_apply] using hclose ht

end BoundaryLayers.RationalLimit
