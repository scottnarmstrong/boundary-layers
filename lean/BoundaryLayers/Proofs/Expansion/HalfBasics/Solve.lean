/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Expansion.HalfSpace
public import BoundaryLayers.Proofs.Expansion.HalfBasics.Transport
import BoundaryLayers.Proofs.Lift.ForcedProfiles.Assembly

/-! Existence for every normal. Expansion paper, (IV), from the forced lift in the boundary phase. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem momentNorm_zero_eq (r : ℕ) (F : Fin d → LiftFunction d m) :
    momentNorm 0 r F =
      ∑ i, ∑ j : Fin (r + 1), normLp 2 (cylinderMeasure d) (iteratedFDeriv ℝ j.val (F i)) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_eq_sum_range fun j => normLp 2 (cylinderMeasure d) (iteratedFDeriv ℝ j (F i))]
  simp only [pow_zero, one_smul]

private theorem smoothNear_neg {f : LiftFunction d m} (hf : SmoothNear (cylinder d) f) :
    SmoothNear (cylinder d) (-f) := by
  obtain ⟨U, hU, hsub, hf⟩ := hf
  exact ⟨U, hU, hsub, hf.neg⟩

public theorem Expansion.HalfSolve.proof : Expansion.HalfSolve.Stmt := by
  intro d m ell hd hell r
  refine ⟨r, fun M₀ hM₀ => ?_⟩
  obtain ⟨C, hC, hsolve⟩ := LiftForcedSolve.proof d r hd m ell M₀ hell hM₀
  refine ⟨2 ^ r * C * 2 ^ r, by positivity, fun A hEll hA hAM ν hν h G hh hG => ?_⟩
  have hν1 : ‖ν‖ ≤ 1 := hν.le
  have hν2 : ‖-ν‖ ≤ 1 := by rw [norm_neg]; exact hν1
  have hGs i : SmoothNear (cylinder d) (G i) := (hG i).1
  have hGp i : ∀ t > 0, Periodic fun y => G i (y, t) := fun t ht => (hG i).2.1 t ht.le
  have hGsh i : SmoothNear (cylinder d) (G i ∘ HalfSpace.shear ν) :=
    HalfSpace.smoothNear_comp_shear ν (hGs i)
  set Gθ : Fin d → LiftFunction d m := fun i => -(G i ∘ HalfSpace.shear ν) with hGθ
  have hGθd : LiftFluxData Gθ := by
    intro i
    refine ⟨smoothNear_neg (hGsh i), fun t ht θ k => ?_, fun j => ?_⟩
    · exact congrArg Neg.neg (HalfSpace.periodic_comp_shear ν ((hG i).2.1 t ht) θ k)
    · have h1 : MemLp (fun z : Point d × ℝ => z.2 ^ 0 • iteratedFDeriv ℝ j (G i) z) 2
          (cylinderMeasure d) := by simpa only [pow_zero, one_smul] using (hG i).2.2 j
      have h2 := HalfSpace.memLp_weighted_comp_shear ν hν1 (hGs i) (hGp i) 0 j h1
      simp only [pow_zero, one_smul] at h2
      simp only [hGθ, iteratedFDeriv_neg]
      exact h2.neg
  obtain ⟨v, ⟨_, hv, hveq, hvtr⟩, hbound⟩ :=
    hsolve A hEll hA hAM .dirichlet ν hν (fun hc => by cases hc) h Gθ hh (fun hc => by cases hc) hGθd
  set W : LiftFunction d m := v ∘ HalfSpace.shear (-ν) with hWdef
  have hD i : phaseD ν i W = liftDeriv ν i v ∘ HalfSpace.shear (-ν) :=
    HalfSpace.phaseD_comp_shear_neg ν i v
  have hDs i : SmoothNear (cylinder d) (liftDeriv ν i v) := by
    obtain ⟨U, hU, hsub, hs⟩ := hv.1
    exact ⟨U, hU, hsub, (hs.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const⟩
  have hDp i : ∀ t > 0, Periodic fun y => liftDeriv ν i v (y, t) := by
    intro t ht y k
    have he : (fun z => v (z + (lattice k, 0))) =ᶠ[𝓝 (y, t)] v := by
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
        (show (y, t) ∈ {z : Point d × ℝ | 0 < z.2} from ht)] with z hz
      have h := hv.2.1 z.2 (le_of_lt hz) z.1 k
      simpa [Prod.add_def] using h
    have h := he.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp_add_right] at h
    unfold liftDeriv
    simpa [Prod.add_def] using congrArg (fun L => L (project ν (basis i), -ν i)) h
  have hmem i j : MemLp (iteratedFDeriv ℝ j (phaseD ν i W)) 2 (cylinderMeasure d) := by
    have h1 : MemLp (fun z : Point d × ℝ => z.2 ^ 0 • iteratedFDeriv ℝ j (liftDeriv ν i v) z) 2
        (cylinderMeasure d) := by simpa only [pow_zero, one_smul] using hv.2.2 i j
    have h2 := HalfSpace.memLp_weighted_comp_shear (-ν) hν2 (hDs i) (hDp i) 0 j h1
    simp only [pow_zero, one_smul] at h2
    rw [hD]
    exact h2
  have hsol : HalfSolution A ν h G W := by
    refine ⟨HalfSpace.smoothNear_comp_shear (-ν) hv.1,
      fun t ht => HalfSpace.periodic_comp_shear (-ν) (hv.2.1 t ht), fun i => ?_, fun y t ht => ?_,
      fun y => ?_⟩
    · refine memLp_iff.mpr ?_
      have h1 := memLp_iff.mp (hmem i 0)
      have hm : AEStronglyMeasurable (phaseD ν i W) (cylinderMeasure d) := by
        rw [hD]
        have h2 : MemLp (liftDeriv ν i v) 2 (cylinderMeasure d) := by
          have h3 := (hv.2.2 i 0)
          refine memLp_iff.mpr ?_
          have hmD : AEStronglyMeasurable (liftDeriv ν i v) (cylinderMeasure d) := by
            obtain ⟨U, hU, hsub, hs⟩ := hDs i
            have hc : ContinuousOn (liftDeriv ν i v) (cylinder d) := (hs.continuousOn).mono hsub
            have h4 := hc.aestronglyMeasurable (μ := cylinderMeasure d)
              (isClosed_le continuous_const continuous_snd).measurableSet
            rwa [Measure.restrict_eq_self_of_ae_mem] at h4
            exact (Measure.quasiMeasurePreserving_snd (μ := torus d)
              (ν := volume.restrict (Ioi (0 : ℝ)))).ae
              ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) => ht.le)
          rw [eLpNorm_congr_norm_ae hmD h3.aestronglyMeasurable
            (ae_of_all _ fun z => norm_iteratedFDeriv_zero.symm)]
          exact memLp_iff.mp h3
        exact (HalfSpace.memLp_comp_shear (-ν) h2 (hDp i)).aestronglyMeasurable
      rw [eLpNorm_congr_norm_ae hm (hmem i 0).aestronglyMeasurable
        (ae_of_all _ fun z => norm_iteratedFDeriv_zero.symm)]
      exact h1
    · have hvW : W ∘ HalfSpace.shear ν = v := HalfSpace.comp_neg_shear ν v
      have he i : (fun z => liftFlux A ν v i z - Gθ i z) =
          (fun z => act (A z.1) (fun j => phaseD ν j W z) i + G i z) ∘ HalfSpace.shear ν := by
        rw [← hvW, HalfSpace.liftFlux_comp_shear]
        funext z
        simp [hGθ]
      have h1 := hveq ((HalfSpace.shear (-ν) (y, t)).1) t ht
      have h2 : HalfSpace.shear ν ((HalfSpace.shear (-ν) (y, t)).1, t) = (y, t) :=
        HalfSpace.shear_shear_neg ν (y, t)
      simp only [he, HalfSpace.liftDeriv_comp_shear] at h1
      rw [h2] at h1
      exact h1
    · have h1 : HalfSpace.shear (-ν) (y, 0) = (y, 0) := by
        simp [HalfSpace.shear_apply]
      change v (HalfSpace.shear (-ν) (y, 0)) = h y
      rw [h1]
      exact hvtr y
  refine ⟨W, hsol, hmem, fun B hB => ?_⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB [] (Nat.zero_le _) 0)
  have h1 : momentNorm 0 r (fun i => phaseD ν i W) ≤ 2 ^ r * liftGradJet ν v r := by
    have h2 := HalfSpace.momentNorm_comp_shear_le (-ν) hν2 (F := fun i => liftDeriv ν i v)
      hDs hDp 0 r
    rw [momentNorm_zero_eq r (fun i => liftDeriv ν i v)] at h2
    simp only [hD]
    exact h2
  have h3 : momentNorm 0 r Gθ ≤ 2 ^ r * momentNorm 0 r G := by
    refine le_trans (le_of_eq ?_) (HalfSpace.momentNorm_comp_shear_le ν hν1 hGs hGp 0 r)
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [hGθ, iteratedFDeriv_neg, pow_zero, one_smul, Pi.neg_apply]
    unfold normLp lpNorm
    simp only [← Pi.neg_def]
    rw [eLpNorm_neg]
  have h4 := hbound B hB
  rw [← momentNorm_zero_eq r Gθ] at h4
  have h5 : 0 ≤ momentNorm 0 r G :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have h6 : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ one_le_two
  calc momentNorm 0 r (fun i => phaseD ν i W)
      ≤ 2 ^ r * (C * (B + 2 ^ r * momentNorm 0 r G)) := by
        refine h1.trans (mul_le_mul_of_nonneg_left (h4.trans ?_) (by positivity))
        gcongr
    _ ≤ 2 ^ r * (C * (2 ^ r * B + 2 ^ r * momentNorm 0 r G)) := by
        gcongr
        exact le_mul_of_one_le_left hB0 h6
    _ = 2 ^ r * C * 2 ^ r * (B + momentNorm 0 r G) := by ring

end BoundaryLayers
