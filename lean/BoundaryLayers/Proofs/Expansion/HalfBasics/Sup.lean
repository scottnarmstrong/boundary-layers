/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Expansion.HalfSpace
public import BoundaryLayers.Proofs.Expansion.HalfBasics.Transport
import BoundaryLayers.Proofs.Expansion.HalfBasics.Unique
import BoundaryLayers.Proofs.Expansion.HalfBasics.Solve
import BoundaryLayers.Proofs.Lift.ForcedProfiles.Assembly
import BoundaryLayers.Proofs.Lift.PhysicalDuality.Assembly

/-! The supremum and the first gradient of homogeneous solutions. Expansion paper, (4.7). -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

/-- A homogeneous half-space solution is a Dirichlet lift in the boundary phase. -/
private theorem dirichletLift_of_halfSolution {A : Coeff d m} {ell : ℝ} (hd : 2 ≤ d)
    (hEll : Elliptic ell A) (hA : SmoothCoefficients A) {ν : Point d} (hν : ‖ν‖ = 1)
    {h : Field d m} (hh : TorusSmooth h) {W : LiftFunction d m} (hW : HalfSolution A ν h 0 W) :
    DirichletLift A ν h (W ∘ HalfSpace.shear ν) := by
  obtain ⟨k, hk⟩ := Expansion.HalfSolve.proof (d := d) (m := m) ell hd hEll.1 0
  have hb : ∃ M ≥ 0, CoefficientBound k M A := by
    have h1 (p : Fin (k + 1) × Fin d × Fin d × Fin m × Fin m) : ∃ B : ℝ, ∀ y ∈ cell d,
        ‖iteratedFDeriv ℝ p.1.val (fun z => A z p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) y‖ ≤ B := by
      have hc : IsCompact (WithLp.toLp 2 '' (univ.pi fun _ : Fin d => Icc (0 : ℝ) 1)) :=
        (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)
      obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn
        ((hA.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2).continuous_iteratedFDeriv
          (m := p.1.val) (by exact_mod_cast le_top)).continuousOn
      refine ⟨B, fun y hy => hB y ⟨fun i => y i, fun i _ => Ico_subset_Icc_self (hy i), ?_⟩⟩
      exact WithLp.toLp_ofLp 2 y
    choose B hB using h1
    refine ⟨∑ p, |B p|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun r hr y hy i j α β => ?_⟩
    let p : Fin (k + 1) × Fin d × Fin d × Fin m × Fin m := (⟨r, Nat.lt_succ_of_le hr⟩, i, j, α, β)
    exact (hB p y hy).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun q _ => abs_nonneg (B q)) (Finset.mem_univ p)))
  obtain ⟨M, hM, hAM⟩ := hb
  obtain ⟨C, _, hsolve⟩ := hk M hM
  have h0 : LiftFluxData (0 : Fin d → LiftFunction d m) := by
    refine fun i => ⟨⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩,
      fun _ _ _ _ => rfl, fun r => ?_⟩
    change MemLp (iteratedFDeriv ℝ r (fun _ : Point d × ℝ => (0 : Value m))) 2 (cylinderMeasure d)
    rw [iteratedFDeriv_fun_zero]
    exact MemLp.zero' (α := Point d × ℝ) (ε := (Point d × ℝ) [×r]→L[ℝ] Value m)
      (p := 2) (μ := cylinderMeasure d)
  obtain ⟨W', hW', hmem, _⟩ := hsolve A hEll hA hAM ν hν h 0 hh h0
  have hG : ∀ i, SmoothNear (cylinder d) ((0 : Fin d → LiftFunction d m) i) := fun i => (h0 i).1
  have heq := Expansion.HalfUnique.proof ell A hd hEll hA ν hν h 0 W W' hG hW hW'
  obtain ⟨hs, hp, hD, he, htr⟩ := HalfSpace.lift_of_halfSolution hW
  refine ⟨⟨hs, hp, fun i r => ?_⟩, fun θ t ht => ?_, htr⟩
  · have hsW' : ∀ t > 0, Periodic fun y => phaseD ν i W' (y, t) := by
      intro t ht y k
      have h1 : (fun z => W' (z + (lattice k, 0))) =ᶠ[𝓝 (y, t)] W' := by
        filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
          (show (y, t) ∈ {z : Point d × ℝ | 0 < z.2} from ht)] with z hz
        have h := hW'.periodic z.2 (le_of_lt hz) z.1 k
        simpa [Prod.add_def] using h
      have h2 := h1.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_comp_add_right] at h2
      unfold phaseD
      simpa [Prod.add_def] using congrArg (fun L => L (basis i, -ν i)) h2
    have hsD : SmoothNear (cylinder d) (phaseD ν i W') := by
      obtain ⟨U, hU, hsub, hs⟩ := hW'.smooth
      exact ⟨U, hU, hsub, (hs.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const⟩
    have h1 : MemLp (fun z : Point d × ℝ => z.2 ^ 0 • iteratedFDeriv ℝ r (phaseD ν i W') z) 2
        (cylinderMeasure d) := by simpa only [pow_zero, one_smul] using hmem i r
    have h2 := HalfSpace.memLp_weighted_comp_shear ν hν.le hsD hsW' 0 r h1
    simp only [pow_zero, one_smul] at h2
    have h3 : EqOn (liftDeriv ν i (W ∘ HalfSpace.shear ν)) (phaseD ν i W' ∘ HalfSpace.shear ν)
        {z : Point d × ℝ | 0 < z.2} := by
      intro z hz
      rw [hD]
      have h4 : W =ᶠ[𝓝 (HalfSpace.shear ν z)] W' := by
        filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
          (show HalfSpace.shear ν z ∈ {z : Point d × ℝ | 0 < z.2} from hz)] with x hx
        exact heq (le_of_lt hx)
      change fderiv ℝ W (HalfSpace.shear ν z) (basis i, -ν i) =
        fderiv ℝ W' (HalfSpace.shear ν z) (basis i, -ν i)
      rw [h4.fderiv_eq]
    refine (memLp_congr_ae ?_).mpr h2
    have hpos : ∀ᵐ z ∂cylinderMeasure d, 0 < z.2 :=
      (Measure.quasiMeasurePreserving_snd (μ := torus d)
        (ν := volume.restrict (Ioi (0 : ℝ)))).ae (ae_restrict_mem measurableSet_Ioi)
    refine hpos.mono fun z hz => ?_
    exact ((h3.eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_snd).mem_nhds
      (show z ∈ {z : Point d × ℝ | 0 < z.2} from hz))).iteratedFDeriv ℝ r).eq_of_nhds
  · have h1 := he θ t ht
    have h2 i : (fun z => liftFlux A ν (W ∘ HalfSpace.shear ν) i z +
        ((0 : Fin d → LiftFunction d m) i ∘ HalfSpace.shear ν) z) =
        liftFlux A ν (W ∘ HalfSpace.shear ν) i := by
      funext z
      exact add_zero _
    simpa only [h2] using h1

public theorem Expansion.HalfSup.proof : Expansion.HalfSup.Stmt := by
  intro d m ell hd hell
  refine ⟨2 * d + 6, fun M₀ hM₀ => ?_⟩
  obtain ⟨C₁, hC₁, hval⟩ := LiftDirichletValue.proof d hd m ell M₀ hell hM₀
  obtain ⟨C₂, hC₂, hgrad⟩ := LiftDirichletGradient.proof d hd m ell M₀ hell hM₀
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun A hEll hA hAM ν hν h W B hh hW => ?_⟩
  have hL := dirichletLift_of_halfSolution hd hEll hA hν hh hW
  have hθ (y : Point d) (t : ℝ) : (y + t • ν, t) = HalfSpace.shear (-ν) (y, t) := by
    simp [HalfSpace.shear_apply]
  have hback (y : Point d) (t : ℝ) : HalfSpace.shear ν (y + t • ν, t) = (y, t) := by
    rw [hθ, HalfSpace.shear_shear_neg]
  refine ⟨fun hB y t ht => ?_, fun hB i y t ht => ?_⟩
  · have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
    have h1 := hval A hEll hA hAM ν hν h _ B hL hB (y + t • ν) t ht
    change ‖W (HalfSpace.shear ν (y + t • ν, t))‖ ≤ C₁ * B at h1
    rw [hback] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hB0)
  · have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB [] (Nat.zero_le _) 0)
    have h1 := hgrad A hEll hA hAM ν hν h _ B hh hB hL i (y + t • ν) t ht
    rw [HalfSpace.liftDeriv_comp_shear_phaseD] at h1
    change ‖phaseD ν i W (HalfSpace.shear ν (y + t • ν, t))‖ ≤ C₂ * B / (1 + t) at h1
    rw [hback, le_div_iff₀ (by linarith)] at h1
    rw [mul_comm]
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hB0)

end BoundaryLayers
