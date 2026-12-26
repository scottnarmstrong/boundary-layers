/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Phase.Dictionary
import Mathlib.Algebra.Module.ZLattice.Summable

/-! Polynomial weights for NOTE §3 and the lattice sum in AKMP L421–468. -/

open Filter Set
open scoped Topology

noncomputable section
namespace BoundaryLayers

-- The integer lattice embedding follows Cell/GalerkinLimit/SmoothCompact.lean.
private theorem lattice_sum (d : ℕ) :
    Summable (fun z : PhaseMode d => phaseWeight 1 (-( (d + 2 : ℕ) : ℤ)) z) := by
  classical
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let L : Submodule ℤ (Point d) := Submodule.span ℤ (Set.range b)
  let e (z : PhaseMode d) : L := ZSpan.floor b (lattice z)
  have hre (z : PhaseMode d) (i : Fin d) : b.repr (e z : Point d) i = (z i : ℝ) := by
    rw [ZSpan.repr_floor_apply]
    simp [b, lattice, vec]
  have he (z : PhaseMode d) : (e z : Point d) = lattice z := by
    apply b.ext_elem
    intro i
    rw [hre]
    simp [b, lattice, vec]
  have hinj : Function.Injective e := by
    intro z w h
    funext i
    exact Int.cast_injective (α := ℝ) (by rw [← hre z i, h, hre])
  have hr : (-(d + 2 : ℕ) : ℝ) < - (Module.finrank ℤ L : ℝ) := by
    rw [ZLattice.rank ℝ L]
    simp
  have hs := (ZLattice.summable_norm_rpow L _ hr).comp_injective hinj
  refine hs.of_norm_bounded_eventually ?_
  have hnz : ∀ᶠ z : PhaseMode d in cofinite, z ≠ 0 :=
    (Set.finite_singleton 0).compl_mem_cofinite
  filter_upwards [hnz] with z hz
  have hl : 0 < ‖lattice z‖ := by
    refine norm_pos_iff.mpr ?_
    intro h
    apply hz
    funext i
    have hi := congrArg (fun x : Point d => x i) h
    simpa [lattice, vec] using hi
  simp only [phaseWeight, one_mul, zpow_neg, zpow_natCast, Function.comp_apply]
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ((1 + ‖lattice z‖) ^ (d + 2))⁻¹),
    ← show ‖(e z : Point d)‖ = ‖e z‖ from rfl, he,
    Real.rpow_neg hl.le, Real.rpow_natCast]
  exact inv_anti₀ (pow_pos hl _) (pow_le_pow_left₀ hl.le (by linarith) _)

/-- The scaled and unscaled polynomial weights are equivalent at each signed order. -/
public theorem PhaseWeightFacts.proof : PhaseWeightFacts.Stmt := by
  intro d
  refine ⟨d + 2, lattice_sum d, ?_⟩
  intro s eps heps heps1
  refine ⟨eps ^ (- (s.natAbs : ℤ)), ?_, ?_⟩
  · exact one_le_zpow_of_nonpos₀ heps heps1 (by omega)
  intro k
  let a := 1 + eps * ‖lattice k‖
  let b := 1 + ‖lattice k‖
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hab : a ≤ b := by
    dsimp [a, b]
    nlinarith [mul_nonneg (sub_nonneg.mpr heps1) (norm_nonneg (lattice k))]
  have hba : eps * b ≤ a := by dsimp [a, b]; nlinarith
  have hc : 1 ≤ eps ^ (- (s.natAbs : ℤ)) :=
    one_le_zpow_of_nonpos₀ heps heps1 (by omega)
  simp only [phaseWeight, one_mul]
  change 0 < a ^ s ∧ a ^ s ≤ _ * b ^ s ∧ b ^ s ≤ _ * a ^ s
  refine ⟨zpow_pos ha _, ?_, ?_⟩
  · by_cases hs : 0 ≤ s
    · exact (zpow_le_zpow_left₀ hs ha.le hab).trans (le_mul_of_one_le_left (zpow_nonneg hb.le _) hc)
    · have h := zpow_le_zpow_left₀ (show 0 ≤ -s by omega) (mul_nonneg heps.le hb.le) hba
      rw [mul_zpow, zpow_neg a, zpow_neg b, zpow_neg eps] at h
      have hs' : (s.natAbs : ℤ) = -s := by omega
      rw [hs', neg_neg]
      have hp : 0 < eps ^ s := zpow_pos heps _
      have hq : 0 < b ^ s := zpow_pos hb _
      have hr : 0 < a ^ s := zpow_pos ha _
      have hi := inv_anti₀ (inv_pos.mpr (mul_pos hp hq)) (show (eps ^ s * b ^ s)⁻¹ ≤ (a ^ s)⁻¹ by
        rwa [mul_inv] )
      simpa only [inv_inv] using hi
  · by_cases hs : 0 ≤ s
    · have h := zpow_le_zpow_left₀ hs (mul_nonneg heps.le hb.le) hba
      rw [mul_zpow] at h
      have hs' : (s.natAbs : ℤ) = s := by omega
      rw [hs', zpow_neg]
      exact (le_inv_mul_iff₀ (zpow_pos heps s)).2 (by simpa [mul_comm] using h)
    · have h := zpow_le_zpow_left₀ (show 0 ≤ -s by omega) ha.le hab
      rw [zpow_neg a, zpow_neg b] at h
      have hi := inv_anti₀ (inv_pos.mpr (zpow_pos ha s)) h
      exact (by simpa only [inv_inv] using hi : b ^ s ≤ a ^ s).trans
        (le_mul_of_one_le_left (zpow_nonneg ha.le _) hc)

end BoundaryLayers
