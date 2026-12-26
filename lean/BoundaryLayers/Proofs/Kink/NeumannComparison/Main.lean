/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Kink.LayerBounds
public import BoundaryLayers.Statements.Kink.Energy
public import BoundaryLayers.Statements.Kink.Profiles
public import BoundaryLayers.Statements.Kink.Cells

/-! Two squared energy comparisons for the Neumann example. -/

@[expose] public section

open MeasureTheory
open scoped ContDiff

noncomputable section

namespace BoundaryLayers

private theorem neumann_bounds (p F T E : ℝ) (hp : 0 < p)
    (hA : 0 ≤ F * T) (hE : (49 / 50 : ℝ) * E ≤ F * T)
    (hlo : (F / 2) ^ 2 ≤ F * T * ((51 / 50 : ℝ) * (Real.pi * p)))
    (hhi : (2 * Real.pi * p * T) ^ 2 ≤ Real.pi * p * E) :
    F ^ 2 ≤ 4 * (51 / 50 : ℝ) * (Real.pi * p) * (F * T) ∧
    4 * (49 / 50 : ℝ) * (Real.pi * p) * (F * T) ≤ F ^ 2 := by
  constructor
  · nlinarith only [hlo]
  have hq : 0 < Real.pi * p := mul_pos Real.pi_pos hp
  have hscaled := mul_le_mul_of_nonneg_left hhi (show (0 : ℝ) ≤ 49 / 50 by norm_num)
  have hscaled' := mul_le_mul_of_nonneg_left hE hq.le
  have hT : (Real.pi * p) * (4 * (49 / 50 : ℝ) * (Real.pi * p) * T ^ 2) ≤
      (Real.pi * p) * (F * T) := by
    linear_combination hscaled + hscaled'
  have hT' := (mul_le_mul_iff_of_pos_left hq).mp hT
  by_cases hz : F * T = 0
  · rw [hz, mul_zero]
    positivity
  have hprod := mul_le_mul_of_nonneg_left hT' (sq_nonneg F)
  apply (mul_le_mul_iff_of_pos_left (lt_of_le_of_ne hA (Ne.symm hz))).mp
  convert hprod using 1 <;> ring

/-- Comparison of the cosine Neumann trace with the harmonic mode. -/
theorem KinkNeumannLayer.of_inputs (hgreen : KinkGreen.Stmt)
    (halgebra : KinkEnergyAlgebra.Stmt) (hmodes : KinkHarmonicModes.Stmt)
    (hcoeff : KinkCoefficient.Stmt) (htrig : KinkTrigAverage.Stmt) :
    KinkNeumannLayer.Stmt := by
  intro d i j n hn hp a v hv b
  let F : ℝ := -n j / 50
  let T : ℝ := average (fun θ => Kink.cosine (θ i) * v (θ, 0) 0)
  let w := Kink.extension i n Kink.cosine
  have ha : ContDiff ℝ ∞ a := hcoeff.2.1.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hper : Periodic a := by
    intro y z
    change Kink.scalar ((y + lattice z) i) = Kink.scalar (y i)
    change Kink.scalar (y i + (z i : ℝ)) = Kink.scalar (y i)
    simpa only [mul_one] using (hcoeff.2.2.1.int_mul (z i)) (y i)
  have hab (y : Point d) : (49 / 50 : ℝ) ≤ a y ∧ a y ≤ 51 / 50 := hcoeff.1 (y i)
  have habs (y : Point d) : |a y| ≤ 51 / 50 := by
    rw [abs_of_nonneg (by linarith [(hab y).1])]
    exact (hab y).2
  obtain ⟨hw, hweq, hwface, hwenergy⟩ := hmodes i n hn hp Kink.cosine (Or.inr rfl)
  change LiftClass n w at hw
  have hflux (θ : Point d) : Kink.face a n v θ = F * Kink.cosine (θ i) := by
    unfold Kink.face
    rw [hv.2.2.2.2.2.2 θ]
    rfl
  have htrace (θ : Point d) : w (θ, 0) 0 = Kink.cosine (θ i) := by
    change Kink.extension i n Kink.cosine (θ, 0) 0 = _
    rw [(hwface θ).1]
    rfl
  have hwflux (θ : Point d) : Kink.face (fun _ => 1) n w θ =
      2 * Real.pi * Kink.rho i n * Kink.cosine (θ i) := (hwface θ).2
  have ⟨_, hself⟩ := hgreen a (51 / 50) ha hper habs n hn v v hv.1 hv.1 hv.2.1
  have ⟨_, hcross⟩ := hgreen a (51 / 50) ha hper habs n hn v w hv.1 hw hv.2.1
  have ⟨hint, hunit⟩ := hgreen (fun _ : Point d => 1) 1 contDiff_const
    (fun _ _ => rfl) (fun _ => by norm_num) n hn w v hw hv.1 hweq
  have hA : Kink.pairing a n v v = F * T := by
    rw [hself]
    simp_rw [hflux, mul_assoc]
    unfold T average
    rw [integral_const_mul]
  have hC : Kink.pairing a n v w = F / 2 := by
    rw [hcross]
    simp_rw [hflux, htrace, mul_assoc, ← pow_two]
    change (∫ θ, F * Kink.cosine (θ i) ^ 2 ∂torus d) = _
    rw [integral_const_mul]
    change F * average (fun θ => Kink.cosine (θ i) ^ 2) = _
    rw [(htrig i).2.2.2.1]
    ring
  have hfaceprod (θ : Point d) : Kink.face (fun _ => 1) n w θ * v (θ, 0) 0 =
      (2 * Real.pi * Kink.rho i n) * (Kink.cosine (θ i) * v (θ, 0) 0) := by
    rw [hwflux, mul_assoc]
  simp_rw [hfaceprod] at hint hunit
  have hT : Integrable (fun θ => Kink.cosine (θ i) * v (θ, 0) 0) (torus d) :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by positivity :
      2 * Real.pi * Kink.rho i n ≠ 0)) _).mp hint
  have hU : Kink.pairing (fun _ => 1) n w v = 2 * Real.pi * Kink.rho i n * T := by
    rw [hunit]
    unfold T average
    rw [integral_const_mul]
  obtain ⟨_, hnonneg, hcoerce, hcs, _⟩ := halgebra a (49 / 50) (51 / 50)
    ha.continuous (by norm_num) hab n v w hv.1 hw
  have hW := (halgebra a (49 / 50) (51 / 50) ha.continuous (by norm_num)
    hab n w w hw hw).2.2.2.2
  have hcs' := (halgebra (fun _ : Point d => 1) 1 1 continuous_const (by norm_num)
    (fun _ => ⟨le_rfl, le_rfl⟩) n w v hw hv.1).2.2.2.1
  rw [hA] at hnonneg hcoerce hcs
  rw [hC] at hcs
  rw [hwenergy] at hW hcs'
  rw [hU] at hcs'
  have hlo := hcs.trans (mul_le_mul_of_nonneg_left hW hnonneg)
  obtain ⟨hl, hu⟩ := neumann_bounds (Kink.rho i n) F T
    (Kink.pairing (fun _ => 1) n v v) hp hnonneg hcoerce hlo hcs'
  refine ⟨hT, ?_, ?_⟩
  · apply (div_le_iff₀ (by positivity : 0 < 98 * Kink.rho i n)).mpr
    change -(n j) ^ 2 ≤ (2 * Real.pi * n j * T) * (98 * Kink.rho i n)
    dsimp [F] at hu
    nlinarith only [hu]
  · apply (le_div_iff₀ (by positivity : 0 < 102 * Kink.rho i n)).mpr
    change (2 * Real.pi * n j * T) * (102 * Kink.rho i n) ≤ -(n j) ^ 2
    dsimp [F] at hl
    nlinarith only [hl]

end BoundaryLayers
