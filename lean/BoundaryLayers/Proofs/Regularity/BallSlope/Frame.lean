/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Ball.PoleData
public import BoundaryLayers.Proofs.Regularity.FastColumns.Main
import all BoundaryLayers.Proofs.Regularity.Layer.Family

/-! Fast solutions with the normal as parameter. -/

open Set ContinuousLinearMap
open scoped ContDiff

namespace BoundaryLayers.BallSlope

open Ball RegLayer

public abbrev Potential {d : ℕ} (m : ℕ) (J : Finset (PhaseMode d)) :=
  ModeArray J (PhaseVec (Fin m))

public abbrev Fast {D : ℕ} (m R : ℕ) (ν : Point (D + 1)) :=
  Potential m (activeModes R ν)

public abbrev All {D : ℕ} (m R : ℕ) :=
  Potential m (nonzeroModes (D + 1) R)

public noncomputable abbrev incl {D m R : ℕ} (ν : Point (D + 1)) :
    Fast m R ν →L[ℂ] All (D := D) m R :=
  includeArray _ _

/-- A smooth family of fast states over a ball centered at the pole. -/
public theorem fast_frame {D m R : ℕ} {ell M : ℝ}
    (L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m))
    (k : PhaseMode (D + 1)) (hell : 0 < ell) (hL : PhaseAccretive ell M L) (hk : k ≠ 0) :
    let ν := direction k
    let fast := incl (m := m) (R := R) ν
    let o := fun n => ballOps L R (nonzeroModes (D + 1) R) (unitNormal n)
    ∃ (δ B : ℝ), 0 < δ ∧ 0 < B ∧
      ∃ (P H : Point (D + 1) → Fast m R ν →L[ℂ] All (D := D) m R)
        (X g : Point (D + 1) → Fast m R ν →L[ℂ] Fast m R ν),
        ContDiffOn ℝ ∞ P (Metric.ball ν δ) ∧ ContDiffOn ℝ ∞ H (Metric.ball ν δ) ∧
        ContDiffOn ℝ ∞ X (Metric.ball ν δ) ∧ H ν = 0 ∧
        ∀ n ∈ Metric.ball ν δ,
          (∀ f, B⁻¹ * ‖f‖ ^ 2 ≤ (inner ℂ f (X n f)).re) ∧
          (∀ f, ContinuousLinearMap.adjoint fast (P n f) = 0 ∧
            ContinuousLinearMap.adjoint fast (H n f) = 0) ∧
          (∀ f, (o n).generator (fast f + P n f, fast (X n f) + H n f) =
            (fast (g n f) + P n (g n f), fast (X n (g n f)) + H n (g n f))) ∧
          ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp ((t : ℂ) • g n)‖ ≤ B * Real.exp (-(t * B⁻¹)) := by
  dsimp only
  classical
  let ν := direction k
  let A := slowModes R ν
  let F := activeModes R ν
  let J := nonzeroModes (D + 1) R
  let S := Metric.ball ν (1 / 2)
  let o := fun n => ballOps L R J (unitNormal n)
  let slow := fun j : A => (Ball.oneMode J j : PhaseVec (Fin m) →L[ℂ] All (D := D) m R)
  let fast := incl (m := m) (R := R) ν
  let K := 2 + max 0 M + ell⁻¹ + ‖lattice k‖ + 4 * Real.pi * (R : ℝ) + Fintype.card A
  have hR0 : 0 ≤ 4 * Real.pi * (R : ℝ) := by positivity
  have hE0 : 0 ≤ ell⁻¹ := inv_nonneg.mpr hell.le
  have hMax : 0 ≤ max 0 M := le_max_left _ _
  have hLat : 0 ≤ ‖lattice k‖ := norm_nonneg _
  have hCount : (0 : ℝ) ≤ Fintype.card A := by positivity
  have hK : 2 ≤ K := by dsimp only [K]; linarith
  have hK0 : 0 < K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hM : M ≤ K := by dsimp only [K]; linarith [le_max_right 0 M]
  have hEll : K⁻¹ ≤ ell := (inv_le_comm₀ hK0 hell).2 (by dsimp only [K]; linarith)
  have hFreq : 4 * Real.pi * (R : ℝ) ≤ K := by dsimp only [K]; linarith
  have hCard : (Fintype.card A : ℝ) ≤ K := by dsimp only [K]; linarith
  have hν : ‖ν‖ = 1 := direction_unit hk
  have hS : IsOpen S := Metric.isOpen_ball
  have hNorm : ∀ n ∈ S, 1 / 4 ≤ ‖n‖ ∧ ‖n‖ ≤ 4 := by
    intro n hn
    have hd := Metric.mem_ball.mp hn
    rw [dist_eq_norm] at hd
    have hb := abs_le.mp ((abs_norm_sub_norm_le n ν).trans hd.le)
    rw [hν] at hb
    constructor <;> linarith [hb.1, hb.2]
  have hLayer : ∀ n ∈ S, (o n).IsLayer K := by
    intro n hn
    have hn0 : n ≠ 0 := norm_pos_iff.mp (by linarith [(hNorm n hn).1])
    exact ball_layer L R J _ (unitNormal_norm hn0) (nonzeroModes_subset _ _) hFreq hM hEll hL
  have hFast : ∀ f, K⁻¹ * ‖f‖ ≤ ‖(o ν).tangent (fast f)‖ := by
    have ht := tangent_include L R (unitNormal ν) (activeModes_subset R ν)
    intro f
    rw [show (o ν).tangent (fast f) = (ballOps L R F (unitNormal ν)).tangent f from
      congrArg (fun T => T f) ht, unitNormal_unit hν]
    apply ball_active L R F ν ((activeModes_subset _ _).trans (nonzeroModes_subset _ _)) _ f
    intro j hj
    have hj' := Finset.mem_filter.mp hj
    have hj0 := (mem_nonzeroModes.mp (activeModes_subset R ν hj)).1
    have hKk : ‖lattice k‖ ≤ K := by
      dsimp only [K]; linarith
    have hinv := inv_anti₀ (zero_lt_one.trans_le (lattice_norm_ge hk)) hKk
    exact hinv.trans ((le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_gt_three])).trans
      (fast_lower_at_center hk hj0 hj'.2))
  obtain ⟨a, hN⟩ := unitNormal_pb (d := D + 1)
  obtain ⟨e, hFields⟩ := ballFields_pb (d := D + 1) (m := m) a
  obtain ⟨hN', hT, hP, hE, hC⟩ := hFields S K unitNormal R J L hS hK (hN S hNorm K hK)
    (fun j hj => by
      rw [phaseFreq_norm]
      have hj' := (mem_nonzeroModes.mp hj).2
      exact (mul_le_mul_of_nonneg_left hj' (by positivity)).trans (by linarith)) (hL.1.trans hM)
  obtain ⟨b, _, _, hCont⟩ := RegFastContinuation.proof (fun j => e j + 1)
  have hSub : ∀ n ∈ ({ν} : Set (Point (D + 1))),
      Metric.ball n (K ^ (e 0 + 1))⁻¹ ⊆ S := by
    intro n hn
    rw [mem_singleton_iff.mp hn]
    apply Metric.ball_subset_ball
    have hkPow : K ≤ K ^ (e 0 + 1) := le_self_pow₀ hK1 (by omega)
    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 2) (hK.trans hkPow)).trans_eq (by norm_num)
  have hZ : ∀ n ∈ ({ν} : Set (Point (D + 1))),
      (∀ j v, (o n).tangent (slow j v) = 0) ∧
      (∀ j v, (o n).phase (slow j v) =
        (Complex.I * (phaseA (unitNormal n) j : ℂ)) • slow j v) ∧
      (∀ j v f, inner ℂ (slow j v) ((o n).phase (fast f)) = 0) ∧
      ∀ f, K⁻¹ * ‖f‖ ≤ ‖(o n).tangent (fast f)‖ := by
    intro n hn
    subst n
    refine ⟨?_, fun j v => phase_oneMode L R _ j v, ?_, hFast⟩
    · intro j v
      change (ballOps L R J (unitNormal ν)).tangent (Ball.oneMode J j v) = 0
      rw [unitNormal_unit hν, tangent_oneMode L R _ (slowModes_subset R ν j.2),
        (mem_slowModes.mp j.2).2]
      have hz : normalMap (m := m) (0 : Point (D + 1)) v = 0 := by
        ext a
        simp [normalMap, phaseNormal]
      rw [hz, smul_zero, map_zero]
    · intro j v f
      exact phase_fast_orthogonal L R _ (fun hf => Finset.disjoint_left.mp
        (slow_fast_disjoint R ν) j.2 hf) v f
  have hsplit := poleSplit_arrays (H := PhaseVec (Fin m)) (slowModes_subset R ν)
    (activeModes_subset R ν) (slow_fast_disjoint R ν) (fun _ => slow_or_fast ν)
  obtain ⟨P, H, X, g, hP', hH', hX', h0, _, hg⟩ :=
    hCont A _ _ _ _ _ _ K S {ν} slow fast o (fun j n => phaseA (unitNormal n) j)
      hK hsplit hCard hS hLayer (pb_mono hN' hK1 fun _ => by omega)
      (pb_mono hT hK1 fun _ => by omega) (pb_mono hP hK1 fun _ => by omega)
      (pb_mono hE hK1 fun _ => by omega) (pb_mono hC hK1 fun _ => by omega) hSub hZ
  rw [Metric.thickening_singleton] at hP' hH' hX' hg
  exact ⟨(K ^ b)⁻¹, K ^ b, by positivity, by positivity, P, H, X, g, hP'.1, hH'.1,
    hX'.1, h0 ν (mem_singleton ν), hg⟩

end BoundaryLayers.BallSlope
