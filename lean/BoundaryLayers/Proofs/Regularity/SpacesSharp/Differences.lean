/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Spaces
import all BoundaryLayers.Proofs.Regularity.Cone.Differences

/-! Finite differences of a non-linear tangent. -/

public section

open Asymptotics Filter Function Metric Set
open scoped Topology

namespace BoundaryLayers.SpacesSharp

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ E] in
private theorem eq_zero_of_bounded_diff {f : E → V} {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C)
    {h : E} (hf : fwdDiff h (fwdDiff h f) = 0) : fwdDiff h f = 0 := by
  funext x
  have hc (y : E) : fwdDiff h f (y + h) = fwdDiff h f y :=
    sub_eq_zero.mp (congrFun hf y)
  have hstep (n : ℕ) : fwdDiff h f (x + n • h) = fwdDiff h f x := by
    induction n with
    | zero => simp
    | succ n ih => simpa only [succ_nsmul, ← add_assoc, ih] using hc (x + n • h)
  have hprog (n : ℕ) : f (x + n • h) - f x = n • fwdDiff h f x := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        _ = fwdDiff h f (x + n • h) + (f (x + n • h) - f x) := by
          simp only [succ_nsmul, ← add_assoc, fwdDiff]
          abel
        _ = _ := by rw [hstep, ih, succ_nsmul, add_comm]
  by_contra hx
  have hp : 0 < ‖fwdDiff h f x‖ := norm_pos_iff.mpr hx
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 * C) / ‖fwdDiff h f x‖)
  have hN : 2 * C < (n : ℝ) * ‖fwdDiff h f x‖ := (div_lt_iff₀ hp).mp hn
  have hB : ‖f (x + n • h) - f x‖ ≤ 2 * C :=
    (norm_sub_le _ _).trans (by linarith [hb (x + n • h), hb x])
  rw [hprog, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast] at hB
  linarith

omit [NormedSpace ℝ E] in
private theorem second_diff_eq_zero {T : E → V} {M : ℝ}
    (hLip : ∀ x y, ‖T x - T y‖ ≤ M * ‖x - y‖) (h : E) (n : ℕ)
    (hn : (fwdDiff h)^[n + 2] T = 0) : (fwdDiff h)^[2] T = 0 := by
  induction n with
  | zero => exact hn
  | succ n ih =>
    apply ih
    rw [iterate_succ_apply', iterate_succ_apply'] at hn
    rw [iterate_succ_apply']
    exact eq_zero_of_bounded_diff (Cone.diff_le_of_lip hLip h n) hn

theorem exists_diff_ne_zero {T : E → V} {M : ℝ}
    (hLip : ∀ x y, ‖T x - T y‖ ≤ M * ‖x - y‖)
    (hHom : ∀ s ≥ (0 : ℝ), ∀ x, T (s • x) = s • T x)
    (hNonlin : ∀ A : E →L[ℝ] V, T ≠ A) (J : ℕ) (hJ : 2 ≤ J) :
    ∃ h x, ((fwdDiff h)^[J] T) x ≠ 0 := by
  by_contra! h
  have hz : T 0 = 0 := by simpa using hHom 0 le_rfl (0 : E)
  have hmid (x d : E) : T (x + d + d) - T (x + d) = T (x + d) - T x := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hJ
    have hh := congrFun (second_diff_eq_zero hLip d n (funext (h d))) x
    exact sub_eq_zero.mp hh
  have hadd (x y : E) : T (x + y) = T x + T y := by
    let d : E := (2 : ℝ)⁻¹ • (y - x)
    have he : x + d + d = y := by
      dsimp [d]
      module
    have hm : (2 : ℝ) • (x + d) = x + y := by
      dsimp [d]
      module
    rw [← hm, hHom 2 (by norm_num)]
    have hh := hmid x d
    rw [he] at hh
    rw [two_smul]
    calc
      _ = (T (x + d) - T x) + T (x + d) + T x := by abel
      _ = _ := by rw [← hh]; abel
  have hneg (x : E) : T (-x) = -T x := by
    apply eq_neg_of_add_eq_zero_left
    rw [← hadd, neg_add_cancel, hz]
  let A : E →ₗ[ℝ] V :=
    { toFun := T
      map_add' := hadd
      map_smul' := by
        intro s x
        rcases le_total 0 s with hs | hs
        · exact hHom s hs x
        · rw [← neg_neg s, neg_smul, hneg, hHom (-s) (neg_nonneg.mpr hs), ← neg_smul, neg_neg]
          rfl }
  have hb (x : E) : ‖A x‖ ≤ M * ‖x‖ := by simpa [A, hz] using hLip x 0
  exact hNonlin (A.mkContinuous M hb) rfl

/-- Rescale around the point under consideration. -/
@[expose] noncomputable def blowup (F : E → V) (x : E) (r : ℝ) (z : E) : V := r⁻¹ • (F (x + r • z) - F x)

theorem blowup_lipschitz {F : E → V} {M : ℝ}
    (hLip : ∀ x y, ‖F x - F y‖ ≤ M * ‖x - y‖) (x : E) {r : ℝ} (hr : 0 < r)
    (y z : E) : ‖blowup F x r y - blowup F x r z‖ ≤ M * ‖y - z‖ := by
  rw [blowup, blowup, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  apply (mul_le_mul_of_nonneg_left (hLip _ _) (inv_nonneg.mpr hr.le)).trans_eq
  rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le]
  field_simp

theorem tendsto_blowup {F T : E → V} {x : E}
    (hHom : ∀ s ≥ (0 : ℝ), ∀ z, T (s • z) = s • T z)
    (herr : (fun z => F (x + z) - F x - T z) =o[𝓝 0] fun z => z)
    (z : E) : Tendsto (fun r => blowup F x r z) (𝓝[>] (0 : ℝ)) (𝓝 (T z)) := by
  by_cases hz : z = 0
  · simp [hz, blowup, show T 0 = 0 by rw [← zero_smul ℝ z, hHom 0 le_rfl, zero_smul]]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hlim : Tendsto (fun r : ℝ => r • z) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ => r • z) := continuous_id.smul continuous_const
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hnorm := norm_pos_iff.mpr hz
  have hs := hlim.eventually ((isLittleO_iff.mp herr) (show 0 < ε / (2 * ‖z‖) by positivity))
  filter_upwards [hpos, hs] with r hr he
  change ‖F (x + r • z) - F x - T (r • z)‖ ≤ ε / (2 * ‖z‖) * ‖r • z‖ at he
  have hT : T z = r⁻¹ • T (r • z) := by rw [hHom r hr.le, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  rw [dist_eq_norm, blowup, hT, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  calc
    _ ≤ r⁻¹ * (ε / (2 * ‖z‖) * ‖r • z‖) := mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hr.le)
    _ = ε / 2 := by rw [norm_smul, Real.norm_of_nonneg hr.le]; field_simp
    _ < ε := by linarith

theorem diff_blowup (F : E → V) (x h : E) (r : ℝ) (J : ℕ) :
    ((fwdDiff h)^[J + 1] (blowup F x r)) =
      fun z => r⁻¹ • ((fwdDiff (r • h))^[J + 1] F) (x + r • z) := by
  induction J with
  | zero =>
    funext z
    simp only [Nat.zero_add, iterate_one, fwdDiff, blowup, ← smul_sub,
      sub_sub_sub_cancel_right, smul_add, add_assoc]
  | succ J ih =>
    funext z
    change ((fwdDiff h)^[(J + 1).succ] (blowup F x r)) z =
      r⁻¹ • ((fwdDiff (r • h))^[(J + 1).succ] F) (x + r • z)
    simp only [iterate_succ_apply' _ (J + 1), fwdDiff, ih, ← smul_sub, smul_add, add_assoc]

theorem tendsto_diff_blowup {F T : E → V} {x : E}
    (hT : ∀ z, Tendsto (fun r => blowup F x r z) (𝓝[>] (0 : ℝ)) (𝓝 (T z)))
    (h : E) (J : ℕ) (z : E) :
    Tendsto (fun r => ((fwdDiff h)^[J] (blowup F x r)) z) (𝓝[>] (0 : ℝ))
      (𝓝 (((fwdDiff h)^[J] T) z)) := by
  induction J generalizing z with
  | zero => exact hT z
  | succ J ih => simpa only [iterate_succ_apply', fwdDiff] using (ih (z + h)).sub (ih z)

omit [NormedSpace ℝ E] [NormedSpace ℝ V] in
theorem diff_lipschitz {f : E → V} {M : ℝ}
    (hLip : ∀ x y, ‖f x - f y‖ ≤ M * ‖x - y‖) (h : E) (J : ℕ) (x y : E) :
    ‖((fwdDiff h)^[J] f) x - ((fwdDiff h)^[J] f) y‖ ≤ 2 ^ J * M * ‖x - y‖ := by
  induction J generalizing x y with
  | zero => simpa using hLip x y
  | succ J ih =>
    simp only [iterate_succ_apply' _ J, fwdDiff]
    calc
      _ = ‖(((fwdDiff h)^[J] f) (x + h) - ((fwdDiff h)^[J] f) (y + h)) -
          (((fwdDiff h)^[J] f) x - ((fwdDiff h)^[J] f) y)‖ := by congr 1; abel
      _ ≤ 2 ^ J * M * ‖(x + h) - (y + h)‖ + 2 ^ J * M * ‖x - y‖ :=
        (norm_sub_le _ _).trans (add_le_add (ih (x + h) (y + h)) (ih x y))
      _ = _ := by rw [add_sub_add_right_eq_sub, pow_succ]; ring

end BoundaryLayers.SpacesSharp
