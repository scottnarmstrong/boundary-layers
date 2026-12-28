/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Cones
import BoundaryLayers.Proofs.Regularity.Ball.Modes
import BoundaryLayers.Proofs.Regularity.Series.CapGeometry
import Mathlib.Analysis.Normed.Group.Tannery

/-! The cap coordinates and slow-mode truncations. -/

noncomputable section

open Filter Set Topology

namespace BoundaryLayers.ConeSum

variable {d : ℕ}

/-- Frames and their inverse coordinates on the orthogonal hyperplanes. -/
public theorem frames (D : ℕ) :
    ∃ (e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1))
      (P : (Fin (D + 1) → ℤ) → Point (D + 1) →L[ℝ] Point D), IsFrame e ∧
      ∀ k, PrimitiveVector k → ∀ x, inner ℝ (direction k) x = 0 → e k (P k x) = x := by
  classical
  have frame (k : Fin (D + 1) → ℤ) :
      ∃ (e : Point D →ₗᵢ[ℝ] Point (D + 1)) (P : Point (D + 1) →L[ℝ] Point D),
        (∀ y, inner ℝ (direction k) (e y) = 0) ∧
        ∀ x, PrimitiveVector k → inner ℝ (direction k) x = 0 → e (P x) = x := by
    let ν := if direction k = 0 then basis 0 else direction k
    have hν : ν ≠ 0 := by
      by_cases hk : direction k = 0
      · simp [ν, hk, basis]
      · simp [ν, hk]
    let S := (ℝ ∙ ν)ᗮ
    have : Fact (Module.finrank ℝ (Point (D + 1)) = D + 1) := ⟨by simp⟩
    have hS : Module.finrank ℝ S = D := Submodule.finrank_orthogonal_span_singleton hν
    let b := (stdOrthonormalBasis ℝ S).reindex (finCongr hS)
    refine ⟨S.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry,
      b.repr.toLinearIsometry.toContinuousLinearMap.comp S.orthogonalProjectionOnto, ?_, ?_⟩
    · intro y
      by_cases hk : direction k = 0
      · simp [hk]
      · have hh : ∀ x ∈ ℝ ∙ ν, inner ℝ x (b.repr.symm y : Point (D + 1)) = 0 :=
          (Submodule.mem_orthogonal _ _).mp (b.repr.symm y).property
        simpa [ν, hk] using hh ν (Submodule.mem_span_singleton_self ν)
    · intro x hk hx
      have hv : direction k ≠ 0 := by rw [← norm_ne_zero_iff, Series.norm_direction hk]; norm_num
      have hx' : x ∈ S := (Submodule.mem_orthogonal _ _).mpr fun a ha => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
        simp [ν, hv, hx, real_inner_smul_left]
      change (b.repr.symm (b.repr (S.orthogonalProjectionOnto x)) : Point (D + 1)) = x
      rw [b.repr.symm_apply_apply]
      exact congrArg Subtype.val (S.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hx'⟩)
  choose e P he hP using frame
  exact ⟨e, P, he, fun k hk x hx => hP k x hk hx⟩

/-- The two polar parametrizations agree for positive radius and unit direction. -/
public theorem capPoint_eq_nearPoint {D : ℕ} {k : Fin (D + 1) → ℤ}
    (e : Point D →ₗᵢ[ℝ] Point (D + 1)) {θ : Point D} (hθ : ‖θ‖ = 1)
    {r : ℝ} (hr : 0 ≤ r) :
    capPoint (direction k) e (r • θ) = nearPoint (direction k) (e θ) r := by
  simp only [capPoint, nearPoint, norm_smul, Real.norm_of_nonneg hr, hθ, mul_one, map_smul]

/-- A nonzero slow mode has unit limiting tangential frequency. -/
public theorem norm_slowFreq {c : ℤ} (hc : c ≠ 0) {ω : Point d} (hw : ‖ω‖ = 1) :
    ‖slowFreq c ω‖ = 1 := by
  rcases lt_or_gt_of_ne hc with hc' | hc'
  · simp [slowFreq, Int.sign_eq_neg_one_of_neg hc', hw]
  · simp [slowFreq, Int.sign_eq_one_of_pos hc', hw]

/-- Every nonzero slow index is eventually included in the mode truncation. -/
public theorem eventually_mem_slowIndices {k : PhaseMode d} {c : ℤ} (hc : c ≠ 0) :
    ∀ᶠ R : ℕ in atTop, c ∈ slowIndices R k := by
  obtain ⟨R₀, hR₀⟩ := exists_nat_ge ‖lattice (c • k)‖
  filter_upwards [eventually_ge_atTop (max R₀ c.natAbs)] with R hR
  have hcR : c.natAbs ≤ R := (le_max_right _ _).trans hR
  have hcR' : (c.natAbs : ℤ) ≤ (R : ℤ) := by exact_mod_cast hcR
  have hca : -(R : ℤ) ≤ c ∧ c ≤ (R : ℤ) := by
    rcases Int.natAbs_eq c with h | h
    · omega
    · omega
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hca, hc,
    Ball.modeBall_mem.mpr (hR₀.trans (by exact_mod_cast (le_max_left _ _).trans hR))⟩

/-- Dominated convergence for the slow energies, with the zero mode set to zero. -/
public theorem slowSumLimit {k : PhaseMode d} {f : ℕ → ℤ → ℝ} {g majorant : ℤ → ℝ}
    (hg0 : g 0 = 0) (hsum : Summable majorant) (hmajorant : ∀ c, 0 ≤ majorant c)
    (hf : ∀ c, c ≠ 0 → Tendsto (fun R => f R c) atTop (𝓝 (g c)))
    (hbound : ∀ R c, c ∈ slowIndices R k → ‖f R c‖ ≤ majorant c) :
    Tendsto (fun R => ∑ c ∈ slowIndices R k, f R c) atTop (𝓝 (∑' c, g c)) := by
  classical
  let term (R : ℕ) (c : ℤ) := if c ∈ slowIndices R k then f R c else 0
  have ht (c : ℤ) : Tendsto (term · c) atTop (𝓝 (g c)) := by
    by_cases hc : c = 0
    · subst c
      have h0 (R : ℕ) : (0 : ℤ) ∉ slowIndices R k := by simp [slowIndices]
      simpa only [term, hg0, ite_eq_right (h0 _)] using
        (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℕ)))
    · refine (hf c hc).congr' ?_
      filter_upwards [eventually_mem_slowIndices (k := k) hc] with R hR
      simp only [term, ite_eq_left hR]
  have hT := tendsto_tsum_of_dominated_convergence hsum ht (Eventually.of_forall fun R c => by
    by_cases hc : c ∈ slowIndices R k
    · simpa only [term, ite_eq_left hc] using hbound R c hc
    · simpa only [term, ite_eq_right hc, norm_zero] using hmajorant c)
  refine hT.congr fun R => ?_
  rw [tsum_eq_sum (s := slowIndices R k) (fun c hc => ite_eq_right hc)]
  exact Finset.sum_congr rfl fun c hc => ite_eq_left hc

end BoundaryLayers.ConeSum
