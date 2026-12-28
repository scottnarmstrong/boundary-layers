/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Tail
public import BoundaryLayers.Proofs.Regularity.SlowBlock.Cap

/-! Tangent frames and the normalization of slow frequencies. -/

open Set ContinuousLinearMap

namespace BoundaryLayers.RegSlowBlock

open Ball

public theorem exists_frame {D : ℕ} {ν : Point (D + 1)} (hν : ν ≠ 0) :
    ∃ e : Point D →ₗᵢ[ℝ] Point (D + 1), (∀ θ, inner ℝ ν (e θ) = 0) ∧
      ∀ ω, inner ℝ ν ω = 0 → ∃ θ, e θ = ω := by
  let S := (ℝ ∙ ν)ᗮ
  have : Fact (Module.finrank ℝ (Point (D + 1)) = D + 1) := ⟨by simp⟩
  have hS : Module.finrank ℝ S = D := Submodule.finrank_orthogonal_span_singleton hν
  let b := (stdOrthonormalBasis ℝ S).reindex (finCongr hS)
  refine ⟨S.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry, ?_, ?_⟩
  · intro θ
    exact (Submodule.mem_orthogonal _ _).mp (b.repr.symm θ).property ν
      (Submodule.mem_span_singleton_self ν)
  · intro ω hω
    have h : ω ∈ S := by
      apply (Submodule.mem_orthogonal _ _).mpr
      intro x hx
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [real_inner_smul_left, hω, mul_zero]
    refine ⟨b.repr ⟨ω, h⟩, ?_⟩
    change (↑(b.repr.symm (b.repr ⟨ω, h⟩)) : Point (D + 1)) = ω
    rw [LinearIsometryEquiv.symm_apply_apply]

public theorem cap_near {D : ℕ} (ν : Point (D + 1)) (e : Point D →ₗᵢ[ℝ] Point (D + 1))
    {θ : Point D} (hθ : ‖θ‖ = 1) (r : ℝ) :
    capPoint ν e (r • θ) = nearPoint ν (e θ) r := by
  rw [capPoint, nearPoint, map_smul, norm_smul, Real.norm_eq_abs, hθ, mul_one, sq_abs]

private theorem freq_zsmul {d : ℕ} (c : ℤ) (k : PhaseMode d) :
    phaseFreq (c • k) = (c : ℝ) • phaseFreq k := by
  have hl : lattice (c • k) = (c : ℝ) • lattice k := by
    apply PiLp.ext
    intro i
    change (((c • k) i : ℤ) : ℝ) = (c : ℝ) * (k i : ℝ)
    simp [Pi.smul_apply, Int.cast_mul]
  rw [phaseFreq, hl, smul_comm]
  rfl

private theorem freq_direction {d : ℕ} {k : PhaseMode d} (hk : k ≠ 0) :
    phaseFreq k = ‖phaseFreq k‖ • direction k := by
  have hn : ‖lattice k‖ ≠ 0 := ne_of_gt (zero_lt_one.trans_le (lattice_norm_ge hk))
  rw [phaseFreq_norm, direction, smul_smul, mul_assoc, mul_inv_cancel₀ hn, mul_one, phaseFreq]

public theorem slow_mode_data {D R : ℕ} {k : PhaseMode (D + 1)} (hk : k ≠ 0)
    {c : ℤ} (hc : c ∈ slowIndices R k) :
    c • k ∈ slowModes R (direction k) ∧
    phaseA (direction k) (c • k) = (c : ℝ) * ‖phaseFreq k‖ ∧ 0 < ‖phaseFreq (c • k)‖ := by
  classical
  obtain ⟨hc0, hcm⟩ := (Finset.mem_filter.mp hc).2
  have hc0' : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc0
  have hp : 0 < ‖phaseFreq k‖ := by
    rw [phaseFreq_norm]
    exact mul_pos (by positivity) (zero_lt_one.trans_le (lattice_norm_ge hk))
  have hf : phaseFreq (c • k) = ((c : ℝ) * ‖phaseFreq k‖) • direction k := by
    exact (freq_zsmul c k).trans (by
      conv_lhs => rw [freq_direction hk, smul_smul])
  have ha : phaseA (direction k) (c • k) = (c : ℝ) * ‖phaseFreq k‖ := by
    rw [phaseA, hf, real_inner_smul_right, real_inner_self_eq_norm_sq, direction_unit hk]
    simp
  have hp' : 0 < ‖phaseFreq (c • k)‖ := by
    rw [freq_zsmul, norm_smul, Real.norm_eq_abs]
    exact mul_pos (abs_pos.mpr hc0') hp
  refine ⟨mem_slowModes.mpr ⟨mem_nonzeroModes.mpr ⟨?_, modeBall_mem.mp hcm⟩, ?_⟩, ha, hp'⟩
  · intro hz
    rw [hz, phaseFreq_zero, norm_zero] at hp'
    exact (lt_irrefl _ hp')
  · rw [project, ← phaseA, ha, hf, sub_self]

public theorem slow_normalization {D R : ℕ} {k : PhaseMode (D + 1)} (hk : k ≠ 0)
    {c : ℤ} (hc : c ∈ slowIndices R k)
    {e : Point D →ₗᵢ[ℝ] Point (D + 1)} (θ : Point D) :
    phaseA (direction k) (c • k) • slowVector (direction k) e (0, θ) =
      ‖phaseFreq (c • k)‖ • slowFreq c (e θ) := by
  have hs : (c.sign : ℝ) * |(c : ℝ)| = (c : ℝ) := by
    exact_mod_cast Int.sign_mul_abs c
  rw [(slow_mode_data hk hc).2.1, slowFreq, freq_zsmul, norm_smul, Real.norm_eq_abs, smul_smul]
  have hv : slowVector (direction k) e (0, θ) = -e θ := by simp [slowVector]
  rw [hv, smul_neg, ← neg_smul]
  congr 1
  calc
    _ = -((c.sign : ℝ) * |(c : ℝ)| * ‖phaseFreq k‖) := by rw [hs]
    _ = _ := by ring

public theorem slow_direction {d : ℕ} {c : ℤ} (hc : c ≠ 0) {ν ω : Point d}
    (hω : ‖ω‖ = 1) (ho : inner ℝ ν ω = 0) :
    ‖slowFreq c ω‖ = 1 ∧ inner ℝ ν (slowFreq c ω) = 0 := by
  refine ⟨?_, by rw [slowFreq, real_inner_smul_right, ho, mul_zero]⟩
  rw [slowFreq, norm_smul, hω, mul_one, norm_neg]
  rcases lt_or_gt_of_ne hc with h | h
  · simp [Int.sign_eq_neg_one_of_neg h]
  · simp [Int.sign_eq_one_of_pos h]

public theorem smul_mode_injective {d : ℕ} {k : PhaseMode d} (hk : k ≠ 0) :
    Function.Injective (fun c : ℤ => c • k) := by
  intro c c' h
  have h0 : phaseFreq k ≠ 0 := by
    apply norm_pos_iff.mp
    rw [phaseFreq_norm]
    exact mul_pos (by positivity) (zero_lt_one.trans_le (lattice_norm_ge hk))
  have he := congrArg phaseFreq h
  rw [freq_zsmul, freq_zsmul] at he
  exact Int.cast_injective (α := ℝ) (smul_left_injective ℝ h0 he)

end BoundaryLayers.RegSlowBlock
