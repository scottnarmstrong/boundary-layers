/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Expansion.HalfSpace
import BoundaryLayers.Proofs.Expansion.WeightedEnergy.FreePart
import BoundaryLayers.Proofs.Expansion.WeightedEnergy.Step
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import all BoundaryLayers.Proofs.Lift.EnergyCore.EnergyCore
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The energy estimate with powers of the depth. Expansion paper, Lemma 6.3, (6.5). -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.WeightedEnergy

variable {d m : ℕ}

/-- All weighted norms of a rapidly decaying function are finite. -/
private theorem rapid_weighted {g : LiftFunction d m} (hg : Near g) (hr : RapidLift g) (b ρ : ℕ) :
    MemLp (weighted b ρ g) 2 (cylinderMeasure d) := by
  obtain ⟨B, hB⟩ := hr ρ (b + 2)
  have h1 : MemLp (fun z : Point d × ℝ => ((1 + z.2) ^ 2)⁻¹) 2 (cylinderMeasure d) := by
    have hm : Measurable fun z : Point d × ℝ => ((1 + z.2) ^ 2)⁻¹ := by fun_prop
    refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr ?_
    have h2 : IntegrableOn (fun t : ℝ => (t + 1) ^ (-4 : ℝ)) (Ioi 0) :=
      integrableOn_add_rpow_Ioi_of_lt (by norm_num) (by norm_num)
    have : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩
    refine (h2.comp_snd (torus d)).congr ((ae_pos d).mono fun z hz => ?_)
    have h0 : 0 < z.2 + 1 := by have : 0 < z.2 := hz; linarith
    have h3 : 0 ≤ (((1 : ℝ) + z.2) ^ 2)⁻¹ := by positivity
    dsimp only
    rw [Real.norm_of_nonneg h3, Real.rpow_neg h0.le, inv_pow, ← pow_mul, add_comm 1 z.2,
      show (4 : ℝ) = ((2 * 2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine (mass_of_bound hg (Finset.univ : Finset Unit) (F := fun _ z => ((1 + z.2) ^ 2)⁻¹)
    (c := fun _ => (ρ + 1) * |B|) (fun _ _ => h1) (fun _ _ => by positivity) fun z hz => ?_).1
  have hz' : (0 : ℝ) < z.2 := hz
  have h0 : (0 : ℝ) < 1 + z.2 := by linarith
  have h4 (j : ℕ) (hj : j ∈ Finset.range (ρ + 1)) : ‖iteratedFDeriv ℝ j g z‖ ≤ |B| * ((1 + z.2) ^ (b + 2))⁻¹ :=
    (hB z hz'.le j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans
      (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity))
  have h5 : size ρ g z ≤ (ρ + 1) * (|B| * ((1 + z.2) ^ (b + 2))⁻¹) := by
    refine (Finset.sum_le_sum h4).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans (le_of_eq ?_)
  simp only [Finset.univ_unique, Finset.sum_singleton]
  rw [pow_add]
  field_simp

/-- The right side of the estimate, with the weights `(1+t)^b`. -/
private def total (σ a r : ℕ) (T : ℝ) (G : Fin d → LiftFunction d m) : ℝ :=
  ∑ b ∈ Finset.range (a + 1), T ^ (a - b) * ∑ i, mass b (r + (a - b) * σ) (G i)

private theorem masses_nonneg (b ρ : ℕ) (G : Fin d → LiftFunction d m) : 0 ≤ ∑ i, mass b ρ (G i) :=
  Finset.sum_nonneg fun _ _ => mass_nonneg _ _ _

private theorem total_succ (σ n r : ℕ) (T : ℝ) (G : Fin d → LiftFunction d m) :
    total σ (n + 1) r T G = T * total σ n (r + σ) T G + ∑ i, mass (n + 1) r (G i) := by
  unfold total
  rw [Finset.sum_range_succ, Finset.mul_sum (Finset.range (n + 1)) _ T]
  congr 1
  · refine Finset.sum_congr rfl fun b hb => ?_
    have hb' : b ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have h1 : n + 1 - b = n - b + 1 := by omega
    have h2 : r + (n + 1 - b) * σ = r + σ + (n - b) * σ := by rw [h1]; ring
    rw [h2, h1, pow_succ]
    ring
  · simp

private theorem last_le_total (σ n r : ℕ) {T : ℝ} (hT : 0 ≤ T) (G : Fin d → LiftFunction d m) :
    ∑ i, mass n r (G i) ≤ total σ n r T G := by
  have h := Finset.single_le_sum (f := fun b => T ^ (n - b) * ∑ i, mass b (r + (n - b) * σ) (G i))
    (fun b _ => mul_nonneg (pow_nonneg hT _) (masses_nonneg _ _ G)) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  simpa [total] using h

/-- Induction over the power of the depth, for all numbers of derivatives. -/
private theorem induct (ell : ℝ) (hd : 2 ≤ d) (hell : 0 < ell) (σ a : ℕ) : ∀ r : ℕ, ∃ k : ℕ, ∀ M₀ H : ℝ, 0 ≤ M₀ →
    1 ≤ H → ∃ C : ℝ, 0 < C ∧ ∀ A : Coeff d m, Elliptic ell A → SmoothCoefficients A → CoefficientBound k M₀ A →
    ∀ (ν : Point d) (T : ℝ), ‖ν‖ = 1 → 1 ≤ T → ModeGap H σ ν T →
    ∀ (G : Fin d → LiftFunction d m) (W : LiftFunction d m), (∀ i, Near (G i)) →
      (∀ i b ρ, MemLp (weighted b ρ (G i)) 2 (cylinderMeasure d)) → HalfSolution A ν 0 G W →
      (∀ i ρ, MemLp (weighted a ρ (phaseD ν i W)) 2 (cylinderMeasure d)) ∧
        ∑ i, mass a r (phaseD ν i W) ≤ C * total σ a r T G := by
  induction a with
  | zero =>
    intro r
    obtain ⟨k, hk⟩ := unweighted (d := d) (m := m) ell hd hell r
    refine ⟨k, fun M₀ H hM _ => ?_⟩
    obtain ⟨C, hC, h⟩ := hk M₀ hM
    refine ⟨(d + 1) * C, by positivity, fun A hE hA hb ν T hν hT _ G W hG hGm hW => ?_⟩
    obtain ⟨h1, h2⟩ := h A hE hA hb ν hν G W (flux_data hG fun i ρ => hGm i 0 ρ) hW
    refine ⟨h1, (Finset.sum_le_sum fun i _ => h2 i).trans ?_⟩
    have h3 : total σ 0 r T G = ∑ i, mass 0 r (G i) := by simp [total]
    have h4 := masses_nonneg 0 r G
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h3, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  | succ n ih =>
    intro r
    obtain ⟨k₁, h₁⟩ := ih (r + σ)
    obtain ⟨k₂, h₂⟩ := step (d := d) (m := m) ell hd hell σ n r
    refine ⟨max k₁ k₂, fun M₀ H hM hH => ?_⟩
    obtain ⟨C₁, hC₁, h₁⟩ := h₁ M₀ H hM hH
    obtain ⟨C₂, hC₂, h₂⟩ := h₂ M₀ H hM hH
    refine ⟨(d + 1) * (C₂ * (C₁ + 1)), by positivity, fun A hE hA hb ν T hν hT gap G W hG hGm hW => ?_⟩
    obtain ⟨h3, h4⟩ := h₁ A hE hA (fun j hj => hb j (hj.trans (le_max_left _ _))) ν T hν hT gap G W hG hGm hW
    refine ⟨fun i ρ => ?_, ?_⟩
    · obtain ⟨k', h'⟩ := step (d := d) (m := m) ell hd hell σ n ρ
      obtain ⟨M, hM', hb'⟩ := finiteCoefficient hA k'
      obtain ⟨C', -, h'⟩ := h' M H hM' hH
      exact (h' A hE hA hb' ν T hν hT gap G W hG hGm hW h3 i).1
    · have h5 := h₂ A hE hA (fun j hj => hb j (hj.trans (le_max_right _ _))) ν T hν hT gap G W hG hGm hW h3
      have hT0 : 0 ≤ T := by linarith
      have h6 := last_le_total σ n (r + σ) hT0 G
      have h7 : 0 ≤ total σ n (r + σ) T G := (masses_nonneg _ _ G).trans h6
      have h8 := masses_nonneg (n + 1) r G
      have h9 : 0 ≤ T * total σ n (r + σ) T G := mul_nonneg hT0 h7
      have h10 : ∑ i, mass (n + 1) r (G i) + T * (∑ i, mass n (r + σ) (phaseD ν i W) + ∑ i, mass n (r + σ) (G i)) ≤
          (C₁ + 1) * total σ (n + 1) r T G := by
        rw [total_succ]
        have h11 := mul_le_mul_of_nonneg_left (add_le_add h4 h6) hT0
        have h12 := mul_nonneg hC₁.le h8
        linarith
      refine (Finset.sum_le_sum fun i _ => (h5 i).2.trans (mul_le_mul_of_nonneg_left h10 hC₂.le)).trans ?_
      have h13 : 0 ≤ total σ (n + 1) r T G := by rw [total_succ]; positivity
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-! ## The norms of the statement -/

private theorem momentNorm_nonneg (a r : ℕ) (F : Fin d → LiftFunction d m) : 0 ≤ momentNorm a r F :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => lpNorm_nonneg

private theorem momentNorm_mono (a : ℕ) {r r' : ℕ} (h : r ≤ r') (F : Fin d → LiftFunction d m) :
    momentNorm a r F ≤ momentNorm a r' F :=
  Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    fun _ _ _ => lpNorm_nonneg

private theorem momentNorm_le {F : Fin d → LiftFunction d m} (hF : ∀ i, Near (F i)) (a r : ℕ)
    (h : ∀ i, MemLp (weighted a r (F i)) 2 (cylinderMeasure d)) :
    momentNorm a r F ≤ (r + 1) * ∑ i, mass a r (F i) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => (Finset.sum_le_sum fun j hj => (moment_le_mass (hF i) (le_refl a)
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) (h i)).2).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

private theorem total_le (σ a r : ℕ) {T : ℝ} (hT : 1 ≤ T) {G : Fin d → LiftFunction d m} (hG : ∀ i, Near (G i))
    (h : ∀ i b ρ, MemLp (weighted b ρ (G i)) 2 (cylinderMeasure d)) :
    total σ a r T G ≤ (a + 1) * (2 ^ a * (a + 1)) *
      ∑ b ∈ Finset.range (a + 1), T ^ (a - b) * momentNorm b (r + (a - b) * σ) G := by
  have hT0 : 0 ≤ T := by linarith
  let S : ℝ := ∑ b ∈ Finset.range (a + 1), T ^ (a - b) * momentNorm b (r + (a - b) * σ) G
  have hS : 0 ≤ S := Finset.sum_nonneg fun b _ => mul_nonneg (pow_nonneg hT0 _) (momentNorm_nonneg _ _ _)
  -- a smaller power of the depth is allowed with a larger power of `T`
  have h1 (b c : ℕ) (hb : b ≤ a) (hc : c ≤ b) : T ^ (a - b) * momentNorm c (r + (a - b) * σ) G ≤ S :=
    calc T ^ (a - b) * momentNorm c (r + (a - b) * σ) G
        ≤ T ^ (a - c) * momentNorm c (r + (a - c) * σ) G :=
          mul_le_mul (pow_le_pow_right₀ hT (by omega))
            (momentNorm_mono c (Nat.add_le_add_left (Nat.mul_le_mul_right σ (by omega)) r) G)
            (momentNorm_nonneg _ _ _) (pow_nonneg hT0 _)
      _ ≤ S := Finset.single_le_sum (f := fun b => T ^ (a - b) * momentNorm b (r + (a - b) * σ) G)
          (fun b _ => mul_nonneg (pow_nonneg hT0 _) (momentNorm_nonneg _ _ _)) (Finset.mem_range.mpr (by omega))
  have h2 (b : ℕ) (hb : b ∈ Finset.range (a + 1)) :
      T ^ (a - b) * ∑ i, mass b (r + (a - b) * σ) (G i) ≤ 2 ^ a * (a + 1) * S := by
    have hb' : b ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have h3 : ∑ i, mass b (r + (a - b) * σ) (G i) ≤
        2 ^ b * ∑ c ∈ Finset.range (b + 1), momentNorm c (r + (a - b) * σ) G := by
      unfold momentNorm
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => (mass_le_moments (hG i) b _ fun c _ j hj =>
        (moment_le_mass (hG i) (le_refl c) hj (h i c _)).1).2
    calc T ^ (a - b) * ∑ i, mass b (r + (a - b) * σ) (G i)
        ≤ T ^ (a - b) * (2 ^ b * ∑ c ∈ Finset.range (b + 1), momentNorm c (r + (a - b) * σ) G) :=
          mul_le_mul_of_nonneg_left h3 (pow_nonneg hT0 _)
      _ = 2 ^ b * ∑ c ∈ Finset.range (b + 1), T ^ (a - b) * momentNorm c (r + (a - b) * σ) G := by
          rw [← Finset.mul_sum]
          ring
      _ ≤ 2 ^ b * ∑ _c ∈ Finset.range (b + 1), S := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c hc =>
          h1 b c hb' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc))) (by positivity)
      _ = 2 ^ b * (b + 1) * S := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ 2 ^ a * (a + 1) * S := by
          have h4 : (2 : ℝ) ^ b ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) hb'
          have h5 : (b : ℝ) ≤ a := by exact_mod_cast hb'
          gcongr
  refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

end BoundaryLayers.WeightedEnergy

namespace BoundaryLayers

open WeightedEnergy

/-- The energy estimate with powers of the depth. Expansion paper, Lemma 6.3, (6.5). -/
public theorem Expansion.WeightedEnergy.proof : Expansion.WeightedEnergy.Stmt := by
  intro d m ell hd hell σ a r
  obtain ⟨k, hk⟩ := induct (d := d) (m := m) ell hd hell σ a r
  refine ⟨k, fun M₀ H hM hH => ?_⟩
  obtain ⟨C, hC, h⟩ := hk M₀ H hM hH
  refine ⟨(r + 1) * (C * ((a + 1) * (2 ^ a * (a + 1)))), by positivity,
    fun A hE hA hb ν T hν hT gap G W hG hr hW => ?_⟩
  have nG (i : Fin d) : Near (G i) := ⟨(hG i).1, (hG i).2.1⟩
  have mG (i : Fin d) (b ρ : ℕ) := rapid_weighted (nG i) (hr i) b ρ
  have nE (i : Fin d) : Near (phaseD ν i W) := Near.phaseD (W := W) ⟨hW.smooth, hW.periodic⟩ ν i
  obtain ⟨h1, h2⟩ := h A hE hA hb ν T hν hT gap G W nG mG hW
  refine ⟨fun i j => (moment_le_mass (nE i) (le_refl a) (le_refl j) (h1 i j)).1, ?_⟩
  refine (momentNorm_le nE a r fun i => h1 i r).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left (total_le σ a r hT nG mG) hC.le))
    (by positivity)

end BoundaryLayers
