/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Order.Interfaces
import BoundaryLayers.Proofs.Regularity.Order.Tables
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Kernel operations. -/

open Set
open scoped ContDiff

noncomputable section

namespace BoundaryLayers.Order

variable {D : ℕ}

abbrev Frame (D : ℕ) :=
  (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)

def Expansion {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (C : ℕ → ℕ → ℝ) (e : Frame D) (K : Point (D + 1) → Point (D + 1) → W) : Prop :=
  ∃ K₀ B, KernelSeries C e K₀ B K

theorem series_mono {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {C C' : ℕ → ℕ → ℝ} {e : Frame D} {K : Point (D + 1) → Point (D + 1) → W}
    (hK : Expansion C e K) (hC : ∀ j N, C j N ≤ C' j N) : Expansion C' e K := by
  obtain ⟨K₀, B, h⟩ := hK
  exact ⟨K₀, B, ⟨h.smooth, fun j z hz => (h.bound j z hz).trans (hC j 0), h.periodic,
    h.profile, fun k hk j N z hz => (h.profile_bound k hk j N z hz).trans
      (mul_le_mul_of_nonneg_right (hC j N) (inv_nonneg.mpr (by positivity))),
    h.profile_periodic, h.support, h.hasSum⟩⟩

theorem series_add (D : ℕ) {G : ℕ → ℝ} (h : KernelAlgebraAt D G) (C C' : ℕ → ℕ → ℝ) :
    ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      (e : Frame D), IsFrame e →
      ∀ K K' : Point (D+1) → Point (D+1) → W, Expansion C e K → Expansion C' e K' →
          Expansion (algebraTable G C C' (fun _ => 0)) e (fun x y => K x y + K' x y) := by
  intro W _ _ _ e he K K' hK hK'
  obtain ⟨K₀, P, hK⟩ := hK
  obtain ⟨K₀', P', hK'⟩ := hK'
  exact (h C C' (fun _ => 0) W W e he).1 K K' K₀ K₀' P P' hK hK'

theorem series_smooth (D : ℕ) {G : ℕ → ℝ} (h : KernelAlgebraAt D G) (c : ℕ → ℝ) :
    ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      (e : Frame D), IsFrame e → ∀ a : Point (D+1) × Point (D+1) → W,
      ContDiffOn ℝ ∞ a (shell (D+1) ×ˢ univ) →
      (∀ j, ∀ z ∈ shell (D+1) ×ˢ univ, ‖iteratedFDeriv ℝ j a z‖ ≤ c j) →
      (∀ x, Periodic fun y => a (x, y)) → Expansion (algebraTable G (fun _ _ => 0) (fun _ _ => 0) c) e (fun x y =>
          a (x, y)) := by
  exact fun {W} _ _ _ e he => (h (fun _ _ => 0) (fun _ _ => 0) c W W e he).2.2

theorem series_map (D : ℕ) {G : ℕ → ℝ} (h : KernelAlgebraAt D G)
    (C : ℕ → ℕ → ℝ) (c : ℕ → ℝ) :
    ∀ {W W' : Type}
      [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      [NormedAddCommGroup W'] [NormedSpace ℝ W'] [CompleteSpace W']
      (e : Frame D), IsFrame e → ∀ a : Point (D+1) × Point (D+1) → W →L[ℝ] W',
      ContDiffOn ℝ ∞ a (shell (D+1) ×ˢ univ) →
      (∀ j, ∀ z ∈ shell (D+1) ×ˢ univ, ‖iteratedFDeriv ℝ j a z‖ ≤ c j) →
      (∀ x, Periodic fun y => a (x, y)) →
      ∀ K, Expansion C e K → Expansion (algebraTable G C (fun _ _ => 0) c) e (fun x y => a (x, y) (K x y)) := by
  intro W W' _ _ _ _ _ _ e he a ha hb hp K hK
  obtain ⟨K₀, P, hK⟩ := hK
  exact (h C (fun _ _ => 0) c W W' e he).2.1 a K K₀ P ha hb hp hK

theorem series_smul (D : ℕ) {G : ℕ → ℝ} (h : KernelAlgebraAt D G)
    (C : ℕ → ℕ → ℝ) (c : ℕ → ℝ) :
    ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      (e : Frame D), IsFrame e → ∀ a : Point (D+1) × Point (D+1) → ℝ,
      ContDiffOn ℝ ∞ a (shell (D+1) ×ˢ univ) →
      (∀ j, ∀ z ∈ shell (D+1) ×ˢ univ, ‖iteratedFDeriv ℝ j a z‖ ≤ c j) →
      (∀ x, Periodic fun y => a (x, y)) → ∀ K : Point (D+1) → Point (D+1) → W, Expansion C e K →
        Expansion (algebraTable G C (fun _ _ => 0) c) e (fun x y => a (x, y) • K x y) := by
  intro W _ _ _ e he a ha hb hp K hK
  let L : ℝ →L[ℝ] W →L[ℝ] W := ContinuousLinearMap.lsmul ℝ ℝ
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_lsmul_le
  have hOpen : IsOpen (shell (D+1) ×ˢ (univ : Set (Point (D+1)))) :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).prod isOpen_univ
  refine series_map D h C c e he (fun z => L (a z)) (L.contDiff.comp_contDiffOn ha) (fun j z hz => ?_)
    (fun x y p => congrArg L (hp x y p)) K hK
  have h := L.norm_iteratedFDeriv_comp_left (n := j)
    (ha.contDiffAt (hOpen.mem_nhds hz)) (by simp)
  exact h.trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans (hb j z hz))

theorem series_sum (D : ℕ) {G : ℕ → ℝ} (h : KernelAlgebraAt D G)
    (C : ℕ → ℕ → ℝ) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (e : Frame D) (he : IsFrame e) {ι : Type} (s : Finset ι)
    (K : ι → Point (D + 1) → Point (D + 1) → W) (hK : ∀ i ∈ s, Expansion C e (K i)) :
    Expansion (fun j N => (s.card : ℝ) * |C j N|) e (fun x y => ∑ i ∈ s, K i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz : algebraTable G (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) = fun _ _ => 0 := by
      funext j N
      simp [algebraTable]
    have hh := series_smooth D h (fun _ => 0) e he (fun _ => (0 : W))
      contDiffOn_const (fun j z _ => by simp) (fun _ _ _ => rfl)
    rw [hz] at hh
    simpa using hh
  | insert i s hi ih =>
    have hs := ih (fun k hk => hK k (Finset.mem_insert_of_mem hk))
    have hsum := series_add D h C _ e he _ _ (hK i (Finset.mem_insert_self ..)) hs
    simp only [Finset.sum_insert hi]
    refine series_mono hsum fun j N => ?_
    have han : 0 ≤ (s.card : ℝ) * |C j N| :=
      mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
    simp only [algebraTable, abs_zero, Finset.sum_const_zero, mul_zero, zero_mul,
      add_zero, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, abs_of_nonneg han]
    exact le_of_eq (by ring)

end BoundaryLayers.Order
