/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Abstract
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Calculus of functions whose derivatives through a fixed order are bounded by one power of `K`
(used for the quantitative continuation). -/

@[expose] public section

open Set
open scoped ContDiff

namespace BoundaryLayers.RegContinuation

variable {E V W X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup X]
  [NormedSpace ℝ X]

/-- `f` is `C^n` on `S`, with all derivatives of order at most `n` bounded by `K ^ c`. -/
def Bd (S : Set E) (K : ℝ) (n c : ℕ) (f : E → V) : Prop :=
  ContDiffOn ℝ n f S ∧ ∀ j ≤ n, ∀ x ∈ S, ‖iteratedFDeriv ℝ j f x‖ ≤ K ^ c

variable {S : Set E} {K : ℝ} {n c c₁ c₂ : ℕ}

theorem Bd.mono {n' c' : ℕ} {f : E → V} (h : Bd S K n c f) (hK : 1 ≤ K)
    (hn : n' ≤ n) (hc : c ≤ c') :
    Bd S K n' c' f :=
  ⟨h.1.of_le (by exact_mod_cast hn), fun j hj x hx =>
    (h.2 j (hj.trans hn) x hx).trans (pow_le_pow_right₀ hK hc)⟩

theorem Bd.of_powerBound {e : ℕ → ℕ} {f : E → V} {S' : Set E} (h : PowerBound S' K e f)
    (hS : S ⊆ S') (hK : 1 ≤ K) (he : ∀ j ≤ n, e j ≤ c) : Bd S K n c f :=
  ⟨(h.1.mono hS).of_le (by exact_mod_cast le_top), fun j hj x hx =>
    (h.2 j x (hS hx)).trans (pow_le_pow_right₀ hK (he j hj))⟩

theorem Bd.congr {f g : E → V} (h : Bd S K n c f) (hS : IsOpen S) (hfg : EqOn g f S) :
    Bd S K n c g := by
  refine ⟨h.1.congr hfg, fun j hj x hx => ?_⟩
  have he : g =ᶠ[nhds x] f := Filter.eventuallyEq_of_mem (hS.mem_nhds hx) hfg
  rw [(he.iteratedFDeriv ℝ j).self_of_nhds]
  exact h.2 j hj x hx

theorem Bd.add {f g : E → V} (hf : Bd S K n c₁ f) (hg : Bd S K n c₂ g) (hS : IsOpen S) (hK : 2 ≤ K)
    (h₁ : c₁ < c) (h₂ : c₂ < c) : Bd S K n c (fun x => f x + g x) := by
  refine ⟨hf.1.add hg.1, fun j hj x hx => ?_⟩
  have hj' : (j : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast hj
  have hfa := (hf.1.contDiffAt (hS.mem_nhds hx)).of_le hj'
  have hga := (hg.1.contDiffAt (hS.mem_nhds hx)).of_le hj'
  rw [fun_iteratedFDeriv_add_apply hfa hga]
  have hK1 : (1 : ℝ) ≤ K := by linarith
  have a : K ^ c₁ ≤ K ^ (c - 1) := pow_le_pow_right₀ hK1 (by omega)
  have b : K ^ c₂ ≤ K ^ (c - 1) := pow_le_pow_right₀ hK1 (by omega)
  have hc : K ^ c = K ^ (c - 1) * K := by
    rw [← pow_succ]
    congr 1
    omega
  have hp : (0 : ℝ) ≤ K ^ (c - 1) := by positivity
  calc ‖iteratedFDeriv ℝ j f x + iteratedFDeriv ℝ j g x‖
      ≤ ‖iteratedFDeriv ℝ j f x‖ + ‖iteratedFDeriv ℝ j g x‖ := norm_add_le _ _
    _ ≤ K ^ (c - 1) + K ^ (c - 1) :=
        add_le_add ((hf.2 j hj x hx).trans a) ((hg.2 j hj x hx).trans b)
    _ = K ^ (c - 1) * 2 := by ring
    _ ≤ K ^ c := by rw [hc]; exact mul_le_mul_of_nonneg_left hK hp

theorem Bd.neg {f : E → V} (hf : Bd S K n c f) : Bd S K n c (fun x => -f x) := by
  refine ⟨hf.1.neg, fun j hj x hx => ?_⟩
  rw [show (fun x => -f x) = -f from rfl, iteratedFDeriv_neg_apply, norm_neg]
  exact hf.2 j hj x hx

theorem Bd.bilin {f : E → V} {g : E → W} (B : V →L[ℝ] W →L[ℝ] X) (hB : ‖B‖ ≤ 1)
    (hf : Bd S K n c₁ f) (hg : Bd S K n c₂ g) (hS : IsOpen S) (hK : 2 ≤ K) (hc : c₁ + c₂ + n ≤ c) :
    Bd S K n c (fun x => B (f x) (g x)) := by
  have hK1 : (1 : ℝ) ≤ K := by linarith
  refine ⟨(B.contDiff.comp_contDiffOn hf.1).clm_apply hg.1, fun j hj x hx => ?_⟩
  have hj' : (j : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast hj
  have hb := B.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one hf.1 hg.1 hS.uniqueDiffOn hx
    hj' hB
  rw [iteratedFDerivWithin_of_isOpen j hS hx] at hb
  refine hb.trans ?_
  have hs : ∀ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f S x‖ * ‖iteratedFDerivWithin ℝ (j - i) g S x‖
        ≤ (j.choose i : ℝ) * (K ^ c₁ * K ^ c₂) := by
    intro i hi
    have hij : i ≤ j := by simpa [Nat.lt_succ_iff] using hi
    rw [iteratedFDerivWithin_of_isOpen i hS hx, iteratedFDerivWithin_of_isOpen (j - i) hS hx,
      mul_assoc]
    gcongr
    · exact hf.2 i (hij.trans hj) x hx
    · exact hg.2 (j - i) ((Nat.sub_le _ _).trans hj) x hx
  refine (Finset.sum_le_sum hs).trans ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
  calc (2 : ℝ) ^ j * (K ^ c₁ * K ^ c₂) ≤ K ^ n * (K ^ c₁ * K ^ c₂) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact (pow_le_pow_left₀ (by norm_num) hK j).trans (pow_le_pow_right₀ hK1 hj)
    _ = K ^ (c₁ + c₂ + n) := by rw [pow_add, pow_add]; ring
    _ ≤ K ^ c := pow_le_pow_right₀ hK1 hc

theorem Bd.fderiv {f : E → V} (hf : Bd S K (n + 1) c f) (hS : IsOpen S) :
    Bd S K n c (fderiv ℝ f) := by
  refine ⟨?_, fun j hj x hx => ?_⟩
  · have h := hf.1
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hS] at h
    exact h.2.2
  · rw [norm_iteratedFDeriv_fderiv]
    exact hf.2 (j + 1) (by omega) x hx

theorem Bd.of_fderiv {f : E → V} (h0 : ∀ x ∈ S, ‖f x‖ ≤ K ^ c) (hd : DifferentiableOn ℝ f S)
    (h : Bd S K n c (_root_.fderiv ℝ f)) (hS : IsOpen S) : Bd S K (n + 1) c f := by
  refine ⟨?_, fun j hj x hx => ?_⟩
  · rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hS]
    exact ⟨hd, by simp, h.1⟩
  · cases j with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact h0 x hx
    | succ i =>
      rw [← norm_iteratedFDeriv_fderiv]
      exact h.2 i (by omega) x hx

end BoundaryLayers.RegContinuation
