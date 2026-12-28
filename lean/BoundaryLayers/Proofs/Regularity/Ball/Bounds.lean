/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Layer.Family
public import Mathlib.Analysis.InnerProductSpace.Calculus
import all BoundaryLayers.Proofs.Regularity.Layer.Family
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Polynomial bounds. -/

open Set ContinuousLinearMap
open scoped ContDiff

namespace BoundaryLayers.Ball

variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {S T : Set E} {K : ℝ} {a b : ℕ → ℕ}

public theorem pb_subset {f : E → V} (h : PowerBound T K a f) (hST : S ⊆ T) :
    PowerBound S K a f := ⟨h.1.mono hST, fun j x hx => h.2 j x (hST hx)⟩

public theorem pb_changeBase {f : E → V} (h : PowerBound S K a f) {K' : ℝ}
    (hK : 0 ≤ K) (hKK' : K ≤ K') : PowerBound S K' a f :=
  ⟨h.1, fun j x hx => (h.2 j x hx).trans (pow_le_pow_left₀ hK hKK' _)⟩

public theorem pb_powerBase {f : E → V} {c : ℕ} (h : PowerBound S (K ^ c) a f) :
    PowerBound S K (fun j => c * a j) f := by
  exact ⟨h.1, fun j x hx => by rw [pow_mul]; exact h.2 j x hx⟩

public theorem pb_on_congr {f g : E → V} (h : PowerBound S K a f) (hS : IsOpen S)
    (he : EqOn f g S) : PowerBound S K a g := by
  refine ⟨h.1.congr fun x hx => (he hx).symm, fun j x hx => ?_⟩
  have hfg : f =ᶠ[nhds x] g := Filter.mem_of_superset (hS.mem_nhds hx) he
  rw [← (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hfg j).eq_of_nhds]
  exact h.2 j x hx

public theorem pb_const_pow {c : ℕ} (v : V) (hK : 0 ≤ K) (hv : ‖v‖ ≤ K ^ c) :
    PowerBound S K (fun _ => c) (fun _ => v) := by
  refine ⟨contDiffOn_const, fun j x _ => ?_⟩
  cases j with
  | zero => rwa [norm_iteratedFDeriv_zero]
  | succ i =>
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i), Pi.zero_apply, norm_zero]
    exact pow_nonneg hK _

public theorem pb_clm_pow {f : E → V} {c : ℕ} (L : V →L[ℝ] W) (hK : 0 ≤ K)
    (hL : ‖L‖ ≤ K ^ c) (hS : IsOpen S) (hf : PowerBound S K a f) :
    PowerBound S K (fun j => c + a j) (fun x => L (f x)) := by
  refine ⟨L.contDiff.comp_contDiffOn hf.1, fun j x hx => ?_⟩
  have h := L.norm_iteratedFDeriv_comp_left (N := ∞) (n := j)
    (hf.1.contDiffAt (hS.mem_nhds hx)) (by exact_mod_cast le_top)
  exact h.trans (by rw [pow_add]; exact mul_le_mul hL (hf.2 j x hx) (norm_nonneg _) (pow_nonneg hK _))

public theorem pb_pi {ι : Type*} [Fintype ι] {f : E → ι → V} (hS : IsOpen S)
    (hK : 0 ≤ K) (h : ∀ i, PowerBound S K a (fun x => f x i)) : PowerBound S K a f := by
  have hs : ContDiffOn ℝ ∞ f S := contDiffOn_pi.mpr fun i => (h i).1
  refine ⟨hs, fun j x hx => ContinuousMultilinearMap.opNorm_le_bound (pow_nonneg hK _) fun z => ?_⟩
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  let P : (ι → V) →L[ℝ] V := ContinuousLinearMap.proj i
  have he := P.iteratedFDeriv_comp_left (hs.contDiffAt (hS.mem_nhds hx))
    (i := j) (by exact_mod_cast le_top)
  change ‖(P.compContinuousMultilinearMap (iteratedFDeriv ℝ j f x)) z‖ ≤ _
  rw [← he]
  exact (ContinuousMultilinearMap.le_opNorm _ z).trans
    (mul_le_mul_of_nonneg_right ((h i).2 j x hx) (by positivity))

public theorem pb_smul {f : E → ℝ} {g : E → V} (hf : PowerBound S K a f) (hg : PowerBound S K b g)
    (hS : IsOpen S) (hK : 2 ≤ K) :
    PowerBound S K (fun j => (∑ i ∈ Finset.range (j + 1), a i) +
      (∑ i ∈ Finset.range (j + 1), b i) + j) (fun x => f x • g x) := by
  let B : ℝ →L[ℝ] V →L[ℝ] V := lsmul ℝ ℝ
  have hB : ‖B‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro r
    rw [one_mul]
    apply opNorm_le_bound _ (norm_nonneg _)
    intro v
    change ‖r • v‖ ≤ ‖r‖ * ‖v‖
    rw [norm_smul]
  exact RegLayer.pb_bilin B hB hf hg hS hK

public theorem pb_comp_contractions
    {X Y X' Y' : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup X'] [NormedSpace ℂ X']
    [NormedAddCommGroup Y'] [NormedSpace ℂ Y']
    (P : Y →L[ℂ] Y') (Q : X' →L[ℂ] X) (hP : ‖P‖ ≤ 1) (hQ : ‖Q‖ ≤ 1)
    {f : E → X →L[ℂ] Y} (hf : PowerBound S K a f) (hS : IsOpen S) :
    PowerBound S K a (fun x => P.comp ((f x).comp Q)) := by
  let A : (X →L[ℂ] Y) →ₗ[ℝ] (X' →L[ℂ] Y') :=
    { toFun := fun f => P.comp (f.comp Q)
      map_add' := fun f g => by ext x; simp
      map_smul' := fun r f => by ext x; simp }
  have hA (f : X →L[ℂ] Y) : ‖A f‖ ≤ 1 * ‖f‖ := by
    change ‖P.comp (f.comp Q)‖ ≤ 1 * ‖f‖
    rw [one_mul]
    exact (opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hP).trans
      ((opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hQ)))
  exact RegLayer.pb_clm (A.mkContinuous 1 hA)
    ((A.mkContinuous_norm_le zero_le_one hA)) hS hf

public theorem compact_pb {f : E → V} (hS : IsOpen S) (hf : ContDiffOn ℝ ∞ f S)
    (hT : IsCompact T) (hTS : T ⊆ S) :
    ∃ a : ℕ → ℕ, ∀ (U : Set E), U ⊆ T → ∀ K : ℝ, 2 ≤ K → PowerBound U K a f := by
  have h (j : ℕ) : ∃ c : ℕ, ∀ x ∈ T, ‖iteratedFDeriv ℝ j f x‖ ≤ (2 : ℝ) ^ c := by
    have hc := (ContinuousOn.continuousOn_iteratedFDeriv hf hS (k := j)
      (by exact_mod_cast le_top)).norm.mono hTS
    obtain ⟨C, hC⟩ := (hT.image_of_continuousOn hc).bddAbove
    obtain ⟨c, hpow⟩ := pow_unbounded_of_one_lt C (show (1 : ℝ) < 2 by norm_num)
    exact ⟨c, fun x hx => (hC ⟨x, hx, rfl⟩).trans hpow.le⟩
  choose a ha using h
  exact ⟨a, fun U hUT K hK => ⟨hf.mono (hUT.trans hTS), fun j x hx =>
    (ha j x (hUT hx)).trans (pow_le_pow_left₀ (by norm_num) hK _)⟩⟩

end BoundaryLayers.Ball
