/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.JetCalculus.Basic
public import BoundaryLayers.Defs.Expansion.LayerStep
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Products: bilinear maps, scalar multiples and the action of a coefficient, for `JetBound` and `SmoothNear`.
Expansion paper, Section 4.1. -/

public section

open Set Filter
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers

variable {V E F G H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A continuous linear map applied to the values keeps smoothness near a set. -/
theorem SmoothNear.clm_comp {S : Set E} {u : E → F} (su : SmoothNear S u) (Λ : F →L[ℝ] G) :
    SmoothNear S (fun z => Λ (u z)) := by
  obtain ⟨U, hU, hSU, h⟩ := su
  exact ⟨U, hU, hSU, Λ.contDiff.comp_contDiffOn h⟩

/-- A continuous bilinear expression of functions smooth near a set is smooth near it. -/
theorem SmoothNear.bilinear {S : Set E} {u : E → F} {v : E → G} (su : SmoothNear S u) (sv : SmoothNear S v)
    (P : F →L[ℝ] G →L[ℝ] H) : SmoothNear S (fun z => P (u z) (v z)) := by
  obtain ⟨U, hU, hSU, hu⟩ := su
  obtain ⟨U', hU', hSU', hv⟩ := sv
  refine ⟨U ∩ U', hU.inter hU', subset_inter hSU hSU', ?_⟩
  exact (P.contDiff.comp_contDiffOn (hu.mono inter_subset_left)).clm_apply (hv.mono inter_subset_right)

/-- A finite sum of functions smooth near a set is smooth near it. -/
theorem SmoothNear.finset_sum {ι : Type*} {S : Set E} (s : Finset ι) {f : ι → E → F}
    (sf : ∀ k ∈ s, SmoothNear S (f k)) : SmoothNear S (fun z => ∑ k ∈ s, f k z) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨univ, isOpen_univ, subset_univ _, by simpa using contDiffOn_const⟩
  | insert a t ha ih =>
    obtain ⟨U, hU, hSU, hu⟩ := sf a (Finset.mem_insert_self _ _)
    obtain ⟨U', hU', hSU', hv⟩ := ih fun k hk => sf k (Finset.mem_insert_of_mem hk)
    refine ⟨U ∩ U', hU.inter hU', subset_inter hSU hSU', ?_⟩
    simp only [Finset.sum_insert ha]
    exact (hu.mono inter_subset_left).add (hv.mono inter_subset_right)

namespace JetBound

variable {L : V →L[ℝ] E} {r : ℕ} {S : Set E} {Bu Bv : E → ℝ}

/-- A continuous bilinear expression: the bounds are multiplied, with the factor `2 ^ r * ‖P‖`. -/
theorem bilinear {u : E → F} {v : E → G} (hu : JetBound L r S Bu u) (hv : JetBound L r S Bv v)
    (su : SmoothNear S u) (sv : SmoothNear S v) (P : F →L[ℝ] G →L[ℝ] H) :
    JetBound L r S (fun z => 2 ^ r * ‖P‖ * Bu z * Bv z) (fun z => P (u z) (v z)) := by
  intro i hi z hz
  have hBu : 0 ≤ Bu z := hu.nonneg hz
  have hBv : 0 ≤ Bv z := hv.nonneg hz
  have hP : SmoothNear S (fun z => P (u z) (v z)) := su.bilinear sv P
  rw [norm_iteratedFDeriv_comp_eq (hP.contDiffAt_infty hz) L i]
  obtain ⟨U, hU, hSU, hcu⟩ := su
  obtain ⟨U', hU', hSU', hcv⟩ := sv
  set s : Set V := (fun h => z + L h) ⁻¹' (U ∩ U') with hs
  have hsopen : IsOpen s := (hU.inter hU').preimage (continuous_const.add L.continuous)
  have h0 : (0 : V) ∈ s := by simpa [hs] using And.intro (hSU hz) (hSU' hz)
  have haff : ContDiff ℝ ∞ (fun h => z + L h) := contDiff_const.add L.contDiff
  have hf : ContDiffOn ℝ ∞ (fun h => u (z + L h)) s :=
    hcu.comp haff.contDiffOn fun h hh => hh.1
  have hg : ContDiffOn ℝ ∞ (fun h => v (z + L h)) s :=
    hcv.comp haff.contDiffOn fun h hh => hh.2
  have key := P.norm_iteratedFDerivWithin_le_of_bilinear hf hg hsopen.uniqueDiffOn h0
    (n := i) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen i hsopen h0] at key
  refine key.trans ?_
  have hterm : ∀ k ∈ Finset.range (i + 1), (i.choose k : ℝ) *
      ‖iteratedFDerivWithin ℝ k (fun h => u (z + L h)) s 0‖ *
      ‖iteratedFDerivWithin ℝ (i - k) (fun h => v (z + L h)) s 0‖ ≤ (i.choose k : ℝ) * (Bu z * Bv z) := by
    intro k hk
    have hk' : k ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have e1 : ‖iteratedFDerivWithin ℝ k (fun h => u (z + L h)) s 0‖ ≤ Bu z := by
      rw [iteratedFDerivWithin_of_isOpen k hsopen h0,
        ← norm_iteratedFDeriv_comp_eq (hcu.contDiffAt (hU.mem_nhds (hSU hz))) L k]
      exact hu k (hk'.trans hi) z hz
    have e2 : ‖iteratedFDerivWithin ℝ (i - k) (fun h => v (z + L h)) s 0‖ ≤ Bv z := by
      rw [iteratedFDerivWithin_of_isOpen (i - k) hsopen h0,
        ← norm_iteratedFDeriv_comp_eq (hcv.contDiffAt (hU'.mem_nhds (hSU' hz))) L (i - k)]
      exact hv (i - k) ((Nat.sub_le _ _).trans hi) z hz
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul e1 e2 (norm_nonneg _) hBu) (Nat.cast_nonneg _)
  have hsum : ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) = 2 ^ i := by
    exact_mod_cast Nat.sum_range_choose i
  calc ‖P‖ * _ ≤ ‖P‖ * ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * (Bu z * Bv z) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (norm_nonneg P)
    _ = 2 ^ i * ‖P‖ * Bu z * Bv z := by
        rw [← Finset.sum_mul, hsum]
        ring
    _ ≤ 2 ^ r * ‖P‖ * Bu z * Bv z := by
        gcongr
        norm_num

/-- A scalar function times a vector function. -/
theorem smul {a : E → ℝ} {u : E → F} (ha : JetBound L r S Bu a) (hu : JetBound L r S Bv u)
    (sa : SmoothNear S a) (su : SmoothNear S u) :
    JetBound L r S (fun z => 2 ^ r * Bu z * Bv z) (fun z => a z • u z) := by
  refine (ha.bilinear hu sa su (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)).mono fun z hz => ?_
  have h1 : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)‖ ≤ 1 := ContinuousLinearMap.opNorm_lsmul_le
  have hBu : 0 ≤ Bu z := ha.nonneg hz
  have hBv : 0 ≤ Bv z := hu.nonneg hz
  have : (2 : ℝ) ^ r * ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)‖ ≤ 2 ^ r :=
    mul_le_of_le_one_right (by positivity) h1
  gcongr

/-- A product of scalar functions. -/
theorem mul {a b : E → ℝ} (ha : JetBound L r S Bu a) (hb : JetBound L r S Bv b)
    (sa : SmoothNear S a) (sb : SmoothNear S b) :
    JetBound L r S (fun z => 2 ^ r * Bu z * Bv z) (fun z => a z * b z) :=
  ha.smul hb sa sb

/-- The action of a coefficient on a gradient, from bounds of all entries and of all rows of the gradient. -/
theorem act {d m : ℕ} {A : E → Tensor d m} {Gr : Fin d → E → Value m} {Ba Bg : E → ℝ}
    (hA : ∀ i j α β, JetBound L r S Ba (fun z => A z i j α β)) (hG : ∀ j, JetBound L r S Bg (Gr j))
    (sA : ∀ i j α β, SmoothNear S (fun z => A z i j α β)) (sG : ∀ j, SmoothNear S (Gr j)) (i : Fin d) :
    JetBound L r S (fun z => 2 ^ r * d * m ^ 2 * Ba z * Bg z)
      (fun z => BoundaryLayers.act (A z) (fun j => Gr j z) i) := by
  classical
  set Q : Fin m → Fin m → Value m →L[ℝ] Value m := fun α β =>
    (EuclideanSpace.proj (𝕜 := ℝ) β).smulRight (EuclideanSpace.single α (1 : ℝ)) with hQ
  have hQn : ∀ α β, ‖Q α β‖ ≤ 1 := by
    intro α β
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g => ?_
    simp only [hQ, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, norm_smul, PiLp.norm_single,
      norm_one, mul_one, one_mul]
    exact PiLp.norm_apply_le g β
  have e : (fun z => BoundaryLayers.act (A z) (fun j => Gr j z) i) =
      fun z => ∑ t : Fin m × Fin d × Fin m, A z i t.2.1 t.1 t.2.2 • Q t.1 t.2.2 (Gr t.2.1 z) := by
    funext z
    ext γ
    simp [BoundaryLayers.act, vec, hQ, Fintype.sum_prod_type, Pi.single_apply]
  have hterm : ∀ t : Fin m × Fin d × Fin m, JetBound L r S (fun z => 2 ^ r * Ba z * Bg z)
      (fun z => A z i t.2.1 t.1 t.2.2 • Q t.1 t.2.2 (Gr t.2.1 z)) := by
    intro t
    refine (hA i t.2.1 t.1 t.2.2).smul (((hG t.2.1).clm_comp (sG t.2.1) (Q t.1 t.2.2)).mono
      fun z hz => ?_) (sA _ _ _ _) ((sG t.2.1).clm_comp _)
    exact mul_le_of_le_one_left ((hG t.2.1).nonneg hz) (hQn _ _)
  rw [e]
  refine (finset_sum Finset.univ (fun t _ => hterm t) (fun t _ => ?_)).mono fun z _ => le_of_eq ?_
  · exact (sA i t.2.1 t.1 t.2.2).bilinear ((sG t.2.1).clm_comp (Q t.1 t.2.2))
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Value m →L[ℝ] Value m)
  · rw [Finset.sum_const, Finset.card_univ]
    simp only [Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    ring

end JetBound

end BoundaryLayers
