/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Expansion.Estimates
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Basic rules for `JetBound`: order, sets, bounds, sums and linear changes of variables.
Expansion paper, Section 4.1. -/

public section

open Set Filter
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers

variable {V W E E' F G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ## Smoothness near a set -/

/-- A function which is smooth near a set is smooth at each of its points. -/
theorem SmoothNear.contDiffAt_infty {S : Set E} {u : E → F} (su : SmoothNear S u) {z : E} (hz : z ∈ S) :
    ContDiffAt ℝ ∞ u z := by
  obtain ⟨U, hU, hSU, hu⟩ := su
  exact hu.contDiffAt (hU.mem_nhds (hSU hz))

namespace JetBound

variable {L : V →L[ℝ] E} {r r' : ℕ} {S S' : Set E} {B B' Bu Bv : E → ℝ} {u v : E → F}

/-! ## Order, set and bound -/

/-- A bound of order `r` is a bound of every smaller order. -/
theorem of_le (h : JetBound L r S B u) (hr : r' ≤ r) : JetBound L r' S B u :=
  fun i hi z hz => h i (hi.trans hr) z hz

/-- A bound on a set holds on every subset. -/
theorem mono_set (h : JetBound L r S B u) (hS : S' ⊆ S) : JetBound L r S' B u :=
  fun i hi z hz => h i hi z (hS hz)

/-- The bounding function may be increased on the set. -/
theorem mono (h : JetBound L r S B u) (hB : ∀ z ∈ S, B z ≤ B' z) : JetBound L r S B' u :=
  fun i hi z hz => (h i hi z hz).trans (hB z hz)

/-- The bounding function is non-negative on the set. -/
theorem nonneg (h : JetBound L r S B u) {z : E} (hz : z ∈ S) : 0 ≤ B z :=
  (norm_nonneg _).trans (h 0 (Nat.zero_le _) z hz)

/-- The order zero part of a bound: the value itself is bounded. -/
theorem norm_apply (h : JetBound L r S B u) {z : E} (hz : z ∈ S) : ‖u z‖ ≤ B z := by
  have h0 := h 0 (Nat.zero_le _) z hz
  have e : ‖(iteratedFDeriv ℝ 0 u z).compContinuousLinearMap fun _ => L‖ = ‖u z‖ := by
    have : ((iteratedFDeriv ℝ 0 u z).compContinuousLinearMap fun _ => L) =
        ContinuousMultilinearMap.uncurry0 ℝ V (u z) := by
      ext m
      simp
    rw [this, ContinuousMultilinearMap.uncurry0_norm]
  rwa [e] at h0

/-- A bound of order zero is a bound of the value. -/
theorem zero_order_iff : JetBound L 0 S B u ↔ ∀ z ∈ S, ‖u z‖ ≤ B z := by
  refine ⟨fun h z hz => h.norm_apply hz, fun h i hi z hz => ?_⟩
  obtain rfl : i = 0 := Nat.le_zero.1 hi
  have : ((iteratedFDeriv ℝ 0 u z).compContinuousLinearMap fun _ => L) =
      ContinuousMultilinearMap.uncurry0 ℝ V (u z) := by
    ext m
    simp
  rw [this, ContinuousMultilinearMap.uncurry0_norm]
  exact h z hz

/-- Two functions which agree near every point of the set have the same bounds. -/
theorem congr_near (h : JetBound L r S B u) (hv : ∀ z ∈ S, v =ᶠ[𝓝 z] u) : JetBound L r S B v := by
  intro i hi z hz
  rw [((hv z hz).iteratedFDeriv ℝ i).eq_of_nhds]
  exact h i hi z hz

/-- Smooth functions which agree on a set, each point of which is a limit of interior points, have the same
derivatives on that set. -/
theorem iteratedFDeriv_eqOn_of_eqOn (su : SmoothNear S u) (sv : SmoothNear S v) (huv : EqOn u v S)
    (hS : S ⊆ closure (interior S)) (i : ℕ) : EqOn (iteratedFDeriv ℝ i u) (iteratedFDeriv ℝ i v) S := by
  intro z hz
  have hcont : ∀ f : E → F, SmoothNear S f →
      Tendsto (iteratedFDeriv ℝ i f) (𝓝[interior S] z) (𝓝 (iteratedFDeriv ℝ i f z)) := fun f sf =>
    ((sf.contDiffAt_infty hz).continuousAt_iteratedFDeriv
      (by exact_mod_cast le_top)).tendsto.mono_left nhdsWithin_le_nhds
  have heq : iteratedFDeriv ℝ i u =ᶠ[𝓝[interior S] z] iteratedFDeriv ℝ i v := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have : u =ᶠ[𝓝 y] v := by
      filter_upwards [isOpen_interior.mem_nhds hy] with w hw
      exact huv (interior_subset hw)
    exact (this.iteratedFDeriv ℝ i).eq_of_nhds
  have : (𝓝[interior S] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hS hz)
  exact tendsto_nhds_unique ((hcont u su).congr' heq) (hcont v sv)

/-- The bound passes between smooth functions which agree on a set whose points are limits of interior points. -/
theorem congr_closure (h : JetBound L r S B u) (su : SmoothNear S u) (sv : SmoothNear S v) (huv : EqOn u v S)
    (hS : S ⊆ closure (interior S)) : JetBound L r S B v := by
  intro i hi z hz
  rw [← iteratedFDeriv_eqOn_of_eqOn su sv huv hS i hz]
  exact h i hi z hz

/-! ## The derivative in the directions of `L` as a derivative at the origin -/

/-- At a point near which `u` is smooth, the derivative of `u` composed with `L` is the derivative at `0` of
`h ↦ u (z + L h)`. -/
theorem iteratedFDeriv_comp_eq {z : E} (hu : ContDiffAt ℝ ∞ u z) (L : V →L[ℝ] E) (i : ℕ) :
    ((iteratedFDeriv ℝ i u z).compContinuousLinearMap fun _ => L) =
      iteratedFDeriv ℝ i (fun h => u (z + L h)) 0 := by
  obtain ⟨U, hU, hzU, hcd⟩ : ∃ U : Set E, IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ i u U := by
    obtain ⟨T, hT, hTu⟩ := (hu.of_le (m := (i : ℕ∞ω)) (by exact_mod_cast le_top)).contDiffOn le_rfl (by simp)
    obtain ⟨U, hUT, hU, hzU⟩ := mem_nhds_iff.1 hT
    exact ⟨U, hU, hzU, hTu.mono hUT⟩
  set s : Set E := (fun w => z + w) ⁻¹' U with hs
  have hsopen : IsOpen s := hU.preimage (continuous_const_add z)
  have hcd' : ContDiffOn ℝ i (fun w => u (z + w)) s :=
    hcd.comp (contDiff_const.add contDiff_id).contDiffOn fun w hw => hw
  have h0 : L 0 ∈ s := by simpa [hs] using hzU
  have h0' : (0 : V) ∈ L ⁻¹' s := h0
  have key := L.iteratedFDerivWithin_comp_right hcd' hsopen.uniqueDiffOn
    (hsopen.preimage L.continuous).uniqueDiffOn h0 le_rfl
  rw [iteratedFDerivWithin_of_isOpen i (hsopen.preimage L.continuous) h0',
    iteratedFDerivWithin_of_isOpen i hsopen h0, map_zero, iteratedFDeriv_comp_add_left, add_zero] at key
  exact key.symm

/-- The norm form of `iteratedFDeriv_comp_eq`. -/
theorem norm_iteratedFDeriv_comp_eq {z : E} (hu : ContDiffAt ℝ ∞ u z) (L : V →L[ℝ] E) (i : ℕ) :
    ‖(iteratedFDeriv ℝ i u z).compContinuousLinearMap fun _ => L‖ =
      ‖iteratedFDeriv ℝ i (fun h => u (z + L h)) 0‖ := by
  rw [iteratedFDeriv_comp_eq hu]

/-! ## Sums -/

/-- The zero function satisfies every non-negative bound. -/
theorem zero (hB : ∀ z ∈ S, 0 ≤ B z) : JetBound L r S B (fun _ => (0 : F)) := by
  intro i _ z hz
  have : iteratedFDeriv ℝ i (fun _ : E => (0 : F)) z = 0 := by
    rw [iteratedFDeriv_fun_zero]
    rfl
  rw [this]
  refine le_trans (ContinuousMultilinearMap.opNorm_le_bound le_rfl fun m => ?_) (hB z hz)
  simp

/-- Bounds add up. -/
theorem add (hu : JetBound L r S Bu u) (hv : JetBound L r S Bv v) (su : SmoothNear S u) (sv : SmoothNear S v) :
    JetBound L r S (fun z => Bu z + Bv z) (fun z => u z + v z) := by
  intro i hi z hz
  have e : iteratedFDeriv ℝ i (fun z => u z + v z) z = iteratedFDeriv ℝ i u z + iteratedFDeriv ℝ i v z :=
    iteratedFDeriv_add_apply ((su.contDiffAt_infty hz).of_le (by exact_mod_cast le_top))
      ((sv.contDiffAt_infty hz).of_le (by exact_mod_cast le_top))
  have e' : ((iteratedFDeriv ℝ i (fun z => u z + v z) z).compContinuousLinearMap fun _ => L) =
      ((iteratedFDeriv ℝ i u z).compContinuousLinearMap fun _ => L) +
        ((iteratedFDeriv ℝ i v z).compContinuousLinearMap fun _ => L) := by
    rw [e]
    ext m
    simp
  rw [e']
  exact (norm_add_le _ _).trans (add_le_add (hu i hi z hz) (hv i hi z hz))

/-- The negative of a function satisfies the same bound. -/
theorem neg (h : JetBound L r S B u) : JetBound L r S B (fun z => -u z) := by
  intro i hi z hz
  have e : ((iteratedFDeriv ℝ i (fun z => -u z) z).compContinuousLinearMap fun _ => L) =
      -((iteratedFDeriv ℝ i u z).compContinuousLinearMap fun _ => L) := by
    rw [show (fun z => -u z) = -u from rfl, iteratedFDeriv_neg_apply]
    ext m
    simp
  rw [e, norm_neg]
  exact h i hi z hz

/-- Bounds add up under subtraction. -/
theorem sub (hu : JetBound L r S Bu u) (hv : JetBound L r S Bv v) (su : SmoothNear S u) (sv : SmoothNear S v) :
    JetBound L r S (fun z => Bu z + Bv z) (fun z => u z - v z) := by
  have snv : SmoothNear S (fun z => -v z) := by
    obtain ⟨U, hU, hSU, h⟩ := sv
    exact ⟨U, hU, hSU, h.neg⟩
  simpa only [sub_eq_add_neg] using hu.add hv.neg su snv

/-- Multiplication by a constant multiplies the bound by its absolute value. -/
theorem const_smul (h : JetBound L r S B u) (su : SmoothNear S u) (c : ℝ) :
    JetBound L r S (fun z => |c| * B z) (fun z => c • u z) := by
  intro i hi z hz
  have e : iteratedFDeriv ℝ i (fun z => c • u z) z = c • iteratedFDeriv ℝ i u z :=
    iteratedFDeriv_const_smul_apply' ((su.contDiffAt_infty hz).of_le (by exact_mod_cast le_top))
  have e' : ((iteratedFDeriv ℝ i (fun z => c • u z) z).compContinuousLinearMap fun _ => L) =
      c • ((iteratedFDeriv ℝ i u z).compContinuousLinearMap fun _ => L) := by
    rw [e]
    ext m
    simp
  rw [e', norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h i hi z hz) (abs_nonneg _)

/-- Bounds of a finite sum add up. -/
theorem finset_sum {ι : Type*} (s : Finset ι) {Bf : ι → E → ℝ} {f : ι → E → F}
    (h : ∀ k ∈ s, JetBound L r S (Bf k) (f k)) (sf : ∀ k ∈ s, SmoothNear S (f k)) :
    JetBound L r S (fun z => ∑ k ∈ s, Bf k z) (fun z => ∑ k ∈ s, f k z) := by
  intro i hi z hz
  have e : iteratedFDeriv ℝ i (fun z => ∑ k ∈ s, f k z) z = ∑ k ∈ s, iteratedFDeriv ℝ i (f k) z :=
    iteratedFDeriv_fun_sum_apply fun k hk =>
      ((sf k hk).contDiffAt_infty hz).of_le (by exact_mod_cast le_top)
  have e' : ((iteratedFDeriv ℝ i (fun z => ∑ k ∈ s, f k z) z).compContinuousLinearMap fun _ => L) =
      ∑ k ∈ s, ((iteratedFDeriv ℝ i (f k) z).compContinuousLinearMap fun _ => L) := by
    rw [e]
    ext m
    simp
  rw [e']
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => h k hk i hi z hz)

/-! ## Linear maps after the function and on the directions -/

/-- A continuous linear map applied to the values multiplies the bound by its norm. -/
theorem clm_comp (h : JetBound L r S B u) (su : SmoothNear S u) (Λ : F →L[ℝ] G) :
    JetBound L r S (fun z => ‖Λ‖ * B z) (fun z => Λ (u z)) := by
  intro i hi z hz
  have e : iteratedFDeriv ℝ i (fun z => Λ (u z)) z =
      Λ.compContinuousMultilinearMap (iteratedFDeriv ℝ i u z) :=
    Λ.iteratedFDeriv_comp_left (su.contDiffAt_infty hz) (by exact_mod_cast le_top)
  have e' : ((iteratedFDeriv ℝ i (fun z => Λ (u z)) z).compContinuousLinearMap fun _ => L) =
      Λ.compContinuousMultilinearMap ((iteratedFDeriv ℝ i u z).compContinuousLinearMap fun _ => L) := by
    rw [e]
    rfl
  rw [e']
  exact (Λ.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_left (h i hi z hz) (norm_nonneg _))

/-- Changing the directions by a linear map `T`: the bound is multiplied by at most `max 1 ‖T‖ ^ r`. -/
theorem comp_dir (h : JetBound L r S B u) (T : W →L[ℝ] V) :
    JetBound (L.comp T) r S (fun z => max 1 ‖T‖ ^ r * B z) u := by
  intro i hi z hz
  have e : ((iteratedFDeriv ℝ i u z).compContinuousLinearMap fun _ => L.comp T) =
      ((iteratedFDeriv ℝ i u z).compContinuousLinearMap fun _ => L).compContinuousLinearMap fun _ => T := by
    ext m
    rfl
  rw [e]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  refine mul_le_mul ?_ (h i hi z hz) (norm_nonneg _) (by positivity)
  exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) i).trans (pow_le_pow_right₀ (le_max_left _ _) hi)

/-- Changing the directions by a linear map of norm at most one keeps the bound. -/
theorem comp_dir_of_norm_le_one (h : JetBound L r S B u) (T : W →L[ℝ] V) (hT : ‖T‖ ≤ 1) :
    JetBound (L.comp T) r S B u := by
  refine (h.comp_dir T).mono fun z _ => ?_
  rw [max_eq_left hT, one_pow, one_mul]

/-! ## Linear and affine changes of the variable -/

/-- Translations of the variable keep the bound. No smoothness is needed. -/
theorem comp_add_right (h : JetBound L r S B u) (a : E) :
    JetBound L r ((fun z => z + a) ⁻¹' S) (fun z => B (z + a)) (fun z => u (z + a)) := by
  intro i hi z hz
  rw [iteratedFDeriv_comp_add_right]
  exact h i hi (z + a) hz

/-- Affine change of the variable: if `Λ ∘ L' = L`, a bound for `u` in the directions `L` gives the same bound for
`z ↦ u (Λ z + a)` in the directions `L'`. -/
theorem comp_affine (h : JetBound L r S B u) (su : SmoothNear S u) (Λ : E' →L[ℝ] E) (a : E) (L' : V →L[ℝ] E')
    (hL : Λ.comp L' = L) :
    JetBound L' r ((fun z => Λ z + a) ⁻¹' S) (fun z => B (Λ z + a)) (fun z => u (Λ z + a)) := by
  intro i hi z hz
  have hu : ContDiffAt ℝ ∞ u (Λ z + a) := su.contDiffAt_infty hz
  have hc : ContDiffAt ℝ ∞ (fun z => u (Λ z + a)) z :=
    hu.comp z (Λ.contDiff.contDiffAt.add contDiffAt_const)
  have e : (fun h => u (Λ (z + L' h) + a)) = fun h => u (Λ z + a + L h) := by
    funext k
    rw [← hL, map_add, ContinuousLinearMap.comp_apply, add_right_comm]
  rw [norm_iteratedFDeriv_comp_eq hc L' i, e, ← norm_iteratedFDeriv_comp_eq hu L i]
  exact h i hi _ hz

/-- Linear change of the variable: if `Λ ∘ L' = L`, a bound for `u` in the directions `L` gives the same bound for
`u ∘ Λ` in the directions `L'`. -/
theorem comp_linear (h : JetBound L r S B u) (su : SmoothNear S u) (Λ : E' →L[ℝ] E) (L' : V →L[ℝ] E')
    (hL : Λ.comp L' = L) : JetBound L' r (Λ ⁻¹' S) (fun z => B (Λ z)) (fun z => u (Λ z)) := by
  simpa only [add_zero] using h.comp_affine su Λ 0 L' hL

end JetBound

/-! ## Smoothness of sums and compositions -/

/-- Composition of functions which are smooth near sets. -/
theorem SmoothNear.comp_mapsTo {S : Set E} {S' : Set E'} {u : E → F} {ψ : E' → E} (su : SmoothNear S u)
    (sψ : SmoothNear S' ψ) (hψ : MapsTo ψ S' S) : SmoothNear S' (fun z => u (ψ z)) := by
  obtain ⟨U, hU, hSU, hu⟩ := su
  obtain ⟨U', hU', hSU', hp⟩ := sψ
  refine ⟨U' ∩ ψ ⁻¹' U, hp.continuousOn.isOpen_inter_preimage hU' hU, fun z hz => ⟨hSU' hz, hSU (hψ hz)⟩, ?_⟩
  exact hu.comp (hp.mono inter_subset_left) fun z hz => hz.2

end BoundaryLayers
