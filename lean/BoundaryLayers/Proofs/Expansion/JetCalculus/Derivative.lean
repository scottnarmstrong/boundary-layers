/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.JetCalculus.Product

/-! `JetBound` for derivatives: a derivative costs one order, and bounds of the derivatives in the directions of a
basis give back one order. Expansion paper, Section 4.1. -/

public section

open Set Filter
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers

variable {V E F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A derivative in a fixed direction of a function smooth near a set is smooth near it. -/
theorem SmoothNear.fderiv_apply {S : Set E} {u : E → F} (su : SmoothNear S u) (w : E) :
    SmoothNear S (fun z => fderiv ℝ u z w) := by
  obtain ⟨U, hU, hSU, h⟩ := su
  exact ⟨U, hU, hSU, (h.fderiv_of_isOpen hU (by exact_mod_cast le_rfl)).clm_apply contDiffOn_const⟩

namespace JetBound

variable {L : V →L[ℝ] E} {r : ℕ} {S : Set E} {B : E → ℝ} {u : E → F}

/-- A bound of order `r + 1` for `u` gives a bound of order `r` for its derivative in the direction `L v`. -/
theorem fderiv_apply (h : JetBound L (r + 1) S B u) (su : SmoothNear S u) (v : V) :
    JetBound L r S (fun z => ‖v‖ * B z) (fun z => fderiv ℝ u z (L v)) := by
  intro i hi z hz
  have sd : SmoothNear S (fun z => fderiv ℝ u z (L v)) := su.fderiv_apply (L v)
  rw [norm_iteratedFDeriv_comp_eq (sd.contDiffAt_infty hz) L i]
  have huz : ContDiffAt ℝ ∞ u z := su.contDiffAt_infty hz
  set g : V → F := fun h => u (z + L h) with hg
  have haff : ContDiffAt ℝ ∞ (fun h => z + L h) (0 : V) := contDiffAt_const.add L.contDiff.contDiffAt
  have hgc : ContDiffAt ℝ ∞ g 0 := by
    have : ContDiffAt ℝ ∞ u (z + L 0) := by simpa using huz
    exact this.comp (0 : V) haff
  have hev : (fun h => fderiv ℝ u (z + L h) (L v)) =ᶠ[𝓝 (0 : V)] fun h => fderiv ℝ g h v := by
    have hsm : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ 1 u y :=
      (huz.of_le (m := 1) (by exact_mod_cast le_top)).eventually (by simp)
    have hcont : Tendsto (fun h => z + L h) (𝓝 (0 : V)) (𝓝 z) := by
      have := haff.continuousAt.tendsto
      simpa using this
    filter_upwards [hcont.eventually hsm] with h hh
    have hd : HasFDerivAt g ((fderiv ℝ u (z + L h)).comp L) h :=
      (hh.differentiableAt one_ne_zero).hasFDerivAt.comp h (L.hasFDerivAt.const_add z)
    rw [hd.fderiv]
    rfl
  rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds]
  have hfd : ContDiffAt ℝ i (fderiv ℝ g) 0 :=
    hgc.fderiv_right (m := (i : ℕ∞ω)) (by exact_mod_cast le_top)
  refine (norm_iteratedFDeriv_clm_apply_const hfd le_rfl).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [norm_iteratedFDeriv_fderiv, hg, ← norm_iteratedFDeriv_comp_eq huz L (i + 1)]
  exact h (i + 1) (Nat.succ_le_succ hi) z hz

/-- A bound of order `r + 1` gives a bound of order `r` for the derivative in a direction `w` which is measured by
the vector `v`, that is `L v = c • w` with `c > 0`. -/
theorem fderiv_apply' (h : JetBound L (r + 1) S B u) (su : SmoothNear S u) (w : E) (v : V) {c : ℝ} (hc : 0 < c)
    (hv : L v = c • w) : JetBound L r S (fun z => ‖v‖ / c * B z) (fun z => fderiv ℝ u z w) := by
  have h1 := (h.fderiv_apply su v).const_smul (su.fderiv_apply (L v)) c⁻¹
  have e : (fun z => c⁻¹ • fderiv ℝ u z (L v)) = fun z => fderiv ℝ u z w := by
    funext z
    rw [hv, map_smul, inv_smul_smul₀ hc.ne']
  rw [e] at h1
  refine h1.mono fun z _ => le_of_eq ?_
  rw [abs_of_pos (inv_pos.2 hc)]
  ring

/-- The constant in `succ_of_fderiv`. -/
def basisConstant {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ V) : ℝ :=
  have : FiniteDimensional ℝ V := Module.Basis.finiteDimensional_of_finite b
  max 1 (∑ l, ‖(b.coord l).toContinuousLinearMap‖)

theorem one_le_basisConstant {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ V) : 1 ≤ basisConstant b :=
  le_max_left _ _

/-- A bound of order zero for `u` and bounds of order `r` for the derivatives of `u` in the directions `L (b l)` of a
basis give a bound of order `r + 1`. The constant depends only on the basis. -/
theorem succ_of_fderiv {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ V) (h0 : JetBound L 0 S B u)
    (h1 : ∀ l, JetBound L r S B (fun z => fderiv ℝ u z (L (b l)))) (su : SmoothNear S u) :
    JetBound L (r + 1) S (fun z => basisConstant b * B z) u := by
  have : FiniteDimensional ℝ V := Module.Basis.finiteDimensional_of_finite b
  intro i hi z hz
  have hB : 0 ≤ B z := h0.nonneg hz
  cases i with
  | zero =>
    exact (h0 0 le_rfl z hz).trans (le_mul_of_one_le_left hB (one_le_basisConstant b))
  | succ j =>
    have hj : j ≤ r := Nat.succ_le_succ_iff.1 hi
    have huz : ContDiffAt ℝ ∞ u z := su.contDiffAt_infty hz
    rw [norm_iteratedFDeriv_comp_eq huz L, ← norm_iteratedFDeriv_fderiv]
    set g : V → F := fun h => u (z + L h) with hg
    set c : ι → (V →L[ℝ] ℝ) := fun l => (b.coord l).toContinuousLinearMap with hc
    set Φ : ι → (F →L[ℝ] V →L[ℝ] F) := fun l => ContinuousLinearMap.smulRightL ℝ V F (c l) with hΦ
    have hΦn : ∀ l, ‖Φ l‖ ≤ ‖c l‖ := fun l => by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
      exact le_of_eq (ContinuousLinearMap.norm_smulRight_apply (c l) y)
    have hdec : fderiv ℝ g = fun h => ∑ l, Φ l (fderiv ℝ g h (b l)) := by
      funext h
      refine ContinuousLinearMap.ext fun x => ?_
      have hx : fderiv ℝ g h x = ∑ l, b.repr x l • fderiv ℝ g h (b l) := by
        conv_lhs => rw [← b.sum_repr x]
        simp only [map_sum, map_smul]
      rw [hx, sum_apply]
      exact Finset.sum_congr rfl fun l _ => rfl
    -- each term is the derivative of the corresponding function on `E`
    have haff : ContDiffAt ℝ ∞ (fun h => z + L h) (0 : V) := contDiffAt_const.add L.contDiff.contDiffAt
    have hgc : ContDiffAt ℝ ∞ g 0 := by
      have : ContDiffAt ℝ ∞ u (z + L 0) := by simpa using huz
      exact this.comp (0 : V) haff
    have hev : ∀ l, (fun h => fderiv ℝ g h (b l)) =ᶠ[𝓝 (0 : V)]
        fun h => fderiv ℝ u (z + L h) (L (b l)) := by
      intro l
      have hsm : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ 1 u y :=
        (huz.of_le (m := 1) (by exact_mod_cast le_top)).eventually (by simp)
      have hcont : Tendsto (fun h => z + L h) (𝓝 (0 : V)) (𝓝 z) := by
        have := haff.continuousAt.tendsto
        simpa using this
      filter_upwards [hcont.eventually hsm] with h hh
      have hd : HasFDerivAt g ((fderiv ℝ u (z + L h)).comp L) h :=
        (hh.differentiableAt one_ne_zero).hasFDerivAt.comp h (L.hasFDerivAt.const_add z)
      rw [hd.fderiv]
      rfl
    have hterm : ∀ l, ContDiffAt ℝ j (fun h => fderiv ℝ g h (b l)) 0 := fun l =>
      ((hgc.fderiv_right (m := (j : ℕ∞ω)) (by exact_mod_cast le_top)).clm_apply contDiffAt_const)
    have hb : ∀ l, ‖iteratedFDeriv ℝ j (fun h => Φ l (fderiv ℝ g h (b l))) 0‖ ≤ ‖c l‖ * B z := by
      intro l
      refine ((Φ l).norm_iteratedFDeriv_comp_left (hterm l) le_rfl).trans
        (mul_le_mul (hΦn l) ?_ (norm_nonneg _) (norm_nonneg _))
      rw [((hev l).iteratedFDeriv ℝ j).eq_of_nhds,
        ← norm_iteratedFDeriv_comp_eq ((su.fderiv_apply (L (b l))).contDiffAt_infty hz) L j]
      exact h1 l j hj z hz
    rw [hdec, iteratedFDeriv_fun_sum_apply (f := fun l h => Φ l (fderiv ℝ g h (b l)))
      (u := Finset.univ) fun l _ => (Φ l).contDiff.contDiffAt.comp 0 (hterm l)]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ => hb l).trans ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hB

end JetBound

end BoundaryLayers
