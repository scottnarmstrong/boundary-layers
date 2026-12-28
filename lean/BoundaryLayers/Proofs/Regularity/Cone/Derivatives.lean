/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Abstract
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Affine.Convex

/-! Derivative and Lipschitz bounds for one cone. -/

open Set
open scoped ContDiff Nat

namespace BoundaryLayers
namespace Cone

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

private abbrev punctured (E : Type) [Zero E] : Set E := {0}ᶜ

omit [InnerProductSpace ℝ E] in
private theorem isOpen_punctured : IsOpen (punctured E) := isOpen_compl_singleton

omit [InnerProductSpace ℝ E] in
private theorem isOpen_polarDomain : IsOpen (polarDomain E) :=
  isOpen_Ioi.prod ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const))

private noncomputable def polar (r : ℝ) (x : E) : ℝ × E := (r * ‖x‖, ‖x‖⁻¹ • x)

private theorem polar_mem {r : ℝ} (hr : 0 < r) {x : E} (hx : x ≠ 0) :
    polar r x ∈ polarDomain E := by
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hn : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  change 0 < r * ‖x‖ ∧ 1 / 2 < ‖‖x‖⁻¹ • x‖ ∧ ‖‖x‖⁻¹ • x‖ < 2
  rw [hn]
  exact ⟨mul_pos hr hp, by norm_num, by norm_num⟩

private theorem norm_smooth : ContDiffOn ℝ ∞ (norm : E → ℝ) (punctured E) :=
  fun _ hx ↦ (contDiffAt_norm ℝ (show _ ≠ 0 from hx)).contDiffWithinAt

private theorem polar_smooth (r : ℝ) : ContDiffOn ℝ ∞ (polar r : E → ℝ × E) (punctured E) := by
  apply ContDiffOn.prodMk (contDiffOn_const.mul norm_smooth)
  exact ((norm_smooth (E := E)).inv (fun _ hx ↦ norm_ne_zero_iff.mpr (show _ ≠ 0 from hx))).smul contDiffOn_id

private theorem norm_comp_linear {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {s : Set F} {f : F → V} {x : G}
    (L : G →L[ℝ] F) (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (hx : L x ∈ s) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ j f (L x)‖ * ‖L‖ ^ j := by
  have ht : IsOpen (L ⁻¹' s) := hs.preimage L.continuous
  rw [← iteratedFDerivWithin_of_isOpen j ht (show x ∈ L ⁻¹' s from hx),
    L.iteratedFDerivWithin_comp_right hf hs.uniqueDiffOn ht.uniqueDiffOn hx (by simp),
    iteratedFDerivWithin_of_isOpen j hs hx]
  simpa using (iteratedFDeriv ℝ j f (L x)).norm_compContinuousLinearMap_le (fun _ ↦ L)

private theorem unit_bounds (D j : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧
      ∀ x : EuclideanSpace ℝ (Fin D), ‖x‖ = 1 → ∀ i ≤ j,
        ‖iteratedFDeriv ℝ i (polar 1) x‖ ≤ M := by
  let E := EuclideanSpace ℝ (Fin D)
  let S := Metric.sphere (0 : E) 1
  have hS : S ⊆ punctured E := by
    intro x hx
    have hn : ‖x‖ = 1 := by simpa [S, Metric.mem_sphere, dist_zero_right] using hx
    change x ≠ 0
    intro h
    simp [h] at hn
  have hbound (i : ℕ) : ∃ M : ℝ, ∀ x ∈ S, ‖iteratedFDeriv ℝ i (polar 1) x‖ ≤ M := by
    have hc := (polar_smooth (E := E) 1).continuousOn_iteratedFDerivWithin
      (m := i) (by simp) isOpen_punctured.uniqueDiffOn
    have he := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := polar 1) i
      (isOpen_punctured (E := E))
    exact (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn
      ((hc.congr fun x hx ↦ (he hx).symm).mono hS)
  choose M hM using hbound
  refine ⟨1 + ∑ i ∈ Finset.range (j + 1), |M i|, by
      linarith [Finset.sum_nonneg (s := Finset.range (j + 1)) (fun i _ ↦ abs_nonneg (M i))], ?_⟩
  intro x hx i hi
  have hmem : i ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
  calc
    _ ≤ M i := hM i x (by simpa [S, Metric.mem_sphere, dist_zero_right] using hx)
    _ ≤ |M i| := le_abs_self _
    _ ≤ ∑ k ∈ Finset.range (j + 1), |M k| :=
      Finset.single_le_sum (fun k _ ↦ abs_nonneg (M k)) hmem
    _ ≤ _ := by linarith

private theorem radial_deriv_le (r : ℝ) (hr : r ∈ Ioc 0 1) (i : ℕ) {x : E} (hx : x ≠ 0) :
    ‖iteratedFDeriv ℝ i (polar r) x‖ ≤ ‖iteratedFDeriv ℝ i (polar 1) x‖ := by
  let L : ℝ × E →L[ℝ] ℝ × E :=
    (r • ContinuousLinearMap.fst ℝ ℝ E).prod (ContinuousLinearMap.snd ℝ ℝ E)
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    change ‖(r * z.1, z.2)‖ ≤ 1 * ‖z‖
    rw [Prod.norm_def, Real.norm_eq_abs, abs_mul, abs_of_pos hr.1, one_mul]
    refine max_le ?_ (norm_snd_le z)
    calc
      r * |z.1| ≤ 1 * |z.1| := mul_le_mul_of_nonneg_right hr.2 (abs_nonneg _)
      _ ≤ ‖z‖ := by simpa only [one_mul, Real.norm_eq_abs] using norm_fst_le z
  have he : polar r = L ∘ polar 1 := by
    funext u
    change (r * ‖u‖, ‖u‖⁻¹ • u) = (r * (1 * ‖u‖), ‖u‖⁻¹ • u)
    rw [one_mul]
  rw [he]
  apply (L.norm_iteratedFDeriv_comp_left
    ((polar_smooth (E := E) 1).contDiffAt (isOpen_punctured.mem_nhds hx))
    (by simp : (i : ℕ∞ω) ≤ ∞)).trans
  calc
    _ ≤ 1 * ‖iteratedFDeriv ℝ i (polar 1) x‖ :=
      mul_le_mul_of_nonneg_right hL (norm_nonneg _)
    _ = _ := one_mul _

private theorem norm_deriv_le (i : ℕ) {x : E} (hx : x ≠ 0) :
    ‖iteratedFDeriv ℝ i (norm : E → ℝ) x‖ ≤ ‖iteratedFDeriv ℝ i (polar 1) x‖ := by
  have he : (norm : E → ℝ) = ContinuousLinearMap.fst ℝ ℝ E ∘ polar 1 := by
    funext u
    change ‖u‖ = 1 * ‖u‖
    rw [one_mul]
  rw [he]
  apply ((ContinuousLinearMap.fst ℝ ℝ E).norm_iteratedFDeriv_comp_left
    ((polar_smooth (E := E) 1).contDiffAt (isOpen_punctured.mem_nhds hx))
    (by simp : (i : ℕ∞ω) ≤ ∞)).trans
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (ContinuousLinearMap.norm_fst_le ℝ ℝ E) (norm_nonneg (iteratedFDeriv ℝ i (polar 1) x))

private theorem sum_bound {b : ℕ → ℝ} (hb : ∀ i, 0 ≤ b i) {i j : ℕ} (hi : i ≤ j) :
    b i ≤ ∑ k ∈ Finset.range (j + 1), b k :=
  Finset.single_le_sum (fun k _ ↦ hb k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

private theorem profile_nonneg {b : ℕ → ℝ} {B : ℝ × E → V} (hB : ConeProfile b B)
    {x : E} (hx : x ≠ 0) (i : ℕ) : 0 ≤ b i :=
  (norm_nonneg _).trans (hB.2.1 i _ (polar_mem one_pos hx))

private theorem profile_comp_smooth {b : ℕ → ℝ} {B : ℝ × E → V} (hB : ConeProfile b B)
    {r : ℝ} (hr : 0 < r) : ContDiffOn ℝ ∞ (B ∘ polar r) (punctured E) :=
  hB.1.comp (polar_smooth r) (fun _ hx ↦ polar_mem hr hx)

private noncomputable def rescaled (r : ℝ) (B : ℝ × E → V) (x : E) : V :=
  ‖x‖ • B (polar r x)

private theorem rescaled_smooth {b : ℕ → ℝ} {B : ℝ × E → V} (hB : ConeProfile b B)
    {r : ℝ} (hr : 0 < r) : ContDiffOn ℝ ∞ (rescaled r B) (punctured E) :=
  norm_smooth.smul (profile_comp_smooth hB hr)

private theorem unit_bound (D j : ℕ) :
    ∃ C > 0, ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
      (b : ℕ → ℝ) (B : ℝ × EuclideanSpace ℝ (Fin D) → V), ConeProfile b B →
      ∀ r ∈ Ioc (0 : ℝ) 1, ∀ x, ‖x‖ = 1 →
        ‖iteratedFDeriv ℝ j (rescaled r B) x‖ ≤ C * ∑ i ∈ Finset.range (j + 1), b i := by
  obtain ⟨M, hM, hunit⟩ := unit_bounds D j
  let K (i : ℕ) : ℝ := i ! * M ^ i
  let C : ℝ := ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * M * K (j - i)
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ by dsimp [K]; positivity
  refine ⟨1 + C, by positivity, ?_⟩
  intro V _ _ b B hB r hr x hx
  let E := EuclideanSpace ℝ (Fin D)
  have hx₀ : x ≠ 0 := by
    intro h
    simp [h] at hx
  have hs := isOpen_punctured (E := E)
  have ht := isOpen_polarDomain (E := E)
  have hb := profile_nonneg hB hx₀
  let S : ℝ := ∑ i ∈ Finset.range (j + 1), b i
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ ↦ hb i)
  have hcomp (n : ℕ) (hn : n ≤ j) :
      ‖iteratedFDerivWithin ℝ n (B ∘ polar r) (punctured E) x‖ ≤ K n * S := by
    have h :=
      norm_iteratedFDerivWithin_comp_le hB.1 (polar_smooth r) (n := n) (by simp)
        ht.uniqueDiffOn hs.uniqueDiffOn (fun _ hy ↦ polar_mem hr.1 hy) hx₀
        (C := S) (D := M)
        (fun i hi ↦ by
          rw [iteratedFDerivWithin_of_isOpen i ht (polar_mem hr.1 hx₀)]
          exact (hB.2.1 i _ (polar_mem hr.1 hx₀)).trans (sum_bound hb (hi.trans hn)))
        (fun i hi hin ↦ by
          rw [iteratedFDerivWithin_of_isOpen i hs hx₀]
          exact ((radial_deriv_le r hr i hx₀).trans (hunit x hx i (hin.trans hn))).trans
            (by simpa only [pow_one] using pow_le_pow_right₀ hM hi))
    exact h.trans_eq (by dsimp [K]; ring)
  rw [← iteratedFDerivWithin_of_isOpen j hs hx₀]
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
        ‖iteratedFDerivWithin ℝ i norm (punctured E) x‖ *
        ‖iteratedFDerivWithin ℝ (j - i) (B ∘ polar r) (punctured E) x‖ :=
      norm_iteratedFDerivWithin_smul_le norm_smooth (profile_comp_smooth hB hr.1)
        hs.uniqueDiffOn hx₀ (by simp)
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * M * (K (j - i) * S) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [iteratedFDerivWithin_of_isOpen i hs hx₀]
      gcongr
      · exact (norm_deriv_le i hx₀).trans (hunit x hx i (by simpa using hi))
      · exact hcomp _ (Nat.sub_le j i)
    _ = C * S := by
      change _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * M * K (j - i)) * S
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ (1 + C) * S := mul_le_mul_of_nonneg_right (by linarith) hS

private theorem cone_smooth (a : E) {b : ℕ → ℝ} {B : ℝ × E → V} (hB : ConeProfile b B) :
    ContDiffOn ℝ ∞ (cone a B) {a}ᶜ := by
  have hf := (rescaled_smooth hB one_pos).comp
    (contDiffOn_id.sub contDiffOn_const : ContDiffOn ℝ ∞ (fun x : E ↦ x - a) {a}ᶜ)
    (fun _ hx ↦ sub_ne_zero.mpr (show _ ≠ a from hx))
  change ContDiffOn ℝ ∞ (fun x ↦ ‖x - a‖ • B (‖x - a‖, ‖x - a‖⁻¹ • (x - a))) {a}ᶜ
  simpa only [Function.comp_def, id_eq, rescaled, polar, one_mul] using hf

private theorem cone_scale (B : ℝ × E → V) {r : ℝ} (hr : 0 < r) (u : E) :
    cone 0 B (r • u) = r • rescaled r B u := by
  by_cases hu : u = 0
  · simp [hu, cone, rescaled]
  have hn := (norm_pos_iff.mpr hu).ne'
  have hd : (r * ‖u‖)⁻¹ * r = ‖u‖⁻¹ := by field_simp
  simp only [cone, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hr, rescaled, polar,
    smul_smul, hd]

private theorem inverse_scale (j : ℕ) {r : ℝ} (hr : 0 < r) {x : E} (hx : x ≠ 0)
    {b : ℕ → ℝ} {B : ℝ × E → V} (hB : ConeProfile b B) :
    ‖iteratedFDeriv ℝ j (cone 0 B) x‖ ≤
      ‖iteratedFDeriv ℝ j (rescaled r B) (r⁻¹ • x)‖ * r ^ (1 - (j : ℤ)) := by
  let L : E →L[ℝ] E := r⁻¹ • ContinuousLinearMap.id ℝ E
  have hxL : L x ∈ punctured E := smul_ne_zero (inv_ne_zero hr.ne') hx
  have hL : ‖L‖ ≤ r⁻¹ := by
    rw [show L = r⁻¹ • ContinuousLinearMap.id ℝ E from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hr.le) ContinuousLinearMap.norm_id_le
  have he : cone 0 B = fun y ↦ r • (rescaled r B ∘ L) y := by
    funext y
    change cone 0 B y = r • rescaled r B (r⁻¹ • y)
    rw [← cone_scale B hr, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hc := (rescaled_smooth hB hr).comp L.contDiff.contDiffOn
    (mapsTo_preimage L (punctured E))
  have ha := hc.contDiffAt ((isOpen_punctured.preimage L.continuous).mem_nhds hxL)
  rw [he, iteratedFDeriv_const_smul_apply' (ha.of_le (by simp)), norm_smul, Real.norm_eq_abs,
    abs_of_pos hr]
  calc
    _ ≤ r * (‖iteratedFDeriv ℝ j (rescaled r B) (L x)‖ * ‖L‖ ^ j) :=
      mul_le_mul_of_nonneg_left (norm_comp_linear L isOpen_punctured (rescaled_smooth hB hr) hxL j)
        hr.le
    _ ≤ r * (‖iteratedFDeriv ℝ j (rescaled r B) (L x)‖ * (r⁻¹) ^ j) := by gcongr
    _ = _ := by
      rw [show L x = r⁻¹ • x from rfl]
      rw [zpow_sub₀ hr.ne', zpow_one, zpow_natCast, div_eq_mul_inv, inv_pow]
      ring

private theorem derivative_bound (D j : ℕ) :
    ∃ C > 0, ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
      (a : EuclideanSpace ℝ (Fin D)) (b : ℕ → ℝ) (B : ℝ × EuclideanSpace ℝ (Fin D) → V),
      ConeProfile b B → ∀ x ≠ a, ‖iteratedFDeriv ℝ j (cone a B) x‖ ≤
        C * (∑ i ∈ Finset.range (j + 1), b i) * ‖x - a‖ ^ (1 - (j : ℤ)) := by
  obtain ⟨C, hC, hunit⟩ := unit_bound D j
  refine ⟨C, hC, ?_⟩
  intro V _ _ a b B hB x hx
  have he : cone a B = fun y ↦ cone 0 B (y - a) := by
    funext y
    simp only [cone, sub_zero]
  rw [he, iteratedFDeriv_comp_sub]
  let u := x - a
  have hu : u ≠ 0 := sub_ne_zero.mpr hx
  have hr : 0 < ‖u‖ := norm_pos_iff.mpr hu
  change ‖iteratedFDeriv ℝ j (cone 0 B) u‖ ≤
    C * (∑ i ∈ Finset.range (j + 1), b i) * ‖u‖ ^ (1 - (j : ℤ))
  by_cases hm : ‖u‖ ≤ 1
  · have hn : ‖‖u‖⁻¹ • u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']
    exact (inverse_scale j hr hu hB).trans
      (mul_le_mul_of_nonneg_right (hunit V b B hB ‖u‖ ⟨hr, hm⟩ _ hn) (by positivity))
  · have hevent : cone (0 : EuclideanSpace ℝ (Fin D)) B =ᶠ[nhds u] fun _ ↦ 0 := by
      filter_upwards [((isOpen_lt continuous_const continuous_norm).mem_nhds
        (show u ∈ {y | (1 : ℝ) < ‖y‖} from lt_of_not_ge hm))] with y hy
      have hy' : 1 < ‖y‖ := hy
      have hp : polar 1 y ∈ polarDomain _ := polar_mem one_pos (norm_pos_iff.mp (by linarith))
      have hz := hB.2.2 _ hp (by simpa [polar] using hy'.le)
      simp only [polar, one_mul] at hz
      simp only [cone, sub_zero, hz, smul_zero]
    have hz := (hevent.iteratedFDeriv ℝ j).eq_of_nhds
    rw [hz]
    have hzero : ‖iteratedFDeriv ℝ j (fun _ : EuclideanSpace ℝ (Fin D) ↦ (0 : V)) u‖ = 0 := by
      cases j with
      | zero => simp
      | succ n => rw [iteratedFDeriv_succ_const]; simp
    rw [hzero]
    have hb := profile_nonneg hB hu
    exact mul_nonneg (mul_nonneg hC.le (Finset.sum_nonneg fun i _ ↦ hb i)) (zpow_nonneg hr.le _)

private theorem profile_nonneg_of_dim {D : ℕ} (hD : 1 ≤ D) {b : ℕ → ℝ}
    {B : ℝ × EuclideanSpace ℝ (Fin D) → V} (hB : ConeProfile b B) : ∀ i, 0 ≤ b i := by
  let u : EuclideanSpace ℝ (Fin D) := PiLp.single 2 (⟨0, hD⟩ : Fin D) 1
  have hn : ‖u‖ = 1 := by simp [u]
  have hu : u ≠ 0 := by
    intro h
    simp [h] at hn
  exact profile_nonneg hB hu

private theorem cone_norm_le (a x : E) {b : ℕ → ℝ} {B : ℝ × E → V} (hB : ConeProfile b B) :
    ‖cone a B x‖ ≤ b 0 * ‖x - a‖ := by
  by_cases hx : x = a
  · simp [hx, cone]
  have hn := hB.2.1 0 _ (polar_mem one_pos (sub_ne_zero.mpr hx))
  simp only [norm_iteratedFDeriv_zero, polar, one_mul] at hn
  rw [cone, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)

end Cone

open Cone in
public theorem RegConeDerivatives.proof : RegConeDerivatives.Stmt := by
  intro D j hD
  obtain ⟨Cj, hCj, hj⟩ := derivative_bound D j
  obtain ⟨C₁, hC₁, h₁⟩ := derivative_bound D 1
  let C := 1 + Cj + C₁
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro V _ _ a b B hB
  have hb := profile_nonneg_of_dim hD hB
  have hs : IsOpen ({a}ᶜ : Set (EuclideanSpace ℝ (Fin D))) := isOpen_compl_singleton
  have hc := cone_smooth a hB
  refine ⟨hc, ?_, ?_⟩
  · intro x hx
    apply (hj V a b B hB x hx).trans
    have hsum : 0 ≤ ∑ i ∈ Finset.range (j + 1), b i := Finset.sum_nonneg fun i _ ↦ hb i
    gcongr
    dsimp [C]
    linarith
  · intro x y
    by_cases ha : a ∈ segment ℝ y x
    · have hd := dist_add_dist_of_mem_segment ha
      rw [dist_comm y a, dist_comm y x] at hd
      simp only [dist_eq_norm] at hd
      calc
        ‖cone a B x - cone a B y‖ ≤ ‖cone a B x‖ + ‖cone a B y‖ := norm_sub_le _ _
        _ ≤ b 0 * ‖x - a‖ + b 0 * ‖y - a‖ :=
          add_le_add (cone_norm_le a x hB) (cone_norm_le a y hB)
        _ = b 0 * ‖x - y‖ := by
          rw [← mul_add, norm_sub_rev x a, ← hd, add_comm, norm_sub_rev a y]
        _ ≤ C * (b 0 + b 1) * ‖x - y‖ := by
          have hC₀ : 1 ≤ C := by dsimp [C]; linarith
          have hsum : 0 ≤ b 0 + b 1 := add_nonneg (hb 0) (hb 1)
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          calc
            b 0 ≤ b 0 + b 1 := le_add_of_nonneg_right (hb 1)
            _ = 1 * (b 0 + b 1) := (one_mul _).symm
            _ ≤ _ := mul_le_mul_of_nonneg_right hC₀ hsum
    · have hne : ∀ z ∈ segment ℝ y x, z ≠ a := fun z hz he ↦ ha (he ▸ hz)
      have hf : ∀ z ∈ segment ℝ y x, DifferentiableAt ℝ (cone a B) z :=
        fun z hz ↦ (hc.contDiffAt (hs.mem_nhds (hne z hz))).differentiableAt (by simp)
      have hbound : ∀ z ∈ segment ℝ y x, ‖fderiv ℝ (cone a B) z‖ ≤ C * (b 0 + b 1) := by
        intro z hz
        have hh := h₁ V a b B hB z (hne z hz)
        norm_num [Finset.sum_range_succ] at hh
        exact hh.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith)
          (add_nonneg (hb 0) (hb 1)))
      exact Convex.norm_image_sub_le_of_norm_fderiv_le hf hbound (convex_segment y x)
        (left_mem_segment ℝ y x) (right_mem_segment ℝ y x)

end BoundaryLayers
