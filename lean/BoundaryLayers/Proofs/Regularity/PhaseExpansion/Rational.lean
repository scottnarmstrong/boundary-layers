/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Main.Points
import BoundaryLayers.Proofs.Regularity.Uniform.Polar
import all BoundaryLayers.Proofs.Regularity.Points.Main
import all BoundaryLayers.Proofs.Regularity.PhaseExpansion.Derivative
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import BoundaryLayers.Proofs.Regularity.Series.Poles

/-! Quantitative polar expansions and the differentiability criterion at rational normals. -/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers.PhaseExpansionProof

variable {D : ℕ} {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace W] in
private theorem uniform_polar_limit {P : ℝ → E → W} {a : ℕ → E → W} {A : ℕ → ℝ}
    (h : ∀ i r y, 0 < r → r ≤ 1 / 2 →
      ‖P r y - ∑ j ∈ Finset.range (i + 1), r ^ j • a j y‖ ≤ A i * r ^ (i + 1))
    (i : ℕ) :
    TendstoUniformly (fun n : ℕ => fun y =>
      ((1 / ((n : ℝ) + 2)) ^ i)⁻¹ •
        (P (1 / ((n : ℝ) + 2)) y -
          ∑ j ∈ Finset.range i, (1 / ((n : ℝ) + 2)) ^ j • a j y)) (a i) atTop := by
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr' (n : ℕ) : r n ≤ 1 / 2 := by
    dsimp [r]
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlim : Tendsto r atTop (𝓝 0) := by
    simpa [r, Function.comp_def, Nat.cast_add, add_assoc, one_add_one_eq_two] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hsmall : Tendsto (fun n => A i * r n) atTop (𝓝 0) := by
    simpa using hlim.const_mul (A i)
  filter_upwards [hsmall.eventually_lt_const hε] with n hn y
  rw [dist_comm, dist_eq_norm]
  change ‖(r n ^ i)⁻¹ • (P (r n) y - ∑ j ∈ Finset.range i, r n ^ j • a j y) - a i y‖ < ε
  have he :
      (r n ^ i)⁻¹ • (P (r n) y - ∑ j ∈ Finset.range i, r n ^ j • a j y) - a i y =
        (r n ^ i)⁻¹ • (P (r n) y - ∑ j ∈ Finset.range (i + 1), r n ^ j • a j y) := by
    simp only [Finset.sum_range_succ, ← sub_sub, smul_sub, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero _ (hr n).ne'), one_smul]
  rw [he, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (h i (r n) y (hr n) (hr' n)) (by positivity)).trans_lt ?_
  simpa [pow_succ, ← mul_assoc, mul_left_comm (A i), inv_mul_cancel_left₀ (pow_ne_zero _ (hr n).ne')]
    using hn

omit [CompleteSpace W] in
private theorem polar_phase_compatible {P : ℝ → E → W} {a : ℕ → E → W}
    {b : ℕ → E → E →L[ℝ] W} {A B : ℕ → ℝ}
    (hP : ∀ r, 0 < r → r ≤ 1 / 2 → ContDiff ℝ ∞ (P r))
    (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (h : ∀ i r y, 0 < r → r ≤ 1 / 2 →
      ‖P r y - ∑ j ∈ Finset.range (i + 1), r ^ j • a j y‖ ≤ A i * r ^ (i + 1))
    (hb : ∀ i r y, 0 < r → r ≤ 1 / 2 →
      ‖fderiv ℝ (P r) y - ∑ j ∈ Finset.range (i + 1), r ^ j • b j y‖ ≤ B i * r ^ (i + 1)) :
    ∀ i y, fderiv ℝ (a i) y = b i y := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)
    have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
    have hr' (n : ℕ) : r n ≤ 1 / 2 := by dsimp [r]; gcongr; linarith [Nat.cast_nonneg (α := ℝ) n]
    let f (n : ℕ) : E → W := fun y => (r n ^ i)⁻¹ •
      (P (r n) y - ∑ j ∈ Finset.range i, r n ^ j • a j y)
    have hf n : ContDiff ℝ ∞ (f n) := by
      have hsum : ContDiff ℝ ∞ (fun y => ∑ j ∈ Finset.range i, r n ^ j • a j y) :=
        ContDiff.sum fun j _ => (ha j).const_smul _
      exact
        ((hP _ (hr n) (hr' n)).sub hsum).const_smul ((r n ^ i)⁻¹)
    have he n y : fderiv ℝ (f n) y =
        (r n ^ i)⁻¹ • (fderiv ℝ (P (r n)) y - ∑ j ∈ Finset.range i, r n ^ j • b j y) := by
      have hd j : Differentiable ℝ (fun y => r n ^ j • a j y) := (ha j).differentiable (by simp) |>.const_smul _
      dsimp only [f]
      have hsub : DifferentiableAt ℝ
          (fun t => P (r n) t - ∑ j ∈ Finset.range i, r n ^ j • a j t) y :=
        ((hP _ (hr n) (hr' n)).differentiable (by simp) y).fun_sub
          (DifferentiableAt.fun_sum fun j _ => hd j y)
      rw [fderiv_fun_const_smul hsub,
        fderiv_fun_sub ((hP _ (hr n) (hr' n)).differentiable (by simp) y)
          (DifferentiableAt.fun_sum fun j _ => hd j y), fderiv_fun_sum (fun j _ => hd j y)]
      congr 2
      exact Finset.sum_congr rfl fun j hj => (fderiv_const_smul ((ha j).differentiable (by simp) y) _).trans
        (congrArg (_ • ·) (ih j (Finset.mem_range.mp hj) y))
    have hU : TendstoUniformly (fun n => fderiv ℝ (f n)) (b i) atTop :=
      by
        have heq : (fun n => fderiv ℝ (f n)) = _ := funext fun n => funext (he n)
        rw [heq]
        exact uniform_polar_limit hb i
    intro y
    exact (hasFDerivAt_of_tendstoUniformly hU (fun n z => ((hf n).differentiable (by simp) z).hasFDerivAt)
      (fun z => (uniform_polar_limit h i).tendsto_at z) y).fderiv


private theorem polar_remainder (D : ℕ) (hD : 1 ≤ D) :
    ∃ H : ℕ → ℝ, (∀ l, 0 ≤ H l) ∧
    ∀ (C : ℕ → ℕ → ℝ) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      {e K₀ B K}, IsFrame e → KernelSeries (D := D) (W := W) C e K₀ B K →
      ∀ k, PrimitiveVector k → ∃ β : ℕ → Point D × Point (D + 1) → W,
        (∀ i, ContDiffOn ℝ ∞ (β i) (shell D ×ˢ univ)) ∧
        (∀ i θ, Periodic fun y => β i (θ, y)) ∧
        (∀ θ y, β 0 (θ, y) = K (direction k) y) ∧
        ∀ l s r θ y, 0 < r → r ≤ 1 / 2 → ‖θ‖ = 1 →
          ‖iteratedFDeriv ℝ s (fun y => K (capPoint (direction k) (e k) (r • θ)) y -
            ∑ i ∈ Finset.range (l + 1), r ^ i • β i (θ, y)) y‖ ≤
            H l * Uniform.table D 1 l (fun j N => C (j + s) N) *
              ‖lattice k‖ ^ l * r ^ (l + 1) := by
  obtain ⟨H, hH, hpolar⟩ := Uniform.finite_polar D hD
  refine ⟨H, hH, ?_⟩
  have hraw (C : ℕ → ℕ → ℝ) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      {e K₀ B K} (he : IsFrame e) (hK : KernelSeries (D := D) (W := W) C e K₀ B K)
      {k} (hk : PrimitiveVector k) :
      ∃ β : ℕ → Point D × Point (D + 1) → W,
        (∀ i, ContDiffOn ℝ ∞ (β i) (shell D ×ˢ univ)) ∧
        (∀ i θ, Periodic fun y => β i (θ, y)) ∧
        (∀ θ y, β 0 (θ, y) = K (direction k) y) ∧
        ∀ l r θ y, 0 < r → r ≤ 1 / 2 → ‖θ‖ = 1 →
          ‖K (capPoint (direction k) (e k) (r • θ)) y -
            ∑ i ∈ Finset.range (l + 1), r ^ i • β i (θ, y)‖ ≤
            H l * Uniform.table D 1 l C * ‖lattice k‖ ^ l * r ^ (l + 1) := by
    obtain ⟨R, hR, hExp⟩ := hpolar C
    obtain ⟨β, hs, hp, hz, hb⟩ := hExp W e K₀ B K he hK k hk
    exact ⟨β, hs, hp, hz, fun l r θ y hr hr' hθ => (hb l r θ y hr hr' hθ).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hR l).2 (by positivity)) (by positivity))⟩
  have hall (s : ℕ) (C : ℕ → ℕ → ℝ) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      {e K₀ B K} (he : IsFrame e) (hK : KernelSeries (D := D) (W := W) C e K₀ B K)
      {k} (hk : PrimitiveVector k) {θ : Point D} (hθ : ‖θ‖ = 1)
      (a : ℕ → Point (D + 1) → W) (ha : ∀ i, ContDiff ℝ ∞ (a i))
      (h : ∀ i r y, 0 < r → r ≤ 1 / 2 →
        ‖K (capPoint (direction k) (e k) (r • θ)) y -
          ∑ j ∈ Finset.range (i + 1), r ^ j • a j y‖ ≤
          H i * Uniform.table D 1 i C * ‖lattice k‖ ^ i * r ^ (i + 1)) :
      ∀ l r y, 0 < r → r ≤ 1 / 2 →
        ‖iteratedFDeriv ℝ s (fun y => K (capPoint (direction k) (e k) (r • θ)) y -
          ∑ j ∈ Finset.range (l + 1), r ^ j • a j y) y‖ ≤
          H l * Uniform.table D 1 l (fun j N => C (j + s) N) *
            ‖lattice k‖ ^ l * r ^ (l + 1) := by
    induction s generalizing W C with
    | zero => simpa only [norm_iteratedFDeriv_zero, Nat.add_zero] using h
    | succ s ih =>
      let C' (j N : ℕ) := C (j + 1) N
      obtain ⟨hKs, hK'⟩ := kernel_phase_deriv hK
      obtain ⟨b, hbs, _, _, hb⟩ := hraw C' (Point (D + 1) →L[ℝ] W) he hK' hk
      have hP (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1 / 2) :
          ContDiff ℝ ∞ (K (capPoint (direction k) (e k) (r • θ))) := by
        apply (hKs _ (Series.norm_capPoint (Series.norm_direction hk) (he k) ?_)).1
        rw [norm_smul, Real.norm_of_nonneg hr.le, hθ, mul_one]
        linarith
      have hs (i : ℕ) : ContDiff ℝ ∞ (fun y => b i (θ, y)) := by
        rw [← contDiffOn_univ]
        exact (hbs i).comp (contDiff_const.prodMk contDiff_id).contDiffOn
          (fun y _ => ⟨by norm_num [shell, hθ], mem_univ y⟩)
      have hB := polar_phase_compatible hP ha h (fun i r y hr hr' => hb i r θ y hr hr' hθ)
      have hb' : ∀ i r y, 0 < r → r ≤ 1 / 2 →
          ‖fderiv ℝ (K (capPoint (direction k) (e k) (r • θ))) y -
            ∑ j ∈ Finset.range (i + 1), r ^ j • fderiv ℝ (a j) y‖ ≤
            H i * Uniform.table D 1 i C' * ‖lattice k‖ ^ i * r ^ (i + 1) := by
        intro i r y hr hr'
        simpa only [hB] using hb i r θ y hr hr' hθ
      intro l r y hr hr'
      have hd : ∀ j, Differentiable ℝ (fun y => r ^ j • a j y) := fun j =>
        (ha j).differentiable (by simp) |>.const_smul _
      have hf :
          fderiv ℝ (fun y => K (capPoint (direction k) (e k) (r • θ)) y -
            ∑ j ∈ Finset.range (l + 1), r ^ j • a j y) =
          fun y => fderiv ℝ (K (capPoint (direction k) (e k) (r • θ))) y -
            ∑ j ∈ Finset.range (l + 1), r ^ j • fderiv ℝ (a j) y := by
        funext y
        rw [fderiv_fun_sub ((hP r hr hr').differentiable (by simp) y)
          (DifferentiableAt.fun_sum fun j _ => hd j y), fderiv_fun_sum (fun j _ => hd j y)]
        congr 1
        exact Finset.sum_congr rfl fun j _ => fderiv_const_smul ((ha j).differentiable (by simp) y) _
      rw [← norm_iteratedFDeriv_fderiv, hf]
      simpa only [C', Nat.add_right_comm, Nat.add_assoc] using
        ih C' (Point (D + 1) →L[ℝ] W) hK' (fun j => fderiv ℝ (a j))
          (fun j => (ha j).fderiv_right (m := ∞) (by simp)) hb' l r y hr hr'
  intro C W _ _ _ e K₀ B K he hK k hk
  obtain ⟨β, hs, hp, h0, hb⟩ := hraw C W he hK hk
  refine ⟨β, hs, hp, h0, fun l s r θ y hr hr' hθ => ?_⟩
  refine hall s C W he hK hk hθ (fun i y => β i (θ, y)) (fun i => ?_)
    (fun i r y hr hr' => hb i r θ y hr hr' hθ) l r y hr hr'
  rw [← contDiffOn_univ]
  exact (hs i).comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun y _ => ⟨by norm_num [shell, hθ], mem_univ y⟩)


omit [CompleteSpace W] in
private theorem extend_polar {b : Point D × Point (D + 1) → W}
    (hb : ContDiffOn ℝ ∞ b (shell D ×ˢ univ)) (hp : ∀ θ, Periodic fun y => b (θ, y)) :
    ∃ B : Point D × Point (D + 1) → W, ContDiff ℝ ∞ B ∧
      (∀ θ, Periodic fun y => B (θ, y)) ∧ ∀ θ, ‖θ‖ = 1 → ∀ y, B (θ, y) = b (θ, y) := by
  let χ (θ : Point D) := Real.smoothTransition (4 * ‖θ‖ ^ 2 - 2) *
    Real.smoothTransition (4 - 2 * ‖θ‖ ^ 2)
  have hχ : ContDiff ℝ ∞ χ :=
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp
        (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ))))
  refine ⟨fun z => χ z.1 • b z, contDiff_iff_contDiffAt.mpr fun z => ?_,
    fun θ y k => congrArg (χ θ • ·) (hp θ y k), fun θ hθ y => ?_⟩
  · by_cases hz : z.1 ∈ shell D
    · exact (hχ.comp contDiff_fst).contDiffAt.smul
        (hb.contDiffAt (((Series.isOpen_shell D).prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩))
    apply (contDiffAt_const (c := (0 : W))).congr_of_eventuallyEq
    have he : ‖z.1‖ ≤ 1 / 2 ∨ 2 ≤ ‖z.1‖ := by
      simpa only [shell, mem_ofPred_eq, not_and_or, not_lt] using hz
    rcases he with h | h
    · have hev : ∀ᶠ w : Point D × Point (D + 1) in 𝓝 z, ‖w.1‖ < (2 : ℝ) / 3 :=
        (continuous_norm.comp continuous_fst).continuousAt.eventually_lt continuousAt_const
          (show ‖z.1‖ < (2 : ℝ) / 3 by linarith)
      filter_upwards [hev] with w hw
      have hle : 4 * ‖w.1‖ ^ 2 - 2 ≤ 0 := by nlinarith [norm_nonneg w.1]
      simp [χ, Real.smoothTransition.zero_of_nonpos hle]
    · have hev : ∀ᶠ w : Point D × Point (D + 1) in 𝓝 z, (3 : ℝ) / 2 < ‖w.1‖ :=
        continuousAt_const.eventually_lt (continuous_norm.comp continuous_fst).continuousAt
          (show (3 : ℝ) / 2 < ‖z.1‖ by linarith)
      filter_upwards [hev] with w hw
      have hle : 4 - 2 * ‖w.1‖ ^ 2 ≤ 0 := by nlinarith
      simp [χ, Real.smoothTransition.zero_of_nonpos hle]
  · have h₁ : Real.smoothTransition 2 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    norm_num [χ, hθ, h₁]

omit [CompleteSpace W] in
private theorem capCriterion {ν : Point (D + 1)} {e : Point D →ₗᵢ[ℝ] Point (D + 1)}
    (hν : ‖ν‖ = 1) (he : ∀ θ, inner ℝ ν (e θ) = 0)
    {K : Point (D + 1) → Point (D + 1) → W} {b : Point (D + 1) → Point (D + 1) → W}
    (hb : ∀ w, ‖w‖ = 1 → inner ℝ ν w = 0 → TorusSmooth (b w))
    {M : ℕ → ℝ} (hM : ∀ s, 0 ≤ M s)
    (hrem : ∀ s w r y, ‖w‖ = 1 → inner ℝ ν w = 0 → 0 < r → r ≤ 1 / 2 →
      ‖iteratedFDeriv ℝ s (fun t => K (nearPoint ν w r) t - K ν t - r • b w t) y‖ ≤ M s * r ^ 2) :
    PhaseDifferentiableAt K ν ↔
      ∃ L : Point (D + 1) →ₗ[ℝ] (Point (D + 1) → W),
        ∀ w, ‖w‖ = 1 → inner ℝ ν w = 0 → b w = L w := by
  let p := e.toContinuousLinearMap.adjoint
  have hpν : p ν = 0 := by
    apply ext_inner_right ℝ
    intro θ
    rw [inner_zero_left, ContinuousLinearMap.adjoint_inner_left]
    exact he θ
  have hpe (θ : Point D) : p (e θ) = θ := DFunLike.congr_fun e.adjoint_comp_self θ
  constructor
  · rintro ⟨L, _, hL⟩
    refine ⟨L, fun w hw hwo => ?_⟩
    funext y
    have hdist r (hr : 0 ≤ r) (hr' : r ≤ 1 / 2) : ‖nearPoint ν w r - ν‖ ≤ 2 * r := by
      obtain ⟨hat, hcap⟩ := PointExpansion.nearPoint_eq_capPoint e hν he hw hwo hr
      have hnorm : ‖r • p w‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr, hat, mul_one]
      rw [← hcap]
      simpa only [hnorm] using
        Series.dist_capPoint_le (e := e) hν (show ‖r • p w‖ ≤ 1 by rw [hnorm]; linarith)
    have hn r (hr : 0 ≤ r) (hr' : r ≤ 1 / 2) : ‖nearPoint ν w r‖ = 1 := by
      obtain ⟨hat, hcap⟩ := PointExpansion.nearPoint_eq_capPoint e hν he hw hwo hr
      rw [← hcap]
      apply Series.norm_capPoint hν he
      rw [norm_smul, Real.norm_of_nonneg hr, hat, mul_one]
      linarith
    refine sub_eq_zero.mp (norm_le_zero_iff.mp ?_)
    apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    obtain ⟨δ, hδ, hδ'⟩ := hL 0 (ε / 4) (by positivity)
    let A := M 0 + ‖L ν y‖
    have hA : 0 ≤ A := add_nonneg (hM 0) (norm_nonneg _)
    let r := min (min (δ / 2) (1 / 2)) (ε / (2 * (A + 1)))
    have hr : 0 < r := lt_min (lt_min (by positivity) (by norm_num)) (by positivity)
    have hr' : r ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hd : 2 * r ≤ δ := by
      have h : r ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    have heps : r * (2 * (A + 1)) ≤ ε :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have hs := hδ' _ (hn r hr.le hr') ((hdist r hr.le hr').trans hd) y
    rw [norm_iteratedFDeriv_zero] at hs
    have ht := hrem 0 w r y hw hwo hr hr'
    rw [norm_iteratedFDeriv_zero] at ht
    have hsqrt : |√(1 - r ^ 2) - 1| ≤ r ^ 2 := by
      have hh : 0 ≤ 1 - r ^ 2 := by nlinarith
      have hsq := Real.sq_sqrt hh
      have hle : √(1 - r ^ 2) ≤ 1 := (Real.sqrt_le_iff).2 ⟨by norm_num, by nlinarith⟩
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      nlinarith [mul_nonneg (Real.sqrt_nonneg (1 - r ^ 2)) (sub_nonneg.mpr hle)]
    have hLn : L (nearPoint ν w r - ν) y =
        r • L w y + (√(1 - r ^ 2) - 1) • L ν y := by
      have heq : nearPoint ν w r - ν = r • w + (√(1 - r ^ 2) - 1) • ν := by
        simp only [nearPoint, sub_smul, one_smul]
        abel
      rw [heq, map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
    have hf :
        r • (b w y - L w y) =
          (K (nearPoint ν w r) y - K ν y - L (nearPoint ν w r - ν) y) -
          (K (nearPoint ν w r) y - K ν y - r • b w y) +
          (√(1 - r ^ 2) - 1) • L ν y := by
      rw [hLn, smul_sub]
      abel
    have hbound : r * ‖b w y - L w y‖ ≤ ε * r := by
      rw [← show ‖r • (b w y - L w y)‖ = r * ‖b w y - L w y‖ by
        rw [norm_smul, Real.norm_of_nonneg hr.le], hf]
      refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) (le_refl _)).trans ?_)
      rw [norm_smul, Real.norm_eq_abs]
      refine (add_le_add (add_le_add (hs.trans (mul_le_mul_of_nonneg_left
        (hdist r hr.le hr') (by positivity))) ht)
        (mul_le_mul_of_nonneg_right hsqrt (norm_nonneg _))).trans ?_
      have hAr : r * A ≤ ε / 2 := by nlinarith
      dsimp [A] at hAr
      nlinarith [mul_le_mul_of_nonneg_right hAr hr.le]
    exact le_of_mul_le_mul_left (by rwa [mul_comm ε r] at hbound) hr
  · rintro ⟨L, hL⟩
    let L' := L.comp (e.toLinearMap.comp p.toLinearMap)
    have hLd (v : Point (D + 1)) : TorusSmooth (L' v) := by
      by_cases hv : p v = 0
      · have : L' v = 0 := by simp [L', hv]
        rw [this]
        exact ⟨contDiff_const, fun _ _ => rfl⟩
      let θ := ‖p v‖⁻¹ • p v
      have hv' : 0 < ‖p v‖ := norm_pos_iff.mpr hv
      have hθ : ‖θ‖ = 1 := by
        rw [show θ = ‖p v‖⁻¹ • p v from rfl, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hv'.le), inv_mul_cancel₀ hv'.ne']
      have hrep : p v = ‖p v‖ • θ := by
        rw [show θ = ‖p v‖⁻¹ • p v from rfl, smul_smul, mul_inv_cancel₀ hv'.ne', one_smul]
      have hw : ‖e θ‖ = 1 := (e.norm_map θ).trans hθ
      have h := hb (e θ) hw (he θ)
      have heq : L' v = ‖p v‖ • b (e θ) := by
        change L (e (p v)) = _
        conv_lhs => rw [hrep]
        rw [map_smul, map_smul, ← hL _ hw (he θ)]
      rw [heq]
      exact ⟨h.1.const_smul _, fun y k => congrArg (‖p v‖ • ·) (h.2 y k)⟩
    refine ⟨L', hLd, fun s ε hε => ?_⟩
    let δ := min (1 / 2) (ε / (M s + 1))
    have hMs := hM s
    refine ⟨δ, lt_min (by norm_num) (by positivity), fun n hn hd y => ?_⟩
    have hd' : ‖n - ν‖ ≤ 1 / 2 := hd.trans (min_le_left _ _)
    have hi : 0 < inner ℝ ν n := by
      have h := real_inner_le_norm ν (ν - n)
      rw [hν, one_mul, norm_sub_rev, inner_sub_right, real_inner_self_eq_norm_sq, hν] at h
      linarith
    let r := ‖p n‖
    have hrd : r ≤ ‖n - ν‖ := Series.adjoint_norm_le_dist he n
    have rhalf : r ≤ 1 / 2 := hrd.trans hd'
    have hcap := Series.capPoint_adjoint hν he hn hi
    by_cases hpn : p n = 0
    · have hnν : n = ν := by simpa [p, hpn, capPoint] using hcap.symm
      subst n
      simp
    have hr : 0 < r := norm_pos_iff.mpr hpn
    let θ := r⁻¹ • p n
    have hθ : ‖θ‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
    have hpn' : r • θ = p n := by
      simp only [θ, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    have hn' : n = nearPoint ν (e θ) r := by
      have hc := PointExpansion.nearPoint_eq_capPoint e hν he ((e.norm_map θ).trans hθ) (he θ) hr.le
      rw [show e.toContinuousLinearMap.adjoint (e θ) = θ from hpe θ, hpn', hcap] at hc
      exact hc.2
    have heq : L' (n - ν) = r • b (e θ) := by
      change L (e (p (n - ν))) = _
      rw [map_sub, hpν, sub_zero, ← hpn', map_smul, map_smul, ← hL _ ((e.norm_map θ).trans hθ) (he θ)]
    simp only [heq, Pi.smul_apply]
    conv_lhs => rw [hn']
    refine (hrem s _ r y ((e.norm_map θ).trans hθ) (he θ) hr rhalf).trans ?_
    have hδ' : r ≤ ε / (M s + 1) := hrd.trans (hd.trans (min_le_right _ _))
    have hs' : M s * r ≤ ε := by
      have hm := (le_div_iff₀ (by positivity : 0 < M s + 1)).mp hδ'
      nlinarith
    calc
      M s * r ^ 2 = (M s * r) * r := by ring
      _ ≤ ε * ‖n - ν‖ := mul_le_mul hs' hrd hr.le hε.le


private def tableSize (D l s : ℕ) : ℕ := max (l + 2 + s) (l + (D + 1 + 2) + 1)

private theorem phase_table_le (D l s : ℕ) (C : ℕ → ℕ → ℝ) :
    Uniform.table D 1 l (fun j N => C (j + s) N) ≤
      2 * ∑ j ∈ Finset.range (tableSize D l s), ∑ N ∈ Finset.range (tableSize D l s), |C j N| := by
  classical
  let m := tableSize D l s
  let F (j : ℕ) := ∑ N ∈ Finset.range m, |C j N|
  have hcol (j N : ℕ) (hN : N < m) : |C j N| ≤ F j :=
    Finset.single_le_sum (fun t _ => abs_nonneg (C j t)) (Finset.mem_range.mpr hN)
  have hm₁ : l + 2 + s ≤ m := le_max_left _ _
  have hm₂ : l + (D + 1 + 2) + 1 ≤ m := le_max_right _ _
  rw [Uniform.table, Finset.mul_sum]
  have hsub : (Finset.range (l + 2)).image (· + s) ⊆ Finset.range m := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_range.mp hj
    exact Finset.mem_range.mpr (by omega)
  calc
    _ ≤ ∑ j ∈ Finset.range (l + 2), 2 * F (j + s) := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [one_mul, two_mul] using add_le_add (hcol (j + s) 0 (by omega))
        (hcol (j + s) (l + (D + 1 + 2)) (by omega))
    _ = ∑ j ∈ (Finset.range (l + 2)).image (· + s), 2 * F j := by
      rw [Finset.sum_image]
      exact fun _ _ _ _ h => Nat.add_right_cancel h
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by dsimp [F]; positivity)

private theorem phase_rational (D : ℕ) (hD : 1 ≤ D) :
    ∃ o : ℕ → ℕ → ℕ, ∃ c : ℕ → ℕ → ℝ,
    ∀ (C : ℕ → ℕ → ℝ) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      {e K₀ B K}, IsFrame e → KernelSeries (D := D) (W := W) C e K₀ B K →
      (∀ n, ‖n‖ = 1 → TorusSmooth (K n)) ∧
      (∀ k, PrimitiveVector k → ∃ β : ℕ → Point (D + 1) → Point (D + 1) → W,
        (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Point (D + 1) × Point (D + 1) => β i z.1 z.2)
          ({w | w ≠ 0} ×ˢ univ)) ∧
        (∀ i w, Periodic (β i w)) ∧ (∀ w, β 0 w = K (direction k)) ∧
        (∀ l s w r y, ‖w‖ = 1 → inner ℝ (direction k) w = 0 → 0 < r → r ≤ 1 / 2 →
          ‖iteratedFDeriv ℝ s
              (fun y => K (nearPoint (direction k) w r) y - ∑ i ∈ Finset.range (l + 1), r ^ i • β i w y) y‖ ≤
            (c l s * ∑ i ∈ Finset.range (o l s), ∑ N ∈ Finset.range (o l s), |C i N|) *
              ‖lattice k‖ ^ l * r ^ (l + 1)) ∧
        (PhaseDifferentiableAt K (direction k) ↔
          ∃ L : Point (D + 1) →ₗ[ℝ] (Point (D + 1) → W), ∀ w, ‖w‖ = 1 → inner ℝ (direction k) w = 0 → β 1 w = L w)) := by
  obtain ⟨H, hH, hExp⟩ := polar_remainder D hD
  refine ⟨tableSize D, fun l _ => 2 * H l, fun C W _ _ _ e K₀ B K he hK => ?_⟩
  have hKs := (kernel_phase_deriv hK).1
  refine ⟨hKs, fun k hk => ?_⟩
  obtain ⟨b, hb, hp, h0, hrem⟩ := hExp C W he hK k hk
  choose b' hb' hp' heq using fun i => extend_polar (hb i) (hp i)
  let p := (e k).toContinuousLinearMap.adjoint
  let β (i : ℕ) (w y : Point (D + 1)) := if i = 0 then K (direction k) y else b' i (p w, y)
  have hν := Series.norm_direction hk
  have hβ0 (w : Point (D + 1)) : β 0 w = K (direction k) := by funext y; simp [β]
  have hβs (i : ℕ) : ContDiff ℝ ∞ (fun z : Point (D + 1) × Point (D + 1) => β i z.1 z.2) := by
    by_cases hi : i = 0
    · simpa only [β, ite_eq_left hi, Function.comp_def] using ((hKs _ hν).1.comp contDiff_snd)
    · simpa only [β, ite_eq_right hi, Function.comp_def] using (hb' i).comp ((p.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have hβp (i : ℕ) (w : Point (D + 1)) : Periodic (β i w) := by
    by_cases hi : i = 0
    · subst i
      rw [hβ0]
      exact (hKs _ hν).2
    · simpa only [β, ite_eq_right hi] using hp' i (p w)
  have hbnd (l s : ℕ) (w : Point (D + 1)) (r : ℝ) (y : Point (D + 1))
      (hw : ‖w‖ = 1) (ho : inner ℝ (direction k) w = 0) (hr : 0 < r) (hr' : r ≤ 1 / 2) :
      ‖iteratedFDeriv ℝ s (fun y => K (nearPoint (direction k) w r) y -
        ∑ i ∈ Finset.range (l + 1), r ^ i • β i w y) y‖ ≤
        H l * Uniform.table D 1 l (fun j N => C (j + s) N) * ‖lattice k‖ ^ l * r ^ (l + 1) := by
    obtain ⟨hw', hc⟩ := PointExpansion.nearPoint_eq_capPoint (e k) hν (he k) hw ho hr.le
    have hbe (i : ℕ) (t : Point (D + 1)) : β i w t = b i (p w, t) := by
      by_cases hi : i = 0
      · subst i
        rw [hβ0, h0]
      · exact (ite_eq_right hi).trans (heq i (p w) hw' t)
    change capPoint (direction k) (e k) (r • p w) = nearPoint (direction k) w r at hc
    rw [← hc]
    simpa only [hbe] using hrem l s r (p w) y hr hr' hw'
  refine ⟨β, fun i => (hβs i).contDiffOn, hβp, hβ0, ?_, ?_⟩
  · intro l s w r y hw ho hr hr'
    refine (hbnd l s w r y hw ho hr hr').trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity))
    exact (mul_le_mul_of_nonneg_left (phase_table_le D l s C) (hH l)).trans_eq (by ring)
  · refine capCriterion hν (he k) (fun w _ _ => ⟨(hβs 1).comp (contDiff_const.prodMk contDiff_id),
      hβp 1 w⟩) (M := fun s => H 1 * Uniform.table D 1 1 (fun j N => C (j + s) N) *
        ‖lattice k‖) (fun s => mul_nonneg (mul_nonneg (hH 1) (Uniform.table_nonneg ..)) (norm_nonneg _))
      (fun s w r y hw ho hr hr' => ?_)
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, one_smul,
      hβ0, ← sub_sub, Nat.reduceAdd] using hbnd 1 s w r y hw ho hr hr'

end BoundaryLayers.PhaseExpansionProof
