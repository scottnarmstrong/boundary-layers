/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Pole
import BoundaryLayers.Proofs.Regularity.FastColumns.RadialDivision
import Mathlib.Topology.MetricSpace.Thickening

/-! Recovering the polar fast columns from general fast continuation. -/

noncomputable section

open ContinuousLinearMap Set Filter NormedSpace
open scoped ContDiff Topology

namespace BoundaryLayers

public theorem RegFastColumns.of_inputs (cont : RegFastContinuation.Stmt) : RegFastColumns.Stmt := by
  intro e
  obtain ⟨b, e', heb, cont⟩ := cont e
  let q := FastColumns.radialExponent e'
  refine ⟨b, fun j => max (e' j) (q j), heb, ?_⟩
  intro σ E V F U W G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    K Θ Θ' slow fast o a τ hK hf hΘ' hball
  have hK₁ : 1 ≤ K := by linarith
  have hK₀ : 0 < K := by linarith
  let r := (K ^ b)⁻¹
  let R := (K ^ e 0)⁻¹
  let S := Ioo (-R) R ×ˢ Θ
  let Z : Set (ℝ × E) := {0} ×ˢ Θ'
  let S' := Ioo (-r) r ×ˢ Θ'
  have hr : 0 < r := by dsimp [r]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hΘ : Θ' ⊆ Θ := fun θ hθ => hball θ hθ (Metric.mem_ball_self hR)
  have hS : IsOpen S := isOpen_Ioo.prod hf.isOpen
  have hZ (x : ℝ × E) (hx : x ∈ Z) : x.1 = 0 ∧ x.2 ∈ Θ' := ⟨hx.1, hx.2⟩
  have hSB (x : ℝ × E) (hx : x ∈ Z) : Metric.ball x R ⊆ S := by
    intro y hy
    have hy' := Metric.mem_ball.mp hy
    rw [Prod.dist_eq, max_lt_iff, (hZ x hx).1, Real.dist_eq, sub_zero] at hy'
    exact ⟨abs_lt.mp hy'.1, hball _ (hZ x hx).2 hy'.2⟩
  have hzS (x : ℝ × E) (hx : x ∈ Z) : x ∈ S := hSB x hx (Metric.mem_ball_self hR)
  have hmode (x : ℝ × E) (hx : x ∈ Z) :
      (∀ j v, (o x).tangent (slow j v) = 0) ∧
      (∀ j v, (o x).phase (slow j v) = (Complex.I * (a j x : ℂ)) • slow j v) ∧
      (∀ j v f, inner ℂ (slow j v) ((o x).phase (fast f)) = 0) ∧
      (∀ f, K⁻¹ * ‖f‖ ≤ ‖(o x).tangent (fast f)‖) := by
    have hxS := hzS x hx
    refine ⟨?_, hf.phase_slow x hxS, hf.phase_fast x hxS, hf.fast_lower x hxS⟩
    intro j v
    rw [hf.tangent_slow x hxS, (hZ x hx).1, Complex.ofReal_zero, zero_smul]
  obtain ⟨P, H, X, g, hP, hH, hX, hzH, hrig, hInv⟩ :=
    cont σ (ℝ × E) V F U W G K S Z slow fast o a hK hf.split hf.card_le hS hf.layer
      hf.normal_bound hf.tangent_bound hf.phase_bound hf.embed_bound hf.coeff_bound hSB hmode
  have hsubset : S' ⊆ Metric.thickening r Z := by
    intro x hx
    rw [Metric.thickening_eq_biUnion_ball]
    refine mem_iUnion₂.mpr ⟨(0, x.2), ⟨rfl, hx.2⟩, ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_self, Real.dist_eq, sub_zero]
    exact ⟨abs_lt.mpr hx.1, hr⟩
  have mono {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F₀ : ℝ × E → Y}
      (hp : PowerBound (Metric.thickening r Z) K e' F₀) : PowerBound S' K e' F₀ :=
    ⟨hp.1.mono hsubset, fun j x hx => hp.2 j x (hsubset hx)⟩
  obtain ⟨Q, hQ, hQH, hker⟩ := FastColumns.radial_division hr hK hΘ' H (mono hH)
    (fun θ hθ => hzH (0, θ) ⟨rfl, hθ⟩)
  have hrig' (θ : E) (hθ : θ ∈ Θ') (η : E) (hη : η ∈ Θ') :
      P (0, θ) = P (0, η) ∧ X (0, θ) = X (0, η) :=
    hrig (0, θ) ⟨rfl, hθ⟩ (0, η) ⟨rfl, hη⟩ (hf.rigid θ (hΘ hθ) η (hΘ hη))
  have hconst : ∃ (P₀ : F →L[ℂ] U) (X₀ : F →L[ℂ] F),
      ∀ θ ∈ Θ', P (0, θ) = P₀ ∧ X (0, θ) = X₀ := by
    by_cases h : Θ'.Nonempty
    · obtain ⟨η, hη⟩ := h
      exact ⟨P (0, η), X (0, η), fun θ hθ => hrig' θ hθ η hη⟩
    · exact ⟨0, 0, fun θ hθ => (h ⟨θ, hθ⟩).elim⟩
  obtain ⟨P₀, X₀, hconst⟩ := hconst
  have expand {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {p : ℕ → ℕ}
      {F₀ : ℝ × E → Y} (hh : PowerBound S' K p F₀) (hp : ∀ j, p j ≤ max (e' j) (q j)) :
      PowerBound S' K (fun j => max (e' j) (q j)) F₀ :=
    ⟨hh.1, fun j x hx => (hh.2 j x hx).trans (pow_le_pow_right₀ hK₁ (hp j))⟩
  refine ⟨P, Q, X, g, P₀, X₀, expand (mono hP) (fun _ => le_max_left _ _),
    expand hQ (fun _ => le_max_right _ _), expand (mono hX) (fun _ => le_max_left _ _), hconst, ?_⟩
  intro x hx
  obtain ⟨hpos, horth, heq, hdecay⟩ := hInv x (hsubset hx)
  let T := ((compL ℂ F U F) (adjoint fast)).restrictScalars ℝ
  have hzero (y : ℝ × E) (hy : y ∈ S') : T (H y) = 0 :=
    ContinuousLinearMap.ext fun f => ((hInv y (hsubset hy)).2.1 f).2
  have hqzero : T (Q x) = 0 := hker _ T hzero x hx
  have hreplace (f : F) : (x.1 : ℂ) • Q x f = H x f :=
    congrArg (fun L : F →L[ℂ] U => L f) (hQH x hx)
  refine ⟨hpos, fun f => ⟨(horth f).1, congrArg (fun L : F →L[ℂ] F => L f) hqzero⟩, ?_, ?_⟩
  · intro f
    simpa only [hreplace] using heq f
  · intro f
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (g := fun t : ℝ => K ^ b * Real.exp (-(t * (K ^ b)⁻¹)) * ‖f‖)
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · exact (eventually_ge_atTop 0).mono fun t ht => (exp ((t : ℂ) • g x)).le_of_opNorm_le (hdecay t ht) f
    · have hd : Tendsto (fun t : ℝ => Real.exp (-(t * (K ^ b)⁻¹))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const (by positivity))
      simpa only [mul_zero, zero_mul] using (hd.const_mul (K ^ b)).mul_const ‖f‖

end BoundaryLayers
