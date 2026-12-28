/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SlowColumns.Affine
public import BoundaryLayers.Proofs.Regularity.SlowColumns.Family

/-! Uniform dissipation of the reduced family in the slow-pair lemma. -/

noncomputable section

namespace BoundaryLayers.SlowColumns

open Set

public theorem small_energy_error {K r L D : ℝ} (hK : 2 ≤ K)
    {l d b : ℕ} (hb : 2 * l + d + 6 ≤ b)
    (hr : |r| ≤ (K ^ b)⁻¹) (hL₀ : 0 ≤ L) (hD₀ : 0 ≤ D)
    (hL : L ≤ K ^ l) (hD : D ≤ K ^ d) :
    2 * |r| * L ^ 2 * D ≤ (K ^ 5)⁻¹ := by
  have hK0 : 0 < K := by linarith
  have hK1 : 1 ≤ K := by linarith
  let n := 2 * l + d
  have he : (K ^ l) ^ 2 * K ^ d = K ^ n := by rw [← pow_mul, ← pow_add, mul_comm l 2]
  calc
    _ ≤ 2 * (K ^ (n + 6))⁻¹ * (K ^ l) ^ 2 * K ^ d := by
      gcongr
      exact hr.trans (inv_anti₀ (pow_pos hK0 _) (pow_le_pow_right₀ hK1 hb))
    _ = 2 * (K ^ 6)⁻¹ := by
      rw [show 2 * (K ^ (n + 6))⁻¹ * (K ^ l) ^ 2 * K ^ d =
        2 * ((K ^ (n + 6))⁻¹ * ((K ^ l) ^ 2 * K ^ d)) by ring, he, pow_add]
      field_simp
    _ ≤ (K ^ 5)⁻¹ := by
      rw [show (6 : ℕ) = 5 + 1 by decide, pow_add, pow_one, mul_inv, mul_left_comm]
      exact (mul_le_iff_le_one_right (inv_pos.mpr (pow_pos hK0 _))).mpr
        ((mul_inv_le_iff₀ hK0).mpr (by simpa using hK))

public theorem graphDissipative_weaken {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {c c' C C' : ℝ} {D : V × V →L[ℂ] V × V}
    (h : GraphDissipative c C D) (hc : c' ≤ c) (hC : C ≤ C') : GraphDissipative c' C' D := by
  refine ⟨h.1.trans hC, fun z => (h.2 z).trans ?_⟩
  exact neg_le_neg (mul_le_mul_of_nonneg_right hc (by positivity))

public theorem lift_family_dissipative {σ E V F U W G : Type}
    [Fintype σ] [DecidableEq σ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] [FiniteDimensional ℂ W]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {K : ℝ} {e el ed : ℕ → ℕ} {Θ Θ₁ : Set E} {slow : σ → V →L[ℂ] U} {fast : F →L[ℂ] U}
    {o : ℝ × E → LayerOps U W G} {a : σ → ℝ × E → ℝ}
    {τ : σ → ℝ × E → V →L[ℂ] G} {b m : ℕ}
    (hK : 2 ≤ K) (h : PoleFamily K e Θ slow fast o a τ)
    (hΘ₁ : IsOpen Θ₁) (hsub : Θ₁ ⊆ Θ) (hb₀ : e 0 ≤ b) (hb₁ : 2 * el 0 + ed 0 + 6 ≤ b)
    (hm₁ : 5 ≤ m) (hm₂ : ed 0 ≤ m)
    (j : σ) (Y : ℝ × E → (V × V →L[ℂ] Complement V F j))
    (hY : ∀ x ∈ strip K b Θ₁,
      liftEquation slow fast j (o x) (τ j x) (Complex.I * (a j x : ℂ)) (x.1 : ℂ) (Y x) = 0)
    (hL : PowerBound (strip K b Θ₁) K el (fun x => normalizedCorrection slow fast j (Y x)))
    (hD : PowerBound (strip K b Θ₁) K ed
      (fun x => reducedGenerator (o x) (τ j x) (slow j) (normalizedCorrection slow fast j (Y x)))) :
    ∀ x ∈ strip K b Θ₁, GraphDissipative (K ^ m)⁻¹ (K ^ m)
      (reducedGenerator (o x) (τ j x) (slow j) (normalizedCorrection slow fast j (Y x))) := by
  have hK₀ : 0 < K := by linarith
  have hK₁ : 1 ≤ K := by linarith
  let L (x : ℝ × E) := normalizedCorrection slow fast j (Y x)
  let D (x : ℝ × E) := reducedGenerator (o x) (τ j x) (slow j) (L x)
  have hND (x : ℝ × E) (hx : x ∈ strip K b Θ₁) : ‖D x‖ ≤ K ^ m := by
    have hn : ‖D x‖ ≤ K ^ ed 0 := by simpa only [norm_iteratedFDeriv_zero] using hD.2 0 x hx
    exact hn.trans (pow_le_pow_right₀ hK₁ hm₂)
  have hNZ (x : ℝ × E) (hx : x ∈ strip K b Θ₁) (hr : x.1 ≠ 0) :
      GraphDissipative (K ^ m)⁻¹ (K ^ m) (D x) := by
    have hN : ‖L x‖ ≤ K ^ el 0 := by
      simpa only [norm_iteratedFDeriv_zero] using hL.2 0 x hx
    have hNd : ‖D x‖ ≤ K ^ ed 0 := by
      simpa only [norm_iteratedFDeriv_zero] using hD.2 0 x hx
    have hc : 2 * (K ^ 5)⁻¹ ≤ (K ^ 4)⁻¹ := by
      rw [show (5 : ℕ) = 4 + 1 by decide, pow_add, pow_one, mul_inv, mul_left_comm]
      exact (mul_le_iff_le_one_right (inv_pos.mpr (pow_pos hK₀ _))).mpr
        ((mul_inv_le_iff₀ hK₀).mpr (by simpa using hK))
    have hd := poleFamily_dissipative_nonzero hK h x (strip_mono hK₁ hb₀ hsub hx) hr j
      (Y x) (hY x hx) (by positivity) hc (hND x hx)
      (small_energy_error hK hb₁ (abs_lt.mpr hx.1).le (norm_nonneg (L x)) (norm_nonneg (D x)) hN hNd)
    exact graphDissipative_weaken hd
      (inv_anti₀ (pow_pos hK₀ _) (pow_le_pow_right₀ hK₁ hm₁)) le_rfl
  rintro ⟨r, θ⟩ hx
  by_cases hr : r = 0
  · subst r
    have hc := hD.1.continuousOn.continuousAt ((strip_open hΘ₁).mem_nhds hx)
    have hh₀ : ContinuousAt (fun r : ℝ => (r, θ)) 0 :=
      continuousAt_id.prodMk continuousAt_const
    have hh : ContinuousAt (fun r : ℝ => D (r, θ)) 0 := hc.comp (f := fun r : ℝ => (r, θ)) hh₀
    apply dissipative_at_zero (R := (K ^ b)⁻¹) (by positivity) _ hh (hND _ hx)
    intro r hr
    exact hNZ _ ⟨⟨(neg_lt_zero.mpr (by positivity)).trans hr.1, hr.2⟩, hx.2⟩ hr.1.ne'
  · exact hNZ _ hx hr

end BoundaryLayers.SlowColumns
