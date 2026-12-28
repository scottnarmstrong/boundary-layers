/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Cones
import BoundaryLayers.Proofs.Regularity.Series.Slope

/-! Identification of the linear part from the limits of the finite slopes. -/

open Filter Set Topology

namespace BoundaryLayers.ConeGreen

/-- A quadratic remainder determines the right derivative. -/
public theorem slope_of_remainder {u : ℝ → ℝ} {a C : ℝ}
    (h : ∀ r, 0 < r → r ≤ 1 / 2 → ‖u r - (u 0 + r * a)‖ ≤ C * r ^ 2) :
    Tendsto (fun r : ℝ => r⁻¹ • (u r - u 0)) (𝓝[>] 0) (𝓝 a) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun r : ℝ => C * r)
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · have ht : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 / 2 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
    filter_upwards [self_mem_nhdsWithin, ht] with r hr hs
    change 0 < r at hr
    have heq : r⁻¹ • (u r - u 0) - a = r⁻¹ • (u r - (u 0 + r * a)) := by
      simp only [smul_eq_mul]
      field_simp
      ring
    rw [heq, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ r⁻¹ * (C * r ^ 2) := mul_le_mul_of_nonneg_left (h r hr hs.le) (by positivity)
      _ = C * r := by field_simp
  · simpa only [mul_zero, id_eq] using (tendsto_id'.mpr
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).const_mul C

/-- An identified right derivative can be substituted into a quadratic remainder estimate. -/
public theorem remainder_of_identified_slope {u : ℝ → ℝ} {a b C : ℝ}
    (h : ∀ r, 0 < r → r ≤ 1 / 2 → ‖u r - (u 0 + r * a)‖ ≤ C * r ^ 2)
    (hb : Tendsto (fun r : ℝ => r⁻¹ • (u r - u 0)) (𝓝[>] 0) (𝓝 b)) :
    ∀ r, 0 < r → r ≤ 1 / 2 → ‖u r - (u 0 + r * b)‖ ≤ C * r ^ 2 := by
  rwa [← tendsto_nhds_unique (slope_of_remainder h) hb]

/-- The slope of the dyadic limit is the sum of the limits of the two parts of the finite slope. -/
public theorem dyadic_slope {D b : ℕ} (hD : 1 ≤ D) (hb : 1 ≤ b)
    {e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)} (he : IsFrame e)
    {p : ℕ → ℕ} {q : ℕ → ℕ → ℕ} {δ : ℕ → ℝ}
    {F : ℕ → Point (D + 1) → ℝ} {U : Point (D + 1) → ℝ}
    (hF : ∀ i, PoleBound ((2 : ℝ) ^ (i + 1)) b p q e (F i))
    (hC : ∀ N i x, ‖x‖ = 1 →
      ‖F (i + 1) x - F i x‖ ≤ δ N * (((2 : ℝ) ^ (i + 1)) ^ N)⁻¹)
    (hU : ∀ x, ‖x‖ = 1 → Tendsto (fun i => F i x) atTop (𝓝 (U x)))
    {k : Fin (D + 1) → ℤ} (hk : PrimitiveVector k)
    {θ : Point D} (hθ : ‖θ‖ = 1) {A S : ℕ → ℝ} {a E : ℝ}
    (hSa : Tendsto A atTop (𝓝 a)) (hSE : Tendsto S atTop (𝓝 E))
    (hA : ∀ᶠ i : ℕ in atTop,
      Tendsto (fun r : ℝ => r⁻¹ • (F i (capPoint (direction k) (e k) (r • θ)) - F i (direction k)))
        (𝓝[>] 0) (𝓝 (A i + S i))) :
    Tendsto (fun r : ℝ => r⁻¹ • (U (capPoint (direction k) (e k) (r • θ)) - U (direction k)))
      (𝓝[>] 0) (𝓝 (a + E)) := by
  obtain ⟨l, L, hl, hL, hU'⟩ :=
    RegSeriesSlope.proof D b ℝ e p q δ F U hD hb he hF hC hU k hk θ hθ
  have hHeight : ∀ᶠ i : ℕ in atTop, ‖lattice k‖ ≤ (2 : ℝ) ^ (i + 1) :=
    ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).comp
      (tendsto_add_atTop_nat 1)).eventually_ge_atTop _
  have hEq : l =ᶠ[atTop] fun i => A i + S i := by
    filter_upwards [hHeight, hA] with i hi ha
    exact tendsto_nhds_unique (hl i hi) ha
  have hLA : L = a + E := tendsto_nhds_unique (hL.congr' hEq) (hSa.add hSE)
  simpa only [hLA] using hU'

end BoundaryLayers.ConeGreen
