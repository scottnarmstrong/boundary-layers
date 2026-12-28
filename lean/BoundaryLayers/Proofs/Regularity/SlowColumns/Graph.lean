/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SlowColumns.Affine
public import BoundaryLayers.Proofs.Regularity.GraphFamily.Assembly
import all BoundaryLayers.Proofs.Regularity.Layer.Family

/-! The forward graph on a smaller strip in the slow-pair lemma. -/

@[expose] public section

noncomputable section

namespace BoundaryLayers.SlowColumns

open Set ContinuousLinearMap RegLayer

def angularCollar {E : Type} [MetricSpace E] (R : ℝ) (Θ' : Set E) : Set E :=
  ⋃ θ ∈ Θ', Metric.ball θ R

theorem angularCollar_open {E : Type} [MetricSpace E] (R : ℝ) (Θ' : Set E) :
    IsOpen (angularCollar R Θ') :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball

theorem angularCollar_ball {E : Type} [MetricSpace E] {R : ℝ} {Θ Θ' : Set E}
    (h : ∀ θ ∈ Θ', Metric.ball θ (2 * R) ⊆ Θ) :
    ∀ θ ∈ angularCollar R Θ', Metric.ball θ R ⊆ Θ := by
  intro θ hθ y hy
  simp only [angularCollar, mem_iUnion] at hθ
  obtain ⟨θ', hθ', hnear⟩ := hθ
  apply h θ' hθ'
  exact Metric.mem_ball.mpr ((dist_triangle y θ θ').trans_lt (by
    have h₁ := Metric.mem_ball.mp hy
    have h₂ := Metric.mem_ball.mp hnear
    linarith))

theorem angularCollar_subset {E : Type} [MetricSpace E] {R : ℝ} {Θ Θ' : Set E}
    (hR : 0 < R) (h : ∀ θ ∈ Θ', Metric.ball θ (2 * R) ⊆ Θ) :
    angularCollar R Θ' ⊆ Θ := fun θ hθ =>
  angularCollar_ball h θ hθ (Metric.mem_ball_self hR)

theorem subset_angularCollar {E : Type} [MetricSpace E] {R : ℝ} {Θ' : Set E}
    (hR : 0 < R) : Θ' ⊆ angularCollar R Θ' := by
  intro θ hθ
  exact mem_iUnion.mpr ⟨θ, mem_iUnion.mpr ⟨hθ, Metric.mem_ball_self hR⟩⟩

theorem strip_ball_margin {E : Type} [NormedAddCommGroup E] {K : ℝ} (hK : 2 ≤ K)
    {d a : ℕ} {Θ' : Set E} {r : ℝ} (hrd : r ≤ (K ^ (d + 1))⁻¹) (hra : r ≤ (K ^ a)⁻¹)
    (x : ℝ × E) (hx : x ∈ strip K (d + 1) Θ') :
    Metric.ball x r ⊆ strip K d (angularCollar (K ^ a)⁻¹ Θ') := by
  intro y hy
  have hK0 : 0 < K := by linarith
  have hstep : 2 * (K ^ (d + 1))⁻¹ ≤ (K ^ d)⁻¹ := by
    rw [pow_succ, mul_inv]
    have hk : 2 * K⁻¹ ≤ 1 := (mul_inv_le_iff₀ hK0).mpr (by simpa using hK)
    convert mul_le_mul_of_nonneg_left hk (inv_nonneg.mpr (pow_nonneg hK0.le d)) using 1 <;> ring
  have ha := Metric.mem_ball.mp hy
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq] at ha
  have hab : |y.1| < (K ^ d)⁻¹ := calc
    _ ≤ |y.1 - x.1| + |x.1| := by
      simpa only [sub_add_cancel] using abs_add_le (y.1 - x.1) x.1
    _ < (K ^ (d + 1))⁻¹ + (K ^ (d + 1))⁻¹ :=
      add_lt_add (ha.1.trans_le hrd) (abs_lt.mpr hx.1)
    _ ≤ _ := by linarith
  exact ⟨abs_lt.mp hab, mem_iUnion.mpr ⟨x.2, mem_iUnion.mpr
    ⟨hx.2, Metric.mem_ball.mpr (ha.2.trans_le hra)⟩⟩⟩

public theorem forward_graph_on_strip (e : ℕ → ℕ) (d a m : ℕ) :
    ∃ ex, ∀ (E V : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [FiniteDimensional ℂ V]
      (K : ℝ) (Θ' : Set E) (D : ℝ × E → V × V →L[ℂ] V × V),
      2 ≤ K → IsOpen Θ' → d + 1 ≤ m → a ≤ m →
      PowerBound (strip K d (angularCollar (K ^ a)⁻¹ Θ')) K e D →
      (∀ x ∈ strip K d (angularCollar (K ^ a)⁻¹ Θ'), GraphDissipative (K ^ m)⁻¹ (K ^ m) (D x)) →
      ∃ X, PowerBound (strip K (d + 1) Θ') K ex X ∧
        ∀ x ∈ strip K (d + 1) Θ', GraphInvariant (D x) (X x) ∧
          (∀ v, 0 ≤ (inner ℂ v (X x v)).re) := by
  let eg n := max 1 (e n)
  obtain ⟨ex, hgraph⟩ := RegGraphFamily.proof eg
  refine ⟨fun n => m * ex n, ?_⟩
  intro E V _ _ _ _ _ _ _ K Θ' D hK hΘ' hdm ham hD hDiss
  have hK1 : 1 ≤ K := by linarith
  have hK0 : 0 < K := by linarith
  have hm : 1 ≤ m := by omega
  have hK' : K ≤ K ^ m := by simpa only [pow_one] using pow_le_pow_right₀ hK1 hm
  let S := strip K d (angularCollar (K ^ a)⁻¹ Θ')
  let S' := strip K (d + 1) Θ'
  have hball : ∀ x ∈ S', Metric.ball x ((K ^ m) ^ eg 0)⁻¹ ⊆ S := by
    intro x hx
    rw [← pow_mul]
    have hm' : m ≤ m * eg 0 := by
      simpa only [mul_one] using Nat.mul_le_mul_left m (le_max_left 1 (e 0))
    exact strip_ball_margin hK
      (inv_anti₀ (pow_pos hK0 _) (pow_le_pow_right₀ hK1 (hdm.trans hm')))
      (inv_anti₀ (pow_pos hK0 _) (pow_le_pow_right₀ hK1 (ham.trans hm'))) x hx
  have hD' : PowerBound S (K ^ m) eg D := by
    refine ⟨hD.1, fun n x hx => (hD.2 n x hx).trans ?_⟩
    exact (pow_le_pow_right₀ hK1 (le_max_right _ _)).trans
      (pow_le_pow_left₀ hK0.le hK' _)
  obtain ⟨X, _, hX, hb, _⟩ := hgraph (ℝ × E) V D S S' (K ^ m) (hK.trans hK')
    (strip_open (angularCollar_open _ _)) (strip_open hΘ') hball hD' hDiss
  refine ⟨X, ⟨hb.1, fun n x hx => ?_⟩, fun x hx => ?_⟩
  · rw [pow_mul]
    exact hb.2 n x hx
  · have h := hX x (hball x hx (Metric.mem_ball_self (by positivity)))
    exact ⟨h.1, h.2.1⟩

end BoundaryLayers.SlowColumns
