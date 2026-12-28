/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Abstract
public import BoundaryLayers.Proofs.Regularity.Continuation.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.MetricSpace.Contracting

/-! Quantitative continuation of a solution of an equation
which is at most quadratic in the unknown. The solution is the fixed point of `y ↦ y - J (N x y)`; the
bounds of its derivatives follow by induction on the order, together with those of the inverse of the
derivative in `y`. -/

open Set Metric Filter Asymptotics
open scoped ContDiff Topology

public section

namespace BoundaryLayers.RegContinuation

/-- The exponent which bounds all derivatives of the coefficients needed at order `n`. -/
private def dataExp (e : ℕ → ℕ) (n : ℕ) : ℕ := ∑ j ∈ Finset.range (n + 4), e j

private theorem le_dataExp (e : ℕ → ℕ) {n j : ℕ} (h : j ≤ n + 3) : e j ≤ dataExp e n :=
  Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))

/-- Exponent of the derivative of the solution at order `n`. -/
private def derExp (e : ℕ → ℕ) (n a : ℕ) : ℕ := dataExp e n + 3 * a + 3 * n + 2

/-- Exponent of the solution at order `n + 1`. -/
private def solExp (e : ℕ → ℕ) (n a : ℕ) : ℕ := derExp e n a + e 0 + 1

/-- The exponents of the solution. -/
private def outExp (e : ℕ → ℕ) : ℕ → ℕ
  | 0 => e 0 + 1
  | n + 1 => solExp e n (outExp e n) + 2 * outExp e n
      + (dataExp e n + solExp e n (outExp e n) + (n + 1) + 2) + 2 * n + e 0 + 1

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

-- shortcut instances: the search for the norm of thrice iterated operator spaces fails without them
noncomputable local instance instNormedOperators₂ (A B C : Type*) [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C]
    [NormedSpace ℝ C] : NormedAddCommGroup (A →L[ℝ] B →L[ℝ] C) :=
  inferInstance

noncomputable local instance instNormedSpaceOperators₂ (A B C : Type*) [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C]
    [NormedSpace ℝ C] : NormedSpace ℝ (A →L[ℝ] B →L[ℝ] C) :=
  inferInstance

/-- `(A, y) ↦ (w ↦ A w y)`. -/
private noncomputable def flipOp (V W X : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X] :
    (V →L[ℝ] W →L[ℝ] X) →L[ℝ] W →L[ℝ] V →L[ℝ] X :=
  (ContinuousLinearMap.flipₗᵢ ℝ V W X).toLinearIsometry.toContinuousLinearMap

private theorem norm_flipOp_le (V W X : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X] :
    ‖flipOp V W X‖ ≤ 1 :=
  LinearIsometry.norm_toContinuousLinearMap_le _

private theorem bd_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Set E}
    {K : ℝ} {c : ℕ} {f : E → V} (hc : ContinuousOn f S) (hb : ∀ x ∈ S, ‖f x‖ ≤ K ^ c) :
    Bd S K 0 c f := by
  refine ⟨contDiffOn_zero.2 hc, fun j hj x hx => ?_⟩
  obtain rfl : j = 0 := by omega
  rw [norm_iteratedFDeriv_zero]
  exact hb x hx

private theorem data_bd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {S B : Set E}
    {K : ℝ} {e : ℕ → ℕ} {f : E → V} (hf : PowerBound B K e f) (hSB : S ⊆ B) (hK : 1 ≤ K)
    {m n : ℕ} (hm : m ≤ n + 3) : Bd S K m (dataExp e n) f :=
  Bd.of_powerBound hf hSB hK fun _ hj => le_dataExp e (hj.trans hm)

/-- Lipschitz bound for a coefficient. -/
private theorem lip {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {x₀ x x' : E} {R K : ℝ}
    {e : ℕ → ℕ} {f : E → V} (hf : PowerBound (ball x₀ R) K e f) (hx : x ∈ ball x₀ R)
    (hx' : x' ∈ ball x₀ R) : ‖f x - f x'‖ ≤ K ^ e 1 * ‖x - x'‖ := by
  refine (convex_ball x₀ _).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z hz => ?_)
    (fun z hz => ?_) hx' hx
  · exact (hf.1.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
  · have h := hf.2 1 z hz
    rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at h

private theorem sup {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {B : Set E} {x : E}
    {K : ℝ} {e : ℕ → ℕ} {f : E → V} (hf : PowerBound B K e f) (hx : x ∈ B) : ‖f x‖ ≤ K ^ e 0 := by
  have h := hf.2 0 x hx
  rwa [norm_iteratedFDeriv_zero] at h

private theorem diffB {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {x₀ x : E} {R K : ℝ}
    {e : ℕ → ℕ} {f : E → V} (hf : PowerBound (ball x₀ R) K e f) (hx : x ∈ ball x₀ R) :
    HasFDerivAt f (fderiv ℝ f x) x :=
  ((hf.1.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt

/-- The bounds of the solution `y` and of the inverse `H` of `D_y N` at all orders. -/
private theorem bounds {S B : Set E} {K : ℝ} {e : ℕ → ℕ} {p : E → G} {q : E → F →L[ℝ] G}
    {r : E → F →L[ℝ] F →L[ℝ] G} {y : E → F} {H : E → G →L[ℝ] F} {D' : E → F →L[ℝ] G}
    (hS : IsOpen S) (hSB : S ⊆ B) (hK : 2 ≤ K) (hp : PowerBound B K e p) (hq : PowerBound B K e q)
    (hr : PowerBound B K e r)
    (hD : ∀ x ∈ S, D' x = q x + (r x).flip (y x) + r x (y x))
    (hy0 : ∀ x ∈ S, ‖y x‖ ≤ K ^ (e 0 + 1)) (hH0 : ∀ x ∈ S, ‖H x‖ ≤ K ^ (e 0 + 1))
    (hyc : ContinuousOn y S)
    (hyd : ∀ x ∈ S, HasFDerivAt y (-((H x).comp (fderiv ℝ p x + (fderiv ℝ q x).flip (y x)
      + ((fderiv ℝ r x).flip (y x)).flip (y x)))) x)
    (hHd : DifferentiableOn ℝ H S)
    (hHf : ∀ x ∈ S, ∀ w, fderiv ℝ H x w = -((H x).comp ((fderiv ℝ D' x w).comp (H x))))
    (n : ℕ) : Bd S K n (outExp e n) y ∧ Bd S K n (outExp e n) H := by
  have hK1 : (1 : ℝ) ≤ K := by linarith
  have hyD : DifferentiableOn ℝ y S := fun x hx =>
    (hyd x hx).differentiableAt.differentiableWithinAt
  induction n with
  | zero =>
    exact ⟨bd_zero hyc hy0, bd_zero hHd.continuousOn hH0⟩
  | succ n ih =>
    obtain ⟨hyn, hHn⟩ := ih
    set a := outExp e n with ha
    have hq1 := data_bd hq hSB hK1 (m := n + 1) (n := n) (by omega)
    have hr1 := data_bd hr hSB hK1 (m := n + 1) (n := n) (by omega)
    -- `D_y N` has the order of the solution
    have lin : ∀ m ≤ n + 1, ∀ b, Bd S K m b y → Bd S K m (dataExp e n + b + m + 2) D' := by
      intro m hm b hym
      have t1 := hq1.mono (n' := m) (c' := dataExp e n) hK1 hm le_rfl
      have hrm := hr1.mono (n' := m) (c' := dataExp e n) hK1 hm le_rfl
      have t2 : Bd S K m (dataExp e n + b + m) (fun x => (r x).flip (y x)) :=
        hrm.bilin (flipOp F F G) (norm_flipOp_le _ _ _) hym hS hK le_rfl
      have t3 : Bd S K m (dataExp e n + b + m) (fun x => r x (y x)) :=
        hrm.bilin (ContinuousLinearMap.id ℝ (F →L[ℝ] F →L[ℝ] G)) ContinuousLinearMap.norm_id_le
          hym hS hK le_rfl
      have t12 : Bd S K m (dataExp e n + b + m + 1) (fun x => q x + (r x).flip (y x)) :=
        t1.add t2 hS hK (by omega) (by omega)
      exact (t12.add t3 hS hK (by omega) (by omega)).congr hS hD
    -- the derivative of the solution
    have hdp : Bd S K n (dataExp e n) (fderiv ℝ p) :=
      (data_bd hp hSB hK1 (m := n + 1) (n := n) (by omega)).fderiv hS
    have hdq : Bd S K n (dataExp e n) (fderiv ℝ q) := hq1.fderiv hS
    have hdr : Bd S K n (dataExp e n) (fderiv ℝ r) := hr1.fderiv hS
    have u2 : Bd S K n (dataExp e n + a + n) (fun x => (fderiv ℝ q x).flip (y x)) :=
      hdq.bilin (flipOp E F G) (norm_flipOp_le _ _ _) hyn hS hK le_rfl
    have u3' : Bd S K n (dataExp e n + a + n) (fun x => (fderiv ℝ r x).flip (y x)) :=
      hdr.bilin (flipOp E F (F →L[ℝ] G)) (norm_flipOp_le _ _ _) hyn hS hK le_rfl
    have u3 : Bd S K n (dataExp e n + 2 * a + 2 * n)
        (fun x => ((fderiv ℝ r x).flip (y x)).flip (y x)) :=
      u3'.bilin (flipOp E F G) (norm_flipOp_le _ _ _) hyn hS hK (by omega)
    have u12 : Bd S K n (dataExp e n + 2 * a + 2 * n + 1)
        (fun x => fderiv ℝ p x + (fderiv ℝ q x).flip (y x)) :=
      hdp.add u2 hS hK (by omega) (by omega)
    have u : Bd S K n (dataExp e n + 2 * a + 2 * n + 2)
        (fun x => fderiv ℝ p x + (fderiv ℝ q x).flip (y x)
          + ((fderiv ℝ r x).flip (y x)).flip (y x)) :=
      u12.add u3 hS hK (by omega) (by omega)
    have hdy : Bd S K n (derExp e n a) (fderiv ℝ y) := by
      have hc : Bd S K n (derExp e n a) (fun x => (H x).comp (fderiv ℝ p x
          + (fderiv ℝ q x).flip (y x) + ((fderiv ℝ r x).flip (y x)).flip (y x))) :=
        hHn.bilin (ContinuousLinearMap.compL ℝ E G F) (ContinuousLinearMap.norm_compL_le ..) u hS hK
          (by unfold derExp; omega)
      exact hc.neg.congr hS fun x hx => (hyd x hx).fderiv
    have hy1 : Bd S K (n + 1) (solExp e n a) y := by
      refine Bd.of_fderiv (fun x hx => (hy0 x hx).trans (pow_le_pow_right₀ hK1 ?_)) hyD
        (hdy.mono hK1 le_rfl ?_) hS
      · unfold solExp; omega
      · unfold solExp; omega
    -- the derivative of the inverse
    have hD1 := lin (n + 1) le_rfl _ hy1
    have hdD := hD1.fderiv hS
    set d := dataExp e n + solExp e n a + (n + 1) + 2 with hd
    have le1 : ∀ {s t : ℝ}, s ≤ 1 → t ≤ 1 → 0 ≤ t → s * t ≤ 1 := fun hs ht ht0 =>
      (mul_le_mul hs ht ht0 zero_le_one).trans_eq (one_mul 1)
    have B1n : ‖(ContinuousLinearMap.compL ℝ E (F →L[ℝ] G) (F →L[ℝ] F)).comp
        (ContinuousLinearMap.compL ℝ F G F)‖ ≤ 1 := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (le1 ?_ ?_ ?_)
      · exact ContinuousLinearMap.norm_compL_le ..
      · exact ContinuousLinearMap.norm_compL_le ..
      · exact ContinuousLinearMap.opNorm_nonneg _
    have v1 := hHn.bilin _ B1n hdD hS hK (le_refl (a + d + n))
    have B2n : ‖((ContinuousLinearMap.compL ℝ E (F →L[ℝ] F) (G →L[ℝ] F)).comp
        (ContinuousLinearMap.compL ℝ G F F).flip).flip‖ ≤ 1 := by
      rw [ContinuousLinearMap.opNorm_flip]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (le1 ?_ ?_ ?_)
      · exact ContinuousLinearMap.norm_compL_le ..
      · rw [ContinuousLinearMap.opNorm_flip]
        exact ContinuousLinearMap.norm_compL_le ..
      · exact ContinuousLinearMap.opNorm_nonneg _
    have v2 := v1.bilin _ B2n hHn hS hK (le_refl (a + d + n + a + n))
    have hdH : Bd S K n (a + d + n + a + n) (fderiv ℝ H) := by
      refine v2.neg.congr hS fun x hx => ?_
      apply ContinuousLinearMap.ext
      intro w
      rw [hHf x hx w]
      rfl
    have hout : outExp e (n + 1) = solExp e n a + 2 * a + d + 2 * n + e 0 + 1 := rfl
    refine ⟨hy1.mono hK1 le_rfl (by omega), ?_⟩
    refine Bd.of_fderiv (fun x hx => (hH0 x hx).trans (pow_le_pow_right₀ hK1 (by omega))) hHd
      (hdH.mono hK1 le_rfl (by omega)) hS

/-- Quantitative continuation for given spaces and coefficients. -/
private theorem main [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] (e : ℕ → ℕ)
    (K : ℝ) (x₀ : E) (p : E → G) (q : E → F →L[ℝ] G) (r : E → F →L[ℝ] F →L[ℝ] G) (y₀ : F)
    (J : G →L[ℝ] F) (hK : 2 ≤ K)
    (hp : PowerBound (ball x₀ (K ^ e 0)⁻¹) K e p) (hq : PowerBound (ball x₀ (K ^ e 0)⁻¹) K e q)
    (hr : PowerBound (ball x₀ (K ^ e 0)⁻¹) K e r) (hy₀ : ‖y₀‖ ≤ K ^ e 0) (hJ : ‖J‖ ≤ K ^ e 0)
    (h0 : p x₀ + q x₀ y₀ + r x₀ y₀ y₀ = 0)
    (hJr : ∀ g, q x₀ (J g) + r x₀ (J g) y₀ + r x₀ y₀ (J g) = g)
    (hJl : ∀ y, J (q x₀ y + r x₀ y y₀ + r x₀ y₀ y) = y) :
    ∃ y : E → F, y x₀ = y₀ ∧
      PowerBound (ball x₀ (K ^ (5 * e 0 + e 1 + 8))⁻¹) K (outExp e) y ∧
      ∀ x ∈ ball x₀ (K ^ (5 * e 0 + e 1 + 8))⁻¹, p x + q x (y x) + r x (y x) (y x) = 0 := by
  have hK1 : (1 : ℝ) ≤ K := by linarith
  have hK0 : (0 : ℝ) < K := by linarith
  set S := ball x₀ (K ^ (5 * e 0 + e 1 + 8))⁻¹ with hSdef
  set B := ball x₀ (K ^ e 0)⁻¹ with hBdef
  have hSo : IsOpen S := isOpen_ball
  have hSB : S ⊆ B := ball_subset_ball <|
    inv_anti₀ (pow_pos hK0 _) (pow_le_pow_right₀ hK1 (by omega))
  have hx0S : x₀ ∈ S := mem_ball_self (inv_pos.2 (pow_pos hK0 _))
  have hx0B : x₀ ∈ B := hSB hx0S
  set A : ℝ := K ^ e 0 with hA
  set L : ℝ := K ^ e 1 with hL
  set δ : ℝ := (K ^ (2 * e 0 + 3))⁻¹ with hδ
  have hA1 : 1 ≤ A := one_le_pow₀ hK1
  have hL1 : 1 ≤ L := one_le_pow₀ hK1
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hδ0 : 0 < δ := inv_pos.2 (pow_pos hK0 _)
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hK1)
  -- the two numerical facts
  have h32 : (32 : ℝ) ≤ K ^ 5 := by
    have := pow_le_pow_left₀ (by norm_num) hK 5
    norm_num at this ⊢
    exact this
  have hAδ : A ^ 2 * δ ≤ 1 / 8 := by
    have h : A ^ 2 * δ = (K ^ 3)⁻¹ := by
      rw [hA, hδ, ← pow_mul, pow_add K (2 * e 0) 3, mul_inv, mul_comm (e 0) 2, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hK0.ne'), one_mul]
    have h8 : (8 : ℝ) ≤ K ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hK 3
      norm_num at this ⊢
      exact this
    rw [h, one_div]
    exact inv_anti₀ (by norm_num) h8
  have husmall : ∀ s : ℝ, s ≤ (K ^ (5 * e 0 + e 1 + 8))⁻¹ → 0 ≤ s →
      L * s * (A ^ 3 * K ^ (2 * e 0 + 3)) ≤ 1 / 32 := by
    intro s hs hs0
    have hsplit : K ^ (5 * e 0 + e 1 + 8) = L * (A ^ 3 * K ^ (2 * e 0 + 3)) * K ^ 5 := by
      rw [hL, hA, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      congr 1
      omega
    have hP : 0 < L * (A ^ 3 * K ^ (2 * e 0 + 3)) := by positivity
    calc L * s * (A ^ 3 * K ^ (2 * e 0 + 3)) = L * (A ^ 3 * K ^ (2 * e 0 + 3)) * s := by ring
      _ ≤ L * (A ^ 3 * K ^ (2 * e 0 + 3)) * (K ^ (5 * e 0 + e 1 + 8))⁻¹ :=
          mul_le_mul_of_nonneg_left hs hP.le
      _ = (K ^ 5)⁻¹ := by
          rw [hsplit, mul_inv, ← mul_assoc, mul_inv_cancel₀ hP.ne', one_mul]
      _ ≤ 1 / 32 := by
          rw [one_div]
          exact inv_anti₀ (by norm_num) h32
  set N : E → F → G := fun x z => p x + q x z + r x z z with hN
  set D : E → F → F →L[ℝ] G := fun x z => q x + (r x).flip z + r x z with hDdef
  set T : E → F → F := fun x z => z - J (N x z) with hT
  have hzA : ∀ z ∈ closedBall y₀ δ, ‖z‖ ≤ 2 * A := by
    intro z hz
    rw [mem_closedBall_iff_norm] at hz
    have := norm_le_norm_add_norm_sub' z y₀
    linarith
  have hJD : ∀ v : F, J (D x₀ y₀ v) = v := fun v => hJl v
  have hsx : ∀ x ∈ S, ‖x - x₀‖ ≤ (K ^ (5 * e 0 + e 1 + 8))⁻¹ := fun x hx =>
    (mem_ball_iff_norm.1 hx).le
  -- the derivative in `y` stays close to its value at the base point
  have hclose : ∀ x ∈ S, ∀ z ∈ closedBall y₀ δ, ‖J‖ * ‖D x₀ y₀ - D x z‖ ≤ 1 / 2 := by
    intro x hx z hz
    set s := ‖x - x₀‖ with hs
    have hs0 : 0 ≤ s := norm_nonneg _
    have hu := husmall s (hsx x hx) hs0
    have hu0 : 0 ≤ L * s := mul_nonneg hL0 hs0
    have hq' := lip hq (hSB hx) hx0B
    have hr' := lip hr (hSB hx) hx0B
    have hr0 := sup hr hx0B
    have hz' : ‖z - y₀‖ ≤ δ := mem_closedBall_iff_norm.1 hz
    have h1 : ‖r x z - r x₀ y₀‖ ≤ L * s * (2 * A) + A * δ := by
      have : r x z - r x₀ y₀ = (r x - r x₀) z + r x₀ (z - y₀) := by
        simp only [sub_apply, map_sub]; abel
      rw [this]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact ((r x - r x₀).le_opNorm z).trans (mul_le_mul hr' (hzA z hz) (norm_nonneg _) hu0)
      · exact ((r x₀).le_opNorm _).trans (mul_le_mul hr0 hz' (norm_nonneg _) hA0)
    have h2 : ‖(r x).flip z - (r x₀).flip y₀‖ ≤ L * s * (2 * A) + A * δ := by
      have : (r x).flip z - (r x₀).flip y₀
          = (r x - r x₀).flip z + (r x₀).flip (z - y₀) := by
        ext v
        simp only [sub_apply, add_apply, ContinuousLinearMap.flip_apply,
          map_sub]
        abel
      rw [this]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine ((r x - r x₀).flip.le_opNorm z).trans ?_
        rw [ContinuousLinearMap.opNorm_flip]
        exact mul_le_mul hr' (hzA z hz) (norm_nonneg _) hu0
      · refine ((r x₀).flip.le_opNorm _).trans ?_
        rw [ContinuousLinearMap.opNorm_flip]
        exact mul_le_mul hr0 hz' (norm_nonneg _) hA0
    have h3 : ‖D x₀ y₀ - D x z‖ ≤ L * s * (1 + 4 * A) + 2 * A * δ := by
      rw [norm_sub_rev]
      have : D x z - D x₀ y₀ = (q x - q x₀) + ((r x).flip z - (r x₀).flip y₀)
          + (r x z - r x₀ y₀) := by
        simp only [hDdef]; abel
      rw [this]
      refine (norm_add₃_le).trans ?_
      linarith
    have hKm : (1 : ℝ) ≤ K ^ (2 * e 0 + 3) := one_le_pow₀ hK1
    have h4 : L * s * A ^ 2 ≤ 1 / 32 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hu0) hu
      calc A ^ 2 ≤ A ^ 3 := pow_le_pow_right₀ hA1 (by norm_num)
        _ ≤ A ^ 3 * K ^ (2 * e 0 + 3) := le_mul_of_one_le_right (by positivity) hKm
    have h5 : L * s * A ≤ L * s * A ^ 2 :=
      mul_le_mul_of_nonneg_left (le_self_pow₀ hA1 two_ne_zero) hu0
    calc ‖J‖ * ‖D x₀ y₀ - D x z‖ ≤ A * (L * s * (1 + 4 * A) + 2 * A * δ) :=
          mul_le_mul hJ h3 (norm_nonneg _) hA0
      _ = L * s * A + 4 * (L * s * A ^ 2) + 2 * (A ^ 2 * δ) := by ring
      _ ≤ 1 / 2 := by linarith
  have hNd : ∀ x z, HasFDerivAt (N x) (D x z) z := by
    intro x z
    have h1 := (q x).hasFDerivAt (x := z)
    have h2 := ((r x).hasFDerivAt (x := z)).clm_apply (hasFDerivAt_id z)
    refine ((h1.const_add (p x)).add h2).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [hDdef, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.coe_id', id_eq]
    abel
  have hTlip : ∀ x ∈ S, ∀ z ∈ closedBall y₀ δ, ∀ z' ∈ closedBall y₀ δ,
      ‖T x z - T x z'‖ ≤ 1 / 2 * ‖z - z'‖ := by
    intro x hx z hz z' hz'
    refine (convex_closedBall y₀ δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := T x) (f' := fun w => ContinuousLinearMap.id ℝ F - J.comp (D x w))
      (fun w _ => ((hasFDerivAt_id w).sub (J.hasFDerivAt.comp w (hNd x w))).hasFDerivWithinAt)
      (fun w hw => ?_) hz' hz
    have : ContinuousLinearMap.id ℝ F - J.comp (D x w) = J.comp (D x₀ y₀ - D x w) := by
      ext v
      simp [hJD]
    rw [this]
    exact (J.opNorm_comp_le _).trans (hclose x hx w hw)
  have hNx : ∀ x ∈ S, ∀ x' ∈ S, ∀ z : F, ‖z‖ ≤ 2 * A →
      ‖N x z - N x' z‖ ≤ 7 * L * A ^ 2 * ‖x - x'‖ := by
    intro x hx x' hx' z hz
    have hp' := lip hp (hSB hx) (hSB hx')
    have hq' := lip hq (hSB hx) (hSB hx')
    have hr' := lip hr (hSB hx) (hSB hx')
    set s := ‖x - x'‖
    have hu0 : 0 ≤ L * s := mul_nonneg hL0 (norm_nonneg _)
    have : N x z - N x' z = (p x - p x') + (q x - q x') z + (r x - r x') z z := by
      simp only [hN, sub_apply]; abel
    have h2 : ‖(q x - q x') z‖ ≤ L * s * (2 * A) :=
      ((q x - q x').le_opNorm z).trans (mul_le_mul hq' hz (norm_nonneg _) hu0)
    have h3 : ‖(r x - r x') z z‖ ≤ L * s * (2 * A) * (2 * A) :=
      ((r x - r x').le_opNorm₂ z z).trans
        (mul_le_mul (mul_le_mul hr' hz (norm_nonneg _) hu0) hz (norm_nonneg _)
          (mul_nonneg hu0 (by linarith)))
    rw [this]
    refine norm_add₃_le.trans ?_
    have e1 : L * s ≤ L * s * A ^ 2 := le_mul_of_one_le_right hu0 (one_le_pow₀ hA1)
    have e2 : L * s * A ≤ L * s * A ^ 2 :=
      mul_le_mul_of_nonneg_left (le_self_pow₀ hA1 two_ne_zero) hu0
    have : 7 * L * A ^ 2 * s = 7 * (L * s * A ^ 2) := by ring
    nlinarith
  have hy₀δ : y₀ ∈ closedBall y₀ δ := mem_closedBall_self hδ0.le
  have hT0 : ∀ x ∈ S, ‖T x y₀ - y₀‖ ≤ δ / 4 := by
    intro x hx
    set s := ‖x - x₀‖ with hs
    have hs0 : 0 ≤ s := norm_nonneg _
    have hu := husmall s (hsx x hx) hs0
    have hu0 : 0 ≤ L * s := mul_nonneg hL0 hs0
    have hp' := lip hp (hSB hx) hx0B
    have hq' := lip hq (hSB hx) hx0B
    have hr' := lip hr (hSB hx) hx0B
    have hN0 : N x y₀ = (p x - p x₀) + (q x - q x₀) y₀ + (r x - r x₀) y₀ y₀ := by
      have : N x y₀ = N x y₀ - N x₀ y₀ := by
        rw [show N x₀ y₀ = 0 from h0, sub_zero]
      rw [this]
      simp only [hN, sub_apply]; abel
    have h2 : ‖(q x - q x₀) y₀‖ ≤ L * s * A :=
      ((q x - q x₀).le_opNorm y₀).trans (mul_le_mul hq' hy₀ (norm_nonneg _) hu0)
    have h3 : ‖(r x - r x₀) y₀ y₀‖ ≤ L * s * A * A :=
      ((r x - r x₀).le_opNorm₂ y₀ y₀).trans
        (mul_le_mul (mul_le_mul hr' hy₀ (norm_nonneg _) hu0) hy₀ (norm_nonneg _)
          (mul_nonneg hu0 hA0))
    have h4 : ‖N x y₀‖ ≤ 3 * (L * s * A ^ 2) := by
      rw [hN0]
      refine norm_add₃_le.trans ?_
      have e1 : L * s ≤ L * s * A ^ 2 := le_mul_of_one_le_right hu0 (one_le_pow₀ hA1)
      have e2 : L * s * A ≤ L * s * A ^ 2 :=
        mul_le_mul_of_nonneg_left (le_self_pow₀ hA1 two_ne_zero) hu0
      nlinarith
    have h5 : L * s * A ^ 3 ≤ δ / 32 := by
      have hm : (0 : ℝ) < K ^ (2 * e 0 + 3) := pow_pos hK0 _
      rw [hδ, inv_eq_one_div, div_div, le_div_iff₀ (by positivity)]
      nlinarith
    have : T x y₀ - y₀ = -J (N x y₀) := by simp only [hT]; abel
    rw [this, norm_neg]
    calc ‖J (N x y₀)‖ ≤ ‖J‖ * ‖N x y₀‖ := J.le_opNorm _
      _ ≤ A * (3 * (L * s * A ^ 2)) := mul_le_mul hJ h4 (norm_nonneg _) hA0
      _ = 3 * (L * s * A ^ 3) := by ring
      _ ≤ δ / 4 := by linarith
  -- the fixed point
  have hfix : ∀ x ∈ S, ∃ z ∈ closedBall y₀ δ, T x z = z := by
    intro x hx
    have hmaps : MapsTo (T x) (closedBall y₀ δ) (closedBall y₀ δ) := by
      intro z hz
      rw [mem_closedBall_iff_norm]
      have h1 := hTlip x hx z hz y₀ hy₀δ
      have h2 := hT0 x hx
      have h3 : ‖z - y₀‖ ≤ δ := mem_closedBall_iff_norm.1 hz
      have h4 := norm_sub_le_norm_sub_add_norm_sub (T x z) (T x y₀) y₀
      linarith
    have hc : ContractingWith (1 / 2) (hmaps.restrict (T x) _ _) := by
      refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      simpa using hTlip x hx a a.2 b b.2
    obtain ⟨z, hz, hfz, -⟩ := hc.exists_fixedPoint' isClosed_closedBall.isComplete hmaps hy₀δ
      (edist_ne_top _ _)
    exact ⟨z, hz, hfz⟩
  choose! y hymem hyfix using hfix
  have hyN : ∀ x ∈ S, N x (y x) = 0 := by
    intro x hx
    have h : J (N x (y x)) = 0 := by
      have h := hyfix x hx
      simp only [hT] at h
      exact sub_eq_self.1 h
    have h' := hJr (N x (y x))
    rw [h] at h'
    simpa using h'.symm
  have hyx0 : y x₀ = y₀ := by
    have h1 := hTlip x₀ hx0S (y x₀) (hymem x₀ hx0S) y₀ hy₀δ
    have h2 : T x₀ y₀ = y₀ := by
      simp only [hT]
      rw [show N x₀ y₀ = 0 from h0, map_zero, sub_zero]
    rw [hyfix x₀ hx0S, h2] at h1
    have h3 : ‖y x₀ - y₀‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 h3)
  -- the inverse of the derivative in `y`
  set D' : E → F →L[ℝ] G := fun x => D x (y x) with hD'
  have hlow : ∀ x ∈ S, ∀ v : F, ‖v‖ ≤ 2 * A * ‖D' x v‖ := by
    intro x hx v
    have h1 := hclose x hx (y x) (hymem x hx)
    have h2 : J ((D x₀ y₀ - D' x) v) = v - J (D' x v) := by
      rw [sub_apply, map_sub, hJD]
    have h3 : ‖J ((D x₀ y₀ - D' x) v)‖ ≤ 1 / 2 * ‖v‖ := by
      refine (J.le_opNorm _).trans ?_
      refine le_trans (mul_le_mul_of_nonneg_left ((D x₀ y₀ - D' x).le_opNorm v) (norm_nonneg _)) ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have h4 : ‖J (D' x v)‖ ≤ A * ‖D' x v‖ :=
      (J.le_opNorm _).trans (mul_le_mul_of_nonneg_right hJ (norm_nonneg _))
    have h5 := norm_le_norm_add_norm_sub' v (J (D' x v))
    rw [← h2] at h5
    linarith
  have hdim : Module.finrank ℝ F = Module.finrank ℝ G := by
    refine (LinearEquiv.ofLinearMap (D x₀ y₀).toLinearMap J.toLinearMap ?_ ?_).finrank_eq
    · exact LinearMap.ext hJr
    · exact LinearMap.ext hJD
  have hequiv : ∀ x ∈ S, ∃ f : F ≃L[ℝ] G, (f : F →L[ℝ] G) = D' x := by
    intro x hx
    have hinj : Function.Injective (D' x).toLinearMap := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have h := hlow x hx v
      rw [show D' x v = 0 from hv, norm_zero, mul_zero] at h
      exact norm_le_zero_iff.1 h
    exact ⟨(LinearMap.linearEquivOfInjective _ hinj hdim).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun v => rfl⟩
  set H : E → G →L[ℝ] F := fun x => (D' x).inverse with hH
  have hDH : ∀ x ∈ S, (∀ g, D' x (H x g) = g) ∧ ∀ v, H x (D' x v) = v := by
    intro x hx
    obtain ⟨f, hf⟩ := hequiv x hx
    have : H x = (f.symm : G →L[ℝ] F) := by
      simp only [hH, ← hf, ContinuousLinearMap.inverse_equiv]
    rw [this, ← hf]
    exact ⟨f.apply_symm_apply, f.symm_apply_apply⟩
  have hH0 : ∀ x ∈ S, ‖H x‖ ≤ 2 * A := by
    intro x hx
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
    have h := hlow x hx (H x g)
    rwa [(hDH x hx).1] at h
  have h2A : 2 * A ≤ K ^ (e 0 + 1) := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right hK hA0
  -- the solution is Lipschitz, hence differentiable
  have hylip : ∀ x ∈ S, ∀ x' ∈ S, ‖y x - y x'‖ ≤ 14 * L * A ^ 3 * ‖x - x'‖ := by
    intro x hx x' hx'
    have h1 := hTlip x hx (y x) (hymem x hx) (y x') (hymem x' hx')
    have h2 : T x (y x') - y x' = -J (N x (y x') - N x' (y x')) := by
      rw [hyN x' hx', sub_zero]
      simp only [hT]
      abel
    have h3 : ‖T x (y x') - y x'‖ ≤ A * (7 * L * A ^ 2 * ‖x - x'‖) := by
      rw [h2, norm_neg]
      exact (J.le_opNorm _).trans (mul_le_mul hJ
        (hNx x hx x' hx' _ (hzA _ (hymem x' hx'))) (norm_nonneg _) hA0)
    rw [hyfix x hx] at h1
    have h4 := norm_sub_le_norm_sub_add_norm_sub (y x) (T x (y x')) (y x')
    have : A * (7 * L * A ^ 2 * ‖x - x'‖) = 7 * L * A ^ 3 * ‖x - x'‖ := by ring
    linarith
  have hyc : ContinuousOn y S := by
    refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal (14 * L * A ^ 3))
      fun x hx x' hx' => ?_).continuousOn
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    exact hylip x hx x' hx'
  have hyd : ∀ x ∈ S, HasFDerivAt y (-((H x).comp (fderiv ℝ p x + (fderiv ℝ q x).flip (y x)
      + ((fderiv ℝ r x).flip (y x)).flip (y x)))) x := by
    intro x hx
    set Nx := fderiv ℝ p x + (fderiv ℝ q x).flip (y x)
      + ((fderiv ℝ r x).flip (y x)).flip (y x) with hNx'
    have hSn : S ∈ 𝓝 x := hSo.mem_nhds hx
    -- the derivative of `N` in both variables
    have h1 := (diffB hp (hSB hx)).comp (x, y x) (hasFDerivAt_fst (𝕜 := ℝ) (p := (x, y x)))
    have h2 := (diffB hq (hSB hx)).comp (x, y x) (hasFDerivAt_fst (𝕜 := ℝ) (p := (x, y x)))
    have h3 := (diffB hr (hSB hx)).comp (x, y x) (hasFDerivAt_fst (𝕜 := ℝ) (p := (x, y x)))
    have hsnd := hasFDerivAt_snd (𝕜 := ℝ) (E := E) (F := F) (p := (x, y x))
    have htot : HasFDerivAt (fun w : E × F => N w.1 w.2)
        (Nx.comp (ContinuousLinearMap.fst ℝ E F) + (D' x).comp (ContinuousLinearMap.snd ℝ E F))
        (x, y x) := by
      refine ((h1.add (h2.clm_apply hsnd)).add ((h3.clm_apply hsnd).clm_apply hsnd)).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun w => ?_
      simp only [hNx', hD', hDdef, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', Function.comp_apply]
      abel
    have hbig : (fun x' => (x', y x') - (x, y x)) =O[𝓝 x] fun x' => x' - x := by
      refine IsBigO.of_bound (max 1 (14 * L * A ^ 3)) ?_
      filter_upwards [hSn] with x' hx'
      rw [Prod.mk_sub_mk, Prod.norm_def]
      exact max_le (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
        ((hylip x' hx' x hx).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
    have hcont : Tendsto (fun x' => (x', y x')) (𝓝 x) (𝓝 (x, y x)) :=
      tendsto_id.prodMk_nhds (hyc.continuousAt hSn)
    have ho := (htot.isLittleO.comp_tendsto hcont).trans_isBigO hbig
    refine HasFDerivAt.of_isLittleO ?_
    refine IsBigO.trans_isLittleO (IsBigO.of_bound ‖H x‖ ?_) ho
    filter_upwards [hSn] with x' hx'
    set R := Nx (x' - x) + D' x (y x' - y x) with hR
    have hsmall : y x' - y x - (-(H x).comp Nx) (x' - x) = H x R := by
      rw [hR, map_add, (hDH x hx).2, neg_apply, ContinuousLinearMap.comp_apply]
      abel
    have hrem : N x' (y x') - N x (y x) - (Nx.comp (ContinuousLinearMap.fst ℝ E F)
        + (D' x).comp (ContinuousLinearMap.snd ℝ E F)) ((x', y x') - (x, y x)) = -R := by
      rw [hyN x' hx', hyN x hx, sub_zero, zero_sub]
      rfl
    rw [hsmall]
    simp only [Function.comp_apply]
    rw [hrem, norm_neg]
    exact (H x).le_opNorm R
  -- the derivatives of the coefficients and of the inverse
  have hD'd : DifferentiableOn ℝ D' S := by
    intro x hx
    have hyx := (hyd x hx).differentiableAt
    have hqx := (diffB hq (hSB hx)).differentiableAt
    have hrx := (diffB hr (hSB hx)).differentiableAt
    have h2 : DifferentiableAt ℝ (fun x => (r x).flip (y x)) x := by
      have := ((flipOp F F G).differentiableAt.comp x hrx).clm_apply hyx
      exact this
    exact ((hqx.add h2).add (hrx.clm_apply hyx)).differentiableWithinAt
  have hHd : ∀ x ∈ S, DifferentiableAt ℝ H x := by
    intro x hx
    obtain ⟨f, hf⟩ := hequiv x hx
    have : CompleteSpace F := FiniteDimensional.complete ℝ F
    have h1 : DifferentiableAt ℝ
        (ContinuousLinearMap.inverse : (F →L[ℝ] G) → G →L[ℝ] F) (D' x) := by
      rw [← hf]
      exact (contDiffAt_map_inverse (n := 1) f).differentiableAt one_ne_zero
    exact h1.comp x (hD'd.differentiableAt (hSo.mem_nhds hx))
  have hHf : ∀ x ∈ S, ∀ w, fderiv ℝ H x w = -((H x).comp ((fderiv ℝ D' x w).comp (H x))) := by
    intro x hx w
    have h1 := (hD'd.differentiableAt (hSo.mem_nhds hx)).hasFDerivAt.clm_comp (hHd x hx).hasFDerivAt
    have h2 : (fun x => (D' x).comp (H x)) =ᶠ[𝓝 x] fun _ => ContinuousLinearMap.id ℝ G := by
      filter_upwards [hSo.mem_nhds hx] with x' hx'
      exact ContinuousLinearMap.ext (hDH x' hx').1
    have h3 := h1.unique
      ((hasFDerivAt_const (ContinuousLinearMap.id ℝ G) x).congr_of_eventuallyEq h2)
    have h4 := congr($h3 w)
    refine ContinuousLinearMap.ext fun g => ?_
    have h5 := congr($h4 g)
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
      zero_apply] at h5
    have h6 := congr(H x $h5)
    rw [map_add, (hDH x hx).2, map_zero] at h6
    rw [neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
    exact eq_neg_of_add_eq_zero_left h6
  have hbd := bounds (S := S) (B := B) (e := e) (y := y) (H := H) (D' := D') hSo hSB hK hp hq hr
    (fun _ _ => rfl) (fun x hx => (hzA _ (hymem x hx)).trans h2A)
    (fun x hx => (hH0 x hx).trans h2A) hyc hyd
    (fun x hx => (hHd x hx).differentiableWithinAt) hHf
  refine ⟨y, hyx0, ⟨?_, fun j x hx => (hbd j).1.2 j le_rfl x hx⟩, hyN⟩
  exact contDiffOn_infty.2 fun n => (hbd n).1.1

/-- Quantitative continuation. -/
theorem proof : RegContinuation.Stmt := by
  intro e
  refine ⟨5 * e 0 + e 1 + 8, outExp e, ?_⟩
  intro E F G _ _ _ _ _ _ _ _ _ K x₀ p q r y₀ J hK hp hq hr hy₀ hJ h0 hJr hJl
  exact main e K x₀ p q r y₀ J hK hp hq hr hy₀ hJ h0 hJr hJl

end BoundaryLayers.RegContinuation
