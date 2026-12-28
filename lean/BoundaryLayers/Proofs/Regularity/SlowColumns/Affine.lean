/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SlowColumns.Calculus
public import BoundaryLayers.Proofs.Regularity.SlowColumns.Quadratic
import all BoundaryLayers.Proofs.Regularity.Layer.Family

/-! Continuation based at the affine pole solution in the slow-pair lemma. -/

@[expose] public section

noncomputable section

namespace BoundaryLayers.SlowColumns

open Set ContinuousLinearMap RegLayer

def strip {E : Type} (K : ℝ) (b : ℕ) (Θ : Set E) : Set (ℝ × E) :=
  Ioo (-(K ^ b)⁻¹) (K ^ b)⁻¹ ×ˢ Θ

theorem strip_mono {E : Type} {K : ℝ} (hK : 1 ≤ K) {b b' : ℕ} (hb : b ≤ b')
    {Θ Θ' : Set E} (h : Θ' ⊆ Θ) : strip K b' Θ' ⊆ strip K b Θ := by
  have hr := inv_anti₀ (pow_pos (lt_of_lt_of_le zero_lt_one hK) b)
    (pow_le_pow_right₀ hK hb)
  exact prod_mono (Ioo_subset_Ioo (neg_le_neg hr) hr) h

theorem strip_open {E : Type} [TopologicalSpace E] {K : ℝ} {b : ℕ} {Θ : Set E}
    (h : IsOpen Θ) : IsOpen (strip K b Θ) :=
  isOpen_Ioo.prod h

theorem pole_mem_strip {E : Type} {K : ℝ} {b : ℕ} (hK : 0 < K) {Θ : Set E}
    {θ : E} (hθ : θ ∈ Θ) : (0, θ) ∈ strip K b Θ :=
  ⟨⟨neg_lt_zero.mpr (by positivity), by positivity⟩, hθ⟩

theorem pb_subset {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] {S T : Set E} {f : E → A} {K : ℝ}
    {e : ℕ → ℕ} (h : PowerBound S K e f) (hst : T ⊆ S) : PowerBound T K e f :=
  ⟨h.1.mono hst, fun n x hx => h.2 n x (hst hx)⟩

theorem continue_affine_pole (e : ℕ → ℕ) (m : ℕ) :
    ∃ b e', e 0 ≤ b ∧
      ∀ (E X : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [FiniteDimensional ℂ X]
        (K : ℝ) (Θ Θ' : Set E) (p : ℝ × E → X) (q : ℝ × E → X →L[ℂ] X)
        (r : ℝ × E → X →L[ℂ] X →L[ℂ] X),
        2 ≤ K → IsOpen Θ → IsOpen Θ' → Θ' ⊆ Θ →
        (∀ θ ∈ Θ', Metric.ball θ (K ^ e 0)⁻¹ ⊆ Θ) →
        PowerBound (strip K (e 0) Θ) K e p →
        PowerBound (strip K (e 0) Θ) K e q →
        PowerBound (strip K (e 0) Θ) K e r →
        (∀ θ ∈ Θ, IsUnit (q (0, θ)) ∧ ‖Ring.inverse (q (0, θ))‖ ≤ K ^ m ∧ r (0, θ) = 0) →
        ∃ y, PowerBound (strip K b Θ') K e' y ∧
          ∀ x ∈ strip K b Θ', p x + q x (y x) + r x (y x) (y x) = 0 := by
  let ey := sm (eC (eI e m) e)
  let pE := eA (eA e (eC e ey)) (eC (eC e ey) ey)
  let qE := eA (eA e (eC e ey)) (eC e ey)
  let ec (n : ℕ) := max (max (pE n) (qE n)) (max (e n) m)
  obtain ⟨b, et, hb, hcontinue⟩ := continuation_on_strip ec
  have hec : ∀ n, e n ≤ ec n := fun n => (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨b, eA ey et, (hec 0).trans hb, ?_⟩
  intro E X _ _ _ _ _ _ _ K Θ Θ' p q r hK hΘ hΘ' hsub hmargin hp hq hr hbase
  have hK0 : 0 < K := by linarith
  have hK1 : 1 ≤ K := by linarith
  let S := strip K (e 0) Θ
  have hS := strip_open (K := K) (b := e 0) hΘ
  let P : ℝ × E →L[ℝ] ℝ × E :=
    (inr ℝ ℝ E).comp (snd ℝ ℝ E)
  have hPn : ‖P‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    change max ‖(0 : ℝ)‖ ‖x.2‖ ≤ ‖x‖
    simpa only [norm_zero, max_eq_right (norm_nonneg _)] using _root_.norm_snd_le x
  have hP (x : ℝ × E) (hx : x ∈ S) : P x ∈ S := pole_mem_strip hK0 hx.2
  have hp₀ := pb_subset (pb_comp_right P hPn hS hp) hP
  have hq₀ := pb_subset (pb_comp_right P hPn hS hq) hP
  have hI := pb_inverse (m := m) hq₀ hS hK
    (fun x hx => (hbase x.2 hx.2).1) (fun x hx => (hbase x.2 hx.2).2.1)
  let y₀ : ℝ × E → X := fun x => -(Ring.inverse (q (0, x.2))) (p (0, x.2))
  have hy : PowerBound S K ey y₀ :=
    pb_of_bd fun n => (pb_bd (pb_eval_complex hS hK hI hp₀) hK1 n).neg
  let pp : ℝ × E → X := fun x => p x + q x (y₀ x) + r x (y₀ x) (y₀ x)
  let qq : ℝ × E → X →L[ℂ] X := fun x => q x + r x (y₀ x) + (r x).flip (y₀ x)
  have hpp : PowerBound S K pE pp :=
    pb_add (pb_add hp (pb_eval_complex hS hK hq hy) hS hK)
      (pb_eval_complex hS hK (pb_eval_complex hS hK hr hy) hy) hS hK
  have hqq : PowerBound S K qE qq :=
    pb_add (pb_add hq (pb_eval_complex hS hK hr hy) hS hK)
      (pb_eval_complex hS hK (pb_flip_complex hS hr) hy) hS hK
  let S₁ := strip K (ec 0) Θ
  have hs₁ : S₁ ⊆ S := strip_mono hK1 (hec _) Subset.rfl
  have hpp' := pb_subset (pb_mono (b := ec) hpp hK1 (fun j => (le_max_left _ _).trans (le_max_left _ _))) hs₁
  have hqq' := pb_subset
    (pb_mono (b := ec) (pb_restrict hS hqq) hK1 (fun j => (le_max_right _ _).trans (le_max_left _ _))) hs₁
  have hrr' := pb_subset (pb_mono (pb_bilinear_restrict hS hr) hK1 hec) hs₁
  have hm : ∀ θ ∈ Θ', Metric.ball θ (K ^ ec 0)⁻¹ ⊆ Θ := by
    intro θ hθ
    exact (Metric.ball_subset_ball (inv_anti₀ (pow_pos hK0 _) (pow_le_pow_right₀ hK1 (hec _)))).trans
      (hmargin θ hθ)
  have hbases : ∀ θ ∈ Θ', pp (0, θ) = 0 ∧
      ∃ J : X →L[ℝ] X, ‖J‖ ≤ K ^ ec 0 ∧
      (∀ z, (qq (0, θ)).restrictScalars ℝ (J z) = z) ∧
      ∀ z, J ((qq (0, θ)).restrictScalars ℝ z) = z := by
    intro θ hθ
    obtain ⟨hu, hnorm, hr₀⟩ := hbase θ (hsub hθ)
    have hright (z : X) : q (0, θ) ((Ring.inverse (q (0, θ))) z) = z :=
      congrArg (fun T : X →L[ℂ] X => T z) (Ring.mul_inverse_cancel _ hu)
    have hleft (z : X) : (Ring.inverse (q (0, θ))) (q (0, θ) z) = z :=
      congrArg (fun T : X →L[ℂ] X => T z) (Ring.inverse_mul_cancel _ hu)
    have hqq₀ : qq (0, θ) = q (0, θ) := by simp [qq, hr₀]
    refine ⟨?_, (Ring.inverse (q (0, θ))).restrictScalars ℝ, ?_, ?_, ?_⟩
    · simp [pp, y₀, hr₀, hright]
    · rw [norm_restrictScalars]
      exact hnorm.trans (pow_le_pow_right₀ hK1 ((le_max_right _ _).trans (le_max_right _ _)))
    · intro z
      rw [hqq₀]
      exact hright z
    · intro z
      rw [hqq₀]
      exact hleft z
  let : FiniteDimensional ℝ X := FiniteDimensional.trans ℝ ℂ X
  obtain ⟨z, hz, _, heq⟩ := hcontinue (E) X X K Θ Θ' pp
    (fun x => (qq x).restrictScalars ℝ) (fun x => (r x).bilinearRestrictScalars ℝ)
    hK hΘ' hm hpp' hqq' hrr' hbases
  have hsub' : strip K b Θ' ⊆ S := strip_mono hK1 ((hec _).trans hb) hsub
  refine ⟨fun x => y₀ x + z x, pb_add (pb_subset hy hsub') hz (strip_open hΘ') hK, ?_⟩
  intro x hx
  change p x + (q x).restrictScalars ℝ (y₀ x + z x) +
    (r x).bilinearRestrictScalars ℝ (y₀ x + z x) (y₀ x + z x) = 0
  rw [quadratic_translate]
  exact heq x hx

end BoundaryLayers.SlowColumns
