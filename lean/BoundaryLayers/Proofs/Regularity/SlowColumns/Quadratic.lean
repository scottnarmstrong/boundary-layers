/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Continuation.Main
import all BoundaryLayers.Proofs.Regularity.Continuation.Main

/-! Local uniqueness for the slow-pair continuation. -/

noncomputable section

namespace BoundaryLayers.SlowColumns

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

public theorem quadratic_unique
    (p : Y) (q q₀ : X →L[ℝ] Y) (r : X →L[ℝ] X →L[ℝ] Y)
    (J : Y →L[ℝ] X) (hJ : ∀ x, J (q₀ x) = x)
    (y₁ y₂ : X)
    (h₁ : p + q y₁ + r y₁ y₁ = 0) (h₂ : p + q y₂ + r y₂ y₂ = 0)
    (hsmall : ‖J‖ * (‖q - q₀‖ + ‖r‖ * ‖y₁‖ + ‖r‖ * ‖y₂‖) < 1) :
    y₁ = y₂ := by
  let d := y₁ - y₂
  have hb : r y₁ d + r d y₂ = r y₁ y₁ - r y₂ y₂ := by
    simp only [d, map_sub, sub_apply]
    abel
  have hd : q₀ d = -((q - q₀) d + r y₁ d + r d y₂) := by
    have hdiff : q d + (r y₁ y₁ - r y₂ y₂) = 0 := calc
      _ = (p + q y₁ + r y₁ y₁) - (p + q y₂ + r y₂ y₂) := by
        simp only [d, map_sub]
        abel
      _ = _ := by rw [h₁, h₂, sub_zero]
    apply eq_neg_of_add_eq_zero_right
    calc
      _ = q d + (r y₁ y₁ - r y₂ y₂) := by
        rw [← hb]
        simp only [sub_apply]
        abel
      _ = _ := hdiff
  have hy : ‖d‖ ≤ (‖J‖ * (‖q - q₀‖ + ‖r‖ * ‖y₁‖ + ‖r‖ * ‖y₂‖)) * ‖d‖ := by
    have hq : ‖(q - q₀) d‖ ≤ ‖q - q₀‖ * ‖d‖ := (q - q₀).le_opNorm _
    have hr₁ : ‖r y₁ d‖ ≤ (‖r‖ * ‖y₁‖) * ‖d‖ :=
      ((r y₁).le_opNorm _).trans (mul_le_mul_of_nonneg_right (r.le_opNorm y₁) (norm_nonneg _))
    have hr₂ : ‖r d y₂‖ ≤ (‖r‖ * ‖y₂‖) * ‖d‖ := calc
      _ ≤ ‖r d‖ * ‖y₂‖ := (r d).le_opNorm _
      _ ≤ (‖r‖ * ‖d‖) * ‖y₂‖ := mul_le_mul_of_nonneg_right (r.le_opNorm d) (norm_nonneg _)
      _ = _ := by ring
    have hsum : ‖(q - q₀) d + r y₁ d + r d y₂‖ ≤
        (‖q - q₀‖ + ‖r‖ * ‖y₁‖ + ‖r‖ * ‖y₂‖) * ‖d‖ := by
      rw [add_mul, add_mul]
      exact (norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add hq hr₁)) hr₂)
    calc
      _ = ‖J (q₀ d)‖ := by rw [hJ]
      _ ≤ ‖J‖ * ‖q₀ d‖ := J.le_opNorm _
      _ ≤ _ := by rw [hd, norm_neg, mul_assoc]; exact mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
  by_contra hne
  have hpos : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  exact (not_le_of_gt (mul_lt_mul_of_pos_right hsmall hpos)) (by simpa only [one_mul] using hy)

open Set
open scoped ContDiff

public theorem powerBound_glue {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : IsOpen S) {K : ℝ} {e : ℕ → ℕ}
    (B : ι → Set E) (f : ι → E → Y)
    (hopen : ∀ i, IsOpen (B i)) (hcover : ∀ x ∈ S, ∃ i, x ∈ B i)
    (hbound : ∀ i, PowerBound (B i) K e (f i))
    (hcompatible : ∀ i j, EqOn (f i) (f j) (S ∩ (B i ∩ B j))) :
    ∃ g, PowerBound S K e g ∧ ∀ i, EqOn g (f i) (S ∩ B i) := by
  classical
  let g (x : E) : Y := if hx : x ∈ S then f (hcover x hx).choose x else 0
  have hagree (i : ι) : EqOn g (f i) (S ∩ B i) := by
    intro x hx
    rw [show g x = f (hcover x hx.1).choose x by simp only [g, dite_eq_left hx.1]]
    exact hcompatible _ _ ⟨hx.1, (hcover x hx.1).choose_spec, hx.2⟩
  refine ⟨g, ⟨?_, ?_⟩, hagree⟩
  · intro x hx
    obtain ⟨i, hi⟩ := hcover x hx
    have hg : g =ᶠ[nhds x] f i :=
      Filter.eventuallyEq_of_mem ((hS.inter (hopen i)).mem_nhds ⟨hx, hi⟩) (hagree i)
    have hc : ContDiffAt ℝ ∞ (f i) x :=
      (hbound i).1.contDiffAt ((hopen i).mem_nhds hi)
    exact (hc.congr_of_eventuallyEq hg).contDiffWithinAt
  · intro n x hx
    obtain ⟨i, hi⟩ := hcover x hx
    have hg : g =ᶠ[nhds x] f i :=
      Filter.eventuallyEq_of_mem ((hS.inter (hopen i)).mem_nhds ⟨hx, hi⟩) (hagree i)
    rw [(hg.iteratedFDeriv ℝ n).self_of_nhds]
    exact (hbound i).2 n x hi

public theorem continuation_on_strip (e : ℕ → ℕ) :
    ∃ (b : ℕ) (e' : ℕ → ℕ), e 0 ≤ b ∧
      ∀ (E X Y : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
        [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
        (K : ℝ) (Θ Θ' : Set E) (p : ℝ × E → Y) (q : ℝ × E → X →L[ℝ] Y)
        (r : ℝ × E → X →L[ℝ] X →L[ℝ] Y),
        2 ≤ K → IsOpen Θ' → (∀ θ ∈ Θ', Metric.ball θ (K ^ e 0)⁻¹ ⊆ Θ) →
        PowerBound (Ioo (-(K ^ e 0)⁻¹) (K ^ e 0)⁻¹ ×ˢ Θ) K e p →
        PowerBound (Ioo (-(K ^ e 0)⁻¹) (K ^ e 0)⁻¹ ×ˢ Θ) K e q →
        PowerBound (Ioo (-(K ^ e 0)⁻¹) (K ^ e 0)⁻¹ ×ˢ Θ) K e r →
        (∀ θ ∈ Θ', p (0, θ) = 0 ∧ ∃ J : Y →L[ℝ] X, ‖J‖ ≤ K ^ e 0 ∧
          (∀ g, q (0, θ) (J g) = g) ∧ ∀ y, J (q (0, θ) y) = y) →
        ∃ y : ℝ × E → X, PowerBound (Ioo (-(K ^ b)⁻¹) (K ^ b)⁻¹ ×ˢ Θ') K e' y ∧
          (∀ θ ∈ Θ', y (0, θ) = 0) ∧
          ∀ x ∈ Ioo (-(K ^ b)⁻¹) (K ^ b)⁻¹ ×ˢ Θ',
            p x + q x (y x) + r x (y x) (y x) = 0 := by
  obtain ⟨c, e', hc⟩ := RegContinuation.proof e
  let b := c + 2 * e 0 + e 1 + e' 1 + 3
  refine ⟨b, e', by omega, ?_⟩
  intro E X Y _ _ _ _ _ _ _ _ _ K Θ Θ' p q r hK hΘ' hmargin hp hq hr hbase
  have hK1 : 1 ≤ K := by linarith
  have hK0 : 0 < K := by linarith
  let radius (n : ℕ) : ℝ := (K ^ n)⁻¹
  have hpositive (n : ℕ) : 0 < radius n := inv_pos.mpr (pow_pos hK0 _)
  have hmono : Antitone radius := fun m n hmn =>
    inv_anti₀ (pow_pos hK0 _) (pow_le_pow_right₀ hK1 hmn)
  let S := Ioo (-radius b) (radius b) ×ˢ Θ'
  let B (θ : Θ') := Metric.ball ((0 : ℝ), (θ : E)) (radius b)
  have hsubset (θ : Θ') : Metric.ball ((0 : ℝ), (θ : E)) (radius (e 0)) ⊆
      Ioo (-radius (e 0)) (radius (e 0)) ×ˢ Θ := by
    intro x hx
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero] at hx
    exact ⟨abs_lt.mp hx.1, hmargin θ θ.property hx.2⟩
  have hloc (θ : Θ') : ∃ f : ℝ × E → X, f (0, θ) = 0 ∧
      PowerBound (B θ) K e' f ∧
      ∀ x ∈ B θ, p x + q x (f x) + r x (f x) (f x) = 0 := by
    obtain ⟨hp₀, J, hJ, hJr, hJl⟩ := hbase θ θ.property
    have hpb {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
        {f : ℝ × E → Z} (hf : PowerBound (Ioo (-radius (e 0)) (radius (e 0)) ×ˢ Θ) K e f) :
        PowerBound (Metric.ball ((0 : ℝ), (θ : E)) (radius (e 0))) K e f :=
      ⟨hf.1.mono (hsubset θ), fun n x hx => hf.2 n x (hsubset θ hx)⟩
    obtain ⟨f, hf, hfb, hfe⟩ := hc (ℝ × E) X Y K (0, (θ : E)) p q r 0 J hK
      (hpb hp) (hpb hq) (hpb hr) (by simp [hK0.le]) hJ
      (by simpa using hp₀) (by simpa using hJr) (by simpa using hJl)
    have hsmall : B θ ⊆ Metric.ball ((0 : ℝ), (θ : E)) (radius c) :=
      Metric.ball_subset_ball (hmono (by omega))
    exact ⟨f, hf, ⟨hfb.1.mono hsmall, fun n x hx => hfb.2 n x (hsmall hx)⟩,
      fun x hx => hfe x (hsmall hx)⟩
  choose f hf hfb hfe using hloc
  have hcover : ∀ x ∈ S, ∃ θ, x ∈ B θ := by
    intro x hx
    refine ⟨⟨x.2, hx.2⟩, ?_⟩
    rw [show B ⟨x.2, hx.2⟩ = Metric.ball ((0 : ℝ), x.2) (radius b) from rfl,
      Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, dist_self, max_lt_iff]
    exact ⟨abs_lt.mpr hx.1, hpositive b⟩
  have lip {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {i : Θ'}
      {f : ℝ × E → Z} {n : ℕ → ℕ} {A : ℕ}
      (h : PowerBound (Metric.ball ((0 : ℝ), (i : E)) (radius A)) K n f)
      (x : ℝ × E) (hx : x ∈ B i) (hA : A ≤ b) :
      ‖f x - f (0, i)‖ ≤ K ^ n 1 * radius b := by
    have hcover' : B i ⊆ Metric.ball ((0 : ℝ), (i : E)) (radius A) :=
      Metric.ball_subset_ball (hmono hA)
    have hh := RegContinuation.lip h (hcover' hx)
      (Metric.mem_ball_self (hpositive A))
    exact hh.trans (by gcongr; exact (by simpa only [dist_eq_norm] using (Metric.mem_ball.mp hx).le))
  have hcompat (i j : Θ') : EqOn (f i) (f j) (S ∩ (B i ∩ B j)) := by
    intro x hx
    obtain ⟨_, J, hJ, _, hJl⟩ := hbase i i.property
    apply quadratic_unique (p x) (q x) (q (0, i)) (r x) J hJl
      (f i x) (f j x) (hfe i x hx.2.1) (hfe j x hx.2.2)
    have hq' : PowerBound (Metric.ball ((0 : ℝ), (i : E)) (radius (e 0))) K e q :=
      ⟨hq.1.mono (hsubset i), fun n x hx => hq.2 n x (hsubset i hx)⟩
    have hqdist := lip hq' x hx.2.1 (by omega)
    have hfi := lip (hfb i) x hx.2.1 le_rfl
    have hfj := lip (hfb j) x hx.2.2 le_rfl
    rw [hf i, sub_zero] at hfi
    rw [hf j, sub_zero] at hfj
    have hxorig := hsubset i (Metric.ball_subset_ball (hmono (by omega : e 0 ≤ b)) hx.2.1)
    have hrr : ‖r x‖ ≤ K ^ e 0 := by simpa using hr.2 0 x hxorig
    calc
      _ ≤ K ^ e 0 * (K ^ e 1 * radius b +
            K ^ e 0 * (K ^ e' 1 * radius b) + K ^ e 0 * (K ^ e' 1 * radius b)) := by
        gcongr
      _ ≤ 3 * (K ^ (2 * e 0 + e 1 + e' 1) * radius b) := by
        have ha : K ^ (e 0 + e 1) ≤ K ^ (2 * e 0 + e 1 + e' 1) :=
          pow_le_pow_right₀ hK1 (by omega)
        have hb : K ^ (e 0 + e 0 + e' 1) ≤ K ^ (2 * e 0 + e 1 + e' 1) :=
          pow_le_pow_right₀ hK1 (by omega)
        simp only [pow_add] at ha hb
        simp only [pow_add]
        have ha' := mul_le_mul_of_nonneg_right ha (hpositive b).le
        have hb' := mul_le_mul_of_nonneg_right hb (hpositive b).le
        linarith only [ha', hb']
      _ < 1 := by
        have hm : 8 ≤ K ^ (c + 3) := calc
          8 = (2 : ℝ) ^ 3 := by norm_num
          _ ≤ K ^ 3 := pow_le_pow_left₀ (by norm_num) hK _
          _ ≤ _ := pow_le_pow_right₀ hK1 (by omega)
        have hrad : K ^ (2 * e 0 + e 1 + e' 1) * radius b = (K ^ (c + 3))⁻¹ := by
          unfold radius b
          rw [show c + 2 * e 0 + e 1 + e' 1 + 3 = (2 * e 0 + e 1 + e' 1) + (c + 3) by omega,
            pow_add K (2 * e 0 + e 1 + e' 1) (c + 3), mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hK0.ne'),
                one_mul]
        rw [hrad]
        exact (mul_lt_mul_iff_of_pos_right (pow_pos hK0 (c + 3))).mp (by
          rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hK0.ne'), mul_one, one_mul]
          linarith)
  obtain ⟨y, hy, hagree⟩ :=
    powerBound_glue (isOpen_Ioo.prod hΘ') B f (fun _ => Metric.isOpen_ball) hcover hfb hcompat
  refine ⟨y, hy, ?_, ?_⟩
  · intro θ hθ
    have hmem : (0, θ) ∈ S ∩ B ⟨θ, hθ⟩ :=
      ⟨⟨⟨neg_neg_of_pos (hpositive b), hpositive b⟩, hθ⟩, Metric.mem_ball_self (hpositive b)⟩
    exact (hagree ⟨θ, hθ⟩ hmem).trans (hf ⟨θ, hθ⟩)
  · intro x hx
    obtain ⟨θ, hθ⟩ := hcover x hx
    rw [hagree θ ⟨hx, hθ⟩]
    exact hfe θ x hθ

public theorem quadratic_translate
    (p : Y) (q : X →L[ℝ] Y) (r : X →L[ℝ] X →L[ℝ] Y) (y₀ y : X) :
    p + q (y₀ + y) + r (y₀ + y) (y₀ + y) =
      (p + q y₀ + r y₀ y₀) + (q + r y₀ + r.flip y₀) y + r y y := by
  simp only [map_add, add_apply, ContinuousLinearMap.flip_apply]
  abel

end BoundaryLayers.SlowColumns
