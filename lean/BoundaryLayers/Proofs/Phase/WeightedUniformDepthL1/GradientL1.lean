/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Phase.Bounds
public import BoundaryLayers.Statements.Phase.Dictionary
public import BoundaryLayers.Statements.Phase.Weights
public import BoundaryLayers.Statements.Phase.Axis
public import BoundaryLayers.Statements.Phase.SmallMode
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! NOTE §5, weighted real-axis concentration and depth integration.
Lifted energy and qualitative tails: AKMP L807–829, SZ17 L565–605. -/

open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform
noncomputable section
namespace BoundaryLayers

variable {d m : ℕ}

private theorem weight_pos (eps : ℝ) (he : 0 < eps) (s : ℤ) (k : PhaseMode d) :
    0 < phaseWeight eps s k := by
  unfold phaseWeight
  positivity

private theorem weight_add (eps : ℝ) (he : 0 < eps) (s r : ℤ) (k : PhaseMode d) :
    phaseWeight eps (s + r) k = phaseWeight eps s k * phaseWeight eps r k := by
  unfold phaseWeight
  rw [zpow_add₀ (by positivity)]

private theorem weight_mono (s r : ℤ) (h : s ≤ r) (k : PhaseMode d) :
    phaseWeight 1 s k ≤ phaseWeight 1 r k := by
  unfold phaseWeight
  apply zpow_le_zpow_right₀ _ h
  linarith [norm_nonneg (lattice k)]

private theorem rep_norm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : PhaseMode d → F} {x : PhaseSeq d F} {s : ℤ} (hx : PhaseRep 1 s u x) :
    ‖x‖ = phaseNorm s u := by
  rw [phaseNorm, Real.sqrt_eq_rpow, lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two]
  congr 2
  funext k
  rw [hx k, norm_smul, Real.norm_eq_abs, abs_of_pos (weight_pos 1 one_pos s k)]

private theorem norm_compare {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : PhaseMode d → F} {x y : PhaseSeq d F} {e e' : ℝ} {s r : ℤ}
    (he : 0 < e) (he' : 0 < e') (hx : PhaseRep e s u x) (hy : PhaseRep e' r u y)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ k : PhaseMode d, phaseWeight e s k ≤ B * phaseWeight e' r k) :
    ‖x‖ ≤ B * ‖y‖ := by
  -- Compare each entry with the scaled second sequence.
  calc
    ‖x‖ ≤ ‖B • y‖ := by
      apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      intro k
      rw [hx k, lp.coeFn_smul, Pi.smul_apply, hy k, smul_smul, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (weight_pos e he s k),
        abs_of_nonneg (mul_nonneg hB (weight_pos e' he' r k).le)]
      gcongr
      exact h k
    _ = B * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hB]

private theorem p_pos {n : Point d} {k : PhaseMode d}
    (hn : Diophantine n) (hk : k ≠ 0) : 0 < phaseP n k := by
  obtain ⟨_, κ, hκ, hb⟩ := hn
  have hl : lattice k ≠ 0 := by
    intro he
    apply hk
    funext i
    have hi := congrArg (fun v : Point d => v i) he
    simpa [lattice, vec] using hi
  have hp := lt_of_lt_of_le (mul_pos hκ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hl) _)) (hb k hk)
  have he : project n (phaseFreq k) = (2 * Real.pi) • project n (lattice k) := by
    simp [phaseFreq, project, inner_smul_right, smul_sub, smul_smul, mul_comm]
  rw [phaseP, he, norm_smul]
  exact mul_pos (norm_pos_iff.mpr (by positivity : (2 * Real.pi : ℝ) ≠ 0)) hp

private theorem bounded_seq {F : Type} [NormedAddCommGroup F] (u : PhaseMode d → F)
    (w : PhaseMode d → ℝ) (hw : Summable w) (hw0 : ∀ k, 0 ≤ w k)
    {D : ℝ} (hD : 0 ≤ D) (h : ∀ k, ‖u k‖ ≤ D * w k) :
    ∃ x : PhaseSeq d F, (∀ k, x k = u k) ∧ ‖x‖ ≤ D * ∑' k, w k := by
  have hmem : Memℓp (fun k => D * w k) 1 := by
    apply memℓp_gen
    simpa [Real.norm_eq_abs, abs_of_nonneg hD, abs_of_nonneg (hw0 _)] using hw.mul_left D
  let x : PhaseSeq d F := ⟨u, (hmem.of_exponent_ge (by norm_num : (1 : ℝ≥0∞) ≤ 2)).mono h⟩
  refine ⟨x, fun _ => rfl, ?_⟩
  apply lp.norm_le_of_forall_sum_le (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    (mul_nonneg hD (tsum_nonneg hw0))
  intro T
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two]
  calc
    ∑ k ∈ T, ‖x k‖ ^ 2 ≤ ∑ k ∈ T, (D * w k) ^ 2 := by
      gcongr with k _
      exact h k
    _ ≤ (∑ k ∈ T, D * w k) ^ 2 := by
      rw [pow_two, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro k hk
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ => mul_nonneg hD (hw0 j)) hk)
        (mul_nonneg hD (hw0 k))
    _ ≤ (D * ∑' k, w k) ^ 2 := by
      rw [← Finset.mul_sum]
      exact pow_le_pow_left₀ (mul_nonneg hD (Finset.sum_nonneg fun k _ => hw0 k))
        (mul_le_mul_of_nonneg_left (hw.sum_le_tsum T (fun k _ => hw0 k)) hD) 2



private theorem input_nonneg (a : ℤ) (g : PhaseInput d m) : 0 ≤ phaseInputNorm a g := by
  cases g <;> simp only [phaseInputNorm, phaseNorm] <;> positivity

private theorem high_bound {n : Point d}
    {L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)}
    {f q : PhaseMode d → PhaseVec (Fin m)} {G : ℝ → PhaseSeq d (PhaseGrad d m)}
    (hEq : PhaseAxisEq n L f q G) {P : ℝ} (hP : 0 ≤ P)
    (hp : ∀ (ff qq : PhaseSeq d (PhaseVec (Fin m))), PhaseAxisEq n L ff qq G →
      ∀ τ, ‖G τ‖ + ‖L (G τ)‖ ≤ P * (‖ff‖ + ‖qq‖))
    (w : PhaseMode d → ℝ) (hsum : Summable w) (hw0 : ∀ k, 0 ≤ w k)
    {U D : ℝ} (hU : 0 ≤ U) (hD : 0 ≤ D)
    (hfq : ∀ k, ‖f k‖ + ‖q k‖ ≤ U*D*w k) :
    ∀ τ k, ‖G τ k‖ + ‖L (G τ) k‖ ≤ P*(2*U*(∑' k, w k))*D := by
  obtain ⟨ff,hff,hffn⟩ := bounded_seq f w hsum hw0 (by positivity : 0 ≤ U*D)
    (fun k => (le_add_of_nonneg_right (norm_nonneg (q k))).trans (hfq k))
  obtain ⟨qq,hqq,hqqn⟩ := bounded_seq q w hsum hw0 (by positivity : 0 ≤ U*D)
    (fun k => (le_add_of_nonneg_left (norm_nonneg (f k))).trans (hfq k))
  have hEq' : PhaseAxisEq n L ff qq G := by
    intro τ k
    rw [hff,hqq]
    exact hEq τ k
  intro τ k
  calc
    _ ≤ ‖G τ‖ + ‖L (G τ)‖ :=
      add_le_add (lp.norm_apply_le_norm (by norm_num) _ _) (lp.norm_apply_le_norm (by norm_num) _ _)
    _ ≤ P * (‖ff‖ + ‖qq‖) := hp ff qq hEq' τ
    _ ≤ P * (U*D*(∑' k,w k) + U*D*(∑' k,w k)) :=
      mul_le_mul_of_nonneg_left (add_le_add hffn hqqn) hP
    _ = _ := by ring

private theorem scaled_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ C*b) (z : F) :
    ‖a • z‖ ≤ C * ‖b • z‖ := by
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

private theorem modal_bound {s h : ℤ} {eps : ℝ} (hep : 0 < eps)
    {f q : PhaseMode d → PhaseVec (Fin m)}
    {G G' H H' : ℝ → PhaseMode d → PhaseGrad d m}
    (hG : ∀ τ k, ∃ z : PhaseGrad d m, G τ k = phaseWeight eps s k • z ∧
        G' τ k = phaseWeight eps h k • z)
    (hH : ∀ τ k, ∃ z : PhaseGrad d m, H τ k = phaseWeight eps s k • z ∧
        H' τ k = phaseWeight eps h k • z)
    {w : PhaseMode d → ℝ} (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∀ k, w k ≤ 1)
    {B B' U D P S : ℝ} (hB : 0 ≤ B) (hB' : 0 ≤ B') (hU : 0 ≤ U) (hD : 0 ≤ D)
    (hratio : ∀ k, phaseWeight eps s k ≤ B*B'*w k*phaseWeight eps h k)
    (hfq : ∀ k, ‖phaseWeight eps h k • f k‖ + ‖phaseWeight eps h k • q k‖ ≤ U*D*w k)
    (hhigh : ∀ τ k, ‖G' τ k‖ + ‖H' τ k‖ ≤ P*(2*U*S)*D) :
    ∀ τ k, ‖phaseWeight eps s k • f k‖ + ‖phaseWeight eps s k • q k‖ +
      ‖G τ k‖ + ‖H τ k‖ ≤ (B*B'*(2*U+P*(2*U*S)))*D*w k := by
  intro τ k
  have hc {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (z : F) :=
    scaled_bound (weight_pos eps hep s k).le (weight_pos eps hep h k).le (hratio k) z
  obtain ⟨z,hz,hz'⟩ := hG τ k
  obtain ⟨y,hy,hy'⟩ := hH τ k
  rw [hz,hy]
  have hhigh' := hhigh τ k
  rw [hz',hy'] at hhigh'
  apply (add_le_add (add_le_add (add_le_add (hc (f k)) (hc (q k))) (hc z)) (hc y)).trans
  have hfq' : ‖phaseWeight eps h k • f k‖ + ‖phaseWeight eps h k • q k‖ ≤ 2*U*D := by
    calc
      _ ≤ U*D*w k := hfq k
      _ ≤ U*D*1 := mul_le_mul_of_nonneg_left (hw1 k) (by positivity)
      _ ≤ _ := by nlinarith [show 0 ≤ U*D by positivity]
  calc
    _ = B*B'*w k * ((‖phaseWeight eps h k • f k‖ + ‖phaseWeight eps h k • q k‖) +
      (‖phaseWeight eps h k • z‖ + ‖phaseWeight eps h k • y‖)) := by ring
    _ ≤ B*B'*w k * (2*U*D + P*(2*U*S)*D) :=
      mul_le_mul_of_nonneg_left (add_le_add hfq' hhigh') (mul_nonneg (mul_nonneg hB hB') (hw0 k))
    _ = _ := by ring


private theorem depth_transfer {u : ℝ → PhaseMode d → PhaseGrad d m}
    {E Z Y : ℝ → PhaseSeq d (PhaseGrad d m)} {eps : ℝ} (hep : 0 < eps)
    {s r : ℤ} (hsr : s ≤ r) {B R J V D S : ℝ}
    (hB0 : 0 ≤ B) (hR : 0 < R) (hD : 0 ≤ D)
    (hb₀ : ∀ k : PhaseMode d, 0 < phaseWeight eps s k ∧
      phaseWeight eps s k ≤ B*phaseWeight 1 s k ∧ phaseWeight 1 s k ≤ B*phaseWeight eps s k)
    (hE : Integrable E) (hZ : Integrable Z) (hY2 : MemLp Y 2 volume)
    (hrep : ∀ t > 0, PhaseRep eps s (u t) (E t))
    (hZrep : ∀ t > 0, PhaseRep 1 s (u t) (Z t))
    (hYrep : ∀ t > 0, PhaseRep 1 r (u t) (Y t))
    (hzero : ∀ t ≤ 0, E t = 0) (hZzero : ∀ t ≤ 0, Z t = 0)
    (hYzero : ∀ t ≤ 0, Y t = 0)
    (hEn : normLp 2 (volume.restrict (Ioi (0:ℝ))) (fun t => phaseNorm r (u t)) ≤ J*D)
    (hL1 : (∫ t, ‖E t‖) ≤ R*(normLp 2 volume E + V*D*S)) :
    LpBound 1 (volume.restrict (Ioi (0:ℝ))) (fun t => phaseNorm s (u t))
      ((B*R*(B*J+V*S)+1)*D) := by
  have hyEq : ∀ t, ‖Y t‖ = (Ioi (0:ℝ)).indicator (fun t => phaseNorm r (u t)) t := by
    intro t
    by_cases ht : 0 < t
    · rw [indicator_of_mem (show t ∈ Ioi (0:ℝ) from ht)]
      exact rep_norm (hYrep t ht)
    · rw [hYzero t (le_of_not_gt ht), norm_zero, indicator_of_notMem (show t ∉ Ioi (0:ℝ) from ht)]
  have hYn : normLp 2 volume Y ≤ J*D := by
    rw [normLp, ← lpNorm_norm hY2.aestronglyMeasurable]
    simp_rw [hyEq]
    rw [← toReal_eLpNorm, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioi, toReal_eLpNorm]
    exact hEn
  have hEY : ∀ t, ‖E t‖ ≤ B * ‖Y t‖ := by
    intro t
    by_cases ht : 0 < t
    · apply norm_compare hep one_pos (hrep t ht) (hYrep t ht) hB0
      intro k
      exact (hb₀ k).2.1.trans (mul_le_mul_of_nonneg_left
        (weight_mono s r hsr k) hB0)
    · simp [hzero t (le_of_not_gt ht), hYzero t (le_of_not_gt ht)]
  have hEn' : normLp 2 volume E ≤ B*J*D := by
    calc
      _ ≤ lpNorm (B • fun t => ‖Y t‖) (exponent 2) volume :=
        lpNorm_mono_real (by simpa [exponent] using hY2.norm.const_smul B) hEY
      _ = B * normLp 2 volume Y := by
        rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg hB0, lpNorm_norm hY2.aestronglyMeasurable, normLp]
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hYn hB0
  have hzEq : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ‖Z t‖ = phaseNorm s (u t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact rep_norm (hZrep t ht)
  have hZE : ∀ t, ‖Z t‖ ≤ B * ‖E t‖ := by
    intro t
    by_cases ht : 0 < t
    · exact norm_compare one_pos hep (hZrep t ht) (hrep t ht) hB0 (fun k => (hb₀ k).2.2)
    · simp [hZzero t (le_of_not_gt ht), hzero t (le_of_not_gt ht)]
  have hzint : IntegrableOn (fun t => ‖Z t‖) (Ioi (0:ℝ)) := hZ.norm.integrableOn
  have htarget : Integrable (fun t => phaseNorm s (u t)) (volume.restrict (Ioi (0:ℝ))) :=
    hzint.congr hzEq
  refine ⟨by simpa [exponent] using (memLp_one_iff_integrable.mpr htarget), ?_⟩
  rw [normLp, show exponent 1 = 1 by norm_num [exponent], lpNorm_one_eq_integral_norm htarget.aestronglyMeasurable]
  have hn : ∀ t, ‖phaseNorm s (u t)‖ = phaseNorm s (u t) := fun t => Real.norm_of_nonneg (Real.sqrt_nonneg _)
  simp_rw [hn]
  rw [← integral_congr_ae hzEq]
  calc
    _ ≤ ∫ t, ‖Z t‖ := by
      exact integral_mono_measure (Measure.restrict_le_self) (ae_of_all _ fun t => norm_nonneg _) hZ.norm
    _ ≤ ∫ t, B * ‖E t‖ := integral_mono hZ.norm (hE.norm.const_mul B) hZE
    _ = B * ∫ t, ‖E t‖ := integral_const_mul B _
    _ ≤ B * (R * (normLp 2 volume E + V*D*S)) := mul_le_mul_of_nonneg_left hL1 hB0
    _ ≤ B * (R * (B*J*D + V*D*S)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add_left hEn' _) hR.le) hB0
    _ ≤ _ := by nlinarith



private theorem weight_bounds {d m : ℕ} (s : ℤ) (b : ℕ) (eps : ℝ) (hep : 0 < eps)
    (B B' T D : ℝ) (hB0 : 0 ≤ B) (hB0' : 0 ≤ B')
    (f₀ q₀ : PhaseMode d → PhaseVec (Fin m))
    (hb₀ : ∀ k : PhaseMode d, phaseWeight eps s k ≤ B*phaseWeight 1 s k)
    (hb₁ : ∀ k : PhaseMode d, phaseWeight eps (s+b) k ≤ B'*phaseWeight 1 (s+b) k ∧
      phaseWeight 1 (s+b) k ≤ B'*phaseWeight eps (s+b) k)
    (ht' : ∀ k, phaseWeight 1 (s+b+b) k*(‖f₀ k‖+‖q₀ k‖) ≤ T*D) :
    let w := fun k : PhaseMode d => phaseWeight 1 (-(b:ℤ)) k
    (∀ k, phaseWeight eps s k ≤ B*B'*w k*phaseWeight eps (s+b) k) ∧
    (∀ k, ‖phaseWeight eps (s+b) k • f₀ k‖ + ‖phaseWeight eps (s+b) k • q₀ k‖ ≤ B'*T*D*w k) := by
  dsimp only
  let w : PhaseMode d → ℝ := fun k => phaseWeight 1 (-(b:ℤ)) k
  let h : ℤ := s+b
  let a : ℤ := h+b
  let U := B'*T
  have hw0 : ∀ k, 0 ≤ w k := fun k => (weight_pos 1 one_pos _ k).le
  have hweight : ∀ k, phaseWeight 1 h k = phaseWeight 1 a k * w k := by
    intro k
    rw [← weight_add 1 one_pos]
    congr 1
    dsimp [a]
    ring
  have hratio : ∀ k, phaseWeight eps s k ≤ B * B' * w k * phaseWeight eps h k := by
    intro k
    have hh : phaseWeight 1 s k = phaseWeight 1 h k * w k := by
      rw [← weight_add 1 one_pos]
      congr 1
      dsimp [h]
      ring
    calc
      _ ≤ B * phaseWeight 1 s k := hb₀ k
      _ = B * w k * phaseWeight 1 h k := by rw [hh]; ring
      _ ≤ B * w k * (B' * phaseWeight eps h k) :=
        mul_le_mul_of_nonneg_left (hb₁ k).2 (mul_nonneg hB0 (hw0 k))
      _ = _ := by ring
  have hfq : ∀ k, ‖phaseWeight eps h k • f₀ k‖ + ‖phaseWeight eps h k • q₀ k‖ ≤ U * D * w k := by
    intro k
    simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (weight_pos eps hep h k)]
    rw [← mul_add]
    calc
      _ ≤ (B' * phaseWeight 1 h k) * (‖f₀ k‖ + ‖q₀ k‖) :=
        mul_le_mul_of_nonneg_right (hb₁ k).1 (by positivity)
      _ = B' * w k * (phaseWeight 1 a k * (‖f₀ k‖ + ‖q₀ k‖)) := by rw [hweight]; ring
      _ ≤ B' * w k * (T * D) := mul_le_mul_of_nonneg_left (ht' k) (mul_nonneg hB0' (hw0 k))
      _ = _ := by dsimp [U]; ring
  exact ⟨hratio,hfq⟩


private theorem axis_apply {d m : ℕ} {n : Point d}
    {s : ℤ} {b : ℕ} {eps : ℝ} (hep : 0 < eps)
    {L L' : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)}
    {G G' : ℝ → PhaseSeq d (PhaseGrad d m)} {I N : ℝ}
    {f q : PhaseMode d → PhaseVec (Fin m)}
    (hEq' : PhaseAxisEq n L' (fun k => phaseWeight eps (s+b) k • f k)
      (fun k => phaseWeight eps (s+b) k • q k) G')
    {B B' U D P R : ℝ} (hB0 : 0 ≤ B) (hB0' : 0 ≤ B') (hU : 0 ≤ U) (hD : 0 ≤ D) (hP : 0 ≤ P)
    (hp : ∀ (ff qq : PhaseSeq d (PhaseVec (Fin m))), PhaseAxisEq n L' ff qq G' →
      ∀ τ, ‖G' τ‖ + ‖L' (G' τ)‖ ≤ P*(‖ff‖+‖qq‖))
    (hr : ∀ (c : PhaseMode d → ℝ), Summable c →
      (∀ τ k, ‖phaseWeight eps s k • f k‖ + ‖phaseWeight eps s k • q k‖ +
        ‖G τ k‖ + ‖L (G τ) k‖ ≤ c k) →
      I ≤ R*(N + ∑' k, c k))
    (hG : ∀ τ k, ∃ z : PhaseGrad d m, G τ k = phaseWeight eps s k • z ∧
      G' τ k = phaseWeight eps (s+b) k • z)
    (hH : ∀ τ k, ∃ z : PhaseGrad d m, L (G τ) k = phaseWeight eps s k • z ∧
      L' (G' τ) k = phaseWeight eps (s+b) k • z)
    (hsum : Summable (fun k : PhaseMode d => phaseWeight 1 (-(b:ℤ)) k))
    (hratio : ∀ k : PhaseMode d, phaseWeight eps s k ≤ B*B'*phaseWeight 1 (-(b:ℤ)) k*phaseWeight eps (s+b) k)
    (hfq : ∀ k, ‖phaseWeight eps (s+b) k • f k‖ + ‖phaseWeight eps (s+b) k • q k‖ ≤
      U*D*phaseWeight 1 (-(b:ℤ)) k) :
    let S := ∑' k : PhaseMode d, phaseWeight 1 (-(b:ℤ)) k
    let V := B*B'*(2*U+P*(2*U*S))
    I ≤ R*(N+V*D*S) := by
  let w : PhaseMode d → ℝ := fun k => phaseWeight 1 (-(b:ℤ)) k
  let S := ∑' k, w k
  let V := B*B'*(2*U+P*(2*U*S))
  have hw0 : ∀ k, 0 ≤ w k := fun k => (weight_pos 1 one_pos _ k).le
  have hhigh' : ∀ τ k, ‖G' τ k‖ + ‖L' (G' τ) k‖ ≤ P*(2*U*S)*D :=
    high_bound (L := L') (G := G')
      (f := fun k => phaseWeight eps (s+b) k • f k)
      (q := fun k => phaseWeight eps (s+b) k • q k) hEq' hP hp w hsum hw0 hU hD hfq
  have hwle : ∀ k, w k ≤ 1 := by
    intro k
    have hh := weight_mono (-(b : ℤ)) 0 (by omega) k
    change w k ≤ phaseWeight 1 0 k at hh
    simpa only [phaseWeight, zpow_zero] using hh
  have hamp := modal_bound (s := s) (h := s+b) (f := f) (q := q)
    (w := w) (B := B) (B' := B') (U := U) (D := D) (P := P) (S := S) hep
    (G := fun τ k => G τ k) (G' := fun τ k => G' τ k)
    (H := fun τ k => L (G τ) k) (H' := fun τ k => L' (G' τ) k)
    hG hH
    hw0 hwle hB0 hB0' hU hD hratio hfq hhigh'
  have hL1 := hr (fun k => V*D*w k) (hsum.mul_left (V*D)) hamp
  rw [tsum_mul_left] at hL1
  exact hL1

private theorem layer_bound
    (hdepth : PhaseDepthSpectra.Stmt) (haxis : PhaseRealAxis.Stmt)
    {d m : ℕ} (hd : 2 ≤ d) (hm : 0 < m)
    {ell K : ℝ} (hell : 0 < ell)
    (A : Coeff d m) (hA : SmoothCoefficients A) (hEll : Elliptic ell A)
    (n : Point d) (g : PhaseInput d m) (v : LiftFunction d m) (hn : Diophantine n)
    (hs : PhaseSolves A n g v)
    (s : ℤ) (b : ℕ) (eps : ℝ) (hep : 0 < eps)
    (L L' : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (hLk : PhaseAccretive (ell/2) K L) (hLk' : PhaseAccretive (ell/2) K L')
    (hrepL : PhaseKernelRep A eps s L) (hrepL' : PhaseKernelRep A eps (s+b) L')
    (B B' T J P R : ℝ) (hB0 : 0 ≤ B) (hB0' : 0 ≤ B') (hT : 0 < T)
    (hP : 0 < P) (hR : 0 < R)
    (hsum : Summable (fun k : PhaseMode d => phaseWeight 1 (-(b:ℤ)) k))
    (hb₀ : ∀ k : PhaseMode d, 0 < phaseWeight eps s k ∧
      phaseWeight eps s k ≤ B*phaseWeight 1 s k ∧ phaseWeight 1 s k ≤ B*phaseWeight eps s k)
    (hb₁ : ∀ k : PhaseMode d, 0 < phaseWeight eps (s+b) k ∧
      phaseWeight eps (s+b) k ≤ B'*phaseWeight 1 (s+b) k ∧ phaseWeight 1 (s+b) k ≤ B'*phaseWeight eps (s+b) k)
    (hp : ∀ {d m : ℕ} (n : Point d), ‖n‖ = 1 → (∀ k ≠ 0, 0 < phaseP n k) →
      ∀ (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)),
        PhaseAccretive (ell/2) K L →
      ∀ (f q : PhaseSeq d (PhaseVec (Fin m))) (G : ℝ → PhaseSeq d (PhaseGrad d m)),
        PhaseAxisEq n L f q G → ∀ τ, ‖G τ‖ + ‖L (G τ)‖ ≤ P*(‖f‖+‖q‖))
    (hr : ∀ {d m : ℕ} (n : Point d), ‖n‖ = 1 → (∀ k ≠ 0, 0 < phaseP n k) →
      ∀ (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)),
        PhaseAccretive (ell/2) K L →
      ∀ (f q : PhaseMode d → PhaseVec (Fin m)) (E : ℝ → PhaseSeq d (PhaseGrad d m))
        (c : PhaseMode d → ℝ), Integrable E → MemLp E 2 volume → PhaseAxisEq n L f q (𝓕 E) →
        Summable c → (∀ τ k, ‖f k‖ + ‖q k‖ + ‖(𝓕 E) τ k‖ + ‖L ((𝓕 E) τ) k‖ ≤ c k) →
        (∫ t, ‖E t‖) ≤ R*(normLp 2 volume E + ∑' k, c k))
    (ht' : ∀ k : PhaseMode d, phaseWeight 1 (s+b+b) k *
        (‖phaseU n v 0 k‖ + ‖phaseNormalizedFlux A n v k‖) ≤ T*phaseInputNorm (s+b+b+2) g)
    (hEn : normLp 2 (volume.restrict (Ioi (0:ℝ))) (fun t => phaseNorm (s+b+b+1) (phaseE n v t)) ≤
      J*phaseInputNorm (s+b+b+2) g) :
    let S := ∑' k : PhaseMode d, phaseWeight 1 (-(b:ℤ)) k
    let U := B'*T
    let V := B*B'*(2*U+P*(2*U*S))
    LpBound 1 (volume.restrict (Ioi (0:ℝ))) (fun t => phaseNorm s (phaseE n v t))
      ((B*R*(B*J+V*S)+1)*phaseInputNorm (s+b+b+2) g) := by
  classical
  dsimp only
  let w : PhaseMode d → ℝ := fun k => phaseWeight 1 (-(b:ℤ)) k
  have hw0 : ∀ k, 0 ≤ w k := fun k => (weight_pos 1 one_pos _ k).le
  let S := ∑' k, w k
  let U := B'*T
  have hU : 0 ≤ U := by positivity
  let V := B*B'*(2*U+P*(2*U*S))
  let h : ℤ := s+b
  let a : ℤ := h+b
  have hv : LiftClass n v ∧ LiftEquation A n v := by
    cases g with
    | inl f => exact ⟨hs.2.1, hs.2.2.1⟩
    | inr f => exact ⟨hs.2.1, hs.2.2.1⟩
  have hdep := hdepth A n v hd hm hA ⟨ell, hell, hEll⟩ hn hv.1 hv.2
  obtain ⟨E,Q,hE,hQ,hE2,_,hrep,hzero⟩ := hdep eps s hep
  obtain ⟨E',Q',hE',hQ',_,_,hrep',hzero'⟩ := hdep eps h hep
  obtain ⟨Z,_,hZ,_,_,_,hZrep,hZzero⟩ := hdep 1 s one_pos
  obtain ⟨Y,_,_,_,hY2,_,hYrep,hYzero⟩ := hdep 1 (a+1) one_pos
  obtain ⟨hEq,hF⟩ := haxis A n v hA hn hv.1 hv.2 eps s hep L hrepL E Q hE hQ hrep hzero
  obtain ⟨hEq',hF'⟩ := haxis A n v hA hn hv.1 hv.2 eps h hep L' hrepL' E' Q' hE' hQ' hrep' hzero'
  let D := phaseInputNorm (s + b + b + 2) g
  have hD : 0 ≤ D := input_nonneg _ _
  obtain ⟨hratio,hfq⟩ := weight_bounds s b eps hep B B' T D hB0 hB0'
    (phaseU n v 0) (phaseNormalizedFlux A n v) (fun k => (hb₀ k).2.1)
    (fun k => (hb₁ k).2) ht'
  have hL1 := axis_apply (G := 𝓕 E) (G' := 𝓕 E') (I := ∫ t, ‖E t‖)
    (N := normLp 2 volume E) hep hEq' hB0 hB0' hU hD hP.le
    (fun ff qq eq => hp n hn.1 (fun k hk => p_pos hn hk) L' hLk' ff qq (𝓕 E') eq)
    (hr n hn.1 (fun k hk => p_pos hn hk) L hLk _ _ E · hE hE2 hEq)
    (fun τ k => ⟨_,(hF k τ).1,(hF' k τ).1⟩)
    (fun τ k => ⟨_,(hF k τ).2,(hF' k τ).2⟩)
    hsum hratio hfq
  exact depth_transfer hep (by dsimp [a,h]; omega) hB0 hR hD hb₀ hE hZ hY2
    (fun t ht => (hrep t ht).1) (fun t ht => (hZrep t ht).1)
    (fun t ht => (hYrep t ht).1) (fun t ht => (hzero t ht).1)
    (fun t ht => (hZzero t ht).1) (fun t ht => (hYzero t ht).1) hEn hL1

public theorem PhaseGradientL1.of_inputs
    (hop : PhaseWeightedOperator.Stmt) (hw : PhaseWeightFacts.Stmt)
    (hdepth : PhaseDepthSpectra.Stmt) (haxis : PhaseRealAxis.Stmt)
    (hbound : PhaseAxisBound.Stmt) (hl1 : PhaseAxisL1.Stmt)
    (htrace : PhaseTraceModes.Stmt) (henergy : PhaseWeightedEnergy.Stmt) :
    PhaseGradientL1.Stmt := by
  classical
  intro d hd
  obtain ⟨b, hsum, hwfacts⟩ := hw d
  let w : PhaseMode d → ℝ := fun k => phaseWeight 1 (- (b : ℤ)) k
  have hw0 : ∀ k, 0 ≤ w k := fun k => (weight_pos 1 one_pos _ k).le
  let S := ∑' k, w k
  have hS : 0 ≤ S := tsum_nonneg hw0
  refine ⟨2*b+2, ?_⟩
  intro s
  let h : ℤ := s + b
  let a : ℤ := h + b
  obtain ⟨r₀, ho₀⟩ := hop d s
  obtain ⟨r₁, ho₁⟩ := hop d h
  obtain ⟨r₂, ht⟩ := htrace d a hd
  obtain ⟨r₃, he⟩ := henergy d (a+1) hd
  refine ⟨max (max r₀ r₁) (max r₂ r₃), ?_⟩
  intro m ell M hm hell hM
  obtain ⟨K₀, hK₀, e₀, he₀, he₀one, ho₀⟩ := ho₀ m ell M hell hM
  obtain ⟨K₁, hK₁, e₁, he₁, he₁one, ho₁⟩ := ho₁ m ell M hell hM
  obtain ⟨T, hT, ht⟩ := ht m ell M hm hell hM
  obtain ⟨J, hJ, he⟩ := he m ell M hm hell hM
  let eps := min e₀ e₁
  have hep : 0 < eps := lt_min he₀ he₁
  have heone : eps ≤ 1 := (min_le_left _ _).trans he₀one
  let K := max K₀ K₁
  have hK : 0 ≤ K := hK₀.le.trans (le_max_left _ _)
  obtain ⟨B, hB, hb₀⟩ := hwfacts s eps hep heone
  obtain ⟨B', hB', hb₁⟩ := hwfacts h eps hep heone
  obtain ⟨P, hP, hp⟩ := hbound (ell/2) K (by positivity) hK
  obtain ⟨R, hR, hr⟩ := hl1 (ell/2) K (by positivity) hK
  have hB0 : 0 ≤ B := by linarith
  have hB0' : 0 ≤ B' := by linarith
  let U := B' * T
  have hU : 0 ≤ U := by positivity
  let V := B * B' * (2*U + P*(2*U*S))
  refine ⟨B * R * (B*J + V*S) + 1, by positivity, ?_⟩
  intro A hA hEll hcoef n g v hn hs
  have hcoef' : ∀ r ≤ max (max r₀ r₁) (max r₂ r₃), CoefficientBound r M A :=
    fun r hle j hj => hcoef j (hj.trans hle)
  obtain ⟨L, hL, hrepL⟩ := ho₀ A hEll hA
    (hcoef' _ (le_trans (le_max_left _ _) (le_max_left _ _))) eps hep (min_le_left _ _)
  obtain ⟨L', hL', hrepL'⟩ := ho₁ A hEll hA
    (hcoef' _ (le_trans (le_max_right _ _) (le_max_left _ _))) eps hep (min_le_right _ _)
  have hLk : PhaseAccretive (ell/2) K L := ⟨hL.1.trans (le_max_left _ _), hL.2⟩
  have hLk' : PhaseAccretive (ell/2) K L' := ⟨hL'.1.trans (le_max_right _ _), hL'.2⟩
  have ht' := ht A hA hEll (hcoef' _ (le_trans (le_max_left _ _) (le_max_right _ _))) n g v hn hs
  have hEn := (he A hA hEll (hcoef' _ (le_trans (le_max_right _ _) (le_max_right _ _))) n g v hn hs).2
  have horder : s+b+b+2 = s + ((2*b+2 : ℕ) : ℤ) := by push_cast; ring
  rw [← horder]
  exact layer_bound hdepth haxis hd hm hell A hA hEll n g v hn hs s b eps hep L L'
    hLk hLk' hrepL hrepL' B B' T J P R hB0 hB0' hT hP hR hsum hb₀ hb₁ hp hr ht' (by simpa only [show a+1+1 = s+b+b+2 by dsimp [a,h]; ring] using hEn)
end BoundaryLayers
