/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Spaces
import all BoundaryLayers.Proofs.Regularity.SpacesNoKink.Profile
import all BoundaryLayers.Proofs.Regularity.SpacesBesov.Power
import all BoundaryLayers.Proofs.Regularity.SpacesBesov.Series
import BoundaryLayers.Proofs.Regularity.SpacesBesov.Lipschitz
import all BoundaryLayers.Proofs.Regularity.SpacesSobolev.Space
import all BoundaryLayers.Proofs.Regularity.Cone.Derivatives
import Mathlib.Analysis.Calculus.SmoothSeries

/-! The improved Besov and Sobolev bounds for a function without kinks. -/

open Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace BoundaryLayers.SpacesNoKink

variable {D : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
variable {ι : Type}

private noncomputable def splitPieces (a : ι → Point D) (B : ι → ℝ × Point D → V) :
    Sum ι ι → Point D → V :=
  Sum.elim (fun i => smoothTrace (a i) (fderiv ℝ (cone (a i) (B i)) (a i)))
    (fun i => quadraticRemainder (a i) (B i))

private noncomputable def splitCenters (hD : 1 ≤ D) (a : ι → Point D) : Sum ι ι → Point D :=
  Sum.elim (fun i => traceCenter hD (a i)) a

private def profileSum (J : ℕ) (b : ι → ℕ → ℝ) (i : ι) : ℝ :=
  ∑ m ∈ Finset.range (J + 2), b i m

private def splitNumbers (J : ℕ) (b : ι → ℕ → ℝ) : Sum ι ι → ℝ :=
  Sum.elim (profileSum J b) (profileSum J b)

private theorem split_power_bounds (D J : ℕ) (hD : 1 ≤ D) :
    ∃ K > 0, ∀ (ι V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (a : ι → Point D) (b : ι → ℕ → ℝ) (B : ι → ℝ × Point D → V),
      (∀ i, ConeProfile (b i) (B i)) →
      (∀ i, DifferentiableAt ℝ (cone (a i) (B i)) (a i)) →
      ∀ i : Sum ι ι,
        let x₀ := splitCenters hD a i
        let f := splitPieces a B i
        f x₀ = 0 ∧ (∀ x, 1 ≤ ‖x - x₀‖ → f x = 0) ∧
        ContDiffOn ℝ ∞ f {x₀}ᶜ ∧
        (∀ j ≤ J, ∀ x ≠ x₀, ‖iteratedFDeriv ℝ j f x‖ ≤
          (K * splitNumbers J b i) * ‖x - x₀‖ ^ (2 - (j : ℤ))) := by
  obtain ⟨M, hM, hbd⟩ := trace_and_remainder_bounds D hD
  let K := 16 * ∑ j ∈ Finset.range (J + 1), M j
  have hK j (hj : j ≤ J) : 16 * M j ≤ K :=
    mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun m _ => (hM m).le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))) (by norm_num)
  have hKpos : 0 < K := (mul_pos (by norm_num) (hM 0)).trans_le (hK 0 (Nat.zero_le J))
  refine ⟨K, hKpos, ?_⟩
  intro ι V _ _ _ a b B hb hd i
  cases i with
  | inl i =>
    let A := fderiv ℝ (cone (a i) (B i)) (a i)
    refine ⟨trace_center_zero hD _ _, trace_zero_outside hD _ _,
      (smoothTrace_smooth _ _).contDiffOn, ?_⟩
    intro j hj x hx
    have hi := Cone.profile_nonneg_of_dim hD (hb i)
    change ‖iteratedFDeriv ℝ j (smoothTrace (a i) A) x‖ ≤
      (K * profileSum J b i) * ‖x - traceCenter hD (a i)‖ ^ (2 - (j : ℤ))
    have htrace := (hbd V (a i) (b i) (B i) (hb i) (hd i) j).1
    refine (trace_power_bound hD (a i) A j (mul_nonneg (hM j).le (hi 0)) htrace x).trans ?_
    rw [← mul_assoc]
    have hbi : b i 0 ≤ profileSum J b i :=
      Finset.single_le_sum (fun m _ => hi m) (Finset.mem_range.mpr (by omega))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hK j hj) hbi (hi 0) hKpos.le) (zpow_nonneg (norm_nonneg _) _)
  | inr i =>
    refine ⟨remainder_zero_center _ _, remainder_zero_outside (hb i) _,
      remainder_smooth _ (hb i), ?_⟩
    intro j hj x hx
    have hi := Cone.profile_nonneg_of_dim hD (hb i)
    refine ((hbd V (a i) (b i) (B i) (hb i) (hd i) j).2 x hx).trans ?_
    change M j * (∑ m ∈ Finset.range (j + 2), b i m) * _ ≤ K * profileSum J b i * _
    have hjK : M j ≤ K := (by linarith [hM j] : M j ≤ 16 * M j).trans (hK j hj)
    have hjb : (∑ m ∈ Finset.range (j + 2), b i m) ≤ profileSum J b i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun m _ _ => hi m)
    exact mul_le_mul_of_nonneg_right (mul_le_mul hjK hjb
      (Finset.sum_nonneg fun m _ => hi m) (le_trans (hM j).le hjK)) (zpow_nonneg (norm_nonneg _) _)

private theorem trace_sum {L : ℝ} {a : ι → Point D} {b : ι → ℕ → ℝ}
    {c : ℕ → ℝ} {B : ι → ℝ × Point D → V} {F₀ F : Point D → V}
    (hD : 1 ≤ D) (h : ConeSeries L c a b F₀ B F) (x : Point D) :
    Summable (fun i => smoothTrace (a i) (fderiv ℝ (cone (a i) (B i)) (a i)) x) := by
  obtain ⟨M, hM, hb⟩ := smoothTrace_bounds D 0
  apply ((h.summable 0).mul_left M).of_norm_bounded
  intro i
  simpa only [norm_iteratedFDeriv_zero] using
    (hb V (a i) (fderiv ℝ (cone (a i) (B i)) (a i)) x).trans
      (mul_le_mul_of_nonneg_left (trace_norm hD (h.profile i)) hM.le)

private theorem split_hasSum {L : ℝ} {a : ι → Point D} {b : ι → ℕ → ℝ}
    {c : ℕ → ℝ} {B : ι → ℝ × Point D → V} {F₀ F : Point D → V}
    (hD : 1 ≤ D) (h : ConeSeries L c a b F₀ B F) (x : Point D) :
    HasSum (fun i : Sum Unit (Sum ι ι) => Sum.elim (fun _ => F₀) (splitPieces a B) i x) (F x) := by
  let f := fun i : Sum Unit (Sum ι ι) => Sum.elim (fun _ => F₀) (splitPieces a B) i x
  let H := ∑' i, smoothTrace (a i) (fderiv ℝ (cone (a i) (B i)) (a i)) x
  have h1 : HasSum (fun i => splitPieces a B (.inl i) x) H := (trace_sum hD h x).hasSum
  have h2 : HasSum (fun i => splitPieces a B (.inr i) x) (F x - F₀ x - H) :=
    (h.hasSum x).sub h1
  have h3 := HasSum.sum (f := fun i => splitPieces a B i x) h1 h2
  rw [add_comm H, sub_add_cancel] at h3
  have h0 : HasSum (fun i : Unit => f (.inl i)) (F₀ x) := by simp [f]
  have hh := HasSum.sum (f := f) h0 h3
  rwa [add_comm (F₀ x), sub_add_cancel] at hh

omit [CompleteSpace V] in
private theorem split_continuous {a : ι → Point D} {b : ι → ℕ → ℝ}
    {B : ι → ℝ × Point D → V} (hD : 1 ≤ D) (hb : ∀ i, ConeProfile (b i) (B i))
    (i : Sum ι ι) : Continuous (splitPieces a B i) := by
  cases i with
  | inl i => exact (smoothTrace_smooth _ _).continuous
  | inr i =>
    obtain ⟨C, _, hd⟩ := RegConeDerivatives.proof D 0 hD
    have hc := (LipschitzWith.of_dist_le' (f := cone (a i) (B i)) (K := C * (b i 0 + b i 1)) fun x y => by
      simpa only [dist_eq_norm] using (hd V (a i) (b i) (B i) (hb i)).2.2 x y).continuous
    exact hc.sub (smoothTrace_smooth _ _).continuous

private theorem range_weight {c : ℕ → ℝ} {b : ι → ℕ → ℝ}
    (hs : ∀ j, Summable (b · j)) (hb : ∀ j, ∑' i, b i j ≤ c j) (J : ℕ) :
    Summable (profileSum J b) ∧ (∑' i, profileSum J b i) ≤ ∑ j ∈ Finset.range (J + 2), c j := by
  refine ⟨summable_sum (s := Finset.range (J + 2)) (fun j _ => hs j), ?_⟩
  unfold profileSum
  rw [Summable.tsum_finsetSum (fun j _ => hs j)]
  exact Finset.sum_le_sum fun j _ => hb j

private theorem assembly_weights {b : ι → ℕ → ℝ} {c : ℕ → ℝ} (J : ℕ)
    (hs : ∀ j, Summable (b · j)) (hb : ∀ j, ∑' i, b i j ≤ c j) {K : ℝ} (hK : 0 ≤ K) (A : ℝ) :
    let W : Sum Unit (Sum ι ι) → ℝ :=
      Sum.elim (fun _ => A * ∑ j ∈ Finset.range (J + 2), c j) (fun i => K * splitNumbers J b i)
    Summable W ∧ ∑' i, W i ≤ (A + 2 * K) * ∑ j ∈ Finset.range (J + 2), c j := by
  dsimp only
  let W : Sum Unit (Sum ι ι) → ℝ :=
    Sum.elim (fun _ => A * ∑ j ∈ Finset.range (J + 2), c j) (fun i => K * splitNumbers J b i)
  have hw := range_weight hs hb J
  have hsum := hw.1.mul_left K
  have hsplit := HasSum.sum (f := fun i : Sum ι ι => K * splitNumbers J b i) hsum.hasSum hsum.hasSum
  have hUnit : HasSum (fun i : Unit => W (.inl i)) (A * ∑ j ∈ Finset.range (J + 2), c j) := by simp [W]
  have hW := HasSum.sum (f := W) hUnit hsplit
  change Summable W ∧ _
  refine ⟨hW.summable, ?_⟩
  rw [hW.tsum_eq, tsum_mul_left]
  linarith [mul_le_mul_of_nonneg_left hw.2 hK]

theorem noKink_sobolev (h2 : RegPowerSobolev.Stmt) (h3 : RegSobolevSum.Stmt)
    (D : ℕ) (L : ℝ) (hD : 1 ≤ D) (k : ℕ) (θ p : ℝ) (hp : 1 ≤ p) (hθ : 0 ≤ θ)
    (hθ1 : θ < 1) (hcrit : k + θ < 2 + D / p) :
    ∃ C > 0, ∀ (ι V : Type) [Countable ι] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (c : ℕ → ℝ) (a : ι → Point D) (b : ι → ℕ → ℝ) (F₀ : Point D → V)
      (B : ι → ℝ × Point D → V) (F : Point D → V), ConeSeries L c a b F₀ B F →
      Differentiable ℝ F → SobolevBound k θ p (C * ∑ i ∈ Finset.range (⌈k + θ⌉₊ + 2), c i) F := by
  let J := ⌈(k : ℝ) + θ⌉₊
  obtain ⟨A, hA, hsm⟩ := SpacesSobolev.smooth_sobolev (k := k) (L := L) hD hp hθ hθ1
  obtain ⟨C, hC, hpow⟩ := h2 D 2 k θ p hD (by omega) hp hθ hθ1 hcrit
  obtain ⟨K, hK, hsplit⟩ := split_power_bounds D J hD
  obtain ⟨_, _, hLip⟩ := RegSpaceLipschitz.proof D L hD
  refine ⟨A + 2 * (C * K), by positivity, ?_⟩
  intro ι V _ _ _ _ c a b F₀ B F h hF
  have hc (j) : 0 ≤ c j := (norm_nonneg _).trans (h.bound j 0)
  have hb (i) := Cone.profile_nonneg_of_dim hD (h.profile i)
  let S := ∑ j ∈ Finset.range (J + 2), c j
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => hc j
  have hdi (i) := ((hLip ι V c a b F₀ B F h).2.2.2 i).mp (hF (a i))
  let f : Sum Unit (Sum ι ι) → Point D → V := Sum.elim (fun _ => F₀) (splitPieces a B)
  let W : Sum Unit (Sum ι ι) → ℝ :=
    Sum.elim (fun _ => A * S) (fun i => (C * K) * splitNumbers J b i)
  obtain ⟨hWs, hWle⟩ := assembly_weights J h.summable h.sum_le (mul_nonneg hC.le hK.le) A
  have hW0 (i : Sum Unit (Sum ι ι)) : 0 ≤ W i := by
    rcases i with u | (i | i)
    · exact mul_nonneg hA.le hS
    · exact mul_nonneg (mul_nonneg hC.le hK.le) (Finset.sum_nonneg (s := Finset.range (J + 2)) fun j _ => hb i j)
    · exact mul_nonneg (mul_nonneg hC.le hK.le) (Finset.sum_nonneg (s := Finset.range (J + 2)) fun j _ => hb i j)
  have hpart (i) : SobolevBound k θ p (W i) (f i) := by
    cases i with
    | inl u =>
      apply SpacesSobolev.sobolev_mono (zero_le_one.trans hp) (mul_nonneg hA.le (Finset.sum_nonneg fun j _ => hc j))
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (show J + 1 ≤ J + 2 by omega)) (fun j _ _ => hc j)) hA.le)
      exact hsm V c F₀ h.smooth h.bound h.support
    | inr i =>
      obtain ⟨hz, hs, hsm, hbd⟩ := hsplit ι V a b B h.profile hdi i
      change SobolevBound k θ p ((C * K) * splitNumbers J b i) (splitPieces a B i)
      rw [mul_assoc]
      exact hpow V _ _ _ hz hs hsm hbd
  exact SpacesSobolev.sobolev_mono (zero_le_one.trans hp) (tsum_nonneg hW0) hWle
    (h3 D k θ p _ V W f F hp hθ hθ1 (fun i => ⟨hW0 i, hpart i⟩) hWs (split_hasSum hD h))

private theorem noKink_besov (h1 : RegPowerBesov.Stmt)
    (D : ℕ) (L : ℝ) (hD : 1 ≤ D) (J : ℕ) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (hcrit : 2 + D / p.toReal < J) :
    ∃ C > 0, ∀ (ι V : Type) [Countable ι] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (c : ℕ → ℝ) (a : ι → Point D) (b : ι → ℕ → ℝ) (F₀ : Point D → V)
      (B : ι → ℝ × Point D → V) (F : Point D → V), ConeSeries L c a b F₀ B F →
      Differentiable ℝ F → BesovBound (2 + D / p.toReal) p J (C * ∑ i ∈ Finset.range (J + 2), c i) F := by
  let s : ℝ := 2 + D / p.toReal
  have hs : 0 < s := by positivity
  let A := SpacesBesov.ballFactor D p L + SpacesBesov.ballFactor D p (L + J)
  have hA : 0 ≤ A := add_nonneg (SpacesBesov.ballFactor_nonneg ..) (SpacesBesov.ballFactor_nonneg ..)
  obtain ⟨C, hC, hpow⟩ := h1 D 2 J p hD (by omega) hp hcrit
  obtain ⟨K, hK, hsplit⟩ := split_power_bounds D J hD
  obtain ⟨_, _, hLip⟩ := RegSpaceLipschitz.proof D L hD
  refine ⟨A + 2 * (C * K), by positivity, ?_⟩
  intro ι V _ _ _ _ c a b F₀ B F h hF
  have hc (j) : 0 ≤ c j := (norm_nonneg _).trans (h.bound j 0)
  have hb (i) := Cone.profile_nonneg_of_dim hD (h.profile i)
  let S := ∑ j ∈ Finset.range (J + 2), c j
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => hc j
  have hdi (i) := ((hLip ι V c a b F₀ B F h).2.2.2 i).mp (hF (a i))
  let f : Sum Unit (Sum ι ι) → Point D → V := Sum.elim (fun _ => F₀) (splitPieces a B)
  let W : Sum Unit (Sum ι ι) → ℝ :=
    Sum.elim (fun _ => A * S) (fun i => (C * K) * splitNumbers J b i)
  obtain ⟨hWs, hWle⟩ := assembly_weights J h.summable h.sum_le (mul_nonneg hC.le hK.le) A
  have hW0 (i : Sum Unit (Sum ι ι)) : 0 ≤ W i := by
    rcases i with u | (i | i)
    · exact mul_nonneg hA hS
    · exact mul_nonneg (mul_nonneg hC.le hK.le) (Finset.sum_nonneg (s := Finset.range (J + 2)) fun j _ => hb i j)
    · exact mul_nonneg (mul_nonneg hC.le hK.le) (Finset.sum_nonneg (s := Finset.range (J + 2)) fun j _ => hb i j)
  have hpart (i) : BesovBound s p J (W i) (f i) := by
    cases i with
    | inl u =>
      have hselect (j : ℕ) (hj : j ≤ J) : c j ≤ S :=
        Finset.single_le_sum (fun j _ => hc j) (Finset.mem_range.mpr (by omega))
      exact SpacesBesov.smooth_besov p J L s hs hcrit.le h.smooth hS
        (fun x => (by simpa only [norm_iteratedFDeriv_zero] using h.bound 0 x : ‖F₀ x‖ ≤ c 0).trans
          (hselect 0 (Nat.zero_le J))) (fun x => (h.bound J x).trans (hselect J le_rfl)) h.support
    | inr i =>
      obtain ⟨hz, hs, hsm, hbd⟩ := hsplit ι V a b B h.profile hdi i
      change BesovBound s p J ((C * K) * splitNumbers J b i) (splitPieces a B i)
      rw [mul_assoc]
      exact hpow V _ _ _ hz hs hsm hbd
  have hcont (i) : Continuous (f i) := by
    cases i with
    | inl u => exact h.smooth.continuous
    | inr i => exact split_continuous hD h.profile i
  have hFc := hF.continuous
  refine ⟨hFc.aestronglyMeasurable,
    (SpacesBesov.eLpNorm_hasSum_le hp hcont hFc hWs hW0 (fun i => (hpart i).2.1)
      (split_hasSum hD h)).trans (ENNReal.ofReal_le_ofReal hWle), ?_⟩
  intro v hv
  let q := ‖v‖ ^ s
  have hq : 0 ≤ q := Real.rpow_nonneg (norm_nonneg _) _
  have H := SpacesBesov.eLpNorm_hasSum_le hp
    (fun i => SpacesBesov.continuous_diff (hcont i) v J)
    (SpacesBesov.continuous_diff hFc v J) (hWs.mul_right q)
    (fun i => mul_nonneg (hW0 i) hq) (fun i => (hpart i).2.2 v hv)
    (SpacesBesov.hasSum_diff (split_hasSum hD h) v J)
  rw [tsum_mul_right] at H
  exact H.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hWle hq))

omit [CompleteSpace V] in
private theorem gradient_lipschitz_piece {a : Point D} {R : Point D → V} {N : ℝ} (_hN : 0 ≤ N)
    (hs : ContDiffOn ℝ ∞ R {a}ᶜ) (hd : fderiv ℝ R a = 0)
    (h₁ : ∀ x ≠ a, ‖fderiv ℝ R x‖ ≤ N * ‖x - a‖)
    (h₂ : ∀ x ≠ a, ‖iteratedFDeriv ℝ 2 R x‖ ≤ N) :
    ∀ x y, ‖fderiv ℝ R x - fderiv ℝ R y‖ ≤ N * ‖x - y‖ := by
  intro x y
  by_cases ha : a ∈ segment ℝ y x
  · have hnorm (z : Point D) : ‖fderiv ℝ R z‖ ≤ N * ‖z - a‖ := by
      rcases eq_or_ne z a with rfl | hz
      · simp [hd]
      · exact h₁ z hz
    have h := dist_add_dist_of_mem_segment ha
    rw [dist_comm y a, dist_comm y x] at h
    simp only [dist_eq_norm] at h
    calc
      _ ≤ ‖fderiv ℝ R x‖ + ‖fderiv ℝ R y‖ := norm_sub_le _ _
      _ ≤ N * ‖x - a‖ + N * ‖y - a‖ := add_le_add (hnorm _) (hnorm _)
      _ = _ := by rw [← mul_add, norm_sub_rev x a, ← h, add_comm, norm_sub_rev a y]
  · have hne (z : Point D) (hz : z ∈ segment ℝ y x) : z ≠ a := fun he => ha (he ▸ hz)
    apply Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (s := segment ℝ y x) _ _ (convex_segment y x)
      (left_mem_segment ℝ y x) (right_mem_segment ℝ y x)
    · intro z hz
      have hsm := hs.contDiffAt (isOpen_compl_singleton.mem_nhds (hne z hz))
      exact (hsm.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    · intro z hz
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact h₂ z (hne z hz)

private theorem cone_gradient (D : ℕ) (hD : 1 ≤ D) :
    ∃ K > 0, ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (a : Point D) (b : ℕ → ℝ) (B : ℝ × Point D → V), ConeProfile b B →
      DifferentiableAt ℝ (cone a B) a →
      ∀ x y, ‖fderiv ℝ (cone a B) x - fderiv ℝ (cone a B) y‖ ≤
        K * (b 0 + b 1 + b 2 + b 3) * ‖x - y‖ := by
  obtain ⟨M, hM, hbd⟩ := trace_and_remainder_bounds D hD
  let K := M 1 + M 2
  have hK : 0 < K := add_pos (hM 1) (hM 2)
  refine ⟨2 * K, by positivity, ?_⟩
  intro V _ _ _ a b B hb hd
  let A := fderiv ℝ (cone a B) a
  let R := quadraticRemainder a B
  let T := smoothTrace a A
  let S := b 0 + b 1 + b 2 + b 3
  have hb0 := Cone.profile_nonneg_of_dim hD hb
  have hS : 0 ≤ S := add_nonneg (add_nonneg (add_nonneg (hb0 0) (hb0 1)) (hb0 2)) (hb0 3)
  have hMS₁ : M 1 * (∑ j ∈ Finset.range 3, b j) ≤ K * S := by
    apply mul_le_mul
    · exact le_add_of_nonneg_right (hM 2).le
    · simpa [Finset.sum_range_succ, S] using le_add_of_nonneg_right (a := b 0 + b 1 + b 2) (hb0 3)
    · exact Finset.sum_nonneg fun j _ => hb0 j
    · exact hK.le
  have hMS₂ : M 2 * (∑ j ∈ Finset.range 4, b j) ≤ K * S := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hM 1).le) hS
  have hRsm := remainder_smooth a hb
  have hR0 := remainder_hasFDerivAt_center hd
  have hRLip := gradient_lipschitz_piece (mul_nonneg hK.le hS) hRsm hR0.fderiv
    (fun x hx => by
      have H := (hbd V a b B hb hd 1).2 x hx
      norm_num [norm_iteratedFDeriv_one] at H
      exact H.trans (mul_le_mul_of_nonneg_right hMS₁ (norm_nonneg _)))
    (fun x hx => by
      have H := (hbd V a b B hb hd 2).2 x hx
      norm_num at H
      exact H.trans hMS₂)
  have hTsm := smoothTrace_smooth a A
  have hTLip (x y : Point D) : ‖fderiv ℝ T x - fderiv ℝ T y‖ ≤ K * S * ‖x - y‖ := by
    apply Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ)
      (fun z _ => (hTsm.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z) _
      convex_univ (mem_univ y) (mem_univ x)
    intro z _
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact ((hbd V a b B hb hd 2).1 z).trans (mul_le_mul
      (le_add_of_nonneg_left (hM 1).le) (by dsimp [S]; linarith [hb0 1, hb0 2, hb0 3])
      (hb0 0) hK.le)
  have hRd (x : Point D) : DifferentiableAt ℝ R x := by
    rcases eq_or_ne x a with rfl | hx
    · exact hR0.differentiableAt
    · exact (hRsm.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).differentiableAt (by simp)
  have he (x : Point D) : fderiv ℝ (cone a B) x = fderiv ℝ R x + fderiv ℝ T x := by
    have heq : cone a B = R + T := by funext x; exact (sub_add_cancel _ _).symm
    rw [heq, fderiv_add (hRd x) (hTsm.differentiable (by simp) x)]
  intro x y
  rw [he x, he y, add_sub_add_comm]
  calc
    _ ≤ _ + _ := norm_add_le _ _
    _ ≤ K * S * ‖x - y‖ + K * S * ‖x - y‖ := add_le_add (hRLip x y) (hTLip x y)
    _ = _ := by ring

private theorem noKink_gradient (D : ℕ) (L : ℝ) (hD : 1 ≤ D) :
    ∃ C > 0, ∀ (ι V : Type) [Countable ι] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (c : ℕ → ℝ) (a : ι → Point D) (b : ι → ℕ → ℝ) (F₀ : Point D → V)
      (B : ι → ℝ × Point D → V) (F : Point D → V), ConeSeries L c a b F₀ B F →
      Differentiable ℝ F → ContDiff ℝ 1 F ∧ ∀ x y,
      ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ C * (c 0 + c 1 + c 2 + c 3) * ‖x - y‖ := by
  obtain ⟨K, hK, hgrad⟩ := cone_gradient D hD
  obtain ⟨N, hN, hcone⟩ := RegConeDerivatives.proof D 1 hD
  obtain ⟨_, _, hLip⟩ := RegSpaceLipschitz.proof D L hD
  refine ⟨1 + K, by positivity, ?_⟩
  intro ι V _ _ _ _ c a b F₀ B F h hF
  let f i := cone (a i) (B i)
  let W i := N * (b i 0 + b i 1)
  have hb i := Cone.profile_nonneg_of_dim hD (h.profile i)
  have hc j : 0 ≤ c j := (norm_nonneg _).trans (h.bound j 0)
  have hW i : 0 ≤ W i := mul_nonneg hN.le (add_nonneg (hb i 0) (hb i 1))
  have hsW : Summable W := ((h.summable 0).add (h.summable 1)).mul_left N
  have hdi (i) := ((hLip ι V c a b F₀ B F h).2.2.2 i).mp (hF (a i))
  have hdiff (i) : Differentiable ℝ (f i) := by
    intro x
    rcases eq_or_ne x (a i) with rfl | hx
    · exact hdi i
    · exact ((hcone V (a i) (b i) (B i) (h.profile i)).1.contDiffAt
        (isOpen_compl_singleton.mem_nhds hx)).differentiableAt (by simp)
  have hbW (i x) : ‖fderiv ℝ (f i) x‖ ≤ W i :=
    norm_fderiv_le_of_lip' ℝ (hW i)
      (Eventually.of_forall fun y => (hcone V (a i) (b i) (B i) (h.profile i)).2.2 y x)
  have hsum : (fun x => ∑' i, f i x) = F - F₀ := funext fun x => (h.hasSum x).tsum_eq
  have hder (x) : fderiv ℝ F x = fderiv ℝ F₀ x + ∑' i, fderiv ℝ (f i) x := by
    have hdS := fderiv_tsum_apply hsW hdiff hbW (h.hasSum 0).summable x
    rw [hsum, fderiv_sub (hF x) (h.smooth.differentiable (by simp) x)] at hdS
    rw [← hdS, add_sub_cancel]
  have hbase (x y : Point D) : ‖fderiv ℝ F₀ x - fderiv ℝ F₀ y‖ ≤ c 2 * ‖x - y‖ := by
    apply Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ)
      (fun z _ => (h.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z) _
      convex_univ (mem_univ y) (mem_univ x)
    intro z _
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact h.bound 2 z
  let S := c 0 + c 1 + c 2 + c 3
  have hS2 : c 2 ≤ S := by dsimp [S]; linarith [hc 0, hc 1, hc 3]
  obtain ⟨hsb, hleb⟩ := range_weight h.summable h.sum_le 2
  have hgl (x y : Point D) :
      ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ (1 + K) * S * ‖x - y‖ := by
    rw [hder x, hder y, add_sub_add_comm]
    have hDx := (hsW.of_norm_bounded (fun i => hbW i x)).hasSum
    have hDy := (hsW.of_norm_bounded (fun i => hbW i y)).hasSum
    have hbound (i : ι) : ‖fderiv ℝ (f i) x - fderiv ℝ (f i) y‖ ≤
        K * profileSum 2 b i * ‖x - y‖ := by
      simpa [profileSum, Finset.sum_range_succ] using (hgrad V (a i) (b i) (B i) (h.profile i) (hdi i) x y)
    have hB := (hDx.sub hDy).norm_le_of_bounded ((hsb.mul_left K).mul_right ‖x - y‖).hasSum hbound
    rw [tsum_mul_right, tsum_mul_left] at hB
    calc
      _ ≤ _ + _ := norm_add_le _ _
      _ ≤ c 2 * ‖x - y‖ + K * (∑' i, profileSum 2 b i) * ‖x - y‖ :=
        add_le_add (hbase x y) hB
      _ ≤ S * ‖x - y‖ + K * S * ‖x - y‖ := add_le_add
        (mul_le_mul_of_nonneg_right hS2 (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (by simpa [S, Finset.sum_range_succ] using hleb) hK.le) (norm_nonneg _))
      _ = _ := by ring
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨hF, ?_⟩, hgl⟩
  exact (LipschitzWith.of_dist_le' (f := fderiv ℝ F) fun x y => by simpa only [dist_eq_norm] using hgl x y).continuous

end BoundaryLayers.SpacesNoKink

namespace BoundaryLayers

open SpacesNoKink in
public theorem RegSpaceNoKink.of_inputs (h1 : RegPowerBesov.Stmt) (h2 : RegPowerSobolev.Stmt)
    (h3 : RegSobolevSum.Stmt) : RegSpaceNoKink.Stmt := by
  intro D L hD
  exact ⟨noKink_gradient D L hD, noKink_besov h1 D L hD, noKink_sobolev h2 h3 D L hD⟩

end BoundaryLayers
