/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Principal
import all BoundaryLayers.Proofs.Regularity.Principal.Trace
import all BoundaryLayers.Proofs.Regularity.Principal.Flux
import all BoundaryLayers.Proofs.Regularity.SpacesNoKink.Profile
import all BoundaryLayers.Proofs.Regularity.SpacesNoKink.Tangent
import all BoundaryLayers.Proofs.Regularity.Cone.Derivatives

/-! The cutoff decomposition and derivative bounds. -/

open Set Filter Metric Asymptotics Topology
open scoped ContDiff

namespace BoundaryLayers.Principal

open SpacesNoKink

variable {D : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

noncomputable def traceProfile (B : ℝ × Point D → V) (z : ℝ × Point D) : V :=
  cutoff z.1 • angularTrace B z.2

private theorem trace_profile_bounds (D : ℕ) (hD : 1 ≤ D) :
    ∃ C : ℕ → ℝ, (∀ j, 0 < C j) ∧
      ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
        (b : ℕ → ℝ) (B : ℝ × Point D → V), ConeProfile b B →
        ConeProfile (fun j => C j * ∑ i ∈ Finset.range (j + 1), b i) (traceProfile B) := by
  have hcut (j : ℕ) : ∃ M : ℝ, 0 < M ∧ ∀ r, ‖iteratedFDeriv ℝ j (cutoff : ℝ → ℝ) r‖ ≤ M := by
    obtain ⟨M, hM⟩ := (cutoff.hasCompactSupport.iteratedFDeriv (𝕜 := ℝ) j).exists_bound_of_continuous
      (cutoff.contDiff.continuous_iteratedFDeriv (m := j) (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)))
    exact ⟨1 + |M|, by positivity, fun r => (hM r).trans (by linarith [le_abs_self M])⟩
  choose M hM hcut using hcut
  let C j := 1 + ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * M i
  have hC j : 0 < C j := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ =>
    mul_nonneg (Nat.cast_nonneg _) (hM i).le)
  refine ⟨C, hC, ?_⟩
  intro V _ _ _ b B hB
  let U := polarDomain (Point D)
  have hU : IsOpen U := Cone.isOpen_polarDomain
  have ht : ContDiffOn ℝ ∞ (fun z : ℝ × Point D => angularTrace B z.2) U :=
    (angularTrace_smooth hB).comp contDiffOn_snd (fun _ hz => hz.2)
  have hη : ContDiffOn ℝ ∞ (fun z : ℝ × Point D => cutoff z.1) U :=
    (cutoff.contDiff.comp contDiff_fst).contDiffOn
  refine ⟨hη.smul ht, ?_, ?_⟩
  · intro j z hz
    have hηm (i : ℕ) : ‖iteratedFDerivWithin ℝ i (fun z : ℝ × Point D => cutoff z.1) U z‖ ≤ M i := by
      rw [iteratedFDerivWithin_of_isOpen i hU hz]
      have hm := Cone.norm_comp_linear (x := z) (ContinuousLinearMap.fst ℝ ℝ (Point D))
        isOpen_univ cutoff.contDiff.contDiffOn (mem_univ _) i
      refine hm.trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hcut i z.1))
      exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ ℝ (Point D))
    have htm (i : ℕ) : ‖iteratedFDerivWithin ℝ i (fun z : ℝ × Point D => angularTrace B z.2) U z‖ ≤ b i := by
      rw [iteratedFDerivWithin_of_isOpen i hU hz]
      have hm := Cone.norm_comp_linear (x := z) (ContinuousLinearMap.snd ℝ ℝ (Point D))
        (open_annulus D) (angularTrace_smooth hB) hz.2 i
      refine hm.trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans (angularTrace_bound hB i z.2 hz.2))
      exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ ℝ (Point D))
    let S := ∑ i ∈ Finset.range (j + 1), b i
    have hb := Cone.profile_nonneg_of_dim hD hB
    have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => hb i
    rw [← iteratedFDerivWithin_of_isOpen j hU hz]
    calc
      _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
          ‖iteratedFDerivWithin ℝ i (fun z : ℝ × Point D => cutoff z.1) U z‖ *
          ‖iteratedFDerivWithin ℝ (j - i) (fun z : ℝ × Point D => angularTrace B z.2) U z‖ :=
        norm_iteratedFDerivWithin_smul_le hη ht hU.uniqueDiffOn hz (by simp)
      _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * M i * S := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hηm i) (Nat.cast_nonneg _))
          ((htm (j - i)).trans (Cone.sum_bound hb (Nat.sub_le ..))) (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (hM i).le)
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hS
  · intro z hz hr
    simp [traceProfile, cutoff_zero (by linarith : 1 / 4 ≤ z.1)]

noncomputable def homogeneousPart (a : Point D) (B : ℝ × Point D → V) (x : Point D) : V :=
  smoothConeTangent B (x - a)

noncomputable def restProfile (B : ℝ × Point D → V) : ℝ × Point D → V :=
  B - traceProfile B

omit [CompleteSpace V] in
private theorem trace_cone_eq (a : Point D) (B : ℝ × Point D → V) (x : Point D) :
    cone a (traceProfile B) x = cutoff ‖x - a‖ • homogeneousPart a B x := by
  simp only [cone, traceProfile, homogeneousPart, smoothConeTangent, direction]
  exact smul_comm _ _ _

omit [CompleteSpace V] in
theorem homogeneousPart_smooth (a : Point D) {b : ℕ → ℝ} {B : ℝ × Point D → V}
    (hB : ConeProfile b B) : ContDiffOn ℝ ∞ (homogeneousPart a B) {a}ᶜ :=
  (smoothConeTangent_smooth hB).comp (contDiffOn_id.sub contDiffOn_const) (fun _ h => sub_ne_zero.mpr h)

omit [CompleteSpace V] in
theorem homogeneousPart_scale (a : Point D) (B : ℝ × Point D → V) (s : ℝ) (hs : 0 < s)
    (x : Point D) : homogeneousPart a B (a + s • x) = s • homogeneousPart a B (a + x) := by
  simp only [homogeneousPart, add_sub_cancel_left]
  exact smoothConeTangent_homogeneous B s hs.le x

private theorem rest_zero_deriv (a : Point D) {b : ℕ → ℝ} {B : ℝ × Point D → V}
    (hB : ConeProfile b B) : HasFDerivAt (cone a (restProfile B)) (0 : Point D →L[ℝ] V) a := by
  have hn : Tendsto (fun x : Point D => ‖x‖) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero] using (continuous_norm.continuousAt (x := (0 : Point D))).tendsto
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine (smoothConeTangent_small hB a).congr' ?_ (EventuallyEq.rfl)
  filter_upwards [cutoff_eventually_one.comp_tendsto hn] with x hx
  change cutoff ‖x‖ = 1 at hx
  change cone a B (a + x) - smoothConeTangent B x =
    cone a (restProfile B) (a + x) - cone a (restProfile B) a - (0 : Point D →L[ℝ] V) x
  have he : cone a (restProfile B) (a + x) = cone a B (a + x) - cone a (traceProfile B) (a + x) := by
    simp [cone, restProfile, smul_sub]
  rw [he, trace_cone_eq, homogeneousPart, add_sub_cancel_left, hx, one_smul]
  simp [cone]

theorem rest_bounds (D : ℕ) (hD : 1 ≤ D) :
    ∃ C : ℕ → ℝ, (∀ j, 0 < C j) ∧
      ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
        (a : Point D) (b : ℕ → ℝ) (B : ℝ × Point D → V), ConeProfile b B →
        ∀ j x, x ≠ a →
        ‖iteratedFDeriv ℝ j (cone a (restProfile B)) x‖ ≤
          C j * (∑ i ∈ Finset.range (j + 2), b i) * ‖x - a‖ ^ (2 - (j : ℤ)) := by
  obtain ⟨T, hT, htrace⟩ := trace_profile_bounds D hD
  obtain ⟨M, hM, hbound⟩ := trace_and_remainder_bounds D hD
  let C j := M j * ∑ i ∈ Finset.range (j + 2), (1 + T i)
  have hC j : 0 < C j := by
    dsimp [C]
    exact mul_pos (hM j) ((add_pos one_pos (hT 0)).trans_le
      (Finset.single_le_sum (fun i _ => add_nonneg zero_le_one (hT i).le) (Finset.mem_range.mpr (by omega))))
  refine ⟨C, hC, ?_⟩
  intro V _ _ _ a b B hB j x hx
  let w m := (1 + T m) * ∑ i ∈ Finset.range (m + 1), b i
  have hw : ConeProfile w (restProfile B) := by
    have ht := htrace V b B hB
    refine ⟨hB.1.sub ht.1, ?_, fun z hz hr => by simp [restProfile, hB.2.2 z hz hr, ht.2.2 z hz hr]⟩
    intro m z hz
    have hsm := hB.1.contDiffAt (Cone.isOpen_polarDomain.mem_nhds hz)
    have htm := ht.1.contDiffAt (Cone.isOpen_polarDomain.mem_nhds hz)
    change ‖iteratedFDeriv ℝ m (fun z => B z - traceProfile B z) z‖ ≤ w m
    rw [fun_iteratedFDeriv_sub_apply (hsm.of_le (by simp)) (htm.of_le (by simp))]
    calc
      _ ≤ _ + _ := norm_sub_le _ _
      _ ≤ (∑ i ∈ Finset.range (m + 1), b i) + T m * ∑ i ∈ Finset.range (m + 1), b i :=
        add_le_add ((hB.2.1 m z hz).trans (Cone.sum_bound (Cone.profile_nonneg_of_dim hD hB) le_rfl))
          (ht.2.1 m z hz)
      _ = _ := by dsimp [w]; ring
  have hd := rest_zero_deriv a hB
  have he : quadraticRemainder a (restProfile B) = cone a (restProfile B) := by
    funext y
    simp [quadraticRemainder, hd.fderiv, smoothTrace]
  have hh := (hbound V a w (restProfile B) hw hd.differentiableAt j).2 x hx
  rw [he] at hh
  have hsum : (∑ m ∈ Finset.range (j + 2), w m) ≤
      (∑ m ∈ Finset.range (j + 2), (1 + T m)) * ∑ m ∈ Finset.range (j + 2), b m := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by have := Finset.mem_range.mp hi; omega))
      (fun k _ _ => Cone.profile_nonneg_of_dim hD hB k)) (add_nonneg zero_le_one (hT i).le)
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (zpow_nonneg (norm_nonneg (x - a)) _))
  simpa only [C, mul_assoc] using mul_le_mul_of_nonneg_left hsum (hM j).le

omit [CompleteSpace V] in
private theorem trace_cone_near (a : Point D) (B : ℝ × Point D → V) {x : Point D}
    (hx : ‖x - a‖ < 1 / 8) : cone a (traceProfile B) =ᶠ[𝓝 x] homogeneousPart a B := by
  have ho : IsOpen {y : Point D | ‖y - a‖ < (1 / 8 : ℝ)} :=
    isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
  filter_upwards [ho.mem_nhds hx] with y hy
  have hy' : ‖y - a‖ < (1 / 8 : ℝ) := hy
  have he : cutoff ‖y - a‖ = 1 := by
    apply cutoff.one_of_mem_closedBall
    simpa [cutoff, mem_closedBall, dist_zero_right, Real.norm_of_nonneg (norm_nonneg (y - a))] using hy'.le
  rw [trace_cone_eq, he, one_smul]

theorem tangent_bounds (D : ℕ) (hD : 1 ≤ D) :
    ∃ C : ℕ → ℝ, (∀ j, 0 < C j) ∧
      ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
        (a : Point D) (b : ℕ → ℝ) (B : ℝ × Point D → V), ConeProfile b B →
        ∀ j x, x ≠ a →
        ‖iteratedFDeriv ℝ j (homogeneousPart a B) x‖ ≤
          C j * (∑ i ∈ Finset.range (j + 1), b i) * ‖x - a‖ ^ (1 - (j : ℤ)) := by
  obtain ⟨T, hT, ht⟩ := trace_profile_bounds D hD
  choose K hK hder using fun j => Cone.derivative_bound D j
  let C j := K j * ∑ i ∈ Finset.range (j + 1), T i
  have hC j : 0 < C j := mul_pos (hK j) ((hT 0).trans_le
    (Finset.single_le_sum (fun i _ => (hT i).le) (Finset.mem_range.mpr (Nat.succ_pos j))))
  refine ⟨C, hC, ?_⟩
  intro V _ _ _ a b B hb j x hx
  let H := homogeneousPart a B
  let S := ∑ i ∈ Finset.range (j + 1), b i
  have hb₀ := Cone.profile_nonneg_of_dim hD hb
  have hd (y : Point D) (hy : y ≠ a) :
      ‖iteratedFDeriv ℝ j (cone a (traceProfile B)) y‖ ≤ C j * S * ‖y - a‖ ^ (1 - (j : ℤ)) := by
    apply (hder j V a _ _ (ht V b B hb) y hy).trans
    apply mul_le_mul_of_nonneg_right _ (zpow_nonneg (norm_nonneg _) _)
    dsimp only [C]
    rw [mul_assoc, Finset.sum_mul]
    apply mul_le_mul_of_nonneg_left _ (hK j).le
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
      (fun k _ _ => hb₀ k)) (hT i).le
  have hun (u : Point D) (hu : ‖u‖ = 1) : ‖iteratedFDeriv ℝ j H (a + u)‖ ≤ C j * S := by
    let r : ℝ := 1 / 16
    have hr : 0 < r := by norm_num [r]
    let y := a + r • u
    have hy : ‖y - a‖ = r := by
      simp [y, norm_smul, Real.norm_of_nonneg hr.le, hu]
    have hya : y ≠ a := sub_ne_zero.mp (norm_pos_iff.mp (hy.symm ▸ hr))
    have hdir : a + ‖y - a‖⁻¹ • (y - a) = a + u := by
      rw [hy]
      simp [y, smul_smul, inv_mul_cancel₀ hr.ne']
    have hnear := trace_cone_near a B (x := y) (by rw [hy]; norm_num [r])
    have hh := homogeneous_derivative (homogeneousPart_scale a B) (homogeneousPart_smooth a hb) j hya
    have hl := hd y hya
    rw [(hnear.iteratedFDeriv ℝ j).eq_of_nhds, hh, hdir, norm_smul, hy,
      Real.norm_of_nonneg (zpow_nonneg hr.le _)] at hl
    exact le_of_mul_le_mul_right (by simpa only [mul_comm] using hl) (zpow_pos hr _)
  have hhom := homogeneous_derivative (homogeneousPart_scale a B) (homogeneousPart_smooth a hb) j hx
  rw [hhom, norm_smul, Real.norm_of_nonneg (zpow_nonneg (norm_nonneg _) _), mul_comm]
  exact mul_le_mul_of_nonneg_right
    (hun _ (direction_unit (sub_ne_zero.mpr hx))) (zpow_nonneg (norm_nonneg _) _)

theorem difference_bounds (D : ℕ) (hD : 1 ≤ D) :
    ∃ C : ℕ → ℝ, (∀ j, 0 < C j) ∧
      ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
        (a : Point D) (b : ℕ → ℝ) (B : ℝ × Point D → V), ConeProfile b B →
        ∀ j x, x ≠ a →
        ‖iteratedFDeriv ℝ j (cone a B) x - iteratedFDeriv ℝ j (homogeneousPart a B) x‖ ≤
          C j * (∑ i ∈ Finset.range (j + 2), b i) * ‖x - a‖ ^ (2 - (j : ℤ)) := by
  obtain ⟨R, hR, hrest⟩ := rest_bounds D hD
  obtain ⟨T, hT, ht⟩ := tangent_bounds D hD
  choose K hK hk using fun j => Cone.derivative_bound D j
  let C j := R j + 8 * (K j + T j)
  have hC j : 0 < C j := add_pos_of_pos_of_nonneg (hR j) (mul_nonneg (by norm_num) (add_nonneg (hK j).le (hT j).le))
  refine ⟨C, hC, ?_⟩
  intro V _ _ _ a b B hb j x hx
  let S := ∑ i ∈ Finset.range (j + 2), b i
  have hb₀ := Cone.profile_nonneg_of_dim hD hb
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => hb₀ i
  let r := ‖x - a‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  by_cases hnear : r < 1 / 8
  · have he : (fun y => cone a B y - homogeneousPart a B y) =ᶠ[𝓝 x]
        cone a (restProfile B) := by
      filter_upwards [trace_cone_near a B hnear] with y hy
      rw [← hy]
      simp [cone, restProfile, smul_sub]
    have ht' := (homogeneousPart_smooth a hb).contDiffAt (isOpen_compl_singleton.mem_nhds hx)
    have hf' := (Cone.cone_smooth a hb).contDiffAt (isOpen_compl_singleton.mem_nhds hx)
    have he' := (he.iteratedFDeriv ℝ j).eq_of_nhds
    rw [fun_iteratedFDeriv_sub_apply (hf'.of_le (by simp)) (ht'.of_le (by simp))] at he'
    rw [he']
    exact (hrest V a b B hb j x hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg (by
          norm_num) (add_nonneg (hK j).le (hT j).le))) hS)
      (zpow_nonneg hr.le _))
  · have hs : (∑ i ∈ Finset.range (j + 1), b i) ≤ S :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun i _ _ => hb₀ i)
    have hs₁ : 0 ≤ ∑ i ∈ Finset.range (j + 1), b i := Finset.sum_nonneg fun i _ => hb₀ i
    have hF := hk j V a b B hb x hx
    have hT' := ht V a b B hb j x hx
    have hr₈ : 1 ≤ 8 * r := by linarith [le_of_not_gt hnear]
    have hpow : r ^ (1 - (j : ℤ)) ≤ 8 * r ^ (2 - (j : ℤ)) := by
      have he : (2 : ℤ) - j = 1 + (1 - j) := by ring
      rw [he, zpow_add₀ hr.ne', zpow_one, ← mul_assoc]
      exact le_mul_of_one_le_left (zpow_nonneg hr.le _) hr₈
    calc
      _ ≤ _ + _ := norm_sub_le _ _
      _ ≤ K j * (∑ i ∈ Finset.range (j + 1), b i) * r ^ (1 - (j : ℤ)) +
          T j * (∑ i ∈ Finset.range (j + 1), b i) * r ^ (1 - (j : ℤ)) := add_le_add hF hT'
      _ = (K j + T j) * (∑ i ∈ Finset.range (j + 1), b i) * r ^ (1 - (j : ℤ)) := by ring
      _ ≤ (K j + T j) * S * (8 * r ^ (2 - (j : ℤ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs (add_nonneg (hK j).le (hT j).le)) hpow
          (zpow_nonneg hr.le _) (mul_nonneg (add_nonneg (hK j).le (hT j).le) hS)
      _ = (8 * (K j + T j)) * S * r ^ (2 - (j : ℤ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (hR j).le) hS) (zpow_nonneg hr.le _)

end BoundaryLayers.Principal
