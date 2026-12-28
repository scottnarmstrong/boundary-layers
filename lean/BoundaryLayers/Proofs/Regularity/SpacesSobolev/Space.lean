/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SpacesSobolev.Sum
public import BoundaryLayers.Proofs.Regularity.SpacesSobolev.Power
public import BoundaryLayers.Proofs.Regularity.Cone.Derivatives
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue

/-! A smooth function plus a summable series of cones belongs to `W^{k + θ, p}` for `k + θ < 1 + D / p`. -/

public section

open MeasureTheory Set Filter Module
open scoped ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

namespace SpacesSobolev

private theorem sobolev_mono {D k : ℕ} {θ p N N' : ℝ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Point D → V} (hp : 0 ≤ p) (hN : 0 ≤ N) (h : N ≤ N') (hF : SobolevBound k θ p N F) :
    SobolevBound k θ p N' F := by
  obtain ⟨G, hG, hgag⟩ := hF
  exact ⟨G, fun j hj => ⟨(hG j hj).1, (hG j hj).2.trans (ENNReal.ofReal_le_ofReal h)⟩,
    fun hθ => (hgag hθ).trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hN h hp))⟩

/-- The smooth part: derivatives bounded by `c j`, and supported in the ball of radius `L`. -/
private theorem smooth_sobolev {D k : ℕ} {L θ p : ℝ} (hD : 1 ≤ D) (hp : 1 ≤ p) (hθ : 0 ≤ θ) (hθ1 : θ < 1) :
    ∃ C > 0, ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (c : ℕ → ℝ)
      (F : Point D → V), ContDiff ℝ ∞ F → (∀ j x, ‖iteratedFDeriv ℝ j F x‖ ≤ c j) → (∀ x, L ≤ ‖x‖ → F x = 0) →
      SobolevBound k θ p (C * ∑ i ∈ Finset.range (⌈k + θ⌉₊ + 1), c i) F := by
  have hp0 : 0 < p := by linarith
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  set R : ℝ := max L 0 + 2 with hR
  set w : Point D → ℝ := radial D R 0 with hwdef
  have hw : MemLp w (ENNReal.ofReal p) volume := by
    refine radial_memLp hD R hp0 ?_
    rw [zero_mul, add_zero]
    exact_mod_cast hD
  set W : ℝ := (eLpNorm w (ENNReal.ofReal p) volume).toReal with hW
  have hW0 : 0 ≤ W := ENNReal.toReal_nonneg
  have hwn : eLpNorm w (ENNReal.ofReal p) volume = ENNReal.ofReal W := (ENNReal.ofReal_toReal hw.eLpNorm_ne_top).symm
  have hw0 : ∀ x, 0 ≤ w x := fun x => radial_nonneg _ _ _ _
  have hw1 : ∀ x : Point D, ‖x‖ < R → w x = 1 := fun x hx => by
    rw [hwdef, radial_of_lt _ hx, Real.rpow_zero]
  have hgag : ∃ A ≥ 0, 0 < θ → ∀ (V : Type) [NormedAddCommGroup V] (G : Point D → V) (M : ℝ), 0 ≤ M →
      (∀ h, eLpNorm (fun x => G (x + h) - G x) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (M * min (‖h‖ ^ (1 : ℝ)) 1)) →
      ∫⁻ h : Point D, ENNReal.ofReal (‖h‖ ^ (-(D + θ * p))) *
        eLpNorm (fun x => G (x + h) - G x) (ENNReal.ofReal p) volume ^ p ≤ ENNReal.ofReal ((A * M) ^ p) := by
    by_cases h : 0 < θ
    · obtain ⟨A, hA, H⟩ := gagliardo hD h hθ1 hp
      exact ⟨A, hA.le, fun _ => H⟩
    · exact ⟨0, le_rfl, fun h' => absurd h' h⟩
  obtain ⟨A, hA0, hA⟩ := hgag
  have hAW : 0 ≤ A * (4 * W) := mul_nonneg hA0 (by linarith)
  refine ⟨W + A * (4 * W) + 1, by linarith, ?_⟩
  intro V _ _ _ c F hF hc hsupp
  set n := ⌈(k : ℝ) + θ⌉₊ with hn
  set S : ℝ := ∑ i ∈ Finset.range (n + 1), c i with hS
  have hc0 : ∀ j, 0 ≤ c j := fun j => (norm_nonneg _).trans (hc j 0)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => hc0 j
  have hcS : ∀ j ≤ n, c j ≤ S := fun j hj =>
    Finset.single_le_sum (fun i _ => hc0 i) (Finset.mem_range.2 (by omega))
  have hkn : k ≤ n := by
    have h1 : (k : ℝ) ≤ n := le_trans (by linarith) (Nat.le_ceil _)
    exact_mod_cast h1
  have hzero : ∀ (m : ℕ) (x : Point D), R ≤ ‖x‖ → iteratedFDeriv ℝ m F x = 0 := by
    intro m x hx
    have hopen : IsOpen {y : Point D | L < ‖y‖} := isOpen_lt continuous_const continuous_norm
    have : F =ᶠ[𝓝 x] fun _ => 0 := by
      have hxL : L < ‖x‖ := by
        have := le_max_left L 0
        linarith
      filter_upwards [hopen.mem_nhds hxL] with y hy using hsupp y (le_of_lt hy)
    rw [(this.iteratedFDeriv ℝ m).eq_of_nhds]
    simp
  have hmc : ∀ m : ℕ, Continuous (iteratedFDeriv ℝ m F) := fun m =>
    hF.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  have hrm : ∀ m : ℕ, AEStronglyMeasurable (revDeriv F m) volume := fun m =>
    ((ContinuousMultilinearMap.domDomCongrₗᵢ ℝ (Point D) V Fin.revPerm).continuous.comp
      (hmc m)).aestronglyMeasurable
  have hnorm : ∀ j, eLpNorm (revDeriv F j) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (c j * W) := by
    intro j
    have h1 : eLpNorm (revDeriv F j) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (c j) * eLpNorm w (ENNReal.ofReal p) volume := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hrm j) (Eventually.of_forall fun x => ?_) _
      rw [norm_revDeriv, Real.norm_of_nonneg (hw0 x)]
      rcases lt_or_ge ‖x‖ R with hx | hx
      · rw [hw1 x hx, mul_one]
        exact hc j x
      · rw [hzero j x hx, norm_zero]
        exact mul_nonneg (hc0 j) (hw0 x)
    rwa [hwn, ← ENNReal.ofReal_mul (hc0 j)] at h1
  have hloc : ∀ j ≤ k, LocallyIntegrable (revDeriv F j) volume := fun j _ =>
    MemLp.locallyIntegrable ((hnorm j).trans_lt ENNReal.ofReal_lt_top) hp1
  have hweak : ∀ j ≤ k, WeakDeriv j F (revDeriv F j) := by
    refine weak_of_parts F k hloc hF.continuous.locallyIntegrable fun j _ v u φ hφ hφc => ?_
    set g : Point D → V := fun x => iteratedFDeriv ℝ j F x v with hg
    have hgc : Continuous g :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Point D) V v).continuous.comp (hmc j)
    have hgd : Differentiable ℝ g := fun x =>
      ((hF.contDiffAt (x := x)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast ENat.natCast_lt_top j)).continuousMultilinear_apply_const v
    have hdg : ∀ x, fderiv ℝ g x u = iteratedFDeriv ℝ (j + 1) F x (Fin.cons u v) := fun x =>
      fderiv_iterated_apply hF.contDiffAt j v u
    have hdgc : Continuous (fun x => fderiv ℝ g x u) := by
      simp only [hdg]
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (j + 1) => Point D) V
        (Fin.cons u v)).continuous.comp (hmc (j + 1))
    have hφd : Continuous (fun x => fderiv ℝ φ x u) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have h1 : Integrable (fun x => fderiv ℝ φ x u • g x) volume :=
      (hφd.smul hgc).integrable_of_hasCompactSupport (hφc.fderiv_apply ℝ u).smul_right
    have h2 : Integrable (fun x => φ x • fderiv ℝ g x u) volume :=
      (hφ.continuous.smul hdgc).integrable_of_hasCompactSupport hφc.smul_right
    have h3 : Integrable (fun x => φ x • g x) volume :=
      (hφ.continuous.smul hgc).integrable_of_hasCompactSupport hφc.smul_right
    have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (𝕜 := ℝ) (μ := volume)
      (f := φ) (g := g) (v := u) h1 h2 h3 (fun x _ => hφ.differentiable (by simp) x) (fun x _ => hgd x)
    simp only [hdg] at h
    rw [h, neg_neg]
  refine ⟨revDeriv F, fun j hj => ⟨hweak j hj, (hnorm j).trans (ENNReal.ofReal_le_ofReal ?_)⟩, fun hθ0 => ?_⟩
  · calc c j * W ≤ S * W := mul_le_mul_of_nonneg_right (hcS j (hj.trans hkn)) hW0
      _ = W * S := mul_comm _ _
      _ ≤ (W + A * (4 * W) + 1) * S := mul_le_mul_of_nonneg_right (by linarith) hS0
  have hk1 : k + 1 ≤ n := by
    have h1 : (k : ℝ) < n := lt_of_lt_of_le (by linarith) (Nat.le_ceil _)
    have h2 : k < n := by exact_mod_cast h1
    omega
  set M : ℝ := 2 * W * (c (k + 1) + c k) with hM
  have hM0 : 0 ≤ M := mul_nonneg (by linarith) (add_nonneg (hc0 _) (hc0 _))
  have htr : ∀ h : Point D, eLpNorm (fun x => w (x + h)) (ENNReal.ofReal p) volume = ENNReal.ofReal W := fun h => by
    rw [← hwn]
    exact eLpNorm_comp_measurePreserving hw.aestronglyMeasurable (measurePreserving_add_right volume h)
  have hdiff : ∀ h, eLpNorm (fun x => revDeriv F k (x + h) - revDeriv F k x) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (M * min (‖h‖ ^ (1 : ℝ)) 1) := by
    intro h
    rw [Real.rpow_one]
    have hsh : AEStronglyMeasurable (fun x => revDeriv F k (x + h)) volume :=
      (hrm k).comp_measurePreserving (measurePreserving_add_right volume h)
    rcases le_or_gt ‖h‖ 1 with hh | hh
    · rw [min_eq_left hh]
      set d : ℝ := c (k + 1) * ‖h‖ with hd
      have hd0 : 0 ≤ d := mul_nonneg (hc0 _) (norm_nonneg _)
      have h2 : eLpNorm (fun x => revDeriv F k (x + h) - revDeriv F k x) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal d * eLpNorm (fun x => w x + w (x + h)) (ENNReal.ofReal p) volume := by
        refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hsh.sub (hrm k)) (Eventually.of_forall fun x => ?_) _
        rw [Pi.sub_apply, norm_revDeriv_sub, Real.norm_of_nonneg (add_nonneg (hw0 _) (hw0 _))]
        by_cases hx : ‖x‖ < R ∨ ‖x + h‖ < R
        · have h1 : 1 ≤ w x + w (x + h) := by
            rcases hx with hx | hx
            · rw [hw1 x hx]
              exact le_add_of_nonneg_right (hw0 _)
            · rw [hw1 _ hx]
              exact le_add_of_nonneg_left (hw0 _)
          have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := iteratedFDeriv ℝ k F)
            (s := univ) (C := c (k + 1)) (x := x) (y := x + h)
            (fun z _ => (hF.contDiffAt (x := z)).differentiableAt_iteratedFDeriv
              (by exact_mod_cast ENat.natCast_lt_top k))
            (fun z _ => by
              rw [norm_fderiv_iteratedFDeriv]
              exact hc _ _) convex_univ (mem_univ _) (mem_univ _)
          rw [add_sub_cancel_left, ← hd] at hmv
          exact hmv.trans (le_mul_of_one_le_right hd0 h1)
        · push Not at hx
          rw [hzero k x hx.1, hzero k _ hx.2, sub_zero, norm_zero]
          exact mul_nonneg hd0 (add_nonneg (hw0 _) (hw0 _))
      have h3 := h2.trans (mul_le_mul_right (eLpNorm_add_le hp1) _)
      rw [htr, hwn, ← ENNReal.ofReal_add hW0 hW0, ← ENNReal.ofReal_mul hd0] at h3
      refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
      have h4 : 0 ≤ 2 * W * c k * ‖h‖ :=
        mul_nonneg (mul_nonneg (by linarith) (hc0 _)) (norm_nonneg _)
      calc d * (W + W) ≤ d * (W + W) + 2 * W * c k * ‖h‖ := le_add_of_nonneg_right h4
        _ = M * ‖h‖ := by rw [hd, hM]; ring
    · rw [min_eq_right hh.le, mul_one]
      have h2 := eLpNorm_sub_le (f := fun x => revDeriv F k (x + h)) (g := revDeriv F k) (μ := volume) hp1
      have h3 : eLpNorm (fun x => revDeriv F k (x + h)) (ENNReal.ofReal p) volume =
          eLpNorm (revDeriv F k) (ENNReal.ofReal p) volume :=
        eLpNorm_comp_measurePreserving (hrm k) (measurePreserving_add_right volume h)
      rw [h3] at h2
      refine h2.trans ((add_le_add (hnorm k) (hnorm k)).trans ?_)
      have h4 : 0 ≤ c k * W := mul_nonneg (hc0 _) hW0
      rw [← ENNReal.ofReal_add h4 h4]
      refine ENNReal.ofReal_le_ofReal ?_
      have h5 : 0 ≤ 2 * W * c (k + 1) := mul_nonneg (by linarith) (hc0 _)
      calc c k * W + c k * W ≤ c k * W + c k * W + 2 * W * c (k + 1) := le_add_of_nonneg_right h5
        _ = M := by rw [hM]; ring
  have hmain := hA hθ0 _ (revDeriv F k) M hM0 hdiff
  refine hmain.trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (mul_nonneg hA0 hM0) ?_ hp0.le))
  have hMS : M ≤ 4 * W * S := by
    have h1 : c (k + 1) + c k ≤ S + S := add_le_add (hcS _ hk1) (hcS _ hkn)
    calc M ≤ 2 * W * (S + S) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = 4 * W * S := by ring
  calc A * M ≤ A * (4 * W * S) := mul_le_mul_of_nonneg_left hMS hA0
    _ = (A * (4 * W)) * S := by ring
    _ ≤ (W + A * (4 * W) + 1) * S := mul_le_mul_of_nonneg_right (by linarith) hS0

end SpacesSobolev

open SpacesSobolev in
theorem RegSpaceSobolev.proof : RegSpaceSobolev.Stmt := by
  intro D k L θ p hD hp hθ hθ1 hcrit
  have hp0 : 0 < p := by linarith
  obtain ⟨C₀, hC₀, H₀⟩ := smooth_sobolev (k := k) (L := L) hD hp hθ hθ1
  obtain ⟨C₁, hC₁, H₁⟩ := RegPowerSobolev.proof D 1 k θ p hD le_rfl hp hθ hθ1 (by simpa using hcrit)
  choose Cd hCd Hd using fun j => RegConeDerivatives.proof D j hD
  set n := ⌈(k : ℝ) + θ⌉₊ with hn
  set A : ℝ := ∑ j ∈ Finset.range (n + 1), Cd j with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun j _ => (hCd j).le
  have hCA : 0 ≤ C₁ * A := mul_nonneg hC₁.le hA0
  refine ⟨C₀ + C₁ * A, by linarith, ?_⟩
  intro ι V _ _ _ _ c a b F₀ B F h
  set S : ℝ := ∑ i ∈ Finset.range (n + 1), c i with hS
  set T : ι → ℝ := fun i => ∑ m ∈ Finset.range (n + 1), b i m with hT
  set e : Point D := EuclideanSpace.single ⟨0, hD⟩ 1 with he
  have he1 : ‖e‖ = 1 := by simp [he]
  have hpolar : ∀ (r : ℝ) (y : Point D), 0 < r → ‖y‖ = 1 → (r, y) ∈ polarDomain (Point D) :=
    fun r y hr hy => ⟨hr, by rw [hy]; norm_num, by rw [hy]; norm_num⟩
  have hb0 : ∀ i m, 0 ≤ b i m := fun i m =>
    (norm_nonneg _).trans ((h.profile i).2.1 m _ (hpolar 1 e one_pos he1))
  have hT0 : ∀ i, 0 ≤ T i := fun i => Finset.sum_nonneg fun m _ => hb0 i m
  have hc0 : ∀ j, 0 ≤ c j := fun j => (norm_nonneg _).trans (h.bound j 0)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => hc0 j
  have hTs : Summable T := summable_sum fun m _ => h.summable m
  have hTS : ∑' i, T i ≤ S := by
    rw [hT, Summable.tsum_finsetSum fun m _ => h.summable m]
    exact Finset.sum_le_sum fun m _ => h.sum_le m
  -- one cone
  have hcone : ∀ i, SobolevBound k θ p (C₁ * (A * T i)) (cone (a i) (B i)) := by
    intro i
    refine H₁ V (A * T i) (a i) _ (by simp [cone]) (fun x hx => ?_) (Hd 0 V (a i) (b i) (B i) (h.profile i)).1
      fun j hj x hx => ?_
    · have h0 : 0 < ‖x - a i‖ := one_pos.trans_le hx
      have hmem := hpolar ‖x - a i‖ (‖x - a i‖⁻¹ • (x - a i)) h0
        (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne'])
      rw [cone, (h.profile i).2.2 _ hmem hx, smul_zero]
    · refine ((Hd j V (a i) (b i) (B i) (h.profile i)).2.1 x hx).trans ?_
      rw [Nat.cast_one]
      have h1 : Cd j ≤ A :=
        Finset.single_le_sum (fun j _ => (hCd j).le) (Finset.mem_range.2 (by omega))
      have h2 : ∑ m ∈ Finset.range (j + 1), b i m ≤ T i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun m _ _ => hb0 i m
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul h1 h2 (Finset.sum_nonneg fun m _ => hb0 i m) hA0) (zpow_nonneg (norm_nonneg _) _)
  -- the smooth part and the cones as one series
  set N : Option ι → ℝ := fun o => o.elim (C₀ * S) (fun i => C₁ * (A * T i)) with hN
  set G : Option ι → Point D → V := fun o => o.elim F₀ (fun i => cone (a i) (B i)) with hG
  have hsum : ∀ {E : Type} [NormedAddCommGroup E] (f : Option ι → E) (s : E),
      HasSum (fun i => f (some i)) s → HasSum f (s + f none) := by
    intro E _ f s hf
    refine (Equiv.optionEquivSumPUnit.{0} ι).symm.hasSum_iff.1 (HasSum.sum ?_ ?_)
    · exact hf
    · exact hasSum_unique _
  have hNs : HasSum N (C₁ * (A * ∑' i, T i) + C₀ * S) :=
    hsum N _ ((hTs.hasSum.mul_left A).mul_left C₁)
  have hbound : SobolevBound k θ p (∑' o, N o) F := by
    refine RegSobolevSum.proof D k θ p (Option ι) V N G F hp hθ hθ1 (fun o => ?_) hNs.summable fun x => ?_
    · cases o with
      | none =>
        exact ⟨mul_nonneg hC₀.le hS0, H₀ V c F₀ h.smooth h.bound h.support⟩
      | some i => exact ⟨mul_nonneg hC₁.le (mul_nonneg hA0 (hT0 i)), hcone i⟩
    · have h1 := hsum (fun o => G o x) _ (h.hasSum x)
      have h2 : F x - F₀ x + G none x = F x := sub_add_cancel _ _
      rwa [h2] at h1
  refine sobolev_mono hp0.le (tsum_nonneg fun o => ?_) ?_ hbound
  · cases o with
    | none => exact mul_nonneg hC₀.le hS0
    | some i => exact mul_nonneg hC₁.le (mul_nonneg hA0 (hT0 i))
  · rw [hNs.tsum_eq]
    have h1 : C₁ * (A * ∑' i, T i) ≤ C₁ * (A * S) := by gcongr
    calc C₁ * (A * ∑' i, T i) + C₀ * S ≤ C₁ * (A * S) + C₀ * S := add_le_add h1 le_rfl
      _ = (C₀ + C₁ * A) * S := by ring

end BoundaryLayers
