/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Order.Interfaces
import all BoundaryLayers.Proofs.Regularity.Series.Main
import all BoundaryLayers.Proofs.Regularity.Series.Remainder
import all BoundaryLayers.Proofs.Regularity.Series.LevelBounds
import all BoundaryLayers.Proofs.Regularity.Series.Pullback
import all BoundaryLayers.Proofs.Regularity.Series.Slope
import all BoundaryLayers.Proofs.Regularity.Interpolation.Separation

/-! The estimates for one dyadic level. -/

open Set Metric Filter
open scoped ContDiff Topology

namespace BoundaryLayers.Order

open BoundaryLayers.Series

theorem level_rapid_orders (D b : ℕ) (p : ℕ → ℕ) (q : ℕ → ℕ → ℕ) :
    ∃ (mp mo : ℕ → ℕ → ℕ) (C : ℕ → ℝ), (∀ i, 0 ≤ C i) ∧
    ∀ A : ℕ → ℝ,
    let E := fun j N => (2 : ℝ) ^ j * max 1 (A (mo j N))
    let F := fun j N => ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
      C i * max 1 (A (mp (j - i + 1) (N + (2 * b + 10) * j)))

      ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1))
      {K : ℝ} {f g : Point (D + 1) → V}, 2 ≤ K → IsFrame e →
      PoleBound K b p q e f → PoleBound (K / 2) b p q e g → (g = 0 ∨ 4 ≤ K) →
      (∀ N x, ‖x‖ = 1 → ‖f x - g x‖ ≤ A N * (K ^ N)⁻¹) →
      let G := f - g
      let U := away D K (2 * (K ^ (2 * b + 14))⁻¹)
      (ContDiffOn ℝ ∞ G U ∧
        ∀ j N x, x ∈ U → ‖iteratedFDeriv ℝ j G x‖ ≤ E j N * (K ^ N)⁻¹) ∧
      ∀ k, PrimitiveVector k → ∀ N, ConeProfile
        (fun j => F j N * (K ^ N)⁻¹) (levelProfile b K e G k) := by
  obtain ⟨p', hp'⟩ := level_polar D b p q
  let a := 2 * b + 14
  choose mp hmp using fun j N => interpolate_polar D p' a j N
  choose mo hmo using fun j N => interpolate_ordinary_unit D (fun i => q a i + q (2 * a) i + 1) a j N
  obtain ⟨C, hC, hcutt⟩ := cutoff_profile D
  refine ⟨mp, mo, C, hC, ?_⟩
  intro A E F V _ _ _ e K f g hK he hf hg hbase hs G U
  have hmax (m : ℕ) : 0 ≤ max 1 (A m) := zero_le_one.trans (le_max_left _ _)
  have hp : 0 < K := by linarith
  have hε := epsilon_pos (b := b) hK
  have hsmall := epsilon_small (b := b) hK
  have htiny := tiny_le_epsilon (b := b) hK
  have hη : 0 < (K ^ a)⁻¹ := by positivity
  have hhom : ∀ x, x ≠ 0 → G x = G (‖x‖⁻¹ • x) := by
    intro x hx
    simp only [G, Pi.sub_apply]
    rw [← hf.homogeneous x hx, ← hg.homogeneous x hx]
  have hsU (N : ℕ) (x : Point (D + 1)) (hx : x ∈ shell (D + 1)) :
      ‖G x‖ ≤ A N * (K ^ N)⁻¹ := by
    have hpx : 0 < ‖x‖ := by have := hx.1; linarith
    rw [hhom x (norm_pos_iff.mp hpx)]
    apply hs
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpx.ne']
  have hord := level_ordinary a hK hf hg hbase
  have hsub : U ⊆ away D K (K ^ a)⁻¹ := by
    intro x hx
    exact ⟨hx.1, fun k hk hl => (by linarith : (K ^ a)⁻¹ ≤ 2 * (K ^ a)⁻¹).trans_lt (hx.2 k hk hl)⟩
  refine ⟨⟨hord.1.mono hsub, ?_⟩, ?_⟩
  · intro j N x hx
    let n := ‖x‖⁻¹ • x
    have hpx : 0 < ‖x‖ := by have : 1 / 2 < ‖x‖ := hx.1.1; linarith
    have hn : ‖n‖ = 1 := by
      rw [show n = ‖x‖⁻¹ • x from rfl, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpx.ne']
    have hnx : n ∈ away D K (K ^ a)⁻¹ := by
      have hn' : ‖n‖⁻¹ • n = n := by rw [hn, inv_one, one_smul]
      refine ⟨by change 1 / 2 < ‖n‖ ∧ ‖n‖ < 2; rw [hn]; norm_num, ?_⟩
      rw [hn']
      exact (hsub hx).2
    have hdf : ContDiffAt ℝ ∞ G n := hord.1.contDiffAt ((isOpen_away _ _ _).mem_nhds hnx)
    refine (shell_derivative_le hhom hx.1 hdf j).trans ?_
    have hnsmall := hmo j N V K (A (mo j N)) G hK hord (hsU _) n hn
      (fun k hk hl => (hx.2 k hk hl).le)
    exact (mul_le_mul_of_nonneg_left hnsmall (by positivity)).trans_eq (by simp [E, mul_assoc])
  · intro k hk N
    by_cases hkK : ‖lattice k‖ ≤ K
    · have hpol := hp' V e hK he hf hg hbase k hk hkK
      let T := Ioo 0 (5 * epsilon b K) ×ˢ angleSet D
      have hsup (m : ℕ) (z : ℝ × Point D) (hz : z ∈ T) :
          ‖chart e k G z‖ ≤ A m * (K ^ m)⁻¹ :=
        hs m _ (cap_polar_geometry hK he hk hz).1
      have hD (j L : ℕ) (z : ℝ × Point D) (hz : z ∈ T) :
          ‖iteratedFDeriv ℝ j (chart e k G) z‖ ≤ max 1 (A (mp j L)) * (K ^ L)⁻¹ :=
        hmp j L V K (5 * epsilon b K) (A (mp j L)) (chart e k G) hK
          (by change 4 * (K ^ (2 * b + 14))⁻¹ ≤ 5 * epsilon b K; linarith)
          (by linarith [hsmall.2.2]) (le_trans htiny (by linarith [hsmall.2.2]))
          hpol (hsup _) z hz
      have ht (θ : Point D) (hθ₁ : 1 / 2 < ‖θ‖) (hθ₂ : ‖θ‖ < 2) :
          Tendsto (fun r : ℝ => chart e k G (r, θ)) (𝓝[>] 0) (𝓝 (G (direction k))) := by
        have htF := chart_tendsto hp hf hk hkK θ
        have htG : Tendsto (fun r : ℝ => chart e k g (r, θ)) (𝓝[>] 0) (𝓝 (g (direction k))) := by
          rcases hbase with h | h4
          · simp [h, chart]
          by_cases h₀ : ‖lattice k‖ ≤ K / 2
          · exact chart_tendsto (by positivity) hg hk h₀ θ
          · have hcen : direction k ∈ away D (K / 2) ((K / 2) ^ 6)⁻¹ := by
              refine ⟨by change 1 / 2 < ‖direction k‖ ∧ ‖direction k‖ < 2; rw [norm_direction hk]; norm_num, ?_⟩
              rw [norm_direction hk, inv_one, one_smul]
              intro l hl hlK
              have hsep := primitive_separation hk hl (fun h => h₀ (h ▸ hlK)) hkK
                (hlK.trans (by linarith))
              refine lt_of_lt_of_le ?_ hsep
              have hpow : K ^ 2 < (K / 2) ^ 6 := by
                have h1 : K ≤ (K / 2) ^ 2 := by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr h4)]
                calc
                  _ < K ^ 3 := by rw [pow_succ]; nlinarith [pow_pos hp 2]
                  _ ≤ _ := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul]; gcongr
              exact (inv_lt_inv₀ (by positivity) (pow_pos hp _)).mpr hpow
            have hgC := (hg.ordinary 6).1.continuousOn.continuousAt
              ((isOpen_away _ _ _).mem_nhds hcen)
            have hcap0 : capPoint (direction k) (e k) ((0 : ℝ) • θ) = direction k := by
              simp [capPoint]
            have hcapC : ContinuousAt (fun r : ℝ => capPoint (direction k) (e k) (r • θ)) 0 := by
              have hc := (contDiffOn_capPoint (direction k) (e k)).continuousOn.continuousAt
                (isOpen_ball.mem_nhds (show (0 : Point D) ∈ ball 0 1 from mem_ball_self zero_lt_one))
              have hline : ContinuousAt (fun r : ℝ => r • θ) 0 :=
                (continuous_id.smul continuous_const).continuousAt
              have hc' : ContinuousAt (capPoint (direction k) (e k)) ((fun r : ℝ => r • θ) 0) := by
                simpa only [zero_smul] using hc
              exact ContinuousAt.comp' (f := fun r : ℝ => r • θ) (g := capPoint (direction k) (e k)) hc' hline
            have hgC' : ContinuousAt g (capPoint (direction k) (e k) ((0 : ℝ) • θ)) := by
              rwa [hcap0]
            have hc := ContinuousAt.comp (x := (0 : ℝ)) hgC' hcapC
            have h := hc.continuousWithinAt (s := Ioi (0 : ℝ)).tendsto
            change Tendsto _ _ (𝓝 (g (capPoint (direction k) (e k) ((0 : ℝ) • θ)))) at h
            rwa [hcap0] at h
        exact htF.sub htG
      have hprofile (L : ℕ) := hcutt V (epsilon b K)
        (fun j => max 1 (A (mp j L)) * (K ^ L)⁻¹) (chart e k G) (G (direction k))
        hε (by linarith [hsmall.2.2]) (fun j => mul_nonneg (hmax _) (by positivity))
        hpol.1 (fun j z hz => hD j L z hz) ht
      have hpEq : levelProfile b K e G k =
          cutoffProfile (epsilon b K) (chart e k G) (G (direction k)) :=
        funext fun _ => ite_eq_left (show PrimitiveVector k ∧ ‖lattice k‖ ≤ K from ⟨hk, hkK⟩)
      rw [hpEq]
      refine ⟨(hprofile 0).1, fun j z hz => ?_, (hprofile 0).2.2⟩
      refine ((hprofile (N + (2 * b + 10) * j)).2.1 j z hz).trans ?_
      dsimp only [F]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [eps_inv_pow]
      have hi' : (2 * b + 10) * i ≤ (2 * b + 10) * j := by
        exact Nat.mul_le_mul_left _ (by have := Finset.mem_range.mp hi; omega)
      have hiK := pow_le_pow_right₀ (by linarith : 1 ≤ K) hi'
      calc
        _ ≤ (j.choose i : ℝ) * (C i * K ^ ((2 * b + 10) * j)) *
            (max 1 (A (mp (j - i + 1) (N + (2 * b + 10) * j))) * (K ^ (N + (2 * b + 10) * j))⁻¹) := by
          gcongr
          exact hC i
        _ = _ := by rw [pow_add, mul_inv]; field_simp
    · have hpEq : levelProfile b K e G k = 0 :=
        funext fun _ => ite_eq_right (fun h : PrimitiveVector k ∧ _ => hkK h.2)
      rw [hpEq]
      refine ⟨contDiffOn_const, fun j z _ => ?_, fun z _ _ => rfl⟩
      have hn : 0 ≤ F j N * (K ^ N)⁻¹ :=
        mul_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC i)) (hmax _))
          (by positivity)
      cases j <;> simpa using hn

theorem level_remainder_orders (D b : ℕ) (hD : 1 ≤ D)
    : ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧
      ∀ (A : ℕ → ℝ) (E P : ℕ → ℕ → ℝ), (∀ j N, 0 ≤ E j N) → (∀ j N, 0 ≤ P j N) →
      let L := fun j N => N + (2 * b + 11) * j
      let R := fun j N => max 0 (A N) + E j N + C j * (∑ i ∈ Finset.range (j + 1), P i (L j N))
      ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
      (e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1))
      {K : ℝ} {G : Point (D + 1) → V}, 2 ≤ K → IsFrame e →
      (∀ x, x ≠ 0 → G x = G (unit x)) →
      (∀ N x, ‖x‖ = 1 → ‖G x‖ ≤ A N * (K ^ N)⁻¹) →
      let U := away D K (2 * (K ^ (2 * b + 14))⁻¹)
      ContDiffOn ℝ ∞ G U →
      (∀ j N x, x ∈ U → ‖iteratedFDeriv ℝ j G x‖ ≤ E j N * (K ^ N)⁻¹) →
      (∀ k, PrimitiveVector k → ∀ N, ConeProfile (fun j => P j N * (K ^ N)⁻¹) (levelProfile b K e G k)) →
      ContDiffOn ℝ ∞ (levelRemainder b K e G) (shell (D + 1)) ∧
      ∀ j N x, x ∈ shell (D + 1) → ‖iteratedFDeriv ℝ j (levelRemainder b K e G) x‖ ≤ R j N * (K ^ N)⁻¹ := by
  obtain ⟨C, hC, hcone⟩ := pullback_cone_bound D hD
  refine ⟨C, hC, ?_⟩
  intro A E P hE hP L R
  have hR0 (j N : ℕ) : 0 ≤ R j N :=
    add_nonneg (add_nonneg (le_max_left _ _) (hE j N))
      (mul_nonneg (hC j) (Finset.sum_nonneg fun i _ => hP i _))
  have hR_A (j N : ℕ) : A N ≤ R j N := by
    dsimp only [R]
    linarith [le_max_right 0 (A N), hE j N,
      mul_nonneg (hC j) (Finset.sum_nonneg (s := Finset.range (j + 1)) fun i _ => hP i (L j N))]
  have hR_E (j N : ℕ) : E j N ≤ R j N := by
    dsimp only [R]
    linarith [le_max_left 0 (A N),
      mul_nonneg (hC j) (Finset.sum_nonneg (s := Finset.range (j + 1)) fun i _ => hP i (L j N))]
  intro V _ _ e K G hK he hh hs U hU hb hB
  have hp : 0 < K := by linarith
  have hε := epsilon_pos (b := b) hK
  have hε₁ := (epsilon_small (b := b) hK).2.2
  have hη : 2 * (K ^ (2 * b + 14))⁻¹ < epsilon b K := by
    have h := tiny_le_epsilon (b := b) hK
    have ht : 0 < (K ^ (2 * b + 14))⁻¹ := by positivity
    linarith
  have hlocal (x : Point (D + 1)) (hx : x ∈ shell (D + 1)) :
      ContDiffAt ℝ ∞ (levelRemainder b K e G) x ∧ ∀ j N,
      ‖iteratedFDeriv ℝ j (levelRemainder b K e G) x‖ ≤ R j N * (K ^ N)⁻¹ := by
    by_cases hnear : ∃ k ∈ poles (D + 1) K, ‖unit x - direction k‖ < 16 * epsilon b K
    · obtain ⟨k, hk, hkd⟩ := hnear
      have hprim := (mem_poles.mp hk).1
      by_cases hin : ‖unit x - direction k‖ < epsilon b K
      · have heq : levelRemainder b K e G =ᶠ[𝓝 x] (fun _ => G (direction k)) :=
          Filter.mem_of_superset ((near_open k (epsilon b K)).mem_nhds ⟨hx, hin⟩)
            (fun y hy => levelRemainder_inner hK he hh hk hy.1 hy.2)
        refine ⟨contDiffAt_const.congr_of_eventuallyEq heq, fun j N => ?_⟩
        rw [((heq.iteratedFDeriv ℝ j).eq_of_nhds)]
        cases j with
        | zero =>
          rw [norm_iteratedFDeriv_zero]
          exact (hs N _ (norm_direction hprim)).trans
            (mul_le_mul_of_nonneg_right (hR_A 0 N) (by positivity))
        | succ j =>
          rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
          exact mul_nonneg (hR0 (j + 1) N) (by positivity)
      · have hxU : x ∈ U := by
          refine ⟨hx, fun l hl hlK => ?_⟩
          by_cases hlk : l = k
          · subst l
            exact hη.trans_le (le_of_not_gt hin)
          · exact hη.trans_le ((by linarith : epsilon b K ≤ 16 * epsilon b K).trans
              (dist_other_pole hK hk (mem_poles.mpr ⟨hl, hlK⟩) hlk hkd))
        have hn := norm_unit (shell_ne_zero hx)
        have hν := norm_direction hprim
        have hpos := inner_pos_of_near hν hn (hkd.trans (by linarith))
        have hdist : 0 < ‖unit x - direction k‖ := hε.trans_le (le_of_not_gt hin)
        have heq : levelRemainder b K e G =ᶠ[𝓝 x] G - levelCone b K e G k :=
          Filter.mem_of_superset ((near_open k (16 * epsilon b K)).mem_nhds ⟨hx, hkd⟩)
            (fun y hy => levelRemainder_near hK he hk hy.1 hy.2)
        have hg := hU.contDiffAt ((far_open _ _).mem_nhds hxU)
        have hc (N : ℕ) := hcone V (direction k) (e k) (fun j => P j N * (K ^ N)⁻¹)
          (levelProfile b K e G k) x hν (he k) (hB k hprim N)
          (fun j => mul_nonneg (hP j N) (by positivity)) hx hpos hdist
        refine ⟨(hg.sub (hc 0).1).congr_of_eventuallyEq heq, fun j N => ?_⟩
        let y := (e k).toContinuousLinearMap.adjoint (unit x)
        have hy₁ : ‖y‖ ≤ 1 := tangential_norm_le (e k) hn
        have hy₂ : epsilon b K / 2 ≤ ‖y‖ := by
          have h := dist_capPoint_le (e := e k) hν hy₁
          rw [capPoint_adjoint hν (he k) hn hpos] at h
          linarith [le_of_not_gt hin]
        have hy₀ : 0 < ‖y‖ := by linarith
        have hyInv : ‖y‖⁻¹ ≤ K ^ (2 * b + 11) := by
          refine ((inv_le_inv₀ hy₀ (by positivity : 0 < epsilon b K / 2)).2 hy₂).trans ?_
          rw [div_eq_mul_inv, mul_inv, inv_inv, epsilon, inv_inv,
            show K ^ (2 * b + 11) = K ^ (2 * b + 10) * K from pow_succ K (2 * b + 10), mul_comm 2]
          exact mul_le_mul_of_nonneg_left hK (by positivity)
        have hj : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
        have hc' : ContDiffAt ℝ ∞ (levelCone b K e G k) x := (hc 0).1
        rw [((heq.iteratedFDeriv ℝ j).eq_of_nhds),
          iteratedFDeriv_sub_apply (hg.of_le hj) (hc'.of_le hj)]
        have hcone' := (hc (L j N)).2 j
        refine (norm_sub_le _ _).trans (add_le_add (hb j N x hxU) hcone') |>.trans ?_
        dsimp only [R]
        rw [← Finset.sum_mul]
        have hs' : 0 ≤ ∑ i ∈ Finset.range (j + 1), P i (L j N) :=
          Finset.sum_nonneg fun i _ => hP i _
        calc
          _ ≤ E j N * (K ^ N)⁻¹ + C j * ((∑ i ∈ Finset.range (j + 1), P i (L j N)) *
              (K ^ L j N)⁻¹) * (K ^ (2 * b + 11)) ^ j := by
            gcongr
            exact mul_nonneg (hC j) (mul_nonneg hs' (by positivity))
          _ = (E j N + C j * (∑ i ∈ Finset.range (j + 1), P i (L j N))) * (K ^ N)⁻¹ := by
            rw [← pow_mul]
            simp only [L, pow_add, mul_inv]
            field_simp
          _ ≤ _ := by
            gcongr
            linarith [le_max_left 0 (A N)]
    · have hd (k : Fin (D + 1) → ℤ) (hk : k ∈ poles _ K) :
          16 * epsilon b K ≤ ‖unit x - direction k‖ := le_of_not_gt fun h => hnear ⟨k, hk, h⟩
      have hfar : x ∈ away D K (8 * epsilon b K) := by
        refine ⟨hx, fun k hk hK' => ?_⟩
        change 8 * epsilon b K < ‖unit x - direction k‖
        linarith [hd k (mem_poles.mpr ⟨hk, hK'⟩)]
      have hxU : x ∈ U := ⟨hx, fun k hk hK' => by
        change 2 * (K ^ (2 * b + 14))⁻¹ < ‖unit x - direction k‖
        linarith [hd k (mem_poles.mpr ⟨hk, hK'⟩)]⟩
      have heq : levelRemainder b K e G =ᶠ[𝓝 x] G := by
        refine Filter.mem_of_superset ((far_open _ _).mem_nhds hfar) fun z hz => ?_
        change levelRemainder b K e G z = G z
        rw [levelRemainder, Finset.sum_eq_zero (fun k hk =>
          levelCone_zero_far hK he hk hz.1 (hz.2 k (mem_poles.mp hk).1 (mem_poles.mp hk).2).le), sub_zero]
      refine ⟨(hU.contDiffAt ((far_open _ _).mem_nhds hxU)).congr_of_eventuallyEq heq, fun j N => ?_⟩
      rw [((heq.iteratedFDeriv ℝ j).eq_of_nhds)]
      exact (hb j N x hxU).trans (mul_le_mul_of_nonneg_right (hR_E j N) (by positivity))
  exact ⟨fun x hx => (hlocal x hx).1.contDiffWithinAt, fun j N x hx => (hlocal x hx).2 j N⟩

end BoundaryLayers.Order
