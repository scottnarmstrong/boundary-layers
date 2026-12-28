/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Order.Interfaces
import all BoundaryLayers.Proofs.Regularity.Ball.Ordinary
import all BoundaryLayers.Proofs.Regularity.Layer.Family

/-! The ordinary estimates away from the rational directions. -/

open Set ContinuousLinearMap

namespace BoundaryLayers.Order

open Ball RegLayer

variable {d m : ℕ}

private theorem away_buffer_scale {R a : ℕ} {Q : ℝ} (hQ : 2 ≤ Q) {r : ℝ} (hr : r ≤ (Q ^ a)⁻¹ / 16)
    {x : Point d} (hx : x ∈ away R (1 / 2) 2 ((Q ^ a)⁻¹)) :
    Metric.ball x r ⊆ away R (1 / 4) 4 ((Q ^ (a + 1))⁻¹) := by
  have hQ0 : 0 < Q := by linarith
  have hRa : (Q ^ a)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hx0 : 0 < ‖x‖ := by linarith [hx.1.1]
  intro y hy
  have hd := Metric.mem_ball.mp hy
  rw [dist_eq_norm, norm_sub_rev] at hd
  have hny := abs_norm_sub_norm_le x y
  rw [abs_le] at hny
  have hy1 : 1 / 4 < ‖y‖ := by linarith [hx.1.1, hny.2]
  have hy2 : ‖y‖ < 4 := by linarith [hx.1.2, hny.1]
  refine ⟨⟨hy1, hy2⟩, fun k hk hkR => ?_⟩
  have hy0 : y ≠ 0 := norm_pos_iff.mp (by linarith)
  have hn := unitNormal_dist hx0 hy0
  have hinv : ‖x‖⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ hx0]
    linarith [hx.1.1]
  have hdist : ‖unitNormal x - unitNormal y‖ ≤ (Q ^ a)⁻¹ / 4 := by
    calc
      _ ≤ 2 * ‖x‖⁻¹ * ‖x - y‖ := hn
      _ ≤ 2 * 2 * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv (by norm_num)) (norm_nonneg _)
      _ ≤ _ := by linarith
  have hs : (Q ^ (a + 1))⁻¹ ≤ (Q ^ a)⁻¹ / 2 := by
    rw [pow_succ, mul_inv]
    have h : Q⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hQ
    simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (Q ^ a)⁻¹)
  have htri : ‖unitNormal x - direction k‖ ≤
      ‖unitNormal x - unitNormal y‖ + ‖unitNormal y - direction k‖ := norm_sub_le_norm_sub_add_norm_sub ..
  have hbig := hx.2 k hk hkR
  linarith [inv_nonneg.mpr (pow_nonneg hQ0.le a)]

theorem ordinary_bounds_scale :
    ∃ q : ℕ → ℕ → ℕ,
      ∀ (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
        (R a : ℕ) (Q ell M : ℝ), 2 ≤ Q → (R : ℝ) ≤ Q → 0 < ell →
        max ell⁻¹ M ≤ Q → PhaseAccretive ell M L →
        PowerBound (away R (1 / 2) 2 ((Q ^ a)⁻¹)) Q (q a) (fun x => ballFlux L R (unitNormal x)) ∧
        PowerBound (away R (1 / 2) 2 ((Q ^ a)⁻¹)) Q (q a) (fun x => ballGradient L R (unitNormal x)) := by
  obtain ⟨eN, hN⟩ := unitNormal_pb (d := d)
  obtain ⟨eO, hO⟩ := ballFields_pb (d := d) (m := m) eN
  obtain ⟨eM, hM⟩ := RegLayerFamily.proof eO
  obtain ⟨eX, hX⟩ := RegGraphFamily.proof (fun j => eM j + 1)
  obtain ⟨c, hc, hD⟩ := RegLayerDissipative.proof
  refine ⟨fun a j => ((a + 5) * c) * (eX j + eC eO (eC eX eO) j), ?_⟩
  intro L R a Q ell M hQ hRQ hell hMQ hL
  let K := Q ^ (a + 5)
  let S := away (d := d) R (1 / 4) 4 ((Q ^ (a + 1))⁻¹)
  let S' := away (d := d) R (1 / 2) 2 ((Q ^ a)⁻¹)
  let J := nonzeroModes d R
  let o := fun x : Point d => ballOps L R J (unitNormal x)
  have hQ1 : 1 ≤ Q := by linarith
  have hQ0 : 0 < Q := by linarith
  have h16 : 16 * Q ^ (a + 1) ≤ K := by
    have h4 : (16 : ℝ) ≤ Q ^ 4 := by
      exact (by norm_num : (16 : ℝ) = 2 ^ 4).le.trans (pow_le_pow_left₀ (by norm_num) hQ _)
    have h := mul_le_mul_of_nonneg_right h4 (pow_nonneg hQ0.le (a + 1))
    rw [← pow_add] at h
    exact h.trans (pow_le_pow_right₀ hQ1 (by omega))
  have hRa : Q ≤ Q ^ (a + 1) := le_self_pow₀ hQ1 (by omega)
  have hKR : Q ≤ K := hRa.trans (by nlinarith [show 0 ≤ Q ^ (a + 1) by positivity])
  have hKK : 2 ≤ K := hQ.trans hKR
  have hK0 : 0 < K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hC : max ell⁻¹ M ≤ K := hMQ.trans hKR
  have hKfreq : 4 * Real.pi * R ≤ K := by
    have hh : 4 * Real.pi * R ≤ 16 * Q := by
      gcongr
      linarith [Real.pi_lt_four]
    exact hh.trans ((mul_le_mul_of_nonneg_left hRa (by norm_num)).trans h16)
  have hS : IsOpen S := away_open (by norm_num)
  have hS' : IsOpen S' := away_open (by norm_num)
  have hSub : S' ⊆ S := by
    have hr : (0 : ℝ) < (Q ^ a)⁻¹ / 16 := by positivity
    intro x hx
    exact away_buffer_scale hQ le_rfl hx (Metric.mem_ball_self hr)
  have hfreq (x : Point d) (hx : x ∈ S) (k : PhaseMode d) (hk : k ∈ J) :
      K⁻¹ ≤ ‖project (unitNormal x) (phaseFreq k)‖ := by
    exact (inv_anti₀ (by positivity) (by nlinarith [show 0 ≤ Q ^ (a + 1) by positivity])).trans
      (away_frequency (by norm_num) (by positivity) hx hk)
  have hLayer (x : Point d) (hx : x ∈ S) : (o x).IsLayer K := by
    have hn := unitNormal_norm (norm_pos_iff.mp (by linarith [hx.1.1]))
    exact ball_layer L R J _ hn (nonzeroModes_subset _ _) hKfreq ((le_max_right _ _).trans hC)
      ((inv_le_comm₀ hK0 hell).2 ((le_max_left _ _).trans hC)) hL
  have hd (x : Point d) (hx : x ∈ S) : GraphDissipative (K ^ c)⁻¹ (K ^ c) (o x).generator :=
    hD _ _ _ (o x) K hKK (hLayer x hx)
      (ball_active L R J _ (nonzeroModes_subset _ _) (hfreq x hx))
  have hPbN : PowerBound S K eN unitNormal :=
    hN S (fun x hx => ⟨hx.1.1.le, hx.1.2.le⟩) K hKK
  have hfreq' (k : PhaseMode d) (hk : k ∈ J) : ‖phaseFreq k‖ ≤ K := by
    have h : ‖phaseFreq k‖ ≤ 2 * Real.pi * R := by
      rw [phaseFreq_norm]; gcongr
      exact (mem_nonzeroModes.mp hk).2
    exact h.trans (hKfreq.trans' (by
      have hR0 : 0 ≤ (R : ℝ) := Nat.cast_nonneg _
      nlinarith [mul_nonneg Real.pi_pos.le hR0]))
  obtain ⟨hN', hT, hP, hE, hC'⟩ := hO S K unitNormal R J L hS hKK hPbN hfreq'
    (hL.1.trans ((le_max_right _ _).trans hC))
  have hB : K ≤ K ^ c := le_self_pow₀ hK1 (by omega)
  have hKK' : 2 ≤ K ^ c := hKK.trans hB
  have hpb := (hM _ _ _ _ o S K hKK hS hLayer hN' hT hP hE hC').2.2.2
  have hpb' := pb_mono (pb_changeBase hpb hK0.le hB) (show 1 ≤ K ^ c by linarith) (fun j => Nat.le_succ _)
  have hbuffer (x : Point d) (hx : x ∈ S') :
      Metric.ball x (((K ^ c) ^ (eM 0 + 1))⁻¹) ⊆ S := by
    apply away_buffer_scale hQ _ hx
    have hPow : K ≤ (K ^ c) ^ (eM 0 + 1) :=
      hB.trans (le_self_pow₀ (by linarith) (by omega))
    have h16' : 16 * Q ^ a ≤ K := by
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ1 (by omega)) (by norm_num)).trans h16
    refine (inv_anti₀ hK0 hPow).trans ((inv_anti₀ (by positivity) h16').trans ?_)
    rw [mul_inv, div_eq_mul_inv, mul_comm]
  obtain ⟨X, X', hgraph, hPX, hPX'⟩ :=
    hX _ _ (fun x => (o x).generator) S S' (K ^ c) hKK' hS hS' hbuffer hpb' hd
  have hident (x : Point d) (hx : x ∈ S') := by
    obtain ⟨hi, hp, hInv⟩ := hgraph x (hSub hx)
    have ha : activeModes R (unitNormal x) = J :=
      activeModes_eq fun k hk => norm_pos_iff.mp ((inv_pos.mpr hK0).trans_le (hfreq x (hSub hx) k hk))
    exact And.intro ha (And.intro (forwardGraph_eq hKK' (hd x (hSub hx)) hi hp) hInv)
  have hT' := pb_subset (pb_changeBase hT hK0.le hB) hSub
  obtain ⟨hF, hG⟩ := ordinary_outputs L R J S' (K ^ c) eX eO X X' hS' hKK' hPX hPX' hT' hident
  have hF' := pb_powerBase (K := Q) (c := a + 5) (pb_powerBase (K := K) (c := c) hF)
  have hG' := pb_powerBase (K := Q) (c := a + 5) (pb_powerBase (K := K) (c := c) hG)
  simpa only [Nat.mul_assoc] using And.intro hF' hG'

end BoundaryLayers.Order
