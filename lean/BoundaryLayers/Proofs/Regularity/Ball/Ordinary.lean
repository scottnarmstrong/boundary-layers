/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Ball.Away
public import BoundaryLayers.Proofs.Regularity.Ball.Family
public import BoundaryLayers.Proofs.Regularity.Ball.Output
public import BoundaryLayers.Proofs.Regularity.GraphFamily.Assembly
import all BoundaryLayers.Proofs.Regularity.Layer.Family

/-! The two outputs away from the poles. -/

open Set ContinuousLinearMap

namespace BoundaryLayers.Ball

open RegLayer

variable {d m : ℕ}

private theorem ordinary_outputs
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (R : ℕ) (J : Finset (PhaseMode d)) (S : Set (Point d)) (K : ℝ) (a b : ℕ → ℕ)
    (X X' : Point d → ModeArray J (PhaseVec (Fin m)) →L[ℂ] ModeArray J (PhaseVec (Fin m)))
    (hS : IsOpen S) (hK : 2 ≤ K)
    (hX : PowerBound S K a X) (hX' : PowerBound S K a X')
    (hT : PowerBound S K b (fun x => (ballOps L R J (unitNormal x)).tangent))
    (h : ∀ x ∈ S, activeModes R (unitNormal x) = J ∧
      forwardGraph (ballOps L R J (unitNormal x)).generator = X x ∧
      ∀ v, X' x (X x v) = v ∧ X x (X' x v) = v) :
    PowerBound S K (fun j => a j + eC b (eC a b) j) (fun x => ballFlux L R (unitNormal x)) ∧
    PowerBound S K (fun j => a j + eC b (eC a b) j) (fun x => ballGradient L R (unitNormal x)) := by
  have hK1 : 1 ≤ K := by linarith
  have hF := pb_comp_contractions (arrayExtend J (PhaseVec (Fin m))) (arrayRestrict J (PhaseVec (Fin m)))
    (extend_norm_le _) (restrict_norm_le _) hX hS
  have hG := pb_comp hT (pb_comp hX' (pb_adjoint hT hS) hS hK) hS hK
  have hG' := pb_comp_contractions (arrayExtend (modeBall d R) (PhaseGrad d m))
    (arrayRestrict (modeBall d R) (PhaseGrad d m))
    (extend_norm_le _) (restrict_norm_le _) hG hS
  refine ⟨pb_on_congr (pb_mono hF hK1 fun j => Nat.le_add_right _ _) hS ?_,
    pb_on_congr (pb_mono hG' hK1 fun j => Nat.le_add_left _ _) hS ?_⟩
  · intro x hx
    rcases h x hx with ⟨ha, hfg, _⟩
    exact (ballFlux_eq_of_graph L ha (X x) hfg).symm
  · intro x hx
    rcases h x hx with ⟨ha, hfg, hi⟩
    exact (ballGradient_eq_of_graph L ha (X' x) (hfg.symm ▸ inverse_from_pair hi)).symm

public theorem ordinary_bounds (ell M : ℝ) (hell : 0 < ell) :
    ∃ q : ℕ → ℕ → ℕ,
      ∀ (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
        (R a : ℕ), 2 ≤ R → PhaseAccretive ell M L →
        PowerBound (away R (1 / 2) 2 (((R : ℝ) ^ a)⁻¹)) R (q a) (fun x => ballFlux L R (unitNormal x)) ∧
        PowerBound (away R (1 / 2) 2 (((R : ℝ) ^ a)⁻¹)) R (q a) (fun x => ballGradient L R (unitNormal x)) := by
  obtain ⟨c0, hc0⟩ := pow_unbounded_of_one_lt (max ell⁻¹ M) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨eN, hN⟩ := unitNormal_pb (d := d)
  obtain ⟨eO, hO⟩ := ballFields_pb (d := d) (m := m) eN
  obtain ⟨eM, hM⟩ := RegLayerFamily.proof eO
  obtain ⟨eX, hX⟩ := RegGraphFamily.proof (fun j => eM j + 1)
  obtain ⟨c, hc, hD⟩ := RegLayerDissipative.proof
  refine ⟨fun a j => ((c0 + a + 5) * c) * (eX j + eC eO (eC eX eO) j), ?_⟩
  intro L R a hR hL
  let K := (R : ℝ) ^ (c0 + a + 5)
  let S := away (d := d) R (1 / 4) 4 (((R : ℝ) ^ (a + 1))⁻¹)
  let S' := away (d := d) R (1 / 2) 2 (((R : ℝ) ^ a)⁻¹)
  let J := nonzeroModes d R
  let o := fun x : Point d => ballOps L R J (unitNormal x)
  have hR' : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hR1 : (1 : ℝ) ≤ R := by linarith
  have hR0 : (0 : ℝ) < R := by linarith
  have h16 : 16 * (R : ℝ) ^ (a + 1) ≤ K := by
    have h4 : (16 : ℝ) ≤ (R : ℝ) ^ 4 := by
      exact (by norm_num : (16 : ℝ) = 2 ^ 4).le.trans (pow_le_pow_left₀ (by norm_num) hR' _)
    have h := mul_le_mul_of_nonneg_right h4 (pow_nonneg hR0.le (a + 1))
    rw [← pow_add] at h
    exact h.trans (pow_le_pow_right₀ hR1 (by omega))
  have hRa : (R : ℝ) ≤ (R : ℝ) ^ (a + 1) := le_self_pow₀ hR1 (by omega)
  have hKR : (R : ℝ) ≤ K := hRa.trans (by nlinarith [show 0 ≤ (R : ℝ) ^ (a + 1) by positivity])
  have hKK : 2 ≤ K := hR'.trans hKR
  have hK0 : 0 < K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hC : max ell⁻¹ M ≤ K := hc0.le.trans
    ((pow_le_pow_left₀ (by norm_num) hR' _).trans (pow_le_pow_right₀ hR1 (by omega)))
  have hKfreq : 4 * Real.pi * R ≤ K := by
    have hh := mul_le_mul_of_nonneg_right (show 4 * Real.pi ≤ 16 by linarith [Real.pi_lt_four]) hR0.le
    exact hh.trans ((mul_le_mul_of_nonneg_left hRa (by norm_num)).trans h16)
  have hS : IsOpen S := away_open (by norm_num)
  have hS' : IsOpen S' := away_open (by norm_num)
  have hSub : S' ⊆ S := by
    have hr : (0 : ℝ) < ((R : ℝ) ^ a)⁻¹ / 16 := by positivity
    intro x hx
    exact away_buffer hR le_rfl hx (Metric.mem_ball_self hr)
  have hfreq (x : Point d) (hx : x ∈ S) (k : PhaseMode d) (hk : k ∈ J) :
      K⁻¹ ≤ ‖project (unitNormal x) (phaseFreq k)‖ := by
    exact (inv_anti₀ (by positivity) (by nlinarith [show 0 ≤ (R : ℝ) ^ (a + 1) by positivity])).trans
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
    exact h.trans (by linarith [mul_nonneg Real.pi_pos.le hR0.le])
  obtain ⟨hN', hT, hP, hE, hC'⟩ := hO S K unitNormal R J L hS hKK hPbN hfreq'
    (hL.1.trans ((le_max_right _ _).trans hC))
  have hB : K ≤ K ^ c := le_self_pow₀ hK1 (by omega)
  have hKK' : 2 ≤ K ^ c := hKK.trans hB
  have hpb := (hM _ _ _ _ o S K hKK hS hLayer hN' hT hP hE hC').2.2.2
  have hpb' := pb_mono (pb_changeBase hpb hK0.le hB) (show 1 ≤ K ^ c by linarith) (fun j => Nat.le_succ _)
  have hbuffer (x : Point d) (hx : x ∈ S') :
      Metric.ball x (((K ^ c) ^ (eM 0 + 1))⁻¹) ⊆ S := by
    apply away_buffer hR _ hx
    have hPow : K ≤ (K ^ c) ^ (eM 0 + 1) :=
      hB.trans (le_self_pow₀ (by linarith) (by omega))
    have h16' : 16 * (R : ℝ) ^ a ≤ K := by
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR1 (by omega)) (by norm_num)).trans h16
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
  have hF' := pb_powerBase (K := (R : ℝ)) (c := c0 + a + 5) (pb_powerBase (K := K) (c := c) hF)
  have hG' := pb_powerBase (K := (R : ℝ)) (c := c0 + a + 5) (pb_powerBase (K := K) (c := c) hG)
  simpa only [Nat.mul_assoc] using And.intro hF' hG'

end BoundaryLayers.Ball
