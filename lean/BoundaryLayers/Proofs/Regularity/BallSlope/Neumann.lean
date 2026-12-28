/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Tail
public import BoundaryLayers.Proofs.Regularity.BallSlope.NeumannData
public import BoundaryLayers.Proofs.Regularity.BallSlope.Asymptotics
public import BoundaryLayers.Proofs.Regularity.BallSlope.Reciprocity
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The slope of the ball tangential-gradient output. -/

open Set Filter ContinuousLinearMap
open scoped Topology

namespace BoundaryLayers

open Ball BallSlope

public theorem RegBallSlopeNeumann.of_inputs (h1 : RegSlowBlock.Stmt) (h2 : RegSymbol.Stmt) :
    RegBallSlopeNeumann.Stmt := by
  have _ : RegSymbol.Stmt := h2
  intro D m R ell M L k T x y hD hell hL hk hkR hT
  classical
  let ν := direction k
  let J := nonzeroModes (D + 1) R
  let S := slowIndices R k
  let L' := ContinuousLinearMap.adjoint L
  let f := fun n => neumannDatum (R := R) J (unitNormal n) L x
  let f' := fun n => neumannDatum (R := R) J (unitNormal n) L' y
  let Y := fun n => (forwardGraph (ballOps L R J n).generator).inverse
  obtain ⟨δ, v, h, hδ, hf, hv, hh, hvF, hh0, hvY, hb, hcur⟩ :=
    fast_neumann_data L k x hL hell hk.1
  obtain ⟨δ', v', h', hδ', hf', hv', hh', hvF', _, hvY', _, hcur'⟩ :=
    fast_neumann_data L' k y (accretive_adjoint L hL) hell hk.1
  let ψ := fun n => f n - h n
  let ψ' := fun n => f' n - h' n
  let b := fun n => inner ℂ y (ballGradient L R n x)
  let b₀ := fun n => inner ℂ (f' n) (v n) + inner ℂ (v' n) (ψ n)
  let E := fun n => inner ℂ (ψ' n) (Y n (ψ n))
  have hν : ‖ν‖ = 1 := direction_unit hk.1
  have hψ₀ : ψ ν = 0 := sub_eq_zero.mpr (show f ν = h ν from hh0)
  have hψ : DifferentiableAt ℝ ψ ν := hf.sub hh
  have hder : DifferentiableAt ℝ b₀ ν := (hf'.inner ℂ hv).add (hv'.inner ℂ hψ)
  have hb₀ : b ν = b₀ ν := by
    change inner ℂ y (ballGradient L R ν x) = inner ℂ (f' ν) (v ν) + inner ℂ (v' ν) (ψ ν)
    rw [hψ₀, inner_zero_right, add_zero]
    exact hb y
  refine ⟨fderiv ℝ b₀ ν, fun ω hω hνω => ?_⟩
  let n := nearPoint ν ω
  have hnlim : Tendsto n (𝓝[>] 0) (𝓝 ν) := by
    have hc := (nearPoint_deriv ν ω).continuousAt
    rw [ContinuousAt, nearPoint_zero] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have ha : ∀ᶠ r in 𝓝[>] 0, activeModes R (n r) = J := eventually_active hω hνω
  have hr0 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hr1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < 1 :=
    nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one)
  have hnear : ∀ᶠ r in 𝓝[>] 0, n r ∈ Metric.ball ν δ ∧ n r ∈ Metric.ball ν δ' ∧ ‖n r‖ = 1 := by
    filter_upwards [hnlim.eventually (Metric.ball_mem_nhds _ hδ),
      hnlim.eventually (Metric.ball_mem_nhds _ hδ'), hr0, hr1] with r hr hr' hpos hsmall
    exact ⟨hr, hr', nearPoint_unit hν hω hνω (by rw [abs_of_pos hpos]; exact hsmall.le)⟩
  have heq : ∀ᶠ r in 𝓝[>] 0, b (n r) = b₀ (n r) + E (n r) := by
    filter_upwards [hnear, ha] with r hr hact
    obtain ⟨hr, hr', hnunit⟩ := hr
    have hspec : ∀ j ∈ J, project (n r) (phaseFreq j) ≠ 0 := by
      intro j hj
      have hm : j ∈ activeModes R (n r) := hact.symm ▸ hj
      exact (Finset.mem_filter.mp hm).2
    have hbpair : b (n r) = inner ℂ (f' (n r)) (Y (n r) (f (n r))) := by
      change inner ℂ y (ballGradient L R (n r) x) = _
      rw [ball_gradient_pairing L x y hact]
      simp only [f, f', Y, unitNormal_unit hnunit, L']
      rfl
    have hp : Y (n r) (f (n r)) = v (n r) + Y (n r) (ψ (n r)) := by
      rw [hvY _ hr hnunit hact]
      change _ = Y (n r) (h (n r)) + Y (n r) (f (n r) - h (n r))
      rw [← map_add, add_sub_cancel]
    have hp' : inner ℂ (h' (n r)) (Y (n r) (ψ (n r))) =
        inner ℂ (v' (n r)) (ψ (n r)) := by
      rw [hvY' _ hr' hnunit hact]
      exact inverse_graph_pairing hL hell hnunit (nonzeroModes_subset _ _) hspec _ _
    have hs : f' (n r) = h' (n r) + ψ' (n r) := (add_sub_cancel (h' (n r)) (f' (n r))).symm
    rw [hbpair, hp, inner_add_right]
    conv_lhs => arg 2; rw [hs, inner_add_left, hp']
    exact (add_assoc _ _ _).symm
  simp only [← Complex.ofReal_inv]
  apply combine_slopes hder.hasFDerivAt hb₀ heq
  let p := fun c : ℤ => ‖phaseFreq (c • k)‖
  let u := fun (c : ℤ) (r : ℝ) => r⁻¹ • arrayExtend J _ (ψ (n r)) (c • k)
  let w := fun (c : ℤ) (r : ℝ) => r⁻¹ • arrayExtend J _ (ψ' (n r)) (c • k)
  let u₀ := fun (c : ℤ) => Complex.I • phaseContract (slowFreq c ω) (ballCurrent L R ν x (c • k))
  let w₀ := fun (c : ℤ) => Complex.I • phaseContract (slowFreq c ω) (ballCurrent L' R ν y (c • k))
  have hu (c : ℤ) (hc : c ∈ S) : Tendsto (u c) (𝓝[>] 0) (𝓝 (p c • u₀ c)) := by
    have ht := hcur ω hω hνω c hc
    exact ht.congr (fun r => by
      change _ = r⁻¹ • (arrayExtend J _ (ψ (n r)) (c • k))
      rw [extend_apply, dite_eq_left (slowModes_subset R ν (slow_indices_mem hk.1 hc))])
  have hw (c : ℤ) (hc : c ∈ S) : Tendsto (w c) (𝓝[>] 0) (𝓝 (p c • w₀ c)) := by
    have ht := hcur' ω hω hνω c hc
    exact ht.congr (fun r => by
      change _ = r⁻¹ • (arrayExtend J _ (ψ' (n r)) (c • k))
      rw [extend_apply, dite_eq_left (slowModes_subset R ν (slow_indices_mem hk.1 hc))])
  let term := fun (c c' : ℤ) (r : ℝ) => (r : ℂ) *
    inner ℂ (Ball.oneMode J (c • k) (w c r)) (Y (n r) (Ball.oneMode J (c' • k) (u c' r)))
  let B := fun c => (symbol (T c) ν (slowFreq c ω)).inverse
  let q := fun (c c' : ℤ) => if c = c' then (p c : ℂ)⁻¹ else 0
  have hterm (c : ℤ) (hc : c ∈ S) (c' : ℤ) (hc' : c' ∈ S) :
      Tendsto (term c c') (𝓝[>] 0) (𝓝 (q c c' * inner ℂ (p c • w₀ c) (B c (p c' • u₀ c')))) := by
    obtain ⟨C, hC, hblock⟩ := h1 D m R ell M L k T hD hell hL hk hkR hT
    have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < C⁻¹ :=
      nhdsWithin_le_nhds (eventually_lt_nhds (inv_pos.mpr hC))
    apply slow_entry_limit (K := C) (hu c' hc') (hw c hc)
    filter_upwards [hr0, hsmall, ha] with r hr hr' hact
    let estimate (A : Finset (PhaseMode (D + 1))) : Prop :=
      ‖(r : ℂ) * inner ℂ (Ball.oneMode A (c • k) (w c r))
          ((forwardGraph (ballOps L R A (n r)).generator).inverse (Ball.oneMode A (c' • k) (u c' r))) -
        (if c = c' then (p c : ℂ)⁻¹ * inner ℂ (w c r) (B c (u c' r)) else 0)‖ ≤
          C * r * ‖w c r‖ * ‖u c' r‖
    have he₀ : estimate (activeModes R (n r)) :=
      (hblock ω hω hνω r hr hr'.le c hc c' hc' (w c r) (u c' r)).2
    have he : estimate J := hact ▸ he₀
    dsimp only [estimate] at he
    have hform : (if c = c' then (p c : ℂ)⁻¹ * inner ℂ (w c r) (B c (u c' r)) else 0) =
        q c c' * inner ℂ (w c r) (B c (u c' r)) := by
      by_cases h : c = c' <;> simp [q, h]
    rw [hform] at he
    exact he
  have hsum := tendsto_finsetSum S fun c hc => tendsto_finsetSum S fun c' hc' => hterm c hc c' hc'
  have hcollapse (c : ℤ) (hc : c ∈ S) :
      (∑ c' ∈ S, q c c' * inner ℂ (p c • w₀ c) (B c (p c' • u₀ c'))) =
        (p c : ℂ) * inner ℂ (w₀ c) (B c (u₀ c)) := by
    rw [Finset.sum_eq_single_of_mem c hc]
    · have h0 := (mem_nonzeroModes.mp (slowModes_subset R ν (slow_indices_mem hk.1 hc))).1
      have hp : 0 < p c := by
        dsimp only [p]
        rw [phaseFreq_norm]
        exact mul_pos (by positivity) (zero_lt_one.trans_le (lattice_norm_ge h0))
      have hp' : (p c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
      simp only [q, ite_true, ← Complex.coe_smul, map_smul, inner_smul_left, inner_smul_right,
        starRingEnd_apply]
      rw [show star (p c : ℂ) = (p c : ℂ) from Complex.conj_ofReal (p c)]
      field_simp
    · intro j hj hne
      simp [q, hne.symm]
  have hsum_eq : (∑ c ∈ S, ∑ c' ∈ S,
      q c c' * inner ℂ (p c • w₀ c) (B c (p c' • u₀ c'))) =
      ∑ c ∈ S, (p c : ℂ) * inner ℂ (w₀ c) (B c (u₀ c)) :=
    Finset.sum_congr rfl hcollapse
  rw [hsum_eq] at hsum
  apply hsum.congr'
  filter_upwards [hnear, hr0] with r hr hpos
  have hψsum : (r⁻¹ : ℝ) • ψ (n r) = ∑ c ∈ S, Ball.oneMode J (c • k) (u c r) := by
    have he := slow_sum hk (ψ (n r)) (hvF _ hr.1)
    conv_lhs => rw [← he]
    simp only [u, Finset.smul_sum, ← Complex.coe_smul, map_smul]
    rfl
  have hψsum' : (r⁻¹ : ℝ) • ψ' (n r) = ∑ c ∈ S, Ball.oneMode J (c • k) (w c r) := by
    have he := slow_sum hk (ψ' (n r)) (hvF' _ hr.2.1)
    conv_lhs => rw [← he]
    simp only [w, Finset.smul_sum, ← Complex.coe_smul, map_smul]
    rfl
  change (∑ c ∈ S, ∑ c' ∈ S, term c c' r) = ((r⁻¹ : ℝ) : ℂ) * E (n r)
  have hsum_pair :
      (∑ c ∈ S, ∑ c' ∈ S, term c c' r) = (r : ℂ) *
        inner ℂ (∑ c ∈ S, Ball.oneMode J (c • k) (w c r))
          (Y (n r) (∑ c ∈ S, Ball.oneMode J (c • k) (u c r))) := by
    dsimp only [term]
    rw [map_sum, sum_inner (𝕜 := ℂ), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [inner_sum (𝕜 := ℂ), Finset.mul_sum]
  rw [hsum_pair]
  rw [← hψsum, ← hψsum']
  simp only [E, ← Complex.coe_smul, map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply]
  rw [show star ((r⁻¹ : ℝ) : ℂ) = ((r⁻¹ : ℝ) : ℂ) from Complex.conj_ofReal (r⁻¹ : ℝ)]
  simp only [Complex.ofReal_inv]
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  field_simp

end BoundaryLayers
