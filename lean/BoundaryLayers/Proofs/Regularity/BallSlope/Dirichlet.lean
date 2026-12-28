/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Tail
public import BoundaryLayers.Proofs.Regularity.BallSlope.DirichletData
public import BoundaryLayers.Proofs.Regularity.BallSlope.Asymptotics
public import BoundaryLayers.Proofs.Regularity.BallSlope.Reciprocity
public import BoundaryLayers.Proofs.Regularity.BallSlope.SlowModes
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The slope of the ball conormal derivative. -/

open Set Filter ContinuousLinearMap
open scoped Topology

namespace BoundaryLayers

open Ball BallSlope

public theorem RegBallSlopeDirichlet.of_inputs (h1 : RegSlowBlock.Stmt) (h2 : RegSymbol.Stmt) :
    RegBallSlopeDirichlet.Stmt := by
  have _ : RegSymbol.Stmt := h2
  intro D m R ell M L k T x y hD hell hL hk hkR hT
  classical
  let ν := direction k
  let J := nonzeroModes (D + 1) R
  let F := activeModes R ν
  let S := slowIndices R k
  let U := ModeArray J (PhaseVec (Fin m))
  let f : U := arrayRestrict J _ x
  let f' : U := arrayRestrict J _ y
  let L' := ContinuousLinearMap.adjoint L
  let X := fun n => forwardGraph (ballOps L R J n).generator
  obtain ⟨δ, v, h, hδ, hv, hh, hvF, hhX, hb, _, htail⟩ :=
    fast_dirichlet_data L k x hL hell hk.1
  obtain ⟨δ', v', h', hδ', hv', hh', hvF', hhX', _, hperp', htail'⟩ :=
    fast_dirichlet_data L' k y (accretive_adjoint L hL) hell hk.1
  let ψ := fun n => f - v n
  let ψ' := fun n => f' - v' n
  let b := fun n => inner ℂ y (ballFlux L R n x)
  let b₀ := fun n => inner ℂ f' (h n) + inner ℂ (h' n) (ψ n)
  let E := fun n => inner ℂ (ψ' n) (X n (ψ n))
  have hν : ‖ν‖ = 1 := direction_unit hk.1
  have hmem : ν ∈ Metric.ball ν δ := Metric.mem_ball_self hδ
  have hmem' : ν ∈ Metric.ball ν δ' := Metric.mem_ball_self hδ'
  have hnδ := Metric.isOpen_ball.mem_nhds hmem
  have hnδ' := Metric.isOpen_ball.mem_nhds hmem'
  have hv₀ : DifferentiableAt ℝ v ν := (hv.contDiffAt hnδ).differentiableAt (by simp)
  have hv₀' : DifferentiableAt ℝ v' ν := (hv'.contDiffAt hnδ').differentiableAt (by simp)
  have hh₀ : DifferentiableAt ℝ h ν := (hh.contDiffAt hnδ).differentiableAt (by simp)
  have hh₀' : DifferentiableAt ℝ h' ν := (hh'.contDiffAt hnδ').differentiableAt (by simp)
  have hψ : DifferentiableAt ℝ ψ ν := DifferentiableAt.sub (differentiableAt_const f) hv₀
  have hψ' : DifferentiableAt ℝ ψ' ν := DifferentiableAt.sub (differentiableAt_const f') hv₀'
  have hder : DifferentiableAt ℝ b₀ ν :=
    (DifferentiableAt.inner ℂ (differentiableAt_const f') hh₀).add (hh₀'.inner ℂ hψ)
  have hb₀ : b ν = b₀ ν := by
    change inner ℂ y (ballFlux L R ν x) = inner ℂ f' (h ν) + inner ℂ (h' ν) (ψ ν)
    rw [hb, hperp' (ψ ν) (hvF ν hmem), add_zero]
    change inner ℂ y (arrayExtend J (PhaseVec (Fin m)) (h ν)) =
      inner ℂ (ContinuousLinearMap.adjoint (arrayExtend J (PhaseVec (Fin m))) y) (h ν)
    rw [adjoint_inner_left]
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
    filter_upwards [hnlim.eventually hnδ, hnlim.eventually hnδ', hr0, hr1] with r hr hr' hpos hsmall
    exact ⟨hr, hr', nearPoint_unit hν hω hνω (by rw [abs_of_pos hpos]; exact hsmall.le)⟩
  have heq : ∀ᶠ r in 𝓝[>] 0, b (n r) = b₀ (n r) + E (n r) := by
    filter_upwards [hnear, ha] with r hr hact
    obtain ⟨hr, hr', hnunit⟩ := hr
    have hspec : ∀ j ∈ J, project (n r) (phaseFreq j) ≠ 0 := by
      intro j hj
      have hm : j ∈ activeModes R (n r) := hact.symm ▸ hj
      exact (Finset.mem_filter.mp hm).2
    have hbpair : b (n r) = inner ℂ f' (X (n r) f) := by
      change inner ℂ y (ballFlux L R (n r) x) = _
      rw [ballFlux_eq_of_graph L hact (X (n r)) rfl]
      change inner ℂ y (arrayExtend J _ (X (n r) f)) = _
      change _ = inner ℂ (ContinuousLinearMap.adjoint (arrayExtend J (PhaseVec (Fin m))) y) (X (n r) f)
      rw [adjoint_inner_left]
    have hp : X (n r) f = h (n r) + X (n r) (ψ (n r)) := by
      rw [hhX _ hr hnunit hact]
      change _ = X (n r) (v (n r)) + X (n r) (f - v (n r))
      rw [← map_add, add_sub_cancel]
    have hp' : inner ℂ (v' (n r)) (X (n r) (ψ (n r))) =
        inner ℂ (h' (n r)) (ψ (n r)) := by
      rw [hhX' _ hr' hnunit hact]
      exact graph_pairing hL hell hnunit (nonzeroModes_subset _ _) hspec _ _
    have hs : f' = v' (n r) + ψ' (n r) := (add_sub_cancel (v' (n r)) f').symm
    rw [hbpair, hp, inner_add_right]
    conv_lhs => arg 2; rw [hs, inner_add_left, hp']
    exact (add_assoc _ _ _).symm
  simp only [← Complex.ofReal_inv]
  apply combine_slopes hder.hasFDerivAt hb₀ heq
  let u := fun (c : ℤ) (r : ℝ) => arrayExtend J _ (ψ (n r)) (c • k)
  let w := fun (c : ℤ) (r : ℝ) => arrayExtend J _ (ψ' (n r)) (c • k)
  let u₀ := fun (c : ℤ) => ballTail L R ν x (c • k)
  let w₀ := fun (c : ℤ) => ballTail L' R ν y (c • k)
  have hu (c : ℤ) (hc : c ∈ S) : Tendsto (u c) (𝓝[>] 0) (𝓝 (u₀ c)) := by
    have hs := slow_indices_mem hk.1 hc
    let j : J := ⟨c • k, slowModes_subset R ν hs⟩
    have hψ₀ := hψ.continuousAt.tendsto.comp hnlim
    have hlim := ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : J => PhaseVec (Fin m)) j).continuous.tendsto (ψ ν)).comp hψ₀
    have he := htail ⟨c • k, hs⟩
    rw [show u₀ c = (ψ ν) j from he.symm]
    apply hlim.congr
    intro r
    change (ψ (n r)) j = arrayExtend J _ (ψ (n r)) (c • k)
    rw [extend_apply, dite_eq_left (slowModes_subset R ν hs)]
  have hw (c : ℤ) (hc : c ∈ S) : Tendsto (w c) (𝓝[>] 0) (𝓝 (w₀ c)) := by
    have hs := slow_indices_mem hk.1 hc
    let j : J := ⟨c • k, slowModes_subset R ν hs⟩
    have hψ₀ := hψ'.continuousAt.tendsto.comp hnlim
    have hlim := ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : J => PhaseVec (Fin m)) j).continuous.tendsto (ψ' ν)).comp hψ₀
    have he := htail' ⟨c • k, hs⟩
    rw [show w₀ c = (ψ' ν) j from he.symm]
    apply hlim.congr
    intro r
    change (ψ' (n r)) j = arrayExtend J _ (ψ' (n r)) (c • k)
    rw [extend_apply, dite_eq_left (slowModes_subset R ν hs)]
  let term := fun (c c' : ℤ) (r : ℝ) => ((r⁻¹ : ℝ) : ℂ) *
    inner ℂ (Ball.oneMode J (c • k) (w c r)) (X (n r) (Ball.oneMode J (c' • k) (u c' r)))
  let B := fun c => symbol (T c) ν (slowFreq c ω)
  let q := fun (c c' : ℤ) => if c = c' then (‖phaseFreq (c • k)‖ : ℂ) else 0
  have hterm (c : ℤ) (hc : c ∈ S) (c' : ℤ) (hc' : c' ∈ S) :
      Tendsto (term c c') (𝓝[>] 0) (𝓝 (q c c' * inner ℂ (w₀ c) (B c (u₀ c')))) := by
    obtain ⟨C, hC, hblock⟩ := h1 D m R ell M L k T hD hell hL hk hkR hT
    have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < C⁻¹ :=
      nhdsWithin_le_nhds (eventually_lt_nhds (inv_pos.mpr hC))
    apply slow_entry_limit (K := C) (hu c' hc') (hw c hc)
    filter_upwards [hr0, hsmall, ha] with r hr hr' hact
    let estimate (A : Finset (PhaseMode (D + 1))) : Prop :=
      ‖inner ℂ (Ball.oneMode A (c • k) (w c r))
          (forwardGraph (ballOps L R A (n r)).generator (Ball.oneMode A (c' • k) (u c' r))) -
        (if c = c' then (r * ‖phaseFreq (c • k)‖ : ℂ) *
          inner ℂ (w c r) (B c (u c' r)) else 0)‖ ≤ C * r ^ 2 * ‖w c r‖ * ‖u c' r‖
    have he₀ : estimate (activeModes R (n r)) :=
      (hblock ω hω hνω r hr hr'.le c hc c' hc' (w c r) (u c' r)).1
    have he : estimate J := hact ▸ he₀
    dsimp only [estimate] at he
    have hform : (if c = c' then (r * ‖phaseFreq (c • k)‖ : ℂ) *
        inner ℂ (w c r) (B c (u c' r)) else 0) =
        (r : ℂ) * (q c c' * inner ℂ (w c r) (B c (u c' r))) := by
      by_cases h : c = c' <;> simp [h, q, mul_assoc]
    rw [hform] at he
    exact dirichlet_entry_scale hr he
  have hsum := tendsto_finsetSum S fun c hc =>
    tendsto_finsetSum S fun c' hc' => hterm c hc c' hc'
  have hcollapse (c : ℤ) (hc : c ∈ S) :
      (∑ c' ∈ S, q c c' * inner ℂ (w₀ c) (B c (u₀ c'))) =
        (‖phaseFreq (c • k)‖ : ℂ) * inner ℂ (w₀ c) (B c (u₀ c)) := by
    rw [Finset.sum_eq_single_of_mem c hc]
    · simp [q]
    · intro j hj hne
      simp [q, hne.symm]
  have hsum_eq : (∑ c ∈ S, ∑ c' ∈ S, q c c' * inner ℂ (w₀ c) (B c (u₀ c'))) =
      ∑ c ∈ S, (‖phaseFreq (c • k)‖ : ℂ) * inner ℂ (w₀ c) (B c (u₀ c)) :=
    Finset.sum_congr rfl hcollapse
  rw [hsum_eq] at hsum
  apply hsum.congr'
  filter_upwards [hnear] with r hr
  change (∑ c ∈ S, ∑ c' ∈ S, term c c' r) = ((r⁻¹ : ℝ) : ℂ) * E (n r)
  change _ = ((r⁻¹ : ℝ) : ℂ) * inner ℂ (ψ' (n r)) (X (n r) (ψ (n r)))
  conv_rhs => rw [show ψ (n r) = ∑ c ∈ S, Ball.oneMode J (c • k) (u c r) from
    (slow_sum hk _ (hvF _ hr.1)).symm,
    show ψ' (n r) = ∑ c ∈ S, Ball.oneMode J (c • k) (w c r) from
    (slow_sum hk _ (hvF' _ hr.2.1)).symm]
  dsimp only [term]
  rw [map_sum, sum_inner (𝕜 := ℂ), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_sum (𝕜 := ℂ), Finset.mul_sum]

end BoundaryLayers
