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

public import BoundaryLayers.Proofs.Regularity.ConeGreen.FastData
public import BoundaryLayers.Proofs.Regularity.ConeGreen.SlowRemainder

/-! The Dirichlet slope for the selected fast traces. -/

open Set Filter ContinuousLinearMap
open scoped Topology

namespace BoundaryLayers.ConeGreen

open Ball BallSlope

public theorem slope_of_fast_dirichlet {D m R : ℕ} {ell M : ℝ}
    {L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m)}
    {k : PhaseMode (D + 1)} {T : ℤ → PhaseGrad (D + 1) m →L[ℂ] PhaseGrad (D + 1) m}
    {x y : PhaseSeq (D + 1) (PhaseVec (Fin m))}
    (hBlock : RegSlowBlock.Stmt) (hD : 1 ≤ D) (hell : 0 < ell)
    (hL : PhaseAccretive ell M L) (hk : PrimitiveVector k) (hkR : ‖lattice k‖ ≤ R)
    (hT : ∀ c ∈ slowIndices R k, ShiftedTensor L R (c • k) (T c))
    {δ δ' b b' : ℝ} {v h v' h'} {C C'}
    (hdata : FastDirichletData (R := R) k L x δ b v h C)
    (hdata' : FastDirichletData (R := R) k (ContinuousLinearMap.adjoint L) y δ' b' v' h' C')
    {ω : Point (D + 1)} (hω : ‖ω‖ = 1) (hνω : inner ℝ (direction k) ω = 0) :
    let J := nonzeroModes (D + 1) R
    let ν := direction k
    let b₀ := fun n => inner ℂ (arrayRestrict J _ y) (h n) +
      inner ℂ (h' n) (arrayRestrict J _ x - v n)
    Tendsto (fun r : ℝ => ((r⁻¹ : ℝ) : ℂ) *
      (inner ℂ y (ballFlux L R (nearPoint ν ω r) x) - inner ℂ y (ballFlux L R ν x)))
      (𝓝[>] 0) (𝓝 (fderiv ℝ b₀ ν ω + ∑ c ∈ slowIndices R k, (‖phaseFreq (c • k)‖ : ℂ) *
        inner ℂ (ballTail (ContinuousLinearMap.adjoint L) R ν y (c • k))
          (symbol (T c) ν (slowFreq c ω) (ballTail L R ν x (c • k))))) := by
  dsimp only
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
  have hvF := hdata.residual
  have hvF' := hdata'.residual
  have hhX := hdata.graph
  have hhX' := hdata'.graph
  have htail := hdata.tail
  have htail' := hdata'.tail
  let ψ := fun n => f - v n
  let ψ' := fun n => f' - v' n
  let b := fun n => inner ℂ y (ballFlux L R n x)
  let b₀ := fun n => inner ℂ f' (h n) + inner ℂ (h' n) (ψ n)
  let E := fun n => inner ℂ (ψ' n) (X n (ψ n))
  have hν : ‖ν‖ = 1 := direction_unit hk.1
  have hmem : ν ∈ Metric.ball ν δ := Metric.mem_ball_self hdata.radius_pos
  have hmem' : ν ∈ Metric.ball ν δ' := Metric.mem_ball_self hdata'.radius_pos
  have hnδ := Metric.isOpen_ball.mem_nhds hmem
  have hnδ' := Metric.isOpen_ball.mem_nhds hmem'
  have hψ : DifferentiableAt ℝ ψ ν := DifferentiableAt.sub (differentiableAt_const f) hdata.potential_diff
  have hψ' : DifferentiableAt ℝ ψ' ν := DifferentiableAt.sub (differentiableAt_const f') hdata'.potential_diff
  have hder : DifferentiableAt ℝ b₀ ν :=
    (DifferentiableAt.inner ℂ (differentiableAt_const f') hdata.flux_diff).add (hdata'.flux_diff.inner ℂ hψ)
  have hb₀ : b ν = b₀ ν := by
    change inner ℂ y (ballFlux L R ν x) = inner ℂ f' (h ν) + inner ℂ (h' ν) (ψ ν)
    rw [hdata.pole_flux, hdata'.pole_flux_orthogonal (ψ ν) (hvF ν hmem), add_zero]
    change inner ℂ y (arrayExtend J (PhaseVec (Fin m)) (h ν)) =
      inner ℂ (ContinuousLinearMap.adjoint (arrayExtend J (PhaseVec (Fin m))) y) (h ν)
    rw [adjoint_inner_left]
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
  exact slow_dirichlet_remainder hBlock hD hell hL hk hkR hT hω hνω
    (ψ ∘ n) (ψ' ∘ n) u₀ w₀ (hnear.mono fun r hr => hvF _ hr.1)
    (hnear.mono fun r hr => hvF' _ hr.2.1) hu hw

end BoundaryLayers.ConeGreen
