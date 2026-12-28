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

/-! The contribution of residual traces supported in the slow modes. -/

open Set Filter ContinuousLinearMap
open scoped Topology

namespace BoundaryLayers.ConeGreen

open Ball BallSlope

/-- The scaled Dirichlet pairing of the two slow residual traces converges to their modal energy. -/
public theorem slow_dirichlet_remainder {D m R : ℕ} {ell M : ℝ}
    {L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m)}
    {k : PhaseMode (D + 1)} {T : ℤ → PhaseGrad (D + 1) m →L[ℂ] PhaseGrad (D + 1) m}
    (hBlock : RegSlowBlock.Stmt)
    (hD : 1 ≤ D) (hell : 0 < ell) (hL : PhaseAccretive ell M L)
    (hk : PrimitiveVector k) (hkR : ‖lattice k‖ ≤ R)
    (hT : ∀ c ∈ slowIndices R k, ShiftedTensor L R (c • k) (T c))
    {ω : Point (D + 1)} (hω : ‖ω‖ = 1) (hνω : inner ℝ (direction k) ω = 0) :
    let ν := direction k
    let J := nonzeroModes (D + 1) R
    let F := activeModes R ν
    let U := ModeArray J (PhaseVec (Fin m))
    let n := nearPoint ν ω
    let X := fun n => forwardGraph (ballOps L R J n).generator
    ∀ (ψ ψ' : ℝ → U) (u₀ w₀ : ℤ → PhaseVec (Fin m)),
    (∀ᶠ r in 𝓝[>] 0, ContinuousLinearMap.adjoint (includeArray F J) (ψ r) = 0) →
    (∀ᶠ r in 𝓝[>] 0, ContinuousLinearMap.adjoint (includeArray F J) (ψ' r) = 0) →
    (∀ c ∈ slowIndices R k, Tendsto (fun r => arrayExtend J _ (ψ r) (c • k))
      (𝓝[>] 0) (𝓝 (u₀ c))) →
    (∀ c ∈ slowIndices R k, Tendsto (fun r => arrayExtend J _ (ψ' r) (c • k))
      (𝓝[>] 0) (𝓝 (w₀ c))) →
    Tendsto (fun r : ℝ => ((r⁻¹ : ℝ) : ℂ) * inner ℂ (ψ' r) (X (n r) (ψ r)))
      (𝓝[>] 0) (𝓝 (∑ c ∈ slowIndices R k, (‖phaseFreq (c • k)‖ : ℂ) *
        inner ℂ (w₀ c) (symbol (T c) ν (slowFreq c ω) (u₀ c)))) := by
  classical
  intro ν J F U n X ψ ψ' u₀ w₀ hψ hψ' hu hw
  let S := slowIndices R k
  let u := fun (c : ℤ) (r : ℝ) => arrayExtend J _ (ψ r) (c • k)
  let w := fun (c : ℤ) (r : ℝ) => arrayExtend J _ (ψ' r) (c • k)
  have ha : ∀ᶠ r in 𝓝[>] 0, activeModes R (n r) = J := eventually_active hω hνω
  have hr0 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  let term := fun (c c' : ℤ) (r : ℝ) => ((r⁻¹ : ℝ) : ℂ) *
    inner ℂ (Ball.oneMode J (c • k) (w c r)) (X (n r) (Ball.oneMode J (c' • k) (u c' r)))
  let B := fun c => symbol (T c) ν (slowFreq c ω)
  let q := fun (c c' : ℤ) => if c = c' then (‖phaseFreq (c • k)‖ : ℂ) else 0
  have hterm (c : ℤ) (hc : c ∈ S) (c' : ℤ) (hc' : c' ∈ S) :
      Tendsto (term c c') (𝓝[>] 0) (𝓝 (q c c' * inner ℂ (w₀ c) (B c (u₀ c')))) := by
    obtain ⟨C, hC, hblock⟩ := hBlock D m R ell M L k T hD hell hL hk hkR hT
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
  filter_upwards [hψ, hψ'] with r hr hr'
  change (∑ c ∈ S, ∑ c' ∈ S, term c c' r) = ((r⁻¹ : ℝ) : ℂ) * inner ℂ (ψ' r) (X (n r) (ψ r))
  conv_rhs => rw [(slow_sum hk _ hr).symm, (slow_sum hk _ hr').symm]
  dsimp only [term]
  rw [map_sum, sum_inner (𝕜 := ℂ), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_sum (𝕜 := ℂ), Finset.mul_sum]

end BoundaryLayers.ConeGreen
