/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Ball.Output
import all BoundaryLayers.Proofs.Regularity.Graphs.Energy

/-! Decaying states of a ball with all retained potentials active. -/

open Set Filter ContinuousLinearMap
open scoped Topology

namespace BoundaryLayers.BallSlope

open Ball

variable {d m R : ℕ} {ell M : ℝ} {S : Finset (PhaseMode d)} {n : Point d}
  {L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)}

public theorem ball_dissipative
    (hL : PhaseAccretive ell M L) (hell : 0 < ell) (hn : ‖n‖ = 1)
    (hS : S ⊆ modeBall d R) (hfreq : ∀ k ∈ S, project n (phaseFreq k) ≠ 0) :
    ∃ K : ℝ, 2 ≤ K ∧ GraphDissipative K⁻¹ K (ballOps L R S n).generator := by
  let f := fun k : PhaseMode d => ‖project n (phaseFreq k)‖⁻¹
  obtain ⟨B, hB⟩ := (S.finite_toSet.image f).bddAbove
  let K := max 2 (max (4 * Real.pi * R) (max M (max ell⁻¹ B)))
  have hK : 2 ≤ K := le_max_left _ _
  have hk : max (4 * Real.pi * R) (max M (max ell⁻¹ B)) ≤ K := le_max_right _ _
  have hk' : max M (max ell⁻¹ B) ≤ K := (le_max_right _ _).trans hk
  have hk'' : max ell⁻¹ B ≤ K := (le_max_right _ _).trans hk'
  have hKL : K⁻¹ ≤ ell := (inv_le_comm₀ (by linarith) hell).2 ((le_max_left _ _).trans hk'')
  have hlayer := ball_layer L R S n hn hS ((le_max_left _ _).trans hk)
    ((le_max_left _ _).trans hk') hKL hL
  have ha : (ballOps L R S n).Active K := by
    apply ball_active L R S n hS
    intro k hk
    have hf : f k ≤ K := (hB ⟨k, hk, rfl⟩).trans ((le_max_right _ _).trans hk'')
    exact (inv_le_comm₀ (by linarith) (norm_pos_iff.mpr (hfreq k hk))).2 hf
  obtain ⟨c, hc, hD⟩ := RegLayerDissipative.proof
  have hpow : 2 ≤ K ^ c := hK.trans (le_self_pow₀ (by linarith) (by omega))
  exact ⟨K ^ c, hpow, hD _ _ _ _ K hK hlayer ha⟩

public theorem forward_facts {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [CompleteSpace U] [FiniteDimensional ℂ U] {K : ℝ} {A : U × U →L[ℂ] U × U} (hK : 2 ≤ K)
    (hA : GraphDissipative K⁻¹ K A) :
    let X := forwardGraph A
    GraphInvariant A X ∧ (∀ u, 0 ≤ (inner ℂ u (X u)).re) ∧
      (∀ u, X.inverse (X u) = u ∧ X (X.inverse u) = u) ∧
      (∀ u, ∃ z : ℝ → U × U, z 0 = (u, X u) ∧
        (∀ t, HasDerivAt z (A (z t)) t) ∧ Tendsto z atTop (𝓝 0)) := by
  dsimp only
  obtain ⟨c, hsplit⟩ := RegGraphSplit.proof
  obtain ⟨X, X', _, _, _, hX, _, hi, _, _, _, _, _, hc, _⟩ := hsplit U K A hK hA
  have hp (u : U) : 0 ≤ (inner ℂ u (X u)).re := (by positivity :
    0 ≤ (K ^ c)⁻¹ * ‖u‖ ^ 2).trans (hc u).1
  rw [forwardGraph_eq hK hA hX hp, inverse_from_pair fun u => ⟨(hi u).1, (hi u).2.1⟩]
  exact ⟨hX, hp, fun u => ⟨(hi u).1, (hi u).2.1⟩,
    fun u => ⟨fun t => Graphs.flow A t (u, X u), Graphs.flow_zero A _, fun t => Graphs.derivFlow A t _,
      Graphs.positiveGraphStable (by linarith) hA hX hp u⟩⟩

public theorem forward_unique {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [CompleteSpace U] [FiniteDimensional ℂ U] {K : ℝ} {A : U × U →L[ℂ] U × U} (hK : 2 ≤ K)
    (hA : GraphDissipative K⁻¹ K A) {z : ℝ → U × U} (hd : ∀ t, HasDerivAt z (A (z t)) t)
    (hz : Tendsto z atTop (𝓝 0)) : (z 0).2 = forwardGraph A (z 0).1 := by
  have h := forward_facts hK hA
  have hc : Continuous z := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  exact RegGraphUnique.proof U K A _ hK hA h.1 h.2.1 z hc.continuousOn (fun t _ => hd t) hz 0 le_rfl

end BoundaryLayers.BallSlope
