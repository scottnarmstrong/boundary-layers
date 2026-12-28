/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Ball.Layer
public import BoundaryLayers.Proofs.Regularity.Layer.Energy
import all BoundaryLayers.Proofs.Regularity.Graphs.Energy
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-! Identification of the forward graph solves. -/

open Set Filter ContinuousLinearMap
open scoped Topology

namespace BoundaryLayers.Ball

public theorem forwardGraph_eq {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [FiniteDimensional ℂ U] {K : ℝ} {M : U × U →L[ℂ] U × U} {X : U →L[ℂ] U}
    (hK : 2 ≤ K) (hM : GraphDissipative K⁻¹ K M) (hX : GraphInvariant M X)
    (hE : ∀ u, 0 ≤ (inner ℂ u (X u)).re) : forwardGraph M = X := by
  classical
  have hex : ∃ Y : U →L[ℂ] U, GraphInvariant M Y ∧ ∀ u, 0 ≤ (inner ℂ u (Y u)).re :=
    ⟨X, hX, hE⟩
  unfold forwardGraph
  rw [dite_eq_left hex]
  apply ContinuousLinearMap.ext
  intro u
  let z := fun t => Graphs.flow M t (u, X u)
  have hd (t : ℝ) : HasDerivAt z (M (z t)) t := Graphs.derivFlow M t _
  have hc : ContinuousOn z (Ici 0) :=
    (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).continuousOn
  have hz : Tendsto z atTop (𝓝 0) := Graphs.positiveGraphStable (by linarith) hM hX hE u
  have h := RegGraphUnique.proof U K M hex.choose hK hM hex.choose_spec.1 hex.choose_spec.2
    z hc (fun t _ => hd t) hz 0 le_rfl
  change (Graphs.flow M 0 (u, X u)).2 = hex.choose (Graphs.flow M 0 (u, X u)).1 at h
  rw [Graphs.flow_zero] at h
  exact h.symm

public theorem inverse_from_pair {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    {X Y : U →L[ℂ] U} (h : ∀ u, Y (X u) = u ∧ X (Y u) = u) : X.inverse = Y :=
  inverse_eq (ContinuousLinearMap.ext fun u => (h u).2) (ContinuousLinearMap.ext fun u => (h u).1)

variable {d m : ℕ} (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))

public theorem ballFlux_eq_of_graph {R : ℕ} {n : Point d} {S : Finset (PhaseMode d)}
    (hS : activeModes R n = S)
    (X : ModeArray S (PhaseVec (Fin m)) →L[ℂ] ModeArray S (PhaseVec (Fin m)))
    (hX : forwardGraph (ballOps L R S n).generator = X) :
    ballFlux L R n = (arrayExtend S _).comp (X.comp (arrayRestrict S _)) := by
  subst S
  rw [ballFlux, hX]

public theorem ballGradient_eq_of_graph {R : ℕ} {n : Point d} {S : Finset (PhaseMode d)}
    (hS : activeModes R n = S)
    (X' : ModeArray S (PhaseVec (Fin m)) →L[ℂ] ModeArray S (PhaseVec (Fin m)))
    (hX' : (forwardGraph (ballOps L R S n).generator).inverse = X') :
    let B := modeBall d R
    let T := (ballOps L R S n).tangent
    ballGradient L R n = (arrayExtend B _).comp
      ((T.comp (X'.comp (ContinuousLinearMap.adjoint T))).comp (arrayRestrict B _)) := by
  subst S
  simp only [ballGradient, hX', comp_assoc]

public theorem forwardGraph_eq_ball {R : ℕ} {S : Finset (PhaseMode d)} {n : Point d}
    {ell M : ℝ} (hL : PhaseAccretive ell M L) (hell : 0 < ell) (hn : ‖n‖ = 1)
    (hS : S ⊆ modeBall d R) (hfreq : ∀ k ∈ S, project n (phaseFreq k) ≠ 0)
    {X : ModeArray S (PhaseVec (Fin m)) →L[ℂ] ModeArray S (PhaseVec (Fin m))}
    (hX : GraphInvariant (ballOps L R S n).generator X) (hE : ∀ u, 0 ≤ (inner ℂ u (X u)).re) :
    forwardGraph (ballOps L R S n).generator = X := by
  let f := fun k : PhaseMode d => ‖project n (phaseFreq k)‖⁻¹
  obtain ⟨B, hB⟩ := (S.finite_toSet.image f).bddAbove
  let K := max 2 (max (4 * Real.pi * R) (max M (max ell⁻¹ B)))
  have hK : 2 ≤ K := le_max_left _ _
  have hk : max (4 * Real.pi * R) (max M (max ell⁻¹ B)) ≤ K := le_max_right _ _
  have hK' : max M (max ell⁻¹ B) ≤ K := (le_max_right _ _).trans hk
  have hK'' : max ell⁻¹ B ≤ K := (le_max_right _ _).trans hK'
  have hKL : K⁻¹ ≤ ell := (inv_le_comm₀ (by linarith) hell).2 ((le_max_left _ _).trans hK'')
  have hlayer := ball_layer L R S n hn hS ((le_max_left _ _).trans hk)
    ((le_max_left _ _).trans hK') hKL hL
  have ha : (ballOps L R S n).Active K := by
    apply ball_active L R S n hS
    intro k hk
    have hf : f k ≤ K := (hB ⟨k, hk, rfl⟩).trans ((le_max_right _ _).trans hK'')
    exact (inv_le_comm₀ (by linarith) (norm_pos_iff.mpr (hfreq k hk))).2 hf
  obtain ⟨c, hc, hD⟩ := RegLayerDissipative.proof
  have hpow : 2 ≤ K ^ c := hK.trans (le_self_pow₀ (by linarith) (by omega))
  exact forwardGraph_eq hpow (hD _ _ _ _ K hK hlayer ha) hX hE

end BoundaryLayers.Ball
