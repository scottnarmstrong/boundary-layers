/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Tail
import all BoundaryLayers.Proofs.Regularity.Symbol.Main
import BoundaryLayers.Proofs.Regularity.Layer.Energy
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Sequences

/-! The matrix `Λ` of the paper is continuous in the coefficient and the frequency together. -/

open Filter Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem continuous_normalMap : Continuous (fun ξ : Point d => normalMap (m := m) ξ) := by
  let f : Point d →ₗ[ℝ] (PhaseVec (Fin m) →L[ℂ] PhaseGrad d m) :=
    { toFun := fun ξ => normalMap ξ
      map_add' := fun x y => by
        ext u a
        change (((x + y) a.1 : ℝ) : ℂ) * u a.2 = (x a.1 : ℂ) * u a.2 + (y a.1 : ℂ) * u a.2
        rw [PiLp.add_apply, Complex.ofReal_add, add_mul]
      map_smul' := fun c x => by
        ext u a
        change (((c • x) a.1 : ℝ) : ℂ) * u a.2 = c • ((x a.1 : ℂ) * u a.2)
        rw [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul, mul_assoc] }
  exact f.continuous_of_finiteDimensional

private theorem tendsto_oneMode_generator (T : PhaseGrad d m →L[ℂ] PhaseGrad d m) (n ξ : Point d)
    (h : (oneMode T n ξ).block.IsInvertible) :
    Tendsto (fun p : (PhaseGrad d m →L[ℂ] PhaseGrad d m) × Point d => (oneMode p.1 n p.2).generator)
      (𝓝 (T, ξ)) (𝓝 (oneMode T n ξ).generator) := by
  let ν : PhaseVec (Fin m) →L[ℂ] PhaseGrad d m := normalMap n
  let τ : (PhaseGrad d m →L[ℂ] PhaseGrad d m) × Point d → PhaseVec (Fin m) →L[ℂ] PhaseGrad d m :=
    fun p => Complex.I • normalMap p.2
  have hτ : Continuous τ := (continuous_normalMap.comp continuous_snd).const_smul Complex.I
  have hτ' : Continuous (fun p => ContinuousLinearMap.adjoint (τ p)) :=
    ContinuousLinearMap.adjoint.continuous.comp hτ
  have hblock : Continuous (fun p : (PhaseGrad d m →L[ℂ] PhaseGrad d m) × Point d =>
      (ContinuousLinearMap.adjoint ν).comp (p.1.comp ν)) :=
    continuous_const.clm_comp (continuous_fst.clm_comp continuous_const)
  have hinv : ContinuousAt (fun p : (PhaseGrad d m →L[ℂ] PhaseGrad d m) × Point d =>
      ContinuousLinearMap.inverse ((ContinuousLinearMap.adjoint ν).comp (p.1.comp ν))) (T, ξ) := by
    obtain ⟨e, he⟩ := h
    have hc := (contDiffAt_map_inverse (𝕜 := ℂ) (n := 0) e).continuousAt
    rw [he] at hc
    exact ContinuousAt.comp (g := ContinuousLinearMap.inverse)
      (f := fun p : (PhaseGrad d m →L[ℂ] PhaseGrad d m) × Point d =>
        (ContinuousLinearMap.adjoint ν).comp (p.1.comp ν)) hc hblock.continuousAt
  have hN : Continuous (fun p : (PhaseGrad d m →L[ℂ] PhaseGrad d m) × Point d =>
      ((ContinuousLinearMap.adjoint ν).comp (p.1.comp (τ p))).comp
          (ContinuousLinearMap.fst ℂ (PhaseVec (Fin m)) (PhaseVec (Fin m))) -
        (ContinuousLinearMap.id ℂ (PhaseVec (Fin m))).comp
          (ContinuousLinearMap.snd ℂ (PhaseVec (Fin m)) (PhaseVec (Fin m)))) :=
    ((continuous_const.clm_comp (continuous_fst.clm_comp hτ)).clm_comp continuous_const).sub
      continuous_const
  have hslope : ContinuousAt (fun p => (oneMode p.1 n p.2).slope) (T, ξ) :=
    hinv.clm_comp hN.continuousAt
  have hgrad : ContinuousAt (fun p : (PhaseGrad d m →L[ℂ] PhaseGrad d m) × Point d =>
      (τ p).comp (ContinuousLinearMap.fst ℂ (PhaseVec (Fin m)) (PhaseVec (Fin m))) -
        ν.comp (oneMode p.1 n p.2).slope) (T, ξ) :=
    (hτ.continuousAt.clm_comp continuousAt_const).sub (continuousAt_const.clm_comp hslope)
  have hflux : ContinuousAt (fun p => (oneMode p.1 n p.2).flux) (T, ξ) :=
    continuousAt_fst.clm_comp hgrad
  have h1 : ContinuousAt (fun p : (PhaseGrad d m →L[ℂ] PhaseGrad d m) × Point d =>
      (0 : PhaseVec (Fin m) →L[ℂ] PhaseVec (Fin m)).comp
          (ContinuousLinearMap.fst ℂ (PhaseVec (Fin m)) (PhaseVec (Fin m))) +
        (ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℂ (PhaseVec (Fin m)))).comp
          (oneMode p.1 n p.2).slope) (T, ξ) :=
    continuousAt_const.add (continuousAt_const.clm_comp hslope)
  have h2 : ContinuousAt (fun p : (PhaseGrad d m →L[ℂ] PhaseGrad d m) × Point d =>
      (0 : PhaseVec (Fin m) →L[ℂ] PhaseVec (Fin m)).comp
          (ContinuousLinearMap.snd ℂ (PhaseVec (Fin m)) (PhaseVec (Fin m))) -
        (ContinuousLinearMap.adjoint (τ p)).comp (oneMode p.1 n p.2).flux) (T, ξ) :=
    continuousAt_const.sub (hτ'.continuousAt.clm_comp hflux)
  exact ((ContinuousLinearMap.prodₗᵢ ℂ).continuous.tendsto _).comp (h1.prodMk_nhds h2)

/-- The Dirichlet-to-Neumann matrix is a continuous function of the coefficient and the frequency together. -/
public theorem symbol_continuousOn_prod (ell M : ℝ) (hell : 0 < ell) (n : Point d) (hn : ‖n‖ = 1) :
    ContinuousOn (fun p : (PhaseGrad d m →L[ℂ] PhaseGrad d m) × Point d => symbol p.1 n p.2)
      {p | PhaseAccretive ell M p.1 ∧ ‖p.2‖ = 1 ∧ inner ℝ n p.2 = 0} := by
  rintro ⟨T, ξ⟩ ⟨hT, hξ, hnξ⟩
  rw [ContinuousWithinAt, tendsto_iff_seq_tendsto]
  intro x hx
  obtain ⟨hx1, hx2⟩ := tendsto_nhdsWithin_iff.mp hx
  obtain ⟨j, hj, hdis⟩ := RegLayerDissipative.proof
  obtain ⟨c, hgood⟩ := RegSymbolProof.good_graph
  set K : ℝ := 2 + |M| + ell⁻¹ with hKdef
  have hi : 0 < ell⁻¹ := inv_pos.mpr hell
  have hK : 2 ≤ K := by linarith [abs_nonneg M]
  have hM : M ≤ K := by linarith [le_abs_self M]
  have hl : ell⁻¹ ≤ K := by linarith [abs_nonneg M]
  have hK0 : 0 < K := by linarith
  have hKj : 2 ≤ K ^ j := hK.trans (le_self_pow₀ (by linarith) (by omega))
  set B : ℝ := (K ^ j) ^ c with hBdef
  have hB : 0 < B := by positivity
  have hdata : ∀ (S : PhaseGrad d m →L[ℂ] PhaseGrad d m) (η : Point d), PhaseAccretive ell M S → ‖η‖ = 1 →
      inner ℝ n η = 0 →
      (oneMode S n η).IsLayer K ∧ GraphDissipative (K ^ j)⁻¹ (K ^ j) (oneMode S n η).generator := by
    intro S η hS hη hnη
    obtain ⟨h1, h2⟩ := RegSymbolProof.isLayer S n η hell hS hn hη hnη hK hM hl
    exact ⟨h1, hdis _ _ _ _ K hK h1 h2⟩
  have hG := fun (S : PhaseGrad d m →L[ℂ] PhaseGrad d m) (η : Point d) (hS : PhaseAccretive ell M S)
    (hη : ‖η‖ = 1) (hnη : inner ℝ n η = 0) => hgood _ (K ^ j) _ hKj (hdata S η hS hη hnη).2
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have : ProperSpace (PhaseVec (Fin m) →L[ℂ] PhaseVec (Fin m)) := FiniteDimensional.proper ℂ _
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hns.eventually hx2)
  have hmem (i : ℕ) := hN (i + N) (Nat.le_add_left _ _)
  obtain ⟨Z, _, φ, hφ, hZ⟩ := tendsto_subseq_of_bounded
    (Metric.isBounded_closedBall (x := (0 : PhaseVec (Fin m) →L[ℂ] PhaseVec (Fin m))) (r := B))
    (x := fun i => symbol (x (ns (i + N))).1 n (x (ns (i + N))).2)
    (fun i => mem_closedBall_zero_iff.mpr
      (hG _ _ (hmem i).1 (hmem i).2.1 (hmem i).2.2).1.norm_le)
  refine ⟨fun i => φ i + N, ?_⟩
  have hxs : Tendsto (fun i => x (ns (φ i + N))) atTop (𝓝 (T, ξ)) :=
    hx1.comp (hns.comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop))
  have hblock : (oneMode T n ξ).block.IsInvertible := by
    obtain ⟨e, he⟩ := RegLayer.exists_block_equiv (hdata T ξ hT hξ hnξ).1 hK0
    exact ⟨e, he⟩
  have hgen : Tendsto (fun i => (oneMode (x (ns (φ i + N))).1 n (x (ns (φ i + N))).2).generator) atTop
      (𝓝 (oneMode T n ξ).generator) := (tendsto_oneMode_generator T n ξ hblock).comp hxs
  have happ : ∀ u, Tendsto (fun i => symbol (x (ns (φ i + N))).1 n (x (ns (φ i + N))).2 u) atTop (𝓝 (Z u)) :=
    fun u => ((ContinuousLinearMap.apply ℂ _ u).continuous.tendsto Z).comp hZ
  have hZinv : GraphInvariant (oneMode T n ξ).generator Z := by
    intro u
    have hp : Tendsto (fun i => (oneMode (x (ns (φ i + N))).1 n (x (ns (φ i + N))).2).generator
        (u, symbol (x (ns (φ i + N))).1 n (x (ns (φ i + N))).2 u)) atTop
        (𝓝 ((oneMode T n ξ).generator (u, Z u))) :=
      (isBoundedBilinearMap_apply.continuous.tendsto _).comp
      (hgen.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (happ u)))
    have h3 := (isBoundedBilinearMap_apply.continuous.tendsto _).comp (hZ.prodMk_nhds hp.fst_nhds)
    exact tendsto_nhds_unique
      (hp.snd_nhds.congr fun i =>
        (hG _ _ (hmem (φ i)).1 (hmem (φ i)).2.1 (hmem (φ i)).2.2).1.invariant u) h3
  have hZpos : ∀ u, 0 ≤ (inner ℂ u (Z u)).re := by
    intro u
    refine ge_of_tendsto' ((Complex.continuous_re.tendsto _).comp
      (tendsto_const_nhds.inner (happ u))) fun i => ?_
    exact (by positivity : 0 ≤ B⁻¹ * ‖u‖ ^ 2).trans
      ((hG _ _ (hmem (φ i)).1 (hmem (φ i)).2.1 (hmem (φ i)).2.2).1.coercive u)
  change Tendsto _ atTop (𝓝 (symbol T n ξ))
  rw [← show Z = symbol T n ξ from (hG T ξ hT hξ hnξ).2 Z hZinv hZpos]
  exact hZ

/-- The Dirichlet-to-Neumann matrix is a continuous function of the unit tangential frequency. -/
public theorem symbol_continuousOn (ell M : ℝ) (hell : 0 < ell) (T : PhaseGrad d m →L[ℂ] PhaseGrad d m)
    (hT : PhaseAccretive ell M T) (n : Point d) (hn : ‖n‖ = 1) :
    ContinuousOn (fun ξ => symbol T n ξ) {ξ : Point d | ‖ξ‖ = 1 ∧ inner ℝ n ξ = 0} :=
  (symbol_continuousOn_prod ell M hell n hn).comp (f := fun ξ => (T, ξ))
    (Continuous.prodMk_right T).continuousOn fun _ h => ⟨hT, h⟩

/-- The inverse of the Dirichlet-to-Neumann matrix is a continuous function of the unit tangential frequency. -/
public theorem inverse_symbol_continuousOn (ell M : ℝ) (hell : 0 < ell)
    (T : PhaseGrad d m →L[ℂ] PhaseGrad d m) (hT : PhaseAccretive ell M T) (n : Point d) (hn : ‖n‖ = 1) :
    ContinuousOn (fun ξ => ContinuousLinearMap.inverse (symbol T n ξ))
      {ξ : Point d | ‖ξ‖ = 1 ∧ inner ℝ n ξ = 0} := by
  intro ξ hξ
  obtain ⟨j, hj, hdis⟩ := RegLayerDissipative.proof
  obtain ⟨c, hgood⟩ := RegSymbolProof.good_graph
  set K : ℝ := 2 + |M| + ell⁻¹ with hKdef
  have hi : 0 < ell⁻¹ := inv_pos.mpr hell
  have hK : 2 ≤ K := by linarith [abs_nonneg M]
  obtain ⟨h1, h2⟩ := RegSymbolProof.isLayer T n ξ hell hT hn hξ.1 hξ.2 hK
    (by linarith [le_abs_self M]) (by linarith [abs_nonneg M])
  have h := (hgood _ (K ^ j) _ (hK.trans (le_self_pow₀ (by linarith) (by omega)))
    (hdis _ _ _ _ K hK h1 h2)).1
  obtain ⟨e, he⟩ := h.invertible
  have hc := (contDiffAt_map_inverse (𝕜 := ℂ) (n := 0) e).continuousAt
  rw [he] at hc
  exact hc.tendsto.comp (symbol_continuousOn ell M hell T hT n hn ξ hξ)

end BoundaryLayers
