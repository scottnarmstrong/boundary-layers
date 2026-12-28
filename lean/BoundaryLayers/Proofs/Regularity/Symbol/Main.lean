/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Tail
import BoundaryLayers.Proofs.Regularity.Layer.Energy
import BoundaryLayers.Proofs.Regularity.Graphs.Energy
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Sequences

/-! The Dirichlet-to-Neumann matrix of a constant coefficient for one frequency (the matrix `Λ` of the paper). -/

open Filter Topology

noncomputable section

namespace BoundaryLayers.RegSymbolProof

section Graph

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]

private theorem hasDerivAt_flow (g : U →L[ℂ] U) (u : U) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((s : ℂ) • g) u)
      (g (NormedSpace.exp ((t : ℂ) • g) u)) t := by
  have : CompleteSpace U := FiniteDimensional.complete ℂ U
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) g t
  have h' := ((ContinuousLinearMap.apply ℂ U u).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h
  simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.apply_apply,
    mul_apply_eq_comp, ContinuousLinearMap.comp_apply, Complex.coe_smul] using h'

/-- The properties of an invariant graph with nonnegative energy of a dissipative evolution. -/
private structure Good (B : ℝ) (M : U × U →L[ℂ] U × U) (X : U →L[ℂ] U) : Prop where
  invariant : GraphInvariant M X
  coercive : ∀ u, B⁻¹ * ‖u‖ ^ 2 ≤ (inner ℂ u (X u)).re
  norm_le : ‖X‖ ≤ B
  inverse_le : ‖ContinuousLinearMap.inverse X‖ ≤ B
  invertible : X.IsInvertible
  flow : ∀ u, ∃ z : ℝ → U × U, z 0 = (u, X u) ∧ (∀ t, (z t).2 = X (z t).1) ∧
    (∀ t, HasDerivAt z (M (z t)) t) ∧ Tendsto z atTop (𝓝 0)

private theorem good_graph : ∃ c : ℕ, ∀ (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [FiniteDimensional ℂ U] (K : ℝ) (M : U × U →L[ℂ] U × U), 2 ≤ K → GraphDissipative K⁻¹ K M →
    Good (K ^ c) M (forwardGraph M) ∧
      ∀ Z : U →L[ℂ] U, GraphInvariant M Z → (∀ u, 0 ≤ (inner ℂ u (Z u)).re) → Z = forwardGraph M := by
  obtain ⟨c, hsplit⟩ := RegGraphSplit.proof
  refine ⟨c, fun U _ _ _ K M hK hD => ?_⟩
  have : CompleteSpace U := FiniteDimensional.complete ℂ U
  obtain ⟨X, X', _, _, _, hX, _, hInv, hnX, hnX', _, _, _, hPos, hExp⟩ := hsplit U K M hK hD
  have hK0 : 0 < K := by linarith
  have hflow : ∀ u, ∃ z : ℝ → U × U, z 0 = (u, X u) ∧ (∀ t, (z t).2 = X (z t).1) ∧
      (∀ t, HasDerivAt z (M (z t)) t) ∧ Tendsto z atTop (𝓝 0) := by
    intro u
    let g := graphGenerator M X
    let f : ℝ → U := fun t => NormedSpace.exp ((t : ℂ) • g) u
    refine ⟨fun t => (f t, X (f t)), by simp [f], fun _ => rfl, fun t => ?_, ?_⟩
    · have hf : HasDerivAt f (g (f t)) t := hasDerivAt_flow g u t
      have h2 := hf.prodMk ((X.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hf)
      change HasDerivAt (fun t => (f t, X (f t))) ((M (f t, X (f t))).1, X (M (f t, X (f t))).1) t at h2
      rwa [← hX (f t)] at h2
    · have hf0 : Tendsto f atTop (𝓝 0) := by
        apply squeeze_zero_norm' (a := fun t => (K ^ c * Real.exp (-(t / K ^ c))) * ‖u‖)
        · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hExp t ht).1 (norm_nonneg _))
        · have hlim := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
            (tendsto_id.atTop_div_const (by positivity : 0 < K ^ c)))
          simpa only [Function.comp_def, id_eq, mul_zero, zero_mul] using
            (hlim.const_mul (K ^ c)).mul_const ‖u‖
      simpa only [map_zero, Prod.zero_eq_mk, Function.comp_def] using
        hf0.prodMk_nhds ((X.continuous.tendsto 0).comp hf0)
  have huniq : ∀ Z : U →L[ℂ] U, GraphInvariant M Z → (∀ u, 0 ≤ (inner ℂ u (Z u)).re) → Z = X := by
    intro Z hZ hZ0
    ext u : 1
    obtain ⟨z, h0, hg, hd, hlim⟩ := hflow u
    have h := RegGraphUnique.proof U K M Z hK hD hZ hZ0 z
      (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).continuousOn
      (fun t _ => hd t) hlim 0 le_rfl
    rw [h0] at h
    exact h.symm
  have hex : ∃ Z : U →L[ℂ] U, GraphInvariant M Z ∧ ∀ u, 0 ≤ (inner ℂ u (Z u)).re :=
    ⟨X, hX, fun u => (by positivity : 0 ≤ (K ^ c)⁻¹ * ‖u‖ ^ 2).trans (hPos u).1⟩
  have hfw : forwardGraph M = X := by
    rw [forwardGraph, dite_eq_left hex]
    exact huniq _ hex.choose_spec.1 hex.choose_spec.2
  rw [hfw]
  have h1 : X.comp X' = ContinuousLinearMap.id ℂ U := ContinuousLinearMap.ext fun u => (hInv u).2.1
  have h2 : X'.comp X = ContinuousLinearMap.id ℂ U := ContinuousLinearMap.ext fun u => (hInv u).1
  refine ⟨⟨hX, fun u => (hPos u).1, hnX, ?_, ?_, hflow⟩, huniq⟩
  · rwa [ContinuousLinearMap.inverse_eq h1 h2]
  · exact ContinuousLinearMap.IsInvertible.of_inverse h1 h2

end Graph

variable {d m : ℕ}

private theorem norm_normalMap (n : Point d) (hn : ‖n‖ = 1) (w : PhaseVec (Fin m)) :
    ‖normalMap n w‖ = ‖w‖ := by
  change ‖phaseNormal n w‖ = ‖w‖
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h1 : ∑ i, (n i) ^ 2 = 1 := by
    have := EuclideanSpace.real_norm_sq_eq n
    rw [hn, one_pow] at this
    exact this.symm
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [phaseNormal, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [← Finset.sum_mul_sum, h1, one_mul]

private theorem inner_normalMap (n ξ : Point d) (h : inner ℝ n ξ = 0) (u v : PhaseVec (Fin m)) :
    inner ℂ (normalMap n u) (normalMap ξ v) = 0 := by
  change inner ℂ (phaseNormal n u) (phaseNormal ξ v) = 0
  have h' : ∑ i, (n i : ℂ) * (ξ i : ℂ) = 0 := by
    have : ∑ i, n i * ξ i = 0 := by
      rw [← h, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
    exact_mod_cast this
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  have : ∀ (i : Fin d) (α : Fin m), inner ℂ (phaseNormal n u (i, α)) (phaseNormal ξ v (i, α)) =
      ((n i : ℂ) * (ξ i : ℂ)) * inner ℂ (u α) (v α) := by
    intro i α
    simp only [phaseNormal, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  simp only [this]
  rw [← Finset.sum_mul_sum, h', zero_mul]

private theorem isLayer (T : PhaseGrad d m →L[ℂ] PhaseGrad d m) (n ξ : Point d) {ell M K : ℝ}
    (hell : 0 < ell) (hT : PhaseAccretive ell M T) (hn : ‖n‖ = 1) (hξ : ‖ξ‖ = 1) (h : inner ℝ n ξ = 0)
    (hK : 2 ≤ K) (hM : M ≤ K) (hl : ell⁻¹ ≤ K) :
    (oneMode T n ξ).IsLayer K ∧ (oneMode T n ξ).Active K := by
  have hK0 : 0 < K := by linarith
  have htan : ∀ u : PhaseVec (Fin m), ‖(oneMode T n ξ).tangent u‖ = ‖u‖ := by
    intro u
    change ‖Complex.I • normalMap ξ u‖ = ‖u‖
    rw [norm_smul, Complex.norm_I, one_mul, norm_normalMap ξ hξ]
  refine ⟨⟨norm_normalMap n hn, fun _ => rfl, ?_, ?_, ?_, ?_, hT.1.trans hM, ?_⟩, ?_⟩
  · intro w u
    change inner ℂ (normalMap n w) (Complex.I • normalMap ξ u) = 0
    rw [inner_smul_right, inner_normalMap n ξ h, mul_zero]
  · intro u v
    simp [oneMode]
  · change ‖(0 : PhaseVec (Fin m) →L[ℂ] PhaseVec (Fin m))‖ ≤ K
    rw [norm_zero]
    exact hK0.le
  · refine ContinuousLinearMap.opNorm_le_bound _ hK0.le fun u => ?_
    rw [htan]
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)
  · intro g
    exact (mul_le_mul_of_nonneg_right ((inv_le_comm₀ hK0 hell).mpr hl) (sq_nonneg _)).trans (hT.2 g)
  · intro u
    rw [htan]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by linarith))

private theorem accretive_adjoint {ell M : ℝ} {T : PhaseGrad d m →L[ℂ] PhaseGrad d m}
    (hT : PhaseAccretive ell M T) : PhaseAccretive ell M (ContinuousLinearMap.adjoint T) := by
  refine ⟨?_, fun x => ?_⟩
  · rw [LinearIsometryEquiv.norm_map]
    exact hT.1
  · rw [ContinuousLinearMap.adjoint_inner_right]
    exact (hT.2 x).trans_eq (inner_re_symm (𝕜 := ℂ) _ _)

/-- The bilinear identity behind `symbol (T*) = (symbol T)*`. -/
private theorem symplectic (T : PhaseGrad d m →L[ℂ] PhaseGrad d m) (n ξ : Point d) {K : ℝ} (hK : 2 ≤ K)
    (h1 : (oneMode T n ξ).IsLayer K) (h2 : (oneMode (ContinuousLinearMap.adjoint T) n ξ).IsLayer K)
    (z z' : PhaseVec (Fin m) × PhaseVec (Fin m)) :
    inner ℂ ((oneMode (ContinuousLinearMap.adjoint T) n ξ).generator z').1 z.2 +
        inner ℂ z'.1 ((oneMode T n ξ).generator z).2 -
      (inner ℂ ((oneMode (ContinuousLinearMap.adjoint T) n ξ).generator z').2 z.1 +
        inner ℂ z'.2 ((oneMode T n ξ).generator z).1) = 0 := by
  set o := oneMode T n ξ with ho
  set o' := oneMode (ContinuousLinearMap.adjoint T) n ξ with ho'
  have hflux : ContinuousLinearMap.adjoint o.normal (o.flux z) = z.2 :=
    (RegLayerIdentity.proof _ _ _ o K hK h1 z).1
  have hflux' : ContinuousLinearMap.adjoint o'.normal (o'.flux z') = z'.2 :=
    (RegLayerIdentity.proof _ _ _ o' K hK h2 z').1
  have hgen : ∀ (p : LayerOps (PhaseVec (Fin m)) (PhaseVec (Fin m)) (PhaseGrad d m)),
      p.phase = 0 → p.embed = ContinuousLinearMap.id ℂ _ → ∀ y,
      (p.generator y).1 = p.slope y ∧ (p.generator y).2 = -ContinuousLinearMap.adjoint p.tangent (p.flux y) := by
    intro p hp he y
    simp [LayerOps.generator, hp, he, ContinuousLinearMap.adjoint_id]
  rw [(hgen o rfl rfl z).1, (hgen o rfl rfl z).2, (hgen o' rfl rfl z').1, (hgen o' rfl rfl z').2]
  have hn : o'.normal = o.normal := rfl
  have ht : o'.tangent = o.tangent := rfl
  have key : ∀ (y : PhaseVec (Fin m) × PhaseVec (Fin m)),
      o.tangent y.1 = o.gradient y + o.normal (o.slope y) := by
    intro y
    simp [LayerOps.gradient]
  have key' : ∀ (y : PhaseVec (Fin m) × PhaseVec (Fin m)),
      o.tangent y.1 = o'.gradient y + o.normal (o'.slope y) := by
    intro y
    simp [LayerOps.gradient, hn, ht]
  have a1 : inner ℂ (o'.slope z') z.2 = inner ℂ (o.normal (o'.slope z')) (o.flux z) := by
    rw [← hflux, ContinuousLinearMap.adjoint_inner_right]
  have a2 : inner ℂ z'.2 (o.slope z) = inner ℂ (o'.flux z') (o.normal (o.slope z)) := by
    rw [← hflux', hn, ContinuousLinearMap.adjoint_inner_left]
  rw [inner_neg_right, inner_neg_left, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_left, a1, a2, ht, key' z', key z]
  have hT : inner ℂ (o'.gradient z') (o.flux z) = inner ℂ (o'.flux z') (o.gradient z) := by
    change inner ℂ (o'.gradient z') (T (o.gradient z)) =
      inner ℂ (ContinuousLinearMap.adjoint T (o'.gradient z')) (o.gradient z)
    rw [ContinuousLinearMap.adjoint_inner_left]
  rw [inner_add_left, inner_add_right, hT]
  ring

section Continuity

variable {U W G : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

private theorem continuousAt_slope {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (ν : W →L[ℂ] G) (N : (G →L[ℂ] G) → X →L[ℂ] W) (T : G →L[ℂ] G)
    (h : ((ContinuousLinearMap.adjoint ν).comp (T.comp ν)).IsInvertible) (hN : ContinuousAt N T) :
    ContinuousAt (fun S : G →L[ℂ] G =>
      (ContinuousLinearMap.inverse ((ContinuousLinearMap.adjoint ν).comp (S.comp ν))).comp (N S)) T := by
  have hblock : ContinuousAt (fun S : G →L[ℂ] G => (ContinuousLinearMap.adjoint ν).comp (S.comp ν)) T :=
    continuousAt_const.clm_comp (continuousAt_id.clm_comp continuousAt_const)
  obtain ⟨e, he⟩ := h
  have hc := (contDiffAt_map_inverse (𝕜 := ℂ) (n := 0) e).continuousAt
  rw [he] at hc
  exact (ContinuousAt.comp (g := ContinuousLinearMap.inverse)
    (f := fun S : G →L[ℂ] G => (ContinuousLinearMap.adjoint ν).comp (S.comp ν)) hc hblock).clm_comp hN

omit [CompleteSpace U] [CompleteSpace W] [CompleteSpace G] in
private theorem continuousAt_prod {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (ν : W →L[ℂ] G) (τ : U →L[ℂ] G) (P Q : X →L[ℂ] U) (J : W →L[ℂ] U) (τ' : G →L[ℂ] U)
    (y : X →L[ℂ] U) (s : (G →L[ℂ] G) → X →L[ℂ] W) (T : G →L[ℂ] G) (hs : ContinuousAt s T) :
    ContinuousAt (fun S : G →L[ℂ] G => ContinuousLinearMap.prod (P + J.comp (s S))
      (Q - τ'.comp (S.comp (τ.comp y - ν.comp (s S))))) T := by
  have h1 : ContinuousAt (fun S => P + J.comp (s S)) T :=
    continuousAt_const.add (continuousAt_const.clm_comp hs)
  have h2 : ContinuousAt (fun S : G →L[ℂ] G => τ.comp y - ν.comp (s S)) T :=
    continuousAt_const.sub (continuousAt_const.clm_comp hs)
  have h3 : ContinuousAt (fun S : G →L[ℂ] G => Q - τ'.comp (S.comp (τ.comp y - ν.comp (s S)))) T :=
    continuousAt_const.sub (continuousAt_const.clm_comp (continuousAt_id.clm_comp h2))
  exact ((ContinuousLinearMap.prodₗᵢ ℂ).continuous.tendsto _).comp (h1.prodMk_nhds h3)

private theorem continuousAt_generator (o : LayerOps U W G)
    (h : o.block.IsInvertible) :
    ContinuousAt (fun S => ({ o with coeff := S } : LayerOps U W G).generator) o.coeff := by
  have hs := continuousAt_slope o.normal (fun S : G →L[ℂ] G =>
      (((ContinuousLinearMap.adjoint o.normal).comp (S.comp o.tangent)).comp (ContinuousLinearMap.fst ℂ U U) -
        o.embed.comp (ContinuousLinearMap.snd ℂ U U))) o.coeff h
    (((continuousAt_const.clm_comp (continuousAt_id.clm_comp continuousAt_const)).clm_comp
      continuousAt_const).sub continuousAt_const)
  exact continuousAt_prod o.normal o.tangent (o.phase.comp (ContinuousLinearMap.fst ℂ U U))
    (o.phase.comp (ContinuousLinearMap.snd ℂ U U)) (ContinuousLinearMap.adjoint o.embed)
    (ContinuousLinearMap.adjoint o.tangent) (ContinuousLinearMap.fst ℂ U U) _ o.coeff hs

end Continuity

end BoundaryLayers.RegSymbolProof

namespace BoundaryLayers

open RegSymbolProof in
public theorem RegSymbol.proof : RegSymbol.Stmt := by
  intro d m ell M hell
  obtain ⟨j, hj, hdis⟩ := RegLayerDissipative.proof
  obtain ⟨c, hgood⟩ := good_graph
  set K : ℝ := 2 + |M| + ell⁻¹ with hKdef
  have hi : 0 < ell⁻¹ := inv_pos.mpr hell
  have hK : 2 ≤ K := by linarith [abs_nonneg M]
  have hM : M ≤ K := by linarith [le_abs_self M]
  have hl : ell⁻¹ ≤ K := by linarith [abs_nonneg M]
  have hK0 : 0 < K := by linarith
  have hKj : 2 ≤ K ^ j := hK.trans (le_self_pow₀ (by linarith) (by omega))
  set B : ℝ := (K ^ j) ^ c with hBdef
  have hB : 0 < B := by positivity
  refine ⟨B⁻¹, inv_pos.mpr hB, fun T n ξ hT hn hξ hnξ => ?_⟩
  have hdata : ∀ S : PhaseGrad d m →L[ℂ] PhaseGrad d m, PhaseAccretive ell M S →
      (oneMode S n ξ).IsLayer K ∧ GraphDissipative (K ^ j)⁻¹ (K ^ j) (oneMode S n ξ).generator := by
    intro S hS
    obtain ⟨h1, h2⟩ := isLayer S n ξ hell hS hn hξ hnξ hK hM hl
    exact ⟨h1, hdis _ _ _ _ K hK h1 h2⟩
  have hG : ∀ S : PhaseGrad d m →L[ℂ] PhaseGrad d m, PhaseAccretive ell M S →
      Good B (oneMode S n ξ).generator (symbol S n ξ) ∧
      ∀ Z : PhaseVec (Fin m) →L[ℂ] PhaseVec (Fin m), GraphInvariant (oneMode S n ξ).generator Z →
        (∀ u, 0 ≤ (inner ℂ u (Z u)).re) → Z = symbol S n ξ :=
    fun S hS => hgood _ (K ^ j) _ hKj (hdata S hS).2
  have h0 := (hG T hT).1
  refine ⟨h0.invariant, ?_, ?_, ?_, ?_, ?_⟩
  · exact h0.coercive
  · rw [inv_inv]; exact h0.norm_le
  · rw [inv_inv]; exact h0.inverse_le
  · have hT' := accretive_adjoint hT
    have h0' := (hG _ hT').1
    have hpair : ∀ u v, inner ℂ v (symbol T n ξ u) =
        inner ℂ (symbol (ContinuousLinearMap.adjoint T) n ξ v) u := by
      intro u v
      obtain ⟨z, hz0, hzg, hzd, hzl⟩ := h0.flow u
      obtain ⟨z', hz0', hzg', hzd', hzl'⟩ := h0'.flow v
      let f : ℝ → ℂ := fun t => inner ℂ (z' t).1 (z t).2 - inner ℂ (z' t).2 (z t).1
      have hd : ∀ t, HasDerivAt f 0 t := by
        intro t
        have h1 := ((ContinuousLinearMap.fst ℂ _ _).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hzd t)
        have h2 := ((ContinuousLinearMap.snd ℂ _ _).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hzd t)
        have h1' := ((ContinuousLinearMap.fst ℂ _ _).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hzd' t)
        have h2' := ((ContinuousLinearMap.snd ℂ _ _).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hzd' t)
        have h := (h1'.inner ℂ h2).sub (h2'.inner ℂ h1)
        have hs := symplectic T n ξ hK (hdata T hT).1 (hdata _ hT').1 (z t) (z' t)
        refine h.congr_deriv ?_
        rw [← hs]
        simp only [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars',
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
        ring
      have hconst : ∀ t, f t = f 0 := fun t =>
        is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
      have hlim : Tendsto f atTop (𝓝 0) := by
        have := ((hzl'.fst_nhds.inner (𝕜 := ℂ) hzl.snd_nhds).sub (hzl'.snd_nhds.inner (𝕜 := ℂ) hzl.fst_nhds))
        simpa only [Prod.fst_zero, Prod.snd_zero, inner_zero_left, sub_zero] using this
      have hf0 : f 0 = 0 :=
        tendsto_nhds_unique (tendsto_const_nhds.congr fun t => (hconst t).symm) hlim
      simp only [f, hz0, hz0'] at hf0
      exact sub_eq_zero.mp hf0
    rw [ContinuousLinearMap.eq_adjoint_iff]
    exact fun x y => (hpair y x).symm
  · intro T' hT' hlim
    have hcont : Tendsto (fun i => symbol (T' i) n ξ) atTop (𝓝 (symbol T n ξ)) := by
      refine tendsto_of_subseq_tendsto fun ns hns => ?_
      have : ProperSpace (PhaseVec (Fin m) →L[ℂ] PhaseVec (Fin m)) := FiniteDimensional.proper ℂ _
      obtain ⟨Z, _, φ, hφ, hZ⟩ := tendsto_subseq_of_bounded
        (Metric.isBounded_closedBall (x := (0 : PhaseVec (Fin m) →L[ℂ] PhaseVec (Fin m))) (r := B))
        (x := fun i => symbol (T' (ns i)) n ξ)
        (fun i => mem_closedBall_zero_iff.mpr (hG _ (hT' _)).1.norm_le)
      refine ⟨φ, ?_⟩
      have hTs : Tendsto (fun i => T' (ns (φ i))) atTop (𝓝 T) :=
        hlim.comp (hns.comp hφ.tendsto_atTop)
      have hblock : (oneMode T n ξ).block.IsInvertible := by
        obtain ⟨e, he⟩ := RegLayer.exists_block_equiv (hdata T hT).1 hK0
        exact ⟨e, he⟩
      have hgen : Tendsto (fun i => (oneMode (T' (ns (φ i))) n ξ).generator) atTop
          (𝓝 (oneMode T n ξ).generator) :=
        (continuousAt_generator (oneMode T n ξ) hblock).tendsto.comp hTs
      have happ : ∀ u, Tendsto (fun i => symbol (T' (ns (φ i))) n ξ u) atTop (𝓝 (Z u)) := fun u =>
        ((ContinuousLinearMap.apply ℂ _ u).continuous.tendsto Z).comp hZ
      have hZinv : GraphInvariant (oneMode T n ξ).generator Z := by
        intro u
        have hp : Tendsto (fun i => (oneMode (T' (ns (φ i))) n ξ).generator
            (u, symbol (T' (ns (φ i))) n ξ u)) atTop (𝓝 ((oneMode T n ξ).generator (u, Z u))) :=
          (isBoundedBilinearMap_apply.continuous.tendsto _).comp
            (hgen.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (happ u)))
        have h3 := (isBoundedBilinearMap_apply.continuous.tendsto _).comp (hZ.prodMk_nhds hp.fst_nhds)
        exact tendsto_nhds_unique
          (hp.snd_nhds.congr fun i => (hG _ (hT' _)).1.invariant u) h3
      have hZpos : ∀ u, 0 ≤ (inner ℂ u (Z u)).re := by
        intro u
        refine ge_of_tendsto' ((Complex.continuous_re.tendsto _).comp
          (tendsto_const_nhds.inner (happ u))) fun i => ?_
        exact (by positivity : 0 ≤ B⁻¹ * ‖u‖ ^ 2).trans ((hG _ (hT' _)).1.coercive u)
      rw [← (hG T hT).2 Z hZinv hZpos]
      exact hZ
    refine ⟨hcont, ?_⟩
    obtain ⟨e, he⟩ := h0.invertible
    have hc := (contDiffAt_map_inverse (𝕜 := ℂ) (n := 0) e).continuousAt
    rw [he] at hc
    exact hc.tendsto.comp hcont

end BoundaryLayers
