/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Tail
public import BoundaryLayers.Proofs.Regularity.BallSlope.Modes
import BoundaryLayers.Proofs.Regularity.Ball.Layer
import BoundaryLayers.Proofs.Regularity.BallSlope.Geometry
import BoundaryLayers.Proofs.Regularity.BallSlope.Decay
public import BoundaryLayers.Proofs.Regularity.Layer.Energy
import all BoundaryLayers.Proofs.Regularity.Layer.Energy
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Green's identity for finite layers with different normals. -/

open ContinuousLinearMap Filter MeasureTheory Set
open scoped Topology

namespace BoundaryLayers.ConeGreen

variable {U W G : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] [FiniteDimensional ℂ W]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- The phase derivative before projection onto the tangent space. -/
@[expose] public noncomputable def fullPhase (o : LayerOps U W G) : U →L[ℂ] G :=
  o.tangent + o.normal.comp (o.embed.comp o.phase)

/-- Depth derivative in the coordinates in which the coefficient is fixed. -/
@[expose] public noncomputable def fixedDepth (o : LayerOps U W G) (z : U × U) : W :=
  o.slope z + o.embed (o.phase z.1)

omit [CompleteSpace U] [FiniteDimensional ℂ W] in
private theorem gradient_eq (o : LayerOps U W G) (z : U × U) :
    o.gradient z = fullPhase o z.1 - o.normal (fixedDepth o z) := by
  change o.tangent z.1 - o.normal (o.slope z) = _
  simp only [fullPhase, fixedDepth, add_apply, comp_apply, map_add]
  abel

private theorem mixed_derivative {o p : LayerOps U W G} {K J : ℝ}
    (ho : o.IsLayer K) (hp : p.IsLayer J) (hK : 0 < K) (hJ : 0 < J)
    (he : p.embed = o.embed) (ht : fullPhase p = fullPhase o)
    (hc : p.coeff = ContinuousLinearMap.adjoint o.coeff) (z w : U × U) :
    (inner ℂ (p.generator w).1 z.2 + inner ℂ w.1 (o.generator z).2) -
      (inner ℂ (p.generator w).2 z.1 + inner ℂ w.2 (o.generator z).1) =
    inner ℂ ((o.normal - p.normal) (fixedDepth p w)) (o.flux z) +
      inner ℂ (p.flux w) ((o.normal - p.normal) (fixedDepth o z)) := by
  have hflux : inner ℂ (p.gradient w) (o.flux z) = inner ℂ (p.flux w) (o.gradient z) := by
    change inner ℂ (p.gradient w) (o.coeff (o.gradient z)) =
      inner ℂ (p.coeff (p.gradient w)) (o.gradient z)
    rw [hc, adjoint_inner_left]
  have hn := RegLayer.adjoint_normal_flux ho hK z
  have hp' := RegLayer.adjoint_normal_flux hp hJ w
  have hmid :
      (inner ℂ (p.generator w).1 z.2 + inner ℂ w.1 (o.generator z).2) -
        (inner ℂ (p.generator w).2 z.1 + inner ℂ w.2 (o.generator z).1) =
      -inner ℂ (fullPhase o w.1 - o.normal (fixedDepth p w)) (o.flux z) +
        inner ℂ (p.flux w) (fullPhase p z.1 - p.normal (fixedDepth o z)) := by
    change (inner ℂ (p.phase w.1 + ContinuousLinearMap.adjoint p.embed (p.slope w)) z.2 +
        inner ℂ w.1 (o.phase z.2 - ContinuousLinearMap.adjoint o.tangent (o.flux z))) -
      (inner ℂ (p.phase w.2 - ContinuousLinearMap.adjoint p.tangent (p.flux w)) z.1 +
        inner ℂ w.2 (o.phase z.1 + ContinuousLinearMap.adjoint o.embed (o.slope z))) = _
    simp only [fullPhase, fixedDepth, add_apply, comp_apply, map_add,
      inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      adjoint_inner_right, adjoint_inner_left]
    rw [← adjoint_inner_right o.normal, ← adjoint_inner_right o.normal,
      ← adjoint_inner_right o.normal, hn, ← adjoint_inner_left p.normal,
      ← adjoint_inner_left p.normal, ← adjoint_inner_left p.normal, hp']
    rw [he]
    let e : U →ₗᵢ[ℂ] W := ⟨o.embed.toLinearMap, ho.embed_norm⟩
    have hinner (u v : U) : inner ℂ (o.embed u) (o.embed v) = inner ℂ u v :=
      e.inner_map_map u v
    simp only [hinner]
    linear_combination ho.skew w.1 z.2 - hp.skew w.2 z.1
  rw [gradient_eq p w, gradient_eq o z, ht] at hflux
  rw [hmid, ht]
  simp only [sub_apply, inner_sub_left, inner_sub_right] at hflux ⊢
  linear_combination -hflux

/-- The depth integrand for the mixed trace pairing. -/
@[expose] public noncomputable def mixedIntegrand (o p : LayerOps U W G) (B : W →L[ℂ] G)
    (z w : U × U) : ℂ :=
  inner ℂ (B (fixedDepth p w)) (o.flux z) + inner ℂ (p.flux w) (B (fixedDepth o z))

/-- The fixed-phase depth derivative as a continuous linear map on the finite state space. -/
@[expose] public noncomputable def fixedDepthMap (o : LayerOps U W G) : U × U →L[ℂ] W :=
  o.slope + o.embed.comp (o.phase.comp (ContinuousLinearMap.fst ℂ U U))

omit [CompleteSpace U] [FiniteDimensional ℂ W] in
public theorem mixedIntegrand_norm_le (o p : LayerOps U W G) (B : W →L[ℂ] G) (z w : U × U) :
    ‖mixedIntegrand o p B z w‖ ≤
      (‖B‖ * ‖fixedDepthMap p‖ * ‖o.flux‖ + ‖B‖ * ‖p.flux‖ * ‖fixedDepthMap o‖) * (‖z‖ * ‖w‖) := by
  have hW := (B.le_opNorm (fixedDepth p w)).trans
    (mul_le_mul_of_nonneg_left ((fixedDepthMap p).le_opNorm w) (norm_nonneg B))
  have hZ := (B.le_opNorm (fixedDepth o z)).trans
    (mul_le_mul_of_nonneg_left ((fixedDepthMap o).le_opNorm z) (norm_nonneg B))
  exact ((norm_add_le _ _).trans (add_le_add
    ((norm_inner_le_norm _ _).trans (mul_le_mul hW (o.flux.le_opNorm z) (norm_nonneg _) (by positivity)))
    ((norm_inner_le_norm _ _).trans (mul_le_mul (p.flux.le_opNorm w) hZ (norm_nonneg _) (by positivity))))).trans_eq
      (by ring)

private theorem applyLimit {X E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {l : Filter X} {f : X → E →L[ℂ] F} {g : X → E}
    {f₀ : E →L[ℂ] F} {g₀ : E} (hf : Tendsto f l (𝓝 f₀)) (hg : Tendsto g l (𝓝 g₀)) :
    Tendsto (fun x => f x (g x)) l (𝓝 (f₀ g₀)) :=
  ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := E) (F := F)).continuous.tendsto
    (f₀, g₀)).comp (hf.prodMk_nhds hg)

omit [CompleteSpace U] [FiniteDimensional ℂ W] in
/-- Continuity of the depth integrand follows from that of the flux and derivative arrays. -/
public theorem tendsto_mixedIntegrand {X : Type*} {l : Filter X}
    {o p : X → LayerOps U W G} {o₀ p₀ : LayerOps U W G}
    {B : X → W →L[ℂ] G} {B₀ : W →L[ℂ] G}
    {z w : X → U × U} {z₀ w₀ : U × U}
    (hB : Tendsto B l (𝓝 B₀))
    (hzo : Tendsto z l (𝓝 z₀)) (hwp : Tendsto w l (𝓝 w₀))
    (hD : Tendsto (fun x => fixedDepthMap (o x)) l (𝓝 (fixedDepthMap o₀)))
    (hD' : Tendsto (fun x => fixedDepthMap (p x)) l (𝓝 (fixedDepthMap p₀)))
    (hQ : Tendsto (fun x => (o x).flux) l (𝓝 o₀.flux))
    (hQ' : Tendsto (fun x => (p x).flux) l (𝓝 p₀.flux)) :
    Tendsto (fun x => mixedIntegrand (o x) (p x) (B x) (z x) (w x)) l
      (𝓝 (mixedIntegrand o₀ p₀ B₀ z₀ w₀)) := by
  have h₁ := applyLimit hB (applyLimit hD' hwp)
  have h₂ := applyLimit hQ hzo
  have h₃ := applyLimit hQ' hwp
  have h₄ := applyLimit hB (applyLimit hD hzo)
  exact (h₁.inner (𝕜 := ℂ) h₂).add (h₃.inner (𝕜 := ℂ) h₄)


/-- The difference of the two boundary pairings is the negative integral of their depth derivative. -/
public theorem mixed_flow {o p : LayerOps U W G} {K J : ℝ}
    (ho : o.IsLayer K) (hp : p.IsLayer J) (hK : 0 < K) (hJ : 0 < J)
    (he : p.embed = o.embed) (ht : fullPhase p = fullPhase o)
    (hc : p.coeff = ContinuousLinearMap.adjoint o.coeff) {z w : ℝ → U × U}
    (hz : ∀ t, HasDerivAt z (o.generator (z t)) t)
    (hw : ∀ t, HasDerivAt w (p.generator (w t)) t)
    (hi : IntegrableOn (fun t => mixedIntegrand o p (o.normal - p.normal) (z t) (w t)) (Ioi 0))
    (hlim : Tendsto (fun t => inner ℂ (w t).1 (z t).2 - inner ℂ (w t).2 (z t).1) atTop (𝓝 0)) :
    inner ℂ (w 0).1 (z 0).2 - inner ℂ (w 0).2 (z 0).1 =
      -∫ t in Ioi (0 : ℝ), mixedIntegrand o p (o.normal - p.normal) (z t) (w t) := by
  have hd (t : ℝ) : HasDerivAt (fun s => inner ℂ (w s).1 (z s).2 - inner ℂ (w s).2 (z s).1)
      (mixedIntegrand o p (o.normal - p.normal) (z t) (w t)) t := by
    have hw₁ : HasDerivAt (fun s => (w s).1) (p.generator (w t)).1 t :=
      (ContinuousLinearMap.fst ℝ U U).hasFDerivAt.comp_hasDerivAt t (hw t)
    have hw₂ : HasDerivAt (fun s => (w s).2) (p.generator (w t)).2 t :=
      (ContinuousLinearMap.snd ℝ U U).hasFDerivAt.comp_hasDerivAt t (hw t)
    have hz₁ : HasDerivAt (fun s => (z s).1) (o.generator (z t)).1 t :=
      (ContinuousLinearMap.fst ℝ U U).hasFDerivAt.comp_hasDerivAt t (hz t)
    have hz₂ : HasDerivAt (fun s => (z s).2) (o.generator (z t)).2 t :=
      (ContinuousLinearMap.snd ℝ U U).hasFDerivAt.comp_hasDerivAt t (hz t)
    have h := (hw₁.inner ℂ hz₂).sub (hw₂.inner ℂ hz₁)
    change HasDerivAt _ (_ - _) t at h
    convert h using 1
    simpa only [mixedIntegrand, add_comm] using (mixed_derivative ho hp hK hJ he ht hc (z t) (w t)).symm
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun t _ => hd t) hi hlim
  rw [zero_sub] at h
  simpa only [neg_neg] using (congrArg Neg.neg h).symm

omit [CompleteSpace U] [FiniteDimensional ℂ W] in
/-- Scaling the normal difference by a real number scales the integrand by that number. -/
public theorem mixedIntegrand_real_smul (o p : LayerOps U W G) (B : W →L[ℂ] G)
    (r : ℝ) (z w : U × U) :
    mixedIntegrand o p (r • B) z w = (r : ℂ) * mixedIntegrand o p B z w := by
  simp only [mixedIntegrand, smul_apply, ← Complex.coe_smul, inner_smul_left,
    inner_smul_right, starRingEnd_apply, mul_add]
  rw [show star (r : ℂ) = (r : ℂ) from Complex.conj_ofReal r]

/-- A uniform exponential majorant permits dividing the mixed identity by the approach radius
and passing to the limit. -/
public theorem mixed_flow_secant
    {o p : ℝ → LayerOps U W G} {K J : ℝ}
    {B : ℝ → W →L[ℂ] G} {z w : ℝ → ℝ → U × U}
    (hK : 0 < K) (hJ : 0 < J)
    (hLayer : ∀ᶠ r : ℝ in 𝓝[>] 0, (o r).IsLayer K ∧ (p r).IsLayer J ∧
      (p r).embed = (o r).embed ∧ fullPhase (p r) = fullPhase (o r) ∧
      (p r).coeff = ContinuousLinearMap.adjoint (o r).coeff ∧
      (o r).normal - (p r).normal = r • B r)
    (hz : ∀ r t, HasDerivAt (z r) ((o r).generator (z r t)) t)
    (hw : ∀ r t, HasDerivAt (w r) ((p r).generator (w r t)) t)
    (hlim : ∀ᶠ r : ℝ in 𝓝[>] 0,
      Tendsto (fun t => inner ℂ (w r t).1 (z r t).2 - inner ℂ (w r t).2 (z r t).1) atTop (𝓝 0))
    {C b : ℝ} (hb : 0 < b)
    (hBound : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t ≥ 0,
      ‖mixedIntegrand (o r) (p r) (B r) (z r t) (w r t)‖ ≤ C * Real.exp (-(t * b)))
    (hPoint : ∀ t ≥ 0, Tendsto (fun r => mixedIntegrand (o r) (p r) (B r) (z r t) (w r t))
      (𝓝[>] 0) (𝓝 (mixedIntegrand (o 0) (p 0) (B 0) (z 0 t) (w 0 t)))) :
    Tendsto (fun r => ((r⁻¹ : ℝ) : ℂ) *
      (inner ℂ (w r 0).1 (z r 0).2 - inner ℂ (w r 0).2 (z r 0).1))
      (𝓝[>] 0) (𝓝 (-∫ t in Ioi (0 : ℝ), mixedIntegrand (o 0) (p 0) (B 0) (z 0 t) (w 0 t))) := by
  let F (r t : ℝ) := mixedIntegrand (o r) (p r) (B r) (z r t) (w r t)
  have hF (r : ℝ) : Continuous (F r) := by
    have hz' : Continuous (z r) := continuous_iff_continuousAt.mpr fun t => (hz r t).continuousAt
    have hw' : Continuous (w r) := continuous_iff_continuousAt.mpr fun t => (hw r t).continuousAt
    have hd (u : LayerOps U W G) : Continuous (fixedDepth u) :=
      (u.slope.continuous).add (u.embed.continuous.comp (u.phase.continuous.comp continuous_fst))
    exact (((B r).continuous.comp ((hd _).comp hw')).inner ((o r).flux.continuous.comp hz')).add
      (((p r).flux.continuous.comp hw').inner ((B r).continuous.comp ((hd _).comp hz')))
  have hI : Tendsto (fun r => ∫ t in Ioi (0 : ℝ), F r t) (𝓝[>] 0)
      (𝓝 (∫ t in Ioi (0 : ℝ), F 0 t)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t : ℝ => C * Real.exp (-(t * b)))
    · exact Eventually.of_forall fun r => (hF r).aestronglyMeasurable
    · exact hBound.mono fun r hr => (ae_restrict_mem measurableSet_Ioi).mono fun t ht => hr t ht.le
    · have hi := (exp_neg_integrableOn_Ioi 0 hb).const_mul C
      simpa only [neg_mul, mul_comm b] using hi
    · exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht => hPoint t ht.le
  refine hI.neg.congr' ?_
  filter_upwards [hLayer, hlim, hBound, self_mem_nhdsWithin] with r hLayer hlim hB hr
  obtain ⟨ho, hp, he, ht, hc, hnorm⟩ := hLayer
  have hi : IntegrableOn (F r) (Ioi 0) := BallSlope.decay_integrable hb (hF r) hB
  have hi' : IntegrableOn (fun t =>
      mixedIntegrand (o r) (p r) ((o r).normal - (p r).normal) (z r t) (w r t)) (Ioi 0) := by
    simp only [hnorm, mixedIntegrand_real_smul]
    exact hi.const_mul _
  rw [mixed_flow ho hp hK hJ he ht hc (hz r) (hw r) hi' hlim, hnorm]
  simp only [mixedIntegrand_real_smul, integral_const_mul]
  change 0 < r at hr
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.ofReal_inv]
  field_simp [hr']
  rfl

end BoundaryLayers.ConeGreen

namespace BoundaryLayers.ConeGreen

open Ball

variable {d m R : ℕ} {S : Finset (PhaseMode d)}
  (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))

private theorem ball_fullPhase_apply (n : Point d) (u : ModeArray S (PhaseVec (Fin m)))
    (j : modeBall d R) :
    fullPhase (ballOps L R S n) u j =
      if hj : j.val ∈ S then Complex.I • normalMap (phaseFreq j) (u ⟨j, hj⟩) else 0 := by
  change (ballOps L R S n).tangent u j +
    (arrayDiag (modeBall d R) (fun _ => normalMap n)
      (includeArray S (modeBall d R) ((ballOps L R S n).phase u))) j = _
  rw [tangent_apply, diag_apply, include_apply]
  by_cases hj : j.val ∈ S
  · rw [dite_eq_left hj, dite_eq_left hj, dite_eq_left hj, phase_apply]
    refine PiLp.ext fun a => ?_
    let x := u ⟨j, hj⟩ a.2
    change Complex.I * ((project n (phaseFreq j) a.1 : ℂ) * x) +
      (n a.1 : ℂ) * ((Complex.I * (phaseA n j : ℂ)) * x) =
      Complex.I * ((phaseFreq j a.1 : ℂ) * x)
    simp only [project, phaseA, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  · simp only [dite_eq_right hj, map_zero, add_zero]

/-- Moving the normal leaves the unprojected phase derivative unchanged. -/
public theorem ball_fullPhase (n p : Point d) :
    fullPhase (ballOps L R S n) = fullPhase (ballOps (ContinuousLinearMap.adjoint L) R S p) := by
  ext u j : 2
  rw [ball_fullPhase_apply, ball_fullPhase_apply]

/-- The spatial embedding of a potential array along a real displacement. -/
@[expose] public noncomputable def normalArray :
    Point d →L[ℝ] ModeArray (modeBall d R) (PhaseVec (Fin m)) →L[ℂ]
      ModeArray (modeBall d R) (PhaseGrad d m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun n => arrayDiag _ fun _ => normalMap n
      map_add' := fun n p => by
        ext u j : 2
        simp only [add_apply, PiLp.add_apply, diag_apply]
        refine PiLp.ext fun a => ?_
        change ((n + p) a.1 : ℂ) * u j a.2 =
          (n a.1 : ℂ) * u j a.2 + (p a.1 : ℂ) * u j a.2
        simp only [PiLp.add_apply, Complex.ofReal_add, add_mul]
      map_smul' := fun r n => by
        ext u j : 2
        rw [RingHom.id_apply, smul_apply, diag_apply, PiLp.smul_apply, diag_apply]
        refine PiLp.ext fun a => ?_
        change ((r • n) a.1 : ℂ) * u j a.2 = (r : ℂ) * ((n a.1 : ℂ) * u j a.2)
        simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc] }

/-- The difference of the normal embeddings is the embedding along the difference vector. -/
public theorem ball_normal_sub (n p : Point d) :
    (ballOps L R S n).normal - (ballOps (ContinuousLinearMap.adjoint L) R S p).normal =
      normalArray (R := R) (m := m) (n - p) :=
  ((normalArray (R := R) (m := m)).map_sub n p).symm

/-- The finite-mode Green identity in the direction of the difference of the normals. -/
public theorem ball_mixed_flow {n p : Point d} {ell M : ℝ}
    (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) (hell : 0 < ell)
    (hL : PhaseAccretive ell M L) (hS : S ⊆ modeBall d R)
    {z w : ℝ → ModeArray S (PhaseVec (Fin m)) × ModeArray S (PhaseVec (Fin m))}
    (hz : ∀ t, HasDerivAt z ((ballOps L R S n).generator (z t)) t)
    (hw : ∀ t, HasDerivAt w ((ballOps (ContinuousLinearMap.adjoint L) R S p).generator (w t)) t)
    (hi : IntegrableOn (fun t => mixedIntegrand
      (ballOps L R S n) (ballOps (ContinuousLinearMap.adjoint L) R S p)
      (normalArray (R := R) (m := m) (n - p)) (z t) (w t)) (Ioi 0))
    (hlim : Tendsto (fun t => inner ℂ (w t).1 (z t).2 - inner ℂ (w t).2 (z t).1) atTop (𝓝 0)) :
    inner ℂ (w 0).1 (z 0).2 - inner ℂ (w 0).2 (z 0).1 =
      -∫ t in Ioi (0 : ℝ), mixedIntegrand (ballOps L R S n)
        (ballOps (ContinuousLinearMap.adjoint L) R S p)
        (normalArray (R := R) (m := m) (n - p)) (z t) (w t) := by
  let K := 1 + max M 0 + ell⁻¹ + 4 * Real.pi * R
  have hR : 0 ≤ 4 * Real.pi * (R : ℝ) := by positivity
  have hEll : 0 ≤ ell⁻¹ := inv_nonneg.mpr hell.le
  have hMax : 0 ≤ max M 0 := le_max_right _ _
  have hK : 0 < K := by dsimp [K]; linarith
  have hFreq : 4 * Real.pi * (R : ℝ) ≤ K := by dsimp [K]; linarith
  have hM : M ≤ K := by dsimp [K]; linarith [le_max_left M 0]
  have hiK : K⁻¹ ≤ ell := (inv_le_comm₀ hK hell).2 (by dsimp [K]; linarith)
  have ho := ball_layer L R S n hn hS hFreq hM hiK hL
  have hp' := ball_layer (ContinuousLinearMap.adjoint L) R S p hp hS hFreq hM hiK
    (BallSlope.accretive_adjoint L hL)
  have hc : (ballOps (ContinuousLinearMap.adjoint L) R S p).coeff =
      ContinuousLinearMap.adjoint (ballOps L R S n).coeff :=
    BallSlope.ball_adjoint_coeff p L
  have hB := ball_normal_sub (R := R) (S := S) L n p
  rw [← hB] at hi ⊢
  exact mixed_flow ho hp' hK hK rfl (ball_fullPhase L n p).symm hc hz hw hi hlim

/-- The displacement of an approach curve divided by its positive radius tends to the tangent. -/
public theorem nearPoint_secant (ν ω : Point d) :
    Tendsto (fun r : ℝ => r⁻¹ • (nearPoint ν ω r - ν)) (𝓝[>] 0) (𝓝 ω) := by
  simpa only [BallSlope.nearPoint_zero, zero_add] using (BallSlope.nearPoint_deriv ν ω).tendsto_slope_zero_right

/-- The mixed derivative at a pole for a uniformly decaying finite family paired with a bounded
finite layer at that pole. -/
public theorem ball_fast_secant {ν ω : Point d} {ell M : ℝ}
    (hν : ‖ν‖ = 1) (hω : ‖ω‖ = 1) (hperp : inner ℝ ν ω = 0) (hell : 0 < ell)
    (hL : PhaseAccretive ell M L) (hS : S ⊆ modeBall d R)
    {z : ℝ → ℝ → ModeArray S (PhaseVec (Fin m)) × ModeArray S (PhaseVec (Fin m))}
    {w : ℝ → ModeArray S (PhaseVec (Fin m)) × ModeArray S (PhaseVec (Fin m))}
    (hz : ∀ r t, HasDerivAt (z r) ((ballOps L R S (nearPoint ν ω r)).generator (z r t)) t)
    (hw : ∀ t, HasDerivAt w ((ballOps (ContinuousLinearMap.adjoint L) R S ν).generator (w t)) t)
    {C C' b : ℝ} (hb : 0 < b) (hC : 0 ≤ C) (hC' : 0 ≤ C')
    (hzB : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t ≥ 0, ‖z r t‖ ≤ C * Real.exp (-(t * b)))
    (hwB : ∀ t ≥ 0, ‖w t‖ ≤ C')
    (hzPt : ∀ t ≥ 0, Tendsto (fun r => z r t) (𝓝[>] 0) (𝓝 (z 0 t)))
    (hD : Tendsto (fun r => fixedDepthMap (ballOps L R S (nearPoint ν ω r)))
      (𝓝[>] 0) (𝓝 (fixedDepthMap (ballOps L R S ν))))
    (hQ : Tendsto (fun r => (ballOps L R S (nearPoint ν ω r)).flux)
      (𝓝[>] 0) (𝓝 (ballOps L R S ν).flux)) :
    Tendsto (fun r => ((r⁻¹ : ℝ) : ℂ) *
      (inner ℂ (w 0).1 (z r 0).2 - inner ℂ (w 0).2 (z r 0).1))
      (𝓝[>] 0) (𝓝 (-∫ t in Ioi (0 : ℝ), mixedIntegrand (ballOps L R S ν)
        (ballOps (ContinuousLinearMap.adjoint L) R S ν) (normalArray ω) (z 0 t) (w t))) := by
  let o := fun r => ballOps L R S (nearPoint ν ω r)
  let p := ballOps (ContinuousLinearMap.adjoint L) R S ν
  let B := fun r : ℝ => normalArray (R := R) (m := m)
    (if r = 0 then ω else r⁻¹ • (nearPoint ν ω r - ν))
  have hB0 : B 0 = normalArray ω := by simp [B]
  have ho0 : o 0 = ballOps L R S ν := by simp only [o, BallSlope.nearPoint_zero]
  have hB : Tendsto B (𝓝[>] 0) (𝓝 (B 0)) := by
    rw [hB0]
    have h := ((normalArray (d := d) (R := R) (m := m)).continuous.tendsto ω).comp (nearPoint_secant ν ω)
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < r at hr
    simp only [Function.comp_apply, B, ite_eq_right hr.ne']
  rw [← ho0] at hD hQ
  let N (r : ℝ) := ‖B r‖ * ‖fixedDepthMap p‖ * ‖(o r).flux‖ +
    ‖B r‖ * ‖p.flux‖ * ‖fixedDepthMap (o r)‖
  have hN : Tendsto N (𝓝[>] 0) (𝓝 (N 0)) :=
    (((hB.norm.mul_const _).mul hQ.norm).add ((hB.norm.mul_const _).mul hD.norm))
  have hN0 : 0 ≤ N 0 := by dsimp [N]; positivity
  let K := 1 + max M 0 + ell⁻¹ + 4 * Real.pi * R
  have hR : 0 ≤ 4 * Real.pi * (R : ℝ) := by positivity
  have hEll : 0 ≤ ell⁻¹ := inv_nonneg.mpr hell.le
  have hMax : 0 ≤ max M 0 := le_max_right _ _
  have hK : 0 < K := by dsimp [K]; linarith
  have hFreq : 4 * Real.pi * (R : ℝ) ≤ K := by dsimp [K]; linarith
  have hM : M ≤ K := by dsimp [K]; linarith [le_max_left M 0]
  have hiK : K⁻¹ ≤ ell := (inv_le_comm₀ hK hell).2 (by dsimp [K]; linarith)
  have hLayer : ∀ᶠ r : ℝ in 𝓝[>] 0, (o r).IsLayer K ∧ p.IsLayer K ∧
      p.embed = (o r).embed ∧ fullPhase p = fullPhase (o r) ∧
      p.coeff = ContinuousLinearMap.adjoint (o r).coeff ∧ (o r).normal - p.normal = r • B r := by
    have ht : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, ht] with r hr ht
    change 0 < r at hr
    have hn := BallSlope.nearPoint_unit hν hω hperp (by rw [abs_of_pos hr]; exact ht.le)
    refine ⟨ball_layer L R S _ hn hS hFreq hM hiK hL,
      ball_layer _ R S _ hν hS hFreq hM hiK (BallSlope.accretive_adjoint L hL),
      rfl, (ball_fullPhase L _ _).symm, BallSlope.ball_adjoint_coeff ν L, ?_⟩
    rw [ball_normal_sub]
    simp only [B, ite_eq_right hr.ne', ← map_smul, smul_inv_smul₀ hr.ne']
  have hlim : ∀ᶠ r : ℝ in 𝓝[>] 0,
      Tendsto (fun t => inner ℂ (w t).1 (z r t).2 - inner ℂ (w t).2 (z r t).1) atTop (𝓝 0) := by
    filter_upwards [hzB] with r hr
    apply BallSlope.decay_limit (C := 2 * C' * C) hb
    intro t ht
    have hPair (u v : ModeArray S (PhaseVec (Fin m))) (hu : ‖u‖ ≤ ‖w t‖) (hv : ‖v‖ ≤ ‖z r t‖) :
        ‖inner ℂ u v‖ ≤ C' * (C * Real.exp (-(t * b))) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul (hu.trans (hwB t ht)) (hv.trans (hr t ht))
        (norm_nonneg _) hC')
    exact ((norm_sub_le _ _).trans (add_le_add
      (hPair _ _ (norm_fst_le _) (norm_snd_le _))
      (hPair _ _ (norm_snd_le _) (norm_fst_le _)))).trans_eq (by ring)
  have hbound : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t ≥ 0,
      ‖mixedIntegrand (o r) p (B r) (z r t) (w t)‖ ≤
        ((N 0 + 1) * C * C') * Real.exp (-(t * b)) := by
    filter_upwards [hN.eventually_lt_const (lt_add_one (N 0)), hzB] with r hr hzB'
    intro t ht
    exact ((mixedIntegrand_norm_le _ _ _ _ _).trans
      (mul_le_mul hr.le (mul_le_mul (hzB' t ht) (hwB t ht) (norm_nonneg _) (by positivity))
        (by positivity) (by positivity))).trans_eq (by ring)
  have hpoint (t : ℝ) (ht : 0 ≤ t) :
      Tendsto (fun r => mixedIntegrand (o r) p (B r) (z r t) (w t)) (𝓝[>] 0)
        (𝓝 (mixedIntegrand (o 0) p (B 0) (z 0 t) (w t))) :=
    tendsto_mixedIntegrand hB (hzPt t ht) tendsto_const_nhds hD tendsto_const_nhds hQ tendsto_const_nhds
  have h := mixed_flow_secant hK hK hLayer hz (fun _ => hw) hlim hb hbound hpoint
  simpa only [ho0, hB0, p] using h

end BoundaryLayers.ConeGreen
