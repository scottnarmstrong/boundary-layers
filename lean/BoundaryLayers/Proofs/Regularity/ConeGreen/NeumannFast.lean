/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreen.FastApproach
public import BoundaryLayers.Proofs.Regularity.ConeGreen.TraceDerivative
import all BoundaryLayers.Proofs.Regularity.ConeGreen.TraceDerivative
public import BoundaryLayers.Proofs.Regularity.BallSlope.NeumannData
import all BoundaryLayers.Proofs.Regularity.BallSlope.NeumannData

/-! The Green derivative of the fast part of the finite Neumann pairing. -/

open Filter Set MeasureTheory
open scoped Topology

namespace BoundaryLayers.ConeGreen

open Ball BallSlope

variable {D m R : ℕ} {ell M : ℝ} (k : PhaseMode (D + 1))
  (L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m))

local notation "J" => nonzeroModes (D + 1) R
local notation "U" => ModeArray J (PhaseVec (Fin m))

/-- After differentiating the prescribed data, the derivative of the fast Neumann pairing is
the negative mixed Green integral of the two pole states. -/
public theorem neumann_fast_green {ν ω : Point (D + 1)}
    (hν : ‖ν‖ = 1) (hω : ‖ω‖ = 1) (hperp : inner ℝ ν ω = 0) (hell : 0 < ell)
    (hL : PhaseAccretive ell M L)
    {v h v' h' f f' : Point (D + 1) → U}
    (hv : DifferentiableAt ℝ v ν) (hh : DifferentiableAt ℝ h ν)
    (hv' : DifferentiableAt ℝ v' ν) (hf : DifferentiableAt ℝ f ν)
    (hf' : DifferentiableAt ℝ f' ν)
    (hbase : f ν = h ν) (hbase' : f' ν = h' ν)
    {b b' : ℝ} (hb : 0 < b) (hb' : 0 < b')
    {C C' : Point (D + 1) → ℝ} (hC : ContinuousAt C ν)
    (hdec : ∀ᶠ n in 𝓝 ν, ∀ t ≥ 0,
      ‖evolve (ballOps L R J (unitNormal n)).generator (v n, h n) t‖ ≤ C n * Real.exp (-(t * b)))
    (hdec' : ∀ t ≥ 0, ‖evolve (ballOps (ContinuousLinearMap.adjoint L) R J ν).generator
      (v' ν, h' ν) t‖ ≤ C' ν * Real.exp (-(t * b'))) :
    let z := evolve (ballOps L R J ν).generator (v ν, h ν)
    let w := evolve (ballOps (ContinuousLinearMap.adjoint L) R J ν).generator (v' ν, h' ν)
    let G := -∫ t in Ioi (0 : ℝ), mixedIntegrand (ballOps L R J ν)
      (ballOps (ContinuousLinearMap.adjoint L) R J ν) (normalArray ω) (z t) (w t)
    HasDerivAt (fun r => inner ℂ (f' (nearPoint ν ω r)) (v (nearPoint ν ω r)) +
      inner ℂ (v' (nearPoint ν ω r)) (f (nearPoint ν ω r) - h (nearPoint ν ω r)))
      (inner ℂ (fderiv ℝ f' ν ω) (v ν) + inner ℂ (v' ν) (fderiv ℝ f ν ω) - G) 0 := by
  intro z w G
  let n := nearPoint ν ω
  have hC₀ : 0 ≤ C' ν := by
    have h := (norm_nonneg (w 0)).trans (hdec' 0 le_rfl)
    simpa only [mul_zero, zero_mul, neg_zero, Real.exp_zero, mul_one] using h
  have hwB (t : ℝ) (ht : 0 ≤ t) : ‖w t‖ ≤ C' ν := by
    have hexp : Real.exp (-(t * b')) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht hb'.le))
    simpa only [mul_one] using (hdec' t ht).trans (mul_le_mul_of_nonneg_left hexp hC₀)
  have hW (t : ℝ) : HasDerivAt w ((ballOps (ContinuousLinearMap.adjoint L) R J ν).generator (w t)) t :=
    evolve_deriv _ _ t
  have hG := fast_approach L hν hω hperp hell hL hv.continuousAt hh.continuousAt hb hC hdec hW hC₀ hwB
  have hG' : Tendsto (fun r : ℝ => ((r⁻¹ : ℝ) : ℂ) *
      (inner ℂ (v' ν) (h (n r)) - inner ℂ (f' ν) (v (n r)))) (𝓝[>] 0) (𝓝 G) := by
    simpa only [w, evolve_zero, n, hbase', Prod.fst, Prod.snd] using hG
  have deriv {u : Point (D + 1) → U} (hu : DifferentiableAt ℝ u ν) :
      HasDerivAt (fun r => u (n r)) (fderiv ℝ u ν ω) 0 :=
    hu.hasFDerivAt.comp_hasDerivAt_of_eq 0 (nearPoint_deriv ν ω) (nearPoint_zero ν ω).symm
  have hzero : inner ℂ (v' ν) (h (n 0)) - inner ℂ (f' ν) (v (n 0)) = 0 :=
    secant_center_zero ((continuousAt_const.inner (𝕜 := ℂ) (deriv hh).continuousAt).sub
      (continuousAt_const.inner (𝕜 := ℂ) (deriv hv).continuousAt)) hG'
  have hG'' : Tendsto (fun r : ℝ => ((r⁻¹ : ℝ) : ℂ) *
      ((inner ℂ (v' (n 0)) (h (n r)) - inner ℂ (f' (n 0)) (v (n r))) -
        (inner ℂ (v' (n 0)) (h (n 0)) - inner ℂ (f' (n 0)) (v (n 0))))) (𝓝[>] 0) (𝓝 G) := by
    rw [show n 0 = ν from nearPoint_zero ν ω, show inner ℂ (v' ν) (h ν) - inner ℂ (f' ν) (v ν) = 0
      from by simpa only [n, nearPoint_zero] using hzero]
    simpa only [sub_zero] using hG'
  exact (neumann_fast_deriv (deriv hv) (deriv hv') (deriv hh) (deriv hf) (deriv hf')
    (by simpa only [n, nearPoint_zero] using hbase) hG'').congr_deriv
      (by simp only [n, nearPoint_zero])

local notation "ν" => direction k

/-- Choose the fast Neumann traces together with the Green formula for their derivative. -/
public theorem neumann_fast_green_data
    (x y : PhaseSeq (D + 1) (PhaseGrad (D + 1) m))
    (hL : PhaseAccretive ell M L) (hell : 0 < ell) (hk : k ≠ 0) :
    let f := fun n => neumannDatum (R := R) J (unitNormal n) L x
    let f' := fun n => neumannDatum (R := R) J (unitNormal n) (ContinuousLinearMap.adjoint L) y
    let o := ballOps L R J ν
    let p := ballOps (ContinuousLinearMap.adjoint L) R J ν
    ∃ (δ δ' : ℝ) (v h v' h' : Point (D + 1) → U),
      0 < δ ∧ 0 < δ' ∧
      (∀ n ∈ Metric.ball ν δ, (ContinuousLinearMap.adjoint (incl (m := m) (R := R) ν)) (f n - h n) = 0) ∧
      (∀ n ∈ Metric.ball ν δ', (ContinuousLinearMap.adjoint (incl (m := m) (R := R) ν)) (f' n - h' n) = 0) ∧
      (∀ n ∈ Metric.ball ν δ, ‖n‖ = 1 → activeModes R n = J →
        v n = (forwardGraph (ballOps L R J n).generator).inverse (h n)) ∧
      (∀ n ∈ Metric.ball ν δ', ‖n‖ = 1 → activeModes R n = J →
        v' n = (forwardGraph (ballOps (ContinuousLinearMap.adjoint L) R J n).generator).inverse (h' n)) ∧
      (inner ℂ y (ballGradient L R ν x) = inner ℂ (f' ν) (v ν)) ∧
      (∀ t, o.flux (evolve o.generator (v ν, h ν) t) =
        (ballOps L R (activeModes R ν) ν).flux (ballFluxState L R ν x t)) ∧
      (∀ t, p.flux (evolve p.generator (v' ν, h' ν) t) =
        (ballOps (ContinuousLinearMap.adjoint L) R (activeModes R ν) ν).flux
          (ballFluxState (ContinuousLinearMap.adjoint L) R ν y t)) ∧
      ∀ ω, ‖ω‖ = 1 → inner ℝ ν ω = 0 →
        let G := -∫ t in Ioi (0 : ℝ), mixedIntegrand o p (normalArray ω)
          (evolve o.generator (v ν, h ν) t) (evolve p.generator (v' ν, h' ν) t)
        HasDerivAt (fun r => inner ℂ (f' (nearPoint ν ω r)) (v (nearPoint ν ω r)) +
          inner ℂ (v' (nearPoint ν ω r)) (f (nearPoint ν ω r) - h (nearPoint ν ω r)))
          (inner ℂ (fderiv ℝ f' ν ω) (v ν) + inner ℂ (v' ν) (fderiv ℝ f ν ω) - G) 0 := by
  intro f f' o p
  obtain ⟨δ, B, v, h, C, hδ, hB, hf, hv, hh, hres, hbase, hgraph, h₀, hC, hdec, hFlux⟩ :=
    neumann_local (R := R) L k x hL hell hk
  obtain ⟨δ', B', v', h', C', hδ', hB', hf', hv', _, hres', hbase', hgraph', _, _, hdec', hFlux'⟩ :=
    neumann_local (R := R) (ContinuousLinearMap.adjoint L) k y (accretive_adjoint L hL) hell hk
  have hn : ‖ν‖ = 1 := direction_unit hk
  have hnear : ∀ᶠ n in 𝓝 ν, n ∈ Metric.ball ν δ := Metric.ball_mem_nhds _ hδ
  have hr : ∀ᶠ n in 𝓝 ν, ∀ t ≥ 0,
      ‖evolve (ballOps L R J (unitNormal n)).generator (v n, h n) t‖ ≤ C n * Real.exp (-(t * B⁻¹)) :=
    hnear.mono hdec
  have hr' := hdec' ν (Metric.mem_ball_self hδ')
  simp only [unitNormal_unit hn] at hFlux hFlux' hr'
  have hfPair : inner ℂ y (ballGradient L R ν x) = inner ℂ (f' ν) (v ν) := h₀ y
  refine ⟨δ, δ', v, h, v', h', hδ, hδ', hres, hres', hgraph, hgraph', hfPair, hFlux, hFlux', ?_⟩
  intro ω hω hperp
  exact neumann_fast_green L hn hω hperp hell hL hv hh hv' hf hf' hbase hbase'
    (inv_pos.mpr hB) (inv_pos.mpr hB') hC hr hr'

end BoundaryLayers.ConeGreen
