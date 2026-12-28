/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.TailAnalytic.Graph
public import BoundaryLayers.Proofs.Regularity.TailAnalytic.Integral
public import BoundaryLayers.Defs.Regularity.Tail
import BoundaryLayers.Proofs.Regularity.BallSlope.Graph
import all BoundaryLayers.Proofs.Regularity.BallExact.Finite
import all BoundaryLayers.Proofs.Regularity.Graphs.Energy

/-! Holomorphic finite-mode tails and currents. -/

open ContinuousLinearMap Filter MeasureTheory NormedSpace Set
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers.TailAnalytic

variable {d m R : ℕ} {n : Point d}

local notation "Op" => PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)
local notation "U" => ModeArray (activeModes R n) (PhaseVec (Fin m))
local notation "W" => ModeArray (modeBall d R) (PhaseVec (Fin m))
local notation "G" => ModeArray (modeBall d R) (PhaseGrad d m)

private theorem integrated_state {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] (A : (U × U) →L[ℂ] (U × U)) (X : U →L[ℂ] U)
    (hX : GraphInvariant A X) (u : U) (P : (U × U) →L[ℂ] V) (a : ℝ)
    {C : ℝ} (hC : 0 < C) (hB : ∀ t : ℝ, 0 ≤ t →
      ‖exp ((t : ℂ) • graphGenerator A X)‖ ≤ C * Real.exp (-(t / C))) :
    (∫ t in Ioi (0 : ℝ), Complex.exp ((t : ℂ) * (Complex.I * (a : ℂ))) •
      P (exp ((t : ℂ) • A) (u, X u))) =
      -(P.comp (Graphs.liftGraph X))
        (Ring.inverse (shiftedGenerator (graphGenerator A X) a) u) := by
  have h (t : ℝ) :
      P (exp ((t : ℂ) • A) (u, X u)) =
      (P.comp (Graphs.liftGraph X)) (exp ((t : ℂ) • graphGenerator A X) u) := by
    have hf := Graphs.flowIntertwine (graphGenerator A X) A (Graphs.liftGraph X)
      (Graphs.graphIntertwine hX) t u
    simpa only [Graphs.flow, Graphs.liftGraph, comp_apply, prod_apply, id_apply] using
      congrArg P hf.symm
  simp_rw [h]
  exact integral_rotated_flow (graphGenerator A X) a hC hB _ u

private theorem finite_state_formula (L : Op) {ell M : ℝ}
    (h : PhaseAccretive ell M L) (he : 0 < ell) (hn : ‖n‖ = 1) (j : PhaseMode d)
    (x : PhaseSeq d (PhaseVec (Fin m))) (y : PhaseSeq d (PhaseGrad d m)) :
    let o := BallExact.finiteOps L R n
    let X := forwardGraph o.generator
    let B := shiftedGenerator (graphGenerator o.generator X) (-phaseA n j)
    let T := (lp.evalCLM ℂ (fun _ : PhaseMode d => PhaseVec (Fin m)) 2 j).comp
      ((arrayExtend (modeBall d R) _).comp o.slope)
    let F := (lp.evalCLM ℂ (fun _ : PhaseMode d => PhaseGrad d m) 2 j).comp
      ((arrayExtend (modeBall d R) _).comp o.flux)
    let v := arrayRestrict (activeModes R n) _ x
    let w := X.inverse (-o.tangent.adjoint (arrayRestrict (modeBall d R) _ y))
    ballTail L R n x j = x j - (T.comp (Graphs.liftGraph X)) (Ring.inverse B v) ∧
    ballCurrent L R n y j = y j - (F.comp (Graphs.liftGraph X)) (Ring.inverse B w) := by
  dsimp only
  let o := BallExact.finiteOps L R n
  let X := forwardGraph o.generator
  obtain ⟨hX, hI, C, hC, hB⟩ := BallExact.graph_data L R n he h.2 hn
  have hneg (t : ℝ) :
      -(Complex.I * ((phaseA n j * t : ℝ) : ℂ)) =
      (t : ℂ) * (Complex.I * ((-phaseA n j : ℝ) : ℂ)) := by push_cast; ring
  have hflux (a : U) : X (X.inverse a) = a := by
    obtain ⟨e, he⟩ := hI
    change (e : U →L[ℂ] U) = X at he
    rw [← he, inverse_equiv]
    exact e.apply_symm_apply a
  unfold ballTail ballCurrent
  rw [sub_eq_add_neg, sub_eq_add_neg]
  constructor
  · congr 1
    simp only [ballState, hneg]
    let P := (lp.evalCLM ℂ (fun _ : PhaseMode d => PhaseVec (Fin m)) 2 j).comp
      ((arrayExtend (modeBall d R) _).comp o.slope)
    simpa only [P, o, X, BallExact.finiteOps, comp_apply, lp.evalCLM,
      LinearMap.mkContinuous_apply, lp.evalₗ_apply] using
      integrated_state o.generator X hX (arrayRestrict _ _ x) P (-phaseA n j) hC hB
  · congr 1
    let P := (lp.evalCLM ℂ (fun _ : PhaseMode d => PhaseGrad d m) 2 j).comp
      ((arrayExtend (modeBall d R) _).comp o.flux)
    let u : U := -o.tangent.adjoint (arrayRestrict _ _ y)
    have hstate (t : ℝ) : ballFluxState L R n y t =
        exp ((t : ℂ) • o.generator) (X.inverse u, u) := rfl
    have hP (p : U × U) : P p = arrayExtend (modeBall d R) _ (o.flux p) j := by
      simp only [P, comp_apply, lp.evalCLM, LinearMap.mkContinuous_apply, lp.evalₗ_apply]
    have hh := integrated_state o.generator X hX (X.inverse u) P (-phaseA n j) hC hB
    rw [hflux u] at hh
    simpa only [hP, hstate, hneg, o, BallExact.finiteOps] using hh

private theorem finiteOperators_smooth {L : ℂ → Op} {z₀ : ℂ} {ell M : ℝ}
    (hL : AnalyticAt ℂ L z₀) (he : 0 < ell) (hn : ‖n‖ = 1)
    (hacc₀ : PhaseAccretive ell M (L z₀)) (j : PhaseMode d) :
    let o z := BallExact.finiteOps (L z) R n
    let X z := forwardGraph (o z).generator
    let B z := shiftedGenerator (graphGenerator (o z).generator (X z)) (-phaseA n j)
    ContDiffAt ℂ ω (fun z => (o z).slope) z₀ ∧ ContDiffAt ℂ ω (fun z => (o z).flux) z₀ ∧
      ContDiffAt ℂ ω (fun z => (X z).inverse) z₀ ∧
      ContDiffAt ℂ ω (fun z => Graphs.liftGraph (X z)) z₀ ∧
      ContDiffAt ℂ ω (fun z => Ring.inverse (B z)) z₀ := by
  intro o X B
  have hcoeff : ContDiffAt ℂ ω (fun z => (o z).coeff) z₀ := by
    have hL' := hL.contDiffAt (n := ω)
    change ContDiffAt ℂ ω
      (fun z => (arrayRestrict (modeBall d R) _).comp ((L z).comp (arrayExtend (modeBall d R) _))) z₀
    fun_prop
  have hnormal : ContDiffAt ℂ ω (fun z => (o z).normal) z₀ := contDiffAt_const
  have hnormalAdj : ContDiffAt ℂ ω (fun z => (o z).normal.adjoint) z₀ := by
    have h (z : ℂ) : (o z).normal = (o z₀).normal := rfl
    simp_rw [h]
    exact contDiffAt_const
  have htangent : ContDiffAt ℂ ω (fun z => (o z).tangent) z₀ := contDiffAt_const
  have htangentAdj : ContDiffAt ℂ ω (fun z => (o z).tangent.adjoint) z₀ := by
    have h (z : ℂ) : (o z).tangent = (o z₀).tangent := rfl
    simp_rw [h]
    exact contDiffAt_const
  have hphase : ContDiffAt ℂ ω (fun z => (o z).phase) z₀ := contDiffAt_const
  have hembed : ContDiffAt ℂ ω (fun z => (o z).embed) z₀ := contDiffAt_const
  have hembedAdj : ContDiffAt ℂ ω (fun z => (o z).embed.adjoint) z₀ := by
    have h (z : ℂ) : (o z).embed = (o z₀).embed := rfl
    simp_rw [h]
    exact contDiffAt_const
  obtain ⟨K, hK, ho, ha⟩ := BallExact.layer_properties (L z₀) R n he hacc₀.2 hn
  obtain ⟨J, hJ, hD⟩ := RegLayerDissipative.proof
  have hKJ : 2 ≤ K ^ J := hK.trans (le_self_pow₀ (by linarith) (by omega))
  have hblock : ContDiffAt ℂ ω (fun z => (o z).block) z₀ := by
    unfold LayerOps.block
    exact hnormalAdj.clm_comp (hcoeff.clm_comp hnormal)
  have hblockI : ContDiffAt ℂ ω (fun z => (o z).block.inverse) z₀ := by
    have hi : ((o z₀).block).IsInvertible := RegLayer.exists_block_equiv ho (by linarith)
    exact hi.contDiffAt_map_inverse.comp z₀ hblock
  have hslope : ContDiffAt ℂ ω (fun z => (o z).slope) z₀ := by
    unfold LayerOps.slope
    exact hblockI.clm_comp
      ((((hnormalAdj.clm_comp (hcoeff.clm_comp htangent)).clm_comp contDiffAt_const).sub
        (hembed.clm_comp contDiffAt_const)))
  have hflux : ContDiffAt ℂ ω (fun z => (o z).flux) z₀ := by
    unfold LayerOps.flux LayerOps.gradient
    exact hcoeff.clm_comp ((htangent.clm_comp contDiffAt_const).sub (hnormal.clm_comp hslope))
  have hgen : ContDiffAt ℂ ω (fun z => (o z).generator) z₀ := by
    unfold LayerOps.generator
    let pr := (ContinuousLinearMap.prodL ℂ :
      ((U × U →L[ℂ] U) × (U × U →L[ℂ] U)) ≃L[ℂ] (U × U →L[ℂ] U × U)).toContinuousLinearMap
    have hfst := (hphase.clm_comp (contDiffAt_const (c := fst ℂ U U))).add (hembedAdj.clm_comp hslope)
    have hsnd := (hphase.clm_comp (contDiffAt_const (c := snd ℂ U U))).sub (htangentAdj.clm_comp hflux)
    exact pr.contDiff.contDiffAt.comp z₀ (hfst.prodMk hsnd)
  have hX : ContDiffAt ℂ ω X z₀ := by
    have han : ContDiffAt ℂ ω forwardGraph ((o z₀).generator) :=
      (analyticAt_forwardGraph hKJ (hD U W G _ K hK ho ha)).contDiffAt
    exact han.comp z₀ hgen
  obtain ⟨_, hXin, C, hC, hB⟩ := BallExact.graph_data (L z₀) R n he hacc₀.2 hn
  have hXi : ContDiffAt ℂ ω (fun z => (X z).inverse) z₀ := by
    have hi : ContDiffAt ℂ ω inverse (X z₀) := hXin.contDiffAt_map_inverse
    exact hi.comp z₀ hX
  have hgraph : ContDiffAt ℂ ω (fun z => Graphs.liftGraph (X z)) z₀ := by
    let pr := (ContinuousLinearMap.prodL ℂ :
      ((U →L[ℂ] U) × (U →L[ℂ] U)) ≃L[ℂ] (U →L[ℂ] U × U)).toContinuousLinearMap
    unfold Graphs.liftGraph
    exact pr.contDiff.contDiffAt.comp z₀
      ((contDiffAt_const (c := ContinuousLinearMap.id ℂ U)).prodMk hX)
  have hg : ContDiffAt ℂ ω B z₀ := by
    unfold B shiftedGenerator
    have h : ContDiffAt ℂ ω (fun z => graphGenerator (o z).generator (X z)) z₀ :=
      (contDiffAt_const (c := fst ℂ U U)).clm_comp (hgen.clm_comp hgraph)
    exact contDiffAt_const.add h
  obtain ⟨uB, huB⟩ := shifted_isUnit (graphGenerator (o z₀).generator (X z₀)) (-phaseA n j) hC hB
  have hBi : ContDiffAt ℂ ω (fun z => Ring.inverse (B z)) z₀ := by
    have huB' : (uB : U →L[ℂ] U) = B z₀ := huB
    exact ((huB' ▸ contDiffAt_ringInverse ℂ uB : ContDiffAt ℂ ω Ring.inverse (B z₀))).comp z₀ hg
  exact ⟨hslope, hflux, hXi, hgraph, hBi⟩

public theorem finite_outputs_analytic {L : ℂ → Op} {z₀ : ℂ} {ell M : ℝ}
    (hL : AnalyticAt ℂ L z₀) (he : 0 < ell) (hn : ‖n‖ = 1)
    (hacc : ∀ᶠ z in 𝓝 z₀, PhaseAccretive ell M (L z)) (j : PhaseMode d)
    {x : ℂ → PhaseSeq d (PhaseVec (Fin m))} {y : ℂ → PhaseSeq d (PhaseGrad d m)}
    (hx : AnalyticAt ℂ x z₀) (hy : AnalyticAt ℂ y z₀) :
    AnalyticAt ℂ (fun z => ballTail (L z) R n (x z) j) z₀ ∧
    AnalyticAt ℂ (fun z => ballCurrent (L z) R n (y z) j) z₀ := by
  let o z := BallExact.finiteOps (L z) R n
  let X z := forwardGraph (o z).generator
  let B z := shiftedGenerator (graphGenerator (o z).generator (X z)) (-phaseA n j)
  let P z := (lp.evalCLM ℂ (fun _ : PhaseMode d => PhaseVec (Fin m)) 2 j).comp
    ((arrayExtend (modeBall d R) _).comp (o z).slope)
  let Q z := (lp.evalCLM ℂ (fun _ : PhaseMode d => PhaseGrad d m) 2 j).comp
    ((arrayExtend (modeBall d R) _).comp (o z).flux)
  let v z := arrayRestrict (activeModes R n) _ (x z)
  let w z := (X z).inverse (-(o z).tangent.adjoint (arrayRestrict (modeBall d R) _ (y z)))
  obtain ⟨hslope, hflux, hXi, hgraph, hBi⟩ :=
    finiteOperators_smooth (R := R) hL he hn hacc.self_of_nhds j
  have hP : ContDiffAt ℂ ω P z₀ := by unfold P; fun_prop
  have hQ : ContDiffAt ℂ ω Q z₀ := by unfold Q; fun_prop
  have hv : ContDiffAt ℂ ω v z₀ := by
    have hx' := hx.contDiffAt (n := ω)
    unfold v
    fun_prop
  have hw : ContDiffAt ℂ ω w z₀ := by
    have hy' := hy.contDiffAt (n := ω)
    let T : PhaseSeq d (PhaseGrad d m) →L[ℂ] U :=
      (o z₀).tangent.adjoint.comp (arrayRestrict (modeBall d R) _)
    have heq (z : ℂ) : (o z).tangent = (o z₀).tangent := rfl
    unfold w
    simp_rw [heq]
    exact hXi.clm_apply ((T.contDiff.contDiffAt.comp z₀ hy').neg)
  have hxj := ((lp.evalCLM ℂ (fun _ : PhaseMode d => PhaseVec (Fin m)) 2 j).contDiff.contDiffAt
    (n := ω)).comp z₀ hx.contDiffAt
  have hyj := ((lp.evalCLM ℂ (fun _ : PhaseMode d => PhaseGrad d m) 2 j).contDiff.contDiffAt
    (n := ω)).comp z₀ hy.contDiffAt
  have hd : ContDiffAt ℂ ω (fun z => x z j -
      ((P z).comp (Graphs.liftGraph (X z))) (Ring.inverse (B z) (v z))) z₀ := by
    exact hxj.sub ((hP.clm_comp hgraph).clm_apply (hBi.clm_apply hv))
  have hq : ContDiffAt ℂ ω (fun z => y z j -
      ((Q z).comp (Graphs.liftGraph (X z))) (Ring.inverse (B z) (w z))) z₀ := by
    exact hyj.sub ((hQ.clm_comp hgraph).clm_apply (hBi.clm_apply hw))
  exact ⟨hd.analyticAt.congr (hacc.mono fun z hz => (finite_state_formula (R := R) (n := n)
      (L z) hz he hn j (x z) (y z)).1.symm),
    hq.analyticAt.congr (hacc.mono fun z hz => (finite_state_formula (R := R) (n := n)
      (L z) hz he hn j (x z) (y z)).2.symm)⟩

end BoundaryLayers.TailAnalytic
