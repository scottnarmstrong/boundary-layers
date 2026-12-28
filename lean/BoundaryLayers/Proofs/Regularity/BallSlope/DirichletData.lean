/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Tail
public import BoundaryLayers.Proofs.Regularity.BallSlope.Flows
public import BoundaryLayers.Proofs.Regularity.BallSlope.Modes

/-! The fast potential and its residual trace. -/

open Set Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace BoundaryLayers.BallSlope

open Ball

variable {D m R : ℕ} {ell M : ℝ}
  (L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m))
  (k : PhaseMode (D + 1)) (x : PhaseSeq (D + 1) (PhaseVec (Fin m)))

local notation "d₀" => (D + 1)
local notation "ν₀" => direction k
local notation "J" => nonzeroModes d₀ R
local notation "F" => activeModes R ν₀
local notation "U" => ModeArray J (PhaseVec (Fin m))
local notation "V" => ModeArray F (PhaseVec (Fin m))
local notation "ι₀" => (includeArray F J : V →L[ℂ] U)
local notation "π₀" => ContinuousLinearMap.adjoint ι₀

public theorem fast_dirichlet_data (hL : PhaseAccretive ell M L) (hell : 0 < ell) (hk : k ≠ 0) :
    ∃ (δ : ℝ) (v h : Point d₀ → U), 0 < δ ∧
      ContDiffOn ℝ ∞ v (Metric.ball ν₀ δ) ∧ ContDiffOn ℝ ∞ h (Metric.ball ν₀ δ) ∧
      (∀ n ∈ Metric.ball ν₀ δ, π₀ (arrayRestrict J _ x - v n) = 0) ∧
      (∀ n ∈ Metric.ball ν₀ δ, ‖n‖ = 1 → activeModes R n = J →
        h n = forwardGraph (ballOps L R J n).generator (v n)) ∧
      ballFlux L R ν₀ x = arrayExtend J _ (h ν₀) ∧
      (∀ y : U, π₀ y = 0 → inner ℂ (h ν₀) y = 0) ∧
      ∀ j : slowModes R ν₀,
        (arrayRestrict J _ x - v ν₀) ⟨j, slowModes_subset R ν₀ j.2⟩ = ballTail L R ν₀ x j := by
  obtain ⟨δ, B, hδ, hB, P, H, X, g, hP, hH, hX, hH0, hfast⟩ :=
    fast_frame (R := R) L k hell hL hk
  let f := arrayRestrict F (PhaseVec (Fin m)) x
  let v := fun n => ι₀ f + P n f
  let h := fun n => ι₀ (X n f) + H n f
  have hν : ‖ν₀‖ = 1 := direction_unit hk
  have hνδ : ν₀ ∈ Metric.ball ν₀ δ := Metric.mem_ball_self hδ
  have hstate (n : Point d₀) (hn : n ∈ Metric.ball ν₀ δ) :
      let A := (ballOps L R J (unitNormal n)).generator
      ∃ C, ∀ t ≥ 0, ‖evolve A (v n, h n) t‖ ≤ C * Real.exp (-(t * B⁻¹)) := by
    dsimp only
    let A := (ballOps L R J (unitNormal n)).generator
    let S : V →L[ℂ] U × U := (ι₀ + P n).prod ((ι₀).comp (X n) + H n)
    exact ⟨‖S‖ * B * ‖f‖, fun t ht => evolve_bound A (g n) S (hfast n hn).2.2.1
      (hfast n hn).2.2.2 f t ht⟩
  have hbaseinv (u : V) : (ballOps L R J ν₀).generator (ι₀ u + P ν₀ u, ι₀ (X ν₀ u)) =
      (ι₀ (g ν₀ u) + P ν₀ (g ν₀ u), ι₀ (X ν₀ (g ν₀ u))) := by
    simpa only [unitNormal_unit hν, hH0, zero_apply, add_zero] using (hfast ν₀ hνδ).2.2.1 u
  have hbasep (u : V) : π₀ (P ν₀ u) = 0 := (hfast ν₀ hνδ).2.1 u |>.1
  have hbaseh : h ν₀ = ι₀ (X ν₀ f) := by simp only [h, hH0, zero_apply, add_zero]
  let Z := evolve (ballOps L R J ν₀).generator (v ν₀, h ν₀)
  let Z' := evolve (ballOps L R F ν₀).generator (f, X ν₀ f)
  have hZ (t : ℝ) : (π₀ (Z t).1, π₀ (Z t).2) = Z' t ∧ (Z t).2 = ι₀ (π₀ (Z t).2) := by
    simpa only [Z, Z', v, hbaseh] using restrict_evolve_at_pole ν₀ L (P ν₀) (X ν₀) (g ν₀)
      hbaseinv hbasep f t
  obtain ⟨C, hC'⟩ := hstate ν₀ hνδ
  have hC : ∀ t ≥ 0, ‖Z t‖ ≤ C * Real.exp (-(t * B⁻¹)) := by
    simpa only [Z, unitNormal_unit hν] using hC'
  have hZ₀ : Tendsto Z atTop (𝓝 0) := decay_limit (inv_pos.mpr hB) hC
  have hZ'₀ : Tendsto Z' atTop (𝓝 0) := by
    have hpr : Continuous (fun z : U × U => (π₀ z.1, π₀ z.2)) :=
      ((π₀).continuous.comp continuous_fst).prodMk ((π₀).continuous.comp continuous_snd)
    have hlim := (hpr.tendsto (0 : U × U)).comp hZ₀
    have hlim' := hlim.congr (fun t => (hZ t).1)
    simpa only [Prod.fst_zero, Prod.snd_zero, map_zero, Prod.mk_zero_zero] using hlim'
  obtain ⟨K, hK, hd⟩ := ball_dissipative hL hell hν
    ((activeModes_subset R ν₀).trans (nonzeroModes_subset _ _))
    (fun j hj => (Finset.mem_filter.mp hj).2)
  have hgraph : X ν₀ f = forwardGraph (ballOps L R F ν₀).generator f := by
    have hg := forward_unique hK hd (z := Z') (evolve_deriv _ _) hZ'₀
    have hz0 : Z' 0 = (f, X ν₀ f) := evolve_zero _ _
    rwa [hz0] at hg
  have hBall (t : ℝ) : Z' t = ballState L R ν₀ x t := by
    change evolve (ballOps L R F ν₀).generator (f, X ν₀ f) t = _
    rw [hgraph]
    rfl
  refine ⟨δ, v, h, hδ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hp := ((ContinuousLinearMap.apply ℂ U f).restrictScalars ℝ).contDiff.comp_contDiffOn hP
    exact contDiffOn_const.add hp
  · have hx := ((ContinuousLinearMap.apply ℂ V f).restrictScalars ℝ).contDiff.comp_contDiffOn hX
    have hh := ((ContinuousLinearMap.apply ℂ U f).restrictScalars ℝ).contDiff.comp_contDiffOn hH
    exact (((ι₀).restrictScalars ℝ).contDiff.comp_contDiffOn hx).add hh
  · intro n hn
    have hres : π₀ (arrayRestrict J (PhaseVec (Fin m)) x) = f := by
      ext j
      rw [include_adjoint_apply, dite_eq_left (activeModes_subset _ _ j.2),
        Ball.restrict_apply, show f j = x j from Ball.restrict_apply _ _ _]
    change π₀ (arrayRestrict J _ x - (ι₀ f + P n f)) = 0
    rw [map_sub, map_add, hres, fast_restrict_include ν₀, (hfast n hn).2.1 f |>.1, add_zero, sub_self]
  · intro n hn hnu hnJ
    obtain ⟨K', hK', hd'⟩ := ball_dissipative hL hell hnu (nonzeroModes_subset _ _)
      (fun j hj => by
        have hj' : j ∈ activeModes R n := hnJ.symm ▸ hj
        exact (Finset.mem_filter.mp hj').2)
    obtain ⟨C', hC'⟩ := hstate n hn
    rw [unitNormal_unit hnu] at hC'
    have hlimit := decay_limit (inv_pos.mpr hB) hC'
    have h := forward_unique hK' hd' (evolve_deriv _ _) hlimit
    rwa [evolve_zero] at h
  · rw [hbaseh, hgraph]
    change arrayExtend F _ (forwardGraph (ballOps L R F ν₀).generator f) =
      arrayExtend J _ (includeArray F J (forwardGraph (ballOps L R F ν₀).generator f))
    exact (extend_restrict_extend (activeModes_subset R ν₀) _).symm
  · intro y hy
    rw [hbaseh, ← adjoint_inner_right, hy, inner_zero_right]
  · intro j
    let i : J := ⟨j, slowModes_subset R ν₀ j.2⟩
    let iB : modeBall d₀ R := ⟨j, nonzeroModes_subset _ _ i.2⟩
    let o := ballOps L R J ν₀
    let u := fun t => (Z t).1 i
    let E := (PiLp.proj (𝕜 := ℂ) 2 (fun _ : modeBall d₀ R => PhaseVec (Fin m)) iB).comp o.slope
    let w := fun t => E (Z t)
    have hder (t : ℝ) :
        HasDerivAt u ((Complex.I * (phaseA ν₀ j : ℂ)) • u t + w t) t := by
      let A := ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : J => PhaseVec (Fin m)) i).comp
        (ContinuousLinearMap.fst ℂ U U)).restrictScalars ℝ
      change HasDerivAt _ ((Complex.I * (phaseA ν₀ i : ℂ)) • (Z t).1 i + o.slope (Z t) iB) t
      rw [← modal_potential ν₀ L (nonzeroModes_subset _ _) (Z t) i]
      exact A.hasFDerivAt.comp_hasDerivAt t (evolve_deriv _ _ t)
    have hu0 : Tendsto u atTop (𝓝 0) := by
      have ha := ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : J => PhaseVec (Fin m)) i).continuous.tendsto 0).comp
        ((continuous_fst.tendsto (0 : U × U)).comp hZ₀)
      change Tendsto (⇑(PiLp.proj (𝕜 := ℂ) 2 (fun _ : J => PhaseVec (Fin m)) i) ∘ Prod.fst ∘ Z) atTop (𝓝 0)
      simpa only [Prod.fst_zero, map_zero] using ha
    have hwc : Continuous w :=
      E.continuous.comp (continuous_iff_continuousAt.mpr fun t => (evolve_deriv _ _ t).continuousAt)
    have hwB (t : ℝ) (ht : 0 ≤ t) : ‖w t‖ ≤ (‖E‖ * C) * Real.exp (-(t * B⁻¹)) := by
      exact ((le_opNorm E (Z t)).trans (mul_le_mul_of_nonneg_left (hC t ht) (norm_nonneg E))).trans_eq
        (mul_assoc _ _ _).symm
    have hi := integrate_dephased (inv_pos.mpr hB) hwc hder hu0 hwB
    have hw (t : ℝ) : w t =
        arrayExtend (modeBall d₀ R) _ ((ballOps L R F ν₀).slope (ballState L R ν₀ x t)) j := by
      change o.slope (Z t) iB = _
      rw [extend_apply, dite_eq_left iB.2, ← hBall, ← (hZ t).1, ← slope_at_pole ν₀ L, ← (hZ t).2]
    rw [show u 0 = v ν₀ i by simp only [u, Z, evolve_zero]] at hi
    simp_rw [hw] at hi
    rw [ballTail, hi, PiLp.sub_apply, Ball.restrict_apply, sub_eq_add_neg]

end BoundaryLayers.BallSlope
