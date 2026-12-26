/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.FlatRegularity
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Localization to the flat patch in PROOF §1.3. The localized fields
are the inputs to full-space smoothing as in SLN L2100–2108. -/

open MeasureTheory Set Filter Metric Function
open scoped ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.FlatWeakTestApproximation

variable {d m : ℕ}

private theorem cutoff_test {D : Set (Point d)} {R r : ℝ} (hr : 0 < r) (hR : r < R)
    {φ : Field d m} (hφ : EnergyTest .dirichlet D φ) :
    ∃ ψ : Field d m, EnergyTest .dirichlet (D ∩ ball 0 R) ψ ∧
      EqOn ψ φ (closedBall 0 r) ∧
      ∀ i, EqOn (derivCoord i ψ) (derivCoord i φ) (closedBall 0 r) := by
  let b : ContDiffBump (0 : Point d) :=
    ⟨(2 * r + R) / 3, (r + 2 * R) / 3, by linarith, by linarith⟩
  let ψ : Field d m := fun x => b x • φ x
  have hsub : tsupport ψ ⊆ tsupport φ :=
    closure_mono fun x hx => by
      contrapose! hx
      simp [ψ, notMem_support.mp hx]
  have hb : tsupport ψ ⊆ tsupport b :=
    closure_mono fun x hx => by
      contrapose! hx
      simp [ψ, notMem_support.mp hx]
  refine ⟨ψ, ⟨b.contDiff.smul hφ.1, b.hasCompactSupport.of_isClosed_subset
    isClosed_closure hb, fun _ x hx => ⟨hφ.2.2 rfl (hsub hx), ?_⟩⟩, ?_, ?_⟩
  · have hx' := hb hx
    rw [b.tsupport_eq] at hx'
    exact closedBall_subset_ball (by change (r + 2 * R) / 3 < R; linarith) hx'
  · intro x hx
    have hx' : x ∈ closedBall 0 b.rIn := closedBall_subset_closedBall
      (by change r ≤ (2 * r + R) / 3; linarith) hx
    simp [ψ, b.one_of_mem_closedBall hx']
  · intro i x hx
    have hxs : x ∈ ball 0 b.rIn := closedBall_subset_ball
      (by change r < (2 * r + R) / 3; linarith) hx
    have hψφ : ψ =ᶠ[𝓝 x] φ := by
      filter_upwards [isOpen_ball.mem_nhds hxs] with y hy
      simp [ψ, b.one_of_mem_closedBall (ball_subset_closedBall hy)]
    exact congrArg (fun L : Point d →L[ℝ] Value m => L (basis i)) hψφ.fderiv_eq

public theorem indicator_closedBall_ae {F : Type*} [Zero F] {D : Set (Point d)}
    {R r : ℝ} (hD : MeasurableSet D) {f : Point d → F}
    (hf : f =ᵐ[volume.restrict ((D ∩ ball 0 R) \ closedBall 0 r)] 0) :
    (D ∩ closedBall 0 r).indicator f =ᵐ[volume.restrict (D ∩ ball 0 R)] f := by
  have hK : MeasurableSet (D ∩ ball 0 R) := hD.inter measurableSet_ball
  have hC := measurableSet_closedBall (x := (0 : Point d)) (ε := r)
  rw [EventuallyEq, ae_restrict_iff' (hK.diff hC)] at hf
  rw [EventuallyEq, ae_restrict_iff' hK]
  filter_upwards [hf] with x hx hxK
  by_cases hxC : x ∈ closedBall (0 : Point d) r
  · exact indicator_of_mem (show x ∈ D ∩ closedBall 0 r from ⟨hxK.1, hxC⟩) _
  · rw [indicator_of_notMem (fun h => hxC h.2), hx ⟨hxK, hxC⟩]
    rfl

public theorem localize_rim {D : Set (Point d)} {R r : ℝ} (hD : MeasurableSet D)
    (hr : 0 < r) (hR : r < R) {u : Field d m} {W : FluxField d m}
    (h : HasWeakGradientOn (D ∩ ball 0 R) u W)
    (hu : u =ᵐ[volume.restrict ((D ∩ ball 0 R) \ closedBall 0 r)] 0)
    (hW : W =ᵐ[volume.restrict ((D ∩ ball 0 R) \ closedBall 0 r)] 0) :
    HasWeakGradientOn D ((D ∩ closedBall 0 r).indicator u)
      ((D ∩ closedBall 0 r).indicator W) := by
  let S := D ∩ closedBall 0 r
  let K := D ∩ ball 0 R
  have hS : MeasurableSet S := hD.inter measurableSet_closedBall
  have hSK : S ⊆ K := inter_subset_inter_right D (closedBall_subset_ball hR)
  have hSD : S ⊆ D := inter_subset_left
  have heqU := indicator_closedBall_ae hD hu
  have heqW := indicator_closedBall_ae hD hW
  have hmem {F : Type} [NormedAddCommGroup F] {f : Point d → F}
      (hf : MemLp f 2 (volume.restrict K)) :
      MemLp (S.indicator f) 2 (volume.restrict D) := by
    rw [memLp_indicator_iff_restrict hS, Measure.restrict_restrict_of_subset hSD]
    exact hf.mono_measure (Measure.restrict_mono hSK le_rfl)
  refine ⟨hmem h.1, hmem h.2.1, ?_⟩
  intro i φ hφ
  obtain ⟨ψ, hψ, hval, hder⟩ := cutoff_test hr hR hφ
  obtain ⟨h₁, h₂, hEq⟩ := h.2.2 i ψ hψ
  have transfer {F G : Type} [Zero F] {f : Point d → F} {g g' : Point d → G}
      (P : F → G → ℝ) (hzero : ∀ v, P 0 v = 0)
      (hf : S.indicator f =ᵐ[volume.restrict K] f)
      (hg : EqOn g g' (closedBall 0 r))
      (hi : Integrable (fun x => P (f x) (g' x)) (volume.restrict K)) :
      Integrable (fun x => P (S.indicator f x) (g x)) (volume.restrict D) ∧
      (∫ x in D, P (S.indicator f x) (g x)) = ∫ x in K, P (f x) (g' x) := by
    have hpoint (k : Point d → G) :
        (fun x => P (S.indicator f x) (k x)) = S.indicator (fun x => P (f x) (k x)) := by
      funext x
      by_cases hx : x ∈ S <;> simp [hx, hzero]
    have hInt (T : Set (Point d)) (hST : S ⊆ T) (k : Point d → G) :
        (∫ x in T, P (S.indicator f x) (k x)) = ∫ x in S, P (f x) (k x) := by
      rw [hpoint, integral_indicator hS, Measure.restrict_restrict_of_subset hST]
    have hfs : EqOn (fun x => P (f x) (g x)) (fun x => P (f x) (g' x)) S :=
      fun x hx => congrArg (P (f x)) (hg hx.2)
    refine ⟨?_, ?_⟩
    · rw [hpoint, integrable_indicator_iff hS, IntegrableOn, Measure.restrict_restrict_of_subset hSD]
      exact (hi.mono_measure (Measure.restrict_mono hSK le_rfl)).congr
        ((ae_restrict_iff' hS).2 (Eventually.of_forall fun x hx => (hfs hx).symm))
    · rw [hInt D hSD, setIntegral_congr_fun hS hfs, ← hInt K hSK]
      exact integral_congr_ae (hf.mono fun x hx => congrArg (fun a => P a (g' x)) hx)
  have hleft := transfer (inner ℝ) (fun _ => by simp)
    heqU (hder i).symm h₁
  have hright := transfer (fun a b => inner ℝ (fluxRow (fun _ => a) i 0) b)
    (fun v => by
      have hz : fluxRow (fun _ : Point d => (0 : Vec (Fin d × Fin m))) i 0 = 0 := by
        ext α
        rfl
      rw [hz]
      simp) heqW hval.symm h₂
  exact ⟨hleft.1, hright.1, hleft.2.trans (hEq.trans (congrArg Neg.neg hright.2.symm))⟩

end BoundaryLayers.FlatWeakTestApproximation
