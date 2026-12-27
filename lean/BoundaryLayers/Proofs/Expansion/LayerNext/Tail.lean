/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.LayerNext.Words
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The integral of a function along a half-line in a fixed direction. Expansion paper, Section 6.4, Step 1. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers.LayerNext

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The integral `∫₀^∞ f (z + u e) du`. -/
@[expose] public def tailInt (e : E) (f : E → F) (z : E) : F := ∫ u in Ioi (0 : ℝ), f (z + u • e)

/-- All derivatives of `f` along the half-lines in the direction `e` have an integrable bound, locally uniformly. -/
@[expose] public def TailBounded (e : E) (O : Set E) (f : E → F) : Prop :=
  (∀ z ∈ O, ∀ u : ℝ, 0 ≤ u → z + u • e ∈ O) ∧
  ∀ n : ℕ, ∀ z ∈ O, ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧ ∀ᶠ z' in 𝓝 z, ∀ u : ℝ, 0 < u →
    ‖iteratedFDeriv ℝ n f (z' + u • e)‖ ≤ g u

variable {e : E} {O : Set E} {f : E → F}

private theorem line_continuousOn {H : Type*} [NormedAddCommGroup H] {k : E → H} (hk : ContinuousOn k O)
    (hline : ∀ z ∈ O, ∀ u : ℝ, 0 ≤ u → z + u • e ∈ O) {z : E} (hz : z ∈ O) :
    ContinuousOn (fun u : ℝ => k (z + u • e)) (Ioi 0) :=
  hk.comp (by fun_prop) fun u hu => hline z hz u (le_of_lt hu)

private theorem line_aesm {H : Type*} [NormedAddCommGroup H] {k : E → H} (hk : ContinuousOn k O)
    (hline : ∀ z ∈ O, ∀ u : ℝ, 0 ≤ u → z + u • e ∈ O) {z : E} (hz : z ∈ O) :
    AEStronglyMeasurable (fun u : ℝ => k (z + u • e)) (volume.restrict (Ioi 0)) :=
  (line_continuousOn hk hline hz).aestronglyMeasurable measurableSet_Ioi

private theorem continuousOn_iterated (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (n : ℕ) :
    ContinuousOn (iteratedFDeriv ℝ n f) O := fun z hz =>
  ((hf.contDiffAt (hO.mem_nhds hz)).continuousAt_iteratedFDeriv
    (by exact_mod_cast le_top)).continuousWithinAt

/-- Every derivative is integrable along the half-lines. -/
public theorem integrable_line (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (ht : TailBounded e O f) (n : ℕ) {z : E}
    (hz : z ∈ O) : IntegrableOn (fun u : ℝ => iteratedFDeriv ℝ n f (z + u • e)) (Ioi 0) := by
  obtain ⟨g, hg, hb⟩ := ht.2 n z hz
  refine Integrable.mono' hg (line_aesm (continuousOn_iterated hO hf n) ht.1 hz) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact hb.self_of_nhds u hu

/-- One derivative under the integral. -/
private theorem hasFDerivAt_iterated (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (ht : TailBounded e O f) (n : ℕ)
    {z : E} (hz : z ∈ O) :
    HasFDerivAt (fun z => ∫ u in Ioi (0 : ℝ), iteratedFDeriv ℝ n f (z + u • e))
      (∫ u in Ioi (0 : ℝ), fderiv ℝ (iteratedFDeriv ℝ n f) (z + u • e)) z := by
  obtain ⟨g, hg, hb⟩ := ht.2 (n + 1) z hz
  obtain ⟨s, hs, hsb⟩ := eventually_iff_exists_mem.1 (hb.and (hO.mem_nhds hz))
  have hd : ∀ x ∈ O, HasFDerivAt (iteratedFDeriv ℝ n f) (fderiv ℝ (iteratedFDeriv ℝ n f) x) x := fun x hx =>
    ((hf.contDiffAt (hO.mem_nhds hx)).differentiableAt_iteratedFDeriv (m := n)
      (by exact_mod_cast WithTop.coe_lt_top _)).hasFDerivAt
  have hc : ContinuousOn (fderiv ℝ (iteratedFDeriv ℝ n f)) O := fun x hx =>
    ((((hf.contDiffAt (hO.mem_nhds hx)).iteratedFDeriv_right (m := 1) (i := n)
      (by exact_mod_cast le_top)).fderiv_right (m := 0) (by simp)).continuousAt).continuousWithinAt
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := g)
    (F := fun z u => iteratedFDeriv ℝ n f (z + u • e))
    (F' := fun z u => fderiv ℝ (iteratedFDeriv ℝ n f) (z + u • e)) hs ?_ (integrable_line hO hf ht n hz)
    (line_aesm hc ht.1 hz) ?_ hg ?_
  · filter_upwards [hO.mem_nhds hz] with x hx
    exact line_aesm (continuousOn_iterated hO hf n) ht.1 hx
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu x hx
    rw [norm_fderiv_iteratedFDeriv]
    exact (hsb x hx).1 u hu
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu x hx
    have := hd _ (ht.1 x (hsb x hx).2 u (le_of_lt hu))
    exact (hasFDerivAt_comp_add_right (u • e)).2 this

/-- The iterated derivatives are taken under the integral. -/
public theorem iteratedFDeriv_tailInt (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (ht : TailBounded e O f) (n : ℕ) :
    ∀ z ∈ O, iteratedFDeriv ℝ n (tailInt e f) z = ∫ u in Ioi (0 : ℝ), iteratedFDeriv ℝ n f (z + u • e) := by
  induction n with
  | zero =>
    intro z _
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact ((continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.integral_comp_comm _).symm
  | succ n ih =>
    intro z hz
    have he : iteratedFDeriv ℝ n (tailInt e f) =ᶠ[𝓝 z]
        fun z => ∫ u in Ioi (0 : ℝ), iteratedFDeriv ℝ n f (z + u • e) := by
      filter_upwards [hO.mem_nhds hz] with x hx using ih x hx
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    rw [he.fderiv_eq, (hasFDerivAt_iterated hO hf ht n hz).fderiv]
    exact (ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ) (μ := volume.restrict (Ioi (0 : ℝ)))
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) F).symm.toContinuousLinearEquiv
      fun u => fderiv ℝ (iteratedFDeriv ℝ n f) (z + u • e)).symm

public theorem contDiffOn_tailInt (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (ht : TailBounded e O f) :
    ContDiffOn ℝ ∞ (tailInt e f) O := by
  refine contDiffOn_of_differentiableOn fun n _ => ?_
  refine DifferentiableOn.congr (f := fun z => ∫ u in Ioi (0 : ℝ), iteratedFDeriv ℝ n f (z + u • e)) ?_ ?_
  · exact fun z hz => (hasFDerivAt_iterated hO hf ht n hz).differentiableAt.differentiableWithinAt
  · intro z hz
    rw [iteratedFDerivWithin_of_isOpen n hO hz]
    exact iteratedFDeriv_tailInt hO hf ht n z hz

variable [CompleteSpace F]

/-- Bounds in the directions of a linear map pass under the integral. -/
public theorem norm_iteratedFDeriv_tailInt_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f O) (ht : TailBounded e O f) (Λ : V →L[ℝ] E) (n : ℕ) {z : E} (hz : z ∈ O) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioi 0))
    (hb : ∀ u : ℝ, 0 < u → ‖(iteratedFDeriv ℝ n f (z + u • e)).compContinuousLinearMap fun _ => Λ‖ ≤ g u) :
    ‖(iteratedFDeriv ℝ n (tailInt e f) z).compContinuousLinearMap fun _ => Λ‖ ≤ ∫ u in Ioi (0 : ℝ), g u := by
  rw [iteratedFDeriv_tailInt hO hf ht n z hz]
  have h := (ContinuousMultilinearMap.compContinuousLinearMapL (𝕜 := ℝ) (F := F)
    fun _ : Fin n => Λ).integral_comp_comm (integrable_line hO hf ht n hz)
  have h' : ((∫ u in Ioi (0 : ℝ), iteratedFDeriv ℝ n f (z + u • e)).compContinuousLinearMap fun _ => Λ) =
      ∫ u in Ioi (0 : ℝ), (iteratedFDeriv ℝ n f (z + u • e)).compContinuousLinearMap fun _ => Λ := h.symm
  rw [h']
  refine norm_integral_le_of_norm_le hg ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using hb u hu

/-- The derivative along the direction of integration. -/
public theorem fderiv_tailInt (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (ht : TailBounded e O f) {z : E}
    (hz : z ∈ O) (hlim : Tendsto (fun u : ℝ => f (z + u • e)) atTop (𝓝 0)) :
    fderiv ℝ (tailInt e f) z e = -f z := by
  have hline := ht.1 z hz
  have hd : ∀ u : ℝ, 0 ≤ u → HasDerivAt (fun u : ℝ => f (z + u • e)) (fderiv ℝ f (z + u • e) e) u := by
    intro u hu
    have h1 : HasFDerivAt f (fderiv ℝ f (z + u • e)) (z + u • e) :=
      ((hf.contDiffAt (hO.mem_nhds (hline u hu))).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasDerivAt (fun u : ℝ => z + u • e) e u := by
      simpa using ((hasDerivAt_id u).smul_const e).const_add z
    exact h1.comp_hasDerivAt u h2
  have hfd : ∀ x ∈ O, iteratedFDeriv ℝ 1 f x (fun _ => e) = fderiv ℝ f x e := fun x _ => by
    simp [iteratedFDeriv_one_apply]
  have hint1 := integrable_line hO hf ht 1 hz
  have hint : IntegrableOn (fun u : ℝ => fderiv ℝ f (z + u • e) e) (Ioi 0) := by
    have h := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => E) F fun _ => e).integrable_comp hint1
    refine h.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact hfd _ (hline u (le_of_lt hu))
  have h1 : fderiv ℝ (tailInt e f) z e = ∫ u in Ioi (0 : ℝ), fderiv ℝ f (z + u • e) e := by
    have h2 := iteratedFDeriv_tailInt hO hf ht 1 z hz
    have h3 := congrArg (fun M => M fun _ => e) h2
    simp only [iteratedFDeriv_one_apply] at h3
    rw [h3, ← ContinuousMultilinearMap.apply_apply (𝕜 := ℝ),
      ← ContinuousLinearMap.integral_comp_comm _ hint1]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact hfd _ (hline u (le_of_lt hu))
  rw [h1, integral_Ioi_of_hasDerivAt_of_tendsto' (fun u hu => hd u hu) hint hlim]
  simp

end BoundaryLayers.LayerNext
