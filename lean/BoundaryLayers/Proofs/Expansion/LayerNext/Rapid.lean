/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.LayerNext.Tail
import BoundaryLayers.Proofs.Expansion.Parameters.Extension
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Functions of `(p,y,t)` which decay with all derivatives, uniformly in the slow variable, and their integrals
along the lines `(p, y - uν, t + u)`. Expansion paper, Section 6.4, Step 1. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers.LayerNext

variable {d m : ℕ} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {U : Set (Point d)}

/-- Slow variable in `U`, all phases, all depths of both signs. -/
@[expose] public def slab (U : Set (Point d)) : Set (Point d × Point d × ℝ) := U ×ˢ univ

public theorem isOpen_slab (hU : IsOpen U) : IsOpen (slab U) := hU.prod isOpen_univ

public theorem mem_slab {z : Point d × Point d × ℝ} : z ∈ slab U ↔ z.1 ∈ U := by simp [slab]

public theorem depthSet_subset_slab : depthSet U ⊆ slab U := fun _ hz => mem_slab.2 hz.1

/-- The direction along which the phase `θ = y + tν` is fixed. -/
@[expose] public def depthDir (ν : Point d) : Point d × Point d × ℝ := (0, -ν, 1)

public theorem add_smul_depthDir (ν : Point d) (z : Point d × Point d × ℝ) (u : ℝ) :
    z + u • depthDir ν = (z.1, z.2.1 - u • ν, z.2.2 + u) := by
  refine Prod.ext (by simp [depthDir]) (Prod.ext ?_ ?_)
  · simp [depthDir, sub_eq_add_neg]
  · simp [depthDir]

public theorem subset_closure_interior_depthSet (hU : IsOpen U) : depthSet U ⊆ closure (interior (depthSet U)) := by
  rintro ⟨p, y, t⟩ hz
  have hsub : U ×ˢ ((univ : Set (Point d)) ×ˢ Ioi (0 : ℝ)) ⊆ interior (depthSet U) :=
    interior_maximal (fun w hw => ⟨hw.1, le_of_lt hw.2.2⟩) (hU.prod (isOpen_univ.prod isOpen_Ioi))
  refine closure_mono hsub ?_
  rw [closure_prod_eq, closure_prod_eq, closure_Ioi]
  exact ⟨subset_closure hz.1, subset_closure (mem_univ _), hz.2⟩

/-- Smooth near `t = 0` on both sides, all derivatives decay faster than every power on `t ≥ 0`, uniformly in the slow
variable. -/
@[expose] public def Rapid (U : Set (Point d)) (f : Point d × Point d × ℝ → F) : Prop :=
  ContDiffOn ℝ ∞ f (slab U) ∧ ∀ r M : ℕ, ∃ B : ℝ, 0 ≤ B ∧
    JetBound (ContinuousLinearMap.id ℝ _) r (depthSet U) (fun z => B * ((1 + z.2.2) ^ M)⁻¹) f

public theorem Rapid.smoothNear (hU : IsOpen U) {f : Point d × Point d × ℝ → F} (hf : Rapid U f) :
    SmoothNear (depthSet U) f := ⟨slab U, isOpen_slab hU, depthSet_subset_slab, hf.1⟩

/-- It is enough to have the bounds with some constants. -/
public theorem rapid_of_bounds {f : Point d × Point d × ℝ → F} (hf : ContDiffOn ℝ ∞ f (slab U))
    (h : ∀ r M : ℕ, ∃ B : ℝ, JetBound (ContinuousLinearMap.id ℝ _) r (depthSet U)
      (fun z => B * ((1 + z.2.2) ^ M)⁻¹) f) : Rapid U f := by
  refine ⟨hf, fun r M => ?_⟩
  obtain ⟨B, hB⟩ := h r M
  refine ⟨max B 0, le_max_right _ _, hB.mono fun z hz => ?_⟩
  have : 0 ≤ z.2.2 := hz.2
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

public theorem Rapid.congr (hU : IsOpen U) {f g : Point d × Point d × ℝ → F} (hf : Rapid U f)
    (hg : ContDiffOn ℝ ∞ g (slab U)) (h : EqOn g f (depthSet U)) : Rapid U g := by
  refine ⟨hg, fun r M => ?_⟩
  obtain ⟨B, hB0, hB⟩ := hf.2 r M
  exact ⟨B, hB0, hB.congr_closure (hf.smoothNear hU) ⟨slab U, isOpen_slab hU, depthSet_subset_slab, hg⟩ h.symm
    (subset_closure_interior_depthSet hU)⟩

public theorem Rapid.dir (hU : IsOpen U) {f : Point d × Point d × ℝ → F} (hf : Rapid U f)
    (v : Point d × Point d × ℝ) : Rapid U fun z => fderiv ℝ f z v := by
  refine rapid_of_bounds (contDiffOn_dir (isOpen_slab hU) hf.1 v) fun r M => ?_
  obtain ⟨B, _, hB⟩ := hf.2 (r + 1) M
  refine ⟨‖v‖ * B, (hB.fderiv_apply (hf.smoothNear hU) v).mono fun z _ => le_of_eq ?_⟩
  ring

public theorem Rapid.word (hU : IsOpen U) {f : Point d × Point d × ℝ → F} (hf : Rapid U f)
    (w : List (Point d × Point d × ℝ)) : Rapid U (word w f) := by
  induction w with
  | nil => exact hf
  | cons v w ih => exact ih.dir hU v

public theorem Rapid.clm (hU : IsOpen U) {f : Point d × Point d × ℝ → F} (hf : Rapid U f) (T : F →L[ℝ] G) :
    Rapid U fun z => T (f z) := by
  refine rapid_of_bounds (T.contDiff.comp_contDiffOn hf.1) fun r M => ?_
  obtain ⟨B, _, hB⟩ := hf.2 r M
  refine ⟨‖T‖ * B, (hB.clm_comp (hf.smoothNear hU) T).mono fun z _ => le_of_eq ?_⟩
  ring

public theorem Rapid.add (hU : IsOpen U) {f g : Point d × Point d × ℝ → F} (hf : Rapid U f) (hg : Rapid U g) :
    Rapid U fun z => f z + g z := by
  refine rapid_of_bounds (hf.1.add hg.1) fun r M => ?_
  obtain ⟨B, _, hB⟩ := hf.2 r M
  obtain ⟨B', _, hB'⟩ := hg.2 r M
  refine ⟨B + B', (hB.add hB' (hf.smoothNear hU) (hg.smoothNear hU)).mono fun z _ => le_of_eq ?_⟩
  ring

public theorem Rapid.sum (hU : IsOpen U) {κ : Type*} [Fintype κ] {f : κ → Point d × Point d × ℝ → F}
    (hf : ∀ k, Rapid U (f k)) : Rapid U fun z => ∑ k, f k z := by
  classical
  have : ∀ s : Finset κ, Rapid U fun z => ∑ k ∈ s, f k z := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      refine rapid_of_bounds contDiffOn_const fun r M => ⟨0, ?_⟩
      exact JetBound.zero fun z _ => by simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a).add hU ih
  exact this Finset.univ

public theorem integrable_inv_sq : IntegrableOn (fun u : ℝ => ((1 + u) ^ 2)⁻¹) (Ioi 0) := by
  refine (integrable_inv_one_add_sq.integrableOn (s := Ioi (0 : ℝ))).mono' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu : (0 : ℝ) < u := hu
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (by nlinarith)

/-- The integrals along the lines `(p, y - uν, t + u)` converge with all derivatives. -/
public theorem Rapid.tailBounded (hU : IsOpen U) {f : Point d × Point d × ℝ → F} (hf : Rapid U f) (ν : Point d) :
    TailBounded (depthDir ν) (slab U) f := by
  have hline : ∀ z ∈ slab U, ∀ u : ℝ, z + u • depthDir ν ∈ slab U := fun z hz u => by
    rw [add_smul_depthDir]
    exact mem_slab.2 (mem_slab.1 hz)
  refine ⟨fun z hz u _ => hline z hz u, fun n z hz => ?_⟩
  obtain ⟨B, hB0, hB⟩ := hf.2 n 2
  obtain ⟨V, hV, hVO, hVc⟩ := local_compact_nhds ((isOpen_slab hU).mem_nhds hz)
  set a : ℝ := |z.2.2| + 1 with ha
  have ha0 : 0 < a := by positivity
  have hcont : ContinuousOn (fun x : (Point d × Point d × ℝ) × ℝ => iteratedFDeriv ℝ n f (x.1 + x.2 • depthDir ν))
      (V ×ˢ Icc 0 a) := by
    have hc : ContinuousOn (iteratedFDeriv ℝ n f) (slab U) := fun x hx =>
      ((hf.1.contDiffAt ((isOpen_slab hU).mem_nhds hx)).continuousAt_iteratedFDeriv
        (by exact_mod_cast le_top)).continuousWithinAt
    exact hc.comp (by fun_prop) fun x hx => hline _ (hVO hx.1) _
  obtain ⟨B₁, hB₁⟩ := (hVc.prod isCompact_Icc).exists_bound_of_continuousOn hcont
  refine ⟨fun u => (max B₁ 0 + B) * (1 + a) ^ 2 * ((1 + u) ^ 2)⁻¹, integrable_inv_sq.const_mul _, ?_⟩
  have ht : ∀ᶠ z' : Point d × Point d × ℝ in 𝓝 z, |z'.2.2| < a := by
    have hc : ContinuousAt (fun z' : Point d × Point d × ℝ => |z'.2.2|) z := by fun_prop
    exact hc.eventually (isOpen_Iio.mem_nhds (show |z.2.2| < a by rw [ha]; linarith))
  filter_upwards [hV, ht] with z' hz' ht' u hu
  have hB1 : 0 ≤ max B₁ 0 := le_max_right _ _
  have h1u : 0 < 1 + u := by linarith
  have habs := abs_lt.1 ht'
  have hsplit : (max B₁ 0 + B) * (1 + a) ^ 2 * ((1 + u) ^ 2)⁻¹ =
      (max B₁ 0) * ((1 + a) ^ 2 * ((1 + u) ^ 2)⁻¹) + B * ((1 + a) ^ 2 * ((1 + u) ^ 2)⁻¹) := by ring
  have hfrac : 0 ≤ (1 + a) ^ 2 * ((1 + u) ^ 2)⁻¹ := by positivity
  rw [hsplit]
  rcases le_or_gt u a with hua | hua
  · have h1 := hB₁ (z', u) ⟨hz', hu.le, hua⟩
    have h2 : (1 : ℝ) ≤ (1 + a) ^ 2 * ((1 + u) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (by positivity)]
      exact pow_le_pow_left₀ h1u.le (by linarith) 2
    have h3 : max B₁ 0 ≤ max B₁ 0 * ((1 + a) ^ 2 * ((1 + u) ^ 2)⁻¹) := le_mul_of_one_le_right hB1 h2
    exact (h1.trans (le_max_left _ _)).trans (h3.trans (le_add_of_nonneg_right (mul_nonneg hB0 hfrac)))
  · have hzU : z'.1 ∈ U := mem_slab.1 (hVO hz')
    have hd : z' + u • depthDir ν ∈ depthSet U := by
      rw [add_smul_depthDir]
      exact ⟨hzU, by change 0 ≤ z'.2.2 + u; linarith⟩
    have h1 := JetBound.id_iff.1 hB n le_rfl _ hd
    rw [add_smul_depthDir] at h1 ⊢
    refine h1.trans ((mul_le_mul_of_nonneg_left ?_ hB0).trans (le_add_of_nonneg_left (mul_nonneg hB1 hfrac)))
    change ((1 + (z'.2.2 + u)) ^ 2)⁻¹ ≤ _
    have hpos : 0 < 1 + (z'.2.2 + u) := by linarith
    have hle : 1 + u ≤ (1 + a) * (1 + (z'.2.2 + u)) := by nlinarith
    rw [← div_eq_mul_inv, ← div_pow, ← inv_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [inv_eq_one_div, div_le_div_iff₀ hpos h1u, one_mul]
    exact hle

public theorem Rapid.tendsto (_hU : IsOpen U) {f : Point d × Point d × ℝ → F} (hf : Rapid U f) (ν : Point d)
    {z : Point d × Point d × ℝ} (hz : z ∈ slab U) :
    Tendsto (fun u : ℝ => f (z + u • depthDir ν)) atTop (𝓝 0) := by
  obtain ⟨B, _, hB⟩ := hf.2 0 1
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun u : ℝ => B * ((1 + (z.2.2 + u)) ^ 1)⁻¹) atTop (𝓝 0) := by
    rw [← mul_zero B]
    refine Tendsto.const_mul B ?_
    simp only [pow_one]
    refine tendsto_inv_atTop_zero.comp ?_
    exact tendsto_atTop_add_const_left _ _ (tendsto_atTop_add_const_left _ _ tendsto_id)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (-z.2.2)] with u hu
  have hd : z + u • depthDir ν ∈ depthSet U := by
    rw [add_smul_depthDir]
    exact ⟨mem_slab.1 hz, by change 0 ≤ z.2.2 + u; linarith⟩
  have := hB.norm_apply hd
  rw [add_smul_depthDir] at this ⊢
  exact this

/-- The integral along the lines decays as well. -/
public theorem Rapid.tailInt [CompleteSpace F] (hU : IsOpen U) {f : Point d × Point d × ℝ → F} (hf : Rapid U f)
    (ν : Point d) : Rapid U (tailInt (depthDir ν) f) := by
  have hO := isOpen_slab hU
  have ht := hf.tailBounded hU ν
  refine rapid_of_bounds (contDiffOn_tailInt hO hf.1 ht) fun r M => ?_
  obtain ⟨B, hB0, hB⟩ := hf.2 r (M + 2)
  refine ⟨B * ∫ u in Ioi (0 : ℝ), ((1 + u) ^ 2)⁻¹, fun n hn z hz => ?_⟩
  have hz2 : 0 ≤ z.2.2 := hz.2
  have hg : IntegrableOn (fun u : ℝ => B * ((1 + z.2.2) ^ M)⁻¹ * ((1 + u) ^ 2)⁻¹) (Ioi 0) :=
    integrable_inv_sq.const_mul _
  refine (norm_iteratedFDeriv_tailInt_le hO hf.1 ht _ n (depthSet_subset_slab hz) hg fun u hu => ?_).trans
    (le_of_eq ?_)
  · have hd : z + u • depthDir ν ∈ depthSet U := by
      rw [add_smul_depthDir]
      exact ⟨hz.1, by change 0 ≤ z.2.2 + u; linarith⟩
    refine (hB n hn _ hd).trans ?_
    rw [add_smul_depthDir, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hB0
    change ((1 + (z.2.2 + u)) ^ (M + 2))⁻¹ ≤ _
    rw [← mul_inv, pow_add]
    refine inv_anti₀ (by positivity) (mul_le_mul ?_ ?_ (by positivity) (by positivity))
    · exact pow_le_pow_left₀ (by linarith) (by linarith) M
    · exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  · rw [integral_const_mul]
    ring

/-- Extension across the depth zero. -/
public theorem exists_extension {m : ℕ} (hU : IsOpen U) {f : LayerField d m} (hf : SmoothNear (depthSet U) f)
    (hp : ∀ p ∈ U, ∀ t ≥ 0, Periodic fun y => f (p, y, t)) :
    ∃ g : LayerField d m, ContDiffOn ℝ ∞ g (slab U) ∧ (∀ p t, Periodic fun y => g (p, y, t)) ∧
      EqOn g f (depthSet U) := by
  obtain ⟨O, _, hsub, hs⟩ := hf
  exact Parameters.periodic_extension hU f (hs.mono hsub) hp

end BoundaryLayers.LayerNext
