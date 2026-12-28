/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Phase
import BoundaryLayers.Proofs.Regularity.KernelExpansion.ConeTerm
import BoundaryLayers.Proofs.Regularity.Series.SmoothSum
import BoundaryLayers.Proofs.Regularity.Series.Poles
import all BoundaryLayers.Proofs.Regularity.KernelExpansion.Core
import BoundaryLayers.Proofs.Regularity.LocalForm.Cap

/-! Phase derivatives of kernel series. -/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers.PhaseExpansionProof

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private def phaseDeriv {d : ℕ} (F : E × Point d → W) (z : E × Point d) :
    Point d →L[ℝ] W := fderiv ℝ (fun y => F (z.1, y)) z.2

private theorem phaseDeriv_eq {d : ℕ} {F : E × Point d → W} {U : Set E}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F (U ×ˢ univ))
    {z : E × Point d} (hz : z.1 ∈ U) :
    phaseDeriv F z = (fderiv ℝ F z).comp (ContinuousLinearMap.inr ℝ E (Point d)) := by
  have h := (hF.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩)).differentiableAt
    (by simp)
  have hp : HasFDerivAt (fun y : Point d => (z.1, y))
      (ContinuousLinearMap.inr ℝ E (Point d)) z.2 :=
    (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
  exact (h.hasFDerivAt.comp z.2 hp).fderiv

private theorem phaseDeriv_bound {d : ℕ} {F : E × Point d → W} {U : Set E}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F (U ×ˢ univ)) :
    ContDiffOn ℝ ∞ (phaseDeriv F) (U ×ˢ univ) ∧
      ∀ j z, z.1 ∈ U → ‖iteratedFDeriv ℝ j (phaseDeriv F) z‖ ≤
        ‖iteratedFDeriv ℝ (j + 1) F z‖ := by
  let L := ContinuousLinearMap.compL ℝ (Point d) (E × Point d) W
  let T : ((E × Point d) →L[ℝ] W) →L[ℝ] (Point d →L[ℝ] W) :=
    L.flip (ContinuousLinearMap.inr ℝ E (Point d))
  have hT : ‖T‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    rw [one_mul]
    exact (f.opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg _)
      (ContinuousLinearMap.norm_inr_le_one ..))
  have hO := hU.prod (isOpen_univ : IsOpen (univ : Set (Point d)))
  have heq : EqOn (phaseDeriv F) (T ∘ fderiv ℝ F) (U ×ˢ univ) :=
    fun z hz => phaseDeriv_eq hU hF hz.1
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ F) (U ×ˢ univ) :=
    hF.fderiv_of_isOpen hO (by simp)
  refine ⟨(T.contDiff.comp_contDiffOn hd).congr heq, fun j z hz => ?_⟩
  have hzn := hO.mem_nhds (show z ∈ U ×ˢ univ from ⟨hz, mem_univ _⟩)
  rw [((Filter.eventuallyEq_of_mem hzn heq).iteratedFDeriv ℝ j).eq_of_nhds]
  refine (T.norm_iteratedFDeriv_comp_left (hd.contDiffAt hzn) (by simp)).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_of_le_one_left (norm_nonneg _) hT

private theorem phase_slice_norm {d : ℕ} {F : E × Point d → W} {U : Set E}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F (U ×ˢ univ)) {x : E} (hx : x ∈ U)
    (j : ℕ) (y : Point d) :
    ‖iteratedFDeriv ℝ j (fun t => F (x, t)) y‖ ≤ ‖iteratedFDeriv ℝ j F (x, y)‖ := by
  let G : E × Point d → W := fun z => F ((x, 0) + z)
  let O : Set (E × Point d) := (fun z : E × Point d => (x, 0) + z) ⁻¹' (U ×ˢ univ)
  let L := ContinuousLinearMap.inr ℝ E (Point d)
  have ho : IsOpen O := (hU.prod isOpen_univ).preimage (by fun_prop)
  have hg : ContDiffOn ℝ ∞ G O :=
    hF.comp (by fun_prop) (mapsTo_preimage _ _)
  have hy : L y ∈ O := by simpa [O, L] using hx
  have hi := L.iteratedFDerivWithin_comp_right hg ho.uniqueDiffOn
    (ho.preimage L.continuous).uniqueDiffOn (x := y) hy (i := j) (by simp)
  rw [iteratedFDerivWithin_of_isOpen j (ho.preimage L.continuous) (show y ∈ L ⁻¹' O from hy),
    iteratedFDerivWithin_of_isOpen j ho hy] at hi
  have he : (fun t => F (x, t)) = G ∘ L := by funext t; simp [G, L]
  rw [he, hi, show iteratedFDeriv ℝ j G (L y) = iteratedFDeriv ℝ j F (x, y) by
    rw [show G = fun z => F ((x, 0) + z) from rfl, iteratedFDeriv_comp_add_left]
    simp [L]]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀
      (fun _ _ => norm_nonneg _) (fun _ _ => ContinuousLinearMap.norm_inr_le_one ..)))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem phaseDeriv_periodic {d : ℕ} {F : E × Point d → W}
    (hF : ∀ x, Periodic fun y => F (x, y)) (x : E) :
    Periodic fun y => phaseDeriv F (x, y) := by
  intro y k
  have h : (fun t => F (x, t + lattice k)) = fun t => F (x, t) := funext fun t => hF x t k
  have he := congrArg (fun f : Point d → W => fderiv ℝ f y) h
  change fderiv ℝ (fun t => F (x, t)) (y + lattice k) = _
  exact (fderiv_comp_add_right (f := fun t => F (x, t)) (x := y) (lattice k)).symm.trans he

variable {D : ℕ} [CompleteSpace W]

private theorem kernel_phase_deriv {C e K₀ B K} (hK : KernelSeries (D := D) (W := W) C e K₀ B K) :
    (∀ n, ‖n‖ = 1 → TorusSmooth (K n)) ∧
    KernelSeries (fun j N => C (j + 1) N) e (phaseDeriv K₀) (fun k => phaseDeriv (B k))
      (fun n => fderiv ℝ (K n)) := by
  let I := {k : Fin (D + 1) → ℤ // PrimitiveVector k}
  let N := D + 1 + 2
  let F (n : Point (D + 1)) (k : I) (y : Point (D + 1)) :=
    capCone (direction k.1) (e k.1) (fun z => B k.1 (z, y)) n
  have hS := Series.isOpen_shell (D + 1)
  have hP : IsOpen (polarDomain (Point D)) := isOpen_Ioi.prod (Series.isOpen_shell D)
  have hrestrict {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
      {f : E' × Point (D + 1) → W} {U : Set E'} (hf : ContDiffOn ℝ ∞ f (U ×ˢ univ))
      {x : E'} (hx : x ∈ U) : ContDiff ℝ ∞ (fun y => f (x, y)) := by
    rw [← contDiffOn_univ]
    exact hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y _ => ⟨hx, mem_univ y⟩)
  have hnS (n : Point (D + 1)) (hn : ‖n‖ = 1) : n ∈ shell (D + 1) := by
    norm_num [shell, hn]
  have hterms (n : Point (D + 1)) (k : I) :
      ContDiff ℝ ∞ (F n k) ∧
      (∀ j y, ‖iteratedFDeriv ℝ j (F n k) y‖ ≤ |C j N| * KernelExpansion.major D k.1) ∧
      fderiv ℝ (F n k) = fun y =>
        capCone (direction k.1) (e k.1) (fun z => phaseDeriv (B k.1) (z, y)) n := by
    classical
    let p := (e k.1).toContinuousLinearMap.adjoint n
    by_cases h : 0 < inner ℝ (direction k.1) n
    · by_cases hp : p = 0
      · simp [F, capCone, h, cone, show (e k.1).toContinuousLinearMap.adjoint n = 0 from hp,
          KernelExpansion.major, phaseDeriv, ← Pi.zero_def]
        exact ⟨contDiff_const, fun _ => by positivity⟩
      have hz := Series.coneCoords_mem hp
      let z : ℝ × Point D := (‖p‖, ‖p‖⁻¹ • p)
      have hF : F n k = fun y => ‖p‖ • B k.1 (z, y) := by
        funext y
        simp [F, capCone, h, cone, p, z]
      have hm : z ∈ polarDomain (Point D) := hz
      have hs := hrestrict (hK.profile k.1 k.2) hm
      by_cases hr : 1 / 2 ≤ ‖p‖
      · have he : (fun y => B k.1 (z, y)) = 0 := funext fun y =>
          hK.support k.1 k.2 z hm hr y
        have hf : F n k = 0 := by
          rw [hF]
          change ‖p‖ • (fun y => B k.1 (z, y)) = 0
          rw [he, smul_zero]
        have hg : (fun y => phaseDeriv (B k.1) (z, y)) = 0 := by
          change fderiv ℝ (fun y => B k.1 (z, y)) = 0
          rw [he, fderiv_zero]
        rw [hf]
        simp only [capCone, ite_eq_left h, cone, sub_zero]
        change _ ∧ _ ∧ fderiv ℝ 0 = ‖p‖ • (fun y => phaseDeriv (B k.1) (z, y))
        rw [hg, smul_zero, fderiv_zero]
        exact ⟨contDiff_const, fun j y => by
          change ‖iteratedFDeriv ℝ j (fun _ : Point (D + 1) => (0 : W)) y‖ ≤ _
          simp only [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
          dsimp [KernelExpansion.major]
          positivity, rfl⟩
      refine ⟨hF ▸ hs.const_smul _, fun j y => ?_, ?_⟩
      · rw [hF, iteratedFDeriv_const_smul_apply' (hs.contDiffAt.of_le (by simp)), norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
        refine (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans ?_
        exact (phase_slice_norm hP (hK.profile k.1 k.2) hm j y).trans
          ((hK.profile_bound k.1 k.2 j N _ ⟨hm, mem_univ _⟩).trans
            (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
      · funext y
        rw [hF]
        simp only [capCone, ite_eq_left h, cone, sub_zero]
        change fderiv ℝ (‖p‖ • (fun y => B k.1 (z, y))) y = ‖p‖ • phaseDeriv (B k.1) (z, y)
        exact fderiv_const_smul (hs.differentiable (by simp) y) ‖p‖
    · simp [F, capCone, h, KernelExpansion.major, ← Pi.zero_def]
      exact ⟨contDiff_const, fun _ => by positivity⟩
  have hsum (j : ℕ) : Summable fun k : I => |C j N| * KernelExpansion.major D k.1 :=
    (KernelExpansion.major_summable_all D).mul_left _
  have hss (n : Point (D + 1)) := Series.smooth_sum_on isOpen_univ
    (fun k => (hterms n k).1.contDiffOn) hsum (fun j i x _ => (hterms n i).2.1 j x)
  have hrepr (n : Point (D + 1)) (hn : ‖n‖ = 1) :
      K n = fun y => K₀ (n, y) + ∑' k : I, F n k y := by
    funext y
    rw [show (∑' k : I, F n k y) = K n y - K₀ (n, y) from (hK.hasSum n hn y).tsum_eq,
      add_sub_cancel]
  have hbase (n : Point (D + 1)) (hn : ‖n‖ = 1) := hrestrict hK.smooth (hnS n hn)
  have hsm (n : Point (D + 1)) (hn : ‖n‖ = 1) : ContDiff ℝ ∞ (K n) := by
    rw [hrepr n hn]
    exact (hbase n hn).add (contDiffOn_univ.mp (hss n).1)
  refine ⟨fun n hn => ⟨hsm n hn, fun y k => ?_⟩, ?_⟩
  · rw [hrepr n hn]
    dsimp only
    refine congrArg₂ (· + ·) (hK.periodic n y k) (tsum_congr fun i => ?_)
    simp only [F, capCone, cone]
    split_ifs
    · exact congrArg (_ • ·) (hK.profile_periodic _ _ y k)
    · rfl
  refine ⟨(phaseDeriv_bound hS hK.smooth).1, fun j z hz =>
      ((phaseDeriv_bound hS hK.smooth).2 j z hz.1).trans (hK.bound _ _ hz),
    phaseDeriv_periodic hK.periodic,
    fun k hk => (phaseDeriv_bound hP (hK.profile k hk)).1,
    fun k hk j N z hz => ((phaseDeriv_bound hP (hK.profile k hk)).2 j z hz.1).trans
      (hK.profile_bound k hk _ N z hz),
    fun k => phaseDeriv_periodic (hK.profile_periodic k),
    fun k hk z hz hr y => ?_, fun n hn y => ?_⟩
  · have he : (fun y => B k (z, y)) = 0 := funext fun y => hK.support k hk z hz hr y
    simp [phaseDeriv, he]
  have hf : fderiv ℝ (K n) y - phaseDeriv K₀ (n, y) =
      fderiv ℝ (fun y => ∑' k : I, F n k y) y := by
    rw [hrepr n hn]
    change fderiv ℝ ((fun y => K₀ (n, y)) + fun y => ∑' k : I, F n k y) y - _ = _
    rw [fderiv_add ((hbase n hn).differentiable (by simp) y)
      ((contDiffOn_univ.mp (hss n).1).differentiable (by simp) y)]
    simp [phaseDeriv]
  rw [hf]
  let L := (continuousMultilinearCurryFin1 ℝ (Point (D + 1)) W).symm
  have hs := ((hsum 1).of_norm_bounded (fun k => (hterms n k).2.1 1 y)).hasSum
  have ht := L.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasSum hs
  have he (f : Point (D + 1) → W) :
      L.symm (iteratedFDeriv ℝ 1 f y) = fderiv ℝ f y := by
    ext v
    exact iteratedFDeriv_one_apply (fun _ => v)
  rw [← (hss n).2 1 y (mem_univ y)] at ht
  have ht' : HasSum (fun k : I => fderiv ℝ (F n k) y)
      (fderiv ℝ (fun y => ∑' k : I, F n k y) y) := by
    simpa only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv, he]
      using ht
  exact ht'.congr_fun fun k => (congrFun (hterms n k).2.2 y).symm

end BoundaryLayers.PhaseExpansionProof
