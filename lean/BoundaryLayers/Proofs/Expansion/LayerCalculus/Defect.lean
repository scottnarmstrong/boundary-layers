/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.LayerCalculus.Basic
public import BoundaryLayers.Proofs.Expansion.JetCalculus.Composition
public import BoundaryLayers.Proofs.Expansion.JetCalculus.Conversion
public import BoundaryLayers.Proofs.Expansion.JetCalculus.Product
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Normed.Operator.Prod

/-! The operator `R` on layer fields. Expansion paper, Lemma 4.1 (i). -/

open MeasureTheory Set Filter Metric
open scoped BigOperators ContDiff ENNReal Topology Nat

noncomputable section

namespace BoundaryLayers.LayerCalculus

variable {d m : ℕ} {Ω : SmoothDomain d} (col : Collar Ω)

/-! ## Smooth coefficients of the slow and the scaled depth variable -/

/-- The set on which the coefficients are smooth. -/
private def tube : Set (Point d × ℝ) := thickening (2 * col.radius) Ω.boundary ×ˢ univ

private theorem isOpen_tube : IsOpen (tube col) := isOpen_thickening.prod isOpen_univ

private theorem coeff_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Point d × ℝ → F}
    (hK : ContDiffOn ℝ ∞ K (tube col))
    (h0 : ∀ x ∈ thickening (2 * col.radius) Ω.boundary, ∀ s : ℝ, 7 * col.radius / 8 < |s| → K (x, s) = 0)
    (r : ℕ) : ∃ C ≥ 0, JetBound (ContinuousLinearMap.id ℝ (Point d × ℝ)) r (col.region ×ˢ univ)
      (fun _ => C) K := by
  have h1 (i : ℕ) : ∃ C ≥ 0, ∀ x ∈ col.region, ∀ s : ℝ, ‖iteratedFDeriv ℝ i K (x, s)‖ ≤ C := by
    have hsub : cthickening col.radius Ω.boundary ×ˢ Icc (-col.radius) col.radius ⊆ tube col :=
      prod_mono (cthickening_subset_thickening' (by linarith [col.radius_pos])
        (by linarith [col.radius_pos]) _) (subset_univ _)
    have hcont : ContinuousOn (iteratedFDeriv ℝ i K) (tube col) :=
      (hK.continuousOn_iteratedFDerivWithin (m := i) (mod_cast le_top)
        (isOpen_tube col).uniqueDiffOn).congr
        (fun x hx => (iteratedFDerivWithin_of_isOpen i (isOpen_tube col) hx).symm)
    have hcpt : IsCompact Ω.boundary :=
      Ω.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
    obtain ⟨C, hC⟩ := ((hcpt.cthickening (r := col.radius)).prod
      (isCompact_Icc (a := -col.radius) (b := col.radius))).exists_bound_of_continuousOn (hcont.mono hsub)
    refine ⟨max C 0, le_max_right _ _, fun x hx s => ?_⟩
    by_cases hs : |s| ≤ col.radius
    · exact (hC (x, s) ⟨thickening_subset_cthickening _ _ hx, abs_le.1 hs⟩).trans (le_max_left _ _)
    · have hO : IsOpen (thickening (2 * col.radius) Ω.boundary ×ˢ {s : ℝ | 7 * col.radius / 8 < |s|}) :=
        isOpen_thickening.prod (isOpen_lt continuous_const continuous_abs)
      have he : K =ᶠ[𝓝 (x, s)] fun _ => 0 := by
        filter_upwards [hO.mem_nhds ⟨region_subset col hx, show 7 * col.radius / 8 < |s| by
          linarith [col.radius_pos, not_le.1 hs]⟩] with w hw
        exact h0 w.1 hw.1 w.2 hw.2
      rw [(he.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_fun_zero]
      simp
  choose C hC0 hC using h1
  refine ⟨∑ i ∈ Finset.range (r + 1), C i, Finset.sum_nonneg fun i _ => hC0 i, fun i hi z hz => ?_⟩
  refine (le_of_eq (congrArg norm ?_)).trans ((hC i z.1 hz.1 z.2).trans
    (Finset.single_le_sum (fun j _ => hC0 j) (Finset.mem_range.2 (by lia))))
  exact ContinuousMultilinearMap.ext fun _ => rfl

private def depthScale (ε : ℝ) : Point d × Point d × ℝ →L[ℝ] Point d × ℝ :=
  (ContinuousLinearMap.fst ℝ (Point d) (Point d × ℝ)).prod
    (ε • (ContinuousLinearMap.snd ℝ (Point d) ℝ).comp (ContinuousLinearMap.snd ℝ (Point d) (Point d × ℝ)))

private theorem norm_depthScale_comp {ε lam : ℝ} (hε : |ε| ≤ 1) (hl : |lam| ≤ 1) :
    ‖(depthScale (d := d) ε).comp (slowScale d (Point d × ℝ) lam)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
  rw [one_mul]
  change ‖(lam • w.1, ε * w.2.2)‖ ≤ ‖w‖
  rw [Prod.norm_def, Prod.norm_def, Prod.norm_def]
  refine max_le_max ?_ (le_max_of_le_right ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hl
  · rw [norm_mul, Real.norm_eq_abs ε]
    exact mul_le_of_le_one_left (norm_nonneg _) hε

private theorem smoothNear_coeff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Point d × ℝ → F}
    (hK : ContDiffOn ℝ ∞ K (tube col)) (ε : ℝ) :
    SmoothNear (layerSet col) (fun z => K (z.1, ε * z.2.2)) := by
  refine ⟨depthScale ε ⁻¹' tube col, (isOpen_tube col).preimage (depthScale ε).continuous,
    fun z hz => ⟨region_subset col hz.1, mem_univ _⟩, ?_⟩
  exact hK.comp (depthScale ε).contDiff.contDiffOn fun _ h => h

private theorem coeff_jet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Point d × ℝ → F}
    (hK : ContDiffOn ℝ ∞ K (tube col)) {r : ℕ} {C : ℝ}
    (h : JetBound (ContinuousLinearMap.id ℝ (Point d × ℝ)) r (col.region ×ˢ univ) (fun _ => C) K)
    (ε lam : ℝ) : JetBound (slowScale d (Point d × ℝ) lam) r (layerSet col)
      (fun _ => max 1 ‖(depthScale (d := d) ε).comp (slowScale d (Point d × ℝ) lam)‖ ^ r * C)
      (fun z => K (z.1, ε * z.2.2)) := by
  have sK : SmoothNear (col.region ×ˢ univ) K :=
    ⟨tube col, isOpen_tube col, prod_mono (region_subset col) Subset.rfl, hK⟩
  have h1 := h.comp_dir ((depthScale (d := d) ε).comp (slowScale d (Point d × ℝ) lam))
  have h2 := JetBound.comp_linear h1 sK (depthScale ε) (slowScale d (Point d × ℝ) lam) rfl
  exact h2.mono_set fun z hz => ⟨hz.1, mem_univ _⟩

/-! ## The coefficient of the slow derivatives in `R` -/

/-- `κ(s) dπ(p - s n(p)) e_i`, at the foot `p`. -/
private def slowCoeff (i : Fin d) (j : Fin d) (w : Point d × ℝ) : ℝ :=
  col.κ w.2 * fderiv ℝ col.foot (col.foot w.1 - w.2 • col.normalField w.1) (basis i) j

private theorem contDiffOn_slowCoeff (i j : Fin d) : ContDiffOn ℝ ∞ (slowCoeff col i j) (tube col) := by
  rintro ⟨x, s⟩ hx
  refine ContDiffAt.contDiffWithinAt ?_
  have hx1 : x ∈ thickening (2 * col.radius) Ω.boundary := hx.1
  by_cases hs : |s| < 2 * col.radius
  · have hp := col.foot_mem_boundary hx1
    have hmem : col.foot x - s • col.normalField x ∈ thickening (2 * col.radius) Ω.boundary := by
      refine mem_thickening_iff.2 ⟨col.foot x, hp, ?_⟩
      have hn : ‖col.normalField x‖ = 1 := Collar.norm_normal_of_mem hp
      rwa [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hn, mul_one, Real.norm_eq_abs]
    have hin : ContDiffAt ℝ ∞ (fun w : Point d × ℝ => col.foot w.1 - w.2 • col.normalField w.1) (x, s) :=
      ((col.contDiffAt_foot hx1).comp (x, s) (contDiffAt_fst (𝕜 := ℝ) (p := (x, s)))).sub
        (contDiffAt_snd.smul (ContDiffAt.comp (g := col.normalField) (f := Prod.fst) (x, s)
          (col.contDiffAt_normalField hx1) contDiffAt_fst))
    have hD : ContDiffAt ℝ ∞ (fderiv ℝ col.foot) (col.foot x - s • col.normalField x) :=
      (col.contDiffAt_foot hmem).fderiv_right (by simp)
    have h1 := (hD.comp (x, s) hin).clm_apply (contDiffAt_const (c := basis i))
    have h2 := (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp (x, s) h1
    exact (col.smooth_cutoffs.2.1.contDiffAt.comp (x, s) contDiffAt_snd).mul h2
  · have hO : IsOpen {w : Point d × ℝ | 7 * col.radius / 8 < |w.2|} :=
      isOpen_lt continuous_const continuous_snd.abs
    have he : slowCoeff col i j =ᶠ[𝓝 (x, s)] fun _ => 0 := by
      filter_upwards [hO.mem_nhds (show 7 * col.radius / 8 < |s| by
        linarith [col.radius_pos, not_lt.1 hs])] with w hw
      rw [slowCoeff, col.κ_spec.2 w.2 (le_of_lt hw), zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq he

private theorem slowCoeff_vanish (i j : Fin d) (x : Point d) (s : ℝ) (hs : 7 * col.radius / 8 < |s|) :
    slowCoeff col i j (x, s) = 0 := by
  rw [slowCoeff, col.κ_spec.2 s hs.le, zero_mul]

/-- The derivative of the coefficient in the depth. -/
private def slowCoeff' (i j : Fin d) (w : Point d × ℝ) : ℝ := fderiv ℝ (slowCoeff col i j) w (0, 1)

private theorem contDiffOn_slowCoeff' (i j : Fin d) : ContDiffOn ℝ ∞ (slowCoeff' col i j) (tube col) :=
  ((contDiffOn_slowCoeff col i j).fderiv_of_isOpen (isOpen_tube col) (by simp)).clm_apply contDiffOn_const

private theorem slowCoeff'_vanish (i j : Fin d) (x : Point d) (s : ℝ) (hs : 7 * col.radius / 8 < |s|) :
    slowCoeff' col i j (x, s) = 0 := by
  have hO : IsOpen {w : Point d × ℝ | 7 * col.radius / 8 < |w.2|} :=
    isOpen_lt continuous_const continuous_snd.abs
  have he : slowCoeff col i j =ᶠ[𝓝 (x, s)] fun _ => 0 := by
    filter_upwards [hO.mem_nhds hs] with w hw
    exact slowCoeff_vanish col i j w.1 w.2 hw
  rw [slowCoeff', he.fderiv_eq, fderiv_fun_const]
  rfl

/-! ## The general form of the operator -/

private def op (ε : ℝ) (a : Point d → ℝ) (c : Fin d → Point d × ℝ → ℝ) (F : LayerField d m)
    (z : Point d × Point d × ℝ) : Value m :=
  a z.1 • fderiv ℝ F (footMap col z) (0, 0, 1) +
    ε • ∑ j, c j (z.1, ε * z.2.2) • fderiv ℝ F (footMap col z) (basis j, 0, 0)

private def normalCoeff (ν : Point d) (i : Fin d) (x : Point d) : ℝ := ν i - col.normalField x i

private theorem defect_eq (ε : ℝ) (ν : Point d) (i : Fin d) (F : LayerField d m) :
    defect col ε ν i F = op col ε (normalCoeff col ν i) (slowCoeff col i) F := by
  funext z
  have hv : ∀ v : Point d, ((v, 0, 0) : Point d × Point d × ℝ) = ∑ j, v j • (basis j, 0, 0) := fun v => by
    have h1 : ∑ j, v j • basis j = v := by
      simpa [basis] using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum, h1]
    · simp [Prod.snd_sum]
  unfold defect op
  dsimp only
  rw [hv, map_sum, Finset.smul_sum, Finset.smul_sum]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
  rw [map_smul, smul_smul, smul_smul]
  refine congrArg₂ (· • ·) ?_ rfl
  change ε * col.κ (ε * z.2.2) * fderiv ℝ col.foot (col.foot z.1 - (ε * z.2.2) • col.normalField z.1)
    (basis i) j = ε * slowCoeff col i j (z.1, ε * z.2.2)
  rw [slowCoeff, mul_assoc]

private theorem smoothNear_normalCoeff (ν : Point d) (i : Fin d) :
    SmoothNear (layerSet col) (fun z => normalCoeff col ν i z.1) := by
  refine ⟨Prod.fst ⁻¹' thickening (2 * col.radius) Ω.boundary,
    isOpen_thickening.preimage continuous_fst, fun z hz => region_subset col hz.1, ?_⟩
  have h : ContDiffOn ℝ ∞ (fun x => col.normalField x i) (thickening (2 * col.radius) Ω.boundary) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn col.contDiffOn_normalField
  exact contDiffOn_const.sub (h.comp contDiffOn_fst fun _ h => h)

private theorem smoothNear_slow {F : LayerField d m} (sF : SmoothNear (layerSet col) F)
    (w : Point d × Point d × ℝ) :
    SmoothNear (layerSet col) (fun z => fderiv ℝ F (footMap col z) w) :=
  SmoothNear.comp_mapsTo (sF.fderiv_apply w) (smoothNear_footMap col) fun _ h => footMap_mem col h

private theorem smoothNear_op {F : LayerField d m} (sF : SmoothNear (layerSet col) F) (ε : ℝ)
    (ν : Point d) (i : Fin d) {c : Fin d → Point d × ℝ → ℝ} (hc : ∀ j, ContDiffOn ℝ ∞ (c j) (tube col)) :
    SmoothNear (layerSet col) (op col ε (normalCoeff col ν i) c F) := by
  have h1 := (smoothNear_normalCoeff col ν i).bilinear (smoothNear_slow col sF (0, 0, 1))
    (ContinuousLinearMap.lsmul ℝ ℝ)
  have h2 := SmoothNear.finset_sum (S := layerSet col) Finset.univ fun j _ =>
    (smoothNear_coeff col (hc j) ε).bilinear (smoothNear_slow col sF (basis j, 0, 0))
      (ContinuousLinearMap.lsmul ℝ ℝ)
  obtain ⟨U, hU, hSU, hu⟩ := h1
  obtain ⟨V, hV, hSV, hv⟩ := h2
  exact ⟨U ∩ V, hU.inter hV, subset_inter hSU hSV,
    (hu.mono inter_subset_left).add ((hv.mono inter_subset_right).const_smul ε)⟩

private theorem isLayerField_defect {S : Set (Point d)} (hS : IsClosed S) {F : LayerField d m}
    (hF : IsLayerField col S F) (ε : ℝ) (ν : Point d) (i : Fin d) :
    IsLayerField col S (defect col ε ν i F) where
  smooth := by
    rw [defect_eq]
    exact smoothNear_op col hF.smooth ε ν i (contDiffOn_slowCoeff col i)
  periodic p hp t ht y k := by
    have h := fderiv_periodic col hF (z := footMap col (p, y, t)) (footMap_mem col ⟨hp, ht⟩) k
    change fderiv ℝ F (col.foot p, y + lattice k, t) = fderiv ℝ F (col.foot p, y, t) at h
    unfold defect
    dsimp only
    rw [h]
  foot z hz := by
    unfold defect
    dsimp only
    rw [col.foot_foot (region_subset col hz.1)]
  support z hz h := by
    have h0 : fderiv ℝ F (col.foot z.1, z.2) = 0 := by
      refine fderiv_vanish col hS hF (footMap_mem col hz) ?_
      change col.foot (col.foot z.1) ∉ S
      rwa [col.foot_foot (region_subset col hz.1)]
    unfold defect
    dsimp only
    rw [h0]
    simp

/-- `R` of a smooth field is smooth, whether or not the field is a layer field. -/
public theorem smoothNear_defect {F : LayerField d m} (sF : SmoothNear (layerSet col) F) (ε : ℝ)
    (ν : Point d) (i : Fin d) : SmoothNear (layerSet col) (defect col ε ν i F) := by
  rw [defect_eq]
  exact smoothNear_op col sF ε ν i (contDiffOn_slowCoeff col i)

/-! ## The slow derivatives and the composition with the foot -/

private theorem norm_fst_comp_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Point d → F}
    {s : Set (Point d)} (hs : IsOpen s) (hg : ContDiffOn ℝ ∞ g s) {z : Point d × Point d × ℝ}
    (hz : z.1 ∈ s) (lam : ℝ) (i : ℕ) :
    ‖(iteratedFDeriv ℝ i (fun w : Point d × Point d × ℝ => g w.1) z).compContinuousLinearMap
        fun _ => slowScale d (Point d × ℝ) lam‖ ≤ |lam| ^ i * ‖iteratedFDeriv ℝ i g z.1‖ := by
  set π := ContinuousLinearMap.fst ℝ (Point d) (Point d × ℝ)
  have hs' : IsOpen (π ⁻¹' s) := hs.preimage π.continuous
  have h := π.iteratedFDerivWithin_comp_right (f := g) hg hs.uniqueDiffOn hs'.uniqueDiffOn
    (x := z) hz (i := i) (mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen i hs' hz, iteratedFDerivWithin_of_isOpen i hs (show π z ∈ s from hz)] at h
  change ‖(iteratedFDeriv ℝ i (g ∘ π) z).compContinuousLinearMap fun _ => _‖ ≤ _
  rw [h]
  have e : ((iteratedFDeriv ℝ i g (π z)).compContinuousLinearMap fun _ => π).compContinuousLinearMap
      (fun _ => slowScale d (Point d × ℝ) lam) =
      (iteratedFDeriv ℝ i g z.1).compContinuousLinearMap fun _ => lam • π :=
    ContinuousMultilinearMap.ext fun _ => rfl
  rw [e]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  gcongr
  calc ‖lam • π‖ ≤ ‖lam‖ * ‖π‖ := ContinuousLinearMap.opNorm_smul_le lam π
    _ ≤ |lam| * 1 := by
      rw [Real.norm_eq_abs]
      gcongr
      exact ContinuousLinearMap.norm_fst_le ℝ (Point d) (Point d × ℝ)
    _ = |lam| := mul_one _

private theorem footMap_jet (r : ℕ) : ∃ D ≥ 1, ∀ lam : ℝ, 0 < lam → lam ≤ 1 →
    ∀ i, 1 ≤ i → i ≤ r → ∀ z ∈ layerSet col,
      ∃ M : ContinuousMultilinearMap ℝ (fun _ : Fin i => Point d × Point d × ℝ) (Point d × Point d × ℝ),
        ((iteratedFDeriv ℝ i (footMap col) z).compContinuousLinearMap fun _ => slowScale d (Point d × ℝ) lam) =
          (slowScale d (Point d × ℝ) lam).compContinuousMultilinearMap M ∧ ‖M‖ ≤ D ^ i := by
  choose C hC using fun i => col.exists_bound_foot i
  refine ⟨1 + ∑ i ∈ Finset.range (r + 1), |C i|, le_add_of_nonneg_right (by positivity),
    fun lam hl hl1 i hi hir z hz => ?_⟩
  set D := 1 + ∑ i ∈ Finset.range (r + 1), |C i| with hD
  have hD1 : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  have hCD : C i ≤ D := (le_abs_self _).trans ((Finset.single_le_sum (fun j _ => abs_nonneg (C j))
    (Finset.mem_range.2 (by lia))).trans (le_add_of_nonneg_left zero_le_one))
  set L := slowScale d (Point d × ℝ) lam with hL
  set ψ : Point d × Point d × ℝ → Point d × Point d × ℝ := fun w => (lam⁻¹ • col.foot w.1, w.2) with hψ
  have hx := region_subset col hz.1
  have hψs : ContDiffAt ℝ ∞ ψ z :=
    (((col.contDiffAt_foot hx).comp z contDiffAt_fst).const_smul lam⁻¹).prodMk contDiffAt_snd
  have e : footMap col = L ∘ ψ := by
    funext w
    change (col.foot w.1, w.2) = (lam • lam⁻¹ • col.foot w.1, w.2)
    rw [smul_inv_smul₀ hl.ne']
  refine ⟨(iteratedFDeriv ℝ i ψ z).compContinuousLinearMap fun _ => L, ?_, ?_⟩
  · rw [e, L.iteratedFDeriv_comp_left hψs (mod_cast le_top)]
    rfl
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  have hfst : ‖(ContinuousLinearMap.fst ℝ (Point d) (Point d × ℝ)).compContinuousMultilinearMap
      ((iteratedFDeriv ℝ i ψ z).compContinuousLinearMap fun _ => L)‖ ≤ D ^ i := by
    have h1 := (ContinuousLinearMap.fst ℝ (Point d) (Point d × ℝ)).iteratedFDeriv_comp_left hψs
      (i := i) (mod_cast le_top)
    have h2 : (ContinuousLinearMap.fst ℝ (Point d) (Point d × ℝ)) ∘ ψ =
        fun w : Point d × Point d × ℝ => (fun x => lam⁻¹ • col.foot x) w.1 := rfl
    rw [h2] at h1
    have e2 : (ContinuousLinearMap.fst ℝ (Point d) (Point d × ℝ)).compContinuousMultilinearMap
        ((iteratedFDeriv ℝ i ψ z).compContinuousLinearMap fun _ => L) =
        (iteratedFDeriv ℝ i (fun w : Point d × Point d × ℝ => (fun x => lam⁻¹ • col.foot x) w.1) z
          ).compContinuousLinearMap fun _ => L := by
      rw [h1]
      rfl
    rw [e2]
    have hg : ContDiffOn ℝ ∞ (fun x => lam⁻¹ • col.foot x) (thickening (2 * col.radius) Ω.boundary) :=
      col.smooth.1.const_smul _
    refine (norm_fst_comp_le isOpen_thickening hg hx lam i).trans ?_
    have h3 : iteratedFDeriv ℝ i (fun x => lam⁻¹ • col.foot x) z.1 =
        lam⁻¹ • iteratedFDeriv ℝ i col.foot z.1 :=
      iteratedFDeriv_const_smul_apply' ((col.contDiffAt_foot hx).of_le (mod_cast le_top))
    rw [h3, norm_smul, abs_of_pos hl, norm_inv, Real.norm_of_nonneg hl.le, ← mul_assoc]
    have h4 : lam ^ i * lam⁻¹ ≤ 1 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [pow_add, pow_one, mul_comm lam, mul_assoc, mul_inv_cancel₀ hl.ne', mul_one]
      exact pow_le_one₀ hl.le hl1
    calc lam ^ i * lam⁻¹ * ‖iteratedFDeriv ℝ i col.foot z.1‖ ≤ 1 * D :=
          mul_le_mul h4 ((hC i z.1 hz.1).trans hCD) (norm_nonneg _) zero_le_one
      _ ≤ D ^ i := by rw [one_mul]; exact le_self_pow₀ hD1 (by lia)
  have hsnd : ‖(ContinuousLinearMap.snd ℝ (Point d) (Point d × ℝ)).compContinuousMultilinearMap
      ((iteratedFDeriv ℝ i ψ z).compContinuousLinearMap fun _ => L)‖ ≤ D ^ i := by
    set π := ContinuousLinearMap.snd ℝ (Point d) (Point d × ℝ) with hπ
    have h1 := π.iteratedFDeriv_comp_left hψs (i := i) (mod_cast le_top)
    have h2 : π ∘ ψ = π := rfl
    rw [h2] at h1
    have e2 : π.compContinuousMultilinearMap ((iteratedFDeriv ℝ i ψ z).compContinuousLinearMap fun _ => L) =
        (iteratedFDeriv ℝ i π z).compContinuousLinearMap fun _ => L := by
      rw [h1]
      rfl
    rw [e2]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    have h3 : ‖iteratedFDeriv ℝ (k + 1) π z‖ ≤ 1 := by
      rw [← norm_iteratedFDeriv_fderiv]
      have : fderiv ℝ π = fun _ => π := funext fun _ => π.fderiv
      rw [this]
      rcases k with - | k
      · rw [norm_iteratedFDeriv_zero]
        exact ContinuousLinearMap.norm_snd_le ℝ (Point d) (Point d × ℝ)
      · rw [iteratedFDeriv_const_of_ne (by lia)]
        simp
    have hL1 : ‖L‖ ≤ 1 := norm_slowScale_le (by rwa [abs_of_pos hl])
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    calc ‖iteratedFDeriv ℝ (k + 1) π z‖ * ∏ _ : Fin (k + 1), ‖L‖ ≤ 1 * 1 :=
          mul_le_mul h3 (by rw [Finset.prod_const]; exact pow_le_one₀ (norm_nonneg _) hL1)
            (by positivity) zero_le_one
      _ ≤ D ^ (k + 1) := by rw [one_mul]; exact one_le_pow₀ hD1
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · exact (((ContinuousLinearMap.fst ℝ (Point d) (Point d × ℝ)).compContinuousMultilinearMap
      ((iteratedFDeriv ℝ i ψ z).compContinuousLinearMap fun _ => L)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hfst (by positivity))
  · exact (((ContinuousLinearMap.snd ℝ (Point d) (Point d × ℝ)).compContinuousMultilinearMap
      ((iteratedFDeriv ℝ i ψ z).compContinuousLinearMap fun _ => L)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hsnd (by positivity))

/-- The derivative in `t` and the scaled slow derivatives, at the foot, are bounded by the next order. -/
private theorem slow_jet (r : ℕ) : ∃ C ≥ 1, ∀ lam : ℝ, 0 < lam → lam ≤ 1 → ∀ F : LayerField d m,
    SmoothNear (layerSet col) F → ∀ B : ℝ → ℝ, LayerBound col lam (r + 1) B F →
      JetBound (slowScale d (Point d × ℝ) lam) r (layerSet col) (fun z => C * B z.2.2)
        (fun z => fderiv ℝ F (footMap col z) (0, 0, 1)) ∧
      ∀ j : Fin d, JetBound (slowScale d (Point d × ℝ) lam) r (layerSet col) (fun z => C * B z.2.2)
        (fun z => lam • fderiv ℝ F (footMap col z) (basis j, 0, 0)) := by
  obtain ⟨D, hD1, hD⟩ := footMap_jet col r
  have hC1 : (1 : ℝ) ≤ r ! * D ^ r :=
    one_le_mul_of_one_le_of_one_le (mod_cast r.factorial_pos) (one_le_pow₀ hD1)
  refine ⟨r ! * D ^ r, hC1, fun lam hl hl1 F sF B hB => ?_⟩
  set L := slowScale d (Point d × ℝ) lam with hL
  have comp : ∀ G : LayerField d m, SmoothNear (layerSet col) G →
      JetBound L r (layerSet col) (fun z => B z.2.2) G →
      JetBound L r (layerSet col) (fun z => r ! * D ^ r * B z.2.2) (fun z => G (footMap col z)) :=
    fun G sG hG => hG.comp_smooth sG (smoothNear_footMap col) (fun _ h => footMap_mem col h) hD1
      (hD lam hl hl1)
  constructor
  · have h1 := hB.fderiv_apply' sF (0, 0, 1) (0, 0, 1) one_pos (by
      rw [one_smul]
      refine Prod.ext ?_ rfl
      exact smul_zero lam)
    have h2 : JetBound L r (layerSet col) (fun z => B z.2.2) (fun z => fderiv ℝ F z (0, 0, 1)) :=
      h1.mono fun z _ => by
        have : ‖((0, 0, 1) : Point d × Point d × ℝ)‖ = 1 := by simp [Prod.norm_def]
        rw [this, div_one, one_mul]
    exact comp (fun z => fderiv ℝ F z (0, 0, 1)) (sF.fderiv_apply (0, 0, 1)) h2
  · intro j
    have hb : ‖((basis j, 0, 0) : Point d × Point d × ℝ)‖ = 1 := by simp [Prod.norm_def, basis]
    have h1 := hB.fderiv_apply' sF (basis j, 0, 0) (basis j, 0, 0) hl (Prod.ext rfl (smul_zero lam).symm)
    have h2 := h1.const_smul (sF.fderiv_apply _) lam
    have h3 : JetBound L r (layerSet col) (fun z => B z.2.2)
        (fun z => lam • fderiv ℝ F z (basis j, 0, 0)) :=
      h2.mono fun z _ => by
        rw [hb, abs_of_pos hl, ← mul_assoc, mul_one_div, div_self hl.ne', one_mul]
    have s3 : SmoothNear (layerSet col) (fun z => lam • fderiv ℝ F z (basis j, 0, 0)) := by
      obtain ⟨U, hU, hSU, hu⟩ := sF.fderiv_apply (basis j, 0, 0)
      exact ⟨U, hU, hSU, hu.const_smul lam⟩
    exact comp (fun z => lam • fderiv ℝ F z (basis j, 0, 0)) s3 h3

/-- Assembly of the bound of `op` from bounds of its coefficients. -/
private theorem op_jet {lam ε : ℝ} (hl : 0 < lam) {r : ℕ} {T : Set (Point d × Point d × ℝ)}
    (hT : T ⊆ layerSet col) (ν : Point d) (i : Fin d) {c : Fin d → Point d × ℝ → ℝ}
    (hc : ∀ j, ContDiffOn ℝ ∞ (c j) (tube col)) {F : LayerField d m} (sF : SmoothNear (layerSet col) F)
    {Ca Cc : ℝ} {G : Point d × Point d × ℝ → ℝ}
    (ha : JetBound (slowScale d (Point d × ℝ) lam) r T (fun _ => Ca) (fun z => normalCoeff col ν i z.1))
    (hcj : ∀ j, JetBound (slowScale d (Point d × ℝ) lam) r T (fun _ => Cc) (fun z => c j (z.1, ε * z.2.2)))
    (ht : JetBound (slowScale d (Point d × ℝ) lam) r T G (fun z => fderiv ℝ F (footMap col z) (0, 0, 1)))
    (hp : ∀ j : Fin d, JetBound (slowScale d (Point d × ℝ) lam) r T G
      (fun z => lam • fderiv ℝ F (footMap col z) (basis j, 0, 0))) :
    JetBound (slowScale d (Point d × ℝ) lam) r T
      (fun z => 2 ^ r * (Ca + |ε / lam| * (d * Cc)) * G z) (op col ε (normalCoeff col ν i) c F) := by
  have sa := mono_smoothNear (smoothNear_normalCoeff col ν i) hT
  have st := mono_smoothNear (smoothNear_slow col sF (0, 0, 1)) hT
  have sc : ∀ j, SmoothNear T (fun z => c j (z.1, ε * z.2.2)) := fun j =>
    mono_smoothNear (smoothNear_coeff col (hc j) ε) hT
  have sp : ∀ j : Fin d, SmoothNear T (fun z => lam • fderiv ℝ F (footMap col z) (basis j, 0, 0)) := by
    intro j
    obtain ⟨U, hU, hSU, hu⟩ := mono_smoothNear (smoothNear_slow col sF (basis j, 0, 0)) hT
    exact ⟨U, hU, hSU, hu.const_smul lam⟩
  have s1 := sa.bilinear st (ContinuousLinearMap.lsmul ℝ ℝ)
  have s2 : ∀ j, SmoothNear T (fun z => c j (z.1, ε * z.2.2) •
      (lam • fderiv ℝ F (footMap col z) (basis j, 0, 0))) := fun j =>
    (sc j).bilinear (sp j) (ContinuousLinearMap.lsmul ℝ ℝ)
  have h1 := ha.smul ht sa st
  have h2 := JetBound.finset_sum Finset.univ (fun j _ => (hcj j).smul (hp j) (sc j) (sp j))
    (fun j _ => s2 j)
  have s3 := SmoothNear.finset_sum (S := T) Finset.univ (fun j _ => s2 j)
  have h3 := h2.const_smul s3 (ε / lam)
  have s4 : SmoothNear T (fun z => (ε / lam) • ∑ j, c j (z.1, ε * z.2.2) •
      (lam • fderiv ℝ F (footMap col z) (basis j, 0, 0))) := by
    obtain ⟨U, hU, hSU, hu⟩ := s3
    exact ⟨U, hU, hSU, hu.const_smul (ε / lam)⟩
  have h4 := h1.add h3 s1 s4
  have e : op col ε (normalCoeff col ν i) c F = fun z =>
      normalCoeff col ν i z.1 • fderiv ℝ F (footMap col z) (0, 0, 1) +
        (ε / lam) • ∑ j, c j (z.1, ε * z.2.2) • (lam • fderiv ℝ F (footMap col z) (basis j, 0, 0)) := by
    funext z
    unfold op
    refine congrArg₂ (· + ·) rfl ?_
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, smul_smul, smul_smul]
    congr 1
    field_simp
  rw [e]
  refine h4.mono fun z _ => le_of_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ## Rapid decay -/

private theorem normalCoeff_iterated (ν : Point d) (i : Fin d) {x : Point d} (hx : x ∈ col.region) {k : ℕ}
    (hk : k ≠ 0) : ‖iteratedFDeriv ℝ k (normalCoeff col ν i) x‖ ≤ ‖iteratedFDeriv ℝ k col.normalField x‖ := by
  have hx' := region_subset col hx
  set π := EuclideanSpace.proj (𝕜 := ℝ) i with hπ
  have hn : ContDiffAt ℝ k col.normalField x :=
    (col.contDiffAt_normalField hx').of_le (mod_cast le_top)
  have h1 : ContDiffAt ℝ k (π ∘ col.normalField) x := π.contDiff.contDiffAt.comp x hn
  have e : normalCoeff col ν i = (fun _ => ν i) - π ∘ col.normalField := rfl
  rw [e, iteratedFDeriv_sub_apply contDiffAt_const h1, iteratedFDeriv_const_of_ne hk, Pi.zero_apply,
    zero_sub, norm_neg]
  refine (π.norm_iteratedFDeriv_comp_left hn le_rfl).trans ?_
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  exact PiLp.norm_apply_le v i

private theorem normalCoeff_jet (ν : Point d) (i : Fin d) (r : ℕ) {lam Ca : ℝ} {T : Set (Point d × Point d × ℝ)}
    (hT : T ⊆ layerSet col)
    (h : ∀ k ≤ r, ∀ z ∈ T, |lam| ^ k * ‖iteratedFDeriv ℝ k (normalCoeff col ν i) z.1‖ ≤ Ca) :
    JetBound (slowScale d (Point d × ℝ) lam) r T (fun _ => Ca) (fun z => normalCoeff col ν i z.1) := by
  intro k hk z hz
  have hg : ContDiffOn ℝ ∞ (normalCoeff col ν i) (thickening (2 * col.radius) Ω.boundary) :=
    contDiffOn_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
      col.contDiffOn_normalField)
  exact (norm_fst_comp_le isOpen_thickening hg (region_subset col (hT hz).1) lam k).trans (h k hk z hz)

private theorem coeffs_bound (i : Fin d) (r : ℕ) : ∃ C ≥ 0, ∀ j : Fin d,
    JetBound (ContinuousLinearMap.id ℝ (Point d × ℝ)) r (col.region ×ˢ univ) (fun _ => C) (slowCoeff col i j) ∧
    JetBound (ContinuousLinearMap.id ℝ (Point d × ℝ)) r (col.region ×ˢ univ) (fun _ => C)
      (slowCoeff' col i j) := by
  choose C hC0 hC using fun j => coeff_bound col (contDiffOn_slowCoeff col i j)
    (fun x _ s hs => slowCoeff_vanish col i j x s hs) r
  choose C' hC0' hC' using fun j => coeff_bound col (contDiffOn_slowCoeff' col i j)
    (fun x _ s hs => slowCoeff'_vanish col i j x s hs) r
  refine ⟨∑ j, C j + ∑ j, C' j, add_nonneg (Finset.sum_nonneg fun j _ => hC0 j)
    (Finset.sum_nonneg fun j _ => hC0' j), fun j => ⟨(hC j).mono fun _ _ => ?_,
    (hC' j).mono fun _ _ => ?_⟩⟩
  · exact (Finset.single_le_sum (fun k _ => hC0 k) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hC0' j))
  · exact (Finset.single_le_sum (fun k _ => hC0' k) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => hC0 j))

private theorem rapid_defect {S : Set (Point d)} (hS : IsClosed S) {ε : ℝ} {ν : Point d}
    {F : LayerField d m} (hF : RapidLayer col S F) (i : Fin d) : RapidLayer col S (defect col ε ν i F) := by
  refine ⟨isLayerField_defect col hS hF.1 ε ν i, fun r M => ?_⟩
  obtain ⟨B, hB⟩ := hF.2 (r + 1) M
  obtain ⟨C, hC1, hC⟩ := slow_jet (m := m) col r
  have hB' : LayerBound col 1 (r + 1) (fun t => B * ((1 + t) ^ M)⁻¹) F := by
    have e : slowScale d (Point d × ℝ) 1 = ContinuousLinearMap.id ℝ _ := by
      refine ContinuousLinearMap.ext fun w => ?_
      exact Prod.ext (one_smul ℝ w.1) rfl
    unfold LayerBound
    rwa [e]
  obtain ⟨ht, hp⟩ := hC 1 one_pos le_rfl F hF.1.smooth _ hB'
  choose Ba hBa using fun k => col.exists_bound_normalField k
  set Ca := |ν i| + 1 + ∑ k ∈ Finset.range (r + 1), |Ba k| with hCa
  have ha : JetBound (slowScale d (Point d × ℝ) 1) r (layerSet col) (fun _ => Ca)
      (fun z => normalCoeff col ν i z.1) := by
    refine normalCoeff_jet col ν i r Subset.rfl fun k hk z hz => ?_
    rw [abs_one, one_pow, one_mul]
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [norm_iteratedFDeriv_zero, normalCoeff, Real.norm_eq_abs]
      refine (abs_sub _ _).trans ?_
      have h1 : |col.normalField z.1 i| ≤ 1 := by
        rw [← Real.norm_eq_abs]
        refine (PiLp.norm_apply_le _ i).trans_eq ?_
        exact Collar.norm_normal_of_mem (col.foot_mem_boundary (region_subset col hz.1))
      rw [hCa]
      have h2 : (0 : ℝ) ≤ ∑ k ∈ Finset.range (r + 1), |Ba k| := by positivity
      linarith
    · refine (normalCoeff_iterated col ν i hz.1 hk0).trans ((hBa k z.1 hz.1).trans ?_)
      refine (le_abs_self _).trans ((Finset.single_le_sum (fun j _ => abs_nonneg (Ba j))
        (Finset.mem_range.2 (by lia : k < r + 1))).trans (le_add_of_nonneg_left (by positivity)))
  obtain ⟨Cc, -, hCc⟩ := coeffs_bound col i r
  set K := max 1 ‖(depthScale (d := d) ε).comp (slowScale d (Point d × ℝ) 1)‖ ^ r with hK
  have h := op_jet col (ε := ε) one_pos Subset.rfl ν i (contDiffOn_slowCoeff col i) hF.1.smooth ha
    (fun j => coeff_jet col (contDiffOn_slowCoeff col i j) (hCc j).1 ε 1) ht hp
  refine ⟨2 ^ r * (Ca + |ε / 1| * (d * (K * Cc))) * (C * B), ?_⟩
  have e : slowScale d (Point d × ℝ) 1 = ContinuousLinearMap.id ℝ _ := by
    refine ContinuousLinearMap.ext fun w => ?_
    exact Prod.ext (one_smul ℝ w.1) rfl
  rw [defect_eq, ← e]
  refine h.mono fun z _ => le_of_eq ?_
  ring

private theorem rapid_frozenD {S : Set (Point d)} (hS : IsClosed S) {ν : Point d}
    {F : LayerField d m} (hF : RapidLayer col S F) (i : Fin d) : RapidLayer col S (frozenD ν i F) := by
  refine ⟨isLayerField_fderiv col hS hF.1 (basis i, -ν i), fun r M => ?_⟩
  obtain ⟨B, hB⟩ := hF.2 (r + 1) M
  have h := hB.fderiv_apply hF.1.smooth (0, basis i, -ν i)
  refine ⟨‖((0, basis i, -ν i) : Point d × Point d × ℝ)‖ * B, h.mono fun z _ => le_of_eq ?_⟩
  ring

public theorem _root_.BoundaryLayers.Expansion.DefectRapid.proof : Expansion.DefectRapid.Stmt := by
  intro d m Ω col S _ _ hS ε ν F hF i
  exact ⟨rapid_defect col hS hF i, rapid_frozenD col hS hF i⟩

/-! ## The gain of `q/T` -/

/-- `D` commutes with `R` up to the derivative of the cutoff and of the foot in the depth. -/
private theorem frozenD_defect {S : Set (Point d)} {F : LayerField d m}
    (hF : IsLayerField col S F) (ε : ℝ) (ν : Point d) (i l : Fin d) {z : Point d × Point d × ℝ}
    (hz : z ∈ layerSet col) :
    frozenD ν l (defect col ε ν i F) z = defect col ε ν i (frozenD ν l F) z +
      (-(ν l) * ε) • op col ε (fun _ => 0) (slowCoeff' col i) F z := by
  set w : Point d × Point d × ℝ := (0, basis l, -ν l) with hw
  have hx := region_subset col hz.1
  have hFz : ContDiffAt ℝ ∞ F (footMap col z) := hF.smooth.contDiffAt_infty (footMap_mem col hz)
  have hfoot : DifferentiableAt ℝ (fun y : Point d × Point d × ℝ => col.foot y.1) z :=
    ((col.contDiffAt_foot hx).comp z contDiffAt_fst).differentiableAt (by simp)
  have hPw : fderiv ℝ (footMap col) z w = w := by
    have hP : HasFDerivAt (footMap col)
        ((fderiv ℝ (fun y : Point d × Point d × ℝ => col.foot y.1) z).prod
          (ContinuousLinearMap.snd ℝ (Point d) (Point d × ℝ))) z :=
      hfoot.hasFDerivAt.prodMk hasFDerivAt_snd
    have h2 : fderiv ℝ (fun y : Point d × Point d × ℝ => col.foot y.1) z w = 0 := by
      have := ((col.contDiffAt_foot hx).differentiableAt (by simp)).hasFDerivAt.comp z
        (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
      change fderiv ℝ (col.foot ∘ Prod.fst) z w = 0
      rw [this.fderiv]
      simp [hw]
    rw [hP.fderiv]
    exact Prod.ext h2 rfl
  have hPd : DifferentiableAt ℝ (footMap col) z := hfoot.prodMk differentiableAt_snd
  have hslow : ∀ e : Point d × Point d × ℝ,
      HasFDerivAt (fun y => fderiv ℝ F (footMap col y) e)
        (fderiv ℝ (fun y => fderiv ℝ F (footMap col y) e) z) z ∧
      fderiv ℝ (fun y => fderiv ℝ F (footMap col y) e) z w =
        fderiv ℝ (fun y => fderiv ℝ F y w) (footMap col z) e := by
    intro e
    have hD : DifferentiableAt ℝ (fderiv ℝ F) (footMap col z) :=
      (hFz.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    have hDe : DifferentiableAt ℝ (fun y => fderiv ℝ F y e) (footMap col z) :=
      hD.clm_apply (differentiableAt_const e)
    have hc := hDe.hasFDerivAt.comp z hPd.hasFDerivAt
    refine ⟨hc.differentiableAt.hasFDerivAt, ?_⟩
    change fderiv ℝ ((fun y => fderiv ℝ F y e) ∘ footMap col) z w = _
    rw [hc.fderiv, ContinuousLinearMap.comp_apply, hPw, fderiv_clm_apply hD (differentiableAt_const e),
      fderiv_clm_apply hD (differentiableAt_const w)]
    simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply]
    have hsym := hFz.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
    exact hsym.eq w e
  -- the coefficient of the normal does not depend on the depth or the phase
  have ha : HasFDerivAt (fun y : Point d × Point d × ℝ => normalCoeff col ν i y.1)
      (fderiv ℝ (fun y : Point d × Point d × ℝ => normalCoeff col ν i y.1) z) z ∧
      fderiv ℝ (fun y : Point d × Point d × ℝ => normalCoeff col ν i y.1) z w = 0 := by
    have hg : DifferentiableAt ℝ (normalCoeff col ν i) z.1 :=
      (differentiableAt_const _).sub ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp z.1
        ((col.contDiffAt_normalField hx).differentiableAt (by simp)))
    have hc := hg.hasFDerivAt.comp z (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
    refine ⟨hc.differentiableAt.hasFDerivAt, ?_⟩
    change fderiv ℝ (normalCoeff col ν i ∘ Prod.fst) z w = 0
    rw [hc.fderiv]
    simp [hw]
  have hcj : ∀ j, HasFDerivAt (fun y : Point d × Point d × ℝ => slowCoeff col i j (y.1, ε * y.2.2))
      (fderiv ℝ (fun y : Point d × Point d × ℝ => slowCoeff col i j (y.1, ε * y.2.2)) z) z ∧
      fderiv ℝ (fun y : Point d × Point d × ℝ => slowCoeff col i j (y.1, ε * y.2.2)) z w =
        (-(ν l) * ε) * slowCoeff' col i j (z.1, ε * z.2.2) := by
    intro j
    have hm : depthScale ε z ∈ tube col := ⟨hx, mem_univ _⟩
    have hg : DifferentiableAt ℝ (slowCoeff col i j) (depthScale ε z) :=
      ((contDiffOn_slowCoeff col i j).contDiffAt ((isOpen_tube col).mem_nhds hm)).differentiableAt
        (by simp)
    have hc := hg.hasFDerivAt.comp z (depthScale (d := d) ε).hasFDerivAt
    refine ⟨hc.differentiableAt.hasFDerivAt, ?_⟩
    change fderiv ℝ (slowCoeff col i j ∘ depthScale ε) z w = _
    rw [hc.fderiv, ContinuousLinearMap.comp_apply]
    have e1 : depthScale (d := d) ε w = (-(ν l) * ε) • ((0, 1) : Point d × ℝ) := by
      refine Prod.ext ?_ ?_
      · change (0 : Point d) = (-(ν l) * ε) • 0
        rw [smul_zero]
      · change ε * -(ν l) = -(ν l) * ε * 1
        ring
    rw [e1, map_smul, smul_eq_mul]
    rfl
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (hcj j).1.smul (hslow (basis j, 0, 0)).1
  have htot := (ha.1.smul (hslow (0, 0, 1)).1).add (hsum.const_smul ε)
  have hD : frozenD ν l (defect col ε ν i F) z =
      fderiv ℝ (op col ε (normalCoeff col ν i) (slowCoeff col i) F) z w := by
    rw [defect_eq]
    rfl
  have hDF : ∀ y, frozenD ν l F y = fderiv ℝ F y w := fun _ => rfl
  have hDF' : frozenD ν l F = fun y => fderiv ℝ F y w := rfl
  rw [hD, defect_eq, hDF', show op col ε (normalCoeff col ν i) (slowCoeff col i) F = _ from rfl]
  refine (congrArg (fun L => L w) htot.fderiv).trans ?_
  simp only [_root_.add_apply, _root_.smul_apply, _root_.sum_apply, ContinuousLinearMap.smulRight_apply,
    (hslow _).2, ha.2, fun j => (hcj j).2, zero_smul, add_zero, op, zero_add]
  rw [Finset.sum_add_distrib, smul_add, ← add_assoc]
  refine congrArg₂ (· + ·) rfl ?_
  rw [smul_comm (-(ν l) * ε), Finset.smul_sum (r := -(ν l) * ε)]
  simp only [smul_smul]

public theorem _root_.BoundaryLayers.Expansion.DefectBound.proof : Expansion.DefectBound.Stmt := by
  intro d m Ω col _ H hH σ r
  obtain ⟨C₁, hC1, hC⟩ := slow_jet (m := m) col r
  choose Ba hBa using fun k => col.exists_bound_normalField k
  set Ca := H + ∑ k ∈ Finset.range (r + 1), |Ba k| with hCa
  choose Cc hCc0 hCc using fun i : Fin d => coeffs_bound col i r
  set Cs := ∑ i, Cc i with hCs
  have hCs0 : 0 ≤ Cs := Finset.sum_nonneg fun i _ => hCc0 i
  have hCa0 : 0 < Ca := by
    have : (0 : ℝ) ≤ ∑ k ∈ Finset.range (r + 1), |Ba k| := by positivity
    linarith
  set A := 2 ^ r * (Ca + d * Cs) * C₁ with hA
  have hA0 : 0 < A := by
    have : 0 < Ca + d * Cs := by positivity
    have : 0 < C₁ := by linarith
    positivity
  refine ⟨A, hA0, fun q S ν T hP F hF i => ?_⟩
  obtain ⟨hq0, hq1⟩ := hP.q_mem
  obtain ⟨hT1, hTq⟩ := hP.scale
  have hT0 : 0 < T := by linarith
  have hqT : q * T ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hTq hq0.le
    rwa [mul_inv_cancel₀ hq0.ne'] at h
  set lam := q ^ 3 * T with hlam
  set ρ := q / T with hρ
  have hl0 : 0 < lam := by positivity
  have hρ0 : 0 < ρ := by positivity
  have hlρ : lam ≤ ρ := by
    have h1 : (q * T) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hqT
    rw [hρ, le_div_iff₀ hT0]
    have : lam * T = q * (q * T) ^ 2 := by rw [hlam]; ring
    rw [this]
    exact mul_le_of_le_one_right hq0.le h1
  have hl1 : lam ≤ 1 := by
    have : lam = q ^ 2 * (q * T) := by rw [hlam]; ring
    rw [this]
    exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hq0.le hq1)).trans hqT
  have hε : |q ^ 4| ≤ 1 := by
    rw [abs_of_pos (by positivity)]
    exact pow_le_one₀ hq0.le hq1
  have hεl : |q ^ 4 / lam| = ρ := by
    rw [abs_of_pos (by positivity), hlam, hρ]
    field_simp
  have hρ1 : ρ ≤ 1 := by
    rw [hρ, div_le_one hT0]
    exact hq1.trans hT1
  -- the set where the field lives
  set Sg : Set (Point d × Point d × ℝ) := {z | z ∈ layerSet col ∧ col.foot z.1 ∈ S} with hSg
  have hSgT : Sg ⊆ layerSet col := fun z hz => hz.1
  have ha : JetBound (slowScale d (Point d × ℝ) lam) r Sg (fun _ => Ca * ρ)
      (fun z => normalCoeff col ν i z.1) := by
    refine normalCoeff_jet col ν i r hSgT fun k hk z hz => ?_
    have hsum : (0 : ℝ) ≤ ∑ k ∈ Finset.range (r + 1), |Ba k| := by positivity
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, normalCoeff, Real.norm_eq_abs]
      have h1 : |ν i - col.normalField z.1 i| ≤ H * q / T := by
        have h2 : ‖(ν - col.normalField z.1) i‖ ≤ ‖ν - col.normalField z.1‖ := PiLp.norm_apply_le _ i
        rw [norm_sub_rev ν] at h2
        exact h2.trans (hP.close _ hz.2)
      refine h1.trans ?_
      rw [mul_div_assoc, ← hρ]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hsum) hρ0.le
    · rw [abs_of_pos hl0, mul_comm Ca]
      have h1 : lam ^ k ≤ ρ := by
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        rw [pow_succ]
        exact (mul_le_of_le_one_left hl0.le (pow_le_one₀ hl0.le hl1)).trans hlρ
      refine mul_le_mul h1 ?_ (norm_nonneg _) hρ0.le
      refine (normalCoeff_iterated col ν i hz.1.1 hk0).trans ((hBa k z.1 hz.1.1).trans ?_)
      refine (le_abs_self _).trans ((Finset.single_le_sum (fun j _ => abs_nonneg (Ba j))
        (Finset.mem_range.2 (by lia : k < r + 1))).trans (le_add_of_nonneg_left (by linarith)))
  have hcj : ∀ c : Point d × ℝ → ℝ, ContDiffOn ℝ ∞ c (tube col) →
      JetBound (ContinuousLinearMap.id ℝ (Point d × ℝ)) r (col.region ×ˢ univ) (fun _ => Cc i) c →
      JetBound (slowScale d (Point d × ℝ) lam) r Sg (fun _ => Cs) (fun z => c (z.1, q ^ 4 * z.2.2)) := by
    intro c hc h
    have h1 := coeff_jet col hc h (q ^ 4) lam
    have h2 : max 1 ‖(depthScale (d := d) (q ^ 4)).comp (slowScale d (Point d × ℝ) lam)‖ = 1 :=
      max_eq_left (norm_depthScale_comp hε (by rwa [abs_of_pos hl0]))
    rw [h2] at h1
    refine (h1.mono_set hSgT).mono fun _ _ => ?_
    rw [one_pow, one_mul]
    exact Finset.single_le_sum (fun j _ => hCc0 j) (Finset.mem_univ i)
  -- bound of `op` on the set where the field lives
  have main : ∀ (G : LayerField d m), SmoothNear (layerSet col) G → ∀ B : ℝ → ℝ,
      LayerBound col lam (r + 1) B G → ∀ (a0 : Bool) (c : Fin d → Point d × ℝ → ℝ),
      (∀ j, ContDiffOn ℝ ∞ (c j) (tube col)) →
      (∀ j, JetBound (ContinuousLinearMap.id ℝ (Point d × ℝ)) r (col.region ×ˢ univ) (fun _ => Cc i) (c j)) →
      (a0 = true → JetBound (slowScale d (Point d × ℝ) lam) r Sg (fun z => A * ρ * B z.2.2)
        (op col (q ^ 4) (normalCoeff col ν i) c G)) := by
    intro G sG B hB a0 c hc hcb _
    obtain ⟨ht, hp⟩ := hC lam hl0 hl1 G sG B hB
    have h := op_jet col (ε := q ^ 4) hl0 hSgT ν i hc sG ha (fun j => hcj _ (hc j) (hcb j))
      (ht.mono_set hSgT) (fun j => (hp j).mono_set hSgT)
    refine h.mono fun z hz => le_of_eq ?_
    rw [hεl, hA]
    ring
  -- extension to the whole layer set, where the field vanishes elsewhere
  have ext : ∀ (V : LayerField d m), IsLayerField col S V → ∀ b : ℝ → ℝ,
      (∀ z ∈ layerSet col, 0 ≤ b z.2.2) →
      JetBound (slowScale d (Point d × ℝ) lam) r Sg (fun z => b z.2.2) V → LayerBound col lam r b V := by
    intro V hV b hb h n hn z hz
    by_cases hzS : col.foot z.1 ∈ S
    · exact h n hn z ⟨hz, hzS⟩
    · rw [iteratedFDeriv_vanish col hP.closed hV hz hzS]
      refine le_trans (le_of_eq ?_) (hb z hz)
      rw [norm_eq_zero]
      exact ContinuousMultilinearMap.ext fun _ => rfl
  have hR := isLayerField_defect col hP.closed hF (q ^ 4) ν i
  refine ⟨hR, fun B hB => ?_, fun B B' hB hB' l => ?_⟩
  · have hB0 : ∀ z ∈ layerSet col, 0 ≤ B z.2.2 := fun z hz => JetBound.nonneg hB hz
    refine ext _ hR _ (fun z hz => mul_nonneg (mul_nonneg hA0.le hρ0.le) (hB0 z hz)) ?_
    rw [defect_eq]
    exact main F hF.smooth B hB true (slowCoeff col i) (contDiffOn_slowCoeff col i)
      (fun j => (hCc i j).1) rfl
  · have hB0 : ∀ z ∈ layerSet col, 0 ≤ B z.2.2 := fun z hz => JetBound.nonneg hB hz
    have hB0' : ∀ z ∈ layerSet col, 0 ≤ B' z.2.2 := fun z hz => JetBound.nonneg (hB' l) hz
    have hDF : IsLayerField col S (frozenD ν l F) :=
      isLayerField_fderiv col hP.closed hF (basis l, -ν l)
    have hDR : IsLayerField col S (frozenD ν l (defect col (q ^ 4) ν i F)) :=
      isLayerField_fderiv col hP.closed hR (basis l, -ν l)
    refine ext _ hDR _ (fun z hz => mul_nonneg (mul_nonneg hA0.le hρ0.le)
      (add_nonneg (hB0' z hz) (mul_nonneg (by positivity) (hB0 z hz)))) ?_
    -- the first term
    have h1 : JetBound (slowScale d (Point d × ℝ) lam) r Sg (fun z => A * ρ * B' z.2.2)
        (defect col (q ^ 4) ν i (frozenD ν l F)) := by
      rw [defect_eq]
      exact main _ hDF.smooth B' (hB' l) true (slowCoeff col i) (contDiffOn_slowCoeff col i)
        (fun j => (hCc i j).1) rfl
    -- the second term: no derivative in the depth
    have h2 : JetBound (slowScale d (Point d × ℝ) lam) r Sg (fun z => A * ρ * B z.2.2)
        (op col (q ^ 4) (fun _ => 0) (slowCoeff' col i) F) := by
      obtain ⟨-, hp⟩ := hC lam hl0 hl1 F hF.smooth B hB
      have s0 : SmoothNear Sg (fun _ : Point d × Point d × ℝ => (0 : Value m)) :=
        ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
      have sp : ∀ j : Fin d, SmoothNear Sg (fun z => lam • fderiv ℝ F (footMap col z) (basis j, 0, 0)) := by
        intro j
        obtain ⟨U, hU, hSU, hu⟩ := mono_smoothNear (smoothNear_slow col hF.smooth (basis j, 0, 0)) hSgT
        exact ⟨U, hU, hSU, hu.const_smul lam⟩
      have sc : ∀ j, SmoothNear Sg (fun z => slowCoeff' col i j (z.1, q ^ 4 * z.2.2)) := fun j =>
        mono_smoothNear (smoothNear_coeff col (contDiffOn_slowCoeff' col i j) (q ^ 4)) hSgT
      have s2 : ∀ j, SmoothNear Sg (fun z => slowCoeff' col i j (z.1, q ^ 4 * z.2.2) •
          (lam • fderiv ℝ F (footMap col z) (basis j, 0, 0))) := fun j =>
        (sc j).bilinear (sp j) (ContinuousLinearMap.lsmul ℝ ℝ)
      have h3 := JetBound.finset_sum Finset.univ (fun j _ =>
        (hcj _ (contDiffOn_slowCoeff' col i j) (hCc i j).2).smul ((hp j).mono_set hSgT) (sc j) (sp j))
        (fun j _ => s2 j)
      have s3 := SmoothNear.finset_sum (S := Sg) Finset.univ (fun j _ => s2 j)
      have h4 := h3.const_smul s3 (q ^ 4 / lam)
      have e : op col (q ^ 4) (fun _ => 0) (slowCoeff' col i) F = fun z => (q ^ 4 / lam) •
          ∑ j, slowCoeff' col i j (z.1, q ^ 4 * z.2.2) •
            (lam • fderiv ℝ F (footMap col z) (basis j, 0, 0)) := by
        funext z
        unfold op
        rw [zero_smul, zero_add, Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul, smul_smul, smul_smul]
        congr 1
        field_simp
      rw [e]
      refine h4.mono fun z hz => ?_
      rw [hεl, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hA]
      have hz0 := hB0 z hz.1
      have hC0 : 0 ≤ C₁ := by linarith
      have : ρ * (d * (2 ^ r * Cs * (C₁ * B z.2.2))) = 2 ^ r * (d * Cs) * C₁ * ρ * B z.2.2 := by ring
      rw [this]
      gcongr
      exact le_add_of_nonneg_left hCa0.le
    have s1 : SmoothNear Sg (defect col (q ^ 4) ν i (frozenD ν l F)) :=
      mono_smoothNear (isLayerField_defect col hP.closed hDF (q ^ 4) ν i).smooth hSgT
    have s2 : SmoothNear Sg (op col (q ^ 4) (fun _ => 0) (slowCoeff' col i) F) := by
      have h := SmoothNear.finset_sum (S := layerSet col) Finset.univ fun j _ =>
        (smoothNear_coeff col (contDiffOn_slowCoeff' col i j) (q ^ 4)).bilinear
          (smoothNear_slow col hF.smooth (basis j, 0, 0)) (ContinuousLinearMap.lsmul ℝ ℝ)
      obtain ⟨U, hU, hSU, hu⟩ := mono_smoothNear h hSgT
      refine ⟨U, hU, hSU, (hu.const_smul (q ^ 4)).congr fun z _ => ?_⟩
      unfold op
      rw [zero_smul, zero_add]
      rfl
    have h3 := h2.const_smul s2 (-(ν l) * q ^ 4)
    have s3 : SmoothNear Sg (fun z => (-(ν l) * q ^ 4) •
        op col (q ^ 4) (fun _ => 0) (slowCoeff' col i) F z) := by
      obtain ⟨U, hU, hSU, hu⟩ := s2
      exact ⟨U, hU, hSU, hu.const_smul _⟩
    have h4 := h1.add h3 s1 s3
    have h5 : JetBound (slowScale d (Point d × ℝ) lam) r Sg
        (fun z => A * ρ * (B' z.2.2 + q ^ 4 * B z.2.2))
        (fun z => defect col (q ^ 4) ν i (frozenD ν l F) z +
          (-(ν l) * q ^ 4) • op col (q ^ 4) (fun _ => 0) (slowCoeff' col i) F z) := by
      refine h4.mono fun z hz => ?_
      have hνl : |-(ν l) * q ^ 4| ≤ q ^ 4 := by
        rw [abs_mul, abs_neg, abs_of_pos (show (0 : ℝ) < q ^ 4 by positivity)]
        refine mul_le_of_le_one_left (by positivity) ?_
        rw [← Real.norm_eq_abs, ← hP.unit]
        exact PiLp.norm_apply_le ν l
      have h0 : 0 ≤ A * ρ * B z.2.2 := mul_nonneg (mul_nonneg hA0.le hρ0.le) (hB0 z hz.1)
      have := mul_le_mul_of_nonneg_right hνl h0
      nlinarith
    have s12 : SmoothNear (layerSet col) (fun z => defect col (q ^ 4) ν i (frozenD ν l F) z +
        (-(ν l) * q ^ 4) • op col (q ^ 4) (fun _ => 0) (slowCoeff' col i) F z) := by
      have hs2 : SmoothNear (layerSet col) (op col (q ^ 4) (fun _ => 0) (slowCoeff' col i) F) := by
        have h := SmoothNear.finset_sum (S := layerSet col) Finset.univ fun j _ =>
          (smoothNear_coeff col (contDiffOn_slowCoeff' col i j) (q ^ 4)).bilinear
            (smoothNear_slow col hF.smooth (basis j, 0, 0)) (ContinuousLinearMap.lsmul ℝ ℝ)
        obtain ⟨U, hU, hSU, hu⟩ := h
        refine ⟨U, hU, hSU, (hu.const_smul (q ^ 4)).congr fun z _ => ?_⟩
        unfold op
        rw [zero_smul, zero_add]
        rfl
      obtain ⟨U, hU, hSU, hu⟩ := (isLayerField_defect col hP.closed hDF (q ^ 4) ν i).smooth
      obtain ⟨V, hV, hSV, hv⟩ := hs2
      exact ⟨U ∩ V, hU.inter hV, subset_inter hSU hSV,
        (hu.mono inter_subset_left).add ((hv.mono inter_subset_right).const_smul _)⟩
    intro n hn z hz
    rw [JetBound.iteratedFDeriv_eqOn_of_eqOn hDR.smooth s12
      (fun y hy => frozenD_defect col hF (q ^ 4) ν i l hy)
      (subset_closure_interior_layerSet col) n hz.1]
    exact h5 n hn z hz

end BoundaryLayers.LayerCalculus
