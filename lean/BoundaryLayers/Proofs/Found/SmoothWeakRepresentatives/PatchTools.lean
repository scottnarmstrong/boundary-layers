/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Found.Regularity
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.GraphFTC
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Localization and gluing for the weak regularity step in PROOF §§1.2–1.3.
The weak formulations are those at SLN L539–572 and L611–637. -/

noncomputable section

open Set Filter MeasureTheory Function
open scoped ContDiff ENNReal Manifold Topology

namespace BoundaryLayers

variable {d m : ℕ}

public theorem smoothNear_localize {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set (Point d)} {v : Point d → F} (hK : IsCompact K) (hv : SmoothNear K v) :
    ∃ (w : Point d → F), ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
      ∃ U, IsOpen U ∧ K ⊆ U ∧ EqOn w v U := by
  obtain ⟨U, hU, hKU, hv⟩ := hv
  obtain ⟨V, hV, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨T, hT, hVT, hTU, hTc⟩ := exists_open_between_and_isCompact_closure hVc hU hVU
  obtain ⟨η, hη, _, hηs, hη1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hT isClosed_closure hVT
  have hs : tsupport η ⊆ U := by simpa only [tsupport, hηs] using hTU
  refine ⟨fun x => η x • v x, contDiff_iff_contDiffAt.2 fun x => ?_, ?_,
    V, hV, hKV, fun x hx => by simp [(hη1 x).1 (subset_closure hx)]⟩
  · by_cases hx : x ∈ tsupport η
    · exact hη.contDiffAt.smul (hv.contDiffAt (hU.mem_nhds (hs hx)))
    · apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hx] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
  · have hc : HasCompactSupport η := by
      rw [HasCompactSupport, tsupport, hηs]
      exact hTc
    exact hc.smul_right

public theorem scalar_deriv_smoothOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (Point d)} {u : Point d → F} (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U) (i : Fin d) :
    ContDiffOn ℝ ∞ (derivCoord i u) U :=
  (hu.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

public theorem patch_grad_smoothOn {U : Set (Point d)} {u : Field d m}
    (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U) : ContDiffOn ℝ ∞ (gradVec u) U := by
  apply contDiffOn_euclidean.2
  rintro ⟨i, α⟩
  exact contDiffOn_euclidean.1 (scalar_deriv_smoothOn hU hu i) α

public theorem test_off_support {φ : Field d m} {x : Point d} (hx : x ∉ tsupport φ) :
    φ x = 0 ∧ (∀ i, derivCoord i φ x = 0) ∧ gradVec φ x = 0 := by
  simp [gradVec, derivCoord, vec, fderiv_of_notMem_tsupport ℝ hx,
    image_eq_zero_of_notMem_tsupport hx, Pi.zero_def]

public theorem restrict_patch_weak {bc : BoundaryCondition} {D : Set (Point d)}
    {p b : Point d} {R r : ℝ} {A : Coeff d m} {f u : Field d m} {G W : FluxField d m}
    (hD : MeasurableSet D) (hb : Metric.ball b r ⊆ Metric.ball p R)
    (h : PatchWeakEquation bc D p R A f G u W) :
    PatchWeakEquation bc D b r A f G u W := by
  have restrict_grad {S T : Set (Point d)} (hT : MeasurableSet T) (hST : S ⊆ T)
      {a : Field d m} {V : FluxField d m} (hg : HasWeakGradientOn T a V) :
      HasWeakGradientOn S a V := by
    have hμ := Measure.restrict_mono (μ := (volume : Measure (Point d))) hST le_rfl
    refine ⟨hg.1.mono_measure hμ, hg.2.1.mono_measure hμ, fun i φ hφ => ?_⟩
    obtain ⟨h₁, h₂, he⟩ := hg.2.2 i φ ⟨hφ.1, hφ.2.1, fun hc => (hφ.2.2 hc).trans hST⟩
    have hz (x : Point d) (hx : x ∈ T \ S) := test_off_support (φ := φ)
      (fun hp => hx.2 (hφ.2.2 rfl hp))
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hT hST
        (fun x hx => by rw [(hz x hx).2.1 i, inner_zero_right]),
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hT hST
        (fun x hx => by rw [(hz x hx).1, inner_zero_right])] at he
    exact ⟨h₁.mono_measure hμ, h₂.mono_measure hμ, he⟩
  have hST := inter_subset_inter_right D hb
  have hT : MeasurableSet (D ∩ Metric.ball p R) := hD.inter measurableSet_ball
  refine ⟨restrict_grad hT hST h.1,
    fun hc => restrict_grad measurableSet_ball hb (h.2.1 hc),
    fun φ hφ hφs => ?_⟩
  obtain ⟨h₁, h₂, h₃, he⟩ := h.2.2 φ hφ (hφs.trans hb)
  have hz (x : Point d) (hx : x ∈ (D ∩ Metric.ball p R) \ (D ∩ Metric.ball b r)) :=
    test_off_support (φ := φ) (fun ht => hx.2 ⟨hx.1.1, hφs ht⟩)
  unfold volumeLoad gradientPair at he
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hT hST
      (fun x hx => by rw [(hz x hx).2.2, inner_zero_right]),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hT hST
      (fun x hx => by rw [(hz x hx).1, inner_zero_right]),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hT hST
      (fun x hx => by rw [(hz x hx).2.2, inner_zero_right])] at he
  have hμ := Measure.restrict_mono (μ := (volume : Measure (Point d))) hST le_rfl
  exact ⟨h₁.mono_measure hμ, h₂.mono_measure hμ, h₃.mono_measure hμ, he⟩

public theorem memLp_on_compact_subset {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S K U : Set (Point d)} {g : Point d → F} (hS : MeasurableSet S)
    (hK : IsCompact K) (hSK : S ⊆ K) (hKU : K ⊆ U) (hg : ContinuousOn g U) :
    MemLp g 2 (volume.restrict S) := by
  have hfinite : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hSK).trans_lt hK.measure_lt_top⟩
  obtain ⟨C, hC⟩ := (hK.image_of_continuousOn (hg.mono hKU)).isBounded.exists_norm_le
  exact (memLp_const C).mono' ((hg.mono (hSK.trans hKU)).aestronglyMeasurable hS)
    ((ae_restrict_mem hS).mono fun x hx => hC _ (mem_image_of_mem g (hSK hx)))

public theorem integral_deriv_inner {S U : Set (Point d)} (hS : MeasurableSet S)
    (hU : IsOpen U) (hSU : S ⊆ U) {g φ : Field d m}
    (hg : ContDiffOn ℝ ∞ g U) (hφ : EnergyTest .dirichlet S φ) (i : Fin d) :
    (∫ x in S, inner ℝ (g x) (derivCoord i φ x)) =
      -(∫ x in S, inner ℝ (derivCoord i g x) (φ x)) := by
  have hsφ := hφ.2.2 rfl
  let F : Point d → ℝ := fun x => inner ℝ (g x) (φ x)
  have hFs : HasCompactSupport F := hφ.2.1.mono (fun x hx => by
    by_contra hn
    exact hx (by simp [F, show φ x = 0 from notMem_support.mp hn]))
  have hF : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ tsupport φ
    · exact ContDiffAt.inner ℝ (hg.contDiffAt (hU.mem_nhds (hSU (hsφ hx)))) hφ.1.contDiffAt
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
      simp [F, image_eq_zero_of_notMem_tsupport hy]
  have hinteg {H : Point d → ℝ} (hH : ContinuousOn H U) (hh : ∀ x ∉ tsupport φ, H x = 0) :
      Integrable H (volume.restrict S) :=
    ((hH.mono (hsφ.trans hSU)).integrableOn_compact hφ.2.1).integrable_of_forall_notMem_eq_zero hh
      |>.restrict
  have hi₁ : Integrable (fun x => inner ℝ (g x) (derivCoord i φ x)) (volume.restrict S) :=
    hinteg (hg.continuousOn.inner
      ((scalar_deriv_smoothOn isOpen_univ hφ.1.contDiffOn i).continuousOn.mono (subset_univ U)))
      (fun x hx => by rw [(test_off_support hx).2.1, inner_zero_right])
  have hi₂ : Integrable (fun x => inner ℝ (derivCoord i g x) (φ x)) (volume.restrict S) :=
    hinteg ((scalar_deriv_smoothOn hU hg i).continuousOn.inner hφ.1.continuous.continuousOn)
      (fun x hx => by rw [(test_off_support hx).1, inner_zero_right])
  have he : (∫ x in S, derivCoord i F x) = 0 := by
    have hfu : ∀ x ∈ univ \ S, derivCoord i F x = 0 := by
      intro x hx
      have hh : x ∉ tsupport F := fun hn => hx.2 (hsφ (closure_mono
        (show support F ⊆ support φ from fun y hy => by
          by_contra hn'
          exact hy (by simp [F, show φ y = 0 from notMem_support.mp hn'])) hn))
      simp [derivCoord, fderiv_of_notMem_tsupport ℝ hh]
    rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume)
      MeasurableSet.univ (subset_univ S) hfu, Measure.restrict_univ]
    exact integral_coordinate_derivative (hF.of_le (by simp)) hFs i
  have hd : (fun x => derivCoord i F x) =ᵐ[volume.restrict S]
      fun x => inner ℝ (g x) (derivCoord i φ x) + inner ℝ (derivCoord i g x) (φ x) := by
    filter_upwards [ae_restrict_mem hS] with x hx
    have hgd := (hg.contDiffAt (hU.mem_nhds (hSU hx))).differentiableAt (by simp)
    have hφd := hφ.1.differentiable (by simp) x
    simp [F, derivCoord, fderiv_inner_apply ℝ hgd hφd]
  rw [integral_congr_ae hd, integral_add hi₁ hi₂] at he
  exact eq_neg_of_add_eq_zero_left he

public theorem classical_patch_gradient {S K U : Set (Point d)} (hS : MeasurableSet S)
    (hK : IsCompact K) (hSK : S ⊆ K) (hKU : K ⊆ U) (hU : IsOpen U)
    {g : Field d m} (hg : ContDiffOn ℝ ∞ g U) : HasWeakGradientOn S g (gradVec g) := by
  have hgg := patch_grad_smoothOn hU hg
  refine ⟨memLp_on_compact_subset hS hK hSK hKU hg.continuousOn,
    memLp_on_compact_subset hS hK hSK hKU hgg.continuousOn, fun i φ hφ => ?_⟩
  have hrow : fluxRow (gradVec g) i = derivCoord i g := by
    funext x
    ext α
    rfl
  rw [hrow]
  refine ⟨?_, ?_, integral_deriv_inner hS hU (hSK.trans hKU) hg hφ i⟩
  · exact ((hg.continuousOn.inner
      ((scalar_deriv_smoothOn isOpen_univ hφ.1.contDiffOn i).continuousOn.mono (subset_univ U))).mono hKU)
      |>.integrableOn_compact hK |>.mono_set hSK
  · exact ((((scalar_deriv_smoothOn hU hg i).continuousOn.inner
      hφ.1.continuous.continuousOn).mono hKU).integrableOn_compact hK).mono_set hSK

public theorem glue_patch_representatives {ι : Type*} {D : Set (Point d)} {u : Field d m}
    {U : ι → Set (Point d)} {v : ι → Field d m} (hD : IsOpen D) (hU : ∀ i, IsOpen (U i))
    (hc : closure D ⊆ ⋃ i, U i) (hv : ∀ i, ContDiffOn ℝ ∞ (v i) (U i))
    (ha : ∀ i, v i =ᵐ[volume.restrict (D ∩ U i)] u) :
    ∃ w : Field d m, ContDiff ℝ ∞ w ∧ w =ᵐ[volume.restrict D] u := by
  classical
  have hover (i j : ι) : EqOn (v i) (v j) (closure D ∩ (U i ∩ U j)) := by
    have h₁ := (hv i).continuousOn.mono (show closure D ∩ (U i ∩ U j) ⊆ U i from
      inter_subset_right.trans inter_subset_left)
    have h₂ := (hv j).continuousOn.mono (show closure D ∩ (U i ∩ U j) ⊆ U j from
      inter_subset_right.trans inter_subset_right)
    refine Set.EqOn.of_subset_closure ?_ h₁ h₂
      (inter_subset_inter_left _ subset_closure) ((hU i |>.inter (hU j)).closure_inter)
    apply Measure.eqOn_open_of_ae_eq (μ := volume) _ (hD.inter ((hU i).inter (hU j)))
      (h₁.mono (inter_subset_inter_left _ subset_closure))
      (h₂.mono (inter_subset_inter_left _ subset_closure))
    have hi : v i =ᵐ[volume.restrict (D ∩ (U i ∩ U j))] u :=
      ae_restrict_of_ae_restrict_of_subset (inter_subset_inter_right D inter_subset_left) (ha i)
    have hj : v j =ᵐ[volume.restrict (D ∩ (U i ∩ U j))] u :=
      ae_restrict_of_ae_restrict_of_subset (inter_subset_inter_right D inter_subset_right) (ha j)
    exact hi.trans hj.symm
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (I := 𝓘(ℝ, Point d)) isClosed_closure U hU hc
  let w : Field d m := fun x => ∑ᶠ i, ρ i x • v i x
  refine ⟨w, contDiff_iff_contDiffAt.2 fun x => ρ.contDiffAt_finsum fun i hx =>
    (hv i).contDiffAt ((hU i).mem_nhds (hρ i hx)), ?_⟩
  have he (i : ι) : EqOn w (v i) (closure D ∩ U i) := by
    intro x hx
    change (∑ᶠ j, ρ j x • v j x) = v i x
    rw [← ρ.sum_finsupport_smul_eq_finsum x v]
    calc
      (∑ j ∈ ρ.finsupport x, ρ j x • v j x) = ∑ j ∈ ρ.finsupport x, ρ j x • v i x := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjU := hρ j (subset_tsupport _ ((ρ.mem_finsupport x).mp hj))
        rw [hover j i ⟨hx.1, hjU, hx.2⟩]
      _ = v i x := by rw [← Finset.sum_smul, ρ.sum_finsupport x hx.1, one_smul]
  obtain ⟨I, hI, hcover⟩ := (HereditarilyLindelofSpace.isLindelof D).elim_countable_subcover
    U hU (subset_closure.trans hc)
  let _ : Countable I := hI.to_subtype
  have hEq : D = ⋃ i : I, D ∩ U i := by
    refine Subset.antisymm ?_ (iUnion_subset fun _ => inter_subset_left)
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hcover hx)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hx, hxi⟩
  rw [hEq]
  apply (ae_restrict_iUnion_iff _ _).2
  intro i
  have hi : w =ᵐ[volume.restrict (D ∩ U i)] v i :=
    (ae_restrict_mem (hD.inter (hU i)).measurableSet).mono fun x hx =>
      he i ⟨subset_closure hx.1, hx.2⟩
  exact hi.trans (ha i)

end BoundaryLayers
