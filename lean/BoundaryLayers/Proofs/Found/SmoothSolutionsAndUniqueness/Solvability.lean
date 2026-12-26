/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.Solvability
public import BoundaryLayers.Statements.Found.EnergyCore
public import BoundaryLayers.Statements.Found.WeakRegularity
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
public import BoundaryLayers.Statements.Found.Loads
public import BoundaryLayers.Statements.Found.Trace
public import BoundaryLayers.Statements.Found.Poincare
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.Main
import BoundaryLayers.Proofs.Found.CoerciveGradientSpaceSolve.EnergySolve
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Smooth energy representatives and bounded-domain solvability. SLN L539–572
and L580–637 give the weak formulations, compatibility and energy argument.
The local regularity and gluing step follows PROOF §§1.2–1.3. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Manifold Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem smoothNear_mono {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S T : Set (Point d)} {v : Point d → F} (h : SmoothNear T v) (hst : S ⊆ T) :
    SmoothNear S v := by
  obtain ⟨U, hU, hTU, hv⟩ := h
  exact ⟨U, hU, hst.trans hTU, hv⟩

private theorem ae_glue {ι F : Type*} {D : Set (Point d)} {U : ι → Set (Point d)}
    {u v : Point d → F} (ho : ∀ i, IsOpen (U i)) (hcov : D ⊆ ⋃ i, U i)
    (ha : ∀ i, u =ᵐ[volume.restrict (D ∩ U i)] v) : u =ᵐ[volume.restrict D] v := by
  obtain ⟨I, hI, hcover⟩ := (HereditarilyLindelofSpace.isLindelof D).elim_countable_subcover U ho hcov
  let _ : Countable I := hI.to_subtype
  have he : D = ⋃ i : I, D ∩ U i := by
    refine Subset.antisymm ?_ (iUnion_subset fun _ => inter_subset_left)
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hcover hx)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hx, hxi⟩
  -- Rewrite the measure only, keeping the original set in the local hypotheses.
  have hh : ∀ᵐ x ∂volume.restrict (⋃ i : I, D ∩ U i), u x = v x :=
    (ae_restrict_iUnion_iff _ _).2 fun i => ha i
  rwa [← he] at hh

private theorem glue_smooth {ι : Type*} {D : Set (Point d)} {a : Field d m}
    {U : ι → Set (Point d)} {v : ι → Field d m} (hD : IsOpen D)
    (ho : ∀ i, IsOpen (U i)) (hcov : closure D ⊆ ⋃ i, U i)
    (hs : ∀ i, ContDiffOn ℝ ∞ (v i) (U i))
    (ha : ∀ i, v i =ᵐ[volume.restrict (D ∩ U i)] a) :
    ∃ u : Field d m, ContDiff ℝ ∞ u ∧
      (∀ i, EqOn u (v i) (closure D ∩ U i)) ∧ u =ᵐ[volume.restrict D] a := by
  classical
  have hover (i j : ι) : EqOn (v i) (v j) (closure D ∩ (U i ∩ U j)) := by
    have h₁ := hs i |>.continuousOn.mono (show closure D ∩ (U i ∩ U j) ⊆ U i from
      inter_subset_right.trans inter_subset_left)
    have h₂ := hs j |>.continuousOn.mono (show closure D ∩ (U i ∩ U j) ⊆ U j from
      inter_subset_right.trans inter_subset_right)
    refine Set.EqOn.of_subset_closure ?_ h₁ h₂
      (inter_subset_inter_left _ subset_closure) ((ho i |>.inter (ho j)).closure_inter)
    apply Measure.eqOn_open_of_ae_eq (μ := volume) _ (hD.inter ((ho i).inter (ho j)))
      (h₁.mono (inter_subset_inter_left _ subset_closure))
      (h₂.mono (inter_subset_inter_left _ subset_closure))
    have hi : v i =ᵐ[volume.restrict (D ∩ (U i ∩ U j))] a :=
      ae_restrict_of_ae_restrict_of_subset (inter_subset_inter_right D (inter_subset_left : U i ∩ U j ⊆ U i)) (ha i)
    have hj : v j =ᵐ[volume.restrict (D ∩ (U i ∩ U j))] a :=
      ae_restrict_of_ae_restrict_of_subset (inter_subset_inter_right D (inter_subset_right : U i ∩ U j ⊆ U j)) (ha j)
    exact hi.trans hj.symm
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (I := 𝓘(ℝ, Point d)) isClosed_closure U ho hcov
  let u : Field d m := fun x => ∑ᶠ i, ρ i x • v i x
  have hu : ContDiff ℝ ∞ u := contDiff_iff_contDiffAt.2 fun x =>
    ρ.contDiffAt_finsum fun i hx =>
      (hs i).contDiffAt ((ho i).mem_nhds (hρ i hx))
  have he (i : ι) : EqOn u (v i) (closure D ∩ U i) := by
    intro x hx
    change (∑ᶠ j, ρ j x • v j x) = v i x
    rw [← ρ.sum_finsupport_smul_eq_finsum x v]
    calc
      (∑ j ∈ ρ.finsupport x, ρ j x • v j x) =
          ∑ j ∈ ρ.finsupport x, ρ j x • v i x := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjU : x ∈ U j := hρ j (subset_tsupport _ ((ρ.mem_finsupport x).mp hj))
        rw [hover j i ⟨hx.1, hjU, hx.2⟩]
      _ = v i x := by rw [← Finset.sum_smul, ρ.sum_finsupport x hx.1, one_smul]
  refine ⟨u, hu, he, ae_glue ho (subset_closure.trans hcov) fun i => ?_⟩
  have huv : u =ᵐ[volume.restrict (D ∩ U i)] v i :=
    (ae_restrict_mem (hD.inter (ho i)).measurableSet).mono fun x hx =>
      he i ⟨subset_closure hx.1, hx.2⟩
  exact huv.trans (ha i)


private theorem gradVec_smoothOn {U : Set (Point d)} {u : Field d m}
    (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U) : ContDiffOn ℝ ∞ (gradVec u) U := by
  apply contDiffOn_euclidean.2
  rintro ⟨i, α⟩
  exact contDiffOn_euclidean.1
    ((hu.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const) α

private theorem gradVec_eq_of_fderiv_eq {u v : Field d m} {x : Point d}
    (h : fderiv ℝ u x = fderiv ℝ v x) : gradVec u x = gradVec v x := by
  simp only [gradVec, derivCoord, h]

private theorem fderiv_eq_of_gradVec_eq {u v : Field d m} {x : Point d}
    (h : gradVec u x = gradVec v x) : fderiv ℝ u x = fderiv ℝ v x := by
  classical
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext
  intro i
  change fderiv ℝ u x (EuclideanSpace.basisFun (Fin d) ℝ i) =
    fderiv ℝ v x (EuclideanSpace.basisFun (Fin d) ℝ i)
  rw [EuclideanSpace.basisFun_apply]
  ext α
  exact congrArg (fun w : Vec (Fin d × Fin m) => w (i, α)) h

private theorem smooth_eq_add_const {D : Set (Point d)} {u v : Field d m}
    (hD : IsOpen D) (hc : Convex ℝ D) (hu : SmoothNear (closure D) u)
    (hv : SmoothNear (closure D) v) (hg : gradVec v =ᵐ[volume.restrict D] gradVec u) :
    ∃ c : Value m, EqOn v (fun x => u x + c) (closure D) := by
  obtain ⟨U, hU, hDU, hu⟩ := hu
  obtain ⟨V, hV, hDV, hv⟩ := hv
  have hdU := subset_closure.trans hDU
  have hdV := subset_closure.trans hDV
  have he := Measure.eqOn_open_of_ae_eq hg hD
    ((gradVec_smoothOn hV hv).continuousOn.mono hdV)
    ((gradVec_smoothOn hU hu).continuousOn.mono hdU)
  obtain ⟨c, hc'⟩ := hD.exists_eq_add_of_fderiv_eq hc.isPreconnected
    ((hv.differentiableOn (by simp)).mono hdV) ((hu.differentiableOn (by simp)).mono hdU)
    (fun x hx => fderiv_eq_of_gradVec_eq (he hx))
  exact ⟨c, hc'.of_subset_closure (hv.continuousOn.mono hDV)
    ((hu.continuousOn.mono hDU).add continuousOn_const) subset_closure subset_rfl⟩

private theorem weakGradient_congr_value {D : Set (Point d)} {u v : Field d m}
    {W : FluxField d m} (h : HasWeakGradientOn D u W) (he : u =ᵐ[volume.restrict D] v) :
    HasWeakGradientOn D v W := by
  refine ⟨h.1.ae_eq he, h.2.1, fun i φ hφ => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := h.2.2 i φ hφ
  have hi := he.mono (fun x hx => congrArg (fun q => inner ℝ q (derivCoord i φ x)) hx)
  exact ⟨h₁.congr hi, h₂, (integral_congr_ae hi).symm.trans h₃⟩

private theorem representative_congr {bc : BoundaryCondition} {D : Set (Point d)}
    {u v : Field d m} {W : FluxField d m} (hD : IsOpen D)
    (h : LocalEnergyRepresentative bc D u W) (he : u =ᵐ[volume.restrict D] v) :
    LocalEnergyRepresentative bc D v W := by
  intro p R hR
  have he' := ae_restrict_of_ae_restrict_of_subset
    (inter_subset_left : D ∩ Metric.ball p R ⊆ D) he
  refine ⟨weakGradient_congr_value (h p R hR).1 he', fun hb => ?_⟩
  apply weakGradient_congr_value ((h p R hR).2 hb)
  apply (ae_eq_restrict_iff_indicator_ae_eq hD.measurableSet).mp
  rwa [Measure.restrict_restrict hD.measurableSet]

private theorem integral_patch {D B : Set (Point d)} (hD : MeasurableSet D) (hB : MeasurableSet B)
    {v : Point d → ℝ} (hz : ∀ x ∈ D, x ∉ B → v x = 0) :
    (∫ x in D ∩ B, v x) = ∫ x in D, v x := by
  rw [inter_comm D B, ← Measure.restrict_restrict hB, ← integral_indicator hB]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hD] with x hx
  by_cases h : x ∈ B
  · exact indicator_of_mem h v
  · rw [indicator_of_notMem h, hz x hx h]

private theorem gradVec_zero_off_support {φ : Field d m} {x : Point d}
    (hx : x ∉ tsupport φ) : gradVec φ x = 0 := by
  simp [gradVec, derivCoord, vec, fderiv_of_notMem_tsupport ℝ hx, Pi.zero_def]

private theorem energy_on_patch {D : Set (Point d)} {bc : BoundaryCondition}
    {A : Coeff d m} {f a : Field d m} {G W : FluxField d m}
    (hD : IsOpen D) (hf : SmoothNear (closure D) f) (hG : SmoothNear (closure D) G)
    (ha : LocalEnergyRepresentative bc D a W)
    (he : EnergyEquation bc D A (volumeLoad D f G) W)
    (p : Point d) (r : ℝ) (hr : 0 < r) : PatchWeakEquation bc D p r A f G a W := by
  refine ⟨(ha p r hr).1, (ha p r hr).2, fun φ hφ hsub => ?_⟩
  obtain ⟨hfi, hfe⟩ := he.2 φ hφ
  have hball : MeasurableSet (Metric.ball p r) := Metric.isOpen_ball.measurableSet
  have hgrad : ContDiff ℝ ∞ (gradVec φ) := contDiffOn_univ.mp
    (gradVec_smoothOn isOpen_univ hφ.1.contDiffOn)
  let K := closure D ∩ Metric.closedBall p r
  have hK : IsCompact K := (isCompact_closedBall p r).inter_left isClosed_closure
  have hk : D ∩ Metric.ball p r ⊆ K :=
    inter_subset_inter subset_closure Metric.ball_subset_closedBall
  obtain ⟨Uf, _, hUf, hsf⟩ := hf
  obtain ⟨UG, _, hUG, hsG⟩ := hG
  refine ⟨hfi.mono_measure (Measure.restrict_mono_set _ inter_subset_left), ?_, ?_, ?_⟩
  · exact ((hsf.continuousOn.mono (inter_subset_left.trans hUf)).inner
      hφ.1.continuous.continuousOn).integrableOn_compact hK |>.mono_set hk
  · exact ((hsG.continuousOn.mono (inter_subset_left.trans hUG)).inner
      hgrad.continuous.continuousOn).integrableOn_compact hK |>.mono_set hk
  have hzero (x : Point d) (hx : x ∉ Metric.ball p r) : φ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun ht => hx (hsub ht))
  have hgzero (x : Point d) (hx : x ∉ Metric.ball p r) : gradVec φ x = 0 :=
    gradVec_zero_off_support (fun ht => hx (hsub ht))
  rw [integral_patch hD.measurableSet hball (fun x _ hx => by
        simp [gradientPair, hgzero x hx]), hfe]
  unfold volumeLoad
  rw [integral_patch hD.measurableSet hball (fun x _ hx => by simp [hzero x hx]),
    integral_patch hD.measurableSet hball (fun x _ hx => by simp [hgzero x hx])]

private theorem elliptic_congr_open {U : Set (Point d)} {A : Coeff d m} {u v : Field d m}
    (hU : IsOpen U) (he : EqOn (gradVec u) (gradVec v) U) :
    EqOn (ellipticOp A u) (ellipticOp A v) U := by
  intro x hx
  have hflux (i : Fin d) : EqOn (flux A u i) (flux A v i) U := by
    intro y hy
    have h := fderiv_eq_of_gradVec_eq (he hy)
    simp only [flux, derivCoord, h]
  have hder (i : Fin d) : fderiv ℝ (flux A u i) x = fderiv ℝ (flux A v i) x :=
    (show flux A u i =ᶠ[𝓝 x] flux A v i from
      Filter.Eventually.mono (hU.mem_nhds hx) fun y hy => hflux i hy).fderiv_eq
  simp only [ellipticOp, derivCoord, hder]

/-- The local smooth representatives give one smooth field and a single additive
constant in the free-trace case. -/
public theorem SmoothEnergySolution.of_inputs (hreconstruct : EnergyReconstruct.Stmt) (hpatch : WeakPatchSmooth.Stmt) :
    SmoothEnergySolution.Stmt := by
  intro d m Ω D n hd hclass bc p r ell A f G W hp hpb hr hA hAs hf hfs hG hmean he
  obtain ⟨hD, _, hconv, _, _, _⟩ := DomainClassBasic.proof Ω D n hd hclass
  have hproper : bc = .dirichlet → D ≠ univ := by
    intro hb hu
    simpa [hu] using hpb hb
  obtain ⟨a, ha⟩ := hreconstruct Ω D n bc hd hclass hproper W he.1
  have hloc (i : closure D) := hpatch Ω D n bc i 2 ell A f a G W hd hclass i.2
    (by norm_num) hA (fun j k α β => smoothNear_mono (hAs j k α β) inter_subset_left)
    (smoothNear_mono hf inter_subset_left) (smoothNear_mono hG inter_subset_left)
    (energy_on_patch hD hf hG ha he i 2 (by norm_num))
  choose v hvs hva hvW hvop hvbc using hloc
  choose U hU hUv hs using hvs
  let V : closure D → Set (Point d) := fun i => U i ∩ Metric.ball (i : Point d) (2 / 2)
  have hV (i : closure D) : IsOpen (V i) := (hU i).inter Metric.isOpen_ball
  have hcover : closure D ⊆ ⋃ i, V i := by
    intro x hx
    let i : closure D := ⟨x, hx⟩
    have hb : x ∈ Metric.ball (i : Point d) (2 / 2) := Metric.mem_ball_self (by norm_num)
    exact mem_iUnion.mpr ⟨i, hUv i ⟨hx, hb⟩, hb⟩
  have hsV (i : closure D) : ContDiffOn ℝ ∞ (v i) (V i) := (hs i).mono inter_subset_left
  have hsmall (i : closure D) : D ∩ V i ⊆ D ∩ Metric.ball (i : Point d) (2 / 2) :=
    inter_subset_inter_right _ inter_subset_right
  obtain ⟨u, hu, huv, hua⟩ := glue_smooth hD hV hcover hsV
    (fun i => ae_restrict_of_ae_restrict_of_subset (hsmall i) (hva i))
  have hus : SmoothNear (closure D) u := ⟨univ, isOpen_univ, subset_univ _, hu.contDiffOn⟩
  have hug (i : closure D) : EqOn (gradVec u) (gradVec (v i)) (closure D ∩ V i) := by
    refine Set.EqOn.of_subset_closure ?_
      ((gradVec_smoothOn isOpen_univ hu.contDiffOn).continuousOn.mono (subset_univ _))
      ((gradVec_smoothOn (hV i) (hsV i)).continuousOn.mono inter_subset_right)
      (inter_subset_inter_left _ subset_closure) ((hV i).closure_inter)
    intro x hx
    apply gradVec_eq_of_fderiv_eq
    have heq : u =ᶠ[𝓝 x] v i :=
      Filter.Eventually.mono ((hD.inter (hV i)).mem_nhds hx) fun y hy =>
        huv i ⟨subset_closure hy.1, hy.2⟩
    exact heq.fderiv_eq
  have huW : gradVec u =ᵐ[volume.restrict D] W :=
    ae_glue hV (subset_closure.trans hcover) fun i => by
      have h : gradVec u =ᵐ[volume.restrict (D ∩ V i)] gradVec (v i) :=
        (ae_restrict_mem (hD.inter (hV i)).measurableSet).mono fun x hx =>
          hug i ⟨subset_closure hx.1, hx.2⟩
      exact h.trans (ae_restrict_of_ae_restrict_of_subset (hsmall i) (hvW i))
  refine ⟨u, hus, representative_congr hD ha hua.symm, huW, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (subset_closure hx))
    exact (elliptic_congr_open (hD.inter (hV i))
      ((hug i).mono (inter_subset_inter_left _ subset_closure)) ⟨hx, hi⟩).trans
      (hvop i (hsmall i ⟨hx, hi⟩))
  · cases bc with
    | dirichlet =>
      intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (frontier_subset_closure hx))
      exact (huv i ⟨frontier_subset_closure hx, hi⟩).trans (hvbc i ⟨hx, hi.2⟩)
    | conormal =>
      intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (frontier_subset_closure hx))
      have h := fderiv_eq_of_gradVec_eq (hug i ⟨frontier_subset_closure hx, hi⟩)
      have hcon := hvbc i x ⟨hx, hi.2⟩
      simpa only [conormal, flux, derivCoord, h] using hcon
  · intro w hw hwW hwb
    obtain ⟨c, hc⟩ := smooth_eq_add_const hD hconv hus hw (hwW.trans huW.symm)
    refine ⟨c, fun hb => ?_, hc⟩
    subst bc
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (frontier_subset_closure (hpb rfl)))
    have hzero := (huv i ⟨frontier_subset_closure (hpb rfl), hi⟩).trans
      (hvbc i ⟨hpb rfl, hi.2⟩)
    have hc' := hc (frontier_subset_closure (hpb rfl))
    change w p = u p + c at hc'
    simpa [hwb rfl (hpb rfl), hzero] using hc'.symm

private theorem smoothNear_of_global {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set (Point d)} {u : Point d → F} (hu : ContDiff ℝ ∞ u) : SmoothNear S u :=
  ⟨univ, isOpen_univ, subset_univ _, hu.contDiffOn⟩

private theorem smoothNear_sub {S : Set (Point d)} {u v : Field d m}
    (hu : SmoothNear S u) (hv : SmoothNear S v) : SmoothNear S (u - v) := by
  obtain ⟨U, hU, hsU, hu⟩ := hu
  obtain ⟨V, hV, hsV, hv⟩ := hv
  exact ⟨U ∩ V, hU.inter hV, subset_inter hsU hsV,
    (hu.mono inter_subset_left).sub (hv.mono inter_subset_right)⟩

private theorem smoothNear_point {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set (Point d)} {u : Point d → F} (hu : SmoothNear S u) {x : Point d} (hx : x ∈ S) :
    DifferentiableAt ℝ u x := by
  obtain ⟨U, hU, hs, hu⟩ := hu
  exact ((hu.contDiffAt (hU.mem_nhds (hs hx))).differentiableAt (by simp))

private theorem smoothNear_aesm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set (Point d)} {u : Point d → F} {μ : Measure (Point d)}
    (hS : MeasurableSet S) (hu : SmoothNear S u) : AEStronglyMeasurable u (μ.restrict S) := by
  obtain ⟨U, _, hSU, hu⟩ := hu
  exact (hu.continuousOn.mono hSU).aestronglyMeasurable hS

private theorem normLp_ae {E : Type*} [NormedAddCommGroup E] {μ : Measure (Point d)}
    {f g : Point d → E} (h : f =ᵐ[μ] g) : normLp 2 μ f = normLp 2 μ g := by
  rw [normLp, normLp, ← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_congr_ae h]

private theorem normLp_le_of_ae {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {μ : Measure (Point d)} {u : Point d → E} {v : Point d → F} {B : ℝ}
    (hB : 0 ≤ B) (hu : AEStronglyMeasurable u μ) (hv : MemLp v 2 μ)
    (h : ∀ᵐ x ∂μ, ‖u x‖ ≤ B * ‖v x‖) : normLp 2 μ u ≤ B * normLp 2 μ v := by
  have hp : exponent 2 = 2 := by norm_num [exponent]
  simp only [normLp, hp, ← toReal_eLpNorm]
  have he := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hu h (2 : ℝ≥0∞)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv.eLpNorm_ne_top) he

private theorem inner_load_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure (Point d)} {f v : Point d → E} (hf : MemLp f 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun x => inner ℝ (f x) (v x)) μ ∧
      |∫ x, inner ℝ (f x) (v x) ∂μ| ≤ normLp 2 μ f * normLp 2 μ v := by
  have he := hf.coeFn_toLp.comp₂ (inner ℝ) hv.coeFn_toLp
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) _ _).congr he, ?_⟩
  rw [← integral_congr_ae he, ← L2.inner_def]
  simpa [Lp.norm_toLp, normLp, exponent, lpNorm] using
    abs_real_inner_le_norm (hf.toLp f) (hv.toLp v)

private theorem norm_fderiv_le_gradVec (u : Field d m) (x : Point d) :
    ‖fderiv ℝ u x‖ ≤ ‖gradVec u x‖ := by
  classical
  let L := fderiv ℝ u x
  refine L.opNorm_le_bound (norm_nonneg _) fun z => ?_
  have hz : (∑ i, z i • basis i) = z := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, basis] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr z
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq (L z),
    EuclideanSpace.real_norm_sq_eq z, EuclideanSpace.real_norm_sq_eq (gradVec u x),
    Fintype.sum_prod_type_right, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  have hj : L z j = ∑ i, z i * L (basis i) j := by
    nth_rw 1 [← hz]
    simp [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
  rw [hj, mul_comm]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

private theorem act_smooth {S : Set (Point d)} {A : Coeff d m} {u : Field d m}
    (hA : SmoothCoeffNear S A) (hu : SmoothNear S u) :
    SmoothNear S (actOnGradient A (gradVec u)) := by
  obtain ⟨U, hU, hSU, hu⟩ := hu
  choose V hV hSV hs using hA
  let T := U ∩ ⋂ i, ⋂ j, ⋂ α, ⋂ β, V i j α β
  have hT : IsOpen T := hU.inter
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun α => isOpen_iInter_of_finite fun β => hV i j α β)
  refine ⟨T, hT, fun x hx => ⟨hSU hx, by simpa only [mem_iInter] using
    (fun i j α β => hSV i j α β hx)⟩, ?_⟩
  have hgrad := contDiffOn_euclidean.1 (gradVec_smoothOn hT (hu.mono inter_subset_left))
  apply contDiffOn_euclidean.2
  rintro ⟨i, α⟩
  change ContDiffOn ℝ ∞ (fun x => ∑ j, ∑ β, A x i j α β * gradVec u x (j, β)) T
  exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun β _ =>
    ((hs i j α β).mono fun x hx =>
      mem_iInter.mp (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hx.2 i) j) α) β).mul (hgrad (j, β))

private theorem fluxRow_smoothOn {S : Set (Point d)} {G : FluxField d m}
    (hG : ContDiffOn ℝ ∞ G S) (i : Fin d) : ContDiffOn ℝ ∞ (fluxRow G i) S :=
  contDiffOn_euclidean.2 fun α => contDiffOn_euclidean.1 hG (i, α)

private theorem fluxDiv_smooth {S : Set (Point d)} {G : FluxField d m}
    (hG : SmoothNear S G) : SmoothNear S (fluxDiv G) := by
  obtain ⟨U, hU, hSU, hG⟩ := hG
  refine ⟨U, hU, hSU, ContDiffOn.sum fun i _ => ?_⟩
  exact ((fluxRow_smoothOn hG i).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

private theorem flux_smooth {S : Set (Point d)} {A : Coeff d m} {u : Field d m}
    (hA : SmoothCoeffNear S A) (hu : SmoothNear S u) (i : Fin d) : SmoothNear S (flux A u i) := by
  obtain ⟨U, hU, hSU, hUdiff⟩ := act_smooth hA hu
  exact ⟨U, hU, hSU, fluxRow_smoothOn hUdiff i⟩

private theorem act_norm_bound {D : Set (Point d)} {M : ℝ} {A : Coeff d m}
    (hA : ScaledCoeffBound 0 1 D M A) (hM : 0 ≤ M) (W : FluxField d m)
    {x : Point d} (hx : x ∈ D) :
    ‖actOnGradient A W x‖ ≤ ((d : ℝ) * m) ^ 2 * M * ‖W x‖ := by
  let k : ℝ := (d : ℝ) * m
  have hc (p : Fin d × Fin m) : ‖actOnGradient A W x p‖ ≤ k * (M * ‖W x‖) := calc
    ‖actOnGradient A W x p‖ ≤ ∑ j, ∑ β, ‖A x p.1 j p.2 β * W x (j, β)‖ := by
      change ‖∑ j, ∑ β, A x p.1 j p.2 β * W x (j, β)‖ ≤ _
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ _j : Fin d, ∑ _β : Fin m, M * ‖W x‖ := by
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun β _ => ?_
      have hb : ‖A x p.1 j p.2 β‖ ≤ M := by simpa using hA p.1 j p.2 β 0 le_rfl x hx
      rw [norm_mul]
      exact mul_le_mul hb (PiLp.norm_apply_le _ _) (norm_nonneg _) hM
    _ = k * (M * ‖W x‖) := by simp [k, mul_assoc]
  let b := EuclideanSpace.basisFun (Fin d × Fin m) ℝ
  calc
    ‖actOnGradient A W x‖ = ‖∑ p, actOnGradient A W x p • b p‖ :=
      congrArg norm (b.sum_repr (actOnGradient A W x)).symm
    _ ≤ ∑ p, ‖actOnGradient A W x p • b p‖ := norm_sum_le _ _
    _ ≤ ∑ _p : Fin d × Fin m, k * (M * ‖W x‖) := by
      refine Finset.sum_le_sum fun p _ => ?_
      rw [norm_smul, b.orthonormal.norm_eq_one p, mul_one]
      exact hc p
    _ = _ := by simp [k, Fintype.card_prod, pow_two, mul_assoc]

private theorem cutoff_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (Point d)} {η : Point d → ℝ} {g : Point d → F}
    (hU : IsOpen U) (hη : ContDiff ℝ ∞ η) (ht : tsupport η ⊆ U)
    (hg : ContDiffOn ℝ ∞ g U) : ContDiff ℝ ∞ (η • g) := by
  apply contDiff_iff_contDiffAt.2
  intro x
  by_cases hx : x ∈ tsupport η
  · exact hη.contDiffAt.smul (hg.contDiffAt (hU.mem_nhds (ht hx)))
  · apply (contDiff_const (c := (0 : F))).contDiffAt.congr_of_eventuallyEq
    exact Filter.Eventually.mono ((isClosed_tsupport η).isOpen_compl.mem_nhds hx) fun y hy =>
      show η y • g y = 0 by rw [image_eq_zero_of_notMem_tsupport (f := η) hy, zero_smul]

private theorem boundary_flux_lift (Ω : Domain d) {g : Field d m}
    (hg : SmoothNear (boundary Ω) g) :
    ∃ g' : Field d m, ContDiff ℝ ∞ g' ∧ EqOn g' g (boundary Ω) ∧
      ∃ G : FluxField d m, ContDiff ℝ ∞ G ∧ EqOn (normalFlux Ω.normal G) g (boundary Ω) := by
  obtain ⟨U, hU, hBdyU, hg⟩ := hg
  obtain ⟨V, hV, hBdyV, hn⟩ := Ω.smoothNormal
  obtain ⟨R, hR⟩ := (Ω.bounded.closure.subset frontier_subset_closure).subset_ball (0 : Point d)
  let T := U ∩ V ∩ Metric.ball 0 R
  have hT : IsOpen T := (hU.inter hV).inter Metric.isOpen_ball
  have hBdyT : boundary Ω ⊆ T := subset_inter (subset_inter hBdyU hBdyV) hR
  obtain ⟨T', hT', hBdyT', hT'T⟩ := normal_exists_closure_subset isClosed_frontier hT hBdyT
  have hinside : boundary Ω ⊆ interior (closure T') := by
    exact hBdyT'.trans (by simpa [hT'.interior_eq] using interior_mono (subset_closure (s := T')))
  obtain ⟨η, hη1, hη0, _⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (I := 𝓘(ℝ, Point d)) (n := (⊤ : ℕ∞)) isClosed_frontier hinside
  have hη : ContDiff ℝ ∞ (η : Point d → ℝ) := contMDiff_iff_contDiff.mp η.contMDiff
  have hts : tsupport (η : Point d → ℝ) ⊆ T :=
    (closure_minimal (fun x hx => by
      by_contra h
      exact hx (hη0 x h)) isClosed_closure).trans hT'T
  let g' : Field d m := fun x => η x • g x
  let n' : Point d → Point d := fun x => η x • Ω.normal x
  have hg' : ContDiff ℝ ∞ g' :=
    cutoff_smul hU hη (hts.trans (inter_subset_left.trans inter_subset_left)) hg
  have hn' : ContDiff ℝ ∞ n' :=
    cutoff_smul hV hη (hts.trans (inter_subset_left.trans inter_subset_right)) hn
  have hOn (x : Point d) (hx : x ∈ boundary Ω) : η x = 1 := hη1.self_of_nhdsSet x hx
  refine ⟨g', hg', fun x hx => by simp [g', hOn x hx], ?_⟩
  let G : FluxField d m := fun x => vec fun (i, α) => n' x i * g' x α
  have hG : ContDiff ℝ ∞ G := by
    apply contDiff_euclidean.2
    rintro ⟨i, α⟩
    exact (contDiff_euclidean.1 hn' i).mul (contDiff_euclidean.1 hg' α)
  refine ⟨G, hG, fun x hx => ?_⟩
  have hrow (i : Fin d) : fluxRow G i x = Ω.normal x i • g x := by
    ext α
    change n' x i * g' x α = (Ω.normal x i • g x) α
    simp [n', g', hOn x hx]
  have hn₁ : ‖Ω.normal x‖ = 1 := by
    obtain ⟨q, _, _, hq⟩ := Ω.definingFunction
    exact (hq x hx).2.1
  simp only [normalFlux, hrow, smul_smul, ← Finset.sum_smul]
  have he := EuclideanSpace.real_norm_sq_eq (Ω.normal x)
  simp only [hn₁, pow_two, mul_one] at he
  rw [← he, one_smul]

private theorem inner_row_sum (G : FluxField d m) (φ : Field d m) (x : Point d) :
    (∑ i, inner ℝ (fluxRow G i x) (derivCoord i φ x)) = inner ℝ (G x) (gradVec φ x) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type]
  rfl

private theorem flux_pair_green (hdiv : DomainDivergence.Stmt) {Ω : Domain d}
    (hd : 2 ≤ d) (hc : InDomainClass Ω Ω.interior Ω.normal)
    {G : FluxField d m} {φ : Field d m} (hG : ContDiff ℝ ∞ G) (hφ : ContDiff ℝ ∞ φ)
    (h₁ : Integrable (fun x => inner ℝ (fluxDiv G x) (φ x)) (bulk Ω))
    (h₂ : Integrable (fun x => inner ℝ (G x) (gradVec φ x)) (bulk Ω)) :
    (∫ x, inner ℝ (fluxDiv G x) (φ x) ∂bulk Ω) +
        (∫ x, inner ℝ (G x) (gradVec φ x) ∂bulk Ω) =
      ∫ x, inner ℝ (normalFlux Ω.normal G x) (φ x) ∂surface Ω := by
  let L : ℝ →L[ℝ] Value 1 := (ContinuousLinearMap.id ℝ ℝ).smulRight (vec fun _ => 1)
  let P : FluxField d 1 := fun x => vec fun i => inner ℝ (fluxRow G i.1 x) (φ x)
  have hP : ContDiff ℝ ∞ P := by
    apply contDiff_euclidean.2
    rintro ⟨i, a⟩
    exact (contDiffOn_univ.mp (fluxRow_smoothOn hG.contDiffOn i)).inner ℝ hφ
  have hrow (i : Fin d) : fluxRow P i = fun x => L (inner ℝ (fluxRow G i x) (φ x)) := by
    funext x
    ext a
    change inner ℝ (fluxRow G i x) (φ x) = inner ℝ (fluxRow G i x) (φ x) * 1
    exact (mul_one _).symm
  let π : Value 1 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 => ℝ) 0
  have hπ (r : ℝ) : π (L r) = r := mul_one r
  have hdP (x : Point d) : π (fluxDiv P x) =
      inner ℝ (fluxDiv G x) (φ x) + inner ℝ (G x) (gradVec φ x) := by
    have hder (i : Fin d) : π (derivCoord i (fluxRow P i) x) =
        inner ℝ (derivCoord i (fluxRow G i) x) (φ x) +
          inner ℝ (fluxRow G i x) (derivCoord i φ x) := by
      have hgi := (contDiffOn_univ.mp (fluxRow_smoothOn hG.contDiffOn i)).differentiable
        (by simp) x
      have hφi := hφ.differentiable (by simp) x
      have hh := L.hasFDerivAt.comp x ((hgi.inner ℝ hφi).hasFDerivAt)
      rw [derivCoord, hrow i, show (fun y => L (inner ℝ (fluxRow G i y) (φ y))) =
        L ∘ (fun y => inner ℝ (fluxRow G i y) (φ y)) from rfl, hh.fderiv]
      simp only [ContinuousLinearMap.comp_apply, hπ]
      simpa only [derivCoord, add_comm] using fderiv_inner_apply ℝ hgi hφi (basis i)
    simp only [fluxDiv, map_sum, hder, Finset.sum_add_distrib, sum_inner, inner_row_sum]
  have hnP (x : Point d) : π (normalFlux Ω.normal P x) =
      inner ℝ (normalFlux Ω.normal G x) (φ x) := by
    simp [normalFlux, map_sum, map_smul, hrow, hπ, sum_inner, real_inner_smul_left]
  obtain ⟨hi, hn, he⟩ := hdiv Ω Ω.interior Ω.normal hd hc P (smoothNear_of_global hP)
    (Or.inl Ω.bounded)
  have he' := congrArg π he
  rw [← π.integral_comp_comm hi, ← π.integral_comp_comm hn] at he'
  change (∫ x, π (fluxDiv P x) ∂bulk Ω) = ∫ x, π (normalFlux Ω.normal P x) ∂surface Ω at he'
  simpa only [hdP, hnP, integral_add h₁ h₂] using he'

private def neumannLoad (Ω : Domain d) (f g φ : Field d m) : ℝ :=
  (∫ x, inner ℝ (f x) (φ x) ∂bulk Ω) + ∫ x, inner ℝ (g x) (φ x) ∂surface Ω

private theorem integral_inner_shift {μ : Measure (Point d)} {f φ : Field d m}
    (hf : Integrable f μ) (hφ : Integrable (fun x => inner ℝ (f x) (φ x)) μ)
    (c : Value m) : (∫ x, inner ℝ (f x) (φ x - c) ∂μ) =
      (∫ x, inner ℝ (f x) (φ x) ∂μ) - inner ℝ (∫ x, f x ∂μ) c := by
  simp_rw [inner_sub_right]
  rw [integral_sub hφ (hf.inner_const c)]
  congr 1
  calc
    (∫ x, inner ℝ (f x) c ∂μ) = ∫ x, inner ℝ c (f x) ∂μ :=
      integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _)
    _ = _ := (integral_inner hf c).trans (real_inner_comm _ _)

private theorem neumann_load_bound (hP : ConvexMeanPoincare.Stmt) (hT : DomainTrace.Stmt)
    (Ω : Domain d) (hd : 2 ≤ d) (hΩ : IsOpen Ω.interior) (L : ℝ) (hL : 0 < L)
    (hdiam : ∀ x ∈ Ω.interior, ∀ y ∈ Ω.interior, dist x y ≤ L) :
    ∃ B > 0, ∀ (f g : Field d m), MemLp f 2 (bulk Ω) → MemLp g 2 (surface Ω) →
      Integrable f (bulk Ω) → Integrable g (surface Ω) →
      (∫ x, f x ∂bulk Ω) + (∫ x, g x ∂surface Ω) = 0 →
      BoundedEnergyLoad .conormal Ω.interior (neumannLoad Ω f g)
        (B * (normLp 2 (bulk Ω) f + normLp 2 (surface Ω) g)) := by
  obtain ⟨P, hPpos, hp⟩ := hP hd
  obtain ⟨T, hTpos, ht⟩ := hT Ω hd
  let a := P * L
  let b := Real.sqrt (T * (a + a ^ 2))
  have ha : 0 < a := mul_pos hPpos hL
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hbq : b ^ 2 = T * (a + a ^ 2) := Real.sq_sqrt (by positivity)
  refine ⟨max a b, ha.trans_le (le_max_left _ _), fun f g hf hg hfi hgi hcomp => ?_⟩
  have hi (v : Field d m) (hv : ContDiff ℝ ∞ v) :
      Integrable (fun x => inner ℝ (f x) (v x)) (bulk Ω) ∧
      Integrable (fun x => inner ℝ (g x) (v x)) (surface Ω) := by
    obtain ⟨hv₁, _, hv₂, _⟩ := ht v (smoothNear_of_global hv)
    exact ⟨(inner_load_bound hf hv₁).1, (inner_load_bound hg hv₂).1⟩
  refine ⟨fun u v hu hv => ?_, fun c u hu => ?_, fun φ hφ => ?_⟩
  · obtain ⟨hu₁, hu₂⟩ := hi u hu.1
    obtain ⟨hv₁, hv₂⟩ := hi v hv.1
    simp only [neumannLoad, Pi.add_apply, inner_add_right, integral_add hu₁ hv₁,
      integral_add hu₂ hv₂]
    ring
  · simp only [neumannLoad, Pi.smul_apply, real_inner_smul_right, integral_const_mul, mul_add]
  · let v : Field d m := fun x => φ x - volumeMean Ω.interior φ
    have hv : ContDiff ℝ ∞ v := hφ.1.sub contDiff_const
    obtain ⟨_, hφgrad, _, hvp⟩ := hp Ω.interior L hΩ Ω.nonempty Ω.convex hL hdiam φ
      (smoothNear_of_global hφ.1)
    obtain ⟨hvb, hvder, hvs, hsv⟩ := ht v (smoothNear_of_global hv)
    let N := normLp 2 (bulk Ω) (gradVec φ)
    have hN : 0 ≤ N := lpNorm_nonneg
    have hvderN : normLp 2 (bulk Ω) (fun x => fderiv ℝ v x) ≤ N := by
      apply (normLp_le_of_ae (B := 1) zero_le_one hvder.aestronglyMeasurable hφgrad ?_).trans_eq
        (one_mul _)
      exact ae_of_all _ fun x => by
        rw [show fderiv ℝ v x = fderiv ℝ φ x from fderiv_sub_const _, one_mul]
        exact norm_fderiv_le_gradVec φ x
    have hvbN : normLp 2 (bulk Ω) v ≤ a * N := hvp
    have hvsN : normLp 2 (surface Ω) v ≤ b * N := by
      have hnon : 0 ≤ b * N := mul_nonneg hb hN
      apply (sq_le_sq₀ lpNorm_nonneg hnon).mp
      refine hsv.trans ?_
      rw [mul_pow, hbq, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hTpos.le
      calc
        _ ≤ (a * N) * N + (a * N) ^ 2 :=
          add_le_add (mul_le_mul hvbN hvderN lpNorm_nonneg (mul_nonneg ha.le hN))
            (pow_le_pow_left₀ lpNorm_nonneg hvbN 2)
        _ = _ := by ring
    have hshift : neumannLoad Ω f g v = neumannLoad Ω f g φ := by
      obtain ⟨hif, hig⟩ := hi φ hφ.1
      unfold neumannLoad
      rw [integral_inner_shift hfi hif, integral_inner_shift hgi hig]
      have hzero := congrArg (fun y => inner ℝ y (volumeMean Ω.interior φ)) hcomp
      simp only [inner_add_left, inner_zero_left] at hzero
      linarith
    rw [← hshift, neumannLoad]
    calc
      _ ≤ |∫ x, inner ℝ (f x) (v x) ∂bulk Ω| + |∫ x, inner ℝ (g x) (v x) ∂surface Ω| :=
        abs_add_le ..
      _ ≤ normLp 2 (bulk Ω) f * (a * N) + normLp 2 (surface Ω) g * (b * N) :=
        add_le_add ((inner_load_bound hf hvb).2.trans (mul_le_mul_of_nonneg_left hvbN lpNorm_nonneg))
          ((inner_load_bound hg hvs).2.trans (mul_le_mul_of_nonneg_left hvsN lpNorm_nonneg))
      _ ≤ _ := by
        change _ ≤ max a b * (normLp 2 (bulk Ω) f + normLp 2 (surface Ω) g) * N
        calc
          _ = (normLp 2 (bulk Ω) f * a + normLp 2 (surface Ω) g * b) * N := by ring
          _ ≤ _ := by
            rw [mul_add]
            exact mul_le_mul_of_nonneg_right (add_le_add
              ((mul_le_mul_of_nonneg_left (le_max_left a b) lpNorm_nonneg).trans_eq (mul_comm _ _))
              ((mul_le_mul_of_nonneg_left (le_max_right a b) lpNorm_nonneg).trans_eq (mul_comm _ _))) hN

private theorem flux_sub_at {A : Coeff d m} {u v : Field d m} {x : Point d}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (i : Fin d) :
    flux A (u - v) i x = flux A u i x - flux A v i x := by
  ext α
  simp [flux, vec, derivCoord, fderiv_sub hu hv, mul_sub, Finset.sum_sub_distrib]

private theorem elliptic_sub_at {S : Set (Point d)} {A : Coeff d m} {u v : Field d m}
    (hA : SmoothCoeffNear S A) (hu : SmoothNear S u) (hv : SmoothNear S v)
    {x : Point d} (hx : x ∈ S) :
    ellipticOp A (u - v) x = ellipticOp A u x - ellipticOp A v x := by
  obtain ⟨U, hU, hSU, hsu⟩ := hu
  obtain ⟨V, hV, hSV, hsv⟩ := hv
  have hder (i : Fin d) : fderiv ℝ (flux A (u - v) i) x =
      fderiv ℝ (flux A u i) x - fderiv ℝ (flux A v i) x := by
    have he : flux A (u - v) i =ᶠ[𝓝 x] flux A u i - flux A v i :=
      Filter.Eventually.mono ((hU.inter hV).mem_nhds ⟨hSU hx, hSV hx⟩) fun y hy =>
        flux_sub_at ((hsu.contDiffAt (hU.mem_nhds hy.1)).differentiableAt (by simp))
          ((hsv.contDiffAt (hV.mem_nhds hy.2)).differentiableAt (by simp)) i
    exact he.fderiv_eq.trans (fderiv_sub
      (smoothNear_point (flux_smooth hA ⟨U, hU, hSU, hsu⟩ i) hx)
      (smoothNear_point (flux_smooth hA ⟨V, hV, hSV, hsv⟩ i) hx))
  simp only [ellipticOp, derivCoord, hder, sub_apply, Finset.sum_sub_distrib]
  abel

private theorem conormal_sub_at {A : Coeff d m} {u v : Field d m} {x n : Point d}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    conormal A n (u - v) x = conormal A n u x - conormal A n v x := by
  simp only [conormal, flux_sub_at hu hv, smul_sub, Finset.sum_sub_distrib]

private theorem gradientPair_lower {A : Coeff d m} {ell : ℝ} (hA : Elliptic ell A)
    (W : FluxField d m) (x : Point d) : ell * ‖W x‖ ^ 2 ≤ gradientPair A W W x := by
  have hnorm : gradientNormSq (fun i α => W x (i, α)) = ‖W x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    rfl
  have hpair : energyForm A x (fun i α => W x (i, α)) = gradientPair A W W x := by
    simp only [energyForm, gradientPair, actOnGradient, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, vec, Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro α _
    apply Finset.sum_congr rfl
    intro β _
    ring
  rw [← hnorm, ← hpair]
  exact (hA.2 x _).1

private theorem bulk_real_pos (Ω : Domain d) (hΩ : IsOpen Ω.interior) :
    0 < (bulk Ω).real univ := by
  rw [bulk, measureReal_restrict_apply_univ, Measure.real]
  exact ENNReal.toReal_pos (ne_of_gt (hΩ.measure_pos volume Ω.nonempty)) <|
    ne_of_lt ((measure_mono subset_closure).trans_lt Ω.bounded.isCompact_closure.measure_lt_top)

private theorem bounded_unique (hgreen : DomainGreen.Stmt) {Ω : Domain d}
    (hd : 2 ≤ d) (hO : IsOpen Ω.interior) (hc : InDomainClass Ω Ω.interior Ω.normal)
    (hbdy : (boundary Ω).Nonempty) {A : Coeff d m} {ell : ℝ}
    (he : Elliptic ell A) (hs : SmoothCoeffNear (closure Ω.interior) A)
    {bc : BoundaryCondition} {f g u v : Field d m}
    (hu : SmoothNear (closure Ω.interior) u) (hv : SmoothNear (closure Ω.interior) v)
    (huf : EqOn (ellipticOp A u) f Ω.interior) (hvf : EqOn (ellipticOp A v) f Ω.interior)
    (hub : HasBoundaryCondition bc (boundary Ω) Ω.normal A u g)
    (hvb : HasBoundaryCondition bc (boundary Ω) Ω.normal A v g)
    (hun : bc = .conormal → (∫ x, u x ∂bulk Ω) = 0)
    (hvn : bc = .conormal → (∫ x, v x ∂bulk Ω) = 0) :
    EqOn v u (closure Ω.interior) := by
  let w := v - u
  have hw := smoothNear_sub hv hu
  have hwf : EqOn (ellipticOp A w) 0 Ω.interior := by
    intro x hx
    simp only [w, elliptic_sub_at hs hv hu (subset_closure hx), hvf hx, huf hx, sub_self,
      Pi.zero_apply]
  obtain ⟨hE, _, _, hEeq⟩ := hgreen Ω Ω.interior Ω.normal hd hc A w w hs hw hw (Or.inl Ω.bounded)
  have hbulk : (∫ x, inner ℝ (ellipticOp A w x) (w x) ∂bulk Ω) = 0 := by
    rw [← integral_zero (μ := bulk Ω) (G := ℝ)]
    exact integral_congr_ae ((ae_restrict_mem hO.measurableSet).mono fun x hx => by simp [hwf hx])
  have hsurf : (∫ x, inner ℝ (conormal A (Ω.normal x) w x) (w x) ∂surface Ω) = 0 := by
    rw [← integral_zero (μ := surface Ω) (G := ℝ)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (isClosed_frontier.measurableSet :
      MeasurableSet (boundary Ω))] with x hx
    cases bc with
    | dirichlet =>
      have hzero : w x = 0 := by simp [w, hvb hx, hub hx]
      simp [hzero]
    | conormal =>
      have hcl := frontier_subset_closure hx
      simp [w, conormal_sub_at (smoothNear_point hv hcl) (smoothNear_point hu hcl),
        hvb x hx, hub x hx]
  have hz : gradientPair A (gradVec w) (gradVec w) =ᵐ[bulk Ω] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => (mul_nonneg he.1.le (sq_nonneg _)).trans
      (gradientPair_lower he (gradVec w) x)) hE).1 (by
        change _ = (∫ x, inner ℝ (ellipticOp A w x) (w x) ∂bulk Ω) +
          (∫ x, inner ℝ (conormal A (Ω.normal x) w x) (w x) ∂surface Ω) at hEeq
        rw [hEeq, hbulk, hsurf, add_zero])
  have hwgrad : gradVec w =ᵐ[bulk Ω] gradVec (0 : Field d m) := by
    filter_upwards [hz] with x hx
    have hl := gradientPair_lower he (gradVec w) x
    rw [hx, Pi.zero_apply] at hl
    have hsq := nonpos_of_mul_nonpos_right hl he.1
    have hzero : gradVec w x = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (gradVec w x)])
    simpa [gradVec_zero_off_support (φ := (0 : Field d m)) (x := x) (by simp)] using hzero
  obtain ⟨c, hcw⟩ := smooth_eq_add_const hO Ω.convex
    (smoothNear_of_global (u := (0 : Field d m)) contDiff_const) hw hwgrad
  have hwc : EqOn w (fun _ => c) (closure Ω.interior) := by simpa using hcw
  have hcz : c = 0 := by
    cases bc with
    | dirichlet =>
      obtain ⟨x, hx⟩ := hbdy
      simpa [w, hvb hx, hub hx] using (hwc (frontier_subset_closure hx)).symm
    | conormal =>
      have hint {a : Field d m} (ha : SmoothNear (closure Ω.interior) a) : Integrable a (bulk Ω) := by
        obtain ⟨U, _, hU, hs⟩ := ha
        exact ((hs.continuousOn.mono hU).integrableOn_compact
          Ω.bounded.isCompact_closure).mono_set subset_closure
      have hzero : (∫ x, w x ∂bulk Ω) = 0 := by
        change (∫ x, v x - u x ∂bulk Ω) = 0
        rw [integral_sub (hint hv) (hint hu), hvn rfl, hun rfl, sub_self]
      have hi := integral_congr_ae (μ := bulk Ω) ((ae_restrict_mem hO.measurableSet).mono
        fun x hx => hwc (subset_closure hx))
      rw [hzero, integral_const] at hi
      exact (smul_eq_zero.mp hi.symm).resolve_left (ne_of_gt (bulk_real_pos Ω hO))
  exact fun x hx => sub_eq_zero.mp (by simpa [w, hcz] using hwc hx)

private theorem smooth_bulk_integrable {Ω : Domain d} {u : Field d m}
    (hu : SmoothNear (closure Ω.interior) u) : Integrable u (bulk Ω) := by
  obtain ⟨U, _, hU, hu⟩ := hu
  exact ((hu.continuousOn.mono hU).integrableOn_compact
    Ω.bounded.isCompact_closure).mono_set subset_closure

private theorem normalize_mean {Ω : Domain d} (hO : IsOpen Ω.interior)
    {w : Field d m} (hw : Integrable w (bulk Ω)) :
    Integrable (fun x => w x - volumeMean Ω.interior w) (bulk Ω) ∧
      (∫ x, (w x - volumeMean Ω.interior w) ∂bulk Ω) = 0 := by
  have : IsFiniteMeasure (bulk Ω) := ⟨by
    rw [bulk, Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt Ω.bounded.isCompact_closure.measure_lt_top⟩
  refine ⟨hw.sub (integrable_const _), ?_⟩
  rw [integral_sub hw (integrable_const _), integral_const]
  have hV : (bulk Ω).real univ = (volume Ω.interior).toReal := by
    rw [bulk, measureReal_restrict_apply_univ, Measure.real]
  unfold volumeMean
  rw [← hV, smul_smul, mul_inv_cancel₀ (ne_of_gt (bulk_real_pos Ω hO)), one_smul]
  exact sub_self _

/-- Smooth solvability with the bounded-domain energy constant from the original
volume and boundary data. The conormal lift enters the regularity step. -/
public theorem BoundedSmoothSolve.of_inputs (hreconstruct : EnergyReconstruct.Stmt) (hpatch : WeakPatchSmooth.Stmt)
    (hload : LocalizedVolumeLoad.Stmt) (hP : ConvexMeanPoincare.Stmt) (hT : DomainTrace.Stmt) :
    BoundedSmoothSolve.Stmt := by
  intro d m Ω ell M hd hell hM
  let D := Ω.interior
  have hc : InDomainClass Ω D Ω.normal :=
    Or.inl ⟨1, le_rfl, 0, by simp [D, dilatedDomain], fun _ _ => by simp⟩
  obtain ⟨hO, _, _, hfront, _, _⟩ := DomainClassBasic.proof Ω D Ω.normal hd hc
  have hne : D ≠ univ := by
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    intro h
    exact NormedSpace.unbounded_univ ℝ (Point d) (h ▸ Ω.bounded)
  have hbd : (boundary Ω).Nonempty := hfront hne
  obtain ⟨p, hp⟩ := hfront hne
  obtain ⟨r, hr, hcap⟩ := Ω.bounded.subset_ball_lt 0 p
  have hdiam (x : Point d) (hx : x ∈ D) (y : Point d) (hy : y ∈ D) : dist x y ≤ 2 * r := by
    have hx' := Metric.mem_ball.mp (hcap hx)
    have hy' := Metric.mem_ball.mp (hcap hy)
    linarith [dist_triangle_right x y p]
  have hpc : p ∈ closure D := frontier_subset_closure hp
  have hcapZero (v : Field d m) : EqOn v 0 (D \ Metric.ball p r) :=
    fun x hx => (hx.2 (hcap hx.1)).elim
  obtain ⟨J, hJ, hJl⟩ := hload hd
  obtain ⟨B, hB, hBl⟩ := neumann_load_bound (m := m) hP hT Ω hd hO (2 * r) (by positivity) hdiam
  obtain ⟨_, _, htrace⟩ := hT Ω hd
  obtain ⟨_, _, hpoin⟩ := hP hd
  let Q := ((d : ℝ) * m) ^ 2 * M
  have hQ : 0 ≤ Q := by positivity
  let C := (J * r + Q + B) / ell + 1
  have hC : 0 < C := by positivity
  obtain ⟨C', hCC⟩ := exists_nat_gt C
  have hC' : 0 < C' := by exact_mod_cast hC.trans hCC
  refine ⟨C', hC', fun A bc f g hA hAs hAb hf hg hcomp => ?_⟩
  have hfLp := (htrace f hf).1
  have hfi := smooth_bulk_integrable hf
  have hfinish : SmoothEnergySolution.Stmt := SmoothEnergySolution.of_inputs hreconstruct hpatch
  have hzero : exponent 2 = 2 := by norm_num [exponent]
  cases bc with
  | dirichlet =>
    let G := -actOnGradient A (gradVec g)
    have hgS : SmoothNear (closure D) g := hg
    have hgLp := (htrace g hgS).2.2.1
    have hgg := (hpoin D (2 * r) hO Ω.nonempty Ω.convex (by positivity) hdiam g hgS).2.1
    have hGs : SmoothNear (closure D) G := by
      obtain ⟨U, hU, hDU, hs⟩ := act_smooth hAs hgS
      exact ⟨U, hU, hDU, hs.neg⟩
    have hbound : ∀ᵐ x ∂bulk Ω, ‖G x‖ ≤ Q * ‖gradVec g x‖ :=
      (ae_restrict_mem hO.measurableSet).mono fun x hx => by
        simpa [G, Q] using act_norm_bound hAb hM (gradVec g) hx
    have hGm := smoothNear_aesm (μ := volume) hO.measurableSet (smoothNear_mono hGs subset_closure)
    have hGLp := hgg.of_le_mul hGm hbound
    have hGN := normLp_le_of_ae hQ hGm hgg hbound
    obtain ⟨_, _, hℓ⟩ := hJl Ω D Ω.normal hc .dirichlet p r hpc (fun _ => hp) hr f G
      hf (hcapZero f) (by intro h; cases h) hGLp
    let K := J * r * normLp 2 (bulk Ω) f + normLp 2 (bulk Ω) G
    obtain ⟨W, hW, hWN, _⟩ := EnergySolve.proof D .dirichlet A ell M K hO hA
      (add_nonneg (mul_nonneg (mul_nonneg hJ.le hr.le) lpNorm_nonneg) lpNorm_nonneg)
      hAs hAb (volumeLoad D f G) hℓ
    obtain ⟨w, hw, _, hwW, hwf, hwb, _⟩ := hfinish Ω D Ω.normal hd hc .dirichlet p r ell A f G W
      hpc (fun _ => hp) hr hA hAs hf (hcapZero f) hGs (by intro h; cases h) hW
    let u := w + g
    have hu : SmoothNear (closure D) u := by
      obtain ⟨U, hU, hDU, hws⟩ := hw
      obtain ⟨V, hV, hDV, hgs⟩ := hgS
      exact ⟨U ∩ V, hU.inter hV, subset_inter hDU hDV,
        (hws.mono inter_subset_left).add (hgs.mono inter_subset_right)⟩
    have hrow (i : Fin d) : fluxRow G i = -flux A g i := rfl
    have hdivG : fluxDiv G = ellipticOp A g := by
      funext x
      simp [fluxDiv, hrow, derivCoord, fderiv_neg, Finset.sum_neg_distrib, ellipticOp]
    have huf : EqOn (ellipticOp A u) f D := by
      intro x hx
      have he := elliptic_sub_at hAs hu hgS (subset_closure hx)
      rw [show u - g = w by simp [u], hwf hx, hdivG] at he
      have hae := congrArg (fun q : Value m => q + ellipticOp A g x) he.symm
      simpa only [sub_add_cancel] using hae
    have hub : HasBoundaryCondition .dirichlet (boundary Ω) Ω.normal A u g := by
      intro x hx
      have hb : w x = 0 := hwb hx
      simp [u, hb]
    have huW : gradVec u =ᵐ[bulk Ω] W + gradVec g := by
      filter_upwards [hwW, ae_restrict_mem hO.measurableSet] with x hx hxd
      have hdx := subset_closure hxd
      ext ⟨i, α⟩
      change gradVec (w + g) x (i, α) = W x (i, α) + gradVec g x (i, α)
      rw [← hx]
      simp [gradVec, vec, derivCoord, fderiv_add (smoothNear_point hw hdx) (smoothNear_point hgS hdx)]
    have hWlp : MemLp W 2 (bulk Ω) := hW.1.choose
    refine ⟨u, hu, huf, hub, (by intro h; cases h), hfLp, hgLp, (fun _ => hgg), ?_, ?_⟩
    · refine ⟨by rw [hzero]; exact (hWlp.add hgg).ae_eq huW.symm, ?_⟩
      refine le_trans (b := C * (normLp 2 (bulk Ω) f + normLp 2 (bulk Ω) (gradVec g))) ?_
        (mul_le_mul_of_nonneg_right hCC.le (add_nonneg lpNorm_nonneg lpNorm_nonneg))
      rw [normLp_ae huW]
      have htri : normLp 2 (bulk Ω) (W + gradVec g) ≤
          normLp 2 (bulk Ω) W + normLp 2 (bulk Ω) (gradVec g) := by
        simpa only [normLp, hzero] using
          lpNorm_add_le hWlp (by norm_num : (1 : ℝ≥0∞) ≤ 2) (g := gradVec g)
      refine htri.trans (add_le_add hWN le_rfl |>.trans ?_)
      let F := normLp 2 (bulk Ω) f
      let H := normLp 2 (bulk Ω) (gradVec g)
      have hF : 0 ≤ F := lpNorm_nonneg
      have hH : 0 ≤ H := lpNorm_nonneg
      change K / ell + H ≤ C * (F + H)
      have hk : K ≤ (J * r + Q + B) * (F + H) := by
        change J * r * F + normLp 2 (bulk Ω) G ≤ _
        calc
          _ ≤ J * r * F + Q * H := add_le_add le_rfl hGN
          _ ≤ _ := by
            have h₁ := mul_nonneg (mul_nonneg hJ.le hr.le) hH
            have h₂ := mul_nonneg hQ hF
            have h₃ := mul_nonneg hB.le (add_nonneg hF hH)
            nlinarith only [h₁, h₂, h₃]
      calc
        _ ≤ ((J * r + Q + B) * (F + H)) / ell + (F + H) :=
          add_le_add (div_le_div_of_nonneg_right hk hell.le) (by linarith)
        _ = _ := by dsimp [C]; ring
    · intro v hv hvf hvb hvn
      exact bounded_unique DomainGreen.proof hd hO hc hbd hA hAs hu hv huf hvf hub hvb
        (by intro h; cases h) hvn
  | conormal =>
    obtain ⟨g', hg', hg'e, G, hG, hGb⟩ := boundary_flux_lift Ω hg
    have hga : g' =ᵐ[surface Ω] g :=
      (ae_restrict_mem (isClosed_frontier.measurableSet : MeasurableSet (boundary Ω))).mono
        fun _ hx => hg'e hx
    have hgLp := ((htrace g' (smoothNear_of_global hg')).2.2.1).ae_eq hga
    obtain ⟨hdi, hni, hdivEq⟩ := DomainDivergence.proof Ω D Ω.normal hd hc G (smoothNear_of_global hG)
      (Or.inl Ω.bounded)
    have hng : normalFlux Ω.normal G =ᵐ[surface Ω] g :=
      (ae_restrict_mem (isClosed_frontier.measurableSet : MeasurableSet (boundary Ω))).mono
        fun _ hx => hGb hx
    have hgi := hni.congr hng
    let f' : Field d m := f + fluxDiv G
    have hds : SmoothNear (closure D) (fluxDiv G) := fluxDiv_smooth (smoothNear_of_global hG)
    have hf' : SmoothNear (closure D) f' := by
      obtain ⟨U, hU, hDU, hfs⟩ := hf
      obtain ⟨V, hV, hDV, hGs⟩ := hds
      exact ⟨U ∩ V, hU.inter hV, subset_inter hDU hDV,
        (hfs.mono inter_subset_left).add (hGs.mono inter_subset_right)⟩
    have hf'mean : (∫ x in D, f' x) = 0 := by
      change (∫ x, f x + fluxDiv G x ∂bulk Ω) = 0
      change (∫ x, fluxDiv G x ∂bulk Ω) = ∫ x, normalFlux Ω.normal G x ∂surface Ω at hdivEq
      rw [integral_add hfi hdi, hdivEq, integral_congr_ae hng]
      exact hcomp rfl
    let K := B * (normLp 2 (bulk Ω) f + normLp 2 (surface Ω) g)
    obtain ⟨W, hW, hWN, _⟩ := EnergySolve.proof D .conormal A ell M K hO hA
      (mul_nonneg hB.le (add_nonneg lpNorm_nonneg lpNorm_nonneg)) hAs hAb (neumannLoad Ω f g)
      (hBl f g hfLp hgLp hfi hgi (hcomp rfl))
    have hWeq : EnergyEquation .conormal D A (volumeLoad D f' G) W := by
      refine ⟨hW.1, fun φ hφ => ⟨(hW.2 φ hφ).1, (hW.2 φ hφ).2.trans ?_⟩⟩
      have hφLp := (htrace φ (smoothNear_of_global hφ.1)).1
      have hφg := (hpoin D (2 * r) hO Ω.nonempty Ω.convex (by positivity) hdiam φ
        (smoothNear_of_global hφ.1)).2.1
      have hi₁ := (inner_load_bound (htrace (fluxDiv G) hds).1 hφLp).1
      have hGLp : MemLp G 2 (bulk Ω) := (htrace G (smoothNear_of_global hG)).1
      have hi₂ := (inner_load_bound hGLp hφg).1
      have hpg := flux_pair_green DomainDivergence.proof hd hc hG hφ.1 hi₁ hi₂
      have htop := integral_congr_ae (hng.mono fun x hx =>
        congrArg (fun q => inner ℝ q (φ x)) hx)
      unfold volumeLoad neumannLoad
      simp only [f', Pi.add_apply, inner_add_left]
      change _ = (∫ x, (inner ℝ (f x) (φ x) + inner ℝ (fluxDiv G x) (φ x)) ∂bulk Ω) +
        ∫ x, inner ℝ (G x) (gradVec φ x) ∂bulk Ω
      rw [integral_add (inner_load_bound hfLp hφLp).1 hi₁, add_assoc, hpg, htop]
    obtain ⟨w, hw, _, hwW, hwf, hwb, _⟩ := hfinish Ω D Ω.normal hd hc .conormal p r ell A f' G W
      hpc (by intro h; cases h) hr hA hAs hf' (hcapZero f') (smoothNear_of_global hG)
      (fun _ => hf'mean) hWeq
    let u : Field d m := fun x => w x - volumeMean D w
    have hu : SmoothNear (closure D) u := smoothNear_sub hw (smoothNear_of_global contDiff_const)
    have hfd (x : Point d) : fderiv ℝ u x = fderiv ℝ w x := fderiv_sub_const _
    have huw : gradVec u =ᵐ[bulk Ω] gradVec w :=
      ae_of_all _ fun x => gradVec_eq_of_fderiv_eq (hfd x)
    have huW : gradVec u =ᵐ[bulk Ω] W := huw.trans hwW
    have huf : EqOn (ellipticOp A u) f D := by
      intro x hx
      have he := elliptic_congr_open (A := A) hO (fun x _ => gradVec_eq_of_fderiv_eq (hfd x)) hx
      simpa [f'] using he.trans (hwf hx)
    have hub : HasBoundaryCondition .conormal (boundary Ω) Ω.normal A u g := by
      intro x hx
      simpa only [conormal, flux, derivCoord, hfd] using (hwb x hx).trans (hGb hx)
    have hun := normalize_mean hO (smooth_bulk_integrable hw)
    have hWlp : MemLp W 2 (bulk Ω) := hW.1.choose
    refine ⟨u, hu, huf, hub, (fun _ => hun), hfLp, hgLp, (by intro h; cases h), ?_, ?_⟩
    · refine ⟨by rw [hzero]; exact hWlp.ae_eq huW.symm, ?_⟩
      refine le_trans (b := C * (normLp 2 (bulk Ω) f + normLp 2 (surface Ω) g)) ?_
        (mul_le_mul_of_nonneg_right hCC.le (add_nonneg lpNorm_nonneg lpNorm_nonneg))
      rw [normLp_ae huW]
      exact hWN.trans (by
        rw [show K / ell = B / ell * (normLp 2 (bulk Ω) f + normLp 2 (surface Ω) g) by
          dsimp [K]; ring]
        apply mul_le_mul_of_nonneg_right _ (add_nonneg lpNorm_nonneg lpNorm_nonneg)
        have h := div_le_div_of_nonneg_right (show B ≤ J * r + Q + B by
          linarith [mul_nonneg hJ.le hr.le]) hell.le
        exact h.trans (le_add_of_nonneg_right zero_le_one))
    · intro v hv hvf hvb hvn
      exact bounded_unique DomainGreen.proof hd hO hc hbd hA hAs hu hv huf hvf hub hvb (fun _ => hun.2) hvn

end BoundaryLayers
