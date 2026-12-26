/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lip.Dual
public import BoundaryLayers.Statements.Found.WeakRegularity
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import BoundaryLayers.Proofs.Found.EnergyRepresentativesAndTesting.Main
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Off-source regularity for the natural weak equation of SLN L580–591.
The localization and gluing follow PROOF §3.3. -/

open MeasureTheory Set Filter TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem smoothNear_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S T : Set (Point d)} {u : Point d → E} (h : SmoothNear T u) (hs : S ⊆ T) :
    SmoothNear S u := by
  obtain ⟨U, ho, hU, hu⟩ := h
  exact ⟨U, ho, hs.trans hU, hu⟩

private theorem restrict_integral {D B : Set (Point d)} (hD : MeasurableSet D)
    (hB : MeasurableSet B) {g : Point d → ℝ} (hg : ∀ x ∈ D, x ∉ B → g x = 0) :
    (∫ x in D ∩ B, g x) = ∫ x in D, g x := by
  rw [inter_comm D B, ← Measure.restrict_restrict hB, ← integral_indicator hB]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hD] with x hx
  by_cases hb : x ∈ B
  · exact indicator_of_mem hb g
  · rw [indicator_of_notMem hb, hg x hx hb]

private theorem off_source_weak {D : Set (Point d)} {p : Point d} {r : ℝ}
    {A : Coeff d m} {F u : Field d m} {G W : FluxField d m} {f : Value m}
    (hD : IsOpen D) (hr : 0 < r)
    (hF : EqOn F (fun _ => f) (D ∩ Metric.ball p r))
    (hG : EqOn G 0 (D ∩ Metric.ball p r))
    (hi : ∀ φ : Field d m, EnergyTest .conormal D φ →
      Integrable (fun x => inner ℝ (F x) (φ x)) (volume.restrict D) ∧
      Integrable (fun x => inner ℝ (G x) (gradVec φ x)) (volume.restrict D))
    (hu : LocalEnergyRepresentative .conormal D u W)
    (hw : EnergyEquation .conormal D A (volumeLoad D F G) W) :
    PatchWeakEquation .conormal D p r A (fun _ => f) 0 u W := by
  refine ⟨(hu p r hr).1, (hu p r hr).2, fun φ hφ hsub => ?_⟩
  have hcap : MeasurableSet (D ∩ Metric.ball p r) := (hD.inter Metric.isOpen_ball).measurableSet
  have hμ := Measure.restrict_mono_set (volume : Measure (Point d))
    (inter_subset_left : D ∩ Metric.ball p r ⊆ D)
  have hpair := hw.2 φ hφ
  obtain ⟨hfi, hgi⟩ := hi φ hφ
  have hf : (fun x => inner ℝ (F x) (φ x)) =ᵐ[volume.restrict (D ∩ Metric.ball p r)]
      (fun x => inner ℝ f (φ x)) :=
    (ae_restrict_mem hcap).mono fun x hx => by simpa only using congrArg (fun q => inner ℝ q (φ x)) (hF hx)
  have hg : (fun x => inner ℝ (G x) (gradVec φ x)) =ᵐ[volume.restrict (D ∩ Metric.ball p r)]
      (fun x => inner ℝ ((0 : FluxField d m) x) (gradVec φ x)) :=
    (ae_restrict_mem hcap).mono fun x hx => by simpa only using congrArg (fun q => inner ℝ q (gradVec φ x)) (hG hx)
  refine ⟨hpair.1.mono_measure hμ, (hfi.mono_measure hμ).congr hf,
    (hgi.mono_measure hμ).congr hg, ?_⟩
  have hz (x : Point d) (hx : x ∉ Metric.ball p r) : x ∉ tsupport φ :=
    fun hs => hx (hsub hs)
  have hgrad (x : Point d) (hx : x ∉ Metric.ball p r) : gradVec φ x = 0 := by
    simp [gradVec, derivCoord, vec, fderiv_of_notMem_tsupport ℝ (hz x hx), Pi.zero_def]
  have hintegral {g : Point d → ℝ} (hz' : ∀ x ∉ Metric.ball p r, g x = 0) :=
    restrict_integral hD.measurableSet Metric.isOpen_ball.measurableSet
      (fun x _ hx => hz' x hx)
  rw [hintegral (fun x hx => by simp [gradientPair, hgrad x hx]), hpair.2]
  unfold volumeLoad
  rw [← hintegral (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (hz x hx)]; simp),
    ← hintegral (fun x hx => by rw [hgrad x hx]; simp),
    integral_congr_ae hf, integral_congr_ae hg]

/-- A countable subcover suffices to combine the local almost-everywhere agreements. -/
private theorem ae_of_open_cover {ι E : Type*} {S : Set (Point d)} {U : ι → Set (Point d)}
    {u v : Point d → E} (ho : ∀ i, IsOpen (U i)) (hcov : S ⊆ ⋃ i, U i)
    (he : ∀ i, u =ᵐ[volume.restrict (S ∩ U i)] v) : u =ᵐ[volume.restrict S] v := by
  obtain ⟨I, hI, hcov'⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover U ho hcov
  let : Countable I := hI.to_subtype
  have hs : S = ⋃ i : I, S ∩ U i := by
    refine Subset.antisymm ?_ (iUnion_subset fun _ => inter_subset_left)
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hcov' hx)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hx, hxi⟩
  have h := (ae_restrict_iUnion_iff (μ := (volume : Measure (Point d)))
    (fun i : I => S ∩ U i) (fun x => u x = v x)).2 (fun i => he i)
  rwa [← hs] at h

/-- Glue on the open ambient region where the data are smooth. -/
private theorem glue_off {ι : Type*} {D O : Set (Point d)} {a : Field d m}
    {U : ι → Set (Point d)} {v : ι → Field d m}
    (hD : IsOpen D) (hO : IsOpen O) (hopen : ∀ i, IsOpen (U i)) (hsub : ∀ i, U i ⊆ O)
    (hcover : closure D ∩ O ⊆ ⋃ i, U i) (hv : ∀ i, ContDiffOn ℝ ∞ (v i) (U i))
    (he : ∀ i, v i =ᵐ[volume.restrict (D ∩ U i)] a) :
    ∃ u : Field d m, ContDiffOn ℝ ∞ u O ∧
      (∀ i, EqOn u (v i) (closure D ∩ U i)) ∧ u =ᵐ[volume.restrict D] a := by
  classical
  have hagree (i j : ι) : EqOn (v i) (v j) (closure D ∩ (U i ∩ U j)) := by
    have ho := (hopen i).inter (hopen j)
    have hvi := (hv i).continuousOn.mono
      (show closure D ∩ (U i ∩ U j) ⊆ U i from inter_subset_right.trans inter_subset_left)
    have hvj := (hv j).continuousOn.mono
      (show closure D ∩ (U i ∩ U j) ⊆ U j from inter_subset_right.trans inter_subset_right)
    refine EqOn.of_subset_closure ?_ hvi hvj
      (inter_subset_inter_left _ subset_closure) ho.closure_inter
    apply Measure.eqOn_open_of_ae_eq (μ := volume) _ (hD.inter ho)
      (hvi.mono (inter_subset_inter_left _ subset_closure))
      (hvj.mono (inter_subset_inter_left _ subset_closure))
    have hi : v i =ᵐ[volume.restrict (D ∩ (U i ∩ U j))] a :=
      ae_restrict_of_ae_restrict_of_subset (inter_subset_inter_right D inter_subset_left) (he i)
    have hj : v j =ᵐ[volume.restrict (D ∩ (U i ∩ U j))] a :=
      ae_restrict_of_ae_restrict_of_subset (inter_subset_inter_right D inter_subset_right) (he j)
    exact hi.trans hj.symm
  let P : Opens (Point d) := ⟨O, hO⟩
  let : LocallyCompactSpace P := hO.locallyCompactSpace
  let S : Set P := Subtype.val ⁻¹' closure D
  let V (i : ι) : Set P := Subtype.val ⁻¹' U i
  have hV (i : ι) : IsOpen (V i) := (hopen i).preimage continuous_subtype_val
  have hc : S ⊆ ⋃ i, V i := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover ⟨hx, x.2⟩)
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, Point d))
    (isClosed_closure.preimage continuous_subtype_val : IsClosed S) V hV hc
  let g (x : P) : Value m := ∑ᶠ i, ρ i x • v i x
  have hg : ContMDiff (𝓘(ℝ, Point d)) (𝓘(ℝ, Value m)) ∞ g := by
    apply ρ.contMDiff_finsum_smul
    intro i x hx
    exact contMDiffAt_subtype_iff.mpr
      (((hv i).contDiffAt ((hopen i).mem_nhds (hρ i hx))).contMDiffAt)
  let u (x : Point d) : Value m := if hx : x ∈ O then g ⟨x, hx⟩ else a x
  have hu : ∀ x ∈ O, ContDiffAt ℝ ∞ u x := by
    intro x hx
    have hu' : (fun z : P => u z) = g := by
      funext z
      exact dite_eq_left z.2
    have hh : ContMDiffAt (𝓘(ℝ, Point d)) (𝓘(ℝ, Value m)) ∞ (fun z : P => u z) ⟨x, hx⟩ := by
      rw [hu']
      exact hg _
    exact (contMDiffAt_subtype_iff.mp hh).contDiffAt
  have huv (i : ι) : EqOn u (v i) (closure D ∩ U i) := by
    intro x hx
    let z : P := ⟨x, hsub i hx.2⟩
    have hz : z ∈ S := hx.1
    rw [show u x = g z from dite_eq_left (hsub i hx.2)]
    change (∑ᶠ j, ρ j z • v j z) = v i x
    apply mem_singleton_iff.mp
    refine ρ.finsum_smul_mem_convex (g := fun j (t : P) => v j t) (t := {v i x})
      hz ?_ (convex_singleton _)
    intro j hj
    exact mem_singleton_iff.mpr (hagree j i ⟨hx.1, hρ j (subset_tsupport _ hj), hx.2⟩)
  refine ⟨u, fun x hx => (hu x hx).contDiffWithinAt, huv, ?_⟩
  have hlocal : u =ᵐ[volume.restrict (D ∩ O)] a := by
    apply ae_of_open_cover hopen (inter_subset_inter_left O subset_closure |>.trans hcover)
    intro i
    have hset : (D ∩ O) ∩ U i = D ∩ U i :=
      by rw [inter_assoc, inter_eq_right.mpr (hsub i)]
    rw [hset]
    have huv' : u =ᵐ[volume.restrict (D ∩ U i)] v i :=
      (ae_restrict_mem (hD.inter (hopen i)).measurableSet).mono fun x hx =>
        huv i ⟨subset_closure hx.1, hx.2⟩
    exact huv'.trans (he i)
  have hout : u =ᵐ[volume.restrict (D ∩ Oᶜ)] a :=
    (ae_restrict_mem (hD.measurableSet.inter hO.measurableSet.compl)).mono
      fun x hx => dite_eq_right hx.2
  have hs : D ∩ O ∪ D ∩ Oᶜ = D := by rw [← inter_union_distrib_left, union_compl_self, inter_univ]
  rw [← hs]
  exact (ae_restrict_union_iff _ _ (fun x => u x = a x)).2 ⟨hlocal, hout⟩

private theorem local_congr {D : Set (Point d)} {u v : Field d m} {W : FluxField d m}
    (hu : LocalEnergyRepresentative .conormal D u W)
    (he : u =ᵐ[volume.restrict D] v) : LocalEnergyRepresentative .conormal D v W := by
  intro p r hr
  obtain ⟨⟨h₂u, h₂W, htest⟩, _⟩ := hu p r hr
  have hev := ae_restrict_of_ae_restrict_of_subset
    (inter_subset_left : D ∩ Metric.ball p r ⊆ D) he
  refine ⟨⟨h₂u.ae_eq hev, h₂W, fun i φ hφ => ?_⟩, fun hb => nomatch hb⟩
  obtain ⟨hL, hR, hid⟩ := htest i φ hφ
  have h : (fun x => inner ℝ (u x) (derivCoord i φ x)) =ᵐ[volume.restrict (D ∩ Metric.ball p r)]
      (fun x => inner ℝ (v x) (derivCoord i φ x)) :=
    hev.mono fun x hx => congrArg (fun q => inner ℝ q (derivCoord i φ x)) hx
  exact ⟨hL.congr h, hR, (integral_congr_ae h).symm.trans hid⟩

private theorem fderiv_eq_on_closure_patch {D O V : Set (Point d)} {u v : Field d m}
    (hD : IsOpen D) (hV : IsOpen V) (hO : IsOpen O) (hVO : V ⊆ O)
    (hu : ContDiffOn ℝ ∞ u O) (hv : ContDiffOn ℝ ∞ v V)
    (he : EqOn u v (closure D ∩ V)) :
    EqOn (fderiv ℝ u) (fderiv ℝ v) (closure D ∩ V) := by
  refine EqOn.of_subset_closure ?_
    ((hu.continuousOn_fderiv_of_isOpen hO (by simp)).mono (inter_subset_right.trans hVO))
    ((hv.continuousOn_fderiv_of_isOpen hV (by simp)).mono inter_subset_right)
    (inter_subset_inter_left _ subset_closure) hV.closure_inter
  intro x hx
  have h : u =ᶠ[𝓝 x] v :=
    Filter.Eventually.mono ((hD.inter hV).mem_nhds hx) fun y hy =>
      he ⟨subset_closure hy.1, hy.2⟩
  exact h.fderiv_eq

private theorem ellipticOp_eq_on {U : Set (Point d)} {u v : Field d m} {A : Coeff d m}
    (hU : IsOpen U) (he : EqOn (fderiv ℝ u) (fderiv ℝ v) U) :
    EqOn (ellipticOp A u) (ellipticOp A v) U := by
  intro x hx
  have hd (i : Fin d) : fderiv ℝ (flux A u i) x = fderiv ℝ (flux A v i) x := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hU.mem_nhds hx] with y hy
    simp only [flux, derivCoord, he hy]
  simp only [ellipticOp, derivCoord, hd]

/-- Smooth the natural energy representative on the exterior of the closed source ball. -/
public theorem LipOffRepresentative.of_inputs (hsmooth : WeakPatchSmooth.Stmt) :
    LipOffRepresentative.Stmt := by
  intro d m Ω D n p a ell A F G W f hd hclass _ha hA hAs hF hG hi hw
  have hD := (DomainClassBasic.proof Ω D n hd hclass).1
  obtain ⟨u₀, hu₀⟩ := EnergyReconstruct.proof Ω D n .conormal hd hclass (fun h => nomatch h) W hw.1
  let O : Set (Point d) := (Metric.closedBall p a)ᶜ
  have hO : IsOpen O := Metric.isClosed_closedBall.isOpen_compl
  let S : Set (Point d) := closure D ∩ O
  have hballs (i : S) : ∃ r > (0 : ℝ), Metric.ball (i : Point d) r ⊆ O :=
    Metric.isOpen_iff.mp hO _ i.2.2
  choose r hr hrO using hballs
  have hoff (i : S) : D ∩ Metric.ball (i : Point d) (r i) ⊆ D \ Metric.ball p a := by
    intro x hx
    exact ⟨hx.1, fun h => hrO i hx.2 (Metric.ball_subset_closedBall h)⟩
  have hloc (i : S) := hsmooth Ω D n .conormal i (r i) ell A (fun _ => f) u₀ 0 W
    hd hclass i.2.1 (hr i) hA (fun j k α β => smoothNear_subset (hAs j k α β) inter_subset_left)
    ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
    ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
    (off_source_weak hD (hr i)
      (hF.mono (hoff i)) (hG.mono (hoff i))
      hi hu₀ hw)
  choose v hvs hva hvW hvop hvbc using hloc
  choose U hU hUv hs using hvs
  let V (i : S) : Set (Point d) := U i ∩ Metric.ball (i : Point d) (r i / 2)
  have hV (i : S) : IsOpen (V i) := (hU i).inter Metric.isOpen_ball
  have hsmall (i : S) : V i ⊆ Metric.ball (i : Point d) (r i / 2) := inter_subset_right
  have hVO (i : S) : V i ⊆ O :=
    (hsmall i).trans ((Metric.ball_subset_ball (by linarith [hr i])).trans (hrO i))
  have hcover : S ⊆ ⋃ i, V i := by
    intro x hx
    let i : S := ⟨x, hx⟩
    have hb : x ∈ Metric.ball (i : Point d) (r i / 2) :=
      Metric.mem_ball_self (half_pos (hr i))
    exact mem_iUnion.mpr ⟨i, hUv i ⟨hx.1, hb⟩, hb⟩
  have hsV (i : S) : ContDiffOn ℝ ∞ (v i) (V i) := (hs i).mono inter_subset_left
  obtain ⟨u, hu, huv, hua⟩ := glue_off hD hO hV hVO hcover hsV
    (fun i => ae_restrict_of_ae_restrict_of_subset (inter_subset_inter_right _ (hsmall i)) (hva i))
  have hdu (i : S) := fderiv_eq_on_closure_patch hD (hV i) hO (hVO i) hu (hsV i) (huv i)
  have hEcover : D \ Metric.closedBall p a ⊆ ⋃ i, V i :=
    (inter_subset_inter_left O subset_closure).trans hcover
  have hgrad : gradVec u =ᵐ[volume.restrict (D \ Metric.closedBall p a)] W := by
    apply ae_of_open_cover hV hEcover
    intro i
    have hsub : (D \ Metric.closedBall p a) ∩ V i ⊆ D ∩ Metric.ball (i : Point d) (r i / 2) :=
      inter_subset_inter sdiff_subset (hsmall i)
    refine Filter.EventuallyEq.trans ?_ (ae_restrict_of_ae_restrict_of_subset hsub (hvW i))
    filter_upwards [ae_restrict_mem ((hD.inter hO).inter (hV i)).measurableSet] with x hx
    simp only [gradVec, derivCoord, hdu i ⟨subset_closure hx.1.1, hx.2⟩]
  refine ⟨u, ⟨local_congr hu₀ hua.symm, hw, ⟨O, hO, inter_subset_right, hu⟩, hgrad⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hEcover hx)
    have he := ellipticOp_eq_on (A := A) (hD.inter (hV i))
      ((hdu i).mono (inter_subset_inter_left _ subset_closure)) ⟨hx.1, hi⟩
    apply he.trans
    have hrow (j : Fin d) : fluxRow (0 : FluxField d m) j = 0 := rfl
    have hz : fluxDiv (0 : FluxField d m) x = 0 := by
      simp [fluxDiv, derivCoord, hrow]
    have hvp := hvop i ⟨hx.1, hsmall i hi⟩
    change ellipticOp A (v i) x = f - fluxDiv (0 : FluxField d m) x at hvp
    simpa only [hz, sub_zero] using hvp
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover ⟨frontier_subset_closure hx.1, hx.2⟩)
    have h := hdu i ⟨frontier_subset_closure hx.1, hi⟩
    have hz : normalFlux n (0 : FluxField d m) x = 0 := by
      have hrow (j : Fin d) : fluxRow (0 : FluxField d m) j x = 0 := rfl
      simp [normalFlux, hrow]
    have hvb := hvbc i x ⟨hx.1, hsmall i hi⟩
    change conormal A (n x) (v i) x = normalFlux n 0 x at hvb
    change conormal A (n x) u x = 0
    simpa only [conormal, flux, derivCoord, h, hz] using hvb

end BoundaryLayers
