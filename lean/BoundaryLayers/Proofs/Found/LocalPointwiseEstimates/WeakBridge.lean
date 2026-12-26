/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.Integration
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.Main
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.GraphFTC
import BoundaryLayers.Proofs.Found.SmoothAndCompactEnergyDensity.Main
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Local integration by parts with the true boundary. SLN L8610–8629
and L13641–13665. -/

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers.LocalPointwise

variable {d m : ℕ}

public theorem zero_of_outsideSupport {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {v : Point d → F} {x : Point d} (hx : x ∉ tsupport v) :
    v x = 0 ∧ fderiv ℝ v x = 0 := by
  have h := notMem_tsupport_iff_eventuallyEq.mp hx
  exact ⟨h.eq_of_nhds, by rw [h.fderiv_eq]; simp⟩

public theorem fluxRow_gradVec (i : Fin d) (u : Field d m) :
    fluxRow (gradVec u) i = derivCoord i u := by
  funext x
  ext α
  rfl

/-- Replace a field smooth near a compact set by a global smooth field
agreeing on an open neighborhood of that compact set. -/
public theorem globalize {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set (Point d)} {v : Point d → F} (hK : IsCompact K) (hv : SmoothNear K v) :
    ∃ w : Point d → F, ContDiff ℝ ∞ w ∧ ∀ x ∈ K, w =ᶠ[𝓝 x] v := by
  obtain ⟨U, hU, hKU, hvU⟩ := hv
  obtain ⟨V, hV, hKV, hVU⟩ := hK.exists_isOpen_closure_subset
    (subset_interior_iff_mem_nhdsSet.mp (hU.interior_eq ▸ hKU))
  obtain ⟨V', hV', hKV', hV'V⟩ := hK.exists_isOpen_closure_subset
    (subset_interior_iff_mem_nhdsSet.mp (hV.interior_eq ▸ hKV))
  obtain ⟨χ, hχ, _, hs, h1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hV isClosed_closure hV'V
  let w := fun x => χ x • v x
  have hts : tsupport χ ⊆ U := by rw [tsupport, hs]; exact hVU
  refine ⟨w, contDiff_iff_contDiffAt.mpr fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ U
    · exact hχ.contDiffAt.smul (hvU.contDiffAt (hU.mem_nhds hx))
    · have h := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hts h))
      exact (contDiff_const (c := (0 : F))).contDiffAt.congr_of_eventuallyEq
        (h.mono fun y hy => by simp [w, hy])
  · exact Filter.Eventually.mono (hV'.mem_nhds (hKV' hx)) fun y hy => by
      simp [w, (h1 y).1 (subset_closure hy)]

/-- Interior weak tests need only smoothness on the open test region. -/
public theorem classicalWeakGradient {S : Set (Point d)} (hS : IsOpen S)
    {u : Field d m} (hu : ContDiffOn ℝ ∞ u S)
    (hL : MemLp u 2 (volume.restrict S))
    (hW : MemLp (gradVec u) 2 (volume.restrict S)) :
    HasWeakGradientOn S u (gradVec u) := by
  refine ⟨hL, hW, fun i φ hφ => ?_⟩
  have hsub := hφ.2.2 rfl
  obtain ⟨v, hv, he⟩ := globalize hφ.2.1 ⟨S, hS, hsub, hu⟩
  let P := fun x => inner ℝ (v x) (φ x)
  have hP : ContDiff ℝ 1 P := (hv.inner ℝ hφ.1).of_le (by simp)
  have hPc : HasCompactSupport P := by
    refine hφ.2.1.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ (isClosed_tsupport _))
    intro x hx
    by_contra h
    exact hx (by simp [P, (zero_of_outsideSupport h).1])
  have hder (x : Point d) : fderiv ℝ P x (basis i) =
      inner ℝ (u x) (derivCoord i φ x) + inner ℝ (derivCoord i u x) (φ x) := by
    rw [fderiv_inner_apply ℝ (hv.differentiable (by simp) x)
      (hφ.1.differentiable (by simp) x)]
    by_cases hx : x ∈ tsupport φ
    · rw [(he x hx).eq_of_nhds, (he x hx).fderiv_eq]
      simp [derivCoord]
    · obtain ⟨hz, hd⟩ := zero_of_outsideSupport hx
      simp [derivCoord, hz, hd]
  have hca : Continuous (fun x => inner ℝ (v x) (derivCoord i φ x)) :=
    hv.continuous.inner ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hcb : Continuous (fun x => inner ℝ (derivCoord i v x) (φ x)) :=
    ((hv.continuous_fderiv (by simp)).clm_apply continuous_const).inner hφ.1.continuous
  have hIa : Integrable (fun x => inner ℝ (u x) (derivCoord i φ x)) := by
    have heq : (fun x => inner ℝ (u x) (derivCoord i φ x)) =
        fun x => inner ℝ (v x) (derivCoord i φ x) := by
      funext x
      by_cases hx : x ∈ tsupport φ
      · rw [(he x hx).eq_of_nhds]
      · simp [derivCoord, (zero_of_outsideSupport hx).2]
    rw [heq]
    apply hca.integrable_of_hasCompactSupport
    exact hφ.2.1.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
      (fun x hx => by by_contra h; exact hx (by simp [derivCoord, (zero_of_outsideSupport h).2]))
      (isClosed_tsupport _))
  have hIb : Integrable (fun x => inner ℝ (derivCoord i u x) (φ x)) := by
    have heq : (fun x => inner ℝ (derivCoord i u x) (φ x)) =
        fun x => inner ℝ (derivCoord i v x) (φ x) := by
      funext x
      by_cases hx : x ∈ tsupport φ
      · simp only [derivCoord, (he x hx).fderiv_eq]
      · simp [(zero_of_outsideSupport hx).1]
    rw [heq]
    apply hcb.integrable_of_hasCompactSupport
    exact hφ.2.1.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
      (fun x hx => by by_contra h; exact hx (by simp [(zero_of_outsideSupport h).1]))
      (isClosed_tsupport _))
  have hzero := integral_coordinate_derivative hP hPc i
  simp_rw [hder] at hzero
  rw [integral_add hIa hIb] at hzero
  have ha := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume) MeasurableSet.univ
    (subset_univ S) (f := fun x => inner ℝ (u x) (derivCoord i φ x))
    (fun x hx => by simp [derivCoord, (zero_of_outsideSupport (fun h => hx.2 (hsub h))).2])
  have hb := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume) MeasurableSet.univ
    (subset_univ S) (f := fun x => inner ℝ (derivCoord i u x) (φ x))
    (fun x hx => by simp [(zero_of_outsideSupport (fun h => hx.2 (hsub h))).1])
  rw [fluxRow_gradVec]
  refine ⟨hIa.integrableOn, hIb.integrableOn, ?_⟩
  rw [← ha, ← hb, Measure.restrict_univ]
  linarith

public theorem contDiffOn_fluxRow {U : Set (Point d)} {G : FluxField d m}
    (hG : ContDiffOn ℝ ∞ G U) (i : Fin d) :
    ContDiffOn ℝ ∞ (fluxRow G i) U :=
  contDiffOn_euclidean.mpr fun α => contDiffOn_euclidean.mp hG (i, α)

public theorem contDiffOn_gradVec {U : Set (Point d)} (hU : IsOpen U)
    {u : Field d m} (hu : ContDiffOn ℝ ∞ u U) : ContDiffOn ℝ ∞ (gradVec u) U :=
  contDiffOn_euclidean.mpr fun i => contDiffOn_euclidean.mp
    ((hu.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const :
      ContDiffOn ℝ ∞ (derivCoord i.1 u) U) i.2

private theorem inner_flux_rows (G : FluxField d m) (φ : Field d m) (x : Point d) :
    inner ℝ (G x) (gradVec φ x) = ∑ i, inner ℝ (fluxRow G i x) (derivCoord i φ x) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Fintype.sum_prod_type]
  rfl

private theorem divergence_test {Ω : Domain d} {D : Set (Point d)} {n : Point d → Point d}
    (hd : 2 ≤ d) (hD : InDomainClass Ω D n) {F : FluxField d m} {φ : Field d m}
    (hF : ContDiff ℝ ∞ F) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hzero : EqOn (fun x => inner ℝ (normalFlux n F x) (φ x)) 0 (frontier D)) :
    (∫ x in D, inner ℝ (F x) (gradVec φ x)) = -(∫ x in D, inner ℝ (fluxDiv F x) (φ x)) := by
  let P : FluxField d 1 := fun x => vec fun i => inner ℝ (fluxRow F i.1 x) (φ x)
  let L : Value 1 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0
  have hFr (i : Fin d) : ContDiff ℝ ∞ (fluxRow F i) :=
    contDiffOn_univ.mp (contDiffOn_fluxRow hF.contDiffOn i)
  have hP : ContDiff ℝ ∞ P := contDiffOn_univ.mp <| contDiffOn_euclidean.mpr fun i =>
    ((hFr i.1).inner ℝ hφ).contDiffOn
  have hPc : HasCompactSupport P := by
    refine hφc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ (isClosed_tsupport _))
    intro x hx
    by_contra hn
    have hz := (zero_of_outsideSupport hn).1
    exact hx (by ext i; simp [P, vec, hz])
  have hDf (x : Point d) :
      L (fluxDiv P x) = inner ℝ (F x) (gradVec φ x) + inner ℝ (fluxDiv F x) (φ x) := by
    rw [inner_flux_rows]
    simp only [fluxDiv, map_sum, sum_inner]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : L ∘ fluxRow P i = fun y => inner ℝ (fluxRow F i y) (φ y) := rfl
    have hp := ((contDiffOn_univ.mp (contDiffOn_fluxRow hP.contDiffOn i)).differentiable
      (by simp) x).hasFDerivAt
    rw [derivCoord, ← ContinuousLinearMap.comp_apply, ← (L.hasFDerivAt.comp x hp).fderiv, he,
      fderiv_inner_apply ℝ ((hFr i).differentiable (by simp) x) (hφ.differentiable (by simp) x)]
    rfl
  have hNf (x : Point d) : L (normalFlux n P x) = inner ℝ (normalFlux n F x) (φ x) := by
    simp only [normalFlux, map_sum, map_smul, sum_inner, real_inner_smul_left, smul_eq_mul]
    rfl
  obtain ⟨hi, hj, he⟩ := DomainDivergence.proof Ω D n hd hD P
    ⟨univ, isOpen_univ, subset_univ _, hP.contDiffOn⟩ (.inr hPc)
  have he' := congrArg L he
  rw [← L.integral_comp_comm hi, ← L.integral_comp_comm hj] at he'
  simp_rw [hDf, hNf] at he'
  have hn : (∫ x, inner ℝ (normalFlux n F x) (φ x) ∂domainSurface D) = 0 :=
    integral_eq_zero_of_ae ((ae_restrict_mem isClosed_frontier.measurableSet).mono hzero)
  rw [hn] at he'
  have hwi : Integrable (fun x => inner ℝ (F x) (gradVec φ x)) volume := by
    apply (hF.continuous.inner ((contDiffOn_univ.mp
      (contDiffOn_gradVec isOpen_univ hφ.contDiffOn)).continuous)).integrable_of_hasCompactSupport
    refine hφc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ (isClosed_tsupport _))
    intro x hx
    by_contra hs
    have hdφ := (zero_of_outsideSupport hs).2
    have hz : gradVec φ x = 0 := by ext i; simp [gradVec, derivCoord, hdφ, vec]
    exact hx (by simp [hz])
  have hfi : Integrable (fun x => inner ℝ (fluxDiv F x) (φ x)) volume := by
    apply (Continuous.inner (continuous_finsetSum _ fun i _ =>
      ((hFr i).continuous_fderiv (by simp)).clm_apply continuous_const) hφ.continuous)
      |>.integrable_of_hasCompactSupport
    exact hφc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
      (fun x hx => by by_contra hs; exact hx (by simp [(zero_of_outsideSupport hs).1]))
      (isClosed_tsupport _))
  rw [integral_add hwi.integrableOn hfi.integrableOn] at he'
  linarith

private theorem weak_congr {S : Set (Point d)} (hS : MeasurableSet S)
    {u v : Field d m} {U V : FluxField d m}
    (hu : EqOn u v S) (hU : EqOn U V S) (h : HasWeakGradientOn S u U) :
    HasWeakGradientOn S v V := by
  have hau := (ae_restrict_mem (μ := volume) hS).mono hu
  have haU := (ae_restrict_mem (μ := volume) hS).mono hU
  refine ⟨h.1.ae_eq hau, h.2.1.ae_eq haU, fun i φ hφ => ?_⟩
  obtain ⟨hi, hj, he⟩ := h.2.2 i φ hφ
  have ha := hau.mono fun x hx => congrArg (fun w => inner ℝ w (derivCoord i φ x)) hx
  have hb : (fun x => inner ℝ (fluxRow U i x) (φ x)) =ᵐ[volume.restrict S]
      (fun x => inner ℝ (fluxRow V i x) (φ x)) := haU.mono fun x hx => by
    exact congrArg (fun w => inner ℝ (vec fun α => w (i, α)) (φ x)) hx
  exact ⟨hi.congr ha, hj.congr hb, (integral_congr_ae ha).symm.trans
    (he.trans (congrArg Neg.neg (integral_congr_ae hb)))⟩

private theorem integrable_on_cap {S K : Set (Point d)} (hK : IsCompact K)
    (hSK : S ⊆ K) {u : Point d → ℝ} (hu : ContinuousOn u K) :
    Integrable u (volume.restrict S) :=
  Integrable.mono_measure (hu.integrableOn_compact hK) (Measure.restrict_mono hSK le_rfl)

/-- A classical local solution with a matched boundary flux gives the
weak problem on the input ball, including the Dirichlet zero extension. -/
public theorem classicalPatch {Ω : Domain d} {D : Set (Point d)} {n : Point d → Point d}
    (hd : 2 ≤ d) (hD : InDomainClass Ω D n) (ho : IsOpen D)
    {bc : BoundaryCondition} {p : Point d} {R : ℝ} (hR : 0 < R)
    {A : Coeff d m} {v f : Field d m} {G : FluxField d m}
    (hv : SmoothNear (closure D ∩ Metric.closedBall p R) v)
    (hf : SmoothNear (closure D ∩ Metric.closedBall p R) f)
    (hG : SmoothNear (closure D ∩ Metric.closedBall p R) G)
    (hF : SmoothNear (closure D ∩ Metric.closedBall p R)
      (actOnGradient A (gradVec v) - G))
    (he : EqOn (fun x => -fluxDiv (actOnGradient A (gradVec v) - G) x) f
      (D ∩ Metric.ball p R))
    (htr : bc = .dirichlet → EqOn v 0 (frontier D ∩ Metric.ball p R))
    (hn : bc = .conormal → EqOn (normalFlux n (actOnGradient A (gradVec v) - G)) 0
      (frontier D ∩ Metric.ball p R)) :
    PatchWeakEquation bc D p R A f G v (gradVec v) := by
  let K := closure D ∩ Metric.closedBall p R
  let S := D ∩ Metric.ball p R
  let F := actOnGradient A (gradVec v) - G
  have hS : MeasurableSet S := ho.measurableSet.inter Metric.isOpen_ball.measurableSet
  have hK : IsCompact K := (isCompact_closedBall p R).inter_left isClosed_closure
  have hSK : S ⊆ K := inter_subset_inter subset_closure Metric.ball_subset_closedBall
  obtain ⟨v', hv', he'⟩ := globalize hK hv
  have hv'e : EqOn v' v S := fun x hx => (he' x (hSK hx)).eq_of_nhds
  have hg'e : EqOn (gradVec v') (gradVec v) S := by
    intro x hx
    unfold gradVec derivCoord
    rw [(he' x (hSK hx)).fderiv_eq]
  have hwg := SmoothLocalEnergy.proof Ω D n hd hD .conormal v'
    ⟨univ, isOpen_univ, subset_univ _, hv'.contDiffOn⟩ (by simp) p R hR
  refine ⟨weak_congr hS hv'e hg'e hwg.1, ?_, ?_⟩
  · intro hbc
    -- For the zero extension we use a cutoff that also vanishes past the patch.
    -- First verify the distributional identity with tests supported in the ball.
    refine ⟨?_, ?_, ?_⟩
    · rw [memLp_indicator_iff_restrict ho.measurableSet, Measure.restrict_restrict ho.measurableSet]
      exact (weak_congr hS hv'e hg'e hwg.1).1
    · rw [memLp_indicator_iff_restrict ho.measurableSet, Measure.restrict_restrict ho.measurableSet]
      exact (weak_congr hS hv'e hg'e hwg.1).2.1
    · intro i φ hφ
      let T := tsupport φ
      have hT := hφ.2.1
      have hTB := hφ.2.2 rfl
      let K' := closure D ∩ T
      have hK' : IsCompact K' := hT.inter_left isClosed_closure
      have hK'K : K' ⊆ K := inter_subset_inter_right _ (hTB.trans Metric.ball_subset_closedBall)
      obtain ⟨U, hU, hKU, hvU⟩ := hv
      have hV : IsOpen (U ∩ Metric.ball p R) := hU.inter Metric.isOpen_ball
      have hkV : K' ⊆ U ∩ Metric.ball p R := fun x hx => ⟨hKU (hK'K hx), hTB hx.2⟩
      obtain ⟨O, hO, hKO, hOV⟩ := hK'.exists_isOpen_closure_subset
        (subset_interior_iff_mem_nhdsSet.mp (hV.interior_eq ▸ hkV))
      obtain ⟨O', hO', hKO', hO'O⟩ := hK'.exists_isOpen_closure_subset
        (subset_interior_iff_mem_nhdsSet.mp (hO.interior_eq ▸ hKO))
      obtain ⟨χ, hχ, _, hχs, hχe⟩ :=
        exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hO isClosed_closure hO'O
      let V := fun x => χ x • v x
      have hχt : tsupport χ ⊆ U ∩ Metric.ball p R := by
        rw [tsupport, hχs]
        exact hOV
      have hVs : ContDiff ℝ ∞ V := contDiff_iff_contDiffAt.mpr fun x => by
        by_cases hx : x ∈ U
        · exact hχ.contDiffAt.smul (hvU.contDiffAt (hU.mem_nhds hx))
        · exact (contDiff_const (c := (0 : Value m))).contDiffAt.congr_of_eventuallyEq
            ((notMem_tsupport_iff_eventuallyEq.mp (fun ht => hx (hχt ht).1)).mono
              fun y hy => by simp [V, hy])
      have hVtr : EqOn V 0 (frontier D) := by
        intro x hx
        by_cases ht : x ∈ tsupport χ
        · simp [V, htr hbc ⟨hx, (hχt ht).2⟩]
        · simp [V, (zero_of_outsideSupport ht).1]
      have hVeq (x : Point d) (hx : x ∈ K') : V =ᶠ[𝓝 x] v :=
        Filter.Eventually.mono (hO'.mem_nhds (hKO' hx)) fun y hy => by
          simp [V, (hχe y).1 (subset_closure hy)]
      have hfull := (SmoothLocalEnergy.proof Ω D n hd hD .dirichlet V
        ⟨univ, isOpen_univ, subset_univ _, hVs.contDiffOn⟩ (fun _ => hVtr) p R hR).2 rfl
      obtain ⟨hi, hj, hEq⟩ := hfull.2.2 i φ hφ
      have ha (x : Point d) : inner ℝ (D.indicator V x) (derivCoord i φ x) =
          inner ℝ (D.indicator v x) (derivCoord i φ x) := by
        by_cases hx : x ∈ D
        · simp only [indicator_of_mem hx]
          by_cases ht : x ∈ T
          · rw [(hVeq x ⟨subset_closure hx, ht⟩).eq_of_nhds]
          · simp [derivCoord, (zero_of_outsideSupport ht).2]
        · simp [indicator_of_notMem hx]
      have hb (x : Point d) : inner ℝ (fluxRow (D.indicator (gradVec V)) i x) (φ x) =
          inner ℝ (fluxRow (D.indicator (gradVec v)) i x) (φ x) := by
        by_cases hx : x ∈ D
        · by_cases ht : x ∈ T
          · simp only [fluxRow, indicator_of_mem hx, gradVec, derivCoord,
              (hVeq x ⟨subset_closure hx, ht⟩).fderiv_eq]
          · simp [(zero_of_outsideSupport ht).1]
        · simp only [fluxRow, indicator_of_notMem hx]
      have ha' := Eventually.of_forall ha (f := ae (volume.restrict (Metric.ball p R)))
      have hb' := Eventually.of_forall hb (f := ae (volume.restrict (Metric.ball p R)))
      exact ⟨hi.congr ha', hj.congr hb', (integral_congr_ae ha').symm.trans
        (hEq.trans (congrArg Neg.neg (integral_congr_ae hb')))⟩
  · intro φ hφ hφB
    obtain ⟨F', hF', hF'e⟩ := globalize hK hF
    have hzero (x : Point d) (hx : x ∉ tsupport φ) : φ x = 0 ∧ gradVec φ x = 0 := by
      refine ⟨(zero_of_outsideSupport hx).1, ?_⟩
      ext i
      simp [gradVec, vec, derivCoord, (zero_of_outsideSupport hx).2]
    have hN : EqOn (fun x => inner ℝ (normalFlux n F' x) (φ x)) 0 (frontier D) := by
      intro x hx
      change inner ℝ (normalFlux n F' x) (φ x) = 0
      by_cases ht : x ∈ tsupport φ
      · have hxb := hφB ht
        cases bc with
        | dirichlet => exact False.elim ((ho.frontier_eq ▸ hx).2 (hφ.2.2 rfl ht))
        | conormal =>
            have hxK : x ∈ K := ⟨frontier_subset_closure hx, Metric.ball_subset_closedBall hxb⟩
            have he' : normalFlux n F' x = normalFlux n F x := by
              simp only [normalFlux, fluxRow, (hF'e x hxK).eq_of_nhds, F]
            have hz : normalFlux n F x = 0 := hn rfl ⟨hx, hxb⟩
            rw [he', hz, inner_zero_left]
      · simp [(hzero x ht).1]
    have hdiv := divergence_test hd hD hF' hφ.1 hφ.2.1 hN
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero ho.measurableSet
        (show S ⊆ D from inter_subset_left) (f := fun x => inner ℝ (F' x) (gradVec φ x))
        (fun x hx => by simp [(hzero x (fun ht => hx.2 ⟨hx.1, hφB ht⟩)).2]),
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero ho.measurableSet
        (show S ⊆ D from inter_subset_left) (f := fun x => inner ℝ (fluxDiv F' x) (φ x))
        (fun x hx => by simp [(hzero x (fun ht => hx.2 ⟨hx.1, hφB ht⟩)).1])] at hdiv
    have hAE := ae_restrict_mem (μ := volume) hS
    have hFD (x : Point d) (hx : x ∈ S) : fluxDiv F' x = fluxDiv F x := by
      unfold fluxDiv derivCoord
      refine Finset.sum_congr rfl fun i _ => ?_
      have hrow : fluxRow F' i =ᶠ[𝓝 x] fluxRow F i :=
        (hF'e x (hSK hx)).mono fun y hy => by unfold fluxRow; rw [hy]
      rw [hrow.fderiv_eq]
    have hQ (x : Point d) (hx : x ∈ S) :
        inner ℝ (F' x) (gradVec φ x) =
          gradientPair A (gradVec v) (gradVec φ) x - inner ℝ (G x) (gradVec φ x) := by
      rw [(hF'e x (hSK hx)).eq_of_nhds]
      exact inner_sub_left ..
    have hFcont : ContinuousOn F K := by
      obtain ⟨U, _, hKU, hFU⟩ := hF
      exact hFU.continuousOn.mono hKU
    have hfc : ContinuousOn f K := by
      obtain ⟨U, _, hKU, hfU⟩ := hf
      exact hfU.continuousOn.mono hKU
    have hGc : ContinuousOn G K := by
      obtain ⟨U, _, hKU, hGU⟩ := hG
      exact hGU.continuousOn.mono hKU
    have hgrad := (contDiffOn_univ.mp (contDiffOn_gradVec isOpen_univ hφ.1.contDiffOn)).continuous
    have hiF := integrable_on_cap hK hSK (hFcont.inner hgrad.continuousOn)
    have hiG := integrable_on_cap hK hSK (hGc.inner hgrad.continuousOn)
    have hif := integrable_on_cap hK hSK (hfc.inner hφ.1.continuous.continuousOn)
    have hiA : Integrable (gradientPair A (gradVec v) (gradVec φ)) (volume.restrict S) :=
      (hiF.add hiG).congr (Eventually.of_forall fun x => by
        change inner ℝ (F x) (gradVec φ x) + inner ℝ (G x) (gradVec φ x) = _
        simp [F, gradientPair, inner_sub_left])
    rw [integral_congr_ae (hAE.mono hQ), integral_sub hiA hiG] at hdiv
    have hfdiv : ∀ᵐ x ∂volume.restrict S,
        inner ℝ (fluxDiv F' x) (φ x) = -inner ℝ (f x) (φ x) :=
      hAE.mono fun x hx => by rw [hFD x hx, ← he hx, inner_neg_left, neg_neg]
    rw [integral_congr_ae hfdiv, integral_neg, neg_neg] at hdiv
    refine ⟨hiA, hif, hiG, ?_⟩
    unfold volumeLoad
    linarith

end BoundaryLayers.LocalPointwise
