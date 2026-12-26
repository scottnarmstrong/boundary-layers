/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Lift.NeumannPhysicalGradient.Adjoint
public import BoundaryLayers.Proofs.Lift.NeumannPhysicalGradient.Boundary
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.Main
import BoundaryLayers.Proofs.Found.UnitBallWitnessAndSupportingCaps.Main

/-! Compact flux pairing for SZ17 L1330–1368 and PROOF §7.2. -/

open Set Filter MeasureTheory
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers.NeumannGradient

variable {d m : ℕ}

private theorem integrableOnCarrier {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {D K : Set (Point d)} {f : Point d → F}
    {μ : Measure (Point d)} [IsFiniteMeasureOnCompacts μ]
    (hK : IsCompact K) (hc : ContinuousOn f (closure D))
    (hz : ∀ x ∈ closure D, x ∉ K → f x = 0) : IntegrableOn f D μ := by
  have hDK : IsCompact (closure D ∩ K) := hK.inter_left isClosed_closure
  have hi := (hc.mono inter_subset_left).integrableOn_compact (μ := μ) hDK
  have ha : ∀ᵐ x ∂μ.restrict D, x ∈ closure D :=
    ae_restrict_of_ae_restrict_of_subset subset_closure
      (ae_restrict_mem isClosed_closure.measurableSet)
  apply IntegrableOn.integrable_of_ae_notMem_eq_zero
    (s := closure D ∩ K) (μ := μ.restrict D)
  · exact hi.mono_measure Measure.restrict_le_self
  · filter_upwards [ha] with x hcl hnot
    exact hz x hcl fun hk => hnot ⟨hcl, hk⟩

public theorem fluxDivSupport (G : FluxField d m) :
    tsupport (fluxDiv G) ⊆ tsupport G := by
  apply closure_minimal _ (isClosed_tsupport G)
  intro x hx
  by_contra hnot
  have hz : ∀ᶠ y in 𝓝 x, G y = 0 :=
    Filter.Eventually.mono ((isClosed_tsupport G).isOpen_compl.mem_nhds hnot)
      fun y hy => image_eq_zero_of_notMem_tsupport hy
  have hrow (i : Fin d) : fluxRow G i =ᶠ[𝓝 x] 0 := by
    filter_upwards [hz] with y hy
    ext α
    simp [fluxRow, hy, vec]
  have hd (i : Fin d) : fderiv ℝ (fluxRow G i) x = 0 :=
    ((hrow i).fderiv_eq).trans (by simp)
  exact hx (by simp [fluxDiv, derivCoord, hd])

public theorem fluxTest (hd : 2 ≤ d) (n : Point d) (a : ℝ) (hn' : ‖n‖ = 1)
    {D : Set (Point d)} (hD : D = halfSpace n a) {u : Field d m} {G : FluxField d m}
    (hu : SmoothNear (closure D) u) (hG : ContDiff ℝ ∞ G)
    (hGc : HasCompactSupport G) (hGΩ : tsupport G ⊆ D) :
    (∫ x, inner ℝ (G x) (gradVec u x) ∂(volume.restrict D)) =
      ∫ x, inner ℝ (u x) (-(fluxDiv G x)) ∂(volume.restrict D) := by
  obtain ⟨Ω, _⟩ := UnitBallDomain.proof d hd
  have hopen : IsOpen D := by rw [hD]; exact isOpen_lt (continuous_id.inner continuous_const) continuous_const
  have hc : InDomainClass Ω D (fun _ => n) :=
    Or.inr (Or.inl ⟨n, hn', a, hD, fun _ _ => rfl⟩)
  let P : FluxField d 1 := fun x => vec fun i => inner ℝ (fluxRow G i.1 x) (u x)
  let π : Value 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hrow (i : Fin d) : ContDiff ℝ ∞ (fluxRow G i) :=
    contDiff_euclidean.2 fun α => contDiff_euclidean.1 hG (i, α)
  obtain ⟨U, hU, hΩ, huU⟩ := hu
  have hP : SmoothNear (closure D) P := by
    refine ⟨U, hU, hΩ, contDiffOn_euclidean.2 ?_⟩
    rintro ⟨i, a⟩
    exact (hrow i).contDiffOn.inner ℝ huU
  let f := fun x => inner ℝ (fluxDiv G x) (u x)
  let g := fun x => inner ℝ (G x) (gradVec u x)
  have hdP (x : Point d) (hx : x ∈ D) : π (fluxDiv P x) = f x + g x := by
    have hder (i : Fin d) : π (derivCoord i (fluxRow P i) x) =
        inner ℝ (derivCoord i (fluxRow G i) x) (u x) +
          inner ℝ (fluxRow G i x) (derivCoord i u x) := by
      have hgi := (hrow i).differentiable (by simp) x
      have hui := (huU.contDiffAt (hU.mem_nhds (hΩ (subset_closure hx)))).differentiableAt
        (by simp)
      have hident : (π ∘ fluxRow P i) = fun y => inner ℝ (fluxRow G i y) (u y) := rfl
      have hp : DifferentiableAt ℝ (fluxRow P i) x :=
        ((contDiffOn_euclidean.2 fun _ =>
          (hrow i).contDiffOn.inner ℝ huU : ContDiffOn ℝ ∞ (fluxRow P i) U).contDiffAt
            (hU.mem_nhds (hΩ (subset_closure hx)))).differentiableAt (by simp)
      have hh := (π.hasFDerivAt.comp x hp.hasFDerivAt).fderiv
      rw [hident] at hh
      rw [derivCoord, ← ContinuousLinearMap.comp_apply, ← hh]
      simpa only [derivCoord, add_comm] using fderiv_inner_apply ℝ hgi hui (basis i)
    have hsum : (∑ i, inner ℝ (fluxRow G i x) (derivCoord i u x)) =
        inner ℝ (G x) (gradVec u x) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type]
      rfl
    simp only [f, g, fluxDiv, map_sum, hder, Finset.sum_add_distrib, sum_inner, hsum]
  have hz (x : Point d) (hx : x ∉ tsupport G) : G x = 0 :=
    image_eq_zero_of_notMem_tsupport hx
  have hdivc : HasCompactSupport (fluxDiv G) :=
    hGc.of_isClosed_subset (isClosed_tsupport _) (fluxDivSupport G)
  have hPc : HasCompactSupport P := hGc.mono fun x hx => by
    contrapose! hx
    simp only [Function.mem_support, not_not] at hx ⊢
    ext i
    change inner ℝ (fluxRow G i.1 x) (u x) = 0
    have hi : fluxRow G i.1 x = 0 := by ext α; change G x (i.1, α) = 0; simp [hx]
    rw [hi, inner_zero_left]
  have hfi : Integrable f (volume.restrict D) := by
    apply integrableOnCarrier hdivc.isCompact
    · have hs : ContDiff ℝ ∞ (fluxDiv G) :=
        ContDiff.sum fun i _ => ((hrow i).fderiv_right (by simp)).clm_apply contDiff_const
      exact hs.continuous.continuousOn.inner (𝕜 := ℝ) (huU.continuousOn.mono hΩ)
    · intro x _ hx; exact by simp [f, image_eq_zero_of_notMem_tsupport hx]
  have hgi : Integrable g (volume.restrict D) := by
    apply integrableOnCarrier hGc.isCompact
    ·
      have hfd : ContDiffOn ℝ ∞ (fderiv ℝ u) U := huU.fderiv_of_isOpen hU (by simp)
      have hgrad : ContDiffOn ℝ ∞ (gradVec u) U := contDiffOn_euclidean.2 fun i => by
        change ContDiffOn ℝ ∞ (fun x => (fderiv ℝ u x (basis i.1)) i.2) U
        exact (EuclideanSpace.proj (𝕜 := ℝ) i.2).contDiff.comp_contDiffOn
          (hfd.clm_apply (contDiffOn_const (c := basis i.1)))
      exact hG.continuous.continuousOn.inner (𝕜 := ℝ) (hgrad.continuousOn.mono hΩ)
    · intro x _ hx; simp [g, hz x hx]
  obtain ⟨hi, _, he⟩ := DomainDivergence.proof Ω D (fun _ => n) hd hc P hP
    (Or.inr hPc)
  have hzero : normalFlux (fun _ => n) P =ᵐ[domainSurface D] (fun _ => 0) := (ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure (d - 1))
    (isClosed_frontier (s := D)).measurableSet).mono fun x hx => by
    have hxG : G x = 0 := image_eq_zero_of_notMem_tsupport (fun h =>
      hx.2 (by rw [hopen.interior_eq]; exact hGΩ h))
    change normalFlux (fun _ => n) P x = 0
    have hz (i : Fin d) : fluxRow P i x = 0 := by
      ext a
      change inner ℝ (fluxRow G i x) (u x) = _
      have hrowzero : fluxRow G i x = 0 := by ext b; exact congrArg (fun v => v (i,b)) hxG
      simp [hrowzero]
    simp [normalFlux, hz]
  change (∫ x, fluxDiv P x ∂(volume.restrict D)) = ∫ x, normalFlux (fun _ => n) P x ∂domainSurface D at he
  rw [integral_congr_ae hzero, integral_zero] at he
  have he' := congrArg π he
  change Integrable (fluxDiv P) (volume.restrict D) at hi
  rw [← π.integral_comp_comm hi, map_zero] at he'
  have hae : (fun x => π (fluxDiv P x)) =ᵐ[volume.restrict D] fun x => f x + g x :=
    (ae_restrict_mem hopen.measurableSet).mono (fun x hx => hdP x hx)
  rw [integral_congr_ae hae, integral_add hfi hgi] at he'
  change (∫ x, g x ∂(volume.restrict D)) = _
  calc
    _ = -(∫ x, f x ∂(volume.restrict D)) := by linarith
    _ = _ := by simp only [f, inner_neg_right, integral_neg, real_inner_comm]


/-- Tangential integration by parts and the integrable dipole envelope. -/
public theorem boundaryBound (hd : 2 ≤ d) (n : Point d) (a : ℝ) (hn : ‖n‖ = 1)
    (f : Fin d → Fin d → Field d m) (hfs : ∀ i j, ContDiff ℝ ∞ (f i j))
    (B : ℝ) (hB : 0 ≤ B) (hfb : ∀ i j x, ‖f i j x‖ ≤ B)
    (w : Field d m) (hw : SmoothNear (frontier (halfSpace n a)) w) (hwc : HasCompactSupport w)
    (g : Point d → ℝ) (hg : Integrable g (domainSurface (halfSpace n a)))
    (hbound : ∀ i j x, x ∈ frontier (halfSpace n a) →
      ‖fderiv ℝ w x (tangent n i j)‖ ≤ g x) :
    |∫ x, inner ℝ (liftTangentDatum n f x) (w x) ∂domainSurface (halfSpace n a)| ≤
      (d : ℝ) * d * B * ∫ x, g x ∂domainSurface (halfSpace n a) := by
  let μ := domainSurface (halfSpace n a)
  have hT (i j : Fin d) : inner ℝ (tangent n i j) n = 0 := by
    simp [tangent, inner_sub_left, real_inner_smul_left, basis, EuclideanSpace.inner_single_left, mul_comm]
  have hp (i j : Fin d) := facePair hd n (tangent n i j) a hn (hT i j) (f i j) w (hfs i j) hw hwc
  let F (i j : Fin d) := fun x => inner ℝ (fderiv ℝ (f i j) x (tangent n i j)) (w x)
  let H (i j : Fin d) := fun x => inner ℝ (f i j x) (fderiv ℝ w x (tangent n i j))
  have hf (i j : Fin d) : Integrable (F i j) μ := (hp i j).1
  have hH (i j : Fin d) : Integrable (H i j) μ := (hp i j).2.1
  have he (i j : Fin d) : (∫ x, F i j x ∂μ) = -(∫ x, H i j x ∂μ) := (hp i j).2.2
  have hpair (i j : Fin d) : |∫ x, F i j x ∂μ| ≤ B * ∫ x, g x ∂μ := by
    rw [he, abs_neg, ← Real.norm_eq_abs, ← integral_const_mul]
    apply norm_integral_le_of_norm_le (hg.const_mul B)
    filter_upwards [ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure (d - 1))
      (isClosed_frontier (s := halfSpace n a)).measurableSet] with x hx
    exact (by simpa only [H, Real.norm_eq_abs] using
      abs_real_inner_le_norm (f i j x) (fderiv ℝ w x (tangent n i j)) :
      ‖H i j x‖ ≤ _).trans (mul_le_mul (hfb i j x) (hbound i j x hx) (norm_nonneg _) hB)
  change |∫ x, inner ℝ (liftTangentDatum n f x) (w x) ∂μ| ≤ _
  simp only [liftTangentDatum, sum_inner]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hf i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hf _ j)]
  calc
    _ ≤ ∑ i, ∑ j, |∫ x, F i j x ∂μ| := by
      simpa only [Real.norm_eq_abs] using
        (norm_sum_le Finset.univ (fun i => ∑ j, ∫ x, F i j x ∂μ)).trans
          (Finset.sum_le_sum fun i _ => norm_sum_le Finset.univ (fun j => ∫ x, F i j x ∂μ))
    _ ≤ ∑ _ : Fin d, ∑ _ : Fin d, B * ∫ x, g x ∂μ :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end BoundaryLayers.NeumannGradient
