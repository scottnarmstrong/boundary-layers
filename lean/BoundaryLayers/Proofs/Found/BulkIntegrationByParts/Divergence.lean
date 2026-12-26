/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.Integration
public import BoundaryLayers.Statements.Found.Surface
public import BoundaryLayers.Statements.Found.Class
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.LocalDivergence
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.GraphFTC
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Bulk divergence on the domain class. SLN L13641–13665. -/

noncomputable section

open MeasureTheory Set Filter Function
open scoped ContDiff Topology Manifold

namespace BoundaryLayers

private theorem continuousOn_domain_normal {d : ℕ} {Ω : Domain d} {D : Set (Point d)}
    {n : Point d → Point d} (hD : InDomainClass Ω D n) : ContinuousOn n (frontier D) := by
  rcases hD with ⟨s, hs, z, hD, hn⟩ | ⟨ν, _, a, _, hn⟩ | rfl
  · let e := (Homeomorph.smulOfNeZero s (zero_lt_one.trans_le hs).ne' :
        Point d ≃ₜ Point d).trans (Homeomorph.addRight z)
    have he : D = e '' Ω.interior := hD
    obtain ⟨U, _, hU, hC⟩ := Ω.smoothNormal
    have hc : Continuous (fun x : Point d => s⁻¹ • (x - z)) :=
      (continuous_id.sub continuous_const).const_smul s⁻¹
    refine (hC.continuousOn.comp hc.continuousOn ?_).congr hn
    intro x hx
    apply hU
    rw [he, ← e.image_frontier] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    change s⁻¹ • (s • y + z - z) ∈ frontier Ω.interior
    simpa [smul_smul, inv_mul_cancel₀ (zero_lt_one.trans_le hs).ne'] using hy
  · exact continuousOn_const.congr hn
  · simp

private theorem compact_extension {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {D : Set (Point d)} {G : Point d → F}
    (hG : SmoothNear (closure D) G) (hK : Bornology.IsBounded D ∨ HasCompactSupport G) :
    ∃ H : Point d → F, ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧
      ∀ x ∈ closure D, H =ᶠ[𝓝 x] G := by
  obtain ⟨U, hU, hDU, hGC⟩ := hG
  let K := closure D ∩ tsupport G
  have hKc : IsCompact K := by
    rcases hK with hb | hc
    · have hc : IsCompact (closure D) :=
        Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hb.closure⟩
      exact hc.inter_right (isClosed_tsupport _)
    · exact hc.inter_left isClosed_closure
  obtain ⟨V, hV, hKV, hVU, hVc⟩ :=
    exists_open_between_and_isCompact_closure hKc hU (inter_subset_left.trans hDU)
  obtain ⟨W, hW, hKW, hWV, _⟩ := exists_open_between_and_isCompact_closure hKc hV hKV
  obtain ⟨χ, hχ, _, hχs, hχone⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    hV isClosed_closure hWV
  let H := fun x => χ x • G x
  have hHV : tsupport H ⊆ closure V := by
    simpa [tsupport, hχs] using (tsupport_smul_subset_left χ G)
  have hHs : ContDiff ℝ ∞ H := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport H
    · exact hχ.contDiffAt.smul (hGC.contDiffAt (hU.mem_nhds (hVU (hHV hx))))
    · apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      have hnh : ∀ᶠ y in 𝓝 x, y ∉ tsupport H := (isClosed_tsupport H).isOpen_compl.mem_nhds hx
      exact hnh.mono fun y hy => by
        by_contra hn
        exact hy (subset_tsupport _ hn)
  refine ⟨H, hHs, hVc.of_isClosed_subset (isClosed_tsupport _) hHV, ?_⟩
  intro x hx
  by_cases hxG : x ∈ tsupport G
  · have hnh : ∀ᶠ y in 𝓝 x, y ∈ W := hW.mem_nhds (hKW ⟨hx, hxG⟩)
    exact hnh.mono fun y hy => by simp [H, (hχone y).mp (subset_closure hy)]
  · have hnh : ∀ᶠ y in 𝓝 x, y ∉ tsupport G := (isClosed_tsupport G).isOpen_compl.mem_nhds hxG
    exact hnh.mono fun y hy => by
      have hz : G y = 0 := by
        by_contra hn
        exact hy (subset_tsupport G hn)
      simp [H, hz]

private theorem surface_integrable {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {D K : Set (Point d)} {f : Point d → F}
    [IsFiniteMeasureOnCompacts (domainSurface D)]
    (hK : IsCompact K) (hf : ContinuousOn f (frontier D))
    (hz : ∀ x ∈ frontier D, x ∉ K → f x = 0) :
    Integrable f (domainSurface D) := by
  have hc : IsCompact (frontier D ∩ K) := hK.inter_left isClosed_frontier
  have hi := (hf.mono inter_subset_left).integrableOn_compact (μ := domainSurface D) hc
  refine hi.integrable_of_ae_notMem_eq_zero ?_
  filter_upwards [ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure (d - 1))
    (s := frontier D) isClosed_frontier.measurableSet] with x hx hnot
  exact hz x hx fun hk => hnot ⟨hx, hk⟩

private theorem directional_integral {d : ℕ} (harea : GraphSurfaceArea.Stmt)
    {D : Set (Point d)} {n : Point d → Point d} {ρ : ℝ}
    [IsFiniteMeasureOnCompacts (domainSurface D)]
    (hd : 2 ≤ d) (hD : IsOpen D) (hρ : 0 < ρ)
    (hs : ∀ p ∈ frontier D, ‖n p‖ = 1 ∧ D ⊆ halfSpace (n p) (inner ℝ p (n p)))
    (hn : ContinuousOn n (frontier D))
    (hcharts : ∀ p ∈ frontier D, ∃ E h, BoundaryGraph D p (n p) ρ E h)
    {f : Point d → ℝ} (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f) (i : Fin d) :
    (∫ x in D, fderiv ℝ f x (basis i)) =
      ∫ x, inner ℝ (basis i) (n x) * f x ∂domainSurface D := by
  classical
  choose E h hg using hcharts
  let B := Metric.ball (0 : Point (d - 1)) ρ ×ˢ Ioo (-ρ) ρ
  let e (q : frontier D) :=
    inwardChart q.1 (n q.1) (E q.1 q.2) (hg q.1 q.2).1 (hg q.1 q.2).2.1
  let U : Bool ⊕ (frontier D) → Set (Point d) := fun j =>
    match j with
    | Sum.inl true => D
    | Sum.inl false => (closure D)ᶜ
    | Sum.inr q => e q '' B
  have hU (j : Bool ⊕ (frontier D)) : IsOpen (U j) := by
    rcases j with (_ | _) | q
    · exact isClosed_closure.isOpen_compl
    · exact hD
    · exact (e q).isOpenMap _ (Metric.isOpen_ball.prod isOpen_Ioo)
  have hcov : (univ : Set (Point d)) ⊆ ⋃ j, U j := by
    intro x _
    by_cases hx : x ∈ frontier D
    · apply mem_iUnion_of_mem (Sum.inr ⟨x, hx⟩)
      refine ⟨(0, 0), ⟨Metric.mem_ball_self hρ, by constructor <;> linarith⟩, ?_⟩
      rw [show e ⟨x, hx⟩ (0, 0) = x + E x hx 0 - (0 : ℝ) • n x from
        inwardChart_apply _ _ _ _ _ _ _]
      simp
    · rw [frontier, hD.interior_eq] at hx
      by_cases hcl : x ∈ closure D
      · exact mem_iUnion_of_mem (Sum.inl true) (not_not.mp fun hn => hx ⟨hcl, hn⟩)
      · exact mem_iUnion_of_mem (Sum.inl false) hcl
  obtain ⟨ψ, hψ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (I := 𝓘(ℝ, Point d)) isClosed_univ U hU hcov
  have hfinite := ψ.locallyFinite.finite_nonempty_inter_compact hk
  let pieces := hfinite.toFinset
  let P := fun j x => ψ j x * f x
  have hPs (j) : ContDiff ℝ 1 (P j) :=
    (ψ j).contMDiff.contDiff.of_le (by simp) |>.mul hf
  have hPk (j) : HasCompactSupport (P j) := hk.mono fun x hx hfx => hx (by simp [P, hfx])
  have hPu (j) : tsupport (P j) ⊆ U j := by
    apply Subset.trans _ (hψ j)
    exact closure_mono fun x hx h0 => hx (by simp [P, h0])
  have hsum : (fun x => ∑ j ∈ pieces, P j x) = f := by
    funext x
    by_cases hfx : f x = 0
    · simp [P, hfx]
    · have hFin : ψ.finsupport x ⊆ pieces := by
        intro j hj
        exact hfinite.mem_toFinset.mpr
          ⟨x, (ψ.mem_finsupport x).1 hj, subset_tsupport _ hfx⟩
      simp only [P, ← Finset.sum_mul, ψ.sum_finsupport' x (mem_univ x) hFin, one_mul]
  have hI (j) : Integrable (fun x => fderiv ℝ (P j) x (basis i)) (volume.restrict D) :=
    (Continuous.integrable_of_hasCompactSupport (μ := volume)
      (((hPs j).continuous_fderiv one_ne_zero).clm_apply continuous_const)
      ((hPk j).fderiv_apply ℝ _)).integrableOn
  have hJ (j) : Integrable (fun x => inner ℝ (basis i) (n x) * P j x) (domainSurface D) :=
    surface_integrable (hPk j)
      ((continuousOn_const.inner hn).mul (hPs j).continuous.continuousOn)
      (fun x _ hx => by simp [notMem_support.mp (fun h => hx (subset_tsupport _ h))])
  have hlocal (j) :
      (∫ x in D, fderiv ℝ (P j) x (basis i)) =
        ∫ x, inner ℝ (basis i) (n x) * P j x ∂domainSurface D := by
    rcases j with (b | q)
    · have hb (x : Point d) (hx : x ∈ frontier D) : P (Sum.inl b) x = 0 :=
        notMem_support.mp fun H => by
          have hh := hPu (Sum.inl b) (subset_tsupport _ H)
          rw [frontier, hD.interior_eq] at hx
          cases b
          · exact hh hx.1
          · exact hx.2 hh
      have hzer : (∫ x, inner ℝ (basis i) (n x) * P (Sum.inl b) x ∂domainSurface D) = 0 :=
        integral_eq_zero_of_ae (by
          filter_upwards [ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure (d - 1))
            (s := frontier D) isClosed_frontier.measurableSet] with x hx
          simp [hb x hx])
      rw [hzer]
      cases b
      · apply integral_eq_zero_of_ae
        filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
        simp [fderiv_of_notMem_tsupport ℝ (fun hh => hPu (Sum.inl false) hh (subset_closure hx))]
      · trans ∫ x, fderiv ℝ (P (Sum.inl true)) x (basis i)
        · apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro x hx
          rw [fderiv_of_notMem_tsupport ℝ (fun hh => hx (hPu (Sum.inl true) hh)), zero_apply]
        · exact integral_coordinate_derivative (hPs _) (hPk _) i
    · exact chart_directional_integral harea hd hD hρ (hg q.1 q.2) hs (hPs _) (hPk _)
        (hPu _) (basis i)

  rw [← hsum]
  have hsum' (x : Point d) :
      fderiv ℝ (fun x => ∑ j ∈ pieces, P j x) x (basis i) =
        ∑ j ∈ pieces, fderiv ℝ (P j) x (basis i) := by
    rw [fderiv_fun_sum (fun j _ => ((hPs j).differentiable one_ne_zero x)), sum_apply]
  simp_rw [hsum', Finset.mul_sum]
  rw [integral_finsetSum _ (fun j _ => hI j), integral_finsetSum _ (fun j _ => hJ j)]
  exact Finset.sum_congr rfl fun j _ => hlocal j

/-- Divergence with the graph area formula and the geometric bounds for the domain class. -/
public theorem DomainDivergence.of_inputs (harea : GraphSurfaceArea.Stmt)
    (hball : DomainSurfaceBall.Stmt) : DomainDivergence.Stmt := by
  intro d m Ω D n hd hclass G hG hcarry
  obtain ⟨hD, _, _, _, hs, _⟩ := DomainClassBasic.proof Ω D n hd hclass
  obtain ⟨ρ, M, hρ, _, _, hch⟩ := DomainClassCharts.proof Ω hd
  obtain ⟨C, _, hC⟩ := hball Ω hd
  let : IsFiniteMeasureOnCompacts (domainSurface D) := ⟨fun {K} hK => by
    obtain ⟨r, hr, hKr⟩ := hK.isBounded.subset_ball_lt 1 (0 : Point d)
    exact (measure_mono hKr).trans_lt ((hC D n hclass _ _ (zero_lt_one.trans hr)).trans_lt
      ENNReal.ofReal_lt_top)⟩
  have hn := continuousOn_domain_normal hclass
  obtain ⟨H, hH, hHK, heq⟩ := compact_extension hG hcarry
  have hrow i : ContDiff ℝ ∞ (fluxRow H i) :=
    contDiff_euclidean.mpr fun α => (contDiff_euclidean.mp hH) (i, α)
  have hsrow i : tsupport (fluxRow H i) ⊆ tsupport H :=
    closure_mono fun x hx hz => hx (by ext α; simp [fluxRow, vec, hz])
  have hDiv : Integrable (fluxDiv H) (volume.restrict D) := by
    apply Integrable.integrableOn
    apply Continuous.integrable_of_hasCompactSupport
    · exact continuous_finsetSum _ fun i _ =>
        ((hrow i).continuous_fderiv (by simp)).clm_apply continuous_const
    · apply hHK.mono'
      intro x hx
      by_contra hh
      exact hx (by
        simp only [fluxDiv, derivCoord, fun i => fderiv_of_notMem_tsupport ℝ
          (show x ∉ tsupport (fluxRow H i) from fun h => hh (hsrow i h)), zero_apply,
          Finset.sum_const_zero])
  have hNorm : Integrable (normalFlux n H) (domainSurface D) := by
    apply surface_integrable hHK
    · exact continuousOn_finsetSum _ fun i _ =>
        ((PiLp.continuous_apply 2 _ i).comp_continuousOn hn).smul
          (hrow i).continuous.continuousOn
    · intro x _ hx
      have hz := notMem_support.mp (fun hh => hx (subset_tsupport _ hh))
      have hrow0 i : fluxRow H i x = 0 := by ext α; simp [fluxRow, vec, hz]
      simp [normalFlux, hrow0]
  have hbulk : fluxDiv H =ᵐ[volume.restrict D] fluxDiv G := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    simp only [fluxDiv, derivCoord]
    exact Finset.sum_congr rfl fun i _ => by
      have hr : fluxRow H i =ᶠ[𝓝 x] fluxRow G i :=
        (heq x (subset_closure hx)).mono fun y hy => by simp [fluxRow, hy]
      rw [hr.fderiv_eq]
  have hsurf : normalFlux n H =ᵐ[domainSurface D] normalFlux n G := by
    filter_upwards [ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure (d - 1))
      (s := frontier D) isClosed_frontier.measurableSet] with x hx
    have hx' := (heq x hx.1).eq_of_nhds
    simp [normalFlux, fluxRow, hx']
  refine ⟨hDiv.congr hbulk, hNorm.congr hsurf, ?_⟩
  rw [← integral_congr_ae hbulk, ← integral_congr_ae hsurf]
  ext α
  let proj : Value m →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin m => ℝ) α
  change proj (∫ x in D, fluxDiv H x) = proj (∫ x, normalFlux n H x ∂domainSurface D)
  rw [← proj.integral_comp_comm hDiv, ← proj.integral_comp_comm hNorm]
  let f := fun (i : Fin d) x => H x (i, α)
  have hfs i : ContDiff ℝ 1 (f i) := ((contDiff_euclidean.mp hH) (i, α)).of_le (by simp)
  have hfk i : HasCompactSupport (f i) := hHK.mono fun x hx hz => hx (by simp [f, hz])
  have hsc (x : Point d) (i : Fin d) : inner ℝ (basis i) (n x) = n x i := by
    simp [basis, EuclideanSpace.inner_single_left]
  have hcoord (x : Point d) :
      proj (fluxDiv H x) = ∑ i, fderiv ℝ (f i) x (basis i) := by
    rw [fluxDiv, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have h := (proj.hasFDerivAt.comp x (((hrow i).differentiable (by simp) x).hasFDerivAt)).fderiv
    exact congrArg (fun L : Point d →L[ℝ] ℝ => L (basis i)) h.symm
  have hcoordN (x : Point d) :
      proj (normalFlux n H x) = ∑ i, inner ℝ (basis i) (n x) * f i x := by
    rw [normalFlux, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [hsc, map_smul]
      rfl
  simp_rw [hcoord, hcoordN]
  rw [integral_finsetSum, integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ =>
      directional_integral harea hd hD hρ hs hn
        (fun p hp => by obtain ⟨E, h, hg, _⟩ := hch D n hclass p hp; exact ⟨E, h, hg⟩)
        (hfs i) (hfk i) i
  · intro i _
    exact surface_integrable (hfk i)
      ((continuousOn_const.inner hn).mul (hfs i).continuous.continuousOn)
      (fun x _ hx => by simp [notMem_support.mp (fun h => hx (subset_tsupport _ h))])
  · intro i _
    exact (Continuous.integrable_of_hasCompactSupport (μ := volume)
      (((hfs i).continuous_fderiv one_ne_zero).clm_apply continuous_const)
      ((hfk i).fderiv_apply ℝ _)).integrableOn

end BoundaryLayers
