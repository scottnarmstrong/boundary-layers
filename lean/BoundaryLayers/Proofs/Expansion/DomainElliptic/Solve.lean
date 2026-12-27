/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Expansion.Domain
public import BoundaryLayers.Proofs.Expansion.DomainElliptic.Regular
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Existence and uniqueness of smooth solutions of the Dirichlet problem in a smooth bounded domain without
convexity. Expansion paper, (I). -/

open MeasureTheory Set Filter Metric
open scoped BigOperators ContDiff ENNReal Topology Manifold

noncomputable section

namespace BoundaryLayers.DomainElliptic

variable {d m : ℕ}

private theorem contDiffOn_flux {U : Set (Point d)} (hU : IsOpen U) {A : Coeff d m} {u : Field d m}
    (hA : ∀ i j α β, ContDiffOn ℝ ∞ (fun x => A x i j α β) U) (hu : ContDiffOn ℝ ∞ u U)
    (i : Fin d) : ContDiffOn ℝ ∞ (flux A u i) U := by
  refine (contDiffOn_piLp 2).2 fun α => ?_
  change ContDiffOn ℝ ∞ (fun x => ∑ j, ∑ β, A x i j α β * derivCoord j u x β) U
  refine ContDiffOn.sum fun j _ => ContDiffOn.sum fun β _ => (hA i j α β).mul ?_
  have h1 : ContDiffOn ℝ ∞ (fun x => derivCoord j u x) U :=
    (hu.fderiv_of_isOpen (m := ∞) hU (by simp)).clm_apply contDiffOn_const
  exact (contDiffOn_piLp 2).1 h1 β

private theorem contDiffOn_ellipticOp {U : Set (Point d)} (hU : IsOpen U) {A : Coeff d m}
    {u : Field d m} (hA : ∀ i j α β, ContDiffOn ℝ ∞ (fun x => A x i j α β) U)
    (hu : ContDiffOn ℝ ∞ u U) : ContDiffOn ℝ ∞ (ellipticOp A u) U := by
  refine (ContDiffOn.sum fun i _ => ?_).neg
  exact ((contDiffOn_flux hU hA hu i).fderiv_of_isOpen (m := ∞) hU (by simp)).clm_apply
    contDiffOn_const

private theorem ellipticOp_add {U : Set (Point d)} (hU : IsOpen U) {A : Coeff d m}
    {u v : Field d m} (hA : ∀ i j α β, ContDiffOn ℝ ∞ (fun x => A x i j α β) U)
    (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U) {x : Point d} (hx : x ∈ U) :
    ellipticOp A (u + v) x = ellipticOp A u x + ellipticOp A v x := by
  have hd : ∀ {f : Field d m}, ContDiffOn ℝ ∞ f U → ∀ y ∈ U, DifferentiableAt ℝ f y :=
    fun hf y hy => (hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  have hflux : ∀ i, flux A (u + v) i =ᶠ[𝓝 x] flux A u i + flux A v i := by
    intro i
    filter_upwards [hU.mem_nhds hx] with y hy
    have h : ∀ j, derivCoord j (u + v) y = derivCoord j u y + derivCoord j v y := fun j => by
      rw [derivCoord, fderiv_add (hd hu y hy) (hd hv y hy)]
      rfl
    ext α
    change (∑ j, ∑ β, A y i j α β * derivCoord j (u + v) y β) =
      (∑ j, ∑ β, A y i j α β * derivCoord j u y β) +
        ∑ j, ∑ β, A y i j α β * derivCoord j v y β
    simp only [h, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  have h : ∀ i, derivCoord i (flux A (u + v) i) x =
      derivCoord i (flux A u i) x + derivCoord i (flux A v i) x := by
    intro i
    rw [derivCoord, (hflux i).fderiv_eq,
      fderiv_add (hd (contDiffOn_flux hU hA hu i) x hx) (hd (contDiffOn_flux hU hA hv i) x hx)]
    rfl
  simp only [ellipticOp, h, Finset.sum_add_distrib, neg_add]

/-- One open neighborhood on which finitely many data are smooth. -/
private theorem exists_common {S : Set (Point d)} {B : Coeff d m} {F h : Field d m}
    (hB : SmoothCoeffNear S B) (hF : SmoothNear S F) (hh : SmoothNear S h) :
    ∃ U : Set (Point d), IsOpen U ∧ S ⊆ U ∧ (∀ i j α β, ContDiffOn ℝ ∞ (fun x => B x i j α β) U) ∧
      ContDiffOn ℝ ∞ F U ∧ ContDiffOn ℝ ∞ h U := by
  have hBex : ∀ t : Fin d × Fin d × Fin m × Fin m, ∃ U : Set (Point d), IsOpen U ∧ S ⊆ U ∧
      ContDiffOn ℝ ∞ (fun x => B x t.1 t.2.1 t.2.2.1 t.2.2.2) U :=
    fun t => hB t.1 t.2.1 t.2.2.1 t.2.2.2
  choose UB hUB hsB hBU using hBex
  obtain ⟨UF, hUF, hsF, hFU⟩ := hF
  obtain ⟨Uh, hUh, hsh, hhU⟩ := hh
  refine ⟨UF ∩ Uh ∩ ⋂ t, UB t, (hUF.inter hUh).inter (isOpen_iInter_of_finite hUB),
    subset_inter (subset_inter hsF hsh) (subset_iInter hsB), fun i j α β => ?_,
    hFU.mono (inter_subset_left.trans inter_subset_left),
    hhU.mono (inter_subset_left.trans inter_subset_right)⟩
  exact (hBU (i, j, α, β)).mono (inter_subset_right.trans (iInter_subset _ (i, j, α, β)))

/-- The homogeneous boundary condition. -/
private theorem exists_solution (Ω : SmoothDomain d) (hd : 2 ≤ d) {ell : ℝ} {B : Coeff d m}
    (hB : Elliptic ell B) (hBs : SmoothCoeffNear (closure Ω.interior) B) {G : Field d m}
    (hG : SmoothNear (closure Ω.interior) G) :
    ∃ u : Field d m, ContDiff ℝ ∞ u ∧ EqOn (ellipticOp B u) G Ω.interior ∧
      EqOn u 0 (frontier Ω.interior) := by
  have hΩ := isOpen_interior Ω
  obtain ⟨w, W, hw, hW, hw0, hW0, hgrad, heq⟩ := exists_weak Ω hd hB hBs hG
  have hwg : WeakGrad w W := ⟨hw, hW, hgrad⟩
  have hloc : ∀ p : closure Ω.interior, ∃ ρ > 0, ∃ v : Field d m,
      ContDiffOn ℝ ∞ v (ball (p : Point d) ρ) ∧
      v =ᵐ[volume.restrict (Ω.interior ∩ ball (p : Point d) ρ)] w ∧
      EqOn (ellipticOp B v) G (Ω.interior ∩ ball (p : Point d) ρ) ∧
      EqOn v 0 (frontier Ω.interior ∩ ball (p : Point d) ρ) := by
    rintro ⟨p, hp⟩
    by_cases hpΩ : p ∈ Ω.interior
    · obtain ⟨ρ, hρ, v, hv, hsub, hvw, he⟩ := regular_interior Ω hd hB hBs hG hwg heq hpΩ
      refine ⟨ρ, hρ, v, hv, ?_, he.mono inter_subset_right, fun x hx => ?_⟩
      · rwa [inter_eq_right.2 hsub]
      · have h := hx.1
        rw [hΩ.frontier_eq] at h
        exact absurd (hsub hx.2) h.2
    · have hpf : p ∈ frontier Ω.interior := by
        rw [hΩ.frontier_eq]; exact ⟨hp, hpΩ⟩
      exact regular_boundary Ω hd hB hBs hG hwg hw0 hW0 heq hpf
  choose ρ hρ v hv hvw he hv0 using hloc
  have hcl : IsCompact (closure Ω.interior) := Ω.bounded.isCompact_closure
  obtain ⟨t, ht⟩ := hcl.elim_finite_subcover (fun p : closure Ω.interior => ball (p : Point d) (ρ p))
    (fun _ => isOpen_ball) fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hρ _)⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (ι := t)
    (I := 𝓘(ℝ, Point d)) (M := Point d) (s := closure Ω.interior) isClosed_closure
    (fun i => ball ((i : closure Ω.interior) : Point d) (ρ i)) (fun _ => isOpen_ball)
    (fun x hx => by
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩)
  set u : Field d m := fun x => ∑ i : t, f i x • v (i : closure Ω.interior) x with hu
  have hus : ContDiff ℝ ∞ u := by
    refine ContDiff.sum fun i _ => contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ tsupport (f i)
    · exact ((f i).contMDiff.contDiff.contDiffAt).smul
        ((hv _).contDiffAt (isOpen_ball.mem_nhds (hf i hx)))
    · refine (contDiffAt_const (c := (0 : Value m))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
      simp [hy]
  have hagree : ∀ i j : closure Ω.interior,
      EqOn (v i) (v j) (closure Ω.interior ∩ ball (i : Point d) (ρ i) ∩ ball (j : Point d) (ρ j)) := by
    intro i j
    set O := Ω.interior ∩ ball (i : Point d) (ρ i) ∩ ball (j : Point d) (ρ j) with hO
    have hOo : IsOpen O := (hΩ.inter isOpen_ball).inter isOpen_ball
    have h1 : v i =ᵐ[volume.restrict O] w :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hvw i)
    have h2 : v j =ᵐ[volume.restrict O] w :=
      ae_restrict_of_ae_restrict_of_subset
        (fun x hx => (⟨hx.1.1, hx.2⟩ : x ∈ Ω.interior ∩ ball (j : Point d) (ρ j))) (hvw j)
    have h3 : EqOn (v i) (v j) O := Measure.eqOn_open_of_ae_eq (h1.trans h2.symm) hOo
      ((hv i).continuousOn.mono fun x hx => hx.1.2)
      ((hv j).continuousOn.mono fun x hx => hx.2)
    have hsub : closure Ω.interior ∩ ball (i : Point d) (ρ i) ∩ ball (j : Point d) (ρ j) ⊆
        closure O := by
      intro x hx
      have h := (isOpen_ball.inter isOpen_ball).inter_closure
        (s := ball (i : Point d) (ρ i) ∩ ball (j : Point d) (ρ j)) (t := Ω.interior)
        ⟨⟨hx.1.2, hx.2⟩, hx.1.1⟩
      refine closure_mono ?_ h
      exact fun y hy => ⟨⟨hy.2, hy.1.1⟩, hy.1.2⟩
    intro x hx
    have hc : ContinuousOn (v i) (ball (i : Point d) (ρ i) ∩ ball (j : Point d) (ρ j)) :=
      (hv i).continuousOn.mono inter_subset_left
    have hc' : ContinuousOn (v j) (ball (i : Point d) (ρ i) ∩ ball (j : Point d) (ρ j)) :=
      (hv j).continuousOn.mono inter_subset_right
    have hxb : x ∈ ball (i : Point d) (ρ i) ∩ ball (j : Point d) (ρ j) := ⟨hx.1.2, hx.2⟩
    have : (𝓝[O] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hsub hx)
    have hle : 𝓝[O] x ≤ 𝓝 x := nhdsWithin_le_nhds
    have hn := (isOpen_ball.inter isOpen_ball).mem_nhds hxb
    refine tendsto_nhds_unique ((hc.continuousAt hn).mono_left hle)
      (((hc'.continuousAt hn).mono_left hle).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with y hy using (h3 hy).symm
  have huv : ∀ j : closure Ω.interior, EqOn u (v j)
      (closure Ω.interior ∩ ball (j : Point d) (ρ j)) := by
    intro j x hx
    have hsum : ∑ i : t, f i x = 1 := by
      rw [← finsum_eq_sum_of_fintype]; exact f.sum_eq_one hx.1
    have : ∀ i : t, f i x • v (i : closure Ω.interior) x = f i x • v j x := by
      intro i
      by_cases h : f i x = 0
      · simp [h]
      · have hxi := hf i (subset_tsupport _ h)
        rw [hagree i j ⟨⟨hx.1, hxi⟩, hx.2⟩]
    simp only [hu, this, ← Finset.sum_smul, hsum, one_smul]
  refine ⟨u, hus, fun x hx => ?_, fun x hx => ?_⟩
  · have hxc : x ∈ closure Ω.interior := subset_closure hx
    obtain ⟨j, _, hxj⟩ := mem_iUnion₂.1 (ht hxc)
    have heqv : u =ᶠ[𝓝 x] v j := by
      filter_upwards [(hΩ.inter isOpen_ball).mem_nhds ⟨hx, hxj⟩] with y hy
      exact huv j ⟨subset_closure hy.1, hy.2⟩
    have hflux : ∀ i, derivCoord i (flux B u i) x = derivCoord i (flux B (v j) i) x := by
      intro i
      have h : flux B u i =ᶠ[𝓝 x] flux B (v j) i := by
        filter_upwards [heqv.eventuallyEq_nhds] with y hy
        have : fderiv ℝ u y = fderiv ℝ (v j) y := hy.fderiv_eq
        simp only [flux, derivCoord, this]
      rw [derivCoord, derivCoord, h.fderiv_eq]
    have : ellipticOp B u x = ellipticOp B (v j) x := by
      simp only [ellipticOp, hflux]
    rw [this]
    exact he j ⟨hx, hxj⟩
  · have hxc : x ∈ closure Ω.interior := frontier_subset_closure hx
    obtain ⟨j, _, hxj⟩ := mem_iUnion₂.1 (ht hxc)
    rw [huv j ⟨hxc, hxj⟩]
    exact hv0 j ⟨hx, hxj⟩

/-- A solution of the homogeneous problem vanishes. -/
private theorem eqOn_zero (Ω : SmoothDomain d) (hd : 2 ≤ d) {ell : ℝ} {B : Coeff d m}
    (hB : Elliptic ell B) {U : Set (Point d)} (hU : IsOpen U) (hcU : closure Ω.interior ⊆ U)
    (hBU : ∀ i j α β, ContDiffOn ℝ ∞ (fun x => B x i j α β) U) {w : Field d m}
    (hw : ContDiffOn ℝ ∞ w U) (he : ∀ x ∈ Ω.interior, ellipticOp B w x = 0)
    (h0 : ∀ x ∈ frontier Ω.interior, w x = 0) : EqOn w 0 (closure Ω.interior) := by
  have hΩ := isOpen_interior Ω
  have hΩm : MeasurableSet Ω.interior := hΩ.measurableSet
  have hcl : IsCompact (closure Ω.interior) := Ω.bounded.isCompact_closure
  have hΩU : Ω.interior ⊆ U := subset_closure.trans hcU
  have hwc : ContinuousOn w (closure Ω.interior) := hw.continuousOn.mono hcU
  have hwd : ∀ x ∈ U, DifferentiableAt ℝ w x := fun x hx =>
    (hw.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hdw : ∀ i, ContDiffOn ℝ ∞ (derivCoord i w) U := fun i =>
    (hw.fderiv_of_isOpen (m := ∞) hU (by simp)).clm_apply contDiffOn_const
  have hfl : ∀ i, ContDiffOn ℝ ∞ (flux B w i) U := contDiffOn_flux hU hBU hw
  set P : Point d → ℝ := fun x => ∑ i, inner ℝ (flux B w i x) (derivCoord i w x) with hP
  have hPpair : ∀ x, P x = gradientPair B (gradVec w) (gradVec w) x := by
    intro x
    rw [gradientPair_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun α _ => ?_
    have h : flux B w i x α = ∑ j, ∑ β, B x i j α β * gradVec w x (j, β) := rfl
    rw [RCLike.inner_apply, conj_trivial, mul_comm, h, Finset.sum_mul]
    simp only [Finset.sum_mul]
    rfl
  have hPlow : ∀ x, ell * gradientNormSq (fun i α => derivCoord i w x α) ≤ P x := by
    intro x
    have h := (hB.2 x (fun i α => derivCoord i w x α)).1
    refine h.trans_eq ?_
    rw [hPpair, gradientPair_eq]
    unfold energyForm
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun β _ => ?_
    change _ = B x i j α β * derivCoord j w x β * derivCoord i w x α
    ring
  have hgn : ∀ ξ : Fin d → Fin m → ℝ, 0 ≤ gradientNormSq ξ := fun ξ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hP0 : ∀ x, 0 ≤ P x := fun x => (mul_nonneg hB.1.le (hgn _)).trans (hPlow x)
  have hPc : ContinuousOn P U := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact (hfl i).continuousOn.inner (hdw i).continuousOn
  -- the cutoff
  set η : ℝ → ℝ := fun s => Real.smoothTransition (s - 1) with hη
  have hηs : ContDiff ℝ ∞ η := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hη0 : ∀ s ≤ 1, η s = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hη1 : ∀ s, 2 ≤ s → η s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hηb : ∀ s, |η s| ≤ 1 := fun s => by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hη'0 : ∀ s, s ∉ Icc (1 : ℝ) 2 → deriv η s = 0 := by
    intro s hs
    rw [mem_Icc, not_and_or, not_le, not_le] at hs
    rcases hs with hs | hs
    · have h : η =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds hs] with y hy using hη0 y hy.le
      rw [h.deriv_eq, deriv_const]
    · have h : η =ᶠ[𝓝 s] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds hs] with y hy using hη1 y hy.le
      rw [h.deriv_eq, deriv_const]
  obtain ⟨Mη, hMη⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (hηs.continuous_deriv (by simp)).continuousOn
  have hMη0 : 0 ≤ Mη := (norm_nonneg _).trans (hMη 1 (by norm_num))
  have hη' : ∀ s, |deriv η s| ≤ Mη := by
    intro s
    by_cases hs : s ∈ Icc (1 : ℝ) 2
    · exact hMη s hs
    · rw [hη'0 s hs, abs_zero]; exact hMη0
  set Q : Point d → ℝ := fun x => ∑ i, ‖derivCoord i w x‖ * ‖flux B w i x‖ with hQ
  have hQ0 : ∀ x, 0 ≤ Q x := fun x =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hQc : ContinuousOn Q U :=
    continuousOn_finsetSum _ fun i _ => (hdw i).continuousOn.norm.mul (hfl i).continuousOn.norm
  set N : ℕ → ℝ := fun n => ((n : ℝ) + 1) ^ 2 with hN
  have hN0 : ∀ n, 0 < N n := fun n => by positivity
  set R : ℕ → Point d → ℝ := fun n x => η (N n * ‖w x‖ ^ 2) * P x +
    deriv η (N n * ‖w x‖ ^ 2) * N n *
      ∑ i, 2 * inner ℝ (w x) (derivCoord i w x) * inner ℝ (flux B w i x) (w x) with hR
  have hint0 : ∀ n, ∫ x in Ω.interior, R n x = 0 := by
    intro n
    set c : Point d → ℝ := fun x => η (N n * ‖w x‖ ^ 2) with hc
    set φ : Field d m := Ω.interior.indicator (fun x => c x • w x) with hφ
    set K := closure Ω.interior ∩ (fun x => N n * ‖w x‖ ^ 2) ⁻¹' Ici 1 with hK
    have hKc : IsCompact K := by
      refine hcl.of_isClosed_subset ?_ inter_subset_left
      exact (continuousOn_const.mul (hwc.norm.pow 2)).preimage_isClosed_of_isClosed
        isClosed_closure isClosed_Ici
    have hKΩ : K ⊆ Ω.interior := by
      intro x hx
      by_contra h
      have hf : x ∈ frontier Ω.interior := by rw [hΩ.frontier_eq]; exact ⟨hx.1, h⟩
      have h1 : (1 : ℝ) ≤ N n * ‖w x‖ ^ 2 := hx.2
      rw [h0 x hf, norm_zero] at h1
      norm_num at h1
    have hcs : ContDiffOn ℝ ∞ c U :=
      hηs.comp_contDiffOn (contDiffOn_const.mul (hw.norm_sq ℝ))
    have hout : ∀ x ∉ K, φ =ᶠ[𝓝 x] 0 := by
      intro x hx
      filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hx] with y hy
      by_cases hyΩ : y ∈ Ω.interior
      · have h : N n * ‖w y‖ ^ 2 ≤ 1 :=
          le_of_lt (not_le.1 fun h => hy ⟨subset_closure hyΩ, h⟩)
        rw [hφ, indicator_of_mem hyΩ, hc]
        simp [hη0 _ h]
      · rw [hφ, indicator_of_notMem hyΩ]; rfl
    have hin : ∀ x ∈ Ω.interior, φ =ᶠ[𝓝 x] fun y => c y • w y := fun x hx => by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      rw [hφ, indicator_of_mem hy]
    have hφs : ContDiff ℝ ∞ φ := by
      refine contDiff_iff_contDiffAt.2 fun x => ?_
      by_cases hx : x ∈ Ω.interior
      · exact ((hcs.contDiffAt (hU.mem_nhds (hΩU hx))).smul
          (hw.contDiffAt (hU.mem_nhds (hΩU hx)))).congr_of_eventuallyEq (hin x hx)
      · exact contDiffAt_const.congr_of_eventuallyEq (hout x fun h => hx (hKΩ h))
    have hφK : tsupport φ ⊆ K := by
      refine closure_minimal (fun x hx => ?_) hKc.isClosed
      by_contra h
      exact hx (hout x h).self_of_nhds
    have hφc : HasCompactSupport φ := hKc.of_isClosed_subset (isClosed_tsupport _) hφK
    have hsupp : tsupport φ ⊆ Ω.interior := hφK.trans hKΩ
    have hint : ∀ {f g : Field d m}, ContinuousOn f U → ContinuousOn g U →
        (∀ x ∉ tsupport φ, inner ℝ (f x) (g x) = (0 : ℝ)) →
        Integrable (fun x => inner ℝ (f x) (g x)) volume := by
      intro f g hf hg hz
      have hsub : tsupport φ ⊆ U := hsupp.trans hΩU
      have hco : ContinuousOn (fun x => inner ℝ (f x) (g x)) (tsupport φ) :=
        (hf.mono hsub).inner (hg.mono hsub)
      exact (hco.integrableOn_compact (μ := volume) hφc).integrable_of_forall_notMem_eq_zero hz
    have hφz : ∀ x ∉ tsupport φ, φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
    have hdφz : ∀ i, ∀ x ∉ tsupport φ, derivCoord i φ x = 0 := fun i x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_derivCoord_subset φ i h)
    have hdφc : ∀ i, ContinuousOn (derivCoord i φ) U := fun i =>
      (contDiff_derivCoord hφs i).continuous.continuousOn
    have hdflc : ∀ i, ContinuousOn (derivCoord i (flux B w i)) U := fun i =>
      (((hfl i).fderiv_of_isOpen (m := ∞) hU (by simp)).clm_apply
        contDiffOn_const).continuousOn
    have hI1 : ∀ i, Integrable (fun x => inner ℝ (flux B w i x) (derivCoord i φ x)) volume :=
      fun i => hint (hfl i).continuousOn (hdφc i) fun x hx => by rw [hdφz i x hx, inner_zero_right]
    have hI2 : ∀ i, Integrable (fun x => inner ℝ (derivCoord i (flux B w i) x) (φ x)) volume :=
      fun i => hint (hdflc i) hφs.continuous.continuousOn fun x hx => by
        rw [hφz x hx, inner_zero_right]
    have hibp : ∀ i, ∫ x, inner ℝ (flux B w i x) (derivCoord i φ x) =
        -∫ x, inner ℝ (derivCoord i (flux B w i) x) (φ x) := by
      intro i
      exact integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable
        (B := innerSL ℝ) (v := basis i) (f := flux B w i) (g := φ)
        (f' := fderiv ℝ (flux B w i)) (g' := fderiv ℝ φ)
        (hI2 i) (hI1 i)
        (hint (hfl i).continuousOn hφs.continuous.continuousOn fun x hx => by
          rw [hφz x hx, inner_zero_right])
        (fun x hx => (((hfl i).contDiffAt (hU.mem_nhds (hΩU (hsupp hx)))).differentiableAt
          (by simp)).hasFDerivAt)
        (fun x _ => (hφs.differentiable (by simp) x).hasFDerivAt)
    have hzero : ∫ x, ∑ i, inner ℝ (flux B w i x) (derivCoord i φ x) = 0 := by
      rw [integral_finsetSum _ fun i _ => hI1 i]
      simp only [hibp, Finset.sum_neg_distrib]
      rw [← integral_finsetSum _ fun i _ => hI2 i, neg_eq_zero]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
      change ∑ i, inner ℝ (derivCoord i (flux B w i) x) (φ x) = (0 : ℝ)
      rw [← sum_inner]
      by_cases hx : x ∈ tsupport φ
      · have h := he x (hsupp hx)
        rw [ellipticOp, neg_eq_zero] at h
        rw [h, inner_zero_left]
      · rw [hφz x hx, inner_zero_right]
    have hpt : ∀ x ∈ Ω.interior, R n x = ∑ i, inner ℝ (flux B w i x) (derivCoord i φ x) := by
      intro x hx
      have hxU := hΩU hx
      have h1 := (hwd x hxU).hasFDerivAt
      have h2 := (h1.norm_sq.const_mul (N n))
      have h3 := ((hηs.differentiable (by simp)) (N n * ‖w x‖ ^ 2)).hasDerivAt.comp_hasFDerivAt
        x h2
      have h4 := h3.smul h1
      have h5 : HasFDerivAt (fun y => c y • w y) _ x := h4
      have hd' : ∀ i, derivCoord i φ x = c x • derivCoord i w x +
          (deriv η (N n * ‖w x‖ ^ 2) * N n * (2 * inner ℝ (w x) (derivCoord i w x))) • w x := by
        intro i
        rw [derivCoord, (hin x hx).fderiv_eq, h5.fderiv]
        simp only [add_apply, smul_apply,
          ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
          Function.comp_apply, hc, derivCoord, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
        ring_nf
      simp only [hR, hd', inner_add_right, real_inner_smul_right, Finset.sum_add_distrib,
        ← Finset.mul_sum, hP, hc]
      congr 1
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [setIntegral_congr_fun hΩm hpt,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_]
    · exact hzero
    · exact Finset.sum_eq_zero fun i _ => by
        rw [hdφz i x fun h => hx (hsupp h), inner_zero_right]
  set Z : Point d → ℝ := {x | w x ≠ 0}.indicator P with hZ
  have hlim : ∀ x, Tendsto (fun n => R n x) atTop (𝓝 (Z x)) := by
    intro x
    by_cases hx : w x = 0
    · have h1 : ∀ n, R n x = 0 := fun n => by
        simp [hR, hx, hη0 0 zero_le_one]
      have h2 : Z x = 0 := indicator_of_notMem (by simpa using hx) _
      simp [h1, h2]
    · have h2 : Z x = P x := indicator_of_mem hx _
      rw [h2]
      have hpos : 0 < ‖w x‖ ^ 2 := by positivity
      have hev : ∀ᶠ n : ℕ in atTop, 3 ≤ N n * ‖w x‖ ^ 2 := by
        have h : Tendsto (fun n => N n * ‖w x‖ ^ 2) atTop atTop := by
          refine Tendsto.atTop_mul_const hpos ?_
          exact (tendsto_pow_atTop two_ne_zero).comp
            (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
        exact h.eventually_ge_atTop 3
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      have h3 : deriv η (N n * ‖w x‖ ^ 2) = 0 := hη'0 _ fun h => by
        have := h.2
        linarith
      simp [hR, h3, hη1 _ (by linarith : (2 : ℝ) ≤ N n * ‖w x‖ ^ 2)]
  have hbound : ∀ n, ∀ x, ‖R n x‖ ≤ P x + 4 * Mη * Q x := by
    intro n x
    rw [hR]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hP0 x)]
      exact mul_le_of_le_one_left (hP0 x) (hηb _)
    by_cases hs : N n * ‖w x‖ ^ 2 ∈ Icc (1 : ℝ) 2
    swap
    · rw [hη'0 _ hs, zero_mul, zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) hMη0) (hQ0 x)
    have hsum : ‖∑ i, 2 * inner ℝ (w x) (derivCoord i w x) * inner ℝ (flux B w i x) (w x)‖ ≤
        2 * ‖w x‖ ^ 2 * Q x := by
      rw [hQ, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul, norm_mul, Real.norm_two]
      have h1 := norm_inner_le_norm (𝕜 := ℝ) (w x) (derivCoord i w x)
      have h2 := norm_inner_le_norm (𝕜 := ℝ) (flux B w i x) (w x)
      refine (mul_le_mul (mul_le_mul_of_nonneg_left h1 zero_le_two) h2 (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (hN0 n).le]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (hη' _) (hN0 n).le) hsum (norm_nonneg _)
      (mul_nonneg hMη0 (hN0 n).le)).trans ?_
    have h := mul_le_mul_of_nonneg_left hs.2 (mul_nonneg (mul_nonneg zero_le_two hMη0) (hQ0 x))
    refine le_of_eq_of_le ?_ (h.trans_eq (by ring))
    ring
  have hIb : IntegrableOn (fun x => P x + 4 * Mη * Q x) Ω.interior volume :=
    (((hPc.add (continuousOn_const.mul hQc)).mono hcU).integrableOn_compact hcl).mono_set
      subset_closure
  have hRm : ∀ n, AEStronglyMeasurable (R n) (volume.restrict Ω.interior) := by
    intro n
    refine ContinuousOn.aestronglyMeasurable ?_ hΩm
    have hwU : ContinuousOn w Ω.interior := hw.continuousOn.mono hΩU
    have hs : ContinuousOn (fun x => N n * ‖w x‖ ^ 2) Ω.interior :=
      continuousOn_const.mul (hwU.norm.pow 2)
    refine ((hηs.continuous.comp_continuousOn hs).mul (hPc.mono hΩU)).add
      ((((hηs.continuous_deriv (by simp)).comp_continuousOn hs).mul continuousOn_const).mul
        (continuousOn_finsetSum _ fun i _ => ?_))
    exact (continuousOn_const.mul (hwU.inner ((hdw i).continuousOn.mono hΩU))).mul
      (((hfl i).continuousOn.mono hΩU).inner hwU)
  have hZint : ∫ x in Ω.interior, Z x = 0 := by
    have h := tendsto_integral_of_dominated_convergence (μ := volume.restrict Ω.interior) _ hRm hIb
      (fun n => Eventually.of_forall (hbound n)) (Eventually.of_forall hlim)
    simp only [hint0] at h
    exact (tendsto_nhds_unique h tendsto_const_nhds)
  set V := Ω.interior ∩ w ⁻¹' {0}ᶜ with hV
  have hVo : IsOpen V :=
    (hw.continuousOn.mono hΩU).isOpen_inter_preimage hΩ isOpen_compl_singleton
  have hPV : EqOn P 0 V := by
    have hZ0 : ∀ x, 0 ≤ Z x := fun x => indicator_nonneg (fun y _ => hP0 y) x
    have hZi : IntegrableOn Z Ω.interior volume := by
      have hPi : IntegrableOn P Ω.interior volume :=
        ((hPc.mono hcU).integrableOn_compact hcl).mono_set subset_closure
      have h : Z =ᵐ[volume.restrict Ω.interior] fun x => V.indicator P x := by
        filter_upwards [ae_restrict_mem hΩm] with x hx
        by_cases h : w x = 0
        · rw [hZ, indicator_of_notMem (by simpa using h),
            indicator_of_notMem (fun hv : x ∈ V => hv.2 h)]
        · rw [hZ, indicator_of_mem (show x ∈ {x | w x ≠ 0} from h),
            indicator_of_mem (show x ∈ V from ⟨hx, h⟩)]
      exact (hPi.indicator hVo.measurableSet).congr h.symm
    have hae := (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hZ0) hZi).1 hZint
    have haeV : P =ᵐ[volume.restrict V] 0 := by
      have h := ae_restrict_of_ae_restrict_of_subset (show V ⊆ Ω.interior from inter_subset_left)
        hae
      filter_upwards [h, ae_restrict_mem hVo.measurableSet] with x hx hxV
      rwa [hZ, indicator_of_mem (show x ∈ {x | w x ≠ 0} from hxV.2)] at hx
    exact Measure.eqOn_open_of_ae_eq haeV hVo (hPc.mono (inter_subset_left.trans hΩU))
      continuousOn_const
  have hDV : ∀ x ∈ V, fderiv ℝ w x = 0 := by
    intro x hx
    have h1 := hPlow x
    rw [hPV hx, Pi.zero_apply] at h1
    have h2 : gradientNormSq (fun i α => derivCoord i w x α) = 0 := by
      refine le_antisymm ?_ (hgn _)
      by_contra h
      exact absurd h1 (not_le.2 (mul_pos hB.1 (not_le.1 h)))
    have h3 : ∀ i, derivCoord i w x = 0 := by
      intro i
      ext α
      unfold gradientNormSq at h2
      have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _).1 h2 i (Finset.mem_univ _)
      have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h4 α
        (Finset.mem_univ _)
      simpa using h5
    refine ContinuousLinearMap.coe_injective
      ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext fun i => ?_)
    simpa [derivCoord, basis] using h3 i
  intro x₁ hx₁
  by_contra hne
  have hx₁Ω : x₁ ∈ Ω.interior := by
    by_contra h
    exact hne (h0 x₁ (by rw [hΩ.frontier_eq]; exact ⟨hx₁, h⟩))
  set Lv := Ω.interior ∩ w ⁻¹' {w x₁} with hLv
  have hLo : IsOpen Lv := by
    refine Metric.isOpen_iff.2 fun z hz => ?_
    have hzV : z ∈ V := ⟨hz.1, by
      change w z ≠ 0
      rw [show w z = w x₁ from hz.2]; exact hne⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hVo z hzV
    refine ⟨r, hr, fun y hy => ⟨(hball hy).1, ?_⟩⟩
    have h := (convex_ball z r).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := w)
      (fun a ha => (hwd a (hΩU (hball ha).1)).differentiableWithinAt)
      (fun a ha => by
        rw [fderivWithin_of_isOpen isOpen_ball ha]
        exact hDV a (hball ha)) hy (mem_ball_self hr)
    exact h.trans hz.2
  have hLc : IsClosed Lv := by
    refine isClosed_of_closure_subset fun z hz => ?_
    have hzc : z ∈ closure Ω.interior := closure_mono inter_subset_left hz
    have hwz : w z = w x₁ := by
      have hcont : ContinuousAt w z := (hw.contDiffAt (hU.mem_nhds (hcU hzc))).continuousAt
      have : (𝓝[Lv] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz
      refine tendsto_nhds_unique (hcont.mono_left (nhdsWithin_le_nhds (s := Lv)))
        (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with y hy using hy.2.symm
    refine ⟨?_, hwz⟩
    by_contra h
    have hf : z ∈ frontier Ω.interior := by rw [hΩ.frontier_eq]; exact ⟨hzc, h⟩
    exact hne (hwz.symm.trans (h0 z hf))
  have huniv : Lv = univ := IsClopen.eq_univ ⟨hLc, hLo⟩ ⟨x₁, hx₁Ω, rfl⟩
  have : Nontrivial (Point d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  exact NormedSpace.unbounded_univ ℝ (Point d)
    (huniv ▸ Ω.bounded.subset (inter_subset_left : Lv ⊆ Ω.interior))

/-- Classical solvability of the Dirichlet problem. Expansion paper, (I). -/
public theorem _root_.BoundaryLayers.Expansion.DomainSolve.proof : Expansion.DomainSolve.Stmt := by
  intro d m Ω ell B hd hB hBs F h hF hh
  have hΩ := isOpen_interior Ω
  obtain ⟨U, hU, hcU, hBU, hFU, hhU⟩ := exists_common hBs hF hh
  have hΩU : Ω.interior ⊆ U := subset_closure.trans hcU
  set G : Field d m := F - ellipticOp B h with hG
  have hGs : SmoothNear (closure Ω.interior) G :=
    ⟨U, hU, hcU, hFU.sub (contDiffOn_ellipticOp hU hBU hhU)⟩
  obtain ⟨u₀, hu₀, he₀, h0⟩ := exists_solution Ω hd hB hBs hGs
  have huU : ContDiffOn ℝ ∞ (u₀ + h) U := hu₀.contDiffOn.add hhU
  have heq : EqOn (ellipticOp B (u₀ + h)) F Ω.interior := by
    intro x hx
    rw [ellipticOp_add hU hBU hu₀.contDiffOn hhU (hΩU hx), he₀ hx, hG, Pi.sub_apply,
      sub_add_cancel]
  have hbc : EqOn (u₀ + h) h Ω.boundary := by
    intro x hx
    rw [Pi.add_apply, h0 hx]
    simp
  refine ⟨u₀ + h, ⟨U, hU, hcU, huU⟩, heq, hbc, fun v hv hve hvb => ?_⟩
  obtain ⟨Uv, hUv, hcv, hvU⟩ := hv
  set U' := U ∩ Uv with hU'
  have hU'o : IsOpen U' := hU.inter hUv
  have hvU' : ContDiffOn ℝ ∞ v U' := hvU.mono inter_subset_right
  have huU' : ContDiffOn ℝ ∞ (u₀ + h) U' := huU.mono inter_subset_left
  have hBU' : ∀ i j α β, ContDiffOn ℝ ∞ (fun x => B x i j α β) U' := fun i j α β =>
    (hBU i j α β).mono inter_subset_left
  have hw : ContDiffOn ℝ ∞ (v - (u₀ + h)) U' := hvU'.sub huU'
  have hz := eqOn_zero Ω hd hB hU'o (subset_inter hcU hcv) hBU' hw (fun x hx => by
    have hxU : x ∈ U' := ⟨hΩU hx, hcv (subset_closure hx)⟩
    have h1 := ellipticOp_add hU'o hBU' hw huU' hxU
    rw [sub_add_cancel, hve hx, heq hx] at h1
    exact add_eq_right.1 h1.symm) (fun x hx => by
    rw [Pi.sub_apply, hvb hx, hbc hx, sub_self])
  intro x hx
  have := hz hx
  rw [Pi.sub_apply] at this
  exact sub_eq_zero.1 this

end BoundaryLayers.DomainElliptic
