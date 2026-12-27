/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Expansion.Domain
public import BoundaryLayers.Proofs.Expansion.Collar.CollarFacts
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Elementary facts on the distance to the boundary, gradients and `L²` norms used in Section 5
of the expansion paper. -/

open MeasureTheory Set Filter Metric
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.ExpBulk

variable {d m : ℕ} (Ω : SmoothDomain d)

/-! ### Distance to the boundary -/

public theorem mem_boundary_or_interior {x : Point d} (hx : x ∈ closure Ω.interior) :
    x ∈ Ω.interior ∨ x ∈ Ω.boundary := by
  by_cases h : x ∈ Ω.interior
  · exact Or.inl h
  · refine Or.inr ?_
    change x ∈ frontier Ω.interior
    rw [(Collar.isOpen_domain Ω).frontier_eq]
    exact ⟨hx, h⟩

public theorem boundary_subset_closure : Ω.boundary ⊆ closure Ω.interior :=
  frontier_subset_closure

public theorem isCompact_closure_interior : IsCompact (closure Ω.interior) :=
  Ω.bounded.isCompact_closure

public theorem dist_nonneg' (x : Point d) : 0 ≤ Ω.dist x := infDist_nonneg

public theorem dist_pos (hd : 1 ≤ d) {x : Point d} (hx : x ∈ Ω.interior) : 0 < Ω.dist x :=
  ((Collar.isCompact_boundary Ω).isClosed.notMem_iff_infDist_pos
    (Collar.nonempty_boundary Ω hd)).1 fun h => Collar.notMem_interior_of_mem_boundary h hx

public theorem dist_of_mem_boundary {p : Point d} (hp : p ∈ Ω.boundary) : Ω.dist p = 0 :=
  infDist_zero_of_mem hp

public theorem dist_le_dist {x p : Point d} (hp : p ∈ Ω.boundary) : Ω.dist x ≤ Dist.dist x p :=
  infDist_le_dist_of_mem hp

public theorem dist_le_add (x y : Point d) : Ω.dist x ≤ Ω.dist y + Dist.dist x y :=
  infDist_le_infDist_add_dist

public theorem continuous_dist : Continuous Ω.dist := continuous_infDist_pt _

public theorem exists_nearest (hd : 1 ≤ d) (x : Point d) :
    ∃ p ∈ Ω.boundary, Dist.dist x p = Ω.dist x := by
  obtain ⟨p, hp, h⟩ := Collar.exists_nearest (Collar.nonempty_boundary Ω hd) x
  exact ⟨p, hp, h.symm⟩

public theorem ball_subset {x : Point d} (hx : x ∈ Ω.interior) :
    ball x (Ω.dist x) ⊆ Ω.interior := by
  intro y hy
  have hr : 0 < Ω.dist x := lt_of_le_of_lt dist_nonneg (mem_ball.1 hy)
  refine (convex_ball x (Ω.dist x)).isPreconnected.subset_left_of_subset_union
    (Collar.isOpen_domain Ω) (isClosed_closure (s := Ω.interior)).isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) ?_ ⟨x, mem_ball_self hr, hx⟩ hy
  intro z hz
  by_cases h : z ∈ closure Ω.interior
  · rcases mem_boundary_or_interior Ω h with h' | h'
    · exact Or.inl h'
    · exfalso
      have h1 := dist_le_dist Ω (x := x) h'
      rw [dist_comm] at h1
      exact absurd (mem_ball.1 hz) (not_lt.2 h1)
  · exact Or.inr h

public theorem closedBall_subset (hd : 1 ≤ d) {x : Point d} (hx : x ∈ Ω.interior) :
    closedBall x (Ω.dist x) ⊆ closure Ω.interior := by
  rw [← closure_ball x (dist_pos Ω hd hx).ne']
  exact closure_mono (ball_subset Ω hx)

/-! ### Smooth functions near the closure -/

public theorem differentiableAt_of_smoothNear {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {S : Set (Point d)} {f : Point d → F} (hf : SmoothNear S f) {x : Point d}
    (hx : x ∈ S) : DifferentiableAt ℝ f x := by
  obtain ⟨U, hU, hSU, h⟩ := hf
  exact (h.contDiffAt (hU.mem_nhds (hSU hx))).differentiableAt (by simp)

public theorem continuousOn_of_smoothNear {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {S : Set (Point d)} {f : Point d → F} (hf : SmoothNear S f) :
    ContinuousOn f S :=
  fun _ hx => (differentiableAt_of_smoothNear hf hx).continuousAt.continuousWithinAt

public theorem continuousOn_fderiv_of_smoothNear {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {S : Set (Point d)} {f : Point d → F} (hf : SmoothNear S f) :
    ContinuousOn (fderiv ℝ f) S := by
  obtain ⟨U, hU, hSU, h⟩ := hf
  exact (h.continuousOn_fderiv_of_isOpen hU (by simp)).mono hSU

public theorem smoothNear_mono {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S T : Set (Point d)} {f : Point d → F} (hf : SmoothNear S f) (h : T ⊆ S) :
    SmoothNear T f := by
  obtain ⟨U, hU, hSU, hf⟩ := hf
  exact ⟨U, hU, h.trans hSU, hf⟩

/-- A function which vanishes on the boundary is bounded by the distance times a bound of its
derivative near the nearest boundary point. -/
public theorem norm_le_mul_dist (hd : 1 ≤ d) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Point d → F} (hf : SmoothNear (closure Ω.interior) f)
    (h0 : ∀ p ∈ Ω.boundary, f p = 0) {y : Point d} (hy : y ∈ closure Ω.interior) {G : ℝ}
    (hG : ∀ z ∈ closure Ω.interior, z ∈ closedBall y (Ω.dist y) → ‖fderiv ℝ f z‖ ≤ G) :
    ‖f y‖ ≤ G * Ω.dist y := by
  rcases mem_boundary_or_interior Ω hy with hyi | hyb
  · obtain ⟨p, hp, hpd⟩ := exists_nearest Ω hd y
    have hsub := closedBall_subset Ω hd hyi
    have h := (convex_closedBall y (Ω.dist y)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := f) (C := G) (x := p) (y := y)
      (fun z hz => differentiableAt_of_smoothNear hf (hsub hz))
      (fun z hz => hG z (hsub hz) hz)
      (by rw [mem_closedBall, dist_comm, hpd]) (mem_closedBall_self (dist_nonneg' Ω y))
    rwa [h0 p hp, sub_zero, ← dist_eq_norm, hpd] at h
  · rw [h0 y hyb, dist_of_mem_boundary Ω hyb]
    simp

/-! ### Gradients -/

public theorem abs_coord_le {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) (i : ι) :
    |v i| ≤ ‖v‖ := by
  simpa using PiLp.norm_apply_le v i

public theorem norm_le_sum_abs {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) :
    ‖v‖ ≤ ∑ i, |v i| := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  simp only [Real.norm_eq_abs]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _

public theorem norm_basis (i : Fin d) : ‖basis i‖ = 1 := by
  simp [basis]

public theorem gradVec_apply (u : Field d m) (x : Point d) (i : Fin d) (α : Fin m) :
    gradVec u x (i, α) = fderiv ℝ u x (basis i) α := rfl

public theorem norm_gradVec_le (u : Field d m) (x : Point d) :
    ‖gradVec u x‖ ≤ (d * m : ℝ) * ‖fderiv ℝ u x‖ := by
  refine (norm_le_sum_abs _).trans ?_
  have h : ∀ k : Fin d × Fin m, |gradVec u x k| ≤ ‖fderiv ℝ u x‖ := by
    rintro ⟨i, α⟩
    rw [gradVec_apply]
    refine (abs_coord_le _ α).trans ?_
    simpa [norm_basis] using (fderiv ℝ u x).le_opNorm (basis i)
  refine (Finset.sum_le_sum fun k _ => h k).trans ?_
  simp

public theorem norm_fderiv_basis_le (u : Field d m) (x : Point d) (i : Fin d) :
    ‖fderiv ℝ u x (basis i)‖ ≤ (m : ℝ) * ‖gradVec u x‖ := by
  refine (norm_le_sum_abs _).trans ?_
  have h : ∀ α : Fin m, |fderiv ℝ u x (basis i) α| ≤ ‖gradVec u x‖ := fun α => by
    rw [← gradVec_apply]
    exact abs_coord_le _ _
  refine (Finset.sum_le_sum fun k _ => h k).trans ?_
  simp

public theorem norm_fderiv_le (u : Field d m) (x : Point d) :
    ‖fderiv ℝ u x‖ ≤ (d * m : ℝ) * ‖gradVec u x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hv : v = ∑ i, v i • basis i := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v]
    simp [basis]
  have h1 : fderiv ℝ u x v = ∑ i, v i • fderiv ℝ u x (basis i) := by
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul]
  rw [h1]
  refine (norm_sum_le _ _).trans ?_
  have h2 : ∀ i : Fin d, ‖v i • fderiv ℝ u x (basis i)‖ ≤ ‖v‖ * ((m : ℝ) * ‖gradVec u x‖) := by
    intro i
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (abs_coord_le v i) (norm_fderiv_basis_le u x i) (norm_nonneg _)
      (norm_nonneg _)
  refine (Finset.sum_le_sum fun i _ => h2 i).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

public theorem continuousOn_gradVec {S : Set (Point d)} {u : Field d m} (hu : SmoothNear S u) :
    ContinuousOn (gradVec u) S := by
  have h := continuousOn_fderiv_of_smoothNear hu
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun k => ?_)
  exact (EuclideanSpace.proj k.2 : Value m →L[ℝ] ℝ).continuous.comp_continuousOn
    (h.clm_apply continuousOn_const)

/-! ### `L²` norms -/

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

public theorem normLp_two {μ : Measure (Point d)} {f : Point d → E}
    (hf : AEStronglyMeasurable f μ) : normLp 2 μ f = √(∫ x, ‖f x‖ ^ 2 ∂μ) := by
  have h2 : exponent 2 = 2 := by simp [exponent]
  rw [normLp, h2, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf,
    Real.sqrt_eq_rpow]
  norm_num

public theorem normLp_nonneg' {μ : Measure (Point d)} (f : Point d → E) : 0 ≤ normLp 2 μ f :=
  lpNorm_nonneg

public theorem normLp_sq {μ : Measure (Point d)} {f : Point d → E}
    (hf : AEStronglyMeasurable f μ) : normLp 2 μ f ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [normLp_two hf, Real.sq_sqrt (integral_nonneg fun _ => by positivity)]

public theorem memLp_of_continuousOn {K S : Set (Point d)} (hK : IsCompact K) (hS : S ⊆ K)
    (hSm : MeasurableSet S) {f : Point d → E} (hf : ContinuousOn f K) :
    MemLp f (exponent 2) (volume.restrict S) := by
  have : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono hS))
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf
  refine MemLp.of_bound ((hf.mono hS).aestronglyMeasurable hSm) M ?_
  filter_upwards [ae_restrict_mem hSm] with x hx using hM x (hS hx)

public theorem integrable_sq {μ : Measure (Point d)} {f : Point d → E}
    (hf : MemLp f (exponent 2) μ) : Integrable (fun x => ‖f x‖ ^ 2) μ := by
  have h2 : exponent 2 = 2 := by simp [exponent]
  exact (h2 ▸ hf).integrable_norm_pow (by norm_num)

public theorem integral_mul_le {μ : Measure (Point d)} {f : Point d → E} {g : Point d → F}
    (hf : MemLp f (exponent 2) μ) (hg : MemLp g (exponent 2) μ) :
    ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ normLp 2 μ f * normLp 2 μ g := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (p := 2) (q := 2)
    (f := fun x => ‖f x‖) (g := fun x => ‖g x‖) Real.HolderConjugate.two_two
    (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun _ => norm_nonneg _)
    hf.norm hg.norm
  rw [normLp_two hf.aestronglyMeasurable, normLp_two hg.aestronglyMeasurable, Real.sqrt_eq_rpow,
    Real.sqrt_eq_rpow]
  simpa only [Real.rpow_two] using h

public theorem normLp_le_of_sq_le {μ : Measure (Point d)} {f : Point d → E}
    (hf : AEStronglyMeasurable f μ) {c : ℝ} (hc : 0 ≤ c) (h : ∫ x, ‖f x‖ ^ 2 ∂μ ≤ c ^ 2) :
    normLp 2 μ f ≤ c := by
  rw [normLp_two hf]
  exact Real.sqrt_le_iff.2 ⟨hc, h⟩

public theorem normLp_mono {μ ν : Measure (Point d)} {f : Point d → E} (h : μ ≤ ν)
    (hf : MemLp f (exponent 2) ν) : normLp 2 μ f ≤ normLp 2 ν f := by
  rw [normLp_two hf.aestronglyMeasurable, normLp_two (hf.mono_measure h).aestronglyMeasurable]
  exact Real.sqrt_le_sqrt (integral_mono_measure h
    (Eventually.of_forall fun _ => by positivity) (integrable_sq hf))

/-- A bounded function on a set of finite measure. -/
public theorem normLp_le_of_bound {S : Set (Point d)} (hS : volume S ≠ (⊤ : ℝ≥0∞))
    (hSm : MeasurableSet S)
    {f : Point d → E} (hf : AEStronglyMeasurable f (volume.restrict S)) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∈ S, ‖f x‖ ≤ c) :
    normLp 2 (volume.restrict S) f ≤ c * √(volume.real S) := by
  refine normLp_le_of_sq_le hf (by positivity) ?_
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hS
  have h1 : ∫ x in S, ‖f x‖ ^ 2 ≤ ∫ _ in S, c ^ 2 := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity)
      (integrable_const _) ?_
    filter_upwards [ae_restrict_mem hSm] with x hx
    exact pow_le_pow_left₀ (norm_nonneg _) (h x hx) 2
  rw [setIntegral_const, smul_eq_mul] at h1
  rw [mul_pow, Real.sq_sqrt measureReal_nonneg, mul_comm]
  exact h1

/-- The volume of a ball in terms of the unit ball. -/
public theorem volume_real_ball (hd : 1 ≤ d) (x : Point d) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball x r) = r ^ d * volume.real (ball (0 : Point d) 1) := by
  have : Nontrivial (Point d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  rw [measureReal_def, measureReal_def,
    Measure.addHaar_ball (volume : Measure (Point d)) x hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

end BoundaryLayers.ExpBulk
