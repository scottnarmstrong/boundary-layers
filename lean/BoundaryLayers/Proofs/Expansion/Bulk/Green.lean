/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.Bulk.Basic
public import BoundaryLayers.Proofs.Expansion.Collar.Main
public import BoundaryLayers.Proofs.Expansion.DomainGeometry.Strip
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! A cut-off function of the distance to the boundary and integration by parts in a smooth bounded
domain, without surface measure. Expansion paper, Section 5. -/

open MeasureTheory Set Filter Metric
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.ExpBulk

variable {d m : ℕ} (Ω : SmoothDomain d)

/-! ### Volume of strips -/

/-- The points of the domain at distance less than `t` from the boundary. -/
@[expose] public def strip (t : ℝ) : Set (Point d) := {y | y ∈ Ω.interior ∧ Ω.dist y < t}

public theorem measurableSet_strip (t : ℝ) : MeasurableSet (strip Ω t) :=
  (Collar.isOpen_domain Ω).measurableSet.inter
    (measurableSet_lt (continuous_dist Ω).measurable measurable_const)

public theorem volume_interior_ne_top : volume Ω.interior ≠ (⊤ : ℝ≥0∞) :=
  Ω.bounded.measure_lt_top.ne

public theorem exists_strip_volume (hd : 2 ≤ d) :
    ∃ K > 0, ∀ t : ℝ, 0 < t → volume.real (strip Ω t) ≤ K * t := by
  obtain ⟨C, hC, h⟩ := Expansion.StripVolume.proof Ω hd
  obtain ⟨x, hx⟩ := Ω.nonempty
  obtain ⟨R, hR⟩ := Ω.bounded.subset_ball x
  have hR0 : 0 < R := by
    have := hR hx
    rwa [mem_ball, dist_self] at this
  refine ⟨C * R ^ (d - 1), by positivity, fun t ht => ?_⟩
  have h1 : strip Ω t ⊆ {y ∈ Ω.interior ∩ ball x R | Ω.dist y < t} :=
    fun y hy => ⟨⟨hy.1, hR hy.1⟩, hy.2⟩
  have h2 := (measure_mono h1).trans (h x R t hR0 ht)
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h2).trans (le_of_eq ?_)
  ring

/-- A function supported in a strip and bounded there has a small integral. -/
public theorem norm_setIntegral_le_strip {t c : ℝ} {f : Point d → ℝ}
    (h : ∀ y ∈ Ω.interior, |f y| ≤ (strip Ω t).indicator (fun _ => c) y) :
    |∫ y in Ω.interior, f y| ≤ c * volume.real (strip Ω t) := by
  have : IsFiniteMeasure (volume.restrict Ω.interior) :=
    isFiniteMeasure_restrict.2 (volume_interior_ne_top Ω)
  have hint : Integrable ((strip Ω t).indicator fun _ => c) (volume.restrict Ω.interior) :=
    (integrable_const c).indicator (measurableSet_strip Ω t)
  have h1 := norm_integral_le_of_norm_le (f := f) hint (by
    filter_upwards [ae_restrict_mem (Collar.isOpen_domain Ω).measurableSet] with y hy
    exact h y hy)
  rw [integral_indicator_const c (measurableSet_strip Ω t), measureReal_restrict_apply
    (measurableSet_strip Ω t), inter_eq_self_of_subset_left (fun y hy => hy.1), smul_eq_mul,
    mul_comm] at h1
  exact h1

/-! ### The cut-off -/

/-- The cut-off: zero within distance `s` of the complement, one beyond `2 s`. -/
@[expose] public def cut (s : ℝ) (y : Point d) : ℝ :=
  Real.smoothTransition (infDist y Ω.interiorᶜ / s - 1)

public theorem exists_lipschitz_smoothTransition :
    ∃ L : NNReal, LipschitzWith L Real.smoothTransition := by
  have hc : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hd : Continuous (deriv Real.smoothTransition) := hc.continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hd.continuousOn
  refine ⟨M.toNNReal, lipschitzWith_of_nnnorm_deriv_le (hc.differentiable (by simp)) fun t => ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnnorm]
  refine le_trans ?_ (Real.le_coe_toNNReal M)
  by_cases ht : t ∈ Icc (-1 : ℝ) 2
  · exact hM t ht
  have h0 : (0 : ℝ) ≤ M := (norm_nonneg _).trans (hM 0 (by norm_num))
  have key : deriv Real.smoothTransition t = 0 := by
    rcases not_and_or.1 ht with h | h
    · have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds (show t < 0 by linarith [not_le.1 h])] with z hz
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hz)
      rw [he.deriv_eq, deriv_const]
    · have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds (show 1 < t by linarith [not_le.1 h])] with z hz
        exact Real.smoothTransition.one_of_one_le (le_of_lt hz)
      rw [he.deriv_eq, deriv_const]
  rw [key, norm_zero]
  exact h0

public theorem cut_nonneg (s : ℝ) (y : Point d) : 0 ≤ cut Ω s y := Real.smoothTransition.nonneg _

public theorem cut_le_one (s : ℝ) (y : Point d) : cut Ω s y ≤ 1 := Real.smoothTransition.le_one _

public theorem infDist_compl_of_mem (hd : 1 ≤ d) {y : Point d} (hy : y ∈ Ω.interior) :
    infDist y Ω.interiorᶜ = Ω.dist y := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp, h⟩ := exists_nearest Ω hd y
    rw [← h]
    exact infDist_le_dist_of_mem (Collar.notMem_interior_of_mem_boundary hp)
  · obtain ⟨p, hp⟩ := Collar.nonempty_boundary Ω hd
    have hne : Ω.interiorᶜ.Nonempty := ⟨p, Collar.notMem_interior_of_mem_boundary hp⟩
    refine (le_infDist hne).2 fun z hz => ?_
    by_contra h
    exact hz (ball_subset Ω hy (by rw [mem_ball']; exact not_le.1 h))

private theorem cut_eq_zero {s : ℝ} (hs : 0 < s) {y : Point d} (h : infDist y Ω.interiorᶜ ≤ s) :
    cut Ω s y = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  rw [sub_nonpos, div_le_one hs]
  exact h

public theorem cut_eq_one (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) {y : Point d} (hy : y ∈ Ω.interior)
    (h : 2 * s ≤ Ω.dist y) : cut Ω s y = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [infDist_compl_of_mem Ω hd hy, le_sub_iff_add_le, le_div_iff₀ hs]
  linarith

private theorem cut_eventually_zero {s : ℝ} (hs : 0 < s) {y : Point d} (hy : y ∉ Ω.interior) :
    cut Ω s =ᶠ[𝓝 y] fun _ => 0 := by
  filter_upwards [ball_mem_nhds y hs] with z hz
  exact cut_eq_zero Ω hs ((infDist_le_dist_of_mem (show y ∈ Ω.interiorᶜ from hy)).trans
    (le_of_lt hz))

private theorem cut_eventually_one (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) {y : Point d}
    (hy : y ∈ Ω.interior) (h : 2 * s < Ω.dist y) : cut Ω s =ᶠ[𝓝 y] fun _ => 1 := by
  filter_upwards [(Collar.isOpen_domain Ω).mem_nhds hy,
    (isOpen_lt continuous_const (continuous_dist Ω)).mem_nhds h] with z hz hz'
  exact cut_eq_one Ω hd hs hz (le_of_lt hz')

public theorem contDiff_cut (col : Collar Ω) (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s)
    (hsr : s < col.radius) : ContDiff ℝ ∞ (cut Ω s) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : y ∈ Ω.interior
  swap
  · exact contDiffAt_const.congr_of_eventuallyEq (cut_eventually_zero Ω hs hy)
  by_cases h : Ω.dist y < 2 * col.radius
  swap
  · refine contDiffAt_const.congr_of_eventuallyEq
      (cut_eventually_one Ω hd hs hy ?_)
    linarith [not_lt.1 h]
  have hth : y ∈ thickening (2 * col.radius) Ω.boundary :=
    (mem_thickening_iff_infDist_lt (Collar.nonempty_boundary Ω hd)).2 h
  have he : cut Ω s =ᶠ[𝓝 y] fun z => Real.smoothTransition (col.depth z / s - 1) := by
    filter_upwards [(Collar.isOpen_domain Ω).mem_nhds hy, isOpen_thickening.mem_nhds hth]
      with z hz hz'
    rw [cut, infDist_compl_of_mem Ω hd hz, col.dist_eq_depth hz' (subset_closure hz)]
  refine ContDiffAt.congr_of_eventuallyEq ?_ he
  exact Real.smoothTransition.contDiffAt.comp y
    (((col.contDiffAt_depth hth).div_const s).sub contDiffAt_const)

public theorem tsupport_cut_subset {s : ℝ} (hs : 0 < s) : tsupport (cut Ω s) ⊆ Ω.interior := by
  have h : tsupport (cut Ω s) ⊆ {y | s ≤ infDist y Ω.interiorᶜ} := by
    refine closure_minimal (fun y hy => ?_)
      (isClosed_le continuous_const (continuous_infDist_pt _))
    by_contra h
    exact hy (cut_eq_zero Ω hs (le_of_lt (not_le.1 h)))
  intro y hy
  by_contra h'
  have h1 : s ≤ infDist y Ω.interiorᶜ := h hy
  rw [infDist_zero_of_mem (show y ∈ Ω.interiorᶜ from h')] at h1
  linarith

public theorem hasCompactSupport_cut {s : ℝ} (hs : 0 < s) : HasCompactSupport (cut Ω s) :=
  (isCompact_closure_interior Ω).of_isClosed_subset (isClosed_tsupport _)
    ((tsupport_cut_subset Ω hs).trans subset_closure)

public theorem exists_fderiv_cut (hd : 1 ≤ d) :
    ∃ L ≥ 0, ∀ s : ℝ, 0 < s → ∀ y : Point d, ‖fderiv ℝ (cut Ω s) y‖ ≤ L / s ∧
      (fderiv ℝ (cut Ω s) y ≠ 0 → y ∈ Ω.interior ∧ Ω.dist y ≤ 2 * s) := by
  obtain ⟨L, hL⟩ := exists_lipschitz_smoothTransition
  refine ⟨L, L.coe_nonneg, fun s hs y => ⟨?_, fun h => ?_⟩⟩
  · have h0 : (0 : ℝ) ≤ L / s := div_nonneg L.coe_nonneg hs.le
    have hlip : LipschitzWith (Real.toNNReal (L / s)) (cut Ω s) := by
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      rw [Real.coe_toNNReal _ h0]
      refine (hL.dist_le_mul _ _).trans ?_
      rw [dist_sub_right, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hs, div_mul_eq_mul_div,
        mul_div_assoc]
      have := (lipschitz_infDist_pt Ω.interiorᶜ).dist_le_mul a b
      rw [Real.dist_eq, NNReal.coe_one, one_mul] at this
      gcongr
    have h1 := norm_fderiv_le_of_lipschitz ℝ (x₀ := y) hlip
    rwa [Real.coe_toNNReal _ h0] at h1
  · have hy : y ∈ Ω.interior := by
      by_contra hy
      exact h (by rw [(cut_eventually_zero Ω hs hy).fderiv_eq, fderiv_const_apply])
    refine ⟨hy, le_of_not_gt fun h2 => h ?_⟩
    rw [(cut_eventually_one Ω hd hs hy h2).fderiv_eq, fderiv_const_apply]

/-! ### The flux of a constant tensor -/

/-- The adjoint of a constant tensor. -/
@[expose] public def adj (B : Tensor d m) : Tensor d m := fun i j => (B j i).transpose

/-- The bilinear form `∑ ∂ᵢ w · (B ∇u)ᵢ`. -/
@[expose] public def pair (B : Tensor d m) (w u : Field d m) (y : Point d) : ℝ :=
  ∑ i, inner ℝ (fderiv ℝ w y (basis i)) (flux (fun _ => B) u i y)

private theorem inner_value (a b : Value m) : inner ℝ a b = ∑ α, a α * b α := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun α _ => by simp [mul_comm]

private theorem pair_eq_sum (B : Tensor d m) (w u : Field d m) (y : Point d) :
    pair B w u y = energyForm (fun _ => B) y (fun i α => fderiv ℝ u y (basis i) α) +
      ∑ i, ∑ j, ∑ α, ∑ β, (fderiv ℝ w y (basis i) α - fderiv ℝ u y (basis i) α) *
        B i j α β * fderiv ℝ u y (basis j) β := by
  unfold pair energyForm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_value]
  have h : ∀ α : Fin m, flux (fun _ => B) u i y α =
      ∑ j, ∑ β, B i j α β * fderiv ℝ u y (basis j) β := fun α => rfl
  simp only [h, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun β _ => by ring

public theorem ell_mul_le_pair {ell : ℝ} {B : Tensor d m} (hB : Elliptic ell fun _ => B)
    (u : Field d m) (y : Point d) : ell * ‖gradVec u y‖ ^ 2 ≤ pair B u u y := by
  have h := (hB.2 y fun i α => fderiv ℝ u y (basis i) α).1
  have h1 : gradientNormSq (fun i α => fderiv ℝ u y (basis i) α) = ‖gradVec u y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, gradientNormSq, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => by
      rw [gradVec_apply, Real.norm_eq_abs, sq_abs]
  rw [h1] at h
  rw [pair_eq_sum]
  simpa using h

private theorem pair_expand (B : Tensor d m) (w u : Field d m) (y : Point d) :
    pair B w u y = ∑ i, ∑ α, ∑ j, ∑ β, fderiv ℝ w y (basis i) α *
      (B i j α β * fderiv ℝ u y (basis j) β) := by
  unfold pair
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_value]
  have h : ∀ α : Fin m, flux (fun _ => B) u i y α =
      ∑ j, ∑ β, B i j α β * fderiv ℝ u y (basis j) β := fun α => rfl
  simp only [h, Finset.mul_sum]

public theorem pair_adj (B : Tensor d m) (w u : Field d m) (y : Point d) :
    pair (adj B) w u y = pair B u w y := by
  rw [pair_expand, pair_expand]
  have h : ∀ (f : Fin d → Fin m → Fin d → Fin m → ℝ),
      (∑ i, ∑ α, ∑ j, ∑ β, f i α j β) = ∑ j, ∑ β, ∑ i, ∑ α, f i α j β := by
    intro f
    simp only [← Fintype.sum_prod_type' (f := fun j β => f _ _ j β),
      ← Fintype.sum_prod_type' (f := fun i α => ∑ x : Fin d × Fin m, f i α x.1 x.2),
      ← Fintype.sum_prod_type' (f := fun i α => f i α _ _),
      ← Fintype.sum_prod_type' (f := fun j β => ∑ x : Fin d × Fin m, f x.1 x.2 j β)]
    exact Finset.sum_comm
  rw [h]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => ?_
  simp only [adj, Matrix.transpose_apply]
  ring

public theorem elliptic_adj {ell : ℝ} {B : Tensor d m} (hB : Elliptic ell fun _ => B) :
    Elliptic ell fun _ => adj B := by
  refine ⟨hB.1, fun y ξ => ?_⟩
  have h : energyForm (fun _ => adj B) y ξ = energyForm (fun _ => B) y ξ := by
    unfold energyForm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
    simp only [adj, Matrix.transpose_apply]
    ring
  rw [h]
  exact hB.2 y ξ

public theorem norm_flux_le {M : ℝ} (hM : 0 ≤ M) {B : Tensor d m}
    (hB : ∀ i j α β, |B i j α β| ≤ M) (u : Field d m) (i : Fin d) (y : Point d) :
    ‖flux (fun _ => B) u i y‖ ≤ (d * m * m * M : ℝ) * ‖gradVec u y‖ := by
  refine (norm_le_sum_abs _).trans ?_
  have h : ∀ α : Fin m, |flux (fun _ => B) u i y α| ≤
      ∑ _j : Fin d, ∑ _β : Fin m, M * ‖gradVec u y‖ := by
    intro α
    change |∑ j, ∑ β, B i j α β * fderiv ℝ u y (basis j) β| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ => ?_)
    rw [abs_mul, ← gradVec_apply]
    exact mul_le_mul (hB i j α β) (abs_coord_le _ _) (abs_nonneg _) hM
  refine (Finset.sum_le_sum fun α _ => h α).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

public theorem smoothNear_flux {S : Set (Point d)} (B : Tensor d m) {u : Field d m}
    (hu : SmoothNear S u) (i : Fin d) : SmoothNear S (flux (fun _ => B) u i) := by
  obtain ⟨U, hU, hSU, h⟩ := hu
  refine ⟨U, hU, hSU, ?_⟩
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ u) U := h.fderiv_of_isOpen hU (by simp)
  refine contDiffOn_piLp' _ fun α => ?_
  change ContDiffOn ℝ ∞ (fun y => ∑ j, ∑ β, B i j α β * fderiv ℝ u y (basis j) β) U
  refine ContDiffOn.sum fun j _ => ContDiffOn.sum fun β _ => contDiffOn_const.mul ?_
  exact contDiffOn_piLp_apply _ |>.comp (h1.clm_apply contDiffOn_const) (mapsTo_univ _ _)

public theorem continuousOn_ellipticOp {S : Set (Point d)} (B : Tensor d m) {u : Field d m}
    (hu : SmoothNear S u) : ContinuousOn (ellipticOp (fun _ => B) u) S := by
  unfold ellipticOp derivCoord
  refine (continuousOn_finsetSum _ fun i _ => ?_).neg
  exact (continuousOn_fderiv_of_smoothNear (smoothNear_flux B hu i)).clm_apply continuousOn_const

public theorem continuousOn_pair {S : Set (Point d)} (B : Tensor d m) {w u : Field d m}
    (hw : SmoothNear S w) (hu : SmoothNear S u) : ContinuousOn (pair B w u) S := by
  unfold pair
  refine continuousOn_finsetSum _ fun i _ => ?_
  exact ((continuousOn_fderiv_of_smoothNear hw).clm_apply continuousOn_const).inner
    (continuousOn_of_smoothNear (smoothNear_flux B hu i))

/-! ### Integration by parts -/

private theorem integrable_of_tsupport {E : Type*} [NormedAddCommGroup E] {K : Set (Point d)}
    (hK : IsCompact K) {g : Point d → E} (hg : ContinuousOn g K) (h0 : ∀ y ∉ K, g y = 0) :
    Integrable g :=
  (hg.integrableOn_compact hK).integrable_of_forall_notMem_eq_zero h0

/-- One component of the divergence theorem for a product with compact support in the domain. -/
private theorem parts {χ : Point d → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ Ω.interior) {w F : Field d m} (hw : SmoothNear (closure Ω.interior) w)
    (hF : SmoothNear (closure Ω.interior) F) (v : Point d) :
    Integrable (fun y => inner ℝ (χ y • w y) (fderiv ℝ F y v)) ∧
    Integrable (fun y => inner ℝ (fderiv ℝ (fun z => χ z • w z) y v) (F y)) ∧
    (∫ y, inner ℝ (χ y • w y) (fderiv ℝ F y v)) =
      -∫ y, inner ℝ (fderiv ℝ (fun z => χ z • w z) y v) (F y) := by
  set f : Field d m := fun z => χ z • w z with hf
  have hK : IsCompact (tsupport χ) := hχc
  have hKc : tsupport χ ⊆ closure Ω.interior := hχs.trans subset_closure
  have hfs : tsupport f ⊆ tsupport χ := tsupport_smul_subset_left χ w
  have hfd : ∀ y, DifferentiableAt ℝ f y := by
    intro y
    by_cases hy : y ∈ tsupport χ
    · exact (hχ.contDiffAt.differentiableAt (by simp)).smul
        (differentiableAt_of_smoothNear hw (hKc hy))
    · have : f =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
        simp [hf, hz]
      exact (differentiableAt_const (0 : Value m)).congr_of_eventuallyEq this
  have hfK : ContinuousOn f (tsupport χ) := fun y _ => (hfd y).continuousAt.continuousWithinAt
  have hdf : ContinuousOn (fun y => fderiv ℝ f y v) (tsupport χ) := by
    have h2 : ContinuousOn (fun y => χ y • fderiv ℝ w y v + fderiv ℝ χ y v • w y)
        (tsupport χ) := by
      refine (hχ.continuous.continuousOn.smul
        (((continuousOn_fderiv_of_smoothNear hw).mono hKc).clm_apply continuousOn_const)).add ?_
      exact ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn.smul
        ((continuousOn_of_smoothNear hw).mono hKc)
    refine h2.congr fun y hy => ?_
    rw [hf, fderiv_fun_smul (hχ.contDiffAt.differentiableAt (by simp))
      (differentiableAt_of_smoothNear hw (hKc hy))]
    rfl
  have hf0 : ∀ y ∉ tsupport χ, f y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => hy (hfs h)
  have hdf0 : ∀ y ∉ tsupport χ, fderiv ℝ f y v = 0 := fun y hy => by
    rw [fderiv_of_notMem_tsupport ℝ fun h => hy (hfs h)]
    rfl
  have hFK : ContinuousOn F (tsupport χ) := (continuousOn_of_smoothNear hF).mono hKc
  have hdF : ContinuousOn (fun y => fderiv ℝ F y v) (tsupport χ) :=
    ((continuousOn_fderiv_of_smoothNear hF).mono hKc).clm_apply continuousOn_const
  have i1 : Integrable (fun y => inner ℝ (f y) (fderiv ℝ F y v)) :=
    integrable_of_tsupport hK (hfK.inner hdF) fun y hy => by rw [hf0 y hy, inner_zero_left]
  have i2 : Integrable (fun y => inner ℝ (fderiv ℝ f y v) (F y)) :=
    integrable_of_tsupport hK (hdf.inner hFK) fun y hy => by rw [hdf0 y hy, inner_zero_left]
  have i3 : Integrable (fun y => inner ℝ (f y) (F y)) :=
    integrable_of_tsupport hK (hfK.inner hFK) fun y hy => by rw [hf0 y hy, inner_zero_left]
  refine ⟨i1, i2, ?_⟩
  exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable (μ := volume) (B := innerSL ℝ)
    (f := f) (g := F) (v := v) i2 i1 i3 (fun y _ => hfd y)
    (fun y hy => differentiableAt_of_smoothNear hF (hKc (hfs hy)))

/-- Integration by parts against `χ w`, with `χ` compactly supported in the domain. -/
public theorem green_cut {χ : Point d → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ Ω.interior) (B : Tensor d m) {w u : Field d m}
    (hw : SmoothNear (closure Ω.interior) w) (hu : SmoothNear (closure Ω.interior) u) :
    (∫ y in Ω.interior, χ y * inner ℝ (w y) (ellipticOp (fun _ => B) u y)) =
      ∫ y in Ω.interior, (χ y * pair B w u y +
        ∑ i, fderiv ℝ χ y (basis i) * inner ℝ (w y) (flux (fun _ => B) u i y)) := by
  have hzero : ∀ y ∉ Ω.interior, χ y = 0 ∧ fderiv ℝ χ y = 0 := fun y hy =>
    ⟨image_eq_zero_of_notMem_tsupport fun h => hy (hχs h),
      fderiv_of_notMem_tsupport ℝ fun h => hy (hχs h)⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      rw [(hzero y hy).1, zero_mul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      simp [(hzero y hy).1, (hzero y hy).2])]
  have h := fun i : Fin d => parts Ω hχ hχc hχs hw (smoothNear_flux B hu i) (basis i)
  have h1 : (fun y => χ y * inner ℝ (w y) (ellipticOp (fun _ => B) u y)) =
      fun y => -∑ i, inner ℝ (χ y • w y) (fderiv ℝ (flux (fun _ => B) u i) y (basis i)) := by
    funext y
    unfold ellipticOp derivCoord
    rw [inner_neg_right, inner_sum, mul_neg, Finset.mul_sum]
    simp only [real_inner_smul_left]
  have h2 : (fun y => χ y * pair B w u y +
        ∑ i, fderiv ℝ χ y (basis i) * inner ℝ (w y) (flux (fun _ => B) u i y)) =
      fun y => ∑ i, inner ℝ (fderiv ℝ (fun z => χ z • w z) y (basis i))
        (flux (fun _ => B) u i y) := by
    funext y
    unfold pair
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hy : y ∈ Ω.interior
    · rw [fderiv_fun_smul (hχ.contDiffAt.differentiableAt (by simp))
        (differentiableAt_of_smoothNear hw (subset_closure hy))]
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, inner_add_left, real_inner_smul_left]
    · have : fderiv ℝ (fun z => χ z • w z) y = 0 :=
        fderiv_of_notMem_tsupport ℝ fun h => hy (hχs (tsupport_smul_subset_left χ w h))
      simp [this, (hzero y hy).1, (hzero y hy).2]
  rw [h1, h2, integral_neg, integral_finsetSum _ fun i _ => (h i).1,
    integral_finsetSum _ fun i _ => (h i).2.1, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [(h i).2.2, neg_neg]

end BoundaryLayers.ExpBulk
