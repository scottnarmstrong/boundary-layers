/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.Class
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Module

/-! Reference ball and cap geometry for PROOF §§1.1, 2.3, 3.1, 3.3, 6.3 and 7. -/

open MeasureTheory Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d : ℕ}

/-- The common graph cylinder contains a ball at a fixed inward depth. -/
private theorem chart_ball {D : Set (Point d)} {q ν : Point d} {ρ : ℝ}
    {E : Point (d - 1) →ₗᵢ[ℝ] Point d} {h : Point (d - 1) → ℝ}
    (hρ : 0 < ρ) (hg : BoundaryGraph D q ν ρ E h) :
    Metric.ball (q - (3 * ρ / 4) • ν) (ρ / 8) ⊆ D := by
  obtain ⟨hν, hE, _, _, _, hh, hgraph⟩ := hg
  intro x hx
  let v := x - (q - (3 * ρ / 4) • ν)
  let a := inner ℝ v ν
  have hv : ‖v‖ < ρ / 8 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hx
  have ha : |a| ≤ ‖v‖ := by
    simpa only [hν, mul_one] using abs_real_inner_le_norm v ν
  have ha' := abs_lt.mp (ha.trans_lt hv)
  have hw : v - a • ν ∈ LinearMap.range E.toLinearMap := by
    change v - a • ν ∈ (LinearMap.range E.toLinearMap : Set (Point d))
    rw [hE]
    change inner ℝ (v - a • ν) ν = 0
    simp [inner_sub_left, real_inner_smul_left, hν, a]
  obtain ⟨z, hz⟩ := hw
  change E z = v - a • ν at hz
  have hz' : z ∈ Metric.ball 0 ρ := by
    rw [mem_ball_zero_iff, ← E.norm_map z, hz]
    have hb := norm_sub_le v (a • ν)
    rw [norm_smul, Real.norm_eq_abs, hν, mul_one] at hb
    linarith
  let t := 3 * ρ / 4 - a
  have ht : t ∈ Ioo (-ρ) ρ := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
  have hxt : q + E z - t • ν = x := by
    rw [hz]
    dsimp [t, v]
    module
  rw [← hxt]
  apply (hgraph z hz' t ht).2
  have hh' := (abs_lt.mp (hh z hz')).2
  dsimp [t]
  linarith

/-- Convexity transports the interior ball along a contraction about a closure point. -/
private theorem contract_cap_ball {D : Set (Point d)} {p c : Point d} {ρ s t : ℝ}
    (hopen : IsOpen D) (hconv : Convex ℝ D) (hp : p ∈ closure D)
    (hball : Metric.ball c s ⊆ D ∩ Metric.ball p ρ) (ht : 0 < t) (ht₁ : t ≤ 1) :
    Metric.ball (AffineMap.homothety p t c) (t * s) ⊆ D ∩ Metric.ball p (t * ρ) := by
  open AffineMap in
  intro x hx
  let y := homothety p t⁻¹ x
  have hxy : homothety p t y = x := by
    rw [show y = homothety p t⁻¹ x from rfl, ← homothety_mul_apply,
      mul_inv_cancel₀ ht.ne', homothety_one, id_apply]
  have hy : y ∈ Metric.ball c s := by
    rw [Metric.mem_ball] at hx ⊢
    rw [← hxy, dist_homothety, Real.norm_eq_abs, abs_of_pos ht] at hx
    exact lt_of_mul_lt_mul_left hx ht.le
  obtain ⟨hyD, hyρ⟩ := hball hy
  constructor
  · rw [← hxy, homothety_eq_lineMap, lineMap_apply_module]
    apply interior_subset
    apply hconv.combo_closure_interior_mem_interior hp _ (sub_nonneg.mpr ht₁) ht
      (sub_add_cancel 1 t)
    rwa [hopen.interior_eq]
  · rw [Metric.mem_ball, ← hxy, dist_homothety_center, Real.norm_eq_abs, abs_of_pos ht]
    exact mul_lt_mul_of_pos_left (by simpa only [dist_comm p y] using Metric.mem_ball.mp hyρ) ht

/-- At the common chart radius, either the center is away from the frontier or a
nearby chart supplies an interior ball. -/
private theorem fixed_cap_ball {D : Set (Point d)} {n : Point d → Point d}
    {p : Point d} {ρ : ℝ} (hρ : 0 < ρ) (hopen : IsOpen D) (hp : p ∈ closure D)
    (hcharts : ∀ q ∈ frontier D, ∃ E h, BoundaryGraph D q (n q) ρ E h) :
    ∃ c, Metric.ball c (ρ / 8) ⊆ D ∩ Metric.ball p ρ := by
  by_cases hnear : ∃ q ∈ frontier D, q ∈ Metric.ball p (ρ / 8)
  · obtain ⟨q, hq, hqp⟩ := hnear
    obtain ⟨E, h, hg⟩ := hcharts q hq
    let c := q - (3 * ρ / 4) • n q
    refine ⟨c, fun x hx => ⟨chart_ball hρ hg hx, ?_⟩⟩
    have hc : dist c q = 3 * ρ / 4 := by
      dsimp [c]
      rw [dist_eq_norm]
      have heq : q - (3 * ρ / 4) • n q - q = -((3 * ρ / 4) • n q) := by abel
      rw [heq, norm_neg, norm_smul, Real.norm_eq_abs, hg.1, mul_one, abs_of_pos (by positivity)]
    have htri := dist_triangle x c q
    have htri' := dist_triangle x q p
    change dist x p < ρ
    change dist x c < ρ / 8 at hx
    change dist q p < ρ / 8 at hqp
    linarith
  · refine ⟨p, fun x hx => ⟨?_, Metric.ball_subset_ball (by linarith) hx⟩⟩
    have hpball : p ∈ Metric.ball p (ρ / 8) := Metric.mem_ball_self (by positivity)
    have hin : closure D ∩ Metric.ball p (ρ / 8) ⊆ D := by
      intro y hy
      by_contra hyD
      exact hnear ⟨y, by simpa only [frontier, hopen.interior_eq] using
        (show y ∈ closure D \ D from ⟨hy.1, hyD⟩), hy.2⟩
    exact (convex_ball p (ρ / 8)).isPreconnected.subset_of_closure_inter_subset
      hopen ⟨p, hpball, hin ⟨hp, hpball⟩⟩ hin hx

/-- The closed side of the supporting plane contains the closure of its open side. -/
private theorem closure_halfSpace_le (ν : Point d) (a : ℝ) :
    closure (halfSpace ν a) ⊆ {x | inner ℝ x ν ≤ a} := by
  have hc : Continuous (fun x : Point d => inner ℝ x ν) :=
    continuous_id.inner continuous_const
  exact closure_minimal (fun _ hx => le_of_lt (show inner ℝ _ ν < a from hx))
    (isClosed_le hc continuous_const)

/-- A ball displaced inward fits in the half-space cap at any radius. -/
private theorem halfSpace_cap_ball {ν p : Point d} {a r : ℝ}
    (hν : ‖ν‖ = 1) (hp : p ∈ closure (halfSpace ν a)) (hr : 0 < r) :
    Metric.ball (p - (r / 2) • ν) (r / 4) ⊆ halfSpace ν a ∩ Metric.ball p r := by
  let c := p - (r / 2) • ν
  intro x hx
  have hx' : ‖x - c‖ < r / 4 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hx
  constructor
  · have hp' : inner ℝ p ν ≤ a := closure_halfSpace_le ν a hp
    have hinner : inner ℝ (x - c) ν ≤ ‖x - c‖ := by
      simpa only [hν, mul_one] using real_inner_le_norm (x - c) ν
    have hc : inner ℝ c ν = inner ℝ p ν - r / 2 := by
      simp [c, inner_sub_left, real_inner_smul_left, hν]
    rw [inner_sub_left, hc] at hinner
    change inner ℝ x ν < a
    linarith
  · have hc : dist c p = r / 2 := by
      dsimp [c]
      rw [dist_eq_norm]
      have heq : p - (r / 2) • ν - p = -((r / 2) • ν) := by abel
      rw [heq, norm_neg, norm_smul, Real.norm_eq_abs, hν, mul_one, abs_of_pos (by positivity)]
    have htri := dist_triangle x c p
    rw [dist_eq_norm x c, hc] at htri
    change dist x p < r
    linarith

private theorem bounded_cap_ball {D : Set (Point d)} {n : Point d → Point d}
    {p : Point d} {ρ r : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hopen : IsOpen D) (hconv : Convex ℝ D) (hp : p ∈ closure D)
    (hr : 0 < r) (hr₂ : r ≤ 2)
    (hcharts : ∀ q ∈ frontier D, ∃ E h, BoundaryGraph D q (n q) ρ E h) :
    ∃ c, Metric.ball c (ρ / 16 * r) ⊆ D ∩ Metric.ball p r := by
  obtain ⟨c, hc⟩ := fixed_cap_ball hρ hopen hp hcharts
  let t := min 1 (r / ρ)
  have ht : 0 < t := lt_min zero_lt_one (div_pos hr hρ)
  have ht₁ : t ≤ 1 := min_le_left _ _
  have htρ : t * ρ ≤ r := (le_div_iff₀ hρ).mp (min_le_right _ _)
  have hrt : r / 2 ≤ t := by
    refine le_min (by linarith) ((le_div_iff₀ hρ).mpr ?_)
    calc
      r / 2 * ρ ≤ r / 2 * 1 := mul_le_mul_of_nonneg_left hρ₁ (by positivity)
      _ ≤ r := by linarith
  have hsmall : ρ / 16 * r ≤ t * (ρ / 8) := by
    calc
      ρ / 16 * r = r / 2 * (ρ / 8) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hrt (by positivity)
  refine ⟨AffineMap.homothety p t c, ?_⟩
  exact (Metric.ball_subset_ball hsmall).trans
    ((contract_cap_ball hopen hconv hp hc ht ht₁).trans
      (inter_subset_inter Subset.rfl (Metric.ball_subset_ball htρ)))

private theorem volume_point_ball (p : Point d) {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball p r) =
      ENNReal.ofReal (volume.real (Metric.ball (0 : Point d) 1) * r ^ d) := by
  rw [Measure.addHaar_ball_of_pos volume p hr, finrank_euclideanSpace_fin,
    ENNReal.ofReal_mul (measureReal_nonneg), ofReal_measureReal measure_ball_lt_top.ne, mul_comm]

/-- PROOF §§2.2–2.3, 3.1 and 3.3. The common graph radius controls the
bounded-radius cap, and the flat cases admit balls at every radius. -/
public theorem DomainCapVolume.of_inputs
    (basic : DomainClassBasic.Stmt) (charts : DomainClassCharts.Stmt) :
    DomainCapVolume.Stmt := by
  intro d Ω hd
  obtain ⟨ρ, M, hρ, hρ₁, _, hcharts⟩ := charts Ω hd
  let C := volume.real (Metric.ball (0 : Point d) 1)
  have hC : 0 < C :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Point d) zero_lt_one).ne'
      measure_ball_lt_top.ne
  let k := ρ / 16
  have hk : 0 < k := by dsimp [k]; positivity
  have hk' : k ≤ 1 / 4 := by dsimp [k]; linarith
  refine ⟨C * k ^ d, by positivity, C, hC, ?_⟩
  intro D n hD p hp r hr hcases
  have hkr : 0 < k * r := mul_pos hk hr
  have hscale : k * r ≤ r / 4 := by
    calc
      k * r ≤ (1 / 4) * r := mul_le_mul_of_nonneg_right hk' hr.le
      _ = r / 4 := by ring
  have hball : ∃ c, Metric.ball c (k * r) ⊆ D ∩ Metric.ball p r := by
    rcases hcases with hr₂ | rfl | ⟨ν, a, hν, rfl⟩
    · obtain ⟨hopen, _, hconv, _⟩ := basic Ω D n hd hD
      exact bounded_cap_ball hρ hρ₁ hopen hconv hp hr hr₂
        (fun q hq => by
          obtain ⟨E, h, hg, _⟩ := hcharts D n hD q hq
          exact ⟨E, h, hg⟩)
    · exact ⟨p, fun _ hx => ⟨mem_univ _, Metric.ball_subset_ball (by linarith) hx⟩⟩
    · exact ⟨p - (r / 2) • ν, (Metric.ball_subset_ball hscale).trans
        (halfSpace_cap_ball hν hp hr)⟩
  obtain ⟨c, hc⟩ := hball
  constructor
  · calc
      ENNReal.ofReal (C * k ^ d * r ^ d) = volume (Metric.ball c (k * r)) := by
        rw [volume_point_ball c hkr, mul_pow, mul_assoc]
      _ ≤ _ := measure_mono hc
  · calc
      volume (D ∩ Metric.ball p r) ≤ volume (Metric.ball p r) :=
        measure_mono inter_subset_right
      _ = _ := volume_point_ball p hr

/-- The unit ball is a reference domain for the smooth uniformly convex class
(AKMP L173–176 and L516–521, PROOF §§1.1 and 7). -/
public theorem UnitBallDomain.referenceBall : UnitBallDomain.Stmt := by
  intro d _
  have hsphere {x : Point d} (hx : x ∈ frontier (Metric.ball (0 : Point d) 1)) :
      ‖x‖ = 1 := by
    have hx' := Metric.frontier_ball_subset_sphere hx
    simpa only [Metric.mem_sphere, dist_zero_right] using hx'
  let ρ : Point d → ℝ := fun x => inner ℝ x x - 1
  refine ⟨{
    interior := Metric.ball 0 1
    nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
    bounded := Metric.isBounded_ball
    convex := convex_ball 0 1
    normal := id
    smoothNormal := ⟨univ, isOpen_univ, subset_univ _, contDiff_id.contDiffOn⟩
    definingFunction := ?_
    uniformConvexity := ?_ }, rfl⟩
  · refine ⟨ρ, (contDiff_id.inner ℝ contDiff_id).sub contDiff_const, ?_, ?_⟩
    · ext x
      rw [mem_ball_zero_iff]
      change ‖x‖ < 1 ↔ inner ℝ x x - 1 < 0
      rw [real_inner_self_eq_norm_sq, sub_neg]
      simpa only [one_pow] using (sq_lt_sq₀ (norm_nonneg x) zero_le_one).symm
    · intro x hx
      have hnorm := hsphere hx
      refine ⟨by simp [ρ, hnorm], hnorm, 2, by norm_num, ?_⟩
      intro v
      have hid : DifferentiableAt ℝ (id : Point d → Point d) x := differentiableAt_id
      change fderiv ℝ (fun x : Point d => inner ℝ (id x) (id x) - 1) x v =
        2 * inner ℝ x v
      rw [fderiv_sub_const, fderiv_inner_apply ℝ hid hid, fderiv_id]
      change inner ℝ x v + inner ℝ v x = 2 * inner ℝ x v
      rw [real_inner_comm v x, two_mul]
  · refine ⟨1 / 2, by norm_num, ?_⟩
    intro x hx y hy
    have hx' := hsphere hx
    have hy' : ‖y‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using
        Metric.closure_ball_subset_closedBall hy
    have hy₂ : ‖y‖ ^ 2 ≤ 1 := by
      simpa only [one_pow] using (sq_le_sq₀ (norm_nonneg y) zero_le_one).2 hy'
    change 1 / 2 * ‖x - y‖ ^ 2 ≤ inner ℝ x (x - y)
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm y x, real_inner_self_eq_norm_sq x, real_inner_self_eq_norm_sq y, hx']
    linarith

/-- The supporting half-space uses the inward side of the plane in the comparison
of PROOF §6.3, with the outward normal as in AKMP L369 and L1054–1068. -/
public theorem InwardHalfSpace.of_inputs (basic : DomainClassBasic.Stmt) :
    InwardHalfSpace.Stmt := by
  intro d Ω hd p hp
  have hD : InDomainClass Ω Ω.interior Ω.normal := by
    left
    refine ⟨1, le_rfl, 0, ?_, ?_⟩
    · simp [dilatedDomain]
    · intro x _
      simp
  obtain ⟨_, _, _, _, hs, _⟩ := basic Ω Ω.interior Ω.normal hd hD
  obtain ⟨hn, hsub⟩ := hs p hp
  exact ⟨hn, hsub, (closure_mono hsub).trans (closure_halfSpace_le _ _)⟩

end BoundaryLayers
