/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Main.Expansion
public import BoundaryLayers.Defs.Main.BoundaryNorms
import BoundaryLayers.Proofs.Expansion.Collar.CollarFacts
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import Mathlib.Analysis.Calculus.MeanValue

/-! If the boundary datum oscillates, then the gradient of the solution is of size `1/ε` at many boundary points.
Expansion paper, proof of Proposition 1.3. -/

open MeasureTheory Set Filter Metric
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.ExpLower

variable {d m : ℕ}

/-- A quantitative form of the oscillation: some tangential derivative in the fast variable is not small after a
bounded tangential shift of the phase. -/
private theorem oscillation_bound {n : Point d} {h : Point d → Value m} (hh : ContDiff ℝ ∞ h)
    (hper : Periodic h) (hosc : ∀ y, ∃ v, inner ℝ n v = 0 ∧ h (y + v) ≠ h y) :
    ∃ β > 0, ∃ L ≥ (0 : ℝ), ∀ y, ∃ τ w : Point d, inner ℝ n τ = 0 ∧ inner ℝ n w = 0 ∧
      ‖τ‖ ≤ L ∧ ‖w‖ ≤ 1 ∧ β ≤ ‖fderiv ℝ h (y + τ) w‖ := by
  have hdiff : Differentiable ℝ h := hh.differentiable (by simp)
  have hcont : Continuous (fderiv ℝ h) := hh.continuous_fderiv (by simp)
  have hne : ∀ y, ∃ τ w : Point d, inner ℝ n τ = 0 ∧ inner ℝ n w = 0 ∧
      fderiv ℝ h (y + τ) w ≠ 0 := by
    intro y
    by_contra hc
    push Not at hc
    obtain ⟨v, hv, hvne⟩ := hosc y
    have hder : ∀ t : ℝ, HasDerivAt (fun t : ℝ => h (y + t • v)) 0 t := by
      intro t
      have h1 : HasDerivAt (fun t : ℝ => y + t • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add y
      have h2 := (hdiff (y + t • v)).hasFDerivAt.comp_hasDerivAt t h1
      rwa [hc (t • v) v (by rw [inner_smul_right, hv, mul_zero]) hv] at h2
    have := is_const_of_deriv_eq_zero (fun t => (hder t).differentiableAt)
      (fun t => (hder t).deriv) 1 0
    simp only [one_smul, zero_smul, add_zero] at this
    exact hvne this
  let ι := {t : Point d × Point d × ℝ //
    inner ℝ n t.1 = 0 ∧ inner ℝ n t.2.1 = 0 ∧ ‖t.2.1‖ ≤ 1 ∧ 0 < t.2.2}
  let U : ι → Set (Point d) := fun i => {y | i.1.2.2 < ‖fderiv ℝ h (y + i.1.1) i.1.2.1‖}
  have hUo : ∀ i, IsOpen (U i) := fun i => isOpen_lt continuous_const
    ((hcont.comp (continuous_id.add continuous_const)).clm_apply continuous_const).norm
  have hcover : closedBall (0 : Point d) d ⊆ ⋃ i, U i := by
    intro y _
    obtain ⟨τ, w, hτ, hw, hD⟩ := hne y
    have hw0 : w ≠ 0 := fun h0 => hD (by rw [h0, map_zero])
    have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have hD' : fderiv ℝ h (y + τ) (‖w‖⁻¹ • w) ≠ 0 := by
      rw [map_smul]
      exact smul_ne_zero (inv_ne_zero hwn.ne') hD
    have hpos := norm_pos_iff.2 hD'
    refine mem_iUnion.2 ⟨⟨(τ, ‖w‖⁻¹ • w, ‖fderiv ℝ h (y + τ) (‖w‖⁻¹ • w)‖ / 2), hτ,
      by rw [inner_smul_right, hw, mul_zero], (norm_smul_inv_norm (𝕜 := ℝ) hw0).le,
      half_pos hpos⟩, ?_⟩
    exact half_lt_self hpos
  obtain ⟨F, hF⟩ := (isCompact_closedBall (0 : Point d) d).elim_finite_subcover U hUo hcover
  have hFne : F.Nonempty := by
    have h0 : (0 : Point d) ∈ closedBall (0 : Point d) d :=
      mem_closedBall_self (Nat.cast_nonneg _)
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hF h0)
    obtain ⟨hiF, -⟩ := mem_iUnion.1 hi
    exact ⟨i, hiF⟩
  refine ⟨F.inf' hFne fun i => i.1.2.2, (Finset.lt_inf'_iff hFne).2 fun i _ => i.2.2.2.2,
    ∑ i ∈ F, ‖i.1.1‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun y => ?_⟩
  obtain ⟨y₀, hy₀, z, rfl⟩ := TorusCellRepresentative.proof d y
  have hball : y₀ ∈ closedBall (0 : Point d) d := by
    rw [mem_closedBall_zero_iff]
    have h1 : ‖y₀‖ ≤ ∑ i, ‖y₀ i‖ := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr y₀]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, (EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one, mul_one]
      simp
    refine h1.trans ((Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun i _ => ?_).trans_eq (by simp))
    rw [Real.norm_of_nonneg (hy₀ i).1]
    exact (hy₀ i).2.le
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hF hball)
  obtain ⟨hiF, hiU⟩ := mem_iUnion.1 hi
  refine ⟨i.1.1, i.1.2.1, i.2.1, i.2.2.1,
    Finset.single_le_sum (f := fun i : ι => ‖i.1.1‖) (fun _ _ => norm_nonneg _) hiF, i.2.2.2.1, ?_⟩
  have hshift : fderiv ℝ h (y₀ + lattice z + i.1.1) = fderiv ℝ h (y₀ + i.1.1) := by
    have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := h) (x := y₀ + i.1.1) (lattice z)
    rw [show (fun w => h (w + lattice z)) = h from funext fun w => hper w z] at h1
    rw [add_right_comm, ← h1]
  rw [hshift]
  exact (Finset.inf'_le (fun i : ι => i.1.2.2) hiF).trans hiU.le

/-- Near the point `p₀`, within distance `C ε` of the foot of every point `p₀ + z` of the tangent plane, there is a
boundary point where the gradient of any function with the oscillating boundary values is at least `β/ε`. The foot
map does not contract distances in the tangent plane by more than a factor two. -/
public theorem trace_points {Ω : SmoothDomain d} (col : Collar Ω) {g : TwoScale d m}
    (hg : SmoothDatum g) {N : ℝ} (hN1 : 1 ≤ N) (hN : BoundaryDataBound col 2 N g)
    {p₀ : Point d} (hp₀ : p₀ ∈ Ω.boundary)
    (hosc : ∀ y, ∃ v, inner ℝ (Ω.normal p₀) v = 0 ∧ g (p₀, y + v) ≠ g (p₀, y)) :
    ∃ β > 0, ∃ C > 0, ∃ r > 0, ∃ ε₀ > 0, r ≤ col.radius / 2 ∧ ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      (∀ u : Field d m, SmoothNear (closure Ω.interior) u →
        (∀ p ∈ Ω.boundary, u p = g (p, ε⁻¹ • p)) →
        ∀ z : Point d, inner ℝ (Ω.normal p₀) z = 0 → ‖z‖ ≤ r →
          ∃ p ∈ Ω.boundary, ‖p - col.foot (p₀ + z)‖ ≤ C * ε ∧ β / ε ≤ ‖fderiv ℝ u p‖) ∧
      ∀ z z' : Point d, inner ℝ (Ω.normal p₀) z = 0 → inner ℝ (Ω.normal p₀) z' = 0 →
        ‖z‖ ≤ r → ‖z'‖ ≤ r → ‖z - z'‖ / 2 ≤ ‖col.foot (p₀ + z) - col.foot (p₀ + z')‖ := by
  set n := Ω.normal p₀ with hn
  have hρ := col.radius_pos
  have hN0 : 0 < N := by linarith
  set h : Point d → Value m := fun y => g (p₀, y) with hh
  have hhs : ContDiff ℝ ∞ h := hg.1.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨β, hβ, L, hL, hos⟩ := oscillation_bound (n := n) hhs (hg.2 p₀) hosc
  obtain ⟨B, hB⟩ := col.exists_bound_foot 2
  obtain ⟨B2, hB2def⟩ : ∃ B2, B2 = max B 0 := ⟨_, rfl⟩
  have hB2 : 0 ≤ B2 := hB2def ▸ le_max_right _ _
  set E : ℝ := 2 * (1 + B2 * L) + B2 with hE
  have hE0 : 0 < E := by positivity
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = min (col.radius / 2)
      (min (1 / (2 * (B2 + 1))) (β / (6 * N * E))) := ⟨_, rfl⟩
  have hδ : 0 < δ := hδdef ▸ lt_min (by linarith) (lt_min (by positivity) (by positivity))
  have hδρ : δ ≤ col.radius / 2 := hδdef ▸ min_le_left _ _
  have hδB : δ * B2 ≤ 1 / 2 := by
    have h1 : δ ≤ 1 / (2 * (B2 + 1)) := hδdef ▸ (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith only [h1, hδ, hB2]
  have hδE : δ * N * E ≤ β / 6 := by
    have h1 : δ ≤ β / (6 * N * E) := hδdef ▸ (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨ε₀, hε₀def⟩ : ∃ ε₀, ε₀ = min (δ / (2 * (L + 1))) (β / (6 * N)) := ⟨_, rfl⟩
  have hε₀ : 0 < ε₀ := hε₀def ▸ lt_min (by positivity) (by positivity)
  refine ⟨β / 4, by positivity, 2 * (L + 1), by positivity, δ / 2, by positivity, ε₀, hε₀,
    by linarith, fun ε hε => ?_⟩
  have hε0 := hε.1
  have hεL : ε * L ≤ δ / 2 := by
    have h1 : ε ≤ δ / (2 * (L + 1)) := hε.2.le.trans (hε₀def ▸ min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith only [h1, hε0]
  have hεN : ε * N ≤ β / 6 := by
    have h1 : ε ≤ β / (6 * N) := hε.2.le.trans (hε₀def ▸ min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  -- facts on the foot map in the closed ball
  set S := closedBall p₀ δ with hS
  have hp₀S : p₀ ∈ S := mem_closedBall_self hδ.le
  have hreg : ∀ x ∈ S, x ∈ col.region := fun x hx =>
    mem_thickening_iff.2 ⟨p₀, hp₀, (mem_closedBall.1 hx).trans_lt (by linarith)⟩
  have h2reg : ∀ x ∈ S, x ∈ thickening (2 * col.radius) Ω.boundary := fun x hx =>
    thickening_mono (by linarith) _ (hreg x hx)
  have hDfoot : ∀ x ∈ S, ‖fderiv ℝ col.foot x - fderiv ℝ col.foot p₀‖ ≤ B2 * δ := by
    intro x hx
    have h1 := (convex_closedBall p₀ δ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fderiv ℝ col.foot) (C := B2)
      (fun w hw => ((col.contDiffAt_foot (h2reg w hw)).fderiv_right (m := 1)
        (WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero)
      (fun w hw => by
        rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
        exact (hB w (hreg w hw)).trans (hB2def ▸ le_max_left _ _)) hp₀S hx
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hB2)
    rw [← dist_eq_norm]
    exact mem_closedBall.1 hx
  have htan : ∀ w : Point d, inner ℝ n w = 0 → fderiv ℝ col.foot p₀ w = w := by
    intro w hw
    rw [col.fderiv_foot_of_mem_boundary hp₀]
    simp only [project, ← hn, hw, zero_smul, sub_zero]
  have hfoot : ∀ x ∈ S, ∀ x' ∈ S, inner ℝ n (x' - x) = 0 →
      ‖col.foot x' - col.foot x - (x' - x)‖ ≤ B2 * δ * ‖x' - x‖ := by
    intro x hx x' hx' ht
    have h1 := (convex_closedBall p₀ δ).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
      (f := col.foot) (φ := fderiv ℝ col.foot p₀) (C := B2 * δ)
      (fun w hw => (col.contDiffAt_foot (h2reg w hw)).differentiableAt (by simp))
      hDfoot hx hx'
    rwa [htan _ ht] at h1
  have hmemS : ∀ z : Point d, ‖z‖ ≤ δ → p₀ + z ∈ S := fun z hz => by
    rw [hS, mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact hz
  constructor
  swap
  · intro z z' hz hz' hzr hz'r
    have h1 := hfoot _ (hmemS z' (by linarith)) _ (hmemS z (by linarith))
      (by rw [add_sub_add_left_eq_sub, inner_sub_right, hz, hz', sub_zero])
    rw [add_sub_add_left_eq_sub] at h1
    have h2 : B2 * δ * ‖z - z'‖ ≤ 1 / 2 * ‖z - z'‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [mul_comm]
      exact hδB
    have h3 := norm_le_norm_add_norm_sub (col.foot (p₀ + z) - col.foot (p₀ + z')) (z - z')
    linarith
  intro u hu htr z hz hzr
  obtain ⟨τ, w, hτ, hw, hτL, hw1, hD⟩ := hos (ε⁻¹ • col.foot (p₀ + z))
  have hετ : ‖ε • τ‖ ≤ ε * L := by
    rw [norm_smul, Real.norm_of_nonneg hε0.le]
    exact mul_le_mul_of_nonneg_left hτL hε0.le
  set x₁ := p₀ + z + ε • τ with hx₁
  have hzS : p₀ + z ∈ S := hmemS z (by linarith)
  have hx₁p : ‖x₁ - p₀‖ ≤ δ := by
    rw [hx₁, add_assoc, add_sub_cancel_left]
    exact (norm_add_le _ _).trans (by linarith)
  have hx₁S : x₁ ∈ S := by rwa [hS, mem_closedBall, dist_eq_norm]
  have hp : col.foot x₁ ∈ Ω.boundary := col.foot_mem_boundary (h2reg _ hx₁S)
  set p := col.foot x₁ with hpdef
  have hstep : ‖p - col.foot (p₀ + z) - ε • τ‖ ≤ B2 * δ * (ε * L) := by
    have h1 := hfoot _ hzS _ hx₁S (by
      rw [hx₁, add_sub_cancel_left, inner_smul_right, hτ, mul_zero])
    rw [show x₁ - (p₀ + z) = ε • τ by rw [hx₁, add_sub_cancel_left]] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hετ (mul_nonneg hB2 hδ.le))
  have hBδ : B2 * δ ≤ 1 / 2 := by rwa [mul_comm]
  refine ⟨p, hp, ?_, ?_⟩
  · have h1 : B2 * δ * (ε * L) ≤ 1 * (ε * L) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hε0.le hL)
    have h2 := norm_le_norm_add_norm_sub' (p - col.foot (p₀ + z)) (ε • τ)
    linarith
  -- the derivative of `u ∘ foot` at `x₁` in the direction `w`
  set G : Point d × Point d → Value m := fun q => g (col.foot q.1, q.2) with hG
  set O : Set (Point d × Point d) := thickening (2 * col.radius) Ω.boundary ×ˢ univ with hO
  have hOo : IsOpen O := isOpen_thickening.prod isOpen_univ
  have hGs : ContDiffOn ℝ ∞ G O := hg.1.comp_contDiffOn
    ((col.smooth.1.comp contDiffOn_fst fun q hq => hq.1).prodMk contDiffOn_snd)
  have hGat : ∀ x ∈ S, ∀ y : Point d, ContDiffAt ℝ ∞ G (x, y) := fun x hx y =>
    hGs.contDiffAt (hOo.mem_nhds ⟨h2reg x hx, mem_univ _⟩)
  have hG1 : ∀ x ∈ S, ∀ y, ‖fderiv ℝ G (x, y)‖ ≤ N := fun x hx y => by
    rw [← norm_iteratedFDeriv_one]
    exact hN 1 (by omega) x (hreg x hx) y
  set y₁ := ε⁻¹ • p with hy₁
  set y₀ := ε⁻¹ • col.foot (p₀ + z) + τ with hy₀
  have hGlip : ‖fderiv ℝ G (x₁, y₁) - fderiv ℝ G (p₀, y₀)‖ ≤ N * (δ * (1 + B2 * L)) := by
    have h1 := ((convex_closedBall p₀ δ).prod (convex_univ (𝕜 := ℝ) (E := Point d))
      ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ G) (C := N)
      (x := (p₀, y₀)) (y := (x₁, y₁))
      (fun q hq => ((hGat q.1 hq.1 q.2).fderiv_right (m := 1)
        (WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero)
      (fun q hq => by
        rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
        exact hN 2 le_rfl q.1 (hreg _ hq.1) q.2) ⟨hp₀S, mem_univ _⟩ ⟨hx₁S, mem_univ _⟩
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hN0.le)
    have h2 : ‖y₁ - y₀‖ ≤ B2 * δ * L := by
      have e : y₁ - y₀ = ε⁻¹ • (p - col.foot (p₀ + z) - ε • τ) := by
        rw [smul_sub, smul_sub, inv_smul_smul₀ hε0.ne', hy₁, hy₀, sub_sub]
      rw [e, norm_smul, norm_inv, Real.norm_of_nonneg hε0.le, inv_mul_le_iff₀ hε0]
      exact hstep.trans_eq (by ring)
    rw [Prod.mk_sub_mk, Prod.norm_mk]
    refine max_le (hx₁p.trans ?_) (h2.trans ?_)
    · exact le_mul_of_one_le_right hδ.le (le_add_of_nonneg_right (mul_nonneg hB2 hL))
    · nlinarith only [hδ]
  have hfx : HasFDerivAt col.foot (fderiv ℝ col.foot x₁) x₁ :=
    ((col.contDiffAt_foot (h2reg _ hx₁S)).differentiableAt (by simp)).hasFDerivAt
  have huat : DifferentiableAt ℝ u p := by
    obtain ⟨U, hUo, hsub, hsm⟩ := hu
    exact (hsm.contDiffAt (hUo.mem_nhds (hsub (frontier_subset_closure hp)))).differentiableAt
      (by simp)
  clear_value G
  have hR : HasFDerivAt (fun x => G (x, ε⁻¹ • col.foot x))
      ((fderiv ℝ G (x₁, y₁)).comp
        ((ContinuousLinearMap.id ℝ (Point d)).prod (ε⁻¹ • fderiv ℝ col.foot x₁))) x₁ :=
    ((hGat x₁ hx₁S y₁).differentiableAt (by simp)).hasFDerivAt.comp x₁
      ((hasFDerivAt_id x₁).prodMk (hfx.const_smul ε⁻¹))
  have hLeft : HasFDerivAt (fun x => G (x, ε⁻¹ • col.foot x))
      ((fderiv ℝ u p).comp (fderiv ℝ col.foot x₁)) x₁ := by
    refine (huat.hasFDerivAt.comp x₁ hfx).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_thickening.mem_nhds (h2reg _ hx₁S)] with x hx
    change G (x, ε⁻¹ • col.foot x) = u (col.foot x)
    rw [hG]
    exact (htr _ (col.foot_mem_boundary hx)).symm
  have hkey := congrArg (fun T : Point d →L[ℝ] Value m => T w) (hLeft.unique hR)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, smul_apply] at hkey
  set a := fderiv ℝ col.foot x₁ w with ha
  have hsplit : ε • fderiv ℝ u p a =
      ε • fderiv ℝ G (x₁, y₁) (w, 0) + fderiv ℝ G (x₁, y₁) (0, a) := by
    have e : (w, ε⁻¹ • a) = (w, (0 : Point d)) + ε⁻¹ • ((0 : Point d), a) := by
      simp
    rw [hkey, e, map_add, map_smul, smul_add, smul_inv_smul₀ hε0.ne']
  have hmain : fderiv ℝ h y₀ w = fderiv ℝ G (p₀, y₀) (0, w) := by
    have h1 : HasFDerivAt (fun y => G (p₀, y))
        ((fderiv ℝ G (p₀, y₀)).comp (ContinuousLinearMap.inr ℝ (Point d) (Point d))) y₀ :=
      ((hGat p₀ hp₀S y₀).differentiableAt (by simp)).hasFDerivAt.comp y₀
        (hasFDerivAt_prodMk_right p₀ y₀)
    have e : (fun y => G (p₀, y)) = h := by
      funext y
      simp only [hG, hh, col.foot_of_mem_boundary hp₀]
    rw [e] at h1
    rw [h1.fderiv]
    rfl
  have haw : ‖a - w‖ ≤ B2 * δ := by
    have h1 : a - w = (fderiv ℝ col.foot x₁ - fderiv ℝ col.foot p₀) w := by
      rw [sub_apply, htan w hw]
    rw [h1]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    exact (mul_le_mul (hDfoot _ hx₁S) hw1 (norm_nonneg _) (mul_nonneg hB2 hδ.le)).trans_eq
      (mul_one _)
  have ha2 : ‖a‖ ≤ 2 := by
    have := norm_le_norm_add_norm_sub' a w
    linarith
  have h1 : ‖ε • fderiv ℝ G (x₁, y₁) (w, 0)‖ ≤ ε * N := by
    rw [norm_smul, Real.norm_of_nonneg hε0.le]
    refine mul_le_mul_of_nonneg_left ?_ hε0.le
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have : ‖(w, (0 : Point d))‖ ≤ 1 := by
      rw [Prod.norm_mk, norm_zero]
      exact max_le hw1 zero_le_one
    exact (mul_le_mul (hG1 _ hx₁S _) this (norm_nonneg _) hN0.le).trans_eq (mul_one _)
  have h2 : ‖(fderiv ℝ G (x₁, y₁) - fderiv ℝ G (p₀, y₀)) (0, a)‖ ≤
      N * (δ * (1 + B2 * L)) * 2 := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have : ‖((0 : Point d), a)‖ ≤ 2 := by
      rw [Prod.norm_mk, norm_zero]
      exact max_le (by norm_num) ha2
    exact mul_le_mul hGlip this (norm_nonneg _)
      (mul_nonneg hN0.le (mul_nonneg hδ.le (by positivity)))
  have h3 : ‖fderiv ℝ G (p₀, y₀) (0, a - w)‖ ≤ N * (B2 * δ) := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have : ‖((0 : Point d), a - w)‖ ≤ B2 * δ := by
      rw [Prod.norm_mk, norm_zero]
      exact max_le (mul_nonneg hB2 hδ.le) haw
    exact mul_le_mul (hG1 _ hp₀S _) this (norm_nonneg _) hN0.le
  have hdecomp : fderiv ℝ h y₀ w = ε • fderiv ℝ u p a -
      (ε • fderiv ℝ G (x₁, y₁) (w, 0) + (fderiv ℝ G (x₁, y₁) - fderiv ℝ G (p₀, y₀)) (0, a) +
        fderiv ℝ G (p₀, y₀) (0, a - w)) := by
    have e : ((0 : Point d), a - w) = (0, a) - (0, w) := by simp
    rw [hmain, hsplit, e, map_sub, sub_apply]
    abel
  have hlow : β ≤ ‖ε • fderiv ℝ u p a‖ + β / 2 := by
    refine hD.trans ?_
    rw [hdecomp]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    refine (norm_add₃_le).trans ?_
    have e : N * (δ * (1 + B2 * L)) * 2 + N * (B2 * δ) = δ * N * E := by rw [hE]; ring
    linarith
  have hup : ‖ε • fderiv ℝ u p a‖ ≤ ε * (‖fderiv ℝ u p‖ * 2) := by
    rw [norm_smul, Real.norm_of_nonneg hε0.le]
    refine mul_le_mul_of_nonneg_left ?_ hε0.le
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left ha2 (norm_nonneg _))
  rw [div_le_iff₀ hε0]
  linarith

end BoundaryLayers.ExpLower
