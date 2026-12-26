/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Kink.Geometry
import BoundaryLayers.Proofs.Dio.SurfaceTails.Main
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Asymptotics.Lemmas

open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal

noncomputable section

namespace BoundaryLayers

variable {d : ℕ}

/-- Geometry of the unit ball. AKMP L515–521. -/
public theorem KinkBallNormal.proof : KinkBallNormal.Stmt := by
  intro d Ω _ hball
  have hb : boundary Ω = Metric.sphere 0 1 := by
    rw [boundary, hball, frontier_ball _ one_ne_zero]
  refine ⟨hb, fun x hx => ?_⟩
  obtain ⟨ρ, _, _, hρ⟩ := Ω.definingFunction
  have hn : ‖Ω.normal x‖ = 1 := (hρ x hx).2.1
  have hxn : ‖x‖ = 1 := by
    rw [hb, Metric.mem_sphere, dist_zero_right] at hx
    exact hx
  have hy : Ω.normal x ∈ closure Ω.interior := by
    rw [hball, closure_ball _ one_ne_zero, Metric.mem_closedBall, dist_zero_right, hn]
  obtain ⟨c, hc, hconv⟩ := Ω.uniformConvexity
  have h := hconv x hx (Ω.normal x) hy
  rw [inner_sub_right, real_inner_self_eq_norm_sq, hn] at h
  have hi := real_inner_le_norm (Ω.normal x) x
  rw [hn, hxn, mul_one] at hi
  have hz : ‖x - Ω.normal x‖ = 0 := by
    by_contra! hne
    have hp : 0 < c * ‖x - Ω.normal x‖ ^ 2 :=
      mul_pos hc (sq_pos_of_ne_zero hne)
    linarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm

/-- Full-measure sets meet every boundary ball, including for nonmeasurable representatives.
 -/
private theorem good_in_ball (Ω : Domain d) (hd : 2 ≤ d) (G : Set (Point d))
    (hG : ∀ᵐ x ∂surface Ω, x ∈ G) (q : Point d) (hq : q ∈ boundary Ω)
    (r : ℝ) (hr : 0 < r) : ∃ x ∈ G, dist x q < r := by
  obtain ⟨c, hc, hlow⟩ := DioSurfaceBallLower.proof hd Ω
  have hpos : 0 < surface Ω (Metric.ball q r) :=
    (ENNReal.ofReal_pos.mpr (mul_pos hc (pow_pos (lt_min hr zero_lt_one) _))).trans_le
      (hlow q hq r hr)
  by_contra! h
  have hnull : surface Ω (Metric.ball q r) = 0 :=
    measure_mono_null (t := {x | x ∉ G})
      (fun x hx hxG => (not_lt_of_ge (h x hxG)) hx) (ae_iff.mp hG)
  exact hpos.ne' hnull

private theorem basis_norm (i : Fin d) : ‖basis i‖ = 1 := by
  simp [basis]

/-- A rational parametrization of the unit circle spanned by two orthogonal unit vectors.
It gives the same two tangential limits as normalized rays on the sphere. -/
private theorem rational_arc (p w : Point d) (hp : ‖p‖ = 1) (hw : ‖w‖ = 1)
    (hpw : inner ℝ p w = 0) (t : ℝ) :
    ‖((1 - t ^ 2) / (1 + t ^ 2)) • p + (2 * t / (1 + t ^ 2)) • w‖ = 1 := by
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  have horth : inner ℝ (((1 - t ^ 2) / (1 + t ^ 2)) • p)
      ((2 * t / (1 + t ^ 2)) • w) = 0 := by
    simp [real_inner_smul_left, real_inner_smul_right, hpw]
  have hs := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  rw [norm_smul, norm_smul, hp, hw, mul_one, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs, ← pow_two, ← pow_two, ← pow_two, sq_abs, sq_abs] at hs
  have hsq : ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 + (2 * t / (1 + t ^ 2)) ^ 2 = 1 := by
    field_simp
    ring
  rw [hsq] at hs
  nlinarith [norm_nonneg (((1 - t ^ 2) / (1 + t ^ 2)) • p +
      (2 * t / (1 + t ^ 2)) • w)]

/-- Approximate the arc in a full-measure set at distance o(t), preserving its tangent.
 -/
private theorem good_tangent (Ω : Domain d) (hd : 2 ≤ d)
    (hb : boundary Ω = Metric.sphere 0 1) (G : Set (Point d))
    (hG : ∀ᵐ x ∂surface Ω, x ∈ G) (p w : Point d)
    (hp : ‖p‖ = 1) (hw : ‖w‖ = 1) (hpw : inner ℝ p w = 0)
    (t : ℕ → ℝ) (ht : ∀ k, 0 < t k) (ht0 : Tendsto t atTop (𝓝 0)) :
    ∃ x : ℕ → Point d, (∀ k, x k ∈ G) ∧
      Tendsto x atTop (𝓝 p) ∧
      Tendsto (fun k => (t k)⁻¹ • (x k - p)) atTop (𝓝 ((2 : ℝ) • w)) := by
  let q : ℕ → Point d := fun k =>
    ((1 - t k ^ 2) / (1 + t k ^ 2)) • p + (2 * t k / (1 + t k ^ 2)) • w
  have hq (k : ℕ) : q k ∈ boundary Ω := by
    rw [hb, Metric.mem_sphere, dist_zero_right]
    exact rational_arc p w hp hw hpw (t k)
  choose x hx hdist using fun k =>
    good_in_ball Ω hd G hG (q k) (hq k) (t k ^ 2) (sq_pos_of_pos (ht k))
  have herror : Tendsto (fun k => (t k)⁻¹ • (x k - q k)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) ht0
    rw [norm_smul_of_nonneg (inv_nonneg.mpr (ht k).le), ← dist_eq_norm]
    calc
      (t k)⁻¹ * dist (x k) (q k) ≤ (t k)⁻¹ * t k ^ 2 :=
        mul_le_mul_of_nonneg_left (hdist k).le (inv_nonneg.mpr (ht k).le)
      _ = t k := by field_simp
  have hqdiff : Tendsto (fun k => (t k)⁻¹ • (q k - p)) atTop (𝓝 ((2 : ℝ) • w)) := by
    have hidentity (k : ℕ) : (t k)⁻¹ • (q k - p) =
        (-2 * t k / (1 + t k ^ 2)) • p + (2 / (1 + t k ^ 2)) • w := by
      have htk : t k ≠ 0 := (ht k).ne'
      have hd : 1 + t k ^ 2 ≠ 0 := by positivity
      dsimp [q]
      ext a
      simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp
      ring
    have hden : Tendsto (fun k => 1 + t k ^ 2) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (ht0.pow 2)
    have ha : Tendsto (fun k => -2 * t k / (1 + t k ^ 2)) atTop (𝓝 0) := by
      convert ((tendsto_const_nhds (x := (-2 : ℝ))).mul ht0).div hden one_ne_zero using 1
      norm_num
    have hc : Tendsto (fun k => 2 / (1 + t k ^ 2)) atTop (𝓝 (2 : ℝ)) := by
      convert (tendsto_const_nhds (x := (2 : ℝ))).div hden one_ne_zero using 1
      norm_num
    simp_rw [hidentity]
    simpa using (ha.smul (tendsto_const_nhds (x := p))).add (hc.smul tendsto_const_nhds :
      Tendsto (fun k => (2 / (1 + t k ^ 2)) • w) atTop (𝓝 ((2 : ℝ) • w)))
  have hscaled : Tendsto (fun k => (t k)⁻¹ • (x k - p)) atTop (𝓝 ((2 : ℝ) • w)) := by
    convert herror.add hqdiff using 1
    · funext k
      rw [← smul_add, sub_add_sub_cancel]
    · simp
  refine ⟨x, hx, ?_, hscaled⟩
  have hback (k : ℕ) : t k • ((t k)⁻¹ • (x k - p)) + p = x k := by
    rw [smul_smul, mul_inv_cancel₀ (ht k).ne', one_smul, sub_add_cancel]
  simpa only [hback, zero_smul, zero_add] using
    (ht0.smul hscaled).add (tendsto_const_nhds (x := p))

/-- Along either of the two tangential sequences, the lower cone estimate forces a
strictly positive derivative.  -/
private theorem derivative_lower (Ω : Domain d) (i j : Fin d) (hji : j ≠ i)
    (v : Point d → ℝ) (L : Point d →L[ℝ] ℝ)
    (hL : HasFDerivWithinAt v L (boundary Ω) (basis i))
    (w : Point d) (hw : ‖w‖ = 1) (hwi : w i = 0) (hwj : |w j| = 1)
    (t : ℕ → ℝ) (ht : ∀ k, 0 < t k) (ht0 : Tendsto t atTop (𝓝 0))
    (x : ℕ → Point d)
    (hx : ∀ k, x k ∈ boundary Ω ∧ ((3 / 4 : ℝ) ≤ x k i →
      0 ≤ v (x k) ∧ v (x k) ≤ Kink.rho i (x k) / 25 ∧
      (Kink.rho i (x k) / 2 ≤ |x k j| → Kink.rho i (x k) / 1000 ≤ v (x k))))
    (hxt : Tendsto x atTop (𝓝 (basis i)))
    (hscaled : Tendsto (fun k => (t k)⁻¹ • (x k - basis i)) atTop
      (𝓝 ((2 : ℝ) • w))) : 2 / 1000 ≤ L ((2 : ℝ) • w) := by
  let P (a : Fin d) : Point d →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) a
  have hxi : Tendsto (fun k => x k i) atTop (𝓝 1) := by
    simpa [P, Function.comp_def, basis] using (P i).continuous.continuousAt.tendsto.comp hxt
  have hdi : Tendsto (fun k => (t k)⁻¹ * (x k i - 1)) atTop (𝓝 0) := by
    simpa [P, Function.comp_def, basis, hwi, smul_eq_mul] using
      (P i).continuous.continuousAt.tendsto.comp hscaled
  have hdj : Tendsto (fun k => (t k)⁻¹ * x k j) atTop (𝓝 (2 * w j)) := by
    simpa [P, Function.comp_def, basis, hji, smul_eq_mul] using
      (P j).continuous.continuousAt.tendsto.comp hscaled
  have hjabs : Tendsto (fun k => |x k j| / t k) atTop (𝓝 2) := by
    have habs (k : ℕ) : |(t k)⁻¹ * x k j| = |x k j| / t k := by
      rw [abs_mul, abs_inv, abs_of_pos (ht k), div_eq_inv_mul]
    have hlim : |2 * w j| = 2 := by rw [abs_mul, hwj, mul_one, abs_of_pos (by norm_num)]
    simpa only [habs, hlim] using hdj.abs
  have hproj (k : ℕ) : (t k)⁻¹ • project (x k) (basis i) =
      -(x k i) • ((t k)⁻¹ • (x k - basis i)) -
        ((t k)⁻¹ * (x k i - 1)) • basis i := by
    have hi : inner ℝ (x k) (basis i) = x k i := by
      simp [basis, EuclideanSpace.inner_single_right]
    rw [project, hi]
    ext a
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  have hpt : Tendsto (fun k => (t k)⁻¹ • project (x k) (basis i)) atTop
      (𝓝 (-((2 : ℝ) • w))) := by
    simp_rw [hproj]
    simpa using (hxi.neg.smul hscaled).sub (hdi.smul (tendsto_const_nhds (x := basis i)))
  have hrho : Tendsto (fun k => Kink.rho i (x k) / t k) atTop (𝓝 2) := by
    simpa only [Kink.rho, norm_smul_of_nonneg (inv_nonneg.mpr (ht _).le),
      ← div_eq_inv_mul, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num), hw, mul_one] using hpt.norm
  have hbounds : ∀ᶠ k in atTop, 0 ≤ v (x k) ∧
      v (x k) ≤ Kink.rho i (x k) / 25 ∧ Kink.rho i (x k) / 1000 ≤ v (x k) := by
    filter_upwards [hxi.eventually (lt_mem_nhds (show (3 / 4 : ℝ) < 1 by norm_num)),
      hjabs.eventually (lt_mem_nhds (show (3 / 2 : ℝ) < 2 by norm_num)),
      hrho.eventually (gt_mem_nhds (show (2 : ℝ) < 3 by norm_num))]
      with k hi hj hr
    obtain ⟨h0, hu, hl⟩ := (hx k).2 hi.le
    have hj' := (lt_div_iff₀ (ht k)).mp hj
    have hr' := (div_lt_iff₀ (ht k)).mp hr
    exact ⟨h0, hu, hl (by linarith)⟩
  have hrzero : Tendsto (fun k => Kink.rho i (x k)) atTop (𝓝 0) := by
    have hcancel (k : ℕ) : Kink.rho i (x k) / t k * t k = Kink.rho i (x k) :=
      div_mul_cancel₀ _ (ht k).ne'
    simpa only [hcancel, mul_zero] using hrho.mul ht0
  have hupper : Tendsto (fun k => Kink.rho i (x k) / 25) atTop (𝓝 0) := by
    simpa using hrzero.div_const 25
  have hv : Tendsto (fun k => v (x k)) atTop (𝓝 0) :=
    squeeze_zero' (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2.1) hupper
  have hwithin : Tendsto x atTop (𝓝[boundary Ω] (basis i)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxt
      (Eventually.of_forall fun k => (hx k).1)
  have hvp : v (basis i) = 0 :=
    tendsto_nhds_unique (hL.continuousWithinAt.tendsto.comp hwithin) hv
  have hnorm : Tendsto (fun k => ‖x k - basis i‖ / t k) atTop (𝓝 2) := by
    simpa only [norm_smul_of_nonneg (inv_nonneg.mpr (ht _).le), ← div_eq_inv_mul,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num),
      hw, mul_one] using hscaled.norm
  have hbig : (fun k => x k - basis i) =O[atTop] t := by
    refine isBigO_iff.mpr ⟨3, ?_⟩
    filter_upwards [hnorm.eventually (gt_mem_nhds (show (2 : ℝ) < 3 by norm_num))]
      with k hk
    rw [Real.norm_eq_abs, abs_of_pos (ht k)]
    exact (div_le_iff₀ (ht k)).mp hk.le
  have hrem := ((hL.isLittleO.comp_tendsto hwithin).trans_isBigO hbig).tendsto_div_nhds_zero
  have hlin : Tendsto (fun k => L (x k - basis i) / t k) atTop (𝓝 (L ((2 : ℝ) • w))) := by
    simpa only [Function.comp_def, map_smul, smul_eq_mul, ← div_eq_inv_mul] using
      L.continuous.continuousAt.tendsto.comp hscaled
  have hquot : Tendsto (fun k => v (x k) / t k) atTop (𝓝 (L ((2 : ℝ) • w))) := by
    convert hrem.add hlin using 1
    · funext k
      simp only [Function.comp_apply, hvp, sub_zero]
      ring
    · simp
  have hlower : Tendsto (fun k => Kink.rho i (x k) / t k / 1000) atTop
      (𝓝 (2 / 1000)) := hrho.div_const 1000
  apply le_of_tendsto_of_tendsto hlower hquot
  filter_upwards [hbounds] with k hk
  rw [div_right_comm]
  exact div_le_div_of_nonneg_right hk.2.2 (ht k).le

/-- Failure of differentiability. Opposite tangents in the full-measure
agreement set force incompatible values of the within-derivative. -/
public theorem KinkSphereNoDerivative.proof : KinkSphereNoDerivative.Stmt := by
  intro d Ω hd hball i j hji u hu v huv hdiff
  obtain ⟨L, hL⟩ := hdiff
  have hb := (KinkBallNormal.proof Ω hd hball).1
  let G : Set (Point d) := {x | x ∈ boundary Ω ∧ ((3 / 4 : ℝ) ≤ x i →
    0 ≤ v x ∧ v x ≤ Kink.rho i x / 25 ∧
      (Kink.rho i x / 2 ≤ |x j| → Kink.rho i x / 1000 ≤ v x))}
  have hG : ∀ᵐ x ∂surface Ω, x ∈ G := by
    filter_upwards [hu, huv] with x hx he
    simpa [G, he] using hx
  let t : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have ht (k : ℕ) : 0 < t k := by dsimp [t]; positivity
  have ht0 : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlower (w : Point d) (hw : ‖w‖ = 1) (hwi : w i = 0) (hwj : |w j| = 1) :
      2 / 1000 ≤ L ((2 : ℝ) • w) := by
    have hpw : inner ℝ (basis i) w = 0 := by
      simp [basis, EuclideanSpace.inner_single_left, hwi]
    obtain ⟨x, hx, hxt, hscaled⟩ :=
      good_tangent Ω hd hb G hG (basis i) w (basis_norm i) hw hpw t ht ht0
    exact derivative_lower Ω i j hji v L hL w hw hwi hwj t ht ht0 x hx hxt hscaled
  have hplus := hlower (basis j) (basis_norm j)
    (by simp [basis, Ne.symm hji]) (by simp [basis])
  have hminus := hlower (-basis j) (by simp [basis_norm])
    (by simp [basis, Ne.symm hji]) (by simp [basis])
  rw [smul_neg, map_neg] at hminus
  linarith

end BoundaryLayers
