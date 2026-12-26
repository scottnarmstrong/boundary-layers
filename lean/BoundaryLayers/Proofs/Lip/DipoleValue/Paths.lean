/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lip.Dual
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Convex paths for the value bounds replacing SZ16 L463–482, PROOF §3.3. -/

public section

open Set
open scoped ContDiff

noncomputable section

namespace BoundaryLayers.LipValuePaths

variable {d m : ℕ}

theorem perp_unit (hd : 2 ≤ d) (x : Point d) :
    ∃ v : Point d, ‖v‖ = 1 ∧ inner ℝ x v = 0 := by
  let K : Submodule ℝ (Point d) := ℝ ∙ x
  have hK : Module.finrank ℝ K ≤ 1 := by
    simpa [K] using (finrank_span_le_card (R := ℝ) ({x} : Set (Point d)))
  have hdim := K.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace, Fintype.card_fin] at hdim
  have : Nontrivial Kᗮ := (Module.finrank_pos_iff (R := ℝ)).mp (by omega)
  obtain ⟨v, hv⟩ : ∃ v : Kᗮ, v ≠ 0 := exists_ne 0
  have hv0 : ‖(v : Point d)‖ ≠ 0 := by simpa using hv
  have horth := Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
  refine ⟨‖(v : Point d)‖⁻¹ • (v : Point d), ?_, ?_⟩
  · simp [norm_smul, hv0]
  · simp [inner_smul_right, horth]

private theorem two_balls (Ω : Domain d) (hd : 2 ≤ d) :
    ∃ b > (0 : ℝ), ∃ z₁ z₂ : Point d, Metric.closedBall z₁ b ⊆ Ω.interior ∧
      Metric.closedBall z₂ b ⊆ Ω.interior ∧ 6 * b ≤ dist z₁ z₂ := by
  obtain ⟨f, hf, hΩ, _⟩ := Ω.definingFunction
  have ho : IsOpen Ω.interior := hΩ ▸ isOpen_lt hf.continuous continuous_const
  obtain ⟨z, hz⟩ := Ω.nonempty
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp ho z hz
  obtain ⟨v, hv, _⟩ := perp_unit hd (0 : Point d)
  let w := z + (δ / 2) • v
  have hw : dist w z = δ / 2 := by
    simp [w, dist_eq_norm, norm_smul, hv, abs_of_nonneg hδ.le]
  refine ⟨δ / 16, by positivity, z, w, ?_, ?_, ?_⟩
  · exact (Metric.closedBall_subset_ball (by linarith)).trans hball
  · intro x hx
    apply hball
    have := dist_triangle x w z
    rw [Metric.mem_closedBall] at hx
    rw [Metric.mem_ball]
    linarith
  · rw [dist_comm, hw]
    linarith

/-- Two segments in the closure, with a lower distance bound increasing from the
target through the detour and the final segment to the chosen interior anchor. -/
theorem fixed_paths (Ω : Domain d) (hd : 2 ≤ d) :
    ∃ L κ ρ K : ℝ, 1 ≤ L ∧ 0 < κ ∧ 0 < ρ ∧ 4 ≤ K ∧ κ * K = 4 ∧
      ∀ p ∈ closure Ω.interior, ∃ z ∈ Ω.interior, 2 * K * ρ ≤ dist p z ∧
        ∀ y ∈ closure Ω.interior, ∃ w ∈ Ω.interior,
          dist y w ≤ L ∧ dist w z ≤ L ∧
          ∀ t ∈ Icc (0 : ℝ) 1,
            let r := dist p y
            κ * (r + L * t) ≤ dist p (y + t • (w - y)) ∧
            κ * (r + L * (1 + t)) ≤ dist p (w + t • (z - w)) := by
  obtain ⟨b, hb, z₁, z₂, hb₁, hb₂, hz₁₂⟩ := two_balls Ω hd
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff.mp Ω.bounded.closure)
  let L := max 1 (max b B)
  have hL : 1 ≤ L := le_max_left _ _
  have hbL : b ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hdiam : ∀ x ∈ closure Ω.interior, ∀ y ∈ closure Ω.interior, dist x y ≤ L :=
    fun x hx y hy => (hB hx hy).trans ((le_max_right _ _).trans (le_max_right _ _))
  let κ := b / (3 * L)
  let K := 4 / κ
  have hLp : 0 < L := by linarith
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hκL : κ * L = b / 3 := by dsimp [κ]; field_simp
  have hκ1 : κ ≤ 1 := by
    dsimp [κ]
    exact (div_le_iff₀ (by positivity)).2 (by linarith)
  have hK : 4 ≤ K := (le_div_iff₀ hκ).2 (by linarith)
  have hkκ : κ * K = 4 := by dsimp [K]; field_simp
  let ρ := b / (2 * K)
  refine ⟨L, κ, ρ, K, hL, hκ, by dsimp [ρ]; positivity, hK, hkκ, ?_⟩
  intro p hp
  obtain ⟨z, hzball, hpz⟩ : ∃ z : Point d, Metric.closedBall z b ⊆ Ω.interior ∧
      3 * b ≤ dist p z := by
    by_cases h : 3 * b ≤ dist p z₁
    · exact ⟨z₁, hb₁, h⟩
    · refine ⟨z₂, hb₂, ?_⟩
      have := dist_triangle_left z₁ z₂ p
      linarith
  have hz : z ∈ Ω.interior := hzball (Metric.mem_closedBall_self hb.le)
  have hρ : 2 * K * ρ = b := by dsimp [ρ]; field_simp
  refine ⟨z, hz, by rw [hρ]; linarith, ?_⟩
  intro y hy
  obtain ⟨v, hv, hperp⟩ := perp_unit hd (y - p)
  rw [real_inner_comm] at hperp
  obtain ⟨e, he, hvn, hvz⟩ : ∃ e : Point d,
      ‖e‖ = 1 ∧ inner ℝ e (y - p) = 0 ∧ 0 ≤ inner ℝ e (z - p) := by
    by_cases h : 0 ≤ inner ℝ v (z - p)
    · exact ⟨v, hv, hperp, h⟩
    · exact ⟨-v, by simpa, by simp [hperp], by simpa using (le_of_not_ge h)⟩
  let w := z + b • e
  have hwz : dist w z = b := by simp [w, dist_eq_norm, norm_smul, he, abs_of_pos hb]
  have hw : w ∈ Ω.interior := hzball (Metric.mem_closedBall.mpr hwz.le)
  have hyw := hdiam y hy w (subset_closure hw)
  refine ⟨w, hw, hyw, hwz.le.trans hbL, ?_⟩
  intro t ht
  have hprojection : b ≤ inner ℝ e (w - p) := by
    have hself : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
    have heq : w - p = (z - p) + b • e := by dsimp [w]; abel
    rw [heq, inner_add_right, inner_smul_right, hself, mul_one]
    linarith
  have hnr : dist p y ≤ L := hdiam p hp y hy
  constructor
  · let q := y + t • (w - y)
    have hproj : b * t ≤ dist p q := by
      have hq : q - p = (1 - t) • (y - p) + t • (w - p) := by
        dsimp [q]
        simp only [sub_smul, one_smul, smul_sub]
        abel
      have hi := abs_real_inner_le_norm e (q - p)
      rw [he, one_mul, ← dist_eq_norm, dist_comm q p, hq, inner_add_right,
        inner_smul_right, inner_smul_right, hvn, mul_zero, zero_add] at hi
      exact (mul_comm b t ▸ mul_le_mul_of_nonneg_left hprojection ht.1).trans
        ((le_abs_self _).trans hi)
    have hdyq : dist y q ≤ L * t := by
      rw [dist_comm y q, dist_eq_norm]
      simp only [q, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1,
        ← dist_eq_norm, dist_comm w y]
      exact (mul_le_mul_of_nonneg_left hyw ht.1).trans_eq (mul_comm _ _)
    have hdyq' : dist q y ≤ L * t := by rwa [dist_comm]
    have htri := (dist_triangle p q y).trans (add_le_add (le_refl (dist p q)) hdyq')
    calc
      κ * (dist p y + L * t) ≤ κ * (dist p q + 2 * (L * t)) := by
        apply mul_le_mul_of_nonneg_left _ hκ.le
        linarith
      _ ≤ dist p q := by
        rw [mul_add, show κ * (2 * (L * t)) = (2 / 3) * (b * t) by
          calc
            κ * (2 * (L * t)) = (2 / 3) * ((3 * (κ * L)) * t) := by ring
            _ = _ := by rw [hκL]; ring]
        have hκthird : κ ≤ 1 / 3 := by
          dsimp [κ]
          apply (div_le_iff₀ (by positivity)).2
          linarith
        nlinarith [mul_le_mul_of_nonneg_right hκthird (dist_nonneg (x := p) (y := q))]
  · let q := w + t • (z - w)
    have hq : q - z = (1 - t) • (w - z) := by
      dsimp [q]
      simp only [sub_smul, one_smul, smul_sub]
      abel
    have hdq : dist q z ≤ b := by
      rw [dist_eq_norm, hq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2),
        ← dist_eq_norm, hwz]
      nlinarith [mul_nonneg ht.1 hb.le]
    have hqfar : 2 * b ≤ dist p q := by linarith [dist_triangle p q z]
    have hpar : dist p y + L * (1 + t) ≤ 3 * L := by
      linarith [mul_le_mul_of_nonneg_left ht.2 hLp.le]
    calc
      _ ≤ κ * (3 * L) := mul_le_mul_of_nonneg_left hpar hκ.le
      _ = b := by linarith only [hκL, show κ * (3 * L) = 3 * (κ * L) by ring]
      _ ≤ dist p q := by linarith

private theorem norm_fderiv_le_gradient (u : Field d m) (x : Point d) :
    ‖fderiv ℝ u x‖ ≤ ‖gradVec u x‖ := by
  classical
  let A := fderiv ℝ u x
  refine A.opNorm_le_bound (norm_nonneg _) fun v => ?_
  have hv : (∑ i, v i • basis i) = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, basis] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq (A v), EuclideanSpace.real_norm_sq_eq v,
    EuclideanSpace.real_norm_sq_eq (gradVec u x), Fintype.sum_prod_type_right, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  have hcoord : A v j = ∑ i, v i * A (basis i) j := by
    nth_rw 1 [← hv]
    simp [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
  rw [hcoord, mul_comm]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- Integrate any continuous scalar upper bound on the line derivative. -/
theorem line_estimate {S : Set (Point d)} {u : Field d m}
    (hu : SmoothNear S u) {x v : Point d} {l h : ℝ} (hlh : l ≤ h) {g : ℝ → ℝ}
    (hline : ∀ t ∈ Icc l h, x + (t - l) • v ∈ S)
    (hg : ContinuousOn g (Icc l h))
    (hgrad : ∀ t ∈ Icc l h, ‖gradVec u (x + (t - l) • v)‖ * ‖v‖ ≤ g t) :
    ‖u (x + (h - l) • v) - u x‖ ≤ ∫ t in l..h, g t := by
  obtain ⟨U, hU, hSU, hs⟩ := hu
  let q : ℝ → Point d := fun t => x + (t - l) • v
  let du : ℝ → Value m := fun t => fderiv ℝ u (q t) v
  have hmaps : MapsTo q (Icc l h) U := fun t ht => hSU (hline t ht)
  have hq : Continuous q := continuous_const.add ((continuous_id.sub continuous_const).smul
    continuous_const)
  have hdu : ContinuousOn du (Icc l h) :=
    ((hs.continuousOn_fderiv_of_isOpen hU (by simp)).comp hq.continuousOn hmaps).clm_apply
      continuousOn_const
  have hfd : ∀ t ∈ Icc l h, HasDerivAt (u ∘ q) (du t) t := by
    intro t ht
    have hqt : HasDerivAt q v t := by
      simpa [q] using (((hasDerivAt_id t).sub_const l).smul_const v).const_add x
    have hut := (hs.differentiableOn (by simp) (q t) (hmaps ht)).differentiableAt (hU.mem_nhds (hmaps ht))
    exact hut.hasFDerivAt.comp_hasDerivAt t hqt
  have hcalc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (uIcc_of_le hlh ▸ hfd) (hdu.intervalIntegrable_of_Icc hlh)
  have hend : (u ∘ q) l = u x := by simp [q]
  rw [hend] at hcalc
  change ‖(u ∘ q) h - u x‖ ≤ _
  rw [← hcalc]
  refine (intervalIntegral.norm_integral_le_integral_norm hlh).trans
    (intervalIntegral.integral_mono_on hlh (hdu.norm.intervalIntegrable_of_Icc hlh)
      (hg.intervalIntegrable_of_Icc hlh) fun t ht => ?_)
  exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    (norm_fderiv_le_gradient u (q t)) (norm_nonneg _))).trans (hgrad t ht)

/-- On a line with a linear lower bound for the distance, integrate a negative power. -/
theorem line_power {S : Set (Point d)} {p : Point d} {u : Field d m} {M a σ : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (hσ : σ ≤ 0)
    (hu : SmoothNear (S \ Metric.closedBall p a) u)
    (hg : ∀ x ∈ S, 4 * a ≤ dist p x → ‖gradVec u x‖ ≤ M * (dist p x) ^ σ)
    {x v : Point d} {κ l h N : ℝ} (hκ : 0 < κ) (hlh : l ≤ h)
    (hl : 4 * a ≤ κ * l) (hv : ‖v‖ ≤ N)
    (hline : ∀ t ∈ Icc l h, x + (t - l) • v ∈ S ∧ κ * t ≤ dist p (x + (t - l) • v)) :
    ‖u (x + (h - l) • v) - u x‖ ≤ (N * M * κ ^ σ) * ∫ t in l..h, t ^ σ := by
  have hl0 : 0 < l := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hκ.le h]
  have hfar (t : ℝ) (ht : t ∈ Icc l h) : 4 * a ≤ dist p (x + (t - l) • v) :=
    hl.trans ((mul_le_mul_of_nonneg_left ht.1 hκ.le).trans (hline t ht).2)
  have hline' : ∀ t ∈ Icc l h, x + (t - l) • v ∈ S \ Metric.closedBall p a := by
    intro t ht
    refine ⟨(hline t ht).1, ?_⟩
    rw [Metric.mem_closedBall, dist_comm]
    linarith [hfar t ht]
  rw [← intervalIntegral.integral_const_mul]
  refine line_estimate hu hlh hline' ?_ fun t ht => ?_
  · exact continuousOn_const.mul (continuousOn_id.rpow_const fun t ht =>
      Or.inl ((hl0.trans_le ht.1).ne'))
  calc
    _ ≤ (M * (dist p (x + (t - l) • v)) ^ σ) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (hg _ (hline t ht).1 (hfar t ht)) (norm_nonneg _)
    _ ≤ (M * (κ * t) ^ σ) * N := by
      have hbase : 0 < κ * t := mul_pos hκ (hl0.trans_le ht.1)
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hbase (hline t ht).2 hσ) hM) hv
        (norm_nonneg _) (by positivity)
    _ = _ := by rw [Real.mul_rpow hκ.le (hl0.trans_le ht.1).le]; ring

private theorem segment_power {S : Set (Point d)} {p x z : Point d} {u : Field d m}
    {M a σ κ l L : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hσ : σ ≤ 0) (hκ : 0 < κ)
    (hL : 0 < L) (hl : 4 * a ≤ κ * l) (hc : Convex ℝ S) (hx : x ∈ S) (hz : z ∈ S)
    (hlen : dist x z ≤ L) (hu : SmoothNear (S \ Metric.closedBall p a) u)
    (hg : ∀ w ∈ S, 4 * a ≤ dist p w → ‖gradVec u w‖ ≤ M * (dist p w) ^ σ)
    (hsep : ∀ t ∈ Icc (0 : ℝ) 1, κ * (l + L * t) ≤ dist p (x + t • (z - x))) :
    ‖u z - u x‖ ≤ (M * κ ^ σ) * ∫ t in l..(l + L), t ^ σ := by
  let v := L⁻¹ • (z - x)
  have hv : ‖v‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hL.le),
      ← dist_eq_norm, dist_comm z x, ← div_eq_inv_mul]
    exact (div_le_iff₀ hL).2 (by simpa)
  have hline : ∀ t ∈ Icc l (l + L),
      x + (t - l) • v ∈ S ∧ κ * t ≤ dist p (x + (t - l) • v) := by
    intro t ht
    let s := (t - l) / L
    have hs : s ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr ht.1) hL.le, (div_le_iff₀ hL).2 (by linarith [ht.2])⟩
    have htv : (t - l) • v = s • (z - x) := by simp [v, s, smul_smul, div_eq_mul_inv]
    rw [htv]
    constructor
    · have heq : x + s • (z - x) = (1 - s) • x + s • z := by
        simp only [smul_sub, sub_smul, one_smul]
        abel
      rw [heq]
      exact hc hx hz (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel _ _)
    · have hts : l + L * s = t := by dsimp [s]; field_simp; ring
      simpa only [hts] using hsep s hs
  have h := line_power ha hM hσ hu hg hκ (show l ≤ l + L by linarith) hl hv hline
  have hend : x + (l + L - l) • v = z := by
    rw [show l + L - l = L by ring]
    simp [v, smul_smul, hL.ne', add_sub_cancel]
  simpa only [hend, one_mul] using h

theorem fixed_integral {S : Set (Point d)} {p y w z : Point d} {u : Field d m}
    {M a σ κ L : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hσ : σ ≤ 0) (hκ : 0 < κ)
    (hL : 0 < L) (hr : 4 * a ≤ κ * dist p y) (hc : Convex ℝ S)
    (hy : y ∈ S) (hw : w ∈ S) (hz : z ∈ S) (hyw : dist y w ≤ L) (hwz : dist w z ≤ L)
    (hu : SmoothNear (S \ Metric.closedBall p a) u)
    (hg : ∀ x ∈ S, 4 * a ≤ dist p x → ‖gradVec u x‖ ≤ M * (dist p x) ^ σ)
    (hsep : ∀ t ∈ Icc (0 : ℝ) 1,
      κ * (dist p y + L * t) ≤ dist p (y + t • (w - y)) ∧
      κ * (dist p y + L * (1 + t)) ≤ dist p (w + t • (z - w))) :
    ‖u y - u z‖ ≤ (M * κ ^ σ) * ∫ t in dist p y..(dist p y + 2 * L), t ^ σ := by
  let r := dist p y
  have h₁ := segment_power ha hM hσ hκ hL hr hc hy hw hyw hu hg fun t ht => (hsep t ht).1
  have hrL : 4 * a ≤ κ * (r + L) := hr.trans (mul_le_mul_of_nonneg_left (by linarith) hκ.le)
  have h₂ := segment_power ha hM hσ hκ hL hrL hc hw hz hwz hu hg fun t ht => by
    rw [show r + L + L * t = r + L * (1 + t) by ring]
    exact (hsep t ht).2
  have hcont : ContinuousOn (fun t : ℝ => t ^ σ) (Ioi 0) :=
    continuousOn_id.rpow_const fun _ ht => Or.inl (mem_Ioi.mp ht).ne'
  have hr0 : 0 < r := by
    by_contra! hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hκ.le hn]
  have hI (l h : ℝ) (hl : 0 < l) (hlh : l ≤ h) :
      IntervalIntegrable (fun t : ℝ => t ^ σ) MeasureTheory.volume l h :=
    (hcont.mono fun _ ht => hl.trans_le ht.1).intervalIntegrable_of_Icc hlh
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (hI r (r + L) hr0 (by linarith)) (hI (r + L) (r + L + L) (by linarith) (by linarith))
  rw [show dist p y + 2 * L = r + L + L by dsimp [r]; ring, ← hsum, mul_add, norm_sub_rev]
  have htri := dist_triangle (u z) (u w) (u y)
  simp only [dist_eq_norm] at htri
  exact htri.trans ((add_le_add h₂ h₁).trans_eq (add_comm _ _))

theorem integral_power_tail {l h σ : ℝ} (hl : 0 < l) (hlh : l ≤ h) (hσ : σ ≤ -2) :
    (∫ t in l..h, t ^ σ) ≤ l ^ (σ + 1) := by
  rw [integral_rpow (Or.inr ⟨by linarith, by rw [uIcc_of_le hlh]; exact fun h => hl.not_ge h.1⟩)]
  rw [div_le_iff_of_neg (by linarith : σ + 1 < 0)]
  have hp : 0 ≤ l ^ (σ + 1) := Real.rpow_nonneg hl.le _
  have hh : 0 ≤ h ^ (σ + 1) := Real.rpow_nonneg (hl.le.trans hlh) _
  nlinarith [mul_nonneg hp (show 0 ≤ -(σ + 2) by linarith)]

end BoundaryLayers.LipValuePaths
