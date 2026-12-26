/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lip.Dual
import BoundaryLayers.Proofs.Lip.DipoleValue.Paths
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Dipole values from the gradient estimate, replacing SZ16 L463–482 in
PROOF §3.3. -/

public section

open Filter MeasureTheory Set
open scoped Topology
open BoundaryLayers.LipValuePaths

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem closed_halfSpace {ν : Point d} (hν : ‖ν‖ = 1) (b : ℝ) :
    closure (halfSpace ν b) = {x | inner ℝ x ν ≤ b} := by
  apply Subset.antisymm
  · exact closure_minimal (fun x h => show inner ℝ x ν ≤ b from le_of_lt h)
      (isClosed_le (continuous_id.inner continuous_const) continuous_const)
  · intro x hx
    change inner ℝ x ν ≤ b at hx
    rw [Metric.mem_closure_iff]
    intro δ hδ
    have hn : inner ℝ ν ν = 1 := by rw [real_inner_self_eq_norm_sq, hν]; norm_num
    refine ⟨x - (δ / 2) • ν, ?_, ?_⟩
    · change inner ℝ (x - (δ / 2) • ν) ν < b
      rw [inner_sub_left, real_inner_smul_left, hn, mul_one]
      linarith
    · rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (half_pos hδ).le, hν, mul_one]
      linarith

/-- Join a distant tangent-ray point to the inward reference ray. The two projections
give separation throughout the joining segment, including in dimension two. -/
private theorem flat_join {S : Set (Point d)} {ν e p y : Point d}
    (hν : ‖ν‖ = 1) (he : ‖e‖ = 1) (heν : inner ℝ e ν = 0)
    (hye : 0 ≤ inner ℝ (y - p) e) (hc : Convex ℝ S)
    {a M σ T : ℝ} {u : Field d m} (ha : 0 < a) (hM : 0 ≤ M) (hσ : σ ≤ 0)
    (hTa : 16 * a ≤ T) (hTy : 2 * dist p y ≤ T)
    (hu : SmoothNear (S \ Metric.closedBall p a) u)
    (hg : ∀ x ∈ S, 4 * a ≤ dist p x → ‖gradVec u x‖ ≤ M * (dist p x) ^ σ)
    (hx : y + T • e ∈ S) (hz : p + T • (-ν) ∈ S) :
    dist (u (y + T • e)) (u (p + T • (-ν))) ≤ (3 * M * (1 / 4 : ℝ) ^ σ) * T ^ (σ + 1) := by
  let x := y + T • e
  let z := p + T • (-ν)
  let q (s : ℝ) := x + s • (z - x)
  have hT : 0 < T := by linarith
  have hνe : inner ℝ ν e = 0 := by rwa [real_inner_comm]
  have hn : inner ℝ ν ν = 1 := by rw [real_inner_self_eq_norm_sq, hν]; norm_num
  have hself : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hxp : x - p = (y - p) + T • e := by dsimp [x]; abel
  have hzp : z - p = T • (-ν) := by simp [z]
  have hxze : inner ℝ (x - p) e = inner ℝ (y - p) e + T := by
    rw [hxp, inner_add_left, real_inner_smul_left, hself, mul_one]
  have hxzn : inner ℝ (x - p) ν = inner ℝ (y - p) ν := by
    rw [hxp, inner_add_left, real_inner_smul_left, heν, mul_zero, add_zero]
  have hlen : ‖z - x‖ ≤ 3 * T := by
    have hx' : dist x y = T := by simp [x, dist_eq_norm, norm_smul, abs_of_pos hT, he]
    have hz' : dist p z = T := by
      rw [dist_comm, dist_eq_norm, hzp]
      simp [norm_smul, abs_of_pos hT, hν]
    rw [← dist_eq_norm, dist_comm z x]
    have h₁ := dist_triangle x y z
    have h₂ := dist_triangle y p z
    rw [dist_comm y p] at h₂
    linarith
  have hseg (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : q s ∈ S ∧ T / 4 ≤ dist p (q s) := by
    refine ⟨hc.add_smul_sub_mem hx hz hs, ?_⟩
    have hq : q s - p = (1 - s) • (x - p) + s • (z - p) := by
      dsimp [q]
      simp only [sub_smul, one_smul, smul_sub]
      abel
    have hqe : (1 - s) * T ≤ dist p (q s) := by
      have hi := abs_real_inner_le_norm (q s - p) e
      rw [he, mul_one, ← dist_eq_norm, dist_comm (q s) p, hq, inner_add_left,
        real_inner_smul_left, real_inner_smul_left, hxze, hzp, real_inner_smul_left,
        inner_neg_left, hνe] at hi
      exact (show (1 - s) * T ≤ _ by
        nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) hye]).trans ((le_abs_self _).trans hi)
    have hqn : s * T - dist p y ≤ dist p (q s) := by
      have hyν := (le_abs_self _).trans (abs_real_inner_le_norm (y - p) ν)
      rw [hν, mul_one, ← dist_eq_norm, dist_comm y p] at hyν
      have hi := abs_real_inner_le_norm (q s - p) ν
      rw [hν, mul_one, ← dist_eq_norm, dist_comm (q s) p, hq, inner_add_left,
        real_inner_smul_left, real_inner_smul_left, hxzn, hzp, real_inner_smul_left,
        inner_neg_left, hn] at hi
      refine le_trans ?_ ((neg_le_abs _).trans hi)
      nlinarith [mul_le_mul_of_nonneg_left hyν (sub_nonneg.mpr hs.2),
        mul_nonneg hs.1 (dist_nonneg (x := p) (y := y))]
    linarith
  have hfar (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : 4 * a ≤ dist p (q s) :=
    (show 4 * a ≤ T / 4 by linarith).trans (hseg s hs).2
  have h := line_estimate hu zero_le_one
    (x := x) (v := z - x) (g := fun _ => (M * (T / 4) ^ σ) * (3 * T))
    (fun s hs => by
      simp only [sub_zero]
      refine ⟨(hseg s hs).1, ?_⟩
      rw [Metric.mem_closedBall, dist_comm]
      linarith [hfar s hs]) continuousOn_const
    (fun s hs => by
      simp only [sub_zero]
      exact mul_le_mul ((hg _ (hseg s hs).1 (hfar s hs)).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity) (hseg s hs).2 hσ) hM))
        hlen (norm_nonneg _) (by positivity))
  simp only [sub_zero, one_smul, add_sub_cancel, intervalIntegral.integral_const] at h
  rw [dist_comm, dist_eq_norm]
  refine h.trans_eq ?_
  rw [show T / 4 = (1 / 4 : ℝ) * T by ring, Real.mul_rpow (by norm_num) hT.le,
    Real.rpow_add hT, Real.rpow_one]
  ring

private theorem flat_decay {S : Set (Point d)} {ν p : Point d}
    (hd : 2 ≤ d) (hν : ‖ν‖ = 1) (hp : p ∈ S) (hc : Convex ℝ S)
    (hin : ∀ x ∈ S, ∀ v : Point d, inner ℝ v ν ≤ 0 → ∀ t : ℝ, 0 ≤ t → x + t • v ∈ S)
    {a M : ℝ} {u : Field d m} (ha : 0 < a) (hM : 0 ≤ M)
    (hu : SmoothNear (S \ Metric.closedBall p a) u)
    (hg : ∀ x ∈ S, 4 * a ≤ dist p x → ‖gradVec u x‖ ≤ M * (dist p x) ^ (-(d : ℝ))) :
    ∃ c : Value m, ∀ y ∈ S, 32 * a ≤ dist p y →
      ‖u y - c‖ ≤ (1 / 3 : ℝ) ^ (-(d : ℝ)) * M * (dist p y) ^ (1 - (d : ℝ)) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  let σ := -(d : ℝ)
  have hσ : σ ≤ -2 := by dsimp [σ]; linarith
  have hpow : ∀ r : ℝ, r ^ (σ + 1) = r ^ (1 - (d : ℝ)) := by
    intro r
    rw [show σ + 1 = 1 - (d : ℝ) by dsimp [σ]; ring]
  let q : ℝ → Point d := fun t => p + t • (-ν)
  have hqs (t : ℝ) (ht : 0 ≤ t) : q t ∈ S :=
    hin p hp (-ν) (by rw [inner_neg_left, real_inner_self_eq_norm_sq, hν]; norm_num) t ht
  have hqp (t : ℝ) (ht : 0 ≤ t) : dist p (q t) = t := by
    rw [dist_comm]
    simp [q, dist_eq_norm, norm_smul, abs_of_nonneg ht, hν]
  have hline {l h : ℝ} (hl : 4 * a ≤ l) (hlh : l ≤ h) :
      dist (u (q l)) (u (q h)) ≤ M * l ^ (σ + 1) := by
    have hl0 : 0 < l := by linarith
    have he (t : ℝ) : q l + (t - l) • (-ν) = q t := by
      dsimp [q]
      rw [add_assoc, ← add_smul, add_sub_cancel]
    have hb : ∀ t ∈ Icc l h,
        q l + (t - l) • (-ν) ∈ S ∧ 1 * t ≤ dist p (q l + (t - l) • (-ν)) := by
      intro t ht
      rw [he, one_mul, hqp _ (hl0.le.trans ht.1)]
      exact ⟨hqs _ (hl0.le.trans ht.1), le_rfl⟩
    have hb' := line_power ha hM (show σ ≤ 0 by linarith) hu hg one_pos hlh
      (by simpa only [one_mul] using hl) (show ‖-ν‖ ≤ 1 by simp [hν]) hb
    rw [he, one_mul, Real.one_rpow, mul_one] at hb'
    rw [dist_comm, dist_eq_norm]
    exact hb'.trans (mul_le_mul_of_nonneg_left (integral_power_tail hl0 hlh hσ) hM)
  have hlimPow : Tendsto (fun t : ℝ => t ^ (σ + 1)) atTop (𝓝 0) := by
    simpa only [neg_neg] using
      (tendsto_rpow_neg_atTop (y := -(σ + 1)) (by linarith))
  let f : ℝ → Value m := u ∘ q
  have hf : CauchySeq f := Metric.cauchySeq_iff'.2 fun ε hε => by
    have hlim : Tendsto (fun t : ℝ => M * t ^ (σ + 1)) atTop (𝓝 0) := by
      have hconst : Tendsto (fun _ : ℝ => M) atTop (𝓝 M) := tendsto_const_nhds
      simpa using hconst.mul hlimPow
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hlim.eventually (gt_mem_nhds hε)).and
      (eventually_ge_atTop (4 * a)))
    exact ⟨N, fun n hn => (dist_comm (f n) (f N) ▸ hline (hN N le_rfl).2 hn).trans_lt
      (hN N le_rfl).1⟩
  obtain ⟨c, hlim⟩ := cauchySeq_tendsto_of_complete hf
  refine ⟨c, fun y hy hr => ?_⟩
  have hr0 : 0 < dist p y := (mul_pos (by norm_num : (0 : ℝ) < 32) ha).trans_le hr
  obtain ⟨e₀, he₀, he₀ν⟩ := perp_unit hd ν
  obtain ⟨e, he, heν, hye⟩ : ∃ e : Point d, ‖e‖ = 1 ∧ inner ℝ e ν = 0 ∧
      0 ≤ inner ℝ (y - p) e := by
    rw [real_inner_comm] at he₀ν
    by_cases h : 0 ≤ inner ℝ (y - p) e₀
    · exact ⟨e₀, he₀, he₀ν, h⟩
    · exact ⟨-e₀, by simpa, by simp [he₀ν], by simpa using le_of_not_ge h⟩
  let ray (t : ℝ) := y + t • e
  have hray (t : ℝ) (ht : 0 ≤ t) : ray t ∈ S := hin y hy e heν.le t ht
  have hclose : Tendsto (fun T => dist (f T) (u (ray T))) atTop (𝓝 0) := by
    let B := 3 * M * (1 / 4 : ℝ) ^ σ
    have hB : Tendsto (fun T : ℝ => B * T ^ (σ + 1)) atTop (𝓝 0) := by
      have hconst : Tendsto (fun _ : ℝ => B) atTop (𝓝 B) := tendsto_const_nhds
      simpa using hconst.mul hlimPow
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hB
    filter_upwards [eventually_ge_atTop (16 * a), eventually_ge_atTop (2 * dist p y)] with T hTa hTy
    rw [dist_comm]
    exact flat_join hν he heν hye hc ha hM (by linarith) hTa hTy hu hg
      (hray T (by linarith)) (hqs T (by linarith))
  have hlimRay : Tendsto (fun T => u (ray T)) atTop (𝓝 c) := hlim.congr_dist hclose
  have hconst : Tendsto (fun _ : ℝ => u y) atTop (𝓝 (u y)) := tendsto_const_nhds
  apply le_of_tendsto (hconst.sub hlimRay).norm
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  let r := dist p y
  have hsep (t : ℝ) (ht : t ∈ Icc r (r + T)) :
      y + (t - r) • e ∈ S ∧ (1 / 3 : ℝ) * t ≤ dist p (y + (t - r) • e) := by
    have hs : 0 ≤ t - r := sub_nonneg.mpr ht.1
    let x := ray (t - r)
    refine ⟨hray _ hs, ?_⟩
    have hxp : x - p = (y - p) + (t - r) • e := by dsimp [x, ray]; abel
    have hself : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
    have hi := abs_real_inner_le_norm (x - p) e
    rw [he, mul_one, ← dist_eq_norm, dist_comm x p, hxp, inner_add_left,
      real_inner_smul_left, hself, mul_one] at hi
    have hproj : t - r ≤ dist p x := by linarith [le_abs_self (inner ℝ (y - p) e + (t - r))]
    have hdist : dist x y = t - r := by simp [x, ray, dist_eq_norm, norm_smul, abs_of_nonneg hs, he]
    change (1 / 3 : ℝ) * t ≤ dist p x
    linarith [dist_triangle p x y]
  have hfar : 4 * a ≤ (1 / 3 : ℝ) * r := by dsimp [r]; linarith
  have hv : ‖e‖ ≤ 1 := he.le
  have hi := line_power ha hM (show σ ≤ 0 by linarith) hu hg (by norm_num : (0 : ℝ) < 1 / 3)
    (show r ≤ r + T by linarith) hfar hv hsep
  rw [show r + T - r = T by ring, one_mul, norm_sub_rev] at hi
  refine hi.trans ?_
  have hbound := integral_power_tail hr0 (show r ≤ r + T by linarith) hσ
  rw [hpow] at hbound
  calc
    _ ≤ (M * (1 / 3 : ℝ) ^ σ) * (dist p y) ^ (1 - (d : ℝ)) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by dsimp [σ]; ring

theorem LipDecayToConstant.proof : LipDecayToConstant.Stmt := by
  intro d Ω hd
  obtain ⟨L, κ, ρ, K₀, hL, hκ, hρ, hK₀, hκK₀, hpath⟩ := fixed_paths Ω hd
  let K : ℝ := max K₀ 32
  let ρ' := K₀ * ρ / K
  let σ := -(d : ℝ)
  let C := max (κ ^ σ) ((1 / 3 : ℝ) ^ σ)
  have h32 : 32 ≤ K := le_max_right _ _
  have hKK : K₀ ≤ K := le_max_left _ _
  have hK : 0 < K := by linarith
  have hρ' : 0 < ρ' := by dsimp [ρ']; positivity
  have hscale : 2 * K * ρ' = 2 * K₀ * ρ := by dsimp [ρ']; field_simp
  refine ⟨ρ', K, C, hρ', by linarith, (Real.rpow_pos_of_pos hκ _).trans_le (le_max_left _ _), ?_⟩
  intro D n _ hclass p hp
  by_cases hD : D = Ω.interior
  · subst D
    obtain ⟨z, hz, hpz, hpaths⟩ := hpath p hp
    refine ⟨z, fun _ => ⟨hz, hscale ▸ hpz⟩, ?_⟩
    intro m a M u ha _ hM hu hg
    refine ⟨u z, fun _ => rfl, ?_⟩
    intro y hy hr
    obtain ⟨w, hw, hyw, hwz, hs⟩ := hpaths y hy
    have hfar : 4 * a ≤ κ * dist p y := by
      rw [← hκK₀, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hKK ha.le).trans hr) hκ.le
    have hr0 : 0 < dist p y := (mul_pos hK ha).trans_le hr
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hσ : σ ≤ -2 := by dsimp [σ]; linarith
    refine (fixed_integral ha hM (show σ ≤ 0 by linarith) hκ (by linarith) hfar
      Ω.convex.closure hy (subset_closure hw) (subset_closure hz) hyw hwz hu hg hs).trans ?_
    have hb := integral_power_tail hr0 (show dist p y ≤ dist p y + 2 * L by linarith) hσ
    rw [show σ + 1 = 1 - (d : ℝ) by dsimp [σ]; ring] at hb
    calc
      _ ≤ (M * κ ^ σ) * (dist p y) ^ (1 - (d : ℝ)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = κ ^ σ * M * (dist p y) ^ (1 - (d : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hM) (by positivity)
  · refine ⟨p, fun h => (hD h).elim, ?_⟩
    have hf : ∃ ν : Point d, ‖ν‖ = 1 ∧ Convex ℝ (closure D) ∧
        ∀ x ∈ closure D, ∀ v : Point d, inner ℝ v ν ≤ 0 →
          ∀ t : ℝ, 0 ≤ t → x + t • v ∈ closure D := by
      rcases hclass with h | h | ⟨ν, b, hν, h⟩
      · exact (hD h).elim
      · obtain ⟨ν, hν, _⟩ := perp_unit hd (0 : Point d)
        rw [h, closure_univ]
        exact ⟨ν, hν, convex_univ, fun _ _ _ _ _ _ => mem_univ _⟩
      · rw [h, closed_halfSpace hν]
        refine ⟨ν, hν, ?_, ?_⟩
        · exact convex_halfSpace_le ⟨fun x y => inner_add_left x y ν, fun t x => real_inner_smul_left x ν t⟩ b
        · intro x hx v hv t ht
          change inner ℝ x ν ≤ b at hx
          change inner ℝ (x + t • v) ν ≤ b
          rw [inner_add_left, real_inner_smul_left]
          linarith [mul_nonpos_of_nonneg_of_nonpos ht hv]
    obtain ⟨ν, hν, hc, hin⟩ := hf
    intro m a M u ha _ hM hu hg
    obtain ⟨c, hb⟩ := flat_decay hd hν hp hc hin ha hM hu hg
    refine ⟨c, fun h => (hD h).elim, fun y hy hr => ?_⟩
    exact (hb y hy ((mul_le_mul_of_nonneg_right h32 ha.le).trans hr)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hM)
        (by positivity))

theorem LipDipoleValue.of_inputs (hgrad : LipDipoleGradient.Stmt) : LipDipoleValue.Stmt := by
  intro d Ω hd m ell M hell hM
  obtain ⟨ρ, K, Ct, hρ, hK, hCt, htail⟩ := LipDecayToConstant.proof Ω hd
  obtain ⟨Cg, hCg, hsolve⟩ := hgrad Ω hd m ell M hell hM
  let C := max Cg (Ct * Cg)
  have hCgC : Cg ≤ C := le_max_left _ _
  have hCtC : Ct * Cg ≤ C := le_max_right _ _
  refine ⟨ρ, K, C, hρ, hK, hCg.trans_le hCgC, ?_⟩
  intro A hA hAs hAb D n hDn hshape p a ε G hp ha hsmall hε hG₂ hG₀
  obtain ⟨u, W, hu, hW, hG₁, hg⟩ := hsolve A hA hAs hAb D n hDn p a ε G hp ha hε hG₂ hG₀
  have hGnorm : 0 ≤ normLp 1 (volume.restrict D) G := lpNorm_nonneg
  have huGrad : ∀ y ∈ closure D, 4 * a ≤ dist p y →
      ‖gradVec u y‖ ≤ Cg * (dist p y) ^ (-(d : ℝ)) * normLp 1 (volume.restrict D) G := by
    intro y hy hyr
    apply hg y hy hyr
    rcases hshape with h | h | h
    · exact Or.inr h
    · exact Or.inl ⟨by linarith, Or.inr (Or.inl h)⟩
    · exact Or.inl ⟨by linarith, Or.inr (Or.inr h)⟩
  obtain ⟨_, _, ht⟩ := htail D n hDn hshape p hp
  obtain ⟨c, _, huc⟩ := ht a (Cg * normLp 1 (volume.restrict D) G) u ha hsmall
    (mul_nonneg hCg.le hGnorm) hu.2.2.1 fun y hy hr => by
      convert huGrad y hy hr using 1
      ring
  refine ⟨u, W, c, hu, ⟨hW.1, hW.2.trans (mul_le_mul_of_nonneg_right hCgC lpNorm_nonneg)⟩,
    hG₁, fun y hy => ?_⟩
  intro r hr
  dsimp only [r] at hr ⊢
  constructor
  · refine (huc y hy hr).trans ?_
    calc
      _ = (Ct * Cg) * (dist p y) ^ (1 - (d : ℝ)) * normLp 1 (volume.restrict D) G := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCtC (by positivity)) hGnorm
  · have hr' : 4 * a ≤ dist p y := (mul_le_mul_of_nonneg_right hK ha.le).trans hr
    exact (huGrad y hy hr').trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCgC (by positivity)) hGnorm)

end BoundaryLayers
