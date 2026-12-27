/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Main.Expansion
public import BoundaryLayers.Defs.Main.BoundaryNorms
import BoundaryLayers.Proofs.Expansion.Lower.Relative
import BoundaryLayers.Proofs.Expansion.Lower.Trace
import BoundaryLayers.Proofs.Expansion.Main.Data
import BoundaryLayers.Proofs.Expansion.Main.Basic
import BoundaryLayers.Proofs.Expansion.Collar.Main
import BoundaryLayers.Proofs.Expansion.Collar.CollarFacts
import BoundaryLayers.Proofs.Expansion.Flat.Corrector
import BoundaryLayers.Proofs.Expansion.Admissible.Exists
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The gradient of the solution has size `ε^(1/r-1)` in `L^r`. Expansion paper, proof of Proposition 1.3. -/

open MeasureTheory Set Filter Metric
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.ExpLower

variable {d m : ℕ}

/-- The second derivatives of the solution are at most of order `ε⁻²`, from the expansion with `J = 0`. -/
private theorem hessian_bound (hB : Expansion.Bounds.Stmt) (hS : Expansion.Solvable.Stmt)
    (Ω : SmoothDomain d) (col : Collar Ω) (ell : ℝ) (A : Coeff d m) (hd : 2 ≤ d)
    (hA : Elliptic ell A) (hAs : SmoothCoefficients A) {f g : TwoScale d m}
    (hf : SmoothDatum f) (hg : SmoothDatum g) :
    ∃ K > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ u, Solves Ω A f g ε u →
      ∀ x ∈ closure Ω.interior, ‖iteratedFDeriv ℝ 2 u x‖ ≤ K / ε ^ 2 := by
  obtain ⟨χ, hχ, -⟩ := Expansion.CorrectorExists.proof ell A hA hAs
  obtain ⟨H, Hs, ε₁, hε₁, hadm⟩ := Expansion.AdmissibleExists.proof Ω col hd 0
  obtain ⟨k, hk⟩ := hB (m := m) Ω col ell hd 0 2 1
  obtain ⟨M, hM⟩ := exists_coefficientBound hAs k
  obtain ⟨Nf, hNf⟩ := ExpMain.exists_dataBound Ω hf k
  obtain ⟨Ng, hNg⟩ := ExpMain.exists_boundaryDataBound col hg k
  obtain ⟨N, hN⟩ : ∃ N, N = max 1 (max Nf Ng) := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := hN ▸ le_max_left _ _
  have hNfN : DataBound Ω k N f := fun i hi x hx y =>
    (hNf i hi x hx y).trans (hN ▸ (le_max_left _ _).trans (le_max_right _ _))
  have hNgN : BoundaryDataBound col k N g := fun i hi x hx y =>
    (hNg i hi x hx y).trans (hN ▸ (le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨C, ε₂, hC, hε₂, hb⟩ := hk M H Hs
  have hN0 : 0 < N := by linarith
  refine ⟨2 * (C * N), by positivity, min ε₁ (min ε₂ 1),
    lt_min hε₁ (lt_min hε₂ one_pos), fun ε hε u hu => ?_⟩
  have hε0 := hε.1
  have h1 : ε ∈ Ioo 0 ε₁ := ⟨hε0, hε.2.trans_le (min_le_left _ _)⟩
  have h2 : ε ∈ Ioo 0 ε₂ :=
    ⟨hε0, hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hε1 : ε < 1 := hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨P, hP, -⟩ := hadm ε h1
  obtain ⟨E, hE, -⟩ := hS Ω col ell A χ hd hA hAs hχ 0 H Hs 1 ε ⟨hε0, hε1⟩ P hP f g hf hg
  obtain ⟨-, hV, hest⟩ := hb A χ hA hAs hM hχ f g N hf hg hNfN hNgN ε h2 P
    ⟨Hs, fun _ _ => le_rfl, hP⟩ E hE u hu
  obtain ⟨V, hVs, hVe⟩ := hV 0 le_rfl
  set w := approximation col ε 0 P E with hw
  have hwt : w = term col ε P E 0 := by
    funext x
    simp [hw, approximation]
  have hinterior : ∀ x ∈ Ω.interior, 1 * ‖iteratedFDeriv ℝ 2 u x‖ ≤ 2 * (C * N) / ε ^ 2 := by
    intro x hx
    rw [one_mul]
    have hopen := Collar.isOpen_domain Ω
    obtain ⟨U, hUo, hsub, hsm⟩ := hu.smooth
    have hux : ContDiffAt ℝ 2 u x :=
      (hsm.contDiffAt (hUo.mem_nhds (hsub (subset_closure hx)))).of_le
        (WithTop.coe_le_coe.2 le_top)
    obtain ⟨UV, hUVo, hVsub, hVsm⟩ := hVs
    have hwx : ContDiffAt ℝ 2 w x := by
      have hVx : ContDiffAt ℝ 2 V x :=
        (hVsm.contDiffAt (hUVo.mem_nhds (hVsub (subset_closure hx)))).of_le
          (WithTop.coe_le_coe.2 le_top)
      refine hVx.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hx] with y hy
      rw [hwt, hVe (subset_closure hy)]
    have hex : ContDiffAt ℝ 2 (fun x => u x - w x) x := hux.sub hwx
    have hsum : iteratedFDeriv ℝ 2 u x =
        iteratedFDeriv ℝ 2 (fun x => u x - w x) x + iteratedFDeriv ℝ 2 w x := by
      rw [← iteratedFDeriv_add_apply hex hwx]
      congr 2
      funext y
      simp
    obtain ⟨-, herr, hterm⟩ := hest x hx
    have he2 := herr 2 (by omega) le_rfl
    have ht2 := (hterm 0 le_rfl).2 2 (by omega) le_rfl
    rw [← hwt] at ht2
    have hdist : 0 ≤ Ω.dist x := infDist_nonneg
    have hweight : ε ^ 2 ≤ (ε + Ω.dist x) * ε ^ (2 - 1) := by
      rw [show 2 - 1 = 1 by rfl, pow_one, sq]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hdist) hε0.le
    have he : ‖iteratedFDeriv ℝ 2 (fun x => u x - w x) x‖ ≤ C * N / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      refine (mul_le_mul_of_nonneg_right hweight (norm_nonneg _)).trans (he2.trans ?_)
      exact mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one hε0.le hε1.le (by positivity))
    have ht : ‖iteratedFDeriv ℝ 2 w x‖ ≤ C * N / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      refine (mul_le_mul_of_nonneg_right hweight (norm_nonneg _)).trans (ht2.trans ?_)
      simp
    rw [hsum]
    refine (norm_add_le _ _).trans ((add_le_add he ht).trans_eq ?_)
    ring
  intro x hx
  obtain ⟨U, hUo, hsub, hsm⟩ := hu.smooth
  have := ExpMain.le_on_closure_of_smooth hUo hsub hsm 2 (c := 1)
    (b := 2 * (C * N) / ε ^ 2) hinterior x hx
  rwa [one_mul] at this

/-- The ball of radius `t` touching the boundary from inside at `p`. -/
private theorem interior_ball {Ω : SmoothDomain d} (col : Collar Ω) {p : Point d}
    (hp : p ∈ Ω.boundary) {t : ℝ} (ht : 0 < t) (htr : t < col.radius) :
    ball (p - t • Ω.normal p) t ⊆ Ω.interior ∧ ‖p - (p - t • Ω.normal p)‖ = t := by
  have habs : |t| < 2 * col.radius := by rw [abs_of_pos ht]; linarith
  obtain ⟨-, hdepth⟩ := col.inverse p hp t habs
  set a := p - t • Ω.normal p with ha
  have hpa : ‖p - a‖ = t := by
    rw [ha, sub_sub_cancel, norm_smul, Real.norm_of_nonneg ht.le, Collar.norm_normal_of_mem hp,
      mul_one]
  have hath : a ∈ thickening (2 * col.radius) Ω.boundary := by
    refine mem_thickening_iff.2 ⟨p, hp, ?_⟩
    rw [dist_comm, dist_eq_norm, hpa]
    linarith
  have hain : a ∈ Ω.interior := (col.coordinates a hath).2.2.2.2 (by rw [hdepth]; exact ht)
  have hinf : infDist a Ω.boundary = t := by
    rw [← col.abs_depth_eq_infDist hath, hdepth, abs_of_pos ht]
  refine ⟨?_, hpa⟩
  refine (convex_ball a t).isPreconnected.subset_left_of_subset_union (Collar.isOpen_domain Ω)
    (isClosed_closure (s := Ω.interior)).isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) ?_ ⟨a, mem_ball_self ht, hain⟩
  intro y hy
  by_cases hyi : y ∈ Ω.interior
  · exact Or.inl hyi
  refine Or.inr fun hyc => ?_
  have hyb : y ∈ Ω.boundary := by
    change y ∈ frontier Ω.interior
    rw [(Collar.isOpen_domain Ω).frontier_eq]
    exact ⟨hyc, hyi⟩
  have h1 := (infDist_le_dist_of_mem (x := a) hyb)
  rw [hinf, dist_comm] at h1
  exact absurd (mem_ball.1 hy) (not_lt.2 h1)

/-- There is a set of volume of order `ε` on which the gradient is of order `ε⁻¹`. -/
private theorem large_set (hB : Expansion.Bounds.Stmt) (hS : Expansion.Solvable.Stmt)
    (Ω : SmoothDomain d) (ell : ℝ) (A : Coeff d m) (hd : 2 ≤ d)
    (hA : Elliptic ell A) (hAs : SmoothCoefficients A) {f g : TwoScale d m}
    (hf : SmoothDatum f) (hg : SmoothDatum g) (hosc : Oscillates Ω g) :
    ∃ c₁ > 0, ∃ b > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ u, Solves Ω A f g ε u →
      ∃ S : Set (Point d), MeasurableSet S ∧ S ⊆ Ω.interior ∧
        ENNReal.ofReal (c₁ * ε) ≤ volume S ∧ ∀ x ∈ S, b / ε ≤ ‖fderiv ℝ u x‖ := by
  obtain ⟨col⟩ := Expansion.CollarExists.proof Ω hd
  have hρ := col.radius_pos
  obtain ⟨K, hK, ε₁, hε₁, hhess⟩ := hessian_bound hB hS Ω col ell A hd hA hAs hf hg
  obtain ⟨p₀, hp₀, hosc⟩ := hosc
  obtain ⟨Ng, hNg⟩ := ExpMain.exists_boundaryDataBound col hg 2
  obtain ⟨N, hN⟩ : ∃ N, N = max 1 Ng := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := hN ▸ le_max_left _ _
  have hNgN : BoundaryDataBound col 2 N g := fun i hi x hx y =>
    (hNg i hi x hx y).trans (hN ▸ le_max_right _ _)
  obtain ⟨β, hβ, C, hC, r, hr, ε₂, hε₂, -, htr⟩ := trace_points col hg hN1 hNgN hp₀ hosc
  set n := Ω.normal p₀ with hn
  have hn1 : ‖n‖ = 1 := Collar.norm_normal_of_mem hp₀
  have hn0 : n ≠ 0 := fun h => by simp [h] at hn1
  -- an orthonormal frame of the tangent plane
  set T : Submodule ℝ (Point d) := (ℝ ∙ n)ᗮ with hT
  obtain ⟨k, hkdef⟩ : ∃ k, k = Module.finrank ℝ T := ⟨_, rfl⟩
  have hkd : k + 1 = d := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ n)
    rw [finrank_span_singleton hn0, finrank_euclideanSpace_fin, ← hT, ← hkdef] at h1
    omega
  have hk0 : 0 < k := by omega
  obtain ⟨v, hvo, hvn⟩ : ∃ v : Fin k → Point d, Orthonormal ℝ v ∧ ∀ i, inner ℝ n (v i) = 0 := by
    subst hkdef
    refine ⟨fun i => (stdOrthonormalBasis ℝ T i : Point d),
      (stdOrthonormalBasis ℝ T).orthonormal.comp_linearIsometry T.subtypeₗᵢ, fun i => ?_⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (stdOrthonormalBasis ℝ T i).2
  obtain ⟨c₂, hc₂def⟩ : ∃ c₂, c₂ = β / (2 * K) := ⟨_, rfl⟩
  have hc₂ : 0 < c₂ := hc₂def ▸ by positivity
  obtain ⟨M, hMdef⟩ : ∃ M, M = 4 * C + 4 * c₂ := ⟨_, rfl⟩
  have hM : 0 < M := by rw [hMdef]; positivity
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  obtain ⟨V1, hV1def⟩ : ∃ V1, V1 = (volume (ball (0 : Point d) 1)).toReal := ⟨_, rfl⟩
  have hV1 : 0 < V1 := hV1def ▸ ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne'
    measure_ball_lt_top.ne
  refine ⟨(r / (2 * k * M)) ^ k * (c₂ / 2) ^ d * V1, by positivity, β / 2, by positivity,
    min ε₁ (min ε₂ (min (r / (k * M)) (col.radius / c₂))),
    lt_min hε₁ (lt_min hε₂ (lt_min (by positivity) (by positivity))), fun ε hε u hu => ?_⟩
  have hε0 := hε.1
  have h1 : ε ∈ Ioo 0 ε₁ := ⟨hε0, hε.2.trans_le (min_le_left _ _)⟩
  have h2 : ε ∈ Ioo 0 ε₂ :=
    ⟨hε0, hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have h3 : ε ≤ r / (k * M) := hε.2.le.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h4 : ε < col.radius / c₂ := hε.2.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨s, hsdef⟩ : ∃ s, s = M * ε := ⟨_, rfl⟩
  have hs : 0 < s := hsdef ▸ mul_pos hM hε0
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = c₂ * ε / 2 := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρdef]; positivity
  have hρr : ρ < col.radius := by
    rw [lt_div_iff₀ hc₂] at h4
    rw [hρdef]
    linarith
  -- the lattice of points in the tangent plane
  obtain ⟨L, hLdef⟩ : ∃ L, L = ⌊r / (k * s)⌋₊ := ⟨_, rfl⟩
  have hone : 1 ≤ r / (k * s) := by
    rw [le_div_iff₀ (by positivity), one_mul, hsdef]
    rw [le_div_iff₀ (by positivity)] at h3
    linarith
  have hLle : (L : ℝ) ≤ r / (k * s) := hLdef ▸ Nat.floor_le (by positivity)
  have hLge : r / (2 * k * M) / ε ≤ L := by
    have h5 := Nat.lt_floor_add_one (r / (k * s))
    rw [← hLdef] at h5
    have h6 : (1 : ℝ) ≤ L := by
      rw [hLdef]
      exact_mod_cast Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ r / (k * s) by simpa using hone)
    have e : r / (2 * k * M) / ε = r / (k * s) / 2 := by
      rw [hsdef]
      field_simp
    rw [e]
    linarith
  set z : (Fin k → Fin L) → Point d := fun a => ∑ i, (s * ((a i : ℕ) : ℝ)) • v i with hz
  have hzn : ∀ a, inner ℝ n (z a) = 0 := by
    intro a
    rw [hz, inner_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [inner_smul_right, hvn, mul_zero]
  have hzr : ∀ a, ‖z a‖ ≤ r := by
    intro a
    refine (norm_sum_le _ _).trans ?_
    have h5 : ∀ i, ‖(s * ((a i : ℕ) : ℝ)) • v i‖ ≤ s * L := by
      intro i
      rw [norm_smul, hvo.norm_eq_one, mul_one, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (a i).2.le) hs.le
    refine (Finset.sum_le_sum fun i _ => h5 i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [le_div_iff₀ (by positivity)] at hLle
    linarith
  have hsep : ∀ a a', a ≠ a' → s ≤ ‖z a - z a'‖ := by
    intro a a' hne
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    have h5 : inner ℝ (v i) (z a - z a') = s * ((a i : ℕ) : ℝ) - s * ((a' i : ℕ) : ℝ) := by
      rw [hz, inner_sub_right, hvo.inner_right_fintype, hvo.inner_right_fintype]
    have h6 := abs_real_inner_le_norm (v i) (z a - z a')
    rw [hvo.norm_eq_one, one_mul, h5, ← mul_sub, abs_mul, abs_of_pos hs] at h6
    refine le_trans (le_mul_of_one_le_right hs.le ?_) h6
    have h7 : ((a i : ℕ) : ℤ) - ((a' i : ℕ) : ℤ) ≠ 0 :=
      sub_ne_zero.2 fun h => hi (Fin.ext (by exact_mod_cast h))
    exact_mod_cast Int.one_le_abs h7
  obtain ⟨hpts, hexp⟩ := htr ε h2
  have hp : ∀ a, ∃ p ∈ Ω.boundary, ‖p - col.foot (p₀ + z a)‖ ≤ C * ε ∧
      β / ε ≤ ‖fderiv ℝ u p‖ := fun a =>
    hpts u hu.smooth hu.trace (z a) (hzn a) (hzr a)
  choose p hpb hpC hpD using hp
  set c : (Fin k → Fin L) → Point d := fun a => p a - ρ • Ω.normal (p a) with hc
  have hball : ∀ a, ball (c a) ρ ⊆ Ω.interior ∧ ‖p a - c a‖ = ρ := fun a =>
    interior_ball col (hpb a) hρ0 hρr
  have hdisj : Pairwise (Function.onFun Disjoint fun a => ball (c a) ρ) := by
    intro a a' hne
    refine ball_disjoint_ball ?_
    have h5 := hexp _ _ (hzn a) (hzn a') (hzr a) (hzr a')
    have h6 := hsep a a' hne
    have h7 : ‖col.foot (p₀ + z a) - col.foot (p₀ + z a')‖ ≤
        ‖col.foot (p₀ + z a) - p a‖ + ‖p a - c a‖ + ‖c a - c a'‖ + ‖c a' - p a'‖ +
          ‖p a' - col.foot (p₀ + z a')‖ := by
      simp only [← dist_eq_norm]
      refine (dist_triangle4 _ (p a) (c a) _).trans ?_
      have := dist_triangle4 (c a) (c a') (p a') (col.foot (p₀ + z a'))
      linarith
    rw [norm_sub_rev (col.foot (p₀ + z a)) (p a), norm_sub_rev (c a') (p a'), (hball a).2,
      (hball a').2] at h7
    rw [dist_eq_norm]
    have h8 := hpC a
    have h9 := hpC a'
    have e : s = 4 * (C * ε) + 8 * ρ := by rw [hsdef, hMdef, hρdef]; ring
    linarith
  refine ⟨⋃ a, ball (c a) ρ, MeasurableSet.iUnion fun _ => measurableSet_ball,
    iUnion_subset fun a => (hball a).1, ?_, ?_⟩
  · have hvol : ∀ a, volume (ball (c a) ρ) = ENNReal.ofReal (ρ ^ d * V1) := by
      intro a
      rw [Measure.addHaar_ball_of_pos volume (c a) hρ0, finrank_euclideanSpace_fin,
        ENNReal.ofReal_mul (by positivity), hV1def, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    rw [measure_iUnion hdisj fun _ => measurableSet_ball, tsum_fintype]
    simp only [hvol]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : (r / (2 * k * M)) ^ k * (c₂ / 2) ^ d * V1 * ε =
        (r / (2 * k * M) / ε) ^ k * (ρ ^ d * V1) := by
      have e1 : ρ = c₂ / 2 * ε := by rw [hρdef]; ring
      rw [e1, mul_pow (c₂ / 2), div_pow (r / (2 * k * M)) ε, ← hkd, pow_succ ε]
      field_simp
    rw [e, Nat.cast_pow]
    gcongr
  · intro x hx
    obtain ⟨a, ha⟩ := mem_iUnion.1 hx
    obtain ⟨U, hUo, hsub, hsm⟩ := hu.smooth
    have hcl : closedBall (c a) ρ ⊆ closure Ω.interior := by
      rw [← closure_ball (c a) hρ0.ne']
      exact closure_mono (hball a).1
    have hpmem : p a ∈ closedBall (c a) ρ := by
      rw [mem_closedBall, dist_eq_norm, (hball a).2]
    have hmv := (convex_closedBall (c a) ρ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fderiv ℝ u) (C := K / ε ^ 2) (x := x) (y := p a)
      (fun w hw => ((hsm.contDiffAt (hUo.mem_nhds (hsub (hcl hw)))).fderiv_right (m := 1)
        (WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero)
      (fun w hw => by
        rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
        exact hhess ε h1 u hu w (hcl hw))
      (ball_subset_closedBall ha) hpmem
    have hxp : ‖p a - x‖ ≤ c₂ * ε := by
      have h5 := norm_sub_le_norm_sub_add_norm_sub (p a) (c a) x
      rw [(hball a).2, ← dist_eq_norm (c a), dist_comm] at h5
      have h6 := mem_ball.1 ha
      linarith [show ρ + ρ = c₂ * ε by rw [hρdef]; ring]
    have h7 : K / ε ^ 2 * ‖p a - x‖ ≤ β / 2 / ε := by
      refine (mul_le_mul_of_nonneg_left hxp (by positivity)).trans_eq ?_
      rw [hc₂def]
      field_simp
    have h8 := norm_le_norm_add_norm_sub' (fderiv ℝ u (p a)) (fderiv ℝ u x)
    have h9 := hpD a
    have e : β / ε = β / 2 / ε + β / 2 / ε := by ring
    linarith

end BoundaryLayers.ExpLower

namespace BoundaryLayers

open ExpLower

/-- **The gradient of the solution has size `ε^(1/r-1)` in `L^r`** if the datum oscillates along the boundary.
Expansion paper, Proposition 1.3. -/
public theorem Expansion.GradientLower.of_inputs (hB : Expansion.Bounds.Stmt)
    (hS : Expansion.Solvable.Stmt) : Expansion.GradientLower.Stmt := by
  intro d m Ω ell A hd hA hAs f g hf hg hosc
  obtain ⟨c₁, hc₁, b, hb, ε₀, hε₀, hset⟩ := large_set hB hS Ω ell A hd hA hAs hf hg hosc
  refine ⟨b * min 1 c₁, mul_pos hb (lt_min one_pos hc₁), ε₀, hε₀, fun ε hε u hu r hr => ?_⟩
  have hε0 := hε.1
  obtain ⟨S, hSm, hSsub, hSvol, hSD⟩ := hset ε hε u hu
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  set t := r.toReal⁻¹ with ht
  have ht0 : 0 ≤ t := inv_nonneg.2 ENNReal.toReal_nonneg
  have ht1 : t ≤ 1 := by
    by_cases htop : r = ⊤
    · simp [ht, htop]
    · have : 1 ≤ r.toReal := by simpa using ENNReal.toReal_mono htop hr
      exact inv_le_one_of_one_le₀ this
  have hμS : (volume.restrict Ω.interior) S = volume S := by
    rw [Measure.restrict_apply hSm, inter_eq_left.2 hSsub]
  have hS0 : (volume.restrict Ω.interior) S ≠ 0 := by
    rw [hμS]
    exact ((ENNReal.ofReal_pos.2 (mul_pos hc₁ hε0)).trans_le hSvol).ne'
  have hmono : eLpNorm (S.indicator fun _ => b / ε) r (volume.restrict Ω.interior) ≤
      eLpNorm (fderiv ℝ u) r (volume.restrict Ω.interior) := by
    refine eLpNorm_mono_ae (aestronglyMeasurable_const.indicator hSm)
      (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, Real.norm_of_nonneg (div_pos hb hε0).le]
      exact hSD x hx
    · rw [indicator_of_notMem hx, norm_zero]
      exact norm_nonneg _
  refine le_trans ?_ hmono
  rw [eLpNorm_indicator_const' hSm.nullMeasurableSet hS0 hr0, hμS, one_div,
    ← ENNReal.toReal_inv, ENNReal.toReal_inv, ← ht,
    Real.enorm_of_nonneg (div_pos hb hε0).le]
  refine le_trans ?_ (mul_le_mul_right (ENNReal.rpow_le_rpow hSvol ht0) _)
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_pos hc₁ hε0).le ht0,
    ← ENNReal.ofReal_mul (div_pos hb hε0).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hmin : min 1 c₁ ≤ c₁ ^ t := by
    rcases le_total c₁ 1 with h | h
    · refine (min_le_right _ _).trans ?_
      conv_lhs => rw [← Real.rpow_one c₁]
      exact Real.rpow_le_rpow_of_exponent_ge hc₁ h ht1
    · exact (min_le_left _ _).trans (Real.one_le_rpow h ht0)
  have e : b * min 1 c₁ * ε ^ (t - 1) = b / ε * (min 1 c₁ * ε ^ t) := by
    rw [Real.rpow_sub_one hε0.ne']
    ring
  rw [e, Real.mul_rpow hc₁.le hε0.le]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmin (Real.rpow_nonneg hε0.le _))
    (div_pos hb hε0).le

end BoundaryLayers
