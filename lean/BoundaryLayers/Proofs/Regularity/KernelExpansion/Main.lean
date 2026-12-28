/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Cones
public import BoundaryLayers.Proofs.Regularity.KernelExpansion.Core
public import BoundaryLayers.Proofs.Regularity.KernelExpansion.Limit
public import BoundaryLayers.Proofs.Regularity.Series.Poles

import all BoundaryLayers.Proofs.Regularity.Interpolation.Separation

/-! The expansions of a kernel at the rational directions and at the badly approximated
ones. -/

open Set Filter
open scoped ContDiff Nat RealInnerProductSpace Topology

namespace BoundaryLayers.KernelExpansion

variable {D : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The radial coefficient of the normal in cap coordinates: `√(1 - r²) - 1 = r h(r)`. -/
private noncomputable def height (r : ℝ) : ℝ := -r / (√(1 - r ^ 2) + 1)

private theorem height_smooth : ContDiffOn ℝ ∞ height (Ioo (-1) 1) := by
  intro r hr
  have h1 : 0 < 1 - r ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hr.2) (neg_lt_iff_pos_add.mp hr.1)]
  have h2 : ContDiffAt ℝ ∞ (fun r : ℝ => √(1 - r ^ 2)) r :=
    (contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt h1.ne'
  have h3 : √(1 - r ^ 2) + 1 ≠ 0 := (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) one_pos).ne'
  exact ((contDiffAt_id.neg).div (h2.add contDiffAt_const) h3).contDiffWithinAt

private theorem mul_height {r : ℝ} (hr : r ^ 2 ≤ 1) : r * height r = √(1 - r ^ 2) - 1 := by
  have h1 : √(1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (by linarith)
  have h3 : √(1 - r ^ 2) + 1 ≠ 0 := (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) one_pos).ne'
  rw [height, mul_div_assoc', div_eq_iff h3]
  linear_combination -h1

/-- The coefficient of `r^p` in `h(r)^m`. -/
private noncomputable def coeff (m p : ℕ) : ℝ :=
  (p ! : ℝ)⁻¹ * iteratedDeriv p (fun r => height r ^ m) 0

/-- A multilinear map applied to arguments which depend smoothly on a parameter. -/
private theorem contDiffOn_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {i d : ℕ}
    {s : Set X} {T : X → Point d [×i]→L[ℝ] W} {v : X → Fin i → Point d}
    (hT : ContDiffOn ℝ ∞ T s) (hv : ∀ k, ContDiff ℝ ∞ fun x => v x k) :
    ContDiffOn ℝ ∞ (fun x => T x (v x)) s := by
  have he : (fun x => T x (v x)) =
      fun x => ∑ σ : Fin i → Fin d, (∏ k, v x k (σ k)) • T x (fun k => unit (σ k)) := by
    funext x
    have hm : v x = fun k => ∑ j : Fin d, v x k j • unit j := by
      funext k
      have h := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (v x k)
      simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at h
      exact h.symm
    conv_lhs => rw [hm]
    rw [(T x).map_sum]
    exact Finset.sum_congr rfl fun σ _ => (T x).map_smul_univ _ _
  rw [he]
  refine ContDiffOn.sum fun σ _ => ContDiffOn.smul (ContDiff.contDiffOn ?_) ?_
  · have h : ∀ k, ContDiff ℝ ∞ fun x => v x k (σ k) := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) (σ k)).contDiff.comp (hv k)
    exact contDiff_prod fun k _ => h k
  · exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => Point d) W
      (fun k => unit (σ k))).contDiff.comp_contDiffOn hT

/-- The cone at the rational direction itself, in cap coordinates. -/
private theorem term_cap {ν : Point (D + 1)} {e : Point D →ₗᵢ[ℝ] Point (D + 1)} (hν : ‖ν‖ = 1)
    (he : ∀ y, ⟪ν, e y⟫ = 0) (b : (ℝ × Point D) × Point (D + 1) → W) (y : Point (D + 1))
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {θ : Point D} (hθ : ‖θ‖ = 1) :
    term ν e b (capPoint ν e (r • θ), y) = r • b ((r, θ), y) := by
  have hn : ‖r • θ‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr.le, hθ, mul_one]
  have hsq : 0 < 1 - r ^ 2 := by nlinarith
  have hin : ⟪ν, capPoint ν e (r • θ)⟫ = √(1 - r ^ 2) := by
    rw [capPoint, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hν, he, hn]
    ring
  have h0 : tang e ν = 0 := by
    refine ext_inner_right ℝ fun z => ?_
    rw [tang, ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
    exact he z
  have h1 : tang e (e (r • θ)) = r • θ := DFunLike.congr_fun e.adjoint_comp_self (r • θ)
  have ht : tang e (capPoint ν e (r • θ)) = r • θ := by
    rw [capPoint, map_add, map_smul, h0, smul_zero, zero_add, h1]
  have hpos : 0 < ⟪ν, capPoint ν e (r • θ)⟫ := by
    rw [hin]
    exact Real.sqrt_pos.mpr hsq
  change capCone ν e (fun w => b (w, y)) (capPoint ν e (r • θ)) = _
  rw [capCone, ite_eq_left hpos]
  change cone 0 (fun w => b (w, y)) (tang e (capPoint ν e (r • θ))) = _
  rw [ht, cone, sub_zero, hn, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

private theorem term_pole {ν : Point (D + 1)} {e : Point D →ₗᵢ[ℝ] Point (D + 1)} (hν : ‖ν‖ = 1)
    (he : ∀ y, ⟪ν, e y⟫ = 0) (b : (ℝ × Point D) × Point (D + 1) → W) (y : Point (D + 1)) :
    term ν e b (ν, y) = 0 := by
  have h0 : tang e ν = 0 := by
    refine ext_inner_right ℝ fun z => ?_
    rw [tang, ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
    exact he z
  have hpos : 0 < ⟪ν, ν⟫ := by
    rw [real_inner_self_eq_norm_sq, hν]
    norm_num
  change capCone ν e (fun w => b (w, y)) ν = 0
  rw [capCone, ite_eq_left hpos]
  change cone 0 (fun w => b (w, y)) (tang e ν) = 0
  rw [h0, cone, sub_zero, norm_zero, zero_smul]

end BoundaryLayers.KernelExpansion

open BoundaryLayers.KernelExpansion in
public theorem BoundaryLayers.RegKernelExpansion.proof : BoundaryLayers.RegKernelExpansion.Stmt := by
  intro D C hD
  obtain ⟨A, hA0, hcore⟩ := core D C hD 1
  have hsc : ∀ m M : ℕ, ∃ a : ℝ, 0 ≤ a ∧ ∀ r ∈ Ioc (0 : ℝ) (1 / 2),
      |height r ^ m - ∑ p ∈ Finset.range (M + 1), coeff m p * r ^ p| ≤ a * r ^ (M + 1) :=
    fun m M => taylor_scalar (height_smooth.pow m) M
  choose As hAs0 hAs using hsc
  let C' : ℕ → ℝ := fun l => A l * 2 ^ (l + 1) +
    (∑ j ∈ Finset.range (l + 1), ∑ S : Finset (Fin j), As S.card (l - j) * A l) + |C l 0|
  refine ⟨C', ?_⟩
  intro W _ _ _ e K₀ B K hfr hK
  have hdir : ∀ k : Fin (D + 1) → ℤ, PrimitiveVector k → ‖direction k‖ = 1 := fun k hk =>
    Series.norm_direction hk
  have hheight : ∀ k : Fin (D + 1) → ℤ, PrimitiveVector k → 1 ≤ ‖lattice k‖ := fun k hk =>
    Interpolation.one_le_norm_lattice hk.1
  -- the sum over all primitive directions
  have hall : ∀ x y : Point (D + 1), ‖x‖ = 1 →
      HasSum (fun μ : {μ : Fin (D + 1) → ℤ // PrimitiveVector μ} =>
        term (direction μ.1) (e μ.1) (B μ.1) (x, y)) (K x y - K₀ (x, y)) :=
    fun x y hx => hK.hasSum x hx y
  constructor
  · intro k hk
    let N := ‖lattice k‖
    have hN : 1 ≤ N := hheight k hk
    have hN0 : 0 < N := by linarith
    let ν := direction k
    have hν : ‖ν‖ = 1 := hdir k hk
    have hsep : ∀ μ, PrimitiveVector μ → μ ≠ k →
        N⁻¹ * (‖lattice μ‖ ^ 1)⁻¹ ≤ ‖ν - direction μ‖ := by
      intro μ hμ hne
      have h : direction k = direction μ ∨
          (‖lattice k‖ * ‖lattice μ‖)⁻¹ ≤ ‖direction k - direction μ‖ :=
        (RegLatticeSeparation.proof (D + 1) k μ hk.1 hμ.1).1
      rw [pow_one, ← mul_inv]
      exact h.resolve_left fun h => hne (Series.primitive_direction_injective hk hμ h).symm
    obtain ⟨T, hTs, hTp, hTb, hTsum, hTr⟩ := hcore W e K₀ B K hfr hK ν N⁻¹ (fun μ => μ ≠ k) hν
      (inv_pos.mpr hN0) (inv_le_one_of_one_le₀ hN) hsep
    have hprof : Profile (B k) (fun j => |C j 0|) := by
      refine ⟨hK.profile k hk, fun j z hz => ?_, hK.support k hk⟩
      have h := hK.profile_bound k hk j 0 z hz
      rw [pow_zero, inv_one, mul_one] at h
      exact h.trans (le_abs_self _)
    obtain ⟨Q, hQs, hQp, hQ0, hQr⟩ := cone_expansion hprof (hK.profile_periodic k)
    -- the splitting off of the cone at `k`
    have hsplit : ∀ x y : Point (D + 1), ‖x‖ = 1 →
        K x y = (K₀ (x, y) + ∑' μ : Index D (fun μ => μ ≠ k),
          term (direction μ.1) (e μ.1) (B μ.1) (x, y)) + term ν (e k) (B k) (x, y) := by
      intro x y hx
      let k' : {μ : Fin (D + 1) → ℤ // PrimitiveVector μ} := ⟨k, hk⟩
      have h := (hall x y hx).update k' 0
      let f : Index D (fun μ => μ ≠ k) → {μ : Fin (D + 1) → ℤ // PrimitiveVector μ} :=
        fun μ => ⟨μ.1, μ.2.1⟩
      have hf : Function.Injective f := fun a b hab =>
        Subtype.ext (congrArg (fun z : {μ : Fin (D + 1) → ℤ // PrimitiveVector μ} => z.1) hab)
      have hsupp : Function.support (Function.update (fun μ : {μ : Fin (D + 1) → ℤ //
          PrimitiveVector μ} => term (direction μ.1) (e μ.1) (B μ.1) (x, y)) k' 0) ⊆ range f := by
        intro μ hμ
        have hne : μ ≠ k' := by
          intro h
          apply hμ
          rw [h, Function.update_self]
        exact ⟨⟨μ.1, μ.2, fun h => hne (Subtype.ext h)⟩, rfl⟩
      have h' := (hf.tsum_eq hsupp).trans h.tsum_eq
      have hc : (fun μ : Index D (fun μ => μ ≠ k) => Function.update (fun μ : {μ : Fin (D + 1) → ℤ //
          PrimitiveVector μ} => term (direction μ.1) (e μ.1) (B μ.1) (x, y)) k' 0 (f μ)) =
          fun μ => term (direction μ.1) (e μ.1) (B μ.1) (x, y) := by
        funext μ
        rw [Function.update_of_ne]
        exact fun h => μ.2.2
          (congrArg (fun z : {μ : Fin (D + 1) → ℤ // PrimitiveVector μ} => z.1) h)
      rw [hc] at h'
      rw [h']
      change K x y = K₀ (x, y) + (0 - term ν (e k) (B k) (x, y) + (K x y - K₀ (x, y))) +
        term ν (e k) (B k) (x, y)
      abel
    let V : (j : ℕ) → Finset (Fin j) → Point D × Point (D + 1) → W := fun j S x =>
      T j x.2 (S.piecewise (fun _ => ν) (fun _ => e k x.1))
    let F : ℕ → Point D × Point (D + 1) → W := fun q x =>
      ∑ j ∈ Finset.range (q + 1), ∑ S : Finset (Fin j), coeff S.card (q - j) • V j S x
    have hVs : ∀ j S, ContDiff ℝ ∞ (V j S) := by
      intro j S
      rw [← contDiffOn_univ]
      refine contDiffOn_apply ((hTs j).comp contDiff_snd).contDiffOn fun i => ?_
      by_cases hi : i ∈ S
      · simp only [Finset.piecewise_eq_of_mem _ _ _ hi]
        exact contDiff_const
      · simp only [Finset.piecewise_eq_of_notMem _ _ _ hi]
        exact (e k).toContinuousLinearMap.contDiff.comp contDiff_fst
    have hβ0 : ∀ θ y, F 0 (θ, y) + Q 0 (θ, y) = K ν y := by
      intro θ y
      have h := hTr 0 ν y hν
      rw [sub_self, norm_zero, zero_add, zero_pow one_ne_zero, mul_zero,
        norm_le_zero_iff, sub_eq_zero, Finset.sum_range_one] at h
      have hK' := hsplit ν y hν
      rw [term_pole hν (hfr k), add_zero, h] at hK'
      have hc : coeff 0 0 = 1 := by simp [coeff]
      have hF : F 0 (θ, y) = T 0 y (fun _ => 0) := by
        simp only [F, zero_add, Finset.sum_range_one, Finset.univ_unique, Finset.sum_singleton,
          Nat.sub_zero]
        rw [show (default : Finset (Fin 0)) = ∅ from Subsingleton.elim _ _, Finset.card_empty, hc,
          one_smul]
        exact congrArg (T 0 y) (Subsingleton.elim _ _)
      rw [hQ0, add_zero, hF, hK']
    refine ⟨fun q x => F q x + Q q x, fun q => ?_, fun q θ y z => ?_, hβ0, ?_⟩
    · refine ContDiffOn.add (ContDiff.contDiffOn ?_) (hQs q)
      exact ContDiff.sum fun j _ => ContDiff.sum fun S _ => (hVs j S).const_smul _
    · have h1 : F q (θ, y + lattice z) = F q (θ, y) := by
        have h2 : ∀ j, T j (y + lattice z) = T j y := fun j => hTp j y z
        simp only [F, V, h2]
      exact congrArg₂ (· + ·) h1 (hQp q θ y z)
    intro l r θ y hr hr2 hθ
    let n := capPoint ν (e k) (r • θ)
    have hrn : ‖r • θ‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr.le, hθ, mul_one]
    have hr1 : ‖r • θ‖ ≤ 1 := by rw [hrn]; linarith
    have hn : ‖n‖ = 1 := Series.norm_capPoint hν (hfr k) hr1
    have hdist : ‖n - ν‖ ≤ 2 * r := by
      have h := Series.dist_capPoint_le (e := e k) hν hr1
      rwa [hrn] at h
    have hw : n - ν = r • (height r • ν + e k θ) := by
      have h := mul_height (r := r) (by nlinarith)
      simp only [n, capPoint, hrn, map_smul, smul_add, smul_smul, h, sub_smul, one_smul]
      abel
    have hTw : ∀ j, T j y (fun _ => n - ν) =
        r ^ j • ∑ S : Finset (Fin j), height r ^ S.card • V j S (θ, y) := by
      intro j
      let base : Finset (Fin j) → Fin j → Point (D + 1) := fun S =>
        S.piecewise (fun _ => ν) (fun _ => e k θ)
      have h1 : T j y (fun _ => n - ν) =
          r ^ j • T j y ((fun _ => height r • ν) + fun _ => e k θ) := by
        have h := (T j y).map_smul_univ (fun _ => r) ((fun _ => height r • ν) + fun _ => e k θ)
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
        rw [← h, hw]
        rfl
      rw [h1, (T j y).map_add_univ]
      congr 1
      refine Finset.sum_congr rfl fun S _ => ?_
      have h2 : S.piecewise (fun _ => height r • ν) (fun _ => e k θ) =
          S.piecewise (fun i => height r • base S i) (base S) := by
        funext i
        by_cases hi : i ∈ S
        · simp [base, hi]
        · simp [base, hi]
      rw [h2, (T j y).map_piecewise_smul (fun _ => height r) (base S) S, Finset.prod_const]
    let G : W := K₀ (n, y) + ∑' μ : Index D (fun μ => μ ≠ k),
      term (direction μ.1) (e μ.1) (B μ.1) (n, y)
    have hdN : A l / N⁻¹ ^ l = A l * N ^ l := by rw [inv_pow, div_inv_eq_mul]
    have hNl : 1 ≤ N ^ l := one_le_pow₀ hN
    have part1 : ‖G - ∑ j ∈ Finset.range (l + 1), T j y (fun _ => n - ν)‖ ≤
        A l * 2 ^ (l + 1) * N ^ l * r ^ (l + 1) := by
      refine (hTr l n y hn).trans ?_
      rw [hdN]
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdist _)
        (mul_nonneg (hA0 l) (by positivity))).trans_eq ?_
      rw [mul_pow]
      ring
    have part2 : ‖(∑ j ∈ Finset.range (l + 1), T j y (fun _ => n - ν)) -
          ∑ q ∈ Finset.range (l + 1), r ^ q • F q (θ, y)‖ ≤
        (∑ j ∈ Finset.range (l + 1), ∑ S : Finset (Fin j), As S.card (l - j) * A l) * N ^ l *
          r ^ (l + 1) := by
      let f : ℕ → ℕ → W := fun j p =>
        ∑ S : Finset (Fin j), (coeff S.card p * r ^ (j + p)) • V j S (θ, y)
      have h1 : ∑ q ∈ Finset.range (l + 1), r ^ q • F q (θ, y) =
          ∑ j ∈ Finset.range (l + 1), ∑ p ∈ Finset.range (l - j + 1), f j p := by
        have h2 : ∀ q, r ^ q • F q (θ, y) = ∑ j ∈ Finset.range (q + 1), f j (q - j) := by
          intro q
          simp only [F, f, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun S _ => ?_
          rw [smul_smul, mul_comm, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
        rw [Finset.sum_congr rfl fun q _ => h2 q, Finset.sum_range_diag_flip (l + 1) f]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Nat.sub_add_comm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      rw [h1, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
      refine norm_sum_le_of_le _ fun j hj => ?_
      have hjl : j ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h3 : T j y (fun _ => n - ν) - ∑ p ∈ Finset.range (l - j + 1), f j p =
          ∑ S : Finset (Fin j), (r ^ j * (height r ^ S.card -
            ∑ p ∈ Finset.range (l - j + 1), coeff S.card p * r ^ p)) • V j S (θ, y) := by
        simp only [f]
        rw [hTw, Finset.sum_comm, Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [smul_smul, mul_sub, sub_smul, Finset.mul_sum, Finset.sum_smul]
        congr 1
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [pow_add, mul_left_comm]
      rw [h3, Finset.sum_mul, Finset.sum_mul]
      refine norm_sum_le_of_le _ fun S _ => ?_
      have hV : ‖V j S (θ, y)‖ ≤ A l * N ^ l := by
        refine ((T j y).le_opNorm _).trans ?_
        have h4 : ∏ i, ‖S.piecewise (fun _ => ν) (fun _ => e k θ) i‖ = 1 := by
          refine Finset.prod_eq_one fun i _ => ?_
          by_cases hi : i ∈ S
          · rw [Finset.piecewise_eq_of_mem _ _ _ hi, hν]
          · rw [Finset.piecewise_eq_of_notMem _ _ _ hi, (e k).norm_map, hθ]
        rw [h4, mul_one, ← hdN]
        exact hTb j l hjl y
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr.le _)]
      have h5 := hAs S.card (l - j) r ⟨hr, hr2⟩
      refine (mul_le_mul (mul_le_mul_of_nonneg_left h5 (pow_nonneg hr.le _)) hV (norm_nonneg _)
        (mul_nonneg (pow_nonneg hr.le _) (mul_nonneg (hAs0 _ _) (pow_nonneg hr.le _)))).trans_eq ?_
      have h6 : r ^ (l + 1) = r ^ j * r ^ (l - j + 1) := by
        rw [← pow_add]
        congr 1
        omega
      rw [h6]
      ring
    have part3 : ‖r • B k ((r, θ), y) - ∑ q ∈ Finset.range (l + 1), r ^ q • Q q (θ, y)‖ ≤
        |C l 0| * N ^ l * r ^ (l + 1) := by
      have hθ' : (θ, y) ∈ angles D :=
        ⟨⟨by rw [hθ]; norm_num, by rw [hθ]; norm_num⟩, mem_univ _⟩
      refine (hQr l (θ, y) hθ' r ⟨hr, hr2⟩).trans ?_
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (abs_nonneg _) hNl)
        (pow_nonneg hr.le _)
    have htotal : K n y - ∑ q ∈ Finset.range (l + 1), r ^ q • (F q (θ, y) + Q q (θ, y)) =
        (G - ∑ j ∈ Finset.range (l + 1), T j y (fun _ => n - ν)) +
        ((∑ j ∈ Finset.range (l + 1), T j y (fun _ => n - ν)) -
          ∑ q ∈ Finset.range (l + 1), r ^ q • F q (θ, y)) +
        (r • B k ((r, θ), y) - ∑ q ∈ Finset.range (l + 1), r ^ q • Q q (θ, y)) := by
      rw [hsplit n y hn, term_cap hν (hfr k) (B k) y hr (by linarith) hθ]
      simp only [smul_add, Finset.sum_add_distrib, G]
      abel
    change ‖K n y - ∑ q ∈ Finset.range (l + 1), r ^ q • (F q (θ, y) + Q q (θ, y))‖ ≤
      C' l * N ^ l * r ^ (l + 1)
    rw [htotal]
    refine (norm_add₃_le.trans (add_le_add (add_le_add part1 part2) part3)).trans_eq ?_
    simp only [C']
    ring
  · intro n₀ κ σ hn₀ hκ hsep
    let s := ⌈σ⌉₊
    obtain ⟨A', _, hcore'⟩ := core D C hD s
    let d := min κ 1
    have hd : 0 < d := lt_min hκ one_pos
    have hsep' : ∀ μ, PrimitiveVector μ → True →
        d * (‖lattice μ‖ ^ s)⁻¹ ≤ ‖n₀ - direction μ‖ := by
      intro μ hμ _
      have h1 := hheight μ hμ
      have h2 : (‖lattice μ‖ ^ s)⁻¹ ≤ ‖lattice μ‖ ^ (-σ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_neg (norm_nonneg _)]
        exact Real.rpow_le_rpow_of_exponent_le h1 (neg_le_neg (Nat.le_ceil σ))
      exact (mul_le_mul (min_le_left _ _) h2 (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _))
        hκ.le).trans (hsep μ hμ)
    obtain ⟨T, hTs, hTp, _, _, hTr⟩ := hcore' W e K₀ B K hfr hK n₀ d (fun _ => True) hn₀ hd
      (min_le_right _ _) hsep'
    refine ⟨fun l => A' l / d ^ l, T, hTs, hTp, fun l n y hn => ?_⟩
    let f : Index D (fun _ => True) → {μ : Fin (D + 1) → ℤ // PrimitiveVector μ} :=
      fun μ => ⟨μ.1, μ.2.1⟩
    have hf : Function.Injective f := fun a b hab =>
      Subtype.ext (congrArg (fun z : {μ : Fin (D + 1) → ℤ // PrimitiveVector μ} => z.1) hab)
    have h := (hf.tsum_eq (f := fun μ : {μ : Fin (D + 1) → ℤ // PrimitiveVector μ} =>
      term (direction μ.1) (e μ.1) (B μ.1) (n, y))
      (fun μ _ => ⟨⟨μ.1, μ.2, trivial⟩, rfl⟩)).trans (hall n y hn).tsum_eq
    have hKn : K n y = K₀ (n, y) + ∑' μ : Index D (fun _ => True),
        term (direction μ.1) (e μ.1) (B μ.1) (n, y) := by
      change (∑' μ : Index D (fun _ => True),
        term (direction μ.1) (e μ.1) (B μ.1) (n, y)) = _ at h
      rw [h]
      abel
    rw [hKn]
    exact hTr l n y hn
