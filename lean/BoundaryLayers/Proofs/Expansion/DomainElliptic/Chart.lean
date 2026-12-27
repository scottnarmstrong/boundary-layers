/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.DomainElliptic.Shear
public import BoundaryLayers.Defs.Expansion.Domain
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Boundary charts of a smooth bounded domain: a finite family of shears which flatten the boundary.
Expansion paper, Section 2.1. -/

@[expose] public section

open Set Filter Metric
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers.DomainElliptic

variable {d : ℕ}

/-- The domain is flattened by `S` in the ball of radius `δ` around `q`. -/
def Flattens (Ω : SmoothDomain d) (S : Shear d) (q : Point d) (δ : ℝ) : Prop :=
  ∀ x ∈ ball q δ, (x ∈ Ω.interior ↔ S.down x ∈ halfSpace S.ν 0)

theorem isOpen_interior (Ω : SmoothDomain d) : IsOpen Ω.interior := by
  obtain ⟨ρ, hρ, hset, -⟩ := Ω.definingFunction
  rw [hset]
  exact isOpen_lt hρ.continuous continuous_const

private theorem bounded_shift {g : Point d → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (P : Point d →L[ℝ] Point d) (c : Point d) (n : ℕ) :
    ∃ K : ℝ, ∀ x, ‖iteratedFDeriv ℝ n (fun x => g (P x + c)) x‖ ≤ K := by
  have hn : ((n : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by exact_mod_cast le_top
  obtain ⟨K, hK⟩ := (hc.iteratedFDeriv n).exists_bound_of_continuous
    (hg.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  have hg' : ContDiff ℝ ∞ (fun z => g (z + c)) := hg.comp (contDiff_id.add contDiff_const)
  refine ⟨K * ‖P‖ ^ n, fun x => ?_⟩
  have h : (fun x => g (P x + c)) = (fun z => g (z + c)) ∘ P := rfl
  rw [h, P.iteratedFDeriv_comp_right hg' x (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, iteratedFDeriv_comp_add_right]
  exact mul_le_mul_of_nonneg_right (hK _) (by positivity)

/-- Every boundary point has a flattening shear. -/
theorem exists_shear (Ω : SmoothDomain d) {q : Point d} (hq : q ∈ frontier Ω.interior) :
    ∃ S : Shear d, ∃ δ > 0, Flattens Ω S q δ := by
  obtain ⟨ρ, hρ, hset, hb⟩ := Ω.definingFunction
  obtain ⟨hρq, hν, c, hc, hder⟩ := hb q hq
  set ν := Ω.normal q with hνdef
  have hνν : inner ℝ ν ν = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
  have hcν : fderiv ℝ ρ q ν = c := by rw [hder, hνν, mul_one]
  have hρd : Differentiable ℝ ρ := hρ.differentiable (by simp)
  set F : Point d → Point d := fun x => x + (ρ x / c - inner ℝ (x - q) ν) • ν with hF
  have hFs : ContDiff ℝ ∞ F := contDiff_id.add (((hρ.div_const c).sub
    ((contDiff_id.sub contDiff_const).inner ℝ contDiff_const)).smul contDiff_const)
  set F' : Point d → Point d →L[ℝ] Point d := fun w => ContinuousLinearMap.id ℝ (Point d) +
    (c⁻¹ • fderiv ℝ ρ w - (innerSL ℝ ν)).smulRight ν with hF'
  have hF'app : ∀ w v, F' w v = v + (c⁻¹ * fderiv ℝ ρ w v - inner ℝ ν v) • ν := fun w v => rfl
  have hFd : ∀ w, HasFDerivAt F (F' w) w := by
    intro w
    have h1 := (hρd w).hasFDerivAt.const_smul c⁻¹
    have h2 : HasFDerivAt (fun x => inner ℝ (x - q) ν) (innerSL ℝ ν) w := by
      have h := (innerSL ℝ ν).hasFDerivAt.comp w ((hasFDerivAt_id w).sub_const q)
      rw [ContinuousLinearMap.comp_id] at h
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
      exact real_inner_comm _ _
    have h3 := (hasFDerivAt_id w).add ((h1.sub h2).smul_const ν)
    refine h3.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    simp [hF, div_eq_inv_mul]
  have hopen : IsOpen {w | 0 < fderiv ℝ ρ w ν} :=
    isOpen_lt continuous_const ((hρ.continuous_fderiv (by simp)).clm_apply continuous_const)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen q (by change 0 < _; rw [hcν]; exact hc)
  have hequiv : ∀ w ∈ ball q r, ∃ e : Point d ≃L[ℝ] Point d, (e : Point d →L[ℝ] Point d) = F' w := by
    intro w hw
    have hpos : 0 < fderiv ℝ ρ w ν := hball hw
    have hinj : Function.Injective (F' w : Point d →ₗ[ℝ] Point d) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      set t := c⁻¹ * fderiv ℝ ρ w v - inner ℝ ν v with ht
      have hv' : v = (-t) • ν := by
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_left hv
      have h0 : c⁻¹ * fderiv ℝ ρ w v = t + inner ℝ ν v := by rw [ht]; ring
      rw [hv', map_smul, real_inner_smul_right, hνν, smul_eq_mul] at h0
      have h1 : t = 0 := by
        have h2 : c⁻¹ * fderiv ℝ ρ w ν * t = 0 := by linear_combination -h0
        exact (mul_eq_zero.1 h2).resolve_left (mul_pos (inv_pos.2 hc) hpos).ne'
      rw [hv', h1, neg_zero, zero_smul]
    refine ⟨(LinearEquiv.ofInjectiveEndo (F' w : Point d →ₗ[ℝ] Point d) hinj).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun v => rfl⟩
  obtain ⟨e₀, he₀⟩ := hequiv q (mem_ball_self hr)
  have hF0 : HasFDerivAt F (e₀ : Point d →L[ℝ] Point d) q := he₀ ▸ hFd q
  have hn : ((⊤ : ℕ∞) : ℕ∞ω) ≠ 0 := by simp
  set e := hFs.contDiffAt.toOpenPartialHomeomorph F hF0 hn with he
  have hecoe : (e : Point d → Point d) = F :=
    hFs.contDiffAt.toOpenPartialHomeomorph_coe hF0 hn
  have hqs : q ∈ e.source := hFs.contDiffAt.mem_toOpenPartialHomeomorph_source hF0 hn
  have hFq : F q = q := by simp [hF, hρq]
  have hqt : q ∈ e.target := by
    have := e.map_source hqs
    rwa [hecoe, hFq] at this
  have hsq : e.symm q = q := by
    have := e.left_inv hqs
    rwa [hecoe, hFq] at this
  set V := e.target ∩ e.symm ⁻¹' ball q r with hV
  have hVo : IsOpen V := e.isOpen_inter_preimage_symm isOpen_ball
  have hqV : q ∈ V := ⟨hqt, by change e.symm q ∈ ball q r; rw [hsq]; exact mem_ball_self hr⟩
  have hsymm : ∀ y ∈ V, ContDiffAt ℝ ∞ e.symm y := by
    intro y hy
    obtain ⟨e₁, he₁⟩ := hequiv _ hy.2
    refine e.contDiffAt_symm (f₀' := e₁) hy.1 ?_ ?_
    · rw [hecoe, he₁]; exact hFd _
    · rw [hecoe]; exact hFs.contDiffAt
  set P : Point d →L[ℝ] Point d :=
    ContinuousLinearMap.id ℝ (Point d) - (innerSL ℝ ν).smulRight ν with hP
  set c₀ : Point d := inner ℝ q ν • ν with hc₀
  set M : Point d → Point d := fun x => P x + c₀ with hM
  have hMapp : ∀ x, M x = x - inner ℝ ν x • ν + inner ℝ q ν • ν := fun x => rfl
  have hMs : ContDiff ℝ ∞ M := P.contDiff.add contDiff_const
  have hMq : M q = q := by rw [hMapp, real_inner_comm, sub_add_cancel]
  have hMdist : ∀ x, ‖M x - q‖ ≤ ‖x - q‖ := by
    intro x
    have h : M x - q = (x - q) - inner ℝ ν (x - q) • ν := by
      rw [hMapp, inner_sub_right, sub_smul, real_inner_comm q]; abel
    have hsq : ‖(x - q) - inner ℝ ν (x - q) • ν‖ ^ 2 ≤ ‖x - q‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, hν, one_pow, mul_one,
        Real.norm_eq_abs, sq_abs, real_inner_comm (x - q)]
      nlinarith [sq_nonneg (inner ℝ ν (x - q))]
    rw [h]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  set H : Point d → ℝ := fun z => inner ℝ (e.symm (M z)) ν with hH
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 (hVo.preimage hMs.continuous) q
    (show M q ∈ V by rw [hMq]; exact hqV)
  let β : ContDiffBump q := ⟨ε / 3, ε / 2, by linarith, by linarith⟩
  set g : Point d → ℝ := fun z => β z * H z with hg
  have hHs : ∀ z ∈ ball q ε, ContDiffAt ℝ ∞ H z := fun z hz =>
    ((hsymm _ (hεV hz)).comp z hMs.contDiffAt).inner ℝ contDiffAt_const
  have hβsupp : tsupport (β : Point d → ℝ) ⊆ ball q ε := by
    rw [β.tsupport_eq]
    exact closedBall_subset_ball (show ε / 2 < ε by linarith)
  have hgs : ContDiff ℝ ∞ g := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ tsupport (β : Point d → ℝ)
    · exact β.contDiffAt.mul (hHs z (hβsupp hz))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(notMem_tsupport_iff_eventuallyEq.1 hz)] with y hy
      simp [hg, hy]
  have hgc : HasCompactSupport g := β.hasCompactSupport.mul_right
  have hMM : ∀ x (t : ℝ), M (x + t • ν) = M x := by
    intro x t
    rw [hMapp, hMapp, inner_add_right, real_inner_smul_right, hνν, mul_one, add_smul]
    abel
  let S : Shear d :=
    { ν := ν
      unit := hν
      a := fun x => g (M x)
      smooth := hgs.comp hMs
      along := fun x t => by rw [hMM]
      bound := fun n => bounded_shift hgs hgc P c₀ n }
  refine ⟨S, min (ε / 3) r, lt_min (by linarith) hr, fun x hx => ?_⟩
  rw [mem_ball, lt_min_iff, dist_eq_norm] at hx
  have hMx : M x ∈ closedBall q (ε / 3) := by
    rw [mem_closedBall, dist_eq_norm]
    exact (hMdist x).trans hx.1.le
  have hMxV : M x ∈ V := by
    have h : M x ∈ ball q ε := closedBall_subset_ball (by linarith) hMx
    have h' : M (M x) ∈ V := hεV h
    have hidem : M (M x) = M x := by
      have : M x = x + (inner ℝ q ν - inner ℝ ν x) • ν := by rw [hMapp, sub_smul]; abel
      conv_lhs => rw [this]
      exact hMM _ _
    rwa [hidem] at h'
  set w := e.symm (M x) with hw
  have haw : S.a x = inner ℝ w ν := by
    change β (M x) * H (M x) = _
    have hidem : M (M x) = M x := by
      have : M x = x + (inner ℝ q ν - inner ℝ ν x) • ν := by rw [hMapp, sub_smul]; abel
      conv_lhs => rw [this]
      exact hMM _ _
    rw [β.one_of_mem_closedBall hMx, one_mul]
    change inner ℝ (e.symm (M (M x))) ν = _
    rw [hidem]
  have hwball : w ∈ ball q r := hMxV.2
  have hFw : F w = M x := by
    have := e.right_inv hMxV.1
    rwa [hecoe] at this
  have hρw : ρ w = 0 := by
    have h := congrArg (fun z => inner ℝ z ν) hFw
    simp only [hF, hMapp, inner_add_left, inner_sub_left, real_inner_smul_left, hνν, mul_one,
      real_inner_comm x ν] at h
    have h' : ρ w / c = 0 := by linear_combination h
    exact (div_eq_zero_iff.1 h').resolve_right hc.ne'
  set T : ℝ := inner ℝ x ν - S.a x with hT
  have hxw : x = w + T • ν := by
    have h := hFw
    simp only [hF, hρw, zero_div, zero_sub, hMapp, inner_sub_left, real_inner_comm x ν] at h
    rw [hT, haw]
    linear_combination (norm := module) -h
  have hmono : StrictMonoOn (fun t : ℝ => ρ (w + t • ν)) ((fun t : ℝ => w + t • ν) ⁻¹' ball q r) := by
    have hconv : Convex ℝ ((fun t : ℝ => w + t • ν) ⁻¹' ball q r) := by
      have h : (fun t : ℝ => w + t • ν) = AffineMap.lineMap w (w + ν) := by
        funext t; simp [AffineMap.lineMap_apply_module', add_comm]
      rw [h]
      exact (convex_ball q r).affine_preimage _
    have hdt : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ρ (w + t • ν)) (fderiv ℝ ρ (w + t • ν) ν) t := by
      intro t
      have h2 : HasDerivAt (fun t : ℝ => w + t • ν) ν t := by
        simpa using ((hasDerivAt_id t).smul_const ν).const_add w
      exact (hρd _).hasFDerivAt.comp_hasDerivAt t h2
    refine strictMonoOn_of_deriv_pos hconv
      (fun t _ => (hdt t).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [(hdt t).deriv]
    exact hball (interior_subset (s := (fun t : ℝ => w + t • ν) ⁻¹' ball q r) ht)
  have h0 : (0 : ℝ) ∈ (fun t : ℝ => w + t • ν) ⁻¹' ball q r := by simpa using hwball
  have hTm : T ∈ (fun t : ℝ => w + t • ν) ⁻¹' ball q r := by
    change w + T • ν ∈ ball q r
    rw [← hxw, mem_ball, dist_eq_norm]
    exact hx.2
  have hsign : ρ x < 0 ↔ T < 0 := by
    have h := hmono.lt_iff_lt hTm h0
    simp only [← hxw, zero_smul, add_zero, hρw] at h
    exact h
  have hhalf : S.down x ∈ halfSpace S.ν 0 ↔ T < 0 := by
    change inner ℝ (x - S.a x • ν) ν < 0 ↔ T < 0
    rw [inner_sub_left, real_inner_smul_left, hνν, mul_one]
  rw [hhalf, ← hsign, hset]
  exact Iff.rfl

/-- A finite family of shears flattens the whole boundary, with a uniform radius. -/
theorem exists_atlas (Ω : SmoothDomain d) :
    ∃ (ι : Type) (_ : Fintype ι) (S : ι → Shear d), ∃ δ > 0,
      ∀ q ∈ frontier Ω.interior, ∃ i, Flattens Ω (S i) q δ := by
  have hcompact : IsCompact (frontier Ω.interior) :=
    Ω.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have h : ∀ q : frontier Ω.interior, ∃ S : Shear d, ∃ δ > 0, Flattens Ω S q δ :=
    fun q => exists_shear Ω q.2
  choose S δ hδ hflat using h
  obtain ⟨s, hs⟩ := hcompact.elim_finite_subcover
    (fun q : frontier Ω.interior => ball (q : Point d) (δ q))
    (fun _ => isOpen_ball) fun q hq => mem_iUnion.2 ⟨⟨q, hq⟩, mem_ball_self (hδ _)⟩
  obtain ⟨r, hr, hleb⟩ := lebesgue_number_lemma_of_metric (s := frontier Ω.interior)
    (c := fun q : s => ball ((q : frontier Ω.interior) : Point d) (δ q)) hcompact
    (fun _ => isOpen_ball) (by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hs hx)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩)
  refine ⟨s, inferInstance, fun i => S i, r, hr, fun q hq => ?_⟩
  obtain ⟨i, hi⟩ := hleb q hq
  exact ⟨i, fun x hx => hflat _ x (hi hx)⟩

end BoundaryLayers.DomainElliptic
