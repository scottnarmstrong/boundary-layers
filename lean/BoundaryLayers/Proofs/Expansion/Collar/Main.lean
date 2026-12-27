/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.Collar.Boundary
public import BoundaryLayers.Statements.Main.Expansion
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Every smooth domain has a collar. Expansion paper, Section 2.1. -/

open Set Filter Metric
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers.Collar

variable {d : ℕ} {Ω : SmoothDomain d} {ρ : Point d → ℝ}

/-- A smooth cutoff equal to one on `(-∞, a]` and to zero on `[b, ∞)`. -/
private def step (a b t : ℝ) : ℝ := Real.smoothTransition ((b - t) / (b - a))

private theorem contDiff_step (a b : ℝ) : ContDiff ℝ ∞ (step a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

private theorem step_one {a b t : ℝ} (hab : a < b) (h : t ≤ a) : step a b t = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ (by linarith)]
  linarith

private theorem step_zero {a b t : ℝ} (hab : a < b) (h : b ≤ t) : step a b t = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

/-- A cutoff in the absolute value of the variable. -/
private theorem exists_even_cutoff {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ s, |s| ≤ a → f s = 1) ∧ ∀ s, b ≤ |s| → f s = 0 := by
  have h2 : a ^ 2 < b ^ 2 := by gcongr
  refine ⟨fun s => step (a ^ 2) (b ^ 2) (s ^ 2),
    (contDiff_step _ _).comp (contDiff_id.pow 2), fun s hs => ?_, fun s hs => ?_⟩
  · refine step_one h2 ?_
    rw [← sq_abs s]
    gcongr
  · refine step_zero h2 ?_
    rw [← sq_abs s]
    gcongr
    linarith

/-- The points `p - s n(p)` with small `s` have the single nearest point `p`. -/
private theorem unique_nearest (h : Defines Ω ρ) {K r : ℝ}
    (hK : ∀ p ∈ Ω.boundary, ∀ q ∈ Ω.boundary,
      |inner ℝ (Ω.normal p) (q - p)| ≤ K * ‖q - p‖ ^ 2)
    (hr : r * K ≤ 1 / 4) {p q : Point d} (hp : p ∈ Ω.boundary) (hq : q ∈ Ω.boundary)
    {s : ℝ} (hs : |s| < r) (hqp : q ≠ p) : |s| < dist (p - s • Ω.normal p) q := by
  rw [dist_eq_norm]
  have hw : 0 < ‖q - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hqp)
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  have e : p - s • Ω.normal p - q = -((q - p) + s • Ω.normal p) := by abel
  rw [e, norm_neg, norm_add_sq_real, real_inner_smul_right, norm_smul, h.norm_normal hp,
    mul_one, Real.norm_eq_abs, real_inner_comm]
  have h1 : |s * inner ℝ (Ω.normal p) (q - p)| ≤ ‖q - p‖ ^ 2 / 4 := by
    rw [abs_mul]
    calc |s| * |inner ℝ (Ω.normal p) (q - p)|
        ≤ r * (K * ‖q - p‖ ^ 2) := by
          exact mul_le_mul hs.le (hK p hp q hq) (abs_nonneg _) ((abs_nonneg s).trans hs.le)
      _ = (r * K) * ‖q - p‖ ^ 2 := by ring
      _ ≤ (1 / 4) * ‖q - p‖ ^ 2 := by gcongr
      _ = ‖q - p‖ ^ 2 / 4 := by ring
  have h2 := (abs_le.1 h1).1
  have h3 : 0 < ‖q - p‖ ^ 2 := by positivity
  linarith

private theorem dist_normal (h : Defines Ω ρ) {p : Point d} (hp : p ∈ Ω.boundary) (s : ℝ) :
    dist (p - s • Ω.normal p) p = |s| := by
  rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, h.norm_normal hp, mul_one,
    Real.norm_eq_abs]

private theorem infDist_normal (h : Defines Ω ρ) {r : ℝ}
    (huniq : ∀ p ∈ Ω.boundary, ∀ q ∈ Ω.boundary, ∀ s : ℝ, |s| < r → q ≠ p →
      |s| < dist (p - s • Ω.normal p) q)
    {p : Point d} (hp : p ∈ Ω.boundary) {s : ℝ} (hs : |s| < r) :
    infDist (p - s • Ω.normal p) Ω.boundary = |s| := by
  refine le_antisymm ((infDist_le_dist_of_mem hp).trans_eq (dist_normal h hp s)) ?_
  refine (le_infDist ⟨p, hp⟩).2 fun q hq => ?_
  by_cases hqp : q = p
  · rw [hqp, dist_normal h hp]
  · exact (huniq p hp q hq s hs hqp).le

/-- The side of the boundary on which `p - s n(p)` lies. -/
private theorem side (h : Defines Ω ρ) {r : ℝ}
    (huniq : ∀ p ∈ Ω.boundary, ∀ q ∈ Ω.boundary, ∀ s : ℝ, |s| < r → q ≠ p →
      |s| < dist (p - s • Ω.normal p) q)
    {p : Point d} (hp : p ∈ Ω.boundary) {s : ℝ} (hs : |s| < r) (hs0 : s ≠ 0) :
    (p - s • Ω.normal p ∈ Ω.interior ↔ 0 < s) := by
  set γ : ℝ → Point d := fun t => p - (t * s) • Ω.normal p with hγ
  have hγc : Continuous γ := by fun_prop
  have hconn : IsPreconnected (γ '' Ioc 0 1) := isPreconnected_Ioc.image _ hγc.continuousOn
  have hcover : γ '' Ioc 0 1 ⊆ Ω.interior ∪ (closure Ω.interior)ᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    have hts : |t * s| < r := by
      rw [abs_mul, abs_of_pos ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt hs
    have hnb : γ t ∉ Ω.boundary := by
      intro hb
      have h1 := infDist_normal h huniq hp hts
      rw [show p - (t * s) • Ω.normal p = γ t from rfl, infDist_zero_of_mem hb] at h1
      exact mul_ne_zero ht.1.ne' hs0 (abs_eq_zero.1 h1.symm)
    by_cases hi : γ t ∈ Ω.interior
    · exact Or.inl hi
    · refine Or.inr fun hc => hnb ?_
      change γ t ∈ frontier Ω.interior
      rw [(isOpen_domain Ω).frontier_eq]
      exact ⟨hc, hi⟩
  have hsub := hconn.subset_or_subset (isOpen_domain Ω) isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) hcover
  have h1mem : γ 1 ∈ γ '' Ioc 0 1 := mem_image_of_mem _ (right_mem_Ioc.2 one_pos)
  have h1 : γ 1 = p - s • Ω.normal p := by simp [hγ]
  -- the sign of `ρ` near `t = 0`
  obtain ⟨c, hc, hv⟩ := (h.2.2 p hp).2.2
  have hγd : HasDerivAt γ (-(s • Ω.normal p)) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).mul_const s).smul_const (Ω.normal p)).const_sub p
    simpa [hγ] using this
  have hγ0 : γ 0 = p := by simp [hγ]
  have hfd : HasFDerivAt ρ (fderiv ℝ ρ p) (γ 0) := by
    rw [hγ0]
    exact (h.differentiable p).hasFDerivAt
  have hργ := hfd.comp_hasDerivAt 0 hγd
  have hval : fderiv ℝ ρ p (-(s • Ω.normal p)) = -(s * c) := by
    rw [map_neg, map_smul, hv, real_inner_self_eq_norm_sq, h.norm_normal hp, smul_eq_mul]
    ring
  rw [hval] at hργ
  have hslope := hργ.tendsto_slope_zero_right
  have hIoc : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  have h0 : ρ (γ 0) = 0 := by rw [hγ0]; exact h.apply_boundary hp
  rcases lt_or_gt_of_ne hs0 with hneg | hpos
  · refine iff_of_false (fun hi => ?_) (not_lt.2 hneg.le)
    have hpos' : (0 : ℝ) < -(s * c) := neg_pos.2 (mul_neg_of_neg_of_pos hneg hc)
    obtain ⟨t, ht, htI⟩ := ((hslope.eventually_const_lt hpos').and hIoc).exists
    have hρt : 0 < ρ (γ t) := by
      simp only [Function.comp_apply, zero_add, h0, sub_zero, smul_eq_mul] at ht
      exact pos_of_mul_pos_right ht (inv_nonneg.2 htI.1.le)
    rcases hsub with hin | hout
    · have := hin (mem_image_of_mem γ htI)
      rw [h.2.1] at this
      exact (lt_asymm hρt this).elim
    · exact hout h1mem (by rw [h1]; exact subset_closure hi)
  · refine iff_of_true ?_ hpos
    have hneg' : -(s * c) < 0 := neg_neg_of_pos (mul_pos hpos hc)
    obtain ⟨t, ht, htI⟩ := ((hslope.eventually_lt_const hneg').and hIoc).exists
    have hρt : ρ (γ t) < 0 := by
      simp only [Function.comp_apply, zero_add, h0, sub_zero, smul_eq_mul] at ht
      exact neg_of_mul_neg_right ht (inv_nonneg.2 htI.1.le)
    rcases hsub with hin | hout
    · rw [← h1]
      exact hin h1mem
    · refine (hout (mem_image_of_mem γ htI) (subset_closure ?_)).elim
      rw [h.2.1]
      exact hρt

/-- Smooth local inverse of `(p, s) ↦ (p - s N p, ρ p)`. -/
private theorem local_coordinates (h : Defines Ω ρ) {p₀ : Point d} (hp : p₀ ∈ Ω.boundary) {s₀ : ℝ}
    (hs : ‖s₀ • fderiv ℝ (unitGrad ρ) p₀‖ < 1) :
    ∃ g : Point d × ℝ → Point d × ℝ,
      ContDiffAt ℝ ∞ g (p₀ - s₀ • Ω.normal p₀, 0) ∧
      g (p₀ - s₀ • Ω.normal p₀, 0) = (p₀, s₀) ∧
      ∀ᶠ y in 𝓝 (p₀ - s₀ • Ω.normal p₀, (0 : ℝ)),
        (g y).1 - (g y).2 • unitGrad ρ (g y).1 = y.1 ∧ ρ (g y).1 = y.2 := by
  obtain ⟨N, hNdef⟩ : ∃ N, N = unitGrad ρ := ⟨_, rfl⟩
  rw [← hNdef] at hs
  set Φ : Point d × ℝ → Point d × ℝ := fun y => (y.1 - y.2 • N y.1, ρ y.1) with hΦ
  have hreg := h.fderiv_ne_zero hp
  have hNc : ContDiffAt ℝ ∞ N p₀ := hNdef ▸ h.contDiffAt_unitGrad hreg
  have hΦc : ContDiffAt ℝ ∞ Φ (p₀, s₀) := by
    have h1 : ContDiffAt ℝ ∞ (fun y : Point d × ℝ => N y.1) (p₀, s₀) :=
      hNc.comp (p₀, s₀) contDiffAt_fst
    exact (contDiffAt_fst.sub (contDiffAt_snd.smul h1)).prodMk
      (h.1.contDiffAt.comp (p₀, s₀) contDiffAt_fst)
  set DN := fderiv ℝ N p₀ with hDN
  set F := ContinuousLinearMap.fst ℝ (Point d) ℝ with hF
  set S := ContinuousLinearMap.snd ℝ (Point d) ℝ with hS
  set L : (Point d × ℝ) →L[ℝ] (Point d × ℝ) :=
    (F - (s₀ • DN.comp F + S.smulRight (N p₀))).prod ((fderiv ℝ ρ p₀).comp F) with hL
  have hNd : HasFDerivAt N DN p₀ := (hNc.differentiableAt (by simp)).hasFDerivAt
  have hΦd : HasFDerivAt Φ L (p₀, s₀) := by
    have h1 : HasFDerivAt (fun y : Point d × ℝ => N y.1) (DN.comp F) (p₀, s₀) :=
      hNd.comp (p₀, s₀) hasFDerivAt_fst
    have h2 : HasFDerivAt (fun y : Point d × ℝ => ρ y.1) ((fderiv ℝ ρ p₀).comp F) (p₀, s₀) :=
      (h.differentiable p₀).hasFDerivAt.comp (p₀, s₀) (hasFDerivAt_fst (p := (p₀, s₀)))
    exact (hasFDerivAt_fst.sub (hasFDerivAt_snd.smul h1)).prodMk h2
  have hNp : N p₀ = Ω.normal p₀ := hNdef ▸ h.unitGrad_eq hp
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun y hy => ?_
    obtain ⟨v, t⟩ := y
    have h1 : v - (s₀ • DN v + t • N p₀) = 0 := congrArg Prod.fst hy
    have h2 : fderiv ℝ ρ p₀ v = 0 := congrArg Prod.snd hy
    obtain ⟨c, hc, hv⟩ := (h.2.2 p₀ hp).2.2
    have h3 : inner ℝ (N p₀) v = 0 := by
      rw [hv, ← hNp] at h2
      exact (mul_eq_zero.1 h2).resolve_left hc.ne'
    have h4 : t = 0 := by
      have := congrArg (fun w => inner ℝ (N p₀) w) h1
      have h5 : inner ℝ (N p₀) (DN v) = 0 := by
        rw [hDN, hNdef]
        exact h.inner_fderiv_unitGrad hreg v
      have h6 : inner ℝ (N p₀) (N p₀) = (1 : ℝ) := by
        rw [real_inner_self_eq_norm_sq, hNdef, Defines.norm_unitGrad hreg, one_pow]
      simpa only [inner_sub_right, inner_add_right, real_inner_smul_right, h3, h5, h6,
        inner_zero_right, mul_zero, zero_add, mul_one, zero_sub, neg_eq_zero] using this
    rw [h4, zero_smul, add_zero, sub_eq_zero] at h1
    have h7 : ‖v‖ ≤ ‖s₀ • DN‖ * ‖v‖ := by
      conv_lhs => rw [h1]
      exact (s₀ • DN).le_opNorm v
    have h8 : ‖v‖ = 0 := by
      by_contra hv0
      have : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv0)
      exact absurd h7 (not_le.2 (mul_lt_of_lt_one_left this hs))
    rw [norm_eq_zero.1 h8, h4]
    rfl
  set e : (Point d × ℝ) ≃L[ℝ] (Point d × ℝ) :=
    (LinearEquiv.ofInjectiveEndo (L : (Point d × ℝ) →ₗ[ℝ] (Point d × ℝ)) hinj).toContinuousLinearEquiv
    with he
  have hΦe : HasFDerivAt Φ (e : (Point d × ℝ) →L[ℝ] (Point d × ℝ)) (p₀, s₀) := by
    have : (e : (Point d × ℝ) →L[ℝ] (Point d × ℝ)) = L := by
      exact ContinuousLinearMap.ext fun _ => rfl
    rw [this]
    exact hΦd
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hval : Φ (p₀, s₀) = (p₀ - s₀ • Ω.normal p₀, 0) := by
    simp only [hΦ, hNp, h.apply_boundary hp]
  have hst := hΦc.hasStrictFDerivAt' hΦe hn
  refine ⟨hΦc.localInverse hΦe hn, ?_, ?_, ?_⟩
  · rw [← hval]
    exact hΦc.to_localInverse hΦe hn
  · rw [← hval]
    exact hΦc.localInverse_apply_image hΦe hn
  · rw [← hval, ← hNdef]
    have := hst.eventually_right_inverse
    filter_upwards [this] with y hy
    exact ⟨congrArg Prod.fst hy, congrArg Prod.snd hy⟩

private theorem exists_collar (h : Defines Ω ρ) (hne : Ω.boundary.Nonempty) :
    Nonempty (Collar Ω) := by
  classical
  obtain ⟨K, hK0, hK⟩ := h.quadratic hne
  have hDN : ContinuousOn (fun p => ‖fderiv ℝ (unitGrad ρ) p‖) Ω.boundary := by
    intro p hp
    have := (h.contDiffAt_unitGrad (h.fderiv_ne_zero hp)).fderiv_right (m := ∞) (by simp)
    exact this.continuousAt.norm.continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_boundary Ω).exists_bound_of_continuousOn hDN
  set M' := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  set r : ℝ := 1 / (8 * (K + M' + 1)) with hr
  have hr0 : 0 < r := by positivity
  have h8 : r * (8 * (K + M' + 1)) = 1 := by
    rw [hr]
    field_simp
  have hrK : 2 * r * K ≤ 1 / 4 := by
    nlinarith only [h8, mul_nonneg hr0.le hM'0, hr0]
  have hrM : 2 * r * M' < 1 := by
    nlinarith only [h8, mul_nonneg hr0.le hK0, hr0]
  have huniq : ∀ p ∈ Ω.boundary, ∀ q ∈ Ω.boundary, ∀ s : ℝ, |s| < 2 * r → q ≠ p →
      |s| < dist (p - s • Ω.normal p) q :=
    fun p hp q hq s hs hqp => unique_nearest h hK hrK hp hq hs hqp
  set foot : Point d → Point d := fun x =>
    if hx : ∃ q ∈ Ω.boundary, infDist x Ω.boundary = dist x q then hx.choose else x with hfoot
  set depth : Point d → ℝ := fun x =>
    if x ∈ Ω.interior then infDist x Ω.boundary else -infDist x Ω.boundary with hdepth
  have inverse : ∀ p ∈ Ω.boundary, ∀ s : ℝ, |s| < 2 * r →
      foot (p - s • Ω.normal p) = p ∧ depth (p - s • Ω.normal p) = s := by
    intro p hp s hs
    have hinf := infDist_normal h huniq hp hs
    constructor
    · have hx : ∃ q ∈ Ω.boundary,
          infDist (p - s • Ω.normal p) Ω.boundary = dist (p - s • Ω.normal p) q :=
        ⟨p, hp, by rw [hinf, dist_normal h hp]⟩
      simp only [hfoot, dite_eq_left hx]
      obtain ⟨hq, hqd⟩ := hx.choose_spec
      by_contra hne'
      have := huniq p hp _ hq s hs hne'
      rw [← hqd, hinf] at this
      exact lt_irrefl _ this
    · simp only [hdepth, hinf]
      rcases eq_or_ne s 0 with rfl | hs0
      · simp
      have := side h huniq hp hs hs0
      split_ifs with hi
      · exact abs_of_pos (this.1 hi)
      · rw [abs_of_nonpos (not_lt.1 (mt this.2 hi)), neg_neg]
  have coords : ∀ x ∈ thickening (2 * r) Ω.boundary,
      foot x ∈ Ω.boundary ∧ |depth x| < 2 * r ∧ x = foot x - depth x • Ω.normal (foot x) ∧
        (x ∈ Ω.interior ↔ 0 < depth x) := by
    intro x hx
    rw [mem_thickening_iff_infDist_lt hne] at hx
    obtain ⟨q, hq, hqd⟩ := exists_nearest hne x
    obtain ⟨t, hxt, ht⟩ := h.eq_add_smul_normal (x := x) hq
      (fun z hz => hqd ▸ infDist_le_dist_of_mem hz)
    have hx' : x = q - (-t) • Ω.normal q := by rw [neg_smul, sub_neg_eq_add]; exact hxt
    have htr : |(-t)| < 2 * r := by rw [abs_neg, ht, ← hqd]; exact hx
    obtain ⟨hf, hdp⟩ := inverse q hq (-t) htr
    rw [← hx'] at hf hdp
    refine ⟨by rw [hf]; exact hq, by rw [hdp]; exact htr, by rw [hf, hdp]; exact hx',
      fun hi => ?_, fun hpos => ?_⟩
    · have hpos : 0 < infDist x Ω.boundary :=
        ((isCompact_boundary Ω).isClosed.notMem_iff_infDist_pos hne).1
          fun hb => notMem_interior_of_mem_boundary hb hi
      simpa only [hdepth, ite_eq_left hi] using hpos
    · by_contra hi
      simp only [hdepth, ite_eq_right hi] at hpos
      linarith [infDist_nonneg (x := x) (s := Ω.boundary)]
  have smooth : ∀ x₀ ∈ thickening (2 * r) Ω.boundary,
      ContDiffAt ℝ ∞ foot x₀ ∧ ContDiffAt ℝ ∞ depth x₀ := by
    intro x₀ hx₀
    obtain ⟨hp, hsr, hx, -⟩ := coords x₀ hx₀
    set p₀ := foot x₀ with hp₀
    set s₀ := depth x₀ with hs₀
    have hop : ‖s₀ • fderiv ℝ (unitGrad ρ) p₀‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs]
      have h1 : ‖fderiv ℝ (unitGrad ρ) p₀‖ ≤ M' :=
        le_trans (le_of_eq (norm_norm _).symm) ((hM p₀ hp).trans (le_max_left _ _))
      exact (mul_le_mul hsr.le h1 (norm_nonneg _) (by positivity)).trans_lt hrM
    obtain ⟨g, hgc, hg0, hgr⟩ := local_coordinates h hp hop
    rw [← hx] at hgc hg0 hgr
    have hι : ContDiffAt ℝ ∞ (fun x : Point d => (x, (0 : ℝ))) x₀ :=
      contDiffAt_id.prodMk contDiffAt_const
    have hG : ContDiffAt ℝ ∞ (fun x => g (x, 0)) x₀ := hgc.comp x₀ hι
    have ht : Tendsto (fun x => g (x, 0)) (𝓝 x₀) (𝓝 (p₀, s₀)) := by
      have := hG.continuousAt.tendsto
      rwa [hg0] at this
    have h1 : ∀ᶠ x in 𝓝 x₀, fderiv ℝ ρ (g (x, 0)).1 ≠ 0 :=
      ht.fst_nhds.eventually (h.isOpen_regular.mem_nhds (h.fderiv_ne_zero hp))
    have h2 : ∀ᶠ x in 𝓝 x₀, |(g (x, 0)).2| < 2 * r :=
      ht.snd_nhds.abs.eventually_lt_const hsr
    have h3 : ∀ᶠ x in 𝓝 x₀, foot x = (g (x, 0)).1 ∧ depth x = (g (x, 0)).2 := by
      filter_upwards [hι.continuousAt.tendsto.eventually hgr, h1, h2] with x hx1 hx2 hx3
      have hb := h.mem_boundary hx1.2 hx2
      have := inverse _ hb _ hx3
      rwa [← h.unitGrad_eq hb, hx1.1] at this
    exact ⟨(contDiffAt_fst.comp x₀ hG).congr_of_eventuallyEq (h3.mono fun x hx => hx.1),
      (contDiffAt_snd.comp x₀ hG).congr_of_eventuallyEq (h3.mono fun x hx => hx.2)⟩
  obtain ⟨ζ, hζ, hζ1, hζ0⟩ := exists_even_cutoff (a := r / 4) (b := r / 2)
    (by positivity) (by linarith)
  obtain ⟨κ, hκ, hκ1, hκ0⟩ := exists_even_cutoff (a := 5 * r / 8) (b := 7 * r / 8)
    (by positivity) (by linarith)
  exact ⟨{
    radius := r
    radius_pos := hr0
    foot := foot
    depth := depth
    smooth := ⟨fun x hx => (smooth x hx).1.contDiffWithinAt,
      fun x hx => (smooth x hx).2.contDiffWithinAt⟩
    coordinates := coords
    inverse := inverse
    ζ := ζ
    κ := κ
    η := step 1 2
    smooth_cutoffs := ⟨hζ, hκ, contDiff_step 1 2⟩
    ζ_spec := ⟨hζ1, hζ0⟩
    κ_spec := ⟨hκ1, hκ0⟩
    η_spec := ⟨fun t ht => step_one one_lt_two ht, fun t ht => step_zero one_lt_two ht⟩ }⟩

end BoundaryLayers.Collar

namespace BoundaryLayers

/-- Normal coordinates and cutoffs exist for every smooth domain. Expansion paper, Section 2.1. -/
public theorem Expansion.CollarExists.proof : Expansion.CollarExists.Stmt := by
  intro d Ω hd
  obtain ⟨ρ, hρ⟩ := Collar.exists_defines Ω
  exact Collar.exists_collar hρ (Collar.nonempty_boundary Ω (by omega))

end BoundaryLayers
