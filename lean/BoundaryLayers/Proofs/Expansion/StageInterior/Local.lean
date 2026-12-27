/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.StageInterior.Steps
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Analysis.Normed.Operator.Prod

/-! Step 5 (the local estimate for `v_j`) and Step 6 (the flux and the cell function of the next order) of the proof
of Proposition 7.1. -/

open MeasureTheory Set Filter Metric
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers.StageInterior

variable {d m : ℕ}

/-! ## Step 5 -/

private theorem normLp_ball_le {S : Set (Point d)} {x : Point d} {ρ B : ℝ} (hρ : 0 < ρ) (hB : 0 ≤ B)
    (hS : S ⊆ ball x ρ) (hSm : MeasurableSet S) {u : Field d m} (hu : ∀ y ∈ S, ‖u y‖ ≤ B) :
    normLp 2 (volume.restrict S) u ≤
      ρ ^ ((d : ℝ) / 2) * Real.sqrt (volume (ball (0 : Point d) 1)).toReal * B := by
  set V := volume (ball (0 : Point d) 1) with hV
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  have hvol : volume (ball x ρ) = ENNReal.ofReal (ρ ^ d) * V := by
    rw [hV, Measure.addHaar_ball_of_pos volume x hρ, finrank_euclideanSpace_fin]
  have h2 : (ENNReal.ofReal (ρ ^ d) * V) ^ (2 : ℝ)⁻¹ * ENNReal.ofReal B ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVt)) ENNReal.ofReal_ne_top
  have h3 : normLp 2 (volume.restrict S) u ≤
      ((ENNReal.ofReal (ρ ^ d) * V) ^ (2 : ℝ)⁻¹ * ENNReal.ofReal B).toReal := by
    have e : exponent 2 = 2 := by simp [exponent]
    unfold normLp
    rw [e]
    by_cases hm : AEStronglyMeasurable u (volume.restrict S)
    · rw [← toReal_eLpNorm]
      refine ENNReal.toReal_mono h2 ?_
      refine (eLpNorm_le_of_ae_bound (p := 2) (C := B) hm
        ((ae_restrict_iff' hSm).2 (Eventually.of_forall hu))).trans ?_
      rw [Measure.restrict_apply_univ, ← hvol, show (2 : ENNReal).toReal = 2 by simp]
      gcongr
    · rw [lpNorm_of_not_aestronglyMeasurable hm]
      exact ENNReal.toReal_nonneg
  refine h3.trans_eq ?_
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hρ.le d),
    ENNReal.toReal_ofReal hB, Real.mul_rpow (pow_nonneg hρ.le d) ENNReal.toReal_nonneg, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
  norm_num [div_eq_mul_inv]

private theorem le_on_closure_ball {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {O S : Set (Point d)}
    {x : Point d} {ρ B c : ℝ} {u : Point d → F} (hu : SmoothNear (closure O) u) {i : ℕ}
    (h : ∀ y ∈ O ∩ ball x ρ, c * ‖iteratedFDeriv ℝ i u y‖ ≤ B) (hS : S = closure O ∩ ball x ρ) :
    ∀ y ∈ S, c * ‖iteratedFDeriv ℝ i u y‖ ≤ B := by
  rintro y hy
  rw [hS] at hy
  have hy' : y ∈ closure (O ∩ ball x ρ) := by
    rw [inter_comm]
    exact isOpen_ball.inter_closure ⟨hy.2, hy.1⟩
  have : (𝓝[O ∩ ball x ρ] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hy'
  have hc : ContinuousAt (fun z => c * ‖iteratedFDeriv ℝ i u z‖) y := by
    have h1 : ContDiffAt ℝ ∞ u y := Stages.smoothNear_contDiffAt hu hy.1
    exact continuousAt_const.mul
      (h1.continuousAt_iteratedFDeriv (mod_cast le_top)).norm
  exact le_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall h)

/-- The constant of the local estimate, in the form in which it is used. -/
@[expose] public def LocalConstant (Ω : SmoothDomain d) (m r k : ℕ) (ell M C : ℝ) : Prop :=
  ∀ (B : Coeff d m) (p : Point d) (s : ℝ) (F h u : Field d m) (F₀ h₀ : ℝ),
    p ∈ closure Ω.interior → 0 < s → s ≤ 1 → Elliptic ell B →
    SmoothCoeffNear (closure Ω.interior ∩ Metric.ball p s) B →
    ScaledCoeffBound k s (closure Ω.interior ∩ Metric.ball p s) M B →
    SmoothNear (closure (Ω.interior ∩ Metric.ball p s)) u →
    SmoothNear (closure Ω.interior ∩ Metric.ball p s) F → SmoothNear (closure Ω.interior ∩ Metric.ball p s) h →
    ScaledDerivBound k s (closure Ω.interior ∩ Metric.ball p s) F₀ F →
    ScaledDerivBound k s (closure Ω.interior ∩ Metric.ball p s) h₀ h →
    0 ≤ F₀ → 0 ≤ h₀ →
    EqOn (ellipticOp B u) F (Ω.interior ∩ Metric.ball p s) → EqOn u h (Ω.boundary ∩ Metric.ball p s) →
    ScaledDerivBound r s (closure Ω.interior ∩ Metric.ball p (s / 2))
      (C * (s ^ (-(d : ℝ) / 2) * normLp 2 (volume.restrict (Ω.interior ∩ Metric.ball p s)) u +
        s ^ 2 * F₀ + h₀)) u

/-- Step 5 at one point: the local estimate in the ball of radius `ρ`, for a constant tensor. -/
public theorem local_step {Ω : SmoothDomain d} {r k : ℕ} {ell M C : ℝ} (hloc : LocalConstant Ω m r k ell M C)
    (hC : 0 ≤ C) {H : Tensor d m} (hH : Elliptic ell (fun _ => H)) (hHb : ∀ i j α β, |H i j α β| ≤ M)
    {x : Point d} (hx : x ∈ closure Ω.interior) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {v G : Field d m}
    (hv : SmoothNear (closure Ω.interior) v) (hG : (Ω.boundary ∩ ball x ρ).Nonempty →
      SmoothNear (closure Ω.interior ∩ ball x ρ) G)
    (hvG : EqOn v G Ω.boundary) {Sv F₁ Gt : ℝ} (hSv : 0 ≤ Sv) (hF₁ : 0 ≤ F₁) (hGt : 0 ≤ Gt)
    (hsup : ∀ y ∈ closure Ω.interior, ‖v y‖ ≤ Sv)
    (hF : ∀ i ≤ k, ∀ y ∈ Ω.interior ∩ ball x ρ,
      ρ ^ (i + 2) * ‖iteratedFDeriv ℝ i (ellipticOp (fun _ => H) v) y‖ ≤ F₁)
    (hGb : (Ω.boundary ∩ ball x ρ).Nonempty → ∀ i ≤ k, ∀ y ∈ closure Ω.interior ∩ ball x ρ,
      ρ ^ i * ‖iteratedFDeriv ℝ i G y‖ ≤ Gt) :
    ∀ i ≤ r, ρ ^ i * ‖iteratedFDeriv ℝ i v x‖ ≤
      C * (Real.sqrt (volume (ball (0 : Point d) 1)).toReal * Sv + F₁ + Gt) := by
  classical
  intro i hi
  set h : Field d m := if (Ω.boundary ∩ ball x ρ).Nonempty then G else 0 with hh
  set h₀ : ℝ := if (Ω.boundary ∩ ball x ρ).Nonempty then Gt else 0 with hh0
  have hh0le : h₀ ≤ Gt := by
    rw [hh0]
    split
    · exact le_rfl
    · exact hGt
  have hh0nn : 0 ≤ h₀ := by
    rw [hh0]
    split
    · exact hGt
    · exact le_rfl
  have hFs : SmoothNear (closure Ω.interior) (ellipticOp (fun _ => H) v) := source_smooth H hv
  have hsmh : SmoothNear (closure Ω.interior ∩ ball x ρ) h := by
    rw [hh]
    split
    · rename_i hne
      exact hG hne
    · exact Stages.smoothNear_of_contDiff contDiff_const
  have hhb : ScaledDerivBound k ρ (closure Ω.interior ∩ ball x ρ) h₀ h := by
    intro a ha y hy
    by_cases hne : (Ω.boundary ∩ ball x ρ).Nonempty
    · rw [hh, hh0, ite_eq_left hne, ite_eq_left hne]
      exact hGb hne a ha y hy
    · rw [hh, hh0, ite_eq_right hne, ite_eq_right hne]
      have : iteratedFDeriv ℝ a (0 : Field d m) y = 0 := by
        rw [iteratedFDeriv_zero]
        rfl
      rw [this, norm_zero, mul_zero]
  have hFb : ScaledDerivBound k ρ (closure Ω.interior ∩ ball x ρ) (F₁ / ρ ^ 2)
      (ellipticOp (fun _ => H) v) := by
    intro a ha
    refine le_on_closure_ball hFs (fun y hy => ?_) rfl
    rw [le_div_iff₀ (pow_pos hρ 2)]
    refine le_trans (le_of_eq ?_) (hF a ha y hy)
    rw [pow_add]
    ring
  have hbd : EqOn v h (Ω.boundary ∩ ball x ρ) := by
    intro y hy
    rw [hh, ite_eq_left ⟨y, hy⟩]
    exact hvG hy.1
  have hcoef : ScaledCoeffBound k ρ (closure Ω.interior ∩ ball x ρ) M (fun _ => H) := by
    intro a b α β n _ y _
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact hHb a b α β
    · rw [iteratedFDeriv_const_of_ne (𝕜 := ℝ) h0.ne', Pi.zero_apply, norm_zero, mul_zero]
      exact (abs_nonneg _).trans (hHb a b α β)
  have key := hloc (fun _ => H) x ρ (ellipticOp (fun _ => H) v) h v (F₁ / ρ ^ 2) h₀ hx hρ hρ1 hH
    (fun _ _ _ _ => Stages.smoothNear_of_contDiff contDiff_const) hcoef
    (smoothNear_mono hv (closure_mono inter_subset_left)) (smoothNear_mono hFs inter_subset_left) hsmh hFb hhb
    (div_nonneg hF₁ (sq_nonneg _)) hh0nn (fun _ _ => rfl) hbd
  have hxm : x ∈ closure Ω.interior ∩ ball x (ρ / 2) := ⟨hx, mem_ball_self (by positivity)⟩
  refine (key i hi x hxm).trans (mul_le_mul_of_nonneg_left ?_ hC)
  have hL := normLp_ball_le (x := x) (S := Ω.interior ∩ ball x ρ) (u := v) hρ hSv inter_subset_right
    ((Collar.isOpen_domain Ω).inter isOpen_ball).measurableSet (fun y hy => hsup y (subset_closure hy.1))
  have h1 : ρ ^ (-(d : ℝ) / 2) * normLp 2 (volume.restrict (Ω.interior ∩ ball x ρ)) v ≤
      Real.sqrt (volume (ball (0 : Point d) 1)).toReal * Sv := by
    refine (mul_le_mul_of_nonneg_left hL (Real.rpow_nonneg hρ.le _)).trans_eq ?_
    have e : ρ ^ (-(d : ℝ) / 2) * ρ ^ ((d : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hρ, neg_div, neg_add_cancel, Real.rpow_zero]
    linear_combination (Real.sqrt (volume (ball (0 : Point d) 1)).toReal * Sv) * e
  have h2 : ρ ^ 2 * (F₁ / ρ ^ 2) = F₁ := by
    field_simp
  rw [h2]
  exact add_le_add (add_le_add h1 le_rfl) hh0le

/-! ## Step 6 -/

/-- A bound of `v` with the length `s`, as a bound of a function of `(x,y)`. -/
public theorem jet_fst {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {v : Point d → F} {x : Point d}
    {s M : ℝ} {n : ℕ} (hv : SmoothNear ({x} : Set (Point d)) v)
    (h : JetBound (s • ContinuousLinearMap.id ℝ (Point d)) n {x} (fun _ => M) v) :
    JetBound (slowScale d (Point d) s) n ({x} ×ˢ univ) (fun _ => M) (fun z => v z.1) := by
  have h1 := h.comp_dir_of_norm_le_one (ContinuousLinearMap.fst ℝ (Point d) (Point d))
    ((ContinuousLinearMap.norm_fst_le ..))
  have h2 := h1.comp_linear hv (ContinuousLinearMap.fst ℝ (Point d) (Point d)) (slowScale d (Point d) s)
    (by ext z <;> simp [slowScale])
  exact h2.mono_set fun z hz => hz.1

/-- A bound of a function of the fast variable. -/
public theorem jet_snd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : Point d → F} {M s : ℝ} {n : ℕ}
    (hu : ContDiff ℝ ∞ u) (h : JetBound (ContinuousLinearMap.id ℝ (Point d)) n univ (fun _ => M) u)
    (S : Set (Point d × Point d)) : JetBound (slowScale d (Point d) s) n S (fun _ => M) (fun z => u z.2) := by
  have h1 := h.comp_dir_of_norm_le_one (ContinuousLinearMap.snd ℝ (Point d) (Point d))
    ((ContinuousLinearMap.norm_snd_le ..))
  have h2 := h1.comp_linear (Stages.smoothNear_of_contDiff hu) (ContinuousLinearMap.snd ℝ (Point d) (Point d))
    (slowScale d (Point d) s) (by ext z <;> simp [slowScale])
  exact h2.mono_set fun z _ => mem_univ _

private theorem smoothNear_derivCoord_fst {v : Field d m} {x : Point d} (hv : SmoothNear ({x} : Set (Point d)) v)
    (k : Fin d) : SmoothNear (({x} : Set (Point d)) ×ˢ (univ : Set (Point d))) fun z => derivCoord k v z.1 :=
  (hv.fderiv_apply (BoundaryLayers.basis k)).comp_mapsTo (ψ := Prod.fst)
    (Stages.smoothNear_of_contDiff contDiff_fst) fun _ hz => hz.1

private theorem jet_derivCoord {v : Field d m} {x : Point d} (hv : SmoothNear ({x} : Set (Point d)) v)
    {s M : ℝ} (hs : 0 < s) {n : ℕ} (h : JetBound (s • ContinuousLinearMap.id ℝ (Point d)) (n + 1) {x} (fun _ => M) v)
    (k : Fin d) : JetBound (slowScale d (Point d) s) n ({x} ×ˢ univ) (fun _ => M / s)
      (fun z => derivCoord k v z.1) := by
  have h1 := h.fderiv_apply' hv (BoundaryLayers.basis k) (BoundaryLayers.basis k) hs (by simp)
  have e : ‖(BoundaryLayers.basis k : Point d)‖ = 1 := by simp [BoundaryLayers.basis]
  have h2 : JetBound (s • ContinuousLinearMap.id ℝ (Point d)) n {x} (fun _ => M / s) (derivCoord k v) := by
    refine h1.mono fun _ _ => le_of_eq ?_
    rw [e]
    ring
  exact jet_fst (hv.fderiv_apply (BoundaryLayers.basis k)) h2

private theorem smoothNear_firstCell_point {χ : Corrector d m} (hχ : ∀ k β, ContDiff ℝ ∞ (χ k β)) {v : Field d m}
    {x : Point d} (hv : SmoothNear ({x} : Set (Point d)) v) :
    SmoothNear (({x} : Set (Point d)) ×ˢ (univ : Set (Point d))) (firstCell χ v) := by
  unfold firstCell
  refine SmoothNear.finset_sum _ fun k _ => SmoothNear.finset_sum _ fun β _ => ?_
  exact ((smoothNear_derivCoord_fst hv k).clm_comp (PiLp.proj 2 (fun _ : Fin m => ℝ) β)).bilinear
    (Stages.smoothNear_of_contDiff ((hχ k β).comp contDiff_snd)) (ContinuousLinearMap.lsmul ℝ ℝ)

private theorem jet_firstCell {χ : Corrector d m} (hχ : ∀ k β, ContDiff ℝ ∞ (χ k β)) {v : Field d m} {x : Point d}
    (hv : SmoothNear ({x} : Set (Point d)) v) {s M Cχ : ℝ} (hs : 0 < s) {n : ℕ}
    (h : JetBound (s • ContinuousLinearMap.id ℝ (Point d)) (n + 1) {x} (fun _ => M) v)
    (hχb : ∀ k β, JetBound (ContinuousLinearMap.id ℝ (Point d)) n univ (fun _ => Cχ) (χ k β)) :
    JetBound (slowScale d (Point d) s) n ({x} ×ˢ univ) (fun _ => d * m * 2 ^ n * Cχ * M / s)
      (firstCell χ v) := by
  have hsm : ∀ (k : Fin d) (β : Fin m), SmoothNear (({x} : Set (Point d)) ×ˢ (univ : Set (Point d)))
      fun z : Point d × Point d => derivCoord k v z.1 β := fun k β =>
    (smoothNear_derivCoord_fst hv k).clm_comp (PiLp.proj 2 (fun _ : Fin m => ℝ) β)
  have hsχ : ∀ (k : Fin d) (β : Fin m), SmoothNear (({x} : Set (Point d)) ×ˢ (univ : Set (Point d)))
      fun z : Point d × Point d => χ k β z.2 := fun k β =>
    Stages.smoothNear_of_contDiff ((hχ k β).comp contDiff_snd)
  have h1 : ∀ (k : Fin d) (β : Fin m), JetBound (slowScale d (Point d) s) n ({x} ×ˢ univ)
      (fun _ => 2 ^ n * (M / s) * Cχ) (fun z => derivCoord k v z.1 β • χ k β z.2) := by
    intro k β
    have ha : JetBound (slowScale d (Point d) s) n ({x} ×ˢ univ) (fun _ => M / s)
        (fun z => derivCoord k v z.1 β) := by
      have h2 := (jet_derivCoord hv hs h k).clm_comp (smoothNear_derivCoord_fst hv k)
        (PiLp.proj 2 (fun _ : Fin m => ℝ) β)
      refine h2.mono fun z hz => ?_
      have hn : ‖(PiLp.proj 2 (fun _ : Fin m => ℝ) β : Value m →L[ℝ] ℝ)‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
        rw [one_mul]
        exact PiLp.norm_apply_le w β
      exact mul_le_of_le_one_left ((jet_derivCoord hv hs h k).nonneg hz) hn
    exact ha.smul (jet_snd (hχ k β) (hχb k β) _) (hsm k β) (hsχ k β)
  have h3 : ∀ k : Fin d, JetBound (slowScale d (Point d) s) n ({x} ×ˢ univ)
      (fun _ => ∑ _β : Fin m, 2 ^ n * (M / s) * Cχ) (fun z => ∑ β, derivCoord k v z.1 β • χ k β z.2) :=
    fun k => JetBound.finset_sum Finset.univ (fun β _ => h1 k β)
      (fun β _ => (hsm k β).bilinear (hsχ k β) (ContinuousLinearMap.lsmul ℝ ℝ))
  have h4 := JetBound.finset_sum Finset.univ (fun k _ => h3 k) (fun k _ => SmoothNear.finset_sum _
    (fun β _ => (hsm k β).bilinear (hsχ k β) (ContinuousLinearMap.lsmul ℝ ℝ)))
  refine h4.mono fun _ _ => le_of_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Step 6 at one point: the flux and the next cell function, from bounds of `v`, of the cell function and of its
flux. -/
public theorem product_step {χ : Corrector d m} (hχ : ∀ k β, ContDiff ℝ ∞ (χ k β)) {A : Coeff d m}
    (hA : SmoothCoefficients A) {v : Field d m} {x : Point d} (hv : SmoothNear ({x} : Set (Point d)) v)
    {c : TwoScale d m} {Pc : Fin d → TwoScale d m}
    (hc : SmoothNear (({x} : Set (Point d)) ×ˢ (univ : Set (Point d))) c)
    (hPc : ∀ i, SmoothNear (({x} : Set (Point d)) ×ˢ (univ : Set (Point d))) (Pc i))
    {s M Cχ Ma Bc : ℝ} (hs : 0 < s) {r : ℕ}
    (h : JetBound (s • ContinuousLinearMap.id ℝ (Point d)) (r + 2) {x} (fun _ => M) v)
    (hχb : ∀ k β, JetBound (ContinuousLinearMap.id ℝ (Point d)) (r + 1) univ (fun _ => Cχ) (χ k β))
    (hAb : ∀ i j α β, JetBound (ContinuousLinearMap.id ℝ (Point d)) r univ (fun _ => Ma) (fun y => A y i j α β))
    (hcb : JetBound (slowScale d (Point d) s) r ({x} ×ˢ univ) (fun _ => Bc) c)
    (hPb : ∀ i, JetBound (slowScale d (Point d) s) r ({x} ×ˢ univ) (fun _ => Bc) (Pc i)) (ε : ℝ) :
    (∀ i, JetBound (slowScale d (Point d) s) r ({x} ×ˢ univ)
      (fun _ => Bc + 2 ^ r * d * m ^ 2 * Ma * (M / s + d * m * 2 ^ (r + 1) * Cχ * M / s))
      (fun z => Pc i z + act (A z.2) (fun k => derivCoord k v z.1 + fastD k (firstCell χ v) z) i)) ∧
    JetBound (slowScale d (Point d) s) r ({x} ×ˢ univ)
      (fun _ => |ε| * (Bc + d * m * 2 ^ r * Cχ * M / s)) (fun z => ε • (c z + firstCell χ v z)) := by
  have hfc := smoothNear_firstCell_point hχ hv
  have hfcb := jet_firstCell hχ hv hs (n := r + 1) h hχb
  have hfcr := jet_firstCell hχ hv hs (n := r) (h.of_le (by omega)) (fun k β => (hχb k β).of_le (by omega))
  constructor
  · intro i
    have hG : ∀ k : Fin d, JetBound (slowScale d (Point d) s) r ({x} ×ˢ univ)
        (fun _ => M / s + d * m * 2 ^ (r + 1) * Cχ * M / s)
        (fun z => derivCoord k v z.1 + fastD k (firstCell χ v) z) := by
      intro k
      have h1 : JetBound (slowScale d (Point d) s) r ({x} ×ˢ univ) (fun _ => M / s)
          (fun z => derivCoord k v z.1) :=
        jet_derivCoord hv hs (h.of_le (by omega)) k
      have h2 := hfcb.fderiv_apply' hfc (0, BoundaryLayers.basis k) (0, BoundaryLayers.basis k) one_pos
        (by simp [slowScale])
      have e : ‖((0, BoundaryLayers.basis k) : Point d × Point d)‖ = 1 := by
        simp [Prod.norm_def, BoundaryLayers.basis]
      have h3 : JetBound (slowScale d (Point d) s) r ({x} ×ˢ univ)
          (fun _ => d * m * 2 ^ (r + 1) * Cχ * M / s) (fastD k (firstCell χ v)) := by
        refine h2.mono fun _ _ => le_of_eq ?_
        rw [e]
        ring
      exact h1.add h3 (smoothNear_derivCoord_fst hv k) (hfc.fderiv_apply (0, BoundaryLayers.basis k))
    have hGs : ∀ k : Fin d, SmoothNear (({x} : Set (Point d)) ×ˢ (univ : Set (Point d)))
        fun z => derivCoord k v z.1 + fastD k (firstCell χ v) z := fun k =>
      Stages.smoothNear_add (smoothNear_derivCoord_fst hv k) (hfc.fderiv_apply (0, BoundaryLayers.basis k))
    have hAs : ∀ i j α β, SmoothNear (({x} : Set (Point d)) ×ˢ (univ : Set (Point d)))
        fun z : Point d × Point d => A z.2 i j α β := fun i j α β =>
      Stages.smoothNear_coeff hA _ i j α β
    have hact := JetBound.act (A := fun z : Point d × Point d => A z.2)
      (fun i j α β => jet_snd (s := s) (hA.2 i j α β) (hAb i j α β) ({x} ×ˢ univ)) hG hAs hGs i
    exact (hPb i).add hact (hPc i) (Stages.smoothNear_act hAs hGs i)
  · have h1 := hcb.add hfcr hc hfc
    exact h1.const_smul (Stages.smoothNear_add hc hfc) ε

end BoundaryLayers.StageInterior
