/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Abstract
public import BoundaryLayers.Statements.Regularity.Layer
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Quantitative continuation of the forward graph and its inverse. -/

open ContinuousLinearMap Filter MeasureTheory NormedSpace Set
open scoped Topology ContDiff

noncomputable section

namespace BoundaryLayers.RegGraphFamily

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [uComplete : CompleteSpace U] [uFinite : FiniteDimensional ℂ U]

local notation "End" => U →L[ℂ] U

omit [FiniteDimensional ℂ U] in
private theorem hasDerivAt_exp_real (A : End) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp ((s : ℂ) • A)) (exp ((t : ℂ) • A) * A) t := by
  have h := (hasDerivAt_exp_smul_const A (t : ℂ)).complexToReal_fderiv'
  have hh := (h.comp t Complex.ofRealCLM.hasFDerivAt).hasDerivAt
  have he : ((Complex.reCLM.smulRight (exp ((t : ℂ) • A) * A) +
      Complex.I • Complex.imCLM.smulRight (exp ((t : ℂ) • A) * A)) ∘L Complex.ofRealCLM) 1 =
      exp ((t : ℂ) • A) * A := by simp
  rw [he] at hh
  exact hh

private theorem tendsto_decay {R : ℝ} (hR : 0 < R) :
    Tendsto (fun t : ℝ => Real.exp (-(t / R))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const hR)

omit [FiniteDimensional ℂ U] in
/-- Integrating the derivative along the two semigroups bounds the inverse of the Sylvester map. -/
private theorem sylvesterBound (A B : End) {R : ℝ} (hR : 0 < R)
    (hA : ∀ t : ℝ, 0 ≤ t → ‖exp ((-t : ℂ) • A)‖ ≤ R * Real.exp (-(t / R)))
    (hB : ∀ t : ℝ, 0 ≤ t → ‖exp ((t : ℂ) • B)‖ ≤ R * Real.exp (-(t / R)))
    (Z : End) : ‖Z‖ ≤ R ^ 3 * ‖A * Z - Z * B‖ := by
  let F : End → ℝ → End := fun W t => exp ((-t : ℂ) • A) * W * exp ((t : ℂ) • B)
  let L := A * Z - Z * B
  have bound (W : End) (t : ℝ) (ht : 0 ≤ t) :
      ‖F W t‖ ≤ (R ^ 2 * ‖W‖) * Real.exp (-(t / R)) := by
    have he : Real.exp (-(t / R)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg ht hR.le))
    calc
      ‖F W t‖ ≤ (‖exp ((-t : ℂ) • A)‖ * ‖W‖) * ‖exp ((t : ℂ) • B)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (R * Real.exp (-(t / R)) * ‖W‖) * R := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right (hA t ht) (norm_nonneg _))
          ((hB t ht).trans (mul_le_of_le_one_right hR.le he)) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hderiv (t : ℝ) : HasDerivAt (F Z) (-F L t) t := by
    have hn := (hasDerivAt_exp_real A (-t)).scomp t (hasDerivAt_neg t)
    have hm := (hn.mul_const Z).mul (hasDerivAt_exp_real B t)
    convert hm using 1
    · funext s
      simp [F]
    · have hc : Commute (exp ((t : ℂ) • B)) B :=
        ((Commute.refl B).smul_left (t : ℂ)).exp_left
      simp only [L, F, Function.comp_apply, Complex.ofReal_neg, neg_smul, one_smul]
      rw [hc.eq]
      noncomm_ring
  have hlim (W : End) : Tendsto (F W) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (g := fun t => R ^ 2 * ‖W‖ * Real.exp (-(t / R)))
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using bound W t ht
    · simpa using (tendsto_decay hR).const_mul (R ^ 2 * ‖W‖)
  let m := R ^ 2 * ‖L‖
  let major : ℝ → ℝ := fun t => m * Real.exp (-(t / R))
  have hprimitive (t : ℝ) :
      HasDerivAt (fun s : ℝ => -(m * R) * Real.exp (-(s / R))) (major t) t := by
    have hd : HasDerivAt (fun s : ℝ => -(s / R)) (-(1 / R)) t :=
      ((hasDerivAt_id t).div_const R).neg
    convert hd.exp.const_mul (-(m * R)) using 1
    dsimp [major]
    field_simp
  have hprimLim :
      Tendsto (fun t : ℝ => -(m * R) * Real.exp (-(t / R))) atTop (𝓝 0) := by
    simpa using (tendsto_decay hR).const_mul (-(m * R))
  have hmajor : IntegrableOn major (Ioi 0) := by
    apply integrableOn_Ioi_deriv_of_nonneg' (fun t _ => hprimitive t) _ hprimLim
    intro t _
    dsimp [major, m]
    positivity
  have hf : IntegrableOn (fun t => -F L t) (Ioi 0) := by
    refine hmajor.mono' ?_ ?_
    · have hc : Continuous (fun t => -F L t) := by
        have he (A : End) : Continuous (fun s : ℝ => exp ((s : ℂ) • A)) :=
          continuous_iff_continuousAt.mpr fun t => (hasDerivAt_exp_real A t).continuousAt
        have hn : Continuous (fun t : ℝ => exp ((-t : ℂ) • A)) := by
          simpa [Function.comp_def] using (he A).comp continuous_neg
        exact ((hn.mul (continuous_const (y := L))).mul (he B)).neg
      exact hc.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simpa [major, m] using bound L t ht.le
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hderiv t) hf (hlim Z)
  have hmInt := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hprimitive t) hmajor hprimLim
  have hstart : F Z 0 = Z := by simp [F]
  rw [hstart, zero_sub] at hint
  have hnorm : ‖Z‖ = ‖∫ t in Ioi (0 : ℝ), -F L t‖ := by rw [hint, norm_neg]
  rw [hnorm]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hcmp := integral_mono_ae hf.norm hmajor (show
      ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ‖-F L t‖ ≤ major t from by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simpa [major, m] using bound L t ht.le)
  refine hcmp.trans_eq ?_
  rw [hmInt]
  simp only [zero_div, neg_zero, Real.exp_zero, mul_one, sub_neg_eq_add, zero_add]
  dsimp [m, L]
  ring

/-- The decaying trajectories of the chosen forward graph identify any positive invariant graph. -/
private theorem identify (h : RegGraphUnique.Stmt) {K R : ℝ} (hK : 2 ≤ K) (hR : 0 < R)
    {M : U × U →L[ℂ] U × U} (hM : GraphDissipative K⁻¹ K M)
    {X W : End} (hX : GraphInvariant M X) (hW : GraphInvariant M W)
    (hpos : ∀ u, 0 ≤ (inner ℂ u (W u)).re)
    (hdecay : ∀ t : ℝ, 0 ≤ t →
      ‖exp ((t : ℂ) • graphGenerator M X)‖ ≤ R * Real.exp (-(t / R))) : X = W := by
  ext u
  let A := graphGenerator M X
  let incl := (ContinuousLinearMap.id ℂ U).prod X
  let z : ℝ → U × U := fun t => incl (exp ((t : ℂ) • A) u)
  have hd (t : ℝ) : HasDerivAt z (M (z t)) t := by
    have he := ((ContinuousLinearMap.apply ℂ U u).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_real A t)
    have hz := (incl.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t he
    change HasDerivAt z (incl ((exp ((t : ℂ) • A) * A) u)) t at hz
    have hc : Commute (exp ((t : ℂ) • A)) A :=
      ((Commute.refl A).smul_left (t : ℂ)).exp_left
    rw [hc.eq] at hz
    let v := exp ((t : ℂ) • A) u
    have hv : M (z t) = incl (A v) := Prod.ext rfl (hX v)
    rw [hv]
    exact hz
  have he : Tendsto (fun t : ℝ => exp ((t : ℂ) • A)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (g := fun t => R * Real.exp (-(t / R)))
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hdecay t ht
    · simpa using (tendsto_decay hR).const_mul R
  have hz : Tendsto z atTop (𝓝 0) := by
    simpa only [z, map_zero, Function.comp_def, apply_apply] using
      (incl.continuous.tendsto (0 : U)).comp
        (((ContinuousLinearMap.apply ℂ U u).continuous.tendsto (0 : End)).comp he)
  have hu := h U K M W hK hM hW hpos z
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t) hz 0 le_rfl
  simpa [z, incl] using hu

omit [CompleteSpace U] [FiniteDimensional ℂ U] in
private theorem nearby_positive {X W : End} {δ : ℝ}
    (hX : ∀ u, δ * ‖u‖ ^ 2 ≤ (inner ℂ u (X u)).re) (hW : ‖W - X‖ ≤ δ) :
    ∀ u, 0 ≤ (inner ℂ u (W u)).re := by
  intro u
  have h := re_inner_le_norm (𝕜 := ℂ) u ((X - W) u)
  have hn : ‖(X - W) u‖ ≤ δ * ‖u‖ := by
    refine ((X - W).le_opNorm u).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rwa [norm_sub_rev]
  have hh := h.trans (mul_le_mul_of_nonneg_left hn (norm_nonneg u))
  simp only [sub_apply, inner_sub_right] at hh
  change (inner ℂ u (X u) - inner ℂ u (W u)).re ≤ _ at hh
  rw [Complex.sub_re] at hh
  linarith only [hX u, hh, show ‖u‖ * (δ * ‖u‖) = δ * ‖u‖ ^ 2 by ring]

section Blocks
omit [CompleteSpace U] [FiniteDimensional ℂ U]
-- These instances make the iterated operator spaces available to typeclass search.
local instance instOperatorNorm (𝕜 A B : Type) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup A] [NormedSpace 𝕜 A] [NormedAddCommGroup B] [NormedSpace 𝕜 B] :
    NormedAddCommGroup (A →L[𝕜] B) := inferInstance

local instance instOperatorSpace (𝕜 A B : Type) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup A] [NormedSpace 𝕜 A] [NormedAddCommGroup B] [NormedSpace 𝕜 B] :
    NormedSpace 𝕜 (A →L[𝕜] B) := inferInstance

local notation "PairEnd" => (U × U) →L[ℂ] (U × U)

local instance instEndNormed {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] :
    NormedAddCommGroup (V →L[ℂ] V) := inferInstance

local instance instPairNormed {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] :
    NormedAddCommGroup (V × V →L[ℂ] V × V) := inferInstance

local instance instEndSpace {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] :
    NormedSpace ℝ (V →L[ℂ] V) := inferInstance

local instance instPairSpace {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] :
    NormedSpace ℝ (V × V →L[ℂ] V × V) := inferInstance

local instance instOp₂ {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] :
    NormedAddCommGroup ((V →L[ℂ] V) →L[ℝ] (V →L[ℂ] V)) := inferInstance

local instance instOp₃ {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] :
    NormedAddCommGroup ((V →L[ℂ] V) →L[ℝ] (V →L[ℂ] V) →L[ℝ] (V →L[ℂ] V)) := inferInstance

local instance instOp₂Space {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] :
    NormedSpace ℝ ((V →L[ℂ] V) →L[ℝ] (V →L[ℂ] V)) := inferInstance

local instance instOp₃Space {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] :
    NormedSpace ℝ ((V →L[ℂ] V) →L[ℝ] (V →L[ℂ] V) →L[ℝ] (V →L[ℂ] V)) := inferInstance

private def block (P : U × U →L[ℂ] U) (I : U →L[ℂ] U × U) : PairEnd →L[ℂ] End :=
  (compL ℂ U (U × U) U P).comp ((compL ℂ U (U × U) (U × U)).flip I)

private theorem norm_block_apply (P : U × U →L[ℂ] U) (I : U →L[ℂ] U × U)
    (hP : ‖P‖ ≤ 1) (hI : ‖I‖ ≤ 1) (M : PairEnd) : ‖block P I M‖ ≤ ‖M‖ := by
  change ‖P.comp (M.comp I)‖ ≤ ‖M‖
  calc
    _ ≤ ‖P‖ * (‖M‖ * ‖I‖) := by
      exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (‖M‖ * 1) := by gcongr
    _ = _ := by rw [mul_one, one_mul]

private def blockB : PairEnd →L[ℂ] End := block (fst ℂ U U) (inl ℂ U U)
private def blockC : PairEnd →L[ℂ] End := block (fst ℂ U U) (inr ℂ U U)
private def blockD : PairEnd →L[ℂ] End := block (snd ℂ U U) (inl ℂ U U)
private def blockT : PairEnd →L[ℂ] End := block (snd ℂ U U) (inr ℂ U U)

private theorem norm_blockB (M : PairEnd) : ‖blockB M‖ ≤ ‖M‖ :=
  norm_block_apply _ _ (ContinuousLinearMap.norm_fst_le ℂ U U) (norm_inl_le_one _ _ _) M
private theorem norm_blockC (M : PairEnd) : ‖blockC M‖ ≤ ‖M‖ :=
  norm_block_apply _ _ (ContinuousLinearMap.norm_fst_le ℂ U U) (norm_inr_le_one _ _ _) M
private theorem norm_blockD (M : PairEnd) : ‖blockD M‖ ≤ ‖M‖ :=
  norm_block_apply _ _ (ContinuousLinearMap.norm_snd_le ℂ U U) (norm_inl_le_one _ _ _) M
private theorem norm_blockT (M : PairEnd) : ‖blockT M‖ ≤ ‖M‖ :=
  norm_block_apply _ _ (ContinuousLinearMap.norm_snd_le ℂ U U) (norm_inr_le_one _ _ _) M

private theorem blocks_apply (M : PairEnd) (u v : U) :
    (M (u,v)).1 = blockB M u + blockC M v ∧
    (M (u,v)).2 = blockD M u + blockT M v := by
  change (M (u,v)).1 = (M (u,0)).1 + (M (0,v)).1 ∧
    (M (u,v)).2 = (M (u,0)).2 + (M (0,v)).2
  rw [show (u,v) = (u,0) + (0,v) by simp, map_add]
  exact ⟨rfl, rfl⟩

private theorem generator_eq (M : PairEnd) (X : End) :
    graphGenerator M X = blockB M + blockC M * X := by
  ext u
  exact (blocks_apply M u (X u)).1

private theorem invariant_iff (M : PairEnd) (X : End) :
    GraphInvariant M X ↔ blockD M + blockT M * X - X * (blockB M + blockC M * X) = 0 := by
  rw [sub_eq_zero]
  constructor
  · intro h
    ext u
    simpa only [mul_apply_eq_comp, add_apply, ← (blocks_apply M u (X u)).1,
      ← (blocks_apply M u (X u)).2] using h u
  · intro h u
    simpa only [mul_apply_eq_comp, add_apply, ← (blocks_apply M u (X u)).1,
      ← (blocks_apply M u (X u)).2] using DFunLike.congr_fun h u

include uComplete in
private theorem linearization_bound (M : PairEnd) (X Y H : End) (hX : GraphInvariant M X)
    (hY : GraphInvariant M Y) (hleft : H * (Y - X) = 1) (hright : (Y - X) * H = 1)
    {R : ℝ} (hR : 0 < R) (hNX : ‖X‖ ≤ R) (hNY : ‖Y‖ ≤ R) (hNH : ‖H‖ ≤ R)
    (hA : ∀ t : ℝ, 0 ≤ t →
      ‖exp ((-t : ℂ) • graphGenerator M Y)‖ ≤ R * Real.exp (-(t / R)))
    (hB : ∀ t : ℝ, 0 ≤ t →
      ‖exp ((t : ℂ) • graphGenerator M X)‖ ≤ R * Real.exp (-(t / R)))
    (Z : End) :
    ‖Z‖ ≤ (2 * R ^ 5) * ‖blockT M * Z - Z * blockB M - Z * blockC M * X - X * blockC M * Z‖ := by
  -- The backward graph gives coordinates for the quotient by the forward graph.
  let Q := Y - X
  let A := graphGenerator M Y
  let B := graphGenerator M X
  let T := blockT M - X * blockC M
  have hT : T * Q = Q * A := by
    have hx := (invariant_iff M X).mp hX
    have hy := (invariant_iff M Y).mp hY
    dsimp [T, Q, A]
    rw [generator_eq]
    calc
      _ = (Y - X) * (blockB M + blockC M * Y) +
        (blockD M + blockT M * Y - Y * (blockB M + blockC M * Y)) -
        (blockD M + blockT M * X - X * (blockB M + blockC M * X)) := by noncomm_ring
      _ = _ := by rw [hx, hy, add_zero, sub_zero]
  have hH : A * H = H * T := by
    calc
      A * H = (H * Q) * A * H := by rw [hleft, one_mul]
      _ = H * (Q * A) * H := by rw [mul_assoc H Q A]
      _ = H * (T * Q) * H := by rw [hT]
      _ = H * T := by rw [mul_assoc, mul_assoc T Q H, hright, mul_one]
  have he : A * (H * Z) - (H * Z) * B = H * (T * Z - Z * B) := by
    rw [← mul_assoc A, hH]
    noncomm_ring
  have hQ : ‖Q‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith only [hNX, hNY])
  have hb := sylvesterBound A B hR hA hB (H * Z)
  rw [he] at hb
  have hz : Q * (H * Z) = Z := by rw [← mul_assoc, hright, one_mul]
  have heq : T * Z - Z * B =
      blockT M * Z - Z * blockB M - Z * blockC M * X - X * blockC M * Z := by
    dsimp [T, B]
    rw [generator_eq]
    noncomm_ring
  rw [← heq]
  calc
    ‖Z‖ = ‖Q * (H * Z)‖ := by rw [hz]
    _ ≤ ‖Q‖ * ‖H * Z‖ := norm_mul_le _ _
    _ ≤ (2 * R) * (R ^ 3 * ‖H * (T * Z - Z * B)‖) := by gcongr
    _ ≤ (2 * R) * (R ^ 3 * (R * ‖T * Z - Z * B‖)) := by
      gcongr
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hNH (norm_nonneg _))
    _ = _ := by ring

private def mult : End →L[ℝ] End →L[ℝ] End :=
  (compL ℂ U U U).bilinearRestrictScalars ℝ

private def linearCoeff : PairEnd →L[ℝ] End →L[ℝ] End :=
  (mult (U := U)).comp (blockT.restrictScalars ℝ) -
    (mult (U := U)).flip.comp (blockB.restrictScalars ℝ)

private def quadCoeff : PairEnd →L[ℝ] End →L[ℝ] End →L[ℝ] End :=
  - (precompR End (mult (U := U))).flip.comp (mult.comp (blockC.restrictScalars ℝ))

private theorem norm_linearCoeff (M : PairEnd) : ‖linearCoeff M‖ ≤ 2 * ‖M‖ := by
  refine opNorm_le_bound _ (by positivity) fun X => ?_
  change ‖blockT M * X - X * blockB M‖ ≤ _
  calc
    _ ≤ ‖blockT M * X‖ + ‖X * blockB M‖ := norm_sub_le _ _
    _ ≤ ‖M‖ * ‖X‖ + ‖X‖ * ‖M‖ := add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_blockT M) (norm_nonneg _)))
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_blockB M) (norm_nonneg _)))
    _ = _ := by ring

private theorem norm_quadCoeff (M : PairEnd) : ‖quadCoeff M‖ ≤ ‖M‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) fun X => ?_
  refine opNorm_le_bound _ (by positivity) fun Y => ?_
  change ‖-(X * (blockC M * Y))‖ ≤ _
  rw [norm_neg]
  calc
    _ ≤ ‖X‖ * (‖blockC M‖ * ‖Y‖) :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ ‖X‖ * (‖M‖ * ‖Y‖) := by gcongr; exact norm_blockC M
    _ = _ := by ring

private theorem equation_iff (M : PairEnd) (X : End) :
    GraphInvariant M X ↔ blockD M + linearCoeff M X + quadCoeff M X X = 0 := by
  rw [invariant_iff]
  change _ = 0 ↔ blockD M + (blockT M * X - X * blockB M) + -(X * (blockC M * X)) = 0
  rw [show blockD M + blockT M * X - X * (blockB M + blockC M * X) =
    blockD M + (blockT M * X - X * blockB M) + -(X * (blockC M * X)) by noncomm_ring]

include uFinite in
private theorem inverse_of_bound (L : End →L[ℝ] End) {N : ℝ} (hN : 0 ≤ N)
    (hL : ∀ Z, ‖Z‖ ≤ N * ‖L Z‖) :
    ∃ J : End →L[ℝ] End, ‖J‖ ≤ N ∧ (∀ g, L (J g) = g) ∧ ∀ y, J (L y) = y := by
  have hi : Function.Injective L := by
    refine (injective_iff_map_eq_zero L.toLinearMap).mpr fun Z hZ => ?_
    have hb := hL Z
    change L Z = 0 at hZ
    rwa [hZ, norm_zero, mul_zero, norm_le_zero_iff] at hb
  let : FiniteDimensional ℝ End := FiniteDimensional.trans ℝ ℂ End
  let eL := (LinearEquiv.ofInjectiveEndo L.toLinearMap hi).toContinuousLinearEquiv
  have hE (Z : End) : eL Z = L Z := rfl
  have hR (g : End) : L (eL.symm g) = g := (hE _).symm.trans (eL.apply_symm_apply g)
  refine ⟨eL.symm.toContinuousLinearMap, opNorm_le_bound _ hN ?_, hR, ?_⟩
  · intro g
    change ‖eL.symm g‖ ≤ N * ‖g‖
    simpa only [hR] using hL (eL.symm g)
  · intro y
    change eL.symm (L y) = y
    rw [← hE, eL.symm_apply_apply]

omit [NormedAddCommGroup U] [InnerProductSpace ℂ U] in
private theorem map_powerBound {E V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S : Set E} (hS : IsOpen S) {K : ℝ} {e : ℕ → ℕ} {f : E → V}
    (hf : PowerBound S K e f) (P : V →L[ℝ] W) {n : ℕ} (hP : ∀ v, ‖P v‖ ≤ K ^ n * ‖v‖)
    (hK : 0 ≤ K) : PowerBound S K (fun j => e j + n) (fun x => P (f x)) := by
  refine ⟨P.contDiff.comp_contDiffOn hf.1, fun j x hx => ?_⟩
  have hd := hf.1.contDiffAt (hS.mem_nhds hx)
  calc
    ‖iteratedFDeriv ℝ j (fun x => P (f x)) x‖ ≤ ‖P‖ * ‖iteratedFDeriv ℝ j f x‖ :=
      P.norm_iteratedFDeriv_comp_left hd (by simp)
    _ ≤ K ^ n * K ^ e j := mul_le_mul (opNorm_le_bound _ (pow_nonneg hK _) hP) (hf.2 j x hx) (norm_nonneg _)
        (pow_nonneg hK _)
    _ = K ^ (e j + n) := by rw [pow_add, mul_comm]

omit [NormedAddCommGroup U] [InnerProductSpace ℂ U] in
private theorem enlarge_powerBound {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {S S' : Set E} {K : ℝ} {e e' : ℕ → ℕ}
    {f : E → V} (hf : PowerBound S K e f) (hK : 1 ≤ K) (h : S' ⊆ S) (he : ∀ j, e j ≤ e' j) :
    PowerBound S' K e' f :=
  ⟨hf.1.mono h, fun j x hx => (hf.2 j x (h hx)).trans (pow_le_pow_right₀ hK (he j))⟩

private theorem forward_family (h1 : RegGraphSplit.Stmt) (h2 : RegGraphUnique.Stmt)
    (h3 : RegContinuation.Stmt) (e : ℕ → ℕ) :
    ∃ e' : ℕ → ℕ, ∀ (E U : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U] [FiniteDimensional ℂ U]
    (M : E → U × U →L[ℂ] U × U) (S S' : Set E) (K : ℝ), 2 ≤ K → IsOpen S → IsOpen S' →
    (∀ x ∈ S', Metric.ball x (K ^ e 0)⁻¹ ⊆ S) → PowerBound S K e M →
    (∀ x ∈ S, GraphDissipative K⁻¹ K (M x)) →
    ∃ (X : E → U →L[ℂ] U) (R : ℝ), 0 < R ∧ PowerBound S' K e' X ∧
    ∀ x ∈ S, GraphInvariant (M x) (X x) ∧
      (∀ u, R⁻¹ * ‖u‖ ^ 2 ≤ (inner ℂ u (X x u)).re) ∧
      (∃ V : U →L[ℂ] U, ∀ u, V (X x u) = u ∧ X x (V u) = u) ∧
      ∀ t : ℝ, 0 ≤ t → ‖exp ((t : ℂ) • graphGenerator (M x) (X x))‖ ≤ R * Real.exp (-(t / R)) := by
  classical
  obtain ⟨c, split⟩ := h1
  let n := 5 * c + 1
  let a : ℕ → ℕ := fun j => e j + n
  obtain ⟨b, e', cont⟩ := h3 a
  refine ⟨e', ?_⟩
  intro E U _ _ _ _ _ _ _ M S S' K hK hS hS' hball hM hd
  have hK1 : 1 ≤ K := by linarith
  have hK0 : 0 < K := by linarith
  let R := K ^ c
  have hR : 0 < R := pow_pos hK0 _
  have hdata (x : S) := split U K (M x) hK (hd x x.property)
  choose X V Y Y' H hiX hiY hinv hNX hNV hNY hNY' hNH hsign hexp using hdata
  let Xext : E → U →L[ℂ] U := fun x => if hx : x ∈ S then X ⟨x, hx⟩ else 0
  have hXext (x : E) (hx : x ∈ S) : Xext x = X ⟨x, hx⟩ := dite_eq_left hx
  refine ⟨Xext, R, hR, ?_, ?_⟩
  swap
  · intro x hx
    rw [hXext x hx]
    exact ⟨hiX ⟨x, hx⟩, fun u => (hsign ⟨x, hx⟩ u).1,
      ⟨V ⟨x, hx⟩, fun u => ⟨(hinv ⟨x, hx⟩ u).1, (hinv ⟨x, hx⟩ u).2.1⟩⟩,
      fun t ht => (hexp ⟨x, hx⟩ t ht).1⟩
  have hsmall (x : E) {i j : ℕ} (hij : i ≤ j) :
      Metric.ball x (K ^ j)⁻¹ ⊆ Metric.ball x (K ^ i)⁻¹ :=
    Metric.ball_subset_ball (inv_anti₀ (pow_pos hK0 _) (pow_le_pow_right₀ hK1 hij))
  have hconst : (2 : ℝ) ≤ K ^ n := by
    exact hK.trans (by simpa only [pow_one] using pow_le_pow_right₀ hK1 (show 1 ≤ n by dsimp [n]; omega))
  have hconst1 : 1 ≤ K ^ n := (by norm_num : (1 : ℝ) ≤ 2).trans hconst
  let p := fun x => blockD (M x)
  let q := fun x => linearCoeff (M x)
  let r := fun x => quadCoeff (M x)
  have hp : PowerBound S K a p := map_powerBound hS hM ((blockD (U := U)).restrictScalars ℝ)
    (n := n) (fun A => by
      change ‖blockD A‖ ≤ K ^ n * ‖A‖
      exact (norm_blockD A).trans (le_mul_of_one_le_left (norm_nonneg A) hconst1)) hK0.le
  have hq : PowerBound S K a q := map_powerBound hS hM (linearCoeff (U := U))
    (n := n) (fun A => (norm_linearCoeff A).trans (mul_le_mul_of_nonneg_right hconst (norm_nonneg _))) hK0.le
  have hr : PowerBound S K a r := map_powerBound hS hM (quadCoeff (U := U))
    (n := n) (fun A => (norm_quadCoeff A).trans (le_mul_of_one_le_left (norm_nonneg A) hconst1)) hK0.le
  have local_data (x : E) (hx : x ∈ S') :
      ∃ y : E → U →L[ℂ] U, Xext =ᶠ[𝓝 x] y ∧
        ContDiffAt ℝ ∞ y x ∧ ∀ j, ‖iteratedFDeriv ℝ j y x‖ ≤ K ^ e' j := by
    have hxs : x ∈ S := hball x hx (Metric.mem_ball_self (inv_pos.mpr (pow_pos hK0 _)))
    let s : S := ⟨x, hxs⟩
    have hbs : Metric.ball x (K ^ a 0)⁻¹ ⊆ S :=
      (hsmall x (show e 0 ≤ a 0 by dsimp [a]; omega)).trans (hball x hx)
    let W := -H s
    have hleft : W * (Y s - X s) = 1 := by
      ext u
      change -(H s (Y s u - X s u)) = u
      rw [← neg_sub, map_neg, neg_neg]
      exact (hinv s u).2.2.2.2.1
    have hright : (Y s - X s) * W = 1 := by
      ext u
      change Y s (-H s u) - X s (-H s u) = u
      rw [map_neg, map_neg, neg_sub_neg]
      exact (hinv s u).2.2.2.2.2
    let L := q x + (r x).flip (X s) + r x (X s)
    have hL (Z : U →L[ℂ] U) :
        L Z = blockT (M x) * Z - Z * blockB (M x) -
          Z * blockC (M x) * X s - X s * blockC (M x) * Z := by
      change (blockT (M x) * Z - Z * blockB (M x)) +
        -(Z * (blockC (M x) * X s)) + -(X s * (blockC (M x) * Z)) = _
      noncomm_ring
    have hN : 2 * R ^ 5 ≤ K ^ a 0 := by
      calc
        2 * R ^ 5 ≤ K * R ^ 5 := mul_le_mul_of_nonneg_right hK (by positivity)
        _ = K ^ n := by
          change K * (K ^ c) ^ 5 = K ^ (5 * c + 1)
          rw [← pow_mul, Nat.mul_comm c 5, pow_succ K, mul_comm K]
        _ ≤ K ^ a 0 := pow_le_pow_right₀ hK1 (by dsimp [a]; omega)
    have hnorm (Z : U →L[ℂ] U) : ‖Z‖ ≤ K ^ a 0 * ‖L Z‖ := by
      rw [hL]
      refine (linearization_bound (M x) (X s) (Y s) W (hiX s) (hiY s)
        hleft hright hR (hNX s) (hNY s) (by simpa [W] using hNH s)
        (fun t ht => (hexp s t ht).2) (fun t ht => (hexp s t ht).1) Z).trans ?_
      exact mul_le_mul_of_nonneg_right hN (norm_nonneg _)
    obtain ⟨J, hJ, hJR, hJL⟩ := inverse_of_bound L (pow_nonneg hK0.le _) hnorm
    let : FiniteDimensional ℝ (U →L[ℂ] U) := FiniteDimensional.trans ℝ ℂ (U →L[ℂ] U)
    obtain ⟨y, hyx, hy, hyeq⟩ := cont E (U →L[ℂ] U) (U →L[ℂ] U) K x p q r (X s) J hK
      (enlarge_powerBound hp hK1 hbs (fun _ => le_rfl))
      (enlarge_powerBound hq hK1 hbs (fun _ => le_rfl))
      (enlarge_powerBound hr hK1 hbs (fun _ => le_rfl))
      ((hNX s).trans (pow_le_pow_right₀ hK1 (by dsimp [a, n]; omega))) hJ
      ((equation_iff _ _).mp (hiX s)) hJR hJL
    have hxB : x ∈ Metric.ball x (K ^ b)⁻¹ := Metric.mem_ball_self (inv_pos.mpr (pow_pos hK0 _))
    have hA := hy.1.contDiffAt (Metric.isOpen_ball.mem_nhds hxB)
    refine ⟨y, ?_, hA, fun j => hy.2 j x hxB⟩
    -- The derivative bound and the coercivity margin give a uniform identification radius.
    let d := b + e 0 + c + e' 1
    have hdb := hsmall x (show b ≤ d by dsimp [d]; omega)
    have hds := (hsmall x (show e 0 ≤ d by dsimp [d]; omega)).trans (hball x hx)
    filter_upwards [Metric.ball_mem_nhds x (inv_pos.mpr (pow_pos hK0 d))] with z hz
    have hzB := hdb hz
    have hzS := hds hz
    have hclose : ‖y z - X s‖ ≤ R⁻¹ := by
      rw [← hyx]
      have hdist := (convex_ball x ((K ^ b)⁻¹)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun w hw => (hy.1.contDiffAt (Metric.isOpen_ball.mem_nhds hw)).differentiableAt (by simp))
        (fun w hw => by rw [← norm_iteratedFDeriv_one]; exact hy.2 1 w hw)
        hxB hzB
      refine hdist.trans ?_
      have hn : ‖z - x‖ ≤ (K ^ (c + e' 1))⁻¹ := by
        have hm := hsmall x (show c + e' 1 ≤ d by dsimp [d]; omega) hz
        exact (by simpa [Metric.mem_ball, dist_eq_norm] using hm : ‖z - x‖ < _).le
      calc
        K ^ e' 1 * ‖z - x‖ ≤ K ^ e' 1 * (K ^ (c + e' 1))⁻¹ :=
          mul_le_mul_of_nonneg_left hn (pow_nonneg hK0.le _)
        _ = R⁻¹ := by dsimp [R]; rw [pow_add]; field_simp
    rw [hXext z hzS]
    exact identify h2 hK hR (hd z hzS) (hiX ⟨z, hzS⟩)
      ((equation_iff _ _).mpr (hyeq z hzB))
      (nearby_positive (fun u => (hsign s u).1) hclose)
      (fun t ht => (hexp ⟨z, hzS⟩ t ht).1)
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨y, he, hy, _⟩ := local_data x hx
    exact (hy.congr_of_eventuallyEq he).contDiffWithinAt
  · intro j x hx
    obtain ⟨y, he, _, hy⟩ := local_data x hx
    rw [(he.iteratedFDeriv ℝ j).self_of_nhds]
    exact hy j

private def swapMap : PairEnd →L[ℂ] PairEnd :=
  let P := (LinearIsometryEquiv.prodComm ℂ U U).toContinuousLinearEquiv.toContinuousLinearMap
  (compL ℂ (U × U) (U × U) (U × U) P).comp ((compL ℂ (U × U) (U × U) (U × U)).flip P)

private theorem norm_swapMap_apply (M : PairEnd) : ‖swapMap M‖ ≤ ‖M‖ := by
  let P := (LinearIsometryEquiv.prodComm ℂ U U).toContinuousLinearEquiv.toContinuousLinearMap
  have hP : ‖P‖ ≤ 1 := LinearIsometry.norm_toContinuousLinearMap_le _
  change ‖P.comp (M.comp P)‖ ≤ ‖M‖
  calc
    _ ≤ ‖P‖ * (‖M‖ * ‖P‖) := by
      exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (‖M‖ * 1) := by gcongr
    _ = _ := by rw [mul_one, one_mul]

private theorem swap_dissipative {K : ℝ} {M : PairEnd} (h : GraphDissipative K⁻¹ K M) :
    GraphDissipative K⁻¹ K (swapMap M) := by
  refine ⟨(norm_swapMap_apply M).trans h.1,
    fun z => ?_⟩
  have hz := h.2 z.swap
  change (inner ℂ (M z.swap).1 z.1).re + (inner ℂ z.2 (M z.swap).2).re ≤
    -(K⁻¹ * (‖z.2‖ ^ 2 + ‖z.1‖ ^ 2)) at hz
  change (inner ℂ (M z.swap).2 z.2).re + (inner ℂ z.1 (M z.swap).1).re ≤ _
  have hfst : (inner ℂ (M z.swap).2 z.2).re = (inner ℂ z.2 (M z.swap).2).re := inner_re_symm (𝕜 := ℂ) _ _
  have hsnd : (inner ℂ z.1 (M z.swap).1).re = (inner ℂ (M z.swap).1 z.1).re := inner_re_symm (𝕜 := ℂ) _ _
  rw [hfst, hsnd]
  simpa only [add_comm] using hz

public theorem of_inputs (h1 : RegGraphSplit.Stmt) (h2 : RegGraphUnique.Stmt)
    (h3 : RegContinuation.Stmt) : RegGraphFamily.Stmt := by
  intro e
  obtain ⟨e', forward⟩ := forward_family h1 h2 h3 e
  refine ⟨e', ?_⟩
  intro E U _ _ _ _ _ _ _ M S S' K hK hS hS' hball hM hD
  obtain ⟨X, R, hR, hX, hXdata⟩ := forward E U M S S' K hK hS hS' hball hM hD
  -- Exchanging potential and flux gives the inverse graph with the same derivative exponents.
  let M' := fun x => swapMap (M x)
  have hM'₀ : PowerBound S K (fun j => e j + 0) M' :=
    map_powerBound hS hM ((swapMap (U := U)).restrictScalars ℝ)
      (n := 0) (fun A => by
        change ‖swapMap A‖ ≤ K ^ 0 * ‖A‖
        simpa only [pow_zero, one_mul] using norm_swapMap_apply A) (by linarith)
  have hM' : PowerBound S K e M' := by simpa only [add_zero] using hM'₀
  have hD' (x) (hx : x ∈ S) : GraphDissipative K⁻¹ K (M' x) := swap_dissipative (hD x hx)
  obtain ⟨X', R', hR', hX', hX'data⟩ := forward E U M' S S' K hK hS hS' hball hM' hD'
  refine ⟨X, X', fun x hx => ?_, hX, hX'⟩
  obtain ⟨hi, hp, ⟨V, hV⟩, _⟩ := hXdata x hx
  have hpos (u : U) : 0 ≤ (inner ℂ u (X x u)).re :=
    (mul_nonneg (inv_nonneg.mpr hR.le) (sq_nonneg _)).trans (hp u)
  have hvpos (u : U) : 0 ≤ (inner ℂ u (V u)).re := by
    have hh := hpos (V u)
    rw [(hV u).2] at hh
    exact (inner_re_symm (𝕜 := ℂ) u (V u)).ge.trans' hh
  have hvi : GraphInvariant (M' x) V := by
    intro u
    change ((M x) (V u, u)).1 = V (((M x) (V u, u)).2)
    have hh := hi (V u)
    rw [(hV u).2] at hh
    rw [hh, (hV _).1]
  obtain ⟨hi', _, _, hdecay⟩ := hX'data x hx
  have he := identify h2 hK hR' (hD' x hx) hi' hvi hvpos hdecay
  exact ⟨hi, hpos, fun u => by rw [he]; exact hV u⟩

end Blocks

end BoundaryLayers.RegGraphFamily
