/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Data.Comparison
public import BoundaryLayers.Statements.Cell.Correctors
public import BoundaryLayers.Statements.Cell.Potentials
public import BoundaryLayers.Statements.Lift.Decay
public import BoundaryLayers.Statements.Lift.Physical
public import BoundaryLayers.Statements.Lift.Solve
public import BoundaryLayers.Statements.Lift.Weight
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.CylinderFlux.Main
import BoundaryLayers.Proofs.Dio.CertificateAndArithmeticTail.NormalArithmetic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Projected trace comparison at a common boundary phase.
SZ16 L2222–2266 and L2642–2684, SZ17 L881–923 and L1554–1805.
The whole excess conormal is matched by a solenoidal extension in the receiving
cylinder. Both decay and extension use the smaller certificate. -/

open MeasureTheory Set
open scoped BigOperators ContDiff ENNReal

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem smoothAt_on {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Point d × ℝ → F}
    (h : SmoothNear (cylinder d) f) {x : Point d × ℝ} (hx : 0 ≤ x.2) : ContDiffAt ℝ ∞ f x := by
  obtain ⟨U, hU, hSU, hf⟩ := h
  exact hf.contDiffAt (hU.mem_nhds (hSU hx))

private theorem fluxData_sub {Z X : Fin d → LiftFunction d m}
    (hZ : LiftFluxData Z) (hX : LiftFluxData X) :
    LiftFluxData (fun i z => Z i z - X i z) := by
  intro i
  obtain ⟨⟨U, hU, hUc, hZU⟩, hZp, hZi⟩ := hZ i
  obtain ⟨⟨V, hV, hVc, hXV⟩, hXp, hXi⟩ := hX i
  refine ⟨⟨U ∩ V, hU.inter hV, subset_inter hUc hVc,
    (hZU.mono inter_subset_left).sub (hXV.mono inter_subset_right)⟩, ?_, ?_⟩
  · intro t ht θ k
    exact congrArg₂ (· - ·) (hZp t ht θ k) (hXp t ht θ k)
  · intro r
    have hdepth : ∀ᵐ z ∂cylinderMeasure d, 0 < z.2 :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)).2
        (ae_of_all _ fun _ => ae_restrict_mem measurableSet_Ioi)
    refine MemLp.ae_eq ?_ ((hZi r).sub (hXi r))
    filter_upwards [hdepth] with z hz
    exact (fun_iteratedFDeriv_sub_apply
      ((hZU.contDiffAt (hU.mem_nhds (hUc hz.le))).of_le (by simp))
      ((hXV.contDiffAt (hV.mem_nhds (hVc hz.le))).of_le (by simp))).symm

private theorem lp_sub {S E : Type*} [MeasurableSpace S] [NormedAddCommGroup E]
    {μ : Measure S} {f g : S → E} {B C : ℝ} (hf : LpBound 2 μ f B) (hg : LpBound 2 μ g C) :
    LpBound 2 μ (f - g) (B + C) :=
  ⟨hf.1.sub hg.1, (lpNorm_sub_le hf.1 (by norm_num [exponent])).trans (add_le_add hf.2 hg.2)⟩

private theorem weighted_sub {s B C : ℝ} {Z X : Fin d → LiftFunction d m}
    (hZ : LiftFluxData Z) (hX : LiftFluxData X)
    (hZb : DataWeightedFluxBound s Z B) (hXb : DataWeightedFluxBound s X C) :
    DataWeightedFluxBound s (fun i z => Z i z - X i z) (B + C) := by
  constructor
  · change LpBound 2 (liftPowerMeasure d (s - 1)) (liftStack Z - liftStack X) (B + C)
    exact lp_sub hZb.1 hXb.1
  intro j
  have hdepth : ∀ᵐ z ∂cylinderMeasure d, 0 < z.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)).2
      (ae_of_all _ fun _ => ae_restrict_mem measurableSet_Ioi)
  have hweight := (withDensity_absolutelyContinuous (cylinderMeasure d)
    (fun z => ENNReal.ofReal (z.2 ^ (s - 1)))).ae_le hdepth
  have hd : liftStack (fun i => liftDerivs [j] (Z i) - liftDerivs [j] (X i)) =ᵐ[
      liftPowerMeasure d (s - 1)] liftStack (fun i => liftDerivs [j] (fun z => Z i z - X i z)) := by
    filter_upwards [hweight] with z hz
    apply congrArg (vec (ι := Fin d × Fin m))
    funext i
    have hZi := (smoothAt_on (hZ i.1).1 (x := z) hz.le).differentiableAt (by simp)
    have hXi := (smoothAt_on (hX i.1).1 (x := z) hz.le).differentiableAt (by simp)
    change (fderiv ℝ (Z i.1) z (liftAxis j) - fderiv ℝ (X i.1) z (liftAxis j)) i.2 =
      fderiv ℝ (Z i.1 - X i.1) z (liftAxis j) i.2
    rw [fderiv_sub hZi hXi, sub_apply]
  let U := liftStack (fun i => liftDerivs [j] (Z i))
  let V := liftStack (fun i => liftDerivs [j] (X i))
  have h : LpBound 2 (liftPowerMeasure d (s - 1)) (U - V) (B + C) :=
    lp_sub (hZb.2 j) (hXb.2 j)
  change (U - V) =ᵐ[_] _ at hd
  refine ⟨MemLp.ae_eq hd h.1, ?_⟩
  have he : normLp 2 (liftPowerMeasure d (s - 1)) (U - V) =
      normLp 2 (liftPowerMeasure d (s - 1)) (liftStack (fun i => liftDerivs [j] (fun z => Z i z - X i z))) := by
    simp only [normLp, ← toReal_eLpNorm, eLpNorm_congr_ae hd]
  exact he ▸ h.2

private theorem fluxData_zero : LiftFluxData (fun (_ : Fin d) (_ : Point d × ℝ) => (0 : Value m)) := by
  intro i
  refine ⟨⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩, ?_, ?_⟩
  · intro t ht θ k
    rfl
  · intro r
    rw [iteratedFDeriv_fun_zero]
    exact MemLp.zero' (ε := (Point d × ℝ) [×r]→L[ℝ] Value m)

private theorem weighted_zero (s : ℝ) :
    DataWeightedFluxBound s (fun (_ : Fin d) (_ : Point d × ℝ) => (0 : Value m)) 0 := by
  have hstack : liftStack (fun (_ : Fin d) (_ : Point d × ℝ) => (0 : Value m)) = 0 := rfl
  have hderiv (j : Option (Fin d)) :
      (fun (_ : Fin d) => liftDerivs [j] (fun (_ : Point d × ℝ) => (0 : Value m))) =
        fun _ _ => 0 := by
    simp [liftDerivs]
  constructor
  · rw [hstack]
    exact ⟨MemLp.zero, by simp [normLp]⟩
  · intro j
    rw [hderiv j, hstack]
    exact ⟨MemLp.zero, by simp [normLp]⟩

private theorem liftFlux_diffAt {A : Coeff d m} {n : Point d} {W : LiftFunction d m}
    (hA : SmoothCoefficients A) (hW : LiftClass n W) {z : Point d × ℝ} (hz : 0 ≤ z.2)
    (i : Fin d) : DifferentiableAt ℝ (liftFlux A n W i) z := by
  have hD (j : Fin d) : DifferentiableAt ℝ (liftDeriv n j W) z :=
    (((smoothAt_on hW.1 hz).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).differentiableAt (by simp)
  have hshift : DifferentiableAt ℝ (fun q : Point d × ℝ => q.1 - q.2 • n) z := by
    fun_prop
  unfold liftFlux vec
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.differentiableAt.comp
  apply differentiableAt_pi.mpr
  intro α
  apply DifferentiableAt.fun_sum
  intro j _
  apply DifferentiableAt.fun_sum
  intro β _
  have hentry : ContDiff ℝ ∞ (fun y => A y i j α β) := hA.2 i j α β
  exact (((hentry.differentiable (by simp)).differentiableAt).comp z hshift).mul
    (((differentiableAt_piLp 2).mp (hD j)) β)

private theorem conormal_forced {A : Coeff d m} {n : Point d} {W : LiftFunction d m}
    {X Z : Fin d → LiftFunction d m} (hA : SmoothCoefficients A) (hW : LiftClass n W)
    (hX : LiftFluxData X) (hZ : LiftFluxData Z)
    (hbulk : ∀ θ t, 0 < t → dataLiftDiv n (fun i => liftFlux A n W i + X i) (θ, t) = 0)
    (hZbulk : ∀ θ t, 0 < t → dataLiftDiv n Z (θ, t) = 0)
    (hface : dataFaceFlux n Z = dataFaceFlux n (fun i => liftFlux A n W i + X i))
    (hint : Integrable (fun θ => W (θ, 0)) (torus d))
    (hmean : average (fun θ => W (θ, 0)) = 0) :
    LiftForced .conormal A n 0 (fun i z => Z i z - X i z) W := by
  have hsplit (i : Fin d) : (fun z => liftFlux A n W i z - (Z i z - X i z)) =
      (liftFlux A n W i + X i) - Z i := by
    ext1 z
    change _ = (liftFlux A n W i z + X i z) - Z i z
    abel
  refine ⟨fluxData_sub hZ hX, hW, ?_, hint, hmean, ?_⟩
  · intro θ t ht
    have hrow (i : Fin d) :
        liftDeriv n i (fun z => liftFlux A n W i z - (Z i z - X i z)) (θ, t) =
          liftDeriv n i (liftFlux A n W i + X i) (θ, t) - liftDeriv n i (Z i) (θ, t) := by
      rw [hsplit, liftDeriv, fderiv_sub]
      · rfl
      · exact (liftFlux_diffAt hA hW ht.le i).add
          ((smoothAt_on (hX i).1 (x := (θ,t)) ht.le).differentiableAt (by simp))
      · exact (smoothAt_on (hZ i).1 (x := (θ,t)) ht.le).differentiableAt (by simp)
    rw [Finset.sum_congr rfl (fun i _ => hrow i), Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr ((hbulk θ t ht).trans (hZbulk θ t ht).symm)
  · intro θ
    simp only [show ∀ i, liftFlux A n W i (θ, 0) - (Z i (θ, 0) - X i (θ, 0)) =
      (liftFlux A n W i (θ, 0) + X i (θ, 0)) - Z i (θ, 0) from
        fun i => congrFun (hsplit i) _, smul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (congrFun hface.symm θ)

private theorem sum_basis {d : ℕ} (v : Point d) : (∑ i, v i • basis i) = v := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, basis] using
    (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v

private theorem coord_bound {ι : Type*} [Fintype ι] (v : Vec ι) (i : ι) :
    ‖v i‖ ≤ ‖v‖ := PiLp.norm_apply_le v i

private theorem phase_linear_bound (T : (Point d × ℝ) →L[ℝ] Value m) {B : ℝ}
    (h : ∀ i, ‖T (basis i, 0)‖ ≤ B) (v : Point d) :
    ‖T (v, 0)‖ ≤ (d : ℝ) * ‖v‖ * B := by
  have he : (v, (0 : ℝ)) = ∑ i, v i • (basis i, (0 : ℝ)) := by
    let L := LinearMap.inl ℝ (Point d) ℝ
    have hm := congrArg L (sum_basis v)
    simpa only [map_sum, map_smul, LinearMap.inl_apply, L] using hm.symm
  calc
    ‖T (v, 0)‖ = ‖∑ i, v i • T (basis i, 0)‖ := by
      rw [he, map_sum]
      simp only [map_smul]
    _ ≤ ∑ i, ‖v i • T (basis i, 0)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin d, ‖v‖ * B := by
      exact Finset.sum_le_sum fun i _ => by
        rw [norm_smul]
        exact mul_le_mul (coord_bound v i) (h i) (norm_nonneg _) (norm_nonneg _)
    _ = (d : ℝ) * ‖v‖ * B := by simp [mul_assoc]

private theorem normal_linear_bound (T : (Point d × ℝ) →L[ℝ] Value m)
    {n : Point d} (hn : ‖n‖ = 1) {B : ℝ}
    (hphase : ∀ i, ‖T (basis i, 0)‖ ≤ B)
    (hproj : ∀ i, ‖T (project n (basis i), -n i)‖ ≤ B) :
    ‖T (n, 1)‖ ≤ (d : ℝ) * (2 * B) := by
  have hi (i : Fin d) : inner ℝ n (basis i) = n i := by
    simp [basis, EuclideanSpace.inner_single_right]
  have hdir (i : Fin d) :
      ((basis i, (0 : ℝ)) - (project n (basis i), -n i)) = n i • (n, (1 : ℝ)) := by
    rw [project, hi]
    apply Prod.ext <;> simp
  have he : (∑ i, n i • n i • T (n, 1)) = T (n, 1) := by
    simp only [smul_smul, ← Finset.sum_smul]
    have hs : (∑ i, n i * n i) = 1 := by
      simp only [← pow_two, ← EuclideanSpace.real_norm_sq_eq, hn, one_pow]
    rw [hs, one_smul]
  rw [← he]
  refine (norm_sum_le _ _).trans ?_
  calc
    (∑ i, ‖n i • n i • T (n, 1)‖) ≤ ∑ _ : Fin d, 2 * B := by
      apply Finset.sum_le_sum
      intro i _
      rw [← T.map_smul, ← hdir, T.map_sub, norm_smul]
      have hc : ‖n i‖ ≤ 1 := (coord_bound n i).trans_eq hn
      have ht := (norm_sub_le (T (basis i, 0)) (T (project n (basis i), -n i))).trans
        (add_le_add (hphase i) (hproj i))
      exact (mul_le_mul hc ht (norm_nonneg _) zero_le_one).trans_eq (by ring)
    _ = _ := by simp

private theorem direction_row (T : (Point d × ℝ) →L[ℝ] Value m)
    {n₁ n₂ : Point d} (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1) {B : ℝ}
    (hphase : ∀ i, ‖T (basis i, 0)‖ ≤ B)
    (hproj : ∀ i, ‖T (project n₁ (basis i), -n₁ i)‖ ≤ B) (i : Fin d) :
    ‖T (project n₁ (basis i), -n₁ i) - T (project n₂ (basis i), -n₂ i)‖ ≤
      3 * (d : ℝ) * B * ‖n₁ - n₂‖ := by
  have he (n : Point d) :
      ((project n (basis i), -n i) : Point d × ℝ) =
        (basis i, (0 : ℝ)) - n i • (n, (1 : ℝ)) := by
    simp [project, basis, EuclideanSpace.inner_single_right, Prod.smul_mk]
  have hd : T (project n₁ (basis i), -n₁ i) - T (project n₂ (basis i), -n₂ i) =
      -((n₁ - n₂) i) • T (n₁, 1) - n₂ i • T (n₁ - n₂, 0) := by
    rw [he n₁, he n₂]
    have hpair : ((n₁ - n₂, 0) : Point d × ℝ) = (n₁, (1 : ℝ)) - (n₂, (1 : ℝ)) := by
      ext <;> simp
    rw [hpair]
    simp only [map_sub, map_smul, PiLp.sub_apply, neg_smul, sub_smul, smul_sub]
    abel
  have hc₂ : ‖n₂ i‖ ≤ 1 := (coord_bound n₂ i).trans_eq hn₂
  rw [hd]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_neg, norm_smul]
  have hfirst := mul_le_mul (coord_bound (n₁ - n₂) i)
    (normal_linear_bound T hn₁ hphase hproj) (norm_nonneg _) (norm_nonneg _)
  have hsecond := mul_le_mul hc₂ (phase_linear_bound T hphase (n₁ - n₂))
    (norm_nonneg _) zero_le_one
  exact (add_le_add hfirst hsecond).trans_eq (by ring)

private theorem stack_bound {G : Fin d → LiftFunction d m} {z : Point d × ℝ} {B : ℝ}
    (h : ∀ i, ‖G i z‖ ≤ B) : ‖liftStack G z‖ ≤ (d : ℝ) * m * B := by
  let v := liftStack G z
  have hv : (∑ i : Fin d × Fin m, v i • EuclideanSpace.single i (1 : ℝ)) = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin d × Fin m) ℝ).sum_repr v
  calc
    ‖v‖ ≤ ∑ i : Fin d × Fin m, ‖v i • EuclideanSpace.single i (1 : ℝ)‖ :=
      (congrArg norm hv.symm).le.trans (norm_sum_le _ _)
    _ ≤ ∑ _ : Fin d × Fin m, B := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, show ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 from
        (PiLp.norm_single 2 (fun _ : Fin d × Fin m => ℝ) i 1).trans norm_one, mul_one]
      exact (coord_bound (G i.1 z) i.2).trans (h i.1)
    _ = _ := by simp [Nat.cast_mul, mul_assoc]

private theorem direction_trace {n₁ n₂ : Point d} {u : LiftFunction d m} {κ η J : ℝ}
    (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hη : 0 < η) (hJ : 0 < J) (hu : LiftClass n₁ u)
    (hjet : DataProfileJet n₁ u κ η 3 4 J) :
    LpBound 2 (torus d) (fun θ => liftStack (fun i z =>
      liftDeriv n₁ i u z - liftDeriv n₂ i u z) (θ, 0))
      ((d : ℝ) * m * (3 * d) * J * ‖n₁ - n₂‖ * κ ^ (-η)) := by
  let f : Point d → Vec (Fin d × Fin m) := fun θ =>
    liftStack (fun i z => liftDeriv n₁ i u z - liftDeriv n₂ i u z) (θ, 0)
  have hf : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro θ
    have hD (n : Point d) (i : Fin d) :
        ContinuousAt (fun x => liftDeriv n i u (x, 0)) θ := by
      have hs : ContDiffAt ℝ ∞ u (θ, 0) := smoothAt_on hu.1 le_rfl
      have ht : ContinuousAt (fun z => liftDeriv n i u z) (θ, 0) :=
        ((hs.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).continuousAt
      have hp : ContinuousAt (fun x : Point d => (x, (0 : ℝ))) θ :=
        (continuous_id.prodMk continuous_const).continuousAt
      exact ht.comp_of_eq hp rfl
    apply (PiLp.continuous_toLp 2 (fun _ : Fin d × Fin m => ℝ)).continuousAt.comp
    apply continuousAt_pi.mpr
    intro i
    exact (PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) i.2).continuousAt.comp
      ((hD n₁ i.1).sub (hD n₂ i.1))
  let B := (d : ℝ) * m * (3 * d) * J * ‖n₁ - n₂‖ * κ ^ (-η)
  have hb : ∀ θ, ‖f θ‖ ≤ B := by
    intro θ
    obtain ⟨hproj, hphase⟩ := hjet 0 (by omega) θ 0 le_rfl
    simp only [norm_iteratedFDeriv_zero, mul_zero, add_zero,
      Real.one_rpow, mul_one] at hproj hphase
    have hκpow := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hκ hκ₁ (neg_nonpos.mpr hη.le)
    have hrow (i : Fin d) : ‖liftDeriv n₁ i u (θ, 0) - liftDeriv n₂ i u (θ, 0)‖ ≤
        3 * (d : ℝ) * (J * κ ^ (-η)) * ‖n₁ - n₂‖ :=
      direction_row (fderiv ℝ u (θ, 0)) hn₁ hn₂ hphase
        (fun i => (hproj i).trans (le_mul_of_one_le_right hJ.le hκpow)) i
    have hh := stack_bound
      (G := fun i z => liftDeriv n₁ i u z - liftDeriv n₂ i u z) (z := (θ, 0)) hrow
    exact hh.trans_eq (by dsimp [B]; ring)
  let : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩
  have hBc : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨MemLp.of_bound hf.aestronglyMeasurable B (ae_of_all _ hb), ?_⟩
  calc
    normLp 2 (torus d) f ≤ normLp 2 (torus d) (fun _ => B) :=
      lpNorm_mono_real (memLp_const B) hb
    _ = B := by
      rw [normLp, lpNorm_const (by norm_num [exponent]) (IsProbabilityMeasure.ne_zero _)]
      simp [Measure.real, measure_univ, Real.norm_eq_abs, abs_of_nonneg hBc]

private theorem cellDerivs_smul {u : Field d m} (hu : TorusSmooth u) (a : ℝ)
    (w : List (Fin d)) : cellDerivs w (fun x => a • u x) = fun x => a • cellDerivs w u x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [cellDerivs, ih, derivCoord]
    funext x
    have hd := ((TorusSmoothData.proof d u hu).1 w).1.1.differentiable (by simp) x
    change fderiv ℝ (a • cellDerivs w u) x (basis i) = _
    rw [fderiv_const_smul hd, smul_apply]

private theorem torus_smul {u : Field d m} (hu : TorusSmooth u) (a : ℝ) :
    TorusSmooth (fun x => a • u x) :=
  ⟨hu.1.const_smul a, fun x k => congrArg (a • ·) (hu.2 x k)⟩

private theorem cellJet_smul {u : Field d m} {k : ℕ} {B : ℝ} (hu : TorusSmooth u)
    (h : CellJetBound k B u) (a : ℝ) : CellJetBound k (‖a‖ * B) (fun x => a • u x) := by
  intro w hw x
  rw [cellDerivs_smul hu a w, norm_smul]
  exact mul_le_mul_of_nonneg_left (h w hw x) (norm_nonneg _)

private theorem cellDerivs_sum {ι : Type*} [Fintype ι] {f : ι → Field d m}
    (hf : ∀ i, TorusSmooth (f i)) (w : List (Fin d)) :
    cellDerivs w (fun x => ∑ i, f i x) = fun x => ∑ i, cellDerivs w (f i) x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [cellDerivs, ih]
    funext x
    unfold derivCoord
    rw [fderiv_fun_sum (fun j _ =>
      ((TorusSmoothData.proof d (f j) (hf j)).1 w).1.1.differentiable (by simp) x)]
    exact sum_apply _ _ _

private theorem cellDerivs_add {f g : Field d m} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (w : List (Fin d)) :
    cellDerivs w (fun x => f x + g x) = fun x => cellDerivs w f x + cellDerivs w g x := by
  have hs (u : Field d m) (h : ContDiff ℝ ∞ u) (w : List (Fin d)) :
      ContDiff ℝ ∞ (cellDerivs w u) := by
    induction w with
    | nil => exact h
    | cons i w ih =>
      exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [cellDerivs, ih, derivCoord]
    funext x
    change fderiv ℝ (cellDerivs w f + cellDerivs w g) x (basis i) = _
    rw [fderiv_add ((hs f hf w).differentiable (by simp) x)
      ((hs g hg w).differentiable (by simp) x)]
    rfl

private theorem cellJet_add {f g : Field d m} {k : ℕ} {B C : ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfB : CellJetBound k B f) (hgC : CellJetBound k C g) :
    CellJetBound k (B + C) (fun x => f x + g x) := by
  intro w hw x
  rw [cellDerivs_add hf hg]
  exact (norm_add_le _ _).trans (add_le_add (hfB w hw x) (hgC w hw x))

private theorem neumann_datum_jet {A : Coeff d m} {χ χstar : Corrector d m} {H : Tensor d m}
    {Φ : FluxPotential d m} (hcells : HasCells A χ χstar H)
    (hΦ : HasFluxPotential (adjoint A) (effective (adjoint A) χstar) χstar Φ)
    {B : ℝ} (hB : 0 ≤ B) (j : Fin d) (β : Fin m)
    (hBjet : ∀ i, CellJetBound 2 B
      (fluxDefect (adjoint A) (effective (adjoint A) χstar) χstar i j β))
    (n₁ n₂ : Point d) :
    ContDiff ℝ ∞ (neumannLiftDatum A H χstar n₁ j β - neumannLiftDatum A H χstar n₂ j β) ∧
    CellJetBound 2 ((d : ℝ) * B * ‖n₁ - n₂‖)
      (neumannLiftDatum A H χstar n₁ j β - neumannLiftDatum A H χstar n₂ j β) := by
  let b := fun i => fluxDefect (adjoint A) (effective (adjoint A) χstar) χstar i j β
  have hbs (i : Fin d) : TorusSmooth (b i) := by
    have hb : b i = fun y => ∑ l, derivCoord l (Φ l i j β) y :=
      funext (hΦ.2 i j β)
    rw [hb]
    have hcol (l : Fin d) : TorusSmooth (Φ l i j β) :=
      ⟨(hΦ.1 l i j β).1, (hΦ.1 l i j β).2.1⟩
    have hd (l : Fin d) : TorusSmooth (derivCoord l (Φ l i j β)) :=
      ((TorusSmoothData.proof d _ (hcol l)).1 [l]).1
    refine ⟨?_, ?_⟩
    · simpa only [Finset.sum_apply] using
        (ContDiff.sum (s := Finset.univ) (fun l _ => (hd l).1))
    · intro y z
      exact Finset.sum_congr rfl fun l _ => (hd l).2 y z
  have heff : ∀ i α, effective (adjoint A) χstar i j α β = H j i β α := by
    obtain ⟨_, _, _, _, _, _, _, h, _⟩ := hcells
    intro i α
    exact congrFun (congrFun (congrFun (congrFun (congrFun h (0 : Point d)) i) j) α) β
  have hdatum (n : Point d) : neumannLiftDatum A H χstar n j β =
      fun x => ∑ i, -(n i) • b i x := by
    funext x
    apply PiLp.ext
    intro α
    change _ = PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) α (∑ i, -(n i) • b i x)
    rw [map_sum]
    simp only [neumannLiftDatum, vec, WithLp.ofLp_toLp, PiLp.proj_apply, PiLp.smul_apply,
      smul_eq_mul, b, fluxDefect, PiLp.sub_apply, heff]
    exact Finset.sum_congr rfl fun i _ => by ring
  let a := fun i : Fin d => -((n₁ - n₂) i)
  have he : neumannLiftDatum A H χstar n₁ j β - neumannLiftDatum A H χstar n₂ j β =
      fun x => ∑ i, a i • b i x := by
    funext x
    simp only [hdatum, Pi.sub_apply, ← Finset.sum_sub_distrib, ← sub_smul, a,
      PiLp.sub_apply, neg_sub_neg, neg_sub]
  rw [he]
  have hterm (i : Fin d) : TorusSmooth (fun x => a i • b i x) := torus_smul (hbs i) (a i)
  refine ⟨?_, ?_⟩
  · simpa only [Finset.sum_apply] using
      (ContDiff.sum (s := Finset.univ) (fun i _ => (hterm i).1))
  · intro w hw x
    rw [cellDerivs_sum hterm w]
    refine (norm_sum_le _ _).trans ?_
    calc
      (∑ i, ‖cellDerivs w (fun x => a i • b i x) x‖) ≤
          ∑ _ : Fin d, ‖n₁ - n₂‖ * B := by
        exact Finset.sum_le_sum fun i _ =>
          (cellJet_smul (hbs i) (hBjet i) (a i) w hw x).trans
            (mul_le_mul_of_nonneg_right (by rw [show ‖a i‖ = ‖(n₁ - n₂) i‖ from norm_neg _]; exact coord_bound (n₁ - n₂) i) hB)
      _ = _ := by simp; ring

private theorem tangent_potential {A : Coeff d m} {χ χstar : Corrector d m} {H : Tensor d m}
    {Φ : FluxPotential d m} (hcells : HasCells A χ χstar H)
    (hΦ : HasFluxPotential (adjoint A) (effective (adjoint A) χstar) χstar Φ)
    (n : Point d) (k : Fin d) (β : Fin m) :
    neumannLiftDatum A H χstar n k β =
      liftTangentDatum n (fun i j θ => (-1 / 2 : ℝ) • Φ j i k β θ) := by
  funext θ
  rw [CellNeumannLiftDatum.proof d m A χ χstar H Φ hcells hΦ n θ k β]
  unfold liftTangentDatum
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : ContDiff ℝ ∞ (Φ j i k β) := (hΦ.1 j i k β).1
  change _ = fderiv ℝ ((-1 / 2 : ℝ) • Φ j i k β) θ (tangent n i j)
  rw [fderiv_const_smul (h.differentiable (by simp) θ), smul_apply]

private theorem dirichlet_forced {A : Coeff d m} {n : Point d} {W : LiftFunction d m}
    {X : Fin d → LiftFunction d m} (hW : LiftClass n W) (hX : LiftFluxData X)
    (hbulk : ∀ θ t, 0 < t → dataLiftDiv n (fun i => liftFlux A n W i + X i) (θ, t) = 0)
    (hface : ∀ θ, W (θ, 0) = 0) :
    LiftForced .dirichlet A n 0 (fun i z => 0 - X i z) W := by
  refine ⟨fluxData_sub fluxData_zero hX, hW, ?_, hface⟩
  intro θ t ht
  simp only [zero_sub, sub_neg_eq_add]
  exact hbulk θ t ht

private theorem trace_sum {n₁ n₂ : Point d} {u v : LiftFunction d m}
    (hu : LiftClass n₁ u) (hv : LiftClass n₂ v) {B C : ℝ}
    (hW : LpBound 2 (torus d)
      (fun θ => liftStack (fun i => liftDeriv n₂ i (u - v)) (θ, 0)) B)
    (hE : LpBound 2 (torus d)
      (fun θ => liftStack (fun i z => liftDeriv n₁ i u z - liftDeriv n₂ i u z) (θ, 0)) C) :
    LpBound 2 (torus d)
      (fun θ => liftStack (fun i z => liftDeriv n₁ i u z - liftDeriv n₂ i v z) (θ, 0))
      (B + C) := by
  let F := fun θ => liftStack (fun i => liftDeriv n₂ i (u - v)) (θ, 0)
  let E := fun θ => liftStack (fun i z => liftDeriv n₁ i u z - liftDeriv n₂ i u z) (θ, 0)
  have hsum : LpBound 2 (torus d) (F + E) (B + C) :=
    ⟨hW.1.add hE.1, (lpNorm_add_le hW.1 (by norm_num [exponent])).trans (add_le_add hW.2 hE.2)⟩
  convert hsum using 1
  funext θ
  apply PiLp.ext
  intro i
  have hDu := (smoothAt_on hu.1 (x := (θ, 0)) le_rfl).differentiableAt (by simp)
  have hDv := (smoothAt_on hv.1 (x := (θ, 0)) le_rfl).differentiableAt (by simp)
  simp only [F, E, liftStack, liftDeriv, fderiv_sub hDu hDv, Pi.add_apply, sub_apply,
    PiLp.add_apply, PiLp.sub_apply, vec, WithLp.ofLp_toLp]
  abel

private theorem compare_columns
    (eqn : DataDifferenceEquation.Stmt)
    {A : Coeff d m} {n₁ n₂ : Point d} {u v : LiftFunction d m}
    {s κ η J D Z T F : ℝ}
    (hs : 0 < s) (hη : 0 < η) (hη₁ : η < 1)
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hJ : 0 < J)
    (hD : 0 < D) (hZ : 0 < Z) (hT : 0 < T) (hF : 0 ≤ F)
    (hA : SmoothCoefficients A) (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1)
    (hu : LiftClass n₁ u) (hue : LiftEquation A n₁ u)
    (hv : LiftClass n₂ v) (hve : LiftEquation A n₂ v)
    (hjets : ∀ j P, ∃ B > 0, DataProfileJet n₁ u κ η j P B)
    (hjet : DataProfileJet n₁ u κ η 3 4 J)
    (hext : ∀ (q : Field d m) (B : ℝ), 0 ≤ B → CellUnknown q → CellJetBound 2 B q →
      ∃ Y : Fin d → LiftFunction d m, LiftFluxData Y ∧
        (∀ θ t, 0 < t → dataLiftDiv n₂ Y (θ, t) = 0) ∧ dataFaceFlux n₂ Y = q ∧
        DataWeightedFluxBound s Y (Z * κ ^ (-s / 2) * B))
    (htrace : ∀ bc (G : Fin d → LiftFunction d m) (w : LiftFunction d m) (B : ℝ),
      LiftFluxData G → LiftForced bc A n₂ 0 G w → DataWeightedFluxBound s G B →
      LpBound 2 (torus d) (fun θ => liftStack (fun i => liftDeriv n₂ i w) (θ, 0)) (T * B))
    (hbulk : DataWeightedFluxBound s (dataBulkCorrection A n₁ n₂ u)
      (D * ‖n₁ - n₂‖ * κ ^ (-(η + s / 2))))
    (hface : CellJetBound 2 (D * ‖n₁ - n₂‖ * κ ^ (-η))
      (fun θ => dataFaceFlux (n₂ - n₁) (liftFlux A n₁ u) θ -
        dataSourcePrimitive (dataDiffSource A n₁ n₂ u) (θ, 0)))
    (hbc : (∀ θ, u (θ, 0) = v (θ, 0)) ∨
      ∃ b₁ b₂ : Field d m, NeumannLift A n₁ b₁ u ∧ NeumannLift A n₂ b₂ v ∧
        ContDiff ℝ ∞ (b₁ - b₂) ∧ CellJetBound 2 (F * ‖n₁ - n₂‖) (b₁ - b₂)) :
    LpBound 2 (torus d)
      (fun θ => liftStack (fun i z => liftDeriv n₁ i u z - liftDeriv n₂ i v z) (θ, 0))
      ((T * (D + Z * (F + D)) + (d : ℝ) * m * (3 * d) * J) *
        ‖n₁ - n₂‖ * κ ^ (-(η + s / 2))) := by
  let W := u - v
  let X := dataBulkCorrection A n₁ n₂ u
  let δ := ‖n₁ - n₂‖
  let loss := κ ^ (-(η + s / 2))
  let extra : Field d m := fun θ => dataFaceFlux (n₂ - n₁) (liftFlux A n₁ u) θ -
    dataSourcePrimitive (dataDiffSource A n₁ n₂ u) (θ, 0)
  let q := dataFaceFlux n₂ (fun i => liftFlux A n₂ W i + X i)
  obtain ⟨hW, hX, _, hdiv, hq, hqe⟩ :=
    eqn A n₁ n₂ u v κ η hA hn₁ hn₂ hκ hκ₁ hη hη₁ hu hue hv hve hjets
  have hdivX : ∀ θ t, 0 < t → dataLiftDiv n₂ (fun i => liftFlux A n₂ W i + X i) (θ, t) = 0 :=
    fun θ t ht => (hdiv θ t ht).2
  have hWtrace : LpBound 2 (torus d)
      (fun θ => liftStack (fun i => liftDeriv n₂ i W) (θ, 0))
      (T * ((D + Z * (F + D)) * δ * loss)) := by
    rcases hbc with hDir | ⟨b₁, b₂, h₁, h₂, hbs, hb⟩
    · have hforce := dirichlet_forced hW hX hdivX (fun θ => sub_eq_zero.mpr (hDir θ))
      have hw := weighted_sub fluxData_zero hX (weighted_zero s) hbulk
      have h := htrace .dirichlet _ _ _ hforce.1 hforce hw
      refine ⟨h.1, h.2.trans ?_⟩
      change T * (0 + D * δ * loss) ≤ T * ((D + Z * (F + D)) * δ * loss)
      rw [zero_add]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (norm_nonneg _))
          (Real.rpow_nonneg hκ.le _)) hT.le
    · have hqe' : q = fun θ => (b₁ - b₂) θ + extra θ := by
        funext θ
        rw [show q θ = _ from hqe θ]
        rw [show dataFaceFlux n₁ (liftFlux A n₁ u) θ = b₁ θ from h₁.2.2.2.2.2.2 θ,
          show dataFaceFlux n₂ (liftFlux A n₂ v) θ = b₂ θ from h₂.2.2.2.2.2.2 θ]
        simp only [Pi.sub_apply, extra]
        abel
      have hes : ContDiff ℝ ∞ extra := by
        have he : extra = q - (b₁ - b₂) := by
          funext θ
          simp only [hqe', Pi.sub_apply, add_sub_cancel_left]
        rw [he]
        exact hq.1.1.sub hbs
      have hκpow := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hκ hκ₁ (neg_nonpos.mpr hη.le)
      have hqj : CellJetBound 2 ((F + D) * δ * κ ^ (-η)) q := by
        rw [hqe']
        have hb' : CellJetBound 2 (F * δ * κ ^ (-η)) (b₁ - b₂) :=
          fun w hw θ => (hb w hw θ).trans
            (le_mul_of_one_le_right (mul_nonneg hF (norm_nonneg _)) hκpow)
        rw [show (F + D) * δ * κ ^ (-η) = F * δ * κ ^ (-η) + D * δ * κ ^ (-η) by ring]
        exact cellJet_add hbs hes hb' hface
      obtain ⟨Y, hY, hYdiv, hYq, hYb⟩ :=
        hext q _ (by dsimp [δ]; positivity) hq hqj
      have hi₁ := h₁.2.2.2.2.1
      have hi₂ := h₂.2.2.2.2.1
      have hint : Integrable (fun θ => W (θ, 0)) (torus d) := hi₁.sub hi₂
      have hmean : average (fun θ => W (θ, 0)) = 0 := by
        rw [average, show (fun θ => W (θ, 0)) = (fun θ => u (θ, 0) - v (θ, 0)) from rfl,
          integral_sub hi₁ hi₂]
        change average (fun θ => u (θ, 0)) - average (fun θ => v (θ, 0)) = 0
        rw [h₁.2.2.2.2.2.1, h₂.2.2.2.2.2.1, sub_self]
      have hforce := conormal_forced hA hW hX hY hdivX hYdiv hYq hint hmean
      have hw := weighted_sub hY hX hYb hbulk
      have h := htrace .conormal _ _ _ hforce.1 hforce hw
      refine ⟨h.1, h.2.trans_eq ?_⟩
      change T * (Z * κ ^ (-s / 2) * ((F + D) * δ * κ ^ (-η)) + D * δ * loss) = _
      have hpow : κ ^ (-s / 2) * κ ^ (-η) = loss := by
        rw [← Real.rpow_add hκ]
        congr 1
        ring
      calc
        _ = T * (Z * ((F + D) * δ) * (κ ^ (-s / 2) * κ ^ (-η)) + D * δ * loss) := by ring
        _ = _ := by rw [hpow]; ring
  have hE := direction_trace hn₁ hn₂ hκ hκ₁ hη hJ hu hjet
  have H := trace_sum hu hv hWtrace hE
  refine ⟨H.1, H.2.trans ?_⟩
  have hpow : κ ^ (-η) ≤ loss := Real.rpow_le_rpow_of_exponent_ge hκ hκ₁ (by linarith)
  calc
    _ ≤ T * ((D + Z * (F + D)) * δ * loss) +
        (d : ℝ) * m * (3 * d) * J * δ * loss := by gcongr
    _ = _ := by ring

/-- Uniform projected traces and comparison at the smaller Diophantine certificate.
SZ17 L688–693 and L1320–1325 with the loss from PROOF §7.5. -/
public theorem DataLayerTrace.of_inputs
    (hDifference : DataDifferenceEquation.Stmt) (hBounds : DataDifferenceBounds.Stmt)
    (hExtension : DataConormalExtension.Stmt) (hTrace : DataForcedTrace.Stmt)
    (hAdjoint : CellAdjointCoefficients.Stmt) (hCorrector : CellCorrectorBounds.Stmt)
    (hDefect : CellFluxDefectBounds.Stmt) (hPotential : CellFluxPotential.Stmt)
    (hEnergy : LiftHomogeneousEnergy.Stmt) (hDGradient : LiftDirichletGradient.Stmt)
    (hNGradient : LiftNeumannGradient.Stmt) (hDecay : LiftDecay.Stmt)
    (hPower : LiftPowerEstimate.Stmt) : DataLayerTrace.Stmt := by
  intro d γ hd hγ
  let η := min (γ / 4) (1 / 4 : ℝ)
  let s := η
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη₁ : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hs : 0 < s := hη
  have hs₁ : s < 1 := hη₁
  have hγloss : η + s / 2 ≤ γ := by
    change η + η / 2 ≤ γ
    linarith [min_le_left (γ / 4) (1 / 4 : ℝ)]
  obtain ⟨R, hDecayR⟩ := hDecay d 3 4 η hd hη hη₁
  let b := max (R + 1) (d + 4)
  let k := b + 2 * d + 6
  have hRb : R + 1 ≤ b := le_max_left _ _
  have hdb : d + 4 ≤ b := le_max_right _ _
  refine ⟨k, by dsimp [k]; omega, ?_⟩
  intro m ℓ M hm
  let ell := if 0 < ℓ then ℓ else 1
  let budget := max M 0
  have hell : 0 < ell := by dsimp [ell]; split <;> positivity
  have hbudget : 0 ≤ budget := le_max_right _ _
  obtain ⟨Bχ, hBχ, hχ⟩ := hCorrector d m b ell budget hell hbudget
  obtain ⟨Bf, hBf, hf⟩ := hDefect d m (b + d + 3) ell budget hell hbudget
  obtain ⟨PΦ, hPΦ, hΦ⟩ := hPotential d m
  let B := max Bχ (PΦ b * Bf)
  have hB : 0 < B := hBχ.trans_le (le_max_left _ _)
  obtain ⟨E, hE, hEbound⟩ := hEnergy d R hd m ell budget hell hbudget
  obtain ⟨Dg, hDg, hDgbound⟩ := hDGradient d hd m ell budget hell hbudget
  obtain ⟨Ng, hNg, hNgbound⟩ := hNGradient d hd m ell budget hell hbudget
  let L := max Dg Ng * B
  have hL : 0 < L := mul_pos (hDg.trans_le (le_max_left _ _)) hB
  obtain ⟨J, hJ, hJbound⟩ := hDecayR m ell budget (E * B) L hell hbudget
  obtain ⟨D, hD, hDbound⟩ := hBounds d m s η budget J hs hs₁ hη hη₁ hbudget hJ.le
  obtain ⟨Z, hZ, hZbound⟩ := hExtension d m s hs hs₁
  obtain ⟨P, hP, hPbound⟩ := hPower d (s - 1) hd (by linarith) (by linarith)
    m ell budget hell hbudget
  obtain ⟨T, hT, hTbound⟩ := hTrace d m ell budget s P hd hm hs hs₁ hP
  let F := (d : ℝ) * Bf
  have hF : 0 ≤ F := by dsimp [F]; positivity
  let Ccomp := T * (D + Z * (F + D)) + (d : ℝ) * m * (3 * d) * J
  have hCcomp : 0 < Ccomp := by dsimp [Ccomp]; positivity
  refine ⟨1 + L + Ccomp, by positivity, ?_⟩
  intro A χ χstar H hA hAs hAk hcells
  let Astar := adjoint A
  have hEll : Elliptic ell A := by
    simpa only [ell, ite_eq_left hA.1] using hA
  obtain ⟨hae, has, hab⟩ := hAdjoint d m ell A
  have hAe : Elliptic ell Astar := hae hEll
  have hAs' : SmoothCoefficients Astar := has hAs
  have hcoef (a : ℕ) (ha : a ≤ k) : CoefficientBound a budget Astar := by
    have h := hab k M hAk
    intro r hr y hy i j α β
    exact (h r (hr.trans ha) y hy i j α β).trans (le_max_left _ _)
  have hBχstar := hχ Astar χstar hAe hAs' (hcoef _ (by dsimp [k]; omega)) hcells.2.1
  have hBfstar := hf Astar χstar hAe hAs'
    (hcoef _ (by dsimp [k]; omega)) hcells.2.1
  obtain ⟨Φ, hΦprop, hΦbound⟩ := hΦ Astar χstar hAs' hcells.2.1
  let g : Corrector d m := fun j β θ => -χstar j β θ
  have hgs (j : Fin d) (β : Fin m) : TorusSmooth (g j β) :=
    ⟨(hcells.2.1 j β).1.neg, fun θ z => congrArg Neg.neg ((hcells.2.1 j β).2.1 θ z)⟩
  have hgj (a : ℕ) (ha : a ≤ b) (j : Fin d) (β : Fin m) : CellJetBound a B (g j β) := by
    have hsm : TorusSmooth (χstar j β) := ⟨(hcells.2.1 j β).1, (hcells.2.1 j β).2.1⟩
    have hj := cellJet_smul hsm (hBχstar j β) (-1)
    intro w hw θ
    have hh : ‖cellDerivs w (g j β) θ‖ ≤ Bχ := by
      simpa only [neg_one_smul, norm_neg, norm_one, one_mul, g] using hj w (hw.trans ha) θ
    exact hh.trans (le_max_left _ _)
  let f (j : Fin d) (β : Fin m) : Fin d → Fin d → Field d m :=
    fun i l θ => (-1 / 2 : ℝ) • Φ l i j β θ
  have hfj (a : ℕ) (ha : a ≤ b) (j : Fin d) (β : Fin m) (i l : Fin d) :
      TorusSmooth (f j β i l) ∧ CellJetBound a B (f j β i l) := by
    have hsm : TorusSmooth (Φ l i j β) :=
      ⟨(hΦprop.1 l i j β).1, (hΦprop.1 l i j β).2.1⟩
    have hj := cellJet_smul hsm (hΦbound b Bf hBfstar l i j β) (-1 / 2)
    refine ⟨torus_smul hsm _, ?_⟩
    intro w hw θ
    refine (hj w (hw.trans ha) θ).trans ((mul_le_of_le_one_left ?_ ?_).trans (le_max_right _ _))
    · exact mul_nonneg (hPΦ b).le hBf.le
    · norm_num [Real.norm_eq_abs]
  have hprofiles (n : Point d) (V : CylinderCorrector d m)
      (hp : DirichletLayers A χstar n V ∨ NeumannLayers A H χstar n V) :
      ‖n‖ = 1 ∧ ∀ j β, LiftClass n (V j β) ∧ LiftEquation Astar n (V j β) ∧
        liftGradJet n (V j β) R ≤ E * B ∧
        ∀ i θ t, 0 ≤ t → ‖liftDeriv n i (V j β) (θ, t)‖ ≤ L / (1 + t) := by
    have he := hEbound Astar hAe hAs' (hcoef R (by dsimp [k]; omega)) n
    have hcg := hcoef (2 * d + 6) (by dsimp [k]; omega)
    rcases hp with hp | hp
    · refine ⟨hp.1, fun j β => ?_⟩
      have hv : DirichletLift Astar n (g j β) (V j β) := (hp.2 j β).1
      refine ⟨hv.1, hv.2.1, (he hp.1).1 _ _ B (hgs j β) (hgj _ hRb j β) hv,
        fun i θ t ht => ?_⟩
      have hg := hDgbound Astar hAe hAs' hcg n hp.1 _ _ B (hgs j β) (hgj _ hdb j β) hv i θ t ht
      exact hg.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hB.le) (by linarith))
    · refine ⟨hp.1.1, fun j β => ?_⟩
      have hv := (hp.2 j β).1
      rw [tangent_potential hcells hΦprop n j β] at hv
      refine ⟨hv.1, hv.2.1, (he hp.1.1).2 hp.1 _ _ B (hfj _ hRb j β) hv,
        fun i θ t ht => ?_⟩
      have hg := hNgbound Astar hAe hAs' hcg n hp.1 _ _ B (hfj _ hdb j β) hv i θ t ht
      exact hg.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hB.le) (by linarith))
  constructor
  · intro n V hv i j β θ
    have hb := ((hprofiles n V hv).2 j β).2.2.2 i θ 0 le_rfl
    simpa only [add_zero, div_one] using hb.trans (show L / (1 + 0) ≤ 1 + L + Ccomp by
      simp only [add_zero, div_one]; linarith)
  · intro n₁ n₂ V₁ V₂ hκ₁ hκ₂ hp j β
    obtain ⟨hn₁, h₁⟩ := hprofiles n₁ V₁ (hp.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
    obtain ⟨hn₂, h₂⟩ := hprofiles n₂ V₂ (hp.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2))
    obtain ⟨hu, hue, huE, huL⟩ := h₁ j β
    obtain ⟨hv, hve, _, _⟩ := h₂ j β
    let κ := min (dioKappa n₁) (dioKappa n₂)
    have hκ : 0 < κ := lt_min hκ₁ hκ₂
    have hκle : κ ≤ 1 := (min_le_left _ _).trans ((DioKappaFacts.proof.2.1 n₁).2)
    have hcert (n : Point d) (hn : ‖n‖ = 1) (hkn : κ ≤ dioKappa n)
        (z : Fin d → ℤ) (hz : z ≠ 0) :
        κ * ‖lattice z‖ ^ (-2 : ℝ) ≤ ‖project n (lattice z)‖ :=
      (mul_le_mul_of_nonneg_right hkn (by positivity)).trans (DioKappaFacts.proof.2.2 n hn |>.2 z hz)
    have hc₁ := hcert n₁ hn₁ (min_le_left _ _)
    have hc₂ := hcert n₂ hn₂ (min_le_right _ _)
    have hzero := hcoef 0 (Nat.zero_le _)
    obtain ⟨_, hproj, _, hphase⟩ :=
      hJbound Astar hAe hAs' hzero n₁ κ hn₁ hκ hκle hc₁ _ hu hue huE huL
    have hjet : DataProfileJet n₁ (V₁ j β) κ η 3 4 J :=
      fun i hi θ t ht => ⟨fun l => hproj i hi l θ t ht, fun l => hphase i hi l θ t ht⟩
    have hjets (r Q : ℕ) : ∃ B' > 0, DataProfileJet n₁ (V₁ j β) κ η r Q B' := by
      obtain ⟨R', hR'⟩ := hDecay d r Q η hd hη hη₁
      obtain ⟨J', hJ', hJ'bound⟩ := hR' m ell budget (liftGradJet n₁ (V₁ j β) R') L hell hbudget
      obtain ⟨_, hg', _, hp'⟩ := hJ'bound Astar hAe hAs' hzero n₁ κ hn₁ hκ hκle hc₁
        _ hu hue le_rfl huL
      exact ⟨J', hJ', fun i hi θ t ht => ⟨fun l => hg' i hi l θ t ht, fun l => hp' i hi l θ t ht⟩⟩
    obtain ⟨_, _, hbulk, hface⟩ := hDbound Astar n₁ n₂ (V₁ j β) κ hAs'
      (hcoef 3 (by dsimp [k]; omega)) hn₁ hn₂ hκ hκle hu hjets hjet
    have htr (bc : BoundaryCondition) :=
      hTbound Astar n₂ bc hAe hAs' (hcoef 1 (by dsimp [k]; omega)) hn₂
        (hPbound Astar hAe hAs' (hcoef (2 * d + 6) (by dsimp [k]; omega)) bc n₂ hn₂)
    have hx (q : Field d m) (B₀ : ℝ) (hB₀ : 0 ≤ B₀) :=
      hZbound n₂ κ B₀ hn₂ hκ hκle hB₀ hc₂ q
    have hcmp := compare_columns hDifference hs hη hη₁ hκ hκle hJ hD hZ hT hF hAs'
      hn₁ hn₂ hu hue hv hve hjets hjet hx htr hbulk hface
    have h := hcmp (by
      rcases hp with ⟨hD₁, hD₂⟩ | ⟨hN₁, hN₂⟩
      · exact Or.inl (fun θ => ((hD₁.2 j β).1.2.2 θ).trans ((hD₂.2 j β).1.2.2 θ).symm)
      · exact Or.inr ⟨_, _, (hN₁.2 j β).1, (hN₂.2 j β).1,
          neumann_datum_jet hcells hΦprop hBf.le j β
            (fun i w hw θ => hBfstar i j β w (by omega) θ) n₁ n₂⟩)
    refine ⟨h.1, h.2.trans ?_⟩
    change Ccomp * ‖n₁ - n₂‖ * κ ^ (-(η + s / 2)) ≤
      (1 + L + Ccomp) * ‖n₁ - n₂‖ * κ ^ (-γ)
    have hloss : κ ^ (-(η + s / 2)) ≤ κ ^ (-γ) :=
      Real.rpow_le_rpow_of_exponent_ge hκ hκle (neg_le_neg hγloss)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
      hloss (Real.rpow_nonneg hκ.le _) (by positivity)

end BoundaryLayers
