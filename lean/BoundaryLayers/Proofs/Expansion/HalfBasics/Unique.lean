/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Expansion.HalfSpace
public import BoundaryLayers.Proofs.Expansion.HalfBasics.Transport
import all BoundaryLayers.Proofs.Lift.VariationalTests.VariationalTests
import BoundaryLayers.Proofs.Cell.Fourier.Main

/-! Uniqueness in the energy class. Expansion paper, (IV). -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private instance : SFinite (torus d) := by unfold torus; infer_instance

/-- A smooth periodic coefficient field is bounded. -/
private theorem coeff_bounded {A : Coeff d m} (hA : SmoothCoefficients A) :
    ∃ K ≥ 0, ∀ y i j α β, ‖A y i j α β‖ ≤ K := by
  have h (p : Fin d × Fin d × Fin m × Fin m) : ∃ B ≥ 0, ∀ y, ‖A y p.1 p.2.1 p.2.2.1 p.2.2.2‖ ≤ B := by
    let a := fun x : Point d => A x p.1 p.2.1 p.2.2.1 p.2.2.2
    have hs : TorusSmooth a := ⟨hA.2 _ _ _ _, fun x k =>
      congrArg (fun c : Tensor d m => c p.1 p.2.1 p.2.2.1 p.2.2.2) (hA.1 x k)⟩
    obtain ⟨B, hB0, hB⟩ := (TorusSmoothData.proof d a hs).2 0
    exact ⟨B, hB0, fun y => by simpa only [cellDerivs] using hB [] (by simp) y⟩
  choose B hB0 hB using h
  refine ⟨∑ p, B p, Finset.sum_nonneg fun p _ => hB0 p, fun y i j α β => ?_⟩
  exact (hB (i, j, α, β) y).trans
    (Finset.single_le_sum (fun p _ => hB0 p) (Finset.mem_univ (i, j, α, β)))

private theorem flux_memLp {A : Coeff d m} {ν : Point d} {u : LiftFunction d m}
    (hA : SmoothCoefficients A) (hu : SmoothNear (cylinder d) u)
    (hD : ∀ i, MemLp (liftDeriv ν i u) 2 (cylinderMeasure d)) (i : Fin d) :
    MemLp (liftFlux A ν u i) 2 (cylinderMeasure d) := by
  obtain ⟨K, hK0, hK⟩ := coeff_bounded hA
  have hm : AEStronglyMeasurable (liftFlux A ν u i) (cylinderMeasure d) :=
    cylinder_measurable (smooth_applied hA (F := fun j => liftDeriv ν j u)
      (fun j => smoothDirection hu _) ν i)
  refine MemLp.of_eval_piLp fun α => ?_
  have hb : MemLp (fun z => ∑ j, ∑ _β : Fin m, K * ‖liftDeriv ν j u z‖) 2 (cylinderMeasure d) :=
    memLp_finsetSum _ fun j _ => memLp_finsetSum _ fun _ _ => (hD j).norm.const_mul K
  refine hb.mono' ((PiLp.continuous_apply 2 _ α).comp_aestronglyMeasurable hm) (ae_of_all _ fun z => ?_)
  change ‖∑ j, ∑ β, A (z.1 - z.2 • ν) i j α β * liftDeriv ν j u z β‖ ≤ _
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (hK _ _ _ _ _) (PiLp.norm_apply_le _ _) (norm_nonneg _) hK0

private theorem flux_coercive {A : Coeff d m} {ell : ℝ} (he : Elliptic ell A) (ν : Point d)
    (u : LiftFunction d m) (z : Point d × ℝ) :
    ell * ∑ i, ‖liftDeriv ν i u z‖ ^ 2 ≤
      ∑ i, inner ℝ (liftFlux A ν u i z) (liftDeriv ν i u z) := by
  have h := (he.2 (z.1 - z.2 • ν) fun i α => liftDeriv ν i u z α).1
  have h1 : gradientNormSq (fun i α => liftDeriv ν i u z α) = ∑ i, ‖liftDeriv ν i u z‖ ^ 2 := by
    exact Finset.sum_congr rfl fun i _ => (EuclideanSpace.real_norm_sq_eq _).symm
  have h2 : energyForm A (z.1 - z.2 • ν) (fun i α => liftDeriv ν i u z α) =
      ∑ i, inner ℝ (liftFlux A ν u i z) (liftDeriv ν i u z) := by
    unfold energyForm
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PiLp.inner_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [liftFlux, vec, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => by ring
  rwa [h1, h2] at h

/-- The energy identity with the square of a cutoff in the depth. -/
private theorem cutoff_energy {A : Coeff d m} {ν : Point d} {u : LiftFunction d m}
    (hA : SmoothCoefficients A) (hu : SmoothNear (cylinder d) u)
    (hp : ∀ t ≥ 0, Periodic fun θ => u (θ, t))
    (heq : ∀ θ t, 0 < t → (∑ i, liftDeriv ν i (liftFlux A ν u i) (θ, t)) = 0)
    (h0 : ∀ θ, u (θ, 0) = 0) {R : ℝ} (hR : 0 < R) :
    Integrable (fun z => liftCut R z.2 ^ 2 *
        ∑ i, inner ℝ (liftFlux A ν u i z) (liftDeriv ν i u z)) (cylinderMeasure d) ∧
    Integrable (fun z => 2 * liftCut R z.2 * deriv (liftCut R) z.2 *
        ∑ i, ν i * inner ℝ (liftFlux A ν u i z) (u z)) (cylinderMeasure d) ∧
    (∫ z, liftCut R z.2 ^ 2 * ∑ i, inner ℝ (liftFlux A ν u i z) (liftDeriv ν i u z)
        ∂cylinderMeasure d) =
      ∫ z, 2 * liftCut R z.2 * deriv (liftCut R) z.2 *
        ∑ i, ν i * inner ℝ (liftFlux A ν u i z) (u z) ∂cylinderMeasure d := by
  have hD i : SmoothNear (cylinder d) (liftDeriv ν i u) := smoothDirection hu _
  have hDp i : ∀ t ≥ 0, Periodic fun θ => liftDeriv ν i u (θ, t) := periodicDirection hu hp _
  have hQ i : SmoothNear (cylinder d) (liftFlux A ν u i) := smooth_applied hA hD ν i
  have hQp i : ∀ t ≥ 0, Periodic fun θ => liftFlux A ν u i (θ, t) := periodic_applied hA hDp ν i
  have hχ := liftCut_smooth R
  set w : LiftFunction d m := fun z => liftCut R z.2 • u z with hwdef
  set v : LiftFunction d m := fun z => liftCut R z.2 • w z with hvdef
  have hw : SmoothNear (cylinder d) w := smooth_depth_smul hu hχ
  have hv : SmoothNear (cylinder d) v := smooth_depth_smul hw hχ
  have hvp : ∀ t ≥ 0, Periodic fun θ => v (θ, t) := fun t ht θ k =>
    congrArg (fun x => liftCut R t • liftCut R t • x) (hp t ht θ k)
  have hvR : ∀ θ t, 2 * R ≤ t → v (θ, t) = 0 := fun θ t ht => by
    simp [hvdef, liftCut_zero hR ht]
  have hcut : ∀ t, 2 * R < t → liftCut R t = 0 := fun t ht => liftCut_zero hR ht.le
  have hχc : Continuous fun z : CArg d => liftCut R z.2 := hχ.continuous.comp continuous_snd
  have hχ'c : Continuous fun z : CArg d => deriv (liftCut R) z.2 :=
    (hχ.continuous_deriv (by simp)).comp continuous_snd
  have hcont {f : CArg d → Value m} (hf : SmoothNear (cylinder d) f) (z : CArg d)
      (hz : z ∈ cylinder d) : ContinuousAt f z := (smoothAt hf (z := z) hz).continuousAt
  have hI1 : Integrable (fun z => liftCut R z.2 ^ 2 *
      ∑ i, inner ℝ (liftFlux A ν u i z) (liftDeriv ν i u z)) (cylinderMeasure d) := by
    refine integral_compact_depth (R := 2 * R) (fun z hz => ?_) (fun θ t ht => by simp [hcut t ht])
    refine ((hχc.continuousAt.pow 2).mul (tendsto_finsetSum _ fun i _ => ?_)).continuousWithinAt
    exact (hcont (hQ i) z hz).inner (hcont (hD i) z hz)
  have hI2 : Integrable (fun z => 2 * liftCut R z.2 * deriv (liftCut R) z.2 *
      ∑ i, ν i * inner ℝ (liftFlux A ν u i z) (u z)) (cylinderMeasure d) := by
    refine integral_compact_depth (R := 2 * R) (fun z hz => ?_) (fun θ t ht => by simp [hcut t ht])
    refine (((continuousAt_const.mul hχc.continuousAt).mul hχ'c.continuousAt).mul
      (tendsto_finsetSum _ fun i _ => ?_)).continuousWithinAt
    exact continuousAt_const.mul ((hcont (hQ i) z hz).inner (hcont hu z hz))
  refine ⟨hI1, hI2, ?_⟩
  let J := fun i (z : CArg d) =>
    inner ℝ (liftDeriv ν i (liftFlux A ν u i) z) (v z) +
      inner ℝ (liftFlux A ν u i z) (liftDeriv ν i v z)
  have hJI i : Integrable (J i) (cylinderMeasure d) := by
    refine integral_compact_depth (R := 2 * R) (fun z hz => ?_) (fun θ t ht => ?_)
    · exact (((hcont (smoothDirection (hQ i) _) z hz).inner (hcont hv z hz)).add
        ((hcont (hQ i) z hz).inner (hcont (smoothDirection hv _) z hz))).continuousWithinAt
    · have h1 : liftDeriv ν i v (θ, t) = 0 := by
        unfold liftDeriv
        rw [fderiv_zero_above hvR (z := (θ, t)) ht]
        rfl
      simp [J, h1, hvR θ t ht.le]
  have hJ0 i : (∫ z, J i z ∂cylinderMeasure d) = 0 := by
    have h := compact_depth_ibp (hQ i) hv (hQp i) hvp hvR (project ν (basis i)) (-ν i)
    have hb : (∫ θ, inner ℝ (liftFlux A ν u i (θ, 0)) (v (θ, 0)) ∂torus d) = 0 := by
      simp [hvdef, hwdef, h0]
    rw [hb, mul_zero, neg_zero] at h
    exact h
  have hsum : (∫ z, ∑ i, J i z ∂cylinderMeasure d) = 0 := by
    rw [integral_finsetSum _ fun i _ => hJI i]
    exact Finset.sum_eq_zero fun i _ => hJ0 i
  have hae : (fun z => ∑ i, J i z) =ᵐ[cylinderMeasure d] fun z =>
      liftCut R z.2 ^ 2 * (∑ i, inner ℝ (liftFlux A ν u i z) (liftDeriv ν i u z)) -
        2 * liftCut R z.2 * deriv (liftCut R) z.2 *
          ∑ i, ν i * inner ℝ (liftFlux A ν u i z) (u z) := by
    refine (depth_ae (d := d)).mono fun z hz => ?_
    have hdv i : liftDeriv ν i v z = liftCut R z.2 ^ 2 • liftDeriv ν i u z -
        (2 * liftCut R z.2 * deriv (liftCut R) z.2 * ν i) • u z := by
      rw [hvdef, cutoff_product_rule hw R ν i hz.le, hwdef, cutoff_product_rule hu R ν i hz.le]
      module
    have h1 : (∑ i, inner ℝ (liftDeriv ν i (liftFlux A ν u i) z) (v z)) = 0 := by
      rw [← sum_inner, heq z.1 z.2 hz, inner_zero_left]
    simp only [J, Finset.sum_add_distrib, h1, zero_add, hdv, inner_sub_right, real_inner_smul_right,
      Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [integral_congr_ae hae, integral_sub hI1 hI2, sub_eq_zero] at hsum
  exact hsum

/-- A homogeneous lifted solution with zero boundary values and square integrable gradient vanishes. -/
private theorem lift_zero {A : Coeff d m} {ell : ℝ} {ν : Point d} {u : LiftFunction d m}
    (he : Elliptic ell A) (hA : SmoothCoefficients A) (hν : ‖ν‖ = 1)
    (hu : SmoothNear (cylinder d) u) (hp : ∀ t ≥ 0, Periodic fun θ => u (θ, t))
    (hD : ∀ i, MemLp (liftDeriv ν i u) 2 (cylinderMeasure d))
    (heq : ∀ θ t, 0 < t → (∑ i, liftDeriv ν i (liftFlux A ν u i) (θ, t)) = 0)
    (h0 : ∀ θ, u (θ, 0) = 0) : ∀ θ t, 0 ≤ t → u (θ, t) = 0 := by
  let f := fun z : CArg d => fderiv ℝ u z (0, 1)
  have hf : MemLp f 2 (cylinderMeasure d) := by
    simp only [f, vertical_fderiv ν hν]
    exact (memLp_finsetSum _ fun i _ => (hD i).const_smul (ν i)).neg
  have hfi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  let e := fun θ => ∫ s in Ioi (0 : ℝ), ‖f (θ, s)‖ ^ 2
  have hei : Integrable e (torus d) := hfi.integral_prod_left
  have hQ i := flux_memLp hA hu hD i
  have hQi i := (memLp_two_iff_integrable_sq_norm (hQ i).aestronglyMeasurable).1 (hQ i)
  have hDi i := (memLp_two_iff_integrable_sq_norm (hD i).aestronglyMeasurable).1 (hD i)
  obtain ⟨C, hC, hbχ⟩ := liftCut_deriv_bound
  let M := 4 * C ^ 2 * ∫ θ, e θ ∂torus d
  let T := fun R i => ∫ z in {z : CArg d | R ≤ z.2}, ‖liftFlux A ν u i z‖ ^ 2 ∂cylinderMeasure d
  have hmeas R : MeasurableSet {z : CArg d | R ≤ z.2} :=
    measurableSet_le measurable_const measurable_snd
  have hT i : Tendsto (fun R => T R i) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := cylinderMeasure d) (l := atTop)
      (F := fun R => {z : CArg d | R ≤ z.2}.indicator fun z => ‖liftFlux A ν u i z‖ ^ 2)
      (f := fun _ => (0 : ℝ)) (fun z => ‖liftFlux A ν u i z‖ ^ 2)
      (Eventually.of_forall fun R => (hQi i).aestronglyMeasurable.indicator (hmeas R))
      (Eventually.of_forall fun R => ae_of_all _ fun z => by
        refine (norm_indicator_le_norm_self _ _).trans_eq (Real.norm_of_nonneg (sq_nonneg _)))
      (hQi i) (ae_of_all _ fun z => by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop z.2] with R hR
        exact (indicator_of_notMem (show z ∉ {z : CArg d | R ≤ z.2} from not_le.mpr hR) _).symm)
    simpa only [T, integral_indicator (hmeas _), integral_zero] using h
  -- the cutoff error
  have herr R (hR : 0 < R) : Integrable (fun z => deriv (liftCut R) z.2 ^ 2 * ‖u z‖ ^ 2)
      (cylinderMeasure d) ∧
      (∫ z, deriv (liftCut R) z.2 ^ 2 * ‖u z‖ ^ 2 ∂cylinderMeasure d) ≤ M := by
    have hi := cutoff_vertical_integrable hu hR
    refine ⟨hi, ?_⟩
    let g := (Icc R (2 * R)).indicator fun _ : ℝ => 4 * C ^ 2 / R
    have hg : Integrable g (volume.restrict (Ioi (0 : ℝ))) :=
      ((integrableOn_const (by simp : volume (Icc R (2 * R)) ≠ (⊤ : ℝ≥0∞))).integrable_indicator
        measurableSet_Icc).restrict
    have hprod : Integrable (fun z : CArg d => e z.1 * g z.2) (cylinderMeasure d) := hei.mul_prod hg
    have hslice : ∀ᵐ z ∂cylinderMeasure d, IntegrableOn (fun s => ‖f (z.1, s)‖ ^ 2) (Ioi 0) :=
      (Measure.quasiMeasurePreserving_fst (μ := torus d)
        (ν := volume.restrict (Ioi (0 : ℝ)))).ae hfi.prod_right_ae
    have hle : (∫ z, deriv (liftCut R) z.2 ^ 2 * ‖u z‖ ^ 2 ∂cylinderMeasure d) ≤
        ∫ z, e z.1 * g z.2 ∂cylinderMeasure d := by
      refine integral_mono_ae hi hprod ?_
      filter_upwards [depth_ae (d := d), hslice] with z hz hzi
      have he0 : 0 ≤ e z.1 := integral_nonneg fun _ => sq_nonneg _
      by_cases hzR : z.2 ∈ Icc R (2 * R)
      · have h1 := point_depth_bound hu z.1 (S := 0) (t := z.2) le_rfl hz.le hzi
        rw [h0, norm_zero, sub_zero] at h1
        have h2 : ‖u z‖ ^ 2 ≤ 4 * R * e z.1 := by
          have h3 : ‖u z‖ ^ 2 ≤ 2 * z.2 * e z.1 := by simpa [e, f] using h1
          exact h3.trans (mul_le_mul_of_nonneg_right (by linarith [hzR.2]) he0)
        have h4 := pow_le_pow_left₀ (norm_nonneg _) (hbχ R hR z.2).1 2
        rw [Real.norm_eq_abs, sq_abs] at h4
        have h5 := mul_le_mul h4 h2 (sq_nonneg _) (sq_nonneg _)
        refine h5.trans_eq ?_
        simp only [g, indicator_of_mem hzR]
        field_simp
      · simp [g, indicator_of_notMem hzR, (hbχ R hR z.2).2 hzR]
    refine hle.trans_eq ?_
    rw [cylinderMeasure, integral_prod_mul]
    have hgint : (∫ t in Ioi (0 : ℝ), g t) = 4 * C ^ 2 := by
      simp only [g]
      rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
        inter_eq_left.mpr (show Icc R (2 * R) ⊆ Ioi (0 : ℝ) from fun _ ht => hR.trans_le ht.1),
        setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul,
        show 2 * R - R = R by ring]
      field_simp
    rw [hgint, mul_comm]
  -- the local energy
  let S := fun z : CArg d => ∑ i, ‖liftDeriv ν i u z‖ ^ 2
  have hSi : Integrable S (cylinderMeasure d) := integrable_finsetSum _ fun i _ => hDi i
  have hS0 z : 0 ≤ S z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmain R₀ (lam : ℝ) (hlam : 0 < lam) :
      ell * (∫ z in {z : CArg d | z.2 ≤ R₀}, S z ∂cylinderMeasure d) ≤ lam⁻¹ * (d * M) := by
    have hbound : ∀ R, max 1 R₀ ≤ R →
        ell * (∫ z in {z : CArg d | z.2 ≤ R₀}, S z ∂cylinderMeasure d) ≤
          (∑ i, lam * T R i) + lam⁻¹ * (d * M) := by
      intro R hR
      have hR0 : 0 < R := zero_lt_one.trans_le ((le_max_left _ _).trans hR)
      obtain ⟨hI1, hI2, hid⟩ := cutoff_energy hA hu hp heq h0 hR0
      obtain ⟨hei', heM⟩ := herr R hR0
      have hm₀ : MeasurableSet {z : CArg d | z.2 ≤ R₀} :=
        measurableSet_le measurable_snd measurable_const
      have h1 : ell * (∫ z in {z : CArg d | z.2 ≤ R₀}, S z ∂cylinderMeasure d) ≤
          ∫ z, liftCut R z.2 ^ 2 * ∑ i, inner ℝ (liftFlux A ν u i z) (liftDeriv ν i u z)
            ∂cylinderMeasure d := by
        rw [← integral_indicator hm₀, ← integral_const_mul]
        refine integral_mono ((hSi.indicator hm₀).const_mul ell) hI1 fun z => ?_
        have hc := flux_coercive he ν u z
        have hpos : 0 ≤ ∑ i, inner ℝ (liftFlux A ν u i z) (liftDeriv ν i u z) :=
          (mul_nonneg he.1.le (hS0 z)).trans hc
        by_cases hz : z ∈ {z : CArg d | z.2 ≤ R₀}
        · have hχ1 : liftCut R z.2 = 1 :=
            liftCut_one hR0 (le_trans hz ((le_max_right _ _).trans hR))
          simp only [indicator_of_mem hz, hχ1, one_pow, one_mul]
          exact hc
        · simp only [indicator_of_notMem hz, mul_zero]
          exact mul_nonneg (sq_nonneg _) hpos
      have hind i : Integrable ({z : CArg d | R ≤ z.2}.indicator
          fun z => ‖liftFlux A ν u i z‖ ^ 2) (cylinderMeasure d) := (hQi i).indicator (hmeas R)
      have hRi i : Integrable (fun z => lam * {z : CArg d | R ≤ z.2}.indicator
            (fun z => ‖liftFlux A ν u i z‖ ^ 2) z +
          lam⁻¹ * (deriv (liftCut R) z.2 ^ 2 * ‖u z‖ ^ 2)) (cylinderMeasure d) :=
        ((hind i).const_mul lam).add (hei'.const_mul _)
      have h2 : (∫ z, 2 * liftCut R z.2 * deriv (liftCut R) z.2 *
            ∑ i, ν i * inner ℝ (liftFlux A ν u i z) (u z) ∂cylinderMeasure d) ≤
          ∑ i, ∫ z, (lam * {z : CArg d | R ≤ z.2}.indicator
              (fun z => ‖liftFlux A ν u i z‖ ^ 2) z +
            lam⁻¹ * (deriv (liftCut R) z.2 ^ 2 * ‖u z‖ ^ 2)) ∂cylinderMeasure d := by
        rw [← integral_finsetSum _ fun i _ => hRi i]
        refine integral_mono hI2 (integrable_finsetSum _ fun i _ => hRi i) fun z => ?_
        simp only [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hz : R ≤ z.2
        · rw [indicator_of_mem (show z ∈ {z : CArg d | R ≤ z.2} from hz)]
          have hχ0 : 0 ≤ liftCut R z.2 := Real.smoothTransition.nonneg _
          have hχ1 : liftCut R z.2 ≤ 1 := Real.smoothTransition.le_one _
          have hνi : |ν i| ≤ 1 := by
            have h := PiLp.norm_apply_le ν i
            rwa [hν, Real.norm_eq_abs] at h
          set a := ‖liftFlux A ν u i z‖
          set b := |deriv (liftCut R) z.2| * ‖u z‖
          have h3 : |ν i * inner ℝ (liftFlux A ν u i z) (u z)| ≤ a * ‖u z‖ := by
            rw [abs_mul]
            exact (mul_le_of_le_one_left (abs_nonneg _) hνi).trans (abs_real_inner_le_norm _ _)
          have h4 : 2 * liftCut R z.2 * deriv (liftCut R) z.2 *
              (ν i * inner ℝ (liftFlux A ν u i z) (u z)) ≤ 2 * (a * b) := by
            refine (le_abs_self _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * liftCut R z.2)]
            calc _ ≤ 2 * 1 * |deriv (liftCut R) z.2| * (a * ‖u z‖) := by gcongr
              _ = 2 * (a * b) := by ring
          have h5 : 2 * (a * b) ≤ lam * a ^ 2 + lam⁻¹ * b ^ 2 := by
            have h6 : 0 ≤ lam⁻¹ * (lam * a - b) ^ 2 := by positivity
            have h7 : lam⁻¹ * (lam * a - b) ^ 2 =
                lam * a ^ 2 + lam⁻¹ * b ^ 2 - 2 * (a * b) := by
              field_simp
              ring
            linarith
          have h8 : b ^ 2 = deriv (liftCut R) z.2 ^ 2 * ‖u z‖ ^ 2 := by
            simp only [b, mul_pow, sq_abs]
          rw [← h8]
          exact h4.trans h5
        · have hd : deriv (liftCut R) z.2 = 0 := (hbχ R hR0 z.2).2 fun h => hz h.1
          rw [indicator_of_notMem (show z ∉ {z : CArg d | R ≤ z.2} from hz)]
          simp [hd]
      refine h1.trans (hid.trans_le (h2.trans ?_))
      have h9 i : (∫ z, (lam * {z : CArg d | R ≤ z.2}.indicator
              (fun z => ‖liftFlux A ν u i z‖ ^ 2) z +
            lam⁻¹ * (deriv (liftCut R) z.2 ^ 2 * ‖u z‖ ^ 2)) ∂cylinderMeasure d) ≤
          lam * T R i + lam⁻¹ * M := by
        rw [integral_add ((hind i).const_mul lam) (hei'.const_mul _), integral_const_mul,
          integral_const_mul, integral_indicator (hmeas R)]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left heM (by positivity))
      refine (Finset.sum_le_sum fun i _ => h9 i).trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    have hlim : Tendsto (fun R => (∑ i, lam * T R i) + lam⁻¹ * (d * M)) atTop
        (𝓝 ((∑ _i : Fin d, lam * 0) + lam⁻¹ * (d * M))) :=
      (tendsto_finsetSum _ fun i _ => (hT i).const_mul lam).add_const _
    simp only [mul_zero, Finset.sum_const_zero, zero_add] at hlim
    exact ge_of_tendsto hlim ((eventually_ge_atTop (max 1 R₀)).mono hbound)
  have hzero R₀ : ∀ᵐ z ∂cylinderMeasure d, z.2 ≤ R₀ → S z = 0 := by
    have hlim : Tendsto (fun lam : ℝ => lam⁻¹ * (d * M)) atTop (𝓝 0) := by
      simpa only [zero_mul] using tendsto_inv_atTop_zero.mul_const ((d : ℝ) * M)
    have h1 : ell * (∫ z in {z : CArg d | z.2 ≤ R₀}, S z ∂cylinderMeasure d) ≤ 0 :=
      ge_of_tendsto hlim ((eventually_gt_atTop 0).mono fun lam hlam => hmain R₀ lam hlam)
    have h2 : (∫ z in {z : CArg d | z.2 ≤ R₀}, S z ∂cylinderMeasure d) = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h1 he.1) (integral_nonneg hS0)
    exact (ae_restrict_iff' (measurableSet_le measurable_snd measurable_const)).mp
      ((integral_eq_zero_iff_of_nonneg hS0 hSi.restrict).mp h2)
  have hgrad (i : Fin d) : ∀ θ t, 0 ≤ t → liftDeriv ν i u (θ, t) = 0 := by
    refine periodic_cylinder_zero_of_ae
      (fun z hz => (smoothAt (smoothDirection hu _) (z := z) hz).continuousAt.continuousWithinAt)
      (periodicDirection hu hp _) ?_
    filter_upwards [ae_all_iff.mpr fun n : ℕ => hzero n] with z hz
    obtain ⟨n, hn⟩ := exists_nat_ge z.2
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp (hz n hn) i
      (Finset.mem_univ _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
  intro θ t ht
  have hf0 : ∀ s ∈ Ioi (0 : ℝ), ‖f (θ, s)‖ ^ 2 = 0 := by
    intro s hs
    have h1 : f (θ, s) = 0 := by
      simp only [f, vertical_fderiv ν hν]
      rw [Finset.sum_eq_zero fun i _ => by rw [hgrad i θ s (le_of_lt hs), smul_zero], neg_zero]
    rw [h1, norm_zero, zero_pow two_ne_zero]
  have h := point_depth_bound hu θ (S := 0) (t := t) le_rfl ht
    ((integrableOn_zero).congr_fun (fun s hs => (hf0 s hs).symm) measurableSet_Ioi)
  change ‖u (θ, t)‖ ^ 2 ≤ 2 * ‖u (θ, 0)‖ ^ 2 +
    2 * (t - 0) * ∫ s in Ioi (0 : ℝ), ‖f (θ, s)‖ ^ 2 at h
  rw [setIntegral_congr_fun measurableSet_Ioi hf0, h0, integral_zero, norm_zero] at h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by simpa using h) (sq_nonneg _)))

public theorem Expansion.HalfUnique.proof : Expansion.HalfUnique.Stmt := by
  intro d m ell A _ hell hA ν hν h G W W' hG hW hW'
  obtain ⟨hv, hvp, hvd, hve, hvt⟩ := HalfSpace.lift_of_halfSolution hW
  obtain ⟨hv', hvp', hvd', hve', hvt'⟩ := HalfSpace.lift_of_halfSolution hW'
  set v := W ∘ HalfSpace.shear ν
  set v' := W' ∘ HalfSpace.shear ν
  have hu : SmoothNear (cylinder d) (v - v') := smooth_sub hv hv'
  have hp : ∀ t ≥ 0, Periodic fun θ => (v - v') (θ, t) := fun t ht θ k =>
    congrArg₂ (· - ·) (hvp t ht θ k) (hvp' t ht θ k)
  have hL {V : LiftFunction d m} (hV : HalfSolution A ν h G V) (i : Fin d) :
      MemLp (liftDeriv ν i (V ∘ HalfSpace.shear ν)) 2 (cylinderMeasure d) := by
    rw [HalfSpace.liftDeriv_comp_shear_phaseD]
    exact HalfSpace.memLp_comp_shear ν (hV.energy i) fun t ht =>
      periodicDirection hV.smooth hV.periodic (basis i, -ν i) t ht.le
  have hD i : MemLp (liftDeriv ν i (v - v')) 2 (cylinderMeasure d) := by
    refine (memLp_congr_ae ((depth_ae (d := d)).mono fun z hz => ?_)).mpr ((hL hW i).sub (hL hW' i))
    exact liftDeriv_sub hv hv' ν i hz.le
  have hGs i : SmoothNear (cylinder d) (G i ∘ HalfSpace.shear ν) :=
    HalfSpace.smoothNear_comp_shear ν (hG i)
  have hflux i (z : CArg d) (hz : 0 ≤ z.2) : liftFlux A ν (v - v') i z =
      (liftFlux A ν v i + G i ∘ HalfSpace.shear ν : LiftFunction d m) z -
        (liftFlux A ν v' i + G i ∘ HalfSpace.shear ν : LiftFunction d m) z := by
    have h1 : liftFlux A ν (v - v') i z = liftFlux A ν v i z - liftFlux A ν v' i z := by
      refine PiLp.ext fun α => ?_
      simp only [liftFlux, vec, liftDeriv_sub hv hv' ν _ hz, Pi.sub_apply, PiLp.sub_apply,
        mul_sub, Finset.sum_sub_distrib]
    rw [h1, Pi.add_apply, Pi.add_apply]
    abel
  have heq : ∀ θ t, 0 < t → (∑ i, liftDeriv ν i (liftFlux A ν (v - v') i) (θ, t)) = 0 := by
    intro θ t ht
    have hs {x : LiftFunction d m} (hx : SmoothNear (cylinder d) x) (i : Fin d) :
        SmoothNear (cylinder d) (liftFlux A ν x i + G i ∘ HalfSpace.shear ν : LiftFunction d m) := by
      have h1 : SmoothNear (cylinder d) (liftFlux A ν x i) :=
        smooth_applied hA (fun j => smoothDirection hx _) ν i
      have h2 := smooth_sub h1 (smooth_sub (u := fun _ => 0)
        ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩ (hGs i))
      have h3 : liftFlux A ν x i - ((fun _ => 0) - G i ∘ HalfSpace.shear ν) =
          (liftFlux A ν x i + G i ∘ HalfSpace.shear ν : LiftFunction d m) := by
        funext z
        simp
      rwa [h3] at h2
    have hd i : liftDeriv ν i (liftFlux A ν (v - v') i) (θ, t) =
        liftDeriv ν i (liftFlux A ν v i + G i ∘ HalfSpace.shear ν : LiftFunction d m) (θ, t) -
          liftDeriv ν i (liftFlux A ν v' i + G i ∘ HalfSpace.shear ν : LiftFunction d m) (θ, t) := by
      have he : liftFlux A ν (v - v') i =ᶠ[𝓝 (θ, t)]
          (liftFlux A ν v i + G i ∘ HalfSpace.shear ν : LiftFunction d m) -
            (liftFlux A ν v' i + G i ∘ HalfSpace.shear ν : LiftFunction d m) := by
        filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds ht] with z hz
        exact hflux i z hz.le
      unfold liftDeriv
      rw [he.fderiv_eq,
        fderiv_sub ((smoothAt (hs hv i) (z := (θ, t)) ht.le).differentiableAt (by simp))
          ((smoothAt (hs hv' i) (z := (θ, t)) ht.le).differentiableAt (by simp))]
      rfl
    simp only [hd, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr ((hve θ t ht).trans (hve' θ t ht).symm)
  have h0 : ∀ θ, (v - v') (θ, 0) = 0 := fun θ => sub_eq_zero.mpr ((hvt θ).trans (hvt' θ).symm)
  have hz := lift_zero hell hA hν hu hp hD heq h0
  rintro ⟨y, t⟩ ht
  have h1 := sub_eq_zero.mp (hz ((HalfSpace.shear (-ν) (y, t)).1) t ht)
  have h2 : HalfSpace.shear ν ((HalfSpace.shear (-ν) (y, t)).1, t) = (y, t) :=
    HalfSpace.shear_shear_neg ν (y, t)
  change W (HalfSpace.shear ν _) = W' (HalfSpace.shear ν _) at h1
  rwa [h2] at h1

end BoundaryLayers
