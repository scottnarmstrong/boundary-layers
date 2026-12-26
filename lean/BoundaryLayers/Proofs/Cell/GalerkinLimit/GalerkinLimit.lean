/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Cell.Galerkin
public import BoundaryLayers.Statements.Cell.Fourier
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.PeriodicParts.Main
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The Galerkin limit recovers the periodic variational and differential forms
of the cell problem in SLN L839–865. -/

open Filter Set MeasureTheory
open scoped Topology ContDiff ComplexConjugate

noncomputable section
namespace BoundaryLayers

variable {d m : ℕ}

private theorem integrable_on_cell {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point d → E} (hf : Continuous f) : Integrable f (torus d) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  let K : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ => Icc 0 1)
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  refine (hf.continuousOn.integrableOn_compact (μ := volume)
    (hK.image e.symm.continuous)).mono_set ?_
  intro x hx
  exact ⟨e x, fun i _ => ⟨(hx i).1, (hx i).2.le⟩, e.symm_apply_apply x⟩

private theorem integral_neg_sub_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g h : Point d → E} (hf : Integrable f (torus d)) (hg : Integrable g (torus d))
    (hh : Integrable h (torus d)) :
    (∫ x, -f x - g x - h x ∂torus d) =
      -(∫ x, f x ∂torus d) - (∫ x, g x ∂torus d) - (∫ x, h x ∂torus d) := by
  have houter := integral_sub (hf.neg.sub hg) hh
  have hinner := integral_sub hf.neg hg
  simp only [Pi.sub_apply, Pi.neg_apply] at houter hinner
  rw [houter, hinner, integral_neg]

private theorem derivative_smooth (hdata : TorusSmoothData.Stmt.{0})
    {u : Field d m} (hu : TorusSmooth u) (i : Fin d) : TorusSmooth (derivCoord i u) :=
  ((hdata d u hu).1 [i]).1

private theorem flux_smooth (hdata : TorusSmoothData.Stmt.{0})
    {A : Coeff d m} (hA : SmoothCoefficients A) {u : Field d m} (hu : TorusSmooth u)
    (i : Fin d) : TorusSmooth (flux A u i) := by
  have hd j := derivative_smooth hdata hu j
  refine ⟨(contDiff_piLp 2).mpr (fun α => ?_), fun x z => ?_⟩
  · change ContDiff ℝ ∞ (fun x => ∑ j, ∑ β, A x i j α β * derivCoord j u x β)
    exact ContDiff.sum fun j _ => ContDiff.sum fun β _ =>
      (hA.2 i j α β).mul ((EuclideanSpace.proj β : Value m →L[ℝ] ℝ).contDiff.comp (hd j).1)
  · simp only [flux, hA.1 x z, fun j => (hd j).2 x z]

private theorem integral_weighted_limit {u : ℕ → Field d m} {v : Field d m}
    (hu : ∀ j, Continuous (u j)) (hv : Continuous v) (h : TendstoUniformly u v atTop)
    (β : Fin m) {W : Point d → ℝ} (hW : Continuous W) :
    Tendsto (fun j => ∫ x, W x * u j x β ∂torus d) atTop
      (𝓝 (∫ x, W x * v x β ∂torus d)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖W x‖ * (‖v x‖ + 1)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun j =>
      (hW.mul ((EuclideanSpace.proj β).continuous.comp (hu j))).aestronglyMeasurable
  · filter_upwards [Metric.tendstoUniformly_iff.mp h 1 zero_lt_one] with j hj
    exact Eventually.of_forall fun x => by
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le _ _).trans ?_) (norm_nonneg _)
      have hx := hj x
      rw [dist_eq_norm, norm_sub_rev] at hx
      calc
        ‖u j x‖ ≤ ‖u j x - v x‖ + ‖v x‖ := norm_le_norm_sub_add _ _
        _ ≤ _ := by linarith
  · exact integrable_on_cell (hW.norm.mul (hv.norm.add continuous_const))
  · exact Eventually.of_forall fun x =>
      tendsto_const_nhds.mul ((EuclideanSpace.proj β).continuous.continuousAt.tendsto.comp
        (h.tendsto_at x))

private theorem integral_flux_limit (hdata : TorusSmoothData.Stmt.{0})
    {A : Coeff d m} (hA : SmoothCoefficients A) {u : ℕ → Field d m} {v ψ : Field d m}
    (hu : ∀ j, TorusSmooth (u j)) (hv : TorusSmooth v) (hψ : TorusSmooth ψ)
    (h : ∀ i, TendstoUniformly (fun j => derivCoord i (u j)) (derivCoord i v) atTop) :
    Tendsto (fun j => ∫ x, ∑ i, inner ℝ (derivCoord i ψ x) (flux A (u j) i x) ∂torus d) atTop
      (𝓝 (∫ x, ∑ i, inner ℝ (derivCoord i ψ x) (flux A v i x) ∂torus d)) := by
  classical
  let P := Fin d × Fin m × Fin d × Fin m
  let W (p : P) (x : Point d) := derivCoord p.1 ψ x p.2.1 * A x p.1 p.2.2.1 p.2.1 p.2.2.2
  have hW (p : P) : Continuous (W p) :=
    ((EuclideanSpace.proj p.2.1).continuous.comp (derivative_smooth hdata hψ p.1).1.continuous).mul
      (hA.2 _ _ _ _).continuous
  have hrewrite (w : Field d m) (hw : TorusSmooth w) :
      (∫ x, ∑ i, inner ℝ (derivCoord i ψ x) (flux A w i x) ∂torus d) =
        ∑ p : P, ∫ x, W p x * derivCoord p.2.2.1 w x p.2.2.2 ∂torus d := by
    have he (x : Point d) :
        (∑ i, inner ℝ (derivCoord i ψ x) (flux A w i x)) =
          ∑ p : P, W p x * derivCoord p.2.2.1 w x p.2.2.2 := by
      simp [P, W, Fintype.sum_prod_type, PiLp.inner_apply, flux, vec,
        Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
    simp_rw [he]
    exact integral_finsetSum _ fun p _ => integrable_on_cell ((hW p).mul
      ((EuclideanSpace.proj p.2.2.2).continuous.comp
        (derivative_smooth hdata hw p.2.2.1).1.continuous))
  simp_rw [hrewrite _ (hu _), hrewrite _ hv]
  exact tendsto_finsetSum _ fun p _ => integral_weighted_limit
    (fun j => (derivative_smooth hdata (hu j) p.2.2.1).1.continuous)
    (derivative_smooth hdata hv p.2.2.1).1.continuous
    (h p.2.2.1) p.2.2.2 (hW p)

private theorem div_smooth (hdata : TorusSmoothData.Stmt.{0}) {Q : Fin d → Field d m}
    (hQ : ∀ i, TorusSmooth (Q i)) : TorusSmooth (cellDiv Q) := by
  refine ⟨ContDiff.sum (fun i _ => (derivative_smooth hdata (hQ i) i).1), fun x z => ?_⟩
  exact Finset.sum_congr rfl fun i _ => (derivative_smooth hdata (hQ i) i).2 x z

private theorem div_mean_zero (havg : TorusAverageDeriv.Stmt.{0}) {Q : Fin d → Field d m}
    (hQ : ∀ i, TorusSmooth (Q i)) : average (cellDiv Q) = 0 := by
  unfold average cellDiv
  rw [integral_finsetSum _ (fun i _ => (havg d (Q i) (hQ i) i).1)]
  exact Finset.sum_eq_zero fun i _ => (havg d (Q i) (hQ i) i).2

private theorem div_pairing (hibp : TorusInnerIBP.Stmt) {Q : Fin d → Field d m}
    (hQ : ∀ i, TorusSmooth (Q i)) {ψ : Field d m} (hψ : TorusSmooth ψ) :
    (∫ x, inner ℝ (ψ x) (cellDiv Q x) ∂torus d) =
      -(∫ x, ∑ i, inner ℝ (derivCoord i ψ x) (Q i x) ∂torus d) := by
  have hi i := hibp d m (Q i) ψ (hQ i) hψ i
  have hj (i : Fin d) :
      Integrable (fun x => inner ℝ (derivCoord i ψ x) (Q i x)) (torus d) := by
    convert (hi i).2.1 using 1
    funext x
    exact real_inner_comm _ _
  calc
    _ = ∑ i, ∫ x, inner ℝ (derivCoord i (Q i) x) (ψ x) ∂torus d := by
      rw [← integral_finsetSum _ (fun i _ => (hi i).1)]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        simp only [cellDiv, inner_sum]
        exact Finset.sum_congr rfl fun i _ => real_inner_comm _ _
    _ = -(∑ i, ∫ x, inner ℝ (derivCoord i ψ x) (Q i x) ∂torus d) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => (hi i).2.2.trans ?_
      congr 1
      exact integral_congr_ae (Eventually.of_forall fun _ => real_inner_comm _ _)
    _ = _ := by rw [integral_finsetSum _ (fun i _ => hj i)]

private theorem mode_test_zero (hchar : TorusCharacterCalc.Stmt) (hinv : TorusFourierInversion.Stmt)
    {R : Field d m} (hR : CellUnknown R)
    (htest : ∀ ψ : Field d m, (∃ N, ψ ∈ cellModes d m N) →
      (∫ x, inner ℝ (ψ x) (R x) ∂torus d) = 0) :
    ∀ x, R x = 0 := by
  intro x
  apply PiLp.ext
  intro β
  let L : Value m →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj β)
  let f (y : Point d) := L (R y)
  have hf : TorusSmooth f :=
    ⟨L.contDiff.comp hR.1.1, fun y z => congrArg L (hR.1.2 y z)⟩
  have hc (z : Fin d → ℤ) : cellCoeff f z = 0 := by
    by_cases hz : z = 0
    · subst z
      simp only [cellCoeff, neg_zero, cellCharacter, UnitAddTorus.mFourier_zero,
        ContinuousMap.one_apply, one_mul, average]
      change (∫ y, L (R y) ∂torus d) = 0
      rw [L.integral_comp_comm hR.2.1]
      change L (average R) = 0
      rw [hR.2.2, map_zero]
    · obtain ⟨N, hN⟩ := exists_nat_ge ‖lattice z‖
      let ψr (y : Point d) : Value m := (cellCharacter z y).re • basis β
      let ψi (y : Point d) : Value m := (cellCharacter z y).im • basis β
      have hr := htest ψr ⟨N, Submodule.subset_span ⟨z, β, hz, hN, Or.inl rfl⟩⟩
      have hi := htest ψi ⟨N, Submodule.subset_span ⟨z, β, hz, hN, Or.inr rfl⟩⟩
      have hr' : (∫ y, (cellCharacter z y).re * R y β ∂torus d) = 0 := by
        simpa [ψr, real_inner_smul_left, basis, EuclideanSpace.inner_single_left] using hr
      have hi' : (∫ y, (cellCharacter z y).im * R y β ∂torus d) = 0 := by
        simpa [ψi, real_inner_smul_left, basis, EuclideanSpace.inner_single_left] using hi
      let g (y : Point d) := cellCharacter (-z) y * f y
      have hg : Integrable g (torus d) :=
        integrable_on_cell ((hchar d (-z)).1.1.continuous.mul hf.1.continuous)
      change (∫ y, g y ∂torus d) = 0
      apply Complex.ext
      · change Complex.reCLM (∫ y, g y ∂torus d) = 0
        rw [← Complex.reCLM.integral_comp_comm hg]
        simpa [g, f, L, cellCharacter, UnitAddTorus.mFourier_neg, Complex.mul_re] using hr'
      · change Complex.imCLM (∫ y, g y ∂torus d) = 0
        rw [← Complex.imCLM.integral_comp_comm hg]
        have hgi (y : Point d) : Complex.imCLM (g y) = -((cellCharacter z y).im * R y β) := by
          simp [g, f, L, cellCharacter, UnitAddTorus.mFourier_neg, Complex.mul_im]
        simp_rw [hgi]
        rw [integral_neg, hi', neg_zero]
  have hz : f x = 0 := by
    simpa only [hc, zero_mul, tsum_zero] using (hinv d f hf x).tsum_eq.symm
  change R x β = 0
  simpa [f, L] using congrArg Complex.re hz

/-- The limit equation holds pointwise on the whole periodic lift. -/
public theorem TorusGalerkinLimit.of_inputs
    (hspace : TorusGalerkinSpace.Stmt) (hinv : TorusFourierInversion.Stmt) :
    TorusGalerkinLimit.Stmt := by
  classical
  intro d m A F g hA hF hg u s v hu hs hv hconv
  have hdata := TorusSmoothData.proof.{0}
  have hun j : TorusSmooth (u j) := ((hspace d m j).2.1 _ (hu j).1).1.1
  let R (x : Point d) := -(cellDiv (flux A v) x) - cellDiv F x - g x
  have hQ i := flux_smooth hdata hA hv.1 i
  have hdQ := div_smooth hdata hQ
  have hdF := div_smooth hdata hF
  have hR : TorusSmooth R := by
    refine ⟨(hdQ.1.neg.sub hdF.1).sub hg.1.1, fun x z => ?_⟩
    simp only [R, hdQ.2 x z, hdF.2 x z, hg.1.2 x z]
  have hR0 : CellUnknown R := by
    refine ⟨hR, integrable_on_cell hR.1.continuous, ?_⟩
    unfold average R
    have hq := integrable_on_cell hdQ.1.continuous
    have hf := integrable_on_cell hdF.1.continuous
    rw [integral_neg_sub_sub hq hf hg.2.1]
    change -average (cellDiv (flux A v)) - average (cellDiv F) - average g = 0
    rw [div_mean_zero TorusAverageDeriv.proof hQ, div_mean_zero TorusAverageDeriv.proof hF, hg.2.2]
    simp
  have htest (ψ : Field d m) (hψN : ∃ N, ψ ∈ cellModes d m N) :
      (∫ x, inner ℝ (ψ x) (R x) ∂torus d) = 0 := by
    obtain ⟨N, hN⟩ := hψN
    have hψ : TorusSmooth ψ := ((hspace d m N).2.1 _ hN).1.1
    let rhs := ∫ x, (inner ℝ (ψ x) (g x) - ∑ i, inner ℝ (derivCoord i ψ x) (F i x)) ∂torus d
    have hvariational :
        (∫ x, ∑ i, inner ℝ (derivCoord i ψ x) (flux A v i x) ∂torus d) = rhs := by
      have hlim := integral_flux_limit hdata hA (fun j => hun (s j)) hv.1 hψ
        (fun i => hconv [i])
      have hevent : ∀ᶠ j in atTop,
          (∫ x, ∑ i, inner ℝ (derivCoord i ψ x) (flux A (u (s j)) i x) ∂torus d) = rhs := by
        filter_upwards [hs.tendsto_atTop.eventually (eventually_ge_atTop N)] with j hj
        exact (hu (s j)).2 ψ ((hspace d m N).2.2 (s j) hj hN)
      exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hevent.mono fun _ hj => hj.symm))
    have h1 := integrable_on_cell (hψ.1.continuous.inner (𝕜 := ℝ) hdQ.1.continuous)
    have h2 := integrable_on_cell (hψ.1.continuous.inner (𝕜 := ℝ) hdF.1.continuous)
    have h3 := integrable_on_cell (hψ.1.continuous.inner (𝕜 := ℝ) hg.1.1.continuous)
    have h4 : Integrable (fun x => ∑ i, inner ℝ (derivCoord i ψ x) (F i x)) (torus d) :=
      integrable_finsetSum _ fun i _ => integrable_on_cell
        ((derivative_smooth hdata hψ i).1.continuous.inner (𝕜 := ℝ) (hF i).1.continuous)
    dsimp only [rhs] at hvariational
    rw [integral_sub h3 h4] at hvariational
    simp_rw [R, inner_sub_right, inner_neg_right]
    rw [integral_neg_sub_sub h1 h2 h3,
      div_pairing TorusInnerIBP.proof hQ hψ, div_pairing TorusInnerIBP.proof hF hψ]
    linarith
  intro x
  have hx := mode_test_zero TorusCharacterCalc.proof hinv hR0 htest x
  change ellipticOp A v x - cellDiv F x - g x = 0 at hx
  exact (sub_eq_iff_eq_add.mp (sub_eq_zero.mp hx)).trans (add_comm _ _)

end BoundaryLayers
