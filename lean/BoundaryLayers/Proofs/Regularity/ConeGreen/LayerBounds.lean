/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreen.LayerForm
public import BoundaryLayers.Defs.Main.Cones
public import BoundaryLayers.Defs.Phase.Spectrum
import all BoundaryLayers.Proofs.Regularity.RationalLimit.NeumannNormalize
import all BoundaryLayers.Proofs.Regularity.RationalLayer.Decay
import BoundaryLayers.Proofs.Regularity.RationalLayer.Smooth

/-! Boundedness of the fixed-phase depth derivative at a rational direction. -/

open Filter MeasureTheory Set ContinuousLinearMap
open scoped Topology ContDiff

namespace BoundaryLayers.ConeGreen

variable {d m : ℕ}

/-- A rational layer with a smooth phase limit has a uniformly bounded fixed-phase
depth derivative. -/
public theorem exact_fixedDepth_bounded {A : Coeff d m} {ell : ℝ}
    (hA : SmoothCoefficients A) (he : Elliptic ell A) {k : PhaseMode d} (hk : k ≠ 0)
    {v : LiftFunction d m} (hv : LiftClass (direction k) v)
    (hEq : LiftEquation A (direction k) v) {φ : Field d m}
    (hφ : TorusSmooth φ) (hlim : ∀ θ, Tendsto (fun t => v (θ, t)) atTop (𝓝 (φ θ))) :
    ∃ B ≥ 0, ∀ θ t, 0 ≤ t → ‖fderiv ℝ v (θ, t) (direction k, 1)‖ ≤ B := by
  let n := direction k
  have hν := RationalLimit.direction_norm hk
  obtain ⟨B, c, hB, hc, hdec⟩ := RationalLimit.vertical_bound hA he hk hv hEq
  let G := fun z => fderiv ℝ v z (0, 1)
  have hG : SmoothNear (cylinder d) G := RationalLayer.direction_smooth hv.1 _
  have hφn := RationalLayer.dirDeriv_smooth hφ n
  obtain ⟨M, hM⟩ := RationalLayer.periodic_bounded hφn.1.continuous hφn.2
  refine ⟨max M 0 + B / c + B, by positivity, fun θ t ht => ?_⟩
  let a := fun x => v (x, t)
  have hdiff : (fun x => φ x - a x) = fun x => ∫ s in Ioi t, G (x, s) :=
    funext (RationalLimit.tail_difference hv.1 hlim hc (fun x s hs => (hdec x s hs).1) t ht)
  have hd := (RationalLimit.tail_parameter_derivative hG hc ht hdec θ).2.2
  rw [← hdiff, fderiv_fun_sub ((hφ.1.differentiable (by simp)) θ)
    ((RationalLayer.slice_smooth hv.1 hv.2.1 ht).1.differentiable (by simp) θ)] at hd
  have hphase : ‖fderiv ℝ a θ n‖ ≤ max M 0 + B / c := by
    have hD : ‖(fderiv ℝ φ θ - fderiv ℝ a θ) n‖ ≤ B / c := by
      have h := (fderiv ℝ φ θ - fderiv ℝ a θ).le_opNorm n
      have hexp := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc.le ht))
      rw [hν, mul_one] at h
      exact h.trans (hd.trans ((mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (mul_one _)))
    change ‖fderiv ℝ φ θ n - fderiv ℝ a θ n‖ ≤ B / c at hD
    calc
      _ = ‖fderiv ℝ φ θ n - (fderiv ℝ φ θ n - fderiv ℝ a θ n)‖ := by rw [sub_sub_cancel]
      _ ≤ max M 0 + B / c := (norm_sub_le _ _).trans (add_le_add ((hM θ).trans (le_max_left _ _)) hD)
  have hvert : ‖G (θ, t)‖ ≤ B := by
    have hexp := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc.le ht))
    exact ((hdec θ t ht).1.trans (mul_le_mul_of_nonneg_left hexp hB)).trans_eq (mul_one _)
  have hsum : (n, (1 : ℝ)) = (n, 0) + (0, 1) := by simp
  rw [hsum, map_add, ← RationalLayer.slice_fderiv hv.1 θ n ht]
  exact (norm_add_le _ _).trans (add_le_add hphase hvert)

/-- The flux in each physical direction has a uniform exponential bound at the pole. -/
public theorem exact_flux_decay {A : Coeff d m} {ell : ℝ}
    (hA : SmoothCoefficients A) (he : Elliptic ell A) {k : PhaseMode d} (hk : k ≠ 0)
    {v : LiftFunction d m} (hv : LiftClass (direction k) v)
    (hEq : LiftEquation A (direction k) v) :
    ∃ B c : ℝ, 0 ≤ B ∧ 0 < c ∧
      ∀ i θ t, 0 ≤ t → ‖liftFlux A (direction k) v i (θ, t)‖ ≤ B * Real.exp (-(c * t)) := by
  let n := direction k
  obtain ⟨G, c, hc, hG⟩ := RationalLayer.jet_decay hA he hk (RationalLimit.direction_norm hk) hv hEq 0
  have hcoeff (i l : Fin d) (α β : Fin m) :
      ∃ C, ∀ y, |A y i l α β| ≤ C := by
    have hs : Continuous (fun y => A y i l α β) := (hA.2 i l α β).continuous
    have hp : Periodic (fun y => A y i l α β) := fun y z => by
      change A (y + lattice z) i l α β = A y i l α β
      rw [hA.1]
    obtain ⟨C, hC⟩ := RationalLayer.periodic_bounded hs hp
    exact ⟨C, fun y => by simpa only [Real.norm_eq_abs] using hC y⟩
  choose C hC using hcoeff
  let M := ∑ i : Fin d, ∑ j : Fin d, ∑ α : Fin m, ∑ β : Fin m, max (C i j α β) 0
  have hM' (i j : Fin d) (α β : Fin m) : max (C i j α β) 0 ≤ M := by
    calc
      _ ≤ ∑ β' : Fin m, max (C i j α β') 0 := Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ β)
      _ ≤ ∑ α' : Fin m, ∑ β' : Fin m, max (C i j α' β') 0 :=
        Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _) (Finset.mem_univ α)
      _ ≤ ∑ j' : Fin d, ∑ α' : Fin m, ∑ β' : Fin m, max (C i j' α' β') 0 :=
        Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => le_max_right _ _) (Finset.mem_univ j)
      _ ≤ M := Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => le_max_right _ _) (Finset.mem_univ i)
  let N := max G 0
  refine ⟨(m : ℝ) * d * m * M * N, c, by dsimp [M, N]; positivity, hc, fun i θ t ht => ?_⟩
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  let q := liftFlux A n v i (θ, t)
  have hq : ‖q‖ ≤ ∑ α : Fin m, ‖q α‖ := by
    conv_lhs => rw [← b.sum_repr q]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    simp only [norm_smul, EuclideanSpace.basisFun_repr, b, OrthonormalBasis.norm_eq_one, mul_one]
    exact le_rfl
  have hcomp (α : Fin m) : ‖q α‖ ≤ (d : ℝ) * m * (M * N * Real.exp (-(c * t))) := by
    change ‖∑ j, ∑ β, A (θ - t • n) i j α β * liftDeriv n j v (θ, t) β‖ ≤ _
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => norm_sum_le _ _).trans ?_)
    calc
      _ ≤ ∑ _j : Fin d, ∑ _β : Fin m, M * N * Real.exp (-(c * t)) := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun β _ => ?_
        have hGj : ‖liftDeriv n j v (θ, t)‖ ≤ N * Real.exp (-(c * t)) :=
          (by simpa only [norm_iteratedFDeriv_zero] using hG j θ t ht :
            ‖liftDeriv n j v (θ, t)‖ ≤ G * Real.exp (-(c * t))).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
        rw [norm_mul, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul ((hC i j α β _).trans ((le_max_left _ _).trans (hM' i j α β)))
          ((PiLp.norm_apply_le _ _).trans hGj) (norm_nonneg _) (by dsimp [M]; positivity)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  exact (hq.trans (Finset.sum_le_sum fun i _ => hcomp i)).trans_eq (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring)

private theorem near_inner {u w : LiftFunction d m}
    (hu : SmoothNear (cylinder d) u) (hw : SmoothNear (cylinder d) w) :
    SmoothNear (cylinder d) (fun z => inner ℝ (u z) (w z)) := by
  obtain ⟨U, hU, hUc, hu⟩ := hu
  obtain ⟨W, hW, hWc, hw⟩ := hw
  exact ⟨U ∩ W, hU.inter hW, subset_inter hUc hWc, ContDiffOn.inner ℝ (hu.mono inter_subset_left)
    (hw.mono inter_subset_right)⟩

/-- For rational layers with smooth phase limits the Green integral exists and gives an
ambient continuous linear form. -/
public theorem exact_layerGreen_clm {A : Coeff d m} {ell : ℝ}
    (hA : SmoothCoefficients A) (he : Elliptic ell A)
    (hA' : SmoothCoefficients (adjoint A)) (he' : Elliptic ell (adjoint A))
    {k : PhaseMode d} (hk : k ≠ 0) {v v' : LiftFunction d m} {φ φ' : Field d m}
    (hv : LiftClass (direction k) v) (hEq : LiftEquation A (direction k) v)
    (hv' : LiftClass (direction k) v') (hEq' : LiftEquation (adjoint A) (direction k) v')
    (hφ : TorusSmooth φ) (hlim : ∀ θ, Tendsto (fun t => v (θ, t)) atTop (𝓝 (φ θ)))
    (hφ' : TorusSmooth φ') (hlim' : ∀ θ, Tendsto (fun t => v' (θ, t)) atTop (𝓝 (φ' θ))) :
    ∃ L : Point d →L[ℝ] ℝ, ∀ w, L w = layerGreen A (direction k) w v v' := by
  let n := direction k
  obtain ⟨B, hB, hDb⟩ := exact_fixedDepth_bounded hA he hk hv hEq hφ hlim
  obtain ⟨B', hB', hDb'⟩ := exact_fixedDepth_bounded hA' he' hk hv' hEq' hφ' hlim'
  obtain ⟨K, c, hK, hc, hQb⟩ := exact_flux_decay hA he hk hv hEq
  obtain ⟨K', c', hK', hc', hQb'⟩ := exact_flux_decay hA' he' hk hv' hEq'
  let D := fun z => fderiv ℝ v z (n, 1)
  let D' := fun z => fderiv ℝ v' z (n, 1)
  let g (i : Fin d) (z : Point d × ℝ) := greenComponent A n v v' i z.1 z.2
  have hD := RationalLayer.direction_smooth hv.1 (n, 1)
  have hD' := RationalLayer.direction_smooth hv'.1 (n, 1)
  have hg (i : Fin d) : SmoothNear (cylinder d) (g i) := by
    have h₁ := near_inner hD' (TailAux.fluxNear hA hv i)
    have h₂ := near_inner (TailAux.fluxNear hA' hv' i) hD
    obtain ⟨U, hU, hUc, hu⟩ := h₁
    obtain ⟨W, hW, hWc, hw⟩ := h₂
    exact ⟨U ∩ W, hU.inter hW, subset_inter hUc hWc, (hu.mono inter_subset_left).add
      (hw.mono inter_subset_right)⟩
  have hgPer (i : Fin d) (t : ℝ) (ht : 0 < t) : Periodic (fun θ => g i (θ, t)) := by
    have hd := RationalLayer.direction_periodic hv.2.1 (n, 1) t ht
    have hd' := RationalLayer.direction_periodic hv'.2.1 (n, 1) t ht
    have hq := TailAux.fluxPeriodic hA hv i t ht.le
    have hq' := TailAux.fluxPeriodic hA' hv' i t ht.le
    intro θ j
    exact congrArg₂ (· + ·) (congrArg₂ (inner ℝ) (hd' θ j) (hq θ j))
      (congrArg₂ (inner ℝ) (hq' θ j) (hd θ j))
  refine exists_layerGreen_clm A n v v' (fun t ht i => ?_) (fun i => ?_)
  · apply RationalLayer.torus_integrable _ (hgPer i t ht)
    exact continuous_iff_continuousAt.2 fun θ =>
      (RationalLayer.smoothAt (hg i) (z := (θ, t)) ht.le).continuousAt.comp
        (f := fun x => (x, t)) (by fun_prop)
  · let bound := fun t : ℝ => B' * K * Real.exp (-(c * t)) + B * K' * Real.exp (-(c' * t))
    have hi : IntegrableOn bound (Ioi 0) := by
      have h₁ : Integrable (fun t : ℝ => B' * K * Real.exp (-(c * t))) (volume.restrict (Ioi 0)) := by
        simpa only [neg_mul] using (exp_neg_integrableOn_Ioi 0 hc).const_mul (B' * K)
      have h₂ : Integrable (fun t : ℝ => B * K' * Real.exp (-(c' * t))) (volume.restrict (Ioi 0)) := by
        simpa only [neg_mul] using (exp_neg_integrableOn_Ioi 0 hc').const_mul (B * K')
      exact h₁.add h₂
    have havg := (RationalLayer.phase_continuousOn (hg i)).mono
      (Ioi_subset_Ici_self : Ioi (0 : ℝ) ⊆ Ici 0)
    refine hi.mono' (havg.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have hpt (θ : Point d) : ‖g i (θ, t)‖ ≤ bound t := by
      change ‖inner ℝ (D' (θ, t)) (liftFlux A n v i (θ, t)) +
        inner ℝ (liftFlux (adjoint A) n v' i (θ, t)) (D (θ, t))‖ ≤ _
      exact ((norm_add_le _ _).trans (add_le_add
        ((norm_inner_le_norm _ _).trans (mul_le_mul (hDb' θ t ht.le) (hQb i θ t ht.le)
          (norm_nonneg _) hB'))
        ((norm_inner_le_norm _ _).trans (mul_le_mul (hQb' i θ t ht.le) (hDb θ t ht.le)
          (norm_nonneg _) (by positivity))))).trans_eq (by dsimp [bound]; ring)
    simpa only [average, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one, g] using
      norm_integral_le_of_norm_le_const (μ := torus d) (Eventually.of_forall hpt)

end BoundaryLayers.ConeGreen
