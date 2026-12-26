/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Found.LocalAndGlobalH2.FlatHessian
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Chart estimates for PROOF §1.3. The Hessian bound supplies the regularity
used in SLN L1880–1887. -/

open Metric Set MeasureTheory Filter Function
open scoped BigOperators ContDiff ENNReal NNReal Topology

noncomputable section

namespace BoundaryLayers.ScaledHessian

variable {d m : ℕ}

private theorem norm_vec_le {ι : Type*} [Fintype ι] {f : ι → ℝ} {B : ℝ}
    (hf : ∀ i, |f i| ≤ B) : ‖vec f‖ ≤ (Fintype.card ι : ℝ) * B := by
  let e := EuclideanSpace.basisFun ι ℝ
  calc
    ‖vec f‖ = ‖∑ i, f i • e i‖ := by
      rw [← e.sum_repr (vec f)]
      congr 1
    _ ≤ ∑ i, ‖f i • e i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, B := Finset.sum_le_sum fun i _ => by
      rw [norm_smul, e.orthonormal.norm_eq_one i, mul_one, Real.norm_eq_abs]
      exact hf i
    _ = _ := by simp

private theorem norm_coord_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Point d →L[ℝ] F) (i : Fin d) : ‖L (basis i)‖ ≤ ‖L‖ := by
  simpa only [show ‖basis i‖ = 1 by simp [basis], mul_one] using L.le_opNorm (basis i)

private theorem norm_fderiv_le_rows (u : Field d m) (x : Point d) :
    ‖fderiv ℝ u x‖ ≤ (d : ℝ) * ‖gradVec u x‖ := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have h (i : Fin d) : e i = basis i := EuclideanSpace.basisFun_apply (Fin d) ℝ i
  have hr (i : Fin d) : ‖fderiv ℝ u x (basis i)‖ ≤ ‖gradVec u x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    exact Finset.single_le_sum (f := fun j : Fin d =>
      ∑ α : Fin m, (gradVec u x (j, α)) ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  calc
    ‖fderiv ℝ u x v‖ = ‖∑ i, v i • fderiv ℝ u x (basis i)‖ := by
      have he (i : Fin d) : e.repr v i = v i := rfl
      conv_lhs => rw [← e.sum_repr v]
      simp only [map_sum, map_smul, h, he]
    _ ≤ ∑ _i : Fin d, ‖v‖ * ‖gradVec u x‖ := (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ => by
        rw [norm_smul]
        exact mul_le_mul (PiLp.norm_apply_le v i) (hr i) (norm_nonneg _) (norm_nonneg _))
    _ = _ := by simp; ring

private theorem row_grad_norm {G : FluxField d m} {x : Point d} (hG : DifferentiableAt ℝ G x) (j : Fin d) :
    ‖gradVec (fluxRow G j) x‖ ≤ ((d : ℝ) * m) * ‖fderiv ℝ G x‖ := by
  obtain ⟨L, hL⟩ := rowCLM_eq (m := m) j
  change ‖vec (fun i : Fin d × Fin m => derivCoord i.1 (fluxRow G j) x i.2)‖ ≤ _
  refine (norm_vec_le (B := ‖fderiv ℝ G x‖) (fun i => ?_)).trans_eq
    (by simp [Fintype.card_prod])
  rw [derivCoord, hL, (L.hasFDerivAt.comp x hG.hasFDerivAt).fderiv]
  rw [ContinuousLinearMap.comp_apply, ← show
    fluxRow (fun _ => fderiv ℝ G x (basis i.1)) j x = L (fderiv ℝ G x (basis i.1)) from
      congrFun (hL _) x]
  change |fderiv ℝ G x (basis i.1) (j, i.2)| ≤ _
  exact (PiLp.norm_apply_le (fderiv ℝ G x (basis i.1)) (j, i.2)).trans
    (norm_coord_le (fderiv ℝ G x) i.1)

private theorem fluxDiv_norm {G : FluxField d m} {x : Point d} (hG : DifferentiableAt ℝ G x) :
    ‖fluxDiv G x‖ ≤ (d : ℝ) * ‖fderiv ℝ G x‖ := by
  unfold fluxDiv
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin d, ‖fderiv ℝ G x‖ :=
      Finset.sum_le_sum fun i _ => by
        obtain ⟨L, hL⟩ := rowCLM_eq (m := m) i
        rw [derivCoord, hL, (L.hasFDerivAt.comp x hG.hasFDerivAt).fderiv]
        rw [ContinuousLinearMap.comp_apply, ← show fluxRow (fun _ => fderiv ℝ G x (basis i)) i x =
          L (fderiv ℝ G x (basis i)) from congrFun (hL _) x]
        refine le_trans ?_ (norm_coord_le (fderiv ℝ G x) i)
        apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
        exact Finset.single_le_sum
          (f := fun j : Fin d => ∑ α : Fin m, (fderiv ℝ G x (basis i) (j, α)) ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    _ = _ := by simp

private theorem grad_comp_eq {Φ : Point d → Point d} {u : Field d m}
    (hΦ : Differentiable ℝ Φ) (hu : Differentiable ℝ u) :
    patchPullGradient Φ (gradVec u) = gradVec (u ∘ Φ) := by
  funext z
  ext ⟨i, α⟩
  change ∑ j, (fderiv ℝ Φ z (basis i)) j * fderiv ℝ u (Φ z) (basis j) α =
    fderiv ℝ (u ∘ Φ) z (basis i) α
  rw [fderiv_comp z (hu (Φ z)) (hΦ z), ContinuousLinearMap.comp_apply]
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let v := fderiv ℝ Φ z (basis i)
  have h (j : Fin d) : e j = basis j := EuclideanSpace.basisFun_apply (Fin d) ℝ j
  have he (j : Fin d) : e.repr v j = v j := rfl
  change _ = fderiv ℝ u (Φ z) v α
  conv_rhs => rw [← e.sum_repr v]
  simp [map_sum, map_smul, h, he, v]

private theorem norm_patch_gradient (Φ : Point d → Point d) (W : FluxField d m) (z : Point d) :
    ‖patchPullGradient Φ W z‖ ≤ (d : ℝ) ^ 2 * m * ‖fderiv ℝ Φ z‖ * ‖W (Φ z)‖ := by
  refine (norm_vec_le (B := (d : ℝ) * ‖fderiv ℝ Φ z‖ * ‖W (Φ z)‖) (fun i => ?_)).trans_eq ?_
  · rw [← Real.norm_eq_abs]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j : Fin d, ‖fderiv ℝ Φ z‖ * ‖W (Φ z)‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul ((PiLp.norm_apply_le _ _).trans (norm_coord_le _ _))
          (PiLp.norm_apply_le _ _) (norm_nonneg _) (norm_nonneg _)
      _ = _ := by simp; ring
  · simp [Fintype.card_prod]; ring

private theorem norm_pullback {F : Type*} [NormedAddCommGroup F]
    {S : Set (Point d)} {Φ : Point d → Point d} (hΦ : Measurable Φ)
    {c : ℝ≥0} (hmap : Measure.map Φ (volume.restrict S) = c • volume.restrict (Φ '' S))
    {g : Point d → F} (hg : MemLp g 2 (volume.restrict (Φ '' S))) :
    MemLp (g ∘ Φ) 2 (volume.restrict S) ∧
      normLp 2 (volume.restrict S) (g ∘ Φ) =
        (c : ℝ) ^ ((2 : ℝ)⁻¹) * normLp 2 (volume.restrict (Φ '' S)) g := by
  have hm : MemLp g 2 (Measure.map Φ (volume.restrict S)) := by
    rw [hmap]
    exact hg.smul_measure ENNReal.coe_ne_top
  refine ⟨hm.comp_of_map hΦ.aemeasurable, ?_⟩
  unfold normLp
  rw [exponent_two, ← toReal_eLpNorm, ← eLpNorm_map_measure hm.aestronglyMeasurable hΦ.aemeasurable,
    toReal_eLpNorm, hmap, lpNorm_smul_measure_of_ne_top ENNReal.ofNat_ne_top]
  simp [NNReal.smul_def, NNReal.coe_rpow]

private theorem product_norm_Lp {F G H : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedAddCommGroup H] {μ : Measure (Point d)}
    {f : Point d → F} {g : Point d → G} {h : Point d → H} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ)
    (hle : ∀ᵐ x ∂μ, ‖h x‖ ≤ a * ‖f x‖ + b * ‖g x‖) :
    normLp 2 μ h ≤ a * normLp 2 μ f + b * normLp 2 μ g := by
  let F := a • fun x => ‖f x‖
  let G := b • fun x => ‖g x‖
  have hF : MemLp F 2 μ := hf.norm.const_smul a
  have hG : MemLp G 2 μ := hg.norm.const_smul b
  have hfg := hF.add hG
  have hle' : normLp 2 μ h ≤ normLp 2 μ (F + G) := by
    simp only [normLp, exponent_two, ← toReal_eLpNorm]
    apply ENNReal.toReal_mono hfg.eLpNorm_ne_top
    apply eLpNorm_mono_ae_real hh.aestronglyMeasurable
    exact hle
  refine hle'.trans ?_
  have h₂ := lpNorm_add_le hF (g := G) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  simpa [F, G, normLp, exponent_two, lpNorm_const_smul, Real.norm_eq_abs,
    abs_of_nonneg ha, abs_of_nonneg hb, lpNorm_norm hf.aestronglyMeasurable,
    lpNorm_norm hg.aestronglyMeasurable] using h₂

private theorem bilinear_deriv_norm {E F H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : E →L[ℝ] F →L[ℝ] H) {f : Point d → E} {g : Point d → F}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Point d) :
    ‖fderiv ℝ (fun y => B (f y) (g y)) x‖ ≤
      ‖B‖ * (‖f x‖ * ‖fderiv ℝ g x‖ + ‖fderiv ℝ f x‖ * ‖g x‖) := by
  have h := B.norm_iteratedFDeriv_le_of_bilinear hf hg x
    (n := 1) (by simp)
  simpa [Finset.sum_range_succ, norm_iteratedFDeriv_zero] using h

private theorem hessian_comp_bound {u : Field d m} {Ψ : Point d → Point d}
    (hu : ContDiff ℝ ∞ u) (hΨ : ContDiff ℝ ∞ Ψ) (x : Point d) :
    ‖hessian (u ∘ Ψ) x‖ ≤ ‖hessian u (Ψ x)‖ * ‖fderiv ℝ Ψ x‖ ^ 2 +
      ‖fderiv ℝ u (Ψ x)‖ * ‖hessian Ψ x‖ := by
  let F := fderiv ℝ u ∘ Ψ
  let G := fderiv ℝ Ψ
  let B := ContinuousLinearMap.compL ℝ (Point d) (Point d) (Value m)
  have hF : ContDiff ℝ ∞ F := (hu.fderiv_right (by simp)).comp hΨ
  have hG : ContDiff ℝ ∞ G := hΨ.fderiv_right (by simp)
  have he : fderiv ℝ (u ∘ Ψ) = fun x => B (F x) (G x) := by
    funext y
    exact fderiv_comp y (hu.differentiable (by simp) (Ψ y)) (hΨ.differentiable (by simp) y)
  have hnorm {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] (v : Point d → T) (x : Point d) :
      ‖fderiv ℝ (fderiv ℝ v) x‖ = ‖iteratedFDeriv ℝ 2 v x‖ := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  have hbound := (bilinear_deriv_norm B hF hG x).trans
    (mul_le_of_le_one_left (by positivity) (ContinuousLinearMap.norm_compL_le ℝ _ _ _))
  change ‖iteratedFDeriv ℝ 2 (u ∘ Ψ) x‖ ≤ _
  rw [← hnorm (u ∘ Ψ) x, he]
  refine hbound.trans ?_
  have hder : ‖fderiv ℝ F x‖ ≤ ‖hessian u (Ψ x)‖ * ‖G x‖ := by
    change ‖fderiv ℝ (fderiv ℝ u ∘ Ψ) x‖ ≤ _
    rw [fderiv_comp x ((hu.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiable (by simp) (Ψ x))
      (hΨ.differentiable (by simp) x)]
    simpa [hnorm, hessian] using ContinuousLinearMap.opNorm_comp_le
      (fderiv ℝ (fderiv ℝ u) (Ψ x)) (fderiv ℝ Ψ x)
  calc
    _ ≤ ‖F x‖ * ‖fderiv ℝ G x‖ + (‖hessian u (Ψ x)‖ * ‖G x‖) * ‖G x‖ :=
      add_le_add_right (mul_le_mul_of_nonneg_right hder (norm_nonneg (G x))) _
    _ = _ := by change ‖F x‖ * ‖fderiv ℝ (fderiv ℝ Ψ) x‖ + _ = _; rw [hnorm]; dsimp [F, G, hessian]; ring

private def fluxProduct (d m : ℕ) :
    (Point d →L[ℝ] Point d) →ₗ[ℝ] Vec (Fin d × Fin m) →ₗ[ℝ] Vec (Fin d × Fin m) := by
  let f (L : Point d →L[ℝ] Point d) (G : Vec (Fin d × Fin m)) :=
    vec fun i : Fin d × Fin m => ∑ j : Fin d, L (basis j) i.1 * G (j, i.2)
  exact LinearMap.mk₂ ℝ f
    (fun L L' G => by
      ext i
      change ∑ j, (L (basis j) i.1 + L' (basis j) i.1) * G (j, i.2) = _
      simp [f, vec, add_mul, Finset.sum_add_distrib])
    (fun c L G => by
      ext i
      change ∑ j, (c * L (basis j) i.1) * G (j, i.2) = _
      simp [f, vec, mul_assoc, Finset.mul_sum])
    (fun L G G' => by
      ext i
      change ∑ j, L (basis j) i.1 * (G (j, i.2) + G' (j, i.2)) = _
      simp [f, vec, mul_add, Finset.sum_add_distrib])
    (fun c L G => by
      ext i
      change ∑ j, L (basis j) i.1 * (c * G (j, i.2)) = _
      simp [f, vec, mul_left_comm, Finset.mul_sum])

private theorem fluxProduct_bound (L : Point d →L[ℝ] Point d) (G : Vec (Fin d × Fin m)) :
    ‖fluxProduct d m L G‖ ≤ (d : ℝ) ^ 2 * m * ‖L‖ * ‖G‖ := by
  change ‖vec (fun i : Fin d × Fin m => ∑ j, L (basis j) i.1 * G (j, i.2))‖ ≤ _
  refine (norm_vec_le (B := (d : ℝ) * ‖L‖ * ‖G‖) (fun i => ?_)).trans_eq ?_
  · rw [← Real.norm_eq_abs]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j : Fin d, ‖L‖ * ‖G‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul ((PiLp.norm_apply_le _ _).trans (norm_coord_le _ _))
          (PiLp.norm_apply_le _ _) (norm_nonneg _) (norm_nonneg _)
      _ = _ := by simp; ring
  · simp [Fintype.card_prod]; ring

private def fluxBilinear (d m : ℕ) :
    (Point d →L[ℝ] Point d) →L[ℝ] Vec (Fin d × Fin m) →L[ℝ] Vec (Fin d × Fin m) :=
  (fluxProduct d m).mkContinuous₂ ((d : ℝ) ^ 2 * m) fluxProduct_bound

private theorem fluxBilinear_bound : ‖fluxBilinear d m‖ ≤ (d : ℝ) ^ 2 * m :=
  LinearMap.mkContinuous₂_norm_le (fluxProduct d m) (by positivity) fluxProduct_bound

private theorem pull_flux_formula (a : ℝ) (Φ Ψ : Point d → Point d) (G : FluxField d m) :
    patchPullFlux a Φ Ψ G = a ^ 2 • fun z => fluxBilinear d m (fderiv ℝ Ψ (Φ z)) (G (Φ z)) := by
  funext z
  ext i
  rfl

private theorem pull_flux_smooth (a : ℝ) {Φ Ψ : Point d → Point d} {G : FluxField d m}
    (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ) (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (patchPullFlux a Φ Ψ G) := by
  rw [pull_flux_formula]
  exact (((fluxBilinear d m).contDiff.comp ((hΨ.fderiv_right (by simp)).comp hΦ)).clm_apply
    (hG.comp hΦ)).const_smul (a ^ 2)

private theorem pull_flux_bounds {a K : ℝ} (ha : 0 < a) (hK : 1 ≤ K)
    {Φ Ψ : Point d → Point d} {G : FluxField d m}
    (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ) (hG : ContDiff ℝ ∞ G) (z : Point d)
    (hΦ₁ : ‖fderiv ℝ Φ z‖ ≤ K * a) (hΨ₁ : ‖fderiv ℝ Ψ (Φ z)‖ ≤ K / a)
    (hΨ₂ : ‖iteratedFDeriv ℝ 2 Ψ (Φ z)‖ ≤ K / a ^ 2) :
    ‖patchPullFlux a Φ Ψ G z‖ ≤ ((d : ℝ) ^ 2 * m * K) * a * ‖G (Φ z)‖ ∧
    ‖fderiv ℝ (patchPullFlux a Φ Ψ G) z‖ ≤
      ((d : ℝ) ^ 2 * m * K ^ 2) * (a * ‖G (Φ z)‖ + a ^ 2 * ‖fderiv ℝ G (Φ z)‖) := by
  let P := fderiv ℝ Ψ ∘ Φ
  let Q := G ∘ Φ
  let B := fluxBilinear d m
  have hPs : ContDiff ℝ ∞ P := (hΨ.fderiv_right (by simp)).comp hΦ
  have hQs : ContDiff ℝ ∞ Q := hG.comp hΦ
  have hP₁ : ‖fderiv ℝ P z‖ ≤ (K / a ^ 2) * (K * a) := by
    change ‖fderiv ℝ (fderiv ℝ Ψ ∘ Φ) z‖ ≤ _
    rw [fderiv_comp z ((hΨ.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiable (by simp) (Φ z))
      (hΦ.differentiable (by simp) z)]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    gcongr
  have hQ₁ : ‖fderiv ℝ Q z‖ ≤ ‖fderiv ℝ G (Φ z)‖ * (K * a) := by
    change ‖fderiv ℝ (G ∘ Φ) z‖ ≤ _
    rw [fderiv_comp z (hG.differentiable (by simp) (Φ z)) (hΦ.differentiable (by simp) z)]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr)
  rw [pull_flux_formula]
  have h₀ : ‖B (P z) (Q z)‖ ≤ ‖B‖ * ‖P z‖ * ‖Q z‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
  refine ⟨?_, ?_⟩
  · change ‖a ^ 2 • B (P z) (Q z)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg a)]
    refine (mul_le_mul_of_nonneg_left h₀ (sq_nonneg a)).trans ?_
    calc
      _ ≤ a ^ 2 * (((d : ℝ) ^ 2 * m) * (K / a) * ‖Q z‖) := by
        gcongr
        · exact fluxBilinear_bound
        · exact hΨ₁
      _ = _ := by dsimp [Q]; field_simp
  · change ‖fderiv ℝ (a ^ 2 • fun z => B (P z) (Q z)) z‖ ≤ _
    rw [fderiv_const_smul (c := a ^ 2)
      (show DifferentiableAt ℝ (fun z => B (P z) (Q z)) z from
        ((B.contDiff.comp hPs).clm_apply hQs).differentiable (by simp) z),
      norm_smul, Real.norm_of_nonneg (sq_nonneg a)]
    refine (mul_le_mul_of_nonneg_left (bilinear_deriv_norm B hPs hQs z) (sq_nonneg a)).trans ?_
    calc
      _ ≤ a ^ 2 * (((d : ℝ) ^ 2 * m) * ((K / a) * (‖fderiv ℝ G (Φ z)‖ * (K * a)) +
          (K / a ^ 2 * (K * a)) * ‖Q z‖)) := by
        gcongr
        · exact fluxBilinear_bound
        · exact hΨ₁
      _ = _ := by
        dsimp [Q]
        field_simp
        ring

public theorem chart_radius_selection {D : Set (Point d)} (ho : IsOpen D)
    {x p : Point d} {r c : ℝ} (hx : x ∈ D ∩ ball p (r / 2))
    (hr : 0 < r) (hc : 0 < c) (hc₁ : c ≤ 1) :
    ∃ (flat : Bool) (b : Point d) (R : ℝ),
      c ^ 2 * r / 16 ≤ R ∧ R ≤ r ∧
      (if flat then ball b R ⊆ D else b ∈ frontier D) ∧
      closedBall b R ⊆ ball p r ∧
      ball x (c ^ 4 * r / 32) ⊆ ball b (c * (c * R)) := by
  have hc₂ : c ^ 2 ≤ 1 := by nlinarith
  have hc₄ : c ^ 4 ≤ c ^ 2 := by
    rw [show c ^ 4 = c ^ 2 * c ^ 2 by ring]
    exact mul_le_of_le_one_right (sq_nonneg c) hc₂
  by_cases h : ball x (c ^ 2 * r / 8) ⊆ D
  · refine ⟨true, x, c ^ 2 * r / 16, le_rfl, ?_, ?_, ?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_right hc₂ hr.le]
    · exact (ball_subset_ball (show c ^ 2 * r / 16 ≤ c ^ 2 * r / 8 by
        linarith [show 0 ≤ c ^ 2 * r by positivity])).trans h
    · intro y hy
      exact mem_ball.mpr <| (dist_triangle y x p).trans_lt (by
        have hxp := mem_ball.mp hx.2
        have hyx := mem_closedBall.mp hy
        nlinarith [mul_le_mul_of_nonneg_right hc₂ hr.le])
    · apply ball_subset_ball
      rw [show c * (c * (c ^ 2 * r / 16)) = c ^ 4 * r / 16 by ring]
      linarith [show 0 ≤ c ^ 4 * r by positivity]
  · obtain ⟨y, hy, hyD⟩ := not_subset.mp h
    have hne : Dᶜ.Nonempty := ⟨y, hyD⟩
    obtain ⟨b, hb, hbx⟩ := ho.isClosed_compl.exists_infDist_eq_dist hne x
    have hδ : 0 < infDist x Dᶜ := ho.isClosed_compl.notMem_iff_infDist_pos hne |>.1 (by simpa using hx.1)
    have hbfr : b ∈ frontier D := by
      refine ⟨?_, by simpa [ho.interior_eq] using hb⟩
      have hsub := closure_mono (ball_infDist_compl_subset (s := D) (x := x))
      apply hsub
      rw [closure_ball _ hδ.ne']
      exact mem_closedBall.mpr (by simpa [dist_comm] using hbx.ge)
    have hbd : dist x b < c ^ 2 * r / 8 :=
      hbx ▸ (infDist_le_dist_of_mem hyD).trans_lt (dist_comm y x ▸ mem_ball.mp hy)
    refine ⟨false, b, r / 4, ?_, by linarith, hbfr, ?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_right hc₂ hr.le]
    · intro z hz
      exact mem_ball.mpr <| (dist_triangle z b p).trans_lt (by
        have hz' := mem_closedBall.mp hz
        have hbp := dist_triangle b x p
        rw [dist_comm b x] at hbp
        nlinarith [mem_ball.mp hx.2, mul_le_mul_of_nonneg_right hc₂ hr.le])
    · intro z hz
      exact mem_ball.mpr <| (dist_triangle z x b).trans_lt (by
        have hc' := mul_le_mul_of_nonneg_right hc₄ hr.le
        have hz' := mem_ball.mp hz
        nlinarith [show 0 < c ^ 2 * r by positivity])

public theorem local_cover {D : Set (Point d)} (p : Point d) {r t : ℝ}
    (hr : 0 < r) (ht : 0 < t) (ht₁ : t ≤ 1 / 2) :
    ∃ P : Set (Point d), P ⊆ D ∩ ball p (r / 2) ∧ P.Countable ∧
      (D ∩ ball p (r / 2)) ⊆ ⋃ x : P, ball x.val (4 * t * r) ∧
      (∑' _x : P, (1 : ℝ≥0∞)) ≤ ENNReal.ofReal (t⁻¹ ^ d) := by
  let S := D ∩ ball p (r / 2)
  obtain ⟨P, hP, hdisj, hcover⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    S id (fun _ => t * r) (t * r) (fun _ _ => le_rfl) 4 (by norm_num)
  have hc := hdisj.countable_of_isOpen (fun _ _ => isOpen_ball)
    (fun x _ => ⟨x, mem_ball_self (by positivity)⟩)
  refine ⟨P, hP, hc, ?_, ?_⟩
  · intro x hx
    obtain ⟨b, hb, hxb⟩ := hcover x hx
    exact mem_iUnion.mpr ⟨⟨b, hb⟩, by
      rw [mul_assoc]
      exact hxb (mem_ball_self (by positivity))⟩
  · let : Countable P := hc.to_subtype
    let μ : Measure (Point d) := Measure.addHaar
    have hsub : (⋃ x : P, ball x.val (t * r)) ⊆ ball p r := by
      intro y hy
      obtain ⟨x, hx⟩ := mem_iUnion.mp hy
      exact mem_ball.mpr <| (dist_triangle y x.val p).trans_lt (by
        have hx' := mem_ball.mp (hP x.property).2
        have hy' := mem_ball.mp hx
        nlinarith [mul_le_mul_of_nonneg_right ht₁ hr.le])
    have hm := measure_mono (μ := μ) hsub
    have hd : Pairwise (Disjoint on fun x : P => ball x.val (t * r)) := hdisj.subtype _ _
    rw [measure_iUnion hd (fun _ => measurableSet_ball)] at hm
    simp_rw [μ.addHaar_ball_center] at hm
    have he : μ (ball 0 r) = ENNReal.ofReal (t⁻¹ ^ d) * μ (ball 0 (t * r)) := by
      conv_lhs => rw [← show t⁻¹ * (t * r) = r by field_simp]
      rw [μ.addHaar_ball_mul_of_pos 0 (inv_pos.mpr ht), finrank_euclideanSpace_fin]
    rw [he] at hm
    have hsum : (∑' _x : P, (1 : ℝ≥0∞)) * μ (ball 0 (t * r)) =
        ∑' _x : P, μ (ball 0 (t * r)) := by
      rw [← ENNReal.tsum_mul_right]
      simp only [one_mul]
    rw [← hsum] at hm
    have hpos : μ (ball 0 (t * r)) ≠ 0 := (measure_ball_pos μ 0 (by positivity)).ne'
    have hfin : μ (ball 0 (t * r)) ≠ ⊤ := measure_ball_lt_top.ne
    exact (ENNReal.mul_le_mul_iff_left hpos hfin).mp hm

private theorem pulled_data {q m : ℕ} (Ω : Domain (q + 1)) (hd : 2 ≤ q + 1)
    (flat : Bool) (bc : BoundaryCondition) (D : Set (Point (q + 1))) (ho : IsOpen D)
    (b : Point (q + 1)) (R a k : ℝ) (ha : 0 < a) (hk : 1 ≤ k)
    (Φ Ψ : Point (q + 1) → Point (q + 1)) (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ)
    (f u : Field (q + 1) m) (G : FluxField (q + 1) m)
    (hf : ContDiff ℝ ∞ f) (hu : ContDiff ℝ ∞ u) (hG : ContDiff ℝ ∞ G)
    (himg : Φ '' (flatRegion q flat ∩ ball 0 2) ⊆ D ∩ ball b R)
    (hmap : ∀ B : Set (Point (q + 1)), MeasurableSet B →
      Measure.map Φ (volume.restrict B) = ENNReal.ofReal (a⁻¹ ^ (q + 1)) • volume.restrict (Φ '' B))
    (hder' : ∀ z ∈ ball 0 2, ‖fderiv ℝ Φ z‖ ≤ k * a ∧
      ‖fderiv ℝ Ψ (Φ z)‖ ≤ k / a ∧ ‖iteratedFDeriv ℝ 2 Ψ (Φ z)‖ ≤ k / a ^ 2) :
    let μ := volume.restrict (D ∩ ball b R)
    let ν := volume.restrict (flatRegion q flat ∩ ball 0 2)
    let J := weakFlux bc G
    let f' : Field (q + 1) m := fun z => a ^ 2 • (f (Φ z) + fluxDiv J (Φ z))
    let G' := patchPullFlux a Φ Ψ J
    let W' := gradVec (u ∘ Φ)
    let Dn : ℝ := q + 1
    let L := Dn ^ 2 * m
    let N := 1 + Dn
    let Nw := L * k
    let Nd := Dn * (Dn * m) * (L * k ^ 2)
    let σ := (a⁻¹ ^ (q + 1)) ^ ((2 : ℝ)⁻¹)
    let X := a ^ 2 * normLp 2 μ f + a ^ 2 * normLp 2 μ (fderiv ℝ G) +
      a * normLp 2 μ G + a * normLp 2 μ (gradVec u)
    MemLp f' 2 ν ∧ normLp 2 ν f' ≤ N * (σ * X) ∧
      normLp 2 ν G' ≤ Nw * (σ * X) ∧ normLp 2 ν W' ≤ Nw * (σ * X) ∧
      (∑ i, normLp 2 ν (gradVec (fluxRow G' i))) ≤ Nd * (σ * X) := by
  let Dn : ℝ := q + 1
  let L := Dn ^ 2 * m
  let N := 1 + Dn
  let Nw := L * k
  let Ng := Nw
  let Nd := Dn * (Dn * m) * (L * k ^ 2)
  have hk₀ : 0 < k := zero_lt_one.trans_le hk
  let S := flatRegion q flat ∩ ball (0 : Point (q + 1)) 2
  let U := D ∩ ball b R
  let μ := volume.restrict U
  let ν := volume.restrict S
  let J := weakFlux bc G
  have hJs : ContDiff ℝ ∞ J := by cases bc; exact contDiff_const; exact hG
  let f' : Field (q + 1) m := fun z => a ^ 2 • (f (Φ z) + fluxDiv J (Φ z))
  let u' := u ∘ Φ
  let G' := patchPullFlux a Φ Ψ J
  let W' := gradVec u'
  have hΦd := hΦ.differentiable (by simp)
  have hu' : ContDiff ℝ ∞ u' := hu.comp hΦ
  have hG' : ContDiff ℝ ∞ G' := pull_flux_smooth a hΦ hΨ hJs
  have hS : MeasurableSet S := ((flat_open flat).inter isOpen_ball).measurableSet
  have hU : MeasurableSet U := (ho.inter isOpen_ball).measurableSet
  have hUsub : U ⊆ closedBall b R := inter_subset_right.trans ball_subset_closedBall
  let s : ℝ≥0 := ⟨a⁻¹ ^ (q + 1), by positivity⟩
  let σ := (s : ℝ) ^ ((2 : ℝ)⁻¹)
  have hσ : 0 < σ := Real.rpow_pos_of_pos (by change 0 < a⁻¹ ^ (q + 1); positivity) _
  have hsMap {B : Set (Point (q + 1))} (hB : MeasurableSet B) :
      Measure.map Φ (volume.restrict B) = s • volume.restrict (Φ '' B) := by
    rw [hmap B hB, ENNReal.smul_def]
    congr 1
    exact (show ENNReal.ofReal (s : ℝ) = (s : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal)
  have hpull {F : Type} [NormedAddCommGroup F] {v : Point (q + 1) → F} (hv : MemLp v 2 μ) :
      MemLp (v ∘ Φ) 2 ν ∧ normLp 2 ν (v ∘ Φ) ≤ σ * normLp 2 μ v := by
    obtain ⟨h₁, h₂⟩ := norm_pullback hΦ.continuous.measurable (hsMap hS)
      (hv.mono_measure (Measure.restrict_mono_set _ himg))
    exact ⟨h₁, h₂.trans_le (mul_le_mul_of_nonneg_left (normLp_restrict_mono himg hv) hσ.le)⟩
  let DG := fderiv ℝ G
  let DJ := fderiv ℝ J
  let W := gradVec u
  have hf₂ : MemLp f 2 μ := continuous_memLp_ball hU hUsub hf.continuous.continuousOn
  have hG₂ : MemLp G 2 μ := continuous_memLp_ball hU hUsub hG.continuous.continuousOn
  have hJ₂ : MemLp J 2 μ := continuous_memLp_ball hU hUsub hJs.continuous.continuousOn
  have hDJ₂ : MemLp DJ 2 μ :=
    continuous_memLp_ball hU hUsub (hJs.continuous_fderiv (by simp)).continuousOn
  have hW₂ : MemLp W 2 μ := continuous_memLp_ball hU hUsub (grad_smooth hu).continuous.continuousOn
  have hf'₂ : MemLp f' 2 ν := continuous_memLp_ball hS
    (inter_subset_right.trans ball_subset_closedBall)
    ((hf.continuous.comp hΦ.continuous).add
      ((continuous_finsetSum _ fun i _ =>
        ((row_smooth i hJs).continuous_fderiv (by simp)).clm_apply continuous_const).comp
          hΦ.continuous) |>.const_smul (a ^ 2)).continuousOn
  have hW'₂ : MemLp W' 2 ν := continuous_memLp_ball hS
    (inter_subset_right.trans ball_subset_closedBall) (grad_smooth hu').continuous.continuousOn
  have hG'₂ := continuous_memLp_ball hS (inter_subset_right.trans ball_subset_closedBall)
    hG'.continuous.continuousOn
  have hDG'₂ (i : Fin (q + 1)) := (smooth_flat_weak Ω hd flat 2 (by norm_num)
    (fluxRow G' i) (row_smooth i hG')).2.1
  have hJle : normLp 2 μ J ≤ normLp 2 μ G := by
    cases bc
    · simp [J, weakFlux, normLp]
    · exact le_rfl
  have hDJle : normLp 2 μ DJ ≤ normLp 2 μ DG := by
    cases bc
    · simp [DJ, J, weakFlux, normLp]
    · exact le_rfl
  let F₀ := normLp 2 μ f
  let G₀ := normLp 2 μ G
  let DJ₀ := normLp 2 μ DG
  let W₀ := normLp 2 μ W
  let X := a ^ 2 * F₀ + a ^ 2 * DJ₀ + a * G₀ + a * W₀
  have hF₀ : 0 ≤ F₀ := lpNorm_nonneg
  have hG₀ : 0 ≤ G₀ := lpNorm_nonneg
  have hDJ₀ : 0 ≤ DJ₀ := lpNorm_nonneg
  have hW₀ : 0 ≤ W₀ := lpNorm_nonneg
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hF₁ : a ^ 2 * F₀ ≤ X := by
    dsimp [X]
    linarith [mul_nonneg (sq_nonneg a) hDJ₀, mul_nonneg ha.le hG₀, mul_nonneg ha.le hW₀]
  have hD₁ : a ^ 2 * DJ₀ ≤ X := by
    dsimp [X]
    linarith [mul_nonneg (sq_nonneg a) hF₀, mul_nonneg ha.le hG₀, mul_nonneg ha.le hW₀]
  have hG₁ : a * G₀ ≤ X := by
    dsimp [X]
    linarith [mul_nonneg (sq_nonneg a) hF₀, mul_nonneg (sq_nonneg a) hDJ₀, mul_nonneg ha.le hW₀]
  have hW₁ : a * W₀ ≤ X := by
    dsimp [X]
    linarith [mul_nonneg (sq_nonneg a) hF₀, mul_nonneg (sq_nonneg a) hDJ₀, mul_nonneg ha.le hG₀]
  have hf'B : normLp 2 ν f' ≤ N * (σ * X) := calc
    _ ≤ a ^ 2 * normLp 2 ν (f ∘ Φ) + (a ^ 2 * Dn) * normLp 2 ν (DJ ∘ Φ) := by
      apply product_norm_Lp (by positivity) (by positivity) (hpull hf₂).1 (hpull hDJ₂).1 hf'₂
      apply ae_of_all
      intro z
      change ‖a ^ 2 • (f (Φ z) + fluxDiv J (Φ z))‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg a)]
      have hdiv := fluxDiv_norm (hJs.differentiable (by simp) (Φ z))
      dsimp [DJ, Dn] at *
      calc
        _ ≤ a ^ 2 * (‖f (Φ z)‖ + ‖fluxDiv J (Φ z)‖) := by gcongr; exact norm_add_le _ _
        _ ≤ a ^ 2 * (‖f (Φ z)‖ + (↑q + 1) * ‖fderiv ℝ J (Φ z)‖) := by
          push_cast at hdiv
          gcongr
        _ = _ := by ring
    _ ≤ a ^ 2 * (σ * F₀) + (a ^ 2 * Dn) * (σ * DJ₀) := by
      gcongr
      · exact (hpull hf₂).2
      · exact (hpull hDJ₂).2.trans (by gcongr)
    _ ≤ _ := by
      rw [show N * (σ * X) = σ * X + Dn * (σ * X) by dsimp [N]; ring]
      exact add_le_add (by rw [show a ^ 2 * (σ * F₀) = σ * (a ^ 2 * F₀) by ring]; gcongr)
        (by rw [show a ^ 2 * Dn * (σ * DJ₀) = Dn * (σ * (a ^ 2 * DJ₀)) by ring]; gcongr)
  have hW'B : normLp 2 ν W' ≤ Nw * (σ * X) := calc
    _ ≤ Nw * a * normLp 2 ν (W ∘ Φ) + 0 * normLp 2 ν (W ∘ Φ) := by
      apply product_norm_Lp (by positivity) le_rfl (hpull hW₂).1 (hpull hW₂).1 hW'₂
      filter_upwards [ae_restrict_mem hS] with z hz
      rw [show W' = patchPullGradient Φ W from (grad_comp_eq hΦd (hu.differentiable (by simp))).symm,
        zero_mul, add_zero]
      refine (norm_patch_gradient Φ W z).trans ?_
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hder' z hz.2).1
        (by positivity : 0 ≤ L)) (norm_nonneg (W (Φ z)))
      convert h using 1
      · push_cast; rfl
      · dsimp [L, Nw, Dn]; ring
    _ ≤ _ := by
      rw [zero_mul, add_zero]
      refine (mul_le_mul_of_nonneg_left (hpull hW₂).2 (by positivity)).trans ?_
      rw [show Nw * a * (σ * W₀) = Nw * (σ * (a * W₀)) by ring]
      gcongr
  have hG'B : normLp 2 ν G' ≤ Ng * (σ * X) := calc
    _ ≤ Ng * a * normLp 2 ν (J ∘ Φ) + 0 * normLp 2 ν (J ∘ Φ) := by
      apply product_norm_Lp (by positivity) le_rfl (hpull hJ₂).1 (hpull hJ₂).1 hG'₂
      filter_upwards [ae_restrict_mem hS] with z hz
      obtain ⟨h₁, h₂, h₃⟩ := hder' z hz.2
      simpa [G', Ng, L, Dn, Nat.cast_add] using (pull_flux_bounds ha hk hΦ hΨ hJs z h₁ h₂ h₃).1
    _ ≤ _ := by
      rw [zero_mul, add_zero]
      refine (mul_le_mul_of_nonneg_left ((hpull hJ₂).2.trans (mul_le_mul_of_nonneg_left hJle hσ.le)) (by positivity)).trans ?_
      change Ng * a * (σ * G₀) ≤ _
      rw [show Ng * a * (σ * G₀) = Ng * (σ * (a * G₀)) by ring]
      gcongr
  let B := Dn * m * (L * k ^ 2)
  have hD'B (i : Fin (q + 1)) : normLp 2 ν (gradVec (fluxRow G' i)) ≤ B * (σ * X) := calc
    _ ≤ B * a * normLp 2 ν (J ∘ Φ) + B * a ^ 2 * normLp 2 ν (DJ ∘ Φ) := by
      apply product_norm_Lp (by positivity) (by positivity) (hpull hJ₂).1 (hpull hDJ₂).1 (hDG'₂ i)
      filter_upwards [ae_restrict_mem hS] with z hz
      obtain ⟨h₁, h₂, h₃⟩ := hder' z hz.2
      have h₀ := (pull_flux_bounds ha hk hΦ hΨ hJs z h₁ h₂ h₃).2
      refine (row_grad_norm (hG'.differentiable (by simp) z) i).trans ?_
      push_cast at *
      change Dn * ↑m * ‖fderiv ℝ G' z‖ ≤ _
      simpa only [G', B, L, Dn, DJ, Function.comp_apply, mul_add, mul_assoc] using
        (mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ Dn * ↑m))
    _ ≤ B * a * (σ * G₀) + B * a ^ 2 * (σ * DJ₀) := by
      gcongr
      · exact (hpull hJ₂).2.trans (by gcongr)
      · exact (hpull hDJ₂).2.trans (by gcongr)
    _ ≤ _ := by
      rw [show B * a * (σ * G₀) + B * a ^ 2 * (σ * DJ₀) =
        B * (σ * (a * G₀ + a ^ 2 * DJ₀)) by ring]
      gcongr
      dsimp [X]
      linarith [mul_nonneg (sq_nonneg a) hF₀, mul_nonneg ha.le hW₀]
  have hsumD : ∑ i : Fin (q + 1), normLp 2 ν (gradVec (fluxRow G' i)) ≤ Nd * (σ * X) := calc
    _ ≤ ∑ _i : Fin (q + 1), B * (σ * X) := Finset.sum_le_sum (fun i _ => hD'B i)
    _ = _ := by simp [Nd, B, Dn]; ring
  exact ⟨hf'₂, hf'B, hG'B, hW'B, hsumD⟩

private theorem transfer_hessian {q m : ℕ} (flat : Bool) (a k : ℝ) (ha : 0 < a) (hk : 1 ≤ k)
    (Φ Ψ : Point (q + 1) → Point (q + 1)) (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ)
    (hleft : LeftInverse Ψ Φ) (hright : RightInverse Ψ Φ)
    (u : Field (q + 1) m) (hu : ContDiff ℝ ∞ u)
    (s : ℝ≥0)
    (hder' : ∀ z ∈ ball 0 (1 : ℝ), ‖fderiv ℝ Φ z‖ ≤ k * a ∧
      ‖fderiv ℝ Ψ (Φ z)‖ ≤ k / a ∧ ‖iteratedFDeriv ℝ 2 Ψ (Φ z)‖ ≤ k / a ^ 2)
    (hmap : Measure.map Φ (volume.restrict (flatRegion q flat ∩ ball 0 1)) =
      s • volume.restrict (Φ '' (flatRegion q flat ∩ ball 0 1)))
    (hh₂ : MemLp (hessian u) 2 (volume.restrict (Φ '' (flatRegion q flat ∩ ball 0 1)))) :
    let T := flatRegion q flat ∩ ball (0 : Point (q + 1)) 1
    let ν₁ := volume.restrict T
    let u' := u ∘ Φ
    (s : ℝ) ^ ((2 : ℝ)⁻¹) * normLp 2 (volume.restrict (Φ '' T)) (hessian u) ≤
      (k ^ 2 / a ^ 2) * normLp 2 ν₁ (hessian u') +
      (k ^ 2 / a ^ 2 * ((q : ℝ) + 1)) * normLp 2 ν₁ (gradVec u') := by
  let T := flatRegion q flat ∩ ball (0 : Point (q + 1)) 1
  let ν₁ := volume.restrict T
  let u' := u ∘ Φ
  let W' := gradVec u'
  let Dn : ℝ := q + 1
  have hk₀ := zero_lt_one.trans_le hk
  have hT : MeasurableSet T := ((flat_open flat).inter isOpen_ball).measurableSet
  have hu' : ContDiff ℝ ∞ u' := hu.comp hΦ
  have hH₁ : MemLp (hessian u') 2 ν₁ := continuous_memLp_ball hT
    (inter_subset_right.trans ball_subset_closedBall) (hu'.continuous_iteratedFDeriv (by simp)).continuousOn
  have hW₁m : MemLp W' 2 ν₁ := continuous_memLp_ball hT
    (inter_subset_right.trans ball_subset_closedBall) (grad_smooth hu').continuous.continuousOn
  obtain ⟨hhMap, hhEq⟩ := norm_pullback hΦ.continuous.measurable hmap hh₂
  have hchain : normLp 2 ν₁ (hessian u ∘ Φ) ≤
      (k ^ 2 / a ^ 2) * normLp 2 ν₁ (hessian u') +
      (k ^ 2 / a ^ 2 * Dn) * normLp 2 ν₁ W' := by
    apply product_norm_Lp (by positivity) (by positivity) hH₁ hW₁m hhMap
    filter_upwards [ae_restrict_mem hT] with z hz
    obtain ⟨_, h₂, h₃⟩ := hder' z hz.2
    have heq' : u' ∘ Ψ = u := by funext x; exact congrArg u (hright x)
    have hΨz := hleft z
    have hb' := hessian_comp_bound hu' hΨ (Φ z)
    rw [heq', hΨz] at hb'
    refine hb'.trans ?_
    have hdu := norm_fderiv_le_rows u' z
    have hψ : ‖hessian Ψ (Φ z)‖ ≤ k ^ 2 / a ^ 2 :=
      h₃.trans (div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _))
    have hterm₁ : ‖hessian u' z‖ * ‖fderiv ℝ Ψ (Φ z)‖ ^ 2 ≤
        ‖hessian u' z‖ * (k / a) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₂ 2) (norm_nonneg _)
    have hterm₂ : ‖fderiv ℝ u' z‖ * ‖hessian Ψ (Φ z)‖ ≤
        (Dn * ‖W' z‖) * (k ^ 2 / a ^ 2) := by
      exact mul_le_mul (by simpa [Dn, Nat.cast_add] using hdu) hψ (norm_nonneg _) (by positivity)
    have h := add_le_add hterm₁ hterm₂
    change _ ≤ _ * ‖hessian u' z‖ + _ * ‖W' z‖
    convert h using 1; ring
  rw [hhEq] at hchain
  exact hchain

public theorem chart_estimate {q m : ℕ} (Ω : Domain (q + 1)) (hd : 2 ≤ q + 1)
    (htransport : GraphPatchTransport.Stmt) (hnormal : FlatNormalRecovery.Stmt)
    (ell M : ℝ) (hell : 0 < ell) (hM : 0 ≤ M) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < C ∧
      ∀ (D : Set (Point (q + 1))) (n : Point (q + 1) → Point (q + 1)),
      InDomainClass Ω D n → ∀ (flat : Bool) (bc : BoundaryCondition) (b : Point (q + 1)) (R : ℝ),
      0 < R → R ≤ 2 → (if flat then ball b R ⊆ D else b ∈ frontier D) →
      ∀ (A : Coeff (q + 1) m) (f u : Field (q + 1) m) (G : FluxField (q + 1) m),
      Elliptic ell A → SmoothCoeffNear (closure D ∩ closedBall b R) A →
      ScaledCoeffBound 1 R (closure D ∩ ball b R) M A →
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ u → ContDiff ℝ ∞ G →
      EqOn (ellipticOp A u) f (D ∩ ball b R) →
      (bc = .dirichlet → EqOn u 0 (frontier D)) →
      (bc = .conormal → EqOn (fun x => conormal A (n x) u x) (normalFlux n G)
        (frontier D ∩ ball b R)) →
      let μ := volume.restrict (D ∩ ball b R)
      LpBound 2 (volume.restrict (D ∩ ball b (c * (c * R)))) (hessian u)
        (C * (normLp 2 μ f + normLp 2 μ (fun x => fderiv ℝ G x) +
          (c * R)⁻¹ * (normLp 2 μ G + normLp 2 μ (gradVec u)))) := by
  obtain ⟨c, K, hc, hc₁, hK, hchart⟩ := htransport Ω hd
  let k := max (K 1) (K 2)
  have hk : 1 ≤ k := (hK 1).trans (le_max_left _ _)
  have hk₀ : 0 < k := zero_lt_one.trans_le hk
  let Dn : ℝ := q + 1
  let L := Dn ^ 2 * m
  let N := 1 + Dn
  let Nw := L * k
  let Ng := L * k
  let Nd := Dn * (Dn * m) * (L * k ^ 2)
  choose Cn hcN hnorm using fun flat => normalized_hessian (m := m) Ω hd hnormal flat
    (ell / K 1) (K 2 * M) (by have := hK 1; positivity) (by have := hK 2; positivity)
  let Ct := max (Cn true) (Cn false)
  have hCt : 0 < Ct := (hcN true).trans_le (le_max_left _ _)
  refine ⟨c, k ^ 2 * (Ct * (N + Ng + Nw + Nd) + Dn * Nw), hc, hc₁, by positivity, ?_⟩
  intro D n hD flat bc b R hR hR₂ hb A f u G hEll hAs hAb hf hu hG heq hDiri hCon
  let a := c * R
  have ha : 0 < a := by positivity
  let H := flatRegion q flat
  let S := H ∩ ball 0 2
  let T := H ∩ ball 0 1
  let U := D ∩ ball b R
  let μ := volume.restrict U
  let ν := volume.restrict S
  let ν₁ := volume.restrict T
  let J := weakFlux bc G
  have hJs : ContDiff ℝ ∞ J := by cases bc; exact contDiff_const; exact hG
  have ho := (DomainClassBasic.proof Ω D n hd hD).1
  obtain ⟨Φ, Ψ, hΦ, hΨ, hleft, hright, _, hΦimg, hsmall, hregion, hmap, hder, htr⟩ :=
    hchart D n hD flat b R hR (Or.inl hR₂) hb
  have hΦd := hΦ.differentiable (by simp)
  have hψd := hΨ.differentiable (by simp)
  let A' := patchPullCoeff a Φ Ψ A
  have hAs' : SmoothCoeffNear (closure D ∩ ball b R) A :=
    fun i j α β => smoothNear_mono (hAs i j α β) (inter_subset_inter_right _ ball_subset_closedBall)
  obtain ⟨hE', hA', hB', hweak⟩ := htr 1 ell M A hEll hAs' hAb
  let f' : Field (q + 1) m := fun z => a ^ 2 • (f (Φ z) + fluxDiv J (Φ z))
  let u' := u ∘ Φ
  let G' := patchPullFlux a Φ Ψ J
  let W' := gradVec u'
  have hP : PatchWeakEquation bc H 0 2 A' f' G' u' W' := by
    change PatchWeakEquation bc H 0 2 A' f' G' u' (gradVec (u ∘ Φ))
    rw [← grad_comp_eq hΦd (hu.differentiable (by simp))]
    have hp := physical_patch hd hD ho bc b hR A f u G hAs hu hG heq hDiri hCon
    exact hweak bc (fun x => f x + fluxDiv J x) u J (gradVec u) hp
  have hoH := flat_open (q := q) flat
  have hS := (hoH.inter isOpen_ball).measurableSet (s := S)
  have hT := (hoH.inter isOpen_ball).measurableSet (s := T)
  have hTs : T ⊆ S := inter_subset_inter_right _ (ball_subset_ball (by norm_num))
  have hP₁ := patch_restrict hoH.measurableSet (by norm_num : (1 : ℝ) ≤ 2) hP
  have hu' : ContDiff ℝ ∞ u' := hu.comp hΦ
  have hG' : ContDiff ℝ ∞ G' := pull_flux_smooth a hΦ hΨ hJs
  have hU : MeasurableSet U := (ho.inter isOpen_ball).measurableSet
  have hUsub : U ⊆ closedBall b R := inter_subset_right.trans ball_subset_closedBall
  have himg : Φ '' S ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨(hregion z hz.2).1.mpr hz.1, hΦimg ⟨z, hz.2, rfl⟩⟩
  have himg₁ : Φ '' T ⊆ U := (Set.image_mono hTs).trans himg
  let s : ℝ≥0 := ⟨a⁻¹ ^ (q + 1), by positivity⟩
  let σ := (s : ℝ) ^ ((2 : ℝ)⁻¹)
  have hσ : 0 < σ := Real.rpow_pos_of_pos (by change 0 < a⁻¹ ^ (q + 1); positivity) _
  have hsMap {B : Set (Point (q + 1))} (hB : MeasurableSet B) :
      Measure.map Φ (volume.restrict B) = s • volume.restrict (Φ '' B) := by
    rw [hmap B hB, ENNReal.smul_def]
    congr 1
    exact (show ENNReal.ofReal (s : ℝ) = (s : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal)
  have hh₂ : MemLp (hessian u) 2 μ := continuous_memLp_ball hU hUsub
    (hu.continuous_iteratedFDeriv (by simp)).continuousOn
  have hder' (z : Point (q + 1)) (hz : z ∈ ball 0 2) :
      ‖fderiv ℝ Φ z‖ ≤ k * a ∧ ‖fderiv ℝ Ψ (Φ z)‖ ≤ k / a ∧
      ‖iteratedFDeriv ℝ 2 Ψ (Φ z)‖ ≤ k / a ^ 2 := by
    obtain ⟨hp, hq⟩ := hder 1 (by norm_num) z hz
    obtain ⟨_, hq₂⟩ := hder 2 (by norm_num) z hz
    simp only [norm_iteratedFDeriv_one, pow_one] at hp hq
    refine ⟨hp.trans (by gcongr; exact le_max_left _ _), ?_, ?_⟩
    · exact (le_div_iff₀ ha).mpr (by linarith [le_max_left (K 1) (K 2)])
    · exact (le_div_iff₀ (sq_pos_of_pos ha)).mpr (by linarith [le_max_right (K 1) (K 2)])
  let W := gradVec u
  let DG := fderiv ℝ G
  let X := a ^ 2 * normLp 2 μ f + a ^ 2 * normLp 2 μ DG +
    a * normLp 2 μ G + a * normLp 2 μ W
  obtain ⟨hf'₂, hf'B, hG'B, hW'B, hsumD⟩ :=
    pulled_data Ω hd flat bc D ho b R a k ha hk Φ Ψ hΦ hΨ f u G hf hu hG himg hmap hder'
  change normLp 2 ν f' ≤ N * (σ * X) at hf'B
  change normLp 2 ν G' ≤ Ng * (σ * X) at hG'B
  change normLp 2 ν W' ≤ Nw * (σ * X) at hW'B
  change (∑ i, normLp 2 ν (gradVec (fluxRow G' i))) ≤ Nd * (σ * X) at hsumD
  have hflat := hnorm flat bc A' f' u' G' hE' hA'
    (fun i j α β k hk x hx => hB' i j α β k hk x ⟨subset_closure hx.1, hx.2⟩)
    hu' hG' hf'₂ hP hP₁
  have hCflat : Cn flat ≤ Ct := by cases flat; exact le_max_right _ _; exact le_max_left _ _
  have hflatB : normLp 2 ν₁ (hessian u') ≤ Ct * (N + Ng + Nw + Nd) * (σ * X) := by
    refine hflat.2.trans ?_
    have hsum := add_le_add (add_le_add (add_le_add hf'B hG'B) hW'B) hsumD
    have hb : Cn flat * _ ≤ Ct * _ :=
      mul_le_mul hCflat hsum
        (add_nonneg (add_nonneg (add_nonneg lpNorm_nonneg lpNorm_nonneg) lpNorm_nonneg)
          (Finset.sum_nonneg fun _ _ => lpNorm_nonneg)) hCt.le
    refine hb.trans_eq ?_
    ring
  have hW'₁ : normLp 2 ν₁ W' ≤ Nw * (σ * X) :=
    (normLp_restrict_mono hTs hP.1.2.1).trans hW'B
  have hchain := transfer_hessian flat a k ha hk Φ Ψ hΦ hΨ hleft hright u hu s
    (fun z hz => hder' z (ball_subset_ball (by norm_num) hz)) (hsMap hT)
      (hh₂.mono_measure (Measure.restrict_mono_set _ himg₁))
  have hsmall' : D ∩ ball b (c * a) ⊆ Φ '' T := by
    rintro x ⟨hxD, hxB⟩
    obtain ⟨z, hz, rfl⟩ := hsmall hxB
    have hz₂ : z ∈ ball (0 : Point (q + 1)) 2 := ball_subset_ball (by norm_num) hz
    exact ⟨z, ⟨(hregion z hz₂).1.mp hxD, ball_subset_ball (by norm_num) hz⟩, rfl⟩
  have hsmallU := hsmall'.trans himg₁
  refine ⟨exponent_two.symm ▸ hh₂.mono_measure (Measure.restrict_mono_set _ hsmallU),
    (normLp_restrict_mono hsmall' (hh₂.mono_measure (Measure.restrict_mono_set _ himg₁))).trans ?_⟩
  apply le_of_mul_le_mul_left _ hσ
  refine hchain.trans ((add_le_add (mul_le_mul_of_nonneg_left hflatB (by positivity))
    (mul_le_mul_of_nonneg_left hW'₁ (by positivity))).trans ?_)
  change (k ^ 2 / a ^ 2) * (Ct * (N + Ng + Nw + Nd) * (σ * X)) +
    (k ^ 2 / a ^ 2 * Dn) * (Nw * (σ * X)) ≤
    σ * (k ^ 2 * (Ct * (N + Ng + Nw + Nd) + Dn * Nw) *
      (normLp 2 μ f + normLp 2 μ DG + a⁻¹ * (normLp 2 μ G + normLp 2 μ W)))
  apply le_of_eq
  dsimp only [X]
  field_simp
  ring

end BoundaryLayers.ScaledHessian
