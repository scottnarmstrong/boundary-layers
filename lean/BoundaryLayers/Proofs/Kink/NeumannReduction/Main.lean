/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Kink.Reduction
public import BoundaryLayers.Statements.Kink.Cells
public import BoundaryLayers.Statements.Kink.Profiles
import BoundaryLayers.Proofs.Cell.PeriodicParts.Main
import BoundaryLayers.Proofs.Kink.CoefficientAndInputRegularity.CoefficientInput
import BoundaryLayers.Proofs.Kink.ProjectedGeometryAndNormalBlock.RhoNormalBlock
import BoundaryLayers.Proofs.Kink.CoordinateIntegrationAndTrig.CoordinateTrig
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! Tangential reduction of SZ16 L2313–2331 and L2363–2407. -/

open MeasureTheory Set
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers

variable {d : ℕ}

private theorem profile_basis (i : Fin d) (f : ℝ → ℝ) (x : Point d) :
    Kink.profile i f x = f (x i) • (basis (0 : Fin 1)) := by
  apply PiLp.ext
  intro k
  fin_cases k
  simp [Kink.profile, vec, basis]

private theorem sine_smooth (i : Fin d) : TorusSmooth (Kink.profile i Kink.sine) := by
  constructor
  · rw [show Kink.profile i Kink.sine = fun x => Kink.sine (x i) • basis (0 : Fin 1) from funext (profile_basis i Kink.sine)]
    unfold Kink.sine
    exact (Real.contDiff_sin.comp (contDiff_const.mul
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).contDiff)).smul contDiff_const
  · intro x z
    simp only [profile_basis, Kink.sine]
    congr 1
    change Real.sin (2 * Real.pi * (x i + (z i : ℝ))) = _
    rw [show 2 * Real.pi * (x i + (z i : ℝ)) =
      2 * Real.pi * x i + (z i : ℝ) * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi]

private theorem sine_deriv (i k : Fin d) (x : Point d) :
    derivCoord k (Kink.profile i Kink.sine) x 0 =
      if k = i then 2 * Real.pi * Kink.cosine (x i) else 0 := by
  let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i
  have hd : HasDerivAt Kink.sine (2 * Real.pi * Kink.cosine (x i)) (x i) := by
    change HasDerivAt (fun r => Real.sin (2 * Real.pi * r)) _ _
    simpa [Kink.cosine, mul_comm, Function.comp_def] using
      (Real.hasDerivAt_sin (2 * Real.pi * x i)).comp (x i)
        ((hasDerivAt_id (x i)).const_mul (2 * Real.pi))
  have h := (hd.comp_hasFDerivAt x P.hasFDerivAt).smul_const (basis (0 : Fin 1))
  have he : Kink.profile i Kink.sine = fun y => Kink.sine (P y) • basis (0 : Fin 1) :=
    funext (profile_basis i Kink.sine)
  simp only [Function.comp_def] at h
  rw [derivCoord, he, h.fderiv]
  by_cases hk : k = i
  · subst k
    simp [P, basis]
  · simp [P, basis, hk, Ne.symm hk]

private theorem inner_one (u v : Value 1) : inner ℝ u v = u 0 * v 0 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

private theorem slice_smooth {n : Point d} {v : LiftFunction d 1} (hv : LiftClass n v) :
    TorusSmooth (fun θ => v (θ, 0)) := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun θ => ?_, hv.2.1 0 le_rfl⟩
  obtain ⟨U, hU, hsub, hd⟩ := hv.1
  have hm : (θ, (0 : ℝ)) ∈ U := hsub (by simp [cylinder])
  exact (hd.contDiffAt (hU.mem_nhds hm)).comp θ (contDiffAt_id.prodMk contDiffAt_const)

private theorem sine_ibp (i k : Fin d) (W : Field d 1) (hw : TorusSmooth W) :
    Integrable (fun θ => Kink.sine (θ i) * derivCoord k W θ 0) (torus d) ∧
    Integrable (fun θ => (if k = i then 2 * Real.pi * Kink.cosine (θ i) else 0) * W θ 0)
      (torus d) ∧
    average (fun θ => Kink.sine (θ i) * derivCoord k W θ 0) =
      -average (fun θ => (if k = i then 2 * Real.pi * Kink.cosine (θ i) else 0) * W θ 0) := by
  have h := TorusInnerIBP.proof d 1 _ W (sine_smooth i) hw k
  simp only [inner_one, sine_deriv, Kink.profile, vec] at h
  exact ⟨h.2.1, h.1, by unfold average; linarith [h.2.2]⟩

private def affineCLM (j : Fin d) : Point d →L[ℝ] Value 1 :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) j).smulRight (basis 0)

private theorem affine_deriv (j : Fin d) (θ v : Point d) :
    fderiv ℝ (affine j (0 : Fin 1)) θ v 0 = v j := by
  change fderiv ℝ (affineCLM j) θ v 0 = _
  rw [(affineCLM j).hasFDerivAt.fderiv]
  simp [affineCLM, basis]

private theorem lift_datum (i j : Fin d) (hji : j ≠ i)
    {f : ℝ → ℝ} {h : ℝ} {χ : Corrector d 1} {H : Tensor d 1}
    (hc : Kink.CellProfile i f h χ H) (n : Point d)
    (ha : adjoint (Kink.isotropic (fun y : Point d => Kink.scalar (y i))) =
      Kink.isotropic (fun y : Point d => Kink.scalar (y i))) :
    neumannLiftDatum (Kink.isotropic (fun y : Point d => Kink.scalar (y i))) H χ n j 0 =
      Kink.profile i (fun r => -n j / 50 * Kink.cosine r) := by
  have hz : χ j 0 = 0 := by rw [hc.1]; simp [hji]
  funext θ
  apply PiLp.ext
  intro β
  fin_cases β
  simp only [neumannLiftDatum, ha, hz, Pi.zero_apply, add_zero, vec, Kink.profile]
  change (∑ k, n k * (H j k 0 0 -
    flux (Kink.isotropic (fun y : Point d => Kink.scalar (y i))) (affine j 0) k θ 0)) = _
  have hf (k : Fin d) :
      flux (Kink.isotropic (fun y : Point d => Kink.scalar (y i))) (affine j 0) k θ 0 =
        if k = j then Kink.scalar (θ i) else 0 := by
    simp only [flux, vec, Fin.sum_univ_one, derivCoord, affine_deriv, Kink.isotropic]
    change (∑ l, (if k = l then Kink.scalar (θ i) • (1 : Block 1) else 0) 0 0 *
      basis l j) = _
    rw [Finset.sum_eq_single k]
    · by_cases hk : k = j <;> simp [hk, basis, Ne.symm]
    · intro l _ hl
      simp [Ne.symm hl]
    · simp
  rw [Finset.sum_eq_single j]
  · rw [hf]
    simp [hc.2, hji, Kink.scalar]
    ring
  · intro k _ hk
    simp [hc.2, hf, hk, Ne.symm hk]
  · simp

private theorem mean_entry (i j : Fin d) (hji : j ≠ i) (n : Point d)
    (χ : Corrector d 1) (V : CylinderCorrector d 1)
    (g : Point d → Vec (NeumannIndex d 1))
    (hg : ∀ θ a, g θ a = if a.1 = i ∧ a.2.1 = j then Kink.sine (θ i) else 0)
    (hz : χ j 0 = 0) (hw : TorusSmooth (fun θ => V j 0 (θ, 0))) (θ : Point d) :
    neumannMeanIntegrand χ V n g j θ 0 =
      n i * Kink.sine (θ i) +
      n i * (Kink.sine (θ i) * derivCoord j (fun y => V j 0 (y, 0)) θ 0) -
      n j * (Kink.sine (θ i) * derivCoord i (fun y => V j 0 (y, 0)) θ 0) := by
  simp only [neumannMeanIntegrand, vec, Fin.sum_univ_one, hg, hz, Pi.zero_apply, add_zero]
  change (∑ k, ∑ l, (if k = i ∧ l = j then Kink.sine (θ i) else 0) *
    fderiv ℝ (fun y => affine j (0 : Fin 1) y + V j 0 (y, 0)) θ (tangent n k l) 0) = _
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp only [and_self, ite_true]
      have hd := (affineCLM j).differentiableAt (x := θ)
      have hw' := hw.1.differentiable (by simp) θ
      change DifferentiableAt ℝ (affine j (0 : Fin 1)) θ at hd
      have hadd := (hd.hasFDerivAt.add hw'.hasFDerivAt).fderiv
      change fderiv ℝ (fun y => affine j (0 : Fin 1) y + V j 0 (y, 0)) θ = _ at hadd
      rw [hadd,
        add_apply, PiLp.add_apply, affine_deriv]
      simp only [tangent, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, map_sub, map_smul,
        derivCoord]
      have hjj : basis j j = 1 := by simp [basis]
      have hij : basis i j = 0 := by simp [basis, hji]
      rw [hjj, hij]
      ring
    · intro l _ hl
      simp [hl]
    · simp
  · intro k _ hk
    simp [hk]
  · simp

private theorem mean_average (i j : Fin d) (hji : j ≠ i) (n : Point d)
    (χ : Corrector d 1) (V : CylinderCorrector d 1)
    (g : Point d → Vec (NeumannIndex d 1))
    (hg : ∀ θ a, g θ a = if a.1 = i ∧ a.2.1 = j then Kink.sine (θ i) else 0)
    (hz : χ j 0 = 0) (hw : TorusSmooth (fun θ => V j 0 (θ, 0)))
    (hsi : Integrable (fun θ : Point d => Kink.sine (θ i)) (torus d))
    (hsa : average (fun θ : Point d => Kink.sine (θ i)) = 0) :
    Integrable (fun θ => Kink.cosine (θ i) * V j 0 (θ, 0) 0) (torus d) ∧
    average (neumannMeanIntegrand χ V n g j) 0 =
      2 * Real.pi * n j * average (fun θ => Kink.cosine (θ i) * V j 0 (θ, 0) 0) := by
  let W : Field d 1 := fun θ => V j 0 (θ, 0)
  have hi := sine_ibp i i W hw
  have hj := sine_ibp i j W hw
  simp only [ite_true] at hi
  simp only [hji, ite_false, zero_mul, average, integral_zero, neg_zero] at hj
  have hcos : Integrable (fun θ => Kink.cosine (θ i) * W θ 0) (torus d) := by
    convert hi.2.1.const_mul (2 * Real.pi)⁻¹ using 1
    funext θ
    field_simp [Real.pi_ne_zero]
  refine ⟨hcos, ?_⟩
  have he := funext (mean_entry i j hji n χ V g hg hz hw)
  have hInt : Integrable (neumannMeanIntegrand χ V n g j) (torus d) := by
    apply Integrable.of_eval_piLp
    intro β
    fin_cases β
    change Integrable (fun x => neumannMeanIntegrand χ V n g j x 0) (torus d)
    rw [he]
    exact ((hsi.const_mul (n i)).add (hj.1.const_mul (n i))).sub (hi.1.const_mul (n j))
  have hp := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integral_comp_comm hInt
  change (∫ θ, neumannMeanIntegrand χ V n g j θ 0 ∂torus d) =
    average (neumannMeanIntegrand χ V n g j) 0 at hp
  rw [← hp, he]
  have hs := integral_sub ((hsi.const_mul (n i)).add (hj.1.const_mul (n i)))
    (hi.1.const_mul (n j))
  simp only [Pi.add_apply] at hs
  have hAdd := integral_add (hsi.const_mul (n i)) (hj.1.const_mul (n i))
  change (∫ θ, n i * Kink.sine (θ i) +
      n i * (Kink.sine (θ i) * derivCoord j W θ 0) -
      n j * (Kink.sine (θ i) * derivCoord i W θ 0) ∂torus d) = _
  rw [hs, hAdd]
  simp only [integral_const_mul]
  unfold average at hsa hi ⊢
  rw [hsa, hj.2.2, hi.2.2]
  have hc : (fun θ => (2 * Real.pi * Kink.cosine (θ i)) * W θ 0) =
      fun θ => (2 * Real.pi) * (Kink.cosine (θ i) * W θ 0) := by
    funext θ
    ring
  rw [hc, integral_const_mul]
  ring

private theorem prefactor_entry (i : Fin d) (n : Point d)
    {f : ℝ → ℝ} {h : ℝ} {χ : Corrector d 1} {H : Tensor d 1}
    (hc : Kink.CellProfile i f h χ H)
    (hb : (normalBlock H n)⁻¹ 0 0 = (h * (n i)^2 + Kink.rho i n ^ 2)⁻¹) :
    neumannPrefactor H n i 0 0 = h * n i / (h * (n i)^2 + Kink.rho i n ^ 2) := by
  unfold neumannPrefactor
  rw [Matrix.mul_apply, Fin.sum_univ_one, hb, Matrix.sum_apply]
  have he : (∑ k, (n k • H i k) 0 0) = n i * h := by
    rw [Finset.sum_eq_single i]
    · simp [hc.2]
    · intro k _ hk
      simp [hc.2, Ne.symm hk]
    · simp
  rw [he, div_eq_mul_inv, mul_comm (n i) h]

/-- Scalar single-entry reduction with the primal prefactor of SZ16 L2400–2407. -/
public theorem KinkNeumannReduction.of_inputs
    (hCoefficient : KinkCoefficient.Stmt) (hNormal : KinkNormalBlock.Stmt)
    (hCoordinate : KinkCoordinateAverage.Stmt) (hTrig : KinkTrigAverage.Stmt) :
    KinkNeumannReduction.Stmt := by
  intro d i j hji f h χ H hp hc A n V hV g hg
  have ha : adjoint A = A := (hCoefficient.2.2.2 i).2.2
  have hl := (hV.2 j 0).1
  have hd := lift_datum i j hji hc n ha
  rw [ha, hd] at hl
  have hw := slice_smooth hl.1
  have hz : χ j 0 = 0 := by rw [hc.1]; simp [hji]
  have hsi := (hCoordinate i Kink.sine (by
    unfold Kink.sine
    exact Real.continuous_sin.comp (continuous_const.mul continuous_id))).1
  have hm := mean_average i j hji n χ V g hg hz hw hsi (hTrig i).1
  refine ⟨hl, hm.1, ?_⟩
  have hb := prefactor_entry i n hc (hNormal i f h χ H hp hc n hV.1.1).2.1
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, hb, hm.2]

/-- The scalar Neumann reduction with the primal prefactor. -/
public theorem KinkNeumannReduction.proof : KinkNeumannReduction.Stmt :=
  KinkNeumannReduction.of_inputs KinkCoefficient.proof KinkNormalBlock.proof
    KinkCoordinateAverage.proof KinkTrigAverage.proof

end BoundaryLayers
