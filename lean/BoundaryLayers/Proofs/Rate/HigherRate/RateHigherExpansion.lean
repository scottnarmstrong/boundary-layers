/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Rate.HigherExpansion
public import BoundaryLayers.Statements.Rate.HigherResidual
public import BoundaryLayers.Statements.Rate.Convergence
public import BoundaryLayers.Statements.Rate.Problems
public import BoundaryLayers.Statements.Data.Formula
public import BoundaryLayers.Statements.Data.Surface
public import BoundaryLayers.Statements.Data.Regularity
import BoundaryLayers.Proofs.Rate.HigherRate.RateHigherLimit
import BoundaryLayers.Proofs.Rate.HigherRate.RateHigherPrimitiveData
import BoundaryLayers.Proofs.Rate.WeakNeumann.Main
import BoundaryLayers.Proofs.Cell.HigherCells.HigherCells
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Assembly of the higher Neumann rate, SZ16 L3483–3506, L3734–3783. -/

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers
namespace HigherRateAux

variable {d m : ℕ}

private theorem exponentTwo : exponent 2 = 2 := by norm_num [exponent]

private theorem normWMono (Ω : Domain d) (u : Field d m) :
    smoothWInfty Ω 2 u ≤ smoothWInfty Ω 3 u :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by decide))
    (fun _ _ _ => lpNorm_nonneg)

private theorem zeroDatumSmooth : SmoothDatum (0 : BoundaryInput d (Fin m)) :=
  ⟨contDiff_const, fun _ _ _ => rfl⟩

private theorem zeroDatumBound (Ω : Domain d) (k : ℕ) :
    RateDatumBound Ω k (0 : BoundaryInput d (Fin m)) 0 := by
  refine ⟨le_rfl, fun x hx θ => ?_⟩
  constructor
  · simp
  · intro j _
    simp [iteratedFDeriv_fun_zero]

private theorem zeroCentered (Ω : Domain d) :
    centeredAverageLoad Ω (0 : BoundaryInput d (Fin m)) = 0 := by
  ext x α
  simp [centeredAverageLoad, centerSurface, surfaceMean, averageFlux, average]

private theorem zeroOscCentered (Ω : Domain d) (ε : ℝ) :
    centeredOscillatingLoad Ω (0 : BoundaryInput d (Fin m)) ε = 0 := by
  ext x α
  simp [centeredOscillatingLoad, centerSurface, surfaceMean, diagonalDatum]

private theorem primitiveFluxEq {Ω : Domain d} {Φ : FluxPotential d m}
    {u v : Field d m} {U : Set (Point d)} (hU : IsOpen U)
    (hsub : closure Ω.interior ⊆ U) (heq : EqOn v u U) (ε : ℝ) :
    EqOn (oscillatingFlux Ω (rateHigherPrimitive Φ v) 0 ε)
      (oscillatingFlux Ω (rateHigherPrimitive Φ u) 0 ε) (boundary Ω) := by
  have hdi : EqOn (diagonalDatum (rateHigherPrimitive Φ v) ε)
      (diagonalDatum (rateHigherPrimitive Φ u) ε) U := by
    intro x hx
    have hev : v =ᶠ[𝓝 x] u := Filter.mem_of_superset (hU.mem_nhds hx) heq
    simp only [diagonalDatum, rateHigherPrimitive, derivCoord, hev.fderiv_eq (𝕜 := ℝ)]
  intro x hx
  have hev : diagonalDatum (rateHigherPrimitive Φ v) ε =ᶠ[𝓝 x]
      diagonalDatum (rateHigherPrimitive Φ u) ε :=
    Filter.mem_of_superset (hU.mem_nhds (hsub (frontier_subset_closure hx))) hdi
  simp only [oscillatingFlux, TangentialDatum, hev.fderiv_eq (𝕜 := ℝ)]

private theorem thirdIntegrable {A : Coeff d m} {H : Tensor d m}
    {χ χstar : Corrector d m} {Φ : FluxPotential d m} {ψ : SecondCorrector d m}
    (hA : SmoothCoefficients A) (hcell : HasCells A χ χstar H)
    (hΦ : HasFluxPotential A H χ Φ) (hψ : HasSecondCorrectors A H χ ψ) :
    ∀ k i l α β, Integrable (thirdOrderIntegrand A χ Φ ψ k i l α β) (torus d) := by
  have hh := hcell.2.2.2.2.2.2.1
  rw [hh] at hΦ hψ
  intro k i l α β
  have h := ((CellThirdFlux.proof d m A χ Φ ψ hA hcell.1 hΦ hψ k l β).1 i).2.1
  exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) α).integrable_comp h

private theorem supC1Bound {ι : Type} [Fintype ι] {Ω : Domain d} {g : BoundaryInput d ι}
    {B : ℝ} (hb : RateDatumBound Ω 0 g B) (hs : HasBoundaryC1Sizes Ω g)
    (_hSup : BddAbove (c1Size Ω g '' cell d)) :
    supC1 Ω g ≤ (1 + 2 * (Fintype.card (ι × Fin d) : ℝ)) * B := by
  have hcell : (cell d).Nonempty := ⟨0, fun i => by norm_num⟩
  apply csSup_le (hcell.image _)
  rintro _ ⟨θ, hθ, rfl⟩
  have hval : sSup (boundaryValues Ω g θ) ≤ B := by
    apply csSup_le (hs.1.image _)
    rintro _ ⟨x, hx, rfl⟩
    simpa only [norm_iteratedFDeriv_zero] using (hb.2 x hx θ).2 0 le_rfl
  have hder : sSup (boundaryDerivativeValues Ω g θ) ≤
      2 * (Fintype.card (ι × Fin d) : ℝ) * B := by
    apply csSup_le (hs.1.image _)
    rintro _ ⟨x, hx, rfl⟩
    have hn : ‖Ω.normal x‖ = 1 := by
      obtain ⟨_, _, _, h⟩ := Ω.definingFunction
      exact (h x hx).2.1
    have hp (i : Fin d) : ‖project (Ω.normal x) (basis i)‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, hn, mul_one, basis_norm]
      have h := norm_inner_le_norm (𝕜 := ℝ) (Ω.normal x) (basis i)
      rw [hn, basis_norm, one_mul] at h
      linarith
    let w := vec (fun (b : ι × Fin d) =>
      (fderiv ℝ (fun z => g (z, θ)) x (project (Ω.normal x) (basis b.2))) b.1)
    have hw : ‖w‖ ≤ ∑ b, ‖w b‖ := by
      classical
      have e : w = ∑ b, EuclideanSpace.single b (w b) := by
        apply PiLp.ext
        intro b
        simp [WithLp.ofLp_sum, Finset.sum_apply, EuclideanSpace.single]
      calc
        ‖w‖ = ‖∑ b, EuclideanSpace.single b (w b)‖ := congrArg norm e
        _ ≤ ∑ b, ‖EuclideanSpace.single b (w b)‖ := norm_sum_le _ _
        _ = _ := by simp [EuclideanSpace.single, PiLp.norm_single]
    refine hw.trans ?_
    calc
      _ ≤ ∑ _b : ι × Fin d, B * 2 := by
        refine Finset.sum_le_sum fun b _ => ?_
        change ‖(fderiv ℝ (fun z => g (z, θ)) x (project (Ω.normal x) (basis b.2))) b.1‖ ≤ _
        refine (coord_norm_le (fderiv ℝ (fun z => g (z, θ)) x (project (Ω.normal x) (basis b.2))) b.1).trans ?_
        exact ((fderiv ℝ (fun z => g (z, θ)) x).le_opNorm _).trans
          (mul_le_mul (hb.2 x hx θ).1 (hp b.2) (norm_nonneg _) hb.1)
      _ = _ := by simp [nsmul_eq_mul]; ring
  unfold c1Size
  nlinarith

private theorem lowerLp {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (Point d)} [IsFiniteMeasure μ] {u : Point d → E} {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hu : MemLp u (exponent q) μ) :
    LpBound p μ u (normLp q μ u *
      (μ univ).toReal ^ (1 / p - 1 / q)) := by
  have hle : exponent p ≤ exponent q := ENNReal.ofReal_le_ofReal hpq
  have ht : μ univ ^ (1 / p - 1 / q) ≠ ⊤ := by
    apply (ENNReal.rpow_lt_top_of_nonneg ?_ (measure_ne_top μ univ)).ne
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hp hpq)
  refine ⟨hu.mono_exponent hle, ?_⟩
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hle hu.aestronglyMeasurable
  rw [show (exponent p).toReal = p by simp [exponent, hp.le],
    show (exponent q).toReal = q by simp [exponent, hp.le.trans hpq]] at h
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top hu.eLpNorm_ne_top ht) h).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_rpow]; rfl)

private theorem dataGradientAll {Ω : Domain d} {gbar : Point d → Vec (NeumannIndex d m)}
    {B : ℝ} (hd : 3 ≤ d) (h : BoundaryWOneBound Ω (d : ℝ) gbar B) :
    ∃ D, TangentialGradient Ω gbar D ∧ BoundaryWOneBound Ω 2 gbar
      ((surface Ω univ).toReal ^ (1 / 2 - 1 / (d : ℝ)) * B) ∧
      ∀ q ∈ Ioo (1 : ℝ) ((d : ℝ) - 1),
        LpBound q (surface Ω) D ((surface Ω univ).toReal ^ (1 / q - 1 / (d : ℝ)) * B) := by
  let := finiteSurface Ω (by omega)
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨hg, D, hD, hDp, hb⟩ := h
  have hg₂ := lowerLp (p := 2) (by norm_num) (by linarith : (2 : ℝ) ≤ d) hg
  have hD₂ := lowerLp (p := 2) (by norm_num) (by linarith : (2 : ℝ) ≤ d) hDp
  refine ⟨D, hD, ⟨hg₂.1, D, hD, hD₂.1, ?_⟩, fun q hq => ?_⟩
  · exact (add_le_add hg₂.2 hD₂.2).trans (by
      rw [← add_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg ENNReal.toReal_nonneg _))
  · have hqD := lowerLp (p := q) (by linarith [hq.1]) (by linarith [hq.2]) hDp
    refine ⟨hqD.1, hqD.2.trans ?_⟩
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_left lpNorm_nonneg) hb)
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)

private theorem lpAdd {Ω : Domain d} {v w : Field d m} {B C : ℝ}
    (hv : LpBound 2 (bulk Ω) v B) (hw : LpBound 2 (bulk Ω) w C) :
    LpBound 2 (bulk Ω) (v + w) (B + C) :=
  ⟨hv.1.add hw.1, (lpNorm_add_le hv.1 (by rw [exponentTwo]; norm_num)).trans
    (add_le_add hv.2 hw.2)⟩

private theorem lpScale {Ω : Domain d} {v : Field d m} {B a : ℝ}
    (hv : LpBound 2 (bulk Ω) v B) (ha : 0 ≤ a) :
    LpBound 2 (bulk Ω) (a • v) (a * B) := by
  refine ⟨hv.1.const_smul a, ?_⟩
  unfold normLp
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left hv.2 ha

private theorem lpCongr {Ω : Domain d} {v w : Field d m} {B : ℝ}
    (hv : LpBound 2 (bulk Ω) v B) (he : v =ᵐ[bulk Ω] w) :
    LpBound 2 (bulk Ω) w B :=
  ⟨(memLp_congr_ae he).mp hv.1, (congrArg ENNReal.toReal (eLpNorm_congr_ae he.symm)).trans_le hv.2⟩

private theorem meanError {Ω : Domain d} {z u v : Field d m}
    (hz : Integrable z (bulk Ω)) (hu : Integrable u (bulk Ω))
    (hv : Integrable v (bulk Ω)) (hu0 : ∫ x, u x ∂bulk Ω = 0)
    (hv0 : ∫ x, v x ∂bulk Ω = 0) :
    volumeMean Ω.interior (u - v - z) = -volumeMean Ω.interior z := by
  unfold volumeMean
  change (volume Ω.interior).toReal⁻¹ • (∫ x, (u - v - z) x ∂bulk Ω) = _
  have e : (∫ x, (u - v - z) x ∂bulk Ω) = -(∫ x, z x ∂bulk Ω) := by
    rw [integral_sub' (hu.sub hv) hz, integral_sub' hu hv, hu0, hv0, sub_zero, zero_sub]
  rw [e, smul_neg]
  rfl

private theorem constBound (Ω : Domain d) (a : Value m) {B : ℝ}
    (h : ‖a‖ ≤ B) :
    LpBound 2 (bulk Ω) (fun _ => a) (B * (bulk Ω univ).toReal ^ (1 / 2 : ℝ)) := by
  let := finiteBulk Ω
  refine ⟨memLp_const _, ?_⟩
  unfold normLp
  rw [exponentTwo, lpNorm_const' (by norm_num) (by simp)]
  have hpow : 0 ≤ (bulk Ω univ).toReal ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg ENNReal.toReal_nonneg _
  simpa [Measure.real, mul_comm] using mul_le_mul_of_nonneg_right h hpow


private theorem rateSum {Ω : Domain d} {u u₀ v₁ v₂ v₁ε v₂ε v₃ v₄ : Field d m}
    {χ : Corrector d m} {ψ : SecondCorrector d m} {ε σ B₁ B₂ B₃ B₄ B₅ : ℝ}
    (hε : ε ∈ Ioc (0 : ℝ) 1) (hσ : σ ∈ Ioo (0 : ℝ) (1 / 2))
    (h₁ : LpBound 2 (bulk Ω) (v₁ε - v₁) (B₁ * ε ^ (1 / 2 - σ) * smoothWInfty Ω 2 u₀))
    (h₂ : LpBound 2 (bulk Ω) (v₂ε - v₂) (B₂ * Real.sqrt ε * smoothWInfty Ω 3 u₀))
    (h₃ : LpBound 2 (bulk Ω) v₃ (B₃ * ε ^ (3 / 2 : ℝ) * smoothWInfty Ω 3 u₀))
    (h₄ : LpBound 2 (bulk Ω) v₄ (B₄ * ε ^ 2 * smoothWInfty Ω 3 u₀))
    (hB : 0 ≤ B₅)
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃) (hB₄ : 0 ≤ B₄)
    (hu : Integrable u (bulk Ω)) (hu₀ : Integrable u₀ (bulk Ω))
    (hu0 : ∫ x, u x ∂bulk Ω = 0) (hu₀0 : ∫ x, u₀ x ∂bulk Ω = 0)
    (hz : Integrable (ε • firstOrderTerm χ ε u₀ + ε ^ 2 • rateSecondOrderTerm ψ ε u₀) (bulk Ω))
    (hm : ‖volumeMean Ω.interior
      (ε • firstOrderTerm χ ε u₀ + ε ^ 2 • rateSecondOrderTerm ψ ε u₀)‖ ≤
        B₅ * ε ^ 2 * smoothWInfty Ω 2 u₀)
    (hs : LpBound 2 (bulk Ω) (ε ^ 2 • rateSecondOrderTerm ψ ε u₀)
      (B₅ * ε ^ 2 * smoothWInfty Ω 2 u₀))
    (he : EqOn (fun x => u x - u₀ x - ε • firstOrderTerm χ ε u₀ x -
      ε ^ 2 • rateSecondOrderTerm ψ ε u₀ x -
      volumeMean Ω.interior (fun y => u y - u₀ y - ε • firstOrderTerm χ ε u₀ y -
        ε ^ 2 • rateSecondOrderTerm ψ ε u₀ y))
      (ε • v₁ε + ε • v₂ε + v₃ + v₄) (closure Ω.interior)) :
    LpBound 2 (bulk Ω) (fun x => u x - u₀ x - ε • firstOrderTerm χ ε u₀ x -
      ε • (v₁ + v₂) x)
      ((B₁ + B₂ + B₃ + B₄ + B₅ + B₅ * (bulk Ω univ).toReal ^ (1 / 2 : ℝ)) *
        ε ^ (3 / 2 - σ) * smoothWInfty Ω 3 u₀) := by
  let z := ε • firstOrderTerm χ ε u₀ + ε ^ 2 • rateSecondOrderTerm ψ ε u₀
  let w := fun x => u x - u₀ x - ε • firstOrderTerm χ ε u₀ x -
      ε ^ 2 • rateSecondOrderTerm ψ ε u₀ x
  have hw : w = u - u₀ - z := by
    funext x
    simp only [w, z, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
    abel
  have hm₀ : ‖volumeMean Ω.interior w‖ ≤ B₅ * ε ^ 2 * smoothWInfty Ω 2 u₀ := by
    rw [hw, meanError hz hu hu₀ hu0 hu₀0, norm_neg]
    exact hm
  have hmean := constBound Ω (volumeMean Ω.interior w) hm₀
  have hsum := lpAdd (lpAdd (lpAdd (lpAdd (lpAdd (lpScale h₁ hε.1.le)
    (lpScale h₂ hε.1.le)) h₃) h₄) hs) hmean
  have ho : IsOpen Ω.interior := by
    obtain ⟨ρ, hρ, he, _⟩ := Ω.definingFunction
    rw [he]
    exact isOpen_lt hρ.continuous continuous_const
  have hEq : (ε • (v₁ε - v₁) + ε • (v₂ε - v₂) + v₃ + v₄ +
      ε ^ 2 • rateSecondOrderTerm ψ ε u₀ + (fun _ => volumeMean Ω.interior w)) =ᵐ[bulk Ω]
      (fun x => u x - u₀ x - ε • firstOrderTerm χ ε u₀ x -
        ε • (v₁ + v₂) x) := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    have ee := he (subset_closure hx)
    change w x - volumeMean Ω.interior w = _ at ee
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply] at ee ⊢
    rw [smul_sub, smul_sub, smul_add]
    calc
      _ = (ε • v₁ε x + ε • v₂ε x + v₃ x + v₄ x) -
          ε • v₁ x - ε • v₂ x + ε ^ 2 • rateSecondOrderTerm ψ ε u₀ x +
          volumeMean Ω.interior w := by abel
      _ = _ := by rw [← ee]; unfold w; abel
  have hh := lpCongr hsum hEq
  refine ⟨hh.1, hh.2.trans ?_⟩
  have hpow₁ : ε * ε ^ (1 / 2 - σ) = ε ^ (3 / 2 - σ) := by
    calc
      _ = ε ^ (1 : ℝ) * ε ^ (1 / 2 - σ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hε.1]; congr 1; ring
  have hpow₂ : ε * Real.sqrt ε = ε ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    calc
      _ = ε ^ (1 : ℝ) * ε ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hε.1]; norm_num
  have hpow₃ : ε ^ (3 / 2 : ℝ) ≤ ε ^ (3 / 2 - σ) :=
    Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2 (by linarith [hσ.1])
  have hpow₄ : ε ^ 2 ≤ ε ^ (3 / 2 - σ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2 (by norm_num; linarith [hσ.1])
  have hW := normWMono Ω u₀
  have hW₂ := smoothW_nonneg Ω 2 u₀
  have hW₃ := smoothW_nonneg Ω 3 u₀
  have hP : 0 ≤ ε ^ (3 / 2 - σ) := Real.rpow_nonneg hε.1.le _
  have hV : 0 ≤ (bulk Ω univ).toReal ^ (1 / 2 : ℝ) := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hA₁ : ε * (B₁ * ε ^ (1 / 2 - σ) * smoothWInfty Ω 2 u₀) ≤
      B₁ * ε ^ (3 / 2 - σ) * smoothWInfty Ω 3 u₀ := by
    calc
      _ = B₁ * (ε * ε ^ (1 / 2 - σ)) * smoothWInfty Ω 2 u₀ := by ring
      _ ≤ _ := by rw [hpow₁]; exact mul_le_mul_of_nonneg_left hW (mul_nonneg hB₁ hP)
  have hA₂ : ε * (B₂ * Real.sqrt ε * smoothWInfty Ω 3 u₀) ≤
      B₂ * ε ^ (3 / 2 - σ) * smoothWInfty Ω 3 u₀ := by
    calc
      _ = B₂ * (ε * Real.sqrt ε) * smoothWInfty Ω 3 u₀ := by ring
      _ ≤ _ := by rw [hpow₂]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow₃ hB₂) hW₃
  have hA₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow₃ hB₃) hW₃
  have hA₄ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow₄ hB₄) hW₃
  have hA₅ := mul_le_mul (mul_le_mul_of_nonneg_left hpow₄ hB) hW hW₂ (mul_nonneg hB hP)
  have hA₆ := mul_le_mul_of_nonneg_right hA₅ hV
  calc
    _ ≤ B₁ * ε ^ (3 / 2 - σ) * smoothWInfty Ω 3 u₀ +
      B₂ * ε ^ (3 / 2 - σ) * smoothWInfty Ω 3 u₀ +
      B₃ * ε ^ (3 / 2 - σ) * smoothWInfty Ω 3 u₀ +
      B₄ * ε ^ (3 / 2 - σ) * smoothWInfty Ω 3 u₀ +
      B₅ * ε ^ (3 / 2 - σ) * smoothWInfty Ω 3 u₀ +
      (B₅ * ε ^ (3 / 2 - σ) * smoothWInfty Ω 3 u₀) * (bulk Ω univ).toReal ^ (1 / 2 : ℝ) :=
        add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hA₁ hA₂) hA₃) hA₄) hA₅) hA₆
    _ = _ := by ring

end HigherRateAux

open HigherRateAux in
/-- SZ16 Theorem 9.1, L3483–3506 and L3734–3783, using the four normalized components. -/
public theorem RateHigherExpansion.of_inputs
    (hRate : RateNeumannL2.Stmt) (hSplit : RateHigherSplit.Stmt)
    (hMean : RateHigherMean.Stmt) (hFixed : RateHigherFixedFlux.Stmt)
    (hOsc : RateHigherOscFluxError.Stmt) (hLast : RateHigherLastFluxError.Stmt)
    (hExists : DataExists.Stmt) (hSizes : DataInputSizes.Stmt)
    (hSob : DataQuantitativeSobolev.Stmt) (hCoeff : RateCoefficientFinite.Stmt)
    (hClass : RateClassicalNeumann.Stmt) (hLoads : RateCenteredLoads.Stmt) :
    RateHigherExpansion.Stmt := by
  classical
  intro d m Ω A H ell χ χstar Φ ψ Ψ hd hm hEll hA hCells hΦ hψ hΨ
  have hd₂ : 2 ≤ d := by omega
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨b, hb, hPrim⟩ := RateHigherPrimitiveData.proof Ω A H χ Φ hd hΦ
  obtain ⟨M, hM, hMean'⟩ := hMean Ω A H χ ψ hd hCells.1 hψ
  obtain ⟨F₀, hF₀, hFixed'⟩ := hFixed Ω A H ell χ χstar Φ ψ hd hEll hA hCells hΦ hψ
  obtain ⟨O, hO, hOsc'⟩ := hOsc Ω A H ell χ Φ ψ Ψ hd hEll hA hCells.1 hΦ hψ hΨ
  obtain ⟨L, hL, hLast'⟩ := hLast Ω A H ell χ ψ hd hEll hA hψ
  obtain ⟨K₀, hK₀, hLimit⟩ := RateHigherLimit.proof Ω A H χ Φ ψ hd
    (fun k l β y _ => ((hψ k l β).1.differentiable (by simp)) y)
    (thirdIntegrable hA hCells hΦ hψ)
  obtain ⟨k, _, hk⟩ := hSob d d hd₂ (by linarith)
  obtain ⟨Mc, _, hMc⟩ := hCoeff A k hA
  obtain ⟨S, hS, hSob'⟩ := (hk m hm).2 Ω ell Mc
  obtain ⟨ellH, _, hEllH, _⟩ := hCells.2.2.2.2.2.2.2.2
  have hr : ∀ σ : {σ : ℝ // 0 < σ}, ∃ j : ℕ, ∃ C > 0,
      ∀ g₀ g B₀ B gbar, SmoothDatum g₀ → SmoothDatum g →
        RateDatumBound Ω j g₀ B₀ → RateDatumBound Ω j g B →
        NeumannData Ω A H χstar g gbar →
        ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ u v,
          ClassicalNeumann Ω (oscillating A ε) 0
            (oscillatingFlux Ω g (centeredOscillatingLoad Ω g₀ ε) ε) u →
          WeakNeumann Ω H 0 (neumannBoundary Ω (centeredAverageLoad Ω g₀) gbar) v →
          LpBound 2 (bulk Ω) (u - v) (C * ε ^ (lowDimensionalBase d - (σ : ℝ)) * (B₀ + B)) :=
    fun σ => hRate Ω A H ell χ χstar hd₂ hm hEll hA hCells σ σ.2
  choose j R hR hrate using hr
  let C (σ : ℝ) := if h : 0 < σ then
    R ⟨σ, h⟩ * b (j ⟨σ, h⟩) + F₀ + O + L + M + M * (bulk Ω univ).toReal ^ (1 / 2 : ℝ)
    else 1
  let T := S * ((1 + 2 * (Fintype.card (NeumannIndex d m × Fin d) : ℝ)) * b 0)
  let K (q : ℝ) := K₀ q * ((surface Ω univ).toReal ^ (1 / q - 1 / (d : ℝ)) * T + 1)
  have hT : 0 ≤ T := by
    have hb₀ := hb 0
    dsimp [T]
    positivity
  refine ⟨C, K, fun σ hσ => ?_, fun q hq => ?_, ?_⟩
  · dsimp [C]
    rw [dite_eq_left hσ.1]
    have hrσ := hR ⟨σ, hσ.1⟩
    have hbσ := hb (j ⟨σ, hσ.1⟩)
    positivity
  · exact mul_pos (hK₀ q hq) (by positivity)
  intro F g u₀ hu₀
  obtain ⟨v, hv, ⟨U, hU, hsub, heq⟩, hg, hbound⟩ := hPrim u₀ hu₀.1
  let datum := rateHigherPrimitive Φ v
  obtain ⟨gbar, hbar⟩ := (hExists d m hd₂ hm Ω ell A χ χstar H hEll hA hCells).2 datum hg
  obtain ⟨hsizes, hsup, _, _, _, _, hrms⟩ := hSizes Ω hd₂ datum hg
  have hsize : rmsC1 Ω datum ≤
      (1 + 2 * (Fintype.card (NeumannIndex d m × Fin d) : ℝ)) * (b 0 * smoothWInfty Ω 2 u₀) :=
    hrms.trans (supC1Bound (hbound 0) hsizes hsup)
  obtain ⟨_, _, hSobBound⟩ := hSob' A datum χ χstar H gbar hEll hA hMc hg hCells hbar
  have hSobB : BoundaryWOneBound Ω d gbar (T * smoothWInfty Ω 2 u₀) := by
    obtain ⟨hgLp, D, hD, hDLp, hnorm⟩ := hSobBound
    refine ⟨hgLp, D, hD, hDLp, hnorm.trans ?_⟩
    exact (mul_le_mul_of_nonneg_left hsize hS.le).trans_eq (by dsimp [T]; ring)
  obtain ⟨D, hD, hD₂, hDq⟩ := dataGradientAll hd hSobB
  obtain ⟨v₁, hv₁⟩ := RateWeakNeumannSolve.proof Ω H ellH hd₂ hEllH 0 0 gbar _
    MemLp.zero MemLp.zero (by simp [NeumannCompatibility]) hD₂
  obtain ⟨_, _, v₂, hv₂, hv₂ε⟩ := hFixed' u₀ hu₀.1
  obtain ⟨hInt, hgstar, hvbl⟩ := hLimit u₀ v₁ v₂ gbar D hu₀.1 hD hv₁ hv₂
  let G := rateHigherMeanFlux A χ Φ ψ u₀
  refine ⟨rateHigherGstar Ω G D, v₁ + v₂, ?_, hInt, hvbl, ?_⟩
  · intro q hq
    have hh := hgstar q hq (hDq q hq).1
    refine ⟨hh.1, hh.2.trans ?_⟩
    calc
      _ ≤ K₀ q * ((surface Ω univ).toReal ^ (1 / q - 1 / (d : ℝ)) *
        (T * smoothWInfty Ω 2 u₀) + smoothWInfty Ω 2 u₀) :=
        mul_le_mul_of_nonneg_left (add_le_add (hDq q hq).2 (le_refl (smoothWInfty Ω 2 u₀))) (hK₀ q hq).le
      _ = _ := by dsimp [K]; ring
  refine ⟨fun r _ => smoothJetBulkTop hu₀.1 r, fun σ hσ ε hε u hu => ?_⟩
  have hε' : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε.1, hε.2.le⟩
  obtain ⟨_, _, hloads⟩ := hLoads (m := m) Ω hd₂
  obtain ⟨_, _, _, _, hloadε⟩ := hloads 0 datum zeroDatumSmooth hg
  obtain ⟨_, _, _, hsm, hcompat, _, _, _⟩ := hloadε ε hε.1
  rw [zeroOscCentered] at hsm hcompat
  have hAε : Elliptic ell (oscillating A ε) := ⟨hEll.1, fun x => hEll.2 (ε⁻¹ • x)⟩
  have hsAε : SmoothCoeffNear (closure Ω.interior) (oscillating A ε) := by
    intro i j α β
    refine ⟨univ, isOpen_univ, subset_univ _, ?_⟩
    have hh : ContDiff ℝ ∞ (fun x : Point d => ε⁻¹ • x) := contDiff_id.const_smul ε⁻¹
    exact ((hA.2 i j α β).comp hh).contDiffOn
  obtain ⟨v₁ε, hv₁ε, _⟩ := hClass Ω (oscillating A ε) ell 0
    (oscillatingFlux Ω datum 0 ε) hd₂ hAε hsAε
    ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩ hsm hcompat
  have hv₁ε' : ClassicalNeumann Ω (oscillating A ε) 0
      (oscillatingFlux Ω (rateHigherPrimitive Φ u₀) 0 ε) v₁ε :=
    ⟨hv₁ε.1, hv₁ε.2.1, fun x hx => (hv₁ε.2.2.1 x hx).trans
      (primitiveFluxEq hU hsub heq ε hx), hv₁ε.2.2.2⟩
  obtain ⟨v₂ε, hv₂ε', h₂⟩ := hv₂ε ε hε'
  obtain ⟨v₃, v₄, hv₃, hv₄, hsplit⟩ :=
    hSplit Ω A H ell χ Φ ψ hd hEll hA hCells.1 hΦ hψ ε F g u u₀ v₁ε v₂ε
      hε' hu hu₀ hv₁ε' hv₂ε'
  have h₁ := hrate ⟨σ, hσ.1⟩ 0 datum 0 (b (j ⟨σ, hσ.1⟩) * smoothWInfty Ω 2 u₀)
    gbar zeroDatumSmooth hg (zeroDatumBound Ω _) (hbound _) hbar ε hε' v₁ε v₁
    (by rw [zeroOscCentered]; exact hv₁ε) (by rw [zeroCentered]; exact hv₁)
  have hdne : d ≠ 2 := by omega
  simp only [zero_add, lowDimensionalBase, ite_eq_right hdne] at h₁
  have h₁' : LpBound 2 (bulk Ω) (v₁ε - v₁)
      ((R ⟨σ, hσ.1⟩ * b (j ⟨σ, hσ.1⟩)) * ε ^ (1 / 2 - σ) * smoothWInfty Ω 2 u₀) :=
    ⟨h₁.1, h₁.2.trans_eq (by ring)⟩
  obtain ⟨hz, hmean, hsecond⟩ := hMean' u₀ ε hu₀.1 hε'
  have hh := rateSum hε' hσ h₁' h₂ (hOsc' u₀ v₃ ε hu₀.1 hε' hv₃)
    (hLast' u₀ v₄ ε hu₀.1 hε' hv₄) hM.le
    (mul_nonneg (hR ⟨σ, hσ.1⟩).le (hb _).le) hF₀.le hO.le hL.le
    hu.2.2.2.1 hu₀.2.2.2.1 hu.2.2.2.2 hu₀.2.2.2.2 hz hmean hsecond hsplit
  simpa only [C, dite_eq_left hσ.1] using hh

end BoundaryLayers
