/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Rate.FirstOrderRate.RateDirichletL2
public import BoundaryLayers.Statements.Data.Formula
public import BoundaryLayers.Statements.Lip.Boundary
import BoundaryLayers.Proofs.Cell.CellColumns.CellColumns
import BoundaryLayers.Proofs.Dio.BoundaryCoverAndCutoffs.Main
import BoundaryLayers.Proofs.Dio.CertificateAndArithmeticTail.NormalArithmetic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The first-order Neumann estimate, SZ16 L170–193, L2313–2407 and L3115–3138.
Use PROOF §§6.2 and 6.4 for the centered loads and the localized adjoint. -/

open MeasureTheory Set Filter
open scoped ContDiff ENNReal

noncomputable section

namespace BoundaryLayers
open FirstOrderRate

variable {d m : ℕ}

private theorem positiveKappa {Ω : Domain d} {x : Point d}
    (hx : x ∈ boundary Ω) (h : Diophantine (Ω.normal x)) : 0 < boundaryKappa Ω x := by
  obtain ⟨_, _, _, hn⟩ := Ω.definingFunction
  simpa [boundaryKappa, hx] using (DioKappaFacts.proof.2.2 _ (hn x hx).2.1).1.mpr h

private theorem essentialBound {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f : X → E} {B : ℝ} (hB : 0 ≤ B) (hm : AEStronglyMeasurable f μ) (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ B) :
    lpNorm f ⊤ μ ≤ B := by
  rw [← toReal_eLpNorm, eLpNorm_exponent_top hm]
  exact (ENNReal.toReal_le_toReal
    ((eLpNormEssSup_le_of_ae_bound hf).trans_lt ENNReal.ofReal_lt_top).ne
    ENNReal.ofReal_ne_top).mpr (eLpNormEssSup_le_of_ae_bound hf) |>.trans_eq
    (ENNReal.toReal_ofReal hB)

private theorem neumannDataBound (Ω : Domain d)
    {g : BoundaryInput d (NeumannIndex d m)} {gbar : Point d → Vec (NeumannIndex d m)}
    {A : Coeff d m} {H : Tensor d m} {χstar : Corrector d m} {D : ℝ}
    (hD : 0 ≤ D) (hdata : NeumannData Ω A H χstar g gbar)
    {V : Point d → CylinderCorrector d m}
    (hsize : DataTwoPointBound Ω 1
      (fun x => vec fun (j, k, α) => (neumannPrefactor H (Ω.normal x) j).mulVec
        (fun β => average
          (neumannMeanIntegrand χstar (V x) (Ω.normal x) (fun θ => g (x, θ)) k) β) α) D)
    (hformula : ∀ x ∈ boundary Ω, ∀ _hx : Diophantine (Ω.normal x), ∀ j k α,
      gbar x (j,k,α) = (neumannPrefactor H (Ω.normal x) j).mulVec
        (fun β => average
          (neumannMeanIntegrand χstar (V x) (Ω.normal x) (fun θ => g (x, θ)) k) β) α) :
    lpNorm gbar ⊤ (surface Ω) ≤ D := by
  apply essentialBound hD hdata.1.aestronglyMeasurable
  filter_upwards [aeBoundary Ω, hdata.2.1] with x hx hgood
  have he : gbar x = vec (fun (j,k,α) =>
      (neumannPrefactor H (Ω.normal x) j).mulVec
        (fun β => average
          (neumannMeanIntegrand χstar (V x) (Ω.normal x) (fun θ => g (x, θ)) k) β) α) := by
    ext ⟨j,k,α⟩
    exact hformula x hx hgood j k α
  rw [he]
  exact hsize.1 x hx (positiveKappa hx hgood)

private theorem primitiveBound (Ω : Domain d)
    {A : Coeff d m} {H : Tensor d m} {χstar : Corrector d m}
    {g : BoundaryInput d (NeumannIndex d m)} {gbar : Point d → Vec (NeumannIndex d m)}
    {D : ℝ} (hD : 0 ≤ D) (hdata : NeumannData Ω A H χstar g gbar)
    (primitive : ∀ V : Point d → CylinderCorrector d m,
      (∀ x ∈ boundary Ω, Diophantine (Ω.normal x) → NeumannLayers A H χstar (Ω.normal x) (V x)) →
      DataTwoPointBound Ω 1
        (fun x => vec fun (j,k,α) => (neumannPrefactor H (Ω.normal x) j).mulVec
          (fun β => average
            (neumannMeanIntegrand χstar (V x) (Ω.normal x) (fun θ => g (x, θ)) k) β) α) D) :
    lpNorm gbar ⊤ (surface Ω) ≤ D := by
  classical
  have hex : ∀ x : Point d, ∃ V : CylinderCorrector d m,
      ∀ (_hx : x ∈ boundary Ω) (_hg : Diophantine (Ω.normal x)),
        NeumannLayers A H χstar (Ω.normal x) V ∧
        ∀ j k α, gbar x (j,k,α) = (neumannPrefactor H (Ω.normal x) j).mulVec
          (fun β => average
            (neumannMeanIntegrand χstar V (Ω.normal x) (fun θ => g (x, θ)) k) β) α := by
    intro x
    by_cases h : x ∈ boundary Ω ∧ Diophantine (Ω.normal x)
    · obtain ⟨_, V, hV, _, he⟩ := hdata.2.2 x h.1 h.2
      exact ⟨V, fun _ _ => ⟨hV, he⟩⟩
    · exact ⟨0, fun hx hg => (h ⟨hx, hg⟩).elim⟩
  choose V hV using hex
  have hV' := fun x hx hg => (hV x hx hg).1
  exact neumannDataBound Ω hD hdata (primitive V hV') (fun x hx hg => (hV x hx hg).2)

private theorem centeredTest (Ω : Domain d) {F : Field d m}
    (hF : ContDiff ℝ ∞ F) :
    SmoothNear (closure Ω.interior) (rateAdjointSource Ω .conormal F) ∧
    (∫ x, rateAdjointSource Ω .conormal F x ∂bulk Ω) = 0 ∧
    normLp 2 (bulk Ω) (rateAdjointSource Ω .conormal F) ≤ normLp 2 (bulk Ω) F := by
  let : IsFiniteMeasure (bulk Ω) := bulkFinite Ω
  let c := volumeMean Ω.interior F
  let f := rateAdjointSource Ω .conormal F
  have hfs : SmoothNear (closure Ω.interior) f :=
    smoothNearOfGlobal (hF.sub (contDiff_const (c := c)))
  have hf₂ := smoothBulkL2 hfs
  have hF₂ := smoothBulkL2 (Ω := Ω) (smoothNearOfGlobal hF)
  have hFi := hF₂.integrable (by norm_num)
  have hfi := hf₂.integrable (by norm_num)
  have hvol₀ : 0 < (bulk Ω).real univ := by
    rw [bulk, measureReal_restrict_apply_univ, Measure.real]
    exact ENNReal.toReal_pos ((domainOpen Ω).measure_pos volume Ω.nonempty).ne'
      Ω.bounded.measure_lt_top.ne
  have hmean : (∫ x, f x ∂bulk Ω) = 0 := by
    change (∫ x, F x - c ∂bulk Ω) = 0
    rw [integral_sub hFi (integrable_const _), integral_const]
    have hV : (bulk Ω).real univ = (volume Ω.interior).toReal := by
      rw [bulk, measureReal_restrict_apply_univ, Measure.real]
    dsimp [c, volumeMean]
    rw [← hV, smul_smul, mul_inv_cancel₀ hvol₀.ne', one_smul]
    exact sub_self _
  refine ⟨hfs, hmean, ?_⟩
  have horth : (∫ x, inner ℝ c (f x) ∂bulk Ω) = 0 := by
    rw [integral_inner hfi, hmean, inner_zero_right]
  have hsqf : Integrable (fun x => ‖f x‖ ^ 2) (bulk Ω) := by
    simpa [Real.rpow_two] using hf₂.integrable_norm_rpow (by norm_num) (by simp)
  have hsq : (∫ x, ‖F x‖ ^ 2 ∂bulk Ω) =
      (∫ x, ‖f x‖ ^ 2 ∂bulk Ω) + ∫ _ : Point d, ‖c‖ ^ 2 ∂bulk Ω := by
    calc
      _ = ∫ x, (‖f x‖ ^ 2 + 2 * inner ℝ c (f x) + ‖c‖ ^ 2) ∂bulk Ω := by
        apply integral_congr_ae
        refine Eventually.of_forall fun x => ?_
        have he : F x = c + f x := by change _ = c + (F x - c); abel
        change ‖F x‖ ^ 2 = _
        rw [he, norm_add_sq_real]
        ring
      _ = _ := by
        have hi := (hfi.const_inner (𝕜 := ℝ) c).const_mul (2 : ℝ)
        rw [integral_add (by exact hsqf.add hi) (integrable_const (‖c‖ ^ 2)), integral_add hsqf hi,
          integral_const_mul, horth, mul_zero, add_zero]
  apply (sq_le_sq₀ (show 0 ≤ normLp 2 (bulk Ω) f from lpNorm_nonneg)
    (show 0 ≤ normLp 2 (bulk Ω) F from lpNorm_nonneg)).mp
  rw [l2Square hf₂.aestronglyMeasurable, l2Square hF₂.aestronglyMeasurable, hsq]
  exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)

private theorem originalPair (Ω : Domain d) {u F : Field d m}
    (hu : Integrable u (bulk Ω)) (hmean : (∫ x, u x ∂bulk Ω) = 0)
    (h : Integrable (fun x => inner ℝ (u x) (rateAdjointSource Ω .conormal F x)) (bulk Ω)) :
    Integrable (fun x => inner ℝ (u x) (F x)) (bulk Ω) ∧
    (∫ x, inner ℝ (u x) (F x) ∂bulk Ω) =
      ∫ x, inner ℝ (u x) (rateAdjointSource Ω .conormal F x) ∂bulk Ω := by
  let c := volumeMean Ω.interior F
  have hi := hu.inner_const (𝕜 := ℝ) c
  have hzero : (∫ x, inner ℝ (u x) c ∂bulk Ω) = 0 := by
    rw [show (fun x => inner ℝ (u x) c) = fun x => inner ℝ c (u x) from
      funext fun x => real_inner_comm _ _, integral_inner hu, hmean, inner_zero_right]
  have he : (fun x => inner ℝ (u x) (F x)) =
      fun x => inner ℝ (u x) (rateAdjointSource Ω .conormal F x) + inner ℝ (u x) c := by
    funext x
    change _ = inner ℝ (u x) (F x - c) + inner ℝ (u x) c
    rw [inner_sub_right, sub_add_cancel]
  rw [he]
  exact ⟨h.add hi, by rw [integral_add h hi, hzero, add_zero]⟩

private theorem neumannLogBound
    (hsize : DataInputSizes.Stmt) (hdataBound : DataNeumannTwoPoint.Stmt)
    (hcoeff : RateCoefficientFinite.Stmt) (hloads : RateCenteredLoads.Stmt)
    (hmicro : LipNeumannBoundary.Stmt) (hweak : LipWeakNeumannLog.Stmt)
    (Ω : Domain d) (A : Coeff d m) (H : Tensor d m)
    (ell : ℝ) (χ χstar : Corrector d m)
    (hd : 2 ≤ d) (hm : 0 < m) (hE : Elliptic ell A)
    (hA : SmoothCoefficients A) (hcells : HasCells A χ χstar H) :
    ∃ G > 0, ∀ (k : ℕ) (g₀ : BoundaryInput d (Fin m))
      (g : BoundaryInput d (NeumannIndex d m)) (B₀ B : ℝ)
      (gbar : Point d → Vec (NeumannIndex d m)) (ε : ℝ) (u u₀ : Field d m),
      SmoothDatum g₀ → SmoothDatum g →
      RateDatumBound Ω k g₀ B₀ → RateDatumBound Ω k g B →
      NeumannData Ω A H χstar g gbar → 0 < ε →
      ClassicalNeumann Ω (oscillating A ε) 0
        (oscillatingFlux Ω g (centeredOscillatingLoad Ω g₀ ε) ε) u →
      WeakNeumann Ω H 0 (neumannBoundary Ω (centeredAverageLoad Ω g₀) gbar) u₀ →
      ∀ᵐ x ∂bulk Ω, ‖(u - u₀) x‖ ≤
       G * (B₀ + B) * (1 + Real.log (2 + (bdryDepth Ω x)⁻¹)) := by
  classical
  obtain ⟨ell₀, _, hE₀, _⟩ := hcells.2.2.2.2.2.2.2.2
  obtain ⟨Cq, hCq, loads⟩ := hloads (m := m) Ω hd
  obtain ⟨Cm, hCm, micro⟩ := hmicro (m := m) Ω ell A hd hE hA
  obtain ⟨Cw, hCw, weak⟩ := hweak Ω ell₀ H hd hE₀
  obtain ⟨kd, _, dataBound⟩ := hdataBound d 1 hd one_pos
  obtain ⟨M, _, hM⟩ := hcoeff A kd hA
  obtain ⟨Cg, hCg, primitive⟩ := dataBound m Ω ell M hm
  let T := 1 + 2 * Real.sqrt (Fintype.card (NeumannIndex d m × Fin d))
  have hT : 0 < T := by dsimp [T]; positivity
  let G := Cm * (1 + Cq) + Cw * (Cg * T + Cq)
  have hG : 0 < G := by dsimp [G]; positivity
  refine ⟨G, hG, ?_⟩
  intro k g₀ g B₀ B gbar ε u u₀ hg₀ hg hB₀ hB hdata hεpos hu hu₀
  let q := centeredOscillatingLoad Ω g₀ ε
  let q₀ := centeredAverageLoad Ω g₀
  let gε := diagonalDatum g ε
  obtain ⟨_, _, hq₀, hq₀B, load⟩ := loads g₀ g hg₀ hg
  obtain ⟨hgε, _, hq, _, _, _, _, hqB⟩ := load ε hεpos
  have huMic : ClassicalNeumann Ω (oscillating A ε) 0 (TangentialDatum Ω gε + q) u := hu
  obtain ⟨_, _, _, hmic⟩ := micro ε gε q u hεpos
    (by obtain ⟨U, ho, hs, h⟩ := hgε; exact ⟨U, ho, fun _ hx => hs (frontier_subset_closure hx), h⟩)
    hq huMic
  have hrms : rmsC1 Ω g ≤ T * B := rmsBound hsize Ω hd hg hB
  have hgεTop : lpNorm gε ⊤ (surface Ω) ≤ B :=
    essentialBound hB.1 (diagonalSmooth hg ε).continuous.aestronglyMeasurable ((aeBoundary Ω).mono
      fun x hx => datumValue hB hx (ε⁻¹ • x))
  have hgbarTop : lpNorm gbar ⊤ (surface Ω) ≤ Cg * T * B :=
    (primitiveBound Ω (mul_nonneg hCg.le (Real.sqrt_nonneg _)) hdata
      (fun V => primitive A χ χstar H g V hE hA hM hcells hg)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hrms hCg.le)
  obtain ⟨v, _, hve, hv⟩ := weak gbar q₀ u₀ hdata.1 hq₀ hu₀
  have hqεB := hqB B₀ (datumWeaken hB₀ (Nat.zero_le _) le_rfl)
  have hq₀B' := hq₀B B₀ (datumWeaken hB₀ (Nat.zero_le _) le_rfl)
  filter_upwards [hve, ae_restrict_mem (domainOpen Ω).measurableSet] with x hx hxΩ
  specialize hmic x hxΩ
  specialize hv x hxΩ
  have hLx : 0 ≤ 1 + Real.log (2 + (bdryDepth Ω x)⁻¹) := (zero_le_one' ℝ).trans (logFactor Ω x)
  have hmic' : ‖u x‖ ≤ Cm * (B + Cq * B₀) * (1 + Real.log (2 + (bdryDepth Ω x)⁻¹)) :=
    hmic.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add hgεTop hqεB) hCm.le) hLx)
  have hv' : ‖u₀ x‖ ≤ Cw * (Cg * T * B + Cq * B₀) * (1 + Real.log (2 + (bdryDepth Ω x)⁻¹)) := by
    rw [← hx]
    exact hv.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add hgbarTop hq₀B') hCw.le) hLx)
  calc
    ‖(u - u₀) x‖ ≤ ‖u x‖ + ‖u₀ x‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add hmic' hv'
    _ = (Cm * (B + Cq * B₀) + Cw * (Cg * T * B + Cq * B₀)) *
        (1 + Real.log (2 + (bdryDepth Ω x)⁻¹)) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hLx
      dsimp [G]
      have h₁ : B + Cq * B₀ ≤ (1 + Cq) * (B₀ + B) := by
        nlinarith [hB₀.1, mul_nonneg hCq.le hB.1]
      have h₂ : Cg * T * B + Cq * B₀ ≤ (Cg * T + Cq) * (B₀ + B) := by
        nlinarith [mul_nonneg (mul_nonneg hCg.le hT.le) hB₀.1, mul_nonneg hCq.le hB.1]
      rw [add_mul, mul_assoc Cm, mul_assoc Cw]
      exact add_le_add (mul_le_mul_of_nonneg_left h₁ hCm.le) (mul_le_mul_of_nonneg_left h₂ hCw.le)

public theorem RateNeumannL2.of_inputs
    (hsolve : BoundedSmoothSolve.Stmt) (hcorrector : BdryCorrectorExists.Stmt)
    (herror : BdryNeumannDualityError.Stmt)
    (haverage : RateAverageNeumann.Stmt) (havgZero : RateAverageZeroOrder.Stmt)
    (hholder : DataQuantitativeHolder.Stmt) (hsize : DataInputSizes.Stmt)
    (hdataBound : DataNeumannTwoPoint.Stmt) (hcoeff : RateCoefficientFinite.Stmt)
    (hloads : RateCenteredLoads.Stmt) (hmicro : LipNeumannBoundary.Stmt)
    (hweak : LipWeakNeumannLog.Stmt) (hlimit : RateWeakLimitPairing.Stmt) :
    RateNeumannL2.Stmt := by
  classical
  intro d m Ω A H ell χ χstar hd hm hE hA hcells σ hσ
  let : IsFiniteMeasure (bulk Ω) := bulkFinite Ω
  let : IsFiniteMeasure (surface Ω) := finiteSurface Ω hd
  obtain ⟨δ, hδ, hδmax, hδσ⟩ := internalLoss hσ
  obtain ⟨a, V, W, n, J, ha, hV, hW, hn, hJ, cover⟩ := DioRateCover.proof hd Ω δ hδ hδmax
  obtain ⟨ell₀, _, hE₀, _⟩ := hcells.2.2.2.2.2.2.2.2
  let Hstar : Tensor d m := fun i j => (H j i).transpose
  have hHA : Elliptic ell₀ (fun _ : Point d => Hstar) :=
    (CellAdjointCoefficients.proof d m ell₀ (fun _ => H)).1 hE₀
  obtain ⟨hEA, hAA, _⟩ := CellAdjointCoefficients.proof d m ell A
  obtain ⟨Φ, hΦ⟩ := adjointPotential hA hcells
  obtain ⟨k, α, ρ, Ca, hα, hα', hρ, _, hCa, avgFirst⟩ :=
    haverage Ω A H ell δ σ a W n J χ χstar Φ hd hm hE hA hcells hΦ hσ hδ hδmax hδσ ha hW hn hJ
  obtain ⟨k₀, ρ₀, Cz, hρ₀, _, hCz, avgZero⟩ :=
    havgZero Ω H ell₀ δ σ a W n J hd hm hE₀ hδ hδmax hσ (by linarith) ha hW hn hJ
  obtain ⟨Cd, hCd, dual⟩ := herror Ω A H ell ell₀ χstar Φ hd hE hE₀ hA hcells.2.1 hΦ
  obtain ⟨Ch, hCh, _, holder⟩ := hholder d m hd hm Ω ell A χ χstar H hE hA hcells
  obtain ⟨_, _, loads⟩ := hloads (m := m) Ω hd
  obtain ⟨G, hG, logBound⟩ := neumannLogBound hsize hdataBound hcoeff hloads hmicro hweak
    Ω A H ell χ χstar hd hm hE hA hcells
  obtain ⟨L, hL, absorb⟩ := logAbsorb d hσ
  let T := 1 + 2 * Real.sqrt (Fintype.card (NeumannIndex d m × Fin d))
  have hT : 0 < T := by dsimp [T]; positivity
  let R := max 1 (Ch α * T)
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let S := Real.sqrt ((surface Ω).real univ)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  let K := Cd * S * L + Ca * R + Cz
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨C, hC, close⟩ := closeRate (m := m) Ω hd hV hδ hδmax hδσ (lt_min hρ hρ₀) hK hG
  refine ⟨max k k₀, C, hC, ?_⟩
  intro g₀ g B₀ B gbar hg₀ hg hB₀ hB hdata ε hε u u₀ hu hu₀
  have hεpos := hε.1
  have hBsum : 0 ≤ B₀ + B := add_nonneg hB₀.1 hB.1
  let q := centeredOscillatingLoad Ω g₀ ε
  let q₀ := centeredAverageLoad Ω g₀
  let gε := diagonalDatum g ε
  let g₀ε := diagonalDatum g₀ ε
  obtain ⟨_, _, hq₀, _, _⟩ := loads g₀ g hg₀ hg
  have huMic : ClassicalNeumann Ω (oscillating A ε) 0 (TangentialDatum Ω gε + q) u := hu
  have hrms : rmsC1 Ω g ≤ T * B := rmsBound hsize Ω hd hg hB
  obtain ⟨Du₀, hDu₀, _⟩ := hu₀.2.2.2
  apply close ε hε (B₀ + B) (u - u₀) hBsum ((smoothBulkL2 hu.1).sub hDu₀.1)
    (logBound _ g₀ g B₀ B gbar ε u u₀ hg₀ hg hB₀ hB hdata hεpos hu hu₀)
  intro hερ
  obtain ⟨P, ψ, ⟨N, _, hN, hpart⟩, hψ, _, hov, hmeas, hvol, hmom⟩ :=
    cover univ (Eventually.of_forall fun _ => mem_univ _) ε hεpos hε.2
  refine ⟨P.centers, P.scale, P.tangentPoint,
    fun x _ => (Real.rpow_pos_of_pos hεpos _).trans_le (P.lower x), hmeas, hvol, ?_⟩
  obtain ⟨U, hU⟩ := hcorrector Ω (adjoint A) ell χstar Hstar hd (hEA hE) (hAA hA)
    hcells.2.1 ε hεpos hε.2 .conormal
  obtain ⟨gcont, hae, hevery, hh⟩ := holder g gbar hg hdata
  have hRbudget : B ≤ R * B := le_mul_of_one_le_left hB.1 (le_max_left _ _)
  have hmod : ∀ᵐ x ∂surface Ω, ∀ y ∈ boundary Ω, Diophantine (Ω.normal y) →
      ‖gbar x - gbar y‖ ≤ (R * B) * dist x y ^ α := by
    filter_upwards [hae, aeBoundary Ω] with x hx hxΩ y hy hyD
    rw [← hx, ← hevery y hy (positiveKappa hy hyD)]
    refine (hh α hα hα' x hxΩ y hy).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _))
    exact (mul_le_mul_of_nonneg_left hrms (hCh α hα hα').le).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hB.1)
  have hgL2 := (normTwoBound hB.1 (diagonalSmooth hg ε).continuous.aestronglyMeasurable
    ((aeBoundary Ω).mono fun x hx => datumValue hB hx (ε⁻¹ • x))).2
  have hg₀L2 := (normTwoBound hB₀.1 (diagonalSmooth hg₀ ε).continuous.aestronglyMeasurable
    ((aeBoundary Ω).mono fun x hx => datumValue hB₀ hx (ε⁻¹ • x))).2
  intro F hF hc hsupport
  let f := rateAdjointSource Ω .conormal F
  obtain ⟨hFnear, hmean, hFnorm⟩ := centeredTest Ω hF
  obtain ⟨φ, hφ⟩ := solveTest hsolve Ω hd
    (A := oscillating (adjoint A) ε) (ell := ell)
    ⟨hE.1, fun x ξ => (hEA hE).2 (ε⁻¹ • x) ξ⟩
    (fun i j α β => ((hAA hA).2 i j α β).comp (contDiff_id.const_smul ε⁻¹))
    .conormal f hFnear (fun _ => hmean)
  obtain ⟨φ₀, hφ₀⟩ := solveTest hsolve Ω hd hHA (fun _ _ _ _ => contDiff_const)
    .conormal f hFnear (fun _ => hmean)
  have hexp : BdryExpansionProblem Ω .conormal (adjoint A) Hstar χstar U ε f φ φ₀ :=
    ⟨hεpos, hε.2, hFnear, hφ, hφ₀, hU⟩
  have htest := envelopeBudget hF hc hsupport hφ₀ (fun y hy => hpart y (hN hy))
    hψ hov hmom
  have hgεs : SmoothNear (boundary Ω) gε := smoothNearOfGlobal (diagonalSmooth hg ε)
  have hg₀εs : SmoothNear (boundary Ω) g₀ε := smoothNearOfGlobal (diagonalSmooth hg₀ ε)
  have hu' : ClassicalNeumann Ω (oscillating A ε) 0 (centerSurface Ω g₀ε + TangentialDatum Ω gε) u := by
    rw [add_comm]
    exact huMic
  obtain ⟨hI, _, _, hdual⟩ := dual ε U g₀ε u f φ φ₀ gε hgεs hg₀εs hu' hexp
  obtain ⟨hIorig, hpairOrig⟩ := originalPair Ω hu.2.2.2.1 hu.2.2.2.2 hI
  obtain ⟨_, _, havg⟩ := avgFirst ε (R * B) g gbar F φ₀ U P ψ ⟨hεpos, hερ.trans (min_le_left _ _)⟩ hg
    (datumWeaken hB (le_max_left _ _) hRbudget) hdata hmod hU htest
  obtain ⟨_, _, hz⟩ := avgZero ε B₀ g₀ F φ₀ P ψ ⟨hεpos, hερ.trans (min_le_right _ _)⟩ hg₀
    (datumWeaken hB₀ (le_max_right _ _) le_rfl) htest
  obtain ⟨hI₀, _, _, hpair₀⟩ :=
    hlimit Ω H F φ₀ q₀ u₀ gbar hd (smoothNearOfGlobal hF) hq₀ hdata.1 hu₀ hφ₀
  obtain ⟨hint, hpair⟩ := pairSub hIorig hI₀
  refine ⟨hint, ?_⟩
  rw [hpair, hpairOrig, hpair₀]
  let I := ∫ x, inner ℝ (u x) (f x) ∂bulk Ω
  let J₁ := ∫ x, inner ℝ (gε x) (bdryTangentialCorrected Ω U φ₀ x) ∂surface Ω
  let J₀ := ∫ x, rateLimitN Ω gbar φ₀ x ∂surface Ω
  let Q₁ := ∫ x, inner ℝ (g₀ε x) (centerSurface Ω φ₀ x) ∂surface Ω
  let Q₀ := ∫ x, inner ℝ (q₀ x) (φ₀ x) ∂surface Ω
  let r := ε ^ (lowDimensionalBase d - σ)
  let Nf := normLp 2 (bulk Ω) F
  have hr : 0 ≤ r := Real.rpow_nonneg hεpos.le _
  have hNf : 0 ≤ Nf := lpNorm_nonneg
  have hlog : 0 ≤ (bdryLog ε) ^ 2 := sq_nonneg _
  have hnormSum : (bdryLog ε) ^ 2 * normLp 2 (surface Ω) gε +
      normLp 2 (surface Ω) g₀ε ≤ S * ((bdryLog ε) ^ 2 + 1) * (B₀ + B) := calc
    _ ≤ (bdryLog ε) ^ 2 * (S * B) + S * B₀ :=
      add_le_add (mul_le_mul_of_nonneg_left hgL2 hlog) hg₀L2
    _ ≤ _ := by
      nlinarith [mul_nonneg (mul_nonneg hS hlog) hB₀.1, mul_nonneg hS hB.1]
  have hdu : |I + J₁ - Q₁| ≤ Cd * S * L * r * (B₀ + B) * Nf := calc
    _ ≤ _ := hdual
    _ ≤ Cd * Real.sqrt ε * (S * ((bdryLog ε) ^ 2 + 1) * (B₀ + B)) * Nf :=
      mul_le_mul (mul_le_mul_of_nonneg_left hnormSum (by positivity)) hFnorm
        lpNorm_nonneg (by positivity)
    _ = Cd * S * (Real.sqrt ε * ((bdryLog ε) ^ 2 + 1)) * (B₀ + B) * Nf := by ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by rw [mul_assoc (Cd * S) L]; exact
          mul_le_mul_of_nonneg_left (absorb ε hε) (mul_nonneg hCd.le hS)) hBsum) hNf
  change |I - (Q₀ - J₀)| ≤ _
  calc
    _ = |(I + J₁ - Q₁) - (J₁ - J₀) + (Q₁ - Q₀)| := by congr 1; ring
    _ ≤ |I + J₁ - Q₁| + |J₁ - J₀| + |Q₁ - Q₀| :=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ Cd * S * L * r * (B₀ + B) * Nf + Ca * r * (R * B) * Nf + Cz * r * B₀ * Nf :=
      add_le_add (add_le_add hdu havg) hz
    _ ≤ K * r * (B₀ + B) * Nf := by
      dsimp [K]
      have h₁ := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCa.le hR.le) hr) hB₀.1) hNf
      have h₂ := mul_nonneg (mul_nonneg (mul_nonneg hCz.le hr) hB.1) hNf
      linarith

end BoundaryLayers
