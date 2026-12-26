/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Data.Comparison
import BoundaryLayers.Proofs.Data.AmbientComparisonEquationAndForcingBounds.Calculus
import BoundaryLayers.Proofs.Data.AmbientComparisonEquationAndForcingBounds.Weights
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Ambient comparison and forcing bounds. SZ17 L570–605, L881–923 and L1736–1743. -/

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

namespace BoundaryLayers

open DataComparisonAux

variable {d m : ℕ}

private theorem liftClass_sub {n₂ : Point d} {u₁ u₂ : LiftFunction d m}
    (hs₁ : CylinderSmooth u₁) (hu₂ : LiftClass n₂ u₂)
    (hdec₂ : ∀ i, Rapid (liftDeriv n₂ i u₁)) : LiftClass n₂ (u₁ - u₂) := by
  let W := u₁ - u₂
  have hs₂ : CylinderSmooth u₂ := ⟨hu₂.1, hu₂.2.1⟩
  have hw : CylinderSmooth W := hs₁.sub hs₂
  refine ⟨hw.smooth, hw.periodic, fun i r => ?_⟩
  have he : EqOn (liftDeriv n₂ i W) (liftDeriv n₂ i u₁ - liftDeriv n₂ i u₂)
      (cylinder d) := fun z hz =>
    congrArg (fun L : (Point d × ℝ) →L[ℝ] Value m => L (direction n₂ i))
      (fderiv_sub ((smoothNear_at hs₁.smooth hz).differentiableAt (by simp))
        ((smoothNear_at hs₂.smooth hz).differentiableAt (by simp)))
  have hj (z : Point d × ℝ) (hz : 0 < z.2) :
      iteratedFDeriv ℝ r (liftDeriv n₂ i W) z =
        iteratedFDeriv ℝ r (liftDeriv n₂ i u₁) z - iteratedFDeriv ℝ r (liftDeriv n₂ i u₂) z := by
    have hpos : ∀ᶠ y : Point d × ℝ in 𝓝 z, 0 < y.2 :=
      (isOpen_lt continuous_const continuous_snd).mem_nhds hz
    have he' : liftDeriv n₂ i W =ᶠ[𝓝 z] liftDeriv n₂ i u₁ - liftDeriv n₂ i u₂ :=
      hpos.mono fun y hy => he hy.le
    rw [((he'.iteratedFDeriv ℝ r).eq_of_nhds)]
    exact iteratedFDeriv_sub_apply
      ((smoothNear_at (hs₁.direction (direction n₂ i)).smooth hz.le).of_le (by simp))
      ((smoothNear_at (hs₂.direction (direction n₂ i)).smooth hz.le).of_le (by simp))
  have hAE : ∀ᵐ z : Point d × ℝ ∂cylinderMeasure d, 0 < z.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  exact (memLp_congr_ae (hAE.mono hj)).2
    ((rapid_memLp (hs₁.direction (direction n₂ i)) (hdec₂ i) r).sub (hu₂.2.2 i r))

private theorem comparison_source {A : Coeff d m} (hA : SmoothCoefficients A)
    (n₁ n₂ : Point d) {u : LiftFunction d m} (hs : CylinderSmooth u)
    (hdec : ∀ i, Rapid (liftDeriv n₁ i u)) :
    CylinderSmooth (dataDiffSource A n₁ n₂ u) ∧ Rapid (dataDiffSource A n₁ n₂ u) := by
  let F₁ := liftFlux A n₁ u
  have hFs₁ := flux_smooth hA n₁ hs
  have hFr₁ := flux_rapid hA n₁ hs hdec
  have hd (n : Point d) : CylinderSmooth (dataLiftDiv n F₁) :=
    CylinderSmooth.sum Finset.univ (fun i _ => (hFs₁ i).direction (direction n i))
  have hdr (n : Point d) : Rapid (dataLiftDiv n F₁) :=
    rapid_sum Finset.univ (fun i _ => (hFs₁ i).direction (direction n i))
      (fun i _ => rapid_direction (hFs₁ i) (hFr₁ i) (direction n i))
  exact ⟨(hd n₁).sub (hd n₂), rapid_sub (hd n₁) (hd n₂) (hdr n₁) (hdr n₂)⟩

private theorem comparison_primitive {H : LiftFunction d m} (hh : CylinderSmooth H) (hhr : Rapid H) :
    CylinderSmooth (dataSourcePrimitive H) :=
  ⟨primitive_smooth hh.smooth hhr, fun _t ht x k =>
    congrArg Neg.neg (integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono
      fun a ha => hh.periodic a (ht.trans ha.le) x k))⟩

private theorem comparison_flux {A : Coeff d m} (hA : SmoothCoefficients A)
    (n₁ n₂ : Point d) {u : LiftFunction d m} (hs : CylinderSmooth u)
    (hdec₁ : ∀ i, Rapid (liftDeriv n₁ i u)) (hdec₂ : ∀ i, Rapid (liftDeriv n₂ i u))
    (hKs : CylinderSmooth (dataSourcePrimitive (dataDiffSource A n₁ n₂ u)))
    (hKr : Rapid (dataSourcePrimitive (dataDiffSource A n₁ n₂ u))) :
    LiftFluxData (dataBulkCorrection A n₁ n₂ u) := by
  intro i
  let S := n₂ i • ContinuousLinearMap.id ℝ (Value m)
  have h₁ := flux_smooth hA n₁ hs i
  have h₂ := flux_smooth hA n₂ hs i
  have h₃ := hKs.map S
  have hX := (h₁.sub h₂).sub h₃
  exact ⟨hX.smooth, hX.periodic, rapid_memLp hX
    (rapid_sub (h₁.sub h₂) h₃ (rapid_sub h₁ h₂ (flux_rapid hA n₁ hs hdec₁ i)
      (flux_rapid hA n₂ hs hdec₂ i)) (rapid_map hKs hKr S))⟩

private theorem comparison_eqOn (A : Coeff d m) (n₁ n₂ : Point d) {u₁ u₂ : LiftFunction d m}
    (hs₁ : CylinderSmooth u₁) (hs₂ : CylinderSmooth u₂) (i : Fin d) :
    EqOn (liftFlux A n₂ (u₁ - u₂) i + dataBulkCorrection A n₁ n₂ u₁ i)
      (fun z => liftFlux A n₁ u₁ i z - liftFlux A n₂ u₂ i z -
        n₂ i • dataSourcePrimitive (dataDiffSource A n₁ n₂ u₁) z) (cylinder d) := by
  intro z hz
  simp only [Pi.add_apply, dataBulkCorrection, dataDiffFlux, flux_sub_at A n₂ hs₁ hs₂ i hz]
  abel

private theorem comparison_div (A : Coeff d m) (n₁ n₂ : Point d) (hn₂ : ‖n₂‖ = 1)
    (u₁ u₂ : LiftFunction d m) (hFs₁ : ∀ i, CylinderSmooth (liftFlux A n₁ u₁ i))
    (hFs₂ : ∀ i, CylinderSmooth (liftFlux A n₂ u₂ i))
    (hP₁ : LiftEquation A n₁ u₁) (hP₂ : LiftEquation A n₂ u₂)
    (hh : CylinderSmooth (dataDiffSource A n₁ n₂ u₁))
    (hhr : Rapid (dataDiffSource A n₁ n₂ u₁)) (θ : Point d) (t : ℝ) (ht : 0 < t) :
    dataLiftDiv n₂ (fun i z => liftFlux A n₁ u₁ i z - liftFlux A n₂ u₂ i z -
      n₂ i • dataSourcePrimitive (dataDiffSource A n₁ n₂ u₁) z) (θ, t) = 0 := by
  let F₁ := liftFlux A n₁ u₁
  let F₂ := liftFlux A n₂ u₂
  let K := dataSourcePrimitive (dataDiffSource A n₁ n₂ u₁)
  let P := fun i z => n₂ i • K z
  have hKs := comparison_primitive hh hhr
  have hPs i : CylinderSmooth (P i) := hKs.map (n₂ i • ContinuousLinearMap.id ℝ _)
  have hz : (θ, t) ∈ cylinder d := ht.le
  change dataLiftDiv n₂ (fun i => (F₁ i - F₂ i) - P i) (θ, t) = 0
  rw [div_sub n₂ hz (fun i => (hFs₁ i).sub (hFs₂ i)) hPs, div_sub n₂ hz hFs₁ hFs₂,
    div_normal n₂ hn₂ hKs hz, primitive_depth hh.smooth hhr θ ht]
  change dataLiftDiv n₂ F₁ (θ, t) - dataLiftDiv n₂ F₂ (θ, t) -
    -(dataLiftDiv n₁ F₁ (θ, t) - dataLiftDiv n₂ F₁ (θ, t)) = 0
  rw [show dataLiftDiv n₁ F₁ (θ, t) = 0 from hP₁ θ t ht,
    show dataLiftDiv n₂ F₂ (θ, t) = 0 from hP₂ θ t ht]
  abel
private theorem div_eqOn {F T : Fin d → LiftFunction d m} (hEq : ∀ i, EqOn (F i) (T i) (cylinder d))
    (n : Point d) (θ : Point d) (t : ℝ) (ht : 0 < t) :
    dataLiftDiv n F (θ, t) = dataLiftDiv n T (θ, t) := by
  have hpos : ∀ᶠ z : Point d × ℝ in 𝓝 (θ, t), 0 < z.2 :=
    (isOpen_lt continuous_const continuous_snd).mem_nhds ht
  apply Finset.sum_congr rfl
  intro i _
  have he : F i =ᶠ[𝓝 (θ, t)] T i := hpos.mono fun z hz => hEq i hz.le
  exact congrArg (fun L : (Point d × ℝ) →L[ℝ] Value m => L (direction n i)) he.fderiv_eq

private theorem comparison_face (n₁ n₂ : Point d) (hn₂ : ‖n₂‖ = 1)
    (F₁ F₂ : Fin d → LiftFunction d m) (K : LiftFunction d m) (θ : Point d) :
    dataFaceFlux n₂ (fun i z => F₁ i z - F₂ i z - n₂ i • K z) θ =
      dataFaceFlux n₁ F₁ θ - dataFaceFlux n₂ F₂ θ +
        dataFaceFlux (n₂ - n₁) F₁ θ - K (θ, 0) := by
  simp only [dataFaceFlux, PiLp.sub_apply, smul_sub, sub_smul, smul_smul, Finset.sum_sub_distrib]
  have hn : ∑ i, n₂ i * n₂ i = 1 := by
    simpa only [pow_two, hn₂, one_mul] using (EuclideanSpace.real_norm_sq_eq n₂).symm
  rw [← Finset.sum_smul, hn, one_smul]
  abel

private theorem comparison_total_trace {A : Coeff d m} (hA : SmoothCoefficients A)
    {n₁ n₂ : Point d} {u₁ u₂ : LiftFunction d m} (hn₂ : ‖n₂‖ = 1)
    (hs₁ : CylinderSmooth u₁) (hu₂ : LiftClass n₂ u₂)
    (hP₁ : LiftEquation A n₁ u₁) (hP₂ : LiftEquation A n₂ u₂)
    (hdec₁ : ∀ i, Rapid (liftDeriv n₁ i u₁)) :
    let T : Fin d → LiftFunction d m := fun i z => liftFlux A n₁ u₁ i z - liftFlux A n₂ u₂ i z -
      n₂ i • dataSourcePrimitive (dataDiffSource A n₁ n₂ u₁) z
    (∀ θ t, 0 < t → dataLiftDiv n₂ T (θ, t) = 0) ∧ CellUnknown (dataFaceFlux n₂ T) := by
  dsimp only
  let F₁ := liftFlux A n₁ u₁
  let F₂ := liftFlux A n₂ u₂
  let K := dataSourcePrimitive (dataDiffSource A n₁ n₂ u₁)
  let P : Fin d → LiftFunction d m := fun i z => n₂ i • K z
  let T : Fin d → LiftFunction d m := fun i => F₁ i - F₂ i - P i
  have hs₂ : CylinderSmooth u₂ := ⟨hu₂.1, hu₂.2.1⟩
  obtain ⟨hh, hhr⟩ := comparison_source hA n₁ n₂ hs₁ hdec₁
  have hKs : CylinderSmooth K := comparison_primitive hh hhr
  have hKr : Rapid K := primitive_rapid hh.smooth hhr
  have hFs₁ := flux_smooth hA n₁ hs₁
  have hFs₂ := flux_smooth hA n₂ hs₂
  have hFr₁ := flux_rapid hA n₁ hs₁ hdec₁
  have hPs (i : Fin d) : CylinderSmooth (P i) :=
    hKs.map (n₂ i • ContinuousLinearMap.id ℝ (Value m))
  have hPr (i : Fin d) : Rapid (P i) :=
    rapid_map hKs hKr (n₂ i • ContinuousLinearMap.id ℝ (Value m))
  have hdiv : ∀ θ t, 0 < t → dataLiftDiv n₂ T (θ, t) = 0 :=
    comparison_div A n₁ n₂ hn₂ u₁ u₂ hFs₁ hFs₂ hP₁ hP₂ hh hhr
  have hTs (i : Fin d) : CylinderSmooth (T i) := ((hFs₁ i).sub (hFs₂ i)).sub (hPs i)
  have hTL (i : Fin d) : MemLp (T i) 2 (cylinderMeasure d) :=
    ((rapid_memLp_value (hFs₁ i) (hFr₁ i)).sub (flux_memLp hA hu₂ i)).sub
      (rapid_memLp_value (hPs i) (hPr i))
  change (∀ θ t, 0 < t → dataLiftDiv n₂ T (θ, t) = 0) ∧ CellUnknown (dataFaceFlux n₂ T)
  exact ⟨hdiv, mean_zero_of_div n₂ (F := T) hTs hTL hdiv⟩

private theorem comparison_conormal {A : Coeff d m} (hA : SmoothCoefficients A)
    {n₁ n₂ : Point d} {u₁ u₂ : LiftFunction d m} (hn₂ : ‖n₂‖ = 1)
    (hs₁ : CylinderSmooth u₁) (hu₂ : LiftClass n₂ u₂)
    (hP₁ : LiftEquation A n₁ u₁) (hP₂ : LiftEquation A n₂ u₂)
    (hdec₁ : ∀ i, Rapid (liftDeriv n₁ i u₁)) :
    let F := fun i => liftFlux A n₂ (u₁ - u₂) i + dataBulkCorrection A n₁ n₂ u₁ i
    (∀ θ t, 0 < t → dataLiftDiv n₂ F (θ, t) = 0) ∧
      CellUnknown (dataFaceFlux n₂ F) ∧
      ∀ θ, dataFaceFlux n₂ F θ = dataFaceFlux n₁ (liftFlux A n₁ u₁) θ -
        dataFaceFlux n₂ (liftFlux A n₂ u₂) θ +
          dataFaceFlux (n₂ - n₁) (liftFlux A n₁ u₁) θ -
            dataSourcePrimitive (dataDiffSource A n₁ n₂ u₁) (θ, 0) := by
  dsimp only
  let F₁ := liftFlux A n₁ u₁
  let F₂ := liftFlux A n₂ u₂
  let K := dataSourcePrimitive (dataDiffSource A n₁ n₂ u₁)
  let F := fun i => liftFlux A n₂ (u₁ - u₂) i + dataBulkCorrection A n₁ n₂ u₁ i
  let P := fun i z => n₂ i • K z
  let T := fun i => F₁ i - F₂ i - P i
  have hs₂ : CylinderSmooth u₂ := ⟨hu₂.1, hu₂.2.1⟩
  have hEq (i : Fin d) : EqOn (F i) (T i) (cylinder d) := comparison_eqOn A n₁ n₂ hs₁ hs₂ i
  obtain ⟨hdiv, hCell⟩ := comparison_total_trace hA hn₂ hs₁ hu₂ hP₁ hP₂ hdec₁
  have hface : dataFaceFlux n₂ F = dataFaceFlux n₂ T := by
    funext θ
    exact Finset.sum_congr rfl fun i _ => congrArg (fun v => n₂ i • v)
      (hEq i (show (θ, (0 : ℝ)) ∈ cylinder d from by simp [cylinder]))
  refine ⟨fun θ t ht => (div_eqOn hEq n₂ θ t ht).trans (hdiv θ t ht), ?_, ?_⟩
  · change CellUnknown (dataFaceFlux n₂ F)
    rw [hface]
    exact hCell
  · intro θ
    change dataFaceFlux n₂ F θ = _
    rw [hface]
    exact comparison_face n₁ n₂ hn₂ F₁ F₂ K θ

/-- Comparison at a shared boundary phase with the complete ambient flux.
SZ17 L570–605, L881–923 and L1736–1743. -/
public theorem DataDifferenceEquation.proof : DataDifferenceEquation.Stmt := by
  intro d m A n₁ n₂ u₁ u₂ κ η hA hn₁ hn₂ hκ hk _ hη hu₁ hP₁ hu₂ hP₂ hjet
  have hs₁ : CylinderSmooth u₁ := ⟨hu₁.1, hu₁.2.1⟩
  obtain ⟨hdec₁, hdecθ⟩ := profile_rapid hκ hk hη hjet
  have hdec₂ := direction_rapid hn₁ hs₁ hdec₁ hdecθ n₂
  obtain ⟨hh, hhr⟩ := comparison_source hA n₁ n₂ hs₁ hdec₁
  obtain ⟨hdiv, hCell, hface⟩ := comparison_conormal hA hn₂ hs₁ hu₂ hP₁ hP₂ hdec₁
  exact ⟨liftClass_sub hs₁ hu₂ hdec₂,
    comparison_flux hA n₁ n₂ hs₁ hdec₁ hdec₂ (comparison_primitive hh hhr)
      (primitive_rapid hh.smooth hhr),
    fun θ t ht => by
      have h := primitive_integrable hh.smooth hhr 0 θ ht
      simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply] at h
      exact (continuousMultilinearCurryFin0 ℝ (Point d × ℝ) (Value m)).symm.integrable_comp_iff.mp h,
    fun θ t ht => ⟨primitive_depth hh.smooth hhr θ ht, hdiv θ t ht⟩, hCell, hface⟩

private def FiniteJet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (B : ℝ) (f : Point d × ℝ → E) (z : Point d × ℝ) : Prop :=
  ∀ r ≤ k, ‖iteratedFDeriv ℝ r f z‖ ≤ B

private theorem FiniteJet.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {B C : ℝ} {f : Point d × ℝ → E} {z : Point d × ℝ}
    (h : FiniteJet k B f z) (hBC : B ≤ C) : FiniteJet k C f z :=
  fun r hr => (h r hr).trans hBC

private theorem FiniteJet.mono_order {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k l : ℕ} {B : ℝ} {f : Point d × ℝ → E} {z : Point d × ℝ}
    (h : FiniteJet k B f z) (hlk : l ≤ k) : FiniteJet l B f z :=
  fun r hr => h r (hr.trans hlk)

private theorem FiniteJet.map {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {B : ℝ} {f : Point d × ℝ → E}
    {z : Point d × ℝ} (h : FiniteJet k B f z) (hf : ContDiffAt ℝ ∞ f z) (L : E →L[ℝ] F) :
    FiniteJet k (‖L‖ * B) (fun y => L (f y)) z := fun r hr =>
  (L.norm_iteratedFDeriv_comp_left hf (by simp : (r : ℕ∞ω) ≤ (∞ : ℕ∞ω))).trans
    (mul_le_mul_of_nonneg_left (h r hr) (norm_nonneg _))

private theorem FiniteJet.sum {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {B : ℝ} {z : Point d × ℝ} (S : Finset I) {f : I → Point d × ℝ → E}
    (h : ∀ i ∈ S, FiniteJet k B (f i) z) (hf : ∀ i ∈ S, ContDiffAt ℝ ∞ (f i) z) :
    FiniteJet k ((S.card : ℝ) * B) (fun y => ∑ i ∈ S, f i y) z := by
  intro r hr
  rw [iteratedFDeriv_fun_sum_apply (fun i hi => (hf i hi).of_le (by simp))]
  exact (norm_sum_le _ _).trans (by
    simpa only [Finset.sum_const, nsmul_eq_mul] using (Finset.sum_le_sum fun i hi => h i hi r hr))

private theorem FiniteJet.sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {B C : ℝ} {f g : Point d × ℝ → E} {z : Point d × ℝ}
    (h : FiniteJet k B f z) (h' : FiniteJet k C g z)
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) :
    FiniteJet k (B + C) (f - g) z := by
  intro r hr
  rw [iteratedFDeriv_sub_apply (hf.of_le (by simp)) (hg.of_le (by simp))]
  exact (norm_sub_le _ _).trans (add_le_add (h r hr) (h' r hr))

private theorem FiniteJet.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {B C : ℝ} {f g : Point d × ℝ → E} {z : Point d × ℝ}
    (h : FiniteJet k B f z) (h' : FiniteJet k C g z)
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) :
    FiniteJet k (B + C) (fun y => f y + g y) z := by
  intro r hr
  rw [fun_iteratedFDeriv_add_apply (hf.of_le (by simp)) (hg.of_le (by simp))]
  exact (norm_add_le _ _).trans (add_le_add (h r hr) (h' r hr))

private theorem FiniteJet.direction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {B : ℝ} {f : Point d × ℝ → E} {z : Point d × ℝ}
    (h : FiniteJet (k + 1) B f z) (hf : ContDiffAt ℝ ∞ f z) (v : Point d × ℝ) :
    FiniteJet k (‖v‖ * B) (fun y => fderiv ℝ f y v) z := by
  intro r hr
  refine (norm_iteratedFDeriv_clm_apply_const
    (hf.fderiv_right (by simp) : ContDiffAt ℝ ∞ (fderiv ℝ f) z)
    (by simp)).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_mul_of_nonneg_left (h (r + 1) (Nat.succ_le_succ hr)) (norm_nonneg _)

private theorem FiniteJet.smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {B C : ℝ} {f : Point d × ℝ → ℝ} {g : Point d × ℝ → E} {z : Point d × ℝ}
    (h : FiniteJet k B f z) (h' : FiniteJet k C g z)
    (hf : CylinderSmooth f) (hg : CylinderSmooth g) (hz : z ∈ cylinder d) :
    FiniteJet k ((2 : ℝ) ^ k * (B * C)) (fun y => f y • g y) z := by
  intro r hr
  have hB := (norm_nonneg _).trans (h 0 (Nat.zero_le _))
  have hC := (norm_nonneg _).trans (h' 0 (Nat.zero_le _))
  obtain ⟨U, hU, hsub, hu⟩ := hf.smooth
  obtain ⟨V, hV, hsub', hv⟩ := hg.smooth
  have hW := hU.inter hV
  have hz' : z ∈ U ∩ V := ⟨hsub hz, hsub' hz⟩
  have hb := norm_iteratedFDerivWithin_smul_le (hu.mono inter_subset_left)
    (hv.mono inter_subset_right) hW.uniqueDiffOn hz' (by simp : (r : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  simp_rw [iteratedFDerivWithin_of_isOpen _ hW hz'] at hb
  refine hb.trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * (B * C) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (h j (hj'.trans hr))
        (h' (r - j) ((Nat.sub_le _ _).trans hr)) (norm_nonneg _) hB) (Nat.cast_nonneg _)
    _ = (2 : ℝ) ^ r * (B * C) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hr) (mul_nonneg hB hC)

private theorem norm_shift_le {n : Point d} (hn : ‖n‖ = 1) : ‖shift n‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro z
  change ‖z.1 - z.2 • n‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, hn, mul_one, two_mul]
  exact add_le_add (le_max_left _ _) (le_max_right _ _)

private theorem norm_shift_sub (n₁ n₂ : Point d) : ‖shift n₁ - shift n₂‖ ≤ ‖n₁ - n₂‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  change ‖(z.1 - z.2 • n₁) - (z.1 - z.2 • n₂)‖ ≤ _
  rw [show (z.1 - z.2 • n₁) - (z.1 - z.2 • n₂) = -(z.2 • (n₁ - n₂)) by rw [smul_sub]; abel,
    norm_neg, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)

private theorem coefficient_ambient {M : ℝ} {A : Coeff d m} (hA : SmoothCoefficients A)
    (hM : CoefficientBound 3 M A) (i j : Fin d) (α β : Fin m)
    (r : ℕ) (hr : r ≤ 3) (y : Point d) :
    ‖iteratedFDeriv ℝ r (coeffEntry A i j α β) y‖ ≤ M := by
  obtain ⟨x, hx, k, rfl⟩ := TorusCellRepresentative.proof d y
  rw [periodic_jet (coeff_smooth hA i j α β).2 r x k]
  exact hM r hr x hx i j α β

private theorem shifted_coefficient_jet {a : Point d → ℝ} (ha : TorusSmooth a) {M : ℝ}
    (hM : ∀ r ≤ 3, ∀ y, ‖iteratedFDeriv ℝ r a y‖ ≤ M) {n : Point d} (hn : ‖n‖ = 1)
    (z : Point d × ℝ) : FiniteJet 3 (8 * M) (fun y => a (shift n y)) z := by
  intro r hr
  change ‖iteratedFDeriv ℝ r (a ∘ shift n) z‖ ≤ _
  rw [(shift n).iteratedFDeriv_comp_right ha.1 z (by simp)]
  refine ((iteratedFDeriv ℝ r a (shift n z)).norm_compContinuousLinearMap_le _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hM₀ := (norm_nonneg _).trans (hM 0 (by decide) (shift n z))
  calc
    _ ≤ M * (2 : ℝ) ^ r := mul_le_mul (hM r hr _) (pow_le_pow_left₀ (norm_nonneg _) (norm_shift_le hn) _)
      (by positivity) hM₀
    _ ≤ 8 * M := by
      rw [mul_comm 8]
      exact mul_le_mul_of_nonneg_left (by
        simpa only [show (2 : ℝ) ^ (3 : ℕ) = 8 by norm_num] using
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr)) hM₀

private theorem shifted_coefficient_error {a : Point d → ℝ} (ha : TorusSmooth a)
    {M : ℝ} (hM : ∀ r ≤ 3, ∀ y, ‖iteratedFDeriv ℝ r a y‖ ≤ M)
    {n₁ n₂ : Point d} (hn₁ : ‖n₁‖ = 1) {z : Point d × ℝ} (hz : 0 ≤ z.2) :
    FiniteJet 1 (2 * M * ‖n₁ - n₂‖ * (1 + z.2))
      (fun x => a (shift n₁ x) - a (shift n₂ x)) z := by
  let δ := ‖n₁ - n₂‖
  have hM₀ := (norm_nonneg _).trans (hM 0 (by decide) (shift n₁ z))
  have ht : ‖shift n₁ z - shift n₂ z‖ = z.2 * δ := by
    change ‖(z.1 - z.2 • n₁) - (z.1 - z.2 • n₂)‖ = _
    rw [show (z.1 - z.2 • n₁) - (z.1 - z.2 • n₂) = -(z.2 • (n₁ - n₂)) by rw [smul_sub]; abel,
      norm_neg, norm_smul, Real.norm_of_nonneg hz]
  have hb (y : Point d) : ‖fderiv ℝ a y‖ ≤ M := by rw [← norm_iteratedFDeriv_one]; exact hM 1 (by decide) y
  intro r hr
  interval_cases r
  · rw [norm_iteratedFDeriv_zero]
    have h := (convex_univ : Convex ℝ (univ : Set (Point d))).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => ha.1.contDiffAt.differentiableAt (by simp)) (fun y _ => hb y) (mem_univ (shift n₂ z))
      (mem_univ (shift n₁ z))
    rw [ht] at h
    refine h.trans ?_
    dsimp only [δ]
    nlinarith [mul_nonneg hM₀ (norm_nonneg (n₁ - n₂)),
      mul_nonneg hz (mul_nonneg hM₀ (norm_nonneg (n₁ - n₂)))]
  · rw [norm_iteratedFDeriv_one]
    change ‖fderiv ℝ (fun y => (a ∘ shift n₁) y - (a ∘ shift n₂) y) z‖ ≤ _
    rw [fderiv_fun_sub
      ((ha.1.comp (shift n₁).contDiff).contDiffAt.differentiableAt (by simp))
      ((ha.1.comp (shift n₂).contDiff).contDiffAt.differentiableAt (by simp))]
    change ‖fderiv ℝ (a ∘ shift n₁) z - fderiv ℝ (a ∘ shift n₂) z‖ ≤ _
    rw [fderiv_comp z (ha.1.contDiffAt.differentiableAt (by simp)) (shift n₁).differentiableAt,
      fderiv_comp z (ha.1.contDiffAt.differentiableAt (by simp)) (shift n₂).differentiableAt,
      (shift n₁).fderiv, (shift n₂).fderiv]
    let L₁ := fderiv ℝ a (shift n₁ z)
    let L₂ := fderiv ℝ a (shift n₂ z)
    have hL : ‖L₁ - L₂‖ ≤ M * (z.2 * δ) := by
      have h := (convex_univ : Convex ℝ (univ : Set (Point d))).norm_image_sub_le_of_norm_fderiv_le
        (fun y _ => (ha.1.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))).contDiffAt.differentiableAt (by simp))
        (fun y _ => by rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact hM 2 (by decide) y)
        (mem_univ (shift n₂ z)) (mem_univ (shift n₁ z))
      rwa [ht] at h
    change ‖L₁.comp (shift n₁) - L₂.comp (shift n₂)‖ ≤ _
    rw [show L₁.comp (shift n₁) - L₂.comp (shift n₂) =
        (L₁ - L₂).comp (shift n₁) + L₂.comp (shift n₁ - shift n₂) by
      apply ContinuousLinearMap.ext
      intro x
      simp [ContinuousLinearMap.comp_apply]]
    refine (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
      (ContinuousLinearMap.opNorm_comp_le _ _)) |>.trans ?_
    refine (add_le_add (mul_le_mul hL (norm_shift_le hn₁) (norm_nonneg _) (by positivity))
      (mul_le_mul (hb _) (norm_shift_sub n₁ n₂) (norm_nonneg _) hM₀)).trans ?_
    nlinarith [mul_nonneg hM₀ (norm_nonneg (n₁ - n₂))]


private theorem direction_gap {n₁ n₂ : Point d} (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1) (i : Fin d) :
    ‖direction n₁ i - direction n₂ i‖ ≤ 2 * ‖n₁ - n₂‖ := by
  have h₁ : ‖n₁ i‖ ≤ 1 := (PiLp.norm_apply_le n₁ i).trans_eq hn₁
  have hδ : ‖n₁ i - n₂ i‖ ≤ ‖n₁ - n₂‖ := PiLp.norm_apply_le (n₁ - n₂) i
  have hinner (n : Point d) : inner ℝ n (basis i) = n i := by simp [basis, EuclideanSpace.inner_single_right]
  have he : project n₁ (basis i) - project n₂ (basis i) =
      (n₂ i - n₁ i) • n₂ + n₁ i • (n₂ - n₁) := by
    simp only [project, hinner, sub_smul, smul_sub]
    abel
  change max ‖project n₁ (basis i) - project n₂ (basis i)‖ ‖-n₁ i - (-n₂ i)‖ ≤ _
  apply max_le
  · rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, hn₂, mul_one, norm_sub_rev (n₂ i) (n₁ i),
      norm_sub_rev n₂ n₁, two_mul]
    exact add_le_add hδ (mul_le_of_le_one_left (norm_nonneg _) h₁)
  · rw [show -n₁ i - -n₂ i = -(n₁ i - n₂ i) by ring, norm_neg]
    linarith [norm_nonneg (n₁ - n₂)]

private theorem directional_profile_jet {n : Point d} {u : LiftFunction d m}
    (hn : ‖n‖ = 1) (hu : CylinderSmooth u) {z : Point d × ℝ} (hz : z ∈ cylinder d)
    {k : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (hp : ∀ i, FiniteJet k D (liftDerivs [some i] u) z)
    (hg : ∀ i, FiniteJet k D (liftDeriv n i u) z) (v : Point d × ℝ) :
    FiniteJet k (2 * d * (‖v‖ * D)) (fun x => fderiv ℝ u x v) z := by
  let S (c : ℝ) := c • ContinuousLinearMap.id ℝ (Value m)
  have hS (c : ℝ) : ‖S c‖ ≤ ‖c‖ := by
    rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_id_le)
  have hv : v = (∑ i, v.1 i • liftAxis (some i)) + (-v.2) • ∑ i, n i • direction n i := by
    have h₁ : (∑ i, v.1 i • liftAxis (some i)) = (v.1, 0) := by
      apply Prod.ext
      · change (ContinuousLinearMap.fst ℝ (Point d) ℝ) _ = _
        rw [map_sum]; exact coord_sum v.1
      · change (ContinuousLinearMap.snd ℝ (Point d) ℝ) _ = _
        rw [map_sum]; simp [liftAxis]
    rw [h₁, normal_directions n hn]
    simp
  let U := fun x => ∑ i, S (v.1 i) (liftDerivs [some i] u x)
  let Q := fun x => ∑ i, S (n i) (liftDeriv n i u x)
  have he : (fun x => fderiv ℝ u x v) = fun x => U x + S (-v.2) (Q x) := by
    funext x
    conv_lhs => rw [hv]
    simp only [map_add, map_sum, map_smul, U, Q, S, smul_apply, ContinuousLinearMap.id_apply,
      liftDerivs]
    rw [Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    exact smul_comm (-v.2) (n j) (liftDeriv n j u x)
  have hUS i : CylinderSmooth (fun x => S (v.1 i) (liftDerivs [some i] u x)) :=
    (hu.direction (liftAxis (some i))).map _
  have hQS i : CylinderSmooth (fun x => S (n i) (liftDeriv n i u x)) :=
    (hu.direction (direction n i)).map _
  have hU : FiniteJet k ((d : ℝ) * (‖v‖ * D)) U z := by
    have hh (i : Fin d) : FiniteJet k (‖v‖ * D) (fun x => S (v.1 i) (liftDerivs [some i] u x)) z :=
      ((hp i).map (smoothNear_at (hu.direction (liftAxis (some i))).smooth hz) (S (v.1 i))).mono
        (mul_le_mul_of_nonneg_right ((hS _).trans ((PiLp.norm_apply_le v.1 i).trans (le_max_left _ _))) hD)
    simpa only [Finset.card_univ, Fintype.card_fin] using
      FiniteJet.sum Finset.univ (fun i _ => hh i) (fun i _ => smoothNear_at (hUS i).smooth hz)
  have hQ : FiniteJet k ((d : ℝ) * D) Q z := by
    have hh (i : Fin d) : FiniteJet k D (fun x => S (n i) (liftDeriv n i u x)) z :=
      ((hg i).map (smoothNear_at (hu.direction (direction n i)).smooth hz) (S (n i))).mono
        (mul_le_of_le_one_left hD ((hS _).trans ((PiLp.norm_apply_le n i).trans_eq hn)))
    simpa only [Finset.card_univ, Fintype.card_fin] using
      FiniteJet.sum Finset.univ (fun i _ => hh i) (fun i _ => smoothNear_at (hQS i).smooth hz)
  have hu' := CylinderSmooth.sum Finset.univ (fun i _ => hUS i)
  have hq' := CylinderSmooth.sum Finset.univ (fun i _ => hQS i)
  have hq'' : FiniteJet k (d * (‖v‖ * D)) (fun x => S (-v.2) (Q x)) z := by
    refine (hQ.map (smoothNear_at hq'.smooth hz) (S (-v.2))).mono ?_
    calc
      _ ≤ ‖v‖ * ((d : ℝ) * D) := mul_le_mul_of_nonneg_right
        ((hS _).trans (by rw [norm_neg]; exact le_max_right _ _)) (by positivity)
      _ = _ := by ring
  rw [he]
  convert hU.add hq'' (smoothNear_at hu'.smooth hz)
    (smoothNear_at (hq'.map (S (-v.2))).smooth hz) using 1
  ring

private theorem entryMap_bound (α β : Fin m) : ‖entryMap α β‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  change ‖v β • basis α‖ ≤ _
  rw [norm_smul, show ‖basis α‖ = 1 by simp [basis], mul_one, one_mul]
  exact PiLp.norm_apply_le v β

private theorem finite_flux_terms {k : ℕ} {B C : ℝ} {z : Point d × ℝ} (hz : z ∈ cylinder d)
    (hC : 0 ≤ C)
    {a : Fin d → Fin m → Fin m → Point d × ℝ → ℝ} {g : Fin d → LiftFunction d m}
    (hs : ∀ j α β, CylinderSmooth (a j α β)) (hg : ∀ j, CylinderSmooth (g j))
    (ha : ∀ j α β, FiniteJet k B (a j α β) z) (hj : ∀ j, FiniteJet k C (g j) z) :
    FiniteJet k ((d : ℝ) * m * m * (2 ^ k * (B * C)))
      (fun x => ∑ j, ∑ α, ∑ β, a j α β x • entryMap α β (g j x)) z := by
  have hs' j α β := (hs j α β).smul ((hg j).map (entryMap α β))
  have hb j α β := (ha j α β).smul
    (((hj j).map (smoothNear_at (hg j).smooth hz) (entryMap α β)).mono
      (mul_le_of_le_one_left hC (entryMap_bound α β)))
    (hs j α β) ((hg j).map (entryMap α β)) hz
  have he j α := FiniteJet.sum Finset.univ (fun β _ => hb j α β)
    (fun β _ => smoothNear_at (hs' j α β).smooth hz)
  have h₂ j := FiniteJet.sum Finset.univ (fun α _ => he j α) (fun α _ =>
    smoothNear_at (CylinderSmooth.sum Finset.univ (fun β _ => hs' j α β)).smooth hz)
  have h₃ := FiniteJet.sum Finset.univ (fun j _ => h₂ j) (fun j _ =>
    smoothNear_at (CylinderSmooth.sum Finset.univ (fun α _ =>
      CylinderSmooth.sum Finset.univ (fun β _ => hs' j α β))).smooth hz)
  have heq : (d : ℝ) * m * m * (2 ^ k * (B * C)) =
      ((Finset.univ : Finset (Fin d)).card : ℝ) *
        (((Finset.univ : Finset (Fin m)).card : ℝ) *
          (((Finset.univ : Finset (Fin m)).card : ℝ) * (2 ^ k * (B * C)))) := by
    simp only [Finset.card_univ, Fintype.card_fin]
    ring
  rwa [heq]


private def fluxFactor (d m : ℕ) (M B : ℝ) : ℝ := 64 * d * m * m * M * B

private theorem finite_reference_flux {A : Coeff d m} (hA : SmoothCoefficients A)
    {n : Point d} (hn : ‖n‖ = 1) {u : LiftFunction d m} (hs : CylinderSmooth u)
    {M B κ η : ℝ} (hM : CoefficientBound 3 M A) (hB : 0 ≤ B) (hκ : 0 < κ)
    (hp : DataProfileJet n u κ η 3 4 B) {z : Point d × ℝ} (hz : z ∈ cylinder d) (i : Fin d) :
    FiniteJet 3 (fluxFactor d m M B * forcingWeight κ η z.2) (liftFlux A n u i) z := by
  have ht : 0 ≤ z.2 := hz
  rw [flux_sum]
  have hpos : 0 ≤ B * forcingWeight κ η z.2 := by
    unfold forcingWeight layerWeight
    positivity
  have hh := finite_flux_terms (g := fun j => liftDeriv n j u) hz hpos
    (fun j α β => shift_smooth (coeff_smooth hA i j α β) n)
    (fun j => hs.direction (direction n j))
    (fun j α β => shifted_coefficient_jet (coeff_smooth hA i j α β)
      (fun r hr y => coefficient_ambient hA hM i j α β r hr y) hn z)
    (fun j r hr => by simpa [forcingWeight, layerWeight, mul_assoc] using (hp r hr z.1 z.2 ht).1 j)
  convert hh using 1
  unfold fluxFactor
  ring

private theorem finite_source {A : Coeff d m} (hA : SmoothCoefficients A)
    {n₁ n₂ : Point d} (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1)
    {u : LiftFunction d m} (hs : CylinderSmooth u)
    {M B κ η : ℝ} (hM : CoefficientBound 3 M A) (hM₀ : 0 ≤ M) (hB : 0 ≤ B) (hκ : 0 < κ)
    (hp : DataProfileJet n₁ u κ η 3 4 B) {z : Point d × ℝ} (hz : z ∈ cylinder d) :
    FiniteJet 2 (2 * d * fluxFactor d m M B * ‖n₁ - n₂‖ * forcingWeight κ η z.2)
      (dataDiffSource A n₁ n₂ u) z := by
  let F := liftFlux A n₁ u
  let v := fun i => direction n₁ i - direction n₂ i
  have he : dataDiffSource A n₁ n₂ u = fun x => ∑ i, fderiv ℝ (F i) x (v i) := by
    funext x
    simp only [dataDiffSource, Pi.sub_apply, dataLiftDiv, ← Finset.sum_sub_distrib, v, map_sub]
    rfl
  rw [he]
  have ht : 0 ≤ z.2 := hz
  have hpos : 0 ≤ fluxFactor d m M B * forcingWeight κ η z.2 := by
    unfold fluxFactor forcingWeight layerWeight
    positivity
  have hF := flux_smooth hA n₁ hs
  have hb (i : Fin d) := ((finite_reference_flux hA hn₁ hs hM hB hκ hp hz i).direction
    (smoothNear_at (hF i).smooth hz) (v i)).mono
    (mul_le_mul_of_nonneg_right (direction_gap hn₁ hn₂ i) hpos)
  have hh := FiniteJet.sum Finset.univ (fun i _ => hb i)
    (fun i _ => smoothNear_at ((hF i).direction (v i)).smooth hz)
  convert hh using 1
  simp only [Finset.card_univ, Fintype.card_fin]
  ring

private theorem finite_flux_error {A : Coeff d m} (hA : SmoothCoefficients A)
    {n₁ n₂ : Point d} (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1)
    {u : LiftFunction d m} (hs : CylinderSmooth u)
    {M B κ η : ℝ} (hM : CoefficientBound 3 M A) (hM₀ : 0 ≤ M) (hB : 0 ≤ B)
    (hκ : 0 < κ) (hk : κ ≤ 1) (hη : 0 < η) (hη₁ : η < 1)
    (hp : DataProfileJet n₁ u κ η 3 4 B) {z : Point d × ℝ} (hz : z ∈ cylinder d) (i : Fin d) :
    FiniteJet 1 ((4 + 64 * d) * d * m * m * M * B * ‖n₁ - n₂‖ * κ ^ (-η) *
      layerWeight κ 3 z.2) (dataDiffFlux A n₁ n₂ u i) z := by
  have ht : 0 ≤ z.2 := hz
  let A₁ j α β := fun x => coeffEntry A i j α β (shift n₁ x)
  let A₂ j α β := fun x => coeffEntry A i j α β (shift n₂ x)
  let g₁ := fun j => liftDeriv n₁ j u
  let g₂ := fun j x => fderiv ℝ u x (direction n₁ j - direction n₂ j)
  let f₁ := fun x => ∑ j, ∑ α, ∑ β, (A₁ j α β - A₂ j α β) x • entryMap α β (g₁ j x)
  let f₂ := fun x => ∑ j, ∑ α, ∑ β, A₂ j α β x • entryMap α β (g₂ j x)
  have he₂ (j : Fin d) : g₂ j = liftDeriv n₁ j u - liftDeriv n₂ j u :=
    funext fun x => (fderiv ℝ u x).map_sub _ _
  have he : dataDiffFlux A n₁ n₂ u i = fun x => f₁ x + f₂ x := by
    funext x
    simp only [dataDiffFlux, flux_sum A n₁, flux_sum A n₂, f₁, f₂, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, A₁, A₂, g₁, he₂, Pi.sub_apply, sub_smul, map_sub, smul_sub]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro α _
    apply Finset.sum_congr rfl
    intro β _
    abel
  have ha₁ j α β := shift_smooth (coeff_smooth hA i j α β) n₁
  have ha₂ j α β := shift_smooth (coeff_smooth hA i j α β) n₂
  have hg₁ j := hs.direction (direction n₁ j)
  have hg₂ j := hs.direction (direction n₁ j - direction n₂ j)
  let D := B * κ ^ (-η) * layerWeight κ 4 z.2
  have hD : 0 ≤ D := by unfold D layerWeight; positivity
  have hP (j : Fin d) : FiniteJet 1 D (liftDerivs [some j] u) z :=
    fun r hr => (hp r (hr.trans (by decide)) z.1 z.2 ht).2 j
  have hR (j : Fin d) : FiniteJet 1 (B * forcingWeight κ η z.2) (g₁ j) z :=
    fun r hr => by simpa [g₁, forcingWeight, layerWeight, mul_assoc] using
      (hp r (hr.trans (by decide)) z.1 z.2 ht).1 j
  have hRD (j : Fin d) : FiniteJet 1 D (g₁ j) z := (hR j).mono (by
    have hnum : (1 + z.2) ^ (η - 1) ≤ κ ^ (-η) :=
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith : η - 1 ≤ 0)).trans
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hκ hk (by linarith))
    simpa only [D, forcingWeight, mul_assoc] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hB)
        (layerWeight_nonneg hκ.le ht 4))
  have hGap (j : Fin d) : FiniteJet 1 (4 * d * ‖n₁ - n₂‖ * D) (g₂ j) z := by
    refine (directional_profile_jet hn₁ hs hz hD hP hRD _).mono ?_
    calc
      _ ≤ 2 * d * ((2 * ‖n₁ - n₂‖) * D) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (direction_gap hn₁ hn₂ j) hD) (by positivity)
      _ = _ := by ring
  have hG₁ := finite_flux_terms (g := g₁) hz (show 0 ≤ B * forcingWeight κ η z.2 by
      unfold forcingWeight layerWeight; positivity)
    (fun j α β => (ha₁ j α β).sub (ha₂ j α β)) hg₁
    (fun j α β => shifted_coefficient_error (coeff_smooth hA i j α β)
      (fun r hr y => coefficient_ambient hA hM i j α β r hr y) hn₁ ht) hR
  have hG₂ := finite_flux_terms (g := g₂) hz (show 0 ≤ 4 * d * ‖n₁ - n₂‖ * D by positivity) ha₂ hg₂
    (fun j α β => (shifted_coefficient_jet (coeff_smooth hA i j α β)
      (fun r hr y => coefficient_ambient hA hM i j α β r hr y) hn₂ z).mono_order (by decide)) hGap
  have hf₁ := CylinderSmooth.sum Finset.univ fun j _ => CylinderSmooth.sum Finset.univ fun α _ =>
    CylinderSmooth.sum Finset.univ fun β _ => ((ha₁ j α β).sub (ha₂ j α β)).smul ((hg₁ j).map (entryMap α β))
  have hf₂ := CylinderSmooth.sum Finset.univ fun j _ => CylinderSmooth.sum Finset.univ fun α _ =>
    CylinderSmooth.sum Finset.univ fun β _ => (ha₂ j α β).smul ((hg₂ j).map (entryMap α β))
  rw [he]
  refine (hG₁.add hG₂ (smoothNear_at hf₁.smooth hz) (smoothNear_at hf₂.smooth hz)).mono ?_
  have hW := forcingWeight_loss hκ hk hη hη₁.le ht
  have hL := layerWeight_mono hκ.le ht (by norm_num : (3 : ℝ) ≤ 4)
  let Q := (d : ℝ) * m * m * M * B * ‖n₁ - n₂‖
  have hQ : 0 ≤ Q := by unfold Q; positivity
  calc
    _ = (4 * Q) * ((1 + z.2) * forcingWeight κ η z.2) +
        (64 * (d : ℝ) * Q) * (κ ^ (-η) * layerWeight κ 4 z.2) := by unfold Q D; ring
    _ ≤ (4 * Q) * (κ ^ (-η) * layerWeight κ 3 z.2) +
        (64 * (d : ℝ) * Q) * (κ ^ (-η) * layerWeight κ 3 z.2) :=
      add_le_add (mul_le_mul_of_nonneg_left hW (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL (by positivity)) (by positivity))
    _ = _ := by unfold Q; ring


private theorem primitive_finite_jet {H : LiftFunction d m} (hh : CylinderSmooth H) (hr : Rapid H)
    {D κ η : ℝ} (hD : 0 ≤ D) (hκ : 0 < κ) (hη : 0 < η) (hη' : η < 1)
    (hb : ∀ z ∈ cylinder d, FiniteJet 2 (D * forcingWeight κ η z.2) H z)
    {z : Point d × ℝ} (hz : z ∈ cylinder d) :
    FiniteJet 2 (D * (∫ a in Ioi 0, comparisonKernel η 2 1 a) * κ ^ (-η) * layerWeight κ 2 z.2)
      (dataSourcePrimitive H) z := by
  intro r hj
  obtain ⟨V, _, hV, _, hw⟩ := primitive_local hh.smooth hr hz
  rw [hw r z hV, norm_neg]
  have ht : 0 ≤ z.2 := hz
  obtain ⟨hi, htail⟩ := integral_comparison_tail hη hη' hκ ht
  calc
    _ ≤ ∫ a in Ioi z.2, ‖iteratedFDeriv ℝ r H (z.1, a)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ a in Ioi z.2, D * forcingWeight κ η a :=
      setIntegral_mono_on (primitive_integrable hh.smooth hr r z.1 ht).norm
        (hi.const_mul D) measurableSet_Ioi (fun a ha => hb (z.1, a) (ht.trans ha.le) r hj)
    _ ≤ _ := by
      rw [integral_const_mul]
      convert mul_le_mul_of_nonneg_left htail hD using 1 <;> simp only [forcingWeight, layerWeight, mul_assoc]

private theorem stack_smooth {F : Fin d → LiftFunction d m} (hF : ∀ i, CylinderSmooth (F i)) :
    AEStronglyMeasurable (liftStack F) (cylinderMeasure d) := by
  have hc (i : Fin d × Fin m) : ContinuousOn (fun x => F i.1 x i.2) (cylinder d) := by
    obtain ⟨U, _, hsub, hf⟩ := (hF i.1).smooth
    exact (EuclideanSpace.proj i.2).continuous.comp_continuousOn (hf.continuousOn.mono hsub)
  have h : ContinuousOn (liftStack F) (cylinder d) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d × Fin m => ℝ)).comp_continuousOn (continuousOn_pi.mpr hc)
  rw [← Measure.restrict_eq_self_of_ae_mem (cylinder_ae d)]
  exact h.aestronglyMeasurable (measurableSet_le measurable_const measurable_snd)

private theorem norm_stack_bound {F : Fin d → LiftFunction d m} (z : Point d × ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hF : ∀ i, ‖F i z‖ ≤ C) :
    ‖liftStack F z‖ ≤ ((d : ℝ) * m + 1) * C := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin d × Fin m, C ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      change (F i.1 z i.2) ^ 2 ≤ C ^ 2
      simpa only [Real.norm_eq_abs, sq_abs] using
        pow_le_pow_left₀ (norm_nonneg _) ((PiLp.norm_apply_le (F i.1 z) i.2).trans (hF i.1)) 2
    _ = ((d : ℝ) * m) * C ^ 2 := by simp [Fintype.card_prod, Nat.cast_mul]
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ((d : ℝ) * m)]) (sq_nonneg _)

private theorem weighted_stack_bound {F : Fin d → LiftFunction d m} {C κ s : ℝ}
    (hC : 0 ≤ C) (hκ : 0 < κ) (hs : 0 < s) (hs' : s < 1)
    (hF : ∀ i, CylinderSmooth (F i))
    (hb : ∀ i z, z ∈ cylinder d → FiniteJet 1 (C * layerWeight κ 2 z.2) (F i) z) :
    DataWeightedFluxBound s F
      (((d : ℝ) * m + 1) * C * κ ^ (-s / 2) * Real.sqrt (∫ t in Ioi 0, comparisonKernel s 4 1 t)) := by
  have ha (j : Option (Fin d)) : ‖liftAxis j‖ = 1 := by
    cases j <;> simp [liftAxis, basis, Prod.norm_def]
  refine ⟨weighted_radial_bound (by positivity) hκ hs hs' (stack_smooth hF) ?_,
    fun j => weighted_radial_bound (by positivity) hκ hs hs'
      (stack_smooth fun i => (hF i).direction (liftAxis j)) ?_⟩
  · intro z hz
    rw [mul_assoc]
    exact norm_stack_bound z (mul_nonneg hC (layerWeight_nonneg hκ.le hz _)) fun i =>
      by simpa only [norm_iteratedFDeriv_zero] using hb i z hz 0 (by decide)
  · intro z hz
    rw [mul_assoc]
    refine norm_stack_bound z (mul_nonneg hC (layerWeight_nonneg hκ.le hz _)) fun i => ?_
    have h := (hb i z hz).direction (smoothNear_at (hF i).smooth hz) (liftAxis j) (k := 0)
      0 le_rfl
    simpa only [norm_iteratedFDeriv_zero, ha, one_mul, liftDerivs] using h

private theorem finite_face_bound {f : LiftFunction d m} (hf : CylinderSmooth f) {B : ℝ}
    (hb : ∀ θ, FiniteJet 2 B f (θ, 0)) : CellJetBound 2 B (fun θ => f (θ, 0)) := by
  have hword (w : List (Fin d)) : CylinderSmooth (liftDerivs (w.map some) f) := by
    induction w with
    | nil => exact hf
    | cons i w ih => exact ih.direction (liftAxis (some i))
  have he (w : List (Fin d)) :
      cellDerivs w (fun θ => f (θ, 0)) = fun θ => liftDerivs (w.map some) f (θ, 0) := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      rw [cellDerivs, ih]
      funext θ
      have hθ : HasFDerivAt (fun x : Point d => (x, (0 : ℝ)))
          ((ContinuousLinearMap.id ℝ (Point d)).prod (0 : Point d →L[ℝ] ℝ)) θ :=
        (hasFDerivAt_id θ).prodMk (hasFDerivAt_const 0 θ)
      have h := (smoothNear_at (hword w).smooth (show (θ, (0 : ℝ)) ∈ cylinder d from
        by simp [cylinder])).differentiableAt (by simp)
      exact congrArg (fun L : Point d →L[ℝ] Value m => L (basis i))
        (h.hasFDerivAt.comp θ hθ).fderiv
  have hj (w : List (Fin d)) (k : ℕ) (θ : Point d) (h : FiniteJet (k + w.length) B f (θ, 0)) :
      FiniteJet k B (liftDerivs (w.map some) f) (θ, 0) := by
    induction w generalizing k with
    | nil => exact h
    | cons i w ih =>
      have h' : FiniteJet (k + 1 + w.length) B f (θ, 0) := by
        simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm w.length 1] using h
      have h₀ := (ih (k + 1) h').direction
        (smoothNear_at (hword w).smooth (show (θ, (0 : ℝ)) ∈ cylinder d from by simp [cylinder]))
        (liftAxis (some i))
      simpa [List.map, liftDerivs, liftAxis, Prod.norm_def, basis] using h₀
  intro w hw θ
  rw [he]
  simpa only [norm_iteratedFDeriv_zero] using hj w 0 θ ((hb θ).mono_order (by simpa using hw)) 0 le_rfl

/-- Direct primitive and weighted comparison bounds. SZ17 L881–939 and
L1736–1743. The weighted norm is evaluated by dilation on the positive ray. -/
public theorem DataDifferenceBounds.proof : DataDifferenceBounds.Stmt := by
  intro d m s η M B hs hs' hη hη' hM₀ hB
  let J := ∫ t in Ioi (0 : ℝ), comparisonKernel η 2 1 t
  let S := Real.sqrt (∫ t in Ioi (0 : ℝ), comparisonKernel s 4 1 t)
  let Q := fluxFactor d m M B
  let Cg := (4 + 64 * (d : ℝ)) * d * m * m * M * B
  let Ch := 2 * (d : ℝ) * Q
  let Ck := Ch * J
  let Cx := Cg + Ck
  let Cf := (d : ℝ) * Q + Ck
  let Cw := ((d : ℝ) * m + 1) * Cx * S
  let C := 1 + Cx + Ch + Cf + Cw
  have hJ : 0 ≤ J := setIntegral_nonneg measurableSet_Ioi fun t ht => by
    have : 0 < t := ht
    unfold comparisonKernel
    positivity
  have hQ : 0 ≤ Q := by unfold Q fluxFactor; positivity
  have hCg : 0 ≤ Cg := by unfold Cg; positivity
  have hCh : 0 ≤ Ch := by unfold Ch; positivity
  have hCk : 0 ≤ Ck := by unfold Ck; positivity
  have hCx : 0 ≤ Cx := by unfold Cx; positivity
  have hCf : 0 ≤ Cf := by unfold Cf; positivity
  have hCw : 0 ≤ Cw := by unfold Cw S; positivity
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro A n₁ n₂ u κ hA hM hn₁ hn₂ hκ hk hu hjets hp
  let δ := ‖n₁ - n₂‖
  let L := δ * κ ^ (-η)
  let H := dataDiffSource A n₁ n₂ u
  let K := dataSourcePrimitive H
  let X := dataBulkCorrection A n₁ n₂ u
  have hL : 0 ≤ L := by unfold L δ; positivity
  have hδ := norm_nonneg (n₁ - n₂)
  have hu' : CylinderSmooth u := ⟨hu.1, hu.2.1⟩
  obtain ⟨hp₁, _⟩ := profile_rapid hκ hk hη' hjets
  obtain ⟨hh, hr⟩ := comparison_source hA n₁ n₂ hu' hp₁
  have hKs : CylinderSmooth K := comparison_primitive hh hr
  have hG (i : Fin d) : CylinderSmooth (dataDiffFlux A n₁ n₂ u i) :=
    (flux_smooth hA n₁ hu' i).sub (flux_smooth hA n₂ hu' i)
  have hH (z : Point d × ℝ) (hz : z ∈ cylinder d) :
      FiniteJet 2 ((Ch * δ) * forcingWeight κ η z.2) H z :=
    finite_source hA hn₁ hn₂ hu' hM hM₀ hB hκ hp hz
  have hK (z : Point d × ℝ) (hz : z ∈ cylinder d) :
      FiniteJet 2 (Ck * L * layerWeight κ 2 z.2) K z := by
    convert primitive_finite_jet hh hr (mul_nonneg hCh hδ) hκ hη hη' hH hz using 1
    unfold Ck L
    ring
  have hGe (i : Fin d) (z : Point d × ℝ) (hz : z ∈ cylinder d) :
      FiniteJet 1 (Cg * L * layerWeight κ 2 z.2) (dataDiffFlux A n₁ n₂ u i) z := by
    have hg := finite_flux_error hA hn₁ hn₂ hu' hM hM₀ hB hκ hk hη hη' hp hz i
    refine hg.mono ?_
    have h := mul_le_mul_of_nonneg_left
      (layerWeight_mono hκ.le hz (by norm_num : (2 : ℝ) ≤ 3)) (mul_nonneg hCg hL)
    simpa only [Cg, L, δ, mul_assoc] using h
  let P := fun i z => n₂ i • K z
  have hPs (i : Fin d) : CylinderSmooth (P i) :=
    hKs.map (n₂ i • ContinuousLinearMap.id ℝ (Value m))
  have hXs (i : Fin d) : CylinderSmooth (X i) := (hG i).sub (hPs i)
  have hproj (i : Fin d) (z : Point d × ℝ) (hz : z ∈ cylinder d) :
      FiniteJet 1 (Ck * L * layerWeight κ 2 z.2) (P i) z := by
    have h := ((hK z hz).mono_order (by decide : 1 ≤ 2)).map
      (smoothNear_at hKs.smooth hz) (n₂ i • ContinuousLinearMap.id ℝ (Value m))
    refine h.mono (mul_le_of_le_one_left ?_ ?_)
    · exact mul_nonneg (mul_nonneg hCk hL) (layerWeight_nonneg hκ.le hz _)
    · rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans
        ((PiLp.norm_apply_le n₂ i).trans_eq hn₂)
  have hX (i : Fin d) (z : Point d × ℝ) (hz : z ∈ cylinder d) :
      FiniteJet 1 (Cx * L * layerWeight κ 2 z.2) (X i) z := by
    have h := (hGe i z hz).sub (hproj i z hz) (smoothNear_at (hG i).smooth hz)
      (smoothNear_at (hPs i).smooth hz)
    change FiniteJet 1 (Cx * L * layerWeight κ 2 z.2) (dataDiffFlux A n₁ n₂ u i - P i) z
    simpa only [Cx, add_mul] using h
  have hw := weighted_stack_bound (mul_nonneg hCx hL) hκ hs hs' hXs hX
  have hsmall : 1 ≤ κ ^ (-η) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hκ hk (by linarith)
  let T := fun z : Point d × ℝ => (∑ i, (n₂ - n₁) i • liftFlux A n₁ u i z) - K z
  have hF := flux_smooth hA n₁ hu'
  have hf i := (hF i).map ((n₂ - n₁) i • ContinuousLinearMap.id ℝ (Value m))
  have hfs := CylinderSmooth.sum Finset.univ (fun i _ => hf i)
  have hT : CylinderSmooth T := hfs.sub hKs
  have hTb (θ : Point d) : FiniteJet 2 (Cf * L) T (θ, 0) := by
    have hz : (θ, (0 : ℝ)) ∈ cylinder d := by simp [cylinder]
    have hbase (i : Fin d) : FiniteJet 2 Q (liftFlux A n₁ u i) (θ, 0) := by
      simpa [Q, forcingWeight, layerWeight] using
        (finite_reference_flux hA hn₁ hu' hM hB hκ hp hz i).mono_order (by decide : 2 ≤ 3)
    have hf' (i : Fin d) : FiniteJet 2 (δ * Q) (fun z => (n₂ - n₁) i • liftFlux A n₁ u i z) (θ, 0) := by
      refine ((hbase i).map (smoothNear_at (hF i).smooth hz)
        ((n₂ - n₁) i • ContinuousLinearMap.id ℝ (Value m))).mono
        (mul_le_mul_of_nonneg_right ?_ hQ)
      rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans
        ((PiLp.norm_apply_le (n₂ - n₁) i).trans_eq (norm_sub_rev _ _))
    have h := FiniteJet.sum Finset.univ (fun i _ => hf' i)
      (fun i _ => smoothNear_at (hf i).smooth hz)
    have h' := h.sub (hK (θ, 0) hz) (smoothNear_at hfs.smooth hz) (smoothNear_at hKs.smooth hz)
    refine h'.mono ?_
    simp only [Finset.card_univ, Fintype.card_fin, layerWeight, mul_zero, add_zero, Real.one_rpow,
      mul_one, Cf, add_mul]
    have hδL : δ ≤ L := le_mul_of_one_le_right hδ hsmall
    nlinarith [mul_le_mul_of_nonneg_left hδL (mul_nonneg (Nat.cast_nonneg d) hQ)]
  have hClp : Cw ≤ C := by unfold C; linarith
  have hcf : Cf ≤ C := by unfold C; linarith
  have hpoint : Cx + Ch ≤ C := by unfold C; linarith
  have hscale : κ ^ (-(η + s / 2)) = κ ^ (-η) * κ ^ (-s / 2) := by
    rw [← Real.rpow_add hκ]
    congr 1
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ t ht
    have h := primitive_integrable hh.smooth hr 0 θ ht
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply] at h
    exact (continuousMultilinearCurryFin0 ℝ (Point d × ℝ) (Value m)).symm.integrable_comp_iff.mp h
  · intro i θ t ht
    have hz : (θ, t) ∈ cylinder d := ht
    have h₁ := hGe i (θ, t) hz 0 (by decide)
    have h₂ := hK (θ, t) hz 0 (by decide)
    have h₃ := mul_le_mul_of_nonneg_left (hH (θ, t) hz 0 (by decide)) (show 0 ≤ 1 + t by positivity)
    simp only [norm_iteratedFDeriv_zero] at h₁ h₂ h₃
    have h₄ : (1 + t) * ‖H (θ, t)‖ ≤ Ch * L * layerWeight κ 2 t := by
      refine h₃.trans ?_
      have hw' := (forcingWeight_loss hκ hk hη hη'.le ht).trans
        (mul_le_mul_of_nonneg_left (layerWeight_mono hκ.le ht (by norm_num : (2 : ℝ) ≤ 3)) (by positivity))
      simpa only [L, mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_left hw' (mul_nonneg hCh hδ)
    change ‖dataDiffFlux A n₁ n₂ u i (θ, t)‖ + ‖K (θ, t)‖ + (1 + t) * ‖H (θ, t)‖ ≤ _
    refine (add_le_add (add_le_add h₁ h₂) h₄).trans ?_
    simpa only [layerWeight, L, δ, Cx, add_mul, mul_assoc] using
      mul_le_mul_of_nonneg_right hpoint (mul_nonneg hL (layerWeight_nonneg hκ.le ht 2))
  · have hle : ((d : ℝ) * m + 1) * (Cx * L) * κ ^ (-s / 2) * S ≤
        C * δ * κ ^ (-(η + s / 2)) := by
      rw [hscale]
      calc
        _ = Cw * (δ * (κ ^ (-η) * κ ^ (-s / 2))) := by unfold Cw L; ring
        _ ≤ C * (δ * (κ ^ (-η) * κ ^ (-s / 2))) := mul_le_mul_of_nonneg_right hClp (by
          exact mul_nonneg hδ (mul_nonneg (Real.rpow_nonneg hκ.le _) (Real.rpow_nonneg hκ.le _)))
        _ = _ := by ring
    change DataWeightedFluxBound s X _
    exact ⟨⟨hw.1.1, hw.1.2.trans hle⟩, fun j => ⟨(hw.2 j).1, (hw.2 j).2.trans hle⟩⟩
  · change CellJetBound 2 _ (fun θ => T (θ, 0))
    intro w hw θ
    exact ((finite_face_bound hT hTb) w hw θ).trans (by
      simpa only [L, δ, mul_assoc] using mul_le_mul_of_nonneg_right hcf hL)

end BoundaryLayers
