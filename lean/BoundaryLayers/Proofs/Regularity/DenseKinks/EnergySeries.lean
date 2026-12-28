/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.DenseKinks.Setup
import BoundaryLayers.Proofs.Regularity.SlowBlock.Geometry
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Topology.Compactness.Lindelof

/-! Weighted mode pairings and exceptional parameters. -/

open Filter Set
open scoped ENNReal Topology

noncomputable section

namespace BoundaryLayers.DenseKinks

variable {α β F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

local notation "ℓ₂(" α ", " F ")" => lp (fun _ : α => F) 2

/-- Restriction to an injectively indexed set of modes. -/
@[expose] public def restrictModes (e : β → α) (he : Function.Injective e) :
    ℓ₂(α, F) →L[ℂ] ℓ₂(β, F) :=
  let L : ℓ₂(α, F) →ₗ[ℂ] ℓ₂(β, F) :=
    { toFun := fun x =>
        ⟨fun b => x (e b), memℓp_gen ((lp.memℓp x).summable (by norm_num)
          |>.comp_injective he)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  L.mkContinuous 1 fun x => by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    rw [← Real.rpow_natCast, ← Real.rpow_natCast]
    change ‖L x‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖x‖ ^ (2 : ℝ≥0∞).toReal
    rw [lp.norm_rpow_eq_tsum (by norm_num), lp.norm_rpow_eq_tsum (by norm_num)]
    apply tsum_comp_le_tsum_of_inj ((lp.memℓp x).summable (by norm_num))
      (fun _ => Real.rpow_nonneg (norm_nonneg _) _) he

public theorem restrictModes_apply (e : β → α) (he : Function.Injective e)
    (x : ℓ₂(α, F)) (b : β) : restrictModes e he x b = x (e b) := rfl

private def modeWeight (w : β → ℝ) {C : ℝ} (hC : 0 ≤ C) (hw : ∀ b, |w b| ≤ C) :
    ℓ₂(β, F) →L[ℂ] ℓ₂(β, F) :=
  lp.mapCLM 2 (fun b => (w b : ℂ) • ContinuousLinearMap.id ℂ F) hC fun b => by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    simpa using mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := F))
      (abs_nonneg (w b)) |>.trans (by simpa using hw b)

private theorem modeWeight_apply (w : β → ℝ) {C : ℝ} (hC : 0 ≤ C) (hw : ∀ b, |w b| ≤ C)
    (x : ℓ₂(β, F)) (b : β) : modeWeight w hC hw x b = (w b : ℂ) • x b := rfl

/-- The weighted real part of the Fourier pairing is a bounded real bilinear map. -/
public def modePairing (e : β → α) (he : Function.Injective e)
    (w : β → ℝ) {C : ℝ} (hC : 0 ≤ C) (hw : ∀ b, |w b| ≤ C) :
    ℓ₂(α, F) →L[ℝ] ℓ₂(α, F) →L[ℝ] ℝ := by
  letI : InnerProductSpace ℝ ℓ₂(β, F) := InnerProductSpace.complexToReal
  let R : ℓ₂(α, F) →L[ℝ] ℓ₂(β, F) := (restrictModes e he).restrictScalars ℝ
  let W : ℓ₂(α, F) →L[ℝ] ℓ₂(β, F) := ((modeWeight (F := F) w hC hw).restrictScalars ℝ).comp R
  exact ((ContinuousLinearMap.compL ℝ ℓ₂(α, F) ℓ₂(β, F) ℝ).flip W).comp
    ((innerSL ℝ).comp R)

public theorem modePairing_apply (e : β → α) (he : Function.Injective e)
    (w : β → ℝ) {C : ℝ} (hC : 0 ≤ C) (hw : ∀ b, |w b| ≤ C)
    (x y : ℓ₂(α, F)) :
    modePairing e he w hC hw x y =
      ∑' b, w b * (inner ℂ (x (e b)) (y (e b))).re := by
  change (inner ℂ (restrictModes e he x)
    (modeWeight w hC hw (restrictModes e he y))).re = _
  let x' : ℓ₂(β, F) := restrictModes e he x
  let y' : ℓ₂(β, F) := modeWeight w hC hw (restrictModes e he y)
  rw [lp.inner_eq_tsum, Complex.re_tsum (lp.summable_inner x' y')]
  apply tsum_congr
  intro b
  rw [modeWeight_apply, restrictModes_apply, restrictModes_apply, inner_smul_right]
  simp

public theorem countable_analytic_zeros {I : Set ℝ} {f : ℝ → ℝ}
    (hI : IsPreconnected I) (hf : AnalyticOnNhd ℝ f I) (hn : ¬ EqOn f 0 I) :
    {x ∈ I | f x = 0}.Countable := by
  have hd := isDiscrete_of_codiscreteWithin (U := I) (s := {x | f x = 0})
    ((hf.eqOn_zero_or_eventually_ne_zero_of_preconnected hI).resolve_left hn)
  have hs : {x ∈ I | f x = 0} = {x | f x = 0} ∩ I := by
    ext x
    simp [and_comm]
  rw [hs]
  exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete hd

/-- Divide a Fourier-analytic family vanishing at zero by the parameter. -/
public theorem analyticFamily_divide {d : ℕ} {G : Type} [NormedAddCommGroup G]
    [NormedSpace ℂ G] {X : ℝ → PhaseMode d → G} {Y : PhaseMode d → G}
    (hX : AnalyticFamily 0 X) (hzero : X 0 = 0)
    (hY : ∀ k, HasDerivAt (fun η => X η k) (Y k) 0) :
    AnalyticFamily 0 (fun η k => if η = 0 then Y k else η⁻¹ • X η k) := by
  intro s
  obtain ⟨A, ⟨p, hp⟩, hA⟩ := hX s
  have hA0 : A 0 = 0 := by
    ext k
    have h := Filter.Eventually.self_of_nhds hA k
    simpa [hzero] using h
  refine ⟨dslope A 0, ⟨_, hp.has_fpower_series_dslope_fslope⟩, ?_⟩
  filter_upwards [hA] with η hη k
  by_cases he : η = 0
  · subst η
    let E : PhaseSeq d G →L[ℝ] G := (lp.evalCLM ℂ (fun _ : PhaseMode d => G) 2 k).restrictScalars ℝ
    have hderiv := E.hasFDerivAt.comp_hasDerivAt 0 hp.hasDerivAt
    let M : G →L[ℝ] G :=
      (((phaseWeight 1 s k : ℂ) • ContinuousLinearMap.id ℂ G).restrictScalars ℝ)
    have hmode := M.hasFDerivAt.comp_hasDerivAt 0 (hY k)
    have heq : (fun t => E (A t)) =ᶠ[𝓝 0]
        (fun t => (phaseWeight 1 s k : ℂ) • X t k) :=
      hA.mono fun t ht => ht k
    have hval := (hderiv.congr_of_eventuallyEq heq.symm).unique hmode
    change (p.coeff 1) k = (phaseWeight 1 s k : ℂ) • Y k at hval
    simpa only [dslope, Function.update_self, hp.deriv, FormalMultilinearSeries.coeff, Pi.one_def, eq_self,
        ite_true] using hval
  · simp only [ite_eq_right he, dslope, Function.update_of_ne he, slope, sub_zero, hA0,
      vsub_eq_sub]
    change η⁻¹ • A η k = _
    rw [hη]
    exact smul_comm _ _ _

/-- The scalar Dirichlet numerator after extraction of the common symbol. -/
@[expose] public def weightedPair {d : ℕ} (k : PhaseMode d)
    (X Y : PhaseMode d → F) : ℝ :=
  ∑' c : ℤ, ‖phaseFreq (c • k)‖ * (inner ℂ (X (c • k)) (Y (c • k))).re

private theorem weight_bound {d : ℕ} (j : PhaseMode d) :
    |‖phaseFreq j‖ / phaseWeight 1 1 j ^ 2| ≤ 2 * Real.pi := by
  rw [Ball.phaseFreq_norm, phaseWeight, zpow_one, one_mul,
    abs_of_nonneg (by positivity)]
  have hpos : 0 < (1 + ‖lattice j‖) ^ 2 := by positivity
  apply (div_le_iff₀ hpos).2
  gcongr
  nlinarith [norm_nonneg (lattice j), sq_nonneg ‖lattice j‖]

/-- Analyticity and exceptional parameters for the common Fourier numerator. -/
public theorem weightedPair_analytic {d : ℕ} {k : PhaseMode d} (hk : k ≠ 0)
    {η₀ : ℝ} {X Y : ℝ → PhaseMode d → F}
    (hX : AnalyticFamily η₀ X) (hY : AnalyticFamily η₀ Y) :
    AnalyticAt ℝ (fun η => weightedPair k (X η) (Y η)) η₀ := by
  obtain ⟨A, ha, hA⟩ := hX 1
  obtain ⟨B, hb, hB⟩ := hY 1
  let e : ℤ → PhaseMode d := fun c => c • k
  let w : ℤ → ℝ := fun c => ‖phaseFreq (e c)‖ / phaseWeight 1 1 (e c) ^ 2
  let P := modePairing (F := F) e (RegSlowBlock.smul_mode_injective hk)
    w (by positivity : 0 ≤ 2 * Real.pi) (fun c => weight_bound (e c))
  have hbil : AnalyticAt ℝ (fun p : PhaseSeq d F × PhaseSeq d F => P p.1 p.2)
      (A η₀, B η₀) := P.analyticAt_bilinear _
  have hP : AnalyticAt ℝ (fun η => P (A η) (B η)) η₀ := by
    exact hbil.comp (f := fun η => (A η, B η)) (ha.prod hb)
  refine hP.congr ?_
  filter_upwards [hA, hB] with η hηA hηB
  rw [show P (A η) (B η) = _ from modePairing_apply e _ w _ _ _ _]
  unfold weightedPair
  apply tsum_congr
  intro c
  rw [hηA, hηB]
  have hw : phaseWeight 1 1 (e c) ≠ 0 := by
    simp only [phaseWeight, zpow_one, one_mul]
    positivity
  have hscale (r : ℝ) (a b : F) :
      (inner ℂ ((r : ℂ) • a) ((r : ℂ) • b)).re = r ^ 2 * (inner ℂ a b).re := by
    rw [inner_smul_left, inner_smul_right]
    simp only [Complex.conj_ofReal, Complex.re_ofReal_mul]
    ring
  rw [hscale]
  dsimp only [e, w] at hw ⊢
  field_simp
  norm_num

private theorem weightedPair_smul_left {d : ℕ} (k : PhaseMode d)
    (X Y : PhaseMode d → F) (r : ℝ) :
    weightedPair k (fun j => r • X j) Y = r * weightedPair k X Y := by
  unfold weightedPair
  rw [← tsum_mul_left]
  apply tsum_congr
  intro c
  change ‖phaseFreq (c • k)‖ * (inner ℂ ((r : ℂ) • X (c • k)) (Y (c • k))).re = _
  rw [inner_smul_left]
  simp only [Complex.conj_ofReal, Complex.re_ofReal_mul]
  ring

/-- Differentiate the numerator when its test tail is the parameter times an analytic tail. -/
public theorem weightedPair_firstVariation {d : ℕ} {k : PhaseMode d} (hk : k ≠ 0)
    {X X' Y : ℝ → PhaseMode d → F}
    (hX' : AnalyticFamily 0 X') (hY : AnalyticFamily 0 Y)
    (hX : ∀ᶠ η in 𝓝 0, ∀ j, X η j = η • X' η j) :
    HasDerivAt (fun η => weightedPair k (X η) (Y η)) (weightedPair k (X' 0) (Y 0)) 0 := by
  have hP := (weightedPair_analytic hk hX' hY).differentiableAt.hasDerivAt
  have hmul := (hasDerivAt_id (0 : ℝ)).mul hP
  have heq : (fun η => weightedPair k (X η) (Y η)) =ᶠ[𝓝 0]
      (fun η => η * weightedPair k (X' η) (Y η)) := by
    filter_upwards [hX] with η hη
    rw [funext hη, weightedPair_smul_left]
  apply HasDerivAt.congr_of_eventuallyEq _ heq
  simpa only [Pi.mul_def, id_eq, one_mul, zero_mul, add_zero] using hmul

end BoundaryLayers.DenseKinks
