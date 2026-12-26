/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Rate.HigherResidual
import BoundaryLayers.Proofs.Rate.HigherEnergy.RateHigherLastFluxError
import BoundaryLayers.Proofs.Found.InwardCollarAndStripGeometry.Cutoff
import BoundaryLayers.Proofs.Found.InwardCollarAndStripGeometry.StripVolume
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The centered third-order flux of SZ16 L3574–3579 and L3644–3656.
The strip cutoff gives the estimate of L3686–3709 by volume integration. -/

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

namespace BoundaryLayers

open HigherEnergy

variable {d m : ℕ}

private def packRows (F : Fin d → Field d m) : FluxField d m :=
  fun x => vec fun (i, α) => F i x α

private theorem smooth_pack {U : Set (Point d)} (F : Fin d → Field d m)
    (h : ∀ i, ContDiffOn ℝ ∞ (F i) U) : ContDiffOn ℝ ∞ (packRows F) U :=
  contDiffOn_euclidean.mpr fun a => contDiffOn_euclidean.mp (h a.1) a.2

private theorem pack_bound (F : Fin d → Field d m) (x : Point d) {B : ℝ}
    (h : ∀ i, ‖F i x‖ ≤ B) : ‖packRows F x‖ ≤ (d : ℝ) * m * B := by
  simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using
    euclidean_bound (packRows F x) (fun a => (PiLp.norm_apply_le _ a.2).trans (h a.1))

private theorem pack_inner (F : Fin d → Field d m) (v : Field d m) (x : Point d) :
    inner ℝ (packRows F x) (gradVec v x) = ∑ i, inner ℝ (F i x) (derivCoord i v x) := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type]
  rfl

private theorem skew_zero (Ω : Domain d) (hd : 2 ≤ d)
    (P : Fin d → Fin d → Field d m) {U : Set (Point d)} (hU : IsOpen U)
    (hDU : closure Ω.interior ⊆ U) (hP : ∀ j i, ContDiffOn ℝ ∞ (P j i) U)
    (hskew : ∀ j i x, P j i x = -P i j x)
    (hP0 : ∀ j i, EqOn (P j i) 0 (boundary Ω)) {v : Field d m}
    (hv : ContDiffOn ℝ ∞ v U) :
    (∫ x, inner ℝ (packRows (fun i y => ∑ j, derivCoord j (P j i) y) x)
      (gradVec v x) ∂bulk Ω) = 0 := by
  let J (j : Fin d) (x : Point d) := ∑ i, inner ℝ (P j i x) (derivCoord i v x)
  have hJ (j i : Fin d) : ContDiffOn ℝ ∞
      (fun x => inner ℝ (P j i x) (derivCoord i v x)) U :=
    (hP j i).inner ℝ (coord_deriv hU hv i)
  have h := scalar_divergence Ω hd hU hDU J (fun j => ContDiffOn.sum fun i _ => hJ j i)
  have hz : (∫ x, (∑ j, Ω.normal x j * J j x) ∂surface Ω) = 0 := by
    rw [← integral_zero (α := Point d) (μ := surface Ω) (G := ℝ)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure (d - 1))
      (isClosed_frontier (s := Ω.interior)).measurableSet] with x hx
    simp [J, fun j i => hP0 j i hx]
  rw [hz] at h
  refine (integral_congr_ae ?_).trans h
  filter_upwards [ae_restrict_mem (domain_open Ω).measurableSet] with x hx
  have hxU := hDU (subset_closure hx)
  have hp (j : Fin d) : derivCoord j (J j) x =
      (∑ i, inner ℝ (P j i x) (derivCoord j (derivCoord i v) x)) +
      ∑ i, inner ℝ (derivCoord j (P j i) x) (derivCoord i v x) := by
    change derivCoord j (fun y => ∑ i, inner ℝ (P j i y) (derivCoord i v y)) x = _
    rw [coord_sum (fun i => diff_at hU (hJ j i) hxU), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ =>
      fderiv_inner_apply ℝ (diff_at hU (hP j i) hxU)
        (diff_at hU (coord_deriv hU hv i) hxU) (basis j)
  have hcancel : (∑ j, ∑ i, inner ℝ (P j i x) (derivCoord j (derivCoord i v) x)) = 0 := by
    let s := ∑ j, ∑ i, inner ℝ (P j i x) (derivCoord j (derivCoord i v) x)
    have hs : s = -s := by
      change (∑ j, ∑ i, inner ℝ (P j i x) (derivCoord j (derivCoord i v) x)) = _
      calc
        _ = ∑ i, ∑ j, inner ℝ (P j i x) (derivCoord j (derivCoord i v) x) := Finset.sum_comm
        _ = -s := by
          simp only [s, ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          rw [hskew j i, inner_neg_left, coord_comm hU hv hxU j i]
    linarith [hs]
  simp_rw [hp]
  rw [Finset.sum_add_distrib, hcancel, zero_add, pack_inner]
  simp_rw [sum_inner]
  exact Finset.sum_comm

private theorem coord_smul_rule {a : Point d → ℝ} {f : Field d m} {x : Point d}
    (ha : DifferentiableAt ℝ a x) (hf : DifferentiableAt ℝ f x) (j : Fin d) :
    derivCoord j (fun y => a y • f y) x =
      a x • derivCoord j f x + derivCoord j a x • f x := by
  change fderiv ℝ (a • f) x (basis j) = _
  rw [fderiv_smul ha hf]
  rfl

private theorem coord_fast {f : Field d m} {ε : ℝ} {x : Point d}
    (hf : DifferentiableAt ℝ f (ε⁻¹ • x)) (j : Fin d) :
    derivCoord j (fun y => f (ε⁻¹ • y)) x = ε⁻¹ • derivCoord j f (ε⁻¹ • x) := by
  let L : Point d →L[ℝ] Point d := ε⁻¹ • ContinuousLinearMap.id ℝ _
  change fderiv ℝ (f ∘ L) x (basis j) = _
  have hf' : DifferentiableAt ℝ f (L x) := hf
  rw [(hf'.hasFDerivAt.comp x L.hasFDerivAt).fderiv]
  change fderiv ℝ f (ε⁻¹ • x) (ε⁻¹ • basis j) = _
  exact map_smul _ _ _

private theorem strip_pairing (Ω : Domain d) {S : Set (Point d)} (hS : MeasurableSet S)
    (hSD : S ⊆ Ω.interior) {F W : FluxField d m} (hF : MemLp F 2 (bulk Ω))
    (hW : MemLp W 2 (bulk Ω)) {B : ℝ} (hB : 0 ≤ B)
    (hFb : ∀ᵐ x ∂bulk Ω, ‖F x‖ ≤ B) (hF0 : EqOn F 0 (Ω.interior \ S)) :
    (∫ x, inner ℝ (F x) (W x) ∂bulk Ω) ≤
      B * Real.sqrt (volume.real S) * normLp 2 (bulk Ω) W := by
  let μ := (bulk Ω).restrict S
  have hμ : μ ≤ bulk Ω := Measure.restrict_le_self
  have := bulk_finite Ω
  have : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure ((bulk Ω).restrict S))
  have hFM := hF.mono_measure hμ
  have hWM := hW.mono_measure hμ
  have hFbound := lp_two_bound hFM hB (ae_mono hμ hFb)
  have hvol : μ.real univ = volume.real S := by
    rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def]
    simp only [μ, bulk, Measure.restrict_apply_univ, Measure.restrict_apply hS,
      inter_eq_left.mpr hSD]
  rw [hvol] at hFbound
  have hnorm : normLp 2 μ W ≤ normLp 2 (bulk Ω) W := by
    simpa only [normLp, show exponent 2 = 2 by norm_num [exponent], ← toReal_eLpNorm] using
      ENNReal.toReal_mono hW.eLpNorm_ne_top (eLpNorm_mono_measure W (p := 2) hμ)
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (s := S)
    (f := fun x => inner ℝ (F x) (W x)) ?_]
  · exact (pairing_le hFM hWM).trans
      (mul_le_mul hFbound hnorm lpNorm_nonneg (by positivity))
  · filter_upwards [ae_restrict_mem (domain_open Ω).measurableSet] with x hx hxS
    rw [hF0 ⟨hx, hxS⟩]
    simp

/-- The centered third-order flux gains a half-power in the energy estimate.
SZ16 L3686–3709. -/
public theorem RateHigherOscFluxError.proof : RateHigherOscFluxError.Stmt := by
  intro d m Ω A H ell χ Φ ψ Ψ hd hA hAs _ _ _ hΨ
  have hd' : 2 ≤ d := by omega
  obtain ⟨K, hK, henergy⟩ := natural_bound (m := m) Ω hd' hA.1
  obtain ⟨ρ, hρ, J, hJ, hcut⟩ := CollarCutoff.proof Ω hd'
  obtain ⟨V, hV, hvol⟩ := FixedCollarVolume.proof Ω hd'
  let κ := min ρ 1
  have hκ : 0 < κ := lt_min hρ one_pos
  obtain ⟨M, hM, hpot⟩ := periodic_bound
    (fun a : Fin d × Fin d × Fin d × Fin d × Fin m => Ψ a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)
    (fun a => (hΨ.1 a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2).1) 1
  let N : ℝ := (d : ℝ) * (d * (m * M))
  let D : ℝ := (d : ℝ) * m * (d * N)
  let R := Real.sqrt ((bulk Ω).real univ)
  let Rₛ := Real.sqrt (V * (3 * κ))
  refine ⟨K * (D * (1 + J / κ) * Rₛ + D * R + 1), by dsimp [D, N]; positivity, ?_⟩
  intro u v ε hu hε hv
  let a := κ * ε
  have hεpos := hε.1
  have ha : 0 < a := mul_pos hκ hε.1
  have haρ : a ≤ ρ :=
    (mul_le_of_le_one_right hκ.le hε.2).trans (min_le_left _ _)
  obtain ⟨ζ, hζ, hζb, hζ0, hζ1⟩ := hcut Ω.interior Ω.normal (reference Ω) a ha haρ
  obtain ⟨U₁, hU₁, hD₁, hu'⟩ := hu
  obtain ⟨U₂, hU₂, hD₂, hv'⟩ := hv.1
  obtain ⟨U₃, hU₃, hD₃, hζ'⟩ := hζ
  let U := U₁ ∩ U₂ ∩ U₃
  have hU : IsOpen U := (hU₁.inter hU₂).inter hU₃
  have hDU : closure Ω.interior ⊆ U := subset_inter (subset_inter hD₁ hD₂) hD₃
  have huU := hu'.mono (show U ⊆ U₁ from inter_subset_left.trans inter_subset_left)
  have hvU := hv'.mono (show U ⊆ U₂ from inter_subset_left.trans inter_subset_right)
  have hζU := hζ'.mono (show U ⊆ U₃ from inter_subset_right)
  let I := Fin d × Fin d × Fin m
  let X (t : I) (x : Point d) := derivCoord t.1 (derivCoord t.2.1 u) x t.2.2
  let Y (j i : Fin d) (t : I) (x : Point d) := Ψ j i t.1 t.2.1 t.2.2 (ε⁻¹ • x)
  let Y₁ (j i : Fin d) (t : I) (x : Point d) :=
    derivCoord j (Ψ j i t.1 t.2.1 t.2.2) (ε⁻¹ • x)
  let P (j i : Fin d) (x : Point d) := ∑ t, X t x • Y j i t x
  let L (j i : Fin d) (x : Point d) := ∑ t, X t x • Y₁ j i t x
  let T (j i : Fin d) (x : Point d) := ∑ t, derivCoord j (X t) x • Y j i t x
  let Q (j i : Fin d) (x : Point d) := ζ x • P j i x
  let Fₛ := packRows (fun i x => ∑ j,
    (((1 - ζ x) * ε) • L j i x - (ε ^ 2 * derivCoord j ζ x) • P j i x))
  let Fᵢ := packRows (fun i x => ∑ j, (-(ε ^ 2 * ζ x)) • T j i x)
  let F₀ := packRows (fun i x => ∑ j, derivCoord j (Q j i) x)
  let G := ε • rateHigherOscFlux A χ Φ ψ ε u
  have hX (t : I) : ContDiffOn ℝ ∞ (X t) U :=
    contDiffOn_euclidean.mp (coord_deriv hU (coord_deriv hU huU t.2.1) t.1) t.2.2
  have hY (j i : Fin d) (t : I) : ContDiffOn ℝ ∞ (Y j i t) U :=
    (((hΨ.1 j i t.1 t.2.1 t.2.2).1.1).comp (contDiff_const_smul ε⁻¹)).contDiffOn
  have hY₁ (j i : Fin d) (t : I) : ContDiffOn ℝ ∞ (Y₁ j i t) U :=
    ((((hΨ.1 j i t.1 t.2.1 t.2.2).1.1.fderiv_right (by simp)).clm_apply contDiff_const).comp
      (contDiff_const_smul ε⁻¹)).contDiffOn
  have hP (j i : Fin d) : ContDiffOn ℝ ∞ (P j i) U :=
    ContDiffOn.sum fun t _ => (hX t).smul (hY j i t)
  have hL (j i : Fin d) : ContDiffOn ℝ ∞ (L j i) U :=
    ContDiffOn.sum fun t _ => (hX t).smul (hY₁ j i t)
  have hT (j i : Fin d) : ContDiffOn ℝ ∞ (T j i) U :=
    ContDiffOn.sum fun t _ => (coord_deriv hU (hX t) j).smul (hY j i t)
  have hQ (j i : Fin d) : ContDiffOn ℝ ∞ (Q j i) U := hζU.smul (hP j i)
  have hQskew (j i : Fin d) (x : Point d) : Q j i x = -Q i j x := by
    have hy (t : I) : Y j i t x = -Y i j t x :=
      congrFun (hΨ.1 j i t.1 t.2.1 t.2.2).2.2.2 (ε⁻¹ • x)
    simp [Q, P, hy, smul_neg, Finset.sum_neg_distrib]
  have hQzero (j i : Fin d) : EqOn (Q j i) 0 (boundary Ω) := by
    intro x hx
    simp [Q, hζ0 (Or.inl hx)]
  have hGform : G = ε • packRows (fun i x => ∑ j, L j i x) := by
    change ε • rateHigherOscFlux A χ Φ ψ ε u = _
    congr 1
    funext x
    ext a
    rcases a with ⟨i, α⟩
    change (∑ k, ∑ l, ∑ β, (thirdOrderIntegrand A χ Φ ψ k i l α β (ε⁻¹ • x) -
      thirdOrderCoefficient A χ Φ ψ k i l α β) * derivCoord k (derivCoord l u) x β) =
      PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) α (∑ j, L j i x)
    have hc (k l : Fin d) (β : Fin m) :
        thirdOrderIntegrand A χ Φ ψ k i l α β (ε⁻¹ • x) -
          thirdOrderCoefficient A χ Φ ψ k i l α β =
            ∑ j, derivCoord j (Ψ j i k l β) (ε⁻¹ • x) α := by
      have he := congrArg (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) α)
        (hΨ.2 i k l β (ε⁻¹ • x))
      rw [cellDiv, map_sum] at he
      exact he.symm
    simp_rw [hc, Finset.sum_mul]
    simp only [map_sum, L, map_smul, smul_eq_mul, X, Y₁]
    change (∑ k, ∑ l, ∑ β, ∑ j, derivCoord j (Ψ j i k l β) (ε⁻¹ • x) α *
      derivCoord k (derivCoord l u) x β) =
        ∑ j, ∑ t : Fin d × Fin d × Fin m, derivCoord t.1 (derivCoord t.2.1 u) x t.2.2 *
          derivCoord j (Ψ j i t.1 t.2.1 t.2.2) (ε⁻¹ • x) α
    simp only [Fintype.sum_prod_type]
    calc
      _ = ∑ k, ∑ l, ∑ j, ∑ β,
          derivCoord j (Ψ j i k l β) (ε⁻¹ • x) α * derivCoord k (derivCoord l u) x β := by
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro l _
        exact Finset.sum_comm
      _ = ∑ k, ∑ j, ∑ l, ∑ β,
          derivCoord j (Ψ j i k l β) (ε⁻¹ • x) α * derivCoord k (derivCoord l u) x β := by
        apply Finset.sum_congr rfl
        intro k _
        exact Finset.sum_comm
      _ = ∑ j, ∑ k, ∑ l, ∑ β,
          derivCoord j (Ψ j i k l β) (ε⁻¹ • x) α * derivCoord k (derivCoord l u) x β :=
        Finset.sum_comm
      _ = _ := by simp only [mul_comm]
  have hGs : SmoothNear (closure Ω.interior) G := by
    rw [hGform]
    exact ⟨U, hU, hDU, contDiffOn_const.smul
      (smooth_pack _ fun i => ContDiffOn.sum fun j _ => hL j i)⟩
  have hs : SmoothNear (closure Ω.interior) Fₛ :=
    ⟨U, hU, hDU, smooth_pack _ fun i => ContDiffOn.sum fun j _ =>
      (((contDiffOn_const.sub hζU).mul contDiffOn_const).smul (hL j i)).sub
        ((contDiffOn_const.mul (coord_deriv hU hζU j)).smul (hP j i))⟩
  have hi : SmoothNear (closure Ω.interior) Fᵢ :=
    ⟨U, hU, hDU, smooth_pack _ fun i => ContDiffOn.sum fun j _ =>
      ((contDiffOn_const.mul hζU).neg).smul (hT j i)⟩
  have h0 : SmoothNear (closure Ω.interior) F₀ :=
    ⟨U, hU, hDU, smooth_pack _ fun i => ContDiffOn.sum fun j _ => coord_deriv hU (hQ j i) j⟩
  have hdecomp : EqOn G (Fₛ + Fᵢ + ε ^ 2 • F₀) Ω.interior := by
    intro x hx
    have hxU := hDU (subset_closure hx)
    have hPder (j i : Fin d) : derivCoord j (P j i) x = ε⁻¹ • L j i x + T j i x := by
      change derivCoord j (fun y => ∑ t, X t y • Y j i t y) x = _
      rw [coord_sum (f := fun t y => X t y • Y j i t y)
        (fun t => diff_at hU ((hX t).smul (hY j i t)) hxU)]
      have he (t : I) : derivCoord j (fun y => X t y • Y j i t y) x =
          ε⁻¹ • (X t x • Y₁ j i t x) + derivCoord j (X t) x • Y j i t x := by
        rw [coord_smul_rule (diff_at hU (hX t) hxU) (diff_at hU (hY j i t) hxU)]
        change X t x • derivCoord j (fun y => Ψ j i t.1 t.2.1 t.2.2 (ε⁻¹ • y)) x + _ = _
        rw [coord_fast ((hΨ.1 j i t.1 t.2.1 t.2.2).1.1.differentiable (by simp) _)]
        rw [smul_comm (X t x) ε⁻¹]
      simp_rw [he, Finset.sum_add_distrib, ← Finset.smul_sum]
      rfl
    have hQder (j i : Fin d) : derivCoord j (Q j i) x =
        ζ x • (ε⁻¹ • L j i x + T j i x) + derivCoord j ζ x • P j i x := by
      rw [show Q j i = (fun y => ζ y • P j i y) from rfl,
        coord_smul_rule (diff_at hU hζU hxU) (diff_at hU (hP j i) hxU), hPder]
    rw [hGform]
    ext a
    rcases a with ⟨i, α⟩
    change ε * (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) α (∑ j, L j i x)) =
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) α (∑ j, (((1 - ζ x) * ε) • L j i x -
        (ε ^ 2 * derivCoord j ζ x) • P j i x))) +
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) α (∑ j, (-(ε ^ 2 * ζ x)) • T j i x)) +
      ε ^ 2 * (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) α (∑ j, derivCoord j (Q j i) x))
    simp only [map_sum, map_sub, map_smul, smul_eq_mul, map_add, hQder, mul_add, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    field_simp [hε.1.ne']; ring
  let B := smoothWInfty Ω 3 u
  have hB : 0 ≤ B := slow_nonneg Ω 3 u
  have hfast : ∀ᵐ x ∂bulk Ω, ∀ j i, ‖P j i x‖ ≤ N * B ∧ ‖L j i x‖ ≤ N * B ∧ ‖T j i x‖ ≤ N * B := by
    filter_upwards [ae_restrict_mem (domain_open Ω).measurableSet, slow_bound Ω 3 ⟨U₁, hU₁, hD₁, hu'⟩] with x hx hb
    intro j i
    have hxU := hDU (subset_closure hx)
    have hXb (t : I) : ‖X t x‖ ≤ B := (PiLp.norm_apply_le _ _).trans (hb [t.1, t.2.1] (by simp))
    have hDXb (t : I) : ‖derivCoord j (X t) x‖ ≤ B := by
      rw [show X t = (fun y => PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) t.2.2
        (derivCoord t.1 (derivCoord t.2.1 u) y)) from rfl,
        coord_proj (diff_at hU (coord_deriv hU (coord_deriv hU huU t.2.1) t.1) hxU)]
      exact (PiLp.norm_apply_le _ _).trans (hb [j, t.1, t.2.1] (by simp))
    have hsum (f : I → ℝ) (g : I → Value m) (hf : ∀ t, ‖f t‖ ≤ B) (hg : ∀ t, ‖g t‖ ≤ M) :
        ‖∑ t, f t • g t‖ ≤ N * B := by
      refine (sum_bound _ (B := B * M) fun t => ?_).trans_eq ?_
      · rw [norm_smul]
        exact mul_le_mul (hf t) (hg t) (norm_nonneg _) hB
      · simp only [N, I, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
        ring
    have hYb (t : I) : ‖Y j i t x‖ ≤ M :=
      hpot (j, i, t.1, t.2.1, t.2.2) [] (by simp) _
    have hY₁b (t : I) : ‖Y₁ j i t x‖ ≤ M :=
      hpot (j, i, t.1, t.2.1, t.2.2) [j] (by simp) _
    exact ⟨hsum _ _ hXb hYb, hsum _ _ hXb hY₁b, hsum _ _ hDXb hYb⟩
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hsb : ∀ᵐ x ∂bulk Ω, ‖Fₛ x‖ ≤ D * (1 + J / κ) * ε * B := by
    filter_upwards [ae_restrict_mem (domain_open Ω).measurableSet, hfast] with x hx hb
    obtain ⟨hz₀, hz₁, hdz⟩ := hζb x (subset_closure hx)
    have hdz' (j : Fin d) : ‖derivCoord j ζ x‖ ≤ J / a := by
      have hh := (fderiv ℝ ζ x).le_opNorm (basis j)
      simp only [basis, PiLp.norm_single, norm_one, mul_one] at hh
      exact hh.trans hdz
    have hsed (j i : Fin d) : ‖((1 - ζ x) * ε) • L j i x -
        (ε ^ 2 * derivCoord j ζ x) • P j i x‖ ≤ (1 + J / κ) * ε * (N * B) := by
      apply (norm_sub_le _ _).trans
      simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ε),
        abs_of_nonneg hε.1.le, abs_of_nonneg (sub_nonneg.mpr hz₁)]
      calc
        (1 - ζ x) * ε * ‖L j i x‖ + ε ^ 2 * |derivCoord j ζ x| * ‖P j i x‖ ≤
            1 * ε * (N * B) + ε ^ 2 * (J / a) * (N * B) := by
          gcongr
          · linarith
          · exact (hb j i).2.1
          · exact hdz' j
          · exact (hb j i).1
        _ = _ := by
          dsimp [a]
          field_simp [hκ.ne', hε.1.ne']
    refine (pack_bound _ x (B := (d : ℝ) * ((1 + J / κ) * ε * (N * B))) (fun i => ?_)).trans_eq ?_
    · simpa only [Fintype.card_fin] using sum_bound _ (fun j => hsed j i)
    · dsimp [D]
      ring
  have hib : ∀ᵐ x ∂bulk Ω, ‖Fᵢ x‖ ≤ D * ε ^ 2 * B := by
    filter_upwards [ae_restrict_mem (domain_open Ω).measurableSet, hfast] with x hx hb
    obtain ⟨hz₀, hz₁, _⟩ := hζb x (subset_closure hx)
    have hsed (j i : Fin d) : ‖(-(ε ^ 2 * ζ x)) • T j i x‖ ≤ ε ^ 2 * (N * B) := by
      rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul (mul_le_of_le_one_right (sq_nonneg _) hz₁) (hb j i).2.2
        (norm_nonneg _) (sq_nonneg _)
    refine (pack_bound _ x (B := (d : ℝ) * (ε ^ 2 * (N * B))) (fun i => ?_)).trans_eq ?_
    · simpa only [Fintype.card_fin] using sum_bound _ (fun j => hsed j i)
    · dsimp [D]
      ring
  let S := boundaryStrip Ω.interior (3 * a)
  have hS : IsOpen S := (domain_open Ω).inter (isOpen_lt Metric.continuous_infEDist continuous_const)
  have hs0 : EqOn Fₛ 0 (Ω.interior \ S) := by
    intro x hx
    have hx' : ENNReal.ofReal (3 * a) ≤ Metric.infEDist x (boundary Ω) :=
      le_of_not_gt (fun h => hx.2 ⟨hx.1, h⟩)
    have hopen : IsOpen (Ω.interior ∩ {y | ENNReal.ofReal (2 * a) <
        Metric.infEDist y (boundary Ω)}) :=
      (domain_open Ω).inter (isOpen_lt continuous_const Metric.continuous_infEDist)
    have hxopen : x ∈ Ω.interior ∩ {y | ENNReal.ofReal (2 * a) <
        Metric.infEDist y (boundary Ω)} :=
      ⟨hx.1, (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith) |>.trans_le hx'⟩
    have he : ζ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) :=
      Filter.Eventually.mono (hopen.mem_nhds hxopen) fun y hy =>
        hζ1 ⟨hy.1, fun h => (not_lt_of_ge hy.2.le) h.2⟩
    have hder (j : Fin d) : derivCoord j ζ x = 0 := by simp [derivCoord, he.fderiv_eq (𝕜 := ℝ)]
    ext a'
    simp [Fₛ, packRows, he.eq_of_nhds, hder, vec]
  have := bulk_finite Ω
  let W := gradVec v
  have hW : MemLp W 2 (bulk Ω) := near_mem Ω (smooth_grad hv.1)
  have hsmem : MemLp Fₛ 2 (bulk Ω) := near_mem Ω hs
  have himem : MemLp Fᵢ 2 (bulk Ω) := near_mem Ω hi
  have h0mem : MemLp F₀ 2 (bulk Ω) := near_mem Ω h0
  have hsPair := strip_pairing Ω hS.measurableSet (show S ⊆ Ω.interior from fun _ hx => hx.1)
    hsmem hW (by positivity) hsb hs0
  have hiPair := (pairing_le himem hW).trans (mul_le_mul_of_nonneg_right
    (lp_two_bound himem (by positivity) hib) lpNorm_nonneg)
  have hz : (∫ x, inner ℝ (F₀ x) (W x) ∂bulk Ω) = 0 :=
    skew_zero Ω hd' Q hU hDU hQ hQskew hQzero hvU
  have hWnorm : 0 ≤ normLp 2 (bulk Ω) W := lpNorm_nonneg
  have hload : (∫ x, inner ℝ (G x) (W x) ∂bulk Ω) ≤
      (D * (1 + J / κ) * Rₛ + D * R + 1) * ε ^ (3 / 2 : ℝ) * B * normLp 2 (bulk Ω) W := by
    have he : (∫ x, inner ℝ (G x) (W x) ∂bulk Ω) =
        (∫ x, inner ℝ (Fₛ x) (W x) ∂bulk Ω) + ∫ x, inner ℝ (Fᵢ x) (W x) ∂bulk Ω := by
      calc
        _ = ∫ x, (inner ℝ (Fₛ x) (W x) + inner ℝ (Fᵢ x) (W x)) +
            ε ^ 2 * inner ℝ (F₀ x) (W x) ∂bulk Ω := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem (domain_open Ω).measurableSet] with x hx
          rw [hdecomp hx]
          simp [inner_add_left, real_inner_smul_left]
        _ = _ := by
          have hadd : Integrable (fun x => inner ℝ (Fₛ x) (W x) + inner ℝ (Fᵢ x) (W x)) (bulk Ω) :=
            (inner_toLp hsmem hW).1.add (inner_toLp himem hW).1
          rw [integral_add hadd
            ((inner_toLp h0mem hW).1.const_mul _), integral_const_mul, hz, mul_zero, add_zero,
            integral_add (inner_toLp hsmem hW).1 (inner_toLp himem hW).1]
    rw [he]
    refine (add_le_add hsPair hiPair).trans ?_
    have hvolS : Real.sqrt (volume.real S) ≤ Rₛ * Real.sqrt ε := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ V * (3 * κ))]
      apply Real.sqrt_le_sqrt
      rw [MeasureTheory.measureReal_def]
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hvol (3 * a) (by positivity))
      rw [ENNReal.toReal_ofReal (by positivity)] at h
      dsimp [S, a] at *
      convert h using 1
      ring
    have hpow : ε * Real.sqrt ε = ε ^ (3 / 2 : ℝ) := by
      calc
        ε * Real.sqrt ε = ε ^ (1 : ℝ) * ε ^ (1 / 2 : ℝ) := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
        _ = _ := by rw [← Real.rpow_add hε.1]; norm_num
    have hpow₂ : ε ^ 2 ≤ ε ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2 (by norm_num)
    calc
      _ ≤ (D * (1 + J / κ) * ε * B * (Rₛ * Real.sqrt ε)) * normLp 2 (bulk Ω) W +
          (D * (ε ^ (3 / 2 : ℝ)) * B * R) * normLp 2 (bulk Ω) W := by gcongr
      _ = (D * (1 + J / κ) * Rₛ + D * R) * ε ^ (3 / 2 : ℝ) * B * normLp 2 (bulk Ω) W := by
        rw [← hpow]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right zero_le_one) (Real.rpow_nonneg hε.1.le _)) hB) lpNorm_nonneg
  have hEll : Elliptic ell (oscillating A ε) := ⟨hA.1, fun x => hA.2 (ε⁻¹ • x)⟩
  have result := henergy hEll (oscillating_smooth hAs ε _) (by positivity) hGs hv hload
  convert result using 1
  ring

end BoundaryLayers
