/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Layer.Energy
import all BoundaryLayers.Proofs.Regularity.Layer.Energy

/-! Factoring the signed parameter in the slow-pair lemma. -/

@[expose] public section

noncomputable section

namespace BoundaryLayers.SlowColumns

open ContinuousLinearMap Filter Set
open scoped Topology

variable {V U W G : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

def scaledSlope (o : LayerOps U W G) (τ : V →L[ℂ] G) (u : V) (w : U × U) : W :=
  o.slope w + ContinuousLinearMap.inverse o.block (adjoint o.normal (o.coeff (τ u)))

def scaledGradient (o : LayerOps U W G) (τ : V →L[ℂ] G) (u : V) (w : U × U) : G :=
  τ u + o.tangent w.1 - o.normal (scaledSlope o τ u w)

def scaledFlux (o : LayerOps U W G) (τ : V →L[ℂ] G) (u : V) (w : U × U) : G :=
  o.coeff (scaledGradient o τ u w)

def scaledState (s : V →L[ℂ] U) (ρ : ℂ) (u : V) (w : U × U) : U × U :=
  (s u + ρ • w.1, ρ • w.2)

variable (o : LayerOps U W G) (τ : V →L[ℂ] G) (s : V →L[ℂ] U) (ρ : ℂ)
  (u : V) (w : U × U) (ht : o.tangent (s u) = ρ • τ u)

omit [CompleteSpace U] in
include ht in
theorem slope_scaledState :
    o.slope (scaledState s ρ u w) = ρ • scaledSlope o τ u w := by
  simp only [LayerOps.slope, scaledSlope, scaledState, comp_apply, sub_apply]
  change ContinuousLinearMap.inverse o.block ((adjoint o.normal) (o.coeff (o.tangent (s u + ρ • w.1))) -
    o.embed (ρ • w.2)) = _
  rw [map_add, ht]
  simp only [← smul_add, map_smul, ← smul_sub, ← map_add]
  congr 2
  simp only [map_add]
  change adjoint o.normal (o.coeff (τ u)) + adjoint o.normal (o.coeff (o.tangent w.1)) -
    o.embed w.2 = adjoint o.normal (o.coeff (o.tangent w.1)) - o.embed w.2 +
      adjoint o.normal (o.coeff (τ u))
  abel

omit [CompleteSpace U] in
include ht in
theorem gradient_scaledState :
    o.gradient (scaledState s ρ u w) = ρ • scaledGradient o τ u w := by
  rw [show o.gradient (scaledState s ρ u w) =
    o.tangent (s u + ρ • w.1) - o.normal (o.slope (scaledState s ρ u w)) from rfl,
    slope_scaledState o τ s ρ u w ht, map_add, ht]
  simp only [map_smul, scaledGradient, smul_sub, smul_add]

omit [CompleteSpace U] in
include ht in
theorem flux_scaledState :
    o.flux (scaledState s ρ u w) = ρ • scaledFlux o τ u w := by
  change o.coeff (o.gradient (scaledState s ρ u w)) = _
  rw [gradient_scaledState o τ s ρ u w ht, map_smul]
  rfl

omit [CompleteSpace U] in
theorem adjoint_normal_scaledFlux [FiniteDimensional ℂ W] {K : ℝ}
    (h : o.IsLayer K) (hK : 0 < K) :
    adjoint o.normal (scaledFlux o τ u w) = o.embed w.2 := by
  have hs : o.block (scaledSlope o τ u w) =
      adjoint o.normal (o.coeff (τ u + o.tangent w.1)) - o.embed w.2 := by
    unfold scaledSlope
    rw [map_add, RegLayer.block_inverse h hK]
    change o.block (inverse o.block
      (adjoint o.normal (o.coeff (o.tangent w.1)) - o.embed w.2)) +
        adjoint o.normal (o.coeff (τ u)) = _
    rw [RegLayer.block_inverse h hK]
    simp only [map_add]
    abel
  unfold scaledFlux scaledGradient
  rw [map_sub, map_sub,
    show adjoint o.normal (o.coeff (o.normal (scaledSlope o τ u w))) =
      o.block (scaledSlope o τ u w) from rfl, hs, sub_sub_cancel]

omit [CompleteSpace U] in
theorem scaledGradient_coercive [FiniteDimensional ℂ W] {K : ℝ}
    (h : o.IsLayer K) (hK : 2 ≤ K)
    (hτ : K⁻¹ * ‖u‖ ≤ ‖τ u‖)
    (horth : ∀ n, inner ℂ (τ u) (o.normal n) = 0)
    (htan : inner ℂ (τ u) (o.tangent w.1) = 0)
    {v : V} (hv : ‖v‖ ≤ ‖w.2‖) :
    (K ^ 4)⁻¹ * (‖u‖ ^ 2 + ‖v‖ ^ 2) ≤
      (inner ℂ (scaledGradient o τ u w) (scaledFlux o τ u w)).re := by
  let g := scaledGradient o τ u w
  have hgτ : inner ℂ (τ u) g = inner ℂ (τ u) (τ u) := by
    simp [g, scaledGradient, inner_add_right, inner_sub_right, htan, horth]
  have hτg : ‖τ u‖ ≤ ‖g‖ := by
    by_cases hzero : ‖τ u‖ = 0
    · rw [hzero]
      exact norm_nonneg _
    have hpos : 0 < ‖τ u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    apply le_of_mul_le_mul_left _ hpos
    have hb := norm_inner_le_norm (𝕜 := ℂ) (τ u) g
    rw [hgτ, inner_self_eq_norm_sq_to_K] at hb
    simpa [pow_two] using hb
  have hKpos : 0 < K := by linarith
  have hu : ‖u‖ ≤ K * ‖g‖ := by
    have hm := mul_le_mul_of_nonneg_left (hτ.trans hτg) hKpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hKpos.ne', one_mul] at hm
  have hvg : ‖v‖ ≤ K * ‖g‖ := calc
    ‖v‖ ≤ ‖w.2‖ := hv
    _ = ‖o.embed w.2‖ := (h.embed_norm _).symm
    _ = ‖adjoint o.normal (scaledFlux o τ u w)‖ := by
      rw [adjoint_normal_scaledFlux o τ u w h hKpos]
    _ ≤ ‖scaledFlux o τ u w‖ := RegLayer.norm_adjoint_normal_apply h _
    _ ≤ ‖o.coeff‖ * ‖g‖ := o.coeff.le_opNorm g
    _ ≤ K * ‖g‖ := mul_le_mul_of_nonneg_right h.coeff_le (norm_nonneg g)
  have hu2 : ‖u‖ ^ 2 ≤ (K * ‖g‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu _
  have hv2 : ‖v‖ ^ 2 ≤ (K * ‖g‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hvg _
  have hsize : ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ K ^ 3 * ‖g‖ ^ 2 := calc
    _ ≤ (K * ‖g‖) ^ 2 + (K * ‖g‖) ^ 2 := add_le_add hu2 hv2
    _ = 2 * K ^ 2 * ‖g‖ ^ 2 := by ring
    _ ≤ K ^ 3 * ‖g‖ ^ 2 := by
      calc
        _ ≤ K * K ^ 2 * ‖g‖ ^ 2 := by gcongr
        _ = _ := by ring
  calc
    _ ≤ (K ^ 4)⁻¹ * (K ^ 3 * ‖g‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hsize (by positivity)
    _ = K⁻¹ * ‖g‖ ^ 2 := by field_simp
    _ ≤ _ := h.accretive g

theorem scaledState_intertwines
    (L : V × V →L[ℂ] U × U) (D : V × V →L[ℂ] V × V) (μ : ℂ) (z : V × V)
    (htan : o.tangent (s z.1) = ρ • τ z.1)
    (hphase : o.phase (s z.1) = μ • s z.1)
    (hu : o.phase (L z).1 + adjoint o.embed (scaledSlope o τ z.1 (L z)) =
      μ • (L z).1 + s (D z).1 + ρ • (L (D z)).1)
    (hh : o.phase (L z).2 - adjoint o.tangent (scaledFlux o τ z.1 (L z)) =
      μ • (L z).2 + ρ • (L (D z)).2) :
    o.generator (scaledState s ρ z.1 (L z)) =
      scaledState s ρ (μ • z + ρ • D z).1 (L (μ • z + ρ • D z)) := by
  apply Prod.ext
  · change o.phase (s z.1 + ρ • (L z).1) +
      adjoint o.embed (o.slope (scaledState s ρ z.1 (L z))) = _
    rw [slope_scaledState o τ s ρ z.1 (L z) htan, map_add, hphase, map_smul, map_smul]
    rw [add_assoc, ← smul_add, hu]
    simp only [scaledState, Prod.fst_add, Prod.smul_fst, map_add, map_smul]
    module
  · change o.phase (ρ • (L z).2) -
      adjoint o.tangent (o.flux (scaledState s ρ z.1 (L z))) = _
    rw [flux_scaledState o τ s ρ z.1 (L z) htan, map_smul, map_smul, ← smul_sub, hh]
    simp only [scaledState, map_add, map_smul, Prod.snd_add, Prod.smul_snd]

section Energy

variable [CompleteSpace V]

omit [CompleteSpace W] [CompleteSpace G] in
theorem scaledState_inner (s : V →L[ℂ] U) (ρ : ℝ) (L : V × V →L[ℂ] U × U)
    (z z' : V × V) (hL : adjoint s (L z').2 = z'.2) :
    inner ℂ (scaledState s (ρ : ℂ) z.1 (L z)).1
        (scaledState s (ρ : ℂ) z'.1 (L z')).2 =
      (ρ : ℂ) * inner ℂ z.1 z'.2 + (ρ : ℂ) ^ 2 * inner ℂ (L z).1 (L z').2 := by
  simp only [scaledState, inner_add_left, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, ← adjoint_inner_right s, hL]
  ring

theorem scaledState_energy [FiniteDimensional ℂ W] {K : ℝ}
    (h : o.IsLayer K) (hK : 0 < K) (r a : ℝ) (hr : r ≠ 0)
    (Z L : V × V →L[ℂ] U × U) (D : V × V →L[ℂ] V × V) (z : V × V)
    (hL : ∀ v, adjoint s (L v).2 = v.2)
    (hZ : ∀ v, Z v = scaledState s (r : ℂ) v.1 (L v))
    (hI : o.generator (Z z) = Z ((Complex.I * (a : ℂ)) • z + (r : ℂ) • D z))
    (htan : o.tangent (s z.1) = (r : ℂ) • τ z.1) :
    (inner ℂ (D z).1 z.2).re + (inner ℂ z.1 (D z).2).re +
      r * ((inner ℂ (L (D z)).1 (L z).2).re + (inner ℂ (L z).1 (L (D z)).2).re) =
      -(inner ℂ (scaledGradient o τ z.1 (L z)) (scaledFlux o τ z.1 (L z))).re := by
  have hinner (v w : V × V) : inner ℂ (Z v).1 (Z w).2 =
      (r : ℂ) * inner ℂ v.1 w.2 + (r : ℂ) ^ 2 * inner ℂ (L v).1 (L w).2 := by
    rw [hZ, hZ, scaledState_inner s r L v w (hL w)]
  let μ : ℂ := Complex.I * (a : ℂ)
  have hμ : starRingEnd ℂ μ + μ = 0 := by
    apply Complex.ext <;> simp [μ]
  have hcancel :
      (starRingEnd ℂ μ * inner ℂ (Z z).1 (Z z).2).re +
      (μ * inner ℂ (Z z).1 (Z z).2).re = 0 := by
    rw [← Complex.add_re, ← add_mul, hμ, zero_mul, Complex.zero_re]
  have hphysical := RegLayer.energy h hK (Z z)
  rw [hI, map_add, map_smul, map_smul, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_fst, Prod.smul_snd, Prod.smul_snd,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right,
    inner_smul_right, Complex.conj_ofReal, hinner (D z) z, hinner z (D z)] at hphysical
  have hg : o.gradient (Z z) = (r : ℂ) • scaledGradient o τ z.1 (L z) := by
    rw [hZ, gradient_scaledState o τ s (r : ℂ) z.1 (L z) htan]
  have hf : o.flux (Z z) = (r : ℂ) • scaledFlux o τ z.1 (L z) := by
    rw [hZ, flux_scaledState o τ s (r : ℂ) z.1 (L z) htan]
  rw [hg, hf, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hphysical
  simp only [Complex.add_re, mul_add, Complex.re_ofReal_mul, ← Complex.ofReal_pow] at hphysical
  change (starRingEnd ℂ μ * inner ℂ (Z z).1 (Z z).2).re +
    _ + ((μ * inner ℂ (Z z).1 (Z z).2).re + _) = _ at hphysical
  apply mul_left_cancel₀ (pow_ne_zero 2 hr)
  linear_combination hphysical - hcancel

omit [CompleteSpace V] [CompleteSpace U] [CompleteSpace W] [CompleteSpace G] in
theorem correctedEnergy_dissipative (L : V × V →L[ℂ] U × U)
    (D : V × V →L[ℂ] V × V) {r c C : ℝ}
    (hD : ‖D‖ ≤ C) (hc : 0 ≤ c) (hsmall : 2 * |r| * ‖L‖ ^ 2 * ‖D‖ ≤ c)
    (henergy : ∀ z,
      (inner ℂ (D z).1 z.2).re + (inner ℂ z.1 (D z).2).re +
        r * ((inner ℂ (L (D z)).1 (L z).2).re + (inner ℂ (L z).1 (L (D z)).2).re) ≤
        -(2 * c * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2))) :
    GraphDissipative c C D := by
  refine ⟨hD, fun z => ?_⟩
  have hLz : ‖L z‖ ≤ ‖L‖ * ‖z‖ := L.le_opNorm _
  have hLDz : ‖L (D z)‖ ≤ ‖L‖ * (‖D‖ * ‖z‖) :=
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (D.le_opNorm _) (norm_nonneg _))
  have hb (v w : U) : |(inner ℂ v w).re| ≤ ‖v‖ * ‖w‖ :=
    (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) _ _)
  have h₁ : |(inner ℂ (L (D z)).1 (L z).2).re| ≤ ‖L‖ ^ 2 * ‖D‖ * ‖z‖ ^ 2 := calc
    _ ≤ ‖(L (D z)).1‖ * ‖(L z).2‖ := hb _ _
    _ ≤ (‖L‖ * (‖D‖ * ‖z‖)) * (‖L‖ * ‖z‖) :=
      mul_le_mul ((_root_.norm_fst_le _).trans hLDz) ((_root_.norm_snd_le _).trans hLz)
        (norm_nonneg _) (by positivity)
    _ = _ := by ring
  have h₂ : |(inner ℂ (L z).1 (L (D z)).2).re| ≤ ‖L‖ ^ 2 * ‖D‖ * ‖z‖ ^ 2 := calc
    _ ≤ ‖(L z).1‖ * ‖(L (D z)).2‖ := hb _ _
    _ ≤ (‖L‖ * ‖z‖) * (‖L‖ * (‖D‖ * ‖z‖)) :=
      mul_le_mul ((_root_.norm_fst_le _).trans hLz) ((_root_.norm_snd_le _).trans hLDz)
        (norm_nonneg _) (by positivity)
    _ = _ := by ring
  have hsize : ‖z‖ ^ 2 ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
    rw [Prod.norm_def]
    rcases le_total ‖z.1‖ ‖z.2‖ with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have hcorr :
      -(r * ((inner ℂ (L (D z)).1 (L z).2).re + (inner ℂ (L z).1 (L (D z)).2).re)) ≤
        c * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := calc
    _ ≤ |r * ((inner ℂ (L (D z)).1 (L z).2).re + (inner ℂ (L z).1 (L (D z)).2).re)| := neg_le_abs _
    _ ≤ |r| * (‖L‖ ^ 2 * ‖D‖ * ‖z‖ ^ 2 + ‖L‖ ^ 2 * ‖D‖ * ‖z‖ ^ 2) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        ((abs_add_le _ _).trans (add_le_add h₁ h₂)) (abs_nonneg _)
    _ = (2 * |r| * ‖L‖ ^ 2 * ‖D‖) * ‖z‖ ^ 2 := by ring
    _ ≤ c * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left hsize hc
  linarith only [henergy z, hcorr]

omit [CompleteSpace V] [CompleteSpace U] [CompleteSpace W] [CompleteSpace G] in
theorem dissipative_at_zero {c C R : ℝ} (hR : 0 < R) (D : ℝ → V × V →L[ℂ] V × V)
    (hD : ContinuousAt D 0) (hNorm : ‖D 0‖ ≤ C) (hpos : ∀ r ∈ Ioo 0 R, GraphDissipative c C (D r)) :
    GraphDissipative c C (D 0) := by
  let : NeBot (𝓝[Ioo 0 R] (0 : ℝ)) := left_nhdsWithin_Ioo_neBot hR
  have hn : Tendsto D (𝓝[Ioo 0 R] (0 : ℝ)) (𝓝 (D 0)) := hD.mono_left nhdsWithin_le_nhds
  refine ⟨hNorm, fun z => ?_⟩
  have hz : Tendsto (fun r => (D r) z) (𝓝[Ioo 0 R] (0 : ℝ)) (𝓝 (D 0 z)) :=
    ((ContinuousLinearMap.apply ℂ (V × V) z).continuous.tendsto _).comp hn
  have hh : Continuous (fun w : V × V => (inner ℂ w.1 z.2).re + (inner ℂ z.1 w.2).re) := by
    fun_prop
  exact le_of_tendsto ((hh.tendsto _).comp hz)
    (mem_of_superset self_mem_nhdsWithin fun r hr => (hpos r hr).2 z)

end Energy

end BoundaryLayers.SlowColumns
