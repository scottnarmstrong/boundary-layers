/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SlowSolution.OneMode
public import BoundaryLayers.Proofs.Regularity.SlowSolution.Energy

/-! Uniqueness of individual bounded Fourier trajectories. -/

open Set Filter ContinuousLinearMap
open scoped Topology

noncomputable section

namespace BoundaryLayers.SlowSolutionProof

variable {d m : ℕ}

private theorem scaled_dissipative {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    {A : U × U →L[ℂ] U × U} {a K p : ℝ} (hp : 0 ≤ p)
    (hA : GraphDissipative a K A) :
    GraphDissipative (p * a) (p * K) ((p : ℂ) • A) := by
  refine ⟨?_, fun z => ?_⟩
  · have hK : 0 ≤ K := (norm_nonneg A).trans hA.1
    apply opNorm_le_bound _ (mul_nonneg hp hK)
    intro z
    rw [smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hp, mul_assoc]
    exact mul_le_mul_of_nonneg_left (A.le_of_opNorm_le hA.1 z) hp
  · change (inner ℂ ((p : ℂ) • (A z).1) z.2).re +
        (inner ℂ z.1 ((p : ℂ) • (A z).2)).re ≤ _
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, ← mul_add]
    have h := mul_le_mul_of_nonneg_left (hA.2 z) hp
    simpa only [mul_neg, mul_assoc] using h

public theorem bounded_normalized_mode_zero {T : PhaseGrad d m →L[ℂ] PhaseGrad d m}
    {n ξ : Point d} {K A p B : ℝ} (hp : 0 < p) (hK : 0 < K) (hA : 0 < A)
    (hB : 0 < B) (hL : (oneMode T n ξ).IsLayer K)
    (hM : GraphDissipative A A⁻¹ (oneMode T n ξ).generator)
    {u v q : ℝ → PhaseVec (Fin m)} {Q : ℝ → PhaseGrad d m}
    (hc : ContinuousOn (fun t => (u t, q t)) (Ici 0))
    (hu : ∀ t > 0, HasDerivAt u ((p : ℂ) • v t) t)
    (hq : ∀ t > 0, HasDerivAt q ((p : ℂ) • (Complex.I • phaseContract ξ (Q t))) t)
    (hQ : ∀ t > 0, Q t = T (Complex.I • phaseNormal ξ (u t) - phaseNormal n (v t)))
    (hn : ∀ t > 0, q t = phaseContract n (Q t)) (hb : ∀ t ≥ 0, ‖u t‖ ≤ B)
    (hzero : u 0 = 0 ∨ q 0 = 0) : ∀ t ≥ 0, u t = 0 := by
  let M := (oneMode T n ξ).generator
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun t => (u t, q t)) (((p : ℂ) • M) (u t, q t)) t := by
    have hg := generator_of_normal_flux hK hL (u t) (v t) (q t) (by rw [← hQ t ht, hn t ht])
    change HasDerivAt (fun t => (u t, q t)) ((p : ℂ) • (oneMode T n ξ).generator (u t, q t)) t
    rw [hg, ← hQ t ht]
    exact (hu t ht).prodMk (hq t ht)
  intro t ht
  exact congrArg Prod.fst
    (bounded_state_zero (mul_pos hp hA) hB (scaled_dissipative hp.le hM) hc hd hb hzero t ht)

public theorem affine_halfline_constant {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {u : ℝ → U} {v : U} {B : ℝ} (hc : ContinuousOn u (Ici 0))
    (hd : ∀ t > 0, HasDerivAt u v t) (hb : ∀ t ≥ 0, ‖u t‖ ≤ B) :
    ∀ t ≥ 0, u t = u 0 := by
  let f := fun t : ℝ => u t - t • v
  have hfc : ContinuousOn f (Ici 0) := hc.sub (continuous_id.smul continuous_const).continuousOn
  have hfd (t : ℝ) (ht : 0 < t) : HasDerivAt f 0 t := by
    change HasDerivAt (u - fun s => s • v) 0 t
    simpa using (hd t ht).sub ((hasDerivAt_id t).smul_const v)
  have hconst (t : ℝ) (ht : 0 < t) : f t = f 1 :=
    isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi _).isPreconnected
      (fun t ht => (hfd t ht).differentiableAt.differentiableWithinAt) (fun t ht => (hfd t ht).deriv) ht zero_lt_one
  have hz : f 0 = f 1 :=
    (isClosed_singleton : IsClosed ({f 1} : Set U)).mem_of_tendsto
      (hfc 0 le_rfl |>.mono Ioi_subset_Ici_self : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds (f 0)))
      (by filter_upwards [self_mem_nhdsWithin] with t ht; exact hconst t ht)
  have hformula (t : ℝ) (ht : 0 < t) : u t - u 0 = t • v := by
    have h := (hconst t ht).trans hz.symm
    change u t - t • v = u 0 - (0 : ℝ) • v at h
    simp only [zero_smul, sub_zero] at h
    exact sub_eq_of_eq_add ((sub_eq_iff_eq_add.mp h).trans (add_comm _ _))
  have hv : v = 0 := by
    by_contra! hv
    have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    obtain ⟨t, ht⟩ := exists_nat_gt (max 0 ((B + B) / ‖v‖))
    have ht0 : 0 < (t : ℝ) := (le_max_left _ _).trans_lt ht
    have hnorm := norm_sub_le (u t) (u 0)
    rw [hformula t ht0, norm_smul, Real.norm_of_nonneg ht0.le] at hnorm
    exact (not_lt_of_ge (hnorm.trans (add_le_add (hb t ht0.le) (hb 0 le_rfl))))
      ((div_lt_iff₀ hn).mp ((le_max_right _ _).trans_lt ht))
  intro t ht
  rcases ht.eq_or_lt with rfl | ht
  · rfl
  · exact sub_eq_zero.mp (by simpa [hv] using hformula t ht)

end BoundaryLayers.SlowSolutionProof
