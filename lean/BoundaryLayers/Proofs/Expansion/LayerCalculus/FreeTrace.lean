/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.LayerCalculus.Basic
public import BoundaryLayers.Proofs.Expansion.JetCalculus.Composition
public import BoundaryLayers.Proofs.Expansion.JetCalculus.Conversion

/-! The values of a free function on the curved boundary vary on the length `q³T`. Expansion paper,
Lemma 4.1 (ii). -/

open MeasureTheory Set Filter Metric
open scoped BigOperators ContDiff ENNReal Topology Nat

noncomputable section

namespace BoundaryLayers.LayerCalculus

public theorem _root_.BoundaryLayers.Expansion.FreeTrace.proof : Expansion.FreeTrace.Stmt := by
  intro d m Ω col _ H hH σ r
  choose Bf hBf using fun i => col.exists_bound_foot i
  set K := ∑ i ∈ Finset.range (r + 1), |Bf i| with hK
  have hK0 : 0 ≤ K := by positivity
  set D := 1 + H * K + K with hD
  have hHK : 0 ≤ H * K := mul_nonneg (by linarith) hK0
  have hD1 : 1 ≤ D := by linarith
  have hC1 : (1 : ℝ) ≤ r ! * D ^ r :=
    one_le_mul_of_one_le_of_one_le (mod_cast r.factorial_pos) (one_le_pow₀ hD1)
  refine ⟨r ! * D ^ r, by linarith, fun q S ν T hP b B hb hfree hB => ?_⟩
  obtain ⟨hq0, hq1⟩ := hP.q_mem
  obtain ⟨hT1, hTq⟩ := hP.scale
  have hT0 : 0 < T := by linarith
  have hqT : q * T ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hTq hq0.le
    rwa [mul_inv_cancel₀ hq0.ne'] at h
  set lam := q ^ 3 * T with hlam
  set ε := q ^ 4 with hε
  have hl0 : 0 < lam := by positivity
  have hε0 : 0 < ε := by positivity
  have hl1 : lam ≤ 1 := by
    have : lam = q ^ 2 * (q * T) := by rw [hlam]; ring
    rw [this]
    exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hq0.le hq1)).trans hqT
  have hll : lam ^ 2 / ε ≤ 1 := by
    have : lam ^ 2 / ε = (q * T) ^ 2 := by
      rw [hlam, hε]
      field_simp
    rw [this]
    exact pow_le_one₀ (by positivity) hqT
  have hlρ : lam / ε * (H * q / T) = H := by
    rw [hlam, hε]
    field_simp
  set L := slowScale d (Point d) lam with hL
  set Φ : Point d → Point d × Point d := fun x => (col.foot x, (ε⁻¹ * inner ℝ ν (col.foot x)) • ν) with hΦ
  set Ψ : Point d → Point d × Point d :=
    fun x => (lam⁻¹ • col.foot x, (ε⁻¹ * inner ℝ ν (col.foot x)) • ν) with hΨ
  have hreg : IsOpen col.region := isOpen_thickening
  have hsmooth : ∀ x ∈ col.region, ContDiffAt ℝ ∞ Φ x ∧ ContDiffAt ℝ ∞ Ψ x := by
    intro x hx
    have hf := col.contDiffAt_foot (region_subset col hx)
    have h2 : ContDiffAt ℝ ∞ (fun x => (ε⁻¹ * inner ℝ ν (col.foot x)) • ν) x :=
      (contDiffAt_const.mul (contDiffAt_const.inner ℝ hf)).smul contDiffAt_const
    exact ⟨hf.prodMk h2, (hf.const_smul lam⁻¹).prodMk h2⟩
  -- the composition on the set where the trace lives
  set S' : Set (Point d) := {x | x ∈ col.region ∧ col.foot x ∈ S} with hS'
  have hsΦ : SmoothNear S' Φ :=
    ⟨col.region, hreg, fun x hx => hx.1, fun x hx => (hsmooth x hx).1.contDiffWithinAt⟩
  have hmaps : MapsTo Φ S' (col.region ×ˢ univ) := fun x hx =>
    ⟨foot_mem_region col hx.1, mem_univ _⟩
  have hcomp : JetBound (lam • ContinuousLinearMap.id ℝ (Point d)) r S'
      (fun _ => r ! * D ^ r * B) (fun x => b (Φ x)) := by
    refine hB.comp_smooth hb.smooth hsΦ hmaps hD1 fun i hi hir x hx => ?_
    have hx' := region_subset col hx.1
    have hΨx := (hsmooth x hx.1).2
    set L' := lam • ContinuousLinearMap.id ℝ (Point d) with hL'
    have e : Φ = L ∘ Ψ := by
      funext w
      refine Prod.ext ?_ rfl
      exact (smul_inv_smul₀ hl0.ne' (col.foot w)).symm
    refine ⟨(iteratedFDeriv ℝ i Ψ x).compContinuousLinearMap fun _ => L', ?_, ?_⟩
    · rw [e, L.iteratedFDeriv_comp_left hΨx (mod_cast le_top)]
      rfl
    have hfi : ContDiffAt ℝ i col.foot x := (col.contDiffAt_foot hx').of_le (mod_cast le_top)
    have hKi : ‖iteratedFDeriv ℝ i col.foot x‖ ≤ K :=
      (hBf i x hx.1).trans ((le_abs_self _).trans (Finset.single_le_sum
        (fun j _ => abs_nonneg (Bf j)) (Finset.mem_range.2 (by lia : i < r + 1))))
    have hDi : D ≤ D ^ i := le_self_pow₀ hD1 (by lia)
    have hn : ∀ M : ContinuousMultilinearMap ℝ (fun _ : Fin i => Point d) (Point d),
        ‖M.compContinuousLinearMap fun _ => L'‖ = lam ^ i * ‖M‖ := fun M => by
      rw [hL', norm_compContinuousLinearMap_smul_id, abs_of_pos hl0]
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
    have hfst : ‖(ContinuousLinearMap.fst ℝ (Point d) (Point d)).compContinuousMultilinearMap
        ((iteratedFDeriv ℝ i Ψ x).compContinuousLinearMap fun _ => L')‖ ≤ D ^ i := by
      have h1 := (ContinuousLinearMap.fst ℝ (Point d) (Point d)).iteratedFDeriv_comp_left hΨx
        (i := i) (mod_cast le_top)
      have h2 : (ContinuousLinearMap.fst ℝ (Point d) (Point d)) ∘ Ψ = fun w => lam⁻¹ • col.foot w := rfl
      rw [h2, iteratedFDeriv_const_smul_apply' hfi] at h1
      have e2 : (ContinuousLinearMap.fst ℝ (Point d) (Point d)).compContinuousMultilinearMap
          ((iteratedFDeriv ℝ i Ψ x).compContinuousLinearMap fun _ => L') =
          (lam⁻¹ • iteratedFDeriv ℝ i col.foot x).compContinuousLinearMap fun _ => L' := by
        rw [h1]
        rfl
      rw [e2, hn, norm_smul, norm_inv, Real.norm_of_nonneg hl0.le, ← mul_assoc]
      have h4 : lam ^ i * lam⁻¹ ≤ 1 := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
        rw [pow_add, pow_one, mul_comm lam, mul_assoc, mul_inv_cancel₀ hl0.ne', mul_one]
        exact pow_le_one₀ hl0.le hl1
      calc lam ^ i * lam⁻¹ * ‖iteratedFDeriv ℝ i col.foot x‖ ≤ 1 * K :=
            mul_le_mul h4 hKi (norm_nonneg _) zero_le_one
        _ ≤ D ^ i := by linarith
    have hsnd : ‖(ContinuousLinearMap.snd ℝ (Point d) (Point d)).compContinuousMultilinearMap
        ((iteratedFDeriv ℝ i Ψ x).compContinuousLinearMap fun _ => L')‖ ≤ D ^ i := by
      set Λ : Point d →L[ℝ] Point d := (ε⁻¹ • innerSL ℝ ν).smulRight ν with hΛ
      have h1 := (ContinuousLinearMap.snd ℝ (Point d) (Point d)).iteratedFDeriv_comp_left hΨx
        (i := i) (mod_cast le_top)
      have h2 : (ContinuousLinearMap.snd ℝ (Point d) (Point d)) ∘ Ψ = Λ ∘ col.foot := rfl
      rw [h2, Λ.iteratedFDeriv_comp_left (col.contDiffAt_foot hx') (mod_cast le_top)] at h1
      have e2 : (ContinuousLinearMap.snd ℝ (Point d) (Point d)).compContinuousMultilinearMap
          ((iteratedFDeriv ℝ i Ψ x).compContinuousLinearMap fun _ => L') =
          (Λ.compContinuousMultilinearMap (iteratedFDeriv ℝ i col.foot x)).compContinuousLinearMap
            fun _ => L' := by
        rw [h1]
        rfl
      rw [e2, hn]
      have hΛn : ∀ w, ‖Λ w‖ = ε⁻¹ * |inner ℝ ν w| := fun w => by
        change ‖(ε⁻¹ * inner ℝ ν w) • ν‖ = _
        rw [norm_smul, hP.unit, mul_one, norm_mul, norm_inv, Real.norm_of_nonneg hε0.le,
          Real.norm_eq_abs]
      rcases Nat.lt_or_ge i 2 with hi2 | hi2
      · obtain rfl : i = 1 := by lia
        have h3 : ‖Λ.compContinuousMultilinearMap (iteratedFDeriv ℝ 1 col.foot x)‖ ≤
            ε⁻¹ * (H * q / T * K) := by
          refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun w => ?_
          change ‖Λ (iteratedFDeriv ℝ 1 col.foot x w)‖ ≤ _
          rw [hΛn, iteratedFDeriv_one_apply, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h0 := col.inner_normal_fderiv_foot hx' (w 0)
          have h4 : inner ℝ ν (fderiv ℝ col.foot x (w 0)) =
              inner ℝ (ν - Ω.normal (col.foot x)) (fderiv ℝ col.foot x (w 0)) := by
            rw [inner_sub_left, h0, sub_zero]
          rw [h4]
          refine (abs_real_inner_le_norm _ _).trans ?_
          have h5 : ‖ν - Ω.normal (col.foot x)‖ ≤ H * q / T := by
            rw [norm_sub_rev]
            exact hP.close _ hx.2
          have h6 : ‖fderiv ℝ col.foot x (w 0)‖ ≤ K * ‖w 0‖ := by
            refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
            rw [← norm_iteratedFDeriv_one]
            exact mul_le_mul_of_nonneg_right hKi (norm_nonneg _)
          rw [Fin.prod_univ_one, mul_assoc]
          exact mul_le_mul h5 h6 (norm_nonneg _) (by positivity)
        rw [pow_one, pow_one]
        refine (mul_le_mul_of_nonneg_left h3 hl0.le).trans ?_
        have : lam * (ε⁻¹ * (H * q / T * K)) = lam / ε * (H * q / T) * K := by ring
        rw [this, hlρ]
        linarith
      · have h3 : ‖Λ.compContinuousMultilinearMap (iteratedFDeriv ℝ i col.foot x)‖ ≤ ε⁻¹ * K := by
          refine (Λ.norm_compContinuousMultilinearMap_le _).trans
            (mul_le_mul ?_ hKi (norm_nonneg _) (by positivity))
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
          rw [hΛn]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa [hP.unit] using abs_real_inner_le_norm ν w
        refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
        have h4 : lam ^ i * ε⁻¹ ≤ 1 := by
          refine le_trans ?_ hll
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hl0.le hl1 hi2) (by positivity)
        rw [← mul_assoc]
        calc lam ^ i * ε⁻¹ * K ≤ 1 * K := mul_le_mul_of_nonneg_right h4 hK0
          _ ≤ D ^ i := by linarith
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · exact (((ContinuousLinearMap.fst ℝ (Point d) (Point d)).compContinuousMultilinearMap
        ((iteratedFDeriv ℝ i Ψ x).compContinuousLinearMap fun _ => L')).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hfst (by positivity))
    · exact (((ContinuousLinearMap.snd ℝ (Point d) (Point d)).compContinuousMultilinearMap
        ((iteratedFDeriv ℝ i Ψ x).compContinuousLinearMap fun _ => L')).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hsnd (by positivity))
  -- freeness: the trace is the composition on the collar
  set g : Point d → Value m := fun p => b (col.foot p, ε⁻¹ • col.foot p) with hg
  have hgb : ∀ x ∈ col.region, g x = b (Φ x) := by
    intro x hx
    have hp := foot_mem_region col hx
    have h := hfree _ hp ((ε⁻¹ * inner ℝ ν (col.foot x)) • ν)
      (ε⁻¹ • col.foot x - (ε⁻¹ * inner ℝ ν (col.foot x)) • ν) (by
        rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          hP.unit]
        ring)
    rw [add_sub_cancel] at h
    exact h
  intro i hi x hx
  have hB0 : 0 ≤ B := hB.nonneg (z := (x, 0)) ⟨hx, mem_univ _⟩
  by_cases hxS : col.foot x ∈ S
  · have he : g =ᶠ[𝓝 x] fun x => b (Φ x) := by
      filter_upwards [hreg.mem_nhds hx] with y hy
      exact hgb y hy
    rw [(he.iteratedFDeriv ℝ i).eq_of_nhds]
    exact hcomp i hi x ⟨hx, hxS⟩
  · have hO : IsOpen (col.region ∩ col.foot ⁻¹' Sᶜ) :=
      (col.smooth.1.continuousOn.mono (region_subset col)).isOpen_inter_preimage hreg
        hP.closed.isOpen_compl
    have he : g =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hO.mem_nhds ⟨hx, hxS⟩] with y hy
      refine hb.support _ (foot_mem_region col hy.1) ?_ _
      rw [col.foot_foot (region_subset col hy.1)]
      exact hy.2
    rw [(he.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_fun_zero]
    refine le_trans (le_of_eq ?_) (mul_nonneg (by linarith : (0 : ℝ) ≤ r ! * D ^ r) hB0)
    rw [norm_eq_zero]
    exact ContinuousMultilinearMap.ext fun _ => rfl

end BoundaryLayers.LayerCalculus
