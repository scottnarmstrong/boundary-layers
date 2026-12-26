/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Data.Comparison
import BoundaryLayers.Proofs.Cell.PeriodicParts.Main
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Ambient comparison at a common boundary phase. SZ17 L570–605, L881–923
and L1736–1743, with the direction-source sign from the divergence identity. -/

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

namespace BoundaryLayers.DataComparisonAux

variable {d m : ℕ}

private theorem integral_shift_ray {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (t : ℝ) :
    (∫ s in Ioi (0 : ℝ), f (s + t)) = ∫ s in Ioi t, f s := by
  have he : MeasurableEmbedding (fun s : ℝ => s + t) :=
    (Homeomorph.addRight t).isClosedEmbedding.measurableEmbedding
  have hp : (fun s : ℝ => s + t) ⁻¹' Ioi t = Ioi 0 := by
    ext s
    simp
  rw [← hp, ← he.setIntegral_map, map_add_right_eq_self]

private theorem integral_shift_ray_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Point d × ℝ → E) (x : Point d × ℝ) :
    (∫ a in Ioi (0 : ℝ), g (x + (0, a))) = ∫ a in Ioi x.2, g (x.1, a) := by
  rcases x with ⟨θ, t⟩
  simpa only [Prod.mk_add_mk, add_zero, add_comm t] using
    integral_shift_ray (fun a => g (θ, a)) t

set_option backward.isDefEq.respectTransparency false in
private theorem differentiate_shifted_integral {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {h : E → F} {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (hh : ContDiffOn ℝ ∞ h U) (v : ℝ → E)
    (hmem : ∀ x ∈ V, ∀ a > 0, x + v a ∈ U)
    (hj : ∀ r : ℕ, ∃ b : ℝ → ℝ, IntegrableOn b (Ioi 0) ∧
      ∀ x ∈ V, ∀ a > 0,
        ‖iteratedFDeriv ℝ r h (x + v a)‖ ≤ b a)
    (hc : Continuous v) :
    ContDiffOn ℝ ∞ (fun x => ∫ a in Ioi (0 : ℝ), h (x + v a)) V ∧
      ∀ r (x : E), x ∈ V →
        iteratedFDeriv ℝ r (fun y => ∫ a in Ioi (0 : ℝ), h (y + v a)) x =
          ∫ a in Ioi (0 : ℝ), iteratedFDeriv ℝ r h (x + v a) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let J (r : ℕ) (x : E) (a : ℝ) := iteratedFDeriv ℝ r h (x + v a)
  have hcont (r : ℕ) : ContinuousOn (iteratedFDeriv ℝ r h) U := by
    apply (hh.continuousOn_iteratedFDerivWithin (m := r) (by simp) hU.uniqueDiffOn).congr
    exact fun x hx => (iteratedFDerivWithin_of_isOpen r hU hx).symm
  have hm (r : ℕ) (x : E) (hx : x ∈ V) :
      AEStronglyMeasurable (J r x) μ :=
    ((hcont r).comp (continuousOn_const.add hc.continuousOn)
      (fun a ha => hmem x hx a ha)).aestronglyMeasurable measurableSet_Ioi
  have hInt (r : ℕ) (x : E) (hx : x ∈ V) : Integrable (J r x) μ := by
    obtain ⟨b, hb, hb'⟩ := hj r
    exact hb.mono' (hm r x hx) ((ae_restrict_mem measurableSet_Ioi).mono (hb' x hx))
  have hd (r : ℕ) (x : E) (hx : x ∈ V) :
      HasFDerivAt (fun y => ∫ a, J r y a ∂μ)
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (r + 1) => E) F)
          (∫ a, J (r + 1) x a ∂μ)) x := by
    have hVx : ∀ᶠ y in 𝓝 x, y ∈ V := hV.mem_nhds hx
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (r + 1) => E) F
    obtain ⟨b, hb, hb'⟩ := hj (r + 1)
    let C : (E [×(r + 1)]→L[ℝ] F) ≃L[ℝ] (E →L[ℝ] E [×r]→L[ℝ] F) :=
      { toFun := L
        invFun := L.symm
        left_inv := L.left_inv
        right_inv := L.right_inv
        map_add' := L.map_add
        map_smul' := L.map_smul
        continuous_toFun := L.continuous
        continuous_invFun := L.symm.continuous }
    have hcomm := ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ)
      (E := E [×(r + 1)]→L[ℝ] F) (F := E →L[ℝ] E [×r]→L[ℝ] F)
      (μ := μ) C (J (r + 1) x)
    change (∫ a, L (J (r + 1) x a) ∂μ) = L (∫ a, J (r + 1) x a ∂μ) at hcomm
    change HasFDerivAt _ (L (∫ a, J (r + 1) x a ∂μ)) _
    rw [← hcomm]
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (hV.mem_nhds hx)
      (hVx.mono (hm r · ·)) (hInt r x hx)
      (L.continuous.comp_aestronglyMeasurable (hm (r + 1) x hx)) ?_ hb ?_
    · exact (ae_restrict_mem measurableSet_Ioi).mono fun a ha y hy => by
        rw [L.norm_map]
        exact hb' y hy a ha
    · exact (ae_restrict_mem measurableSet_Ioi).mono fun a ha y hy => by
        have hs := ((hh.contDiffAt (hU.mem_nhds (hmem y hy a ha))).differentiableAt_iteratedFDeriv
          (show (r : ℕ∞ω) < (∞ : ℕ∞ω) from by exact_mod_cast (ENat.natCast_lt_top r))).hasFDerivAt
        simpa only [fderiv_iteratedFDeriv, Function.comp_def, id_eq, L, J,
          ContinuousLinearMap.comp_id] using hs.comp y ((hasFDerivAt_id y).add_const (v a))
  have he (r : ℕ) :
      EqOn (iteratedFDeriv ℝ r (fun y => ∫ a, h (y + v a) ∂μ))
        (fun y => ∫ a, J r y a ∂μ) V := by
    induction r with
    | zero =>
      intro x hx
      rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
      exact ((continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.integral_comp_comm
        (fun a => h (x + v a))).symm
    | succ r ih =>
      intro x hx
      have hVx : ∀ᶠ y in 𝓝 x, y ∈ V := hV.mem_nhds hx
      have heq : _ =ᶠ[𝓝 x] _ := hVx.mono ih
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, heq.fderiv_eq,
        (hd r x hx).fderiv, LinearIsometryEquiv.symm_apply_apply]
  refine ⟨?_, he⟩
  apply contDiffOn_of_differentiableOn
  intro r _ x hx
  have hVx : ∀ᶠ y in 𝓝 x, y ∈ V := hV.mem_nhds hx
  apply DifferentiableWithinAt.congr_of_eventuallyEq
    ((hd r x hx).congr_of_eventuallyEq (hVx.mono (he r))).differentiableAt.differentiableWithinAt
  · exact (nhdsWithin_le_nhds : 𝓝[V] x ≤ 𝓝 x) (hVx.mono (iteratedFDerivWithin_of_isOpen r hV))
  · exact iteratedFDerivWithin_of_isOpen r hV hx


@[expose] public def Rapid {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Point d × ℝ → F) : Prop :=
  ∀ (r : ℕ) (q : ℝ), q < -1 → ∃ C ≥ 0, ∀ z ∈ cylinder d,
    ‖iteratedFDeriv ℝ r f z‖ ≤ C * (1 + z.2) ^ q

public theorem smoothNear_at {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E} {f : E → F}
    (hf : SmoothNear S f) {x : E} (hx : x ∈ S) : ContDiffAt ℝ ∞ f x := by
  obtain ⟨U, hU, hSU, hfU⟩ := hf
  exact hfU.contDiffAt (hU.mem_nhds (hSU hx))

public theorem primitive_integrable {h : LiftFunction d m}
    (hs : SmoothNear (cylinder d) h) (hd : Rapid h) (r : ℕ) (θ : Point d) {t : ℝ}
    (ht : 0 ≤ t) : IntegrableOn (fun a => iteratedFDeriv ℝ r h (θ, a)) (Ioi t) := by
  obtain ⟨C, _, hC⟩ := hd r (-2) (by norm_num)
  obtain ⟨U, hU, hsub, hUdiff⟩ := hs
  have hh := hUdiff.continuousOn_iteratedFDerivWithin (m := r) (by simp) hU.uniqueDiffOn
  have hj : ContinuousOn (iteratedFDeriv ℝ r h) U :=
    hh.congr (iteratedFDerivWithin_of_isOpen r hU).symm
  have hm : ContinuousOn (fun a => iteratedFDeriv ℝ r h (θ, a)) (Ioi t) :=
    hj.comp (by fun_prop) (fun a ha => hsub (ht.trans ha.le))
  have hi : IntegrableOn (fun a : ℝ => (1 + a) ^ (-2 : ℝ)) (Ioi t) := by
    simpa only [add_comm] using integrableOn_add_rpow_Ioi_of_lt
      (a := -2) (m := 1) (by norm_num) (by linarith : -1 < t)
  exact (hi.const_mul C).mono' (hm.aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono fun a ha => hC (θ, a) (ht.trans ha.le))

public theorem primitive_local {h : LiftFunction d m}
    (hs : SmoothNear (cylinder d) h) (hd : Rapid h) {z : Point d × ℝ} (hz : z ∈ cylinder d) :
    ∃ V, IsOpen V ∧ z ∈ V ∧ ContDiffOn ℝ ∞ (dataSourcePrimitive h) V ∧
      ∀ r x, x ∈ V → iteratedFDeriv ℝ r (dataSourcePrimitive h) x =
        -(∫ a in Ioi x.2, iteratedFDeriv ℝ r h (x.1, a)) := by
  obtain ⟨U, hU, hsub, hUdiff⟩ := hs
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hsub
    (show (z.1, (0 : ℝ)) ∈ cylinder d from by simp [cylinder])))
  let ρ := min (ε / 2) (1 / 2)
  have hρ : 0 < ρ := lt_min (by linarith) (by norm_num)
  have hρε : ρ < ε := (min_le_left _ _).trans_lt (by linarith)
  have hρ₁ : ρ ≤ 1 / 2 := min_le_right _ _
  have hz₀ : 0 ≤ z.2 := hz
  let V := Metric.ball z ρ
  let S := Metric.closedBall z.1 ρ ×ˢ Icc (-ρ) (z.2 + ρ + 1)
  have hStrip (x : Point d × ℝ) (h₁ : dist x.1 z.1 ≤ ρ) (h₂ : -ρ ≤ x.2) :
      x ∈ U := by
    by_cases hx : 0 ≤ x.2
    · exact hsub hx
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero,
      abs_of_neg (lt_of_not_ge hx)]
    exact ⟨h₁.trans_lt hρε, (neg_le.2 h₂).trans_lt hρε⟩
  have hS : S ⊆ U := fun x hx => hStrip x hx.1 hx.2.1
  have hdist (x : Point d × ℝ) (hx : x ∈ V) :
      dist x.1 z.1 < ρ ∧ |x.2 - z.2| < ρ := by
    simpa only [V, Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq] using hx
  have hmem : ∀ x ∈ V, ∀ a > 0, x + (0, a) ∈ U := by
    intro x hx a ha
    obtain ⟨hx₁, hx₂⟩ := hdist x hx
    exact hStrip _ (by simpa using hx₁.le) (by
      change -ρ ≤ x.2 + a
      linarith [(abs_lt.mp hx₂).1])
  have hdom : ∀ r : ℕ, ∃ b : ℝ → ℝ, IntegrableOn b (Ioi 0) ∧
      ∀ x ∈ V, ∀ a > 0, ‖iteratedFDeriv ℝ r h (x + (0, a))‖ ≤ b a := by
    intro r
    have hcont := (hUdiff.continuousOn_iteratedFDerivWithin (m := r) (by simp) hU.uniqueDiffOn).congr
      (iteratedFDerivWithin_of_isOpen r hU).symm
    obtain ⟨L, hL⟩ := ((isCompact_closedBall z.1 ρ).prod isCompact_Icc).bddAbove_image
      ((hcont.mono hS).norm)
    obtain ⟨B, hB₀, hB⟩ := hd r (-2) (by norm_num)
    have hi : IntegrableOn (fun a : ℝ => (1 + a) ^ (-2 : ℝ)) (Ioi 0) := by
      simpa only [add_comm] using integrableOn_add_rpow_Ioi_of_lt
        (a := -2) (m := 1) (by norm_num) (by norm_num : -1 < (0 : ℝ))
    refine ⟨fun a => (4 * max L B) * (1 + a) ^ (-2 : ℝ), hi.const_mul _, ?_⟩
    intro x hx a ha
    obtain ⟨hx₁, hx₂⟩ := hdist x hx
    have hxlo : -ρ ≤ x.2 := by linarith [(abs_lt.mp hx₂).1]
    have hb : 0 ≤ max L B := hB₀.trans (le_max_right _ _)
    have hn : (1 + a) ^ (-2 : ℝ) = ((1 + a) ^ 2)⁻¹ := by
      rw [Real.rpow_neg (by positivity), Real.rpow_ofNat]
    by_cases hcut : a ≤ 1
    · have hs' : x + (0, a) ∈ S := by
        refine ⟨?_, ?_, ?_⟩
        · simpa [Metric.mem_closedBall] using hx₁.le
        · change -ρ ≤ x.2 + a
          linarith
        · change x.2 + a ≤ z.2 + ρ + 1
          linarith [(abs_lt.mp hx₂).2]
      refine (hL (mem_image_of_mem _ hs')).trans ((le_max_left L B).trans ?_)
      change max L B ≤ (4 * max L B) * (1 + a) ^ (-2 : ℝ)
      rw [hn, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      have hsq : (1 + a) ^ 2 ≤ 4 := by nlinarith
      simpa only [mul_comm (max L B) 4] using mul_le_mul_of_nonneg_left hsq hb
    · have ht : (0 : ℝ) ≤ (x + (0, a)).2 := by change 0 ≤ x.2 + a; linarith
      refine (hB _ ht).trans ?_
      change B * (1 + (x.2 + a)) ^ (-2 : ℝ) ≤ _
      have hbase : (1 + a) / 2 ≤ 1 + (x.2 + a) := by linarith
      calc
        _ ≤ max L B * ((1 + a) / 2) ^ (-2 : ℝ) :=
          mul_le_mul (le_max_right _ _)
            (Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by norm_num))
            (Real.rpow_nonneg (by positivity) _) hb
        _ = _ := by
          rw [Real.div_rpow (by positivity) (by norm_num), hn]
          norm_num
          ring
  obtain ⟨hc, hjet⟩ :=
    differentiate_shifted_integral hU Metric.isOpen_ball hUdiff (fun a => (0, a))
      hmem hdom (by fun_prop)
  have he : dataSourcePrimitive h = fun x => -(∫ a in Ioi (0 : ℝ), h (x + (0, a))) :=
    funext fun x => congrArg Neg.neg (integral_shift_ray_prod h x).symm
  refine ⟨V, Metric.isOpen_ball, Metric.mem_ball_self hρ, ?_, ?_⟩
  · rw [he]
    exact hc.neg
  · intro r x hx
    rw [he]
    change iteratedFDeriv ℝ r (-(fun x => ∫ a in Ioi (0 : ℝ), h (x + (0, a)))) x = _
    rw [iteratedFDeriv_neg_apply, hjet r x hx, integral_shift_ray_prod]


public theorem primitive_smooth {h : LiftFunction d m}
    (hs : SmoothNear (cylinder d) h) (hd : Rapid h) :
    SmoothNear (cylinder d) (dataSourcePrimitive h) := by
  let ι := {V : Set (Point d × ℝ) // IsOpen V ∧ ContDiffOn ℝ ∞ (dataSourcePrimitive h) V}
  refine ⟨⋃ V : ι, V.1, isOpen_iUnion (fun V => V.2.1), ?_,
    (contDiffOn_iUnion_iff_of_isOpen (fun V : ι => V.2.1)).2 (fun V => V.2.2)⟩
  intro x hx
  obtain ⟨V, hV, hxV, hK, _⟩ := primitive_local hs hd hx
  exact mem_iUnion.2 ⟨⟨V, hV, hK⟩, hxV⟩

public theorem primitive_rapid {h : LiftFunction d m}
    (hs : SmoothNear (cylinder d) h) (hd : Rapid h) :
    Rapid (dataSourcePrimitive h) := by
  intro r q hq
  obtain ⟨C, hC, hdec⟩ := hd r (q - 2) (by linarith)
  let p := fun a : ℝ => (1 + a) ^ (-2 : ℝ)
  have hp : IntegrableOn p (Ioi 0) := by
    simpa only [p, add_comm] using integrableOn_add_rpow_Ioi_of_lt
      (a := -2) (m := 1) (by norm_num) (by norm_num : -1 < (0 : ℝ))
  have hp₀ (a : ℝ) (ha : 0 < a) : 0 ≤ p a := Real.rpow_nonneg (by linarith) _
  let P := ∫ a in Ioi (0 : ℝ), p a
  have hP : 0 ≤ P := setIntegral_nonneg measurableSet_Ioi hp₀
  refine ⟨C * P, mul_nonneg hC hP, ?_⟩
  rintro ⟨θ, t⟩ ht
  have ht₀ : 0 ≤ t := ht
  obtain ⟨V, _, hxV, _, hj⟩ := primitive_local hs hd ht
  rw [hj r (θ, t) hxV, norm_neg]
  change ‖∫ a in Ioi t, iteratedFDeriv ℝ r h (θ, a)‖ ≤ C * P * (1 + t) ^ q
  have hp' := hp.mono_set (fun _ ha => ht₀.trans_lt ha)
  have hdom (a : ℝ) (ha : a ∈ Ioi t) :
      ‖iteratedFDeriv ℝ r h (θ, a)‖ ≤ (C * (1 + t) ^ q) * p a := by
    have ha₀ : 0 ≤ a := ht₀.trans ha.le
    refine (hdec (θ, a) ha₀).trans ?_
    change C * (1 + a) ^ (q - 2) ≤ _
    rw [sub_eq_add_neg, Real.rpow_add (by positivity : 0 < 1 + a), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [ha.le]) (by linarith)) hC)
      (hp₀ a (ht₀.trans_lt ha))
  calc
    _ ≤ ∫ a in Ioi t, ‖iteratedFDeriv ℝ r h (θ, a)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ a in Ioi t, (C * (1 + t) ^ q) * p a :=
      setIntegral_mono_on (primitive_integrable hs hd r θ ht₀).norm (hp'.const_mul _)
        measurableSet_Ioi hdom
    _ ≤ (C * P) * (1 + t) ^ q := by
      rw [integral_const_mul]
      calc
        _ ≤ (C * (1 + t) ^ q) * P := mul_le_mul_of_nonneg_left
          (setIntegral_mono_set hp ((ae_restrict_mem measurableSet_Ioi).mono hp₀)
            (Eventually.of_forall (fun _ ha => ht₀.trans_lt ha))) (by positivity)
        _ = _ := by ring


public theorem primitive_depth {h : LiftFunction d m}
    (hs : SmoothNear (cylinder d) h) (hd : Rapid h) (θ : Point d) {t : ℝ} (ht : 0 < t) :
    liftDerivs [none] (dataSourcePrimitive h) (θ, t) = h (θ, t) := by
  let a := t / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hat : a < t := by dsimp [a]; linarith
  have hdiff := (smoothNear_at (primitive_smooth hs hd) (show (θ, t) ∈ cylinder d from
    ht.le)).differentiableAt (by simp)
  have hslice : HasDerivAt (fun s : ℝ => (θ, s)) (0, 1) t :=
    (hasDerivAt_const t θ).prodMk (hasDerivAt_id t)
  have hD := hdiff.hasFDerivAt.comp_hasDerivAt t hslice
  have hcont (s : ℝ) (hs₀ : 0 ≤ s) : ContinuousAt (fun b => h (θ, b)) s :=
    (smoothNear_at hs (show (θ, s) ∈ cylinder d from hs₀)).continuousAt.comp
      (by fun_prop)
  have hInt : IntegrableOn (fun s => h (θ, s)) (Ioi a) := by
    have h0 := primitive_integrable hs hd 0 θ ha.le
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply] at h0
    exact (continuousMultilinearCurryFin0 ℝ (Point d × ℝ) (Value m)).symm.integrable_comp_iff.mp h0
  have hlocal (s : ℝ) (has : a < s) :
      dataSourcePrimitive h (θ, s) =
        (∫ b in a..s, h (θ, b)) - (∫ b in Ioi a, h (θ, b)) := by
    rw [← intervalIntegral.integral_Ioi_sub_Ioi hInt has.le]
    unfold dataSourcePrimitive
    abel
  have hderiv : HasDerivAt (fun s : ℝ => dataSourcePrimitive h (θ, s)) (h (θ, t)) t := by
    have hct : ContinuousOn (fun b => h (θ, b)) (uIcc a t) :=
      fun x hx => (hcont x (ha.le.trans ((uIcc_of_le hat.le ▸ hx).1))).continuousWithinAt
    have hae : ∀ᶠ b in 𝓝 t, b ∈ Ioi a := Ioi_mem_nhds hat
    refine ((intervalIntegral.integral_hasDerivAt_right hct.intervalIntegrable ?_ (hcont t ht.le)).sub_const
      (∫ b in Ioi a, h (θ, b))).congr_of_eventuallyEq ?_
    · exact ⟨Ioi a, Ioi_mem_nhds hat,
        ((hInt.aestronglyMeasurable).mono_measure le_rfl)⟩
    · exact hae.mono fun s hs' => hlocal s hs'
  exact hD.unique hderiv

private theorem cylinder_periodic_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point d × ℝ → E} (hS : SmoothNear (cylinder d) f)
    (hP : ∀ t ≥ 0, Periodic (fun θ => f (θ, t))) (v : Point d × ℝ) :
    ∀ t ≥ 0, Periodic (fun θ => fderiv ℝ f (θ, t) v) := by
  have hC : cylinder d = (univ : Set (Point d)) ×ˢ Ici (0 : ℝ) := by
    ext z
    simp [cylinder]
  have hU : UniqueDiffOn ℝ (cylinder d) := by
    rw [hC]
    exact uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)
  intro t ht θ k
  have hf := (smoothNear_at hS (show (θ, t) ∈ cylinder d from ht)).differentiableAt (by simp)
  have hg := (smoothNear_at hS (show (θ + lattice k, t) ∈ cylinder d from ht)).differentiableAt (by simp)
  have htr : HasFDerivAt (fun x : Point d × ℝ => x + (lattice k, 0))
      (ContinuousLinearMap.id ℝ _) (θ, t) :=
    (hasFDerivAt_id (𝕜 := ℝ) (θ, t)).add_const _
  have hg' : HasFDerivAt f (fderiv ℝ f ((θ, t) + (lattice k, 0)))
      ((θ, t) + (lattice k, 0)) := by simpa using hg.hasFDerivAt
  have hshift := hg'.comp (θ, t) htr
  simp only [Prod.mk_add_mk, add_zero, ContinuousLinearMap.comp_id] at hshift
  have heq : EqOn (fun z : Point d × ℝ => f (z + (lattice k, 0))) f (cylinder d) := by
    rintro ⟨x, s⟩ hs
    simpa using hP s hs x k
  have hshift' := hshift.hasFDerivWithinAt.congr heq.symm (heq ht).symm
  have he := (hU (θ, t) ht).eq hshift' hf.hasFDerivAt.hasFDerivWithinAt
  exact DFunLike.congr_fun he v


public structure CylinderSmooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Point d × ℝ → E) : Prop where
  smooth : SmoothNear (cylinder d) f
  periodic : ∀ t ≥ 0, Periodic (fun θ => f (θ, t))

public theorem CylinderSmooth.map {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Point d × ℝ → E}
    (hf : CylinderSmooth f) (L : E →L[ℝ] F) : CylinderSmooth (fun z => L (f z)) := by
  obtain ⟨⟨U, hU, hsub, hu⟩, hp⟩ := hf
  exact ⟨⟨U, hU, hsub, L.contDiff.comp_contDiffOn hu⟩,
    fun t ht x k => congrArg L (hp t ht x k)⟩

public theorem CylinderSmooth.bin {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Point d × ℝ → E} {g : Point d × ℝ → F} (hf : CylinderSmooth f)
    (hg : CylinderSmooth g) {op : E × F → G} (hop : ContDiff ℝ ∞ op) :
    CylinderSmooth (fun z => op (f z, g z)) := by
  obtain ⟨⟨U, hU, hu, huf⟩, hp⟩ := hf
  obtain ⟨⟨V, hV, hv, hvg⟩, hq⟩ := hg
  refine ⟨⟨U ∩ V, hU.inter hV, fun z hz => ⟨hu hz, hv hz⟩,
    hop.comp_contDiffOn ((huf.mono inter_subset_left).prodMk (hvg.mono inter_subset_right))⟩, ?_⟩
  intro t ht x k
  exact congrArg₂ (fun a b => op (a, b)) (hp t ht x k) (hq t ht x k)

public theorem CylinderSmooth.sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Point d × ℝ → E} (hf : CylinderSmooth f) (hg : CylinderSmooth g) :
    CylinderSmooth (f - g) :=
  hf.bin hg (op := fun p => p.1 - p.2) (by fun_prop)

public theorem CylinderSmooth.smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point d × ℝ → ℝ} {g : Point d × ℝ → E} (hf : CylinderSmooth f)
    (hg : CylinderSmooth g) : CylinderSmooth (fun z => f z • g z) :=
  hf.bin hg (op := fun p => p.1 • p.2) (by fun_prop)

public theorem CylinderSmooth.sum {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset I) {f : I → Point d × ℝ → E} (hf : ∀ i ∈ S, CylinderSmooth (f i)) :
    CylinderSmooth (fun z => ∑ i ∈ S, f i z) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using (show CylinderSmooth (fun _ : Point d × ℝ => (0 : E)) from
      ⟨⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩, fun _ _ _ _ => rfl⟩)
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).bin
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))
      (op := fun p => p.1 + p.2) (by fun_prop)

public theorem CylinderSmooth.direction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point d × ℝ → E} (hf : CylinderSmooth f) (v : Point d × ℝ) :
    CylinderSmooth (fun z => fderiv ℝ f z v) := by
  refine ⟨?_, cylinder_periodic_deriv hf.smooth hf.periodic v⟩
  obtain ⟨U, hU, hsub, hu⟩ := hf.smooth
  exact ⟨U, hU, hsub,
    ((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hu).2.clm_apply contDiffOn_const⟩

public theorem rapid_map {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Point d × ℝ → E}
    (hf : CylinderSmooth f) (hr : Rapid f) (L : E →L[ℝ] F) : Rapid (fun z => L (f z)) := by
  intro r q hq
  obtain ⟨B, hB, hb⟩ := hr r q hq
  refine ⟨‖L‖ * B, by positivity, fun z hz => ?_⟩
  rw [mul_assoc]
  exact (L.norm_iteratedFDeriv_comp_left (smoothNear_at hf.smooth hz) (by simp : (r : ℕ∞ω) ≤ (∞ : ℕ∞ω))).trans
    (mul_le_mul_of_nonneg_left (hb z hz) (norm_nonneg _))

public theorem rapid_sum {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset I) {f : I → Point d × ℝ → E} (hf : ∀ i ∈ S, CylinderSmooth (f i))
    (hs : ∀ i ∈ S, Rapid (f i)) : Rapid (fun z => ∑ i ∈ S, f i z) := by
  classical
  intro r q hq
  choose B hB hb using fun i : S => hs i i.2 r q hq
  refine ⟨∑ i : S, B i, Finset.sum_nonneg (fun i _ => hB i), fun z hz => ?_⟩
  rw [iteratedFDeriv_fun_sum_apply (fun i hi => (smoothNear_at (hf i hi).smooth hz).of_le (by simp))]
  refine (norm_sum_le _ _).trans ?_
  rw [← Finset.sum_attach S, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => hb i z hz

public theorem rapid_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Point d × ℝ → E} (hf : CylinderSmooth f) (hg : CylinderSmooth g)
    (hf' : Rapid f) (hg' : Rapid g) : Rapid (f - g) := by
  intro r q hq
  obtain ⟨B, hB, hb⟩ := hf' r q hq
  obtain ⟨C, hC, hc⟩ := hg' r q hq
  refine ⟨B + C, by positivity, fun z hz => ?_⟩
  rw [iteratedFDeriv_sub_apply ((smoothNear_at hf.smooth hz).of_le (by simp))
    ((smoothNear_at hg.smooth hz).of_le (by simp)), add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hb z hz) (hc z hz))

public theorem rapid_direction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point d × ℝ → E} (hf : CylinderSmooth f) (hf' : Rapid f) (v : Point d × ℝ) :
    Rapid (fun z => fderiv ℝ f z v) := by
  intro r q hq
  obtain ⟨B, hB, hb⟩ := hf' (r + 1) q hq
  refine ⟨‖v‖ * B, by positivity, fun z hz => ?_⟩
  rw [mul_assoc]
  refine (norm_iteratedFDeriv_clm_apply_const
    ((smoothNear_at hf.smooth hz).fderiv_right (by simp) : ContDiffAt ℝ ∞ (fderiv ℝ f) z)
    (by simp)).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_mul_of_nonneg_left (hb z hz) (norm_nonneg _)

public theorem rapid_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point d × ℝ → ℝ} {g : Point d × ℝ → E}
    (hf : CylinderSmooth f) (hg : CylinderSmooth g)
    (hf' : ∀ r : ℕ, ∃ B ≥ 0, ∀ z ∈ cylinder d, ‖iteratedFDeriv ℝ r f z‖ ≤ B)
    (hg' : Rapid g) : Rapid (fun z => f z • g z) := by
  intro r q hq
  choose B hB hb using hf'
  choose C hC hc using fun j => hg' j q hq
  refine ⟨∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * B j * C (r - j),
    Finset.sum_nonneg (fun j _ => by positivity [hB j, hC (r - j)]), fun z hz => ?_⟩
  obtain ⟨U, hU, hsub, hu⟩ := hf.smooth
  obtain ⟨V, hV, hsub', hv⟩ := hg.smooth
  have hW := hU.inter hV
  have hz' : z ∈ U ∩ V := ⟨hsub hz, hsub' hz⟩
  have h := norm_iteratedFDerivWithin_smul_le (hu.mono inter_subset_left)
    (hv.mono inter_subset_right) hW.uniqueDiffOn hz' (by simp : (r : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  simp_rw [iteratedFDerivWithin_of_isOpen _ hW hz'] at h
  refine h.trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hb j z hz) (hc (r - j) z hz) (norm_nonneg _) (hB j))
    (Nat.cast_nonneg _)

public theorem torus_finite (d : ℕ) : IsFiniteMeasure (torus d) :=
  ⟨by rw [(TorusQuotientMeasure.proof d).2]; exact ENNReal.one_lt_top⟩

public theorem cylinder_ae (d : ℕ) :
    ∀ᵐ z ∂cylinderMeasure d, z ∈ cylinder d := by
  have h : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), 0 ≤ t :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ ht => ht.le
  exact Measure.quasiMeasurePreserving_snd.ae h

public theorem cylinder_jet_measurable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point d × ℝ → E} (hf : SmoothNear (cylinder d) f) (r : ℕ) :
    AEStronglyMeasurable (iteratedFDeriv ℝ r f) (cylinderMeasure d) := by
  obtain ⟨U, hU, hu, hf⟩ := hf
  have hc := (hf.continuousOn_iteratedFDerivWithin (m := r) (by simp) hU.uniqueDiffOn).congr
    (iteratedFDerivWithin_of_isOpen r hU).symm
  rw [← Measure.restrict_eq_self_of_ae_mem (cylinder_ae d)]
  exact (hc.mono hu).aestronglyMeasurable (measurableSet_le measurable_const measurable_snd)

public theorem rapid_memLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point d × ℝ → E} (hf : CylinderSmooth f) (hr : Rapid f) (r : ℕ) :
    MemLp (iteratedFDeriv ℝ r f) 2 (cylinderMeasure d) := by
  let := torus_finite d
  obtain ⟨C, hC, h⟩ := hr r (-2) (by norm_num)
  have hi : IntegrableOn (fun t : ℝ => (1 + t) ^ (-4 : ℝ)) (Ioi 0) := by
    simpa only [add_comm] using integrableOn_add_rpow_Ioi_of_lt
      (a := -4) (m := 1) (by norm_num) (by norm_num : -1 < (0 : ℝ))
  apply (memLp_two_iff_integrable_sq_norm (cylinder_jet_measurable hf.smooth r)).2
  refine ((hi.const_mul (C ^ 2)).comp_snd (torus d)).mono'
    (by exact (cylinder_jet_measurable hf.smooth r).norm.pow 2) ?_
  filter_upwards [cylinder_ae d] with z hz
  have hz₀ : 0 ≤ z.2 := hz
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hb := pow_le_pow_left₀ (norm_nonneg _) (h z hz) 2
  convert hb using 1
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ 1 + z.2)]
  norm_num


@[expose] public def direction (n : Point d) (i : Fin d) : Point d × ℝ :=
  (project n (basis i), -n i)

public theorem coord_sum (x : Point d) : ∑ i, x i • basis i = x := by
  ext i
  simp [basis, Pi.single_apply, Finset.sum_apply]

public theorem normal_directions (n : Point d) (hn : ‖n‖ = 1) :
    ∑ i, n i • direction n i = (0, -1) := by
  have hs : ∑ i, n i * n i = 1 := by
    simpa only [pow_two, hn, one_mul] using (EuclideanSpace.real_norm_sq_eq n).symm
  apply Prod.ext
  · change (ContinuousLinearMap.fst ℝ (Point d) ℝ) (∑ i, n i • direction n i) = 0
    rw [map_sum]
    have hinner (i : Fin d) : inner ℝ n (basis i) = n i := by
      simp [basis, EuclideanSpace.inner_single_right]
    simp only [map_smul, ContinuousLinearMap.coe_fst', direction, project, hinner]
    simp only [smul_sub, smul_smul, Finset.sum_sub_distrib, ← Finset.sum_smul, hs,
      one_smul, coord_sum, sub_self]
  · change (ContinuousLinearMap.snd ℝ (Point d) ℝ) (∑ i, n i • direction n i) = -1
    rw [map_sum]
    change ∑ i, n i * (-n i) = -1
    simp only [mul_neg, Finset.sum_neg_distrib, hs]

private theorem change_direction (n₁ n₂ : Point d) (hn : ‖n₁‖ = 1) (i : Fin d) :
    direction n₂ i = (∑ j, project n₂ (basis i) j • liftAxis (some j)) +
      n₂ i • ∑ j, n₁ j • direction n₁ j := by
  have hp (x : Point d) : ∑ j, x j • liftAxis (some j) = (x, 0) := by
    apply Prod.ext
    · change (ContinuousLinearMap.fst ℝ (Point d) ℝ) (∑ j, x j • liftAxis (some j)) = x
      rw [map_sum]
      exact coord_sum x
    · change (ContinuousLinearMap.snd ℝ (Point d) ℝ) (∑ j, x j • liftAxis (some j)) = 0
      rw [map_sum]
      simp [liftAxis]
  rw [hp, normal_directions n₁ hn]
  simp [direction, mul_neg]

public theorem profile_rapid {n : Point d} {u : LiftFunction d m} {κ η : ℝ}
    (hκ : 0 < κ) (hk : κ ≤ 1) (hη : η < 1)
    (h : ∀ j J, ∃ B > 0, DataProfileJet n u κ η j J B) :
    (∀ i, Rapid (liftDeriv n i u)) ∧ (∀ i, Rapid (liftDerivs [some i] u)) := by
  have hb (q : ℝ) {J : ℕ} (hJ : -(J : ℝ) ≤ q) {t : ℝ} (ht : 0 ≤ t) :
      (1 + κ * t) ^ (-(J : ℝ)) ≤ κ ^ (-(J : ℝ)) * (1 + t) ^ q := by
    have hp : 0 < 1 + t := by positivity
    calc
      _ ≤ (κ * (1 + t)) ^ (-(J : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by simp)
      _ = κ ^ (-(J : ℝ)) * (1 + t) ^ (-(J : ℝ)) :=
        Real.mul_rpow hκ.le hp.le
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by linarith) hJ) (by positivity)
  constructor
  · intro i r q _
    obtain ⟨J, hJ⟩ := exists_nat_gt (-q)
    obtain ⟨B, hB, hjet⟩ := h r J
    refine ⟨B * κ ^ (-(J : ℝ)), by positivity, ?_⟩
    rintro ⟨θ, t⟩ (ht : 0 ≤ t)
    refine ((hjet r le_rfl θ t ht).1 i).trans ?_
    rw [mul_assoc]
    have hle := Real.rpow_le_one_of_one_le_of_nonpos (show 1 ≤ 1 + t by linarith)
      (show η - 1 ≤ 0 by linarith)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left
      (Real.rpow_nonneg (by positivity) _) hle).trans (hb q (by linarith) ht)) hB.le
  · intro i r q _
    obtain ⟨J, hJ⟩ := exists_nat_gt (-q)
    obtain ⟨B, hB, hjet⟩ := h r J
    refine ⟨B * κ ^ (-η) * κ ^ (-(J : ℝ)), by positivity, ?_⟩
    rintro ⟨θ, t⟩ (ht : 0 ≤ t)
    refine ((hjet r le_rfl θ t ht).2 i).trans ?_
    calc
      _ ≤ (B * κ ^ (-η)) * (κ ^ (-(J : ℝ)) * (1 + t) ^ q) :=
        mul_le_mul_of_nonneg_left (hb q (by linarith) ht) (by positivity)
      _ = _ := by simp only [mul_assoc]

public theorem direction_rapid {n₁ : Point d} {u : LiftFunction d m}
    (hn : ‖n₁‖ = 1) (hu : CylinderSmooth u) (h₁ : ∀ i, Rapid (liftDeriv n₁ i u))
    (h₂ : ∀ i, Rapid (liftDerivs [some i] u)) (n₂ : Point d) (i : Fin d) :
    Rapid (liftDeriv n₂ i u) := by
  let S (a : ℝ) := a • ContinuousLinearMap.id ℝ (Value m)
  have eq : liftDeriv n₂ i u = fun z =>
      (∑ j, S (project n₂ (basis i) j) (liftDerivs [some j] u z)) +
      S (n₂ i) (∑ j, S (n₁ j) (liftDeriv n₁ j u z)) := by
    funext z
    unfold liftDeriv
    change fderiv ℝ u z (direction n₂ i) = _
    rw [change_direction n₁ n₂ hn, map_add, map_smul, map_sum, map_sum]
    simp only [map_smul, S, smul_apply, ContinuousLinearMap.id_apply,
      liftDerivs]
    rfl
  have hphase j := hu.direction (liftAxis (some j))
  have hproj j := hu.direction (direction n₁ j)
  have hp := rapid_sum Finset.univ (fun j _ => (hphase j).map (S _))
    (fun j _ => rapid_map (hphase j) (h₂ j) (S (project n₂ (basis i) j)))
  have hq := rapid_sum Finset.univ (fun j _ => (hproj j).map (S _))
    (fun j _ => rapid_map (hproj j) (h₁ j) (S (n₁ j)))
  have hps := CylinderSmooth.sum Finset.univ
    (fun j _ => (hphase j).map (S (project n₂ (basis i) j)))
  have hqs := (CylinderSmooth.sum Finset.univ (fun j _ => (hproj j).map (S (n₁ j)))).map (S (n₂ i))
  rw [eq]
  intro r q hq₀
  obtain ⟨B, hB, hb⟩ := hp r q hq₀
  obtain ⟨C, hC, hc⟩ := rapid_map (CylinderSmooth.sum Finset.univ
    (fun j _ => (hproj j).map (S (n₁ j)))) hq (S (n₂ i)) r q hq₀
  refine ⟨B + C, by positivity, fun z hz => ?_⟩
  change ‖iteratedFDeriv ℝ r (fun z =>
    (∑ j, S (project n₂ (basis i) j) (fderiv ℝ u z (liftAxis (some j)))) +
    S (n₂ i) (∑ j, S (n₁ j) (fderiv ℝ u z (direction n₁ j)))) z‖ ≤ _
  rw [fun_iteratedFDeriv_add_apply ((smoothNear_at hps.smooth hz).of_le (by simp))
    ((smoothNear_at hqs.smooth hz).of_le (by simp)), add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hb z hz) (hc z hz))


@[expose] public def shift (n : Point d) : (Point d × ℝ) →L[ℝ] Point d :=
  ContinuousLinearMap.fst ℝ _ _ -
    (ContinuousLinearMap.snd ℝ _ _).smulRight n

public theorem periodic_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : Point d → E} (ha : Periodic a) (r : ℕ) :
    Periodic (iteratedFDeriv ℝ r a) := by
  intro x k
  rw [← iteratedFDeriv_comp_add_right, show (fun y => a (y + lattice k)) = a from
    funext fun y => ha y k]

public theorem shift_smooth {a : Point d → ℝ} (ha : TorusSmooth a) (n : Point d) :
    CylinderSmooth (fun z => a (shift n z)) := by
  refine ⟨⟨univ, isOpen_univ, subset_univ _, (ha.1.comp (shift n).contDiff).contDiffOn⟩, ?_⟩
  intro t _ x k
  change a (x + lattice k - t • n) = a (x - t • n)
  rw [add_sub_right_comm]
  exact ha.2 _ _

public theorem shift_bound {a : Point d → ℝ} (ha : TorusSmooth a) (n : Point d) (r : ℕ) :
    ∃ B ≥ 0, ∀ z ∈ cylinder d, ‖iteratedFDeriv ℝ r (fun z => a (shift n z)) z‖ ≤ B := by
  obtain ⟨B, hB, hb⟩ := (TorusSmoothData.proof d (iteratedFDeriv ℝ r a)
    ⟨ha.1.iteratedFDeriv_right (by simp), periodic_jet ha.2 r⟩).2 0
  refine ⟨B * ‖shift n‖ ^ r, by positivity, fun z _ => ?_⟩
  change ‖iteratedFDeriv ℝ r (a ∘ shift n) z‖ ≤ _
  rw [(shift n).iteratedFDeriv_comp_right ha.1 z (by simp)]
  refine ((iteratedFDeriv ℝ r a (shift n z)).norm_compContinuousLinearMap_le _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (hb [] (by simp) _) (by positivity)

@[expose] public def entryMap (α β : Fin m) : Value m →L[ℝ] Value m :=
  (EuclideanSpace.proj β).smulRight (basis α)

@[expose] public def coeffEntry (A : Coeff d m) (i j : Fin d) (α β : Fin m) (x : Point d) : ℝ :=
  A x i j α β

public theorem coeff_smooth {A : Coeff d m} (hA : SmoothCoefficients A)
    (i j : Fin d) (α β : Fin m) : TorusSmooth (coeffEntry A i j α β) :=
  ⟨hA.2 i j α β, fun x k => congrArg (fun T : Tensor d m => T i j α β) (hA.1 x k)⟩

public theorem flux_sum (A : Coeff d m) (n : Point d) (u : LiftFunction d m) (i : Fin d) :
    liftFlux A n u i = fun z => ∑ j, ∑ α, ∑ β,
      coeffEntry A i j α β (shift n z) • entryMap α β (liftDeriv n j u z) := by
  funext z
  ext γ
  change (∑ j, ∑ β, A (z.1 - z.2 • n) i j γ β * liftDeriv n j u z β) =
    (EuclideanSpace.proj γ) (∑ j, ∑ α, ∑ β,
      coeffEntry A i j α β (shift n z) • entryMap α β (liftDeriv n j u z))
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro β _
  have he (α : Fin m) : (EuclideanSpace.proj γ) (entryMap α β (liftDeriv n j u z)) =
      liftDeriv n j u z β * (if α = γ then 1 else 0) := by
    change liftDeriv n j u z β * (basis α) γ = _
    simp [basis, eq_comm]
  simp only [he, smul_eq_mul]
  simp [coeffEntry, shift, mul_ite]

public theorem flux_smooth {A : Coeff d m} (hA : SmoothCoefficients A) (n : Point d)
    {u : LiftFunction d m} (hu : CylinderSmooth u) (i : Fin d) :
    CylinderSmooth (liftFlux A n u i) := by
  rw [flux_sum]
  apply CylinderSmooth.sum Finset.univ
  intro j _
  apply CylinderSmooth.sum Finset.univ
  intro α _
  apply CylinderSmooth.sum Finset.univ
  intro β _
  exact (shift_smooth (coeff_smooth hA i j α β) n).smul
    ((hu.direction (direction n j)).map (entryMap α β))

public theorem flux_rapid {A : Coeff d m} (hA : SmoothCoefficients A) (n : Point d)
    {u : LiftFunction d m} (hu : CylinderSmooth u) (hd : ∀ j, Rapid (liftDeriv n j u))
    (i : Fin d) : Rapid (liftFlux A n u i) := by
  rw [flux_sum]
  refine rapid_sum Finset.univ (fun j _ => CylinderSmooth.sum Finset.univ
    (fun α _ => CylinderSmooth.sum Finset.univ (fun β _ => ?_))) ?_
  · exact (shift_smooth (coeff_smooth hA i j α β) n).smul
      ((hu.direction (direction n j)).map (entryMap α β))
  intro j _
  refine rapid_sum Finset.univ (fun α _ => CylinderSmooth.sum Finset.univ
    (fun β _ => ?_)) ?_
  · exact (shift_smooth (coeff_smooth hA i j α β) n).smul
      ((hu.direction (direction n j)).map (entryMap α β))
  intro α _
  refine rapid_sum Finset.univ (fun β _ => ?_) ?_
  · exact (shift_smooth (coeff_smooth hA i j α β) n).smul
      ((hu.direction (direction n j)).map (entryMap α β))
  intro β _
  exact rapid_smul (shift_smooth (coeff_smooth hA i j α β) n)
    ((hu.direction (direction n j)).map (entryMap α β))
    (shift_bound (coeff_smooth hA i j α β) n)
    (rapid_map (hu.direction (direction n j)) (hd j) (entryMap α β))

public theorem smooth_measurable {f : LiftFunction d m} (h : CylinderSmooth f) :
    AEStronglyMeasurable f (cylinderMeasure d) := by
  obtain ⟨U, _, hs, hf⟩ := h.smooth
  rw [← Measure.restrict_eq_self_of_ae_mem (cylinder_ae d)]
  exact (hf.continuousOn.mono hs).aestronglyMeasurable
    (measurableSet_le measurable_const measurable_snd)

public theorem flux_memLp {A : Coeff d m} (hA : SmoothCoefficients A) {n : Point d}
    {u : LiftFunction d m} (hu : LiftClass n u) (i : Fin d) :
    MemLp (liftFlux A n u i) 2 (cylinderMeasure d) := by
  rw [flux_sum]
  refine memLp_finsetSum _ fun j _ => memLp_finsetSum _ fun α _ => memLp_finsetSum _ fun β _ => ?_
  have hs : CylinderSmooth u := ⟨hu.1, hu.2.1⟩
  let g := fun z => entryMap α β (liftDeriv n j u z)
  obtain ⟨B, _, hb⟩ := shift_bound (coeff_smooth hA i j α β) n 0
  let hg := (continuousMultilinearCurryFin0 ℝ (Point d × ℝ) (Value m)).toContinuousLinearEquiv
  have hG : MemLp g 2 (cylinderMeasure d) := by
    have hder := (hu.2.2 j 0).continuousLinearMap_comp hg.toContinuousLinearMap
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply] at hder
    simpa only [hg, ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      LinearIsometryEquiv.apply_symm_apply, g] using hder.continuousLinearMap_comp (entryMap α β)
  refine hG.of_le_mul (c := B) (smooth_measurable ((shift_smooth (coeff_smooth hA i j α β) n).smul
    ((hs.direction (direction n j)).map (entryMap α β)))) ?_
  filter_upwards [cylinder_ae d] with z hz
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (by simpa [norm_iteratedFDeriv_zero] using hb z hz) (norm_nonneg _)


public theorem slice_smooth {f : LiftFunction d m} (h : CylinderSmooth f) {t : ℝ}
    (ht : 0 ≤ t) : TorusSmooth (fun θ => f (θ, t)) := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun θ => ?_, h.periodic t ht⟩
  exact (smoothNear_at h.smooth (show (θ, t) ∈ cylinder d from ht)).comp θ
    (by fun_prop)

private theorem cell_compact (d : ℕ) : IsCompact {x : Point d | ∀ i, x i ∈ Icc (0 : ℝ) 1} := by
  let e := PiLp.homeomorph 2 (fun _ : Fin d => ℝ)
  have h : {x : Point d | ∀ i, x i ∈ Icc (0 : ℝ) 1} =
      e ⁻¹' (univ.pi fun _ : Fin d => Icc (0 : ℝ) 1) := by
    ext x
    simp [e, Pi.le_def, forall_and]
    rfl
  rw [h]
  exact e.isCompact_preimage.mpr (isCompact_univ_pi fun _ => isCompact_Icc)

private theorem slice_integrable {f : LiftFunction d m} (h : CylinderSmooth f) {t : ℝ}
    (ht : 0 ≤ t) : Integrable (fun θ => f (θ, t)) (torus d) :=
  (((slice_smooth h ht).1.continuous.continuousOn.integrableOn_compact (μ := volume)
    (cell_compact d))).mono_set (fun _ hx i => Ico_subset_Icc_self (hx i))

private theorem phase_depth_div (n : Point d) {F : Fin d → LiftFunction d m}
    (hF : ∀ i, CylinderSmooth (F i)) {t : ℝ} (ht : 0 ≤ t) (θ : Point d) :
    dataLiftDiv n F (θ, t) =
      (∑ i, ∑ j, project n (basis i) j • derivCoord j (fun x => F i (x, t)) θ) -
      ∑ i, n i • fderiv ℝ (F i) (θ, t) (0, 1) := by
  simp only [dataLiftDiv, liftDeriv, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hp : (project n (basis i), (0 : ℝ)) =
      ∑ j, project n (basis i) j • (basis j, (0 : ℝ)) := by
    apply Prod.ext
    · change _ = (ContinuousLinearMap.fst ℝ (Point d) ℝ) _
      rw [map_sum]
      exact (coord_sum _).symm
    · change _ = (ContinuousLinearMap.snd ℝ (Point d) ℝ) _
      rw [map_sum]
      simp
  have hdir : (project n (basis i), -n i) =
      (project n (basis i), (0 : ℝ)) - n i • ((0 : Point d), (1 : ℝ)) := by simp
  rw [hdir, map_sub, map_smul, hp, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  congr 1
  have hθ : HasFDerivAt (fun x : Point d => (x, t))
      ((ContinuousLinearMap.id ℝ (Point d)).prod (0 : Point d →L[ℝ] ℝ)) θ :=
    (hasFDerivAt_id θ).prodMk (hasFDerivAt_const t θ)
  have hf := (smoothNear_at (hF i).smooth (show (θ, t) ∈ cylinder d from ht)).differentiableAt
    (by simp)
  exact (congrArg (fun L : Point d →L[ℝ] Value m => L (basis j))
    (hf.hasFDerivAt.comp θ hθ).fderiv).symm

private theorem face_depth_average_zero (n : Point d) {F : Fin d → LiftFunction d m}
    (hF : ∀ i, CylinderSmooth (F i))
    (hdiv : ∀ θ t, 0 < t → dataLiftDiv n F (θ, t) = 0) {t : ℝ} (ht : 0 < t) :
    (∫ θ, ∑ i, n i • fderiv ℝ (F i) (θ, t) (0, 1) ∂torus d) = 0 := by
  have he (θ : Point d) :
      (∑ i, n i • fderiv ℝ (F i) (θ, t) (0, 1)) = ∑ i, ∑ j, project n (basis i) j • derivCoord j (fun x => F i (x, t)) θ :=
    (sub_eq_zero.mp ((phase_depth_div n hF ht.le θ).symm.trans (hdiv θ t ht))).symm
  simp_rw [he]
  have hh i j := TorusAverageDeriv.proof d (fun θ => F i (θ, t))
    (slice_smooth (hF i) ht.le) j
  let f (i j : Fin d) (x : Point d) :=
    project n (basis i) j • derivCoord j (fun θ => F i (θ, t)) x
  change (∫ θ, ∑ i, ∑ j, f i j θ ∂torus d) = 0
  have hI (i j : Fin d) : Integrable (f i j) (torus d) := (hh i j).1.smul (project n (basis i) j)
  rw [integral_finsetSum Finset.univ (f := fun i θ => ∑ j, f i j θ)
    (fun i _ => integrable_finsetSum _ (fun j _ => hI i j))]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_finsetSum Finset.univ (f := f i) (fun j _ => hI i j)]
  refine Finset.sum_eq_zero fun j _ => ?_
  change (∫ θ, project n (basis i) j • derivCoord j (fun x => F i (x, t)) θ ∂torus d) = 0
  rw [integral_smul, show (∫ θ, derivCoord j (fun x => F i (x, t)) θ ∂torus d) = 0 from
    (hh i j).2, smul_zero]
private theorem face_average_constant (n : Point d) {F : Fin d → LiftFunction d m}
    (hF : ∀ i, CylinderSmooth (F i))
    (hdiv : ∀ θ t, 0 < t → dataLiftDiv n F (θ, t) = 0) {t : ℝ} (ht : 0 ≤ t) :
    average (fun θ => ∑ i, n i • F i (θ, t)) = average (dataFaceFlux n F) := by
  let := torus_finite d
  let G : LiftFunction d m := fun z => ∑ i, n i • F i z
  let D : LiftFunction d m := fun z => ∑ i, n i • fderiv ℝ (F i) z (0, 1)
  have hG : CylinderSmooth G := CylinderSmooth.sum Finset.univ
    (fun i _ => (hF i).map (n i • ContinuousLinearMap.id ℝ _))
  have hD : CylinderSmooth D := CylinderSmooth.sum Finset.univ
    (fun i _ => ((hF i).direction (0, 1)).map (n i • ContinuousLinearMap.id ℝ _))
  change average (fun θ => G (θ, t)) = average (fun θ => G (θ, 0))
  obtain ⟨U, hU, hsub, hDU⟩ := hD.smooth
  have hDi : ContinuousOn D (cylinder d) := hDU.continuousOn.mono hsub
  have hbox : Integrable D ((torus d).prod (volume.restrict (Ioc 0 t))) := by
    rw [torus, Measure.prod_restrict]
    refine (hDi.mono (show {x : Point d | ∀ i, x i ∈ Icc (0 : ℝ) 1} ×ˢ Icc 0 t ⊆
      cylinder d from fun _ hx => hx.2.1)).integrableOn_compact
        ((cell_compact d).prod isCompact_Icc) |>.mono_set ?_
    exact Set.prod_mono (fun _ hx i => Ico_subset_Icc_self (hx i)) Ioc_subset_Icc_self
  have hFTC (θ : Point d) :
      (∫ s in Ioc (0 : ℝ) t, D (θ, s)) = G (θ, t) - G (θ, 0) := by
    rw [← intervalIntegral.integral_of_le ht]
    have hc : ContinuousOn (fun s => D (θ, s)) (uIcc 0 t) :=
      hDi.comp (by fun_prop) (by rw [uIcc_of_le ht]; exact fun s hs => hs.1)
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hc.intervalIntegrable
    intro s hs
    have hs₀ : 0 ≤ s := by rw [uIcc_of_le ht] at hs; exact hs.1
    have hv : HasDerivAt (fun a : ℝ => (θ, a)) (0, 1) s :=
      (hasDerivAt_const s θ).prodMk (hasDerivAt_id s)
    exact HasDerivAt.fun_sum fun i _ =>
      (((smoothNear_at (hF i).smooth (show (θ, s) ∈ cylinder d from hs₀)).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt s hv).const_smul (n i)
  apply sub_eq_zero.mp
  unfold average
  rw [← integral_sub (slice_integrable hG ht) (slice_integrable hG le_rfl)]
  simp_rw [← hFTC]
  rw [integral_integral_swap hbox]
  exact setIntegral_eq_zero_of_ae_eq_zero (ae_of_all _
    fun s hs => face_depth_average_zero n hF hdiv hs.1)
private theorem constant_average_is_zero {G : LiftFunction d m} (hG : CylinderSmooth G)
    (hL' : MemLp G 2 (cylinderMeasure d))
    (hsame : ∀ t ≥ 0, average (fun θ => G (θ, t)) = average (fun θ => G (θ, 0))) :
    average (fun θ => G (θ, 0)) = 0 := by
  let := torus_finite d
  by_contra hn
  let a := ‖average (fun θ => G (θ, 0))‖
  have ha : 0 < a := norm_pos_iff.mpr hn
  have hint : Integrable (fun z => ‖G z‖ ^ 2) (cylinderMeasure d) :=
    (memLp_two_iff_integrable_sq_norm hL'.aestronglyMeasurable).mp hL'
  have hJ := hint.integral_prod_right
  have hlo : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      ‖a ^ 2‖ ≤ ‖∫ θ, ‖G (θ, s)‖ ^ 2 ∂torus d‖ := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ))),
      hint.prod_left_ae] with s hs hsq
    have hk := slice_integrable hG hs.le
    have ha' : a ≤ ∫ θ, ‖G (θ, s)‖ ∂torus d := by
      dsimp only [a]
      rw [← hsame s hs.le]
      exact norm_integral_le_integral_norm _
    have hle := integral_mono (hk.norm.const_mul (2 * a))
      (hsq.add (integrable_const (a ^ 2))) fun θ => by
        change (2 * a) * ‖G (θ, s)‖ ≤ ‖G (θ, s)‖ ^ 2 + a ^ 2
        nlinarith [sq_nonneg (‖G (θ, s)‖ - a)]
    rw [integral_const_mul] at hle
    change (2 * a) * (∫ θ, ‖G (θ, s)‖ ∂torus d) ≤
      ∫ θ, ‖G (θ, s)‖ ^ 2 + a ^ 2 ∂torus d at hle
    rw [integral_add hsq (integrable_const _), integral_const, Measure.real,
      (TorusQuotientMeasure.proof d).2, ENNReal.toReal_one, one_smul] at hle
    rw [Real.norm_of_nonneg (sq_nonneg a),
      Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    nlinarith [mul_le_mul_of_nonneg_left ha' (show 0 ≤ 2 * a by positivity)]
  have hC := hJ.mono' (f := fun _ : ℝ => a ^ 2) aestronglyMeasurable_const
    (hlo.mono fun s hs => by
      rw [Real.norm_of_nonneg (sq_nonneg a)]
      simpa only [Real.norm_of_nonneg (sq_nonneg a),
        Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] using hs)
  obtain hzero | hfinite := integrable_const_iff.mp hC
  · exact (ne_of_gt (sq_pos_of_pos ha)) hzero
  · have hfin := hfinite.measure_univ_lt_top
    rw [Measure.restrict_apply_univ, Real.volume_Ioi] at hfin
    exact lt_irrefl _ hfin

public theorem mean_zero_of_div (n : Point d) {F : Fin d → LiftFunction d m}
    (hF : ∀ i, CylinderSmooth (F i)) (hL : ∀ i, MemLp (F i) 2 (cylinderMeasure d))
    (hdiv : ∀ θ t, 0 < t → dataLiftDiv n F (θ, t) = 0) :
    CellUnknown (dataFaceFlux n F) := by
  let G : LiftFunction d m := fun z => ∑ i, n i • F i z
  have hG : CylinderSmooth G := CylinderSmooth.sum Finset.univ
    (fun i _ => (hF i).map (n i • ContinuousLinearMap.id ℝ _))
  have hL' : MemLp G 2 (cylinderMeasure d) :=
    memLp_finsetSum Finset.univ (f := fun i z => n i • F i z) fun i _ => (hL i).const_smul (n i)
  change TorusSmooth (fun θ => G (θ, 0)) ∧
    Integrable (fun θ => G (θ, 0)) (torus d) ∧ average (fun θ => G (θ, 0)) = 0
  exact ⟨slice_smooth hG le_rfl, slice_integrable hG le_rfl,
    constant_average_is_zero hG hL' (fun _ ht => face_average_constant n hF hdiv ht)⟩

public theorem div_sub (n : Point d) {F G : Fin d → LiftFunction d m} {z : Point d × ℝ}
    (hz : z ∈ cylinder d) (hF : ∀ i, CylinderSmooth (F i)) (hG : ∀ i, CylinderSmooth (G i)) :
    dataLiftDiv n (fun i => F i - G i) z = dataLiftDiv n F z - dataLiftDiv n G z := by
  simp only [dataLiftDiv, ← Finset.sum_sub_distrib, liftDeriv]
  exact Finset.sum_congr rfl fun i _ => by
    rw [fderiv_sub ((smoothNear_at (hF i).smooth hz).differentiableAt (by simp))
      ((smoothNear_at (hG i).smooth hz).differentiableAt (by simp)), sub_apply]

public theorem div_normal (n : Point d) (hn : ‖n‖ = 1) {K : LiftFunction d m}
    (hK : CylinderSmooth K) {z : Point d × ℝ} (hz : z ∈ cylinder d) :
    dataLiftDiv n (fun i y => n i • K y) z = -liftDerivs [none] K z := by
  simp only [dataLiftDiv, liftDeriv, liftDerivs, liftAxis]
  have hd := (smoothNear_at hK.smooth hz).differentiableAt (by simp)
  have he (i : Fin d) : fderiv ℝ (fun y => n i • K y) z = n i • fderiv ℝ K z :=
    (hd.hasFDerivAt.const_smul (n i)).fderiv
  simp only [he, smul_apply, ← map_smul]
  change (∑ i, fderiv ℝ K z (n i • direction n i)) = _
  rw [← map_sum, normal_directions n hn]
  simpa using (fderiv ℝ K z).map_neg (0, 1)

public theorem flux_sub_at (A : Coeff d m) (n : Point d) {u v : LiftFunction d m}
    (hu : CylinderSmooth u) (hv : CylinderSmooth v) (i : Fin d) {z : Point d × ℝ}
    (hz : z ∈ cylinder d) :
    liftFlux A n (u - v) i z = liftFlux A n u i z - liftFlux A n v i z := by
  have hf := (smoothNear_at hu.smooth hz).differentiableAt (by simp)
  have hg := (smoothNear_at hv.smooth hz).differentiableAt (by simp)
  ext α
  simp only [liftFlux, vec, liftDeriv, fderiv_sub hf hg, sub_apply, PiLp.sub_apply,
    WithLp.ofLp_toLp, mul_sub, Finset.sum_sub_distrib]

public theorem rapid_memLp_value {f : LiftFunction d m} (hs : CylinderSmooth f)
    (hr : Rapid f) : MemLp f 2 (cylinderMeasure d) := by
  let L := continuousMultilinearCurryFin0 ℝ (Point d × ℝ) (Value m)
  have h := (rapid_memLp hs hr 0).continuousLinearMap_comp L.toContinuousLinearEquiv.toContinuousLinearMap
  simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, L, LinearIsometryEquiv.apply_symm_apply] using h

end BoundaryLayers.DataComparisonAux
