/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Expansion.Estimates
public import BoundaryLayers.Proofs.Expansion.Decay.Split
import BoundaryLayers.Proofs.Cell.FourierNorms.Main
import BoundaryLayers.Proofs.Expansion.JetCalculus.Conversion
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Sobolev bounds on the half cylinder: from square integrals on the phase cell, at one depth or on a slab of depths,
to pointwise bounds. Used in the expansion paper, Lemmas 6.2 and 6.3. -/

open MeasureTheory Set Filter intervalIntegral
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.Decay

variable {d m : ℕ}

private theorem cylinder_subset_closure (d : ℕ) : cylinder d ⊆ closure (interior (cylinder d)) := by
  have h : cylinder d = (univ : Set (Point d)) ×ˢ Ici (0 : ℝ) := by
    ext z
    simp [cylinder]
  rw [h, interior_prod_eq, closure_prod_eq, interior_univ, closure_univ, interior_Ici, closure_Ioi]

/-- Functions which are smooth near the cylinder and periodic have periodic derivatives, also at depth zero. -/
public theorem iteratedFDeriv_periodic {F : Point d × ℝ → Value m} (hF : SmoothNear (cylinder d) F)
    (hp : ∀ t ≥ 0, Periodic fun y => F (y, t)) (j : ℕ) (k : Fin d → ℤ) (y : Point d) {t : ℝ} (ht : 0 ≤ t) :
    iteratedFDeriv ℝ j F (y + lattice k, t) = iteratedFDeriv ℝ j F (y, t) := by
  have hF' : SmoothNear (cylinder d) fun z => F (z + (lattice k, 0)) := by
    obtain ⟨U, hU, hsub, hF⟩ := hF
    refine ⟨(fun z => z + (lattice k, 0)) ⁻¹' U, hU.preimage (by fun_prop), fun z hz => hsub ?_,
      hF.comp (by fun_prop) fun _ hz => hz⟩
    change (0 : ℝ) ≤ z.2 + 0
    rw [add_zero]
    exact hz
  have he : EqOn (fun z => F (z + (lattice k, 0))) F (cylinder d) := by
    intro z hz
    have h := hp z.2 hz z.1 k
    simpa [Prod.add_def] using h
  have h := JetBound.iteratedFDeriv_eqOn_of_eqOn hF' hF he (cylinder_subset_closure d) j
    (show (y, t) ∈ cylinder d from ht)
  rw [iteratedFDeriv_comp_add_right] at h
  simpa [Prod.add_def] using h

/-- The derivatives of order `j`, at depth `max s 0`. -/
private def jet (F : Point d × ℝ → Value m) (j : ℕ) (q : ℝ × Point d) :=
  iteratedFDeriv ℝ j F (q.2, max q.1 0)

private theorem continuous_jet {F : Point d × ℝ → Value m} (hF : SmoothNear (cylinder d) F) (j : ℕ) :
    Continuous (jet F j) := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  have h : ContDiffAt ℝ ∞ F (q.2, max q.1 0) :=
    hF.contDiffAt_infty (show (0 : ℝ) ≤ max q.1 0 from le_max_right _ _)
  have h1 : ContinuousAt (iteratedFDeriv ℝ j F) (q.2, max q.1 0) :=
    (h.iteratedFDeriv_right (m := 0) (i := j) (by rw [zero_add]; exact_mod_cast le_top)).continuousAt
  exact h1.comp (f := fun p : ℝ × Point d => (p.2, max p.1 0)) (by fun_prop)

private theorem torus_le_compact (d : ℕ) : ∃ K : Set (Point d), IsCompact K ∧ ∀ᵐ y ∂torus d, y ∈ K := by
  refine ⟨Metric.closedBall 0 d, isCompact_closedBall _ _, ?_⟩
  have hm : MeasurableSet (cell d) := by
    have : cell d = ⋂ i, (fun y : Point d => y i) ⁻¹' Ico (0 : ℝ) 1 := by
      ext y
      simp [cell]
    rw [this]
    exact MeasurableSet.iInter fun i => (PiLp.continuous_apply 2 _ i).measurable measurableSet_Ico
  filter_upwards [ae_restrict_mem hm] with y hy
  rw [mem_closedBall_zero_iff]
  have h : ‖y‖ ^ 2 ≤ (d : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine (Finset.sum_le_sum fun i _ => ?_).trans (by simp : ∑ _i : Fin d, (1 : ℝ) ≤ d)
    have h1 := hy i
    exact pow_le_one₀ h1.1 h1.2.le
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have : ‖y‖ ^ 2 ≤ 0 := by simpa using h
    have h0 : ‖y‖ = 0 := by nlinarith [norm_nonneg y]
    simp [h0]
  · have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith [norm_nonneg y]

private instance : IsFiniteMeasure (torus d) := by
  obtain ⟨K, hK, h⟩ := torus_le_compact d
  have h1 : torus d ≤ volume.restrict K := by
    have : (torus d).restrict K = torus d := Measure.restrict_eq_self_of_ae_mem h
    rw [← this]
    refine Measure.restrict_mono_measure ?_ K
    exact Measure.restrict_le_self
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  exact isFiniteMeasure_of_le _ h1

private theorem integrable_torus {E : Type*} [NormedAddCommGroup E] {f : Point d → E} (hf : Continuous f) :
    Integrable f (torus d) := by
  obtain ⟨K, hK, h⟩ := torus_le_compact d
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C (h.mono fun y hy => hC y hy)

/-- The squares of all derivatives up to order `K`, integrated over one phase cell at the depth `s`. -/
@[expose] public def slabSq (F : Point d × ℝ → Value m) (K : ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (K + 1), ∫ y, ‖iteratedFDeriv ℝ j F (y, max s 0)‖ ^ 2 ∂torus d

public theorem slabSq_nonneg (F : Point d × ℝ → Value m) (K : ℕ) (s : ℝ) : 0 ≤ slabSq F K s :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

public theorem continuous_slabSq {F : Point d × ℝ → Value m} (hF : SmoothNear (cylinder d) F) (K : ℕ) :
    Continuous (slabSq F K) := by
  refine continuous_finsetSum _ fun j _ => ?_
  obtain ⟨Q, hQ, h⟩ := torus_le_compact d
  have hc : Continuous fun q : ℝ × Point d => ‖jet F j q‖ ^ 2 := (continuous_jet hF j).norm.pow 2
  refine continuous_iff_continuousAt.2 fun s => ?_
  obtain ⟨C, hC⟩ := ((isCompact_closedBall s 1).prod hQ).exists_bound_of_continuousOn hc.continuousOn
  change ContinuousAt (fun s => ∫ y, ‖jet F j (s, y)‖ ^ 2 ∂torus d) s
  refine continuousAt_of_dominated (bound := fun _ => C) (Eventually.of_forall fun x => ?_) ?_
    (integrable_const _) (Eventually.of_forall fun y => ?_)
  · exact (hc.comp (by fun_prop : Continuous fun y : Point d => (x, y))).aestronglyMeasurable
  · filter_upwards [Metric.closedBall_mem_nhds s one_pos] with x hx
    filter_upwards [h] with y hy
    exact hC (x, y) ⟨hx, hy⟩
  · exact (hc.comp (by fun_prop : Continuous fun x : ℝ => (x, y))).continuousAt

/-- The norm of a multilinear map is controlled by its values on the coordinate directions of the cylinder. -/
private theorem norm_multilinear_le {n : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin n => Point d × ℝ)
    (Value m)) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ τ : Fin n → Fin d ⊕ Unit,
      ‖M fun k => Sum.elim (fun i => (basis i, (0 : ℝ))) (fun _ => (0, 1)) (τ k)‖ ≤ B) :
    ‖M‖ ≤ (d + 1) ^ n * B := by
  classical
  let e : Fin d ⊕ Unit → Point d × ℝ := Sum.elim (fun i => (basis i, (0 : ℝ))) (fun _ => (0, 1))
  let c (v : Point d × ℝ) : Fin d ⊕ Unit → ℝ := Sum.elim (fun i => v.1 i) (fun _ => v.2)
  have hexp (v : Point d × ℝ) : v = ∑ a, c v a • e a := by
    have h1 : ∑ i, v.1 i • basis i = v.1 := by
      have := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v.1
      simpa [basis] using this
    rw [Fintype.sum_sum_type]
    refine Prod.ext ?_ ?_
    · simp [c, e, Prod.fst_sum, h1]
    · simp [c, e, Prod.snd_sum]
  have hc (v : Point d × ℝ) (a : Fin d ⊕ Unit) : |c v a| ≤ ‖v‖ := by
    rcases a with i | u
    · exact (PiLp.norm_apply_le v.1 i).trans (norm_fst_le v)
    · exact norm_snd_le v
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  have hv : v = fun k => ∑ a, c (v k) a • e a := funext fun k => hexp (v k)
  conv_lhs => rw [hv]
  rw [M.map_sum]
  refine (norm_sum_le _ _).trans ?_
  have hterm (τ : Fin n → Fin d ⊕ Unit) :
      ‖M fun k => c (v k) (τ k) • e (τ k)‖ ≤ (∏ k, ‖v k‖) * B := by
    have hs : (M fun k => c (v k) (τ k) • e (τ k)) = (∏ k, c (v k) (τ k)) • M fun k => e (τ k) :=
      M.toMultilinearMap.map_smul_univ (fun k => c (v k) (τ k)) (fun k => e (τ k))
    rw [hs, norm_smul, Real.norm_eq_abs, Finset.abs_prod]
    exact mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k _ => hc _ _) (h τ)
      (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  refine (Finset.sum_le_sum fun τ _ => hterm τ).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_unit, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- Sobolev's inequality in the phase at one depth. -/
public theorem norm_le_sqrt_slabSq (d m n : ℕ) : ∃ C > 0, ∀ F : Point d × ℝ → Value m,
    SmoothNear (cylinder d) F → (∀ t ≥ 0, Periodic fun y => F (y, t)) → ∀ y t, 0 ≤ t →
      ‖iteratedFDeriv ℝ n F (y, t)‖ ≤ C * Real.sqrt (slabSq F (n + d + 2) t) := by
  obtain ⟨C, hC, hS⟩ := TorusSobolev.proof d m 0
  refine ⟨(d + 1) ^ n * C, by positivity, fun F hF hp y t ht => ?_⟩
  set B := Real.sqrt (slabSq F (n + d + 2) t) with hB
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  rw [mul_assoc]
  refine norm_multilinear_le _ _ (by positivity) fun τ => ?_
  set e : Fin n → Point d × ℝ :=
    fun k => Sum.elim (fun i => (basis i, (0 : ℝ))) (fun _ => (0, 1)) (τ k) with he
  have he1 (k : Fin n) : ‖e k‖ ≤ 1 := by
    rw [he]
    rcases h : τ k with i | u <;> simp [h, basis, Prod.norm_def]
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Point d × ℝ) (Value m) e
  obtain ⟨O, hO, hsub, hFs⟩ := id hF
  have hz (x : Point d) : (x, t) ∈ O := hsub (show (x, t) ∈ cylinder d from ht)
  set u : Point d → Value m := fun x => iteratedFDeriv ℝ n F (x, t) e with hu
  have hsm (x : Point d) : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ n F) (x, t) :=
    (hF.contDiffAt_infty (show (x, t) ∈ cylinder d from ht)).iteratedFDeriv_right (by exact le_rfl)
  have husm : ContDiff ℝ ∞ u := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    exact ev.contDiff.contDiffAt.comp x ((hsm x).comp x (contDiffAt_id.prodMk contDiffAt_const))
  have hup : Periodic u := fun x k => by
    simp only [hu, iteratedFDeriv_periodic hF hp n k x ht]
  have hder (j : ℕ) (x : Point d) : ‖iteratedFDeriv ℝ j u x‖ ≤ ‖iteratedFDeriv ℝ (n + j) F (x, t)‖ := by
    set g : Point d × ℝ → Value m := fun w => iteratedFDeriv ℝ n F w e with hg
    have hgs : ContDiffOn ℝ ∞ g O := by
      intro w hw
      exact (ev.contDiff.contDiffAt.comp w
        ((hFs.contDiffAt (hO.mem_nhds hw)).iteratedFDeriv_right (m := ∞) (by exact le_rfl))).contDiffWithinAt
    have hsl : iteratedFDeriv ℝ j u x = (iteratedFDeriv ℝ j g (x, t)).compContinuousLinearMap
        fun _ => ContinuousLinearMap.inl ℝ (Point d) ℝ :=
      iteratedFDeriv_slice hO hgs j (hz x)
    rw [hsl]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    refine le_trans (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      fun _ _ => ContinuousLinearMap.norm_inl_le_one ..)) ?_
    refine (norm_iteratedFDeriv_apply_le hO (hz x) j n F hFs e).trans ?_
    rw [add_comm j]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun k _ => he1 k)
  have hL (w : List (Fin d)) (hw : w.length ≤ 0 + d + 2) : LpBound 2 (torus d) (cellDerivs w u) B := by
    have hbound (x : Point d) : ‖cellDerivs w u x‖ ≤ ‖iteratedFDeriv ℝ (n + w.length) F (x, t)‖ := by
      rw [JetBound.cellDerivs_eq_iteratedFDeriv husm]
      refine ((iteratedFDeriv ℝ w.length u x).le_opNorm _).trans ?_
      refine le_trans (mul_le_of_le_one_right (norm_nonneg _) ?_) (hder _ x)
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => by simp [basis]
    have hcu : Continuous (cellDerivs w u) := by
      have : cellDerivs w u = fun x => iteratedFDeriv ℝ w.length u x fun k => basis (w.get k) :=
        funext fun x => JetBound.cellDerivs_eq_iteratedFDeriv husm w x
      rw [this]
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin w.length => Point d) (Value m)
        fun k => basis (w.get k)).continuous.comp (husm.continuous_iteratedFDeriv (by exact_mod_cast le_top))
    have h2 : exponent 2 = 2 := by norm_num [exponent]
    have hmem : MemLp (cellDerivs w u) 2 (torus d) :=
      (memLp_two_iff_integrable_sq_norm hcu.aestronglyMeasurable).2 (integrable_torus (hcu.norm.pow 2))
    refine ⟨by rw [h2]; exact hmem, ?_⟩
    have hsq : normLp 2 (torus d) (cellDerivs w u) ^ 2 = ∫ x, ‖cellDerivs w u x‖ ^ 2 ∂torus d := by
      unfold normLp
      rw [h2]
      have := lpNorm_nnreal_eq_integral_norm_rpow (p := 2) (by norm_num) hmem.aestronglyMeasurable
      rw [show ((2 : NNReal) : ℝ≥0∞) = 2 from rfl] at this
      rw [this]
      have h0 : 0 ≤ ∫ x, ‖cellDerivs w u x‖ ^ 2 ∂torus d := integral_nonneg fun _ => sq_nonneg _
      simp only [NNReal.coe_ofNat, Real.rpow_two]
      rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
      norm_num
    have hcont : Continuous fun x : Point d => ‖iteratedFDeriv ℝ (n + w.length) F (x, t)‖ ^ 2 := by
      refine Continuous.pow ?_ 2
      have := ((continuous_jet hF (n + w.length)).comp
        (by fun_prop : Continuous fun x : Point d => (t, x))).norm
      simp only [Function.comp_def, jet, max_eq_left ht] at this
      exact this
    have hle : normLp 2 (torus d) (cellDerivs w u) ^ 2 ≤ slabSq F (n + d + 2) t := by
      rw [hsq]
      refine (integral_mono (integrable_torus (hcu.norm.pow 2)) (integrable_torus hcont) fun x =>
        pow_le_pow_left₀ (norm_nonneg _) (hbound x) 2).trans ?_
      unfold slabSq
      rw [max_eq_left ht]
      exact Finset.single_le_sum (f := fun j => ∫ y, ‖iteratedFDeriv ℝ j F (y, t)‖ ^ 2 ∂torus d)
        (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_range.2 (by omega))
    exact Real.le_sqrt_of_sq_le hle
  have h := hS u B ⟨husm, hup⟩ hL [] (by simp) y
  exact h

/-- The fundamental theorem of calculus on an interval of length one. -/
private theorem norm_sq_le_interval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g g' : ℝ → E) (t : ℝ) (hg : ∀ s ∈ Icc t (t + 1), HasDerivAt g (g' s) s)
    (hg' : ContinuousOn g' (Icc t (t + 1))) :
    ‖g t‖ ^ 2 ≤ 2 * (∫ s in t..t + 1, ‖g s‖ ^ 2) + 2 * ∫ s in t..t + 1, ‖g' s‖ ^ 2 := by
  have ht : t ≤ t + 1 := by linarith
  have hgc : ContinuousOn g (Icc t (t + 1)) := fun s hs => (hg s hs).continuousAt.continuousWithinAt
  have hi1 : IntervalIntegrable (fun s => ‖g s‖ ^ 2) volume t (t + 1) :=
    (hgc.norm.pow 2).intervalIntegrable_of_Icc ht
  have hi2 : IntervalIntegrable (fun s => ‖g' s‖) volume t (t + 1) := hg'.norm.intervalIntegrable_of_Icc ht
  have hi3 : IntervalIntegrable (fun s => ‖g' s‖ ^ 2) volume t (t + 1) :=
    (hg'.norm.pow 2).intervalIntegrable_of_Icc ht
  set I := ∫ s in t..t + 1, ‖g' s‖ with hI
  set J := ∫ s in t..t + 1, ‖g' s‖ ^ 2 with hJ
  have hI0 : 0 ≤ I := integral_nonneg ht fun _ _ => norm_nonneg _
  have hIJ : I ^ 2 ≤ J := by
    have h0 : 0 ≤ ∫ s in t..t + 1, (‖g' s‖ - I) ^ 2 := integral_nonneg ht fun _ _ => sq_nonneg _
    have h1 : (∫ s in t..t + 1, (‖g' s‖ - I) ^ 2) = J - 2 * I * I + I ^ 2 := by
      have : (fun s => (‖g' s‖ - I) ^ 2) = fun s => ‖g' s‖ ^ 2 - 2 * I * ‖g' s‖ + I ^ 2 := by
        funext s
        ring
      rw [this, intervalIntegral.integral_add (hi3.sub (hi2.const_mul _)) intervalIntegrable_const,
        intervalIntegral.integral_sub hi3 (hi2.const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const]
      simp [← hI, ← hJ]
    nlinarith
  have hpt (s : ℝ) (hs : s ∈ Icc t (t + 1)) : ‖g t‖ ^ 2 ≤ 2 * ‖g s‖ ^ 2 + 2 * J := by
    have hsub : uIcc t s ⊆ Icc t (t + 1) := by
      rw [uIcc_of_le hs.1]
      exact Icc_subset_Icc_right hs.2
    have h1 : (∫ x in t..s, g' x) = g s - g t :=
      integral_eq_sub_of_hasDerivAt (fun x hx => hg x (hsub hx)) (hg'.mono hsub).intervalIntegrable
    have h2 : ‖g s - g t‖ ≤ I := by
      rw [← h1]
      refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans ?_
      exact integral_mono_interval le_rfl hs.1 hs.2 (Eventually.of_forall fun _ => norm_nonneg _) hi2
    have h3 : ‖g t‖ ≤ ‖g s‖ + I := by
      have := norm_sub_norm_le (g t) (g s)
      rw [norm_sub_rev] at this
      linarith
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    nlinarith [sq_nonneg (‖g s‖ - I)]
  have h := integral_mono_on ht (intervalIntegrable_const (c := ‖g t‖ ^ 2))
    ((hi1.const_mul 2).add (intervalIntegrable_const (c := 2 * J))) hpt
  rw [intervalIntegral.integral_add (hi1.const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    intervalIntegral.integral_const] at h
  simpa using h

/-- The square integral at one depth is controlled by one more derivative on a slab of depths. -/
public theorem slabSq_le_integral {F : Point d × ℝ → Value m} (hF : SmoothNear (cylinder d) F) (K : ℕ)
    {t : ℝ} (ht : 0 ≤ t) : slabSq F K t ≤ 4 * ∫ s in t..t + 1, slabSq F (K + 1) s := by
  have ht1 : t ≤ t + 1 := by linarith
  set N : ℕ → ℝ → ℝ := fun j s => ∫ y, ‖iteratedFDeriv ℝ j F (y, max s 0)‖ ^ 2 ∂torus d with hN
  have hNc (j : ℕ) : Continuous (N j) := by
    have h1 : N j = fun s => slabSq F j s - ∑ i ∈ Finset.range j, N i s := by
      funext s
      simp only [slabSq, Finset.sum_range_succ, hN]
      ring
    have h2 : ∀ n, Continuous (N n) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        have h3 : N n = fun s => slabSq F n s - ∑ i ∈ Finset.range n, N i s := by
          funext s
          simp only [slabSq, Finset.sum_range_succ, hN]
          ring
        rw [h3]
        exact (continuous_slabSq hF n).sub
          (continuous_finsetSum _ fun i hi => ih i (Finset.mem_range.1 hi))
    exact h2 j
  have hstep (j : ℕ) : N j t ≤ 2 * (∫ s in t..t + 1, N j s) + 2 * ∫ s in t..t + 1, N (j + 1) s := by
    obtain ⟨Q, hQ, hae⟩ := torus_le_compact d
    set f : ℕ → ℝ × Point d → ℝ := fun i q => ‖jet F i q‖ ^ 2 with hf
    have hfc (i : ℕ) : Continuous (f i) := (continuous_jet hF i).norm.pow 2
    have hpr (i : ℕ) : Integrable (Function.uncurry fun (s : ℝ) (y : Point d) => f i (s, y))
        ((volume.restrict (uIoc t (t + 1))).prod (torus d)) := by
      obtain ⟨C, hC⟩ := ((isCompact_Icc (a := t) (b := t + 1)).prod hQ).exists_bound_of_continuousOn
        (hfc i).continuousOn
      have : IsFiniteMeasure (volume.restrict (uIoc t (t + 1))) := by
        rw [uIoc_of_le ht1]
        infer_instance
      refine Integrable.of_bound (hfc i).aestronglyMeasurable C ?_
      have h1 : ∀ᵐ q ∂(volume.restrict (uIoc t (t + 1))).prod (torus d), q.1 ∈ Icc t (t + 1) := by
        refine Measure.quasiMeasurePreserving_fst.ae (p := fun s => s ∈ Icc t (t + 1)) ?_
        rw [uIoc_of_le ht1]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact ⟨hs.1.le, hs.2⟩
      have h2 : ∀ᵐ q ∂(volume.restrict (uIoc t (t + 1))).prod (torus d), q.2 ∈ Q :=
        Measure.quasiMeasurePreserving_snd.ae (p := fun y => y ∈ Q) hae
      filter_upwards [h1, h2] with q hq1 hq2
      exact hC q ⟨hq1, hq2⟩
    have hsw (i : ℕ) : (∫ y, ∫ s in t..t + 1, f i (s, y) ∂volume ∂torus d) = ∫ s in t..t + 1, N i s := by
      rw [← intervalIntegral_integral_swap (hpr i)]
      rfl
    have hint (i : ℕ) : Integrable (fun y => ∫ s in t..t + 1, f i (s, y)) (torus d) := by
      have h := (hpr i).integral_prod_right
      rw [uIoc_of_le ht1] at h
      simpa only [intervalIntegral.integral_of_le ht1, Function.uncurry] using h
    have hy (y : Point d) : f j (t, y) ≤
        2 * (∫ s in t..t + 1, f j (s, y)) + 2 * ∫ s in t..t + 1, f (j + 1) (s, y) := by
      set g : ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin j => Point d × ℝ) (Value m) :=
        fun s => iteratedFDeriv ℝ j F (y, s) with hg
      set g' := fun s : ℝ => fderiv ℝ (iteratedFDeriv ℝ j F) (y, s) (0, 1) with hg'
      have hsm (s : ℝ) (hs : 0 ≤ s) : ContDiffAt ℝ ∞ F (y, s) :=
        hF.contDiffAt_infty (show (y, s) ∈ cylinder d from hs)
      have hd (s : ℝ) (hs : s ∈ Icc t (t + 1)) : HasDerivAt g (g' s) s := by
        have h1 : DifferentiableAt ℝ (iteratedFDeriv ℝ j F) (y, s) :=
          ((hsm s (ht.trans hs.1)).iteratedFDeriv_right (m := 1) (i := j)
            (by exact_mod_cast le_top)).differentiableAt one_ne_zero
        exact h1.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s y).prodMk (hasDerivAt_id s))
      have hbound (s : ℝ) : ‖g' s‖ ≤ ‖iteratedFDeriv ℝ (j + 1) F (y, s)‖ := by
        rw [← norm_fderiv_iteratedFDeriv]
        refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
        simp [Prod.norm_def]
      have hcont : ContinuousOn g' (Icc t (t + 1)) := by
        intro s hs
        have h1 : ContDiffAt ℝ 1 (iteratedFDeriv ℝ j F) (y, s) :=
          (hsm s (ht.trans hs.1)).iteratedFDeriv_right (by exact_mod_cast le_top)
        have h2 : ContinuousAt (fderiv ℝ (iteratedFDeriv ℝ j F)) (y, s) :=
          (h1.fderiv_right (m := 0) (by simp)).continuousAt
        have h3 : ContinuousAt (fun s : ℝ => fderiv ℝ (iteratedFDeriv ℝ j F) (y, s)) s :=
          h2.comp (f := fun s : ℝ => (y, s)) (by fun_prop)
        exact (h3.clm_apply continuousAt_const).continuousWithinAt
      have h := norm_sq_le_interval g g' t hd hcont
      have e1 : (∫ s in t..t + 1, f j (s, y)) = ∫ s in t..t + 1, ‖g s‖ ^ 2 := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le ht1] at hs
        simp only [hf, jet, hg, max_eq_left (ht.trans hs.1)]
      have e2 : (∫ s in t..t + 1, ‖g' s‖ ^ 2) ≤ ∫ s in t..t + 1, f (j + 1) (s, y) := by
        refine integral_mono_on ht1 ((hcont.norm.pow 2).intervalIntegrable_of_Icc ht1)
          (((hfc (j + 1)).comp (by fun_prop : Continuous fun s : ℝ => (s, y))).intervalIntegrable _ _)
          fun s hs => ?_
        simp only [hf, jet, max_eq_left (ht.trans hs.1)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hbound s) 2
      have e0 : f j (t, y) = ‖g t‖ ^ 2 := by simp only [hf, jet, hg, max_eq_left ht]
      rw [e0, e1]
      linarith
    have h0 : N j t = ∫ y, f j (t, y) ∂torus d := rfl
    rw [h0]
    have hL : Integrable (fun y => f j (t, y)) (torus d) :=
      integrable_torus ((hfc j).comp (by fun_prop : Continuous fun y : Point d => (t, y)))
    refine (integral_mono hL (((hint j).const_mul 2).add ((hint (j + 1)).const_mul 2)) hy).trans_eq ?_
    change (∫ y, ((2 * ∫ s in t..t + 1, f j (s, y)) + (2 * ∫ s in t..t + 1, f (j + 1) (s, y))) ∂torus d) = _
    rw [integral_add ((hint j).const_mul 2) ((hint (j + 1)).const_mul 2), MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, hsw, hsw]
  have hsum : (∫ s in t..t + 1, slabSq F (K + 1) s) =
      ∑ j ∈ Finset.range (K + 2), ∫ s in t..t + 1, N j s := by
    have : slabSq F (K + 1) = fun s => ∑ j ∈ Finset.range (K + 2), N j s := rfl
    rw [this]
    exact intervalIntegral.integral_finsetSum fun j _ => (hNc j).intervalIntegrable _ _
  have hn (j : ℕ) : 0 ≤ ∫ s in t..t + 1, N j s :=
    integral_nonneg ht1 fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have h1 : (∑ j ∈ Finset.range (K + 1), ∫ s in t..t + 1, N j s) ≤
      ∑ j ∈ Finset.range (K + 2), ∫ s in t..t + 1, N j s :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun j _ _ => hn j
  have h2 : (∑ j ∈ Finset.range (K + 1), ∫ s in t..t + 1, N (j + 1) s) ≤
      ∑ j ∈ Finset.range (K + 2), ∫ s in t..t + 1, N j s := by
    rw [Finset.sum_range_succ' _ (K + 1)]
    exact le_add_of_nonneg_right (hn 0)
  have h3 : slabSq F K t = ∑ j ∈ Finset.range (K + 1), N j t := rfl
  rw [h3, hsum]
  refine (Finset.sum_le_sum fun j _ => hstep j).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith

/-- The weighted integral of `slabSq` over all depths is bounded by the square of the sum of the moment norms. -/
public theorem integral_weight_slabSq {F : Point d × ℝ → Value m} (K a : ℕ)
    (hm : ∀ j ≤ K, MemLp (fun z => z.2 ^ a • iteratedFDeriv ℝ j F z) 2 (cylinderMeasure d)) :
    IntegrableOn (fun s => s ^ (2 * a) * slabSq F K s) (Ioi 0) ∧
      (∫ s in Ioi (0 : ℝ), s ^ (2 * a) * slabSq F K s) ≤
        (∑ j ∈ Finset.range (K + 1),
          normLp 2 (cylinderMeasure d) fun z => z.2 ^ a • iteratedFDeriv ℝ j F z) ^ 2 := by
  set G := fun j (z : Point d × ℝ) => z.2 ^ a • iteratedFDeriv ℝ j F z with hG
  have hj (j : ℕ) (h : j ∈ Finset.range (K + 1)) : j ≤ K := by
    simpa [Nat.lt_succ_iff] using h
  have hi (j : ℕ) (h : j ≤ K) : Integrable (fun z => ‖G j z‖ ^ 2) (cylinderMeasure d) :=
    (memLp_two_iff_integrable_sq_norm (hm j h).aestronglyMeasurable).1 (hm j h)
  set N := fun j (s : ℝ) => ∫ y, ‖G j (y, s)‖ ^ 2 ∂torus d with hN
  have hNi (j : ℕ) (h : j ≤ K) : IntegrableOn (N j) (Ioi 0) := (hi j h).integral_prod_right
  have hval (j : ℕ) (h : j ≤ K) : (∫ s in Ioi (0 : ℝ), N j s) =
      normLp 2 (cylinderMeasure d) (G j) ^ 2 := by
    have h1 : (∫ z, ‖G j z‖ ^ 2 ∂cylinderMeasure d) = ∫ s in Ioi (0 : ℝ), N j s :=
      integral_prod_symm _ (hi j h)
    have h2 : exponent 2 = 2 := by norm_num [exponent]
    have h0 : 0 ≤ ∫ z, ‖G j z‖ ^ 2 ∂cylinderMeasure d := integral_nonneg fun _ => sq_nonneg _
    rw [← h1]
    unfold normLp
    rw [h2]
    have := lpNorm_nnreal_eq_integral_norm_rpow (p := 2) (by norm_num) (hm j h).aestronglyMeasurable
    rw [show ((2 : NNReal) : ℝ≥0∞) = 2 from rfl] at this
    change _ = lpNorm (G j) 2 (cylinderMeasure d) ^ 2
    change lpNorm (G j) 2 (cylinderMeasure d) = _ at this
    rw [this]
    simp only [NNReal.coe_ofNat, Real.rpow_two]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
    norm_num
  have heq : EqOn (fun s => ∑ j ∈ Finset.range (K + 1), N j s) (fun s => s ^ (2 * a) * slabSq F K s)
      (Ioi 0) := by
    intro s (hs : 0 < s)
    simp only [slabSq, Finset.mul_sum, hN]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hG, max_eq_left hs.le]
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (pow_nonneg hs.le _), ← pow_mul, mul_comm a]
  have hsi : IntegrableOn (fun s => ∑ j ∈ Finset.range (K + 1), N j s) (Ioi 0) :=
    integrable_finsetSum _ fun j h => hNi j (hj j h)
  refine ⟨hsi.congr_fun heq measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi heq,
    integral_finsetSum _ fun j h => hNi j (hj j h),
    Finset.sum_congr rfl fun j h => hval j (hj j h)]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg

end BoundaryLayers.Decay
