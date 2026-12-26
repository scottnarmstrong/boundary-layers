/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.Sobolev
import BoundaryLayers.Proofs.Found.SmoothWeakRepresentatives.ReflectionMoments
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Smooth reflection after the local Sobolev step (PROOF §1.3 and SZ17 L1359–1365). -/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

namespace BoundaryLayers

variable {q m : ℕ}

private def lastCLM (q : ℕ) : Point (q + 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin (q + 1) => ℝ) (Fin.last q)

private def stretch (q : ℕ) (a : ℝ) : Point (q + 1) →L[ℝ] Point (q + 1) :=
  ContinuousLinearMap.id ℝ _ + (lastCLM q).smulRight ((a - 1) • basis (Fin.last q))

@[simp] private theorem lastCLM_apply (x : Point (q + 1)) :
    lastCLM q x = x (Fin.last q) := rfl

private theorem stretch_apply (a : ℝ) (x : Point (q + 1)) (i : Fin (q + 1)) :
    stretch q a x i = (if i = Fin.last q then a else 1) * x i := by
  by_cases h : i = Fin.last q
  · subst i
    simp [stretch, basis]
    ring
  · simp [stretch, basis, h]

private theorem stretch_basis (a : ℝ) (i : Fin (q + 1)) :
    stretch q a (basis i) = (if i = Fin.last q then a else 1) • basis i := by
  ext j
  by_cases h : j = i <;> by_cases hi : i = Fin.last q
  · subst j
    simp [stretch_apply, basis, hi]
  · subst j
    simp [stretch_apply, basis, hi]
  · simp [stretch_apply, basis, hi, show j ≠ Fin.last q from hi ▸ h]
  · simp [stretch_apply, basis, h, hi]

private theorem stretch_norm (a : ℝ) : ‖stretch q a‖ ≤ 2 + |a| := by
  have hp : ‖lastCLM q‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      simpa only [lastCLM_apply, one_mul] using PiLp.norm_apply_le x (Fin.last q)
  have hb : ‖(basis (Fin.last q) : Point (q + 1))‖ = 1 := by simp [basis]
  calc
    _ ≤ ‖ContinuousLinearMap.id ℝ (Point (q + 1))‖ +
        ‖(lastCLM q).smulRight ((a - 1) • basis (Fin.last q))‖ := norm_add_le _ _
    _ ≤ 1 + 1 * (|a| + 1) := by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, hb, mul_one]
      exact add_le_add ContinuousLinearMap.norm_id_le (mul_le_mul hp
        (by simpa [Real.norm_eq_abs] using norm_sub_le a 1)
        (norm_nonneg _) zero_le_one)
    _ = _ := by ring

private theorem halfSpace_glue {v w : Field (q + 1) m} {j : ℕ}
    (hv : ContDiff ℝ (j : ℕ∞ω) v) (hw : ContDiff ℝ (j : ℕ∞ω) w)
    (he : ∀ k ≤ j, ∀ x, lastCLM q x = 0 →
      iteratedFDeriv ℝ k v x = iteratedFDeriv ℝ k w x) :
    ContDiff ℝ (j : ℕ∞ω) (fun x => if 0 ≤ lastCLM q x then v x else w x) := by
  classical
  let S : Set (Point (q + 1)) := {x | 0 ≤ lastCLM q x}
  let T : Set (Point (q + 1)) := {x | lastCLM q x ≤ 0}
  let f := S.piecewise v w
  let J : Point (q + 1) → FormalMultilinearSeries ℝ (Point (q + 1)) (Value m) :=
    S.piecewise (ftaylorSeries ℝ v) (ftaylorSeries ℝ w)
  have hs : IsClosed S := isClosed_le continuous_const (lastCLM q).continuous
  have ht : IsClosed T := isClosed_le (lastCLM q).continuous continuous_const
  have hcover : S ∪ T = univ := eq_univ_of_forall fun x =>
    (le_total 0 (lastCLM q x)).elim Or.inl Or.inr
  have ha : HasFTaylorSeriesUpToOn (j : ℕ∞ω) f J S := by
    apply ((hv.ftaylorSeries.hasFTaylorSeriesUpToOn S).congr
      (fun x hx => piecewise_eq_of_mem S _ _ hx)).congr_series
    intro k hk x hx
    exact (congrArg (fun P : FormalMultilinearSeries ℝ (Point (q + 1)) (Value m) => P k)
      (piecewise_eq_of_mem S _ _ hx)).symm
  have hb : HasFTaylorSeriesUpToOn (j : ℕ∞ω) f J T := by
    have hj : ∀ k ≤ j, EqOn (fun x => iteratedFDeriv ℝ k w x) (J · k) T := by
      intro k hk x hx
      change iteratedFDeriv ℝ k w x = J x k
      by_cases hy : x ∈ S
      · rw [show J x = ftaylorSeries ℝ v x from piecewise_eq_of_mem S _ _ hy]
        exact (he k hk x (le_antisymm hx hy)).symm
      · rw [show J x = ftaylorSeries ℝ w x from piecewise_eq_of_notMem S _ _ hy]
        rfl
    have hf : EqOn f w T := by
      intro x hx
      by_cases hy : x ∈ S
      · rw [show f x = v x from piecewise_eq_of_mem S _ _ hy]
        simpa using congrArg (fun F => F (fun i => Fin.elim0 i))
          (he 0 (Nat.zero_le _) x (le_antisymm hx hy))
      · exact piecewise_eq_of_notMem S _ _ hy
    exact ((hw.ftaylorSeries.hasFTaylorSeriesUpToOn T).congr hf).congr_series
      (fun k hk => hj k (by exact_mod_cast hk))
  have hJ : HasFTaylorSeriesUpToOn (j : ℕ∞ω) f J (S ∪ T) := by
    constructor
    · rintro x (hx | hx)
      · exact ha.zero_eq x hx
      · exact hb.zero_eq x hx
    · intro k hk x hx
      rcases hx with hx | hx
      · by_cases hy : x ∈ T
        · exact (ha.fderivWithin k hk x hx).union (hb.fderivWithin k hk x hy)
        · apply (ha.fderivWithin k hk x hx).mono_of_mem_nhdsWithin
          filter_upwards [mem_nhdsWithin_of_mem_nhds (ht.isOpen_compl.mem_nhds hy),
            self_mem_nhdsWithin (s := S ∪ T)] with y hy' hyST
          exact hyST.elim id (fun h => False.elim (hy' h))
      · by_cases hy : x ∈ S
        · exact (ha.fderivWithin k hk x hy).union (hb.fderivWithin k hk x hx)
        · apply (hb.fderivWithin k hk x hx).mono_of_mem_nhdsWithin
          filter_upwards [mem_nhdsWithin_of_mem_nhds (hs.isOpen_compl.mem_nhds hy),
            self_mem_nhdsWithin (s := S ∪ T)] with y hy' hyST
          exact hyST.elim (fun h => False.elim (hy' h)) id
    · exact fun k hk => (ha.cont k hk).union_of_isClosed (hb.cont k hk) hs ht
  rw [hcover] at hJ
  exact contDiffOn_univ.mp (hJ.contDiffOn)

private def reflectedBlock (a c : (n : ℕ) → Fin (n + 1) → ℝ)
    (v : Field (q + 1) m) (n : ℕ) : Field (q + 1) m :=
  fun x => ∑ i, c n i • v (stretch q (a n i) x)

private theorem iterated_reflectedBlock (a c : (n : ℕ) → Fin (n + 1) → ℝ)
    {v : Field (q + 1) m} {j : ℕ} (hv : ContDiff ℝ (j : ℕ∞ω) v)
    {k : ℕ} (hk : k ≤ j) (n : ℕ) (x : Point (q + 1)) :
    iteratedFDeriv ℝ k (reflectedBlock a c v n) x =
      ∑ i, c n i • (iteratedFDeriv ℝ k v (stretch q (a n i) x)).compContinuousLinearMap
        (fun _ => stretch q (a n i)) := by
  have hk' : (k : ℕ∞ω) ≤ j := by exact_mod_cast hk
  have hc (i : Fin (n + 1)) : ContDiff ℝ (k : ℕ∞ω) (v ∘ stretch q (a n i)) :=
    (hv.of_le hk').comp (stretch q (a n i)).contDiff
  change iteratedFDeriv ℝ k (fun z => ∑ i, c n i • (v ∘ stretch q (a n i)) z) x = _
  rw [iteratedFDeriv_fun_sum_apply
    (fun i _ => ((hc i).const_smul _).contDiffAt)]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDeriv_const_smul_apply' (hc i).contDiffAt,
    (stretch q (a n i)).iteratedFDeriv_comp_right hv x hk']

private theorem reflect_smooth_order {a c : (n : ℕ) → Fin (n + 1) → ℝ}
    (hm : ∀ k, ∑ n ∈ Finset.range (k + 1), ∑ i, c n i * a n i ^ k = 1)
    (hz : ∀ n k, k < n → ∑ i, c n i * a n i ^ k = 0)
    (hs : ∀ k, Summable (fun n => ∑ i, |c n i| * (2 + |a n i|) ^ k))
    {v : Field (q + 1) m} {j : ℕ} (hv : ContDiff ℝ (j : ℕ∞ω) v)
    (hvc : HasCompactSupport v) :
    ContDiff ℝ (j : ℕ∞ω) (fun x => if 0 ≤ lastCLM q x then v x
      else ∑' n, reflectedBlock a c v n x) := by
  classical
  have hb (k : ℕ) (hk : (k : ℕ∞) ≤ j) : ∃ B ≥ 0, ∀ x, ‖iteratedFDeriv ℝ k v x‖ ≤ B := by
    obtain ⟨B, hB⟩ := (hvc.iteratedFDeriv k).exists_bound_of_continuous
      (hv.continuous_iteratedFDeriv (by exact_mod_cast hk))
    exact ⟨max B 0, le_max_right _ _, fun x => (hB x).trans (le_max_left _ _)⟩
  let B (k : ℕ) : ℝ := if hk : (k : ℕ∞) ≤ j then (hb k hk).choose else 0
  have hB (k : ℕ) (hk : (k : ℕ∞) ≤ j) : 0 ≤ B k ∧
      ∀ x, ‖iteratedFDeriv ℝ k v x‖ ≤ B k := by
    simpa only [B, dite_eq_left hk] using (hb k hk).choose_spec
  let M (k n : ℕ) := B k * (∑ i, |c n i| * (2 + |a n i|) ^ k)
  have hM (k : ℕ) (_ : (k : ℕ∞) ≤ j) : Summable (M k) := (hs k).mul_left _
  have hcont (n : ℕ) : ContDiff ℝ (j : ℕ∞ω) (reflectedBlock a c v n) :=
    ContDiff.sum fun i _ => (hv.comp (stretch q (a n i)).contDiff).const_smul _
  have hbound (k n : ℕ) (x : Point (q + 1)) (hk : (k : ℕ∞) ≤ j) :
      ‖iteratedFDeriv ℝ k (reflectedBlock a c v n) x‖ ≤ M k n := by
    change _ ≤ B k * ∑ i, |c n i| * (2 + |a n i|) ^ k
    rw [iterated_reflectedBlock a c hv (show k ≤ j by exact_mod_cast hk), Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, mul_left_comm]
    refine mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      _ _ |>.trans ?_) (abs_nonneg _)
    rw [Finset.prod_const, Finset.card_fin]
    exact mul_le_mul ((hB k hk).2 _) (pow_le_pow_left₀ (norm_nonneg _) (stretch_norm _) _)
      (by positivity) (hB k hk).1
  apply halfSpace_glue hv (contDiff_tsum hcont hM hbound)
  intro k hk x hx
  rw [iteratedFDeriv_tsum_apply hcont hM hbound (by exact_mod_cast hk)]
  have hblock (n : ℕ) (i : Fin k → Fin (q + 1)) :
      iteratedFDeriv ℝ k (reflectedBlock a c v n) x (basis ∘ i) =
        (∑ l, c n l * a n l ^ ((Finset.univ.filter fun b => i b = Fin.last q).card)) •
          iteratedFDeriv ℝ k v x (basis ∘ i) := by
    rw [iterated_reflectedBlock a c hv hk, sum_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hfix : stretch q (a n l) x = x := by
      ext t
      by_cases ht : t = Fin.last q
      · subst t
        have hx' : x (Fin.last q) = 0 := hx
        simp [stretch_apply, hx']
      · simp [stretch_apply, ht]
    simp only [smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      hfix, Function.comp_apply, stretch_basis, ContinuousMultilinearMap.map_smul_univ, smul_smul]
    rw [← Finset.prod_filter, Finset.prod_const]
    rfl
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ => (EuclideanSpace.basisFun (Fin (q + 1)) ℝ).toBasis)
  intro i
  change iteratedFDeriv ℝ k v x (fun t => (EuclideanSpace.basisFun _ ℝ).toBasis (i t)) =
    (∑' n, iteratedFDeriv ℝ k (reflectedBlock a c v n) x)
      (fun t => (EuclideanSpace.basisFun _ ℝ).toBasis (i t))
  have hi : (fun t => (EuclideanSpace.basisFun _ ℝ).toBasis (i t)) = basis ∘ i := by
    funext t
    simp [basis, EuclideanSpace.basisFun_apply]
  rw [hi]
  let l := (Finset.univ.filter fun b => i b = Fin.last q).card
  have hsum : Summable (fun n => iteratedFDeriv ℝ k (reflectedBlock a c v n) x) :=
    .of_norm_bounded (hM k (by exact_mod_cast hk))
      (fun n => hbound k n x (by exact_mod_cast hk))
  rw [show (∑' n, iteratedFDeriv ℝ k (reflectedBlock a c v n) x) (basis ∘ i) = _ from
    (ContinuousMultilinearMap.apply ℝ _ _ (basis ∘ i)).map_tsum hsum]
  simp only [ContinuousMultilinearMap.apply_apply, hblock]
  change _ = ∑' n, (∑ b, c n b * a n b ^ l) • iteratedFDeriv ℝ k v x (basis ∘ i)
  rw [tsum_eq_sum (s := Finset.range (l + 1)) (fun n hn => ?_), ← Finset.sum_smul, hm l, one_smul]
  rw [hz n l (by simpa [Finset.mem_range] using hn), zero_smul]

/-- The compactly localized finite-order representatives give one smooth field. -/
public theorem FlatSmoothExtend.proof : FlatSmoothExtend.Stmt := by
  classical
  intro q m flat u
  dsimp only
  intro h
  change (∀ j : ℕ, ∃ v : Field (q + 1) m,
    ContDiff ℝ (j : ℕ∞ω) v ∧ v =ᵐ[volume.restrict
      (flatRegion q flat ∩ Metric.ball 0 1)] u) at h
  choose v hv hae using h
  have hD : IsOpen (flatRegion q flat) := by
    cases flat
    · exact isOpen_lt continuous_const (lastCLM q).continuous
    · exact isOpen_univ
  have hpoint (j : ℕ) : EqOn (v 0) (v j) (flatRegion q flat ∩ Metric.ball 0 1) :=
    Measure.eqOn_open_of_ae_eq (μ := volume) ((hae 0).trans (hae j).symm)
      (hD.inter Metric.isOpen_ball) (hv 0).continuous.continuousOn (hv j).continuous.continuousOn
  have haes : v 0 =ᵐ[volume.restrict (flatRegion q flat ∩ Metric.ball 0 (1 / 2))] u :=
    ae_restrict_of_ae_restrict_of_subset (inter_subset_inter_right _
      (Metric.ball_subset_ball (by norm_num))) (hae 0)
  cases flat
  · let η : ContDiffBump (0 : Point (q + 1)) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
    let V (j : ℕ) : Field (q + 1) m := fun x => η x • v j x
    have hV (j : ℕ) : ContDiff ℝ (j : ℕ∞ω) (V j) := η.contDiff.smul (hv j)
    have hVc (j : ℕ) : HasCompactSupport (V j) := η.hasCompactSupport.smul_right
    have he (j : ℕ) : EqOn (V 0) (V j) {x | 0 < lastCLM q x} := by
      intro x hx
      by_cases hball : x ∈ Metric.ball (0 : Point (q + 1)) 1
      · exact congrArg (fun y : Value m => η x • y) (hpoint j ⟨hx, hball⟩)
      · have hn : η x = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          rw [η.tsupport_eq]
          exact fun hc => hball (Metric.closedBall_subset_ball (by norm_num) hc)
        simp [V, hn]
    obtain ⟨a, c, ha, hm, hz, hs⟩ := exists_smoothReflectionMoments
    let F (j : ℕ) : Field (q + 1) m := fun x =>
      if 0 ≤ lastCLM q x then V j x else ∑' n, reflectedBlock a c (V j) n x
    have hF (j : ℕ) : F 0 = F j := by
      funext x
      by_cases hx : 0 ≤ lastCLM q x
      · simp only [F, ite_eq_left hx]
        apply (he j).closure (hV 0).continuous (hV j).continuous
        have : (𝓝[Ioi (0 : ℝ)] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
        let f : ℝ → Point (q + 1) := fun t => x + t • basis (Fin.last q)
        have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
        have hf₀ : f 0 = x := by simp [f]
        rw [← hf₀]
        refine mem_closure_of_tendsto (hf.continuousAt.continuousWithinAt :
          Tendsto f (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (f 0))) ?_
        filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
        have ht' : 0 < t := ht
        simp [f, basis]
        rw [lastCLM_apply] at hx
        linarith
      · have hn : lastCLM q x < 0 := lt_of_not_ge hx
        simp only [F, ite_eq_right hx]
        congr 1
        funext n
        apply Finset.sum_congr rfl
        intro i _
        have hi : 0 < lastCLM q (stretch q (a n i) x) := by
          rw [lastCLM_apply, stretch_apply, ite_eq_left rfl, ← lastCLM_apply]
          exact mul_pos_of_neg_of_neg ((ha n i).trans_lt (by norm_num)) hn
        rw [he j hi]
    have hf : ContDiff ℝ ∞ (F 0) := by
      rw [contDiff_infty]
      intro j
      rw [hF j]
      exact reflect_smooth_order hm hz hs (hV j) (hVc j)
    refine ⟨F 0, ⟨univ, isOpen_univ, subset_univ _, hf.contDiffOn⟩, ?_⟩
    refine (Filter.EventuallyEq.trans ?_ haes)
    filter_upwards [ae_restrict_mem (hD.inter Metric.isOpen_ball).measurableSet] with x hx
    have hx' : 0 ≤ lastCLM q x := le_of_lt hx.1
    simp only [F, ite_eq_left hx', V, η.one_of_mem_closedBall (Metric.ball_subset_closedBall hx.2), one_smul]
  · refine ⟨v 0, ⟨Metric.ball 0 1, Metric.isOpen_ball,
      inter_subset_right.trans (Metric.ball_subset_ball (by norm_num)), ?_⟩, haes⟩
    rw [contDiffOn_infty]
    intro j
    exact (hv j).contDiffOn.congr fun x hx => hpoint j ⟨mem_univ _, hx⟩

end BoundaryLayers
