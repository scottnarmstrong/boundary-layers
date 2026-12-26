/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Dio.Cover
public import BoundaryLayers.Statements.Dio.Partition
public import BoundaryLayers.Statements.Dio.Normals
public import BoundaryLayers.Statements.Found.Surface
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! The ball partition of PROOF §6.4, following AKMP L686–752 and SZ16 L2851–2872. -/

open Set Function MeasureTheory
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d : ℕ}

private theorem norm_jet_affine (f : Point d → ℝ) (hf : ContDiff ℝ ∞ f)
    (j : ℕ) (r : ℝ) (hr : 0 ≤ r) (x z : Point d) :
    ‖iteratedFDeriv ℝ j (fun v => f (r • v + x)) z‖ =
      r ^ j * ‖iteratedFDeriv ℝ j f (r • z + x)‖ := by
  have hf' : ContDiff ℝ j (fun v => f (v + x)) :=
    (hf.comp (contDiff_id.add contDiff_const)).of_le (by simp)
  rw [show (fun v => f (r • v + x)) = (fun v => (fun w => f (w + x)) (r • v)) from rfl,
    iteratedFDeriv_comp_const_smul r hf']
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hr _), iteratedFDeriv_comp_add_right]

private def unitBump : ContDiffBump (0 : Point d) :=
  ⟨1 / 25, 9 / 200, by norm_num, by norm_num⟩

private def coverBump (r : ℝ) (x y : Point d) : ℝ :=
  unitBump (r⁻¹ • (y - x))

private theorem coverBump_smooth (r : ℝ) (x : Point d) :
    ContDiff ℝ ∞ (coverBump r x) :=
  unitBump.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul _)

private theorem coverBump_one {r : ℝ} (hr : 0 < r) {x y : Point d}
    (hy : y ∈ Metric.ball x (r / 25)) : coverBump r x y = 1 := by
  apply unitBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
    ← dist_eq_norm, inv_mul_le_iff₀ hr]
  change dist y x ≤ r * (1 / 25)
  rw [← div_eq_mul_one_div]
  exact (Metric.mem_ball.mp hy).le

private theorem coverBump_support {r : ℝ} (hr : 0 < r) (x : Point d) :
    tsupport (coverBump r x) ⊆ Metric.closedBall x (r * (9 / 200)) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro y hy
  change r⁻¹ • (y - x) ∈ support (unitBump : ContDiffBump (0 : Point d)) at hy
  rw [unitBump.support_eq, Metric.mem_ball, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← dist_eq_norm, inv_mul_lt_iff₀ hr] at hy
  exact Metric.mem_closedBall.mpr hy.le

private theorem coverBump_jet (r : ℝ) (hr : 0 < r) (x y : Point d) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (coverBump r x) y‖ =
      (r⁻¹) ^ k * ‖iteratedFDeriv ℝ k unitBump (r⁻¹ • (y - x))‖ := by
  unfold coverBump
  rw [iteratedFDeriv_comp_sub (f := fun w : Point d => unitBump (r⁻¹ • w)),
    iteratedFDeriv_comp_const_smul r⁻¹ unitBump.contDiff,
    norm_smul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hr.le) _)]

private def rise (t : ℝ) : ℝ := Real.smoothTransition (4 * t - 1)

private def reciprocal (B t : ℝ) : ℝ :=
  rise t * Real.smoothTransition (B + 1 - t) / (t * rise t + (1 - rise t))

private theorem reciprocal_den_pos (t : ℝ) : 0 < t * rise t + (1 - rise t) := by
  by_cases ht : t ≤ 1 / 4
  · have hz : rise t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [hz]
  · have ht' : 0 < t := by linarith
    have h₀ : 0 ≤ rise t := Real.smoothTransition.nonneg _
    have h₁ : rise t ≤ 1 := Real.smoothTransition.le_one _
    rcases h₀.eq_or_lt with hz | hp
    · simp [← hz]
    · exact add_pos_of_pos_of_nonneg (mul_pos ht' hp) (sub_nonneg.mpr h₁)

private theorem reciprocal_smooth (B : ℝ) : ContDiff ℝ ∞ (reciprocal B) := by
  have hr : ContDiff ℝ ∞ rise := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hf : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (B + 1 - t)) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  exact (hr.mul hf).div ((contDiff_id.mul hr).add (contDiff_const.sub hr))
    (fun t => (reciprocal_den_pos t).ne')

private theorem reciprocal_compact (B : ℝ) : HasCompactSupport (reciprocal B) := by
  refine (isCompact_Icc (a := (1 / 4 : ℝ)) (b := B + 1)).of_isClosed_subset
    isClosed_closure (closure_minimal ?_ isClosed_Icc)
  intro t ht
  refine ⟨le_of_not_ge (fun h => ht ?_), le_of_not_ge (fun h => ht ?_)⟩
  · have hz : rise t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [reciprocal, hz]
  · have hz : Real.smoothTransition (B + 1 - t) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [reciprocal, hz]

private theorem reciprocal_nonneg (B t : ℝ) : 0 ≤ reciprocal B t :=
  div_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
    (reciprocal_den_pos t).le

private theorem mul_reciprocal_le (B t : ℝ) (ht : 0 ≤ t) : t * reciprocal B t ≤ 1 := by
  rw [reciprocal, ← mul_div_assoc, div_le_one (reciprocal_den_pos t), ← mul_assoc]
  have hp : 0 ≤ t * rise t := mul_nonneg ht (Real.smoothTransition.nonneg _)
  have hs : Real.smoothTransition (B + 1 - t) ≤ 1 := Real.smoothTransition.le_one _
  have hr : rise t ≤ 1 := Real.smoothTransition.le_one _
  linarith [mul_le_of_le_one_right hp hs]

private theorem mul_reciprocal_eq {B t : ℝ} (ht : 1 / 2 < t) (hB : t ≤ B) :
    t * reciprocal B t = 1 := by
  have hr : rise t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hs : Real.smoothTransition (B + 1 - t) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have ht' : t ≠ 0 := by linarith
  simp [reciprocal, hr, hs, ht']

private theorem coverBump_support_small {r : ℝ} (hr : 0 < r) (x : Point d) :
    tsupport (coverBump r x) ⊆ Metric.ball x (r / 20) :=
  (coverBump_support hr x).trans (Metric.closedBall_subset_ball (by linarith))

private theorem coverBump_support_footprint {r : ℝ} (hr : 0 < r) (x : Point d) :
    tsupport (coverBump r x) ⊆ Metric.ball x (r / 5) :=
  (coverBump_support_small hr x).trans (Metric.ball_subset_ball (by linarith))

private theorem jet_zero_of_notMem_tsupport (f : Point d → ℝ) (k : ℕ) (y : Point d)
    (hy : y ∉ tsupport f) : iteratedFDeriv ℝ k f y = 0 :=
  notMem_support.mp (fun hm => hy (support_iteratedFDeriv_subset _ hm))

open Classical in
private theorem cover_sum_jet {S : Finset (Point d)} {a : Point d → ℝ}
    (ha : ∀ x ∈ S, 0 < a x) {B : ℕ}
    (hcomp : ∀ x ∈ S, ∀ w ∈ S,
      (Metric.ball x (a x / 5) ∩ Metric.ball w (a w / 5)).Nonempty → a x ≤ 2 * a w)
    (hcard : ∀ y, (S.filter fun w => y ∈ Metric.ball w (a w / 5)).card ≤ B)
    {x : Point d} (hx : x ∈ S) {y : Point d} (hy : y ∈ Metric.ball x (a x / 5))
    {M : ℝ} (hM : 0 ≤ M) (k : ℕ)
    (hunit : ∀ z : Point d, ‖iteratedFDeriv ℝ k unitBump z‖ ≤ M) :
    ‖iteratedFDeriv ℝ k (fun v => ∑ w ∈ S, coverBump (a w) w (a x • v + y)) 0‖ ≤
      (B : ℝ) * (2 ^ k * M) := by
  classical
  let T := S.filter fun w => y ∈ Metric.ball w (a w / 5)
  let D := fun w : Point d =>
    iteratedFDeriv ℝ k (fun v => coverBump (a w) w (a x • v + y)) 0
  have hs (w : Point d) : ContDiff ℝ ∞ (fun v => coverBump (a w) w (a x • v + y)) :=
    (coverBump_smooth (a w) w).comp ((contDiff_id.const_smul _).add contDiff_const)
  rw [iteratedFDeriv_fun_sum_apply (fun w _ => ((hs w).of_le (by simp)).contDiffAt)]
  change ‖∑ w ∈ S, D w‖ ≤ _
  have hD (w : Point d) (hw : w ∈ S) :
      ‖D w‖ = a x ^ k * ‖iteratedFDeriv ℝ k (coverBump (a w) w) y‖ := by
    simp [D, norm_jet_affine _ (coverBump_smooth _ _) k _ (ha x hx).le]
  have hsum : (∑ w ∈ T, D w) = ∑ w ∈ S, D w := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun w hw hnot => norm_eq_zero.mp ?_
    have hyw : y ∉ Metric.ball w (a w / 5) :=
      fun h => hnot (Finset.mem_filter.mpr ⟨hw, h⟩)
    rw [hD w hw, jet_zero_of_notMem_tsupport _ _ _ (fun h =>
      hyw (coverBump_support_footprint (ha w hw) w h)), norm_zero, mul_zero]
  rw [← hsum]
  calc
    ‖∑ w ∈ T, D w‖ ≤ ∑ w ∈ T, ‖D w‖ := norm_sum_le _ _
    _ ≤ ∑ _w ∈ T, 2 ^ k * M := by
      apply Finset.sum_le_sum
      intro w hw
      have ⟨hwS, hyw⟩ := Finset.mem_filter.mp hw
      have hwpos := ha w hwS
      have hratio : a x * (a w)⁻¹ ≤ 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hwpos]
        exact hcomp x hx w hwS ⟨y, hy, hyw⟩
      rw [hD w hwS, coverBump_jet _ hwpos, ← mul_assoc, ← mul_pow]
      exact mul_le_mul (pow_le_pow_left₀
        (mul_nonneg (ha x hx).le (inv_nonneg.mpr hwpos.le)) hratio _)
        (hunit _) (norm_nonneg _) (by positivity)
    _ = (T.card : ℝ) * (2 ^ k * M) := by simp
    _ ≤ (B : ℝ) * (2 ^ k * M) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcard y)) (by positivity)

open Classical in
private theorem cover_sum_range {S : Finset (Point d)} {a : Point d → ℝ}
    (ha : ∀ x ∈ S, 0 < a x) {B : ℕ}
    (hcard : ∀ y, (S.filter fun w => y ∈ Metric.ball w (a w / 5)).card ≤ B)
    (y : Point d) : (∑ w ∈ S, coverBump (a w) w y) ∈ Icc (0 : ℝ) B := by
  classical
  refine ⟨Finset.sum_nonneg fun _ _ => unitBump.nonneg, ?_⟩
  let T := S.filter fun w => y ∈ Metric.ball w (a w / 5)
  have hsum : (∑ w ∈ T, coverBump (a w) w y) = ∑ w ∈ S, coverBump (a w) w y := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun w hw hnot => notMem_support.mp ?_
    intro hs
    exact hnot (Finset.mem_filter.mpr
      ⟨hw, coverBump_support_footprint (ha w hw) w (subset_closure hs)⟩)
  rw [← hsum]
  calc
    ∑ w ∈ T, coverBump (a w) w y ≤ ∑ _w ∈ T, (1 : ℝ) :=
      Finset.sum_le_sum fun _ _ => unitBump.le_one
    _ = (T.card : ℝ) := by simp
    _ ≤ B := Nat.cast_le.mpr (hcard y)

/-- Normalize fixed rescaled bumps using the overlap and scale comparison. -/
public theorem DioPartition.of_inputs (hoverlap : DioBallOverlap.Stmt (d := d)) :
    DioPartition.Stmt (d := d) := by
  classical
  obtain ⟨B, _, hB⟩ := hoverlap
  have hbump : HasCompactSupport (unitBump : Point d → ℝ) := unitBump.hasCompactSupport
  choose M hM hMb using hbump.exists_bound_iteratedFDeriv unitBump.contDiff
  choose N hN hNr using (reciprocal_compact (B : ℝ)).exists_bound_iteratedFDeriv
    (reciprocal_smooth B)
  let D (j : ℕ) := max 1 ((B : ℝ) * (2 ^ j * M j))
  let C (j : ℕ) : ℝ := 1 + ∑ i ∈ Finset.range (j + 1),
    (j.choose i : ℝ) * M j * ((Nat.factorial (j - i) : ℝ) * N j * D j ^ (j - i))
  have hD (j : ℕ) : 1 ≤ D j := le_max_left _ _
  have hD₀ (j : ℕ) : 0 ≤ D j := zero_le_one.trans (hD j)
  have hC (j : ℕ) : 0 < C j :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hM j))
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hN j)) (pow_nonneg (hD₀ j) _)))
  refine ⟨C, hC, ?_⟩
  intro S a halip ha hdisj
  obtain ⟨hcomp, hcard⟩ := hB S a halip ha hdisj
  let ζ (x : Point d) := coverBump (a x) x
  let Z (y : Point d) := ∑ x ∈ S, ζ x y
  let ψ (x y : Point d) := ζ x y * reciprocal B (Z y)
  have hζ (x : Point d) : ContDiff ℝ ∞ (ζ x) := coverBump_smooth _ _
  have hZ : ContDiff ℝ ∞ Z := ContDiff.sum fun x _ => hζ x
  have hψ (x : Point d) : ContDiff ℝ ∞ (ψ x) :=
    (hζ x).mul ((reciprocal_smooth B).comp hZ)
  have hZrange (y : Point d) : Z y ∈ Icc (0 : ℝ) B := cover_sum_range ha hcard y
  have hleZ {x : Point d} (hx : x ∈ S) (y : Point d) : ζ x y ≤ Z y :=
    Finset.single_le_sum (f := fun w => ζ w y) (fun _ _ => unitBump.nonneg) hx
  refine ⟨ψ, ⟨{y | 1 / 2 < Z y}, isOpen_lt continuous_const hZ.continuous, ?_, ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp hy
    have hone : ζ x y = 1 := coverBump_one (ha x hx) hxy
    exact (by norm_num : (1 / 2 : ℝ) < 1).trans_le (hone ▸ hleZ hx y)
  · intro y hy
    simp only [ψ, ← Finset.sum_mul]
    exact mul_reciprocal_eq hy (hZrange y).2
  intro x hx
  have ht : tsupport (ψ x) ⊆ tsupport (ζ x) :=
    tsupport_mul_subset_left (f := ζ x) (g := fun y => reciprocal B (Z y))
  have hc : tsupport (ψ x) ⊆ Metric.closedBall x (a x * (9 / 200)) :=
    ht.trans (coverBump_support (ha x hx) x)
  refine ⟨hψ x, ht.trans (coverBump_support_small (ha x hx) x),
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hc, fun y => ?_, ?_⟩
  · exact ⟨mul_nonneg unitBump.nonneg (reciprocal_nonneg _ _),
      (mul_le_mul_of_nonneg_right (hleZ hx y) (reciprocal_nonneg _ _)).trans
        (mul_reciprocal_le B _ (hZrange y).1)⟩
  intro j y
  by_cases hy : y ∈ tsupport (ζ x)
  · have hy' := coverBump_support_footprint (ha x hx) x hy
    let ζ' (v : Point d) := ζ x (a x • v + y)
    let Z' (v : Point d) := Z (a x • v + y)
    have haff : ContDiff ℝ ∞ (fun v : Point d => a x • v + y) :=
      (contDiff_id.const_smul _).add contDiff_const
    have hζ' : ContDiff ℝ ∞ ζ' := (hζ x).comp haff
    have hZ' : ContDiff ℝ ∞ Z' := hZ.comp haff
    have hζjet (k : ℕ) (hk : k ≤ j) : ‖iteratedFDeriv ℝ k ζ' 0‖ ≤ M j := by
      rw [show ζ' = (fun v => ζ x (a x • v + y)) from rfl,
        norm_jet_affine _ (hζ x) k _ (ha x hx).le, smul_zero, zero_add]
      change a x ^ k * ‖iteratedFDeriv ℝ k (coverBump (a x) x) y‖ ≤ M j
      rw [coverBump_jet _ (ha x hx), ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ (ha x hx).ne', one_pow, one_mul]
      exact hMb j k hk _
    have hZjet (k : ℕ) (hk₁ : 1 ≤ k) (hk : k ≤ j) :
        ‖iteratedFDeriv ℝ k Z' 0‖ ≤ D j ^ k := by
      refine (cover_sum_jet ha hcomp hcard hx hy' (hM j) k (hMb j k hk)).trans ?_
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (hM j))
          (Nat.cast_nonneg B)).trans
        ((le_max_right _ _).trans (le_self_pow₀ (hD j) (by omega)))
    have hrjet (k : ℕ) (hk : k ≤ j) :
        ‖iteratedFDeriv ℝ k (reciprocal B ∘ Z') 0‖ ≤ (Nat.factorial k : ℝ) * N j * D j ^ k :=
      norm_iteratedFDeriv_comp_le (reciprocal_smooth B) hZ' (by simp) 0
        (fun i hi => hNr j i (hi.trans hk) _) (fun i hi hi' => hZjet i hi (hi'.trans hk))
    rw [← show ‖iteratedFDeriv ℝ j (fun v => ψ x (a x • v + y)) 0‖ =
        a x ^ j * ‖iteratedFDeriv ℝ j (ψ x) y‖ by
      simpa using norm_jet_affine (ψ x) (hψ x) j (a x) (ha x hx).le y 0]
    calc
      _ ≤ ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i ζ' 0‖ *
            ‖iteratedFDeriv ℝ (j - i) (reciprocal B ∘ Z') 0‖ :=
        norm_iteratedFDeriv_mul_le hζ' ((reciprocal_smooth B).comp hZ') 0 (by simp)
      _ ≤ ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * M j * ((Nat.factorial (j - i) : ℝ) * N j * D j ^ (j - i)) := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          (hζjet i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (Nat.cast_nonneg _))
          (hrjet (j - i) (Nat.sub_le _ _)) (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (hM j))
      _ ≤ C j := le_add_of_nonneg_left zero_le_one
  · rw [jet_zero_of_notMem_tsupport _ _ _ (fun h => hy (ht h)), norm_zero, mul_zero]
    exact (hC j).le

/-! The count in PROOF §6.4 uses the tail from SZ16 L2722–2737. -/

private theorem cover_size_tail (Ω : Domain d) (good : Set (Point d))
    (S : Finset (Point d)) (a : Point d → ℝ) {h L T K C : ℝ}
    (hh : 0 < h) (hL : 0 < L) (hT : 0 ≤ T) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hTC : T ≤ L * C) (hKC : K * 2 ^ (d - 1) ≤ L * C)
    (halip : LipschitzWith 1 a) (ha : ∀ x ∈ S, 0 < a x)
    (hdisj : (S : Set (Point d)).PairwiseDisjoint (fun x => Metric.ball x (a x / 100)))
    (htest : ∀ y ∈ boundary Ω ∩ good, 0 < boundaryKappa Ω y → a y ≤ h / boundaryKappa Ω y)
    (hgood : ∀ᵐ y ∂surface Ω, y ∈ good)
    (hkappa : ∀ᵐ y ∂surface Ω, 0 < boundaryKappa Ω y)
    (hdensity : ∀ x ∈ S, ENNReal.ofReal (L * a x ^ (d - 1)) ≤
      surface Ω (Metric.ball x (a x / 100)))
    (htotal : surface Ω univ ≤ ENNReal.ofReal T)
    (htail : ∀ t : ℝ, 0 < t →
      surface Ω {y | boundaryKappa Ω y < t} ≤ ENNReal.ofReal (K * t ^ (d - 1))) :
    DioSizeTail S a h C := by
  classical
  intro s hs
  let F := S.filter fun x => s ≤ a x
  let balls := fun x => Metric.ball x (a x / 100)
  let U := ⋃ x ∈ F, balls x
  let m := ∑ x ∈ F, a x ^ (d - 1)
  have hmU : ENNReal.ofReal (L * m) ≤ surface Ω U := by
    have hd : (F : Set (Point d)).PairwiseDisjoint balls :=
      fun x hx y hy hxy => hdisj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
    rw [show surface Ω U = ∑ x ∈ F, surface Ω (balls x) from
      measure_biUnion_finset hd fun _ _ => Metric.isOpen_ball.measurableSet]
    rw [show L * m = ∑ x ∈ F, L * a x ^ (d - 1) by simp [m, Finset.mul_sum]]
    rw [ENNReal.ofReal_sum_of_nonneg (fun x hx =>
      mul_nonneg hL.le (pow_nonneg (ha x (Finset.mem_filter.mp hx).1).le _))]
    exact Finset.sum_le_sum fun x hx => hdensity x (Finset.mem_filter.mp hx).1
  have hbound : ∀ᵐ y ∂surface Ω, y ∈ boundary Ω :=
    ae_restrict_mem (isClosed_frontier.measurableSet)
  have hbad : U ≤ᵐ[surface Ω] {y | boundaryKappa Ω y < 2 * h / s} := by
    filter_upwards [hbound, hgood, hkappa] with y hyb hyg hyκ hy
    obtain ⟨x, hxF, hxy⟩ := mem_iUnion₂.mp hy
    have hsx := (Finset.mem_filter.mp hxF).2
    have hdist : dist y x < a x / 100 := Metric.mem_ball.mp hxy
    have hlip := halip.le_add_mul x y
    have htriangle : a x ≤ a y + dist y x := by
      simpa only [NNReal.coe_one, one_mul, dist_comm x y] using hlip
    have hyprice : a y ≤ h / boundaryKappa Ω y := htest y ⟨hyb, hyg⟩ hyκ
    have hhalf : s / 2 < a y := by linarith
    have hprod := (lt_div_iff₀ hyκ).mp (hhalf.trans_le hyprice)
    exact (lt_div_iff₀ hs).mpr (by linarith)
  have hsmall : L * m ≤ K * (2 * h / s) ^ (d - 1) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      (hmU.trans ((measure_mono_ae hbad).trans (htail _ (by positivity))))
  have hall : L * m ≤ T :=
    (ENNReal.ofReal_le_ofReal_iff hT).mp
      (hmU.trans ((measure_mono (subset_univ U)).trans htotal))
  change m ≤ C * min 1 ((h / s) ^ (d - 1))
  rw [mul_min_of_nonneg _ _ hC, mul_one]
  refine le_min ((le_of_mul_le_mul_left (hall.trans hTC) hL)) ?_
  apply le_of_mul_le_mul_left _ hL
  calc
    L * m ≤ K * (2 * h / s) ^ (d - 1) := hsmall
    _ = (K * 2 ^ (d - 1)) * (h / s) ^ (d - 1) := by rw [mul_div_assoc, mul_pow, mul_assoc]
    _ ≤ (L * C) * (h / s) ^ (d - 1) :=
      mul_le_mul_of_nonneg_right hKC (by positivity)
    _ = L * (C * (h / s) ^ (d - 1)) := mul_assoc _ _ _

/-- Construct the cover and its surface size tail. Good-point sampling gives the square-root
bound in all dimensions, including dimension two where SZ16 L2902–2910 does not apply. -/
public theorem DioBoundaryCover.of_inputs
    (hscale : DioScaleFacts.Stmt (d := d)) (hselect : DioBallSelect.Stmt (d := d))
    (hsample : DioGoodSample.Stmt (d := d)) (hlower : DioSurfaceBallLower.Stmt (d := d))
    (htail : DioBoundaryTail.Stmt (d := d)) (hsurface : DomainSurfaceBall.Stmt) :
    DioBoundaryCover.Stmt (d := d) := by
  classical
  intro hd Ω
  have hbd : Bornology.IsBounded (boundary Ω) :=
    Ω.bounded.closure.subset frontier_subset_closure
  have hcompact : IsCompact (boundary Ω) :=
    hbd.isCompact_closure.of_isClosed_subset isClosed_frontier subset_closure
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hne : Ω.interior ≠ univ := fun he =>
    NormedSpace.unbounded_univ ℝ (Point d) (he ▸ Ω.bounded)
  obtain ⟨x₀, hx₀⟩ : (boundary Ω).Nonempty :=
    nonempty_frontier_iff.mpr ⟨Ω.nonempty, hne⟩
  obtain ⟨c, hc, hsampleΩ⟩ := hsample hd Ω
  obtain ⟨c₀, hc₀, hlowerΩ⟩ := hlower hd Ω
  obtain ⟨_, hκ, K, hK, htailΩ⟩ := htail hd Ω
  obtain ⟨A, hA, hsurfaceΩ⟩ := hsurface Ω hd
  have hclass : InDomainClass Ω Ω.interior Ω.normal :=
    Or.inl ⟨1, le_rfl, 0, by simp [dilatedDomain], by simp [EqOn]⟩
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball (0 : Point d)).mp hbd
  let r := max R 1
  have hr : 0 < r := zero_lt_one.trans_le (le_max_right _ _)
  let T := A * r ^ (d - 1)
  have hT : 0 ≤ T := mul_nonneg hA.le (pow_nonneg hr.le _)
  have htotal : surface Ω univ ≤ ENNReal.ofReal T := by
    have hsub : boundary Ω ⊆ Metric.ball 0 r := hR.trans (Metric.ball_subset_ball (le_max_left _ _))
    have he : surface Ω (Metric.ball 0 r) = surface Ω univ := by
      rw [surface, Measure.restrict_apply Metric.isOpen_ball.measurableSet,
        Measure.restrict_apply_univ, inter_eq_right.mpr hsub]
    rw [← he]
    exact hsurfaceΩ Ω.interior Ω.normal hclass 0 r hr
  let M := 1 + c⁻¹
  have hM : 0 < M := add_pos zero_lt_one (inv_pos.mpr hc)
  let ratio := min (1 / 100 : ℝ) M⁻¹
  have hRatio : 0 < ratio := lt_min (by norm_num) (inv_pos.mpr hM)
  let L := c₀ * ratio ^ (d - 1)
  have hL : 0 < L := mul_pos hc₀ (pow_pos hRatio _)
  let C := max M (max (T / L) (K * 2 ^ (d - 1) / L))
  have hMC : M ≤ C := le_max_left _ _
  have hC : 0 < C := hM.trans_le hMC
  have hTC : T ≤ L * C := by
    rw [mul_comm L C]
    exact (div_le_iff₀ hL).mp ((le_max_left _ _).trans (le_max_right _ _))
  have hKC : K * 2 ^ (d - 1) ≤ L * C := by
    rw [mul_comm L C]
    exact (div_le_iff₀ hL).mp ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, hC, ?_⟩
  intro good hgood h hh hh₁
  obtain ⟨z₀, hz₀, _, hcz₀⟩ := hsampleΩ good hgood x₀ hx₀ 1 zero_lt_one le_rfl
  have hκ₀ : 0 < boundaryKappa Ω z₀ := (mul_pos hc zero_lt_one).trans_le hcz₀
  let a := dioScale Ω good h
  obtain ⟨halip, ha, htest, hwitness⟩ := hscale Ω good h hh ⟨z₀, hz₀, hκ₀⟩
  have hsqrt : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hsqrt₁ : Real.sqrt h ≤ 1 := Real.sqrt_le_one.mpr hh₁
  have haupper (x : Point d) (hx : x ∈ boundary Ω) : a x ≤ M * Real.sqrt h := by
    obtain ⟨z, hz, hdistance, hcz⟩ := hsampleΩ good hgood x hx (Real.sqrt h) hsqrt hsqrt₁
    have hcsqrt : 0 < c * Real.sqrt h := mul_pos hc hsqrt
    have hprice : a z ≤ h / (c * Real.sqrt h) :=
      (htest z hz (hcsqrt.trans_le hcz)).trans (div_le_div_of_nonneg_left hh.le hcsqrt hcz)
    have hlip : a x ≤ a z + dist x z := by
      simpa only [NNReal.coe_one, one_mul] using halip.le_add_mul x z
    have heq : h / (c * Real.sqrt h) = c⁻¹ * Real.sqrt h := by
      rw [mul_comm c, ← div_div, Real.div_sqrt, div_eq_mul_inv, mul_comm]
    rw [heq] at hprice
    dsimp [M]
    linarith
  have hbound (x : Point d) (hx : x ∈ boundary Ω) : a x ≤ M :=
    (haupper x hx).trans (mul_le_of_le_one_right hM.le hsqrt₁)
  obtain ⟨S, hS, hdisj, hcover⟩ :=
    hselect (boundary Ω) a h M hcompact hh (fun x hx => ⟨ha x, hbound x hx⟩)
  have hapos (x : Point d) (_ : x ∈ S) : 0 < a x := hh.trans_le (ha x)
  have hdensity (x : Point d) (hx : x ∈ S) :
      ENNReal.ofReal (L * a x ^ (d - 1)) ≤ surface Ω (Metric.ball x (a x / 100)) := by
    have hax := hapos x hx
    have hradius : ratio * a x ≤ min (a x / 100) 1 := by
      refine le_min ?_ ?_
      · calc
          ratio * a x ≤ (1 / 100) * a x := mul_le_mul_of_nonneg_right (min_le_left _ _) hax.le
          _ = a x / 100 := by ring
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hax.le).trans
          ((inv_mul_le_iff₀ hM).mpr (by simpa using hbound x (hS hx)))
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hlowerΩ x (hS hx) _ (by positivity))
    dsimp [L]
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hRatio.le hax.le) hradius _) hc₀.le
  have htailS := cover_size_tail Ω good S a hh hL hT hK.le hC.le hTC hKC
    halip hapos hdisj htest hgood (hκ.mono fun _ hx => hx.1) hdensity htotal htailΩ
  choose p hp hdist hprod using hwitness
  exact ⟨{
    centers := S
    scale := a
    tangentPoint := p
    lipschitz := halip
    lower := ha
    upper := fun x hx => (haupper x hx).trans
      (mul_le_mul_of_nonneg_right hMC hsqrt.le)
    center_mem := fun _ hx => hS hx
    disjoint := hdisj
    cover := hcover
    witness := fun x _ => ⟨hp x, hdist x, hprod x⟩
    tail := htailS
  }⟩

end BoundaryLayers
