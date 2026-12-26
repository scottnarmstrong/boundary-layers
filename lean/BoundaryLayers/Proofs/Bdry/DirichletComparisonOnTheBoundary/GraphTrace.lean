/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Bdry.Comparison
import BoundaryLayers.Proofs.Bdry.DirichletComparisonOnTheBoundary.TraceJets
import BoundaryLayers.Proofs.Dio.TangentGraphQuadrature.GraphReplacement
import BoundaryLayers.Proofs.Found.UnitBallWitnessAndSupportingCaps.Main
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.MeanValue

/-! Geometry for the Dirichlet datum on the supporting graph.
AKMP L1134–1139 and L1214–1240. -/

open Set Metric
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers.DirichletComparison

variable {d m : ℕ}

public theorem referenceClass (Ω : Domain d) : InDomainClass Ω Ω.interior Ω.normal :=
  .inl ⟨1, le_rfl, 0, by simp [dilatedDomain], by simp [EqOn]⟩

public theorem domainOpen (Ω : Domain d) : IsOpen Ω.interior := by
  obtain ⟨ρ, hρ, he, _⟩ := Ω.definingFunction
  rw [he]
  exact isOpen_lt hρ.continuous continuous_const

public theorem halfSpaceSets {n : Point d} (hn : ‖n‖ = 1) (a : ℝ) :
    IsOpen (halfSpace n a) ∧
    closure (halfSpace n a) = {x | inner ℝ x n ≤ a} ∧
    frontier (halfSpace n a) = {x | inner ℝ x n = a} := by
  let L := innerSL ℝ n
  have hs : Function.Surjective L := fun t => ⟨t • n, by simp [L, hn]⟩
  have ho := L.isOpenMap hs
  have he : halfSpace n a = L ⁻¹' Iio a := by
    ext x
    exact iff_of_eq (congrArg (· < a) (real_inner_comm n x))
  rw [he, ← ho.preimage_closure_eq_closure_preimage L.continuous, closure_Iio,
    ← ho.preimage_frontier_eq_frontier_preimage L.continuous, frontier_Iio]
  refine ⟨isOpen_Iio.preimage L.continuous, ?_, ?_⟩
  · ext x
    exact iff_of_eq (congrArg (· ≤ a) (real_inner_comm x n))
  · ext x
    exact iff_of_eq (congrArg (· = a) (real_inner_comm x n))

public theorem graphInner {n : Point d} {E : Point (d - 1) →ₗᵢ[ℝ] Point d}
    (hE : LinearMap.range E.toLinearMap = {u | inner ℝ u n = 0}) (z : Point (d - 1)) :
    inner ℝ (E z) n = 0 := by
  have hz : E z ∈ LinearMap.range E.toLinearMap := ⟨z, rfl⟩
  change E z ∈ (LinearMap.range E.toLinearMap : Set (Point d)) at hz
  rw [hE] at hz
  exact hz

public theorem graphCoordinates {p n : Point d} {E : Point (d - 1) →ₗᵢ[ℝ] Point d}
    {h : Point (d - 1) → ℝ} (hn : ‖n‖ = 1)
    (hE : LinearMap.range E.toLinearMap = {u | inner ℝ u n = 0}) :
    let L := E.toContinuousLinearMap.adjoint
    ‖L‖ ≤ 1 ∧ ∀ z,
      L (dioGraphPoint p n E h z - p) = z ∧
      p + project n (dioGraphPoint p n E h z - p) = p + E z := by
  let L := E.toContinuousLinearMap.adjoint
  have hL : L.comp E.toContinuousLinearMap = ContinuousLinearMap.id ℝ _ :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self E.toContinuousLinearMap).mp E.norm_map
  have hLn : L n = 0 := by
    apply ext_inner_right ℝ
    intro z
    rw [inner_zero_left]
    exact (ContinuousLinearMap.adjoint_inner_left E.toContinuousLinearMap z n).trans
      ((real_inner_comm _ _).trans (graphInner hE z))
  refine ⟨by simpa [L] using E.norm_toContinuousLinearMap_le, fun z => ?_⟩
  have hz : L (E z) = z := DFunLike.congr_fun hL z
  have he : dioGraphPoint p n E h z - p = E z - h z • n := by unfold dioGraphPoint; abel
  rw [he]
  constructor
  · change L (E z - h z • n) = z
    rw [map_sub, map_smul, hLn, hz, smul_zero, sub_zero]
  · have hn' : inner ℝ n n = 1 := by simp [hn]
    have hi : inner ℝ n (E z) = 0 := (real_inner_comm _ _).trans (graphInner hE z)
    rw [project, inner_sub_right, inner_smul_right, hi, hn', mul_one, zero_sub, neg_smul]
    abel

public theorem graphHeight {Ω : Domain d} {p : Point d} {ρ K : ℝ}
    {E : Point (d - 1) →ₗᵢ[ℝ] Point d} {h : Point (d - 1) → ℝ}
    (hp : p ∈ boundary Ω) (hρ : 0 < ρ) (hK : 0 ≤ K)
    (hG : BoundaryGraph Ω.interior p (Ω.normal p) ρ E h)
    (h₂ : ∀ z ∈ ball 0 ρ, ‖iteratedFDeriv ℝ 2 h z‖ ≤ K) :
    ∀ z ∈ ball 0 ρ, |h z| ≤ K * ‖z‖ ^ 2 ∧ ‖fderiv ℝ h z‖ ≤ K * ‖z‖ := by
  intro z hz
  have hb := (DioGraphGeometry.proof Ω p ρ K E h hp hρ hK hG h₂).2.2 z hz 1 one_pos
  have hd : dioGraphPoint p (Ω.normal p) E h z - (p + E z) = -(h z • Ω.normal p) := by
    unfold dioGraphPoint
    abel
  have hh : |h z| ≤ K * ‖z‖ ^ 2 / 2 := by
    simpa [one_smul, hd, norm_smul, hG.1, Real.norm_eq_abs] using hb.1
  refine ⟨hh.trans (by nlinarith [mul_nonneg hK (sq_nonneg ‖z‖)]), ?_⟩
  have hd := hG.2.2.1.fderiv_right (by simp : ((∞ : ℕ∞ω) + 1) ≤ ∞)
  have hnorm (w) (hw : w ∈ ball (0 : Point (d - 1)) ρ) :
      ‖fderiv ℝ (fderiv ℝ h) w‖ ≤ K := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact h₂ w hw
  simpa [hG.2.2.2.2.1] using
    (convex_ball (0 : Point (d - 1)) ρ).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => hd.differentiable (by simp) w) hnorm (mem_ball_self hρ) hz

public theorem segBound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set (Point d)} (hK : Convex ℝ K) {f : Point d → F} (hf : SmoothNear K f)
    {B : ℝ} (hB : ∀ x ∈ K, ‖fderiv ℝ f x‖ ≤ B) {x y : Point d}
    (hx : x ∈ K) (hy : y ∈ K) : ‖f y - f x‖ ≤ B * ‖y - x‖ := by
  obtain ⟨S, hS, hs, hf⟩ := hf
  exact hK.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => ((hf z (hs hz)).contDiffAt (hS.mem_nhds (hs hz))).differentiableAt (by simp))
    hB hx hy

public theorem mismatchValue {Ω : Domain d} {p : Point d} {ρ K B : ℝ}
    {E : Point (d - 1) →ₗᵢ[ℝ] Point d} {h : Point (d - 1) → ℝ}
    (hd : 2 ≤ d) (hp : p ∈ boundary Ω) (hρ : 0 < ρ) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hG : BoundaryGraph Ω.interior p (Ω.normal p) ρ E h)
    (h₂ : ∀ z ∈ ball 0 ρ, ‖iteratedFDeriv ℝ 2 h z‖ ≤ K)
    {f : Field d m} {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hf : SmoothNear (closure (halfSpace (Ω.normal p) (inner ℝ p (Ω.normal p)))) f)
    (hz : EqOn f 0 (frontier (halfSpace (Ω.normal p) (inner ℝ p (Ω.normal p)))))
    (hb : ScaledDerivBound 1 ε (closure (halfSpace (Ω.normal p) (inner ℝ p (Ω.normal p))))
      (B * ε) f) :
    ∀ y ∈ boundary Ω, ‖f y‖ ≤ (B * (1 + K + (ρ ^ 2)⁻¹)) * min ε (dist p y ^ 2) := by
  let n := Ω.normal p
  have hn : ‖n‖ = 1 := hG.1
  let a := inner ℝ p n
  let D := halfSpace n a
  obtain ⟨_, hc, hfront⟩ := halfSpaceSets hG.1 a
  have hsub := closure_mono (InwardHalfSpace.proof Ω hd p hp).2.1
  have hconv : Convex ℝ (closure D) := by
    rw [hc]
    intro x hx y hy s t hs ht hst
    change inner ℝ x n ≤ a at hx
    change inner ℝ y n ≤ a at hy
    change inner ℝ (s • x + t • y) n ≤ a
    simp only [inner_add_left, real_inner_smul_left]
    calc
      _ ≤ s * a + t * a := add_le_add (mul_le_mul_of_nonneg_left hx hs)
        (mul_le_mul_of_nonneg_left hy ht)
      _ = a := by rw [← add_mul, hst, one_mul]
  have hgrad (x) (hx : x ∈ closure D) : ‖fderiv ℝ f x‖ ≤ B := by
    have hh := hb 1 le_rfl x hx
    rw [pow_one, norm_iteratedFDeriv_one] at hh
    exact le_of_mul_le_mul_left (hh.trans_eq (mul_comm B ε)) hε
  intro y hy
  have hyD := hsub (frontier_subset_closure hy)
  have hsmall : ‖f y‖ ≤ B * ε := by simpa [norm_iteratedFDeriv_zero] using hb 0 (by omega) y hyD
  rw [mul_min_of_nonneg _ _ (by positivity), le_min_iff]
  refine ⟨hsmall.trans (by nlinarith [mul_nonneg hB hK, mul_nonneg hB (inv_nonneg.mpr (sq_nonneg ρ))]), ?_⟩
  by_cases hclose : y ∈ ball p ρ
  · obtain ⟨z, hzρ, rfl⟩ :=
      (DioGraphGeometry.proof Ω p ρ K E h hp hρ hK hG h₂).1 ρ hρ le_rfl ⟨hy, hclose⟩
    let yp := p + E z
    have hyp : yp ∈ frontier D := by
      rw [hfront]
      change inner ℝ (p + E z) n = a
      rw [inner_add_left, graphInner hG.2.1, add_zero]
    have hfy := segBound hconv hf hgrad (frontier_subset_closure hyp) hyD
    rw [hz hyp, Pi.zero_apply, sub_zero] at hfy
    have hdist : ‖dioGraphPoint p n E h z - yp‖ = |h z| := by
      unfold dioGraphPoint
      change ‖p + E z - h z • n - (p + E z)‖ = _
      rw [show p + E z - h z • n - (p + E z) = -(h z • n) by abel]
      simp [norm_smul, hn, Real.norm_eq_abs]
    have hzn : ‖z‖ ≤ dist p (dioGraphPoint p n E h z) := by
      rw [dist_comm, dist_eq_norm]
      obtain ⟨hL, hcoord⟩ := graphCoordinates (p := p) (h := h) hG.1 hG.2.1
      calc
        ‖z‖ = ‖E.toContinuousLinearMap.adjoint (dioGraphPoint p n E h z - p)‖ :=
          congrArg norm (hcoord z).1.symm
        _ ≤ _ := (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_of_le_one_left (norm_nonneg _) hL)
    rw [hdist] at hfy
    have hh := (graphHeight hp hρ hK hG h₂ z hzρ).1
    exact hfy.trans (by
      calc
        _ ≤ B * (K * ‖z‖ ^ 2) := by gcongr
        _ ≤ B * (K * dist p (dioGraphPoint p n E h z) ^ 2) := by gcongr
        _ ≤ _ := by
          have : B * K ≤ B * (1 + K + (ρ ^ 2)⁻¹) := by gcongr; linarith [inv_nonneg.mpr (sq_nonneg ρ)]
          rw [← mul_assoc]
          gcongr)
  · have hd : ρ ≤ dist p y := by
      rw [mem_ball, dist_comm] at hclose
      exact le_of_not_gt hclose
    have hp' : 1 ≤ (ρ ^ 2)⁻¹ * dist p y ^ 2 := by
      rw [inv_mul_eq_div]
      exact (le_div_iff₀ (by positivity)).mpr (by simpa using pow_le_pow_left₀ hρ.le hd 2)
    calc
      ‖f y‖ ≤ B := hsmall.trans (mul_le_of_le_one_right hB hε₁)
      _ ≤ B * ((ρ ^ 2)⁻¹ * dist p y ^ 2) := le_mul_of_one_le_right hB hp'
      _ ≤ _ := by
        have : (ρ ^ 2)⁻¹ ≤ 1 + K + (ρ ^ 2)⁻¹ := by linarith
        rw [← mul_assoc]
        gcongr

public theorem closedHalfConvex {n : Point d} {a : ℝ} (hn : ‖n‖ = 1) :
    Convex ℝ (closure (halfSpace n a)) := by
  rw [(halfSpaceSets hn a).2.1]
  intro x hx y hy s t hs ht hst
  change inner ℝ x n ≤ a at hx
  change inner ℝ y n ≤ a at hy
  change inner ℝ (s • x + t • y) n ≤ a
  simp only [inner_add_left, real_inner_smul_left]
  calc
    _ ≤ s * a + t * a := add_le_add (mul_le_mul_of_nonneg_left hx hs)
      (mul_le_mul_of_nonneg_left hy ht)
    _ = a := by rw [← add_mul, hst, one_mul]

public theorem patchTrace {Ω : Domain d} {p q : Point d} {ρ K B ε r : ℝ} (N : ℕ)
    (hd : 2 ≤ d) (hp : p ∈ boundary Ω) (hq : q ∈ ball p r)
    (hρ : 0 < ρ) (hK : 0 ≤ K) (hB : 0 ≤ B) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (her : ε ≤ r) (hre : r ^ 2 ≤ ε) (hrρ : 2 * r ≤ ρ)
    {E : Point (d - 1) →ₗᵢ[ℝ] Point d} {h : Point (d - 1) → ℝ}
    (hG : BoundaryGraph Ω.interior p (Ω.normal p) ρ E h)
    (hh : ∀ j ≤ N + 2, ∀ z ∈ ball 0 ρ, ‖iteratedFDeriv ℝ j h z‖ ≤ K)
    {f : Field d m}
    (hf : SmoothNear (closure (halfSpace (Ω.normal p) (inner ℝ p (Ω.normal p)))) f)
    (hz : EqOn f 0 (frontier (halfSpace (Ω.normal p) (inner ℝ p (Ω.normal p)))))
    (hb : ScaledDerivBound (N + 1) ε
      (closure (halfSpace (Ω.normal p) (inner ℝ p (Ω.normal p)))) (B * ε) f) :
    ∃ g : Field d m, EqOn g f (boundary Ω ∩ ball q ε) ∧ SmoothPatch Ω.interior q ε g ∧
      ScaledDerivBound N ε (closure Ω.interior ∩ ball q ε)
        (((N + 1).factorial : ℝ) * B * (1 + (4 * K) * 2 ^ (N + 1)) ^ (N + 1) * r ^ 2) g := by
  let n := Ω.normal p
  let D := halfSpace n (inner ℝ p n)
  have hn : ‖n‖ = 1 := hG.1
  obtain ⟨_, _, hfr⟩ := halfSpaceSets hn (inner ℝ p n)
  let L := E.toContinuousLinearMap.adjoint
  let P := E.toContinuousLinearMap.comp L
  obtain ⟨hL, hcoord⟩ := graphCoordinates (p := p) (h := h) hn hG.2.1
  have hP : ‖P‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (by simpa only [one_mul] using mul_le_mul E.norm_toContinuousLinearMap_le (show ‖L‖ ≤ 1 from hL) (norm_nonneg L) zero_le_one)
  let b := r ^ 2
  have hr : 0 < r := hε.trans_le her
  have hb₀ : 0 < b := by dsimp [b]; positivity
  let v : Point d → Point d := fun y => (-(b⁻¹ * h (L y))) • n
  have hv : ContDiff ℝ ∞ v := (((hG.2.2.1.comp L.contDiff).const_smul b⁻¹).neg).smul_const n
  have h₂ := hh 2 (by omega)
  have hheight := graphHeight hp hρ hK hG h₂
  have hnear {x : Point d} (hx : x ∈ ball q ε) : x ∈ ball p (2 * r) := by
    exact mem_ball.mpr ((dist_triangle x q p).trans_lt (by linarith [mem_ball.mp hx, mem_ball.mp hq]))
  have hcoordNear {x : Point d} (hx : x ∈ ball q ε) : ‖L (x - p)‖ < 2 * r :=
    ((L.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hL)).trans_lt
      (by simpa [mem_ball, dist_eq_norm] using hnear hx)
  have hmem (x : Point d) (hx : x ∈ ball q ε) :
      p + P (x - p) ∈ frontier D ∧ p + P (x - p) + b • v (x - p) ∈ closure D := by
    have hplane : p + P (x - p) ∈ frontier D := by
      rw [hfr]
      change inner ℝ (p + E (L (x - p))) n = inner ℝ p n
      rw [inner_add_left, graphInner hG.2.1, add_zero]
    refine ⟨hplane, ?_⟩
    have hvb (w : Point d) : b • v w = -(h (L w) • n) := by
      simp only [v, smul_neg, smul_smul, ← mul_assoc, mul_inv_cancel₀ hb₀.ne', one_mul, neg_smul]
    rw [hvb]
    change dioGraphPoint p n E h (L (x - p)) ∈ closure D
    have hba : L (x - p) ∈ ball 0 ρ := by
      rw [mem_ball, dist_zero_right]
      exact (hcoordNear hx).trans_le hrρ
    have hface := (DioGraphGeometry.proof Ω p ρ K E h hp hρ hK hG h₂).2.1
      (mem_image_of_mem _ hba)
    exact (closure_mono (InwardHalfSpace.proof Ω hd p hp).2.1) (frontier_subset_closure hface)
  have hpath (x : Point d) (hx : x ∈ ball q ε) (t : ℝ) (ht : t ∈ Icc 0 b) :
      p + P (x - p) + t • v (x - p) ∈ closure D := by
    obtain ⟨hplane, hgraph⟩ := hmem x hx
    let s := t / b
    have hs : 0 ≤ s := div_nonneg ht.1 hb₀.le
    have hs₁ : s ≤ 1 := (div_le_iff₀ hb₀).mpr (by simpa using ht.2)
    have hh := closedHalfConvex hn (frontier_subset_closure hplane) hgraph
      (sub_nonneg.mpr hs₁) hs (sub_add_cancel 1 s)
    change (1 - s) • (p + P (x - p)) + s • (p + P (x - p) + b • v (x - p)) ∈ closure D at hh
    rw [smul_add s (p + P (x - p)), ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul,
      show s * b = t by dsimp [s]; field_simp] at hh
    exact hh
  let Q := 4 * K
  have hvj (x : Point d) (hx : x ∈ ball q ε) (j : ℕ) (hj : j ≤ N + 1) :
      ε ^ j * ‖iteratedFDeriv ℝ j v (x - p)‖ ≤ Q := by
    have ht : L (x - p) ∈ ball 0 ρ := by
      rw [mem_ball, dist_zero_right]
      exact (hcoordNear hx).trans_le hrρ
    let M : ℝ →L[ℝ] Point d := (ContinuousLinearMap.id ℝ ℝ).smulRight n
    have hM : ‖M‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro t
      simp [M, norm_smul, hn]
    let w := h ∘ L
    have hw := hG.2.2.1.comp L.contDiff
    have hcomp : ‖iteratedFDeriv ℝ j w (x - p)‖ ≤
        ‖iteratedFDeriv ℝ j h (L (x - p))‖ := by
      rw [show w = h ∘ L from rfl, L.iteratedFDeriv_comp_right hG.2.2.1 _ (by simp)]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) ?_)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) hL
    have hraw : ε ^ j * ‖iteratedFDeriv ℝ j h (L (x - p))‖ ≤ 4 * K * b := by
      rcases j with _ | j
      · rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs]
        exact (hheight _ ht).1.trans (by
          dsimp [b]; nlinarith [mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hcoordNear hx).le 2) hK])
      · cases j with
        | zero =>
          rw [pow_one, norm_iteratedFDeriv_one]
          refine (mul_le_mul_of_nonneg_left (hheight _ ht).2 hε.le).trans ?_
          dsimp [b]
          have hh₁ := mul_le_mul_of_nonneg_left (hcoordNear hx).le hK
          have hh₂ := mul_le_mul_of_nonneg_right her (mul_nonneg hK (by positivity : 0 ≤ 2 * r))
          nlinarith [mul_le_mul_of_nonneg_left hh₁ hε.le]
        | succ j =>
          rw [pow_succ', pow_succ']
          have hpow : ε ^ j ≤ 1 := pow_le_one₀ hε.le hε₁
          have hder := hh (j + 1 + 1) (by omega) _ ht
          have hfac : ε * (ε * ε ^ j) ≤ b := by
            exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hε.le hpow) hε.le).trans
              (by dsimp [b]; nlinarith [mul_le_mul her her hε.le hr.le])
          exact (mul_le_mul hfac hder (norm_nonneg _) (by positivity)).trans (by
            nlinarith [mul_nonneg hK hb₀.le])
    have he : v = M ∘ fun y => (-b⁻¹) • w y := by
      funext y
      simp [v, M, w, neg_mul, smul_eq_mul]
    rw [he]
    have hs := M.norm_iteratedFDeriv_comp_left
      (((hw.const_smul (-b⁻¹)).contDiffAt) : ContDiffAt ℝ ∞ (fun y => (-b⁻¹) • w y) (x - p))
      (by simp : (j : ℕ∞ω) ≤ ∞)
    rw [iteratedFDeriv_const_smul_apply' (hw.contDiffAt.of_le (by simp)), norm_smul,
      norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr hb₀.le)] at hs
    calc
      _ ≤ ε ^ j * (b⁻¹ * ‖iteratedFDeriv ℝ j w (x - p)‖) :=
        mul_le_mul_of_nonneg_left (hs.trans (mul_le_of_le_one_left (by positivity) hM)) (by positivity)
      _ = b⁻¹ * (ε ^ j * ‖iteratedFDeriv ℝ j w (x - p)‖) := by ring
      _ ≤ b⁻¹ * (4 * K * b) := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hcomp (pow_nonneg hε.le _)).trans hraw) (inv_nonneg.mpr hb₀.le)
      _ = Q := by dsimp [Q]; field_simp
  obtain ⟨S, hS, hDS, hfS⟩ := hf
  let F : Field d m := fun y => f (p + P y + b • v y) - f (p + P y)
  let g : Field d m := fun x => F (x - p)
  have hg1 : ContDiff ℝ ∞ (fun x : Point d => p + P (x - p) + b • v (x - p)) :=
    ((contDiff_const.add P.contDiff).add (hv.const_smul _)).comp (contDiff_id.sub contDiff_const)
  have hg0 : ContDiff ℝ ∞ (fun x : Point d => p + P (x - p)) :=
    (contDiff_const.add P.contDiff).comp (contDiff_id.sub contDiff_const)
  refine ⟨g, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨z, hzρ, rfl⟩ :=
      (DioGraphGeometry.proof Ω p ρ K E h hp hρ hK hG h₂).1 ρ hρ le_rfl
        ⟨hy.1, (hnear hy.2 |> fun hh => ball_subset_ball hrρ hh)⟩
    have hcz := (hcoord z).1
    have hplane := (hmem _ hy.2).1
    change f (p + E (L (_ - p)) + b • v (_ - p)) - f (p + P (_ - p)) = _
    rw [hz hplane, Pi.zero_apply, sub_zero]
    change f (p + E (L (_ - p)) + b • ((-(b⁻¹ * h (L (_ - p)))) • n)) = _
    rw [hcz, smul_smul, mul_neg, ← mul_assoc, mul_inv_cancel₀ hb₀.ne', one_mul, neg_smul, ← sub_eq_add_neg]
    rfl
  · let O := (fun x => p + P (x - p) + b • v (x - p)) ⁻¹' S ∩
        (fun x => p + P (x - p)) ⁻¹' S
    have hO := (hS.preimage hg1.continuous).inter (hS.preimage hg0.continuous)
    refine ⟨O, hO, fun x hx => ⟨hDS (hmem x hx.2).2, hDS (frontier_subset_closure (hmem x hx.2).1)⟩, ?_⟩
    exact (hfS.comp hg1.contDiffOn (fun _ hx => hx.1)).sub
      (hfS.comp hg0.contDiffOn (fun _ hx => hx.2))
  · intro j hj x hx
    change ε ^ j * ‖iteratedFDeriv ℝ j (fun y => F (y - p)) x‖ ≤ _
    rw [iteratedFDeriv_comp_sub]
    have hh := scaledDisplacedTrace hS hfS v hv P hP p (x - p) hε hb₀.le hre j
      (show 0 ≤ Q by dsimp [Q]; positivity)
      (fun i hi => hvj x hx.2 i (by omega))
      (fun t ht => hDS (hpath x hx.2 _ ht))
      (fun t ht i hi => hb i (by omega) _ (hpath x hx.2 _ ht))
    refine hh.trans (mul_le_mul_of_nonneg_right ?_ hb₀.le)
    have hbase : 1 ≤ 1 + Q * 2 ^ (j + 1) := le_add_of_nonneg_right (by dsimp [Q]; positivity)
    have hpow : (1 + Q * 2 ^ (j + 1)) ^ (j + 1) ≤
        (1 + Q * 2 ^ (N + 1)) ^ (N + 1) := by
      calc
        _ ≤ (1 + Q * 2 ^ (j + 1)) ^ (N + 1) := pow_le_pow_right₀ hbase (by omega)
        _ ≤ _ := by gcongr; norm_num
    gcongr

end BoundaryLayers.DirichletComparison
