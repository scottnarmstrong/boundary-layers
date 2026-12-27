/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Expansion.LayerStep
public import BoundaryLayers.Defs.Expansion.Estimates
import BoundaryLayers.Proofs.Expansion.CenterGradient.Basic
import BoundaryLayers.Proofs.Expansion.JetCalculus.Conversion
import BoundaryLayers.Proofs.Expansion.JetCalculus.Derivative
import BoundaryLayers.Proofs.Found.UnitBallWitnessAndSupportingCaps.Main
import BoundaryLayers.Proofs.Found.LocalPointwiseEstimates.Assembly
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Derivatives of all orders at the center of the unit ball from a bound of the gradient. Expansion paper, (4.3) and
Section 6.4, Step 4. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.LayerNext

variable {d m : ℕ}

public theorem contDiffOn_act {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {O : Set E} {B : E → Tensor d m}
    {H : Fin d → E → Value m} (hB : ∀ i j α β, ContDiffOn ℝ ∞ (fun y => B y i j α β) O)
    (hH : ∀ j, ContDiffOn ℝ ∞ (H j) O) (i : Fin d) :
    ContDiffOn ℝ ∞ (fun z => act (B z) (fun j => H j z) i) O := by
  refine contDiffOn_euclidean.mpr fun α => ?_
  change ContDiffOn ℝ ∞ (fun y => ∑ j, ∑ β, B y i j α β * (H j y) β) O
  exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun β _ =>
    (hB i j α β).mul (contDiffOn_euclidean.mp (hH j) β)

public theorem act_add (T : Tensor d m) (G H : Fin d → Value m) (i : Fin d) :
    act T (fun j => G j + H j) i = act T G i + act T H i := by
  ext α
  simp only [act, vec, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

private theorem normLp_ball_le {u : Field d m} (hu : ContinuousOn u (Metric.closedBall 0 1)) {P : ℝ} (hP : 0 ≤ P)
    (h : ∀ x ∈ Metric.ball (0 : Point d) 1, ‖u x‖ ≤ P) :
    normLp 2 (volume.restrict (Metric.ball (0 : Point d) 1)) u ≤
      Real.sqrt (volume.real (Metric.ball (0 : Point d) 1)) * P := by
  have he : exponent 2 = 2 := by norm_num [exponent]
  have hfin : volume (Metric.ball (0 : Point d) 1) ≠ ⊤ := measure_ball_lt_top.ne
  unfold normLp
  rw [he, ← toReal_eLpNorm]
  have hm : AEStronglyMeasurable u (volume.restrict (Metric.ball (0 : Point d) 1)) :=
    (hu.mono Metric.ball_subset_closedBall).aestronglyMeasurable measurableSet_ball
  have h1 := eLpNorm_le_of_ae_bound (p := 2) hm (C := P) (by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx using h x hx)
  rw [Measure.restrict_apply_univ] at h1
  have h2 : volume (Metric.ball (0 : Point d) 1) ^ (ENNReal.toReal 2)⁻¹ * ENNReal.ofReal P ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin) ENNReal.ofReal_ne_top
  refine (ENNReal.toReal_mono h2 h1).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hP, ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]
  norm_num [Measure.real]

private theorem norm_fderiv_le_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (T : Point d →L[ℝ] F)
    {P : ℝ} (hP : 0 ≤ P) (h : ∀ j, ‖T (basis j)‖ ≤ P) : ‖T‖ ≤ d * P := by
  refine T.opNorm_le_bound (by positivity) fun v => ?_
  have hv : v = ∑ j, v j • (basis j : Point d) := by
    ext i
    simp [basis, Pi.single_apply]
  have h1 : T v = ∑ j, v j • T (basis j) := by
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul]
  rw [h1]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (P * ‖v‖) fun j _ => ?_).trans (le_of_eq ?_))
  · rw [norm_smul, mul_comm]
    exact mul_le_mul (h j) (PiLp.norm_apply_le v j) (norm_nonneg _) hP
  · simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

/-- The norm of a derivative is bounded by the coordinate derivatives. -/
public theorem norm_fderiv_le_coord {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Point d → F)
    (x : Point d) {P : ℝ} (hP : 0 ≤ P) (h : ∀ j, ‖derivCoord j f x‖ ≤ P) : ‖fderiv ℝ f x‖ ≤ d * P :=
  norm_fderiv_le_sum _ hP h

/-- Derivatives of positive order at the center. -/
public theorem interior_jets (d m : ℕ) (ell : ℝ) (hd : 2 ≤ d) (hell : 0 < ell) (r : ℕ) : ∃ k : ℕ, ∀ M₀ : ℝ,
    0 ≤ M₀ → ∃ C > 0, ∀ A : Coeff d m, Elliptic ell A → SmoothCoefficients A → CoefficientBound k M₀ A →
    ∀ (y : Point d) (Φ : Field d m) (X : Fin d → Field d m) (Y : Field d m) (P N : ℝ),
      SmoothNear (Metric.closedBall 0 1) Φ → (∀ j, SmoothNear (Metric.closedBall 0 1) (X j)) →
      SmoothNear (Metric.closedBall 0 1) Y →
      (∀ x ∈ Metric.ball (0 : Point d) 1,
        ∑ i, derivCoord i (fun x => act (A (x + y)) (fun j => derivCoord j Φ x + X j x) i) x = -Y x) →
      (∀ x ∈ Metric.ball (0 : Point d) 1, ∀ j, ‖derivCoord j Φ x‖ ≤ P) →
      (∀ i ≤ k, ∀ x ∈ Metric.ball (0 : Point d) 1,
        ‖iteratedFDeriv ℝ i Y x‖ ≤ N ∧ ∀ j, ‖iteratedFDeriv ℝ i (X j) x‖ ≤ N) →
      ∀ n, 1 ≤ n → n ≤ r + 1 → ‖iteratedFDeriv ℝ n Φ 0‖ ≤ C * (P + N) := by
  obtain ⟨Ω, _⟩ := UnitBallDomain.proof d hd
  let q : ℕ := r + 1 + d + 5
  refine ⟨q + 1, fun M₀ hM₀ => ?_⟩
  obtain ⟨C, hC, hloc⟩ := LocalSmoothEstimate.proof (d := d) (m := m) Ω (r + 1) hd ell M₀ hell hM₀
  let KF : ℝ := 1 + d * (2 ^ (q + 1) * d * m ^ 2 * M₀)
  have hKF : 0 ≤ KF := by positivity
  let SV := Real.sqrt (volume.real (Metric.ball (0 : Point d) 1))
  have hSV : 0 ≤ SV := Real.sqrt_nonneg _
  refine ⟨C * (SV * d + KF), by positivity, ?_⟩
  intro A hE hA hAb y Φ X Y P N hΦ hX hY heq hgrad hsmall n hn1 hnr
  obtain ⟨hBE, hBS, -, hBb⟩ := CenterGradient.translate hE hA hAb y
  set B : Coeff d m := fun x => A (x + y) with hBdef
  have h01 : (0 : Point d) ∈ Metric.ball (0 : Point d) 1 := Metric.mem_ball_self one_pos
  have hP : 0 ≤ P := (norm_nonneg _).trans (hgrad 0 h01 ⟨0, by omega⟩)
  have hN : 0 ≤ N := (norm_nonneg _).trans (hsmall 0 (Nat.zero_le _) 0 h01).1
  have hsubB : Metric.ball (0 : Point d) 1 ⊆ Metric.closedBall 0 1 := Metric.ball_subset_closedBall
  obtain ⟨U, hU, hsU, hΦU, hXU, hYU⟩ : ∃ U : Set (Point d), IsOpen U ∧
      Metric.closedBall 0 1 ⊆ U ∧ ContDiffOn ℝ ∞ Φ U ∧ (∀ j, ContDiffOn ℝ ∞ (X j) U) ∧
      ContDiffOn ℝ ∞ Y U := by
    obtain ⟨V, hV, hsV, hΦV⟩ := hΦ
    obtain ⟨W, hW, hsW, hYW⟩ := hY
    choose Z hZ hsZ hXZ using hX
    refine ⟨V ∩ W ∩ ⋂ j, Z j, (hV.inter hW).inter (isOpen_iInter_of_finite hZ),
      subset_inter (subset_inter hsV hsW) (subset_iInter hsZ),
      hΦV.mono (inter_subset_left.trans inter_subset_left),
      fun j => (hXZ j).mono (inter_subset_right.trans (iInter_subset _ j)),
      hYW.mono (inter_subset_left.trans inter_subset_right)⟩
  have hBsm : ∀ i j α β, ContDiff ℝ ∞ (fun x => B x i j α β) := hBS.2
  let F : Fin d → Field d m := fun i x => act (B x) (fun j => X j x) i
  have hFU (i) : ContDiffOn ℝ ∞ (F i) U := contDiffOn_act (fun i j α β => (hBsm i j α β).contDiffOn) hXU i
  have near : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : Point d → G}, ContDiffOn ℝ ∞ f U →
      SmoothNear (Metric.ball (0 : Point d) 1) f := fun hf => ⟨U, hU, hsubB.trans hsU, hf⟩
  have hdir : ∀ {f : Field d m}, ContDiffOn ℝ ∞ f U → ∀ i, ContDiffOn ℝ ∞ (derivCoord i f) U := fun hf i =>
    (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  -- bounds of the source
  have hFj (i) : JetBound (ContinuousLinearMap.id ℝ (Point d)) (q + 1) (Metric.ball 0 1)
      (fun _ => 2 ^ (q + 1) * d * m ^ 2 * M₀ * N) (F i) := by
    refine JetBound.act (fun i j α β => ?_) (fun j => ?_) (fun i j α β => near (hBsm i j α β).contDiffOn)
      (fun j => near (hXU j)) i
    · exact JetBound.id_iff.2 fun n hn x _ => hBb n hn x i j α β
    · exact JetBound.id_iff.2 fun n hn x hx => (hsmall n hn x hx).2 j
  let f : Field d m := fun x => Y x + ∑ i, derivCoord i (F i) x
  have hfU : ContDiffOn ℝ ∞ f U := hYU.add (ContDiffOn.sum fun i _ => hdir (hFU i) i)
  have hfj : JetBound (ContinuousLinearMap.id ℝ (Point d)) q (Metric.ball 0 1) (fun _ => KF * N) f := by
    have h1 : JetBound (ContinuousLinearMap.id ℝ (Point d)) q (Metric.ball 0 1) (fun _ => N) Y :=
      JetBound.id_iff.2 fun n hn x hx => (hsmall n (by omega) x hx).1
    have h2 (i) := (hFj i).fderiv_apply (near (hFU i)) (basis i)
    have h3 := h1.add (JetBound.finset_sum Finset.univ (fun i _ => h2 i) fun i _ => near (hdir (hFU i) i))
      (near hYU) (near (ContDiffOn.sum fun i _ => hdir (hFU i) i))
    refine h3.mono fun x _ => le_of_eq ?_
    have h4 : ∀ i : Fin d, ‖(basis i : Point d)‖ = 1 := fun i => by simp [basis]
    simp only [h4, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, KF]
    ring
  -- the function without its value at the center
  let u : Field d m := fun x => Φ x - Φ 0
  have huU : ContDiffOn ℝ ∞ u U := hΦU.sub contDiffOn_const
  have hub : ∀ x ∈ Metric.ball (0 : Point d) 1, ‖u x‖ ≤ d * P := by
    intro x hx
    have h := (convex_ball (0 : Point d) 1).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := Φ) (C := d * P)
      (fun x hx => (hΦU.contDiffAt (hU.mem_nhds (hsU (hsubB hx)))).differentiableAt (by simp))
      (fun x hx => norm_fderiv_le_coord Φ x hP (hgrad x hx)) h01 hx
    rw [sub_zero] at h
    exact h.trans (mul_le_of_le_one_right (by positivity) (mem_ball_zero_iff.1 hx).le)
  have hueq : EqOn (ellipticOp B u) f (Metric.ball 0 1) := by
    intro x hx
    have hxU : x ∈ U := hsU (hsubB hx)
    have hrow (i : Fin d) : derivCoord i (flux B u i) x =
        derivCoord i (fun x => act (B x) (fun j => derivCoord j Φ x + X j x) i) x - derivCoord i (F i) x := by
      have he : flux B u i = fun x => act (B x) (fun j => derivCoord j Φ x + X j x) i - F i x := by
        funext x
        rw [act_add]
        simp only [F, add_sub_cancel_right]
        have : ∀ j, derivCoord j u x = derivCoord j Φ x := fun j => by
          simp only [derivCoord, u, fderiv_sub_const]
        change act (B x) (fun j => derivCoord j u x) i = _
        simp only [this]
      have h1 : ContDiffOn ℝ ∞ (fun x => act (B x) (fun j => derivCoord j Φ x + X j x) i) U :=
        contDiffOn_act (fun i j α β => (hBsm i j α β).contDiffOn) (fun j => (hdir hΦU j).add (hXU j)) i
      have h2 := fderiv_fun_sub ((h1.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp))
        (((hFU i).contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp))
      rw [he]
      exact congrArg (fun L => L (basis i)) h2
    have h3 : ∑ i, derivCoord i (fun x => act (B x) (fun j => derivCoord j Φ x + X j x) i) x = -Y x := heq x hx
    unfold ellipticOp
    simp only [hrow, Finset.sum_sub_distrib, h3]
    change _ = Y x + ∑ i, derivCoord i (F i) x
    abel
  have hcl : closure ((univ : Set (Point d)) ∩ Metric.ball 0 1) ⊆ U := by
    rw [univ_inter]
    exact Metric.closure_ball_subset_closedBall.trans hsU
  have h := hloc univ (fun _ => 0) (Or.inr (Or.inr rfl)) .conormal 0 1 B f 0 u (KF * N) 0 (by simp) one_pos
    (Or.inl one_le_two) hBE (by positivity) le_rfl
    (fun i j α β => ⟨univ, isOpen_univ, subset_univ _, (hBsm i j α β).contDiffOn⟩)
    (fun i j α β n hn x _ => by
      rw [one_pow, one_mul]
      exact hBb n (by omega) x i j α β)
    ⟨U, hU, hcl, huU⟩ ⟨U, hU, fun x hx => hsU (hsubB hx.2), hfU⟩
    ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
    (fun n hn x hx => by
      rw [one_pow, one_mul]
      exact JetBound.id_iff.1 hfj n hn x hx.2)
    (by
      intro n _ x _
      have : iteratedFDeriv ℝ n (0 : Field d m) x = 0 := by
        rw [show (0 : Field d m) = fun _ => 0 from rfl, iteratedFDeriv_fun_zero]
        rfl
      simp [this])
    (fun x hx => hueq hx.2) (by simp [HasBoundaryCondition])
  obtain ⟨-, hder⟩ := h
  have h0 : (0 : Point d) ∈ closure (univ : Set (Point d)) ∩ Metric.ball 0 (1 / 2) := by simp
  have h1 := hder n hnr 0 h0
  simp only [univ_inter, one_pow, one_mul, Real.one_rpow, mul_zero, add_zero] at h1
  have h2 : iteratedFDeriv ℝ n u 0 = iteratedFDeriv ℝ n Φ 0 := by
    have hat : ContDiffAt ℝ n Φ 0 :=
      (hΦU.contDiffAt (hU.mem_nhds (hsU (hsubB h01)))).of_le (by exact_mod_cast le_top)
    rw [show u = Φ - fun _ => Φ 0 from rfl, iteratedFDeriv_sub_apply hat contDiffAt_const,
      iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, sub_zero]
  rw [h2] at h1
  refine h1.trans ?_
  have h3 : normLp 2 (volume.restrict (Metric.ball (0 : Point d) 1)) u ≤ SV * (d * P) :=
    normLp_ball_le (huU.continuousOn.mono hsU) (by positivity) hub
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((add_le_add h3 le_rfl).trans ?_) hC.le
  have h4 : 0 ≤ SV * d * N := by positivity
  have h5 : 0 ≤ KF * P := by positivity
  linear_combination h4 + h5

end BoundaryLayers.LayerNext
