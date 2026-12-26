/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Bdry.Far
import all BoundaryLayers.Proofs.Bdry.NeumannFarLayerCommutatorAndShellEstimate.BdryFarCommute
import BoundaryLayers.Proofs.Bdry.NeumannFarLayerCommutatorAndShellEstimate.BdryPlaneDepthMass
import BoundaryLayers.Proofs.Bdry.NeumannFarLayerCommutatorAndShellEstimate.MeanL1

/-! The two volume terms on the cutoff shell. SZ16 L1786–1795 and L2114–2135. -/

open MeasureTheory Set Filter
open scoped ContDiff

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem cutoff_pointwise (A : Coeff d m) (u w : Field d m)
    (α : Point d → ℝ) (e : Value m) (x : Point d)
    {L P Q : ℝ} (hL : 0 ≤ L) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hA : ∀ i j γ β, |A x i j γ β| ≤ L)
    (hα : ‖fderiv ℝ α x‖ ≤ P) (hw : ‖w x - e‖ ≤ Q) :
    |cutoffTerm A u w α e x| ≤ ((d : ℝ) * m) ^ 2 * L * P * Q * ‖gradVec u x‖ := by
  have hαi (i : Fin d) : |derivCoord i α x| ≤ P := by
    have hi : ‖basis i‖ = 1 := by simp [basis]
    simpa only [← Real.norm_eq_abs, derivCoord, hi, mul_one] using
      ((fderiv ℝ α x).le_opNorm (basis i)).trans (by rw [hi, mul_one]; exact hα)
  have hui (i : Fin d) (β : Fin m) : |derivCoord i u x β| ≤ ‖gradVec u x‖ :=
    PiLp.norm_apply_le (gradVec u x) (i, β)
  have hwi (γ : Fin m) : |(w x - e) γ| ≤ Q :=
    (PiLp.norm_apply_le (w x - e) γ).trans hw
  let t := P * Q * L * ‖gradVec u x‖
  have hterm (i : Fin d) (γ : Fin m) :
      |derivCoord i α x * ((flux A u i x) γ * (w x - e) γ)| ≤
        ∑ j : Fin d, ∑ β : Fin m, t := by
    change |derivCoord i α x * ((∑ j, ∑ β, A x i j γ β * derivCoord j u x β) *
      (w x - e) γ)| ≤ _
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ => ?_))
    simp only [abs_mul, t]
    calc
      _ = |derivCoord i α x| * |(w x - e) γ| * |A x i j γ β| *
          |derivCoord j u x β| := by ring
      _ ≤ _ := by gcongr <;> first | exact hαi i | exact hwi γ | exact hA i j γ β | exact hui j β
  unfold cutoffTerm
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
  calc
    _ ≤ ∑ i : Fin d, ∑ γ : Fin m, ∑ j : Fin d, ∑ β : Fin m, t := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ _ => ?_))
      exact hterm i γ
    _ = _ := by simp [t]; ring

private theorem estimate_shell (Ω : Domain d) {S U : Set (Point d)}
    (hS : Ω.interior ∩ S ⊆ U) (hΩ : MeasurableSet Ω.interior) {g f : Point d → ℝ}
    (hg : Integrable g (bulk Ω)) (hf : IntegrableOn f U)
    (hfn : ∀ x ∈ U, 0 ≤ f x) {a : ℝ} (ha : 0 ≤ a)
    (hz : ∀ x ∈ Ω.interior \ S, g x = 0)
    (hb : ∀ x ∈ Ω.interior ∩ S, |g x| ≤ a * f x) (hU : MeasurableSet U) :
    |∫ x, g x ∂bulk Ω| ≤ a * ∫ x in U, f x := by
  have hfi : Integrable (U.indicator f) (bulk Ω) :=
    (hf.integrable_indicator hU).mono_measure Measure.restrict_le_self
  calc
    _ ≤ ∫ x, ‖g x‖ ∂bulk Ω := norm_integral_le_integral_norm g
    _ ≤ ∫ x, a * U.indicator f x ∂bulk Ω := by
      apply integral_mono_ae hg.norm (hfi.const_mul _)
      filter_upwards [ae_restrict_mem hΩ] with x hx
      by_cases hs : x ∈ S
      · rw [Real.norm_eq_abs, indicator_of_mem (hS ⟨hx, hs⟩)]
        exact hb x ⟨hx, hs⟩
      · rw [hz x ⟨hx, hs⟩, norm_zero]
        exact mul_nonneg ha (indicator_nonneg hfn x)
    _ ≤ _ := by
      rw [integral_const_mul]
      gcongr
      rw [← integral_indicator hU]
      exact integral_mono_measure Measure.restrict_le_self
        (ae_of_all _ (indicator_nonneg hfn))
        (hf.integrable_indicator hU)

/-- Both shell terms are controlled by the same half-ball depth integral. -/
public theorem BdryFarLayerBound.proof : BdryFarLayerBound.Stmt := by
  intro d m hd
  obtain ⟨Cd, hCd, hmass⟩ := BdryPlaneDepthMass.proof d hd
  let K : ℝ := ((d : ℝ) * m) ^ 2
  let P : ℝ := 4 * 2 ^ d
  let C : ℝ := 1 + (1 + P) * K * Cd * 2 ^ (d - 1) * 2
  refine ⟨C, by dsimp [C, P, K]; positivity, ?_⟩
  intro Ω A v ψ α p n ε R L M N c hn hε hεR hL hM hN
  dsimp only
  intro hD hA hv hψ hα hα0 hA0 hψ0 hv0
  let D := halfSpace n (inner ℝ p n)
  let S := Metric.ball p (2 * R) \ Metric.ball p R
  let H := D ∩ Metric.ball p (2 * R)
  let E := volumeMean H v
  let I := cutoffTerm A v ψ α c
  let J := cutoffTerm (adjoint A) ψ v α E
  let F := fun x => ‖gradVec v x‖
  let V := fun x => ‖v x - E‖
  let a := K * L * M * N / R ^ d
  have hR : 0 < R := hε.trans_le hεR
  have hU : IsOpen H :=
    (isOpen_lt (continuous_id.inner continuous_const) continuous_const).inter Metric.isOpen_ball
  have hconv : Convex ℝ H := by
    refine (convex_halfSpace_lt (f := fun x : Point d => inner ℝ x n) ?_ _).inter (convex_ball _ _)
    constructor
    · intro x y; exact inner_add_left _ _ _
    · intro t x; exact real_inner_smul_left _ _ _
  have hne : H.Nonempty := by
    refine ⟨p - R • n, ?_, ?_⟩
    · change inner ℝ (p - R • n) n < inner ℝ p n
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
      nlinarith
    · rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hn,
        Real.norm_eq_abs, abs_of_pos hR, mul_one]
      linarith
  have hvH : SmoothNear (closure H) v := by
    obtain ⟨W, ho, hs, hw⟩ := hv
    exact ⟨W, ho, (closure_mono inter_subset_left).trans hs, hw⟩
  have hvΩ : SmoothNear (closure Ω.interior) v := by
    obtain ⟨W, ho, hs, hw⟩ := hv
    exact ⟨W, ho, (closure_mono hD).trans hs, hw⟩
  obtain ⟨hvi, hFi, hVi, hmean⟩ :=
    farLayer_meanL1 hU hne hconv (Metric.isBounded_ball.subset inter_subset_right)
      (show 0 ≤ 4 * R by positivity)
      (fun x hx y hy => by
        calc
          dist x y ≤ dist x p + dist y p := dist_triangle_right _ _ _
          _ ≤ 4 * R := by linarith [Metric.mem_ball.mp hx.2, Metric.mem_ball.mp hy.2])
      v hvH
  have hA' : SmoothCoeffNear (closure Ω.interior) (adjoint A) := fun i j γ β => hA j i β γ
  have hIi := cutoff_integrable Ω c hA hvΩ hψ hα
  have hJi := cutoff_integrable Ω E hA' hψ hvΩ hα
  have ho : IsOpen Ω.interior := by
    obtain ⟨ρ, hρ, hset, _⟩ := Ω.definingFunction
    rw [hset]
    exact isOpen_lt hρ.continuous continuous_const
  have hS : Ω.interior ∩ S ⊆ H := fun _ hx => ⟨hD hx.1, hx.2.1⟩
  have hz (x : Point d) (hx : x ∈ Ω.interior \ S) (i : Fin d) : derivCoord i α x = 0 := by
    change fderiv ℝ α x (basis i) = 0
    rw [hα0 hx]
    rfl
  have ha : 0 ≤ a := by dsimp [a, K]; positivity
  have hrpow : R ^ (-(d : ℝ)) = (R ^ d)⁻¹ := by
    rw [Real.rpow_neg hR.le, Real.rpow_natCast]
  have hrpow' : R ^ (1 - (d : ℝ)) = R / R ^ d := by
    rw [sub_eq_add_neg, Real.rpow_add hR, Real.rpow_one, hrpow, div_eq_mul_inv]
  have hI : |∫ x, I x ∂bulk Ω| ≤ a * ∫ x in H, F x := by
    apply estimate_shell Ω hS ho.measurableSet hIi hFi (fun _ _ => norm_nonneg _) ha
      (fun x hx => by simp [cutoffTerm, hz x hx]) _ hU.measurableSet
    intro x hx
    obtain ⟨hαx, hψx, _⟩ := hψ0 x hx
    refine (cutoff_pointwise A v ψ α c x hL (by positivity)
      (by positivity) (hA0 x hx) hαx hψx).trans_eq ?_
    dsimp [a, K, F]
    rw [hrpow']
    field_simp
  have hJ : |∫ x, J x ∂bulk Ω| ≤ (a / R) * ∫ x in H, V x := by
    apply estimate_shell Ω hS ho.measurableSet hJi hVi (fun _ _ => norm_nonneg _)
      (div_nonneg ha hR.le) (fun x hx => by simp [cutoffTerm, hz x hx]) _ hU.measurableSet
    intro x hx
    obtain ⟨hαx, _, hψx⟩ := hψ0 x hx
    have hbound := cutoff_pointwise (adjoint A) ψ v α E x hL
      (show 0 ≤ M / R by positivity) (norm_nonneg (v x - E))
      (fun i j γ β => hA0 x hx j i β γ) hαx le_rfl
    have hle : K * L * (M / R) * V x * ‖gradVec ψ x‖ ≤
        K * L * (M / R) * V x * (N * R ^ (-(d : ℝ))) := by gcongr
    refine (hbound.trans hle).trans_eq ?_
    dsimp [a, K]
    rw [hrpow]
    field_simp
    ring
  have hJ' : |∫ x, J x ∂bulk Ω| ≤ P * a * ∫ x in H, F x := by
    refine hJ.trans ((mul_le_mul_of_nonneg_left hmean (div_nonneg ha hR.le)).trans_eq ?_)
    dsimp [P]
    field_simp
    ring
  have htotal : |∫ x, I x ∂bulk Ω| + |∫ x, J x ∂bulk Ω| ≤
      (1 + P) * a * ∫ x in H, F x := by
    refine (add_le_add hI hJ').trans_eq ?_
    ring
  obtain ⟨hprofile, hprofileInt⟩ := hmass p n ε (2 * R) hn hε (by linarith)
  have hgrad : (∫ x in H, F x) ≤ L * (Cd * (2 * R) ^ (d - 1) * ε *
      Real.log (2 + (2 * R) / ε)) := by
    calc
      _ ≤ ∫ x in H, L * min 1 (ε / inner ℝ n (p - x)) :=
        integral_mono_ae hFi (hprofile.const_mul L)
          ((ae_restrict_mem hU.measurableSet).mono fun x hx => hv0 x hx)
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hprofileInt hL
  have hlog : Real.log (2 + (2 * R) / ε) ≤ 2 * Real.log (2 + R / ε) := by
    have hq : 0 < R / ε := div_pos hR hε
    rw [show (2 : ℝ) * Real.log (2 + R / ε) = Real.log ((2 + R / ε) ^ 2) by
      simp [Real.log_pow]]
    exact Real.log_le_log (by positivity) (by
      rw [mul_div_assoc]
      nlinarith [sq_nonneg (R / ε)])
  have hd' : d = (d - 1) + 1 := by omega
  refine ⟨hvi, hIi, hJi, htotal.trans ?_⟩
  calc
    _ ≤ (1 + P) * a * (L * (Cd * (2 * R) ^ (d - 1) * ε *
        (2 * Real.log (2 + R / ε)))) := by
      gcongr
      exact hgrad.trans (by gcongr)
    _ = ((1 + P) * K * Cd * 2 ^ (d - 1) * 2) * L ^ 2 * M * N *
        (ε / R) * Real.log (2 + R / ε) := by
      dsimp [a]
      rw [mul_pow, show R ^ d = R ^ (d - 1) * R by
        rw [← pow_succ, ← hd']]
      field_simp
    _ ≤ _ := by
      have hq : 0 ≤ R / ε := div_nonneg hR.le hε.le
      have hlog₀ : 0 ≤ Real.log (2 + R / ε) := Real.log_nonneg (by linarith)
      gcongr
      dsimp only [C]
      linarith

end BoundaryLayers
