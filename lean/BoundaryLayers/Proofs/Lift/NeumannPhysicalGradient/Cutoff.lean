/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Lift.NeumannPhysicalGradient.Helpers
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.Main

/-! The bulk cutoff errors on the inward half-space. AKMP L788–838,
SLN L15954–15961 and PROOF §§3.1, 7.2. -/

open Set Filter MeasureTheory
open scoped BigOperators ContDiff Topology
noncomputable section

namespace BoundaryLayers.NeumannGradient

variable {d m : ℕ}

public theorem entryBound {A : Coeff d m} {k : ℕ} {M : ℝ}
    (hA : SmoothCoefficients A) (hB : CoefficientBound k M A) :
    ∀ x i j α β, ‖A x i j α β‖ ≤ M := by
  intro x i j α β
  obtain ⟨y, hy, z, rfl⟩ := TorusCellRepresentative.proof d x
  rw [hA.1 y z]
  simpa only [norm_iteratedFDeriv_zero] using hB 0 (Nat.zero_le _) y hy i j α β

public theorem vectorBound {ι : Type*} [Fintype ι] (z : Vec ι) {B : ℝ}
    (h : ∀ i, ‖z i‖ ≤ B) : ‖z‖ ≤ (Fintype.card ι : ℝ) * B := by
  let b := EuclideanSpace.basisFun ι ℝ
  calc
    ‖z‖ = ‖∑ i, z i • b i‖ := congrArg norm (b.sum_repr z).symm
    _ ≤ ∑ i, ‖z i • b i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : ι, B := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, b.orthonormal.norm_eq_one i, mul_one]
      exact h i
    _ = _ := by simp

public theorem derivCoordBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Point d → E) (i : Fin d) (x : Point d) :
    ‖derivCoord i u x‖ ≤ ‖fderiv ℝ u x‖ := by
  simpa [derivCoord, basis] using (ContinuousLinearMap.le_opNorm (fderiv ℝ u x) (basis i))

public theorem gradBound (u : Field d m) (x : Point d) :
    ‖gradVec u x‖ ≤ ((d : ℝ) * m) * ‖fderiv ℝ u x‖ := by
  have h := vectorBound (gradVec u x)
    (B := ‖fderiv ℝ u x‖) (fun i =>
      (PiLp.norm_apply_le (derivCoord i.1 u x) i.2).trans (derivCoordBound u i.1 x))
  simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using h

private theorem fluxBound {A : Coeff d m} {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ x i j α β, ‖A x i j α β‖ ≤ M)
    (u : Field d m) (i : Fin d) (x : Point d) :
    ‖flux A u i x‖ ≤ ((d : ℝ) * m * m) * M * ‖gradVec u x‖ := by
  have hc (α : Fin m) : ‖flux A u i x α‖ ≤ (d : ℝ) * m * (M * ‖gradVec u x‖) := by
    calc
      _ ≤ ∑ j, ∑ β, ‖A x i j α β * derivCoord j u x β‖ := by
        change ‖∑ j, ∑ β, A x i j α β * derivCoord j u x β‖ ≤ _
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ _ : Fin d, ∑ _ : Fin m, M * ‖gradVec u x‖ := by
        apply Finset.sum_le_sum
        intro j _
        apply Finset.sum_le_sum
        intro β _
        rw [norm_mul]
        exact mul_le_mul (hA x i j α β) (PiLp.norm_apply_le (gradVec u x) (j, β)) (norm_nonneg _) hM
      _ = _ := by simp [mul_assoc]
  refine (vectorBound _ hc).trans_eq ?_
  simp only [Fintype.card_fin]
  ring

private theorem conormalBound {A : Coeff d m} {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ x i j α β, ‖A x i j α β‖ ≤ M)
    (u : Field d m) {n : Point d} (hn : ‖n‖ = 1) (x : Point d) :
    ‖conormal A n u x‖ ≤ (d : ℝ) * (((d : ℝ) * m * m) * M) * ‖gradVec u x‖ := by
  calc
    _ ≤ ∑ i, ‖n i • flux A u i x‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin d, ((d : ℝ) * m * m) * M * ‖gradVec u x‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      have hi : ‖n i‖ ≤ 1 := (PiLp.norm_apply_le n i).trans_eq hn
      exact (mul_le_of_le_one_left (norm_nonneg _) hi).trans (fluxBound hM hA u i x)
    _ = _ := by simp [mul_assoc]


public theorem negativePower {d : ℕ} {r : ℝ} (hr : 0 < r) :
    r ^ (-(d : ℝ)) = (r ^ d)⁻¹ := by rw [Real.rpow_neg hr.le, Real.rpow_natCast]

private theorem shellBounds (hd : 2 ≤ d) {R r : ℝ} (hR : 0 < R) (hr : R / 2 ≤ r) :
    r ^ (1 - (d : ℝ)) ≤ (2 : ℝ) ^ d * R / R ^ d ∧
      r ^ (-(d : ℝ)) ≤ (2 : ℝ) ^ d / R ^ d := by
  have hp : 0 < R / 2 := half_pos hR
  have hdc : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h₁ := Real.rpow_le_rpow_of_nonpos hp hr (show 1 - (d : ℝ) ≤ 0 by linarith)
  have h₂ := Real.rpow_le_rpow_of_nonpos hp hr (show -(d : ℝ) ≤ 0 by linarith)
  have heq : (R / 2) ^ (-(d : ℝ)) = (2 : ℝ) ^ d / R ^ d := by
    rw [negativePower hp, div_pow, inv_div]
  refine ⟨h₁.trans ?_, h₂.trans_eq heq⟩
  rw [show 1 - (d : ℝ) = 1 + -(d : ℝ) by ring, Real.rpow_add hp, Real.rpow_one, heq]
  have hpos : 0 ≤ (2 : ℝ) ^ d / R ^ d := by positivity
  calc
    R / 2 * (2 ^ d / R ^ d) ≤ R * (2 ^ d / R ^ d) :=
      mul_le_mul_of_nonneg_right (by linarith) hpos
    _ = _ := by ring

private theorem cutoffBound {A : Coeff d m} {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ x i j α β, ‖A x i j α β‖ ≤ M)
    (u w : Field d m) (η : Point d → ℝ) (x : Point d) :
    ‖∑ i, derivCoord i η x *
      (inner ℝ (flux A u i x) (w x) - inner ℝ (flux (adjoint A) w i x) (u x))‖ ≤
      (d : ℝ) * ‖fderiv ℝ η x‖ * (((d : ℝ) * m * m) * M) *
        (‖gradVec u x‖ * ‖w x‖ + ‖gradVec w x‖ * ‖u x‖) := by
  let K := ((d : ℝ) * m * m) * M
  have hK : 0 ≤ K := by positivity
  have ha : ∀ x i j α β, ‖adjoint A x i j α β‖ ≤ M :=
    fun y i j α β => hA y j i β α
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin d, ‖fderiv ℝ η x‖ * (K *
        (‖gradVec u x‖ * ‖w x‖ + ‖gradVec w x‖ * ‖u x‖)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      apply mul_le_mul (derivCoordBound η i x) _ (norm_nonneg _) (norm_nonneg _)
      refine (norm_sub_le _ _).trans ?_
      rw [mul_add]
      apply add_le_add
      · exact (by simpa only [Real.norm_eq_abs] using abs_real_inner_le_norm (flux A u i x) (w x) :
          ‖inner ℝ (flux A u i x) (w x)‖ ≤ _).trans
          (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (fluxBound hM hA u i x) (norm_nonneg _))
      · exact (by simpa only [Real.norm_eq_abs] using abs_real_inner_le_norm (flux (adjoint A) w i x) (u x) :
          ‖inner ℝ (flux (adjoint A) w i x) (u x)‖ ≤ _).trans
          (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (fluxBound hM ha w i x) (norm_nonneg _))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

public theorem smoothNearCont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Point d)} {f : Point d → E} (hf : SmoothNear S f) : ContinuousOn f S := by
  obtain ⟨U, _, hsub, h⟩ := hf
  exact h.continuousOn.mono hsub

public theorem coordCont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Point d)} {f : Point d → E} (hf : SmoothNear S f) (i : Fin d) :
    ContinuousOn (derivCoord i f) S := by
  obtain ⟨U, hU, hsub, h⟩ := hf
  exact (((h.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn).mono hsub

public theorem fluxCont {S : Set (Point d)} {A : Coeff d m} {u : Field d m}
    (hA : SmoothCoeffNear S A) (hu : SmoothNear S u) (i : Fin d) :
    ContinuousOn (flux A u i) S := by
  rw [← contDiffOn_zero (𝕜 := ℝ), contDiffOn_euclidean]
  intro α
  change ContDiffOn ℝ 0 (fun x => ∑ j, ∑ β, A x i j α β * derivCoord j u x β) S
  apply (contDiffOn_zero (𝕜 := ℝ)).2
  exact continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun β _ =>
    (smoothNearCont (hA i j α β)).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) β).comp_continuousOn (coordCont hu j))


public theorem neumannCutoffLimit (hcalculus : LiftLeafCalculus.Stmt)
    (hslab : LiftGradSlab.Stmt) (hd : 2 ≤ d)
    {A : Coeff d m} (hA : SmoothCoefficients A) {M : ℝ} (hM : 0 ≤ M)
    (hAb : ∀ x i j α β, ‖A x i j α β‖ ≤ M)
    {n : Point d} (hn : ‖n‖ = 1) {v : LiftFunction d m} (hv : LiftClass n v)
    (a : ℝ) (p q : Point d) (hq : inner ℝ q n = a)
    (w : Field d m) (hw : SmoothNear (closure (halfSpace n a)) w)
    {b W : ℝ} (hb : 0 < b) (hW : 0 ≤ W)
    (hfar : ∀ x ∈ closure (halfSpace n a), b ≤ dist p x →
      ‖w x‖ ≤ W * dist p x ^ (1 - (d : ℝ)) ∧
      ‖gradVec w x‖ ≤ W * dist p x ^ (-(d : ℝ)))
    (η : ℝ → Point d → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hη : ∀ R, 1 ≤ R → ContDiff ℝ ∞ (η R) ∧
      (∀ x, ‖fderiv ℝ (η R) x‖ ≤ L / R) ∧
      EqOn (fun x => fderiv ℝ (η R) x) 0
        (Metric.ball q R ∪ (Metric.ball q (2 * R))ᶜ)) :
    let u := liftLeaf n a 0 v
    let e := fun R x => ∑ i, derivCoord i (η R) x *
      (inner ℝ (flux A u i x) (w x) - inner ℝ (flux (adjoint A) w i x) (u x))
    Tendsto (fun R : ℝ => ∫ x in halfSpace n a, e R x) atTop (𝓝 0) := by
  intro u e
  let D := halfSpace n a
  have hD : IsOpen D := isOpen_lt (continuous_id.inner continuous_const) continuous_const
  have hAnear : SmoothCoeffNear (closure D) A :=
    fun i j α β => ⟨univ, isOpen_univ, subset_univ _, (hA.2 i j α β).contDiffOn⟩
  have ha : SmoothCoeffNear (closure D) (adjoint A) := fun i j α β => hAnear j i β α
  have hu : SmoothNear (closure D) u := by
    obtain ⟨U, hU, hsub, hs⟩ := (hcalculus d m A hA n 0 a hn v hv.1).1
    refine ⟨U, hU, ?_, hs⟩
    exact (closure_minimal (show D ⊆ {x | inner ℝ x n ≤ a} from fun x hx => show inner ℝ x n ≤ a from le_of_lt (show inner ℝ x n < a from hx))
      (isClosed_le (continuous_id.inner continuous_const) continuous_const)).trans hsub
  let K := (d : ℝ) * L * (((d : ℝ) * m * m) * M) * (W * 2 ^ d) * ((d : ℝ) * m + 1)
  have hK : 0 ≤ K := by positivity
  have hcont : ∀ᶠ R in atTop, ContinuousOn (e R) D := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hηs : SmoothNear (closure D) (η R) :=
      ⟨univ, isOpen_univ, subset_univ _, (hη R hR).1.contDiffOn⟩
    apply ContinuousOn.mono _ subset_closure
    exact continuousOn_finsetSum _ fun i _ => (coordCont hηs i).mul
      (((fluxCont hAnear hu i).inner (smoothNearCont hw)).sub
        ((fluxCont ha hw i).inner (smoothNearCont hu)))
  have hsize : ∀ᶠ R in atTop, ∀ x ∈ D ∩ Metric.ball q (2 * R),
      ‖e R x‖ ≤ K * (‖u x‖ / R + ‖fderiv ℝ u x‖) / R ^ d := by
    filter_upwards [eventually_ge_atTop (max 1 (2 * (b + dist p q)))] with R hR x hx
    have hR1 := (le_max_left _ _).trans hR
    have hRpos : 0 < R := by linarith
    have hbR := (le_max_right _ _).trans hR
    by_cases hxin : x ∈ Metric.ball q R
    · have hzero := (hη R hR1).2.2 (show x ∈ Metric.ball q R ∪ (Metric.ball q (2 * R))ᶜ from Or.inl hxin)
      have h' : fderiv ℝ (η R) x = 0 := hzero
      simp [e, derivCoord, h', show 0 ≤ K * (‖u x‖ / R + ‖fderiv ℝ u x‖) / R ^ d by positivity]
    · have hxq : R ≤ dist x q := not_lt.mp hxin
      have hp : R / 2 ≤ dist p x := by linarith [dist_triangle x p q, dist_comm x p]
      have hb' : b ≤ dist p x := by linarith [dist_nonneg (x := p) (y := q)]
      obtain ⟨hwv, hwg⟩ := hfar x (subset_closure hx.1) hb'
      obtain ⟨hpv, hpg⟩ := shellBounds hd hRpos hp
      have hwv' : ‖w x‖ ≤ (W * 2 ^ d) * R / R ^ d :=
        hwv.trans ((mul_le_mul_of_nonneg_left hpv hW).trans_eq (by ring))
      have hwg' : ‖gradVec w x‖ ≤ (W * 2 ^ d) / R ^ d :=
        hwg.trans ((mul_le_mul_of_nonneg_left hpg hW).trans_eq (by ring))
      refine (cutoffBound hM hAb u w (η R) x).trans ?_
      have hK' : 0 ≤ ((d : ℝ) * m * m) * M := by positivity
      calc
        _ ≤ (d : ℝ) * (L / R) * (((d : ℝ) * m * m) * M) *
            ((((d : ℝ) * m) * ‖fderiv ℝ u x‖ * ((W * 2 ^ d) * R / R ^ d)) +
              ((W * 2 ^ d) / R ^ d) * ‖u x‖) := by
          gcongr
          · exact (hη R hR1).2.1 x
          · exact gradBound u x
        _ = ((d : ℝ) * L * (((d : ℝ) * m * m) * M) * (W * 2 ^ d)) *
            (‖u x‖ / R + ((d : ℝ) * m) * ‖fderiv ℝ u x‖) / R ^ d := by
          field_simp
          ring
        _ ≤ K * (‖u x‖ / R + ‖fderiv ℝ u x‖) / R ^ d := by
          dsimp [K]
          rw [mul_assoc ((d : ℝ) * L * (((d : ℝ) * m * m) * M) * (W * 2 ^ d))]
          gcongr
          rw [mul_add]
          apply add_le_add
          · exact le_mul_of_one_le_left (by positivity)
              (by linarith [show 0 ≤ (d : ℝ) * m by positivity])
          · exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hlim := liftLeafCutoffLimit hcalculus hslab hA hn hv a 0 q hq e hK hcont hsize
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  symm
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet inter_subset_left
  intro x hx
  have hx' : x ∈ (Metric.ball q (2 * R))ᶜ := fun h => hx.2 ⟨hx.1, h⟩
  have hz : fderiv ℝ (η R) x = 0 := (hη R hR).2.2 (Or.inr hx')
  simp [e, derivCoord, hz]

end BoundaryLayers.NeumannGradient
