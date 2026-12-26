/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Lift.PhysicalDuality.PhysicalDuality
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.Main
import BoundaryLayers.Proofs.Found.UnitBallWitnessAndSupportingCaps.Main
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The Dirichlet dual test on the inward half-space. AKMP L788–838,
SLN L15954–15961 and PROOF §§3.1, 7.2. -/

open Set Filter MeasureTheory
open scoped BigOperators ContDiff Topology
noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem entryBound {A : Coeff d m} {k : ℕ} {M : ℝ}
    (hA : SmoothCoefficients A) (hB : CoefficientBound k M A) :
    ∀ x i j α β, ‖A x i j α β‖ ≤ M := by
  intro x i j α β
  obtain ⟨y, hy, z, rfl⟩ := TorusCellRepresentative.proof d x
  rw [hA.1 y z]
  simpa only [norm_iteratedFDeriv_zero] using hB 0 (Nat.zero_le _) y hy i j α β

private theorem vectorBound {ι : Type*} [Fintype ι] (z : Vec ι) {B : ℝ}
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

private theorem derivCoordBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Point d → E) (i : Fin d) (x : Point d) :
    ‖derivCoord i u x‖ ≤ ‖fderiv ℝ u x‖ := by
  simpa [derivCoord, basis] using (ContinuousLinearMap.le_opNorm (fderiv ℝ u x) (basis i))

private theorem gradBound (u : Field d m) (x : Point d) :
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


private theorem negativePower {d : ℕ} {r : ℝ} (hr : 0 < r) :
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

private theorem smoothNearCont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Point d)} {f : Point d → E} (hf : SmoothNear S f) : ContinuousOn f S := by
  obtain ⟨U, _, hsub, h⟩ := hf
  exact h.continuousOn.mono hsub

private theorem coordCont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Point d)} {f : Point d → E} (hf : SmoothNear S f) (i : Fin d) :
    ContinuousOn (derivCoord i f) S := by
  obtain ⟨U, hU, hsub, h⟩ := hf
  exact (((h.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn).mono hsub

private theorem fluxCont {S : Set (Point d)} {A : Coeff d m} {u : Field d m}
    (hA : SmoothCoeffNear S A) (hu : SmoothNear S u) (i : Fin d) :
    ContinuousOn (flux A u i) S := by
  rw [← contDiffOn_zero (𝕜 := ℝ), contDiffOn_euclidean]
  intro α
  change ContDiffOn ℝ 0 (fun x => ∑ j, ∑ β, A x i j α β * derivCoord j u x β) S
  apply (contDiffOn_zero (𝕜 := ℝ)).2
  exact continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun β _ =>
    (smoothNearCont (hA i j α β)).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) β).comp_continuousOn (coordCont hu j))


private theorem dirichletCutoffLimit (hcalculus : LiftLeafCalculus.Stmt)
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


private theorem dirichletGreenBound (hd : 2 ≤ d) {n p : Point d} {a : ℝ}
    (hn : ‖n‖ = 1) (hp : p ∈ halfSpace n a)
    {A : Coeff d m} (hA : SmoothCoefficients A) {M : ℝ} (hM : 0 ≤ M)
    (hAb : ∀ x i j α β, ‖A x i j α β‖ ≤ M)
    (u w F : Field d m) {B W J : ℝ} (hB : 0 ≤ B) (hW : 0 ≤ W)
    (hu : SmoothNear (closure (halfSpace n a)) u)
    (hw : SmoothNear (closure (halfSpace n a)) w)
    (heU : EqOn (ellipticOp A u) 0 (halfSpace n a))
    (heW : EqOn (ellipticOp (adjoint A) w) F (halfSpace n a))
    (hw0 : EqOn w 0 (frontier (halfSpace n a)))
    (huB : ∀ x ∈ frontier (halfSpace n a), ‖u x‖ ≤ B)
    (hfar : ∀ x ∈ closure (halfSpace n a), (a - inner ℝ p n) / 2 ≤ dist p x →
      ‖gradVec w x‖ ≤ W * dist p x ^ (-(d : ℝ)))
    (hint : Integrable (fun x => (dist p x ^ d)⁻¹) (domainSurface (halfSpace n a)))
    (hbound : (∫ x, (dist p x ^ d)⁻¹ ∂domainSurface (halfSpace n a)) ≤ J / (a - inner ℝ p n))
    (η : Point d → ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηB : ∀ x, η x ∈ Icc 0 1) (hηF : ∀ x, F x ≠ 0 → η x = 1) :
    let D := halfSpace n a
    let e := fun x => ∑ i, derivCoord i η x *
      (inner ℝ (flux A u i x) (w x) - inner ℝ (flux (adjoint A) w i x) (u x))
    Integrable (fun x => inner ℝ (F x) (u x)) (volume.restrict D) ∧
      |∫ x in D, inner ℝ (F x) (u x)| ≤
        (d : ℝ) * (((d : ℝ) * m * m) * M) * W * B * (J / (a - inner ℝ p n)) +
          |∫ x in D, e x| := by
  intro D e
  let δ := a - inner ℝ p n
  have hδ : 0 < δ := sub_pos.mpr hp
  have hD : IsOpen D := isOpen_lt (continuous_id.inner continuous_const) continuous_const
  have hAnear : SmoothCoeffNear (closure D) A :=
    fun i j α β => ⟨univ, isOpen_univ, subset_univ _, (hA.2 i j α β).contDiffOn⟩
  have ha : SmoothCoeffNear (closure D) (adjoint A) := fun i j α β => hAnear j i β α
  obtain ⟨Ω, _⟩ := UnitBallDomain.proof d hd
  have hclass : InDomainClass Ω D (fun _ => n) :=
    Or.inr (Or.inl ⟨n, hn, a, rfl, fun _ _ => rfl⟩)
  let U := fun x => η x • u x
  have hUs : SmoothNear (closure D) U := by
    obtain ⟨V, hV, hsub, hs⟩ := hu
    exact ⟨V, hV, hsub, hη.contDiffOn.smul hs⟩
  have hUc : HasCompactSupport U := by
    apply hηc.mono
    intro x hx hzero
    exact hx (by change η x • u x = 0; rw [show η x = 0 from hzero, zero_smul])
  obtain ⟨_, hsource, hboundary, _⟩ :=
    DomainGreen.proof Ω D (fun _ => n) hd hclass (adjoint A) w U ha hw hUs (Or.inr (Or.inr hUc))
  have hsrcEq : (fun x => inner ℝ (ellipticOp (adjoint A) w x) (U x)) =ᵐ[volume.restrict D]
      (fun x => inner ℝ (F x) (u x)) := by
    filter_upwards [ae_restrict_mem (μ := volume) hD.measurableSet] with x hx
    rw [heW hx]
    by_cases hf : F x = 0
    · simp [hf]
    · simp [U, hηF x hf]
  refine ⟨hsource.congr hsrcEq, ?_⟩
  have hgreen := (liftHalfSpaceCutoffGreen hd n a hn A u w η hAnear hu hw hη hηc).2
  have hzeroU : (∫ x in D, inner ℝ (ellipticOp A u x) (η x • w x)) = 0 := by
    rw [← integral_zero (μ := volume.restrict D) (G := ℝ)]
    exact integral_congr_ae ((ae_restrict_mem hD.measurableSet).mono fun x hx => by simp [heU hx])
  have hzeroB : (∫ x, inner ℝ (conormal A n u x) (η x • w x) ∂domainSurface D) = 0 := by
    rw [← integral_zero (μ := domainSurface D) (G := ℝ)]
    exact integral_congr_ae ((ae_restrict_mem isClosed_frontier.measurableSet).mono
      fun x hx => by simp [hw0 hx])
  let K := (d : ℝ) * (((d : ℝ) * m * m) * M) * W * B
  have hK : 0 ≤ K := by positivity
  have hb : |∫ x, inner ℝ (conormal (adjoint A) n w x) (U x) ∂domainSurface D| ≤ K * (J / δ) := by
    have hmaj : ∀ᵐ x ∂domainSurface D,
        ‖inner ℝ (conormal (adjoint A) n w x) (U x)‖ ≤ K * (dist p x ^ d)⁻¹ := by
      filter_upwards [ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure (d - 1))
        (isClosed_frontier (s := D)).measurableSet] with x hx
      have hdist : δ ≤ dist p x := by
        change a - inner ℝ p n ≤ dist p x
        rw [← liftHalfSpacePoleDistance n p a hn hp]
        exact Metric.infDist_le_dist_of_mem hx
      have hdistpos : 0 < dist p x := hδ.trans_le hdist
      have hgrad := hfar x (frontier_subset_closure hx) (by linarith)
      rw [negativePower hdistpos] at hgrad
      have hUb : ‖U x‖ ≤ B := by
        rw [show U x = η x • u x by rfl, norm_smul, Real.norm_of_nonneg (hηB x).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hηB x).2).trans (huB x hx)
      have hcon := conormalBound hM (A := adjoint A) (fun y i j α β => hAb y j i β α) w hn x
      calc
        _ ≤ ‖conormal (adjoint A) n w x‖ * ‖U x‖ := by
          simpa only [Real.norm_eq_abs] using abs_real_inner_le_norm (conormal (adjoint A) n w x) (U x)
        _ ≤ ((d : ℝ) * (((d : ℝ) * m * m) * M) * (W * (dist p x ^ d)⁻¹)) * B := by
          apply mul_le_mul _ hUb (norm_nonneg _) (by positivity)
          exact hcon.trans (mul_le_mul_of_nonneg_left hgrad (by positivity))
        _ = _ := by dsimp [K]; ring
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hint.const_mul K) hmaj).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hbound hK
  change (∫ x in D, e x) = _ at hgreen
  rw [hzeroU, hzeroB, add_zero, zero_sub, integral_congr_ae hsrcEq] at hgreen
  have hEq : (∫ x in D, inner ℝ (F x) (u x)) =
      -(∫ x in D, e x) - (∫ x, inner ℝ (conormal (adjoint A) n w x) (U x) ∂domainSurface D) := by
    change (∫ x in D, e x) = -((∫ x in D, inner ℝ (F x) (u x)) +
      (∫ x, inner ℝ (conormal (adjoint A) n w x) (U x) ∂domainSurface D)) at hgreen
    linarith
  rw [hEq]
  exact (abs_sub _ _).trans (by rw [abs_neg, add_comm]; exact add_le_add hb le_rfl)


/-- The bound uses the Dirichlet volume adjoint on each physical half-space.
The auxiliary growth constants disappear in the limit at infinity.
AKMP L788–838, PROOF §§3.1–3.2 and 7.2. -/
public theorem LiftDirichletValue.of_inputs (hcalculus : LiftLeafCalculus.Stmt)
    (hslab : LiftGradSlab.Stmt) (hdual : LipDirichletOffSource.Stmt) : LiftDirichletValue.Stmt := by
  classical
  intro d hd m ell M hell hM
  obtain ⟨H, hH, hdual⟩ := liftHalfSpaceDirichletAdjoint hdual d hd m hell hM
  obtain ⟨J, hJ, hsurf⟩ := liftHalfSpaceSurfaceEnvelope d hd
  obtain ⟨L, hL, hcut⟩ := liftRadialCutoffs d
  let K := (d : ℝ) * (((d : ℝ) * m * m) * M) * H * J
  have hK : 0 ≤ K := by positivity
  refine ⟨1 + K, by positivity, ?_⟩
  intro A hA hAs hAb n hn g v B hv hg θ t ht
  have hB : 0 ≤ B := (norm_nonneg _).trans (hg θ)
  rcases ht.eq_or_lt with ht0 | ht
  · rw [← ht0, hv.2.2]
    exact (hg θ).trans (by nlinarith [mul_nonneg hK hB])
  let a := inner ℝ θ n
  let p := θ - t • n
  let D := halfSpace n a
  let u := liftLeaf n a 0 v
  have hpdepth : inner ℝ p n = a - t := by
    change inner ℝ (θ - t • n) n = inner ℝ θ n - t
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
  have hdepth : a - inner ℝ p n = t := by rw [hpdepth, sub_sub_cancel]
  have hp : p ∈ D := by change inner ℝ p n < a; rw [hpdepth]; linarith
  have hpθ : dist p θ = t := by
    rw [dist_eq_norm, show p - θ = -(t • n) by dsimp [p]; abel,
      norm_neg, norm_smul, hn, mul_one, Real.norm_of_nonneg ht.le]
  have huval : u p = v (θ, t) := by
    change v (p + (a - inner ℝ p n) • n + 0, a - inner ℝ p n) = _
    rw [hdepth]
    simp [p]
  have hD : IsOpen D := isOpen_lt (continuous_id.inner continuous_const) continuous_const
  have hclosed : closure D ⊆ {x | inner ℝ x n ≤ a} :=
    closure_minimal (fun x hx => show inner ℝ x n ≤ a from le_of_lt (show inner ℝ x n < a from hx))
      (isClosed_le (continuous_id.inner continuous_const) continuous_const)
  have hcalc := hcalculus d m A hAs n 0 a hn v hv.1.1
  have hu : SmoothNear (closure D) u := by
    obtain ⟨U, hU, hs, h⟩ := hcalc.1
    exact ⟨U, hU, hclosed.trans hs, h⟩
  have huc : ContinuousAt u p := by
    obtain ⟨U, hU, hs, h⟩ := hu
    exact (h.contDiffAt (hU.mem_nhds (hs (subset_closure hp)))).continuousAt
  have heU : EqOn (ellipticOp A u) 0 D := by
    intro x hx
    have he := hcalc.2.2.2.1 x hx
    change ellipticOp (fun y => A (y + 0)) u x =
      -(∑ i, liftDeriv n i (liftFlux A n v i)
        (x + (a - inner ℝ x n) • n + 0, a - inner ℝ x n)) at he
    rw [hv.2.1 _ _ (sub_pos.mpr hx), neg_zero] at he
    change ellipticOp A u x = 0
    simpa only [add_zero] using he
  have huB : ∀ x ∈ frontier D, ‖u x‖ ≤ B := by
    intro x hx
    have hx' : inner ℝ x n = a :=
      frontier_lt_subset_eq (continuous_id.inner continuous_const) continuous_const hx
    have he := (hcalc.2.2.2.2.1 x hx').1
    change u x = v (x + 0, 0) at he
    rw [he, hv.2.2]
    exact hg _
  have hAb' := entryBound hAs hAb
  obtain ⟨hint, hbound⟩ := hsurf n a p hn hp
  have hηexists (R : ℝ) : ∃ η : Point d → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      (∀ x, η x ∈ Icc 0 1 ∧ ‖fderiv ℝ η x‖ ≤ L / max 1 R) ∧
      EqOn η 1 (Metric.closedBall θ (max 1 R)) ∧
      EqOn (fun x => fderiv ℝ η x) 0
        (Metric.ball θ (max 1 R) ∪ (Metric.ball θ (2 * max 1 R))ᶜ) :=
    hcut θ (max 1 R) (lt_of_lt_of_le one_pos (le_max_left _ _))
  choose η hηs hηc hηb hηone hηzero using hηexists
  rw [← huval]
  refine (liftPointBoundOfTesting hD hp huc (show 0 < t / 4 by positivity)
    (mul_nonneg hK hB) ?_).trans ?_
  · intro F hFs hFc hFsupport
    have hF : EnergyTest .dirichlet (Metric.ball p ((a - inner ℝ p n) / 4)) F := by
      rw [hdepth]
      exact ⟨hFs, hFc, fun _ => hFsupport⟩
    obtain ⟨w, hw, heW, hw0, hFint, hfar⟩ := hdual A hA hAs hAb n p a hn hp F hF
    let N := normLp 1 (volume.restrict D) F
    have hN : 0 ≤ N := lpNorm_nonneg
    have hnorm : N = ∫ x in D, ‖F x‖ := by
      change lpNorm F (exponent 1) (volume.restrict D) = _
      rw [show exponent 1 = 1 by simp [exponent], lpNorm_one_eq_integral_norm hFint.aestronglyMeasurable]
    let W := H * (a - inner ℝ p n) * N
    have hW : 0 ≤ W := by dsimp only [W]; rw [hdepth]; positivity
    have hfar' : ∀ x ∈ closure D, (a - inner ℝ p n) / 2 ≤ dist p x →
        ‖w x‖ ≤ W * dist p x ^ (1 - (d : ℝ)) ∧
        ‖gradVec w x‖ ≤ W * dist p x ^ (-(d : ℝ)) := by
      intro x hx hr
      obtain ⟨h1, h2⟩ := hfar x hx hr
      exact ⟨h1.trans_eq (by dsimp [W, N]; ring), h2.trans_eq (by dsimp [W, N]; ring)⟩
    let e := fun R x => ∑ i, derivCoord i (η R) x *
      (inner ℝ (flux A u i x) (w x) - inner ℝ (flux (adjoint A) w i x) (u x))
    have hlim : Tendsto (fun R : ℝ => ∫ x in D, e R x) atTop (𝓝 0) := by
      apply dirichletCutoffLimit hcalculus hslab hd hAs hM hAb' hn hv.1 a p θ rfl w hw
        (by rw [hdepth]; positivity) hW hfar' η hL
      intro R hR
      refine ⟨hηs R, fun x => ?_, ?_⟩
      · simpa only [max_eq_right hR] using (hηb R x).2
      · simpa only [max_eq_right hR] using hηzero R
    have hpoint (R : ℝ) (hR : 1 + 2 * t ≤ R) :
        Integrable (fun x => inner ℝ (F x) (u x)) (volume.restrict D) ∧
          |∫ x in D, inner ℝ (F x) (u x)| ≤ K * B * N + |∫ x in D, e R x| := by
      have hR1 : 1 ≤ R := by linarith
      have hηF (x : Point d) (hx : F x ≠ 0) : η R x = 1 := by
        have hx' := hFsupport (subset_tsupport F hx)
        have hx'' : dist x p < t / 4 := hx'
        have hxball : x ∈ Metric.closedBall θ (max 1 R) := by
          change dist x θ ≤ max 1 R
          rw [max_eq_right hR1]
          linarith [dist_triangle x p θ]
        exact hηone R hxball
      have hb := dirichletGreenBound hd hn hp hAs hM hAb' u w F hB hW hu hw heU heW
        hw0 huB (fun x hx hr => (hfar' x hx hr).2) hint hbound
        (η R) (hηs R) (hηc R) (fun x => (hηb R x).1) hηF
      refine ⟨hb.1, hb.2.trans_eq ?_⟩
      change (d : ℝ) * (((d : ℝ) * m * m) * M) * W * B *
          (J / (a - inner ℝ p n)) + |∫ x in D, e R x| = _
      dsimp [K, W]
      rw [hdepth]
      field_simp
    refine ⟨(hpoint _ le_rfl).1, ?_⟩
    rw [← hnorm]
    have hlim' : Tendsto (fun R : ℝ => K * B * N + |∫ x in D, e R x|) atTop (𝓝 (K * B * N)) := by
      simpa only [abs_zero, add_zero] using (tendsto_const_nhds (x := K * B * N)).add hlim.abs
    exact ge_of_tendsto hlim' ((eventually_ge_atTop (1 + 2 * t)).mono fun R hR => (hpoint R hR).2)
  · nlinarith

/-- Combine the value estimate with the all-scale interior Lipschitz estimate
and the depth-one projected energy bound. SLN L9834–9856, PROOF §7.2. -/
public theorem LiftDirichletGradient.of_inputs
    (hcalculus : LiftLeafCalculus.Stmt) (hslab : LiftGradSlab.Stmt)
    (hdual : LipDirichletOffSource.Stmt) (hlip : LipPatchLipschitz.Stmt)
    (henergy : LiftHomogeneousEnergy.Stmt) : LiftDirichletGradient.Stmt :=
  liftDirichletGradientFromValue (LiftDirichletValue.of_inputs hcalculus hslab hdual)
    hlip hcalculus hslab henergy

end BoundaryLayers
