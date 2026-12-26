/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.Estimates
public import BoundaryLayers.Statements.Found.FlatRegularity
public import BoundaryLayers.Statements.Found.Shared
import BoundaryLayers.Proofs.Found.SmoothAndCompactEnergyDensity.Main
import BoundaryLayers.Proofs.Found.EnergyCutoffAndQuotientBounds.Main
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.Main
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Metric Set MeasureTheory Filter Function
open scoped BigOperators ContDiff ENNReal NNReal Topology

/-! Weak equation and flat Hessian estimate for PROOF §1.3. The tangential
quotient step is used in SZ16 L956–962. -/

noncomputable section

namespace BoundaryLayers.ScaledHessian

variable {d m : ℕ}

public theorem smoothNear_mono {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {S T : Set (Point d)} {v : Point d → F}
    (h : SmoothNear T v) (hST : S ⊆ T) : SmoothNear S v := by
  obtain ⟨U, hU, hTU, hv⟩ := h
  exact ⟨U, hU, hST.trans hTU, hv⟩

public theorem exponent_two : exponent 2 = 2 := by norm_num [exponent]

public theorem flat_open {q : ℕ} (flat : Bool) : IsOpen (flatRegion q flat) := by
  cases flat
  · exact isOpen_lt continuous_const (PiLp.continuous_apply 2 _ (Fin.last q))
  · exact isOpen_univ

public theorem smooth_flat_weak {q : ℕ} (Ω : Domain (q + 1)) (hd : 2 ≤ q + 1)
    (flat : Bool) (R : ℝ) (hR : 0 < R) (u : Field (q + 1) m) (hu : ContDiff ℝ ∞ u) :
    HasWeakGradientOn (flatRegion q flat ∩ ball 0 R) u (gradVec u) := by
  let n : Point (q + 1) := -basis (Fin.last q)
  have hclass : InDomainClass Ω (flatRegion q flat) (fun _ => n) := by
    cases flat
    · refine Or.inr (Or.inl ⟨n, by simp [n, basis], 0, ?_, fun _ _ => rfl⟩)
      ext x
      change 0 < x (Fin.last q) ↔ inner ℝ x n < 0
      simp [n, basis, EuclideanSpace.inner_single_right]
    · exact Or.inr (Or.inr rfl)
  exact (SmoothLocalEnergy.proof Ω _ _ hd hclass .conormal u
    ⟨univ, isOpen_univ, subset_univ _, hu.contDiffOn⟩ (by simp) 0 R hR).1

public theorem rowCLM_eq (i : Fin d) : ∃ L : Vec (Fin d × Fin m) →L[ℝ] Value m,
    ∀ V : FluxField d m, fluxRow V i = L ∘ V := by
  let L : Vec (Fin d × Fin m) →L[ℝ] Value m :=
    { toFun := fun w => vec fun α => w (i, α)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
      cont := (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun α => PiLp.continuous_apply 2 _ (i, α)) }
  exact ⟨L, fun _ => rfl⟩

private theorem weak_grad_unique {S : Set (Point d)} (hS : IsOpen S)
    {u : Field d m} {V W : FluxField d m}
    (hv : HasWeakGradientOn S u V) (hw : HasWeakGradientOn S u W) :
    V =ᵐ[volume.restrict S] W := by
  have ha (i : Fin d) : fluxRow V i =ᵐ[volume.restrict S] fluxRow W i := by
    obtain ⟨L, hL⟩ := rowCLM_eq (m := m) i
    have hV : MemLp (fluxRow V i) 2 (volume.restrict S) := hL V ▸ L.comp_memLp' hv.2.1
    have hW : MemLp (fluxRow W i) 2 (volume.restrict S) := hL W ▸ L.comp_memLp' hw.2.1
    have hl (f : Field d m) (hf : MemLp f 2 (volume.restrict S)) : LocallyIntegrableOn f S volume :=
      locallyIntegrableOn_of_locallyIntegrable_restrict (hf.locallyIntegrable (by norm_num))
    rw [← sub_ae_eq_zero]
    apply (ae_restrict_iff' hS.measurableSet).mpr
    apply hS.ae_eq_zero_of_integral_contDiff_smul_eq_zero ((hl _ hV).sub (hl _ hW))
    intro a has hac haS
    let p : Field d m → Prop := fun φ => EnergyTest .dirichlet S φ
    have ht (b : Value m) : p (fun x => a x • b) := by
      have hsub : tsupport (fun x => a x • b) ⊆ tsupport a :=
        closure_minimal (fun x hx => subset_tsupport _ fun hz => hx (by simp [hz]))
          (isClosed_tsupport _)
      exact ⟨has.smul contDiff_const, hac.of_isClosed_subset (isClosed_tsupport _) hsub,
        fun _ => hsub.trans haS⟩
    have haseq (Z : Field d m) (hZ : MemLp Z 2 (volume.restrict S)) :
        Integrable (fun x => a x • Z x) := by
      have hai : MemLp a 2 (volume.restrict S) :=
        (has.continuous.memLp_of_hasCompactSupport hac).mono_measure Measure.restrict_le_self
      have hprod : Integrable (fun x => a x • Z x) (volume.restrict S) := memLp_one_iff_integrable.mp (hai.smul (r := 1) hZ)
      have hprod' := (integrable_indicator_iff hS.measurableSet).2 hprod
      exact hprod'.congr (ae_of_all _ fun x => by
        by_cases hx : x ∈ S
        · simp [hx]
        · simp [hx, image_eq_zero_of_notMem_tsupport (fun hy => hx (haS hy))])
    have h1 := haseq _ hV
    have h2 := haseq _ hW
    have hz : ∫ x, a x • (fluxRow V i - fluxRow W i) x =
        (∫ x, a x • fluxRow V i x) - ∫ x, a x • fluxRow W i x := by
      simp_rw [Pi.sub_apply, smul_sub, integral_sub h1 h2]
    rw [hz, sub_eq_zero]
    apply ext_inner_right ℝ
    intro b
    have ei (Z : Field d m) (h : Integrable (fun x => a x • Z x)) :
        inner ℝ (∫ x, a x • Z x) b = ∫ x in S, inner ℝ (Z x) (a x • b) := by
      let B : Value m →L[ℝ] ℝ := (innerSL ℝ b)
      have hB (x : Value m) : B x = inner ℝ x b := real_inner_comm x b
      rw [← hB, ← B.integral_comp_comm h]
      have heq : (fun x => B (a x • Z x)) =
          S.indicator (fun x => inner ℝ (Z x) (a x • b)) := by
        funext x
        by_cases hx : x ∈ S
        · simp [hx, hB, real_inner_smul_left, real_inner_smul_right]
        · simp [hx, image_eq_zero_of_notMem_tsupport (fun hy => hx (haS hy))]
      rw [heq, integral_indicator hS.measurableSet]
    rw [ei _ h1, ei _ h2]
    exact neg_injective ((hv.2.2 i _ (ht b)).2.2.symm.trans (hw.2.2 i _ (ht b)).2.2)
  filter_upwards [ae_all_iff.2 ha] with x hx
  ext ⟨i, α⟩
  exact congrArg (fun v : Value m => v α) (hx i)

private theorem norm_hessian_row_sum (u : Field d m) (x : Point d)
    (hu : ContDiff ℝ ∞ u) :
    ‖hessian u x‖ ≤ (d : ℝ) ^ 2 *
      ∑ i, ‖gradVec (fluxRow (gradVec u) i) x‖ := by
  let A := hessian u x
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have hb (i : Fin d) : e i = basis i := EuclideanSpace.basisFun_apply (Fin d) ℝ i
  have hs (v : Point d) : ∑ i, v i • basis i = v := by
    have h (j : Fin d) : e.repr v j = v j := rfl
    simpa only [hb, h] using e.sum_repr v
  have hval (i j : Fin d) :
      A ![basis j, basis i] = fluxRow (gradVec (fluxRow (gradVec u) i)) j x := by
    let L : (Point d →L[ℝ] Value m) →L[ℝ] Value m := ContinuousLinearMap.apply ℝ _ (basis i)
    have heq : fluxRow (gradVec u) i = L ∘ fderiv ℝ u := by
      funext x
      apply WithLp.ofLp_injective 2
      rfl
    change iteratedFDeriv ℝ 2 u x ![basis j, basis i] = _
    rw [iteratedFDeriv_two_apply]
    change fderiv ℝ (fderiv ℝ u) x (basis j) (basis i) = _
    change _ = derivCoord j (fluxRow (gradVec u) i) x
    rw [derivCoord, heq, (L.hasFDerivAt.comp x
      ((hu.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiable (by simp) x).hasFDerivAt).fderiv]
    rfl
  have hrow (W : FluxField d m) (j : Fin d) : ‖fluxRow W j x‖ ≤ ‖W x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [EuclideanSpace.real_norm_sq_eq, fluxRow, vec, Fintype.sum_prod_type]
    exact Finset.single_le_sum (f := fun i : Fin d => ∑ α : Fin m, (W x (i, α)) ^ 2)
      (fun i _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.mem_univ j)
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  have hv (k : Fin 2) (i : Fin d) : |v k i| ≤ ‖v k‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (v k) i
  have he (a b : Point d) :
      A ![a, b] = ∑ j, ∑ i, (a j * b i) • A ![basis j, basis i] := by
    have e₀ : ![a, b] = Function.update ![0, b] 0 (∑ j, a j • basis j) := by
      rw [hs]
      ext k
      fin_cases k <;> simp
    change A.toMultilinearMap ![a, b] = ∑ j, ∑ i, (a j * b i) •
      A.toMultilinearMap ![basis j, basis i]
    conv_lhs => rw [e₀, A.map_update_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [A.toMultilinearMap.map_update_smul]
    have e₁ : Function.update ![0, b] 0 (basis j) =
        Function.update ![basis j, 0] 1 (∑ i, b i • basis i) := by
      rw [hs]
      ext k
      fin_cases k <;> simp
    rw [e₁, A.map_update_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [A.toMultilinearMap.map_update_smul, smul_smul]
    congr 2
    ext k
    fin_cases k <;> simp
  rw [show v = ![v 0, v 1] from by ext k; fin_cases k <;> rfl, he]
  calc
    _ ≤ ∑ j, ∑ i, |v 0 j| * |v 1 i| * ‖A ![basis j, basis i]‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      simpa only [norm_smul, norm_mul, Real.norm_eq_abs] using
        (norm_sum_le Finset.univ fun i => (v 0 j * v 1 i) • A ![basis j, basis i])
    _ ≤ ∑ _j : Fin d, ∑ _i : Fin d, (‖v 0‖ * ‖v 1‖) *
        ∑ i, ‖gradVec (fluxRow (gradVec u) i) x‖ := by
      apply Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
      apply mul_le_mul (mul_le_mul (hv 0 j) (hv 1 i) (abs_nonneg _) (norm_nonneg _))
      · exact (hval i j ▸ hrow _ j).trans
          (Finset.single_le_sum (f := fun k => ‖gradVec (fluxRow (gradVec u) k) x‖)
            (fun _ _ => norm_nonneg _) (Finset.mem_univ i))
      · exact norm_nonneg _
      · positivity
    _ = _ := by simp [Fin.prod_univ_two]; ring

public theorem row_smooth (i : Fin d) {W : FluxField d m} (hW : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ (fluxRow W i) := by
  obtain ⟨L, hL⟩ := rowCLM_eq (m := m) i
  rw [hL]
  exact L.contDiff.comp hW

public theorem grad_smooth {u : Field d m} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (gradVec u) := by
  apply contDiff_euclidean.mpr
  intro i
  exact (contDiff_euclidean.mp ((hu.fderiv_right (by simp)).clm_apply contDiff_const)) i.2

public theorem normLp_restrict_mono {F : Type*} [NormedAddCommGroup F] {S T : Set (Point d)}
    (hST : S ⊆ T) {v : Point d → F} (hv : MemLp v 2 (volume.restrict T)) :
    normLp 2 (volume.restrict S) v ≤ normLp 2 (volume.restrict T) v := by
  simp only [normLp, exponent_two, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hv.eLpNorm_ne_top (eLpNorm_mono_measure _
    (Measure.restrict_mono hST le_rfl))

public theorem continuous_memLp_ball {F : Type*} [NormedAddCommGroup F]
    {S : Set (Point d)} (hS : MeasurableSet S) {b : Point d} {R : ℝ} (h : S ⊆ closedBall b R)
    {v : Point d → F} (hv : ContinuousOn v (closedBall b R)) :
    MemLp v 2 (volume.restrict S) := by
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by simpa using (measure_mono h).trans_lt ((isCompact_closedBall b R).measure_lt_top
      (μ := (volume : Measure (Point d))))⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBall b R).exists_bound_of_continuousOn hv
  exact MemLp.of_bound ((hv.mono h).aestronglyMeasurable hS) C
    ((ae_restrict_mem hS).mono fun x hx => hC x (h hx))

private theorem normLp_mul_sum {ι F F' : Type*} [Fintype ι]
    [NormedAddCommGroup F] [NormedAddCommGroup F'] {μ : Measure (Point d)}
    {v : Point d → F} {W : ι → Point d → F'} {C : ℝ}
    (hC : 0 ≤ C) (hv : MemLp v 2 μ) (hW : ∀ i, MemLp (W i) 2 μ)
    (hb : ∀ᵐ x ∂μ, ‖v x‖ ≤ C * ∑ i, ‖W i x‖) :
    normLp 2 μ v ≤ C * ∑ i, normLp 2 μ (W i) := by
  let N : ι → Point d → ℝ := fun i x => ‖W i x‖
  have hN (i : ι) : MemLp (N i) 2 μ := (hW i).norm
  have hs : MemLp (∑ i, N i) 2 μ := by
    rw [show (∑ i, N i) = (fun x => ∑ i, N i x) by funext x; simp only [Finset.sum_apply]]
    exact memLp_finsetSum _ fun i _ => hN i
  have hsm := hs.const_smul C
  have hc : normLp 2 μ v ≤ normLp 2 μ (C • ∑ i, N i) := by
    simp only [normLp, exponent_two, ← toReal_eLpNorm]
    apply ENNReal.toReal_mono hsm.eLpNorm_ne_top
    apply eLpNorm_mono_ae hv.aestronglyMeasurable
    · filter_upwards [hb] with x hx
      simpa [N, Finset.sum_apply, Pi.smul_apply, norm_mul, Real.norm_eq_abs, abs_of_nonneg hC,
        abs_of_nonneg (Finset.sum_nonneg (fun i _ => norm_nonneg (W i x)))] using hx
  refine hc.trans ?_
  simp only [normLp, exponent_two, lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg hC]
  apply mul_le_mul_of_nonneg_left _ hC
  simpa [N, lpNorm_norm, fun i => (hW i).aestronglyMeasurable] using
    (lpNorm_sum_le (s := Finset.univ) (f := N) (fun i _ => hN i) (by norm_num : (1 : ℝ≥0∞) ≤ 2))

public theorem normalized_hessian {q : ℕ} (Ω : Domain (q + 1)) (hd : 2 ≤ q + 1)
    (hnormal : FlatNormalRecovery.Stmt) (flat : Bool) (ell M : ℝ)
    (hell : 0 < ell) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (bc : BoundaryCondition) (A : Coeff (q + 1) m)
      (f u : Field (q + 1) m) (G : FluxField (q + 1) m),
      let H := flatRegion q flat
      let S := H ∩ ball 0 2
      let T := H ∩ ball 0 1
      let μ := volume.restrict S
      Elliptic ell A → SmoothCoeffNear (closure H ∩ ball 0 2) A →
      ScaledCoeffBound 1 1 S M A → ContDiff ℝ ∞ u → ContDiff ℝ ∞ G →
      MemLp f 2 μ → PatchWeakEquation bc H 0 2 A f G u (gradVec u) →
      PatchWeakEquation bc H 0 1 A f G u (gradVec u) →
      LpBound 2 (volume.restrict T) (hessian u) (C *
        (normLp 2 μ f + normLp 2 μ G + normLp 2 μ (gradVec u) +
          ∑ i, normLp 2 μ (gradVec (fluxRow G i)))) := by
  obtain ⟨Ct, hCt, ht⟩ := FlatTangentialDerivative.proof (q := q) (m := m) flat 2 1 ell M
    (by norm_num) (by norm_num) hell hM
  obtain ⟨Cn, hCn, hn⟩ := hnormal (q := q) (m := m) 1 ell M (by norm_num) hell hM
  let n : ℝ := q + 1
  let B : ℝ := Ct + Cn * (1 + n * Ct)
  refine ⟨n ^ 3 * B, by positivity, ?_⟩
  dsimp only
  intro bc A f u G hEll hAs hAb hu hGs hf hP hP₁
  let H := flatRegion q flat
  let S := H ∩ ball 0 2
  let T := H ∩ ball 0 1
  let μ := volume.restrict S
  let ν := volume.restrict T
  let W := gradVec u
  let DG := fun i => gradVec (fluxRow G i)
  let DW := fun i => gradVec (fluxRow W i)
  let E := normLp 2 μ f + normLp 2 μ G + normLp 2 μ W + ∑ i, normLp 2 μ (DG i)
  have hE : 0 ≤ E :=
    add_nonneg (add_nonneg (add_nonneg lpNorm_nonneg lpNorm_nonneg) lpNorm_nonneg)
      (Finset.sum_nonneg fun _ _ => lpNorm_nonneg)
  have hS : MeasurableSet S := ((flat_open flat).inter isOpen_ball).measurableSet
  have hT : IsOpen T := (flat_open flat).inter isOpen_ball
  have hTS : T ⊆ S := inter_subset_inter_right _ (ball_subset_ball (by norm_num))
  have hG : MemLp G 2 μ :=
    continuous_memLp_ball hS (inter_subset_right.trans ball_subset_closedBall)
      hGs.continuous.continuousOn
  have hDG (i : Fin (q + 1)) := smooth_flat_weak Ω hd flat 2 (by norm_num)
    (fluxRow G i) (row_smooth i hGs)
  have hDG' (i : Fin (q + 1)) := smooth_flat_weak Ω hd flat 1 (by norm_num)
    (fluxRow G i) (row_smooth i hGs)
  have hDW (i : Fin (q + 1)) := smooth_flat_weak Ω hd flat 1 (by norm_num)
    (fluxRow W i) (row_smooth i (grad_smooth hu))
  have ht' (i : Fin (q + 1)) (hi : FlatShift q flat i) : normLp 2 ν (DW i) ≤ Ct * E := by
    obtain ⟨V, hV, _, hb⟩ := ht bc A f u G W DG hEll hAs hAb hf hG hDG hP i hi
    have he := weak_grad_unique hT (hDW i) hV
    rw [normLp, ← toReal_eLpNorm, eLpNorm_congr_ae he, toReal_eLpNorm]
    exact hb
  have hrow (i : Fin (q + 1)) : normLp 2 ν (DW i) ≤ B * E := by
    by_cases hi : FlatShift q flat i
    · exact (ht' i hi).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hE)
    · have hflat : flat = false := by cases flat <;> simp_all [FlatShift]
      have hi' : i = Fin.last q := by simpa [FlatShift, hflat] using hi
      subst i
      subst flat
      have hA₁ : ScaledCoeffBound 1 1 T M A :=
        fun i j α β k hk x hx => hAb i j α β k hk x (hTS hx)
      have hAs₁ := fun i j α β => smoothNear_mono (hAs i j α β)
        (inter_subset_inter_right _ (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2)))
      obtain ⟨Z, hZ, hb⟩ := hn bc A f u G W DG DW hEll hAs₁ hA₁
        (hf.mono_measure (Measure.restrict_mono hTS le_rfl)) hDG' hP₁
        (fun i _ => hDW i)
      have he := weak_grad_unique hT (hDW (Fin.last q)) hZ
      have hb' : normLp 2 ν (DW (Fin.last q)) ≤ Cn *
          (normLp 2 ν f + normLp 2 ν W + ∑ i, normLp 2 ν (DG i) +
            ∑ i ∈ Finset.univ.erase (Fin.last q), normLp 2 ν (DW i)) := by
        rw [normLp, ← toReal_eLpNorm, eLpNorm_congr_ae he, toReal_eLpNorm]
        exact hb
      refine hb'.trans ?_
      have hsum₁ : ∑ i, normLp 2 ν (DG i) ≤ ∑ i, normLp 2 μ (DG i) :=
        Finset.sum_le_sum fun i _ => normLp_restrict_mono hTS (hDG i).2.1
      have hsum₂ : (∑ i ∈ Finset.univ.erase (Fin.last q), normLp 2 ν (DW i)) ≤ n * (Ct * E) := by
        calc
          _ ≤ ∑ _i ∈ Finset.univ.erase (Fin.last q), (Ct : ℝ) * E :=
            Finset.sum_le_sum fun i hi => ht' i (Or.inr (Finset.ne_of_mem_erase hi))
          _ ≤ _ := by
            rw [Finset.sum_const, nsmul_eq_mul]
            apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) hE)
            have hc : (Finset.univ.erase (Fin.last q)).card ≤ q + 1 :=
              (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
            dsimp [n]
            exact_mod_cast hc
      have hf' := normLp_restrict_mono hTS hf
      have hW' := normLp_restrict_mono hTS hP.1.2.1
      have hg₀ : 0 ≤ normLp 2 μ G := lpNorm_nonneg
      have hE' : normLp 2 ν f + normLp 2 ν W + ∑ i, normLp 2 ν (DG i) +
          ∑ i ∈ Finset.univ.erase (Fin.last q), normLp 2 ν (DW i) ≤ E + n * (Ct * E) := by
        unfold E
        linarith
      refine (mul_le_mul_of_nonneg_left hE' (by positivity : 0 ≤ (Cn : ℝ))).trans ?_
      rw [show (Cn : ℝ) * (E + n * ((Ct : ℝ) * E)) = Cn * (1 + n * Ct) * E by ring]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hE
  have hh : MemLp (hessian u) 2 ν := continuous_memLp_ball hT.measurableSet
    (inter_subset_right.trans ball_subset_closedBall) (hu.continuous_iteratedFDeriv (by simp)).continuousOn
  refine ⟨exponent_two.symm ▸ hh, ?_⟩
  have hb := normLp_mul_sum (C := n ^ 2) (by positivity) hh (fun i => (hDW i).2.1)
    (ae_of_all _ fun x => by simpa [n, DW, W] using norm_hessian_row_sum u x hu)
  refine hb.trans ?_
  calc
    _ ≤ n ^ 2 * ∑ _i : Fin (q + 1), B * E :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hrow i) (sq_nonneg n)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul];
                push_cast; unfold n; ring

private theorem test_grad_zero {φ : Field d m} {x : Point d} (hx : x ∉ tsupport φ) :
    gradVec φ x = 0 := by
  ext i
  simp [gradVec, vec, derivCoord, fderiv_of_notMem_tsupport ℝ hx]

private theorem weak_restrict {S T : Set (Point d)} (hT : MeasurableSet T) (hST : S ⊆ T)
    {u : Field d m} {W : FluxField d m} (h : HasWeakGradientOn T u W) :
    HasWeakGradientOn S u W := by
  have hμ := Measure.restrict_mono_set (volume : Measure (Point d)) hST
  refine ⟨h.1.mono_measure hμ, h.2.1.mono_measure hμ, fun i φ hφ => ?_⟩
  obtain ⟨hL, hR, heq⟩ := h.2.2 i φ ⟨hφ.1, hφ.2.1, fun hb => (hφ.2.2 hb).trans hST⟩
  refine ⟨hL.mono_measure hμ, hR.mono_measure hμ, ?_⟩
  rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hT hST
      (f := fun x => inner ℝ (u x) (derivCoord i φ x)),
    ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hT hST
      (f := fun x => inner ℝ (fluxRow W i x) (φ x))]
  · exact heq
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun hm => hx.2 (hφ.2.2 rfl hm)), inner_zero_right]
  · intro x hx
    simp [derivCoord, fderiv_of_notMem_tsupport ℝ (fun hm => hx.2 (hφ.2.2 rfl hm))]

public theorem patch_restrict {bc : BoundaryCondition} {D : Set (Point d)} (hD : MeasurableSet D)
    {R s : ℝ} (hsR : s ≤ R) {A : Coeff d m} {f u : Field d m} {G W : FluxField d m}
    (h : PatchWeakEquation bc D 0 R A f G u W) : PatchWeakEquation bc D 0 s A f G u W := by
  have hb := ball_subset_ball (x := (0 : Point d)) hsR
  have hST := inter_subset_inter_right D hb
  have hT : MeasurableSet (D ∩ ball 0 R) := hD.inter measurableSet_ball
  refine ⟨weak_restrict hT hST h.1, fun hc => weak_restrict measurableSet_ball hb (h.2.1 hc),
    fun φ hφ hφs => ?_⟩
  obtain ⟨h₁, h₂, h₃, he⟩ := h.2.2 φ hφ (hφs.trans hb)
  have hz (x : Point d) (hx : x ∈ (D ∩ ball 0 R) \ (D ∩ ball 0 s)) :
      x ∉ tsupport φ := fun hp => hx.2 ⟨hx.1.1, hφs hp⟩
  unfold volumeLoad gradientPair at he
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hT hST (fun x hx => by
        rw [test_grad_zero (hz x hx), inner_zero_right]),
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hT hST (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (hz x hx), inner_zero_right]),
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hT hST (fun x hx => by
        rw [test_grad_zero (hz x hx), inner_zero_right])] at he
  have hμ := Measure.restrict_mono_set (volume : Measure (Point d)) hST
  exact ⟨h₁.mono_measure hμ, h₂.mono_measure hμ, h₃.mono_measure hμ, he⟩

private theorem smooth_cutoff_compact {K U : Set (Point d)} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ η : Point d → ℝ, ContDiff ℝ ∞ η ∧ tsupport η ⊆ U ∧
      ∀ x ∈ K, η =ᶠ[𝓝 x] 1 := by
  obtain ⟨V, hV, hKV, hVU⟩ := hK.exists_isOpen_closure_subset (hU.mem_nhdsSet.2 hKU)
  obtain ⟨W, hW, hKW, hWV⟩ := hK.exists_isOpen_closure_subset (hV.mem_nhdsSet.2 hKV)
  obtain ⟨η, hη, _, hs, hη₁⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hV isClosed_closure hWV
  exact ⟨η, hη, by simpa only [tsupport, hs] using hVU, fun x hx =>
    Filter.mem_of_superset (hW.mem_nhds (hKW hx)) fun z hz => (hη₁ z).mp (subset_closure hz)⟩

public theorem smooth_near_cutoff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K T : Set (Point d)} {v : Point d → F} (hK : IsCompact K)
    (hT : IsOpen T) (hKT : K ⊆ T) (hv : SmoothNear K v) :
    ∃ v' : Point d → F, ContDiff ℝ ∞ v' ∧ tsupport v' ⊆ T ∧
      (∀ x ∈ K, v' =ᶠ[𝓝 x] v) ∧ (∀ x, v x = 0 → v' x = 0) := by
  obtain ⟨U, hU, hKU, hvU⟩ := hv
  obtain ⟨η, hη, hs, hη₁⟩ := smooth_cutoff_compact hK (hT.inter hU) (subset_inter hKT hKU)
  let v' := fun x => η x • v x
  have hvs : tsupport v' ⊆ tsupport η := tsupport_smul_subset_left η v
  refine ⟨v', contDiff_iff_contDiffAt.mpr fun x => ?_, hvs.trans (hs.trans inter_subset_left),
    fun x hx => (hη₁ x hx).mono (fun y hy => by simp [v', hy]),
    fun x hx => by simp [v', hx]⟩
  by_cases hx : x ∈ tsupport η
  · exact (hη.contDiffAt).smul (hvU.contDiffAt (hU.mem_nhds (hs hx).2))
  · exact contDiffAt_const.congr_of_eventuallyEq <|
      (notMem_tsupport_iff_eventuallyEq.mp (fun hy => hx (hvs hy)))

private theorem contDiff_flux_act {S : Set (Point d)} (u : Field d m)
    (hu : ContDiff ℝ ∞ u) (A : Coeff d m)
    (hA : ∀ i j α β, ContDiffOn ℝ ∞ (fun x => A x i j α β) S) :
    ContDiffOn ℝ ∞ (actOnGradient A (gradVec u)) S := by
  apply contDiffOn_euclidean.mpr
  intro i
  change ContDiffOn ℝ ∞ (fun x => ∑ j, ∑ β, A x i.1 j i.2 β * gradVec u x (j, β)) S
  exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun β _ =>
    (hA i.1 j i.2 β).mul ((contDiff_euclidean.mp (grad_smooth hu) (j, β)).contDiffOn)

private theorem flux_green {Ω : Domain d} {D : Set (Point d)} {n : Point d → Point d}
    (hd : 2 ≤ d) (hD : InDomainClass Ω D n)
    (Q : FluxField d m) (hQ : ContDiff ℝ ∞ Q) (φ : Field d m)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    Integrable (fun x => inner ℝ (Q x) (gradVec φ x)) (volume.restrict D) ∧
    Integrable (fun x => inner ℝ (-fluxDiv Q x) (φ x)) (volume.restrict D) ∧
    (∫ x in D, inner ℝ (Q x) (gradVec φ x)) =
      (∫ x in D, inner ℝ (-fluxDiv Q x) (φ x)) +
        ∫ x, inner ℝ (normalFlux n Q x) (φ x) ∂domainSurface D := by
  let j₀ : Fin d := ⟨0, by omega⟩
  let v : Field d m := fun x => (x j₀) • vec (fun _ => 1)
  let A : Coeff d m := fun x i j => Matrix.of fun α β => if j = j₀ ∧ α = β then Q x (i, α) else 0
  let L : Point d →L[ℝ] Value m := (PiLp.proj 2 _ j₀).smulRight (vec fun _ => 1)
  have hL : v = L := rfl
  have hv : ContDiff ℝ ∞ v := hL.symm ▸ L.contDiff
  have hA : SmoothCoeffNear (closure D) A := by
    intro i j α β
    refine ⟨univ, isOpen_univ, subset_univ _, ?_⟩
    by_cases he : j = j₀ ∧ α = β
    · exact ((contDiff_euclidean.mp hQ) (i, α)).contDiffOn.congr fun _ _ => by simp [A, he]
    · exact (contDiffOn_const (c := (0 : ℝ))).congr fun _ _ => by simp [A, he]
  have hdv (j : Fin d) (x : Point d) (α : Fin m) :
      derivCoord j v x α = if j = j₀ then 1 else 0 := by
    rw [derivCoord, hL, L.fderiv]
    by_cases h : j = j₀ <;> simp [L, basis, eq_comm, h, vec]
  have hflux (i : Fin d) : flux A v i = fluxRow Q i := by
    funext x
    ext α
    simp only [flux, vec, fluxRow, WithLp.ofLp_toLp, hdv, A, Matrix.of_apply]
    rw [Finset.sum_eq_single j₀]
    · simp only [true_and, ite_true, mul_one]
      rw [Finset.sum_eq_single α]
      · simp
      · intro β _ hβ
        simp [Ne.symm hβ]
      · simp
    · intro j _ hj
      simp [hj]
    · simp
  have hact : actOnGradient A (gradVec v) = Q := by
    funext x
    ext i
    exact congrArg (fun w : Value m => w i.2) (congrFun (hflux i.1) x)
  have hgreen := DomainGreen.proof Ω D n hd hD A v φ hA
    ⟨univ, isOpen_univ, subset_univ _, hv.contDiffOn⟩
    ⟨univ, isOpen_univ, subset_univ _, hφ.contDiffOn⟩ (Or.inr (Or.inr hφc))
  have hop : ellipticOp A v = fun x => -fluxDiv Q x := by
    funext x
    simp only [ellipticOp, hflux, fluxDiv]
  have hnormal (x : Point d) : conormal A (n x) v x = normalFlux n Q x := by
    simp only [conormal, hflux, normalFlux]
  have hp : gradientPair A (gradVec v) (gradVec φ) = fun x => inner ℝ (Q x) (gradVec φ x) := by
    funext x
    change inner ℝ (actOnGradient A (gradVec v) x) (gradVec φ x) = _
    rw [hact]
  simp only [hop, hnormal, hp] at hgreen
  exact ⟨hgreen.1, hgreen.2.1, hgreen.2.2.2⟩

@[expose] public def weakFlux (bc : BoundaryCondition) (G : FluxField d m) : FluxField d m :=
  match bc with
  | .dirichlet => 0
  | .conormal => G

public theorem physical_patch {Ω : Domain d} {D : Set (Point d)} {n : Point d → Point d}
    (hd : 2 ≤ d) (hD : InDomainClass Ω D n) (ho : IsOpen D)
    (bc : BoundaryCondition) (b : Point d) {R : ℝ} (hR : 0 < R)
    (A : Coeff d m) (f u : Field d m) (G : FluxField d m)
    (hA : SmoothCoeffNear (closure D ∩ closedBall b R) A)
    (hu : ContDiff ℝ ∞ u) (hG : ContDiff ℝ ∞ G)
    (heq : EqOn (ellipticOp A u) f (D ∩ ball b R))
    (hDir : bc = .dirichlet → EqOn u 0 (frontier D))
    (hbc : bc = .conormal → EqOn (fun x => conormal A (n x) u x) (normalFlux n G)
      (frontier D ∩ ball b R)) :
    PatchWeakEquation bc D b R A (fun x => f x + fluxDiv (weakFlux bc G) x)
      (weakFlux bc G) u (gradVec u) := by
  classical
  let K := closure D ∩ closedBall b R
  let S := D ∩ ball b R
  let J := weakFlux bc G
  have hJ : ContDiff ℝ ∞ J := by
    cases bc
    · exact contDiff_const
    · exact hG
  let P := actOnGradient A (gradVec u)
  let Q := P - J
  choose U hU hKU hAU using hA
  let V := ⋂ i, ⋂ j, ⋂ α, ⋂ β, U i j α β
  have hoV : IsOpen V :=
    isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun α => isOpen_iInter_of_finite fun β => hU i j α β
  have hKV : K ⊆ V := fun x hx => mem_iInter.mpr fun i => mem_iInter.mpr fun j =>
    mem_iInter.mpr fun α => mem_iInter.mpr fun β => hKU i j α β hx
  have hPV : ContDiffOn ℝ ∞ P V := contDiff_flux_act u hu A fun i j α β =>
    (hAU i j α β).mono fun _ hx => mem_iInter.mp (mem_iInter.mp (mem_iInter.mp
      (mem_iInter.mp hx i) j) α) β
  have hK : IsCompact K := (isCompact_closedBall b R).inter_left isClosed_closure
  obtain ⟨Q₀, hQ₀, _, hQP, _⟩ := smooth_near_cutoff hK isOpen_univ (subset_univ K)
    (show SmoothNear K Q from ⟨V, hoV, hKV, hPV.sub hJ.contDiffOn⟩)
  have hdiv {x : Point d} (hx : x ∈ S) : -fluxDiv Q₀ x = f x + fluxDiv J x := by
    have hxK : x ∈ K := ⟨subset_closure hx.1, ball_subset_closedBall hx.2⟩
    have hrow (i : Fin d) : derivCoord i (fluxRow Q₀ i) x =
        derivCoord i (flux A u i) x - derivCoord i (fluxRow J i) x := by
      obtain ⟨L, hL⟩ := rowCLM_eq (m := m) i
      have hq : fluxRow Q₀ i =ᶠ[𝓝 x] (flux A u i - fluxRow J i) := by
        filter_upwards [hQP x hxK] with y hy
        have hp : fluxRow P i y = flux A u i y := rfl
        rw [hL Q₀, Function.comp_apply, hy, show Q y = P y - J y from rfl, map_sub,
          ← show fluxRow P i y = L (P y) from congrFun (hL P) y, hp,
          ← show fluxRow J i y = L (J y) from congrFun (hL J) y]
        rfl
      have hp : flux A u i = L ∘ P := hL P
      have hpd : DifferentiableAt ℝ (flux A u i) x := by
        rw [hp]
        exact L.differentiableAt.comp x
          ((hPV.contDiffAt (hoV.mem_nhds (hKV hxK))).differentiableAt (by simp))
      rw [derivCoord, hq.fderiv_eq, fderiv_sub hpd ((row_smooth i hJ).differentiable (by simp) x)]
      rfl
    have hf := heq hx
    change -(∑ i, derivCoord i (flux A u i) x) = f x at hf
    rw [fluxDiv, fluxDiv, ← hf]
    simp_rw [hrow, Finset.sum_sub_distrib, neg_sub]
    abel
  obtain ⟨hw, hz⟩ := SmoothLocalEnergy.proof Ω D n hd hD bc u
    ⟨univ, isOpen_univ, subset_univ _, hu.contDiffOn⟩ hDir b R hR
  refine ⟨hw, hz, fun φ hφ hφs => ?_⟩
  have hS : MeasurableSet S := ho.measurableSet.inter measurableSet_ball
  have hrφ {x : Point d} (hx : x ∉ ball b R) : φ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hy => hx (hφs hy))
  obtain ⟨hLeft, hRight, he⟩ := flux_green hd hD Q₀ hQ₀ φ hφ.1 hφ.2.1
  have hsurf : (fun x => inner ℝ (normalFlux n Q₀ x) (φ x)) =ᵐ[domainSurface D] 0 := by
    filter_upwards [ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure (d - 1))
      (isClosed_frontier (s := D)).measurableSet] with x hx
    by_cases hb : x ∈ ball b R
    · cases bc
      · have hφx : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
          (show x ∉ D from by simpa [frontier, ho.interior_eq] using hx.2) (hφ.2.2 rfl h)
        simp [hφx]
      · have hxK : x ∈ K := ⟨frontier_subset_closure hx, ball_subset_closedBall hb⟩
        have hQx : Q₀ x = P x - G x := by simpa [Q, J, weakFlux] using (hQP x hxK).eq_of_nhds
        have hnx : normalFlux n Q₀ x = conormal A (n x) u x - normalFlux n G x := by
          simp only [normalFlux, conormal, ← Finset.sum_sub_distrib, ← smul_sub]
          refine Finset.sum_congr rfl fun i _ => congrArg (n x i • ·) ?_
          ext α
          exact congrArg (fun w : Vec (Fin d × Fin m) => w (i, α)) hQx
        have heq : conormal A (n x) u x = normalFlux n G x := hbc rfl ⟨hx, hb⟩
        rw [hnx, heq, sub_self, inner_zero_left]
        rfl
    · simp [hrφ hb]
  rw [integral_congr_ae hsurf, show (0 : Point d → ℝ) = fun _ => 0 from rfl, integral_zero, add_zero,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero ho.measurableSet inter_subset_left
      (fun x hx => by rw [test_grad_zero (fun h => hx.2 ⟨hx.1, hφs h⟩), inner_zero_right]),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero ho.measurableSet inter_subset_left
      (fun x hx => by rw [hrφ (fun h => hx.2 ⟨hx.1, h⟩), inner_zero_right])] at he
  have hμ := Measure.restrict_mono_set (volume : Measure (Point d)) (inter_subset_left : S ⊆ D)
  have hRae : (fun x => inner ℝ (-fluxDiv Q₀ x) (φ x)) =ᵐ[volume.restrict S]
      (fun x => inner ℝ (f x + fluxDiv J x) (φ x)) := (ae_restrict_mem hS).mono fun x hx => congrArg (fun v => inner ℝ v (φ x)) (hdiv hx)
  have hJint : Integrable (fun x => inner ℝ (J x) (gradVec φ x)) (volume.restrict S) := by
    have hcont := hJ.continuous.inner (𝕜 := ℝ) (grad_smooth hφ.1).continuous
    exact hcont.continuousOn.integrableOn_of_subset_isCompact (isCompact_closedBall b R) hS
      (inter_subset_right.trans ball_subset_closedBall)
      (((measure_mono (inter_subset_right : S ⊆ ball b R)).trans_lt measure_ball_lt_top).ne)
  have hLae : (fun x => inner ℝ (Q₀ x) (gradVec φ x) + inner ℝ (J x) (gradVec φ x)) =ᵐ[
      volume.restrict S] fun x => gradientPair A (gradVec u) (gradVec φ) x :=
    (ae_restrict_mem hS).mono fun x hx => by
      change inner ℝ (Q₀ x) (gradVec φ x) + inner ℝ (J x) (gradVec φ x) =
        inner ℝ (P x) (gradVec φ x)
      rw [(hQP x ⟨subset_closure hx.1, ball_subset_closedBall hx.2⟩).eq_of_nhds]
      change inner ℝ (P x - J x) (gradVec φ x) + _ = inner ℝ (P x) (gradVec φ x)
      rw [inner_sub_left, sub_add_cancel]
  refine ⟨((hLeft.mono_measure hμ).add hJint).congr hLae,
    (hRight.mono_measure hμ).congr hRae, hJint, ?_⟩
  unfold volumeLoad
  rw [← integral_congr_ae hLae, integral_add (hLeft.mono_measure hμ) hJint, he,
    integral_congr_ae hRae]

end BoundaryLayers.ScaledHessian
