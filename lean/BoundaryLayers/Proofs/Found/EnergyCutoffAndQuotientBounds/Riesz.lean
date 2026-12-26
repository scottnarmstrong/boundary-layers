/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

import all BoundaryLayers.Proofs.Found.EnergyCutoffAndQuotientBounds.FlatDifference
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The (L^2) representation step of the difference quotient argument,
as used in SZ16 L956–962 and PROOF §1.3. -/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

namespace BoundaryLayers

private theorem norm_toLp_two {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {f : X → E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ = normLp 2 μ f := by
  rw [Lp.norm_toLp, normLp, ← toReal_eLpNorm, show exponent 2 = 2 by norm_num [exponent]]

private theorem bound_to_riesz {X E T : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [AddCommGroup T] [Module ℝ T] {μ : Measure X}
    (J : T →ₗ[ℝ] Lp E 2 μ) (L : T →ₗ[ℝ] ℝ)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ v, ‖L v‖ ≤ B * ‖J v‖) :
    ∃ g : Lp E 2 μ, ‖g‖ ≤ B ∧ ∀ v, inner ℝ g (J v) = L v := by
  have hk : LinearMap.ker J ≤ LinearMap.ker L := by
    intro v hv
    have hJ : J v = 0 := LinearMap.mem_ker.mp hv
    have hv' := h v
    rw [hJ, norm_zero, mul_zero, norm_le_zero_iff] at hv'
    exact LinearMap.mem_ker.mpr hv'
  let F : LinearMap.range J →ₗ[ℝ] ℝ :=
    ((LinearMap.ker J).liftQ L hk).comp J.quotKerEquivRange.symm.toLinearMap
  have hF (v : T) (hv : J v ∈ LinearMap.range J) : F ⟨J v, hv⟩ = L v := by
    change (LinearMap.ker J).liftQ L hk (J.quotKerEquivRange.symm ⟨J v, hv⟩) = _
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  have hbound (v : LinearMap.range J) : ‖F v‖ ≤ B * ‖v‖ := by
    obtain ⟨v, hv⟩ := v
    obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hv
    rw [hF]
    exact h u
  let F' := F.mkContinuous B hbound
  obtain ⟨P, hP, hPN⟩ := exists_extension_norm_eq (LinearMap.range J) F'
  let g := (InnerProductSpace.toDual ℝ (Lp E 2 μ)).symm P
  refine ⟨g, ?_, fun v => ?_⟩
  · rw [show ‖g‖ = ‖P‖ from (InnerProductSpace.toDual ℝ _).symm.norm_map _, hPN]
    exact F'.opNorm_le_bound hB hbound
  · rw [show inner ℝ g (J v) = P (J v) from InnerProductSpace.toDual_symm_apply]
    let j : LinearMap.range J := ⟨J v, LinearMap.mem_range_self J v⟩
    exact (hP j).trans (hF v j.prop)

variable {d m : ℕ}

private def compactTests (U : Set (Point d)) (m : ℕ) : Submodule ℝ (Field d m) where
  carrier := {v | EnergyTest .dirichlet U v}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  add_mem' := by
    intro v w hv hw
    exact ⟨hv.1.add hw.1, hv.2.1.add hw.2.1,
      fun _ => (tsupport_add v w).trans (union_subset (hv.2.2 rfl) (hw.2.2 rfl))⟩
  smul_mem' := by
    intro c v hv
    exact ⟨hv.1.const_smul c, HasCompactSupport.smul_left hv.2.1,
      fun _ => (tsupport_smul_subset_right (fun _ : Point d => c) v).trans (hv.2.2 rfl)⟩

private theorem test_derivative_memLp {U : Set (Point d)} {v : Field d m}
    (hv : EnergyTest .dirichlet U v) (a : Fin d) (S : Set (Point d)) :
    MemLp (derivCoord a v) 2 (volume.restrict S) := by
  have hc : Continuous (derivCoord a v) :=
    (hv.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs : HasCompactSupport (derivCoord a v) := by
    refine hv.2.1.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ (isClosed_tsupport _))
    intro x hx
    by_contra hn
    exact hx (by simp [derivCoord, fderiv_of_notMem_tsupport ℝ hn])
  exact hc.memLp_of_hasCompactSupport hs

private theorem inner_integrable_two {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure X} {f g : X → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => inner ℝ (f x) (g x)) μ := by
  apply (L2.integrable_inner (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]

private theorem compactTest_memLp (S : Set (Point d)) {U : Set (Point d)}
    (v : compactTests U m) : MemLp (v : Field d m) 2 (volume.restrict S) :=
  v.prop.1.continuous.memLp_of_hasCompactSupport v.prop.2.1

private def testToLp (S U : Set (Point d)) (m : ℕ) :
    compactTests U m →ₗ[ℝ] Lp (Value m) 2 (volume.restrict S) where
  toFun v := (compactTest_memLp S v).toLp v
  map_add' v u := MemLp.toLp_add (compactTest_memLp S v) (compactTest_memLp S u)
  map_smul' c v := MemLp.toLp_const_smul c (compactTest_memLp S v)

private def coordinatePairing {S U : Set (Point d)} {w : Field d m} (a : Fin d)
    (hw : MemLp w 2 (volume.restrict S)) : compactTests U m →ₗ[ℝ] ℝ :=
    { toFun := fun v => -(∫ x, inner ℝ (w x) (derivCoord a v x) ∂volume.restrict S)
      map_add' := by
        intro v u
        have hadd : derivCoord a ((v : Field d m) + (u : Field d m)) =
            derivCoord a v + derivCoord a u := by
          funext x
          simp only [derivCoord, fderiv_add
            (v.prop.1.differentiable (by simp) x) (u.prop.1.differentiable (by simp) x),
            add_apply, Pi.add_apply]
        change -(∫ x, inner ℝ (w x) (derivCoord a ((v : Field d m) + u) x) ∂volume.restrict S) = _
        rw [hadd]
        simp only [Pi.add_apply, inner_add_right]
        rw [integral_add (inner_integrable_two hw (test_derivative_memLp v.prop a S))
          (inner_integrable_two hw (test_derivative_memLp u.prop a S))]
        ring
      map_smul' := by
        intro c v
        have hsmul : derivCoord a (c • (v : Field d m)) = c • derivCoord a v := by
          funext x
          simp only [derivCoord, fderiv_const_smul (v.prop.1.differentiable (by simp) x),
            smul_apply, Pi.smul_apply]
        change -(∫ x, inner ℝ (w x) (derivCoord a (c • (v : Field d m)) x) ∂volume.restrict S) = _
        rw [hsmul]
        simp only [Pi.smul_apply, real_inner_smul_right, integral_const_mul, RingHom.id_apply, smul_eq_mul]
        ring }

/-- Represent a bounded coordinate distribution by an L² field. Taking S to
be the half-cap and U the full ball also gives the zero-extension identity. -/
private theorem coordinate_riesz {U S : Set (Point d)} {w : Field d m} {a : Fin d}
    (hw : MemLp w 2 (volume.restrict S)) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ v : Field d m, EnergyTest .dirichlet U v →
      |∫ x in S, inner ℝ (w x) (derivCoord a v x)| ≤ B * normLp 2 (volume.restrict S) v) :
    ∃ z : Field d m, MemLp z 2 (volume.restrict S) ∧ normLp 2 (volume.restrict S) z ≤ B ∧
      ∀ v : Field d m, EnergyTest .dirichlet U v →
        (∫ x in S, inner ℝ (w x) (derivCoord a v x)) = -(∫ x in S, inner ℝ (z x) (v x)) := by
  let J := testToLp S U m
  let L : compactTests U m →ₗ[ℝ] ℝ := coordinatePairing a hw
  have hL (v : compactTests U m) : ‖L v‖ ≤ B * ‖J v‖ := by
    have hl : L v = -(∫ x in S, inner ℝ (w x) (derivCoord a v x)) := rfl
    have hj : ‖J v‖ = normLp 2 (volume.restrict S) (v : Field d m) :=
      norm_toLp_two (compactTest_memLp S v)
    rw [hl, hj, norm_neg, Real.norm_eq_abs]
    exact h v v.prop
  obtain ⟨z, hz, hrep⟩ := bound_to_riesz J L hB hL
  refine ⟨z, Lp.memLp z, ?_, fun v hv => ?_⟩
  · rwa [← norm_toLp_two (Lp.memLp z), Lp.toLp_coeFn]
  · let t : compactTests U m := ⟨v, hv⟩
    have heq : (∫ x in S, inner ℝ (z x) (v x)) = inner ℝ z (J t) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(compactTest_memLp S t).coeFn_toLp] with x hx
      change inner ℝ (z x) (v x) = inner ℝ (z x) ((compactTest_memLp S t).toLp t x)
      rw [hx]
    have hl : L t = -(∫ x in S, inner ℝ (w x) (derivCoord a v x)) := rfl
    rw [heq, hrep t, hl, neg_neg]

private theorem test_derivative {U : Set (Point d)} {v : Field d m}
    (hv : EnergyTest .dirichlet U v) (i : Fin d) :
    EnergyTest .dirichlet U (derivCoord i v) :=
  ⟨(hv.1.fderiv_right (by simp)).clm_apply contDiff_const,
    hv.2.1.of_isClosed_subset (isClosed_tsupport _) (support_deriv_coord v i),
    fun _ => (support_deriv_coord v i).trans (hv.2.2 rfl)⟩

private theorem derivCoord_comm {v : Field d m} (hv : ContDiff ℝ ∞ v) (i j : Fin d) :
    derivCoord i (derivCoord j v) = derivCoord j (derivCoord i v) := by
  funext x
  have hh : IsSymmSndFDerivAt ℝ v x :=
    hv.contDiffAt.isSymmSndFDerivAt (by simp)
  let L (k : Fin d) : (Point d →L[ℝ] Value m) →L[ℝ] Value m :=
    ContinuousLinearMap.apply ℝ (Value m) (basis k)
  have heq (k l : Fin d) : derivCoord k (derivCoord l v) x =
      fderiv ℝ (fderiv ℝ v) x (basis k) (basis l) := by
    change fderiv ℝ ((L l) ∘ fderiv ℝ v) x (basis k) = _
    have hfd : ContDiff ℝ 1 (fderiv ℝ v) := hv.fderiv_right (by simp)
    rw [((L l).hasFDerivAt.comp x (hfd.differentiable (by norm_num) x).hasFDerivAt).fderiv]
    rfl
  rw [heq, heq]
  exact hh _ _

private theorem weak_mixed_test {K : Set (Point d)} {u : Field d m} {W : FluxField d m}
    (hw : HasWeakGradientOn K u W) (i a : Fin d) {v : Field d m}
    (hv : EnergyTest .dirichlet K v) :
    (∫ x in K, inner ℝ (fluxRow W a x) (derivCoord i v x)) =
      ∫ x in K, inner ℝ (fluxRow W i x) (derivCoord a v x) := by
  have h₁ := (hw.2.2 a _ (test_derivative hv i)).2.2
  have h₂ := (hw.2.2 i _ (test_derivative hv a)).2.2
  rw [derivCoord_comm hv.1 a i, h₂] at h₁
  exact neg_injective h₁.symm

private theorem setIntegral_inner_indicator {D U : Set (Point d)} (hD : MeasurableSet D)
    (v w : Field d m) :
    (∫ x in U, inner ℝ (D.indicator w x) (v x)) =
      ∫ x in D ∩ U, inner ℝ (w x) (v x) := by
  have heq : (fun x => inner ℝ (D.indicator w x) (v x)) =
      D.indicator (fun x => inner ℝ (w x) (v x)) := by
    funext x
    by_cases hx : x ∈ D <;> simp [hx]
  rw [heq, integral_indicator hD, Measure.restrict_restrict hD]

private theorem setIntegral_coord_restrict {S K : Set (Point d)} (hK : MeasurableSet K)
    (hSK : S ⊆ K) {u φ : Field d m} (i : Fin d)
    (hφ : ∀ x ∈ K \ S, x ∉ tsupport φ) :
    (∫ x in K, inner ℝ (u x) (derivCoord i φ x)) =
      ∫ x in S, inner ℝ (u x) (derivCoord i φ x) :=
  setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hK hSK fun x hx => by
    simp [derivCoord, fderiv_of_notMem_tsupport ℝ (hφ x hx)]

private theorem row_indicator (D : Set (Point d)) (W : FluxField d m) (i : Fin d) :
    fluxRow (D.indicator W) i = D.indicator (fluxRow W i) := by
  funext x
  by_cases hx : x ∈ D
  · simp [hx, fluxRow]
  · ext α
    simp [hx, fluxRow, vec]

private theorem coordinate_recovery {q m : ℕ} {flat : Bool} {r R δ B : ℝ}
    (hrR : r < R) (hδ : 0 < δ) (hδR : δ ≤ R - r) (hB : 0 ≤ B)
    {bc : BoundaryCondition} {a : Fin (q + 1)} (ha : FlatShift q flat a)
    {u : Field (q + 1) m} {W : FluxField (q + 1) m}
    (hweak : HasWeakGradientOn (flatRegion q flat ∩ Metric.ball 0 R) u W)
    (hzero : bc = .dirichlet → HasWeakGradientOn (Metric.ball 0 R)
      ((flatRegion q flat).indicator u) ((flatRegion q flat).indicator W))
    (hb : ∀ t : ℝ, t ≠ 0 → |t| < δ →
      MemLp (difference (basis a) t W) 2 (volume.restrict (flatRegion q flat ∩ Metric.ball 0 r)) ∧
      normLp 2 (volume.restrict (flatRegion q flat ∩ Metric.ball 0 r)) (difference (basis a) t W) ≤ B) :
    ∃ V : FluxField (q + 1) m,
      HasWeakGradientOn (flatRegion q flat ∩ Metric.ball 0 r) (fluxRow W a) V ∧
      (bc = .dirichlet → HasWeakGradientOn (Metric.ball 0 r)
        ((flatRegion q flat).indicator (fluxRow W a)) ((flatRegion q flat).indicator V)) ∧
      normLp 2 (volume.restrict (flatRegion q flat ∩ Metric.ball 0 r)) V ≤ (q + 1 : ℝ) * B := by
  let D := flatRegion q flat
  let K := D ∩ Metric.ball 0 R
  let S := D ∩ Metric.ball 0 r
  let U : Set (Point (q + 1)) := match bc with
    | .dirichlet => Metric.ball 0 r
    | .conormal => S
  have hD : MeasurableSet D := by
    cases flat
    · exact measurableSet_lt measurable_const (PiLp.continuous_apply 2 _ (Fin.last q)).measurable
    · simp [D, flatRegion]
  have hK : MeasurableSet K := hD.inter Metric.isOpen_ball.measurableSet
  have hSK : S ⊆ K := inter_subset_inter_right _ (Metric.ball_subset_ball hrR.le)
  have hSU : S ⊆ U := by cases bc; exacts [inter_subset_right, Subset.rfl]
  have hUB : U ⊆ Metric.ball 0 r := by cases bc; exacts [Subset.rfl, inter_subset_right]
  have hw (i : Fin (q + 1)) : MemLp (fluxRow W i) 2 (volume.restrict K) :=
    (rowCLM i).comp_memLp' hweak.2.1
  have hws (i : Fin (q + 1)) := (hw i).mono_measure (Measure.restrict_mono hSK le_rfl)
  have hCommute (i : Fin (q + 1)) (v : Field (q + 1) m) (hv : EnergyTest .dirichlet U v) :
      (∫ x in S, inner ℝ (fluxRow W a x) (derivCoord i v x)) =
        ∫ x in S, inner ℝ (fluxRow W i x) (derivCoord a v x) := by
    have hs (x : Point (q + 1)) (hx : x ∈ K \ S) : x ∉ tsupport v :=
      fun h => hx.2 ⟨hx.1.1, hUB (hv.2.2 rfl h)⟩
    rw [← setIntegral_coord_restrict hK hSK i hs, ← setIntegral_coord_restrict hK hSK a hs]
    cases bc with
    | dirichlet =>
      have hv' : EnergyTest .dirichlet (Metric.ball 0 R) v :=
        ⟨hv.1, hv.2.1, fun _ => (hv.2.2 rfl).trans (hUB.trans (Metric.ball_subset_ball hrR.le))⟩
      have hm := weak_mixed_test (hzero rfl) i a hv'
      rw [row_indicator, row_indicator,
        setIntegral_inner_indicator (D := flatRegion q flat) hD,
        setIntegral_inner_indicator (D := flatRegion q flat) hD] at hm
      exact hm
    | conormal =>
      exact weak_mixed_test hweak i a ⟨hv.1, hv.2.1, fun _ => (hv.2.2 rfl).trans hSK⟩
  have hrow (i : Fin (q + 1)) (t : ℝ) (ht0 : t ≠ 0) (ht : |t| < δ) :
      MemLp (difference (basis a) t (fluxRow W i)) 2 (volume.restrict S) ∧
        normLp 2 (volume.restrict S) (difference (basis a) t (fluxRow W i)) ≤ B := by
    have eq : difference (basis a) t (fluxRow W i) = fluxRow (difference (basis a) t W) i := by
      funext x
      ext α
      rfl
    rw [eq]
    exact ⟨(rowCLM i).comp_memLp' (hb t ht0 ht).1,
      (normLp_row_le (hb t ht0 ht).1 i).trans (hb t ht0 ht).2⟩
  have hBound (i : Fin (q + 1)) (v : Field (q + 1) m) (hv : EnergyTest .dirichlet U v) :
      |∫ x in S, inner ℝ (fluxRow W a x) (derivCoord i v x)| ≤ B * normLp 2 (volume.restrict S) v := by
    rw [hCommute i v hv]
    exact coordinate_distribution_of_differences hδ hδR ha _ (hw i) (hrow i) v
      hv.1 hv.2.1 ((hv.2.2 rfl).trans hUB)
  choose z hz hzB hrep using fun i => coordinate_riesz (hws a) hB (hBound i)
  let V : FluxField (q + 1) m := fun x => vec fun (i, α) => z i x α
  have hV := stack_memLp z hz
  have hmain : HasWeakGradientOn S (fluxRow W a) V := by
    refine ⟨hws a, hV.1, fun i v hv => ?_⟩
    have hv2 : MemLp v 2 (volume.restrict S) := hv.1.continuous.memLp_of_hasCompactSupport hv.2.1
    exact ⟨inner_integrable_two (hws a) (test_derivative_memLp hv i S), inner_integrable_two (hz i) hv2,
      hrep i v ⟨hv.1, hv.2.1, fun _ => (hv.2.2 rfl).trans hSU⟩⟩
  refine ⟨V, hmain, ?_, hV.2.trans ?_⟩
  · intro hbc
    subst bc
    change HasWeakGradientOn (Metric.ball 0 r) (D.indicator (fluxRow W a)) (D.indicator V)
    have hg {E : Type} [NormedAddCommGroup E] {w : Point (q + 1) → E}
        (hw : MemLp w 2 (volume.restrict S)) :
        MemLp (D.indicator w) 2 (volume.restrict (Metric.ball 0 r)) := by
      rw [memLp_indicator_iff_restrict hD, Measure.restrict_restrict hD]
      exact hw
    refine ⟨hg (w := fluxRow W a) (hws a), hg (w := V) hV.1, fun i v hv => ?_⟩
    have hv2 : MemLp v 2 (volume.restrict (Metric.ball 0 r)) :=
      hv.1.continuous.memLp_of_hasCompactSupport hv.2.1
    rw [row_indicator]
    refine ⟨inner_integrable_two (hg (hws a)) (test_derivative_memLp hv i _),
      inner_integrable_two (hg (hz i)) hv2, ?_⟩
    rw [setIntegral_inner_indicator hD, setIntegral_inner_indicator hD]
    exact hrep i v hv
  · simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ] using
      Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hzB i)

end BoundaryLayers
