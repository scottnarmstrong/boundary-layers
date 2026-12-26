/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Found.NormalRecoveryAndHigherWeakJets.WeakCoordinates
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Ordered coordinate derivatives of compact tests and their weak representatives.
SZ16 L983–1011, AKMP L997–1012. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.NormalJets

variable {d m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[expose] public def testWord (w : List (Fin d)) (v : Point d → E) : Point d → E :=
  match w with
  | [] => v
  | a :: w => testWord w (derivCoord a v)

@[expose] public def Represents (K : Set (Point d)) (u : Point d → E) (w : List (Fin d))
    (g : Point d → E) : Prop :=
  ∀ v, Test K v →
    (∫ x in K, inner ℝ (g x) (v x)) =
      (-1 : ℝ) ^ w.length * ∫ x in K, inner ℝ (u x) (testWord w v x)

public theorem Test.word {K : Set (Point d)} {v : Point d → E} (hv : Test K v)
    (w : List (Fin d)) : Test K (testWord w v) := by
  induction w generalizing v with
  | nil => exact hv
  | cons a w ih => exact ih (hv.deriv a)

public theorem testWord_append (w z : List (Fin d)) (v : Point d → E) :
    testWord (w ++ z) v = testWord z (testWord w v) := by
  induction w generalizing v with
  | nil => rfl
  | cons a w ih => exact ih (derivCoord a v)

public theorem testWord_perm {w z : List (Fin d)} (h : w.Perm z) {K : Set (Point d)}
    {v : Point d → E} (hv : Test K v) : testWord w v = testWord z v := by
  induction h generalizing v with
  | nil => rfl
  | cons a h ih => exact ih (hv.deriv a)
  | swap a b l =>
    change testWord l (derivCoord a (derivCoord b v)) =
      testWord l (derivCoord b (derivCoord a v))
    rw [deriv_comm hv.1]
  | trans h h' ih ih' => exact (ih hv).trans (ih' hv)

public theorem Represents.perm {K : Set (Point d)} {u g : Point d → E} {w z : List (Fin d)}
    (h : Represents K u w g) (hp : w.Perm z) : Represents K u z g := by
  intro v hv
  rw [h v hv, hp.length_eq, testWord_perm hp hv]

public theorem Represents.nil {K : Set (Point d)} {u g : Point d → E}
    (h : g =ᵐ[volume.restrict K] u) : Represents K u [] g := by
  intro v hv
  simp only [List.length_nil, pow_zero, one_mul, testWord]
  exact integral_congr_ae (h.mono fun x hx => congrArg (fun y => inner ℝ y (v x)) hx)

public theorem Represents.congr {K : Set (Point d)} {u v g h : Point d → E}
    {w : List (Fin d)} (hw : Represents K u w g) (hu : u =ᵐ[volume.restrict K] v)
    (hg : g =ᵐ[volume.restrict K] h) : Represents K v w h := by
  intro φ hφ
  calc
    _ = ∫ x in K, inner ℝ (g x) (φ x) :=
      integral_congr_ae (hg.symm.mono fun x hx => congrArg (fun y => inner ℝ y (φ x)) hx)
    _ = _ := (hw φ hφ).trans (congrArg (_ * ·) (integral_congr_ae
      (hu.mono fun x hx => congrArg (fun y => inner ℝ y (testWord w φ x)) hx)))

public theorem Represents.cons {K : Set (Point d)} {u g h : Point d → E} {w : List (Fin d)}
    {a : Fin d} (hg : Represents K u w g) (hh : Weak K a g h) : Represents K u (a :: w) h := by
  intro v hv
  have h := hh v hv
  rw [hg (derivCoord a v) (hv.deriv a)] at h
  simp only [List.length_cons, pow_succ, mul_neg, mul_one, neg_mul, testWord]
  linarith only [h]

public theorem Represents.successor {K : Set (Point d)} {u g h : Point d → E}
    {w : List (Fin d)} {a : Fin d}
    (hg : Represents K u w g) (hh : Represents K u (a :: w) h) : Weak K a g h := by
  intro v hv
  rw [hg _ (hv.deriv a), hh v hv]
  simp [testWord, pow_succ]

public theorem Represents.append {K : Set (Point d)} {u g h : Point d → E}
    {w z : List (Fin d)} (hg : Represents K u z g) (hh : Represents K g w h) :
    Represents K u (w ++ z) h := by
  intro v hv
  rw [hh v hv, hg _ (hv.word w), List.length_append, testWord_append, pow_add, mul_assoc]

public theorem HasWeakJet.represents {K : Set (Point d)} {u : Field d m}
    {J : List (Fin d) → Field d m} {k : ℕ} (hJ : HasWeakJet k K u J)
    (w : List (Fin d)) (hw : w.length ≤ k) : Represents K u w (J w) := by
  induction w with
  | nil => exact Represents.nil hJ.1
  | cons a w ih =>
    have h := weak_coord (hJ.2.2 w (by simpa using hw)) a
    apply (ih (by simp at hw; omega)).cons
    change Weak K a (J w) (fluxRow (stack (fun i => J (i :: w))) a) at h
    simpa only [row_stack] using h

public theorem test_pair_restrict {U K : Set (Point d)} (hU : MeasurableSet U)
    (hKU : K ⊆ U) {u v : Point d → E} (hv : tsupport v ⊆ K) :
    (∫ x in K, inner ℝ (u x) (v x)) = ∫ x in U, inner ℝ (u x) (v x) := by
  symm
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU hKU
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport (fun ht => hx.2 (hv ht)), inner_zero_right]

public theorem Weak.restrict {U K : Set (Point d)} (hU : MeasurableSet U)
    (hKU : K ⊆ U) {i : Fin d} {u g : Point d → E} (h : Weak U i u g) : Weak K i u g := by
  intro v hv
  rw [test_pair_restrict hU hKU (hv.deriv i).2.2, test_pair_restrict hU hKU hv.2.2]
  exact h v ⟨hv.1, hv.2.1, hv.2.2.trans hKU⟩

public theorem weakGradient_restrict {U K : Set (Point d)} (hU : MeasurableSet U)
    (hKU : K ⊆ U) {u : Field d m} {W : FluxField d m} (h : HasWeakGradientOn U u W) :
    HasWeakGradientOn K u W :=
  weak_gradient (h.1.mono_measure (Measure.restrict_mono hKU le_rfl))
    (h.2.1.mono_measure (Measure.restrict_mono hKU le_rfl))
    (fun i => (weak_coord h i).restrict hU hKU)

omit [InnerProductSpace ℝ E] in
public theorem normLp_restrict {U K : Set (Point d)} (hKU : K ⊆ U)
    {u : Point d → E} (hu : MemLp u 2 (volume.restrict U)) :
    normLp 2 (volume.restrict K) u ≤ normLp 2 (volume.restrict U) u := by
  simp only [normLp, show exponent 2 = 2 by norm_num [exponent], ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hu.eLpNorm_ne_top (eLpNorm_mono_measure u (Measure.restrict_mono hKU le_rfl))

public theorem restrictJet {U K : Set (Point d)} (hU : MeasurableSet U)
    (hKU : K ⊆ U) {u : Field d m} {J : List (Fin d) → Field d m} {k : ℕ}
    (h : HasWeakJet k U u J) : HasWeakJet k K u J :=
  ⟨h.1.filter_mono (ae_mono (Measure.restrict_mono hKU le_rfl)),
    fun w hw => (h.2.1 w hw).mono_measure (Measure.restrict_mono hKU le_rfl),
    fun w hw => weakGradient_restrict hU hKU (h.2.2 w hw)⟩

public theorem restrictPatch {D : Set (Point d)} (hD : MeasurableSet D)
    {s R : ℝ} (hsR : s ≤ R) {bc : BoundaryCondition} {A : Coeff d m}
    {f u : Field d m} {G W : FluxField d m} (he : PatchWeakEquation bc D 0 R A f G u W) :
    PatchWeakEquation bc D 0 s A f G u W := by
  have hb : Metric.ball (0 : Point d) s ⊆ Metric.ball 0 R := Metric.ball_subset_ball hsR
  have hk : MeasurableSet (D ∩ Metric.ball (0 : Point d) R) :=
    hD.inter Metric.isOpen_ball.measurableSet
  have hsub := inter_subset_inter_right D hb
  refine ⟨weakGradient_restrict hk hsub he.1,
    fun hbc => weakGradient_restrict Metric.isOpen_ball.measurableSet hb (he.2.1 hbc),
    fun v hv hvb => ?_⟩
  have h := he.2.2 v hv (hvb.trans hb)
  have htest : Test (Metric.ball 0 s) v := ⟨hv.1, hv.2.1, hvb⟩
  have hgrad : tsupport (gradVec v) ⊆ Metric.ball 0 s := by
    apply (closure_minimal (s := Function.support (gradVec v)) ?_ (isClosed_tsupport v)).trans hvb
    intro x hx
    by_contra h
    have hz : fderiv ℝ v x = 0 := (fderiv_of_notMem_tsupport ℝ h)
    apply hx
    ext ⟨i, α⟩
    simp [gradVec, vec, derivCoord, hz]
  have hEq {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      (u v : Point d → F) (hv : tsupport v ⊆ Metric.ball 0 s) :
      (∫ x in D ∩ Metric.ball 0 s, inner ℝ (u x) (v x)) =
        ∫ x in D ∩ Metric.ball 0 R, inner ℝ (u x) (v x) := by
    symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hk hsub
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun ht => hx.2 ⟨hx.1.1, hv ht⟩), inner_zero_right]
  refine ⟨h.1.mono_measure (Measure.restrict_mono hsub le_rfl),
    h.2.1.mono_measure (Measure.restrict_mono hsub le_rfl),
    h.2.2.1.mono_measure (Measure.restrict_mono hsub le_rfl), ?_⟩
  simp only [gradientPair, volumeLoad] at h ⊢
  rw [hEq (actOnGradient A W) _ hgrad, hEq f _ htest.2.2, hEq G _ hgrad]
  exact h.2.2.2

public theorem pair_unique [CompleteSpace E] {K : Set (Point d)} (hK : IsOpen K)
    {g h : Point d → E} (hg : Integrable g (volume.restrict K))
    (hh : Integrable h (volume.restrict K))
    (heq : ∀ v, Test K v →
      (∫ x in K, inner ℝ (g x) (v x)) = ∫ x in K, inner ℝ (h x) (v x)) :
    g =ᵐ[volume.restrict K] h := by
  have he := hg.sub hh
  have hz : ∀ᵐ x ∂volume, x ∈ K → (g - h) x = 0 := by
    apply hK.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (locallyIntegrableOn_of_locallyIntegrable_restrict he.locallyIntegrable)
    intro φ hφ hφc hφs
    have hi := he.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc
    have hcut : (∫ x, φ x • (g - h) x) = ∫ x in K, φ x • (g - h) x := by
      rw [← setIntegral_univ]
      exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (f := fun x => φ x • (g - h) x) MeasurableSet.univ (subset_univ K)
        (fun x hx => by rw [image_eq_zero_of_notMem_tsupport
          (fun ht => hx.2 (hφs ht)), zero_smul])
    rw [hcut]
    apply integral_eq_zero_of_forall_integral_inner_eq_zero ℝ _ hi
    intro e
    have ht : Test K (fun x => φ x • e) :=
      ⟨hφ.smul contDiff_const, hφc.smul_right,
        (tsupport_smul_subset_left φ (fun _ => e)).trans hφs⟩
    have hw := heq _ ht
    have hgi := Integrable.const_inner (𝕜 := ℝ) e
      (hg.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc)
    have hhi := Integrable.const_inner (𝕜 := ℝ) e
      (hh.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc)
    simp only [Pi.sub_apply, smul_sub, inner_sub_right]
    rw [integral_sub hgi hhi, sub_eq_zero]
    simpa only [real_inner_smul_right, real_inner_comm e] using hw
  filter_upwards [(ae_restrict_iff' hK.measurableSet).2 hz] with x hx
  exact sub_eq_zero.mp hx

public theorem Represents.unique [CompleteSpace E] {K : Set (Point d)} (hK : IsOpen K)
    {u g h : Point d → E} {w : List (Fin d)}
    (hg : Integrable g (volume.restrict K)) (hh : Integrable h (volume.restrict K))
    (h₁ : Represents K u w g) (h₂ : Represents K u w h) : g =ᵐ[volume.restrict K] h :=
  pair_unique hK hg hh (fun v hv => (h₁ v hv).trans (h₂ v hv).symm)

public theorem assembleJet {K : Set (Point d)} (hK : IsOpen K)
    [IsFiniteMeasure (volume.restrict K)] {u : Field d m}
    (hu : MemLp u 2 (volume.restrict K)) {k : ℕ}
    (J : List (Fin d) → Field d m)
    (hJ : ∀ w, w.length ≤ k → MemLp (J w) 2 (volume.restrict K) ∧ Represents K u w (J w)) :
    HasWeakJet k K u J := by
  have hnil := hJ [] (Nat.zero_le _)
  refine ⟨hnil.2.unique hK (hnil.1.integrable (by norm_num)) (hu.integrable (by norm_num))
    (Represents.nil EventuallyEq.rfl), fun w hw => (hJ w hw).1, fun w hw => ?_⟩
  let H := stack (fun i => J (i :: w))
  have hH : MemLp H 2 (volume.restrict K) :=
    (stack_memLp (fun i => (hJ (i :: w) (by simpa using hw)).1)).1
  change HasWeakGradientOn K (J w) H
  exact weak_gradient (hJ w hw.le).1 hH fun i => by
    rw [show fluxRow H i = J (i :: w) from row_stack _ _]
    exact (hJ w hw.le).2.successor (hJ (i :: w) (by simpa using hw)).2

end BoundaryLayers.NormalJets
