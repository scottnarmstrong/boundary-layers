/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Found.NormalRecoveryAndHigherWeakJets.JetCalculus
public import BoundaryLayers.Proofs.Found.NormalRecoveryAndHigherWeakJets.TangentialEquation
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Weak Leibniz rule for the coefficient commutators in AKMP L1002–1012. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology Matrix.Norms.Elementwise

noncomputable section

namespace BoundaryLayers.NormalJets

variable {d m : ℕ} {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

public theorem exponent_two : exponent 2 = 2 := by norm_num [exponent]

public theorem norm_nonnegative {F : Type*} [NormedAddCommGroup F] {μ : Measure (Point d)}
    (u : Point d → F) : 0 ≤ normLp 2 μ u := lpNorm_nonneg

public theorem bounded_operator {K : Set (Point d)} (hK : MeasurableSet K)
    {B : Point d → E →L[ℝ] F} (hB : ContinuousOn B K) {L : ℝ} (hL : 0 ≤ L)
    (hb : ∀ x ∈ K, ‖B x‖ ≤ L) {v : Point d → E} (hv : MemLp v 2 (volume.restrict K)) :
    LpBound 2 (volume.restrict K) (fun x => B x (v x)) (L * normLp 2 (volume.restrict K) v) := by
  have h := operator_memLp hK hB hb hv
  refine ⟨by simpa only [exponent_two] using h, ?_⟩
  let μ := volume.restrict K
  have he : ∀ᵐ x ∂μ, ‖B x (v x)‖ ≤ (L • (fun x => ‖v x‖)) x := by
    filter_upwards [ae_restrict_mem hK] with x hx
    exact (B x).le_of_opNorm_le (hb x hx) _
  have hdom := hv.norm.const_smul L
  have he' := eLpNorm_mono_ae_real h.aestronglyMeasurable he (p := 2)
  have hle := ENNReal.toReal_mono hdom.eLpNorm_ne_top he'
  simpa only [normLp, exponent_two, toReal_eLpNorm, lpNorm_const_smul,
    coe_nnnorm, Real.norm_of_nonneg hL, lpNorm_norm hv.aestronglyMeasurable] using hle

omit [InnerProductSpace ℝ F] in
public theorem bound_add {μ : Measure (Point d)} {u v : Point d → F} {a b : ℝ}
    (hu : LpBound 2 μ u a) (hv : LpBound 2 μ v b) : LpBound 2 μ (u + v) (a + b) :=
  ⟨hu.1.add hv.1, (lpNorm_add_le hu.1 (g := v) (by norm_num [exponent])).trans
    (add_le_add hu.2 hv.2)⟩

omit [InnerProductSpace ℝ F] in
public theorem bound_sub {μ : Measure (Point d)} {u v : Point d → F} {a b : ℝ}
    (hu : LpBound 2 μ u a) (hv : LpBound 2 μ v b) : LpBound 2 μ (u - v) (a + b) :=
  ⟨hu.1.sub hv.1, (lpNorm_sub_le hu.1 (g := v) (by norm_num [exponent])).trans
    (add_le_add hu.2 hv.2)⟩

@[expose] public def classicalWord {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : List (Fin d)) (c : Point d → F) : Point d → F :=
  match w with
  | [] => c
  | i :: w => derivCoord i (classicalWord w c)

private def basisWord (w : List (Fin d)) : Fin w.length → Point d :=
  match w with
  | [] => Fin.elim0
  | i :: w => Fin.cons (basis i) (basisWord w)

private theorem basisWord_norm (w : List (Fin d)) (j : Fin w.length) : ‖basisWord w j‖ = 1 := by
  induction w with
  | nil => exact Fin.elim0 j
  | cons i w ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [basisWord, basis]
    · simpa [basisWord] using ih j

public theorem classicalWord_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set (Point d)} (hK : IsOpen K) {c : Point d → F} (hc : ContDiffOn ℝ ∞ c K)
    (w : List (Fin d)) : ContDiffOn ℝ ∞ (classicalWord w c) K := by
  induction w with
  | nil => exact hc
  | cons i w ih =>
    exact (ih.fderiv_of_isOpen hK (m := ∞) (by simp)).clm_apply contDiffOn_const

private theorem classicalWord_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set (Point d)} (hK : IsOpen K) {c : Point d → F} (hc : ContDiffOn ℝ ∞ c K)
    (w : List (Fin d)) {x : Point d} (hx : x ∈ K) :
    classicalWord w c x = iteratedFDeriv ℝ w.length c x (basisWord w) := by
  induction w generalizing x with
  | nil => simp [classicalWord]
  | cons i w ih =>
    have he : classicalWord w c =ᶠ[𝓝 x] (fun y => iteratedFDeriv ℝ w.length c y (basisWord w)) := by
      filter_upwards [hK.mem_nhds hx] with y hy using ih hy
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ w.length c) x :=
      ContDiffAt.differentiableAt_iteratedFDeriv (n := ∞) (hc.contDiffAt (hK.mem_nhds hx)) (by exact_mod_cast ENat.natCast_lt_top w.length)
    change fderiv ℝ (classicalWord w c) x (basis i) = _
    change fderiv ℝ (classicalWord w c) x (basis i) =
      iteratedFDeriv ℝ (w.length + 1) c x (Fin.cons (basis i) (basisWord w))
    rw [he.fderiv_eq, hd.iteratedFDeriv_succ_apply_left']
    rfl

public theorem classicalWord_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set (Point d)} (hK : IsOpen K) {c : Point d → F} (hc : ContDiffOn ℝ ∞ c K)
    {M : ℝ} {k : ℕ} (hb : ScaledDerivBound k 1 K M c) {w : List (Fin d)}
    (hw : w.length ≤ k) {x : Point d} (hx : x ∈ K) : ‖classicalWord w c x‖ ≤ M := by
  rw [classicalWord_apply hK hc w hx]
  have h := (iteratedFDeriv ℝ w.length c x).le_opNorm (basisWord w)
  simp_rw [basisWord_norm, Finset.prod_const_one, mul_one] at h
  exact h.trans (by simpa using hb w.length hw x hx)

@[expose] public def coefficientWord (A : Coeff d m) (w : List (Fin d)) :
    Point d → Vec (Fin d × Fin m) →L[ℝ] Vec (Fin d × Fin m) :=
  fun x => matrixOp (Matrix.of fun i j =>
    classicalWord w (fun y => A y i.1 j.1 i.2 j.2) x)

public theorem coefficientWord_nil (A : Coeff d m) : coefficientWord A [] =
    matrixOp ∘ tensorMatrix A := rfl

public theorem coefficientWord_single (A : Coeff d m) (a : Fin d) : coefficientWord A [a] =
    matrixOp ∘ tensorMatrix (coeffPartial A a) := rfl

public theorem coefficientWord_smooth {K : Set (Point d)} (hK : IsOpen K) {A : Coeff d m}
    (hA : SmoothCoeffNear K A) (w : List (Fin d)) : ContDiffOn ℝ ∞ (coefficientWord A w) K := by
  change ContDiffOn ℝ ∞ (matrixOp ∘ fun x => Matrix.of fun (i j : Fin d × Fin m) =>
    classicalWord w (fun y => A y i.1 j.1 i.2 j.2) x) K
  exact (matrixOp (I := Fin d × Fin m) (J := Fin d × Fin m)).contDiff.comp_contDiffOn
    (matrix_smooth fun i j => classicalWord_smooth hK (by
      obtain ⟨U, _, hu, h⟩ := hA i.1 j.1 i.2 j.2
      exact h.mono hu) w)

public theorem coefficientWord_bound {K : Set (Point d)} (hK : IsOpen K) {A : Coeff d m}
    (hA : SmoothCoeffNear K A) {k : ℕ} {M : ℝ} (hM : 0 ≤ M) (hb : ScaledCoeffBound k 1 K M A)
    {w : List (Fin d)} (hw : w.length ≤ k) {x : Point d} (hx : x ∈ K) :
    ‖coefficientWord A w x‖ ≤ (matrixOp (I := Fin d × Fin m) (J := Fin d × Fin m)).opNorm * M := by
  apply matrix_norm hM
  intro i j
  obtain ⟨U, _, hu, h⟩ := hA i.1 j.1 i.2 j.2
  exact classicalWord_bound hK (h.mono hu) (hb i.1 j.1 i.2 j.2) hw hx

public theorem coefficientWord_deriv {K : Set (Point d)} (hK : IsOpen K) {A : Coeff d m}
    (hA : SmoothCoeffNear K A) (w : List (Fin d)) (a : Fin d) {x : Point d} (hx : x ∈ K) :
    derivCoord a (coefficientWord A w) x = coefficientWord A (a :: w) x := by
  let B : Point d → Matrix (Fin d × Fin m) (Fin d × Fin m) ℝ := fun y => Matrix.of fun i j =>
    classicalWord w (fun z => A z i.1 j.1 i.2 j.2) y
  have hentry (i j : Fin d × Fin m) : ContDiffOn ℝ ∞ (fun y => B y i j) K := by
    obtain ⟨U, _, hu, h⟩ := hA i.1 j.1 i.2 j.2
    exact classicalWord_smooth hK (h.mono hu) w
  have hd := ((matrix_smooth hentry).contDiffAt (hK.mem_nhds hx)).differentiableAt (by simp)
  have hh := (matrixOp (I := Fin d × Fin m) (J := Fin d × Fin m)).hasFDerivAt.comp x hd.hasFDerivAt
  change fderiv ℝ (matrixOp ∘ B) x (basis a) = _
  rw [hh.fderiv]
  change matrixOp (derivCoord a B x) = _
  congr 1
  ext i j
  exact matrix_deriv (fun i j => ((hentry i j).contDiffAt (hK.mem_nhds hx)).differentiableAt
    (by simp)) a i j

@[expose] public def splits (w : List (Fin d)) : List (List (Fin d) × List (Fin d)) :=
  match w with
  | [] => [([], [])]
  | i :: w =>
    ((splits w).map fun p => (i :: p.1, p.2)) ++ ((splits w).map fun p => (p.1, i :: p.2))

@[expose] public def commSplits (w : List (Fin d)) : List (List (Fin d) × List (Fin d)) :=
  match w with
  | [] => []
  | i :: w =>
    ((splits w).map fun p => (i :: p.1, p.2)) ++ ((commSplits w).map fun p => (p.1, i :: p.2))

public theorem splits_append (w : List (Fin d)) : splits w = commSplits w ++ [([], w)] := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change _ ++ (splits w).map _ = (_ ++ (commSplits w).map _) ++ _
    simp only [ih, List.map_append, List.map_cons, List.map_nil, List.append_assoc]

public theorem splits_length (w : List (Fin d)) : (splits w).length = 2 ^ w.length := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [splits, ih, pow_succ, Nat.mul_two]

public theorem mem_splits_length {w : List (Fin d)} {p : List (Fin d) × List (Fin d)}
    (h : p ∈ splits w) : p.1.length + p.2.length = w.length := by
  induction w generalizing p with
  | nil =>
    simp only [splits, List.mem_singleton] at h
    subst p
    rfl
  | cons i w ih =>
    simp only [splits, List.mem_append, List.mem_map] at h
    rcases h with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;> have hh := ih ht <;> simp <;> omega

public theorem commSplits_nonempty {w : List (Fin d)} {p : List (Fin d) × List (Fin d)}
    (h : p ∈ commSplits w) : p.1 ≠ [] := by
  induction w generalizing p with
  | nil => simp [commSplits] at h
  | cons i w ih =>
    simp only [commSplits, List.mem_append, List.mem_map] at h
    rcases h with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · exact List.cons_ne_nil _ _
    · exact ih (p := t) ht

@[expose] public def products (S : List (List (Fin d) × List (Fin d)))
    (C : List (Fin d) → Point d → E →L[ℝ] F) (J : List (Fin d) → Point d → E) :
    Point d → F := (S.map fun p x => C p.1 x (J p.2 x)).sum

omit [InnerProductSpace ℝ F] in
private theorem bound_list {μ : Measure (Point d)} {I : Type*} (s : List I)
    {v : I → Point d → F} {L : ℝ} (h : ∀ i ∈ s, LpBound 2 μ (v i) L) :
    LpBound 2 μ (s.map v).sum (s.length * L) := by
  induction s with
  | nil => simp [LpBound, normLp]
  | cons i s ih =>
    simpa only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm] using bound_add (h i (List.mem_cons_self ..))
        (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

public theorem products_bound {K : Set (Point d)} (hK : IsOpen K)
    {C : List (Fin d) → Point d → E →L[ℝ] F} {J : List (Fin d) → Point d → E}
    {S : List (List (Fin d) × List (Fin d))} {L T : ℝ} (hL : 0 ≤ L)
    (hCs : ∀ p ∈ S, ContinuousOn (C p.1) K) (hC : ∀ p ∈ S, ∀ x ∈ K, ‖C p.1 x‖ ≤ L)
    (hJ : ∀ p ∈ S, LpBound 2 (volume.restrict K) (J p.2) T) :
    LpBound 2 (volume.restrict K) (products S C J) (S.length * (L * T)) := by
  apply bound_list
  intro p hp
  have h := bounded_operator hK.measurableSet (hCs p hp) hL (hC p hp)
    (by simpa only [exponent_two] using (hJ p hp).1)
  exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left (hJ p hp).2 hL)⟩

omit [InnerProductSpace ℝ F] in
private theorem memLp_list {μ : Measure (Point d)} {I : Type*} (s : List I)
    {z : I → Point d → F} (h : ∀ i ∈ s, MemLp (z i) 2 μ) :
    MemLp (s.map z).sum 2 μ := by
  induction s with
  | nil => simp
  | cons i s ih =>
    exact (h i (List.mem_cons_self ..)).add (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

private theorem weak_list {K : Set (Point d)} {a : Fin d} {I : Type*} (s : List I)
    {u v : I → Point d → F}
    (hu : ∀ i ∈ s, MemLp (u i) 2 (volume.restrict K))
    (hv : ∀ i ∈ s, MemLp (v i) 2 (volume.restrict K))
    (h : ∀ i ∈ s, Weak K a (u i) (v i)) :
    Weak K a (s.map u).sum (s.map v).sum := by
  induction s with
  | nil => intro φ hφ; simp
  | cons i s ih =>
    have hu' : ∀ j ∈ s, MemLp (u j) 2 (volume.restrict K) :=
      fun j hj => hu j (List.mem_cons_of_mem _ hj)
    have hv' : ∀ j ∈ s, MemLp (v j) 2 (volume.restrict K) :=
      fun j hj => hv j (List.mem_cons_of_mem _ hj)
    exact (h i (List.mem_cons_self ..)).add (hu i (List.mem_cons_self ..)) (memLp_list s hu')
      (hv i (List.mem_cons_self ..)) (memLp_list s hv')
      (ih hu' hv' fun j hj => h j (List.mem_cons_of_mem _ hj))

variable [CompleteSpace E] [CompleteSpace F]

public theorem products_weak {K : Set (Point d)} (hK : IsOpen K) (a : Fin d)
    {C : List (Fin d) → Point d → E →L[ℝ] F} {J : List (Fin d) → Point d → E}
    {S : List (List (Fin d) × List (Fin d))} {L : ℝ} (_hL : 0 ≤ L)
    (hCs : ∀ w, ContDiffOn ℝ ∞ (C w) K)
    (hC : ∀ p ∈ S, ∀ x ∈ K, ‖C p.1 x‖ ≤ L ∧ ‖C (a :: p.1) x‖ ≤ L)
    (hCd : ∀ p ∈ S, ∀ x ∈ K, derivCoord a (C p.1) x = C (a :: p.1) x)
    (hJ : ∀ p ∈ S, MemLp (J p.2) 2 (volume.restrict K) ∧
      MemLp (J (a :: p.2)) 2 (volume.restrict K) ∧ Weak K a (J p.2) (J (a :: p.2))) :
    Weak K a (products S C J)
      (products (S.map fun p => (a :: p.1, p.2)) C J +
        products (S.map fun p => (p.1, a :: p.2)) C J) := by
  let u := fun p : List (Fin d) × List (Fin d) => fun x => C p.1 x (J p.2 x)
  let z₁ := fun p : List (Fin d) × List (Fin d) => fun x => C (a :: p.1) x (J p.2 x)
  let z₂ := fun p : List (Fin d) × List (Fin d) => fun x => C p.1 x (J (a :: p.2) x)
  have hu p hp : MemLp (u p) 2 (volume.restrict K) :=
    operator_memLp hK.measurableSet (hCs _).continuousOn (fun x hx => (hC p hp x hx).1)
      (hJ p hp).1
  have h₁ p hp : MemLp (z₁ p) 2 (volume.restrict K) :=
    operator_memLp hK.measurableSet (hCs _).continuousOn (fun x hx => (hC p hp x hx).2)
      (hJ p hp).1
  have h₂ p hp : MemLp (z₂ p) 2 (volume.restrict K) :=
    operator_memLp hK.measurableSet (hCs _).continuousOn (fun x hx => (hC p hp x hx).1)
      (hJ p hp).2.1
  have hw (p : List (Fin d) × List (Fin d)) (hp : p ∈ S) : Weak K a (u p) (z₁ p + z₂ p) := by
    have hd : MemLp (fun x => derivCoord a (C p.1) x (J p.2 x)) 2 (volume.restrict K) := by
      apply MemLp.ae_eq _ (h₁ p hp)
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      simp only [z₁, hCd p hp x hx]
    apply ((hJ p hp).2.2.operate hK (hCs _) (hu p hp) (h₂ p hp) hd).congr EventuallyEq.rfl
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    simp [z₁, z₂, hCd p hp x hx, add_comm]
  have h := weak_list S hu (fun p hp => (h₁ p hp).add (h₂ p hp)) hw
  simpa only [products, List.map_map, ← List.sum_map_add, Function.comp_def, u, z₁, z₂] using h

end BoundaryLayers.NormalJets
