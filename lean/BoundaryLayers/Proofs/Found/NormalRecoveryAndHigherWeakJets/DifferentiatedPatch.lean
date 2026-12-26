/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Found.NormalRecoveryAndHigherWeakJets.Leibniz

/-! Differentiated patch loads and equations, following AKMP L997–1012. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology Matrix.Norms.Elementwise

noncomputable section

namespace BoundaryLayers.NormalJets

variable {d m : ℕ}

@[expose] public def jetGradient (J : List (Fin d) → Field d m) (w : List (Fin d)) :
    FluxField d m := stack (fun i => J (i :: w))

@[expose] public def jetFlux (JG : Fin d → List (Fin d) → Field d m) (w : List (Fin d)) :
    FluxField d m := stack (fun i => JG i w)

@[expose] public def diffLoad (A : Coeff d m) (J : List (Fin d) → Field d m)
    (JG : Fin d → List (Fin d) → Field d m) (w : List (Fin d)) : FluxField d m :=
  jetFlux JG w - products (commSplits w) (coefficientWord A) (jetGradient J)

public theorem jetGradient_mem {K : Set (Point d)} {k : ℕ} {u : Field d m}
    {J : List (Fin d) → Field d m} (hJ : HasWeakJet k K u J)
    {w : List (Fin d)} (hw : w.length < k) : MemLp (jetGradient J w) 2 (volume.restrict K) :=
  (hJ.2.2 w hw).2.1

public theorem jetGradient_weak {K : Set (Point d)} {k : ℕ} {u : Field d m}
    {J : List (Fin d) → Field d m} (hJ : HasWeakJet k K u J)
    {w : List (Fin d)} (hw : w.length + 1 < k) (a : Fin d) :
    Weak K a (jetGradient J w) (jetGradient J (a :: w)) := by
  apply weak_rows (jetGradient_mem hJ (by omega)) (jetGradient_mem hJ (by simp; omega))
  intro i
  simp only [jetGradient, row_stack]
  apply ((HasWeakJet.represents hJ (i :: w) (by simp; omega))).successor
  apply (HasWeakJet.represents hJ (i :: a :: w) (by simp; omega)).perm
  exact List.Perm.swap _ _ _

public theorem jetFlux_mem {K : Set (Point d)} {k : ℕ} {G : FluxField d m}
    {JG : Fin d → List (Fin d) → Field d m}
    (hG : ∀ i, HasWeakJet k K (fluxRow G i) (JG i)) {w : List (Fin d)} (hw : w.length ≤ k) :
    MemLp (jetFlux JG w) 2 (volume.restrict K) :=
  (stack_memLp fun i => (hG i).2.1 w hw).1

public theorem jetFlux_weak {K : Set (Point d)} {k : ℕ} {G : FluxField d m}
    {JG : Fin d → List (Fin d) → Field d m}
    (hG : ∀ i, HasWeakJet k K (fluxRow G i) (JG i)) {w : List (Fin d)} (hw : w.length < k)
    (a : Fin d) : Weak K a (jetFlux JG w) (jetFlux JG (a :: w)) := by
  apply weak_rows (jetFlux_mem hG hw.le) (jetFlux_mem hG (by simpa using hw))
  intro i
  simp only [jetFlux, row_stack]
  exact (HasWeakJet.represents (hG i) w hw.le).successor
    (HasWeakJet.represents (hG i) (a :: w) (by simpa using hw))

public theorem products_append {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (s t : List (List (Fin d) × List (Fin d)))
    (C : List (Fin d) → Point d → E →L[ℝ] F) (J : List (Fin d) → Point d → E) :
    products (s ++ t) C J = products s C J + products t C J := by
  simp only [products, List.map_append, List.sum_append]

public theorem products_main (A : Coeff d m) (J : List (Fin d) → Field d m)
    (w : List (Fin d)) :
    products (splits w) (coefficientWord A) (jetGradient J) =
      products (commSplits w) (coefficientWord A) (jetGradient J) +
        actOnGradient A (jetGradient J w) := by
  rw [splits_append, products_append]
  congr 1
  funext x
  simp only [products, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    coefficientWord_nil, Function.comp_apply, tensor_apply]

public theorem mem_comm_length {w : List (Fin d)} {p : List (Fin d) × List (Fin d)}
    (hp : p ∈ commSplits w) : p.1.length + p.2.length = w.length ∧ p.2.length < w.length := by
  have h := mem_splits_length (w := w) (p := p) (by rw [splits_append]; exact List.mem_append_left _ hp)
  have hh := List.length_pos_iff.mpr (commSplits_nonempty hp)
  exact ⟨h, by omega⟩

public theorem comm_length (w : List (Fin d)) : (commSplits w).length ≤ 2 ^ w.length := by
  have h := splits_length w
  rw [splits_append, List.length_append] at h
  omega

private theorem row_weak {K : Set (Point d)} {a i : Fin d} {G H : FluxField d m}
    (hw : Weak K a G H) : Weak K a (fluxRow G i) (fluxRow H i) := by
  intro v hv
  have hs : tsupport (fun x => (rowMap i).adjoint (v x)) ⊆ tsupport v :=
    closure_mono fun x hx hz => hx (show (rowMap i).adjoint (v x) = 0 by rw [hz, map_zero])
  have ht : Test K (fun x => (rowMap i).adjoint (v x)) :=
    ⟨(rowMap i).adjoint.contDiff.comp hv.1,
      hv.2.1.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hv.2.2⟩
  have h := hw _ ht
  have hd (x : Point d) : derivCoord a (fun y => (rowMap i).adjoint (v y)) x =
      (rowMap i).adjoint (derivCoord a v x) := by
    have h' := (rowMap i).adjoint.hasFDerivAt.comp x (hv.1.differentiable (by simp) x).hasFDerivAt
    change fderiv ℝ ((rowMap i).adjoint ∘ v) x (basis a) = _
    rw [h'.fderiv]
    rfl
  change (∫ x in K, inner ℝ (rowMap i (G x)) (derivCoord a v x)) =
    -(∫ x in K, inner ℝ (rowMap i (H x)) (v x))
  simpa only [hd, ContinuousLinearMap.adjoint_inner_right] using h

private theorem weak_sub {K : Set (Point d)} {a : Fin d}
    {u v g h : FluxField d m}
    (hu : MemLp u 2 (volume.restrict K)) (hv : MemLp v 2 (volume.restrict K))
    (hg : MemLp g 2 (volume.restrict K)) (hh : MemLp h 2 (volume.restrict K))
    (h₁ : Weak K a u g) (h₂ : Weak K a v h) : Weak K a (u - v) (g - h) := by
  intro φ hφ
  simp only [Pi.sub_apply, inner_sub_left]
  rw [integral_sub (pairing_integrable hu ((hφ.deriv a).memLp _))
      (pairing_integrable hv ((hφ.deriv a).memLp _)),
    integral_sub (pairing_integrable hg (hφ.memLp _)) (pairing_integrable hh (hφ.memLp _)),
    h₁ φ hφ, h₂ φ hφ]
  ring


public theorem jetGradient_bound {K : Set (Point d)} {k : ℕ} {J : List (Fin d) → Field d m}
    {T : ℝ} (hJ : ∀ w, w.length ≤ k → LpBound 2 (volume.restrict K) (J w) T)
    {w : List (Fin d)} (hw : w.length < k) :
    LpBound 2 (volume.restrict K) (jetGradient J w) (d * T) := by
  have h := stack_memLp (fun i => by
    simpa only [exponent_two] using (hJ (i :: w) (by simpa using hw)).1)
  refine ⟨?_, h.2.trans ?_⟩
  · rw [exponent_two]
    exact h.1
  calc
    _ ≤ ∑ _ : Fin d, T := Finset.sum_le_sum fun i _ => (hJ (i :: w) (by simpa using hw)).2
    _ = _ := by simp

public theorem jetFlux_bound {K : Set (Point d)} {k : ℕ}
    {JG : Fin d → List (Fin d) → Field d m} {T : ℝ}
    (hJ : ∀ i w, w.length ≤ k → LpBound 2 (volume.restrict K) (JG i w) T)
    {w : List (Fin d)} (hw : w.length ≤ k) :
    LpBound 2 (volume.restrict K) (jetFlux JG w) (d * T) := by
  have h := stack_memLp (fun i => by simpa only [exponent_two] using (hJ i w hw).1)
  refine ⟨?_, h.2.trans ?_⟩
  · rw [exponent_two]
    exact h.1
  calc
    _ ≤ ∑ _ : Fin d, T := Finset.sum_le_sum fun i _ => (hJ i w hw).2
    _ = _ := by simp

public theorem commutator_bound {K : Set (Point d)} (hK : IsOpen K) {k : ℕ} {M T : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) {A : Coeff d m} (hA : SmoothCoeffNear K A)
    (hb : ScaledCoeffBound k 1 K M A) {J : List (Fin d) → Field d m}
    (hJ : ∀ w, w.length ≤ k → LpBound 2 (volume.restrict K) (J w) T)
    {w : List (Fin d)} (hw : w.length ≤ k) :
    LpBound 2 (volume.restrict K) (products (commSplits w) (coefficientWord A) (jetGradient J))
      (2 ^ k * ((matrixOp (I := Fin d × Fin m) (J := Fin d × Fin m)).opNorm * M * (d * T))) := by
  let L := (matrixOp (I := Fin d × Fin m) (J := Fin d × Fin m)).opNorm * M
  have hL : 0 ≤ L := mul_nonneg (matrixOp (I := Fin d × Fin m) (J := Fin d × Fin m)).opNorm_nonneg hM
  have h := products_bound (S := commSplits w) hK hL
    (fun p _ => (coefficientWord_smooth hK hA p.1).continuousOn)
    (fun p hp x hx => coefficientWord_bound hK hA hM hb (by
      have hh := (mem_comm_length hp).1; omega) hx)
    (J := jetGradient J)
    (fun p hp => jetGradient_bound hJ (lt_of_lt_of_le (mem_comm_length hp).2 hw))
  refine ⟨h.1, h.2.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg hL (mul_nonneg (Nat.cast_nonneg d) hT))
  have hh : (commSplits w).length ≤ 2 ^ k :=
    (comm_length w).trans (Nat.pow_le_pow_right (by decide) hw)
  exact_mod_cast hh

public theorem commutator_deriv_bound {K : Set (Point d)} (hK : IsOpen K) {k : ℕ} {M T : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) {A : Coeff d m} (hA : SmoothCoeffNear K A)
    (hb : ScaledCoeffBound k 1 K M A) {J : List (Fin d) → Field d m}
    (hJ : ∀ w, w.length ≤ k → LpBound 2 (volume.restrict K) (J w) T)
    {w : List (Fin d)} (hw : w.length < k) (a : Fin d) :
    let C := coefficientWord A
    let L := (matrixOp (I := Fin d × Fin m) (J := Fin d × Fin m)).opNorm * M
    LpBound 2 (volume.restrict K)
      (products ((commSplits w).map fun p => (a :: p.1, p.2)) C (jetGradient J) +
        products ((commSplits w).map fun p => (p.1, a :: p.2)) C (jetGradient J))
      (2 * 2 ^ k * (L * (d * T))) := by
  intro C L
  have hL : 0 ≤ L := mul_nonneg (matrixOp (I := Fin d × Fin m) (J := Fin d × Fin m)).opNorm_nonneg hM
  have h (s : List (List (Fin d) × List (Fin d))) (hs : s.length = (commSplits w).length)
      (hp : ∀ p ∈ s, p.1.length ≤ k ∧ p.2.length < k) :
      LpBound 2 (volume.restrict K) (products s C (jetGradient J)) (2 ^ k * (L * (d * T))) := by
    have hh := products_bound (S := s) hK hL
      (fun p _ => (coefficientWord_smooth hK hA p.1).continuousOn)
      (fun p hm x hx => coefficientWord_bound hK hA hM hb (hp p hm).1 hx)
      (J := jetGradient J) (fun p hm => jetGradient_bound hJ (hp p hm).2)
    refine ⟨hh.1, hh.2.trans ?_⟩
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg hL (mul_nonneg (Nat.cast_nonneg d) hT))
    rw [hs]
    exact_mod_cast (comm_length w).trans (Nat.pow_le_pow_right (by decide) hw.le)
  have h₁ := h ((commSplits w).map fun p => (a :: p.1, p.2)) (by simp) (fun p hp => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hp
    have hh := mem_comm_length hs
    simp
    omega)
  have h₂ := h ((commSplits w).map fun p => (p.1, a :: p.2)) (by simp) (fun p hp => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hp
    have hh := mem_comm_length hs
    simp
    omega)
  convert bound_add h₁ h₂ using 1
  ring


@[expose] public def diffLoadDeriv (A : Coeff d m) (J : List (Fin d) → Field d m)
    (JG : Fin d → List (Fin d) → Field d m) (w : List (Fin d)) (a : Fin d) : FluxField d m :=
  jetFlux JG (a :: w) -
    (products ((commSplits w).map fun p => (a :: p.1, p.2)) (coefficientWord A) (jetGradient J) +
      products ((commSplits w).map fun p => (p.1, a :: p.2)) (coefficientWord A) (jetGradient J))

public theorem diffLoad_bound {K : Set (Point d)} (hK : IsOpen K) {k : ℕ} {M T : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) {A : Coeff d m} (hA : SmoothCoeffNear K A)
    (hb : ScaledCoeffBound k 1 K M A) {J : List (Fin d) → Field d m}
    {JG : Fin d → List (Fin d) → Field d m}
    (hJ : ∀ w, w.length ≤ k → LpBound 2 (volume.restrict K) (J w) T)
    (hG : ∀ i w, w.length ≤ k → LpBound 2 (volume.restrict K) (JG i w) T)
    {w : List (Fin d)} (hw : w.length ≤ k) :
    LpBound 2 (volume.restrict K) (diffLoad A J JG w)
      (d * T + 2 ^ k * ((matrixOp (I := Fin d × Fin m) (J := Fin d × Fin m)).opNorm * M * (d * T))) :=
  bound_sub (jetFlux_bound hG hw) (commutator_bound hK hM hT hA hb hJ hw)

public theorem diffLoadDeriv_bound {K : Set (Point d)} (hK : IsOpen K) {k : ℕ} {M T : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) {A : Coeff d m} (hA : SmoothCoeffNear K A)
    (hb : ScaledCoeffBound k 1 K M A) {J : List (Fin d) → Field d m}
    {JG : Fin d → List (Fin d) → Field d m}
    (hJ : ∀ w, w.length ≤ k → LpBound 2 (volume.restrict K) (J w) T)
    (hG : ∀ i w, w.length ≤ k → LpBound 2 (volume.restrict K) (JG i w) T)
    {w : List (Fin d)} (hw : w.length < k) (a : Fin d) :
    LpBound 2 (volume.restrict K) (diffLoadDeriv A J JG w a)
      (d * T + 2 * 2 ^ k * ((matrixOp (I := Fin d × Fin m) (J := Fin d × Fin m)).opNorm * M * (d * T))) :=
  bound_sub (jetFlux_bound hG (by simpa using hw))
    (commutator_deriv_bound hK hM hT hA hb hJ hw a)

public theorem diffLoad_weak {K : Set (Point d)} (hK : IsOpen K) {k : ℕ} {M T : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) {A : Coeff d m} (hA : SmoothCoeffNear K A)
    (hb : ScaledCoeffBound k 1 K M A) {u : Field d m} {J : List (Fin d) → Field d m}
    {G : FluxField d m} {JG : Fin d → List (Fin d) → Field d m}
    (hJu : HasWeakJet k K u J) (hJG : ∀ i, HasWeakJet k K (fluxRow G i) (JG i))
    (hJ : ∀ w, w.length ≤ k → LpBound 2 (volume.restrict K) (J w) T)
    (_hG : ∀ i w, w.length ≤ k → LpBound 2 (volume.restrict K) (JG i w) T)
    {w : List (Fin d)} (hw : w.length < k) (a : Fin d) :
    Weak K a (diffLoad A J JG w) (diffLoadDeriv A J JG w a) := by
  let C := coefficientWord A
  let L := (matrixOp (I := Fin d × Fin m) (J := Fin d × Fin m)).opNorm * M
  have hL : 0 ≤ L := mul_nonneg (matrixOp (I := Fin d × Fin m) (J := Fin d × Fin m)).opNorm_nonneg hM
  have h := products_weak (C := C) (J := jetGradient J) (S := commSplits w)
    hK a hL (coefficientWord_smooth hK hA)
    (fun p hp x hx => by
      have hh := mem_comm_length hp
      exact ⟨coefficientWord_bound hK hA hM hb (by omega) hx,
        coefficientWord_bound hK hA hM hb (w := a :: p.1) (by simp; omega) hx⟩)
    (fun p _ x hx => coefficientWord_deriv hK hA p.1 a hx)
    (fun p hp => by
      have hh := mem_comm_length hp
      exact ⟨jetGradient_mem hJu (by omega), jetGradient_mem hJu (by simp; omega),
        jetGradient_weak hJu (by omega) a⟩)
  exact weak_sub (jetFlux_mem hJG hw.le)
    (by simpa only [exponent_two] using (commutator_bound hK hM hT hA hb hJ hw.le).1)
    (jetFlux_mem hJG (by simpa using hw))
    (by simpa only [exponent_two] using (commutator_deriv_bound hK hM hT hA hb hJ hw a).1)
    (jetFlux_weak hJG hw a) h

public theorem diffLoad_gradient {K : Set (Point d)} (hK : IsOpen K) {k : ℕ} {M T : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) {A : Coeff d m} (hA : SmoothCoeffNear K A)
    (hb : ScaledCoeffBound k 1 K M A) {u : Field d m} {J : List (Fin d) → Field d m}
    {G : FluxField d m} {JG : Fin d → List (Fin d) → Field d m}
    (hJu : HasWeakJet k K u J) (hJG : ∀ i, HasWeakJet k K (fluxRow G i) (JG i))
    (hJ : ∀ w, w.length ≤ k → LpBound 2 (volume.restrict K) (J w) T)
    (hG : ∀ i w, w.length ≤ k → LpBound 2 (volume.restrict K) (JG i w) T)
    {w : List (Fin d)} (hw : w.length < k) (i : Fin d) :
    HasWeakGradientOn K (fluxRow (diffLoad A J JG w) i)
      (stack fun a => fluxRow (diffLoadDeriv A J JG w a) i) := by
  have h := (diffLoad_bound hK hM hT hA hb hJ hG hw.le).1
  have h' (a : Fin d) := (diffLoadDeriv_bound hK hM hT hA hb hJ hG hw a).1
  rw [exponent_two] at h
  have hh (a : Fin d) : MemLp (diffLoadDeriv A J JG w a) 2 (volume.restrict K) := by
    simpa only [exponent_two] using h' a
  apply weak_gradient (row_memLp h i) (stack_memLp fun a => row_memLp (hh a) i).1
  intro a
  rw [row_stack]
  exact row_weak (diffLoad_weak hK hM hT hA hb hJu hJG hJ hG hw a)


@[expose] public def netFlux (A : Coeff d m) (J : List (Fin d) → Field d m)
    (JG : Fin d → List (Fin d) → Field d m) (w : List (Fin d)) : FluxField d m :=
  products (splits w) (coefficientWord A) (jetGradient J) - jetFlux JG w

public theorem netFlux_eq (A : Coeff d m) (J : List (Fin d) → Field d m)
    (JG : Fin d → List (Fin d) → Field d m) (w : List (Fin d)) :
    netFlux A J JG w = actOnGradient A (jetGradient J w) - diffLoad A J JG w := by
  rw [netFlux, products_main, diffLoad]
  abel

private theorem all_products_bound {K : Set (Point d)} (hK : IsOpen K) {k : ℕ} {M T : ℝ}
    (hM : 0 ≤ M) {A : Coeff d m} (hA : SmoothCoeffNear K A)
    (hb : ScaledCoeffBound k 1 K M A) {J : List (Fin d) → Field d m}
    (hJ : ∀ w, w.length ≤ k → LpBound 2 (volume.restrict K) (J w) T)
    {w : List (Fin d)} (hw : w.length < k) :
    MemLp (products (splits w) (coefficientWord A) (jetGradient J)) 2 (volume.restrict K) := by
  let L := (matrixOp (I := Fin d × Fin m) (J := Fin d × Fin m)).opNorm * M
  have hL : 0 ≤ L := mul_nonneg (matrixOp (I := Fin d × Fin m) (J := Fin d × Fin m)).opNorm_nonneg hM
  have h := products_bound (S := splits w) hK hL
    (fun p _ => (coefficientWord_smooth hK hA p.1).continuousOn)
    (fun p hp x hx => coefficientWord_bound hK hA hM hb (by
      have hh := mem_splits_length hp; omega) hx)
    (J := jetGradient J)
    (fun p hp => jetGradient_bound hJ (by have hh := mem_splits_length hp; omega))
  simpa only [exponent_two] using h.1

public theorem netFlux_mem {K : Set (Point d)} (hK : IsOpen K) {k : ℕ} {M T : ℝ}
    (hM : 0 ≤ M) {A : Coeff d m} (hA : SmoothCoeffNear K A)
    (hb : ScaledCoeffBound k 1 K M A) {J : List (Fin d) → Field d m}
    (hJ : ∀ w, w.length ≤ k → LpBound 2 (volume.restrict K) (J w) T)
    {G : FluxField d m} {JG : Fin d → List (Fin d) → Field d m}
    (hJG : ∀ i, HasWeakJet k K (fluxRow G i) (JG i))
    {w : List (Fin d)} (hw : w.length < k) :
    MemLp (netFlux A J JG w) 2 (volume.restrict K) :=
  (all_products_bound hK hM hA hb hJ hw).sub (jetFlux_mem hJG hw.le)

public theorem netFlux_weak {K : Set (Point d)} (hK : IsOpen K) {k : ℕ} {M T : ℝ}
    (hM : 0 ≤ M) {A : Coeff d m} (hA : SmoothCoeffNear K A)
    (hb : ScaledCoeffBound k 1 K M A) {u : Field d m} {J : List (Fin d) → Field d m}
    {G : FluxField d m} {JG : Fin d → List (Fin d) → Field d m}
    (hJu : HasWeakJet k K u J) (hJG : ∀ i, HasWeakJet k K (fluxRow G i) (JG i))
    (hJ : ∀ w, w.length ≤ k → LpBound 2 (volume.restrict K) (J w) T)
    {w : List (Fin d)} (hw : w.length + 1 < k) (a : Fin d) :
    Weak K a (netFlux A J JG w) (netFlux A J JG (a :: w)) := by
  let C := coefficientWord A
  let L := (matrixOp (I := Fin d × Fin m) (J := Fin d × Fin m)).opNorm * M
  have hL : 0 ≤ L := mul_nonneg (matrixOp (I := Fin d × Fin m) (J := Fin d × Fin m)).opNorm_nonneg hM
  have h := products_weak (C := C) (J := jetGradient J) (S := splits w)
    hK a hL (coefficientWord_smooth hK hA)
    (fun p hp x hx => by
      have hh := mem_splits_length hp
      exact ⟨coefficientWord_bound hK hA hM hb (by omega) hx,
        coefficientWord_bound hK hA hM hb (w := a :: p.1) (by simp; omega) hx⟩)
    (fun p _ x hx => coefficientWord_deriv hK hA p.1 a hx)
    (fun p hp => by
      have hh := mem_splits_length hp
      exact ⟨jetGradient_mem hJu (by omega), jetGradient_mem hJu (by simp; omega),
        jetGradient_weak hJu (by omega) a⟩)
  have hh : Weak K a (products (splits w) C (jetGradient J))
      (products (splits (a :: w)) C (jetGradient J)) := by
    simpa only [splits, products_append] using h
  exact weak_sub (all_products_bound hK hM hA hb hJ (by omega)) (jetFlux_mem hJG (by omega))
    (all_products_bound hK hM hA hb hJ (by simp; omega)) (jetFlux_mem hJG (by simp; omega))
    (hh) (jetFlux_weak hJG (by omega) a)


private theorem weak_test {q : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {flat : Bool} {R : ℝ} {a : Fin (q + 1)}
    {u g v : Point (q + 1) → E}
    (hu : MemLp u 2 (volume.restrict (flatRegion q flat ∩ Metric.ball 0 R)))
    (hg : MemLp g 2 (volume.restrict (flatRegion q flat ∩ Metric.ball 0 R)))
    (hw : Weak (flatRegion q flat ∩ Metric.ball 0 R) a u g) (hv : Test (Metric.ball 0 R) v)
    (ha : FlatShift q flat a ∨ tsupport v ⊆ flatRegion q flat) :
    (∫ x in flatRegion q flat ∩ Metric.ball 0 R, inner ℝ (u x) (derivCoord a v x)) =
      -(∫ x in flatRegion q flat ∩ Metric.ball 0 R, inner ℝ (g x) (v x)) := by
  rcases ha with ha | ha
  · exact hw.flat_test ha hu hg hv
  · exact hw _ ⟨hv.1, hv.2.1, subset_inter ha hv.2.2⟩

private theorem weak_flux_test {q : ℕ} {flat : Bool} {R : ℝ} {a : Fin (q + 1)}
    {P Q : FluxField (q + 1) m} {v : Field (q + 1) m}
    (hv : Test (Metric.ball 0 R) v)
    (ha : FlatShift q flat a ∨ tsupport v ⊆ flatRegion q flat)
    (hP : MemLp P 2 (volume.restrict (flatRegion q flat ∩ Metric.ball 0 R)))
    (hQ : MemLp Q 2 (volume.restrict (flatRegion q flat ∩ Metric.ball 0 R)))
    (h : Weak (flatRegion q flat ∩ Metric.ball 0 R) a P Q) :
    (∫ x in flatRegion q flat ∩ Metric.ball 0 R, inner ℝ (P x) (gradVec (derivCoord a v) x)) =
      -(∫ x in flatRegion q flat ∩ Metric.ball 0 R, inner ℝ (Q x) (gradVec v x)) := by
  rw [row_pair_integral hP (grad_memLp (hv.deriv a) _),
    row_pair_integral hQ (grad_memLp hv _), ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [grad_row]
  rw [deriv_comm hv.1 j a]
  exact weak_test (row_memLp hP j) (row_memLp hQ j) (row_weak h) (hv.deriv j)
    (ha.imp_right fun hr => (tsupport_fderiv_apply_subset (f := v) ℝ (basis j)).trans hr)

public theorem differentiated_equation {q m k : ℕ} {flat : Bool} {R M T : ℝ}
    {bc : BoundaryCondition} {A : Coeff (q + 1) m} {f u : Field (q + 1) m}
    {G W : FluxField (q + 1) m} {J Jf : List (Fin (q + 1)) → Field (q + 1) m}
    {JG : Fin (q + 1) → List (Fin (q + 1)) → Field (q + 1) m}
    (hM : 0 ≤ M) (_hT : 0 ≤ T)
    (hA : SmoothCoeffNear (closure (flatRegion q flat) ∩ Metric.ball 0 R) A)
    (hb : ScaledCoeffBound k 1 (flatRegion q flat ∩ Metric.ball 0 R) M A)
    (he : PatchWeakEquation bc (flatRegion q flat) 0 R A f G u W)
    (hJ : HasWeakJet k (flatRegion q flat ∩ Metric.ball 0 R) u J)
    (hJf : HasWeakJet k (flatRegion q flat ∩ Metric.ball 0 R) f Jf)
    (hJG : ∀ i, HasWeakJet k (flatRegion q flat ∩ Metric.ball 0 R) (fluxRow G i) (JG i))
    (hJB : ∀ w, w.length ≤ k → LpBound 2 (volume.restrict (flatRegion q flat ∩ Metric.ball 0 R)) (J w) T)
    (hW : jetGradient J [] =ᵐ[volume.restrict (flatRegion q flat ∩ Metric.ball 0 R)] W)
    (w : List (Fin (q + 1))) (hw : w.length < k)
    (v : Field (q + 1) m) (hv : EnergyTest bc (flatRegion q flat) v)
    (hvB : tsupport v ⊆ Metric.ball 0 R)
    (hface : (∀ a ∈ w, FlatShift q flat a) ∨ tsupport v ⊆ flatRegion q flat) :
    (∫ x in flatRegion q flat ∩ Metric.ball 0 R, inner ℝ (netFlux A J JG w x) (gradVec v x)) =
      ∫ x in flatRegion q flat ∩ Metric.ball 0 R, inner ℝ (Jf w x) (v x) := by
  let D := flatRegion q flat
  let K := D ∩ Metric.ball 0 R
  let μ := volume.restrict K
  have hK : IsOpen K := (flat_open flat).inter Metric.isOpen_ball
  have hs : SmoothCoeffNear K A := by
    intro i j α β
    obtain ⟨U, ho, hu, h⟩ := hA i j α β
    exact ⟨U, ho, (inter_subset_inter_left _ subset_closure).trans hu, h⟩
  induction w generalizing v with
  | nil =>
    have hG : jetFlux JG [] =ᵐ[μ] G := by
      have hh := ae_all_iff.mpr (fun i => (hJG i).1)
      filter_upwards [hh] with x hx
      ext ⟨i, α⟩
      exact congrArg (fun z : Value m => z α) (hx i)
    have h := (he.2.2 v hv hvB)
    have heq : netFlux A J JG [] =ᵐ[μ] actOnGradient A W - G := by
      filter_upwards [hW, hG] with x hx hy
      simp only [netFlux, splits, products, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, coefficientWord_nil, Pi.sub_apply, Function.comp_apply]
      rw [tensor_apply]
      have hAA : actOnGradient A (jetGradient J []) x = actOnGradient A W x := by
        rw [← tensor_apply, ← tensor_apply, hx]
      rw [hAA, hy]
    rw [integral_congr_ae (heq.mono fun x hx => congrArg (fun y => inner ℝ y (gradVec v x)) hx)]
    simp only [Pi.sub_apply, inner_sub_left]
    have h₁ : Integrable (fun x => inner ℝ (actOnGradient A W x) (gradVec v x)) μ := h.1
    rw [integral_sub h₁ h.2.2.1]
    have hf := (hJf.1.mono fun x hx => congrArg (fun y => inner ℝ y (v x)) hx)
    rw [integral_congr_ae hf]
    unfold volumeLoad at h
    have hh := h.2.2.2
    change (∫ x, inner ℝ (actOnGradient A W x) (gradVec v x) ∂μ) =
      (∫ x, inner ℝ (f x) (v x) ∂μ) + (∫ x, inner ℝ (G x) (gradVec v x) ∂μ) at hh
    change _ = (∫ x, inner ℝ (f x) (v x) ∂μ)
    linarith only [hh]
  | cons a w ih =>
    have hl : w.length + 1 < k := hw
    let ht : Test (Metric.ball 0 R) v := ⟨hv.1, hv.2.1, hvB⟩
    have ht' := ht.deriv a
    have hsub := tsupport_fderiv_apply_subset (f := v) ℝ (basis a)
    have hf' : (∀ b ∈ w, FlatShift q flat b) ∨ tsupport (derivCoord a v) ⊆ D :=
      hface.imp (fun h b hb => h b (List.mem_cons_of_mem _ hb)) (fun h => hsub.trans h)
    have ha : FlatShift q flat a ∨ tsupport v ⊆ D :=
      hface.imp_left (fun h => h a (List.mem_cons_self ..))
    have hh := ih (by omega) _ ⟨ht'.1, ht'.2.1, fun h => hsub.trans (hv.2.2 h)⟩ ht'.2.2 hf'
    have hp := weak_flux_test ht ha
      (netFlux_mem hK hM hs hb hJB hJG (w := w) (by omega))
      (netFlux_mem hK hM hs hb hJB hJG (w := a :: w) hw)
      (netFlux_weak hK hM hs hb hJ hJG hJB hl a)
    have hff := weak_test (hJf.2.1 w (by omega)) (hJf.2.1 (a :: w) hw.le)
      ((HasWeakJet.represents hJf w (by omega)).successor
        (HasWeakJet.represents hJf (a :: w) hw.le)) ht ha
    rw [hp, hff] at hh
    exact neg_inj.mp hh

end BoundaryLayers.NormalJets
