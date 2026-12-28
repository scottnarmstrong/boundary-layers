/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Layer.Basic
import BoundaryLayers.Proofs.Regularity.Continuation.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The generator of a smooth family of layers is a smooth family with polynomial bounds
(used for the energy graphs with parameters). -/

open ContinuousLinearMap
open scoped ContDiff

namespace BoundaryLayers

namespace RegLayer

open RegContinuation

/-- Sum of the exponents up to order `j`. -/
def sm (a : ℕ → ℕ) (j : ℕ) : ℕ := ∑ i ∈ Finset.range (j + 1), a i

/-- Exponents of a product. -/
def eC (a b : ℕ → ℕ) (j : ℕ) : ℕ := sm a j + sm b j + j

/-- Exponents of a sum. -/
def eA (a b : ℕ → ℕ) (j : ℕ) : ℕ := sm a j + sm b j + 1

/-- Exponents of the inverse of a family with exponents `a` whose inverse is bounded by `K ^ m`. -/
def eI (a : ℕ → ℕ) (m : ℕ) : ℕ → ℕ
  | 0 => m
  | n + 1 => 3 * eI a m n + sm a (n + 1) + 2 * n + 1

theorem le_sm (a : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) : a i ≤ sm a j :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le h))

section General

variable {E V V' V'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [NormedAddCommGroup V''] [NormedSpace ℝ V'']
  {S : Set E} {K : ℝ} {a b : ℕ → ℕ}

theorem pb_bd {f : E → V} (hf : PowerBound S K a f) (hK : 1 ≤ K) (n : ℕ) :
    Bd S K n (sm a n) f :=
  Bd.of_powerBound hf subset_rfl hK fun _ hj => le_sm a hj

theorem pb_of_bd {f : E → V} (h : ∀ n, Bd S K n (a n) f) : PowerBound S K a f :=
  ⟨contDiffOn_infty.2 fun n => (h n).1, fun j x hx => (h j).2 j le_rfl x hx⟩

theorem pb_mono {f : E → V} (hf : PowerBound S K a f) (hK : 1 ≤ K) (h : ∀ j, a j ≤ b j) :
    PowerBound S K b f :=
  ⟨hf.1, fun j x hx => (hf.2 j x hx).trans (pow_le_pow_right₀ hK (h j))⟩

theorem pb_const (c : V) (hc : ‖c‖ ≤ 1) :
    PowerBound S K (fun _ => 0) (fun _ : E => c) := by
  refine ⟨contDiffOn_const, fun j x _ => ?_⟩
  rw [pow_zero]
  cases j with
  | zero => rwa [norm_iteratedFDeriv_zero]
  | succ i =>
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i), Pi.zero_apply, norm_zero]
    exact zero_le_one

theorem bd_clm {f : E → V} {n c : ℕ} (L : V →L[ℝ] V') (hL : ‖L‖ ≤ 1) (hS : IsOpen S)
    (hf : Bd S K n c f) : Bd S K n c (fun x => L (f x)) := by
  refine ⟨L.contDiff.comp_contDiffOn hf.1, fun j hj x hx => ?_⟩
  have hj' : (j : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast hj
  have h := L.norm_iteratedFDeriv_comp_left (N := n) (n := j)
    (hf.1.contDiffAt (hS.mem_nhds hx)) hj'
  exact h.trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans (hf.2 j hj x hx))

theorem bd_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {g : E → V →L[ℝ] V'}
    {f : E → X →L[ℝ] V}
    {n c c₁ c₂ : ℕ} (hg : Bd S K n c₁ g) (hf : Bd S K n c₂ f) (hS : IsOpen S) (hK : 2 ≤ K)
    (hc : c₁ + c₂ + n ≤ c) : Bd S K n c (fun x => (g x).comp (f x)) :=
  hg.bilin (compL ℝ X V V') (norm_compL_le ℝ X V V') hf hS hK hc

theorem pb_clm {f : E → V} (L : V →L[ℝ] V') (hL : ‖L‖ ≤ 1) (hS : IsOpen S)
    (hf : PowerBound S K a f) : PowerBound S K a (fun x => L (f x)) := by
  refine ⟨L.contDiff.comp_contDiffOn hf.1, fun j x hx => ?_⟩
  have h := L.norm_iteratedFDeriv_comp_left (N := ∞) (n := j)
    (hf.1.contDiffAt (hS.mem_nhds hx)) (by exact_mod_cast le_top)
  exact h.trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans (hf.2 j x hx))

theorem pb_add {f g : E → V} (hf : PowerBound S K a f) (hg : PowerBound S K b g)
    (hS : IsOpen S) (hK : 2 ≤ K) : PowerBound S K (eA a b) (fun x => f x + g x) :=
  have hK1 : (1 : ℝ) ≤ K := by linarith
  pb_of_bd fun n => (pb_bd hf hK1 n).add (pb_bd hg hK1 n) hS hK
    (by unfold eA; omega) (by unfold eA; omega)

theorem pb_sub {f g : E → V} (hf : PowerBound S K a f) (hg : PowerBound S K b g)
    (hS : IsOpen S) (hK : 2 ≤ K) : PowerBound S K (eA a b) (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]
  refine pb_add hf (pb_clm (-ContinuousLinearMap.id ℝ V) ?_ hS hg) hS hK
  rw [norm_neg]
  exact norm_id_le

theorem pb_bilin {f : E → V} {g : E → V'} (B : V →L[ℝ] V' →L[ℝ] V'') (hB : ‖B‖ ≤ 1)
    (hf : PowerBound S K a f) (hg : PowerBound S K b g) (hS : IsOpen S) (hK : 2 ≤ K) :
    PowerBound S K (eC a b) (fun x => B (f x) (g x)) :=
  have hK1 : (1 : ℝ) ≤ K := by linarith
  pb_of_bd fun n => (pb_bd hf hK1 n).bilin B hB (pb_bd hg hK1 n) hS hK le_rfl

end General

section Algebra

variable {E R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedRing R] [NormedAlgebra ℝ R]
  [CompleteSpace R] {S : Set E} {K : ℝ} {a : ℕ → ℕ}

theorem pb_inverse {A : E → R} {m : ℕ} (hA : PowerBound S K a A) (hS : IsOpen S) (hK : 2 ≤ K)
    (hu : ∀ x ∈ S, IsUnit (A x)) (hb : ∀ x ∈ S, ‖Ring.inverse (A x)‖ ≤ K ^ m) :
    PowerBound S K (eI a m) (fun x => Ring.inverse (A x)) := by
  have hK1 : (1 : ℝ) ≤ K := by linarith
  set f : E → R := fun x => Ring.inverse (A x) with hf
  have hd : ∀ x ∈ S, HasFDerivAt f
      ((-mulLeftRight ℝ R (f x) (f x)).comp (fderiv ℝ A x)) x := by
    intro x hx
    obtain ⟨u, hux⟩ := hu x hx
    have hfu : f x = ↑u⁻¹ := by
      simp only [hf, ← hux, Ring.inverse_unit]
    have hA' : HasFDerivAt A (fderiv ℝ A x) x :=
      ((hA.1.contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) u
    rw [hux, ← hfu] at hi
    exact hi.comp x hA'
  have hM : ‖ContinuousLinearMap.mul ℝ R‖ ≤ 1 := opNorm_mul_le ℝ R
  have hM' : ‖(ContinuousLinearMap.mul ℝ R).flip‖ ≤ 1 := by rwa [opNorm_flip]
  have main : ∀ n, Bd S K n (eI a m n) f := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, fun j hj x hx => ?_⟩
      · rw [Nat.cast_zero, contDiffOn_zero]
        exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
      · obtain rfl := Nat.le_zero.1 hj
        rw [norm_iteratedFDeriv_zero]
        exact hb x hx
    | succ n ih =>
      have hq : m ≤ eI a m (n + 1) := by
        have : ∀ k, m ≤ eI a m k := by
          intro k
          induction k with
          | zero => exact le_rfl
          | succ k hk => simp only [eI]; omega
        exact this _
      refine Bd.of_fderiv (fun x hx => (hb x hx).trans (pow_le_pow_right₀ hK1 hq))
        (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) ?_ hS
      have hdA : Bd S K n (sm a (n + 1)) (fderiv ℝ A) := (pb_bd hA hK1 (n + 1)).fderiv hS
      have hl := bd_clm (ContinuousLinearMap.mul ℝ R) hM hS ih
      have hr : Bd S K n (eI a m n) (fun x => (ContinuousLinearMap.mul ℝ R).flip (f x)) :=
        bd_clm (V := R) (V' := R →L[ℝ] R) (ContinuousLinearMap.mul ℝ R).flip hM' hS ih
      have h1 := bd_comp hl hdA hS hK
        (c := eI a m n + sm a (n + 1) + n) le_rfl
      have h2 := bd_comp hr h1 hS hK
        (c := eI a m n + (eI a m n + sm a (n + 1) + n) + n) le_rfl
      refine (h2.neg.mono hK1 le_rfl (c' := eI a m (n + 1)) (by simp only [eI]; omega)).congr hS
        fun x hx => ?_
      rw [(hd x hx).fderiv]
      rfl
  exact pb_of_bd main

end Algebra

section Operators

variable {E X Y Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {S : Set E} {K : ℝ} {a b : ℕ → ℕ}

theorem pb_comp {g : E → Y →L[ℂ] Z} {f : E → X →L[ℂ] Y} (hg : PowerBound S K a g)
    (hf : PowerBound S K b f) (hS : IsOpen S) (hK : 2 ≤ K) :
    PowerBound S K (eC a b) (fun x => (g x).comp (f x)) :=
  pb_bilin ((compL ℂ X Y Z).bilinearRestrictScalars ℝ)
    (by rw [norm_bilinearRestrictScalars]; exact norm_compL_le ℂ X Y Z) hg hf hS hK

end Operators

section Adjoint

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
  {S : Set E} {K : ℝ} {a : ℕ → ℕ}

theorem pb_adjoint [CompleteSpace X] [CompleteSpace Y] {f : E → X →L[ℂ] Y}
    (hf : PowerBound S K a f) (hS : IsOpen S) :
    PowerBound S K a (fun x => adjoint (f x)) := by
  let L : (X →L[ℂ] Y) →ₗ[ℝ] (Y →L[ℂ] X) :=
    { toFun := fun T => adjoint T
      map_add' := fun T T' => map_add _ _ _
      map_smul' := fun r T => by
        rw [← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal, Complex.coe_smul,
          RingHom.id_apply] }
  have hL : ∀ T, ‖L T‖ ≤ 1 * ‖T‖ := fun T => by
    rw [one_mul]
    exact (LinearIsometryEquiv.norm_map adjoint T).le
  exact pb_clm (L.mkContinuous 1 hL) (L.mkContinuous_norm_le zero_le_one hL) hS hf

end Adjoint

/-- Exponents of the normal block, of the slope, gradient, flux and generator. -/
def eB (e : ℕ → ℕ) : ℕ → ℕ := eC e (eC e e)

/-- Exponents of the constant projections. -/
def eZ : ℕ → ℕ := fun _ => 0

def eS (e : ℕ → ℕ) : ℕ → ℕ := eC (eI (eB e) 1) (eA (eC (eC e (eC e e)) eZ) (eC e eZ))

def eG (e : ℕ → ℕ) : ℕ → ℕ := eA (eC e eZ) (eC e (eS e))

def eF (e : ℕ → ℕ) : ℕ → ℕ := eC e (eG e)

def eM (e : ℕ → ℕ) : ℕ → ℕ :=
  eA (eC eZ (eA (eC e eZ) (eC e (eS e)))) (eC eZ (eA (eC e eZ) (eC e (eF e))))

section Layers

variable {E U W G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {o : E → LayerOps U W G} {S : Set E} {K : ℝ} {e : ℕ → ℕ}

omit [CompleteSpace U] in
theorem pb_fst :
    PowerBound S K eZ (fun _ : E => fst ℂ U U) :=
  pb_const (fst ℂ U U) (opNorm_le_bound (fst ℂ U U) zero_le_one fun v => by
    rw [one_mul]
    exact norm_fst_le v)

omit [CompleteSpace U] in
theorem pb_snd :
    PowerBound S K eZ (fun _ : E => snd ℂ U U) :=
  pb_const (snd ℂ U U) (opNorm_le_bound (snd ℂ U U) zero_le_one fun v => by
    rw [one_mul]
    exact norm_snd_le v)

omit [CompleteSpace U] in
theorem pb_slope [FiniteDimensional ℂ W] (hK : 2 ≤ K) (hS : IsOpen S)
    (hL : ∀ x ∈ S, (o x).IsLayer K) (hN : PowerBound S K e (fun x => (o x).normal))
    (hT : PowerBound S K e (fun x => (o x).tangent))
    (hE : PowerBound S K e (fun x => (o x).embed))
    (hC : PowerBound S K e (fun x => (o x).coeff)) :
    PowerBound S K (eS e) (fun x => (o x).slope) := by
  have hK0 : (0 : ℝ) < K := by linarith
  have hK1 : (1 : ℝ) ≤ K := by linarith
  have hN' := pb_adjoint hN hS
  have hB : PowerBound S K (eB e) (fun x => (o x).block) :=
    pb_comp hN' (pb_comp hC hN hS hK) hS hK
  have hI : PowerBound S K (eI (eB e) 1) (fun x => inverse (o x).block) := by
    simp only [← ringInverse_eq_inverse]
    exact pb_inverse hB hS hK (fun x hx => isUnit_block (hL x hx) hK0) fun x hx => by
      rw [ringInverse_eq_inverse, pow_one]
      exact norm_inverse_block (hL x hx) hK0
  exact pb_comp hI (pb_sub (pb_comp (pb_comp hN' (pb_comp hC hT hS hK) hS hK) pb_fst hS hK)
    (pb_comp hE pb_snd hS hK) hS hK) hS hK

theorem pb_generator (hK : 2 ≤ K) (hS : IsOpen S)
    (hT : PowerBound S K e (fun x => (o x).tangent))
    (hP : PowerBound S K e (fun x => (o x).phase))
    (hE : PowerBound S K e (fun x => (o x).embed))
    (hSl : PowerBound S K (eS e) (fun x => (o x).slope))
    (hF : PowerBound S K (eF e) (fun x => (o x).flux)) :
    PowerBound S K (eM e) (fun x => (o x).generator) := by
  have hK1 : (1 : ℝ) ≤ K := by linarith
  have hinl : PowerBound S K eZ (fun _ : E => inl ℂ U U) := pb_const _ (norm_inl_le_one ℂ U U)
  have hinr : PowerBound S K eZ (fun _ : E => inr ℂ U U) := pb_const _ (norm_inr_le_one ℂ U U)
  have h1 := pb_add (pb_comp hP pb_fst hS hK) (pb_comp (pb_adjoint hE hS) hSl hS hK) hS hK
  have h2 := pb_sub (pb_comp hP pb_snd hS hK) (pb_comp (pb_adjoint hT hS) hF hS hK) hS hK
  have he : (fun x => (o x).generator) = fun x =>
      (inl ℂ U U).comp ((o x).phase.comp (fst ℂ U U) +
        (adjoint (o x).embed).comp (o x).slope) +
      (inr ℂ U U).comp ((o x).phase.comp (snd ℂ U U) -
        (adjoint (o x).tangent).comp (o x).flux) := by
    funext y
    exact ContinuousLinearMap.ext fun v => by simp [LayerOps.generator]
  rw [he]
  exact pb_add (pb_comp hinl h1 hS hK) (pb_comp hinr h2 hS hK) hS hK

end Layers

end RegLayer

open RegLayer

public theorem RegLayerFamily.proof : RegLayerFamily.Stmt := by
  intro e
  refine ⟨fun j => eS e j + eG e j + eF e j + eM e j, ?_⟩
  intro E U W G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o S K hK hS hL hN hT hP hE hC
  have hK1 : (1 : ℝ) ≤ K := by linarith
  have hSl := pb_slope hK hS hL hN hT hE hC
  have hG : PowerBound S K (eG e) (fun x => (o x).gradient) :=
    pb_sub (pb_comp hT pb_fst hS hK) (pb_comp hN hSl hS hK) hS hK
  have hF : PowerBound S K (eF e) (fun x => (o x).flux) := pb_comp hC hG hS hK
  have hM := pb_generator hK hS hT hP hE hSl hF
  exact ⟨pb_mono hSl hK1 fun j => by omega, pb_mono hG hK1 fun j => by omega,
    pb_mono hF hK1 fun j => by omega, pb_mono hM hK1 fun j => by omega⟩

end BoundaryLayers
