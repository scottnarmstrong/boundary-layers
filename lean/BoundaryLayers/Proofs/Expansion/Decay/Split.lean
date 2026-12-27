/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Expansion.Estimates
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import BoundaryLayers.Proofs.Expansion.JetCalculus.Conversion

/-! Derivatives in all directions from derivatives in the directions of a linear map and in one further direction.
Used in the expansion paper, Lemmas 6.2 and 6.3. -/

open Set Filter
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers.Decay

variable {V E G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The derivative in the fixed direction `e`. -/
@[expose] public def dirD (e : E) (F : E → G) : E → G := fun w => fderiv ℝ F w e

public theorem contDiffOn_dirD {O : Set E} (hO : IsOpen O) {F : E → G} (hF : ContDiffOn ℝ ∞ F O) (e : E) :
    ContDiffOn ℝ ∞ (dirD e F) O :=
  (hF.fderiv_of_isOpen hO (by exact le_rfl)).clm_apply contDiffOn_const

public theorem contDiffOn_iterate_dirD {O : Set E} (hO : IsOpen O) {F : E → G} (hF : ContDiffOn ℝ ∞ F O) (e : E)
    (b : ℕ) : ContDiffOn ℝ ∞ ((dirD e)^[b] F) O := by
  induction b with
  | zero => exact hF
  | succ b ih =>
    rw [Function.iterate_succ_apply']
    exact contDiffOn_dirD hO ih e

/-- Derivatives in fixed directions commute. -/
public theorem dirD_comm {O : Set E} (hO : IsOpen O) {F : E → G} (hF : ContDiffOn ℝ ∞ F O) (a b : E) :
    EqOn (dirD a (dirD b F)) (dirD b (dirD a F)) O := by
  intro w hw
  have hc : ContDiffAt ℝ ∞ F w := hF.contDiffAt (hO.mem_nhds hw)
  have hd : DifferentiableAt ℝ (fderiv ℝ F) w :=
    (hc.fderiv_right (m := ∞) (by exact le_rfl)).differentiableAt (by norm_num)
  have hs : IsSymmSndFDerivAt ℝ F w :=
    hc.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have h (u v : E) : dirD u (dirD v F) w = fderiv ℝ (fderiv ℝ F) w u v := by
    change fderiv ℝ (fun x => fderiv ℝ F x v) w u = _
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  rw [h, h]
  exact hs a b

public theorem iterate_dirD_comm {O : Set E} (hO : IsOpen O) {F : E → G} (hF : ContDiffOn ℝ ∞ F O) (e v : E)
    (b : ℕ) : EqOn ((dirD e)^[b] (dirD v F)) (dirD v ((dirD e)^[b] F)) O := by
  induction b with
  | zero => exact fun _ _ => rfl
  | succ b ih =>
    intro w hw
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h : (dirD e)^[b] (dirD v F) =ᶠ[𝓝 w] dirD v ((dirD e)^[b] F) :=
      ih.eventuallyEq_of_mem (hO.mem_nhds hw)
    have h1 : dirD e ((dirD e)^[b] (dirD v F)) w = dirD e (dirD v ((dirD e)^[b] F)) w := by
      unfold dirD at h ⊢
      rw [h.fderiv_eq]
    rw [h1]
    exact dirD_comm hO (contDiffOn_iterate_dirD hO hF e b) e v hw

public theorem iteratedFDeriv_succ_dirD {F : E → G} {z : E} {n : ℕ} (hc : ContDiffAt ℝ ∞ F z)
    (m : Fin (n + 1) → E) :
    iteratedFDeriv ℝ (n + 1) F z m = iteratedFDeriv ℝ n (dirD (m (Fin.last n)) F) z (Fin.init m) := by
  have h1 : ContDiffAt ℝ n (fderiv ℝ F) z :=
    hc.fderiv_right (m := n) (by exact_mod_cast le_top)
  have h2 := (ContinuousLinearMap.apply ℝ G (m (Fin.last n))).iteratedFDeriv_comp_left h1 (i := n) le_rfl
  change _ = iteratedFDeriv ℝ n ((ContinuousLinearMap.apply ℝ G (m (Fin.last n))) ∘ fderiv ℝ F) z (Fin.init m)
  rw [h2, iteratedFDeriv_succ_apply_right]
  rfl

/-- The `n`-th derivative of a directional derivative is a slot of the next derivative. -/
public theorem iteratedFDeriv_dirD {O : Set E} (hO : IsOpen O) {F : E → G} (hF : ContDiffOn ℝ ∞ F O) (v : E)
    {z : E} (hz : z ∈ O) (n : ℕ) (m : Fin n → E) :
    iteratedFDeriv ℝ n (dirD v F) z m = iteratedFDeriv ℝ (n + 1) F z (Fin.cons v m) := by
  induction n generalizing F with
  | zero =>
    rw [iteratedFDeriv_zero_apply, iteratedFDeriv_succ_apply_right, iteratedFDeriv_zero_apply]
    rfl
  | succ n ih =>
    have hlast : (Fin.cons v m : Fin (n + 2) → E) (Fin.last (n + 1)) = m (Fin.last n) := by
      rw [← Fin.succ_last, Fin.cons_succ]
    have hinit : Fin.init (Fin.cons v m : Fin (n + 2) → E) = Fin.cons v (Fin.init m) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · simp only [Fin.init, Fin.cons_succ, ← Fin.succ_castSucc]
    rw [iteratedFDeriv_succ_dirD ((contDiffOn_dirD hO hF v).contDiffAt (hO.mem_nhds hz)),
      iteratedFDeriv_succ_dirD (n := n + 1) (hF.contDiffAt (hO.mem_nhds hz)), hlast, hinit]
    have h : dirD (m (Fin.last n)) (dirD v F) =ᶠ[𝓝 z] dirD v (dirD (m (Fin.last n)) F) :=
      (dirD_comm hO hF _ _).eventuallyEq_of_mem (hO.mem_nhds hz)
    rw [(h.iteratedFDeriv ℝ n).eq_of_nhds]
    exact ih (contDiffOn_dirD hO hF _) (Fin.init m)

/-- A derivative in a direction `v` costs one order and the factor `‖v‖`. -/
public theorem norm_iteratedFDeriv_dirD_le {O : Set E} (hO : IsOpen O) {F : E → G} (hF : ContDiffOn ℝ ∞ F O)
    (v : E) {z : E} (hz : z ∈ O) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (dirD v F) z‖ ≤ ‖v‖ * ‖iteratedFDeriv ℝ (n + 1) F z‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun q => ?_
  rw [iteratedFDeriv_dirD hO hF _ hz]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans_eq ?_
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

/-- Derivatives of the values of a derivative on fixed directions. -/
public theorem norm_iteratedFDeriv_apply_le {O : Set E} (hO : IsOpen O) {z : E} (hz : z ∈ O) (j n : ℕ) :
    ∀ (F : E → G), ContDiffOn ℝ ∞ F O → ∀ e : Fin n → E,
      ‖iteratedFDeriv ℝ j (fun w => iteratedFDeriv ℝ n F w e) z‖ ≤
        (∏ k, ‖e k‖) * ‖iteratedFDeriv ℝ (j + n) F z‖ := by
  induction n with
  | zero =>
    intro F _ e
    have h : (fun w => iteratedFDeriv ℝ 0 F w e) = F := funext fun w => iteratedFDeriv_zero_apply e
    rw [h, Finset.prod_of_isEmpty, one_mul, add_zero]
  | succ n ih =>
    intro F hF e
    have h : (fun w => iteratedFDeriv ℝ (n + 1) F w e) =ᶠ[𝓝 z]
        fun w => iteratedFDeriv ℝ n (dirD (e (Fin.last n)) F) w (Fin.init e) := by
      filter_upwards [hO.mem_nhds hz] with w hw
      exact iteratedFDeriv_succ_dirD (hF.contDiffAt (hO.mem_nhds hw)) e
    rw [(h.iteratedFDeriv ℝ j).eq_of_nhds]
    refine (ih _ (contDiffOn_dirD hO hF _) (Fin.init e)).trans ?_
    refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_dirD_le hO hF _ hz (j + n))
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)).trans_eq ?_
    rw [Fin.prod_univ_castSucc, show j + (n + 1) = j + n + 1 by omega]
    simp only [Fin.init]
    ring

/-- The derivatives of a slice at a fixed depth. -/
public theorem iteratedFDeriv_slice {d : ℕ} {F : Point d × ℝ → G} {O : Set (Point d × ℝ)} (hO : IsOpen O)
    (hF : ContDiffOn ℝ ∞ F O) (n : ℕ) {θ : Point d} {t : ℝ} (hz : (θ, t) ∈ O) :
    iteratedFDeriv ℝ n (fun x => F (x, t)) θ =
      (iteratedFDeriv ℝ n F (θ, t)).compContinuousLinearMap fun _ => ContinuousLinearMap.inl ℝ (Point d) ℝ := by
  have hc : ContDiffAt ℝ ∞ F (θ, t) := hF.contDiffAt (hO.mem_nhds hz)
  have h := JetBound.iteratedFDeriv_comp_eq hc (ContinuousLinearMap.inl ℝ (Point d) ℝ) n
  rw [h]
  have h1 : (fun h : Point d => F ((θ, t) + ContinuousLinearMap.inl ℝ (Point d) ℝ h)) =
      fun h => (fun x => F (x, t)) (θ + h) := by
    funext h
    simp
  rw [h1]
  refine Eq.symm ?_
  exact (iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := fun x => F (x, t)) n θ 0).trans (by rw [add_zero])

/-- If every direction splits into `L (P h)` and a multiple of `e`, then all derivatives are controlled by the
derivatives along `L` of the derivatives along `e`. -/
public theorem norm_iteratedFDeriv_le_of_split {O : Set E} (hO : IsOpen O) {z : E} (hz : z ∈ O) (e : E)
    (L : V →L[ℝ] E) (P : E →L[ℝ] V) (φ : E →L[ℝ] ℝ) (hsplit : ∀ h, h = L (P h) + φ h • e) (n : ℕ) :
    ∀ (F : E → G), ContDiffOn ℝ ∞ F O → ∀ C : ℝ, 0 ≤ C →
      (∀ b ≤ n, ‖(iteratedFDeriv ℝ (n - b) ((dirD e)^[b] F) z).compContinuousLinearMap fun _ => L‖ ≤ C) →
      ‖iteratedFDeriv ℝ n F z‖ ≤ (‖P‖ + ‖φ‖) ^ n * C := by
  induction n with
  | zero =>
    intro F _ C hC h
    have h0 := h 0 le_rfl
    rw [pow_zero, one_mul]
    refine ContinuousMultilinearMap.opNorm_le_bound hC fun m => ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h0 (Finset.prod_nonneg fun _ _ => norm_nonneg _))
    refine le_trans (le_of_eq ?_) (ContinuousMultilinearMap.le_opNorm _ (fun i : Fin 0 => i.elim0))
    change ‖iteratedFDeriv ℝ 0 F z m‖ = ‖iteratedFDeriv ℝ 0 F z (fun i => L i.elim0)‖
    simp only [iteratedFDeriv_zero_apply]
  | succ n ih =>
    intro F hF C hC h
    set K := ‖P‖ + ‖φ‖ with hK
    have hK0 : 0 ≤ K := by positivity
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
    set u := P (m 0) with hu
    set c := φ (m 0) with hc
    -- the part along `e`
    have he : ‖iteratedFDeriv ℝ n (dirD e F) z‖ ≤ K ^ n * C := by
      refine ih (dirD e F) (contDiffOn_dirD hO hF e) C hC fun b hb => ?_
      have := h (b + 1) (by omega)
      rwa [show n + 1 - (b + 1) = n - b by omega, Function.iterate_succ_apply] at this
    -- the part along `L u`
    have hL : ‖iteratedFDeriv ℝ n (dirD (L u) F) z‖ ≤ K ^ n * (C * ‖u‖) := by
      refine ih (dirD (L u) F) (contDiffOn_dirD hO hF (L u)) (C * ‖u‖) (by positivity) fun b hb => ?_
      have hsm := contDiffOn_iterate_dirD hO hF e b
      have heq : (dirD e)^[b] (dirD (L u) F) =ᶠ[𝓝 z] dirD (L u) ((dirD e)^[b] F) :=
        (iterate_dirD_comm hO hF e (L u) b).eventuallyEq_of_mem (hO.mem_nhds hz)
      rw [(heq.iteratedFDeriv ℝ (n - b)).eq_of_nhds]
      have hb' := h b (by omega)
      rw [show n + 1 - b = (n - b) + 1 by omega] at hb'
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun w => ?_
      rw [ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_dirD hO hsm (L u) hz]
      have hcons : (Fin.cons (L u) (fun i => L (w i)) : Fin (n - b + 1) → E) =
          fun i => L ((Fin.cons u w : Fin (n - b + 1) → V) i) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      rw [hcons]
      change ‖((iteratedFDeriv ℝ (n - b + 1) ((dirD e)^[b] F) z).compContinuousLinearMap fun _ => L)
        (Fin.cons u w)‖ ≤ _
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hb' (mul_nonneg (norm_nonneg _)
        (Finset.prod_nonneg fun _ _ => norm_nonneg _))
    have hsum : iteratedFDeriv ℝ (n + 1) F z m =
        iteratedFDeriv ℝ n (dirD (L u) F) z (Fin.tail m) + c • iteratedFDeriv ℝ n (dirD e F) z (Fin.tail m) := by
      rw [iteratedFDeriv_dirD hO hF (L u) hz, iteratedFDeriv_dirD hO hF e hz]
      have hm : m = Fin.cons (L u + c • e) (Fin.tail m) := by
        rw [← hsplit (m 0), Fin.cons_self_tail]
      conv_lhs => rw [hm]
      rw [ContinuousMultilinearMap.cons_add, ContinuousMultilinearMap.cons_smul]
    rw [hsum, Fin.prod_univ_succ]
    change _ ≤ K ^ (n + 1) * C * (‖m 0‖ * ∏ i, ‖Fin.tail m i‖)
    set Q := ∏ i, ‖Fin.tail m i‖ with hQ
    have hQ0 : 0 ≤ Q := Finset.prod_nonneg fun _ _ => norm_nonneg _
    have h1 : ‖iteratedFDeriv ℝ n (dirD (L u) F) z (Fin.tail m)‖ ≤ K ^ n * (C * (‖P‖ * ‖m 0‖)) * Q := by
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hL.trans ?_) hQ0)
      gcongr
      exact P.le_opNorm _
    have h2 : ‖c • iteratedFDeriv ℝ n (dirD e F) z (Fin.tail m)‖ ≤ (‖φ‖ * ‖m 0‖) * (K ^ n * C * Q) := by
      rw [norm_smul]
      refine mul_le_mul (φ.le_opNorm _) ?_ (norm_nonneg _) (by positivity)
      exact (ContinuousMultilinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right he hQ0)
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    rw [pow_succ, hK]
    ring

end BoundaryLayers.Decay
