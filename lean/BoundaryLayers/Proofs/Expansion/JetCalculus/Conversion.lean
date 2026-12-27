/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.JetCalculus.Basic
public import BoundaryLayers.Defs.Found.Geometry
public import BoundaryLayers.Defs.Cell.Torus

/-! `JetBound` compared with the other ways to bound derivatives, and the directions `slowScale`.
Expansion paper, Section 4.1. -/

public section

open Set Filter
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers

variable {d : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Composing all entries of a multilinear map with `s • id` multiplies its norm by `|s| ^ n`. -/
theorem norm_compContinuousLinearMap_smul_id {n : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F)
    (s : ℝ) : ‖M.compContinuousLinearMap fun _ => s • ContinuousLinearMap.id ℝ E‖ = |s| ^ n * ‖M‖ := by
  have e : (M.compContinuousLinearMap fun _ => s • ContinuousLinearMap.id ℝ E) = s ^ n • M := by
    ext v
    have := M.map_smul_univ (fun _ => s) v
    simpa using this
  rw [e, norm_smul, norm_pow, Real.norm_eq_abs]

/-- The norm of `slowScale` is at most one when `|t| ≤ 1`. -/
theorem norm_slowScale_le {t : ℝ} (ht : |t| ≤ 1) : ‖slowScale d E t‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  rw [one_mul]
  change max ‖t • z.1‖ ‖z.2‖ ≤ max ‖z.1‖ ‖z.2‖
  refine max_le_max ?_ le_rfl
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) ht

/-- Scalings of the first variable multiply. -/
theorem slowScale_comp (s t : ℝ) : (slowScale d E s).comp (slowScale d E t) = slowScale d E (s * t) := by
  refine ContinuousLinearMap.ext fun z => Prod.ext ?_ rfl
  change s • t • z.1 = (s * t) • z.1
  rw [smul_smul]

namespace JetBound

variable {r : ℕ} {s s' : ℝ}

/-- With all directions, `JetBound` is the bound of the norms of the derivatives. -/
theorem id_iff {S : Set E} {B : E → ℝ} {u : E → F} :
    JetBound (ContinuousLinearMap.id ℝ E) r S B u ↔ ∀ i ≤ r, ∀ z ∈ S, ‖iteratedFDeriv ℝ i u z‖ ≤ B z := by
  have e : ∀ (i : ℕ) (z : E),
      ((iteratedFDeriv ℝ i u z).compContinuousLinearMap fun _ => ContinuousLinearMap.id ℝ E) =
        iteratedFDeriv ℝ i u z := fun i z => by
    ext v
    rfl
  simp only [JetBound, e]

/-- With the directions `s • id`, `JetBound` bounds `|s| ^ i` times the norm of the `i`-th derivative. -/
theorem smul_id_iff {S : Set E} {B : E → ℝ} {u : E → F} :
    JetBound (s • ContinuousLinearMap.id ℝ E) r S B u ↔
      ∀ i ≤ r, ∀ z ∈ S, |s| ^ i * ‖iteratedFDeriv ℝ i u z‖ ≤ B z := by
  simp only [JetBound, norm_compContinuousLinearMap_smul_id]

/-- A constant bound in the directions `s • id` is `ScaledDerivBound`. -/
theorem smul_id_iff_scaledDerivBound (hs : 0 ≤ s) {S : Set (Point d)} {M : ℝ} {u : Point d → F} :
    JetBound (s • ContinuousLinearMap.id ℝ (Point d)) r S (fun _ => M) u ↔ ScaledDerivBound r s S M u := by
  rw [smul_id_iff, abs_of_nonneg hs]
  rfl

/-- A bound with the length `s'` gives the same bound with every smaller length. -/
theorem smul_id_mono {S : Set E} {B : E → ℝ} {u : E → F} (h : JetBound (s' • ContinuousLinearMap.id ℝ E) r S B u)
    (hs : 0 ≤ s) (hss : s ≤ s') : JetBound (s • ContinuousLinearMap.id ℝ E) r S B u := by
  rw [smul_id_iff] at h ⊢
  intro i hi z hz
  refine le_trans ?_ (h i hi z hz)
  rw [abs_of_nonneg hs, abs_of_nonneg (hs.trans hss)]
  gcongr

/-! ## The directions `slowScale` -/

variable {S : Set (Point d × E)} {B : Point d × E → ℝ} {u : Point d × E → F}

/-- A bound with the slow length `s'` gives the same bound with every smaller length. -/
theorem slowScale_mono (h : JetBound (slowScale d E s') r S B u) (hs : 0 ≤ s) (hss : s ≤ s') :
    JetBound (slowScale d E s) r S B u := by
  have hs' : 0 ≤ s' := hs.trans hss
  have e : s' * (s / s') = s := by
    rcases eq_or_ne s' 0 with h0 | h0
    · rw [h0, zero_mul]
      exact le_antisymm hs (h0 ▸ hss)
    · exact mul_div_cancel₀ s h0
  have ht : |s / s'| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hs hs')]
    exact div_le_one_of_le₀ hss hs'
  have := h.comp_dir_of_norm_le_one (slowScale d E (s / s')) (norm_slowScale_le ht)
  rwa [slowScale_comp, e] at this

/-- A bound with the directions `slowScale`, for each fixed slow point, in all directions of the other variable. -/
theorem slowScale_snd (h : JetBound (slowScale d E s) r S B u) (su : SmoothNear S u) (p : Point d) :
    JetBound (ContinuousLinearMap.id ℝ E) r {z | (p, z) ∈ S} (fun z => B (p, z)) (fun z => u (p, z)) := by
  have h1 := h.comp_dir_of_norm_le_one (ContinuousLinearMap.inr ℝ (Point d) E)
    (ContinuousLinearMap.norm_inr_le_one ℝ (Point d) E)
  have h2 := h1.comp_affine su (ContinuousLinearMap.inr ℝ (Point d) E) (p, 0) (ContinuousLinearMap.id ℝ E)
    (by
      refine ContinuousLinearMap.ext fun z => Prod.ext ?_ rfl
      change (0 : Point d) = s • (0 : Point d)
      rw [smul_zero])
  have e : ∀ z : E, ContinuousLinearMap.inr ℝ (Point d) E z + (p, 0) = (p, z) := fun z =>
    Prod.ext (zero_add _) (add_zero _)
  simp only [e] at h2
  exact h2.mono_set fun z hz => hz

/-- A bound with the directions `slowScale`, for each fixed value of the other variable, in the slow variable with
the length `s`. -/
theorem slowScale_fst (h : JetBound (slowScale d E s) r S B u) (su : SmoothNear S u) (w : E) :
    JetBound (s • ContinuousLinearMap.id ℝ (Point d)) r {p | (p, w) ∈ S} (fun p => B (p, w))
      (fun p => u (p, w)) := by
  have h1 := h.comp_dir_of_norm_le_one (ContinuousLinearMap.inl ℝ (Point d) E)
    (ContinuousLinearMap.norm_inl_le_one ℝ (Point d) E)
  have h2 := h1.comp_affine su (ContinuousLinearMap.inl ℝ (Point d) E) (0, w)
    (s • ContinuousLinearMap.id ℝ (Point d))
    (by
      refine ContinuousLinearMap.ext fun p => Prod.ext rfl ?_
      rfl)
  have e : ∀ p : Point d, ContinuousLinearMap.inl ℝ (Point d) E p + (0, w) = (p, w) := fun p =>
    Prod.ext (add_zero _) (zero_add _)
  simp only [e] at h2
  exact h2.mono_set fun p hp => hp

/-! ## Coordinate derivatives on the periodic cell -/

/-- An ordered coordinate derivative of a smooth function is the iterated derivative on the unit vectors. -/
theorem cellDerivs_eq_iteratedFDeriv {u : Point d → F} (hu : ContDiff ℝ ∞ u) (w : List (Fin d)) (x : Point d) :
    cellDerivs w u x = iteratedFDeriv ℝ w.length u x (fun k => basis (w.get k)) := by
  induction w generalizing x with
  | nil => simp [cellDerivs]
  | cons a t ih =>
    have e : cellDerivs t u = fun y => iteratedFDeriv ℝ t.length u y (fun k => basis (t.get k)) := funext ih
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ t.length u) x :=
      (hu.differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top t.length)) x
    change fderiv ℝ (cellDerivs t u) x (basis a) =
      iteratedFDeriv ℝ (t.length + 1) u x (fun k => basis ((a :: t).get k))
    rw [e, fderiv_continuousMultilinear_apply_const_apply hdiff, iteratedFDeriv_succ_apply_left]
    rfl

/-- A bound of all derivatives in all directions bounds the coordinate derivatives. -/
theorem cellJetBound {u : Point d → F} {B : ℝ} (hu : ContDiff ℝ ∞ u)
    (h : JetBound (ContinuousLinearMap.id ℝ (Point d)) r univ (fun _ => B) u) : CellJetBound r B u := by
  intro w hw x
  rw [cellDerivs_eq_iteratedFDeriv hu]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  have h1 : ∏ k : Fin w.length, ‖basis (w.get k)‖ = 1 :=
    Finset.prod_eq_one fun k _ => by simp [basis]
  rw [h1, mul_one]
  exact (id_iff.1 h) _ hw x (mem_univ _)

/-- Bounds of the coordinate derivatives bound all derivatives, with a factor which depends only on `d` and `r`. -/
theorem of_cellJetBound {u : Point d → F} {B : ℝ} (hu : ContDiff ℝ ∞ u) (h : CellJetBound r B u) :
    JetBound (ContinuousLinearMap.id ℝ (Point d)) r univ (fun _ => max 1 (d : ℝ) ^ r * B) u := by
  rw [id_iff]
  intro i hi x _
  have hB : 0 ≤ B := (norm_nonneg _).trans (h [] (Nat.zero_le _) x)
  have hbasis : ∀ σ : Fin i → Fin d, ‖iteratedFDeriv ℝ i u x (fun k => basis (σ k))‖ ≤ B := by
    intro σ
    have key : ∀ w : List (Fin d), w.length ≤ r → ‖iteratedFDeriv ℝ w.length u x (fun k => basis (w.get k))‖ ≤ B :=
      fun w hw => by
        rw [← cellDerivs_eq_iteratedFDeriv hu]
        exact h w hw x
    have key' : ∀ (n : ℕ) (hn : (List.ofFn σ).length = n),
        ‖iteratedFDeriv ℝ n u x (fun k => basis ((List.ofFn σ).get (Fin.cast hn.symm k)))‖ ≤ B := by
      rintro n rfl
      exact key _ (by simpa using hi)
    simpa using key' i List.length_ofFn
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  have hv : v = fun k => ∑ j : Fin d, v k j • basis j := by
    funext k
    have := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (v k)
    simpa [basis, EuclideanSpace.basisFun_apply] using this.symm
  have hexp : iteratedFDeriv ℝ i u x v =
      ∑ σ : Fin i → Fin d, (∏ k, v k (σ k)) • iteratedFDeriv ℝ i u x (fun k => basis (σ k)) := by
    conv_lhs => rw [hv]
    rw [ContinuousMultilinearMap.map_sum]
    exact Finset.sum_congr rfl fun σ _ => ContinuousMultilinearMap.map_smul_univ _ _ _
  have hterm : ∀ σ : Fin i → Fin d,
      ‖(∏ k, v k (σ k)) • iteratedFDeriv ℝ i u x (fun k => basis (σ k))‖ ≤ (∏ k, ‖v k‖) * B := by
    intro σ
    rw [norm_smul, norm_prod]
    refine mul_le_mul ?_ (hbasis σ) (norm_nonneg _) (by positivity)
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => PiLp.norm_apply_le (v k) (σ k)
  rw [hexp]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun σ _ => hterm σ).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow]
  have hP : 0 ≤ ∏ k, ‖v k‖ := by positivity
  have hdi : (d : ℝ) ^ i ≤ max 1 (d : ℝ) ^ r :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_right _ _) i).trans (pow_le_pow_right₀ (le_max_left _ _) hi)
  calc (d : ℝ) ^ i * ((∏ k, ‖v k‖) * B) ≤ max 1 (d : ℝ) ^ r * ((∏ k, ‖v k‖) * B) :=
        mul_le_mul_of_nonneg_right hdi (mul_nonneg hP hB)
    _ = max 1 (d : ℝ) ^ r * B * ∏ k, ‖v k‖ := by ring

end JetBound

end BoundaryLayers
