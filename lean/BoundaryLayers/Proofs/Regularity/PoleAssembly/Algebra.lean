/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Pole

/-! The potential and flux maps built from the slow and fast columns, at one point of the parameter space
(used for the two boundary solves). -/

@[expose] public section

open ContinuousLinearMap

noncomputable section

namespace BoundaryLayers.RegPoleAssembly

variable {σ V F U : Type*} [Fintype σ]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  {slow : σ → V →L[ℂ] U} {fast : F →L[ℂ] U}

/-- The orthogonal projection on the fast modes. -/
def proj (fast : F →L[ℂ] U) : U →L[ℂ] U := fast.comp (adjoint fast)

/-- The potential map of the columns. -/
def pot (slow : σ → V →L[ℂ] U) (fast : F →L[ℂ] U) (ρ : ℝ) (P : σ → V →L[ℂ] U)
    (Pf : F →L[ℂ] U) : U →L[ℂ] U :=
  1 + Pf.comp (adjoint fast) + (ρ : ℂ) • ∑ j, (P j).comp (adjoint (slow j))

/-- The limit of the scaled flux map. -/
def ham0 (slow : σ → V →L[ℂ] U) (fast : F →L[ℂ] U) (Λ : σ → V →L[ℂ] V) (Qf : F →L[ℂ] U)
    (Xf : F →L[ℂ] F) : U →L[ℂ] U :=
  (∑ j, (slow j).comp ((Λ j).comp (adjoint (slow j)))) + fast.comp (Xf.comp (adjoint fast)) +
    Qf.comp (adjoint fast)

/-- The first order term of the scaled flux map. -/
def ham1 (slow : σ → V →L[ℂ] U) (fast : F →L[ℂ] U) (ρ : ℝ) (R : σ → V →L[ℂ] F)
    (Q : σ → V →L[ℂ] U) : U →L[ℂ] U :=
  ∑ j, (Q j - (proj fast).comp (Q j) + fast.comp (R j) + (ρ : ℂ) • (proj fast).comp (Q j)).comp
    (adjoint (slow j))

/-- The scaled flux map. -/
def ham (slow : σ → V →L[ℂ] U) (fast : F →L[ℂ] U) (ρ : ℝ) (Λ : σ → V →L[ℂ] V)
    (R : σ → V →L[ℂ] F) (Q : σ → V →L[ℂ] U) (Qf : F →L[ℂ] U) (Xf : F →L[ℂ] F) : U →L[ℂ] U :=
  ham0 slow fast Λ Qf Xf + (ρ : ℂ) • ham1 slow fast ρ R Q

/-- The scaling: `ρ` on the slow modes and `1` on the fast modes. -/
def scal (fast : F →L[ℂ] U) (ρ : ℝ) : U →L[ℂ] U := (ρ : ℂ) • (1 - proj fast) + proj fast

/-- A map given on each mode. -/
def diag (slow : σ → V →L[ℂ] U) (fast : F →L[ℂ] U) (g : σ → V →L[ℂ] V) (gf : F →L[ℂ] F) :
    U →L[ℂ] U :=
  (∑ j, (slow j).comp ((g j).comp (adjoint (slow j)))) + fast.comp (gf.comp (adjoint fast))

theorem adjoint_slow_slow (h : PoleSplit slow fast) (j : σ) (v : V) :
    adjoint (slow j) (slow j v) = v :=
  DFunLike.congr_fun ((norm_map_iff_adjoint_comp_self (slow j)).1 (h.slow_norm j)) v

theorem adjoint_fast_fast (h : PoleSplit slow fast) (f : F) : adjoint fast (fast f) = f :=
  DFunLike.congr_fun ((norm_map_iff_adjoint_comp_self fast).1 h.fast_norm) f

theorem adjoint_slow_of_ne (h : PoleSplit slow fast) {j k : σ} (hjk : j ≠ k) (v : V) :
    adjoint (slow j) (slow k v) = 0 :=
  ext_inner_left ℂ fun w => by
    rw [adjoint_inner_right, inner_zero_right]
    exact h.slow_slow j k w v hjk

theorem adjoint_slow_fast (h : PoleSplit slow fast) (j : σ) (f : F) :
    adjoint (slow j) (fast f) = 0 :=
  ext_inner_left ℂ fun w => by
    rw [adjoint_inner_right, inner_zero_right]
    exact h.slow_fast j w f

theorem adjoint_fast_slow (h : PoleSplit slow fast) (j : σ) (v : V) :
    adjoint fast (slow j v) = 0 :=
  ext_inner_left ℂ fun f => by
    rw [adjoint_inner_right, inner_zero_right, ← inner_conj_symm, h.slow_fast j v f, map_zero]

theorem sum_adjoint_slow {M : Type*} [AddCommMonoid M] (h : PoleSplit slow fast)
    (L : σ → V → M) (hL : ∀ j, L j 0 = 0) (k : σ) (v : V) :
    ∑ j, L j (adjoint (slow j) (slow k v)) = L k v := by
  rw [Finset.sum_eq_single k]
  · rw [adjoint_slow_slow h]
  · intro j _ hj
    rw [adjoint_slow_of_ne h hj, hL]
  · simp

theorem ext_split {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] (h : PoleSplit slow fast)
    {A B : U →L[ℂ] Y} (hs : ∀ j v, A (slow j v) = B (slow j v)) (hf : ∀ f, A (fast f) = B (fast f)) :
    A = B := by
  ext u
  rw [← h.total u]
  simp only [map_add, map_sum, hs, hf]

theorem pot_slow (h : PoleSplit slow fast) (ρ : ℝ) (P : σ → V →L[ℂ] U) (Pf : F →L[ℂ] U) (k : σ)
    (v : V) : pot slow fast ρ P Pf (slow k v) = slow k v + (ρ : ℂ) • P k v := by
  simp only [pot, add_apply, one_apply_eq_self, comp_apply, smul_apply, sum_apply,
    adjoint_fast_slow h, map_zero, add_zero]
  rw [sum_adjoint_slow h (fun j w => P j w) (fun j => map_zero _)]

theorem pot_fast (h : PoleSplit slow fast) (ρ : ℝ) (P : σ → V →L[ℂ] U) (Pf : F →L[ℂ] U) (f : F) :
    pot slow fast ρ P Pf (fast f) = fast f + Pf f := by
  simp only [pot, add_apply, one_apply_eq_self, comp_apply, smul_apply, sum_apply,
    adjoint_fast_fast h, adjoint_slow_fast h, map_zero, Finset.sum_const_zero, smul_zero, add_zero]

theorem ham_slow (h : PoleSplit slow fast) (ρ : ℝ) (Λ : σ → V →L[ℂ] V) (R : σ → V →L[ℂ] F)
    (Q : σ → V →L[ℂ] U) (Qf : F →L[ℂ] U) (Xf : F →L[ℂ] F) (k : σ) (v : V) :
    ham slow fast ρ Λ R Q Qf Xf (slow k v) = slow k (Λ k v) + (ρ : ℂ) •
      (Q k v - proj fast (Q k v) + fast (R k v) + (ρ : ℂ) • proj fast (Q k v)) := by
  simp only [ham, ham0, ham1, add_apply, smul_apply, sum_apply, comp_apply, sub_apply,
    adjoint_fast_slow h, map_zero, add_zero]
  rw [sum_adjoint_slow h (fun j w => slow j (Λ j w)) (fun j => by simp),
    sum_adjoint_slow h (fun j w => Q j w - proj fast (Q j w) + fast (R j w) +
      (ρ : ℂ) • proj fast (Q j w)) (fun j => by simp)]

theorem ham_fast (h : PoleSplit slow fast) (ρ : ℝ) (Λ : σ → V →L[ℂ] V) (R : σ → V →L[ℂ] F)
    (Q : σ → V →L[ℂ] U) (Qf : F →L[ℂ] U) (Xf : F →L[ℂ] F) (f : F) :
    ham slow fast ρ Λ R Q Qf Xf (fast f) = fast (Xf f) + Qf f := by
  simp only [ham, ham0, ham1, add_apply, smul_apply, sum_apply, comp_apply,
    adjoint_fast_fast h, adjoint_slow_fast h, map_zero, Finset.sum_const_zero, smul_zero,
    add_zero, zero_add]

theorem proj_fast (h : PoleSplit slow fast) (f : F) : proj fast (fast f) = fast f := by
  rw [proj, comp_apply, adjoint_fast_fast h]

theorem proj_slow (h : PoleSplit slow fast) (j : σ) (v : V) : proj fast (slow j v) = 0 := by
  rw [proj, comp_apply, adjoint_fast_slow h, map_zero]

theorem proj_proj (h : PoleSplit slow fast) (u : U) : proj fast (proj fast u) = proj fast u :=
  proj_fast h _

theorem scal_apply (ρ : ℝ) (u : U) :
    scal fast ρ u = (ρ : ℂ) • (u - proj fast u) + proj fast u := rfl

theorem flux_slow (h : PoleSplit slow fast) (ρ : ℝ) (Λ : σ → V →L[ℂ] V) (R : σ → V →L[ℂ] F)
    (Q : σ → V →L[ℂ] U) (Qf : F →L[ℂ] U) (Xf : F →L[ℂ] F) (k : σ) (v : V) :
    scal fast ρ (ham slow fast ρ Λ R Q Qf Xf (slow k v)) =
      (ρ : ℂ) • (slow k (Λ k v) + fast (R k v) + (ρ : ℂ) • Q k v) := by
  rw [ham_slow h]
  simp only [scal_apply, map_add, map_sub, map_smul, proj_slow h, proj_fast h, proj_proj h]
  module

theorem flux_fast (h : PoleSplit slow fast) (ρ : ℝ) (Λ : σ → V →L[ℂ] V) (R : σ → V →L[ℂ] F)
    (Q : σ → V →L[ℂ] U) (Qf : F →L[ℂ] U) (Xf : F →L[ℂ] F) (f : F) (hQ : adjoint fast (Qf f) = 0) :
    scal fast ρ (ham slow fast ρ Λ R Q Qf Xf (fast f)) = fast (Xf f) + (ρ : ℂ) • Qf f := by
  have hQ' : proj fast (Qf f) = 0 := by rw [proj, comp_apply, hQ, map_zero]
  rw [ham_fast h]
  simp only [scal_apply, map_add, proj_fast h, hQ']
  module

theorem diag_slow (h : PoleSplit slow fast) (g : σ → V →L[ℂ] V) (gf : F →L[ℂ] F) (k : σ)
    (v : V) : diag slow fast g gf (slow k v) = slow k (g k v) := by
  simp only [diag, add_apply, sum_apply, comp_apply, adjoint_fast_slow h, map_zero, add_zero]
  rw [sum_adjoint_slow h (fun j w => slow j (g j w)) (fun j => by simp)]

theorem diag_fast (h : PoleSplit slow fast) (g : σ → V →L[ℂ] V) (gf : F →L[ℂ] F) (f : F) :
    diag slow fast g gf (fast f) = fast (gf f) := by
  simp only [diag, add_apply, sum_apply, comp_apply, adjoint_fast_fast h, adjoint_slow_fast h,
    map_zero, Finset.sum_const_zero, zero_add]

theorem adjoint_fast_ham0 (h : PoleSplit slow fast) (Λ : σ → V →L[ℂ] V) (Qf : F →L[ℂ] U)
    (Xf : F →L[ℂ] F) (hQ : ∀ f, adjoint fast (Qf f) = 0) (u : U) :
    adjoint fast (ham0 slow fast Λ Qf Xf u) = Xf (adjoint fast u) := by
  simp only [ham0, add_apply, sum_apply, comp_apply, map_add, map_sum, adjoint_fast_slow h,
    adjoint_fast_fast h, hQ, Finset.sum_const_zero, zero_add, add_zero]

theorem adjoint_slow_ham0 (h : PoleSplit slow fast) (Λ : σ → V →L[ℂ] V) (Qf : F →L[ℂ] U)
    (Xf : F →L[ℂ] F) (k : σ) (u : U) :
    adjoint (slow k) (ham0 slow fast Λ Qf Xf u) =
      Λ k (adjoint (slow k) u) + adjoint (slow k) (Qf (adjoint fast u)) := by
  simp only [ham0, add_apply, sum_apply, comp_apply, map_add, map_sum,
    adjoint_slow_fast h, add_zero]
  rw [Finset.sum_eq_single k]
  · rw [adjoint_slow_slow h]
  · intro j _ hj
    rw [adjoint_slow_of_ne h hj.symm]
  · simp

end BoundaryLayers.RegPoleAssembly
