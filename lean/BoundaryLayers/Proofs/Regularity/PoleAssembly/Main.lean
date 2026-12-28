/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Ball
import all BoundaryLayers.Proofs.Regularity.Layer.Family
import all BoundaryLayers.Proofs.Regularity.PoleAssembly.Tools
import Mathlib.Analysis.Calculus.MeanValue

/-! The two boundary solves near a rational direction, assembled from the slow and the fast columns
with the limits at `ρ = 0` identified. -/

open Set ContinuousLinearMap
open scoped ContDiff

namespace BoundaryLayers.RegPoleAssembly

open RegLayer

/-! ### Exponents -/

/-- Exponents of the potential map. -/
def kPot (α : ℕ → ℕ) : ℕ → ℕ :=
  eA (eA eZ (eC α eZ)) (eC eZ (fun j => eC α eZ j + 1))

/-- Exponents of the first order term of the scaled flux map, per mode. -/
def kOne (α : ℕ → ℕ) : ℕ → ℕ :=
  eC (eA (eA (eA α (eC eZ α)) (eC eZ α)) (eC eZ (eC eZ α))) eZ

/-- Exponents of the scaled flux map. -/
def kHam (α : ℕ → ℕ) : ℕ → ℕ :=
  eA (eA (eA (fun j => eC eZ (eC α eZ) j + 1) (eC eZ (eC α eZ))) (eC α eZ))
    (eC eZ (fun j => kOne α j + 1))

/-- Exponents of the scaling. -/
def kScal : ℕ → ℕ := eA (eC eZ eZ) eZ

/-- Exponents of the first output, when the potential map has an inverse bounded by `K ^ n`. -/
def kOut (α : ℕ → ℕ) (n : ℕ) : ℕ → ℕ := eC (eC kScal (kHam α)) (eI (kPot α) n)

/-- Exponents of the scaled trace of a flux. -/
def kTr (α : ℕ → ℕ) : ℕ → ℕ := eA (fun j => eC eZ α j + 1) (eC eZ (eC α eZ))

/-- Exponents of the second output, when the scaled flux map has an inverse bounded by `K ^ n`. -/
def kSec (α : ℕ → ℕ) (n : ℕ) : ℕ → ℕ := eC α (eC (kPot α) (eC (eI (kHam α) n) (kTr α)))

/-! ### A priori estimates at one point -/

section Point

variable {σ V F U : Type*} [Fintype σ]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  {slow : σ → V →L[ℂ] U} {fast : F →L[ℂ] U} {K : ℝ}

theorem norm_adjoint_slow (h : PoleSplit slow fast) (j : σ) : ‖ContinuousLinearMap.adjoint (slow j)‖ ≤ 1 := by
  rw [LinearIsometryEquiv.norm_map]
  exact opNorm_le_bound _ zero_le_one fun v => by rw [one_mul, h.slow_norm]

theorem norm_slow (h : PoleSplit slow fast) (j : σ) : ‖slow j‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun v => by rw [one_mul, h.slow_norm]

theorem norm_fast (h : PoleSplit slow fast) : ‖fast‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun v => by rw [one_mul, h.fast_norm]

theorem norm_adjoint_fast (h : PoleSplit slow fast) : ‖ContinuousLinearMap.adjoint fast‖ ≤ 1 := by
  rw [LinearIsometryEquiv.norm_map]
  exact norm_fast h

theorem norm_proj (h : PoleSplit slow fast) : ‖proj fast‖ ≤ 1 :=
  (opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (norm_adjoint_fast h)).trans (norm_fast h))

theorem pot_estimate (h : PoleSplit slow fast) (hK : 2 ≤ K) (hcard : (Fintype.card σ : ℝ) ≤ K)
    {m : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ (K ^ (2 * m + 3))⁻¹) {P : σ → V →L[ℂ] U} {Pf : F →L[ℂ] U}
    (hP : ∀ j, ‖P j‖ ≤ K ^ m) (hPf : ‖Pf‖ ≤ K ^ m)
    (hPf0 : ∀ f, ContinuousLinearMap.adjoint fast (Pf f) = 0)
    (z : U) : ‖z‖ ≤ K ^ (m + 2) * ‖pot slow fast ρ P Pf z‖ := by
  have hK0 : (0 : ℝ) < K := by linarith
  have hK1 : (1 : ℝ) ≤ K := by linarith
  set M : U →L[ℂ] U := ∑ j, (P j).comp (ContinuousLinearMap.adjoint (slow j)) with hMdef
  set N : U →L[ℂ] U := Pf.comp (ContinuousLinearMap.adjoint fast) with hNdef
  set y := pot slow fast ρ P Pf z with hy
  have hM : ‖M‖ ≤ K ^ (m + 1) := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ j ∈ Finset.univ, ‖(P j).comp (ContinuousLinearMap.adjoint (slow j))‖ ≤ K ^ m := fun j _ =>
      (opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
        (norm_adjoint_slow h j)).trans (hP j))
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ']
    gcongr
  have hN : ‖N‖ ≤ K ^ m :=
    (opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (norm_adjoint_fast h)).trans hPf)
  have hNN : ∀ u, N (N u) = 0 := fun u => by
    simp only [hNdef, comp_apply, hPf0, map_zero]
  have hyz : y = z + N z + (ρ : ℂ) • M z := rfl
  have hz : z = (y - (ρ : ℂ) • M z) - N (y - (ρ : ℂ) • M z) := by
    rw [show y - (ρ : ℂ) • M z = z + N z by rw [hyz]; abel, map_add, hNN]
    abel
  have h1 : ‖y - (ρ : ℂ) • M z‖ ≤ ‖y‖ + |ρ| * (K ^ (m + 1) * ‖z‖) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    exact M.le_of_opNorm_le hM z
  have h2 : ‖z‖ ≤ (1 + K ^ m) * ‖y - (ρ : ℂ) • M z‖ := by
    conv_lhs => rw [hz]
    refine (norm_sub_le _ _).trans ?_
    rw [add_mul, one_mul]
    gcongr
    exact N.le_of_opNorm_le hN _
  have h3 : 1 + K ^ m ≤ K ^ (m + 1) := by
    have : (1 : ℝ) ≤ K ^ m := one_le_pow₀ hK1
    rw [pow_succ]
    nlinarith only [this, hK]
  have h4 : ‖z‖ ≤ K ^ (m + 1) * ‖y‖ + |ρ| * K ^ (2 * m + 2) * ‖z‖ := by
    refine h2.trans ((mul_le_mul h3 h1 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_))
    rw [show 2 * m + 2 = (m + 1) + (m + 1) by ring, pow_add]
    ring
  have h5 : |ρ| * K ^ (2 * m + 2) ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_right hρ (by positivity)).trans ?_
    rw [show 2 * m + 3 = 2 * m + 2 + 1 by ring, pow_succ, mul_inv, mul_right_comm,
      inv_mul_cancel₀ (by positivity), one_mul, one_div]
    exact inv_anti₀ two_pos hK
  have h6 : ‖z‖ ≤ 2 * (K ^ (m + 1) * ‖y‖) := by
    have := mul_le_mul_of_nonneg_right h5 (norm_nonneg z)
    linarith
  refine h6.trans ?_
  rw [show m + 2 = m + 1 + 1 by ring, pow_succ _ (m + 1), mul_comm (K ^ (m + 1)) K, mul_assoc]
  gcongr

theorem ham_estimate (h : PoleSplit slow fast) (hK : 2 ≤ K) (hcard : (Fintype.card σ : ℝ) ≤ K)
    {m c : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ (K ^ (2 * c + m + 3 + m + 4))⁻¹)
    {Λ : σ → V →L[ℂ] V} {R : σ → V →L[ℂ] F} {Q : σ → V →L[ℂ] U} {Qf : F →L[ℂ] U}
    {Xf : F →L[ℂ] F} (hR : ∀ j, ‖R j‖ ≤ K ^ m) (hQ : ∀ j, ‖Q j‖ ≤ K ^ m)
    (hQf : ‖Qf‖ ≤ K ^ m) (hQf0 : ∀ f, ContinuousLinearMap.adjoint fast (Qf f) = 0)
    (hΛ : ∀ j v, (K ^ c)⁻¹ * ‖v‖ ^ 2 ≤ (inner ℂ v (Λ j v)).re)
    (hX : ∀ f, (K ^ c)⁻¹ * ‖f‖ ^ 2 ≤ (inner ℂ f (Xf f)).re)
    (z : U) : ‖z‖ ≤ K ^ (2 * c + m + 3 + 1) * ‖ham slow fast ρ Λ R Q Qf Xf z‖ := by
  have hK0 : (0 : ℝ) < K := by linarith
  have hK1 : (1 : ℝ) ≤ K := by linarith
  -- the limit matrix is triangular with coercive diagonal
  have h0 : ∀ u : U, ‖u‖ ≤ K ^ (2 * c + m + 3) * ‖ham0 slow fast Λ Qf Xf u‖ := by
    intro u
    set y := ham0 slow fast Λ Qf Xf u with hy
    have hf : ‖ContinuousLinearMap.adjoint fast u‖ ≤ K ^ c * ‖y‖ := by
      refine (norm_le_of_coercive (pow_pos hK0 c) (hX _)).trans ?_
      gcongr
      rw [← adjoint_fast_ham0 h Λ Qf Xf hQf0]
      exact ((ContinuousLinearMap.adjoint fast).le_of_opNorm_le (norm_adjoint_fast h) y).trans (one_mul _).le
    have hv : ∀ k, ‖ContinuousLinearMap.adjoint (slow k) u‖ ≤ K ^ (2 * c + m + 1) * ‖y‖ := by
      intro k
      have h1 : Λ k (ContinuousLinearMap.adjoint (slow k) u) =
          ContinuousLinearMap.adjoint (slow k) y - ContinuousLinearMap.adjoint (slow k) (Qf
              (ContinuousLinearMap.adjoint fast u)) := by
        rw [hy, adjoint_slow_ham0 h, add_sub_cancel_right]
      have h2 : ‖Λ k (ContinuousLinearMap.adjoint (slow k) u)‖ ≤ ‖y‖ + K ^ m * (K ^ c * ‖y‖) := by
        rw [h1]
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · exact ((ContinuousLinearMap.adjoint (slow k)).le_of_opNorm_le (norm_adjoint_slow h k) y).trans (one_mul _).le
        · refine ((ContinuousLinearMap.adjoint (slow k)).le_of_opNorm_le (norm_adjoint_slow h k) _).trans ?_
          rw [one_mul]
          exact (Qf.le_of_opNorm_le hQf _).trans (by gcongr)
      have h3 : ‖y‖ + K ^ m * (K ^ c * ‖y‖) ≤ K ^ (c + m + 1) * ‖y‖ := by
        have h4 : 1 + K ^ m * K ^ c ≤ K ^ (c + m + 1) := by
          have : (1 : ℝ) ≤ K ^ m * K ^ c :=
            one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK1) (one_le_pow₀ hK1)
          rw [pow_succ, pow_add, mul_comm (K ^ c)]
          nlinarith only [this, hK]
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h4 (norm_nonneg y))
        ring
      refine (norm_le_of_coercive (pow_pos hK0 c) (hΛ k _)).trans ?_
      refine (mul_le_mul_of_nonneg_left (h2.trans h3) (pow_nonneg hK0.le c)).trans (le_of_eq ?_)
      rw [← mul_assoc, ← pow_add]
      congr 2
      ring
    have hu : ‖u‖ ≤ ∑ k, ‖ContinuousLinearMap.adjoint (slow k) u‖ +
        ‖ContinuousLinearMap.adjoint fast u‖ := by
      conv_lhs => rw [← h.total u]
      refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans ?_) ?_)
      · exact Finset.sum_le_sum fun k _ => (h.slow_norm _ _).le
      · exact (h.fast_norm _).le
    have hs : ∑ k, ‖ContinuousLinearMap.adjoint (slow k) u‖ ≤ K ^ (2 * c + m + 2) * ‖y‖ := by
      refine (Finset.sum_le_sum fun k _ => hv k).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        show 2 * c + m + 2 = (2 * c + m + 1) + 1 by ring, pow_succ' K (2 * c + m + 1),
        mul_assoc K]
      gcongr
    have hf' : ‖ContinuousLinearMap.adjoint fast u‖ ≤ K ^ (2 * c + m + 2) * ‖y‖ :=
      hf.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK1 (by omega)) (norm_nonneg _))
    refine hu.trans ((add_le_add hs hf').trans ?_)
    rw [show 2 * c + m + 3 = (2 * c + m + 2) + 1 by ring, pow_succ _ (2 * c + m + 2)]
    have : 0 ≤ K ^ (2 * c + m + 2) * ‖y‖ := by positivity
    nlinarith only [this, hK]
  -- perturbation in ρ
  set H1 := ham1 slow fast ρ R Q with hH1
  have hρ1 : |ρ| ≤ 1 := hρ.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hK1))
  have hH : ‖H1‖ ≤ K ^ (m + 3) := by
    refine (norm_sum_le _ _).trans ?_
    have hj : ∀ j ∈ Finset.univ, ‖(Q j - (proj fast).comp (Q j) + fast.comp (R j) +
        (ρ : ℂ) • (proj fast).comp (Q j)).comp (ContinuousLinearMap.adjoint (slow j))‖ ≤ 4 * K ^ m := by
      intro j _
      refine (opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
        (norm_adjoint_slow h j)).trans ?_)
      have hp : ‖(proj fast).comp (Q j)‖ ≤ K ^ m :=
        (opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (norm_proj h)).trans
          (hQ j))
      have hr : ‖fast.comp (R j)‖ ≤ K ^ m :=
        (opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (norm_fast h)).trans
          (hR j))
      have hs : ‖(ρ : ℂ) • (proj fast).comp (Q j)‖ ≤ K ^ m := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) hρ1).trans hp
      refine (norm_add_le _ _).trans ?_
      refine (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add (hQ j) hp)) hr)) hs).trans (le_of_eq (by ring))
    refine (Finset.sum_le_sum hj).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h4 : (4 : ℝ) ≤ K ^ 2 := by nlinarith only [hK]
    calc (Fintype.card σ : ℝ) * (4 * K ^ m) ≤ K * (K ^ 2 * K ^ m) := by gcongr
      _ = K ^ (m + 3) := by ring
  have h1 : ‖z‖ ≤ K ^ (2 * c + m + 3) * ‖ham slow fast ρ Λ R Q Qf Xf z‖ +
      |ρ| * K ^ (2 * c + m + 3 + (m + 3)) * ‖z‖ := by
    have e : ham0 slow fast Λ Qf Xf z = ham slow fast ρ Λ R Q Qf Xf z - (ρ : ℂ) • H1 z := by
      rw [ham, add_apply, smul_apply, hH1, add_sub_cancel_right]
    have h2 : ‖ham0 slow fast Λ Qf Xf z‖ ≤
        ‖ham slow fast ρ Λ R Q Qf Xf z‖ + |ρ| * (K ^ (m + 3) * ‖z‖) := by
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      gcongr
      exact H1.le_of_opNorm_le hH z
    refine (h0 z).trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_))
    rw [pow_add K (2 * c + m + 3) (m + 3)]
    ring
  have h5 : |ρ| * K ^ (2 * c + m + 3 + (m + 3)) ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_right hρ (by positivity)).trans ?_
    rw [show 2 * c + m + 3 + m + 4 = 2 * c + m + 3 + (m + 3) + 1 by ring, pow_succ, mul_inv,
      mul_right_comm, inv_mul_cancel₀ (by positivity), one_mul, one_div]
    exact inv_anti₀ two_pos hK
  have h6 : ‖z‖ ≤ 2 * (K ^ (2 * c + m + 3) * ‖ham slow fast ρ Λ R Q Qf Xf z‖) := by
    have := mul_le_mul_of_nonneg_right h5 (norm_nonneg z)
    linarith
  refine h6.trans ?_
  rw [pow_succ _ (2 * c + m + 3), mul_comm (K ^ (2 * c + m + 3)) K, mul_assoc]
  gcongr

end Point

/-! ### The assembled families -/

/-- A family with bounded derivative is Lipschitz in the radius, down to `ρ = 0`. -/
theorem radius_lipschitz {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {r : ℝ} {T : Set E} {f : ℝ × E → V} {C : ℝ}
    (hf : DifferentiableOn ℝ f (Ioo (-r) r ×ˢ T)) (hT : IsOpen T)
    (hC : ∀ x ∈ Ioo (-r) r ×ˢ T, ‖iteratedFDeriv ℝ 1 f x‖ ≤ C) {ρ : ℝ} {θ : E}
    (hρ : ρ ∈ Ioo 0 r) (hθ : θ ∈ T) : ‖f (ρ, θ) - f (0, θ)‖ ≤ C * ρ := by
  have hconv : Convex ℝ (Ioo (-r) r ×ˢ {θ}) := (convex_Ioo _ _).prod (convex_singleton θ)
  have hsub : Ioo (-r) r ×ˢ {θ} ⊆ Ioo (-r) r ×ˢ T :=
    prod_mono subset_rfl (singleton_subset_iff.2 hθ)
  have h0 : ((0 : ℝ), θ) ∈ Ioo (-r) r ×ˢ {θ} :=
    ⟨⟨by linarith [hρ.1, hρ.2], hρ.1.trans hρ.2⟩, rfl⟩
  have h1 : (ρ, θ) ∈ Ioo (-r) r ×ˢ {θ} := ⟨⟨by linarith [hρ.1, hρ.2], hρ.2⟩, rfl⟩
  have h := hconv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f) (C := C)
    (fun x hx => (hf x (hsub hx)).differentiableAt
      ((isOpen_Ioo.prod hT).mem_nhds (hsub hx)))
    (fun x hx => by
      have := hC x (hsub hx)
      rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at this) h0 h1
  rwa [Prod.mk_sub_mk, sub_self, sub_zero, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg ρ),
    Real.norm_of_nonneg hρ.1.le] at h

theorem assembly (h1 : RegSlowColumns.Stmt) (h2 : RegFastColumns.Stmt) : RegPoleValue.Stmt := by
  intro e
  obtain ⟨b1, e1, hb1, H1⟩ := h1 e
  obtain ⟨b2, e2, -, H2⟩ := h2 e
  set α : ℕ → ℕ := fun j => e j + e1 j + e2 j with hα
  set m := α 0 with hm
  set c0 := max b1 b2 with hc0
  set hh := 2 * c0 + m + 3 with hhh
  set d := max c0 (max (hh + m + 4) (2 * m + 3)) with hd
  set kX := kOut α (m + 2)
  set kN := kSec α (hh + 1)
  refine ⟨max d (max (kX 1) (kN 1)), fun j => kX j + kN j, by omega, ?_⟩
  intro σ E V F U W G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K Θ Θ' slow fast o a τ hK hfam
    hΘ' hball
  have hK0 : (0 : ℝ) < K := by linarith
  have hK1 : (1 : ℝ) ≤ K := by linarith
  have hsp := hfam.split
  have hsub : Θ' ⊆ Θ := fun θ hθ => hball θ hθ (Metric.mem_ball_self (by positivity))
  have hslow := H1 σ E V F U W G K Θ Θ' slow fast o a τ hK hfam hΘ' hball
  obtain ⟨P, Q, X, g, P₀, X₀, hP, hQ, hX, hzero, hfast⟩ :=
    H2 σ E V F U W G K Θ Θ' slow fast o a τ hK hfam hΘ' hball
  choose Pj Qj Λj Rj gj hPj hQj hΛj hRj hcol using hslow
  -- the common domain
  have hrad : ∀ {p q : ℕ}, p ≤ q → (K ^ q)⁻¹ ≤ (K ^ p)⁻¹ := fun hpq =>
    inv_anti₀ (pow_pos hK0 _) (pow_le_pow_right₀ hK1 hpq)
  have hdom : ∀ {p q : ℕ}, p ≤ q →
      Ioo (-(K ^ q)⁻¹) (K ^ q)⁻¹ ×ˢ Θ' ⊆ Ioo (-(K ^ p)⁻¹) (K ^ p)⁻¹ ×ˢ Θ' := fun hpq =>
    prod_mono (Ioo_subset_Ioo (neg_le_neg (hrad hpq)) (hrad hpq)) subset_rfl
  set D : Set (ℝ × E) := Ioo (-(K ^ d)⁻¹) (K ^ d)⁻¹ ×ˢ Θ' with hD
  have hDo : IsOpen D := isOpen_Ioo.prod hΘ'
  have hD1 : D ⊆ Ioo (-(K ^ b1)⁻¹) (K ^ b1)⁻¹ ×ˢ Θ' := hdom (by omega)
  have hD2 : D ⊆ Ioo (-(K ^ b2)⁻¹) (K ^ b2)⁻¹ ×ˢ Θ' := hdom (by omega)
  have hD0 : D ⊆ Ioo (-(K ^ e 0)⁻¹) (K ^ e 0)⁻¹ ×ˢ Θ :=
    (hdom (p := e 0) (by omega)).trans (prod_mono subset_rfl hsub)
  have hDρ : ∀ x ∈ D, |x.1| ≤ 1 := fun x hx =>
    (abs_lt.2 hx.1).le.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hK1))
  -- the bounds of the data
  have mono : ∀ {Y : Type _} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℝ × E → Y} {a : ℕ → ℕ},
      PowerBound D K a f → (∀ j, a j ≤ α j) → PowerBound D K α f := fun hf ha =>
    pb_mono hf hK1 ha
  have le0 : ∀ j, e j ≤ α j := fun j => by simp only [hα]; omega
  have le1 : ∀ j, e1 j ≤ α j := fun j => by simp only [hα]; omega
  have le2 : ∀ j, e2 j ≤ α j := fun j => by simp only [hα]; omega
  have bP : PowerBound D K α P := mono (pb_restrict hP hD2) le2
  have bQ : PowerBound D K α Q := mono (pb_restrict hQ hD2) le2
  have bX : PowerBound D K α X := mono (pb_restrict hX hD2) le2
  have bPj : ∀ j, PowerBound D K α (Pj j) := fun j => mono (pb_restrict (hPj j) hD1) le1
  have bQj : ∀ j, PowerBound D K α (Qj j) := fun j => mono (pb_restrict (hQj j) hD1) le1
  have bΛj : ∀ j, PowerBound D K α (Λj j) := fun j => mono (pb_restrict (hΛj j) hD1) le1
  have bRj : ∀ j, PowerBound D K α (Rj j) := fun j => mono (pb_restrict (hRj j) hD1) le1
  have bτ : ∀ j, PowerBound D K α (τ j) := fun j => mono (pb_restrict (hfam.τ_bound j) hD0) le0
  have bT : PowerBound D K α (fun x => (o x).tangent) :=
    mono (pb_restrict hfam.tangent_bound hD0) le0
  have n0 : ∀ {Y : Type _} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℝ × E → Y},
      PowerBound D K α f → ∀ x ∈ D, ‖f x‖ ≤ K ^ m := fun hf x hx => by
    simpa only [norm_iteratedFDeriv_zero] using hf.2 0 x hx
  -- constants
  have cslow : ∀ j, PowerBound D K eZ (fun _ : ℝ × E => slow j) := fun j =>
    pb_const _ (norm_slow hsp j)
  have cadj : ∀ j, PowerBound D K eZ (fun _ : ℝ × E => ContinuousLinearMap.adjoint (slow j)) := fun j =>
    pb_const _ (norm_adjoint_slow hsp j)
  have cfast : PowerBound D K eZ (fun _ : ℝ × E => fast) := pb_const _ (norm_fast hsp)
  have cafast : PowerBound D K eZ (fun _ : ℝ × E => ContinuousLinearMap.adjoint fast) :=
    pb_const _ (norm_adjoint_fast hsp)
  have cproj : PowerBound D K eZ (fun _ : ℝ × E => proj fast) := pb_const _ (norm_proj hsp)
  have cone : PowerBound D K eZ (fun _ : ℝ × E => (1 : U →L[ℂ] U)) := pb_const _ norm_id_le
  have csub : PowerBound D K eZ (fun _ : ℝ × E => (1 : U →L[ℂ] U) - proj fast) := by
    refine pb_const _ (opNorm_le_bound _ zero_le_one fun u => ?_)
    have horth : inner ℂ (u - proj fast u) (proj fast u) = 0 := by
      rw [proj, comp_apply, ← adjoint_inner_left, map_sub, adjoint_fast_fast hsp, sub_self,
        inner_zero_left]
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    rw [sub_add_cancel] at h
    rw [one_mul, sub_apply, one_apply_eq_self]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
      (by nlinarith only [h, sq_nonneg ‖proj fast u‖])
  have bρ := pb_radius (K := K) hDρ
  -- the families
  set Pot : ℝ × E → U →L[ℂ] U := fun x => pot slow fast x.1 (fun j => Pj j x) (P x) with hPot
  set Ham : ℝ × E → U →L[ℂ] U := fun x => ham slow fast x.1 (fun j => Λj j x) (fun j => Rj j x)
    (fun j => Qj j x) (Q x) (X x) with hHam
  set Sc : ℝ × E → U →L[ℂ] U := fun x => scal fast x.1 with hSc
  set Flux : ℝ × E → U →L[ℂ] U := fun x => (Sc x).comp (Ham x) with hFlux
  set Tr : ℝ × E → G →L[ℂ] U := fun x =>
    (∑ j, (slow j).comp (ContinuousLinearMap.adjoint (τ j x))) + fast.comp (ContinuousLinearMap.adjoint
        ((o x).tangent.comp fast))
    with hTr
  have bPot : PowerBound D K (kPot α) Pot :=
    pb_add (pb_add cone (pb_comp bP cafast hDo hK) hDo hK)
      (pb_smul bρ (pb_sum (fun j => pb_comp (bPj j) (cadj j) hDo hK) hDo hK0.le hfam.card_le)
        hDo hK) hDo hK
  have bOne : ∀ j, PowerBound D K (kOne α) (fun x =>
      (Qj j x - (proj fast).comp (Qj j x) + fast.comp (Rj j x) +
        (x.1 : ℂ) • (proj fast).comp (Qj j x)).comp (ContinuousLinearMap.adjoint (slow j))) := fun j =>
    pb_comp (pb_add (pb_add (pb_sub (bQj j) (pb_comp cproj (bQj j) hDo hK) hDo hK)
      (pb_comp cfast (bRj j) hDo hK) hDo hK)
      (pb_smul bρ (pb_comp cproj (bQj j) hDo hK) hDo hK) hDo hK) (cadj j) hDo hK
  have bHam : PowerBound D K (kHam α) Ham :=
    pb_add (pb_add (pb_add
      (pb_sum (fun j => pb_comp (cslow j) (pb_comp (bΛj j) (cadj j) hDo hK) hDo hK) hDo hK0.le
        hfam.card_le)
      (pb_comp cfast (pb_comp bX cafast hDo hK) hDo hK) hDo hK)
      (pb_comp bQ cafast hDo hK) hDo hK)
      (pb_smul bρ (pb_sum bOne hDo hK0.le hfam.card_le) hDo hK) hDo hK
  have bSc : PowerBound D K kScal Sc :=
    pb_add (pb_smul bρ csub hDo hK) cproj hDo hK
  have bFlux : PowerBound D K (eC kScal (kHam α)) Flux := pb_comp bSc bHam hDo hK
  have bTr : PowerBound D K (kTr α) Tr :=
    pb_add (pb_sum (fun j => pb_comp (cslow j) (pb_adjoint (bτ j) hDo) hDo hK) hDo hK0.le
      hfam.card_le) (pb_comp cfast (pb_adjoint (pb_comp bT cfast hDo hK) hDo) hDo hK) hDo hK
  -- invertibility
  have uPot : ∀ x ∈ D, IsUnit (Pot x) ∧ ‖Ring.inverse (Pot x)‖ ≤ K ^ (m + 2) := by
    intro x hx
    refine isUnit_of_bound _ (by positivity) fun z => ?_
    refine pot_estimate hsp hK hfam.card_le ((abs_lt.2 hx.1).le.trans (hrad (by omega)))
      (fun j => n0 (bPj j) x hx) (n0 bP x hx) (fun f => ((hfast x (hD2 hx)).2.1 f).1) z
  have uHam : ∀ x ∈ D, IsUnit (Ham x) ∧ ‖Ring.inverse (Ham x)‖ ≤ K ^ (hh + 1) := by
    intro x hx
    refine isUnit_of_bound _ (by positivity) fun z => ?_
    refine ham_estimate hsp hK hfam.card_le (c := c0)
      ((abs_lt.2 hx.1).le.trans (hrad (by omega)))
      (fun j => n0 (bRj j) x hx) (fun j => n0 (bQj j) x hx) (n0 bQ x hx)
      (fun f => ((hfast x (hD2 hx)).2.1 f).2) (fun j v => ?_) (fun f => ?_) z
    · refine le_trans ?_ ((hcol j x (hD1 hx)).1 v)
      gcongr
      omega
    · refine le_trans ?_ ((hfast x (hD2 hx)).1 f)
      gcongr
      omega
  set XX : ℝ × E → U →L[ℂ] U := fun x => (Flux x).comp (Ring.inverse (Pot x)) with hXX
  set XX' : ℝ × E → U →L[ℂ] U := fun x => (Pot x).comp (Ring.inverse (Flux x)) with hXX'
  set NN : ℝ × E → G →L[ℂ] G := fun x =>
    (o x).tangent.comp ((Pot x).comp ((Ring.inverse (Ham x)).comp (Tr x))) with hNN
  have bXX : PowerBound D K kX XX :=
    pb_comp bFlux (pb_inverse bPot hDo hK (fun x hx => (uPot x hx).1) fun x hx => (uPot x hx).2)
      hDo hK
  have bNN : PowerBound D K kN NN :=
    pb_comp bT (pb_comp bPot (pb_comp
      (pb_inverse bHam hDo hK (fun x hx => (uHam x hx).1) fun x hx => (uHam x hx).2) bTr hDo hK)
      hDo hK) hDo hK
  -- the values at `ρ = 0`
  set θ₀ : E := Classical.epsilon (fun θ => θ ∈ Θ') with hθ₀
  set X0 : U →L[ℂ] U := fast.comp (X₀.comp (ContinuousLinearMap.adjoint fast)) with hX0
  set T0 : F →L[ℂ] G := (o (0, θ₀)).tangent.comp fast with hT0
  set N0 : G →L[ℂ] G := T0.comp ((Ring.inverse X₀).comp (ContinuousLinearMap.adjoint T0)) with hN0
  have mem0 : ∀ θ ∈ Θ', ((0 : ℝ), θ) ∈ D := fun θ hθ =>
    ⟨⟨neg_lt_zero.2 (by positivity), by positivity⟩, hθ⟩
  have hXunit : ∀ θ ∈ Θ', IsUnit X₀ := fun θ hθ => by
    have hinj : ∀ f, ‖f‖ ≤ K ^ b2 * ‖X₀ f‖ := fun f => by
      rw [← (hzero θ hθ).2]
      exact norm_le_of_coercive (pow_pos hK0 b2) ((hfast _ (hD2 (mem0 θ hθ))).1 f)
    exact (isUnit_of_bound X₀ (by positivity) hinj).1
  have atZero : ∀ θ ∈ Θ', XX (0, θ) = X0 ∧ NN (0, θ) = N0 := by
    intro θ hθ
    have h0 := mem0 θ hθ
    have hP0 : P (0, θ) = P₀ := (hzero θ hθ).1
    have hX00 : X (0, θ) = X₀ := (hzero θ hθ).2
    have hPf : ∀ f, ContinuousLinearMap.adjoint fast (P₀ f) = 0 := fun f => by
      rw [← hP0]
      exact ((hfast _ (hD2 h0)).2.1 f).1
    have hQf : ∀ f, ContinuousLinearMap.adjoint fast (Q (0, θ) f) = 0 := fun f => ((hfast _ (hD2 h0)).2.1 f).2
    have hPot0 : ∀ u, Pot (0, θ) u = u + P₀ (ContinuousLinearMap.adjoint fast u) := fun u => by
      simp only [hPot, pot, add_apply, one_apply_eq_self, comp_apply,
        Complex.ofReal_zero, zero_smul, add_zero, hP0]
    have haPot : ∀ u, ContinuousLinearMap.adjoint fast (Pot (0, θ) u) = ContinuousLinearMap.adjoint fast u :=
        fun u => by
      rw [hPot0, map_add, hPf, add_zero]
    have haHam : ∀ u, ContinuousLinearMap.adjoint fast (Ham (0, θ) u) = X₀ (ContinuousLinearMap.adjoint fast u) :=
        fun u => by
      simp only [hHam, ham, Complex.ofReal_zero, zero_smul, add_zero]
      rw [adjoint_fast_ham0 hsp _ _ _ hQf, hX00]
    constructor
    · have h : Flux (0, θ) = X0.comp (Pot (0, θ)) := by
        ext u
        have hF : Flux (0, θ) u = fast (ContinuousLinearMap.adjoint fast (Ham (0, θ) u)) := by
          simp only [hFlux, hSc, comp_apply, scal_apply, Complex.ofReal_zero, zero_smul,
            zero_add, proj]
        rw [hF, haHam, comp_apply, hX0, comp_apply, comp_apply, haPot]
      change (Flux (0, θ)).comp (Ring.inverse (Pot (0, θ))) = X0
      rw [h, comp_assoc, ← mul_def (Pot (0, θ)),
        Ring.mul_inverse_cancel _ (uPot _ h0).1, one_def, comp_id]
    · have hXu : IsUnit X₀ := hXunit θ hθ
      have hT : (o (0, θ)).tangent = (o (0, θ₀)).tangent := by
        have hθ0 : θ₀ ∈ Θ' := Classical.epsilon_spec (p := fun θ => θ ∈ Θ') ⟨θ, hθ⟩
        rw [hfam.rigid θ (hsub hθ) θ₀ (hsub hθ0)]
      have hTP : ∀ u, (o (0, θ)).tangent (Pot (0, θ) u) = T0 (ContinuousLinearMap.adjoint fast u) := fun u => by
        have hv : ∀ (j : σ) v, (o (0, θ)).tangent (slow j v) = 0 := fun j v => by
          rw [hfam.tangent_slow _ (hD0 h0)]
          simp only [Complex.ofReal_zero, zero_smul]
        have hTu : ∀ w, (o (0, θ)).tangent w = T0 (ContinuousLinearMap.adjoint fast w) := fun w => by
          conv_lhs => rw [← hsp.total w]
          simp only [map_add, map_sum, hv, Finset.sum_const_zero, zero_add]
          rw [hT]
          rfl
        rw [hTu, haPot]
      have haTr : ∀ q, ContinuousLinearMap.adjoint fast (Tr (0, θ) q) = ContinuousLinearMap.adjoint T0 q :=
          fun q => by
        simp only [hTr, add_apply, sum_apply, comp_apply, map_add, map_sum,
          adjoint_fast_slow hsp, Finset.sum_const_zero, zero_add, adjoint_fast_fast hsp, hT0, hT]
      have hinv : ∀ q, ContinuousLinearMap.adjoint fast (Ring.inverse (Ham (0, θ)) q) =
          Ring.inverse X₀ (ContinuousLinearMap.adjoint fast q) := fun q => by
        have h3 : Ham (0, θ) (Ring.inverse (Ham (0, θ)) q) = q := by
          have := DFunLike.congr_fun (Ring.mul_inverse_cancel _ (uHam _ h0).1) q
          simpa only [mul_apply_eq_comp, one_apply_eq_self] using this
        have h4 : ∀ f, Ring.inverse X₀ (X₀ f) = f := fun f => by
          have := DFunLike.congr_fun (Ring.inverse_mul_cancel _ hXu) f
          simpa only [mul_apply_eq_comp, one_apply_eq_self] using this
        conv_rhs => rw [← h3, haHam, h4]
      ext q
      simp only [hNN, hN0, comp_apply]
      rw [hTP, hinv, haTr]
  -- the final domain
  set b := max d (max (kX 1) (kN 1)) with hb
  set S : Set (ℝ × E) := Ioo 0 (K ^ b)⁻¹ ×ˢ Θ' with hS
  have hSo : IsOpen S := isOpen_Ioo.prod hΘ'
  have hSD : S ⊆ D := prod_mono (Ioo_subset_Ioo (neg_nonpos.2 (by positivity))
    (hrad (le_max_left _ _))) subset_rfl
  have point : ∀ x ∈ S, IsUnit (Flux x) ∧
      (o x).tangent.comp ((XX' x).comp (ContinuousLinearMap.adjoint (o x).tangent)) = NN x := by
    intro x hx
    have hxD := hSD hx
    have hρ : (x.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.1.1.ne'
    set Si : U →L[ℂ] U := (x.1 : ℂ)⁻¹ • (1 - proj fast) + proj fast with hSi
    have hpp : ∀ u, proj fast (proj fast u) = proj fast u := proj_proj hsp
    have s1 : (Sc x).comp Si = 1 := by
      ext u
      simp only [hSc, hSi, comp_apply, scal_apply, add_apply, smul_apply, sub_apply,
        one_apply_eq_self, map_add, map_sub, map_smul, hpp, sub_self, smul_zero, zero_add,
        add_sub_cancel_right]
      rw [inv_smul_smul₀ hρ, sub_add_cancel]
    have s2 : Si.comp (Sc x) = 1 := by
      ext u
      simp only [hSc, hSi, comp_apply, scal_apply, add_apply, smul_apply, sub_apply,
        one_apply_eq_self, map_add, map_sub, map_smul, hpp, sub_self, smul_zero, zero_add,
        add_sub_cancel_right]
      rw [smul_inv_smul₀ hρ, sub_add_cancel]
    let uS : (U →L[ℂ] U)ˣ := ⟨Sc x, Si, s1, s2⟩
    have hFu : IsUnit (Flux x) := (show IsUnit (Sc x) from uS.isUnit).mul (uHam x hxD).1
    have hFi : Ring.inverse (Flux x) = (Ring.inverse (Ham x)).comp Si := by
      obtain ⟨uH, huH⟩ := (uHam x hxD).1
      change Ring.inverse ((uS : U →L[ℂ] U) * Ham x) = Ring.inverse (Ham x) * Si
      rw [← huH, ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, mul_inv_rev, Units.val_mul]
      rfl
    have hT : (o x).tangent = (x.1 : ℂ) • (∑ j, (τ j x).comp (ContinuousLinearMap.adjoint (slow j))) +
        ((o x).tangent.comp fast).comp (ContinuousLinearMap.adjoint fast) := by
      ext u
      conv_lhs => rw [← hsp.total u]
      simp only [map_add, map_sum, hfam.tangent_slow x (hD0 hxD), add_apply, smul_apply,
        sum_apply, comp_apply, Finset.smul_sum]
    have hTa : ContinuousLinearMap.adjoint (o x).tangent =
        (x.1 : ℂ) • (∑ j, (slow j).comp (ContinuousLinearMap.adjoint (τ j x))) +
        fast.comp (ContinuousLinearMap.adjoint ((o x).tangent.comp fast)) := by
      conv_lhs => rw [hT]
      simp only [map_add, map_smulₛₗ, map_sum, adjoint_comp, adjoint_adjoint, Complex.conj_ofReal]
    have hSTr : (Sc x).comp (Tr x) = ContinuousLinearMap.adjoint (o x).tangent := by
      rw [hTa]
      have ss : ∀ j v, Sc x (slow j v) = (x.1 : ℂ) • slow j v := fun j v => by
        simp only [hSc, scal_apply, proj_slow hsp, sub_zero, add_zero]
      have sf : ∀ f, Sc x (fast f) = fast f := fun f => by
        simp only [hSc, scal_apply, proj_fast hsp, sub_self, smul_zero, zero_add]
      ext q
      simp only [hTr, comp_apply, add_apply, smul_apply, sum_apply, map_add, map_sum, ss, sf,
        Finset.smul_sum]
    refine ⟨hFu, ?_⟩
    have hSiT : Si.comp (ContinuousLinearMap.adjoint (o x).tangent) = Tr x := by
      rw [← hSTr, ← comp_assoc, s2, one_def, id_comp]
    simp only [hXX', hNN, hFi, comp_assoc, hSiT]
  have tang : ∀ θ ∈ Θ', (o (0, θ)).tangent = (o (0, θ₀)).tangent := fun θ hθ => by
    have hθ0 : θ₀ ∈ Θ' := Classical.epsilon_spec (p := fun θ => θ ∈ Θ') ⟨θ, hθ⟩
    rw [hfam.rigid θ (hsub hθ) θ₀ (hsub hθ0)]
  -- the fast layer at `ρ = 0`
  have fastGraph : ∀ θ ∈ Θ', GraphInvariant ((o (0, θ)).fastPart fast).generator X₀ ∧
      (∀ f, 0 ≤ (inner ℂ f (X₀ f)).re) ∧
      ∀ f, Ring.inverse X₀ (X₀ f) = f ∧ X₀ (Ring.inverse X₀ f) = f := by
    intro θ hθ
    have h0 := mem0 θ hθ
    have hP0 : P (0, θ) = P₀ := (hzero θ hθ).1
    have hX00 : X (0, θ) = X₀ := (hzero θ hθ).2
    have hPf : ∀ f, ContinuousLinearMap.adjoint fast (P₀ f) = 0 := fun f => by
      rw [← hP0]
      exact ((hfast _ (hD2 h0)).2.1 f).1
    refine ⟨?_, fun f => ?_, fun f => ⟨?_, ?_⟩⟩
    · -- the slow part of the fast potential does not contribute to the gradient
      have hslow0 : ∀ u, ContinuousLinearMap.adjoint fast u = 0 →
          ContinuousLinearMap.adjoint fast ((o (0, θ)).generator (u, 0)).1 = 0 ∧
            ((o (0, θ)).generator (u, 0)).2 = 0 := by
        intro u hu
        have hus : u = ∑ j, slow j (ContinuousLinearMap.adjoint (slow j) u) := by
          conv_lhs => rw [← hsp.total u, hu, map_zero, add_zero]
        have htan : (o (0, θ)).tangent u = 0 := by
          rw [hus, map_sum]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [hfam.tangent_slow _ (hD0 h0)]
          simp only [Complex.ofReal_zero, zero_smul]
        have hslope : (o (0, θ)).slope (u, 0) = 0 := by
          simp only [LayerOps.slope, comp_apply, sub_apply, coe_fst', coe_snd', htan, map_zero,
            sub_self]
        have hflux : (o (0, θ)).flux (u, 0) = 0 := by
          simp only [LayerOps.flux, LayerOps.gradient, comp_apply, sub_apply, coe_fst', htan,
            hslope, map_zero, sub_self]
        have hphase : ContinuousLinearMap.adjoint fast ((o (0, θ)).phase u) = 0 := by
          rw [hus, map_sum, map_sum]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [hfam.phase_slow _ (hD0 h0), map_smul, adjoint_fast_slow hsp, smul_zero]
        constructor
        · simp only [LayerOps.generator, prod_apply, add_apply, comp_apply, coe_fst',
            hslope, map_zero, add_zero, hphase]
        · simp only [LayerOps.generator, prod_apply, sub_apply, comp_apply, coe_snd',
            hflux, map_zero, sub_self]
      have hfp : ∀ z : F × F, ((o (0, θ)).fastPart fast).generator z =
          (ContinuousLinearMap.adjoint fast ((o (0, θ)).generator (fast z.1, fast z.2)).1,
            ContinuousLinearMap.adjoint fast ((o (0, θ)).generator (fast z.1, fast z.2)).2) := by
        intro z
        have hs : ((o (0, θ)).fastPart fast).slope z = (o (0, θ)).slope (fast z.1, fast z.2) := rfl
        have hf : ((o (0, θ)).fastPart fast).flux z = (o (0, θ)).flux (fast z.1, fast z.2) := rfl
        refine Prod.ext ?_ ?_
        · change ((o (0, θ)).fastPart fast).phase z.1 + ContinuousLinearMap.adjoint
              ((o (0, θ)).fastPart fast).embed (((o (0, θ)).fastPart fast).slope z) =
            ContinuousLinearMap.adjoint fast ((o (0, θ)).phase (fast z.1) +
              ContinuousLinearMap.adjoint (o (0, θ)).embed ((o (0, θ)).slope (fast z.1, fast z.2)))
          rw [hs, map_add]
          simp only [LayerOps.fastPart, adjoint_comp, comp_apply]
        · change ((o (0, θ)).fastPart fast).phase z.2 - ContinuousLinearMap.adjoint
              ((o (0, θ)).fastPart fast).tangent (((o (0, θ)).fastPart fast).flux z) =
            ContinuousLinearMap.adjoint fast ((o (0, θ)).phase (fast z.2) -
              ContinuousLinearMap.adjoint (o (0, θ)).tangent ((o (0, θ)).flux (fast z.1, fast z.2)))
          rw [hf, map_sub]
          simp only [LayerOps.fastPart, adjoint_comp, comp_apply]
      have key : ∀ f, ((o (0, θ)).fastPart fast).generator (f, X₀ f) =
          (g (0, θ) f, X₀ (g (0, θ) f)) := by
        intro f
        have h := (hfast _ (hD2 h0)).2.2.1 f
        simp only [hP0, hX00, Complex.ofReal_zero, zero_smul, add_zero] at h
        have hsplit : (o (0, θ)).generator (fast f, fast (X₀ f)) =
            (o (0, θ)).generator (fast f + P₀ f, fast (X₀ f)) -
              (o (0, θ)).generator (P₀ f, 0) := by
          rw [← map_sub, Prod.mk_sub_mk, add_sub_cancel_right, sub_zero]
        obtain ⟨z1, z2⟩ := hslow0 (P₀ f) (hPf f)
        rw [hfp]
        simp only [hsplit, h, Prod.fst_sub, Prod.snd_sub, map_sub, z1, z2, sub_zero,
          map_add, hPf, add_zero, adjoint_fast_fast hsp]
      intro f
      rw [key]
    · have h := (hfast _ (hD2 h0)).1 f
      rw [hX00] at h
      exact le_trans (by positivity) h
    · have := DFunLike.congr_fun (Ring.inverse_mul_cancel X₀ (hXunit θ hθ)) f
      simpa only [mul_apply_eq_comp, one_apply_eq_self] using this
    · have := DFunLike.congr_fun (Ring.mul_inverse_cancel X₀ (hXunit θ hθ)) f
      simpa only [mul_apply_eq_comp, one_apply_eq_self] using this
  refine ⟨XX, XX', X₀, Ring.inverse X₀, ?_, ?_, fun x hx => ?_⟩
  · exact pb_mono (pb_restrict bXX hSD) hK1 fun j => Nat.le_add_right _ _
  · refine pb_mono (pb_congr (pb_restrict bNN hSD) hSo fun x hx => (point x hx).2) hK1
      fun j => Nat.le_add_left _ _
  have hxD := hSD hx
  obtain ⟨hFu, hNx⟩ := point x hx
  have hPu := (uPot x hxD).1
  have cancel : ∀ {T : U →L[ℂ] U}, IsUnit T →
      (∀ u, T (Ring.inverse T u) = u) ∧ ∀ u, Ring.inverse T (T u) = u := by
    intro T hT
    refine ⟨fun u => ?_, fun u => ?_⟩
    · have := DFunLike.congr_fun (Ring.mul_inverse_cancel T hT) u
      simpa only [mul_apply_eq_comp, one_apply_eq_self] using this
    · have := DFunLike.congr_fun (Ring.inverse_mul_cancel T hT) u
      simpa only [mul_apply_eq_comp, one_apply_eq_self] using this
  have hXP : ∀ w, XX x (Pot x w) = Flux x w := fun w => by
    simp only [hXX, comp_apply, (cancel hPu).2]
  -- the columns form an invariant space
  set gen := diag slow fast (fun j => gj j x) (g x) with hgen
  have hcolumns : ∀ w, (o x).generator (Pot x w, Flux x w) =
      (Pot x (gen w), Flux x (gen w)) := by
    have hslowc : ∀ j v, (o x).generator (Pot x (slow j v), Flux x (slow j v)) =
        (Pot x (gen (slow j v)), Flux x (gen (slow j v))) := by
      intro j v
      have hP' : ∀ v, Pot x (slow j v) = slow j v + (x.1 : ℂ) • Pj j x v := fun v =>
        pot_slow hsp _ _ _ j v
      have hF' : ∀ v, Flux x (slow j v) = (x.1 : ℂ) • (slow j (Λj j x v) + fast (Rj j x v) +
          (x.1 : ℂ) • Qj j x v) := fun v => flux_slow hsp _ _ _ _ _ _ j v
      rw [show gen (slow j v) = slow j (gj j x v) from diag_slow hsp _ _ j v, hP', hF', hP', hF']
      exact (hcol j x (hD1 hxD)).2.2.1 v
    have hfastc : ∀ f, (o x).generator (Pot x (fast f), Flux x (fast f)) =
        (Pot x (gen (fast f)), Flux x (gen (fast f))) := by
      intro f
      have hP' : ∀ f, Pot x (fast f) = fast f + P x f := fun f => pot_fast hsp _ _ _ f
      have hF' : ∀ f, Flux x (fast f) = fast (X x f) + (x.1 : ℂ) • Q x f := fun f =>
        flux_fast hsp _ _ _ _ _ _ f ((hfast x (hD2 hxD)).2.1 f).2
      rw [show gen (fast f) = fast (g x f) from diag_fast hsp _ _ f, hP', hF', hP', hF']
      exact (hfast x (hD2 hxD)).2.2.1 f
    have h : (o x).generator.comp ((Pot x).prod (Flux x)) =
        ((Pot x).prod (Flux x)).comp gen := ext_split hsp hslowc hfastc
    exact fun w => DFunLike.congr_fun h w
  have hdecay : Decays gen := by
    intro w
    have hs : ∀ j v, Filter.Tendsto (fun t : ℝ => NormedSpace.exp ((t : ℂ) • gen) (slow j v))
        Filter.atTop (nhds 0) := by
      intro j v
      have h := ((slow j).continuous.tendsto 0).comp ((hcol j x (hD1 hxD)).2.2.2 hx.1.1 v)
      rw [map_zero] at h
      exact h.congr fun t => exp_intertwine (gj j x) gen (slow j)
        (fun z => (diag_slow hsp (fun k => gj k x) (g x) j z).symm) t v
    have hf : ∀ f, Filter.Tendsto (fun t : ℝ => NormedSpace.exp ((t : ℂ) • gen) (fast f))
        Filter.atTop (nhds 0) := by
      intro f
      have h := (fast.continuous.tendsto 0).comp ((hfast x (hD2 hxD)).2.2.2 f)
      rw [map_zero] at h
      exact h.congr fun t => exp_intertwine (g x) gen fast
        (fun z => (diag_fast hsp (fun k => gj k x) (g x) z).symm) t f
    have h := (tendsto_finsetSum Finset.univ fun j _ => hs j (ContinuousLinearMap.adjoint (slow j) w)).add
      (hf (ContinuousLinearMap.adjoint fast w))
    rw [Finset.sum_const_zero, add_zero] at h
    exact h.congr fun t => by rw [← map_sum, ← map_add, hsp.total]
  obtain ⟨yinv, ynonneg, yunit⟩ := fastGraph x.2 hx.2
  refine ⟨fun u => ?_, fun u => ?_, fun u => ⟨?_, ?_⟩, yinv, ynonneg, yunit, ?_, ?_⟩
  · have h := hcolumns (Ring.inverse (Pot x) u)
    rw [(cancel hPu).1] at h
    change ((o x).generator (u, XX x u)).2 = XX x ((o x).generator (u, XX x u)).1
    rw [show XX x u = Flux x (Ring.inverse (Pot x) u) from rfl, h]
    exact (hXP _).symm
  · have h := energy_nonneg hK (hfam.layer x (hD0 hxD)) (Pot x) (Flux x) gen hcolumns hdecay
      (Ring.inverse (Pot x) u)
    rwa [(cancel hPu).1] at h
  · change Pot x (Ring.inverse (Flux x) (XX x u)) = u
    rw [show XX x u = Flux x (Ring.inverse (Pot x) u) from rfl, (cancel hFu).2, (cancel hPu).1]
  · change XX x (Pot x (Ring.inverse (Flux x) u)) = u
    rw [hXP, (cancel hFu).1]
  · have h := radius_lipschitz (r := (K ^ d)⁻¹) (T := Θ') (f := XX) (C := K ^ kX 1)
      (bXX.1.differentiableOn (by simp)) hΘ' (fun y hy => bXX.2 1 y hy) (ρ := x.1) (θ := x.2)
      ⟨hx.1.1, hx.1.2.trans_le (hrad (le_max_left _ _))⟩ hx.2
    rw [(atZero x.2 hx.2).1] at h
    exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK1 (by omega)) hx.1.1.le)
  · have h := radius_lipschitz (r := (K ^ d)⁻¹) (T := Θ') (f := NN) (C := K ^ kN 1)
      (bNN.1.differentiableOn (by simp)) hΘ' (fun y hy => bNN.2 1 y hy) (ρ := x.1) (θ := x.2)
      ⟨hx.1.1, hx.1.2.trans_le (hrad (le_max_left _ _))⟩ hx.2
    rw [(atZero x.2 hx.2).2] at h
    rw [hNx, tang x.2 hx.2]
    exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK1 (by omega)) hx.1.1.le)

end BoundaryLayers.RegPoleAssembly

namespace BoundaryLayers

public theorem RegPoleValue.of_inputs (h1 : RegSlowColumns.Stmt) (h2 : RegFastColumns.Stmt) :
    RegPoleValue.Stmt :=
  RegPoleAssembly.assembly h1 h2

end BoundaryLayers
