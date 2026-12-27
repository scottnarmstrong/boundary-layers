/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Expansion.Domain
public import BoundaryLayers.Proofs.Expansion.Flat.Domain
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Harmonic functions with an oscillating datum on the flat piece, and their decay in the frequency.
Expansion paper, Proposition 1.4(ii), Section 10. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers.Flat

/-- The harmonic function with datum `bump * cos` exists, given classical solvability. -/
theorem wave_exists (hsolve : Expansion.DomainSolve.Stmt) {ν : Point 2} (hν : ‖ν‖ = 1)
    (α κ : ℝ) : ∃ s : Point 2 → ℝ, Harm (dom ν hν α) s ∧
      ∀ p ∈ (dom ν hν α).boundary, s p = bump ν α p * Real.cos (κ * inner ℝ p (perp ν)) := by
  have hell : Elliptic 1 (identityCoeff 2 1) := by
    refine ⟨one_pos, fun y ξ => ?_⟩
    have h : energyForm (identityCoeff 2 1) y ξ = gradientNormSq ξ := by
      simp [energyForm, identityCoeff, gradientNormSq, Fin.sum_univ_two, pow_two]
    rw [h, inv_one, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  have hB : SmoothCoeffNear (closure (dom ν hν α).interior) (identityCoeff 2 1) :=
    fun i j a b => ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
  have hF : SmoothNear (closure (dom ν hν α).interior) (0 : Field 2 1) :=
    ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
  have hc : ContDiff ℝ ∞ fun x : Point 2 => Real.cos (κ * inner ℝ x (perp ν)) :=
    ContDiff.cos (contDiff_const.mul (contDiff_id.inner ℝ contDiff_const))
  have hh : SmoothNear (closure (dom ν hν α).interior) fun x : Point 2 =>
      (bump ν α x * Real.cos (κ * inner ℝ x (perp ν))) • (basis 0 : Value 1) :=
    ⟨univ, isOpen_univ, subset_univ _,
      (((bump ν α).contDiff.mul hc).smul contDiff_const).contDiffOn⟩
  obtain ⟨u, hu, heq, htr, -⟩ := hsolve (dom ν hν α) 1 (identityCoeff 2 1) le_rfl hell hB 0 _ hF hh
  refine ⟨fun y => u y 0, harm_of_field hu fun x hx => heq hx, fun p hp => ?_⟩
  change u p 0 = _
  rw [htr hp]
  simp [basis]

theorem wave_bound {ν : Point 2} {hν : ‖ν‖ = 1} {α κ : ℝ} {s : Point 2 → ℝ}
    (hs : Harm (dom ν hν α) s)
    (hb : ∀ p ∈ (dom ν hν α).boundary, s p = bump ν α p * Real.cos (κ * inner ℝ p (perp ν))) :
    ∀ x ∈ closure (dom ν hν α).interior, |s x| ≤ 1 := by
  refine abs_le_of_harm hs fun p hp => ?_
  rw [hb p hp, abs_mul, abs_of_nonneg (bump ν α).nonneg]
  exact (mul_le_of_le_one_left (abs_nonneg _) (bump ν α).le_one).trans (Real.abs_cos_le_one _)

theorem wave_close {ν : Point 2} {hν : ‖ν‖ = 1} {α κ : ℝ} {s s' : Point 2 → ℝ}
    (hs : Harm (dom ν hν α) s)
    (hb : ∀ p ∈ (dom ν hν α).boundary, s p = bump ν α p * Real.cos (κ * inner ℝ p (perp ν)))
    (hs' : Harm (dom ν hν α) s')
    (hb' : ∀ p ∈ (dom ν hν α).boundary, s' p = bump ν α p) :
    ∀ x ∈ closure (dom ν hν α).interior, |s x - s' x| ≤ |κ| := by
  refine abs_le_of_harm (hs.sub hs') fun p hp => ?_
  rw [hb p hp, hb' p hp]
  by_cases h : bump ν α p = 0
  · simp [h]
  have hq := (bump_support hp h).2
  have h1 : |Real.cos (κ * inner ℝ p (perp ν)) - 1| ≤ |κ| := by
    set y := κ * inner ℝ p (perp ν) with hy
    have h2 : |y| ≤ |κ| := by
      rw [hy, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)
    refine le_trans ?_ h2
    have h3 := Real.one_sub_sq_div_two_le_cos (x := y)
    have h4 := Real.cos_le_one y
    have h5 := Real.neg_one_le_cos y
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    rcases le_or_gt |y| 2 with h | h
    · have h6 : y ^ 2 ≤ 2 * |y| := by
        rw [← sq_abs, sq]
        exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
      linarith
    · linarith
  rw [show ∀ a c : ℝ, a * c - a = a * (c - 1) by intros; ring, abs_mul,
    abs_of_nonneg (bump ν α).nonneg]
  exact (mul_le_of_le_one_left (abs_nonneg _) (bump ν α).le_one).trans h1

/-- Product rule for the second derivative. -/
theorem iteratedDeriv_two_mul {f g : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) : iteratedDeriv 2 (fun s => f s * g s) x =
      f x * iteratedDeriv 2 g x + 2 * deriv f x * deriv g x + iteratedDeriv 2 f x * g x := by
  rw [iteratedDeriv_fun_mul hf hg]
  simp [Finset.sum_range_succ, iteratedDeriv_one]

/-- The harmonic function in the half-plane with oscillation of frequency `κ`. -/
def expo (ν : Point 2) (κ : ℝ) (x : Point 2) : ℝ :=
  Real.exp (κ * inner ℝ x ν) * Real.cos (κ * inner ℝ x (perp ν))

theorem expo_contDiff (ν : Point 2) (κ : ℝ) : ContDiff ℝ ∞ (expo ν κ) :=
  (contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)).exp.mul
    (ContDiff.cos (contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)))

theorem inner_basis_left (i : Fin 2) (w : Point 2) : inner ℝ (basis i : Point 2) w = w i := by
  simp [basis, EuclideanSpace.inner_single_left]

theorem expo_line (ν : Point 2) (κ : ℝ) (x : Point 2) (i : Fin 2) :
    deriv (fun s : ℝ => expo ν κ (x + s • basis i)) 0 =
      κ * Real.exp (κ * inner ℝ x ν) * (ν i * Real.cos (κ * inner ℝ x (perp ν)) -
        perp ν i * Real.sin (κ * inner ℝ x (perp ν))) ∧
    iteratedDeriv 2 (fun s : ℝ => expo ν κ (x + s • basis i)) 0 =
      κ ^ 2 * Real.exp (κ * inner ℝ x ν) *
        ((ν i ^ 2 - perp ν i ^ 2) * Real.cos (κ * inner ℝ x (perp ν)) -
          2 * ν i * perp ν i * Real.sin (κ * inner ℝ x (perp ν))) := by
  set A := inner ℝ x ν with hA
  set B := inner ℝ x (perp ν) with hB
  set P := ν i with hP
  set Q := perp ν i with hQ
  have h0 : (fun s : ℝ => expo ν κ (x + s • basis i)) =
      fun s => Real.exp (κ * (A + s * P)) * Real.cos (κ * (B + s * Q)) := by
    funext s
    simp only [expo, inner_add_left, real_inner_smul_left, inner_basis_left, ← hA, ← hB, ← hP,
      ← hQ]
  have he : ∀ s : ℝ, HasDerivAt (fun s => Real.exp (κ * (A + s * P)))
      (Real.exp (κ * (A + s * P)) * (κ * P)) s := by
    intro s
    have h := ((((hasDerivAt_id s).mul_const P).const_add A).const_mul κ).exp
    simpa using h
  have hin : ∀ s : ℝ, HasDerivAt (fun s => κ * (B + s * Q)) (κ * Q) s := by
    intro s
    have h := (((hasDerivAt_id s).mul_const Q).const_add B).const_mul κ
    simpa using h
  have h1 : deriv (fun s => Real.exp (κ * (A + s * P)) * Real.cos (κ * (B + s * Q))) =
      fun s => κ * (Real.exp (κ * (A + s * P)) *
        (P * Real.cos (κ * (B + s * Q)) - Q * Real.sin (κ * (B + s * Q)))) := by
    funext s
    rw [((he s).fun_mul (hin s).cos).deriv]
    ring
  have h2 := ((he 0).fun_mul (((hin 0).cos.const_mul P).fun_sub
    ((hin 0).sin.const_mul Q))).const_mul κ
  rw [h0, iteratedDeriv_succ, iteratedDeriv_one, h1, h2.deriv]
  simp only [zero_mul, add_zero]
  constructor <;> ring

theorem lap_expo {ν : Point 2} (κ : ℝ) (x : Point 2) : lap (expo ν κ) x = 0 := by
  rw [lap, Fin.sum_univ_two, (expo_line ν κ x 0).2, (expo_line ν κ x 1).2, perp_zero, perp_one]
  ring

theorem lap_barrierB {ν : Point 2} (hν : ‖ν‖ = 1) {κ : ℝ} (hκ : κ ≠ 0) (x : Point 2) :
    lap (fun y => (1 - Real.exp (κ * inner ℝ y ν)) / κ) x =
      -(κ * Real.exp (κ * inner ℝ x ν)) := by
  have h1 : ∀ i : Fin 2, iteratedDeriv 2
      (fun s : ℝ => (1 - Real.exp (κ * inner ℝ (x + s • basis i) ν)) / κ) 0 =
      -(κ * Real.exp (κ * inner ℝ x ν)) * ν i ^ 2 := by
    intro i
    have h0 : (fun s : ℝ => (1 - Real.exp (κ * inner ℝ (x + s • basis i) ν)) / κ) =
        fun s => (1 - Real.exp (κ * (inner ℝ x ν + s * ν i))) / κ := by
      funext s
      rw [inner_add_left, real_inner_smul_left, inner_basis_left]
    have he : ∀ s : ℝ, HasDerivAt (fun s => Real.exp (κ * (inner ℝ x ν + s * ν i)))
        (Real.exp (κ * (inner ℝ x ν + s * ν i)) * (κ * ν i)) s := by
      intro s
      have h := ((((hasDerivAt_id s).mul_const (ν i)).const_add (inner ℝ x ν)).const_mul κ).exp
      simpa using h
    have h2 : deriv (fun s => (1 - Real.exp (κ * (inner ℝ x ν + s * ν i))) / κ) =
        fun s => -(Real.exp (κ * (inner ℝ x ν + s * ν i)) * ν i) := by
      funext s
      rw [(((he s).const_sub 1).div_const κ).deriv]
      field_simp
    rw [h0, iteratedDeriv_succ, iteratedDeriv_one, h2, (((he 0).mul_const (ν i)).fun_neg).deriv]
    simp only [zero_mul, add_zero]
    ring
  rw [lap, Fin.sum_univ_two, h1, h1]
  linear_combination -(κ * Real.exp (κ * inner ℝ x ν)) * sq_of_unit hν

/-- Bounds for the first and second derivatives of the cutoff along the coordinate lines. -/
theorem bump_bounds (ν : Point 2) (α : ℝ) : ∃ C ≥ 0, ∀ x : Point 2, ∀ i : Fin 2,
    |deriv (fun s : ℝ => bump ν α (x + s • basis i)) 0| ≤ C ∧
    |iteratedDeriv 2 (fun s : ℝ => bump ν α (x + s • basis i)) 0| ≤ C := by
  have hβ : ContDiff ℝ ∞ (bump ν α) := (bump ν α).contDiff
  have h1 : ∀ i : Fin 2, ContDiff ℝ ∞ fun y => fderiv ℝ (bump ν α) y (basis i) := fun i =>
    (hβ.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  have hc1 : ∀ i : Fin 2, HasCompactSupport fun y => fderiv ℝ (bump ν α) y (basis i) := fun i =>
    (bump ν α).hasCompactSupport.fderiv_apply ℝ (basis i)
  have hb : ∀ i : Fin 2, ∃ C, ∀ x : Point 2,
      |fderiv ℝ (bump ν α) x (basis i)| ≤ C ∧
      |fderiv ℝ (fun y => fderiv ℝ (bump ν α) y (basis i)) x (basis i)| ≤ C := by
    intro i
    obtain ⟨C, hC⟩ := (hc1 i).exists_bound_of_continuous (h1 i).continuous
    obtain ⟨D, hD⟩ := ((hc1 i).fderiv_apply ℝ (basis i)).exists_bound_of_continuous
      (((h1 i).fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const).continuous
    exact ⟨max C D, fun x => ⟨(hC x).trans (le_max_left _ _), (hD x).trans (le_max_right _ _)⟩⟩
  obtain ⟨C0, h0⟩ := hb 0
  obtain ⟨C1, h2⟩ := hb 1
  refine ⟨max C0 C1, ((abs_nonneg _).trans (h0 0).1).trans (le_max_left _ _), fun x i => ?_⟩
  have hd : deriv (fun s : ℝ => bump ν α (x + s • basis i)) 0 =
      fderiv ℝ (bump ν α) x (basis i) := by
    have hline : HasDerivAt (fun r : ℝ => x + r • (basis i : Point 2)) (basis i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basis i : Point 2)).const_add x
    have hf : HasFDerivAt (bump ν α) (fderiv ℝ (bump ν α) x) (x + (0 : ℝ) • basis i) := by
      simpa using ((hβ.differentiable (by simp)).differentiableAt (x := x)).hasFDerivAt
    exact (hf.comp_hasDerivAt (0 : ℝ) hline).deriv
  rw [hd, iteratedDeriv_two_line hβ.contDiffAt]
  fin_cases i
  · exact ⟨(h0 x).1.trans (le_max_left _ _), (h0 x).2.trans (le_max_left _ _)⟩
  · exact ⟨(h2 x).1.trans (le_max_right _ _), (h2 x).2.trans (le_max_right _ _)⟩

theorem abs_coord_le_one {ν : Point 2} (hν : ‖ν‖ = 1) (i : Fin 2) :
    |ν i| ≤ 1 ∧ |perp ν i| ≤ 1 := by
  have h := sq_of_unit hν
  have h0 : |ν 0| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [mul_self_nonneg (ν 1)])
  have h1 : |ν 1| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [mul_self_nonneg (ν 0)])
  fin_cases i
  · exact ⟨h0, (abs_neg (ν 1)).trans_le h1⟩
  · exact ⟨h1, h0⟩

theorem lap_bump_expo {ν : Point 2} (hν : ‖ν‖ = 1) (α : ℝ) : ∃ C ≥ 0, ∀ κ ≥ 1, ∀ x,
    |lap (fun y => bump ν α y * expo ν κ y) x| ≤ C * (κ * Real.exp (κ * inner ℝ x ν)) := by
  obtain ⟨C, hC0, hC⟩ := bump_bounds ν α
  refine ⟨10 * C, by positivity, fun κ hκ x => ?_⟩
  set e := Real.exp (κ * inner ℝ x ν) with he
  have he0 : 0 < e := Real.exp_pos _
  have hβ : ContDiffAt ℝ ∞ (bump ν α) x := (bump ν α).contDiff.contDiffAt
  have hE : ContDiffAt ℝ ∞ (expo ν κ) x := (expo_contDiff ν κ).contDiffAt
  have hterm : ∀ i : Fin 2,
      |bump ν α x * iteratedDeriv 2 (fun s : ℝ => expo ν κ (x + s • basis i)) 0 -
        iteratedDeriv 2 (fun s : ℝ => bump ν α (x + s • basis i) * expo ν κ (x + s • basis i)) 0|
        ≤ 5 * C * (κ * e) := by
    intro i
    rw [iteratedDeriv_two_mul (contDiffAt_line hβ _) (contDiffAt_line hE _)]
    simp only [zero_smul, add_zero]
    set b1 := deriv (fun s : ℝ => bump ν α (x + s • basis i)) 0 with hb1
    set b2 := iteratedDeriv 2 (fun s : ℝ => bump ν α (x + s • basis i)) 0 with hb2
    set E1 := deriv (fun s : ℝ => expo ν κ (x + s • basis i)) 0 with hE1
    have h1 : |b1| ≤ C := (hC x i).1
    have h2 : |b2| ≤ C := (hC x i).2
    have h3 : |E1| ≤ 2 * (κ * e) := by
      rw [hE1, (expo_line ν κ x i).1, ← he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ κ * e),
        mul_comm 2]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (by positivity)
      rw [abs_mul, abs_mul]
      refine (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (abs_coord_le_one hν i).1).trans
        (Real.abs_cos_le_one _)) ((mul_le_of_le_one_left (abs_nonneg _)
        (abs_coord_le_one hν i).2).trans (Real.abs_sin_le_one _))).trans_eq one_add_one_eq_two
    have h4 : |expo ν κ x| ≤ κ * e := by
      rw [expo, abs_mul, Real.abs_exp, ← he]
      exact (mul_le_mul_of_nonneg_left ((Real.abs_cos_le_one _).trans hκ) he0.le).trans_eq
        (mul_comm _ _)
    rw [show ∀ a b c d : ℝ, a - (a + b * c + d) = -(b * c + d) by intros; ring, abs_neg]
    refine (abs_add_le _ _).trans ?_
    have h5 : |2 * b1 * E1| ≤ 2 * C * (2 * (κ * e)) := by
      rw [abs_mul, abs_mul, abs_two]
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 zero_le_two) h3 (abs_nonneg _) (by positivity)
    have h6 : |b2 * expo ν κ x| ≤ C * (κ * e) := by
      rw [abs_mul]
      exact mul_le_mul h2 h4 (abs_nonneg _) hC0
    linarith
  have h0 := lap_expo (ν := ν) κ x
  rw [lap] at h0
  have h1 : lap (fun y => bump ν α y * expo ν κ y) x =
      -∑ i : Fin 2, (bump ν α x * iteratedDeriv 2 (fun s : ℝ => expo ν κ (x + s • basis i)) 0 -
        iteratedDeriv 2 (fun s : ℝ => bump ν α (x + s • basis i) *
          expo ν κ (x + s • basis i)) 0) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h0, mul_zero, zero_sub, neg_neg, lap]
  rw [h1, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hterm i).trans ?_)
  rw [Fin.sum_univ_two]
  exact le_of_eq (by ring)

/-- The value at `x₀` decays like the inverse frequency. -/
theorem wave_decay {ν : Point 2} (hν : ‖ν‖ = 1) : ∃ C > 0, ∀ κ ≥ 1, ∀ s : Point 2 → ℝ,
    Harm (dom ν hν 2) s →
    (∀ p ∈ (dom ν hν 2).boundary, s p = bump ν 2 p * Real.cos (κ * inner ℝ p (perp ν))) →
    |s (x₀ ν 2)| ≤ C / κ := by
  obtain ⟨C, hC0, hC⟩ := lap_bump_expo hν 2
  refine ⟨C + 32, by positivity, fun κ hκ s hs hb => ?_⟩
  have hκ0 : 0 < κ := by linarith
  set Z : Point 2 → ℝ := fun y => bump ν 2 y * expo ν κ y with hZ
  set B : Point 2 → ℝ := fun y => (1 - Real.exp (κ * inner ℝ y ν)) / κ with hB
  have hZs : ContDiff ℝ ∞ Z := (bump ν 2).contDiff.mul (expo_contDiff ν κ)
  have hBs : ContDiff ℝ ∞ B :=
    (contDiff_const.sub (contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)).exp).div_const _
  have hx0 : x₀ ν 2 ∈ closure (dom ν hν 2).interior := subset_closure (x₀_mem hν 2)
  have hside : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → σ * (s (x₀ ν 2) - Z (x₀ ν 2)) ≤ C * B (x₀ ν 2) := by
    intro σ hσ
    have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    have hv : SmoothNear (closure (dom ν hν 2).interior)
        fun y => σ * (s y - Z y) - C * B y := by
      obtain ⟨U, hU, hKU, h⟩ := hs.1
      exact ⟨U, hU, hKU, (contDiffOn_const.mul (h.sub hZs.contDiffOn)).sub
        (contDiffOn_const.mul hBs.contDiffOn)⟩
    have h := max_principle (dom ν hν 2) hv (M := 0) (fun x hx => ?_) (fun p hp => ?_)
      (x₀ ν 2) hx0
    · linarith
    · have hsx := contDiffAt_of_smoothNear hs.1 (subset_closure hx)
      rw [lap_sub (f := fun y => σ * (s y - Z y)) (g := fun y => C * B y)
        (contDiffAt_const.mul (hsx.sub hZs.contDiffAt))
        (contDiffAt_const.mul hBs.contDiffAt), lap_const_mul, lap_const_mul,
        lap_sub hsx hZs.contDiffAt, hs.2 x hx, zero_sub, hB, lap_barrierB hν hκ0.ne']
      have h1 : |σ * lap Z x| ≤ C * (κ * Real.exp (κ * inner ℝ x ν)) := by
        rw [abs_mul, hσa, one_mul]
        exact hC κ hκ x
      have h2 := (abs_le.1 h1).2
      linarith
    · have h1 : Z p = s p := by
        rw [hb p hp, hZ]
        by_cases h : bump ν 2 p = 0
        · simp [h]
        have h2 := (bump_support hp h).1
        have h3 : inner ℝ p ν = (0 : ℝ) := by linarith
        simp [expo, h3]
      have h2 : 0 ≤ B p := by
        have h3 := rho_boundary hp
        have h4 : prof (inner ℝ p ν + 2) ≤ lev := by
          unfold rho at h3
          linarith [prof_nonneg (inner ℝ p (perp ν))]
        have h5 := (abs_le.1 (abs_le_two h4)).2
        refine div_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 ?_)) hκ0.le
        exact mul_nonpos_of_nonneg_of_nonpos hκ0.le (by linarith)
      rw [h1, sub_self, mul_zero, zero_sub, neg_nonpos]
      exact mul_nonneg hC0 h2
  have h1 : |s (x₀ ν 2) - Z (x₀ ν 2)| ≤ C * B (x₀ ν 2) := by
    refine abs_le.2 ⟨?_, ?_⟩
    · linarith [hside (-1) (Or.inr rfl)]
    · linarith [hside 1 (Or.inl rfl)]
  have h2 : C * B (x₀ ν 2) ≤ C / κ := by
    rw [div_eq_mul_one_div C]
    refine mul_le_mul_of_nonneg_left ?_ hC0
    exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (κ * inner ℝ (x₀ ν 2) ν)]) hκ0.le
  have h3 : |Z (x₀ ν 2)| ≤ 32 / κ := by
    have h4 : inner ℝ (x₀ ν 2) ν = (-(1 / 32) : ℝ) := by
      rw [x₀]
      linarith [inner_pt_left hν 2 (2 - 1 / 32) 0]
    have h5 : |Z (x₀ ν 2)| ≤ Real.exp (-(κ / 32)) := by
      simp only [hZ, expo, h4]
      rw [abs_mul, abs_mul, Real.abs_exp, abs_of_nonneg (bump ν 2).nonneg,
        show κ * -(1 / 32) = -(κ / 32) by ring]
      refine (mul_le_of_le_one_left (by positivity) (bump ν 2).le_one).trans ?_
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    refine h5.trans ?_
    have h6 := Real.add_one_le_exp (κ / 32)
    rw [Real.exp_neg, show (32 : ℝ) / κ = (κ / 32)⁻¹ by rw [inv_div]]
    exact inv_anti₀ (by positivity) (by linarith)
  have h7 := abs_sub_abs_le_abs_sub (s (x₀ ν 2)) (Z (x₀ ν 2))
  rw [add_div]
  linarith

end BoundaryLayers.Flat
