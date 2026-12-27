/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Main.Expansion
import BoundaryLayers.Proofs.Expansion.Lower.Relative
import BoundaryLayers.Proofs.Expansion.Main.Data

/-! The main theorem in one piece: the existence statements, the recursion and the estimates put together.
Expansion paper, Theorem 1.1. -/

open MeasureTheory Set Filter Metric
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.ExpAllOrders

variable {d m : ℕ}

/-! ### A lower bound gives ellipticity -/

private theorem bounded_of_smooth {A : Coeff d m} (hA : SmoothCoefficients A) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y i j α β, |A y i j α β| ≤ M := by
  obtain ⟨M, hM⟩ := ExpLower.exists_coefficientBound hA 0
  refine ⟨max M 0, le_max_right _ _, fun y i j α β => ?_⟩
  set k : Fin d → ℤ := fun l => ⌊y l⌋
  have hy : y - lattice k ∈ cell d := by
    intro l
    have h1 : (y - lattice k) l = Int.fract (y l) := rfl
    rw [h1]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have h := hM 0 le_rfl _ hy i j α β
  have h2 : A (y - lattice k) = A y := by
    have := hA.1 (y - lattice k) k
    rwa [sub_add_cancel, eq_comm] at this
  rw [norm_iteratedFDeriv_zero, h2, Real.norm_eq_abs] at h
  exact h.trans (le_max_left _ _)

private theorem elliptic_of_coercive {A : Coeff d m} (hA : SmoothCoefficients A) {c : ℝ} (hc : 0 < c)
    (h : ∀ y ξ, c * gradientNormSq ξ ≤ energyForm A y ξ) : ∃ ell, Elliptic ell A := by
  obtain ⟨M, hM0, hM⟩ := bounded_of_smooth hA
  have hK : 0 < (d : ℝ) * m * M + 1 := by positivity
  refine ⟨min c ((d : ℝ) * m * M + 1)⁻¹, lt_min hc (inv_pos.2 hK), fun y ξ => ?_⟩
  have hsq : 0 ≤ gradientNormSq ξ := by unfold gradientNormSq; positivity
  refine ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hsq).trans (h y ξ), ?_⟩
  have h1 : (d : ℝ) * m * M + 1 ≤ (min c ((d : ℝ) * m * M + 1)⁻¹)⁻¹ := by
    simpa using inv_anti₀ (lt_min hc (inv_pos.2 hK)) (min_le_right c ((d : ℝ) * m * M + 1)⁻¹)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 hsq)
  have h2 : energyForm A y ξ ≤
      ∑ i, ∑ j, ∑ α, ∑ β, M * ((ξ i α ^ 2 + ξ j β ^ 2) / 2) := by
    unfold energyForm
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun α _ =>
      Finset.sum_le_sum fun β _ => ?_
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    have h3 := hM y i j α β
    have h4 : |ξ i α| * |ξ j β| ≤ (ξ i α ^ 2 + ξ j β ^ 2) / 2 := by
      nlinarith [sq_nonneg (|ξ i α| - |ξ j β|), sq_abs (ξ i α), sq_abs (ξ j β)]
    calc |ξ i α| * |A y i j α β| * |ξ j β| = |A y i j α β| * (|ξ i α| * |ξ j β|) := by ring
      _ ≤ M * ((ξ i α ^ 2 + ξ j β ^ 2) / 2) := mul_le_mul h3 h4 (by positivity) hM0
  refine h2.trans ?_
  have h5 : ∑ i, ∑ j, ∑ α, ∑ β, M * ((ξ i α ^ 2 + ξ j β ^ 2) / 2) =
      (d : ℝ) * m * M * gradientNormSq ξ := by
    have e : ∀ i j α β, M * ((ξ i α ^ 2 + ξ j β ^ 2) / 2) =
        M / 2 * ξ i α ^ 2 + M / 2 * ξ j β ^ 2 := fun i j α β => by ring
    unfold gradientNormSq
    simp only [e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [h5]
  linarith

end BoundaryLayers.ExpAllOrders

namespace BoundaryLayers

open ExpAllOrders

/-- **The expansion to all orders**, for given coefficients and data. Expansion paper, Theorem 1.1. -/
public theorem Expansion.AllOrders.of_inputs (hCol : Expansion.CollarExists.Stmt)
    (hCor : Expansion.CorrectorExists.Stmt) (hSol : Expansion.SolutionExists.Stmt)
    (hAdm : Expansion.AdmissibleExists.Stmt) (hSolv : Expansion.Solvable.Stmt)
    (hB : Expansion.Bounds.Stmt) : Expansion.AllOrders.Stmt := by
  intro d m Ω A c hd hA hc hAc f g hf hg
  obtain ⟨ell, hE⟩ := elliptic_of_coercive hA hc hAc
  obtain ⟨col⟩ := hCol Ω hd
  obtain ⟨χ, hχ, -⟩ := hCor ell A hE hA
  refine ⟨col, χ, hχ, fun J => ?_⟩
  obtain ⟨H, Hs, ε₂, hε₂, hP⟩ := hAdm Ω col hd J
  have key : ∀ ε : ℝ, ∃ (P : Patches d) (E : Fields d m P) (u : Field d m), ε ∈ Ioo 0 (min ε₂ 1) →
      Admissible col (ε ^ (1 / 4 : ℝ)) J H Hs 1 P ∧
      (∀ α, ∃ (k : Fin d → ℤ) (r : ℝ), P.ref α = r • lattice k) ∧
      IsExpansion col A χ f g ε J P E ∧ Solves Ω A f g ε u := by
    intro ε
    by_cases hε : ε ∈ Ioo 0 (min ε₂ 1)
    · obtain ⟨P, hP1, hP2⟩ := hP ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
      obtain ⟨E, hE1, -⟩ := hSolv Ω col ell A χ hd hE hA hχ J H Hs 1 ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩ P hP1
        f g hf hg
      obtain ⟨u, hu, -⟩ := hSol Ω ell A hd hE hA f g hf hg ε hε.1
      exact ⟨P, E, u, fun _ => ⟨hP1, fun α => (hP2 α).2, hE1, hu⟩⟩
    · exact ⟨⟨0, 0, 0, 0, 0⟩, ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, 0, 0, 0, 0, 0⟩, 0,
        fun h => absurd h hε⟩
  choose P E u hall using key
  refine ⟨H, Hs, P, E, u, min ε₂ 1, lt_min hε₂ one_pos, hall, fun a => ?_⟩
  obtain ⟨k, hk⟩ := hB (m := m) Ω col ell hd J a 1
  obtain ⟨M, hM⟩ := ExpLower.exists_coefficientBound hA k
  obtain ⟨Nf, hNf⟩ := ExpMain.exists_dataBound Ω hf k
  obtain ⟨Ng, hNg⟩ := ExpMain.exists_boundaryDataBound col hg k
  set N : ℝ := max 1 (max Nf Ng)
  have hN1 : 0 < N := one_pos.trans_le (le_max_left _ _)
  have hNf' : DataBound Ω k N f := fun i hi x hx y =>
    (hNf i hi x hx y).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hNg' : BoundaryDataBound col k N g := fun i hi x hx y =>
    (hNg i hi x hx y).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨C, ε₄, hC, hε₄, hb⟩ := hk M H Hs
  refine ⟨C * N, mul_pos hC hN1, min ε₄ (min ε₂ 1),
    ⟨lt_min hε₄ (lt_min hε₂ one_pos), min_le_right _ _⟩, fun ε hε => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hall ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩
  obtain ⟨b1, -, b3⟩ := hb A χ hE hA hM hχ f g N hf hg hNf' hNg' ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
    (P ε) ⟨Hs, fun _ _ => le_rfl, h1⟩ (E ε) h3 (u ε) h4
  refine ⟨fun p hp => (b1 p hp).trans (h4.trace p hp).symm, fun x hx => ?_⟩
  obtain ⟨b4, b5, -⟩ := b3 x hx
  refine ⟨b4, fun i hi hia => ?_⟩
  have h5 := b5 i hi hia
  have hδ : 0 ≤ Ω.dist x := Metric.infDist_nonneg
  have h6 : 0 < ε + Ω.dist x := by linarith [hε.1]
  have h7 : 0 < ε ^ (i - 1) := pow_pos hε.1 _
  have h8 : ε ^ (1 - i : ℝ) = (ε ^ (i - 1))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hε.1.le, Nat.cast_sub hi]
    congr 1
    push_cast
    ring
  rw [h8, ← mul_div_assoc, le_div_iff₀ h6, ← div_eq_mul_inv, le_div_iff₀ h7]
  calc _ = (ε + Ω.dist x) * ε ^ (i - 1) * ‖iteratedFDeriv ℝ i
        (fun x => u ε x - approximation col ε J (P ε) (E ε) x) x‖ := by ring
    _ ≤ _ := h5

end BoundaryLayers
