/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.DenseKinks.AngularSymbol
public import BoundaryLayers.Proofs.Regularity.DenseKinks.FrozenVariation
import BoundaryLayers.Proofs.Regularity.DenseKinks.NeumannDense

/-! The frozen tangential derivative of the Neumann cone. -/

open Filter Set
open scoped Topology BigOperators

noncomputable section

namespace BoundaryLayers.DenseKinks

variable {D : ℕ}

local notation "P" => Point (D + 1)

@[expose] public def frozenNeumannValue (H : Tensor (D + 1) 1)
    (Q : Fin (D + 1) → P →L[ℝ] P →L[ℝ] ℝ) (n z : P) : ℝ :=
  ∑ i, ∑ j,
    let w := tangent n i j;
    (-neumannPrefactor H n i 0 0) *
      ((Q j w z + Q j z w) / √(angularDiscriminant H n z) -
        Q j z z * angularDiscriminantSlope H n z w / (2 * √(angularDiscriminant H n z) ^ 3))

private theorem tangent_in_plane (n : P) (i j : Fin (D + 1)) :
    inner ℝ n (tangent n i j) = 0 := by
  simp [tangent, basis, inner_sub_right, real_inner_smul_right,
    EuclideanSpace.inner_single_right, mul_comm]

/-- The frozen scalar derivative of the Neumann cone is analytic and its first
variation at a unit tangent vector is given by an explicit formula. -/
public theorem frozen_neumann_analytic
    {a : P → ℝ} {u : P} {S : ℝ} {k : PhaseMode (D + 1)}
    {χ χstar : ℝ → Corrector (D + 1) 1} {H : ℝ → Tensor (D + 1) 1}
    {Q : Fin (D + 1) → ℝ → P →L[ℝ] P →L[ℝ] ℝ}
    (hn : ‖direction k‖ = 1)
    (hc : ∀ η ∈ parameterInterval S, HasCells (denseCoefficient a η) (χ η) (χstar η) (H η))
    (hSym : ∀ η ∈ parameterInterval S, ∀ i j, H η i j = H η j i)
    (hH : ∀ i j, AnalyticOnNhd ℝ (fun η => H η i j 0 0) (parameterInterval S))
    (hQ : ∀ l z w, inner ℝ (direction k) z = 0 → inner ℝ (direction k) w = 0 →
        AnalyticOnNhd ℝ (fun η => Q l η z w) (parameterInterval S) ∧
        HasDerivAt (fun η => Q l η z w) (z l * inner ℝ w u * variationSum a k) 0 ∧ Q l 0 z w = 0)
    {z : P} (hz : ‖z‖ = 1) (ho : inner ℝ (direction k) z = 0) :
    AnalyticOnNhd ℝ (fun η => frozenNeumannValue (H η) (fun l => Q l η) (direction k) z)
      (parameterInterval S) ∧
      HasDerivAt (fun η => frozenNeumannValue (H η) (fun l => Q l η) (direction k) z)
        (-(D : ℝ) * variationSum a k * inner ℝ z u) 0 := by
  let n := direction k
  have hn' : ‖n‖ = 1 := hn
  have ho' : inner ℝ n z = 0 := ho
  let R (η : ℝ) := angularDiscriminant (H η) n z
  have hP (η : ℝ) (hη : η ∈ parameterInterval S) : 0 < R η := by
    obtain ⟨ell, _, he, _⟩ := (hc η hη).2.2.2.2.2.2.2.2
    exact scalarSymbol_pos he (hSym η hη) n z hn hz ho
  have hpref (η : ℝ) (hη : η ∈ parameterInterval S) (i : Fin (D + 1)) :
      AnalyticAt ℝ (fun t => neumannPrefactor (H t) n i 0 0) η :=
    by
      obtain ⟨ell, _, _, hdet⟩ := (hc η hη).2.2.2.2.2.2.2.2
      exact analytic_neumannPrefactor (fun i j => hH i j η hη) n i (hdet n hn)
  have hjets (i j : Fin (D + 1)) (η : ℝ) (hη : η ∈ parameterInterval S) :
      let w := tangent n i j
      AnalyticAt ℝ (fun t => (Q j t w z + Q j t z w) / √(R t) -
        Q j t z z * angularDiscriminantSlope (H t) n z w / (2 * √(R t) ^ 3)) η := by
    intro w
    have hw := tangent_in_plane n i j
    exact analytic_frozen_cone_derivative ((hQ j z z ho ho).1 η hη)
      (((hQ j w z hw ho).1 η hη).add ((hQ j z w ho hw).1 η hη))
      (analytic_angular_discriminant (fun i j => hH i j η hη) n z)
      (analytic_angular_discriminant_slope (fun i j => hH i j η hη) n z w)
      (hP η hη)
  refine ⟨fun η hη => ?_, ?_⟩
  · unfold frozenNeumannValue
    exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
      ((hpref η hη i).neg).mul (hjets i j η hη)
  let I₀ := parameter_zero S
  have hR₀ : R 0 = 1 := by
    simp only [R, angularDiscriminant, scalarForm_at_identity (hc 0 I₀),
      real_inner_self_eq_norm_sq, hn', hz, ho', zero_pow (by decide : 2 ≠ 0), one_pow, mul_one, sub_zero]
  have hD₀ : angularDiscriminant (H 0) n z = 1 := hR₀
  have hRder (w : P) : angularDiscriminantSlope (H 0) n z w = 2 * inner ℝ z w := by
    simp only [angularDiscriminantSlope, scalarForm_at_identity (hc 0 I₀), real_inner_self_eq_norm_sq,
      hn', one_pow, one_mul, ho', mul_zero, zero_mul, sub_zero, real_inner_comm w z]
    ring
  have hentry (i j : Fin (D + 1)) :
      let w := tangent n i j
      HasDerivAt (fun t => -neumannPrefactor (H t) n i 0 0 *
        ((Q j t w z + Q j t z w) / √(R t) -
          Q j t z z * angularDiscriminantSlope (H t) n z w / (2 * √(R t) ^ 3)))
        (-n i * variationSum a k *
          (w j * inner ℝ z u + z j * inner ℝ w u - z j * inner ℝ z u * inner ℝ z w)) 0 := by
    intro w
    have hw := tangent_in_plane n i j
    have hA := hQ j z z ho ho
    have hB := hQ j w z hw ho
    have hC := hQ j z w ho hw
    have hR := analytic_angular_discriminant (fun i j => hH i j 0 I₀) n z
    have hRd := analytic_angular_discriminant_slope (fun i j => hH i j 0 I₀) n z w
    have hj := frozen_cone_first_variation hA.2.1 (hB.2.1.add hC.2.1)
      hR.differentiableAt hRd.differentiableAt hA.2.2
      (show (fun t => Q j t w z + Q j t z w) 0 = 0 by simp [hB.2.2, hC.2.2]) (hP 0 I₀)
    have hh := (hpref 0 I₀ i).differentiableAt.hasDerivAt.neg.mul hj
    apply hh.congr_deriv
    simp only [Pi.neg_apply, Pi.add_apply, hD₀, Real.sqrt_one, one_pow, mul_one,
      hA.2.2, hB.2.2, hC.2.2, add_zero, zero_div, zero_mul, sub_zero, div_one,
      neumannPrefactor_at_identity (hc 0 I₀) hn', hRder]
    ring
  unfold frozenNeumannValue
  apply (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hentry i j).congr_deriv
  exact frozen_variation_formula n z u (variationSum a k) hn hz ho

/-- Nonconstancy of the frozen derivative holds away from a countable set. -/
public theorem frozen_neumann_except_countably
    {a : P → ℝ} {u : P} {S : ℝ} {k : PhaseMode (D + 1)}
    {χ χstar : ℝ → Corrector (D + 1) 1} {H : ℝ → Tensor (D + 1) 1}
    {Q : Fin (D + 1) → ℝ → P →L[ℝ] P →L[ℝ] ℝ}
    (hD : 1 ≤ D) (ha : TorusSmooth a) (hS : 0 ≤ S) (hk : PrimitiveVector k)
    (hak : cellCoeff (fun y => (a y : ℂ)) k ≠ 0)
    (hu : ∀ j : PhaseMode (D + 1), j ≠ 0 → inner ℝ u (lattice j) ≠ 0)
    (hn : ‖direction k‖ = 1)
    (hc : ∀ η ∈ parameterInterval S, HasCells (denseCoefficient a η) (χ η) (χstar η) (H η))
    (hSym : ∀ η ∈ parameterInterval S, ∀ i j, H η i j = H η j i)
    (hH : ∀ i j, AnalyticOnNhd ℝ (fun η => H η i j 0 0) (parameterInterval S))
    (hQ : ∀ l z w, inner ℝ (direction k) z = 0 → inner ℝ (direction k) w = 0 →
      AnalyticOnNhd ℝ (fun η => Q l η z w) (parameterInterval S) ∧
      HasDerivAt (fun η => Q l η z w) (z l * inner ℝ w u * variationSum a k) 0 ∧ Q l 0 z w = 0) :
    ∃ Z : Set ℝ, Z.Countable ∧ ∀ η ∈ parameterInterval S, η ∉ Z →
      ∃ ω : P, ‖ω‖ = 1 ∧ inner ℝ (direction k) ω = 0 ∧
        frozenNeumannValue (H η) (fun l => Q l η) (direction k) ω ≠
          frozenNeumannValue (H η) (fun l => Q l η) (direction k) (-ω) := by
  obtain ⟨ω, hω, ho, huω⟩ := tangent_witness hD hk.1 hu
  let V (η : ℝ) (z : P) := frozenNeumannValue (H η) (fun l => Q l η) (direction k) z
  let F (η : ℝ) := V η ω - V η (-ω)
  have hpos := frozen_neumann_analytic hn hc hSym hH hQ hω ho
  have hneg := frozen_neumann_analytic hn hc hSym hH hQ (z := -ω)
    (by rwa [norm_neg]) (by rw [inner_neg_right, ho, neg_zero])
  have hAna : AnalyticOnNhd ℝ F (parameterInterval S) :=
    fun η hη => (hpos.1 η hη).sub (hneg.1 η hη)
  have hDer : HasDerivAt F (-(2 : ℝ) * D * variationSum a k * inner ℝ ω u) 0 := by
    apply (hpos.2.sub hneg.2).congr_deriv
    rw [inner_neg_left]
    ring
  have hne : ¬ EqOn F 0 (parameterInterval S) := by
    intro he
    have h0 : ∀ᶠ η in 𝓝 (0 : ℝ), η ∈ parameterInterval S :=
      (parameter_open S).mem_nhds (parameter_zero S)
    have hzero : F =ᶠ[𝓝 0] 0 := h0.mono fun η hη => he hη
    have hd := hDer.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero)
    have hd₀ : (D : ℝ) ≠ 0 := by positivity
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hd₀)
      (variationSum_pos ha hk.1 hak).ne') huω) hd
  exact ⟨{η ∈ parameterInterval S | F η = 0},
    countable_analytic_zeros (parameter_preconnected hS) hAna hne,
    fun η hη hZ => ⟨ω, hω, ho, fun h => hZ ⟨hη, sub_eq_zero.mpr h⟩⟩⟩

end BoundaryLayers.DenseKinks
