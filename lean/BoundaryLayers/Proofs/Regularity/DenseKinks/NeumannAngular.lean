/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.DenseKinks.NeumannQuadratic
public import BoundaryLayers.Proofs.Regularity.DenseKinks.NeumannCone
public import BoundaryLayers.Proofs.Regularity.DenseKinks.ConeDerivative
import BoundaryLayers.Proofs.Regularity.DenseKinks.NeumannTestDerivative
import BoundaryLayers.Proofs.Regularity.RationalLimit.Geometry
import all BoundaryLayers.Proofs.Regularity.DenseKinks.DirichletDense

/-! The angular Neumann cone as a family of quadratic numerators. -/

open Filter Set ContinuousLinearMap
open scoped Topology BigOperators

noncomputable section

namespace BoundaryLayers.DenseKinks

variable {D : ℕ}

/-- The Fourier form and its parameter derivative on the whole tangent plane. -/
public theorem neumann_numerator_tangent
    (hL : RegRationalLayer.Stmt) (hC : RegCellAnalytic.Stmt) (hA : RegTailAnalytic.Stmt)
    (hD : 1 ≤ D) {a : Point (D + 1) → ℝ} (ha : TorusSmooth a)
    (u : Point (D + 1)) {S : ℝ} (hS : ∀ y, |a y| ≤ S)
    {k : PhaseMode (D + 1)} (hk : PrimitiveVector k)
    {χ χstar : ℝ → Corrector (D + 1) 1} {H : ℝ → Tensor (D + 1) 1}
    (hc : ∀ η ∈ parameterInterval S, HasCells (denseCoefficient a η) (χ η) (χstar η) (H η))
    (l : Fin (D + 1)) :
    ∃ (b : ℝ → Fin (D + 1) → Fin (D + 1) → Field (D + 1) 1)
      (J J' : ℝ → Point (D + 1) → Vec (Fin (D + 1) × Fin 1))
      (Q : ℝ → Point (D + 1) →L[ℝ] Point (D + 1) →L[ℝ] ℝ),
      (∀ η i j, TorusSmooth (b η i j)) ∧
      (∀ η ∈ parameterInterval S, ∀ n θ, ‖n‖ = 1 →
        liftTangentDatum n (b η) θ = neumannLiftDatum (denseCoefficient a η) (H η) (χstar η) n l 0 θ) ∧
      (∀ η ∈ parameterInterval S,
        LayerCurrent (denseCoefficient a η) (direction k) (neumannProfile a u) (J η) ∧
        LayerCurrent (denseCoefficient a η) (direction k) (b η) (J' η) ∧
        ∀ z w, Q η z w = neumannNumerator k (J η) (J' η) z w) ∧
      ∀ z w, inner ℝ (direction k) z = 0 → inner ℝ (direction k) w = 0 →
        AnalyticOnNhd ℝ (fun η => Q η z w) (parameterInterval S) ∧
        HasDerivAt (fun η => Q η z w) (z l * inner ℝ w u * variationSum a k) 0 ∧
        Q 0 z w = 0 := by
  classical
  obtain ⟨b, J, J', hb, hflux, hJ, hnum⟩ :=
    neumann_numerator_families hL hC hA hD ha u hS hk hc l
  let I := parameterInterval S
  have hbform (η : I) :=
    neumann_numerator_bilinear hk.1 (hJ η η.property).1.1.1 (hJ η η.property).2.1.1
  choose B hB using hbform
  let Q (η : ℝ) : Point (D + 1) →L[ℝ] Point (D + 1) →L[ℝ] ℝ :=
    if hη : η ∈ I then B ⟨η, hη⟩ else 0
  have hQ (η : ℝ) (hη : η ∈ I) (z w : Point (D + 1)) :
      Q η z w = neumannNumerator k (J η) (J' η) z w := by
    simpa only [Q, dite_eq_left hη] using hB ⟨η, hη⟩ z w
  refine ⟨b, J, J', Q, hb, hflux, fun η hη => ⟨(hJ η hη).1, (hJ η hη).2, hQ η hη⟩, ?_⟩
  intro z w hz hw
  by_cases hz₀ : z = 0
  · subst z
    simp only [map_zero, zero_apply, PiLp.zero_apply, zero_mul]
    exact ⟨fun _ _ => analyticAt_const, hasDerivAt_const _ _, trivial⟩
  let r := ‖z‖
  let ω := r⁻¹ • z
  have hr : 0 < r := norm_pos_iff.mpr hz₀
  have hω : ‖ω‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']
  have ho : inner ℝ (direction k) ω = 0 := by rw [real_inner_smul_right, hz, mul_zero]
  have hzω : r • ω = z := smul_inv_smul₀ hr.ne' z
  obtain ⟨han, hder, hzero⟩ := hnum ω hω ho w hw
  let F (η : ℝ) := neumannNumerator k (J η) (J' η) ω w
  have heq (η : ℝ) (hη : η ∈ I) : Q η z w = r * F η := by
    conv_lhs => rw [← hzω]
    rw [map_smul, smul_apply, smul_eq_mul, hQ η hη]
  refine ⟨fun η hη => ?_, ?_, heq 0 (parameter_zero S) |>.trans (by rw [show F 0 = 0 from hzero, mul_zero])⟩
  · have h := (analyticAt_const (v := r)).mul (han η hη)
    have hi : ∀ᶠ t in 𝓝 η, t ∈ I := (parameter_open S).mem_nhds hη
    exact h.congr (hi.mono fun t ht => (heq t ht).symm)
  · have h0 : ∀ᶠ t in 𝓝 0, t ∈ I := (parameter_open S).mem_nhds (parameter_zero S)
    have hrω : r * ω l = z l := congrArg (fun x : Point (D + 1) => x l) hzω
    have h := (hder.const_mul r).congr_of_eventuallyEq (h0.mono fun t ht => heq t ht)
    apply h.congr_deriv
    rw [← mul_assoc, ← mul_assoc, hrω]

/-- Analyticity of the homogenized tensor along the scalar family. -/
public theorem dense_effective_analytic
    (hCell : RegCellAnalytic.Stmt) (hD : 1 ≤ D) {a : Point (D + 1) → ℝ} (ha : TorusSmooth a)
    {S : ℝ} (hS : ∀ y, |a y| ≤ S)
    {χ χstar : ℝ → Corrector (D + 1) 1} {H : ℝ → Tensor (D + 1) 1}
    (hc : ∀ η ∈ parameterInterval S, HasCells (denseCoefficient a η) (χ η) (χstar η) (H η))
    (i j : Fin (D + 1)) :
    AnalyticOnNhd ℝ (fun η => H η i j 0 0) (parameterInterval S) := by
  intro η hη
  let A₀ : Coeff (D + 1) 1 := Kink.isotropic (fun _ => 1)
  let A₁ : Coeff (D + 1) 1 := Kink.isotropic a
  have he : Elliptic (1 / 2) (affineFamily A₀ A₁ η) :=
    (coefficient_affine a η).symm ▸ coefficient_elliptic hS hη
  have hh : ∀ᶠ t in 𝓝 η, HasCells (affineFamily A₀ A₁ t) (χ t) (χstar t) (H t) := by
    have hn : ∀ᶠ t in 𝓝 η, t ∈ parameterInterval S := (parameter_open S).mem_nhds hη
    exact hn.mono fun t ht => (coefficient_affine a t).symm ▸ hc t ht
  exact (hCell (D + 1) 1 (1 / 2) η A₀ A₁ χ χstar H (by omega)
    (isotropic_smooth ⟨contDiff_const, fun _ _ => rfl⟩) (isotropic_smooth ha) he hh).2.2.1 i j 0 0

/-- The cone expansion of the Neumann data, with the same analytic Fourier
forms for all unit tangent directions. -/
public theorem neumann_cone_family
    (hcone : ConeData.Neumann.Stmt) (hslow : RegSlowSolution.Stmt)
    (hL : RegRationalLayer.Stmt) (hC : RegCellAnalytic.Stmt) (hA : RegTailAnalytic.Stmt)
    (hD : 1 ≤ D) {a : Point (D + 1) → ℝ} (ha : TorusSmooth a)
    (u : Point (D + 1)) {S : ℝ} (hS : ∀ y, |a y| ≤ S)
    {k : PhaseMode (D + 1)} (hk : PrimitiveVector k)
    {χ χstar : ℝ → Corrector (D + 1) 1} {H : ℝ → Tensor (D + 1) 1}
    (hc : ∀ η ∈ parameterInterval S, HasCells (denseCoefficient a η) (χ η) (χstar η) (H η)) :
    ∃ Q : Fin (D + 1) → ℝ → Point (D + 1) →L[ℝ] Point (D + 1) →L[ℝ] ℝ,
      (∀ l z w, inner ℝ (direction k) z = 0 → inner ℝ (direction k) w = 0 →
        AnalyticOnNhd ℝ (fun η => Q l η z w) (parameterInterval S) ∧
        HasDerivAt (fun η => Q l η z w) (z l * inner ℝ w u * variationSum a k) 0 ∧
        Q l 0 z w = 0) ∧
      ∀ η ∈ parameterInterval S, ∀ (Ω : Domain (D + 1))
        (gbar v : Point (D + 1) → Vec (NeumannIndex (D + 1) 1)) (x₀ : Point (D + 1)),
        x₀ ∈ boundary Ω → Ω.normal x₀ = direction k →
        NeumannData Ω (denseCoefficient a η) (H η) (χstar η) (denseNeumann a u) gbar →
        ContinuousDatum Ω gbar v →
        ∃ E, ConeExpansion Ω v k x₀ E ∧
          ∀ ω, ‖ω‖ = 1 → inner ℝ (direction k) ω = 0 → ∀ i l,
            E ω (i, l, 0) =
              -neumannPrefactor (H η) (direction k) i 0 0 * Q l η ω ω /
                √(scalarForm (H η) (direction k) (direction k) * scalarForm (H η) ω ω -
                  scalarForm (H η) (direction k) ω ^ 2) := by
  classical
  have h (l : Fin (D + 1)) := neumann_numerator_tangent hL hC hA hD ha u hS hk hc l
  choose b J J' Q hb hflux hJ hQ using h
  refine ⟨Q, hQ, ?_⟩
  intro η hη Ω gbar v x₀ hx hn hg hv
  let A := denseCoefficient a η
  let ν := direction k
  have hν := RationalLimit.direction_norm hk.1
  have he := coefficient_elliptic hS hη
  have hs := coefficient_smooth ha η
  have haA := coefficient_adjoint a η
  have hcη := hc η hη
  obtain ⟨c, J₀, J₁, E₀, E, hcSmooth, hcFlux, hJ₀, hJ₁, hE, hconeE, _⟩ :=
    hcone D 1 Ω (1 / 2) A (denseNeumann a u) (χ η) (χstar η) (H η) gbar v k x₀
      hD he hs (neumann_input_smooth ha u) hcη hg hv hk hx hn
  change LayerCurrent A ν (neumannProfile a u) J₀ at hJ₀
  obtain ⟨J₂, _, hJu⟩ := (hL D 1 (1 / 2) A k hD he hs hk).2 _
    (neumannProfile_smooth ha u)
  obtain ⟨ellH, _, heH, _⟩ := hcη.2.2.2.2.2.2.2.2
  refine ⟨E, hconeE, fun ω hω ho i l => ?_⟩
  have hJJ : J₀ = J l η := (hJu _ hJ₀).trans (hJu _ (hJ l η hη).1).symm
  have hJalt : LayerCurrent A ν (c l 0) (J₁ l 0) := by
    have h := hJ₁ l 0
    change LayerCurrent (adjoint (denseCoefficient a η)) ν (c l 0) (J₁ l 0) at h
    rwa [haA] at h
  have hcompare (n : Point (D + 1)) (hn : ‖n‖ = 1) :
      liftTangentDatum n (c l 0) = liftTangentDatum n (b l η) := by
    funext θ
    exact (hcFlux l 0 n θ hn).trans (hflux l η hη n θ hn).symm
  have heq := neumann_energy_from_current hslow he hs heH (symmetric_cells hcη) hk hω ho
    (hcSmooth l 0) (hb l η) (hcompare ν hν) (hcompare ω hω)
    hJ₀.1 hJalt (hJ l η hη).2.1 ((hE ω hω ho).1 l 0)
  rw [hJJ] at heq
  rw [(hE ω hω ho).2]
  change -(neumannPrefactor (H η) ν i).mulVec (E₀ ω l) 0 = _
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, heq, (hJ l η hη).2.2]
  unfold neumannNumerator
  dsimp only [ν]
  ring

end BoundaryLayers.DenseKinks
