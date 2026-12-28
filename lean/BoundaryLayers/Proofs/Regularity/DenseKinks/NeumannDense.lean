/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.DenseKinks.NeumannNumerator
public import BoundaryLayers.Proofs.Regularity.DenseKinks.NeumannCone
import BoundaryLayers.Proofs.Regularity.DenseKinks.Representatives
import all BoundaryLayers.Proofs.Regularity.DenseKinks.DirichletDense
import BoundaryLayers.Proofs.Regularity.RationalLayer.Average
import BoundaryLayers.Proofs.Regularity.RationalLimit.Geometry
import BoundaryLayers.Proofs.Kink.NoDifferentiableRepresentative.Sphere
import BoundaryLayers.Proofs.Main.Lipschitz.Assembly
import BoundaryLayers.Proofs.Data.FormulaBoundsAndExistence.Assembly
import BoundaryLayers.Proofs.Rate.Classical.RateCoefficientFinite

/-! The Neumann kinks at rational normals. -/

open MeasureTheory Filter Set
open scoped Topology NNReal

noncomputable section

namespace BoundaryLayers.DenseKinks

/-- There is a unit tangent direction with nonzero projection of the prescribed vector. -/
public theorem tangent_witness {D : ℕ} (hD : 1 ≤ D)
    {k : PhaseMode (D + 1)} (hk : k ≠ 0) {u : Point (D + 1)}
    (hu : ∀ j : PhaseMode (D + 1), j ≠ 0 → inner ℝ u (lattice j) ≠ 0) :
    ∃ ω, ‖ω‖ = 1 ∧ inner ℝ (direction k) ω = 0 ∧ inner ℝ ω u ≠ 0 := by
  classical
  let n := direction k
  let p := project n u
  have hn : ‖n‖ = 1 := RationalLimit.direction_norm hk
  have ho : inner ℝ n p = 0 := by
    simp [p, project, inner_sub_right, real_inner_smul_right, hn]
  have hp₀ : p ≠ 0 := by
    intro hz
    have hu' : u = inner ℝ n u • n := sub_eq_zero.mp hz
    have hi : ∃ i, k i ≠ 0 := by
      by_contra! h
      exact hk (funext h)
    obtain ⟨i, hi⟩ := hi
    have hsize : 1 < Fintype.card (Fin (D + 1)) := by simp; omega
    obtain ⟨j, hji⟩ := Fintype.exists_ne_of_one_lt_card hsize i
    let q := RationalLayer.planeVector k (i, j)
    have hq : q ≠ 0 := by
      intro hz
      have hz' := congrFun hz j
      simp [q, RationalLayer.planeVector, hji, hi] at hz'
    apply hu q hq
    conv_lhs => rw [hu']
    rw [real_inner_smul_left, RationalLayer.inner_planeVector, mul_zero]
  let ω := ‖p‖⁻¹ • p
  have hpn : 0 < ‖p‖ := norm_pos_iff.mpr hp₀
  refine ⟨ω, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpn.le), inv_mul_cancel₀ hpn.ne']
  · change inner ℝ n (‖p‖⁻¹ • p) = 0
    rw [real_inner_smul_right, ho, mul_zero]
  · have he : u = p + inner ℝ n u • n := by
      change u = u - inner ℝ n u • n + inner ℝ n u • n
      rw [sub_add_cancel]
    have hpn' : inner ℝ p n = 0 := by rwa [real_inner_comm]
    have hh : inner ℝ p u = ‖p‖ ^ 2 := by
      conv_lhs => rw [he]
      simp [inner_add_right, real_inner_smul_right, hpn']
    rw [real_inner_smul_left, hh]
    positivity

/-- Outside a countable set the Neumann arrays have kinks at all rational normals. -/
public theorem neumann_dense
    (hcone : ConeData.Neumann.Stmt) (hslow : RegSlowSolution.Stmt) (hL : RegRationalLayer.Stmt)
    (hC : RegCellAnalytic.Stmt) (hA : RegTailAnalytic.Stmt)
    {D : ℕ} (hD : 1 ≤ D) {a : Point (D + 1) → ℝ} (ha : TorusSmooth a)
    {u : Point (D + 1)} {S : ℝ} (hS : ∀ y, |a y| ≤ S)
    (hac : ∀ k : PhaseMode (D + 1), k ≠ 0 → cellCoeff (fun x => (a x : ℂ)) k ≠ 0)
    (huc : ∀ k : PhaseMode (D + 1), k ≠ 0 → inner ℝ u (lattice k) ≠ 0)
    {χ χstar : ℝ → Corrector (D + 1) 1} {H : ℝ → Tensor (D + 1) 1}
    (hc : ∀ η ∈ parameterInterval S, HasCells (denseCoefficient a η) (χ η) (χstar η) (H η)) :
    ∃ Z : Set ℝ, Z.Countable ∧ ∀ η ∈ parameterInterval S, η ∉ Z →
      ∀ Ω : Domain (D + 1), Ω.interior = Metric.ball 0 1 →
        ∃ g, NeumannData Ω (denseCoefficient a η) (H η) (χstar η) (denseNeumann a u) g ∧
          ∀ k, PrimitiveVector k → NoDerivativeAt Ω g (direction k) := by
  classical
  let K := {k : PhaseMode (D + 1) // PrimitiveVector k}
  have hd : 2 ≤ D + 1 := by omega
  have hK (k : K) : ∃ Z : Set ℝ, Z.Countable ∧ ∀ η ∈ parameterInterval S, η ∉ Z →
      ∀ (Ω : Domain (D + 1)) (gbar v : Point (D + 1) → Vec (NeumannIndex (D + 1) 1))
      (x : Point (D + 1)),
      NeumannData Ω (denseCoefficient a η) (H η) (χstar η) (denseNeumann a u) gbar →
      ContinuousDatum Ω gbar v → x ∈ boundary Ω → Ω.normal x = direction k →
      ¬ DifferentiableWithinAt ℝ v (boundary Ω) x := by
    obtain ⟨ω, hω, ho, huω⟩ := tangent_witness hD k.property.1 huc
    have hl : ∃ l, ω l ≠ 0 := by
      by_contra! he
      have hz : ω = 0 := PiLp.ext he
      simp [hz] at hω
    obtain ⟨l, hl⟩ := hl
    obtain ⟨b, J, J', hb, hflux, hcurr, hnum⟩ :=
      neumann_numerator_families hL hC hA hD ha u hS k.property hc l
    obtain ⟨hAna, hder, _⟩ := hnum ω hω ho ω ho
    let F (η : ℝ) := neumannNumerator k (J η) (J' η) ω ω
    have hn : ¬ EqOn F 0 (parameterInterval S) := by
      intro hz
      have hi : ∀ᶠ η in 𝓝 (0 : ℝ), η ∈ parameterInterval S :=
        (parameter_open S).mem_nhds (parameter_zero S)
      have h0 : F =ᶠ[𝓝 0] 0 := hi.mono fun η hη => hz hη
      have he := hder.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h0)
      exact (mul_ne_zero (mul_ne_zero hl huω)
        (variationSum_pos ha k.property.1 (hac k k.property.1)).ne') he
    refine ⟨{η ∈ parameterInterval S | F η = 0},
      countable_analytic_zeros (parameter_preconnected ((abs_nonneg _).trans (hS 0))) hAna hn,
      fun η hη hz Ω gbar v x hg hv hx hn => ?_⟩
    exact neumann_cone_nonzero hcone hslow hL hD
      (coefficient_elliptic hS hη) (coefficient_smooth ha η) ha (hc η hη) hg hv
      k.property hx hn hω ho (symmetric_cells (hc η hη)) l (hb η) (hflux η hη)
      (hcurr η hη).1 (hcurr η hη).2 (fun h => hz ⟨hη, h⟩)
  choose Z hZ hnon using hK
  refine ⟨⋃ k : K, Z k, countable_iUnion hZ, ?_⟩
  intro η hη hn Ω hball
  have he := coefficient_elliptic hS hη
  have hs := coefficient_smooth ha η
  have hg := neumann_input_smooth ha u
  obtain ⟨g, hgN⟩ := (DataExists.proof (D + 1) 1 hd one_pos Ω (1 / 2) _
    (χ η) (χstar η) (H η) he hs (hc η hη)).2 _ hg
  obtain ⟨r, hr⟩ := Lipschitz.Neumann.proof (D + 1) hd
  obtain ⟨M, _, hM⟩ := RateCoefficientFinite.proof (denseCoefficient a η) r hs
  obtain ⟨B, _, hB⟩ := hr 1 one_pos Ω (1 / 2) M
  obtain ⟨_, _, v, hvae, _, hvLip⟩ := hB _ _ (χ η) (χstar η) (H η) g he hs hM hg (hc η hη) hgN
  let C : ℝ≥0 := Real.toNNReal (B * rmsC1 Ω (denseNeumann a u))
  have hvL : LipschitzOnWith C v (boundary Ω) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [dist_eq_norm]
      exact (hvLip x hx y hy).trans
        (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)
  have hv : ContinuousDatum Ω g v := ⟨hvL.continuousOn, hvae⟩
  obtain ⟨hb, hnor⟩ := KinkBallNormal.proof Ω hd hball
  refine ⟨g, hgN, fun k hk => ?_⟩
  have hx : direction k ∈ boundary Ω := by
    rw [hb, Metric.mem_sphere, dist_zero_right, RationalLimit.direction_norm hk.1]
  have hz : η ∉ Z ⟨k, hk⟩ := fun h => hn (mem_iUnion.mpr ⟨⟨k, hk⟩, h⟩)
  exact noDerivative_of_not_differentiable hd hv hx
    (hnon ⟨k, hk⟩ η hη hz Ω g v _ hgN hv hx (hnor _ hx))

end BoundaryLayers.DenseKinks
