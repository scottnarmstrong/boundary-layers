/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.DenseKinks.DirichletExceptional
public import BoundaryLayers.Proofs.Regularity.DenseKinks.DirichletTestFamily
import BoundaryLayers.Proofs.Regularity.DenseKinks.IdentityTail
import BoundaryLayers.Proofs.Regularity.DenseKinks.LayerLinearity
import BoundaryLayers.Proofs.Regularity.DenseKinks.Representatives
import BoundaryLayers.Proofs.Regularity.SlowBlock.Geometry
import BoundaryLayers.Proofs.Regularity.BallSlope.Geometry
import BoundaryLayers.Proofs.Regularity.RationalLimit.Geometry
import BoundaryLayers.Proofs.Kink.NoDifferentiableRepresentative.Sphere
import BoundaryLayers.Proofs.Main.Lipschitz.Assembly
import BoundaryLayers.Proofs.Data.FormulaBoundsAndExistence.Assembly
import BoundaryLayers.Proofs.Cell.Effective.Main
import BoundaryLayers.Proofs.Expansion.Decay.Forced
import BoundaryLayers.Proofs.Rate.Classical.RateCoefficientFinite
import all BoundaryLayers.Proofs.Regularity.CellAnalytic.Main

/-! The Dirichlet half of the dense-kinks example. -/

open MeasureTheory Filter Set
open scoped Topology NNReal

noncomputable section

namespace BoundaryLayers.DenseKinks

/-- The common parameter interval for the Dirichlet and Neumann constructions. -/
@[expose] public def parameterInterval (S : ℝ) : Set ℝ := {η | |η| * S < 1 / 2}

public theorem parameter_open (S : ℝ) : IsOpen (parameterInterval S) :=
  isOpen_lt (continuous_abs.mul continuous_const) continuous_const

public theorem parameter_zero (S : ℝ) : (0 : ℝ) ∈ parameterInterval S := by
  norm_num [parameterInterval]

public theorem parameter_preconnected {S : ℝ} (hS : 0 ≤ S) :
    IsPreconnected (parameterInterval S) := by
  rcases hS.eq_or_lt with hzero | hpos
  · subst S
    have h : parameterInterval 0 = univ := by
      ext η
      norm_num [parameterInterval]
    rw [h]
    exact isPreconnected_univ
  · have h : parameterInterval S = Metric.ball 0 ((1 / 2 : ℝ) / S) := by
      ext η
      change (|η| * S < 1 / 2) ↔ dist η 0 < _
      rw [Real.dist_eq, sub_zero, lt_div_iff₀ hpos]
    rw [h]
    exact (convex_ball _ _).isPreconnected

private theorem symmetric_cells {d : ℕ} {a : Point d → ℝ} {η : ℝ}
    {χ χstar : Corrector d 1} {H : Tensor d 1}
    (hc : HasCells (denseCoefficient a η) χ χstar H) :
    ∀ i j, H i j = H j i := by
  have ha := coefficient_adjoint a η
  have hχ : χstar = χ := hc.2.2.1 χstar (ha ▸ hc.2.1)
  have hH := hc.2.2.2.2.2.2.2.1
  rw [ha, hχ, ← hc.2.2.2.2.2.2.1] at hH
  intro i j
  ext α β
  have hab : β = α := Subsingleton.elim _ _
  subst β
  exact congrArg (fun A : Coeff d 1 => A 0 i j α α) hH

private theorem direction_tangent {D : ℕ} (hD : 1 ≤ D) {k : PhaseMode (D + 1)}
    (hk : k ≠ 0) :
    ∃ ω : Point (D + 1), ‖ω‖ = 1 ∧ inner ℝ (direction k) ω = 0 := by
  have hν := RationalLimit.direction_norm hk
  have hn : direction k ≠ 0 := by intro h; simp [h] at hν
  obtain ⟨e, he, _⟩ := RegSlowBlock.exists_frame (D := D) hn
  let j : Fin D := ⟨0, by omega⟩
  exact ⟨e (basis j), by simp [basis], he _⟩

private theorem profile_mode_free {d : ℕ} {k : PhaseMode d} (hk : k ≠ 0) (c : ℤ) :
    project (direction k) (phaseFreq (c • k)) = 0 := by
  rw [BallSlope.slow_frequency c hk]
  simp [project, real_inner_smul_right, RationalLimit.direction_norm hk,
    smul_smul]

private theorem local_dirichlet_tails
    (hL : RegRationalLayer.Stmt) (hA : RegTailAnalytic.Stmt)
    {D : ℕ} (hD : 1 ≤ D) {a : Point (D + 1) → ℝ} (ha : TorusSmooth a)
    {S : ℝ} (hS : ∀ y, |a y| ≤ S)
    {k : PhaseMode (D + 1)} (hk : PrimitiveVector k)
    {f : ℝ → Field (D + 1) 1} (hf : ∀ η, TorusSmooth (f η)) :
    ∃ Φ : ℝ → Field (D + 1) 1,
      (∀ η ∈ parameterInterval S, LayerLimit (denseCoefficient a η) (direction k) (f η) (Φ η)) ∧
      ∀ η₀ ∈ parameterInterval S, AnalyticFamily η₀ (fun η => phaseSlice (f η)) →
        AnalyticFamily η₀ (fun η => phaseSlice (Φ η)) := by
  classical
  have h (η : parameterInterval S) :
      ∃ φ, LayerLimit (denseCoefficient a η) (direction k) (f η) φ :=
    ((hL D 1 (1 / 2) (denseCoefficient a η) k hD
      (coefficient_elliptic hS η.property) (coefficient_smooth ha _) hk).1 _ (hf _)).imp
        fun _ hφ => hφ.1
  choose Φ hΦ using h
  let Ψ : ℝ → Field (D + 1) 1 := fun η =>
    if hη : η ∈ parameterInterval S then Φ ⟨η, hη⟩ else 0
  have hΨ (η : ℝ) (hη : η ∈ parameterInterval S) :
      LayerLimit (denseCoefficient a η) (direction k) (f η) (Ψ η) := by
    simpa only [Ψ, dite_eq_left hη] using hΦ ⟨η, hη⟩
  refine ⟨Ψ, hΨ, fun η₀ hη₀ hfan => ?_⟩
  let A₀ : Coeff (D + 1) 1 := Kink.isotropic (fun _ => 1)
  let A₁ : Coeff (D + 1) 1 := Kink.isotropic a
  have he : Elliptic (1 / 2) (affineFamily A₀ A₁ η₀) :=
    (coefficient_affine a η₀).symm ▸ coefficient_elliptic hS hη₀
  apply (hA D 1 (1 / 2) η₀ A₀ A₁ k hD
    (isotropic_smooth ⟨contDiff_const, fun _ _ => rfl⟩) (isotropic_smooth ha) he hk).1 f Ψ hf hfan
  have hi : ∀ᶠ η in 𝓝 η₀, η ∈ parameterInterval S := (parameter_open S).mem_nhds hη₀
  filter_upwards [hi] with η hη
  rw [show affineFamily A₀ A₁ η = denseCoefficient a η from coefficient_affine a η]
  exact hΨ η hη

private theorem dirichlet_energy_family
    (hslow : RegSlowSolution.Stmt) (hL : RegRationalLayer.Stmt)
    (hC : RegCellAnalytic.Stmt) (hA : RegTailAnalytic.Stmt)
    {D : ℕ} (hD : 1 ≤ D) {a : Point (D + 1) → ℝ} (ha : TorusSmooth a)
    {u : Point (D + 1)} {S : ℝ} (hS : ∀ y, |a y| ≤ S)
    {k : PhaseMode (D + 1)} (hk : PrimitiveVector k)
    (hak : cellCoeff (fun x => (a x : ℂ)) k ≠ 0) (huk : inner ℝ u (lattice k) ≠ 0)
    {χ χstar : ℝ → Corrector (D + 1) 1} {H : ℝ → Tensor (D + 1) 1}
    (hc : ∀ η ∈ parameterInterval S, HasCells (denseCoefficient a η) (χ η) (χstar η) (H η))
    (hχs : ∀ η l, TorusSmooth (χstar η l 0)) :
    ∃ Z : Set ℝ, Z.Countable ∧ ∀ η ∈ parameterInterval S, η ∉ Z →
      ∃ ω φ ψ N, ‖ω‖ = 1 ∧ inner ℝ (direction k) ω = 0 ∧ N ≠ 0 ∧
        LayerLimit (denseCoefficient a η) (direction k) (dirichletProfile a u) φ ∧
        LayerLimit (denseCoefficient a η) (direction k) (dirichletTest (direction k) (χstar η)) ψ ∧
        ValueEnergy (H η) k φ ψ ω N := by
  let I := parameterInterval S
  let ν := direction k
  obtain ⟨ω, hω, ho⟩ := direction_tangent hD hk.1
  have h0 : (0 : ℝ) ∈ I := parameter_zero S
  have hn := RationalLimit.direction_norm hk.1
  obtain ⟨Φ, hΦ, hΦan⟩ := local_dirichlet_tails hL hA hD ha hS hk
    (fun _ => dirichletProfile_smooth ha u)
  obtain ⟨Ψ, hΨ, hΨan⟩ := local_dirichlet_tails hL hA hD ha hS hk
    (fun η => dirichletTest_smooth ν (hχs η))
  have hchi (η₀ : ℝ) (hη₀ : η₀ ∈ I) (l : Fin (D + 1)) :
      AnalyticFamily η₀ (fun η => phaseSlice (χstar η l 0)) := by
    let A₀ : Coeff (D + 1) 1 := Kink.isotropic (fun _ => 1)
    let A₁ : Coeff (D + 1) 1 := Kink.isotropic a
    have he : Elliptic (1 / 2) (affineFamily A₀ A₁ η₀) :=
      (coefficient_affine a η₀).symm ▸ coefficient_elliptic hS hη₀
    have hcell : ∀ᶠ η in 𝓝 η₀, HasCells (affineFamily A₀ A₁ η) (χ η) (χstar η) (H η) := by
      have hi : ∀ᶠ η in 𝓝 η₀, η ∈ I := (parameter_open S).mem_nhds hη₀
      filter_upwards [hi] with η hη
      exact (coefficient_affine a η).symm ▸ hc η hη
    exact (hC (D + 1) 1 (1 / 2) η₀ A₀ A₁ χ χstar H (by omega)
      (isotropic_smooth ⟨contDiff_const, fun _ _ => rfl⟩) (isotropic_smooth ha) he hcell).2.1 l 0
  have hχcell : ∀ᶠ η in 𝓝 0, IsCorrector (denseCoefficient a η) (χstar η) := by
    have hi : ∀ᶠ η in 𝓝 0, η ∈ I := (parameter_open S).mem_nhds h0
    filter_upwards [hi] with η hη
    exact (coefficient_adjoint a η) ▸ (hc η hη).2.1
  obtain ⟨F, hF, hFan, hFscale, hFzero⟩ := dirichletTest_divided ha ν hχcell hχs (hchi 0 h0)
  obtain ⟨Ξ, hΞ, hΞan⟩ := local_dirichlet_tails hL hA hD ha hS hk hF
  have hfactor : ∀ᶠ η in 𝓝 0, ∀ j, phaseSlice (Ψ η) j = η • phaseSlice (Ξ η) j := by
    have hi : ∀ᶠ η in 𝓝 0, η ∈ I := (parameter_open S).mem_nhds h0
    filter_upwards [hi] with η hη j
    have hscaled := layerLimit_scale (coefficient_smooth ha η) (hΞ η hη) η
    rw [← hFscale η] at hscaled
    obtain ⟨φ, _, huniq⟩ := (hL D 1 (1 / 2) (denseCoefficient a η) k hD
      (coefficient_elliptic hS hη) (coefficient_smooth ha η) hk).1 _
      (dirichletTest_smooth ν (hχs η))
    have heq := (huniq _ (hΨ η hη)).trans (huniq _ hscaled).symm
    rw [heq, CellAnalytic.slice_smul, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  have hid : denseCoefficient a 0 = Kink.isotropic (fun _ : Point (D + 1) => 1) := by
    simp [denseCoefficient]
  have htest (c : ℤ) (hc : c ≠ 0) :
      phaseSlice (Ξ 0) (c • k) 0 = -Complex.I *
        ((inner ℝ ν (phaseFreq (c • k)) / ‖phaseFreq (c • k)‖ ^ 2 : ℝ) : ℂ) *
          cellCoeff (fun y => (a y : ℂ)) (c • k) := by
    rw [identity_tail_slice hk.1 (hF 0) (hid ▸ hΞ 0 h0) (profile_mode_free hk.1 c)]
    exact hFzero _ (fun h => hc ((RegSlowBlock.smul_mode_injective hk.1) (h.trans (zero_smul ℤ k).symm)))
  have hdata (c : ℤ) (_ : c ≠ 0) :
      phaseSlice (Φ 0) (c • k) 0 = -Complex.I * (inner ℝ (phaseFreq (c • k)) u : ℂ) *
        cellCoeff (fun y => (a y : ℂ)) (c • k) := by
    rw [identity_tail_slice hk.1 (dirichletProfile_smooth ha u) (hid ▸ hΦ 0 h0) (profile_mode_free hk.1 c)]
    exact dirichletProfile_slice ha u _
  obtain ⟨Z, hZ, henergy⟩ := dirichlet_energy_except_countably hslow
    (parameter_preconnected ((abs_nonneg _).trans (hS 0))) (parameter_open S) h0 ha hk hn hak huk hω ho
    (fun η hη => ⟨by
      obtain ⟨ell, _, hel, _⟩ := (hc η hη).2.2.2.2.2.2.2.2
      exact ⟨ell, hel⟩, symmetric_cells (hc η hη)⟩)
    (fun η hη => ⟨(hΦ η hη).1, (hΨ η hη).1⟩)
    (fun η hη => hΦan η hη (analyticFamily_constant (dirichletProfile_smooth ha u) η))
    (fun η hη => hΨan η hη (dirichletTest_analytic ν hχs (hchi η hη)))
    (hΞan 0 h0 hFan) hfactor htest hdata
  refine ⟨Z, hZ, fun η hη hz => ?_⟩
  obtain ⟨N, hN, hV⟩ := henergy η hη hz
  exact ⟨ω, Φ η, Ψ η, N, hω, ho, hN, hΦ η hη, hΨ η hη, hV⟩

/-- The Dirichlet data have a kink at every rational normal outside one countable set. -/
public theorem dirichlet_dense
    (hcone : ConeData.Dirichlet.Stmt) (hslow : RegSlowSolution.Stmt) (hL : RegRationalLayer.Stmt)
    (hC : RegCellAnalytic.Stmt) (hA : RegTailAnalytic.Stmt)
    {D : ℕ} (hD : 1 ≤ D) {a : Point (D + 1) → ℝ} (ha : TorusSmooth a)
    {u : Point (D + 1)} {S : ℝ} (hS : ∀ y, |a y| ≤ S)
    (hac : ∀ k : PhaseMode (D + 1), k ≠ 0 → cellCoeff (fun x => (a x : ℂ)) k ≠ 0)
    (huc : ∀ k : PhaseMode (D + 1), k ≠ 0 → inner ℝ u (lattice k) ≠ 0)
    {χ χstar : ℝ → Corrector (D + 1) 1} {H : ℝ → Tensor (D + 1) 1}
    (hc : ∀ η ∈ parameterInterval S, HasCells (denseCoefficient a η) (χ η) (χstar η) (H η))
    (hχs : ∀ η l, TorusSmooth (χstar η l 0)) :
    ∃ Z : Set ℝ, Z.Countable ∧ ∀ η ∈ parameterInterval S, η ∉ Z →
      ∀ Ω : Domain (D + 1), Ω.interior = Metric.ball 0 1 →
        ∃ g, DirichletData Ω (denseCoefficient a η) (H η) (χstar η) (denseDirichlet a u) g ∧
          ∀ k, PrimitiveVector k → NoDerivativeAt Ω g (direction k) := by
  classical
  let K := {k : PhaseMode (D + 1) // PrimitiveVector k}
  have hK (k : K) := dirichlet_energy_family hslow hL hC hA hD ha hS k.property
    (hac k k.property.1) (huc k k.property.1) hc hχs
  choose Z hZ hE using hK
  have hd : 2 ≤ D + 1 := by omega
  refine ⟨⋃ k : K, Z k, countable_iUnion hZ, ?_⟩
  intro η hη hnot Ω hball
  have he := coefficient_elliptic hS hη
  have hs := coefficient_smooth ha η
  have hg := dirichlet_input_smooth ha u
  obtain ⟨g, hgD⟩ := (DataExists.proof (D + 1) 1 hd one_pos Ω (1 / 2) _
    (χ η) (χstar η) (H η) he hs (hc η hη)).1 _ hg
  obtain ⟨r, hr⟩ := Lipschitz.Dirichlet.proof (D + 1) hd
  obtain ⟨M, _, hM⟩ := RateCoefficientFinite.proof (denseCoefficient a η) r hs
  obtain ⟨B, _, hB⟩ := hr 1 one_pos Ω (1 / 2) M
  obtain ⟨_, _, v, hvae, _, hvLip⟩ := hB _ _ (χ η) (χstar η) (H η) g he hs hM hg (hc η hη) hgD
  let C : ℝ≥0 := Real.toNNReal (B * rmsC1 Ω (denseDirichlet a u))
  have hvL : LipschitzOnWith C v (boundary Ω) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [dist_eq_norm]
      exact (hvLip x hx y hy).trans
        (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)
  have hv : ContinuousDatum Ω g v := ⟨hvL.continuousOn, hvae⟩
  obtain ⟨hb, hn⟩ := KinkBallNormal.proof Ω hd hball
  refine ⟨g, hgD, fun k hk => ?_⟩
  have hn₁ := RationalLimit.direction_norm hk.1
  have hx : direction k ∈ boundary Ω := by
    rw [hb, Metric.mem_sphere, dist_zero_right, hn₁]
  have hz : η ∉ Z ⟨k, hk⟩ := fun h => hnot (mem_iUnion.mpr ⟨⟨k, hk⟩, h⟩)
  obtain ⟨ω, φ, ψ, N, hω, ho, hN, hφ, hψ, henergy⟩ := hE ⟨k, hk⟩ η hη hz
  apply noDerivative_of_not_differentiable hd hv hx
  exact dirichlet_cone_nonzero hcone hslow hL hD he hs hg (hc η hη) hgD hv hk hx (hn _ hx)
    (coefficient_adjoint a η) hω ho (dirichletProfile_smooth ha u)
    (dirichletTest_smooth (direction k) (hχs η)) hφ hψ henergy hN

end BoundaryLayers.DenseKinks
