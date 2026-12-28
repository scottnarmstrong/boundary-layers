/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.LaminateCells.Responses
public import BoundaryLayers.Defs.Phase.Layer
import all BoundaryLayers.Proofs.Regularity.LaminateCells.NeumannForm
import BoundaryLayers.Proofs.Regularity.ConeHead.DirichletPairing
import BoundaryLayers.Proofs.Regularity.DenseKinks.AngularSymbol
import BoundaryLayers.Proofs.Kink.CoordinateIntegrationAndTrig.CoordinateTrig

/-! Exact reduction of the Dirichlet datum to one conormal pairing. -/

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace BoundaryLayers.LaminateCells

variable {d : ℕ}

private theorem cell_factor (i : Fin d) {η : ℝ} (hη : |η| < 1)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hder : ∀ s, HasDerivAt f (√(1 - η ^ 2) / scalar η s - 1) s)
    (n y : Point d) :
    KernelDirichlet.cellFactor (Kink.isotropic (fun z : Point d => scalar η (z i)))
      (columns i f) 0 0 (n, y) =
      ∑ k, (n k) ^ 2 * (if k = i then √(1 - η ^ 2) else scalar η (y i)) := by
  classical
  unfold KernelDirichlet.cellFactor conormal
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single k]
  · rw [column_flux i k k 0 f _ hf hder (profile_pos hη), ite_eq_left rfl]
    by_cases hki : k = i <;> simp [hki, basis, Kink.profile, vec, pow_two, mul_assoc]
  · intro l _ hl
    rw [column_flux i k l 0 f _ hf hder (profile_pos hη), ite_eq_right hl]
    simp
  · simp

private theorem cell_factor_average (i : Fin d) {η : ℝ} (hη : |η| < 1)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hder : ∀ s, HasDerivAt f (√(1 - η ^ 2) / scalar η s - 1) s)
    (n : Point d) :
    average (fun y => KernelDirichlet.cellFactor (Kink.isotropic (fun z : Point d => scalar η (z i)))
      (columns i f) 0 0 (n, y) * Kink.sine (y i)) = 0 := by
  let q (s : ℝ) := ∑ k, (n k) ^ 2 * (if k = i then √(1 - η ^ 2) else scalar η s)
  have hscalar : Continuous (scalar η) :=
    continuous_const.add (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  have hq : Continuous q := by
    apply continuous_finsetSum
    intro k _
    by_cases hki : k = i
    · simp only [ite_eq_left hki]
      exact continuous_const
    · simp only [ite_eq_right hki]
      exact continuous_const.mul hscalar
  have hs : Continuous Kink.sine := Real.continuous_sin.comp (continuous_const.mul continuous_id)
  simp_rw [cell_factor i hη hf hder]
  change average (fun y => q (y i) * Kink.sine (y i)) = 0
  simp_rw [mul_comm (q _)]
  rw [(KinkCoordinateAverage.proof i (fun s => Kink.sine s * q s) (hs.mul hq)).2]
  apply sine_even_pair_zero
  intro s
  simp [q, scalar, cosine_reflect]

public theorem dirichlet_entry_formula (hd : 2 ≤ d) {η : ℝ} (hη : |η| < 1)
    {Ω : Domain d} {f : ℝ → ℝ} {H : Tensor d 1} (hf : ContDiff ℝ ∞ f)
    (hder : ∀ s, HasDerivAt f (√(1 - η ^ 2) / scalar η s - 1) s)
    (hc : HasCells (laminate d hd η) (columns ⟨0, by omega⟩ f) (columns ⟨0, by omega⟩ f) H)
    (hH : Kink.CellProfile (⟨0, by omega⟩ : Fin d) f (√(1 - η ^ 2)) (columns ⟨0, by omega⟩ f) H)
    {gbar : Field d 1}
    (hgbar : DirichletData Ω (laminate d hd η) H (columns ⟨0, by omega⟩ f) (kinkDirichlet d hd) gbar)
    {x : Point d} (hx : x ∈ boundary Ω) (hn : Diophantine (Ω.normal x))
    {u : LiftFunction d 1}
    (hu : DirichletLift (laminate d hd η) (Ω.normal x) (Kink.profile ⟨0, by omega⟩ Kink.sine) u) :
    let i : Fin d := ⟨0, by omega⟩
    let n := Ω.normal x
    gbar x 0 = n i / (1 + (√(1 - η ^ 2) - 1) * (n i) ^ 2) *
      phasePair (fun θ => -Kink.profile i f θ) (traceFlux (laminate d hd η) n u) := by
  intro i n
  let A := laminate d hd η
  let χ := columns i f
  let g := Kink.profile i Kink.sine
  obtain ⟨he, hs, ha, hg, _⟩ := setup d hd hη
  obtain ⟨_, V, hV, hI, hv⟩ := hgbar.2 x hx
  have hgs : TorusSmooth g := ⟨hg.1.comp ((contDiff_const (c := x)).prodMk contDiff_id), hg.2 x⟩
  have hcell (γ β : Fin 1) : Continuous (KernelDirichlet.cellFactor (adjoint A) χ γ β) := by
    obtain rfl : γ = 0 := Subsingleton.elim _ _
    obtain rfl : β = 0 := Subsingleton.elim _ _
    rw [show adjoint A = A from ha]
    have hfactor : ∀ z : Point d × Point d, KernelDirichlet.cellFactor A χ 0 0 z =
        ∑ k, (z.1 k) ^ 2 * (if k = i then √(1 - η ^ 2) else scalar η (z.2 i)) :=
      fun z => cell_factor i hη hf hder z.1 z.2
    rw [funext hfactor]
    have hscalar : Continuous (scalar η) :=
      continuous_const.add (continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    exact continuous_finsetSum _ fun k _ => (((EuclideanSpace.proj k).continuous.comp continuous_fst).pow 2).mul
      (by by_cases hk : k = i
          · simp only [ite_eq_left hk]; exact continuous_const
          · simp only [ite_eq_right hk]
            exact hscalar.comp ((EuclideanSpace.proj i).continuous.comp continuous_snd))
  suffices h : gbar x 0 = (normalBlock H n)⁻¹ 0 0 *
      (n i * phasePair (fun θ => -Kink.profile i f θ) (traceFlux A n u)) by
    have hnH := scalarForm_laminate (i := i) hH n n
    rw [real_inner_self_eq_norm_sq, hn.1, one_pow, mul_assoc, ← pow_two] at hnH
    rw [h, Matrix.inv_def, Matrix.adjugate_fin_one, DenseKinks.normalBlock_scalar, hnH]
    simp [A, Ring.inverse_eq_inv, div_eq_mul_inv, mul_assoc, mul_left_comm]
  have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integral_comp_comm hI
  rw [hv]
  change average (fun y => dirichletIntegrand A H χ V n g y 0) =
    (average (dirichletIntegrand A H χ V n g)) 0 at hcomp
  change (average (dirichletIntegrand A H χ V n g)) 0 = _
  rw [← hcomp]
  change average (fun y => ∑ b, dirichletMultiplier A H χ V n y 0 b * g y b) = _
  rw [ConeHead.dirichlet_pairing hd one_pos he hs hc.2.1 hn hgs hu hV 0 hcell]
  simp only [Fin.sum_univ_one]
  rw [show adjoint A = A from ha]
  have hav : average (fun y => KernelDirichlet.cellFactor A χ 0 0 (n, y) * g y 0) = 0 :=
    cell_factor_average i hη hf hder n
  rw [hav, zero_add, Finset.sum_eq_single i]
  · change (normalBlock H n)⁻¹ 0 0 * (n i * phasePair (fun y => -columns i f i 0 y)
        (traceFlux A n u)) = _
    simp only [columns, ite_true]
  · intro l _ hl
    change n l * phasePair (fun y => -columns i f l 0 y) (traceFlux A n u) = 0
    simp [columns, hl, phasePair, average]
  · simp

end BoundaryLayers.LaminateCells
