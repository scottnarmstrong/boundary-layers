/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Rate.Problems
public import BoundaryLayers.Statements.Lip.Boundary
public import BoundaryLayers.Statements.Cell.Correctors
public import BoundaryLayers.Statements.Lift.Physical
import BoundaryLayers.Proofs.Rate.LoadBounds.RateCenteredLoads
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.CellColumns.CellColumns
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The Dirichlet value bounds in AKMP L206–225, L394–404 and L1598–1607,
with the inward depth convention of SZ17 L647–672. -/

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Matrix Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem coord_unit {n : Point d} (hn : ‖n‖ = 1) (i : Fin d) :
    |n i| ≤ 1 := by
  simpa only [Real.norm_eq_abs, hn] using PiLp.norm_apply_le n i

private theorem sum_basis {n : ℕ} (v : Value n) : (∑ i, v i • basis i) = v := by
  simpa only [basis, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
    (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v

private theorem norm_fderiv_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Point d →L[ℝ] E) {n : Point d} (hn : ‖n‖ = 1) {B : ℝ}
    (h : ∀ i, ‖L (basis i)‖ ≤ B) : ‖L n‖ ≤ d * B := by
  calc
    ‖L n‖ ≤ ∑ i, ‖n i • L (basis i)‖ := by
      conv_lhs => rw [← sum_basis n, map_sum]
      simpa only [map_smul] using norm_sum_le Finset.univ (fun i => n i • L (basis i))
    _ ≤ ∑ _ : Fin d, B := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (coord_unit hn i) (norm_nonneg _)).trans
        (by simpa using h i)
    _ = _ := by simp [nsmul_eq_mul]

private theorem inward_depth {n : Point d} (hn : ‖n‖ = 1)
    (v : LiftFunction d m) (θ : Point d) :
    -fderiv ℝ v (θ, 0) (0, 1) = ∑ i, n i • liftDeriv n i v (θ, 0) := by
  have hs : ∑ i, n i ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hn, one_pow]
  have hdir : (∑ i, n i • (project n (basis i), -n i)) = ((0, -1) : Point d × ℝ) := by
    apply Prod.ext
    · simp only [Prod.fst_sum, Prod.smul_fst, project, basis, EuclideanSpace.inner_single_right,
        conj_trivial, one_mul, smul_sub, Finset.sum_sub_distrib, smul_smul, ← pow_two]
      rw [sub_eq_zero, ← Finset.sum_smul, hs, one_smul]
      exact sum_basis n
    · simp [Prod.snd_sum, ← pow_two, hs]
  have h := congrArg (fderiv ℝ v (θ, 0)) hdir
  simp only [map_sum, map_smul] at h
  rw [show ((0, -1) : Point d × ℝ) = -((0, 1) : Point d × ℝ) by simp, map_neg] at h
  exact h.symm

private theorem depth_bound {n : Point d} (hn : ‖n‖ = 1)
    (v : LiftFunction d m) (θ : Point d) {T : ℝ}
    (ht : ∀ i, ‖liftDeriv n i v (θ, 0)‖ ≤ T) :
    ‖fderiv ℝ v (θ, 0) (0, 1)‖ ≤ d * T := by
  rw [← norm_neg, inward_depth hn]
  calc
    _ ≤ ∑ i, ‖n i • liftDeriv n i v (θ, 0)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin d, T := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (coord_unit hn i) (norm_nonneg _)).trans
        (by simpa using ht i)
    _ = _ := by simp [nsmul_eq_mul]

private theorem abs_sum_bound {ι : Type*} [Fintype ι] {f : ι → ℝ} {B : ℝ}
    (h : ∀ i, |f i| ≤ B) : |∑ i, f i| ≤ Fintype.card ι * B := by
  calc
    _ ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : ι, B := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp [nsmul_eq_mul]

private theorem matrix_apply_bound (P : Block m) {B : ℝ} (hB : 0 ≤ B)
    (hP : ∀ α β, |P α β| ≤ B) (v : Value m) :
    ‖vec (P.mulVec fun β => v β)‖ ≤ (m : ℝ) * m * B * ‖v‖ := by
  let w : Value m := vec (P.mulVec fun β => v β)
  have hw (α : Fin m) : |w α| ≤ m * (B * ‖v‖) := by
    change |∑ β, P α β * v β| ≤ _
    simpa only [Fintype.card_fin] using abs_sum_bound (f := fun β => P α β * v β) (B := B * ‖v‖) (fun β => by
      rw [abs_mul]
      exact mul_le_mul (hP α β) (PiLp.norm_apply_le v β) (abs_nonneg _) hB)
  change ‖w‖ ≤ _
  calc
    ‖w‖ ≤ ∑ α, ‖w α • basis α‖ := by
      conv_lhs => rw [← sum_basis w]
      exact norm_sum_le _ _
    _ ≤ ∑ _ : Fin m, m * (B * ‖v‖) := by
      apply Finset.sum_le_sum
      intro α _
      simpa [norm_smul, basis, Real.norm_eq_abs] using hw α
    _ = _ := by simp [nsmul_eq_mul]; ring

private theorem normal_block_bound {A : Tensor d m} {n : Point d} (hn : ‖n‖ = 1)
    {M : ℝ} (hM : 0 ≤ M) (hA : ∀ i j α β, |A i j α β| ≤ M) (α β : Fin m) :
    |normalBlock A n α β| ≤ d * (d * M) := by
  simp only [normalBlock, Matrix.of_apply]
  simpa only [Fintype.card_fin] using abs_sum_bound (f := fun i => ∑ j, n i * A i j α β * n j)
    (B := (d : ℝ) * M) (fun i => by
    simpa only [Fintype.card_fin] using
      abs_sum_bound (f := fun j => n i * A i j α β * n j) (B := M) (fun j => by
      rw [abs_mul, abs_mul]
      calc
        _ ≤ 1 * M * 1 :=
          mul_le_mul (mul_le_mul (coord_unit hn i) (hA i j α β) (abs_nonneg _) zero_le_one)
            (coord_unit hn j) (abs_nonneg _) (by positivity)
        _ = M := by ring))

private theorem slope_bound {χstar : Corrector d m} {V : CylinderCorrector d m}
    {n : Point d} (hn : ‖n‖ = 1) (θ : Point d) {J T : ℝ}
    (hjet : ∀ i k β, ‖derivCoord i (χstar k β) θ‖ ≤ J)
    (htrace : ∀ i k β, ‖liftDeriv n i (V k β) (θ, 0)‖ ≤ T)
    (α β : Fin m) :
    |normalSlope χstar V n θ α β| ≤ 1 + d * (d * J + d * T) := by
  have ha (k : Fin d) : |fderiv ℝ (χstar k β) θ n α| ≤ d * J :=
    (PiLp.norm_apply_le _ α).trans (norm_fderiv_sum _ hn fun i => hjet i k β)
  have hb (k : Fin d) : |fderiv ℝ (V k β) (θ, 0) (0, 1) α| ≤ d * T :=
    (PiLp.norm_apply_le _ α).trans (depth_bound hn _ θ fun i => htrace i k β)
  have hc (k : Fin d) :
      |n k * (fderiv ℝ (χstar k β) θ n α - fderiv ℝ (V k β) (θ, 0) (0, 1) α)| ≤
        d * J + d * T := by
    rw [abs_mul]
    calc
      _ ≤ 1 * (d * J + d * T) :=
        mul_le_mul (coord_unit hn k)
          ((abs_sub _ _).trans (add_le_add (ha k) (hb k))) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have h_one : |(1 : Block m) α β| ≤ 1 := by
    by_cases h : α = β <;> simp [Matrix.one_apply, h]
  simp only [normalSlope, Matrix.add_apply, Matrix.of_apply]
  exact (abs_add_le _ _).trans
    (add_le_add h_one (by simpa only [Fintype.card_fin] using abs_sum_bound hc))

private theorem uniform_cell_jets {A : Coeff d m} {χstar : Corrector d m}
    (hχstar : IsCorrector (adjoint A) χstar) :
    ∃ J ≥ 0, ∀ k β,
      CellJetBound (d + 4) J (fun θ => -χstar k β θ) ∧
      ∀ i θ, ‖derivCoord i (χstar k β) θ‖ ≤ J := by
  classical
  have h (a : Fin d × Fin m) :
      ∃ J ≥ 0, CellJetBound (d + 4) J (fun θ => -χstar a.1 a.2 θ) ∧
        ∀ i θ, ‖derivCoord i (χstar a.1 a.2) θ‖ ≤ J := by
    have hcol := hχstar a.1 a.2
    have hs : TorusSmooth (fun θ => -χstar a.1 a.2 θ) :=
      ⟨hcol.1.neg, fun θ z => congrArg Neg.neg (hcol.2.1 θ z)⟩
    obtain ⟨J, hJ, hjet⟩ := (TorusSmoothData.proof d _ hs).2 (d + 4)
    refine ⟨J, hJ, hjet, fun i θ => ?_⟩
    simpa [cellDerivs, derivCoord, fderiv_neg] using hjet [i] (by simp) θ
  choose J hJ hj using h
  refine ⟨∑ a, J a, Finset.sum_nonneg fun a _ => hJ a, fun k β => ?_⟩
  have hle : J (k, β) ≤ ∑ a, J a :=
    Finset.single_le_sum (fun a _ => hJ a) (Finset.mem_univ (k, β))
  exact ⟨fun w hw θ => ((hj (k, β)).1 w hw θ).trans hle,
    fun i θ => ((hj (k, β)).2 i θ).trans hle⟩

private def applyBlock (P : Block m) (v : Value m) : Value m :=
  vec (P.mulVec fun β => v β)

private theorem apply_dirichlet_multiplier (A : Coeff d m) (H : Tensor d m)
    (χstar : Corrector d m) (V : CylinderCorrector d m) (n θ : Point d) (g : Field d m) :
    dirichletIntegrand A H χstar V n g θ =
      applyBlock (normalBlock H n)⁻¹
        (applyBlock (normalSlope χstar V n θ).transpose (applyBlock (normalBlock (A θ) n) (g θ))) := by
  change vec ((dirichletMultiplier A H χstar V n θ).mulVec _) =
    vec ((normalBlock H n)⁻¹ *ᵥ (normalSlope χstar V n θ).transpose *ᵥ
      normalBlock (A θ) n *ᵥ (fun β => g θ β))
  simp [dirichletMultiplier, mul_assoc]

private theorem uniform_integrand (hInverse : CellNormalInverse.Stmt)
    (hGrad : LiftDirichletGradient.Stmt) (hFinite : RateCoefficientFinite.Stmt)
    (hd : 2 ≤ d) {ell c : ℝ} {A : Coeff d m} {χ χstar : Corrector d m} {H : Tensor d m}
    (hEll : Elliptic ell A) (hA : SmoothCoefficients A) (hCells : HasCells A χ χstar H)
    (hH : Elliptic c (fun _ => H)) :
    ∃ D ≥ 0, ∀ n V, DirichletLayers A χstar n V →
      ∀ (g : Field d m) θ, ‖dirichletIntegrand A H χstar V n g θ‖ ≤ D * ‖g θ‖ := by
  obtain ⟨M, hM, hCoeff⟩ := hFinite A (2 * d + 6) hA
  obtain ⟨J, hJ, hjet⟩ := uniform_cell_jets hCells.2.1
  obtain ⟨L, hL, hGrad⟩ := hGrad d hd m ell M hEll.1 hM.le
  obtain ⟨hAdjEll, hAdjSmooth, hAdjCoeff⟩ := CellAdjointCoefficients.proof d m ell A
  have hAstar := hAdjSmooth hA
  have hbound := hGrad (adjoint A) (hAdjEll hEll) hAstar (hAdjCoeff _ _ hCoeff)
  let N : ℝ := d * (d * M)
  let S : ℝ := 1 + d * (d * J + d * (L * J))
  let P : ℝ := (m : ℝ) * m
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  refine ⟨c⁻¹ * (P * S) * (P * N), by have := hH.1; positivity, ?_⟩
  intro n V hV g θ
  have hinv := (hInverse d m c H hH.1 (fun x ξ => (hH.2 x ξ).1) n hV.1).2
  have hentry : ∀ i j α β, |A θ i j α β| ≤ M := by
    obtain ⟨y, hy, z, rfl⟩ := TorusCellRepresentative.proof d θ
    rw [hA.1 y z]
    intro i j α β
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
      hCoeff 0 (Nat.zero_le _) y hy i j α β
  have htrace (i k : Fin d) (β : Fin m) : ‖liftDeriv n i (V k β) (θ, 0)‖ ≤ L * J := by
    have hcol := hCells.2.1 k β
    have hs : TorusSmooth (fun θ => -χstar k β θ) :=
      ⟨hcol.1.neg, fun y z => congrArg Neg.neg (hcol.2.1 y z)⟩
    simpa only [add_zero, div_one] using
      hbound n hV.1 _ (V k β) J hs (hjet k β).1 (hV.2 k β).1 i θ 0 le_rfl
  let a := applyBlock (normalBlock (A θ) n) (g θ)
  let b := applyBlock (normalSlope χstar V n θ).transpose a
  have ha : ‖a‖ ≤ P * N * ‖g θ‖ :=
    matrix_apply_bound _ hN (normal_block_bound hV.1 hM.le hentry) _
  have hb : ‖b‖ ≤ P * S * ‖a‖ :=
    matrix_apply_bound _ hS (fun α β =>
      slope_bound hV.1 θ (fun i k β => (hjet k β).2 i θ) htrace β α) _
  rw [apply_dirichlet_multiplier]
  change ‖applyBlock (normalBlock H n)⁻¹ b‖ ≤ _
  calc
    _ ≤ c⁻¹ * ‖b‖ := hinv b
    _ ≤ c⁻¹ * (P * S * (P * N * ‖g θ‖)) :=
      mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left ha (by positivity)))
        (inv_nonneg.mpr hH.1.le)
    _ = _ := by ring

private theorem effective_trace_bound {Ω : Domain d} {A : Coeff d m} {H : Tensor d m}
    {χstar : Corrector d m} {D B : ℝ} {g : BoundaryInput d (Fin m)} {gbar : Field d m}
    (hD : 0 ≤ D)
    (hKernel : ∀ n V, DirichletLayers A χstar n V → ∀ (f : Field d m) θ,
      ‖dirichletIntegrand A H χstar V n f θ‖ ≤ D * ‖f θ‖)
    (hB : RateDatumBound Ω 0 g B) (hdata : DirichletData Ω A H χstar g gbar) :
    lpNorm gbar ⊤ (surface Ω) ≤ D * B := by
  let : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩
  apply rateLpNormTop_le hdata.1 (mul_nonneg hD hB.1)
  have hsurface : ∀ᵐ x ∂surface Ω, x ∈ boundary Ω :=
    ae_restrict_mem isClosed_frontier.measurableSet
  filter_upwards [hsurface] with x hx
  obtain ⟨_, V, hV, _, hEq⟩ := hdata.2 x hx
  let f : Field d m := fun θ => g (x, θ)
  let I : Field d m := dirichletIntegrand A H χstar V (Ω.normal x) f
  have hI (θ : Point d) : ‖I θ‖ ≤ D * B := by
    have hval : ‖f θ‖ ≤ B := hB.value_le hx θ
    exact (hKernel (Ω.normal x) V hV f θ).trans (mul_le_mul_of_nonneg_left hval hD)
  have hint := norm_integral_le_of_norm_le_const (μ := torus d) (Eventually.of_forall hI)
  rw [hEq]
  change ‖∫ θ, I θ ∂torus d‖ ≤ _
  exact hint.trans_eq (by simp)

/-- The positive-scale microscopic bound and the effective Dirichlet bound. -/
public theorem RateDirichletSup.of_inputs (hBounded : RateBoundedDirichlet.Stmt)
    (hLip : LipDirichletBoundary.Stmt) (hInverse : CellNormalInverse.Stmt)
    (hGrad : LiftDirichletGradient.Stmt) (hFinite : RateCoefficientFinite.Stmt) :
    RateDirichletSup.Stmt := by
  intro d m Ω A H ell χ χstar hd _hm hEll hA hCells
  obtain ⟨c, _, hH, _⟩ := hCells.2.2.2.2.2.2.2.2
  obtain ⟨D, hD, hKernel⟩ := uniform_integrand hInverse hGrad hFinite hd hEll hA hCells hH
  obtain ⟨C₀, hC₀, hBound⟩ := hBounded Ω H c hd hH
  obtain ⟨Cε, hCε, hMicro⟩ := hLip Ω ell A hd hEll hA
  refine ⟨max (C₀ * D) Cε, hCε.trans_le (le_max_right _ _), ?_⟩
  intro g B gbar u₀ _hg hB hdata hu₀
  have hgbar := effective_trace_bound hD hKernel hB hdata
  constructor
  · calc
      _ ≤ C₀ * lpNorm gbar ⊤ (surface Ω) := (hBound gbar hdata.1).2 u₀ hu₀
      _ ≤ C₀ * (D * B) := mul_le_mul_of_nonneg_left hgbar hC₀.le
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hB.1
  · intro ε u hε hu
    obtain ⟨hgs, hus, hpoint⟩ := hMicro ε (diagonalDatum g ε) u hε hu
    have hgLp : lpNorm (diagonalDatum g ε) ⊤ (surface Ω) ≤ B := by
      apply rateLpNormTop_le hgs hB.1
      exact (ae_restrict_mem isClosed_frontier.measurableSet).mono fun x hx => hB.value_le hx _
    have hΩ : IsOpen Ω.interior := by
      obtain ⟨ρ, hρ, hset, _⟩ := Ω.definingFunction
      rw [hset]
      exact isOpen_lt hρ.continuous continuous_const
    refine ⟨hus, rateLpNormTop_le hus (mul_nonneg (hCε.le.trans (le_max_right _ _)) hB.1) ?_⟩
    filter_upwards [ae_restrict_mem (μ := volume) hΩ.measurableSet] with x hx
    calc
      _ ≤ Cε * lpNorm (diagonalDatum g ε) ⊤ (surface Ω) := (hpoint x hx).2.2.2.2.1
      _ ≤ Cε * B := mul_le_mul_of_nonneg_left hgLp hCε.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hB.1

end BoundaryLayers
