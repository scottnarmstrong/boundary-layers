/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Cell.Solve
public import BoundaryLayers.Statements.Cell.Torus
public import BoundaryLayers.Statements.Cell.Fourier
public import BoundaryLayers.Statements.Cell.Trial
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Periodic energy and smooth estimates, PROOF §2 and §8.
The weak pairing uses the signs of SZ16 L121–126 and SLN L839–855. -/

open MeasureTheory
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem smoothCoord (hData : TorusSmoothData.Stmt.{0}) {u : Field d m}
    (hu : TorusSmooth u) (i : Fin d) : TorusSmooth (derivCoord i u) :=
  ((hData d u hu).1 [i]).1

private theorem smoothFlux (hData : TorusSmoothData.Stmt.{0}) {A : Coeff d m} {u : Field d m}
    (hA : SmoothCoefficients A) (hu : TorusSmooth u) (i : Fin d) :
    TorusSmooth (flux A u i) := by
  have hd := smoothCoord hData hu
  constructor
  · apply (contDiff_piLp 2).2
    intro α
    change ContDiff ℝ ∞ (fun x => ∑ j, ∑ β, A x i j α β * derivCoord j u x β)
    exact ContDiff.sum fun j _ => ContDiff.sum fun β _ =>
      (hA.2 i j α β).mul ((contDiff_piLp 2).1 (hd j).1 β)
  · intro x z
    unfold flux
    simp only [hA.1 x z, fun j => (hd j).2 x z]

private theorem smoothPairIntegral (hData : TorusSmoothData.Stmt.{0}) {u v : Field d m}
    (hu : TorusSmooth u) (hv : TorusSmooth v) :
    Integrable (fun x => inner ℝ (u x) (v x)) (torus d) := by
  have hPair : TorusSmooth (fun x => inner ℝ (u x) (v x)) := by
    refine ⟨hu.1.inner ℝ hv.1, ?_⟩
    intro x z
    dsimp only
    rw [hu.2 x z, hv.2 x z]
  exact ((hData d _ hPair).1 []).2

private theorem divPair (hIBP : TorusInnerIBP.Stmt) {Q : Fin d → Field d m}
    {v : Field d m} (hQ : ∀ i, TorusSmooth (Q i)) (hv : TorusSmooth v) :
    Integrable (fun x => inner ℝ (v x) (cellDiv Q x)) (torus d) ∧
    Integrable (fun x => ∑ i, inner ℝ (derivCoord i v x) (Q i x)) (torus d) ∧
    (∫ x, inner ℝ (v x) (cellDiv Q x) ∂torus d) =
      -(∫ x, ∑ i, inner ℝ (derivCoord i v x) (Q i x) ∂torus d) := by
  have ibp (i : Fin d) := hIBP d m (Q i) v (hQ i) hv i
  have hLeft (i : Fin d) :
      Integrable (fun x => inner ℝ (v x) (derivCoord i (Q i) x)) (torus d) := by
    simpa only [real_inner_comm] using (ibp i).1
  have hRight (i : Fin d) :
      Integrable (fun x => inner ℝ (derivCoord i v x) (Q i x)) (torus d) := by
    simpa only [real_inner_comm] using (ibp i).2.1
  refine ⟨?_, integrable_finsetSum _ (fun i _ => hRight i), ?_⟩
  · simp only [cellDiv, inner_sum]
    exact integrable_finsetSum _ (fun i _ => hLeft i)
  · simp only [cellDiv, inner_sum]
    rw [integral_finsetSum _ (fun i _ => hLeft i),
      integral_finsetSum _ (fun i _ => hRight i), ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [real_inner_comm] using (ibp i).2.2

private theorem periodicTest (hData : TorusSmoothData.Stmt.{0}) (hIBP : TorusInnerIBP.Stmt)
    {A : Coeff d m} {F : Fin d → Field d m} {g u v : Field d m}
    (hA : SmoothCoefficients A) (hF : ∀ i, TorusSmooth (F i)) (hg : TorusSmooth g)
    (hu : TorusSmooth u) (hv : TorusSmooth v)
    (heq : ∀ x, ellipticOp A u x = cellDiv F x + g x) :
    (∫ x, ∑ i, inner ℝ (derivCoord i v x) (flux A u i x) ∂torus d) =
      (∫ x, inner ℝ (v x) (g x) - ∑ i, inner ℝ (derivCoord i v x) (F i x) ∂torus d) := by
  have hf := divPair hIBP hF hv
  have hflux := divPair hIBP (smoothFlux hData hA hu) hv
  have hgInt := smoothPairIntegral hData hv hg
  have hp (x : Point d) :
      -inner ℝ (v x) (cellDiv (flux A u) x) =
        inner ℝ (v x) (cellDiv F x) + inner ℝ (v x) (g x) := by
    rw [← inner_neg_right, ← inner_add_right]
    exact congrArg (inner ℝ (v x)) (heq x)
  have hi := integral_congr_ae (μ := torus d) (Filter.Eventually.of_forall hp)
  rw [integral_neg, integral_add hf.1 hgInt, hflux.2.2, hf.2.2, neg_neg] at hi
  rw [integral_sub hgInt hf.2.1, hi]
  abel

private def normalizedFields (d m : ℕ) : Submodule ℝ (Field d m) where
  carrier := {u | CellUnknown u}
  zero_mem' := by
    exact ⟨⟨contDiff_const, fun _ _ => rfl⟩, integrable_zero _ _ _, integral_zero _ _⟩
  add_mem' := by
    intro u v (hu : CellUnknown u) (hv : CellUnknown v)
    refine ⟨⟨hu.1.1.add hv.1.1, ?_⟩, hu.2.1.add hv.2.1, ?_⟩
    · intro x z
      change u (x + lattice z) + v (x + lattice z) = u x + v x
      rw [hu.1.2 x z, hv.1.2 x z]
    · change (∫ x, u x + v x ∂torus d) = 0
      rw [integral_add hu.2.1 hv.2.1, ← average, ← average, hu.2.2, hv.2.2,
        add_zero]
  smul_mem' := by
    intro c u (hu : CellUnknown u)
    refine ⟨⟨hu.1.1.const_smul c, ?_⟩, hu.2.1.smul c, ?_⟩
    · intro x z
      change c • u (x + lattice z) = c • u x
      rw [hu.1.2 x z]
    · change (∫ x, c • u x ∂torus d) = 0
      rw [integral_smul, ← average, hu.2.2, smul_zero]

private theorem normalizedCoord (hData : TorusSmoothData.Stmt.{0})
    (hAverage : TorusAverageDeriv.Stmt.{0}) {u : Field d m} (hu : CellUnknown u)
    (i : Fin d) : CellUnknown (derivCoord i u) :=
  ⟨smoothCoord hData hu.1 i, hAverage d u hu.1 i⟩

private theorem normalizedDerivs (hData : TorusSmoothData.Stmt.{0})
    (hAverage : TorusAverageDeriv.Stmt.{0}) {u : Field d m} (hu : CellUnknown u)
    (w : List (Fin d)) : CellUnknown (cellDerivs w u) := by
  induction w with
  | nil => exact hu
  | cons i w ih => exact normalizedCoord hData hAverage ih i

/-- Apply the invariant-test estimate on the submodule of smooth normalized fields.
The normalization and cell operator are those of SZ17 L491–498. -/
public theorem TorusPeriodicBounds.of_inputs
    (hData : TorusSmoothData.Stmt.{0}) (hAverage : TorusAverageDeriv.Stmt.{0})
    (hIBP : TorusInnerIBP.Stmt) (hPoincare : TorusPoincare.Stmt)
    (hSobolev : TorusSobolev.Stmt) (hVariational : TorusVariationalBounds.Stmt) :
    TorusPeriodicBounds.Stmt := by
  intro d m k ell M hell hM
  obtain ⟨D, hD, hGrad⟩ := hVariational d m (k + d + 2) ell M hell hM
  obtain ⟨S, hS, hSup⟩ := hSobolev d m k
  have hpi : 0 < (2 * Real.pi)⁻¹ := inv_pos.mpr (by positivity)
  refine ⟨S * ((2 * Real.pi)⁻¹ * D), by positivity, ?_⟩
  dsimp only
  intro A F g u B hEll hA hCoef hF hg hgBound hu heq
  have hInv (v : Field d m) (hv : v ∈ normalizedFields d m) :
      CellUnknown v ∧ ∀ i, derivCoord i v ∈ normalizedFields d m :=
    ⟨hv, normalizedCoord hData hAverage hv⟩
  have hVar : CellVariational A F g u (normalizedFields d m : Set (Field d m)) := by
    intro v hv
    exact periodicTest hData hIBP hA (fun i => (hF i).1) hg hu.1 (hInv v hv).1.1 heq
  have hEst := hGrad A F g B hEll hA hCoef hF hg hgBound _ u hInv hu hVar
  have hLp (w : List (Fin d)) (hw : w.length ≤ k + d + 2) :
      LpBound 2 (torus d) (cellDerivs w u) ((2 * Real.pi)⁻¹ * (D * B)) := by
    obtain ⟨hm, hn⟩ := hPoincare d m _ (normalizedDerivs hData hAverage hu w)
    exact ⟨hm, hn.trans (mul_le_mul_of_nonneg_left (hEst w hw) hpi.le)⟩
  simpa only [mul_assoc] using hSup u _ hu.1 hLp

private theorem smoothMemL2 (hData : TorusSmoothData.Stmt.{0}) {u : Field d m}
    (hu : TorusSmooth u) : MemLp u (exponent 2) (torus d) := by
  rw [show exponent 2 = 2 by simp [exponent]]
  apply (memLp_two_iff_integrable_sq_norm hu.1.continuous.aestronglyMeasurable).2
  simpa only [real_inner_self_eq_norm_sq] using smoothPairIntegral hData hu hu

private theorem cellL2Norm {u : Field d m} (hu : MemLp u (exponent 2) (torus d)) :
    normLp 2 (torus d) u = Real.sqrt (∫ x, ‖u x‖ ^ 2 ∂torus d) := by
  rw [normLp, lpNorm_eq_integral_norm_rpow_toReal (by simp [exponent])
    (by simp [exponent]) hu.aestronglyMeasurable, Real.sqrt_eq_rpow]
  simp [exponent, one_div]

private theorem integralPairAbs {u v : Field d m}
    (hu : MemLp u (exponent 2) (torus d)) (hv : MemLp v (exponent 2) (torus d)) :
    |∫ x, inner ℝ (u x) (v x) ∂torus d| ≤ normLp 2 (torus d) u * normLp 2 (torus d) v := by
  have hexp : exponent 2 = 2 := by simp [exponent]
  have h'u : MemLp u 2 (torus d) := by simpa only [hexp] using hu
  have h'v : MemLp v 2 (torus d) := by simpa only [hexp] using hv
  have heq : (∫ x, inner ℝ (u x) (v x) ∂torus d) =
      inner ℝ (h'u.toLp u) (h'v.toLp v) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h'u.coeFn_toLp, h'v.coeFn_toLp] with x hx hy
    rw [hx, hy]
  rw [heq]
  simpa only [Lp.norm_toLp, toReal_eLpNorm, normLp, hexp] using
    abs_real_inner_le_norm (h'u.toLp u) (h'v.toLp v)

private theorem gradSqIntegrable (hData : TorusSmoothData.Stmt.{0}) {u : Field d m}
    (hu : TorusSmooth u) :
    Integrable (fun x => ∑ i, ‖derivCoord i u x‖ ^ 2) (torus d) :=
  integrable_finsetSum _ fun i _ => by
    simpa only [real_inner_self_eq_norm_sq] using
      smoothPairIntegral hData (smoothCoord hData hu i) (smoothCoord hData hu i)

private theorem coordNormLeGrad (hData : TorusSmoothData.Stmt.{0}) {u : Field d m}
    (hu : TorusSmooth u) (i : Fin d) :
    normLp 2 (torus d) (derivCoord i u) ≤ cellGradNorm u := by
  have hd := smoothCoord hData hu i
  rw [cellL2Norm (smoothMemL2 hData hd), cellGradNorm, average]
  apply Real.sqrt_le_sqrt
  refine integral_mono ?_ (gradSqIntegrable hData hu) fun x => ?_
  · simpa only [real_inner_self_eq_norm_sq] using smoothPairIntegral hData hd hd
  · exact Finset.single_le_sum (fun j _ => sq_nonneg ‖derivCoord j u x‖) (Finset.mem_univ i)

private theorem fluxPairEnergy (A : Coeff d m) (u : Field d m) (x : Point d) :
    (∑ i, inner ℝ (derivCoord i u x) (flux A u i x)) =
      energyForm A x (fun i α => derivCoord i u x α) := by
  unfold energyForm
  congr 1
  ext i
  simp only [PiLp.inner_apply, Real.inner_apply, flux, vec,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Test the periodic equation with the normalized unknown, as in SLN L839–855. -/
public theorem TorusPeriodicEnergy.of_inputs
    (hData : TorusSmoothData.Stmt.{0}) (hIBP : TorusInnerIBP.Stmt)
    (hPoincare : TorusPoincare.Stmt) : TorusPeriodicEnergy.Stmt := by
  intro d m ell A F g u hEll hA hF hg hu heq
  have hd := smoothCoord hData hu.1
  have hTest := periodicTest hData hIBP hA hF hg hu.1 hu.1 heq
  have hFlux := (divPair hIBP (smoothFlux hData hA hu.1) hu.1).2.1
  have hFInt (i : Fin d) := (hIBP d m (F i) u (hF i) hu.1 i).2.1
  have hGInt := smoothPairIntegral hData hu.1 hg
  have hGradInt := gradSqIntegrable hData hu.1
  have hGradNonneg : 0 ≤ average (fun x => ∑ i, ‖derivCoord i u x‖ ^ 2) :=
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hGradSq : cellGradNorm u ^ 2 = average (fun x => ∑ i, ‖derivCoord i u x‖ ^ 2) :=
    Real.sq_sqrt hGradNonneg
  have hLower : ell * cellGradNorm u ^ 2 ≤
      ∫ x, ∑ i, inner ℝ (derivCoord i u x) (flux A u i x) ∂torus d := by
    rw [hGradSq, average, ← integral_const_mul]
    refine integral_mono (hGradInt.const_mul ell) hFlux fun x => ?_
    rw [fluxPairEnergy]
    simpa only [gradientNormSq, EuclideanSpace.real_norm_sq_eq] using
      (hEll.2 x (fun i α => derivCoord i u x α)).1
  have hFi (i : Fin d) : -(∫ x, inner ℝ (derivCoord i u x) (F i x) ∂torus d) ≤
      normLp 2 (torus d) (F i) * cellGradNorm u := by
    calc
      _ ≤ |∫ x, inner ℝ (derivCoord i u x) (F i x) ∂torus d| := neg_le_abs _
      _ ≤ normLp 2 (torus d) (derivCoord i u) * normLp 2 (torus d) (F i) :=
        integralPairAbs (smoothMemL2 hData (hd i)) (smoothMemL2 hData (hF i))
      _ ≤ _ := by
        rw [mul_comm (normLp 2 (torus d) (derivCoord i u))]
        exact mul_le_mul_of_nonneg_left (coordNormLeGrad hData hu.1 i) lpNorm_nonneg
  have hGi : (∫ x, inner ℝ (u x) (g x) ∂torus d) ≤
      (2 * Real.pi)⁻¹ * normLp 2 (torus d) g * cellGradNorm u := by
    calc
      _ ≤ |∫ x, inner ℝ (u x) (g x) ∂torus d| := le_abs_self _
      _ ≤ normLp 2 (torus d) u * normLp 2 (torus d) g :=
        integralPairAbs (smoothMemL2 hData hu.1) (smoothMemL2 hData hg)
      _ ≤ ((2 * Real.pi)⁻¹ * cellGradNorm u) * normLp 2 (torus d) g :=
        mul_le_mul_of_nonneg_right (hPoincare d m u hu).2 lpNorm_nonneg
      _ = _ := by ring
  have hUpper : ell * cellGradNorm u ^ 2 ≤
      ((∑ i, normLp 2 (torus d) (F i)) + (2 * Real.pi)⁻¹ * normLp 2 (torus d) g) *
        cellGradNorm u := by
    rw [hTest, integral_sub hGInt (integrable_finsetSum _ fun i _ => by
      simpa only [real_inner_comm] using hFInt i),
      integral_finsetSum _ (fun i _ => by simpa only [real_inner_comm] using hFInt i),
      sub_eq_add_neg, ← Finset.sum_neg_distrib] at hLower
    rw [add_mul, Finset.sum_mul, add_comm]
    exact hLower.trans (add_le_add hGi (Finset.sum_le_sum fun i _ => hFi i))
  rcases (Real.sqrt_nonneg (average fun x => ∑ i, ‖derivCoord i u x‖ ^ 2)).eq_or_lt with h | h
  · rw [show cellGradNorm u = 0 from h.symm]
    exact mul_nonneg (inv_nonneg.mpr hEll.1.le)
      (add_nonneg (Finset.sum_nonneg fun _ _ => lpNorm_nonneg)
        (mul_nonneg (inv_nonneg.mpr (by positivity)) lpNorm_nonneg))
  · have hE : 0 < cellGradNorm u := h
    rw [sq, ← mul_assoc] at hUpper
    have hc := le_of_mul_le_mul_right hUpper hE
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hEll.1).2 (by simpa only [mul_comm] using hc)

private theorem fluxSub {A : Coeff d m} {u v : Field d m}
    (hu : TorusSmooth u) (hv : TorusSmooth v) (i : Fin d) :
    flux A (u - v) i = flux A u i - flux A v i := by
  funext x
  apply PiLp.ext
  intro α
  have hd (j : Fin d) :
      derivCoord j (u - v) x = derivCoord j u x - derivCoord j v x := by
    unfold derivCoord
    rw [fderiv_sub (hu.1.differentiable (by simp) x) (hv.1.differentiable (by simp) x)]
    rfl
  change (∑ j, ∑ β, A x i j α β * derivCoord j (u - v) x β) =
    (∑ j, ∑ β, A x i j α β * derivCoord j u x β) -
      (∑ j, ∑ β, A x i j α β * derivCoord j v x β)
  simp only [hd, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem ellipticOpSub (hData : TorusSmoothData.Stmt.{0}) {A : Coeff d m}
    {u v : Field d m} (hA : SmoothCoefficients A) (hu : TorusSmooth u) (hv : TorusSmooth v)
    (x : Point d) : ellipticOp A (u - v) x = ellipticOp A u x - ellipticOp A v x := by
  have hd (i : Fin d) :
      derivCoord i (flux A (u - v) i) x =
        derivCoord i (flux A u i) x - derivCoord i (flux A v i) x := by
    rw [fluxSub hu hv]
    unfold derivCoord
    rw [fderiv_sub ((smoothFlux hData hA hu i).1.differentiable (by simp) x)
      ((smoothFlux hData hA hv i).1.differentiable (by simp) x)]
    rfl
  simp only [ellipticOp, hd, Finset.sum_sub_distrib]
  abel

private theorem periodicEqZero (hInv : TorusFourierInversion.Stmt) {u : Field d m}
    (hu : TorusSmooth u) (hZero : u =ᵐ[torus d] 0) : u = 0 := by
  funext x
  apply PiLp.ext
  intro α
  let f : Point d → ℂ := fun y => (u y α : ℂ)
  have hSmooth : TorusSmooth f :=
    ⟨Complex.ofRealCLM.contDiff.comp ((contDiff_piLp 2).1 hu.1 α),
      fun y z => congrArg (fun v : Value m => (v α : ℂ)) (hu.2 y z)⟩
  have hCoeff (z : Fin d → ℤ) : cellCoeff f z = 0 := by
    unfold cellCoeff average
    calc
      _ = ∫ _ : Point d, (0 : ℂ) ∂torus d := by
        apply integral_congr_ae
        filter_upwards [hZero] with y hy
        simp [f, show u y = 0 from hy]
      _ = 0 := integral_zero _ _
  have hSum := hInv d f hSmooth x
  simp only [hCoeff, zero_mul] at hSum
  have hx : f x = 0 := by simpa only [tsum_zero] using hSum.tsum_eq.symm
  change u x α = 0
  simpa [f] using congrArg Complex.re hx

/-- The zero cell mean fixes the additive constant in the homogeneous equation.
See SLN L846–855 and SZ17 L495–498. -/
public theorem TorusPeriodicUnique.of_inputs
    (hData : TorusSmoothData.Stmt.{0}) (hIBP : TorusInnerIBP.Stmt)
    (hPoincare : TorusPoincare.Stmt) (hInv : TorusFourierInversion.Stmt) :
    TorusPeriodicUnique.Stmt := by
  intro d m ell A u v hEll hA hu hv heq
  have hDiff : CellUnknown (u - v) :=
    (normalizedFields d m).sub_mem (show u ∈ normalizedFields d m from hu) hv
  have hSmoothZero : TorusSmooth (0 : Field d m) := ⟨contDiff_const, fun _ _ => rfl⟩
  have hHom (x : Point d) :
      ellipticOp A (u - v) x = cellDiv (fun _ => (0 : Field d m)) x + 0 := by
    rw [ellipticOpSub hData hA hu.1 hv.1, heq x, sub_self, add_zero]
    simp [cellDiv, derivCoord, show (0 : Field d m) = fun _ => 0 from rfl]
  have hEnergy := TorusPeriodicEnergy.of_inputs hData hIBP hPoincare d m ell A
    (fun _ => 0) 0 (u - v) hEll hA (fun _ => hSmoothZero) hSmoothZero hDiff hHom
  have hGrad : cellGradNorm (u - v) = 0 := le_antisymm
    (by simpa [normLp] using hEnergy) (Real.sqrt_nonneg _)
  obtain ⟨hm, hn⟩ := hPoincare d m (u - v) hDiff
  have hNorm : normLp 2 (torus d) (u - v) = 0 :=
    le_antisymm (by simpa only [hGrad, mul_zero] using hn) lpNorm_nonneg
  have hAE : u - v =ᵐ[torus d] 0 :=
    (lpNorm_eq_zero hm (by simp [exponent])).1 hNorm
  exact sub_eq_zero.mp (periodicEqZero hInv hDiff.1 hAE)

end BoundaryLayers
