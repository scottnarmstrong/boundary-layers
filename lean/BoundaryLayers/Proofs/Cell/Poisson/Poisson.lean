/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Cell.Potentials
public import BoundaryLayers.Statements.Cell.Fourier
public import BoundaryLayers.Statements.Cell.Torus
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.PeriodicParts.Main
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! Fourier inversion of the period-one Laplacian (PROOF §4, §7, §8), and the
gradient and skew potentials used in SZ16 L3769–3778 and SLN L1956–2002. -/

open MeasureTheory
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private def laplaceFrequency (z : Fin d → ℤ) : ℝ :=
  ∑ i, (2 * Real.pi * (z i : ℝ)) ^ 2

private theorem symbol_coord (z : Fin d → ℤ) (i : Fin d) :
    cellSymbol z (basis i) = ((2 * Real.pi * (z i : ℝ) : ℝ) : ℂ) * Complex.I := by
  simp [cellSymbol, basis, EuclideanSpace.inner_single_right, lattice, vec]

private theorem sum_symbol_sq (z : Fin d → ℤ) :
    ∑ i, cellSymbol z (basis i) ^ 2 = -(laplaceFrequency z : ℂ) := by
  simp only [laplaceFrequency, Complex.ofReal_sum, Complex.ofReal_pow]
  simp only [symbol_coord, mul_pow, Complex.I_sq, mul_neg, mul_one, Finset.sum_neg_distrib]

private theorem one_le_laplaceFrequency {z : Fin d → ℤ} (hz : z ≠ 0) :
    1 ≤ laplaceFrequency z := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  have hi' : (1 : ℝ) ≤ |(z i : ℝ)| := by
    exact_mod_cast (Int.one_le_abs hi)
  have hπ : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have h : 1 ≤ |2 * Real.pi * (z i : ℝ)| := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    exact one_le_mul_of_one_le_of_one_le hπ hi'
  calc
    1 ≤ (2 * Real.pi * (z i : ℝ)) ^ 2 := by nlinarith [sq_abs (2 * Real.pi * (z i : ℝ))]
    _ ≤ laplaceFrequency z :=
      Finset.single_le_sum (f := fun j => (2 * Real.pi * (z j : ℝ)) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)

private def poissonMode (g : Point d → ℂ) (z : Fin d → ℤ) : ℂ :=
  if z = 0 then 0 else cellCoeff g z / -(laplaceFrequency z : ℂ)

private theorem norm_poissonMode_le (g : Point d → ℂ) (z : Fin d → ℤ) :
    ‖poissonMode g z‖ ≤ ‖cellCoeff g z‖ := by
  classical
  by_cases hz : z = 0
  · simp [poissonMode, hz]
  · have h := one_le_laplaceFrequency hz
    rw [poissonMode, ite_eq_right hz, norm_div, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by linarith : 0 ≤ laplaceFrequency z)]
    exact div_le_self (norm_nonneg _) h

private theorem coeff_zero (u : Point d → ℂ) : cellCoeff u 0 = average u := by
  simp [cellCoeff, cellCharacter, UnitAddTorus.mFourier_zero]

private theorem poissonMode_mul (g : Point d → ℂ) (hg : average g = 0)
    (z : Fin d → ℤ) : -(laplaceFrequency z : ℂ) * poissonMode g z = cellCoeff g z := by
  classical
  by_cases hz : z = 0
  · subst z
    simp [poissonMode, coeff_zero, hg]
  · have h : laplaceFrequency z ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one
      (one_le_laplaceFrequency hz))
    have hc : -(laplaceFrequency z : ℂ) ≠ 0 := by exact_mod_cast neg_ne_zero.mpr h
    rw [poissonMode, ite_eq_right hz, ← mul_div_assoc, mul_comm _ (cellCoeff g z), mul_div_cancel_right₀ _ hc]

section Calculus

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem smooth_map (L : E →L[ℝ] F) {u : Point d → E} (hu : TorusSmooth u) :
    TorusSmooth (fun x => L (u x)) :=
  ⟨L.contDiff.comp hu.1, fun x z => congrArg L (hu.2 x z)⟩

private theorem deriv_map (L : E →L[ℝ] F) {u : Point d → E} (hu : Differentiable ℝ u)
    (i : Fin d) :
    derivCoord i (fun x => L (u x)) = fun x => L (derivCoord i u x) := by
  funext x
  exact congrArg (fun T : Point d →L[ℝ] F => T (basis i))
    ((L.hasFDerivAt.comp x (hu x).hasFDerivAt).fderiv)

private theorem jet_map [CompleteSpace E] (hs : TorusSmoothData.Stmt.{0})
    (L : E →L[ℝ] F) {u : Point d → E} (hu : TorusSmooth u) (w : List (Fin d)) :
    cellDerivs w (fun x => L (u x)) = fun x => L (cellDerivs w u x) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [cellDerivs, ih]
    exact deriv_map L (((hs d u hu).1 w).1.1.differentiable (by simp)) i

private abbrev laplace (u : Point d → E) : Point d → E :=
  cellDiv (fun i => derivCoord i u)

private theorem laplace_map [CompleteSpace E] (hs : TorusSmoothData.Stmt.{0})
    (L : E →L[ℝ] F) {u : Point d → E} (hu : TorusSmooth u) :
    laplace (fun x => L (u x)) = fun x => L (laplace u x) := by
  funext x
  simp only [laplace, cellDiv, map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    congrFun (jet_map hs L hu [i, i]) x

private theorem smooth_sum {ι : Type*} (s : Finset ι) {u : ι → Point d → E}
    (hu : ∀ i ∈ s, TorusSmooth (u i)) : TorusSmooth (fun x => ∑ i ∈ s, u i x) :=
  ⟨ContDiff.sum (fun i hi => (hu i hi).1),
    fun x z => Finset.sum_congr rfl fun i hi => (hu i hi).2 x z⟩

end Calculus

private theorem coeff_laplace (hs : TorusSmoothData.Stmt.{0}) (hc : TorusCharacterCalc.Stmt)
    (hd : TorusFourierDerivative.Stmt) {u : Point d → ℂ} (hu : TorusSmooth u)
    (z : Fin d → ℤ) :
    cellCoeff (laplace u) z = -(laplaceFrequency z : ℂ) * cellCoeff u z := by
  have hInt (i : Fin d) : Integrable (fun x =>
      cellCharacter (-z) x * cellDerivs [i, i] u x) (torus d) := by
    have h1 := (hc d (-z)).1
    have h2 := ((hs d u hu).1 [i, i]).1
    have h : TorusSmooth (fun x => cellCharacter (-z) x * cellDerivs [i, i] u x) :=
      ⟨h1.1.mul h2.1, fun x j => by simp only [h1.2 x j, h2.2 x j]⟩
    exact ((hs d _ h).1 []).2
  change (∫ x, cellCharacter (-z) x * (∑ i, cellDerivs [i, i] u x) ∂torus d) = _
  simp only [Finset.mul_sum, integral_finsetSum _ (fun i _ => hInt i)]
  rw [← sum_symbol_sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  change cellCoeff (derivCoord i (derivCoord i u)) z = _
  calc
    _ = cellSymbol z (basis i) * cellCoeff (derivCoord i u) z :=
      hd d (derivCoord i u) ((hs d u hu).1 [i]).1 (basis i) z
    _ = cellSymbol z (basis i) * (cellSymbol z (basis i) * cellCoeff u z) :=
      congrArg (cellSymbol z (basis i) * ·) (hd d u hu (basis i) z)
    _ = _ := by rw [pow_two, mul_assoc]

private theorem eq_of_coeff_eq (hi : TorusFourierInversion.Stmt) {u v : Point d → ℂ}
    (hu : TorusSmooth u) (hv : TorusSmooth v) (h : ∀ z, cellCoeff u z = cellCoeff v z) :
    u = v := by
  funext x
  have hu' := hi d u hu x
  simp only [h] at hu'
  exact hu'.unique (hi d v hv x)

private theorem scalar_laplace_unique (hs : TorusSmoothData.Stmt.{0})
    (hc : TorusCharacterCalc.Stmt) (hd : TorusFourierDerivative.Stmt)
    (hi : TorusFourierInversion.Stmt) {u v : Point d → ℂ}
    (hu : TorusSmooth u) (hv : TorusSmooth v) (hm : average u = average v)
    (he : laplace u = laplace v) : u = v := by
  classical
  apply eq_of_coeff_eq hi hu hv
  intro z
  by_cases hz : z = 0
  · subst z
    simpa only [coeff_zero] using hm
  · have h : laplaceFrequency z ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_laplaceFrequency hz))
    have hc' : -(laplaceFrequency z : ℂ) ≠ 0 := by exact_mod_cast neg_ne_zero.mpr h
    apply mul_left_cancel₀ hc'
    rw [← coeff_laplace hs hc hd hu, ← coeff_laplace hs hc hd hv, he]

private theorem symbol_product_le (z : Fin d → ℤ) (w : List (Fin d)) :
    ‖(w.map (fun i => cellSymbol z (basis i))).prod‖ ≤
      (2 * Real.pi * cellWeight z) ^ w.length := by
  have hs (i : Fin d) : ‖cellSymbol z (basis i)‖ ≤ 2 * Real.pi * cellWeight z := by
    have hπ : 0 ≤ 2 * Real.pi := by positivity
    rw [symbol_coord, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg hπ]
    apply mul_le_mul_of_nonneg_left _ hπ
    exact (PiLp.norm_apply_le (lattice z) i).trans (by unfold cellWeight; linarith)
  induction w with
  | nil => simp
  | cons i w ih =>
    simpa only [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ'] using
      mul_le_mul (hs i) ih (norm_nonneg _) ((norm_nonneg _).trans (hs i))

private theorem synthesis_jet_bound (hc : TorusCharacterCalc.Stmt) (g : Point d → ℂ)
    (u : Point d → ℂ)
    (hseries : ∀ w : List (Fin d), ∀ x,
      HasSum (fun z => poissonMode g z * (w.map (fun i => cellSymbol z (basis i))).prod *
        cellCharacter z x) (cellDerivs w u x))
    (k : ℕ) (D B : ℝ)
    (hs : Summable (fun z => cellWeight z ^ k * ‖cellCoeff g z‖))
    (hbound : ∑' z, cellWeight z ^ k * ‖cellCoeff g z‖ ≤ D * B) :
    CellJetBound k ((2 * Real.pi) ^ k * D * B) u := by
  intro w hw x
  have hπ : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have h := (hseries w x).norm_le_of_bounded (hs.hasSum.mul_left ((2 * Real.pi) ^ k))
    (fun z => by
      have hweight : 1 ≤ cellWeight z := by unfold cellWeight; linarith [norm_nonneg (lattice z)]
      rw [norm_mul, norm_mul, (hc d z).2.1 x, mul_one]
      calc
        _ ≤ ‖cellCoeff g z‖ * (2 * Real.pi * cellWeight z) ^ w.length :=
          mul_le_mul (norm_poissonMode_le g z) (symbol_product_le z w)
            (norm_nonneg _) (norm_nonneg _)
        _ ≤ ‖cellCoeff g z‖ * (2 * Real.pi * cellWeight z) ^ k :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hπ hweight) hw) (norm_nonneg _)
        _ = _ := by rw [mul_pow]; ring)
  calc
    ‖cellDerivs w u x‖ ≤ (2 * Real.pi) ^ k * ∑' z, cellWeight z ^ k * ‖cellCoeff g z‖ := h
    _ ≤ (2 * Real.pi) ^ k * (D * B) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by rw [mul_assoc]

private theorem scalar_poisson (hs : TorusSmoothData.Stmt.{0}) (hc : TorusCharacterCalc.Stmt)
    (hd : TorusFourierDerivative.Stmt) (hi : TorusFourierInversion.Stmt)
    (hy : TorusFourierSynthesis.Stmt)
    (D : ℕ → ℝ) (hD : ∀ k (g : Point d → ℂ) (B : ℝ), TorusSmooth g →
      CellJetBound (k + d + 2) B g →
      Summable (fun z => cellWeight z ^ k * ‖cellCoeff g z‖) ∧
        ∑' z, cellWeight z ^ k * ‖cellCoeff g z‖ ≤ D k * B)
    (g : Point d → ℂ) (hg : TorusSmooth g) (hm : average g = 0) :
    ∃ u : Point d → ℂ, TorusSmooth u ∧ average u = 0 ∧ laplace u = g ∧
      ∀ k B, CellJetBound (k + d + 2) B g →
        CellJetBound k ((2 * Real.pi) ^ k * D k * B) u := by
  classical
  have hsum (k : ℕ) : Summable (fun z => cellWeight z ^ k * ‖poissonMode g z‖) := by
    obtain ⟨B, _, hB⟩ := (hs d g hg).2 (k + d + 2)
    refine (hD k g B hg hB).1.of_nonneg_of_le ?_ ?_
    · intro z
      unfold cellWeight
      positivity
    · intro z
      exact mul_le_mul_of_nonneg_left (norm_poissonMode_le g z) (by unfold cellWeight; positivity)
  obtain ⟨hu, hcoeff, hseries⟩ := hy d (poissonMode g) hsum
  refine ⟨_, hu, ?_, ?_, fun k B hB => ?_⟩
  · simpa only [coeff_zero, poissonMode, ite_true] using hcoeff 0
  · apply eq_of_coeff_eq hi (smooth_sum Finset.univ fun i _ => ((hs d _ hu).1 [i, i]).1) hg
    intro z
    exact (coeff_laplace hs hc hd hu z).trans (by rw [hcoeff, poissonMode_mul g hm])
  · exact synthesis_jet_bound hc g _ hseries k (D k) B (hD k g B hg hB).1 (hD k g B hg hB).2

private def complexCoord (a : Fin m) : Value m →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ => ℝ) a)

private theorem jet_complexCoord (hs : TorusSmoothData.Stmt.{0}) (a : Fin m)
    {g : Field d m} (hg : TorusSmooth g) {k : ℕ} {B : ℝ} (hB : CellJetBound k B g) :
    CellJetBound k B (fun x => complexCoord a (g x)) := by
  intro w hw x
  rw [jet_map hs _ hg]
  change ‖((cellDerivs w g x a : ℝ) : ℂ)‖ ≤ B
  rw [Complex.norm_real]
  exact (PiLp.norm_apply_le (cellDerivs w g x) a).trans (hB w hw x)

private theorem norm_le_sum_coord (v : Value m) : ‖v‖ ≤ ∑ a, ‖v a‖ := by
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  calc
    ‖v‖ = ‖∑ a, v a • b a‖ := congrArg norm (b.sum_repr v).symm
    _ ≤ ∑ a, ‖v a • b a‖ := norm_sum_le _ _
    _ = _ := by simp [norm_smul, b.norm_eq_one]

private theorem field_laplace_unique (hs : TorusSmoothData.Stmt.{0})
    (hc : TorusCharacterCalc.Stmt) (hd : TorusFourierDerivative.Stmt)
    (hi : TorusFourierInversion.Stmt) {u v : Field d m}
    (hu : CellUnknown u) (hv : CellUnknown v) (he : cellLaplacian u = cellLaplacian v) :
    u = v := by
  funext x
  ext a
  have h (t : Field d m) (ht : CellUnknown t) :
      average (fun y => complexCoord a (t y)) = 0 := by
    rw [average, (complexCoord a).integral_comp_comm ht.2.1]
    change complexCoord a (average t) = 0
    rw [ht.2.2, map_zero]
  have he' := scalar_laplace_unique hs hc hd hi (smooth_map (complexCoord a) hu.1)
    (smooth_map (complexCoord a) hv.1) ((h u hu).trans (h v hv).symm) (by
      rw [laplace_map hs _ hu.1, laplace_map hs _ hv.1]
      change (fun y => complexCoord a (cellLaplacian u y)) =
        fun y => complexCoord a (cellLaplacian v y)
      rw [he])
  exact congrArg Complex.re (congrFun he' x)

/-- PROOF §4 and §8, and SLN L1969–1979. Invert the positive-divergence Laplacian on
nonzero modes and use the zero mode to normalize the solution. -/
public theorem TorusPoisson.of_inputs (hd : TorusFourierDerivative.Stmt)
    (hdec : TorusFourierDecay.Stmt) (hi : TorusFourierInversion.Stmt)
    (hy : TorusFourierSynthesis.Stmt) : TorusPoisson.Stmt := by
  have hs := TorusSmoothData.proof.{0}
  have hc := TorusCharacterCalc.proof
  intro d m
  choose D hpos hD using fun k => hdec d k
  refine ⟨fun k => ((m : ℝ) + 1) * ((2 * Real.pi) ^ k * D k), fun k => ?_, ?_⟩
  · have := hpos k
    positivity
  intro g hg
  have hex (a : Fin m) := scalar_poisson hs hc hd hi hy D hD (fun x => complexCoord a (g x))
    (smooth_map (complexCoord a) hg.1) (by
      rw [average, (complexCoord a).integral_comp_comm hg.2.1]
      change complexCoord a (average g) = 0
      rw [hg.2.2, map_zero])
  choose U hUs hUm hUl hUb using hex
  let u : Field d m := fun x => vec fun a => (U a x).re
  have hu : TorusSmooth u := by
    refine ⟨(contDiff_piLp 2).2 (fun a => ?_), fun x z => ?_⟩
    · exact (smooth_map Complex.reCLM (hUs a)).1
    · ext a
      exact congrArg Complex.re ((hUs a).2 x z)
  have huInt : Integrable u (torus d) := ((hs d u hu).1 []).2
  have huMean : average u = 0 := by
    ext a
    let L : Value m →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) a
    change L (average u) = 0
    rw [average, ← L.integral_comp_comm huInt]
    change average (fun x => Complex.reCLM (U a x)) = 0
    have hInt : Integrable (U a) (torus d) := ((hs d (U a) (hUs a)).1 []).2
    rw [average, Complex.reCLM.integral_comp_comm hInt]
    change Complex.reCLM (average (U a)) = 0
    rw [hUm a, map_zero]
  have huLap : cellLaplacian u = g := by
    funext x
    ext a
    let L : Value m →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) a
    change L (laplace u x) = g x a
    rw [← congrFun (laplace_map hs L hu) x]
    change laplace (fun y => Complex.reCLM (U a y)) x = g x a
    rw [laplace_map hs _ (hUs a), hUl a]
    rfl
  refine ⟨u, ⟨hu, huInt, huMean⟩, huLap,
    fun v hv hvl => field_laplace_unique hs hc hd hi hv ⟨hu, huInt, huMean⟩
      (hvl.trans huLap.symm), ?_⟩
  intro k B hB w hw x
  let M := (2 * Real.pi) ^ k * D k
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB [] (by simp) (0 : Point d))
  have hM : 0 ≤ M := by
    have := hpos k
    unfold M
    positivity
  have hcoord (a : Fin m) : ‖cellDerivs w u x a‖ ≤ M * B := by
    let L : Value m →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) a
    change ‖L (cellDerivs w u x)‖ ≤ M * B
    rw [← congrFun (jet_map hs L hu w) x]
    change ‖cellDerivs w (fun y => Complex.reCLM (U a y)) x‖ ≤ M * B
    rw [jet_map hs _ (hUs a)]
    exact (Complex.abs_re_le_norm _).trans (hUb a k B (jet_complexCoord hs a hg.1 hB) w hw x)
  calc
    ‖cellDerivs w u x‖ ≤ ∑ a, ‖cellDerivs w u x a‖ := norm_le_sum_coord _
    _ ≤ ∑ _a : Fin m, M * B := Finset.sum_le_sum fun a _ => hcoord a
    _ = (m : ℝ) * (M * B) := by simp
    _ ≤ ((m : ℝ) + 1) * (M * B) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hM hB0)
    _ = _ := (mul_assoc _ _ _).symm

private theorem unknown_deriv {u : Field d m}
    (hu : TorusSmooth u) (i : Fin d) : CellUnknown (derivCoord i u) :=
  ⟨((TorusSmoothData.proof d u hu).1 [i]).1, TorusAverageDeriv.proof d u hu i⟩

private theorem jet_deriv (u : Field d m) (w : List (Fin d)) (i : Fin d) :
    cellDerivs w (derivCoord i u) = cellDerivs (w ++ [i]) u := by
  induction w with
  | nil => rfl
  | cons j w ih => simp only [cellDerivs, List.cons_append, ih]

private theorem potential_deriv_bound {g u : Field d m} {C : ℕ → ℝ}
    (h : ∀ k B, CellJetBound (k + d + 2) B g → CellJetBound k (C k * B) u)
    {k : ℕ} {B : ℝ} (hg : CellJetBound (k + d + 3) B g) (i : Fin d) :
    CellJetBound k (C (k + 1) * B) (derivCoord i u) := by
  intro w hw x
  rw [jet_deriv]
  have horders : k + 1 + d + 2 = k + d + 3 := by omega
  exact h (k + 1) B (horders ▸ hg) (w ++ [i]) (by simpa using hw) x

/-- PROOF §8.2 and SZ16 L3769–3778. The gradient of the Poisson solution gives
a normalized periodic primitive for the volume pairing. -/
public theorem TorusMeanZeroDivergence.of_inputs (hd : TorusFourierDerivative.Stmt)
    (hdec : TorusFourierDecay.Stmt) (hi : TorusFourierInversion.Stmt)
    (hy : TorusFourierSynthesis.Stmt) : TorusMeanZeroDivergence.Stmt := by
  intro d m
  obtain ⟨C, hC, hsolve⟩ := TorusPoisson.of_inputs hd hdec hi hy d m
  refine ⟨fun k => C (k + 1), fun k => hC (k + 1), fun g hg => ?_⟩
  obtain ⟨u, hu, hLap, _, hB⟩ := hsolve g hg
  exact ⟨fun i => derivCoord i u, fun i => unknown_deriv hu.1 i, hLap,
    fun _ _ hgB i => potential_deriv_bound hB hgB i⟩

private theorem deriv_comm {u : Field d m} (hu : TorusSmooth u) (i j : Fin d) :
    derivCoord i (derivCoord j u) = derivCoord j (derivCoord i u) := by
  let ev (k : Fin d) : (Point d →L[ℝ] Value m) →L[ℝ] Value m :=
    ContinuousLinearMap.apply ℝ (Value m) (basis k)
  have hDiff : Differentiable ℝ (fderiv ℝ u) :=
    (hu.1.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have h (i j : Fin d) : derivCoord i (derivCoord j u) =
      fun x => ev j (fderiv ℝ (fderiv ℝ u) x (basis i)) :=
    deriv_map (ev j) hDiff i
  rw [h i j, h j i]
  funext x
  exact (hu.1.contDiffAt.isSymmSndFDerivAt (by simp)).eq (basis i) (basis j)

private theorem deriv_sum {Z : Fin d → Field d m}
    (hZ : ∀ j, Differentiable ℝ (Z j)) (i : Fin d) :
    derivCoord i (fun x => ∑ j, Z j x) = fun x => ∑ j, derivCoord i (Z j) x := by
  funext x
  unfold derivCoord
  rw [fderiv_fun_sum (fun j _ => hZ j x)]
  exact map_sum (ContinuousLinearMap.apply ℝ (Value m) (basis i)) _ _

private theorem laplace_deriv {u : Field d m} (hu : TorusSmooth u) (i : Fin d) :
    laplace (derivCoord i u) = derivCoord i (laplace u) := by
  have hs := (TorusSmoothData.proof d u hu).1
  change laplace (derivCoord i u) =
    derivCoord i (fun x => ∑ j, derivCoord j (derivCoord j u) x)
  rw [deriv_sum (Z := fun j => derivCoord j (derivCoord j u))
    (fun j => (hs [j, j]).1.1.differentiable (by simp))]
  funext x
  refine Finset.sum_congr rfl fun j _ => ?_
  change derivCoord j (derivCoord j (derivCoord i u)) x =
    derivCoord i (derivCoord j (derivCoord j u)) x
  have hj : TorusSmooth (derivCoord j u) := (hs [j]).1
  rw [deriv_comm hu j i, deriv_comm hj j i]

private theorem laplace_div {U : Fin d → Field d m} (hU : ∀ i, TorusSmooth (U i)) :
    cellLaplacian (cellDiv U) = cellDiv (fun i => cellLaplacian (U i)) := by
  have hDiff (i : Fin d) (w : List (Fin d)) : Differentiable ℝ (cellDerivs w (U i)) :=
    (((TorusSmoothData.proof d (U i) (hU i)).1 w).1.1).differentiable (by simp)
  funext x
  change (∑ j, derivCoord j (derivCoord j (fun y => ∑ i, derivCoord i (U i) y)) x) =
    ∑ i, derivCoord i (laplace (U i)) x
  calc
    _ = ∑ j, ∑ i, derivCoord j (derivCoord j (derivCoord i (U i))) x := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [deriv_sum (Z := fun i => derivCoord i (U i)) (fun i => hDiff i [i]) j,
        deriv_sum (Z := fun i => derivCoord j (derivCoord i (U i)))
          (fun i => hDiff i [j, i]) j]
    _ = ∑ i, laplace (derivCoord i (U i)) x := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i _ => congrFun (laplace_deriv (hU i) i) x

private theorem unknown_sub {u v : Field d m} (hu : CellUnknown u) (hv : CellUnknown v) :
    CellUnknown (u - v) := by
  refine ⟨⟨hu.1.1.sub hv.1.1, fun x z => ?_⟩, hu.2.1.sub hv.2.1, ?_⟩
  · simp only [Pi.sub_apply, hu.1.2 x z, hv.1.2 x z]
  · change (∫ x, u x - v x ∂torus d) = 0
    rw [integral_sub hu.2.1 hv.2.1]
    change average u - average v = 0
    rw [hu.2.2, hv.2.2, sub_zero]

private theorem deriv_sub {u v : Field d m} (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (i : Fin d) : derivCoord i (u - v) = derivCoord i u - derivCoord i v := by
  funext x
  simp only [derivCoord, fderiv_sub (hu x) (hv x), sub_apply, Pi.sub_apply]

private theorem jet_sub {u v : Field d m} (hu : TorusSmooth u) (hv : TorusSmooth v)
    (w : List (Fin d)) : cellDerivs w (u - v) = cellDerivs w u - cellDerivs w v := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [cellDerivs, ih]
    exact deriv_sub (((TorusSmoothData.proof d u hu).1 w).1.1.differentiable (by simp))
      (((TorusSmoothData.proof d v hv).1 w).1.1.differentiable (by simp)) i

private theorem div_deriv_skew {U : Fin d → Field d m} (hU : ∀ i, TorusSmooth (U i))
    (i : Fin d) :
    cellDiv (fun j => derivCoord j (U i) - derivCoord i (U j)) =
      cellLaplacian (U i) - derivCoord i (cellDiv U) := by
  have hDiff (i j : Fin d) : Differentiable ℝ (derivCoord j (U i)) :=
    (((TorusSmoothData.proof d (U i) (hU i)).1 [j]).1.1).differentiable (by simp)
  funext x
  change (∑ j, derivCoord j (derivCoord j (U i) - derivCoord i (U j)) x) =
    (∑ j, derivCoord j (derivCoord j (U i)) x) -
      derivCoord i (fun y => ∑ j, derivCoord j (U j) y) x
  rw [deriv_sum (fun j => hDiff j j)]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [deriv_sub (hDiff i j) (hDiff j i), Pi.sub_apply, deriv_comm (hU j) j i]

private theorem div_normalized {U : Fin d → Field d m}
    (hU : ∀ i, TorusSmooth (U i)) : CellUnknown (cellDiv U) := by
  have h (i : Fin d) := unknown_deriv (hU i) i
  refine ⟨smooth_sum Finset.univ (fun i _ => (h i).1),
    integrable_finsetSum Finset.univ (fun i _ => (h i).2.1), ?_⟩
  change (∫ x, ∑ i, derivCoord i (U i) x ∂torus d) = 0
  rw [integral_finsetSum _ (fun i _ => (h i).2.1)]
  exact Finset.sum_eq_zero fun i _ => (h i).2.2

private theorem zero_unknown : CellUnknown (0 : Field d m) :=
  ⟨⟨contDiff_const, fun _ _ => rfl⟩, integrable_zero _ _ _, integral_zero _ _⟩

private theorem deriv_zero (i : Fin d) : derivCoord i (0 : Field d m) = 0 := by
  funext x
  change fderiv ℝ (0 : Field d m) x (basis i) = 0
  simp

private theorem laplace_zero : cellLaplacian (0 : Field d m) = 0 := by
  funext x
  simp [cellLaplacian, cellDiv, deriv_zero]

/-- SLN L1956–2002 and SZ16 L736–753, L3510–3524. The skew potential is the
antisymmetrized gradient of the row of normalized Poisson solutions. -/
public theorem TorusSkewPotential.of_inputs (hd : TorusFourierDerivative.Stmt)
    (hdec : TorusFourierDecay.Stmt) (hi : TorusFourierInversion.Stmt)
    (hy : TorusFourierSynthesis.Stmt) : TorusSkewPotential.Stmt := by
  intro d m
  obtain ⟨C, hC, hsolve⟩ := TorusPoisson.of_inputs hd hdec hi hy d m
  refine ⟨fun k => 2 * C (k + 1), fun k => mul_pos two_pos (hC (k + 1)), ?_⟩
  intro b hb hbDiv
  choose U hU hULap _ hUB using fun i => hsolve (b i) (hb i)
  have hUs (i : Fin d) := (hU i).1
  have hLapDiv : cellLaplacian (cellDiv U) = 0 :=
    (laplace_div hUs).trans ((congrArg cellDiv (funext hULap)).trans hbDiv)
  obtain ⟨u₀, _, _, huniq, _⟩ := hsolve 0 zero_unknown
  have hDiv : cellDiv U = 0 :=
    (huniq _ (div_normalized hUs) hLapDiv).trans (huniq _ zero_unknown laplace_zero).symm
  let Z (i j : Fin d) := derivCoord i (U j)
  have hZ (i j : Fin d) : CellUnknown (Z i j) := unknown_deriv (hUs j) i
  refine ⟨fun j i => Z j i - Z i j, fun j i => ⟨unknown_sub (hZ j i) (hZ i j), ?_⟩,
    fun i => ?_, ?_⟩
  · exact (neg_sub _ _).symm
  · change cellDiv (fun j => derivCoord j (U i) - derivCoord i (U j)) = b i
    rw [div_deriv_skew hUs, hDiv, hULap i]
    simp [deriv_zero]
  · intro k B hB j i w hw x
    rw [jet_sub (hZ j i).1 (hZ i j).1, Pi.sub_apply]
    calc
      _ ≤ ‖cellDerivs w (Z j i) x‖ + ‖cellDerivs w (Z i j) x‖ := norm_sub_le _ _
      _ ≤ C (k + 1) * B + C (k + 1) * B := add_le_add
        (potential_deriv_bound (hUB i) (hB i) j w hw x)
        (potential_deriv_bound (hUB j) (hB j) i w hw x)
      _ = _ := by ring

end BoundaryLayers
