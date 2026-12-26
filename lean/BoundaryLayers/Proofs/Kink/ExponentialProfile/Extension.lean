/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Kink.Profiles
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space

/-! Exponential comparison profile for the example.
The projected derivatives use the inward depth convention of SZ17 L565–605. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff RealInnerProductSpace

noncomputable section

namespace BoundaryLayers

private theorem periodicJetBound {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f 1) (r : ℕ) :
    ∃ M ≥ (0 : ℝ), ∀ x, ‖iteratedFDeriv ℝ r f x‖ ≤ M := by
  have hper : Function.Periodic (iteratedDeriv r f) 1 := by
    intro x
    rw [← congrFun (iteratedDeriv_comp_add_const (f := f) (n := r) (s := 1)) x]
    rw [show (fun z : ℝ => f (z + 1)) = f from funext hp]
  have hc : Continuous (iteratedDeriv r f) :=
    hf.continuous_iteratedDeriv r (by simp)
  obtain ⟨M, hM⟩ := (hper.isBounded_of_continuous one_ne_zero hc).exists_norm_le
  refine ⟨max 0 M, le_max_left _ _, fun x => ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact (hM _ (mem_range_self x)).trans (le_max_right _ _)

private theorem compJetBound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L : X →L[ℝ] ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (r : ℕ) (x : X) :
    ‖iteratedFDeriv ℝ r (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ r f (L x)‖ * ‖L‖ ^ r := by
  rw [L.iteratedFDeriv_comp_right hf x (by simp)]
  simpa using ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ r f (L x)) (fun _ : Fin r => L)

variable {d : ℕ}

private def phaseCoord (i : Fin d) : Point d × ℝ →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ _ _)

private def depthCoord : Point d × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ _ _

private def scalarProfile (i : Fin d) (c : ℝ) (f : ℝ → ℝ) (z : Point d × ℝ) : ℝ :=
  f (z.1 i) * Real.exp (c * z.2)

private theorem scalarProfile_smooth (i : Fin d) (c : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (scalarProfile i c f) := by
  exact (hf.comp (phaseCoord i).contDiff).mul
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).comp depthCoord.contDiff)

private theorem scalarProfile_jetBound (i : Fin d) (c : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f 1) (r : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ z, ‖iteratedFDeriv ℝ r (scalarProfile i c f) z‖ ≤
      C * Real.exp (c * z.2) := by
  choose M hM hb using periodicJetBound hf hp
  let L := phaseCoord i
  let T : Point d × ℝ →L[ℝ] ℝ := depthCoord
  let e := fun t : ℝ => Real.exp (c * t)
  have he : ContDiff ℝ ∞ e := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  let C := ∑ j ∈ Finset.range (r + 1),
    (r.choose j : ℝ) * (M j * ‖L‖ ^ j) * (‖c‖ ^ (r - j) * ‖T‖ ^ (r - j))
  refine ⟨C, Finset.sum_nonneg (fun j _ => by have := hM j; positivity), fun z => ?_⟩
  have hphase (j : ℕ) : ‖iteratedFDeriv ℝ j (f ∘ L) z‖ ≤ M j * ‖L‖ ^ j :=
    (compJetBound L hf j z).trans (mul_le_mul_of_nonneg_right (hb j (L z)) (by positivity))
  have hdepth (j : ℕ) : ‖iteratedFDeriv ℝ j (e ∘ T) z‖ ≤
      (‖c‖ ^ j * ‖T‖ ^ j) * Real.exp (c * z.2) := by
    refine (compJetBound T he j z).trans_eq ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    simp only [e, iteratedDeriv_exp_const_mul, norm_mul, norm_pow, Real.norm_eq_abs,
      abs_of_nonneg (Real.exp_nonneg _)]
    rw [show T z = z.2 from rfl]
    ring
  calc
    ‖iteratedFDeriv ℝ r (scalarProfile i c f) z‖ ≤
        ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) *
          ‖iteratedFDeriv ℝ j (f ∘ L) z‖ * ‖iteratedFDeriv ℝ (r - j) (e ∘ T) z‖ :=
      norm_iteratedFDeriv_mul_le (hf.comp L.contDiff) (he.comp T.contDiff) z (by simp)
    _ ≤ C * Real.exp (c * z.2) := by
      unfold C
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      rw [mul_assoc ((r.choose j : ℝ) * (M j * ‖L‖ ^ j))]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hphase j) (by positivity))
        (hdepth (r - j)) (norm_nonneg _) (by have := hM j; positivity)

private theorem expDepth_memLp (c : ℝ) (hc : c < 0) :
    MemLp (fun z : Point d × ℝ => Real.exp (c * z.2)) 2 (cylinderMeasure d) := by
  let : IsFiniteMeasure (torus d) := ⟨by rw [(TorusQuotientMeasure.proof d).2]; simp⟩
  have h : IntegrableOn (fun t : ℝ => Real.exp ((2 * c) * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hm : Continuous (fun z : Point d × ℝ => Real.exp (c * z.2)) := by fun_prop
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
  have hprod := h.comp_snd (torus d)
  refine hprod.congr (ae_of_all _ fun z => ?_)
  dsimp only
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

private theorem profile_memLp (i : Fin d) (c : ℝ) (hc : c < 0) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f 1) (A : ℝ →L[ℝ] Value 1)
    (r : ℕ) : MemLp (iteratedFDeriv ℝ r (A ∘ scalarProfile i c f)) 2 (cylinderMeasure d) := by
  obtain ⟨C, hC, hb⟩ := scalarProfile_jetBound i c hf hp r
  have hs := scalarProfile_smooth i c hf
  have hm := (A.contDiff.comp hs).continuous_iteratedFDeriv (m := r) (by simp)
  have hmajor := (expDepth_memLp (d := d) c hc).const_smul (‖A‖ * C)
  refine hmajor.mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  calc
    ‖iteratedFDeriv ℝ r (A ∘ scalarProfile i c f) z‖ ≤
        ‖A‖ * ‖iteratedFDeriv ℝ r (scalarProfile i c f) z‖ :=
      A.norm_iteratedFDeriv_comp_left hs.contDiffAt (by simp)
    _ ≤ (‖A‖ * C) * Real.exp (c * z.2) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hb z) (norm_nonneg _)

private def scalarEmbed : ℝ →L[ℝ] Value 1 :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (vec fun _ : Fin 1 => (1 : ℝ))

private theorem scalarEmbed_apply (r : ℝ) (a : Fin 1) : scalarEmbed r a = r := by
  simp [scalarEmbed, vec, PiLp.smul_apply]

private theorem extension_eq (i : Fin d) (n : Point d) (f : ℝ → ℝ) :
    Kink.extension i n f = scalarEmbed ∘ scalarProfile i (-(2 * Real.pi * Kink.rho i n)) f := by
  funext z
  apply PiLp.ext
  intro a
  simp [Kink.extension, Kink.profile, scalarEmbed_apply, scalarProfile, PiLp.smul_apply,
    vec, mul_comm]

private theorem extension_deriv (i j : Fin d) (n : Point d) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    liftDeriv n j (Kink.extension i n f) =
      scalarEmbed ∘ scalarProfile i (-(2 * Real.pi * Kink.rho i n))
        (fun x => (project n (basis j)) i * deriv f x +
          (2 * Real.pi * Kink.rho i n * n j) * f x) := by
  let c := -(2 * Real.pi * Kink.rho i n)
  let L := phaseCoord i
  let T : Point d × ℝ →L[ℝ] ℝ := depthCoord
  funext z
  rw [extension_eq]
  have h₁ := ((hf.differentiable (by simp)).differentiableAt
    (x := L z)).hasDerivAt.comp_hasFDerivAt z L.hasFDerivAt
  have h₂ := (T.hasFDerivAt.const_mul c).exp (x := z)
  have h := scalarEmbed.hasFDerivAt.comp z (h₁.mul h₂)
  unfold liftDeriv
  change fderiv ℝ (scalarEmbed ∘ (f ∘ L * fun y => Real.exp (c * T y))) z
    (project n (basis j), -n j) = _
  rw [h.fderiv]
  apply PiLp.ext
  intro a
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, scalarEmbed_apply,
    add_apply, smul_apply, smul_eq_mul,
    scalarProfile]
  simp only [show L z = z.1 i from rfl, show T z = z.2 from rfl,
    show L (project n (basis j), -n j) = (project n (basis j)) i from rfl,
    show T (project n (basis j), -n j) = -n j from rfl, c]
  ring

private theorem extension_class (i : Fin d) (n : Point d) (hp : 0 < Kink.rho i n)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hper : Function.Periodic f 1) :
    LiftClass n (Kink.extension i n f) := by
  refine ⟨⟨univ, isOpen_univ, subset_univ _, ?_⟩, ?_, ?_⟩
  · rw [extension_eq]
    exact (scalarEmbed.contDiff.comp (scalarProfile_smooth i _ hf)).contDiffOn
  · intro t _ y k
    unfold Kink.extension Kink.profile
    have hshift : f ((y + lattice k) i) = f (y i) := by
      change f (y i + (k i : ℝ)) = f (y i)
      simpa using hper.int_mul (k i) (y i)
    simp only [hshift]
  · intro j r
    rw [extension_deriv i j n hf]
    have hd : ContDiff ℝ ∞ (deriv f) := ContDiff.deriv' (n := ∞) (by simpa using hf)
    have hdper : Function.Periodic (deriv f) 1 := by
      intro x
      rw [← deriv_comp_add_const f 1 x, show (fun z : ℝ => f (z + 1)) = f from funext hper]
    apply profile_memLp i _ (neg_neg_of_pos (by positivity : 0 < 2 * Real.pi * Kink.rho i n))
      ((contDiff_const.mul hd).add (contDiff_const.mul hf)) _ scalarEmbed r
    intro x
    simp only [hdper x, hper x]

private theorem project_coord_symm (n : Point d) (i j : Fin d) :
    (project n (basis j)) i = (project n (basis i)) j := by
  simp only [project, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, basis,
    EuclideanSpace.inner_single_right, conj_trivial, PiLp.single_apply]
  by_cases h : i = j
  · subst j
    rfl
  · simp [h, Ne.symm h, mul_comm]

private theorem extension_grad (i : Fin d) (n : Point d) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (z : Point d × ℝ) :
    Kink.grad n (Kink.extension i n f) z =
      Real.exp (-(2 * Real.pi * Kink.rho i n) * z.2) •
        (deriv f (z.1 i) • project n (basis i) +
          (2 * Real.pi * Kink.rho i n * f (z.1 i)) • n) := by
  apply PiLp.ext
  intro j
  change liftDeriv n j (Kink.extension i n f) z 0 = _
  rw [extension_deriv i j n hf]
  simp only [Function.comp_apply, scalarEmbed_apply, scalarProfile, PiLp.smul_apply,
    PiLp.add_apply, smul_eq_mul, project_coord_symm n i j]
  ring

private theorem extension_grad_sq (i : Fin d) (n : Point d) (hn : ‖n‖ = 1)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (z : Point d × ℝ) :
    ‖Kink.grad n (Kink.extension i n f) z‖ ^ 2 =
      (Kink.rho i n ^ 2 * (deriv f (z.1 i)) ^ 2 +
        (2 * Real.pi * Kink.rho i n) ^ 2 * (f (z.1 i)) ^ 2) *
      Real.exp (-(2 * (2 * Real.pi * Kink.rho i n)) * z.2) := by
  have ho : inner ℝ (project n (basis i)) n = 0 := by
    rw [real_inner_comm]
    simp [project, inner_sub_right, inner_smul_right, hn]
  rw [extension_grad i n hf, norm_smul, mul_pow, Real.norm_of_nonneg (Real.exp_nonneg _),
    norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, ho,
    norm_smul, norm_smul, mul_pow, mul_pow, hn]
  simp only [Real.norm_eq_abs, sq_abs, mul_zero, add_zero, one_pow, mul_one, Kink.rho]
  rw [pow_two (Real.exp _), ← Real.exp_add]
  rw [show -(2 * Real.pi * ‖project n (basis i)‖) * z.2 +
        -(2 * Real.pi * ‖project n (basis i)‖) * z.2 =
      -(2 * (2 * Real.pi * ‖project n (basis i)‖)) * z.2 by ring]
  ring

private theorem extension_energy (hAvg : KinkCoordinateAverage.Stmt)
    (i : Fin d) (n : Point d) (hn : ‖n‖ = 1) (hp : 0 < Kink.rho i n)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    Kink.pairing (fun _ => 1) n (Kink.extension i n f) (Kink.extension i n f) =
      Kink.rho i n / (4 * Real.pi) * (∫ r in (0 : ℝ)..1, (deriv f r) ^ 2) +
      Real.pi * Kink.rho i n * (∫ r in (0 : ℝ)..1, (f r) ^ 2) := by
  let p := Kink.rho i n
  let rate := 2 * Real.pi * p
  have hrate : 0 < rate := by dsimp [rate, p]; positivity
  have hneg : -(2 * rate) < 0 := by linarith
  have hd : ContDiff ℝ ∞ (deriv f) := ContDiff.deriv' (n := ∞) (by simpa using hf)
  obtain ⟨h₁, a₁⟩ := hAvg i (fun r => (deriv f r) ^ 2) (hd.continuous.pow 2)
  obtain ⟨h₂, a₂⟩ := hAvg i (fun r => (f r) ^ 2) (hf.continuous.pow 2)
  let g := fun y : Point d => p ^ 2 * (deriv f (y i)) ^ 2 + rate ^ 2 * (f (y i)) ^ 2
  have hg : Integrable g (torus d) := (h₁.const_mul _).add (h₂.const_mul _)
  have he := integrableOn_exp_mul_Ioi hneg 0
  have hprod := hg.mul_prod he
  let : IsFiniteMeasure (torus d) := ⟨by rw [(TorusQuotientMeasure.proof d).2]; simp⟩
  unfold Kink.pairing
  simp only [one_mul, real_inner_self_eq_norm_sq, extension_grad_sq i n hn hf]
  change (∫ z, g z.1 * Real.exp (-(2 * rate) * z.2) ∂(torus d).prod (volume.restrict (Ioi 0))) = _
  rw [integral_prod _ hprod]
  simp_rw [integral_const_mul, integral_exp_mul_Ioi hneg 0, mul_zero, Real.exp_zero,
    integral_mul_const]
  have ha : (∫ y, g y ∂torus d) =
      p ^ 2 * (∫ r in (0 : ℝ)..1, (deriv f r) ^ 2) +
      rate ^ 2 * (∫ r in (0 : ℝ)..1, (f r) ^ 2) := by
    unfold g
    rw [integral_add (h₁.const_mul _) (h₂.const_mul _), integral_const_mul, integral_const_mul]
    rw [← show average (fun y : Point d => (deriv f (y i)) ^ 2) = _ from a₁,
        ← show average (fun y : Point d => (f (y i)) ^ 2) = _ from a₂]
    rfl
  rw [ha]
  change _ = p / (4 * Real.pi) * _ + Real.pi * p * _
  dsimp [rate]
  have hp' : p ≠ 0 := ne_of_gt hp
  field_simp [Real.pi_ne_zero, hp']
  ring

/-- The comparison extension in NOTE §7 has all finite-order projected jets in
the lifted energy class and its exact energy is obtained by the coordinate marginal. -/
public theorem KinkExtension.of_inputs (hAvg : KinkCoordinateAverage.Stmt) :
    KinkExtension.Stmt := by
  intro d i n hn hp f hf hper
  refine ⟨extension_class i n hp hf hper, ?_, extension_energy hAvg i n hn hp hf⟩
  intro θ
  simp [Kink.extension]

end BoundaryLayers
