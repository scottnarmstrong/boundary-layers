/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Kernel
public import BoundaryLayers.Proofs.Regularity.Series.CapGeometry
public import BoundaryLayers.Proofs.Regularity.Series.Poles
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.SmoothSeries

import all BoundaryLayers.Proofs.Cell.Fourier.Fourier

/-! Fourier synthesis of a series of cones with rapidly decreasing coefficients. -/

open Set
open scoped ContDiff RealInnerProductSpace

namespace BoundaryLayers.KernelTools

variable {d : ℕ}

private theorem weight_pos (s : ℕ) (k : PhaseMode d) : 0 < phaseWeight 1 (s : ℤ) k := by
  unfold phaseWeight
  have := norm_nonneg (lattice k)
  positivity

private theorem weight_eq (s : ℕ) (k : PhaseMode d) :
    phaseWeight 1 (s : ℤ) k = (1 + ‖lattice k‖) ^ s := by
  rw [phaseWeight, one_mul, zpow_natCast]

private theorem summable_weight_inv (d : ℕ) :
    Summable fun k : PhaseMode d => ((1 + ‖lattice k‖) ^ (d + 2))⁻¹ := by
  refine (summable_latticeRadius d).of_nonneg_of_le (fun k => by positivity) fun k => ?_
  have hr : (0 : ℝ) < latticeRadius k := by exact_mod_cast latticeRadius_pos k
  have hle : (latticeRadius k : ℝ) ≤ 1 + ‖lattice k‖ := by
    have hsup : ((Finset.univ.sup fun i => (k i).natAbs : ℕ) : ℝ) ≤ ‖lattice k‖ := by
      have h : (Finset.univ.sup fun i => (k i).natAbs) ≤ ⌊‖lattice k‖⌋₊ := by
        refine Finset.sup_le fun i _ => Nat.le_floor ?_
        have hi := PiLp.norm_apply_le (lattice k) i
        rw [show lattice k i = (k i : ℝ) from rfl, Real.norm_eq_abs] at hi
        rwa [Nat.cast_natAbs, Int.cast_abs]
      exact (Nat.cast_le.2 h).trans (Nat.floor_le (norm_nonneg _))
    rw [latticeRadius, Nat.cast_add, Nat.cast_one]
    exact add_le_add_right hsup 1
  exact inv_anti₀ (pow_pos hr _) (pow_le_pow_left₀ hr.le hle _)

/-- The sum which bounds all the series below. -/
private noncomputable def latticeSum (d : ℕ) : ℝ := ∑' k : PhaseMode d, ((1 + ‖lattice k‖) ^ (d
    + 2))⁻¹

private theorem latticeSum_nonneg (d : ℕ) : 0 ≤ latticeSum d := tsum_nonneg fun _ => by positivity

private theorem iteratedDeriv_expI (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
      = fun t : ℝ => Complex.I ^ n * Complex.exp ((t : ℂ) * Complex.I) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have h : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
        (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).cexp
    rw [(h.const_mul (Complex.I ^ n)).deriv, pow_succ]
    ring

private theorem contDiff_expI : ContDiff ℝ ∞ (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) :=
  (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp

/-- The character with frequency `k`. -/
private noncomputable def character (k : PhaseMode d) (y : Point d) : ℂ :=
  Complex.exp ((inner ℝ (phaseFreq k) y : ℝ) * Complex.I)

private theorem character_eq (k : PhaseMode d) :
    character k = (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) ∘ innerSL ℝ (phaseFreq k) := rfl

private theorem contDiff_character (k : PhaseMode d) : ContDiff ℝ ∞ (character k) := by
  rw [character_eq]
  exact contDiff_expI.comp (innerSL ℝ (phaseFreq k)).contDiff

private theorem norm_iteratedFDeriv_character (k : PhaseMode d) (i : ℕ) (y : Point d) :
    ‖iteratedFDeriv ℝ i (character k) y‖ ≤ ‖phaseFreq k‖ ^ i := by
  rw [character_eq, ContinuousLinearMap.iteratedFDeriv_comp_right (innerSL ℝ (phaseFreq k))
    contDiff_expI y (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_expI, norm_mul, norm_pow,
    Complex.norm_I, one_pow, one_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, innerSL_apply_norm]

private theorem character_periodic (k : PhaseMode d) : Periodic (character k) := by
  intro y z
  have h : inner ℝ (phaseFreq k) (lattice z) = ((∑ i, k i * z i : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [phaseFreq, real_inner_smul_left, PiLp.inner_apply, mul_comm]
    congr 1
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    change (z i : ℝ) * (k i : ℝ) = _
    rw [mul_comm]
  unfold character
  rw [inner_add_right, h, Complex.ofReal_add, add_mul, Complex.exp_add]
  have h1 : Complex.exp ((((∑ i, k i * z i : ℤ) : ℝ) * (2 * Real.pi) : ℝ) * Complex.I) = 1 := by
    rw [← Complex.exp_int_mul_two_pi_mul_I (∑ i, k i * z i)]
    congr 1
    push_cast
    ring
  rw [h1, mul_one]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

private theorem synthesis_periodic (x : PhaseSeq d F) : Periodic (phaseSynthesis x) := by
  intro y z
  refine tsum_congr fun k => ?_
  change character k (y + lattice z) • x k = character k y • x k
  rw [character_periodic k y z]

private theorem synthesis_zero (y : Point d) : phaseSynthesis (0 : PhaseSeq d F) y = 0 := by
  have h (k : PhaseMode d) : (0 : PhaseSeq d F) k = 0 := rfl
  simp only [phaseSynthesis, h, smul_zero, tsum_zero]

/-- The coefficient of mode `k`, divided by its weight of order `s`. -/
private noncomputable def coefficient (s : ℕ) (k : PhaseMode d) : PhaseSeq d F →L[ℝ] F :=
  (phaseWeight 1 (s : ℤ) k)⁻¹ • (lp.evalCLM ℂ (fun _ : PhaseMode d => F) 2 k).restrictScalars ℝ

private theorem norm_coefficient_le (s : ℕ) (k : PhaseMode d) :
    ‖coefficient (F := F) s k‖ ≤ (phaseWeight 1 (s : ℤ) k)⁻¹ := by
  have hw := inv_nonneg.2 (weight_pos s k).le
  refine ContinuousLinearMap.opNorm_le_bound _ hw fun x => ?_
  change ‖(phaseWeight 1 (s : ℤ) k)⁻¹ • x k‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm two_ne_zero x k) hw

/-- One term of the synthesis, as an operator on the weighted coefficients. -/
private noncomputable def term (s : ℕ) (k : PhaseMode d) (y : Point d) : PhaseSeq d F →L[ℝ] F :=
  (ContinuousLinearMap.toSpanSingleton ℂ (coefficient (F := F) s k)).restrictScalars ℝ
      (character k y)

private theorem term_apply (s : ℕ) (k : PhaseMode d) (y : Point d) (x : PhaseSeq d F) :
    term s k y x = character k y • (phaseWeight 1 (s : ℤ) k)⁻¹ • x k := rfl

private theorem contDiff_term (s : ℕ) (k : PhaseMode d) : ContDiff ℝ ∞ (term (F := F) s k) :=
  ((ContinuousLinearMap.toSpanSingleton ℂ (coefficient (F := F) s k)).restrictScalars
      ℝ).contDiff.comp
    (contDiff_character k)

private theorem norm_iteratedFDeriv_term {i j : ℕ} (hij : i ≤ j) (k : PhaseMode d) (y : Point d) :
    ‖iteratedFDeriv ℝ i (term (F := F) (j + d + 2) k) y‖
      ≤ (2 * Real.pi) ^ i * ((1 + ‖lattice k‖) ^ (d + 2))⁻¹ := by
  let L := (ContinuousLinearMap.toSpanSingleton ℂ (coefficient (F := F) (j + d + 2)
      k)).restrictScalars ℝ
  have hL : ‖L‖ ≤ (phaseWeight 1 ((j + d + 2 : ℕ) : ℤ) k)⁻¹ := by
    rw [ContinuousLinearMap.norm_restrictScalars, ContinuousLinearMap.norm_toSpanSingleton]
    exact norm_coefficient_le _ _
  have h := L.norm_iteratedFDeriv_comp_left (f := character k) (x := y) (n := i)
    (contDiff_character k).contDiffAt (by exact_mod_cast le_top)
  refine h.trans ?_
  have hfreq : ‖phaseFreq k‖ = 2 * Real.pi * ‖lattice k‖ := by
    rw [phaseFreq, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h1 : 1 ≤ 1 + ‖lattice k‖ := le_add_of_nonneg_right (norm_nonneg _)
  have h0 : 0 < 1 + ‖lattice k‖ := zero_lt_one.trans_le h1
  refine (mul_le_mul hL (norm_iteratedFDeriv_character k i y) (norm_nonneg _)
    (inv_nonneg.2 (weight_pos _ _).le)).trans ?_
  have hpow : ‖phaseFreq k‖ ^ i ≤ (2 * Real.pi) ^ i * (1 + ‖lattice k‖) ^ j := by
    rw [hfreq, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _).trans
      (pow_le_pow_right₀ h1 hij)
  rw [weight_eq, add_assoc, pow_add, mul_inv]
  refine (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq ?_
  field_simp

private theorem summable_bound (i : ℕ) :
    Summable fun k : PhaseMode d => (2 * Real.pi) ^ i * ((1 + ‖lattice k‖) ^ (d + 2))⁻¹ :=
  (summable_weight_inv d).mul_left _

variable [CompleteSpace F]

/-- The synthesis as an operator-valued function of the phase. -/
private noncomputable def synthesisMap (s : ℕ) (y : Point d) : PhaseSeq d F →L[ℝ] F :=
  ∑' k, term s k y

private theorem summable_term (j : ℕ) (y : Point d) :
    Summable fun k => term (F := F) (j + d + 2) k y := by
  refine Summable.of_norm_bounded (summable_bound (d := d) 0) fun k => ?_
  have h := norm_iteratedFDeriv_term (F := F) (Nat.zero_le j) k y
  rwa [norm_iteratedFDeriv_zero] at h

private theorem contDiff_synthesisMap (j : ℕ) :
    ContDiff ℝ j (synthesisMap (F := F) (d := d) (j + d + 2)) := by
  refine contDiff_tsum (v := fun i k => (2 * Real.pi) ^ i * ((1 + ‖lattice k‖) ^ (d + 2))⁻¹)
    (fun k => (contDiff_term _ k).of_le (by exact_mod_cast le_top))
    (fun i _ => summable_bound i) fun i k y hi => ?_
  exact norm_iteratedFDeriv_term (by exact_mod_cast hi) k y

private theorem norm_iteratedFDeriv_synthesisMap {i j : ℕ} (hij : i ≤ j) (y : Point d) :
    ‖iteratedFDeriv ℝ i (synthesisMap (F := F) (d := d) (j + d + 2)) y‖
      ≤ (2 * Real.pi) ^ i * latticeSum d := by
  have h := iteratedFDeriv_tsum_apply (𝕜 := ℝ) (N := (j : ℕ∞))
    (f := fun k => term (F := F) (d := d) (j + d + 2) k)
    (v := fun i k => (2 * Real.pi) ^ i * ((1 + ‖lattice k‖) ^ (d + 2))⁻¹)
    (fun k => (contDiff_term _ k).of_le (by exact_mod_cast le_top))
    (fun i _ => summable_bound i)
    (fun i k y hi => norm_iteratedFDeriv_term (by exact_mod_cast hi) k y)
    (k := i) (by exact_mod_cast hij) y
  change ‖iteratedFDeriv ℝ i (fun y => ∑' k, term (F := F) (j + d + 2) k y) y‖ ≤ _
  rw [h, latticeSum, ← tsum_mul_left]
  exact tsum_of_norm_bounded (summable_bound i).hasSum fun k => norm_iteratedFDeriv_term hij k y

private theorem synthesisMap_apply (j : ℕ) (y : Point d) {x x' : PhaseSeq d F}
    (h : PhaseRep 1 ((j + d + 2 : ℕ) : ℤ) x x') :
    synthesisMap (j + d + 2) y x' = phaseSynthesis x y := by
  have happ := (ContinuousLinearMap.apply ℝ F x').map_tsum (summable_term (F := F) j y)
  change (ContinuousLinearMap.apply ℝ F x') (∑' k, term (j + d + 2) k y) = _
  rw [happ]
  refine tsum_congr fun k => ?_
  change term (j + d + 2) k y x' = _
  rw [term_apply, h k, inv_smul_smul₀ (weight_pos _ _).ne']
  rfl

/-- Smoothness and bounds of the synthesis of a function with smooth weighted representatives. -/
private theorem synthesis_smooth {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (L : F →L[ℝ] W) (hL : ‖L‖ ≤ 1)
    (G : E → PhaseSeq d F) (U : Set E) (hU : IsOpen U) (b : ℕ → ℕ → ℝ)
    (hG : ∀ s : ℕ, ∃ G' : E → PhaseSeq d F, (∀ x, PhaseRep 1 s (G x) (G' x)) ∧
      ContDiffOn ℝ ∞ G' U ∧ ∀ i, ∀ x ∈ U, ‖iteratedFDeriv ℝ i G' x‖ ≤ b s i) :
    ContDiffOn ℝ ∞ (fun z : E × Point d => L (phaseSynthesis (G z.1) z.2)) (U ×ˢ univ) ∧
      ∀ j, ∀ z ∈ U ×ˢ (univ : Set (Point d)),
        ‖iteratedFDeriv ℝ j (fun z : E × Point d => L (phaseSynthesis (G z.1) z.2)) z‖
          ≤ ∑ i ∈ Finset.range (j + 1),
              (j.choose i : ℝ) * ((2 * Real.pi) ^ i * latticeSum d) * b (j + d + 2) (j - i) := by
  have hO : IsOpen (U ×ˢ (univ : Set (Point d))) := hU.prod isOpen_univ
  have key : ∀ j : ℕ,
      ContDiffOn ℝ j (fun z : E × Point d => L (phaseSynthesis (G z.1) z.2)) (U ×ˢ univ) ∧
      ∀ z ∈ U ×ˢ (univ : Set (Point d)),
        ‖iteratedFDeriv ℝ j (fun z : E × Point d => L (phaseSynthesis (G z.1) z.2)) z‖
          ≤ ∑ i ∈ Finset.range (j + 1),
              (j.choose i : ℝ) * ((2 * Real.pi) ^ i * latticeSum d) * b (j + d + 2) (j - i) := by
    intro j
    obtain ⟨G', hrep, hsm, hb⟩ := hG (j + d + 2)
    let S := synthesisMap (F := F) (d := d) (j + d + 2)
    let π₁ := ContinuousLinearMap.fst ℝ E (Point d)
    let π₂ := ContinuousLinearMap.snd ℝ E (Point d)
    have hS : ContDiff ℝ j S := contDiff_synthesisMap j
    have h1 : ContDiffOn ℝ j (S ∘ π₂) (U ×ˢ univ) := (hS.comp π₂.contDiff).contDiffOn
    have h2 : ContDiffOn ℝ j (G' ∘ π₁) (U ×ˢ univ) :=
      (hsm.of_le (by exact_mod_cast le_top)).comp π₁.contDiff.contDiffOn fun z hz => hz.1
    have hfun : (fun z : E × Point d => L (phaseSynthesis (G z.1) z.2))
        = L ∘ fun z => (S ∘ π₂) z ((G' ∘ π₁) z) := by
      funext z
      exact congrArg L (synthesisMap_apply j z.2 (hrep z.1)).symm
    have h3 := h1.clm_apply h2
    rw [hfun]
    refine ⟨L.contDiff.comp_contDiffOn h3, fun z hz => ?_⟩
    rw [← iteratedFDerivWithin_of_isOpen j hO hz]
    refine (L.norm_iteratedFDerivWithin_comp_left (h3 z hz) hO.uniqueDiffOn hz le_rfl).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) hL).trans ?_
    refine (norm_iteratedFDerivWithin_clm_apply h1 h2 hO.uniqueDiffOn hz le_rfl).trans ?_
    refine Finset.sum_le_sum fun i hi => ?_
    have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hA : ‖iteratedFDerivWithin ℝ i (S ∘ π₂) (U ×ˢ univ) z‖
        ≤ (2 * Real.pi) ^ i * latticeSum d := by
      rw [iteratedFDerivWithin_of_isOpen i hO hz,
        π₂.iteratedFDeriv_comp_right hS z (by exact_mod_cast hij)]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans
        (norm_iteratedFDeriv_synthesisMap hij _)
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        fun _ _ => ContinuousLinearMap.norm_snd_le _ _ _
    have hB : ‖iteratedFDerivWithin ℝ (j - i) (G' ∘ π₁) (U ×ˢ univ) z‖
        ≤ b (j + d + 2) (j - i) := by
      have hpre : π₁ ⁻¹' U = U ×ˢ (univ : Set (Point d)) := by
        ext w
        exact ⟨fun h => ⟨h, mem_univ _⟩, fun h => h.1⟩
      have hr := π₁.iteratedFDerivWithin_comp_right (i := j - i)
        (contDiffOn_infty.1 hsm (j - i)) hU.uniqueDiffOn
        (hpre ▸ hO.uniqueDiffOn) (x := z) hz.1 le_rfl
      rw [hpre] at hr
      rw [hr]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      have hbase : ‖iteratedFDerivWithin ℝ (j - i) G' U (π₁ z)‖ ≤ b (j + d + 2) (j - i) := by
        rw [iteratedFDerivWithin_of_isOpen _ hU (show π₁ z ∈ U from hz.1)]
        exact hb _ _ hz.1
      refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans hbase
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        fun _ _ => ContinuousLinearMap.norm_fst_le _ _ _
    exact mul_le_mul (mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg _)) hB (norm_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) (latticeSum_nonneg d)))
  exact ⟨contDiffOn_infty.2 fun j => (key j).1, fun j => (key j).2⟩

end BoundaryLayers.KernelTools

namespace BoundaryLayers

open KernelTools

/-- The Fourier synthesis of a series of cones of coefficient arrays is a
kernel series. -/
public theorem RegSynthesis.proof : RegSynthesis.Stmt := by
  intro D C
  let Z : ℝ := latticeSum (D + 1)
  refine ⟨fun j N => ∑ i ∈ Finset.range (j + 1),
    (j.choose i : ℝ) * ((2 * Real.pi) ^ i * Z) * |C (j + (D + 1) + 2) (j - i) N|, ?_⟩
  intro F W _ _ _ _ _ _ ell e K₀ B T hell he h
  have : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  have : CompleteSpace F := FiniteDimensional.complete ℂ F
  let L : F →L[ℝ] W := ell.mkContinuous 1 fun x => (hell x).trans_eq (one_mul _).symm
  have hL : ‖L‖ ≤ 1 := ell.mkContinuous_norm_le zero_le_one _
  have hZ : 0 ≤ Z := latticeSum_nonneg _
  have hpolar : IsOpen (polarDomain (Point D)) :=
    isOpen_Ioi.prod ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
  have hsmooth := synthesis_smooth L hL K₀ (shell (D + 1)) (Series.isOpen_shell _)
    (fun s i => C s i 0) (fun s => by
      obtain ⟨K', h1, h2, h3⟩ := h.smooth s
      exact ⟨K', h1, h2, h3⟩)
  have hprofile : ∀ k, PrimitiveVector k → ∀ N : ℕ,
      ContDiffOn ℝ ∞ (fun z : (ℝ × Point D) × Point (D + 1) => L (phaseSynthesis (B k z.1) z.2))
        (polarDomain (Point D) ×ˢ univ) ∧
      ∀ j, ∀ z ∈ polarDomain (Point D) ×ˢ (univ : Set (Point (D + 1))),
        ‖iteratedFDeriv ℝ j
          (fun z : (ℝ × Point D) × Point (D + 1) => L (phaseSynthesis (B k z.1) z.2)) z‖
          ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ((2 * Real.pi) ^ i * Z) *
              (C (j + (D + 1) + 2) (j - i) N * (‖lattice k‖ ^ N)⁻¹) := by
    intro k hk N
    exact synthesis_smooth L hL (B k) (polarDomain (Point D)) hpolar
      (fun s i => C s i N * (‖lattice k‖ ^ N)⁻¹) fun s => by
        obtain ⟨B', h1, h2⟩ := h.profile s k hk
        exact ⟨B', h1, (h2 N).1, (h2 N).2.1⟩
  refine ⟨fun z => L (phaseSynthesis (K₀ z.1) z.2),
    fun k z => L (phaseSynthesis (B k z.1) z.2), ?_⟩
  constructor
  · exact hsmooth.1
  · intro j z hz
    refine (hsmooth.2 j z hz).trans (Finset.sum_le_sum fun i _ => ?_)
    exact mul_le_mul_of_nonneg_left (le_abs_self _)
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) hZ))
  · intro x y z
    change L (phaseSynthesis (K₀ x) (y + lattice z)) = L (phaseSynthesis (K₀ x) y)
    rw [synthesis_periodic (K₀ x) y z]
  · intro k hk
    exact (hprofile k hk 0).1
  · intro k hk j N z hz
    refine ((hprofile k hk N).2 j z hz).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_assoc ((j.choose i : ℝ) * _)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _)
        (inv_nonneg.2 (pow_nonneg (norm_nonneg _) _)))
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) hZ))
  · intro k z y w
    change L (phaseSynthesis (B k z) (y + lattice w)) = L (phaseSynthesis (B k z) y)
    rw [synthesis_periodic (B k z) y w]
  · intro k hk z hz hr y
    change L (phaseSynthesis (B k z) y) = 0
    rw [h.support k hk z hz hr, synthesis_zero, map_zero]
  · intro x hx y
    let s : ℕ := 0 + (D + 1) + 2
    let w : PhaseMode (D + 1) → ℝ := fun m => phaseWeight 1 (s : ℤ) m
    obtain ⟨K', hK'rep, -, -⟩ := h.smooth s
    choose B' hB'rep hB'cone using fun k : {k : Fin (D + 1) → ℤ // PrimitiveVector k} =>
      h.profile s k.1 k.2
    let c : {k : Fin (D + 1) → ℤ // PrimitiveVector k} → PhaseSeq (D + 1) F := fun k =>
      capCone (direction k.1) (e k.1) (B' k) x
    -- the cones are absolutely summable in the weighted space
    have hcsum : Summable c := by
      let N : ℕ := D + 1 + 2
      have hsum : Summable fun k : {k : Fin (D + 1) → ℤ // PrimitiveVector k} =>
          |C s 0 N| * (2 ^ N * ((1 + ‖lattice k.1‖) ^ N)⁻¹) :=
        (((summable_weight_inv (D + 1)).comp_injective Subtype.val_injective).mul_left
          (2 ^ N)).mul_left _
      refine Summable.of_norm_bounded hsum fun k => ?_
      have h1 : 1 ≤ ‖lattice k.1‖ := by
        have h0 : lattice k.1 ≠ 0 := by
          intro h0
          apply k.2.1
          funext i
          have hi := congrArg (fun v : Point (D + 1) => v i) h0
          simpa [lattice, vec] using hi
        obtain ⟨i, hi⟩ : ∃ i, k.1 i ≠ 0 := Function.ne_iff.1 k.2.1
        have h2 := PiLp.norm_apply_le (lattice k.1) i
        rw [show lattice k.1 i = (k.1 i : ℝ) from rfl, Real.norm_eq_abs] at h2
        refine le_trans ?_ h2
        exact_mod_cast Int.one_le_abs hi
      have hpow : (‖lattice k.1‖ ^ N)⁻¹ ≤ 2 ^ N * ((1 + ‖lattice k.1‖) ^ N)⁻¹ := by
        have h0 : 0 < ‖lattice k.1‖ := zero_lt_one.trans_le h1
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity),
          mul_comm, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      have hbound : 0 ≤ |C s 0 N| * (‖lattice k.1‖ ^ N)⁻¹ :=
        mul_nonneg (abs_nonneg _) (inv_nonneg.2 (pow_nonneg (norm_nonneg _) _))
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hpow (abs_nonneg _))
      change ‖capCone (direction k.1) (e k.1) (B' k) x‖ ≤ _
      unfold capCone cone
      split_ifs
      swap
      · rwa [norm_zero]
      simp only [sub_zero]
      set v := (e k.1).toContinuousLinearMap.adjoint x with hv
      rcases eq_or_ne v 0 with h0 | h0
      · simpa [h0] using hbound
      have hv1 : ‖v‖ ≤ 1 := by
        refine ((e k.1).toContinuousLinearMap.adjoint.le_opNorm x).trans ?_
        rw [hx, mul_one, ContinuousLinearMap.adjoint.norm_map]
        exact (e k.1).toContinuousLinearMap.opNorm_le_bound zero_le_one fun u => by
          rw [LinearIsometry.coe_toContinuousLinearMap, (e k.1).norm_map, one_mul]
      have hmem : (‖v‖, ‖v‖⁻¹ • v) ∈ polarDomain (Point D) := by
        have hn : ‖‖v‖⁻¹ • v‖ = 1 := by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
        refine ⟨norm_pos_iff.2 h0, ?_⟩
        change 1 / 2 < ‖‖v‖⁻¹ • v‖ ∧ ‖‖v‖⁻¹ • v‖ < 2
        rw [hn]
        norm_num
      have h3 := (hB'cone k N).2.1 0 _ hmem
      rw [norm_iteratedFDeriv_zero] at h3
      rw [norm_smul, norm_norm]
      refine (mul_le_of_le_one_left (norm_nonneg _) hv1).trans (h3.trans ?_)
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (inv_nonneg.2 (pow_nonneg (norm_nonneg _) _))
    -- their coefficients are the weighted coefficients of the cones
    have hcrep (k : {k : Fin (D + 1) → ℤ // PrimitiveVector k}) :
        PhaseRep 1 (s : ℤ) ⇑(capCone (direction k.1) (e k.1) (B k.1) x : PhaseSeq (D + 1) F)
          (c k) := by
      intro m
      change capCone (direction k.1) (e k.1) (B' k) x m
        = w m • capCone (direction k.1) (e k.1) (B k.1) x m
      unfold capCone cone
      split_ifs
      · simp only [sub_zero]
        set v := (e k.1).toContinuousLinearMap.adjoint x
        change ‖v‖ • (B' k (‖v‖, ‖v‖⁻¹ • v)) m = w m • ‖v‖ • (B k.1 (‖v‖, ‖v‖⁻¹ • v)) m
        rw [hB'rep k _ m, smul_comm]
      · change (0 : F) = w m • (0 : F)
        rw [smul_zero]
    have hTrep : PhaseRep 1 (s : ℤ) (T x) (K' x + ∑' k, c k) := by
      intro m
      let ev := (lp.evalCLM ℂ (fun _ : PhaseMode (D + 1) => F) 2 m).restrictScalars ℝ
      have h1 : HasSum (fun k => c k m) ((∑' k, c k) m) := hcsum.hasSum.mapL ev
      have h2 : HasSum (fun k : {k : Fin (D + 1) → ℤ // PrimitiveVector k} =>
          w m • capCone (direction k.1) (e k.1) (B k.1) x m) (w m • (T x - K₀ x) m) :=
        ((h.hasSum x hx).mapL ev).const_smul (w m)
      have h3 : (∑' k, c k) m = w m • (T x - K₀ x) m := by
        refine h1.unique (h2.congr_fun fun k => ?_)
        exact hcrep k m
      change K' x m + (∑' k, c k) m = w m • T x m
      rw [h3, hK'rep x m, ← smul_add]
      change w m • (K₀ x m + (T x m - K₀ x m)) = _
      rw [add_sub_cancel]
    have hsum := hcsum.hasSum.mapL (L.comp (synthesisMap (F := F) (d := D + 1) s y))
    have hterm (k : {k : Fin (D + 1) → ℤ // PrimitiveVector k}) :
        capCone (direction k.1) (e k.1) (fun z => L (phaseSynthesis (B k.1 z) y)) x
          = L.comp (synthesisMap s y) (c k) := by
      change _ = L (synthesisMap (0 + (D + 1) + 2) y (c k))
      rw [synthesisMap_apply 0 y (hcrep k)]
      unfold capCone cone
      split_ifs
      · change _ = L (phaseSynthesis (‖_‖ • B k.1 _) y)
        have hsm (r : ℝ) (u : PhaseSeq (D + 1) F) :
            phaseSynthesis (r • u) y = r • phaseSynthesis u y := by
          unfold phaseSynthesis
          rw [← tsum_const_smul'']
          refine tsum_congr fun m => ?_
          change Complex.exp _ • r • u m = r • Complex.exp _ • u m
          rw [smul_comm]
        rw [hsm, map_smul]
      · rw [synthesis_zero, map_zero]
    have hdiff : L (phaseSynthesis (T x) y) - L (phaseSynthesis (K₀ x) y)
        = L.comp (synthesisMap s y) (∑' k, c k) := by
      change _ = L (synthesisMap (0 + (D + 1) + 2) y (∑' k, c k))
      rw [← synthesisMap_apply 0 y hTrep, ← synthesisMap_apply 0 y (hK'rep x), map_add, map_add,
        add_sub_cancel_left]
    change HasSum _ (L (phaseSynthesis (T x) y) - L (phaseSynthesis (K₀ x) y))
    rw [hdiff]
    exact hsum.congr_fun hterm

end BoundaryLayers
