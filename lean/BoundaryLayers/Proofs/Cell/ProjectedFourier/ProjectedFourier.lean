/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Cell.Cylinder
public import BoundaryLayers.Statements.Cell.Fourier
public import BoundaryLayers.Statements.Cell.Rescale
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.PeriodicParts.PeriodicParts
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Projected Fourier estimates. AKMP L421–468 and SZ16 L789–812, L1029–1036. -/

open MeasureTheory
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers

private theorem smooth_direction {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {h : E → F}
    (hh : ContDiff ℝ ∞ h) (e : E) : ContDiff ℝ ∞ (fun x => fderiv ℝ h x e) :=
  (hh.fderiv_right (by simp)).clm_apply contDiff_const

/-- The compactly supported test carries every derivative in AKMP L444–458. -/
private theorem mode_ibp {m : ℕ} (r : ℕ) (e : Point m) (he : ‖e‖ = 1)
    (φ : Point m → ℂ) (hφ : ContDiff ℝ ∞ φ) (hunit : ∀ x, ‖φ x‖ = 1)
    (c : ℂ) (hsym : ∀ x, fderiv ℝ φ x e = c * φ x)
    (h : Point m → ℝ) (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    ‖c‖ ^ r * ‖∫ x, h x • φ x‖ ≤ ∫ x, ‖iteratedFDeriv ℝ r h x‖ := by
  induction r generalizing h with
  | zero =>
    simpa only [pow_zero, one_mul, norm_smul, hunit, mul_one, iteratedFDeriv_zero_eq_comp,
      Function.comp_apply, LinearIsometryEquiv.norm_map] using
      (norm_integral_le_integral_norm (fun x => h x • φ x))
  | succ r ih =>
    let Dh := fun x => fderiv ℝ h x e
    have hDh : ContDiff ℝ ∞ Dh := smooth_direction hh e
    have hcDh : HasCompactSupport Dh := HasCompactSupport.fderiv_apply ℝ hc e
    have hp : Integrable (fun x => h x • φ x) :=
      (hh.continuous.smul hφ.continuous).integrable_of_hasCompactSupport hc.smul_right
    have hq : Integrable (fun x => Dh x • φ x) :=
      (hDh.continuous.smul hφ.continuous).integrable_of_hasCompactSupport hcDh.smul_right
    have hq' : Integrable (fun x => h x • fderiv ℝ φ x e) :=
      (hh.continuous.smul (smooth_direction hφ e).continuous).integrable_of_hasCompactSupport
        hc.smul_right
    have hb := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (v := e) hq hq' hp
      (fun x _ => hh.differentiable (by simp) x)
      (fun x _ => hφ.differentiable (by simp) x)
    have heq : c * (∫ x, h x • φ x) = -(∫ x, Dh x • φ x) := by
      simp_rw [hsym, Complex.real_smul, mul_left_comm (↑(h _) : ℂ) c] at hb
      rw [integral_const_mul] at hb
      simpa only [Complex.real_smul] using hb
    have hnorm : ‖c‖ * ‖∫ x, h x • φ x‖ = ‖∫ x, Dh x • φ x‖ := by
      simpa only [norm_mul, norm_neg] using congrArg norm heq
    rw [pow_succ, mul_assoc, hnorm]
    refine (ih Dh hDh hcDh).trans (integral_mono ?_ ?_ ?_)
    · exact ((hDh.continuous_iteratedFDeriv (by simp)).norm).integrable_of_hasCompactSupport
        (hcDh.iteratedFDeriv r).norm
    · exact ((hh.continuous_iteratedFDeriv (by simp)).norm).integrable_of_hasCompactSupport
        (hc.iteratedFDeriv (r + 1)).norm
    · intro x
      simpa only [Dh, he, one_mul, norm_iteratedFDeriv_fderiv] using
        (norm_iteratedFDeriv_clm_apply_const (c := e) (n := r)
          (hh.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).contDiffAt (x := x) (by simp))

private theorem lattice_ne_zero {d : ℕ} {z : Fin d → ℤ} (hz : z ≠ 0) : lattice z ≠ 0 := by
  intro h
  apply hz
  funext i
  have hi : (z i : ℝ) = 0 := congrArg (fun x : Point d => x i) h
  exact_mod_cast hi

private theorem one_le_cellWeight {d : ℕ} (z : Fin d → ℤ) : 1 ≤ cellWeight z := by
  exact le_add_of_nonneg_right (norm_nonneg _)

private theorem symbol_norm {d : ℕ} (z : Fin d → ℤ) (v : Point d) :
    ‖cellSymbol z v‖ = (2 * Real.pi) * |inner ℝ (lattice z) v| := by
  simp [cellSymbol, abs_of_nonneg Real.pi_pos.le]

private theorem cellCharacter_zero {d : ℕ} (x : Point d) :
    cellCharacter (0 : Fin d → ℤ) x = 1 := by
  simp [cellCharacter, UnitAddTorus.mFourier_zero]

/-- In AKMP L445–458 the integration direction is the normalized projected frequency. -/
private theorem plane_mode {d : ℕ} (r : ℕ)
    (N : Point (d - 1) →L[ℝ] Point d) (κ ε : ℝ) (hκ : 0 < κ) (hε : 0 < ε)
    (z : Fin d → ℤ) (hz : z ≠ 0)
    (hp : κ * ‖lattice z‖ ^ (-2 : ℝ) ≤ ‖N.adjoint (lattice z)‖)
    (a : Point d) (h : Point (d - 1) → ℝ)
    (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    ‖∫ x, h x • cellCharacter z (a + ε⁻¹ • N x)‖ ≤
      (ε / κ) ^ r * cellWeight z ^ (2 * r) * ∫ x, ‖iteratedFDeriv ℝ r h x‖ := by
  let p := N.adjoint (lattice z)
  have hl : 0 < ‖lattice z‖ := norm_pos_iff.mpr (lattice_ne_zero hz)
  have hp' : κ / ‖lattice z‖ ^ 2 ≤ ‖p‖ := by
    simpa [Real.rpow_neg hl.le, Real.rpow_two, div_eq_mul_inv] using hp
  have hpos : 0 < ‖p‖ := (div_pos hκ (pow_pos hl _)).trans_le hp'
  let e : Point (d - 1) := ‖p‖⁻¹ • p
  have he : ‖e‖ = 1 := by
    simp [e, norm_smul, hpos.ne']
  let A : Point (d - 1) →L[ℝ] Point d := ε⁻¹ • N
  let T := fun x => a + A x
  let φ := fun x => cellCharacter z (T x)
  let c := cellSymbol z (A e)
  have hT : ContDiff ℝ ∞ T := contDiff_const.add A.contDiff
  have hφ : ContDiff ℝ ∞ φ := (TorusCharacterCalc.proof d z).1.1.comp hT
  have hsym (x : Point (d - 1)) : fderiv ℝ φ x e = c * φ x := by
    have hTx : HasFDerivAt T A x := A.hasFDerivAt.const_add a
    change fderiv ℝ (cellCharacter z ∘ T) x e = _
    rw [(((TorusCharacterCalc.proof d z).1.1.differentiable (by simp) (T x)).hasFDerivAt.comp x hTx).fderiv]
    exact (TorusCharacterCalc.proof d z).2.2 (T x) (A e)
  have hinter : inner ℝ (lattice z) (A e) = ε⁻¹ * ‖p‖ := by
    change inner ℝ (lattice z) (ε⁻¹ • N e) = _
    rw [real_inner_smul_right, ← N.adjoint_inner_left, mul_right_inj' (inv_ne_zero hε.ne')]
    change inner ℝ p (‖p‖⁻¹ • p) = _
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
      inv_mul_cancel₀ hpos.ne', one_mul]
  have hsymbol : ‖c‖ = (2 * Real.pi) * (ε⁻¹ * ‖p‖) := by
    rw [symbol_norm, hinter, abs_of_pos (mul_pos (inv_pos.mpr hε) hpos)]
  have hkw : κ ≤ ‖p‖ * cellWeight z ^ 2 := calc
    κ ≤ ‖p‖ * ‖lattice z‖ ^ 2 := (div_le_iff₀ (pow_pos hl _)).mp hp'
    _ ≤ ‖p‖ * cellWeight z ^ 2 := by
      gcongr
      dsimp [cellWeight]
      linarith
  let b := ε / κ * cellWeight z ^ 2
  have hb : 1 ≤ b * ‖c‖ := by
    have htwo : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hh' : κ ≤ (2 * Real.pi) * (‖p‖ * cellWeight z ^ 2) :=
      hkw.trans (le_mul_of_one_le_left (by positivity) htwo)
    rw [hsymbol]
    have hrearr : b * ((2 * Real.pi) * (ε⁻¹ * ‖p‖)) =
        (2 * Real.pi) * (‖p‖ * cellWeight z ^ 2) / κ := by
      dsimp [b]
      field_simp
    rw [hrearr, one_le_div hκ]
    exact hh'
  have hm := mode_ibp r e he φ hφ (fun x => (TorusCharacterCalc.proof d z).2.1 (T x)) c hsym h hh hc
  calc
    ‖∫ x, h x • φ x‖ ≤ (b * ‖c‖) ^ r * ‖∫ x, h x • φ x‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hb)
    _ = b ^ r * (‖c‖ ^ r * ‖∫ x, h x • φ x‖) := by rw [mul_pow, mul_assoc]
    _ ≤ b ^ r * ∫ x, ‖iteratedFDeriv ℝ r h x‖ := by
      exact mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by rw [show b = ε / κ * cellWeight z ^ 2 from rfl, mul_pow, pow_mul]

private theorem cellDerivs_ofReal {d : ℕ} (w : List (Fin d)) (f : Point d → ℝ)
    (hf : TorusSmooth f) :
    cellDerivs w (fun y => (f y : ℂ)) =
      fun x => Complex.ofReal (cellDerivs w f x) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have hs := ((TorusSmoothData.proof d f hf).1 w).1.1
    simp only [cellDerivs]
    rw [ih]
    funext x
    change fderiv ℝ (Complex.ofRealCLM ∘ cellDerivs w f) x (basis i) = _
    rw [(Complex.ofRealCLM.hasFDerivAt.comp x
      (hs.differentiable (by simp) x).hasFDerivAt).fderiv]
    rfl

/-- AKMP L421–468, with periodic data and compactly supported test. -/
public theorem TorusPlaneAveraging.of_inputs
    (hDecay : TorusFourierDecay.Stmt) (hInv : TorusFourierInversion.Stmt) :
    TorusPlaneAveraging.Stmt := by
  classical
  intro d r
  obtain ⟨C, hC, hbound⟩ := hDecay d (2 * r)
  refine ⟨C, hC, ?_⟩
  intro N κ ε hκ hε hlower f B h a hf hB hh hc
  let T := fun x => a + ε⁻¹ • N x
  let u := fun y => (f y : ℂ)
  have hu : TorusSmooth u :=
    ⟨Complex.ofRealCLM.contDiff.comp hf.1, fun y z => congrArg Complex.ofReal (hf.2 y z)⟩
  have huB : CellJetBound (2 * r + d + 2) B u := by
    intro w hw x
    change ‖cellDerivs w (fun y => (f y : ℂ)) x‖ ≤ B
    rw [cellDerivs_ofReal w f hf]
    simpa using hB w hw x
  have hzero : cellCoeff u 0 = Complex.ofReal (average f) := by
    simp [cellCoeff, cellCharacter_zero, u, average, integral_complex_ofReal]
  let b := fun z : Fin d → ℤ => if z = 0 then 0 else cellCoeff u z
  let W := fun z : Fin d → ℤ => cellWeight z ^ (2 * r) * ‖cellCoeff u z‖
  obtain ⟨hW, hWB⟩ := hbound u B hu huB
  have hbW (z : Fin d → ℤ) : ‖b z‖ ≤ W z := by
    by_cases hz : z = 0
    · simp only [b, hz, ite_eq_left, norm_zero]
      dsimp [W]
      exact mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_cellWeight 0)) _) (norm_nonneg _)
    · simp only [b, ite_eq_right hz]
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (one_le_cellWeight z))
  have hbs : Summable (fun z => ‖b z‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbW hW
  let F := fun (z : Fin d → ℤ) x => h x • (b z * cellCharacter z (T x))
  let g := fun x => h x * (f (T x) - average f)
  have hT : Continuous T := continuous_const.add (N.continuous.const_smul ε⁻¹)
  have hg : Integrable g :=
    (hh.continuous.mul ((hf.1.continuous.comp hT).sub continuous_const)).integrable_of_hasCompactSupport
      hc.mul_right
  have hF (z) : Integrable (F z) := by
    have hcont : Continuous (F z) :=
      hh.continuous.smul (continuous_const.mul ((TorusCharacterCalc.proof d z).1.1.continuous.comp hT))
    exact hcont.integrable_of_hasCompactSupport hc.smul_right
  have hFn (z) : (∫ x, ‖F z x‖) = (∫ x, ‖h x‖) * ‖b z‖ := by
    simp only [F, norm_smul, norm_mul, (TorusCharacterCalc.proof d z).2.1, mul_one, integral_mul_const]
  have hFs : Summable (fun z => ∫ x, ‖F z x‖) := by
    simp_rw [hFn]
    exact hbs.mul_left _
  have hpoint (x) : HasSum (fun z => F z x) (g x : ℂ) := by
    have hs := HasSum.mul_left (h x : ℂ)
      ((hInv d u hu (T x)).sub (hasSum_ite_eq (0 : Fin d → ℤ) (cellCoeff u 0)))
    rw [hzero] at hs
    change HasSum _ (Complex.ofReal (h x * (f (T x) - average f)))
    push_cast
    refine hs.congr_fun ?_
    intro z
    by_cases hz : z = 0
    · simp [F, b, hz, cellCharacter_zero, Complex.real_smul, hzero]
    · simp [F, b, hz, Complex.real_smul]
  let D := ∫ x, ‖iteratedFDeriv ℝ r h x‖
  have hD : 0 ≤ D := integral_nonneg (fun _ => norm_nonneg _)
  have hDi : Integrable (fun x => ‖iteratedFDeriv ℝ r h x‖) :=
    (hh.continuous_iteratedFDeriv (by simp)).norm.integrable_of_hasCompactSupport
      (hc.iteratedFDeriv r).norm
  have hsum : (∑' z, ∫ x, F z x) = ((∫ x, g x : ℝ) : ℂ) := by
    have hi := (hasSum_integral_of_summable_integral_norm hF hFs).tsum_eq
    simp_rw [(hpoint _).tsum_eq, integral_complex_ofReal] at hi
    exact hi
  have hterm (z : Fin d → ℤ) : ‖∫ x, F z x‖ ≤ ((ε / κ) ^ r * D) * W z := by
    by_cases hz : z = 0
    · simp [F, b, hz, W, cellWeight]
      positivity
    · have hi : (∫ x, F z x) = b z * ∫ x, h x • cellCharacter z (T x) := by
        simp only [F, Complex.real_smul, mul_left_comm (↑(h _) : ℂ) (b z), integral_const_mul]
      rw [hi, norm_mul]
      calc
        _ ≤ ‖b z‖ * ((ε / κ) ^ r * cellWeight z ^ (2 * r) * D) :=
          mul_le_mul_of_nonneg_left (plane_mode r N κ ε hκ hε z hz
            (hlower z hz) a h hh hc) (norm_nonneg _)
        _ = _ := by simp only [W, b, ite_eq_right hz]; ring
  have hns : Summable (fun z => ‖∫ x, F z x‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (hW.mul_left _)
  refine ⟨hg, hDi, ?_⟩
  change |∫ x, g x| ≤ C * B * (ε / κ) ^ r * D
  calc
    |∫ x, g x| = ‖∑' z, ∫ x, F z x‖ := by rw [hsum, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑' z, ‖∫ x, F z x‖ := norm_tsum_le_tsum_norm hns
    _ ≤ ∑' z, ((ε / κ) ^ r * D) * W z := hns.tsum_le_tsum hterm (hW.mul_left _)
    _ = ((ε / κ) ^ r * D) * ∑' z, W z := tsum_mul_left
    _ ≤ ((ε / κ) ^ r * D) * (C * B) :=
      mul_le_mul_of_nonneg_left hWB (mul_nonneg (pow_nonneg (div_nonneg hε.le hκ.le) _) hD)
    _ = _ := by ring

private theorem torus_direction {d : ℕ} {u : Point d → ℂ}
    (hu : TorusSmooth u) (v : Point d) :
    TorusSmooth (fun x => fderiv ℝ u x v) := by
  refine ⟨smooth_direction hu.1 v, ?_⟩
  intro x z
  have htrans : (fun y => u (y + lattice z)) = u := funext (hu.2 · z)
  change fderiv ℝ u (x + lattice z) v = fderiv ℝ u x v
  rw [← fderiv_comp_add_right (lattice z), htrans]

private theorem inner_basis {d : ℕ} (v : Point d) (i : Fin d) :
    inner ℝ v (basis i) = v i := by
  simp [basis, EuclideanSpace.inner_single_right]

private theorem project_symmetric {d : ℕ} (n v w : Point d) :
    inner ℝ v (project n w) = inner ℝ (project n v) w := by
  simp only [project, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm v n]
  ring

/-- The sum of squared symbols in the projected gradient of SZ16 L809–812. -/
private theorem sum_projected_symbols {d : ℕ} (n : Point d) (z : Fin d → ℤ) :
    (∑ i : Fin d, ‖cellSymbol z (project n (basis i))‖ ^ 2) =
      (2 * Real.pi * ‖project n (lattice z)‖) ^ 2 := by
  simp only [symbol_norm, project_symmetric, inner_basis, mul_pow, ← Finset.mul_sum]
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs]

/-- SZ16 L791–795 and L1029–1035, in the negative-order norm of PROOF §7.3. -/
public theorem TorusTangentialNegativeBound.of_inputs
    (hDeriv : TorusFourierDerivative.Stmt) (hParseval : TorusParseval.Stmt) :
    TorusTangentialNegativeBound.Stmt := by
  classical
  intro d n κ _ hκ hlower u hu
  let q := fun (i : Fin d) x => fderiv ℝ u x (project n (basis i))
  let a := fun z : Fin d → ℤ => if z = 0 then 0 else ‖cellCoeff u z‖ ^ 2 / cellWeight z ^ 4
  let c := (2 * Real.pi * κ)⁻¹ ^ 2
  let b := fun z => c * ∑ i : Fin d, ‖cellCoeff (q i) z‖ ^ 2
  have hsq : HasSum b (c * ∑ i : Fin d, average (fun x => ‖q i x‖ ^ 2)) :=
    (hasSum_sum fun i _ => (hParseval d (q i) (torus_direction hu _)).2).mul_left c
  have ha (z) : 0 ≤ a z := by
    dsimp [a]
    split <;> positivity
  have hab (z) : a z ≤ b z := by
    by_cases hz : z = 0
    · simp only [a, hz, ite_eq_left]
      exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hl : 0 < ‖lattice z‖ := norm_pos_iff.mpr (lattice_ne_zero hz)
    have hW : 0 < cellWeight z := zero_lt_one.trans_le (one_le_cellWeight z)
    have hp : κ / ‖lattice z‖ ^ 2 ≤ ‖project n (lattice z)‖ := by
      simpa [Real.rpow_neg hl.le, Real.rpow_two, div_eq_mul_inv] using hlower z hz
    have hkw : κ / cellWeight z ^ 2 ≤ ‖project n (lattice z)‖ := by
      refine (div_le_div_of_nonneg_left hκ.le (pow_pos hl _) ?_).trans hp
      gcongr
      exact le_add_of_nonneg_left zero_le_one
    have hinv : 1 / cellWeight z ^ 2 ≤ (2 * Real.pi * κ)⁻¹ *
        (2 * Real.pi * ‖project n (lattice z)‖) := by
      convert (mul_le_mul_of_nonneg_left hkw (inv_nonneg.mpr hκ.le)) using 1 <;> field_simp
    have hsquared : 1 / cellWeight z ^ 4 ≤
        c * (2 * Real.pi * ‖project n (lattice z)‖) ^ 2 := by
      simpa [c, mul_pow, div_pow, ← pow_mul] using
        (pow_le_pow_left₀ (by positivity : 0 ≤ 1 / cellWeight z ^ 2) hinv 2)
    have hq (i : Fin d) : cellCoeff (q i) z =
        cellSymbol z (project n (basis i)) * cellCoeff u z := hDeriv d u hu _ z
    simp only [a, ite_eq_right hz, b, hq, norm_mul, mul_pow, ← Finset.sum_mul, sum_projected_symbols]
    calc
      _ = (1 / cellWeight z ^ 4) * ‖cellCoeff u z‖ ^ 2 := by ring
      _ ≤ _ := by
        rw [← mul_assoc]
        simpa only [mul_pow] using mul_le_mul_of_nonneg_right hsquared (sq_nonneg (‖cellCoeff u z‖))
  have has := Summable.of_nonneg_of_le ha hab hsq.summable
  exact ⟨has, (has.tsum_le_tsum hab hsq.summable).trans_eq hsq.tsum_eq⟩

private theorem norm_lattice_ge_one {d : ℕ} {z : Fin d → ℤ} (hz : z ≠ 0) :
    1 ≤ ‖lattice z‖ := by
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  refine le_trans ?_ (PiLp.norm_apply_le (lattice z) i)
  change 1 ≤ ‖(z i : ℝ)‖
  rw [Real.norm_eq_abs]
  exact_mod_cast Int.one_le_abs hi

private theorem centered_coeff (hDeriv : TorusFourierDerivative.Stmt)
    {d : ℕ} (u : Point d → ℂ) (hu : TorusSmooth u)
    (z : Fin d → ℤ) :
    cellCoeff (fun x => u x - average u) z = if z = 0 then 0 else cellCoeff u z := by
  classical
  have hm := (TorusQuotientMeasure.proof d).2
  let : IsFiniteMeasure (torus d) := ⟨hm ▸ ENNReal.one_lt_top⟩
  have hc : TorusSmooth (fun _ : Point d => average u) :=
    ⟨contDiff_const, fun _ _ => rfl⟩
  have hmul {f : Point d → ℂ} (hf : TorusSmooth f) :
      Integrable (fun x => cellCharacter (-z) x * f x) (torus d) := by
    have hs := (TorusCharacterCalc.proof d (-z)).1
    have hprod : TorusSmooth (fun x => cellCharacter (-z) x * f x) := ⟨hs.1.mul hf.1,
      fun x p => by
        change cellCharacter (-z) (x + lattice p) * f (x + lattice p) = _
        rw [hs.2 x p, hf.2 x p]⟩
    exact ((TorusSmoothData.proof d _ hprod).1 []).2
  have hadd : cellCoeff (fun x => u x - average u) z =
      cellCoeff u z - cellCoeff (fun _ => average u) z := by
    simp only [cellCoeff, average]
    simp_rw [mul_sub]
    exact integral_sub (hmul hu) (hmul hc)
  rw [hadd]
  by_cases hz : z = 0
  · subst z
    simp [cellCoeff, cellCharacter_zero, average, Measure.real, hm]
  · have hmz : cellSymbol z (lattice z) ≠ 0 := by
      apply norm_pos_iff.mp
      rw [symbol_norm, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)]
      exact mul_pos (mul_pos (by norm_num) Real.pi_pos)
        (sq_pos_of_pos (norm_pos_iff.mpr (lattice_ne_zero hz)))
    have h := hDeriv d (fun _ => average u) hc (lattice z) z
    have hconst : cellCoeff (fun _ => average u) z = 0 := by
      apply (mul_eq_zero.mp (show cellSymbol z (lattice z) * cellCoeff (fun _ => average u) z = 0
        from h.symm.trans (by simp [cellCoeff, average]))).resolve_left hmz
    simp [hz, hconst]

private def wordSymbol {d : ℕ} (z : Fin d → ℤ) (w : List (Fin d)) : ℂ :=
  (w.map (fun i => cellSymbol z (basis i))).prod

private theorem word_coeff (hDeriv : TorusFourierDerivative.Stmt)
    {d : ℕ} (u : Point d → ℂ) (hu : TorusSmooth u) (z : Fin d → ℤ) (w : List (Fin d)) :
    cellCoeff (cellDerivs w u) z = wordSymbol z w * cellCoeff u z := by
  induction w with
  | nil => simp [cellDerivs, wordSymbol]
  | cons i w ih =>
    change cellCoeff (fun x => fderiv ℝ (cellDerivs w u) x (basis i)) z = _
    rw [hDeriv d _ ((TorusSmoothData.proof d u hu).1 w).1 (basis i) z, ih]
    simp [wordSymbol, mul_assoc]

private theorem word_norm_le {d : ℕ} (z : Fin d → ℤ) (w : List (Fin d)) :
    ‖wordSymbol z w‖ ≤ (2 * Real.pi * ‖lattice z‖) ^ w.length := by
  induction w with
  | nil => simp [wordSymbol]
  | cons i w ih =>
    simp only [wordSymbol, List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ']
    refine mul_le_mul ?_ ih (norm_nonneg _) (by positivity)
    rw [symbol_norm, inner_basis]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (lattice z) i) (by positivity)

private theorem sum_word_symbols {d : ℕ} (z : Fin d → ℤ) (s : ℕ) :
    (∑ a : Fin s → Fin d, ‖wordSymbol z (List.ofFn a)‖ ^ 2) =
      ((2 * Real.pi * ‖lattice z‖) ^ s) ^ 2 := by
  simp only [wordSymbol, List.map_ofFn, List.prod_ofFn, Function.comp_apply, Complex.norm_prod,
    ← Finset.prod_pow]
  rw [← Fintype.sum_pow (fun i : Fin d => ‖cellSymbol z (basis i)‖ ^ 2) s]
  have hs : (∑ i : Fin d, ‖cellSymbol z (basis i)‖ ^ 2) =
      (2 * Real.pi * ‖lattice z‖) ^ 2 := by
    simp only [symbol_norm, inner_basis, mul_pow, ← Finset.mul_sum]
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs]
  rw [hs, ← pow_mul, ← pow_mul, Nat.mul_comm 2 s]

private theorem parseval_normSq (hParseval : TorusParseval.Stmt)
    {d : ℕ} {f : Point d → ℂ} (hf : TorusSmooth f) :
    HasSum (fun z => ‖cellCoeff f z‖ ^ 2) (normLp 2 (torus d) f ^ 2) := by
  obtain ⟨hint, hsum⟩ := hParseval d f hf
  have hmem := (memLp_two_iff_integrable_sq_norm hf.1.continuous.aestronglyMeasurable).2 hint
  have hp : exponent 2 = 2 := by norm_num [exponent]
  rw [normLp, hp, lpNorm_eq_integral_norm_rpow_toReal (by simp) (by simp)
    hmem.aestronglyMeasurable]
  norm_num [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun x => sq_nonneg (‖f x‖))]
  exact hsum

private theorem sum_projected_word_coeffs
    (hDeriv : TorusFourierDerivative.Stmt) {d : ℕ} (n : Point d) (u : Point d → ℂ)
    (hu : TorusSmooth u) (z : Fin d → ℤ) (s : ℕ) :
    (∑ i : Fin d, ∑ a : Fin s → Fin d,
        ‖cellCoeff (cellDerivs (List.ofFn a) (fun x => fderiv ℝ u x (project n (basis i)))) z‖ ^ 2) =
      ((2 * Real.pi * ‖project n (lattice z)‖) * (2 * Real.pi * ‖lattice z‖) ^ s) ^ 2 *
        ‖cellCoeff u z‖ ^ 2 := by
  have hq (i : Fin d) (a : Fin s → Fin d) :
      cellCoeff (cellDerivs (List.ofFn a) (fun x => fderiv ℝ u x (project n (basis i)))) z =
        wordSymbol z (List.ofFn a) * (cellSymbol z (project n (basis i)) * cellCoeff u z) := by
    rw [word_coeff hDeriv _ (torus_direction hu _) z, hDeriv d u hu _ z]
  simp only [hq, norm_mul, mul_pow, ← Finset.sum_mul, sum_word_symbols, ← Finset.mul_sum,
    sum_projected_symbols]
  ring

/-- SZ16 L1029–1036. Two additional phase derivatives absorb the projected small divisor. -/
public theorem TorusTangentialControl.of_inputs
    (hDeriv : TorusFourierDerivative.Stmt) (hParseval : TorusParseval.Stmt) :
    TorusTangentialControl.Stmt := by
  classical
  intro d k
  refine ⟨1, one_pos, ?_⟩
  intro n κ _ hκ hlower u hu w hw
  let v := fun x => u x - average u
  let q := fun (i : Fin d) x => fderiv ℝ u x (project n (basis i))
  let Q := fun (i : Fin d) (a : Fin (k + 2) → Fin d) => cellDerivs (List.ofFn a) (q i)
  have hv : TorusSmooth v := ⟨hu.1.sub contDiff_const, fun x p => by simp [v, hu.2 x p]⟩
  have hvw := ((TorusSmoothData.proof d v hv).1 w).1
  have hQ (i a) : TorusSmooth (Q i a) :=
    ((TorusSmoothData.proof d (q i) (torus_direction hu _)).1 (List.ofFn a)).1
  have hleft := (parseval_normSq hParseval hvw).mul_left (κ ^ 2)
  have hright : HasSum (fun z => ∑ i, ∑ a, ‖cellCoeff (Q i a) z‖ ^ 2)
      (∑ i, ∑ a, normLp 2 (torus d) (Q i a) ^ 2) :=
    hasSum_sum fun i _ => hasSum_sum fun a _ => parseval_normSq hParseval (hQ i a)
  have hpoint (z) :
      κ ^ 2 * ‖cellCoeff (cellDerivs w v) z‖ ^ 2 ≤ ∑ i, ∑ a, ‖cellCoeff (Q i a) z‖ ^ 2 := by
    rw [word_coeff hDeriv v hv, centered_coeff hDeriv u hu z,
      sum_projected_word_coeffs hDeriv n u hu z (k + 2)]
    by_cases hz : z = 0
    · simp [hz]
      positivity
    simp only [ite_eq_right hz, norm_mul, mul_pow, ← mul_assoc]
    let L := 2 * Real.pi * ‖lattice z‖
    let P := 2 * Real.pi * ‖project n (lattice z)‖
    have hπ : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le hπ (norm_lattice_ge_one hz)
    have hl : 0 < ‖lattice z‖ := norm_pos_iff.mpr (lattice_ne_zero hz)
    have hp : κ ≤ ‖project n (lattice z)‖ * ‖lattice z‖ ^ 2 := by
      apply (div_le_iff₀ (pow_pos hl 2)).1
      simpa [Real.rpow_neg hl.le, Real.rpow_two, div_eq_mul_inv] using hlower z hz
    have hsmall : κ ≤ P * L ^ 2 := hp.trans (by
      dsimp [P, L]
      exact mul_le_mul
        (le_mul_of_one_le_left (norm_nonneg _) hπ)
        (pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _) hπ) 2)
        (sq_nonneg _) (by positivity))
    have hsym : κ * ‖wordSymbol z w‖ ≤ P * L ^ (k + 2) := calc
      _ ≤ κ * L ^ k := mul_le_mul_of_nonneg_left
        ((word_norm_le z w).trans (pow_le_pow_right₀ hL hw)) hκ.le
      _ ≤ (P * L ^ 2) * L ^ k := mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = _ := by rw [pow_add]; ring
    have hs := pow_le_pow_left₀ (mul_nonneg hκ.le (norm_nonneg _)) hsym 2
    exact mul_le_mul_of_nonneg_right (by simpa [L, P, mul_pow, ← mul_assoc] using hs) (sq_nonneg _)
  have hsq := hleft.tsum_eq.symm.le.trans
    ((hleft.summable.tsum_le_tsum hpoint hright.summable).trans_eq hright.tsum_eq)
  have hcollapse :
      (∑ i, ∑ a, normLp 2 (torus d) (Q i a) ^ 2) ≤
        (∑ i, ∑ a, normLp 2 (torus d) (Q i a)) ^ 2 :=
    (Finset.sum_le_sum fun i _ => Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => lpNorm_nonneg).trans
      (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => lpNorm_nonneg)
  have hle : κ * normLp 2 (torus d) (cellDerivs w v) ≤
        ∑ i, ∑ a, normLp 2 (torus d) (Q i a) :=
    nonneg_le_nonneg_of_sq_le_sq (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => lpNorm_nonneg)
      (by simpa only [← sq, mul_pow] using hsq.trans hcollapse)
  change normLp 2 (torus d) (cellDerivs w v) ≤ 1 / κ * ∑ i, ∑ a, normLp 2 (torus d) (Q i a)
  rw [one_div, ← div_eq_inv_mul]
  exact (le_div_iff₀ hκ).2 (mul_comm κ _ ▸ hle)

end BoundaryLayers
