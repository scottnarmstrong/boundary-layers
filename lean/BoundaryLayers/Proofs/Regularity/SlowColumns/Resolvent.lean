/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Graphs.Energy
import all BoundaryLayers.Proofs.Regularity.Graphs.Energy

/-! The fast resolvent used in the slow-pair lemma. -/

noncomputable section

namespace BoundaryLayers.SlowColumns

private theorem boundedInverse {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [FiniteDimensional ℂ X] (A : X →L[ℂ] X) {b : ℝ} (hb : 0 ≤ b)
    (hA : ∀ z, ‖z‖ ≤ b * ‖A z‖) :
    ∃ N : X →L[ℂ] X, (∀ z, N (A z) = z ∧ A (N z) = z) ∧ ‖N‖ ≤ b := by
  have hinj : Function.Injective A.toLinearMap :=
    (injective_iff_map_eq_zero A.toLinearMap).mpr fun z hz =>
      norm_eq_zero.mp (le_antisymm (by simpa [show A z = 0 from hz] using hA z)
        (norm_nonneg _))
  let e := (LinearEquiv.ofInjectiveOfFinrankEq A.toLinearMap hinj rfl).toContinuousLinearEquiv
  refine ⟨e.symm.toContinuousLinearMap, fun z => ⟨e.symm_apply_apply z, e.apply_symm_apply z⟩, ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ hb
  intro z
  have h := hA (e.symm z)
  rwa [show A (e.symm z) = z from e.apply_symm_apply z] at h

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [FiniteDimensional ℂ U]

public theorem imaginaryResolvent {K : ℝ} (hK : 0 < K)
    {M : U × U →L[ℂ] U × U} (hM : GraphDissipative K⁻¹ K M) (a : ℝ) :
    ∃ N : U × U →L[ℂ] U × U,
      (∀ z, N ((M - (Complex.I * (a : ℂ)) • ContinuousLinearMap.id ℂ (U × U)) z) = z ∧
        (M - (Complex.I * (a : ℂ)) • ContinuousLinearMap.id ℂ (U × U)) (N z) = z) ∧
      ‖N‖ ≤ 2 * K := by
  let μ : ℂ := Complex.I * (a : ℂ)
  let A := M - μ • ContinuousLinearMap.id ℂ (U × U)
  have hμ : starRingEnd ℂ μ + μ = 0 := by
    apply Complex.ext <;> simp [μ]
  refine boundedInverse A (by positivity) ?_
  intro z
  have hMz : M z = A z + μ • z := by
    simp [A, sub_add_cancel]
  have henergy := hM.2 z
  rw [hMz] at henergy
  change (inner ℂ ((A z).1 + μ • z.1) z.2).re +
    (inner ℂ z.1 ((A z).2 + μ • z.2)).re ≤ _ at henergy
  rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    Complex.add_re, Complex.add_re] at henergy
  have hcancel : (starRingEnd ℂ μ * inner ℂ z.1 z.2).re +
      (μ * inner ℂ z.1 z.2).re = 0 := by
    rw [← Complex.add_re, ← add_mul, hμ, zero_mul, Complex.zero_re]
  have hfirst : - (inner ℂ (A z).1 z.2).re ≤ ‖A z‖ * ‖z‖ := by
    calc
      _ ≤ |(inner ℂ (A z).1 z.2).re| := neg_le_abs _
      _ ≤ ‖(A z).1‖ * ‖z.2‖ := Graphs.innerBound _ _
      _ ≤ ‖A z‖ * ‖z‖ := mul_le_mul (norm_fst_le _) (norm_snd_le _) (norm_nonneg _) (norm_nonneg _)
  have hsecond : - (inner ℂ z.1 (A z).2).re ≤ ‖A z‖ * ‖z‖ := by
    calc
      _ ≤ |(inner ℂ z.1 (A z).2).re| := neg_le_abs _
      _ ≤ ‖z.1‖ * ‖(A z).2‖ := Graphs.innerBound _ _
      _ ≤ ‖z‖ * ‖A z‖ := mul_le_mul (norm_fst_le _) (norm_snd_le _) (norm_nonneg _) (norm_nonneg _)
      _ = _ := mul_comm _ _
  have hsq := Graphs.normSq_le_sizeSq z
  change ‖z‖ ^ 2 ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 at hsq
  have hineq : K⁻¹ * ‖z‖ ^ 2 ≤ 2 * ‖A z‖ * ‖z‖ := by
    have hb := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hK.le)
    linarith only [hb, henergy, hcancel, hfirst, hsecond]
  by_cases hz : ‖z‖ = 0
  · rw [hz]
    positivity
  have hzpos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
  apply le_of_mul_le_mul_right _ hzpos
  calc
    ‖z‖ * ‖z‖ = K * (K⁻¹ * ‖z‖ ^ 2) := by
      rw [← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul, pow_two]
    _ ≤ K * (2 * ‖A z‖ * ‖z‖) := mul_le_mul_of_nonneg_left hineq hK.le
    _ = 2 * K * ‖A z‖ * ‖z‖ := by ring

section Triangular

variable {X Y Z : Type}
  [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [FiniteDimensional ℂ Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]

public theorem triangularInverse {K : ℝ} (hK : 2 ≤ K)
    (T : X × Y × Z →L[ℂ] X × Y × Z)
    (A : X →L[ℂ] X) (D : Y →L[ℂ] Y) (H : Z →L[ℂ] Z)
    (B : Y →L[ℂ] X) (C : Z →L[ℂ] X) (F : Z →L[ℂ] Y)
    (hT : ∀ x y z, T (x, y, z) = (A x + B y + C z, D y + F z, H z))
    (hA : ∀ x, ‖x‖ ≤ K * ‖A x‖) (hD : ∀ y, ‖y‖ ≤ K * ‖D y‖)
    (hH : ∀ z, ‖z‖ ≤ K * ‖H z‖) (hB : ‖B‖ ≤ K) (hC : ‖C‖ ≤ K) (hF : ‖F‖ ≤ K) :
    ∃ N : X × Y × Z →L[ℂ] X × Y × Z,
      (∀ w, N (T w) = w ∧ T (N w) = w) ∧ ‖N‖ ≤ K ^ 8 := by
  have hK0 : 0 ≤ K := by linarith
  have hK1 : 1 ≤ K := by linarith
  refine boundedInverse T (by positivity) ?_
  rintro ⟨x, y, z⟩
  let f := T (x, y, z)
  have hf := hT x y z
  change f = _ at hf
  have hf1 : ‖f.1‖ ≤ ‖f‖ := norm_fst_le _
  have hf2 : ‖f.2.1‖ ≤ ‖f‖ := (norm_fst_le _).trans (norm_snd_le _)
  have hf3 : ‖f.2.2‖ ≤ ‖f‖ := (norm_snd_le _).trans (norm_snd_le _)
  have hfz : H z = f.2.2 := congrArg (fun u : X × Y × Z => u.2.2) hf.symm
  have hz : ‖z‖ ≤ K * ‖f‖ := by
    have h := hH z
    rw [hfz] at h
    exact h.trans (mul_le_mul_of_nonneg_left hf3 hK0)
  have hFy : ‖F z‖ ≤ K ^ 2 * ‖f‖ := calc
    ‖F z‖ ≤ ‖F‖ * ‖z‖ := F.le_opNorm _
    _ ≤ K * (K * ‖f‖) := by gcongr
    _ = _ := by ring
  have hDy : D y = f.2.1 - F z := by
    rw [hf]
    change D y = D y + F z - F z
    abel
  have hy : ‖y‖ ≤ K ^ 4 * ‖f‖ := calc
    ‖y‖ ≤ K * ‖D y‖ := hD _
    _ ≤ K * (‖f.2.1‖ + ‖F z‖) := by rw [hDy]; gcongr; exact norm_sub_le _ _
    _ ≤ K * (‖f‖ + K ^ 2 * ‖f‖) := by gcongr
    _ ≤ K ^ 4 * ‖f‖ := by
      have hpow : (1 : ℝ) ≤ K ^ 2 := one_le_pow₀ hK1
      have hstep := mul_le_mul_of_nonneg_right hK (pow_nonneg hK0 2)
      have hcoeff : K * (1 + K ^ 2) ≤ K ^ 4 := by
        have haux : 1 + K ^ 2 ≤ K * K ^ 2 := by linarith
        calc
          _ ≤ K * (K * K ^ 2) := mul_le_mul_of_nonneg_left haux hK0
          _ = _ := by ring
      simpa only [add_mul, mul_assoc, one_mul] using
        (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg f))
  have hAx : A x = f.1 - C z - B y := by
    rw [hf]
    change A x = A x + B y + C z - C z - B y
    abel
  have hBy : ‖B y‖ ≤ K ^ 5 * ‖f‖ := calc
    ‖B y‖ ≤ ‖B‖ * ‖y‖ := B.le_opNorm _
    _ ≤ K * (K ^ 4 * ‖f‖) := by gcongr
    _ = _ := by ring
  have hCz : ‖C z‖ ≤ K ^ 2 * ‖f‖ := calc
    ‖C z‖ ≤ ‖C‖ * ‖z‖ := C.le_opNorm _
    _ ≤ K * (K * ‖f‖) := by gcongr
    _ = _ := by ring
  have hAx_bound : ‖A x‖ ≤ (1 + K ^ 2 + K ^ 5) * ‖f‖ := calc
    _ ≤ ‖f.1‖ + ‖C z‖ + ‖B y‖ := by
      rw [hAx]
      exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ ‖f‖ + K ^ 2 * ‖f‖ + K ^ 5 * ‖f‖ := by gcongr
    _ = _ := by ring
  have hcoeff : K * (1 + K ^ 2 + K ^ 5) ≤ K ^ 8 := by
    have h2 : K ^ 2 ≤ K ^ 5 := pow_le_pow_right₀ hK1 (by decide)
    have h1 : 1 ≤ K ^ 5 := one_le_pow₀ hK1
    have h4 : 3 ≤ K ^ 2 := by nlinarith
    calc
      _ ≤ K * (K ^ 2 * K ^ 5) := by
        apply mul_le_mul_of_nonneg_left _ hK0
        have hb := mul_le_mul_of_nonneg_right h4 (pow_nonneg hK0 5)
        linarith
      _ = _ := by ring
  have hx : ‖x‖ ≤ K ^ 8 * ‖f‖ := calc
    _ ≤ K * ‖A x‖ := hA _
    _ ≤ K * ((1 + K ^ 2 + K ^ 5) * ‖f‖) := mul_le_mul_of_nonneg_left hAx_bound hK0
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg f)
  change max ‖x‖ (max ‖y‖ ‖z‖) ≤ K ^ 8 * ‖f‖
  refine max_le hx (max_le (hy.trans ?_) (hz.trans ?_))
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK1 (by decide)) (norm_nonneg f)
  · simpa using mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hK1 (show 1 ≤ 8 by decide)) (norm_nonneg f)

end Triangular

end BoundaryLayers.SlowColumns
