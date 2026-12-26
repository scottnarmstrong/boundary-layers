/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Phase.SmallMode
import BoundaryLayers.Proofs.Cell.CellColumns.Main
import BoundaryLayers.Proofs.Cell.Effective.Main
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! NOTE §4, using the adjoint cell tensor of SZ17 L491–509 and the lifted
gradient of SZ17 L565–605. -/

open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

public theorem smallMode_p_pos {n : Point d} {k : PhaseMode d}
    (hn : Diophantine n) (hk : k ≠ 0) : 0 < phaseP n k := by
  obtain ⟨_, κ, hκ, hb⟩ := hn
  have hl : lattice k ≠ 0 := by
    intro he
    apply hk
    funext i
    have hi := congrArg (fun v : Point d => v i) he
    simpa [lattice, vec] using hi
  have hp := lt_of_lt_of_le (mul_pos hκ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hl) _)) (hb k hk)
  have he : project n (phaseFreq k) = (2 * Real.pi) • project n (lattice k) := by
    simp [phaseFreq, project, inner_smul_right, smul_sub, smul_smul, mul_comm]
  rw [phaseP, he, norm_smul]
  exact mul_pos (norm_pos_iff.mpr (by positivity : (2 * Real.pi : ℝ) ≠ 0)) hp

private theorem weight_pos (s : ℤ) (k : PhaseMode d) : 0 < phaseWeight 1 s k := by
  unfold phaseWeight
  positivity

private theorem norm_block_le {ι : Type} [Fintype ι] (u : PhaseVec ι) {B : ℝ}
    (h : ∀ a, ‖u a‖ ≤ B) : ‖u‖ ≤ (Fintype.card ι : ℝ) * B := by
  classical
  let b := EuclideanSpace.basisFun ι ℂ
  calc
    ‖u‖ = ‖∑ a, u a • b a‖ := congrArg norm (b.sum_repr u).symm
    _ ≤ ∑ a, ‖u a • b a‖ := norm_sum_le _ _
    _ ≤ ∑ _ : ι, B := Finset.sum_le_sum fun a _ => by
      simpa [norm_smul, b.orthonormal.norm_eq_one] using h a
    _ = _ := by simp

private theorem flux_bound (H : Tensor d m) {M : ℝ} (hM : 0 ≤ M)
    (hH : ∀ i j α β, |H i j α β| ≤ M)
    (n : Point d) (hn : ‖n‖ = 1) (e : PhaseGrad d m) :
    ‖phaseContract n (phaseTensor H e)‖ ≤ (m : ℝ) * d * (d * m * M) * ‖e‖ := by
  have ht (a : Fin d × Fin m) : ‖phaseTensor H e a‖ ≤ (d : ℝ) * m * M * ‖e‖ := by
    change ‖∑ j, ∑ β, (H a.1 j a.2 β : ℂ) * e (j, β)‖ ≤ _
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ j : Fin d, ∑ β : Fin m, M * ‖e‖ := by
        apply Finset.sum_le_sum
        intro j _
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hH _ _ _ _) (PiLp.norm_apply_le e _) (norm_nonneg _) hM
      _ = _ := by simp; ring
  apply (norm_block_le _ (B := (d : ℝ) * (d * m * M * ‖e‖)) ?_).trans
  · simp only [Fintype.card_fin]
    ring_nf
    rfl
  · intro α
    change ‖∑ i, (n i : ℂ) * phaseTensor H e (i, α)‖ ≤ _
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin d, 1 * ((d : ℝ) * m * M * ‖e‖) := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul ((PiLp.norm_apply_le n i).trans_eq hn) (ht (i, α))
          (norm_nonneg _) zero_le_one
      _ = _ := by simp

/- Adapted from BoundaryLayers/Proofs/Trace/NeumannL2PhaseKernel/NeumannKernel.lean. -/
private theorem basis_norm {d : ℕ} (j : Fin d) : ‖basis j‖ = 1 := by
  simp [basis]

private def affineCLM (k : Fin d) (β : Fin m) : Point d →L[ℝ] Value m :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) k).smulRight (basis β)

private theorem affine_derivative (k : Fin d) (β : Fin m) (θ v : Point d) :
    fderiv ℝ (affine k β) θ v = v k • basis β := by
  exact DFunLike.congr_fun ((affineCLM k β).hasFDerivAt (x := θ)).fderiv v

private theorem cell_measurable (d : ℕ) : MeasurableSet (cell d) := by
    have heq : cell d = ⋂ i : Fin d, (fun θ : Point d => θ i) ⁻¹' Ico 0 1 := by
      ext θ
      simp [cell]
    rw [heq]
    exact MeasurableSet.iInter fun i => (PiLp.continuous_apply 2 _ i).measurable measurableSet_Ico

private theorem effective_entry_bound {A : Coeff d m} {χ χstar : Corrector d m}
    {H : Tensor d m} {M J : ℝ} (hM : 0 ≤ M) (_hJ : 0 ≤ J)
    (hA : CoefficientBound 0 M A) (hc : HasCells A χ χstar H)
    (hj : ∀ k β, CellJetBound 1 J (χ k β)) :
    ∀ i k α β, |H i k α β| ≤ (d : ℝ) * m * (M * (1 + J)) := by
  intro i k α β
  have hH := hc.2.2.2.2.2.2.1
  rw [hH]
  have hs := hc.2.2.2.2.1 i k α β
  let f := fun θ => flux A (fun z => affine k β z + χ k β z) i θ α
  have hf (θ : Point d) (hθ : θ ∈ cell d) :
      |f θ| ≤ (d : ℝ) * m * (M * (1 + J)) := by
    have ha (j : Fin d) : ‖fderiv ℝ (affine k β) θ (basis j)‖ ≤ 1 := by
      rw [affine_derivative, norm_smul, basis_norm, mul_one]
      exact (PiLp.norm_apply_le (basis j) k).trans_eq (basis_norm j)
    have hdχ : DifferentiableAt ℝ (χ k β) θ :=
      ((hc.1 k β).1.differentiable (by simp)) θ
    have hdA : DifferentiableAt ℝ (affine k β) θ :=
      (affineCLM k β).differentiableAt
    have hcoord (j : Fin d) (b : Fin m) :
        |derivCoord j (fun z => affine k β z + χ k β z) θ b| ≤ 1 + J := by
      rw [← Real.norm_eq_abs]
      apply (PiLp.norm_apply_le _ b).trans
      unfold derivCoord
      change ‖fderiv ℝ (affine k β + χ k β) θ (basis j)‖ ≤ _
      rw [(hdA.hasFDerivAt.add hdχ.hasFDerivAt).fderiv, add_apply]
      exact (norm_add_le ..).trans (add_le_add (ha j) (hj k β [j] (by simp) θ))
    calc
      _ ≤ ∑ j, ∑ b, |A θ i j α b| * |derivCoord j (fun z => affine k β z + χ k β z) θ b| := by
        change |∑ j, ∑ b, A θ i j α b * derivCoord j
          (fun z => affine k β z + χ k β z) θ b| ≤ _
        refine (Finset.abs_sum_le_sum_abs (s := Finset.univ) (fun j => ∑ b, A θ i j α b * derivCoord j
          (fun z => affine k β z + χ k β z) θ b)).trans ?_
        apply Finset.sum_le_sum
        intro j _
        simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (s := Finset.univ)
          (fun b => A θ i j α b * derivCoord j (fun z => affine k β z + χ k β z) θ b)
      _ ≤ ∑ _ : Fin d, ∑ _ : Fin m, M * (1 + J) := by
        apply Finset.sum_le_sum
        intro j _
        apply Finset.sum_le_sum
        intro b _
        have hA' : |A θ i j α b| ≤ M := by
          simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
            hA 0 le_rfl θ hθ i j α b
        exact mul_le_mul hA' (hcoord j b) (abs_nonneg _) hM
      _ = _ := by simp; ring
  have : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩
  change |∫ θ, f θ ∂torus d| ≤ _
  calc
    _ ≤ ∫ θ, ‖f θ‖ ∂torus d := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f
    _ ≤ ∫ _ : Point d, (d : ℝ) * m * (M * (1 + J)) ∂torus d :=
      integral_mono_ae hs.norm (integrable_const _) ((ae_restrict_mem (cell_measurable d)).mono fun θ hθ =>
        hf θ hθ)
    _ = _ := by simp

private theorem dual_norm {ι : Type} [Fintype ι] (x : PhaseVec ι)
    (w R : ℝ) (hR : 0 ≤ R)
    (h : ∀ β : PhaseVec ι, ‖β‖ ≤ 1 → w * ‖inner ℂ x β‖ ≤ R) :
    w * ‖x‖ ≤ R := by
  by_cases hx : x = 0
  · simpa [hx] using hR
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let β : PhaseVec ι := (‖x‖⁻¹ : ℂ) • x
  have hb : ‖β‖ = 1 := by
    simp [β, norm_smul, Complex.norm_real, hp.ne']
  have hi : ‖inner ℂ x β‖ = ‖x‖ := by
    rw [show β = (‖x‖⁻¹ : ℂ) • x from rfl, inner_smul_right,
      inner_self_eq_norm_sq_to_K, norm_mul, norm_pow]
    simp [Complex.norm_real, pow_two, hp.ne']
  simpa [hi] using h β hb.le

private theorem probe_error_size {n : Point d} {k : PhaseMode d}
    {u : ℝ → PhaseVec (Fin m)} {C : ℝ} (hC : 0 < C)
    (hp : 0 < phaseP n k) (hp' : phaseP n k ≤ 1 / 4)
    (hb : PhaseProbeBound n k u C) :
    let μ := volume.restrict (Ioi (0 : ℝ))
    let p := phaseP n k
    let e := phaseProbeE n k u
    ‖e 0‖ ≤ C * p ∧ p * normLp 2 μ e + normLp 2 μ (deriv e) ≤ 2 * C * p := by
  dsimp only at hb ⊢
  refine ⟨hb.1, ?_⟩
  have hs : Real.sqrt (phaseP n k) ≤ 1 := by
    rw [Real.sqrt_le_iff]
    constructor <;> linarith
  have h1 := mul_le_mul_of_nonneg_left hb.2.1.2 hp.le
  have h2 := hb.2.2.2
  have h3 : C * phaseP n k * Real.sqrt (phaseP n k) ≤ C * phaseP n k := by
    exact mul_le_of_le_one_right (by positivity) hs
  nlinarith

public theorem PhaseSmallMode.of_inputs (solve : PhaseProbeSolve.Stmt)
    (err : PhaseProbeError.Stmt) : PhaseSmallMode.Stmt := by
  intro d s hd
  obtain ⟨r, hr⟩ := err d s hd
  refine ⟨max r (1 + d + 2), ?_⟩
  intro m ell M hm hell hM
  obtain ⟨J, hJ, hj⟩ := CellCorrectorBounds.proof d m 1 ell M hell hM
  obtain ⟨K, hK, hk⟩ := CellHomogenizedEnergy.proof d m ell M hell hM
  obtain ⟨R, hR, herr⟩ := hr m ell M hm hell hM
  let E : ℝ := (d : ℝ) * m * (M * (1 + J))
  let L : ℝ := min ell (1 + K)⁻¹
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hL : 0 < L := lt_min hell (by positivity)
  obtain ⟨P, hP, hsolve⟩ := solve d m L E hd hm hL hE
  let F : ℝ := (m : ℝ) * d * (d * m * E)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  let C : ℝ := 1 + 2 * R * P + F * P + P
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro A hs he hb n v hn hv heq k hkn hp'
  obtain ⟨hea, hsa, hba⟩ := CellAdjointCoefficients.proof d m ell A
  have hb0 : CoefficientBound 0 M (adjoint A) :=
    hba _ _ (fun j hj y hy i l a b => hb j (hj.trans (Nat.zero_le _)) y hy i l a b)
  have hb1 : CoefficientBound (1 + d + 2) M (adjoint A) :=
    hba _ _ (fun j hj y hy i l a b => hb j (hj.trans (le_max_right _ _)) y hy i l a b)
  obtain ⟨χ, χ', H, hc, _⟩ := CellHasCells.proof d m ell (adjoint A) (hea he) (hsa hs)
  have hHeq : H = effective (adjoint A) χ := hc.2.2.2.2.2.2.1
  have hentry := effective_entry_bound hM hJ.le hb0 hc (hj _ _ (hea he) (hsa hs) hb1 hc.1)
  have hbH : CoefficientBound 0 E (fun _ => H) := by
    intro j hj y hy i l a b
    have : j = 0 := by omega
    subst j
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hentry i l a b
  have heH : Elliptic L (fun _ => H) := by
    refine ⟨hL, fun y ξ => ?_⟩
    obtain ⟨hl, hu⟩ := hk _ _ (hea he) (hsa hs) hb0 hc.1 y ξ
    rw [← hHeq] at hl hu
    have hξ : 0 ≤ gradientNormSq ξ := by unfold gradientNormSq; positivity
    have hLK : K ≤ L⁻¹ := by
      have hl' : L ≤ (1 + K)⁻¹ := min_le_right _ _
      have := inv_le_inv₀ (by positivity : 0 < (1 + K)⁻¹) hL |>.2 hl'
      rw [inv_inv] at this
      linarith
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hξ).trans hl,
      hu.trans (mul_le_mul_of_nonneg_right hLK hξ)⟩
  have hpr := smallMode_p_pos hn hkn
  let p := phaseP n k
  let w := phaseWeight 1 s k
  let f := phaseU n v 0
  let h := phaseSlice (traceFlux A n v)
  let μ := volume.restrict (Ioi (0 : ℝ))
  let D := normLp 2 μ (fun t => phaseNorm s (phaseE n v t))
  let Z := phaseNorm s h + phaseNorm s (fun j => phaseP n j • f j)
  let B := Z + D
  have hp : 0 < p := hpr
  have hw : 0 < w := weight_pos s k
  have hD : 0 ≤ D := lpNorm_nonneg
  have hZ : 0 ≤ Z := by unfold Z phaseNorm; positivity
  have hB : 0 ≤ B := add_nonneg hZ hD
  have htest (u : ℝ → PhaseVec (Fin m)) (hu : PhaseProbe H n k u)
      (hbu : PhaseProbeBound n k u P) :
      w * ‖inner ℂ (h k) (u 0) -
        inner ℂ (f k) (phaseContract n (phaseTensor H (phaseProbeE n k u 0)))‖
        ≤ 2 * R * P * p * B := by
    have hh := herr A hs he
      (fun j hj y hy i l a b => hb j (hj.trans (le_max_left _ _)) y hy i l a b)
      χ hc.1 n v hn hv heq k u hkn hp' (hHeq ▸ hu)
    rw [← hHeq] at hh
    obtain ⟨h0, h1⟩ := probe_error_size hP hp hp' hbu
    change w * ‖inner ℂ (h k) (u 0) -
      inner ℂ (f k) (phaseContract n (phaseTensor H (phaseProbeE n k u 0)))‖ ≤
      R * (‖phaseProbeE n k u 0‖ * Z +
        (p * normLp 2 μ (phaseProbeE n k u) +
          normLp 2 μ (deriv (phaseProbeE n k u))) * D) at hh
    refine hh.trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right h0 hZ)
        (mul_le_mul_of_nonneg_right h1 hD)) hR.le |>.trans ?_)
    dsimp [B]
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hR.le hP.le) hp.le) hZ]
  change w * ‖h k‖ ≤ C * p * (B + w * ‖f k‖) ∧
    w * ‖f k‖ ≤ C * (B + w * ‖h k‖ / p)
  have hC1 : 2 * R * P ≤ C := by dsimp [C]; linarith [mul_nonneg hF hP.le]
  have hC2 : F * P ≤ C := by dsimp [C]; linarith [mul_nonneg hR.le hP.le]
  have hC3 : P ≤ C := by dsimp [C]; linarith [mul_nonneg hR.le hP.le, mul_nonneg hF hP.le]
  constructor
  · apply dual_norm _ _ _ (by positivity)
    intro β hβ
    obtain ⟨u, _, hu, _, hbu, _, hu0, _, _⟩ := hsolve H heH hbH n k hn hkn β hβ
    have ht := htest u hu hbu
    rw [hu0] at ht
    have hf := (flux_bound H hE hentry n hn.1 (phaseProbeE n k u 0)).trans
      (mul_le_mul_of_nonneg_left hbu.1 hF)
    have hi := (norm_inner_le_norm (𝕜 := ℂ) (f k) _).trans
      (mul_le_mul_of_nonneg_left hf (norm_nonneg _))
    calc
      _ ≤ w * (‖inner ℂ (h k) β -
          inner ℂ (f k) (phaseContract n (phaseTensor H (phaseProbeE n k u 0)))‖ +
          ‖inner ℂ (f k) (phaseContract n (phaseTensor H (phaseProbeE n k u 0)))‖) := by
        gcongr
        exact norm_le_norm_sub_add _ _
      _ ≤ 2 * R * P * p * B + w * (‖f k‖ * (F * (P * p))) := by
        rw [mul_add]
        exact add_le_add ht (mul_le_mul_of_nonneg_left hi hw.le)
      _ ≤ _ := by
        have h1 := mul_le_mul_of_nonneg_right hC1 (mul_nonneg hp.le hB)
        have h2 := mul_le_mul_of_nonneg_right hC2
          (mul_nonneg hp.le (mul_nonneg hw.le (norm_nonneg (f k))))
        nlinarith
  · have hd' : (w * p) * ‖f k‖ ≤ C * (p * B + w * ‖h k‖) := by
      apply dual_norm _ _ _ (by positivity)
      intro β hβ
      obtain ⟨_, u, _, hu, _, hbu, _, hflux, hu0⟩ := hsolve H heH hbH n k hn hkn β hβ
      have ht := htest u hu hbu
      rw [hflux, inner_smul_right_eq_smul] at ht
      have hi := (norm_inner_le_norm (𝕜 := ℂ) (h k) (u 0)).trans
        (mul_le_mul_of_nonneg_left hu0 (norm_nonneg _))
      have ht' : w * (p * ‖inner ℂ (f k) β‖) ≤
          w * (‖inner ℂ (h k) (u 0) - p • inner ℂ (f k) β‖ +
            ‖inner ℂ (h k) (u 0)‖) := by
        have hh : ‖p • inner ℂ (f k) β‖ = p * ‖inner ℂ (f k) β‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp]
        rw [← hh, norm_sub_rev]
        gcongr
        exact norm_le_norm_sub_add _ _
      rw [mul_add] at ht'
      have h1 := mul_le_mul_of_nonneg_right hC1 (mul_nonneg hp.le hB)
      have h2 := mul_le_mul_of_nonneg_right hC3 (mul_nonneg hw.le (norm_nonneg (h k)))
      have hh := mul_le_mul_of_nonneg_left hi hw.le
      nlinarith
    apply (le_of_mul_le_mul_right ?_ hp)
    calc
      w * ‖f k‖ * p ≤ C * (p * B + w * ‖h k‖) := by simpa [mul_right_comm] using hd'
      _ = C * (B + w * ‖h k‖ / p) * p := by field_simp

end BoundaryLayers
