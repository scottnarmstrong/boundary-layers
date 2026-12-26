/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Data.Formula
public import BoundaryLayers.Statements.Data.Comparison
public import BoundaryLayers.Statements.Cell.Correctors
import BoundaryLayers.Proofs.Data.FormulaBoundsAndExistence.InputSizes
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.CellColumns.Main
import BoundaryLayers.Proofs.Data.GoodSetsAndExponentReduction.Fiber
import BoundaryLayers.Proofs.Dio.CertificateAndArithmeticTail.NormalArithmetic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! Phase product estimates for SZ17 L665–693 and L1283–1325.
The slow variation in AKMP L1681–1694 is estimated along a boundary graph. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

open DataFormula

private def PairBound (w B a b : ℝ) : Prop :=
  |a| ≤ B ∧ |b| ≤ B ∧ |a - b| ≤ B * w

private theorem PairBound.mono {w B D a b : ℝ} (h : PairBound w B a b)
    (hw : 0 ≤ w) (hBD : B ≤ D) : PairBound w D a b :=
  ⟨h.1.trans hBD, h.2.1.trans hBD, h.2.2.trans (mul_le_mul_of_nonneg_right hBD hw)⟩

private theorem PairBound.fixed {w B a : ℝ} (hw : 0 ≤ w) (ha : |a| ≤ B) :
    PairBound w B a a :=
  ⟨ha, ha, by simpa using mul_nonneg ((abs_nonneg a).trans ha) hw⟩

private theorem PairBound.add {w B D a b c e : ℝ} (h : PairBound w B a b)
    (h' : PairBound w D c e) : PairBound w (B + D) (a + c) (b + e) := by
  refine ⟨(abs_add_le ..).trans (add_le_add h.1 h'.1),
    (abs_add_le ..).trans (add_le_add h.2.1 h'.2.1), ?_⟩
  rw [show a + c - (b + e) = (a - b) + (c - e) by ring, add_mul]
  exact (abs_add_le ..).trans (add_le_add h.2.2 h'.2.2)

private theorem PairBound.sub {w B D a b c e : ℝ} (h : PairBound w B a b)
    (h' : PairBound w D c e) : PairBound w (B + D) (a - c) (b - e) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  apply h.add (c := -c) (e := -e)
  exact ⟨by simpa using h'.1, by simpa using h'.2.1, by rw [neg_sub_neg, abs_sub_comm]; exact h'.2.2⟩

private theorem PairBound.mul {w B D a b c e : ℝ} (h : PairBound w B a b)
    (h' : PairBound w D c e) : PairBound w (2 * B * D) (a * c) (b * e) := by
  have hB := (abs_nonneg a).trans h.1
  have hD := (abs_nonneg c).trans h'.1
  have hb : B * D ≤ 2 * B * D := by nlinarith [mul_nonneg hB hD]
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul]
    exact (mul_le_mul h.1 h'.1 (abs_nonneg c) hB).trans hb
  · rw [abs_mul]
    exact (mul_le_mul h.2.1 h'.2.1 (abs_nonneg e) hB).trans hb
  · rw [show a * c - b * e = (a - b) * c + b * (c - e) by ring]
    calc
      _ ≤ |a - b| * |c| + |b| * |c - e| := by simpa only [abs_mul] using abs_add_le ((a - b) * c) (b * (c - e))
      _ ≤ (B * w) * D + B * (D * w) := add_le_add
        (mul_le_mul h.2.2 h'.1 (abs_nonneg _) ((abs_nonneg _).trans h.2.2))
        (mul_le_mul h.2.1 h'.2.2 (abs_nonneg _) hB)
      _ = _ := by ring

private theorem abs_sum_le {ι : Type} [Fintype ι] (f : ι → ℝ) :
    |∑ i, f i| ≤ ∑ i, |f i| := by
  simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ f

private theorem PairBound.sum {ι : Type} [Fintype ι] {w B : ℝ} {a b : ι → ℝ}
    (h : ∀ i, PairBound w B (a i) (b i)) :
    PairBound w (Fintype.card ι * B) (∑ i, a i) (∑ i, b i) := by
  have hsum (v : ι → ℝ) (D : ℝ) (hv : ∀ i, |v i| ≤ D) :
      |∑ i, v i| ≤ Fintype.card ι * D := by
    calc
      _ ≤ ∑ i, |v i| := by simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ v
      _ ≤ ∑ _ : ι, D := Finset.sum_le_sum fun i _ => hv i
      _ = _ := by simp
  refine ⟨hsum a B (fun i => (h i).1), hsum b B (fun i => (h i).2.1), ?_⟩
  rw [← Finset.sum_sub_distrib, mul_assoc]
  exact hsum _ _ (fun i => (h i).2.2)

private theorem coeff_mono {A : Coeff d m} {k r : ℕ} {M D : ℝ}
    (h : CoefficientBound k M A) (hr : r ≤ k) (hMD : M ≤ D) :
    CoefficientBound r D A :=
  fun j hj θ hθ i l α β => (h j (hj.trans hr) θ hθ i l α β).trans hMD

private theorem normal_entries {n n' : Point d} (hn : ‖n‖ = 1) (hn' : ‖n'‖ = 1)
    {w : ℝ} (hw : ‖n - n'‖ ≤ w) (i : Fin d) : PairBound w 1 (n i) (n' i) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [Real.norm_eq_abs, hn] using PiLp.norm_apply_le n i
  · simpa [Real.norm_eq_abs, hn'] using PiLp.norm_apply_le n' i
  · simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (n - n') i).trans hw

private theorem normal_block_entries {T : Tensor d m} {n n' : Point d} {w B : ℝ}
    (hT : ∀ i j α β, |T i j α β| ≤ B) (h : ∀ i, PairBound w 1 (n i) (n' i))
    (hw : 0 ≤ w) (α β : Fin m) :
    PairBound w (d * (d * (2 * (2 * 1 * B) * 1))) (normalBlock T n α β)
      (normalBlock T n' α β) := by
  simpa only [normalBlock, Matrix.of_apply, Fintype.card_fin] using
    (PairBound.sum fun i => PairBound.sum fun j =>
      ((h i).mul (.fixed hw (hT i j α β))).mul (h j))

private theorem inverse_entries {P Q : Block m} {w R B : ℝ}
    (hw : 0 ≤ w) (hR : 0 ≤ R)
    (hP : IsUnit P.det) (hQ : IsUnit Q.det)
    (hp : ∀ i j, |P⁻¹ i j| ≤ R) (hq : ∀ i j, |Q⁻¹ i j| ≤ R)
    (hb : ∀ i j, PairBound w B (P i j) (Q i j)) (i j : Fin m) :
    PairBound w (R + m * (m * (R * (B * R)))) (P⁻¹ i j) (Q⁻¹ i j) := by
  have hident : P⁻¹ - Q⁻¹ = P⁻¹ * ((Q - P) * Q⁻¹) := by
    rw [Matrix.sub_mul, Matrix.mul_nonsing_inv _ hQ, Matrix.mul_sub, mul_one,
      ← mul_assoc, Matrix.nonsing_inv_mul _ hP, one_mul]
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb i j).1
  have hsize : R ≤ R + m * (m * (R * (B * R))) := le_add_of_nonneg_right (by positivity)
  refine ⟨(hp i j).trans hsize, (hq i j).trans hsize, ?_⟩
  have hi := congrFun (congrFun hident i) j
  simp only [Matrix.sub_apply, Matrix.mul_apply] at hi
  rw [hi]
  calc
    _ ≤ ∑ k, |P⁻¹ i k| * (∑ l, |Q k l - P k l| * |Q⁻¹ l j|) := by
      refine (abs_sum_le (fun k => P⁻¹ i k * ∑ l, (Q k l - P k l) * Q⁻¹ l j)).trans ?_
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa only [abs_mul] using abs_sum_le (fun l => (Q k l - P k l) * Q⁻¹ l j)
    _ ≤ ∑ _ : Fin m, R * (∑ _ : Fin m, (B * w) * R) := by
      apply Finset.sum_le_sum
      intro k _
      refine mul_le_mul (hp i k) (Finset.sum_le_sum fun l _ => ?_)
        (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) hR
      exact mul_le_mul (by rw [abs_sub_comm]; exact (hb k l).2.2)
        (hq l j) (abs_nonneg _) (mul_nonneg hB hw)
    _ = m * (m * (R * (B * R))) * w := by simp; ring
    _ ≤ _ := by nlinarith [mul_nonneg hR hw]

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
        refine (abs_sum_le (fun j => ∑ b, A θ i j α b * derivCoord j
          (fun z => affine k β z + χ k β z) θ b)).trans ?_
        apply Finset.sum_le_sum
        intro j _
        simpa only [abs_mul] using abs_sum_le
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

private theorem effective_elliptic
    {A : Coeff d m} {χ χstar : Corrector d m} {H : Tensor d m} {ℓ M K : ℝ}
    (hK : 0 < K)
    (hbound : ∀ (A : Coeff d m) (χ : Corrector d m),
      Elliptic ℓ A → SmoothCoefficients A → CoefficientBound 0 M A → IsCorrector A χ →
      ∀ y ξ, ℓ * gradientNormSq ξ ≤ energyForm (fun _ => effective A χ) y ξ ∧
        energyForm (fun _ => effective A χ) y ξ ≤ K * gradientNormSq ξ)
    (he : Elliptic ℓ A) (hs : SmoothCoefficients A) (hA : CoefficientBound 0 M A)
    (hc : HasCells A χ χstar H) :
    Elliptic (min ℓ (1 + K)⁻¹) (fun _ => H) := by
  have h1 : 0 < 1 + K := by linarith
  have hp : 0 < min ℓ (1 + K)⁻¹ := lt_min he.1 (inv_pos.mpr h1)
  refine ⟨hp, fun y ξ => ?_⟩
  rw [hc.2.2.2.2.2.2.1]
  have hh := hbound A χ he hs hA hc.1 y ξ
  have hsq : 0 ≤ gradientNormSq ξ := by unfold gradientNormSq; positivity
  have hi : K ≤ (min ℓ (1 + K)⁻¹)⁻¹ :=
    (by linarith : K ≤ 1 + K).trans
      (by simpa using inv_anti₀ hp (min_le_right ℓ (1 + K)⁻¹))
  exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hsq).trans hh.1,
    hh.2.trans (mul_le_mul_of_nonneg_right hi hsq)⟩

private theorem abs_average_le {f a b : Point d → ℝ}
    (hf : Integrable f (torus d)) (ha : MemLp a 2 (torus d)) (hb : MemLp b 2 (torus d))
    (h : ∀ θ ∈ cell d, |f θ| ≤ |a θ| * |b θ|) :
    |average f| ≤ lpNorm a 2 (torus d) * lpNorm b 2 (torus d) := by
  have hmul := ha.norm.integrable_mul hb.norm
  have hcs : (∫ θ, |a θ| * |b θ| ∂torus d) ≤
      lpNorm a 2 (torus d) * lpNorm b 2 (torus d) := by
    have heq : (∫ θ, |a θ| * |b θ| ∂torus d) =
        inner ℝ (ha.norm.toLp _) (hb.norm.toLp _) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [ha.norm.coeFn_toLp, hb.norm.coeFn_toLp] with θ hθ hθ'
      rw [hθ, hθ']
      simp [Real.norm_eq_abs, mul_comm]
    rw [heq]
    exact (le_abs_self _).trans (by
      simpa only [Lp.norm_toLp, toReal_eLpNorm, lpNorm_norm ha.aestronglyMeasurable,
        lpNorm_norm hb.aestronglyMeasurable] using
        abs_real_inner_le_norm (ha.norm.toLp _) (hb.norm.toLp _))
  calc
    _ ≤ ∫ θ, ‖f θ‖ ∂torus d := by
      simpa only [Real.norm_eq_abs, average] using norm_integral_le_integral_norm f
    _ ≤ ∫ θ, |a θ| * |b θ| ∂torus d :=
      integral_mono_ae hf.norm hmul ((ae_restrict_mem (cell_measurable d)).mono h)
    _ ≤ _ := hcs

private theorem l2_size {ι : Type} [Fintype ι] {Ω : Domain d} {g : BoundaryInput d ι}
    (hd : 2 ≤ d) (hg : SmoothDatum g) :
    MemLp (c1Size Ω g) 2 (torus d) ∧ lpNorm (c1Size Ω g) 2 (torus d) = rmsC1 Ω g := by
  have hs := DataInputSizes.proof Ω hd g hg
  have hmeas : AEStronglyMeasurable (c1Size Ω g) (torus d) := hs.2.2.1.aestronglyMeasurable
  have hn (θ : Point d) : ‖c1Size Ω g θ‖ = c1Size Ω g θ :=
    Real.norm_of_nonneg (hs.2.2.2.2.1 θ)
  refine ⟨(memLp_two_iff_integrable_sq_norm hmeas).2 (by
    simpa only [hn] using hs.2.2.2.2.2.1), ?_⟩
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hmeas, rmsC1,
    average, Real.sqrt_eq_rpow]
  norm_num [hn, Real.rpow_two]

private theorem average_coord {ι : Type} [Fintype ι] {f : Point d → Vec ι}
    (hf : Integrable f (torus d)) (i : ι) :
    average f i = average (fun θ => f θ i) := by
  exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℝ) i).integral_comp_comm hf).symm

private theorem phase_average_estimate {ι ι' : Type} [Fintype ι] [Fintype ι']
    (Ω : Domain d) (hd : 2 ≤ d) {γ L R D : ℝ} (hγ : 0 < γ)
    (hL : 0 ≤ L) (hR : 0 ≤ R) (hD : 0 ≤ D)
    (g : BoundaryInput d ι) (hg : SmoothDatum g)
    (hslow : ∀ θ ∈ cell d, ∀ x ∈ boundary Ω, ∀ y ∈ boundary Ω,
      ‖g (x, θ) - g (y, θ)‖ ≤ L * dist x y * c1Size Ω g θ)
    (p : Point d → Point d → Vec ι') (K : Point d → Point d → ι' → ι → ℝ)
    (hp : ∀ x ∈ boundary Ω, 0 < boundaryKappa Ω x → Integrable (p x) (torus d))
    (hformula : ∀ x ∈ boundary Ω, 0 < boundaryKappa Ω x → ∀ θ i,
      p x θ i = ∑ j, K x θ i j * g (x, θ) j)
    (hpair : ∀ x ∈ boundary Ω, 0 < boundaryKappa Ω x →
      ∀ y ∈ boundary Ω, 0 < boundaryKappa Ω y →
      ∃ w : Point d → ℝ, MemLp w 2 (torus d) ∧
        lpNorm w 2 (torus d) ≤ D * dist x y *
          (boundaryKappa Ω x ^ (-γ) + boundaryKappa Ω y ^ (-γ)) ∧
        ∀ θ ∈ cell d, ∀ i j, PairBound (w θ) R (K x θ i j) (K y θ i j)) :
    DataTwoPointBound Ω γ (fun x => average (p x))
      ((1 + (Fintype.card ι' * Fintype.card ι : ℝ) * R * (1 + D + L)) * rmsC1 Ω g) := by
  let I : ℝ := Fintype.card ι
  let J : ℝ := Fintype.card ι'
  let C := 1 + J * I * R * (1 + D + L)
  have hI : 0 ≤ I := by positivity
  have hJ : 0 ≤ J := by positivity
  have : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩
  obtain ⟨hc, hcNorm⟩ := l2_size hd hg
  have hs := (DataInputSizes.proof Ω hd g hg).2.2.2.2.1
  have hrms := Real.sqrt_nonneg (average fun θ => c1Size Ω g θ ^ 2)
  have hconst (a : ℝ) (ha : 0 ≤ a) :
      lpNorm (fun _ : Point d => a) 2 (torus d) = a := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp)
      aestronglyMeasurable_const]
    norm_num [Real.norm_eq_abs, abs_of_nonneg ha, Real.rpow_two, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq ha]
  have hint (x : Point d) (hx : x ∈ boundary Ω) (hgx : 0 < boundaryKappa Ω x) (i : ι') :
      Integrable (fun θ => p x θ i) (torus d) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι' => ℝ) i).integrable_comp (hp x hx hgx)
  have hcr : J * (I * R) ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hJ hI) hR) (add_nonneg hD hL)]
  constructor
  · intro x hx hgx
    obtain ⟨w, _, _, hw⟩ := hpair x hx hgx x hx hgx
    have hcoord (i : ι') : |average (p x) i| ≤ I * R * rmsC1 Ω g := by
      rw [average_coord (hp x hx hgx)]
      have hb := abs_average_le (hint x hx hgx i) (memLp_const (I * R) (μ := torus d) (p := 2)) hc
        (fun θ hθ => ?_)
      · rwa [hconst _ (mul_nonneg hI hR), hcNorm] at hb
      · rw [abs_of_nonneg (mul_nonneg hI hR), abs_of_nonneg (hs θ), hformula x hx hgx θ i]
        calc
          _ ≤ ∑ j, |K x θ i j| * |g (x, θ) j| := by
            simpa only [abs_mul] using abs_sum_le (fun j => K x θ i j * g (x, θ) j)
          _ ≤ ∑ _ : ι, R * c1Size Ω g θ := Finset.sum_le_sum fun j _ =>
            mul_le_mul (hw θ hθ i j).1
              ((PiLp.norm_apply_le (g (x, θ)) j).trans (slice_sizes Ω hd g hg hθ hx).1)
              (abs_nonneg _) hR
          _ = _ := by simp [I, mul_assoc]
    exact (vec_norm_le _ _ hcoord).trans (by
      change J * (I * R * rmsC1 Ω g) ≤ C * rmsC1 Ω g
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcr hrms)
  · intro x hx hgx y hy hgy
    obtain ⟨w, hwm, hwB, hw⟩ := hpair x hx hgx y hy hgy
    let S := boundaryKappa Ω x ^ (-γ) + boundaryKappa Ω y ^ (-γ)
    have hS : 1 ≤ S := by
      have hk : boundaryKappa Ω x ≤ 1 := by
        classical
        simpa [boundaryKappa, hx] using (DioKappaFacts.proof.2.1 (Ω.normal x)).2
      have hx' : 1 ≤ boundaryKappa Ω x ^ (-γ) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hgx hk (neg_nonpos.mpr hγ.le)
      exact hx'.trans (le_add_of_nonneg_right (Real.rpow_nonneg hgy.le _))
    let v := fun θ => (I * R) * (w θ + L * dist x y)
    have hv : MemLp v 2 (torus d) :=
      (hwm.add (memLp_const (L * dist x y))).const_mul (I * R)
    have hcoord (i : ι') :
        |(average (p x) - average (p y)) i| ≤ lpNorm v 2 (torus d) * rmsC1 Ω g := by
      rw [PiLp.sub_apply, average_coord (hp x hx hgx), average_coord (hp y hy hgy),
        average, average, ← integral_sub (hint x hx hgx i) (hint y hy hgy i)]
      have ha := abs_average_le ((hint x hx hgx i).sub (hint y hy hgy i)) hv hc (fun θ hθ => ?_)
      · rwa [hcNorm] at ha
      · rw [abs_of_nonneg (hs θ)]
        have hb (j : ι) :
            |K x θ i j * g (x, θ) j - K y θ i j * g (y, θ) j| ≤
              R * (w θ + L * dist x y) * c1Size Ω g θ := by
          have hδ := (PiLp.norm_apply_le (g (x, θ) - g (y, θ)) j).trans (hslow θ hθ x hx y hy)
          have hval := (PiLp.norm_apply_le (g (x, θ)) j).trans (slice_sizes Ω hd g hg hθ hx).1
          rw [show K x θ i j * g (x, θ) j - K y θ i j * g (y, θ) j =
            (K x θ i j - K y θ i j) * g (x, θ) j +
              K y θ i j * (g (x, θ) j - g (y, θ) j) by ring]
          calc
            _ ≤ |K x θ i j - K y θ i j| * |g (x, θ) j| +
                |K y θ i j| * |g (x, θ) j - g (y, θ) j| := by
              rw [← abs_mul, ← abs_mul]
              exact abs_add_le _ _
            _ ≤ (R * w θ) * c1Size Ω g θ + R * (L * dist x y * c1Size Ω g θ) :=
              add_le_add (mul_le_mul (hw θ hθ i j).2.2 hval (abs_nonneg _)
                ((abs_nonneg _).trans (hw θ hθ i j).2.2))
                (mul_le_mul (hw θ hθ i j).2.1 hδ (abs_nonneg _) hR)
            _ = _ := by ring
        change |p x θ i - p y θ i| ≤ _
        rw [hformula x hx hgx, hformula y hy hgy, ← Finset.sum_sub_distrib]
        calc
          _ ≤ ∑ j, |K x θ i j * g (x, θ) j - K y θ i j * g (y, θ) j| :=
            abs_sum_le _
          _ ≤ ∑ _ : ι, R * (w θ + L * dist x y) * c1Size Ω g θ :=
            Finset.sum_le_sum fun j _ => hb j
          _ = v θ * c1Size Ω g θ := by simp [v, I]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self _) (hs θ)
    have hvB : lpNorm v 2 (torus d) ≤ I * R * ((D + L) * dist x y * S) := by
      change lpNorm ((I * R) • (w + fun _ => L * dist x y)) 2 (torus d) ≤ _
      rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (mul_nonneg hI hR)]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hI hR)
      refine (lpNorm_add_le hwm (by norm_num)).trans ?_
      rw [hconst _ (mul_nonneg hL dist_nonneg)]
      have haux : L * dist x y ≤ L * dist x y * S :=
        le_mul_of_one_le_right (mul_nonneg hL dist_nonneg) hS
      linarith only [add_le_add hwB haux]
    calc
      _ ≤ J * (lpNorm v 2 (torus d) * rmsC1 Ω g) := vec_norm_le _ _ hcoord
      _ ≤ J * (I * R * ((D + L) * dist x y * S) * rmsC1 Ω g) := by
        gcongr
      _ = (J * I * R * (D + L)) * (rmsC1 Ω g * dist x y * S) := by ring
      _ ≤ C * (rmsC1 Ω g * dist x y * S) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp [C]
        nlinarith [mul_nonneg (mul_nonneg hJ hI) hR]
      _ = _ := by ring

private def traceDiff (n n' : Point d) (V V' : CylinderCorrector d m)
    (j : Fin d) (β : Fin m) (θ : Point d) : Vec (Fin d × Fin m) :=
  liftStack (fun i z => liftDeriv n i (V j β) z - liftDeriv n' i (V' j β) z) (θ, 0)

private def traceWeight (n n' : Point d) (V V' : CylinderCorrector d m) (θ : Point d) : ℝ :=
  ‖n - n'‖ + ∑ a : Fin d × Fin m, ‖traceDiff n n' V V' a.1 a.2 θ‖

private theorem trace_weight_normal (n n' : Point d) (V V' : CylinderCorrector d m) (θ : Point d) :
    ‖n - n'‖ ≤ traceWeight n n' V V' θ :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)

private theorem trace_weight_entries {n n' : Point d} {V V' : CylinderCorrector d m} {T : ℝ}
    (hV : ∀ i j β θ, ‖liftDeriv n i (V j β) (θ, 0)‖ ≤ T)
    (hV' : ∀ i j β θ, ‖liftDeriv n' i (V' j β) (θ, 0)‖ ≤ T)
    (hT : 1 ≤ T) (θ : Point d) (i j : Fin d) (α β : Fin m) :
    PairBound (traceWeight n n' V V' θ) T
      (liftDeriv n i (V j β) (θ, 0) α) (liftDeriv n' i (V' j β) (θ, 0) α) := by
  have h : ‖traceDiff n n' V V' j β θ‖ ≤ traceWeight n n' V V' θ :=
    (Finset.single_le_sum (f := fun a : Fin d × Fin m => ‖traceDiff n n' V V' a.1 a.2 θ‖)
      (fun a _ => norm_nonneg _) (Finset.mem_univ (j, β))).trans
      (le_add_of_nonneg_left (norm_nonneg _))
  exact ⟨(PiLp.norm_apply_le _ α).trans (hV i j β θ),
    (PiLp.norm_apply_le _ α).trans (hV' i j β θ),
    ((PiLp.norm_apply_le (traceDiff n n' V V' j β θ) (i, α)).trans h).trans
      (le_mul_of_one_le_left (by exact (norm_nonneg _).trans h) hT)⟩

private theorem trace_weight_lp {n n' : Point d} {V V' : CylinderCorrector d m} {T P : ℝ}
    (hP : 1 ≤ P)
    (htrace : ∀ j β, LpBound 2 (torus d) (traceDiff n n' V V' j β) (T * ‖n - n'‖ * P)) :
    MemLp (traceWeight n n' V V') 2 (torus d) ∧
    lpNorm (traceWeight n n' V V') 2 (torus d) ≤ (1 + d * m * T) * ‖n - n'‖ * P := by
  have : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩
  let f := fun a : Fin d × Fin m => traceDiff n n' V V' a.1 a.2
  have hf (a) : MemLp (f a) 2 (torus d) := by
    simpa only [LpBound, exponent, ENNReal.ofReal_ofNat, f] using (htrace a.1 a.2).1
  have hfn (a) := (hf a).norm
  let F := fun a : Fin d × Fin m => fun θ => ‖f a θ‖
  have hc : MemLp (fun _ : Point d => ‖n - n'‖) 2 (torus d) := memLp_const _
  have hsum : MemLp (∑ a, F a) 2 (torus d) := memLp_finsetSum' _ fun a _ => hfn a
  have heq : traceWeight n n' V V' = (fun _ => ‖n - n'‖) + ∑ a, F a := by
    ext θ
    simp [traceWeight, F, f, Finset.sum_apply]
  rw [heq]
  refine ⟨hc.add hsum, (lpNorm_add_le hc (by norm_num)).trans ?_⟩
  have hconst : lpNorm (fun _ : Point d => ‖n - n'‖) 2 (torus d) = ‖n - n'‖ := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) aestronglyMeasurable_const]
    norm_num [Real.norm_of_nonneg (norm_nonneg _), Real.rpow_two, ← Real.sqrt_eq_rpow]
  have hfnB (a : Fin d × Fin m) : lpNorm (F a) 2 (torus d) ≤ T * ‖n - n'‖ * P := by
    rw [show F a = fun θ => ‖f a θ‖ from rfl, lpNorm_norm (hf a).aestronglyMeasurable]
    simpa only [normLp, exponent, ENNReal.ofReal_ofNat, f] using (htrace a.1 a.2).2
  have hsumB : lpNorm (∑ a, F a) 2 (torus d) ≤ (d : ℝ) * m * (T * ‖n - n'‖ * P) := by
    calc
      _ ≤ ∑ a, lpNorm (F a) 2 (torus d) :=
        lpNorm_sum_le (fun a _ => hfn a) (by norm_num)
      _ ≤ ∑ _ : Fin d × Fin m, T * ‖n - n'‖ * P :=
        Finset.sum_le_sum fun a _ => hfnB a
      _ = _ := by simp
  rw [hconst]
  calc
    _ ≤ ‖n - n'‖ * P + (d : ℝ) * m * (T * ‖n - n'‖ * P) :=
      add_le_add (le_mul_of_one_le_right (norm_nonneg _) hP) hsumB
    _ = _ := by ring

private theorem fderiv_basis_sum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Point d →L[ℝ] E) (v : Point d) : L v = ∑ i, v i • L (basis i) := by
  conv_lhs => rw [← basis_sum v, map_sum]
  simp only [map_smul, basis]

private theorem lift_direction (n w : Point d) (v : LiftFunction d m) (θ : Point d) :
    fderiv ℝ v (θ, 0) (project n w, -inner ℝ n w) =
      ∑ i, w i • liftDeriv n i v (θ, 0) := by
  let P := ContinuousLinearMap.id ℝ (Point d) - (innerSL ℝ n).smulRight n
  let Q := P.prod (-(innerSL ℝ n))
  simpa only [Q, P, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    sub_apply, neg_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, project, liftDeriv, basis, EuclideanSpace.inner_single_right,
    conj_trivial, one_mul] using fderiv_basis_sum ((fderiv ℝ v (θ, 0)).comp Q) w

private theorem depth_identity {n : Point d} (hn : ‖n‖ = 1)
    (v : LiftFunction d m) (θ : Point d) :
    -fderiv ℝ v (θ, 0) (0, 1) = ∑ i, n i • liftDeriv n i v (θ, 0) := by
  have hs : inner ℝ n n = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have h := lift_direction n n v θ
  rw [hs, project, hs, one_smul, sub_self,
    show ((0, -1) : Point d × ℝ) = -((0, 1) : Point d × ℝ) by simp, map_neg] at h
  exact h

private theorem layer_tangent (n : Point d) (v : LiftFunction d m)
    (hv : SmoothNear (cylinder d) v) (θ : Point d) (i j : Fin d) :
    fderiv ℝ (fun z => v (z, 0)) θ (tangent n i j) =
      n i • liftDeriv n j v (θ, 0) - n j • liftDeriv n i v (θ, 0) := by
  obtain ⟨U, hU, hsub, hu⟩ := hv
  have hf : ContDiffAt ℝ (∞ : ℕ∞ω) v (θ, 0) :=
    hu.contDiffAt (hU.mem_nhds (hsub (by simp [cylinder])))
  have hdiff := hf.differentiableAt (by simp)
  let L := fderiv ℝ v (θ, 0)
  have hs : HasFDerivAt (fun z : Point d => (z, (0 : ℝ)))
      (ContinuousLinearMap.inl ℝ (Point d) ℝ) θ :=
    (hasFDerivAt_id θ).prodMk (hasFDerivAt_const 0 θ)
  change fderiv ℝ (v ∘ fun z => (z, 0)) θ (tangent n i j) = _
  rw [(hdiff.hasFDerivAt.comp θ hs).fderiv]
  change L (tangent n i j, 0) = _
  have he : (tangent n i j, (0 : ℝ)) =
      n i • (project n (basis j), -n j) - n j • (project n (basis i), -n i) := by
    apply Prod.ext
    · simp only [Prod.fst_sub, Prod.smul_fst, project, basis, EuclideanSpace.inner_single_right,
        conj_trivial, one_mul, smul_sub, smul_smul]
      rw [mul_comm (n i) (n j)]
      unfold tangent basis
      abel
    · simp [mul_comm]
  rw [he, map_sub, map_smul, map_smul]
  rfl

private def blockRadius (d : ℕ) (B : ℝ) : ℝ := d * (d * (2 * (2 * 1 * B) * 1))

private def invRadius (d m : ℕ) (E R : ℝ) : ℝ :=
  R + m * (m * (R * (blockRadius d E * R)))

private def dirRadius (d m : ℕ) (M J T E R : ℝ) : ℝ :=
  m * (2 * (m * (2 * invRadius d m E R * (1 + d * (2 * 1 * (d * (2 * 1 * J) + d * (2 * 1 * T)))))) *
    blockRadius d M)

private def neuRadius (d m : ℕ) (J T E R : ℝ) : ℝ :=
  m * (2 * (m * (2 * (d * (2 * 1 * E)) * invRadius d m E R)) *
    ((2 * 1 * (1 + J) + 2 * 1 * (1 + J)) + (2 * 1 * T + 2 * 1 * T)))

private theorem inverse_column_entries {B : Block m} {R : ℝ}
    (h : ∀ b : Value m, ‖vec (B.mulVec fun i => b i)‖ ≤ R * ‖b‖) (i j : Fin m) :
    |B i j| ≤ R := by
  have hcoord := (PiLp.norm_apply_le (vec (B.mulVec fun i => basis j i)) i).trans (h (basis j))
  rw [basis_norm, mul_one] at hcoord
  simpa [vec, Matrix.mulVec, dotProduct, basis, PiLp.single_apply] using hcoord

private theorem dirichlet_multiplier_pair {A : Coeff d m} {H : Tensor d m} {χ : Corrector d m}
    {n n' θ : Point d} {V V' : CylinderCorrector d m} {w M J T E R : ℝ}
    (hw : 0 ≤ w) (hn : ‖n‖ = 1) (hn' : ‖n'‖ = 1)
    (hN : ∀ i, PairBound w 1 (n i) (n' i))
    (hA : ∀ i j α β, |A θ i j α β| ≤ M)
    (hJ : ∀ i k α β, |derivCoord i (χ k β) θ α| ≤ J)
    (hT : ∀ i k α β, PairBound w T
      (liftDeriv n i (V k β) (θ, 0) α) (liftDeriv n' i (V' k β) (θ, 0) α))
    (hInv : ∀ α β, PairBound w (invRadius d m E R) ((normalBlock H n)⁻¹ α β)
      ((normalBlock H n')⁻¹ α β)) (α β : Fin m) :
    PairBound w (dirRadius d m M J T E R)
      (dirichletMultiplier A H χ V n θ α β) (dirichletMultiplier A H χ V' n' θ α β) := by
  have hslope (α β : Fin m) :
      PairBound w (1 + d * (2 * 1 * (d * (2 * 1 * J) + d * (2 * 1 * T))))
        (normalSlope χ V n θ α β) (normalSlope χ V' n' θ α β) := by
    have hrewrite (n : Point d) (hu : ‖n‖ = 1) (W : CylinderCorrector d m) :
        normalSlope χ W n θ α β = (1 : Block m) α β +
          ∑ k, n k * ((∑ i, n i * derivCoord i (χ k β) θ α) +
            ∑ i, n i * liftDeriv n i (W k β) (θ, 0) α) := by
      simp only [normalSlope, Matrix.add_apply, Matrix.of_apply]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [sub_eq_add_neg, ← PiLp.neg_apply, depth_identity hu,
        fderiv_basis_sum (fderiv ℝ (χ k β) θ) n]
      let coord := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) α
      change n k * (coord (∑ i, n i • fderiv ℝ (χ k β) θ (basis i)) +
        coord (∑ i, n i • liftDeriv n i (W k β) (θ, 0))) = _
      rw [map_sum, map_sum]
      rfl
    rw [hrewrite n hn V, hrewrite n' hn' V']
    have hone : |(1 : Block m) α β| ≤ 1 := by
      by_cases h : α = β <;> simp [Matrix.one_apply, h]
    simpa only [Fintype.card_fin] using (PairBound.fixed hw hone).add
      (PairBound.sum fun k => (hN k).mul
        ((PairBound.sum fun i => (hN i).mul (.fixed hw (hJ i k α β))).add
          (PairBound.sum fun i => (hN i).mul (hT i k α β))))
  simpa only [dirRadius, blockRadius, dirichletMultiplier, Matrix.mul_apply,
    Matrix.transpose_apply, Fintype.card_fin] using
    (PairBound.sum fun a => (PairBound.sum fun b => (hInv α b).mul (hslope a b)).mul
      (normal_block_entries hA hN hw a β))

private theorem neumann_derivative_pair {χ : Corrector d m} {A : Coeff d m} {H : Tensor d m}
    (hc : IsCorrector (adjoint A) χ) {n n' θ : Point d} {V V' : CylinderCorrector d m}
    (hV : NeumannLayers A H χ n V) (hV' : NeumannLayers A H χ n' V')
    {w J T : ℝ} (hw : 0 ≤ w)
    (hN : ∀ i, PairBound w 1 (n i) (n' i))
    (hJ : ∀ i k α β, |derivCoord i (χ k β) θ α| ≤ J)
    (hT : ∀ i k α β, PairBound w T
      (liftDeriv n i (V k β) (θ, 0) α) (liftDeriv n' i (V' k β) (θ, 0) α))
    (i j k : Fin d) (α β : Fin m) :
    PairBound w ((2 * 1 * (1 + J) + 2 * 1 * (1 + J)) + (2 * 1 * T + 2 * 1 * T))
      (fderiv ℝ (fun y => affine k β y + χ k β y + V k β (y, 0)) θ (tangent n i j) α)
      (fderiv ℝ (fun y => affine k β y + χ k β y + V' k β (y, 0)) θ (tangent n' i j) α) := by
  let f := affine k β + χ k β
  have hf : HasFDerivAt f (affineCLM k β + fderiv ℝ (χ k β) θ) θ :=
    (affineCLM k β).hasFDerivAt.add (((hc k β).1.differentiable (by simp)) θ).hasFDerivAt
  have hsplit (v : LiftFunction d m) (hv : SmoothNear (cylinder d) v) (n : Point d) :
      fderiv ℝ (fun y => affine k β y + χ k β y + v (y, 0)) θ (tangent n i j) α =
        (n i * fderiv ℝ f θ (basis j) α - n j * fderiv ℝ f θ (basis i) α) +
          (n i * liftDeriv n j v (θ, 0) α - n j * liftDeriv n i v (θ, 0) α) := by
    have hv' := hv
    obtain ⟨U, hU, hsub, hu⟩ := hv'
    have hd : DifferentiableAt ℝ v (θ, 0) :=
      (hu.contDiffAt (hU.mem_nhds (hsub (by simp [cylinder])))).differentiableAt (by simp)
    have hd' : DifferentiableAt ℝ (fun y => v (y, 0)) θ :=
      hd.comp θ (differentiableAt_id.prodMk (differentiableAt_const 0))
    change fderiv ℝ (f + fun y => v (y, 0)) θ (tangent n i j) α = _
    rw [(hf.differentiableAt.hasFDerivAt.add hd'.hasFDerivAt).fderiv, add_apply,
      PiLp.add_apply, layer_tangent n v hv]
    simp [tangent, PiLp.sub_apply, PiLp.smul_apply]
  have hb (r : Fin d) : |fderiv ℝ f θ (basis r) α| ≤ 1 + J := by
    rw [hf.fderiv, add_apply, PiLp.add_apply]
    apply (abs_add_le _ _).trans
    apply add_le_add _ (hJ r k α β)
    exact (PiLp.norm_apply_le _ α).trans (by
      change ‖basis r k • basis β‖ ≤ 1
      rw [norm_smul, basis_norm, mul_one]
      exact (PiLp.norm_apply_le (basis r) k).trans_eq (basis_norm r))
  rw [hsplit _ (hV.2 k β).1.1.1, hsplit _ (hV'.2 k β).1.1.1]
  exact (((hN i).mul (.fixed hw (hb j))).sub ((hN j).mul (.fixed hw (hb i)))).add
    (((hN i).mul (hT j k α β)).sub ((hN j).mul (hT i k α β)))

private theorem neumann_prefactor_pair {H : Tensor d m} {n n' : Point d} {w E R : ℝ}
    (hw : 0 ≤ w) (hH : ∀ j i α β, |H j i α β| ≤ E)
    (hN : ∀ i, PairBound w 1 (n i) (n' i))
    (hInv : ∀ α β, PairBound w (invRadius d m E R) ((normalBlock H n)⁻¹ α β)
      ((normalBlock H n')⁻¹ α β)) (j : Fin d) (α β : Fin m) :
    PairBound w (m * (2 * (d * (2 * 1 * E)) * invRadius d m E R))
      (neumannPrefactor H n j α β) (neumannPrefactor H n' j α β) := by
  simpa only [neumannPrefactor, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fintype.card_fin] using
      (PairBound.sum fun k => (PairBound.sum fun i => (hN i).mul
        (.fixed hw (hH j i α k))).mul (hInv k β))

private theorem kappa_boundary (Ω : Domain d) {x : Point d} (hx : x ∈ boundary Ω) :
    boundaryKappa Ω x = dioKappa (Ω.normal x) := by
  classical
  simp [boundaryKappa, hx]

private theorem unit_normal (Ω : Domain d) {x : Point d} (hx : x ∈ boundary Ω) :
    ‖Ω.normal x‖ = 1 := by
  obtain ⟨ρ, _, _, hρ⟩ := Ω.definingFunction
  exact (hρ x hx).2.1

private structure FormulaBounds (Ω : Domain d) (γ : ℝ) (A : Coeff d m)
    (χstar : Corrector d m) (H : Tensor d m) (M J T E R D : ℝ) : Prop where
  coeff : ∀ θ ∈ cell d, ∀ i j α β, |A θ i j α β| ≤ M
  jet : ∀ θ i k α β, |derivCoord i (χstar k β) θ α| ≤ J
  effective : ∀ i j α β, |H i j α β| ≤ E
  inverse : ∀ n, ‖n‖ = 1 →
    IsUnit (normalBlock H n).det ∧ ∀ i j, |(normalBlock H n)⁻¹ i j| ≤ R
  trace : ∀ x ∈ boundary Ω, 0 < boundaryKappa Ω x →
    ∀ y ∈ boundary Ω, 0 < boundaryKappa Ω y → ∀ V W,
    ((DirichletLayers A χstar (Ω.normal x) V ∧ DirichletLayers A χstar (Ω.normal y) W) ∨
     (NeumannLayers A H χstar (Ω.normal x) V ∧ NeumannLayers A H χstar (Ω.normal y) W)) →
    let w := traceWeight (Ω.normal x) (Ω.normal y) V W
    MemLp w 2 (torus d) ∧ lpNorm w 2 (torus d) ≤ D * dist x y *
      (boundaryKappa Ω x ^ (-γ) + boundaryKappa Ω y ^ (-γ)) ∧
    ∀ θ i k α β, PairBound (w θ) T (liftDeriv (Ω.normal x) i (V k β) (θ, 0) α)
      (liftDeriv (Ω.normal y) i (W k β) (θ, 0) α)

private theorem uniform_formula_bounds (hTrace : DataLayerTrace.Stmt)
    (hAdj : CellAdjointCoefficients.Stmt) (hJet : CellCorrectorBounds.Stmt)
    (hEnergy : CellHomogenizedEnergy.Stmt) (hInverse : CellNormalInverse.Stmt)
    (d : ℕ) (γ : ℝ) (hd : 2 ≤ d) (hγ : 0 < γ) :
    ∃ k : ℕ, 1 < k ∧ ∀ (m : ℕ) (Ω : Domain d) (ℓ M : ℝ), 0 < m →
      ∃ J T E R D : ℝ, 0 ≤ J ∧ 0 ≤ T ∧ 0 ≤ E ∧ 0 ≤ R ∧ 0 ≤ D ∧
      ∀ (A : Coeff d m) (χ χstar : Corrector d m) (H : Tensor d m),
        Elliptic ℓ A → SmoothCoefficients A → CoefficientBound k M A →
        HasCells A χ χstar H → FormulaBounds Ω γ A χstar H (max M 0) J T E R D := by
  obtain ⟨kT, hkT, hT⟩ := hTrace d γ hd hγ
  refine ⟨max kT (d + 3), hkT.trans_le (le_max_left _ _), ?_⟩
  intro m Ω ℓ M hm
  let ℓ' := if 0 < ℓ then ℓ else 1
  have hℓ' : 0 < ℓ' := by dsimp [ℓ']; split <;> positivity
  let M' := max M 0
  have hM' : 0 ≤ M' := le_max_right _ _
  obtain ⟨J, hJ, hj⟩ := hJet d m 1 ℓ' M' hℓ' hM'
  obtain ⟨K, hK, henergy⟩ := hEnergy d m ℓ' M' hℓ' hM'
  obtain ⟨T₀, hT₀, ht⟩ := hT m ℓ M hm
  obtain ⟨L, hL, hnormal⟩ := normal_lipschitz Ω
  let T := 1 + T₀
  let E := (d : ℝ) * m * (M' * (1 + J))
  let ℓ₀ := min ℓ' (1 + K)⁻¹
  have hℓ₀ : 0 < ℓ₀ := lt_min hℓ' (by positivity)
  let R := ℓ₀⁻¹
  let D := (1 + d * m * T₀) * L
  refine ⟨J, T, E, R, D, hJ.le, by positivity, by positivity, by positivity, by positivity, ?_⟩
  intro A χ χstar H he hs hA hc
  have he' : Elliptic ℓ' A := by simpa [ℓ', he.1] using he
  have hb0 : CoefficientBound 0 M' A := coeff_mono hA (Nat.zero_le _) (le_max_left _ _)
  have hb1 : CoefficientBound (1 + d + 2) M' A := coeff_mono hA
    (by have hh := le_max_right kT (d + 3); omega) (le_max_left _ _)
  obtain ⟨hAdjE, hAdjS, hAdjB⟩ := hAdj d m ℓ' A
  have hjet := hj A χ he' hs hb1 hc.1
  have hjet' := hj (adjoint A) χstar (hAdjE he') (hAdjS hs)
    (hAdjB _ _ hb1) hc.2.1
  have hell := effective_elliptic hK henergy he' hs hb0 hc
  have htrace := ht A χ χstar H he hs (coeff_mono hA (le_max_left _ _) le_rfl) hc
  refine ⟨?_, ?_, effective_entry_bound hM' hJ.le hb0 hc hjet, ?_, ?_⟩
  · intro θ hθ i j α β
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hb0 0 le_rfl θ hθ i j α β
  · intro θ i k α β
    exact (PiLp.norm_apply_le (derivCoord i (χstar k β) θ) α).trans
      (hjet' k β [i] (by simp) θ)
  · intro n hn
    obtain ⟨hdet, hinv⟩ := hInverse d m ℓ₀ H hℓ₀ (fun y ξ => (hell.2 y ξ).1) n hn
    exact ⟨hdet, inverse_column_entries hinv⟩
  · intro x hx hgx y hy hgy V W hVW
    let n := Ω.normal x
    let n' := Ω.normal y
    have hkx : 0 < dioKappa n := kappa_boundary Ω hx ▸ hgx
    have hky : 0 < dioKappa n' := kappa_boundary Ω hy ▸ hgy
    let P := (min (dioKappa n) (dioKappa n')) ^ (-γ)
    have hP : 1 ≤ P := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (lt_min hkx hky)
      ((min_le_left ..).trans (DioKappaFacts.proof.2.1 n).2) (neg_nonpos.mpr hγ.le)
    obtain ⟨hwm, hwb⟩ := trace_weight_lp hP (htrace.2 n n' V W hkx hky hVW)
    have hP' : P ≤ boundaryKappa Ω x ^ (-γ) + boundaryKappa Ω y ^ (-γ) := by
      rw [kappa_boundary Ω hx, kappa_boundary Ω hy]
      dsimp [P]
      rcases le_total (dioKappa n) (dioKappa n') with h | h
      · rw [min_eq_left h]
        exact le_add_of_nonneg_right (Real.rpow_nonneg hky.le _)
      · rw [min_eq_right h]
        exact le_add_of_nonneg_left (Real.rpow_nonneg hkx.le _)
    refine ⟨hwm, hwb.trans ?_, ?_⟩
    · calc
        _ ≤ (1 + d * m * T₀) * (L * dist x y) *
            (boundaryKappa Ω x ^ (-γ) + boundaryKappa Ω y ^ (-γ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hnormal x hx y hy)
            (show 0 ≤ (1 : ℝ) + d * m * T₀ by positivity)) hP' (by linarith) (by positivity)
        _ = _ := by dsimp [D]; ring
    · apply trace_weight_entries _ _ (by dsimp [T]; linarith)
      · intro i j β θ
        exact (htrace.1 n V (hVW.imp And.left And.left) i j β θ).trans (by dsimp [T]; linarith)
      · intro i j β θ
        exact (htrace.1 n' W (hVW.imp And.right And.right) i j β θ).trans (by dsimp [T]; linarith)

private theorem formula_inverse_pair {Ω : Domain d} {A : Coeff d m} {χstar : Corrector d m}
    {H : Tensor d m} {γ M J T E R D w : ℝ} (h : FormulaBounds Ω γ A χstar H M J T E R D)
    (hR : 0 ≤ R) {n n' : Point d} (hn : ‖n‖ = 1) (hn' : ‖n'‖ = 1)
    (hw : 0 ≤ w) (hN : ∀ i, PairBound w 1 (n i) (n' i)) (α β : Fin m) :
    PairBound w (invRadius d m E R) ((normalBlock H n)⁻¹ α β) ((normalBlock H n')⁻¹ α β) :=
  inverse_entries hw hR (h.inverse n hn).1 (h.inverse n' hn').1
    (h.inverse n hn).2 (h.inverse n' hn').2 (normal_block_entries h.effective hN hw) α β

private theorem smooth_fast_slice {ι : Type} [Fintype ι]
    {g : BoundaryInput d ι} (hg : SmoothDatum g) (x : Point d) :
    Continuous (fun θ => g (x, θ)) :=
  hg.1.continuous.comp (continuous_const.prodMk continuous_id)

/-- SZ17 L665–693 with the smaller Diophantine certificate and the slow chart variation. -/
public theorem DataDirichletTwoPoint.of_inputs (hTrace : DataLayerTrace.Stmt)
    (hEnergy : CellHomogenizedEnergy.Stmt) (hInverse : CellNormalInverse.Stmt) :
    DataDirichletTwoPoint.Stmt := by
  intro d γ hd hγ
  obtain ⟨k, hk, hSetup⟩ := uniform_formula_bounds hTrace CellAdjointCoefficients.proof CellCorrectorBounds.proof
    hEnergy hInverse d γ hd hγ
  refine ⟨k, hk, ?_⟩
  intro m Ω ℓ M hm
  obtain ⟨J, T, E, R, D, hJ, hT, hE, hR, hD, hSetup⟩ := hSetup m Ω ℓ M hm
  obtain ⟨L, hL, hslow⟩ := slow_difference Ω hd (Fin m)
  let B := dirRadius d m (max M 0) J T E R
  have hB : 0 ≤ B := by dsimp [B, dirRadius, invRadius, blockRadius]; positivity
  refine ⟨1 + (Fintype.card (Fin m) * Fintype.card (Fin m) : ℝ) * B * (1 + D + L),
    by positivity, ?_⟩
  intro A χ χstar H g V he hs hb hc hg hV
  have hF := hSetup A χ χstar H he hs hb hc
  let p := fun x => dirichletIntegrand A H χstar (V x) (Ω.normal x) (fun θ => g (x, θ))
  let K := fun x θ => dirichletMultiplier A H χstar (V x) (Ω.normal x) θ
  apply phase_average_estimate Ω hd hγ hL hB hD g hg (hslow g hg) p K
  · intro x hx _
    exact (DataFiberIntegrable.proof A H χstar hs hc.2.1 (Ω.normal x) (V x)).1
      (hV x hx) _ (smooth_fast_slice hg x)
  · intro x _ _ θ i
    rfl
  · intro x hx hgx y hy hgy
    obtain ⟨hw, hwb, ht⟩ := hF.trace x hx hgx y hy hgy (V x) (V y)
      (Or.inl ⟨hV x hx, hV y hy⟩)
    refine ⟨_, hw, hwb, fun θ hθ α β => ?_⟩
    have hwN := trace_weight_normal (Ω.normal x) (Ω.normal y) (V x) (V y) θ
    have hw0 := (norm_nonneg _).trans hwN
    have hN := normal_entries (unit_normal Ω hx) (unit_normal Ω hy) hwN
    exact dirichlet_multiplier_pair hw0 (unit_normal Ω hx) (unit_normal Ω hy) hN
      (hF.coeff θ hθ) (hF.jet θ) (ht θ)
      (formula_inverse_pair hF hR (unit_normal Ω hx) (unit_normal Ω hy) hw0 hN) α β

private def neumannPhase {χstar : Corrector d m} (H : Tensor d m)
    (V : CylinderCorrector d m) (n : Point d) (g : Point d → Vec (NeumannIndex d m))
    (θ : Point d) : Vec (NeumannIndex d m) :=
  vec fun (j, k, α) => (neumannPrefactor H n j).mulVec
    (fun β => neumannMeanIntegrand χstar V n g k θ β) α

private def neumannKernel (χstar : Corrector d m) (H : Tensor d m)
    (V : CylinderCorrector d m) (n θ : Point d)
    (o a : NeumannIndex d m) : ℝ :=
  ∑ β, neumannPrefactor H n o.1 o.2.2 β *
    fderiv ℝ (fun y => affine o.2.1 β y + χstar o.2.1 β y + V o.2.1 β (y, 0))
      θ (tangent n a.1 a.2.1) a.2.2

private theorem neumann_phase_kernel (χstar : Corrector d m) (H : Tensor d m)
    (V : CylinderCorrector d m) (n : Point d) (g : Point d → Vec (NeumannIndex d m))
    (θ : Point d) (o : NeumannIndex d m) :
    neumannPhase (χstar := χstar) H V n g θ o =
      ∑ a, neumannKernel χstar H V n θ o a * g θ a := by
  rcases o with ⟨j, k, α⟩
  simp only [neumannPhase, neumannKernel, vec, Matrix.mulVec, dotProduct, neumannMeanIntegrand,
    WithLp.ofLp_toLp, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j' _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro α' _
  apply Finset.sum_congr rfl
  intro β _
  ring

private theorem neumann_phase_average (χstar : Corrector d m) (H : Tensor d m)
    (V : CylinderCorrector d m) (n : Point d) (g : Point d → Vec (NeumannIndex d m))
    (h : ∀ k, Integrable (neumannMeanIntegrand χstar V n g k) (torus d)) :
    Integrable (neumannPhase (χstar := χstar) H V n g) (torus d) ∧
    average (neumannPhase (χstar := χstar) H V n g) =
      vec fun (j, k, α) => (neumannPrefactor H n j).mulVec
        (fun β => average (neumannMeanIntegrand χstar V n g k) β) α := by
  have hi (j k : Fin d) (α β : Fin m) :
      Integrable (fun θ => neumannPrefactor H n j α β *
        neumannMeanIntegrand χstar V n g k θ β) (torus d) :=
    ((h k).eval_piLp β).const_mul _
  have hphase : Integrable (neumannPhase (χstar := χstar) H V n g) (torus d) := by
    apply Integrable.of_eval_piLp
    rintro ⟨j, k, α⟩
    change Integrable (fun θ => ∑ β, neumannPrefactor H n j α β *
      neumannMeanIntegrand χstar V n g k θ β) (torus d)
    exact integrable_finsetSum _ fun β _ => hi j k α β
  refine ⟨hphase, ?_⟩
  apply PiLp.ext
  rintro ⟨j, k, α⟩
  rw [average_coord hphase]
  simp only [neumannPhase, vec, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, average]
  rw [integral_finsetSum _ (fun β _ => hi j k α β)]
  apply Finset.sum_congr rfl
  intro β _
  rw [integral_const_mul]
  exact congrArg (neumannPrefactor H n j α β * ·) (average_coord (h k) β).symm

/-- SZ16 L2313–2331 and SZ17 L1283–1325 with projected trace derivatives. -/
public theorem DataNeumannTwoPoint.of_inputs (hTrace : DataLayerTrace.Stmt)
    (hEnergy : CellHomogenizedEnergy.Stmt) (hInverse : CellNormalInverse.Stmt) :
    DataNeumannTwoPoint.Stmt := by
  intro d γ hd hγ
  obtain ⟨k, hk, hSetup⟩ := uniform_formula_bounds hTrace CellAdjointCoefficients.proof CellCorrectorBounds.proof
    hEnergy hInverse d γ hd hγ
  refine ⟨k, hk, ?_⟩
  intro m Ω ℓ M hm
  obtain ⟨J, T, E, R, D, hJ, hT, hE, hR, hD, hSetup⟩ := hSetup m Ω ℓ M hm
  obtain ⟨L, hL, hslow⟩ := slow_difference Ω hd (NeumannIndex d m)
  let B := neuRadius d m J T E R
  have hB : 0 ≤ B := by dsimp [B, neuRadius, invRadius, blockRadius]; positivity
  let N : ℝ := Fintype.card (NeumannIndex d m)
  refine ⟨1 + N * N * B * (1 + D + L), by positivity, ?_⟩
  intro A χ χstar H g V he hs hb hc hg hV
  have hF := hSetup A χ χstar H he hs hb hc
  have hVL (x : Point d) (hx : x ∈ boundary Ω) (hgx : 0 < boundaryKappa Ω x) :
      NeumannLayers A H χstar (Ω.normal x) (V x) :=
    hV x hx ((DioKappaFacts.proof.2.2 (Ω.normal x) (unit_normal Ω hx)).1.mp
      (kappa_boundary Ω hx ▸ hgx))
  let p := fun x => neumannPhase (χstar := χstar) H (V x) (Ω.normal x) (fun θ => g (x, θ))
  let K := fun x => neumannKernel χstar H (V x) (Ω.normal x)
  have hphase (x : Point d) (hx : x ∈ boundary Ω) (hgx : 0 < boundaryKappa Ω x) :=
    neumann_phase_average χstar H (V x) (Ω.normal x) (fun θ => g (x, θ))
      ((DataFiberIntegrable.proof A H χstar hs hc.2.1 (Ω.normal x) (V x)).2
        (hVL x hx hgx) _ (smooth_fast_slice hg x))
  have hp (x : Point d) (hx : x ∈ boundary Ω) (hgx : 0 < boundaryKappa Ω x) :
      Integrable (p x) (torus d) := (hphase x hx hgx).1
  have heq (x : Point d) (hx : x ∈ boundary Ω) (hgx : 0 < boundaryKappa Ω x) :=
    (hphase x hx hgx).2
  have hbound := phase_average_estimate Ω hd hγ hL hB hD g hg (hslow g hg) p K hp
    (fun x _ _ θ i => neumann_phase_kernel χstar H (V x) (Ω.normal x) _ θ i) (by
      intro x hx hgx y hy hgy
      obtain ⟨hw, hwb, ht⟩ := hF.trace x hx hgx y hy hgy (V x) (V y)
        (Or.inr ⟨hVL x hx hgx, hVL y hy hgy⟩)
      refine ⟨_, hw, hwb, ?_⟩
      rintro θ hθ ⟨j, k, α⟩ ⟨i, j', α'⟩
      have hwN := trace_weight_normal (Ω.normal x) (Ω.normal y) (V x) (V y) θ
      have hw0 := (norm_nonneg _).trans hwN
      have hN := normal_entries (unit_normal Ω hx) (unit_normal Ω hy) hwN
      have hInv := formula_inverse_pair hF hR (unit_normal Ω hx) (unit_normal Ω hy) hw0 hN
      simpa only [K, neumannKernel, B, neuRadius, Fintype.card_fin] using
        (PairBound.sum fun β =>
          (neumann_prefactor_pair hw0 hF.effective hN hInv j α β).mul
            (neumann_derivative_pair hc.2.1 (hVL x hx hgx) (hVL y hy hgy)
              hw0 hN (hF.jet θ) (ht θ) i j' k α' β)))
  refine ⟨fun x hx hgx => ?_, fun x hx hgx y hy hgy => ?_⟩
  · simpa only [p, heq x hx hgx] using hbound.1 x hx hgx
  · simpa only [p, heq x hx hgx, heq y hy hgy] using hbound.2 x hx hgx y hy hgy

end BoundaryLayers
