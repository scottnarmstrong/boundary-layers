/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Trace.Data
public import BoundaryLayers.Statements.Trace.Layers
import BoundaryLayers.Proofs.Cell.CellColumns.Main
import BoundaryLayers.Proofs.Cell.Effective.Main
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! NOTE §2. The Neumann kernel in SZ16 L2302–2333 and L2353–2367, SZ17 L1283–1325, with the
corrected prefactor. The pointwise matrix estimates are those of
BoundaryLayers/Proofs/Data/FormulaBoundsAndExistence/Means.lean. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private def PairBound (w B a b : ℝ) : Prop :=
  |a| ≤ B ∧ |b| ≤ B ∧ |a - b| ≤ B * w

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

private def blockRadius (d : ℕ) (B : ℝ) : ℝ := d * (d * (2 * (2 * 1 * B) * 1))

private def invRadius (d m : ℕ) (E R : ℝ) : ℝ :=
  R + m * (m * (R * (blockRadius d E * R)))

private theorem inverse_column_entries {B : Block m} {R : ℝ}
    (h : ∀ b : Value m, ‖vec (B.mulVec fun i => b i)‖ ≤ R * ‖b‖) (i j : Fin m) :
    |B i j| ≤ R := by
  have hcoord := (PiLp.norm_apply_le (vec (B.mulVec fun i => basis j i)) i).trans (h (basis j))
  rw [basis_norm, mul_one] at hcoord
  simpa [vec, Matrix.mulVec, dotProduct, basis, PiLp.single_apply] using hcoord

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

-- Every use of the real L² norm below is accompanied by MemLp.
private theorem lp_dom {ι : Type*} [Fintype ι] {f : Point d → ℝ}
    {g : Point d → Vec ι} {B : ℝ} (hg : LpBound 2 (torus d) g B)
    (hf : AEStronglyMeasurable f (torus d)) (hle : ∀ θ, ‖f θ‖ ≤ ‖g θ‖) :
    LpBound 2 (torus d) f B := by
  have h := eLpNorm_mono_ae (p := exponent 2) hf (Eventually.of_forall hle)
  exact ⟨hg.1.mono hf (Eventually.of_forall hle),
    (ENNReal.toReal_mono hg.1.eLpNorm_ne_top h).trans hg.2⟩

private theorem lp_coord {ι : Type*} [Fintype ι] {g : Point d → Vec ι} {B : ℝ}
    (hg : LpBound 2 (torus d) g B) (i : ι) :
    LpBound 2 (torus d) (fun θ => g θ i) B :=
  lp_dom hg (hg.1.eval_piLp i).aestronglyMeasurable (fun θ => PiLp.norm_apply_le (g θ) i)

private theorem lp_uniform {f : Point d → ℝ} {B : ℝ}
    (hf : Continuous f) (hB : 0 ≤ B) (hb : ∀ θ, |f θ| ≤ B) :
    LpBound 2 (torus d) f B := by
  have : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩
  have hc : MemLp (fun _ : Point d => B) (exponent 2) (torus d) := memLp_const _
  refine ⟨hc.mono' hf.aestronglyMeasurable (Eventually.of_forall hb), ?_⟩
  calc
    normLp 2 (torus d) f ≤ lpNorm (fun _ : Point d => B) (exponent 2) (torus d) :=
      lpNorm_mono_real hc hb
    _ = B := by simp [exponent, Real.norm_of_nonneg hB, Measure.real]

private theorem lp_add {f g : Point d → ℝ} {B D : ℝ}
    (hf : LpBound 2 (torus d) f B) (hg : LpBound 2 (torus d) g D) :
    LpBound 2 (torus d) (f + g) (B + D) :=
  ⟨hf.1.add hg.1, (lpNorm_add_le hf.1 (by norm_num [exponent])).trans
    (add_le_add hf.2 hg.2)⟩

private theorem lp_scale {f : Point d → ℝ} {a B D : ℝ}
    (ha : |a| ≤ B) (hf : LpBound 2 (torus d) f D) :
    LpBound 2 (torus d) (fun θ => a * f θ) (B * D) := by
  refine ⟨hf.1.const_mul _, ?_⟩
  change lpNorm (a • f) (exponent 2) (torus d) ≤ _
  rw [lpNorm_const_smul]
  change |a| * normLp 2 (torus d) f ≤ _
  exact mul_le_mul ha hf.2 lpNorm_nonneg ((abs_nonneg _).trans ha)

private theorem lp_sum {ι : Type*} [Fintype ι] {f : ι → Point d → ℝ} {B : ℝ}
    (hf : ∀ i, LpBound 2 (torus d) (f i) B) :
    LpBound 2 (torus d) (fun θ => ∑ i, f i θ) (Fintype.card ι * B) := by
  refine ⟨memLp_finsetSum _ (fun i _ => (hf i).1), ?_⟩
  change lpNorm (fun θ => ∑ i, f i θ) (exponent 2) (torus d) ≤ _
  rw [show (fun θ => ∑ i, f i θ) = ∑ i, f i by ext θ; simp]
  exact (lpNorm_sum_le (fun i _ => (hf i).1) (by norm_num [exponent])).trans
    (by simpa [normLp, nsmul_eq_mul] using (Finset.sum_le_sum
      (s := Finset.univ) (fun i _ => (hf i).2)))

private def LpPair (w B : ℝ) (f g : Point d → ℝ) : Prop :=
  LpBound 2 (torus d) f B ∧ LpBound 2 (torus d) g B ∧
    LpBound 2 (torus d) (f - g) (B * w)

private theorem LpPair.of_pointwise {w B : ℝ} {f g : Point d → ℝ}
    (hw : 0 ≤ w) (hB : 0 ≤ B) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ θ, PairBound w B (f θ) (g θ)) : LpPair w B f g :=
  ⟨lp_uniform hf hB (fun θ => (h θ).1),
    lp_uniform hg hB (fun θ => (h θ).2.1),
    lp_uniform (hf.sub hg) (mul_nonneg hB hw) (fun θ => (h θ).2.2)⟩

private theorem LpPair.add {w B D : ℝ} {f g u v : Point d → ℝ}
    (h : LpPair w B f g) (h' : LpPair w D u v) :
    LpPair w (B + D) (f + u) (g + v) := by
  refine ⟨lp_add h.1 h'.1, lp_add h.2.1 h'.2.1, ?_⟩
  rw [show f + u - (g + v) = (f - g) + (u - v) by ext θ; simp; ring, add_mul]
  exact lp_add h.2.2 h'.2.2

private theorem LpPair.scale {w B D a b : ℝ} {f g : Point d → ℝ}
    (h : PairBound w B a b) (h' : LpPair w D f g) :
    LpPair w (2 * B * D) (fun θ => a * f θ) (fun θ => b * g θ) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans h.1
  have hD : 0 ≤ D := lpNorm_nonneg.trans h'.1.2
  have hle : B * D ≤ 2 * B * D := by nlinarith [mul_nonneg hB hD]
  have hf := lp_scale h.1 h'.1
  have hg := lp_scale h.2.1 h'.2.1
  refine ⟨⟨hf.1, hf.2.trans hle⟩, ⟨hg.1, hg.2.trans hle⟩, ?_⟩
  rw [show (fun θ => a * f θ) - (fun θ => b * g θ) =
    (fun θ => (a - b) * f θ) + (fun θ => b * (f - g) θ) by ext θ; simp; ring]
  convert lp_add (lp_scale h.2.2 h'.1) (lp_scale h.2.1 h'.2.2) using 1; ring

private theorem LpPair.sum {ι : Type*} [Fintype ι] {w B : ℝ}
    {f g : ι → Point d → ℝ} (h : ∀ i, LpPair w B (f i) (g i)) :
    LpPair w (Fintype.card ι * B) (fun θ => ∑ i, f i θ) (fun θ => ∑ i, g i θ) := by
  refine ⟨lp_sum (fun i => (h i).1), lp_sum (fun i => (h i).2.1), ?_⟩
  rw [show (fun θ => ∑ i, f i θ) - (fun θ => ∑ i, g i θ) =
    (fun θ => ∑ i, (f i - g i) θ) by ext θ; simp [Finset.sum_sub_distrib], mul_assoc]
  exact lp_sum (fun i => (h i).2.2)

private def cellRadius (J : ℝ) : ℝ := 2 * 1 * (1 + J) + 2 * 1 * (1 + J)

private theorem cell_derivative_bound {A : Coeff d m} {χ : Corrector d m}
    (hc : IsCorrector (adjoint A) χ) {J : ℝ}
    (hjet : ∀ k β, CellJetBound 1 J (χ k β))
    (θ : Point d) (r k : Fin d) (α β : Fin m) :
    |fderiv ℝ (affine k β + χ k β) θ (basis r) α| ≤ 1 + J := by
  have hf : HasFDerivAt (affine k β + χ k β)
      (affineCLM k β + fderiv ℝ (χ k β) θ) θ :=
    (affineCLM k β).hasFDerivAt.add (((hc k β).1.differentiable (by simp)) θ).hasFDerivAt
  rw [hf.fderiv, add_apply, PiLp.add_apply]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · exact (PiLp.norm_apply_le _ α).trans (by
      change ‖basis r k • basis β‖ ≤ 1
      rw [norm_smul, basis_norm, mul_one]
      exact (PiLp.norm_apply_le (basis r) k).trans_eq (basis_norm r))
  · exact (PiLp.norm_apply_le _ α).trans (hjet k β [r] (by simp) θ)

private theorem cell_derivative_pair {A : Coeff d m} {χ : Corrector d m}
    (hc : IsCorrector (adjoint A) χ) {n n' : Point d}
    (hn : ‖n‖ = 1) (hn' : ‖n'‖ = 1) {J : ℝ}
    (hJ : 0 ≤ J) (hjet : ∀ k β, CellJetBound 1 J (χ k β))
    (i j k : Fin d) (α β : Fin m) :
    LpPair ‖n - n'‖ (cellRadius J)
      (fun θ => fderiv ℝ (affine k β + χ k β) θ (tangent n i j) α)
      (fun θ => fderiv ℝ (affine k β + χ k β) θ (tangent n' i j) α) := by
  let f := affine k β + χ k β
  change LpPair _ _ (fun θ => fderiv ℝ f θ (tangent n i j) α)
    (fun θ => fderiv ℝ f θ (tangent n' i j) α)
  have hfC : ContDiff ℝ ∞ f := (affineCLM k β).contDiff.add (hc k β).1
  have hsplit (z θ : Point d) :
      fderiv ℝ f θ (tangent z i j) α =
        z i * fderiv ℝ f θ (basis j) α - z j * fderiv ℝ f θ (basis i) α := by
    simp [tangent, PiLp.sub_apply, PiLp.smul_apply]
  have hcont (z : Point d) :
      Continuous (fun θ => fderiv ℝ f θ (tangent z i j) α) :=
    (PiLp.continuous_apply 2 _ α).comp
      ((hfC.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hN := normal_entries hn hn' (w := ‖n - n'‖) le_rfl
  apply LpPair.of_pointwise (norm_nonneg _) (by unfold cellRadius; positivity) (hcont n) (hcont n')
  intro θ
  rw [hsplit n, hsplit n']
  have hb (r : Fin d) : |fderiv ℝ f θ (basis r) α| ≤ 1 + J :=
    cell_derivative_bound hc hjet θ r k α β
  exact ((hN i).mul (.fixed (norm_nonneg _) (hb j))).sub
    ((hN j).mul (.fixed (norm_nonneg _) (hb i)))

-- SZ16 L2302–2333: the tangential layer derivative is already the trace
-- controlled by TraceCellNeumann. Only the affine and cell terms are expanded.
private theorem derivative_split {A : Coeff d m} {χ : Corrector d m}
    (hc : IsCorrector (adjoint A) χ) (n : Point d)
    (v : LiftFunction d m) (hv : SmoothNear (cylinder d) v)
    (i j k : Fin d) (α β : Fin m) :
    (fun θ => fderiv ℝ (fun y => affine k β y + χ k β y + v (y, 0))
      θ (tangent n i j) α) =
    (fun θ => fderiv ℝ (affine k β + χ k β) θ (tangent n i j) α) +
      (fun θ => traceTangents n v θ (i, j, α)) := by
  obtain ⟨U, hU, hsub, hu⟩ := hv
  funext θ
  have hf : DifferentiableAt ℝ (affine k β + χ k β) θ :=
    (affineCLM k β).differentiableAt.add (((hc k β).1.differentiable (by simp)) θ)
  have hd : DifferentiableAt ℝ v (θ, 0) :=
    (hu.contDiffAt (hU.mem_nhds (hsub (by simp [cylinder])))).differentiableAt (by simp)
  have hd' : DifferentiableAt ℝ (fun y => v (y, 0)) θ :=
    hd.comp θ (differentiableAt_id.prodMk (differentiableAt_const 0))
  change fderiv ℝ ((affine k β + χ k β) + fun y => v (y, 0)) θ
    (tangent n i j) α = _
  rw [(hf.hasFDerivAt.add hd'.hasFDerivAt).fderiv, add_apply, PiLp.add_apply]
  rfl

private theorem tangent_pair {n n' : Point d} {v v' : LiftFunction d m} {T : ℝ}
    (h₁ : LpBound 2 (torus d) (traceTangents n v) T)
    (h₂ : LpBound 2 (torus d) (traceTangents n' v') T)
    (h₃ : LpBound 2 (torus d) (traceTangents n v - traceTangents n' v')
      (T * ‖n - n'‖)) (a : NeumannIndex d m) :
    LpPair ‖n - n'‖ T (fun θ => traceTangents n v θ a)
      (fun θ => traceTangents n' v' θ a) := by
  have hf := lp_coord (ι := NeumannIndex d m) h₁ a
  have hg := lp_coord (ι := NeumannIndex d m) h₂ a
  have hd := lp_coord (ι := NeumannIndex d m) h₃ a
  exact ⟨hf, hg, hd⟩

private theorem derivative_pair {A : Coeff d m} {H : Tensor d m} {χ : Corrector d m}
    (hc : IsCorrector (adjoint A) χ) {n n' : Point d} {V V' : CylinderCorrector d m}
    (hV : NeumannLayers A H χ n V) (hV' : NeumannLayers A H χ n' V')
    {J T : ℝ} (hJ : 0 ≤ J) (hjet : ∀ k β, CellJetBound 1 J (χ k β))
    (hT : ∀ k β, LpBound 2 (torus d) (traceTangents n (V k β)) T ∧
      LpBound 2 (torus d) (traceTangents n' (V' k β)) T ∧
      LpBound 2 (torus d) (traceTangents n (V k β) - traceTangents n' (V' k β))
        (T * ‖n - n'‖))
    (i j k : Fin d) (α β : Fin m) :
    LpPair ‖n - n'‖ (cellRadius J + T)
      (fun θ => fderiv ℝ (fun y => affine k β y + χ k β y + V k β (y, 0))
        θ (tangent n i j) α)
      (fun θ => fderiv ℝ (fun y => affine k β y + χ k β y + V' k β (y, 0))
        θ (tangent n' i j) α) := by
  have hcell := cell_derivative_pair hc hV.1.1 hV'.1.1 hJ hjet i j k α β
  have ht := tangent_pair (hT k β).1 (hT k β).2.1 (hT k β).2.2 (i, j, α)
  have he : SmoothNear (cylinder d) (V k β) := (hV.2 k β).1.1.1
  have he' : SmoothNear (cylinder d) (V' k β) := (hV'.2 k β).1.1.1
  have hsplit := derivative_split hc n (V k β) he i j k α β
  have hsplit' := derivative_split hc n' (V' k β) he' i j k α β
  rw [hsplit, hsplit']
  exact hcell.add ht

public theorem TraceNeumannKernel.of_inputs (h : TraceCellNeumann.Stmt) :
    TraceNeumannKernel.Stmt := by
  intro d hd
  obtain ⟨kT, hT⟩ := h d hd
  refine ⟨max kT (d + 3), ?_⟩
  intro m ell M hm hell hM
  obtain ⟨T, hTpos, ht⟩ := hT m ell M hm hell hM
  obtain ⟨J, hJpos, hj⟩ := CellCorrectorBounds.proof d m 1 ell M hell hM
  obtain ⟨K, _hK, henergy⟩ := CellHomogenizedEnergy.proof d m ell M hell hM
  let E : ℝ := (d : ℝ) * m * (M * (1 + J))
  let R : ℝ := ell⁻¹
  let P : ℝ := m * (2 * (d * (2 * 1 * E)) * invRadius d m E R)
  let B : ℝ := m * (2 * P * (cellRadius J + T))
  have hB : 0 ≤ B := by
    dsimp [B, P, E, R, invRadius, blockRadius, cellRadius]
    positivity
  refine ⟨1 + B, by linarith, ?_⟩
  intro A χ χstar H he hs hA hc n n' V V' hV hV'
  have hb0 : CoefficientBound 0 M A :=
    fun r hr θ hθ i j α β => hA r (hr.trans (Nat.zero_le _)) θ hθ i j α β
  have hb1 : CoefficientBound (1 + d + 2) M A :=
    fun r hr θ hθ i j α β => hA r (hr.trans (by omega)) θ hθ i j α β
  obtain ⟨heAdj, hsAdj, hbAdj⟩ := CellAdjointCoefficients.proof d m ell A
  have hjet := hj A χ he hs hb1 hc.1
  have hjet' := hj (adjoint A) χstar (heAdj he) (hsAdj hs) (hbAdj _ _ hb1) hc.2.1
  have hE : ∀ i j α β, |H i j α β| ≤ E :=
    effective_entry_bound hM hJpos.le hb0 hc hjet
  have hlower (y : Point d) (ξ : Fin d → Fin m → ℝ) :
      ell * gradientNormSq ξ ≤ energyForm (fun _ => H) y ξ := by
    rw [hc.2.2.2.2.2.2.1]
    exact (henergy A χ he hs hb0 hc.1 y ξ).1
  have hinv (z : Point d) (hz : ‖z‖ = 1) :
      IsUnit (normalBlock H z).det ∧ ∀ α β, |(normalBlock H z)⁻¹ α β| ≤ R := by
    obtain ⟨hdet, hnorm⟩ := CellNormalInverse.proof d m ell H hell hlower z hz
    exact ⟨hdet, inverse_column_entries hnorm⟩
  have hn : ‖n‖ = 1 := hV.1.1
  have hn' : ‖n'‖ = 1 := hV'.1.1
  have hw : 0 ≤ ‖n - n'‖ := norm_nonneg _
  have hN := normal_entries hn hn' (w := ‖n - n'‖) le_rfl
  obtain ⟨hdet, hInv⟩ := hinv n hn
  obtain ⟨hdet', hInv'⟩ := hinv n' hn'
  have hI (α β : Fin m) :
      PairBound ‖n - n'‖ (invRadius d m E R)
        ((normalBlock H n)⁻¹ α β) ((normalBlock H n')⁻¹ α β) :=
    inverse_entries hw (by dsimp [R]; positivity) hdet hdet' hInv hInv'
      (normal_block_entries hE hN hw) α β
  have htrace := ht A χ χstar H he hs
    (fun r hr θ hθ i j α β => hA r (hr.trans (le_max_left _ _)) θ hθ i j α β) hc
  have hlayer (k : Fin d) (β : Fin m) :
      LpBound 2 (torus d) (traceTangents n (V k β)) T ∧
      LpBound 2 (torus d) (traceTangents n' (V' k β)) T ∧
      LpBound 2 (torus d) (traceTangents n (V k β) - traceTangents n' (V' k β))
        (T * ‖n - n'‖) :=
    ⟨(htrace n n' V V' hV hV' k β).1,
      (htrace n' n' V' V' hV' hV' k β).1, (htrace n n' V V' hV hV' k β).2⟩
  rintro ⟨j, k, α⟩ ⟨i, l, γ⟩
  have hpair : LpPair ‖n - n'‖ B
      (fun θ => traceNeumannKernel χstar H V n θ (j, k, α) (i, l, γ))
      (fun θ => traceNeumannKernel χstar H V' n' θ (j, k, α) (i, l, γ)) := by
    simpa only [B, P, traceNeumannKernel, Fintype.card_fin] using
      (LpPair.sum fun β => LpPair.scale (neumann_prefactor_pair hw hE hN hI j α β)
        (derivative_pair hc.2.1 hV hV' hJpos.le hjet' hlayer i l k γ β))
  exact ⟨⟨hpair.1.1, hpair.1.2.trans (by linarith)⟩,
    ⟨hpair.2.2.1, hpair.2.2.2.trans (mul_le_mul_of_nonneg_right (by linarith) hw)⟩⟩

end BoundaryLayers
