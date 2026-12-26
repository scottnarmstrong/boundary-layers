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

/-! NOTE §2, AKMP L1030–1043 and L1598–1607, SZ17 L642–693.
The Dirichlet phase kernel uses the primal effective inverse and the transpose
of the adjoint corrected flux (the corrected conventions of PROOF §7).

The finite scalar and inverse-entry estimates below adapt the proof patterns
in BoundaryLayers/Proofs/Data/FormulaBoundsAndExistence/Means.lean. -/

open MeasureTheory Set
open scoped BigOperators ENNReal Matrix ContDiff

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private def PairBound (w B a b : ℝ) : Prop :=
  |a| ≤ B ∧ |b| ≤ B ∧ |a - b| ≤ B * w

private theorem PairBound.fixed {w B a : ℝ} (hw : 0 ≤ w) (ha : |a| ≤ B) :
    PairBound w B a a :=
  ⟨ha, ha, by simpa using mul_nonneg ((abs_nonneg a).trans ha) hw⟩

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

private theorem inverse_column_entries {B : Block m} {R : ℝ}
    (h : ∀ b : Value m, ‖vec (B.mulVec fun i => b i)‖ ≤ R * ‖b‖) (i j : Fin m) :
    |B i j| ≤ R := by
  have hcoord := (PiLp.norm_apply_le (vec (B.mulVec fun i => basis j i)) i).trans (h (basis j))
  rw [basis_norm, mul_one] at hcoord
  simpa [vec, Matrix.mulVec, dotProduct, basis, PiLp.single_apply] using hcoord

private theorem normalBlock_adjoint (A : Coeff d m) (n θ : Point d) :
    normalBlock (adjoint A θ) n = (normalBlock (A θ) n).transpose := by
  ext α β
  simp only [normalBlock, Matrix.of_apply, Matrix.transpose_apply, adjoint]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem multiplier_flux (A : Coeff d m) (H : Tensor d m)
    (χstar : Corrector d m) (V : CylinderCorrector d m) (n θ : Point d) :
    dirichletMultiplier A H χstar V n θ =
      (normalBlock H n)⁻¹ *
        (normalBlock (adjoint A θ) n * normalSlope χstar V n θ).transpose := by
  rw [normalBlock_adjoint, Matrix.transpose_mul, Matrix.transpose_transpose,
    dirichletMultiplier, mul_assoc]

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

private theorem flux_entry_bound {A : Coeff d m} {χ : Corrector d m}
    {M J : ℝ} (hM : 0 ≤ M)
    (hA : CoefficientBound 0 M A) (hc : IsCorrector A χ)
    (hj : ∀ k β, CellJetBound 1 J (χ k β))
    (θ : Point d) (hθ : θ ∈ cell d) (i k : Fin d) (α β : Fin m) :
    |flux A (fun z => affine k β z + χ k β z) i θ α| ≤
      (d : ℝ) * m * (M * (1 + J)) := by
  have ha (j : Fin d) : ‖fderiv ℝ (affine k β) θ (basis j)‖ ≤ 1 := by
    rw [affine_derivative, norm_smul, basis_norm, mul_one]
    exact (PiLp.norm_apply_le (basis j) k).trans_eq (basis_norm j)
  have hdχ : DifferentiableAt ℝ (χ k β) θ :=
    ((hc k β).1.differentiable (by simp)) θ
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

private theorem effective_entry_bound {A : Coeff d m} {χ χstar : Corrector d m}
    {H : Tensor d m} {M J : ℝ} (hM : 0 ≤ M)
    (hA : CoefficientBound 0 M A) (hc : HasCells A χ χstar H)
    (hj : ∀ k β, CellJetBound 1 J (χ k β)) :
    ∀ i k α β, |H i k α β| ≤ (d : ℝ) * m * (M * (1 + J)) := by
  intro i k α β
  rw [hc.2.2.2.2.2.2.1]
  have hs := hc.2.2.2.2.1 i k α β
  let f := fun θ => flux A (fun z => affine k β z + χ k β z) i θ α
  have : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩
  change |∫ θ, f θ ∂torus d| ≤ _
  calc
    _ ≤ ∫ θ, ‖f θ‖ ∂torus d := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f
    _ ≤ ∫ _ : Point d, (d : ℝ) * m * (M * (1 + J)) ∂torus d :=
      integral_mono_ae hs.norm (integrable_const _) ((ae_restrict_mem (cell_measurable d)).mono
        fun θ hθ => flux_entry_bound hM hA hc.1 hj θ hθ i k α β)
    _ = _ := by simp

private theorem lp_bound_dom {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    {f : Point d → F} {g : Point d → G} {B : ℝ} (hg : LpBound 2 (torus d) g B)
    (hf : AEStronglyMeasurable f (torus d))
    (h : ∀ᵐ θ ∂torus d, ‖f θ‖ ≤ ‖g θ‖) : LpBound 2 (torus d) f B := by
  refine ⟨hg.1.mono hf h, ?_⟩
  exact (ENNReal.toReal_mono hg.1.eLpNorm_ne_top (eLpNorm_mono_ae hf h)).trans hg.2

private theorem lp_bound_const {B : ℝ} (hB : 0 ≤ B) :
    LpBound 2 (torus d) (fun _ : Point d => B) B := by
  have : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩
  refine ⟨memLp_const _, ?_⟩
  rw [normLp, lpNorm_const (by norm_num [exponent]) (IsProbabilityMeasure.ne_zero _)]
  simp [Measure.real, Real.norm_eq_abs, abs_of_nonneg hB]

private theorem lp_bound_on_cell {f : Point d → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : AEStronglyMeasurable f (torus d)) (hb : ∀ θ ∈ cell d, |f θ| ≤ B) :
    LpBound 2 (torus d) f B := by
  apply lp_bound_dom (lp_bound_const hB) hf
  filter_upwards [ae_restrict_mem (cell_measurable d)] with θ hθ
  simpa only [Real.norm_eq_abs, abs_of_nonneg hB] using hb θ hθ

private theorem lp_bound_coord {f : Field d m} {B : ℝ}
    (hf : LpBound 2 (torus d) f B) (α : Fin m) :
    LpBound 2 (torus d) (fun θ => f θ α) B :=
  lp_bound_dom hf ((PiLp.continuous_apply 2 _ α).comp_aestronglyMeasurable
    hf.1.aestronglyMeasurable) (ae_of_all _ fun θ => PiLp.norm_apply_le (f θ) α)

private theorem lp_bound_add {f g : Point d → ℝ} {B D : ℝ}
    (hf : LpBound 2 (torus d) f B) (hg : LpBound 2 (torus d) g D) :
    LpBound 2 (torus d) (f + g) (B + D) :=
  ⟨hf.1.add hg.1, (lpNorm_add_le hf.1 (g := g) (by norm_num [exponent])).trans
    (add_le_add hf.2 hg.2)⟩

private theorem lp_bound_smul {f : Point d → ℝ} {B a A : ℝ}
    (hf : LpBound 2 (torus d) f B) (ha : |a| ≤ A) :
    LpBound 2 (torus d) (a • f) (A * B) := by
  refine ⟨hf.1.const_smul a, ?_⟩
  have hA := (abs_nonneg a).trans ha
  rw [normLp, lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs]
  exact mul_le_mul ha hf.2 lpNorm_nonneg hA

private theorem lp_bound_sum {ι : Type} [Fintype ι] {f : ι → Point d → ℝ} {B : ℝ}
    (hf : ∀ i, LpBound 2 (torus d) (f i) B) :
    LpBound 2 (torus d) (∑ i, f i) (Fintype.card ι * B) := by
  refine ⟨memLp_finsetSum' _ fun i _ => (hf i).1, ?_⟩
  calc
    _ ≤ ∑ i, normLp 2 (torus d) (f i) :=
      lpNorm_sum_le (fun i _ => (hf i).1) (by norm_num [exponent])
    _ ≤ ∑ _ : ι, B := Finset.sum_le_sum fun i _ => (hf i).2
    _ = _ := by simp

private def L2Pair (w B : ℝ) (f g : Point d → ℝ) : Prop :=
  LpBound 2 (torus d) f B ∧ LpBound 2 (torus d) g B ∧ LpBound 2 (torus d) (f - g) (B * w)

private theorem L2Pair.fixed {w B : ℝ} {f : Point d → ℝ}
    (hw : 0 ≤ w) (hf : LpBound 2 (torus d) f B) : L2Pair w B f f := by
  have hB : 0 ≤ B := lpNorm_nonneg.trans hf.2
  refine ⟨hf, hf, ?_⟩
  rw [sub_self]
  exact ⟨MemLp.zero, by simpa [normLp] using mul_nonneg hB hw⟩

private theorem L2Pair.add {w B D : ℝ} {f f' g g' : Point d → ℝ}
    (hf : L2Pair w B f f') (hg : L2Pair w D g g') :
    L2Pair w (B + D) (f + g) (f' + g') := by
  refine ⟨lp_bound_add hf.1 hg.1, lp_bound_add hf.2.1 hg.2.1, ?_⟩
  rw [show f + g - (f' + g') = (f - f') + (g - g') by abel, add_mul]
  exact lp_bound_add hf.2.2 hg.2.2

private theorem L2Pair.smul {w A B a a' : ℝ} {f f' : Point d → ℝ}
    (ha : PairBound w A a a') (hf : L2Pair w B f f') :
    L2Pair w (2 * A * B) (a • f) (a' • f') := by
  have hA := (abs_nonneg a).trans ha.1
  have hB : 0 ≤ B := lpNorm_nonneg.trans hf.1.2
  have hsize : A * B ≤ 2 * A * B := by nlinarith [mul_nonneg hA hB]
  have h₁ := lp_bound_smul hf.1 ha.1
  have h₂ := lp_bound_smul hf.2.1 ha.2.1
  refine ⟨⟨h₁.1, h₁.2.trans hsize⟩, ⟨h₂.1, h₂.2.trans hsize⟩, ?_⟩
  have heq : a • f - a' • f' = (a - a') • f + a' • (f - f') := by
    funext θ
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq, show 2 * A * B * w = (A * w) * B + A * (B * w) by ring]
  exact lp_bound_add (lp_bound_smul hf.1 ha.2.2) (lp_bound_smul hf.2.2 ha.2.1)

private theorem L2Pair.sum {ι : Type} [Fintype ι] {w B : ℝ} {f g : ι → Point d → ℝ}
    (h : ∀ i, L2Pair w B (f i) (g i)) :
    L2Pair w (Fintype.card ι * B) (∑ i, f i) (∑ i, g i) := by
  refine ⟨lp_bound_sum (fun i => (h i).1), lp_bound_sum (fun i => (h i).2.1), ?_⟩
  rw [← Finset.sum_sub_distrib, mul_assoc]
  exact lp_bound_sum (fun i => (h i).2.2)

private theorem conormal_eq_sum (A : Coeff d m) (n : Point d) (u : Field d m) (α : Fin m) :
    (fun θ => conormal A n u θ α) = ∑ i, n i • (fun θ => flux A u i θ α) := by
  funext θ
  simp only [conormal, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, Pi.smul_apply,
    smul_eq_mul]

private theorem conormal_pair {A : Coeff d m} {n n' : Point d} {u : Field d m}
    {w E : ℝ} (hw : 0 ≤ w) (hn : ∀ i, PairBound w 1 (n i) (n' i))
    (α : Fin m) (hf : ∀ i, LpBound 2 (torus d) (fun θ => flux A u i θ α) E) :
    L2Pair w (d * (2 * 1 * E)) (fun θ => conormal A n u θ α)
      (fun θ => conormal A n' u θ α) := by
  rw [conormal_eq_sum, conormal_eq_sum]
  simpa only [Fintype.card_fin] using
    (L2Pair.sum fun i => (L2Pair.fixed hw (hf i)).smul (hn i))

private theorem unnormalized_eq_sum (hFlux : TraceDirichletFluxIdentity.Stmt)
    {A : Coeff d m} {χstar : Corrector d m} {V : CylinderCorrector d m} {n : Point d}
    (hχ : IsCorrector (adjoint A) χstar) (hV : DirichletLayers A χstar n V) (α β : Fin m) :
    (fun θ => (normalBlock (adjoint A θ) n * normalSlope χstar V n θ) α β) =
      ∑ j, n j • ((fun θ => conormal (adjoint A) n (fun y => affine j β y + χstar j β y) θ α) +
        (fun θ => traceFlux (adjoint A) n (V j β) θ α)) := by
  funext θ
  have h := congrArg (fun x : Value m => x α) (hFlux A χstar V n θ hχ hV β)
  simpa only [vec, PiLp.toLp_apply, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.smul_apply, PiLp.add_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] using h

private theorem unnormalized_pair (hFlux : TraceDirichletFluxIdentity.Stmt)
    {A : Coeff d m} {χstar : Corrector d m} {V V' : CylinderCorrector d m} {n n' : Point d}
    (hχ : IsCorrector (adjoint A) χstar) (hV : DirichletLayers A χstar n V)
    (hV' : DirichletLayers A χstar n' V') {w E T : ℝ}
    (hw : 0 ≤ w) (hn : ∀ i, PairBound w 1 (n i) (n' i))
    (hf : ∀ i j α β, LpBound 2 (torus d)
      (fun θ => flux (adjoint A) (fun y => affine j β y + χstar j β y) i θ α) E)
    (ht : ∀ j β, LpBound 2 (torus d) (traceFlux (adjoint A) n (V j β)) T ∧
      LpBound 2 (torus d) (traceFlux (adjoint A) n' (V' j β)) T ∧
      LpBound 2 (torus d) (traceFlux (adjoint A) n (V j β) -
        traceFlux (adjoint A) n' (V' j β)) (T * w))
    (α β : Fin m) :
    L2Pair w (d * (2 * 1 * (d * (2 * 1 * E) + T)))
      (fun θ => (normalBlock (adjoint A θ) n * normalSlope χstar V n θ) α β)
      (fun θ => (normalBlock (adjoint A θ) n' * normalSlope χstar V' n' θ) α β) := by
  rw [unnormalized_eq_sum hFlux hχ hV, unnormalized_eq_sum hFlux hχ hV']
  have hlayer (j : Fin d) :
      L2Pair w T (fun θ => traceFlux (adjoint A) n (V j β) θ α)
        (fun θ => traceFlux (adjoint A) n' (V' j β) θ α) :=
    ⟨lp_bound_coord (ht j β).1 α, lp_bound_coord (ht j β).2.1 α,
      lp_bound_coord (ht j β).2.2 α⟩
  simpa only [Fintype.card_fin] using
    (L2Pair.sum fun j =>
      ((conormal_pair hw hn α (fun i => hf i j α β)).add (hlayer j)).smul (hn j))

private theorem multiplier_eq_sum (A : Coeff d m) (H : Tensor d m)
    (χstar : Corrector d m) (V : CylinderCorrector d m) (n : Point d) (α β : Fin m) :
    (fun θ => dirichletMultiplier A H χstar V n θ α β) =
      ∑ γ, (normalBlock H n)⁻¹ α γ •
        (fun θ => (normalBlock (adjoint A θ) n * normalSlope χstar V n θ) β γ) := by
  funext θ
  simp only [multiplier_flux, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private theorem multiplier_pair {A : Coeff d m} {H : Tensor d m} {χstar : Corrector d m}
    {V V' : CylinderCorrector d m} {n n' : Point d} {w I U : ℝ}
    (hi : ∀ α β, PairBound w I ((normalBlock H n)⁻¹ α β)
      ((normalBlock H n')⁻¹ α β))
    (hq : ∀ α β, L2Pair w U
      (fun θ => (normalBlock (adjoint A θ) n * normalSlope χstar V n θ) α β)
      (fun θ => (normalBlock (adjoint A θ) n' * normalSlope χstar V' n' θ) α β))
    (α β : Fin m) :
    L2Pair w (m * (2 * I * U))
      (fun θ => dirichletMultiplier A H χstar V n θ α β)
      (fun θ => dirichletMultiplier A H χstar V' n' θ α β) := by
  rw [multiplier_eq_sum, multiplier_eq_sum]
  simpa only [Fintype.card_fin] using (L2Pair.sum fun γ => (hq β γ).smul (hi α γ))

/-- NOTE §2. Insert the uniform adjoint layer flux estimates into the
Dirichlet phase multiplier, with the normalization of AKMP L1030–1043. -/
public theorem TraceDirichletKernel.of_inputs (hCell : TraceCellDirichlet.Stmt)
    (hFlux : TraceDirichletFluxIdentity.Stmt) : TraceDirichletKernel.Stmt := by
  intro d hd
  obtain ⟨kT, hkT⟩ := hCell d hd
  refine ⟨max kT (d + 3), ?_⟩
  intro m ell M hm hell hM
  obtain ⟨T, hT, ht⟩ := hkT m ell M hm hell hM
  obtain ⟨J, hJ, hj⟩ := CellCorrectorBounds.proof d m 1 ell M hell hM
  obtain ⟨K, _, henergy⟩ := CellHomogenizedEnergy.proof d m ell M hell hM
  let E := (d : ℝ) * m * (M * (1 + J))
  let R := ell⁻¹
  let I := R + m * (m * (R * ((d : ℝ) * (d * (2 * (2 * 1 * E) * 1)) * R)))
  let U := (d : ℝ) * (2 * 1 * (d * (2 * 1 * E) + T))
  let C₀ := (m : ℝ) * (2 * I * U)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hR : 0 ≤ R := inv_nonneg.mpr hell.le
  have hI : 0 ≤ I := by dsimp [I]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  refine ⟨1 + C₀, by linarith, ?_⟩
  intro A χ χstar H he hs hb hc
  have hbT : CoefficientBound kT M A :=
    fun r hr θ hθ i j α β => hb r (hr.trans (le_max_left _ _)) θ hθ i j α β
  have hb0 : CoefficientBound 0 M A :=
    fun r hr θ hθ i j α β => hb r (hr.trans (Nat.zero_le _)) θ hθ i j α β
  have hb1 : CoefficientBound (1 + d + 2) M A :=
    fun r hr θ hθ i j α β => hb r
      (hr.trans (by have h := le_max_right kT (d + 3); omega)) θ hθ i j α β
  obtain ⟨hAdjE, hAdjS, hAdjB⟩ := CellAdjointCoefficients.proof d m ell A
  have hjet := hj A χ he hs hb1 hc.1
  have hjetstar := hj (adjoint A) χstar (hAdjE he) (hAdjS hs)
    (hAdjB _ _ hb1) hc.2.1
  have hEffective : ∀ i j α β, |H i j α β| ≤ E :=
    effective_entry_bound hM hb0 hc hjet
  have hLower : ∀ y ξ, ell * gradientNormSq ξ ≤ energyForm (fun _ => H) y ξ := by
    rw [hc.2.2.2.2.2.2.1]
    exact fun y ξ => (henergy A χ he hs hb0 hc.1 y ξ).1
  have hInverse (n : Point d) (hn : ‖n‖ = 1) :
      IsUnit (normalBlock H n).det ∧ ∀ α β, |(normalBlock H n)⁻¹ α β| ≤ R := by
    obtain ⟨hdet, hinv⟩ := CellNormalInverse.proof d m ell H hell hLower n hn
    exact ⟨hdet, inverse_column_entries hinv⟩
  have hF (i j : Fin d) (α β : Fin m) :
      LpBound 2 (torus d)
        (fun θ => flux (adjoint A) (fun y => affine j β y + χstar j β y) i θ α) E := by
    apply lp_bound_on_cell hE (hc.2.2.2.2.2.1 i j α β).aestronglyMeasurable
    intro θ hθ
    exact flux_entry_bound hM (hAdjB _ _ hb0) hc.2.1 hjetstar θ hθ i j α β
  intro n n' V V' hn hn' hV hV' α β
  have hN := normal_entries hn.1 hn'.1 (le_rfl : ‖n - n'‖ ≤ ‖n - n'‖)
  obtain ⟨hdet, hinv⟩ := hInverse n hn.1
  obtain ⟨hdet', hinv'⟩ := hInverse n' hn'.1
  have hInvPair (i j : Fin m) : PairBound ‖n - n'‖ I
      ((normalBlock H n)⁻¹ i j) ((normalBlock H n')⁻¹ i j) :=
    inverse_entries (norm_nonneg _) hR hdet hdet' hinv hinv'
      (normal_block_entries hEffective hN (norm_nonneg _)) i j
  have htrace := ht A χstar he hs hbT hc.2.1 n n' V V' hn hn' hV hV'
  have htrace' := ht A χstar he hs hbT hc.2.1 n' n V' V hn' hn hV' hV
  have hQ (i j : Fin m) : L2Pair ‖n - n'‖ U
      (fun θ => (normalBlock (adjoint A θ) n * normalSlope χstar V n θ) i j)
      (fun θ => (normalBlock (adjoint A θ) n' * normalSlope χstar V' n' θ) i j) :=
    unnormalized_pair hFlux hc.2.1 hV hV' (norm_nonneg _) hN hF
      (fun k β => ⟨(htrace k β).1, (htrace' k β).1, (htrace k β).2⟩) i j
  have h := multiplier_pair hInvPair hQ α β
  have hC : C₀ ≤ 1 + C₀ := by linarith
  exact ⟨⟨h.1.1, h.1.2.trans hC⟩,
    ⟨h.2.2.1, h.2.2.2.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))⟩⟩

end BoundaryLayers
