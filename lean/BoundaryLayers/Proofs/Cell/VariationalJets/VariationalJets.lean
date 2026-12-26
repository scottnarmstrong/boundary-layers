/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Cell.Fourier
public import BoundaryLayers.Statements.Cell.Torus
public import BoundaryLayers.Statements.Cell.Trial
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.PeriodicParts.Main
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import BoundaryLayers.Proofs.Cell.VariationalJets.WordCommutators

/-! Uniform energy estimates for differentiated periodic tests.
See SZ17 L147–175, L491–504 and PROOF §2 and §8. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ContDiff ENNReal

noncomputable section

namespace BoundaryLayers

namespace VariationalJets

variable {d m : ℕ}

private theorem cell_ae : ∀ᵐ x ∂torus d, x ∈ cell d := by
  apply ae_restrict_mem
  have hcell : cell d = ⋂ i : Fin d, {x : Point d | x i ∈ Set.Ico (0 : ℝ) 1} := by
    ext x
    simp [cell]
  rw [hcell]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Ico.preimage (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).continuous.measurable

private theorem cell_bounded {E : Type} [NormedAddCommGroup E] {f : Point d → E}
    (hf : Continuous f) : ∃ C : ℝ, ∀ᵐ x ∂torus d, ‖f x‖ ≤ C := by
  have hball : cell d ⊆ Metric.closedBall (0 : Point d) (Real.sqrt d) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    calc
      ∑ i, ‖x i‖ ^ 2 ≤ ∑ _ : Fin d, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        have hi := hx i
        rw [Real.norm_of_nonneg hi.1]
        nlinarith [hi.1, hi.2, mul_nonneg hi.1 (sub_nonneg.mpr hi.2.le)]
      _ = d := by simp
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Point d) (Real.sqrt d)).bddAbove_image
    hf.norm.continuousOn
  exact ⟨C, cell_ae.mono fun x hx => hC ⟨x, hball hx, rfl⟩⟩

private theorem cell_memLp {E : Type} [NormedAddCommGroup E] {f : Point d → E}
    (hf : Continuous f) (p : ℝ≥0∞) : MemLp f p (torus d) := by
  let : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩
  obtain ⟨C, hC⟩ := cell_bounded hf
  exact MemLp.of_bound hf.aestronglyMeasurable C hC

private theorem cell_integrable {f : Point d → ℝ} (hf : Continuous f) :
    Integrable f (torus d) :=
  memLp_one_iff_integrable.mp (cell_memLp hf 1)

private def gradSize (u : Field d m) (x : Point d) : ℝ :=
  Real.sqrt (∑ i, ‖derivCoord i u x‖ ^ 2)

private theorem gradSize_nonneg (u : Field d m) (x : Point d) : 0 ≤ gradSize u x :=
  Real.sqrt_nonneg _

private theorem gradSize_sq (u : Field d m) (x : Point d) :
    gradSize u x ^ 2 = ∑ i, ‖derivCoord i u x‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem row_le_gradSize (u : Field d m) (x : Point d) (i : Fin d) :
    ‖derivCoord i u x‖ ≤ gradSize u x := by
  have h := Finset.single_le_sum (f := fun j => ‖derivCoord j u x‖ ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  exact le_of_sq_le_sq (h.trans_eq (gradSize_sq u x).symm) (gradSize_nonneg u x)

private theorem gradSize_continuous (hs : TorusSmoothData.Stmt.{0})
    {u : Field d m} (hu : TorusSmooth u) : Continuous (gradSize u) :=
  (continuous_finsetSum _ fun i _ => (((hs d u hu).1 [i]).1.1.continuous.norm.pow 2)).sqrt

private def l2Size (f : Point d → ℝ) : ℝ := Real.sqrt (∫ x, f x ^ 2 ∂torus d)

private theorem grad_l2 (u : Field d m) : l2Size (gradSize u) = cellGradNorm u := by
  simp only [l2Size, gradSize_sq, cellGradNorm, average]

private theorem norm_l2 {u : Field d m} (hu : Continuous u) :
    l2Size (fun x => ‖u x‖) = normLp 2 (torus d) u := by
  unfold l2Size normLp exponent
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simp) ENNReal.ofReal_ne_top
    hu.aestronglyMeasurable]
  simp [Real.sqrt_eq_rpow]

private theorem cauchy {a b : Point d → ℝ} (ha : Continuous a) (hb : Continuous b)
    (ha₀ : ∀ x, 0 ≤ a x) (hb₀ : ∀ x, 0 ≤ b x) :
    (∫ x, a x * b x ∂torus d) ≤ l2Size a * l2Size b := by
  have htwo : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  simpa [l2Size, Real.sqrt_eq_rpow, Real.rpow_two] using
    (integral_mul_le_Lp_mul_Lq_of_nonneg htwo (ae_of_all _ ha₀) (ae_of_all _ hb₀)
      (cell_memLp ha _) (cell_memLp hb _))

private theorem integral_le_l2 {a : Point d → ℝ} (ha : Continuous a)
    (ha₀ : ∀ x, 0 ≤ a x) : (∫ x, a x ∂torus d) ≤ l2Size a := by
  have h := cauchy ha (b := fun _ => 1) continuous_const ha₀ (fun _ => zero_le_one)
  simpa [l2Size, integral_const, Measure.real, (TorusQuotientMeasure.proof d).2] using h

private def pairing (v : Field d m) (P : Fin d → Field d m) (x : Point d) : ℝ :=
  ∑ i, inner ℝ (derivCoord i v x) (P i x)

private theorem pairing_continuous (hs : TorusSmoothData.Stmt.{0})
    {v : Field d m} (hv : TorusSmooth v) {P : Fin d → Field d m}
    (hP : ∀ i, Continuous (P i)) : Continuous (pairing v P) :=
  continuous_finsetSum _ fun i _ => ((hs d v hv).1 [i]).1.1.continuous.inner (hP i)

private theorem pairing_flux (A : Coeff d m) (v u : Field d m) (x : Point d) :
    pairing v (flux A u) x =
      ∑ i, ∑ α, ∑ j, ∑ β, derivCoord i v x α * A x i j α β * derivCoord j u x β := by
  unfold pairing
  apply Finset.sum_congr rfl
  intro i _
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, star_trivial]
  apply Finset.sum_congr rfl
  intro α _
  change (∑ j, ∑ β, A x i j α β * derivCoord j u x β) * derivCoord i v x α = _
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro β _
  ring

private theorem coercive {ell : ℝ} {A : Coeff d m} (hA : Elliptic ell A)
    (u : Field d m) (x : Point d) : ell * gradSize u x ^ 2 ≤ pairing u (flux A u) x := by
  rw [gradSize_sq, pairing_flux]
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  have h := (hA.2 x (fun i α => derivCoord i u x α)).1
  unfold gradientNormSq energyForm at h
  calc
    _ ≤ energyForm A x (fun i α => derivCoord i u x α) := h
    _ = _ := by
      unfold energyForm
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm

private def coeffFactor (d m : ℕ) (M : ℝ) : ℝ := (d : ℝ) * m * d * m * M

private theorem pairing_flux_bound {A : Coeff d m} {M : ℝ} {x : Point d}
    (hM : 0 ≤ M) (hA : ∀ i j α β, ‖A x i j α β‖ ≤ M) (u v : Field d m) :
    -pairing v (flux A u) x ≤ coeffFactor d m M * (gradSize v x * gradSize u x) := by
  rw [pairing_flux]
  simp only [← Finset.sum_neg_distrib]
  calc
    _ ≤ ∑ _i : Fin d, ∑ _α : Fin m, ∑ _j : Fin d, ∑ _β : Fin m,
        gradSize v x * M * gradSize u x := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun α _ =>
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun β _ => ?_
      apply (neg_le_abs _).trans
      rw [abs_mul, abs_mul]
      have hvi := (PiLp.norm_apply_le (derivCoord i v x) α).trans (row_le_gradSize v x i)
      have huj := (PiLp.norm_apply_le (derivCoord j u x) β).trans (row_le_gradSize u x j)
      exact mul_le_mul
        (mul_le_mul hvi (hA i j α β) (abs_nonneg _) (gradSize_nonneg v x))
        huj (abs_nonneg _) (mul_nonneg (gradSize_nonneg v x) hM)
    _ = _ := by simp [coeffFactor]; ring

private theorem pairing_data_bound {F : Fin d → Field d m} {B : ℝ} {x : Point d}
    (hF : ∀ i, ‖F i x‖ ≤ B) (v : Field d m) :
    -pairing v F x ≤ ((d : ℝ) * B) * gradSize v x := by
  unfold pairing
  rw [← Finset.sum_neg_distrib]
  calc
    _ ≤ ∑ _ : Fin d, gradSize v x * B := by
      refine Finset.sum_le_sum fun i _ => (neg_le_abs _).trans ?_
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (row_le_gradSize v x i) (hF i) (norm_nonneg _) (gradSize_nonneg v x))
    _ = _ := by simp; ring

private theorem pairing_add (v : Field d m) (P Q : Fin d → Field d m) (x : Point d) :
    pairing v (fun i y => P i y + Q i y) x = pairing v P x + pairing v Q x := by
  simp [pairing, inner_add_right, Finset.sum_add_distrib]

private theorem pairing_list {ι : Type} (s : List ι) (P : ι → Fin d → Field d m)
    (v : Field d m) (x : Point d) :
    pairing v (fun i y => (s.map (fun p => P p i y)).sum) x =
      (s.map (fun p => pairing v (P p) x)).sum := by
  induction s with
  | nil => simp [pairing]
  | cons p s ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [pairing_add, ih]

private theorem continuous_list {ι : Type} (s : List ι) (a : ι → Point d → ℝ)
    (ha : ∀ p, Continuous (a p)) : Continuous (fun x => (s.map (fun p => a p x)).sum) := by
  induction s with
  | nil => exact continuous_const
  | cons p s ih => exact (ha p).add ih

private theorem integral_list {ι : Type} (s : List ι) (a : ι → Point d → ℝ)
    (ha : ∀ p, Continuous (a p)) :
    (∫ x, (s.map (fun p => a p x)).sum ∂torus d) =
      (s.map (fun p => ∫ x, a p x ∂torus d)).sum := by
  induction s with
  | nil => simp
  | cons p s ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [integral_add (cell_integrable (ha p)) (cell_integrable (continuous_list s a ha)), ih]

private theorem sum_mono {ι : Type} {s : List ι} {a b : ι → ℝ}
    (h : ∀ p ∈ s, a p ≤ b p) : (s.map a).sum ≤ (s.map b).sum := by
  induction s with
  | nil => simp
  | cons p s ih =>
    exact add_le_add (h p (by simp)) (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

private theorem coeffWord_smooth (hs : TorusSmoothData.Stmt.{0})
    {A : Coeff d m} (hA : SmoothCoefficients A) (w : List (Fin d)) :
    SmoothCoefficients (coeffWord w A) := by
  have h (i j : Fin d) (α β : Fin m) :
      TorusSmooth (fun x => coeffWord w A x i j α β) := by
    apply fun h => ((hs d _ h).1 w).1
    exact ⟨hA.2 i j α β, fun x z => congrArg (fun T : Tensor d m => T i j α β) (hA.1 x z)⟩
  refine ⟨?_, fun i j α β => (h i j α β).1⟩
  intro x z
  funext i j α β
  exact (h i j α β).2 x z

private theorem word_mem {V : Submodule ℝ (Field d m)}
    (hV : ∀ v ∈ V, CellUnknown v ∧ ∀ i, derivCoord i v ∈ V)
    {u : Field d m} (hu : u ∈ V) (w : List (Fin d)) : cellDerivs w u ∈ V := by
  induction w with
  | nil => exact hu
  | cons i w ih => exact (hV _ ih).2 i

private theorem differentiated_pairing (hs : TorusSmoothData.Stmt.{0}) (hibp : TorusInnerIBP.Stmt)
    {A : Coeff d m} {u g : Field d m} {F : Fin d → Field d m}
    {V : Submodule ℝ (Field d m)}
    (hV : ∀ v ∈ V, CellUnknown v ∧ ∀ i, derivCoord i v ∈ V)
    (hu : u ∈ V) (hA : SmoothCoefficients A) (hF : ∀ i, TorusSmooth (F i)) (hg : TorusSmooth g)
    (hvar : CellVariational A F g u (V : Set (Field d m))) (w : List (Fin d))
    (v : Field d m) (hv : v ∈ V) :
    (∫ x, pairing v (fun i y => cellDerivs w (fun z => flux A u i z + F i z) y) x ∂torus d) =
      ∫ x, inner ℝ (v x) (cellDerivs w g x) ∂torus d := by
  have hu₀ := (hV u hu).1.1
  have hflux := flux_smooth hs hA hu₀
  apply weak_word hs hibp hV
    (P := fun i x => flux A u i x + F i x) (g := g)
    (fun i => ⟨(hflux i).1.add (hF i).1, fun x z => by dsimp only; rw [(hflux i).2 x z, (hF i).2 x z]⟩)
    hg _ w v hv
  intro v hv
  have hv₀ := (hV v hv).1.1
  have hc₁ := pairing_continuous hs hv₀ (fun i => (hflux i).1.continuous)
  have hc₂ := pairing_continuous hs hv₀ (fun i => (hF i).1.continuous)
  have hc₃ : Continuous (fun x => inner ℝ (v x) (g x)) := hv₀.1.continuous.inner hg.1.continuous
  have he := hvar v hv
  change (∫ x, pairing v (flux A u) x ∂torus d) =
    ∫ x, inner ℝ (v x) (g x) - pairing v F x ∂torus d at he
  rw [integral_sub (cell_integrable hc₃) (cell_integrable hc₂)] at he
  change (∫ x, pairing v (fun i y => flux A u i y + F i y) x ∂torus d) = _
  simp_rw [pairing_add]
  rw [integral_add (cell_integrable hc₁) (cell_integrable hc₂), he, sub_add_cancel]

private def poincareFactor : ℝ := (2 * Real.pi)⁻¹

private theorem poincareFactor_pos : 0 < poincareFactor := by
  unfold poincareFactor
  positivity

private theorem word_energy (hs : TorusSmoothData.Stmt.{0}) (hibp : TorusInnerIBP.Stmt)
    (hp : TorusPoincare.Stmt)
    {k : ℕ} {ell M B : ℝ} {A : Coeff d m} {u g : Field d m} {F : Fin d → Field d m}
    {V : Submodule ℝ (Field d m)}
    (hV : ∀ v ∈ V, CellUnknown v ∧ ∀ i, derivCoord i v ∈ V)
    (hu : u ∈ V) (hell : Elliptic ell A) (hA : SmoothCoefficients A)
    (hAB : CoefficientBound k M A) (hM : 0 ≤ M)
    (hF : ∀ i, TorusSmooth (F i) ∧ CellJetBound k B (F i))
    (hg : TorusSmooth g) (hgB : CellJetBound k B g)
    (hvar : CellVariational A F g u (V : Set (Field d m)))
    {w : List (Fin d)} (hw : w.length ≤ k) :
    cellGradNorm (cellDerivs w u) ≤
      (((d : ℝ) + poincareFactor) * B + coeffFactor d m M *
        ((commutators w).map (fun p => cellGradNorm (cellDerivs p.2 u))).sum) / ell := by
  let v := cellDerivs w u
  let f := fun i => cellDerivs w (F i)
  let P := fun (p : List (Fin d) × List (Fin d)) => flux (coeffWord p.1 A) (cellDerivs p.2 u)
  let E := cellGradNorm v
  let H := fun p : List (Fin d) × List (Fin d) => cellGradNorm (cellDerivs p.2 u)
  have hv := word_mem hV hu w
  have hv₀ := (hV v hv).1
  have hB : 0 ≤ B := (norm_nonneg _).trans (hgB [] (by simp) (0 : Point d))
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  have hv' := gradSize_continuous hs hv₀.1
  have hpc : l2Size (fun x => ‖v x‖) ≤ poincareFactor * E := by
    rw [norm_l2 hv₀.1.1.continuous]
    exact (hp d m v hv₀).2
  have hsource :
      (∫ x, inner ℝ (v x) (cellDerivs w g x) ∂torus d) ≤ B * (poincareFactor * E) := by
    calc
      _ ≤ ∫ x, B * ‖v x‖ ∂torus d := by
        apply integral_mono
          (cell_integrable (hv₀.1.1.continuous.inner ((hs d g hg).1 w).1.1.continuous))
          (cell_integrable (continuous_const.mul hv₀.1.1.continuous.norm))
        intro x
        change inner ℝ (v x) (cellDerivs w g x) ≤ B * ‖v x‖
        rw [mul_comm B]
        exact (real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hgB w hw x) (norm_nonneg _))
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left
          ((integral_le_l2 hv₀.1.1.continuous.norm (fun _ => norm_nonneg _)).trans hpc) hB
  have hfluxcont := fun i => (flux_smooth hs hA hv₀.1 i).1.continuous
  have hfcont := fun i => ((hs d (F i) (hF i).1).1 w).1.1.continuous
  have hPcont (p : List (Fin d) × List (Fin d)) (i : Fin d) : Continuous (P p i) :=
    (flux_smooth hs (coeffWord_smooth hs hA p.1) (hV _ (word_mem hV hu p.2)).1.1 i).1.continuous
  have hc₁ := pairing_continuous hs hv₀.1 hfluxcont
  have hc₂ : Continuous (pairing v f) := pairing_continuous hs hv₀.1 hfcont
  have hc₃ := fun p => pairing_continuous hs hv₀.1 (hPcont p)
  have heq := differentiated_pairing hs hibp hV hu hA (fun i => (hF i).1) hg hvar w v hv
  have hsplit (x : Point d) :
      pairing v (fun i y => cellDerivs w (fun z => flux A u i z + F i z) y) x =
        pairing v (flux A v) x + pairing v f x +
          ((commutators w).map (fun p => pairing v (P p) x)).sum := by
    have hrow := fun i y => flux_word hs hA (hV u hu).1.1 (hF i).1 w i y
    change pairing v (fun i y => _) x = _
    simp_rw [hrow]
    rw [pairing_add, pairing_add, pairing_list]
  simp_rw [hsplit] at heq
  have hc₁₂ : Integrable (fun x => pairing v (flux A v) x + pairing v f x) (torus d) :=
    (cell_integrable hc₁).add (cell_integrable hc₂)
  rw [integral_add hc₁₂
        (cell_integrable (continuous_list _ _ hc₃)),
    integral_add (cell_integrable hc₁) (cell_integrable hc₂),
    integral_list _ _ hc₃] at heq
  have hcoercive : ell * E ^ 2 ≤ ∫ x, pairing v (flux A v) x ∂torus d := by
    have h := integral_mono (cell_integrable (continuous_const.mul (hv'.pow 2)))
      (cell_integrable hc₁) (coercive hell v)
    change (∫ x, ell * gradSize v x ^ 2 ∂torus d) ≤ _ at h
    rw [integral_const_mul] at h
    have hnonneg : 0 ≤ ∫ x, gradSize v x ^ 2 ∂torus d :=
      integral_nonneg (fun x => sq_nonneg _)
    rw [show E ^ 2 = ∫ x, gradSize v x ^ 2 ∂torus d by
      change cellGradNorm v ^ 2 = _
      rw [← grad_l2 v]
      exact Real.sq_sqrt hnonneg]
    exact h
  have hforce : -(∫ x, pairing v f x ∂torus d) ≤ ((d : ℝ) * B) * E := by
    rw [← integral_neg]
    calc
      _ ≤ ∫ x, ((d : ℝ) * B) * gradSize v x ∂torus d :=
        integral_mono (cell_integrable hc₂.neg) (cell_integrable (continuous_const.mul hv'))
          (fun x => pairing_data_bound (fun i => (hF i).2 w hw x) v)
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left
          ((integral_le_l2 hv' (gradSize_nonneg v)).trans_eq (grad_l2 v)) (by positivity)
  have hcomm (p : List (Fin d) × List (Fin d)) (hp' : p ∈ commutators w) :
      -(∫ x, pairing v (P p) x ∂torus d) ≤ coeffFactor d m M * (E * H p) := by
    let z := cellDerivs p.2 u
    have hz := gradSize_continuous hs (hV z (word_mem hV hu p.2)).1.1
    rw [← integral_neg]
    calc
      _ ≤ ∫ x, coeffFactor d m M * (gradSize v x * gradSize z x) ∂torus d := by
        apply integral_mono_ae (cell_integrable (hc₃ p).neg)
          (cell_integrable (continuous_const.mul (hv'.mul hz)))
        exact cell_ae.mono fun x hx => pairing_flux_bound hM
          (coeff_word_bound hA hAB ((commutators_orders hp').1.trans hw) hx) z v
      _ ≤ _ := by
        rw [integral_const_mul]
        have h := cauchy hv' hz (gradSize_nonneg v) (gradSize_nonneg z)
        rw [grad_l2, grad_l2] at h
        exact mul_le_mul_of_nonneg_left h (by unfold coeffFactor; positivity)
  have hsum : -((commutators w).map (fun p => ∫ x, pairing v (P p) x ∂torus d)).sum ≤
      coeffFactor d m M * E * ((commutators w).map H).sum := by
    let a := fun p => ∫ x, pairing v (P p) x ∂torus d
    have hneg (s : List (List (Fin d) × List (Fin d))) :
        -(s.map a).sum = (s.map (fun p => -a p)).sum := by
      induction s with
      | nil => simp
      | cons p s ih => simp only [List.map_cons, List.sum_cons, neg_add, ih]
    rw [hneg, ← List.sum_map_mul_left]
    exact sum_mono (fun p hp' => by simpa only [mul_assoc] using hcomm p hp')
  have htotal : ell * E ^ 2 ≤
      E * (((d : ℝ) + poincareFactor) * B + coeffFactor d m M * ((commutators w).map H).sum) := by
    calc
      ell * E ^ 2 ≤ _ := hcoercive
      _ ≤ B * (poincareFactor * E) + ((d : ℝ) * B) * E +
          coeffFactor d m M * E * ((commutators w).map H).sum := by linarith
      _ = _ := by ring
  change E ≤ _
  by_cases hz : E = 0
  · rw [hz]
    apply div_nonneg _ hell.1.le
    apply add_nonneg (by positivity [poincareFactor_pos])
    exact mul_nonneg (by unfold coeffFactor; positivity)
      (List.sum_nonneg fun b hb => by
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hb
        exact Real.sqrt_nonneg _)
  · apply (le_div_iff₀ hell.1).mpr
    apply (mul_le_mul_iff_of_pos_left (lt_of_le_of_ne hE (Ne.symm hz))).mp
    calc
      E * (E * ell) = ell * E ^ 2 := by ring
      _ ≤ _ := htotal

end VariationalJets

open VariationalJets in
/-- Uniform bounds through order (k) for any derivative-invariant trial space. -/
theorem TorusVariationalBounds.of_inputs (hp : TorusPoincare.Stmt) : TorusVariationalBounds.Stmt := by
  intro d m k ell M hell hM
  let D : ℝ := (d : ℝ) + poincareFactor
  let L : ℝ := coeffFactor d m M
  let N : ℝ := (2 ^ k : ℕ)
  let C : ℕ → ℝ := Nat.rec (D / ell) (fun _ c => c + (D + L * (N * c)) / ell)
  have hD : 0 < D := by dsimp [D]; positivity [poincareFactor_pos]
  have hL : 0 ≤ L := by dsimp [L, coeffFactor]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hC (r : ℕ) : 0 < C r := by
    induction r with
    | zero => exact div_pos hD hell
    | succ r ih =>
      change 0 < C r + (D + L * (N * C r)) / ell
      positivity
  refine ⟨C k, hC k, ?_⟩
  intro A F g B hEll hA hAB hF hg hgB V u hV hu hvar
  have hB : 0 ≤ B := (norm_nonneg _).trans (hgB [] (by simp) (0 : Point d))
  have henergy := fun w hw => word_energy TorusSmoothData.proof TorusInnerIBP.proof hp
    hV hu hEll hA hAB hM hF hg hgB hvar (w := w) hw
  have hbound (r : ℕ) (hr : r ≤ k) :
      ∀ w : List (Fin d), w.length ≤ r → cellGradNorm (cellDerivs w u) ≤ C r * B := by
    induction r with
    | zero =>
      intro w hw
      have hw' : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
      subst w
      have he := henergy [] (by simp)
      simp only [commutators, List.map_nil, List.sum_nil, mul_zero, add_zero] at he
      change cellGradNorm (cellDerivs [] u) ≤ (D / ell) * B
      convert he using 1
      change D / ell * B = (D * B) / ell
      ring
    | succ r ih =>
      intro w hw
      have hr' : r ≤ k := (Nat.le_succ r).trans hr
      have hwk := hw.trans hr
      have hnext : C r ≤ C (r + 1) := by
        change C r ≤ C r + (D + L * (N * C r)) / ell
        have := (hC r).le
        exact le_add_of_nonneg_right (by positivity)
      by_cases hwr : w.length ≤ r
      · exact (ih hr' w hwr).trans (mul_le_mul_of_nonneg_right hnext hB)
      · have hcount : ((commutators w).length : ℝ) ≤ N := by
          have h₁ := commutators_length w
          have h₂ : 2 ^ w.length ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hwk
          dsimp [N]
          exact_mod_cast (show (commutators w).length ≤ 2 ^ k by omega)
        have hs : ((commutators w).map (fun p => cellGradNorm (cellDerivs p.2 u))).sum ≤
            N * (C r * B) := by
          calc
            _ ≤ ((commutators w).map (fun _ => C r * B)).sum :=
              sum_mono fun p hp' => ih hr' p.2 (by have := (commutators_orders hp').2; omega)
            _ = ((commutators w).length : ℝ) * (C r * B) := by
              simp [nsmul_eq_mul]
            _ ≤ _ := mul_le_mul_of_nonneg_right hcount (mul_nonneg (hC r).le hB)
        calc
          _ ≤ ((D * B) + L *
              ((commutators w).map (fun p => cellGradNorm (cellDerivs p.2 u))).sum) / ell :=
            henergy w hwk
          _ ≤ (D * B + L * (N * (C r * B))) / ell :=
            div_le_div_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs hL)) hell.le
          _ = ((D + L * (N * C r)) / ell) * B := by ring
          _ ≤ C (r + 1) * B := by
            apply mul_le_mul_of_nonneg_right _ hB
            change (D + L * (N * C r)) / ell ≤ C r + (D + L * (N * C r)) / ell
            exact le_add_of_nonneg_left (hC r).le
  exact hbound k le_rfl

end BoundaryLayers
