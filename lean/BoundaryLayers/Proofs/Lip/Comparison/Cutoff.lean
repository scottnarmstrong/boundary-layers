/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lip.Comparison
public import BoundaryLayers.Statements.Found.Density
public import BoundaryLayers.Statements.Found.Loads
public import BoundaryLayers.Statements.Found.Solvability
import BoundaryLayers.Proofs.Found.CoerciveGradientSpaceSolve.EnergySolve
public import BoundaryLayers.Defs.Lip.Energy
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.Main
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import BoundaryLayers.Proofs.Cell.Rescaling.Rescaling
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The cutoff comparison in PROOF §2.2, at the scale of SLN L8650–8675.
The rescaled potential pairing uses SZ16 L736–753 and L3510–3524. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.LipComparison

variable {d m : ℕ}

private theorem exponent_two : exponent 2 = 2 := by norm_num [exponent]

private theorem indicator_eventually_zero {E : Type*} [Zero E]
    {D : Set (Point d)} (hD : IsOpen D) {a : ℝ} (ha : 0 < a) {w : Point d → E}
    (hzero : EqOn w 0 (boundaryStrip D a)) {x : Point d} (hx : x ∉ D) :
    D.indicator w =ᶠ[𝓝 x] 0 := by
  by_cases hcl : x ∈ closure D
  · have hfr : x ∈ frontier D := by
      rw [frontier, hD.interior_eq]
      exact ⟨hcl, hx⟩
    filter_upwards [Metric.isOpen_eball.mem_nhds
      (Metric.mem_eball_self (ENNReal.ofReal_pos.mpr ha) (x := x))] with y hy
    by_cases hyD : y ∈ D
    · rw [indicator_of_mem hyD]
      exact hzero ⟨hyD, (Metric.infEDist_le_edist_of_mem hfr).trans_lt hy⟩
    · exact indicator_of_notMem hyD _
  · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcl] with y hy
    exact indicator_of_notMem (fun hyD => hy (subset_closure hyD)) _

private theorem smooth_indicator_strip {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set (Point d)} (hD : IsOpen D)
    {a : ℝ} (ha : 0 < a) {w : Point d → E}
    (hw : ContDiffOn ℝ ∞ w D) (hzero : EqOn w 0 (boundaryStrip D a)) :
    ContDiff ℝ ∞ (D.indicator w) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ D
  · apply (hw.contDiffAt (hD.mem_nhds hx)).congr_of_eventuallyEq
    filter_upwards [hD.mem_nhds hx] with y hy
    exact indicator_of_mem hy _
  · exact contDiffAt_const.congr_of_eventuallyEq (indicator_eventually_zero hD ha hzero hx)

private theorem derivative_indicator {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set (Point d)} (hD : IsOpen D)
    {a : ℝ} (ha : 0 < a) {w : Point d → E}
    (hzero : EqOn w 0 (boundaryStrip D a)) (i : Fin d) :
    derivCoord i (D.indicator w) = D.indicator (derivCoord i w) := by
  funext x
  by_cases hx : x ∈ D
  · rw [indicator_of_mem hx]
    have heq : D.indicator w =ᶠ[𝓝 x] w := by
      filter_upwards [hD.mem_nhds hx] with y hy
      exact indicator_of_mem hy _
    unfold derivCoord
    rw [heq.fderiv_eq]
  · rw [indicator_of_notMem hx]
    unfold derivCoord
    rw [(indicator_eventually_zero hD ha hzero hx).fderiv_eq]
    simp

/-- Use a cutoff that is zero in an open inner strip to integrate the rescaled
cell divergence on the physical domain. There is no contribution from its face. -/
private theorem localized_cell_pairing {D : Set (Point d)} (hD : IsOpen D)
    {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (b : Fin d → Field d m) (Φ : Fin d → Fin d → Field d m)
    (hΦ : ∀ j i, TorusSmooth (Φ j i)) (hb : ∀ i, cellDiv (fun j => Φ j i) = b i)
    (W : Fin d → Field d m)
    (hW : ∀ i, ContDiffOn ℝ ∞ (W i) D ∧ HasCompactSupport (D.indicator (W i)) ∧
      EqOn (W i) 0 (boundaryStrip D a)) :
    Integrable (fun x => ∑ i, inner ℝ (b i (ε⁻¹ • x)) (W i x)) (volume.restrict D) ∧
    (∫ x in D, ∑ i, inner ℝ (b i (ε⁻¹ • x)) (W i x)) =
      -ε * ∫ x in D, ∑ j, ∑ i,
        inner ℝ (Φ j i (ε⁻¹ • x)) (derivCoord j (W i) x) := by
  have h := (CellRescaledDivPairing.proof d m b Φ hΦ hb (fun i => D.indicator (W i))
    (fun i => ⟨smooth_indicator_strip hD ha (hW i).1 (hW i).2.2, (hW i).2.1⟩)
    ε 0 hε)
  simp only [zero_add, derivative_indicator hD ha (hW _).2.2] at h
  have hleft : (fun x => ∑ i, inner ℝ (b i (ε⁻¹ • x)) (D.indicator (W i) x)) =
      D.indicator (fun x => ∑ i, inner ℝ (b i (ε⁻¹ • x)) (W i x)) := by
    ext x
    by_cases hx : x ∈ D <;> simp [hx]
  have hright : (fun x => ∑ j, ∑ i,
      inner ℝ (Φ j i (ε⁻¹ • x)) (D.indicator (derivCoord j (W i)) x)) =
      D.indicator (fun x => ∑ j, ∑ i, inner ℝ (Φ j i (ε⁻¹ • x)) (derivCoord j (W i) x)) := by
    ext x
    by_cases hx : x ∈ D <;> simp [hx]
  exact ⟨by simpa only [hleft, integrable_indicator_iff hD.measurableSet, IntegrableOn] using h.1,
    by simpa only [hleft, hright, integral_indicator hD.measurableSet] using h.2.2⟩

public theorem l2_pairing {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure (Point d)} {u v : Point d → E} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun x => inner ℝ (u x) (v x)) μ ∧
      |∫ x, inner ℝ (u x) (v x) ∂μ| ≤ normLp 2 μ u * normLp 2 μ v := by
  have heq : (fun x => inner ℝ (hu.toLp u x) (hv.toLp v x)) =ᵐ[μ]
      (fun x => inner ℝ (u x) (v x)) := by
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hux hvx
    rw [hux, hvx]
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) (hu.toLp u) (hv.toLp v)).congr heq, ?_⟩
  rw [← integral_congr_ae heq, ← L2.inner_def, normLp, normLp, exponent_two,
    ← toReal_eLpNorm, ← toReal_eLpNorm, ← Lp.norm_toLp u hu, ← Lp.norm_toLp v hv]
  exact abs_real_inner_le_norm _ _

private theorem l2_product {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {μ : Measure (Point d)} {u : Point d → E} {v : Point d → F}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun x => ‖u x‖ * ‖v x‖) μ ∧
      (∫ x, ‖u x‖ * ‖v x‖ ∂μ) ≤ normLp 2 μ u * normLp 2 μ v := by
  have h := l2_pairing hu.norm hv.norm
  change Integrable (fun x => ‖v x‖ * ‖u x‖) μ ∧
    |∫ x, ‖v x‖ * ‖u x‖ ∂μ| ≤ _ at h
  simp_rw [mul_comm ‖v _‖] at h
  rw [abs_of_nonneg (integral_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))] at h
  simpa [normLp, lpNorm_norm hu.aestronglyMeasurable, lpNorm_norm hv.aestronglyMeasurable] using h

private theorem l2_dual_bound (hdensity : CompactTestDensity.Stmt) {U : Set (Point d)}
    (hU : IsOpen U) (hn : U.Nonempty) (hb : Bornology.IsBounded U)
    {w : Field d m} (hw : MemLp w 2 (volume.restrict U)) (meanZero : Bool)
    (hmean : meanZero = true → (∫ x in U, w x) = 0) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ F : Field d m, EnergyTest .dirichlet U F → MemLp F 2 (volume.restrict U) →
      (meanZero = true → (∫ x in U, F x) = 0) →
      |∫ x in U, inner ℝ (w x) (F x)| ≤ K * normLp 2 (volume.restrict U) F) :
    normLp 2 (volume.restrict U) w ≤ K := by
  let μ := volume.restrict U
  let N := normLp 2 μ w
  obtain ⟨F, hF, hlim⟩ := hdensity U hU hn hb meanZero w hw hmean
  have hself : (∫ x, inner ℝ (w x) (w x) ∂μ) = N ^ 2 := by
    have hEq : (fun x => inner ℝ (hw.toLp w x) (hw.toLp w x)) =ᵐ[μ]
        (fun x => inner ℝ (w x) (w x)) :=
      hw.coeFn_toLp.mono fun x hx => by simp only [hx]
    rw [← integral_congr_ae hEq, ← L2.inner_def, real_inner_self_eq_norm_sq]
    simp only [N, μ, normLp, exponent_two, Lp.norm_toLp, toReal_eLpNorm]
  have hbound (j : ℕ) : N ^ 2 ≤ K * N + (K + N) * normLp 2 μ (F j - w) := by
    obtain ⟨hFtest, hFmem, hFmean⟩ := hF j
    have hf := h (F j) hFtest hFmem hFmean
    have hdiff := l2_pairing hw (hFmem.sub hw)
    have hsplit : (∫ x, inner ℝ (w x) ((F j - w) x) ∂μ) =
        (∫ x, inner ℝ (w x) (F j x) ∂μ) - (∫ x, inner ℝ (w x) (w x) ∂μ) := by
      simp only [Pi.sub_apply, inner_sub_right]
      exact integral_sub (l2_pairing hw hFmem).1 (l2_pairing hw hw).1
    have htriangle : normLp 2 μ (F j) ≤ normLp 2 μ w + normLp 2 μ (F j - w) := by
      unfold normLp
      rw [exponent_two]
      exact lpNorm_le_lpNorm_add_lpNorm_sub' hw (by norm_num)
    rw [hsplit, hself] at hdiff
    have hterm := (le_abs_self _).trans hf
    have herr := (neg_le_abs _).trans hdiff.2
    have hfactor := mul_le_mul_of_nonneg_left htriangle hK
    change _ ≤ K * N + (K + N) * _
    linarith
  have ht : Tendsto (fun j => K * N + (K + N) * normLp 2 μ (F j - w)) atTop
      (𝓝 (K * N)) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hlim.const_mul (K + N))
  have hsq := ge_of_tendsto ht (Eventually.of_forall hbound)
  by_contra! hNK
  have hp : 0 < N := hK.trans_lt hNK
  nlinarith [mul_pos hp (sub_pos.mpr hNK)]

private theorem potential_product_bound {E F G : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedAddCommGroup G] {μ : Measure (Point d)}
    {u : Point d → E} {v : Point d → F} {φ : Point d → G} {g : Point d → ℝ}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) (hg : AEStronglyMeasurable g μ)
    {P : ℝ} (hP : 0 ≤ P) (hφ : ∀ᵐ x ∂μ, ‖φ x‖ ≤ P)
    (h : ∀ᵐ x ∂μ, ‖g x‖ ≤ ‖φ x‖ * (‖u x‖ * ‖v x‖)) :
    Integrable g μ ∧ |∫ x, g x ∂μ| ≤ P * normLp 2 μ u * normLp 2 μ v := by
  obtain ⟨hint, hbound⟩ := l2_product hu hv
  have hdom : ∀ᵐ x ∂μ, ‖g x‖ ≤ P * (‖u x‖ * ‖v x‖) := by
    filter_upwards [h, hφ] with x hgx hφx
    exact hgx.trans (mul_le_mul_of_nonneg_right hφx (by positivity))
  exact ⟨(hint.const_mul P).mono' hg hdom, by
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ∫ x, P * (‖u x‖ * ‖v x‖) ∂μ := norm_integral_le_of_norm_le (hint.const_mul P) hdom
      _ ≤ P * normLp 2 μ u * normLp 2 μ v := by
        rw [integral_const_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left hbound hP⟩

/-- The ε derivative lands either on the truncated adjoint gradient or on the
cutoff row. The two terms require only L² bounds and a supremum of the potential. -/
private theorem localized_cell_product_bound {D : Set (Point d)} (hD : IsOpen D)
    {a₀ ε P A A' B B' : ℝ} (ha₀ : 0 < a₀) (hε : 0 < ε) (hP : 0 ≤ P)
    (b : Fin d → Field d m) (Φ : Fin d → Fin d → Field d m)
    (hΦ : ∀ j i, TorusSmooth (Φ j i)) (hb : ∀ i, cellDiv (fun j => Φ j i) = b i)
    (hΦbound : ∀ j i x, ‖Φ j i x‖ ≤ P)
    (a : Point d → ℝ) (X : Fin d → Field d m)
    (haS : ContDiffOn ℝ ∞ a D) (hX : ∀ i, ContDiffOn ℝ ∞ (X i) D)
    (haZ : EqOn a 0 (boundaryStrip D a₀))
    (hcompact : ∀ i, HasCompactSupport (D.indicator (fun x => a x • X i x)))
    (ha : LpBound 2 (volume.restrict D) a A)
    (ha' : ∀ j, LpBound 2 (volume.restrict D) (fun x => ε * derivCoord j a x) A')
    (hX₀ : ∀ i, LpBound 2 (volume.restrict D) (X i) B)
    (hX₁ : ∀ j i, LpBound 2 (volume.restrict D) (derivCoord j (X i)) B') :
    Integrable (fun x => ∑ i, inner ℝ (b i (ε⁻¹ • x)) (a x • X i x)) (volume.restrict D) ∧
    |∫ x in D, ∑ i, inner ℝ (b i (ε⁻¹ • x)) (a x • X i x)| ≤
      (d : ℝ) ^ 2 * P * (A' * B + ε * A * B') := by
  simp only [LpBound, exponent_two] at ha ha' hX₀ hX₁
  let μ := volume.restrict D
  let T (j i : Fin d) (x : Point d) := Φ j i (ε⁻¹ • x)
  let S₀ (j i : Fin d) (x : Point d) := inner ℝ (T j i x) ((ε * derivCoord j a x) • X i x)
  let S₁ (j i : Fin d) (x : Point d) := inner ℝ (T j i x) ((ε * a x) • derivCoord j (X i) x)
  have hT : ∀ j i, Continuous (T j i) :=
    fun j i => (hΦ j i).1.continuous.comp (continuous_const_smul _)
  have hTab : ∀ j i, ∀ᵐ x ∂μ, ‖T j i x‖ ≤ P :=
    fun j i => Eventually.of_forall fun x => hΦbound j i (ε⁻¹ • x)
  have hpoint {r : ℝ} {t v : Value m} : ‖inner ℝ t (r • v)‖ ≤ ‖t‖ * (‖r‖ * ‖v‖) := by
    rw [← norm_smul]
    exact norm_inner_le_norm t (r • v)
  have h₀ (j i : Fin d) :
      Integrable (S₀ j i) μ ∧ |∫ x, S₀ j i x ∂μ| ≤ P * A' * B := by
    obtain ⟨hi, hbound⟩ := potential_product_bound (ha' j).1 (hX₀ i).1
      ((hT j i).aestronglyMeasurable.inner
        ((ha' j).1.aestronglyMeasurable.smul (hX₀ i).1.aestronglyMeasurable))
      hP (hTab j i) (Eventually.of_forall fun _ => hpoint)
    refine ⟨hi, hbound.trans ?_⟩
    exact mul_le_mul (mul_le_mul_of_nonneg_left (ha' j).2 hP) (hX₀ i).2
      lpNorm_nonneg (mul_nonneg hP (lpNorm_nonneg.trans (ha' j).2))
  have h₁ (j i : Fin d) :
      Integrable (S₁ j i) μ ∧ |∫ x, S₁ j i x ∂μ| ≤ P * (ε * A) * B' := by
    have he : MemLp (fun x => ε * a x) 2 μ := ha.1.const_smul ε
    obtain ⟨hi, hbound⟩ := potential_product_bound he (hX₁ j i).1
      ((hT j i).aestronglyMeasurable.inner
        (he.aestronglyMeasurable.smul (hX₁ j i).1.aestronglyMeasurable))
      hP (hTab j i) (Eventually.of_forall fun _ => hpoint)
    refine ⟨hi, hbound.trans ?_⟩
    have hεA : normLp 2 μ (fun x => ε * a x) ≤ ε * A := by
      change normLp 2 μ (ε • a) ≤ _
      rw [normLp, lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_of_pos hε]
      exact mul_le_mul_of_nonneg_left ha.2 hε.le
    exact mul_le_mul (mul_le_mul_of_nonneg_left hεA hP) (hX₁ j i).2
      lpNorm_nonneg (mul_nonneg hP (lpNorm_nonneg.trans hεA))
  obtain ⟨hint, hp⟩ := localized_cell_pairing hD ha₀ hε b Φ hΦ hb
    (fun i x => a x • X i x) (fun i =>
      ⟨haS.smul (hX i), hcompact i, fun x hx => by
        change a x • X i x = 0
        rw [haZ hx, Pi.zero_apply, zero_smul]⟩)
  refine ⟨hint, ?_⟩
  rw [hp, neg_mul, abs_neg, ← integral_const_mul]
  have heq : (∫ x, ε * (∑ j, ∑ i,
      inner ℝ (T j i x) (derivCoord j (fun y => a y • X i y) x)) ∂μ) =
      ∫ x, ∑ j, ∑ i, (S₀ j i x + S₁ j i x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    have hder (j i : Fin d) : derivCoord j (fun y => a y • X i y) x =
        derivCoord j a x • X i x + a x • derivCoord j (X i) x := by
      have haD := (haS.contDiffAt (hD.mem_nhds hx)).differentiableAt (by simp)
      have hXD := ((hX i).contDiffAt (hD.mem_nhds hx)).differentiableAt (by simp)
      simp [derivCoord, fderiv_fun_smul haD hXD, add_comm]
    simp only [Finset.mul_sum, hder, inner_add_right, real_inner_smul_right, S₀, S₁,
      mul_add, mul_assoc]
  change |∫ x, ε * (∑ j, ∑ i,
      inner ℝ (T j i x) (derivCoord j (fun y => a y • X i y) x)) ∂μ| ≤ _
  rw [heq, integral_finsetSum (f := fun j x => ∑ i, (S₀ j i x + S₁ j i x)) _
    (fun j _ => integrable_finsetSum (f := fun i x => S₀ j i x + S₁ j i x) _
      (fun i _ => (h₀ j i).1.add (h₁ j i).1))]
  have hsum (j : Fin d) : (∫ x, ∑ i, (S₀ j i x + S₁ j i x) ∂μ) =
      ∑ i, ((∫ x, S₀ j i x ∂μ) + (∫ x, S₁ j i x ∂μ)) := by
    rw [integral_finsetSum (f := fun i x => S₀ j i x + S₁ j i x) _
      (fun i _ => (h₀ j i).1.add (h₁ j i).1)]
    exact Finset.sum_congr rfl fun i _ => integral_add (h₀ j i).1 (h₁ j i).1
  simp_rw [hsum]
  calc
    _ ≤ ∑ j : Fin d, ∑ i : Fin d, (P * A' * B + P * (ε * A) * B') := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      exact (abs_add_le _ _).trans (add_le_add (h₀ j i).2 (h₁ j i).2)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

@[expose] public def cutoffArray (η : Point d → ℝ) (u : Field d m) : FluxField d m :=
  fun x => vec fun i => derivCoord i.1 η x * u x i.2

@[expose] public def cutoffScalar (η : Point d → ℝ) (A : Coeff d m) (u : Field d m)
    (f : Value m) : Field d m :=
  fun x => η x • f - ∑ i, derivCoord i η x • flux A u i x

public theorem gradVec_cutoff {η : Point d → ℝ} {u : Field d m} {x : Point d}
    (hη : DifferentiableAt ℝ η x) (hu : DifferentiableAt ℝ u x) :
    gradVec (fun y => η y • u y) x = η x • gradVec u x + cutoffArray η u x := by
  ext j
  simp only [gradVec, derivCoord, fderiv_fun_smul hη hu, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, cutoffArray]
  rfl

private theorem actOnGradient_cutoff {A : Coeff d m} {η : Point d → ℝ} {u : Field d m}
    {x : Point d} (hη : DifferentiableAt ℝ η x) (hu : DifferentiableAt ℝ u x) :
    actOnGradient A (gradVec (fun y => η y • u y)) x =
      η x • actOnGradient A (gradVec u) x + actOnGradient A (cutoffArray η u) x := by
  ext j
  change (∑ k, ∑ β, A x j.1 k j.2 β * gradVec (fun y => η y • u y) x (k, β)) =
    η x * (∑ k, ∑ β, A x j.1 k j.2 β * gradVec u x (k, β)) +
    ∑ k, ∑ β, A x j.1 k j.2 β * cutoffArray η u x (k, β)
  simp_rw [gradVec_cutoff hη hu, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm (η x)]

private theorem gradientPair_adjoint (A : Coeff d m) (W V : FluxField d m) (x : Point d) :
    gradientPair (adjoint A) V W x = gradientPair A W V x := by
  simp only [gradientPair, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  change (∑ i : Fin d × Fin m, W x i *
      (∑ j : Fin d, ∑ β : Fin m, A x j i.1 β i.2 * V x (j, β))) =
    ∑ i : Fin d × Fin m, V x i * ∑ j : Fin d, ∑ β : Fin m, A x i.1 j i.2 β * W x (j, β)
  simp_rw [← Fintype.sum_prod_type', Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem cutoffArray_pair (η : Point d → ℝ) (A : Coeff d m) (u v : Field d m)
    (x : Point d) :
    inner ℝ (actOnGradient A (gradVec u) x) (cutoffArray η v x) =
      inner ℝ (∑ i, derivCoord i η x • flux A u i x) (v x) := by
  rw [sum_inner]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => ?_
  change (derivCoord i η x * v x α) * flux A u i x α =
    v x α * (derivCoord i η x * flux A u i x α)
  ring

private theorem cutoff_pair_identity (η : Point d → ℝ) (A : Coeff d m)
    (u φ : Field d m) {x : Point d} (hη : DifferentiableAt ℝ η x)
    (hu : DifferentiableAt ℝ u x) (hφ : DifferentiableAt ℝ φ x) :
    gradientPair A (gradVec (fun y => η y • u y)) (gradVec φ) x +
      inner ℝ (∑ i, derivCoord i η x • flux A u i x) (φ x) =
    gradientPair A (gradVec u) (gradVec (fun y => η y • φ y)) x +
      inner ℝ (actOnGradient A (cutoffArray η u) x) (gradVec φ x) := by
  unfold gradientPair
  rw [actOnGradient_cutoff hη hu, gradVec_cutoff hη hφ]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    cutoffArray_pair]
  ring

public theorem smoothNear_smul_constFun {S : Set (Point d)} {η : Point d → ℝ}
    {u : Field d m} (hη : ContDiff ℝ ∞ η) (hu : SmoothNear S u) :
    SmoothNear S (fun x => η x • u x) := by
  obtain ⟨U, hU, hSU, hu⟩ := hu
  exact ⟨U, hU, hSU, hη.contDiffOn.smul hu⟩

private theorem contDiffAt_of_smoothNear {S : Set (Point d)} {u : Field d m}
    (hu : SmoothNear S u) {x : Point d} (hx : x ∈ S) : ContDiffAt ℝ ∞ u x := by
  obtain ⟨U, hU, hSU, hu⟩ := hu
  exact hu.contDiffAt (hU.mem_nhds (hSU hx))

public theorem compactSupport_cutoff {η : Point d → ℝ} (hη : HasCompactSupport η)
    (v : Field d m) : HasCompactSupport (fun x => η x • v x) := by
  apply hη.mono
  intro x hx
  apply Function.mem_support.mpr
  intro hz
  exact hx (by simp [hz])

/-- Green's identity on the true face gives the scalar load ηf − q·Dη,
with q evaluated using the original coefficients. -/
public theorem cutoff_test {Ω : Domain d} {D : Set (Point d)} {n : Point d → Point d}
    (hd : 2 ≤ d) (hclass : InDomainClass Ω D n) (hD : IsOpen D)
    {bc : BoundaryCondition} {p : Point d} {r : ℝ} {A : Coeff d m} {f : Value m}
    {u φ : Field d m} {η : Point d → ℝ}
    (hA : SmoothCoeffNear (closure D) A)
    (hu : SmoothNear (closure D) u) (hφ : SmoothNear (closure D) φ)
    (hη : ContDiff ℝ ∞ η) (hηcompact : HasCompactSupport η)
    (hηsupport : tsupport η ⊆ Metric.ball p r)
    (hop : EqOn (ellipticOp A u) (fun _ => f) (lipCap D p r))
    (hb : HasBoundaryCondition bc (frontier D ∩ Metric.ball p r) n A u 0)
    (hφb : bc = .dirichlet → EqOn φ 0 (frontier D))
    (hG : Integrable (fun x => inner ℝ (actOnGradient A (cutoffArray η u) x) (gradVec φ x))
      (volume.restrict D)) :
    Integrable (gradientPair A (gradVec (fun x => η x • u x)) (gradVec φ)) (volume.restrict D) ∧
    Integrable (fun x => inner ℝ (cutoffScalar η A u f x) (φ x)) (volume.restrict D) ∧
    (∫ x in D, gradientPair A (gradVec (fun y => η y • u y)) (gradVec φ) x) =
      volumeLoad D (cutoffScalar η A u f) (actOnGradient A (cutoffArray η u)) φ := by
  let I := gradientPair A (gradVec (fun x => η x • u x)) (gradVec φ)
  let J := gradientPair A (gradVec u) (gradVec (fun x => η x • φ x))
  let Q := fun x => inner ℝ (∑ i, derivCoord i η x • flux A u i x) (φ x)
  let S := fun x => inner ℝ (η x • f) (φ x)
  let G := fun x => inner ℝ (actOnGradient A (cutoffArray η u) x) (gradVec φ x)
  obtain ⟨hI, _, _, _⟩ := DomainGreen.proof Ω D n hd hclass A _ _ hA
    (smoothNear_smul_constFun hη hu) hφ (Or.inr (Or.inl (compactSupport_cutoff hηcompact u)))
  obtain ⟨hJ, hSpre, _, hGreen⟩ := DomainGreen.proof Ω D n hd hclass A _ _ hA hu
    (smoothNear_smul_constFun hη hφ) (Or.inr (Or.inr (compactSupport_cutoff hηcompact φ)))
  have hEqS : (fun x => inner ℝ (ellipticOp A u x) (η x • φ x)) =ᵐ[volume.restrict D] S := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    change inner ℝ (ellipticOp A u x) (η x • φ x) = inner ℝ (η x • f) (φ x)
    by_cases hs : x ∈ tsupport η
    · rw [hop ⟨hx, hηsupport hs⟩, real_inner_smul_right, real_inner_smul_left]
    · have hz : η x = 0 := Function.notMem_support.mp (fun hx => hs (subset_closure hx))
      simp [hz]
  have hz :
      (∫ x, inner ℝ (conormal A (n x) u x) (η x • φ x) ∂domainSurface D) = 0 := by
    refine integral_eq_zero_of_ae ?_
    have hfr : ∀ᵐ x ∂domainSurface D, x ∈ frontier D :=
      ae_restrict_mem isClosed_frontier.measurableSet
    filter_upwards [hfr] with x hx
    by_cases hs : x ∈ tsupport η
    · cases bc with
      | dirichlet =>
        have hφx : φ x = 0 := hφb rfl hx
        simp [hφx]
      | conormal =>
        have hqx : conormal A (n x) u x = 0 := hb x ⟨hx, hηsupport hs⟩
        simp [hqx]
    · have hz : η x = 0 := Function.notMem_support.mp (fun hx => hs (subset_closure hx))
      simp [hz]
  have hJS : (∫ x in D, J x) = ∫ x in D, S x := by
    change ∫ x in D, J x = _ at hGreen
    rw [hGreen, hz, add_zero, integral_congr_ae hEqS]
  have hS : Integrable S (volume.restrict D) := hSpre.congr hEqS
  have hQ : Q =ᵐ[volume.restrict D] (fun x => J x + G x - I x) := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    have hdiff (v : Field d m) (hv : SmoothNear (closure D) v) : DifferentiableAt ℝ v x :=
      (contDiffAt_of_smoothNear hv (subset_closure hx)).differentiableAt (by simp)
    have he := cutoff_pair_identity η A u φ (hη.differentiable (by simp) x)
      (hdiff u hu) (hdiff φ hφ)
    change I x + Q x = J x + G x at he
    linarith
  have hQint : Integrable Q (volume.restrict D) := ((hJ.add hG).sub hI).congr hQ.symm
  have hP : (fun x => inner ℝ (cutoffScalar η A u f x) (φ x)) = fun x => S x - Q x := by
    funext x
    exact inner_sub_left _ _ _
  refine ⟨hI, hP ▸ hS.sub hQint, ?_⟩
  unfold volumeLoad
  have hQI : (∫ x in D, Q x) =
      (∫ x in D, J x) + (∫ x in D, G x) - (∫ x in D, I x) := by
    rw [integral_congr_ae hQ]
    change (∫ x in D, ((J + G) x - I x)) = _
    rw [integral_sub (hJ.add hG) hI, integral_add' hJ hG]
  rw [hP, integral_sub hS hQint, hQI, hJS]
  change (∫ x in D, I x) = (∫ x in D, S x) - ((∫ x in D, S x) +
    (∫ x in D, G x) - (∫ x in D, I x)) + (∫ x in D, G x)
  ring

public theorem cutoff_compatibility {Ω : Domain d} {D : Set (Point d)}
    {n : Point d → Point d} (hd : 2 ≤ d) (hclass : InDomainClass Ω D n) (hD : IsOpen D)
    {p : Point d} {r : ℝ} {A : Coeff d m} {f : Value m} {u : Field d m} {η : Point d → ℝ}
    (hA : SmoothCoeffNear (closure D) A) (hu : SmoothNear (closure D) u)
    (hη : ContDiff ℝ ∞ η) (hηcompact : HasCompactSupport η)
    (hηsupport : tsupport η ⊆ Metric.ball p r)
    (hop : EqOn (ellipticOp A u) (fun _ => f) (lipCap D p r))
    (hb : HasBoundaryCondition .conormal (frontier D ∩ Metric.ball p r) n A u 0)
    (hP : Integrable (cutoffScalar η A u f) (volume.restrict D)) :
    (∫ x in D, cutoffScalar η A u f x) = 0 := by
  apply integral_eq_zero_of_forall_integral_inner_eq_zero ℝ _ hP
  intro c
  have hg : gradVec (fun _ : Point d => c) = 0 := by
    funext x
    ext i
    simp [gradVec, derivCoord, vec]
  have h := (cutoff_test hd hclass hD hA hu
    (⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩ :
      SmoothNear (closure D) (fun _ => c)) hη hηcompact hηsupport hop hb
    (fun h => by cases h) (by simp [hg])).2.2
  simpa [volumeLoad, hg, gradientPair, real_inner_comm c] using h.symm

private theorem adjoint_smooth {D : Set (Point d)} {A : Coeff d m}
    (hA : SmoothCoeffNear (closure D) A) : SmoothCoeffNear (closure D) (adjoint A) :=
  fun i j α β => hA j i β α

private theorem adjoint_scaled_bound {D : Set (Point d)} {M : ℝ} {A : Coeff d m}
    (hA : ScaledCoeffBound 0 1 D M A) : ScaledCoeffBound 0 1 D M (adjoint A) :=
  fun i j α β => hA j i β α

/-- Testing the primal and adjoint equations against each other's representatives.
The same scalar term occurs in both problems, while the product flux is transposed
against the corresponding adjoint gradient. -/
public theorem comparison_pairing (htest : EnergyTestVolume.Stmt)
    {Ω : Domain d} {D : Set (Point d)} {n : Point d → Point d}
    (hd : 2 ≤ d) (hclass : InDomainClass Ω D n)
    {bc : BoundaryCondition} {p : Point d} (hp : p ∈ closure D)
    (hpD : bc = .dirichlet → p ∈ frontier D)
    {A H : Coeff d m} {M M₀ : ℝ}
    (hA : SmoothCoeffNear (closure D) A) (hAb : ScaledCoeffBound 0 1 D M A)
    (hH : SmoothCoeffNear (closure D) H) (hHb : ScaledCoeffBound 0 1 D M₀ H)
    {P F u v ψ ψ₀ : Field d m} {X W V : FluxField d m}
    (hP : SmoothNear (closure D) P) (hP0 : EqOn P 0 (D \ Metric.ball p 1))
    (hPc : bc = .conormal → (∫ x in D, P x) = 0)
    (hF : SmoothNear (closure D) F) (hF0 : EqOn F 0 (D \ Metric.ball p 1))
    (hFc : bc = .conormal → (∫ x in D, F x) = 0)
    (hXm : MemLp (actOnGradient A X) 2 (volume.restrict D))
    (hX₀m : MemLp (actOnGradient H X) 2 (volume.restrict D))
    (hu : EnergyEquation bc D A (volumeLoad D P (actOnGradient A X)) W)
    (hv : EnergyEquation bc D H (volumeLoad D P (actOnGradient H X)) V)
    (huR : LocalEnergyRepresentative bc D u W) (hvR : LocalEnergyRepresentative bc D v V)
    (hψ : LipEnergy bc D (adjoint A) F 0 ψ) (hψ₀ : LipEnergy bc D (adjoint H) F 0 ψ₀) :
    (∫ x in D, inner ℝ (u x - v x) (F x)) =
      (∫ x in D, inner ℝ (P x) (ψ x - ψ₀ x)) +
      ∫ x in D, inner ℝ (X x)
        (actOnGradient (adjoint A) (gradVec ψ) x - actOnGradient (adjoint H) (gradVec ψ₀) x) := by
  obtain ⟨_, hPψ, hXψ, eP⟩ := htest Ω D n hd hclass bc p 1 M A hp hpD one_pos hA hAb
    P ψ (actOnGradient A X) W (gradVec ψ) hP hP0 hPc hXm hu hψ.2.2.2.1 hψ.2.1
  obtain ⟨_, hPψ₀, hXψ₀, eP₀⟩ := htest Ω D n hd hclass bc p 1 M₀ H hp hpD one_pos hH hHb
    P ψ₀ (actOnGradient H X) V (gradVec ψ₀) hP hP0 hPc hX₀m hv hψ₀.2.2.2.1 hψ₀.2.1
  obtain ⟨_, hFu, _, eF⟩ := htest Ω D n hd hclass bc p 1 M (adjoint A) hp hpD one_pos
    (adjoint_smooth hA) (adjoint_scaled_bound hAb) F u 0 (gradVec ψ) W
    hF hF0 hFc MemLp.zero hψ.2.2.2 hu.1 huR
  obtain ⟨_, hFv, _, eF₀⟩ := htest Ω D n hd hclass bc p 1 M₀ (adjoint H) hp hpD one_pos
    (adjoint_smooth hH) (adjoint_scaled_bound hHb) F v 0 (gradVec ψ₀) V
    hF hF0 hFc MemLp.zero hψ₀.2.2.2 hv.1 hvR
  simp only [gradientPair_adjoint, Pi.zero_apply, inner_zero_left, integral_zero, add_zero] at eF eF₀
  have hc (B : Coeff d m) (Z : FluxField d m) (x : Point d) :
      inner ℝ (X x) (actOnGradient (adjoint B) Z x) =
        inner ℝ (actOnGradient B X x) (Z x) := by
    rw [real_inner_comm]
    exact gradientPair_adjoint B X Z x
  have huF : (fun x => inner ℝ (u x) (F x)) = fun x => inner ℝ (F x) (u x) :=
    funext fun x => real_inner_comm _ _
  have hvF : (fun x => inner ℝ (v x) (F x)) = fun x => inner ℝ (F x) (v x) :=
    funext fun x => real_inner_comm _ _
  simp_rw [inner_sub_left, inner_sub_right, hc]
  change (∫ x in D, (fun y => inner ℝ (u y) (F y)) x -
    (fun y => inner ℝ (v y) (F y)) x) = _
  rw [huF, hvF]
  rw [integral_sub hFu hFv, integral_sub hPψ hPψ₀, integral_sub hXψ hXψ₀,
    ← eF, ← eF₀, eP, eP₀]
  ring

public theorem lpBound_of_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {μ : Measure (Point d)} {f : Point d → E} {g : Point d → F} {C : ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : LpBound 2 μ g C)
    (hle : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) : LpBound 2 μ f C := by
  have hb := eLpNorm_mono_ae (p := exponent 2) hf hle
  exact ⟨memLp_iff.mpr (hb.trans_lt hg.1.eLpNorm_lt_top),
    (ENNReal.toReal_mono hg.1.eLpNorm_ne_top hb).trans hg.2⟩

/-- Estimate the leading defect in the adjoint flux, column by column. -/
private theorem cutoff_cellFlux_bound {D : Set (Point d)} (hD : IsOpen D)
    {a₀ ε P A₀ A₁ B₀ B₁ : ℝ} (ha₀ : 0 < a₀) (hε : 0 < ε) (hP : 0 ≤ P)
    {A : Coeff d m} {H : Tensor d m} {χ : Corrector d m} {Φ : FluxPotential d m}
    (hΦ : HasFluxPotential A H χ Φ) (hΦbound : ∀ j i k β x, ‖Φ j i k β x‖ ≤ P)
    {ζ : Point d → ℝ} {V X : FluxField d m}
    (hZ : EqOn ζ 0 (boundaryStrip D a₀))
    (haS : ContDiffOn ℝ ∞ (fun x => ζ x • V x) D)
    (hX : ∀ i, ContDiffOn ℝ ∞ (fluxRow X i) D)
    (hcompact : ∀ i, HasCompactSupport (D.indicator (fluxRow X i)))
    (ha : LpBound 2 (volume.restrict D) (fun x => ζ x • V x) A₀)
    (ha' : LpBound 2 (volume.restrict D) (fun x => ε • fderiv ℝ (fun y => ζ y • V y) x) A₁)
    (hX₀ : ∀ i, LpBound 2 (volume.restrict D) (fluxRow X i) B₀)
    (hX₁ : ∀ j i, LpBound 2 (volume.restrict D) (derivCoord j (fluxRow X i)) B₁) :
    Integrable (fun x => inner ℝ (lipCellFlux A H χ ε ζ V x) (X x)) (volume.restrict D) ∧
    |∫ x in D, inner ℝ (lipCellFlux A H χ ε ζ V x) (X x)| ≤
      (d * m : ℕ) * ((d : ℝ) ^ 2 * P * (A₁ * B₀ + ε * A₀ * B₁)) := by
  let μ := volume.restrict D
  let a := fun x => ζ x • V x
  let π (kβ : Fin d × Fin m) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d × Fin m => ℝ) kβ
  let g (kβ : Fin d × Fin m) (x : Point d) := ∑ i,
    inner ℝ (fluxDefect A H χ i kβ.1 kβ.2 (ε⁻¹ • x)) (a x kβ • fluxRow X i x)
  have haCoord (kβ : Fin d × Fin m) : ContDiffOn ℝ ∞ (fun x => a x kβ) D :=
    (π kβ).contDiff.comp_contDiffOn haS
  have haBound (kβ : Fin d × Fin m) : LpBound 2 μ (fun x => a x kβ) A₀ :=
    lpBound_of_le ((haCoord kβ).continuousOn.aestronglyMeasurable hD.measurableSet) ha
      (Eventually.of_forall fun x => PiLp.norm_apply_le (a x) kβ)
  have haDeriv (kβ : Fin d × Fin m) (j : Fin d) :
      LpBound 2 μ (fun x => ε * derivCoord j (fun y => a y kβ) x) A₁ := by
    have hcoord : ContDiffOn ℝ ∞ (fderiv ℝ (fun y => a y kβ)) D :=
      (haCoord kβ).fderiv_of_isOpen hD (by simp)
    have hm : ContinuousOn (fun x => ε * derivCoord j (fun y => a y kβ) x) D :=
      continuousOn_const.mul (hcoord.clm_apply contDiffOn_const).continuousOn
    have hmeas := hm.aestronglyMeasurable (μ := volume) hD.measurableSet
    refine lpBound_of_le hmeas ha' ?_
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    have hd := ((haS.contDiffAt (hD.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have hder := ((π kβ).hasFDerivAt.comp x hd).fderiv
    change ‖ε * fderiv ℝ (π kβ ∘ a) x (basis j)‖ ≤ ‖ε • fderiv ℝ a x‖
    rw [hder]
    calc
      _ = ‖((ε • fderiv ℝ a x) (basis j)) kβ‖ := rfl
      _ ≤ ‖(ε • fderiv ℝ a x) (basis j)‖ := PiLp.norm_apply_le _ _
      _ ≤ _ := by simpa [basis] using (ε • fderiv ℝ a x).le_opNorm (basis j)
  have hcolumn (kβ : Fin d × Fin m) := localized_cell_product_bound hD ha₀ hε hP
    (fun i => fluxDefect A H χ i kβ.1 kβ.2) (fun j i => Φ j i kβ.1 kβ.2)
    (fun j i => ⟨(hΦ.1 j i kβ.1 kβ.2).1, (hΦ.1 j i kβ.1 kβ.2).2.1⟩)
    (fun i => funext fun x => (hΦ.2 i kβ.1 kβ.2 x).symm)
    (fun j i => hΦbound j i kβ.1 kβ.2) (fun x => a x kβ) (fluxRow X)
    (haCoord kβ) hX (fun x hx => by simp [a, hZ hx])
    (fun i => (hcompact i).mono fun x hx => by
      by_cases hxd : x ∈ D
      · rw [Function.mem_support, indicator_of_mem hxd] at hx ⊢
        exact fun hz => hx (by simp [hz])
      · exact (hx (indicator_of_notMem hxd _)).elim)
    (haBound kβ) (haDeriv kβ) hX₀ hX₁
  have hEq : (fun x => inner ℝ (lipCellFlux A H χ ε ζ V x) (X x)) =
      fun x => ∑ kβ, g kβ x := by
    funext x
    rw [PiLp.inner_apply]
    change (∑ iα, X x iα * (ζ x * ∑ k, ∑ β,
      V x (k, β) * fluxDefect A H χ iα.1 k β (ε⁻¹ • x) iα.2)) = _
    have hk (iα : Fin d × Fin m) : (∑ k, ∑ β,
        V x (k, β) * fluxDefect A H χ iα.1 k β (ε⁻¹ • x) iα.2) =
        ∑ kβ : Fin d × Fin m, V x kβ * fluxDefect A H χ iα.1 kβ.1 kβ.2 (ε⁻¹ • x) iα.2 :=
      (Fintype.sum_prod_type' _).symm
    simp only [hk, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun kβ _ => ?_
    simp only [g, PiLp.inner_apply]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => by
      change _ = (ζ x * V x kβ * X x (i, α)) * fluxDefect A H χ i kβ.1 kβ.2 (ε⁻¹ • x) α
      ring
  rw [hEq]
  refine ⟨integrable_finsetSum (f := g) _ (fun kβ _ => (hcolumn kβ).1), ?_⟩
  rw [integral_finsetSum (f := g) _ (fun kβ _ => (hcolumn kβ).1)]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by
    simpa [Fintype.card_prod, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun kβ _ => (hcolumn kβ).2))

public theorem lpBound_restrict {E : Type*} [NormedAddCommGroup E]
    {U D : Set (Point d)} {f : Point d → E} {B : ℝ}
    (hUD : U ⊆ D) (h : LpBound 2 (volume.restrict D) f B) :
    LpBound 2 (volume.restrict U) f B := by
  have hμ : volume.restrict U ≤ volume.restrict D := Measure.restrict_mono_set _ hUD
  have hb := eLpNorm_mono_measure (p := exponent 2) f hμ
  exact ⟨h.1.mono_measure hμ, (ENNReal.toReal_mono h.1.eLpNorm_ne_top hb).trans h.2⟩

private theorem scalar_error {D : Set (Point d)} (hD : IsOpen D) {p : Point d}
    {P φ ψ : Field d m} {c : Value m} {B K : ℝ}
    (hP : LpBound 2 (volume.restrict D) P B) (hPint : Integrable P (volume.restrict D))
    (hP0 : EqOn P 0 (D \ Metric.ball p 1))
    (hc : c = 0 ∨ (∫ x in D, P x) = 0)
    (hφψ : LpBound 2 (volume.restrict (lipCap D p 1)) (fun x => φ x - ψ x - c) K) :
    |∫ x in D, inner ℝ (P x) (φ x - ψ x)| ≤ B * K := by
  let U := lipCap D p 1
  have hPcap := lpBound_restrict (U := U) inter_subset_left hP
  have hi := l2_pairing (by simpa only [exponent_two] using hPcap.1)
    (by simpa only [exponent_two] using hφψ.1)
  have hInt : Integrable (fun x => inner ℝ (P x) (φ x - ψ x - c)) (volume.restrict D) := by
    have hU : MeasurableSet U := (hD.inter Metric.isOpen_ball).measurableSet
    have hi' := (integrable_indicator_iff (μ := volume.restrict D) hU).mpr
      (show IntegrableOn (fun x => inner ℝ (P x) (φ x - ψ x - c)) U (volume.restrict D) from
        by simpa only [IntegrableOn, Measure.restrict_restrict hU,
          inter_eq_left.mpr (show U ⊆ D from inter_subset_left)] using hi.1)
    apply hi'.congr
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    by_cases hxU : x ∈ U
    · exact indicator_of_mem hxU _
    · rw [indicator_of_notMem hxU,
        show P x = 0 from hP0 ⟨hx, fun hxB => hxU ⟨hx, hxB⟩⟩, inner_zero_left]
  have hConst : (∫ x in D, inner ℝ (P x) c) = 0 := by
    have hsym (x : Point d) : inner ℝ (P x) c = inner ℝ c (P x) := real_inner_comm _ _
    simp_rw [hsym]
    rw [integral_inner hPint]
    rcases hc with rfl | hc
    · exact inner_zero_left _
    · rw [hc, inner_zero_right]
  have hSplit : (∫ x in D, inner ℝ (P x) (φ x - ψ x)) =
      ∫ x in D, inner ℝ (P x) (φ x - ψ x - c) := by
    calc
      _ = ∫ x in D, (inner ℝ (P x) (φ x - ψ x - c) + inner ℝ (P x) c) := by
        simp_rw [inner_sub_right, sub_add_cancel]
      _ = _ := by rw [integral_add hInt (hPint.inner_const c), hConst, add_zero]
  rw [hSplit, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet inter_subset_left
    (fun x hx => by rw [show P x = 0 from hP0 ⟨hx.1, fun hb => hx.2 ⟨hx.1, hb⟩⟩, inner_zero_left])]
  exact hi.2.trans (mul_le_mul hPcap.2 hφψ.2 lpNorm_nonneg (lpNorm_nonneg.trans hPcap.2))

public theorem solve_volume_comparison (hload : LocalizedVolumeLoad.Stmt)
    (hsmooth : SmoothEnergySolution.Stmt)
    {Ω : Domain d} {D : Set (Point d)} {n : Point d → Point d}
    (hd : 2 ≤ d) (hclass : InDomainClass Ω D n) (hD : IsOpen D)
    {bc : BoundaryCondition} {p : Point d} (hp : p ∈ closure D)
    (hpD : bc = .dirichlet → p ∈ frontier D)
    {H : Coeff d m} {ell M : ℝ} (hell : Elliptic ell H)
    (hH : SmoothCoeffNear (closure D) H) (hHb : ScaledCoeffBound 0 1 D M H)
    (P : Field d m) (G : FluxField d m)
    (hP : SmoothNear (closure D) P) (hP0 : EqOn P 0 (D \ Metric.ball p 1))
    (hPc : bc = .conormal → (∫ x in D, P x) = 0)
    (hG : SmoothNear (closure D) G) (hGm : MemLp G 2 (volume.restrict D)) :
    ∃ v : Field d m, ∃ W : FluxField d m,
      SmoothNear (closure D) v ∧ LocalEnergyRepresentative bc D v W ∧
      EnergyEquation bc D H (volumeLoad D P G) W ∧
      EqOn (ellipticOp H v) (fun x => P x - fluxDiv G x) D ∧
      HasBoundaryCondition bc (frontier D) n H v
        (match bc with | .dirichlet => 0 | .conormal => normalFlux n G) := by
  obtain ⟨L, hL, hb⟩ := hload hd
  obtain ⟨_, _, hℓ⟩ := hb Ω D n hclass bc p 1 hp hpD one_pos P G hP hP0 hPc hGm
  obtain ⟨W, hW, _, _⟩ := EnergySolve.proof D bc H ell M _
    hD hell (add_nonneg (mul_nonneg (mul_nonneg hL.le one_pos.le) lpNorm_nonneg) lpNorm_nonneg)
    hH hHb _ hℓ
  obtain ⟨v, hv, hvR, _, hop, hbc, _⟩ :=
    hsmooth Ω D n hd hclass bc p 1 ell H P G W hp hpD one_pos hell hH hP hP0 hG hPc hW
  refine ⟨v, W, hv, hvR, hW, hop, ?_⟩
  cases bc <;> exact hbc

public theorem near_compact_Lp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set (Point d)} (hD : IsOpen D) {w : Point d → E}
    (hw : SmoothNear (closure D) w) (hc : HasCompactSupport w) (p : ℝ≥0∞) :
    MemLp w p (volume.restrict D) := by
  let K := tsupport w
  have hm : MeasurableSet K := isClosed_closure.measurableSet
  obtain ⟨U, _, hDU, hu⟩ := hw
  obtain ⟨B, hB⟩ := (hc.inter_left isClosed_closure).exists_bound_of_continuousOn
    (hu.continuousOn.mono ((inter_subset_left : closure D ∩ K ⊆ closure D).trans hDU))
  let : IsFiniteMeasure (volume.restrict (K ∩ D)) :=
    isFiniteMeasure_restrict.mpr ((measure_mono inter_subset_left).trans_lt hc.measure_lt_top).ne
  have hkont : ContinuousOn w (K ∩ D) := hu.continuousOn.mono fun _ hx => hDU (subset_closure hx.2)
  have hlp : MemLp w p (volume.restrict (K ∩ D)) := (memLp_const B).mono'
    (hkont.aestronglyMeasurable (hm.inter hD.measurableSet))
    (ae_restrict_of_forall_mem (hm.inter hD.measurableSet)
      fun x hx => hB x ⟨subset_closure hx.2, hx.1⟩)
  have hi := (memLp_indicator_iff_restrict (μ := volume.restrict D) hm).mpr
    (show MemLp w p ((volume.restrict D).restrict K) from
      by rwa [Measure.restrict_restrict hm])
  have heq : K.indicator w = w := by
    funext x
    by_cases hx : x ∈ K
    · exact indicator_of_mem hx _
    · exact (indicator_of_notMem hx _).trans
        (Function.notMem_support.mp (fun hy => hx (subset_closure hy))).symm
  rwa [heq] at hi

public theorem smooth_localized {D : Set (Point d)} {p : Point d}
    {u : Field d m} (hu : SmoothNear (closure (lipCap D p 2)) u)
    {η : Point d → ℝ} (hη : ContDiff ℝ ∞ η) (hs : tsupport η ⊆ Metric.ball p 2) :
    SmoothNear (closure D) (fun x => η x • u x) := by
  obtain ⟨U, hU, hsub, hu⟩ := hu
  let V := (tsupport η)ᶜ
  have hV : IsOpen V := isClosed_closure.isOpen_compl
  have hUV : closure D ⊆ U ∪ V := by
    intro x hx
    by_cases hxV : x ∈ V
    · exact Or.inr hxV
    · apply Or.inl
      apply hsub
      apply mem_closure_iff.mpr
      intro O hO hxO
      obtain ⟨y, hy, hyD⟩ := mem_closure_iff.mp hx (O ∩ Metric.ball p 2)
        (hO.inter Metric.isOpen_ball) ⟨hxO, hs (not_not.mp hxV)⟩
      exact ⟨y, hy.1, hyD, hy.2⟩
  have hz : EqOn (fun x => η x • u x) 0 V := by
    intro x hx
    have he := Function.notMem_support.mp (fun h => hx (subset_closure h))
    simp [he]
  exact ⟨U ∪ V, hU.union hV, hUV, (hη.contDiffOn.smul hu).union_of_isOpen
    (contDiffOn_const.congr hz) hU hV⟩

public theorem l2_comparison_center (hdensity : CompactTestDensity.Stmt)
    {bc : BoundaryCondition} {U : Set (Point d)} (hU : IsOpen U)
    (hne : U.Nonempty) (hb : Bornology.IsBounded U)
    {w : Field d m} (hw : MemLp w 2 (volume.restrict U)) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ F : Field d m, EnergyTest .dirichlet U F → MemLp F 2 (volume.restrict U) →
      (bc = .conormal → (∫ x in U, F x) = 0) →
      |∫ x in U, inner ℝ (w x) (F x)| ≤ K * normLp 2 (volume.restrict U) F) :
    ∃ c : Value m, (bc = .dirichlet → c = 0) ∧
      LpBound 2 (volume.restrict U) (fun x => w x - c) K := by
  let μ := volume.restrict U
  cases bc with
  | dirichlet =>
    refine ⟨0, fun _ => rfl, ?_⟩
    simpa only [sub_zero] using (show LpBound 2 μ w K from
      ⟨by simpa only [exponent_two] using hw, l2_dual_bound hdensity hU hne hb hw false
        (fun h => by cases h) hK (fun F hFt hFm _ => h F hFt hFm (fun h => by cases h))⟩)
  | conormal =>
    let c := volumeMean U w
    let w' := fun x => w x - c
    have hf : volume U ≠ (∞ : ℝ≥0∞) := (hb.measure_lt_top (μ := volume)).ne
    let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hf
    have hpos : 0 < (volume U).toReal := ENNReal.toReal_pos (hU.measure_pos volume hne).ne' hf
    have hw' : MemLp w' 2 μ := hw.sub (memLp_const c)
    have hmean : (∫ x, w' x ∂μ) = 0 := by
      unfold w'
      rw [integral_sub (hw.integrable (by norm_num)) (integrable_const c), integral_const]
      rw [Measure.real, Measure.restrict_apply_univ]
      change (∫ x in U, w x) - (volume U).toReal • ((volume U).toReal⁻¹ • (∫ x in U, w x)) = 0
      rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, sub_self]
    refine ⟨c, (fun h => by cases h), ⟨by simpa only [exponent_two] using hw', ?_⟩⟩
    apply l2_dual_bound hdensity hU hne hb hw' true (fun _ => hmean) hK
    intro F hFt hFm hFmean
    have hFzero := hFmean rfl
    have hFint := hFm.integrable (by norm_num)
    have heq : (∫ x, inner ℝ (w' x) (F x) ∂μ) = ∫ x, inner ℝ (w x) (F x) ∂μ := by
      simp only [w', inner_sub_left]
      rw [integral_sub (l2_pairing hw hFm).1 (hFint.const_inner c),
        integral_inner hFint, hFzero, inner_zero_right, sub_zero]
    rw [heq]
    exact h F hFt hFm (fun _ => hFzero)

public theorem cutoff_dual_estimate {D : Set (Point d)} (hD : IsOpen D)
    {p : Point d} {ε κ PΦ B C N : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hκ : 0 < κ) (hPΦ : 0 ≤ PΦ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hN : 0 ≤ N)
    {A : Coeff d m} {H : Tensor d m} {χ : Corrector d m} {Φ : FluxPotential d m}
    (hΦ : HasFluxPotential A H χ Φ) (hΦB : ∀ j i k β x, ‖Φ j i k β x‖ ≤ PΦ)
    {X V R : FluxField d m} {P ψ ψ₀ : Field d m} {ζ : Point d → ℝ} {c : Value m}
    (hP : LpBound 2 (volume.restrict D) P B) (hPint : Integrable P (volume.restrict D))
    (hP0 : EqOn P 0 (D \ Metric.ball p 1)) (hc : c = 0 ∨ (∫ x in D, P x) = 0)
    (hvalue : LpBound 2 (volume.restrict (lipCap D p 1)) (fun x => ψ x - ψ₀ x - c)
      (C * Real.sqrt ε * N))
    (hZ : EqOn ζ 0 (boundaryStrip D (κ * ε)))
    (hZB : ∀ x ∈ D, 0 ≤ ζ x ∧ ζ x ≤ 1)
    (haS : ContDiffOn ℝ ∞ (fun x => ζ x • V x) D)
    (hV : LpBound 2 (volume.restrict D) V (C * N))
    (ha' : LpBound 2 (volume.restrict D)
      (fun x => ε • fderiv ℝ (fun y => ζ y • V y) x) (C * Real.sqrt ε * N))
    (hR : LpBound 2 (volume.restrict D) R (C * Real.sqrt ε * N))
    (hX : LpBound 2 (volume.restrict D) X B)
    (hrow : ∀ i, ContDiffOn ℝ ∞ (fluxRow X i) D)
    (hcompact : ∀ i, HasCompactSupport (D.indicator (fluxRow X i)))
    (hrow₀ : ∀ i, LpBound 2 (volume.restrict D) (fluxRow X i) B)
    (hrow₁ : ∀ j i, LpBound 2 (volume.restrict D) (derivCoord j (fluxRow X i)) B) :
    |(∫ x in D, inner ℝ (P x) (ψ x - ψ₀ x)) +
      ∫ x in D, inner ℝ (X x) (R x + lipCellFlux A H χ ε ζ V x)| ≤
      (2 + 2 * (d * m : ℕ) * (d : ℝ) ^ 2 * PΦ) * C * Real.sqrt ε * B * N := by
  let μ := volume.restrict D
  have ha : LpBound 2 μ (fun x => ζ x • V x) (C * N) :=
    lpBound_of_le (haS.continuousOn.aestronglyMeasurable hD.measurableSet) hV (by
      filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hZB x hx).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hZB x hx).2)
  have hlead := cutoff_cellFlux_bound hD (mul_pos hκ hε) hε hPΦ hΦ hΦB hZ haS hrow
    hcompact ha ha' hrow₀ hrow₁
  have hls (x : Point d) : inner ℝ (X x) (lipCellFlux A H χ ε ζ V x) =
      inner ℝ (lipCellFlux A H χ ε ζ V x) (X x) := real_inner_comm _ _
  have hr := l2_pairing (by simpa only [exponent_two] using hX.1)
    (by simpa only [exponent_two] using hR.1)
  have hrb := hr.2.trans (mul_le_mul hX.2 hR.2 lpNorm_nonneg hB)
  have hps := scalar_error hD hP hPint hP0 hc hvalue
  have hsmall : ε ≤ Real.sqrt ε := by
    nlinarith [Real.sq_sqrt hε.le, Real.sqrt_nonneg ε]
  have henergy : ε * (C * N) * B ≤ C * Real.sqrt ε * N * B := by
    calc
      _ ≤ Real.sqrt ε * (C * N) * B :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsmall (by positivity)) hB
      _ = _ := by ring
  have hlead' := hlead.2.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add_right henergy _)
      (by positivity : 0 ≤ (d : ℝ) ^ 2 * PΦ)) (Nat.cast_nonneg (d * m)))
  simp_rw [inner_add_right, hls]
  rw [integral_add hr.1 hlead.1]
  calc
    _ ≤ |∫ x in D, inner ℝ (P x) (ψ x - ψ₀ x)| +
        (|∫ x in D, inner ℝ (X x) (R x)| +
          |∫ x in D, inner ℝ (lipCellFlux A H χ ε ζ V x) (X x)|) :=
      (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
    _ ≤ B * (C * Real.sqrt ε * N) + (B * (C * Real.sqrt ε * N) +
        (d * m : ℕ) * ((d : ℝ) ^ 2 * PΦ) *
          ((C * Real.sqrt ε * N) * B + (C * Real.sqrt ε * N) * B)) :=
      add_le_add hps (add_le_add hrb (by simpa only [mul_assoc] using hlead'))
    _ = _ := by ring

public theorem memLp_dilation_back {E : Type*} [NormedAddCommGroup E]
    {U : Set (Point d)} (hU : MeasurableSet U) {s : ℝ} (hs : 0 < s)
    {u : Point d → E}
    (hu : MemLp (u ∘ fun x => s • x) 2 (volume.restrict ((fun x : Point d => s • x) ⁻¹' U))) :
    MemLp u 2 (volume.restrict U) := by
  let e : Point d ≃ₜ Point d := Homeomorph.smulOfNeZero s hs.ne'
  have hs' : 0 < s⁻¹ := inv_pos.mpr hs
  have hmap : Measure.map e.symm (volume.restrict U) =
      ENNReal.ofReal (((s⁻¹) ^ d)⁻¹) • volume.restrict (e ⁻¹' U) := by
    have he : e.symm ⁻¹' (e ⁻¹' U) = U := by
      ext x
      simp
    rw [← he, ← Measure.restrict_map e.symm.continuous.measurable
      (e.continuous.measurable hU), he]
    change (Measure.map (fun x : Point d => s⁻¹ • x) volume).restrict _ = _
    rw [Measure.map_addHaar_smul volume hs'.ne', finrank_euclideanSpace_fin, abs_of_pos (by positivity),
      Measure.restrict_smul]
  have hm := hu.smul_measure (c := ENNReal.ofReal (((s⁻¹) ^ d)⁻¹)) ENNReal.ofReal_ne_top
  change MemLp (u ∘ e) 2 (ENNReal.ofReal (((s⁻¹) ^ d)⁻¹) • volume.restrict (e ⁻¹' U)) at hm
  rw [← hmap] at hm
  have h := (e.symm.toMeasurableEquiv.measurableEmbedding.memLp_map_measure_iff).mp hm
  have heq : (u ∘ e) ∘ e.symm = u := by funext x; simp
  exact heq ▸ h

private theorem halfSpace_unbounded {ν : Point d} (hν : ‖ν‖ = 1) (a : ℝ) :
    ¬ Bornology.IsBounded (halfSpace ν a) := by
  intro hb
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball (0 : Point d)).mp hb
  let t := -(|a| + |R| + 1)
  have ht : t < a := by dsimp [t]; linarith [neg_abs_le a, abs_nonneg R]
  have hmem : t • ν ∈ halfSpace ν a := by
    change inner ℝ (t • ν) ν < a
    simpa [real_inner_smul_left, real_inner_self_eq_norm_sq, hν] using ht
  have hn := Metric.mem_ball.mp (hR hmem)
  simp only [dist_zero_right, norm_smul, Real.norm_eq_abs, hν, mul_one] at hn
  linarith [le_abs_self R, neg_le_abs t, abs_nonneg a]

public theorem domainClass_preimage_smul {Ω : Domain d} {D : Set (Point d)}
    {n : Point d → Point d} (hd : 2 ≤ d) (hD : InDomainClass Ω D n)
    {r : ℝ} (hr : LipRadius D r) :
    InDomainClass Ω ((fun x : Point d => (r / 2) • x) ⁻¹' D) (n ∘ fun x => (r / 2) • x) := by
  let s := r / 2
  have hs : 0 < s := half_pos hr.1
  let e : Point d ≃ₜ Point d := Homeomorph.smulOfNeZero s hs.ne'
  by_cases hle : s ≤ 1
  · have h := (DomainClassBasic.proof Ω D n hd hD).2.2.2.2.2 s⁻¹ 0
      ((one_le_inv₀ hs).mpr hle)
    have he : (fun x : Point d => s⁻¹ • x) '' D = e ⁻¹' D := congrFun e.image_symm D
    change InDomainClass Ω (e ⁻¹' D) (fun x => n (s • x))
    simpa only [add_zero, sub_zero, inv_inv, he, Function.comp_def] using h
  rcases hr.2 with hsmall | hFull | ⟨ν, a, hν, hflat⟩
  · exact (hle (by dsimp [s]; linarith)).elim
  · exact Or.inr (Or.inr (by simp [hFull]))
  rcases hD with ⟨l, hl, z, hz, _⟩ | ⟨ν₀, hν₀, a₀, hEq, hn⟩ | hFull
  · have hb : Bornology.IsBounded D := by
      obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball (0 : Point d)).mp Ω.bounded
      rw [hz, Metric.isBounded_iff_subset_ball z]
      refine ⟨l * R, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have hpos : 0 < l := zero_lt_one.trans_le hl
      simpa [Metric.mem_ball, dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hpos] using
        mul_lt_mul_of_pos_left (Metric.mem_ball.mp (hR hx)) hpos
    exact (halfSpace_unbounded hν a (hflat ▸ hb)).elim
  · refine Or.inr (Or.inl ⟨ν₀, hν₀, a₀ / s, ?_, ?_⟩)
    · ext x
      change (e x ∈ D) ↔ inner ℝ x ν₀ < a₀ / s
      rw [hEq]
      change (inner ℝ (s • x) ν₀ < a₀) ↔ _
      rw [real_inner_smul_left, lt_div_iff₀ hs, mul_comm s]
    · intro x hx
      change x ∈ frontier (e ⁻¹' D) at hx
      rw [← e.preimage_frontier] at hx
      exact hn hx
  · exact Or.inr (Or.inr (by simp [hFull]))

end BoundaryLayers.LipComparison
