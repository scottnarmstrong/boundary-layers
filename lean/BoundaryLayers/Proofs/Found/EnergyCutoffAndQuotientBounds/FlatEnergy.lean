/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.FlatRegularity
public import BoundaryLayers.Statements.Found.Density
import all BoundaryLayers.Proofs.Found.EnergyCutoffAndQuotientBounds.FlatDifference
import all BoundaryLayers.Proofs.Found.EnergyCutoffAndQuotientBounds.TangentialQuotients
import all BoundaryLayers.Proofs.Found.EnergyCutoffAndQuotientBounds.Riesz
import BoundaryLayers.Proofs.Found.FlatWeakTestApproximation.FlatTests
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! The energy estimate for tangential quotients. SZ16 L956–962 and PROOF §1.3. -/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

namespace BoundaryLayers

variable {q d m : ℕ}

private theorem flat_open (q : ℕ) (flat : Bool) : IsOpen (flatRegion q flat) := by
  cases flat
  · exact isOpen_lt continuous_const (PiLp.continuous_apply 2 _ (Fin.last q))
  · simp [flatRegion]

private theorem shifted_test_support {v : Field d m} {t R h : ℝ} {e : Point d}
    (hvs : tsupport v ⊆ Metric.ball 0 t) (he : ‖e‖ = 1) (htR : t < R)
    (hh : |h| < R - t) :
    tsupport (difference e (-h) v) ⊆ Metric.ball 0 R := by
  have ha : tsupport (fun x => v (x - h • e)) ⊆ (fun x => x - h • e) ⁻¹' Metric.ball 0 t :=
    test_translate_support _ hvs
  change tsupport ((fun _ : Point d => (-h)⁻¹) • ((fun x => v (x + (-h) • e)) - v)) ⊆ _
  simp only [neg_smul, ← sub_eq_add_neg]
  let v' : Field d m := fun x => v (x - h • e)
  change tsupport ((fun _ : Point d => (-h)⁻¹) • (v' - v)) ⊆ _
  refine ((tsupport_smul_subset_right (fun _ : Point d => (-h)⁻¹) (v' - v)).trans
    (tsupport_sub v' v)).trans (union_subset ?_ ?_)
  · intro x hx
    have hx' : x - h • e ∈ Metric.ball 0 t := ha hx
    have hxx : (x - h • e) + h • e ∈ Metric.ball 0 R := shifted_ball he hx' hh
    simpa only [sub_add_cancel] using hxx
  · exact hvs.trans (Metric.ball_subset_ball htR.le)

private theorem normLp_cap_support {E : Type*} [NormedAddCommGroup E]
    {D : Set (Point d)} (hD : MeasurableSet D) {t R : ℝ} (ht : t ≤ R)
    {v : Point d → E} (hvs : tsupport v ⊆ Metric.ball 0 t) :
    normLp 2 (volume.restrict (D ∩ Metric.ball 0 R)) v =
      normLp 2 (volume.restrict (D ∩ Metric.ball 0 t)) v := by
  rw [← normLp_indicator (hD.inter Metric.isOpen_ball.measurableSet),
    ← normLp_indicator (hD.inter Metric.isOpen_ball.measurableSet)]
  congr 1
  funext x
  by_cases hx : x ∈ D ∩ Metric.ball 0 t
  · have hx' : x ∈ D ∩ Metric.ball 0 R := ⟨hx.1, Metric.ball_subset_ball ht hx.2⟩
    rw [indicator_of_mem hx, indicator_of_mem hx']
  · rw [indicator_of_notMem hx]
    by_cases hxr : x ∈ D ∩ Metric.ball 0 R
    · rw [indicator_of_mem hxr]
      exact (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx ⟨hxr.1, hvs h⟩)).eq_of_nhds
    · rw [indicator_of_notMem hxr]

private theorem quotient_test_bound (hdensity : CompactTestDensity.Stmt)
    {flat : Bool} {bc : BoundaryCondition} {R t h : ℝ} (ht : 0 < t) (htR : t < R)
    (hh0 : h ≠ 0) (hh : |h| < R - t) {a : Fin (q + 1)} (ha : FlatShift q flat a)
    {A : Coeff (q + 1) m} {f u : Field (q + 1) m} {G W : FluxField (q + 1) m}
    (hP : PatchWeakEquation bc (flatRegion q flat) 0 R A f G u W)
    (hf : MemLp f 2 (volume.restrict (flatRegion q flat ∩ Metric.ball 0 R)))
    (hQ : MemLp (actOnGradient A W - G) 2 (volume.restrict (flatRegion q flat ∩ Metric.ball 0 R)))
    (v : Field (q + 1) m) (hv : EnergyTest bc (flatRegion q flat) v)
    (hvs : tsupport v ⊆ Metric.ball 0 t) :
    |∫ x in flatRegion q flat ∩ Metric.ball 0 t,
      inner ℝ (difference (basis a) h (actOnGradient A W - G) x) (gradVec v x)| ≤
      normLp 2 (volume.restrict (flatRegion q flat ∩ Metric.ball 0 R)) f *
        normLp 2 (volume.restrict (flatRegion q flat ∩ Metric.ball 0 t)) (gradVec v) := by
  let D := flatRegion q flat
  let K := D ∩ Metric.ball 0 R
  let S := D ∩ Metric.ball 0 t
  let e := basis a
  let w := difference e (-h) v
  have he : ‖e‖ = 1 := by simp [e, basis]
  have hw : EnergyTest bc D w :=
    test_difference hv e (-h) (flat_mem_shift flat a ha (-h))
  have hws : tsupport w ⊆ Metric.ball 0 R := shifted_test_support hvs he htR hh
  obtain ⟨hAInt, _, hGInt, hEq⟩ := hP.2.2 w hw hws
  have hL : (∫ x in K, inner ℝ (actOnGradient A W x - G x) (gradVec w x)) =
      ∫ x in K, inner ℝ (f x) (w x) := by
    simp only [inner_sub_left]
    unfold gradientPair at hAInt
    rw [integral_sub hAInt hGInt]
    unfold volumeLoad gradientPair at hEq
    linarith only [hEq]
  have hQpair := adjoint_flat_difference flat ha htR hh hQ
    (smooth_grad_memLp hv.1 hv.2.1) ((grad_support v).trans hvs)
  have heq : (∫ x in S, inner ℝ (difference e h (actOnGradient A W - G) x) (gradVec v x)) =
      -(∫ x in K, inner ℝ (f x) (w x)) := by
    rw [hQpair, ← difference_grad e (-h) hv.1]
    exact congrArg Neg.neg hL
  let R' := R + |h| + 1
  have hRR' : R < R' := by dsimp [R']; linarith [abs_nonneg h]
  have hK' : MeasurableSet (D ∩ Metric.ball 0 R') :=
    (flat_open q flat).measurableSet.inter Metric.isOpen_ball.measurableSet
  have hline := weak_line_bound hdensity (ht.trans htR) hRR' ha (smooth_weak hK' hv.1 hv.2.1)
    (neg_ne_zero.mpr hh0) (by rw [abs_neg]; dsimp [R']; linarith)
  have hrow : normLp 2 (volume.restrict (D ∩ Metric.ball 0 R')) (fluxRow (gradVec v) a) ≤
      normLp 2 (volume.restrict (D ∩ Metric.ball 0 R')) (gradVec v) :=
    normLp_row_le ((smooth_grad_memLp hv.1 hv.2.1).mono_measure Measure.restrict_le_self) a
  have hgradNorm := normLp_cap_support (flat_open q flat).measurableSet
    ((htR.trans hRR').le) ((grad_support v).trans hvs)
  rw [heq, abs_neg]
  exact (inner_integral_bound hf hline.1).trans <| mul_le_mul_of_nonneg_left
    (hline.2.trans (hrow.trans_eq hgradNorm)) lpNorm_nonneg

private theorem cutoff_test_limit (hflat : FlatWeakTestDensity.Stmt)
    {q m : ℕ} {flat : Bool} {bc : BoundaryCondition} {r t : ℝ} (hr : 0 < r) (hrt : r < t)
    {Q Z : FluxField (q + 1) m} {v : Field (q + 1) m} {F : ℝ}
    (hQ : MemLp Q 2 (volume.restrict (flatRegion q flat ∩ Metric.ball 0 t)))
    (hv : HasWeakGradientOn (flatRegion q flat ∩ Metric.ball 0 t) v Z)
    (hvD : bc = .dirichlet → HasWeakGradientOn (Metric.ball 0 t)
      ((flatRegion q flat).indicator v) ((flatRegion q flat).indicator Z))
    (hvs : v =ᵐ[volume.restrict ((flatRegion q flat ∩ Metric.ball 0 t) \ Metric.closedBall 0 r)] 0)
    (hZs : Z =ᵐ[volume.restrict ((flatRegion q flat ∩ Metric.ball 0 t) \ Metric.closedBall 0 r)] 0)
    (hbound : ∀ φ : Field (q + 1) m, EnergyTest bc (flatRegion q flat) φ →
      tsupport φ ⊆ Metric.ball 0 t →
      |∫ x in flatRegion q flat ∩ Metric.ball 0 t, inner ℝ (Q x) (gradVec φ x)| ≤
        F * normLp 2 (volume.restrict (flatRegion q flat ∩ Metric.ball 0 t)) (gradVec φ)) :
    |∫ x in flatRegion q flat ∩ Metric.ball 0 t, inner ℝ (Q x) (Z x)| ≤
      F * normLp 2 (volume.restrict (flatRegion q flat ∩ Metric.ball 0 t)) Z := by
  let μ := volume.restrict (flatRegion q flat ∩ Metric.ball 0 t)
  obtain ⟨φ, hφ, hconv⟩ := hflat flat bc t r hr hrt v Z hv hvD hvs hZs
  have h₁ (j) : 0 ≤ normLp 2 μ (φ j - v) := lpNorm_nonneg
  have h₂ (j) : 0 ≤ normLp 2 μ (gradVec (φ j) - Z) := lpNorm_nonneg
  have hconv' : Tendsto (fun j => normLp 2 μ (gradVec (φ j) - Z)) atTop (𝓝 0) :=
    squeeze_zero h₂ (fun j => le_add_of_nonneg_left (h₁ j)) hconv
  let J := fun j => (hφ j).2.2.2.toLp (gradVec (φ j))
  let J₀ := hv.2.1.toLp Z
  let Q₀ := hQ.toLp Q
  have hJ : Tendsto J atTop (𝓝 J₀) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    convert hconv' using 1
    funext j
    change ‖(hφ j).2.2.2.toLp (gradVec (φ j)) - hv.2.1.toLp Z‖ = _
    rw [← MemLp.toLp_sub, flat_norm_toLp_two]
  have hpair {W : FluxField (q + 1) m} (hW : MemLp W 2 μ) :
      inner ℝ Q₀ (hW.toLp W) = ∫ x, inner ℝ (Q x) (W x) ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hQ.coeFn_toLp, hW.coeFn_toLp] with x hx hy
    rw [show Q₀ x = Q x from hx, hy]
  have h (j : ℕ) : |inner ℝ Q₀ (J j)| ≤ F * ‖J j‖ := by
    change |inner ℝ Q₀ ((hφ j).2.2.2.toLp (gradVec (φ j)))| ≤
      F * ‖(hφ j).2.2.2.toLp (gradVec (φ j))‖
    rw [hpair, flat_norm_toLp_two]
    exact hbound (φ j) (hφ j).1 (hφ j).2.1
  have hlim :
      |inner ℝ Q₀ J₀| ≤ F * ‖J₀‖ := le_of_tendsto_of_tendsto
        (((continuous_const.inner continuous_id').continuousAt.tendsto.comp hJ).abs)
        (hJ.norm.const_mul _) (.of_forall h)
  simpa only [J₀, hpair, flat_norm_toLp_two] using hlim

private theorem bounded_normLp {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure (Point d)} {u : Point d → E} {v : Point d → F}
    {C : ℝ} (hC : 0 ≤ C) (hu : AEStronglyMeasurable u μ) (hv : MemLp v 2 μ)
    (h : ∀ᵐ x ∂μ, ‖u x‖ ≤ C * ‖v x‖) :
    MemLp u 2 μ ∧ normLp 2 μ u ≤ C * normLp 2 μ v := by
  refine ⟨hv.of_le_mul hu h, ?_⟩
  have he : eLpNorm u 2 μ ≤ eLpNorm (C • v) 2 μ := by
    apply eLpNorm_mono_ae hu
    filter_upwards [h] with x hx
    simpa only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hC] using hx
  have ht := ENNReal.toReal_mono (hv.const_smul C).eLpNorm_ne_top he
  have ht' : normLp 2 μ u ≤ normLp 2 μ (C • v) := by
    simpa only [normLp, ← toReal_eLpNorm, show exponent 2 = 2 by norm_num [exponent]] using ht
  simpa only [normLp, lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs,
    abs_of_nonneg hC] using ht' 

private theorem normLp_restrict_le {E : Type*} [NormedAddCommGroup E] {v : Point d → E}
    {S T : Set (Point d)} (hST : S ⊆ T) (hv : MemLp v 2 (volume.restrict T)) :
    normLp 2 (volume.restrict S) v ≤ normLp 2 (volume.restrict T) v := by
  simp only [normLp, ← toReal_eLpNorm, show exponent 2 = 2 by norm_num [exponent]]
  exact ENNReal.toReal_mono hv.eLpNorm_ne_top
    (eLpNorm_mono_measure _ (Measure.restrict_mono hST le_rfl))

private theorem acted_memLp {K : Set (Point d)} (hK : IsOpen K) {M : ℝ} (hM : 0 ≤ M)
    {A : Coeff d m} (hA : ∀ i j α β, ContinuousOn (fun x => A x i j α β) K)
    (hAb : ScaledCoeffBound 0 1 K M A) {W : FluxField d m}
    (hW : MemLp W 2 (volume.restrict K)) :
    MemLp (actOnGradient A W) 2 (volume.restrict K) ∧
      normLp 2 (volume.restrict K) (actOnGradient A W) ≤ ((d : ℝ) * m) ^ 2 * M *
        normLp 2 (volume.restrict K) W := by
  have hentry (i j α β) : AEMeasurable (fun x => A x i j α β) (volume.restrict K) :=
    aemeasurable_restrict_of_measurable_subtype hK.measurableSet (hA i j α β).domRestrict.measurable
  have hsum : AEMeasurable
      (fun x (p : Fin d × Fin m) => ∑ j, ∑ β, A x p.1 j p.2 β * W x (j, β))
      (volume.restrict K) := by
    apply AEMeasurable.of_eval
    intro p
    apply Finset.aemeasurable_fun_sum
    intro j _
    apply Finset.aemeasurable_fun_sum
    intro β _
    exact (hentry p.1 j p.2 β).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin d × Fin m => ℝ) (j, β)).measurable.comp_aemeasurable
        hW.aemeasurable)
  have hmeas : AEStronglyMeasurable (actOnGradient A W) (volume.restrict K) :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin d × Fin m => ℝ)).measurable.comp_aemeasurable
      hsum).aestronglyMeasurable
  exact bounded_normLp (by positivity) hmeas hW
    ((ae_restrict_mem hK.measurableSet).mono fun x hx => coeff_pointwise hM hAb hx (W x))

private theorem flat_convex (q : ℕ) (flat : Bool) : Convex ℝ (flatRegion q flat) := by
  cases flat
  · exact (convex_Ioi (0 : ℝ)).linear_preimage (PiLp.projₗ 2 (fun _ : Fin (q + 1) => ℝ) (Fin.last q))
  · simpa [flatRegion] using (convex_univ : Convex ℝ (univ : Set (Point (q + 1))))

private def shiftedCoeff (A : Coeff d m) (e : Point d) (h : ℝ) : Coeff d m :=
  fun x => A (x + h • e)

private def differenceCoeff (A : Coeff d m) (e : Point d) (h : ℝ) : Coeff d m :=
  fun x i j => Matrix.of fun α β => difference e h (fun y => A y i j α β) x

private theorem coefficients_translate {A : Coeff (q + 1) m} {flat : Bool} {R t h M : ℝ}
    (htR : t < R) (hh : |h| < R - t) {a : Fin (q + 1)} (ha : FlatShift q flat a)
    (hs : SmoothCoeffNear (closure (flatRegion q flat) ∩ Metric.ball 0 R) A)
    (hb : ScaledCoeffBound 1 1 (flatRegion q flat ∩ Metric.ball 0 R) M A) :
    let S := flatRegion q flat ∩ Metric.ball 0 t
    let Aₕ := shiftedCoeff A (basis a) h
    let DA := differenceCoeff A (basis a) h
    ((∀ i j α β, ContinuousOn (fun x => Aₕ x i j α β) S) ∧ ScaledCoeffBound 0 1 S M Aₕ) ∧
      ((∀ i j α β, ContinuousOn (fun x => DA x i j α β) S) ∧ ScaledCoeffBound 0 1 S M DA) := by
  intro S Aₕ DA
  let D := flatRegion q flat
  let K := D ∩ Metric.ball 0 R
  let e := basis a
  have he : ‖e‖ = 1 := by simp [e, basis]
  have hSK : S ⊆ K := inter_subset_inter_right _ (Metric.ball_subset_ball htR.le)
  have hshift : MapsTo (fun x => x + h • e) S K := fun x hx =>
    ⟨(flat_mem_shift flat a ha h x).2 hx.1, shifted_ball he hx.2 hh⟩
  have hc (i j α β) : ContinuousOn (fun x => A x i j α β) K := by
    obtain ⟨U, _, hU, hsU⟩ := hs i j α β
    exact hsU.continuousOn.mono fun x hx => hU ⟨subset_closure hx.1, hx.2⟩
  have hc' (i j α β) : ContinuousOn (fun x => Aₕ x i j α β) S :=
    (hc i j α β).comp (continuous_id.add continuous_const).continuousOn hshift
  refine ⟨⟨hc', ?_⟩, ⟨?_, ?_⟩⟩
  · intro i j α β k hk x hx
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst k
    simpa [Aₕ, shiftedCoeff] using hb i j α β 0 (by decide) _ (hshift hx)
  · intro i j α β
    change ContinuousOn (fun x => h⁻¹ * (A (x + h • e) i j α β - A x i j α β)) S
    exact ((hc' i j α β).sub ((hc i j α β).mono hSK)).const_mul _
  · intro i j α β k hk x hx
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst k
    have hconv : Convex ℝ K := (flat_convex q flat).inter (convex_ball _ _)
    have hdiff (y : Point (q + 1)) (hy : y ∈ K) :
        DifferentiableAt ℝ (fun z => A z i j α β) y := by
      obtain ⟨U, hU, hc, hsU⟩ := hs i j α β
      exact (hsU.contDiffAt (hU.mem_nhds (hc ⟨subset_closure hy.1, hy.2⟩))).differentiableAt (by simp)
    have hnorm (y : Point (q + 1)) (hy : y ∈ K) :
        ‖fderiv ℝ (fun z => A z i j α β) y‖ ≤ M := by
      simpa [norm_iteratedFDeriv_one] using hb i j α β 1 (by decide) y hy
    have hle := hconv.norm_image_sub_le_of_norm_fderiv_le hdiff hnorm (hSK hx) (hshift hx)
    have hle' : ‖A (x + h • e) i j α β - A x i j α β‖ ≤ M * |h| := by
      simpa [norm_smul, he] using hle
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero]
    change ‖h⁻¹ * (A (x + h • e) i j α β - A x i j α β)‖ ≤ M
    by_cases hz : h = 0
    · have hM : 0 ≤ M := (norm_nonneg _).trans (hnorm x (hSK hx))
      simp [hz, hM]
    · rw [norm_mul, Real.norm_eq_abs h⁻¹, abs_inv]
      exact (mul_le_mul_of_nonneg_left hle' (inv_nonneg.mpr (abs_nonneg h))).trans_eq (by
        rw [mul_left_comm, inv_mul_cancel₀ (abs_ne_zero.mpr hz), mul_one])

private theorem coefficient_difference (A : Coeff d m) (W G : FluxField d m)
    (e : Point d) (h : ℝ) :
    difference e h (actOnGradient A W - G) =
      actOnGradient (shiftedCoeff A e h) (difference e h W) +
        (actOnGradient (differenceCoeff A e h) W - difference e h G) := by
  funext x
  ext ⟨i, α⟩
  let p : Fin d → Fin m → ℝ := fun j β => A (x + h • e) i j α β
  let q : Fin d → Fin m → ℝ := fun j β => A x i j α β
  let v : Fin d → Fin m → ℝ := fun j β => W (x + h • e) (j, β)
  let w : Fin d → Fin m → ℝ := fun j β => W x (j, β)
  change h⁻¹ * ((∑ j, ∑ β, p j β * v j β) - G (x + h • e) (i, α) -
    ((∑ j, ∑ β, q j β * w j β) - G x (i, α))) =
      (∑ j, ∑ β, p j β * (h⁻¹ * (v j β - w j β))) +
      ((∑ j, ∑ β, h⁻¹ * (p j β - q j β) * w j β) -
      h⁻¹ * (G (x + h • e) (i, α) - G x (i, α)))
  have hsum : (∑ j, ∑ β, p j β * (h⁻¹ * (v j β - w j β))) +
      (∑ j, ∑ β, h⁻¹ * (p j β - q j β) * w j β) =
        h⁻¹ * (∑ j, ∑ β, p j β * v j β) - h⁻¹ * (∑ j, ∑ β, q j β * w j β) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => by ring
  linear_combination -hsum

private theorem quadratic_bound {ell B b a X Y Z : ℝ} (hell : 0 < ell)
    (hB : 0 ≤ B) (ha : 0 ≤ a) (hb : 0 ≤ b) (hX : 0 ≤ X) (hZ : 0 ≤ Z)
    (hY : Y ≤ b * Z)
    (h : ell * X ^ 2 ≤ a * Z * (X + Y) + B * X * Y) :
    X ≤ max 1 ((a * (1 + b) + B * b) / ell) * Z := by
  by_cases hXZ : X ≤ Z
  · exact hXZ.trans (le_mul_of_one_le_left hZ (le_max_left _ _))
  · have hX0 : 0 < X := hZ.trans_lt (lt_of_not_ge hXZ)
    have hY' : Y ≤ b * X := hY.trans (mul_le_mul_of_nonneg_left (le_of_not_ge hXZ) hb)
    have h₁ := mul_le_mul_of_nonneg_left (add_le_add_left hY' X) (mul_nonneg ha hZ)
    have h₂ := mul_le_mul_of_nonneg_left hY (mul_nonneg hB hX)
    have hl : ell * X ^ 2 ≤ (a * (1 + b) + B * b) * Z * X := by
      linear_combination h + h₁ + h₂
    have hdiv : X ≤ ((a * (1 + b) + B * b) / ell) * Z := by
      rw [show (a * (1 + b) + B * b) / ell * Z = ((a * (1 + b) + B * b) * Z) / ell by ring]
      apply (le_div_iff₀ hell).2
      apply le_of_mul_le_mul_right _ hX0
      calc
        _ = ell * X ^ 2 := by ring
        _ ≤ _ := hl
    exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hZ)

private theorem cutoff_pair_absorb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure (Point d)} {X Y P J Q Z : Point d → E} {ell B b a N : ℝ}
    (hell : 0 < ell) (hB : 0 ≤ B) (ha : 0 ≤ a) (hb : 0 ≤ b) (hN : 0 ≤ N)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hP : MemLp P 2 μ) (hJ : MemLp J 2 μ)
    (hQ : MemLp Q 2 μ) (hZ : MemLp Z 2 μ)
    (hc : ∀ᵐ x ∂μ, ell * ‖X x‖ ^ 2 ≤ inner ℝ (P x) (X x))
    (hid : ∀ᵐ x ∂μ, inner ℝ (P x) (X x) =
      (inner ℝ (Q x) (Z x) + inner ℝ (J x) (Z x)) - inner ℝ (P x) (Y x))
    (hp : normLp 2 μ P ≤ B * normLp 2 μ X)
    (hy : normLp 2 μ Y ≤ b * N)
    (hz : normLp 2 μ Z ≤ normLp 2 μ X + normLp 2 μ Y)
    {F : ℝ} (hJf : F + normLp 2 μ J ≤ a * N)
    (hT : |∫ x, inner ℝ (Q x) (Z x) ∂μ| ≤ F * normLp 2 μ Z) :
    normLp 2 μ X ≤ max 1 ((a * (1 + b) + B * b) / ell) * N := by
  have hI := integral_mono_ae
    (((memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).mp hX).const_mul ell)
    (flat_inner_integrable_two hP hX) hc
  have hIQJ : Integrable (fun x => inner ℝ (Q x) (Z x) + inner ℝ (J x) (Z x)) μ :=
    (flat_inner_integrable_two hQ hZ).add (flat_inner_integrable_two hJ hZ)
  rw [integral_const_mul, integral_norm_sq hX, integral_congr_ae hid,
    integral_sub hIQJ (flat_inner_integrable_two hP hY),
    integral_add (flat_inner_integrable_two hQ hZ) (flat_inner_integrable_two hJ hZ)] at hI
  have h₁ := (le_abs_self _).trans hT
  have h₂ := (le_abs_self _).trans (inner_integral_bound hJ hZ)
  have h₃ := (neg_le_abs _).trans
    ((inner_integral_bound hP hY).trans (mul_le_mul_of_nonneg_right hp lpNorm_nonneg))
  have h₄ := mul_le_mul_of_nonneg_right hJf
    (show 0 ≤ normLp 2 μ Z from lpNorm_nonneg)
  have h₅ := mul_le_mul_of_nonneg_left hz (mul_nonneg ha hN)
  apply quadratic_bound hell hB ha hb (show 0 ≤ normLp 2 μ X from lpNorm_nonneg) hN hy
  linear_combination hI + h₁ + h₂ + h₃ + h₄ + h₅

private theorem cutoff_grad_pairing {X Y U : FluxField d m} {A : Coeff d m}
    {η : Point d → ℝ} {x : Point d} (hX : X x = η x • U x)
    (J Q Z : FluxField d m) (hQ : Q x = actOnGradient A U x - J x)
    (hZ : Z x = η x • (X x + Y x)) :
    inner ℝ (actOnGradient A X x) (X x) =
      inner ℝ (Q x) (Z x) + inner ℝ (J x) (Z x) -
        inner ℝ (actOnGradient A X x) (Y x) := by
  have hA : actOnGradient A X x = η x • actOnGradient A U x := by
    exact congrArg (fun w => actOnGradient A (fun _ => w) x) hX |>.trans (coeff_smul A x (η x) (U x))
  rw [hQ, inner_sub_left, sub_add_cancel, hZ, real_inner_smul_right, ← real_inner_smul_left,
    ← hA, inner_add_right, add_sub_cancel_right]

private theorem cutoff_square_field {K : Set (Point d)} {u : Field d m} {W : FluxField d m}
    (hweak : HasWeakGradientOn K u W) {η : Point d → ℝ} (hη : ContDiff ℝ ∞ η)
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) {L : ℝ}
    (hηd : ∀ x, ‖fderiv ℝ η x‖ ≤ L) :
    HasWeakGradientOn K (fun x => η x ^ 2 • u x)
      (fun x => η x • (η x • W x + (2 : ℝ) • outer (fderiv ℝ η x) (u x))) := by
  have hd (x : Point d) (i : Fin d) :
      derivCoord i (fun y => η y ^ 2) x = 2 * η x * derivCoord i η x := by
    unfold derivCoord
    rw [((hη.differentiable (by simp) x).hasFDerivAt.pow 2).fderiv]
    simp [smul_eq_mul]
  have hac (x : Point d) : ‖η x ^ 2‖ ≤ max 1 (2 * L) := by
    refine le_trans ?_ (le_max_left _ _)
    simpa [norm_pow, abs_of_nonneg (hη01 x).1] using
      (sq_le_sq₀ (hη01 x).1 zero_le_one).2 (hη01 x).2
  have hdc (i : Fin d) (x : Point d) :
      ‖derivCoord i (fun y => η y ^ 2) x‖ ≤ max 1 (2 * L) := by
    have hi : ‖basis i‖ = 1 := by simp [basis]
    have hj : ‖derivCoord i η x‖ ≤ L := by
      simpa only [derivCoord, hi, mul_one] using
        (((fderiv ℝ η x).le_opNorm (basis i)).trans (mul_le_mul_of_nonneg_right (hηd x) (norm_nonneg _)))
    rw [hd, norm_mul, norm_mul, show ‖η x‖ = η x by simp [abs_of_nonneg (hη01 x).1],
      Real.norm_ofNat]
    exact (mul_le_mul (by linarith [(hη01 x).2]) hj (norm_nonneg _) (by positivity)).trans
      (le_max_right _ _)
  have hj := weak_product hweak (hη.pow 2) hac hdc
  convert hj using 1
  funext x
  ext ⟨i, α⟩
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, outer, vec, WithLp.ofLp_toLp,
    fluxRow, derivCoord]
  rw [show fderiv ℝ (fun y => η y ^ 2) x (basis i) =
    2 * η x * fderiv ℝ η x (basis i) from hd x i]
  ring

private theorem flat_quotient_bound (hdensity : CompactTestDensity.Stmt)
    (hflat : FlatWeakTestDensity.Stmt) {q m : ℕ} (flat : Bool) (r R ell M : ℝ)
    (hr : 0 < r) (hrR : r < R) (hell : 0 < ell) (hM : 0 ≤ M) :
    ∃ δ C : ℝ, 0 < δ ∧ δ ≤ R - r ∧ 0 < C ∧
      ∀ (bc : BoundaryCondition) (A : Coeff (q + 1) m) (f u : Field (q + 1) m)
        (G W : FluxField (q + 1) m) (DG : Fin (q + 1) → FluxField (q + 1) m),
        let D := flatRegion q flat
        let K := D ∩ Metric.ball 0 R
        let μ := volume.restrict K
        let μ' := volume.restrict (D ∩ Metric.ball 0 r)
        Elliptic ell A → SmoothCoeffNear (closure D ∩ Metric.ball 0 R) A →
        ScaledCoeffBound 1 1 K M A → MemLp f 2 μ → MemLp G 2 μ →
        (∀ i, HasWeakGradientOn K (fluxRow G i) (DG i)) →
        PatchWeakEquation bc D 0 R A f G u W →
        ∀ a, FlatShift q flat a → ∀ h : ℝ, h ≠ 0 → |h| < δ →
          MemLp (difference (basis a) h W) 2 μ' ∧
            normLp 2 μ' (difference (basis a) h W) ≤ C *
              (normLp 2 μ f + normLp 2 μ G + normLp 2 μ W + ∑ i, normLp 2 μ (DG i)) := by
  let t := (r + R) / 2
  let s := (r + t) / 2
  have hrt : r < t := by dsimp [t]; linarith
  have hts : s < t := by dsimp [s]; linarith
  have hrs : r < s := by dsimp [s]; linarith
  have htR : t < R := by dsimp [t]; linarith
  have ht : 0 < t := hr.trans hrt
  have hs : 0 < s := hr.trans hrs
  let δ := (R - t) / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let b : ContDiffBump (0 : Point (q + 1)) := ⟨r, s, hr, hrs⟩
  let η : Point (q + 1) → ℝ := b
  have hη : ContDiff ℝ ∞ η := b.contDiff (n := (⊤ : ℕ∞))
  have hηs : tsupport η = Metric.closedBall 0 s := b.tsupport_eq
  have hη01 (x : Point (q + 1)) : 0 ≤ η x ∧ η x ≤ 1 := ⟨b.nonneg, b.le_one⟩
  have hηc := hη.continuous_fderiv (by simp)
  obtain ⟨L₀, hL₀⟩ := (b.hasCompactSupport.image_of_continuousOn hηc.continuousOn).isBounded.exists_norm_le
  let L := max 1 L₀
  have hL : 0 ≤ L := zero_le_one.trans (le_max_left _ _)
  have hηd (x : Point (q + 1)) : ‖fderiv ℝ η x‖ ≤ L := by
    by_cases hx : x ∈ tsupport η
    · exact (hL₀ _ ⟨x, hx, rfl⟩).trans (le_max_right _ _)
    · simp [fderiv_of_notMem_tsupport ℝ hx, hL]
  let B := (((q + 1 : ℕ) : ℝ) * m) ^ 2 * M
  let YB := 2 * (((q + 1 : ℕ) : ℝ) * m) * L
  let AB := 1 + B
  let C := max 1 ((AB * (1 + YB) + B * YB) / ell)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hYB : 0 ≤ YB := by dsimp [YB]; positivity
  have hAB : 0 ≤ AB := by dsimp [AB]; positivity
  refine ⟨δ, C, hδ, by dsimp [δ]; linarith, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro bc A f u G W DG D K μ μ' hA hAs hAb hf hG hDG hP a ha h hh0 hh
  let S := D ∩ Metric.ball 0 t
  let S' := D ∩ Metric.ball 0 r
  let ν := volume.restrict S
  let e := basis a
  let Du := difference e h u
  let DW := difference e h W
  let D_G := difference e h G
  let Aₕ := shiftedCoeff A e h
  let D_A := differenceCoeff A e h
  let J := D_G - actOnGradient D_A W
  let Q := difference e h (actOnGradient A W - G)
  let X : FluxField (q + 1) m := fun x => η x • DW x
  let Y : FluxField (q + 1) m := fun x => (2 : ℝ) • outer (fderiv ℝ η x) (Du x)
  let Z : FluxField (q + 1) m := fun x => η x • (X x + Y x)
  let v : Field (q + 1) m := fun x => η x ^ 2 • Du x
  let N := normLp 2 μ f + normLp 2 μ G + normLp 2 μ W + ∑ i, normLp 2 μ (DG i)
  have hN : 0 ≤ N := by
    dsimp [N]
    exact add_nonneg (add_nonneg (add_nonneg lpNorm_nonneg lpNorm_nonneg) lpNorm_nonneg)
      (Finset.sum_nonneg fun _ _ => lpNorm_nonneg)
  have hD := flat_open q flat
  have hS : IsOpen S := hD.inter Metric.isOpen_ball
  have hK : IsOpen K := hD.inter Metric.isOpen_ball
  have hSK : S ⊆ K := inter_subset_inter_right _ (Metric.ball_subset_ball htR.le)
  have hhR : |h| < R - t := hh.trans (by dsimp [δ]; linarith)
  have he : ‖e‖ = 1 := by simp [e, basis]
  have hshift (x : Point (q + 1)) (hx : x ∈ S) : x + h • e ∈ K :=
    ⟨(flat_mem_shift flat a ha h x).2 hx.1, shifted_ball he hx.2 hhR⟩
  have hDuw := weak_difference hS.measurableSet hK.measurableSet hSK hshift hP.1
  have hDu0 := weak_line_bound hdensity ht htR ha hP.1 hh0 hhR
  have hDuN : normLp 2 ν Du ≤ N := by
    have hu₀ := hDu0.2.trans (normLp_row_le hP.1.2.1 a)
    exact hu₀.trans (by dsimp [N]; linarith only [
      (show 0 ≤ normLp 2 μ f from lpNorm_nonneg),
      (show 0 ≤ normLp 2 μ G from lpNorm_nonneg),
      (show 0 ≤ ∑ i, normLp 2 μ (DG i) from Finset.sum_nonneg fun _ _ => lpNorm_nonneg)])
  have hvZ : HasWeakGradientOn S v Z := cutoff_square_field hDuw hη hη01 hηd
  have hvD (hbc : bc = .dirichlet) :
      HasWeakGradientOn (Metric.ball 0 t) (D.indicator v) (D.indicator Z) := by
    have htK : Metric.ball (0 : Point (q + 1)) t ⊆ Metric.ball 0 R := Metric.ball_subset_ball htR.le
    have hw₀ := weak_difference Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet
      htK (fun x hx => shifted_ball he hx hhR) (hP.2.1 hbc)
    rw [difference_indicator u (flat_mem_shift flat a ha h),
      difference_indicator W (flat_mem_shift flat a ha h)] at hw₀
    change HasWeakGradientOn (Metric.ball 0 t) (D.indicator Du) (D.indicator DW) at hw₀
    have hprod := cutoff_square_field hw₀ hη hη01 hηd
    convert hprod using 1
    · funext x
      by_cases hx : x ∈ D <;> simp [v, hx]
    · funext x
      by_cases hx : x ∈ D
      · simp [Z, X, Y, hx]
      · have ho : outer (fderiv ℝ η x) (0 : Value m) = 0 := by
          ext i
          simp [outer, vec]
        simp [hx, ho]
  have hvs : v =ᵐ[volume.restrict (S \ Metric.closedBall 0 s)] 0 := by
    filter_upwards [ae_restrict_mem (μ := volume) (hS.measurableSet.diff measurableSet_closedBall)]
      with x hx
    have hhη : η x = 0 := (notMem_tsupport_iff_eventuallyEq.mp (hηs ▸ hx.2)).eq_of_nhds
    simp [v, hhη]
  have hZs : Z =ᵐ[volume.restrict (S \ Metric.closedBall 0 s)] 0 := by
    filter_upwards [ae_restrict_mem (μ := volume) (hS.measurableSet.diff measurableSet_closedBall)]
      with x hx
    have hhη : η x = 0 := (notMem_tsupport_iff_eventuallyEq.mp (hηs ▸ hx.2)).eq_of_nhds
    simp [Z, hhη]
  have hW := hP.1.2.1
  have hWs := hW.mono_measure (Measure.restrict_mono hSK le_rfl)
  have hAco (i j α β) : ContinuousOn (fun x => A x i j α β) K := by
    obtain ⟨U, _, hU, hU'⟩ := hAs i j α β
    exact hU'.continuousOn.mono fun x hx => hU ⟨subset_closure hx.1, hx.2⟩
  have hAb0 : ScaledCoeffBound 0 1 K M A := fun i j α β k hk => hAb i j α β k (hk.trans zero_le_one)
  have hfluxQ : MemLp (actOnGradient A W - G) 2 μ :=
    (acted_memLp hK hM hAco hAb0 hW).1.sub hG
  have hQ := local_difference_memLp hS.measurableSet hK.measurableSet hSK hshift hfluxQ
  have htest := cutoff_test_limit hflat hs hts hQ hvZ hvD hvs hZs
    (quotient_test_bound hdensity ht htR hh0 hhR ha hP hf hfluxQ)
  obtain ⟨⟨hAₕ, hAₕb⟩, ⟨hDA, hDAb⟩⟩ := coefficients_translate htR hhR ha hAs hAb
  have h_DG (i : Fin (q + 1)) :=
    weak_line_bound hdensity ht htR ha (hDG i) hh0 hhR
  have hDG₀ := stack_memLp (fun i => difference e h (fluxRow G i)) (fun i => (h_DG i).1)
  have hDGdef : (fun x => vec fun (i, α) => difference e h (fluxRow G i) x α) = D_G := by
    funext x
    ext ⟨i, α⟩
    rfl
  rw [hDGdef] at hDG₀
  have hDGnorm : normLp 2 ν D_G ≤ ∑ i, normLp 2 μ (DG i) :=
    hDG₀.2.trans (Finset.sum_le_sum fun i _ =>
      (h_DG i).2.trans (normLp_row_le (hDG i).2.1 a))
  have hAct := acted_memLp hS hM hDA hDAb hWs
  have hJ : MemLp J 2 ν := hDG₀.1.sub hAct.1
  have hJnorm : normLp 2 ν J ≤ ∑ i, normLp 2 μ (DG i) + B * normLp 2 μ W := by
    have hL : normLp 2 ν J ≤ normLp 2 ν D_G + normLp 2 ν (actOnGradient D_A W) := by
      simpa only [J, normLp, exponent_two] using
        (lpNorm_sub_le hDG₀.1 (by norm_num) (g := actOnGradient D_A W))
    refine hL.trans ?_
    exact add_le_add hDGnorm (hAct.2.trans
      (mul_le_mul_of_nonneg_left (normLp_restrict_le hSK hW) hB))
  have hFJ : normLp 2 μ f + normLp 2 ν J ≤ AB * N := by
    have h₁ : normLp 2 μ f + ∑ i, normLp 2 μ (DG i) ≤ N := by
      dsimp [N]
      linarith only [(show 0 ≤ normLp 2 μ G from lpNorm_nonneg),
        (show 0 ≤ normLp 2 μ W from lpNorm_nonneg)]
    have h₂ : normLp 2 μ W ≤ N := by
      dsimp [N]
      linarith only [(show 0 ≤ normLp 2 μ f from lpNorm_nonneg),
        (show 0 ≤ normLp 2 μ G from lpNorm_nonneg),
        (show 0 ≤ ∑ i, normLp 2 μ (DG i) from Finset.sum_nonneg fun _ _ => lpNorm_nonneg)]
    dsimp [AB]
    linear_combination hJnorm + h₁ + B * h₂
  have hηb (x : Point (q + 1)) : ‖η x‖ ≤ 1 := by simpa [abs_of_nonneg (hη01 x).1] using (hη01 x).2
  have hX : MemLp X 2 ν := bounded_smul_memLp hDuw.2.1 hη.continuous hηb
  have hY0 : MemLp Y 2 ν := by
    let Yi : Fin (q + 1) → Field (q + 1) m := fun i x => (2 * derivCoord i η x) • Du x
    have hYi (i : Fin (q + 1)) : MemLp (Yi i) 2 ν := by
      have hc : Continuous (fun x => 2 * derivCoord i η x) :=
        ((hηc.clm_apply continuous_const).const_mul _)
      refine bounded_smul_memLp hDuw.1 hc (C := 2 * L) fun x => ?_
      have hηle := ((fderiv ℝ η x).le_opNorm (basis i))
      rw [show ‖basis i‖ = 1 by simp [basis], mul_one] at hηle
      rw [norm_mul, Real.norm_ofNat]
      exact mul_le_mul_of_nonneg_left (hηle.trans (hηd x)) (by norm_num)
    have hstack := (stack_memLp Yi hYi).1
    convert hstack using 1
    funext x
    ext ⟨i, α⟩
    change 2 * (fderiv ℝ η x (basis i) * Du x α) = (2 * fderiv ℝ η x (basis i)) * Du x α
    ring
  have hYnormx (x : Point (q + 1)) : ‖Y x‖ ≤ YB * ‖Du x‖ := by
    rw [show ‖Y x‖ = 2 * ‖outer (fderiv ℝ η x) (Du x)‖ by simp [Y, norm_smul]]
    refine (mul_le_mul_of_nonneg_left (outer_norm _ _) (by norm_num)).trans ?_
    calc
      _ ≤ 2 * ((((q + 1 : ℕ) : ℝ) * m) * L * ‖Du x‖) := by gcongr; exact hηd x
      _ = _ := by dsimp [YB]; ring
  have hYnorm : normLp 2 ν Y ≤ YB * N :=
    ((bounded_normLp hYB hY0.aestronglyMeasurable hDuw.1 (.of_forall hYnormx)).2).trans
      (mul_le_mul_of_nonneg_left hDuN hYB)
  have hZnorm : normLp 2 ν Z ≤ normLp 2 ν X + normLp 2 ν Y := by
    have h := bounded_normLp zero_le_one hvZ.2.1.aestronglyMeasurable (hX.add hY0)
      (.of_forall fun x => by
        change ‖η x • (X x + Y x)‖ ≤ 1 * ‖X x + Y x‖
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hηb x) (norm_nonneg _))
    rw [one_mul] at h
    refine h.2.trans ?_
    simpa only [normLp, exponent_two] using (lpNorm_add_le (g := Y) hX (by norm_num))
  let P := actOnGradient Aₕ X
  have hPest := acted_memLp hS hM hAₕ hAₕb hX
  have hPc : Elliptic ell Aₕ := ⟨hA.1, fun y ξ => hA.2 (y + h • e) ξ⟩
  have hco : ∀ᵐ x ∂ν, ell * ‖X x‖ ^ 2 ≤ inner ℝ (P x) (X x) :=
    .of_forall fun x => coeff_coercive hPc x (X x)
  have hid : ∀ᵐ x ∂ν, inner ℝ (P x) (X x) =
      inner ℝ (Q x) (Z x) + inner ℝ (J x) (Z x) - inner ℝ (P x) (Y x) := by
    refine .of_forall fun x => cutoff_grad_pairing (rfl : X x = η x • DW x) J Q Z ?_ rfl
    have hc := congrFun (coefficient_difference A W G e h) x
    change Q x = _ at hc
    rw [hc]
    simp only [Pi.add_apply, Pi.sub_apply, J, D_G, Aₕ, D_A, DW]
    abel
  have hbd := cutoff_pair_absorb hell hB hAB hYB hN hX hY0 hPest.1 hJ hQ hvZ.2.1
    hco hid hPest.2 hYnorm hZnorm hFJ htest
  have hS'S : S' ⊆ S := inter_subset_inter_right _ (Metric.ball_subset_ball hrt.le)
  have hS'm : MeasurableSet S' := hD.measurableSet.inter Metric.isOpen_ball.measurableSet
  have hsmall : X =ᵐ[volume.restrict S'] DW := by
    filter_upwards [ae_restrict_mem (μ := volume) hS'm] with x hx
    have hhη : η x = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx.2)
    simp [X, hhη]
  exact ⟨(hX.mono_measure (Measure.restrict_mono hS'S le_rfl)).ae_eq hsmall,
    (by
      have hle := normLp_restrict_le hS'S hX
      simp only [normLp, ← toReal_eLpNorm, eLpNorm_congr_ae hsmall] at hle
      exact hle.trans hbd)⟩

/-- SZ16 L956–962 and PROOF §1.3. Tangential quotients preserve the true
face. The bounded coordinate distributions give the weak gradient in L². -/
public theorem FlatTangentialDerivative.of_inputs
    (hdensity : CompactTestDensity.Stmt) : FlatTangentialDerivative.Stmt := by
  intro q m flat R r ell M hr hrR hell hM
  obtain ⟨δ, C, hδ, hδR, hC, hquot⟩ :=
    flat_quotient_bound hdensity FlatWeakTestDensity.proof (q := q) (m := m)
      flat r R ell M hr hrR hell hM
  refine ⟨(q + 1 : ℝ) * C, by positivity, ?_⟩
  intro bc A f u G W DG D K K' μ hA hAs hAb hf hG hDG hP a ha
  let N := normLp 2 μ f + normLp 2 μ G + normLp 2 μ W + ∑ i, normLp 2 μ (DG i)
  have hN : 0 ≤ N := by
    dsimp [N]
    exact add_nonneg (add_nonneg (add_nonneg lpNorm_nonneg lpNorm_nonneg) lpNorm_nonneg)
      (Finset.sum_nonneg fun _ _ => lpNorm_nonneg)
  have hb := hquot bc A f u G W DG hA hAs hAb hf hG hDG hP a ha
  obtain ⟨V, hV, hVD, hbound⟩ := coordinate_recovery hrR hδ hδR (mul_nonneg hC.le hN)
    ha hP.1 hP.2.1 hb
  exact ⟨V, hV, hVD, by simpa only [mul_assoc] using hbound⟩


end BoundaryLayers
