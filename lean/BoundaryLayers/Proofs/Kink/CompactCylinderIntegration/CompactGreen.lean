/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Kink.Energy
import BoundaryLayers.Proofs.Cell.PeriodicParts.Main
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Compact-test Green identity for the scalar example.
The projected derivative is from SZ17 L570–585. The bottom term has the
outward orientation of SZ16 L851 (correcting the sign at L877).

Integration lemmas from BoundaryLayers/Proofs/Lift/VariationalTests/VariationalTests.lean.
-/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology
noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}
private abbrev CArg (d : ℕ) := Point d × ℝ

private theorem scalar_flux (a : Point d → ℝ) (n : Point d)
    (v : LiftFunction d 1) (i : Fin d) (z : CArg d) :
    liftFlux (Kink.isotropic a) n v i z = a (z.1 - z.2 • n) • liftDeriv n i v z := by
  classical
  apply PiLp.ext
  intro α
  have ha : α = 0 := Subsingleton.elim _ _
  subst α
  change (∑ j, ∑ β, Kink.isotropic a (z.1 - z.2 • n) i j 0 β *
    liftDeriv n j v z β) = a (z.1 - z.2 • n) * liftDeriv n i v z 0
  simp only [Fin.sum_univ_one]
  rw [Finset.sum_eq_single i]
  · simp [Kink.isotropic]
  · intro j _ hji
    simp [Kink.isotropic, Ne.symm hji]
  · simp

private theorem scalar_inner (u v : Value 1) : inner ℝ u v = u 0 * v 0 := by
  simp [PiLp.inner_apply, mul_comm]

private theorem bulk_scalar (a : Point d → ℝ) (n : Point d)
    (v w : LiftFunction d 1) (z : CArg d) :
    (∑ i, inner ℝ (liftFlux (Kink.isotropic a) n v i z) (liftDeriv n i w z)) =
      a (z.1 - z.2 • n) * inner ℝ (Kink.grad n v z) (Kink.grad n w z) := by
  rw [PiLp.inner_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [scalar_flux, real_inner_smul_left, scalar_inner]
  change a (z.1 - z.2 • n) * (liftDeriv n i v z 0 * liftDeriv n i w z 0) =
    a (z.1 - z.2 • n) * (liftDeriv n i w z 0 * liftDeriv n i v z 0)
  ring

private instance : SFinite (torus d) := by unfold torus; infer_instance

private theorem depth_ae : ∀ᵐ z : CArg d ∂cylinderMeasure d, 0 < z.2 := by
  rw [cylinderMeasure, Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)]
  exact ae_of_all _ fun _ => ae_restrict_mem measurableSet_Ioi

private theorem smoothAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : CArg d → E} (hv : SmoothNear (cylinder d) v) {z : CArg d} (hz : 0 ≤ z.2) :
    ContDiffAt ℝ ∞ v z := by
  obtain ⟨U, hU, hsub, hv⟩ := hv
  exact hv.contDiffAt (hU.mem_nhds (hsub hz))

private theorem smoothDirection {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : CArg d → E} (hv : SmoothNear (cylinder d) v) (a : CArg d) :
    SmoothNear (cylinder d) (fun z => fderiv ℝ v z a) := by
  obtain ⟨U, hU, hsub, hv⟩ := hv
  exact ⟨U, hU, hsub, (hv.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const⟩

private theorem periodicDirection {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : CArg d → E} (hv : SmoothNear (cylinder d) v) (hp : ∀ t ≥ 0, Periodic (fun θ => v (θ, t))) (a : CArg d) :
    ∀ t ≥ 0, Periodic (fun θ => fderiv ℝ v (θ, t) a) := by
  intro t ht θ k
  let e : CArg d := (lattice k, 0)
  let z : CArg d := (θ, t)
  have hz' : 0 ≤ (z + e).2 := by simpa [z, e] using ht
  have he : EqOn (fun y => v (y + e)) v (cylinder d) := by
    rintro ⟨x,s⟩ hs
    simpa [e] using hp s hs x k
  have hu : UniqueDiffWithinAt ℝ (cylinder d) z := by
    have hc : cylinder d = (univ : Set (Point d)) ×ˢ Ici 0 := by ext x; simp [cylinder]
    rw [hc]
    exact (uniqueDiffOn_univ.prod (uniqueDiffOn_Ici (0 : ℝ))) z ⟨mem_univ _, ht⟩
  have h₂ := (smoothAt hv (z := z) ht).differentiableAt (by simp)
  have h₃ : DifferentiableAt ℝ (fun y => v (y + e)) z :=
    ((smoothAt hv hz').differentiableAt (by simp)).comp z (differentiableAt_id.add_const _)
  have h := fderivWithin_congr' (𝕜 := ℝ) he (show z ∈ cylinder d from ht)
  rw [h₃.fderivWithin hu, h₂.fderivWithin hu, fderiv_comp_add_right] at h
  simpa [z, e] using congrArg (fun L : CArg d →L[ℝ] E => L a) h

private theorem slice_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : CArg d → E} (hv : SmoothNear (cylinder d) v)
    (hp : ∀ t ≥ 0, Periodic (fun θ => v (θ, t))) {t : ℝ} (ht : 0 ≤ t) :
    TorusSmooth (fun θ => v (θ,t)) := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun θ => ?_, hp t ht⟩
  exact (smoothAt hv ht).comp θ (contDiffAt_id.prodMk contDiffAt_const)

private theorem time_hasDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : CArg d → E} (hv : SmoothNear (cylinder d) v) (θ : Point d) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => v (θ, s)) (fderiv ℝ v (θ, t) (0, 1)) t := by
  have h : HasDerivAt (fun s : ℝ => (θ, s)) (0, 1) t :=
    (hasDerivAt_const t θ).prodMk (hasDerivAt_id t)
  exact ((smoothAt hv ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t h

private theorem cell_measurable : MeasurableSet (cell d) := by
  rw [show cell d = ⋂ i : Fin d, {x : Point d | x i ∈ Ico (0 : ℝ) 1} by
    ext x; simp [cell]]
  exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage
    (PiLp.continuous_apply 2 _ i).measurable

private theorem phase_fderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : CArg d → E} (hv : SmoothNear (cylinder d) v) (θ a : Point d) {t : ℝ} (ht : 0 ≤ t) :
    fderiv ℝ (fun x => v (x, t)) θ a = fderiv ℝ v (θ,t) (a, 0) := by
  let L := (ContinuousLinearMap.id ℝ (Point d)).prod
    (0 : Point d →L[ℝ] ℝ)
  have hL : HasFDerivAt (fun x : Point d => (x, t)) L θ :=
    (hasFDerivAt_id θ).prodMk (hasFDerivAt_const t θ)
  exact congrArg (fun D : Point d →L[ℝ] E => D a)
    (((smoothAt hv (z := (θ,t)) ht).differentiableAt (by simp)).hasFDerivAt.comp θ hL).fderiv

private def cellBox (d : ℕ) : Set (Point d) :=
  (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)) ⁻¹' (univ.pi fun _ => Icc (0 : ℝ) 1)

private theorem compact_cellBox : IsCompact (cellBox d) :=
  (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).isCompact_preimage.mpr
    (isCompact_univ_pi fun _ => isCompact_Icc)

private theorem cell_subset_box : cell d ⊆ cellBox d :=
  fun _ hx => mem_univ_pi.mpr fun i => Ico_subset_Icc_self (hx i)

private theorem integral_compact_depth {f : CArg d → ℝ} (hc : ContinuousOn f (cylinder d)) {R : ℝ}
    (hR : ∀ θ t, R < t → f (θ,t) = 0) : Integrable f (cylinderMeasure d) := by
  rw [cylinderMeasure, torus, Measure.prod_restrict, ← Measure.volume_eq_prod]
  let K := cellBox d ×ˢ Icc (0 : ℝ) R
  have hK : IsCompact K := compact_cellBox.prod isCompact_Icc
  have hc' : ContinuousOn f K := hc.mono fun _ hz => hz.2.1
  refine ((hc'.integrableOn_compact hK).mono_measure Measure.restrict_le_self)
    |>.integrable_of_ae_notMem_eq_zero ?_
  filter_upwards [ae_restrict_mem (cell_measurable.prod measurableSet_Ioi)] with z hz hnot
  exact hR _ _ (lt_of_not_ge fun ht => hnot ⟨cell_subset_box hz.1, hz.2.le, ht⟩)

private theorem fderiv_zero_above {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : CArg d → E} {R : ℝ} (hR : ∀ θ t, R ≤ t → v (θ,t) = 0) {z : CArg d} (hz : R < z.2) : fderiv ℝ v z = 0 := by
  have he : v =ᶠ[𝓝 z] 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hz] with y hy
    exact hR y.1 y.2 hy.le
  simp only [he.fderiv_eq, fderiv_zero, Pi.zero_apply]

private theorem phase_ibp {u v : LiftFunction d m} (hu : SmoothNear (cylinder d) u) (hv : SmoothNear (cylinder d) v)
    (hup : ∀ t ≥ 0, Periodic (fun θ => u (θ,t))) (hvp : ∀ t ≥ 0, Periodic (fun θ => v (θ,t)))
    {t : ℝ} (ht : 0 ≤ t) (a : Point d) : (∫ θ, (inner ℝ (fderiv ℝ u (θ,t) (a,0)) (v (θ,t)) +
      inner ℝ (u (θ,t)) (fderiv ℝ v (θ,t) (a,0))) ∂torus d) = 0 := by
  classical
  have hb : ∑ i, a i • basis i = a := by
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, basis]
      using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr a
  have hd {w : LiftFunction d m} (hw : SmoothNear (cylinder d) w) (θ : Point d) :
      fderiv ℝ w (θ,t) (a,0) =
      ∑ i, a i • derivCoord i (fun x => w (x,t)) θ := by
    rw [← phase_fderiv hw θ a ht]
    conv_lhs => rw [← hb, map_sum]
    simp only [map_smul, derivCoord]
  have hI := TorusInnerIBP.proof d m _ _ (slice_smooth hu hup ht) (slice_smooth hv hvp ht)
  simp only [hd hu, hd hv, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  simp_rw [← Finset.sum_add_distrib, ← mul_add]
  rw [integral_finsetSum _ (fun i _ => show Integrable (fun x => a i * (inner ℝ (derivCoord i (fun y => u (y,t)) x) (v (x,t)) +
      inner ℝ (u (x,t)) (derivCoord i (fun y => v (y,t)) x))) (torus d) from
      ((hI i).1.add (hI i).2.1).const_mul (a i))]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_const_mul, integral_add (hI i).1 (hI i).2.1, (hI i).2.2, neg_add_cancel, mul_zero]

private theorem compact_depth_ibp {u v : LiftFunction d m}
    (hu : SmoothNear (cylinder d) u) (hv : SmoothNear (cylinder d) v) (hup : ∀ t ≥ 0, Periodic (fun θ => u (θ,t)))
    (hvp : ∀ t ≥ 0, Periodic (fun θ => v (θ,t))) {R : ℝ} (hR : ∀ θ t, R ≤ t → v (θ,t) = 0) (a : Point d) (b : ℝ) :
    (∫ z, (inner ℝ (fderiv ℝ u z (a,b)) (v z) +
      inner ℝ (u z) (fderiv ℝ v z (a,b))) ∂cylinderMeasure d) =
      -(b * ∫ θ, inner ℝ (u (θ,0)) (v (θ,0)) ∂torus d) := by
  let J := fun c : CArg d => fun z =>
    inner ℝ (fderiv ℝ u z c) (v z) + inner ℝ (u z) (fderiv ℝ v z c)
  have hI (c : CArg d) : Integrable (J c) (cylinderMeasure d) := by
    apply integral_compact_depth (R := R)
    · intro z hz
      exact (((smoothAt (smoothDirection hu c) hz).continuousAt.inner
        (smoothAt hv hz).continuousAt).add ((smoothAt hu hz).continuousAt.inner
        (smoothAt (smoothDirection hv c) hz).continuousAt)).continuousWithinAt
    · intro θ t ht
      simp [J, hR θ t ht.le, fderiv_zero_above hR (z := (θ,t)) ht]
  have hsplit : J (a,b) = J (a,0) + b • J (0,1) := by
    funext z
    rw [show ((a,b) : CArg d) = (a,0) + b • ((0,1) : CArg d) by ext <;> simp]
    simp only [J, map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  change (∫ z, J (a,b) z ∂cylinderMeasure d) = _
  rw [hsplit]
  change (∫ z, J (a,0) z + (b • J (0,1)) z ∂cylinderMeasure d) = _
  rw [integral_add (hI _) ((hI (0,1)).smul b)]
  simp only [Pi.smul_apply, integral_smul]
  have hphase : (∫ z, J (a,0) z ∂cylinderMeasure d) = 0 := by
    rw [cylinderMeasure, integral_prod_symm _ (hI _)]
    exact integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
      phase_ibp hu hv hup hvp ht.le a)
  have hvert : (∫ z, J (0,1) z ∂cylinderMeasure d) =
      -(∫ θ, inner ℝ (u (θ,0)) (v (θ,0)) ∂torus d) := by
    rw [cylinderMeasure, integral_prod _ (hI _), ← integral_neg]
    apply integral_congr_ae
    filter_upwards [(hI (0,1)).prod_right_ae] with θ hθ
    have hh (s : ℝ) (hs : s ∈ Ici (0 : ℝ)) :
        HasDerivAt (fun t => inner ℝ (u (θ,t)) (v (θ,t))) (J (0,1) (θ,s)) s := by
      simpa only [J, add_comm] using (time_hasDeriv hu θ hs).inner ℝ (time_hasDeriv hv θ hs)
    have hlim : Tendsto (fun s => inner ℝ (u (θ,s)) (v (θ,s))) atTop (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop R] with t ht
      simp [hR θ t ht]
    simpa only [zero_sub] using integral_Ioi_of_hasDerivAt_of_tendsto' hh hθ hlim
  rw [hphase, hvert, zero_add, smul_eq_mul, mul_neg]

private theorem test_pair_integrable {u v : LiftFunction d m}
    (hu : SmoothNear (cylinder d) u) (hv : SmoothNear (cylinder d) v) {R : ℝ} (hR : ∀ θ t, R < t → v (θ,t) = 0) :
    Integrable (fun z => inner ℝ (u z) (v z)) (cylinderMeasure d) :=
  integral_compact_depth
    (fun z hz => ((smoothAt hu hz).continuousAt.inner (smoothAt hv hz).continuousAt).continuousWithinAt)
    (fun θ t ht => by rw [hR θ t ht, inner_zero_right])

private theorem test_gradient_ibp {n : Point d} {bc : BoundaryCondition}
    {Q : Fin d → LiftFunction d m} {v : LiftFunction d m} (hQ : ∀ i, SmoothNear (cylinder d) (Q i) ∧
      ∀ t ≥ 0, Periodic (fun θ => Q i (θ,t))) (hv : LiftTest bc v) :
    Integrable (fun θ => inner ℝ (∑ i, n i • Q i (θ,0)) (v (θ,0))) (torus d) ∧
    Integrable (fun z => ∑ i, inner ℝ (Q i z) (liftDeriv n i v z)) (cylinderMeasure d) ∧
    (∫ z, ∑ i, inner ℝ (Q i z) (liftDeriv n i v z) ∂cylinderMeasure d) =
      -(∫ z, inner ℝ (∑ i, liftDeriv n i (Q i) z) (v z) ∂cylinderMeasure d) +
        ∫ θ, inner ℝ (∑ i, n i • Q i (θ,0)) (v (θ,0)) ∂torus d := by
  classical
  obtain ⟨R, hR⟩ := hv.2.2.1
  let U := fun i z => inner ℝ (liftDeriv n i (Q i) z) (v z)
  let V := fun i z => inner ℝ (Q i z) (liftDeriv n i v z)
  have hU (i) : Integrable (U i) (cylinderMeasure d) :=
    test_pair_integrable (smoothDirection (hQ i).1 _) hv.1 fun θ t ht => hR θ t ht.le
  have hV (i) : Integrable (V i) (cylinderMeasure d) :=
    test_pair_integrable (R := R) (hQ i).1 (smoothDirection hv.1 _) fun θ t ht => by
      simp [liftDeriv, fderiv_zero_above hR (z := (θ,t)) ht]
  have hface (i) : Integrable (fun θ => n i * inner ℝ (Q i (θ,0)) (v (θ,0))) (torus d) := by
    have hs := slice_smooth (hQ i).1 (hQ i).2 (t := 0) le_rfl
    have hs' := slice_smooth hv.1 hv.2.1 (t := 0) le_rfl
    have hc : Continuous (fun θ => inner ℝ (Q i (θ,0)) (v (θ,0))) := hs.1.continuous.inner hs'.1.continuous
    have hi : Integrable (fun θ => inner ℝ (Q i (θ,0)) (v (θ,0))) (torus d) :=
      (hc.continuousOn.integrableOn_compact compact_cellBox).mono_set cell_subset_box
    exact hi.const_mul _
  simp only [sum_inner, real_inner_smul_left]
  refine ⟨integrable_finsetSum _ (fun i _ => hface i),
    integrable_finsetSum _ (fun i _ => hV i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hV i), integral_finsetSum _ (fun i _ => hU i),
    integral_finsetSum _ (fun i _ => hface i), ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h := compact_depth_ibp (hQ i).1 hv.1 (hQ i).2 hv.2.1 hR (project n (basis i)) (-n i)
  change (∫ z, U i z + V i z ∂cylinderMeasure d) = _ at h
  rw [integral_add (hU i) (hV i), neg_mul, neg_neg] at h
  rw [integral_const_mul]
  linarith

private theorem flux_regular {a : Point d → ℝ} (ha : ContDiff ℝ ∞ a) (hap : Periodic a)
    {n : Point d} {v : LiftFunction d 1} (hv : LiftClass n v) (i : Fin d) :
    SmoothNear (cylinder d) (liftFlux (Kink.isotropic a) n v i) ∧
      ∀ t ≥ 0, Periodic (fun θ => liftFlux (Kink.isotropic a) n v i (θ,t)) := by
  have he : liftFlux (Kink.isotropic a) n v i =
      fun z => a (z.1 - z.2 • n) • liftDeriv n i v z :=
    funext (scalar_flux a n v i)
  rw [he]
  constructor
  · obtain ⟨U, hU, hsub, hD⟩ := smoothDirection hv.1 (project n (basis i), -n i)
    have hs : ContDiff ℝ ∞ (fun z : CArg d => z.1 - z.2 • n) := by fun_prop
    exact ⟨U, hU, hsub, (ha.comp hs).contDiffOn.smul hD⟩
  · intro t ht θ k
    have he' : θ + lattice k - t • n = (θ - t • n) + lattice k := by abel
    simp only [he', hap (θ - t • n) k]
    exact congrArg (a (θ - t • n) • ·) (periodicDirection hv.1 hv.2.1
      (project n (basis i), -n i) t ht θ k)

/-- SZ17 L570–585. Compact-depth testing preserves the
outward bottom flux, as in SZ16 L851. -/
public theorem KinkCompactGreen.proof : KinkCompactGreen.Stmt := by
  intro d a ha hap n v w hv hw he
  let Q := liftFlux (Kink.isotropic a) n v
  obtain ⟨hf, hi, h⟩ := test_gradient_ibp (n := n) (Q := Q)
    (flux_regular ha hap hv) hw
  have hzero : (∫ z, inner ℝ (∑ i, liftDeriv n i (Q i) z) (w z)
      ∂cylinderMeasure d) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [depth_ae (d := d)] with z hz
    rw [show (∑ i, liftDeriv n i (Q i) z) = 0 from he z.1 z.2 hz, inner_zero_left, Pi.zero_apply]
  have hface (θ : Point d) :
      inner ℝ (∑ i, n i • Q i (θ,0)) (w (θ,0)) = Kink.face a n v θ * w (θ,0) 0 :=
    scalar_inner _ _
  have hbulk (z : CArg d) :
      (∑ i, inner ℝ (Q i z) (liftDeriv n i w z)) =
      a (z.1 - z.2 • n) * inner ℝ (Kink.grad n v z) (Kink.grad n w z) :=
    bulk_scalar a n v w z
  simp only [hzero, neg_zero, zero_add, hface, hbulk] at h
  exact ⟨hf.congr (ae_of_all _ hface), hi.congr (ae_of_all _ hbulk), h⟩

end BoundaryLayers
