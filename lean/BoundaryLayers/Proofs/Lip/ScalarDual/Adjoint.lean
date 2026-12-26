/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lip.Dual
public import BoundaryLayers.Statements.Lip.Bridge
import BoundaryLayers.Proofs.Found.ConvexPoincareAndHardy.Main
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.Main
import BoundaryLayers.Proofs.Found.EnergyRepresentativesAndTesting.Main
import BoundaryLayers.Proofs.Found.LocalizedScalarAndFluxLoads.Main
import BoundaryLayers.Proofs.Found.CoerciveGradientSpaceSolve.EnergySolve
import BoundaryLayers.Proofs.Found.SmoothAndCompactEnergyDensity.Main
import BoundaryLayers.Proofs.Cell.CellColumns.CellColumns
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Compensated scalar sources by dipole duality, PROOF §3.3.
The volume estimate replaces the scalar-source use of SZ16 L454–477. -/

open MeasureTheory MeasureTheory.Measure Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

/-- The bump has a full plateau and its closed support lies strictly inside the test ball. -/
public def scalarDualBump (z : Point d) {b : ℝ} (hb : 0 < b) : ContDiffBump z where
  rIn := b / 4
  rOut := b / 2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

public theorem scalarDualBump_support (z : Point d) {b : ℝ} (hb : 0 < b) :
    tsupport ((scalarDualBump z hb).normed volume) ⊆ Metric.ball z b := by
  rw [ContDiffBump.tsupport_normed_eq]
  exact Metric.closedBall_subset_ball (by change b / 2 < b; linarith)

public theorem scalarDualBump_mass {Ω : Domain d} (z : Point d) {b : ℝ} (hb : 0 < b)
    (hsub : Metric.ball z b ⊆ Ω.interior) :
    (∫ x, (scalarDualBump z hb).normed volume x ∂bulk Ω) = 1 := by
  rw [bulk, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact ContDiffBump.integral_normed _
  · intro x hx
    exact image_eq_zero_of_notMem_tsupport (fun hm =>
      hx (hsub (scalarDualBump_support z hb hm)))

private theorem realClosedBall [Nontrivial (Point d)] {z : Point d} {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall z r) =
      r ^ d * volume.real (Metric.ball (0 : Point d) 1) := by
  simp only [Measure.real_def]
  rw [Measure.addHaar_closedBall_eq_addHaar_ball, Measure.addHaar_ball _ _ hr,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]

private theorem scalarBumpBound (hd : 2 ≤ d) :
    ∃ B > (0 : ℝ), ∀ (z : Point d) (b : ℝ) (hb : 0 < b) (x : Point d),
      (scalarDualBump z hb).normed volume x ≤ B * b ^ (-(d : ℝ)) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  let V := volume.real (Metric.ball (0 : Point d) 1)
  have hV : 0 < V := ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).ne' (measure_ball_lt_top (μ := volume)).ne
  refine ⟨4 ^ d / V, by positivity, fun z b hb x => ?_⟩
  calc
    _ ≤ 1 / volume.real (Metric.closedBall z (b / 4)) :=
      (scalarDualBump z hb).normed_le_div_measure_closedBall_rIn volume x
    _ = 4 ^ d / V * b ^ (-(d : ℝ)) := by
      rw [realClosedBall (by positivity), Real.rpow_neg hb.le, Real.rpow_natCast, div_pow]
      change 1 / (b ^ d / 4 ^ d * V) = 4 ^ d / V * (b ^ d)⁻¹
      field_simp

public theorem scalarDualMollifier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hd : 2 ≤ d) :
    ∃ B > (0 : ℝ), ∀ (Ω : Domain d) (z : Point d) (b : ℝ) (hb : 0 < b)
      (e : E), ‖e‖ = 1 → Metric.ball z b ⊆ Ω.interior →
      let G := fun x => (scalarDualBump z hb).normed volume x • e
      ContDiff ℝ ∞ G ∧ tsupport G ⊆ Metric.ball z b ∧ MemLp G 2 (bulk Ω) ∧
        MemLp G 1 (bulk Ω) ∧ normLp 1 (bulk Ω) G = 1 ∧
        normLp 2 (bulk Ω) G ≤ B * b ^ (-(d : ℝ) / 2) := by
  obtain ⟨B, hB, hbnd⟩ := scalarBumpBound hd
  refine ⟨Real.sqrt B, Real.sqrt_pos.mpr hB, ?_⟩
  intro Ω z b hb e he hsub G
  let η := (scalarDualBump z hb).normed volume
  have hc : ContDiff ℝ ∞ G := (scalarDualBump z hb).contDiff_normed.smul contDiff_const
  have hs : tsupport G ⊆ tsupport η := closure_mono fun x hx hz => hx (by change η x • e = 0; rw [hz, zero_smul])
  have hcompact : HasCompactSupport G :=
    ((scalarDualBump z hb).hasCompactSupport_normed (μ := volume)).of_isClosed_subset
      isClosed_closure hs
  have h2 : MemLp G 2 (bulk Ω) :=
    (hc.continuous.memLp_of_hasCompactSupport (μ := volume) hcompact).restrict _
  have h1 : MemLp G 1 (bulk Ω) :=
    (hc.continuous.memLp_of_hasCompactSupport (μ := volume) hcompact).restrict _
  have hn (x : Point d) : ‖G x‖ = η x := by
    change ‖η x • e‖ = η x
    rw [norm_smul, he, mul_one, Real.norm_eq_abs,
      abs_of_nonneg ((scalarDualBump z hb).nonneg_normed x)]
  have hmass : (∫ x, η x ∂bulk Ω) = 1 := scalarDualBump_mass z hb hsub
  refine ⟨hc, hs.trans (scalarDualBump_support z hb), h2, h1, ?_, ?_⟩
  · simpa only [normLp, show exponent 1 = 1 by norm_num [exponent],
      lpNorm_one_eq_integral_norm h1.aestronglyMeasurable, hn]
      using hmass
  have hη : Integrable η (bulk Ω) := (scalarDualBump z hb).integrable_normed.integrableOn
  have hsq : (∫ x, η x ^ (2 : ℕ) ∂bulk Ω) ≤ B * b ^ (-(d : ℝ)) := by
    calc
      _ ≤ ∫ x, (B * b ^ (-(d : ℝ))) * η x ∂bulk Ω := by
        apply integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) (hη.const_mul _)
        exact ae_of_all _ fun x => by
          change η x ^ 2 ≤ _
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right (hbnd z b hb x)
            ((scalarDualBump z hb).nonneg_normed x)
      _ = _ := by rw [integral_const_mul, hmass, mul_one]
  have hsqrt : normLp 2 (bulk Ω) G =
      Real.sqrt (∫ x, η x ^ (2 : ℕ) ∂bulk Ω) := by
    rw [normLp, show exponent 2 = 2 by norm_num [exponent],
      lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) h2.aestronglyMeasurable]
    norm_num [hn, Real.sqrt_eq_rpow, Real.rpow_natCast]
  calc
    _ ≤ Real.sqrt (B * b ^ (-(d : ℝ))) := hsqrt.trans_le (Real.sqrt_le_sqrt hsq)
    _ = _ := by
      rw [Real.sqrt_mul hB.le]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hb.le]
      congr 1
      ring

private theorem l2Pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure (Point d)} {f v : Point d → E}
    (hf : MemLp f 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun x => inner ℝ (f x) (v x)) μ ∧
      |∫ x, inner ℝ (f x) (v x) ∂μ| ≤ normLp 2 μ f * normLp 2 μ v := by
  have h := hf.coeFn_toLp.comp₂ (inner ℝ) hv.coeFn_toLp
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) _ _).congr h, ?_⟩
  rw [← integral_congr_ae h, ← L2.inner_def]
  simpa [Lp.norm_toLp, normLp, exponent, lpNorm] using
    abs_real_inner_le_norm (hf.toLp f) (hv.toLp v)

private theorem l1OfL2 {E : Type*} [NormedAddCommGroup E] {μ : Measure (Point d)}
    [IsFiniteMeasure μ] {v : Point d → E} (hv : MemLp v 2 μ) :
    (∫ x, ‖v x‖ ∂μ) ≤ normLp 2 μ v * Real.sqrt (μ.real univ) := by
  have h := (l2Pair hv.norm (memLp_const (1 : ℝ))).2
  rw [show (fun x => inner ℝ ‖v x‖ (1 : ℝ)) = (fun x => ‖v x‖) by
    funext x; simp] at h
  have hn : normLp 2 μ (fun x => ‖v x‖) = normLp 2 μ v := by
    simp only [normLp, ← toReal_eLpNorm, eLpNorm_norm _ hv.aestronglyMeasurable]
  rw [abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)), hn] at h
  have hc : normLp 2 μ (fun _ => (1 : ℝ)) = Real.sqrt (μ.real univ) := by
    by_cases hμ : μ = 0
    · simp [hμ, normLp, Measure.real_def]
    rw [normLp, show exponent 2 = 2 by norm_num [exponent], lpNorm_const (by norm_num) hμ]
    norm_num [Real.sqrt_eq_rpow, Measure.real_def]
  rwa [hc] at h

private theorem normLp_restrict_le {E : Type*} [NormedAddCommGroup E] {U D : Set (Point d)}
    (hsub : U ⊆ D) {f : Point d → E} (hf : MemLp f 2 (volume.restrict D)) :
    normLp 2 (volume.restrict U) f ≤ normLp 2 (volume.restrict D) f := by
  simpa only [normLp, ← toReal_eLpNorm, show exponent 2 = 2 by norm_num [exponent]] using
    ENNReal.toReal_mono hf.eLpNorm_ne_top
      (eLpNorm_mono_measure f (Measure.restrict_mono_set volume hsub))

private theorem smoothNear_grad {D : Set (Point d)} {v : Field d m}
    (hv : SmoothNear D v) : SmoothNear D (gradVec v) := by
  obtain ⟨U, hU, hsub, h⟩ := hv
  refine ⟨U, hU, hsub, contDiffOn_euclidean.mpr ?_⟩
  rintro ⟨i, α⟩
  exact contDiffOn_euclidean.mp
    ((h.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const) α

private theorem smoothNear_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (Point d)} {f : Point d → E} (hf : SmoothNear U f) : ContinuousOn f U := by
  obtain ⟨V, _, hUV, hV⟩ := hf
  exact hV.continuousOn.mono hUV

private theorem interiorOpen (Ω : Domain d) : IsOpen Ω.interior := by
  obtain ⟨ρ, hs, hΩ, _⟩ := Ω.definingFunction
  rw [hΩ]
  exact isOpen_lt hs.continuous continuous_const

private theorem wholeWeak {Ω : Domain d} {u : Field d m} {W : FluxField d m}
    (hu : LocalEnergyRepresentative .conormal Ω.interior u W) :
    HasWeakGradientOn Ω.interior u W := by
  obtain ⟨r, hr, hcover⟩ := Ω.bounded.subset_ball_lt 0 0
  simpa only [inter_eq_left.mpr hcover] using (hu 0 r hr).1

/-- The compact primal dipole flux can be paired directly against the supplied weak gradient. -/
private theorem compactFluxPair {Ω : Domain d} {u : Field d m} {W G : FluxField d m}
    (hu : HasWeakGradientOn Ω.interior u W) (hG : ContDiff ℝ ∞ G)
    (hc : HasCompactSupport G) (hs : tsupport G ⊆ Ω.interior) :
    Integrable (fun x => inner ℝ (fluxDiv G x) (u x)) (bulk Ω) ∧
      (∫ x, inner ℝ (-fluxDiv G x) (u x) ∂bulk Ω) =
        ∫ x, inner ℝ (G x) (W x) ∂bulk Ω := by
  let row (i : Fin d) (x : Point d) := fluxRow G i x
  have hrow (i : Fin d) : EnergyTest .dirichlet Ω.interior (row i) := by
    have hsup : tsupport (row i) ⊆ tsupport G := closure_mono fun x hx hg => by
      exact hx (by simp [row, fluxRow, vec, show G x = 0 from hg, Pi.zero_def])
    exact ⟨contDiff_euclidean.mpr (fun α => contDiff_euclidean.mp hG (i, α)),
      hc.of_isClosed_subset (isClosed_tsupport _) hsup, fun _ => hsup.trans hs⟩
  have hweak (i : Fin d) := hu.2.2 i (row i) (hrow i)
  have hleft (x : Point d) : inner ℝ (fluxDiv G x) (u x) =
      ∑ i, inner ℝ (u x) (derivCoord i (row i) x) := by
    rw [real_inner_comm, fluxDiv, inner_sum]
  have hright (x : Point d) : inner ℝ (G x) (W x) =
      ∑ i, inner ℝ (fluxRow W i x) (row i x) := by
    rw [real_inner_comm]
    simp only [row, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fintype.sum_prod_type, fluxRow, vec]
  refine ⟨?_, ?_⟩
  · simp_rw [hleft]
    exact integrable_finsetSum _ fun i _ => (hweak i).1
  · simp_rw [inner_neg_left, hleft, hright]
    simp only [bulk]
    rw [integral_neg, integral_finsetSum _ (fun i _ => (hweak i).1),
      integral_finsetSum _ (fun i _ => (hweak i).2.1)]
    simp_rw [(hweak _).2.2, Finset.sum_neg_distrib, neg_neg]

private theorem bulkClass (Ω : Domain d) : InDomainClass Ω Ω.interior Ω.normal := by
  refine Or.inl ⟨1, le_rfl, 0, ?_, ?_⟩
  · simp [dilatedDomain]
  · intro x _
    simp

private theorem bulkFinite (Ω : Domain d) : IsFiniteMeasure (bulk Ω) :=
  isFiniteMeasure_restrict.mpr Ω.bounded.measure_lt_top.ne

private theorem realBulkPos (Ω : Domain d) : 0 < (bulk Ω).real univ := by
  rw [bulk, measureReal_restrict_apply_univ]
  exact ENNReal.toReal_pos ((interiorOpen Ω).measure_pos volume Ω.nonempty).ne'
    Ω.bounded.measure_lt_top.ne

private theorem bulkRadius (Ω : Domain d) : ∃ R > (0 : ℝ),
    ∀ z ∈ closure Ω.interior, closure Ω.interior ⊆ Metric.ball z R := by
  obtain ⟨r, hr, hcover⟩ := Ω.bounded.closure.subset_ball_lt 0 0
  refine ⟨2 * r, by positivity, ?_⟩
  intro z hz y hy
  exact Metric.mem_ball.mpr ((dist_triangle_right y z 0).trans_lt
    (by linarith [Metric.mem_ball.mp (hcover hz), Metric.mem_ball.mp (hcover hy)]))

private theorem centerMean (Ω : Domain d) {v : Field d m} (hv : Integrable v (bulk Ω)) :
    (∫ x, (v x - volumeMean Ω.interior v) ∂bulk Ω) = 0 := by
  let _ := bulkFinite Ω
  rw [integral_sub hv (integrable_const _), integral_const, volumeMean]
  have hm : (bulk Ω).real univ = (volume Ω.interior).toReal :=
    measureReal_restrict_apply_univ _
  change (∫ x, v x ∂bulk Ω) -
    (bulk Ω).real univ • (volume Ω.interior).toReal⁻¹ • (∫ x, v x ∂bulk Ω) = 0
  rw [← hm, smul_smul, mul_inv_cancel₀ (realBulkPos Ω).ne', one_smul, sub_self]

private theorem compensate_pair (Ω : Domain d) {F ξ : Field d m}
    (hF : MemLp F 2 (bulk Ω)) (hξ : MemLp ξ 2 (bulk Ω))
    (hmean : (∫ x, ξ x ∂bulk Ω) = 0) :
    (∫ x, inner ℝ (F x - volumeMean Ω.interior F) (ξ x) ∂bulk Ω) =
      ∫ x, inner ℝ (F x) (ξ x) ∂bulk Ω := by
  let _ := bulkFinite Ω
  simp_rw [inner_sub_left]
  rw [integral_sub (l2Pair hF hξ).1 ((hξ.integrable (by norm_num)).const_inner _),
    integral_inner (hξ.integrable (by norm_num)), hmean, inner_zero_right, sub_zero]

/-- A translated ball of the same volume supplies the reference mean for the dipole core. -/
private theorem interiorDipoleCore (hd : 2 ≤ d) (Ω : Domain d) {K : ℝ} (hK : 4 ≤ K)
    {C B : ℝ} (hC : 0 < C) (hB : 0 < B) :
    ∃ L > (0 : ℝ), ∀ (z : Point d) (b : ℝ) (_ : 0 < b) (ξ : Field d m) (c : Value m),
      Metric.ball z (3 * K * b) ⊆ Ω.interior →
      SmoothNear (closure Ω.interior) ξ →
      MemLp (gradVec ξ) 2 (bulk Ω) →
      normLp 2 (bulk Ω) (gradVec ξ) ≤ B * b ^ (-(d : ℝ) / 2) →
      (∀ y ∈ Ω.interior, K * b ≤ dist z y →
        ‖ξ y - c‖ ≤ C * dist z y ^ (1 - (d : ℝ))) →
      (∫ y in Metric.ball z (K * b), ‖ξ y - c‖) ≤ L * b := by
  obtain ⟨P, hP, hpoincare⟩ := ConvexMeanPoincare.proof hd
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  let e : Point d := EuclideanSpace.single (Classical.choice ‹Nonempty (Fin d)›) 1
  have he : ‖e‖ = 1 := by simp [e]
  let V₀ := volume.real (Metric.ball (0 : Point d) 1)
  have hV₀ : 0 < V₀ :=
    ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume
      (Metric.nonempty_ball.mpr zero_lt_one)).ne' measure_ball_lt_top.ne
  let D₀ := 2 * P * (6 * K) * B * Real.sqrt (V₀ * (3 * K) ^ d)
  refine ⟨D₀ + V₀ * C * K, by dsimp [D₀]; positivity, ?_⟩
  intro z b hb ξ c hsub hs hgrad hbnd hfar
  let r := K * b
  have hr : 0 < r := by dsimp [r]; positivity
  let w := z + (2 * r) • e
  let U := Metric.ball z (K * b)
  let V := Metric.ball w (K * b)
  let S := Metric.ball z (3 * K * b)
  let μ := (volume : Measure (Point d)).restrict S
  have hU : U ⊆ S := Metric.ball_subset_ball (by nlinarith)
  have hw : dist z w = 2 * r := by
    rw [dist_comm, dist_eq_norm]
    change ‖z + (2 * r) • e - z‖ = 2 * r
    rw [add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)]
  have hV : V ⊆ S := by
    intro y hy
    have h := Metric.mem_ball.mp hy
    apply Metric.mem_ball.mpr
    linarith [dist_triangle_right y z w]
  have hsep (y : Point d) (hy : y ∈ V) : r ≤ dist z y := by
    have h := Metric.mem_ball.mp hy
    change K * b ≤ dist z y
    linarith [dist_triangle z y w]
  have hvol (x : Point d) {R : ℝ} (hR : 0 < R) :
      volume.real (Metric.ball x R) = R ^ d * V₀ := by
    simp [V₀, Measure.real_def, Measure.addHaar_ball _ _ hR.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hR.le _)]
  have hUV : volume.real U = volume.real V := (hvol z hr).trans (hvol w hr).symm
  have hp := hpoincare S (6 * K * b) Metric.isOpen_ball
    (Metric.nonempty_ball.mpr (by positivity)) (convex_ball ..) (by positivity)
    (fun x hx y hy => (dist_triangle_right x y z).trans (by
      linarith [Metric.mem_ball.mp hx, Metric.mem_ball.mp hy])) ξ (by
        obtain ⟨O, hO, hOS, hξ⟩ := hs
        exact ⟨O, hO, (closure_mono hsub).trans hOS, hξ⟩)
  let t := volumeMean S ξ
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hdev : MemLp (fun y => ξ y - t) 2 μ := by
    simpa [μ, exponent] using hp.2.2.1
  have hdevI : Integrable (fun y => ‖ξ y - t‖) μ := (hdev.integrable (by norm_num)).norm
  have hn : (∫ y, ‖ξ y - t‖ ∂μ) ≤
      P * (6 * K * b) * (B * b ^ (-(d : ℝ) / 2)) * Real.sqrt (volume.real S) := by
    have hn₀ := l1OfL2 hdev
    have hn₁ := hp.2.2.2
    change normLp 2 μ (fun y => ξ y - t) ≤ _ at hn₁
    have hdom := (normLp_restrict_le hsub hgrad).trans hbnd
    rw [show μ.real univ = volume.real S from measureReal_restrict_apply_univ _] at hn₀
    exact hn₀.trans (mul_le_mul_of_nonneg_right
      (hn₁.trans (mul_le_mul_of_nonneg_left hdom (by positivity))) (by positivity))
  have hdOn {T : Set (Point d)} (hTS : T ⊆ S) :
      IntegrableOn (fun y => ‖ξ y - t‖) T :=
    hdevI.mono_measure (Measure.restrict_mono_set volume hTS)
  have hXOn {T : Set (Point d)} (hTS : T ⊆ S) :
      IntegrableOn (fun y => ‖ξ y - c‖) T := by
    have hξ := hp.1.mono_measure (Measure.restrict_mono_set volume hTS)
    have : IsFiniteMeasure (volume.restrict T) :=
      isFiniteMeasure_restrict.mpr (measure_mono hTS |>.trans_lt measure_ball_lt_top).ne
    exact (hξ.sub (integrable_const c)).norm
  have hmass {T : Set (Point d)} (hTS : T ⊆ S) :
      (∫ y in T, ‖ξ y - t‖) ≤ ∫ y, ‖ξ y - t‖ ∂μ :=
    setIntegral_mono_set hdevI (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ hTS)
  have hconst (T : Set (Point d)) : (∫ _ in T, ‖t - c‖) = volume.real T * ‖t - c‖ :=
    setIntegral_const _
  have hnear : (∫ y in U, ‖ξ y - c‖) ≤
      (∫ y in U, ‖ξ y - t‖) + volume.real U * ‖t - c‖ := by
    rw [← hconst U, ← integral_add (hdOn hU) (integrableOn_const measure_ball_lt_top.ne)]
    exact integral_mono (hXOn hU) ((hdOn hU).add (integrableOn_const measure_ball_lt_top.ne))
      (fun y => by simpa only [sub_add_sub_cancel] using norm_add_le (ξ y - t) (t - c))
  have href : volume.real V * ‖t - c‖ ≤
      (∫ y in V, ‖ξ y - t‖) + (∫ y in V, ‖ξ y - c‖) := by
    rw [← hconst V, ← integral_add (hdOn hV) (hXOn hV)]
    exact integral_mono (integrableOn_const measure_ball_lt_top.ne) ((hdOn hV).add (hXOn hV))
      (fun y => by simpa only [sub_add_sub_cancel, norm_sub_rev t (ξ y)] using
        norm_add_le (t - ξ y) (ξ y - c))
  have htail : (∫ y in V, ‖ξ y - c‖) ≤ V₀ * C * K * b := by
    calc
      _ ≤ ∫ _ in V, C * r ^ (1 - (d : ℝ)) := by
        apply setIntegral_mono_on (hXOn hV) (integrableOn_const measure_ball_lt_top.ne)
          Metric.isOpen_ball.measurableSet
        exact fun y hy => (hfar y (hsub (hV hy)) (hsep y hy)).trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hr (hsep y hy) (by
              have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
              linarith)) hC.le)
      _ = _ := by
        rw [setIntegral_const, hvol w hr, smul_eq_mul]
        have hcanc : r ^ d * r ^ (1 - (d : ℝ)) = r := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hr, add_sub_cancel, Real.rpow_one]
        calc
          _ = V₀ * C * (r ^ d * r ^ (1 - (d : ℝ))) := by ring
          _ = _ := by rw [hcanc]; dsimp [r]; ring
  have hscale : 2 * (P * (6 * K * b) * (B * b ^ (-(d : ℝ) / 2)) *
      Real.sqrt (volume.real S)) = D₀ * b := by
    rw [hvol z (show 0 < 3 * K * b by positivity), mul_pow]
    have hsplit : Real.sqrt ((3 * K) ^ d * b ^ d * V₀) =
        Real.sqrt (V₀ * (3 * K) ^ d) * b ^ ((d : ℝ) / 2) := by
      rw [show (3 * K) ^ d * b ^ d * V₀ = (V₀ * (3 * K) ^ d) * b ^ d by ring,
        Real.sqrt_mul (by positivity), ← Real.rpow_natCast b, Real.sqrt_eq_rpow (b ^ (d : ℝ)),
        ← Real.rpow_mul hb.le]
      congr 2
      ring
    rw [hsplit]
    have hcanc : b ^ (-(d : ℝ) / 2) * b ^ ((d : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hb, show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    calc
      _ = D₀ * b * (b ^ (-(d : ℝ) / 2) * b ^ ((d : ℝ) / 2)) := by dsimp [D₀]; ring
      _ = _ := by rw [hcanc, mul_one]
  rw [hUV] at hnear
  linarith [hmass hU, hmass hV]

private theorem radialBulkBound (hd : 2 ≤ d) (Ω : Domain d) :
    ∃ J ≥ (0 : ℝ), ∀ z ∈ closure Ω.interior,
      Integrable (fun y => dist z y ^ (1 - (d : ℝ))) (bulk Ω) ∧
      (∫ y, dist z y ^ (1 - (d : ℝ)) ∂bulk Ω) ≤ J := by
  obtain ⟨R, _, hR⟩ := bulkRadius Ω
  let f : Point d → ℝ := fun y => ‖y‖ ^ (1 - (d : ℝ))
  have hf : IntegrableOn f (Metric.ball 0 R) := by
    have hd' : 1 ≤ Module.finrank ℝ (Point d) := by simp; omega
    refine integrableOn_ball_of_norm_le_rpow hd' (C := 1) (α := (d : ℝ) - 1)
      (by simp) (ae_of_all _ fun y => ?_) (measurable_norm.pow_const _).aestronglyMeasurable
    simp only [f, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul]
    rw [show -((d : ℝ) - 1) = 1 - (d : ℝ) by ring]
  let g := (Metric.ball (0 : Point d) R).indicator f
  have hg : Integrable g := (integrable_indicator_iff Metric.isOpen_ball.measurableSet).2 hf
  refine ⟨∫ y, g y, integral_nonneg (fun y => indicator_nonneg (fun _ _ => by
    dsimp [f]; positivity) y), fun z hz => ?_⟩
  let t : Point d → Point d := fun y => -z + y
  have ht := measurePreserving_add_left (volume : Measure (Point d)) (-z)
  have hg' : Integrable (g ∘ t) := ht.integrable_comp_of_integrable hg
  have he : EqOn (g ∘ t) (fun y => dist z y ^ (1 - (d : ℝ))) Ω.interior := by
    intro y hy
    have hnorm : ‖t y‖ = dist z y := by simp [t, dist_comm z y, dist_eq_norm, sub_eq_add_neg, add_comm]
    have hmem : t y ∈ Metric.ball 0 R := by
      simpa [Metric.mem_ball, hnorm, dist_comm z y] using
        Metric.mem_ball.mp (hR z hz (subset_closure hy))
    simp only [Function.comp_apply, g, indicator_of_mem hmem, f, hnorm]
  refine ⟨hg'.integrableOn.congr_fun he (interiorOpen Ω).measurableSet, ?_⟩
  calc
    _ = ∫ y, (g ∘ t) y ∂bulk Ω :=
      (setIntegral_congr_fun (interiorOpen Ω).measurableSet he).symm
    _ ≤ ∫ y, (g ∘ t) y :=
      setIntegral_le_integral hg' (ae_of_all _ fun y => indicator_nonneg
        (fun _ _ => by dsimp [f]; positivity) (t y))
    _ = _ := ht.integral_comp (MeasurableEquiv.addLeft (-z)).measurableEmbedding g

private theorem dipoleConstantBound (hd : 2 ≤ d) (Ω : Domain d) {K : ℝ} (hK : 4 ≤ K)
    {C B : ℝ} (hC : 0 < C) (hB : 0 < B) :
    ∃ L > (0 : ℝ), ∀ (z : Point d) (b : ℝ) (_ : 0 < b) (_ : b ≤ 1)
      (ξ : Field d m) (c : Value m),
      Metric.ball z (3 * K * b) ⊆ Ω.interior →
      SmoothNear (closure Ω.interior) ξ → Integrable ξ (bulk Ω) →
      (∫ y, ξ y ∂bulk Ω) = 0 →
      MemLp (gradVec ξ) 2 (bulk Ω) →
      normLp 2 (bulk Ω) (gradVec ξ) ≤ B * b ^ (-(d : ℝ) / 2) →
      (∀ y ∈ Ω.interior, K * b ≤ dist z y →
        ‖ξ y - c‖ ≤ C * dist z y ^ (1 - (d : ℝ))) → ‖c‖ ≤ L := by
  obtain ⟨L, hL, hcore⟩ := interiorDipoleCore (m := m) hd Ω hK hC hB
  obtain ⟨J, hJ, hrad⟩ := radialBulkBound hd Ω
  let V := (bulk Ω).real univ
  have hV : 0 < V := realBulkPos Ω
  let _ := bulkFinite Ω
  refine ⟨(L + C * J) / V, by positivity, ?_⟩
  intro z b hb hb₁ ξ c hsub hs hξ hm hgrad hbnd hfar
  let U := Metric.ball z (K * b)
  have hU : U ⊆ Ω.interior := (Metric.ball_subset_ball (by nlinarith)).trans hsub
  have hz : z ∈ Ω.interior := hU (Metric.mem_ball_self (by positivity))
  have hnorm := (hξ.sub (integrable_const c)).norm
  have hmean : (∫ y, (ξ y - c) ∂bulk Ω) = -(V • c) := by
    rw [integral_sub hξ (integrable_const _), hm, integral_const, zero_sub]
  have htail : (∫ y in Ω.interior \ U, ‖ξ y - c‖) ≤ C * J := by
    obtain ⟨hr, hrb⟩ := hrad z (subset_closure hz)
    calc
      _ ≤ ∫ y in Ω.interior \ U, C * dist z y ^ (1 - (d : ℝ)) := by
        apply setIntegral_mono_on
          (hnorm.mono_measure (Measure.restrict_mono_set volume sdiff_subset))
          ((hr.const_mul C).mono_measure (Measure.restrict_mono_set volume sdiff_subset))
          ((interiorOpen Ω).measurableSet.diff Metric.isOpen_ball.measurableSet)
        exact fun y hy => hfar y hy.1 (by simpa [U, Metric.mem_ball, dist_comm z y] using hy.2)
      _ ≤ C * ∫ y, dist z y ^ (1 - (d : ℝ)) ∂bulk Ω := by
        rw [← integral_const_mul]
        exact setIntegral_mono_set ((hr.const_mul C).mono_measure le_rfl)
          (ae_of_all _ (fun _ => by positivity)) (ae_of_all _ sdiff_subset)
      _ ≤ _ := mul_le_mul_of_nonneg_left hrb hC.le
  apply (le_div_iff₀ hV).2
  calc
    ‖c‖ * V = ‖∫ y, (ξ y - c) ∂bulk Ω‖ := by
      rw [hmean, norm_neg, norm_smul, Real.norm_of_nonneg hV.le, mul_comm]
    _ ≤ ∫ y, ‖ξ y - c‖ ∂bulk Ω := norm_integral_le_integral_norm _
    _ = (∫ y in U, ‖ξ y - c‖) + ∫ y in Ω.interior \ U, ‖ξ y - c‖ := by
      change (∫ y in Ω.interior, ‖ξ y - c‖) = _
      have hI : IntegrableOn (fun y => ‖ξ y - c‖) Ω.interior := hnorm
      rw [setIntegral_sdiff Metric.isOpen_ball.measurableSet hI hU]
      ring
    _ ≤ L + C * J := add_le_add ((hcore z b hb ξ c hsub hs hgrad hbnd hfar).trans
      (mul_le_of_le_one_right hL.le hb₁)) htail

private theorem compactize {Ω : Domain d} {v : Field d m}
    (hv : SmoothNear (closure Ω.interior) v) :
    ∃ φ : Field d m, EnergyTest .conormal Ω.interior φ ∧
      EqOn φ v Ω.interior ∧ EqOn (gradVec φ) (gradVec v) Ω.interior := by
  obtain ⟨O, hO, hsub, hvo⟩ := hv
  have hk := Ω.bounded.isCompact_closure
  obtain ⟨r, _, hr⟩ := Ω.bounded.closure.subset_ball_lt 0 0
  let U := O ∩ Metric.ball 0 r
  have hU : IsOpen U := hO.inter Metric.isOpen_ball
  obtain ⟨V, hV, hKV, hVU⟩ := hk.exists_isOpen_closure_subset
    (subset_interior_iff_mem_nhdsSet.mp (hU.interior_eq ▸
      show closure Ω.interior ⊆ U from fun x hx => ⟨hsub hx, hr hx⟩))
  obtain ⟨χ, hχ, _, hsupport, hone⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) hV (isClosed_closure : IsClosed (closure Ω.interior)) hKV
  let φ : Field d m := fun x => χ x • v x
  have hχs : tsupport χ ⊆ U := by simpa [tsupport, hsupport] using hVU
  have hφs : tsupport φ ⊆ tsupport χ := closure_mono fun x hx h =>
    hx (by change χ x • v x = 0; rw [h, zero_smul])
  have hφ : ContDiff ℝ ∞ φ := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ O
    · exact hχ.contDiffAt.smul (hvo.contDiffAt (hO.mem_nhds hx))
    · have h := notMem_tsupport_iff_eventuallyEq.mp (fun hh => hx (hχs hh).1)
      exact (contDiff_const (c := (0 : Value m))).contDiffAt.congr_of_eventuallyEq
        (h.mono fun y hy => by simp [φ, hy])
  have he : ∀ y ∈ Ω.interior, φ =ᶠ[𝓝 y] v := by
    intro y hy
    filter_upwards [(interiorOpen Ω).mem_nhds hy] with x hx
    simp [φ, (hone x).mp (subset_closure hx)]
  refine ⟨φ, ⟨hφ, (isCompact_closedBall 0 r).of_isClosed_subset
    (isClosed_tsupport _) (hφs.trans (hχs.trans (inter_subset_right.trans Metric.ball_subset_closedBall))),
    fun h => nomatch h⟩, fun y hy => (he y hy).eq_of_nhds, ?_⟩
  intro y hy
  simp only [gradVec, derivCoord, (he y hy).fderiv_eq]

private theorem scaledBound {Ω : Domain d} {A : Coeff d m}
    (hA : SmoothCoeffNear (closure Ω.interior) A) :
    ∃ M ≥ (0 : ℝ), ScaledCoeffBound 0 1 Ω.interior M A := by
  classical
  have hb : ∀ (i j : Fin d) (α β : Fin m), ∃ L : ℝ,
      ∀ x ∈ closure Ω.interior, ‖A x i j α β‖ ≤ L := fun i j α β =>
    Ω.bounded.isCompact_closure.exists_bound_of_continuousOn
      (smoothNear_continuous (hA i j α β))
  choose L hL using hb
  let M : ℝ := ∑ i, ∑ j, ∑ α, ∑ β, |L i j α β|
  refine ⟨M, by positivity, ?_⟩
  intro i j α β k hk x hx
  have : k = 0 := Nat.eq_zero_of_le_zero hk
  subst k
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero]
  calc
    _ ≤ |L i j α β| := (hL i j α β x (subset_closure hx)).trans (le_abs_self _)
    _ ≤ ∑ β', |L i j α β'| :=
      Finset.single_le_sum (f := fun β' => |L i j α β'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ β)
    _ ≤ ∑ α', ∑ β', |L i j α' β'| :=
      Finset.single_le_sum (f := fun α' => ∑ β', |L i j α' β'|)
        (fun _ _ => by positivity) (Finset.mem_univ α)
    _ ≤ ∑ j', ∑ α', ∑ β', |L i j' α' β'| :=
      Finset.single_le_sum (f := fun j' => ∑ α', ∑ β', |L i j' α' β'|)
        (fun _ _ => by positivity) (Finset.mem_univ j)
    _ ≤ M := Finset.single_le_sum (f := fun i' => ∑ j', ∑ α', ∑ β', |L i' j' α' β'|)
      (fun _ _ => by positivity) (Finset.mem_univ i)

private theorem pairAdj (A : Coeff d m) (W V : FluxField d m) (x : Point d) :
    gradientPair (adjoint A) W V x = gradientPair A V W x := by
  let f (i j : Fin d × Fin m) := A x i.1 j.1 i.2 j.2 * V x j * W x i
  calc
    _ = ∑ j, ∑ i, f i j := by
      simp only [gradientPair, actOnGradient, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        adjoint, Matrix.transpose_apply, Fintype.sum_prod_type, vec, Finset.mul_sum,
        f]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro β _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro α _
      ring
    _ = ∑ i, ∑ j, f i j := Finset.sum_comm
    _ = _ := by
      simp only [gradientPair, actOnGradient, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fintype.sum_prod_type, vec, Finset.mul_sum, f]
      congr 1
      funext i
      congr 1
      funext α
      congr 1
      funext j
      congr 1
      funext β
      ring

private theorem primalDipoleEnergy (hd : 2 ≤ d) {Ω : Domain d} {A : Coeff d m} {ell M : ℝ}
    (hA : SmoothCoeffNear (closure Ω.interior) A) (hbA : ScaledCoeffBound 0 1 Ω.interior M A)
    (hell : Elliptic ell A) {z : Point d} (hz : z ∈ Ω.interior) {b : ℝ} (hb : 0 < b)
    {G : FluxField d m} (hG : ContDiff ℝ ∞ G) (hG2 : MemLp G 2 (bulk Ω))
    (hGs : tsupport G ⊆ Metric.ball z b) (hsub : Metric.ball z b ⊆ Ω.interior)
    {ξ : Field d m} (hξ : ClassicalNeumann Ω A (-fluxDiv G) 0 ξ) :
    EnergyEquation .conormal Ω.interior A (volumeLoad Ω.interior 0 G) (gradVec ξ) ∧
      normLp 2 (bulk Ω) (gradVec ξ) ≤ normLp 2 (bulk Ω) G / ell := by
  have hGs' := hGs.trans hsub
  have hGc : HasCompactSupport G := (isCompact_closedBall z b).of_isClosed_subset
    (isClosed_tsupport _) (hGs.trans Metric.ball_subset_closedBall)
  have hgrad := SmoothEnergyMembership.proof Ω Ω.interior Ω.normal hd (bulkClass Ω)
    .conormal ξ hξ.1 (Or.inl Ω.bounded) (fun h => nomatch h)
  have he : EnergyEquation .conormal Ω.interior A (volumeLoad Ω.interior 0 G) (gradVec ξ) := by
    refine ⟨hgrad, fun φ hφ => ?_⟩
    have hsφ : SmoothNear (closure Ω.interior) φ :=
      ⟨univ, isOpen_univ, subset_univ _, hφ.1.contDiffOn⟩
    obtain ⟨hi, _, _, heq⟩ := DomainGreen.proof Ω Ω.interior Ω.normal hd (bulkClass Ω)
      A ξ φ hA hξ.1 hsφ (Or.inl Ω.bounded)
    have hφw := wholeWeak (SmoothLocalEnergy.proof Ω Ω.interior Ω.normal hd (bulkClass Ω)
      .conormal φ hsφ (fun h => nomatch h))
    have hibp := (compactFluxPair hφw hG hGc hGs').2
    have hface : (fun x => inner ℝ (conormal A (Ω.normal x) ξ x) (φ x)) =ᵐ[surface Ω] 0 := by
      filter_upwards [ae_restrict_mem (isClosed_frontier : IsClosed (boundary Ω)).measurableSet] with x hx
      simp [hξ.2.2.1 x hx]
    have hbulk : (fun x => inner ℝ (ellipticOp A ξ x) (φ x)) =ᵐ[bulk Ω]
        fun x => inner ℝ (-fluxDiv G x) (φ x) := by
      filter_upwards [ae_restrict_mem (interiorOpen Ω).measurableSet] with x hx
      exact congrArg (fun v => inner ℝ v (φ x)) (hξ.2.1 hx)
    refine ⟨hi, ?_⟩
    rw [heq]
    change (∫ x, inner ℝ (ellipticOp A ξ x) (φ x) ∂bulk Ω) +
      (∫ x, inner ℝ (conormal A (Ω.normal x) ξ x) (φ x) ∂surface Ω) = _
    rw [integral_congr_ae hbulk, integral_congr_ae hface]
    simpa [volumeLoad, bulk, Pi.zero_apply] using hibp
  obtain ⟨Q, _, hQ⟩ := LocalizedVolumeLoad.proof hd
  have hload := (hQ Ω Ω.interior Ω.normal (bulkClass Ω) .conormal z b
    (subset_closure hz) (fun h => nomatch h) hb 0 G
    ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩ (fun _ _ => rfl) (by simp) hG2).2.2
  have hload' : BoundedEnergyLoad .conormal Ω.interior (volumeLoad Ω.interior 0 G)
      (normLp 2 (bulk Ω) G) := by simpa [normLp, bulk] using hload
  obtain ⟨W, _, hw, huniq⟩ := EnergySolve.proof Ω.interior .conormal A ell M _
    (interiorOpen Ω) hell lpNorm_nonneg hA hbA _ hload'
  refine ⟨he, ?_⟩
  simpa only [bulk, normLp, ← toReal_eLpNorm, eLpNorm_congr_ae (huniq _ he)] using hw

private theorem scalarReciprocity (hd : 2 ≤ d) {Ω : Domain d} {A : Coeff d m} {M : ℝ}
    (hA : SmoothCoeffNear (closure Ω.interior) A) (hbA : ScaledCoeffBound 0 1 Ω.interior M A)
    {z : Point d} (hz : z ∈ Ω.interior) {b : ℝ} (hb : 0 < b)
    {F u ξ : Field d m} {G W : FluxField d m} (hF : MemLp F 2 (bulk Ω))
    (hG : MemLp G 2 (bulk Ω))
    (hu : LocalEnergyRepresentative .conormal Ω.interior u W)
    (hW : EnergyEquation .conormal Ω.interior (adjoint A)
      (volumeLoad Ω.interior (fun x => F x - volumeMean Ω.interior F) 0) W)
    (hs : SmoothNear (closure Ω.interior) ξ)
    (hm : (∫ x, ξ x ∂bulk Ω) = 0)
    (he : EnergyEquation .conormal Ω.interior A (volumeLoad Ω.interior 0 G) (gradVec ξ)) :
    (∫ x, inner ℝ (G x) (W x) ∂bulk Ω) = ∫ x, inner ℝ (F x) (ξ x) ∂bulk Ω := by
  obtain ⟨φ, hφ, hφv, hφg⟩ := compactize hs
  have htest := (EnergyTestVolume.proof Ω Ω.interior Ω.normal hd (bulkClass Ω)
    .conormal z b M A (subset_closure hz) (fun h => nomatch h) hb hA hbA
    0 u G (gradVec ξ) W ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
    (fun _ _ => rfl) (by simp) hG he hW.1 hu).2.2.2
  have hφmem : MemLp ξ 2 (bulk Ω) := by
    have h : MemLp φ 2 (bulk Ω) :=
      (hφ.1.continuous.memLp_of_hasCompactSupport (μ := volume) hφ.2.1).restrict Ω.interior
    exact (memLp_congr_ae ((ae_restrict_mem (interiorOpen Ω).measurableSet).mono hφv)).mp h
  have hgae : (fun x => gradientPair (adjoint A) W (gradVec φ) x) =ᵐ[bulk Ω]
      gradientPair A (gradVec ξ) W := by
    filter_upwards [ae_restrict_mem (interiorOpen Ω).measurableSet] with x hx
    rw [pairAdj, gradientPair, actOnGradient]
    unfold gradientPair actOnGradient
    simp only [hφg hx]
  have hfae : (fun x => inner ℝ (F x - volumeMean Ω.interior F) (φ x)) =ᵐ[bulk Ω]
      fun x => inner ℝ (F x - volumeMean Ω.interior F) (ξ x) := by
    filter_upwards [ae_restrict_mem (interiorOpen Ω).measurableSet] with x hx
    rw [hφv hx]
  have heq := (hW.2 φ hφ).2
  simp only [volumeLoad, Pi.zero_apply, inner_zero_left, integral_zero, add_zero] at heq htest
  change (∫ x, gradientPair (adjoint A) W (gradVec φ) x ∂bulk Ω) =
    (∫ x, inner ℝ (F x - volumeMean Ω.interior F) (φ x) ∂bulk Ω) at heq
  have ht' : (∫ x, gradientPair A (gradVec ξ) W x ∂bulk Ω) =
      ∫ x, inner ℝ (G x) (W x) ∂bulk Ω := by simpa [bulk] using htest
  rw [integral_congr_ae hgae, ht', integral_congr_ae hfae, compensate_pair Ω hF hφmem hm] at heq
  exact heq

private theorem centerL2 (Ω : Domain d) {F : Field d m} (hF : MemLp F 2 (bulk Ω)) :
    LpBound 2 (bulk Ω) (fun x => F x - volumeMean Ω.interior F)
      (2 * normLp 2 (bulk Ω) F) := by
  let _ := bulkFinite Ω
  let V := (bulk Ω).real univ
  have hV : 0 < V := realBulkPos Ω
  let c := volumeMean Ω.interior F
  have hmean : ‖c‖ ≤ normLp 2 (bulk Ω) F * Real.sqrt V / V := by
    have hm : V = (volume Ω.interior).toReal := measureReal_restrict_apply_univ _
    dsimp [c, volumeMean]
    rw [← hm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hV.le), div_eq_mul_inv,
      mul_comm V⁻¹]
    exact mul_le_mul_of_nonneg_right
      ((norm_integral_le_integral_norm (μ := bulk Ω) F).trans (l1OfL2 (μ := bulk Ω) hF)) (by positivity)
  have hh : normLp 2 (bulk Ω) (fun _ => c) ≤ normLp 2 (bulk Ω) F := by
    rw [normLp, show exponent 2 = 2 by norm_num [exponent],
      lpNorm_const' (by norm_num) (by norm_num)]
    have hc : (2 : ℝ≥0∞).toReal⁻¹ = (1 / 2 : ℝ) := by norm_num
    rw [hc, ← Real.sqrt_eq_rpow]
    calc
      _ ≤ (normLp 2 (bulk Ω) F * Real.sqrt V / V) * Real.sqrt V :=
        mul_le_mul_of_nonneg_right hmean (Real.sqrt_nonneg _)
      _ = _ := by
        rw [div_mul_eq_mul_div, mul_assoc, ← pow_two, Real.sq_sqrt hV.le]
        exact mul_div_cancel_right₀ _ hV.ne'
  rw [LpBound, show exponent 2 = 2 by norm_num [exponent]]
  refine ⟨hF.sub (memLp_const _), ?_⟩
  calc
    _ ≤ normLp 2 (bulk Ω) F + normLp 2 (bulk Ω) (fun _ => c) := by
      change normLp 2 (bulk Ω) (F - fun _ => c) ≤ _
      simpa only [normLp, show exponent 2 = 2 by norm_num [exponent]] using
        (lpNorm_sub_le (g := fun _ => c) hF (by norm_num))
    _ ≤ _ := by linarith

private theorem constantShift (hd : 2 ≤ d) {Ω : Domain d} {u : Field d m}
    {W : FluxField d m} (hu : LocalEnergyRepresentative .conormal Ω.interior u W)
    (c : Value m) :
    LocalEnergyRepresentative .conormal Ω.interior (fun x => u x - c) W := by
  have hc := SmoothLocalEnergy.proof Ω Ω.interior Ω.normal hd (bulkClass Ω)
    .conormal (fun _ => c) ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
    (fun h => nomatch h)
  have hzero : gradVec (fun _ : Point d => c) = 0 := by
    funext x
    simp [gradVec, derivCoord, vec, Pi.zero_def]
  rw [hzero] at hc
  intro p R hR
  have hv := (hu p R hR).1
  have hi := (hc p R hR).1
  refine ⟨⟨hv.1.sub hi.1, hv.2.1, ?_⟩, fun h => nomatch h⟩
  intro i φ hφ
  obtain ⟨ha, hb, he⟩ := hv.2.2 i φ hφ
  obtain ⟨hca, _, hce⟩ := hi.2.2 i φ hφ
  have hz : fluxRow (0 : FluxField d m) i = 0 := by funext x; simp [fluxRow, vec, Pi.zero_def]
  rw [hz] at hce
  simp only [Pi.zero_apply, inner_zero_left, integral_zero, neg_zero] at hce
  simp_rw [inner_sub_left]
  exact ⟨ha.sub hca, hb, by rw [integral_sub ha hca, hce, sub_zero, he]⟩

private theorem oscillatingControls {Ω : Domain d} {A : Coeff d m} {ell : ℝ}
    (he : Elliptic ell A) (hs : SmoothCoefficients A) (ε : ℝ) :
    Elliptic ell (oscillating A ε) ∧ SmoothCoeffNear (closure Ω.interior) (oscillating A ε) := by
  refine ⟨⟨he.1, fun x ξ => he.2 (ε⁻¹ • x) ξ⟩, fun i j α β => ?_⟩
  exact ⟨univ, isOpen_univ, subset_univ _,
    ((hs.2 i j α β).comp ((contDiff_const (c := ε⁻¹)).smul contDiff_id)).contDiffOn⟩

private theorem solveCompensated (hoff : LipOffRepresentative.Stmt)
    (hd : 2 ≤ d) (Ω : Domain d) (ell : ℝ) (he : 0 < ell) :
    ∃ C > (0 : ℝ), ∀ (A : Coeff d m) (p : Point d) (a : ℝ) (F : Field d m),
      Elliptic ell A → SmoothCoeffNear (closure Ω.interior) A →
      p ∈ closure Ω.interior → 0 < a → MemLp F 2 (bulk Ω) →
      EqOn F 0 (Ω.interior \ Metric.ball p a) →
      ∃ u W,
        LipOffEnergy .conormal Ω.interior p a A
          (volumeLoad Ω.interior (fun x => F x - volumeMean Ω.interior F) 0) u W ∧
        (∫ x, u x ∂bulk Ω) = 0 ∧ LpBound 2 (bulk Ω) W (C * normLp 2 (bulk Ω) F) ∧
        EqOn (ellipticOp A u) (fun _ => -volumeMean Ω.interior F)
          (Ω.interior \ Metric.closedBall p a) ∧
        HasBoundaryCondition .conormal (boundary Ω \ Metric.closedBall p a) Ω.normal A u 0 := by
  obtain ⟨R, hR, hcover⟩ := bulkRadius Ω
  obtain ⟨P, hP, hcap⟩ := CapFluxRepresentation.proof hd
  refine ⟨P * R * 2 / ell, by positivity, ?_⟩
  intro A p a F hA hs hp ha hF hFs
  let _ := bulkFinite Ω
  let _ : IsFiniteMeasure (volume.restrict Ω.interior) := isFiniteMeasure_restrict.mpr Ω.bounded.measure_lt_top.ne
  let f := fun x => F x - volumeMean Ω.interior F
  have hf := centerL2 Ω hF
  have hf2 : MemLp f 2 (bulk Ω) := by simpa only [show exponent 2 = 2 by norm_num [exponent]] using hf.1
  have hz : (∫ x, f x ∂bulk Ω) = 0 := centerMean Ω (hF.integrable (by norm_num))
  have hout : Ω.interior \ Metric.ball p R = ∅ := sdiff_eq_empty.mpr
    (subset_closure.trans (hcover p hp))
  obtain ⟨J, _, _, hJ, hpair⟩ := hcap Ω Ω.interior Ω.normal (bulkClass Ω) p hp R hR f
    hf2 (by simp [hout, Filter.EventuallyEq, ae_zero]) hz
  have hJ2 : MemLp J 2 (bulk Ω) := by
    simpa only [bulk, show exponent 2 = 2 by norm_num [exponent]] using hJ.1
  obtain ⟨Q, _, hQ⟩ := LocalizedVolumeLoad.proof hd
  have hload := (hQ Ω Ω.interior Ω.normal (bulkClass Ω) .conormal p a hp
    (fun h => nomatch h) ha 0 J ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
    (fun _ _ => rfl) (by simp) hJ2).2.2
  have hload' : BoundedEnergyLoad .conormal Ω.interior (volumeLoad Ω.interior 0 J)
      (normLp 2 (bulk Ω) J) := by simpa [normLp, bulk] using hload
  obtain ⟨M, _, hb⟩ := scaledBound hs
  obtain ⟨W, hW, hnorm, _⟩ := EnergySolve.proof Ω.interior .conormal A ell M _
    (interiorOpen Ω) hA lpNorm_nonneg hs hb _ hload'
  have hW' : EnergyEquation .conormal Ω.interior A (volumeLoad Ω.interior f 0) W := by
    refine ⟨hW.1, fun φ hφ => ⟨(hW.2 φ hφ).1, ?_⟩⟩
    rw [(hW.2 φ hφ).2]
    simpa [volumeLoad] using (hpair φ hφ).2.2.symm
  obtain ⟨u, hu, hop, hbc⟩ := hoff Ω Ω.interior Ω.normal p a ell A f 0 W
    (-volumeMean Ω.interior F) hd (bulkClass Ω) ha hA hs
    (fun y hy => by simp [f, hFs hy]) (fun _ _ => rfl)
    (fun φ hφ => ⟨(hpair φ hφ).1, by simp⟩) hW'
  let v := fun x => u x - volumeMean Ω.interior u
  have hderiv (x : Point d) : fderiv ℝ v x = fderiv ℝ u x :=
    fderiv_sub_const (volumeMean Ω.interior u)
  have hflux (i : Fin d) : flux A v i = flux A u i := by
    funext x
    simp only [flux, derivCoord, hderiv]
  have hvG : gradVec v = gradVec u := by
    funext x
    simp only [gradVec, derivCoord, hderiv]
  have hvs : SmoothNear (closure Ω.interior \ Metric.closedBall p a) v := by
    obtain ⟨U, hU, hsub, hsU⟩ := hu.2.2.1
    exact ⟨U, hU, hsub, hsU.sub contDiffOn_const⟩
  refine ⟨v, W, ⟨constantShift hd hu.1 _, hW', hvs, hvG ▸ hu.2.2.2⟩,
    centerMean Ω ((wholeWeak (Ω := Ω) hu.1).1.integrable (by norm_num)), ?_, ?_, ?_⟩
  · refine ⟨by simpa only [bulk, show exponent 2 = 2 by norm_num [exponent]] using hW.1.1, ?_⟩
    calc
      _ ≤ normLp 2 (bulk Ω) J / ell := hnorm
      _ ≤ P * R * (2 * normLp 2 (bulk Ω) F) / ell :=
        div_le_div_of_nonneg_right (hJ.2.trans (mul_le_mul_of_nonneg_left hf.2 (by positivity))) he.le
      _ = _ := by ring
  · intro x hx
    simpa only [ellipticOp, hflux] using hop hx
  · intro x hx
    simpa only [conormal, hflux] using hbc x hx

/-- A unit vector aligned with a nonzero vector detects its norm. -/
public theorem scalarDualDirection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E} (hv : v ≠ 0) : ∃ e : E, ‖e‖ = 1 ∧ inner ℝ e v = ‖v‖ := by
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two, inv_mul_cancel_left₀ hn.ne']

private theorem dipoleTestBound (hd : 2 ≤ d) {Ω : Domain d} {A : Coeff d m} {M : ℝ}
    (hA : SmoothCoeffNear (closure Ω.interior) A) (hbA : ScaledCoeffBound 0 1 Ω.interior M A)
    {z p : Point d} (hz : z ∈ Ω.interior) {a b r C : ℝ} (hb : 0 < b)
    {F u ξ : Field d m} {G W : FluxField d m} (hF : MemLp F 2 (bulk Ω))
    (hFs : EqOn F 0 (Ω.interior \ Metric.ball p a)) (hG : MemLp G 2 (bulk Ω))
    (hu : LocalEnergyRepresentative .conormal Ω.interior u W)
    (hW : EnergyEquation .conormal Ω.interior (adjoint A)
      (volumeLoad Ω.interior (fun x => F x - volumeMean Ω.interior F) 0) W)
    (hs : SmoothNear (closure Ω.interior) ξ) (hm : (∫ x, ξ x ∂bulk Ω) = 0)
    (he : EnergyEquation .conormal Ω.interior A (volumeLoad Ω.interior 0 G) (gradVec ξ))
    (hξ : ∀ x ∈ Ω.interior ∩ Metric.ball p a, ‖ξ x‖ ≤ C * r ^ (1 - (d : ℝ))) :
    (∫ x, inner ℝ (G x) (W x) ∂bulk Ω) ≤
      C * r ^ (1 - (d : ℝ)) * normLp 1 (bulk Ω) F := by
  rw [scalarReciprocity hd hA hbA hz hb hF hG hu hW hs hm he]
  let _ := bulkFinite Ω
  have hFi := hF.integrable (by norm_num)
  obtain ⟨φ, hφ, hφv, _⟩ := compactize hs
  have hφmem : MemLp φ 2 (bulk Ω) :=
    (hφ.1.continuous.memLp_of_hasCompactSupport (μ := volume) hφ.2.1).restrict _
  have hξmem := (memLp_congr_ae ((ae_restrict_mem (interiorOpen Ω).measurableSet).mono hφv)).mp hφmem
  rw [normLp, show exponent 1 = 1 by norm_num [exponent],
    lpNorm_one_eq_integral_norm hF.aestronglyMeasurable, ← integral_const_mul]
  refine integral_mono_ae (l2Pair hF hξmem).1 (hFi.norm.const_mul _) ?_
  filter_upwards [ae_restrict_mem (interiorOpen Ω).measurableSet] with x hx
  by_cases hy : x ∈ Metric.ball p a
  · exact (real_inner_le_norm (F x) (ξ x)).trans
      (by simpa [mul_comm] using mul_le_mul_of_nonneg_left (hξ x ⟨hx, hy⟩) (norm_nonneg (F x)))
  · simp [hFs ⟨hx, hy⟩]

/-- The localized scalar estimate, tested against smooth primal flux mollifiers.
The global energy solve keeps the compensating constant in the exterior equation. -/
public theorem LipScalarOffGradient.of_inputs (hdipole : LipSmoothDipole.Stmt)
    (hoff : LipOffRepresentative.Stmt) :
    LipScalarOffGradient.Stmt := by
  intro d m Ω ell A hd he hA
  have hadj := CellAdjointCoefficients.proof d m ell A
  obtain ⟨ρ, K, C, hρ, hK, hC, hdips⟩ := hdipole Ω ell (adjoint A) hd
    (hadj.1 he) (hadj.2.1 hA)
  obtain ⟨B, hB, hmol⟩ := scalarDualMollifier (E := Vec (Fin d × Fin m)) hd
  obtain ⟨L, hL, hmean⟩ := dipoleConstantBound (m := m) hd Ω hK hC (div_pos hB he.1)
  obtain ⟨Ce, hCe, hsolve⟩ := solveCompensated (m := m) hoff hd Ω ell he.1
  obtain ⟨R, hR, hcover⟩ := bulkRadius Ω
  let Cp := C * (1 / 2 : ℝ) ^ (1 - (d : ℝ)) + L / R ^ (1 - (d : ℝ))
  have hCp : 0 < Cp := by dsimp [Cp]; positivity
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hexp : 1 - (d : ℝ) ≤ 0 := by linarith
  refine ⟨Ce + Cp, by positivity, ?_⟩
  intro p a ε F hp ha hε hF hFs
  let _ := bulkFinite Ω
  let D := oscillating A ε
  obtain ⟨heD, hsD⟩ := oscillatingControls (Ω := Ω) he hA ε
  obtain ⟨M, _, hbD⟩ := scaledBound hsD
  have heDa := (CellAdjointCoefficients.proof d m ell D).1 heD
  have hsDa : SmoothCoeffNear (closure Ω.interior) (adjoint D) :=
    fun i j α β => hsD j i β α
  obtain ⟨u, W, hu, hum, hnorm, hop, hbc⟩ := hsolve (adjoint D) p a F heDa hsDa hp ha hF hFs
  have hF1 : MemLp F 1 (bulk Ω) := hF.mono_exponent (by norm_num)
  refine ⟨u, W, hu, hum, hF1, ⟨hnorm.1, hnorm.2.trans ?_⟩, hop, hbc, ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) lpNorm_nonneg
  intro y hy
  dsimp only
  intro hry
  let r := dist p y
  have hr : 0 < r := by change 4 * a ≤ r at hry; linarith
  have hry' : a < r := by change 4 * a ≤ r at hry; linarith
  have hyS : y ∈ closure Ω.interior \ Metric.closedBall p a := by
    exact ⟨hy, by simpa [Metric.mem_closedBall, dist_comm p y, r] using hry'⟩
  have hyR : r < R := by simpa [r, Metric.mem_ball, dist_comm p y] using hcover p hp hy
  have hCpbound :
      ‖gradVec u y‖ ≤ Cp * r ^ (1 - (d : ℝ)) * normLp 1 (bulk Ω) F := by
    by_contra! hbad
    let T := Cp * r ^ (1 - (d : ℝ)) * normLp 1 (bulk Ω) F
    have hT : 0 ≤ T := mul_nonneg (by positivity) lpNorm_nonneg
    obtain ⟨e, hen, hei⟩ := scalarDualDirection (v := gradVec u y) (by
      intro h
      change T < ‖gradVec u y‖ at hbad
      simp [h] at hbad
      linarith)
    let s := (T + ‖gradVec u y‖) / 2
    have hTs : T < s := by dsimp [s]; linarith
    have hys : s < inner ℝ e (gradVec u y) := by rw [hei]; dsimp [s]; linarith
    obtain ⟨O, hO, hext, hcont⟩ := smoothNear_grad hu.2.2.1
    have hc : ContinuousAt (fun x => inner ℝ e (gradVec u x)) y :=
      (continuousAt_const.inner (hcont.continuousOn.continuousAt (hO.mem_nhds (hext hyS))))
    obtain ⟨t, ht, htball⟩ := Metric.mem_nhds_iff.mp (hc (lt_mem_nhds hys))
    obtain ⟨z, hz, hzy⟩ := Metric.mem_closure_iff.mp hy (min (r / 8) (t / 2))
      (lt_min (by positivity) (by positivity))
    obtain ⟨h, hh, hhball⟩ := Metric.mem_nhds_iff.mp ((interiorOpen Ω).mem_nhds hz)
    have hKpos : 0 < K := by linarith
    obtain ⟨b, hb, hb'⟩ := exists_between (lt_min (lt_min hρ zero_lt_one)
      (lt_min (lt_min (show 0 < r / (8 * K) by positivity) (show 0 < t / 2 by positivity))
        (show 0 < h / (3 * K) by positivity)))
    have hρb := (lt_min_iff.mp (lt_min_iff.mp hb').1).1.le
    have hb1 := (lt_min_iff.mp (lt_min_iff.mp hb').1).2.le
    have hbK := (lt_div_iff₀ (show 0 < 8 * K by positivity)).mp
      (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp hb').2).1).1
    have hbt := (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp hb').2).1).2
    have hbh := (lt_div_iff₀ (show 0 < 3 * K by positivity)).mp
      (lt_min_iff.mp (lt_min_iff.mp hb').2).2
    have hcap : Metric.ball z (3 * K * b) ⊆ Ω.interior :=
      (Metric.ball_subset_ball (by linarith)).trans hhball
    have hcsmall : Metric.ball z b ⊆ Ω.interior :=
      (Metric.ball_subset_ball (by nlinarith)).trans hcap
    let η := (scalarDualBump z hb).normed volume
    let G : FluxField d m := fun x => η x • e
    obtain ⟨hGs, hGsup, hG2, _, hG1, hGb⟩ := hmol Ω z b hb e hen hcsmall
    obtain ⟨_, ξ, c, hξ, hξfar⟩ := hdips z b ε G false (subset_closure hz) hb hρb hε
      hGs hGsup (hGsup.trans hcsmall)
    have hξ' : ClassicalNeumann Ω D (-fluxDiv G) 0 ξ := by
      have heq : adjoint (oscillating (adjoint A) ε) = D := by
        funext x i j α β
        rfl
      rw [heq] at hξ
      simpa only [Bool.false_eq_true, ite_false] using hξ
    obtain ⟨hξW, hξE⟩ := primalDipoleEnergy hd hsD hbD heD hz hb hGs hG2 hGsup hcsmall hξ'
    change normLp 1 (bulk Ω) G = 1 at hG1
    have hξfar' (x : Point d) (hx : x ∈ Ω.interior) (hsep : K * b ≤ dist z x) :
        ‖ξ x - c‖ ≤ C * dist z x ^ (1 - (d : ℝ)) := by
      simpa only [hG1, mul_one] using (hξfar x (subset_closure hx) hsep).1
    have hξb : normLp 2 (bulk Ω) (gradVec ξ) ≤ B / ell * b ^ (-(d : ℝ) / 2) :=
      hξE.trans ((div_le_div_of_nonneg_right hGb he.1.le).trans_eq (by ring))
    have hcB := hmean z b hb hb1 ξ c hcap hξ'.1 hξ'.2.2.2.1 hξ'.2.2.2.2 hξW.1.1 hξb hξfar'
    have hξsrc (x : Point d) (hx : x ∈ Ω.interior ∩ Metric.ball p a) :
        ‖ξ x‖ ≤ Cp * r ^ (1 - (d : ℝ)) := by
      have hrx : r / 2 ≤ dist z x := by
        have hpx := Metric.mem_ball.mp hx.2
        have hzy' := (lt_min_iff.mp hzy).1
        change 4 * a ≤ r at hry
        linarith [dist_triangle p x y, dist_triangle_right x y z, dist_comm x p, dist_comm x z,
          dist_comm y z]
      have hrad : (r / 2) ^ (1 - (d : ℝ)) =
          (1 / 2 : ℝ) ^ (1 - (d : ℝ)) * r ^ (1 - (d : ℝ)) := by
        rw [show r / 2 = (1 / 2 : ℝ) * r by ring, Real.mul_rpow (by norm_num) hr.le]
      calc
        ‖ξ x‖ ≤ ‖ξ x - c‖ + ‖c‖ := by simpa using norm_add_le (ξ x - c) c
        _ ≤ C * (r / 2) ^ (1 - (d : ℝ)) + L := add_le_add
          ((hξfar' x hx.1 (by nlinarith)).trans
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hrx hexp) hC.le))
          hcB
        _ ≤ _ := by
          rw [hrad, show Cp = _ from rfl, add_mul, mul_assoc]
          gcongr
          calc
            L = (L / R ^ (1 - (d : ℝ))) * R ^ (1 - (d : ℝ)) := by
              rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hR _).ne']
            _ ≤ _ := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hr hyR.le hexp) (by positivity)
    have hupper := dipoleTestBound hd hsD hbD hz hb hF hFs hG2 hu.1 hu.2.1
      hξ'.1 hξ'.2.2.2.2 hξW hξsrc
    have hηI : Integrable η (bulk Ω) := (scalarDualBump z hb).integrable_normed.integrableOn
    have hsupp : ∀ x ∈ Metric.ball z b, x ∈ Ω.interior \ Metric.closedBall p a ∧
        s < inner ℝ e (gradVec u x) := by
      intro x hx
      have hxz := Metric.mem_ball.mp hx
      have hzt := (lt_min_iff.mp hzy).2
      have hxyz : dist x y < t := by linarith [dist_triangle x z y, dist_comm y z]
      refine ⟨⟨hcsmall hx, ?_⟩, htball (Metric.mem_ball.mpr hxyz)⟩
      have hzr := (lt_min_iff.mp hzy).1
      change 4 * a ≤ r at hry
      have hbsmall : b < r / 8 := by nlinarith
      have hxp : a < dist x p := by
        linarith [dist_triangle p x y, dist_triangle x z y, dist_comm p x, dist_comm y z]
      simpa only [Metric.mem_closedBall, not_le] using hxp
    let S := Ω.interior \ Metric.closedBall p a
    have hS : MeasurableSet S := (interiorOpen Ω).measurableSet.diff
      Metric.isClosed_closedBall.measurableSet
    have hWa : ∀ᵐ x ∂bulk Ω, x ∈ S → gradVec u x = W x := by
      apply (ae_restrict_iff' hS).mp
      change ∀ᵐ x ∂(volume.restrict Ω.interior).restrict S, gradVec u x = W x
      rw [Measure.restrict_restrict_of_subset (sdiff_subset : S ⊆ Ω.interior)]
      exact hu.2.2.2
    have hlower : s ≤ ∫ x, inner ℝ (G x) (W x) ∂bulk Ω := by
      calc
        s = ∫ x, s * η x ∂bulk Ω := by
          rw [integral_const_mul, scalarDualBump_mass z hb hcsmall, mul_one]
        _ ≤ _ := by
          apply integral_mono_ae (hηI.const_mul _) (l2Pair hG2 (wholeWeak hu.1).2.1).1
          filter_upwards [hWa] with x hx
          by_cases hx' : x ∈ Metric.ball z b
          · obtain ⟨hxs, hbnd⟩ := hsupp x hx'
            change s * η x ≤ inner ℝ (η x • e) (W x)
            rw [real_inner_smul_left, ← hx hxs, mul_comm s]
            exact mul_le_mul_of_nonneg_left hbnd.le ((scalarDualBump z hb).nonneg_normed x)
          · have hz0 : η x = 0 := image_eq_zero_of_notMem_tsupport
              (fun hm => hx' (scalarDualBump_support z hb hm))
            change s * η x ≤ inner ℝ (η x • e) (W x)
            simp [hz0]
    exact (not_le_of_gt hTs) (hlower.trans hupper)
  exact hCpbound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show Cp ≤ Ce + Cp by linarith) (Real.rpow_nonneg hr.le _)) lpNorm_nonneg)

end BoundaryLayers
