/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Lift.Reconstruction.Reconstruction
import BoundaryLayers.Proofs.Found.UnitBallWitnessAndSupportingCaps.Main
import BoundaryLayers.Statements.Lip.Iteration
import BoundaryLayers.Statements.Lift.Weight
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import BoundaryLayers.Proofs.Found.SmoothAndCompactEnergyDensity.Main
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Physical half-ball estimates and slab-source density. SZ16 L1356–1386,
SZ17 L925–941 and L1605–1627, PROOF §7.4. -/

open Set MeasureTheory Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private abbrev Tangent (n : Point d) := ↥(ℝ ∙ n)ᗮ

private theorem tangentFrame (n : Point d) (hn : ‖n‖ = 1) :
    ∃ e : WithLp 2 (Tangent n × ℝ) ≃ₗᵢ[ℝ] Point d,
      ∀ y t, e (WithLp.toLp 2 (y, t)) = (y : Point d) - t • n := by
  let k : Submodule ℝ (Point d) := (ℝ ∙ n)ᗮ
  let L : WithLp 2 (Tangent n × ℝ) →ₗ[ℝ] Point d :=
    (k.subtype.coprod (LinearMap.toSpanSingleton ℝ (Point d) (-n))).comp
      (WithLp.linearEquiv 2 ℝ (Tangent n × ℝ)).toLinearMap
  have hL (y : Tangent n) (t : ℝ) : L (WithLp.toLp 2 (y,t)) = (y : Point d) - t • n := by
    simp [L, sub_eq_add_neg]
  have hself : inner ℝ n n = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hnorm (z) : ‖L z‖ = ‖z‖ := by
    let y := (WithLp.ofLp z).1
    let t := (WithLp.ofLp z).2
    have hz : z = WithLp.toLp 2 (y,t) := rfl
    rw [hz, hL, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2, sub_eq_add_neg,
      norm_add_sq_real]
    have hy := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2
    simp [inner_neg_right, real_inner_smul_right, hy, norm_smul, hn]
  have hsurj : Function.Surjective L := by
    intro x
    let c := inner ℝ x n
    have hmem : x - c • n ∈ (ℝ ∙ n)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
        real_inner_smul_right, hself, mul_one, real_inner_comm x n, sub_self]
    refine ⟨WithLp.toLp 2 (⟨x - c • n, hmem⟩, -c), ?_⟩
    rw [hL]
    simp
  let I : WithLp 2 (Tangent n × ℝ) →ₗᵢ[ℝ] Point d := ⟨L, hnorm⟩
  exact ⟨LinearIsometryEquiv.ofSurjective I hsurj, hL⟩

private theorem torusLIntegralTranslate
    {f : Point d → ℝ} (hf : Continuous f) (hp : Periodic f) (a : Point d) :
    ∫⁻ θ, ENNReal.ofReal (f (θ + a)) ∂torus d = ∫⁻ θ, ENNReal.ofReal (f θ) ∂torus d := by
  obtain ⟨g, hg⟩ := TorusContinuousDescend.proof d (fun θ => (f θ : ℂ))
    (Complex.continuous_ofReal.comp hf) (fun θ z => congrArg Complex.ofReal (hp θ z))
  have hgre θ : (g (cellQuotient θ)).re = f θ := by rw [hg, Complex.ofReal_re]
  have hadd (x y : Point d) : cellQuotient (x + y) = cellQuotient x + cellQuotient y := by
    funext i
    simp [cellQuotient]
  let q := cellQuotient (d := d)
  have hq := (TorusQuotientMeasure.proof d).1
  let G := fun x => ENNReal.ofReal (g x).re
  have hG : Measurable G := (Complex.continuous_re.comp g.continuous).measurable.ennreal_ofReal
  calc
    _ = ∫⁻ θ, G (q θ + q a) ∂torus d := by
      congr 1
      funext θ
      simp only [G, q, ← hadd, hgre]
    _ = ∫⁻ x, G (x + q a) := hq.lintegral_comp (hG.comp (measurable_id.add measurable_const))
    _ = ∫⁻ x, G x := (measurePreserving_add_right volume (q a)).lintegral_comp hG
    _ = _ := by rw [← hq.lintegral_comp hG]; congr 1; funext θ; simp only [G, hgre]


private def planeDepth (n x : Point d) (a : ℝ) : Point d × ℝ :=
  (x + (a - inner ℝ x n) • n, a - inner ℝ x n)

private theorem capIntegralLe (n : Point d) (hn : ‖n‖ = 1)
    (e : WithLp 2 (Tangent n × ℝ) ≃ₗᵢ[ℝ] Point d)
    (he : ∀ y t, e (WithLp.toLp 2 (y, t)) = (y : Point d) - t • n)
    (p : Point d) (R : ℝ) (f : Point d × ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x in lipCap (halfSpace n (inner ℝ p n)) p R, f (planeDepth n x (inner ℝ p n)) ≤
      ∫⁻ z in Metric.ball (0 : Tangent n) R ×ˢ Ioo (0 : ℝ) R, f (p + z.1, z.2) := by
  let E : Tangent n × ℝ → Point d := fun z => e (WithLp.toLp 2 z) + p
  have hE : MeasurePreserving E volume volume :=
    (measurePreserving_add_right volume p).comp
      (e.measurePreserving.comp (WithLp.volume_preserving_toLp _ _))
  let cap := lipCap (halfSpace n (inner ℝ p n)) p R
  let fP : Point d → ℝ≥0∞ := fun x => f (planeDepth n x (inner ℝ p n))
  have hcap : MeasurableSet cap := (measurableSet_lt (by fun_prop) measurable_const).inter measurableSet_ball
  have hfP : Measurable fP := hf.comp (by dsimp [planeDepth]; fun_prop)
  rw [← lintegral_indicator hcap, ← hE.lintegral_comp (hfP.indicator hcap),
    ← lintegral_indicator (measurableSet_ball.prod measurableSet_Ioo)]
  apply lintegral_mono
  rintro ⟨y, t⟩
  change cap.indicator fP (E (y,t)) ≤
    (Metric.ball (0 : Tangent n) R ×ˢ Ioo 0 R).indicator (fun z => f (p + z.1, z.2)) (y,t)
  by_cases hx : E (y,t) ∈ cap
  ·
    have hy : inner ℝ (y : Point d) n = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2
    have hdepth : inner ℝ p n - inner ℝ (E (y,t)) n = t := by
      simp [E, he, inner_add_left, inner_sub_left, hy, real_inner_smul_left, hn]
    have ht : 0 < t := by
      rw [← hdepth]
      exact sub_pos.mpr hx.1
    have hnorm : ‖WithLp.toLp 2 (y,t)‖ < R := by
      rw [← e.norm_map]
      have hb : ‖E (y,t) - p‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hx.2
      simpa only [E, add_sub_cancel_right] using hb
    have hsq := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (y,t))
    have hR : 0 < R := (norm_nonneg _).trans_lt hnorm
    have htR : t < R := by
      change ‖WithLp.toLp 2 (y,t)‖ ^ 2 = ‖y‖ ^ 2 + ‖t‖ ^ 2 at hsq
      rw [Real.norm_of_nonneg ht.le] at hsq
      nlinarith [sq_nonneg ‖y‖, sq_lt_sq' (show -R < ‖WithLp.toLp 2 (y,t)‖ by linarith [norm_nonneg (WithLp.toLp 2 (y,t))]) hnorm]
    have hyR : y ∈ Metric.ball (0 : Tangent n) R := by
      rw [Metric.mem_ball, dist_zero_right]
      change ‖WithLp.toLp 2 (y,t)‖ ^ 2 = ‖y‖ ^ 2 + ‖t‖ ^ 2 at hsq
      nlinarith [sq_nonneg ‖t‖, sq_lt_sq' (show -R < ‖WithLp.toLp 2 (y,t)‖ by linarith [norm_nonneg (WithLp.toLp 2 (y,t))]) hnorm]
    have hz : planeDepth n (E (y,t)) (inner ℝ p n) = (p + y, t) := by
      unfold planeDepth
      rw [hdepth]
      change (e (WithLp.toLp 2 (y,t)) + p + t • n, t) = _
      rw [he]
      congr 1
      abel
    rw [indicator_of_mem hx, indicator_of_mem (show (y,t) ∈ Metric.ball (0 : Tangent n) R ×ˢ Ioo 0 R from ⟨hyR, ht, htR⟩)]
    exact (congrArg f hz).le
  · rw [indicator_of_notMem hx]
    exact zero_le


private theorem averagedRectangle (n : Point d) (R : ℝ) (f : Point d × ℝ → ℝ≥0∞)
    (hf : Measurable f) (htranslate : ∀ y t, 0 < t →
      ∫⁻ θ, f (θ + y,t) ∂torus d = ∫⁻ θ, f (θ,t) ∂torus d) :
    (∫⁻ θ, ∫⁻ z in Metric.ball (0 : Tangent n) R ×ˢ Ioo (0 : ℝ) R,
      f (θ + z.1, z.2) ∂volume ∂torus d) ≤
    volume (Metric.ball (0 : Tangent n) R) * ∫⁻ z, f z ∂cylinderMeasure d := by
  have : SFinite (torus d) := by unfold torus; infer_instance
  let B := Metric.ball (0 : Tangent n) R
  let T := Ioo (0 : ℝ) R
  rw [lintegral_lintegral_swap (f := fun (θ : Point d) (z : Tangent n × ℝ) => f (θ + z.1,z.2))
    (hf.comp (by fun_prop)).aemeasurable]
  have hshift : (∫⁻ z in B ×ˢ T, ∫⁻ θ, f (θ + z.1, z.2) ∂torus d) =
      ∫⁻ z in B ×ˢ T, ∫⁻ θ, f (θ, z.2) ∂torus d := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_ball.prod measurableSet_Ioo :
      MeasurableSet (B ×ˢ T))] with z hz
    exact htranslate _ _ hz.2.1
  rw [hshift, Measure.volume_eq_prod, setLIntegral_prod]
  · simp only [lintegral_const, Measure.restrict_apply_univ]
    rw [mul_comm]
    gcongr
    rw [cylinderMeasure, lintegral_prod_symm _ hf.aemeasurable]
    exact lintegral_mono' (Measure.restrict_mono_set volume (show T ⊆ Ioi 0 from fun _ ht => ht.1)) le_rfl
  · apply Measurable.aemeasurable
    exact ((hf.comp measurable_swap).lintegral_prod_right').comp measurable_snd

private theorem slabAverage (f : Point d × ℝ → ℝ≥0∞) (hf : Measurable f)
    (i : ℤ) {B : ℝ≥0∞} (h : ∀ t ∈ Ico ((2 : ℝ) ^ i) (2 ^ (i + 1)),
      ∫⁻ θ, f (θ,t) ∂torus d ≤ B) :
    ∫⁻ z in liftSlab d i, f z ∂cylinderMeasure d ≤ ENNReal.ofReal ((2 : ℝ) ^ i) * B := by
  have : SFinite (torus d) := by unfold torus; infer_instance
  have hm : (cylinderMeasure d).restrict (liftSlab d i) =
      (torus d).prod (volume.restrict (Ico ((2 : ℝ) ^ i) (2 ^ (i + 1)))) := by
    rw [cylinderMeasure, show liftSlab d i = univ ×ˢ Ico ((2 : ℝ) ^ i) (2 ^ (i + 1)) by
      ext z; simp [liftSlab], ← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_restrict measurableSet_Ico]
    congr 1
    rw [inter_eq_left.mpr (show Ico ((2 : ℝ) ^ i) (2 ^ (i + 1)) ⊆ Ioi 0 from
      fun _ ht => (zpow_pos (by norm_num : (0 : ℝ) < 2) i).trans_le ht.1)]
  rw [hm, lintegral_prod_symm _ hf.aemeasurable]
  calc
    _ ≤ ∫⁻ _ in Ico ((2 : ℝ) ^ i) (2 ^ (i + 1)), B := by
      apply lintegral_mono_ae
      exact (ae_restrict_mem measurableSet_Ico).mono h
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ico, zpow_add_one₀ (by norm_num),
        show (2 : ℝ) ^ i * 2 - 2 ^ i = 2 ^ i by ring, mul_comm]


private theorem flatFace (n : Point d) (hn : ‖n‖ = 1) (a : ℝ) :
    frontier (halfSpace n a) = {x | inner ℝ x n = a} := by
  let L := innerSL ℝ n
  have hs : Function.Surjective L := fun t => ⟨t • n, by simp [L, hn]⟩
  have hD : halfSpace n a = L ⁻¹' Iio a := by
    ext x
    exact iff_of_eq (congrArg (· < a) (real_inner_comm n x))
  rw [hD, ← (L.isOpenMap hs).preimage_frontier_eq_frontier_preimage L.continuous, frontier_Iio]
  ext x
  exact iff_of_eq (congrArg (· = a) (real_inner_comm x n))

private theorem depthDerivative (n : Point d) (a : ℝ) (i : Fin d) (x : Point d)
    {q : LiftFunction d m} (hq : DifferentiableAt ℝ q (planeDepth n x a)) :
    derivCoord i (fun y => q (planeDepth n y a)) x = liftDeriv n i q (planeDepth n x a) := by
  let L : Point d →L[ℝ] Point d × ℝ :=
    (ContinuousLinearMap.id ℝ (Point d) - (innerSL ℝ n).smulRight n).prod (-innerSL ℝ n)
  have hL (y : Point d) : planeDepth n y a = L y + (a • n, a) := by
    simp only [planeDepth, L, ContinuousLinearMap.prod_apply, sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      neg_apply, Prod.mk_add_mk]
    rw [real_inner_comm n y, sub_smul]
    congr 1 <;> abel
  have hd : HasFDerivAt (fun y => planeDepth n y a) L x := by
    simp_rw [hL]
    exact L.hasFDerivAt.add_const _
  have hi : L (basis i) = (project n (basis i), -n i) := by
    simp [L, project, basis, EuclideanSpace.inner_single_right]
  change fderiv ℝ (q ∘ fun y => planeDepth n y a) x (basis i) = _
  rw [(hq.hasFDerivAt.comp x hd).fderiv, ContinuousLinearMap.comp_apply, hi, liftDeriv]

private theorem fieldBelow (bc : BoundaryCondition) (A : Coeff d m)
    (n : Point d) (hn : ‖n‖ = 1) (p : Point d) {R : ℝ}
    (F : Fin d → LiftFunction d m) (u : Field d m)
    (hu : SmoothNear {x | inner ℝ x n ≤ inner ℝ p n} u)
    (hgrad : ∀ i x, inner ℝ x n ≤ inner ℝ p n →
      derivCoord i u x = F i (planeDepth n x (inner ℝ p n)))
    (hD : bc = .dirichlet → ∀ x, inner ℝ x n = inner ℝ p n → u x = 0)
    (Q : Fin d → LiftFunction d m)
    (hQ : ∀ i, SmoothNear (cylinder d) (Q i))
    (hQeq : ∀ i z, Q i z = vec fun α => liftAct A n (liftStack F) z (i, α))
    (hdiv : ∀ θ t, 0 < t → t < R → (∑ i, liftDeriv n i (Q i) (θ,t)) = 0)
    (hN : bc = .conormal → ∀ θ, (∑ i, n i • Q i (θ,0)) = 0) :
    ConstantPatch bc (halfSpace n (inner ℝ p n)) (fun _ => n) p R A 0 u := by
  let a := inner ℝ p n
  have hclosed : closure (lipCap (halfSpace n a) p R) ⊆ {x | inner ℝ x n ≤ a} := by
    apply closure_minimal _ (isClosed_le (by fun_prop) continuous_const)
    exact fun _ hx => hx.1.le
  have hflux i x (hx : inner ℝ x n ≤ a) : flux A u i x = Q i (planeDepth n x a) := by
    rw [hQeq]
    have hz : (planeDepth n x a).1 - (planeDepth n x a).2 • n = x := by
      dsimp [planeDepth]
      abel
    simp only [liftAct, liftStack, actOnGradient, flux, hgrad _ _ hx, hz, vec, WithLp.ofLp_toLp, a]
  obtain ⟨V, hV, hVu, hcont⟩ := hu
  refine ⟨⟨V, hV, hclosed.trans hVu, hcont⟩, ?_, ?_⟩
  · intro x hx
    have hxl : inner ℝ x n < a := hx.1
    have ht : 0 < a - inner ℝ x n := sub_pos.mpr hxl
    have hR : a - inner ℝ x n < R := by
      have hd : ‖p - x‖ < R := by simpa [Metric.mem_ball, dist_eq_norm', lipCap] using hx.2
      rw [show a - inner ℝ x n = inner ℝ (p - x) n by rw [inner_sub_left]]
      exact (le_abs_self _).trans_lt ((by simpa [hn] using abs_real_inner_le_norm (p - x) n : |inner ℝ (p - x) n| ≤ ‖p - x‖).trans_lt hd)
    have hd i : derivCoord i (flux A u i) x = liftDeriv n i (Q i) (planeDepth n x a) := by
      have he : flux A u i =ᶠ[𝓝 x] fun y => Q i (planeDepth n y a) := by
        filter_upwards [(isOpen_lt (by fun_prop : Continuous fun y : Point d => inner ℝ y n)
          continuous_const).mem_nhds hxl] with y hy
        exact hflux i y (le_of_lt hy)
      obtain ⟨U, hU, hsub, hC⟩ := hQ i
      have hdq := (hC.contDiffAt (hU.mem_nhds (hsub (show planeDepth n x a ∈ cylinder d from ht.le)))).differentiableAt
        (by simp)
      unfold derivCoord at *
      exact (congrArg (fun L : Point d →L[ℝ] Value m => L (basis i)) he.fderiv_eq).trans
        (depthDerivative n a i x hdq)
    simp only [ellipticOp, hd]
    exact neg_eq_zero.mpr (hdiv _ _ ht hR)
  · have hface (x : Point d) (hx : x ∈ frontier (halfSpace n a) ∩ Metric.ball p R) :
        inner ℝ x n = a := by
      have hx' := hx.1
      rwa [flatFace n hn] at hx'
    cases bc with
    | dirichlet =>
      exact fun x hx => hD rfl x (hface x hx)
    | conormal =>
      intro x hx
      have hx' := hface x hx
      simp only [conormal, hflux _ _ hx'.le, planeDepth, hx', sub_self, zero_smul, add_zero]
      exact hN rfl x


private theorem nearStackAndRows (A : Coeff d m) (ha : SmoothCoefficients A) (n : Point d)
    (F : Fin d → LiftFunction d m) (hF : LiftFluxData F) :
    SmoothNear (cylinder d) (liftStack F) ∧
      ∀ i : Fin d, SmoothNear (cylinder d)
        (fun z => vec fun α => liftAct A n (liftStack F) z (i, α)) := by
  choose U ho hsub hcont using fun i => (hF i).1
  let V := ⋂ i, U i
  have hV : IsOpen V := isOpen_iInter_of_finite ho
  have hcV : cylinder d ⊆ V := fun x hx => mem_iInter.mpr fun i => hsub i hx
  have hf i α : ContDiffOn ℝ ∞ (fun z => F i z α) V :=
    (contDiffOn_piLp 2).1 ((hcont i).mono (iInter_subset _ i)) α
  refine ⟨⟨V, hV, hcV, contDiffOn_piLp' 2 (fun p => hf p.1 p.2)⟩, fun i =>
    ⟨V, hV, hcV, contDiffOn_piLp' 2 (fun α => ?_)⟩⟩
  change ContDiffOn ℝ ∞ (fun z => ∑ j, ∑ β, A (z.1 - z.2 • n) i j α β * F j z β) V
  refine ContDiffOn.sum fun j _ => ContDiffOn.sum fun β _ => ?_
  exact ((ha.2 i j α β).comp (by fun_prop)).contDiffOn.mul (hf j β)

private theorem squareNormIntegral {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {g : X → E} (hg : MemLp g 2 μ) :
    ENNReal.ofReal (normLp 2 μ g ^ 2) = ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ := by
  have he : exponent 2 = 2 := by norm_num [exponent]
  rw [normLp, he, ENNReal.ofReal_pow lpNorm_nonneg, ofReal_lpNorm hg,
    eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hg.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_enorm, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num [ENNReal.rpow_natCast]

private def crossSectionVolume (d : ℕ) : ℝ :=
  (Real.sqrt Real.pi) ^ (d - 1) / Real.Gamma (((d - 1 : ℕ) : ℝ) / 2 + 1)

private theorem tangentBallVolume {d : ℕ} (hd : 2 ≤ d) {n : Point d} (hn : ‖n‖ = 1)
    {R : ℝ} (hR : 0 ≤ R) :
    volume (Metric.ball (0 : Tangent n) R) =
      ENNReal.ofReal (crossSectionVolume d * R ^ (d - 1)) := by
  have hn₀ : n ≠ 0 := by intro h; simp [h] at hn
  have ht : Module.finrank ℝ (Tangent n) = d - 1 := by
    have hh := (ℝ ∙ n).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hn₀, finrank_euclideanSpace, Fintype.card_fin] at hh
    change 1 + Module.finrank ℝ (Tangent n) = d at hh
    omega
  have : Nontrivial (Tangent n) := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hv : 0 ≤ crossSectionVolume d := by
    unfold crossSectionVolume
    exact div_nonneg (by positivity) (Real.Gamma_pos_of_pos (by positivity)).le
  rw [InnerProductSpace.volume_ball, ht, ENNReal.ofReal_mul hv, ENNReal.ofReal_pow hR, mul_comm]
  rfl

/-- The square of the separated-slab bound follows from the flat estimate
of SZ16 L1356–1386 by averaging the physical realization over boundary phase. -/
private theorem smoothSlabBound (lip : LipPatchLipschitz.Stmt) (hd : 2 ≤ d)
    (Ω : Domain d) {ℓ M : ℝ} (hℓ : 0 < ℓ) (hM : 0 ≤ M) :
    ∃ B > 0, ∀ A : Coeff d m, Elliptic ℓ A → SmoothCoefficients A →
      CoefficientBound (2 * d + 6) M A →
      ∀ bc (n : Point d), ‖n‖ = 1 → ∀ i j : ℤ, i + 3 < j →
      ∀ (F : Fin d → LiftFunction d m) (_hF : LiftFluxData F)
        (hF₂ : MemLp (liftStack F) 2 (cylinderMeasure d)),
      hF₂.toLp (liftStack F) ∈ liftEnergySpace bc n →
      let Q : Fin d → LiftFunction d m := fun i z => vec fun α => liftAct A n (liftStack F) z (i, α)
      (∀ θ t, 0 < t → t < (2 : ℝ) ^ j → (∑ i, liftDeriv n i (Q i) (θ,t)) = 0) →
      (bc = .conormal → ∀ θ, (∑ i, n i • Q i (θ,0)) = 0) →
      liftSlabNorm i (hF₂.toLp (liftStack F)) ≤
        B * Real.sqrt ((2 : ℝ) ^ (i - j)) * ‖hF₂.toLp (liftStack F)‖ := by
  obtain ⟨C, hC, hLip⟩ := lip Ω hd m ℓ M hℓ hM
  let V := crossSectionVolume d
  have hV : 0 ≤ V := by
    unfold V crossSectionVolume
    exact div_nonneg (by positivity) (Real.Gamma_pos_of_pos (by positivity)).le
  let B := √(1 + C ^ 2 * V)
  have hB : 0 < B := Real.sqrt_pos.2 (by positivity)
  refine ⟨B, hB, ?_⟩
  intro A he ha hA bc n hn i j hij F hF hF₂ hspace Q hdiv hN
  let R := (2 : ℝ) ^ j
  have hR : 0 < R := by dsimp [R]; positivity
  let W := hF₂.toLp (liftStack F)
  classical
  let f : Point d × ℝ → ℝ≥0∞ := (cylinder d).indicator (fun z => ‖liftStack F z‖ₑ ^ 2)
  obtain ⟨⟨U, ho, hsub, hcont⟩, hQ⟩ := nearStackAndRows A ha n F hF
  have hen (v : Vec (Fin d × Fin m)) : ENNReal.ofReal (‖v‖ ^ 2) = ‖v‖ₑ ^ 2 := by
    rw [ENNReal.ofReal_pow (norm_nonneg v)]
    exact congrArg (fun x : ℝ≥0∞ => x ^ 2) (ofReal_norm v)
  have hmeas : Measurable f := by
    have hc : MeasurableSet (cylinder d) := measurableSet_le measurable_const measurable_snd
    have hc' : ContinuousOn (fun z => ENNReal.ofReal (‖liftStack F z‖ ^ 2)) (cylinder d) :=
      ENNReal.continuous_ofReal.comp_continuousOn ((hcont.continuousOn.mono hsub).norm.pow 2)
    have hfun : f = (cylinder d).piecewise (fun z => ENNReal.ofReal (‖liftStack F z‖ ^ 2)) (fun _ => 0) := by
      funext z
      by_cases hz : z ∈ cylinder d <;> simp [f, hz, hen]
    rw [hfun]
    exact hc'.measurable_piecewise continuousOn_const hc
  have hf z (hz : 0 ≤ z.2) : f z = ‖liftStack F z‖ₑ ^ 2 := indicator_of_mem (show z ∈ cylinder d from hz) _
  have htranslate (y : Point d) (t : ℝ) (ht : 0 < t) :
      ∫⁻ θ, f (θ + y,t) ∂torus d = ∫⁻ θ, f (θ,t) ∂torus d := by
    have hs : Continuous (fun θ => liftStack F (θ,t)) :=
      continuous_iff_continuousAt.mpr fun θ =>
        ((hcont.contDiffAt (ho.mem_nhds (hsub ht.le))).continuousAt.comp
          (continuous_id.prodMk continuous_const).continuousAt)
    have hp : Periodic (fun θ => ‖liftStack F (θ,t)‖ ^ 2) := by
      intro θ k
      have heq : liftStack F (θ + lattice k,t) = liftStack F (θ,t) := PiLp.ext fun (p : Fin d × Fin m) => congrArg (fun v : Value m => v p.2) ((hF p.1).2.1 t ht.le θ k)
      exact congrArg (fun v : Vec (Fin d × Fin m) => ‖v‖ ^ 2) heq
    have hfe (θ : Point d) : f (θ,t) = ENNReal.ofReal (‖liftStack F (θ,t)‖ ^ 2) := by
      rw [hf (θ,t) ht.le, hen]
    simp_rw [hfe]
    exact torusLIntegralTranslate (hs.norm.pow _) hp y
  obtain ⟨e, he'⟩ := tangentFrame n hn
  let J (p : Point d) := ∫⁻ z in Metric.ball (0 : Tangent n) R ×ˢ Ioo (0 : ℝ) R,
    f (p + z.1,z.2) ∂volume
  let D := ENNReal.ofReal (C ^ 2 * R ^ (-(d : ℝ)))
  have hpoint (p : Point d) (t : ℝ) (ht : t ∈ Ico ((2 : ℝ) ^ i) (2 ^ (i + 1))) :
      f (p,t) ≤ D * J p := by
    let a := inner ℝ p n
    let H := halfSpace n a
    obtain ⟨u, hu, huGrad, huD⟩ := LiftProjectedLeaf.proof d m bc n hn F hF hF₂ hspace a 0
    have hgrad i x (hx : inner ℝ x n ≤ a) :
        derivCoord i u x = F i (planeDepth n x a) := by
      simpa [planeDepth] using huGrad i x hx
    have hpatch := fieldBelow bc A n hn p F u hu hgrad huD Q hQ (fun _ _ => rfl) hdiv hN
    have hclass : InDomainClass Ω H (fun _ => n) := Or.inr (Or.inl ⟨n, hn, a, rfl, fun _ _ => rfl⟩)
    have hp : p ∈ closure H := frontier_subset_closure (by simp [H, flatFace n hn, a])
    have hRad : LipRadius H R := ⟨hR, Or.inr (Or.inr ⟨n, a, hn, rfl⟩)⟩
    have hA1 : oscillating A 1 = A := by funext x; simp [oscillating]
    rw [← hA1] at hpatch
    obtain ⟨hm, huv, _⟩ := hLip A he ha hA H (fun _ => n) hclass bc p R 1 0 u hp hRad one_pos hpatch
    have ht₀ : 0 < t := (zpow_pos (by norm_num : (0 : ℝ) < 2) i).trans_le ht.1
    have htR : t < R / 2 := by
      have h := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show i + 1 ≤ j - 1 by omega)
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one] at h
      exact ht.2.trans_le h
    have hnself : inner ℝ n n = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
    let x := p - t • n
    have hxinner : inner ℝ x n = a - t := by
      simp only [x, a, inner_sub_left, real_inner_smul_left, hnself, mul_one]
    have hxH : x ∈ H := by change inner ℝ x n < a; rw [hxinner]; linarith
    have hx : x ∈ lipCap (closure H) p (R / 2) := by
      refine ⟨subset_closure hxH, ?_⟩
      rw [Metric.mem_ball, dist_eq_norm, show x - p = -(t • n) by dsimp [x]; abel,
        norm_neg, norm_smul, Real.norm_of_nonneg ht₀.le, hn, mul_one]
      exact htR
    have hG y (hy : inner ℝ y n ≤ a) : gradVec u y = liftStack F (planeDepth n y a) :=
      PiLp.ext fun ⟨k, α⟩ => congrArg (fun v : Value m => v α) (hgrad k y hy)
    have hpt := huv x hx
    have hxArg : planeDepth n x a = (p,t) := by
      simp [planeDepth, hxinner, x]
    rw [hG x hxH.le, hxArg] at hpt
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hpt 2
    have hsq' : ‖liftStack F (p,t)‖ ^ 2 ≤
        (C ^ 2 * R ^ (-(d : ℝ))) * normLp 2 (volume.restrict (lipCap H p R)) (gradVec u) ^ 2 := by
      simpa [norm_zero, mul_pow, ← Real.rpow_mul_natCast hR.le, mul_assoc] using hsq
    have hcInt : ∫⁻ y in lipCap H p R, ‖gradVec u y‖ₑ ^ 2 ≤ J p := by
      apply le_trans _ (capIntegralLe n hn e he' p R f hmeas)
      apply le_of_eq
      apply lintegral_congr_ae
      have hc : MeasurableSet (lipCap H p R) :=
        (measurableSet_lt (by fun_prop) measurable_const).inter measurableSet_ball
      filter_upwards [ae_restrict_mem hc] with y hy
      have hy' : inner ℝ y n < a := hy.1
      rw [hG y hy'.le, hf _ (sub_nonneg.2 hy'.le)]
    rw [hf (p,t) ht₀.le, ← hen]
    exact (ENNReal.ofReal_le_ofReal hsq').trans (by
      rw [ENNReal.ofReal_mul (by positivity), squareNormIntegral hm]
      exact mul_le_mul' le_rfl hcInt)
  have hball := tangentBallVolume hd hn hR.le
  have hFin : (∫⁻ z, f z ∂cylinderMeasure d) = ENNReal.ofReal (‖W‖ ^ 2) := by
    have h := hF₂.coeFn_toLp
    have : SFinite (torus d) := by unfold torus; infer_instance
    have hdep : ∀ᵐ z ∂cylinderMeasure d, 0 ≤ z.2 := by
      rw [cylinderMeasure, Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const measurable_snd)]
      exact ae_of_all _ fun _ => (ae_restrict_mem measurableSet_Ioi).mono fun _ ht => ht.le
    have hnormW : normLp 2 (cylinderMeasure d) W = ‖W‖ := by
      rw [normLp, Lp.norm_def]; norm_num [exponent, lpNorm]
    rw [← hnormW, squareNormIntegral (Lp.memLp W)]
    apply lintegral_congr_ae
    filter_upwards [h, hdep] with z hz h0
    rw [hf _ h0, hz]
  have hJ : ∫⁻ p, J p ∂torus d ≤
      ENNReal.ofReal (V * R ^ (d - 1)) * ENNReal.ofReal (‖W‖ ^ 2) := by
    rw [← hball, ← hFin]
    exact averagedRectangle n R f hmeas htranslate
  have hbound : (∫⁻ z in liftSlab d i, f z ∂cylinderMeasure d) ≤
      ENNReal.ofReal ((C ^ 2 * V) * ((2 : ℝ) ^ (i - j)) * ‖W‖ ^ 2) := by
    have : SFinite (torus d) := by unfold torus; infer_instance
    have hJm : Measurable J := Measurable.lintegral_prod_right (hmeas.comp (by fun_prop))
    have hs := slabAverage f hmeas i (B := D * (ENNReal.ofReal (V * R ^ (d - 1)) * ENNReal.ofReal (‖W‖ ^ 2)))
      (fun t ht => (lintegral_mono fun p => hpoint p t ht).trans (by
        rw [lintegral_const_mul D hJm]
        exact mul_le_mul' le_rfl hJ))
    refine hs.trans_eq ?_
    dsimp [D]
    rw [← ENNReal.ofReal_mul (show 0 ≤ V * R ^ (d - 1) by positivity),
      ← ENNReal.ofReal_mul (show 0 ≤ C ^ 2 * R ^ (-(d : ℝ)) by positivity),
      ← ENNReal.ofReal_mul (show 0 ≤ (2 : ℝ) ^ i by positivity)]
    congr 1
    have hRpow : R ^ (-(d : ℝ)) * R ^ (d - 1 : ℕ) = R⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hR,
        show -(d : ℝ) + (↑(d - 1 : ℕ) : ℝ) = -1 by
          rw [Nat.cast_sub (by omega)]; push_cast; ring, Real.rpow_neg_one]
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
    calc
      _ = (C ^ 2 * V) * ((2 : ℝ) ^ i) * (R ^ (-(d : ℝ)) * R ^ (d - 1)) * ‖W‖ ^ 2 := by ring
      _ = _ := by rw [hRpow]; dsimp [R]; ring
  have hnorm : ENNReal.ofReal (liftSlabNorm i W ^ 2) =
      ∫⁻ z in liftSlab d i, f z ∂cylinderMeasure d := by
    rw [liftSlabNorm, squareNormIntegral ((Lp.memLp W).restrict _)]
    apply lintegral_congr_ae
    have hs : MeasurableSet (liftSlab d i) := measurableSet_Ico.preimage measurable_snd
    filter_upwards [ae_restrict_mem hs, hF₂.coeFn_toLp.filter_mono
      (ae_mono Measure.restrict_le_self)] with z hz hzW
    have h0 : 0 ≤ z.2 := (zpow_pos (by norm_num : (0 : ℝ) < 2) i).le.trans hz.1
    rw [hf _ h0, hzW]
  have hsq := (ENNReal.ofReal_le_ofReal_iff (show 0 ≤
    (C ^ 2 * V) * ((2 : ℝ) ^ (i - j)) * ‖W‖ ^ 2 by positivity)).1 (hnorm.trans_le hbound)
  change liftSlabNorm i W ≤ _
  apply (sq_le_sq₀ (show 0 ≤ liftSlabNorm i W from lpNorm_nonneg) (by positivity)).1
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  exact hsq.trans (by nlinarith [mul_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (i-j)) (sq_nonneg ‖W‖)])

private def openCell (d : ℕ) : Set (Point d) := {x | ∀ i, x i ∈ Ioo (0 : ℝ) 1}

private theorem openCellOpen (d : ℕ) : IsOpen (openCell d) := by
  rw [show openCell d = ⋂ i : Fin d, (fun x : Point d => x i) ⁻¹' Ioo (0 : ℝ) 1 by
    ext x; simp [openCell]]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)

private theorem openCellAE (d : ℕ) : openCell d =ᵐ[(volume : Measure (Point d))] cell d := by
  have hbox : (univ.pi fun _ : Fin d => Ioo (0 : ℝ) 1) =ᵐ[volume]
      (univ.pi fun _ : Fin d => Ico (0 : ℝ) 1) :=
    Measure.univ_pi_Ioo_ae_eq_Icc.trans Measure.univ_pi_Ico_ae_eq_Icc.symm
  have h := (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae hbox
  exact h.mono fun x hx => by simpa [openCell, cell] using hx

private theorem restrictSlabOpenCell (d : ℕ) (j : ℤ) :
    (cylinderMeasure d).restrict (liftSlab d j) =
      volume.restrict (openCell d ×ˢ Ioo ((2 : ℝ) ^ j) (2 ^ (j + 1))) := by
  have : SFinite (torus d) := by unfold torus; infer_instance
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_congr_set (openCellAE d),
    Measure.restrict_congr_set Ioo_ae_eq_Ico, ← torus, cylinderMeasure,
    show liftSlab d j = univ ×ˢ Ico ((2 : ℝ) ^ j) (2 ^ (j + 1)) by ext x; simp [liftSlab],
    ← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_restrict measurableSet_Ico,
    inter_eq_left.mpr]
  exact fun t ht => (zpow_pos (by norm_num : (0 : ℝ) < 2) j).trans_le ht.1

private theorem openCellBounded (d : ℕ) : Bornology.IsBounded (openCell d) := by
  refine (isCompact_closedBall (0 : Point d) (Real.sqrt d)).isBounded.subset ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity), EuclideanSpace.real_norm_sq_eq]
  calc
    ∑ i, x i ^ 2 ≤ ∑ _ : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
      by simpa using pow_le_pow_left₀ (hx i).1.le (hx i).2.le 2
    _ = _ := by simp

private theorem smoothApproxCell (j : ℤ) (G : LiftLp d m) :
    ∃ f : ℕ → (Point d × ℝ → Vec (Fin d × Fin m)), (∀ n, ContDiff ℝ ∞ (f n) ∧
      HasCompactSupport (f n) ∧ tsupport (f n) ⊆ openCell d ×ˢ Ioo ((2 : ℝ) ^ j) (2 ^ (j + 1))) ∧
      Tendsto (fun n => normLp 2 ((cylinderMeasure d).restrict (liftSlab d j)) (f n - (⇑G : Point d × ℝ → Vec (Fin d × Fin m)))) atTop (𝓝 0) := by
  let U := openCell d ×ˢ Ioo ((2 : ℝ) ^ j) (2 ^ (j + 1))
  let e₀ : WithLp 2 (Point d × ℝ) ≃ₗᵢ[ℝ] Point (d + 1) :=
    (stdOrthonormalBasis ℝ (WithLp 2 (Point d × ℝ))).repr.trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (by
        rw [LinearEquiv.finrank_eq (WithLp.linearEquiv 2 ℝ (Point d × ℝ)), Module.finrank_prod]
        simp)))
  let e : (Point d × ℝ) ≃L[ℝ] Point (d + 1) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Point d) ℝ).symm.trans e₀.toContinuousLinearEquiv
  have hme : MeasurePreserving e volume volume :=
    e₀.measurePreserving.comp (WithLp.volume_preserving_toLp _ _)
  have hme' : MeasurePreserving e.symm volume volume :=
    (WithLp.volume_preserving_ofLp _ _).comp e₀.symm.measurePreserving
  let V := e.symm ⁻¹' U
  have hV : IsOpen V := ((openCellOpen d).prod isOpen_Ioo).preimage e.symm.continuous
  have hVimg : V = e '' U := by
    ext x
    constructor
    · intro hx
      exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      simpa [V] using hy
  have hVb : Bornology.IsBounded V := by
    rw [hVimg]
    exact e.toContinuousLinearMap.lipschitzWith.isBounded_image ((openCellBounded d).prod (isCompact_Icc.isBounded.subset Ioo_subset_Icc_self))
  have hVne : V.Nonempty := by
    rw [hVimg]
    have hθ : vec (fun _ : Fin d => (1 / 2 : ℝ)) ∈ openCell d := by intro i; constructor <;> norm_num [vec]
    have hlt : (2 : ℝ) ^ j < 2 ^ (j + 1) := zpow_lt_zpow_right₀ (by norm_num) (by omega)
    obtain ⟨t, ht⟩ := nonempty_Ioo.mpr hlt
    exact (show U.Nonempty from ⟨(vec (fun _ : Fin d => (1 / 2 : ℝ)), t), hθ, ht⟩).image e
  let A := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finProdFinEquiv : Fin d × Fin m ≃ Fin (d * m))
  let g : Field (d + 1) (d * m) := fun x => A (G (e.symm x))
  have hp := hme'.restrict_preimage (show MeasurableSet U from ((openCellOpen d).prod isOpen_Ioo).measurableSet)
  have hG : MemLp G 2 (volume.restrict U) := by
    rw [← restrictSlabOpenCell]
    exact (Lp.memLp G).restrict _
  have hg : MemLp g 2 (volume.restrict V) :=
    A.isometry.lipschitzWith.comp_memLp (map_zero A) (hG.comp_measurePreserving hp)
  obtain ⟨φ, hφ, hlim⟩ := CompactTestDensity.proof V hV hVne hVb false g hg (by simp)
  let f := fun n x => A.symm (φ n (e x))
  refine ⟨f, fun n => ?_, ?_⟩
  · have hC := A.symm.toContinuousLinearEquiv.contDiff.comp ((hφ n).1.1.comp e.contDiff)
    have hs : tsupport (f n) ⊆ e ⁻¹' tsupport (φ n) := by
      apply closure_minimal _ (isClosed_closure.preimage e.continuous)
      intro x hx
      exact subset_tsupport _ (fun h0 => hx (by simp [f, h0]))
    exact ⟨hC, (e.toHomeomorph.isCompact_preimage.mpr (hφ n).1.2.1).of_isClosed_subset isClosed_closure hs,
      hs.trans fun x hx => by
        have h := (hφ n).1.2.2 rfl hx
        change e.symm (e x) ∈ U at h
        rwa [e.symm_apply_apply] at h⟩
  · have he := hme.restrict_preimage hV.measurableSet
    have heU : e ⁻¹' V = U := by ext x; simp [V]
    rw [heU] at he
    have hnorm (n : ℕ) : normLp 2 ((cylinderMeasure d).restrict (liftSlab d j)) (f n - (⇑G : Point d × ℝ → Vec (Fin d × Fin m))) =
        normLp 2 (volume.restrict V) (φ n - g) := by
      rw [restrictSlabOpenCell]
      unfold normLp lpNorm
      congr 1
      rw [← eLpNorm_comp_measurePreserving ((hφ n).2.1.sub hg).aestronglyMeasurable he]
      apply eLpNorm_congr_norm_ae
      · exact ((A.symm.toContinuousLinearEquiv.contDiff.comp ((hφ n).1.1.comp e.contDiff)).continuous.aestronglyMeasurable).sub hG.aestronglyMeasurable
      · exact ((hφ n).2.1.sub hg).aestronglyMeasurable.comp_quasiMeasurePreserving he.quasiMeasurePreserving
      · exact ae_of_all _ fun x => by
          have hx : (φ n - g) (e x) = A ((f n - (⇑G : Point d × ℝ → Vec (Fin d × Fin m))) x) := by
            simp [g, f, map_sub]
          rw [Function.comp_apply, hx, A.norm_map]
    simpa only [hnorm] using hlim


private def phaseCopies {E : Type*} [NormedAddCommGroup E] (f : Point d × ℝ → E)
    (z : Point d × ℝ) : E := ∑' k : Fin d → ℤ, f (z.1 + lattice k, z.2)

private theorem phaseCopiesSmooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point d × ℝ → E} (hf : ContDiff ℝ ∞ f) (hs : ∀ z, f z ≠ 0 → z.1 ∈ openCell d) :
    ContDiff ℝ ∞ (phaseCopies f) := by
  classical
  rw [contDiff_iff_contDiffAt]
  intro z
  obtain ⟨N, hN⟩ := exists_nat_gt (‖z.1‖ + 2)
  let S : Set (Fin d → ℤ) := {k | ∀ i, k i ∈ Icc (-(N : ℤ)) N}
  have hS : S.Finite := Set.Finite.pi' (fun _ => Set.finite_Icc _ _)
  have hEq : phaseCopies f =ᶠ[𝓝 z] fun w => ∑ k ∈ hS.toFinset, f (w.1 + lattice k, w.2) := by
    filter_upwards [(isOpen_lt (continuous_fst.dist continuous_const) continuous_const).mem_nhds
      (show dist z.1 z.1 < (1 : ℝ) by simp)] with w hw
    apply tsum_eq_sum
    intro k hk
    by_contra hne
    have hc := hs _ hne
    apply hk
    rw [Set.Finite.mem_toFinset]
    intro i
    have hcoord : |w.1 i - z.1 i| < 1 := by
      exact (PiLp.norm_apply_le (w.1 - z.1) i).trans_lt (by simpa [dist_eq_norm] using hw)
    have hzcoord : |z.1 i| ≤ ‖z.1‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z.1 i
    have hθ : 0 < w.1 i + (k i : ℝ) ∧ w.1 i + (k i : ℝ) < 1 := hc i
    rw [abs_lt] at hcoord
    rw [abs_le] at hzcoord
    exact ⟨by exact_mod_cast (show -(N : ℝ) ≤ k i by linarith),
      by exact_mod_cast (show (k i : ℝ) ≤ N by linarith)⟩
  apply ContDiffAt.congr_of_eventuallyEq _ hEq
  exact (ContDiff.sum fun k _ => hf.comp (by fun_prop)).contDiffAt

private theorem phaseCopiesPeriodic {E : Type*} [NormedAddCommGroup E]
    (f : Point d × ℝ → E) (t : ℝ) : Periodic (fun θ => phaseCopies f (θ,t)) := by
  intro θ k
  unfold phaseCopies
  let e : (Fin d → ℤ) ≃ (Fin d → ℤ) := Equiv.addLeft k
  calc
    (∑' z, f (θ + lattice k + lattice z, t)) = ∑' z, f (θ + lattice (e z), t) := by
      apply tsum_congr
      intro z
      congr 2
      apply PiLp.ext
      intro i
      change θ i + (k i : ℝ) + (z i : ℝ) = θ i + ((k i + z i : ℤ) : ℝ)
      push_cast
      ring
    _ = _ := e.tsum_eq (fun z => f (θ + lattice z, t))

private theorem phaseCopiesOnCell {E : Type*} [NormedAddCommGroup E]
    {f : Point d × ℝ → E} (hs : ∀ z, f z ≠ 0 → z.1 ∈ openCell d)
    {z : Point d × ℝ} (hz : z.1 ∈ cell d) : phaseCopies f z = f z := by
  unfold phaseCopies
  rw [tsum_eq_single (0 : Fin d → ℤ)]
  · have hz₀ : lattice (0 : Fin d → ℤ) = 0 := by ext i; simp [lattice, vec]
    rw [hz₀, add_zero]
  · intro k hk
    by_contra hne
    have hc := hs _ hne
    apply hk
    funext i
    have h : 0 < z.1 i + (k i : ℝ) ∧ z.1 i + (k i : ℝ) < 1 := hc i
    have hz' := hz i
    have hl : (-1 : ℤ) < k i := by exact_mod_cast (show (-1 : ℝ) < k i by linarith [hz'.2])
    have hu : k i < (1 : ℤ) := by exact_mod_cast (show (k i : ℝ) < 1 by linarith [hz'.1])
    change k i = 0
    omega

private theorem phaseCopiesSupport {E : Type*} [NormedAddCommGroup E]
    {f : Point d × ℝ → E} {a b : ℝ}
    (hs : tsupport f ⊆ openCell d ×ˢ Ioo a b) {z : Point d × ℝ} (hz : z.2 ∉ Ioo a b) :
    phaseCopies f z = 0 := by
  unfold phaseCopies
  have h (k : Fin d → ℤ) : f (z.1 + lattice k,z.2) = 0 := by
    by_contra hn
    exact hz (hs (subset_tsupport _ hn)).2
  simp only [h, tsum_zero]


private theorem cylinderCellAE (d : ℕ) :
    ∀ᵐ z ∂cylinderMeasure d, z.1 ∈ cell d := by
  have : SFinite (torus d) := by unfold torus; infer_instance
  have hc : MeasurableSet (cell d) := by
    rw [show cell d = ⋂ i : Fin d, (fun x : Point d => x i) ⁻¹' Ico (0 : ℝ) 1 by ext x; simp [cell]]
    exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (PiLp.continuous_apply 2 _ i).measurable
  rw [cylinderMeasure, Measure.ae_prod_iff_ae_ae (hc.preimage measurable_fst)]
  exact (ae_restrict_mem hc).mono fun _ hx => ae_of_all _ fun _ => hx

private theorem smoothDepthMem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point d × ℝ → E} (hc : ContDiff ℝ ∞ f) {a b : ℝ}
    (hs : ∀ z, z.2 ∉ Ioo a b → f z = 0) (r : ℕ) :
    MemLp (iteratedFDeriv ℝ r f) 2 (cylinderMeasure d) := by
  let K : Set (Point d × ℝ) := Metric.closedBall 0 (Real.sqrt d) ×ˢ Icc a b
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hc' := hc.continuous_iteratedFDeriv (m := r) (by simp)
  obtain ⟨B, hB⟩ := hK.bddAbove_image hc'.norm.continuousOn
  have hcell : cell d ⊆ Metric.closedBall 0 (Real.sqrt d) := by
    intro θ hθ
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity), EuclideanSpace.real_norm_sq_eq]
    calc
      ∑ i, θ i ^ 2 ≤ ∑ _ : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        simpa using pow_le_pow_left₀ (hθ i).1 (hθ i).2.le 2
      _ = _ := by simp
  have hzero (z : Point d × ℝ) (hz : z.2 ∉ Icc a b) : iteratedFDeriv ℝ r f z = 0 := by
    have hEq : f =ᶠ[𝓝 z] (0 : Point d × ℝ → E) := by
      filter_upwards [(isClosed_Icc.preimage continuous_snd).isOpen_compl.mem_nhds hz] with x hx
      exact hs x (fun h => hx (Ioo_subset_Icc_self h))
    rw [(hEq.iteratedFDeriv ℝ r).eq_of_nhds, iteratedFDeriv_zero]; rfl
  have hme : MeasurableSet K := measurableSet_closedBall.prod measurableSet_Icc
  have hcomp : HasCompactSupport (K.indicator (iteratedFDeriv ℝ r f)) :=
    hK.of_isClosed_subset isClosed_closure (closure_minimal support_indicator_subset hK.isClosed)
  have hm : MemLp (K.indicator (iteratedFDeriv ℝ r f)) 2 (cylinderMeasure d) := by
    have hh : IsFiniteMeasureOnCompacts (cylinderMeasure d) := by
      unfold cylinderMeasure torus
      rw [Measure.prod_restrict]
      infer_instance
    exact hcomp.memLp_of_bound (hc'.aestronglyMeasurable.indicator hme) (max B 0)
      (ae_of_all _ fun z => by
        by_cases hz : z ∈ K
        · rw [indicator_of_mem hz]
          exact (hB (mem_image_of_mem _ hz)).trans (le_max_left _ _)
        · simp [hz])
  apply hm.ae_eq
  filter_upwards [cylinderCellAE d] with z hz
  by_cases hz' : z.2 ∈ Icc a b
  · exact indicator_of_mem (show z ∈ K from ⟨hcell hz, hz'⟩) _
  · rw [indicator_of_notMem (show z ∉ K from fun h => hz' h.2), hzero z hz']

private theorem smoothSlabApprox (j : ℤ) (G : LiftLp d m)
    (hs : ∀ᵐ z ∂(cylinderMeasure d).restrict (liftSlab d j)ᶜ, G z = 0) :
    ∃ g : ℕ → Fin d → LiftFunction d m,
      (∀ k, LiftFluxData (g k)) ∧
      (∀ k i θ t, t ∉ Ioo ((2 : ℝ) ^ j) (2 ^ (j + 1)) → g k i (θ,t) = 0) ∧
      ∃ hm : ∀ k, MemLp (liftStack (g k)) 2 (cylinderMeasure d),
        Tendsto (fun k => (hm k).toLp (liftStack (g k))) atTop (𝓝 G) := by
  obtain ⟨f, hf, hlim⟩ := smoothApproxCell j G
  let g : ℕ → Fin d → LiftFunction d m := fun k i z => vec fun α => phaseCopies (f k) z (i, α)
  have hsupport k (z : Point d × ℝ) (hz : z.2 ∉ Ioo ((2 : ℝ) ^ j) (2 ^ (j + 1))) :=
    phaseCopiesSupport (hf k).2.2 hz
  have hcont k : ContDiff ℝ ∞ (phaseCopies (f k)) :=
    phaseCopiesSmooth (hf k).1 (fun _ hz => ((hf k).2.2 (subset_tsupport _ hz)).1)
  have hg k i : ContDiff ℝ ∞ (g k i) := by
    apply (contDiff_piLp 2).2
    intro α
    exact ((contDiff_piLp 2).1 (hcont k)) (i,α)
  have hz k i θ t (ht : t ∉ Ioo ((2 : ℝ) ^ j) (2 ^ (j + 1))) : g k i (θ,t) = 0 := by
    ext α
    simp [g, hsupport k (θ,t) ht, vec]
  have hdata k : LiftFluxData (g k) := fun i =>
    ⟨⟨univ, isOpen_univ, subset_univ _, (hg k i).contDiffOn⟩,
      fun _ _ θ l => PiLp.ext fun α => congrArg (fun v : Vec (Fin d × Fin m) => v (i,α))
        (phaseCopiesPeriodic (f k) _ θ l),
      fun r => smoothDepthMem (hg k i) (fun z hz' => hz k i z.1 z.2 hz') r⟩
  have hstack k : liftStack (g k) = phaseCopies (f k) := by
    funext z; exact PiLp.ext fun ⟨i,α⟩ => rfl
  have hm k : MemLp (liftStack (g k)) 2 (cylinderMeasure d) := by
    rw [hstack]
    have hh := smoothDepthMem (hcont k) (hsupport k) 0
    simpa [iteratedFDeriv_zero_eq_comp, Function.comp_def] using
      hh.continuousLinearMap_comp
        (continuousMultilinearCurryFin0 ℝ (Point d × ℝ) (Vec (Fin d × Fin m))).toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨g, hdata, hz, hm, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm k : ‖(hm k).toLp (liftStack (g k)) - G‖ =
      normLp 2 ((cylinderMeasure d).restrict (liftSlab d j))
        (f k - (⇑G : Point d × ℝ → Vec (Fin d × Fin m))) := by
    have hS : MeasurableSet (liftSlab d j) := measurableSet_Ico.preimage measurable_snd
    have he : (fun z => ((hm k).toLp (liftStack (g k)) - G : LiftLp d m) z) =ᵐ[cylinderMeasure d]
        (liftSlab d j).indicator (f k - (⇑G : Point d × ℝ → Vec (Fin d × Fin m))) := by
      filter_upwards [Lp.coeFn_sub ((hm k).toLp _) G, (hm k).coeFn_toLp, cylinderCellAE d,
        (ae_restrict_iff' hS.compl).1 hs] with z hsub hto hc hgz
      rw [hsub, Pi.sub_apply, hto, hstack]
      by_cases hzi : z ∈ liftSlab d j
      · rw [indicator_of_mem hzi, Pi.sub_apply, phaseCopiesOnCell
          (fun _ hn => ((hf k).2.2 (subset_tsupport _ hn)).1) hc]
      · rw [indicator_of_notMem hzi, hgz hzi, hsupport k z (fun h => hzi (Ioo_subset_Ico_self h)), sub_zero]
    rw [Lp.norm_def, eLpNorm_congr_ae he, eLpNorm_indicator_eq_eLpNorm_restrict hS]
    norm_num [normLp, lpNorm, exponent]
  simpa only [hnorm] using hlim

end BoundaryLayers
