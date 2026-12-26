/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Bdry.DirichletAndNeumannReductionsBeforeAveraging.Pairing
public import BoundaryLayers.Statements.Lip.Rate
import BoundaryLayers.Proofs.Cell.CellColumns.CellColumns
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.Main
import BoundaryLayers.Proofs.Found.CoerciveGradientSpaceSolve.EnergySolve
import BoundaryLayers.Proofs.Found.ConvexPoincareAndHardy.PoincareHardy
import BoundaryLayers.Proofs.Found.LocalizedScalarAndFluxLoads.Main
import BoundaryLayers.Proofs.Found.SmoothAndCompactEnergyDensity.Main
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Neumann adjoint duality before averaging. SZ16 L549–582, L621–640
and L667–675, SZ17 L214–225 and L1281–1306. The order-zero trace
uses the fixed-domain cutoff rate and the strip estimates of SLN L2872–2888. -/

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

open BdryError

variable {d m : ℕ}

private theorem conormal_green (Ω : Domain d) (hd : 2 ≤ d)
    {A : Coeff d m} {F u v : Field d m}
    (hA : SmoothCoeffNear (closure Ω.interior) A)
    (hu : BdryTestSolution Ω .conormal A F u)
    (hv : SmoothNear (closure Ω.interior) v) :
    Integrable (gradientPair A (gradVec u) (gradVec v)) (bulk Ω) ∧
    (∫ x, gradientPair A (gradVec u) (gradVec v) x ∂bulk Ω) =
      ∫ x, inner ℝ (F x) (v x) ∂bulk Ω := by
  obtain ⟨hi, _, _, he⟩ := DomainGreen.proof Ω Ω.interior Ω.normal hd
    (reference Ω) A u v hA hu.1 hv (Or.inl Ω.bounded)
  refine ⟨hi, ?_⟩
  change (∫ x, gradientPair A (gradVec u) (gradVec v) x ∂bulk Ω) =
    (∫ x, inner ℝ (ellipticOp A u x) (v x) ∂bulk Ω) +
    ∫ x, inner ℝ (conormal A (Ω.normal x) u x) (v x) ∂surface Ω at he
  have hsource : (fun x => inner ℝ (ellipticOp A u x) (v x)) =ᵐ[bulk Ω]
      (fun x => inner ℝ (F x) (v x)) :=
    (ae_restrict_mem (domainOpen Ω).measurableSet).mono fun x hx => by
      change inner ℝ (ellipticOp A u x) (v x) = inner ℝ (F x) (v x)
      rw [hu.2.1 hx]
  rw [he, integral_congr_ae hsource]
  have hz : (fun x => inner ℝ (conormal A (Ω.normal x) u x) (v x)) =ᵐ[surface Ω] (fun _ => 0) :=
    (boundaryAE Ω).mono fun x hx => by simp [hu.2.2.1 x hx]
  rw [integral_congr_ae hz, integral_zero, add_zero]

private theorem compatible (Ω : Domain d) (hd : 2 ≤ d)
    {A : Coeff d m} {F u : Field d m}
    (hA : SmoothCoeffNear (closure Ω.interior) A)
    (hu : BdryTestSolution Ω .conormal A F u)
    (hF : SmoothNear (closure Ω.interior) F) :
    (∫ x, F x ∂bulk Ω) = 0 := by
  let e := ∫ x, F x ∂bulk Ω
  have h := (conormal_green Ω hd hA hu
    (v := fun _ => e) ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩).2
  have hgrad : gradVec (fun _ : Point d => e) = 0 := by
    funext x
    apply PiLp.ext
    intro i
    simp [gradVec, derivCoord, vec]
  rw [hgrad] at h
  simp only [gradientPair, Pi.zero_apply, inner_zero_right, integral_zero] at h
  have hFi : Integrable F (bulk Ω) :=
    ((smoothContinuous hF).integrableOn_compact Ω.bounded.isCompact_closure).mono_set subset_closure
  have hcomm : (∫ x, inner ℝ (F x) e ∂bulk Ω) = ∫ x, inner ℝ e (F x) ∂bulk Ω :=
    integral_congr_ae (Eventually.of_forall fun x => real_inner_comm e (F x))
  rw [hcomm, integral_inner hFi] at h
  exact inner_self_eq_zero.mp h.symm

private theorem energy_equation (Ω : Domain d) (hd : 2 ≤ d) {A : Coeff d m}
    {F u : Field d m} (hA : SmoothCoeffNear (closure Ω.interior) A)
    (hu : BdryTestSolution Ω .conormal A F u) :
    EnergyEquation .conormal Ω.interior A (volumeLoad Ω.interior F 0) (gradVec u) := by
  refine ⟨SmoothEnergyMembership.proof Ω Ω.interior Ω.normal hd (reference Ω) .conormal u
    hu.1 (Or.inl Ω.bounded) (by simp), ?_⟩
  intro v hv
  obtain ⟨hi, he⟩ := conormal_green Ω hd hA hu
    (v := v) ⟨univ, isOpen_univ, subset_univ _, hv.1.contDiffOn⟩
  exact ⟨hi, by simpa [volumeLoad, bulk, Pi.zero_apply] using he⟩

private theorem localCoefficientBound (Ω : Domain d) {A : Coeff d m}
    (hA : SmoothCoeffNear (closure Ω.interior) A) :
    ∃ M, ScaledCoeffBound 0 1 Ω.interior M A := by
  classical
  let f (q : Fin d × Fin d × Fin m × Fin m) (x : Point d) :=
    ‖A x q.1 q.2.1 q.2.2.1 q.2.2.2‖
  have hb (q) : ∃ B ≥ 0, ∀ x ∈ closure Ω.interior, f q x ≤ B := by
    obtain ⟨B, hB⟩ := Ω.bounded.isCompact_closure.bddAbove_image
      (smoothContinuous (hA q.1 q.2.1 q.2.2.1 q.2.2.2)).norm
    exact ⟨max B 0, le_max_right _ _, fun x hx =>
      (hB (mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩
  choose B hB hbound using hb
  refine ⟨∑ q, B q, ?_⟩
  intro i j α β k hk x hx
  have : k = 0 := Nat.eq_zero_of_le_zero hk
  subst k
  simpa [f] using (hbound (i, j, α, β) x (subset_closure hx)).trans
    (Finset.single_le_sum (fun q _ => hB q) (Finset.mem_univ _))

private theorem same_normalized_solution (Ω : Domain d) (hd : 2 ≤ d)
    {A : Coeff d m} {ell : ℝ} {F u v : Field d m}
    (he : Elliptic ell A) (hA : SmoothCoeffNear (closure Ω.interior) A)
    (hF : SmoothNear (closure Ω.interior) F)
    (hu : BdryTestSolution Ω .conormal A F u)
    (hv : LipEnergy .conormal Ω.interior A F 0 v)
    (hvn : (∫ x, v x ∂bulk Ω) = 0) :
    EqOn u v (closure Ω.interior) := by
  obtain ⟨p, hp⟩ := Ω.nonempty
  obtain ⟨r, hr, hball⟩ := Ω.bounded.subset_ball_lt 0 p
  obtain ⟨C, hC, hload⟩ := LocalizedVolumeLoad.proof hd
  have hFzero := compatible Ω hd hA hu hF
  obtain ⟨_, _, hbounded⟩ := hload Ω Ω.interior Ω.normal (reference Ω)
    .conormal p r (subset_closure hp) (by simp) hr F 0 hF
    (fun x hx => (hx.2 (hball hx.1)).elim) (fun _ => hFzero) (by simp)
  obtain ⟨M, hM⟩ := localCoefficientBound Ω hA
  obtain ⟨W, _, _, huniq⟩ := EnergySolve.proof Ω.interior .conormal A ell M _
    (domainOpen Ω) he (add_nonneg (mul_nonneg (mul_nonneg hC.le hr.le) (normNonneg _ _))
      (normNonneg _ _)) hA hM _ hbounded
  have hg := (huniq _ (energy_equation Ω hd hA hu)).trans (huniq _ hv.2.2.2).symm
  let w := u - v
  have hw : SmoothNear (closure Ω.interior) w := by
    obtain ⟨U, hU, hSU, hsu⟩ := hu.1
    obtain ⟨V, hV, hSV, hsv⟩ := hv.1
    exact ⟨U ∩ V, hU.inter hV, subset_inter hSU hSV,
      (hsu.mono inter_subset_left).sub (hsv.mono inter_subset_right)⟩
  have hdiff {f : Field d m} (hf : SmoothNear (closure Ω.interior) f)
      {x : Point d} (hx : x ∈ Ω.interior) : DifferentiableAt ℝ f x := by
    obtain ⟨U, hU, hsub, hs⟩ := hf
    exact (hs.contDiffAt (hU.mem_nhds (hsub (subset_closure hx)))).differentiableAt (by simp)
  have hws : gradVec w =ᵐ[bulk Ω] 0 := by
    filter_upwards [hg, ae_restrict_mem (domainOpen Ω).measurableSet] with x hx hxin
    apply PiLp.ext
    intro i
    have hs := fderiv_sub (hdiff hu.1 hxin) (hdiff hv.1 hxin)
    simp only [gradVec, derivCoord, w, hs, _root_.sub_apply, vec,
      WithLp.ofLp_toLp, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_zero, Pi.zero_apply]
    exact sub_eq_zero.mpr (congrArg (fun a : Vec (Fin d × Fin m) => a i) hx)
  obtain ⟨Cp, _, hpoincare⟩ := ConvexMeanPoincare.proof hd
  obtain ⟨_, _, hwLp, hwbound⟩ := hpoincare Ω.interior (2 * r) (domainOpen Ω)
    Ω.nonempty Ω.convex (by positivity) (fun x hx y hy => by
      have hx' := Metric.mem_ball.mp (hball hx)
      have hy' := Metric.mem_ball.mp (hball hy)
      linarith [dist_triangle_right x y p]) w hw
  have hgrad0 : normLp 2 (bulk Ω) (gradVec w) = 0 := by
    unfold normLp
    rw [← toReal_eLpNorm, eLpNorm_congr_ae hws, eLpNorm_zero, ENNReal.toReal_zero]
  have hvi : Integrable v (bulk Ω) :=
    ((smoothContinuous hv.1).integrableOn_compact Ω.bounded.isCompact_closure).mono_set subset_closure
  have hmean : volumeMean Ω.interior w = 0 := by
    unfold volumeMean
    change (volume Ω.interior).toReal⁻¹ • (∫ x, u x - v x ∂bulk Ω) = 0
    rw [integral_sub (hu.2.2.2 rfl).1 hvi, (hu.2.2.2 rfl).2, hvn, sub_self, smul_zero]
  simp only [hmean, sub_zero, show volume.restrict Ω.interior = bulk Ω from rfl, hgrad0,
    mul_zero] at hwLp hwbound
  have hwzero : normLp 2 (bulk Ω) w = 0 := le_antisymm hwbound (normNonneg _ _)
  have hwae : w =ᵐ[bulk Ω] 0 := by
    have hex : exponent 2 = 2 := by norm_num [exponent]
    unfold normLp at hwzero
    rw [hex] at hwzero hwLp
    exact (lpNorm_eq_zero hwLp (by norm_num)).mp hwzero
  have hwu := Measure.eqOn_open_of_ae_eq (μ := volume) hwae (domainOpen Ω) ((smoothContinuous hw).mono subset_closure)
    continuousOn_const
  have hwc : EqOn w 0 (closure Ω.interior) :=
    hwu.of_subset_closure (smoothContinuous hw) continuousOn_const subset_closure subset_rfl
  exact fun x hx => sub_eq_zero.mp (hwc hx)


private theorem center_bound (Ω : Domain d) (hd : 2 ≤ d) {f : Field d m}
    (hf : MemLp f 2 (surface Ω)) :
    LpBound 2 (surface Ω) (centerSurface Ω f) (2 * normLp 2 (surface Ω) f) := by
  let : IsFiniteMeasure (surface Ω) := surfaceFinite Ω hd
  let c := surfaceMean Ω f
  have hc : MemLp (fun _ => c) 2 (surface Ω) := memLp_const c
  let a := hc.toLp (fun _ => c)
  let b := hf.toLp f
  have inner_const (v : Field d m) (hv : MemLp v 2 (surface Ω)) :
      inner ℝ a (hv.toLp v) = inner ℝ c (∫ x, v x ∂surface Ω) := by
    rw [L2.inner_def, ← integral_inner (hv.integrable (by norm_num))]
    apply integral_congr_ae
    filter_upwards [hc.coeFn_toLp, hv.coeFn_toLp] with x hx hy
    rw [show a x = c from hx, hy]
  have hav : (∫ _ : Point d, c ∂surface Ω) = ∫ x, f x ∂surface Ω := by
    simpa only [c, surfaceMean, average_eq, measureReal_def] using integral_average (surface Ω) f
  have he : inner ℝ a a = inner ℝ a b := by
    dsimp only [a, b]
    rw [inner_const (fun _ => c) hc, inner_const f hf, hav]
  have hab : ‖a‖ ≤ ‖b‖ := by
    have hh := real_inner_le_norm a b
    rw [← he, real_inner_self_eq_norm_mul_norm] at hh
    rcases (norm_nonneg a).eq_or_lt with hz | ha
    · rw [← hz]
      exact norm_nonneg _
    · exact le_of_mul_le_mul_left hh ha
  have hex : exponent 2 = 2 := by norm_num [exponent]
  have hab' : normLp 2 (surface Ω) (fun _ => c) ≤ normLp 2 (surface Ω) f := by
    rw [normLp, normLp, hex, ← toReal_eLpNorm, ← toReal_eLpNorm,
      ← Lp.norm_toLp (fun _ => c) hc, ← Lp.norm_toLp f hf]
    exact hab
  unfold LpBound
  rw [hex]
  refine ⟨hf.sub hc, ?_⟩
  have hsub : normLp 2 (surface Ω) (f - fun _ => c) ≤
      normLp 2 (surface Ω) f + normLp 2 (surface Ω) (fun _ => c) := by
    simpa only [normLp, hex] using lpNorm_sub_le hf (by norm_num : 1 ≤ (2 : ℝ≥0∞))
      (g := fun _ => c)
  exact hsub.trans (by linarith)

private theorem center_sub (Ω : Domain d) (hd : 2 ≤ d) {u v : Field d m}
    (hu : ContinuousOn u (boundary Ω)) (hv : ContinuousOn v (boundary Ω)) :
    centerSurface Ω (u - v) = centerSurface Ω u - centerSurface Ω v := by
  let : IsFiniteMeasure (surface Ω) := surfaceFinite Ω hd
  have hui := (surfaceLp Ω hd hu).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hvi := (surfaceLp Ω hd hv).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hm : surfaceMean Ω (u - v) = surfaceMean Ω u - surfaceMean Ω v := by
    simp [surfaceMean, integral_sub hui hvi, smul_sub]
  funext x
  simp only [centerSurface, hm, Pi.sub_apply]
  abel

/-- Neumann duality error, including the value-trace estimate for the centered
pairing. SZ16 L549–582, L621–640 and L667–675. -/
public theorem BdryNeumannDualityError.of_inputs (htan : BdryTangentialTrace.Stmt)
    (hdual : BdryNeumannDuality.Stmt) (hrate : LipFixedSmoothRate.Stmt) :
    BdryNeumannDualityError.Stmt := by
  intro d m Ω A H ell ell₀ χ Φ hd he he₀ hA hχ hΦ
  let Astar := adjoint A
  let Hstar : Tensor d m := fun i j => (H j i).transpose
  have hestar : Elliptic ell Astar := (CellAdjointCoefficients.proof d m ell A).1 he
  have he₀star : Elliptic ell₀ (fun _ => Hstar) :=
    (CellAdjointCoefficients.proof d m ell₀ (fun _ => H)).1 he₀
  have hAstar : SmoothCoefficients Astar := (CellAdjointCoefficients.proof d m ell A).2.1 hA
  obtain ⟨T, hT, ht⟩ := htan Ω Astar ell ell₀ χ Hstar Φ hd hestar he₀star hAstar hχ hΦ
  obtain ⟨S, hS, hs⟩ := hrate Ω ell ell₀ Astar Hstar χ Φ hd hestar he₀star hAstar hχ hΦ
  refine ⟨T + 2 * S, by positivity, ?_⟩
  intro ε U g₀ u F φ φ₀ g hg hg₀ hu hp
  have hTan := ht ε U F φ φ₀ hp
  obtain ⟨hε, hε₁, hF, hφ, hφ₀, _⟩ := hp
  have hosc := oscillatingSmooth hAstar ε (closure Ω.interior)
  have hconst : SmoothCoeffNear (closure Ω.interior) (fun _ => Hstar) :=
    fun _ _ _ _ => ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
  have heosc : Elliptic ell (oscillating Astar ε) :=
    ⟨hestar.1, fun x => hestar.2 (ε⁻¹ • x)⟩
  obtain ⟨ζ, _, _, hr⟩ := hs ε hε hε₁
  obtain ⟨v, v₀, hv, hv₀, hmean, _, _, hrateSurface⟩ :=
    hr .conormal F 0 hF ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
      (fun _ => compatible Ω hd hosc hφ hF)
  have hvEq := same_normalized_solution Ω hd heosc hosc hF hφ hv (hmean rfl).1
  have hv₀Eq := same_normalized_solution Ω hd he₀star hconst hF hφ₀ hv₀ (hmean rfl).2
  have hvAE : v - v₀ =ᵐ[surface Ω] φ - φ₀ :=
    (boundaryAE Ω).mono fun x hx => by
      simp only [Pi.sub_apply, hvEq (frontier_subset_closure hx), hv₀Eq (frontier_subset_closure hx)]
  have hex : exponent 2 = 2 := by norm_num [exponent]
  have hfLp : MemLp (φ - φ₀) 2 (surface Ω) := (hex ▸ hrateSurface.1).ae_eq hvAE
  have hvalue : normLp 2 (surface Ω) (φ - φ₀) ≤ S * Real.sqrt ε * normLp 2 (bulk Ω) F := by
    have hzero : fderiv ℝ (0 : FluxField d m) = 0 := by
      funext x
      exact fderiv_const_apply (𝕜 := ℝ) (0 : Vec (Fin d × Fin m))
    have hEq : normLp 2 (surface Ω) (v - v₀) = normLp 2 (surface Ω) (φ - φ₀) := by
      simp only [normLp, ← toReal_eLpNorm, eLpNorm_congr_ae hvAE]
    rw [← hEq]
    simpa [hzero, normLp] using hrateSurface.2
  have hcsub := center_sub Ω hd
    ((smoothContinuous hφ.1).mono frontier_subset_closure)
    ((smoothContinuous hφ₀.1).mono frontier_subset_closure)
  have hCent := center_bound Ω hd hfLp
  rw [hcsub] at hCent
  obtain ⟨hgLp, hg₀Lp, hI, hJ, hK, hId⟩ :=
    hdual Ω (oscillating A ε) g₀ u F φ g hd (oscillatingSmooth hA ε _) hF hg hg₀ hu hφ
  let D := fun x => inner ℝ (g x) (bdryTangentialArray Ω φ x)
  let Q := fun x => inner ℝ (g₀ x) (centerSurface Ω φ x)
  let J := fun x => inner ℝ (g x) (bdryTangentialCorrected Ω U φ₀ x)
  let K := fun x => inner ℝ (g₀ x) (centerSurface Ω φ₀ x)
  obtain ⟨hDJ, hDJb⟩ := pairing hgLp (hex ▸ hTan.1)
  obtain ⟨hQK, hQKb⟩ := pairing hg₀Lp (hex ▸ hCent.1)
  simp only [Pi.sub_apply, inner_sub_right] at hDJ hDJb hQK hQKb
  change Integrable (fun x => D x - J x) (surface Ω) at hDJ
  change Integrable (fun x => Q x - K x) (surface Ω) at hQK
  have hJi : Integrable J (surface Ω) := (hJ.sub hDJ).congr
    (Eventually.of_forall fun x => by change D x - (D x - J x) = J x; ring)
  have hKi : Integrable K (surface Ω) := (hK.sub hQK).congr
    (Eventually.of_forall fun x => by change Q x - (Q x - K x) = K x; ring)
  refine ⟨hI, hJi, hKi, ?_⟩
  change |(∫ x, inner ℝ (u x) (F x) ∂bulk Ω) + (∫ x, J x ∂surface Ω) -
    ∫ x, K x ∂surface Ω| ≤ _
  change (∫ x, inner ℝ (u x) (F x) ∂bulk Ω) =
    -(∫ x, D x ∂surface Ω) + ∫ x, Q x ∂surface Ω at hId
  rw [hId, show -(∫ x, D x ∂surface Ω) + (∫ x, Q x ∂surface Ω) +
      (∫ x, J x ∂surface Ω) - (∫ x, K x ∂surface Ω) =
      -((∫ x, D x ∂surface Ω) - ∫ x, J x ∂surface Ω) +
      ((∫ x, Q x ∂surface Ω) - ∫ x, K x ∂surface Ω) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_neg, ← integral_sub hJ hJi, ← integral_sub hK hKi]
  refine (add_le_add hDJb hQKb).trans ?_
  have hDb := mul_le_mul_of_nonneg_left hTan.2 (normNonneg _ _ : 0 ≤ normLp 2 (surface Ω) g)
  have hQb := mul_le_mul_of_nonneg_left
    (hCent.2.trans (mul_le_mul_of_nonneg_left hvalue zero_le_two))
    (normNonneg _ _ : 0 ≤ normLp 2 (surface Ω) g₀)
  refine (add_le_add hDb hQb).trans ?_
  have h1 := mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg ε) (sq_nonneg (bdryLog ε)))
    (normNonneg (surface Ω) g)) (normNonneg (bulk Ω) F)
  have h2 := mul_nonneg (mul_nonneg (Real.sqrt_nonneg ε) (normNonneg (surface Ω) g₀))
    (normNonneg (bulk Ω) F)
  have hsum := add_le_add
    (mul_le_mul_of_nonneg_right (show T ≤ T + 2 * S from le_add_of_nonneg_right (mul_nonneg zero_le_two hS.le)) h1)
    (mul_le_mul_of_nonneg_right (show 2 * S ≤ T + 2 * S from le_add_of_nonneg_left hT.le) h2)
  convert hsum using 1 <;> ring

end BoundaryLayers
