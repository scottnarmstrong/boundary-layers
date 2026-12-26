/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Lift.NeumannPhysicalGradient.Pairing
public import BoundaryLayers.Proofs.Lift.NeumannPhysicalGradient.Cutoff
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Uniform Neumann physical gradients. SZ17 L1330–1368, PROOF §7.2. -/

open Set Filter MeasureTheory
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers.NeumannGradient

variable {d m : ℕ}

private theorem tangentNorm (n : Point d) (hn : ‖n‖ = 1) (i j : Fin d) :
    ‖tangent n i j‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_smul, show ∀ k : Fin d, ‖basis k‖ = 1 from fun k => by simp [basis], mul_one]
  linarith [(PiLp.norm_apply_le n i).trans_eq hn, (PiLp.norm_apply_le n j).trans_eq hn]

private theorem tangentGrad (w : Field d m) (n : Point d) (hn : ‖n‖ = 1)
    (i j : Fin d) (x : Point d) :
    ‖fderiv ℝ w x (tangent n i j)‖ ≤ 2 * m * ‖gradVec w x‖ := by
  have hrow (k : Fin d) : ‖derivCoord k w x‖ ≤ (m : ℝ) * ‖gradVec w x‖ := by
    simpa only [Fintype.card_fin] using vectorBound (derivCoord k w x)
      (fun α => PiLp.norm_apply_le (gradVec w x) (k, α))
  rw [tangent, map_sub, map_smul, map_smul]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_smul]
  have h₁ := mul_le_mul ((PiLp.norm_apply_le n i).trans_eq hn) (hrow j)
    (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  have h₂ := mul_le_mul ((PiLp.norm_apply_le n j).trans_eq hn) (hrow i)
    (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  change ‖n i‖ * ‖derivCoord j w x‖ + ‖n j‖ * ‖derivCoord i w x‖ ≤ _
  linarith

private theorem cutoffTangentBound (n : Point d) (hn : ‖n‖ = 1)
    (a : ℝ) (p q : Point d) (r R L W : ℝ) (hR : 0 < R)
    (hL : 0 ≤ L) (hW : 0 ≤ W) (hpq : dist p q ≤ R)
    (η : Point d → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηb : ∀ x, η x ∈ Icc 0 1 ∧ ‖fderiv ℝ η x‖ ≤ L / R)
    (hηz : EqOn (fun x => fderiv ℝ η x) 0 (Metric.ball q (2 * R))ᶜ)
    (w : Field d m) (hw : SmoothNear (closure (halfSpace n a)) w)
    (hfar : ∀ x ∈ closure (halfSpace n a), r ≤ dist p x →
      ‖w x‖ ≤ W * dist p x ^ (1 - (d : ℝ)) ∧
      ‖gradVec w x‖ ≤ W * dist p x ^ (-(d : ℝ)))
    (x : Point d) (hx : x ∈ frontier (halfSpace n a)) (hr : r ≤ dist p x)
    (hdist : 0 < dist p x) (i j : Fin d) :
    ‖fderiv ℝ (fun y => η y • w y) x (tangent n i j)‖ ≤
      (2 * m + 6 * L) * W * (dist p x ^ d)⁻¹ := by
  obtain ⟨U, hU, hsub, hwU⟩ := hw
  have hwd := (hwU.contDiffAt (hU.mem_nhds (hsub (frontier_subset_closure hx)))).differentiableAt (by simp)
  change ‖fderiv ℝ (η • w) x (tangent n i j)‖ ≤ _
  rw [((hη.differentiable (by simp) x).hasFDerivAt.smul hwd.hasFDerivAt).fderiv]
  change ‖η x • fderiv ℝ w x (tangent n i j) +
    fderiv ℝ η x (tangent n i j) • w x‖ ≤ _
  obtain ⟨hwv, hwg⟩ := hfar x (frontier_subset_closure hx) hr
  rw [negativePower hdist] at hwg
  have hηw : ‖η x • fderiv ℝ w x (tangent n i j)‖ ≤ 2 * m * (W * (dist p x ^ d)⁻¹) := by
    rw [norm_smul, Real.norm_of_nonneg (hηb x).1.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hηb x).1.2).trans
      ((tangentGrad w n hn i j x).trans (mul_le_mul_of_nonneg_left hwg (by positivity)))
  have hcut : ‖fderiv ℝ η x (tangent n i j) • w x‖ ≤ 6 * L * (W * (dist p x ^ d)⁻¹) := by
    by_cases hb : x ∈ Metric.ball q (2 * R)
    · have hxR : dist p x ≤ 3 * R := by
        linarith [dist_triangle p q x, (Metric.mem_ball.1 hb), dist_comm x q]
      have hgrad : ‖fderiv ℝ η x (tangent n i j)‖ ≤ L / R * 2 :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hηb x).2 (tangentNorm n hn i j) (norm_nonneg _) (by positivity))
      rw [show 1 - (d : ℝ) = 1 + -(d : ℝ) by ring, Real.rpow_add hdist,
        Real.rpow_one, negativePower hdist] at hwv
      rw [norm_smul]
      refine (mul_le_mul hgrad hwv (norm_nonneg _) (by positivity)).trans ?_
      calc
        _ = (2 * L * W * (dist p x / R)) * (dist p x ^ d)⁻¹ := by ring
        _ ≤ _ := by
          have hratio : dist p x / R ≤ 3 := (div_le_iff₀ hR).2 (by linarith)
          have hh := mul_le_mul_of_nonneg_left hratio (show 0 ≤ 2 * L * W by positivity)
          exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (dist p x ^ d)⁻¹)).trans_eq (by ring)
    · have hz : fderiv ℝ η x = 0 := hηz hb
      rw [hz, zero_apply, zero_smul, norm_zero]
      positivity
  exact (norm_add_le _ _).trans ((add_le_add hηw hcut).trans_eq (by ring))

/-- The dipole duality bound at a pole on an arbitrary inward physical leaf. -/
private theorem leafGradientBound
    (hcalc : LiftLeafCalculus.Stmt) (hslab : LiftGradSlab.Stmt)
    (hdip : LipDipoleGradient.Stmt) (hdec : LipDecayToConstant.Stmt)
    (hsolve : SmoothEnergySolution.Stmt)
    (d : ℕ) (hd : 2 ≤ d) (m : ℕ) (ell M : ℝ) (hell : 0 < ell) (hM : 0 ≤ M) :
    ∃ C ≥ 0, ∀ A : Coeff d m, Elliptic ell A → SmoothCoefficients A →
      CoefficientBound (2 * d + 6) M A →
      ∀ (n : Point d), ‖n‖ = 1 →
      ∀ (f : Fin d → Fin d → Field d m) (v : LiftFunction d m) (B : ℝ),
        (∀ i j, TorusSmooth (f i j) ∧ CellJetBound (d + 4) B (f i j)) →
        NeumannLift A n (liftTangentDatum n f) v →
      ∀ a p, p ∈ halfSpace n a →
        ‖gradVec (liftLeaf n a 0 v) p‖ ≤ C * B / (a - inner ℝ p n) := by
  obtain ⟨ρ, K, P, hρ, hK, hP, hAdj⟩ := halfSpaceDipole hdip hdec hsolve d hd m hell hM
  obtain ⟨S, hS, hSurf⟩ := liftHalfSpaceSurfaceEnvelope d hd
  obtain ⟨L, hL, hcut⟩ := liftRadialCutoffs d
  let C := (d : ℝ) * d * (2 * m + 6 * L) * P * S
  refine ⟨C, by positivity, ?_⟩
  intro A he hA hAb n hn f v B hf hv a p hp
  let D := halfSpace n a
  let δ := a - inner ℝ p n
  let u := liftLeaf n a 0 v
  have hδ : 0 < δ := sub_pos.mpr hp
  have hB : 0 ≤ B := (norm_nonneg _).trans ((hf ⟨0, by omega⟩ ⟨0, by omega⟩).2 [] (by simp) 0)
  have hD : IsOpen D := isOpen_lt (continuous_id.inner continuous_const) continuous_const
  have hleaf := hcalc d m A hA n 0 a hn v hv.1.1
  have hcl : closure D ⊆ {x | inner ℝ x n ≤ a} :=
    closure_minimal (fun x hx => le_of_lt (show inner ℝ x n < a from hx))
      (isClosed_le (continuous_id.inner continuous_const) continuous_const)
  have hu : SmoothNear (closure D) u := by
    obtain ⟨U, hU, hs, h⟩ := hleaf.1
    exact ⟨U, hU, hcl.trans hs, h⟩
  have hAu : EqOn (ellipticOp A u) 0 D := by
    intro x hx
    have h := hleaf.2.2.2.1 x hx
    change ellipticOp (fun y => A (y + 0)) u x =
      -(∑ i, liftDeriv n i (liftFlux A n v i) (x + (a - inner ℝ x n) • n + 0, a - inner ℝ x n)) at h
    rw [hv.2.1 _ _ (sub_pos.mpr hx), neg_zero] at h
    simpa only [add_zero, Pi.zero_apply] using h
  have hbc : EqOn (conormal A n u) (liftTangentDatum n f) (frontier D) := by
    intro x hx
    have hx' : inner ℝ x n = a := frontier_lt_subset_eq (continuous_id.inner continuous_const) continuous_const hx
    have h := (hleaf.2.2.2.2.1 x hx').2
    change conormal (fun y => A (y + 0)) n u x = ∑ i, n i • liftFlux A n v i (x + 0, 0) at h
    simpa only [add_zero, hv.2.2.2.2.2.2 x] using h
  have hsmooth : SmoothCoeffNear (closure D) A := fun i j α β =>
    ⟨univ, isOpen_univ, subset_univ _, (hA.2 i j α β).contDiffOn⟩
  let r := min ρ (δ / (2 * K))
  have hKr : K * r ≤ δ := by
    have hKpos : 0 < K := by linarith
    have h := mul_le_mul_of_nonneg_left (min_le_right ρ (δ / (2 * K))) hKpos.le
    have heq : K * (δ / (2 * K)) = δ / 2 := by field_simp
    dsimp [r]
    linarith
  have hr : 0 < r := lt_min hρ (by positivity)
  have hrD : Metric.ball p r ⊆ D := by
    intro x hx
    have hl := (abs_real_inner_le_norm (x - p) n).trans_eq (by rw [hn, mul_one])
    rw [inner_sub_left, ← dist_eq_norm] at hl
    have hir := (le_abs_self _).trans hl
    have hrt : r ≤ δ := by nlinarith [mul_nonneg (by linarith : 0 ≤ K - 1) hr.le]
    change inner ℝ x n < a
    linarith [Metric.mem_ball.1 hx]
  let q := p + δ • n
  have hq : inner ℝ q n = a := by
    rw [show q = p + δ • n from rfl, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
    exact add_sub_cancel _ _
  have hSurf' := hSurf n a p hn hp
  have hface (x : Point d) (hx : x ∈ frontier D) : δ ≤ dist p x := by
    change a - inner ℝ p n ≤ dist p x
    rw [← liftHalfSpacePoleDistance n p a hn hp]
    exact Metric.infDist_le_dist_of_mem hx
  have hgu : ContinuousOn (gradVec u) (closure D) := by
    obtain ⟨U, hU, hs, h⟩ := hu
    exact (gradContinuousOn hU h).mono hs
  apply liftPointBoundOfTesting hD hp (hgu.continuousAt (Filter.mem_of_superset (hD.mem_nhds hp) subset_closure))
    hr (by positivity)
  intro G hG hGc hGs
  obtain ⟨w, hw, hwop, hwbc, hfar⟩ := hAdj A he hA hAb n p a r hn hp hr
    (min_le_left _ _) hrD G hG hGc hGs
  let J := normLp 1 (volume.restrict D) G
  have hJ : 0 ≤ J := lpNorm_nonneg
  let W := P * J
  have hW : 0 ≤ W := by positivity
  have hfar' : ∀ x ∈ closure D, K * r ≤ dist p x →
      ‖w x‖ ≤ W * dist p x ^ (1 - (d : ℝ)) ∧
      ‖gradVec w x‖ ≤ W * dist p x ^ (-(d : ℝ)) := by
    intro x hx hxr
    obtain ⟨h1,h2⟩ := hfar x hx hxr
    exact ⟨h1.trans_eq (by dsimp [W,J]; ring), h2.trans_eq (by dsimp [W,J]; ring)⟩
  have hcut' (R : ℝ) := hcut q (max 1 R) (by positivity)
  choose η hηs hηc hηb hηone hηzero using hcut'
  have hη (R : ℝ) (hR : 1 ≤ R) :
      ContDiff ℝ ∞ (η R) ∧ HasCompactSupport (η R) ∧
      (∀ x, η R x ∈ Icc 0 1 ∧ ‖fderiv ℝ (η R) x‖ ≤ L / R) ∧
      EqOn (η R) 1 (Metric.closedBall q R) ∧
      EqOn (fun x => fderiv ℝ (η R) x) 0
        (Metric.ball q R ∪ (Metric.ball q (2 * R))ᶜ) := by
    simpa only [max_eq_right hR] using And.intro (hηs R)
      (And.intro (hηc R) (And.intro (hηb R) (And.intro (hηone R) (hηzero R))))
  let e := fun R x => ∑ i, derivCoord i (η R) x *
      (inner ℝ (flux A u i x) (w x) - inner ℝ (flux (adjoint A) w i x) (u x))
  have hlim : Tendsto (fun R => ∫ x in D, e R x) atTop (𝓝 0) :=
    neumannCutoffLimit (hd := hd) (hcalculus := hcalc) hslab hA hM (entryBound hA hAb)
      hn hv.1 a p q hq w hw (by positivity : 0 < K * r) hW hfar' η hL
      (fun R hR => ⟨(hη R hR).1, fun x => ((hη R hR).2.2.1 x).2, (hη R hR).2.2.2.2⟩)
  have htestInt : Integrable (fun x => inner ℝ (G x) (gradVec u x)) (volume.restrict D) := by
    have hi : IntegrableOn (fun x => inner ℝ (G x) (gradVec u x)) (tsupport G ∩ closure D) volume := ((hG.continuous.continuousOn.inner (𝕜 := ℝ) hgu).mono inter_subset_right).integrableOn_compact
      (hGc.isCompact.inter_right isClosed_closure) (μ := volume)
    apply IntegrableOn.integrable_of_ae_notMem_eq_zero (s := tsupport G ∩ closure D)
      (μ := volume.restrict D)
    · exact hi.mono_measure Measure.restrict_le_self
    · filter_upwards [ae_restrict_mem hD.measurableSet] with x hx hnot
      have hxG : x ∉ tsupport G := fun ht => hnot ⟨ht, subset_closure hx⟩
      rw [image_eq_zero_of_notMem_tsupport hxG, inner_zero_left]
  have hJval : J = ∫ x in D, ‖G x‖ := by
    unfold J normLp
    rw [show exponent 1 = 1 by simp [exponent]]
    exact lpNorm_one_eq_integral_norm hG.continuous.aestronglyMeasurable
  refine ⟨htestInt, ?_⟩
  let T := ∫ x in D, inner ℝ (G x) (gradVec u x)
  have hT : T = ∫ x in D, inner ℝ (u x) (-fluxDiv G x) :=
    fluxTest hd n a hn rfl hu hG hGc (hGs.trans hrD)
  have hlarge : ∀ᶠ R : ℝ in atTop, |T + ∫ x in D, e R x| ≤ C * B / δ * J := by
    filter_upwards [eventually_ge_atTop (max 1 (dist p q + r))] with R hR
    have hR1 := (le_max_left _ _).trans hR
    have hRpos : 0 < R := by linarith
    have hpq : dist p q ≤ R := by linarith [(le_max_right _ _).trans hR]
    obtain ⟨hηs',hηc',hηb',hηone',hηz'⟩ := hη R hR1
    let wcut := fun x => η R x • w x
    have hwcut : SmoothNear (frontier D) wcut := by
      obtain ⟨U,hU,hsub,hwU⟩ := hw
      exact ⟨U,hU,frontier_subset_closure.trans hsub,hηs'.contDiffOn.smul hwU⟩
    have hwcutc : HasCompactSupport wcut := hηc'.mono fun x hx => by
      contrapose! hx
      simp only [Function.mem_support, not_not] at hx ⊢
      simp [wcut, hx]
    let g := fun x : Point d => ((2 * m + 6 * L) * W) * (dist p x ^ d)⁻¹
    have hg : Integrable g (domainSurface D) := hSurf'.1.const_mul _
    have hbnd := boundaryBound hd n a hn f (fun i j => (hf i j).1.1) B hB
      (fun i j x => (hf i j).2 [] (by simp) x) wcut hwcut hwcutc g hg
      (fun i j x hx => cutoffTangentBound n hn a p q (K*r) R L W hRpos hL hW hpq
        (η R) hηs' hηb' (hηz'.mono (by exact subset_union_right)) w hw hfar' x hx
        (hKr.trans (hface x hx)) (hδ.trans_le (hface x hx)) i j)
    have hgint : (∫ x, g x ∂domainSurface D) ≤ ((2 * m + 6 * L) * W) * (S / δ) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hSurf'.2 (by positivity)
    have hgreen := (liftHalfSpaceCutoffGreen hd n a hn A u w (η R) hsmooth hu hw hηs' hηc').2
    have hzero : (∫ x in D, inner ℝ (ellipticOp A u x) (η R x • w x)) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
      rw [hAu hx, Pi.zero_apply, inner_zero_left]
      rfl
    have hbzero : (∫ x, inner ℝ (conormal (adjoint A) n w x) (η R x • u x) ∂domainSurface D) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure (d-1))
        (isClosed_frontier (s := D)).measurableSet] with x hx
      rw [hwbc x hx, Pi.zero_apply, inner_zero_left]
      rfl
    have hsource : (∫ x in D, inner ℝ (ellipticOp (adjoint A) w x) (η R x • u x)) = T := by
      rw [hT]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
      rw [hwop hx, real_inner_comm]
      by_cases hs : x ∈ tsupport G
      · have hxR : x ∈ Metric.closedBall q R := Metric.mem_closedBall.2 (by
          linarith [dist_triangle x p q, Metric.mem_ball.1 (hGs hs), (le_max_right _ _).trans hR])
        rw [hηone' hxR, Pi.one_apply, one_smul]
      · have hz := image_eq_zero_of_notMem_tsupport (fun ht => hs (fluxDivSupport G ht))
        simp [hz]
    have hbface : (∫ x, inner ℝ (conormal A n u x) (η R x • w x) ∂domainSurface D) =
        ∫ x, inner ℝ (liftTangentDatum n f x) (wcut x) ∂domainSurface D := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure (d-1))
        (isClosed_frontier (s := D)).measurableSet] with x hx
      rw [hbc hx]
    change (∫ x in D, e R x) =
      ((∫ x in D, inner ℝ (ellipticOp A u x) (η R x • w x)) +
        (∫ x, inner ℝ (conormal A n u x) (η R x • w x) ∂domainSurface D)) -
      ((∫ x in D, inner ℝ (ellipticOp (adjoint A) w x) (η R x • u x)) +
        (∫ x, inner ℝ (conormal (adjoint A) n w x) (η R x • u x) ∂domainSurface D)) at hgreen
    rw [hzero, hbzero, hsource, hbface] at hgreen
    have hEq : T + (∫ x in D, e R x) =
        ∫ x, inner ℝ (liftTangentDatum n f x) (wcut x) ∂domainSurface D := by
      change _ = _ at hgreen
      linarith
    rw [hEq]
    refine hbnd.trans ((mul_le_mul_of_nonneg_left hgint (by positivity)).trans_eq ?_)
    dsimp [C,W]
    ring
  have hlim' : Tendsto (fun R => |T + ∫ x in D, e R x|) atTop (𝓝 |T|) := by
    simpa using (tendsto_const_nhds.add hlim).abs
  have hh := le_of_tendsto hlim' hlarge
  rw [← hJval]
  exact hh

end BoundaryLayers.NeumannGradient

namespace BoundaryLayers

open NeumannGradient

public theorem LiftNeumannGradient.of_inputs
    (hcalc : LiftLeafCalculus.Stmt) (hslab : LiftGradSlab.Stmt)
    (henergy : LiftHomogeneousEnergy.Stmt)
    (hdip : LipDipoleGradient.Stmt) (hdec : LipDecayToConstant.Stmt)
    (hsolve : SmoothEnergySolution.Stmt) : LiftNeumannGradient.Stmt := by
  intro d hd m ell M hell hM
  obtain ⟨N, hN, hNear⟩ := liftGradientDepthOne hslab henergy hd m hell hM
  obtain ⟨P, hP, hFar⟩ := leafGradientBound hcalc hslab hdip hdec hsolve d hd m ell M hell hM
  refine ⟨N + 2 * P, by positivity, ?_⟩
  intro A he hA hAb n hn f v B hf hv i θ t ht
  have hB : 0 ≤ B := (norm_nonneg _).trans ((hf i i).2 [] (by simp) θ)
  by_cases ht1 : t ≤ 1
  · exact ((hNear A he hA hAb n hn.1).2 hn f v B hf hv i θ t ht ht1).trans
      (by gcongr; linarith)
  · let a := inner ℝ θ n
    let p := θ - t • n
    have hp : inner ℝ p n = a - t := by
      simp [p, a, inner_sub_left, real_inner_smul_left, hn.1]
    have hpD : p ∈ halfSpace n a := by change inner ℝ p n < a; rw [hp]; linarith
    have h := hFar A he hA hAb n hn.1 f v B hf hv a p hpD
    rw [hp, sub_sub_cancel] at h
    have hrow := (hcalc d m A hA n 0 a hn.1 v hv.1.1).2.1 i p (le_of_lt hpD)
    change derivCoord i (liftLeaf n a 0 v) p =
      liftDeriv n i v (p + (a - inner ℝ p n) • n + 0, a - inner ℝ p n) at hrow
    rw [hp, sub_sub_cancel, show p + t • n + 0 = θ by simp [p]] at hrow
    rw [← hrow]
    have hi : ‖derivCoord i (liftLeaf n a 0 v) p‖ ≤ ‖gradVec (liftLeaf n a 0 v) p‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
      change (∑ α, (derivCoord i (liftLeaf n a 0 v) p α) ^ 2) ≤
        ∑ j, ∑ α, (derivCoord j (liftLeaf n a 0 v) p α) ^ 2
      exact Finset.single_le_sum
        (f := fun j : Fin d => ∑ α : Fin m, (derivCoord j (liftLeaf n a 0 v) p α) ^ 2)
        (fun j _ => Finset.sum_nonneg fun α _ => sq_nonneg _) (Finset.mem_univ i)
    refine hi.trans (h.trans ?_)
    apply (div_le_div_iff₀ (by linarith : 0 < t) (by positivity : 0 < 1 + t)).2
    nlinarith [mul_nonneg (mul_nonneg hP hB) (show 0 ≤ t - 1 by linarith),
      mul_nonneg (mul_nonneg hN.le hB) ht]

end BoundaryLayers
