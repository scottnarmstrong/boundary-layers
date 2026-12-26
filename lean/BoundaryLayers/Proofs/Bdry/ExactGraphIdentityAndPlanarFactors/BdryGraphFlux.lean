/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Bdry.Comparison
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.GraphCoordinates
import BoundaryLayers.Proofs.Found.UnitBallWitnessAndSupportingCaps.Main
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The exact inward graph primitive, PROOF §6.3 and SZ16 L1856–1933.
The entire flux is evaluated along the segment, as in the derivative at SZ16 L1885–1897. -/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology Interval

namespace BoundaryLayers

private theorem fixedIntegralDerivative {X F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : X × ℝ → F} {U : Set (X × ℝ)} {S : Set X} {x : X}
    (hU : IsOpen U) (hS : IsOpen S) (hx : x ∈ S)
    (hsub : S ×ˢ Icc (0 : ℝ) 1 ⊆ U) (hg : ContDiffOn ℝ ∞ g U) :
    HasFDerivAt (fun y => ∫ t in (0 : ℝ)..1, g (y, t))
      (∫ t in (0 : ℝ)..1, (fderiv ℝ g (x, t)).comp
        ((ContinuousLinearMap.id ℝ X).prod 0)) x := by
  let I : X →L[ℝ] X × ℝ := (ContinuousLinearMap.id ℝ X).prod 0
  let D := fun q : X × ℝ => (fderiv ℝ g q).comp I
  have hD : ContinuousOn D U :=
    (hg.fderiv_of_isOpen hU (by simp : (0 : ℕ∞ω) + 1 ≤ ∞)).continuousOn.clm_comp
      continuousOn_const
  have hslice {y : X} (hy : y ∈ S) :
      ContinuousOn (fun t => g (y, t)) (Icc (0 : ℝ) 1) :=
    hg.continuousOn.comp (by fun_prop) (fun t ht => hsub ⟨hy, ht⟩)
  have hDslice : ContinuousOn (fun t => D (x, t)) (Icc (0 : ℝ) 1) :=
    hD.comp (by fun_prop) (fun t ht => hsub ⟨hx, ht⟩)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds hx)
  have hclosed : Metric.closedBall x (r / 2) ⊆ S :=
    (Metric.closedBall_subset_ball (by linarith)).trans hb
  have hk : IsCompact (Metric.closedBall x (r / 2) ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hk.exists_bound_of_continuousOn
    (hD.mono (fun q hq => hsub ⟨hclosed hq.1, hq.2⟩))
  have hI : Ι (0 : ℝ) 1 ⊆ Icc 0 1 := by
    rw [uIoc_of_le zero_le_one]
    exact Ioc_subset_Icc_self
  have hμ := ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_uIoc (a := (0 : ℝ)) (b := 1))
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (Metric.ball_mem_nhds x (half_pos hr)) ?_
    ((hslice hx).intervalIntegrable_of_Icc zero_le_one)
    ((hDslice.mono hI).aestronglyMeasurable measurableSet_uIoc)
    (hμ.mono fun t ht y hy => hM (y, t)
      ⟨Metric.ball_subset_closedBall hy, hI ht⟩)
    (intervalIntegrable_const (c := M)) ?_
  · exact Filter.Eventually.mono (hS.mem_nhds hx : ∀ᶠ y in 𝓝 x, y ∈ S) fun y hy =>
      ((hslice hy).mono hI).aestronglyMeasurable measurableSet_uIoc
  · exact hμ.mono fun t ht y hy =>
      (((hg.contDiffAt (hU.mem_nhds
        (hsub ⟨hclosed (Metric.ball_subset_closedBall hy), hI ht⟩))).differentiableAt
        (by simp)).hasFDerivAt).comp y
          ((hasFDerivAt_id y).prodMk (hasFDerivAt_const t y))

private theorem smoothFixedIntegral {X : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [ProperSpace X] {U : Set (X × ℝ)} {S : Set X}
    (hU : IsOpen U) (hS : IsOpen S) (hsub : S ×ˢ Icc (0 : ℝ) 1 ⊆ U)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : X × ℝ → F} (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun y => ∫ t in (0 : ℝ)..1, g (y, t)) S := by
  apply contDiffOn_infty.mpr
  suffices h : ∀ (r : ℕ) {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
      [CompleteSpace G] {f : X × ℝ → G}, ContDiffOn ℝ ∞ f U →
        ContDiffOn ℝ r (fun y => ∫ t in (0 : ℝ)..1, f (y, t)) S by
    exact fun r => h r hg
  intro r
  induction r with
  | zero =>
    intro G _ _ _ f hf
    exact contDiffOn_zero.mpr fun x hx =>
      (fixedIntegralDerivative hU hS hx hsub hf).continuousAt.continuousWithinAt
  | succ r ih =>
    intro G _ _ _ f hf
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hS]
    refine ⟨fun x hx => (fixedIntegralDerivative hU hS hx hsub hf).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    let I : X →L[ℝ] X × ℝ := (ContinuousLinearMap.id ℝ X).prod 0
    have hD : ContDiffOn ℝ ∞ (fun q => (fderiv ℝ f q).comp I) U :=
      (hf.fderiv_of_isOpen hU (by simp)).clm_comp contDiffOn_const
    exact (ih hD).congr fun x hx => (fixedIntegralDerivative hU hS hx hsub hf).fderiv

private theorem graphIntegralCalculus {X F : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : X × ℝ → F} {h : X → ℝ} {U : Set (X × ℝ)} {S : Set X}
    (hU : IsOpen U) (hS : IsOpen S) (hg : ContDiffOn ℝ ∞ g U)
    (hh : ContDiff ℝ ∞ h) (hsub : ∀ x ∈ S, ∀ t ∈ uIcc 0 (h x), (x, t) ∈ U) :
    let G := fun y => ∫ t in (0 : ℝ)..h y, g (y, t)
    ContDiffOn ℝ ∞ G S ∧
      ∀ x ∈ S, ∀ w : X, fderiv ℝ G x w =
        (fderiv ℝ h x w) • g (x, h x) +
          ∫ t in (0 : ℝ)..h x, fderiv ℝ g (x, t) (w, 0) := by
  let R : X × ℝ → X × ℝ := fun q => (q.1, q.2 * h q.1)
  let B : X × ℝ → F := fun q => h q.1 • g (R q)
  have hR : ContDiff ℝ ∞ R := contDiff_fst.prodMk
    (contDiff_snd.mul (hh.comp contDiff_fst))
  have hV : IsOpen (R ⁻¹' U) := hU.preimage hR.continuous
  have hB : ContDiffOn ℝ ∞ B (R ⁻¹' U) :=
    (hh.comp contDiff_fst).contDiffOn.smul (hg.comp hR.contDiffOn (fun _ hq => hq))
  have hscale {b t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t * b ∈ uIcc 0 b := by
    rcases le_total 0 b with hb | hb
    · rw [uIcc_of_le hb]
      exact ⟨mul_nonneg ht.1 hb, by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) hb]⟩
    · rw [uIcc_of_ge hb]
      exact ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (neg_nonneg.mpr hb)],
        mul_nonpos_of_nonneg_of_nonpos ht.1 hb⟩
  have hprod : S ×ˢ Icc (0 : ℝ) 1 ⊆ R ⁻¹' U :=
    fun q hq => hsub q.1 hq.1 _ (hscale hq.2)
  have hrewrite : (fun y => ∫ t in (0 : ℝ)..h y, g (y, t)) =
      fun y => ∫ t in (0 : ℝ)..1, B (y, t) := by
    funext y
    simp only [B, R, intervalIntegral.integral_smul]
    simpa only [zero_mul, one_mul] using
      (intervalIntegral.smul_integral_comp_mul_right (fun t => g (y, t))
        (a := 0) (b := 1) (h y)).symm
  dsimp only
  rw [hrewrite]
  refine ⟨smoothFixedIntegral hV hS hprod hB, ?_⟩
  intro x hx w
  let b := h x
  let c := fderiv ℝ h x w
  let L : X →L[ℝ] X × ℝ := (ContinuousLinearMap.id ℝ X).prod 0
  let D := fun t : ℝ => (fderiv ℝ B (x, t)).comp L
  let F₁ := fun t : ℝ => fderiv ℝ g (x, t) (w, 0)
  let F₂ := fun t : ℝ => g (x, t * b) + t • fderiv ℝ g (x, t * b) (0, b)
  have hDfull : ContinuousOn (fun q => (fderiv ℝ B q).comp L) (R ⁻¹' U) :=
    (hB.continuousOn_fderiv_of_isOpen hV (by simp)).clm_comp continuousOn_const
  have hD : ContinuousOn D (Icc (0 : ℝ) 1) :=
    hDfull.comp (by fun_prop) (fun t ht => hprod ⟨hx, ht⟩)
  have hDint : IntervalIntegrable D volume 0 1 := hD.intervalIntegrable_of_Icc zero_le_one
  have hF : ContinuousOn (fderiv ℝ g) U := hg.continuousOn_fderiv_of_isOpen hU (by simp)
  have hscaled : MapsTo (fun t : ℝ => (x, t * b)) (Icc 0 1) U :=
    fun t ht => hsub x hx _ (hscale ht)
  have hF₂ : ContinuousOn F₂ (Icc 0 1) :=
    (hg.continuousOn.comp (by fun_prop) hscaled).add
      (continuousOn_id.smul ((hF.clm_apply continuousOn_const).comp (by fun_prop) hscaled))
  have hF₁scaled : ContinuousOn (fun t : ℝ => b • F₁ (t * b)) (Icc 0 1) :=
    ((hF.clm_apply continuousOn_const).comp (by fun_prop) hscaled).const_smul b
  have hd (t : ℝ) (ht : t ∈ Icc 0 1) :
      D t w = b • F₁ (t * b) + c • F₂ t := by
    have hdh := (hh.differentiable (by simp) x).hasFDerivAt
    have hdt := (hasFDerivAt_id x).prodMk (hdh.const_mul t)
    have hdg := ((hg.contDiffAt (hU.mem_nhds (hscaled ht))).differentiableAt
      (by simp)).hasFDerivAt.comp x hdt
    have hdB := hdh.smul hdg
    have hslice := ((hB.contDiffAt (hV.mem_nhds (hprod ⟨hx, ht⟩))).differentiableAt
      (by simp)).hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))
    rw [show D t w = fderiv ℝ (fun y => B (y, t)) x w from
      (congrArg (fun M : X →L[ℝ] F => M w) hslice.fderiv).symm]
    rw [show fderiv ℝ (fun y => B (y, t)) x = _ from hdB.fderiv]
    change b • fderiv ℝ g (x, t * b) (w, t * c) + c • g (x, t * b) = _
    dsimp only [F₁, F₂]
    rw [show (w, t * c) = (w, 0) + (0, t * c) by simp,
      map_add, smul_add, show ((0 : X), t * c) = (t * c) • (0, 1) by simp,
      show ((0 : X), b) = b • (0, 1) by simp]
    simp only [map_smul, smul_smul, smul_add]
    rw [show b * (t * c) = c * (t * b) by ring]
    abel
  have hFTC : (∫ t in (0 : ℝ)..1, F₂ t) = g (x, b) := by
    have hder (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
        HasDerivAt (fun s : ℝ => s • g (x, s * b)) (F₂ t) t := by
      rw [uIcc_of_le zero_le_one] at ht
      have ht' : HasDerivAt (fun s : ℝ => (x, s * b)) (0, b) t := by
        simpa using HasDerivAt.prodMk (hasDerivAt_const t x) ((hasDerivAt_id t).mul_const b)
      have hgt := ((hg.contDiffAt (hU.mem_nhds (hscaled ht))).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt t ht'
      have hd := (hasDerivAt_id t).smul hgt
      change HasDerivAt (fun s : ℝ => s • g (x, s * b)) _ t at hd
      simpa only [F₂, Function.comp_apply, id_eq, add_comm, one_smul] using hd
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (hF₂.intervalIntegrable_of_Icc zero_le_one)
  rw [(fixedIntegralDerivative hV hS hx hprod hB).fderiv]
  change (∫ t in (0 : ℝ)..1, D t) w = _
  rw [intervalIntegral.integral_of_le zero_le_one,
    ContinuousLinearMap.integral_apply (hDint.1), ← intervalIntegral.integral_of_le zero_le_one]
  have hrescaled : (∫ t in (0 : ℝ)..1, b • F₁ (t * b)) = ∫ t in (0 : ℝ)..b, F₁ t := by
    rw [intervalIntegral.integral_smul, intervalIntegral.smul_integral_comp_mul_right]
    simp
  rw [intervalIntegral.integral_congr (fun t ht => hd t (by simpa using ht)),
    intervalIntegral.integral_add (f := fun t => b • F₁ (t * b)) (g := fun t => c • F₂ t)
      (hF₁scaled.intervalIntegrable_of_Icc zero_le_one)
      ((hF₂.const_smul c).intervalIntegrable_of_Icc zero_le_one),
    hrescaled, intervalIntegral.integral_smul, hFTC]
  exact add_comm _ _

private theorem frameExpansion {k d : ℕ} {n : Point d} {E : Point k →ₗᵢ[ℝ] Point d}
    (hn : ‖n‖ = 1) (hE : LinearMap.range E.toLinearMap = {w | inner ℝ w n = 0})
    (v : Point d) :
    (∑ j, inner ℝ (E (basis j)) v • E (basis j)) + inner ℝ n v • n = v := by
  have hperp (w : Point k) : inner ℝ (E w) n = 0 := by
    have hm : E w ∈ (LinearMap.range E.toLinearMap : Set (Point d)) := ⟨w, rfl⟩
    rwa [hE] at hm
  let a := inner ℝ n v
  have hm : v - a • n ∈ (LinearMap.range E.toLinearMap : Set (Point d)) := by
    rw [hE]
    change inner ℝ (v - a • n) n = 0
    simp [a, inner_sub_left, real_inner_smul_left, hn,
      real_inner_comm v n]
  obtain ⟨w, hw⟩ := hm
  change E w = v - a • n at hw
  have hv : E w + a • n = v := by rw [hw, sub_add_cancel]
  have hc (j : Fin k) : inner ℝ (E (basis j)) v = w j := by
    rw [← hv, inner_add_right, real_inner_smul_right, hperp, mul_zero, add_zero,
      E.inner_map_map]
    simp [basis, EuclideanSpace.inner_single_left]
  have hb : ∑ j, w j • basis j = w := by
    simpa only [basis, ← EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin k) ℝ).sum_repr w
  rw [show (∑ j, inner ℝ (E (basis j)) v • E (basis j)) = E w by
    simp_rw [hc, ← E.map_smul]
    exact (map_sum E.toLinearMap _ _).symm.trans (congrArg E hb)]
  exact hv

private def contractFlux {d m : ℕ} (Q : FluxField d m) (x : Point d) :
    Point d →L[ℝ] Value m :=
  ∑ i, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (fluxRow Q i x)

private theorem contractFlux_apply {d m : ℕ} (Q : FluxField d m) (x v : Point d) :
    contractFlux Q x v = ∑ i, v i • fluxRow Q i x := by
  simp [contractFlux, ContinuousLinearMap.smulRight_apply]

private theorem inwardDivergence {k d m : ℕ} {n : Point d}
    {E : Point k →ₗᵢ[ℝ] Point d} (hn : ‖n‖ = 1)
    (hE : LinearMap.range E.toLinearMap = {w | inner ℝ w n = 0})
    {Q : FluxField d m} (p : Point d) (q : Point k × ℝ)
    (hq : ∀ i, DifferentiableAt ℝ (fluxRow Q i) (p + E q.1 - q.2 • n)) :
    let P := fun r : Point k × ℝ => p + E r.1 - r.2 • n
    let F := fun v r => contractFlux Q (P r) v
    (∑ j, fderiv ℝ (F (E (basis j))) q (basis j, 0)) -
      fderiv ℝ (F n) q (0, 1) = fluxDiv Q (P q) := by
  intro P F
  let L := E.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ (Point k) ℝ) -
    (ContinuousLinearMap.snd ℝ (Point k) ℝ).smulRight n
  have hP : HasFDerivAt P L q :=
    ((E.toContinuousLinearMap.hasFDerivAt.comp q
      (ContinuousLinearMap.fst ℝ (Point k) ℝ).hasFDerivAt).const_add p).sub
      ((ContinuousLinearMap.snd ℝ (Point k) ℝ).smulRight n).hasFDerivAt
  have hD (v : Point d) (r : Point k × ℝ) :
      fderiv ℝ (F v) q r = ∑ i, v i • fderiv ℝ (fluxRow Q i) (P q) (L r) := by
    have hd := HasFDerivAt.fun_sum (u := Finset.univ) (fun (i : Fin d) _ =>
      ((hq i).hasFDerivAt.comp q hP).const_smul (v i))
    simp only [F, contractFlux_apply]
    rw [show fderiv ℝ (fun s => ∑ i, v i • fluxRow Q i (P s)) q = _ from hd.fderiv]
    simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, P]
  have hL₁ (j : Fin k) : L (basis j, 0) = E (basis j) := by
    change E (basis j) - (0 : ℝ) • n = _
    simp
  have hL₂ : L (0, 1) = -n := by
    change E 0 - (1 : ℝ) • n = _
    simp
  simp only [hD, hL₁, hL₂, map_neg, smul_neg, Finset.sum_neg_distrib, sub_neg_eq_add,
    fluxDiv, derivCoord]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [← map_smul]
  rw [← map_sum, ← map_add]
  congr 1
  have hb (v : Point d) : inner ℝ v (basis i) = v i := by
    rw [real_inner_comm]
    simp [basis, EuclideanSpace.inner_single_left]
  simpa only [hb, ← E.map_smul] using frameExpansion hn hE (basis i)

private theorem graphConormal {d m : ℕ} {D : Set (Point d)} {normal : Point d → Point d}
    {p n : Point d} {ρ : ℝ} {E : Point (d - 1) →ₗᵢ[ℝ] Point d}
    {h : Point (d - 1) → ℝ} (hD : IsOpen D) (hρ : 0 < ρ)
    (hg : BoundaryGraph D p n ρ E h)
    (hs : ∀ q ∈ frontier D, ‖normal q‖ = 1 ∧ D ⊆ halfSpace (normal q) (inner ℝ q (normal q)))
    {z : Point (d - 1)} (hz : z ∈ Metric.ball 0 ρ) (Q : FluxField d m) :
    let y := p + E z - h z • n
    dioGraphJacobian h z • normalFlux normal Q y =
      (∑ j, fderiv ℝ h z (basis j) • contractFlux Q y (E (basis j))) + contractFlux Q y n := by
  intro y
  let J := dioGraphJacobian h z
  have hT (j : Fin (d - 1)) :
      inner ℝ (E (basis j)) (J • normal y) = fderiv ℝ h z (basis j) := by
    rw [real_inner_smul_right]
    simpa [J, dioGraphJacobian, y] using graph_normal hD hρ hg hs hz (basis j) 0
  have hn : inner ℝ n (J • normal y) = 1 := by
    have he := graph_normal hD hρ hg hs hz 0 1
    simp only [map_zero, one_smul, zero_sub, inner_neg_left, mul_neg] at he
    rw [real_inner_smul_right]
    linarith [show -(J * inner ℝ n (normal y)) = -(1 : ℝ) from he]
  have hexp := frameExpansion hg.1 hg.2.1 (J • normal y)
  simp only [hT, hn, one_smul] at hexp
  rw [show normalFlux normal Q y = contractFlux Q y (normal y) from
    (contractFlux_apply Q y (normal y)).symm, ← map_smul, ← hexp, map_add, map_sum]
  simp only [map_smul]

/-- The tangent primitive on the inward segment has divergence equal to the graph
area density times the outward flux. See SZ16 L1856–1933 and PROOF §6.3. -/
public theorem BdryGraphFlux.proof : BdryGraphFlux.Stmt := by
  intro d m Ω hd p hp ρ E h hρ hg n a P Q hQ hdiv hplane
  let S := Metric.ball (0 : Point (d - 1)) ρ
  let X := Point (d - 1) × ℝ
  let chart : X → Point d := fun q => P q.1 q.2
  let F : Point d → X → Value m := fun v q => contractFlux Q (chart q) v
  have hΩ : IsOpen Ω.interior := by
    obtain ⟨f, hf, hΩ, _⟩ := Ω.definingFunction
    rw [hΩ]
    exact isOpen_lt hf.continuous continuous_const
  have hs (q : Point d) (hq : q ∈ frontier Ω.interior) :
      ‖Ω.normal q‖ = 1 ∧ Ω.interior ⊆ halfSpace (Ω.normal q) (inner ℝ q (Ω.normal q)) := by
    have hsupport := InwardHalfSpace.proof Ω hd q hq
    exact ⟨hsupport.1, hsupport.2.1⟩
  have hdepth (z : Point (d - 1)) (t : ℝ) : inner ℝ (P z t) n = a - t := by
    have hperp : inner ℝ (E z) n = 0 := by
      have hz : E z ∈ (LinearMap.range E.toLinearMap : Set (Point d)) := ⟨z, rfl⟩
      rwa [hg.2.1] at hz
    have hn : ‖n‖ = 1 := hg.1
    simp only [P, inner_sub_left, inner_add_left, hperp, add_zero,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow, mul_one, a]
  have hheight (z : Point (d - 1)) (hz : z ∈ S) : 0 ≤ h z := by
    have hb := abs_lt.mp (hg.2.2.2.2.2.1 z hz)
    have ht : h z ∈ Ioo (-ρ) ρ := ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have hy := (graph_frontier hΩ hρ hg hz ht).mpr rfl
    have hi := (InwardHalfSpace.proof Ω hd p hp).2.2 hy.1
    change inner ℝ (P z (h z)) n ≤ a at hi
    rw [hdepth] at hi
    linarith
  have hchart : ContDiff ℝ ∞ chart := (contDiff_const.add
    (E.toContinuousLinearMap.contDiff.comp contDiff_fst)).sub
      (contDiff_snd.smul contDiff_const)
  have hclosed (z : Point (d - 1)) {t : ℝ} (ht : 0 ≤ t) :
      P z t ∈ closure (halfSpace n a) := by
    have himage : P z '' Ioi (0 : ℝ) ⊆ halfSpace n a := by
      rintro _ ⟨s, hs', rfl⟩
      change inner ℝ (P z s) n < a
      rw [hdepth]
      exact sub_lt_self _ hs'
    have ht' : t ∈ closure (Ioi (0 : ℝ)) := by rwa [closure_Ioi]
    have hc : Continuous (P z) := continuous_const.sub (continuous_id.smul continuous_const)
    exact closure_mono himage (mem_closure_image hc.continuousAt ht')
  obtain ⟨U, hU, hsub, hQU⟩ := hQ
  let O := chart ⁻¹' U
  have hO : IsOpen O := hU.preimage hchart.continuous
  have hseg (z : Point (d - 1)) (hz : z ∈ S) (t : ℝ) (ht : t ∈ uIcc 0 (h z)) :
      (z, t) ∈ O :=
    hsub (hclosed z (by
      rw [uIcc_of_le (hheight z hz)] at ht
      exact ht.1))
  have hrow (i : Fin d) : ContDiffOn ℝ ∞ (fluxRow Q i) U :=
    contDiffOn_euclidean.mpr fun α => contDiffOn_euclidean.mp hQU (i, α)
  have hF (v : Point d) : ContDiffOn ℝ ∞ (F v) O := by
    simp only [F, contractFlux_apply]
    exact ContDiffOn.sum fun i _ =>
      ((hrow i).comp hchart.contDiffOn (fun _ hq => hq)).const_smul (v i)
  let T := fun j : Fin (d - 1) => F (E (basis j))
  let V := F n
  have hcalc (j : Fin (d - 1)) :=
    graphIntegralCalculus hO Metric.isOpen_ball (hF (E (basis j))) hg.2.2.1 hseg
  have hprimitive (j : Fin (d - 1)) : graphFluxPrimitive p n E h Q j =
      fun z => ∫ t in (0 : ℝ)..h z, T j (z, t) := by
    simp only [T, F, contractFlux_apply, chart]
    rfl
  refine ⟨fun j => ?_, ?_⟩
  · rw [hprimitive]
    exact (hcalc j).1
  intro z hz
  have hcont {J : Type} [TopologicalSpace J] {f : X → J} (hf : ContinuousOn f O) :
      ContinuousOn (fun t => f (z, t)) (uIcc 0 (h z)) :=
    hf.comp (by fun_prop) (hseg z hz)
  refine ⟨fun j => ?_, ?_⟩
  · simpa only [T, F, chart, contractFlux_apply] using
      (hcont ((hF (E (basis j))).continuousOn)).intervalIntegrable
  let D := fun (j : Fin (d - 1)) (t : ℝ) => fderiv ℝ (T j) (z, t) (basis j, 0)
  let N := fun t : ℝ => fderiv ℝ V (z, t) (0, 1)
  have hD (j : Fin (d - 1)) : IntervalIntegrable (D j) volume 0 (h z) := by
    have hc : ContinuousOn (fun q => fderiv ℝ (T j) q (basis j, 0)) O :=
      ContinuousOn.clm_apply
        ((hF (E (basis j))).continuousOn_fderiv_of_isOpen hO (by simp)) continuousOn_const
    exact (hcont hc).intervalIntegrable
  have hN : IntervalIntegrable N volume 0 (h z) := by
    have hc : ContinuousOn (fun q => fderiv ℝ V q (0, 1)) O :=
      ContinuousOn.clm_apply ((hF n).continuousOn_fderiv_of_isOpen hO (by simp)) continuousOn_const
    exact (hcont hc).intervalIntegrable
  have hder (t : ℝ) (ht : t ∈ uIcc 0 (h z)) : HasDerivAt (fun s => V (z, s)) (N t) t := by
    have hp' : HasDerivAt (fun s : ℝ => (z, s)) (0, 1) t :=
      HasDerivAt.prodMk (hasDerivAt_const t z) (hasDerivAt_id t)
    exact (((hF n).contDiffAt (hO.mem_nhds (hseg z hz t ht))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t hp'
  have hFTC : (∫ t in (0 : ℝ)..h z, N t) = V (z, h z) - V (z, 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hder hN
  have hsum : (∫ t in (0 : ℝ)..h z, ∑ j, D j t) = ∫ t in (0 : ℝ)..h z, N t := by
    refine intervalIntegral.integral_congr_Ioo_of_le (hheight z hz) (fun t ht => ?_)
    have hP : P z t ∈ halfSpace n a := by
      change inner ℝ (P z t) n < a
      rw [hdepth]
      exact sub_lt_self _ ht.1
    have hr (i : Fin d) : DifferentiableAt ℝ (fluxRow Q i) (P z t) :=
      ((hrow i).contDiffAt (hU.mem_nhds (hsub (subset_closure hP)))).differentiableAt (by simp)
    exact sub_eq_zero.mp ((inwardDivergence hg.1 hg.2.1 p (z, t) hr).trans (hdiv hP))
  have hv0 : V (z, 0) = 0 := by
    simpa only [V, F, chart, contractFlux_apply, normalFlux] using hplane z hz
  have hj (j : Fin (d - 1)) :
      derivCoord j (graphFluxPrimitive p n E h Q j) z =
        fderiv ℝ h z (basis j) • T j (z, h z) + ∫ t in (0 : ℝ)..h z, D j t := by
    rw [derivCoord, hprimitive]
    exact (hcalc j).2 z hz (basis j)
  rw [show P z (h z) = p + E z - h z • n from rfl, graphConormal hΩ hρ hg hs hz]
  change (∑ j, fderiv ℝ h z (basis j) • T j (z, h z)) + V (z, h z) = _
  simp_rw [hj, Finset.sum_add_distrib]
  rw [← intervalIntegral.integral_finsetSum (fun j _ => hD j), hsum, hFTC, hv0, sub_zero]

end BoundaryLayers
