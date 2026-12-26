/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.FlatRegularity
import BoundaryLayers.Proofs.Found.FlatWeakTestApproximation.Localize
import BoundaryLayers.Proofs.Found.FlatWeakTestApproximation.Reflect
import BoundaryLayers.Proofs.Found.FlatWeakTestApproximation.Mollify
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Flat weak tests for PROOF §1.3. Extend across the spherical rim and use
the whole-space kernel of SLN L2100–2108 and its integral estimate at L2126–2133. -/

open MeasureTheory Set Filter Metric Function
open scoped ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

open FlatWeakTestApproximation

private theorem flat_measurable (q : ℕ) (flat : Bool) : MeasurableSet (flatRegion q flat) := by
  cases flat
  · exact (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last q)).continuous).measurableSet
  · exact MeasurableSet.univ

private theorem zero_extension_outer {d : ℕ} {F : Type*} [Zero F] {D : Set (Point d)}
    (hD : MeasurableSet D) {R r : ℝ} {f : Point d → F}
    (hf : f =ᵐ[volume.restrict ((D ∩ ball 0 R) \ closedBall 0 r)] 0) :
    D.indicator f =ᵐ[volume.restrict (ball 0 R \ closedBall 0 r)] 0 := by
  have hB : MeasurableSet (ball (0 : Point d) R \ closedBall 0 r) :=
    measurableSet_ball.diff measurableSet_closedBall
  have hK : MeasurableSet ((D ∩ ball 0 R) \ closedBall 0 r) :=
    (hD.inter measurableSet_ball).diff measurableSet_closedBall
  rw [EventuallyEq, ae_restrict_iff' hK] at hf
  rw [EventuallyEq, ae_restrict_iff' hB]
  filter_upwards [hf] with x hx hxB
  by_cases hxD : x ∈ D
  · rw [indicator_of_mem hxD]
    exact hx ⟨⟨hxD, hxB.1⟩, hxB.2⟩
  · exact indicator_of_notMem hxD _

private theorem weak_flat_extension {q m : ℕ} (flat : Bool) (bc : BoundaryCondition)
    {R r : ℝ} (hr : 0 < r) (hR : r < R) {u : Field (q + 1) m} {W : FluxField (q + 1) m}
    (h : HasWeakGradientOn (flatRegion q flat ∩ ball 0 R) u W)
    (hzero : bc = .dirichlet → HasWeakGradientOn (ball 0 R)
      ((flatRegion q flat).indicator u) ((flatRegion q flat).indicator W))
    (hu : u =ᵐ[volume.restrict ((flatRegion q flat ∩ ball 0 R) \ closedBall 0 r)] 0)
    (hW : W =ᵐ[volume.restrict ((flatRegion q flat ∩ ball 0 R) \ closedBall 0 r)] 0) :
    ∃ U : Field (q + 1) m, ∃ Z : FluxField (q + 1) m,
      HasWeakGradientOn univ U Z ∧ support U ⊆ closedBall 0 r ∧ support Z ⊆ closedBall 0 r ∧
      (bc = .dirichlet → support U ⊆ flatRegion q flat) ∧
      U =ᵐ[volume.restrict (flatRegion q flat ∩ ball 0 R)] u ∧
      Z =ᵐ[volume.restrict (flatRegion q flat ∩ ball 0 R)] W := by
  let D := flatRegion q flat
  let S := D ∩ closedBall 0 r
  let K := D ∩ ball 0 R
  let U := S.indicator u
  let Z := S.indicator W
  have hD := flat_measurable q flat
  have hU : support U ⊆ S := support_indicator_subset
  have hZ : support Z ⊆ S := support_indicator_subset
  have heU : U =ᵐ[volume.restrict K] u := indicator_closedBall_ae hD hu
  have heZ : Z =ᵐ[volume.restrict K] W := indicator_closedBall_ae hD hW
  have hlocal : HasWeakGradientOn D U Z := localize_rim hD hr hR h hu hW
  by_cases hbc : bc = .dirichlet
  · have hg := localize_rim (D := (univ : Set (Point (q + 1)))) MeasurableSet.univ hr hR
      (by simpa only [univ_inter] using hzero hbc)
      (by simpa only [univ_inter] using zero_extension_outer hD hu)
      (by simpa only [univ_inter] using zero_extension_outer hD hW)
    have hInd {F : Type} [Zero F] (f : Point (q + 1) → F) :
        (univ ∩ closedBall 0 r).indicator (D.indicator f) = S.indicator f := by
      rw [indicator_indicator]
      congr 1
      simp [S, inter_comm]
    rw [hInd u, hInd W] at hg
    exact ⟨U, Z, hg, hU.trans inter_subset_right, hZ.trans inter_subset_right,
      fun _ => hU.trans inter_subset_left, heU, heZ⟩
  cases flat
  · obtain ⟨u', W', hg, hue, hWe, hus, hWs⟩ := reflect_even hlocal hU hZ
    have he : ∀ᵐ x ∂volume.restrict K, x ∈ D :=
      (ae_restrict_mem (hD.inter measurableSet_ball)).mono fun _ h => h.1
    have hue' : u' =ᵐ[volume.restrict K] U := he.mono fun x hx => hue hx
    have hWe' : W' =ᵐ[volume.restrict K] Z := he.mono fun x hx => hWe hx
    exact ⟨u', W', hg, hus, hWs, fun hb => (hbc hb).elim,
      hue'.trans heU, hWe'.trans heZ⟩
  · exact ⟨U, Z, hlocal, hU.trans inter_subset_right, hZ.trans inter_subset_right,
      fun _ => subset_univ _, heU, heZ⟩

private theorem grad_translate {d m : ℕ} (a : Point d) {f : Field d m} (hf : ContDiff ℝ ∞ f) :
    gradVec (fun y => f (y - a)) = fun x => gradVec f (x - a) := by
  funext x
  have h₁ := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const a
  have h₂ := (hf.differentiable (by simp) (x - a)).hasFDerivAt
  have h := (h₂.comp x h₁).fderiv
  ext ⟨i, j⟩
  change fderiv ℝ (fun y => f (y - a)) x (basis i) j = _
  change fderiv ℝ (f ∘ (fun y => id y - a)) x (basis i) j = _
  rw [h]
  rfl

private def patchScale (R r : ℝ) (n : ℕ) : ℝ := ((R - r) / 8) / ((n : ℝ) + 1)

private theorem patchScale_pos {R r : ℝ} (hR : r < R) (n : ℕ) : 0 < patchScale R r n :=
  div_pos (by linarith) (by positivity)

private theorem patchScale_upper {R r : ℝ} (hR : r < R) (n : ℕ) :
    patchScale R r n ≤ (R - r) / 8 :=
  div_le_self (by linarith) (by exact le_add_of_nonneg_left (Nat.cast_nonneg n))

private theorem patchScale_tendsto (R r : ℝ) : Tendsto (patchScale R r) atTop (𝓝 0) := by
  have h := tendsto_atTop_add_const_right atTop (1 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ))
  exact tendsto_const_nhds.div_atTop h

private def patchBump (d : ℕ) {R r : ℝ} (hR : r < R) (n : ℕ) : ContDiffBump (0 : Point d) :=
  ⟨patchScale R r n / 2, patchScale R r n, by linarith [patchScale_pos hR n],
    by linarith [patchScale_pos hR n]⟩

private theorem flat_basis_norm (q : ℕ) : ‖(basis (Fin.last q) : Point (q + 1))‖ = 1 := by
  change ‖EuclideanSpace.single (Fin.last q) (1 : ℝ)‖ = 1
  simp

private theorem flat_coord_le_norm {q : ℕ} (x : Point (q + 1)) :
    ‖x (Fin.last q)‖ ≤ ‖x‖ :=
  PiLp.norm_apply_le x (Fin.last q)

private theorem patch_support_ball {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R r : ℝ} (hR : r < R) (n : ℕ) {a : Point d} (ha : ‖a‖ ≤ 2 * patchScale R r n)
    {f : Point d → F} (hf : support f ⊆ closedBall 0 r) :
    tsupport (mollify (patchBump d hR n) (fun y => f (y - a))) ⊆
      closedBall 0 (r + 3 * patchScale R r n) := by
  let S : Set (Point d) := {y | y - a ∈ closedBall 0 r}
  have hf' : support (fun y => f (y - a)) ⊆ S := fun _ hy => hf hy
  exact tsupport_mollify_subset (patchBump d hR n) hf' isClosed_closedBall (by
    intro y hy z hz
    have hy' : ‖y - a‖ ≤ r := mem_closedBall_zero_iff.mp hy
    have hz' : ‖z‖ < patchScale R r n := mem_ball_zero_iff.mp hz
    rw [mem_closedBall_zero_iff]
    calc
      ‖y + z‖ ≤ ‖y‖ + ‖z‖ := norm_add_le _ _
      _ ≤ (‖y - a‖ + ‖a‖) + ‖z‖ := by
        have h := norm_add_le (y - a) a
        rw [sub_add_cancel] at h
        linarith
      _ ≤ r + 3 * patchScale R r n := by linarith)

private theorem patch_support_face {q m : ℕ} {R r : ℝ} (hR : r < R) (n : ℕ)
    {f : Field (q + 1) m} (hf : support f ⊆ flatRegion q false) :
    tsupport (mollify (patchBump (q + 1) hR n)
      (fun y => f (y - (2 * patchScale R r n) • basis (Fin.last q)))) ⊆ flatRegion q false := by
  let a : Point (q + 1) := (2 * patchScale R r n) • basis (Fin.last q)
  let H : Set (Point (q + 1)) := {x | patchScale R r n ≤ x (Fin.last q)}
  have hH : IsClosed H :=
    isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last q)).continuous
  have ha : a (Fin.last q) = 2 * patchScale R r n := by
    change (2 * patchScale R r n) * basis (Fin.last q) (Fin.last q) = _
    simp [basis]
  refine (tsupport_mollify_subset (S := {y | y - a ∈ flatRegion q false})
    (T := H) _ (fun _ hy => hf hy) hH ?_).trans ?_
  · intro y hy z hz
    have hy' : 0 < y (Fin.last q) - a (Fin.last q) := hy
    have hz' : ‖z‖ < patchScale R r n := mem_ball_zero_iff.mp hz
    have hz₀ := (neg_le_abs (z (Fin.last q))).trans (flat_coord_le_norm z)
    change patchScale R r n ≤ y (Fin.last q) + z (Fin.last q)
    rw [ha] at hy'
    linarith
  · exact fun x hx => (patchScale_pos hR n).trans_le hx

private theorem grad_shifted_mollify {d m : ℕ} {U : Field d m} {Z : FluxField d m}
    (h : HasWeakGradientOn univ U Z) (b : ContDiffBump (0 : Point d)) (a : Point d) :
    gradVec (mollify b (fun x => U (x - a))) = mollify b (fun x => Z (x - a)) := by
  have hU : MemLp U 2 volume := by simpa only [Measure.restrict_univ] using h.1
  simp_rw [show mollify b (fun x => U (x - a)) = fun x => mollify b U (x - a) from
    funext (mollify_translate b a U)]
  rw [grad_translate a (mollify_smooth b (hU.locallyIntegrable (by norm_num))), grad_mollify h]
  exact (funext (mollify_translate b a Z)).symm

private theorem flat_approximation {q m : ℕ} (flat : Bool) (bc : BoundaryCondition)
    {R r : ℝ} (hR : r < R) {U : Field (q + 1) m} {Z : FluxField (q + 1) m}
    (h : HasWeakGradientOn univ U Z)
    (hU : support U ⊆ closedBall 0 r) (hZ : support Z ⊆ closedBall 0 r)
    (hdir : bc = .dirichlet → support U ⊆ flatRegion q flat)
    (μ : Measure (Point (q + 1))) [IsFiniteMeasure μ] (hμ : μ ≤ volume) :
    ∃ v : ℕ → Field (q + 1) m,
      (∀ j, EnergyTest bc (flatRegion q flat) (v j) ∧ tsupport (v j) ⊆ ball 0 R ∧
        MemLp (v j) 2 μ ∧ MemLp (gradVec (v j)) 2 μ) ∧
      Tendsto (fun j => lpNorm (v j - U) 2 μ + lpNorm (gradVec (v j) - Z) 2 μ)
        atTop (𝓝 0) := by
  classical
  let a : ℕ → Point (q + 1) := fun n => if flat = false ∧ bc = .dirichlet then
    (2 * patchScale R r n) • basis (Fin.last q) else 0
  let b := patchBump (q + 1) hR
  let v : ℕ → Field (q + 1) m := fun n => mollify (b n) (fun x => U (x - a n))
  have ha (n : ℕ) : ‖a n‖ ≤ 2 * patchScale R r n := by
    by_cases hb : flat = false ∧ bc = .dirichlet
    · simp [a, hb, norm_smul, flat_basis_norm, abs_of_pos (patchScale_pos hR n)]
    · simp [a, hb, (patchScale_pos hR n).le]
  have hS (n : ℕ) : r + 3 * patchScale R r n < R := by
    have h := patchScale_upper hR n
    linarith
  have hmU : MemLp U 2 volume := by simpa only [Measure.restrict_univ] using h.1
  have hmZ : MemLp Z 2 volume := by simpa only [Measure.restrict_univ] using h.2.1
  have hvs (n : ℕ) : ContDiff ℝ ∞ (v n) := by
    rw [show v n = fun x => mollify (b n) U (x - a n) from funext (mollify_translate (b n) (a n) U)]
    exact (mollify_smooth (b n) (hmU.locallyIntegrable (by norm_num))).comp
      (contDiff_id.sub contDiff_const)
  have hgrad (n : ℕ) :
      gradVec (v n) = mollify (b n) (fun x => Z (x - a n)) := grad_shifted_mollify h (b n) (a n)
  have hball (n : ℕ) : tsupport (v n) ⊆ closedBall 0 (r + 3 * patchScale R r n) :=
    patch_support_ball hR n (ha n) hU
  refine ⟨v, fun n => ?_, ?_⟩
  · have hvc : HasCompactSupport (v n) :=
      (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (hball n)
    have hgc : HasCompactSupport (gradVec (v n)) := by
      rw [hgrad]
      exact (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
        (patch_support_ball hR n (ha n) hZ)
    have hgs : Continuous (gradVec (v n)) := by
      rw [hgrad, show mollify (b n) (fun x => Z (x - a n)) = fun x => mollify (b n) Z (x - a n)
        from funext (mollify_translate (b n) (a n) Z)]
      exact (mollify_smooth (b n) (hmZ.locallyIntegrable (by norm_num))).continuous.comp
        (continuous_id.sub continuous_const)
    refine ⟨⟨hvs n, hvc, ?_⟩, (hball n).trans (closedBall_subset_ball (hS n)),
      (hvs n).continuous.memLp_of_hasCompactSupport hvc,
      hgs.memLp_of_hasCompactSupport hgc⟩
    intro hbc
    cases flat
    · simpa [v, b, a, hbc] using patch_support_face hR n (hdir hbc)
    · exact subset_univ _
  · have hlower (n : ℕ) : 0 ≤ (b n).rOut + ‖a n‖ :=
      add_nonneg (patchScale_pos hR n).le (norm_nonneg _)
    have hupper (n : ℕ) : (b n).rOut + ‖a n‖ ≤ 3 * patchScale R r n := by
      change patchScale R r n + ‖a n‖ ≤ _
      linarith [ha n]
    have hsmall : Tendsto (fun n => (b n).rOut + ‖a n‖) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hlower hupper
      simpa only [mul_zero] using (patchScale_tendsto R r).const_mul 3
    have h₁ := translated_mollify_tendsto hmU b a hsmall μ hμ
    have h₂ := translated_mollify_tendsto hmZ b a hsmall μ hμ
    have hv' (n : ℕ) : v n = fun x => mollify (b n) U (x - a n) :=
      funext (mollify_translate (b n) (a n) U)
    have hg' (n : ℕ) : gradVec (v n) = fun x => mollify (b n) Z (x - a n) :=
      (hgrad n).trans (funext (mollify_translate (b n) (a n) Z))
    have ht := h₁.add h₂
    rw [add_zero] at ht
    exact ht.congr (fun n => by rw [hg' n, hv' n])

public theorem FlatWeakTestDensity.proof : FlatWeakTestDensity.Stmt := by
  intro q m flat bc R r hr hR u W D K μ h hzero hu hW
  obtain ⟨U, Z, hglobal, hU, hZ, hdir, heU, heZ⟩ :=
    weak_flat_extension flat bc hr hR h hzero hu hW
  have hfinite : μ univ < ⊤ := by
    change (volume.restrict K) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (inter_subset_right : K ⊆ ball 0 R)).trans_lt
      ((measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall 0 R).measure_lt_top)
  have : IsFiniteMeasure μ := ⟨hfinite⟩
  obtain ⟨v, hv, hlim⟩ := flat_approximation flat bc hR hglobal hU hZ hdir μ Measure.restrict_le_self
  refine ⟨v, hv, hlim.congr ?_⟩
  intro n
  have h₁ := eLpNorm_congr_ae (p := 2) ((EventuallyEq.refl _ (v n)).sub heU)
  have h₂ := eLpNorm_congr_ae (p := 2) ((EventuallyEq.refl _ (gradVec (v n))).sub heZ)
  simp only [normLp, exponent, ENNReal.ofReal_ofNat, ← toReal_eLpNorm]
  exact congrArg₂ (fun x y : ℝ≥0∞ => x.toReal + y.toReal) h₁ h₂

end BoundaryLayers
