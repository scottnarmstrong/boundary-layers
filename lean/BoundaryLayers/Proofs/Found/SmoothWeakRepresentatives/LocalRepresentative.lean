/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.FlatRegularity
public import BoundaryLayers.Statements.Found.Shared
import BoundaryLayers.Proofs.Found.SmoothWeakRepresentatives.FlatSmooth
import BoundaryLayers.Proofs.Found.SmoothWeakRepresentatives.PatchTools
import BoundaryLayers.Proofs.Found.WeakJetExtensionAndSobolevEmbedding.FlatReflection
import BoundaryLayers.Proofs.Found.WeakJetExtensionAndSobolevEmbedding.JetEmbedding
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Data.Set.Finite.List
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The local regularity construction follows PROOF §1.3. The finite Sobolev
embedding step is used at SZ17 L1362–1365. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace BoundaryLayers

variable {q d m : ℕ}

private theorem flat_open (flat : Bool) : IsOpen (flatRegion q flat) := by
  cases flat
  · exact isOpen_lt continuous_const
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (q + 1) => ℝ) (Fin.last q)).continuous
  · exact isOpen_univ

private theorem smul_flat_iff (flat : Bool) {a : ℝ} (ha : 0 < a) (x : Point (q + 1)) :
    a • x ∈ flatRegion q flat ↔ x ∈ flatRegion q flat := by
  cases flat
  · change 0 < a * x (Fin.last q) ↔ 0 < x (Fin.last q)
    exact mul_pos_iff_of_pos_left ha
  · rfl

private theorem dilation_pull_ae (flat : Bool) {v u : Field (q + 1) m}
    (h : v =ᵐ[volume.restrict (flatRegion q flat ∩ Metric.ball 0 (1 / 2))] u) :
    (fun x => v ((1 / 2 : ℝ) • x)) =ᵐ[volume.restrict (flatRegion q flat ∩ Metric.ball 0 1)]
      (fun x => u ((1 / 2 : ℝ) • x)) := by
  let e := Homeomorph.smulOfNeZero (1 / 2 : ℝ) (by norm_num) (α := Point (q + 1))
  let S : Set (Point (q + 1)) := flatRegion q flat ∩ Metric.ball 0 (1 / 2)
  have hpre : e ⁻¹' S = flatRegion q flat ∩ Metric.ball 0 1 := by
    ext x
    change ((1 / 2 : ℝ) • x ∈ flatRegion q flat ∧
      (1 / 2 : ℝ) • x ∈ Metric.ball 0 (1 / 2)) ↔ _
    rw [smul_flat_iff flat (by norm_num), mem_inter_iff]
    simp only [Metric.mem_ball, dist_zero_right, norm_smul]
    norm_num
  have hmap := Measure.map_addHaar_smul (volume : Measure (Point (q + 1)))
    (r := (1 / 2 : ℝ)) (by norm_num)
  apply (e.measurableEmbedding.ae_map_iff (p := fun x => v x = u x)).mp
  rw [← hpre, ← e.measurableEmbedding.restrict_map, show Measure.map e volume = _ from hmap,
    Measure.restrict_smul]
  exact (Measure.ae_ennreal_smul_measure_iff
    (show ENNReal.ofReal |((1 / 2 : ℝ) ^ Module.finrank ℝ (Point (q + 1)))⁻¹| ≠ 0 by positivity)).2 h

private theorem flat_quarter_rep (flat : Bool) (u : Field (q + 1) m)
    (h : ∀ j : ℕ, ∃ v : Field (q + 1) m, ContDiff ℝ (j : ℕ∞ω) v ∧
      v =ᵐ[volume.restrict (flatRegion q flat ∩ Metric.ball 0 (1 / 2))] u) :
    ∃ v : Field (q + 1) m, SmoothPatch (flatRegion q flat) 0 (1 / 4) v ∧
      v =ᵐ[volume.restrict (flatRegion q flat ∩ Metric.ball 0 (1 / 4))] u := by
  obtain ⟨v, hv, he⟩ := FlatSmoothExtend.proof flat (fun x => u ((1 / 2 : ℝ) • x))
    (fun j => by
      obtain ⟨w, hw, hwu⟩ := h j
      exact ⟨fun x => w ((1 / 2 : ℝ) • x),
        hw.comp (contDiff_id.const_smul _), dilation_pull_ae flat hwu⟩)
  obtain ⟨U, hU, hmem, hv⟩ := hv
  let e := Homeomorph.smulOfNeZero (2 : ℝ) (by norm_num) (α := Point (q + 1))
  have heS : e ⁻¹' (flatRegion q flat ∩ Metric.ball 0 (1 / 2)) =
      flatRegion q flat ∩ Metric.ball 0 (1 / 4) := by
    ext x
    change ((2 : ℝ) • x ∈ flatRegion q flat ∧ (2 : ℝ) • x ∈ Metric.ball 0 (1 / 2)) ↔ _
    rw [smul_flat_iff flat (by norm_num), mem_inter_iff]
    simp only [Metric.mem_ball, dist_zero_right, norm_smul]
    norm_num
    intro _
    constructor <;> intro hx <;> linarith
  have hcl : MapsTo e (closure (flatRegion q flat) ∩ Metric.ball 0 (1 / 4))
      (closure (flatRegion q flat) ∩ Metric.ball 0 (1 / 2)) := by
    intro x hx
    refine ⟨?_, ?_⟩
    · exact (e.continuous.closure_preimage_subset (flatRegion q flat))
        (show x ∈ closure (e ⁻¹' flatRegion q flat) by
          simpa only [show e ⁻¹' flatRegion q flat = flatRegion q flat from
            Set.ext (smul_flat_iff flat (by norm_num : 0 < (2 : ℝ)))] using hx.1)
    · rw [Metric.mem_ball, dist_zero_right]
      change ‖(2 : ℝ) • x‖ < (1 / 2 : ℝ)
      have hx' : ‖x‖ < (1 / 4 : ℝ) := by simpa only [Metric.mem_ball, dist_zero_right] using hx.2
      rw [norm_smul]
      norm_num
      linarith
  refine ⟨fun x => v (e x), ⟨e ⁻¹' U, hU.preimage e.continuous, fun _ hx => hmem (hcl hx),
    hv.comp ((contDiff_id.const_smul (2 : ℝ)).contDiffOn) (mapsTo_preimage _ _)⟩, ?_⟩
  have hmap := Measure.map_addHaar_smul (volume : Measure (Point (q + 1)))
    (r := (2 : ℝ)) (by norm_num)
  have hpush : ∀ᵐ y ∂Measure.map e (volume.restrict (flatRegion q flat ∩ Metric.ball 0 (1 / 4))),
      v y = u ((1 / 2 : ℝ) • y) := by
    rw [← heS, ← e.measurableEmbedding.restrict_map, show Measure.map e volume = _ from hmap,
      Measure.restrict_smul]
    exact he.filter_mono (Measure.ae_smul_measure_le _)
  filter_upwards [e.measurableEmbedding.ae_map_iff.mp hpush] with x hx
  exact hx.trans (by change u ((1 / 2 : ℝ) • ((2 : ℝ) • x)) = u x; rw [smul_smul]; norm_num)

private def classicalJet (v : Field d m) : List (Fin d) → Field d m
  | [] => v
  | i :: w => derivCoord i (classicalJet v w)

private theorem classicalJet_smooth {v : Field d m} (hv : ContDiff ℝ ∞ v) :
    ∀ w, ContDiff ℝ ∞ (classicalJet v w)
  | [] => hv
  | i :: w => contDiffOn_univ.mp
      (scalar_deriv_smoothOn isOpen_univ (classicalJet_smooth hv w).contDiffOn i)

private theorem classicalJet_weak {S K : Set (Point d)} (hS : MeasurableSet S)
    (hK : IsCompact K) (hSK : S ⊆ K) {v u : Field d m} (hv : ContDiff ℝ ∞ v)
    (he : EqOn v u S) (k : ℕ) : HasWeakJet k S u (classicalJet v) := by
  refine ⟨(ae_restrict_mem hS).mono fun x hx => he hx, fun w _ => ?_, fun w _ => ?_⟩
  · exact memLp_on_compact_subset hS hK hSK (subset_univ _)
      (classicalJet_smooth hv w).continuous.continuousOn
  · exact classical_patch_gradient hS hK hSK (subset_univ _) isOpen_univ
      (classicalJet_smooth hv w).contDiffOn

private theorem bounded_coefficients {A : Coeff d m} {S K : Set (Point d)} {r : ℝ}
    (hK : IsCompact K) (hSK : S ⊆ K) (hA : SmoothCoeffNear K A) (hr : 0 ≤ r) (k : ℕ) :
    ∃ M ≥ 0, ScaledCoeffBound k r S M A := by
  classical
  let I := Fin (k + 1) × Fin d × Fin d × Fin m × Fin m
  have hb (a : I) : ∃ M, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ a.1.val (fun y => A y a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) x‖ ≤ M := by
    obtain ⟨U, hU, hKU, hsm⟩ := hA a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2
    have hh : ContinuousOn (iteratedFDeriv ℝ a.1.val
        (fun y => A y a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)) K :=
      fun x hx => ((hsm.contDiffAt (hU.mem_nhds (hKU hx))).continuousAt_iteratedFDeriv
        (by simp)).continuousWithinAt
    exact (hK.image_of_continuousOn hh).isBounded.exists_norm_le
      |>.imp fun _ hC x hx => hC _ (mem_image_of_mem _ hx)
  choose M hM using hb
  obtain ⟨B, hB⟩ := (Set.finite_range (fun a : I => |r| ^ a.1.val * max 0 (M a))).bddAbove
  refine ⟨max 0 B, le_max_left _ _, fun i j α β l hl x hx => ?_⟩
  let a : I := (⟨l, Nat.lt_succ_of_le hl⟩, i, j, α, β)
  have hb₁ := hB (mem_range_self a)
  have hb₂ := hM a x (hSK hx)
  calc
    _ = |r| ^ l * ‖iteratedFDeriv ℝ l (fun y => A y i j α β) x‖ := by rw [abs_of_nonneg hr]
    _ ≤ |r| ^ a.1.val * max 0 (M a) := mul_le_mul_of_nonneg_left
      (hb₂.trans (le_max_right _ _)) (by positivity)
    _ ≤ _ := hb₁.trans (le_max_right _ _)

private theorem flat_regularize (higher : FlatHigherJet.Stmt) (flat : Bool)
    (bc : BoundaryCondition) (A : Coeff (q + 1) m) (f u f' : Field (q + 1) m)
    (G W G' : FluxField (q + 1) m) (ell : ℝ)
    (hA : Elliptic ell A) (hAs : SmoothCoeffNear (closure (flatRegion q flat) ∩ Metric.ball 0 2) A)
    (hAb : ∀ k, ∃ M ≥ 0, ScaledCoeffBound k 1 (flatRegion q flat ∩ Metric.ball 0 2) M A)
    (hf : ContDiff ℝ ∞ f') (hG : ContDiff ℝ ∞ G')
    (hff : EqOn f' f (flatRegion q flat ∩ Metric.ball 0 2))
    (hGG : EqOn G' G (flatRegion q flat ∩ Metric.ball 0 2))
    (hweak : PatchWeakEquation bc (flatRegion q flat) 0 2 A f G u W) :
    ∃ v : Field (q + 1) m, SmoothPatch (flatRegion q flat) 0 (1 / 4) v ∧
      v =ᵐ[volume.restrict (flatRegion q flat ∩ Metric.ball 0 (1 / 4))] u := by
  classical
  apply flat_quarter_rep flat u
  intro j
  let k := j + (q + 1)
  let D := flatRegion q flat
  let K := D ∩ Metric.ball 0 2
  let U := D ∩ Metric.ball 0 1
  have hK : MeasurableSet K := ((flat_open flat).inter Metric.isOpen_ball).measurableSet
  let jf := classicalJet f'
  let jg (i : Fin (q + 1)) := classicalJet (fluxRow G' i)
  have hGps (i : Fin (q + 1)) : ContDiff ℝ ∞ (fluxRow G' i) :=
    contDiff_euclidean.2 fun α => contDiff_euclidean.1 hG (i, α)
  have hjf : HasWeakJet k K f jf :=
    classicalJet_weak hK (isCompact_closedBall 0 2)
      (inter_subset_right.trans Metric.ball_subset_closedBall) hf hff k
  have hjg (i) : HasWeakJet k K (fluxRow G i) (jg i) :=
    classicalJet_weak hK (isCompact_closedBall 0 2)
      (inter_subset_right.trans Metric.ball_subset_closedBall) (hGps i)
      (fun _ hx => congrArg (fun z => fluxRow (fun _ => z) i 0) (hGG hx)) k
  let L (w : List (Fin (q + 1))) := normLp 2 (volume.restrict K) (jf w) +
    ∑ i, normLp 2 (volume.restrict K) (jg i w)
  obtain ⟨N, hN⟩ := ((List.finite_length_le (Fin (q + 1)) k).image L).bddAbove
  obtain ⟨M, hM, hAb⟩ := hAb (k + 1)
  obtain ⟨C, hC, hH⟩ := higher (m := m) flat k ell M hA.1 hM
  obtain ⟨J, hJ, hJb⟩ := hH bc A f u G W jf jg (max 0 N) (le_max_left _ _)
    hA hAs hAb hjf hjg (fun w hw => (hN (mem_image_of_mem L hw)).trans (le_max_right _ _)) hweak
  obtain ⟨E, hE, hExt⟩ := FlatJetExtend.proof (q := q) flat k
  let B := C * (normLp 2 (volume.restrict K) u + max 0 N)
  have hB : 0 ≤ B := mul_nonneg hC.le (add_nonneg lpNorm_nonneg (le_max_left _ _))
  obtain ⟨V, JV, hV, hVu, hVb⟩ := hExt u J B hB hJ hJb
  obtain ⟨_, _, hEmb⟩ := SupportedJetEmbed.proof (d := q + 1) j 2 (by norm_num)
  obtain ⟨v, hv, hvV, _⟩ := hEmb V JV (E * B) (mul_nonneg hE.le hB) hV hVb
  have hh : v =ᵐ[volume.restrict (D ∩ Metric.ball 0 (1 / 2))] V := ae_restrict_of_ae hvV
  exact ⟨v, hv, hh.trans hVu⟩

private theorem point_representative (higher : FlatHigherJet.Stmt)
    (transport : GraphPatchTransport.Stmt)
    (Ω : Domain (q + 1)) (D : Set (Point (q + 1))) (n : Point (q + 1) → Point (q + 1))
    (hd : 2 ≤ q + 1) (hclass : InDomainClass Ω D n) (hD : IsOpen D)
    (bc : BoundaryCondition) (p x : Point (q + 1)) (r ell : ℝ)
    (hxD : x ∈ closure D) (hx : x ∈ Metric.ball p r)
    (A : Coeff (q + 1) m) (f u : Field (q + 1) m) (G W : FluxField (q + 1) m)
    (hA : Elliptic ell A) (hAs : SmoothCoeffNear (closure D ∩ Metric.ball p r) A)
    (hf : SmoothPatch D p r f) (hG : SmoothPatch D p r G)
    (hweak : PatchWeakEquation bc D p r A f G u W) :
    ∃ U : Set (Point (q + 1)), ∃ v : Field (q + 1) m, IsOpen U ∧ x ∈ U ∧
      ContDiffOn ℝ ∞ v U ∧ v =ᵐ[volume.restrict (D ∩ U)] u := by
  classical
  have hchoice : ∃ flat : Bool, ∃ s : ℝ, 0 < s ∧ s ≤ 2 ∧
      Metric.closedBall x s ⊆ Metric.ball p r ∧
      (if flat then Metric.ball x s ⊆ D else x ∈ frontier D) := by
    by_cases hi : x ∈ D
    · obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 (Metric.isOpen_ball.inter hD) x ⟨hx, hi⟩
      let s := min (ε / 2) 1
      have hs : 0 < s := lt_min (by positivity) (by norm_num)
      have hsub' := (Metric.closedBall_subset_ball (x := x)
        (show s < ε from (min_le_left _ _).trans_lt (by linarith))).trans hsub
      exact ⟨true, s, hs, (min_le_right _ _).trans (by norm_num),
        hsub'.trans inter_subset_left, Metric.ball_subset_closedBall.trans (hsub'.trans inter_subset_right)⟩
    · obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball x hx
      let s := min (ε / 2) 1
      exact ⟨false, s, lt_min (by positivity) (by norm_num), (min_le_right _ _).trans (by norm_num),
        (Metric.closedBall_subset_ball (show s < ε from (min_le_left _ _).trans_lt (by linarith))).trans hsub,
        by rw [frontier, hD.interior_eq]; exact ⟨hxD, hi⟩⟩
  obtain ⟨flat, s, hs, hs₂, hsball, hcase⟩ := hchoice
  obtain ⟨c, K, hc, _, hK, chart⟩ := transport Ω hd
  obtain ⟨Φ, Ψ, hΦ, hΨ, hleft, hright, hzero, himg, _, hside, hmap, _, hpull⟩ :=
    chart D n hclass flat x s hs (Or.inl hs₂) hcase
  let e : Point (q + 1) ≃ₜ Point (q + 1) :=
    ⟨⟨Φ, Ψ, hleft, hright⟩, hΦ.continuous, hΨ.continuous⟩
  let a := c * s
  let H := flatRegion q flat
  let B := Metric.ball (0 : Point (q + 1)) 2
  let S := closure D ∩ Metric.closedBall x s
  let A' := patchPullCoeff a Φ Ψ A
  let f' := fun z => a ^ 2 • f (Φ z)
  let G' := patchPullFlux a Φ Ψ G
  have hS : IsCompact S := (isCompact_closedBall x s).inter_left isClosed_closure
  have hsub : S ⊆ closure D ∩ Metric.ball p r := inter_subset_inter_right _ hsball
  have hsmooth : SmoothCoeffNear S A := fun i j α β => by
    obtain ⟨U, hU, hU', hsm⟩ := hAs i j α β
    exact ⟨U, hU, hsub.trans hU', hsm⟩
  have hfS : SmoothNear S f := by
    obtain ⟨U, hU, hU', hsm⟩ := hf
    exact ⟨U, hU, hsub.trans hU', hsm⟩
  have hGS : SmoothNear S G := by
    obtain ⟨U, hU, hU', hsm⟩ := hG
    exact ⟨U, hU, hsub.trans hU', hsm⟩
  have hmapS : MapsTo Φ (H ∩ B) S := fun z hz =>
    ⟨subset_closure ((hside z hz.2).1.mpr hz.1),
      Metric.ball_subset_closedBall (himg (mem_image_of_mem Φ hz.2))⟩
  obtain ⟨F, hF, _, _, _, hFS, hFe⟩ := smoothNear_localize hS hfS
  obtain ⟨Q, hQ, _, _, _, hQS, hQe⟩ := smoothNear_localize hS hGS
  have hQs : ContDiff ℝ ∞ (patchPullFlux a Φ Ψ Q) := by
    apply contDiff_euclidean.2
    rintro ⟨i, α⟩
    exact contDiff_const.mul (ContDiff.sum fun j _ =>
      ((contDiff_euclidean.1 (contDiffOn_univ.mp (scalar_deriv_smoothOn
          isOpen_univ hΨ.contDiffOn j)) i).comp hΦ).mul
        ((contDiff_euclidean.1 hQ (j, α)).comp hΦ))
  have hP (k : ℕ) : ∃ M ≥ 0, Elliptic (ell / K 1) A' ∧
      SmoothCoeffNear (closure H ∩ B) A' ∧
      ScaledCoeffBound k 1 (closure H ∩ B) (K (k + 1) * M) A' ∧
      (∀ (bc : BoundaryCondition) (f u : Field (q + 1) m) (G W : FluxField (q + 1) m),
        PatchWeakEquation bc D x s A f G u W →
        PatchWeakEquation bc H 0 2 A' (fun z => a ^ 2 • f (Φ z))
          (patchPullFlux a Φ Ψ G) (u ∘ Φ) (patchPullGradient Φ W)) := by
    obtain ⟨M, hM, hb⟩ := bounded_coefficients hS
      (inter_subset_inter_right (closure D) Metric.ball_subset_closedBall) hsmooth hs.le k
    have hAs' (i j α β) : SmoothNear (closure D ∩ Metric.ball x s) (fun z => A z i j α β) := by
      obtain ⟨U, hU, hU', hU''⟩ := hsmooth i j α β
      exact ⟨U, hU, (inter_subset_inter_right _ Metric.ball_subset_closedBall).trans hU', hU''⟩
    exact ⟨M, hM, hpull k ell M A hA hAs' hb⟩
  obtain ⟨_, _, hAc, hAsm, _, hW⟩ := hP 0
  have hAb (k : ℕ) : ∃ M ≥ 0, ScaledCoeffBound k 1 (H ∩ B) M A' := by
    obtain ⟨M, hM, _, _, hb, _⟩ := hP k
    exact ⟨K (k + 1) * M, mul_nonneg (zero_le_one.trans (hK _)) hM,
      fun i j α β l hl z hz => hb i j α β l hl z ⟨subset_closure hz.1, hz.2⟩⟩
  obtain ⟨v, hv, he⟩ := flat_regularize higher flat bc A' f' (u ∘ Φ)
    (fun z => a ^ 2 • F (Φ z)) G' (patchPullGradient Φ W) (patchPullFlux a Φ Ψ Q)
    (ell / K 1) hAc hAsm hAb ((hF.comp hΦ).const_smul (a ^ 2)) hQs
    (fun z hz => congrArg (fun y : Value m => a ^ 2 • y) (hFe (hFS (hmapS hz))))
    (fun z hz => by simp only [G', patchPullFlux, hQe (hQS (hmapS hz))])
    (hW bc f u G W (restrict_patch_weak hD.measurableSet
      (Metric.ball_subset_closedBall.trans hsball) hweak))
  obtain ⟨V, hV, hVs, hvm⟩ := hv
  let T := V ∩ Metric.ball (0 : Point (q + 1)) (1 / 4)
  let U := e '' T
  have hT : IsOpen T := hV.inter Metric.isOpen_ball
  have hU : IsOpen U := e.isOpenMap _ hT
  have hz : (0 : Point (q + 1)) ∈ Metric.ball 0 (1 / 4) := Metric.mem_ball_self (by norm_num)
  have hzB : (0 : Point (q + 1)) ∈ B := Metric.mem_ball_self (by norm_num)
  have hxU : x ∈ U := ⟨0, ⟨hVs ⟨(hside 0 hzB).2.mp (hzero ▸ hxD), hz⟩, hz⟩, hzero⟩
  have hi : e '' (H ∩ T) = D ∩ U := by
    ext y
    constructor
    · rintro ⟨z, ⟨hzH, hzT⟩, rfl⟩
      exact ⟨(hside z (Metric.ball_subset_ball (by norm_num) hzT.2)).1.mpr hzH,
        mem_image_of_mem e hzT⟩
    · rintro ⟨hyD, z, hzT, rfl⟩
      exact mem_image_of_mem e ⟨(hside z (Metric.ball_subset_ball (by norm_num) hzT.2)).1.mp hyD, hzT⟩
  refine ⟨U, v ∘ Ψ, hU, hxU, hvm.comp hΨ.contDiffOn ?_, ?_⟩
  · rintro y ⟨z, hz, rfl⟩
    change Ψ (Φ z) ∈ V
    rw [hleft]
    exact hz.1
  · have he' := ae_restrict_of_ae_restrict_of_subset
      (show H ∩ T ⊆ H ∩ Metric.ball 0 (1 / 4) from fun _ hz => ⟨hz.1, hz.2.2⟩) he
    have hp : (v ∘ Ψ) =ᵐ[Measure.map Φ (volume.restrict (H ∩ T))] u :=
      e.measurableEmbedding.ae_map_iff.mpr (he'.mono fun z hz => by
        change v (Ψ (Φ z)) = u (Φ z)
        rwa [hleft])
    rw [hmap _ ((flat_open flat).inter hT).measurableSet, ← show e '' (H ∩ T) = Φ '' (H ∩ T) from rfl,
      hi] at hp
    exact (Measure.ae_ennreal_smul_measure_iff (show ENNReal.ofReal (a⁻¹ ^ (q + 1)) ≠ 0 by positivity)).1 hp

/-- The small closure-side patch has an ambient smooth representative. -/
public theorem smooth_weak_values (higher : FlatHigherJet.Stmt) (transport : GraphPatchTransport.Stmt)
    (Ω : Domain d) (D : Set (Point d)) (n : Point d → Point d)
    (bc : BoundaryCondition) (p : Point d) (r ell : ℝ) (A : Coeff d m)
    (f u : Field d m) (G W : FluxField d m)
    (hd : 2 ≤ d) (hclass : InDomainClass Ω D n) (hr : 0 < r) (hA : Elliptic ell A)
    (hAs : SmoothCoeffNear (closure D ∩ Metric.ball p r) A) (hf : SmoothPatch D p r f)
    (hG : SmoothPatch D p r G) (hw : PatchWeakEquation bc D p r A f G u W) :
    ∃ v : Field d m, ContDiff ℝ ∞ v ∧ v =ᵐ[volume.restrict (D ∩ Metric.ball p (r / 2))] u := by
  cases d with
  | zero => omega
  | succ q =>
    let S := D ∩ Metric.ball p (r / 2)
    have hD := (DomainClassBasic.proof Ω D n hd hclass).1
    have hS := hD.inter (Metric.isOpen_ball (x := p) (ε := r / 2))
    have hc : closure S ⊆ closure D ∩ Metric.ball p r := by
      refine closure_inter_subset.trans (inter_subset_inter_right _ ?_)
      exact (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall).trans
        (Metric.closedBall_subset_ball (by linarith))
    have hl (x : closure S) := point_representative higher transport Ω D n hd hclass hD bc
      p x r ell (hc x.property).1 (hc x.property).2 A f u G W hA hAs hf hG hw
    choose U v hU hx hv hae using hl
    exact glue_patch_representatives hS hU (fun x hx' => mem_iUnion.mpr ⟨⟨x, hx'⟩, hx _⟩) hv
      (fun i => ae_restrict_of_ae_restrict_of_subset
        (inter_subset_inter_left _ inter_subset_left) (hae i))

end BoundaryLayers
