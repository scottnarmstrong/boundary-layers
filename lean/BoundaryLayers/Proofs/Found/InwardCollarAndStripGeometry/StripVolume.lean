/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.Surface
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Strip volume bounds for the strip of SLN L2214–2220 and the estimate in PROOF §5.2.
Slice a bounded convex patch in the coordinate directions. At a point within depth (a)
of a supporting plane, one of the coordinate directions leaves the patch within (da).
Each slice contributes only its two endpoint intervals. -/

open MeasureTheory Set Metric
open scoped ENNReal

noncomputable section

namespace BoundaryLayers

private theorem volume_slice_exits {S : Set ℝ} (hc : S.OrdConnected)
    (hup : BddAbove S) (hlo : BddBelow S) {w : ℝ} (hw : 0 ≤ w) :
    volume {t ∈ S | t + w ∉ S ∨ t - w ∉ S} ≤ ENNReal.ofReal (2 * w) := by
  have hsubset : {t ∈ S | t + w ∉ S ∨ t - w ∉ S} ⊆
      Icc (sSup S - w) (sSup S) ∪ Icc (sInf S) (sInf S + w) := by
    intro t ht
    rcases ht.2 with h | h
    · refine Or.inl ⟨?_, le_csSup hup ht.1⟩
      by_contra! hlt
      obtain ⟨u, hu, htu⟩ := exists_lt_of_lt_csSup ⟨t, ht.1⟩
        (show t + w < sSup S by linarith)
      exact h (hc.out ht.1 hu ⟨by linarith, htu.le⟩)
    · refine Or.inr ⟨csInf_le hlo ht.1, ?_⟩
      by_contra! hlt
      obtain ⟨u, hu, hut⟩ := exists_lt_of_csInf_lt ⟨t, ht.1⟩
        (show sInf S < t - w by linarith)
      exact h (hc.out hu ht.1 ⟨hut.le, by linarith⟩)
  refine (measure_mono hsubset).trans ((measure_union_le _ _).trans ?_)
  rw [Real.volume_Icc, Real.volume_Icc]
  simp only [sub_sub_cancel, add_sub_cancel_left, ← ENNReal.ofReal_add hw hw, two_mul, le_refl]

private def coordinateExits {d : ℕ} (A : Set (Point d)) (w : ℝ) (i : Fin d) :
    Set (Point d) :=
  {x ∈ A | x + w • basis i ∉ A ∨ x - w • basis i ∉ A}

private theorem volume_coordinateExits {k : ℕ} {A : Set (Point (k + 1))}
    (hA : MeasurableSet A) (hc : Convex ℝ A) {p : Point (k + 1)} {r w : ℝ}
    (hAr : A ⊆ ball p r) (hr : 0 < r) (hw : 0 ≤ w) (i : Fin (k + 1)) :
    volume (coordinateExits A w i) ≤ ENNReal.ofReal (2 * w * (2 * r) ^ k) := by
  classical
  let e := (MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).trans MeasurableEquiv.prodComm)
  have he : MeasurePreserving e volume (volume.prod volume) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _).trans
      ((volume_preserving_piFinSuccAbove (fun _ => ℝ) i).trans
        (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
          (ν := (volume : Measure (Fin k → ℝ)))))
  let T := coordinateExits A w i
  have hT : MeasurableSet T :=
    hA.inter ((hA.preimage (continuous_id.add continuous_const).measurable).compl.union
      (hA.preimage (continuous_id.sub continuous_const).measurable).compl)
  have hcoord (q : Fin k → ℝ) (t : ℝ) :
      (e.symm (q, t)) i = t ∧ ∀ j, (e.symm (q, t)) (i.succAbove j) = q j := by
    change i.insertNth (α := fun _ => ℝ) t q i = t ∧
      ∀ j, i.insertNth (α := fun _ => ℝ) t q (i.succAbove j) = q j
    simp
  have hshift (q : Fin k → ℝ) (t u : ℝ) :
      e.symm (q, t + u) = e.symm (q, t) + u • basis i := by
    ext j
    refine (i.forall_iff_succAbove (P := fun j =>
      (e.symm (q, t + u)) j = (e.symm (q, t) + u • basis i) j)).mpr ⟨?_, ?_⟩ j
    · simp [basis, (hcoord q _).1]
    · intro j
      simp [basis, (hcoord q _).2, Fin.succAbove_ne]
  have hdiff (q : Fin k → ℝ) (t : ℝ) (j : Fin (k + 1))
      (ht : e.symm (q, t) ∈ A) : |(e.symm (q, t)) j - p j| < r := by
    exact (by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (e.symm (q, t) - p) j :
        |(e.symm (q, t)) j - p j| ≤ ‖e.symm (q, t) - p‖).trans_lt
          (by simpa [dist_eq_norm] using hAr ht)
  let Q : Set (Fin k → ℝ) := Icc (fun j => p (i.succAbove j) - r)
    (fun j => p (i.succAbove j) + r)
  have hQvol : volume Q = ENNReal.ofReal ((2 * r) ^ k) := by
    dsimp [Q]
    rw [Real.volume_Icc_pi]
    simp_rw [show ∀ x : ℝ, x + r - (x - r) = 2 * r by intro x; ring]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity)]
  change volume T ≤ _
  rw [← he.symm.measure_preimage hT.nullMeasurableSet,
    Measure.prod_apply (hT.preimage e.symm.measurable)]
  calc
    _ ≤ ∫⁻ q, Q.indicator (fun _ => ENNReal.ofReal (2 * w)) q ∂volume := by
      apply lintegral_mono
      intro q
      let S := {t | e.symm (q, t) ∈ A}
      have hsect : Prod.mk q ⁻¹' (e.symm ⁻¹' T) =
          {t ∈ S | t + w ∉ S ∨ t - w ∉ S} := by
        ext t
        simp only [mem_preimage, T, coordinateExits, mem_ofPred_eq, S, hshift,
          sub_eq_add_neg, neg_smul]
      change volume (Prod.mk q ⁻¹' (e.symm ⁻¹' T)) ≤ _
      rw [hsect]
      by_cases hq : q ∈ Q
      · rw [indicator_of_mem hq]
        let f : ℝ →ᵃ[ℝ] Point (k + 1) :=
          AffineMap.lineMap (e.symm (q, 0)) (e.symm (q, 0) + basis i)
        have hf (t : ℝ) : f t = e.symm (q, t) := by
          rw [show e.symm (q, t) = e.symm (q, 0 + t) by rw [zero_add], hshift]
          simp [f, AffineMap.lineMap_apply_module]
          module
        have hS : S = f ⁻¹' A := by ext t; simp [S, hf]
        apply volume_slice_exits (hS.symm ▸ (hc.affine_preimage f).ordConnected) _ _ hw
        · refine ⟨p i + r, fun t ht => ?_⟩
          have h := abs_lt.mp (by simpa [(hcoord q t).1] using hdiff q t i ht)
          linarith [h.2]
        · refine ⟨p i - r, fun t ht => ?_⟩
          have h := abs_lt.mp (by simpa [(hcoord q t).1] using hdiff q t i ht)
          linarith [h.1]
      · rw [indicator_of_notMem hq]
        apply le_of_eq
        rw [show {t ∈ S | t + w ∉ S ∨ t - w ∉ S} = ∅ from ?_, measure_empty]
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        apply hq
        refine ⟨fun j => ?_, fun j => ?_⟩
        · have h := abs_lt.mp (by simpa [(hcoord q t).2] using hdiff q t (i.succAbove j) ht.1)
          linarith [h.1]
        · have h := abs_lt.mp (by simpa [(hcoord q t).2] using hdiff q t (i.succAbove j) ht.1)
          linarith [h.2]
    _ = _ := by
      rw [lintegral_indicator_const measurableSet_Icc, hQvol, ← ENNReal.ofReal_mul (by positivity)]

private theorem exists_large_normal_coordinate {k : ℕ} {ν : Point (k + 1)}
    (hν : ‖ν‖ = 1) : ∃ i, 1 / (k + 1 : ℝ) ≤ |ν i| := by
  by_contra! h
  have hsq : ∑ i, (ν i) ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hν, one_pow]
  have hc (i : Fin (k + 1)) : |ν i| ≤ 1 := by
    simpa [Real.norm_eq_abs, hν] using PiLp.norm_apply_le ν i
  have hs : ∑ i, (ν i) ^ 2 < ∑ _ : Fin (k + 1), 1 / (k + 1 : ℝ) := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => ?_)
    calc
      (ν i) ^ 2 = |ν i| ^ 2 := (sq_abs _).symm
      _ ≤ |ν i| := by nlinarith [mul_nonneg (abs_nonneg (ν i)) (sub_nonneg.mpr (hc i))]
      _ < _ := h i
  rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, mul_one_div_cancel (by positivity)] at hs
  exact (lt_irrefl _ hs)

private theorem strip_ball_volume {k : ℕ} {D : Set (Point (k + 1))}
    {n : Point (k + 1) → Point (k + 1)} (hD : IsOpen D) (hconv : Convex ℝ D)
    (hsupport : ∀ y ∈ frontier D, ‖n y‖ = 1 ∧ D ⊆ halfSpace (n y) (inner ℝ y (n y)))
    (p : Point (k + 1)) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    volume (boundaryStrip D a ∩ ball p r) ≤
      ENNReal.ofReal (((k + 1 : ℝ) ^ 2 * 2 ^ (k + 1)) * a * r ^ k) := by
  let A := D ∩ ball p r
  let w : ℝ := (k + 1 : ℝ) * a
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hsub : boundaryStrip D a ∩ ball p r ⊆ ⋃ i, coordinateExits A w i := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := infEDist_lt_iff.mp hx.1.2
    have hdist : ‖y - x‖ < a := by
      rw [← dist_eq_norm, dist_comm]
      rw [edist_dist] at hyx
      exact (ENNReal.ofReal_lt_ofReal_iff ha).mp hyx
    obtain ⟨hny, hside⟩ := hsupport y hy
    obtain ⟨i, hi⟩ := exists_large_normal_coordinate hny
    have hdot : inner ℝ y (n y) - inner ℝ x (n y) < a := by
      rw [← inner_sub_left]
      exact (show inner ℝ (y - x) (n y) ≤ ‖y - x‖ by
        simpa [hny] using real_inner_le_norm (y - x) (n y)).trans_lt hdist
    have hstep : a ≤ w * |n y i| := by
      have hm := mul_le_mul_of_nonneg_left hi hw
      calc
        a = w * (1 / (k + 1 : ℝ)) := by dsimp [w]; field_simp
        _ ≤ _ := hm
    have hb : inner ℝ (basis i) (n y) = n y i := by
      simp [basis, EuclideanSpace.inner_single_left]
    refine mem_iUnion.mpr ⟨i, ⟨⟨hx.1.1, hx.2⟩, ?_⟩⟩
    by_cases hsign : 0 ≤ n y i
    · refine Or.inl fun hm => ?_
      have hp := hside hm.1
      change inner ℝ (x + w • basis i) (n y) < inner ℝ y (n y) at hp
      rw [inner_add_left, real_inner_smul_left, hb] at hp
      rw [abs_of_nonneg hsign] at hstep
      linarith
    · refine Or.inr fun hm => ?_
      have hp := hside hm.1
      change inner ℝ (x - w • basis i) (n y) < inner ℝ y (n y) at hp
      rw [inner_sub_left, real_inner_smul_left, hb] at hp
      rw [abs_of_nonpos (le_of_not_ge hsign)] at hstep
      linarith
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  calc
    _ ≤ ∑' _ : Fin (k + 1), ENNReal.ofReal (2 * w * (2 * r) ^ k) :=
      ENNReal.tsum_le_tsum fun i => volume_coordinateExits
        (hD.measurableSet.inter measurableSet_ball) (hconv.inter (convex_ball _ _))
        inter_subset_right hr hw i
    _ = _ := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_nsmul]
      congr 1
      simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_pow]
      dsimp [w]
      ring

/-- The estimate holds at every width and every positive ball radius. -/
private theorem strip_ball_volume_of_class
    {d : ℕ} (Ω : Domain d) (hd : 2 ≤ d) :
    ∃ C > 0, ∀ (D : Set (Point d)) (n : Point d → Point d), InDomainClass Ω D n →
      ∀ p a r, 0 < a → 0 < r →
        volume (boundaryStrip D a ∩ ball p r) ≤ ENNReal.ofReal (C * a * r ^ (d - 1)) := by
  cases d with
  | zero => omega
  | succ k =>
    refine ⟨(k + 1 : ℝ) ^ 2 * 2 ^ (k + 1), by positivity, ?_⟩
    intro D n hD p a r ha hr
    obtain ⟨ho, _, hc, _, hn, _⟩ := DomainClassBasic.proof Ω D n hd hD
    simpa using strip_ball_volume ho hc hn p ha hr

public theorem LocalCollarVolume.proof : LocalCollarVolume.Stmt := by
  intro d Ω hd
  obtain ⟨C, hC, h⟩ := strip_ball_volume_of_class Ω hd
  exact ⟨1, one_pos, C, hC, fun D n hD p a r ha har _ => h D n hD p a r ha (ha.trans_le har)⟩

public theorem FixedCollarVolume.proof : FixedCollarVolume.Stmt := by
  intro d Ω hd
  obtain ⟨C, hC, hv⟩ := strip_ball_volume_of_class Ω hd
  obtain ⟨R, hR, hsubset⟩ := Ω.bounded.subset_ball_lt 0 0
  have hclass : InDomainClass Ω Ω.interior Ω.normal :=
    Or.inl ⟨1, le_rfl, 0, by simp [dilatedDomain], by simp [EqOn]⟩
  refine ⟨C * R ^ (d - 1), by positivity, fun a ha => ?_⟩
  have hs : boundaryStrip Ω.interior a ⊆ ball 0 R := fun x hx => hsubset hx.1
  calc
    _ = volume (boundaryStrip Ω.interior a ∩ ball 0 R) := by rw [inter_eq_left.mpr hs]
    _ ≤ _ := by simpa only [mul_right_comm C a] using hv Ω.interior Ω.normal hclass 0 a R ha hR

end BoundaryLayers
