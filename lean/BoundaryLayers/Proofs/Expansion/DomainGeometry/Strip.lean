/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Expansion.Domain
public import BoundaryLayers.Proofs.Expansion.Collar.CollarFacts
public import BoundaryLayers.Proofs.Expansion.Collar.Main
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Volume of thin boundary strips in balls. Expansion paper, Section 5. -/

open MeasureTheory Set Filter Metric
open scoped ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.DomainGeometry

variable {d k : ℕ}

/-- A subset of a ball which meets every line in direction `n` in a set of diameter at most `L`. -/
private theorem volume_le_of_lines {n x : Point (k + 1)} (hn : ‖n‖ = 1) {E : Set (Point (k + 1))}
    (hE : MeasurableSet E) {r L : ℝ} (hr : 0 ≤ r) (hEr : E ⊆ ball x r)
    (hline : ∀ y ∈ E, ∀ τ : ℝ, y + τ • n ∈ E → |τ| ≤ L) :
    volume E ≤ ENNReal.ofReal (L * (2 * r) ^ k) := by
  have hon : Orthonormal ℝ (({0} : Set (Fin (k + 1))).domRestrict fun _ => n) :=
    ⟨fun _ => hn, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace])
  have hb0 : b 0 = n := hb 0 rfl
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
  let ψ : ℝ × (Fin k → ℝ) → Point (k + 1) := fun q => b.repr.symm (WithLp.toLp 2 (e.symm q))
  have hψ : MeasurePreserving ψ (volume.prod volume) volume :=
    b.measurePreserving_repr_symm.comp ((PiLp.volume_preserving_toLp (Fin (k + 1))).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm)
  have hrepr : ∀ q i, b.repr (ψ q) i = (e.symm q) i := fun q i => by
    simp only [ψ, LinearIsometryEquiv.apply_symm_apply]
  have he0 : ∀ (t : ℝ) (w : Fin k → ℝ), e.symm (t, w) = Fin.cons t w := fun t w => by
    change Fin.insertNth (α := fun _ => ℝ) 0 t w = _
    rw [Fin.insertNth_zero']
  have hshift : ∀ t t' w, ψ (t', w) = ψ (t, w) + (t' - t) • n := by
    intro t t' w
    apply b.repr.injective
    ext i
    have hi : b.repr n i = (Pi.single 0 1 : Fin (k + 1) → ℝ) i := by
      rw [← hb0, b.repr_self, PiLp.single_apply, Pi.single_apply]
    rw [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, hrepr, hrepr, hi, he0, he0]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp [Fin.succ_ne_zero]
  set box : Set (Fin k → ℝ) :=
    Set.univ.pi fun j => Icc (b.repr x j.succ - r) (b.repr x j.succ + r) with hbox
  have hslice : ∀ w, volume ((fun t => (t, w)) ⁻¹' (ψ ⁻¹' E)) ≤
      box.indicator (fun _ => ENNReal.ofReal L) w := by
    intro w
    by_cases hne : ((fun t => (t, w)) ⁻¹' (ψ ⁻¹' E)).Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.1 hne, measure_empty]
      exact bot_le
    obtain ⟨t₀, ht₀⟩ := hne
    have hw : w ∈ box := by
      intro j _
      have h1 : ‖b.repr (ψ (t₀, w) - x)‖ < r := by
        rw [b.repr.norm_map, ← dist_eq_norm]
        exact mem_ball.1 (hEr ht₀)
      have h2 := (PiLp.norm_apply_le (b.repr (ψ (t₀, w) - x)) j.succ).trans h1.le
      rw [map_sub, PiLp.sub_apply, hrepr, he0, Fin.cons_succ, Real.norm_eq_abs, abs_le] at h2
      exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
    rw [indicator_of_mem hw]
    refine (Real.volume_le_diam _).trans (Metric.ediam_le fun t ht t' ht' => ?_)
    rw [edist_dist, Real.dist_eq, abs_sub_comm]
    refine ENNReal.ofReal_le_ofReal (hline _ ht _ ?_)
    rw [← hshift]
    exact ht'
  rw [← hψ.measure_preimage hE.nullMeasurableSet,
    Measure.prod_apply_symm (hψ.measurable hE)]
  refine (lintegral_mono hslice).trans ?_
  have hmbox : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  rw [lintegral_indicator_const hmbox, hbox, volume_pi_pi]
  simp only [Real.volume_Icc]
  simp only [show ∀ a : ℝ, a + r - (a - r) = 2 * r from fun a => by ring]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul' (by positivity)]

/-- Small radii and widths: along the normal at a nearby boundary point the strip has length at most `2 s`. -/
private theorem strip_small (Ω : SmoothDomain (k + 1)) (hd : 2 ≤ k + 1) :
    ∃ r₀ > 0, ∀ p ∈ Ω.boundary, ∀ (x : Point (k + 1)) (r s : ℝ), 0 < r → r ≤ r₀ →
      ball x r ⊆ ball p (3 * r) →
      volume {y ∈ Ω.interior ∩ ball x r | Ω.dist y < s} ≤
        ENNReal.ofReal (2 * s * (2 * r) ^ k) := by
  obtain ⟨col⟩ := Expansion.CollarExists.proof Ω hd
  have hρ := col.radius_pos
  obtain ⟨M, hM⟩ := col.exists_bound_normalField 1
  set K := max M 0 with hK
  have hK0 : 0 ≤ K := le_max_right _ _
  refine ⟨min (col.radius / 4) (1 / (6 * (K + 1))), lt_min (by positivity) (by positivity), ?_⟩
  intro p hp x r s hr hrr hball
  have hr1 : r ≤ col.radius / 4 := hrr.trans (min_le_left _ _)
  have hr2 : 3 * r * K ≤ 1 / 2 := by
    have h1 := hrr.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith only [h1, hr, hK0]
  have hsub : ball p (3 * r) ⊆ thickening col.radius Ω.boundary := fun z hz =>
    mem_thickening_iff.2 ⟨p, hp, (mem_ball.1 hz).trans_le (by linarith)⟩
  have hsub2 : ball p (3 * r) ⊆ thickening (2 * col.radius) Ω.boundary :=
    hsub.trans (thickening_mono (by linarith) _)
  have hpb : p ∈ ball p (3 * r) := mem_ball_self (by linarith)
  have hN : ∀ z ∈ ball p (3 * r), ‖col.normalField z - Ω.normal p‖ ≤ 1 / 2 := by
    intro z hz
    have h1 := (convex_ball p (3 * r)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := col.normalField) (C := K)
      (fun w hw => (col.contDiffAt_normalField (hsub2 hw)).differentiableAt (by simp))
      (fun w hw => by
        rw [← norm_iteratedFDeriv_one]
        exact (hM w (hsub hw)).trans (le_max_left _ _)) hpb hz
    rw [show col.normalField p = Ω.normal p by
      rw [Collar.normalField, col.foot_of_mem_boundary hp]] at h1
    refine h1.trans (le_trans ?_ hr2)
    rw [← dist_eq_norm, mul_comm (3 * r)]
    exact mul_le_mul_of_nonneg_left (mem_ball.1 hz).le hK0
  have hn : ‖Ω.normal p‖ = 1 := Collar.norm_normal_of_mem hp
  have hopen : IsOpen {y ∈ Ω.interior ∩ ball x r | Ω.dist y < s} :=
    ((Collar.isOpen_domain Ω).inter isOpen_ball).inter
      (isOpen_lt (continuous_infDist_pt _) continuous_const)
  refine volume_le_of_lines hn hopen.measurableSet hr.le (fun y hy => hy.1.2) ?_
  have key : ∀ y ∈ {y ∈ Ω.interior ∩ ball x r | Ω.dist y < s}, ∀ τ : ℝ, 0 < τ →
      y + τ • Ω.normal p ∈ {y ∈ Ω.interior ∩ ball x r | Ω.dist y < s} → τ ≤ 2 * s := by
    intro y hy τ hτ hy'
    have hyb := hball hy.1.2
    have hyb' := hball hy'.1.2
    have hseg : ∀ t ∈ Icc 0 τ, y + t • Ω.normal p ∈ ball p (3 * r) := by
      intro t ht
      have := (convex_ball p (3 * r)).add_smul_sub_mem hyb hyb'
        (t := t / τ) ⟨div_nonneg ht.1 hτ.le, (div_le_one hτ).2 ht.2⟩
      rwa [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hτ.ne'] at this
    have hder : ∀ t ∈ Icc 0 τ, HasDerivAt (fun t : ℝ => col.depth (y + t • Ω.normal p))
        (fderiv ℝ col.depth (y + t • Ω.normal p) (Ω.normal p)) t := by
      intro t ht
      have h1 : HasDerivAt (fun t : ℝ => y + t • Ω.normal p) (Ω.normal p) t := by
        simpa using ((hasDerivAt_id t).smul_const (Ω.normal p)).const_add y
      exact ((col.contDiffAt_depth (hsub2 (hseg t ht))).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt t h1
    obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun t : ℝ => col.depth (y + t • Ω.normal p)) _ hτ
      (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
      (fun t ht => hder t (Ioo_subset_Icc_self ht))
    have htI := Ioo_subset_Icc_self ht
    have hle : fderiv ℝ col.depth (y + t • Ω.normal p) (Ω.normal p) ≤ -(1 / 2) := by
      rw [col.fderiv_depth (hsub2 (hseg t htI)), neg_le_neg_iff]
      have h1 := hN _ (hseg t htI)
      have h2 := real_inner_le_norm (Ω.normal p - col.normalField (y + t • Ω.normal p)) (Ω.normal p)
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hn, mul_one, norm_sub_rev] at h2
      change 1 / 2 ≤ inner ℝ (col.normalField (y + t • Ω.normal p)) (Ω.normal p)
      linarith
    have hd0 : Ω.dist y = col.depth y :=
      col.dist_eq_depth (hsub2 hyb) (subset_closure hy.1.1)
    have hd1 : Ω.dist (y + τ • Ω.normal p) = col.depth (y + τ • Ω.normal p) :=
      col.dist_eq_depth (hsub2 hyb') (subset_closure hy'.1.1)
    have hpos : 0 ≤ Ω.dist (y + τ • Ω.normal p) := infDist_nonneg
    have h0 : col.depth y < s := hd0 ▸ hy.2
    rw [hslope, div_le_iff₀ (by linarith)] at hle
    simp only [zero_smul, add_zero, sub_zero] at hle
    linarith
  intro y hy τ hτ
  rcases lt_trichotomy τ 0 with h | h | h
  · have := key _ hτ (-τ) (by linarith) (by rwa [neg_smul, add_neg_cancel_right])
    rwa [abs_of_neg h]
  · rw [h, abs_zero]
    have : 0 ≤ Ω.dist y := infDist_nonneg
    linarith [hy.2]
  · rw [abs_of_pos h]
    exact key y hy τ h hτ

end BoundaryLayers.DomainGeometry

namespace BoundaryLayers

open DomainGeometry

/-- Volume of thin boundary strips in balls. Expansion paper, Section 5. -/
public theorem Expansion.StripVolume.proof : Expansion.StripVolume.Stmt := by
  intro d Ω hd
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  obtain ⟨r₁, hr₁, hsmall⟩ := strip_small Ω hd
  -- a finite cover of the boundary by balls of radius `r₁`
  obtain ⟨t, htb, htf, htc⟩ := finite_cover_balls_of_compact (Collar.isCompact_boundary Ω) (half_pos hr₁)
  set N : ℝ := (htf.toFinset.card : ℝ) with hN
  set V : ℝ := (volume (ball (0 : Point (k + 1)) 1)).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hvolball : ∀ (x : Point (k + 1)) (r : ℝ), 0 ≤ r →
      volume (ball x r) = ENNReal.ofReal (r ^ (k + 1) * V) := by
    intro x r hr
    rw [Measure.addHaar_ball volume x hr, finrank_euclideanSpace, Fintype.card_fin,
      ENNReal.ofReal_mul (by positivity), hV, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  obtain ⟨M, hM⟩ := Ω.bounded.subset_ball (0 : Point (k + 1))
  set W : ℝ := (volume Ω.interior).toReal with hW
  have hW0 : 0 ≤ W := ENNReal.toReal_nonneg
  have hvolW : volume Ω.interior = ENNReal.ofReal W := by
    rw [hW, ENNReal.ofReal_toReal Ω.bounded.measure_lt_top.ne]
  set c : ℝ := min (r₁ / 4) 1 with hc
  have hc0 : 0 < c := lt_min (by positivity) one_pos
  have hc1 : c ≤ 1 := min_le_right _ _
  have hcr : c ≤ r₁ / 4 := min_le_left _ _
  set C₁ : ℝ := 2 * 2 ^ k with hC₁
  set C₂ : ℝ := V / c with hC₂
  set C₃ : ℝ := N * C₁ with hC₃
  set C₄ : ℝ := W / (c * r₁ ^ k) with hC₄
  have h1 : 0 < C₁ := by positivity
  have h2 : 0 ≤ C₂ := by positivity
  have h3 : 0 ≤ C₃ := mul_nonneg (Nat.cast_nonneg _) h1.le
  have h4 : 0 ≤ C₄ := by positivity
  refine ⟨C₁ + C₂ + C₃ + C₄, by linarith, fun x r s hr hs => ?_⟩
  set S := {y ∈ Ω.interior ∩ ball x r | Ω.dist y < s} with hS
  have hfin : ∀ C' : ℝ, C' ≤ C₁ + C₂ + C₃ + C₄ → volume S ≤ ENNReal.ofReal (C' * s * r ^ k) →
      volume S ≤ ENNReal.ofReal ((C₁ + C₂ + C₃ + C₄) * s * r ^ k) := fun C' hC' h =>
    h.trans (ENNReal.ofReal_le_ofReal (by gcongr))
  by_cases hsr : c * r ≤ s
  · refine hfin C₂ (by linarith) ?_
    refine (measure_mono (t := ball x r) fun y hy => hy.1.2).trans ?_
    rw [hvolball x r hr.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc r ^ (k + 1) * V = (V / c) * (c * r) * r ^ k := by
          rw [pow_succ]
          field_simp
      _ ≤ C₂ * s * r ^ k := by rw [hC₂]; gcongr
  rw [not_le] at hsr
  by_cases hrr : r ≤ r₁
  · rcases S.eq_empty_or_nonempty with h | ⟨y, hy⟩
    · rw [h, measure_empty]
      exact bot_le
    have hne : Ω.boundary.Nonempty := Collar.nonempty_boundary Ω (by omega)
    obtain ⟨p, hp, hyp⟩ := (infDist_lt_iff hne).1 (show infDist y Ω.boundary < s from hy.2)
    have hsr' : s ≤ r := by
      have : c * r ≤ r := mul_le_of_le_one_left hr.le hc1
      linarith
    have hball : ball x r ⊆ ball p (3 * r) := by
      intro z hz
      have hz' := mem_ball.1 hz
      have hy' := mem_ball.1 hy.1.2
      rw [dist_comm] at hy'
      exact mem_ball.2 (by linarith [dist_triangle4 z x y p])
    refine hfin C₁ (by linarith) ((hsmall p hp x r s hr hrr hball).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
    rw [hC₁, mul_pow]
    ring
  rw [not_le] at hrr
  have hrk : r₁ ^ k ≤ r ^ k := by gcongr
  by_cases hsc : s ≤ c
  swap
  · refine hfin C₄ (by linarith) ?_
    refine (measure_mono (t := Ω.interior) fun y hy => hy.1.1).trans ?_
    rw [hvolW]
    refine ENNReal.ofReal_le_ofReal ?_
    calc W = C₄ * c * r₁ ^ k := by
          rw [hC₄]
          field_simp
      _ ≤ C₄ * s * r ^ k := by
          gcongr
          exact (not_le.1 hsc).le
  · refine hfin C₃ (by linarith) ?_
    have hne : Ω.boundary.Nonempty := Collar.nonempty_boundary Ω (by omega)
    have hcover : S ⊆ ⋃ p ∈ htf.toFinset, {y ∈ Ω.interior ∩ ball p r₁ | Ω.dist y < s} := by
      intro y hy
      obtain ⟨q, hq, hyq⟩ := (infDist_lt_iff hne).1 (show infDist y Ω.boundary < s from hy.2)
      obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 (htc hq)
      refine mem_iUnion₂.2 ⟨p, htf.mem_toFinset.2 hp, ⟨hy.1.1, mem_ball.2 ?_⟩, hy.2⟩
      linarith [dist_triangle y q p, mem_ball.1 hqp]
    have hpiece : ∀ p ∈ htf.toFinset, volume {y ∈ Ω.interior ∩ ball p r₁ | Ω.dist y < s} ≤
        ENNReal.ofReal (C₁ * s * r₁ ^ k) := by
      intro p hp
      refine (hsmall p (htb (htf.mem_toFinset.1 hp)) p r₁ s hr₁ le_rfl
        (ball_subset_ball (by linarith))).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      rw [hC₁, mul_pow]
      ring
    refine (measure_mono hcover).trans ((measure_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum hpiece).trans ?_))
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc N * (C₁ * s * r₁ ^ k) = C₃ * s * r₁ ^ k := by rw [hC₃]; ring
      _ ≤ C₃ * s * r ^ k := mul_le_mul_of_nonneg_left hrk (mul_nonneg h3 hs.le)

/-- The closed ball version of the strip volume bound. Expansion paper, Section 5. -/
public theorem SmoothDomain.volume_strip_closedBall_le {d : ℕ} (Ω : SmoothDomain d) (hd : 2 ≤ d) :
    ∃ C > 0, ∀ (x : Point d) (r s : ℝ), 0 < r → 0 < s →
      volume {y ∈ Ω.interior ∩ closedBall x r | Ω.dist y < s} ≤
        ENNReal.ofReal (C * s * r ^ (d - 1)) := by
  obtain ⟨C, hC, h⟩ := Expansion.StripVolume.proof Ω hd
  refine ⟨C * 2 ^ (d - 1), by positivity, fun x r s hr hs => ?_⟩
  refine (measure_mono (t := {y ∈ Ω.interior ∩ ball x (2 * r) | Ω.dist y < s})
    fun y hy => ?_).trans ((h x (2 * r) s (by positivity) hs).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
  · exact ⟨⟨hy.1.1, closedBall_subset_ball (by linarith) hy.1.2⟩, hy.2⟩
  · rw [mul_pow]
    ring

end BoundaryLayers
