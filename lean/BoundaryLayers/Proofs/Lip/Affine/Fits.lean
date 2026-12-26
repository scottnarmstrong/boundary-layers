/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lip.Iteration
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import BoundaryLayers.Proofs.Found.UnitBallWitnessAndSupportingCaps.Main
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Affine coefficient bounds and cap least squares, PROOF §2.3 and SLN L9875–9905. -/

open MeasureTheory Set Metric
open scoped ENNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

/-- Disjoint translates of the sublevel set fit in the ball of double radius. -/
private theorem affine_sublevel_volume {S : Set (Point d)} (hS : MeasurableSet S)
    {p e : Point d} {r : ℝ} (hr : 0 < r) (hball : S ⊆ ball p r)
    (he : ‖e‖ = 1) (c : Value m) (B : Point d →L[ℝ] Value m) (heB : 0 < ‖B e‖)
    {N : ℕ} (hN : 0 < N) :
    let a := r / N
    let bad := S ∩ {x | ‖c + B (x - p)‖ < a * ‖B e‖ / 2}
    (N : ℝ) * volume.real bad ≤ volume.real (ball p (2 * r)) := by
  let a := r / (N : ℝ)
  let v := fun x : Point d => c + B (x - p)
  let bad := S ∩ {x | ‖v x‖ < a * ‖B e‖ / 2}
  let shift := fun i : Fin N => ((i : ℕ) * a) • e
  let piece := fun i => (fun x => x + (-shift i)) ⁻¹' bad
  have ha : 0 < a := div_pos hr (Nat.cast_pos.mpr hN)
  have hv : Continuous v := continuous_const.add (B.continuous.comp (continuous_id.sub continuous_const))
  have hb : MeasurableSet bad := hS.inter (isOpen_lt hv.norm continuous_const).measurableSet
  have hpiece : ∀ i, MeasurableSet (piece i) := fun i =>
    hb.preimage (continuous_id.add continuous_const).measurable
  have hsub : ∀ i, piece i ⊆ ball p (2 * r) := by
    intro i x hx
    have hy : x + (-shift i) ∈ bad := hx
    have hb' : ‖x + (-shift i) - p‖ < r := by
      simpa only [mem_ball, dist_eq_norm] using hball hy.1
    have hshift : ‖shift i‖ ≤ r := by
      rw [show ‖shift i‖ = (i : ℕ) * a by
        simp only [shift, norm_smul, he, mul_one, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) ha.le)]]
      calc
        (i : ℕ) * a ≤ (N : ℝ) * a :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt.le) ha.le
        _ = r := by dsimp [a]; field_simp
    rw [mem_ball, dist_eq_norm, show x - p = (x + (-shift i) - p) + shift i by abel]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hdisj : Pairwise (fun i j => Disjoint (piece i) (piece j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hxi hxj => ?_
    have hi : ‖v (x + (-shift i))‖ < a * ‖B e‖ / 2 := hxi.2
    have hj : ‖v (x + (-shift j))‖ < a * ‖B e‖ / 2 := hxj.2
    have hsep : 1 ≤ |((j : ℕ) : ℝ) - (i : ℕ)| := by
      rcases lt_or_gt_of_ne (fun h : (i : ℕ) = (j : ℕ) => hij (Fin.ext h)) with h | h
      · have h' : (i : ℕ) + 1 ≤ (j : ℕ) := h
        have hc : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h'
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have h' : (j : ℕ) + 1 ≤ (i : ℕ) := h
        have hc : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h'
        rw [abs_of_nonpos (by linarith)]
        linarith
    have hdif : v (x + (-shift i)) - v (x + (-shift j)) =
        (((j : ℕ) - (i : ℕ) : ℝ) * a) • B e := by
      dsimp [v]
      rw [add_sub_add_left_eq_sub, ← map_sub]
      have ht : x + (-shift i) - p - (x + (-shift j) - p) = shift j - shift i := by abel
      rw [ht]
      simp only [shift, ← sub_smul, ← sub_mul, map_smul]
    have hlower : a * ‖B e‖ ≤ ‖v (x + (-shift i)) - v (x + (-shift j))‖ := by
      rw [hdif, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos ha]
      nlinarith [mul_le_mul_of_nonneg_right hsep (mul_nonneg ha.le heB.le)]
    linarith [norm_sub_le (v (x + (-shift i))) (v (x + (-shift j)))]
  have hvol : ∀ i, volume.real (piece i) = volume.real bad := by
    intro i
    exact congrArg ENNReal.toReal (measure_preimage_add_right volume (-shift i) bad)
  calc
    (N : ℝ) * volume.real bad = ∑ i, volume.real (piece i) := by
      simp [hvol]
    _ = volume.real (⋃ i, piece i) :=
      (measureReal_iUnion_fintype hdisj hpiece
        (fun i => measure_ne_top_of_subset (hsub i) measure_ball_lt_top.ne)).symm
    _ ≤ volume.real (ball p (2 * r)) := measureReal_mono
      (iUnion_subset hsub) measure_ball_lt_top.ne

/-- An affine field is square integrable on a measurable subset of a finite ball. -/
private theorem affine_memLp {S : Set (Point d)} (hS : MeasurableSet S)
    (p : Point d) {r : ℝ} (hball : S ⊆ ball p r)
    (c : Value m) (B : Point d →L[ℝ] Value m) :
    MemLp (fun x => c + B (x - p)) 2 (volume.restrict S) := by
  have : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr (measure_ne_top_of_subset hball measure_ball_lt_top.ne)
  have hv : Continuous (fun x => c + B (x - p)) :=
    continuous_const.add (B.continuous.comp (continuous_id.sub continuous_const))
  refine MemLp.of_bound (μ := volume.restrict S) hv.aestronglyMeasurable
    (‖c‖ + ‖B‖ * r) ?_
  filter_upwards [ae_restrict_mem hS] with x hx
  have hx' : ‖x - p‖ ≤ r := by
    simpa only [dist_eq_norm] using (mem_ball.mp (hball hx)).le
  exact (norm_add_le c (B (x - p))).trans (add_le_add_right (B.le_opNorm_of_le hx') ‖c‖)

/-- A pointwise lower bound on a measurable subset gives a lower bound for the cap norm. -/
private theorem lower_lp_of_subset {S G : Set (Point d)} (hG : MeasurableSet G)
    (hGS : G ⊆ S) {v : Field d m} (hv : MemLp v 2 (volume.restrict S))
    {a : ℝ} (ha : 0 ≤ a) (hpoint : ∀ x ∈ G, a ≤ ‖v x‖) :
    a * volume.real G ^ (1 / 2 : ℝ) ≤ normLp 2 (volume.restrict S) v := by
  have hμ : volume.restrict G ≤ volume.restrict S := Measure.restrict_mono hGS le_rfl
  have hh : eLpNorm (fun _ : Point d => a) 2 (volume.restrict G) ≤
      eLpNorm v 2 (volume.restrict S) := by
    apply le_trans _ (eLpNorm_mono_measure v hμ)
    apply eLpNorm_mono_ae aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem hG] with x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg ha] using hpoint x hx
  have h := ENNReal.toReal_mono hv.eLpNorm_ne_top hh
  rw [toReal_eLpNorm, toReal_eLpNorm, lpNorm_const' (by norm_num) (by norm_num),
    measureReal_restrict_apply_univ, Real.norm_eq_abs, abs_of_nonneg ha] at h
  simpa [normLp, exponent, one_div] using h

private theorem affine_unit_direction (B : Point d →L[ℝ] Value m) (hB : 0 < ‖B‖) :
    ∃ e : Point d, ‖e‖ = 1 ∧ ‖B‖ / 2 < ‖B e‖ := by
  by_contra! h
  have hle := B.opNorm_le_bound' (M := ‖B‖ / 2) (div_nonneg hB.le (by norm_num)) (fun x hx => by
    let e := ‖x‖⁻¹ • x
    have hx' : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
    have he : ‖e‖ = 1 := by
      rw [show ‖e‖ = ‖x‖⁻¹ * ‖x‖ by simp [e, norm_smul], inv_mul_cancel₀ hx]
    have hxe : ‖x‖ • e = x := by simp [e, smul_smul, mul_inv_cancel₀ hx]
    calc
      ‖B x‖ = ‖B e‖ * ‖x‖ := by
        calc
          ‖B x‖ = ‖B (‖x‖ • e)‖ := congrArg (fun y => ‖B y‖) hxe.symm
          _ = _ := by rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hx'.le, mul_comm]
      _ ≤ ‖B‖ / 2 * ‖x‖ := mul_le_mul_of_nonneg_right (h e he) hx'.le)
  linarith

/-- Coefficient control for the cap fit used in SLN L9886–9905. -/
public theorem LipAffineNorm.proof : LipAffineNorm.Stmt := by
  intro d Ω hd
  obtain ⟨c₀, hc₀, V, hV, hcap⟩ := DomainCapVolume.proof Ω hd
  let W := volume.real (ball (0 : Point d) 1) * (2 : ℝ) ^ d
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (W / (c₀ / 2)))
  have hNp : 0 < N := Nat.cast_pos.mp ((zero_lt_one.trans_le (le_max_left _ _)).trans hN)
  have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hNp
  have hWN : W ≤ (N : ℝ) * (c₀ / 2) := by
    have hh := (div_lt_iff₀ (show 0 < c₀ / 2 by positivity)).mp
      ((le_max_right 1 (W / (c₀ / 2))).trans_lt hN)
    linarith
  let k := (c₀ / 2) ^ (1 / 2 : ℝ)
  have hk : 0 < k := by dsimp [k]; positivity
  refine ⟨12 * N / k, by positivity, ?_⟩
  intro m D n hD p r hp hrange c B
  obtain ⟨hr, hrange⟩ := hrange
  let S := lipCap D p r
  let v : Field d m := fun x => c + B (x - p)
  let U := ‖c‖ + r * ‖B‖
  have hS : MeasurableSet S :=
    (DomainClassBasic.proof Ω D n hd hD).1.measurableSet.inter isOpen_ball.measurableSet
  have hSball : S ⊆ ball p r := inter_subset_right
  have hSfin : volume S ≠ ⊤ := measure_ne_top_of_subset hSball measure_ball_lt_top.ne
  have hv : MemLp v 2 (volume.restrict S) := affine_memLp hS p hSball c B
  change MemLp v 2 (volume.restrict S) ∧
    U ≤ 12 * N / k * r ^ (-(d : ℝ) / 2) * normLp 2 (volume.restrict S) v
  refine ⟨hv, ?_⟩
  have hUn : 0 ≤ U := by dsimp [U]; positivity
  by_cases hU : U = 0
  · rw [hU]
    exact mul_nonneg (by positivity) (by exact lpNorm_nonneg)
  have hR : 0 < r ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hr _
  have hmass : c₀ * r ^ d ≤ volume.real S := by
    have h := (hcap D n hD p hp r hr
      (hrange.imp (fun h => h.trans (by norm_num)) id)).1
    simpa [Measure.real, ENNReal.toReal_ofReal (show 0 ≤ c₀ * r ^ d by positivity)]
      using ENNReal.toReal_mono hSfin h
  let t := U / (12 * N)
  have ht : 0 ≤ t := div_nonneg hUn (by positivity)
  have hone : 1 ≤ (N : ℝ) := by exact_mod_cast hNp
  have hgood : ∃ G : Set (Point d), MeasurableSet G ∧ G ⊆ S ∧
      c₀ / 2 * r ^ d ≤ volume.real G ∧ ∀ x ∈ G, t ≤ ‖v x‖ := by
    by_cases hc : 2 * (r * ‖B‖) ≤ ‖c‖
    · refine ⟨S, hS, Subset.rfl, ?_, ?_⟩
      · exact (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hr.le _)).trans hmass
      · intro x hx
        have hBx := B.le_opNorm_of_le
          (by simpa only [dist_eq_norm] using (mem_ball.mp (hSball hx)).le)
        have htri : ‖c‖ ≤ ‖v x‖ + ‖B (x - p)‖ := by
          simpa [v] using norm_sub_le (v x) (B (x - p))
        dsimp [t]
        apply (div_le_iff₀ (by positivity : 0 < 12 * (N : ℝ))).mpr
        have hmul := mul_le_mul_of_nonneg_left hone (norm_nonneg (v x))
        dsimp [U]
        nlinarith
    · have hB : 0 < ‖B‖ := by
        by_contra! h
        have hz : ‖B‖ = 0 := le_antisymm h (norm_nonneg _)
        exact hc (by simp [hz])
      obtain ⟨e, he, heB⟩ := affine_unit_direction B hB
      have heBp : 0 < ‖B e‖ := by linarith
      let a := r / (N : ℝ) * ‖B e‖ / 2
      let bad := S ∩ {x | ‖v x‖ < a}
      have hbad : MeasurableSet bad :=
        hS.inter (isOpen_lt
          (continuous_const.add (B.continuous.comp (continuous_id.sub continuous_const))).norm
          continuous_const).measurableSet
      have hpack := affine_sublevel_volume hS hr hSball he c B heBp hNp
      change (N : ℝ) * volume.real bad ≤ volume.real (ball p (2 * r)) at hpack
      have hballvol : volume.real (ball p (2 * r)) = W * r ^ d := by
        rw [Measure.real, Measure.addHaar_ball_of_pos volume p (show 0 < 2 * r by positivity),
          finrank_euclideanSpace_fin, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (show 0 ≤ (2 * r) ^ d by positivity), mul_pow]
        unfold W Measure.real
        ring
      rw [hballvol] at hpack
      have hbadmass : volume.real bad ≤ c₀ / 2 * r ^ d := by
        apply le_of_mul_le_mul_left _ hNR
        calc
          (N : ℝ) * volume.real bad ≤ W * r ^ d := hpack
          _ ≤ ((N : ℝ) * (c₀ / 2)) * r ^ d :=
            mul_le_mul_of_nonneg_right hWN (pow_nonneg hr.le _)
          _ = _ := mul_assoc _ _ _
      refine ⟨S \ bad, hS.diff hbad, sdiff_subset, ?_, ?_⟩
      · rw [measureReal_sdiff inter_subset_left hbad hSfin]
        linarith
      · intro x hx
        have hx' : a ≤ ‖v x‖ := le_of_not_gt (fun h => hx.2 ⟨hx.1, h⟩)
        refine le_trans ?_ hx'
        dsimp [t, a, U]
        apply (div_le_iff₀ (show 0 < 12 * (N : ℝ) by positivity)).mpr
        rw [show r / (N : ℝ) * ‖B e‖ / 2 * (12 * (N : ℝ)) = 6 * (r * ‖B e‖) by field_simp; ring]
        nlinarith [mul_lt_mul_of_pos_left heB hr]
  obtain ⟨G, hG, hGS, hGmass, hpoint⟩ := hgood
  have hroot : k * r ^ ((d : ℝ) / 2) ≤ volume.real G ^ (1 / 2 : ℝ) := by
    have hh := Real.rpow_le_rpow (show 0 ≤ c₀ / 2 * r ^ d by positivity) hGmass
      (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    rw [Real.mul_rpow (by positivity) (pow_nonneg hr.le _), ← Real.rpow_natCast_mul hr.le] at hh
    simpa [k, div_eq_mul_inv] using hh
  have hlower := (mul_le_mul_of_nonneg_left hroot ht).trans
    (lower_lp_of_subset hG hGS hv ht hpoint)
  have hinv : r ^ (-(d : ℝ) / 2) = (r ^ ((d : ℝ) / 2))⁻¹ := by
    rw [neg_div, Real.rpow_neg hr.le]
  rw [hinv]
  calc
    U = (12 * N / k * (r ^ ((d : ℝ) / 2))⁻¹) * (t * (k * r ^ ((d : ℝ) / 2))) := by
      dsimp [t]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hlower (by positivity)

private def affineConormal (H : Tensor d m) (ν p : Point d) :
    (Point d →L[ℝ] Value m) →ₗ[ℝ] Value m where
  toFun B := conormal (fun _ => H) ν (fun x => B x) p
  map_add' B L := by
    have hderiv : fderiv ℝ (fun x => B x + L x) p = B + L := (B + L).fderiv
    ext α
    simp [conormal, flux, derivCoord, vec, hderiv, ContinuousLinearMap.fderiv,
      mul_add, Finset.sum_add_distrib]
  map_smul' a B := by
    have hderiv : fderiv ℝ (fun x => a • B x) p = a • B := (a • B).fderiv
    ext α
    simp [conormal, flux, derivCoord, vec, hderiv, ContinuousLinearMap.fderiv,
      Finset.mul_sum, mul_left_comm]

private abbrev AffineCoefficients (d m : ℕ) := Value m × (Point d →L[ℝ] Value m)

private def affineConstraints (bc : BoundaryCondition) (D : Set (Point d))
    (n : Point d → Point d) (H : Tensor d m) (p : Point d) :
    Submodule ℝ (AffineCoefficients d m) where
  carrier := {q | LipAffine bc D n H p q.1 q.2}
  zero_mem' := by
    intro hp
    cases bc
    · exact ⟨rfl, 0, by simp⟩
    · exact (affineConormal H (n p) p).map_zero
  add_mem' := by
    intro q q' hq hq' hp
    cases bc
    · obtain ⟨hc, b, hb⟩ := hq hp
      obtain ⟨hc', b', hb'⟩ := hq' hp
      refine ⟨by change q.1 + q'.1 = 0; rw [hc, hc', add_zero], b + b', ?_⟩
      intro x
      change q.2 x + q'.2 x = _
      rw [hb x, hb' x, smul_add]
    · change affineConormal H (n p) p (q.2 + q'.2) = 0
      have h : affineConormal H (n p) p q.2 = 0 := hq hp
      have h' : affineConormal H (n p) p q'.2 = 0 := hq' hp
      rw [map_add, h, h', add_zero]
  smul_mem' := by
    intro a q hq hp
    cases bc
    · obtain ⟨hc, b, hb⟩ := hq hp
      refine ⟨by change a • q.1 = 0; rw [hc, smul_zero], a • b, ?_⟩
      intro x
      change a • q.2 x = _
      rw [hb x, smul_comm]
    · change affineConormal H (n p) p (a • q.2) = 0
      have h : affineConormal H (n p) p q.2 = 0 := hq hp
      rw [map_smul, h, smul_zero]

private def affineToLp {S : Set (Point d)} (hS : MeasurableSet S) (p : Point d)
    {r : ℝ} (hball : S ⊆ ball p r) :
    AffineCoefficients d m →ₗ[ℝ] Lp (Value m) 2 (volume.restrict S) where
  toFun q := (affine_memLp hS p hball q.1 q.2).toLp (fun x => q.1 + q.2 (x - p))
  map_add' q q' := by
    rw [← MemLp.toLp_add]
    congr 1
    funext x
    change (q.1 + q'.1) + (q.2 (x - p) + q'.2 (x - p)) =
      (q.1 + q.2 (x - p)) + (q'.1 + q'.2 (x - p))
    abel
  map_smul' a q := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    congr 1
    funext x
    change a • q.1 + a • q.2 (x - p) = a • (q.1 + q.2 (x - p))
    rw [smul_add]

/-- A finite-dimensional subspace of cap L² contains a closest point. -/
private theorem nearest_in_submodule {μ : Measure (Point d)}
    (J : Submodule ℝ (Lp (Value m) 2 μ)) [FiniteDimensional ℝ J] (U : Lp (Value m) 2 μ) :
    ∃ w ∈ J, ∀ z ∈ J, ‖U - w‖ ≤ ‖U - z‖ := by
  have hJ : IsComplete (J : Set (Lp (Value m) 2 μ)) :=
    completeSpace_coe_iff_isComplete.mp (FiniteDimensional.complete ℝ J)
  obtain ⟨w, hw, heq⟩ := J.exists_norm_eq_iInf_of_complete_subspace hJ U
  refine ⟨w, hw, ?_⟩
  intro z hz
  rw [heq]
  have hbelow : BddBelow (range (fun w : J => ‖U - (w : Lp (Value m) 2 μ)‖)) :=
    ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩
  exact ciInf_le hbelow ⟨z, hz⟩

private theorem norm_sub_affineToLp {S : Set (Point d)} (hS : MeasurableSet S)
    (p : Point d) {r : ℝ} (hball : S ⊆ ball p r) {u : Field d m}
    (hu : MemLp u 2 (volume.restrict S)) (c : Value m) (B : Point d →L[ℝ] Value m) :
    ‖hu.toLp u - affineToLp hS p hball (c, B)‖ =
      normLp 2 (volume.restrict S) (fun x => u x - (c + B (x - p))) := by
  let h := affine_memLp hS p hball c B
  change ‖hu.toLp u - h.toLp (fun x => c + B (x - p))‖ = _
  rw [← MemLp.toLp_sub, Lp.norm_toLp, toReal_eLpNorm]
  simp [normLp, exponent, Pi.sub_def]

/-- Least-squares attainment for the affine fits in SLN L9875–9885. -/
public theorem LipLeastSquares.proof : LipLeastSquares.Stmt := by
  intro d m Ω D n hd hD bc H p r u _ hr hu
  let S := lipCap D p r
  let μ := volume.restrict S
  have hS : MeasurableSet S :=
    (DomainClassBasic.proof Ω D n hd hD).1.measurableSet.inter isOpen_ball.measurableSet
  have hSball : S ⊆ ball p r := inter_subset_right
  let A : AffineCoefficients d m →ₗ[ℝ] Lp (Value m) 2 μ := affineToLp hS p hSball
  let K := affineConstraints bc D n H p
  let J := K.map A
  let U : Lp (Value m) 2 μ := hu.toLp u
  obtain ⟨w, hw, hmin⟩ := nearest_in_submodule J U
  obtain ⟨⟨c, B⟩, hK, rfl⟩ := hw
  refine ⟨c, B, hK, ?_⟩
  intro t L ht
  have htJ : A (t, L) ∈ J := ⟨(t, L), ht, rfl⟩
  have hh := hmin (A (t, L)) htJ
  change ‖hu.toLp u - affineToLp hS p hSball (c, B)‖ ≤
    ‖hu.toLp u - affineToLp hS p hSball (t, L)‖ at hh
  rw [norm_sub_affineToLp, norm_sub_affineToLp] at hh
  exact mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hr.1.le _)

end BoundaryLayers
