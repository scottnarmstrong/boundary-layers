/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Spaces
import all BoundaryLayers.Proofs.Regularity.Cone.Derivatives
import BoundaryLayers.Proofs.Regularity.Series.RadialQuotient
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The quadratic remainder of a cone after its first-order part. -/

open Set Filter Metric Topology
open scoped ContDiff

namespace BoundaryLayers.SpacesNoKink

variable {D : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

private noncomputable def cutoff : ContDiffBump (0 : ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

private def annulus (D : ℕ) : Set (Point D) := {u | 1 / 2 < ‖u‖ ∧ ‖u‖ < 2}

private theorem open_annulus (D : ℕ) : IsOpen (annulus D) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private noncomputable def direction (u : Point D) : Point D := ‖u‖⁻¹ • u

private theorem direction_unit {u : Point D} (hu : u ≠ 0) : ‖direction u‖ = 1 := by
  rw [direction, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

private theorem direction_smooth (D : ℕ) :
    ContDiffOn ℝ ∞ (direction : Point D → Point D) {0}ᶜ :=
  ((Cone.norm_smooth (E := Point D)).inv (fun _ h => norm_ne_zero_iff.mpr (show _ ≠ 0 from h))).smul contDiffOn_id

private noncomputable def normalize (z : ℝ × Point D) : ℝ × Point D := (z.1, direction z.2)

private theorem normalize_smooth (D : ℕ) :
    ContDiffOn ℝ ∞ (normalize : ℝ × Point D → ℝ × Point D)
      {z | z.2 ≠ 0} :=
  contDiffOn_fst.prodMk ((direction_smooth D).comp contDiffOn_snd (fun _ h => h))

private theorem normalize_mem {z : ℝ × Point D} (hz : z ∈ polarDomain (Point D)) :
    normalize z ∈ polarDomain (Point D) := by
  have hz₀ : z.2 ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans hz.2.1)
  refine ⟨hz.1, ?_⟩
  change 1 / 2 < ‖direction z.2‖ ∧ ‖direction z.2‖ < 2
  rw [direction_unit hz₀]
  norm_num

private noncomputable def correctionProfile (z : ℝ × Point D) : Point D :=
  cutoff z.1 • direction z.2

private theorem correctionProfile_smooth (D : ℕ) :
    ContDiffOn ℝ ∞ (correctionProfile : ℝ × Point D → Point D) {z | z.2 ≠ 0} :=
  (cutoff.contDiff.comp contDiff_fst).contDiffOn.smul
    ((direction_smooth D).comp contDiffOn_snd (fun _ h => h))

private theorem grid_bound (D j : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ z : ℝ × Point D, z ∈ Ioo (0 : ℝ) 2 ×ˢ annulus D →
      ∀ m ≤ j, ‖iteratedFDeriv ℝ m normalize z‖ ≤ M ∧
        ‖iteratedFDeriv ℝ m correctionProfile z‖ ≤ M := by
  let S : Set (ℝ × Point D) := Icc (0 : ℝ) 2 ×ˢ
    (closedBall (0 : Point D) 2 ∩ {u | (1 / 2 : ℝ) ≤ ‖u‖})
  let U : Set (ℝ × Point D) := {z | z.2 ≠ 0}
  have hSU : S ⊆ U := by
    intro z hz
    exact norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hz.2.2)
  have hU : IsOpen U := isOpen_compl_singleton.preimage continuous_snd
  have hS : IsCompact S := isCompact_Icc.prod
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm))
  have hb {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ × Point D → W}
      (hf : ContDiffOn ℝ ∞ f U) (m : ℕ) :
      ∃ M, ∀ z ∈ S, ‖iteratedFDeriv ℝ m f z‖ ≤ M := by
    have hc := hf.continuousOn_iteratedFDerivWithin (m := m) (by simp) hU.uniqueDiffOn
    exact hS.exists_bound_of_continuousOn
      ((hc.congr fun z hz => (iteratedFDerivWithin_of_isOpen m hU hz).symm).mono hSU)
  choose M hM using fun m => hb (normalize_smooth D) m
  choose N hN using fun m => hb (correctionProfile_smooth D) m
  let T := 1 + ∑ m ∈ Finset.range (j + 1), (|M m| + |N m|)
  have hT : 1 ≤ T := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
  refine ⟨T, hT, fun z hz m hm => ?_⟩
  have hz' : z ∈ S := ⟨⟨hz.1.1.le, hz.1.2.le⟩,
    mem_closedBall_zero_iff.mpr hz.2.2.le, hz.2.1.le⟩
  have hmn := Finset.single_le_sum (s := Finset.range (j + 1))
    (f := fun m => |M m| + |N m|) (fun _ _ => by positivity)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  constructor
  · linarith [hM m z hz', le_abs_self (M m), abs_nonneg (N m)]
  · linarith [hN m z hz', le_abs_self (N m), abs_nonneg (M m)]

private theorem trace_of_derivative {B : ℝ × Point D → V} {a : Point D}
    (hd : DifferentiableAt ℝ (cone a B) a) {u : Point D} (hu : ‖u‖ = 1) :
    Tendsto (fun r : ℝ => B (r, u)) (𝓝[>] 0) (𝓝 (fderiv ℝ (cone a B) a u)) := by
  let l : ℝ →L[ℝ] Point D := (ContinuousLinearMap.id ℝ ℝ).smulRight u
  have hl : HasDerivAt (fun r : ℝ => a + r • u) u 0 := by
    simpa [l] using (l.hasFDerivAt (x := (0 : ℝ))).hasDerivAt.const_add a
  have hd' : HasFDerivAt (cone a B) (fderiv ℝ (cone a B) a) (a + (0 : ℝ) • u) := by
    simpa using hd.hasFDerivAt
  have he := hd'.comp_hasDerivAt 0 hl
  apply he.tendsto_slope_zero_right.congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  simp [cone, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le, hu, smul_smul,
    inv_mul_cancel₀ hr.ne']

private theorem trace_norm (hD : 1 ≤ D) {b : ℕ → ℝ} {B : ℝ × Point D → V} {a : Point D}
    (hB : ConeProfile b B) :
    ‖fderiv ℝ (cone a B) a‖ ≤ b 0 := by
  have hb := Cone.profile_nonneg_of_dim hD hB
  exact norm_fderiv_le_of_lip' ℝ (hb 0)
    (Eventually.of_forall fun x => by simpa [cone] using Cone.cone_norm_le a x hB)

private noncomputable def subtractTrace (A : Point D →L[ℝ] V)
    (B : ℝ × Point D → V) (z : ℝ × Point D) : V :=
  B (normalize z) - A (correctionProfile z)

private theorem subtractTrace_smooth {b : ℕ → ℝ} {B : ℝ × Point D → V}
    (hB : ConeProfile b B) (A : Point D →L[ℝ] V) :
    ContDiffOn ℝ ∞ (subtractTrace A B) (polarDomain (Point D)) := by
  have hne : polarDomain (Point D) ⊆ {z : ℝ × Point D | z.2 ≠ 0} := fun z hz =>
    norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans hz.2.1)
  exact (hB.1.comp ((normalize_smooth D).mono hne) (fun _ => normalize_mem)).sub
    (A.contDiff.contDiffOn.comp ((correctionProfile_smooth D).mono hne) (mapsTo_univ _ _))

private theorem subtractTrace_bounds (D j : ℕ) (hD : 1 ≤ D) :
    ∃ C > 0, ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
      (b : ℕ → ℝ) (B : ℝ × Point D → V) (A : Point D →L[ℝ] V),
      ConeProfile b B → ‖A‖ ≤ b 0 →
      ∀ z ∈ Ioo (0 : ℝ) 2 ×ˢ annulus D, ‖iteratedFDeriv ℝ j (subtractTrace A B) z‖ ≤
        C * ∑ m ∈ Finset.range (j + 1), b m := by
  obtain ⟨M, hM, hgrid⟩ := grid_bound D j
  refine ⟨j.factorial * M ^ j + M, by positivity, ?_⟩
  intro V _ _ b B A hB hA z hz
  let s := Ioo (0 : ℝ) 2 ×ˢ annulus D
  let t := polarDomain (Point D)
  have hs : IsOpen s := isOpen_Ioo.prod (open_annulus D)
  have ht : IsOpen t := Cone.isOpen_polarDomain
  have hst : s ⊆ t := fun _ hz => ⟨hz.1.1, hz.2⟩
  have hsU : s ⊆ {z : ℝ × Point D | z.2 ≠ 0} := fun z hz =>
    norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans hz.2.1)
  have hnorm : ContDiffOn ℝ ∞ (normalize : ℝ × Point D → ℝ × Point D) s :=
    (normalize_smooth D).mono hsU
  have hmap : MapsTo normalize s t := fun _ hz => normalize_mem (hst hz)
  have hb := Cone.profile_nonneg_of_dim hD hB
  let S := ∑ m ∈ Finset.range (j + 1), b m
  have hcomp : ‖iteratedFDeriv ℝ j (B ∘ normalize) z‖ ≤ j.factorial * S * M ^ j := by
    rw [← iteratedFDerivWithin_of_isOpen j hs hz]
    apply norm_iteratedFDerivWithin_comp_le hB.1 hnorm (by simp)
      ht.uniqueDiffOn hs.uniqueDiffOn hmap hz
    · intro m hm
      rw [iteratedFDerivWithin_of_isOpen m ht (hmap hz)]
      exact (hB.2.1 m _ (hmap hz)).trans (Cone.sum_bound hb hm)
    · intro m hm hj
      rw [iteratedFDerivWithin_of_isOpen m hs hz]
      exact (hgrid z hz m hj).1.trans (by simpa using pow_le_pow_right₀ hM hm)
  have hd : ContDiffAt ℝ ∞ correctionProfile z :=
    ((correctionProfile_smooth D).mono hsU).contDiffAt (hs.mem_nhds hz)
  have hcorr : ‖iteratedFDeriv ℝ j (A ∘ correctionProfile) z‖ ≤ b 0 * M :=
    (A.norm_iteratedFDeriv_comp_left hd (by simp)).trans
      (mul_le_mul hA (hgrid z hz j le_rfl).2 (norm_nonneg _) (hb 0))
  have hcompDiff := (hB.1.comp hnorm hmap).contDiffAt (hs.mem_nhds hz)
  change ‖iteratedFDeriv ℝ j (fun z => (B ∘ normalize) z - (A ∘ correctionProfile) z) z‖ ≤ _
  rw [fun_iteratedFDeriv_sub_apply (hcompDiff.of_le (by simp))
    ((A.contDiff.contDiffAt.comp z hd).of_le (by simp))]
  calc
    _ ≤ _ + _ := norm_sub_le _ _
    _ ≤ j.factorial * S * M ^ j + S * M :=
      add_le_add hcomp (hcorr.trans (mul_le_mul_of_nonneg_right (Cone.sum_bound hb (Nat.zero_le j)) (by positivity)))
    _ = _ := by ring

private theorem cutoff_zero {r : ℝ} (hr : 1 / 4 ≤ r) : cutoff r = 0 :=
  cutoff.zero_of_le_dist (by rw [dist_zero_right, Real.norm_of_nonneg (by linarith)]; exact hr)

private theorem cutoff_eventually_one : cutoff =ᶠ[𝓝 (0 : ℝ)] fun _ => 1 := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 8)] with r hr
  exact cutoff.one_of_mem_closedBall (Metric.ball_subset_closedBall hr)

private noncomputable def quadraticProfile (A : Point D →L[ℝ] V)
    (B : ℝ × Point D → V) (z : ℝ × Point D) : V :=
  z.1⁻¹ • subtractTrace A B z

private theorem quadraticProfile_zero {b : ℕ → ℝ} {B : ℝ × Point D → V} (hB : ConeProfile b B)
    (A : Point D →L[ℝ] V) (z : ℝ × Point D) (hz : z ∈ polarDomain (Point D)) (hr : 1 ≤ z.1) :
    quadraticProfile A B z = 0 := by
  have hBz := hB.2.2 _ (normalize_mem hz) hr
  have hχ := cutoff_zero (by linarith : 1 / 4 ≤ z.1)
  simp [quadraticProfile, subtractTrace, correctionProfile, hBz, hχ]

private theorem quadraticProfile_smooth {b : ℕ → ℝ} {B : ℝ × Point D → V} (hB : ConeProfile b B)
    (A : Point D →L[ℝ] V) : ContDiffOn ℝ ∞ (quadraticProfile A B) (polarDomain (Point D)) :=
  (contDiffOn_fst.inv (fun _ h => (mem_Ioi.mp h.1).ne')).smul (subtractTrace_smooth hB A)

private theorem subtractTrace_limit {B : ℝ × Point D → V} {a : Point D}
    (hd : DifferentiableAt ℝ (cone a B) a) {u : Point D} (hu : u ∈ annulus D) :
    Tendsto (fun r : ℝ => subtractTrace (fderiv ℝ (cone a B) a) B (r, u)) (𝓝[>] 0) (𝓝 0) := by
  have hu₀ : u ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans hu.1)
  let A := fderiv ℝ (cone a B) a
  have htrace := trace_of_derivative hd (direction_unit hu₀)
  have hlim := htrace.sub (tendsto_const_nhds (x := A (direction u)))
  rw [sub_self] at hlim
  refine hlim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds cutoff_eventually_one] with r hr
  simp [subtractTrace, normalize, correctionProfile, hr, A]

/-- A differentiable cone has a profile for its quadratic remainder with one more derivative of the data. -/
private theorem quadratic_profile_bounds (D : ℕ) (hD : 1 ≤ D) :
    ∃ C : ℕ → ℝ, (∀ j, 0 < C j) ∧
      ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
        (a : Point D) (b : ℕ → ℝ) (B : ℝ × Point D → V),
        ConeProfile b B → DifferentiableAt ℝ (cone a B) a →
        ConeProfile (fun j => C j * ∑ m ∈ Finset.range (j + 2), b m)
          (quadraticProfile (fderiv ℝ (cone a B) a) B) := by
  choose C hC hbound using fun j => subtractTrace_bounds D j hD
  refine ⟨fun j => C (j + 1), fun j => hC (j + 1), ?_⟩
  intro V _ _ _ a b B hB hd
  let A := fderiv ℝ (cone a B) a
  refine ⟨quadraticProfile_smooth hB A, ?_, quadraticProfile_zero hB A⟩
  intro j z hz
  by_cases hr : z.1 < 2
  · let U := Ioo (0 : ℝ) 2 ×ˢ annulus D
    have hu : U ⊆ polarDomain (Point D) := fun _ h => ⟨h.1.1, h.2⟩
    have hder (m : ℕ) (x : ℝ × Point D) (hx : x ∈ U) :
        ‖iteratedFDeriv ℝ m (subtractTrace A B) x‖ ≤
          C m * ∑ i ∈ Finset.range (m + 1), b i :=
      hbound m V b B A hB (trace_norm hD hB) x hx
    have hh := Series.radial_quotient_bound (open_annulus D)
      ((subtractTrace_smooth hB A).mono hu) hder (fun u hu => subtractTrace_limit hd hu)
      j z (show z ∈ U from ⟨⟨hz.1, hr⟩, hz.2⟩)
    change ‖iteratedFDeriv ℝ j (fun w => w.1⁻¹ • subtractTrace A B w) z‖ ≤
      C (j + 1) * ∑ m ∈ Finset.range (j + 1 + 1), b m
    simpa only [sub_zero] using hh
  · have hopen : IsOpen ((polarDomain (Point D)) ∩ {z | 1 < z.1}) :=
      Cone.isOpen_polarDomain.inter (isOpen_lt continuous_const continuous_fst)
    have hm : z ∈ (polarDomain (Point D)) ∩ {z | 1 < z.1} := ⟨hz,
      show 1 < z.1 from (by norm_num : (1 : ℝ) < 2).trans_le (le_of_not_gt hr)⟩
    have he : quadraticProfile A B =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds hm] with x hx
      exact quadraticProfile_zero hB A x hx.1 hx.2.le
    rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
    simp only [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    exact mul_nonneg (hC (j + 1)).le (Finset.sum_nonneg fun m _ => Cone.profile_nonneg_of_dim hD hB m)

noncomputable def smoothTrace (a : Point D) (A : Point D →L[ℝ] V) (x : Point D) : V :=
  cutoff ‖x - a‖ • A (x - a)

noncomputable def quadraticRemainder (a : Point D) (B : ℝ × Point D → V) (x : Point D) : V :=
  cone a B x - smoothTrace a (fderiv ℝ (cone a B) a) x

private theorem norm_direction {u : Point D} (hu : u ≠ 0) :
    ‖u‖ • direction u = u := by
  rw [direction, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu), one_smul]

private theorem remainder_eq (a : Point D) (B : ℝ × Point D → V) (x : Point D) :
    quadraticRemainder a B x =
      ‖x - a‖ • cone a (quadraticProfile (fderiv ℝ (cone a B) a) B) x := by
  by_cases hx : x = a
  · simp [hx, quadraticRemainder, smoothTrace, cone]
  let u := x - a
  let r := ‖u‖
  have hu : u ≠ 0 := sub_ne_zero.mpr hx
  have hr : r ≠ 0 := norm_ne_zero_iff.mpr hu
  have hn : ‖direction u‖ = 1 := direction_unit hu
  let A := fderiv ℝ (cone a B) a
  have he : r • A (direction u) = A u := by rw [← map_smul, norm_direction hu]
  change r • B (r, direction u) - cutoff r • A u =
    r • r • quadraticProfile A B (r, direction u)
  have hdd : direction (direction u) = direction u := by
    change ‖direction u‖⁻¹ • direction u = direction u
    rw [hn, inv_one, one_smul]
  simp only [quadraticProfile, subtractTrace, normalize, correctionProfile, hdd]
  rw [smul_smul r r⁻¹, mul_inv_cancel₀ hr, one_smul,
    smul_sub, map_smul, smul_comm r (cutoff r), he]

theorem smoothTrace_smooth (a : Point D) (A : Point D →L[ℝ] V) :
    ContDiff ℝ ∞ (smoothTrace a A) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hsub : ContDiff ℝ ∞ (fun x : Point D => x - a) := contDiff_id.sub contDiff_const
  have hχ : ContDiffAt ℝ ∞ (fun x : Point D => cutoff ‖x - a‖) x := by
    by_cases hx : x = a
    · subst x
      have hcont : Continuous (fun x : Point D => ‖x - a‖) := by fun_prop
      have hlim : Tendsto (fun x : Point D => ‖x - a‖) (𝓝 a) (𝓝 0) := by
        simpa only [sub_self, norm_zero] using (hcont.continuousAt (x := a)).tendsto
      exact contDiffAt_const.congr_of_eventuallyEq
        (cutoff_eventually_one.comp_tendsto hlim)
    · exact cutoff.contDiff.contDiffAt.comp x
        ((contDiffAt_norm ℝ (sub_ne_zero.mpr hx)).comp x hsub.contDiffAt)
  exact hχ.smul (A.contDiff.contDiffAt.comp x hsub.contDiffAt)

theorem smoothTrace_support (a : Point D) (A : Point D →L[ℝ] V)
    (x : Point D) (hx : 1 / 4 ≤ ‖x - a‖) : smoothTrace a A x = 0 := by
  simp [smoothTrace, cutoff_zero hx]

private theorem smoothTrace_bounds (D j : ℕ) :
    ∃ M > 0, ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
      (a : Point D) (A : Point D →L[ℝ] V) (x : Point D),
      ‖iteratedFDeriv ℝ j (smoothTrace a A) x‖ ≤ M * ‖A‖ := by
  let f := smoothTrace (0 : Point D) (ContinuousLinearMap.id ℝ (Point D))
  have hf := smoothTrace_smooth (0 : Point D) (ContinuousLinearMap.id ℝ (Point D))
  have hs : HasCompactSupport f := by
    apply (isCompact_closedBall (0 : Point D) (1 / 4)).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    by_contra h
    exact hx (smoothTrace_support 0 _ x (le_of_lt (by simpa [mem_closedBall, dist_eq_norm] using h)))
  obtain ⟨M, hM⟩ := (hs.iteratedFDeriv (𝕜 := ℝ) j).exists_bound_of_continuous
    (hf.continuous_iteratedFDeriv (by simp))
  refine ⟨1 + |M|, by positivity, ?_⟩
  intro V _ _ a A x
  have he : smoothTrace a A = fun x => (A ∘ f) (x - a) := by
    funext x
    simp [smoothTrace, f]
  rw [he, iteratedFDeriv_comp_sub]
  calc
    _ ≤ ‖A‖ * ‖iteratedFDeriv ℝ j f (x - a)‖ := A.norm_iteratedFDeriv_comp_left hf.contDiffAt (by simp)
    _ ≤ ‖A‖ * (1 + |M|) := mul_le_mul_of_nonneg_left ((hM _).trans (by linarith [le_abs_self M])) (norm_nonneg _)
    _ = _ := mul_comm _ _

private theorem norm_derivative_bound (D j : ℕ) :
    ∃ C > 0, ∀ x : Point D, x ≠ 0 → ‖iteratedFDeriv ℝ j norm x‖ ≤ C * ‖x‖ ^ (1 - (j : ℤ)) := by
  obtain ⟨M, hM, hb⟩ := Cone.unit_bounds D j
  refine ⟨M, zero_lt_one.trans_le hM, ?_⟩
  intro x hx
  let r := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  let L : Point D →L[ℝ] Point D := r⁻¹ • ContinuousLinearMap.id ℝ (Point D)
  have hL : ‖L‖ ≤ r⁻¹ := by
    rw [show L = r⁻¹ • ContinuousLinearMap.id ℝ (Point D) from rfl, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hr.le) ContinuousLinearMap.norm_id_le
  have hLx : L x ≠ 0 := smul_ne_zero (inv_ne_zero hr.ne') hx
  have hunit : ‖L x‖ = 1 := direction_unit hx
  have hcomp : ContDiffAt ℝ ∞ (norm ∘ L) x :=
    (contDiffAt_norm ℝ hLx).comp x L.contDiff.contDiffAt
  have he : (norm : Point D → ℝ) = fun y => r • (norm ∘ L) y := by
    funext y
    change ‖y‖ = r * ‖r⁻¹ • y‖
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  have hdx := Cone.norm_comp_linear (V := ℝ) L Cone.isOpen_punctured Cone.norm_smooth hLx j
  have hinner : ‖iteratedFDeriv ℝ j (norm : Point D → ℝ) (L x)‖ ≤ M :=
    (Cone.norm_deriv_le j hLx).trans (hb (L x) hunit j le_rfl)
  calc
    ‖iteratedFDeriv ℝ j norm x‖ = r * ‖iteratedFDeriv ℝ j (norm ∘ L) x‖ := by
      conv_lhs => rw [he]
      rw [iteratedFDeriv_const_smul_apply' (hcomp.of_le (by simp)), norm_smul, Real.norm_of_nonneg hr.le]
    _ ≤ r * (‖iteratedFDeriv ℝ j norm (L x)‖ * ‖L‖ ^ j) :=
      mul_le_mul_of_nonneg_left hdx hr.le
    _ ≤ r * (M * (r⁻¹) ^ j) := by gcongr
    _ = _ := by
      rw [zpow_sub₀ hr.ne', zpow_one, zpow_natCast, inv_pow, div_eq_mul_inv]
      ring

theorem remainder_zero_center (a : Point D) (B : ℝ × Point D → V) :
    quadraticRemainder a B a = 0 := by
  simp [quadraticRemainder, smoothTrace, cone]

theorem remainder_zero_outside {b : ℕ → ℝ} {B : ℝ × Point D → V} (hB : ConeProfile b B)
    (a x : Point D) (hx : 1 ≤ ‖x - a‖) : quadraticRemainder a B x = 0 := by
  have hp := Cone.polar_mem (E := Point D) one_pos
    (norm_pos_iff.mp (one_pos.trans_le hx))
  have hz := hB.2.2 _ hp (by simpa [Cone.polar] using hx)
  simp only [Cone.polar, one_mul] at hz
  simp [quadraticRemainder, cone, hz, smoothTrace_support _ _ _ (by linarith : 1 / 4 ≤ ‖x - a‖)]

theorem remainder_smooth (a : Point D) {b : ℕ → ℝ} {B : ℝ × Point D → V}
    (hB : ConeProfile b B) : ContDiffOn ℝ ∞ (quadraticRemainder a B) {a}ᶜ :=
  (Cone.cone_smooth a hB).sub (smoothTrace_smooth a _).contDiffOn

theorem trace_and_remainder_bounds (D : ℕ) (hD : 1 ≤ D) :
    ∃ M : ℕ → ℝ, (∀ j, 0 < M j) ∧
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (a : Point D) (b : ℕ → ℝ) (B : ℝ × Point D → V), ConeProfile b B →
      DifferentiableAt ℝ (cone a B) a →
      ∀ j, (∀ x, ‖iteratedFDeriv ℝ j (smoothTrace a (fderiv ℝ (cone a B) a)) x‖ ≤ M j * b 0) ∧
        ∀ x ≠ a, ‖iteratedFDeriv ℝ j (quadraticRemainder a B) x‖ ≤
          M j * (∑ m ∈ Finset.range (j + 2), b m) * ‖x - a‖ ^ (2 - (j : ℤ)) := by
  obtain ⟨C, hC, hQ⟩ := quadratic_profile_bounds D hD
  choose N hN hn using fun j => norm_derivative_bound D j
  choose P hP hp using fun j => Cone.derivative_bound D j
  choose T hT ht using fun j => smoothTrace_bounds D j
  let K j := P j * ∑ i ∈ Finset.range (j + 1), C i
  have hK j : 0 ≤ K j := mul_nonneg (hP j).le (Finset.sum_nonneg fun i _ => (hC i).le)
  let S j := ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * N i * K (j - i)
  have hS j : 0 ≤ S j := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hN i).le) (hK _)
  let M j := T j + S j
  refine ⟨M, fun j => add_pos_of_pos_of_nonneg (hT j) (hS j), ?_⟩
  intro V _ _ _ a b B hB hd j
  let A := fderiv ℝ (cone a B) a
  have hb := Cone.profile_nonneg_of_dim hD hB
  refine ⟨fun x => (ht j V a A x).trans ?_, ?_⟩
  · exact mul_le_mul ((le_add_of_nonneg_right (hS j)) : T j ≤ M j)
      (trace_norm hD hB) (norm_nonneg _) (add_nonneg (hT j).le (hS j))
  intro x hx
  let Q := quadraticProfile A B
  let r := ‖x - a‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  let q i := C i * ∑ m ∈ Finset.range (i + 2), b m
  have hQ' : ConeProfile q Q := hQ V a b B hB hd
  let U := ({a}ᶜ : Set (Point D))
  have hU : IsOpen U := isOpen_compl_singleton
  have hnorm : ContDiffOn ℝ ∞ (fun y : Point D => ‖y - a‖) U :=
    Cone.norm_smooth.comp (contDiffOn_id.sub contDiffOn_const) (fun y hy => sub_ne_zero.mpr hy)
  have hcone := Cone.cone_smooth a hQ'
  have hN' (i : ℕ) :
      ‖iteratedFDerivWithin ℝ i (fun y : Point D => ‖y - a‖) U x‖ ≤
        N i * r ^ (1 - (i : ℤ)) := by
    rw [iteratedFDerivWithin_of_isOpen i hU hx, iteratedFDeriv_comp_sub]
    exact hn i _ (sub_ne_zero.mpr hx)
  let W := ∑ m ∈ Finset.range (j + 2), b m
  have hW : 0 ≤ W := Finset.sum_nonneg fun m _ => hb m
  have hP' (i : ℕ) (hi : i ≤ j) :
      ‖iteratedFDerivWithin ℝ i (cone a Q) U x‖ ≤ K i * W * r ^ (1 - (i : ℤ)) := by
    rw [iteratedFDerivWithin_of_isOpen i hU hx]
    apply (hp i V a q Q hQ' x hx).trans
    apply mul_le_mul_of_nonneg_right _ (zpow_nonneg hr.le _)
    dsimp [K]
    rw [mul_assoc, Finset.sum_mul]
    apply mul_le_mul_of_nonneg_left _ (hP i).le
    apply Finset.sum_le_sum
    intro m hm
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by
        have hm' := Finset.mem_range.mp hm
        omega)) (fun i _ _ => hb i)) (hC m).le
  rw [show quadraticRemainder a B = fun y => ‖y - a‖ • cone a Q y from funext (remainder_eq a B),
    ← iteratedFDerivWithin_of_isOpen j hU hx]
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
        ‖iteratedFDerivWithin ℝ i (fun y : Point D => ‖y - a‖) U x‖ *
        ‖iteratedFDerivWithin ℝ (j - i) (cone a Q) U x‖ :=
      norm_iteratedFDerivWithin_smul_le hnorm hcone hU.uniqueDiffOn hx (by simp)
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
        (N i * r ^ (1 - (i : ℤ))) * (K (j - i) * W * r ^ (1 - ((j - i : ℕ) : ℤ))) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hN' i) (Nat.cast_nonneg _))
        (hP' _ (Nat.sub_le _ _)) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hN i).le (zpow_nonneg hr.le _)))
    _ = S j * W * r ^ (2 - (j : ℤ)) := by
      dsimp [S]
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have he : (1 : ℤ) - i + (1 - ((j - i : ℕ) : ℤ)) = 2 - j := by
        rw [Nat.cast_sub hij]
        ring
      rw [← he, zpow_add₀ hr.ne']
      ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (hT j).le) hW) (zpow_nonneg hr.le _)

theorem remainder_hasFDerivAt_center {a : Point D} {B : ℝ × Point D → V}
    (hd : DifferentiableAt ℝ (cone a B) a) :
    HasFDerivAt (quadraticRemainder a B) (0 : Point D →L[ℝ] V) a := by
  let A := fderiv ℝ (cone a B) a
  have hcont : Continuous (fun x : Point D => ‖x - a‖) := by fun_prop
  have hlim : Tendsto (fun x : Point D => ‖x - a‖) (𝓝 a) (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hcont.continuousAt (x := a)).tendsto
  have he : smoothTrace a A =ᶠ[𝓝 a] fun x => A (x - a) := by
    filter_upwards [cutoff_eventually_one.comp_tendsto hlim] with x hx
    change cutoff ‖x - a‖ = 1 at hx
    simp [smoothTrace, hx]
  have hA : HasFDerivAt (fun x => A (x - a)) A a :=
    A.hasFDerivAt.comp a ((hasFDerivAt_id a).sub_const a)
  have hR := hd.hasFDerivAt.sub (hA.congr_of_eventuallyEq he)
  change HasFDerivAt (quadraticRemainder a B) (A - A) a at hR
  rwa [sub_self] at hR

noncomputable def traceCenter {D : ℕ} (hD : 1 ≤ D) (a : Point D) : Point D :=
  a + (1 / 2 : ℝ) • basis ⟨0, hD⟩

private theorem traceCenter_dist (hD : 1 ≤ D) (a : Point D) :
    ‖traceCenter hD a - a‖ = 1 / 2 := by
  simp [traceCenter, norm_smul, basis]

theorem trace_center_zero (hD : 1 ≤ D) (a : Point D) (A : Point D →L[ℝ] V) :
    smoothTrace a A (traceCenter hD a) = 0 := by
  apply smoothTrace_support
  rw [traceCenter_dist]
  norm_num

theorem trace_zero_outside (hD : 1 ≤ D) (a : Point D) (A : Point D →L[ℝ] V)
    (x : Point D) (hx : 1 ≤ ‖x - traceCenter hD a‖) : smoothTrace a A x = 0 := by
  apply smoothTrace_support
  have h := norm_sub_le (x - a) (traceCenter hD a - a)
  rw [sub_sub_sub_cancel_right, traceCenter_dist] at h
  linarith

theorem trace_power_bound (hD : 1 ≤ D) (a : Point D) (A : Point D →L[ℝ] V)
    (j : ℕ) {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ x, ‖iteratedFDeriv ℝ j (smoothTrace a A) x‖ ≤ M)
    (x : Point D) :
    ‖iteratedFDeriv ℝ j (smoothTrace a A) x‖ ≤
      (16 * M) * ‖x - traceCenter hD a‖ ^ (2 - (j : ℤ)) := by
  rcases le_or_gt ‖x - a‖ (1 / 4) with hx | hx
  · have hlo := norm_sub_le (x - a) (x - traceCenter hD a)
    rw [sub_sub_sub_cancel_left, traceCenter_dist] at hlo
    have hhi := norm_sub_le (x - a) (traceCenter hD a - a)
    rw [sub_sub_sub_cancel_right, traceCenter_dist] at hhi
    let r := ‖x - traceCenter hD a‖
    have hr : 0 < r := by dsimp [r]; linarith
    have hrlo : 1 / 4 ≤ r := by dsimp [r]; linarith
    have hrhi : r ≤ 1 := by dsimp [r]; linarith
    have hpower : (1 / 16 : ℝ) ≤ r ^ (2 - (j : ℤ)) := by
      rw [zpow_sub₀ hr.ne', zpow_natCast, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]
      refine le_trans ?_ (le_div_self (by positivity) (pow_pos hr _) (pow_le_one₀ hr.le hrhi))
      nlinarith [sq_nonneg (r - 1 / 4)]
    calc
      _ ≤ M := hbd x
      _ = (16 * M) * (1 / 16) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpower (by positivity)
  · have hopen : IsOpen {y : Point D | (1 / 4 : ℝ) < ‖y - a‖} :=
      isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
    have he : smoothTrace a A =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact smoothTrace_support a A y (le_of_lt hy)
    rw [(he.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    positivity

end BoundaryLayers.SpacesNoKink
