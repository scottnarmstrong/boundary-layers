/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lift.Energy
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries

open Set Filter Metric
open scoped ContDiff Topology
noncomputable section

namespace BoundaryLayers

universe u

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def rightHalf (E : Type*) : Set (E × ℝ) := univ ×ˢ Ici 0

private theorem half_unique : UniqueDiffOn ℝ (rightHalf E) :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)

omit [NormedSpace ℝ E] in
private theorem half_closure_interior : closure (interior (rightHalf E)) = rightHalf E := by
  rw [rightHalf, interior_prod_eq, closure_prod_eq, interior_univ, closure_univ,
    interior_Ici, closure_Ioi]

private def depthWithin (f : E × ℝ → F) : E × ℝ → F :=
  fun z => fderivWithin ℝ f (rightHalf E) z (0, 1)

private theorem smoothDepthWithin {f : E × ℝ → F}
    (hf : ContDiffOn ℝ ∞ f (rightHalf E)) :
    ContDiffOn ℝ ∞ (depthWithin f) (rightHalf E) :=
  (hf.fderivWithin half_unique (by simp)).clm_apply contDiffOn_const

private theorem face_tangent_zero {f : E × ℝ → F}
    (hf : DifferentiableOn ℝ f (rightHalf E)) (hzero : ∀ x, f (x, 0) = 0)
    (x v : E) :
    fderivWithin ℝ f (rightHalf E) (x, 0) (v, 0) = 0 := by
  let L : E →L[ℝ] E × ℝ := (ContinuousLinearMap.id ℝ E).prod 0
  have hm : MapsTo L univ (rightHalf E) := fun y _ => by simp [L, rightHalf]
  have hx : (x, (0 : ℝ)) ∈ rightHalf E := by simp [rightHalf]
  have h := (hf _ hx).hasFDerivWithinAt.comp x L.hasFDerivAt.hasFDerivWithinAt hm
  rw [hasFDerivWithinAt_univ] at h
  have hconst : f ∘ L = fun _ => 0 := funext hzero
  rw [hconst] at h
  have he := h.fderiv
  simpa [L] using (DFunLike.congr_fun he v).symm

private theorem face_deriv_zero {f : E × ℝ → F}
    (hf : DifferentiableOn ℝ f (rightHalf E)) (hzero : ∀ x, f (x, 0) = 0)
    (hnormal : ∀ x, depthWithin f (x, 0) = 0) (x : E) :
    fderivWithin ℝ f (rightHalf E) (x, 0) = 0 := by
  apply ContinuousLinearMap.ext
  rintro ⟨v, t⟩
  have he : (v, t) = (v, 0) + t • ((0 : E), (1 : ℝ)) := by simp
  rw [zero_apply, he, map_add, map_smul,
    face_tangent_zero hf hzero, show fderivWithin ℝ f (rightHalf E) (x, 0) (0, 1) = 0 from hnormal x, smul_zero, add_zero]

private theorem depthWithin_fderivWithin {f : E × ℝ → F}
    (hf : ContDiffOn ℝ ∞ f (rightHalf E)) :
    EqOn (depthWithin (fderivWithin ℝ f (rightHalf E)))
      (fderivWithin ℝ (depthWithin f) (rightHalf E)) (rightHalf E) := by
  intro z hz
  apply ContinuousLinearMap.ext
  intro v
  have hd := (hf.fderivWithin half_unique (m := ∞) (by simp)).differentiableOn (by simp) z hz
  change fderivWithin ℝ (fderivWithin ℝ f (rightHalf E)) (rightHalf E) z (0, 1) v =
    fderivWithin ℝ (fun y => fderivWithin ℝ f (rightHalf E) y (0, 1)) (rightHalf E) z v
  rw [fderivWithin_clm_apply (half_unique z hz) hd (differentiableWithinAt_const (0, 1))]
  have hc : z ∈ closure (interior (rightHalf E)) := by rwa [half_closure_interior]
  have hsym := (hf z hz).isSymmSndFDerivWithinAt (by simp) half_unique hc hz (0, 1) v
  simpa only [show (fun _ : E × ℝ => ((0, 1) : E × ℝ)) = Function.const _ (0, 1) from rfl,
    fderivWithin_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
    using (show _ = _ from hsym)

private def zeroGlue (f : E × ℝ → F) : E × ℝ → F :=
  fun z => if 0 ≤ z.2 then f z else 0

private theorem zeroGlue_derivative {f : E × ℝ → F}
    (hf : DifferentiableOn ℝ f (rightHalf E)) (hzero : ∀ x, f (x, 0) = 0)
    (hnormal : ∀ x, depthWithin f (x, 0) = 0) (z : E × ℝ) :
    HasFDerivAt (zeroGlue f) (zeroGlue (fderivWithin ℝ f (rightHalf E)) z) z := by
  rcases lt_trichotomy z.2 0 with hn | hz | hp
  · have he : zeroGlue f =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hn] with y hy
      exact ite_eq_right (not_le_of_gt hy)
    simpa only [zeroGlue, ite_eq_right (not_le_of_gt hn)] using
      (hasFDerivAt_const (0 : F) z).congr_of_eventuallyEq he
  · let s : Set (E × ℝ) := {y | y.2 ≤ 0}
    have hz' : z ∈ rightHalf E := by simp [rightHalf, hz]
    have hD : fderivWithin ℝ f (rightHalf E) z = 0 := by
      have he : (z.1, 0) = z := Prod.ext rfl hz.symm
      rw [← he]
      exact face_deriv_zero hf hzero hnormal z.1
    have hpos : HasFDerivWithinAt (𝕜 := ℝ) (zeroGlue f) 0 (rightHalf E) z :=
      ((hf z hz').hasFDerivWithinAt.congr_fderiv hD).congr' (fun y hy => ite_eq_left hy.2) hz'
    have hneg : HasFDerivWithinAt (𝕜 := ℝ) (zeroGlue f) 0 s z := by
      apply (hasFDerivWithinAt_const (𝕜 := ℝ) (0 : F) z s).congr'
      · intro y hy
        by_cases h : 0 ≤ y.2
        · have hy' : y.2 = 0 := le_antisymm hy h
          have he : (y.1, 0) = y := Prod.ext rfl hy'.symm
          rw [zeroGlue, ite_eq_left h, ← he]
          exact hzero y.1
        · exact ite_eq_right h
      · exact le_of_eq hz
    have hu : rightHalf E ∪ s = univ := by
      ext y
      simp only [mem_union, rightHalf, mem_prod, mem_univ, true_and, mem_Ici, s,
        mem_ofPred_eq, iff_true]
      exact le_total 0 y.2
    rw [zeroGlue, ite_eq_left (show 0 ≤ z.2 from hz'.2), hD, ← hasFDerivWithinAt_univ, ← hu]
    exact hpos.union hneg
  · have hm : rightHalf E ∈ 𝓝 z :=
      mem_of_superset ((isOpen_lt continuous_const continuous_snd).mem_nhds hp)
        (fun _ hy => ⟨mem_univ _, le_of_lt hy⟩)
    have hz' : z ∈ rightHalf E := ⟨mem_univ _, hp.le⟩
    have hh : HasFDerivWithinAt (zeroGlue f)
        (fderivWithin ℝ f (rightHalf E) z) (rightHalf E) z :=
      (hf z hz').hasFDerivWithinAt.congr' (fun _ hy => ite_eq_left hy.2) hz'
    simpa only [zeroGlue, ite_eq_left hp.le] using hh.hasFDerivAt hm

private theorem zeroGlue_smooth {f : ℕ → E × ℝ → F}
    (hf : ∀ j, ContDiffOn ℝ ∞ (f j) (rightHalf E))
    (hz : ∀ j x, f j (x, 0) = 0)
    (hd : ∀ j, EqOn (f (j + 1)) (depthWithin (f j)) (rightHalf E)) :
    ContDiff ℝ ∞ (zeroGlue (f 0)) := by
  have h : ∀ n : ℕ, ∀ {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
      (g : ℕ → E × ℝ → G),
      (∀ j, ContDiffOn ℝ ∞ (g j) (rightHalf E)) →
      (∀ j x, g j (x, 0) = 0) →
      (∀ j, EqOn (g (j + 1)) (depthWithin (g j)) (rightHalf E)) →
      ContDiff ℝ n (zeroGlue (g 0)) := by
    intro n
    induction n with
    | zero =>
        intro G _ _ g hg hgz hgd
        have hh := fun z => zeroGlue_derivative ((hg 0).differentiableOn (by simp))
          (hgz 0) (fun x => (hgd 0 (show (x, (0 : ℝ)) ∈ rightHalf E by simp [rightHalf])).symm.trans
            (hgz 1 x)) z
        exact contDiff_zero.2 (continuous_iff_continuousAt.mpr fun z => (hh z).continuousAt)
    | succ n ih =>
        intro G _ _ g hg hgz hgd
        have hnormal (j : ℕ) (x : E) : depthWithin (g j) (x, 0) = 0 :=
          (hgd j (by simp [rightHalf])).symm.trans (hgz (j + 1) x)
        have hh := fun z => zeroGlue_derivative ((hg 0).differentiableOn (by simp))
          (hgz 0) (hnormal 0) z
        have hh' : fderiv ℝ (zeroGlue (g 0)) =
            zeroGlue (fderivWithin ℝ (g 0) (rightHalf E)) := funext fun z => (hh z).fderiv
        push_cast
        refine contDiff_succ_iff_fderiv.2
          ⟨fun z => (hh z).differentiableAt, by simp, hh' ▸ ?_⟩
        apply ih (fun j => fderivWithin ℝ (g j) (rightHalf E))
        · exact fun j => (hg j).fderivWithin half_unique (by simp)
        · exact fun j => face_deriv_zero ((hg j).differentiableOn (by simp)) (hgz j) (hnormal j)
        · intro j z hz'
          rw [fderivWithin_congr' (hgd j) hz']
          exact (depthWithin_fderivWithin (hg j) hz').symm
  exact contDiff_iff_forall_nat_le.2 fun n _ => h n f hf hz hd


private def depthScale (δ : ℝ) : (E × ℝ) →L[ℝ] (E × ℝ) :=
  (ContinuousLinearMap.fst ℝ E ℝ).prod (δ⁻¹ • ContinuousLinearMap.snd ℝ E ℝ)

private theorem norm_depthScale {δ : ℝ} (hδ : 0 < δ) (hle : δ ≤ 1) :
    ‖depthScale (E := E) δ‖ ≤ δ⁻¹ := by
  have h : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).2 hle
  refine (depthScale (E := E) δ).opNorm_le_bound (inv_nonneg.mpr hδ.le) (fun z => ?_)
  have hz : depthScale δ z = (z.1, δ⁻¹ * z.2) := rfl
  rw [hz, Prod.norm_def, Prod.norm_def, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
  apply max_le
  · exact (le_max_left _ _).trans (le_mul_of_one_le_left
      ((norm_nonneg z.1).trans (le_max_left _ _)) h)
  · exact mul_le_mul_of_nonneg_left (le_max_right _ _) (inv_nonneg.mpr hδ.le)

private theorem scale_jet_bound {g : E × ℝ → F} (hg : ContDiff ℝ ∞ g)
    {δ : ℝ} (hδ : 0 < δ) (hle : δ ≤ 1) {k j : ℕ} (hkj : k ≤ j)
    (z : E × ℝ) :
    ‖iteratedFDeriv ℝ k (fun y => δ ^ j • g (depthScale δ y)) z‖ ≤
      δ ^ (j - k) * ‖iteratedFDeriv ℝ k g (depthScale δ z)‖ := by
  have hs : ContDiff ℝ ∞ (g ∘ depthScale δ) := hg.comp (depthScale (E := E) δ).contDiff
  change ‖iteratedFDeriv ℝ k (δ ^ j • (g ∘ depthScale δ)) z‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (hs.contDiffAt.of_le (by simp)), norm_smul,
    Real.norm_of_nonneg (pow_nonneg hδ.le _),
    (depthScale (E := E) δ).iteratedFDeriv_comp_right hg z (by simp)]
  calc
    _ ≤ δ ^ j * (‖iteratedFDeriv ℝ k g (depthScale δ z)‖ * ‖depthScale (E := E) δ‖ ^ k) := by
      gcongr
      simpa using (ContinuousMultilinearMap.norm_compContinuousLinearMap_le
        (iteratedFDeriv ℝ k g (depthScale δ z)) (fun _ => depthScale (E := E) δ))
    _ ≤ δ ^ j * (‖iteratedFDeriv ℝ k g (depthScale δ z)‖ * δ⁻¹ ^ k) := by
      gcongr
      exact norm_depthScale hδ hle
    _ = _ := by
      have he : δ ^ j = δ ^ (j - k) * δ ^ k := by rw [← pow_add, Nat.sub_add_cancel hkj]
      rw [he, inv_pow]
      field_simp

private theorem compact_jet_bound {g : E × ℝ → F} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (k : ℕ) : ∃ M : ℝ, ∀ z, ‖iteratedFDeriv ℝ k g z‖ ≤ M := by
  obtain ⟨M, hM⟩ := (hg.continuous_iteratedFDeriv (mod_cast le_top)).norm
    |>.bddAbove_range_of_hasCompactSupport (HasCompactSupport.comp_left (hc.iteratedFDeriv (𝕜 := ℝ) k) norm_zero)
  exact ⟨M, fun z => hM (mem_range_self z)⟩

private theorem choose_scale {g : E × ℝ → F} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (j : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ k < j, ∀ z,
      ‖iteratedFDeriv ℝ k (fun y => δ ^ j • g (depthScale δ y)) z‖ ≤ (1 / 2 : ℝ) ^ j := by
  choose M hM using compact_jet_bound hg hc
  let B := 1 + ∑ k ∈ Finset.range j, max 0 (M k)
  have hB : 0 < B := by
    dsimp [B]
    positivity
  let δ := min 1 ((1 / 2 : ℝ) ^ j / B)
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos (by positivity) hB)
  have hle : δ ≤ 1 := min_le_left _ _
  refine ⟨δ, hδ, hle, fun k hk z => ?_⟩
  have hMB : M k ≤ B := by
    have hs := Finset.single_le_sum (f := fun i => max 0 (M i))
      (fun i _ => le_max_left 0 (M i)) (Finset.mem_range.2 hk)
    have hm := le_max_right 0 (M k)
    dsimp [B]
    linarith
  calc
    _ ≤ δ ^ (j - k) * ‖iteratedFDeriv ℝ k g (depthScale δ z)‖ :=
      scale_jet_bound hg hδ hle hk.le z
    _ ≤ δ * B := by
      gcongr
      · simpa using (pow_le_pow_of_le_one hδ.le hle (show 1 ≤ j - k by omega))
      · exact (hM k _).trans hMB
    _ ≤ (1 / 2 : ℝ) ^ j := (le_div_iff₀ hB).mp (min_le_right _ _)

private theorem slice_jet {g : E × ℝ → F} (hg : ContDiff ℝ ∞ g) (k : ℕ) (x : E) :
    iteratedDeriv k (fun t => g (x, t)) 0 =
      iteratedFDeriv ℝ k g (x, 0) (fun _ => (0, 1)) := by
  let L := ContinuousLinearMap.inr ℝ E ℝ
  let h : E × ℝ → F := fun z => g ((x, 0) + z)
  have hh : ContDiff ℝ ∞ h := hg.comp (contDiff_const.add contDiff_id)
  have he : (fun t => g (x, t)) = h ∘ L := by
    funext t
    change g (x, t) = g (x + 0, 0 + t)
    simp
  rw [he]
  rw [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_right hh _ (by simp)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero]
  rw [show iteratedFDeriv ℝ k h 0 = iteratedFDeriv ℝ k g (x, 0) by
    simpa [h] using (iteratedFDeriv_comp_add_left (f := g) (𝕜 := ℝ) k (x, 0) 0)]
  rfl

private def depthBump : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

private def phaseBump (j : ℕ) : ContDiffBump (0 : E) :=
  ⟨(j : ℝ) + 1, (j : ℝ) + 2, by positivity, by linarith⟩

private def taylorMonomial (j : ℕ) (a : E → F) (z : E × ℝ) : F :=
  (z.2 ^ j / (j.factorial : ℝ)) • a z.1

private theorem taylorMonomial_smooth {a : E → F} (ha : ContDiff ℝ ∞ a) (j : ℕ) :
    ContDiff ℝ ∞ (taylorMonomial j a) :=
  ((contDiff_snd.pow j).div_const _).smul (ha.comp contDiff_fst)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem monomial_jet (a : E → F) (j k : ℕ) (x : E) :
    iteratedDeriv k (fun t => taylorMonomial j a (x, t)) 0 = if k = j then a x else 0 := by
  change iteratedDeriv k (fun t : ℝ => (t ^ j / (j.factorial : ℝ)) • a x) 0 = _
  rw [iteratedDeriv_smul_const (((contDiff_id.pow j).div_const _).contDiffAt)]
  simp only [div_eq_mul_inv, mul_comm (_ ^ j)]
  rw [iteratedDeriv_const_mul _ ((contDiff_id.pow j).contDiffAt), iteratedDeriv_fun_pow_zero]
  split_ifs with h
  · rw [inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero j), one_smul]
  · simp only [Nat.cast_zero, mul_zero, zero_smul]

section

variable [FiniteDimensional ℝ E]

private def compactMonomial (a : E → F) (j : ℕ) (z : E × ℝ) : F :=
  depthBump z.2 • taylorMonomial j (fun x => phaseBump (E := E) j x • a x) z

private theorem compactMonomial_smooth {a : E → F} (ha : ContDiff ℝ ∞ a) (j : ℕ) :
    ContDiff ℝ ∞ (compactMonomial a j) :=
  (depthBump.contDiff.comp contDiff_snd).smul
    (taylorMonomial_smooth ((phaseBump (E := E) j).contDiff.smul ha) j)

private theorem compactMonomial_compact (a : E → F) (j : ℕ) :
    HasCompactSupport (compactMonomial a j) := by
  apply (isCompact_closedBall (x := (0 : E)) (r := (phaseBump (E := E) j).rOut) |>.prod
    (isCompact_closedBall (x := (0 : ℝ)) (r := depthBump.rOut))).of_isClosed_subset isClosed_closure
  apply closure_minimal _ (isClosed_closedBall.prod isClosed_closedBall)
  intro z hz
  have hb : depthBump z.2 ≠ 0 := by
    intro h
    exact hz (by simp [compactMonomial, h])
  have hp : phaseBump (E := E) j z.1 ≠ 0 := by
    intro h
    exact hz (by simp [compactMonomial, taylorMonomial, h])
  constructor
  · exact ball_subset_closedBall (by simpa only [← (phaseBump (E := E) j).support_eq] using (Function.mem_support.mpr hp))
  · exact ball_subset_closedBall (by simpa only [← depthBump.support_eq] using (Function.mem_support.mpr hb))

private theorem scaled_monomial_jet (a : E → F) {δ : ℝ} (hδ : 0 < δ) (j k : ℕ) (x : E) :
    iteratedDeriv k (fun t => δ ^ j • compactMonomial a j (depthScale δ (x, t))) 0 =
      if k = j then phaseBump (E := E) j x • a x else 0 := by
  rw [← monomial_jet (fun y => phaseBump (E := E) j y • a y) j k x]
  apply Filter.EventuallyEq.iteratedDeriv_eq
  have hcont : ContinuousAt (fun t : ℝ => δ⁻¹ * t) 0 :=
    (continuous_const.mul continuous_id).continuousAt
  have h : ∀ᶠ t : ℝ in 𝓝 0, δ⁻¹ * t ∈ ball (0 : ℝ) depthBump.rIn :=
    hcont.preimage_mem_nhds (by simpa using ball_mem_nhds (0 : ℝ) depthBump.rIn_pos)
  filter_upwards [h] with t ht
  have hb := depthBump.one_of_mem_closedBall (ball_subset_closedBall ht)
  change δ ^ j • (depthBump (δ⁻¹ * t) •
    (((δ⁻¹ * t) ^ j / (j.factorial : ℝ)) • (phaseBump (E := E) j x • a x))) =
      (t ^ j / (j.factorial : ℝ)) • (phaseBump (E := E) j x • a x)
  rw [hb, one_smul, smul_smul]
  congr 1
  rw [mul_pow, inv_pow]
  field_simp

omit [FiniteDimensional ℝ E] in
private theorem series_of_bounds [CompleteSpace F] {g : ℕ → E × ℝ → F}
    (hg : ∀ j, ContDiff ℝ ∞ (g j))
    (hb : ∀ j k, ∃ M : ℝ, ∀ z, ‖iteratedFDeriv ℝ k (g j) z‖ ≤ M)
    (hsmall : ∀ j k, k < j → ∀ z, ‖iteratedFDeriv ℝ k (g j) z‖ ≤ (1 / 2 : ℝ) ^ j) :
    let S := fun z => ∑' j, g j z
    ContDiff ℝ ∞ S ∧ ∀ k x, iteratedDeriv k (fun t => S (x, t)) 0 =
      ∑' j, iteratedDeriv k (fun t => g j (x, t)) 0 := by
  choose M hM using hb
  let B (k j : ℕ) := if k < j then (1 / 2 : ℝ) ^ j else M j k
  have hB (k : ℕ) : Summable (B k) := by
    apply (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)).congr_cofinite
    rw [Nat.cofinite_eq_atTop]
    change ∀ᶠ j : ℕ in atTop, (1 / 2 : ℝ) ^ j = B k j
    rw [eventually_atTop]
    exact ⟨k + 1, fun j hj => (ite_eq_left (show k < j from hj)).symm⟩
  have hbound (k j : ℕ) (z : E × ℝ) : ‖iteratedFDeriv ℝ k (g j) z‖ ≤ B k j := by
    by_cases hk : k < j
    · simpa [B, hk] using hsmall j k hk z
    · simpa [B, hk] using hM j k z
  have hB' : ∀ (k : ℕ), (k : ℕ∞) ≤ (⊤ : ℕ∞) → Summable (B k) := fun k _ => hB k
  have hb' : ∀ (k j : ℕ) (z : E × ℝ), (k : ℕ∞) ≤ (⊤ : ℕ∞) →
      ‖iteratedFDeriv ℝ k (g j) z‖ ≤ B k j := fun k j z _ => hbound k j z
  let S : E × ℝ → F := fun z => ∑' j, g j z
  have hs : ContDiff ℝ ∞ S := contDiff_tsum hg hB' hb'
  change ContDiff ℝ ∞ S ∧ _
  refine ⟨hs, fun k x => ?_⟩
  change iteratedDeriv k (fun t => S (x, t)) 0 =
    ∑' j, iteratedDeriv k (fun t => g j (x, t)) 0
  have he : iteratedFDeriv ℝ k S (x, 0) =
      ∑' j, iteratedFDeriv ℝ k (g j) (x, 0) :=
    iteratedFDeriv_tsum_apply hg hB' hb' (by simp) (x, 0)
  have hj : Summable (fun j => iteratedFDeriv ℝ k (g j) (x, 0)) :=
    Summable.of_norm_bounded (hB k) (fun j => hbound k j (x, 0))
  rw [slice_jet hs, he, ContinuousMultilinearMap.tsum_eval hj]
  exact tsum_congr (fun j => (slice_jet (hg j) k x).symm)


omit [FiniteDimensional ℝ E] in
private theorem scaled_bounds {g : E × ℝ → F} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) {δ : ℝ} (hδ : 0 < δ) (j k : ℕ) :
    ∃ M : ℝ, ∀ z, ‖iteratedFDeriv ℝ k (fun y => δ ^ j • g (depthScale δ y)) z‖ ≤ M := by
  obtain ⟨M, hM⟩ := compact_jet_bound hg hc k
  let L := depthScale (E := E) δ
  have hL : ContDiff ℝ ∞ (g ∘ L) := hg.comp L.contDiff
  refine ⟨δ ^ j * (M * ‖L‖ ^ k), fun z => ?_⟩
  change ‖iteratedFDeriv ℝ k (δ ^ j • (g ∘ L)) z‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (hL.contDiffAt.of_le (by simp)), norm_smul,
    Real.norm_of_nonneg (pow_nonneg hδ.le _), L.iteratedFDeriv_comp_right hg z (by simp)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hδ.le _)
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (by simpa using mul_le_mul_of_nonneg_right (hM (L z)) (pow_nonneg (norm_nonneg L) k))

omit [FiniteDimensional ℝ E] in
private theorem localTaylorCorrection (b : ℕ → E → F) (hb : ∀ j, ContDiff ℝ ∞ (b j))
    (hzero : ∀ N j : ℕ, N ≤ j → ∀ x ∈ ball (0 : E) (N : ℝ), b j x = 0) :
    ∃ R : E × ℝ → F, ContDiff ℝ ∞ R ∧
      ∀ k x, iteratedDeriv k (fun t => R (x, t)) 0 = b k x := by
  let r : ℕ → E × ℝ → F := fun j => taylorMonomial j (b j)
  have hr (j : ℕ) : ContDiff ℝ ∞ (r j) := taylorMonomial_smooth (hb j) j
  let R (z : E × ℝ) := ∑' j, r j z
  have hlocal (N : ℕ) {z : E × ℝ} (hz : z.1 ∈ ball (0 : E) (N : ℝ)) :
      R z = ∑ j ∈ Finset.range N, r j z := by
    apply tsum_eq_sum
    intro j hj
    have hj' : N ≤ j := Nat.le_of_not_lt (fun h => hj (Finset.mem_range.2 h))
    simp only [r, taylorMonomial, hzero N j hj' z.1 hz, smul_zero]
  have hR : ContDiff ℝ ∞ R := by
    rw [contDiff_iff_contDiffAt]
    intro z
    obtain ⟨N, hN⟩ := exists_nat_gt (dist z.1 (0 : E))
    have hfin : ContDiff ℝ ∞ (fun y : E × ℝ => ∑ j ∈ Finset.range N, r j y) :=
      by simpa only [Finset.sum_apply] using (ContDiff.sum (s := Finset.range N) (fun j _ => hr j))
    apply hfin.contDiffAt.congr_of_eventuallyEq
    have hnhds : ∀ᶠ y : E × ℝ in 𝓝 z, y.1 ∈ ball (0 : E) (N : ℝ) :=
      continuous_fst.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball.2 hN))
    filter_upwards [hnhds] with y hy
    exact hlocal N hy
  refine ⟨R, hR, fun k x => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (max (dist x (0 : E)) (k : ℝ))
  have hx : x ∈ ball (0 : E) (N : ℝ) := mem_ball.2 ((le_max_left _ _).trans_lt hN)
  have hk : k ∈ Finset.range N := Finset.mem_range.2 (by
    exact_mod_cast (le_max_right (dist x (0 : E)) (k : ℝ)).trans_lt hN)
  have he : (fun t => R (x, t)) = fun t => ∑ j ∈ Finset.range N, r j (x, t) :=
    funext fun _ => hlocal N hx
  have hslice (j : ℕ) : ContDiffAt ℝ k (fun t => r j (x, t)) 0 :=
    ((hr j).comp (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le (by simp)
  rw [he, iteratedDeriv_fun_sum (fun j _ => hslice j)]
  simp_rw [r, monomial_jet]
  rw [Finset.sum_eq_single_of_mem k hk (fun j _ hj => ite_eq_right (Ne.symm hj)), ite_eq_left rfl]

private theorem compactTaylorSeries [CompleteSpace F] (a : ℕ → E → F)
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) :
    ∃ S : E × ℝ → F, ContDiff ℝ ∞ S ∧
      ∀ k x, iteratedDeriv k (fun t => S (x, t)) 0 = phaseBump (E := E) k x • a k x := by
  have hgc (j : ℕ) : ContDiff ℝ ∞ (compactMonomial (a j) j) := compactMonomial_smooth (ha j) j
  have hgs (j : ℕ) : HasCompactSupport (compactMonomial (a j) j) := compactMonomial_compact _ _
  choose δ hδ hle hsmall using fun j => choose_scale (hgc j) (hgs j) j
  let g (j : ℕ) (z : E × ℝ) := δ j ^ j • compactMonomial (a j) j (depthScale (δ j) z)
  have hg (j : ℕ) : ContDiff ℝ ∞ (g j) :=
    ((hgc j).comp (depthScale (E := E) (δ j)).contDiff).const_smul _
  have hbound (j k : ℕ) : ∃ M : ℝ, ∀ z, ‖iteratedFDeriv ℝ k (g j) z‖ ≤ M :=
    scaled_bounds (hgc j) (hgs j) (hδ j) j k
  obtain ⟨hS, hSj⟩ := series_of_bounds hg hbound hsmall
  refine ⟨fun z => ∑' j, g j z, hS, fun k x => ?_⟩
  rw [hSj]
  have hterm (j : ℕ) : iteratedDeriv k (fun t => g j (x, t)) 0 =
      if k = j then phaseBump (E := E) j x • a j x else 0 :=
    scaled_monomial_jet (a j) (hδ j) j k x
  simp_rw [hterm]
  rw [tsum_eq_single k (fun j hj => ite_eq_right (Ne.symm hj)), ite_eq_left rfl]

private theorem depth_borel [CompleteSpace F] (a : ℕ → E → F) (ha : ∀ j, ContDiff ℝ ∞ (a j)) :
    ∃ g : E × ℝ → F, ContDiff ℝ ∞ g ∧
      ∀ j x, iteratedDeriv j (fun t => g (x, t)) 0 = a j x := by
  obtain ⟨S, hS, hSj⟩ := compactTaylorSeries a ha
  let b (j : ℕ) (x : E) := a j x - phaseBump (E := E) j x • a j x
  have hb (j : ℕ) : ContDiff ℝ ∞ (b j) := (ha j).sub ((phaseBump j).contDiff.smul (ha j))
  have hzero (N j : ℕ) (hj : N ≤ j) (x : E) (hx : x ∈ ball (0 : E) (N : ℝ)) : b j x = 0 := by
    have hj' : (N : ℝ) ≤ j := by exact_mod_cast hj
    have hball : x ∈ closedBall (0 : E) (phaseBump (E := E) j).rIn :=
      mem_closedBall.2 ((mem_ball.1 hx).le.trans (hj'.trans (by simp [phaseBump])))
    simp only [b, (phaseBump j).one_of_mem_closedBall hball, one_smul, sub_self]
  obtain ⟨R, hR, hRj⟩ := localTaylorCorrection b hb hzero
  refine ⟨fun z => S z + R z, hS.add hR, fun k x => ?_⟩
  have hslice (f : E × ℝ → F) (hf : ContDiff ℝ ∞ f) :
      ContDiffAt ℝ k (fun t => f (x, t)) 0 :=
    (hf.comp (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le (by simp)
  rw [iteratedDeriv_fun_add (hslice _ hS) (hslice _ hR), hSj, hRj]
  exact add_sub_cancel _ _

end


private def halfJets (f : E × ℝ → F) : ℕ → E × ℝ → F
  | 0 => f
  | j + 1 => depthWithin (halfJets f j)

private theorem halfJets_smooth {f : E × ℝ → F} (hf : ContDiffOn ℝ ∞ f (rightHalf E))
    (j : ℕ) : ContDiffOn ℝ ∞ (halfJets f j) (rightHalf E) := by
  induction j with
  | zero => exact hf
  | succ j ih => exact smoothDepthWithin ih

private def fullJets (g : E × ℝ → F) : ℕ → E × ℝ → F
  | 0 => g
  | j + 1 => fun z => fderiv ℝ (fullJets g j) z (0, 1)

private theorem fullJets_smooth {g : E × ℝ → F} (hg : ContDiff ℝ ∞ g) (j : ℕ) :
    ContDiff ℝ ∞ (fullJets g j) := by
  induction j with
  | zero => exact hg
  | succ j ih => exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

private theorem fullJets_slice {g : E × ℝ → F} (hg : ContDiff ℝ ∞ g) (j : ℕ) (x : E) :
    (fun t => fullJets g j (x, t)) = iteratedDeriv j (fun t => g (x, t)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [iteratedDeriv_succ, ← ih]
      ext1 t
      have hd : HasDerivAt (fun s : ℝ => (x, s)) ((0, 1) : E × ℝ) t :=
        (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
      exact (((fullJets_smooth hg j).differentiable (by simp) (x, t)).hasFDerivAt
        |>.comp_hasDerivAt t hd).deriv.symm

/-- The flat-face smooth extension used at AKMP L821–825 and SZ16 L1050–1059.
The Taylor terms have shrinking support in depth. A phase cutoff gives global
derivative bounds for each term, and its discarded part forms a locally finite sum. -/
public theorem LiftSmoothExtension.proof : LiftSmoothExtension.Stmt := by
  intro d m v hv
  have hset : cylinder d = rightHalf (Point d) := by ext z; simp [cylinder, rightHalf]
  rw [hset] at hv
  let a (j : ℕ) (x : Point d) := halfJets v j (x, 0)
  have ha (j : ℕ) : ContDiff ℝ ∞ (a j) := by
    rw [← contDiffOn_univ]
    exact (halfJets_smooth hv j).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun x _ => by simp [rightHalf])
  obtain ⟨g, hg, hgj⟩ := depth_borel a ha
  let R (j : ℕ) := halfJets v j - fullJets g j
  have hR (j : ℕ) : ContDiffOn ℝ ∞ (R j) (rightHalf (Point d)) :=
    (halfJets_smooth hv j).sub (fullJets_smooth hg j).contDiffOn
  have hz (j : ℕ) (x : Point d) : R j (x, 0) = 0 := by
    change a j x - fullJets g j (x, 0) = 0
    rw [sub_eq_zero, show fullJets g j (x, 0) = _ from congrFun (fullJets_slice hg j x) 0,
      hgj]
  have hd (j : ℕ) : EqOn (R (j + 1)) (depthWithin (R j)) (rightHalf (Point d)) := by
    intro z h
    change depthWithin (halfJets v j) z - fderiv ℝ (fullJets g j) z (0, 1) = _
    unfold depthWithin R
    rw [fderivWithin_sub (half_unique z h)
      ((halfJets_smooth hv j).differentiableOn (by simp) z h)
      ((fullJets_smooth hg j).differentiable (by simp) z).differentiableWithinAt,
      fderivWithin_eq_fderiv (half_unique z h) ((fullJets_smooth hg j).differentiable (by simp) z)]
    rfl
  have hs := hg.add (zeroGlue_smooth hR hz hd)
  refine ⟨fun z => g z + zeroGlue (R 0) z, ⟨univ, isOpen_univ, subset_univ _, hs.contDiffOn⟩, ?_⟩
  intro z h
  change g z + (if 0 ≤ z.2 then v z - g z else 0) = v z
  rw [ite_eq_left (show 0 ≤ z.2 from h)]
  abel

end BoundaryLayers
