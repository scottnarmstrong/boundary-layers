/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeHead.KernelMean
public import BoundaryLayers.Proofs.Regularity.ConeHead.Slopes

/-! Combining first-order expansions at a pole. -/

open Set
open scoped ContDiff

noncomputable section

namespace BoundaryLayers.ConeHead

variable {D : ℕ} {G H W : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup W] [NormedSpace ℝ W]

@[expose] public section

def PolarExpansion (good : Set (Point D)) (f : Point D → G) (a : G) (P : Point D → G) : Prop :=
  ContinuousOn P {θ | ‖θ‖ = 1} ∧ ∃ δ > 0, ∃ C, ∀ θ r, ‖θ‖ = 1 → 0 < r → r < δ →
    r • θ ∈ good → ‖f (r • θ) - a - r • P θ‖ ≤ C * r ^ 2

def ConeSlope (good : Set (Point D)) (f : Point D → G) (a : G) (E : Point D → G) : Prop :=
  ∃ L : Point D →L[ℝ] G, PolarExpansion good f a (fun θ => L θ + E θ)

end

namespace PolarExpansion

variable {good : Set (Point D)} {f : Point D → G} {g : Point D → H}
  {a : G} {b : H} {P : Point D → G} {Q : Point D → H}

public theorem congr {f' : Point D → G} (hf : PolarExpansion good f a P)
    {δ : ℝ} (hδ : 0 < δ) (heq : ∀ z, ‖z‖ < δ → z ∈ good → f' z = f z) :
    PolarExpansion good f' a P := by
  obtain ⟨ε, hε, C, hC⟩ := hf.2
  refine ⟨hf.1, min δ ε, lt_min hδ hε, C, ?_⟩
  intro θ r hθ hr hr' hg
  rw [heq _ (by simpa [norm_smul, Real.norm_of_nonneg hr.le, hθ] using (lt_min_iff.mp hr').1) hg]
  exact hC θ r hθ hr (lt_min_iff.mp hr').2 hg

public theorem const (good : Set (Point D)) (a : G) :
    PolarExpansion good (fun _ => a) a 0 := by
  refine ⟨continuousOn_const, 1, one_pos, 0, ?_⟩
  simp

public theorem add {f' : Point D → G} {a' : G} {P' : Point D → G}
    (hf : PolarExpansion good f a P) (hf' : PolarExpansion good f' a' P') :
    PolarExpansion good (f + f') (a + a') (P + P') := by
  obtain ⟨δ, hδ, C, hC⟩ := hf.2
  obtain ⟨δ', hδ', C', hC'⟩ := hf'.2
  refine ⟨hf.1.add hf'.1, min δ δ', lt_min hδ hδ', C + C', ?_⟩
  intro θ r hθ hr hr' hg
  have hh := norm_add_le (f (r • θ) - a - r • P θ) (f' (r • θ) - a' - r • P' θ)
  have he : (f + f') (r • θ) - (a + a') - r • (P + P') θ =
      (f (r • θ) - a - r • P θ) + (f' (r • θ) - a' - r • P' θ) := by
    simp only [Pi.add_apply, smul_add]
    abel
  rw [he, add_mul]
  exact hh.trans (add_le_add (hC θ r hθ hr (lt_min_iff.mp hr').1 hg)
    (hC' θ r hθ hr (lt_min_iff.mp hr').2 hg))

public theorem map (hf : PolarExpansion good f a P) (T : G →L[ℝ] H) :
    PolarExpansion good (T ∘ f) (T a) (T ∘ P) := by
  obtain ⟨δ, hδ, C, hC⟩ := hf.2
  refine ⟨T.continuous.comp_continuousOn hf.1, δ, hδ, ‖T‖ * C, ?_⟩
  intro θ r hθ hr hr' hg
  simp only [Function.comp_apply, ← map_smul, ← map_sub]
  exact (T.le_opNorm _).trans (by rw [mul_assoc]; gcongr; exact hC θ r hθ hr hr' hg)

public theorem mul (hf : PolarExpansion good f a P) (hg : PolarExpansion good g b Q)
    (T : G →L[ℝ] H →L[ℝ] W) :
    PolarExpansion good (fun z => T (f z) (g z)) (T a b)
      (fun θ => T (P θ) b + T a (Q θ)) := by
  let S : Set (Point D) := {θ | ‖θ‖ = 1}
  have hS : IsCompact S := by
    simpa only [S, Metric.sphere, dist_zero_right] using isCompact_sphere (0 : Point D) 1
  obtain ⟨A, hA⟩ := hS.bddAbove_image hf.1.norm
  obtain ⟨B, hB⟩ := hS.bddAbove_image hg.1.norm
  obtain ⟨δ, hδ, C, hC⟩ := hf.2
  obtain ⟨δ', hδ', C', hC'⟩ := hg.2
  let M := max ‖a‖ (max A C)
  let N := max ‖b‖ (max B C')
  have hM : 0 ≤ M := (norm_nonneg _).trans (le_max_left ..)
  have hN : 0 ≤ N := (norm_nonneg _).trans (le_max_left ..)
  refine ⟨((T.continuous.comp_continuousOn hf.1).clm_apply continuousOn_const).add
    ((T a).continuous.comp_continuousOn hg.1), min (min δ δ') 1,
    lt_min (lt_min hδ hδ') one_pos, 6 * ‖T‖ * M * N, ?_⟩
  intro θ r hθ hr hr' hz
  have hh := lt_min_iff.mp hr'
  have hθS : θ ∈ S := hθ
  refine product_error T hr.le hh.2.le hM hN ?_ ?_ (le_max_left ..) ?_ (le_max_left ..) ?_
  · exact (hC θ r hθ hr (lt_min_iff.mp hh.1).1 hz).trans
      (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) (sq_nonneg r))
  · exact (hC' θ r hθ hr (lt_min_iff.mp hh.1).2 hz).trans
      (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) (sq_nonneg r))
  · exact (hA (mem_image_of_mem _ hθS)).trans ((le_max_left ..).trans (le_max_right ..))
  · exact (hB (mem_image_of_mem _ hθS)).trans ((le_max_left ..).trans (le_max_right ..))

public theorem smooth {U : Set (Point D)} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) :
    PolarExpansion good f (f 0) (fderiv ℝ f 0) := by
  let F (z : Point D × ℝ) := f z.1
  have hF : ContDiffOn ℝ ∞ F (U ×ˢ univ) := hf.comp contDiff_fst.contDiffOn (fun _ h => h.1)
  obtain ⟨δ, hδ, C, _, _, _, _, hC⟩ :=
    smooth_slice_expansion hU h0 (isCompact_singleton (x := (0 : ℝ))) hF
  refine ⟨(fderiv ℝ f 0).continuous.continuousOn, δ, hδ, C, ?_⟩
  intro θ r hθ hr hr' _
  have hn : ‖r • θ‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr.le, hθ, mul_one]
  have hb := hC (r • θ) 0 (by rwa [hn]) (mem_singleton 0)
  simpa only [F, map_smul, hn] using hb

end PolarExpansion

namespace ConeSlope

variable {good : Set (Point D)} {f : Point D → G} {g : Point D → H}
  {a : G} {b : H} {P : Point D → G} {Q : Point D → H}

public theorem smooth {U : Set (Point D)} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) : ConeSlope good f (f 0) 0 :=
  ⟨fderiv ℝ f 0, by simpa using (PolarExpansion.smooth (good := good) hU h0 hf)⟩

public theorem add {f' : Point D → G} {a' : G} {P' : Point D → G}
    (hf : ConeSlope good f a P) (hf' : ConeSlope good f' a' P') :
    ConeSlope good (f + f') (a + a') (P + P') := by
  obtain ⟨L, hL⟩ := hf
  obtain ⟨L', hL'⟩ := hf'
  refine ⟨L + L', ?_⟩
  convert hL.add hL' using 1
  funext θ
  simp only [Pi.add_apply, add_apply]
  abel

public theorem map (hf : ConeSlope good f a P) (T : G →L[ℝ] H) :
    ConeSlope good (T ∘ f) (T a) (T ∘ P) := by
  obtain ⟨L, hL⟩ := hf
  refine ⟨T.comp L, ?_⟩
  convert hL.map T using 1
  funext θ
  simp [Function.comp_apply]

public theorem mul (hf : ConeSlope good f a P) (hg : ConeSlope good g b Q)
    (T : G →L[ℝ] H →L[ℝ] W) :
    ConeSlope good (fun z => T (f z) (g z)) (T a b) (fun θ => T (P θ) b + T a (Q θ)) := by
  obtain ⟨L, hL⟩ := hf
  obtain ⟨M, hM⟩ := hg
  let S := (ContinuousLinearMap.apply ℝ W b).comp T
  refine ⟨S.comp L + (T a).comp M, ?_⟩
  convert hL.mul hM T using 1
  funext θ
  change T (L θ) b + T a (M θ) + (T (P θ) b + T a (Q θ)) =
    T (L θ + P θ) b + T a (M θ + Q θ)
  simp only [map_add, add_apply]
  abel

public theorem sum {ι : Type*} (s : Finset ι) {f : ι → Point D → G} {a : ι → G}
    {P : ι → Point D → G} (h : ∀ i ∈ s, ConeSlope good (f i) (a i) (P i)) :
    ConeSlope good (∑ i ∈ s, f i) (∑ i ∈ s, a i) (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨0, ?_⟩
    have he : (fun θ : Point D => (0 : Point D →L[ℝ] G) θ + (0 : Point D → G) θ) = 0 := by
      funext θ
      simp
    rw [he]
    exact PolarExpansion.const (G := G) good 0
  | insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

public theorem coordinates {ι : Type} [Fintype ι] {f : Point D → Vec ι} {a : Vec ι}
    {P : Point D → Vec ι} (h : ∀ i, ConeSlope good (fun z => f z i) (a i) (fun z => P z i)) :
    ConeSlope good f a P := by
  classical
  let T (i : ι) : ℝ →L[ℝ] Vec ι :=
    ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))
  have ht (z : Vec ι) : ∑ i : ι, T i (z i) = z := by
    apply PiLp.ext
    intro i
    simp [T, EuclideanSpace.single, WithLp.ofLp_sum, Pi.single_apply, mul_ite]
  have hh := ConeSlope.sum (Finset.univ : Finset ι) (fun i _ => (h i).map (T i))
  convert hh using 1
  · funext z
    simpa only [Finset.sum_apply, Function.comp_apply] using (ht (f z)).symm
  · exact (ht a).symm
  · funext z
    simpa only [Finset.sum_apply, Function.comp_apply] using (ht (P z)).symm

end ConeSlope

end BoundaryLayers.ConeHead
