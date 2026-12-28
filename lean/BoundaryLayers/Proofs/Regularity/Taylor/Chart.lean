/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Taylor.CutCap
public import BoundaryLayers.Proofs.Regularity.LocalForm.Term
public import BoundaryLayers.Proofs.Regularity.LocalForm.Geometry
public import BoundaryLayers.Proofs.Regularity.LocalForm.KernelMeanSeries
public import BoundaryLayers.Proofs.Regularity.KernelExpansion.Taylor

import all BoundaryLayers.Proofs.Regularity.MainStructure.Main

/-! Chart estimates and Taylor polynomials. -/

open MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers.Taylor

open LocalForm

variable {D : ℕ} {I : Type} [Fintype I]

@[expose] public def normals (D : ℕ) : Set (Point (D + 1)) :=
  {n | 5 / 8 < ‖n‖ ∧ ‖n‖ < 3 / 2}

public theorem normals_open (D : ℕ) : IsOpen (normals D) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

public theorem normal_mem {Ω : Domain (D + 1)} {x : Point (D + 1)} (hx : x ∈ boundary Ω) :
    Ω.normal x ∈ normals D := by
  obtain ⟨_, _, _, h⟩ := Ω.definingFunction
  norm_num [normals, (h x hx).2.1]

@[expose] public def chartAverage (Ω : Domain (D + 1))
    (J : Point (D + 1) × Point (D + 1) → Vec (I × I)) (g : BoundaryInput (D + 1) I)
    (x : Point (D + 1)) : Vec I :=
  phaseAction (fun t => J (Ω.normal x, t)) (fun t => g (x, t))

private theorem chart_pair {Ω : Domain (D + 1)} {U : Set (Point D)}
    {ψ : Point D → Point (D + 1)} (hψ : BoundaryChart Ω U ψ)
    {J : Point (D + 1) × Point (D + 1) → Vec (I × I)} (hJ : ContDiffOn ℝ ∞ J (collar D))
    {g : BoundaryInput (D + 1) I} (hg : SmoothDatum g) :
    let F := chartAverage Ω J g ∘ ψ
    ContDiffOn ℝ ∞ F U ∧
      ∀ j y, y ∈ U → ∀ S, IsCompact S → S ⊆ U → y ∈ S → ∀ B K : ℝ,
      1 ≤ B → 0 ≤ K →
      (∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i (Ω.normal ∘ ψ) y‖ ≤ B ^ i) →
      (∀ i ≤ j, ∀ z ∈ collar D, ‖iteratedFDeriv ℝ i J z‖ ≤ K) →
      ‖iteratedFDeriv ℝ j F y‖ ≤
        ((2 : ℝ) ^ (2 * j) * (j.factorial : ℝ) ^ 2 * B ^ j) * K * chartNorm ψ S g j := by
  intro F
  have hn := (chartNormal_facts hψ).1
  have hn' : MapsTo (Ω.normal ∘ ψ) U (normals D) := fun y hy => normal_mem (hψ.mapsTo y hy)
  have hJ' : ContDiffOn ℝ ∞ J (normals D ×ˢ univ) :=
    hJ.mono (fun _ hp => hp.1)
  have hs (S : Set (Point D)) (hS : IsCompact S) (hSU : S ⊆ U) :=
    weighted_term (E := Point D) (I := I) (J := I) hψ.isOpen hψ.isOpen (normals_open D)
      hS hSU hψ.smooth hg contDiffOn_id (contDiffOn_const (c := (1 : ℝ))) hn hJ'
      (mapsTo_id U) hn'
  have he : F = fun z => ∫ t, matrixContract ((1 : ℝ) • J (Ω.normal (ψ z), t))
      (g (ψ (id z), t)) ∂torus (D + 1) := by
    funext z
    simp [F, chartAverage, phaseAction]
  rw [he]
  refine ⟨(hs ∅ isCompact_empty (empty_subset U)).1, ?_⟩
  intro j y hy S hS hSU hyS B K hB hK hb hk
  have hb' (i : ℕ) (hi : 1 ≤ i) (_ : i ≤ j) :
      ‖iteratedFDeriv ℝ i (id : Point D → Point D) y‖ ≤ (1 : ℝ) ^ i := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rw [← norm_iteratedFDeriv_fderiv]
    have hh : fderiv ℝ (id : Point D → Point D) = fun _ => ContinuousLinearMap.id ℝ (Point D) :=
      funext fun _ => fderiv_id
    rw [hh]
    cases r with
    | zero => simpa [norm_iteratedFDeriv_zero] using (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Point D))
    | succ r => simp [iteratedFDeriv_succ_const]
  have hw' (i : ℕ) (_ : i ≤ j) :
      ‖iteratedFDeriv ℝ i (fun _ : Point D => (1 : ℝ)) y‖ ≤ 1 := by
    cases i <;> simp [norm_iteratedFDeriv_zero, iteratedFDeriv_succ_const]
  refine ((hs S hS hSU).2 j y hy hyS 1 B 1 K zero_le_one hB le_rfl hK hw' hb hb' (fun i hi z hz =>
      hk i hi z hz.1)).trans_eq ?_
  rw [two_mul, pow_add, pow_two]
  ring

/-- The smooth truncated kernel gives a smooth function in every boundary chart. -/
public theorem chartAverage_smooth {Ω : Domain (D + 1)} {U : Set (Point D)}
    {ψ : Point D → Point (D + 1)} (hψ : BoundaryChart Ω U ψ)
    {J : Point (D + 1) × Point (D + 1) → Vec (I × I)} (hJ : ContDiffOn ℝ ∞ J (collar D))
    {g : BoundaryInput (D + 1) I} (hg : SmoothDatum g) :
    ContDiffOn ℝ ∞ (chartAverage Ω J g ∘ ψ) U :=
  (chart_pair hψ hJ hg).1

private theorem chartNormal_bound {Ω : Domain (D + 1)} {U S : Set (Point D)}
    {ψ : Point D → Point (D + 1)} (hψ : BoundaryChart Ω U ψ)
    (hS : IsCompact S) (hSU : S ⊆ U) (l : ℕ) :
    ∃ B ≥ (1 : ℝ), ∀ i, 1 ≤ i → i ≤ l + 1 → ∀ y ∈ S,
      ‖iteratedFDeriv ℝ i (Ω.normal ∘ ψ) y‖ ≤ B ^ i := by
  have hn := (chartNormal_facts hψ).1
  have hbound (i : ℕ) : ∃ A ≥ (0 : ℝ), ∀ y ∈ S,
      ‖iteratedFDeriv ℝ i (Ω.normal ∘ ψ) y‖ ≤ A := by
    have hc := (ContinuousOn.continuousOn_iteratedFDeriv hn hψ.isOpen
      (by exact_mod_cast (le_top : (i : ℕ∞) ≤ ⊤))).norm.mono hSU
    obtain ⟨A, hA⟩ := hS.bddAbove_image hc
    exact ⟨max A 0, le_max_right _ _, fun y hy =>
      (hA (mem_image_of_mem _ hy)).trans (le_max_left _ _)⟩
  choose A hA hA' using hbound
  let B := 1 + ∑ i ∈ Finset.range (l + 2), A i
  have hB : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hA i)
  refine ⟨B, hB, fun i hi hil y hy => ?_⟩
  have hh := Finset.single_le_sum (f := A) (fun i _ => hA i)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hil))
  exact ((hA' i y hy).trans (hh.trans (le_add_of_nonneg_left zero_le_one))).trans
    (le_self_pow₀ hB (by omega))

@[expose] public def chartCost (Ω : Domain (D + 1)) (S : Set (Point D))
    (ψ : Point D → Point (D + 1)) (l : ℕ) : ℝ :=
  open Classical in
  if h : ∃ B ≥ (1 : ℝ), ∀ i, 1 ≤ i → i ≤ l + 1 → ∀ y ∈ S,
      ‖iteratedFDeriv ℝ i (Ω.normal ∘ ψ) y‖ ≤ B ^ i then
    (2 : ℝ) ^ (2 * (l + 1)) * ((l + 1).factorial : ℝ) ^ 2 * (Classical.choose h) ^ (l + 1)
  else 0

public theorem chartCost_nonneg (Ω : Domain (D + 1)) (S : Set (Point D))
    (ψ : Point D → Point (D + 1)) (l : ℕ) : 0 ≤ chartCost Ω S ψ l := by
  classical
  unfold chartCost
  split_ifs with h
  · have := (Classical.choose_spec h).1
    positivity
  · rfl

/-- The chart cost depends on the compact set and chart function. -/
public theorem chartAverage_bound {Ω : Domain (D + 1)} {U S : Set (Point D)}
    {ψ : Point D → Point (D + 1)} (hψ : BoundaryChart Ω U ψ) (hS : IsCompact S) (hSU : S ⊆ U)
    {J : Point (D + 1) × Point (D + 1) → Vec (I × I)} (hJ : ContDiffOn ℝ ∞ J (collar D))
    {g : BoundaryInput (D + 1) I} (hg : SmoothDatum g) {l : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hk : ∀ i ≤ l + 1, ∀ z ∈ collar D, ‖iteratedFDeriv ℝ i J z‖ ≤ K) :
    ∀ j ≤ l + 1, ∀ y ∈ S,
      ‖iteratedFDeriv ℝ j (chartAverage Ω J g ∘ ψ) y‖ ≤
        chartCost Ω S ψ l * K * chartNorm ψ S g (l + 1) := by
  classical
  intro j hj y hy
  have hex := chartNormal_bound hψ hS hSU l
  rw [chartCost, dite_eq_left hex]
  let B := Classical.choose hex
  have hB : 1 ≤ B := (Classical.choose_spec hex).1
  have hG j := LocalForm.chartNorm_nonneg hψ.isOpen hψ.smooth hg hS hSU j
  have hG' := chartNorm_mono hψ.isOpen hψ.smooth hS hSU hg hj
  have hh := (chart_pair hψ hJ hg).2 j y (hSU hy) S hS hSU hy B K hB hK
    (fun i hi hij => (Classical.choose_spec hex).2 i hi (hij.trans hj) y hy)
    (fun i hi => hk i (hi.trans hj))
  refine hh.trans ?_
  change _ ≤ (2 ^ (2 * (l + 1)) * ((l + 1).factorial : ℝ) ^ 2 * B ^ (l + 1)) * K *
    chartNorm ψ S g (l + 1)
  have he : (j.factorial : ℝ) ≤ (l + 1).factorial := by exact_mod_cast Nat.factorial_le hj
  have hp := pow_le_pow_right₀ hB hj
  have h2 : (2 : ℝ) ^ (2 * j) ≤ (2 : ℝ) ^ (2 * (l + 1)) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 2 hj)
  have hfac : (j.factorial : ℝ) ^ 2 ≤ ((l + 1).factorial : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) he _
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul h2 hfac (by positivity) (by positivity)) hp (by positivity) (by positivity))
      hK) hG' (hG j) (by positivity)

/-- The chart Taylor error follows by integrating on the segment in the convex compact set. -/
public theorem chartTaylor {Ω : Domain (D + 1)} {U S : Set (Point D)}
    {ψ : Point D → Point (D + 1)} (hψ : BoundaryChart Ω U ψ) (hSU : S ⊆ U)
    {F : Point (D + 1) → Vec I} (hF : ContDiffOn ℝ ∞ (F ∘ ψ) U)
    (hS : Convex ℝ S) {y₀ y : Point D} (hy₀ : y₀ ∈ S) (hy : y ∈ S) (l : ℕ) {K : ℝ}
    (hK : ∀ z ∈ S, ‖iteratedFDeriv ℝ (l + 1) (F ∘ ψ) z‖ ≤ K) :
    ‖F (ψ y) - ∑ i ∈ Finset.range (l + 1),
        ((Nat.factorial i : ℝ))⁻¹ • iteratedFDeriv ℝ i (F ∘ ψ) y₀ (fun _ => y - y₀)‖ ≤
        K * ‖y - y₀‖ ^ (l + 1) := by
  have hs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : y₀ + t • (y - y₀) ∈ S := by
    have hh := hS hy₀ hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    convert hh using 1
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hh := KernelExpansion.taylor_segment hψ.isOpen hF y₀ (y - y₀)
    (fun t ht => hSU (hs t ht)) l (fun t ht => hK _ (hs t ht))
  rw [show y₀ + (y - y₀) = y by abel] at hh
  exact hh

end BoundaryLayers.Taylor
