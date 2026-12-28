/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.LocalForm.Far
public import BoundaryLayers.Proofs.Regularity.LocalForm.NearGeometry
public import Mathlib.Topology.Semicontinuity.Basic

/-! Uniform support and jet bounds for the smooth cap remainders in the local form. -/

open Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BoundaryLayers.LocalForm

variable {D : ℕ}

/-- The smooth cap remainder is supported where its projected radius is uniformly positive. -/
public theorem far_uniform_geometry {n : Point D → Point (D + 1)} {U S P : Set (Point D)}
    (hU : IsOpen U) (hn : ContDiffOn ℝ ∞ n U) (hu : ∀ a ∈ U, ‖n a‖ = 1)
    (hP : IsCompact P) (hS : IsCompact S) (hSU : S ⊆ U)
    {φ : Point D → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφS : Function.support φ ⊆ S)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ A B : ℕ → ℝ, (∀ j, 1 ≤ A j) ∧ (∀ j, 1 ≤ B j) ∧
      ∀ a ∈ P, ∀ t ∈ ({0, 1} : Set ℝ), ∀ (ν : Point (D + 1)), ‖ν‖ = 1 →
        ∀ e : Point D →ₗᵢ[ℝ] Point (D + 1), (∀ s, ⟪ν, e s⟫ = 0) →
        (∀ x ∈ S, (t = 0 ∨ r / 2 ≤ ‖x - a‖) → δ ≤ ‖n x - ν‖) →
        ∃ G : ModeGeometry (univ : Set (Point D)) U S (polarDomain (Point D)) A B (fun _ => 1),
          G.x = id ∧ G.valid = {x | x ∈ U ∧ 0 < ⟪ν, n x⟫ ∧ project ν (n x) ≠ 0} ∧
          G.w = (fun x => (farData n φ r (x, (ν, e.toContinuousLinearMap.adjoint), a, t)).1) ∧
          G.q = (fun x => (farData n φ r (x, (ν, e.toContinuousLinearMap.adjoint), a, t)).2) := by
  let L := Point (D + 1) →L[ℝ] Point D
  let H := Point D × ((Point (D + 1) × L) × (Point D × ℝ))
  let U' : Set H := U ×ˢ univ
  let Z : H → Point (D + 1) := fun p => project p.2.1.1 (n p.1)
  let W : Set H := {p | p.1 ∈ U ∧ Z p ≠ 0}
  have hU' : IsOpen U' := hU.prod isOpen_univ
  have hZ : ContDiffOn ℝ ∞ Z U' := by
    have hns : ContDiffOn ℝ ∞ (n ∘ Prod.fst) U' :=
      hn.comp contDiff_fst.contDiffOn (fun _ hp => hp.1)
    have hν : ContDiffOn ℝ ∞ (fun p : H => p.2.1.1) U' := by fun_prop
    exact hns.sub ((hν.inner ℝ hns).smul hν)
  have hW : IsOpen W := by
    have heq : W = U' ∩ Z ⁻¹' ({0}ᶜ : Set (Point (D + 1))) := by
      ext p
      exact ⟨fun h => ⟨⟨h.1, mem_univ _⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    rw [heq]
    exact hZ.continuousOn.isOpen_inter_preimage hU' isClosed_singleton.isOpen_compl
  let K₀ : Set H := S ×ˢ
    ((Metric.closedBall (0 : Point (D + 1)) 1 ×ˢ Metric.closedBall (0 : L) 1) ×ˢ (P ×ˢ Icc 0 1))
  let K : Set H := K₀ ∩ (fun p => ‖Z p‖) ⁻¹' Ici (δ / 2)
  have hK₀ : IsCompact K₀ := hS.prod (((isCompact_closedBall _ _).prod
    (isCompact_closedBall _ _)).prod (hP.prod isCompact_Icc))
  have hK₀U : K₀ ⊆ U' := fun _ h => ⟨hSU h.1, mem_univ _⟩
  have hK : IsCompact K :=
    ((hZ.continuousOn.norm.mono hK₀U).upperSemicontinuousOn.isCompact_inter_preimage_Ici hK₀ _)
  have hKW : K ⊆ W := by
    intro p hp
    refine ⟨hSU hp.1.1, norm_pos_iff.mp ?_⟩
    exact (half_pos hδ).trans_le hp.2
  have hdata : ContDiffOn ℝ ∞ (farData n φ r) W := farData_contDiffOn hU hn hφ r
  obtain ⟨ma, hma⟩ := uniform_slice_jets hW hK hKW hdata.fst
  obtain ⟨mb, hmb⟩ := uniform_slice_jets hW hK hKW hdata.snd
  let pad (M : ℕ → ℝ) (j : ℕ) := 1 + ∑ i ∈ Finset.range (j + 1), |M i|
  refine ⟨pad ma, pad mb, padding_ge_one _, padding_ge_one _,
    fun a ha t ht ν hν e he hsep => ?_⟩
  let l := e.toContinuousLinearMap.adjoint
  let p : Point D → H := fun y => (y, (ν, l), a, t)
  have hp : ContDiff ℝ ∞ p := by dsimp [p]; fun_prop
  let V := {x | x ∈ U ∧ 0 < ⟪ν, n x⟫ ∧ project ν (n x) ≠ 0}
  let S' := (S ∩ (fun x => ⟪ν, n x⟫) ⁻¹' Ici (1 / 2)) ∩
    {x | t = 0 ∨ r / 2 ≤ ‖x - a‖}
  have hV : IsOpen V := by
    have h₁ : IsOpen (U ∩ (fun x => ⟪ν, n x⟫) ⁻¹' Ioi 0) :=
      (continuousOn_const.inner hn.continuousOn).isOpen_inter_preimage hU
      (isOpen_Ioi (a := (0 : ℝ)))
    have h₂ : IsOpen (p ⁻¹' W) := hW.preimage hp.continuous
    have heq : V = (U ∩ (fun x => ⟪ν, n x⟫) ⁻¹' Ioi 0) ∩ p ⁻¹' W := by
      ext x
      change (x ∈ U ∧ 0 < ⟪ν, n x⟫ ∧ project ν (n x) ≠ 0) ↔
        (x ∈ U ∧ 0 < ⟪ν, n x⟫) ∧ (x ∈ U ∧ project ν (n x) ≠ 0)
      tauto
    rw [heq]
    exact h₁.inter h₂
  have hS' : IsClosed S' := by
    have hinner : ContinuousOn (fun x => ⟪ν, n x⟫) S :=
      continuousOn_const.inner (hn.continuousOn.mono hSU)
    refine ((hinner.upperSemicontinuousOn.isCompact_inter_preimage_Ici hS _).inter_right ?_).isClosed
    by_cases ht0 : t = 0
    · simp [ht0]
    · simpa [ht0] using isClosed_le (g := fun x : Point D => ‖x - a‖)
        continuous_const (by fun_prop)
  have hl : l ∈ Metric.closedBall (0 : L) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, ContinuousLinearMap.adjoint.norm_map]
    exact e.toContinuousLinearMap.opNorm_le_bound zero_le_one fun s => by
      rw [LinearIsometry.coe_toContinuousLinearMap, e.norm_map, one_mul]
  have hKp (y : Point D) (hy : y ∈ S') : p y ∈ K := by
    have hyS := hy.1.1
    have hpos : 0 < ⟪ν, n y⟫ := lt_of_lt_of_le (by norm_num) hy.1.2
    have htan := dist_le_project_radius hν (hu y (hSU hyS)) he hpos
    have hgt := hsep y hyS hy.2
    refine ⟨⟨hyS, ⟨?_, hl⟩, ha, ?_⟩, ?_⟩
    · simp [p, Metric.mem_closedBall, dist_zero_right, hν]
    · change t ∈ Icc (0 : ℝ) 1
      rcases ht with ht | ht
      · rw [show t = 0 from ht]
        exact ⟨le_rfl, zero_le_one⟩
      · rw [show t = 1 from ht]
        exact ⟨zero_le_one, le_rfl⟩
    · change δ / 2 ≤ ‖project ν (n y)‖
      linarith
  have hwp : MapsTo p V W := fun _ h => ⟨h.1, h.2.2⟩
  let G : ModeGeometry (univ : Set (Point D)) U S (polarDomain (Point D))
      (pad ma) (pad mb) (fun _ => 1) :=
    { valid := V
      closedSupport := S'
      x := id
      w := fun x => (farData n φ r (p x)).1
      q := fun x => (farData n φ r (p x)).2
      openValid := hV
      closedSupp := hS'
      suppValid := fun x hx =>
        ⟨(hKW (hKp x hx.2)).1, lt_of_lt_of_le (by norm_num) hx.2.1.2, (hKW (hKp x hx.2)).2⟩
      xSmooth := contDiff_id.contDiffOn
      wSmooth := hdata.fst.comp hp.contDiffOn hwp
      qSmooth := hdata.snd.comp hp.contDiffOn hwp
      xValid := fun _ hx => hx.1
      xSupp := fun _ hx => hx.2.1.1
      qValid := by
        intro x hx
        apply capEval_mem hν he zero_lt_one hx.2.2
        simp [project, inner_sub_right, real_inner_smul_right, hν]
      wZero := by
        intro x hx hxS'
        by_cases hxS : x ∈ S
        · by_cases hpos : 1 / 2 ≤ ⟪ν, n x⟫
          · have hncut : ¬ (t = 0 ∨ r / 2 ≤ ‖x - a‖) := fun h => hxS' ⟨⟨hxS, hpos⟩, h⟩
            have ht1 : t = 1 := by
              rcases ht with h | h
              · exact False.elim (hncut (Or.inl h))
              · exact h
            have hrx : ‖x - a‖ ≤ r / 2 := le_of_not_ge fun h => hncut (Or.inr h)
            have hχ := radialCutoff_one hr (pow_le_pow_left₀ (norm_nonneg _) hrx 2)
            simp [farData, p, ht1, hχ]
          · have hχ := Real.smoothTransition.zero_of_nonpos
              (show 4 * ⟪ν, n x⟫ - 2 ≤ 0 by linarith [le_of_not_ge hpos])
            simp [farData, p, hχ]
        · have hφx : φ x = 0 := Function.notMem_support.mp fun h => hxS (hφS h)
          simp [farData, p, hφx]
      wBound := fun j i hij x hx => (hma i (p x) (hKp x hx.2)).trans (padded_height j i hij)
      qBound := fun j i hi hij x hx => (hmb i (p x) (hKp x hx.2)).trans (padded_height_pow j i hi hij)
      xBound := by
        intro j i hi hij x hx
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        rw [← norm_iteratedFDeriv_fderiv, one_pow]
        have hdr : fderiv ℝ (id : Point D → Point D) =
            fun _ => ContinuousLinearMap.id ℝ (Point D) := funext fun _ => fderiv_id
        rw [hdr]
        cases k with
        | zero => simpa [norm_iteratedFDeriv_zero] using
            (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Point D))
        | succ k => simp [iteratedFDeriv_succ_const] }
  exact ⟨G, rfl, rfl, rfl, rfl⟩

end BoundaryLayers.LocalForm
