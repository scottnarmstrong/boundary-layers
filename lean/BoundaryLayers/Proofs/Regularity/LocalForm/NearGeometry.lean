/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.LocalForm.Near
public import BoundaryLayers.Proofs.Regularity.LocalForm.Mode

/-! Uniform support and jet bounds for the centered profiles in the local form. -/

open Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BoundaryLayers.LocalForm

variable {D : ℕ}

public theorem padded_height {M : ℕ → ℝ} (j i : ℕ) (hij : i ≤ j) :
    M i ≤ 1 + ∑ k ∈ Finset.range (j + 1), |M k| :=
  (le_abs_self _).trans ((Finset.single_le_sum (fun k _ => abs_nonneg (M k))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hij))).trans (by linarith))

public theorem padded_height_pow {M : ℕ → ℝ} (j i : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) :
    M i ≤ (1 + ∑ k ∈ Finset.range (j + 1), |M k|) ^ i :=
  (padded_height j i hij).trans (by
    conv_lhs => rw [← pow_one (1 + ∑ k ∈ Finset.range (j + 1), |M k|)]
    apply pow_le_pow_right₀ _ hi
    linarith [Finset.sum_nonneg (s := Finset.range (j + 1)) (fun k _ => abs_nonneg (M k))])

public theorem padding_ge_one (M : ℕ → ℝ) (j : ℕ) :
    1 ≤ 1 + ∑ k ∈ Finset.range (j + 1), |M k| := by
  linarith [Finset.sum_nonneg (s := Finset.range (j + 1)) (fun k _ => abs_nonneg (M k))]

/-- The compact family of centered evaluation maps has uniformly bounded jets. -/
public theorem near_uniform_geometry {n : Point D → Point (D + 1)} {U S P : Set (Point D)}
    (hU : IsOpen U) (hn : ContDiffOn ℝ ∞ n U) (hu : ∀ a ∈ U, ‖n a‖ = 1)
    (hi : ∀ a ∈ U, Function.Injective (fderiv ℝ n a)) (hP : IsCompact P) (hPU : P ⊆ U)
    {φ : Point D → ℝ} (hφ : ContDiff ℝ ∞ φ) (hS : IsClosed S)
    (hφS : Function.support φ ⊆ S) :
    ∃ r > 0, r ≤ 1 ∧ ∃ A B C : ℕ → ℝ,
      (∀ j, 1 ≤ A j) ∧ (∀ j, 1 ≤ B j) ∧ (∀ j, 1 ≤ C j) ∧
      ∀ a ∈ P, ∀ e : Point D →ₗᵢ[ℝ] Point (D + 1),
        (∀ s, ⟪n a, e s⟫ = 0) →
        ∃ G : ModeGeometry (polarDomain (Point D)) U S (polarDomain (Point D)) A B C,
          G.x = (fun z => a + z.1 • z.2) ∧
          G.w = (fun z => (nearData n φ r (z, a, e.toContinuousLinearMap.adjoint)).1) ∧
          G.q = (fun z => (nearData n φ r (z, a, e.toContinuousLinearMap.adjoint)).2) ∧
          (∀ z ∈ polarDomain (Point D), z.1 ≤ r → z ∈ G.valid) ∧
          (∀ z ∈ G.valid, (a, z.1 • z.2) ∈ segmentDomain U ∧
            0 < ⟪n a, n (a + z.1 • z.2)⟫) ∧
          G.closedSupport = {z | z.1 ≤ r ∧ a + z.1 • z.2 ∈ S} := by
  obtain ⟨W, r, hW, hr, hr1, hstrip, hZ, hmem⟩ :=
    exists_center_strip hU hn hu hi hP hPU
  let L := Point (D + 1) →L[ℝ] Point D
  let H := (ℝ × Point D) × (Point D × L)
  let reorder : H → (Point D × Point D) × ℝ := fun p => ((p.2.1, p.1.2), p.1.1)
  let W' := reorder ⁻¹' W
  have hW' : IsOpen W' := hW.preimage (by dsimp [reorder]; fun_prop)
  let Aₛ : Set (Point D) := {s | (1 : ℝ) / 2 ≤ ‖s‖ ∧ ‖s‖ ≤ 2}
  let K := (Icc (-r) r ×ˢ Aₛ) ×ˢ (P ×ˢ Metric.closedBall (0 : L) 1)
  have hAs : IsCompact Aₛ := by
    have he : Aₛ = Metric.closedBall 0 2 ∩ {s | (1 : ℝ) / 2 ≤ ‖s‖} := by
      ext s
      simp [Aₛ, Metric.mem_closedBall, dist_zero_right, and_comm]
    rw [he]
    exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hK : IsCompact K := (isCompact_Icc.prod hAs).prod (hP.prod (isCompact_closedBall _ _))
  have hKW : K ⊆ W' := fun p hp =>
    hstrip (show reorder p ∈ (P ×ˢ Aₛ) ×ˢ Icc (-r) r from ⟨⟨hp.2.1, hp.1.2⟩, hp.1.1⟩)
  have hdata : ContDiffOn ℝ ∞ (nearData n φ r) W' :=
    nearData_contDiffOn hZ (fun z hz => (hmem z hz).2.2) hφ r
  let X : H → Point D := fun z => z.2.1 + z.1.1 • z.1.2
  have hX : ContDiff ℝ ∞ X := by dsimp [X]; fun_prop
  obtain ⟨mA, hmA⟩ := uniform_slice_jets hW' hK hKW hdata.fst
  obtain ⟨mB, hmB⟩ := uniform_slice_jets hW' hK hKW hdata.snd
  obtain ⟨mC, hmC⟩ := uniform_slice_jets hW' hK hKW hX.contDiffOn
  let pad (M : ℕ → ℝ) (j : ℕ) := 1 + ∑ i ∈ Finset.range (j + 1), |M i|
  refine ⟨r, hr, hr1, pad mA, pad mB, pad mC, padding_ge_one _, padding_ge_one _,
    padding_ge_one _, fun a ha e he => ?_⟩
  let l := e.toContinuousLinearMap.adjoint
  let p : (ℝ × Point D) → H := fun z => (z, a, l)
  let V := polarDomain (Point D) ∩ (p ⁻¹' W')
  let Vₛ : Set (ℝ × Point D) := {z | z.1 ≤ r ∧ X (p z) ∈ S}
  have hp : ContDiff ℝ ∞ p := by dsimp [p]; fun_prop
  have hpol : IsOpen (polarDomain (Point D)) :=
    isOpen_Ioi.prod ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
  have hl : l ∈ Metric.closedBall (0 : L) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, ContinuousLinearMap.adjoint.norm_map]
    exact e.toContinuousLinearMap.opNorm_le_bound zero_le_one fun s => by
      rw [LinearIsometry.coe_toContinuousLinearMap, e.norm_map, one_mul]
  have hk (z : ℝ × Point D) (hz : z ∈ polarDomain (Point D)) (hzr : z.1 ≤ r) : p z ∈ K := by
    exact ⟨⟨⟨show -r ≤ z.1 from by have h0 : 0 < z.1 := hz.1; linarith, hzr⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩, ⟨ha, hl⟩⟩
  have hv (z : ℝ × Point D) (hz : z ∈ polarDomain (Point D)) (hzr : z.1 ≤ r) : z ∈ V :=
    ⟨hz, hKW (hk z hz hzr)⟩
  have hwp : MapsTo p V W' := fun _ hz => hz.2
  have hsol (z : ℝ × Point D) (hz : z ∈ V) := hmem (reorder (p z)) hz.2
  let G : ModeGeometry (polarDomain (Point D)) U S (polarDomain (Point D))
      (pad mA) (pad mB) (pad mC) :=
    { valid := V
      closedSupport := Vₛ
      x := X ∘ p
      w := fun z => (nearData n φ r (p z)).1
      q := fun z => (nearData n φ r (p z)).2
      openValid := hpol.inter (hW'.preimage hp.continuous)
      closedSupp := (isClosed_le continuous_fst continuous_const).inter
        (hS.preimage (hX.continuous.comp hp.continuous))
      suppValid := fun z hz => hv z hz.1 hz.2.1
      xSmooth := (hX.comp hp).contDiffOn
      wSmooth := hdata.fst.comp hp.contDiffOn hwp
      qSmooth := hdata.snd.comp hp.contDiffOn hwp
      xValid := by
        intro z hz
        have hh := (hsol z hz).1 1 ⟨zero_le_one, le_rfl⟩
        simpa [X, p, reorder] using hh
      xSupp := fun _ hz => hz.2.2
      qValid := by
        intro z hz
        apply capEval_mem (hu a (hPU ha)) he hz.1.1 (hsol z hz).2.2
        simp [p, reorder, centerVector, project, inner_sub_right, real_inner_smul_right, hu a (hPU ha)]
      wZero := by
        intro z hz hzs
        by_cases hrz : z.1 ≤ r
        · have hyS : X (p z) ∉ S := fun h => hzs ⟨hrz, h⟩
          have hφ0 : φ (X (p z)) = 0 := Function.notMem_support.mp (fun h => hyS (hφS h))
          change φ (X (p z)) * _ * _ = 0
          rw [hφ0, zero_mul, zero_mul]
        · have hcut := radialCutoff_zero hr (pow_le_pow_left₀ hr.le (le_of_not_ge hrz) 2)
          simp [nearData, p, hcut]
      wBound := fun j i hij z hz =>
        (hmA i (p z) (hk z hz.1 hz.2.1)).trans (padded_height j i hij)
      qBound := fun j i hi hij z hz =>
        (hmB i (p z) (hk z hz.1 hz.2.1)).trans (padded_height_pow j i hi hij)
      xBound := fun j i hi hij z hz =>
        (hmC i (p z) (hk z hz.1 hz.2.1)).trans (padded_height_pow j i hi hij) }
  exact ⟨G, rfl, rfl, rfl, hv, fun z hz => ⟨(hsol z hz).1, (hsol z hz).2.1⟩, rfl⟩

end BoundaryLayers.LocalForm
