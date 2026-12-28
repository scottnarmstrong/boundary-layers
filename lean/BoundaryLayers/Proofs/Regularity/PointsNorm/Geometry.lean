/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Kernel
import all BoundaryLayers.Proofs.Regularity.Points.Geometry
import BoundaryLayers.Proofs.Regularity.LocalForm.Geometry
import all BoundaryLayers.Proofs.Regularity.LocalForm.Integral
public import BoundaryLayers.Defs.Regularity.Tail
import BoundaryLayers.Proofs.Regularity.KernelExpansion.Taylor

/-! Inverse normal coordinates. -/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers.PointsNorm

variable {D : ℕ}

/-- The radial normal map has a smooth inverse on the radial image of an open subchart. -/
public theorem chart_radial_inverse {Ω : Domain (D + 1)} {U W : Set (Point D)}
    {ψ : Point D → Point (D + 1)} (hψ : BoundaryChart Ω U ψ) (hW : IsOpen W) (hWU : W ⊆ U) :
    ∃ V : Set (Point (D + 1)), ∃ X : Point (D + 1) → Point D,
      IsOpen V ∧ ContDiffOn ℝ ∞ X V ∧ MapsTo X V W ∧
      (∀ w ∈ V, ‖w‖ = 1 → Ω.normal (ψ (X w)) = w) ∧
      ∀ a ∈ W, ∀ s : ℝ, 0 < s → s • Ω.normal (ψ a) ∈ V ∧ X (s • Ω.normal (ψ a)) = a := by
  classical
  let n := Ω.normal ∘ ψ
  let V := {w : Point (D + 1) | ∃ a ∈ W, ∃ s : ℝ, 0 < s ∧ w = s • n a}
  let X := fun w => if h : w ∈ V then h.choose else 0
  obtain ⟨hn, hinj, hunit, hder⟩ := LocalForm.chartNormal_facts hψ
  have solve {a : Point D} (ha : a ∈ W) {s : ℝ} (hs : 0 < s) {w} (hw : w = s • n a) :
      X w = a := by
    have hv : w ∈ V := ⟨a, ha, s, hs, hw⟩
    dsimp only [X]
    rw [dite_eq_left hv]
    obtain ⟨ha', t, ht, he⟩ := hv.choose_spec
    have ht' : s = t := by
      calc
        s = ‖w‖ := by rw [hw, norm_smul, Real.norm_of_nonneg hs.le, show ‖n a‖ = 1 from hunit _ (hWU ha), mul_one]
        _ = t := by rw [he, norm_smul, Real.norm_of_nonneg ht.le, show ‖n hv.choose‖ = 1 from hunit _ (hWU ha'),
            mul_one]
    apply hinj (hWU ha') (hWU ha)
    have hs' : s • n hv.choose = s • n a := by rw [ht', ← he, hw, ht']
    exact (smul_right_inj hs.ne').mp hs'
  have hlocal {a : Point D} (ha : a ∈ W) {s : ℝ} (hs : 0 < s) :
      V ∈ 𝓝 (s • n a) ∧ ContDiffAt ℝ ∞ X (s • n a) := by
    obtain ⟨J, hJ, _, hJe⟩ := PointExpansion.local_radial_inverse hW (hn.mono hWU)
      (fun a ha => hunit a (hWU ha)) (fun a ha => hder a (hWU ha)) ha hs
    refine ⟨hJe.mono ?_, (contDiffAt_snd.comp _ hJ).congr_of_eventuallyEq ?_⟩
    · exact fun w ⟨hr, hw, he⟩ => ⟨(J w).2, hw, (J w).1, hr, he⟩
    · exact hJe.mono fun w ⟨hr, hw, he⟩ => solve hw hr he
  refine ⟨V, X, isOpen_iff_mem_nhds.mpr ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨a, ha, s, hs, rfl⟩
    exact (hlocal ha hs).1
  · rintro _ ⟨a, ha, s, hs, rfl⟩
    exact (hlocal ha hs).2.contDiffWithinAt
  · intro w hw
    dsimp only [X]
    rw [dite_eq_left hw]
    exact hw.choose_spec.1
  · intro w hw hnw
    obtain ⟨a, ha, s, hs, rfl⟩ := hw
    have hs1 : s = 1 := by
      rw [norm_smul, Real.norm_of_nonneg hs.le, show ‖n a‖ = 1 from hunit _ (hWU ha), mul_one] at hnw
      exact hnw
    subst s
    rw [one_smul, solve ha one_pos (one_smul ℝ (n a)).symm]
    rfl
  · exact fun a ha s hs => ⟨⟨a, ha, s, hs, rfl⟩, solve ha hs rfl⟩

private theorem joint_last_jet {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {O : Set (E × ℝ)} (hO : IsOpen O)
    {G : E × ℝ → F} (hG : ContDiffOn ℝ ∞ G O) (j : ℕ) :
    ContinuousOn (fun p => iteratedFDeriv ℝ j (fun t => G (p.1,t)) p.2) O := by
  let swap : ℝ × E →L[ℝ] E × ℝ :=
    (ContinuousLinearEquiv.prodComm ℝ ℝ E).toContinuousLinearMap
  let U := swap ⁻¹' O
  let f := G ∘ swap
  have hU : IsOpen U := hO.preimage swap.continuous
  have hf : ContDiffOn ℝ ∞ f U := hG.comp swap.contDiff.contDiffOn (mapsTo_preimage _ _)
  let swap' : E × ℝ →L[ℝ] ℝ × E :=
    (ContinuousLinearEquiv.prodComm ℝ E ℝ).toContinuousLinearMap
  have hmap : MapsTo swap' O U := fun p hp => hp
  let L := ContinuousLinearMap.inl ℝ ℝ E
  let A := ContinuousMultilinearMap.compContinuousLinearMapL (F := F) (fun _ : Fin j => L)
  have hjet : ContinuousOn (iteratedFDeriv ℝ j f) U :=
    ContinuousOn.continuousOn_iteratedFDeriv hf hU (by simp)
  have h := (A.continuous.comp_continuousOn hjet).comp swap'.continuous.continuousOn hmap
  refine h.congr fun p hp => ?_
  exact KernelExpansion.slice_eq hU hf p.2 p.1 (hmap hp) j

private theorem compact_deriv_strip {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {O P : Set (E × ℝ)} (hO : IsOpen O)
    {G : E × ℝ → F} (hG : ContDiffOn ℝ ∞ G O) (hP : IsCompact P) (hPO : P ⊆ O) :
    ∃ B : ℕ → ℝ, (∀ j, 1 ≤ B j) ∧
      ∀ j p, p ∈ P → ‖iteratedFDeriv ℝ j (fun t => G (p.1,t)) p.2‖ ≤ B j := by
  have hb (j : ℕ) : ∃ M ≥ 1, ∀ p ∈ P,
      ‖iteratedFDeriv ℝ j (fun t => G (p.1,t)) p.2‖ ≤ M := by
    obtain ⟨M,hM⟩ := hP.bddAbove_image ((joint_last_jet hO hG j).norm.mono hPO)
    exact ⟨max 1 M, le_max_left _ _, fun _ hp => (hM (mem_image_of_mem _ hp)).trans (le_max_right _ _)⟩
  choose B hB hbound using hb
  exact ⟨B, hB, hbound⟩

/-- Uniform smooth chart paths above the near-normal parametrization. -/
public theorem chart_paths {Ω : Domain (D + 1)} {U S T : Set (Point D)}
    {ψ : Point D → Point (D + 1)} (hψ : BoundaryChart Ω U ψ)
    (hS : IsCompact S) (hTU : T ⊆ U) (hST : S ⊆ interior T) :
    ∃ δ > 0, ∃ B : ℕ → ℝ, (∀ j, 1 ≤ B j) ∧
      ∃ (Y : Point D × Point (D + 1) → ℝ → Point D) (O : Set ((Point D × Point (D + 1)) × ℝ)),
        IsOpen O ∧ ContDiffOn ℝ ∞ (fun p => Y p.1 p.2) O ∧
        (∀ p ∈ O, Y p.1 p.2 ∈ interior T) ∧
        (∀ a ∈ S, ∀ w, ‖w‖ = 1 → ∀ t ∈ Icc (-δ) δ,
          ((a,w),t) ∈ O ∧ ∀ j, ‖iteratedFDeriv ℝ j (Y (a,w)) t‖ ≤ B j) ∧
        (∀ a ∈ S, ∀ w, Y (a,w) 0 = a) ∧
        (∀ p ∈ O, ‖nearPoint (Ω.normal (ψ p.1.1)) p.1.2 p.2‖ = 1 →
          Ω.normal (ψ (Y p.1 p.2)) = nearPoint (Ω.normal (ψ p.1.1)) p.1.2 p.2) ∧
        ∀ a ∈ S, ∀ w t, ∀ y ∈ S, Ω.normal (ψ y) = nearPoint (Ω.normal (ψ a)) w t →
          Y (a,w) t = y := by
  let n := Ω.normal ∘ ψ
  have hWU : interior T ⊆ U := interior_subset.trans hTU
  obtain ⟨V, X, hV, hX, hXW, hXn, hXeq⟩ := chart_radial_inverse hψ isOpen_interior hWU
  let F (p : (Point D × Point (D + 1)) × ℝ) := nearPoint (n p.1.1) p.1.2 p.2
  let Q := (U ×ˢ (univ : Set (Point (D + 1)))) ×ˢ Ioo (-1 : ℝ) 1
  have hQ : IsOpen Q := (hψ.isOpen.prod isOpen_univ).prod isOpen_Ioo
  have hF : ContDiffOn ℝ ∞ F Q := by
    have hn := (LocalForm.chartNormal_facts hψ).1
    have hbase : ContDiffOn ℝ ∞ (fun p : (Point D × Point (D + 1)) × ℝ => n p.1.1) Q :=
      hn.comp contDiff_fst.fst.contDiffOn fun _ hp => hp.1.1
    have hrad : ContDiffOn ℝ ∞ (fun p : (Point D × Point (D + 1)) × ℝ => √(1 - p.2 ^ 2)) Q :=
      (contDiffOn_const.sub (contDiff_snd.pow 2).contDiffOn).sqrt fun p hp => by
        have h := hp.2
        change -1 < p.2 ∧ p.2 < 1 at h
        nlinarith [mul_pos (show 0 < 1 - p.2 by linarith) (show 0 < 1 + p.2 by linarith)]
    exact hrad.smul hbase |>.add (contDiff_snd.smul contDiff_fst.snd).contDiffOn
  let O := Q ∩ F ⁻¹' V
  have hO : IsOpen O := hF.continuousOn.isOpen_inter_preimage hQ hV
  let P := S ×ˢ {w : Point (D + 1) | ‖w‖ = 1}
  have hsp : IsCompact {w : Point (D + 1) | ‖w‖ = 1} := by
    have h : {w : Point (D + 1) | ‖w‖ = 1} = Metric.sphere 0 1 := by ext; simp
    rw [h]
    exact isCompact_sphere _ _
  have hP := hS.prod hsp
  have hzero (a : Point D) (w : Point (D + 1)) : F ((a,w),0) = n a := by
    simp [F, nearPoint]
  have h0 : P ×ˢ ({0} : Set ℝ) ⊆ O := by
    rintro ⟨⟨a,w⟩, t⟩ ⟨ha, ht⟩
    have ht' : t = 0 := ht
    subst t
    refine ⟨⟨⟨hWU (hST ha.1), mem_univ _⟩, by norm_num⟩, ?_⟩
    change F ((a,w),0) ∈ V
    rw [hzero]
    simpa [n] using (hXeq a (hST ha.1) 1 one_pos).1
  obtain ⟨δ, hδ, hstrip⟩ := LocalForm.compact_radius_strip hP hO h0
  let Y := fun (p : Point D × Point (D + 1)) t => X (F (p,t))
  have hY : ContDiffOn ℝ ∞ (X ∘ F) O := hX.comp (hF.mono inter_subset_left) inter_subset_right
  obtain ⟨B, hB, hbound⟩ := compact_deriv_strip hO hY (hP.prod isCompact_Icc) hstrip
  refine ⟨δ, hδ, B, hB, Y, O, hO, hY, fun _ hp => hXW hp.2, ?_, ?_, ?_, ?_⟩
  · intro a ha w hw t ht
    have hp : ((a,w),t) ∈ P ×ˢ Icc (-δ) δ := ⟨⟨ha,hw⟩,ht⟩
    refine ⟨hstrip hp, fun j => ?_⟩
    exact hbound j ((a,w),t) hp
  · intro a ha w
    change X (F ((a,w),0)) = a
    rw [hzero]
    simpa [n] using (hXeq a (hST ha) 1 one_pos).2
  · exact fun p hp h => hXn _ hp.2 h
  · intro a _ w t y hy he
    change X (F ((a,w),t)) = y
    rw [show F ((a,w),t) = n y from he.symm]
    simpa [n] using (hXeq y (hST hy) 1 one_pos).2

end BoundaryLayers.PointsNorm
