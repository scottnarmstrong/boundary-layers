/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.LayerCalculus.Defect
public import BoundaryLayers.Proofs.Expansion.HalfBasics.Unique

/-! Uniqueness of one step of the recursion, from uniqueness in the half-space. -/

open MeasureTheory Set Filter Metric
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.LayerCalculus

variable {d m : ℕ} {Ω : SmoothDomain d} {col : Collar Ω} {A : Coeff d m} {ε : ℝ} {ν : Point d}

/-- The phase and depth variables at a fixed slow point. -/
private def slice (p : Point d) (w : Point d × ℝ) : Point d × Point d × ℝ := (p, w)

private theorem hasFDerivAt_slice (p : Point d) (w : Point d × ℝ) :
    HasFDerivAt (slice p) ((0 : Point d × ℝ →L[ℝ] Point d).prod (ContinuousLinearMap.id ℝ _)) w :=
  (hasFDerivAt_const p w).prodMk (hasFDerivAt_id w)

private theorem phaseD_slice {p : Point d} {F : LayerField d m} {w : Point d × ℝ} (i : Fin d)
    (hF : DifferentiableAt ℝ F (p, w)) :
    phaseD ν i (fun v => F (p, v)) w = frozenD ν i F (p, w) := by
  have h := (show HasFDerivAt F (fderiv ℝ F (p, w)) (slice p w) from hF.hasFDerivAt).comp w
    (hasFDerivAt_slice p w)
  unfold phaseD frozenD
  change fderiv ℝ (F ∘ slice p) w _ = _
  rw [h.fderiv]
  rfl

private theorem smoothNear_slice {p : Point d} (hp : p ∈ col.region) {F : LayerField d m}
    (hF : SmoothNear (layerSet col) F) : SmoothNear (cylinder d) (fun v => F (p, v)) := by
  obtain ⟨U, hU, hSU, hu⟩ := hF
  have hc : ContDiff ℝ ∞ (slice (d := d) p) := contDiff_const.prodMk contDiff_id
  exact ⟨slice p ⁻¹' U, hU.preimage hc.continuous, fun w hw => hSU ⟨hp, hw⟩,
    hu.comp hc.contDiffOn fun _ h => h⟩

public theorem _root_.BoundaryLayers.Expansion.LayerUnique.proof : Expansion.LayerUnique.Stmt := by
  intro d m Ω col ell A hd hA sA ε ν hν h h' Z₀ Z₀' Q₀ Q₀' W Z W' Z' Q Q' b b' hh sZ sZ' hZ hQ L L'
  have foot_mem : ∀ z ∈ layerSet col, (col.foot z.1, z.2) ∈ layerSet col := fun z hz => footMap_mem col hz
  have hdef : ∀ z ∈ layerSet col, ∀ j, defect col ε ν j Z₀ z = defect col ε ν j Z₀' z := by
    intro z hz j
    simp only [defect, fderiv_eq_of_eqOn col sZ sZ' hZ (foot_mem z hz)]
  have hflux : ∀ i, ∀ z ∈ layerSet col, Q i z - Q' i z =
      act (A z.2.1) (fun j => frozenD ν j W z - frozenD ν j W' z) i := by
    intro i z hz
    rw [L.flux z i, L'.flux z i]
    refine PiLp.ext fun α => ?_
    simp only [act, vec, PiLp.sub_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => ?_
    rw [hdef z hz j]
    simp only [PiLp.add_apply]
    ring
  -- derivatives of the sources at positive depth
  have hsource : ∀ i, ∀ z ∈ layerSet col, 0 < z.2.2 →
      defect col ε ν i (Q₀ i) z = defect col ε ν i (Q₀' i) z := by
    intro i z hz ht
    have hop : IsOpen (col.region ×ˢ ((univ : Set (Point d)) ×ˢ Ioi (0 : ℝ))) :=
      isOpen_thickening.prod (isOpen_univ.prod isOpen_Ioi)
    have he : Q₀ i =ᶠ[𝓝 (col.foot z.1, z.2)] Q₀' i := by
      filter_upwards [hop.mem_nhds ⟨(foot_mem z hz).1, mem_univ _, ht⟩] with w hw
      exact hQ i ⟨hw.1, le_of_lt hw.2.2⟩
    simp only [defect, he.fderiv_eq]
  -- smoothness of the flux
  have hQs : ∀ (V Z₁ : LayerField d m), SmoothNear (layerSet col) V →
      SmoothNear (layerSet col) Z₁ → ∀ R : Fin d → LayerField d m,
      (∀ z i, R i z = act (A z.2.1) (fun j => frozenD ν j V z + defect col ε ν j Z₁ z) i) →
      ∀ i, ∀ z ∈ layerSet col, DifferentiableAt ℝ (R i) z := by
    intro V Z₁ sV sZ₁ R hR i z hz
    have hG : ∀ j, DifferentiableAt ℝ (fun w => frozenD ν j V w + defect col ε ν j Z₁ w) z := fun j => by
      have h1 : SmoothNear (layerSet col) (frozenD ν j V) := sV.fderiv_apply (0, basis j, -ν j)
      exact ((h1.contDiffAt_infty hz).differentiableAt (by simp)).add
        (((smoothNear_defect col sZ₁ ε ν j).contDiffAt_infty hz).differentiableAt (by simp))
    have hAd : ∀ j α β, DifferentiableAt ℝ (fun w : Point d × Point d × ℝ => A w.2.1 i j α β) z :=
      fun j α β => (((sA.2 i j α β).differentiable (by simp)) z.2.1).comp z
        (differentiableAt_snd.fst)
    have e : R i = fun w => act (A w.2.1) (fun j => frozenD ν j V w + defect col ε ν j Z₁ w) i :=
      funext fun w => hR w i
    rw [e]
    refine (differentiableAt_piLp 2).2 fun α => ?_
    change DifferentiableAt ℝ (fun w => ∑ j, ∑ β,
      A w.2.1 i j α β * (frozenD ν j V w + defect col ε ν j Z₁ w) β) z
    refine DifferentiableAt.fun_sum fun j _ => DifferentiableAt.fun_sum fun β _ => (hAd j α β).mul ?_
    exact (differentiableAt_piLp 2).1 (hG j) β
  have hW : EqOn W W' (layerSet col) := by
    rintro ⟨p, y, t⟩ hz
    have hp : p ∈ col.region := hz.1
    set V : LiftFunction d m := fun v => W (p, v) - W' (p, v) with hV
    have hVs : SmoothNear (cylinder d) V := by
      obtain ⟨U, hU, hSU, hu⟩ := smoothNear_slice hp L.smooth
      obtain ⟨U', hU', hSU', hu'⟩ := smoothNear_slice hp L'.smooth
      exact ⟨U ∩ U', hU.inter hU', subset_inter hSU hSU',
        (hu.mono inter_subset_left).sub (hu'.mono inter_subset_right)⟩
    have hdiff : ∀ (F : LayerField d m), SmoothNear (layerSet col) F → ∀ w : Point d × ℝ, 0 ≤ w.2 →
        DifferentiableAt ℝ F (p, w) := fun F hF w hw =>
      (hF.contDiffAt_infty (show (p, w) ∈ layerSet col from ⟨hp, hw⟩)).differentiableAt (by simp)
    have hD : ∀ i (w : Point d × ℝ), 0 ≤ w.2 →
        phaseD ν i V w = frozenD ν i W (p, w) - frozenD ν i W' (p, w) := by
      intro i w hw
      rw [← phaseD_slice i (hdiff W L.smooth w hw), ← phaseD_slice i (hdiff W' L'.smooth w hw)]
      have h1 : DifferentiableAt ℝ (fun v => W (p, v)) w :=
        ((smoothNear_slice hp L.smooth).contDiffAt_infty (show w ∈ cylinder d from hw)).differentiableAt
          (by simp)
      have h2 : DifferentiableAt ℝ (fun v => W' (p, v)) w :=
        ((smoothNear_slice hp L'.smooth).contDiffAt_infty (show w ∈ cylinder d from hw)).differentiableAt
          (by simp)
      unfold phaseD
      rw [hV, fderiv_fun_sub h1 h2]
      rfl
    have hVsol : HalfSolution A ν 0 0 V := by
      refine ⟨hVs, fun s hs θ k => ?_, fun i => ?_, fun θ s hs => ?_, fun θ => ?_⟩
      · change W (p, θ + lattice k, s) - W' (p, θ + lattice k, s) = W (p, θ, s) - W' (p, θ, s)
        exact congrArg₂ (· - ·) (L.periodic p s θ k) (L'.periodic p s θ k)
      · refine (memLp_congr_ae ?_).mpr ((L.energy p hp i).sub (L'.energy p hp i))
        have : ∀ᵐ w ∂(cylinderMeasure d), 0 < w.2 := by
          unfold cylinderMeasure
          exact Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
        filter_upwards [this] with w hw
        exact hD i w hw.le
      · have hmem : (p, θ, s) ∈ layerSet col := ⟨hp, hs.le⟩
        have hflux' : ∀ i, (fun w => act (A w.1) (fun j => phaseD ν j V w) i + (0 : LiftFunction d m) w)
            =ᶠ[𝓝 (θ, s)] fun w => Q i (p, w) - Q' i (p, w) := by
          intro i
          filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hs] with w hw
          have hw' : (0 : ℝ) < w.2 := hw
          rw [hflux i (p, w) ⟨hp, hw'.le⟩, Pi.zero_apply, add_zero]
          congr 1
          exact funext fun j => hD j w hw'.le
        have hQd : ∀ i, DifferentiableAt ℝ (Q i) (p, θ, s) := fun i =>
          hQs W Z₀ L.smooth sZ Q L.flux i _ hmem
        have hQd' : ∀ i, DifferentiableAt ℝ (Q' i) (p, θ, s) := fun i =>
          hQs W' Z₀' L'.smooth sZ' Q' L'.flux i _ hmem
        have hterm : ∀ i, phaseD ν i
            (fun w => act (A w.1) (fun j => phaseD ν j V w) i + (0 : Fin d → LiftFunction d m) i w) (θ, s) =
            frozenD ν i (Q i) (p, θ, s) - frozenD ν i (Q' i) (p, θ, s) := by
          intro i
          have h1 : DifferentiableAt ℝ (fun v => Q i (p, v)) (θ, s) :=
            (hQd i).comp (θ, s) (hasFDerivAt_slice p (θ, s)).differentiableAt
          have h2 : DifferentiableAt ℝ (fun v => Q' i (p, v)) (θ, s) :=
            (hQd' i).comp (θ, s) (hasFDerivAt_slice p (θ, s)).differentiableAt
          rw [← phaseD_slice i (hQd i), ← phaseD_slice i (hQd' i)]
          unfold phaseD
          have h3 := (hflux' i).fderiv_eq (𝕜 := ℝ)
          change fderiv ℝ (fun w => act (A w.1) (fun j => phaseD ν j V w) i + (0 : LiftFunction d m) w)
            (θ, s) _ = _
          rw [h3, fderiv_fun_sub h1 h2]
          rfl
        simp only [hterm, Finset.sum_sub_distrib]
        rw [L.equation _ hmem hs, L'.equation _ hmem hs]
        simp only [hsource _ _ hmem hs, sub_self]
      · change W (p, θ, 0) - W' (p, θ, 0) = 0
        have hy : (p, θ) ∈ col.region ×ˢ (univ : Set (Point d)) := ⟨hp, mem_univ θ⟩
        rw [L.trace p hp θ, L'.trace p hp θ, hh hy, sub_self]
    have h0 : HalfSolution A ν 0 0 (0 : LiftFunction d m) := by
      have hz0 : ∀ i (w : Point d × ℝ), phaseD ν i (0 : LiftFunction d m) w = 0 := fun i w => by
        unfold phaseD
        rw [fderiv_zero]
        rfl
      refine ⟨⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩, fun _ _ _ _ => rfl,
        fun i => ?_, fun θ s _ => ?_, fun _ => rfl⟩
      · have : phaseD ν i (0 : LiftFunction d m) = 0 := funext (hz0 i)
        rw [this]
        exact MemLp.zero
      · refine Finset.sum_eq_zero fun i _ => ?_
        have : (fun w : Point d × ℝ => act (A w.1) (fun j => phaseD ν j (0 : LiftFunction d m) w) i +
            (0 : Fin d → LiftFunction d m) i w) = 0 := by
          funext w
          refine PiLp.ext fun α => ?_
          simp [act, vec, hz0]
        rw [this, hz0]
    have h := Expansion.HalfUnique.proof ell A hd hA sA ν hν 0 0 V 0 (fun _ =>
      ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩) hVsol h0
      (show (y, t) ∈ cylinder d from hz.2)
    exact sub_eq_zero.1 h
  have hb : EqOn b b' (col.region ×ˢ univ) := by
    rintro ⟨p, θ⟩ ⟨hp, -⟩
    refine tendsto_nhds_unique (L.tail p hp θ) ((L'.tail p hp θ).congr' ?_)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hW (show (p, θ - t • ν, t) ∈ layerSet col from ⟨hp, ht⟩)).symm
  refine ⟨hW, fun z hz => ?_, fun i z hz => ?_, hb⟩
  · obtain ⟨p, y, t⟩ := z
    rw [L.remainder, L'.remainder, hW hz, hb (show (p, y + t • ν) ∈ col.region ×ˢ (univ : Set (Point d)) from
      ⟨hz.1, mem_univ _⟩)]
  · rw [← sub_eq_zero, hflux i z hz]
    have : ∀ j, frozenD ν j W z - frozenD ν j W' z = 0 := fun j => by
      rw [sub_eq_zero]
      unfold frozenD
      rw [fderiv_eq_of_eqOn col L.smooth L'.smooth hW hz]
    refine PiLp.ext fun α => ?_
    simp [act, vec, this]

end BoundaryLayers.LayerCalculus
