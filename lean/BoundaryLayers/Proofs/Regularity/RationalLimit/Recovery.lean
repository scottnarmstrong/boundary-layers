/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lift.Recover
public import BoundaryLayers.Statements.Regularity.Tail
import all BoundaryLayers.Proofs.Lift.Reconstruction.Main
import BoundaryLayers.Proofs.Regularity.RationalLimit.Spectra
import BoundaryLayers.Proofs.Regularity.RationalLimit.Geometry
import BoundaryLayers.Proofs.Regularity.Interpolation.Separation
import all BoundaryLayers.Proofs.Phase.MovingCalculusAndModalGreen.MovingCalculus
import all BoundaryLayers.Proofs.Lift.ForcedProfiles.ForcedProfiles
import BoundaryLayers.Proofs.Cell.FourierNorms.Synthesis
import BoundaryLayers.Proofs.Cell.FourierNorms.Main
import BoundaryLayers.Proofs.Cell.Fourier.Main

/-! Phase recovery at a rational normal. -/

open MeasureTheory Set Filter
open scoped ContDiff BigOperators ENNReal Topology

noncomputable section

namespace BoundaryLayers.RationalLimit

variable {d m : ℕ}

private theorem projected_primitive_with_gap (hSynth : TorusFourierSynthesis.Stmt)
    (n : Point d) (S : Fin d → Point d → ℂ)
    {γ : ℝ} (hγ : 0 < γ)
    (hgap : ∀ k : PhaseMode d, project n (lattice k) ≠ 0 → γ ≤ ‖project n (lattice k)‖)
    (hS : ∀ i, TorusSmooth (S i)) (hm : ∀ i k, project n (lattice k) = 0 → cellCoeff (S i) k = 0)
    (hc : ∀ i j x, fderiv ℝ (S j) x (project n (basis i)) =
      fderiv ℝ (S i) x (project n (basis j))) :
    ∃ v : Point d → ℂ, TorusSmooth v ∧ average v = 0 ∧
      ∀ i x, fderiv ℝ v x (project n (basis i)) = S i x := by
  classical
  let b := fun i k => cellCoeff (S i) k
  let p := fun k => project n (lattice k)
  let C : ℂ := ((2 * Real.pi : ℝ) : ℂ) * Complex.I
  let a := fun k => if p k = 0 then 0 else
    (∑ i, (p k i : ℂ) * b i k) / (C * (‖p k‖ ^ 2 : ℝ))
  have hc' (i j : Fin d) (k : Fin d → ℤ) :
      cellSymbol k (project n (basis i)) * b j k =
        cellSymbol k (project n (basis j)) * b i k := by
    rw [← TorusFourierDerivative.proof d (S j) (hS j), ← TorusFourierDerivative.proof d (S i) (hS i)]
    exact congrArg (fun f => cellCoeff f k) (funext (hc i j))
  have hCn : ‖C‖ = 2 * Real.pi := by simp [C, abs_of_pos Real.pi_pos]
  have hC : C ≠ 0 := norm_pos_iff.mp (by rw [hCn]; positivity)
  have hmult (i : Fin d) (k : Fin d → ℤ) : cellSymbol k (project n (basis i)) * a k = b i k := by
    by_cases hk : p k = 0
    · have hzero : a k = 0 := ite_eq_left hk
      rw [hzero, mul_zero]
      exact (hm i k hk).symm
    have hp : 0 < ‖p k‖ := norm_pos_iff.mpr hk
    have hsq : (∑ j, (p k j : ℂ) * (p k j : ℂ)) = (‖p k‖ ^ 2 : ℝ) := by
      have hR : (∑ j, p k j * p k j) = ‖p k‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp [Real.norm_eq_abs, sq_abs, ← pow_two]
      exact_mod_cast hR
    have hpb (j : Fin d) : (p k i : ℂ) * b j k = (p k j : ℂ) * b i k := by
      apply mul_left_cancel₀ hC
      have he := hc' i j k
      rw [symbol_proj, symbol_proj] at he
      change (C * (p k i : ℂ)) * b j k = (C * (p k j : ℂ)) * b i k at he
      simpa only [mul_assoc] using he
    have hak : a k = (∑ j, (p k j : ℂ) * b j k) / (C * (‖p k‖ ^ 2 : ℝ)) := ite_eq_right hk
    rw [hak, symbol_proj, ← mul_div_assoc]
    apply (div_eq_iff (mul_ne_zero hC (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hp).ne'))).mpr
    calc
      _ = C * (∑ j, (p k j : ℂ) * ((p k i : ℂ) * b j k)) := by
        rw [mul_assoc, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by ring
      _ = b i k * (C * (‖p k‖ ^ 2 : ℝ)) := by
        simp_rw [hpb, ← mul_assoc, ← Finset.sum_mul, hsq]
        ring
  have hbound (k : Fin d → ℤ) : ‖a k‖ ≤ γ⁻¹ * ∑ i, ‖b i k‖ := by
    by_cases hk : p k = 0
    · rw [show a k = 0 from ite_eq_left hk, norm_zero]
      positivity
    have hp : 0 < ‖p k‖ := norm_pos_iff.mpr hk
    have hb := inv_anti₀ hγ (hgap k hk)
    have hC1 : 1 ≤ 2 * Real.pi := by linarith [Real.one_le_pi_div_two]
    have hnum : ‖∑ i, (p k i : ℂ) * b i k‖ ≤ ‖p k‖ * ∑ i, ‖b i k‖ := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (p k) i) (norm_nonneg _)
    simp only [a, ite_eq_right hk, norm_div, norm_mul, hCn, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg ‖p k‖)]
    calc
      _ ≤ (‖p k‖ * ∑ i, ‖b i k‖) / ‖p k‖ ^ 2 :=
        (div_le_div_of_nonneg_right hnum (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hp)
            (le_mul_of_one_le_left (sq_nonneg _) hC1))
      _ = ‖p k‖⁻¹ * ∑ i, ‖b i k‖ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hb (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have ha (r : ℕ) : Summable (fun k => cellWeight k ^ r * ‖a k‖) := by
    have hs (i : Fin d) : Summable (fun k => cellWeight k ^ r * ‖b i k‖) := by
      obtain ⟨M, _, hM⟩ := (TorusSmoothData.proof d (S i) (hS i)).2 (r + d + 2)
      obtain ⟨B, _, hB⟩ := TorusFourierDecay.proof d r
      exact (hB (S i) M (hS i) hM).1
    apply Summable.of_nonneg_of_le (fun k => by unfold cellWeight; positivity)
      (f := fun k => γ⁻¹ * ∑ i, cellWeight k ^ r * ‖b i k‖)
    · intro k
      rw [← Finset.mul_sum]
      convert mul_le_mul_of_nonneg_left (hbound k) (show 0 ≤ cellWeight k ^ r by unfold cellWeight; positivity)
        using 1
      ring
    · exact (hasSum_sum (fun i _ => (hs i).hasSum)).summable.mul_left _
  let v := fun x : Point d => ∑' k, a k * cellCharacter k x
  obtain ⟨hv, hcV, _⟩ := hSynth d a ha
  refine ⟨v, hv, ?_, ?_⟩
  · have he : cellCoeff v 0 = a 0 := hcV 0
    have hp0 : p 0 = 0 := by
      have h0 : lattice (0 : PhaseMode d) = 0 := by
        apply PiLp.ext
        intro i
        simp [lattice, vec]
      simp [p, h0, project]
    simpa only [coeff_zero, a, hp0, ite_true] using he
  · intro i x
    let g := fun y => fderiv ℝ v y (project n (basis i))
    have hcoeff (k : Fin d → ℤ) : cellCoeff g k = cellCoeff (S i) k := by
      rw [TorusFourierDerivative.proof d v hv, hcV]
      exact hmult i k
    exact ((TorusFourierInversion.proof d g (direction_smooth hv _) x).congr_fun
      (fun k => by rw [hcoeff])).unique (TorusFourierInversion.proof d (S i) (hS i) x)

private theorem stationary_coeff_mem {f : Point d × ℝ → ℂ}
    (hf : SmoothNear (cylinder d) f) (hper : ∀ t ≥ 0, Periodic (fun θ => f (θ,t)))
    (hm : MemLp f 2 (cylinderMeasure d)) (k : PhaseMode d) :
    MemLp (fun t => cellCoeff (fun θ => f (θ,t)) k) 2 (volume.restrict (Ioi 0)) := by
  have hcont : ContinuousOn (fun t => cellCoeff (fun θ => f (θ,t)) k) (Ioi 0) := by
    have hh := nearContinuous (movingScalarSmooth 0 hf k)
    have he : movingScalar (0 : Point d) f k = fun t => cellCoeff (fun θ => f (θ,t)) k := by
      funext t
      simp [movingScalar]
    rw [he] at hh
    exact hh.mono Ioi_subset_Ici_self
  have hmeas : AEStronglyMeasurable (fun t => cellCoeff (fun θ => f (θ,t)) k)
      (volume.restrict (Ioi (0 : ℝ))) := hcont.aestronglyMeasurable measurableSet_Ioi
  refine (memLp_two_iff_integrable_sq_norm hmeas).2 ?_
  have hi := ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm).integral_prod_right
  apply hi.mono' (hmeas.norm.pow 2)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
  have hs : TorusSmooth (fun θ => f (θ,t)) := ⟨sliceSmooth hf ht.le, hper t ht.le⟩
  have hh := (TorusParseval.proof d _ hs).2
  change ‖‖cellCoeff (fun θ => f (θ,t)) k‖ ^ 2‖ ≤ _
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact le_hasSum hh k (fun _ _ => sq_nonneg _)

private theorem stationary_free_zero {n : Point d} {f g : Point d × ℝ → ℂ}
    (hf : SmoothNear (cylinder d) f) (hper : ∀ t ≥ 0, Periodic (fun θ => f (θ,t)))
    (hm : MemLp f 2 (cylinderMeasure d))
    (hg : SmoothNear (cylinder d) g) (hgper : ∀ t ≥ 0, Periodic (fun θ => g (θ,t)))
    (i : Fin d) (k : PhaseMode d) (hk : project n (lattice k) = 0)
    (hder : ∀ z ∈ cylinder d, fderiv ℝ f z (0, 1) = fderiv ℝ g z (project n (basis i), 0)) :
    ∀ t ≥ 0, cellCoeff (fun θ => f (θ,t)) k = 0 := by
  let N := fun t => cellCoeff (fun θ => f (θ,t)) k
  have hN : MemLp N 2 (volume.restrict (Ioi 0)) := stationary_coeff_mem hf hper hm k
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt N 0 t := by
    have hD := movingScalarDeriv (0 : Point d) hf k ht
    have hD' : HasDerivAt N (cellCoeff (fun θ => fderiv ℝ f (θ,t) (0, 1)) k) t := by
      have he : movingScalar (0 : Point d) f k = N := by
        funext t
        simp [movingScalar, N]
      rw [he] at hD
      simpa [movingScalar] using hD
    have hh : (fun θ => fderiv ℝ f (θ,t) (0, 1)) =
        fun θ => fderiv ℝ (fun y => g (y,t)) θ (project n (basis i)) := by
      funext θ
      rw [hder (θ,t) ht]
      exact (phase_derivative ((smoothNear_at hg (show (θ,t) ∈ cylinder d from ht)).differentiableAt
        (by simp)) _).symm
    have hzero : cellCoeff (fun θ => fderiv ℝ f (θ,t) (0, 1)) k = 0 := by
      rw [hh, TorusFourierDerivative.proof d _ ⟨sliceSmooth hg ht, hgper t ht⟩,
        symbol_proj, hk]
      simp
    rwa [hzero] at hD'
  have hconst (t : ℝ) (ht : 0 < t) : N t = N 1 :=
    isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi _).isPreconnected
      (fun t ht => (hd t ht.le).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd t ht.le).deriv) ht (by norm_num)
  have hmem : MemLp (fun _ : ℝ => N 1) 2 (volume.restrict (Ioi (0 : ℝ))) :=
    hN.ae_eq (by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
      exact hconst t ht)
  have h0 : N 1 = 0 := by
    simpa [memLp_const_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp : (2 : ℝ≥0∞) ≠ ⊤),
      Measure.restrict_apply_univ, Real.volume_Ioi] using hmem
  have hclose : EqOn N (fun _ => 0) (Ici (0 : ℝ)) := by
    apply Set.EqOn.of_subset_closure (s := Ioi (0 : ℝ)) (fun t ht => (hconst t ht).trans h0)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt) continuousOn_const Ioi_subset_Ici_self
    rw [closure_Ioi]
    exact subset_rfl
  exact fun t ht => hclose ht

private theorem real_primitive_with_gap (hSynth : TorusFourierSynthesis.Stmt) (n : Point d)
    (S : Fin d → Field d m) (hS : ∀ i, TorusSmooth (S i))
    {γ : ℝ} (hγ : 0 < γ)
    (hgap : ∀ k : PhaseMode d, project n (lattice k) ≠ 0 → γ ≤ ‖project n (lattice k)‖)
    (hm : ∀ (α : Fin m) i (k : PhaseMode d), project n (lattice k) = 0 →
      cellCoeff (fun θ => (S i θ α : ℂ)) k = 0)
    (hc : ∀ i j θ, fderiv ℝ (S j) θ (project n (basis i)) =
      fderiv ℝ (S i) θ (project n (basis j))) :
    ∃ v : Field d m, TorusSmooth v ∧ average v = 0 ∧
      ∀ i θ, fderiv ℝ v θ (project n (basis i)) = S i θ := by
  let L (α : Fin m) := Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin m => ℝ) α)
  let G (α : Fin m) (i : Fin d) := L α ∘ S i
  have hG α i : TorusSmooth (G α i) :=
    ⟨(L α).contDiff.comp (hS i).1, fun x k => congrArg (L α) ((hS i).2 x k)⟩
  have hD α i θ (v : Point d) :
      fderiv ℝ (G α i) θ v = L α (fderiv ℝ (S i) θ v) := by
    have hd := (L α).hasFDerivAt.comp θ (((hS i).1.differentiable (by simp)) θ).hasFDerivAt
    rw [hd.fderiv]
    rfl
  choose u hu hu0 hud using fun α => projected_primitive_with_gap hSynth n (G α)
    hγ hgap (hG α) (hm α) (by intro i j θ; simp [hD, hc i j θ])
  let v : Field d m := fun θ => vec (fun α => (u α θ).re)
  have hv : TorusSmooth v := by
    refine ⟨(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.contDiff.comp
      (contDiff_pi.2 fun α => Complex.reCLM.contDiff.comp (hu α).1), ?_⟩
    intro x k
    exact congrArg vec (funext fun α => congrArg Complex.re ((hu α).2 x k))
  refine ⟨v, hv, ?_, ?_⟩
  · ext α
    let P : Value m →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin m => ℝ) α
    have hi : Integrable v (torus d) := ((TorusSmoothData.proof d v hv).1 []).2
    change P (∫ θ, v θ ∂torus d) = 0
    rw [← P.integral_comp_comm hi]
    change (∫ θ, Complex.reCLM (u α θ) ∂torus d) = 0
    have hui : Integrable (u α) (torus d) := ((TorusSmoothData.proof d _ (hu α)).1 []).2
    rw [Complex.reCLM.integral_comp_comm hui]
    exact (congrArg Complex.re (hu0 α))
  · intro i θ
    ext α
    let P : Value m →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin m => ℝ) α
    have h := P.hasFDerivAt.comp θ ((hv.1.differentiable (by simp)) θ).hasFDerivAt
    have h' := Complex.reCLM.hasFDerivAt.comp θ ((hu α).1.differentiable (by simp) θ).hasFDerivAt
    have he : P ∘ v = Complex.reCLM ∘ u α := rfl
    rw [he] at h
    have hd := congrArg (fun A : Point d →L[ℝ] ℝ => A (project n (basis i))) (h.fderiv.symm.trans h'.fderiv)
    change (fderiv ℝ v θ (project n (basis i))) α = (S i θ) α
    exact hd.trans (congrArg Complex.re (hud α i θ))

/-- Recover a rational conormal potential with zero mean trace. -/
public theorem recover_conormal {k : PhaseMode d} (hk : k ≠ 0)
    (F : Fin d → LiftFunction d m) (hF : LiftFluxData F)
    (hmem : MemLp (liftStack F) 2 (cylinderMeasure d))
    (henergy : hmem.toLp _ ∈ liftEnergySpace .conormal (direction k)) :
    ∃ v : LiftFunction d m, LiftClass (direction k) v ∧
      (∀ i θ t, 0 ≤ t → liftDeriv (direction k) i v (θ,t) = F i (θ,t)) ∧
      Integrable (fun θ => v (θ,0)) (torus d) ∧ average (fun θ => v (θ,0)) = 0 := by
  classical
  let n := direction k
  have hn : ‖n‖ = 1 := direction_norm hk
  obtain ⟨hcurl, _, _⟩ := LiftProjectedStructure.proof d m .conormal n hn F hF hmem henergy
  let R := weightedRows n F
  let S := fun i => weightedRows (project n (basis i)) F
  have hR : SmoothNear (cylinder d) R := weighted_smooth n (fun i => (hF i).1)
  have hS (i : Fin d) : SmoothNear (cylinder d) (S i) := weighted_smooth _ (fun i => (hF i).1)
  have hdiff (z : Point d × ℝ) (hz : z ∈ cylinder d) (i : Fin d) :
      DifferentiableAt ℝ (F i) z := (smoothNear_at (hF i).1 hz).differentiableAt (by simp)
  have hSp (i : Fin d) t (ht : 0 ≤ t) : Periodic (fun θ => S i (θ, t)) := fun θ j => by
    simp [S, weightedRows, (hF _).2.1 t ht θ j]
  have hm i (z : Point d × ℝ) (hz : z ∈ cylinder d) :
      fderiv ℝ R z (project n (basis i), 0) = -fderiv ℝ (S i) z (0, 1) := by
    have h := weighted_curl n n (project n (basis i)) (hdiff z hz)
      (fun j k => hcurl j k z.1 z.2 hz)
    rw [liftDirection_projected n (basis i) hn, liftDirection_normal n hn] at h
    rw [show ((0 : Point d), (-1 : ℝ)) = -((0 : Point d), (1 : ℝ)) by simp, map_neg] at h
    exact h
  have hgap (j : PhaseMode d) (hj : project n (lattice j) ≠ 0) :
      ‖lattice k‖⁻¹ ≤ ‖project n (lattice j)‖ := by
    have hj0 : j ≠ 0 := by
      intro h
      have h0 : lattice (0 : PhaseMode d) = 0 := by
        apply PiLp.ext
        intro i
        simp [lattice, vec]
      apply hj
      rw [h, h0]
      simp [project]
    exact ((RegLatticeSeparation.proof d k j hk hj0).2.1).resolve_left hj
  have hk0 : lattice k ≠ 0 := BoundaryLayers.lattice_nonzero hk
  have hγ : 0 < ‖lattice k‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hk0)
  have hsFace (i : Fin d) : TorusSmooth (fun θ => S i (θ,0)) :=
    ⟨sliceSmooth (hS i) le_rfl, hSp i 0 le_rfl⟩
  have hfree (α : Fin m) (i : Fin d) (j : PhaseMode d) (hj : project n (lattice j) = 0) :
      cellCoeff (fun θ => (S i (θ,0) α : ℂ)) j = 0 := by
    let L := Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin m => ℝ) α)
    let f := L ∘ S i
    let g := fun z => -L (R z)
    have hf : SmoothNear (cylinder d) f := by
      obtain ⟨U, ho, hU, hs⟩ := hS i
      exact ⟨U, ho, hU, L.contDiff.comp_contDiffOn hs⟩
    have hg : SmoothNear (cylinder d) g := by
      obtain ⟨U, ho, hU, hs⟩ := hR
      exact ⟨U, ho, hU, (L.contDiff.comp_contDiffOn hs).neg⟩
    let P := ∑ j : Fin d, project n (basis i) j • liftRow (m := m) j
    have hP : P ∘ liftStack F = S i := by
      funext z
      have hrow (j : Fin d) : liftRow j (liftStack F z) = F j z := congrFun (row_eq j F) z
      simp [P, Function.comp_apply, S, weightedRows, hrow]
    have hfl : MemLp f 2 (cylinderMeasure d) := by
      rw [show f = L ∘ (P ∘ liftStack F) by rw [hP]]
      exact L.comp_memLp' (P.comp_memLp' hmem)
    refine stationary_free_zero hf (fun t ht θ j => congrArg L (hSp i t ht θ j))
      hfl hg (fun t ht θ j => ?_) i j hj (fun z hz => ?_) 0 le_rfl
    · change -L (R (θ + lattice j,t)) = -L (R (θ,t))
      simp [R, weightedRows, (hF _).2.1 t ht θ j]
    · have hds := (smoothNear_at (hS i) hz).differentiableAt (by simp)
      have hdR := (smoothNear_at hR hz).differentiableAt (by simp)
      have hh := congrArg (fun a => L a) (hm i z hz)
      rw [show fderiv ℝ f z = L.comp (fderiv ℝ (S i) z) from
        (L.hasFDerivAt.comp z hds.hasFDerivAt).fderiv,
        show fderiv ℝ g z = -(L.comp (fderiv ℝ R z)) from
          ((L.hasFDerivAt.comp z hdR.hasFDerivAt).neg).fderiv]
      simp only [ContinuousLinearMap.comp_apply, neg_apply, map_neg] at hh ⊢
      rw [hh, neg_neg]
  obtain ⟨v₀, hv₀, hzero, hgrad⟩ := real_primitive_with_gap TorusFourierSynthesis.proof n
    (fun i θ => S i (θ,0)) hsFace hγ hgap hfree (by
      intro i j θ
      have hp : (θ, (0 : ℝ)) ∈ cylinder d := (le_rfl : (0 : ℝ) ≤ 0)
      rw [phase_derivative ((smoothNear_at (hS j) hp).differentiableAt (by simp)),
        phase_derivative ((smoothNear_at (hS i) hp).differentiableAt (by simp)),
        ← liftDirection_projected n (basis i) hn, ← liftDirection_projected n (basis j) hn]
      exact weighted_curl n _ _ (hdiff _ hp) (fun a b => hcurl a b θ 0 le_rfl))
  have hP i := depthPrimitive_calculus n i hR (hS i) (hm i)
  let v : LiftFunction d m := fun z => v₀ z.1 - depthPrimitive R z
  have hv : SmoothNear (cylinder d) v := by
    have hd : 0 < d := by
      by_contra! hd
      have h0 := Nat.eq_zero_of_le_zero hd
      subst d
      have hn0 : n = 0 := by ext i; exact Fin.elim0 i
      simp [hn0] at hn
    obtain ⟨O, hO, hCO, hOs⟩ := (hP ⟨0, hd⟩).1
    exact ⟨O, hO, hCO, (hv₀.1.comp contDiff_fst).contDiffOn.sub hOs⟩
  have hDv (i : Fin d) : EqOn (liftDeriv n i v) (F i) (cylinder d) := by
    intro z hz
    have h := ((hv₀.1.differentiable (by simp) z.1).hasFDerivAt.comp z
      (ContinuousLinearMap.fst ℝ (Point d) ℝ).hasFDerivAt).sub
      ((smoothNear_at (hP i).1 hz).differentiableAt (by simp)).hasFDerivAt
    change HasFDerivAt v _ z at h
    rw [liftDeriv, h.fderiv]
    change fderiv ℝ v₀ z.1 (project n (basis i)) - liftDeriv n i (depthPrimitive R) z = F i z
    rw [hgrad, (hP i).2 z hz]
    rw [← projected_split n F i z]
    change S i (z.1, 0) - (S i (z.1, 0) - S i z - n i • R z) = S i z + n i • R z
    abel
  have hV0 (θ : Point d) : v (θ, 0) = v₀ θ := by simp [v, depthPrimitive]
  refine ⟨v, ⟨hv, ?_, gradient_jets hv hF hDv⟩,
    fun i θ t ht => hDv i (show (θ, t) ∈ cylinder d from ht), ?_, ?_⟩
  · intro t ht θ k
    change v₀ (θ + lattice k) - depthPrimitive R (θ + lattice k, t) =
      v₀ θ - depthPrimitive R (θ, t)
    rw [hv₀.2 θ k]
    unfold depthPrimitive
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro q hq
    simp [R, weightedRows, (hF _).2.1 _ (mul_nonneg ht hq.1) θ k]
  · simp_rw [hV0]
    exact ((TorusSmoothData.proof d v₀ hv₀).1 []).2
  · simpa only [hV0] using hzero

end BoundaryLayers.RationalLimit
