/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lip.Comparison
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Dilation about the origin for PROOF §§2.2–2.3 and SLN L8650–8675. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal NNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

public theorem lipCap_dilation (D : Set (Point d)) (p : Point d) (r : ℝ)
    {s : ℝ} (hs : 0 < s) :
    (fun x : Point d => s • x) ⁻¹' lipCap D p r =
      lipCap ((fun x : Point d => s • x) ⁻¹' D) (s⁻¹ • p) (r / s) := by
  have hp : s • (s⁻¹ • p) = p := by simp [smul_smul, hs.ne']
  ext x
  change (s • x ∈ D ∧ dist (s • x) p < r) ↔
    (s • x ∈ D ∧ dist x (s⁻¹ • p) < r / s)
  rw [← (show dist (s • x) (s • (s⁻¹ • p)) = dist (s • x) p by rw [hp]),
    dist_smul₀, Real.norm_eq_abs, abs_of_pos hs, lt_div_iff₀ hs, mul_comm s]

private theorem derivCoord_dilation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : Point d → E} {s : ℝ} {x : Point d}
    (hu : DifferentiableAt ℝ u (s • x)) (i : Fin d) :
    derivCoord i (fun y => u (s • y)) x = s • derivCoord i u (s • x) := by
  have h := hu.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul s)
  change fderiv ℝ (u ∘ fun y => s • y) x (basis i) = _
  rw [h.fderiv]
  simp [derivCoord]

private theorem flux_dilation {A : Coeff d m} {u : Field d m} {s : ℝ} {x : Point d}
    (hu : DifferentiableAt ℝ u (s • x)) (i : Fin d) :
    flux (A ∘ fun y => s • y) (u ∘ fun y => s • y) i x = s • flux A u i (s • x) := by
  ext α
  change (∑ j, ∑ β, A (s • x) i j α β * derivCoord j (fun y => u (s • y)) x β) =
    s * ∑ j, ∑ β, A (s • x) i j α β * derivCoord j u (s • x) β
  simp_rw [derivCoord_dilation hu, PiLp.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_left_comm s]

private theorem ellipticOp_dilation {A : Coeff d m} {u : Field d m} {s : ℝ} {x : Point d}
    (hu : ContDiffAt ℝ ∞ u (s • x))
    (hA : ∀ i j α β, ContDiffAt ℝ ∞ (fun y => A y i j α β) (s • x)) :
    ellipticOp (A ∘ fun y => s • y) (u ∘ fun y => s • y) x =
      s ^ 2 • ellipticOp A u (s • x) := by
  have hdiff : ∀ᶠ y in 𝓝 (s • x), DifferentiableAt ℝ u y :=
    ((hu.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp)).mono
      fun _ hy => hy.differentiableAt (by simp)
  have hcoord (i : Fin d) : ContDiffAt ℝ ∞ (derivCoord i u) (s • x) :=
    (hu.fderiv_right (by simp)).clm_apply contDiffAt_const
  have hflux (i : Fin d) : DifferentiableAt ℝ (flux A u i) (s • x) := by
    refine ((contDiffAt_euclidean.mpr ?_ :
      ContDiffAt ℝ ∞ (flux A u i) (s • x))).differentiableAt (by simp)
    intro α
    change ContDiffAt ℝ ∞ (fun y => ∑ j, ∑ β, A y i j α β * derivCoord j u y β) (s • x)
    exact ContDiffAt.sum fun j _ => ContDiffAt.sum fun β _ =>
      (hA i j α β).mul ((contDiffAt_euclidean.mp (hcoord j)) β)
  have hrows (i : Fin d) :
      derivCoord i (flux (A ∘ fun y => s • y) (u ∘ fun y => s • y) i) x =
        s ^ 2 • derivCoord i (flux A u i) (s • x) := by
    have hcont : Continuous (fun y : Point d => s • y) := continuous_const_smul s
    have hEq : flux (A ∘ fun y => s • y) (u ∘ fun y => s • y) i =ᶠ[𝓝 x]
        fun y => s • flux A u i (s • y) := by
      filter_upwards [hcont.continuousAt.eventually hdiff] with y hy
      exact flux_dilation hy i
    have hder := ((hflux i).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul s)).const_smul s
    change derivCoord i (flux (A ∘ fun y => s • y) (u ∘ fun y => s • y) i) x = _
    unfold derivCoord
    rw [(hder.congr_of_eventuallyEq hEq).fderiv]
    simp [pow_two, smul_smul]
  simp only [ellipticOp, hrows, Finset.smul_sum, smul_neg]

/-- The L² volume factor for dilation. The change of variables uses Lebesgue
measure on the Euclidean gradient's spatial domain. -/
public theorem lipNorm_dilation {E : Type*} [NormedAddCommGroup E]
    {S : Set (Point d)} (hS : MeasurableSet S) {s : ℝ} (hs : 0 < s) (u : Point d → E) :
    normLp 2 (volume.restrict S) u =
      s ^ ((d : ℝ) / 2) * normLp 2 (volume.restrict ((fun x : Point d => s • x) ⁻¹' S))
        (u ∘ fun x => s • x) := by
  let T : Point d ≃ₜ Point d := Homeomorph.smulOfNeZero s hs.ne'
  let c : ℝ≥0 := ⟨(s ^ d)⁻¹, by positivity⟩
  have hmap : Measure.map T (volume.restrict (T ⁻¹' S)) =
      c • (volume : Measure (Point d)).restrict S := by
    rw [← Measure.restrict_map T.continuous.measurable hS]
    change (Measure.map (fun x : Point d => s • x) volume).restrict S = _
    rw [Measure.map_addHaar_smul volume hs.ne', finrank_euclideanSpace_fin]
    rw [abs_of_pos (by positivity), Measure.restrict_smul]
    congr 1
    change ENNReal.ofReal (c : ℝ) = (c : ℝ≥0∞)
    exact ENNReal.ofReal_coe_nnreal
  have hnorm := T.toMeasurableEquiv.measurableEmbedding.eLpNorm_map_measure
    (g := u) (p := exponent 2) (μ := volume.restrict (T ⁻¹' S))
  change eLpNorm u (exponent 2) (Measure.map T (volume.restrict (T ⁻¹' S))) = _ at hnorm
  rw [hmap] at hnorm
  have hlp := congrArg ENNReal.toReal hnorm
  simp only [toReal_eLpNorm] at hlp
  rw [lpNorm_smul_measure_of_ne_top (by simp [exponent]) c] at hlp
  change ((c ^ (exponent 2).toReal⁻¹ : ℝ≥0) : ℝ) * normLp 2 (volume.restrict S) u =
    normLp 2 (volume.restrict (T ⁻¹' S)) (u ∘ T) at hlp
  have hc : ((c ^ (exponent 2).toReal⁻¹ : ℝ≥0) : ℝ) = (s ^ ((d : ℝ) / 2))⁻¹ := by
    rw [NNReal.coe_rpow]
    change ((s ^ d)⁻¹ : ℝ) ^ (exponent 2).toReal⁻¹ = _
    simp only [exponent, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)]
    rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    congr 2
  rw [hc] at hlp
  change _ = s ^ ((d : ℝ) / 2) * normLp 2 (volume.restrict (T ⁻¹' S)) (u ∘ T)
  rw [← hlp, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

private theorem smoothNear_preimage_smul {S : Set (Point d)} {u : Field d m}
    (hu : SmoothNear S u) (s : ℝ) :
    SmoothNear ((fun x : Point d => s • x) ⁻¹' S) (u ∘ fun x => s • x) := by
  obtain ⟨U, hU, hSU, hu⟩ := hu
  refine ⟨_, hU.preimage (continuous_const_smul s), preimage_mono hSU, ?_⟩
  exact hu.comp (contDiff_id.const_smul s).contDiffOn (mapsTo_preimage _ _)

public theorem capSmoothNear_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Point d)} {u : Point d → E} (hu : SmoothNear S u) {x : Point d}
    (hx : x ∈ S) : ContDiffAt ℝ ∞ u x := by
  obtain ⟨U, hU, hSU, hu⟩ := hu
  exact hu.contDiffAt (hU.mem_nhds (hSU hx))

private theorem frontier_ball_subset_cap_closure (D : Set (Point d)) (p : Point d) (r : ℝ) :
    frontier D ∩ Metric.ball p r ⊆ closure (lipCap D p r) := by
  intro x hx
  apply mem_closure_iff.mpr
  intro U hU hxU
  obtain ⟨y, hy, hyD⟩ := mem_closure_iff.mp (frontier_subset_closure hx.1) _
    (hU.inter Metric.isOpen_ball) ⟨hxU, hx.2⟩
  exact ⟨y, hy.1, hyD, hy.2⟩

/-- Transport the patch, its gradient and its L² norm under a positive dilation.
The spatial change of variables leaves the coefficient phase at the origin. -/
public theorem LipDilation.proof : LipDilation.Stmt := by
  intro d m D n p bc A u f r s hD _ hs T p' D' n' A' u' hA
  let e : Point d ≃ₜ Point d := Homeomorph.smulOfNeZero s hs.ne'
  have hcap : e ⁻¹' lipCap D p r = lipCap D' p' (r / s) :=
    lipCap_dilation D p r hs
  have hclosure : e ⁻¹' closure (lipCap D p r) = closure (lipCap D' p' (r / s)) := by
    rw [e.preimage_closure, hcap]
  have hball : e ⁻¹' Metric.ball p r = Metric.ball p' (r / s) := by
    simpa [lipCap, D', p', e] using lipCap_dilation (univ : Set (Point d)) p r hs
  have hface : e ⁻¹' (frontier D ∩ Metric.ball p r) = frontier D' ∩ Metric.ball p' (r / s) := by
    rw [preimage_inter, e.preimage_frontier, hball]
    rfl
  have hforward (hu : SmoothNear (closure (lipCap D p r)) u) :
      SmoothNear (closure (lipCap D' p' (r / s))) u' := by
    rw [← hclosure]
    exact smoothNear_preimage_smul hu s
  have hback (hu : SmoothNear (closure (lipCap D' p' (r / s))) u') :
      SmoothNear (closure (lipCap D p r)) u := by
    have hh := smoothNear_preimage_smul hu s⁻¹
    rw [← hclosure] at hh
    simpa only [Function.comp_def, u', T, preimage_preimage, e,
      Homeomorph.smulOfNeZero_apply, smul_smul, mul_inv_cancel₀ hs.ne', one_smul,
      preimage_id'] using hh
  have hoperator (hu : SmoothNear (closure (lipCap D p r)) u) (x : Point d)
      (hx : e x ∈ lipCap D p r) :
      ellipticOp A' u' x = s ^ 2 • ellipticOp A u (e x) :=
    ellipticOp_dilation (capSmoothNear_at hu (subset_closure hx))
      (fun i j α β => capSmoothNear_at (hA i j α β) (subset_closure hx))
  have hnormal (hu : SmoothNear (closure (lipCap D p r)) u) (x : Point d)
      (hx : e x ∈ frontier D ∩ Metric.ball p r) :
      conormal A' (n' x) u' x = s • conormal A (n (e x)) u (e x) := by
    have hd : DifferentiableAt ℝ u (s • x) :=
      (capSmoothNear_at hu (frontier_ball_subset_cap_closure D p r hx)).differentiableAt (by simp)
    change (∑ i, n (e x) i • flux A' u' i x) = s • ∑ i, n (e x) i • flux A u i (e x)
    simp only [A', u', T, flux_dilation hd, Finset.smul_sum, smul_comm (_ : ℝ) s]
    rfl
  constructor
  · rintro ⟨hu, hop, hb⟩
    refine ⟨⟨hforward hu, ?_, ?_⟩, ?_, ?_⟩
    · intro x hx
      have hx' : e x ∈ lipCap D p r := by
        rwa [← hcap] at hx
      exact (hoperator hu x hx').trans (congrArg (fun z : Value m => s ^ 2 • z) (hop hx'))
    · cases bc
      · intro x hx
        rw [← hface] at hx
        exact hb hx
      · intro x hx
        rw [← hface] at hx
        rw [hnormal hu x hx, hb _ hx]
        exact smul_zero s
    · intro x hx
      rw [← hclosure] at hx
      have hd : DifferentiableAt ℝ u (s • x) :=
        (capSmoothNear_at hu (show e x ∈ closure (lipCap D p r) from hx)).differentiableAt (by simp)
      ext j
      exact congrArg (fun v : Value m => v j.2) (derivCoord_dilation hd j.1)
    · rw [← hcap]
      exact lipNorm_dilation (hD.inter Metric.isOpen_ball).measurableSet hs u
  · rintro ⟨⟨hu', hop, hb⟩, _, _⟩
    have hu := hback hu'
    refine ⟨hu, ?_, ?_⟩
    · intro y hy
      let x := e.symm y
      have hxy : e x = y := e.apply_symm_apply y
      have hx : e x ∈ lipCap D p r := hxy ▸ hy
      have hx' : x ∈ lipCap D' p' (r / s) := by
        rw [← hcap]
        exact hx
      have h := (hoperator hu x hx).symm.trans (hop hx')
      rw [hxy] at h
      exact (smul_right_injective _ (pow_ne_zero 2 hs.ne')) h
    · cases bc
      · intro y hy
        let x := e.symm y
        have hxy : e x = y := e.apply_symm_apply y
        have hx : x ∈ frontier D' ∩ Metric.ball p' (r / s) := by
          rw [← hface, mem_preimage, hxy]
          exact hy
        have h : u (e x) = 0 := hb hx
        rw [hxy] at h
        exact h
      · intro y hy
        let x := e.symm y
        have hxy : e x = y := e.apply_symm_apply y
        have hx : e x ∈ frontier D ∩ Metric.ball p r := hxy ▸ hy
        have hx' : x ∈ frontier D' ∩ Metric.ball p' (r / s) := by
          rw [← hface]
          exact hx
        have h := (hnormal hu x hx).symm.trans (hb x hx')
        rw [hxy, ← smul_zero s] at h
        exact (smul_right_injective _ hs.ne') h


end BoundaryLayers
