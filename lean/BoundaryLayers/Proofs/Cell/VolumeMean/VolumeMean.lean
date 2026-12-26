/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Cell.Rescale
public import BoundaryLayers.Statements.Found.Integration
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.Rescaling.Rescaling
import BoundaryLayers.Proofs.Cell.VolumeMean.WOneApproximation
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The volume-mean estimate in PROOF §8.2 and SZ16 L3769–3778.
The boundary term uses the uniformly convex domain of AKMP L172–176. -/

open MeasureTheory Set Filter Metric
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers

private theorem mean_open {d : ℕ} (Ω : Domain d) : IsOpen Ω.interior := by
  obtain ⟨ρ, hρ, hD, _⟩ := Ω.definingFunction
  rw [hD]
  exact isOpen_lt hρ.continuous continuous_const

private theorem mean_integrable {d : ℕ} (Ω : Domain d) {E : Type*}
    [NormedAddCommGroup E] {f : Point d → E} (hf : Continuous f) : Integrable f (bulk Ω) :=
  (hf.continuousOn.integrableOn_compact Ω.bounded.isCompact_closure).mono_set subset_closure

private theorem mean_coord_smooth {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point d → E} (hf : ContDiff ℝ ∞ f) (i : Fin d) :
    ContDiff ℝ ∞ (derivCoord i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem mean_reference {d : ℕ} (Ω : Domain d) :
    InDomainClass Ω Ω.interior Ω.normal := by
  left
  refine ⟨1, le_rfl, 0, ?_, ?_⟩
  · simp [dilatedDomain]
  · intro x _
    simp

private def mean_rows {d m : ℕ} (F : Fin d → Field d m) : FluxField d m :=
  fun x => vec fun i => F i.1 x i.2

private theorem mean_rows_row {d m : ℕ} (F : Fin d → Field d m) (i : Fin d) :
    fluxRow (mean_rows F) i = F i := by
  ext x α
  rfl

private theorem mean_rows_smooth {d m : ℕ} {F : Fin d → Field d m}
    (hF : ∀ i, ContDiff ℝ ∞ (F i)) : ContDiff ℝ ∞ (mean_rows F) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d × Fin m => ℝ)).symm.contDiff.comp
  apply contDiff_pi.mpr
  intro i
  exact (PiLp.proj 2 (fun _ : Fin m => ℝ) i.2).contDiff.comp (hF i.1)

private theorem mean_divergence {d m : ℕ} (hdiv : DomainDivergence.Stmt)
    (Ω : Domain d) (hd : 2 ≤ d) {F : Fin d → Field d m}
    (hF : ∀ i, ContDiff ℝ ∞ (F i)) :
    Integrable (fun x => ∑ i, Ω.normal x i • F i x) (surface Ω) ∧
    (∫ x, ∑ i, derivCoord i (F i) x ∂bulk Ω) =
      ∫ x, ∑ i, Ω.normal x i • F i x ∂surface Ω := by
  have hnear : SmoothNear (closure Ω.interior) (mean_rows F) :=
    ⟨univ, isOpen_univ, subset_univ _, (mean_rows_smooth hF).contDiffOn⟩
  obtain ⟨_, hi, he⟩ := hdiv Ω Ω.interior Ω.normal hd (mean_reference Ω)
    (mean_rows F) hnear (Or.inl Ω.bounded)
  change Integrable (fun x => normalFlux Ω.normal (mean_rows F) x)
    (domainSurface Ω.interior) at hi
  have hs : domainSurface Ω.interior = surface Ω := rfl
  have hb : volume.restrict Ω.interior = bulk Ω := rfl
  rw [hs] at hi he
  rw [hb] at he
  exact ⟨by simpa only [normalFlux, mean_rows_row] using hi,
    by simpa only [fluxDiv, normalFlux, mean_rows_row] using he⟩

private theorem mean_supporting_radius {d : ℕ} (Ω : Domain d) :
    ∃ (p : Point d) (r R : ℝ), 0 < r ∧ 0 < R ∧
      (∀ x ∈ boundary Ω, r ≤ inner ℝ (Ω.normal x) (x - p)) ∧
      ∀ x ∈ Ω.interior, ‖x - p‖ ≤ R := by
  obtain ⟨p, hp⟩ := Ω.nonempty
  obtain ⟨r₀, hr₀, hball⟩ := (Metric.isOpen_iff.mp (mean_open Ω)) p hp
  obtain ⟨R₀, hR₀⟩ := Ω.bounded.subset_ball p
  let r := r₀ / 2
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨p, r, max 1 R₀, hr, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_, ?_⟩
  · intro x hx
    obtain ⟨ρ, _, _, hρ⟩ := Ω.definingFunction
    have hn := (hρ x hx).2.1
    let y := p + r • Ω.normal x
    have hy : y ∈ Ω.interior := hball (by
      rw [mem_ball_iff_norm]
      dsimp [y]
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le, hn, mul_one]
      dsimp [r]
      linarith)
    obtain ⟨c, hc, hcv⟩ := Ω.uniformConvexity
    have hxy := (mul_nonneg hc.le (sq_nonneg ‖x - y‖)).trans
      (hcv x hx y (subset_closure hy))
    rw [show x - y = (x - p) - r • Ω.normal x by dsimp [y]; abel,
      inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one] at hxy
    linarith
  · intro x hx
    exact (le_of_lt (show dist x p < R₀ from hR₀ hx)).trans (le_max_right _ _)

private theorem mean_smooth_abs {d : ℕ} {v : Point d → ℝ} (hv : ContDiff ℝ ∞ v)
    {η : ℝ} (hη : 0 < η) :
    let w := fun x => Real.sqrt (v x ^ 2 + η ^ 2)
    ContDiff ℝ ∞ w ∧ (∀ x, |v x| ≤ w x ∧ w x ≤ |v x| + η) ∧
      ∀ i x, |derivCoord i w x| ≤ |derivCoord i v x| := by
  let w := fun x : Point d => Real.sqrt (v x ^ 2 + η ^ 2)
  have hp (x : Point d) : 0 < v x ^ 2 + η ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hη)
  have hw (x : Point d) : 0 < w x := Real.sqrt_pos.2 (hp x)
  have hw2 (x : Point d) : w x ^ 2 = v x ^ 2 + η ^ 2 := Real.sq_sqrt (hp x).le
  have hb (x : Point d) : |v x| ≤ w x := by
    apply le_of_sq_le_sq _ (hw x).le
    rw [sq_abs, hw2]
    exact le_add_of_nonneg_right (sq_nonneg _)
  refine ⟨((hv.pow 2).add contDiff_const).sqrt (fun x => (hp x).ne'), fun x => ⟨hb x, ?_⟩, ?_⟩
  · apply le_of_sq_le_sq _ (add_nonneg (abs_nonneg _) hη.le)
    rw [hw2]
    nlinarith [sq_abs (v x), mul_nonneg (abs_nonneg (v x)) hη.le]
  · intro i x
    have hvd := ((hv.differentiable (by simp)) x).hasFDerivAt
    have hd := ((hvd.pow 2).add_const (η ^ 2)).sqrt (hp x).ne'
    have he : derivCoord i w x = (v x / w x) * derivCoord i v x := by
      change fderiv ℝ w x (basis i) = _
      rw [show fderiv ℝ w x = _ from hd.fderiv]
      norm_num [smul_eq_mul, nsmul_eq_mul, derivCoord]
      change (w x)⁻¹ * (1 / 2) * (2 * v x * (fderiv ℝ v x) (basis i)) = _
      field_simp [(hw x).ne']
    rw [he, abs_mul, abs_div, abs_of_pos (hw x)]
    exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one (hw x)).2 (hb x))

private theorem mean_coord_smul {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Point d → ℝ} {F : Point d → E} {x : Point d} (i : Fin d)
    (hu : DifferentiableAt ℝ u x) (hF : DifferentiableAt ℝ F x) :
    derivCoord i (fun y => u y • F y) x =
      u x • derivCoord i F x + derivCoord i u x • F x := by
  rw [derivCoord, fderiv_fun_smul hu hF]
  rfl

private def mean_eval {d : ℕ} (i : Fin d) : Point d →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ => ℝ) i

private theorem mean_eval_coord {d : ℕ} (i : Fin d) (p x : Point d) :
    derivCoord i (fun y => (y - p) i) x = 1 := by
  have h := (mean_eval i).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const p)
  have he : fderiv ℝ (fun y => (y - p) i) x = (mean_eval i).comp (ContinuousLinearMap.id ℝ _) :=
    h.fderiv
  rw [derivCoord, he]
  simp [mean_eval, basis]

private theorem mean_trace_flux {d : ℕ} (hdiv : DomainDivergence.Stmt)
    (Ω : Domain d) (hd : 2 ≤ d) (p : Point d) {w : Point d → ℝ}
    (hw : ContDiff ℝ ∞ w) :
    Integrable (fun x => w x * inner ℝ (Ω.normal x) (x - p)) (surface Ω) ∧
    (∫ x, (d : ℝ) * w x + ∑ i, derivCoord i w x * (x - p) i ∂bulk Ω) =
      ∫ x, w x * inner ℝ (Ω.normal x) (x - p) ∂surface Ω := by
  let e := basis (0 : Fin 1)
  let B : Fin d → Point d → ℝ := fun i x => (x - p) i
  let F : Fin d → Field d 1 := fun i x => w x • (B i x • e)
  have hB (i : Fin d) : ContDiff ℝ ∞ (B i) :=
    (mean_eval i).contDiff.comp (contDiff_id.sub contDiff_const)
  have hF (i : Fin d) : ContDiff ℝ ∞ (F i) := hw.smul ((hB i).smul contDiff_const)
  obtain ⟨hi, he⟩ := mean_divergence hdiv Ω hd hF
  have hN (x : Point d) : (mean_eval 0) (∑ i, Ω.normal x i • F i x) =
      w x * inner ℝ (Ω.normal x) (x - p) := by
    simp only [map_sum, map_smul, F, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Finset.mul_sum, mean_eval, PiLp.proj_apply, e, basis,
      PiLp.single_apply, ite_true, mul_one]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [B]
    ring
  have hD (x : Point d) : (mean_eval 0) (∑ i, derivCoord i (F i) x) =
      (d : ℝ) * w x + ∑ i, derivCoord i w x * (x - p) i := by
    have hrow (i : Fin d) : derivCoord i (F i) x =
        w x • e + derivCoord i w x • ((x - p) i • e) := by
      have hv := hw.differentiable (by simp) x
      have hb := (hB i).differentiable (by simp) x
      change derivCoord i (fun y => w y • (B i y • e)) x = _
      rw [mean_coord_smul i hv (hb.smul_const e), mean_coord_smul i hb (differentiableAt_const e)]
      rw [show derivCoord i (B i) x = 1 from mean_eval_coord i p x]
      simp [derivCoord, B]
    have hrow' (i : Fin d) : (mean_eval 0) (derivCoord i (F i) x) =
        w x + derivCoord i w x * (x - p) i := by
      rw [hrow]
      simp [mean_eval, e, basis, smul_eq_mul]
    simp only [map_sum, hrow', Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hdi : Integrable (fun x => ∑ i, derivCoord i (F i) x) (bulk Ω) :=
    mean_integrable Ω (continuous_finsetSum _ fun i _ => (mean_coord_smooth (hF i) i).continuous)
  refine ⟨by simpa only [Function.comp_def, hN] using (mean_eval 0).integrable_comp hi, ?_⟩
  have hh := congrArg (mean_eval 0) he
  rw [← (mean_eval 0).integral_comp_comm hdi, ← (mean_eval 0).integral_comp_comm hi] at hh
  simpa only [hD, hN] using hh

private theorem mean_trace {d : ℕ} (hdiv : DomainDivergence.Stmt) (Ω : Domain d)
    (hd : 2 ≤ d) :
    ∃ K > 0, ∀ v : Point d → ℝ, ContDiff ℝ ∞ v →
      Integrable (fun x => |v x|) (surface Ω) ∧
      (∫ x, |v x| ∂surface Ω) ≤ K *
        ((∫ x, |v x| ∂bulk Ω) + ∑ i, ∫ x, |derivCoord i v x| ∂bulk Ω) := by
  obtain ⟨p, r, R, hr, hR, hn, hX⟩ := mean_supporting_radius Ω
  let K := max (d : ℝ) R / r
  have hK : 0 < K := div_pos (hR.trans_le (le_max_right _ _)) hr
  refine ⟨K, hK, fun v hv => ?_⟩
  let D := (d : ℝ)
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have : IsFiniteMeasure (bulk Ω) :=
    ⟨by rw [bulk, Measure.restrict_apply_univ]; exact Ω.bounded.measure_lt_top⟩
  have hV : Integrable (fun x => |v x|) (bulk Ω) := mean_integrable Ω hv.continuous.abs
  have hdV (i : Fin d) : Integrable (fun x => |derivCoord i v x|) (bulk Ω) :=
    mean_integrable Ω (mean_coord_smooth hv i).continuous.abs
  have hσ : ∀ᵐ x ∂surface Ω, x ∈ boundary Ω :=
    ae_restrict_mem isClosed_frontier.measurableSet
  have hμ : ∀ᵐ x ∂bulk Ω, x ∈ Ω.interior :=
    ae_restrict_mem (mean_open Ω).measurableSet
  have hη (η : ℝ) (hη : 0 < η) :
      Integrable (fun x => |v x|) (surface Ω) ∧
      r * (∫ x, |v x| ∂surface Ω) ≤
        D * (∫ x, |v x| ∂bulk Ω) +
          R * (∑ i, ∫ x, |derivCoord i v x| ∂bulk Ω) + D * η * (bulk Ω).real univ := by
    let w := fun x : Point d => Real.sqrt (v x ^ 2 + η ^ 2)
    obtain ⟨hw, hwb, hwd⟩ := mean_smooth_abs hv hη
    obtain ⟨hi, he⟩ := mean_trace_flux hdiv Ω hd p hw
    have hlo : ∀ᵐ x ∂surface Ω, r * |v x| ≤ w x * inner ℝ (Ω.normal x) (x - p) := by
      filter_upwards [hσ] with x hx
      calc
        r * |v x| ≤ r * w x := mul_le_mul_of_nonneg_left (hwb x).1 hr.le
        _ ≤ w x * inner ℝ (Ω.normal x) (x - p) := by
          rw [mul_comm r]
          exact mul_le_mul_of_nonneg_left (hn x hx) ((abs_nonneg _).trans (hwb x).1)
    have hvσ : Integrable (fun x => |v x|) (surface Ω) := by
      have ha : Integrable (fun x => r * |v x|) (surface Ω) :=
        hi.mono' (hv.continuous.abs.aestronglyMeasurable.const_mul r) (hlo.mono fun x hx => by
          rw [Real.norm_of_nonneg (mul_nonneg hr.le (abs_nonneg _))]
          exact hx)
      convert ha.const_mul r⁻¹ using 1
      funext x
      field_simp
    refine ⟨hvσ, ?_⟩
    refine (show r * (∫ x, |v x| ∂surface Ω) ≤
        ∫ x, w x * inner ℝ (Ω.normal x) (x - p) ∂surface Ω from by
      rw [← integral_const_mul]
      exact integral_mono_ae (hvσ.const_mul r) hi hlo).trans ?_
    rw [← he]
    have hdi (i : Fin d) : Integrable (fun x => derivCoord i w x * (x - p) i) (bulk Ω) :=
      mean_integrable Ω ((mean_coord_smooth hw i).continuous.mul
        ((mean_eval i).continuous.comp (continuous_id.sub continuous_const)))
    have hwi : Integrable w (bulk Ω) := mean_integrable Ω hw.continuous
    have hpoint (i : Fin d) : ∀ᵐ x ∂bulk Ω,
        derivCoord i w x * (x - p) i ≤ R * |derivCoord i v x| := by
      filter_upwards [hμ] with x hx
      have hcoord : |(x - p) i| ≤ R :=
        (show |(x - p) i| ≤ ‖x - p‖ from PiLp.norm_apply_le (x - p) i).trans (hX x hx)
      refine (le_abs_self _).trans ?_
      rw [abs_mul, mul_comm]
      exact mul_le_mul hcoord (hwd i x) (abs_nonneg _) hR.le
    have hsum : (∫ x, ∑ i, derivCoord i w x * (x - p) i ∂bulk Ω) ≤
        R * ∑ i, ∫ x, |derivCoord i v x| ∂bulk Ω := by
      rw [integral_finsetSum _ (fun i _ => hdi i), Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        rw [← integral_const_mul]
        exact integral_mono_ae (hdi i) ((hdV i).const_mul R) (hpoint i)
    have hwle : (∫ x, w x ∂bulk Ω) ≤ (∫ x, |v x| ∂bulk Ω) + (bulk Ω).real univ * η := by
      rw [← smul_eq_mul, ← integral_const, ← integral_add hV (integrable_const η)]
      exact integral_mono hwi (hV.add (integrable_const η)) fun x => (hwb x).2
    rw [integral_add (hwi.const_mul D) (integrable_finsetSum _ fun i _ => hdi i),
      integral_const_mul]
    linarith [mul_le_mul_of_nonneg_left hwle hD]
  refine ⟨(hη 1 zero_lt_one).1, ?_⟩
  have hh : r * (∫ x, |v x| ∂surface Ω) ≤
      D * (∫ x, |v x| ∂bulk Ω) + R * ∑ i, ∫ x, |derivCoord i v x| ∂bulk Ω := by
    apply le_of_forall_pos_le_add
    intro ε hε
    let η := ε / (D * (bulk Ω).real univ + 1)
    have hvol : 0 ≤ (bulk Ω).real univ := ENNReal.toReal_nonneg
    have hηpos : 0 < η := by dsimp [η]; positivity
    have hhη := (hη η hηpos).2
    have hmul : D * η * (bulk Ω).real univ ≤ ε := by
      calc
        _ ≤ η * (D * (bulk Ω).real univ + 1) := by nlinarith
        _ = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  have ha : 0 ≤ ∫ x, |v x| ∂bulk Ω := integral_nonneg fun _ => abs_nonneg _
  have hb : 0 ≤ ∑ i, ∫ x, |derivCoord i v x| ∂bulk Ω :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _
  rw [show K * ((∫ x, |v x| ∂bulk Ω) + ∑ i, ∫ x, |derivCoord i v x| ∂bulk Ω) =
      (max D R * ((∫ x, |v x| ∂bulk Ω) + ∑ i, ∫ x, |derivCoord i v x| ∂bulk Ω)) / r by
    rw [mul_comm K, ← mul_div_assoc, mul_comm (max D R)]]
  apply (le_div_iff₀ hr).2
  rw [mul_comm _ r, mul_add]
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) ha)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hb))

private theorem mean_flux_identity {d m : ℕ} (hdiv : DomainDivergence.Stmt)
    (Ω : Domain d) (hd : 2 ≤ d) {Y : Fin d → Field d m} (hY : ∀ i, ContDiff ℝ ∞ (Y i))
    {v : Point d → ℝ} (hv : ContDiff ℝ ∞ v) {F : Field d m}
    (hF : Continuous F) {ε : ℝ} (hε : 0 < ε)
    (hrescale : ∀ x, cellDiv Y x = ε⁻¹ • F x) :
    Integrable (fun x => ∑ i, Ω.normal x i • (v x • Y i x)) (surface Ω) ∧
    (∫ x, v x • F x ∂bulk Ω) =
      ε • ((∫ x, ∑ i, Ω.normal x i • (v x • Y i x) ∂surface Ω) -
        ∫ x, ∑ i, derivCoord i v x • Y i x ∂bulk Ω) := by
  obtain ⟨hi, he⟩ := mean_divergence hdiv Ω hd (fun i => hv.smul (hY i))
  have hprod (x : Point d) : (∑ i, derivCoord i (fun y => v y • Y i y) x) =
      ε⁻¹ • (v x • F x) + ∑ i, derivCoord i v x • Y i x := by
    simp_rw [mean_coord_smul _ (hv.differentiable (by simp) x) ((hY _).differentiable (by simp) x),
      Finset.sum_add_distrib, ← Finset.smul_sum]
    change v x • cellDiv Y x + _ = _
    rw [hrescale x, smul_comm (v x)]
  have hb : Integrable (fun x => ε⁻¹ • (v x • F x)) (bulk Ω) :=
    mean_integrable Ω (show Continuous (fun x => ε⁻¹ • (v x • F x)) from
      (hv.continuous.smul hF).const_smul ε⁻¹)
  have hq : Integrable (fun x => ∑ i, derivCoord i v x • Y i x) (bulk Ω) :=
    mean_integrable Ω (continuous_finsetSum _ fun i _ =>
      (mean_coord_smooth hv i).continuous.smul (hY i).continuous)
  change (∫ x, ∑ i, derivCoord i (fun y => v y • Y i y) x ∂bulk Ω) =
    (∫ x, ∑ i, Ω.normal x i • (v x • Y i x) ∂surface Ω) at he
  rw [integral_congr_ae (ae_of_all _ hprod), integral_add hb hq, integral_smul] at he
  refine ⟨hi, ?_⟩
  rw [← he, add_sub_cancel_right, smul_smul, mul_inv_cancel₀ hε.ne', one_smul]

private theorem mean_boundary_bound {d m : ℕ} (Ω : Domain d) {Y : Fin d → Field d m}
    {M : ℝ} (hY : ∀ i x, ‖Y i x‖ ≤ M) {v : Point d → ℝ}
    (hi : Integrable (fun x => |v x|) (surface Ω)) :
    ‖∫ x, ∑ i, Ω.normal x i • (v x • Y i x) ∂surface Ω‖ ≤
      (d : ℝ) * M * ∫ x, |v x| ∂surface Ω := by
  obtain ⟨ρ, _, _, hρ⟩ := Ω.definingFunction
  have hσ : ∀ᵐ x ∂surface Ω, x ∈ boundary Ω :=
    ae_restrict_mem isClosed_frontier.measurableSet
  have hnb : ∀ᵐ x ∂surface Ω,
      ‖∑ i, Ω.normal x i • (v x • Y i x)‖ ≤ ((d : ℝ) * M) * |v x| := by
    filter_upwards [hσ] with x hx
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin d, M * |v x| := by
        apply Finset.sum_le_sum
        intro i _
        have hni : |Ω.normal x i| ≤ 1 := (show |Ω.normal x i| ≤ ‖Ω.normal x‖ from
          PiLp.norm_apply_le (Ω.normal x) i).trans_eq (hρ x hx).2.1
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        calc
          _ ≤ 1 * (|v x| * M) := mul_le_mul hni
            (mul_le_mul_of_nonneg_left (hY i x) (abs_nonneg _)) (by positivity) zero_le_one
          _ = _ := by ring
      _ = _ := by simp [nsmul_eq_mul, mul_assoc]
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (hi.const_mul _) hnb

private theorem mean_interior_bound {d m : ℕ} (Ω : Domain d) {Y : Fin d → Field d m}
    (hY : ∀ i, Continuous (Y i)) {M : ℝ} (hYb : ∀ i x, ‖Y i x‖ ≤ M)
    {v : Point d → ℝ} (hv : ContDiff ℝ ∞ v) :
    ‖∫ x, ∑ i, derivCoord i v x • Y i x ∂bulk Ω‖ ≤
      M * ∑ i, ∫ x, |derivCoord i v x| ∂bulk Ω := by
  have hi (i : Fin d) : Integrable (fun x => derivCoord i v x • Y i x) (bulk Ω) :=
    mean_integrable Ω ((mean_coord_smooth hv i).continuous.smul (hY i))
  rw [integral_finsetSum _ (fun i _ => hi i), Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hb := mean_integrable Ω (mean_coord_smooth hv i).continuous.abs
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (hb.const_mul M) (ae_of_all _ fun x => by
    rw [norm_smul, Real.norm_eq_abs, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hYb i x) (abs_nonneg _))

private theorem mean_smooth_estimate {d m : ℕ} (hdiv : DomainDivergence.Stmt)
    (Ω : Domain d) (hd : 2 ≤ d) {K : ℝ}
    (htrace : ∀ v : Point d → ℝ, ContDiff ℝ ∞ v →
      Integrable (fun x => |v x|) (surface Ω) ∧
      (∫ x, |v x| ∂surface Ω) ≤ K *
        ((∫ x, |v x| ∂bulk Ω) + ∑ i, ∫ x, |derivCoord i v x| ∂bulk Ω))
    {Y : Fin d → Field d m} (hY : ∀ i, ContDiff ℝ ∞ (Y i))
    {M : ℝ} (hM : 0 ≤ M) (hYb : ∀ i x, ‖Y i x‖ ≤ M)
    {F : Field d m} (hF : Continuous F) {ε : ℝ} (hε : 0 < ε)
    (hrescale : ∀ x, cellDiv Y x = ε⁻¹ • F x) {v : Point d → ℝ}
    (hv : ContDiff ℝ ∞ v) :
    ‖∫ x, v x • F x ∂bulk Ω‖ ≤ ((d : ℝ) * K + 1) * ε * M *
      ((∫ x, |v x| ∂bulk Ω) + ∑ i, ∫ x, |derivCoord i v x| ∂bulk Ω) := by
  obtain ⟨_, he⟩ := mean_flux_identity hdiv Ω hd hY hv hF hε hrescale
  obtain ⟨hvi, hvt⟩ := htrace v hv
  let A := ∫ x, |v x| ∂bulk Ω
  let B := ∑ i, ∫ x, |derivCoord i v x| ∂bulk Ω
  have hA : 0 ≤ A := integral_nonneg fun _ => abs_nonneg _
  rw [he, norm_smul, Real.norm_of_nonneg hε.le]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hε.le).trans
  calc
    _ ≤ ε * (((d : ℝ) * M) * (K * (A + B)) + M * B) := by
      apply mul_le_mul_of_nonneg_left _ hε.le
      exact add_le_add ((mean_boundary_bound Ω hYb hvi).trans
        (mul_le_mul_of_nonneg_left hvt (by positivity)))
        (mean_interior_bound Ω (fun i => (hY i).continuous) hYb hv)
    _ ≤ ε * (((d : ℝ) * M) * (K * (A + B)) + M * (A + B)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA) hM)) hε.le
    _ = _ := by change _ = _ * _ * _ * (A + B); ring

private theorem mean_integrable_weight {d m : ℕ} (Ω : Domain d)
    {F : Field d m} (hF : Continuous F) {B : ℝ} (hB : ∀ x, ‖F x‖ ≤ B)
    {h : Point d → ℝ} (hh : Integrable h (bulk Ω)) :
    Integrable (fun x => h x • F x) (bulk Ω) :=
  (hh.abs.const_mul B).mono' (hh.aestronglyMeasurable.smul hF.aestronglyMeasurable)
    (ae_of_all _ fun x => by
      rw [norm_smul, Real.norm_eq_abs, mul_comm B]
      exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg _))

private theorem mean_abs_error {d : ℕ} (Ω : Domain d)
    {v h : Point d → ℝ} (hv : Integrable v (bulk Ω)) (hh : Integrable h (bulk Ω)) :
    (∫ x, |v x| ∂bulk Ω) ≤ (∫ x, |h x| ∂bulk Ω) + ∫ x, |v x - h x| ∂bulk Ω := by
  have hi : Integrable (fun x => |v x - h x|) (bulk Ω) := (hv.sub hh).abs
  rw [← integral_add hh.abs hi]
  apply integral_mono hv.abs (hh.abs.add hi)
  intro x
  change |v x| ≤ |h x| + |v x - h x|
  have he := abs_sub_abs_le_abs_sub (v x) (h x)
  linarith

private theorem mean_integral_error {d m : ℕ} (Ω : Domain d)
    {F : Field d m} (hF : Continuous F) {B : ℝ} (hB : ∀ x, ‖F x‖ ≤ B)
    {h v : Point d → ℝ} (hh : Integrable h (bulk Ω)) (hv : Integrable v (bulk Ω)) :
    ‖∫ x, h x • F x ∂bulk Ω‖ ≤
      ‖∫ x, v x • F x ∂bulk Ω‖ + B * ∫ x, |v x - h x| ∂bulk Ω := by
  have hhi := mean_integrable_weight Ω hF hB hh
  have hvi := mean_integrable_weight Ω hF hB hv
  calc
    _ ≤ ‖∫ x, v x • F x ∂bulk Ω‖ + ‖(∫ x, h x • F x ∂bulk Ω) -
        (∫ x, v x • F x ∂bulk Ω)‖ := by
      let A := ∫ x, h x • F x ∂bulk Ω
      let V := ∫ x, v x • F x ∂bulk Ω
      change ‖A‖ ≤ ‖V‖ + ‖A - V‖
      calc
        ‖A‖ = ‖V + (A - V)‖ := congrArg norm (by abel)
        _ ≤ _ := norm_add_le _ _
    _ ≤ _ := by
      apply add_le_add le_rfl
      rw [← integral_sub hhi hvi, ← integral_const_mul]
      exact norm_integral_le_of_norm_le ((hv.sub hh).abs.const_mul B) (ae_of_all _ fun x => by
        change ‖h x • F x - v x • F x‖ ≤ B * |v x - h x|
        rw [← sub_smul, norm_smul, Real.norm_eq_abs, abs_sub_comm, mul_comm B]
        exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg _))

private theorem mean_pass_to_weak {d m : ℕ} (happrox : CellWOneApproximation.Stmt)
    (Ω : Domain d) {F : Field d m} (hF : Continuous F)
    {B c : ℝ} (hB : ∀ x, ‖F x‖ ≤ B) (hB₀ : 0 ≤ B) (hc : 0 ≤ c)
    {h : Point d → ℝ} {Dh : Fin d → Point d → ℝ} (hh : CellWOneTest Ω h Dh)
    (hsmooth : ∀ v : Point d → ℝ, ContDiff ℝ ∞ v →
      ‖∫ x, v x • F x ∂bulk Ω‖ ≤ c *
        ((∫ x, |v x| ∂bulk Ω) + ∑ i, ∫ x, |derivCoord i v x| ∂bulk Ω)) :
    ‖∫ x, h x • F x ∂bulk Ω‖ ≤ c *
      ((∫ x, |h x| ∂bulk Ω) + ∑ i, ∫ x, |Dh i x| ∂bulk Ω) := by
  let A := (∫ x, |h x| ∂bulk Ω) + ∑ i, ∫ x, |Dh i x| ∂bulk Ω
  change _ ≤ c * A
  apply le_of_forall_pos_le_add
  intro e he
  let δ := e / (c + B + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨v, hv, hvi, hvd, hdiff⟩ := happrox d Ω h Dh hh δ hδ
  let E₀ := ∫ x, |v x - h x| ∂bulk Ω
  let E₁ := ∑ i, ∫ x, |derivCoord i v x - Dh i x| ∂bulk Ω
  have hE₁ : 0 ≤ E₁ := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _
  change E₀ + E₁ < δ at hdiff
  have hvbd : (∫ x, |v x| ∂bulk Ω) + (∑ i, ∫ x, |derivCoord i v x| ∂bulk Ω) ≤
      A + δ := by
    have hsd := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
      mean_abs_error Ω (hvd i) (hh.2.1 i))
    rw [Finset.sum_add_distrib] at hsd
    exact (add_le_add (mean_abs_error Ω hvi hh.1) hsd).trans (by dsimp [A, E₀, E₁] at *; linarith)
  have hadd : (c + B + 1) * δ = e := by dsimp [δ]; exact mul_div_cancel₀ _ (by positivity)
  calc
    _ ≤ ‖∫ x, v x • F x ∂bulk Ω‖ + B * E₀ := mean_integral_error Ω hF hB hh.1 hvi
    _ ≤ c * (A + δ) + B * δ := add_le_add
      ((hsmooth v hv).trans (mul_le_mul_of_nonneg_left hvbd hc))
      (mul_le_mul_of_nonneg_left (by linarith) hB₀)
    _ ≤ c * A + e := by linarith

private theorem mean_rescale_data {d m : ℕ}
    {Z : Fin d → Field d m} {M : ℝ} (hZ : ∀ i, TorusSmooth (Z i) ∧ CellJetBound 0 M (Z i))
    (a : Point d) {ε : ℝ} (hε : 0 < ε) :
    let Y := fun i x => Z i (a + ε⁻¹ • x)
    let F := fun x => cellDiv Z (a + ε⁻¹ • x)
    (∀ i, ContDiff ℝ ∞ (Y i)) ∧ (∀ i x, ‖Y i x‖ ≤ M) ∧
      Continuous F ∧ (∃ B ≥ 0, ∀ x, ‖F x‖ ≤ B) ∧ (∀ x, cellDiv Y x = ε⁻¹ • F x) := by
  dsimp only
  let Y := fun i x => Z i (a + ε⁻¹ • x)
  let F := fun x => cellDiv Z (a + ε⁻¹ • x)
  have hr (i : Fin d) := CellRescale.proof d (Z i) (hZ i).1.1 ε a hε
  have hc (i : Fin d) : ContDiff ℝ ∞ (derivCoord i (Z i)) := mean_coord_smooth (hZ i).1.1 i
  choose B hB hBb using fun i => (TorusSmoothData.proof d (Z i) (hZ i).1).2 1
  have hjet (i : Fin d) (x : Point d) : ‖derivCoord i (Z i) x‖ ≤ B i :=
    hBb i [i] (by simp) x
  refine ⟨fun i => (hr i).1, fun i x => (hZ i).2 [] (by simp) _, ?_, ?_, ?_⟩
  · exact (continuous_finsetSum _ fun i _ => (hc i).continuous).comp
      (continuous_const.add (continuous_id.const_smul ε⁻¹))
  · refine ⟨∑ i, B i, Finset.sum_nonneg fun i _ => hB i, fun x => ?_⟩
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hjet i (a + ε⁻¹ • x))
  · intro x
    change cellDiv Y x = ε⁻¹ • F x
    simp only [cellDiv, F, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [cellDerivs, List.length_cons, List.length_nil, Nat.zero_add, pow_one] using
      (hr i).2.1 [i] x

/-- The primitive gives an interior term and a controlled boundary flux. -/
public theorem CellOscillatingMean.of_inputs (hdiv : DomainDivergence.Stmt) :
    CellOscillatingMean.Stmt := by
  intro d m Ω hd
  obtain ⟨K, hK, htrace⟩ := mean_trace hdiv Ω hd
  let C := (d : ℝ) * K + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro f Z M hZ hf h Dh hh ε a hε
  have hM : 0 ≤ M := (norm_nonneg _).trans
    ((hZ ⟨0, by omega⟩).2 [] (by simp) (0 : Point d))
  obtain ⟨hY, hYb, hF, ⟨B, hB₀, hB⟩, hrescale⟩ := mean_rescale_data hZ a hε
  rw [hf] at hF hB hrescale
  refine ⟨mean_integrable_weight Ω hF hB hh.1, ?_⟩
  exact mean_pass_to_weak CellWOneApproximation.proof Ω hF hB hB₀ (by positivity) hh
    (fun v hv => mean_smooth_estimate hdiv Ω hd htrace hY hM hYb hF hε hrescale hv)

end BoundaryLayers
