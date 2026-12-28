/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Sphere
public import BoundaryLayers.Defs.Main.Cones
import BoundaryLayers.Proofs.Regularity.RationalLayer.Smooth
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Expansion.Decay.FreePart
import all BoundaryLayers.Proofs.Expansion.Decay.FreePart
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The average over the planes of a rational direction, as a composition of averages along periodic lines of the
plane. -/

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers.RationalLayer

variable {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

public instance : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩

public theorem torus_integrable {G : Type*} [NormedAddCommGroup G] {g : Point d → G} (hg : Continuous g)
    (hp : Periodic g) : Integrable g (torus d) := by
  obtain ⟨C, hC⟩ := periodic_bounded hg hp
  refine Integrable.of_bound ?_ C (ae_of_all _ hC)
  have hK : IsCompact ((WithLp.toLp 2) '' (univ.pi fun _ : Fin d => Icc (0 : ℝ) 1)) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  have h : IntegrableOn g ((WithLp.toLp 2) '' (univ.pi fun _ : Fin d => Icc (0 : ℝ) 1)) volume :=
    hg.continuousOn.integrableOn_compact hK
  refine (h.mono_set fun x hx => ?_).aestronglyMeasurable
  exact ⟨fun i => x i, fun i _ => ⟨(hx i).1, (hx i).2.le⟩, rfl⟩

/-- The average along the segment from `θ` to `θ + τ`. -/
@[expose] public def lineAvg (τ : Point d) (g : Point d → F) (θ : Point d) : F := ∫ s in Ioc (0 : ℝ) 1, g (θ + s • τ)

private instance : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]⟩

private theorem line_integrable {G : Type*} [NormedAddCommGroup G] {g : Point d → G} (hg : Continuous g)
    (θ τ : Point d) : Integrable (fun s : ℝ => g (θ + s • τ)) (volume.restrict (Ioc (0 : ℝ) 1)) :=
  (show Continuous (fun s : ℝ => g (θ + s • τ)) by fun_prop).integrableOn_Ioc

omit [CompleteSpace F] in
private theorem shift_jet {g : Point d → F} (c x : Point d) (j : ℕ) :
    iteratedFDeriv ℝ j (fun y => g (y + c)) x = iteratedFDeriv ℝ j g (x + c) :=
  iteratedFDeriv_comp_add_right j c x

public theorem lineAvg_smooth {g : Point d → F} (hg : TorusSmooth g) (τ : Point d) :
    TorusSmooth (lineAvg τ g) := by
  choose C hC using jet_bounded hg
  refine ⟨contDiff_integral (μ := volume.restrict (Ioc (0 : ℝ) 1)) (fun x s => g (x + s • τ))
    (fun j _ => C j) (fun j => integrable_const _) (ae_of_all _ fun s => ?_)
    (fun x => (line_integrable hg.1.continuous x τ).aestronglyMeasurable)
    (ae_of_all _ fun s j x => ?_), fun θ z => ?_⟩
  · exact hg.1.comp (contDiff_id.add contDiff_const)
  · rw [shift_jet (s • τ) x j]
    exact hC j _
  · refine integral_congr_ae (ae_of_all _ fun s => ?_)
    change g (θ + lattice z + s • τ) = g (θ + s • τ)
    rw [add_right_comm]
    exact hg.2 _ z

omit [CompleteSpace F] in
/-- The average is invariant along the line, if the line closes on the torus. -/
public theorem lineAvg_along {g : Point d → F} (hg : Periodic g) (z : Fin d → ℤ) (θ : Point d) (r : ℝ) :
    lineAvg (lattice z) g (θ + r • lattice z) = lineAvg (lattice z) g θ := by
  have hper : Function.Periodic (fun s : ℝ => g (θ + s • lattice z)) 1 := by
    intro s
    change g (θ + (s + 1) • lattice z) = g (θ + s • lattice z)
    rw [add_smul, one_smul, ← add_assoc]
    exact hg _ z
  unfold lineAvg
  rw [← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one]
  have h : (fun s : ℝ => g (θ + r • lattice z + s • lattice z)) =
      fun s => (fun s : ℝ => g (θ + s • lattice z)) (r + s) := by
    funext s
    change _ = g (θ + (r + s) • lattice z)
    rw [add_smul, add_assoc]
  rw [h, intervalIntegral.integral_comp_add_left (fun s : ℝ => g (θ + s • lattice z)) r, add_zero]
  simpa only [zero_add] using hper.intervalIntegral_add_eq r 0

omit [CompleteSpace F] in
public theorem lineAvg_invariant {g : Point d → F} {σ : Point d} (h : ∀ θ (r : ℝ), g (θ + r • σ) = g θ)
    (τ θ : Point d) (r : ℝ) : lineAvg τ g (θ + r • σ) = lineAvg τ g θ := by
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  change g (θ + r • σ + s • τ) = g (θ + s • τ)
  rw [add_right_comm]
  exact h _ r

/-- Averaging along a line does not change the mean. -/
public theorem average_lineAvg {g : Point d → F} (hg : Continuous g) (hp : Periodic g) (τ : Point d) :
    average (lineAvg τ g) = average g := by
  obtain ⟨C, hC⟩ := periodic_bounded hg hp
  have hi : Integrable (Function.uncurry fun (θ : Point d) (s : ℝ) => g (θ + s • τ))
      ((torus d).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    refine Integrable.of_bound ?_ C (ae_of_all _ fun z => hC _)
    exact (show Continuous (fun z : Point d × ℝ => g (z.1 + z.2 • τ)) by fun_prop).aestronglyMeasurable
  have h (s : ℝ) : (∫ θ, g (θ + s • τ) ∂torus d) = average g := Decay.average_add hg hp (s • τ)
  unfold average lineAvg
  rw [integral_integral_swap hi]
  simp only [h, integral_const, probReal_univ, one_smul]
  rfl

/-- The composition of the averages along a list of lines. -/
@[expose] public def iterAvg : List (Point d) → (Point d → F) → Point d → F
  | [], g => g
  | τ :: l, g => iterAvg l (lineAvg τ g)

public theorem iterAvg_smooth (l : List (Point d)) {g : Point d → F} (hg : TorusSmooth g) :
    TorusSmooth (iterAvg l g) := by
  induction l generalizing g with
  | nil => exact hg
  | cons τ l ih => exact ih (lineAvg_smooth hg τ)

omit [CompleteSpace F] in
public theorem iterAvg_invariant (l : List (Point d)) {g : Point d → F} {σ : Point d}
    (h : ∀ θ (r : ℝ), g (θ + r • σ) = g θ) : ∀ θ (r : ℝ), iterAvg l g (θ + r • σ) = iterAvg l g θ := by
  induction l generalizing g with
  | nil => exact h
  | cons τ l ih => exact ih fun θ r => lineAvg_invariant h τ θ r

public theorem iterAvg_along (l : List (Point d)) (hl : ∀ τ ∈ l, ∃ z : Fin d → ℤ, τ = lattice z)
    {g : Point d → F} (hg : TorusSmooth g) :
    ∀ τ ∈ l, ∀ θ (r : ℝ), iterAvg l g (θ + r • τ) = iterAvg l g θ := by
  induction l generalizing g with
  | nil => simp
  | cons σ l ih =>
    intro τ hτ
    rcases List.mem_cons.1 hτ with rfl | hτ'
    · obtain ⟨z, rfl⟩ := hl τ (List.mem_cons_self ..)
      exact iterAvg_invariant l fun θ r => lineAvg_along hg.2 z θ r
    · exact ih (fun τ h => hl τ (List.mem_cons_of_mem _ h)) (lineAvg_smooth hg σ) τ hτ'

/-- The means against functions which are constant along the lines do not change. -/
public theorem average_iterAvg (l : List (Point d)) {g : Point d → F} (hg : TorusSmooth g) {ψ : Point d → ℝ}
    (hψ : TorusSmooth ψ) (h : ∀ τ ∈ l, ∀ θ (r : ℝ), ψ (θ + r • τ) = ψ θ) :
    average (fun θ => ψ θ • iterAvg l g θ) = average (fun θ => ψ θ • g θ) := by
  induction l generalizing g with
  | nil => rfl
  | cons τ l ih =>
    rw [iterAvg, ih (lineAvg_smooth hg τ) fun σ hσ => h σ (List.mem_cons_of_mem _ hσ)]
    have he : (fun θ => ψ θ • lineAvg τ g θ) = lineAvg τ (fun θ => ψ θ • g θ) := by
      funext θ
      unfold lineAvg
      rw [← integral_smul]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      change ψ θ • g (θ + s • τ) = ψ (θ + s • τ) • g (θ + s • τ)
      rw [h τ (List.mem_cons_self ..)]
    rw [he]
    exact average_lineAvg (hψ.1.continuous.smul hg.1.continuous)
      (fun x z => by
        change ψ (x + lattice z) • g (x + lattice z) = ψ x • g x
        rw [hψ.2, hg.2]) τ

private theorem sq_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : Integrable f μ) (hf2 : Integrable (fun a => f a ^ 2) μ) :
    (∫ a, f a ∂μ) ^ 2 ≤ ∫ a, f a ^ 2 ∂μ := by
  set c := ∫ a, f a ∂μ with hc
  have h : 0 ≤ ∫ a, (f a - c) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have he : (fun a => (f a - c) ^ 2) = fun a => f a ^ 2 - 2 * c * f a + c ^ 2 := by
    funext a; ring
  have h1 : Integrable (fun a => f a ^ 2 - 2 * c * f a) μ := hf2.sub (hf.const_mul _)
  rw [he, integral_add h1 (integrable_const _), integral_sub hf2 (hf.const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul, ← hc] at h
  nlinarith

omit [CompleteSpace F] in
private theorem norm_lineAvg_sq {g : Point d → F} (hg : Continuous g) (τ θ : Point d) :
    ‖lineAvg τ g θ‖ ^ 2 ≤ lineAvg τ (fun x => ‖g x‖ ^ 2) θ := by
  have h1 : Continuous fun x => ‖g x‖ := hg.norm
  have h2 : Continuous fun x => ‖g x‖ ^ 2 := h1.pow 2
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2) ?_
  exact sq_integral_le (line_integrable h1 θ τ) (line_integrable h2 θ τ)

/-- The averages do not increase the mean square. -/
private theorem average_sq_lineAvg {g : Point d → F} (hg : TorusSmooth g) (τ : Point d) :
    average (fun θ => ‖lineAvg τ g θ‖ ^ 2) ≤ average (fun θ => ‖g θ‖ ^ 2) := by
  have h2 : Continuous fun x => ‖g x‖ ^ 2 := hg.1.continuous.norm.pow 2
  have hp : Periodic fun x => ‖g x‖ ^ 2 := fun x z => by change ‖g _‖ ^ 2 = _; rw [hg.2]
  rw [← average_lineAvg h2 hp τ]
  have hs : TorusSmooth (lineAvg τ g) := lineAvg_smooth hg τ
  have hc : Continuous (lineAvg τ (fun x => ‖g x‖ ^ 2)) := by
    refine continuous_of_dominated (bound := fun _ => (periodic_bounded h2 hp).choose)
      (fun x => (line_integrable h2 x τ).aestronglyMeasurable)
      (fun x => ae_of_all _ fun s => (periodic_bounded h2 hp).choose_spec _) (integrable_const _)
      (ae_of_all _ fun s => h2.comp (by fun_prop))
  have hp' : Periodic (lineAvg τ (fun x => ‖g x‖ ^ 2)) := fun x z => by
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    change ‖g (x + lattice z + s • τ)‖ ^ 2 = ‖g (x + s • τ)‖ ^ 2
    rw [add_right_comm, hg.2]
  refine integral_mono (torus_integrable (hs.1.continuous.norm.pow 2) fun x z => ?_)
    (torus_integrable hc hp') fun θ => norm_lineAvg_sq hg.1.continuous τ θ
  rw [hs.2]

/-- The derivative in the direction `τ`. -/
@[expose] public def dirDeriv (τ : Point d) (g : Point d → F) (θ : Point d) : F := fderiv ℝ g θ τ

omit [CompleteSpace F] in
public theorem dirDeriv_smooth {g : Point d → F} (hg : TorusSmooth g) (τ : Point d) :
    TorusSmooth (dirDeriv τ g) := by
  refine ⟨(hg.1.fderiv_right (by exact le_rfl)).clm_apply contDiff_const, fun x z => ?_⟩
  unfold dirDeriv
  have h := fderiv_comp_add_right (𝕜 := ℝ) (f := g) (x := x) (lattice z)
  rw [show (fun y => g (y + lattice z)) = g from funext fun y => hg.2 y z] at h
  rw [← h]

omit [CompleteSpace F] in
private theorem dirDeriv_lineAvg {g : Point d → F} (hg : TorusSmooth g) (σ τ : Point d) :
    dirDeriv σ (lineAvg τ g) = lineAvg τ (dirDeriv σ g) := by
  funext θ
  obtain ⟨C, hC⟩ := jet_bounded hg 1
  obtain ⟨C0, hC0⟩ := periodic_bounded hg.1.continuous hg.2
  have hd (x : Point d) (s : ℝ) : HasFDerivAt (fun y => g (y + s • τ)) (fderiv ℝ g (x + s • τ)) x := by
    have h1 : HasFDerivAt (fun y : Point d => y + s • τ) (ContinuousLinearMap.id ℝ (Point d)) x :=
      (hasFDerivAt_id x).add_const _
    have h2 := (hg.1.differentiable (by simp) (x + s • τ)).hasFDerivAt
    exact HasFDerivAt.comp (g := g) (f := fun y : Point d => y + s • τ) x h2 h1
  have hcd : Continuous (fun s : ℝ => fderiv ℝ g (θ + s • τ)) :=
    (hg.1.continuous_fderiv (by simp)).comp (by fun_prop)
  have h : HasFDerivAt (lineAvg τ g) (∫ s in Ioc (0 : ℝ) 1, fderiv ℝ g (θ + s • τ)) θ := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) (bound := fun _ => C)
      (F := fun x s => g (x + s • τ)) (F' := fun x s => fderiv ℝ g (x + s • τ)) univ_mem
      (Eventually.of_forall fun x => (line_integrable hg.1.continuous x τ).aestronglyMeasurable)
      (line_integrable hg.1.continuous θ τ) hcd.aestronglyMeasurable
      (ae_of_all _ fun s x _ => ?_) (integrable_const _) (ae_of_all _ fun s x _ => hd x s)
    simpa only [norm_iteratedFDeriv_one] using hC (x + s • τ)
  unfold dirDeriv
  rw [h.fderiv, ContinuousLinearMap.integral_apply hcd.integrableOn_Ioc]
  rfl

private theorem sq_sub_lineAvg {g : Point d → F} (hg : TorusSmooth g) (τ θ : Point d) :
    ‖g θ - lineAvg τ g θ‖ ^ 2 ≤ lineAvg τ (fun x => ‖dirDeriv τ g x‖ ^ 2) θ := by
  have hD := (dirDeriv_smooth hg τ).1.continuous
  have hi := line_integrable hD.norm θ τ
  have hbound (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) :
      ‖g (θ + s • τ) - g θ‖ ≤ lineAvg τ (fun x => ‖dirDeriv τ g x‖) θ := by
    have hder (r : ℝ) : HasDerivAt (fun r : ℝ => g (θ + r • τ)) (dirDeriv τ g (θ + r • τ)) r := by
      have hline : HasDerivAt (fun r : ℝ => θ + r • τ) τ r := by
        simpa only [id_eq, one_smul] using ((hasDerivAt_id r).smul_const τ).const_add θ
      exact HasFDerivAt.comp_hasDerivAt (l := g) (f := fun r : ℝ => θ + r • τ) r
        (hg.1.differentiable (by simp) _).hasFDerivAt hline
    have hc : Continuous fun r : ℝ => dirDeriv τ g (θ + r • τ) := hD.comp (by fun_prop)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
      (fun r _ => hder r) (hc.intervalIntegrable _ _)
    rw [zero_smul, add_zero] at hftc
    rw [← hftc, intervalIntegral.integral_of_le hs.1.le]
    refine (norm_integral_le_integral_norm _).trans ?_
    exact setIntegral_mono_set hi (ae_of_all _ fun _ => norm_nonneg _)
      (Ioc_subset_Ioc_right hs.2).eventuallyLE
  have h1 : ‖g θ - lineAvg τ g θ‖ ≤ lineAvg τ (fun x => ‖dirDeriv τ g x‖) θ := by
    have he : g θ - lineAvg τ g θ = ∫ s in Ioc (0 : ℝ) 1, (g θ - g (θ + s • τ)) := by
      rw [integral_sub (integrable_const _) (line_integrable hg.1.continuous θ τ), integral_const,
        probReal_univ, one_smul]
      rfl
    rw [he]
    refine (norm_integral_le_of_norm_le (g := fun _ => lineAvg τ (fun x => ‖dirDeriv τ g x‖) θ)
      (integrable_const _) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
      rw [norm_sub_rev]
      exact hbound s hs
    · rw [integral_const, probReal_univ, one_smul]
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  exact sq_integral_le hi (line_integrable (hD.norm.pow 2) θ τ)

/-- Poincaré inequality for one line. -/
private theorem poincare_line {g : Point d → F} (hg : TorusSmooth g) (τ : Point d) :
    average (fun θ => ‖g θ - lineAvg τ g θ‖ ^ 2) ≤ average (fun θ => ‖dirDeriv τ g θ‖ ^ 2) := by
  have hD := dirDeriv_smooth hg τ
  have h2 : Continuous fun x => ‖dirDeriv τ g x‖ ^ 2 := hD.1.continuous.norm.pow 2
  have hp : Periodic fun x => ‖dirDeriv τ g x‖ ^ 2 := fun x z => by
    change ‖dirDeriv τ g _‖ ^ 2 = _
    rw [hD.2]
  rw [← average_lineAvg h2 hp τ]
  have hs := lineAvg_smooth hg τ
  have hc : Continuous (lineAvg τ (fun x => ‖dirDeriv τ g x‖ ^ 2)) := by
    refine continuous_of_dominated (bound := fun _ => (periodic_bounded h2 hp).choose)
      (fun x => (line_integrable h2 x τ).aestronglyMeasurable)
      (fun x => ae_of_all _ fun s => (periodic_bounded h2 hp).choose_spec _) (integrable_const _)
      (ae_of_all _ fun s => h2.comp (by fun_prop))
  have hp' : Periodic (lineAvg τ (fun x => ‖dirDeriv τ g x‖ ^ 2)) := fun x z => by
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    change ‖dirDeriv τ g (x + lattice z + s • τ)‖ ^ 2 = ‖dirDeriv τ g (x + s • τ)‖ ^ 2
    rw [add_right_comm, hD.2]
  refine integral_mono (torus_integrable ((hg.1.continuous.sub hs.1.continuous).norm.pow 2) fun x z => ?_)
    (torus_integrable hc hp') fun θ => sq_sub_lineAvg hg τ θ
  rw [hg.2, hs.2]

omit [NormedSpace ℝ F] [CompleteSpace F] in
private theorem sq_norm_add_le (a b : F) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2).trans ?_
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- Poincaré inequality for a list of lines. -/
public theorem poincare_iterAvg (l : List (Point d)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Point d → F, TorusSmooth g →
    average (fun θ => ‖g θ - iterAvg l g θ‖ ^ 2) ≤
      C * (l.map fun τ => average (fun θ => ‖dirDeriv τ g θ‖ ^ 2)).sum := by
  induction l with
  | nil =>
    refine ⟨0, le_rfl, fun g _ => ?_⟩
    simp [iterAvg, average]
  | cons τ l ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨2 + 2 * C, by positivity, fun g hg => ?_⟩
    have hA := lineAvg_smooth hg τ
    have hI := iterAvg_smooth l hA
    have hint {u : Point d → F} (hu : TorusSmooth u) : Integrable (fun θ => ‖u θ‖ ^ 2) (torus d) :=
      torus_integrable (hu.1.continuous.norm.pow 2) fun x z => by
        rw [hu.2]
    have hsub {u v : Point d → F} (hu : TorusSmooth u) (hv : TorusSmooth v) :
        TorusSmooth (fun θ => u θ - v θ) :=
      ⟨hu.1.sub hv.1, fun x z => by change u _ - v _ = _; rw [hu.2, hv.2]⟩
    have h1 : average (fun θ => ‖g θ - iterAvg l (lineAvg τ g) θ‖ ^ 2) ≤
        2 * average (fun θ => ‖g θ - lineAvg τ g θ‖ ^ 2) +
          2 * average (fun θ => ‖lineAvg τ g θ - iterAvg l (lineAvg τ g) θ‖ ^ 2) := by
      have i1 := (hint (hsub hg hA)).const_mul 2
      have i2 := (hint (hsub hA hI)).const_mul 2
      unfold average
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
      refine integral_mono (hint (hsub hg hI)) (i1.add i2) fun θ => ?_
      have := sq_norm_add_le (g θ - lineAvg τ g θ) (lineAvg τ g θ - iterAvg l (lineAvg τ g) θ)
      rwa [sub_add_sub_cancel] at this
    have h2 : (l.map fun σ => average (fun θ => ‖dirDeriv σ (lineAvg τ g) θ‖ ^ 2)).sum ≤
        (l.map fun σ => average (fun θ => ‖dirDeriv σ g θ‖ ^ 2)).sum := by
      refine List.sum_le_sum fun σ _ => ?_
      rw [dirDeriv_lineAvg hg σ τ]
      exact average_sq_lineAvg (dirDeriv_smooth hg σ) τ
    have hnn (σ : Point d) : 0 ≤ average (fun θ => ‖dirDeriv σ g θ‖ ^ 2) :=
      integral_nonneg fun _ => sq_nonneg _
    have hS : 0 ≤ (l.map fun σ => average (fun θ => ‖dirDeriv σ g θ‖ ^ 2)).sum :=
      List.sum_nonneg fun a ha => by
        obtain ⟨σ, _, rfl⟩ := List.mem_map.1 ha
        exact hnn σ
    have h3 := poincare_line hg τ
    have h4 := (h _ hA).trans (mul_le_mul_of_nonneg_left h2 hC)
    change average (fun θ => ‖g θ - iterAvg l (lineAvg τ g) θ‖ ^ 2) ≤ _
    rw [List.map_cons, List.sum_cons]
    nlinarith [hnn τ, mul_nonneg hC (hnn τ)]

/-! ## The lines of the plane -/

/-- Integer vectors which span the hyperplane orthogonal to `k`. -/
@[expose] public def planeVector (k : Fin d → ℤ) (p : Fin d × Fin d) : Fin d → ℤ :=
  Pi.single p.1 (k p.2) - Pi.single p.2 (k p.1)

@[expose] public def planeLines (k : Fin d → ℤ) : List (Point d) :=
  (Finset.univ : Finset (Fin d × Fin d)).toList.map fun p => lattice (planeVector k p)

public theorem mem_planeLines (k : Fin d → ℤ) (τ : Point d) :
    τ ∈ planeLines k ↔ ∃ p, lattice (planeVector k p) = τ := by
  simp [planeLines]

private theorem lattice_planeVector (k : Fin d → ℤ) (p : Fin d × Fin d) :
    lattice (planeVector k p) =
      (k p.2 : ℝ) • EuclideanSpace.single p.1 (1 : ℝ) - (k p.1 : ℝ) • EuclideanSpace.single p.2 (1 : ℝ) := by
  ext i
  simp only [lattice, vec, planeVector, Pi.sub_apply, Pi.single_apply, Int.cast_sub, PiLp.sub_apply,
    PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs <;> simp

public theorem inner_planeVector (k : Fin d → ℤ) (p : Fin d × Fin d) :
    inner ℝ (direction k) (lattice (planeVector k p)) = 0 := by
  have h (i : Fin d) : inner ℝ (lattice k) (EuclideanSpace.single i (1 : ℝ)) = (k i : ℝ) := by
    simp [EuclideanSpace.inner_single_right, lattice, vec]
  rw [direction, real_inner_smul_left, lattice_planeVector, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right, h, h]
  ring

private theorem sum_planeVector (k : Fin d → ℤ) (x : Point d) (hx : inner ℝ (lattice k) x = 0) :
    ∑ p : Fin d × Fin d, (x p.1 * k p.2) • lattice (planeVector k p) = ‖lattice k‖ ^ 2 • x := by
  have hk : ∑ j, (k j : ℝ) * (k j : ℝ) = ‖lattice k‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [lattice, vec, pow_two]
  have hx' : ∑ i, x i * (k i : ℝ) = 0 := by
    rw [← hx, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => by simp [lattice, vec]
  have hs (f : Fin d → ℝ) : ∑ i, f i • EuclideanSpace.single i (1 : ℝ) = WithLp.toLp 2 f := by
    ext j
    simp [Pi.single_apply]
  have h1 : ∑ p : Fin d × Fin d, (x p.1 * k p.2 * k p.2) • EuclideanSpace.single p.1 (1 : ℝ) =
      ‖lattice k‖ ^ 2 • x := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.sum_smul, mul_assoc, ← Finset.mul_sum, hk]
    rw [hs]
    ext j
    simp [mul_comm]
  have h2 : ∑ p : Fin d × Fin d, (x p.1 * k p.2 * k p.1) • EuclideanSpace.single p.2 (1 : ℝ) = 0 := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : ∑ i, x i * (k j : ℝ) * (k i : ℝ) = (k j : ℝ) * ∑ i, x i * (k i : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    dsimp only
    rw [← Finset.sum_smul, this, hx', mul_zero, zero_smul]
  simp only [lattice_planeVector, smul_sub, smul_smul, Finset.sum_sub_distrib]
  rw [h1, h2, sub_zero]

/-- A function which is invariant along the lines of the plane depends on `direction k · θ` only. -/
public theorem plane_of_lines {G : Type*} (k : Fin d → ℤ) (hk : k ≠ 0) {g : Point d → G}
    (h : ∀ τ ∈ planeLines k, ∀ θ (r : ℝ), g (θ + r • τ) = g θ) (θ θ' : Point d)
    (hθ : inner ℝ (direction k) θ = inner ℝ (direction k) θ') : g θ = g θ' := by
  have hN : ‖lattice k‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    intro h0
    refine hk (funext fun i => ?_)
    have := congrArg (fun v : Point d => v i) h0
    simpa [lattice, vec] using this
  have hx : inner ℝ (lattice k) (θ - θ') = 0 := by
    have : inner ℝ (direction k) (θ - θ') = 0 := by rw [inner_sub_right, hθ, sub_self]
    rwa [direction, real_inner_smul_left, mul_eq_zero, or_iff_right (inv_ne_zero hN)] at this
  have hsum (s : Finset (Fin d × Fin d)) (c : Fin d × Fin d → ℝ) (y : Point d) :
      g (y + ∑ p ∈ s, c p • lattice (planeVector k p)) = g y := by
    classical
    induction s using Finset.induction_on generalizing y with
    | empty => simp
    | insert p s hp ih =>
      rw [Finset.sum_insert hp, ← add_assoc, ih, h _ ((mem_planeLines k _).2 ⟨p, rfl⟩)]
  have he : θ = θ' + ∑ p : Fin d × Fin d,
      ((‖lattice k‖ ^ 2)⁻¹ * ((θ - θ') p.1 * k p.2)) • lattice (planeVector k p) := by
    simp only [← smul_smul (‖lattice k‖ ^ 2)⁻¹]
    rw [← Finset.smul_sum, sum_planeVector k _ hx, inv_smul_smul₀ (pow_ne_zero 2 hN), add_sub_cancel]
  conv_lhs => rw [he]
  exact hsum _ _ _

end BoundaryLayers.RationalLayer
