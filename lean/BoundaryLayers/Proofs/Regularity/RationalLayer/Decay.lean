/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.RationalLayer.Average
public import BoundaryLayers.Defs.Lift.Energy
import BoundaryLayers.Proofs.Regularity.RationalLayer.Smooth
import BoundaryLayers.Proofs.Lift.TailEnergy.Assembly
import all BoundaryLayers.Proofs.Expansion.Decay.FreePart
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! At a rational direction the gradient of every layer in the energy class decays exponentially, uniformly in the
phase. The flux through a plane has mean zero, so the Poincaré inequality on the planes bounds the energy
beyond a depth by the energy density at this depth. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers.RationalLayer

variable {d m : ℕ}

public abbrev CArg (d : ℕ) := Point d × ℝ

public theorem smoothAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : Point d × ℝ → E}
    (hv : SmoothNear (cylinder d) v) {z : Point d × ℝ} (hz : 0 ≤ z.2) : ContDiffAt ℝ ∞ v z := by
  obtain ⟨U, hU, hsub, hv⟩ := hv
  exact hv.contDiffAt (hU.mem_nhds (hsub hz))

public theorem slice_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : Point d × ℝ → E}
    (hv : SmoothNear (cylinder d) v) (hp : ∀ t ≥ 0, Periodic (fun θ => v (θ, t))) {t : ℝ} (ht : 0 ≤ t) :
    TorusSmooth (fun θ => v (θ, t)) :=
  ⟨contDiff_iff_contDiffAt.mpr fun θ => (smoothAt hv (z := (θ, t)) ht).comp θ
    (contDiffAt_id.prodMk contDiffAt_const), hp t ht⟩

private theorem slice_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : Point d × ℝ → E}
    (hv : SmoothNear (cylinder d) v) (θ a : Point d) {t : ℝ} (ht : 0 ≤ t) :
    fderiv ℝ (fun x => v (x, t)) θ a = fderiv ℝ v (θ, t) (a, 0) := by
  have hp : HasFDerivAt (fun x : Point d => (x, t)) (ContinuousLinearMap.inl ℝ (Point d) ℝ) θ :=
    hasFDerivAt_prodMk_left θ t
  have h := HasFDerivAt.comp (g := v) (f := fun x : Point d => (x, t)) θ
    ((smoothAt hv (z := (θ, t)) ht).differentiableAt (by simp)).hasFDerivAt hp
  exact congrArg (fun L : Point d →L[ℝ] E => L a) h.fderiv

public theorem direction_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : Point d × ℝ → E}
    (hv : SmoothNear (cylinder d) v) (a : CArg d) : SmoothNear (cylinder d) (fun z => fderiv ℝ v z a) := by
  obtain ⟨U, hU, hsub, hv⟩ := hv
  exact ⟨U, hU, hsub, (hv.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const⟩

public theorem direction_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : Point d × ℝ → E}
    (hp : ∀ t ≥ 0, Periodic (fun θ => v (θ, t))) (a : CArg d) :
    ∀ t > 0, Periodic (fun θ => fderiv ℝ v (θ, t) a) := by
  intro t ht θ z
  have he : (fun y : CArg d => v (y + (lattice z, 0))) =ᶠ[𝓝 (θ, t)] v := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds (show (0 : ℝ) < (θ, t).2 from ht)]
      with y hy
    have := hp y.2 (le_of_lt hy) y.1 z
    rwa [show y + (lattice z, 0) = (y.1 + lattice z, y.2) from Prod.ext rfl (add_zero _)]
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_right] at h
  change fderiv ℝ v (θ + lattice z, t) a = _
  rw [show ((θ + lattice z, t) : CArg d) = (θ, t) + (lattice z, 0) from Prod.ext rfl (add_zero t).symm, h]

/-! ## Integrals over the phase at one depth -/

private def phaseBox (d : ℕ) : Set (Point d) := (WithLp.toLp 2) '' (univ.pi fun _ : Fin d => Icc (0 : ℝ) 1)

private theorem phaseBox_compact : IsCompact (phaseBox d) :=
  (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)

private theorem ae_phaseBox : ∀ᵐ θ ∂torus d, θ ∈ phaseBox d := by
  have hm : MeasurableSet (cell d) := by
    rw [show cell d = ⋂ i : Fin d, {x : Point d | x i ∈ Ico (0 : ℝ) 1} by ext x; simp [cell]]
    exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (PiLp.continuous_apply 2 _ i).measurable
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (Point d))) hm] with x hx
  exact ⟨fun i => x i, fun i _ => ⟨(hx i).1, (hx i).2.le⟩, rfl⟩

private theorem phase_continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : Point d × ℝ → E} (hh : SmoothNear (cylinder d) h) :
    ContinuousOn (fun s => ∫ θ, h (θ, s) ∂torus d) (Ici 0) := by
  intro s hs
  have hc : ContinuousOn h (phaseBox d ×ˢ Icc 0 (s + 1)) := fun z hz =>
    (smoothAt hh hz.2.1).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (phaseBox_compact.prod isCompact_Icc).exists_bound_of_continuousOn hc
  have hnear : ∀ᶠ t in 𝓝[Ici 0] s, 0 ≤ t ∧ t ≤ s + 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds (lt_add_one s))] with t h0 h1
    exact ⟨h0, h1⟩
  refine continuousWithinAt_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [hnear] with t ht
    have : Continuous fun θ => h (θ, t) := continuous_iff_continuousAt.2 fun θ =>
      (smoothAt hh (z := (θ, t)) ht.1).continuousAt.comp (f := fun θ => (θ, t)) (by fun_prop)
    exact this.aestronglyMeasurable
  · filter_upwards [hnear] with t ht
    filter_upwards [ae_phaseBox (d := d)] with θ hθ
    exact hC _ ⟨hθ, ht⟩
  · exact ae_of_all _ fun θ => ((smoothAt hh (z := (θ, s)) hs).continuousAt.comp
      (f := fun t => (θ, t)) (by fun_prop)).continuousWithinAt

private theorem phase_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : Point d × ℝ → E} (hh : SmoothNear (cylinder d) h) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s => ∫ θ, h (θ, s) ∂torus d) (∫ θ, fderiv ℝ h (θ, s) (0, 1) ∂torus d) s := by
  have hD := direction_smooth hh (0, 1)
  have hslice (g : CArg d → E) (hg : SmoothNear (cylinder d) g) (t : ℝ) (ht : 0 ≤ t) :
      Continuous fun θ => g (θ, t) := continuous_iff_continuousAt.2 fun θ =>
    (smoothAt hg (z := (θ, t)) ht).continuousAt.comp (f := fun θ => (θ, t)) (by fun_prop)
  have hc : ContinuousOn (fun z => fderiv ℝ h z (0, 1)) (phaseBox d ×ˢ Icc (s / 2) (2 * s)) := fun z hz =>
    (smoothAt hD (le_trans (by positivity) hz.2.1)).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (phaseBox_compact.prod isCompact_Icc).exists_bound_of_continuousOn hc
  have hint : Integrable (fun θ => h (θ, s)) (torus d) := by
    have hc0 : ContinuousOn (fun θ => h (θ, s)) (phaseBox d) := (hslice h hh s hs.le).continuousOn
    obtain ⟨B, hB⟩ := phaseBox_compact.exists_bound_of_continuousOn hc0
    exact Integrable.of_bound (hslice h hh s hs.le).aestronglyMeasurable B
      (by filter_upwards [ae_phaseBox (d := d)] with θ hθ using hB θ hθ)
  have hI : Ioo (s / 2) (2 * s) ∈ 𝓝 s := Ioo_mem_nhds (by linarith) (by linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := torus d) (F := fun t θ => h (θ, t))
    (F' := fun t θ => fderiv ℝ h (θ, t) (0, 1)) (x₀ := s) (bound := fun _ => C) hI ?_ hint
    (hslice _ hD s hs.le).aestronglyMeasurable ?_ (integrable_const _) ?_).2
  · filter_upwards [hI] with t ht
    exact (hslice h hh t (le_trans (by positivity) ht.1.le)).aestronglyMeasurable
  · filter_upwards [ae_phaseBox (d := d)] with θ hθ t ht
    exact hC _ ⟨hθ, Ioo_subset_Icc_self ht⟩
  · refine ae_of_all _ fun θ t ht => ?_
    have h0 : 0 ≤ t := le_trans (by positivity) ht.1.le
    exact ((smoothAt hh (z := (θ, t)) h0).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t θ).prodMk (hasDerivAt_id t))

/-- The mean of a derivative of a periodic function is zero. -/
private theorem average_fderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Point d → E} (hf : TorusSmooth f) (a : Point d) : (∫ θ, fderiv ℝ f θ a ∂torus d) = 0 := by
  have hD : Continuous fun θ => fderiv ℝ f θ a := (dirDeriv_smooth hf a).1.continuous
  obtain ⟨C, hC⟩ := jet_bounded hf 1
  have h : HasDerivAt (fun r : ℝ => ∫ θ, f (θ + r • a) ∂torus d)
      (∫ θ, fderiv ℝ f (θ + (0 : ℝ) • a) a ∂torus d) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := torus d)
      (F := fun (r : ℝ) θ => f (θ + r • a)) (F' := fun (r : ℝ) θ => fderiv ℝ f (θ + r • a) a)
      (x₀ := (0 : ℝ)) (s := univ) (bound := fun _ => C * ‖a‖) univ_mem
      (Eventually.of_forall fun r => (hf.1.continuous.comp (by fun_prop)).aestronglyMeasurable)
      ?_ ?_ ?_ (integrable_const _) ?_).2
    · simpa using torus_integrable hf.1.continuous hf.2
    · simpa using hD.aestronglyMeasurable
    · refine ae_of_all _ fun θ r _ => (ContinuousLinearMap.le_opNorm _ _).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      simpa only [norm_iteratedFDeriv_one] using hC (θ + r • a)
    · refine ae_of_all _ fun θ r _ => ?_
      have hline : HasDerivAt (fun r : ℝ => θ + r • a) a r := by
        simpa only [id_eq, one_smul] using ((hasDerivAt_id r).smul_const a).const_add θ
      exact HasFDerivAt.comp_hasDerivAt (l := f) (f := fun r : ℝ => θ + r • a) r
        (hf.1.differentiable (by simp) _).hasFDerivAt hline
  have h0 : (fun r : ℝ => ∫ θ, f (θ + r • a) ∂torus d) = fun _ => ∫ θ, f θ ∂torus d :=
    funext fun r => Decay.average_add hf.1.continuous hf.2 (r • a)
  rw [h0] at h
  simpa using h.unique (hasDerivAt_const 0 _)

/-- Integration by parts over the phase. -/
private theorem parts {f g : Point d → Value m} (hf : TorusSmooth f) (hg : TorusSmooth g) (a : Point d) :
    (∫ θ, inner ℝ (fderiv ℝ f θ a) (g θ) ∂torus d) = -∫ θ, inner ℝ (f θ) (fderiv ℝ g θ a) ∂torus d := by
  have hfg : TorusSmooth fun θ => inner ℝ (f θ) (g θ) :=
    ⟨hf.1.inner ℝ hg.1, fun x z => by change inner ℝ (f _) (g _) = _; rw [hf.2, hg.2]⟩
  have h := average_fderiv hfg a
  have hpt (θ : Point d) : fderiv ℝ (fun θ => inner ℝ (f θ) (g θ)) θ a =
      inner ℝ (f θ) (fderiv ℝ g θ a) + inner ℝ (fderiv ℝ f θ a) (g θ) :=
    fderiv_inner_apply ℝ (hf.1.differentiable (by simp) θ) (hg.1.differentiable (by simp) θ) a
  simp only [hpt] at h
  have i1 : Integrable (fun θ => inner ℝ (f θ) (fderiv ℝ g θ a)) (torus d) :=
    torus_integrable (hf.1.continuous.inner (dirDeriv_smooth hg a).1.continuous) fun x z => by
      change inner ℝ (f _) (dirDeriv a g _) = inner ℝ (f x) (dirDeriv a g x)
      rw [hf.2, (dirDeriv_smooth hg a).2]
  have i2 : Integrable (fun θ => inner ℝ (fderiv ℝ f θ a) (g θ)) (torus d) :=
    torus_integrable ((dirDeriv_smooth hf a).1.continuous.inner hg.1.continuous) fun x z => by
      change inner ℝ (dirDeriv a f _) (g _) = inner ℝ (dirDeriv a f x) (g x)
      rw [hg.2, (dirDeriv_smooth hf a).2]
  rw [integral_add i1 i2] at h
  linarith

/-! ## The layer -/

private theorem flux_smooth {A : Coeff d m} (hA : SmoothCoefficients A) {n : Point d} {v : LiftFunction d m}
    (hv : LiftClass n v) (i : Fin d) : SmoothNear (cylinder d) (liftFlux A n v i) := by
  obtain ⟨U, hU, hsub, hs⟩ := hv.1
  refine ⟨U, hU, hsub, contDiffOn_piLp' 2 fun α => ?_⟩
  change ContDiffOn ℝ ∞ (fun z : CArg d => ∑ j, ∑ β, A (z.1 - z.2 • n) i j α β * liftDeriv n j v z β) U
  refine ContDiffOn.sum fun j _ => ContDiffOn.sum fun β _ => ?_
  have hD : ContDiffOn ℝ ∞ (liftDeriv n j v) U := (hs.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  exact ((hA.2 i j α β).comp (show ContDiff ℝ ∞ (fun z : CArg d => z.1 - z.2 • n) by fun_prop)).contDiffOn.mul
    ((contDiffOn_piLp 2).1 hD β)

public theorem flux_periodic {A : Coeff d m} (hA : SmoothCoefficients A) {n : Point d} {v : LiftFunction d m}
    (i : Fin d) {t : ℝ} (hD : ∀ j, Periodic fun θ => liftDeriv n j v (θ, t)) :
    Periodic fun θ => liftFlux A n v i (θ, t) := by
  intro θ z
  refine PiLp.ext fun α => ?_
  change ∑ j, ∑ β, A (θ + lattice z - t • n) i j α β * liftDeriv n j v (θ + lattice z, t) β =
    ∑ j, ∑ β, A (θ - t • n) i j α β * liftDeriv n j v (θ, t) β
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => ?_
  have hD' : liftDeriv n j v (θ + lattice z, t) = liftDeriv n j v (θ, t) := hD j θ z
  rw [hD', show θ + lattice z - t • n = (θ - t • n) + lattice z by abel, hA.1]

/-- The energy of the slice at depth `s` decays exponentially. -/
private theorem energy_decay {A : Coeff d m} {ell : ℝ} (hA : SmoothCoefficients A) (he : Elliptic ell A)
    {k : Fin d → ℤ} (hk : k ≠ 0) (hn : ‖direction k‖ = 1) {v : LiftFunction d m}
    (hv : LiftClass (direction k) v) (heq : LiftEquation A (direction k) v) :
    ∃ G0 c : ℝ, 0 ≤ G0 ∧ 0 < c ∧ ∀ T, 0 ≤ T → ∀ S, T ≤ S →
      (∫ s in Ioc T S, ∫ θ, ∑ i, ‖liftDeriv (direction k) i v (θ, s)‖ ^ 2 ∂torus d) ≤
        G0 * Real.exp (-(c * T)) := by
  set n := direction k with hndef
  let D := fun i => liftDeriv n i v
  let Q := fun i => liftFlux A n v i
  let N : CArg d → Value m := fun z => ∑ i, n i • Q i z
  let W : CArg d → ℝ := fun z => ∑ i, ‖D i z‖ ^ 2
  have hD (i) : SmoothNear (cylinder d) (D i) := direction_smooth hv.1 _
  have hQ (i) : SmoothNear (cylinder d) (Q i) := flux_smooth hA hv i
  have hN : SmoothNear (cylinder d) N := by
    choose U hU hsub hs using hQ
    exact ⟨⋂ i, U i, isOpen_iInter_of_finite hU, subset_iInter hsub,
      ContDiffOn.sum fun i _ => ((hs i).mono (iInter_subset _ i)).const_smul (n i)⟩
  have hW : SmoothNear (cylinder d) W := by
    choose U hU hsub hs using hD
    exact ⟨⋂ i, U i, isOpen_iInter_of_finite hU, subset_iInter hsub,
      ContDiffOn.sum fun i _ => ((hs i).mono (iInter_subset _ i)).norm_sq ℝ⟩
  have hDp (i) : ∀ t ≥ 0, Periodic fun θ => D i (θ, t) := by
    intro t ht θ z
    have hc (x : Point d) : ContinuousOn (fun t => D i (x, t)) (Ici 0) := fun s hs =>
      ((smoothAt (hD i) (z := (x, s)) hs).continuousAt.comp (f := fun s => (x, s)) (by fun_prop)).continuousWithinAt
    have h : EqOn (fun t => D i (θ + lattice z, t)) (fun t => D i (θ, t)) (Ioi 0) := fun s hs =>
      direction_periodic hv.2.1 _ s hs θ z
    exact h.of_subset_closure (hc _) (hc _) Ioi_subset_Ici_self (by rw [closure_Ioi]) ht
  have hQp (i) : ∀ t ≥ 0, Periodic fun θ => Q i (θ, t) := fun t ht =>
    flux_periodic hA i fun j => hDp j t ht
  have hNp : ∀ t ≥ 0, Periodic fun θ => N (θ, t) := fun t ht θ z =>
    Finset.sum_congr rfl fun i _ => congrArg (n i • ·) (hQp i t ht θ z)
  have hWp : ∀ t ≥ 0, Periodic fun θ => W (θ, t) := fun t ht θ z =>
    Finset.sum_congr rfl fun i _ => congrArg (fun x => ‖x‖ ^ 2) (hDp i t ht θ z)
  have hNp' (s : ℝ) (hs : 0 ≤ s) (x : Point d) (y : Fin d → ℤ) : N (x + lattice y, s) = N (x, s) := hNp s hs x y
  have hQp' (i : Fin d) (s : ℝ) (hs : 0 ≤ s) (x : Point d) (y : Fin d → ℤ) :
      Q i (x + lattice y, s) = Q i (x, s) := hQp i s hs x y
  have hWs (s : ℝ) (hs : 0 ≤ s) := slice_smooth hW hWp hs
  have hNs (s : ℝ) (hs : 0 ≤ s) := slice_smooth hN hNp hs
  have hQs (i) (s : ℝ) (hs : 0 ≤ s) := slice_smooth (hQ i) (hQp i) hs
  have hvs (s : ℝ) (hs : 0 ≤ s) := slice_smooth hv.1 hv.2.1 hs
  have hWint (s : ℝ) (hs : 0 ≤ s) : Integrable (fun θ => W (θ, s)) (torus d) :=
    torus_integrable (hWs s hs).1.continuous (hWs s hs).2
  -- the coefficient bound
  have hbound : ∃ M : ℝ, 0 ≤ M ∧ ∀ z : CArg d, ‖N z‖ ^ 2 ≤ M * W z := by
    have hA' (i j : Fin d) (α β : Fin m) : ∃ C, ∀ y, ‖A y i j α β‖ ≤ C :=
      periodic_bounded (hA.2 i j α β).continuous fun y z => by rw [hA.1]
    choose C hC using hA'
    set K := ∑ i, ∑ j, ∑ α, ∑ β, ‖C i j α β‖ with hK
    have hCK (i j α β) (y : Point d) : ‖A y i j α β‖ ≤ K := by
      refine (hC i j α β y).trans ((Real.le_norm_self _).trans ?_)
      refine le_trans ?_ (Finset.single_le_sum (fun i _ => by positivity) (Finset.mem_univ i))
      refine le_trans ?_ (Finset.single_le_sum (fun j _ => by positivity) (Finset.mem_univ j))
      refine le_trans ?_ (Finset.single_le_sum (fun α _ => by positivity) (Finset.mem_univ α))
      exact Finset.single_le_sum (f := fun β => ‖C i j α β‖) (fun β _ => norm_nonneg _) (Finset.mem_univ β)
    have hK0 : 0 ≤ K := by rw [hK]; positivity
    have hDW (j) (z : CArg d) : ‖D j z‖ ≤ Real.sqrt (W z) :=
      Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => ‖D i z‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ j))
    let B : ℝ := ∑ i, ‖n i‖ * ∑ _α : Fin m, ∑ _j : Fin d, ∑ _β : Fin m, K
    have hB : 0 ≤ B := by dsimp [B]; positivity
    refine ⟨B ^ 2, sq_nonneg _, fun z => ?_⟩
    have hW0 : 0 ≤ W z := by dsimp [W]; positivity
    have hQn (i) : ‖Q i z‖ ≤ (∑ _α : Fin m, ∑ _j : Fin d, ∑ _β : Fin m, K) * Real.sqrt (W z) := by
      have h1 : ‖Q i z‖ ≤ ∑ α, ‖Q i z α‖ := by
        conv_lhs => rw [← (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr (Q i z)]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
        rw [norm_smul, (EuclideanSpace.basisFun (Fin m) ℝ).orthonormal.1 α, mul_one,
          EuclideanSpace.basisFun_repr]
      refine h1.trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun α _ => ?_
      change ‖∑ j, ∑ β, A (z.1 - z.2 • n) i j α β * D j z β‖ ≤ _
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => ?_)
      rw [norm_mul]
      exact mul_le_mul (hCK _ _ _ _ _) ((PiLp.norm_apply_le _ _).trans (hDW j z)) (norm_nonneg _) hK0
    have h : ‖N z‖ ≤ B * Real.sqrt (W z) := by
      refine (norm_sum_le _ _).trans ?_
      dsimp only [B]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hQn i) (norm_nonneg _)
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt hW0]
  obtain ⟨M, hM, hNW⟩ := hbound
  have hWmem : Integrable W (cylinderMeasure d) := by
    refine integrable_finsetSum _ fun i _ => ?_
    have h : MemLp (D i) 2 (cylinderMeasure d) := by
      have h0 := hv.2.2 i 0
      have hm : AEStronglyMeasurable (D i) (cylinderMeasure d) := by
        have hc : ContinuousOn (D i) (cylinder d) := fun z hz =>
          (smoothAt (hD i) hz).continuousAt.continuousWithinAt
        have hr : (cylinderMeasure d).restrict (cylinder d) = cylinderMeasure d := by
          refine Measure.restrict_eq_self_of_ae_mem ?_
          exact Measure.quasiMeasurePreserving_snd.ae
            ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono fun t ht => le_of_lt ht)
        rw [← hr]
        exact hc.aestronglyMeasurable (measurableSet_le measurable_const measurable_snd)
      exact h0.congr_norm hm (ae_of_all _ fun _ => norm_iteratedFDeriv_zero)
    exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h
  let E := fun s => ∫ θ, W (θ, s) ∂torus d
  have hE0 (s : ℝ) : 0 ≤ E s := integral_nonneg fun θ => by dsimp [W]; positivity
  have hEc : ContinuousOn E (Ici 0) := phase_continuousOn hW
  have hEint : IntegrableOn E (Ioi 0) := hWmem.integral_prod_right
  -- the flux through every plane has mean zero
  have hdN (z : CArg d) (hz : 0 < z.2) :
      fderiv ℝ N z (0, 1) = ∑ i, fderiv ℝ (Q i) z (project n (basis i), 0) := by
    have hNd : fderiv ℝ N z = ∑ i, n i • fderiv ℝ (Q i) z := by
      have h := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        ((smoothAt (hQ i) hz.le).differentiableAt (by simp)).hasFDerivAt.const_smul (n i)
      exact h.fderiv
    have h := heq z.1 z.2 hz
    have hsplit (i : Fin d) : liftDeriv n i (Q i) z =
        fderiv ℝ (Q i) z (project n (basis i), 0) - n i • fderiv ℝ (Q i) z (0, 1) := by
      unfold liftDeriv
      rw [show ((project n (basis i), -n i) : CArg d) = (project n (basis i), 0) - n i • (0, 1) by
        simp, map_sub, map_smul]
    change (∑ i, liftDeriv n i (Q i) z) = 0 at h
    simp only [hsplit, Finset.sum_sub_distrib] at h
    rw [hNd, _root_.sum_apply]
    exact (sub_eq_zero.1 h).symm
  have hproj (i : Fin d) : inner ℝ n (project n (basis i)) = 0 := by
    rw [project, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]
    ring
  have hNt (g : Point d → Value m) (hg : TorusSmooth g) (s : ℝ) (hs : 0 < s) :
      (∫ θ, inner ℝ (fderiv ℝ N (θ, s) (0, 1)) (g θ) ∂torus d) =
        -∑ i, ∫ θ, inner ℝ (Q i (θ, s)) (fderiv ℝ g θ (project n (basis i))) ∂torus d := by
    have hpt (θ : Point d) : inner ℝ (fderiv ℝ N (θ, s) (0, 1)) (g θ) =
        ∑ i, inner ℝ (fderiv ℝ (fun x => Q i (x, s)) θ (project n (basis i))) (g θ) := by
      rw [hdN (θ, s) hs, sum_inner]
      exact Finset.sum_congr rfl fun i _ => by rw [slice_fderiv (hQ i) θ _ hs.le]
    simp only [hpt]
    rw [integral_finsetSum, ← Finset.sum_neg_distrib]
    · exact Finset.sum_congr rfl fun i _ => parts (hQs i s hs.le) hg _
    · intro i _
      have hq := dirDeriv_smooth (hQs i s hs.le) (project n (basis i))
      refine torus_integrable (hq.1.continuous.inner hg.1.continuous) fun x y => ?_
      change inner ℝ (dirDeriv (project n (basis i)) (fun x => Q i (x, s)) _) (g _) =
        inner ℝ (dirDeriv (project n (basis i)) (fun x => Q i (x, s)) x) (g x)
      rw [hq.2, hg.2]
  have horth (g : Point d → Value m) (hg : PlaneFunction n g) (s : ℝ) (hs : 0 ≤ s) :
      (∫ θ, inner ℝ (N (θ, s)) (g θ) ∂torus d) = 0 := by
    let h : CArg d → ℝ := fun z => inner ℝ (N z) (g z.1)
    have hh : SmoothNear (cylinder d) h := by
      obtain ⟨U, hU, hsub, hsm⟩ := hN
      exact ⟨U, hU, hsub, hsm.inner ℝ (hg.1.1.comp contDiff_fst).contDiffOn⟩
    let H := fun s => ∫ θ, h (θ, s) ∂torus d
    have hHc : ContinuousOn H (Ici 0) := phase_continuousOn hh
    have hH' (s : ℝ) (hs : 0 < s) : HasDerivAt H 0 s := by
      refine (phase_hasDerivAt hh hs).congr_deriv ?_
      have hpt (θ : Point d) : fderiv ℝ h (θ, s) (0, 1) = inner ℝ (fderiv ℝ N (θ, s) (0, 1)) (g θ) := by
        have hNd := (smoothAt hN (z := (θ, s)) hs.le).differentiableAt (by simp)
        have hgd : DifferentiableAt ℝ (fun z : CArg d => g z.1) (θ, s) :=
          (hg.1.1.differentiable (by simp) _).comp (θ, s) differentiableAt_fst
        rw [show h = fun z => inner ℝ (N z) (g z.1) from rfl, fderiv_inner_apply ℝ hNd hgd]
        have h0 : fderiv ℝ (fun z : CArg d => g z.1) (θ, s) (0, 1) = 0 := by
          have hc := (hg.1.1.differentiable (by simp) θ).hasFDerivAt.comp (θ, s)
            (hasFDerivAt_fst (𝕜 := ℝ) (p := (θ, s)))
          rw [show (fun z : CArg d => g z.1) = g ∘ Prod.fst from rfl, hc.fderiv]
          simp
        rw [h0, inner_zero_right, zero_add]
      simp only [hpt]
      rw [hNt g hg.1 s hs]
      refine neg_eq_zero.2 (Finset.sum_eq_zero fun i _ => ?_)
      have h0 (θ : Point d) : fderiv ℝ g θ (project n (basis i)) = 0 := by
        have hline : HasDerivAt (fun r : ℝ => θ + r • project n (basis i)) (project n (basis i)) 0 := by
          simpa only [id_eq, one_smul] using
            ((hasDerivAt_id (0 : ℝ)).smul_const (project n (basis i))).const_add θ
        have hF : HasFDerivAt g (fderiv ℝ g θ) (θ + (0 : ℝ) • project n (basis i)) := by
          rw [zero_smul, add_zero]
          exact (hg.1.1.differentiable (by simp) θ).hasFDerivAt
        have hc := HasFDerivAt.comp_hasDerivAt (l := g)
          (f := fun r : ℝ => θ + r • project n (basis i)) 0 hF hline
        have hcst : (g ∘ fun r : ℝ => θ + r • project n (basis i)) = fun _ => g θ := by
          funext r
          refine hg.2 _ _ ?_
          rw [inner_add_right, real_inner_smul_right, hproj, mul_zero, add_zero]
        rw [hcst] at hc
        exact hc.unique (hasDerivAt_const 0 _)
      simp [h0]
    have hconst (s : ℝ) (hs : 0 ≤ s) : H s = H 0 := by
      refine constant_of_has_deriv_right_zero (a := 0) (b := s) (hHc.mono Icc_subset_Ici_self)
        (fun t ht => ?_) s ⟨hs, le_rfl⟩
      rcases ht.1.lt_or_eq with h0 | h0
      · exact (hH' t h0).hasDerivWithinAt
      · subst h0
        refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
          (fun x hx => (hH' x hx).differentiableAt.differentiableWithinAt)
          ((hHc 0 self_mem_Ici).mono Ioi_subset_Ici_self) self_mem_nhdsWithin ?_
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact (hH' x hx).deriv.symm
    obtain ⟨B, hB⟩ := periodic_bounded hg.1.1.continuous hg.1.2
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
    have hsq (s : ℝ) (hs : 0 ≤ s) : H 0 ^ 2 ≤ B ^ 2 * M * E s := by
      have hu : Integrable (fun θ => ‖h (θ, s)‖) (torus d) := by
        have hc := (hNs s hs).1.continuous.inner hg.1.1.continuous (𝕜 := ℝ)
        refine (torus_integrable hc fun x y => ?_).norm
        change inner ℝ (N (_, s)) (g _) = inner ℝ (N (x, s)) (g x)
        rw [hNp' s hs, hg.1.2]
      have hu2 : Integrable (fun θ => ‖h (θ, s)‖ ^ 2) (torus d) := by
        have hc := (hNs s hs).1.continuous.inner hg.1.1.continuous (𝕜 := ℝ)
        refine torus_integrable (hc.norm.pow 2) fun x y => ?_
        change ‖inner ℝ (N (_, s)) (g _)‖ ^ 2 = ‖inner ℝ (N (x, s)) (g x)‖ ^ 2
        rw [hNp' s hs, hg.1.2]
      have h1 : ‖H 0‖ ≤ ∫ θ, ‖h (θ, s)‖ ∂torus d := by
        rw [← hconst s hs]
        exact norm_integral_le_integral_norm _
      have h2 : (∫ θ, ‖h (θ, s)‖ ∂torus d) ^ 2 ≤ ∫ θ, ‖h (θ, s)‖ ^ 2 ∂torus d := by
        set c := ∫ θ, ‖h (θ, s)‖ ∂torus d with hc
        have h0 : 0 ≤ ∫ θ, (‖h (θ, s)‖ - c) ^ 2 ∂torus d := integral_nonneg fun _ => sq_nonneg _
        have hex : (fun θ => (‖h (θ, s)‖ - c) ^ 2) =
            fun θ => ‖h (θ, s)‖ ^ 2 - 2 * c * ‖h (θ, s)‖ + c ^ 2 := by funext θ; ring
        have i1 : Integrable (fun θ => ‖h (θ, s)‖ ^ 2 - 2 * c * ‖h (θ, s)‖) (torus d) :=
          hu2.sub (hu.const_mul _)
        rw [hex, integral_add i1 (integrable_const _), integral_sub hu2 (hu.const_mul _), integral_const_mul,
          integral_const, probReal_univ, one_smul, ← hc] at h0
        nlinarith
      have h3 : (∫ θ, ‖h (θ, s)‖ ^ 2 ∂torus d) ≤ ∫ θ, B ^ 2 * M * W (θ, s) ∂torus d := by
        refine integral_mono hu2 ((hWint s hs).const_mul _) fun θ => ?_
        have h4 : ‖h (θ, s)‖ ≤ ‖N (θ, s)‖ * B :=
          (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hB θ) (norm_nonneg _))
        refine (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans ?_
        rw [mul_pow, mul_comm, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hNW _) (sq_nonneg _)
      rw [integral_const_mul] at h3
      rw [← sq_abs, ← Real.norm_eq_abs]
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (h2.trans h3)
    have hzero : H 0 = 0 := by
      have hi : IntegrableOn (fun _ : ℝ => H 0 ^ 2) (Ioi 0) := by
        refine Integrable.mono' (hEint.const_mul (B ^ 2 * M)) aestronglyMeasurable_const ?_
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hsq t (le_of_lt ht)
      rcases (integrableOn_const_iff (by simp)).1 hi with h | h
      · exact pow_eq_zero_iff two_ne_zero |>.1 (by simpa using h)
      · rw [Real.volume_Ioi] at h
        exact absurd h (lt_irrefl _)
    exact (hconst s hs).trans hzero
  -- the flux of energy through a depth
  let h : CArg d → ℝ := fun z => inner ℝ (N z) (v z)
  have hh : SmoothNear (cylinder d) h := by
    obtain ⟨U, hU, hsub, hsm⟩ := hN
    obtain ⟨V, hV, hsub', hsm'⟩ := hv.1
    exact ⟨U ∩ V, hU.inter hV, subset_inter hsub hsub',
      (hsm.mono inter_subset_left).inner ℝ (hsm'.mono inter_subset_right)⟩
  let G := fun s => ∫ θ, h (θ, s) ∂torus d
  have hGc : ContinuousOn G (Ici 0) := phase_continuousOn hh
  have hQv (i : Fin d) (s : ℝ) (hs : 0 ≤ s) (u : Point d → Value m) (hu : TorusSmooth u) :
      Integrable (fun θ => inner ℝ (Q i (θ, s)) (u θ)) (torus d) := by
    refine torus_integrable ((hQs i s hs).1.continuous.inner hu.1.continuous) fun x y => ?_
    rw [hQp' i s hs, hu.2]
  have hDs (i) (s : ℝ) (hs : 0 ≤ s) := slice_smooth (hD i) (hDp i) hs
  have hG' (s : ℝ) (hs : 0 < s) :
      HasDerivAt G (-∫ θ, ∑ i, inner ℝ (Q i (θ, s)) (D i (θ, s)) ∂torus d) s := by
    refine (phase_hasDerivAt hh hs).congr_deriv ?_
    let vt : Point d → Value m := fun θ => fderiv ℝ v (θ, s) (0, 1)
    have hvt : TorusSmooth vt := slice_smooth (direction_smooth hv.1 (0, 1))
      (fun t ht => by
        intro θ z
        have hc (x : Point d) : ContinuousOn (fun t => fderiv ℝ v (x, t) (0, 1)) (Ici 0) := fun r hr =>
          ((smoothAt (direction_smooth hv.1 (0, 1)) (z := (x, r)) hr).continuousAt.comp
            (f := fun r => (x, r)) (by fun_prop)).continuousWithinAt
        have h : EqOn (fun t => fderiv ℝ v (θ + lattice z, t) (0, 1)) (fun t => fderiv ℝ v (θ, t) (0, 1))
            (Ioi 0) := fun r hr => direction_periodic hv.2.1 _ r hr θ z
        exact h.of_subset_closure (hc _) (hc _) Ioi_subset_Ici_self (by rw [closure_Ioi]) ht) hs.le
    have hpt (θ : Point d) : fderiv ℝ h (θ, s) (0, 1) =
        inner ℝ (fderiv ℝ N (θ, s) (0, 1)) (v (θ, s)) + ∑ i, inner ℝ (Q i (θ, s)) (n i • vt θ) := by
      have hNd := (smoothAt hN (z := (θ, s)) hs.le).differentiableAt (by simp)
      have hvd := (smoothAt hv.1 (z := (θ, s)) hs.le).differentiableAt (by simp)
      rw [show h = fun z => inner ℝ (N z) (v z) from rfl, fderiv_inner_apply ℝ hNd hvd, add_comm]
      congr 1
      change inner ℝ (∑ i, n i • Q i (θ, s)) (vt θ) = _
      rw [sum_inner]
      exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left, real_inner_smul_right]
    have i1 : Integrable (fun θ => inner ℝ (fderiv ℝ N (θ, s) (0, 1)) (v (θ, s))) (torus d) := by
      have hNt' : TorusSmooth fun θ => fderiv ℝ N (θ, s) (0, 1) := by
        refine ⟨(slice_smooth (direction_smooth hN (0, 1)) (t := s) (fun t ht => ?_) hs.le).1, ?_⟩
        · intro θ z
          have hc (x : Point d) : ContinuousOn (fun t => fderiv ℝ N (x, t) (0, 1)) (Ici 0) := fun r hr =>
            ((smoothAt (direction_smooth hN (0, 1)) (z := (x, r)) hr).continuousAt.comp
              (f := fun r => (x, r)) (by fun_prop)).continuousWithinAt
          have h : EqOn (fun t => fderiv ℝ N (θ + lattice z, t) (0, 1)) (fun t => fderiv ℝ N (θ, t) (0, 1))
              (Ioi 0) := fun r hr => direction_periodic hNp _ r hr θ z
          exact h.of_subset_closure (hc _) (hc _) Ioi_subset_Ici_self (by rw [closure_Ioi]) ht
        · exact direction_periodic hNp _ s hs
      refine torus_integrable (hNt'.1.continuous.inner (hvs s hs.le).1.continuous) fun x y => ?_
      rw [show fderiv ℝ N (x + lattice y, s) (0, 1) = fderiv ℝ N (x, s) (0, 1) from hNt'.2 x y,
        show v (x + lattice y, s) = v (x, s) from (hvs s hs.le).2 x y]
    have i2 (i : Fin d) : Integrable (fun θ => inner ℝ (Q i (θ, s)) (n i • vt θ)) (torus d) :=
      hQv i s hs.le _ ⟨hvt.1.const_smul (n i), fun x y => by change n i • vt _ = _; rw [hvt.2]⟩
    simp only [hpt]
    rw [integral_add i1 (integrable_finsetSum _ fun i _ => i2 i),
      hNt _ (hvs s hs.le) s hs, integral_finsetSum _ (fun i _ => i2 i),
      integral_finsetSum _ (fun i _ => hQv i s hs.le _ (hDs i s hs.le)), ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have htan : TorusSmooth fun θ => fderiv ℝ (fun x => v (x, s)) θ (project n (basis i)) :=
      dirDeriv_smooth (hvs s hs.le) _
    have hDv (θ : Point d) : D i (θ, s) =
        fderiv ℝ (fun x => v (x, s)) θ (project n (basis i)) - n i • vt θ := by
      rw [slice_fderiv hv.1 θ _ hs.le]
      change fderiv ℝ v (θ, s) (project n (basis i), -n i) = _
      rw [show ((project n (basis i), -n i) : CArg d) = (project n (basis i), 0) - n i • (0, 1) by
        simp, map_sub, map_smul]
    simp only [hDv, inner_sub_right]
    rw [integral_sub (hQv i s hs.le _ htan) (i2 i)]
    ring
  have hcoer (s : ℝ) (hs : 0 ≤ s) :
      ell * E s ≤ ∫ θ, ∑ i, inner ℝ (Q i (θ, s)) (D i (θ, s)) ∂torus d := by
    rw [← integral_const_mul]
    refine integral_mono ((hWint s hs).const_mul _)
      (integrable_finsetSum _ fun i _ => hQv i s hs _ (hDs i s hs)) fun θ => ?_
    have h := (he.2 (θ - s • n) fun i α => D i (θ, s) α).1
    have h1 : gradientNormSq (fun i α => D i (θ, s) α) = W (θ, s) := by
      unfold gradientNormSq
      exact Finset.sum_congr rfl fun i _ => (EuclideanSpace.real_norm_sq_eq _).symm
    have h2 : energyForm A (θ - s • n) (fun i α => D i (θ, s) α) =
        ∑ i, inner ℝ (Q i (θ, s)) (D i (θ, s)) := by
      unfold energyForm
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [PiLp.inner_apply, Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      change _ = D i (θ, s) α * ∑ j, ∑ β, A (θ - s • n) i j α β * D j (θ, s) β
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ => by ring
    rw [h1, h2] at h
    exact h
  -- the flux of energy is controlled by the density
  obtain ⟨CP, hCP, hP⟩ := poincare_iterAvg (d := d) (F := Value m) (planeLines k)
  have hGE : ∃ K : ℝ, 0 < K ∧ ∀ s, 0 ≤ s → |G s| ≤ K * E s := by
    let S := ((planeLines k).map fun τ => ∑ i, τ i ^ 2).sum
    have hS : 0 ≤ S := List.sum_nonneg fun a ha => by
      obtain ⟨τ, _, rfl⟩ := List.mem_map.1 ha
      positivity
    refine ⟨M + CP * S + 1, by positivity, fun s hs => ?_⟩
    have hu := hvs s hs
    set u : Point d → Value m := fun θ => v (θ, s) with hudef
    set w := iterAvg (planeLines k) u with hwdef
    have hw : TorusSmooth w := iterAvg_smooth _ hu
    have hwp : PlaneFunction n w := by
      refine ⟨hw, fun θ θ' h => plane_of_lines k hk ?_ θ θ' h⟩
      exact iterAvg_along _ (fun τ hτ => by
        obtain ⟨p, rfl⟩ := (mem_planeLines k τ).1 hτ
        exact ⟨_, rfl⟩) hu
    have hdir : ∀ τ ∈ planeLines k, average (fun θ => ‖dirDeriv τ u θ‖ ^ 2) ≤ (∑ i, τ i ^ 2) * E s := by
      intro τ hτ
      obtain ⟨p, rfl⟩ := (mem_planeLines k τ).1 hτ
      set τ := lattice (planeVector k p)
      have hτ0 : inner ℝ n τ = 0 := inner_planeVector k p
      have hsum : ∑ i, τ i • project n (basis i) = τ := by
        have hb : ∑ i, τ i • basis i = τ := by
          unfold basis
          simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
            (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr τ
        have hc : ∑ i, τ i * inner ℝ n (basis i) = 0 := by
          rw [← hτ0]
          conv_rhs => rw [← hb]
          simp only [inner_sum, real_inner_smul_right]
        simp only [project, smul_sub, Finset.sum_sub_distrib, smul_smul]
        rw [hb, ← Finset.sum_smul, hc, zero_smul, sub_zero]
      have hn0 : ∑ i, τ i * n i = 0 := by
        rw [← hτ0, PiLp.inner_apply]
        exact Finset.sum_congr rfl fun i _ => by simp
      have hpair : ∑ i, τ i • ((project n (basis i), -n i) : CArg d) = (τ, 0) := by
        refine Prod.ext ?_ ?_
        · simpa only [Prod.fst_sum, Prod.smul_fst] using hsum
        · simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, mul_neg, Finset.sum_neg_distrib, hn0,
            neg_zero]
      have hpt (θ : Point d) : ‖dirDeriv τ u θ‖ ^ 2 ≤ (∑ i, τ i ^ 2) * W (θ, s) := by
        have hrep : dirDeriv τ u θ = ∑ i, τ i • D i (θ, s) := by
          unfold dirDeriv
          rw [hudef, slice_fderiv hv.1 θ _ hs, ← hpair, map_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
        rw [hrep]
        have h1 : ‖∑ i, τ i • D i (θ, s)‖ ≤ ∑ i, |τ i| * ‖D i (θ, s)‖ :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => by rw [norm_smul, Real.norm_eq_abs])
        refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
        refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_
        simp only [sq_abs]
        rfl
      have hd' := dirDeriv_smooth hu τ
      change (∫ θ, ‖dirDeriv τ u θ‖ ^ 2 ∂torus d) ≤ (∑ i, τ i ^ 2) * ∫ θ, W (θ, s) ∂torus d
      rw [← integral_const_mul]
      refine integral_mono (torus_integrable (hd'.1.continuous.norm.pow 2) fun x y => ?_)
        ((hWint s hs).const_mul _) hpt
      rw [hd'.2]
    have hPoin : average (fun θ => ‖u θ - w θ‖ ^ 2) ≤ CP * S * E s := by
      refine (hP u hu).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ((List.sum_le_sum hdir).trans_eq ?_) hCP
      rw [List.sum_map_mul_right]
    have hNN := hNs s hs
    have i1 : Integrable (fun θ => inner ℝ (N (θ, s)) (u θ)) (torus d) := by
      refine torus_integrable (hNN.1.continuous.inner hu.1.continuous) fun x y => ?_
      rw [hNp' s hs, hu.2]
    have i2 : Integrable (fun θ => inner ℝ (N (θ, s)) (w θ)) (torus d) := by
      refine torus_integrable (hNN.1.continuous.inner hw.1.continuous) fun x y => ?_
      rw [hNp' s hs, hw.2]
    have hGeq : G s = ∫ θ, inner ℝ (N (θ, s)) (u θ - w θ) ∂torus d := by
      simp only [inner_sub_right]
      rw [integral_sub i1 i2, horth w hwp s hs, sub_zero]
    have i3 : Integrable (fun θ => ‖u θ - w θ‖ ^ 2) (torus d) := by
      refine torus_integrable ((hu.1.continuous.sub hw.1.continuous).norm.pow 2) fun x y => ?_
      rw [hu.2, hw.2]
    have i4 : Integrable (fun θ => M * W (θ, s) + ‖u θ - w θ‖ ^ 2) (torus d) :=
      ((hWint s hs).const_mul M).add i3
    have h1 : |G s| ≤ ∫ θ, (M * W (θ, s) + ‖u θ - w θ‖ ^ 2) ∂torus d := by
      rw [hGeq, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le i4 (ae_of_all _ fun θ => ?_)
      refine (norm_inner_le_norm _ _).trans ?_
      nlinarith [sq_nonneg (‖N (θ, s)‖ - ‖u θ - w θ‖), hNW (θ, s), norm_nonneg (N (θ, s)),
        norm_nonneg (u θ - w θ)]
    rw [integral_add ((hWint s hs).const_mul M) i3, integral_const_mul] at h1
    change |G s| ≤ M * E s + average (fun θ => ‖u θ - w θ‖ ^ 2) at h1
    nlinarith [hE0 s]
  obtain ⟨K, hK, hGK⟩ := hGE
  have hell := he.1
  have hGd (s : ℝ) (hs : 0 < s) : deriv G s ≤ -(ell * E s) := by
    rw [(hG' s hs).deriv]
    exact neg_le_neg (hcoer s hs.le)
  have hanti : AntitoneOn G (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hGc ?_ ?_
    · rw [interior_Ici]
      exact fun s hs => (hG' s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro s hs
      exact (hGd s hs).trans (neg_nonpos.2 (mul_nonneg hell.le (hE0 s)))
  have hG0 (s : ℝ) (hs : 0 ≤ s) : 0 ≤ G s := by
    by_contra hneg
    push Not at hneg
    have hlow (t : ℝ) (ht : s ≤ t) : -G s / K ≤ E t := by
      have h1 := hanti hs (hs.trans ht) ht
      have h2 := (abs_le.1 (hGK t (hs.trans ht))).1
      rw [div_le_iff₀ hK]
      linarith
    have hi : IntegrableOn (fun _ : ℝ => -G s / K) (Ioi s) := by
      refine Integrable.mono' (hEint.mono_set (Ioi_subset_Ioi hs)) aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (div_nonneg (by linarith) hK.le)]
      exact hlow t (le_of_lt ht)
    rcases (integrableOn_const_iff (by simp)).1 hi with h | h
    · have : 0 < -G s / K := div_pos (by linarith) hK
      rw [enorm_eq_zero] at h
      exact this.ne' h
    · rw [Real.volume_Ioi] at h
      exact absurd h (lt_irrefl _)
  set c := ell / K with hc
  have hc0 : 0 < c := div_pos hell hK
  have hexp : AntitoneOn (fun s => Real.exp (c * s) * G s) (Ici 0) := by
    have hd (s : ℝ) (hs : 0 < s) := ((hasDerivAt_id s).const_mul c).exp.mul (hG' s hs)
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      ((Real.continuous_exp.comp (continuous_const_mul c)).continuousOn.mul hGc) ?_ ?_
    · rw [interior_Ici]
      exact fun s hs => (hd s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro s hs
      rw [show (fun s => Real.exp (c * s) * G s) = (fun s => Real.exp (c * id s)) * G from rfl, (hd s hs).deriv]
      have h1 := hcoer s (le_of_lt hs)
      have h2 : c * G s ≤ ell * E s := by
        have h3 := (le_abs_self _).trans (hGK s (le_of_lt hs))
        refine (mul_le_mul_of_nonneg_left h3 hc0.le).trans_eq ?_
        rw [hc]
        field_simp
      simp only [id_eq, mul_one]
      nlinarith [Real.exp_pos (c * s)]
  refine ⟨G 0 / ell, c, div_nonneg (hG0 0 le_rfl) hell.le, hc0, fun T hT S hS => ?_⟩
  have hGT : G T ≤ G 0 * Real.exp (-(c * T)) := by
    have h := hexp self_mem_Ici hT hT
    simp only [mul_zero, Real.exp_zero, one_mul] at h
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact h
  have hEi : IntervalIntegrable E volume T S := by
    refine ContinuousOn.intervalIntegrable (hEc.mono ?_)
    rw [uIcc_of_le hS]
    exact fun x hx => hT.trans hx.1
  have hint : ell * (∫ s in T..S, E s) ≤ G T - G S := by
    have h := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (g := fun s => -G s)
      (g' := fun s => ∫ θ, ∑ i, inner ℝ (Q i (θ, s)) (D i (θ, s)) ∂torus d) (φ := fun s => ell * E s) hS
      ((hGc.mono fun x hx => hT.trans hx.1).neg)
      (fun s hs => by
        have := (hG' s (lt_of_le_of_lt hT hs.1)).neg.hasDerivWithinAt (s := Ioi s)
        rwa [neg_neg] at this)
      (((hEc.mono fun x hx => hT.trans hx.1).integrableOn_Icc).const_mul ell)
      (fun s hs => hcoer s (hT.trans hs.1.le))
    rw [intervalIntegral.integral_const_mul] at h
    linarith
  rw [← intervalIntegral.integral_of_le hS]
  change (∫ s in T..S, E s) ≤ _
  rw [div_mul_eq_mul_div, le_div_iff₀ hell, mul_comm]
  linarith [hG0 S (hT.trans hS)]

/-- All derivatives of the lifted gradient of a layer at a rational direction decay exponentially, uniformly in the
phase. -/
public theorem jet_decay {A : Coeff d m} {ell : ℝ} (hA : SmoothCoefficients A) (he : Elliptic ell A)
    {k : Fin d → ℤ} (hk : k ≠ 0) (hn : ‖direction k‖ = 1) {v : LiftFunction d m}
    (hv : LiftClass (direction k) v) (heq : LiftEquation A (direction k) v) (j : ℕ) :
    ∃ C c : ℝ, 0 < c ∧ ∀ i θ T, 0 ≤ T →
      ‖iteratedFDeriv ℝ j (liftDeriv (direction k) i v) (θ, T)‖ ≤ C * Real.exp (-(c * T)) := by
  obtain ⟨G0, c, hG0, hc, hdecay⟩ := energy_decay hA he hk hn hv heq
  set n := direction k
  obtain ⟨r, hr⟩ := LiftSlabInterpolation.proof d j (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨C, hC, h⟩ := hr m
  set B := liftGradJet n v r with hBdef
  have hB : 0 ≤ B := by
    rw [hBdef]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => lpNorm_nonneg
  refine ⟨C * Real.sqrt (Real.sqrt G0) * B ^ (1 / 2 : ℝ), c / 4, by positivity, fun i θ T hT => ?_⟩
  have h1 := (h n v hv T B hT hB le_rfl).1 i θ
  set μ := (cylinderMeasure d).restrict {z | T < z.2 ∧ z.2 < T + 1} with hμ
  set N := normLp 2 μ (liftStack (fun i => liftDeriv n i v)) with hNdef
  have hN0 : 0 ≤ N := lpNorm_nonneg
  have hN2 : N ^ 2 ≤ G0 * Real.exp (-(c * T)) := by
    have hμ' : μ = (torus d).prod (volume.restrict (Ioo T (T + 1))) := by
      have hs : {z : CArg d | T < z.2 ∧ z.2 < T + 1} = univ ×ˢ Ioo T (T + 1) := by
        ext z; simp
      rw [hμ, hs, cylinderMeasure, ← Measure.prod_restrict, Measure.restrict_univ,
        Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.2 (show Ioo T (T + 1) ⊆ Ioi 0 from fun x hx => lt_of_le_of_lt hT hx.1)]
    have hmem : MemLp (liftStack (fun i => liftDeriv n i v)) 2 (cylinderMeasure d) := by
      refine MemLp.of_eval_piLp fun ⟨i, α⟩ => ?_
      have hD : SmoothNear (cylinder d) (liftDeriv n i v) := direction_smooth hv.1 _
      have hm : AEStronglyMeasurable (liftDeriv n i v) (cylinderMeasure d) := by
        have hc' : ContinuousOn (liftDeriv n i v) (cylinder d) := fun z hz =>
          (smoothAt hD hz).continuousAt.continuousWithinAt
        have hres : (cylinderMeasure d).restrict (cylinder d) = cylinderMeasure d := by
          refine Measure.restrict_eq_self_of_ae_mem ?_
          exact Measure.quasiMeasurePreserving_snd.ae
            ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono fun t ht => le_of_lt ht)
        rw [← hres]
        exact hc'.aestronglyMeasurable (measurableSet_le measurable_const measurable_snd)
      exact ((hv.2.2 i 0).congr_norm hm (ae_of_all _ fun _ => norm_iteratedFDeriv_zero)).eval_piLp α
    have hmem' : MemLp (liftStack (fun i => liftDeriv n i v)) 2 μ := hmem.restrict _
    have hsq := (memLp_two_iff_integrable_sq_norm hmem'.aestronglyMeasurable).1 hmem'
    have hN' : N ^ 2 = ∫ z, ‖liftStack (fun i => liftDeriv n i v) z‖ ^ 2 ∂μ := by
      have h2 : exponent 2 = 2 := by unfold exponent; norm_num
      rw [hNdef]
      unfold normLp
      rw [h2, lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
        hmem'.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ => sq_nonneg _)]
      norm_num
    have hpt (z : CArg d) : ‖liftStack (fun i => liftDeriv n i v) z‖ ^ 2 =
        ∑ i, ‖liftDeriv n i v z‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [EuclideanSpace.real_norm_sq_eq (liftDeriv n i v z)]
      rfl
    rw [hN']
    rw [hμ'] at hsq ⊢
    rw [integral_prod_symm _ hsq]
    simp only [hpt]
    rw [← integral_Ioc_eq_integral_Ioo]
    exact hdecay T hT (T + 1) (by linarith)
  have hNb : N ^ (1 - 1 / 2 : ℝ) ≤ Real.sqrt (Real.sqrt G0) * Real.exp (-(c / 4 * T)) := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    have h2 : N ≤ Real.sqrt G0 * Real.exp (-(c / 2 * T)) := by
      refine (Real.le_sqrt_of_sq_le hN2).trans_eq ?_
      rw [Real.sqrt_mul hG0, ← Real.exp_half]
      ring_nf
    refine (Real.sqrt_le_sqrt h2).trans_eq ?_
    rw [Real.sqrt_mul (Real.sqrt_nonneg _), ← Real.exp_half]
    ring_nf
  refine h1.trans ?_
  calc C * N ^ (1 - 1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)
      ≤ C * (Real.sqrt (Real.sqrt G0) * Real.exp (-(c / 4 * T))) * B ^ (1 / 2 : ℝ) := by
        gcongr
    _ = _ := by ring

end BoundaryLayers.RationalLayer
