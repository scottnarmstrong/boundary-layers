/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Expansion.Estimates
import BoundaryLayers.Proofs.Lift.TailEnergy.TailAux
import BoundaryLayers.Proofs.Lift.Reconstruction.Reconstruction
import all BoundaryLayers.Proofs.Phase.MovingCalculusAndModalGreen.MovingCalculus
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Smooth functions on the half-cylinder which are periodic in the phase, the operator `1 - Δ` in the phase, and
convolutions in the phase with a continuous kernel. Expansion paper, (6.8). -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal NNReal Topology

noncomputable section

namespace BoundaryLayers.WeightedEnergy

variable {d : ℕ} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smooth near the closed half-cylinder, and periodic in the phase at every depth `t ≥ 0`. -/
@[expose] public def Near (f : Point d × ℝ → E) : Prop :=
  SmoothNear (cylinder d) f ∧ ∀ t ≥ 0, Periodic fun y => f (y, t)

public theorem Near.at {f : Point d × ℝ → E} (hf : Near f) {z : Point d × ℝ} (hz : z ∈ cylinder d) :
    ContDiffAt ℝ ∞ f z := TailAux.nearAt hf.1 hz

public theorem Near.dir {f : Point d × ℝ → E} (hf : Near f) (a : Point d × ℝ) :
    Near fun z => fderiv ℝ f z a :=
  ⟨TailAux.nearDirection hf.1 a, TailAux.directionPeriodic hf.1 hf.2 a⟩

public theorem Near.slice {f : Point d × ℝ → E} (hf : Near f) {t : ℝ} (ht : 0 ≤ t) :
    TorusSmooth fun y => f (y, t) := TailAux.sliceSmooth hf.1 hf.2 ht

private theorem smoothNear_map₂ {f : Point d × ℝ → E} {g : Point d × ℝ → F} {G : Type} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (hf : SmoothNear (cylinder d) f) (hg : SmoothNear (cylinder d) g) {Φ : E × F → G}
    (hΦ : ContDiff ℝ ∞ Φ) : SmoothNear (cylinder d) fun z => Φ (f z, g z) := by
  obtain ⟨U, hU, hUs, hf⟩ := hf
  obtain ⟨V, hV, hVs, hg⟩ := hg
  exact ⟨U ∩ V, hU.inter hV, subset_inter hUs hVs, hΦ.comp_contDiffOn
    ((hf.mono inter_subset_left).prodMk (hg.mono inter_subset_right))⟩

public theorem Near.map₂ {f : Point d × ℝ → E} {g : Point d × ℝ → F} {G : Type} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (hf : Near f) (hg : Near g) {Φ : E × F → G} (hΦ : ContDiff ℝ ∞ Φ) :
    Near fun z => Φ (f z, g z) :=
  ⟨smoothNear_map₂ hf.1 hg.1 hΦ, fun t ht y k => by
    have h1 : f (y + lattice k, t) = f (y, t) := hf.2 t ht y k
    have h2 : g (y + lattice k, t) = g (y, t) := hg.2 t ht y k
    simp only [h1, h2]⟩

public theorem Near.const (c : E) : Near fun _ : Point d × ℝ => c :=
  ⟨⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩, fun _ _ _ _ => rfl⟩

public theorem Near.depth {φ : ℝ → E} (hφ : ContDiff ℝ ∞ φ) : Near fun z : Point d × ℝ => φ z.2 :=
  ⟨⟨univ, isOpen_univ, subset_univ _, (hφ.comp contDiff_snd).contDiffOn⟩, fun _ _ _ _ => rfl⟩

public theorem Near.phase {a : Point d → E} (ha : TorusSmooth a) : Near fun z : Point d × ℝ => a z.1 :=
  ⟨⟨univ, isOpen_univ, subset_univ _, (ha.1.comp contDiff_fst).contDiffOn⟩, fun _ _ y k => ha.2 y k⟩

public theorem Near.add {f g : Point d × ℝ → E} (hf : Near f) (hg : Near g) : Near fun z => f z + g z :=
  hf.map₂ hg (Φ := fun p => p.1 + p.2) (by fun_prop)

public theorem Near.sub {f g : Point d × ℝ → E} (hf : Near f) (hg : Near g) : Near fun z => f z - g z :=
  hf.map₂ hg (Φ := fun p => p.1 - p.2) (by fun_prop)

public theorem Near.smul {a : Point d × ℝ → ℝ} {f : Point d × ℝ → E} (ha : Near a) (hf : Near f) :
    Near fun z => a z • f z :=
  ha.map₂ hf (Φ := fun p => p.1 • p.2) (by fun_prop)

public theorem Near.const_smul {f : Point d × ℝ → E} (hf : Near f) (c : ℝ) : Near fun z => c • f z :=
  (Near.const c).smul hf

public theorem Near.sum {ι : Type*} (s : Finset ι) {f : ι → Point d × ℝ → E} (hf : ∀ i ∈ s, Near (f i)) :
    Near fun z => ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Near.const (d := d) (0 : E)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

public theorem Near.clm {f : Point d × ℝ → E} (hf : Near f) (L : E →L[ℝ] F) : Near fun z => L (f z) :=
  hf.map₂ hf (Φ := fun p => L p.1) (by fun_prop)

public theorem Near.congr {f g : Point d × ℝ → E} (hf : Near f) (hg : SmoothNear (cylinder d) g)
    (h : EqOn f g (cylinder d)) : Near g :=
  ⟨hg, fun t ht y k => by
    change g (y + lattice k, t) = g (y, t)
    rw [← h (show (y + lattice k, t) ∈ cylinder d from ht), ← h (show (y, t) ∈ cylinder d from ht)]
    exact hf.2 t ht y k⟩

/-! ## Derivatives of functions which agree on the cylinder -/

private theorem cylinder_uniqueDiff : UniqueDiffOn ℝ (cylinder d) := by
  have hc : cylinder d = (univ : Set (Point d)) ×ˢ Ici 0 := by ext; simp [cylinder]
  rw [hc]
  exact uniqueDiffOn_univ.prod (uniqueDiffOn_Ici (0 : ℝ))

/-- Functions which agree on the closed cylinder have the same derivatives there. -/
public theorem fderiv_eqOn {f g : Point d × ℝ → E} (hf : SmoothNear (cylinder d) f)
    (hg : SmoothNear (cylinder d) g) (h : EqOn f g (cylinder d)) :
    EqOn (fderiv ℝ f) (fderiv ℝ g) (cylinder d) := by
  intro z hz
  have hu := cylinder_uniqueDiff z hz
  have h1 := ((TailAux.nearAt hf hz).differentiableAt (by simp)).fderivWithin hu
  have h2 := ((TailAux.nearAt hg hz).differentiableAt (by simp)).fderivWithin hu
  rw [← h1, ← h2]
  exact fderivWithin_congr h (h hz)

/-- Second derivatives commute. -/
public theorem fderiv_swap {f : Point d × ℝ → E} {z : Point d × ℝ} (hf : ContDiffAt ℝ ∞ f z)
    (a b : Point d × ℝ) :
    fderiv ℝ (fun w => fderiv ℝ f w a) z b = fderiv ℝ (fun w => fderiv ℝ f w b) z a := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h (c : Point d × ℝ) : HasFDerivAt (fun w => fderiv ℝ f w c)
      ((ContinuousLinearMap.apply ℝ E c).comp (fderiv ℝ (fderiv ℝ f) z)) z :=
    (ContinuousLinearMap.apply ℝ E c).hasFDerivAt.comp z hd.hasFDerivAt
  rw [(h a).fderiv, (h b).fderiv]
  exact hf.isSymmSndFDerivAt (by simp) _ _

/-! ## The operator `1 - Δ` in the phase -/

/-- `1 - Δ` in the phase. -/
@[expose] public def lap (f : Point d × ℝ → E) (z : Point d × ℝ) : E :=
  f z - ∑ i : Fin d, fderiv ℝ (fun w => fderiv ℝ f w (basis i, 0)) z (basis i, 0)

public theorem Near.lap {f : Point d × ℝ → E} (hf : Near f) : Near (WeightedEnergy.lap f) :=
  hf.sub (Near.sum _ fun _ _ => (hf.dir _).dir _)

private theorem lap_eqOn {f g : Point d × ℝ → E} (hf : Near f) (hg : Near g) (h : EqOn f g (cylinder d)) :
    EqOn (lap f) (lap g) (cylinder d) := by
  intro z hz
  have h1 (i : Fin d) : EqOn (fun w => fderiv ℝ f w (basis i, 0)) (fun w => fderiv ℝ g w (basis i, 0))
      (cylinder d) := fun w hw => congrArg (fun L : Point d × ℝ →L[ℝ] E => L (basis i, 0))
        (fderiv_eqOn hf.1 hg.1 h hw)
  simp only [lap, h hz, fderiv_eqOn (hf.dir _).1 (hg.dir _).1 (h1 _) hz]

/-- Derivatives commute with `1 - Δ`. -/
private theorem fderiv_lap {f : Point d × ℝ → E} (hf : Near f) (v : Point d × ℝ) :
    EqOn (fun z => fderiv ℝ (lap f) z v) (lap fun w => fderiv ℝ f w v) (cylinder d) := by
  intro z hz
  have hd (i : Fin d) : DifferentiableAt ℝ
      (fun w => fderiv ℝ (fun w => fderiv ℝ f w (basis i, 0)) w (basis i, 0)) z :=
    (((hf.dir (basis i, 0)).dir (basis i, 0)).at hz).differentiableAt (by simp)
  have h1 : fderiv ℝ (lap f) z = fderiv ℝ f z -
      ∑ i : Fin d, fderiv ℝ (fun w => fderiv ℝ (fun w => fderiv ℝ f w (basis i, 0)) w (basis i, 0)) z := by
    unfold lap
    rw [fderiv_fun_sub ((hf.at hz).differentiableAt (by simp)) (DifferentiableAt.fun_sum fun i _ => hd i),
      fderiv_fun_sum fun i _ => hd i]
  change fderiv ℝ (lap f) z v = _
  rw [h1]
  simp only [sub_apply, sum_apply, lap]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_swap ((hf.dir _).at hz) (basis i, 0) v]
  exact congrArg (fun L : Point d × ℝ →L[ℝ] E => L (basis i, 0))
    (fderiv_eqOn ((hf.dir _).dir _).1 ((hf.dir _).dir _).1 (fun w hw => fderiv_swap (hf.at hw) (basis i, 0) v) hz)

/-- Powers of `1 - Δ`. -/
@[expose] public def lapN (N : ℕ) (f : Point d × ℝ → E) : Point d × ℝ → E := (lap (E := E))^[N] f

public theorem lapN_succ (N : ℕ) (f : Point d × ℝ → E) : lapN (N + 1) f = lap (lapN N f) :=
  Function.iterate_succ_apply' _ _ _

public theorem Near.lapN {f : Point d × ℝ → E} (hf : Near f) (N : ℕ) : Near (WeightedEnergy.lapN N f) := by
  induction N with
  | zero => exact hf
  | succ N ih => rw [lapN_succ]; exact ih.lap

public theorem fderiv_lapN {f : Point d × ℝ → E} (hf : Near f) (v : Point d × ℝ) (N : ℕ) :
    EqOn (fun z => fderiv ℝ (lapN N f) z v) (lapN N fun w => fderiv ℝ f w v) (cylinder d) := by
  induction N with
  | zero => exact fun _ _ => rfl
  | succ N ih =>
    rw [lapN_succ, lapN_succ]
    exact (fderiv_lap (hf.lapN N) v).trans (lap_eqOn ((hf.lapN N).dir v) ((hf.dir v).lapN N) ih)

/-! ## Convolution in the phase -/

/-- The convolution in the phase with a kernel on one period. -/
@[expose] public def conv (K : Point d → ℝ) (g : Point d × ℝ → E) (z : Point d × ℝ) : E :=
  ∫ x, K x • g (z.1 - x, z.2) ∂torus d

private def shiftMap : (Point d × ℝ) × Point d →L[ℝ] Point d × ℝ :=
  ((ContinuousLinearMap.fst ℝ (Point d) ℝ).comp (ContinuousLinearMap.fst ℝ (Point d × ℝ) (Point d)) -
      ContinuousLinearMap.snd ℝ (Point d × ℝ) (Point d)).prod
    ((ContinuousLinearMap.snd ℝ (Point d) ℝ).comp (ContinuousLinearMap.fst ℝ (Point d × ℝ) (Point d)))

private theorem shiftMap_apply (z : Point d × ℝ) (x : Point d) : shiftMap (z, x) = (z.1 - x, z.2) := rfl

private theorem mass_calculus [CompleteSpace E] (μ : Measure (Point d)) [IsLocallyFiniteMeasure μ]
    {g : Point d × ℝ → E} (hg : SmoothNear (cylinder d) g) :
    SmoothNear (cylinder d) (fun z => ∫ x in cell d, g (z.1 - x, z.2) ∂μ) ∧
      ∀ z ∈ cylinder d, ∀ v, HasFDerivAt (fun z => ∫ x in cell d, g (z.1 - x, z.2) ∂μ)
        (fderiv ℝ (fun z => ∫ x in cell d, g (z.1 - x, z.2) ∂μ) z) z ∧
        fderiv ℝ (fun z => ∫ x in cell d, g (z.1 - x, z.2) ∂μ) z v =
          ∫ x in cell d, fderiv ℝ g (z.1 - x, z.2) v ∂μ := by
  obtain ⟨U, hU, hsub, hs⟩ := hg
  let V : Set ((Point d × ℝ) × Point d) := shiftMap ⁻¹' U
  have hV : IsOpen V := hU.preimage shiftMap.continuous
  let W : Set (Point d × ℝ) := {z | ∀ x ∈ closedCell d, (z, x) ∈ V}
  have hW : IsOpen W := isOpen_segmentDomain compactCell hV
  have hcW : cylinder d ⊆ W := fun z hz x _ => hsub hz
  let f : (Point d × ℝ) × Point d → E := fun p => g (shiftMap p)
  have hf : ContDiffOn ℝ ∞ f V := hs.comp shiftMap.contDiff.contDiffOn fun _ h => h
  have hfn : SmoothNear (W ×ˢ closedCell d) f := ⟨V, hV, fun p hp => hp.1 p.2 hp.2, hf⟩
  refine ⟨⟨W, hW, hcW, smooth_compactIntegral compactCell cellMeasurable cellSubset hW hfn⟩, fun z hz v => ?_⟩
  have hd := hasFDerivAt_compactIntegral (μ := μ) compactCell cellMeasurable cellSubset hW hfn (hcW hz)
  refine ⟨hd.differentiableAt.hasFDerivAt, ?_⟩
  change fderiv ℝ (fun z => ∫ x in cell d, f (z, x) ∂μ) z v = _
  have hp : ContinuousOn (fun x => partialFirst f (z, x)) (closedCell d) :=
    ((hf.continuousOn_fderiv_of_isOpen hV (by simp)).clm_comp continuousOn_const).comp
      (by fun_prop) fun x hx => hcW hz x hx
  rw [hd.fderiv, ContinuousLinearMap.integral_apply
    ((hp.integrableOn_compact compactCell).mono_set cellSubset)]
  refine setIntegral_congr_fun cellMeasurable fun x hx => ?_
  have hgx : DifferentiableAt ℝ g (shiftMap (z, x)) :=
    (hs.contDiffAt (hU.mem_nhds (hcW hz x (cellSubset hx)))).differentiableAt (by simp)
  have hfx : fderiv ℝ f (z, x) = (fderiv ℝ g (shiftMap (z, x))).comp shiftMap :=
    (hgx.hasFDerivAt.comp (z, x) shiftMap.hasFDerivAt).fderiv
  change fderiv ℝ f (z, x) (v, 0) = _
  rw [hfx, ContinuousLinearMap.comp_apply, shiftMap_apply, shiftMap_apply]
  simp

private theorem conv_integrable (μ : Measure (Point d)) [IsLocallyFiniteMeasure μ]
    {g : Point d × ℝ → E} (hg : SmoothNear (cylinder d) g) {z : Point d × ℝ} (hz : z ∈ cylinder d) :
    IntegrableOn (fun x => g (z.1 - x, z.2)) (cell d) μ := by
  obtain ⟨U, hU, hsub, hs⟩ := hg
  exact ((hs.continuousOn.comp (by fun_prop) fun x _ =>
    hsub (show (z.1 - x, z.2) ∈ cylinder d from hz)).integrableOn_compact compactCell).mono_set cellSubset

/-- The convolution as a difference of integrals with respect to two locally finite measures. -/
private theorem conv_split [CompleteSpace E] {K : Point d → ℝ} (hK : Continuous K) :
    ∃ (c : ℝ) (μ : Measure (Point d)), IsLocallyFiniteMeasure μ ∧
      ∀ g : Point d × ℝ → E, SmoothNear (cylinder d) g → ∀ z ∈ cylinder d,
        conv K g z = (∫ x in cell d, g (z.1 - x, z.2) ∂μ) - c • ∫ x in cell d, g (z.1 - x, z.2) := by
  obtain ⟨c, hc⟩ := (compactCell (d := d)).exists_bound_of_continuousOn hK.continuousOn
  let ρ : Point d → ℝ≥0 := fun x => (K x + c).toNNReal
  have hρ : Continuous ρ := continuous_real_toNNReal.comp (hK.add continuous_const)
  have hμ : IsLocallyFiniteMeasure ((volume : Measure (Point d)).withDensity fun x => (ρ x : ℝ≥0∞)) :=
    IsLocallyFiniteMeasure.withDensity_coe hρ
  refine ⟨c, volume.withDensity fun x => (ρ x : ℝ≥0∞), hμ, fun g hg z hz => ?_⟩
  have hi := conv_integrable volume hg hz
  have hKi : IntegrableOn (fun x => K x • g (z.1 - x, z.2)) (cell d) := by
    refine hi.bdd_smul c hK.aestronglyMeasurable ?_
    exact (ae_restrict_mem cellMeasurable).mono fun x hx => hc x (cellSubset hx)
  rw [setIntegral_withDensity_eq_setIntegral_smul hρ.measurable _ cellMeasurable, eq_sub_iff_add_eq,
    ← integral_smul, conv, torus]
  have hsum := integral_add hKi (hi.smul c)
  simp only [Pi.smul_apply] at hsum
  rw [← hsum]
  refine setIntegral_congr_fun cellMeasurable fun x hx => ?_
  have h0 : 0 ≤ K x + c := by linarith [neg_abs_le (K x), (Real.norm_eq_abs (K x)) ▸ hc x (cellSubset hx)]
  change K x • g (z.1 - x, z.2) + c • g (z.1 - x, z.2) = ((K x + c).toNNReal : ℝ) • g (z.1 - x, z.2)
  rw [Real.coe_toNNReal _ h0, add_smul]

/-- Convolution in the phase keeps the class, and it commutes with derivatives. -/
public theorem Near.conv [CompleteSpace E] {K : Point d → ℝ} (hK : Continuous K) {g : Point d × ℝ → E}
    (hg : Near g) : ∃ u : Point d × ℝ → E, Near u ∧ EqOn (WeightedEnergy.conv K g) u (cylinder d) ∧
      ∀ v, EqOn (fun z => fderiv ℝ u z v) (WeightedEnergy.conv K fun w => fderiv ℝ g w v) (cylinder d) := by
  obtain ⟨c, μ, hμ, h⟩ := conv_split (E := E) hK
  obtain ⟨h1, h1'⟩ := mass_calculus μ hg.1
  obtain ⟨h2, h2'⟩ := mass_calculus volume hg.1
  let u : Point d × ℝ → E := fun z =>
    (∫ x in cell d, g (z.1 - x, z.2) ∂μ) - c • ∫ x in cell d, g (z.1 - x, z.2)
  have hu : SmoothNear (cylinder d) u := smoothNear_map₂ h1 h2 (Φ := fun p => p.1 - c • p.2) (by fun_prop)
  have hcu : EqOn (WeightedEnergy.conv K g) u (cylinder d) := fun z hz => h g hg.1 z hz
  refine ⟨u, ⟨hu, fun t ht y k => ?_⟩, hcu, fun v z hz => ?_⟩
  · change u (y + lattice k, t) = u (y, t)
    rw [← hcu (show (y + lattice k, t) ∈ cylinder d from ht), ← hcu (show (y, t) ∈ cylinder d from ht)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change K x • g (y + lattice k - x, t) = K x • g (y - x, t)
    rw [add_sub_right_comm]
    exact congrArg _ (hg.2 t ht (y - x) k)
  · obtain ⟨d1, e1⟩ := h1' z hz v
    obtain ⟨d2, e2⟩ := h2' z hz v
    have hd : HasFDerivAt u _ z := d1.sub (d2.const_smul c)
    change fderiv ℝ u z v = _
    rw [hd.fderiv, h _ (hg.dir v).1 z hz, sub_apply, smul_apply, e1, e2]

end BoundaryLayers.WeightedEnergy
