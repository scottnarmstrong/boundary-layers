/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Expansion.Estimates
import all BoundaryLayers.Proofs.Lift.EnergyCore.EnergyCore
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Passage between the moving phase `y` and the boundary phase `θ = y + tν` of the lift. Expansion paper, (IV). -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.HalfSpace

variable {d m : ℕ}

private instance : SFinite (torus d) := by unfold torus; infer_instance

/-- The map `(θ,t) ↦ (θ - tν, t)`. -/
@[expose] public def shear (ν : Point d) : (Point d × ℝ) ≃L[ℝ] (Point d × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ (Point d) ℝ - (ContinuousLinearMap.snd ℝ (Point d) ℝ).smulRight ν).prod
      (ContinuousLinearMap.snd ℝ (Point d) ℝ))
    ((ContinuousLinearMap.fst ℝ (Point d) ℝ + (ContinuousLinearMap.snd ℝ (Point d) ℝ).smulRight ν).prod
      (ContinuousLinearMap.snd ℝ (Point d) ℝ))
    (fun z => by
      refine Prod.ext ?_ rfl
      change z.1 - z.2 • ν + z.2 • ν = z.1
      abel)
    (fun z => by
      refine Prod.ext ?_ rfl
      change z.1 + z.2 • ν - z.2 • ν = z.1
      abel)

public theorem shear_apply (ν : Point d) (z : Point d × ℝ) : shear ν z = (z.1 - z.2 • ν, z.2) := rfl

public theorem shear_snd (ν : Point d) (z : Point d × ℝ) : (shear ν z).2 = z.2 := rfl

public theorem shear_neg_shear (ν : Point d) (z : Point d × ℝ) : shear (-ν) (shear ν z) = z := by
  refine Prod.ext ?_ rfl
  simp [shear_apply]

public theorem shear_shear_neg (ν : Point d) (z : Point d × ℝ) : shear ν (shear (-ν) z) = z := by
  refine Prod.ext ?_ rfl
  simp [shear_apply]

public theorem comp_shear_neg {α : Type*} (ν : Point d) (f : Point d × ℝ → α) :
    (f ∘ shear ν) ∘ shear (-ν) = f :=
  funext fun z => congrArg f (shear_shear_neg ν z)

public theorem comp_neg_shear {α : Type*} (ν : Point d) (f : Point d × ℝ → α) :
    (f ∘ shear (-ν)) ∘ shear ν = f :=
  funext fun z => congrArg f (shear_neg_shear ν z)

public theorem smoothNear_comp_shear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : Point d) {f : Point d × ℝ → E} (hf : SmoothNear (cylinder d) f) :
    SmoothNear (cylinder d) (f ∘ shear ν) := by
  obtain ⟨U, hU, hsub, hf⟩ := hf
  exact ⟨shear ν ⁻¹' U, hU.preimage (shear ν).continuous, fun z hz => hsub hz,
    hf.comp (shear ν).contDiff.contDiffOn fun _ hz => hz⟩

public theorem periodic_comp_shear {α : Type*} (ν : Point d) {f : Point d × ℝ → α} {t : ℝ}
    (hf : Periodic fun y => f (y, t)) : Periodic fun θ => (f ∘ shear ν) (θ, t) := by
  intro θ k
  change f (θ + lattice k - t • ν, t) = f (θ - t • ν, t)
  rw [add_sub_right_comm]
  exact hf _ k

/-- The derivatives of the lift are the derivatives `D` of the moving phase. -/
public theorem liftDeriv_comp_shear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : Point d) (i : Fin d) (f : Point d × ℝ → E) (z : Point d × ℝ) :
    liftDeriv ν i (f ∘ shear ν) z = fderiv ℝ f (shear ν z) (basis i, -ν i) := by
  unfold liftDeriv
  rw [(shear ν).comp_right_fderiv]
  change fderiv ℝ f (shear ν z) (shear ν (project ν (basis i), -ν i)) = _
  have h : inner ℝ ν (basis i) = ν i := by
    simp [basis, EuclideanSpace.inner_single_right]
  have he : shear ν (project ν (basis i), -ν i) = (basis i, -ν i) := by
    refine Prod.ext ?_ rfl
    rw [shear_apply]
    change basis i - inner ℝ ν (basis i) • ν - (-ν i) • ν = basis i
    rw [h, neg_smul]
    abel
  rw [he]

public theorem liftDeriv_comp_shear_phaseD (ν : Point d) (i : Fin d) (W : LiftFunction d m) :
    liftDeriv ν i (W ∘ shear ν) = phaseD ν i W ∘ shear ν :=
  funext fun z => liftDeriv_comp_shear ν i W z

public theorem phaseD_comp_shear_neg (ν : Point d) (i : Fin d) (v : LiftFunction d m) :
    phaseD ν i (v ∘ shear (-ν)) = liftDeriv ν i v ∘ shear (-ν) := by
  have h := liftDeriv_comp_shear_phaseD ν i (v ∘ shear (-ν))
  rw [comp_neg_shear] at h
  rw [h, comp_shear_neg]

/-- The lifted flux is the flux of the moving phase. -/
public theorem liftFlux_comp_shear (A : Coeff d m) (ν : Point d) (i : Fin d) (W : LiftFunction d m) :
    liftFlux A ν (W ∘ shear ν) i = (fun z => act (A z.1) (fun j => phaseD ν j W z) i) ∘ shear ν := by
  funext z
  unfold liftFlux
  simp only [liftDeriv_comp_shear_phaseD]
  rfl

public theorem norm_shear_le (ν : Point d) (hν : ‖ν‖ ≤ 1) :
    ‖(shear ν : (Point d × ℝ) →L[ℝ] (Point d × ℝ))‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun z => ?_
  change ‖(z.1 - z.2 • ν, z.2)‖ ≤ 2 * ‖z‖
  have h1 := norm_fst_le z
  have h2 := norm_snd_le z
  refine norm_prod_le_iff.mpr ⟨?_, by linarith [norm_nonneg z]⟩
  have h3 : ‖z.2 • ν‖ ≤ ‖z‖ := by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hν).trans h2
  linarith [norm_sub_le z.1 (z.2 • ν)]

public theorem norm_iteratedFDeriv_comp_shear_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : Point d) (hν : ‖ν‖ ≤ 1) (f : Point d × ℝ → E) (j : ℕ) (z : Point d × ℝ) :
    ‖iteratedFDeriv ℝ j (f ∘ shear ν) z‖ ≤ 2 ^ j * ‖iteratedFDeriv ℝ j f (shear ν z)‖ := by
  have he : iteratedFDeriv ℝ j (f ∘ shear ν) z =
      (iteratedFDeriv ℝ j f (shear ν z)).compContinuousLinearMap
        fun _ => (shear ν : (Point d × ℝ) →L[ℝ] (Point d × ℝ)) := by
    have h := (shear ν).iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (x := z) (mem_univ _) j
    simpa only [preimage_univ, iteratedFDerivWithin_univ] using h
  rw [he]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_shear_le ν hν) j)
    (norm_nonneg _)

/-! ## The measure -/

/-- The shear modulo the lattice. It preserves the measure of one period. -/
private def wrap (ν : Point d) (z : Point d × ℝ) : Point d × ℝ :=
  sectionCylinder ((quotientCylinder z).1 - cellQuotient (z.2 • ν), z.2)

private theorem wrap_mp (ν : Point d) :
    MeasurePreserving (wrap ν) (cylinderMeasure d) (cylinderMeasure d) := by
  have hc : Continuous fun t : ℝ => cellQuotient (t • ν) := by
    refine continuous_pi fun i => ?_
    exact (AddCircle.continuous_mk' (1 : ℝ)).comp
      ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp (continuous_id.smul continuous_const))
  have hs : MeasurePreserving
      (fun p : ℝ × UnitAddTorus (Fin d) => (p.1, p.2 - cellQuotient (p.1 • ν)))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    refine (MeasurePreserving.id _).skew_product
      (g := fun t x => x - cellQuotient (t • ν)) ?_ (ae_of_all _ fun t => ?_)
    · exact (continuous_snd.sub (hc.comp continuous_fst)).measurable
    · exact (measurePreserving_sub_right volume (cellQuotient (t • ν))).map_eq
  have hq : MeasurePreserving
      (fun p : UnitAddTorus (Fin d) × ℝ => (p.1 - cellQuotient (p.2 • ν), p.2))
      (torusCylinderMeasure d) (torusCylinderMeasure d) :=
    (Measure.measurePreserving_swap.comp hs).comp Measure.measurePreserving_swap
  exact (sectionCylinder_mp d).comp (hq.comp (quotientCylinder_mp d))

private theorem wrap_apply {α : Type*} (ν : Point d) {f : Point d × ℝ → α} {z : Point d × ℝ}
    (hf : Periodic fun y => f (y, z.2)) : f (wrap ν z) = f (shear ν z) := by
  have h : cellQuotient (wrap ν z).1 = cellQuotient (z.1 - z.2 • ν) := by
    have h1 : cellQuotient (wrap ν z).1 = cellQuotient z.1 - cellQuotient (z.2 • ν) :=
      congrArg Prod.fst (sectionCylinder_rightInverse
        ((quotientCylinder z).1 - cellQuotient (z.2 • ν), z.2))
    have h2 := cellQuotient_add (z.1 - z.2 • ν) (z.2 • ν)
    rw [sub_add_cancel] at h2
    rw [h1, h2, add_sub_cancel_right]
  obtain ⟨c, hc⟩ := cellQuotient_eq _ _ h
  have he : wrap ν z = ((z.1 - z.2 • ν) + lattice c, z.2) := Prod.ext hc rfl
  rw [he]
  exact hf _ c

private theorem ae_pos (d : ℕ) : ∀ᵐ z ∂cylinderMeasure d, 0 < z.2 := by
  exact (Measure.quasiMeasurePreserving_snd (μ := torus d)
    (ν := volume.restrict (Ioi (0 : ℝ)))).ae (ae_restrict_mem measurableSet_Ioi)

private theorem comp_shear_ae {α : Type*} (ν : Point d) {f : Point d × ℝ → α}
    (hf : ∀ t > 0, Periodic fun y => f (y, t)) : f ∘ shear ν =ᵐ[cylinderMeasure d] f ∘ wrap ν :=
  (ae_pos d).mono fun z hz => (wrap_apply ν (hf z.2 hz)).symm

/-- For periodic functions the shear does not change the `L^p` norms. -/
public theorem eLpNorm_comp_shear {E : Type*} [NormedAddCommGroup E] (ν : Point d) (p : ℝ≥0∞)
    {f : Point d × ℝ → E} (hm : AEStronglyMeasurable f (cylinderMeasure d))
    (hf : ∀ t > 0, Periodic fun y => f (y, t)) :
    eLpNorm (f ∘ shear ν) p (cylinderMeasure d) = eLpNorm f p (cylinderMeasure d) := by
  rw [eLpNorm_congr_ae (comp_shear_ae ν hf)]
  exact eLpNorm_comp_measurePreserving hm (wrap_mp ν)

public theorem memLp_comp_shear {E : Type*} [NormedAddCommGroup E] (ν : Point d) {p : ℝ≥0∞}
    {f : Point d × ℝ → E} (hm : MemLp f p (cylinderMeasure d))
    (hf : ∀ t > 0, Periodic fun y => f (y, t)) : MemLp (f ∘ shear ν) p (cylinderMeasure d) :=
  (memLp_congr_ae (comp_shear_ae ν hf)).mpr (hm.comp_measurePreserving (wrap_mp ν))

/-! ## Derivatives in `L^p` -/

private theorem periodic_iteratedFDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point d × ℝ → E} (hf : ∀ t > 0, Periodic fun y => f (y, t)) (j : ℕ) :
    ∀ t > 0, Periodic fun y => iteratedFDeriv ℝ j f (y, t) := by
  intro t ht y k
  have he : (fun z => f (z + (lattice k, 0))) =ᶠ[𝓝 (y, t)] f := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
      (show (y, t) ∈ {z : Point d × ℝ | 0 < z.2} from ht)] with z hz
    have h := hf z.2 hz z.1 k
    simpa [Prod.add_def] using h
  have h := (he.iteratedFDeriv ℝ j).eq_of_nhds
  rw [iteratedFDeriv_comp_add_right] at h
  simpa [Prod.add_def] using h

private theorem measurable_weighted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point d × ℝ → E} (hf : SmoothNear (cylinder d) f) (a j : ℕ) :
    AEStronglyMeasurable (fun z => z.2 ^ a • iteratedFDeriv ℝ j f z) (cylinderMeasure d) := by
  obtain ⟨U, hU, hsub, hf⟩ := hf
  have hc : ContinuousOn (fun z => z.2 ^ a • iteratedFDeriv ℝ j f z) (cylinder d) := by
    intro z hz
    have h : ContDiffAt ℝ ∞ f z := hf.contDiffAt (hU.mem_nhds (hsub hz))
    exact (((continuous_snd.pow a).continuousAt).smul
      ((h.iteratedFDeriv_right (m := 0) (i := j) (by rw [zero_add]; exact_mod_cast le_top)).continuousAt)
      ).continuousWithinAt
  have hcl : IsClosed (cylinder d) := isClosed_le continuous_const continuous_snd
  have hr : (cylinderMeasure d).restrict (cylinder d) = cylinderMeasure d :=
    Measure.restrict_eq_self_of_ae_mem ((ae_pos d).mono fun z (hz : 0 < z.2) => hz.le)
  have h := hc.aestronglyMeasurable (μ := cylinderMeasure d) hcl.measurableSet
  rwa [hr] at h

/-- Weighted derivatives of order `j` cost at most `2^j` under the shear. -/
public theorem eLpNorm_weighted_comp_shear_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : Point d) (hν : ‖ν‖ ≤ 1) (p : ℝ≥0∞) {f : Point d × ℝ → E} (hs : SmoothNear (cylinder d) f)
    (hf : ∀ t > 0, Periodic fun y => f (y, t)) (a j : ℕ) :
    eLpNorm (fun z => z.2 ^ a • iteratedFDeriv ℝ j (f ∘ shear ν) z) p (cylinderMeasure d) ≤
      2 ^ j * eLpNorm (fun z => z.2 ^ a • iteratedFDeriv ℝ j f z) p (cylinderMeasure d) := by
  let g := fun z : Point d × ℝ => z.2 ^ a • iteratedFDeriv ℝ j f z
  have hg : ∀ t > 0, Periodic fun y => g (y, t) := fun t ht y k =>
    congrArg (t ^ a • ·) (periodic_iteratedFDeriv hf j t ht y k)
  have h : eLpNorm (fun z => z.2 ^ a • iteratedFDeriv ℝ j (f ∘ shear ν) z) p (cylinderMeasure d) ≤
      eLpNorm ((2 ^ j : ℝ) • fun z => ‖g (shear ν z)‖) p (cylinderMeasure d) := by
    refine eLpNorm_mono_real (measurable_weighted (smoothNear_comp_shear ν hs) a j) fun z => ?_
    change ‖z.2 ^ a • iteratedFDeriv ℝ j (f ∘ shear ν) z‖ ≤
      2 ^ j * ‖z.2 ^ a • iteratedFDeriv ℝ j f (shear ν z)‖
    rw [norm_smul, norm_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_comp_shear_le ν hν f j z) (norm_nonneg _)
  refine h.trans_eq ?_
  have hm : AEStronglyMeasurable (fun z => g (shear ν z)) (cylinderMeasure d) :=
    ((measurable_weighted hs a j).comp_measurePreserving (wrap_mp ν)).congr
      (comp_shear_ae ν hg).symm
  rw [eLpNorm_const_smul, eLpNorm_norm _ hm]
  change _ * eLpNorm (g ∘ shear ν) p (cylinderMeasure d) = _
  rw [eLpNorm_comp_shear ν p (measurable_weighted hs a j) hg,
    Real.enorm_of_nonneg (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]

public theorem memLp_weighted_comp_shear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : Point d) (hν : ‖ν‖ ≤ 1) {p : ℝ≥0∞} {f : Point d × ℝ → E} (hs : SmoothNear (cylinder d) f)
    (hf : ∀ t > 0, Periodic fun y => f (y, t)) (a j : ℕ)
    (hm : MemLp (fun z => z.2 ^ a • iteratedFDeriv ℝ j f z) p (cylinderMeasure d)) :
    MemLp (fun z => z.2 ^ a • iteratedFDeriv ℝ j (f ∘ shear ν) z) p (cylinderMeasure d) :=
  memLp_iff.mpr ((eLpNorm_weighted_comp_shear_le ν hν p hs hf a j).trans_lt
    (ENNReal.mul_lt_top (by simp) (memLp_iff.mp hm)))

public theorem normLp_weighted_comp_shear_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : Point d) (hν : ‖ν‖ ≤ 1) {f : Point d × ℝ → E} (hs : SmoothNear (cylinder d) f)
    (hf : ∀ t > 0, Periodic fun y => f (y, t)) (a j : ℕ) :
    normLp 2 (cylinderMeasure d) (fun z => z.2 ^ a • iteratedFDeriv ℝ j (f ∘ shear ν) z) ≤
      2 ^ j * normLp 2 (cylinderMeasure d) (fun z => z.2 ^ a • iteratedFDeriv ℝ j f z) := by
  unfold normLp lpNorm
  by_cases hm : MemLp (fun z => z.2 ^ a • iteratedFDeriv ℝ j f z) (exponent 2) (cylinderMeasure d)
  · have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (memLp_iff.mp hm).ne)
      (eLpNorm_weighted_comp_shear_le ν hν (exponent 2) hs hf a j)
    simpa using h
  · have hm' : ¬ MemLp (fun z => z.2 ^ a • iteratedFDeriv ℝ j (f ∘ shear ν) z) (exponent 2)
        (cylinderMeasure d) := by
      intro h
      refine hm ?_
      have hν' : ‖-ν‖ ≤ 1 := by rwa [norm_neg]
      have h' := memLp_weighted_comp_shear (-ν) hν' (smoothNear_comp_shear ν hs)
        (fun t ht => periodic_comp_shear ν (hf t ht)) a j h
      rwa [comp_shear_neg] at h'
    rw [memLp_iff, not_lt, top_le_iff] at hm'
    rw [hm', ENNReal.toReal_top]
    positivity

/-- The moment norms of the two coordinate systems are comparable. -/
public theorem momentNorm_comp_shear_le (ν : Point d) (hν : ‖ν‖ ≤ 1) {F : Fin d → LiftFunction d m}
    (hs : ∀ i, SmoothNear (cylinder d) (F i)) (hf : ∀ i, ∀ t > 0, Periodic fun y => F i (y, t))
    (a r : ℕ) : momentNorm a r (fun i => F i ∘ shear ν) ≤ 2 ^ r * momentNorm a r F := by
  unfold momentNorm
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  refine (normLp_weighted_comp_shear_le ν hν (hs i) (hf i) a j).trans
    (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
  exact pow_le_pow_right₀ (by norm_num) (by simpa [Finset.mem_range, Nat.lt_succ_iff] using hj)

/-! ## The problem -/

/-- A half-space solution, seen in the boundary phase. -/
public theorem lift_of_halfSolution {A : Coeff d m} {ν : Point d} {h : Field d m}
    {G : Fin d → LiftFunction d m} {W : LiftFunction d m}
    (hW : HalfSolution A ν h G W) :
    SmoothNear (cylinder d) (W ∘ shear ν) ∧
      (∀ t ≥ 0, Periodic fun θ => (W ∘ shear ν) (θ, t)) ∧
      (∀ i, liftDeriv ν i (W ∘ shear ν) = phaseD ν i W ∘ shear ν) ∧
      (∀ θ t, 0 < t → (∑ i, liftDeriv ν i
        (fun z => liftFlux A ν (W ∘ shear ν) i z + (G i ∘ shear ν) z) (θ, t)) = 0) ∧
      (∀ θ, (W ∘ shear ν) (θ, 0) = h θ) := by
  refine ⟨smoothNear_comp_shear ν hW.smooth, fun t ht => periodic_comp_shear ν (hW.periodic t ht),
    fun i => liftDeriv_comp_shear_phaseD ν i W, fun θ t ht => ?_, fun θ => ?_⟩
  · have he i : (fun z => liftFlux A ν (W ∘ shear ν) i z + (G i ∘ shear ν) z) =
        (fun z => act (A z.1) (fun j => phaseD ν j W z) i + G i z) ∘ shear ν := by
      rw [liftFlux_comp_shear]
      rfl
    simp only [he, liftDeriv_comp_shear]
    exact hW.equation (θ - t • ν) t ht
  · change W (θ - (0 : ℝ) • ν, 0) = h θ
    rw [zero_smul, sub_zero]
    exact hW.trace θ

end BoundaryLayers.HalfSpace
