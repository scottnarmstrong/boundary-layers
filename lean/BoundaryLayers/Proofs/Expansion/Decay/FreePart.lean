/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Expansion.Estimates
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.Fourier.Main
import BoundaryLayers.Proofs.Cell.FourierNorms.Main
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! The free part of a periodic function, and the bound of the rest under the mode gap. Expansion paper, Lemma 6.2,
Step 2. The free part is the average over the closure of the plane orthogonal to `ν` in the torus. -/

open MeasureTheory Set Filter TopologicalSpace
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.Decay

variable {d m : ℕ}

private theorem cq_add (x y : Point d) : cellQuotient (x + y) = cellQuotient x + cellQuotient y := by
  funext i
  simp [cellQuotient]

private theorem cq_open (d : ℕ) : IsOpenQuotientMap (cellQuotient (d := d)) := by
  have hprod : IsOpenQuotientMap (Pi.map fun _ : Fin d => ((↑) : ℝ → UnitAddCircle)) :=
    IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  exact hprod.comp (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).isOpenQuotientMap

private theorem cq_fiber {x y : Point d} (h : cellQuotient x = cellQuotient y) :
    ∃ k : Fin d → ℤ, x = y + lattice k := by
  have h1 (i : Fin d) : ∃ k : ℤ, x i = y i + (k : ℝ) := by
    have h2 : ((x i - y i : ℝ) : UnitAddCircle) = 0 := by
      have := congrFun h i
      simp only [cellQuotient] at this
      rw [AddCircle.coe_sub, this, sub_self]
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h2
    refine ⟨k, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hk
    linarith
  choose k hk using h1
  refine ⟨k, ?_⟩
  ext i
  exact hk i

/-- A point of the plane orthogonal to `ν`, in the torus. -/
private def planeHom (ν : Point d) : (LinearMap.ker (innerSL ℝ ν : Point d →ₗ[ℝ] ℝ)) →+ UnitAddTorus (Fin d) where
  toFun v := cellQuotient (v : Point d)
  map_zero' := by
    funext i
    simp [cellQuotient]
  map_add' _ _ := cq_add _ _

/-- The closure of the plane in the torus. -/
private def planeGroup (ν : Point d) : AddSubgroup (UnitAddTorus (Fin d)) :=
  (planeHom ν).range.topologicalClosure

private instance (ν : Point d) : CompactSpace (planeGroup ν) :=
  isCompact_iff_compactSpace.1 (AddSubgroup.isClosed_topologicalClosure _).isCompact

private instance (ν : Point d) : MeasurableSpace (planeGroup ν) := borel _

private instance (ν : Point d) : BorelSpace (planeGroup ν) := ⟨rfl⟩

private def planeMeasure (ν : Point d) : Measure (planeGroup ν) := Measure.addHaarMeasure ⊤

private instance (ν : Point d) : IsProbabilityMeasure (planeMeasure ν) :=
  ⟨by
    have h := Measure.addHaarMeasure_self (K₀ := (⊤ : PositiveCompacts (planeGroup ν)))
    simpa [planeMeasure] using h⟩

private instance (ν : Point d) : (planeMeasure ν).IsAddLeftInvariant := by
  unfold planeMeasure
  infer_instance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The function on the torus. -/
private def descend (f : Point d → E) (h : UnitAddTorus (Fin d)) : E :=
  f (Function.surjInv (cq_open d).surjective h)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem descend_apply {f : Point d → E} (hp : Periodic f) (x : Point d) :
    descend f (cellQuotient x) = f x := by
  obtain ⟨k, hk⟩ := cq_fiber (Function.surjInv_eq (cq_open d).surjective (cellQuotient x))
  unfold descend
  rw [hk]
  exact hp x k

omit [NormedSpace ℝ E] in
private theorem continuous_descend {f : Point d → E} (hf : Continuous f) (hp : Periodic f) :
    Continuous (descend f) := by
  refine (cq_open d).isQuotientMap.continuous_iff.2 ?_
  have : descend f ∘ cellQuotient = f := funext fun x => descend_apply hp x
  rwa [this]

/-- The average over the closure of the plane. -/
private def freePart (ν : Point d) (f : Point d → E) (y : Point d) : E :=
  ∫ h : planeGroup ν, descend f (cellQuotient y + (h : UnitAddTorus (Fin d))) ∂planeMeasure ν

omit [NormedSpace ℝ E] in
private theorem exists_bound_descend {f : Point d → E} (hf : Continuous f) (hp : Periodic f) :
    ∃ C : ℝ, ∀ h, ‖descend f h‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (continuous_descend hf hp).continuousOn
  exact ⟨C, fun h => hC h (mem_univ _)⟩

omit [NormedSpace ℝ E] in
private theorem continuous_shifted (ν : Point d) {f : Point d → E} (hf : Continuous f) (hp : Periodic f)
    (y : Point d) : Continuous fun h : planeGroup ν =>
      descend f (cellQuotient y + (h : UnitAddTorus (Fin d))) :=
  (continuous_descend hf hp).comp
    (by fun_prop : Continuous fun h : planeGroup ν => cellQuotient y + (h : UnitAddTorus (Fin d)))

omit [NormedSpace ℝ E] in
private theorem integrable_shifted (ν : Point d) {f : Point d → E} (hf : Continuous f) (hp : Periodic f)
    (y : Point d) : Integrable (fun h : planeGroup ν =>
      descend f (cellQuotient y + (h : UnitAddTorus (Fin d)))) (planeMeasure ν) :=
  (continuous_shifted ν hf hp y).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem descend_shift {f : Point d → E} (hp : Periodic f) (y : Point d) (h : UnitAddTorus (Fin d)) :
    descend f (cellQuotient y + h) = f (y + Function.surjInv (cq_open d).surjective h) := by
  have h1 := Function.surjInv_eq (cq_open d).surjective h
  conv_lhs => rw [← h1, ← cq_add]
  exact descend_apply hp _

private theorem periodic_freePart (ν : Point d) (f : Point d → E) : Periodic (freePart ν f) := by
  intro y k
  have h : cellQuotient (y + lattice k) = cellQuotient y := by
    rw [cq_add]
    have : cellQuotient (lattice k : Point d) = 0 := by
      funext i
      change ((((k i : ℤ) : ℝ)) : UnitAddCircle) = 0
      exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨k i, by simp⟩
    rw [this, add_zero]
  unfold freePart
  rw [h]

private theorem freePart_invariant (ν : Point d) (f : Point d → E) (y w : Point d) (hw : inner ℝ ν w = 0) :
    freePart ν f (y + w) = freePart ν f y := by
  have hmem : cellQuotient w ∈ planeGroup ν :=
    AddSubgroup.le_topologicalClosure _ ⟨⟨w, hw⟩, rfl⟩
  have h := integral_add_left_eq_self (μ := planeMeasure ν)
    (fun h : planeGroup ν => descend f (cellQuotient y + (h : UnitAddTorus (Fin d))))
    (⟨cellQuotient w, hmem⟩ : planeGroup ν)
  unfold freePart
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  change descend f (cellQuotient (y + w) + _) = descend f (cellQuotient y + (cellQuotient w + _))
  rw [cq_add, add_assoc]

private theorem hasFDerivAt_freePart (ν : Point d) {f : Point d → E} (hf : ContDiff ℝ 1 f)
    (hp : Periodic f) (y : Point d) : HasFDerivAt (freePart ν f) (freePart ν (fderiv ℝ f) y) y := by
  have hpd : Periodic (fderiv ℝ f) := fun x k => by
    have h : (fun z => f (z + lattice k)) = f := funext fun z => hp z k
    rw [← fderiv_comp_add_right, h]
  have hcd : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := exists_bound_descend hcd hpd
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) (bound := fun _ => C)
    (F := fun x (h : planeGroup ν) => descend f (cellQuotient x + (h : UnitAddTorus (Fin d))))
    (F' := fun x (h : planeGroup ν) => descend (fderiv ℝ f) (cellQuotient x + (h : UnitAddTorus (Fin d))))
    univ_mem (Eventually.of_forall fun x => (continuous_shifted ν hf.continuous hp x).aestronglyMeasurable)
    (integrable_shifted ν hf.continuous hp y) (continuous_shifted ν hcd hpd y).aestronglyMeasurable
    (Eventually.of_forall fun h x _ => hC _) (integrable_const _) (Eventually.of_forall fun h x _ => ?_)
  set v := Function.surjInv (cq_open d).surjective (h : UnitAddTorus (Fin d)) with hv
  have h1 : (fun x => descend f (cellQuotient x + (h : UnitAddTorus (Fin d)))) = fun x => f (x + v) :=
    funext fun x => descend_shift hp x _
  rw [h1, descend_shift hpd]
  have h2 := (((hf.differentiable one_ne_zero) (x + v)).hasFDerivAt).comp x ((hasFDerivAt_id (𝕜 := ℝ) x).add_const v)
  simpa [Function.comp_def] using h2

private theorem periodic_fderiv {f : Point d → E} (hp : Periodic f) : Periodic (fderiv ℝ f) := fun x k => by
  have h : (fun z => f (z + lattice k)) = f := funext fun z => hp z k
  rw [← fderiv_comp_add_right, h]

private theorem contDiff_freePart (ν : Point d) (n : ℕ) :
    ∀ {E : Type _} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Point d → E),
      ContDiff ℝ ∞ f → Periodic f → ContDiff ℝ n (freePart ν f) := by
  induction n with
  | zero =>
    intro E _ _ f hf hp
    refine contDiff_zero.2 (continuous_iff_continuousAt.2 fun y => ?_)
    exact (hasFDerivAt_freePart ν (hf.of_le (by exact_mod_cast le_top)) hp y).continuousAt
  | succ n ih =>
    intro E _ _ f hf hp
    have h (y : Point d) := hasFDerivAt_freePart ν (hf.of_le (by exact_mod_cast le_top)) hp y
    have h1 : fderiv ℝ (freePart ν f) = freePart ν (fderiv ℝ f) := funext fun y => (h y).fderiv
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 from by push_cast; rfl, contDiff_succ_iff_fderiv]
    refine ⟨fun y => (h y).differentiableAt, fun h2 => ?_, ?_⟩
    · exact absurd h2 (by exact WithTop.natCast_ne_top n)
    rw [h1]
    exact ih (fderiv ℝ f) (hf.fderiv_right (by exact le_rfl)) (periodic_fderiv hp)

private theorem smooth_freePart (ν : Point d) {f : Point d → Value m} (hf : TorusSmooth f) :
    TorusSmooth (freePart ν f) :=
  ⟨contDiff_infty.2 fun n => contDiff_freePart ν n f hf.1 hf.2, periodic_freePart ν f⟩

private theorem freePart_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E]
    [CompleteSpace F] (ν : Point d) (L : E →L[ℝ] F) {f : Point d → E} (hf : Continuous f) (hp : Periodic f)
    (y : Point d) : freePart ν (fun x => L (f x)) y = L (freePart ν f y) := by
  unfold freePart
  rw [← L.integral_comp_comm (integrable_shifted ν hf hp y)]
  rfl

private theorem cellDerivs_freePart (ν : Point d) {f : Point d → Value m} (hf : TorusSmooth f)
    (w : List (Fin d)) :
    TorusSmooth (cellDerivs w f) ∧ cellDerivs w (freePart ν f) = freePart ν (cellDerivs w f) := by
  induction w with
  | nil => exact ⟨hf, rfl⟩
  | cons i w ih =>
    obtain ⟨hs, he⟩ := ih
    have hs1 : ContDiff ℝ ∞ (cellDerivs (i :: w) f) :=
      (hs.1.fderiv_right (by exact le_rfl)).clm_apply contDiff_const
    have hs2 : Periodic (cellDerivs (i :: w) f) := fun x k => by
      have := periodic_fderiv hs.2 x k
      change fderiv ℝ (cellDerivs w f) (x + lattice k) (basis i) = fderiv ℝ (cellDerivs w f) x (basis i)
      rw [this]
    refine ⟨⟨hs1, hs2⟩, funext fun y => ?_⟩
    change fderiv ℝ (cellDerivs w (freePart ν f)) y (basis i) = _
    rw [he, (hasFDerivAt_freePart ν (hs.1.of_le (by exact_mod_cast le_top)) hs.2 y).fderiv]
    exact (freePart_comp ν (ContinuousLinearMap.apply ℝ (Value m) (basis i))
      (hs.1.continuous_fderiv (by simp)) (periodic_fderiv hs.2) y).symm

/-! ## Fourier coefficients -/

/-- Translations keep the average of a periodic function. -/
private theorem average_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : Point d → F} (hg : Continuous g) (hp : Periodic g) (v : Point d) :
    average (fun x => g (x + v)) = average g := by
  have h (u : Point d → F) (hu : Continuous u) (hup : Periodic u) :
      average u = ∫ h, descend u h := by
    have hm := (TorusQuotientMeasure.proof d).1
    unfold average
    rw [← hm.map_eq, integral_map hm.measurable.aemeasurable
      (continuous_descend hu hup).aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun x => (descend_apply hup x).symm)
  have hp' : Periodic fun x => g (x + v) := fun x k => by
    change g (x + lattice k + v) = g (x + v)
    rw [add_right_comm]
    exact hp _ k
  rw [h _ (by fun_prop) hp', h g hg hp]
  have h1 : (fun h => descend (fun x => g (x + v)) h) = fun h => descend g (h + cellQuotient v) := by
    funext h
    obtain ⟨x, rfl⟩ := (cq_open d).surjective h
    rw [descend_apply hp', ← cq_add, descend_apply hp]
  rw [h1]
  exact integral_add_right_eq_self (descend g) (cellQuotient v)

private theorem character_add (z : Fin d → ℤ) (x v : Point d) :
    cellCharacter z (x + v) = cellCharacter z x * cellCharacter z v := by
  unfold cellCharacter
  rw [cq_add]
  change ∏ i, fourier (z i) (cellQuotient x i + cellQuotient v i) =
    (∏ i, fourier (z i) (cellQuotient x i)) * ∏ i, fourier (z i) (cellQuotient v i)
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [fourier_apply, smul_add, AddCircle.toCircle_add]

private theorem character_real (z : Fin d → ℤ) (x : Point d) :
    cellCharacter z x = Complex.exp (2 * Real.pi * (inner ℝ (lattice z) x : ℝ) * Complex.I) := by
  unfold cellCharacter
  change ∏ i, fourier (z i) (cellQuotient x i) = _
  have h (i : Fin d) : fourier (z i) (cellQuotient x i) =
      Complex.exp (2 * Real.pi * (z i : ℝ) * (x i : ℝ) * Complex.I) := by
    change fourier (z i) ((x i : ℝ) : UnitAddCircle) = _
    rw [fourier_coe_apply]
    congr 1
    push_cast
    ring
  simp only [h]
  rw [← Complex.exp_sum]
  congr 1
  rw [PiLp.inner_apply]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (lattice z).ofLp i = (z i : ℝ) from rfl]
  simp
  ring

private theorem continuous_character (z : Fin d → ℤ) : Continuous (cellCharacter (d := d) z) :=
  (UnitAddTorus.mFourier z).continuous.comp (cq_open d).continuous

private theorem periodic_character (z : Fin d → ℤ) : Periodic (cellCharacter (d := d) z) := fun x k => by
  unfold cellCharacter
  have : cellQuotient (x + lattice k) = cellQuotient x := by
    rw [cq_add]
    have h : cellQuotient (lattice k : Point d) = 0 := by
      funext i
      change ((((k i : ℤ) : ℝ)) : UnitAddCircle) = 0
      exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨k i, by simp⟩
    rw [h, add_zero]
  rw [this]

/-- If the mode is not free, its character has mean zero on the closure of the plane. -/
private theorem integral_character_eq_zero (ν : Point d) (z : Fin d → ℤ) (hz : project ν (lattice z) ≠ 0)
    (hν : ‖ν‖ = 1) : freePart ν (cellCharacter z) (0 : Point d) = 0 := by
  set P := project ν (lattice z) with hP
  have hPn : 0 < ‖P‖ ^ 2 := by
    have := norm_pos_iff.2 hz
    positivity
  have hνν : inner ℝ ν ν = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, hν, one_pow]
  have hPν : inner ℝ ν P = (0 : ℝ) := by
    rw [hP, project, inner_sub_right, real_inner_smul_right, hνν, mul_one, sub_self]
  set w : Point d := (1 / (2 * ‖P‖ ^ 2)) • P with hw
  have hwν : inner ℝ ν w = (0 : ℝ) := by rw [hw, real_inner_smul_right, hPν, mul_zero]
  have hzP : inner ℝ (lattice z) P = ‖P‖ ^ 2 := by
    have h1 : lattice z = P + inner ℝ ν (lattice z) • ν := by
      rw [hP, project]
      abel
    conv_lhs => rw [h1]
    rw [inner_add_left, real_inner_smul_left, hPν, mul_zero, add_zero, real_inner_self_eq_norm_sq]
  have hχ : cellCharacter z w = -1 := by
    rw [character_real]
    have : inner ℝ (lattice z) w = (1 / 2 : ℝ) := by
      rw [hw, real_inner_smul_right, hzP]
      field_simp
    rw [this, ← Complex.exp_pi_mul_I]
    congr 1
    push_cast
    ring
  have h1 := freePart_invariant ν (cellCharacter (d := d) z) 0 w hwν
  have h2 : freePart ν (cellCharacter z) ((0 : Point d) + w) =
      cellCharacter z w * freePart ν (cellCharacter z) (0 : Point d) := by
    unfold freePart
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    change descend (cellCharacter z) (cellQuotient ((0 : Point d) + w) + _) =
      cellCharacter z w * descend (cellCharacter z) (cellQuotient (0 : Point d) + _)
    rw [descend_shift (periodic_character z), descend_shift (periodic_character z), zero_add, zero_add,
      character_add]
  rw [h2, hχ, neg_one_mul] at h1
  have h3 : (2 : ℂ) * freePart ν (cellCharacter z) (0 : Point d) = 0 := by
    linear_combination -h1
  exact (mul_eq_zero.1 h3).resolve_left two_ne_zero

/-- Free modes are not changed by the average. -/
private theorem integral_character_eq_one (ν : Point d) (z : Fin d → ℤ) (hz : project ν (lattice z) = 0) :
    freePart ν (cellCharacter z) (0 : Point d) = 1 := by
  have h1 : ∀ h ∈ planeGroup ν, UnitAddTorus.mFourier z h = 1 := by
    have hcl : IsClosed {h : UnitAddTorus (Fin d) | UnitAddTorus.mFourier z h = 1} :=
      isClosed_eq (UnitAddTorus.mFourier z).continuous continuous_const
    refine fun h hh => closure_minimal ?_ hcl (show h ∈ closure ((planeHom ν).range : Set _) from hh)
    rintro _ ⟨⟨v, hv⟩, rfl⟩
    change cellCharacter z v = 1
    have h2 : inner ℝ (lattice z) v = (0 : ℝ) := by
      have h3 : lattice z = inner ℝ ν (lattice z) • ν := by
        rw [project, sub_eq_zero] at hz
        exact hz
      have hv' : inner ℝ ν v = (0 : ℝ) := hv
      rw [h3, real_inner_smul_left, hv', mul_zero]
    rw [character_real, h2]
    simp
  have h2 (g : planeGroup ν) : descend (cellCharacter z)
      (cellQuotient (0 : Point d) + (g : UnitAddTorus (Fin d))) = 1 := by
    have h0 : cellQuotient (0 : Point d) = 0 := by
      funext i
      simp [cellQuotient]
    rw [h0, zero_add]
    obtain ⟨x, hx⟩ := (cq_open d).surjective (g : UnitAddTorus (Fin d))
    rw [← hx, descend_apply (periodic_character z)]
    change UnitAddTorus.mFourier z (cellQuotient x) = 1
    rw [hx]
    exact h1 _ g.2
  unfold freePart
  simp only [h2]
  simp

private theorem coeff_freePart (ν : Point d) {u : Point d → ℂ} (hu : Continuous u) (hp : Periodic u)
    (z : Fin d → ℤ) :
    cellCoeff (freePart ν u) z = freePart ν (cellCharacter z) (0 : Point d) * cellCoeff u z := by
  set V := fun h : planeGroup ν =>
    Function.surjInv (cq_open d).surjective (h : UnitAddTorus (Fin d)) with hV
  have hc (x : Point d) : freePart ν u x = ∫ h, descend u (cellQuotient x + (h : UnitAddTorus (Fin d)))
      ∂planeMeasure ν := rfl
  have h0 : freePart ν (cellCharacter z) (0 : Point d) =
      ∫ h, cellCharacter z (V h) ∂planeMeasure ν := by
    unfold freePart
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    change descend _ _ = _
    rw [descend_shift (periodic_character z), zero_add]
  -- the integrand on the product
  set F : Point d → planeGroup ν → ℂ := fun x h =>
    cellCharacter (-z) x * descend u (cellQuotient x + (h : UnitAddTorus (Fin d))) with hF
  have hFc : Continuous (Function.uncurry F) := by
    refine ((continuous_character (-z)).comp continuous_fst).mul ?_
    exact (continuous_descend hu hp).comp
      (((cq_open d).continuous.comp continuous_fst).add (continuous_subtype_val.comp continuous_snd))
  have : IsFiniteMeasure (torus d) := ⟨by
    rw [(TorusQuotientMeasure.proof d).2]
    exact ENNReal.one_lt_top⟩
  have hFi : Integrable (Function.uncurry F) ((torus d).prod (planeMeasure ν)) := by
    obtain ⟨C, hC⟩ := exists_bound_descend hu hp
    refine Integrable.of_bound hFc.aestronglyMeasurable C (Eventually.of_forall fun q => ?_)
    change ‖cellCharacter (-z) q.1 * descend u _‖ ≤ C
    rw [norm_mul]
    have h1 : ‖cellCharacter (-z) q.1‖ ≤ 1 := by
      rw [character_real, Complex.norm_exp]
      simp
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (hC _)
  have h1 : cellCoeff (freePart ν u) z = ∫ h, (∫ x, F x h ∂torus d) ∂planeMeasure ν := by
    unfold cellCoeff average
    rw [← integral_integral_swap hFi]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change cellCharacter (-z) x * freePart ν u x = ∫ h, F x h ∂planeMeasure ν
    rw [hc, ← MeasureTheory.integral_const_mul]
  have h2 (h : planeGroup ν) : (∫ x, F x h ∂torus d) = cellCharacter z (V h) * cellCoeff u z := by
    have h3 : (fun x => F x h) = fun x => cellCharacter z (V h) *
        (fun y => cellCharacter (-z) y * u y) (x + V h) := by
      funext x
      simp only [hF]
      rw [descend_shift hp, character_add]
      have h4 : cellCharacter z (V h) * cellCharacter (-z) (V h) = 1 := by
        rw [character_real, character_real, ← Complex.exp_add]
        have : lattice (-z) = -(lattice z : Point d) := by
          ext i
          change (((-z) i : ℤ) : ℝ) = -((z i : ℤ) : ℝ)
          simp
        rw [this, inner_neg_left]
        push_cast
        rw [← Complex.exp_zero]
        congr 1
        ring
      change _ = cellCharacter z (V h) *
        (cellCharacter (-z) x * cellCharacter (-z) (V h) * u (x + V h))
      linear_combination (-(cellCharacter (-z) x * u (x + V h))) * h4
    rw [h3, MeasureTheory.integral_const_mul]
    congr 1
    refine average_add (g := fun y => cellCharacter (-z) y * u y) ((continuous_character (-z)).mul hu)
      (fun y k => ?_) (V h)
    change cellCharacter (-z) (y + lattice k) * u (y + lattice k) = _
    rw [periodic_character (-z) y k, hp y k]
  rw [h1, h0, ← MeasureTheory.integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall h2)

/-! ## The bound -/

private theorem sum_project_sq (ν k : Point d) :
    ∑ i, (inner ℝ k (project ν (basis i)) : ℝ) ^ 2 = ‖project ν k‖ ^ 2 := by
  have h (i : Fin d) : (inner ℝ k (project ν (basis i)) : ℝ) = project ν k i := by
    have h1 : (inner ℝ ν (basis i) : ℝ) = ν i := by simp [basis, EuclideanSpace.inner_single_right]
    have h2 : (inner ℝ k (basis i) : ℝ) = k i := by simp [basis, EuclideanSpace.inner_single_right]
    rw [project, inner_sub_right, real_inner_smul_right, h1, h2, real_inner_comm ν k]
    change k i - ν i * inner ℝ ν k = k i - inner ℝ ν k * ν i
    ring
  simp only [h]
  rw [EuclideanSpace.real_norm_sq_eq]

private theorem symbol_prod (z : Fin d → ℤ) (σ : ℕ) (w : Fin σ → Fin d) :
    ‖((List.ofFn w).map fun i => cellSymbol z (basis i)).prod‖ ^ 2 =
      ∏ l, (2 * Real.pi) ^ 2 * (z (w l) : ℝ) ^ 2 := by
  have h (i : Fin d) : ‖cellSymbol z (basis i)‖ ^ 2 = (2 * Real.pi) ^ 2 * (z i : ℝ) ^ 2 := by
    have h1 : (inner ℝ (lattice z) (basis i) : ℝ) = z i := by
      simp [basis, lattice, EuclideanSpace.inner_single_right]
      rfl
    unfold cellSymbol
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, h1, mul_pow]
  rw [List.map_ofFn, List.prod_ofFn, norm_prod, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun l _ => h (w l)

private theorem cellDerivs_coeff {u : Point d → ℂ} (hu : TorusSmooth u) (w : List (Fin d)) (z : Fin d → ℤ) :
    TorusSmooth (cellDerivs w u) ∧
      cellCoeff (cellDerivs w u) z = (w.map fun i => cellSymbol z (basis i)).prod * cellCoeff u z := by
  induction w with
  | nil => exact ⟨hu, by simp [cellDerivs]⟩
  | cons i w ih =>
    obtain ⟨hs, he⟩ := ih
    have h := TorusFourierDerivative.proof d (cellDerivs w u) hs (basis i) z
    have h1 : TorusSmooth (cellDerivs (i :: w) u) :=
      ((TorusSmoothData.proof d u hu).1 (i :: w)).1
    refine ⟨h1, ?_⟩
    change cellCoeff (fun x => fderiv ℝ (cellDerivs w u) x (basis i)) z = _
    rw [h, he, List.map_cons, List.prod_cons, mul_assoc]

/-- One coefficient of a mode which is not free. -/
private theorem coeff_le {ν : Point d} {H T : ℝ} (hH : 0 < H) (hT : 0 < T) {σ : ℕ}
    (hgap : ModeGap H σ ν T) {u : Point d → ℂ} (hu : TorusSmooth u) (z : Fin d → ℤ)
    (hz : project ν (lattice z) ≠ 0) :
    ‖cellCoeff u z‖ ^ 2 ≤ (H * T) ^ 2 * ∑ w : Fin σ → Fin d, ∑ i, ‖cellCoeff
      (cellDerivs (List.ofFn w) fun x => fderiv ℝ u x (project ν (basis i))) z‖ ^ 2 := by
  set c := ‖cellCoeff u z‖ ^ 2 with hc
  have hc0 : 0 ≤ c := sq_nonneg _
  set p := ‖project ν (lattice z)‖ with hp
  have hp0 : 0 < p := norm_pos_iff.2 hz
  set k := ‖(lattice z : Point d)‖ with hk
  have hk0 : 0 < k := by
    refine norm_pos_iff.2 fun h => hz ?_
    rw [h]
    simp [project]
  have hgap' : 1 ≤ H * T * k ^ σ * p := by
    have h := hgap z hz
    rw [← hp, ← hk] at h
    have h1 : 0 < H * T * k ^ σ := by positivity
    have h2 := mul_le_mul_of_nonneg_left h h1.le
    rwa [mul_inv_cancel₀ h1.ne'] at h2
  have hsm (v : Point d) : TorusSmooth fun x => fderiv ℝ u x v := by
    refine ⟨(hu.1.fderiv_right (by exact le_rfl)).clm_apply contDiff_const, fun x l => ?_⟩
    change fderiv ℝ u (x + lattice l) v = fderiv ℝ u x v
    rw [periodic_fderiv hu.2 x l]
  have hterm (w : Fin σ → Fin d) (i : Fin d) : ‖cellCoeff
      (cellDerivs (List.ofFn w) fun x => fderiv ℝ u x (project ν (basis i))) z‖ ^ 2 =
      (∏ l, (2 * Real.pi) ^ 2 * (z (w l) : ℝ) ^ 2) *
        ((2 * Real.pi) ^ 2 * (inner ℝ (lattice z) (project ν (basis i)) : ℝ) ^ 2 * c) := by
    rw [(cellDerivs_coeff (hsm _) _ z).2, TorusFourierDerivative.proof d u hu (project ν (basis i)) z,
      norm_mul, norm_mul, mul_pow, mul_pow, symbol_prod, hc]
    congr 2
    unfold cellSymbol
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
  have hsum : (∑ w : Fin σ → Fin d, ∑ i, ‖cellCoeff
      (cellDerivs (List.ofFn w) fun x => fderiv ℝ u x (project ν (basis i))) z‖ ^ 2) =
      ((2 * Real.pi) ^ 2 * k ^ 2) ^ σ * ((2 * Real.pi) ^ 2 * p ^ 2 * c) := by
    simp only [hterm]
    have h1 : (∑ w : Fin σ → Fin d, ∏ l, (2 * Real.pi) ^ 2 * (z (w l) : ℝ) ^ 2) =
        ((2 * Real.pi) ^ 2 * k ^ 2) ^ σ := by
      have h2 : ∑ i : Fin d, (2 * Real.pi) ^ 2 * (z i : ℝ) ^ 2 = (2 * Real.pi) ^ 2 * k ^ 2 := by
        rw [← Finset.mul_sum, hk, EuclideanSpace.real_norm_sq_eq]
        rfl
      rw [← h2, Fintype.sum_pow]
    have h3 : (∑ i, (2 * Real.pi) ^ 2 * (inner ℝ (lattice z) (project ν (basis i)) : ℝ) ^ 2 * c) =
        (2 * Real.pi) ^ 2 * p ^ 2 * c := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, sum_project_sq ν _]
    rw [← h1, ← h3, Finset.sum_mul_sum]
  rw [hsum]
  have hπ : 1 ≤ (2 * Real.pi) ^ 2 := by
    have := Real.two_le_pi
    exact one_le_pow₀ (by linarith)
  have h4 : 1 ≤ (H * T * k ^ σ * p) ^ 2 := one_le_pow₀ hgap'
  have h5 : 1 ≤ ((2 * Real.pi) ^ 2) ^ σ * (2 * Real.pi) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hπ) hπ
  calc c ≤ (H * T * k ^ σ * p) ^ 2 * (((2 * Real.pi) ^ 2) ^ σ * (2 * Real.pi) ^ 2) * c :=
        le_mul_of_one_le_left hc0 (one_le_mul_of_one_le_of_one_le h4 h5)
    _ = _ := by ring

private theorem scalar_bound {ν : Point d} (hν : ‖ν‖ = 1) {H T : ℝ} (hH : 0 < H) (hT : 0 < T) {σ : ℕ}
    (hgap : ModeGap H σ ν T) {u : Point d → ℂ} (hu : TorusSmooth u) (hfs : TorusSmooth (freePart ν u))
    (M : ℝ) (hM : ∀ (w : Fin σ → Fin d) i x,
      ‖cellDerivs (List.ofFn w) (fun x => fderiv ℝ u x (project ν (basis i))) x‖ ≤ M) :
    (average fun x => ‖u x - freePart ν u x‖ ^ 2) ≤
      (H * T) ^ 2 * (∑ _w : Fin σ → Fin d, ∑ _i : Fin d, M ^ 2) := by
  have : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩
  have hsm (v : Point d) : TorusSmooth fun x => fderiv ℝ u x v := by
    refine ⟨(hu.1.fderiv_right (by exact le_rfl)).clm_apply contDiff_const, fun x l => ?_⟩
    change fderiv ℝ u (x + lattice l) v = fderiv ℝ u x v
    rw [periodic_fderiv hu.2 x l]
  set g := fun (w : Fin σ → Fin d) (i : Fin d) =>
    cellDerivs (List.ofFn w) (fun x => fderiv ℝ u x (project ν (basis i))) with hg
  have hgs (w : Fin σ → Fin d) (i : Fin d) : TorusSmooth (g w i) :=
    ((TorusSmoothData.proof d _ (hsm _)).1 _).1
  set k := fun x => u x - freePart ν u x with hk
  have hks : TorusSmooth k :=
    ⟨hu.1.sub hfs.1, fun x l => by simp only [hk, hu.2 x l, hfs.2 x l]⟩
  have h1 := (TorusParseval.proof d k hks).2
  have h2 : HasSum (fun z => (H * T) ^ 2 * ∑ w : Fin σ → Fin d, ∑ i, ‖cellCoeff (g w i) z‖ ^ 2)
      ((H * T) ^ 2 * ∑ w : Fin σ → Fin d, ∑ i, average fun x => ‖g w i x‖ ^ 2) :=
    (hasSum_sum fun w _ => hasSum_sum fun i _ => (TorusParseval.proof d _ (hgs w i)).2).mul_left _
  have h3 (z : Fin d → ℤ) : ‖cellCoeff k z‖ ^ 2 ≤
      (H * T) ^ 2 * ∑ w : Fin σ → Fin d, ∑ i, ‖cellCoeff (g w i) z‖ ^ 2 := by
    have hint (v : Point d → ℂ) (hv : Continuous v) (hper : Periodic v) : Integrable (fun x => cellCharacter
      (-z) x * v x)
        (torus d) := by
      have hi : Integrable v (torus d) := by
        have : IsFiniteMeasure (torus d) := inferInstance
        have hb : Integrable (fun x => v x) (torus d) := by
          obtain ⟨C, hC⟩ := exists_bound_descend hv (hper : Periodic v)
          refine Integrable.of_bound hv.aestronglyMeasurable C (Eventually.of_forall fun x => ?_)
          have h := hC (cellQuotient x)
          rwa [descend_apply hper] at h
        exact hb
      refine hi.bdd_mul (c := 1) (continuous_character (-z)).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      rw [character_real, Complex.norm_exp]
      simp
    have h4 : cellCoeff k z = cellCoeff u z - cellCoeff (freePart ν u) z := by
      unfold cellCoeff average
      rw [← integral_sub (hint u hu.1.continuous hu.2) (hint _ hfs.1.continuous hfs.2)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hk]
      ring
    rw [h4, coeff_freePart ν hu.1.continuous hu.2]
    by_cases hz : project ν (lattice z) = 0
    · rw [integral_character_eq_one ν z hz, one_mul, sub_self, norm_zero, zero_pow two_ne_zero]
      positivity
    · rw [integral_character_eq_zero ν z hz hν, zero_mul, sub_zero]
      exact coeff_le hH hT hgap hu z hz
  refine (hasSum_le h3 h1 h2).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  refine Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun i _ => ?_
  unfold average
  refine (integral_mono (TorusParseval.proof d _ (hgs w i)).1 (integrable_const (M ^ 2)) fun x =>
    pow_le_pow_left₀ (norm_nonneg _) (hM w i x) 2).trans_eq ?_
  simp

private def component (j : Fin m) : Value m →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj j)

private theorem component_norm (j : Fin m) (v : Value m) : ‖component j v‖ = |v j| := by
  simp [component]

private theorem cellDerivs_clm {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) {f : Point d → F} (hf : ContDiff ℝ ∞ f)
    (w : List (Fin d)) :
    ContDiff ℝ ∞ (cellDerivs w f) ∧ cellDerivs w (fun x => L (f x)) = fun x => L (cellDerivs w f x) := by
  induction w with
  | nil => exact ⟨hf, rfl⟩
  | cons i w ih =>
    obtain ⟨hs, he⟩ := ih
    refine ⟨(hs.fderiv_right (by exact le_rfl)).clm_apply contDiff_const, funext fun x => ?_⟩
    change fderiv ℝ (cellDerivs w fun x => L (f x)) x (basis i) = L (fderiv ℝ (cellDerivs w f) x (basis i))
    rw [he]
    have h := L.hasFDerivAt.comp x (hs.differentiable (by simp) x).hasFDerivAt
    rw [show (fun x => L (cellDerivs w f x)) = L ∘ cellDerivs w f from rfl, h.fderiv]
    rfl

private theorem cellDerivs_append (w v : List (Fin d)) (f : Point d → Value m) :
    cellDerivs (w ++ v) f = cellDerivs w (cellDerivs v f) := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [List.cons_append, cellDerivs, ih]

private theorem cellDerivs_fderiv {f : Point d → Value m} (hf : TorusSmooth f) (v : Point d)
    (w : List (Fin d)) :
    cellDerivs w (fun x => fderiv ℝ f x v) = fun x => fderiv ℝ (cellDerivs w f) x v := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    funext x
    have hs : ContDiff ℝ ∞ (cellDerivs w f) := ((TorusSmoothData.proof d f hf).1 w).1.1
    have h2 : ContDiffAt ℝ ∞ (cellDerivs w f) x := hs.contDiffAt
    have hsymm : IsSymmSndFDerivAt ℝ (cellDerivs w f) x :=
      h2.isSymmSndFDerivAt (by
        rw [minSmoothness_of_isRCLikeNormedField]
        exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
    have hd : DifferentiableAt ℝ (fderiv ℝ (cellDerivs w f)) x :=
      (hs.fderiv_right (m := ∞) (by exact le_rfl)).differentiable (by simp) x
    have h3 (a b : Point d) : fderiv ℝ (fun y => fderiv ℝ (cellDerivs w f) y a) x b =
        fderiv ℝ (fderiv ℝ (cellDerivs w f)) x b a := by
      rw [fderiv_clm_apply hd (differentiableAt_const a)]
      simp
    change fderiv ℝ (cellDerivs w fun x => fderiv ℝ f x v) x (basis i) =
      fderiv ℝ (fun y => fderiv ℝ (cellDerivs w f) y (basis i)) x v
    rw [ih, h3, h3]
    exact hsymm _ _

/-- The free part, and the bound for the rest under the mode gap. Expansion paper, the estimate for
`(I - Π) W` in Lemma 6.2. -/
public theorem exists_freePart (d m K σ : ℕ) : ∃ C > 0, ∀ (ν : Point d) (H T : ℝ), ‖ν‖ = 1 → 0 < H →
    0 < T → ModeGap H σ ν T → ∀ (f : Field d m) (M : ℝ), TorusSmooth f →
    (∀ (i : Fin d) (w : List (Fin d)), w.length ≤ σ + K + d + 2 → ∀ y,
      ‖cellDerivs w (fun x => fderiv ℝ f x (project ν (basis i))) y‖ ≤ M) →
    ∃ P : Field d m, TorusSmooth P ∧ (∀ y w, inner ℝ ν w = 0 → P (y + w) = P y) ∧
      CellJetBound K (C * (H * T * M)) (fun y => f y - P y) := by
  obtain ⟨CS, hCS, hS⟩ := TorusSobolev.proof d m K
  set N : ℝ := (m : ℝ) * ∑ _w : Fin σ → Fin d, ∑ _i : Fin d, (1 : ℝ) with hN
  have hN0 : 0 ≤ N := by positivity
  refine ⟨CS * (Real.sqrt N + 1), by positivity, fun ν H T hν hH hT hgap f M hf hM => ?_⟩
  have hfs := smooth_freePart ν hf
  refine ⟨freePart ν f, hfs, fun y w hw => freePart_invariant ν f y w hw, ?_⟩
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have h0 : ∀ y : Point 0, y = 0 := fun y => by
      ext i
      exact i.elim0
    exfalso
    have : ‖ν‖ = 0 := by rw [h0 ν, norm_zero]
    rw [this] at hν
    exact absurd hν zero_ne_one
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ⟨0, hd⟩ [] (Nat.zero_le _) 0)
  set B := Real.sqrt N * (H * T * M) with hB
  have hB0 : 0 ≤ B := by positivity
  have hsm : TorusSmooth fun y => f y - freePart ν f y :=
    ⟨hf.1.sub hfs.1, fun x l => by
      change f (x + lattice l) - freePart ν f (x + lattice l) = _
      rw [hf.2 x l, hfs.2 x l]⟩
  have hL (w : List (Fin d)) (hw : w.length ≤ K + d + 2) :
      LpBound 2 (torus d) (cellDerivs w fun y => f y - freePart ν f y) B := by
    set g := cellDerivs w f with hg
    have hgs : TorusSmooth g := ((TorusSmoothData.proof d f hf).1 w).1
    have hgf := smooth_freePart ν hgs
    have hsub : (cellDerivs w fun y => f y - freePart ν f y) = fun y => g y - freePart ν g y := by
      rw [← (cellDerivs_freePart ν hf w).2]
      have h (v : List (Fin d)) : TorusSmooth (cellDerivs v f) ∧ TorusSmooth (cellDerivs v (freePart ν f)) ∧
          (cellDerivs v fun y => f y - freePart ν f y) =
            fun y => cellDerivs v f y - cellDerivs v (freePart ν f) y := by
        induction v with
        | nil => exact ⟨hf, hfs, rfl⟩
        | cons i v ih =>
          obtain ⟨h1, h2, h3⟩ := ih
          refine ⟨((TorusSmoothData.proof d f hf).1 _).1,
            ((TorusSmoothData.proof d _ hfs).1 _).1, funext fun x => ?_⟩
          change fderiv ℝ (cellDerivs v fun y => f y - freePart ν f y) x (basis i) =
            fderiv ℝ (cellDerivs v f) x (basis i) - fderiv ℝ (cellDerivs v (freePart ν f)) x (basis i)
          rw [h3, fderiv_fun_sub (h1.1.differentiable (by simp) x) (h2.1.differentiable (by simp) x)]
          rfl
      exact (h w).2.2
    rw [hsub]
    have hks : Continuous fun y => g y - freePart ν g y := hgs.1.continuous.sub hgf.1.continuous
    have hcomp (j : Fin m) : (average fun x => ‖component j (g x - freePart ν g x)‖ ^ 2) ≤
        (H * T) ^ 2 * (∑ _w : Fin σ → Fin d, ∑ _i : Fin d, M ^ 2) := by
      set u := fun x => component j (g x) with hu
      have hus : TorusSmooth u := ⟨(component j).contDiff.comp hgs.1, fun x l => by
        simp only [hu, hgs.2 x l]⟩
      have hfu : freePart ν u = fun x => component j (freePart ν g x) :=
        funext fun x => freePart_comp ν (component j) hgs.1.continuous hgs.2 x
      have h := scalar_bound hν hH hT hgap hus (by
        rw [hfu]
        exact ⟨(component j).contDiff.comp hgf.1, fun x l => by simp only [hgf.2 x l]⟩) M (fun v i x => ?_)
      · refine le_trans (le_of_eq ?_) h
        rw [hfu]
        simp only [hu, map_sub]
      have h1 : (fun x => fderiv ℝ u x (project ν (basis i))) =
          fun x => component j (fderiv ℝ g x (project ν (basis i))) := by
        funext x
        have h2 := (component j).hasFDerivAt.comp x (hgs.1.differentiable (by simp) x).hasFDerivAt
        rw [show u = component j ∘ g from rfl, h2.fderiv]
        rfl
      have hs : ContDiff ℝ ∞ fun x => fderiv ℝ g x (project ν (basis i)) :=
        (hgs.1.fderiv_right (by exact le_rfl)).clm_apply contDiff_const
      rw [h1, (cellDerivs_clm (component j) hs _).2]
      have h3 : cellDerivs (List.ofFn v) (fun x => fderiv ℝ g x (project ν (basis i))) =
          cellDerivs (List.ofFn v ++ w) (fun x => fderiv ℝ f x (project ν (basis i))) := by
        rw [cellDerivs_append, cellDerivs_fderiv hf]
      rw [h3, component_norm]
      refine (le_of_eq_of_le (Real.norm_eq_abs _).symm (PiLp.norm_apply_le _ j)).trans (hM i _ ?_ x)
      rw [List.length_append, List.length_ofFn]
      omega
    have h2 : exponent 2 = 2 := by norm_num [exponent]
    have : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩
    have hint : Integrable (fun x => ‖g x - freePart ν g x‖ ^ 2) (torus d) := by
      have hks' : TorusSmooth fun y => g y - freePart ν g y :=
        ⟨hgs.1.sub hgf.1, fun x l => by
          change g (x + lattice l) - freePart ν g (x + lattice l) = _
          rw [hgs.2 x l, hgf.2 x l]⟩
      obtain ⟨C, _, hC⟩ := (TorusSmoothData.proof d _ hks').2 0
      refine Integrable.of_bound (hks.norm.pow 2).aestronglyMeasurable (C ^ 2)
        (Eventually.of_forall fun x => ?_)
      change ‖‖g x - freePart ν g x‖ ^ 2‖ ≤ C ^ 2
      rw [norm_pow, norm_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) (hC [] le_rfl x) 2
    have hmem : MemLp (fun y => g y - freePart ν g y) 2 (torus d) :=
      (memLp_two_iff_integrable_sq_norm hks.aestronglyMeasurable).2 hint
    refine ⟨by rw [h2]; exact hmem, ?_⟩
    have hsq : (∫ x, ‖g x - freePart ν g x‖ ^ 2 ∂torus d) ≤ B ^ 2 := by
      have h3 (x : Point d) : ‖g x - freePart ν g x‖ ^ 2 =
          ∑ j, ‖component j (g x - freePart ν g x)‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.sum_congr rfl fun j _ => by rw [component_norm, sq_abs]
      have h4 (j : Fin m) : Integrable (fun x => ‖component j (g x - freePart ν g x)‖ ^ 2) (torus d) := by
        refine hint.mono' (((component j).continuous.comp hks).norm.pow 2).aestronglyMeasurable
          (Eventually.of_forall fun x => ?_)
        change ‖‖component j (g x - freePart ν g x)‖ ^ 2‖ ≤ _
        rw [norm_pow, norm_norm, component_norm]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (le_of_eq_of_le (Real.norm_eq_abs _).symm (PiLp.norm_apply_le _ j)) 2
      simp only [h3]
      rw [integral_finsetSum _ fun j _ => h4 j]
      refine (Finset.sum_le_sum fun j _ => hcomp j).trans_eq ?_
      rw [hB, mul_pow (Real.sqrt N), Real.sq_sqrt hN0, hN]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    unfold normLp
    rw [h2]
    have := lpNorm_nnreal_eq_integral_norm_rpow (p := 2) (by norm_num) hmem.aestronglyMeasurable
    rw [show ((2 : NNReal) : ℝ≥0∞) = 2 from rfl] at this
    rw [this]
    have h0 : 0 ≤ ∫ x, ‖g x - freePart ν g x‖ ^ 2 ∂torus d := integral_nonneg fun _ => sq_nonneg _
    simp only [NNReal.coe_ofNat, Real.rpow_two]
    refine (Real.rpow_le_rpow h0 hsq (by norm_num)).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB0]
    norm_num
  intro w hw y
  refine (hS _ B hsm hL w hw y).trans ?_
  rw [hB, mul_assoc]
  have h1 : Real.sqrt N ≤ Real.sqrt N + 1 := by linarith
  have h2 : 0 ≤ H * T * M := by positivity
  rw [mul_assoc CS (Real.sqrt N + 1)]
  simp only [mul_assoc H T M] at h2 ⊢
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 h2) hCS.le

end BoundaryLayers.Decay
