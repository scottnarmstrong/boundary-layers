/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.PoleAssembly.Algebra
import all BoundaryLayers.Proofs.Regularity.Layer.Family
import all BoundaryLayers.Proofs.Regularity.Graphs.Energy
import BoundaryLayers.Proofs.Regularity.Layer.Energy
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Closure properties of families with power bounds, inversion by an a priori estimate, and the energy of a
decaying invariant subspace (used for the two boundary solves). -/

open Set Filter ContinuousLinearMap NormedSpace
open scoped ContDiff Topology

namespace BoundaryLayers.RegPoleAssembly

open RegLayer

section Families

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {S T : Set E} {K : ℝ} {a : ℕ → ℕ}

theorem pb_restrict {f : E → V} (h : PowerBound S K a f) (hT : T ⊆ S) :
    PowerBound T K a f :=
  ⟨h.1.mono hT, fun j x hx => h.2 j x (hT hx)⟩

theorem pb_congr {f g : E → V} (h : PowerBound S K a f) (hS : IsOpen S) (hfg : EqOn g f S) :
    PowerBound S K a g := by
  refine ⟨h.1.congr hfg, fun j x hx => ?_⟩
  have he : g =ᶠ[nhds x] f := Filter.eventuallyEq_of_mem (hS.mem_nhds hx) hfg
  rw [(he.iteratedFDeriv ℝ j).self_of_nhds]
  exact h.2 j x hx

theorem pb_sum {ι : Type*} [Fintype ι] {f : ι → E → V} (h : ∀ i, PowerBound S K a (f i))
    (hS : IsOpen S) (hK : 0 ≤ K) (hcard : (Fintype.card ι : ℝ) ≤ K) :
    PowerBound S K (fun j => a j + 1) (fun x => ∑ i, f i x) := by
  refine ⟨ContDiffOn.sum fun i _ => (h i).1, fun j x hx => ?_⟩
  rw [iteratedFDeriv_fun_sum_apply fun i _ => ((h i).1.contDiffAt (hS.mem_nhds hx)).of_le
    (by exact_mod_cast le_top)]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => (h i).2 j x hx).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ']
  exact mul_le_mul_of_nonneg_right hcard (pow_nonneg hK _)

theorem pb_radius {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set (ℝ × E)}
    (hS : ∀ x ∈ S, |x.1| ≤ 1) :
    PowerBound S K (fun _ => 0) (fun x : ℝ × E => (x.1 : ℂ)) := by
  let L : ℝ × E →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ E)
  have hL : ‖L‖ ≤ 1 := by
    refine L.opNorm_le_bound zero_le_one fun v => ?_
    simp only [L, comp_apply, Complex.ofRealCLM_apply, coe_fst', Complex.norm_real, one_mul]
    exact norm_fst_le v
  change PowerBound S K (fun _ => 0) L
  refine ⟨L.contDiff.contDiffOn, fun j x hx => ?_⟩
  rw [pow_zero]
  match j with
  | 0 =>
    rw [norm_iteratedFDeriv_zero]
    simpa [L] using hS x hx
  | 1 =>
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero, L.fderiv]
    exact hL
  | n + 2 =>
    rw [← norm_iteratedFDeriv_fderiv,
      show fderiv ℝ L = fun _ => L from funext fun y => L.fderiv,
      iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]
    simp

theorem pb_smul {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
    [NormedSpace ℂ V] {S : Set E} {K : ℝ} {a b : ℕ → ℕ} {c : E → ℂ} {f : E → V}
    (hc : PowerBound S K a c) (hf : PowerBound S K b f) (hS : IsOpen S) (hK : 2 ≤ K) :
    PowerBound S K (eC a b) (fun x => c x • f x) := by
  refine pb_bilin (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] V →L[ℝ] V) ?_ hc hf hS hK
  exact opNorm_lsmul_le

end Families

theorem isUnit_of_bound {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [FiniteDimensional ℂ U] (T : U →L[ℂ] U) {M : ℝ} (hM : 0 ≤ M) (h : ∀ z, ‖z‖ ≤ M * ‖T z‖) :
    IsUnit T ∧ ‖Ring.inverse T‖ ≤ M := by
  have hinj : Function.Injective T.toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    have := h z
    rw [show T z = 0 from hz, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  let e : U ≃L[ℂ] U := (LinearEquiv.ofInjectiveEndo T.toLinearMap hinj).toContinuousLinearEquiv
  let u : (U →L[ℂ] U)ˣ := ContinuousLinearEquiv.toUnit e
  have hu : (u : U →L[ℂ] U) = T := ContinuousLinearMap.ext fun z => rfl
  refine ⟨hu ▸ u.isUnit, opNorm_le_bound _ hM fun y => ?_⟩
  have hy : T (Ring.inverse T y) = y := by
    have := DFunLike.congr_fun (Ring.mul_inverse_cancel T (hu ▸ u.isUnit)) y
    simpa only [mul_apply_eq_comp, one_apply_eq_self] using this
  have := h (Ring.inverse T y)
  rwa [hy] at this

theorem norm_le_of_coercive {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {c : ℝ} (hc : 0 < c) {T : V →L[ℂ] V} {v : V} (h : c⁻¹ * ‖v‖ ^ 2 ≤ (inner ℂ v (T v)).re) :
    ‖v‖ ≤ c * ‖T v‖ := by
  rcases (norm_nonneg v).eq_or_lt' with h0 | h0
  · rw [h0]
    positivity
  have h1 := h.trans (Complex.re_le_norm _ |>.trans (norm_inner_le_norm v (T v)))
  rw [inv_mul_le_iff₀ hc] at h1
  exact le_of_mul_le_mul_right (by nlinarith only [h1]) h0

theorem exp_intertwine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (A : E →L[ℂ] E) (B : F →L[ℂ] F) (L : E →L[ℂ] F) (h : ∀ z, L (A z) = B (L z)) (t : ℝ)
    (z : E) : L (exp ((t : ℂ) • A) z) = exp ((t : ℂ) • B) (L z) :=
  Graphs.flowIntertwine A B L h t z

/-- The energy of a subspace of solutions which decay, and along which the flux is accretive, is not negative. -/
theorem energy_nonneg {U W G : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [CompleteSpace U] [FiniteDimensional ℂ U] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W] [FiniteDimensional ℂ W] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] [FiniteDimensional ℂ G] {o : LayerOps U W G} {K : ℝ} (hK : 2 ≤ K)
    (ho : o.IsLayer K) (A B gen : U →L[ℂ] U)
    (hgen : ∀ w, o.generator (A w, B w) = (A (gen w), B (gen w))) (hd : Decays gen) (w : U) :
    0 ≤ (inner ℂ (A w) (B w)).re := by
  let v : ℝ → U := fun t => exp ((t : ℂ) • gen) w
  let f : ℝ → ℝ := fun t => (inner ℂ (A (v t)) (B (v t))).re
  have hv : ∀ t, HasDerivAt v (gen (v t)) t := fun t => Graphs.derivFlow gen t w
  have hderiv : ∀ t, HasDerivAt f (-(inner ℂ (o.gradient (A (v t), B (v t)))
      (o.flux (A (v t), B (v t)))).re) t := by
    intro t
    have hA : HasDerivAt (fun r => A (v r)) (A (gen (v t))) t :=
      (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hv t)
    have hB : HasDerivAt (fun r => B (v r)) (B (gen (v t))) t :=
      (B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hv t)
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hA.inner ℂ hB)
    have hid := (RegLayerIdentity.proof U W G o K hK ho (A (v t), B (v t))).2.2
    rw [hgen] at hid
    refine h.congr_deriv ?_
    rw [Complex.reCLM_apply, Complex.add_re, add_comm, hid]
  have hanti : Antitone f := by
    refine antitone_of_hasDerivAt_nonpos hderiv fun t => ?_
    have h := ho.accretive (o.gradient (A (v t), B (v t)))
    have h0 : 0 ≤ K⁻¹ * ‖o.gradient (A (v t), B (v t))‖ ^ 2 := by
      have : 0 ≤ K := by linarith
      positivity
    exact neg_nonpos.2 (h0.trans h)
  have hlim : Tendsto f atTop (𝓝 0) := by
    have h := (((A.continuous.tendsto 0).comp (hd w)).inner (𝕜 := ℂ)
      ((B.continuous.tendsto 0).comp (hd w)))
    rw [map_zero, map_zero, inner_zero_left] at h
    exact (Complex.continuous_re.tendsto 0).comp h
  have h := hanti.le_of_tendsto hlim 0
  have h0 : v 0 = w := by simp [v]
  simpa only [f, h0] using h

end BoundaryLayers.RegPoleAssembly
