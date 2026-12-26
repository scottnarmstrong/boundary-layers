/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Data.Comparison
public import BoundaryLayers.Statements.Cell.Correctors
import BoundaryLayers.Proofs.Cell.PeriodicParts.Main
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-! PROOF §7.5 and SZ17 L1590–1628. The matched flux can be differentiated
in the phase variables. The normal derivative of the source also enters the
normal block identity. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology RealInnerProductSpace
noncomputable section
namespace BoundaryLayers
namespace ForcedTrace
variable {d m : ℕ}
local notation "X" => Point d × ℝ
private def diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : X) (u : X → E) (x : X) : E := fderiv ℝ u x e
private def inward (d : ℕ) : Point d × ℝ := (0, 1)
private def lifted (n : Point d) (i : Fin d) : X := (project n (basis i), -n i)
private def horizontal (n : Point d) (i : Fin d) : X := (project n (basis i), 0)
private def evalAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : X) :
    (X →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E e
private theorem smooth_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X → E} {S : Set X} (hS : IsOpen S) (hu : ContDiffOn ℝ ∞ u S) (e : X) :
    ContDiffOn ℝ ∞ (diff e u) S := (evalAt e).contDiff.comp_contDiffOn (hu.fderiv_of_isOpen hS (by simp))
private theorem diff_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : X → E} {x : X} (hu : ContDiffAt ℝ ∞ u x) (e f : X) :
    diff e (diff f u) x = diff f (diff e u) x := by
  have hh := (hu.fderiv_right (by simp) : ContDiffAt ℝ ∞ (fderiv ℝ u) x)
  change fderiv ℝ (evalAt f ∘ fderiv ℝ u) x e =
    fderiv ℝ (evalAt e ∘ fderiv ℝ u) x f
  rw [fderiv_comp x (evalAt f).differentiableAt (hh.differentiableAt (by simp)),
    fderiv_comp x (evalAt e).differentiableAt (hh.differentiableAt (by simp))]
  have hf₁ := (evalAt (E := E) f).hasFDerivAt (x := fderiv ℝ u x) |>.fderiv
  have he₁ := (evalAt (E := E) e).hasFDerivAt (x := fderiv ℝ u x) |>.fderiv
  rw [hf₁, he₁]
  exact (hu.isSymmSndFDerivAt (by simp)).eq e f
private theorem diff_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X → E} (e : X) (h : ∀ t ≥ 0, Periodic (fun θ => u (θ, t))) (x : X) (hx : 0 ≤ x.2) (z : Fin d → ℤ) (hu : ContDiffAt ℝ ∞ u x)
    (ht : ContDiffAt ℝ ∞ u (x + (lattice z, 0))) : diff e u (x + (lattice z, 0)) = diff e u x := by
  let S := cylinder d
  let L := ContinuousLinearMap.snd ℝ (Point d) ℝ
  have hconv : Convex ℝ S := convex_halfSpace_ge
    (show IsLinearMap ℝ L from ⟨L.map_add, L.map_smul⟩) 0
  have hIn : (0, (1 : ℝ)) ∈ interior S := (interior_maximal
    (show {y : X | 0 < y.2} ⊆ S from fun y hy => show 0 ≤ y.2 from hy.le)
    (isOpen_lt continuous_const continuous_snd)) (by norm_num)
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_convex hconv ⟨_, hIn⟩
  have hEq : EqOn (fun y : X => u (y + (lattice z, 0))) u S := by
    intro y hy
    obtain ⟨θ, t⟩ := y
    change 0 ≤ t at hy
    simpa only [Prod.mk_add_mk, add_zero] using h t hy θ z
  have hd : DifferentiableAt ℝ (fun y : X => u (y + (lattice z, 0))) x :=
    (ht.differentiableAt (by simp)).comp x (differentiableAt_id.add_const (lattice z, 0))
  have hh := fderivWithin_congr' hEq hx (𝕜 := ℝ)
  rw [hd.fderivWithin (hS x hx), (hu.differentiableAt (by simp)).fderivWithin (hS x hx), fderiv_comp_add_right] at hh
  exact congrArg (fun L : X →L[ℝ] E => L e) hh
private theorem normal_mul {H : Tensor d m} {n : Point d} (a : Value m) (α : Fin m) : (normalBlock H n).mulVec (fun β => a β) α =
      ∑ i, ∑ j, ∑ β, n i * H i j α β * (n j * a β) := by
  simp only [normalBlock, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => by ring
private theorem normal_control (hN : CellNormalInverse.Stmt) {ℓ : ℝ} {A : Coeff d m} (hA : Elliptic ℓ A) {n : Point d} (hn : ‖n‖ = 1)
    (y : Point d) (a b : Value m) (h : ∀ α, (normalBlock (A y) n).mulVec (fun β => a β) α = b α) : ‖a‖ ≤ ℓ⁻¹ * ‖b‖ := by
  obtain ⟨hdet, hbound⟩ := hN d m ℓ (A y) hA.1 (fun _ ξ => (hA.2 y ξ).1) n hn
  have hm : (normalBlock (A y) n).mulVec (fun β => a β) = fun α => b α := funext h
  have he : vec (((normalBlock (A y) n)⁻¹).mulVec fun α => b α) = a := by
    rw [← hm, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    rfl
  simpa only [he] using hbound b
private theorem local_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X → E} (hu : SmoothNear (cylinder d) u) {x : X} (hx : x ∈ cylinder d) : ContDiffAt ℝ ∞ u x := by
  obtain ⟨S, ho, hS, h⟩ := hu
  exact h.contDiffAt (ho.mem_nhds (hS hx))
private theorem diff_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X → E} {x : X} (hu : ContDiffAt ℝ ∞ u x) (e : X) :
    ContDiffAt ℝ ∞ (diff e u) x := (evalAt e).contDiff.contDiffAt.comp x (hu.fderiv_right (by simp))
private theorem diff_smoothNear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : X → E} (hu : SmoothNear (cylinder d) u) (e : X) :
    SmoothNear (cylinder d) (diff e u) := by
  obtain ⟨S, ho, hS, h⟩ := hu
  exact ⟨S, ho, hS, smooth_diff ho h e⟩
private theorem contOn_meas {E : Type*} [NormedAddCommGroup E] {S : Set X} {f : X → E}
    {μ : Measure X} (h : ContinuousOn f S) (hS : MeasurableSet S) (hae : ∀ᵐ x ∂μ, x ∈ S) : AEStronglyMeasurable f μ := by
  simpa only [Measure.restrict_eq_self_of_ae_mem hae] using
    (h.aestronglyMeasurable (μ := μ) hS)
private theorem ae_cylinder (d : ℕ) : ∀ᵐ x ∂cylinderMeasure d, x ∈ cylinder d := by
  change ∀ᵐ x : Point d × ℝ ∂(torus d).prod (volume.restrict (Ioi 0)), 0 ≤ x.2
  rw [Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const measurable_snd)]
  exact ae_of_all _ fun _ =>
    (ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (0 : ℝ)))).mono
      fun _ ht => ht.le
private theorem smooth_jet_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X → E} {S : Set X} (ho : IsOpen S) (hs : ContDiffOn ℝ ∞ u S) (r : ℕ) :
    ContinuousOn (iteratedFDeriv ℝ r u) S := (hs.continuousOn_iteratedFDerivWithin (by simp) ho.uniqueDiffOn).congr
    (fun x hx => (iteratedFDerivWithin_of_isOpen r ho hx).symm)
private theorem diff_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : X → E} (hu : SmoothNear (cylinder d) u) (e : X) {r : ℕ}
    (h : MemLp (iteratedFDeriv ℝ (r + 1) u) 2 (cylinderMeasure d)) : MemLp (iteratedFDeriv ℝ r (diff e u)) 2 (cylinderMeasure d) := by
  obtain ⟨S, ho, hS, hs⟩ := hu
  have hc := smooth_jet_cont ho (smooth_diff ho hs e) r
  have hm := contOn_meas hc ho.measurableSet ((ae_cylinder d).mono fun _ hx => hS hx)
  refine (h.const_smul ‖e‖).mono hm ?_
  filter_upwards [ae_cylinder d] with x hx
  rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (norm_nonneg _), ← norm_iteratedFDeriv_fderiv]
  exact norm_iteratedFDeriv_clm_apply_const ((local_smooth ⟨S, ho, hS, hs⟩ hx).fderiv_right
    (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))) (by simp)
private theorem diff_linear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {u : X → E} {x : X} (hu : DifferentiableAt ℝ u x) (e : X) :
    diff e (L ∘ u) x = L (diff e u x) := by
  rw [diff, fderiv_comp x L.differentiableAt hu, L.fderiv]
  rfl
private theorem diff_sum {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : I → X → E} {x : X} (hu : ∀ i, DifferentiableAt ℝ (u i) x) (e : X) : diff e (fun y => ∑ i, u i y) x = ∑ i, diff e (u i) x := by
  unfold diff
  rw [fderiv_fun_sum (fun i _ => hu i)]
  simp only [sum_apply]
private theorem diff_mul {u v : X → ℝ} {x : X} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (e : X) :
    diff e (fun y => u y * v y) x = diff e u x * v x + u x * diff e v x := by
  unfold diff
  rw [fderiv_fun_mul hu hv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring
private theorem diff_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : X → E} {x : X} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (e : X) :
    diff e (fun y => u y - v y) x = diff e u x - diff e v x := by
  rw [diff, fderiv_fun_sub hu hv]
  rfl
private theorem diff_decompose {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (n : Point d) (i : Fin d) (u : X → E) (x : X) :
    diff (lifted n i) u x = diff (horizontal n i) u x - n i • diff (inward d) u x := by
  have h : lifted n i = horizontal n i - n i • inward d := by
    ext <;> simp [lifted, horizontal, inward]
  simp only [diff, h, map_sub, map_smul]
private theorem normal_direction (n : Point d) (hn : ‖n‖ = 1) : ∑ i, n i • lifted n i = -inward d := by
  have hb : ∑ i, n i • basis i = n := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, basis] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr n
  have hi (i : Fin d) : inner ℝ n (basis i) = n i := by simp [basis, EuclideanSpace.inner_single_right]
  have hsq : ∑ i, n i * n i = 1 := by simp only [← sq, ← EuclideanSpace.real_norm_sq_eq, hn, one_pow]
  apply Prod.ext
  · change (ContinuousLinearMap.fst ℝ (Point d) ℝ) (∑ i, n i • lifted n i) = _
    rw [map_sum]
    simp only [map_smul, ContinuousLinearMap.coe_fst', lifted, inward, Prod.neg_mk, neg_zero]
    change ∑ i, n i • project n (basis i) = 0
    simp only [project, hi, smul_sub, smul_smul, Finset.sum_sub_distrib, hb, ← Finset.sum_smul, hsq, one_smul, sub_self]
  · change (ContinuousLinearMap.snd ℝ (Point d) ℝ) (∑ i, n i • lifted n i) = _
    rw [map_sum]
    change ∑ i, n i * -n i = -1
    simp [mul_neg, Finset.sum_neg_distrib, hsq]
private theorem depth_as_gradient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (n : Point d) (hn : ‖n‖ = 1) (u : X → E) (x : X) :
    diff (inward d) u x = -∑ i, n i • liftDeriv n i u x := by
  have h := congrArg (fderiv ℝ u x) (normal_direction n hn)
  change (fderiv ℝ u x) (∑ i, n i • lifted n i) = _ at h
  simp only [map_sum, map_smul, map_neg] at h
  exact (neg_eq_iff_eq_neg.mp h.symm)
private def shifted (n : Point d) : X →L[ℝ] Point d := ContinuousLinearMap.fst ℝ (Point d) ℝ -
    (ContinuousLinearMap.snd ℝ (Point d) ℝ).smulRight n
private def coeff (A : Coeff d m) (n : Point d) (i j : Fin d) (α β : Fin m) (x : X) : ℝ := A (shifted n x) i j α β
private def valueCoord (α : Fin m) : Value m →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin m => ℝ) α
private theorem coeff_smooth {A : Coeff d m} (hA : SmoothCoefficients A) (n : Point d)
    (i j : Fin d) (α β : Fin m) : ContDiff ℝ ∞ (coeff A n i j α β) := (hA.2 i j α β).comp (shifted n).contDiff
private theorem flux_component {v : LiftFunction d m} {A : Coeff d m} (hA : SmoothCoefficients A)
    {x : X} (hv : ContDiffAt ℝ ∞ v x) (n : Point d) (i : Fin d) (α : Fin m) (e : X) : diff e (liftFlux A n v i) x α =
      ∑ j, ∑ β, (diff e (coeff A n i j α β) x * liftDeriv n j v x β + coeff A n i j α β x * diff e (liftDeriv n j v) x β) := by
  have hw (j : Fin d) (β : Fin m) :
      DifferentiableAt ℝ (valueCoord β ∘ liftDeriv n j v) x :=
    (valueCoord β).differentiableAt.comp x ((diff_at hv (lifted n j)).differentiableAt (by simp))
  have hc (j : Fin d) (β : Fin m) := ((coeff_smooth hA n i j α β).differentiable (by simp)) x
  have hm (j : Fin d) (β : Fin m) :
      DifferentiableAt ℝ (fun y => coeff A n i j α β y * liftDeriv n j v y β) x := (hc j β).mul (hw j β)
  have hs : DifferentiableAt ℝ (liftFlux A n v i) x := by
    apply (differentiableAt_piLp 2).2
    intro β
    change DifferentiableAt ℝ (fun y => ∑ j, ∑ γ, coeff A n i j β γ y *
      liftDeriv n j v y γ) x
    refine DifferentiableAt.fun_sum (u := Finset.univ) (fun j _ =>
      DifferentiableAt.fun_sum (u := Finset.univ) (fun γ _ => ?_))
    exact (((coeff_smooth hA n i j β γ).differentiable (by simp)) x).mul (hw j γ)
  change (valueCoord α) (diff e (liftFlux A n v i) x) = _
  rw [← diff_linear _ hs]
  change diff e (fun y => ∑ j, ∑ β, coeff A n i j α β y * liftDeriv n j v y β) x = _
  rw [diff_sum (fun j => DifferentiableAt.fun_sum fun β _ => hm j β)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [diff_sum (hm j)]
  refine Finset.sum_congr rfl fun β _ => ?_
  change diff e (fun y => coeff A n i j α β y * (valueCoord β ∘ liftDeriv n j v) y) x = _
  rw [diff_mul (hc j β) (hw j β), diff_linear (valueCoord β)
    (show DifferentiableAt ℝ (liftDeriv n j v) x from
      (diff_at hv (lifted n j)).differentiableAt (by simp))]
  rfl
private def Jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : X → E) : Prop :=
  SmoothNear (cylinder d) u ∧ (∀ t ≥ 0, Periodic (fun θ => u (θ, t))) ∧
  ∀ r, MemLp (iteratedFDeriv ℝ r u) 2 (cylinderMeasure d)
private theorem Jet.diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : X → E} (hu : Jet u) (e : X) : Jet (diff e u) := by
  refine ⟨diff_smoothNear hu.1 e, ?_, fun r => diff_jet hu.1 e (hu.2.2 (r + 1))⟩
  intro t ht θ z
  simpa only [Prod.mk_add_mk, add_zero] using
    diff_shift e hu.2.1 (θ, t) ht z (local_smooth hu.1 ht)
      (local_smooth hu.1 (by simp only [cylinder, mem_ofPred_eq, Prod.mk_add_mk, add_zero]; exact ht))
private theorem Jet.map {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {u : X → E} (hu : Jet u) : Jet (L ∘ u) := by
  obtain ⟨S, hS, hSub, hSmooth⟩ := hu.1
  have hc := L.contDiff.comp_contDiffOn hSmooth
  refine ⟨⟨S, hS, hSub, hc⟩, fun t ht θ z => congrArg L (hu.2.1 t ht θ z), fun r => ?_⟩
  have hMeas := smooth_jet_cont hS hc r
  refine ((hu.2.2 r).const_smul ‖L‖).mono
    (contOn_meas hMeas hS.measurableSet ((ae_cylinder d).mono fun _ hx => hSub hx)) ?_
  filter_upwards [ae_cylinder d] with x hx
  rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
  exact L.norm_iteratedFDeriv_comp_left (hSmooth.contDiffAt (hS.mem_nhds (hSub hx))) (by simp)
private theorem Jet.sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : X → E} (hu : Jet u) (hv : Jet v) : Jet (fun x => u x - v x) := by
  obtain ⟨U, hU, hUsub, hUs⟩ := hu.1
  obtain ⟨V, hV, hVsub, hVs⟩ := hv.1
  refine ⟨⟨U ∩ V, hU.inter hV, fun x hx => ⟨hUsub hx, hVsub hx⟩, (hUs.mono inter_subset_left).sub (hVs.mono inter_subset_right)⟩,
    fun t ht θ z => congrArg₂ (· - ·) (hu.2.1 t ht θ z) (hv.2.1 t ht θ z), fun r => ?_⟩
  have hm := (hu.2.2 r).sub (hv.2.2 r)
  rw [memLp_iff, eLpNorm_congr_ae (g := iteratedFDeriv ℝ r u - iteratedFDeriv ℝ r v) ?_]
  · exact hm
  · filter_upwards [ae_cylinder d] with x hx
    exact iteratedFDeriv_sub_apply ((hUs.contDiffAt (hU.mem_nhds (hUsub hx))).of_le (by simp))
      ((hVs.contDiffAt (hV.mem_nhds (hVsub hx))).of_le (by simp))
private theorem Jet.sum {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : I → X → E} (hf : ∀ i, Jet (f i)) : Jet (fun x => ∑ i, f i x) := by
  classical
  choose U ho hU hs using fun i => (hf i).1
  let S := ⋂ i, U i
  have hS : IsOpen S := isOpen_iInter_of_finite ho
  have hSub (x : X) (hx : x ∈ cylinder d) : x ∈ S := mem_iInter.mpr fun i => hU i hx
  refine ⟨⟨S, hS, hSub, ?_⟩, fun t ht θ z => Finset.sum_congr rfl
    (fun i _ => (hf i).2.1 t ht θ z), fun r => ?_⟩
  · apply ContDiffOn.sum
    intro i _
    exact (hs i).mono (iInter_subset _ i)
  · have hm : MemLp (fun x => ∑ i, iteratedFDeriv ℝ r (f i) x) 2 (cylinderMeasure d) := memLp_finsetSum (p := 2) (μ := cylinderMeasure d)
        (f := fun i : I => iteratedFDeriv ℝ r (f i)) Finset.univ (fun i _ => (hf i).2.2 r)
    have hEq : iteratedFDeriv ℝ r (fun x => ∑ i, f i x) =ᵐ[cylinderMeasure d]
        fun x => ∑ i, iteratedFDeriv ℝ r (f i) x := by
      filter_upwards [ae_cylinder d] with x hx
      exact iteratedFDeriv_fun_sum_apply (fun i _ =>
        (local_smooth (hf i).1 hx).of_le (by simp))
    rw [memLp_iff, eLpNorm_congr_ae hEq]
    exact hm
private theorem Jet.pack {I : Type*} [Fintype I] {f : I → X → ℝ} (hf : ∀ i, Jet (f i)) : Jet (fun x => vec (fun i => f i x)) := by
  classical
  let L (i : I) : ℝ →L[ℝ] Vec I := (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i 1)
  have h (x : X) : ∑ i, L i (f i x) = vec (fun i => f i x) := by
    simpa only [L, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, vec, WithLp.ofLp_toLp] using
      (EuclideanSpace.basisFun I ℝ).sum_repr (vec (fun i => f i x))
  rw [← funext h]
  exact Jet.sum fun i => Jet.map (L i) (hf i)
private theorem Jet.mul_left {a f : X → ℝ} (hf : Jet f) (ha : ContDiff ℝ ∞ a) (hp : ∀ t ≥ 0, Periodic (fun θ => a (θ, t)))
    (hb : ∀ r, ∃ K ≥ 0, ∀ x, ‖iteratedFDeriv ℝ r a x‖ ≤ K) : Jet (fun x => a x * f x) := by
  obtain ⟨S, hS, hsub, hs⟩ := hf.1
  have hprod := ha.contDiffOn.mul hs
  refine ⟨⟨S, hS, hsub, hprod⟩, fun t ht θ z => congrArg₂ (· * ·) (hp t ht θ z) (hf.2.1 t ht θ z), fun r => ?_⟩
  choose K hK hbound using hb
  let g := fun x : X => ∑ i ∈ Finset.range (r + 1), ((r.choose i : ℝ) * K i) * ‖iteratedFDeriv ℝ (r - i) f x‖
  have hg : MemLp g 2 (cylinderMeasure d) := memLp_finsetSum _ fun i _ => ((hf.2.2 (r - i)).norm.const_smul ((r.choose i : ℝ) * K i))
  have hc := smooth_jet_cont hS hprod r
  refine hg.mono (contOn_meas hc hS.measurableSet
    ((ae_cylinder d).mono fun _ hx => hsub hx)) ?_
  filter_upwards [ae_cylinder d] with x hx
  have hxS := hsub hx
  have hnon : 0 ≤ g x := Finset.sum_nonneg fun i _ => by have := hK i; positivity
  rw [Real.norm_of_nonneg hnon]
  have hle := norm_iteratedFDerivWithin_mul_le ha.contDiffOn hs hS.uniqueDiffOn hxS
    (by simp : r ≤ (∞ : ℕ∞ω))
  simp_rw [iteratedFDerivWithin_of_isOpen _ hS hxS] at hle
  exact hle.trans (Finset.sum_le_sum fun i _ => by gcongr; exact hbound i x)
private theorem coeff_periodic {A : Coeff d m} (hA : SmoothCoefficients A) (n : Point d) (i j : Fin d) (α β : Fin m) (t : ℝ) :
    Periodic (fun θ => coeff A n i j α β (θ, t)) := by
  intro θ z
  change A (θ + lattice z - t • n) i j α β = A (θ - t • n) i j α β
  rw [add_sub_right_comm, hA.1]
private theorem shifted_bound {A : Coeff d m} (hA : SmoothCoefficients A) {k : ℕ} {M : ℝ}
    (hM : CoefficientBound k M A) (n : Point d) (i j : Fin d) (α β : Fin m) :
    ∀ r ≤ k, ∀ x, ‖iteratedFDeriv ℝ r (coeff A n i j α β) x‖ ≤ M * ‖shifted n‖ ^ r := by
  intro r hr x
  let c := fun y => A y i j α β
  have hp (z : Fin d → ℤ) : (fun y => c (y + lattice z)) = c :=
    funext fun y => congrArg (fun H : Tensor d m => H i j α β) (hA.1 y z)
  obtain ⟨y, hy, z, he⟩ := TorusCellRepresentative.proof d (shifted n x)
  have hb : ‖iteratedFDeriv ℝ r c (shifted n x)‖ ≤ M := by
    rw [he, ← iteratedFDeriv_comp_add_right, hp]
    exact hM r hr y hy i j α β
  change ‖iteratedFDeriv ℝ r (c ∘ shifted n) x‖ ≤ _
  rw [(shifted n).iteratedFDeriv_comp_right (hA.2 i j α β) x (by simp)]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (by simpa using mul_le_mul_of_nonneg_right hb (pow_nonneg (norm_nonneg _) r))
private theorem coeff_diff_bounded {A : Coeff d m} (hA : SmoothCoefficients A)
    (n : Point d) (i j : Fin d) (α β : Fin m) (e : X) :
    ∀ r, ∃ K ≥ 0, ∀ x, ‖iteratedFDeriv ℝ r (diff e (coeff A n i j α β)) x‖ ≤ K := by
  intro r
  -- All derivatives of a smooth periodic entry are bounded on the closed cell.
  let c := fun y => A y i j α β
  have hc := (hA.2 i j α β).continuous_iteratedFDeriv (m := r + 1) (by simp)
  let B : Set (Point d) := (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)) ⁻¹'
    (univ.pi fun _ : Fin d => Icc (0 : ℝ) 1)
  have hcompact : IsCompact B := (PiLp.homeomorph 2 _).isCompact_preimage.mpr
    (isCompact_univ_pi fun _ => isCompact_Icc)
  obtain ⟨M, hM⟩ := hcompact.bddAbove_image hc.norm.continuousOn
  refine ⟨‖e‖ * (max 0 M * ‖shifted n‖ ^ (r + 1)), by positivity, fun x => ?_⟩
  obtain ⟨y, hy, z, he⟩ := TorusCellRepresentative.proof d (shifted n x)
  have hp : (fun y => c (y + lattice z)) = c :=
    funext fun y => congrArg (fun H : Tensor d m => H i j α β) (hA.1 y z)
  have hb : ‖iteratedFDeriv ℝ (r + 1) c (shifted n x)‖ ≤ max 0 M := by
    rw [he, ← iteratedFDeriv_comp_add_right, hp]
    have hyB : y ∈ B := mem_univ_pi.mpr (fun i => Ico_subset_Icc_self (hy i))
    exact (hM (mem_image_of_mem _ hyB)).trans (le_max_right _ _)
  refine (norm_iteratedFDeriv_clm_apply_const
    ((coeff_smooth hA n i j α β).contDiffAt.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω)))
    (by simp)).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  change ‖e‖ * ‖iteratedFDeriv ℝ (r + 1) (c ∘ shifted n) x‖ ≤ _
  rw [(shifted n).iteratedFDeriv_comp_right (hA.2 i j α β) x (by simp)]
  gcongr
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (by simpa using mul_le_mul_of_nonneg_right hb (pow_nonneg (norm_nonneg _) (r + 1)))
private theorem lift_gradient_jet {n : Point d} {v : LiftFunction d m} (h : LiftClass n v) (i : Fin d) : Jet (liftDeriv n i v) := by
  change Jet (diff (lifted n i) v)
  refine ⟨diff_smoothNear h.1 (lifted n i), fun t ht θ z => ?_, h.2.2 i⟩
  have hx : (θ, t) + (lattice z, 0) ∈ cylinder d := by
    simpa only [cylinder, mem_ofPred_eq, Prod.mk_add_mk, add_zero] using ht
  simpa only [Prod.mk_add_mk, add_zero] using
    diff_shift (lifted n i) h.2.1 (θ, t) ht z (local_smooth h.1 ht) (local_smooth h.1 hx)
private def faceMap (t : ℝ) (θ : Point d) : X := (θ, t)
private def phaseAxis (i : Fin d) : X := (basis i, 0)
private theorem face_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X → E} {θ : Point d} {t : ℝ} (hu : DifferentiableAt ℝ u (θ, t)) (j : Fin d) :
    derivCoord j (u ∘ faceMap t) θ = diff (phaseAxis j) u (θ, t) := by
  let L := ContinuousLinearMap.inl ℝ (Point d) ℝ
  have hh : HasFDerivAt (faceMap t) L θ := by
    change HasFDerivAt (fun y => (y, t)) L θ
    simpa only [L, ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add] using
      (L.hasFDerivAt.add_const (0, t) (x := θ))
  exact congrArg (fun T : Point d →L[ℝ] E => T (basis j))
    (hu.hasFDerivAt.comp θ hh).fderiv
private theorem flux_smoothAt {A : Coeff d m} (hA : SmoothCoefficients A) (n : Point d)
    {v : LiftFunction d m} {x : X} (hv : ContDiffAt ℝ ∞ v x) (i : Fin d) : ContDiffAt ℝ ∞ (liftFlux A n v i) x := by
  apply (contDiffAt_piLp 2).2
  intro α
  change ContDiffAt ℝ ∞ (fun x => ∑ j, ∑ β, coeff A n i j α β x * liftDeriv n j v x β) x
  apply ContDiffAt.sum
  intro j _
  apply ContDiffAt.sum
  intro β _
  exact ((coeff_smooth hA n i j α β).contDiffAt).mul
    ((valueCoord β).contDiff.contDiffAt.comp x (diff_at hv (lifted n j)))
private def commutator (A : Coeff d m) (n : Point d) (v : LiftFunction d m)
    (e : X) (i : Fin d) (x : X) : Value m := vec fun α => ∑ j, ∑ β, diff e (coeff A n i j α β) x * liftDeriv n j v x β

private theorem phase_problem {A : Coeff d m} (hA : SmoothCoefficients A) {n : Point d}
    {v : LiftFunction d m} {G : Fin d → LiftFunction d m} {bc} (h : LiftForced bc A n 0 G v) (j : Fin d) :
    LiftForced bc A n 0 (fun i x => diff (phaseAxis j) (G i) x - commutator A n v (phaseAxis j) i x) (diff (phaseAxis j) v) := by
  let e := phaseAxis j
  let u := diff e v
  let H := fun i x => diff e (G i) x - commutator A n v e i x
  let R := fun i x => liftFlux A n v i x - G i x
  have hv {x : X} (hx : x ∈ cylinder d) := local_smooth h.2.1.1 hx
  have hG (i : Fin d) : Jet (G i) := h.1 i
  have hR (i : Fin d) {x : X} (hx : x ∈ cylinder d) : ContDiffAt ℝ ∞ (R i) x := (flux_smoothAt hA n (hv hx) i).sub (local_smooth (hG i).1 hx)
  have hW := lift_gradient_jet h.2.1
  have hcomm (i : Fin d) : Jet (commutator A n v e i) := by
    refine Jet.pack fun α => Jet.sum fun l => Jet.sum fun β => ?_
    refine Jet.mul_left ((hW l).map (valueCoord β))
      ((evalAt e).contDiff.comp ((coeff_smooth hA n i l α β).fderiv_right (by simp))) ?_
      (coeff_diff_bounded hA n i l α β e)
    intro t ht θ z
    simpa only [Prod.mk_add_mk, add_zero] using
      diff_shift e (fun t _ => coeff_periodic hA n i l α β t) (θ, t) ht z
        (coeff_smooth hA n i l α β).contDiffAt (coeff_smooth hA n i l α β).contDiffAt
  have hEq (i : Fin d) {x : X} (hx : x ∈ cylinder d) :
      liftFlux A n u i x - H i x = diff e (R i) x := by
    rw [show diff e (R i) x = diff e (liftFlux A n v i) x - diff e (G i) x from
      diff_sub ((flux_smoothAt hA n (hv hx) i).differentiableAt (by simp))
        ((local_smooth (hG i).1 hx).differentiableAt (by simp)) e]
    ext α
    change (∑ l, ∑ β, coeff A n i l α β x * liftDeriv n l u x β) -
      (diff e (G i) x α - ∑ l, ∑ β, diff e (coeff A n i l α β) x * liftDeriv n l v x β) = _
    rw [PiLp.sub_apply, flux_component hA (hv hx)]
    simp_rw [Finset.sum_add_distrib, show ∀ l, liftDeriv n l u x = diff e (liftDeriv n l v) x
      from fun l => diff_comm (hv hx) (lifted n l) e]
    ring
  refine ⟨fun i => (Jet.diff (hG i) e).sub (hcomm i), ⟨diff_smoothNear h.2.1.1 e, fun t ht θ z => by
        simpa only [Prod.mk_add_mk, add_zero] using
          diff_shift e h.2.1.2.1 (θ, t) ht z (hv ht)
            (hv (by simp only [cylinder, mem_ofPred_eq, Prod.mk_add_mk, add_zero]; exact ht)), ?_⟩, ?_, ?_⟩
  · intro i r
    have he : liftDeriv n i u =ᶠ[𝓟 (cylinder d)] diff e (liftDeriv n i v) :=
      Filter.eventually_principal.mpr (fun x hx => diff_comm (hv hx) (lifted n i) e)
    have hm := ((hW i).diff e).2.2 r
    rw [memLp_iff, eLpNorm_congr_ae (g := iteratedFDeriv ℝ r (diff e (liftDeriv n i v))) ?_]
    · exact hm
    ·
      have hpos : ∀ᵐ x : X ∂cylinderMeasure d, 0 < x.2 := by
        rw [cylinderMeasure, Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)]
        exact ae_of_all _ fun _ => ae_restrict_mem measurableSet_Ioi
      filter_upwards [hpos] with x hx
      have he' : liftDeriv n i u =ᶠ[𝓝 x] diff e (liftDeriv n i v) := by
        filter_upwards [continuous_const.continuousAt.eventually_lt continuous_snd.continuousAt hx] with y hy
        exact he (show y ∈ cylinder d from hy.le)
      exact (he'.iteratedFDeriv ℝ r).eq_of_nhds
  · intro θ t ht
    let x : X := (θ, t)
    have hdepth : ∀ᶠ y : X in 𝓝 x, 0 < y.2 := continuous_const.continuousAt.eventually_lt continuous_snd.continuousAt ht
    have heq (i : Fin d) : (fun y => liftFlux A n u i y - H i y) =ᶠ[𝓝 x] diff e (R i) := hdepth.mono fun y hy => hEq i hy.le
    have he0 : (fun y => ∑ i, diff (lifted n i) (R i) y) =ᶠ[𝓝 x] fun _ => 0 := hdepth.mono fun y hy => h.2.2.1 y.1 y.2 hy
    have hdouble (i : Fin d) := (diff_at (hR i (show x ∈ cylinder d from ht.le))
      (lifted n i)).differentiableAt (by simp)
    change (∑ i, diff (lifted n i) (fun y => liftFlux A n u i y - H i y) x) = 0
    calc
      _ = ∑ i, diff (lifted n i) (diff e (R i)) x := Finset.sum_congr rfl fun i _ => congrArg (fun L : X →L[ℝ] Value m => L (lifted n i))
          (heq i).fderiv_eq
      _ = diff e (fun y => ∑ i, diff (lifted n i) (R i) y) x := by
        rw [diff_sum hdouble]
        exact Finset.sum_congr rfl fun i _ =>
          diff_comm (hR i (show x ∈ cylinder d from ht.le)) (lifted n i) e
      _ = 0 := by rw [diff, he0.fderiv_eq]; simp
  · have hslice : TorusSmooth (v ∘ faceMap 0) := by
      constructor
      · rw [contDiff_iff_contDiffAt]
        intro θ
        exact (hv (show (θ, 0) ∈ cylinder d by change (0 : ℝ) ≤ 0; exact le_rfl)).comp θ
          (contDiff_id.prodMk contDiff_const).contDiffAt
      · exact h.2.1.2.1 0 le_rfl
    have htrace : (fun θ => u (θ, 0)) = derivCoord j (v ∘ faceMap 0) :=
      funext fun θ => (face_deriv ((hv (show (θ, 0) ∈ cylinder d by change (0 : ℝ) ≤ 0; exact le_rfl)).differentiableAt
        (by simp)) j).symm
    cases bc with
    | dirichlet =>
      intro θ
      have hz := congrFun htrace θ
      rw [show v ∘ faceMap 0 = 0 from funext h.2.2.2] at hz
      simpa [derivCoord] using hz
    | conormal =>
      obtain ⟨hi, hm⟩ := TorusAverageDeriv.proof d (v ∘ faceMap 0) hslice j
      refine ⟨htrace.symm ▸ hi, htrace.symm ▸ hm, fun θ => ?_⟩
      have hrs (i : Fin d) : DifferentiableAt ℝ (R i ∘ faceMap 0) θ :=
        (hR i (show (θ, 0) ∈ cylinder d by change (0 : ℝ) ≤ 0; exact le_rfl)).differentiableAt (by simp) |>.comp θ
          (differentiableAt_id.prodMk (differentiableAt_const _))
      have hface : (fun θ => ∑ i, n i • (R i ∘ faceMap 0) θ) = 0 :=
        funext h.2.2.2.2.2
      have hd : derivCoord j (fun θ => ∑ i, n i • (R i ∘ faceMap 0) θ) θ = 0 := by
        rw [hface]
        simp [derivCoord]
      unfold derivCoord at hd
      rw [fderiv_fun_sum (A := fun i θ => n i • (R i ∘ faceMap 0) θ)
        (fun i _ => (hrs i).fun_const_smul (n i)), sum_apply] at hd
      simp_rw [fderiv_fun_const_smul (hrs _), smul_apply] at hd
      change (∑ i, n i • (liftFlux A n u i (θ, 0) - H i (θ, 0))) = 0
      have hx : (θ, 0) ∈ cylinder d := by change (0 : ℝ) ≤ 0; exact le_rfl
      refine (Finset.sum_congr rfl (fun i _ => congrArg (n i • ·) ?_)).trans hd
      rw [hEq i hx]
      exact (face_deriv ((hR i hx).differentiableAt (by simp)) j).symm
private theorem bound_of_eLpNorm {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E] {μ : Measure Y} {f : Y → E} {B : ℝ} (hB : 0 ≤ B)
    (h : eLpNorm f 2 μ ≤ ENNReal.ofReal B) : LpBound 2 μ f B := by
  have he : exponent 2 = 2 := by norm_num [exponent]
  rw [LpBound, normLp, he, memLp_iff, ← toReal_eLpNorm]
  exact ⟨h.trans_lt ENNReal.ofReal_lt_top, (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hB)⟩
private theorem eLpNorm_of_bound {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
    {μ : Measure Y} {f : Y → E} {B : ℝ} (h : LpBound 2 μ f B) : eLpNorm f 2 μ ≤ ENNReal.ofReal B := by
  have he : exponent 2 = 2 := by norm_num [exponent]
  have hm : MemLp f 2 μ := he ▸ h.1
  rw [← ofReal_lpNorm hm]
  exact ENNReal.ofReal_le_ofReal (by simpa only [normLp, he] using h.2)
private theorem bound_dom {Y E F : Type*} [MeasurableSpace Y] [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure Y} {f : Y → E} {g : Y → F} {B C : ℝ} (hf : AEStronglyMeasurable f μ) (hg : LpBound 2 μ g B) (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ C * ‖g x‖) : LpBound 2 μ f (C * B) := by
  have hB := (ENNReal.toReal_nonneg : 0 ≤ normLp 2 μ g).trans hg.2
  apply bound_of_eLpNorm (mul_nonneg hC hB)
  calc
    _ ≤ eLpNorm (C • g) 2 μ := eLpNorm_mono_ae hf
      (h.mono fun x hx => by simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC] using hx)
    _ ≤ _ := by
      rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hC, ENNReal.ofReal_mul hC]
      exact mul_le_mul_right (eLpNorm_of_bound hg) _
private theorem bound_sub {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E] {μ : Measure Y} {f g : Y → E} {B C : ℝ}
    (hf : LpBound 2 μ f B) (hg : LpBound 2 μ g C) : LpBound 2 μ (fun x => f x - g x) (B + C) := by
  refine ⟨hf.1.sub hg.1, ?_⟩
  have he : exponent 2 = 2 := by norm_num [exponent]
  exact (lpNorm_sub_le hf.1 (by rw [he]; norm_num)).trans (add_le_add hf.2 hg.2)
private theorem bound_sum {I Y E : Type*} [Fintype I] [MeasurableSpace Y] [NormedAddCommGroup E] {μ : Measure Y} {f : I → Y → E} {B : I → ℝ}
    (h : ∀ i, LpBound 2 μ (f i) (B i)) : LpBound 2 μ (fun x => ∑ i, f i x) (∑ i, B i) := by
  classical
  have hf : (fun x => ∑ i, f i x) = ∑ i, f i := by funext x; simp only [Finset.sum_apply]
  refine ⟨memLp_finsetSum Finset.univ fun i _ => (h i).1, ?_⟩
  rw [hf]
  have he : exponent 2 = 2 := by norm_num [exponent]
  exact (lpNorm_sum_le (fun i _ => (h i).1) (by rw [he]; norm_num)).trans
    (Finset.sum_le_sum fun i _ => (h i).2)
private theorem bound_norm {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
    {μ : Measure Y} {f : Y → E} {B : ℝ} (h : LpBound 2 μ f B) : LpBound 2 μ (fun x => ‖f x‖) B := by
  refine ⟨h.1.norm, ?_⟩
  simpa only [normLp, lpNorm, eLpNorm_norm _ h.1.aestronglyMeasurable] using h.2
private theorem lp_local_meas {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E} {μ : Measure X} (hμ : ∀ᵐ x ∂μ, x ∈ cylinder d)
    (hf : SmoothNear (cylinder d) f) : AEStronglyMeasurable f μ := by
  obtain ⟨U, hU, hSub, hs⟩ := hf
  exact contOn_meas hs.continuousOn hU.measurableSet (hμ.mono fun _ hx => hSub hx)
private theorem weight_cylinder (d : ℕ) (s : ℝ) :
    ∀ᵐ x ∂liftPowerMeasure d (s - 1), x ∈ cylinder d := (withDensity_absolutelyContinuous _ _).ae_le (ae_cylinder d)
private theorem coeff_one_bound {A : Coeff d m} (hA : SmoothCoefficients A)
    {M : ℝ} (hM : CoefficientBound 1 M A) (n : Point d) (i l : Fin d) (α β : Fin m) {x e : X} (he : ‖shifted n e‖ ≤ 1) :
    ‖diff e (coeff A n i l α β) x‖ ≤ max 0 M := by
  let c := fun y => A y i l α β
  obtain ⟨y, hy, z, hxy⟩ := TorusCellRepresentative.proof d (shifted n x)
  have hp : (fun y => c (y + lattice z)) = c :=
    funext fun y => congrArg (fun H : Tensor d m => H i l α β) (hA.1 y z)
  have hb : ‖fderiv ℝ c (shifted n x)‖ ≤ M := by
    rw [← norm_iteratedFDeriv_one, hxy, ← iteratedFDeriv_comp_add_right, hp]
    exact hM 1 le_rfl y hy i l α β
  change ‖fderiv ℝ (c ∘ shifted n) x e‖ ≤ _
  rw [fderiv_comp x ((hA.2 i l α β).differentiable (by simp) _)
    (shifted n).differentiableAt, (shifted n).fderiv, ContinuousLinearMap.comp_apply]
  exact ((fderiv ℝ c (shifted n x)).le_opNorm (shifted n e)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) he).trans (hb.trans (le_max_right _ _)))
private theorem norm_vec_le_sum {I : Type*} [Fintype I] (v : Vec I) : ‖v‖ ≤ ∑ i, ‖v i‖ := by
  classical
  calc
    _ = ‖∑ i, v i • EuclideanSpace.single i (1 : ℝ)‖ := by
      congr 1
      simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        ((EuclideanSpace.basisFun I ℝ).sum_repr v).symm
    _ ≤ _ := (norm_sum_le _ _).trans_eq (by simp [norm_smul, PiLp.norm_single, EuclideanSpace.single])
private theorem norm_sum_const {E : Type*} [NormedAddCommGroup E] {k : ℕ} {f : Fin k → E} {K : ℝ} (h : ∀ i, ‖f i‖ ≤ K) :
    ‖∑ i, f i‖ ≤ k * K := by
  classical
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans_eq (by simp))
private theorem commutator_bound {A : Coeff d m} (hA : SmoothCoefficients A)
    {M : ℝ} (hM : CoefficientBound 1 M A) {n : Point d} {v : LiftFunction d m} (k : Fin d) (x : X) :
    ‖liftStack (commutator A n v (phaseAxis k)) x‖ ≤ (((d : ℝ) * m) ^ 2 * max 0 M) * ‖liftStack (fun i => liftDeriv n i v) x‖ := by
  have he : ‖shifted n (phaseAxis k)‖ ≤ 1 := by
    change ‖basis k - (0 : ℝ) • n‖ ≤ 1
    simp [basis, EuclideanSpace.single, PiLp.norm_single]
  let W := liftStack (fun i => liftDeriv n i v) x
  have hentry (i : Fin d) (α : Fin m) :
      ‖commutator A n v (phaseAxis k) i x α‖ ≤ (d : ℝ) * (m * (max 0 M * ‖W‖)) := by
    change ‖∑ j, ∑ β, diff (phaseAxis k) (coeff A n i j α β) x * liftDeriv n j v x β‖ ≤ _
    refine norm_sum_const fun j => norm_sum_const fun β => ?_
    rw [norm_mul]
    exact mul_le_mul (coeff_one_bound hA hM n i j α β he)
      (PiLp.norm_apply_le W (j, β)) (norm_nonneg _) (le_max_left _ _)
  refine (norm_vec_le_sum _).trans ((Finset.sum_le_sum fun p _ => hentry p.1 p.2).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  dsimp [W]
  ring
private theorem direction_pair (n : Point d) (j : Fin d) : shifted n (lifted n j) = basis j := by
  change project n (basis j) - (-n j) • n = _
  simp [project, basis, EuclideanSpace.inner_single_right]
private theorem diff_horizontal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (n : Point d) (j : Fin d) (f : X → E) (x : X) :
    diff (horizontal n j) f x = ∑ k, project n (basis j) k • diff (phaseAxis k) f x := by
  have hr : ∑ k, project n (basis j) k • phaseAxis k = horizontal n j := by
    apply Prod.ext
    · change (ContinuousLinearMap.fst ℝ (Point d) ℝ) (∑ k, project n (basis j) k • phaseAxis k) = _
      rw [map_sum]
      simp only [map_smul, ContinuousLinearMap.coe_fst', phaseAxis, horizontal]
      change ∑ k, project n (basis j) k • basis k = project n (basis j)
      simpa only [basis, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (project n (basis j))
    · change (ContinuousLinearMap.snd ℝ (Point d) ℝ) (∑ k, project n (basis j) k • phaseAxis k) = _
      rw [map_sum]
      change (∑ k, project n (basis j) k * (0 : ℝ)) = 0
      simp
  simp only [diff, ← hr, map_sum, map_smul]
private theorem projected_coord_le {n : Point d} (hn : ‖n‖ = 1) (j k : Fin d) : ‖project n (basis j) k‖ ≤ 2 := by
  rw [project, PiLp.sub_apply, PiLp.smul_apply, Real.norm_eq_abs]
  have hi : inner ℝ n (basis j) = n j := by simp [basis, EuclideanSpace.inner_single_right]
  have hcoord (i : Fin d) : |n i| ≤ 1 := (PiLp.norm_apply_le n i).trans_eq hn
  have hbase : |basis j k| ≤ 1 := by exact (PiLp.norm_apply_le (basis j) k).trans (by
      simp [basis, EuclideanSpace.single, PiLp.norm_single])
  rw [hi, smul_eq_mul]
  exact (abs_sub _ _).trans <| by
    rw [abs_mul]
    linarith [mul_le_mul (hcoord j) (hcoord k) (abs_nonneg _) zero_le_one]

private theorem normal_identity {A : Coeff d m} (hA : SmoothCoefficients A)
    {n : Point d} {v : LiftFunction d m} {G : Fin d → LiftFunction d m}
    {x : X} (hv : ContDiffAt ℝ ∞ v x) (hG : ∀ i, ContDiffAt ℝ ∞ (G i) x)
    (h : ∑ i, diff (lifted n i) (fun y => liftFlux A n v i y - G i y) x = 0) :
    let b := diff (inward d) (diff (inward d) v) x
    let W := fun i => liftDeriv n i v
    let p := fun i => diff (horizontal n i) (diff (inward d) v) x
    ∀ α, (normalBlock (A (shifted n x)) n).mulVec (fun β => b β) α =
      ∑ i, (diff (lifted n i) (G i) x α - ∑ j, ∑ β, (diff (lifted n i) (coeff A n i j α β) x * W j x β +
          coeff A n i j α β x * (diff (horizontal n i) (W j) x β - n i * p j β))) := by
  dsimp only
  have hW (i : Fin d) : ContDiffAt ℝ ∞ (liftDeriv n i v) x := diff_at hv (lifted n i)
  have ht (j : Fin d) :
      diff (inward d) (liftDeriv n j v) x =
        diff (horizontal n j) (diff (inward d) v) x -
          n j • diff (inward d) (diff (inward d) v) x := (diff_comm hv (inward d) (lifted n j)).trans (diff_decompose n j _ _)
  intro α
  have hh := congrArg (valueCoord α) h
  simp only [map_sum, map_zero] at hh
  change (∑ i, diff (lifted n i) (fun y => liftFlux A n v i y - G i y) x α) = 0 at hh
  simp_rw [diff_sub ((flux_smoothAt hA n hv _).differentiableAt (by simp))
    ((hG _).differentiableAt (by simp)), PiLp.sub_apply, flux_component hA hv,
    diff_decompose n _ (liftDeriv n _ v) x, ht, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hh
  rw [normal_mul]
  have he : (∑ i, ((∑ j, ∑ β, (diff (lifted n i) (coeff A n i j α β) x * liftDeriv n j v x β +
        coeff A n i j α β x *
          (diff (horizontal n i) (liftDeriv n j v) x β - n i *
            diff (horizontal n j) (diff (inward d) v) x β))) -
      diff (lifted n i) (G i) x α)) +
      (∑ i, ∑ j, ∑ β, n i * A (shifted n x) i j α β *
        (n j * diff (inward d) (diff (inward d) v) x β)) = 0 := by
    convert hh using 1
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sub_add_eq_add_sub, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [coeff, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  simp only [Finset.sum_sub_distrib] at he ⊢
  linarith
private theorem mixed_eq (n : Point d) (hn : ‖n‖ = 1) {v : LiftFunction d m} {x : X} (hv : ContDiffAt ℝ ∞ v x) (j : Fin d) :
    diff (horizontal n j) (diff (inward d) v) x = -∑ i, n i • diff (horizontal n j) (liftDeriv n i v) x := by
  rw [show diff (inward d) v = fun y => -∑ i, n i • liftDeriv n i v y from
    funext (depth_as_gradient n hn v)]
  have hder (i : Fin d) : DifferentiableAt ℝ (liftDeriv n i v) x := (diff_at hv (lifted n i)).differentiableAt (by simp)
  unfold diff
  rw [fderiv_fun_neg]
  rw [fderiv_fun_sum (A := fun i y => n i • liftDeriv n i v y)
    (fun i _ => (hder i).fun_const_smul _)]
  simp only [neg_apply, sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_fun_const_smul (hder i), smul_apply]
private def unitStrip (d : ℕ) : Measure (Point d × ℝ) := (torus d).prod (volume.restrict (Ioc 0 1))
private theorem unitStrip_le_weight (d : ℕ) {s : ℝ} (hs : s < 1) : unitStrip d ≤ liftPowerMeasure d (s - 1) := by
  let : IsFiniteMeasure (torus d) := ⟨((TorusQuotientMeasure.proof d).2).trans_lt ENNReal.one_lt_top⟩
  let S : Set (Point d × ℝ) := univ ×ˢ Iic 1
  have hS : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Iic
  have he : unitStrip d = (cylinderMeasure d).restrict S := by
    rw [unitStrip, cylinderMeasure, ← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_restrict measurableSet_Iic]
    rw [show Iic (1 : ℝ) ∩ Ioi 0 = Ioc 0 1 by ext t; exact and_comm]
  have hpos : ∀ᵐ x : Point d × ℝ ∂(cylinderMeasure d).restrict S, x.2 ∈ Ioc (0 : ℝ) 1 := by
    rw [← he, unitStrip]
    exact (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioc)).2
      (ae_of_all _ fun _ => ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc)
  have hle : (fun _ : Point d × ℝ => (1 : ℝ≥0∞)) ≤ᵐ[(cylinderMeasure d).restrict S]
      fun x => ENNReal.ofReal (x.2 ^ (s - 1)) := hpos.mono fun x hx => by
      change (1 : ℝ≥0∞) ≤ ENNReal.ofReal (x.2 ^ (s - 1))
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx.1 hx.2 (by linarith))
  have hb : ((cylinderMeasure d).restrict S).withDensity 1 ≤
      ((cylinderMeasure d).restrict S).withDensity (fun x => ENNReal.ofReal (x.2 ^ (s - 1))) := withDensity_mono hle
  rw [withDensity_one, ← restrict_withDensity hS] at hb
  exact he.le.trans (hb.trans Measure.restrict_le_self)
private theorem strip_bound {E : Type*} [NormedAddCommGroup E] {s B : ℝ} (hs : s < 1)
    {f : X → E} (h : LpBound 2 (liftPowerMeasure d (s - 1)) f B) :
    LpBound 2 (unitStrip d) f B := bound_of_eLpNorm ((ENNReal.toReal_nonneg : 0 ≤ normLp 2 _ _).trans h.2)
    ((eLpNorm_mono_measure f (unitStrip_le_weight d hs)).trans (eLpNorm_of_bound h))

private theorem unit_trace_pointwise {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : X → E} (hf : SmoothNear (cylinder d) f) (θ : Point d) : ‖f (θ, 0)‖ ^ 2 ≤ ∫ t in Ioc (0 : ℝ) 1,
      2 * ‖f (θ, t)‖ ^ 2 + ‖diff (inward d) f (θ, t)‖ ^ 2 := by
  let F := fun t : ℝ => f (θ, t)
  let W := fun t : ℝ => diff (inward d) f (θ, t)
  let g := fun t : ℝ => ‖F t‖ ^ 2 - (1 - t) * (2 * inner ℝ (F t) (W t))
  have hD (t : ℝ) (ht : 0 ≤ t) : HasDerivAt F (W t) t := by
    let L := ContinuousLinearMap.inr ℝ (Point d) ℝ
    have hL : HasDerivAt (fun t => (θ, t)) (inward d) t := by simpa only [L, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add,
        inward] using (L.hasFDerivAt.const_add (θ, 0) (x := t)).hasDerivAt
    exact ((local_smooth hf ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hL
  have hF : ContinuousOn F (Icc 0 1) := fun t ht => (hD t ht.1).continuousAt.continuousWithinAt
  have hW : ContinuousOn W (Icc 0 1) := fun t ht => ((local_smooth (diff_smoothNear hf (inward d)) ht.1).continuousAt.comp
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  have hcont : ContinuousOn g (Icc 0 1) := by
    dsimp [g]
    fun_prop
  have hder t (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun t => (t - 1) * ‖F t‖ ^ 2) (g t) t := by
    have h₀ : 0 ≤ t := (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1) ▸ ht).1
    convert (((hasDerivAt_id t).sub_const 1).fun_mul (hD t h₀).norm_sq) using 1
    · rfl
    · change ‖F t‖ ^ 2 - (1 - t) * (2 * inner ℝ (F t) (W t)) =
        1 * ‖F t‖ ^ 2 + (t - 1) * (2 * inner ℝ (F t) (W t))
      ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    (hcont.intervalIntegrable_of_Icc (by norm_num : (0 : ℝ) ≤ 1))
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hi
  rw [show ‖f (θ, 0)‖ ^ 2 = ∫ t in Ioc (0 : ℝ) 1, g t by simpa [F] using hi.symm]
  refine setIntegral_mono_on (hcont.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self)
    (((hF.norm.pow 2).const_mul 2).add (hW.norm.pow 2) |>.integrableOn_compact isCompact_Icc
      |>.mono_set Ioc_subset_Icc_self) measurableSet_Ioc ?_
  intro t ht
  have hab : |inner ℝ (F t) (W t)| ≤ ‖F t‖ * ‖W t‖ := abs_real_inner_le_norm _ _
  have hmul := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hab) (show 0 ≤ 2 * (1 - t) by
    linarith [ht.2])
  have hprod := mul_nonneg ht.1.le (mul_nonneg (norm_nonneg (F t)) (norm_nonneg (W t)))
  dsimp only [g]
  nlinarith [sq_nonneg (‖F t‖ - ‖W t‖)]
private def gradientJet (n : Point d) (v : LiftFunction d m) (j : Option (Fin d)) :
    X → Vec (Fin d × Fin m) := liftStack fun i => j.elim (liftDeriv n i v) (fun k => diff (phaseAxis k) (liftDeriv n i v))
private def envelope (n : Point d) (v : LiftFunction d m) (G : Fin d → LiftFunction d m) (x : X) :
    ℝ := (∑ j : Option (Fin d), ‖gradientJet n v j x‖) +
    ∑ j : Option (Fin d), ‖liftStack (fun i => liftDerivs [j] (G i)) x‖
private def rhsCost (d m : ℕ) (M : ℝ) : ℝ := (d : ℝ) * (2 * d + 1 + d * m * max 0 M * (1 + 2 * d + 2 * (d : ℝ)^2))
private def normalCost (d m : ℕ) (ℓ M : ℝ) : ℝ := (d : ℝ) * m * (2 * (d : ℝ)^2 + max 0 ℓ⁻¹ * m * rhsCost d m M)
private def normalRhs (A : Coeff d m) (n : Point d) (v : LiftFunction d m)
    (G : Fin d → LiftFunction d m) (p : Fin d → Value m) (x : X) : Value m := vec fun α => ∑ i, (diff (lifted n i) (G i) x α - ∑ j, ∑ β,
    (diff (lifted n i) (coeff A n i j α β) x * liftDeriv n j v x β +
      coeff A n i j α β x * (diff (horizontal n i) (liftDeriv n j v) x β - n i * p j β)))
private theorem horizontal_norm_bound {n : Point d} (hn : ‖n‖ = 1) {x : X}
    {U : ℝ} {f : LiftFunction d m} (hf : ∀ k, ‖diff (phaseAxis k) f x‖ ≤ U) (i : Fin d) :
    ‖diff (horizontal n i) f x‖ ≤ (2 * (d : ℝ)) * U := by
  rw [diff_horizontal]
  refine (norm_sum_const (K := 2 * U) (fun k => ?_)).trans_eq (by ring)
  rw [norm_smul]
  exact mul_le_mul (projected_coord_le hn i k) (hf k) (norm_nonneg _) (by norm_num)
private theorem envelope_bounds {n : Point d} (hn : ‖n‖ = 1) {v : LiftFunction d m}
    (G : Fin d → LiftFunction d m) {x : X} (hv : ContDiffAt ℝ ∞ v x) :
    let U := envelope n v G x
    (∀ i, ‖liftDeriv n i v x‖ ≤ U) ∧
    (∀ i j, ‖diff (horizontal n i) (liftDeriv n j v) x‖ ≤ 2 * (d : ℝ) * U) ∧
    (∀ i, ‖diff (horizontal n i) (diff (inward d) v) x‖ ≤ 2 * (d : ℝ)^2 * U) ∧
    ∀ i, ‖diff (lifted n i) (G i) x‖ ≤ (2 * (d : ℝ) + 1) * U := by
  let U := envelope n v G x
  let D : ℝ := d
  have hphase (j : Option (Fin d)) : ‖gradientJet n v j x‖ ≤ U :=
    (Finset.single_le_sum (fun i _ => norm_nonneg (gradientJet n v i x)) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  have hsource (j : Option (Fin d)) : ‖liftStack (fun i => liftDerivs [j] (G i)) x‖ ≤ U :=
    (Finset.single_le_sum (fun i _ => norm_nonneg (liftStack (fun k => liftDerivs [i] (G k)) x))
      (Finset.mem_univ j)).trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  have hrow {F : Fin d → LiftFunction d m} (i : Fin d) : ‖F i x‖ ≤ ‖liftStack F x‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    exact Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun β _ => sq_nonneg (F j x β))
      (Finset.mem_univ i)
  have hw (i : Fin d) : ‖liftDeriv n i v x‖ ≤ U := (hrow (F := fun j => liftDeriv n j v) i).trans (hphase none)
  have hhW (i j : Fin d) : ‖diff (horizontal n i) (liftDeriv n j v) x‖ ≤ 2 * D * U := horizontal_norm_bound hn (fun k => (hrow
      (F := fun l => diff (phaseAxis k) (liftDeriv n l v)) j).trans (hphase (some k))) i
  have hncoord (i : Fin d) : ‖n i‖ ≤ 1 := (PiLp.norm_apply_le n i).trans_eq hn
  have hp (i : Fin d) : ‖diff (horizontal n i) (diff (inward d) v) x‖ ≤ (2 * D ^ 2) * U := by
    rw [mixed_eq n hn hv i, norm_neg]
    refine (norm_sum_const (K := 2 * D * U) (fun j => ?_)).trans_eq (by simp [D]; ring)
    rw [norm_smul]
    exact (mul_le_mul (hncoord j) (hhW i j) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hdG (i : Fin d) : ‖diff (lifted n i) (G i) x‖ ≤ (2 * D + 1) * U := by
    rw [diff_decompose]
    refine (norm_sub_le _ _).trans ?_
    have h₁ := horizontal_norm_bound hn (fun k => (hrow
      (F := fun l => liftDerivs [some k] (G l)) i).trans (hsource (some k))) i
    have h₂ : ‖n i • diff (inward d) (G i) x‖ ≤ U := by
      rw [norm_smul]
      exact (mul_le_mul (hncoord i) ((hrow (F := fun l => liftDerivs [none] (G l)) i).trans (hsource none)) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    change ‖diff (horizontal n i) (G i) x‖ ≤ 2 * D * U at h₁
    exact (add_le_add h₁ h₂).trans_eq (by ring)
  exact ⟨hw, hhW, hp, hdG⟩
private theorem rhs_bound {A : Coeff d m} {M U : ℝ} {n : Point d} {v : LiftFunction d m}
    {G : Fin d → LiftFunction d m} {x : X} (hn : ‖n‖ = 1) (p : Fin d → Value m) (hw : ∀ i, ‖liftDeriv n i v x‖ ≤ U)
    (hhW : ∀ i j, ‖diff (horizontal n i) (liftDeriv n j v) x‖ ≤ 2 * (d : ℝ) * U) (hp : ∀ i, ‖p i‖ ≤ 2 * (d : ℝ)^2 * U)
    (hdG : ∀ i, ‖diff (lifted n i) (G i) x‖ ≤ (2 * (d : ℝ) + 1) * U) (hc : ∀ i j α β, ‖coeff A n i j α β x‖ ≤ max 0 M)
    (hdc : ∀ i j α β, ‖diff (lifted n i) (coeff A n i j α β) x‖ ≤ max 0 M) : ‖normalRhs A n v G p x‖ ≤ m * rhsCost d m M * U := by
  let W := fun i => liftDeriv n i v
  let D : ℝ := d
  let J : ℝ := m
  let K := max 0 M
  have hK : 0 ≤ K := le_max_left _ _
  have hncoord (i : Fin d) : ‖n i‖ ≤ 1 := (PiLp.norm_apply_le n i).trans_eq hn
  let N := rhsCost d m M
  let b := normalRhs A n v G p x
  let R := fun i j α β =>
    diff (lifted n i) (coeff A n i j α β) x * W j x β +
      coeff A n i j α β x * (diff (horizontal n i) (W j) x β - n i * p j β)
  have hR (i j α β) : ‖R i j α β‖ ≤ K * (1 + 2 * D + 2 * D ^ 2) * U := by
    apply (norm_add_le _ _).trans
    simp only [norm_mul]
    have hp' := mul_le_mul (hncoord i) ((PiLp.norm_apply_le _ β).trans (hp j)) (norm_nonneg _) zero_le_one
    have hsub : ‖diff (horizontal n i) (W j) x β - n i * p j β‖ ≤
        2 * D * U + 1 * (2 * D ^ 2 * U) := by
      refine (norm_sub_le _ _).trans (add_le_add ((PiLp.norm_apply_le _ β).trans (hhW i j)) ?_)
      rw [norm_mul]
      exact hp'
    have h₁ := mul_le_mul (hdc i j α β) ((PiLp.norm_apply_le _ β).trans (hw j)) (norm_nonneg _) hK
    have h₂ := mul_le_mul (hc i j α β) hsub (norm_nonneg _) hK
    exact (add_le_add h₁ h₂).trans_eq (by ring)
  have hb (α) : ‖b α‖ ≤ N * U := by
    change ‖∑ i, (diff (lifted n i) (G i) x α - ∑ j, ∑ β, R i j α β)‖ ≤ _
    have hs i : ‖∑ j, ∑ β, R i j α β‖ ≤ D * (J * (K * (1 + 2 * D + 2 * D ^ 2) * U)) := by
      exact norm_sum_const fun j => norm_sum_const (hR i j α)
    have ht i : ‖diff (lifted n i) (G i) x α - ∑ j, ∑ β, R i j α β‖ ≤
        (2 * D + 1 + D * J * K * (1 + 2 * D + 2 * D ^ 2)) * U :=
      (norm_sub_le _ _).trans ((add_le_add ((PiLp.norm_apply_le _ α).trans (hdG i)) (hs i)).trans_eq (by ring))
    exact (norm_sum_const ht).trans_eq (by simp [N, rhsCost, D, J, K]; ring)
  refine (norm_vec_le_sum b).trans ((Finset.sum_le_sum fun α _ => hb α).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change J * (N * U) = (J * N) * U
  ring
private theorem depth_control (inverse : CellNormalInverse.Stmt) {A : Coeff d m}
    {ℓ M : ℝ} (hA : Elliptic ℓ A) (hs : SmoothCoefficients A) (hM : CoefficientBound 1 M A)
    {n : Point d} (hn : ‖n‖ = 1) {v : LiftFunction d m} {G : Fin d → LiftFunction d m}
    {x : X} (hv : ContDiffAt ℝ ∞ v x) (hG : ∀ i, ContDiffAt ℝ ∞ (G i) x)
    (h : ∑ i, diff (lifted n i) (fun y => liftFlux A n v i y - G i y) x = 0) : ‖liftStack (fun i => diff (inward d) (liftDeriv n i v)) x‖ ≤
      normalCost d m ℓ M * envelope n v G x := by
  classical
  let U := envelope n v G x
  let W := fun i => liftDeriv n i v
  let a := diff (inward d) (diff (inward d) v) x
  let p := fun i => diff (horizontal n i) (diff (inward d) v) x
  let D : ℝ := d
  let J : ℝ := m
  let N := rhsCost d m M
  let b := normalRhs A n v G p x
  obtain ⟨hw, hhW, hp, hdG⟩ := envelope_bounds hn G hv
  let K := max 0 M
  have hc (i j : Fin d) (α β : Fin m) : ‖coeff A n i j α β x‖ ≤ K := by
    have h₀ := shifted_bound hs hM n i j α β 0 (by omega) x
    have h₁ : ‖iteratedFDeriv ℝ 0 (coeff A n i j α β) x‖ =
        ‖coeff A n i j α β x‖ := by rw [norm_iteratedFDeriv_zero]
    rw [h₁, pow_zero, mul_one] at h₀
    exact h₀.trans (le_max_right _ _)
  have hdc (i j : Fin d) (α β : Fin m) : ‖diff (lifted n i) (coeff A n i j α β) x‖ ≤ K := coeff_one_bound hs hM n i j α β (by
      rw [direction_pair]
      simp [basis, EuclideanSpace.single, PiLp.norm_single])
  have hb := rhs_bound hn p hw hhW hp hdG hc hdc
  have ha : ‖a‖ ≤ max 0 ℓ⁻¹ * J * N * U := by
    apply (normal_control inverse hA hn (shifted n x) a b (normal_identity hs hv hG h)).trans
    exact (mul_le_mul (le_max_right _ _) hb (norm_nonneg _) (le_max_left _ _)).trans_eq (by ring)
  have hncoord (i : Fin d) : ‖n i‖ ≤ 1 := (PiLp.norm_apply_le n i).trans_eq hn
  have hd (i : Fin d) : ‖diff (inward d) (W i) x‖ ≤
      (2 * D ^ 2 + max 0 ℓ⁻¹ * J * N) * U := by
    change ‖diff (inward d) (diff (lifted n i) v) x‖ ≤ _
    rw [diff_comm hv (inward d) (lifted n i), diff_decompose]
    refine (norm_sub_le _ _).trans ?_
    have hm : ‖n i • a‖ ≤ max 0 ℓ⁻¹ * J * N * U := by
      rw [norm_smul]
      exact (mul_le_mul (hncoord i) ha (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact (add_le_add (hp i) hm).trans_eq (by ring)
  refine (norm_vec_le_sum _).trans ((Finset.sum_le_sum fun q _ =>
    (PiLp.norm_apply_le _ q.2).trans (hd q.1)).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  unfold normalCost
  dsimp [D, J, N, U]
  ring
private theorem normLp_two_sqrt {Y E : Type*} [NormedAddCommGroup E] [MeasurableSpace Y] {μ : Measure Y} {u : Y → E}
    (hu : AEStronglyMeasurable u μ) : normLp 2 μ u = Real.sqrt (∫ y, ‖u y‖ ^ 2 ∂μ) := by
  have hp : exponent 2 = 2 := by norm_num [exponent]
  rw [normLp, hp, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hu, Real.sqrt_eq_rpow]
  norm_num [Real.rpow_two]

private theorem unit_trace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : X → E} {B C : ℝ} (hf : SmoothNear (cylinder d) f)
    (h : LpBound 2 (unitStrip d) f B) (h' : LpBound 2 (unitStrip d) (diff (inward d) f) C) :
    LpBound 2 (torus d) (fun θ => f (θ, 0)) (2 * (B + C)) := by
  let W := diff (inward d) f
  let g := fun x => 2 * ‖f x‖ ^ 2 + ‖W x‖ ^ 2
  have hp : exponent 2 = 2 := by norm_num [exponent]
  have hB := (ENNReal.toReal_nonneg : 0 ≤ normLp 2 _ _).trans h.2
  have hC := (ENNReal.toReal_nonneg : 0 ≤ normLp 2 _ _).trans h'.2
  let : IsFiniteMeasure (torus d) := ⟨((TorusQuotientMeasure.proof d).2).trans_lt ENNReal.one_lt_top⟩
  have hface : Continuous (faceMap (d := d) 0) := continuous_id.prodMk continuous_const
  have hF : Continuous (f ∘ faceMap 0) := continuous_iff_continuousAt.mpr fun θ =>
    (local_smooth hf (show faceMap 0 θ ∈ cylinder d from (le_rfl : (0 : ℝ) ≤ 0))).continuousAt.comp
      hface.continuousAt
  have hm : MemLp f 2 (unitStrip d) := by simpa only [← hp] using h.1
  have hm' : MemLp W 2 (unitStrip d) := by simpa only [← hp] using h'.1
  have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hi' := (memLp_two_iff_integrable_sq_norm hm'.aestronglyMeasurable).mp hm'
  have hg : Integrable g (unitStrip d) := (hi.const_mul 2).add hi'
  have hg' : Integrable (fun θ => ∫ t in Ioc (0 : ℝ) 1, g (θ, t)) (torus d) := hg.integral_prod_left
  have hsq : Integrable (fun θ => ‖f (θ, 0)‖ ^ 2) (torus d) := hg'.mono' (hF.norm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun θ => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact unit_trace_pointwise hf θ)
  refine ⟨hp.symm ▸ (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).2 hsq, ?_⟩
  have hsqle : (∫ θ, ‖f (θ, 0)‖ ^ 2 ∂torus d) ≤
      2 * (∫ x, ‖f x‖ ^ 2 ∂unitStrip d) + ∫ x, ‖W x‖ ^ 2 ∂unitStrip d := by
    refine (integral_mono hsq hg' (unit_trace_pointwise hf)).trans_eq ?_
    rw [← integral_prod g hg]
    exact integral_add (hi.const_mul 2) hi' |>.trans (by rw [integral_const_mul])
  have hslice {u : X → E} {b : ℝ} (hu : LpBound 2 (unitStrip d) u b) :
      (∫ x, ‖u x‖ ^ 2 ∂unitStrip d) ≤ b ^ 2 := by
    have hb := hu.2
    rw [normLp_two_sqrt (μ := unitStrip d) (u := u) hu.1.aestronglyMeasurable] at hb
    simpa only [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] using
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hb 2
  change normLp 2 (torus d) (f ∘ faceMap 0) ≤ _
  rw [normLp_two_sqrt (μ := torus d) (u := f ∘ faceMap 0) hF.aestronglyMeasurable]
  apply (Real.sqrt_le_left (by linarith)).mpr
  change (∫ θ, ‖f (θ, 0)‖ ^ 2 ∂torus d) ≤ _
  nlinarith [hsqle, hslice h, hslice h', mul_nonneg hB hC, sq_nonneg B, sq_nonneg C]
end ForcedTrace
open ForcedTrace

/-- PROOF §7.5. A unit-strip gradient trace from the matched weighted estimate. -/
public theorem DataForcedTrace.of_inputs (inverse : CellNormalInverse.Stmt) :
    DataForcedTrace.Stmt := by
  classical
  intro d m ℓ M s P _ _ _ hs hP
  let K := ((d : ℝ) * m) ^ 2 * max 0 M
  let Q := P * (1 + K * P)
  let N := normalCost d m ℓ M
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hN : 0 ≤ N := by dsimp [N, normalCost, rhsCost]; positivity
  refine ⟨2 * (P + N * ((d + 1) * Q + (d + 1))) + 1, by positivity, ?_⟩
  intro A n bc hA hAs hM hn hpower G v B hG hforced hb
  let μ := liftPowerMeasure d (s - 1)
  have hp : exponent 2 = 2 := by norm_num [exponent]
  let W := fun i => liftDeriv n i v
  let F := liftStack W
  have hB := (ENNReal.toReal_nonneg : 0 ≤ normLp 2 μ (liftStack G)).trans hb.1.2
  have hW := lift_gradient_jet hforced.2.1
  have hstack (R : Fin d → LiftFunction d m) (hR : ∀ i, Jet (R i)) : Jet (liftStack R) := Jet.pack (fun q => (hR q.1).map (valueCoord q.2))
  have hF := hstack W hW
  have hfirst : LpBound 2 μ F (P * B) :=
    ⟨(hpower G v hG hforced (by simpa only [← hp] using hb.1.1)).1, (hpower G v hG hforced (by simpa only [← hp] using hb.1.1)).2.trans
      (mul_le_mul_of_nonneg_left hb.1.2 hP.le)⟩
  have hphase (k : Fin d) : LpBound 2 μ (gradientJet n v (some k)) (Q * B) := by
    let e := phaseAxis k
    let H := fun i x => diff e (G i) x - commutator A n v e i x
    let u := diff e v
    have hform : LiftForced bc A n 0 H u := phase_problem hAs hforced k
    have hcomm (i : Fin d) : Jet (commutator A n v e i) := by
      rw [show commutator A n v e i = fun x => diff e (G i) x - H i x by
        funext x; dsimp [H]; abel]
      exact ((show Jet (G i) from hG i).diff e).sub (hform.1 i)
    have hc := bound_dom (lp_local_meas (weight_cylinder d s) (hstack _ hcomm).1)
      hfirst hK (ae_of_all _ (commutator_bound hAs hM k))
    have hHB := bound_sub (hb.2 (some k)) hc
    have hHeq : liftStack H = (fun x => liftStack (fun i => liftDerivs [some k] (G i)) x -
      liftStack (commutator A n v e) x) := by
      funext x
      ext ⟨i, β⟩
      rfl
    have hH : LpBound 2 μ (liftStack H) (B + K * (P * B)) := hHeq.symm ▸ hHB
    have hsol := hpower H u hform.1 hform (by simpa only [← hp] using hH.1)
    have hEq : liftStack (fun i => liftDeriv n i u) =ᵐ[μ] gradientJet n v (some k) := by
      filter_upwards [weight_cylinder d s] with x hx
      ext ⟨i, β⟩
      exact congrArg (valueCoord β) (diff_comm (local_smooth hforced.2.1.1 hx) (lifted n i) e)
    apply bound_of_eLpNorm (mul_nonneg hQ hB)
    rw [← eLpNorm_congr_ae (p := 2) hEq]
    apply eLpNorm_of_bound
    refine ⟨hsol.1, hsol.2.trans ?_⟩
    exact (mul_le_mul_of_nonneg_left hH.2 hP.le).trans_eq (by dsimp [Q]; ring)
  have henv : LpBound 2 μ (envelope n v G) (((d + 1) * Q + (d + 1)) * B) := by
    have hj (j : Option (Fin d)) : LpBound 2 μ (gradientJet n v j) (Q * B) := by
      cases j with
      | some k => exact hphase k
      | none =>
        refine ⟨hfirst.1, hfirst.2.trans (mul_le_mul_of_nonneg_right ?_ hB)⟩
        dsimp [Q]
        nlinarith [mul_nonneg hK (sq_nonneg P)]
    have h₁ := bound_sum fun j => bound_norm (hj j)
    have h₂ := bound_sum fun j => bound_norm (hb.2 j)
    refine ⟨h₁.1.add h₂.1, (lpNorm_add_le h₁.1 (by norm_num [exponent])).trans ?_⟩
    exact (add_le_add h₁.2 h₂.2).trans_eq (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring)
  have hD : LpBound 2 μ (diff (inward d) F) (N * (((d + 1) * Q + (d + 1)) * B)) := by
    refine bound_dom (lp_local_meas (weight_cylinder d s) (diff_smoothNear hF.1 (inward d)))
      henv hN ?_
    have hpos : ∀ᵐ x : Point d × ℝ ∂μ, 0 < x.2 := by
      refine (withDensity_absolutelyContinuous _ _).ae_le ?_
      change ∀ᵐ x : Point d × ℝ ∂(torus d).prod (volume.restrict (Ioi 0)), 0 < x.2
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)]
      exact ae_of_all _ fun _ => ae_restrict_mem measurableSet_Ioi
    filter_upwards [weight_cylinder d s, hpos] with x hx hpos
    have hsx := local_smooth hF.1 hx
    have he : diff (inward d) F x = liftStack (fun i => diff (inward d) (W i)) x := by
      ext ⟨i, β⟩
      let L : Vec (Fin d × Fin m) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d × Fin m => ℝ) (i, β)
      change L (diff (inward d) F x) = _
      rw [← diff_linear L (hsx.differentiableAt (by simp))]
      change diff (inward d) (valueCoord β ∘ W i) x = _
      exact diff_linear _ ((local_smooth (hW i).1 hx).differentiableAt (by simp)) _
    have hnon : 0 ≤ envelope n v G x := add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    rw [he, Real.norm_of_nonneg hnon]
    exact depth_control inverse hA hAs hM hn (local_smooth hforced.2.1.1 hx)
      (fun i => local_smooth (hG i).1 hx) (hforced.2.2.1 x.1 x.2 hpos)
  have hout := unit_trace hF.1 (strip_bound hs hfirst) (strip_bound hs hD)
  refine ⟨hout.1, hout.2.trans ?_⟩
  nlinarith [hB]
end BoundaryLayers
