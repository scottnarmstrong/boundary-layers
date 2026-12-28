/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Cones
public import BoundaryLayers.Statements.Regularity.Tail
public import BoundaryLayers.Proofs.Regularity.RationalLayer.Unique
import BoundaryLayers.Proofs.Regularity.RationalLayer.Smooth
import BoundaryLayers.Proofs.Regularity.RationalLayer.Average
import BoundaryLayers.Proofs.Regularity.RationalLayer.Decay
import BoundaryLayers.Proofs.Regularity.BallExact.Modal
import BoundaryLayers.Proofs.Regularity.KernelDirichlet.Phase
import BoundaryLayers.Proofs.Phase.WeightedSpectraAndLattice.SpectrumParseval
import BoundaryLayers.Proofs.Rate.Classical.RateCoefficientFinite
import all BoundaryLayers.Proofs.Lift.VariationalTests.VariationalTests
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Integral.ExpDecay

/-! The layers at a rational direction: the limit of the layer with prescribed boundary values, and the
total current of the layer with prescribed flux. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers

namespace RationalLayer

variable {d m : ℕ}

private theorem direction_norm {k : Fin d → ℤ} (hk : k ≠ 0) : ‖direction k‖ = 1 := by
  refine norm_smul_inv_norm (𝕜 := ℝ) fun h => hk (funext fun i => ?_)
  have := congrArg (fun v : Point d => v i) h
  simpa [lattice, vec] using this

/-- The derivatives of a slice are bounded by those of the function on the cylinder. -/
private theorem slice_jet_le {G : Point d × ℝ → Value m} (hG : SmoothNear (cylinder d) G) {t : ℝ} (ht : 0 ≤ t)
    (θ : Point d) (r : ℕ) :
    ‖iteratedFDeriv ℝ r (fun x => G (x, t)) θ‖ ≤
      ‖iteratedFDeriv ℝ r G (θ, t)‖ * ‖ContinuousLinearMap.inl ℝ (Point d) ℝ‖ ^ r := by
  obtain ⟨U, hU, hsub, hs⟩ := hG
  let c : Point d × ℝ := (0, t)
  let s := (fun p => p + c) ⁻¹' U
  have hsO : IsOpen s := hU.preimage (continuous_add_const c)
  have hf : ContDiffOn ℝ ∞ (fun p => G (p + c)) s :=
    hs.comp (contDiff_id.add contDiff_const).contDiffOn (mapsTo_preimage _ _)
  let L := ContinuousLinearMap.inl ℝ (Point d) ℝ
  have hmem (x : Point d) : L x + c ∈ U := by
    have h : L x + c = (x, t) := by simp [L, c]
    rw [h]
    exact hsub ht
  have hpre : L ⁻¹' s = univ := eq_univ_of_forall hmem
  have h := L.iteratedFDerivWithin_comp_right (n := ∞) (i := r) hf hsO.uniqueDiffOn
    (by rw [hpre]; exact uniqueDiffOn_univ) (x := θ) (hmem θ) (mod_cast le_top)
  rw [hpre, iteratedFDerivWithin_univ, iteratedFDerivWithin_of_isOpen r hsO (hmem θ),
    iteratedFDeriv_comp_add_right] at h
  have he : ((fun p => G (p + c)) ∘ L) = fun x => G (x, t) := by
    funext x
    simp [L, c]
  have hθ : L θ + c = (θ, t) := by simp [L, c]
  rw [he, hθ] at h
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The flux through the depths, with all directions in one vector. -/
private def fluxVector (A : Coeff d m) (n : Point d) (v : LiftFunction d m) (t : ℝ) (θ : Point d) :
    Vec (Fin d × Fin m) :=
  vec fun a => liftFlux A n v a.1 (θ, t) a.2

/-- The integral of the flux over the depth is a smooth periodic function, and the flux is integrable at every phase. -/
private theorem flux_integral {A : Coeff d m} {ell : ℝ} (hA : SmoothCoefficients A) (he : Elliptic ell A)
    {k : Fin d → ℤ} (hk : k ≠ 0) {v : LiftFunction d m} (hv : LiftClass (direction k) v)
    (heq : LiftEquation A (direction k) v) :
    (∀ θ, IntegrableOn (fun t => fluxVector A (direction k) v t θ) (Ioi 0)) ∧
      TorusSmooth fun θ => ∫ t in Ioi (0 : ℝ), fluxVector A (direction k) v t θ := by
  set n := direction k with hn
  have hn1 : ‖n‖ = 1 := direction_norm hk
  choose C c hc hdec using fun r => jet_decay hA he hk hn1 hv heq r
  have hAs (i j : Fin d) (α β : Fin m) : TorusSmooth fun y => A y i j α β :=
    ⟨hA.2 i j α β, fun y z => by change A (y + lattice z) i j α β = _; rw [hA.1]⟩
  choose Ca hCa using fun i j α β r => jet_bounded (hAs i j α β) r
  have hD (j : Fin d) : SmoothNear (cylinder d) (liftDeriv n j v) := direction_smooth hv.1 _
  let L : Fin d × Fin m → ℝ →L[ℝ] Vec (Fin d × Fin m) := fun a =>
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.basisFun (Fin d × Fin m) ℝ a)
  let P : Fin m → Value m →L[ℝ] ℝ := fun β => EuclideanSpace.proj β
  let g : Fin d × Fin m → Fin d → Fin m → ℝ → Point d → ℝ := fun a j β t θ =>
    A (θ - t • n) a.1 j a.2 β * liftDeriv n j v (θ, t) β
  have hrep (t : ℝ) : (fun θ => fluxVector A n v t θ) =
      fun θ => ∑ a, ∑ j, ∑ β, L a (g a j β t θ) := by
    funext θ
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d × Fin m) ℝ).sum_repr (fluxVector A n v t θ)]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [L, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, ← Finset.sum_smul,
      EuclideanSpace.basisFun_repr]
    rfl
  have hslice (j : Fin d) (t : ℝ) (ht : 0 ≤ t) : ContDiff ℝ ∞ fun θ => liftDeriv n j v (θ, t) :=
    contDiff_iff_contDiffAt.mpr fun θ => (smoothAt (hD j) (z := (θ, t)) ht).comp θ
      (contDiffAt_id.prodMk contDiffAt_const)
  have ha (i j : Fin d) (α β : Fin m) (t : ℝ) : ContDiff ℝ ∞ fun θ => A (θ - t • n) i j α β :=
    (hA.2 i j α β).comp (contDiff_id.sub contDiff_const)
  have hh (j : Fin d) (β : Fin m) (t : ℝ) (ht : 0 ≤ t) : ContDiff ℝ ∞ fun θ => liftDeriv n j v (θ, t) β :=
    (P β).contDiff.comp (hslice j t ht)
  have hg (a j β) (t : ℝ) (ht : 0 ≤ t) : ContDiff ℝ ∞ (g a j β t) := (ha _ _ _ _ t).mul (hh j β t ht)
  have hsm (t : ℝ) (ht : 0 ≤ t) : ContDiff ℝ ∞ fun θ => fluxVector A n v t θ := by
    rw [hrep t]
    exact ContDiff.sum fun a _ => ContDiff.sum fun j _ => ContDiff.sum fun β _ => (L a).contDiff.comp (hg a j β t ht)
  let B : Fin d × Fin m → Fin d → Fin m → ℕ → ℝ → ℝ := fun a j β r t =>
    ‖L a‖ * ∑ l ∈ Finset.range (r + 1), (r.choose l : ℝ) * Ca a.1 j a.2 β l *
      (‖P β‖ * (C (r - l) * Real.exp (-(c (r - l) * t)) * ‖ContinuousLinearMap.inl ℝ (Point d) ℝ‖ ^ (r - l)))
  let b : ℕ → ℝ → ℝ := fun r t => ∑ a, ∑ j, ∑ β, B a j β r t
  have hCa0 (i j α β r) : 0 ≤ Ca i j α β r := (norm_nonneg _).trans (hCa i j α β r 0)
  have hbound (t : ℝ) (ht : 0 ≤ t) (r : ℕ) (θ : Point d) :
      ‖iteratedFDeriv ℝ r (fun θ => fluxVector A n v t θ) θ‖ ≤ b r t := by
    have hr : (r : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := mod_cast le_top
    have h3 (a j β) : ContDiff ℝ ∞ fun θ => L a (g a j β t θ) := (L a).contDiff.comp (hg a j β t ht)
    have h2 (a j) : ContDiff ℝ ∞ fun θ => ∑ β, L a (g a j β t θ) := ContDiff.sum fun β _ => h3 a j β
    have h1 (a) : ContDiff ℝ ∞ fun θ => ∑ j, ∑ β, L a (g a j β t θ) := ContDiff.sum fun j _ => h2 a j
    rw [hrep t, iteratedFDeriv_fun_sum_apply fun a _ => ((h1 a).of_le hr).contDiffAt]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [iteratedFDeriv_fun_sum_apply fun j _ => ((h2 a j).of_le hr).contDiffAt]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [iteratedFDeriv_fun_sum_apply fun β _ => ((h3 a j β).of_le hr).contDiffAt]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => ?_)
    refine ((L a).norm_iteratedFDeriv_comp_left ((hg a j β t ht).contDiffAt) hr).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_iteratedFDeriv_mul_le (ha _ _ _ _ t) (hh j β t ht) θ hr).trans
      (Finset.sum_le_sum fun l _ => ?_)
    have hx : ‖iteratedFDeriv ℝ l (fun θ => A (θ - t • n) a.1 j a.2 β) θ‖ ≤ Ca a.1 j a.2 β l := by
      have h := iteratedFDeriv_comp_sub (𝕜 := ℝ) (f := fun y => A y a.1 j a.2 β) l (t • n) θ
      rw [h]
      exact hCa _ _ _ _ _ _
    have hy : ‖iteratedFDeriv ℝ (r - l) (fun θ => liftDeriv n j v (θ, t) β) θ‖ ≤
        ‖P β‖ * (C (r - l) * Real.exp (-(c (r - l) * t)) *
          ‖ContinuousLinearMap.inl ℝ (Point d) ℝ‖ ^ (r - l)) := by
      have hr' : ((r - l : ℕ) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := WithTop.coe_le_coe.2 (le_top : ((r - l : ℕ) : ℕ∞) ≤ ⊤)
      refine ((P β).norm_iteratedFDeriv_comp_left (hslice j t ht).contDiffAt hr').trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine (slice_jet_le (hD j) ht θ (r - l)).trans ?_
      exact mul_le_mul_of_nonneg_right (hdec _ j θ t ht) (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)) hy (norm_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (hCa0 _ _ _ _ _))
  have hb (r : ℕ) : Integrable (b r) (volume.restrict (Ioi 0)) := by
    refine integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun β _ => ?_
    refine (integrable_finsetSum _ fun l _ => ?_).const_mul _
    have h : IntegrableOn (fun t => Real.exp (-(c (r - l) * t))) (Ioi 0) := by
      simpa only [neg_mul] using exp_neg_integrableOn_Ioi 0 (hc (r - l))
    exact (((h.const_mul _).mul_const _).const_mul _).const_mul _
  have hmeas (θ : Point d) :
      AEStronglyMeasurable (fun t => fluxVector A n v t θ) (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
    have hF (a : Fin d × Fin m) : ContinuousAt (fun t => ∑ j, ∑ β, L a (g a j β t θ)) t := by
      refine tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun β _ => ?_
      refine (L a).continuous.continuousAt.comp ((ContinuousAt.mul ?_ ?_))
      · exact ((hA.2 a.1 j a.2 β).continuous.comp (by fun_prop)).continuousAt
      · exact (P β).continuous.continuousAt.comp ((smoothAt (hD j) (z := (θ, t)) (le_of_lt ht)).continuousAt.comp
          (f := fun t => (θ, t)) (by fun_prop))
    have he' : (fun t => fluxVector A n v t θ) = fun t => ∑ a, ∑ j, ∑ β, L a (g a j β t θ) :=
      funext fun t => congrFun (hrep t) θ
    rw [he']
    have hsum : ContinuousAt (fun t => ∑ a, ∑ j, ∑ β, L a (g a j β t θ)) t :=
      tendsto_finsetSum _ fun a _ => hF a
    exact hsum.continuousWithinAt
  have hpos : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 < t := ae_restrict_mem measurableSet_Ioi
  refine ⟨fun θ => (hb 0).mono' (hmeas θ) ?_, ?_, ?_⟩
  · filter_upwards [hpos] with t ht
    simpa only [norm_iteratedFDeriv_zero] using hbound t ht.le 0 θ
  · exact contDiff_integral (μ := volume.restrict (Ioi (0 : ℝ))) (fun θ t => fluxVector A n v t θ) b hb
      (hpos.mono fun t ht => hsm t ht.le) hmeas (hpos.mono fun t ht r θ => hbound t ht.le r θ)
  · intro θ z
    refine integral_congr_ae (hpos.mono fun t ht => ?_)
    have h (i : Fin d) : liftFlux A n v i (θ + lattice z, t) = liftFlux A n v i (θ, t) :=
      flux_periodic hA i (fun j => direction_periodic hv.2.1 _ t ht) θ z
    exact congrArg (fun f : Fin d × Fin m → ℝ => vec f) (funext fun a => by rw [h])

private theorem boundaryCurrent_smooth (n : Point d) {w : Fin d → Fin d → Field d m}
    (hw : ∀ i j, TorusSmooth (w i j)) : TorusSmooth (boundaryCurrent n w) := by
  refine ⟨contDiff_piLp' 2 fun a => ?_, fun θ z => ?_⟩
  · change ContDiff ℝ ∞ fun θ => ∑ i, ∑ j, tangent n i j a.1 * w i j θ a.2
    exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      contDiff_const.mul ((contDiff_piLp 2).1 (hw i j).1 a.2)
  · unfold boundaryCurrent
    simp only [fun i j => (hw i j).2 θ z]

/-- The total current exists, for every layer with the prescribed flux. -/
private theorem current_of_layer {A : Coeff d m} {ell : ℝ} (hA : SmoothCoefficients A) (he : Elliptic ell A)
    {k : Fin d → ℤ} (hk : k ≠ 0) {w : Fin d → Fin d → Field d m} (hw : ∀ i j, TorusSmooth (w i j))
    {v : LiftFunction d m} (hv : NeumannLift A (direction k) (liftTangentDatum (direction k) w) v) :
    ∃ J, LayerCurrent A (direction k) w J ∧ ∀ J', LayerCurrent A (direction k) w J' → J' = J := by
  set n := direction k with hn
  have hn1 : ‖n‖ = 1 := direction_norm hk
  obtain ⟨hint, hF⟩ := flux_integral hA he hk hv.1 hv.2.1
  set F := fun θ => ∫ t in Ioi (0 : ℝ), fluxVector A n v t θ with hFdef
  set S := fun θ => boundaryCurrent n w θ + F θ with hS
  have hBc := boundaryCurrent_smooth n hw
  have hSs : TorusSmooth S :=
    ⟨hBc.1.add hF.1, fun θ z => by
      change boundaryCurrent n w _ + F _ = boundaryCurrent n w θ + F θ
      rw [hBc.2, hF.2]⟩
  set J := iterAvg (planeLines k) S with hJ
  have hJs : TorusSmooth J := iterAvg_smooth _ hSs
  have hlines : ∀ τ ∈ planeLines k, ∃ z : Fin d → ℤ, τ = lattice z := fun τ hτ => by
    obtain ⟨p, rfl⟩ := (mem_planeLines k τ).1 hτ
    exact ⟨_, rfl⟩
  have hJp : PlaneFunction n J :=
    ⟨hJs, fun θ θ' h => plane_of_lines k hk (iterAvg_along _ hlines hSs) θ θ' h⟩
  have hcomp (θ : Point d) : (vec fun a : Fin d × Fin m => ∫ t in Ioi (0 : ℝ), liftFlux A n v a.1 (θ, t) a.2) =
      F θ := by
    refine PiLp.ext fun a => ?_
    exact (EuclideanSpace.proj (𝕜 := ℝ) a).integral_comp_comm (hint θ)
  have hflux (θ : Point d) (i : Fin d) : IntegrableOn (fun t => liftFlux A n v i (θ, t)) (Ioi 0) := by
    refine Integrable.of_eval_piLp fun α => ?_
    exact (EuclideanSpace.proj (𝕜 := ℝ) (i, α)).integrable_comp (hint θ)
  have hmean (ψ : Point d → ℝ) (hψ : PlaneFunction n ψ) :
      average (fun θ => ψ θ • J θ) = average fun θ => ψ θ • S θ := by
    refine average_iterAvg _ hSs hψ.1 fun τ hτ θ r => hψ.2 _ _ ?_
    obtain ⟨p, rfl⟩ := (mem_planeLines k τ).1 hτ
    rw [inner_add_right, real_inner_smul_right, hn, inner_planeVector, mul_zero, add_zero]
  refine ⟨J, ⟨hJp, v, hv, hflux, fun ψ hψ => ?_⟩, fun J' hJ' => ?_⟩
  · rw [hmean ψ hψ]
    simp only [hcomp]
    rfl
  obtain ⟨hJ'p, v', hv', _, hid⟩ := hJ'
  have huv : EqOn v' v (cylinder d) := neumannLift_unique hA he hn1 hv' hv
  have hfl (θ : Point d) (i : Fin d) (t : ℝ) (ht : 0 < t) :
      liftFlux A n v' i (θ, t) = liftFlux A n v i (θ, t) := by
    have h : v' =ᶠ[𝓝 (θ, t)] v := by
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
        (show (0 : ℝ) < (θ, t).2 from ht)] with z hz
      exact huv (le_of_lt hz)
    have hd (j : Fin d) : liftDeriv n j v' (θ, t) = liftDeriv n j v (θ, t) := by
      unfold liftDeriv
      rw [h.fderiv_eq]
    unfold liftFlux
    simp only [hd]
  have hcomp' (θ : Point d) : (vec fun a : Fin d × Fin m => ∫ t in Ioi (0 : ℝ), liftFlux A n v' a.1 (θ, t) a.2) =
      F θ := by
    rw [← hcomp θ]
    refine PiLp.ext fun a => ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    change liftFlux A n v' a.1 (θ, t) a.2 = liftFlux A n v a.1 (θ, t) a.2
    rw [hfl θ a.1 t ht]
  have heq (ψ : Point d → ℝ) (hψ : PlaneFunction n ψ) :
      average (fun θ => ψ θ • J' θ) = average fun θ => ψ θ • J θ := by
    rw [hmean ψ hψ, hid ψ hψ]
    simp only [hcomp']
    rfl
  have hzero (a : Fin d × Fin m) : ∀ θ, J' θ a - J θ a = 0 := by
    let ψ : Point d → ℝ := fun θ => J' θ a - J θ a
    have hψs : TorusSmooth ψ :=
      ⟨((contDiff_piLp 2).1 hJ'p.1.1 a).sub ((contDiff_piLp 2).1 hJs.1 a), fun θ z => by
        change J' _ a - J _ a = J' θ a - J θ a
        rw [hJ'p.1.2, hJs.2]⟩
    have hψ : PlaneFunction n ψ := ⟨hψs, fun θ θ' h => by
      change J' θ a - J θ a = J' θ' a - J θ' a
      rw [hJ'p.2 θ θ' h, hJp.2 θ θ' h]⟩
    have hi (u : Point d → Vec (Fin d × Fin m)) (hu : TorusSmooth u) :
        Integrable (fun θ => ψ θ • u θ) (torus d) :=
      torus_integrable (hψs.1.continuous.smul hu.1.continuous) fun θ z => by
        rw [hψs.2, hu.2]
    have h0 : (∫ θ, (ψ θ • J' θ - ψ θ • J θ) a ∂torus d) = 0 := by
      have h := (EuclideanSpace.proj (𝕜 := ℝ) a).integral_comp_comm ((hi J' hJ'p.1).sub (hi J hJs))
      refine h.trans ?_
      have h' := heq ψ hψ
      unfold average at h'
      simp only [Pi.sub_apply]
      rw [integral_sub (hi J' hJ'p.1) (hi J hJs), h', sub_self, map_zero]
    have hsq : (fun θ => (ψ θ • J' θ - ψ θ • J θ) a) = fun θ => ψ θ ^ 2 := by
      funext θ
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ← mul_sub, pow_two]
      rfl
    rw [hsq] at h0
    have hi2 : Integrable (fun θ => ψ θ ^ 2) (torus d) :=
      torus_integrable (hψs.1.continuous.pow 2) fun θ z => by
        rw [hψs.2]
    have hae := (integral_eq_zero_iff_of_nonneg (fun θ => sq_nonneg (ψ θ)) hi2).1 h0
    intro θ
    have hae' : ∀ᵐ z : Point d × ℝ ∂cylinderMeasure d, ψ z.1 = 0 :=
      Measure.quasiMeasurePreserving_fst.ae (hae.mono fun θ h => pow_eq_zero_iff two_ne_zero |>.1 h)
    exact periodic_cylinder_zero_of_ae (f := fun z => ψ z.1)
      (hψs.1.continuous.comp continuous_fst).continuousOn (fun _ _ => hψs.2) hae' θ 0 le_rfl
  funext θ
  exact PiLp.ext fun a => sub_eq_zero.1 (hzero a θ)

/-- The coefficients of the prescribed flux are square summable. -/
private theorem tangent_spectrum (n : Point d) {w : Fin d → Fin d → Field d m} (hw : ∀ i j, TorusSmooth (w i j)) :
    ∃ x : PhaseSeq d (PhaseGrad d m), ∀ q, x q = tangentArray n w q := by
  have h (i j : Fin d) : ∃ x : PhaseSeq d (PhaseGrad d m),
      ∀ q, x q = phaseNormal (tangent n i j) (phaseSlice (w i j) q) := by
    obtain ⟨y, hy, _⟩ := (PhaseSpectrumParseval.proof (w i j) (hw i j)).2.2 1 0 one_pos
    have hy' (q : PhaseMode d) : y q = phaseSlice (w i j) q := by simpa [phaseWeight] using hy q
    refine ⟨⟨fun q => phaseNormal (tangent n i j) (y q), memℓp_gen ?_⟩, fun q => by
      change phaseNormal _ (y q) = _
      rw [hy']⟩
    have hs := ((memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).1 (lp.memℓp y)).mul_left
      (‖tangent n i j‖ ^ (2 : ENNReal).toReal)
    exact hs.congr fun q => by rw [BallExact.normal_norm, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  choose x hx using h
  refine ⟨∑ i, ∑ j, x i j, fun q => ?_⟩
  simp only [lp.coeFn_sum, Finset.sum_apply, tangentArray, hx]

end RationalLayer

open RationalLayer

public theorem RegRationalLayer.of_inputs (h : RegRationalLimit.Stmt) : RegRationalLayer.Stmt := by
  intro D m ell A k hD he hA hk
  have hk0 : k ≠ 0 := hk.1
  have hn : ‖direction k‖ = 1 := direction_norm hk0
  have hb (r : ℕ) : ∃ M, CoefficientBound r M A := by
    obtain ⟨M, _, hM⟩ := RateCoefficientFinite.proof A r hA
    exact ⟨M, hM⟩
  choose M hM using hb
  obtain ⟨L, hL⟩ := KernelDirichlet.exists_kernel he hA hM
  obtain ⟨hDir, hNeu⟩ := h D m ell A L k hD he.1 hA he hL hk
  constructor
  · intro f hf
    obtain ⟨x, hx, _⟩ := (PhaseSpectrumParseval.proof f hf).2.2 1 0 one_pos
    have hx' (q : PhaseMode (D + 1)) : x q = phaseSlice f q := by simpa [phaseWeight] using hx q
    obtain ⟨v, φ, hv, hφ, hlim, hplane, _⟩ := hDir f x hf hx'
    refine ⟨φ, ⟨⟨hφ, hplane⟩, v, hv, hlim⟩, fun φ' hφ' => funext fun θ => ?_⟩
    obtain ⟨_, v', hv', hlim'⟩ := hφ'
    have huv := dirichletLift_unique hA he hn hv' hv
    refine tendsto_nhds_unique (hlim' θ) ((hlim θ).congr' ?_)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (huv (show (θ, t) ∈ cylinder (D + 1) from ht)).symm
  · intro g hg
    obtain ⟨x, hx⟩ := tangent_spectrum (direction k) hg
    obtain ⟨v, hv, _⟩ := hNeu g x hg hx
    exact current_of_layer hA he hk0 hg hv

end BoundaryLayers
