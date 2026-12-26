/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Rate.BoundaryAverage
public import BoundaryLayers.Statements.Rate.PatchTests
public import BoundaryLayers.Statements.Rate.Problems
public import BoundaryLayers.Statements.Lift.Physical
public import BoundaryLayers.Statements.Lift.Solve
public import BoundaryLayers.Statements.Bdry.Comparison
import BoundaryLayers.Proofs.Rate.AverageNeumann.RateAverageZeroOrder
import BoundaryLayers.Proofs.Cell.CellColumns.Main
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.CylinderFlux.Main
import BoundaryLayers.Proofs.Lift.Reconstruction.Reconstruction
import BoundaryLayers.Proofs.Rate.PatchAveraging.RateMeanIdentification
import BoundaryLayers.Proofs.Rate.PatchAveraging.RatePatchSum
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import BoundaryLayers.Proofs.Dio.CertificateAndArithmeticTail.NormalArithmetic
import BoundaryLayers.Proofs.Dio.TangentGraphQuadrature.GraphReplacement
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Topology.Instances.Matrix

/-! The first-order Neumann boundary average. SZ16 L2222–2285,
L2302–2407 and L3200–3354. -/

open MeasureTheory Set Filter
open scoped ContDiff BigOperators Topology ENNReal

noncomputable section

namespace BoundaryLayers
namespace NeumannAverageAux

open RateNeumannAverage

variable {d m : ℕ}

@[expose] public def stack : (Point d →L[ℝ] Value m) →L[ℝ] Vec (Fin d × Fin m) :=
  (EuclideanSpace.equiv (ι := Fin d × Fin m) (𝕜 := ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun (i, α) => (EuclideanSpace.proj (𝕜 := ℝ) α).comp
      (ContinuousLinearMap.apply ℝ (Value m) (basis i)))

private theorem scaleFDeriv (f : Point d → Value m) {ε : ℝ} (hε : 0 < ε)
    (j : ℕ) (x : Point d) (hf : ContDiffAt ℝ ∞ f (ε⁻¹ • x)) :
    ε ^ j * ‖iteratedFDeriv ℝ (j + 1) (fun y => ε • f (ε⁻¹ • y)) x‖ =
      ‖iteratedFDeriv ℝ (j + 1) f (ε⁻¹ • x)‖ := by
  let T : Point d ≃L[ℝ] Point d :=
    (LinearEquiv.smulOfNeZero ℝ (Point d) ε⁻¹ (inv_ne_zero hε.ne')).toContinuousLinearEquiv
  have he (y : Point d) : T y = ε⁻¹ • y := rfl
  have hc : ContDiffAt ℝ (j + 1 : ℕ) (f ∘ T) x :=
    (hf.comp x T.toContinuousLinearMap.contDiff.contDiffAt).of_le (by simp)
  change ε ^ j * ‖iteratedFDeriv ℝ (j + 1) (fun y => ε • (f ∘ T) y) x‖ = _
  have h := T.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ
    (mem_univ (T x)) (j + 1)
  simp only [preimage_univ, iteratedFDerivWithin_univ] at h
  have hh : iteratedFDeriv ℝ (j + 1) (f ∘ T) x =
      ε⁻¹ ^ (j + 1) • iteratedFDeriv ℝ (j + 1) f (T x) := by
    rw [h]
    apply ContinuousMultilinearMap.ext
    intro v
    change iteratedFDeriv ℝ (j + 1) f (T x) (fun i => T (v i)) = _
    simpa only [he,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_apply] using
      (iteratedFDeriv ℝ (j + 1) f (T x)).map_smul_univ (fun _ => ε⁻¹) v
  rw [iteratedFDeriv_const_smul_apply' hc, hh, norm_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos hε, Real.norm_eq_abs, abs_of_nonneg (by positivity), he]
  have hpow : ε ^ (j + 1) * ε⁻¹ ^ (j + 1) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hε.ne', one_pow]
  rw [← mul_assoc, ← pow_succ, ← mul_assoc, hpow, one_mul]

/-- Rescaling preserves the homogeneous equation and the conormal balance, and
turns the cylinder's depth decay into the estimate in the physical half-space. -/
public theorem physicalLayer {A : Coeff d m} {H : Tensor d m} {χ : Corrector d m}
    {p : Point d} {n : Point d} {v : LiftFunction d m} {ε M : ℝ} {K : ℕ}
    (k : Fin d) (β : Fin m) (leaf : LiftLeafCalculus.Stmt)
    (hA : SmoothCoefficients (adjoint A)) (hn : ‖n‖ = 1) (hε : 0 < ε) (hM : 0 ≤ M)
    (hv : NeumannLift (adjoint A) n (neumannLiftDatum A H χ n k β) v)
    (hjets : ∀ j ≤ K, ∀ i θ t, 0 ≤ t → ‖iteratedFDeriv ℝ j (liftDeriv n i v) (θ, t)‖ ≤ M)
    (hdepth : ∀ i θ t, 0 ≤ t → ‖liftDeriv n i v (θ, t)‖ ≤ M / (1 + t)) :
    let a := inner ℝ p n
    let D := halfSpace n a
    let u := fun x => ε • liftLeaf n (ε⁻¹ * a) 0 v (ε⁻¹ • x)
    let Q := flatTotalDefect (adjoint A) (fun i j => (H j i).transpose) χ ε k β u
    let C := (1 + ‖stack (d := d) (m := m)‖) * (d : ℝ) ^ 2 * M
    SmoothNear (closure D) u ∧ EqOn (ellipticOp (oscillating (adjoint A) ε) u) 0 D ∧
    EqOn (normalFlux (fun _ => n) Q) 0 (frontier D) ∧
    ScaledDerivBound K ε (closure D) C (gradVec u) ∧
    ∀ x ∈ D, ‖gradVec u x‖ ≤ C * (ε / inner ℝ n (p - x)) := by
  dsimp only
  let a := inner ℝ p n
  let b := ε⁻¹ * a
  let D := halfSpace n a
  let w := liftLeaf n b 0 v
  let T := fun x : Point d => ε⁻¹ • x
  let u := fun x => ε • w (T x)
  let z := fun x : Point d => (x + (b - inner ℝ x n) • n + 0, b - inner ℝ x n)
  let C := (1 + ‖stack (d := d) (m := m)‖) * (d : ℝ) ^ 2 * M
  obtain ⟨hw, _, _, hOp, htrace, hjets'⟩ :=
    leaf d m (adjoint A) hA n 0 b hn v hv.1.1
  have hnT (x : Point d) : inner ℝ (T x) n = ε⁻¹ * inner ℝ x n := by
    simp [T, real_inner_smul_left]
  have hTle (x : Point d) (hx : inner ℝ x n ≤ a) : inner ℝ (T x) n ≤ b := by
    rw [hnT]
    exact mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hε.le)
  have hTlt (x : Point d) (hx : x ∈ D) : T x ∈ halfSpace n b := by
    change inner ℝ (T x) n < b
    rw [hnT]
    exact mul_lt_mul_of_pos_left hx (inv_pos.mpr hε)
  have hc (x : Point d) (hx : x ∈ closure D) : inner ℝ x n ≤ a :=
    closure_lt_subset_le (continuous_id.inner continuous_const) continuous_const hx
  have hT : ContDiff ℝ ∞ T := contDiff_id.const_smul _
  have hu : SmoothNear (closure D) u := by
    obtain ⟨S, hS, hsub, hws⟩ := hw
    exact ⟨T ⁻¹' S, hT.continuous.isOpen_preimage _ hS,
      fun x hx => hsub (hTle x (hc x hx)), (hws.comp hT.contDiffOn (mapsTo_preimage _ _)).const_smul ε⟩
  have hder (i : Fin d) (x : Point d) (hx : inner ℝ x n ≤ a) :
      derivCoord i u x = derivCoord i w (T x) := by
    have hd := ((smoothNear_at hw (hTle x hx)).differentiableAt (by simp)).hasFDerivAt
    have h := (hd.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul ε⁻¹)).const_smul ε
    change HasFDerivAt u _ x at h
    unfold derivCoord
    rw [h.fderiv]
    simp [w, smul_smul, hε.ne']
  have hflux (i : Fin d) (x : Point d) (hx : inner ℝ x n ≤ a) :
      flux (oscillating (adjoint A) ε) u i x = flux (adjoint A) w i (T x) := by
    ext α
    change (∑ j, ∑ γ, adjoint A (T x) i j α γ * derivCoord j u x γ) = _
    simp only [hder _ _ hx]
    rfl
  refine ⟨hu, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hxT : inner ℝ (T x) n < b := hTlt x hx
    have hfluxD (i : Fin d) : DifferentiableAt ℝ (flux (adjoint A) w i) (T x) := by
      apply ContDiffAt.differentiableAt (n := ∞) _ (by simp)
      apply contDiffAt_euclidean.mpr
      intro α
      change ContDiffAt ℝ ∞ (fun y => ∑ j, ∑ γ, adjoint A y i j α γ * derivCoord j w y γ) (T x)
      exact ContDiffAt.sum fun j _ => ContDiffAt.sum fun γ _ =>
        (hA.2 i j α γ).contDiffAt.mul (contDiffAt_euclidean.mp
          (((smoothNear_at hw (show T x ∈ {x | inner ℝ x n ≤ b} from hxT.le)).fderiv_right (by simp)).clm_apply contDiffAt_const) γ)
    have hdiv (i : Fin d) :
        derivCoord i (flux (oscillating (adjoint A) ε) u i) x =
          ε⁻¹ • derivCoord i (flux (adjoint A) w i) (T x) := by
      have he : flux (oscillating (adjoint A) ε) u i =ᶠ[𝓝 x] (flux (adjoint A) w i ∘ T) := by
        filter_upwards [(isOpen_lt (continuous_id.inner continuous_const) continuous_const).mem_nhds hx]
          with y hy
        exact hflux i y hy.le
      have hd := (hfluxD i).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul ε⁻¹)
      rw [derivCoord, (hd.congr_of_eventuallyEq he).fderiv]
      simp [derivCoord]
    have hwe : ellipticOp (adjoint A) w (T x) = 0 := by
      simpa only [add_zero, hv.2.1 _ _ (sub_pos.mpr hxT), neg_zero] using hOp (T x) hxT
    change ellipticOp (oscillating (adjoint A) ε) u x = 0
    calc
      _ = ε⁻¹ • ellipticOp (adjoint A) w (T x) := by
        simp only [ellipticOp, hdiv, Finset.smul_sum, smul_neg]
      _ = 0 := by rw [hwe, smul_zero]
  · intro x hx
    have hxa : inner ℝ x n = a :=
      frontier_lt_subset_eq (continuous_id.inner continuous_const) continuous_const hx
    have hxT : inner ℝ (T x) n = b := by rw [hnT, hxa]
    have hf : (∑ i, n i • flux (adjoint A) w i (T x)) = neumannLiftDatum A H χ n k β (T x) := by
      simpa only [conormal, add_zero, hv.2.2.2.2.2.2 (T x)] using (htrace (T x) hxT).2
    apply PiLp.ext
    intro α
    change (∑ i, n i • fluxRow
        (flatTotalDefect (adjoint A) (fun i j => (H j i).transpose) χ ε k β u) i x) α = 0
    have hα := congrArg (fun y : Value m => y α) hf
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      neumannLiftDatum, vec, WithLp.ofLp_toLp] at hα
    simp only [fluxRow, flatTotalDefect, fluxDefect, vec, WithLp.ofLp_sum, Finset.sum_apply,
      WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, PiLp.add_apply,
      Matrix.transpose_apply, hflux _ _ hxa.le]
    simp only [T, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hα ⊢
    linarith
  · intro j hj x hx
    have hDiffGrad : ContDiffAt ℝ (j : ℕ) (fderiv ℝ u) x :=
      (smoothNear_at hu hx).fderiv_right (by simp)
    change ε ^ j * ‖iteratedFDeriv ℝ j (stack ∘ fderiv ℝ u) x‖ ≤ C
    refine (mul_le_mul_of_nonneg_left (stack.norm_iteratedFDeriv_comp_left hDiffGrad le_rfl)
      (pow_nonneg hε.le _)).trans ?_
    rw [norm_iteratedFDeriv_fderiv, ← mul_left_comm, scaleFDeriv w hε j x (smoothNear_at hw (hTle x (hc x hx)))]
    have hbound := hjets' j (T x) (hTle x (hc x hx))
    have hs : (∑ i, ‖iteratedFDeriv ℝ j (liftDeriv n i v) (z (T x))‖) ≤ (d : ℝ) * M := by
      simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ =>
        hjets j hj i (z (T x)).1 (z (T x)).2 (sub_nonneg.mpr (hTle x (hc x hx)))
    calc
      _ ≤ ‖stack (d := d) (m := m)‖ * ((d : ℝ) * ((d : ℝ) * M)) := by
        exact mul_le_mul_of_nonneg_left (hbound.trans
          (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _))) (norm_nonneg _)
      _ ≤ C := by dsimp [C]; nlinarith [show 0 ≤ (d : ℝ) ^ 2 * M by positivity]
  · intro x hx
    have hxt : inner ℝ (T x) n < b := hTlt x hx
    let t := b - inner ℝ (T x) n
    have ht : 0 < t := sub_pos.mpr hxt
    have hdep : inner ℝ n (p - x) = ε * t := by
      dsimp [t, b, a]
      rw [hnT, ← mul_sub, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul, inner_sub_right,
        real_inner_comm n p, real_inner_comm n x]
    have hsum : ∑ i, ‖iteratedFDeriv ℝ 0 (liftDeriv n i v) (z (T x))‖ ≤
        (d : ℝ) * (M / (1 + t)) := by
      simpa only [norm_iteratedFDeriv_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) fun i _ =>
          hdepth i (z (T x)).1 t ht.le
    have hbound := hjets' 0 (T x) hxt.le
    have hscaled := scaleFDeriv w hε 0 x (smoothNear_at hw (show T x ∈ {x | inner ℝ x n ≤ b} from hxt.le))
    change ε ^ 0 * ‖iteratedFDeriv ℝ 1 u x‖ = ‖iteratedFDeriv ℝ 1 w (T x)‖ at hscaled
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_one] at hscaled
    change ‖iteratedFDeriv ℝ 1 w (T x)‖ ≤ _ at hbound
    rw [norm_iteratedFDeriv_one] at hbound
    calc
      ‖gradVec u x‖ ≤ ‖stack (d := d) (m := m)‖ * ‖fderiv ℝ u x‖ := stack.le_opNorm _
      _ ≤ ‖stack (d := d) (m := m)‖ * ((d : ℝ) * ((d : ℝ) * (M / (1 + t)))) := by
        rw [hscaled]
        exact mul_le_mul_of_nonneg_left (hbound.trans
          (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))) (norm_nonneg (stack (d := d) (m := m)))
      _ ≤ C * (ε / inner ℝ n (p - x)) := by
        rw [hdep, div_mul_eq_div_div, div_self hε.ne', one_div]
        have hrec : (1 + t)⁻¹ ≤ t⁻¹ := inv_anti₀ ht (by linarith)
        calc
          _ ≤ ‖stack (d := d) (m := m)‖ * ((d : ℝ) * ((d : ℝ) * (M / t))) := by
            simp only [div_eq_mul_inv]
            gcongr
          _ ≤ _ := by
            dsimp [C]
            simp only [div_eq_mul_inv]
            have hn₀ : 0 ≤ (d : ℝ) ^ 2 * M * t⁻¹ := by positivity
            nlinarith

public theorem layersBound {A : Coeff d m} {H : Tensor d m} {χ χstar : Corrector d m}
    {Φ : FluxPotential d m} {ell : ℝ} (hd : 2 ≤ d)
    (hEll : Elliptic ell A) (hA : SmoothCoefficients A) (hc : HasCells A χ χstar H)
    (hΦ : HasFluxPotential (adjoint A) (fun i j => (H j i).transpose) χstar Φ)
    (finite : RateCoefficientFinite.Stmt) (energy : LiftHomogeneousEnergy.Stmt)
    (slab : LiftGradSlab.Stmt) (depth : LiftNeumannGradient.Stmt) (K : ℕ) :
    ∃ M > 0, ∀ n V, NeumannLayers A H χstar n V → ∀ k β,
      (∀ j ≤ K, ∀ i θ t, 0 ≤ t →
        ‖iteratedFDeriv ℝ j (liftDeriv n i (V k β)) (θ, t)‖ ≤ M) ∧
      (∀ i θ t, 0 ≤ t → ‖liftDeriv n i (V k β) (θ, t)‖ ≤ M / (1 + t)) := by
  classical
  let R := K + d + 4
  have hadj := CellAdjointCoefficients.proof d m ell A
  have hAa := hadj.2.1 hA
  obtain ⟨Ac, hAc, hcoef⟩ := finite (adjoint A) (R + d + 4) hAa
  have hcoef' (s : ℕ) (hs : s ≤ R + d + 4) : CoefficientBound s Ac (adjoint A) :=
    fun j hj => hcoef j (hj.trans hs)
  let f (l : (Fin d × Fin d) × (Fin d × Fin m)) (θ : Point d) :=
    (-1 / 2 : ℝ) • Φ l.1.2 l.1.1 l.2.1 l.2.2 θ
  have hf (l) : TorusSmooth (f l) :=
    ⟨(hΦ.1 l.1.2 l.1.1 l.2.1 l.2.2).1.const_smul _,
      fun θ z => congrArg ((-1 / 2 : ℝ) • ·) ((hΦ.1 l.1.2 l.1.1 l.2.1 l.2.2).2.1 θ z)⟩
  choose B hB Bd using fun l => (TorusSmoothData.proof d (f l) (hf l)).2 R
  let B₀ := 1 + ∑ l, B l
  have hB₀ : 0 < B₀ := by
    dsimp [B₀]
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun l _ => hB l)
  have hjet {r : ℕ} (hr : r ≤ R) (l) : TorusSmooth (f l) ∧ CellJetBound r B₀ (f l) := by
    refine ⟨hf l, fun w hw θ => (Bd l w (hw.trans hr) θ).trans ?_⟩
    exact (Finset.single_le_sum (fun l _ => hB l) (Finset.mem_univ l)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hΦ' : HasFluxPotential (adjoint A) (effective (adjoint A) χstar) χstar Φ := by
    have hH := hc.2.2.2.2.2.2.2.1
    have he : effective (adjoint A) χstar = (fun i j => (H j i).transpose) :=
      congrFun hH (0 : Point d)
    rw [he]
    exact hΦ
  have hdatum (n : Point d) (k : Fin d) (β : Fin m) :
      liftTangentDatum n (fun i j => f ((i, j), (k, β))) = neumannLiftDatum A H χstar n k β := by
    funext θ
    rw [CellNeumannLiftDatum.proof d m A χ χstar H Φ hc hΦ' n θ k β]
    simp only [liftTangentDatum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hdΦ := ((hΦ.1 j i k β).1.differentiable (by simp) θ).hasFDerivAt
    change (fderiv ℝ (fun y => (-1 / 2 : ℝ) • Φ j i k β y) θ) _ = _
    have he : HasFDerivAt (fun y => (-1 / 2 : ℝ) • Φ j i k β y) _ θ :=
      hdΦ.const_smul (-1 / 2 : ℝ)
    rw [he.fderiv, smul_apply]
  obtain ⟨Cd, hCd, hdepth⟩ := depth d hd m ell Ac hEll.1 hAc.le
  choose Cs hCs hslab using fun j => slab d j m
  choose Ce hCe henergy using fun j : ℕ => energy d (j + d + 3) hd m ell Ac hEll.1 hAc.le
  let M := Cd * B₀ + ∑ j ∈ Finset.range (K + 1), Cs j * (Ce j * B₀)
  have hnneg j : 0 ≤ Cs j * (Ce j * B₀) := by have := hCs j; have := hCe j; positivity
  have hsum : 0 ≤ ∑ j ∈ Finset.range (K + 1), Cs j * (Ce j * B₀) :=
    Finset.sum_nonneg fun j _ => hnneg j
  refine ⟨M, add_pos_of_pos_of_nonneg (mul_pos hCd hB₀) hsum, ?_⟩
  intro n V hV k β
  have hv := (hV.2 k β).1
  have hv' : NeumannLift (adjoint A) n (liftTangentDatum n (fun i j => f ((i, j), (k, β))))
      (V k β) := hdatum n k β ▸ hv
  refine ⟨?_, ?_⟩
  · intro j hj i θ t ht
    have he := (henergy j _ (hadj.1 hEll) hAa (hcoef' _ (by omega)) n hV.1.1).2 hV.1
      _ _ B₀ (fun i j' => hjet (by dsimp [R]; omega) ((i, j'), (k, β))) hv'
    calc
      _ ≤ Cs j * liftGradJet n (V k β) (j + d + 3) := (hslab j n (V k β) hv.1).1 i θ t ht
      _ ≤ Cs j * (Ce j * B₀) := mul_le_mul_of_nonneg_left he (hCs j).le
      _ ≤ ∑ j ∈ Finset.range (K + 1), Cs j * (Ce j * B₀) :=
        Finset.single_le_sum (fun i _ => hnneg i) (Finset.mem_range.mpr (by omega))
      _ ≤ M := le_add_of_nonneg_left (mul_pos hCd hB₀).le
  · intro i θ t ht
    refine (hdepth _ (hadj.1 hEll) hAa (hcoef' _ (by dsimp [R]; omega)) n hV.1
      _ _ B₀ (fun i j => hjet (by dsimp [R]; omega) ((i, j), (k, β))) hv' i θ t ht).trans ?_
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right hsum) (by linarith)


private theorem tangent_inner (n : Point d) (i j : Fin d) :
    inner ℝ n (tangent n i j) = 0 := by
  simp [tangent, basis, inner_sub_right, real_inner_smul_right, EuclideanSpace.inner_single_right]
  ring

private theorem tangent_norm {n : Point d} (hn : ‖n‖ = 1) (i j : Fin d) :
    ‖tangent n i j‖ ≤ 2 := by
  have hb (i : Fin d) : |n i| ≤ 1 := (PiLp.norm_apply_le n i).trans_eq hn
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs, basis, PiLp.norm_single, norm_one, mul_one]
  linarith [hb i, hb j]

private theorem trace_liftDeriv {n : Point d} {v : LiftFunction d m} (hv : LiftClass n v)
    (i : Fin d) (j : ℕ) (θ : Point d) :
    ‖iteratedFDeriv ℝ j (fun y => liftDeriv n i v (y, 0)) θ‖ ≤
      ‖iteratedFDeriv ℝ j (liftDeriv n i v) (θ, 0)‖ := by
  let e := ContinuousLinearMap.inl ℝ (Point d) ℝ
  have he : ‖e‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖(x, (0 : ℝ))‖ ≤ _
    simp
  obtain ⟨U, hU, hsub, hsm⟩ := smoothNear_direction hv.1 (project n (basis i), -n i)
  change ContDiffOn ℝ ∞ (liftDeriv n i v) U at hsm
  have hx : e θ ∈ U := hsub (show (θ, (0 : ℝ)) ∈ cylinder d from (le_rfl : (0 : ℝ) ≤ 0))
  change ‖iteratedFDeriv ℝ j (liftDeriv n i v ∘ e) θ‖ ≤ _
  have hpre : IsOpen (e ⁻¹' U) := e.continuous.isOpen_preimage _ hU
  rw [← iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := liftDeriv n i v ∘ e) j hpre
    (show θ ∈ e ⁻¹' U from hx),
    e.iteratedFDerivWithin_comp_right hsm hU.uniqueDiffOn hpre.uniqueDiffOn hx (by simp),
    iteratedFDerivWithin_of_isOpen j hU hx]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) he)

public theorem finiteJets {ι : Type*} [Fintype ι] (K : ℕ) (f : ι → Field d m)
    (hf : ∀ a, TorusSmooth (f a)) :
    ∃ C ≥ 0, ∀ a j, j ≤ K → ∀ θ, ‖iteratedFDeriv ℝ j (f a) θ‖ ≤ C := by
  classical
  have hb (a : ι) (j : Fin (K + 1)) : ∃ B ≥ 0, ∀ θ,
      ‖iteratedFDeriv ℝ (j : ℕ) (f a) θ‖ ≤ B := by
    have hp : Periodic (iteratedFDeriv ℝ (j : ℕ) (f a)) := by
      intro θ z
      rw [← iteratedFDeriv_comp_add_right, show (fun y => f a (y + lattice z)) = f a from
        funext fun y => (hf a).2 y z]
    obtain ⟨B, hB, bound⟩ := (TorusSmoothData.proof d _
      ⟨(hf a).1.iteratedFDeriv_right (by simp), hp⟩).2 0
    exact ⟨B, hB, fun θ => bound [] (by simp) θ⟩
  choose B hB bound using hb
  let C := ∑ a, ∑ j, B a j
  refine ⟨C, Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun j _ => hB a j, ?_⟩
  intro a j hj θ
  let t : Fin (K + 1) := ⟨j, by omega⟩
  exact (bound a t θ).trans ((Finset.single_le_sum (fun i _ => hB a i) (Finset.mem_univ t)).trans
    (Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun i _ => hB l i) (Finset.mem_univ a)))

@[expose] public def column (χ : Corrector d m) (V : CylinderCorrector d m) (n : Point d)
    (k : Fin d) (β : Fin m) (i j : Fin d) (θ : Point d) : Value m :=
  fderiv ℝ (fun y => affine k β y + χ k β y + V k β (y, 0)) θ (tangent n i j)

public theorem columnJets {A : Coeff d m} {H : Tensor d m} {χ : Corrector d m}
    {V : CylinderCorrector d m} {n : Point d} {K : ℕ} {Bc M : ℝ}
    (hχ : IsCorrector (adjoint A) χ) (hV : NeumannLayers A H χ n V)
    (_hBc : 0 ≤ Bc) (_hM : 0 ≤ M)
    (hc : ∀ k β j, j ≤ K + 1 → ∀ θ, ‖iteratedFDeriv ℝ j (χ k β) θ‖ ≤ Bc)
    (hl : ∀ k β j, j ≤ K → ∀ i θ t, 0 ≤ t →
      ‖iteratedFDeriv ℝ j (liftDeriv n i (V k β)) (θ, t)‖ ≤ M)
    (k : Fin d) (β : Fin m) (i j : Fin d) :
    TorusSmooth (column χ V n k β i j) ∧
    ∀ l ≤ K, ∀ θ, ‖iteratedFDeriv ℝ l (column χ V n k β i j) θ‖ ≤ 2 + 2 * Bc + 2 * M := by
  let v := V k β
  let I := ContinuousLinearMap.inl ℝ (Point d) ℝ
  let t := tangent n i j
  let aff := (EuclideanSpace.proj (𝕜 := ℝ) k).smulRight (basis β)
  have hv := (hV.2 k β).1.1
  have htrace : TorusSmooth (v ∘ I) := by
    refine ⟨contDiff_iff_contDiffAt.mpr (fun θ => ?_), ?_⟩
    · exact (smoothNear_at hv.1 (show (θ, (0 : ℝ)) ∈ cylinder d from (le_rfl : (0 : ℝ) ≤ 0))).comp θ I.contDiff.contDiffAt
    · intro θ z
      exact hv.2.1 0 le_rfl θ z
  have hχs := (hχ k β).1
  have hperiodic {f : Field d m} (hf : Periodic f) : Periodic (fderiv ℝ f) := by
    intro θ z
    rw [← fderiv_comp_add_right, show (fun y => f (y + lattice z)) = f from funext fun y => hf y z]
  have hd (θ : Point d) :
      column χ V n k β i j θ = aff t + fderiv ℝ (χ k β) θ t + fderiv ℝ (v ∘ I) θ t := by
    unfold column
    change fderiv ℝ (fun y => aff y + χ k β y + (v ∘ I) y) θ t = _
    rw [fderiv_fun_add, fderiv_fun_add, aff.fderiv]
    · rfl
    · exact aff.differentiableAt
    · exact hχs.differentiable (by simp) θ
    · exact aff.differentiableAt.add (hχs.differentiable (by simp) θ)
    · exact htrace.1.differentiable (by simp) θ
  have hlift θ : fderiv ℝ (v ∘ I) θ t =
      n i • liftDeriv n j v (θ, 0) - n j • liftDeriv n i v (θ, 0) := by
    have he := ((smoothNear_at hv.1 (show (θ, (0 : ℝ)) ∈ cylinder d from (le_rfl : (0 : ℝ) ≤ 0))).differentiableAt
      (by simp)).hasFDerivAt.comp θ I.hasFDerivAt
    rw [he.fderiv]
    have ht : liftDirection n t = (t, 0) := by
      have ht0 : inner ℝ n t = 0 := tangent_inner n i j
      simp [liftDirection, project, ht0, show inner ℝ t n = 0 from (real_inner_comm n t).trans ht0]
    have ht' : n i • liftDirection n (basis j) - n j • liftDirection n (basis i) =
        liftDirection n t := by
      rw [liftDirection_basis, liftDirection_basis, ht]
      apply Prod.ext
      · change n i • project n (basis j) - n j • project n (basis i) = t
        simp only [project, basis, EuclideanSpace.inner_single_right, smul_sub, smul_smul]
        dsimp [t, tangent, basis]
        simp only [conj_trivial, one_mul]
        rw [mul_comm (n j) (n i)]
        abel
      · change n i * -n j - n j * -n i = 0
        ring
    change fderiv ℝ v (θ, 0) (t, 0) = _
    rw [← ht, ← ht', map_sub, map_smul, map_smul, liftDirection_basis, liftDirection_basis]
    rfl
  have hsχ : ContDiff ℝ ∞ (fun θ => fderiv ℝ (χ k β) θ t) :=
    (hχs.fderiv_right (by simp)).clm_apply contDiff_const
  have hsv : ContDiff ℝ ∞ (fun θ => fderiv ℝ (v ∘ I) θ t) :=
    (htrace.1.fderiv_right (by simp)).clm_apply contDiff_const
  have hsl (i : Fin d) : ContDiff ℝ ∞ (fun θ => liftDeriv n i v (θ, 0)) := by
    obtain ⟨U, hU, hsub, hsm⟩ := smoothNear_direction hv.1 (project n (basis i), -n i)
    exact contDiff_iff_contDiffAt.mpr fun θ =>
      (hsm.contDiffAt (hU.mem_nhds (hsub (show (θ, (0 : ℝ)) ∈ cylinder d from (le_rfl : (0 : ℝ) ≤ 0))))).comp θ
        I.contDiff.contDiffAt
  rw [funext hd]
  refine ⟨⟨(contDiff_const.add hsχ).add hsv, ?_⟩, ?_⟩
  · intro θ z
    dsimp only
    rw [hperiodic (hχ k β).2.1 θ z, hperiodic htrace.2 θ z]
  · intro l hlj θ
    have hn := hV.1.1
    have hni (l : Fin d) : |n l| ≤ 1 := (PiLp.norm_apply_le n l).trans_eq hn
    have ha : ‖iteratedFDeriv ℝ l (fun _ : Point d => aff t) θ‖ ≤ 2 := by
      cases l with
      | zero =>
        simp only [norm_iteratedFDeriv_zero]
        change ‖t k • basis β‖ ≤ _
        simpa [norm_smul, basis, PiLp.norm_single] using (PiLp.norm_apply_le t k).trans (tangent_norm hn i j)
      | succ l =>
        simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l)]
    have hχb : ‖iteratedFDeriv ℝ l (fun θ => fderiv ℝ (χ k β) θ t) θ‖ ≤ 2 * Bc := by
      refine (norm_iteratedFDeriv_clm_apply_const ((hχs.fderiv_right (by simp) :
        ContDiff ℝ ∞ (fderiv ℝ (χ k β))).contDiffAt) (by simp)).trans ?_
      rw [norm_iteratedFDeriv_fderiv]
      exact mul_le_mul (tangent_norm hn i j) (hc k β (l + 1) (by omega) θ) (norm_nonneg _) (by norm_num)
    have hterm (a b : Fin d) :
        ‖iteratedFDeriv ℝ l (fun θ => n a • liftDeriv n b v (θ, 0)) θ‖ ≤ M := by
      rw [iteratedFDeriv_const_smul_apply' ((hsl b).of_le (by simp)).contDiffAt, norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hni a)).trans
        ((trace_liftDeriv hv b l θ).trans (hl k β l hlj b θ 0 le_rfl))
    have hvb : ‖iteratedFDeriv ℝ l (fun θ => fderiv ℝ (v ∘ I) θ t) θ‖ ≤ 2 * M := by
      rw [funext hlift]
      change ‖iteratedFDeriv ℝ l ((fun θ => n i • liftDeriv n j v (θ, 0)) -
        (fun θ => n j • liftDeriv n i v (θ, 0))) θ‖ ≤ _
      rw [iteratedFDeriv_sub_apply
        (((hsl j).const_smul (n i)).of_le (by simp)).contDiffAt
        (((hsl i).const_smul (n j)).of_le (by simp)).contDiffAt]
      exact (norm_sub_le _ _).trans ((add_le_add (hterm i j) (hterm j i)).trans_eq (by ring))
    change ‖iteratedFDeriv ℝ l (((fun _ : Point d => aff t) +
      (fun θ => fderiv ℝ (χ k β) θ t)) + (fun θ => fderiv ℝ (v ∘ I) θ t)) θ‖ ≤ _
    have hsum : ContDiff ℝ ∞ ((fun _ : Point d => aff t) +
      (fun θ => fderiv ℝ (χ k β) θ t)) := contDiff_const.add hsχ
    rw [iteratedFDeriv_add_apply ((hsum.of_le (by simp)).contDiffAt)
        ((hsv.of_le (by simp)).contDiffAt),
      iteratedFDeriv_add_apply contDiffAt_const ((hsχ.of_le (by simp)).contDiffAt)]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ha hχb)) hvb)


private theorem scalarJet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Point d → E} (h : ContDiff ℝ ∞ u) (π : E →L[ℝ] ℝ) (hπ : ‖π‖ ≤ 1)
    (j : ℕ) (θ : Point d) :
    ‖iteratedFDeriv ℝ j (π ∘ u) θ‖ ≤ ‖iteratedFDeriv ℝ j u θ‖ :=
  (π.norm_iteratedFDeriv_comp_left h.contDiffAt (by simp)).trans
    (mul_le_of_le_one_left (norm_nonneg _) hπ)

public theorem projNorm {ι : Type*} [Fintype ι] (i : ι) :
    ‖(EuclideanSpace.proj (𝕜 := ℝ) i : Vec ι →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    simpa using PiLp.norm_apply_le x i

private theorem prodSumJets {ι : Type*} [Fintype ι] (K : ℕ) (f g : ι → Point d → ℝ)
    {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hf : ∀ i, TorusSmooth (f i)) (hg : ∀ i, TorusSmooth (g i))
    (hfb : ∀ i j, j ≤ K → ∀ θ, ‖iteratedFDeriv ℝ j (f i) θ‖ ≤ B)
    (hgb : ∀ i j, j ≤ K → ∀ θ, ‖iteratedFDeriv ℝ j (g i) θ‖ ≤ D) :
    let u := fun θ => ∑ i, f i θ * g i θ
    TorusSmooth u ∧ ∀ j ≤ K, ∀ θ,
      ‖iteratedFDeriv ℝ j u θ‖ ≤ (Fintype.card ι : ℝ) * (2 ^ K * B * D) := by
  refine ⟨⟨ContDiff.sum fun i _ => (hf i).1.mul (hg i).1, ?_⟩, ?_⟩
  · intro θ z
    exact Finset.sum_congr rfl fun i _ => by rw [(hf i).2 θ z, (hg i).2 θ z]
  intro j hj θ
  rw [iteratedFDeriv_fun_sum_apply (fun i _ => (((hf i).1.mul (hg i).1).of_le (by simp)).contDiffAt)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : ι, (2 ^ K * B * D) := by
      apply Finset.sum_le_sum
      intro i _
      refine (norm_iteratedFDeriv_mul_le (hf i).1 (hg i).1 θ (by simp)).trans ?_
      calc
        _ ≤ ∑ l ∈ Finset.range (j + 1), (j.choose l : ℝ) * B * D := by
          apply Finset.sum_le_sum
          intro l hl
          have := Finset.mem_range.mp hl
          gcongr
          · exact hfb i l (by omega) θ
          · exact hgb i (j - l) (by omega) θ
        _ = 2 ^ j * B * D := by
          simp only [← Finset.sum_mul]
          congr 2
          exact_mod_cast Nat.sum_range_choose j
        _ ≤ _ := by gcongr; norm_num
    _ = _ := by simp [nsmul_eq_mul]

public theorem sumAbs {ι : Type*} [Fintype ι] {f : ι → ℝ} {B : ℝ}
    (h : ∀ i, |f i| ≤ B) : |∑ i, f i| ≤ (Fintype.card ι : ℝ) * B :=
  (Finset.abs_sum_le_sum_abs _ _).trans (by
    simpa [nsmul_eq_mul] using (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i))

public theorem prefactorBound (H : Tensor d m)
    (hH : ∀ n, ‖n‖ = 1 → IsUnit (normalBlock H n).det) :
    ∃ C > 0, ∀ n : Point d, ‖n‖ = 1 → ∀ j α β,
      |neumannPrefactor H n j α β| ≤ C := by
  classical
  let S := Metric.sphere (0 : Point d) 1
  have hS : IsCompact S := isCompact_sphere _ _
  have hn (n) (hn : n ∈ S) : ‖n‖ = 1 := by simpa [S, Metric.mem_sphere] using hn
  have hnB : Continuous (normalBlock H) := by
    apply continuous_matrix
    intro α β
    change Continuous (fun n : Point d => ∑ i, ∑ j, n i * H i j α β * n j)
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul continuous_const).mul
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous)
  have hp (j : Fin d) : ContinuousOn (fun n => neumannPrefactor H n j) S := by
    intro n hns
    have hA : Continuous (fun n : Point d => ∑ i, n i • H j i) := by
      exact continuous_finsetSum _ fun i _ => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.smul continuous_const
    have hi : ContinuousAt (fun n : Point d => (normalBlock H n)⁻¹) n := by
      apply ContinuousAt.comp (f := normalBlock H) _ hnB.continuousAt
      apply continuousAt_matrix_inv
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp (hH n (hn n hns)))
    have hh : Continuous (fun q : Block m × Block m => q.1 * q.2) :=
      continuous_fst.matrix_mul continuous_snd
    exact (hh.continuousAt.comp (hA.continuousAt.prodMk hi)).continuousWithinAt
  have hb (a : Fin d × Fin m × Fin m) : ∃ B ≥ 0, ∀ n : Point d, n ∈ S →
      |neumannPrefactor H n a.1 a.2.1 a.2.2| ≤ B := by
    have hc := ((continuous_apply a.2.2).comp (continuous_apply a.2.1)).comp_continuousOn (hp a.1)
    obtain ⟨B, hB⟩ := (hS.image_of_continuousOn hc).isBounded.exists_norm_le
    exact ⟨max B 0, le_max_right _ _, fun n hn => (hB _ ⟨n, hn, rfl⟩).trans (le_max_left _ _)⟩
  choose B hB hb using hb
  have hs : 0 ≤ ∑ a, B a := Finset.sum_nonneg fun a _ => hB a
  refine ⟨1 + ∑ a, B a, by positivity, ?_⟩
  intro n hn' j α β
  have hns : n ∈ S := by simpa [S, Metric.mem_sphere] using hn'
  exact (hb (j, α, β) n hns).trans ((Finset.single_le_sum (fun a _ => hB a)
    (Finset.mem_univ (j, α, β))).trans (le_add_of_nonneg_left zero_le_one))


public theorem projectedPhase (Ω : Domain d) {p y : Point d} {r a L ε : ℝ}
    {E : Point (d - 1) →ₗᵢ[ℝ] Point d} {h : Point (d - 1) → ℝ}
    (hp : p ∈ boundary Ω) (hr : 0 < r) (ha : 0 < a) (har : 3 * a ≤ r)
    (hL : 0 ≤ L) (hε : 0 < ε)
    (hg : BoundaryGraph Ω.interior p (Ω.normal p) r E h)
    (hj : ∀ z ∈ Metric.ball 0 r, ‖iteratedFDeriv ℝ 2 h z‖ ≤ L)
    (hy : y ∈ boundary Ω ∩ Metric.ball p (3 * a)) :
    let yp := p + project (Ω.normal p) (y - p)
    inner ℝ yp (Ω.normal p) = inner ℝ p (Ω.normal p) ∧
    dist (ε⁻¹ • y) (ε⁻¹ • yp) ≤ (9 * L / 2) * (a ^ 2 / ε) := by
  let n := Ω.normal p
  let G := dioGraphPoint p n E h
  have hgeo := DioGraphGeometry.proof Ω p r L E h hp hr hL hg hj
  obtain ⟨z, hz, rfl⟩ := hgeo.1 (3 * a) (by positivity) har hy
  have hEt : inner ℝ (E z) n = 0 := by
    have he : E z ∈ (LinearMap.range E.toLinearMap : Set (Point d)) := ⟨z, rfl⟩
    rw [hg.2.1] at he
    exact he
  have hnn : inner ℝ n n = 1 := by rw [real_inner_self_eq_norm_sq, hg.1]; norm_num
  have hproj : project n (G z - p) = E z := by
    rw [show G z - p = E z - h z • n by simp [G, dioGraphPoint, add_sub_assoc]]
    have he : inner ℝ n (E z) = 0 := (real_inner_comm _ _).trans hEt
    rw [project, inner_sub_right, real_inner_smul_right, he, hnn, mul_one, zero_sub, neg_smul, sub_neg_eq_add, sub_add_cancel]
  change inner ℝ (p + project n (G z - p)) n = inner ℝ p n ∧ _
  rw [hproj]
  refine ⟨by simp [inner_add_left, hEt], ?_⟩
  rw [dist_eq_norm]
  have hz' := Metric.ball_subset_ball har hz
  have hh := (hgeo.2.2 z hz' ε hε).1
  refine hh.trans ?_
  rw [Metric.mem_ball, dist_zero_right] at hz
  calc
    _ ≤ L * (3 * a) ^ 2 / (2 * ε) := by gcongr
    _ = _ := by ring

public theorem normalModulus (Ω : Domain d) (r L : ℝ)
    (hr : 0 < r) (hL : 0 ≤ L)
    (charts : ∀ p ∈ boundary Ω, ∃ E h, BoundaryGraph Ω.interior p (Ω.normal p) r E h ∧
      (∀ j ≤ 2, ∀ z ∈ Metric.ball 0 r, ‖iteratedFDeriv ℝ j h z‖ ≤ L)) :
    ∃ C ≥ 0, ∀ p ∈ boundary Ω, ∀ x ∈ boundary Ω,
      ‖Ω.normal x - Ω.normal p‖ ≤ C * dist x p := by
  have hc : IsCompact (boundary Ω) :=
    Ω.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨u, hu, he⟩ := extendSmooth hc Ω.smoothNormal
  obtain ⟨M, hM⟩ := (hc.image_of_continuousOn
    (hu.continuous_fderiv (by simp)).continuousOn).isBounded.exists_norm_le
  obtain ⟨B, hB⟩ := (hc.image_of_continuousOn hu.continuous.continuousOn).isBounded.exists_norm_le
  let D := max 0 (max M B)
  have hD : 0 ≤ D := le_max_left _ _
  refine ⟨(1 + L + 2 / r) * D, by positivity, ?_⟩
  intro p hp x hx
  obtain ⟨E, h, hg, hj⟩ := charts p hp
  have h := slowSlice Ω hp hr hL hD hg (hj 2 le_rfl) (hj 1 (by norm_num)) hu
    (fun y hy => ⟨(hB _ ⟨y, hy, rfl⟩).trans ((le_max_right M B).trans (le_max_right _ _)),
      (hM _ ⟨y, hy, rfl⟩).trans ((le_max_left M B).trans (le_max_right _ _))⟩) x hx
  rw [(he x hx).eq_of_nhds, (he p hp).eq_of_nhds]
  exact h

public theorem effectiveLp (Ω : Domain d) (hd : 2 ≤ d)
    {gbar : Point d → Vec (NeumannIndex d m)} (hg : MemLp gbar ⊤ (surface Ω))
    (k : Fin d) (β : Fin m) :
    MemLp (fun x => rateEffectiveN Ω gbar k x β) ⊤ (surface Ω) := by
  have hn : ContinuousOn Ω.normal (boundary Ω) := by
    obtain ⟨U, _, hsub, h⟩ := Ω.smoothNormal
    exact h.continuousOn.mono hsub
  change MemLp (fun x => ∑ j, Ω.normal x j * gbar x (j, k, β)) ⊤ (surface Ω)
  apply memLp_finsetSum
  intro j _
  exact (traceLp Ω hd ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn hn) ⊤).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) (j, k, β)).comp_memLp' hg)

public theorem microscopicCont (Ω : Domain d) {U : Corrector d m}
    (hU : ∀ k β, SmoothNear (closure Ω.interior) (U k β))
    {g : BoundaryInput d (NeumannIndex d m)} (hg : SmoothDatum g) (ε : ℝ)
    (k : Fin d) (β : Fin m) :
    ContinuousOn (fun x => ∑ i, ∑ j, ∑ α, g (x, ε⁻¹ • x) (i, j, α) *
      (fderiv ℝ (U k β) x (tangent (Ω.normal x) i j)) α) (boundary Ω) := by
  have hn : ContinuousOn Ω.normal (boundary Ω) := by
    obtain ⟨U, _, hsub, h⟩ := Ω.smoothNormal
    exact h.continuousOn.mono hsub
  obtain ⟨S, hS, hsub, hsm⟩ := hU k β
  have hd : ContinuousOn (fderiv ℝ (U k β)) (boundary Ω) :=
    (hsm.continuousOn_fderiv_of_isOpen hS (by simp)).mono (frontier_subset_closure.trans hsub)
  apply continuousOn_finsetSum
  intro i _
  apply continuousOn_finsetSum
  intro j _
  apply continuousOn_finsetSum
  intro α _
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (i, j, α)).continuous.comp
    (hg.1.continuous.comp (continuous_id.prodMk (continuous_const_smul _)))).continuousOn.mul
    ((EuclideanSpace.proj (𝕜 := ℝ) α).continuous.comp_continuousOn
      (hd.clm_apply ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hn).smul
        continuousOn_const).sub (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn hn).smul
        continuousOn_const))))


public theorem fiberJets (Ω : Domain d) {χstar : Corrector d m}
    {Vp : CylinderCorrector d m} {n : Point d} {g : BoundaryInput d (NeumannIndex d m)}
    {k K : ℕ} {Bcol D : ℝ} (hK : k ≤ K) (hBcol : 0 < Bcol)
    (hg : SmoothDatum g) (hD : RateDatumBound Ω k g D)
    (b : Fin d × Fin m) (x : Point d) (hx : x ∈ boundary Ω)
    (hcol : ∀ i j, TorusSmooth (column χstar Vp n b.1 b.2 i j) ∧
      ∀ l ≤ K, ∀ θ, ‖iteratedFDeriv ℝ l (column χstar Vp n b.1 b.2 i j) θ‖ ≤ Bcol) :
      let T := fun θ => neumannMeanIntegrand χstar Vp n (fun θ => g (x, θ)) b.1 θ b.2
      TorusSmooth T ∧ ∀ j ≤ k, ∀ θ, ‖iteratedFDeriv ℝ j T θ‖ ≤ (Fintype.card (NeumannIndex d m) : ℝ) * (2 ^ K * Bcol) * D := by
  let G (a : NeumannIndex d m) (θ : Point d) := g (x, θ) a
  let Q (a : NeumannIndex d m) (θ : Point d) := column χstar Vp n b.1 b.2 a.1 a.2.1 θ a.2.2
  have hG : ∀ a, TorusSmooth (G a) := fun a =>
    ⟨(EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp (hg.1.comp (contDiff_const.prodMk contDiff_id)),
      fun θ z => congrArg (fun x : Vec (NeumannIndex d m) => x a) (hg.2 x θ z)⟩
  have hQ : ∀ a, TorusSmooth (Q a) := fun a =>
    ⟨(EuclideanSpace.proj (𝕜 := ℝ) a.2.2).contDiff.comp (hcol a.1 a.2.1).1.1,
      fun θ z => congrArg (fun x : Value m => x a.2.2) ((hcol a.1 a.2.1).1.2 θ z)⟩
  have hs := prodSumJets k Q G hBcol.le hD.1 hQ hG
    (fun a j hj θ => (scalarJet (hcol a.1 a.2.1).1.1
      (EuclideanSpace.proj (𝕜 := ℝ) a.2.2) (projNorm a.2.2) j θ).trans
      ((hcol a.1 a.2.1).2 j (hj.trans hK) θ))
    (fun a j hj θ => (scalarJet (hg.1.comp (contDiff_const.prodMk contDiff_id))
      (EuclideanSpace.proj (𝕜 := ℝ) a) (projNorm a) j θ).trans ((hD.2 x hx θ).2 j hj))
  have he : (fun θ => neumannMeanIntegrand χstar Vp n (fun θ => g (x, θ)) b.1 θ b.2) =
      fun θ => ∑ a, Q a θ * G a θ := by
    funext θ
    simp only [neumannMeanIntegrand, vec, WithLp.ofLp_toLp, Fintype.sum_prod_type, G, Q, column]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro γ _
    ring
  rw [he]
  refine ⟨hs.1, fun j hj θ => (hs.2 j hj θ).trans ?_⟩
  have hpow : (2 : ℝ) ^ k ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hK
  calc
    _ ≤ (Fintype.card (NeumannIndex d m) : ℝ) * (2 ^ K * Bcol * D) := by have := hD.1; gcongr
    _ = _ := by ring

public theorem columnComparison {ε a L Ccmp Bcol D : ℝ} (hε : 0 < ε)
    (hL : 0 ≤ L) (hCcmp : 0 ≤ Ccmp) (hBcol : 0 ≤ Bcol) (hD : 0 ≤ D)
    (u v w : Fin d → Fin d → Value m) (g : Vec (NeumannIndex d m)) (hg : ‖g‖ ≤ D)
    (hc : ∀ i j, ‖u i j - v i j‖ ≤ Ccmp * (Real.sqrt ε * bdryLog ε + min 1 ((3 * a) ^ 2 / ε)))
    (hv : ∀ i j, ‖v i j - w i j‖ ≤ Bcol * ((9 * L / 2) * (a ^ 2 / ε)))
    (hv₀ : ∀ i j, ‖v i j‖ ≤ Bcol) (hw₀ : ∀ i j, ‖w i j‖ ≤ Bcol) :
    |(∑ c : NeumannIndex d m, g c * u c.1 c.2.1 c.2.2) -
      ∑ c : NeumannIndex d m, g c * w c.1 c.2.1 c.2.2| ≤
        (Fintype.card (NeumannIndex d m) : ℝ) * (9 * Ccmp + Bcol * (2 + 9 * L / 2)) * D *
          (Real.sqrt ε * bdryLog ε + ratePatchWeight ε a) := by
  have hq := capNonneg (a := a) hε
  have hlog : 0 ≤ Real.sqrt ε * bdryLog ε :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by linarith only [inv_nonneg.mpr hε.le]))
  have hcap9 : min 1 ((3 * a) ^ 2 / ε) ≤ 9 * ratePatchWeight ε a := by
    unfold ratePatchWeight
    by_cases h : a ^ 2 / ε ≤ 1
    · rw [min_eq_right h]; exact (min_le_right _ _).trans_eq (by ring)
    · rw [min_eq_left (le_of_not_ge h)]
      exact (min_le_left _ _).trans (by norm_num)
  have hdist i j : ‖v i j - w i j‖ ≤ Bcol * (2 + 9 * L / 2) * ratePatchWeight ε a := by
    unfold ratePatchWeight
    by_cases h : a ^ 2 / ε ≤ 1
    · rw [min_eq_right h]
      exact (hv i j).trans (by nlinarith only [show 0 ≤ Bcol * (a ^ 2 / ε) by positivity])
    · rw [min_eq_left (le_of_not_ge h), mul_one]
      exact (norm_sub_le _ _).trans (by nlinarith only [hv₀ i j, hw₀ i j,
        show 0 ≤ Bcol * (9 * L / 2) from by positivity])
  have htot i j : ‖u i j - w i j‖ ≤
      (9 * Ccmp + Bcol * (2 + 9 * L / 2)) * (Real.sqrt ε * bdryLog ε + ratePatchWeight ε a) := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (v i j) _).trans ?_
    exact (add_le_add (hc i j) (hdist i j)).trans (by
      nlinarith only [mul_le_mul_of_nonneg_left hcap9 hCcmp,
        mul_nonneg hCcmp hlog, mul_nonneg (show 0 ≤ Bcol * (2 + 9 * L / 2) by positivity) hlog])
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  refine (sumAbs (ι := NeumannIndex d m) (B := D * ((9 * Ccmp + Bcol * (2 + 9 * L / 2)) *
    (Real.sqrt ε * bdryLog ε + ratePatchWeight ε a))) (fun i => ?_)).trans_eq ?_
  · rw [abs_mul]
    exact mul_le_mul ((PiLp.norm_apply_le g i).trans hg)
      ((PiLp.norm_apply_le (u i.1 i.2.1 - w i.1 i.2.1) i.2.2).trans (htot i.1 i.2.1)) (abs_nonneg _) hD
  · ring

public theorem microscopicPair (Ω : Domain d) (U : Corrector d m) (φ : Field d m)
    (g : BoundaryInput d (NeumannIndex d m)) (ε : ℝ) (x : Point d) :
    (∑ b : Fin d × Fin m, gradVec φ x b * ∑ c : NeumannIndex d m,
      g (x, ε⁻¹ • x) c * (fderiv ℝ (U b.1 b.2) x (tangent (Ω.normal x) c.1 c.2.1)) c.2.2) =
    inner ℝ (diagonalDatum g ε x) (bdryTangentialCorrected Ω U φ x) := by
  have he : bdryTangentialCorrected Ω U φ x =
      ∑ b : Fin d × Fin m, gradVec φ x b • bdryTangentialArray Ω (U b.1 b.2) x := by
    rw [Fintype.sum_prod_type]
    rfl
  rw [he, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, diagonalDatum, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.smul_apply, smul_eq_mul, bdryTangentialArray, vec]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro b _
  ring


end NeumannAverageAux
end BoundaryLayers
