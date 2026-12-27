/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.Decay.Forced
public import BoundaryLayers.Defs.Expansion.LayerStep
import BoundaryLayers.Proofs.Expansion.Decay.Interior
import BoundaryLayers.Proofs.Expansion.HalfBasics.Solve
import BoundaryLayers.Proofs.Expansion.HalfBasics.Unique
import BoundaryLayers.Proofs.Expansion.HalfBasics.Sup
import BoundaryLayers.Proofs.Expansion.JetCalculus.Conversion
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Homogeneous half-space solutions: bounds of all derivatives without decay in `T`. Expansion paper, Lemma 6.2,
Step 1. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.Decay

variable {d m : ℕ}

/-- The direction of the depth. -/
private abbrev et (d : ℕ) : Point d × ℝ := (0, 1)

/-- The direction of `D_i`. -/
private abbrev vD (ν : Point d) (i : Fin d) : Point d × ℝ := (basis i, -ν i)

private theorem phaseD_eq (ν : Point d) (i : Fin d) (W : LiftFunction d m) :
    phaseD ν i W = dirD (vD ν i) W := rfl

/-- The action of a tensor on a gradient, as a continuous linear map. -/
private def actCLM (B : Tensor d m) (i : Fin d) : (Fin d → Value m) →L[ℝ] Value m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun G => act B G i
      map_add' := fun G G' => by
        ext α
        change ∑ j, ∑ β, B i j α β * (G j β + G' j β) = (∑ j, ∑ β, B i j α β * G j β) +
          ∑ j, ∑ β, B i j α β * G' j β
        simp only [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c G => by
        ext α
        change ∑ j, ∑ β, B i j α β * (c * G j β) = c * ∑ j, ∑ β, B i j α β * G j β
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => by ring }

/-- The flux of `V` in direction `i`. -/
private def fluxD (A : Coeff d m) (ν : Point d) (V : LiftFunction d m) (i : Fin d) : LiftFunction d m :=
  fun z => act (A z.1) (fun j => phaseD ν j V z) i

private theorem contDiffOn_fluxD {A : Coeff d m} (hA : SmoothCoefficients A) (ν : Point d)
    {V : LiftFunction d m} {O : Set (Point d × ℝ)} (hO : IsOpen O) (hV : ContDiffOn ℝ ∞ V O) (i : Fin d) :
    ContDiffOn ℝ ∞ (fluxD A ν V i) O := by
  refine contDiffOn_euclidean.2 fun α => ?_
  change ContDiffOn ℝ ∞ (fun z => ∑ j, ∑ β, A z.1 i j α β * phaseD ν j V z β) O
  refine ContDiffOn.sum fun j _ => ContDiffOn.sum fun β _ => ?_
  refine (((hA.2 i j α β).comp contDiff_fst).contDiffOn).mul ?_
  exact contDiffOn_euclidean.1 (contDiffOn_dirD hO hV (vD ν j)) β

/-- The coefficient does not depend on the depth. -/
private theorem dirD_fluxD {A : Coeff d m} (hA : SmoothCoefficients A) (ν : Point d)
    {V : LiftFunction d m} {O : Set (Point d × ℝ)} (hO : IsOpen O) (hV : ContDiffOn ℝ ∞ V O) (i : Fin d) :
    EqOn (dirD (et d) (fluxD A ν V i)) (fluxD A ν (dirD (et d) V) i) O := by
  intro z hz
  have h1 : DifferentiableAt ℝ (fluxD A ν V i) z :=
    ((contDiffOn_fluxD hA ν hO hV i).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  have h2 (j : Fin d) : HasLineDerivAt ℝ (phaseD ν j V) (dirD (et d) (phaseD ν j V) z) z (et d) :=
    (((contDiffOn_dirD hO hV (vD ν j)).contDiffAt (hO.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt.hasLineDerivAt (et d)
  have h3 : HasLineDerivAt ℝ (fluxD A ν V i)
      (actCLM (A z.1) i fun j => dirD (et d) (phaseD ν j V) z) z (et d) := by
    have h4 := (actCLM (A z.1) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_pi.2 h2)
    refine h4.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    have h5 : (z + s • et d).1 = z.1 := by simp
    change act (A (z + s • et d).1) (fun j => phaseD ν j V (z + s • et d)) i = _
    rw [h5]
    rfl
  change fderiv ℝ (fluxD A ν V i) z (et d) = _
  rw [← h1.lineDeriv_eq_fderiv, h3.lineDeriv]
  change act (A z.1) (fun j => dirD (et d) (phaseD ν j V) z) i =
    act (A z.1) (fun j => phaseD ν j (dirD (et d) V) z) i
  congr 1
  funext j
  exact dirD_comm hO hV (et d) (vD ν j) hz

/-- The properties which pass from a solution to its derivative in the depth. -/
private structure Regular (A : Coeff d m) (ν : Point d) (V : LiftFunction d m) : Prop where
  smooth : SmoothNear (cylinder d) V
  periodic : ∀ t ≥ 0, Periodic fun y => V (y, t)
  memLp : ∀ i n, MemLp (iteratedFDeriv ℝ n (phaseD ν i V)) 2 (cylinderMeasure d)
  equation : ∀ y t, 0 < t → ∑ i, phaseD ν i (fluxD A ν V i) (y, t) = 0

private theorem ae_depth_pos (d : ℕ) : ∀ᵐ z ∂cylinderMeasure d, 0 < z.2 :=
  (Measure.quasiMeasurePreserving_snd (μ := torus d) (ν := volume.restrict (Ioi (0 : ℝ)))).ae
    (ae_restrict_mem measurableSet_Ioi)

private theorem aesm_jet {f : LiftFunction d m} (hf : SmoothNear (cylinder d) f) (n : ℕ) :
    AEStronglyMeasurable (iteratedFDeriv ℝ n f) (cylinderMeasure d) := by
  have hc : ContinuousOn (iteratedFDeriv ℝ n f) (cylinder d) := by
    intro z hz
    exact (((hf.contDiffAt_infty hz).iteratedFDeriv_right (m := 0) (i := n)
      (by rw [zero_add]; exact_mod_cast le_top)).continuousAt).continuousWithinAt
  have hcl : IsClosed (cylinder d) := isClosed_le continuous_const continuous_snd
  have hr : (cylinderMeasure d).restrict (cylinder d) = cylinderMeasure d :=
    Measure.restrict_eq_self_of_ae_mem ((ae_depth_pos d).mono fun z (hz : 0 < z.2) => hz.le)
  have h := hc.aestronglyMeasurable (μ := cylinderMeasure d) hcl.measurableSet
  rwa [hr] at h

private theorem regular_dirD {A : Coeff d m} (hA : SmoothCoefficients A) {ν : Point d}
    {V : LiftFunction d m} (hV : Regular A ν V) : Regular A ν (dirD (et d) V) := by
  obtain ⟨O, hO, hsub, hs⟩ := hV.smooth
  have hs' : ContDiffOn ℝ ∞ (dirD (et d) V) O := contDiffOn_dirD hO hs _
  have hsn : SmoothNear (cylinder d) (dirD (et d) V) := ⟨O, hO, hsub, hs'⟩
  refine ⟨hsn, fun t ht y k => ?_, fun i n => ?_, fun y t ht => ?_⟩
  · have h := iteratedFDeriv_periodic hV.smooth hV.periodic 1 k y ht
    have h1 := congrArg (fun M => M fun _ => et d) h
    simp only [iteratedFDeriv_one_apply] at h1
    exact h1
  · have hE : ContDiffOn ℝ ∞ (phaseD ν i V) O := contDiffOn_dirD hO hs (vD ν i)
    have hcomm : EqOn (phaseD ν i (dirD (et d) V)) (dirD (et d) (phaseD ν i V)) O :=
      dirD_comm hO hs (vD ν i) (et d)
    refine (hV.memLp i (n + 1)).mono (aesm_jet (smoothNear_phaseD ν i hsn) n) ?_
    filter_upwards [ae_depth_pos d] with z hz
    have hzO : z ∈ O := hsub (show (0 : ℝ) ≤ z.2 from hz.le)
    rw [((hcomm.eventuallyEq_of_mem (hO.mem_nhds hzO)).iteratedFDeriv ℝ n).eq_of_nhds]
    refine (norm_iteratedFDeriv_dirD_le hO hE (et d) hzO n).trans ?_
    have : ‖et d‖ = 1 := by simp [Prod.norm_def]
    rw [this, one_mul]
  · set Q : Set (Point d × ℝ) := O ∩ {z | 0 < z.2} with hQ
    have hQo : IsOpen Q := hO.inter (isOpen_lt continuous_const continuous_snd)
    have hzQ : (y, t) ∈ Q := ⟨hsub (show (0 : ℝ) ≤ t from ht.le), ht⟩
    have hsQ : ContDiffOn ℝ ∞ V Q := hs.mono inter_subset_left
    have hF (i : Fin d) : ContDiffOn ℝ ∞ (fluxD A ν V i) Q := contDiffOn_fluxD hA ν hQo hsQ i
    have hzero : (fun w => ∑ i, dirD (vD ν i) (fluxD A ν V i) w) =ᶠ[𝓝 (y, t)] fun _ => (0 : Value m) := by
      filter_upwards [hQo.mem_nhds hzQ] with w hw
      exact hV.equation w.1 w.2 hw.2
    have h1 : fderiv ℝ (fun w => ∑ i, dirD (vD ν i) (fluxD A ν V i) w) (y, t) (et d) = 0 := by
      rw [hzero.fderiv_eq]
      simp
    have hdiff (i : Fin d) : DifferentiableAt ℝ (dirD (vD ν i) (fluxD A ν V i)) (y, t) :=
      ((contDiffOn_dirD hQo (hF i) _).contDiffAt (hQo.mem_nhds hzQ)).differentiableAt (by simp)
    rw [fderiv_fun_sum fun i _ => hdiff i, _root_.sum_apply] at h1
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h1
    change dirD (vD ν i) (fluxD A ν (dirD (et d) V) i) (y, t) =
      dirD (et d) (dirD (vD ν i) (fluxD A ν V i)) (y, t)
    rw [dirD_comm hQo (hF i) (et d) (vD ν i) hzQ]
    have h2 : fluxD A ν (dirD (et d) V) i =ᶠ[𝓝 (y, t)] dirD (et d) (fluxD A ν V i) :=
      (dirD_fluxD hA ν hQo hsQ i).symm.eventuallyEq_of_mem (hQo.mem_nhds hzQ)
    unfold dirD at h2 ⊢
    rw [h2.fderiv_eq]

private theorem halfSolution_of_regular {A : Coeff d m} {ν : Point d} {V : LiftFunction d m}
    (hV : Regular A ν V) : HalfSolution A ν (fun y => V (y, 0)) 0 V := by
  refine ⟨hV.smooth, hV.periodic, fun i => ?_, fun y t ht => ?_, fun _ => rfl⟩
  · have h := hV.memLp i 0
    have h1 : AEStronglyMeasurable (phaseD ν i V) (cylinderMeasure d) := by
      have h2 := (continuousMultilinearCurryFin0 ℝ (Point d × ℝ) (Value m)).continuous.comp_aestronglyMeasurable
        h.aestronglyMeasurable
      refine h2.congr (Eventually.of_forall fun z => ?_)
      change iteratedFDeriv ℝ 0 (phaseD ν i V) z 0 = _
      rw [iteratedFDeriv_zero_apply]
    refine h.mono h1 (Eventually.of_forall fun z => ?_)
    rw [norm_iteratedFDeriv_zero]
  · have h (i : Fin d) : (fun z => act (A z.1) (fun j => phaseD ν j V z) i +
        (0 : Fin d → LiftFunction d m) i z) = fluxD A ν V i := by
      funext z
      simp [fluxD]
    simp only [h]
    exact hV.equation y t ht

/-- The derivative in the depth, from the tangential derivative and `D`. -/
private theorem dirD_et_eq (ν : Point d) (hν : ‖ν‖ = 1) (V : LiftFunction d m) (z : Point d × ℝ) :
    dirD (et d) V z = dirD (ν, 0) V z - ∑ i, ν i • phaseD ν i V z := by
  have h2 : ∑ i, ν i • vD ν i = (ν, -1) := by
    have ha : ∑ i, ν i • basis i = ν := by
      have := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr ν
      simpa [basis] using this
    have hb : ∑ i, ν i * ν i = 1 := by
      have := EuclideanSpace.real_norm_sq_eq ν
      rw [hν, one_pow] at this
      rw [this]
      simp only [pow_two]
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum, ha]
    · simp [Prod.snd_sum, hb]
  have h3 : et d = (ν, 0) - ∑ i, ν i • vD ν i := by
    rw [h2]
    simp
  unfold dirD phaseD
  conv_lhs => rw [h3]
  rw [map_sub, map_sum]
  simp only [map_smul]

private theorem momentNorm_zero (a r : ℕ) : momentNorm a r (0 : Fin d → LiftFunction d m) = 0 := by
  unfold momentNorm
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have h : (fun z : Point d × ℝ => z.2 ^ a • iteratedFDeriv ℝ j ((0 : Fin d → LiftFunction d m) i) z) = 0 := by
    funext z
    rw [show (0 : Fin d → LiftFunction d m) i = 0 from rfl, iteratedFDeriv_zero]
    simp
  rw [h]
  unfold normLp
  exact lpNorm_zero ..

private theorem liftFluxData_zero : LiftFluxData (0 : Fin d → LiftFunction d m) := by
  intro i
  refine ⟨⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩, fun t _ y k => rfl, fun r => ?_⟩
  rw [show (0 : Fin d → LiftFunction d m) i = 0 from rfl, iteratedFDeriv_zero]
  exact MemLp.zero' (α := Point d × ℝ) (ε := (Point d × ℝ) [×r]→L[ℝ] Value m)

/-- The map `x ↦ (x, -ν·x)` into the half cylinder, whose derivatives are the components of `D`. -/
private def Lmap (ν : Point d) : Point d →L[ℝ] Point d × ℝ :=
  (ContinuousLinearMap.id ℝ (Point d)).prod (-(innerSL ℝ ν))

private theorem Lmap_basis (ν : Point d) (i : Fin d) : Lmap ν (basis i) = vD ν i := by
  refine Prod.ext rfl ?_
  change -(inner ℝ ν (basis i)) = -ν i
  simp [basis, EuclideanSpace.inner_single_right]

private theorem norm_Lmap_le (ν : Point d) (hν : ‖ν‖ = 1) : ‖Lmap ν‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  change ‖(x, -(inner ℝ ν x))‖ ≤ ‖x‖
  refine norm_prod_le_iff.2 ⟨le_rfl, ?_⟩
  rw [norm_neg]
  refine (norm_inner_le_norm ν x).trans_eq ?_
  rw [hν, one_mul]

/-- A derivative along `L` of positive order is controlled by the derivatives of `D V`. -/
private theorem norm_comp_Lmap_le {ν : Point d} {V : LiftFunction d m} {O : Set (Point d × ℝ)}
    (hO : IsOpen O) (hV : ContDiffOn ℝ ∞ V O) {z : Point d × ℝ} (hz : z ∈ O) (n : ℕ) (Q : ℝ) (hQ : 0 ≤ Q)
    (h : ∀ i : Fin d, ∀ w : Fin n → Point d,
      ‖iteratedFDeriv ℝ n (dirD (vD ν i) V) z (fun k => Lmap ν (w k))‖ ≤ Q * ∏ k, ‖w k‖) :
    ‖(iteratedFDeriv ℝ (n + 1) V z).compContinuousLinearMap fun _ => Lmap ν‖ ≤ d * Q := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun w => ?_
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have h1 : Lmap ν (w 0) = ∑ i, (w 0) i • vD ν i := by
    have h2 : w 0 = ∑ i, (w 0) i • basis i := by
      have := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (w 0)
      simpa [basis] using this.symm
    conv_lhs => rw [h2]
    rw [map_sum]
    simp only [map_smul, Lmap_basis]
  have h3 : (fun k => Lmap ν (w k)) =
      Fin.cons (∑ i, (w 0) i • vD ν i) (fun k => Lmap ν (Fin.tail w k)) := by
    rw [← h1]
    funext k
    refine Fin.cases ?_ (fun j => ?_) k <;> simp [Fin.tail]
  rw [h3]
  have h4 : iteratedFDeriv ℝ (n + 1) V z
      (Fin.cons (∑ i, (w 0) i • vD ν i) fun k => Lmap ν (Fin.tail w k)) =
      ∑ i, (w 0) i • iteratedFDeriv ℝ n (dirD (vD ν i) V) z (fun k => Lmap ν (Fin.tail w k)) := by
    change (iteratedFDeriv ℝ (n + 1) V z).curryLeft (∑ i, (w 0) i • vD ν i) _ = _
    rw [map_sum, _root_.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, _root_.smul_apply, iteratedFDeriv_dirD hO hV _ hz]
    rfl
  rw [h4, Fin.prod_univ_succ]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => ‖w 0‖ * (Q * ∏ k : Fin n, ‖w k.succ‖)) fun i _ => ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  rw [norm_smul]
  exact mul_le_mul (PiLp.norm_apply_le (w 0) i) (h i _) (norm_nonneg _) (norm_nonneg _)

/-- The bounds of the derivatives of the gradient, without decay. -/
private theorem gradient_bounds (d m N : ℕ) (hd : 2 ≤ d) (ell : ℝ) (hell : 0 < ell) :
    ∃ k : ℕ, ∀ M₀ : ℝ, 0 ≤ M₀ → ∃ C > 0, ∀ A : Coeff d m, Elliptic ell A → SmoothCoefficients A →
      CoefficientBound k M₀ A → ∀ ν : Point d, ‖ν‖ = 1 →
      ∀ (h : Field d m) (W : LiftFunction d m) (B : ℝ), TorusSmooth h → CellJetBound k B h →
        HalfSolution A ν h 0 W → Regular A ν W ∧ ∀ i, ∀ n ≤ N, ∀ (y : Point d) (t : ℝ), 0 ≤ t →
          ‖iteratedFDeriv ℝ n (phaseD ν i W) (y, t)‖ ≤ C * B := by
  obtain ⟨kS, hkS⟩ := Expansion.HalfSolve.proof (d := d) (m := m) ell hd hell (N + d + 3)
  refine ⟨max kS (N + d + 4), fun M₀ hM₀ => ?_⟩
  obtain ⟨CS, hCS, hS⟩ := hkS M₀ hM₀
  choose Cs hCs0 hCs using fun n => norm_le_sqrt_slabSq d m n
  set CsN := 1 + ∑ n ∈ Finset.range (N + 1), Cs n with hCsN
  have hsum1 : 0 ≤ ∑ n ∈ Finset.range (N + 1), Cs n := Finset.sum_nonneg fun n _ => (hCs0 n).le
  have hCsN0 : 0 < CsN := add_pos_of_pos_of_nonneg one_pos hsum1
  refine ⟨2 * CsN * CS, mul_pos (mul_pos two_pos hCsN0) hCS, ?_⟩
  intro A hA hAs hAk ν hν h W B hh hB hW
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB [] (Nat.zero_le _) 0)
  obtain ⟨W0, hW0, hL0, hM0⟩ := hS A hA hAs (coefficientBound_mono hAk (le_max_left _ _)) ν hν h 0 hh
    liftFluxData_zero
  have hGs (i : Fin d) : SmoothNear (cylinder d) ((0 : Fin d → LiftFunction d m) i) :=
    (liftFluxData_zero i).1
  have heq : EqOn W W0 (cylinder d) := Expansion.HalfUnique.proof ell A hd hA hAs ν hν h 0 W W0 hGs hW hW0
  have hcyl : cylinder d ⊆ closure (interior (cylinder d)) := by
    have h' : cylinder d = (univ : Set (Point d)) ×ˢ Ici (0 : ℝ) := by
      ext w
      simp [cylinder]
    rw [h', interior_prod_eq, closure_prod_eq, interior_univ, closure_univ, interior_Ici, closure_Ioi]
  have hEeq (i : Fin d) : EqOn (phaseD ν i W) (phaseD ν i W0) (cylinder d) := by
    intro w hw
    have h1 := JetBound.iteratedFDeriv_eqOn_of_eqOn hW.smooth hW0.smooth heq hcyl 1 hw
    have h2 := congrArg (fun M => M fun _ => vD ν i) h1
    unfold phaseD
    simpa only [iteratedFDeriv_one_apply] using h2
  have hjet (i : Fin d) (n : ℕ) : EqOn (iteratedFDeriv ℝ n (phaseD ν i W))
      (iteratedFDeriv ℝ n (phaseD ν i W0)) (cylinder d) :=
    JetBound.iteratedFDeriv_eqOn_of_eqOn (smoothNear_phaseD ν i hW.smooth) (smoothNear_phaseD ν i hW0.smooth)
      (hEeq i) hcyl n
  have hae (i : Fin d) (n : ℕ) : iteratedFDeriv ℝ n (phaseD ν i W0) =ᵐ[cylinderMeasure d]
      iteratedFDeriv ℝ n (phaseD ν i W) :=
    (ae_depth_pos d).mono fun w (hw : 0 < w.2) => (hjet i n (show (0 : ℝ) ≤ w.2 from hw.le)).symm
  have hreg : Regular A ν W := by
    refine ⟨hW.smooth, hW.periodic, fun i n => (hL0 i n).ae_eq (hae i n), fun y t ht => ?_⟩
    have h1 := hW.equation y t ht
    have h2 (i : Fin d) : (fun z => act (A z.1) (fun j => phaseD ν j W z) i +
        (0 : Fin d → LiftFunction d m) i z) = fluxD A ν W i := by
      funext w
      simp [fluxD]
    simpa only [h2] using h1
  have hmom : momentNorm 0 (N + d + 3) (fun i => phaseD ν i W) ≤ CS * B := by
    have h1 := hM0 B (fun w hw x => hB w (hw.trans (le_max_right _ _)) x)
    rw [momentNorm_zero, add_zero] at h1
    refine le_trans (le_of_eq ?_) h1
    unfold momentNorm
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun n _ => ?_
    unfold normLp
    have h2 : (fun w : Point d × ℝ => w.2 ^ 0 • iteratedFDeriv ℝ n (phaseD ν i W0) w) =ᵐ[cylinderMeasure d]
        fun w => w.2 ^ 0 • iteratedFDeriv ℝ n (phaseD ν i W) w :=
      (hae i n).mono fun w hw => by simp only [hw]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae h2).symm
  refine ⟨hreg, fun i n hn y t ht => ?_⟩
  have hEs := smoothNear_phaseD ν i hW.smooth
  have hEp := periodic_phaseD ν i hW.smooth hW.periodic
  obtain ⟨hI, hle⟩ := integral_weight_slabSq (F := phaseD ν i W) (n + d + 3) 0 fun l _ => by
    simpa using hreg.memLp i l
  have hsl : slabSq (phaseD ν i W) (n + d + 2) t ≤ (2 * (CS * B)) ^ 2 := by
    refine (slabSq_le_integral hEs _ ht).trans ?_
    have h1 : (∫ s in t..t + 1, slabSq (phaseD ν i W) (n + d + 2 + 1) s) ≤ (CS * B) ^ 2 := by
      have ht1 : t ≤ t + 1 := le_add_of_nonneg_right zero_le_one
      rw [intervalIntegral.integral_of_le ht1]
      simp only [Nat.mul_zero, pow_zero, one_mul] at hI hle
      refine (setIntegral_mono_set hI (Eventually.of_forall fun s => slabSq_nonneg _ _ _)
        (show Ioc t (t + 1) ⊆ Ioi 0 from fun s hs => ht.trans_lt hs.1).eventuallyLE).trans
        (hle.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) ?_ 2))
      refine le_trans ?_ hmom
      refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ l ∈ Finset.range (N + d + 3 + 1),
        normLp 2 (cylinderMeasure d) fun w => w.2 ^ 0 • iteratedFDeriv ℝ l (phaseD ν i W) w)
        (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i))
      simp only [pow_zero]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        fun _ _ _ => ENNReal.toReal_nonneg
    refine (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans_eq ?_
    ring
  refine (hCs n _ hEs hEp y t ht).trans ?_
  have h2 := Real.sqrt_le_sqrt hsl
  have h5 : 0 ≤ 2 * (CS * B) := mul_nonneg zero_le_two (mul_nonneg hCS.le hB0)
  rw [Real.sqrt_sq h5] at h2
  have h3 : Cs n ≤ CsN := by
    have h6 := Finset.single_le_sum (f := Cs) (fun i _ => (hCs0 i).le)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
    exact h6.trans (le_add_of_nonneg_left zero_le_one)
  refine (mul_le_mul h3 h2 (Real.sqrt_nonneg _) hCsN0.le).trans_eq ?_
  ring

private theorem regular_iterate {A : Coeff d m} (hA : SmoothCoefficients A) {ν : Point d}
    {W : LiftFunction d m} (hW : Regular A ν W) (a : ℕ) : Regular A ν ((dirD (et d))^[a] W) := by
  induction a with
  | zero => exact hW
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    exact regular_dirD hA ih

private theorem phaseD_iterate {ν : Point d} {W : LiftFunction d m} {O : Set (Point d × ℝ)} (hO : IsOpen O)
    (hW : ContDiffOn ℝ ∞ W O) (a : ℕ) (i : Fin d) :
    EqOn (phaseD ν i ((dirD (et d))^[a] W)) ((dirD (et d))^[a] (phaseD ν i W)) O :=
  fun _ hw => (iterate_dirD_comm hO hW (et d) (vD ν i) a hw).symm

private theorem norm_jet_phaseD_iterate {ν : Point d} {W : LiftFunction d m} {O : Set (Point d × ℝ)}
    (hO : IsOpen O) (hW : ContDiffOn ℝ ∞ W O) (a n : ℕ) (i : Fin d) {w : Point d × ℝ} (hw : w ∈ O) :
    ‖iteratedFDeriv ℝ n (phaseD ν i ((dirD (et d))^[a] W)) w‖ ≤
      ‖iteratedFDeriv ℝ (n + a) (phaseD ν i W) w‖ := by
  have hE : ContDiffOn ℝ ∞ (phaseD ν i W) O := contDiffOn_dirD hO hW (vD ν i)
  rw [(((phaseD_iterate hO hW a i).eventuallyEq_of_mem (hO.mem_nhds hw)).iteratedFDeriv ℝ n).eq_of_nhds]
  induction a generalizing n with
  | zero => exact le_rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    refine (norm_iteratedFDeriv_dirD_le hO (contDiffOn_iterate_dirD hO hE _ a) (et d) hw n).trans ?_
    have h1 : ‖et d‖ = 1 := by simp [Prod.norm_def]
    rw [h1, one_mul]
    refine (ih (n + 1)).trans_eq ?_
    rw [show n + 1 + a = n + (a + 1) by omega]

/-- The boundary values of the derivatives in the depth. -/
private theorem trace_bounds {ν : Point d} (hν : ‖ν‖ = 1) {W : LiftFunction d m} {O : Set (Point d × ℝ)}
    (hO : IsOpen O) (hsub : cylinder d ⊆ O) (hW : ContDiffOn ℝ ∞ W O)
    (hper : ∀ a : ℕ, ∀ t ≥ 0, Periodic fun y => (dirD (et d))^[a] W (y, t))
    {N : ℕ} {D0 E : ℝ}
    (h0 : ∀ n ≤ N, ∀ y, ‖iteratedFDeriv ℝ n (fun x => W (x, 0)) y‖ ≤ D0)
    (hE : ∀ i, ∀ n ≤ N, ∀ y : Point d, ‖iteratedFDeriv ℝ n (phaseD ν i W) (y, 0)‖ ≤ E) (a : ℕ) :
    TorusSmooth (fun y => (dirD (et d))^[a] W (y, 0)) ∧
      ∀ n, n + a ≤ N → ∀ y, ‖iteratedFDeriv ℝ n (fun x => (dirD (et d))^[a] W (x, 0)) y‖ ≤ D0 + a * d * E := by
  have h0O (y : Point d) : (y, (0 : ℝ)) ∈ O := hsub (show (0 : ℝ) ≤ 0 from le_rfl)
  have hgs (a : ℕ) : ContDiffOn ℝ ∞ ((dirD (et d))^[a] W) O := contDiffOn_iterate_dirD hO hW _ a
  have hsm (F : LiftFunction d m) (hF : ContDiffOn ℝ ∞ F O) : ContDiff ℝ ∞ fun y => F (y, 0) :=
    contDiff_iff_contDiffAt.2 fun y =>
      (hF.contDiffAt (hO.mem_nhds (h0O y))).comp y (contDiffAt_id.prodMk contDiffAt_const)
  have hhas (a : ℕ) : TorusSmooth fun y => (dirD (et d))^[a] W (y, 0) :=
    ⟨hsm _ (hgs a), hper a 0 le_rfl⟩
  refine ⟨hhas a, ?_⟩
  induction a with
  | zero =>
    intro n hn y
    rw [Nat.cast_zero, zero_mul, zero_mul, add_zero]
    exact h0 n (by omega) y
  | succ a ih =>
    intro n hn y
    set g : LiftFunction d m := (dirD (et d))^[a] W with hg
    have h1 : (fun x => (dirD (et d))^[a + 1] W (x, 0)) =
        dirD ν (fun x => g (x, 0)) - fun x => ∑ i, ν i • phaseD ν i g (x, 0) := by
      funext x
      rw [Function.iterate_succ_apply', ← hg, dirD_et_eq ν hν]
      have h3 : dirD (ν, 0) g (x, 0) = dirD ν (fun x => g (x, 0)) x := by
        have h4 : DifferentiableAt ℝ g (x, 0) :=
          ((hgs a).contDiffAt (hO.mem_nhds (h0O x))).differentiableAt (by simp)
        have h5 := h4.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x (0 : ℝ))
        change fderiv ℝ g (x, 0) (ν, 0) = fderiv ℝ (g ∘ fun x => (x, (0 : ℝ))) x ν
        rw [h5.fderiv]
        rfl
      rw [h3]
      rfl
    have hs1 : ContDiff ℝ ∞ (dirD ν fun x => g (x, 0)) :=
      ((hhas a).1.fderiv_right (by exact le_rfl)).clm_apply contDiff_const
    have hs2 (i : Fin d) : ContDiff ℝ ∞ fun x => phaseD ν i g (x, 0) :=
      hsm _ (contDiffOn_dirD hO (hgs a) (vD ν i))
    have hs3 : ContDiff ℝ ∞ fun x => ∑ i, ν i • phaseD ν i g (x, 0) :=
      ContDiff.sum fun i _ => (hs2 i).const_smul (ν i)
    rw [h1, iteratedFDeriv_sub_apply (hs1.of_le (by exact_mod_cast le_top)).contDiffAt
      (hs3.of_le (by exact_mod_cast le_top)).contDiffAt]
    refine (norm_sub_le _ _).trans ?_
    have h6 : ‖iteratedFDeriv ℝ n (dirD ν fun x => g (x, 0)) y‖ ≤ D0 + a * d * E := by
      refine (norm_iteratedFDeriv_dirD_le isOpen_univ (hhas a).1.contDiffOn ν (mem_univ y) n).trans ?_
      rw [hν, one_mul]
      exact ih (n + 1) (by omega) y
    have h7 : ‖iteratedFDeriv ℝ n (fun x => ∑ i, ν i • phaseD ν i g (x, 0)) y‖ ≤ d * E := by
      have h8 (i : Fin d) : ContDiffAt ℝ n (fun x => phaseD ν i g (x, 0)) y :=
        ((hs2 i).of_le (by exact_mod_cast le_top)).contDiffAt
      rw [iteratedFDeriv_fun_sum_apply (f := fun i x => ν i • phaseD ν i g (x, 0)) (u := Finset.univ)
        fun i _ => (h8 i).const_smul (ν i)]
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ => E) fun i _ => ?_).trans_eq (by simp)
      rw [iteratedFDeriv_const_smul_apply' (h8 i), norm_smul]
      have hνi : ‖ν i‖ ≤ 1 := hν ▸ PiLp.norm_apply_le ν i
      refine (mul_le_of_le_one_left (norm_nonneg _) hνi).trans ?_
      have hs : ContDiffOn ℝ ∞ (phaseD ν i g) O := contDiffOn_dirD hO (hgs a) (vD ν i)
      rw [iteratedFDeriv_slice hO hs n (h0O y)]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      refine le_trans (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        fun _ _ => ContinuousLinearMap.norm_inl_le_one ..)) ?_
      exact (norm_jet_phaseD_iterate hO hW a n i (h0O y)).trans (hE i _ (by omega) y)
    refine (add_le_add h6 h7).trans_eq ?_
    push_cast
    ring

/-- The maximum principle for the derivatives in the depth. -/
private theorem depth_bounds (d m J : ℕ) (hd : 2 ≤ d) (ell : ℝ) (hell : 0 < ell) :
    ∃ k : ℕ, ∀ M₀ E : ℝ, 0 ≤ M₀ → 0 ≤ E → ∃ C > 0, ∀ A : Coeff d m, Elliptic ell A → SmoothCoefficients A →
      CoefficientBound k M₀ A → ∀ ν : Point d, ‖ν‖ = 1 →
      ∀ (h : Field d m) (W : LiftFunction d m) (B : ℝ), TorusSmooth h → CellJetBound k B h →
        HalfSolution A ν h 0 W → Regular A ν W →
        (∀ i, ∀ n ≤ J + d + 5, ∀ (y : Point d) (t : ℝ), 0 ≤ t →
          ‖iteratedFDeriv ℝ n (phaseD ν i W) (y, t)‖ ≤ E * B) →
        ∀ a ≤ J + 1, ∀ (y : Point d) (t : ℝ), 0 ≤ t →
          ‖(dirD (et d))^[a] W (y, t)‖ ≤ C * B ∧
          ∀ i, (1 + t) * ‖phaseD ν i ((dirD (et d))^[a] W) (y, t)‖ ≤ C * B := by
  obtain ⟨kP, hkP⟩ := Expansion.HalfSup.proof (d := d) (m := m) ell hd hell
  set N := J + d + 5 with hN
  refine ⟨max kP N, fun M₀ E hM₀ hE0 => ?_⟩
  obtain ⟨CP, hCP, hP⟩ := hkP M₀ hM₀
  set D := max 1 (d : ℝ) with hD
  have hD1 : 1 ≤ D := le_max_left _ _
  set Ch := D ^ N + N * d * E with hCh
  have hCh0 : 0 < Ch := add_pos_of_pos_of_nonneg (pow_pos (one_pos.trans_le hD1) _)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hE0)
  refine ⟨CP * Ch, mul_pos hCP hCh0, ?_⟩
  intro A hA hAs hAk ν hν h W B hh hB hW hreg hEb a haJ y t ht
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB [] (Nat.zero_le _) 0)
  obtain ⟨O, hO, hsub, hWs⟩ := id hW.smooth
  have htr : (fun x => W (x, 0)) = h := funext fun x => hW.trace x
  have h0 : ∀ n ≤ N, ∀ y, ‖iteratedFDeriv ℝ n (fun x => W (x, 0)) y‖ ≤ D ^ N * B := by
    intro n hn y
    rw [htr]
    have h2 := JetBound.of_cellJetBound (r := n) (B := B) hh.1 fun w hw x =>
      hB w (hw.trans (hn.trans (le_max_right _ _))) x
    refine (JetBound.id_iff.1 h2 n le_rfl y (mem_univ _)).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD1 hn) hB0
  obtain ⟨hts, htb⟩ := trace_bounds hν hO hsub hWs (fun a => (regular_iterate hAs hreg a).periodic)
    h0 (fun i n hn y => hEb i n hn y 0 le_rfl) a
  set ha : Field d m := fun y => (dirD (et d))^[a] W (y, 0) with hha
  have hbound (n : ℕ) (hn : n + a ≤ N) (x : Point d) : ‖iteratedFDeriv ℝ n ha x‖ ≤ Ch * B := by
    refine (htb n hn x).trans ?_
    have h1 : (a : ℝ) ≤ N := by exact_mod_cast (show a ≤ N by omega)
    have h2 : (a : ℝ) * d * (E * B) ≤ N * d * (E * B) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)) (mul_nonneg hE0 hB0)
    refine (add_le_add le_rfl h2).trans_eq ?_
    rw [hCh]
    ring
  have hcj : CellJetBound (d + 4) (Ch * B) ha := by
    intro w hw x
    rw [JetBound.cellDerivs_eq_iteratedFDeriv hts.1]
    refine ((iteratedFDeriv ℝ w.length ha x).le_opNorm _).trans ?_
    refine le_trans (mul_le_of_le_one_right (norm_nonneg _) ?_) (hbound _ (by omega) x)
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => by simp [basis]
  have hsol := hP A hA hAs (coefficientBound_mono hAk (le_max_left _ _)) ν hν ha _ (Ch * B) hts
    (halfSolution_of_regular (regular_iterate hAs hreg a))
  have h00 (x : Point d) : ‖ha x‖ ≤ Ch * B := by
    have := hbound 0 (by omega) x
    rwa [norm_iteratedFDeriv_zero] at this
  refine ⟨(hsol.1 h00 y t ht).trans_eq (by ring), fun i => ?_⟩
  exact (hsol.2 hcj i y t ht).trans_eq (by ring)

private theorem norm_le_of_basis (T : Point d →L[ℝ] Value m) (Q : ℝ) (hQ : 0 ≤ Q)
    (h : ∀ l, ‖T (basis l)‖ ≤ Q) : ‖T‖ ≤ d * Q := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg d) hQ) fun v => ?_
  have h2 : v = ∑ l, v l • basis l := by
    have := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
    simpa [basis] using this.symm
  conv_lhs => rw [h2]
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => ‖v‖ * Q) fun l _ => ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  rw [map_smul, norm_smul]
  exact mul_le_mul (PiLp.norm_apply_le v l) (h l) (norm_nonneg _) (norm_nonneg _)

/-- The interior estimate on the unit ball, along the directions of `D`, at depth at least two. -/
private theorem interior_Lmap (d m n : ℕ) (hd : 2 ≤ d) (ell M₀ : ℝ) (hell : 0 < ell) (hM₀ : 0 ≤ M₀) :
    ∃ C > 0, ∀ A : Coeff d m, Elliptic ell A → SmoothCoefficients A → CoefficientBound (n + d + 5) M₀ A →
      ∀ ν : Point d, ‖ν‖ = 1 → ∀ V : LiftFunction d m, Regular A ν V → ∀ G : ℝ, 0 ≤ G →
        (∀ l (y : Point d) (t : ℝ), 0 ≤ t → (1 + t) * ‖phaseD ν l V (y, t)‖ ≤ G) →
        ∀ (y : Point d) (t : ℝ), 2 < t →
          ‖(iteratedFDeriv ℝ n V (y, t)).compContinuousLinearMap fun _ => Lmap ν‖ ≤ C * G / (1 + t) ∨
            n = 0 := by
  obtain ⟨CI, hCI, hint⟩ := interior_derivative d m n hd ell M₀ hell hM₀
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  refine ⟨CI * (d * 2), by positivity, ?_⟩
  intro A hA hAs hAk ν hν V hV G hG hdec y t ht
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · exact Or.inr hn0
  refine Or.inl ?_
  obtain ⟨O, hO, hsub, hVs⟩ := id hV.smooth
  have ht0 : (0 : ℝ) ≤ t := by linarith only [ht]
  have ht1 : 0 < 1 + t := by linarith only [ht]
  have hzO : (y, t) ∈ O := hsub ht0
  set Φ : Field d m := fun x => V ((y, t) + Lmap ν x) with hΦ
  set S : Set (Point d) := {x | (y, t) + Lmap ν x ∈ O ∧ 0 < ((y, t) + Lmap ν x).2} with hS'
  have hSo : IsOpen S := (hO.inter (isOpen_lt continuous_const continuous_snd)).preimage
    (by fun_prop : Continuous fun x => (y, t) + Lmap ν x)
  have hdepth (x : Point d) : ((y, t) + Lmap ν x).2 = t - inner ℝ ν x := by
    change t + -(inner ℝ ν x) = _
    ring
  have hinner (x : Point d) (hx : ‖x‖ ≤ 1) : inner ℝ ν x ≤ (1 : ℝ) := by
    refine (real_inner_le_norm ν x).trans ?_
    rw [hν, one_mul]
    exact hx
  have hballS : Metric.closedBall (0 : Point d) 1 ⊆ S := by
    intro x hx
    have h1 := hinner x (mem_closedBall_zero_iff.1 hx)
    have h2 : 0 < ((y, t) + Lmap ν x).2 := by
      rw [hdepth]
      linarith only [h1, ht]
    exact ⟨hsub (show (0 : ℝ) ≤ _ from h2.le), h2⟩
  have hΦs : ContDiffOn ℝ ∞ Φ S := by
    intro x hx
    exact ((hVs.contDiffAt (hO.mem_nhds hx.1)).comp x
      (contDiffAt_const.add (Lmap ν).contDiff.contDiffAt)).contDiffWithinAt
  have hfd (F : LiftFunction d m) (hF : ContDiffOn ℝ ∞ F O) (x : Point d) (hx : x ∈ S) (l : Fin d) :
      fderiv ℝ (fun x => F ((y, t) + Lmap ν x)) x (basis l) = dirD (vD ν l) F ((y, t) + Lmap ν x) := by
    have h1 : DifferentiableAt ℝ F ((y, t) + Lmap ν x) :=
      (hF.contDiffAt (hO.mem_nhds hx.1)).differentiableAt (by simp)
    have h2 := h1.hasFDerivAt.comp x ((Lmap ν).hasFDerivAt.const_add (y, t))
    rw [show (fun x => F ((y, t) + Lmap ν x)) = F ∘ fun x => (y, t) + Lmap ν x from rfl, h2.fderiv]
    change fderiv ℝ F _ (Lmap ν (basis l)) = _
    rw [Lmap_basis]
    rfl
  set u : Field d m := fun x => Φ x - Φ 0 with hu
  set A' : Coeff d m := fun x => A (x + y) with hA'
  have hA'e : Elliptic ell A' := ⟨hA.1, fun x ξ => hA.2 (x + y) ξ⟩
  have hA's : SmoothCoefficients A' := by
    refine ⟨fun x l => ?_, fun p q α β => (hAs.2 p q α β).comp (contDiff_id.add contDiff_const)⟩
    change A (x + lattice l + y) = A (x + y)
    rw [add_right_comm]
    exact hAs.1 _ l
  have hu' : SmoothNear (Metric.closedBall 0 1) u := ⟨S, hSo, hballS, hΦs.sub contDiffOn_const⟩
  have hdu (x : Point d) (hx : x ∈ S) (l : Fin d) :
      derivCoord l u x = phaseD ν l V ((y, t) + Lmap ν x) := by
    change fderiv ℝ (fun x => Φ x - Φ 0) x (basis l) = _
    rw [fderiv_sub_const]
    exact hfd V hVs x hx l
  have hequ : EqOn (ellipticOp A' u) 0 (Metric.ball 0 1) := by
    intro x hx
    have hxS : x ∈ S := hballS (Metric.ball_subset_closedBall hx)
    have hflux (l : Fin d) : flux A' u l =ᶠ[𝓝 x]
        fun x => fluxD A ν V l ((y, t) + Lmap ν x) := by
      filter_upwards [hSo.mem_nhds hxS] with w hw
      change (vec fun α => ∑ p, ∑ β, A (w + y) l p α β * derivCoord p u w β) =
        act (A ((y, t) + Lmap ν w).1) (fun p => phaseD ν p V ((y, t) + Lmap ν w)) l
      have h1 : ((y, t) + Lmap ν w).1 = w + y := by
        change y + w = w + y
        exact add_comm _ _
      rw [h1]
      simp only [hdu w hw]
      rfl
    have hsum : ∑ l, derivCoord l (flux A' u l) x =
        ∑ l, phaseD ν l (fluxD A ν V l) ((y, t) + Lmap ν x) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      change fderiv ℝ (flux A' u l) x (basis l) = _
      rw [(hflux l).fderiv_eq]
      exact hfd _ (contDiffOn_fluxD hAs ν hO hVs l) x hxS l
    change -∑ l, derivCoord l (flux A' u l) x = 0
    rw [hsum, hV.equation _ _ hxS.2, neg_zero]
  set Q := G * 2 / (1 + t) with hQ
  have hQ0 : 0 ≤ Q := div_nonneg (mul_nonneg hG zero_le_two) ht1.le
  have hgrad (x : Point d) (hx : x ∈ Metric.ball (0 : Point d) 1) : ‖fderiv ℝ u x‖ ≤ d * Q := by
    have hxn : ‖x‖ ≤ 1 := (mem_ball_zero_iff.1 hx).le
    have hxS : x ∈ S := hballS (mem_closedBall_zero_iff.2 hxn)
    refine norm_le_of_basis _ _ hQ0 fun l => ?_
    change ‖derivCoord l u x‖ ≤ Q
    rw [hdu x hxS l]
    have hin := hinner x hxn
    have hpos : 0 ≤ t - inner ℝ ν x := by linarith only [hin, ht]
    have h1 := hdec l (y + x) (t - inner ℝ ν x) hpos
    have h2 : (y, t) + Lmap ν x = (y + x, t - inner ℝ ν x) := by
      refine Prod.ext rfl ?_
      exact hdepth x
    rw [h2, hQ, le_div_iff₀ ht1]
    have h3 : 1 + t ≤ 2 * (1 + (t - inner ℝ ν x)) := by linarith only [hin, ht]
    have h4 := mul_le_mul_of_nonneg_left h3 (norm_nonneg (phaseD ν l V (y + x, t - inner ℝ ν x)))
    nlinarith only [h1, h4]
  have husup (x : Point d) (hx : x ∈ Metric.ball (0 : Point d) 1) : ‖u x‖ ≤ d * Q := by
    have hd' : ∀ w ∈ Metric.ball (0 : Point d) 1, DifferentiableAt ℝ u w := by
      intro w hw
      have hwS : w ∈ S := hballS (Metric.ball_subset_closedBall hw)
      exact ((hΦs.sub contDiffOn_const).contDiffAt (hSo.mem_nhds hwS)).differentiableAt (by simp)
    have h1 := (convex_ball (0 : Point d) 1).norm_image_sub_le_of_norm_fderiv_le hd' hgrad
      (Metric.mem_ball_self one_pos) hx
    have h2 : u 0 = 0 := sub_self _
    rw [h2, sub_zero, sub_zero] at h1
    exact h1.trans (mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg d) hQ0)
      (mem_ball_zero_iff.1 hx).le)
  have h0S : (0 : Point d) ∈ S := hballS (Metric.mem_closedBall_self zero_le_one)
  have hb := hint A' hA'e hA's
    (fun r hr x p q α β => by
      have h1 := coefficientBound_global hAs hAk r hr (x + y) p q α β
      have h2 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := fun z => A z p q α β) r y x
      change ‖iteratedFDeriv ℝ r (fun z => A (z + y) p q α β) x‖ ≤ M₀
      rw [h2]
      exact h1) u hu' hequ (d * Q) (mul_nonneg (Nat.cast_nonneg d) hQ0) husup
  have hD0 : iteratedFDeriv ℝ n u 0 =
      (iteratedFDeriv ℝ n V (y, t)).compContinuousLinearMap fun _ => Lmap ν := by
    have h1 : ContDiffAt ℝ ∞ V (y, t) := hVs.contDiffAt (hO.mem_nhds hzO)
    have h2 : ContDiffAt ℝ ∞ Φ 0 := hΦs.contDiffAt (hSo.mem_nhds h0S)
    have h3 : u = Φ - fun _ => Φ 0 := rfl
    rw [h3, iteratedFDeriv_sub_apply (h2.of_le (by exact_mod_cast le_top))
      (contDiffAt_const), iteratedFDeriv_const_of_ne hn0.ne', Pi.zero_apply, sub_zero,
      JetBound.iteratedFDeriv_comp_eq h1]
  rw [← hD0]
  refine hb.trans_eq ?_
  rw [hQ]
  ring

/-- All derivatives of the solution are bounded, given the bounds in the depth. -/
private theorem value_bounds {ν : Point d} (hν : ‖ν‖ = 1) {W : LiftFunction d m} {O : Set (Point d × ℝ)}
    (hO : IsOpen O) (hW : ContDiffOn ℝ ∞ W O) {z : Point d × ℝ} (hz : z ∈ O) (j : ℕ) (Q E : ℝ) (hQ : 0 ≤ Q)
    (hE : 0 ≤ E) (hsup : ∀ b ≤ j, ‖(dirD (et d))^[b] W z‖ ≤ Q)
    (hgrad : ∀ i, ∀ n ≤ j, ‖iteratedFDeriv ℝ n (phaseD ν i W) z‖ ≤ E) :
    ‖iteratedFDeriv ℝ j W z‖ ≤ 3 ^ j * (Q + d * E) := by
  have hsplit (q : Point d × ℝ) : q = Lmap ν ((ContinuousLinearMap.fst ℝ (Point d) ℝ) q) +
      (ContinuousLinearMap.snd ℝ (Point d) ℝ + (innerSL ℝ ν).comp (ContinuousLinearMap.fst ℝ (Point d) ℝ)) q •
        et d := by
    refine Prod.ext ?_ ?_
    · simp [Lmap]
    · simp [Lmap]
  have hnorm : ‖ContinuousLinearMap.fst ℝ (Point d) ℝ‖ +
      ‖ContinuousLinearMap.snd ℝ (Point d) ℝ + (innerSL ℝ ν).comp (ContinuousLinearMap.fst ℝ (Point d) ℝ)‖ ≤ 3 := by
    have h1 : ‖ContinuousLinearMap.fst ℝ (Point d) ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
        rw [one_mul]
        exact norm_fst_le x
    have h2 : ‖ContinuousLinearMap.snd ℝ (Point d) ℝ +
        (innerSL ℝ ν).comp (ContinuousLinearMap.fst ℝ (Point d) ℝ)‖ ≤ 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun x => ?_
      change ‖x.2 + inner ℝ ν x.1‖ ≤ 2 * ‖x‖
      have h3 : ‖inner ℝ ν x.1‖ ≤ ‖x‖ := by
        refine (norm_inner_le_norm ν x.1).trans ?_
        rw [hν, one_mul]
        exact norm_fst_le x
      linarith only [h3, norm_add_le x.2 (inner ℝ ν x.1), norm_snd_le x]
    linarith only [h1, h2]
  have hR : 0 ≤ Q + d * E := add_nonneg hQ (mul_nonneg (Nat.cast_nonneg _) hE)
  have hb : ∀ b ≤ j, ‖(iteratedFDeriv ℝ (j - b) ((dirD (et d))^[b] W) z).compContinuousLinearMap
      fun _ => Lmap ν‖ ≤ Q + d * E := by
    intro b hb
    rcases Nat.eq_or_lt_of_le hb with hbj | hbj
    · rw [hbj, Nat.sub_self]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [norm_iteratedFDeriv_zero, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      exact (hsup j le_rfl).trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hE))
    · obtain ⟨n, hn⟩ : ∃ n, j - b = n + 1 := ⟨j - b - 1, by omega⟩
      rw [hn]
      refine (norm_comp_Lmap_le hO (contDiffOn_iterate_dirD hO hW _ b) hz n E hE fun i w => ?_).trans
        (le_add_of_nonneg_left hQ)
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans (mul_le_mul ?_ (Finset.prod_le_prod₀
        (fun _ _ => norm_nonneg _) fun k _ => ?_) (Finset.prod_nonneg fun _ _ => norm_nonneg _) hE)
      · exact (norm_jet_phaseD_iterate hO hW b n i hz).trans (hgrad i _ (by omega))
      · refine ((Lmap ν).le_opNorm _).trans ?_
        exact mul_le_of_le_one_left (norm_nonneg _) (norm_Lmap_le ν hν)
  refine (norm_iteratedFDeriv_le_of_split hO hz (et d) (Lmap ν) _ _ hsplit j W hW _ hR hb).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) hnorm j) hR

/-- All derivatives of the gradient are controlled by those in which the depth is not differentiated. -/
private theorem split_bounds {ν : Point d} (hν : ‖ν‖ = 1) {F : LiftFunction d m} {O : Set (Point d × ℝ)}
    (hO : IsOpen O) (hF : ContDiffOn ℝ ∞ F O) {z : Point d × ℝ} (hz : z ∈ O) (j : ℕ) (Q : ℝ) (hQ : 0 ≤ Q)
    (hb : ∀ b ≤ j, ‖(iteratedFDeriv ℝ (j - b) ((dirD (et d))^[b] F) z).compContinuousLinearMap
      fun _ => Lmap ν‖ ≤ Q) : ‖iteratedFDeriv ℝ j F z‖ ≤ 3 ^ j * Q := by
  have hsplit (q : Point d × ℝ) : q = Lmap ν ((ContinuousLinearMap.fst ℝ (Point d) ℝ) q) +
      (ContinuousLinearMap.snd ℝ (Point d) ℝ + (innerSL ℝ ν).comp (ContinuousLinearMap.fst ℝ (Point d) ℝ)) q •
        et d := by
    refine Prod.ext ?_ ?_
    · simp [Lmap]
    · simp [Lmap]
  have hnorm : ‖ContinuousLinearMap.fst ℝ (Point d) ℝ‖ +
      ‖ContinuousLinearMap.snd ℝ (Point d) ℝ + (innerSL ℝ ν).comp (ContinuousLinearMap.fst ℝ (Point d) ℝ)‖ ≤ 3 := by
    have h1 : ‖ContinuousLinearMap.fst ℝ (Point d) ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
        rw [one_mul]
        exact norm_fst_le x
    have h2 : ‖ContinuousLinearMap.snd ℝ (Point d) ℝ +
        (innerSL ℝ ν).comp (ContinuousLinearMap.fst ℝ (Point d) ℝ)‖ ≤ 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun x => ?_
      change ‖x.2 + inner ℝ ν x.1‖ ≤ 2 * ‖x‖
      have h3 : ‖inner ℝ ν x.1‖ ≤ ‖x‖ := by
        refine (norm_inner_le_norm ν x.1).trans ?_
        rw [hν, one_mul]
        exact norm_fst_le x
      linarith only [h3, norm_add_le x.2 (inner ℝ ν x.1), norm_snd_le x]
    linarith only [h1, h2]
  refine (norm_iteratedFDeriv_le_of_split hO hz (et d) (Lmap ν) _ _ hsplit j F hF _ hQ hb).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) hnorm j) hQ

/-- All derivatives of a homogeneous solution are bounded, and those of `D W` decay like `1/(1+t)`. Expansion
paper, Lemma 6.2, Step 1. -/
public theorem homogeneous_bounds (d m J : ℕ) (hd : 2 ≤ d) (ell : ℝ) (hell : 0 < ell) :
    ∃ k : ℕ, ∀ M₀ : ℝ, 0 ≤ M₀ → ∃ C > 0, ∀ A : Coeff d m, Elliptic ell A → SmoothCoefficients A →
      CoefficientBound k M₀ A → ∀ ν : Point d, ‖ν‖ = 1 →
      ∀ (h : Field d m) (W : LiftFunction d m) (B : ℝ), TorusSmooth h → CellJetBound k B h →
        HalfSolution A ν h 0 W → ∀ z ∈ cylinder d, ∀ j ≤ J,
          ‖iteratedFDeriv ℝ j W z‖ ≤ C * B ∧
          ∀ i, (1 + z.2) * ‖iteratedFDeriv ℝ j (phaseD ν i W) z‖ ≤ C * B := by
  obtain ⟨kE, hkE⟩ := gradient_bounds d m (J + d + 5) hd ell hell
  obtain ⟨kG, hkG⟩ := depth_bounds d m J hd ell hell
  refine ⟨max (max kE kG) (J + d + 6 + d), fun M₀ hM₀ => ?_⟩
  obtain ⟨CE, hCE0, hgb⟩ := hkE M₀ hM₀
  obtain ⟨CG, hCG0, hdb⟩ := hkG M₀ CE hM₀ hCE0.le
  choose CI hCI0 hCI using fun n => interior_Lmap d m n hd ell M₀ hell hM₀
  set CIN := 1 + ∑ n ∈ Finset.range (J + 2), CI n with hCIN
  have hsum : 0 ≤ ∑ n ∈ Finset.range (J + 2), CI n := Finset.sum_nonneg fun n _ => (hCI0 n).le
  have hCIN0 : 0 < CIN := add_pos_of_pos_of_nonneg one_pos hsum
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hd0 : (0 : ℝ) < d := one_pos.trans_le hd1
  set CW := CG + d * CE with hCW
  set CD := 3 * CE + CG + d * (CIN * CG) with hCD
  have hCW0 : 0 < CW := add_pos hCG0 (mul_pos hd0 hCE0)
  have hCD0 : 0 < CD := add_pos (add_pos (mul_pos three_pos hCE0) hCG0) (mul_pos hd0 (mul_pos hCIN0 hCG0))
  refine ⟨3 ^ J * (CW + CD), mul_pos (pow_pos three_pos _) (add_pos hCW0 hCD0), ?_⟩
  intro A hA hAs hAk ν hν h W B hh hB hW z hz j hj
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB [] (Nat.zero_le _) 0)
  obtain ⟨hreg, hE⟩ := hgb A hA hAs (coefficientBound_mono hAk ((le_max_left _ _).trans (le_max_left _ _)))
    ν hν h W B hh (fun w hw => hB w (hw.trans ((le_max_left _ _).trans (le_max_left _ _)))) hW
  have hsup := hdb A hA hAs (coefficientBound_mono hAk ((le_max_right _ _).trans (le_max_left _ _)))
    ν hν h W B hh (fun w hw => hB w (hw.trans ((le_max_right _ _).trans (le_max_left _ _)))) hW hreg hE
  obtain ⟨O, hO, hsub, hWs⟩ := id hW.smooth
  obtain ⟨y, t⟩ := z
  have ht : 0 ≤ t := hz
  have hzO : (y, t) ∈ O := hsub hz
  have h3 : (3 : ℝ) ^ j ≤ 3 ^ J := pow_le_pow_right₀ (by norm_num) hj
  have h30 : (0 : ℝ) ≤ 3 ^ J := pow_nonneg zero_le_three _
  have hfinal (X Y : ℝ) (hX : 0 ≤ X) (hXY : X ≤ CW + CD) (hY : Y ≤ 3 ^ j * (X * B)) :
      Y ≤ 3 ^ J * (CW + CD) * B := by
    refine hY.trans ?_
    rw [mul_assoc]
    exact mul_le_mul h3 (mul_le_mul_of_nonneg_right hXY hB0) (mul_nonneg hX hB0) h30
  refine ⟨?_, fun i => ?_⟩
  · refine hfinal CW _ hCW0.le (le_add_of_nonneg_right hCD0.le) ?_
    have h1 := value_bounds hν hO hWs hzO j (CG * B) (CE * B) (mul_nonneg hCG0.le hB0) (mul_nonneg hCE0.le hB0)
      (fun b hb => (hsup b (by omega) y t ht).1) (fun i n hn => hE i n (by omega) y t ht)
    refine h1.trans_eq ?_
    rw [hCW]
    ring
  · have ht1 : 0 < 1 + t := add_pos_of_pos_of_nonneg one_pos ht
    have hEO : ContDiffOn ℝ ∞ (phaseD ν i W) O := contDiffOn_dirD hO hWs (vD ν i)
    have hQ0 : 0 ≤ CD * B / (1 + t) := div_nonneg (mul_nonneg hCD0.le hB0) ht1.le
    have hgoal : ‖iteratedFDeriv ℝ j (phaseD ν i W) (y, t)‖ ≤ 3 ^ j * (CD * B / (1 + t)) := by
      refine split_bounds hν hO hEO hzO j _ hQ0 fun b hb => ?_
      have hgE := phaseD_iterate (ν := ν) hO hWs b i
      have hLb (n : ℕ) (M : ContinuousMultilinearMap ℝ (fun _ : Fin n => Point d × ℝ) (Value m)) :
          ‖M.compContinuousLinearMap fun _ => Lmap ν‖ ≤ ‖M‖ := by
        refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
          (mul_le_of_le_one_right (norm_nonneg _) ?_)
        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => norm_Lmap_le ν hν
      have hCDB (c : ℝ) (hc : c ≤ CD) : c * B / (1 + t) ≤ CD * B / (1 + t) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc hB0) ht1.le
      have hpos1 : 0 ≤ d * (CIN * CG) := mul_nonneg hd0.le (mul_nonneg hCIN0.le hCG0.le)
      rcases le_or_gt t 2 with ht2 | ht2
      · refine (hLb _ _).trans ?_
        have h1 : ‖iteratedFDeriv ℝ (j - b) ((dirD (et d))^[b] (phaseD ν i W)) (y, t)‖ ≤ CE * B := by
          rw [← ((hgE.eventuallyEq_of_mem (hO.mem_nhds hzO)).iteratedFDeriv ℝ (j - b)).eq_of_nhds]
          exact (norm_jet_phaseD_iterate hO hWs b _ i hzO).trans (hE i _ (by omega) y t ht)
        refine h1.trans (le_trans ?_ (hCDB (3 * CE) (by linarith only [hCD, hpos1, hCG0.le])))
        rw [le_div_iff₀ ht1]
        have h2 := mul_le_mul_of_nonneg_left (show 1 + t ≤ 3 by linarith only [ht2]) (mul_nonneg hCE0.le hB0)
        refine h2.trans_eq ?_
        ring
      set n := j - b with hn
      have hsup' := (hsup b (by omega))
      rcases Nat.eq_zero_or_pos n with hn0 | hn0
      · rw [hn0]
        refine (hLb 0 _).trans ?_
        rw [norm_iteratedFDeriv_zero, ← hgE hzO]
        refine le_trans ?_ (hCDB CG (by linarith only [hCD, hpos1, hCE0.le]))
        rw [le_div_iff₀ ht1, mul_comm]
        exact (hsup' y t ht).2 i
      have hint := hCI (n + 1) A hA hAs (coefficientBound_mono hAk
        (le_trans (by omega) (le_max_right _ _))) ν hν _ (regular_iterate hAs hreg b) (CG * B)
        (mul_nonneg hCG0.le hB0) (fun l y' t' ht' => (hsup' y' t' ht').2 l) y t ht2
      rcases hint with hint | hint
      swap
      · exact absurd hint (Nat.succ_ne_zero n)
      set V := (dirD (et d))^[b] W with hV
      have hVs : ContDiffOn ℝ ∞ V O := contDiffOn_iterate_dirD hO hWs _ b
      have h1 : ‖(iteratedFDeriv ℝ n ((dirD (et d))^[b] (phaseD ν i W)) (y, t)).compContinuousLinearMap
          fun _ => Lmap ν‖ ≤ ‖(iteratedFDeriv ℝ (n + 1) V (y, t)).compContinuousLinearMap fun _ => Lmap ν‖ := by
        rw [← ((hgE.eventuallyEq_of_mem (hO.mem_nhds hzO)).iteratedFDeriv ℝ n).eq_of_nhds]
        refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun w => ?_
        rw [ContinuousMultilinearMap.compContinuousLinearMap_apply, phaseD_eq,
          iteratedFDeriv_dirD hO hVs _ hzO, ← Lmap_basis]
        have h2 : (Fin.cons (Lmap ν (basis i)) (fun k => Lmap ν (w k)) : Fin (n + 1) → Point d × ℝ) =
            fun k => Lmap ν ((Fin.cons (basis i) w : Fin (n + 1) → Point d) k) := by
          funext k
          refine Fin.cases ?_ (fun q => ?_) k <;> simp
        rw [h2]
        refine (ContinuousMultilinearMap.le_opNorm
          ((iteratedFDeriv ℝ (n + 1) V (y, t)).compContinuousLinearMap fun _ => Lmap ν)
          (Fin.cons (basis i) w)).trans_eq ?_
        rw [Fin.prod_univ_succ]
        simp [basis]
      refine h1.trans (hint.trans ?_)
      have h2 : CI (n + 1) ≤ CIN := by
        have h4 := Finset.single_le_sum (f := CI) (fun i _ => (hCI0 i).le)
          (Finset.mem_range.2 (show n + 1 < J + 2 by omega))
        exact h4.trans (le_add_of_nonneg_left zero_le_one)
      have h5 : CI (n + 1) * (CG * B) ≤ CIN * CG * B := by
        rw [mul_assoc CIN]
        exact mul_le_mul_of_nonneg_right h2 (mul_nonneg hCG0.le hB0)
      refine (div_le_div_of_nonneg_right h5 ht1.le).trans (hCDB (CIN * CG) ?_)
      have h6 : CIN * CG ≤ d * (CIN * CG) := le_mul_of_one_le_left (mul_nonneg hCIN0.le hCG0.le) hd1
      linarith only [hCD, h6, hCE0.le, hCG0.le]
    refine hfinal CD _ hCD0.le (le_add_of_nonneg_left hCW0.le) ?_
    refine (mul_le_mul_of_nonneg_left hgoal ht1.le).trans_eq ?_
    field_simp

end BoundaryLayers.Decay
