/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Found.NormalRecoveryAndHigherWeakJets.WeakCoordinates
public import Mathlib.Analysis.Matrix.Normed

/-! Tangential differentiation of the patch equation.
The flux commutator follows the differentiated coefficient term in AKMP L974–993. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology Matrix Matrix.Norms.Elementwise

noncomputable section

namespace BoundaryLayers.NormalJets

variable {q d m : ℕ}

@[expose] public def matrixOp {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J] :
    Matrix I J ℝ →L[ℝ] (Vec J →L[ℝ] Vec I) :=
  let L : (Vec J →ₗ[ℝ] Vec I) ≃ₗ[ℝ] (Vec J →L[ℝ] Vec I) := LinearMap.toContinuousLinearMap
  (L.toLinearMap.comp Matrix.toEuclideanLin.toLinearMap).toContinuousLinearMap

public theorem matrixOp_apply {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℝ) (v : Vec J) :
    matrixOp A v = vec (A *ᵥ fun i => v i) := rfl

@[expose] public def tensorMatrix (A : Coeff d m) (x : Point d) :
    Matrix (Fin d × Fin m) (Fin d × Fin m) ℝ :=
  Matrix.of fun i j => A x i.1 j.1 i.2 j.2

public theorem matrix_smooth {I J : Type*} [Fintype I] [Fintype J]
    {U : Set (Point d)} {B : Point d → Matrix I J ℝ}
    (hB : ∀ i j, ContDiffOn ℝ ∞ (fun x => B x i j) U) : ContDiffOn ℝ ∞ B U :=
  contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr (hB i)

public theorem matrix_deriv {I J : Type*} [Fintype I] [Fintype J]
    {B : Point d → Matrix I J ℝ} {x : Point d}
    (hB : ∀ i j, DifferentiableAt ℝ (fun y => B y i j) x) (a : Fin d) (i : I) (j : J) :
    derivCoord a B x i j = derivCoord a (fun y => B y i j) x := by
  have hr (i : I) : DifferentiableAt ℝ (fun y => B y i) x := differentiableAt_pi.mpr (hB i)
  change fderiv ℝ (fun y i => B y i) x (basis a) i j = _
  rw [fderiv_pi hr]
  change fderiv ℝ (fun y j => B y i j) x (basis a) j = _
  rw [fderiv_pi (hB i)]
  rfl

public theorem tensor_smooth {U : Set (Point d)} {A : Coeff d m}
    (hA : SmoothCoeffNear U A) : ContDiffOn ℝ ∞ (tensorMatrix A) U := by
  apply matrix_smooth
  intro i j
  obtain ⟨S, _, hs, hf⟩ := hA i.1 j.1 i.2 j.2
  exact hf.mono hs

public theorem tensor_apply (A : Coeff d m) (W : FluxField d m) (x : Point d) :
    matrixOp (tensorMatrix A x) (W x) = actOnGradient A W x := by
  ext i
  rw [matrixOp_apply]
  change ∑ j, A x i.1 j.1 i.2 j.2 * W x j = ∑ j, ∑ β, A x i.1 j i.2 β * W x (j, β)
  exact Fintype.sum_prod_type _

public theorem tensor_deriv {U : Set (Point d)} (hU : IsOpen U)
    {A : Coeff d m} (hA : ContDiffOn ℝ ∞ (tensorMatrix A) U)
    (a : Fin d) {x : Point d} (hx : x ∈ U) :
    derivCoord a (matrixOp ∘ tensorMatrix A) x =
      matrixOp (tensorMatrix (coeffPartial A a) x) := by
  have hD : DifferentiableAt ℝ (tensorMatrix A) x :=
    (hA.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have h := (matrixOp (I := Fin d × Fin m) (J := Fin d × Fin m)).hasFDerivAt.comp x hD.hasFDerivAt
  rw [derivCoord, h.fderiv]
  change matrixOp (derivCoord a (tensorMatrix A) x) = _
  congr 1
  ext i j
  have hpi : ContDiffOn ℝ ∞
      (fun y (i j : Fin d × Fin m) => tensorMatrix A y i j) U := hA
  have hentry (i j : Fin d × Fin m) :
      ContDiffOn ℝ ∞ (fun y => tensorMatrix A y i j) U :=
    contDiffOn_pi.mp (contDiffOn_pi.mp hpi i) j
  apply matrix_deriv _ a i j
  intro i j
  exact ((hentry i j).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

public theorem entry_bound {U : Set (Point d)} {A : Coeff d m} {M : ℝ}
    (hA : ScaledCoeffBound 1 1 U M A) {x : Point d} (hx : x ∈ U)
    (i j : Fin d) (α β : Fin m) :
    ‖A x i j α β‖ ≤ M ∧ ∀ a, ‖coeffPartial A a x i j α β‖ ≤ M := by
  refine ⟨?_, fun a => ?_⟩
  · simpa using hA i j α β 0 (by omega) x hx
  · have h := hA i j α β 1 le_rfl x hx
    rw [one_pow, one_mul, norm_iteratedFDeriv_one] at h
    exact (fderiv ℝ (fun y => A y i j α β) x).le_of_opNorm_le h _ |>.trans (by simp [basis])

public theorem matrix_norm {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I J ℝ} {M : ℝ} (hM : 0 ≤ M) (h : ∀ i j, ‖A i j‖ ≤ M) :
    ‖matrixOp A‖ ≤ (matrixOp (I := I) (J := J)).opNorm * M :=
  (matrixOp.le_opNorm A).trans (mul_le_mul_of_nonneg_left ((Matrix.norm_le_iff hM).mpr h)
    (norm_nonneg _))

public theorem grad_memLp {U : Set (Point d)} {v : Field d m} (hv : Test U v)
    (μ : Measure (Point d)) [IsLocallyFiniteMeasure μ] : MemLp (gradVec v) 2 μ :=
  (stack_memLp fun i => (hv.deriv i).memLp μ).1

public theorem grad_row (v : Field d m) (i : Fin d) :
    fluxRow (gradVec v) i = derivCoord i v :=
  row_stack (derivCoord · v) i

private theorem coeff_memLp {U : Set (Point d)} (hU : IsOpen U)
    {A : Coeff d m} {W : FluxField d m} {M : ℝ} (hM : 0 ≤ M)
    (hA : ContDiffOn ℝ ∞ (tensorMatrix A) U) (hb : ScaledCoeffBound 1 1 U M A)
    (hW : MemLp W 2 (volume.restrict U)) :
    MemLp (actOnGradient A W) 2 (volume.restrict U) ∧
      ∀ a, MemLp (actOnGradient (coeffPartial A a) W) 2 (volume.restrict U) := by
  have hT : ContDiffOn ℝ ∞ (matrixOp ∘ tensorMatrix A) U :=
    matrixOp.contDiff.comp_contDiffOn hA
  constructor
  · simpa only [Function.comp_apply, tensor_apply] using operator_memLp hU.measurableSet
      hT.continuousOn (fun x hx => matrix_norm hM fun i j =>
        (entry_bound hb hx i.1 j.1 i.2 j.2).1) hW
  · intro a
    have hD : ContDiffOn ℝ ∞ (derivCoord a (matrixOp ∘ tensorMatrix A)) U :=
      (hT.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
    have he : ∀ x ∈ U, derivCoord a (matrixOp ∘ tensorMatrix A) x (W x) =
        actOnGradient (coeffPartial A a) W x := fun x hx => by
      rw [tensor_deriv hU hA a hx, tensor_apply]
    apply MemLp.ae_eq ((ae_restrict_mem hU.measurableSet).mono he)
    exact operator_memLp hU.measurableSet hD.continuousOn (fun x hx => by
      rw [tensor_deriv hU hA a hx]
      exact matrix_norm hM fun i j => (entry_bound hb hx i.1 j.1 i.2 j.2).2 a) hW

private theorem flat_flux_ibp {flat : Bool} {R : ℝ} {a : Fin (q + 1)}
    {P Q : FluxField (q + 1) m} {v : Field (q + 1) m}
    (ha : FlatShift q flat a) (hv : Test (Metric.ball 0 R) v)
    (hP : MemLp P 2 (volume.restrict (flatRegion q flat ∩ Metric.ball 0 R)))
    (hQ : MemLp Q 2 (volume.restrict (flatRegion q flat ∩ Metric.ball 0 R)))
    (h : ∀ j, Weak (flatRegion q flat ∩ Metric.ball 0 R) a (fluxRow P j) (fluxRow Q j)) :
    (∫ x in flatRegion q flat ∩ Metric.ball 0 R, inner ℝ (P x) (gradVec (derivCoord a v) x)) =
      -(∫ x in flatRegion q flat ∩ Metric.ball 0 R, inner ℝ (Q x) (gradVec v x)) := by
  rw [row_pair_integral hP (grad_memLp (hv.deriv a) _),
    row_pair_integral hQ (grad_memLp hv _), ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [grad_row]
  rw [deriv_comm hv.1 j a]
  exact (h j).flat_test ha (row_memLp hP j) (row_memLp hQ j) (hv.deriv j)

private theorem weak_row {U : Set (Point d)} {a j : Fin d} {P Q : FluxField d m}
    (h : Weak U a P Q) : Weak U a (fluxRow P j) (fluxRow Q j) := by
  intro v hv
  have htest := operator_test (U := univ) isOpen_univ (A := fun _ => rowMap j)
    contDiffOn_const ⟨hv.1, hv.2.1, subset_univ _⟩
  have hs : tsupport (fun x => (rowMap j).adjoint (v x)) ⊆ tsupport v :=
    closure_mono fun x hx hz => hx (show (rowMap j).adjoint (v x) = 0 by rw [hz, map_zero])
  have h' := h _ ⟨htest.1, htest.2.1, hs.trans hv.2.2⟩
  have hd (x : Point d) : derivCoord a (fun y => (rowMap j).adjoint (v y)) x =
      (rowMap j).adjoint (derivCoord a v x) := by
    have hzero : derivCoord a (fun _ : Point d => rowMap j (m := m)) x = 0 := by
      simp [derivCoord]
    rw [operator_test_deriv (A := fun _ => rowMap j) (differentiableAt_const _)
      (hv.1.differentiable (by simp) x), hzero]
    simp

  change (∫ x in U, inner ℝ (rowMap j (P x)) (derivCoord a v x)) =
    -(∫ x in U, inner ℝ (rowMap j (Q x)) (v x))
  simpa only [hd, ContinuousLinearMap.adjoint_inner_right] using h'

end BoundaryLayers.NormalJets

namespace BoundaryLayers

open NormalJets

public theorem FlatTangentialEquation.proof : FlatTangentialEquation.Stmt := by
  intro q m flat R bc A f u G W Df V DG a D K hR ha hs M hM he hf hG hV hz
  let μ := volume.restrict K
  have hK : IsOpen K := (flat_open flat).inter Metric.isOpen_ball
  have hsK : ContDiffOn ℝ ∞ (tensorMatrix A) K :=
    (tensor_smooth hs).mono (inter_subset_inter_left _ subset_closure)
  have hM' : ScaledCoeffBound 1 1 K (max M 0) A :=
    fun i j α β k hk x hx => (hM i j α β k hk x hx).trans (le_max_left _ _)
  have hAc := coeff_memLp hK (le_max_right M 0) hsK hM' he.1.2.1
  have hAv := coeff_memLp hK (le_max_right M 0) hsK hM' hV.2.1
  let P := actOnGradient A W
  let Q := actOnGradient A V + actOnGradient (coeffPartial A a) W
  have hQ : MemLp Q 2 μ := hAv.1.add (hAc.2 a)
  have hT : ContDiffOn ℝ ∞ (matrixOp ∘ tensorMatrix A) K :=
    matrixOp.contDiff.comp_contDiffOn hsK
  have hPD : MemLp (fun x => derivCoord a (matrixOp ∘ tensorMatrix A) x (W x)) 2 μ := by
    apply MemLp.ae_eq _ (hAc.2 a)
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    rw [tensor_deriv hK hsK a hx, tensor_apply]
  have hPQ : Weak K a P Q := by
    have hWV := weak_rows he.1.2.1 hV.2.1 fun j =>
      (weak_coord he.1 a).comm (weak_coord he.1 j) (weak_coord hV j)
    have hw := hWV.operate hK hT
      (by simpa only [Function.comp_apply, tensor_apply] using hAc.1)
      (by simpa only [Function.comp_apply, tensor_apply] using hAv.1) hPD
    apply hw.congr (.of_forall fun x => tensor_apply A W x)
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    change matrixOp (tensorMatrix A x) (V x) + derivCoord a (matrixOp ∘ tensorMatrix A) x (W x) = Q x
    rw [tensor_deriv hK hsK a hx, tensor_apply, tensor_apply]
    rfl
  have hG' : MemLp G 2 μ := by
    have h := (stack_memLp (fun i => (hG i).1)).1
    convert h using 1
    funext x
    ext ⟨i, α⟩
    rfl
  have hDG : MemLp (fluxPartial DG a) 2 μ :=
    (stack_memLp fun i => row_memLp (hG i).2.1 a).1
  refine ⟨hV, hz, fun φ hφ hφB => ?_⟩
  have ht : Test (Metric.ball 0 R) φ := ⟨hφ.1, hφ.2.1, hφB⟩
  have hta := ht.deriv a
  have hsub := tsupport_fderiv_apply_subset (f := φ) ℝ (basis a)
  have h₀ := (he.2.2 _ ⟨hta.1, hta.2.1, fun hb => hsub.trans (hφ.2.2 hb)⟩ hta.2.2).2.2.2
  have h₁ := flat_flux_ibp ha ht hAc.1 hQ (fun j => weak_row (j := j) hPQ)
  have h₂ := (weak_coord hf a).flat_test ha hf.1 (row_memLp hf.2.1 a) ht
  have h₃ := flat_flux_ibp ha ht hG' hDG (fun j => by
    simpa only [show fluxPartial DG a = stack (fun i => fluxRow (DG i) a) from rfl, row_stack]
      using weak_coord (hG j) a)
  have hφG := grad_memLp ht μ
  have hI := pairing_integrable hAv.1 hφG
  have hJ := pairing_integrable (hAc.2 a) hφG
  refine ⟨hI, pairing_integrable (row_memLp hf.2.1 a) (ht.memLp μ),
    pairing_integrable (hDG.sub (hAc.2 a)) hφG, ?_⟩
  change (∫ x in K, inner ℝ (P x) (gradVec (derivCoord a φ) x)) = _ at h₀
  rw [volumeLoad, h₁, h₂, h₃] at h₀
  simp only [Q, Pi.add_apply, inner_add_left] at h₀
  rw [integral_add hI hJ] at h₀
  simp only [gradientPair, volumeLoad, Pi.sub_apply, inner_sub_left]
  rw [integral_sub (pairing_integrable hDG hφG) hJ]
  linarith only [h₀]

end BoundaryLayers
