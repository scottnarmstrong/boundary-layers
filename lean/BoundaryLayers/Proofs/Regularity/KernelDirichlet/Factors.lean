/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Kernel
import all BoundaryLayers.Proofs.Trace.DirichletL2PhaseKernel.DirichletKernel
import BoundaryLayers.Proofs.Cell.Effective.Main
import BoundaryLayers.Proofs.Cell.CellColumns.Main
import BoundaryLayers.Proofs.Expansion.StageInterior.Basic
import BoundaryLayers.Proofs.Expansion.JetCalculus.Derivative
import BoundaryLayers.Proofs.Expansion.JetCalculus.Product
import BoundaryLayers.Proofs.Expansion.JetCalculus.Conversion
import BoundaryLayers.Proofs.Data.AmbientComparisonEquationAndForcingBounds.Calculus

/-! Uniform smooth factors in the Dirichlet kernel. -/

open Set
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers.KernelDirichlet

variable {d m : ℕ}

local notation "𝕊(" d ")" => Set.prod (shell d) (univ : Set (Point d))

private theorem near {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (h : ContDiff ℝ ∞ f) (s : Set E) : SmoothNear s f :=
  ⟨univ, isOpen_univ, subset_univ _, h.contDiffOn⟩

private theorem pullback_jet {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {s : Set E} {s' : Set E'} {j : ℕ} {B : ℝ}
    (h : JetBound (ContinuousLinearMap.id ℝ E) j s (fun _ => B) f) (hf : SmoothNear s f)
    (L : E' →L[ℝ] E) (hL : ‖L‖ ≤ 1) (a : E)
    (hs : MapsTo (fun z => L z + a) s' s) :
    JetBound (ContinuousLinearMap.id ℝ E') j s' (fun _ => B) (fun z => f (L z + a)) := by
  have h' := h.comp_dir_of_norm_le_one L hL
  exact (h'.comp_affine hf L a _ (by simp)).mono_set hs

private theorem normalBlock_scale (H : Tensor d m) (n : Point d) (a : ℝ) :
    normalBlock H (a • n) = a ^ 2 • normalBlock H n := by
  ext i j
  simp only [normalBlock, Matrix.of_apply, PiLp.smul_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

private theorem block_det_nonzero (H : Tensor d m) {ell : ℝ} (he : 0 < ell)
    (hH : ∀ y ξ, ell * gradientNormSq ξ ≤ energyForm (fun _ => H) y ξ)
    {n : Point d} (hn : n ≠ 0) : (normalBlock H n).det ≠ 0 := by
  let ν := ‖n‖⁻¹ • n
  have hν : ‖ν‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  have hscale : ‖n‖ • ν = n := smul_inv_smul₀ (norm_ne_zero_iff.mpr hn) n
  have hD := (CellNormalInverse.proof d m ell H he hH ν hν).1.ne_zero
  rw [← hscale, normalBlock_scale, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))) hD

private theorem inverse_entry_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : E → Block m} {s : Set E}
    (h : ∀ a b, ContDiffOn ℝ ∞ (fun z => B z a b) s)
    (hd : ∀ z ∈ s, (B z).det ≠ 0) (a b : Fin m) :
    ContDiffOn ℝ ∞ (fun z => (B z)⁻¹ a b) s := by
  classical
  have det_smooth {B' : E → Block m}
      (h' : ∀ i j, ContDiffOn ℝ ∞ (fun z => B' z i j) s) :
      ContDiffOn ℝ ∞ (fun z => (B' z).det) s := by
    simp only [Matrix.det_apply']
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => h' (σ i) i)
  have hadj : ContDiffOn ℝ ∞ (fun z => (B z).adjugate a b) s := by
    simp only [Matrix.adjugate_apply]
    apply det_smooth
    intro i j
    by_cases hi : i = b
    · subst i
      simp only [Matrix.updateRow_self]
      exact contDiffOn_const
    · simpa [Matrix.updateRow_ne hi] using h i j
  apply ((det_smooth h).inv hd |>.mul hadj).congr
  intro z hz
  have hu : IsUnit (B z).det := isUnit_iff_ne_zero.mpr (hd z hz)
  have h := congrArg (fun M : Block m => M a b) (Matrix.nonsing_inv_apply (B z) hu)
  simpa only [Matrix.smul_apply, smul_eq_mul, Units.val_inv_eq_inv_val, IsUnit.unit_spec, Pi.inv_apply] using h

public theorem inverse_factor_bounds (d m : ℕ) (ell : ℝ) (M : ℕ → ℝ) (he : 0 < ell) :
    ∃ C : ℕ → ℝ, ∀ (A : Coeff d m) (χ χstar : Corrector d m) (H : Tensor d m),
      Elliptic ell A → SmoothCoefficients A → (∀ r, CoefficientBound r (M r) A) →
      HasCells A χ χstar H → ∀ a b : Fin m,
      ContDiffOn ℝ ∞ (fun z : Point d × Point d => (normalBlock H z.1)⁻¹ a b) 𝕊(d) ∧
      ∀ j z, z ∈ 𝕊(d) → ‖iteratedFDeriv ℝ j
        (fun z : Point d × Point d => (normalBlock H z.1)⁻¹ a b) z‖ ≤ C j := by
  classical
  let M' := max (M (1 + d + 2)) 0
  have hM' : 0 ≤ M' := le_max_right _ _
  obtain ⟨J, hJpos, hJ⟩ := CellCorrectorBounds.proof d m 1 ell M' he hM'
  obtain ⟨_, _, hE⟩ := CellHomogenizedEnergy.proof d m ell M' he hM'
  let R : ℝ := d * m * (M' * (1 + J))
  let Entries := Fin d → Fin d → Fin m → Fin m → ℝ
  let S : Set (Entries) := {H | ‖H‖ ≤ R ∧
    ∀ (ξ : Fin d → Fin m → ℝ), ell * gradientNormSq ξ ≤
      energyForm (fun _ => H) (0 : Point d) ξ}
  have henergy (ξ : Fin d → Fin m → ℝ) :
      Continuous (fun H : Entries => energyForm (fun _ => H) (0 : Point d) ξ) := by
    unfold energyForm
    fun_prop
  have hSsub : S ⊆ Metric.closedBall 0 R := by
    intro H hH
    simpa [Metric.mem_closedBall, dist_zero_right] using hH.1
  have hSclosed : IsClosed S := by
    have eq : S = Metric.closedBall (0 : Entries) R ∩ ⋂ ξ : Fin d → Fin m → ℝ,
        {H | ell * gradientNormSq ξ ≤ energyForm (fun _ => H) (0 : Point d) ξ} := by
      ext H
      simp [S, Metric.mem_closedBall, dist_zero_right]
    rw [eq]
    exact Metric.isClosed_closedBall.inter (isClosed_iInter fun ξ =>
      isClosed_le continuous_const (henergy ξ))
  let N : Set (Point d) := {n | 1 / 2 ≤ ‖n‖ ∧ ‖n‖ ≤ 2}
  have hNsub : N ⊆ Metric.closedBall 0 2 := by
    intro n hn
    simpa [Metric.mem_closedBall, dist_zero_right] using hn.2
  have hNclosed : IsClosed N :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have hK : IsCompact (S ×ˢ N) :=
    ((isCompact_closedBall _ _).of_isClosed_subset hSclosed hSsub).prod
      ((isCompact_closedBall _ _).of_isClosed_subset hNclosed hNsub)
  let block : Entries × Point d → Block m := fun z => normalBlock z.1 z.2
  have hblock (a b : Fin m) : ContDiff ℝ ∞ (fun z => block z a b) := by
    simp only [block, normalBlock, Matrix.of_apply]
    fun_prop
  let U := {z | (block z).det ≠ 0}
  have hU : IsOpen U := by
    have hdet : Continuous (fun z => (block z).det) := by
      simp only [Matrix.det_apply']
      exact continuous_finsetSum _ fun σ _ =>
        continuous_const.mul (continuous_finsetProd _ fun i _ => (hblock (σ i) i).continuous)
    exact isOpen_ne.preimage hdet
  have hKU : S ×ˢ N ⊆ U := by
    intro z hz
    apply block_det_nonzero z.1 he (fun _ ξ => hz.1.2 ξ)
    intro e
    have hh := hz.2.1
    rw [e, norm_zero] at hh
    norm_num at hh
  let F : Fin m → Fin m → Entries × Point d → ℝ := fun a b z => (block z)⁻¹ a b
  have hF (a b : Fin m) : ContDiffOn ℝ ∞ (F a b) U :=
    inverse_entry_smooth (fun i j => (hblock i j).contDiffOn) (fun _ hz => hz) a b
  have hC (a b : Fin m) (j : ℕ) : ∃ C : ℝ, ∀ z ∈ S ×ˢ N, ‖iteratedFDeriv ℝ j (F a b) z‖ ≤ C := by
    have hc := (hF a b).continuousOn_iteratedFDerivWithin (m := j) (by simp) hU.uniqueDiffOn
    exact hK.exists_bound_of_continuousOn ((hc.congr fun z hz =>
      (iteratedFDerivWithin_of_isOpen j hU hz).symm).mono hKU)
  choose C hC using hC
  refine ⟨fun j => ∑ a : Fin m, ∑ b : Fin m, ∑ i ∈ Finset.range (j+1), |C a b i|, ?_⟩
  intro A χ χstar H hEll hSmooth hM hCells a b
  have hM0 : CoefficientBound 0 M' A :=
    fun i hi y hy k l α β => (hM _ i (hi.trans (Nat.zero_le _)) y hy k l α β).trans (le_max_left _ _)
  have hM1 : CoefficientBound (1 + d + 2) M' A :=
    fun i hi y hy k l α β => (hM _ i hi y hy k l α β).trans (le_max_left _ _)
  let H' : Entries := H
  have hH : H' ∈ S := by
    refine ⟨?_, ?_⟩
    · have hR : 0 ≤ R := by positivity
      change ‖(show Fin d → Fin d → Fin m → Fin m → ℝ from H')‖ ≤ R
      simp only [pi_norm_le_iff_of_nonneg hR, Real.norm_eq_abs]
      exact effective_entry_bound hM' hM0 hCells (hJ A χ hEll hSmooth hM1 hCells.1)
    · change ∀ ξ, ell * gradientNormSq ξ ≤ energyForm (fun _ => H) 0 ξ
      rw [hCells.2.2.2.2.2.2.1]
      exact fun ξ => (hE A χ hEll hSmooth hM0 hCells.1 0 ξ).1
  let L : Point d × Point d →L[ℝ] Entries × Point d :=
    (0 : Point d × Point d →L[ℝ] Entries).prod (ContinuousLinearMap.fst ℝ _ _)
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    simp [L, Prod.norm_def, norm_nonneg]
  have hMap (z : Point d × Point d) : L z + (H', 0) = (H', z.1) := by
    change ((0 : Entries) + H', z.1 + 0) = _
    rw [zero_add, add_zero]
  have hm : MapsTo (fun z => L z + (H', 0)) 𝕊(d) (S ×ˢ N) := by
    intro z hz
    change L z + (H', 0) ∈ S ×ˢ N
    rw [hMap]
    exact ⟨hH, hz.1.1.le, hz.1.2.le⟩
  have hNear : SmoothNear (S ×ˢ N) (F a b) := ⟨U, hU, hKU, hF a b⟩
  have hsmooth : ContDiffOn ℝ ∞ (fun z : Point d × Point d => F a b (L z + (H', 0))) 𝕊(d) :=
    (hF a b).comp (L.contDiff.add contDiff_const).contDiffOn (fun _ hz => hKU (hm hz))
  refine ⟨by simpa only [hMap, F, block] using hsmooth, ?_⟩
  intro j z hz
  have hj : JetBound (ContinuousLinearMap.id ℝ _) j (S ×ˢ N)
      (fun _ => ∑ i ∈ Finset.range (j + 1), |C a b i|) (F a b) := by
    rw [JetBound.id_iff]
    intro i hi w hw
    exact (hC a b i w hw).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun k _ => abs_nonneg (C a b k)) (Finset.mem_range.mpr (by omega))))
  have hb := JetBound.id_iff.mp (pullback_jet hj hNear L hL (H', 0) hm) j le_rfl z hz
  refine (by simpa only [hMap, F, block] using hb : _ ≤ ∑ i ∈ Finset.range (j + 1), |C a b i|).trans ?_
  exact (Finset.single_le_sum
    (fun k _ => Finset.sum_nonneg (fun i _ => abs_nonneg (C a k i))) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun l _ =>
        Finset.sum_nonneg (fun i _ => abs_nonneg (C k l i)))) (Finset.mem_univ a))

/-- The smooth contribution of the adjoint cell flux before normal-block normalization. -/
@[expose] public def cellFactor (A : Coeff d m) (χ : Corrector d m)
    (a b : Fin m) (z : Point d × Point d) : ℝ :=
  ∑ k, z.1 k * conormal A z.1 (fun y => affine k a y + χ k a y) z.2 b

private theorem normal_jet (j : ℕ) (k : Fin d) :
    JetBound (ContinuousLinearMap.id ℝ (Point d × Point d)) j 𝕊(d) (fun _ => 2)
      (fun z => z.1 k) := by
  let L : Point d × Point d →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).comp (ContinuousLinearMap.fst ℝ _ _)
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    simpa [L] using (PiLp.norm_apply_le z.1 k).trans (norm_fst_le z)
  rw [JetBound.id_iff]
  intro i hi z hz
  change ‖iteratedFDeriv ℝ i L z‖ ≤ 2
  cases i with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact (PiLp.norm_apply_le z.1 k).trans hz.1.2.le
  | succ i =>
    cases i with
    | zero =>
      rw [norm_iteratedFDeriv_one, L.fderiv]
      exact hL.trans (by norm_num)
    | succ i =>
      rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ L = fun _ => L from funext fun _ => L.fderiv]
      simp [iteratedFDeriv_succ_const]

public theorem normal_factor_bound (j : ℕ) (k : Fin d) (z : Point d × Point d) (hz : z ∈ 𝕊(d)) :
    ‖iteratedFDeriv ℝ j (fun z : Point d × Point d => z.1 k) z‖ ≤ 2 :=
  JetBound.id_iff.mp (normal_jet j k) j le_rfl z hz

private theorem affine_coord_const (k j : Fin d) (a : Fin m) (y : Point d) :
    derivCoord j (affine k a) y = basis j k • basis a :=
  affine_derivative k a y (basis j)

public theorem cell_factor_bounds (d m : ℕ) (ell : ℝ) (M : ℕ → ℝ) (he : 0 < ell) :
    ∃ C : ℕ → ℝ, ∀ (A : Coeff d m) (χ : Corrector d m),
      Elliptic ell A → SmoothCoefficients A → (∀ r, CoefficientBound r (M r) A) →
      IsCorrector A χ → ∀ a b : Fin m,
      ContDiff ℝ ∞ (cellFactor A χ a b) ∧ (∀ n, Periodic (fun θ => cellFactor A χ a b (n, θ))) ∧
      ∀ j z, z ∈ 𝕊(d) → ‖iteratedFDeriv ℝ j (cellFactor A χ a b) z‖ ≤ C j := by
  classical
  have hForOrder (r : ℕ) : ∃ B : ℝ, ∀ (A : Coeff d m) (χ : Corrector d m),
      Elliptic ell A → SmoothCoefficients A → (∀ r, CoefficientBound r (M r) A) →
      IsCorrector A χ → ∀ a b : Fin m,
      ContDiff ℝ ∞ (cellFactor A χ a b) ∧ (∀ n, Periodic (fun θ => cellFactor A χ a b (n, θ))) ∧
      ∀ z ∈ 𝕊(d), ‖iteratedFDeriv ℝ r (cellFactor A χ a b) z‖ ≤ B := by
    let M' := max (M (r + 1 + d + 2)) 0
    obtain ⟨J, _, hJ⟩ := CellCorrectorBounds.proof d m (r + 1) ell M' he (le_max_right _ _)
    let G := max 1 (d : ℝ) ^ (r + 1) * J
    let B := (d : ℝ) * d * d * m * (2 ^ r * 2 * (2 ^ r * 2 * (2 ^ r * M' * (1 + G))))
    refine ⟨B, ?_⟩
    intro A χ hE hA hM hχ a b
    have hM' : CoefficientBound (r + 1 + d + 2) M' A :=
      fun i hi y hy k l α β => (hM _ i hi y hy k l α β).trans (le_max_left _ _)
    let coeff (i j : Fin d) (β : Fin m) (z : Point d × Point d) := A z.2 i j b β
    let grad (k j : Fin d) (β : Fin m) (z : Point d × Point d) :=
      (basis j k • (basis a : Value m)) β + derivCoord j (χ k a) z.2 β
    have sc (i j : Fin d) (β : Fin m) : ContDiff ℝ ∞ (coeff i j β) :=
      (hA.2 i j b β).comp contDiff_snd
    have sg (k j : Fin d) (β : Fin m) : ContDiff ℝ ∞ (grad k j β) := by
      let P : Value m →L[ℝ] ℝ := PiLp.proj 2 _ β
      have hd : ContDiff ℝ ∞ (fun y => derivCoord j (χ k a) y) :=
        ((hχ k a).1.fderiv_right (by simp)).clm_apply contDiff_const
      exact contDiff_const.add ((P.contDiff.comp hd).comp contDiff_snd)
    have sn (k : Fin d) : ContDiff ℝ ∞ (fun z : Point d × Point d => z.1 k) :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp contDiff_fst
    have hf : cellFactor A χ a b = fun z =>
        ∑ k, z.1 k * ∑ i, z.1 i * ∑ j, ∑ β, coeff i j β z * grad k j β z := by
      funext z
      unfold cellFactor conormal
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, flux, vec,
        coeff, grad]
      refine Finset.sum_congr rfl fun k _ => congrArg (z.1 k * ·) ?_
      refine Finset.sum_congr rfl fun i _ => congrArg (z.1 i * ·) ?_
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => ?_
      congr 1
      have ha : DifferentiableAt ℝ (affine k a) z.2 := (affineCLM k a).differentiableAt
      have hc := ((hχ k a).1.differentiable (by simp)) z.2
      change fderiv ℝ (affine k a + χ k a) z.2 (basis j) β = _
      rw [(ha.hasFDerivAt.add hc.hasFDerivAt).fderiv, add_apply, PiLp.add_apply]
      change derivCoord j (affine k a) z.2 β + _ = ((basis j k) • (basis a : Value m)) β + _
      rw [affine_coord_const]
      rfl
    let L : Point d × Point d →L[ℝ] Point d := ContinuousLinearMap.snd ℝ _ _
    have hL : ‖L‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => by simpa [L] using norm_snd_le z)
    have hc (i j : Fin d) (β : Fin m) :
        JetBound (ContinuousLinearMap.id ℝ _) r 𝕊(d) (fun _ => M') (coeff i j β) := by
      have hC : CoefficientBound r M' A :=
        fun i hi y hy k l α γ => hM' i (hi.trans (by omega)) y hy k l α γ
      simpa [coeff, L] using pullback_jet (StageInterior.coeff_jet hA hC i j b β)
        (near (hA.2 i j b β) univ) L hL 0 (mapsTo_univ _ _)
    have hg (k j : Fin d) (β : Fin m) :
        JetBound (ContinuousLinearMap.id ℝ _) r 𝕊(d) (fun _ => 1 + G) (grad k j β) := by
      let P : Value m →L[ℝ] ℝ := PiLp.proj 2 _ β
      have hP : ‖P‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => by simpa [P] using PiLp.norm_apply_le v β)
      have hχjet := JetBound.of_cellJetBound (hχ k a).1 (hJ A χ hE hA hM' hχ k a)
      have hs := near (hχ k a).1 univ
      have hd : SmoothNear univ (fun y => derivCoord j (χ k a) y) := hs.fderiv_apply (basis j)
      have hj' : JetBound (ContinuousLinearMap.id ℝ _) r univ (fun _ => G)
          (fun y => derivCoord j (χ k a) y) := by
        simpa [G, derivCoord, basis_norm] using hχjet.fderiv_apply hs (basis j)
      have hproj := (hj'.clm_comp hd P).mono fun _ _ =>
        mul_le_of_le_one_left (hj'.nonneg (mem_univ (0 : Point d))) hP
      have hp : JetBound (ContinuousLinearMap.id ℝ _) r 𝕊(d) (fun _ => G)
          (fun z : Point d × Point d => derivCoord j (χ k a) z.2 β) := by
        have hsm : SmoothNear univ (fun y => P (derivCoord j (χ k a) y)) := hd.clm_comp P
        simpa [P, L] using pullback_jet hproj hsm L hL 0 (mapsTo_univ _ _)
      have hconst : JetBound (ContinuousLinearMap.id ℝ (Point d × Point d)) r 𝕊(d) (fun _ => 1)
          (fun _ => (basis j k • (basis a : Value m)) β) := by
        rw [JetBound.id_iff]
        intro i hi z hz
        cases i with
        | zero =>
          rw [norm_iteratedFDeriv_zero]
          refine (PiLp.norm_apply_le _ _).trans ?_
          rw [norm_smul, basis_norm, mul_one]
          exact (PiLp.norm_apply_le (basis j) k).trans_eq (basis_norm j)
        | succ i => simp [iteratedFDeriv_succ_const]
      exact hconst.add hp (near contDiff_const _) ⟨univ, isOpen_univ, subset_univ _,
        (P.contDiff.comp (((hχ k a).1.fderiv_right (by simp)).clm_apply
          (contDiff_const (c := basis j)))).comp contDiff_snd |>.contDiffOn⟩
    have sp (k i j : Fin d) (β : Fin m) :
        ContDiff ℝ ∞ (fun z => coeff i j β z * grad k j β z) := (sc i j β).mul (sg k j β)
    have sSum (k i : Fin d) : ContDiff ℝ ∞ (fun z =>
        ∑ j, ∑ β, coeff i j β z * grad k j β z) :=
      ContDiff.sum fun j _ => ContDiff.sum fun β _ => sp k i j β
    have sOuter (k : Fin d) : ContDiff ℝ ∞ (fun z =>
        ∑ i, z.1 i * ∑ j, ∑ β, coeff i j β z * grad k j β z) :=
      ContDiff.sum fun i _ => (sn i).mul (sSum k i)
    rw [hf]
    refine ⟨ContDiff.sum (fun k _ => (sn k).mul (sOuter k)), ?_, ?_⟩
    · intro n θ z
      have hper (k j : Fin d) (β : Fin m) :
          grad k j β (n, θ + lattice z) = grad k j β (n, θ) := by
        have h := DataComparisonAux.periodic_jet (hχ k a).2.1 1 θ z
        have hd := congrArg (fun F => F (fun _ => basis j)) h
        simp only [iteratedFDeriv_one_apply] at hd
        unfold grad derivCoord
        congr 1
        exact congrArg (fun v : Value m => v β) hd
      simp only [hper, coeff, hA.1 θ z]
    · intro z hz
      have hj := JetBound.finset_sum Finset.univ (fun k _ =>
        (normal_jet r k).mul
          (JetBound.finset_sum Finset.univ (fun i _ =>
            (normal_jet r i).mul
              (JetBound.finset_sum Finset.univ (fun j _ =>
                JetBound.finset_sum Finset.univ (fun β _ =>
                  (hc i j β).mul (hg k j β) (near (sc i j β) _) (near (sg k j β) _))
                  (fun β _ => near (sp k i j β) _))
                (fun j _ => near (ContDiff.sum fun β _ => sp k i j β) _))
              (near (sn i) _) (near (sSum k i) _))
            (fun i _ => near ((sn i).mul (sSum k i)) _))
          (near (sn k) _) (near (sOuter k) _))
        (fun k _ => near ((sn k).mul (sOuter k)) _)
      have h := JetBound.id_iff.mp hj r le_rfl z hz
      refine h.trans_eq ?_
      simp [B]
      ring
  choose B hB using hForOrder
  exact ⟨B, fun A χ hE hA hM hχ a b =>
    ⟨(hB 0 A χ hE hA hM hχ a b).1, (hB 0 A χ hE hA hM hχ a b).2.1,
      fun j => (hB j A χ hE hA hM hχ a b).2.2⟩⟩

end BoundaryLayers.KernelDirichlet
