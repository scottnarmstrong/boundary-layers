/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Phase.Layer
public import BoundaryLayers.Statements.Regularity.Analytic
import BoundaryLayers.Proofs.Cell.CellColumns.Main
import BoundaryLayers.Proofs.Cell.Fourier.Main
import BoundaryLayers.Proofs.Cell.Poisson.Main
import BoundaryLayers.Proofs.Expansion.Decay.Forced
import BoundaryLayers.Proofs.Phase.MovingCalculusAndModalGreen.MovingCalculus
import BoundaryLayers.Proofs.Phase.MultiplierEstimateAndKernelAction.KernelAction
import BoundaryLayers.Proofs.Phase.WeightedSpectraAndLattice.SpectrumParseval
import BoundaryLayers.Proofs.Regularity.Ball.Layer
import BoundaryLayers.Proofs.Regularity.Ball.Modes
import BoundaryLayers.Proofs.Regularity.BallExact.Modal
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Normed.Ring.Units
import all BoundaryLayers.Proofs.Cell.CellColumns.CellColumns
import all BoundaryLayers.Proofs.Cell.FirstFlux.FirstFlux
import all BoundaryLayers.Proofs.Cell.Poisson.Poisson
import all BoundaryLayers.Proofs.Phase.AccretiveWeightedOperator.WeightedOperator
import all BoundaryLayers.Proofs.Regularity.BallExact.Exact
import all BoundaryLayers.Proofs.Regularity.KernelNeumann.Main
import all BoundaryLayers.Proofs.Regularity.Symbol.Exact

/-! Analytic cell columns and flux potentials. -/

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff

noncomputable section

namespace BoundaryLayers.CellAnalytic

-- The diagonal maps encode the projection, change of weights, and flux potentials.
def diagonal {d : ℕ} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (B : PhaseMode d → E →L[ℂ] F) (C : ℝ) (hC : 0 ≤ C) (hB : ∀ k, ‖B k‖ ≤ C) :
    PhaseSeq d E →L[ℂ] PhaseSeq d F := by
  let y (x : PhaseSeq d E) : PhaseSeq d F :=
    ⟨fun k => B k (x k), (lp.memℓp (C • x)).mono' fun k => by
      change ‖B k (x k)‖ ≤ ‖C • x k‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC]
      exact (B k).le_of_opNorm_le (hB k) _⟩
  refine LinearMap.mkContinuous
    { toFun := y
      map_add' := fun x z => by
        apply lp.ext
        funext k
        exact map_add (B k) (x k) (z k)
      map_smul' := fun c x => by
        apply lp.ext
        funext k
        exact map_smul (B k) c (x k) }
    C fun x => ?_
  calc
    ‖y x‖ ≤ ‖C • x‖ := by
      apply lp.norm_mono (by norm_num)
      intro k
      change ‖B k (x k)‖ ≤ ‖C • x k‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC]
      exact (B k).le_of_opNorm_le (hB k) _
    _ = C * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC]

theorem diagonal_apply {d : ℕ} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (B : PhaseMode d → E →L[ℂ] F) (C : ℝ) (hC : 0 ≤ C) (hB : ∀ k, ‖B k‖ ≤ C)
    (x : PhaseSeq d E) (k : PhaseMode d) :
    diagonal B C hC hB x k = B k (x k) := rfl

private theorem unit_of_accretive {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A : E →L[ℂ] E) {c : ℝ} (hc : 0 < c)
    (hA : ∀ x, c * ‖x‖ ^ 2 ≤ (inner ℂ x (A x)).re) :
    IsUnit (A.restrictScalars ℝ) := by
  let := InnerProductSpace.complexToReal (G := E)
  let R := A.restrictScalars ℝ
  let B := (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).comp R
  have hB : IsCoercive B := by
    refine ⟨c, hc, fun x => ?_⟩
    change c * ‖x‖ * ‖x‖ ≤ (inner ℂ (A x) x).re
    rw [← inner_conj_symm (𝕜 := ℂ) (A x) x, Complex.conj_re, mul_assoc, ← pow_two]
    exact hA x
  let e := hB.continuousLinearEquivOfBilin
  have he : (e : E →L[ℝ] E) = R := by
    ext x
    exact (hB.unique_continuousLinearEquivOfBilin (v := x) (f := R x) fun w => rfl).symm
  refine ⟨⟨R, e.symm, ?_, ?_⟩, rfl⟩
  · rw [← he]
    ext x
    exact e.apply_symm_apply x
  · rw [← he]
    ext x
    exact e.symm_apply_apply x

theorem analytic_cell {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (P L₀ L₁ : E →L[ℂ] E) (η₀ : ℝ) (v : E)
    (hPP : ∀ x, P (P x) = P x)
    (hP : ∀ x y, inner ℂ x (P y) = inner ℂ (P x) y)
    {c : ℝ} (hc : 0 < c) (hL₀ : ∀ x, c * ‖x‖ ^ 2 ≤ (inner ℂ x (L₀ x)).re) :
    ∃ X : ℝ → E, AnalyticAt ℝ X η₀ ∧ ∀ᶠ η in 𝓝 η₀, ∀ x,
      P (x - v) = x - v → P ((L₀ + (η - η₀) • L₁) x) = 0 → X η = x := by
  let Q : E →L[ℂ] E := 1 - P
  let L (η : ℝ) : E →L[ℂ] E := L₀ + (η - η₀) • L₁
  let T (η : ℝ) : E →L[ℝ] E := ((P * L η * P) + Q).restrictScalars ℝ
  have hQ (x : E) : Q x = x - P x := rfl
  have hT (η : ℝ) (x : E) : T η x = P (L η (P x)) + Q x := rfl
  have hLc : AnalyticAt ℝ L η₀ :=
    analyticAt_const.add ((analyticAt_id.sub analyticAt_const).smul analyticAt_const)
  have hTc : AnalyticAt ℝ T η₀ := by
    have h : AnalyticAt ℝ (fun η => P * L η * P + Q) η₀ :=
      ((analyticAt_const.mul hLc).mul analyticAt_const).add analyticAt_const
    exact (ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).analyticAt _ |>.comp h
  have hunit : IsUnit (T η₀) := by
    apply unit_of_accretive _ (lt_min hc zero_lt_one)
    intro x
    have horth : inner ℂ (P x) (Q x) = 0 := by
      rw [hQ, inner_sub_right, hP (P x) x, hPP, sub_self]
    have he : ‖x‖ ^ 2 = ‖P x‖ ^ 2 + ‖Q x‖ ^ 2 := by
      have hh : P x + Q x = x := by rw [hQ]; abel
      have hn := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) (P x) (Q x) horth
      simpa only [hh, pow_two] using hn
    have hq : inner ℂ x (Q x) = inner ℂ (Q x) (Q x) := by
      rw [hQ x, inner_sub_left]
      rw [show inner ℂ (P x) (x - P x) = 0 from horth, sub_zero]
    change min c 1 * ‖x‖ ^ 2 ≤ (inner ℂ x (T η₀ x)).re
    have hqn : (inner ℂ (Q x) (Q x)).re = ‖Q x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [hT, inner_add_right, hP, Complex.add_re, hq, hqn, he, mul_add]
    have hL : L η₀ = L₀ := by simp [L]
    rw [hL]
    exact add_le_add
      ((mul_le_mul_of_nonneg_right (min_le_left c 1) (sq_nonneg _)).trans (hL₀ _))
      (by simpa using mul_le_mul_of_nonneg_right (min_le_right c 1) (sq_nonneg ‖Q x‖))
  let r (η : ℝ) := -P (L η v)
  have hrc : AnalyticAt ℝ r η₀ := by
    have h := ((ContinuousLinearMap.apply ℂ E v).restrictScalars ℝ).analyticAt (L η₀) |>.comp hLc
    exact ((P.restrictScalars ℝ).analyticAt _ |>.comp h).neg
  have hi : AnalyticAt ℝ (fun η => Ring.inverse (T η)) η₀ :=
    by
      have ha : AnalyticAt ℝ (Ring.inverse : (E →L[ℝ] E) → (E →L[ℝ] E)) (T η₀) := by
        rw [← hunit.unit_spec]
        exact analyticAt_inverse (𝕜 := ℝ) hunit.unit
      exact ha.comp hTc
  let X (η : ℝ) := v + Ring.inverse (T η) (r η)
  have hX : AnalyticAt ℝ X η₀ := by
    have ha := ((ContinuousLinearMap.apply ℝ E).analyticAt_bilinear _).comp (hrc.prod hi)
    exact analyticAt_const.add (show AnalyticAt ℝ (fun η => Ring.inverse (T η) (r η)) η₀ from ha)
  refine ⟨X, hX, ?_⟩
  have hu : ∀ᶠ η in 𝓝 η₀, IsUnit (T η) :=
    hTc.continuousAt.eventually (Units.isOpen.mem_nhds hunit)
  filter_upwards [hu] with η hη x hx hf
  have hr : T η (x - v) = r η := by
    rw [hT, hx, hQ, hx, sub_self, add_zero, map_sub, map_sub]
    change P (L η x) = 0 at hf
    rw [hf, zero_sub]
  have hi' := congrArg (fun R : E →L[ℝ] E => R (x - v)) (Ring.inverse_mul_cancel (T η) hη)
  change Ring.inverse (T η) (T η (x - v)) = x - v at hi'
  rw [hr] at hi'
  change v + Ring.inverse (T η) (r η) = x
  rw [hi']
  abel

open RegShifted

variable {d m : ℕ}

theorem slice_derivative {u : Field d m} (hu : TorusSmooth u) (i : Fin d) (k : PhaseMode d) (α : Fin m) :
    phaseSlice (derivCoord i u) k α = cellSymbol k (basis i) * phaseSlice u k α := by
  have hs := contDiff_euclidean.mp hu.1 α
  have hp : Periodic (fun y => u y α) := fun y z => congrArg (fun v : Value m => v α) (hu.2 y z)
  have h := TorusFourierDerivative.proof d _ (ofReal_smooth hs hp) (basis i) k
  change cellCoeff (fun y => (derivCoord i u y α : ℂ)) k =
    cellSymbol k (basis i) * cellCoeff (fun y => (u y α : ℂ)) k
  rw [← h]
  congr 1
  funext y
  rw [fderiv_ofReal (hs.differentiable (by simp)).differentiableAt,
    fderiv_coord (hu.1.differentiable (by simp)).differentiableAt]
  rfl

theorem slice_mean {u : Field d m} (hu : Integrable u (torus d)) (α : Fin m) :
    phaseSlice u 0 α = (average u α : ℂ) := by
  change cellCoeff (fun y => (u y α : ℂ)) 0 = _
  rw [coeff_zero]
  exact integral_complex_ofReal.trans (congrArg Complex.ofReal (eval_integral_piLp (fun γ => hu.eval_piLp γ) α).symm)

abbrev cellFluxArray (A : Coeff d m) (χ : Corrector d m) (l : Fin d) (β : Fin m) : FluxField d m :=
  fun y => vec fun a : Fin d × Fin m => flux A (fun z => affine l β z + χ l β z) a.1 y a.2

theorem weighted_cell_field (A : Coeff d m) (χ : Corrector d m)
    {ε : ℝ} {s : ℤ} (hε : 0 < ε)
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (hA : SmoothCoefficients A) (hL : PhaseKernelRep A ε s L) (hχ : IsCorrector A χ)
    (l : Fin d) (β : Fin m) :
    ∃ X : PhaseSeq d (PhaseGrad d m),
      (∀ k, k ≠ 0 → X k = phaseWeight ε s k •
        (Complex.I • phaseNormal (phaseFreq k) (phaseSlice (χ l β) k))) ∧
      X 0 = EuclideanSpace.single (l, β) 1 ∧
      (∀ k, phaseContract (phaseFreq k) (L X k) = 0) ∧
      PhaseRep ε s (phaseSlice (cellFluxArray A χ l β)) (L X) := by
  classical
  let u := χ l β
  have hu : TorusSmooth u := ⟨(hχ l β).1, (hχ l β).2.1⟩
  let c (a : Fin d × Fin m) : ℝ := if a = (l, β) then 1 else 0
  let e : FluxField d m := fun y => vec fun a => c a + derivCoord a.1 u y a.2
  have hd (i : Fin d) : TorusSmooth (derivCoord i u) :=
    ((TorusSmoothData.proof d u hu).1 [i]).1
  have he : TorusSmooth e := by
    refine ⟨contDiff_euclidean.mpr fun a => contDiff_const.add (contDiff_euclidean.mp (hd a.1).1 a.2), ?_⟩
    intro y z
    ext a
    exact congrArg (fun v : Value m => c a + v a.2) ((hd a.1).2 y z)
  have hgrad (i : Fin d) (α : Fin m) (y : Point d) :
      derivCoord i (fun z => affine l β z + u z) y α = e y (i, α) := by
    unfold derivCoord at *
    rw [fderiv_fun_add ((affine_smooth l β).differentiable (by simp) y)
      (hu.1.differentiable (by simp) y), add_apply, PiLp.add_apply]
    have ha := congrArg (fun z : Value m => z α) (affine_deriv l i β y)
    change fderiv ℝ (affine l β) y (basis i) α = _ at ha
    rw [ha]
    change (basis i l • basis β : Value m) α + _ = c (i, α) + _
    congr 1
    simp only [c, Prod.mk.injEq, basis, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
    by_cases hi : i = l <;> by_cases hα : α = β <;> simp_all [eq_comm]
  have hf : actOnGradient A e = cellFluxArray A χ l β := by
    funext y
    ext a
    change (∑ j, ∑ γ, A y a.1 j a.2 γ * e y (j, γ)) =
      ∑ j, ∑ γ, A y a.1 j a.2 γ * derivCoord j (fun z => affine l β z + u z) y γ
    simp only [hgrad]
  obtain ⟨X, hX, _⟩ := (PhaseSpectrumParseval.proof e he).2.2 ε s hε
  have hLX : PhaseRep ε s (phaseSlice (cellFluxArray A χ l β)) (L X) := by
    rw [← hf]
    exact PhaseKernelAction.proof A ε s hA hε L hL e he X hX
  have he_k (k : PhaseMode d) : phaseSlice e k =
      (if k = 0 then EuclideanSpace.single (l, β) (1 : ℂ) else 0) +
        Complex.I • phaseNormal (phaseFreq k) (phaseSlice u k) := by
    ext a
    have hs := contDiff_euclidean.mp (hd a.1).1 a.2
    have hp : Periodic (fun y => derivCoord a.1 u y a.2) :=
      fun y z => congrArg (fun v : Value m => v a.2) ((hd a.1).2 y z)
    change cellCoeff (fun y => ((c a + derivCoord a.1 u y a.2 : ℝ) : ℂ)) k = _
    rw [show (fun y => ((c a + derivCoord a.1 u y a.2 : ℝ) : ℂ)) =
      fun y => (c a : ℂ) + (derivCoord a.1 u y a.2 : ℂ) by
        funext y; exact Complex.ofReal_add _ _]
    rw [coeff_add ⟨contDiff_const, fun _ _ => rfl⟩ (ofReal_smooth hs hp), coeff_const]
    change _ + phaseSlice (derivCoord a.1 u) k a.2 = _
    rw [slice_derivative hu, symbol_basis, mul_assoc, PiLp.add_apply, PiLp.smul_apply]
    congr 1
    split_ifs <;> simp [c, PiLp.single_apply, apply_ite Complex.ofReal]
  refine ⟨X, fun k hk => ?_, ?_, fun k => ?_, hLX⟩
  · rw [hX k, he_k, ite_eq_right hk, zero_add]
  · rw [hX 0, he_k]
    have hf0 : phaseFreq (0 : PhaseMode d) = 0 := by ext i; simp [freq_apply]
    have hn : phaseNormal (0 : Point d) (phaseSlice u 0) = 0 := by ext a; simp [phaseNormal]
    rw [ite_eq_left rfl, hf0, hn, smul_zero, add_zero]
    have hlat : lattice (0 : PhaseMode d) = 0 := by ext i; simp [lattice, vec]
    simp [phaseWeight, hlat]
  · rw [hLX k, ← phaseContractCLM_apply, (phaseContractCLM _).map_smul_of_tower, phaseContractCLM_apply]
    suffices phaseContract (phaseFreq k) (phaseSlice (cellFluxArray A χ l β) k) = 0 by
      rw [this, smul_zero]
    ext α
    let F (i : Fin d) := flux A (fun z => affine l β z + u z) i
    have hF (i : Fin d) : TorusSmooth (F i) :=
      corrected_flux_smooth CellAffineReduction.proof hA hχ i l β
    have hD (i : Fin d) : TorusSmooth (derivCoord i (F i)) :=
      ((TorusSmoothData.proof d _ (hF i)).1 [i]).1
    let g (i : Fin d) (y : Point d) := (derivCoord i (F i) y α : ℂ)
    have hg (i : Fin d) : TorusSmooth (g i) := ofReal_smooth
      (contDiff_euclidean.mp (hD i).1 α) fun y z =>
        congrArg (fun v : Value m => v α) ((hD i).2 y z)
    have hzero : (fun y => ∑ i, g i y) = fun _ => 0 := by
      funext y
      have hy := (hχ l β).2.2.2.2 y
      rw [ellipticOp, neg_eq_zero] at hy
      have hh := congrArg (fun v : Value m => v α) hy
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.zero_apply] at hh
      dsimp [g, F, u]
      exact_mod_cast hh
    have h := coeff_sum Finset.univ g hg k
    rw [hzero, coeff_const, ite_self] at h
    have hder (i : Fin d) : cellCoeff (g i) k =
        cellSymbol k (basis i) * phaseSlice (F i) k α := slice_derivative (hF i) i k α
    simp only [hder, symbol_basis, mul_assoc, ← Finset.mul_sum] at h
    exact (mul_eq_zero.mp h.symm).resolve_left Complex.I_ne_zero

variable {d m : ℕ}

theorem family_smooth (A B : Coeff d m) (hA : SmoothCoefficients A) (hB : SmoothCoefficients B) (η : ℝ) :
    SmoothCoefficients (affineFamily A B η) := by
  refine ⟨fun y z => ?_, fun i j α β => ?_⟩
  · unfold affineFamily
    rw [hA.1 y z, hB.1 y z]
  · change ContDiff ℝ ∞ (fun y => A y i j α β + η * B y i j α β)
    exact (hA.2 i j α β).add (contDiff_const.mul (hB.2 i j α β))

private theorem weighted_kernel {A : Coeff d m} (hA : SmoothCoefficients A)
    (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1) (s : ℤ) :
    ∃ L, PhaseKernelRep A ε s L := by
  let p := s.natAbs + 1
  obtain ⟨M, hM, hb⟩ := Decay.exists_coefficientBound hA (p + d + 2)
  obtain ⟨_, _, hdec⟩ := kernel_decay d p
  let a (l : PhaseMode d) := cellWeight l ^ p * ‖phaseKernel A l‖
  have hs : Summable a := (hdec m M hM A hA hb).1
  have ha (l : PhaseMode d) : 0 ≤ a l := by dsimp [a, cellWeight]; positivity
  let B (l k : PhaseMode d) :=
    ((phaseWeight ε s k / phaseWeight ε s (k - l) : ℝ) : ℂ) • phaseKernel A l
  let C (l : PhaseMode d) := (1 + (s.natAbs : ℝ) * ε) * a l
  have hC (l : PhaseMode d) : 0 ≤ C l := mul_nonneg (by positivity) (ha l)
  have hB (l k : PhaseMode d) : ‖B l k‖ ≤ C l := by
    have h := ratio_diff hε hε' s k (k - l)
    rw [show k - (k - l) = l by abel] at h
    have hw : 1 ≤ cellWeight l ^ p := one_le_pow₀ (by unfold cellWeight; linarith [norm_nonneg (lattice l)])
    have hratio : |phaseWeight ε s k / phaseWeight ε s (k-l)| ≤
        (1 + (s.natAbs : ℝ) * ε) * cellWeight l ^ p := by
      calc
        _ ≤ |phaseWeight ε s k / phaseWeight ε s (k-l) - 1| + 1 := by
          convert abs_add_le (phaseWeight ε s k / phaseWeight ε s (k-l) - 1) 1 using 1
          · ring_nf
          · rw [abs_one]
        _ ≤ _ := by linarith
    dsimp only [B, C, a]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hratio (norm_nonneg _)
  obtain ⟨L, _, hL⟩ := sum_shift B C hC hB (hs.mul_left _)
  refine ⟨L, fun j k x => ?_⟩
  rw [hL]
  dsimp only [B]
  rw [show k - (k - j) = j by abel, smul_apply]
  exact (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm

private theorem kernel_centered (A B : Coeff d m) (hA : SmoothCoefficients A)
    (hB : SmoothCoefficients B) (η η₀ : ℝ) (k : PhaseMode d) (x : PhaseGrad d m) :
    phaseKernel (affineFamily A B η) k x =
      phaseKernel (affineFamily A B η₀) k x + (η - η₀) • phaseKernel B k x := by
  ext a
  simp only [kernel_apply, PiLp.add_apply, PiLp.smul_apply,
    RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  let f (y : Point d) := A y a.1 b.1 a.2 b.2
  let g (y : Point d) := B y a.1 b.1 a.2 b.2
  let h (y : Point d) := (f y : ℂ) + (η₀ : ℂ) * (g y : ℂ)
  let j (y : Point d) := ((η - η₀ : ℝ) : ℂ) * (g y : ℂ)
  have hh : TorusSmooth h := smooth_entry _ (family_smooth A B hA hB η₀) a b |> fun ht => by
    simpa [h, f, g, affineFamily, smul_eq_mul] using ht
  have hg : TorusSmooth (fun y => (g y : ℂ)) := smooth_entry _ hB a b
  have hj : TorusSmooth j := smooth_mul ⟨contDiff_const, fun _ _ => rfl⟩ hg
  have hjk : cellCoeff j k = ((η - η₀ : ℝ) : ℂ) * cellCoeff (fun y => (g y : ℂ)) k := by
    unfold cellCoeff average
    simp only [j, mul_left_comm (cellCharacter (-k) _) _ _, integral_const_mul]
  have hs (t : ℝ) :
      (fun y => (affineFamily A B t y a.1 b.1 a.2 b.2 : ℂ)) =
      fun y => (f y : ℂ) + (t : ℂ) * (g y : ℂ) := by
    funext y
    simp [affineFamily, f, g, smul_eq_mul]
  rw [hs η, hs η₀]
  change cellCoeff _ k * x b = cellCoeff h k * x b + _
  rw [show (fun y => (f y : ℂ) + (η : ℂ) * (g y : ℂ)) = fun y => h y + j y by
    funext y; dsimp [h, j]; push_cast; ring]
  rw [RegShifted.coeff_add hh hj, hjk]
  dsimp only [g]
  rw [add_mul, mul_assoc]
  rfl

theorem analytic_kernel (A B : Coeff d m) (hA : SmoothCoefficients A) (hB : SmoothCoefficients B)
    {ell η₀ : ℝ} (he : Elliptic ell (affineFamily A B η₀)) (s : ℤ) :
    ∃ ε, 0 < ε ∧ ε ≤ 1 ∧
    ∃ L₀ L₁ : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m),
    (∀ x, (ell / 2) * ‖x‖ ^ 2 ≤ (inner ℂ x (L₀ x)).re) ∧
    ∀ η : ℝ, PhaseKernelRep (affineFamily A B η) ε s (L₀ + (η - η₀) • L₁) := by
  have hc := family_smooth A B hA hB η₀
  obtain ⟨r, hr⟩ := PhaseWeightedOperator.proof d s
  obtain ⟨M, hM, hb⟩ := Decay.exists_coefficientBound hc r
  obtain ⟨_, _, ε, hε, hε', hL⟩ := hr m ell M he.1 hM
  obtain ⟨L₀, hL₀, hrep₀⟩ := hL _ he hc hb ε hε le_rfl
  obtain ⟨L₁, hrep₁⟩ := weighted_kernel hB ε hε.le hε' s
  refine ⟨ε, hε, hε', L₀, L₁, hL₀.2, fun η j k x => ?_⟩
  rw [add_apply, lp.coeFn_add, Pi.add_apply, smul_apply, lp.coeFn_smul, Pi.smul_apply,
    hrep₀, hrep₁, kernel_centered A B hA hB η η₀]
  rw [smul_add, smul_comm (η - η₀)]

variable {d m : ℕ}

private def cellProjectionMode (k : PhaseMode d) : PhaseGrad d m →L[ℂ] PhaseGrad d m :=
  if k = 0 then 0 else
    ((‖phaseFreq k‖ ^ 2)⁻¹ : ℝ) •
      ((normalMap (phaseFreq k)).comp (normalMap (phaseFreq k)).adjoint)

theorem freq_lower {k : PhaseMode d} (hk : k ≠ 0) : 1 ≤ ‖phaseFreq k‖ := by
  rw [Ball.phaseFreq_norm]
  calc
    1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    _ ≤ 2 * Real.pi * ‖lattice k‖ := le_mul_of_one_le_right (by positivity) (Ball.lattice_norm_ge hk)

private theorem cellProjectionMode_norm (k : PhaseMode d) :
    ‖cellProjectionMode (m := m) k‖ ≤ 1 := by
  classical
  by_cases hk : k = 0
  · simp [cellProjectionMode, hk]
  let N : PhaseVec (Fin m) →L[ℂ] PhaseGrad d m := normalMap (phaseFreq k)
  have hn : ‖N‖ ≤ ‖phaseFreq k‖ :=
    N.opNorm_le_bound (norm_nonneg _) fun x => (BallExact.normal_norm _ _).le
  have hp : 0 < ‖phaseFreq k‖ ^ 2 := by
    have := freq_lower hk
    positivity
  rw [cellProjectionMode, ite_eq_right hk, norm_smul, Real.norm_of_nonneg (by positivity)]
  apply (inv_mul_le_iff₀ hp).2
  change ‖N.comp N.adjoint‖ ≤ ‖phaseFreq k‖ ^ 2 * 1
  rw [mul_one]
  exact (N.opNorm_comp_le N.adjoint).trans
    (by rw [(ContinuousLinearMap.adjoint.norm_map _), pow_two]; gcongr)

def cellProjection : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m) :=
  diagonal cellProjectionMode 1 zero_le_one cellProjectionMode_norm

theorem cellProjection_zero (x : PhaseSeq d (PhaseGrad d m)) : cellProjection x 0 = 0 := by
  rw [cellProjection, diagonal_apply]
  simp [cellProjectionMode]

theorem cellProjection_nonzero (x : PhaseSeq d (PhaseGrad d m)) {k : PhaseMode d} (hk : k ≠ 0) :
    cellProjection x k =
      (‖phaseFreq k‖ ^ 2)⁻¹ • phaseNormal (phaseFreq k) (phaseContract (phaseFreq k) (x k)) := by
  rw [cellProjection, diagonal_apply, cellProjectionMode, ite_eq_right hk]
  change (‖phaseFreq k‖ ^ 2)⁻¹ • (normalMap (phaseFreq k)) ((normalMap (phaseFreq k)).adjoint (x k)) = _
  rw [BallExact.normal_adjoint]
  rfl

private theorem projection_mode_normal {k : PhaseMode d} (hk : k ≠ 0) (u : PhaseVec (Fin m)) :
    cellProjectionMode k (phaseNormal (phaseFreq k) u) = phaseNormal (phaseFreq k) u := by
  have hp : ‖phaseFreq k‖ ^ 2 ≠ 0 := by have := freq_lower hk; positivity
  rw [cellProjectionMode, ite_eq_right hk, smul_apply, ContinuousLinearMap.comp_apply,
    BallExact.normal_adjoint, BallExact.contract_normal, real_inner_self_eq_norm_sq]
  change (‖phaseFreq k‖ ^ 2)⁻¹ • (normalMap (phaseFreq k)) ((‖phaseFreq k‖ ^ 2 : ℝ) • u) = _
  rw [(normalMap (phaseFreq k)).map_smul_of_tower, smul_smul, inv_mul_cancel₀ hp, one_smul]
  rfl

theorem cellProjection_normal {k : PhaseMode d} (hk : k ≠ 0)
    (x : PhaseSeq d (PhaseGrad d m)) (c : PhaseVec (Fin m))
    (hx : x k = phaseNormal (phaseFreq k) c) :
    cellProjection x k = x k := by
  rw [cellProjection, diagonal_apply, hx, projection_mode_normal hk]

theorem cellProjection_idempotent (x : PhaseSeq d (PhaseGrad d m)) :
    cellProjection (cellProjection x) = cellProjection x := by
  apply lp.ext
  funext k
  by_cases hk : k = 0
  · subst k
    rw [cellProjection_zero, cellProjection_zero]
  · apply cellProjection_normal hk _ ((‖phaseFreq k‖ ^ 2)⁻¹ • phaseContract (phaseFreq k) (x k))
    rw [cellProjection_nonzero _ hk]
    exact ((normalMap (phaseFreq k)).map_smul_of_tower _ _).symm

theorem cellProjection_symmetric (x y : PhaseSeq d (PhaseGrad d m)) :
    inner ℂ x (cellProjection y) = inner ℂ (cellProjection x) y := by
  simp only [lp.inner_eq_tsum, cellProjection, diagonal_apply]
  congr 1
  funext k
  classical
  by_cases hk : k = 0
  · simp [cellProjectionMode, hk]
  rw [cellProjectionMode, ite_eq_right hk]
  let N : PhaseVec (Fin m) →L[ℂ] PhaseGrad d m := normalMap (phaseFreq k)
  change inner ℂ (x k) ((‖phaseFreq k‖ ^ 2)⁻¹ • N (N.adjoint (y k))) =
    inner ℂ ((‖phaseFreq k‖ ^ 2)⁻¹ • N (N.adjoint (x k))) (y k)
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rw [inner_smul_real_right, inner_smul_real_left, ← ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right]

variable {d m : ℕ}

private def recoverMode (k : PhaseMode d) : PhaseGrad d m →L[ℂ] PhaseVec (Fin m) :=
  ((-Complex.I) * ((‖phaseFreq k‖ ^ 2)⁻¹ : ℝ)) • (normalMap (phaseFreq k)).adjoint

private theorem recoverMode_norm (k : PhaseMode d) : ‖recoverMode (m := m) k‖ ≤ 1 := by
  classical
  by_cases hk : k = 0
  · subst k
    have hf : phaseFreq (0 : PhaseMode d) = 0 := by ext i; simp [RegShifted.freq_apply]
    simp [recoverMode, hf]
  let n := phaseFreq k
  let N : PhaseVec (Fin m) →L[ℂ] PhaseGrad d m := normalMap n
  have hn : ‖N‖ ≤ ‖n‖ :=
    N.opNorm_le_bound (norm_nonneg _) fun x => (BallExact.normal_norm _ _).le
  have hn₁ : 1 ≤ ‖n‖ := freq_lower hk
  have hpos : 0 < ‖n‖ ^ 2 := by positivity
  have hc : ‖(((‖n‖ ^ 2)⁻¹ : ℝ) : ℂ)‖ = (‖n‖ ^ 2)⁻¹ :=
    Complex.norm_of_nonneg (by positivity)
  change ‖((-Complex.I) * ((‖n‖ ^ 2)⁻¹ : ℝ)) • N.adjoint‖ ≤ 1
  rw [norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul, hc,
    (ContinuousLinearMap.adjoint.norm_map _), inv_mul_le_iff₀ hpos, mul_one]
  exact hn.trans (by nlinarith)

private theorem recoverMode_formula {k : PhaseMode d} (hk : k ≠ 0) (u : PhaseVec (Fin m)) :
    recoverMode k (Complex.I • phaseNormal (phaseFreq k) u) = u := by
  let r := ‖phaseFreq k‖ ^ 2
  have hr : (r : ℂ) ≠ 0 := by
    have := freq_lower hk
    exact Complex.ofReal_ne_zero.mpr (by dsimp [r]; positivity)
  rw [recoverMode, smul_apply, map_smul, BallExact.normal_adjoint, BallExact.contract_normal,
    real_inner_self_eq_norm_sq, smul_smul, smul_smul]
  change ((-Complex.I * (↑r⁻¹ : ℂ)) * Complex.I * (r : ℂ)) • u = u
  rw [Complex.ofReal_inv, show (-Complex.I * (r : ℂ)⁻¹) * Complex.I * (r : ℂ) = 1 by
    field_simp
    linear_combination -Complex.I_sq, one_smul]

private def rescale (ε : ℝ) (s : ℕ) (k : PhaseMode d) : ℝ :=
  phaseWeight 1 (s : ℤ) k / phaseWeight ε (s : ℤ) k

private theorem rescale_bound {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (s : ℕ) (k : PhaseMode d) :
    ‖rescale ε s k‖ ≤ (ε⁻¹) ^ s := by
  have hp : 0 < 1 + ε * ‖lattice k‖ := by positivity
  have hq : (1 + ‖lattice k‖) / (1 + ε * ‖lattice k‖) ≤ ε⁻¹ := by
    rw [div_le_iff₀ hp, mul_add, mul_one, ← mul_assoc, inv_mul_cancel₀ he.ne', one_mul]
    have h := (one_le_inv₀ he).2 he'
    linarith
  simp only [rescale, phaseWeight, one_mul, zpow_natCast, ← div_pow]
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (by positivity) hq _

private def reweight {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (s : ℕ) : PhaseSeq d E →L[ℂ] PhaseSeq d E :=
  diagonal (fun k => rescale ε s k • ContinuousLinearMap.id ℂ E)
    (ε⁻¹ ^ s) (by positivity) (fun k =>
      (norm_smul_le (rescale ε s k) (ContinuousLinearMap.id ℂ E)).trans
        ((mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans
          (rescale_bound he he' s k)))

private theorem reweight_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (s : ℕ) (x : PhaseSeq d E) (k : PhaseMode d) :
    reweight he he' s x k = rescale ε s k • x k := by
  rw [reweight, diagonal_apply, smul_apply, ContinuousLinearMap.id_apply]

private theorem reweight_rep {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (s : ℕ) {x : PhaseSeq d E} {a : PhaseMode d → E}
    (hx : PhaseRep ε (s : ℤ) a x) : PhaseRep 1 (s : ℤ) a (reweight he he' s x) := by
  intro k
  rw [reweight_apply, hx k, smul_smul, rescale, div_mul_cancel₀]
  have hp : 0 < 1 + ε * ‖lattice k‖ := by positivity
  simp only [phaseWeight, zpow_natCast]
  exact pow_ne_zero _ hp.ne'

private theorem complex_rep {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {s : ℤ} {x : PhaseSeq d E} {a : PhaseMode d → E} (h : PhaseRep 1 s a x) (k : PhaseMode d) :
    x k = (phaseWeight 1 s k : ℂ) • a k :=
  (h k).trans (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _)

theorem analytic_columns (A B : Coeff d m) (hA : SmoothCoefficients A) (hB : SmoothCoefficients B)
    {ell η₀ : ℝ} (he : Elliptic ell (affineFamily A B η₀)) (χ : ℝ → Corrector d m)
    (hχ : ∀ᶠ η in 𝓝 η₀, IsCorrector (affineFamily A B η) (χ η)) (l : Fin d) (β : Fin m) :
    AnalyticFamily η₀ (fun η => phaseSlice (χ η l β)) ∧
    AnalyticFamily η₀ (fun η => phaseSlice (cellFluxArray (affineFamily A B η) (χ η) l β)) := by
  classical
  suffices hs : ∀ s : ℕ,
      (∃ U : ℝ → PhaseSeq d (PhaseVec (Fin m)), AnalyticAt ℝ U η₀ ∧
        ∀ᶠ η in 𝓝 η₀, PhaseRep 1 (s : ℤ) (phaseSlice (χ η l β)) (U η)) ∧
      (∃ F : ℝ → PhaseSeq d (PhaseGrad d m), AnalyticAt ℝ F η₀ ∧
        ∀ᶠ η in 𝓝 η₀, PhaseRep 1 (s : ℤ)
          (phaseSlice (cellFluxArray (affineFamily A B η) (χ η) l β)) (F η)) by
    constructor <;> intro s
    · obtain ⟨U, hU, h⟩ := (hs s).1
      exact ⟨U, hU, h.mono fun _ h k => complex_rep h k⟩
    · obtain ⟨F, hF, h⟩ := (hs s).2
      exact ⟨F, hF, h.mono fun _ h k => complex_rep h k⟩
  intro s
  obtain ⟨ε, heps, heps', L₀, L₁, hac, hrep⟩ := analytic_kernel A B hA hB he (s : ℤ)
  let ev : PhaseSeq d (PhaseGrad d m) := lp.single 2 0 (EuclideanSpace.single (l, β) 1)
  let L (η : ℝ) := L₀ + (η - η₀) • L₁
  have hLc : AnalyticAt ℝ L η₀ :=
    analyticAt_const.add ((analyticAt_id.sub analyticAt_const).smul analyticAt_const)
  obtain ⟨X, hX, hXe⟩ := analytic_cell cellProjection L₀ L₁ η₀ ev cellProjection_idempotent
    cellProjection_symmetric (half_pos he.1) hac
  have hXeq : ∀ᶠ η in 𝓝 η₀,
      (∀ k, k ≠ 0 → X η k = phaseWeight ε (s : ℤ) k •
        (Complex.I • phaseNormal (phaseFreq k) (phaseSlice (χ η l β) k))) ∧
      PhaseRep ε (s : ℤ) (phaseSlice (cellFluxArray (affineFamily A B η) (χ η) l β)) (L η (X η)) := by
    filter_upwards [hχ, hXe] with η hχη hxe
    obtain ⟨Y, hY, hY₀, hdiv, hflux⟩ :=
      weighted_cell_field _ _ heps (L η) (family_smooth A B hA hB η) (hrep η) hχη l β
    have hP : cellProjection (Y - ev) = Y - ev := by
      apply lp.ext
      funext k
      by_cases hk : k = 0
      · subst k
        rw [cellProjection_zero, lp.coeFn_sub, Pi.sub_apply, hY₀]
        change 0 = EuclideanSpace.single (l, β) 1 - (lp.single 2 0 (EuclideanSpace.single (l,
            β) 1) : PhaseSeq d (PhaseGrad d m)) 0
        rw [lp.single_apply_self, sub_self]
      · have hz : ev k = 0 := lp.single_apply_ne _ _ _ hk
        have hs := hY k hk
        let c := phaseSlice (χ η l β) k
        apply cellProjection_normal hk _ (phaseWeight ε (s : ℤ) k • (Complex.I • c))
        rw [lp.coeFn_sub, Pi.sub_apply, hz, sub_zero, hs]
        change phaseWeight ε (s : ℤ) k • (Complex.I • normalMap (phaseFreq k) c) = _
        rw [← (normalMap (phaseFreq k)).map_smul, ← (normalMap (phaseFreq k)).map_smul_of_tower]
        rfl
    have hF : cellProjection (L η Y) = 0 := by
      apply lp.ext
      funext k
      by_cases hk : k = 0
      · subst k
        rw [cellProjection_zero, lp.coeFn_zero, Pi.zero_apply]
      · rw [cellProjection_nonzero _ hk, hdiv k, lp.coeFn_zero, Pi.zero_apply]
        ext a
        simp [phaseNormal]
    rw [hxe Y hP hF]
    exact ⟨hY, hflux⟩
  let R : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseVec (Fin m)) :=
    diagonal recoverMode 1 zero_le_one recoverMode_norm
  have hR : ∀ᶠ η in 𝓝 η₀, PhaseRep ε (s : ℤ) (phaseSlice (χ η l β)) (R (X η)) := by
    filter_upwards [hXeq, hχ] with η h hχη k
    change diagonal recoverMode 1 zero_le_one recoverMode_norm (X η) k = _
    rw [diagonal_apply]
    by_cases hk : k = 0
    · subst k
      have h0 : phaseSlice (χ η l β) 0 = 0 := by
        ext α
        rw [slice_mean (hχη l β).2.2.1, (hχη l β).2.2.2.1]
        simp
      have hf : phaseFreq (0 : PhaseMode d) = 0 := by ext i; simp [RegShifted.freq_apply]
      simp [recoverMode, hf, h0]
    · rw [h.1 k hk, (recoverMode k).map_smul_of_tower, recoverMode_formula hk]
  refine ⟨⟨fun η => reweight heps heps' s (R (X η)), ?_, hR.mono fun _ => reweight_rep heps heps' s⟩,
    ⟨fun η => reweight heps heps' s (L η (X η)), ?_, hXeq.mono fun _ h => reweight_rep heps heps' s h.2⟩⟩
  · exact ((reweight heps heps' s).restrictScalars ℝ).analyticAt _ |>.comp
      (((R.restrictScalars ℝ).analyticAt _).comp hX)
  · have heval : AnalyticAt ℝ (fun η => L η (X η)) η₀ :=
      ((ContinuousLinearMap.apply ℂ (PhaseSeq d (PhaseGrad d m))).bilinearRestrictScalars ℝ).analyticAt_bilinear _
        |>.comp (hX.prod hLc)
    exact ((reweight heps heps' s).restrictScalars ℝ).analyticAt _ |>.comp heval

private def rowMap (i : Fin d) : PhaseGrad d m →L[ℂ] PhaseVec (Fin m) :=
  (normalMap (basis i)).adjoint

private theorem rowMap_apply (i : Fin d) (x : PhaseGrad d m) (α : Fin m) :
    rowMap i x α = x (i, α) := by
  rw [rowMap, BallExact.normal_adjoint]
  change (∑ j : Fin d, ((basis i j : ℝ) : ℂ) * x (j, α)) = _
  simp [basis, PiLp.single_apply, eq_comm, apply_ite Complex.ofReal]

private theorem rowMap_norm (i : Fin d) : ‖rowMap (m := m) i‖ ≤ 1 := by
  rw [rowMap, (ContinuousLinearMap.adjoint.norm_map _)]
  apply (normalMap (basis i)).opNorm_le_bound zero_le_one
  intro x
  rw [one_mul]
  change ‖phaseNormal (basis i) x‖ ≤ ‖x‖
  rw [BallExact.normal_norm]
  simp [basis]

private theorem symbol_div_bound (i : Fin d) (k : PhaseMode d) (hk : k ≠ 0) :
    ‖cellSymbol k (basis i) * (-(laplaceFrequency k : ℂ))⁻¹‖ ≤ 1 := by
  have hL : 1 ≤ laplaceFrequency k := one_le_laplaceFrequency hk
  have hpos : 0 < laplaceFrequency k := zero_lt_one.trans_le hL
  rw [norm_mul, norm_inv, norm_neg, Complex.norm_of_nonneg hpos.le,
    mul_inv_le_iff₀ hpos, one_mul, symbol_coord, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  let x := 2 * Real.pi * (k i : ℝ)
  have hx : x ^ 2 ≤ laplaceFrequency k :=
    Finset.single_le_sum (fun j _ => sq_nonneg (2 * Real.pi * (k j : ℝ))) (Finset.mem_univ i)
  change |x| ≤ laplaceFrequency k
  have hn := (abs_nonneg x)
  have hsq := sq_abs x
  nlinarith

private def potentialMode (i j : Fin d) (k : PhaseMode d) : PhaseGrad d m →L[ℂ] PhaseVec (Fin m) :=
  if k = 0 then 0 else
    (cellSymbol k (basis j) * (-(laplaceFrequency k : ℂ))⁻¹) • rowMap i -
    (cellSymbol k (basis i) * (-(laplaceFrequency k : ℂ))⁻¹) • rowMap j

private theorem potentialMode_norm (i j : Fin d) (k : PhaseMode d) :
    ‖potentialMode (m := m) i j k‖ ≤ 2 := by
  classical
  by_cases hk : k = 0
  · simp [potentialMode, hk]
  rw [potentialMode, ite_eq_right hk]
  refine (norm_sub_le _ _).trans ?_
  have hb (a b : Fin d) : ‖(cellSymbol k (basis a) * (-(laplaceFrequency k : ℂ))⁻¹) •
      rowMap (m := m) b‖ ≤ 1 := by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (rowMap_norm b)).trans (symbol_div_bound a k hk)
  linarith [hb j i, hb i j]

private theorem slice_sub {u v : Field d m} (hu : TorusSmooth u) (hv : TorusSmooth v)
    (k : PhaseMode d) : phaseSlice (fun y => u y - v y) k = phaseSlice u k - phaseSlice v k := by
  ext α
  have hu' := RegShifted.ofReal_smooth (contDiff_euclidean.mp hu.1 α)
    (fun y z => congrArg (fun x : Value m => x α) (hu.2 y z))
  have hv' := RegShifted.ofReal_smooth (contDiff_euclidean.mp hv.1 α)
    (fun y z => congrArg (fun x : Value m => x α) (hv.2 y z))
  have hh := RegShifted.coeff_add hu'
    (show TorusSmooth (fun y => -(v y α : ℂ)) from
      ⟨hv'.1.neg, fun y z => congrArg Neg.neg (hv'.2 y z)⟩) k
  change cellCoeff (fun y => (((u y - v y) α : ℝ) : ℂ)) k =
    cellCoeff (fun y => (u y α : ℂ)) k - cellCoeff (fun y => (v y α : ℂ)) k
  have he : (fun y => (((u y - v y) α : ℝ) : ℂ)) =
      fun y => (u y α : ℂ) + -(v y α : ℂ) := by
    funext y
    change (((u y α - v y α : ℝ) : ℂ)) = _
    rw [Complex.ofReal_sub, sub_eq_add_neg]
  have hn : cellCoeff (fun y => -(v y α : ℂ)) k =
      -cellCoeff (fun y => (v y α : ℂ)) k := by
    unfold cellCoeff average
    simp only [mul_neg, integral_neg]
  rw [he, hh, hn, sub_eq_add_neg]

private theorem poisson_mode {u f : Field d m} (hu : TorusSmooth u) (h : cellLaplacian u = f)
    (k : PhaseMode d) (hk : k ≠ 0) (α : Fin m) :
    phaseSlice u k α = (-(laplaceFrequency k : ℂ))⁻¹ * phaseSlice f k α := by
  let p := complexCoord (m := m) α
  have hp := smooth_map p hu
  have hl := laplace_map TorusSmoothData.proof p hu
  have hb := coeff_laplace TorusSmoothData.proof TorusCharacterCalc.proof TorusFourierDerivative.proof hp k
  change cellCoeff (laplace (fun y => p (u y))) k =
    -(laplaceFrequency k : ℂ) * phaseSlice u k α at hb
  rw [hl] at hb
  change cellCoeff (fun y => p (cellLaplacian u y)) k = _ at hb
  rw [h] at hb
  change phaseSlice f k α = _ at hb
  rw [hb, ← mul_assoc, inv_mul_cancel₀, one_mul]
  have hf := one_le_laplaceFrequency hk
  exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (by linarith))

private theorem flux_potential (A : Coeff d m) (χ : Corrector d m)
    (hA : SmoothCoefficients A) (hχ : IsCorrector A χ) :
    ∃ Φ : FluxPotential d m, HasFluxPotential A (effective A χ) χ Φ ∧
      ∀ i j l β k, phaseSlice (Φ j i l β) k = potentialMode i j k (phaseSlice (cellFluxArray A χ l β) k) := by
  let b i l β := fluxDefect A (effective A χ) χ i l β
  have hb (l β) := CellFluxDefect.proof d m A χ hA hχ l β
  obtain ⟨_, _, hsolve⟩ := TorusPoisson.proof d m
  choose U hU hULap _ _ using fun i l β => hsolve (b i l β) ((hb l β).1 i)
  let Z (j i l : Fin d) (β : Fin m) := derivCoord j (U i l β)
  let Φ (j i l : Fin d) (β : Fin m) := fun y => Z j i l β y - Z i j l β y
  have hZ (j i l β) : CellUnknown (Z j i l β) := unknown_deriv (hU i l β).1 j
  have hΦ (j i l β) : CellUnknown (Φ j i l β) := unknown_sub (hZ j i l β) (hZ i j l β)
  refine ⟨Φ, ⟨fun j i l β => ?_, fun i l β y => ?_⟩, fun i j l β k => ?_⟩
  · have h := hΦ j i l β
    exact ⟨h.1.1, h.1.2, h.2.1, h.2.2, (neg_sub _ _).symm⟩
  · let u (i : Fin d) := U i l β
    have hus (i : Fin d) := (hU i l β).1
    have hLapDiv : cellLaplacian (cellDiv u) = 0 :=
      (laplace_div hus).trans ((congrArg cellDiv (funext fun i => hULap i l β)).trans (hb l β).2)
    obtain ⟨_, _, _, huniq, _⟩ := hsolve 0 zero_unknown
    have hDiv : cellDiv u = 0 :=
      (huniq _ (div_normalized hus) hLapDiv).trans (huniq _ zero_unknown laplace_zero).symm
    have he := div_deriv_skew hus i
    rw [hDiv, hULap i l β, deriv_zero, sub_zero] at he
    exact (congrFun he y).symm
  · classical
    by_cases hk : k = 0
    · subst k
      rw [potentialMode, ite_eq_left rfl, zero_apply]
      ext α
      rw [slice_mean (hΦ j i l β).2.1, (hΦ j i l β).2.2]
      simp
    have hbmode (a : Fin d) (α : Fin m) :
        phaseSlice (b a l β) k α = phaseSlice (cellFluxArray A χ l β) k (a, α) := by
      let f := flux A (fun z => affine l β z + χ l β z) a
      let c : Value m := vec (fun γ => effective A χ a l γ β)
      have hf : TorusSmooth f := corrected_flux_smooth CellAffineReduction.proof hA hχ a l β
      have hs := slice_sub hf (show TorusSmooth (fun _ : Point d => c) from
        ⟨contDiff_const, fun _ _ => rfl⟩) k
      change phaseSlice (fun y => f y - c) k α = phaseSlice f k α
      rw [hs, PiLp.sub_apply]
      change _ - cellCoeff (fun _ : Point d => (c α : ℂ)) k = _
      rw [RegShifted.coeff_const, ite_eq_right hk, sub_zero]
    rw [potentialMode, ite_eq_right hk, slice_sub (hZ j i l β).1 (hZ i j l β).1]
    ext α
    simp only [PiLp.sub_apply, sub_apply, smul_apply, PiLp.smul_apply, smul_eq_mul, rowMap_apply]
    change phaseSlice (derivCoord j (U i l β)) k α - phaseSlice (derivCoord i (U j l β)) k α = _
    rw [slice_derivative (hU i l β).1, slice_derivative (hU j l β).1,
      poisson_mode (hU i l β).1 (hULap i l β) k hk,
      poisson_mode (hU j l β).1 (hULap j l β) k hk, hbmode, hbmode, mul_assoc, mul_assoc]

private theorem slice_smul (c : ℝ) (u : Field d m) (k : PhaseMode d) :
    phaseSlice (fun y => c • u y) k = (c : ℂ) • phaseSlice u k := by
  ext α
  change cellCoeff (fun y => ((c • u y) α : ℂ)) k = c • phaseSlice u k α
  simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, cellCoeff, phaseSlice, PiLp.toLp_apply, average,
    mul_left_comm (cellCharacter (-k) _) (c : ℂ), integral_const_mul]
  rfl

private theorem effective_analytic {A : ℝ → Coeff d m} {χ : ℝ → Corrector d m}
    {H : ℝ → Tensor d m} {η₀ : ℝ} (hc : ∀ᶠ η in 𝓝 η₀,
      (∀ i l α β, Integrable (fun y => flux (A η) (fun z => affine l β z + χ η l β z) i y α) (torus d)) ∧
      H η = effective (A η) (χ η))
    {i l : Fin d} {α β : Fin m}
    (hf : AnalyticFamily η₀ (fun η => phaseSlice (cellFluxArray (A η) (χ η) l β))) :
    AnalyticAt ℝ (fun η => H η i l α β) η₀ := by
  obtain ⟨F, hF, hFk⟩ := hf 0
  let P : PhaseSeq d (PhaseGrad d m) →L[ℝ] ℝ := Complex.reCLM.comp
    (((EuclideanSpace.proj (i, α)).comp
      (lp.evalCLM ℂ (fun _ : PhaseMode d => PhaseGrad d m) 2 0)).restrictScalars ℝ)
  apply ((P.analyticAt (F η₀)).comp hF).congr
  filter_upwards [hc, hFk] with η hχη h
  have h0 : F η 0 = phaseSlice (cellFluxArray (A η) (χ η) l β) 0 := by
    simpa [phaseWeight] using h 0
  change (F η 0 (i, α)).re = _
  rw [h0, hχη.2]
  change (cellCoeff (fun y => (flux (A η) (fun z => affine l β z + χ η l β z) i y α : ℂ)) 0).re = _
  rw [RegShifted.coeff_zero]
  change (∫ y, (flux (A η) (fun z => affine l β z + χ η l β z) i y α : ℂ) ∂torus d).re = _
  rw [integral_complex_ofReal, Complex.ofReal_re]
  rfl

private theorem analytic_primitives {A : ℝ → Coeff d m} {χ χstar : ℝ → Corrector d m}
    {H : ℝ → Tensor d m} {η₀ : ℝ}
    (hc : ∀ᶠ η in 𝓝 η₀, HasCells (A η) (χ η) (χstar η) (H η))
    (hA : ∀ η, SmoothCoefficients (adjoint (A η)))
    (hf : ∀ l β, AnalyticFamily η₀ (fun η => phaseSlice (cellFluxArray (adjoint (A η)) (χstar η) l β))) :
    ∃ b : ℝ → Fin d → Fin m → Fin d → Fin d → Field d m,
      ∀ l β, (∀ i j, AnalyticFamily η₀ fun η => phaseSlice (b η l β i j)) ∧
        ∀ᶠ η in 𝓝 η₀, (∀ i j, TorusSmooth (b η l β i j)) ∧ ∀ n θ, ‖n‖ = 1 →
          liftTangentDatum n (b η l β) θ = neumannLiftDatum (A η) (H η) (χstar η) n l β θ := by
  classical
  let G (η : ℝ) (Φ : FluxPotential d m) : Prop :=
    HasFluxPotential (adjoint (A η)) (effective (adjoint (A η)) (χstar η)) (χstar η) Φ ∧
      ∀ i j l β k, phaseSlice (Φ j i l β) k =
        potentialMode i j k (phaseSlice (cellFluxArray (adjoint (A η)) (χstar η) l β) k)
  let Φ (η : ℝ) : FluxPotential d m := if h : ∃ Φ, G η Φ then h.choose else 0
  have hΦ : ∀ᶠ η in 𝓝 η₀, G η (Φ η) := by
    filter_upwards [hc] with η h
    have he : ∃ Φ, G η Φ := flux_potential _ _ (hA η) h.2.1
    simp only [Φ, dite_eq_left he]
    exact he.choose_spec
  let c : ℝ := -1 / 2
  refine ⟨fun η l β i j y => c • Φ η j i l β y, fun l β => ⟨?_, ?_⟩⟩
  · intro i j s
    obtain ⟨F, hF, hFe⟩ := hf l β s
    let P : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseVec (Fin m)) :=
      diagonal (potentialMode i j) 2 (by norm_num) (potentialMode_norm i j)
    let Q : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseVec (Fin m)) := (c : ℂ) • P
    refine ⟨fun η => Q (F η), ((Q.restrictScalars ℝ).analyticAt _).comp hF, ?_⟩
    filter_upwards [hΦ, hFe] with η hΦη hFη k
    change (((c : ℂ) • P (F η)) : PhaseSeq d (PhaseVec (Fin m))) k = _
    have hP : P (F η) k = potentialMode i j k (F η k) := rfl
    rw [lp.coeFn_smul, Pi.smul_apply, hP, hFη k, map_smul, slice_smul, hΦη.2 i j l β k,
      smul_comm (c : ℂ)]
  · filter_upwards [hc, hΦ] with η hcη hΦη
    refine ⟨fun i j => ?_, fun n θ _ => ?_⟩
    · have hs := hΦη.1.1 j i l β
      refine ⟨?_, fun y z => congrArg (c • ·) (hs.2.1 y z)⟩
      exact (show ContDiff ℝ ∞ (fun _ : Point d => c) from contDiff_const).smul hs.1
    exact congrFun (KernelNeumann.primitive hcη hΦη.1 n l β) θ

end BoundaryLayers.CellAnalytic

namespace BoundaryLayers

open CellAnalytic

/-- Analytic dependence of the cell data and the adjoint flux potentials. -/
public theorem RegCellAnalytic.proof : RegCellAnalytic.Stmt := by
  intro d m ell η₀ A₀ A₁ χ χstar H _ hA₀ hA₁ he hc
  have hχ := hc.mono fun _ h => h.1
  have hχstar : ∀ᶠ η in 𝓝 η₀,
      IsCorrector (affineFamily (adjoint A₀) (adjoint A₁) η) (χstar η) :=
    hc.mono fun _ h => h.2.1
  have hA₀star := (CellAdjointCoefficients.proof d m ell A₀).2.1 hA₀
  have hA₁star := (CellAdjointCoefficients.proof d m ell A₁).2.1 hA₁
  have hestar : Elliptic ell (affineFamily (adjoint A₀) (adjoint A₁) η₀) :=
    (CellAdjointCoefficients.proof d m ell (affineFamily A₀ A₁ η₀)).1 he
  have hpr (l : Fin d) (β : Fin m) := analytic_columns A₀ A₁ hA₀ hA₁ he χ hχ l β
  have had (l : Fin d) (β : Fin m) :=
    analytic_columns (adjoint A₀) (adjoint A₁) hA₀star hA₁star hestar χstar hχstar l β
  refine ⟨fun l β => (hpr l β).1, fun l β => (had l β).1, fun i l α β => ?_, ?_⟩
  · exact effective_analytic (hc.mono fun _ h => ⟨h.2.2.2.2.1, h.2.2.2.2.2.2.1⟩) (hpr l β).2
  · exact analytic_primitives hc (family_smooth _ _ hA₀star hA₁star) (fun l β => (had l β).2)

end BoundaryLayers
