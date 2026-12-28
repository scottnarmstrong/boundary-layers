/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Kernel
import BoundaryLayers.Proofs.Phase.SmoothOutputsAndTangentialSymbols.TangentFourier
import BoundaryLayers.Proofs.Cell.Fourier.Main
import BoundaryLayers.Proofs.Phase.SmoothOutputsAndTangentialSymbols.FaceJet
import all BoundaryLayers.Proofs.Cell.PeriodicParts.PeriodicParts
import all BoundaryLayers.Proofs.Regularity.BallExact.Exact
import BoundaryLayers.Proofs.Regularity.BallLimit.Bound
import BoundaryLayers.Proofs.Regularity.BallExact.Arrays
import BoundaryLayers.Proofs.Regularity.BallExact.Modal
import BoundaryLayers.Proofs.Cell.FirstFlux.Main
import BoundaryLayers.Proofs.Cell.CylinderFlux.Main
import BoundaryLayers.Proofs.Cell.Effective.Main
import BoundaryLayers.Proofs.Cell.CellColumns.Main
import BoundaryLayers.Proofs.Phase.WeightedSpectraAndLattice.SpectrumParseval
import all BoundaryLayers.Proofs.Cell.Fourier.Fourier
import all BoundaryLayers.Proofs.Phase.AccretiveWeightedOperator.WeightedOperator
import all BoundaryLayers.Proofs.Expansion.Decay.FreePart
import all BoundaryLayers.Proofs.Trace.NeumannL2PhaseKernel.NeumannKernel
import BoundaryLayers.Proofs.Expansion.JetCalculus.Conversion
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! The Neumann kernel from the finite-layer outputs. -/

open Filter Set Topology
open scoped ContDiff ENNReal Matrix.Norms.Elementwise
noncomputable section

namespace BoundaryLayers.KernelNeumann

variable {d m : ℕ}

private theorem character_eq (k : PhaseMode d) (θ : Point d) :
    Complex.exp ((inner ℝ (phaseFreq k) θ : ℝ) * Complex.I) = cellCharacter k θ := by
  rw [cellCharacter_exp]
  congr 1
  simp [phaseFreq, cellSymbol, real_inner_smul_left, mul_comm, mul_assoc]

private theorem reconstruct {n : Point d} {v : LiftFunction d m} (hv : LiftClass n v)
    {ι : Type} [Fintype ι] (c : ι → ℝ) (T : ι → PhaseSeq d (PhaseGrad d m))
    (hT : ∀ l, Summable fun k => ‖T l k‖)
    (he : ∀ k, ∑ l, (c l : ℂ) • T l k =
      -(Complex.I • phaseNormal (project n (phaseFreq k)) (phaseU n v 0 k)))
    (i j : Fin d) (α : Fin m) (θ : Point d) :
    -(phaseContract (tangent n i j) (∑ l, (c l : ℂ) • phaseSynthesis (T l) θ) α).re =
      fderiv ℝ (fun y => v (y, 0)) θ (tangent n i j) α := by
  let P : PhaseGrad d m →L[ℂ] ℂ :=
    (EuclideanSpace.proj α).comp (phaseContractCLM (tangent n i j))
  have hP (z : PhaseGrad d m) : P z = phaseContract (tangent n i j) z α := by
    simp [P, phaseContractCLM_apply]
  let f : Point d → ℂ := fun y => (fderiv ℝ (fun z => v (z, 0)) y (tangent n i j) α : ℝ)
  have hf : TorusSmooth f := by
    let Q : Value m →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj α)
    have h := phaseFaceSmooth hv
    refine ⟨Q.contDiff.comp ((h.1.fderiv_right (by simp)).clm_apply contDiff_const), ?_⟩
    intro y z
    have hp : (fun x => v (x + lattice z, 0)) = fun x => v (x, 0) :=
      funext fun x => h.2 x z
    change Q (fderiv ℝ (fun x => v (x, 0)) (y + lattice z) (tangent n i j)) =
      Q (fderiv ℝ (fun x => v (x, 0)) y (tangent n i j))
    rw [← fderiv_comp_add_right, hp]
  have hcoeff (k : PhaseMode d) :
      cellCoeff f k = -P (∑ l, (c l : ℂ) • T l k) := by
    rw [he, map_neg, neg_neg, map_smul, hP]
    change cellCoeff f k =
      Complex.I * phaseContract (tangent n i j)
        (phaseNormal (project n (phaseFreq k)) (phaseU n v 0 k)) α
    rw [BallExact.contract_normal, PiLp.smul_apply, smul_eq_mul]
    have hh := (PhaseTangentFourier.proof n v (fun _ _ => 0) hv
      (fun _ _ => ⟨contDiff_const, fun _ _ => rfl⟩) k).2 (i, j, α)
    change cellCoeff f k = cellSymbol k (tangent n i j) * phaseU n v 0 k α at hh
    rw [hh, BallExact.tangent_symbol, real_inner_comm (project n (phaseFreq k))]
    ring
  have hs (l : ι) : HasSum
      (fun k => cellCharacter k θ * P ((c l : ℂ) • T l k))
      (P ((c l : ℂ) • phaseSynthesis (T l) θ)) := by
    have h₀ : Summable (fun k => cellCharacter k θ • T l k) := by
      apply Summable.of_norm
      simpa only [norm_smul, (TorusCharacterCalc.proof d _).2.1, one_mul] using hT l
    have h₁ := ((h₀.hasSum).const_smul (c l : ℂ)).mapL P
    convert h₁ using 1
    · funext k
      simp [smul_smul, mul_comm, mul_assoc]
    · simp only [phaseSynthesis, character_eq]
  have h := (hasSum_sum (s := Finset.univ) (fun l _ => hs l)).neg
  have h' : HasSum (fun k => cellCoeff f k * cellCharacter k θ)
      (-P (∑ l, (c l : ℂ) • phaseSynthesis (T l) θ)) := by
    rw [map_sum]
    convert h using 1
    funext k
    rw [hcoeff, map_sum, neg_mul, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    exact mul_comm _ _
  have hh := h'.unique (TorusFourierInversion.proof d f hf θ)
  simpa [hP, f] using congrArg Complex.re hh

private theorem coeffBound_mono {A : Coeff d m} {M M' : ℝ} {r r' : ℕ}
    (h : CoefficientBound r' M' A) (hr : r ≤ r') (hM : M' ≤ M) :
    CoefficientBound r M A :=
  fun j hj y hy i k α β => (h j (hj.trans hr) y hy i k α β).trans hM

private theorem map_torus {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G)
    {u : Point d → F} (hu : TorusSmooth u) : TorusSmooth (L ∘ u) :=
  ⟨L.contDiff.comp hu.1, fun x z => congrArg L (hu.2 x z)⟩

private theorem map_jet {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G)
    {u : Point d → F} (hu : TorusSmooth u) {r : ℕ} {B : ℝ}
    (h : CellJetBound r B u) (hL : ‖L‖ ≤ 1) : CellJetBound r B (L ∘ u) := by
  intro w hw x
  change ‖cellDerivs w (fun x => L (u x)) x‖ ≤ B
  rw [(Decay.cellDerivs_clm L hu.1 w).2]
  exact (L.le_of_opNorm_le hL _).trans (by simpa using h w hw x)

private theorem slice_bounds (d : ℕ) (ι : Type) [Fintype ι] (s : ℕ) :
    ∃ C > 0, ∀ (u : Point d → Vec ι) (B : ℝ), TorusSmooth u →
      CellJetBound (s + d + 2) B u → 0 ≤ B →
      ModeSobolev (s : ℤ) (phaseSlice u) ∧ phaseNorm (s : ℤ) (phaseSlice u) ≤ C * B := by
  obtain ⟨C, hC, hdec⟩ := TorusFourierDecay.proof d s
  refine ⟨(Fintype.card ι + 1 : ℝ) * C, by positivity, ?_⟩
  intro u B hu hjet hB
  let p (i : ι) : Vec ι →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj i)
  have hp (i : ι) : ‖p i‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simpa [p] using PiLp.norm_apply_le x i
  have hc (i : ι) := hdec (p i ∘ u) B (map_torus (p i) hu) (map_jet (p i) hu hjet (hp i))
  let b (k : PhaseMode d) := ∑ i, cellWeight k ^ s * ‖cellCoeff (p i ∘ u) k‖
  have hb : Summable b := summable_sum fun i _ => (hc i).1
  have hb₀ (k : PhaseMode d) : 0 ≤ b k := by dsimp [b, cellWeight]; positivity
  let a (k : PhaseMode d) := phaseWeight 1 (s : ℤ) k * ‖phaseSlice u k‖
  have ha₀ (k : PhaseMode d) : 0 ≤ a k := by dsimp [a, phaseWeight]; positivity
  have hab (k : PhaseMode d) : a k ≤ b k := by
    simp only [a, b, phaseWeight, one_mul, zpow_natCast, cellWeight, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    let V := EuclideanSpace.basisFun ι ℂ
    calc
      ‖phaseSlice u k‖ = ‖∑ i, (V.repr (phaseSlice u k) i) • V i‖ :=
        congrArg norm (V.sum_repr _).symm
      _ ≤ ∑ i, ‖(V.repr (phaseSlice u k) i) • V i‖ := norm_sum_le _ _
      _ = _ := by simp [V, phaseSlice, p, norm_smul, Function.comp_def]
  have ha := hb.of_nonneg_of_le ha₀ hab
  let S := ∑' k, a k
  have haS (k : PhaseMode d) : a k ≤ S := ha.le_tsum k (fun j _ => ha₀ j)
  have hsq : Summable (fun k => (a k)^2) :=
    (ha.mul_left S).of_nonneg_of_le (fun _ => sq_nonneg _) fun k => by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (haS k) (ha₀ k)
  refine ⟨hsq, ?_⟩
  calc
    phaseNorm (s : ℤ) (phaseSlice u) ≤ S := by
      apply (Real.sqrt_le_left (tsum_nonneg ha₀)).2
      rw [sq, ← tsum_mul_left]
      exact hsq.tsum_le_tsum (fun k => by
        rw [pow_two]; exact mul_le_mul_of_nonneg_right (haS k) (ha₀ k)) (ha.mul_left S)
    _ ≤ ∑' k, b k := ha.tsum_le_tsum hab hb
    _ = ∑ i, ∑' k, cellWeight k ^ s * ‖cellCoeff (p i ∘ u) k‖ :=
      Summable.tsum_finsetSum (fun i _ => (hc i).1)
    _ ≤ (Fintype.card ι + 1 : ℝ) * C * B := by
      calc
        _ ≤ ∑ _ : ι, C * B := Finset.sum_le_sum fun i _ => (hc i).2
        _ ≤ _ := by simp; nlinarith

private theorem exists_unweighted {A : Coeff d m} {ell : ℝ} {M : ℕ → ℝ}
    (hell : 0 < ell) (he : Elliptic ell A) (hA : SmoothCoefficients A)
    (hM : ∀ r, CoefficientBound r (M r) A) :
    ∃ L, PhaseKernelRep A 1 0 L := by
  obtain ⟨r, hr⟩ := PhaseWeightedOperator.proof d 0
  obtain ⟨_, _, ε, hε, _, hL⟩ := hr m ell (max 0 (M r)) hell (le_max_left ..)
  obtain ⟨L, _, hrep⟩ := hL A he hA (coeffBound_mono (hM r) le_rfl (le_max_right ..)) ε hε le_rfl
  exact ⟨L, fun j k u => by simpa [phaseWeight] using hrep j k u⟩

private theorem primitive {A : Coeff d m} {χ χstar : Corrector d m} {H : Tensor d m}
    (hc : HasCells A χ χstar H)
    {Φ : FluxPotential d m} (hΦ : HasFluxPotential (adjoint A) (effective (adjoint A) χstar) χstar Φ)
    (n : Point d) (k : Fin d) (β : Fin m) :
    liftTangentDatum n (fun i j θ => (-1 / 2 : ℝ) • Φ j i k β θ) =
      neumannLiftDatum A H χstar n k β := by
  funext θ
  rw [CellNeumannLiftDatum.proof d m A χ χstar H Φ hc hΦ n θ k β]
  unfold liftTangentDatum
  have hf (i j : Fin d) :
      fderiv ℝ (fun θ => (-1 / 2 : ℝ) • Φ j i k β θ) θ =
        (-1 / 2 : ℝ) • fderiv ℝ (Φ j i k β) θ :=
    fderiv_fun_const_smul ((hΦ.1 j i k β).1.differentiable (by simp) θ) _
  simp_rw [hf, smul_apply, Finset.smul_sum]

private theorem weight_summable (d : ℕ) :
    Summable (fun k : PhaseMode d => (cellWeight k ^ (d + 2))⁻¹) := by
  refine (summable_latticeRadius d).of_nonneg_of_le (fun _ => by unfold cellWeight; positivity) ?_
  intro k
  have hsup : ((Finset.univ.sup fun i : Fin d => (k i).natAbs : ℕ) : ℝ) ≤ ‖lattice k‖ := by
    apply (Nat.le_floor_iff (norm_nonneg _)).1
    exact Finset.sup_le fun i _ => (Nat.le_floor_iff (norm_nonneg _)).2 (by
      exact_mod_cast (show ((k i).natAbs : ℝ) ≤ ‖lattice k‖ from by
        simpa [lattice, vec, Real.norm_eq_abs, ← Int.cast_abs] using PiLp.norm_apply_le (lattice k) i)
      )
  have h : (latticeRadius k : ℝ) ≤ cellWeight k := by
    simpa [latticeRadius, cellWeight] using add_le_add_left hsup 1
  exact inv_anti₀ (by exact pow_pos (by exact_mod_cast latticeRadius_pos k) _) (pow_le_pow_left₀ (by positivity) h _)

private theorem limit_summable {A : Coeff d m} {ell : ℝ} {M : ℕ → ℝ} {L :
    PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)}
    (hell : 0 < ell) (he : Elliptic ell A) (hA : SmoothCoefficients A)
    (hM : ∀ r, CoefficientBound r (M r) A) (hL : PhaseKernelRep A 1 0 L)
    {n : Point d} (hn : ‖n‖ = 1) {x T : PhaseSeq d (PhaseGrad d m)}
    (hx : ModeSobolev ((d + 2 : ℕ) + 1 : ℕ) x)
    (hT : Tendsto (fun R : ℕ => ballGradient L R n x) atTop (𝓝 T)) :
    Summable (fun k => ‖T k‖) := by
  let s := d + 2
  obtain ⟨r, hr⟩ := RegBallBound.proof d s
  obtain ⟨C, hC, hb⟩ := hr m ell (max 0 (M r)) hell (le_max_left ..)
  let B := C * phaseNorm ((s + 1 : ℕ) : ℤ) x
  have hB : 0 ≤ B := mul_nonneg hC.le (Real.sqrt_nonneg _)
  have hp (R : ℕ) (k : PhaseMode d) :
      cellWeight k ^ s * ‖ballGradient L R n x k‖ ≤ B := by
    have hs : ∀ j ∉ modeBall d R, ballGradient L R n x j = 0 := by
      intro j hj
      unfold ballGradient
      exact BallExact.extend_off _ hj
    by_cases hk : k ∈ modeBall d R
    · have h := (hb A L hA he (coeffBound_mono (hM r) le_rfl (le_max_right ..)) hL n R hn).2 x
        (by simpa [s] using hx)
      rw [BallLimit.phaseNorm_finite s _ _ hs] at h
      refine le_trans ?_ h
      apply (Real.le_sqrt (by unfold cellWeight; positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).2
      exact Finset.single_le_sum (fun j _ => sq_nonneg (cellWeight j ^ s *
        ‖ballGradient L R n x j‖)) hk
    · rw [hs k hk, norm_zero, mul_zero]
      exact hB
  refine ((weight_summable d).mul_left B).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro k
  let E := lp.evalCLM (𝕜 := ℂ) (E := fun _ : PhaseMode d => PhaseGrad d m) (p := 2) k
  have hlim := ((E.continuous.tendsto T).comp hT).norm.const_mul (cellWeight k ^ s)
  have hh : cellWeight k ^ s * ‖T k‖ ≤ B :=
    le_of_tendsto hlim (Eventually.of_forall fun R => hp R k)
  rw [← div_eq_mul_inv, le_div_iff₀ (by unfold cellWeight; positivity)]
  simpa [mul_comm] using hh

private abbrev InputIndex (d : ℕ) := Fin d × Fin d × Bool

private def inputCoeff (n : Point d) (a : InputIndex d) : ℝ :=
  if a.2.2 then n a.1 else -n a.2.1

private def inputBasis (a : InputIndex d) : Point d :=
  if a.2.2 then basis a.2.1 else basis a.1

private def spectrumNormal (a : InputIndex d) (x : PhaseSeq d (PhaseVec (Fin m))) :
    PhaseSeq d (PhaseGrad d m) :=
  ⟨fun k => phaseNormal (inputBasis a) (x k), memℓp_gen (by
    have h : ‖inputBasis a‖ = 1 := by unfold inputBasis; split <;> simp [basis]
    simpa only [BallExact.normal_norm, h, one_mul] using
      (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).1 (lp.memℓp x))⟩

private theorem fixed_array {w : Fin d → Fin d → Field d m}
    (u : InputIndex d → PhaseSeq d (PhaseGrad d m))
    (hu : ∀ a k, u a k = phaseNormal (inputBasis a) (phaseSlice (w a.1 a.2.1) k))
    (n : Point d) (k : PhaseMode d) :
    (∑ a, (inputCoeff n a : ℂ) • u a : PhaseSeq d (PhaseGrad d m)) k = tangentArray n w k := by
  classical
  apply PiLp.ext
  intro b
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, lp.coeFn_sum, Finset.sum_apply,
    lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, WithLp.ofLp_sum,
    WithLp.ofLp_add, Pi.add_apply, PiLp.smul_apply, hu, tangentArray, phaseNormal,
    inputCoeff, inputBasis, Bool.false_eq_true, ite_false, ite_true,
    smul_eq_mul, tangent, PiLp.sub_apply, Complex.ofReal_neg,
    PiLp.smul_apply, Complex.ofReal_sub, Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem gradient_limit {A : Coeff d m} {ell : ℝ}
    {L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)}
    {n : Point d} {v : LiftFunction d m} {w : Fin d → Fin d → Field d m}
    (hd : 2 ≤ d) (hell : 0 < ell) (hA : SmoothCoefficients A) (he : Elliptic ell A)
    (hL : PhaseKernelRep A 1 0 L) (hn : Diophantine n) (hv : PhaseSolves A n (.inr w) v)
    (u T : InputIndex d → PhaseSeq d (PhaseGrad d m))
    (hu : ∀ a k, u a k = phaseNormal (inputBasis a) (phaseSlice (w a.1 a.2.1) k))
    (hT : ∀ a, Tendsto (fun R : ℕ => ballGradient L R n (u a)) atTop (𝓝 (T a)))
    (k : PhaseMode d) :
    ∑ a, (inputCoeff n a : ℂ) • T a k =
      -(Complex.I • phaseNormal (project n (phaseFreq k)) (phaseU n v 0 k)) := by
  let x : PhaseSeq d (PhaseGrad d m) := ∑ a, (inputCoeff n a : ℂ) • u a
  have h₁ := (RegBallExact.proof d m ell A L n v hd hell hA he hL hn).2 w x hv
    (fixed_array u hu n) k
  have h₂ : Tendsto (fun R : ℕ => ballGradient L R n x k) atTop
      (𝓝 (∑ a, (inputCoeff n a : ℂ) • T a k)) := by
    let E := lp.evalCLM (𝕜 := ℂ) (E := fun _ : PhaseMode d => PhaseGrad d m) (p := 2) k
    have hh (a : InputIndex d) := ((E.continuous.tendsto (T a)).comp (hT a)).const_smul
      (inputCoeff n a : ℂ)
    simpa only [x, map_sum, map_smul, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, E, lp.evalCLM,
        LinearMap.mkContinuous_apply, lp.evalₗ_apply, Function.comp_apply]
      using (tendsto_finsetSum Finset.univ fun a _ => hh a)
  exact tendsto_nhds_unique h₂ h₁

private abbrev KernelVec (d m : ℕ) := Vec (NeumannIndex d m × NeumannIndex d m)

private def kernelColumn (H : Tensor d m) (k : Fin d) (β : Fin m)
    (a : Option (InputIndex d)) (n : Point d) :
    PhaseGrad d m →L[ℝ] KernelVec d m :=
  ∑ b : NeumannIndex d m × NeumannIndex d m, ∑ r : Fin d,
    ((if b.1.2.1 = k then neumannPrefactor H n b.1.1 b.1.2.2 β else 0) *
      (a.elim 1 (fun a => -inputCoeff n a)) * tangent n b.2.1 b.2.2.1 r) •
      (Complex.reCLM.comp ((EuclideanSpace.proj (r, b.2.2.2)).restrictScalars ℝ)).smulRight
        (EuclideanSpace.single b 1)

private theorem kernelColumn_apply (H : Tensor d m) (k : Fin d) (β : Fin m)
    (a : Option (InputIndex d)) (n : Point d) (g : PhaseGrad d m)
    (b : NeumannIndex d m × NeumannIndex d m) :
    kernelColumn H k β a n g b =
      (if b.1.2.1 = k then neumannPrefactor H n b.1.1 b.1.2.2 β else 0) *
        (a.elim 1 (fun a => -inputCoeff n a)) *
        (phaseContract (tangent n b.2.1 b.2.2.1) g b.2.2.2).re := by
  classical
  simp only [kernelColumn, sum_apply, smul_apply,
    WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
    EuclideanSpace.proj, PiLp.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single b]
  · simp [phaseContract, Complex.re_sum, Complex.mul_re, ← Finset.mul_sum, mul_assoc]
  · intro b' _ hne
    simp [Ne.symm hne]
  · simp

private abbrev TensorCoordinates (d m : ℕ) := Fin d → Fin d → Fin m → Fin m → ℝ

private theorem normalBlock_smooth (i j : Fin m) :
    ContDiff ℝ ∞ (fun p : TensorCoordinates d m × Point d => normalBlock p.1 p.2 i j) := by
  simp only [normalBlock, Matrix.of_apply]
  fun_prop

private theorem normalBlock_det_smooth :
    ContDiff ℝ ∞ (fun p : TensorCoordinates d m × Point d => (normalBlock p.1 p.2).det) := by
  simp only [Matrix.det_apply]
  exact ContDiff.sum fun σ _ =>
    (contDiff_prod fun i _ => normalBlock_smooth (σ i) i).const_smul (Equiv.Perm.sign σ)

private theorem prefactor_smooth (p : TensorCoordinates d m × Point d) (hp : (normalBlock p.1 p.2).det ≠ 0)
    (i : Fin d) (α β : Fin m) :
    ContDiffAt ℝ ∞ (fun q : TensorCoordinates d m × Point d => neumannPrefactor q.1 q.2 i α β) p := by
  simp only [neumannPrefactor, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.inv_def, Ring.inverse_eq_inv]
  apply ContDiffAt.sum
  intro j _
  refine (ContDiff.sum fun l _ => ?_).contDiffAt.mul
    ((normalBlock_det_smooth (d := d) (m := m)).contDiffAt.inv hp |>.mul ?_)
  · fun_prop
  · simp only [Matrix.adjugate_apply, Matrix.det_apply, Matrix.updateRow_apply]
    apply ContDiffAt.sum
    intro σ _
    apply ContDiffAt.const_smul
    apply contDiffAt_prod
    intro r _
    split
    · exact contDiffAt_const
    · exact (normalBlock_smooth _ _).contDiffAt

private theorem kernelColumn_smooth (p : TensorCoordinates d m × Point d)
    (hp : (normalBlock p.1 p.2).det ≠ 0) (k : Fin d) (β : Fin m) (a : Option (InputIndex d)) :
    ContDiffAt ℝ ∞ (fun q : TensorCoordinates d m × Point d => kernelColumn q.1 k β a q.2) p := by
  unfold kernelColumn
  apply ContDiffAt.sum
  intro b _
  apply ContDiffAt.sum
  intro r _
  refine ContDiffAt.smul_const ?_ _
  apply ContDiffAt.mul
  · apply ContDiffAt.mul
    · split
      · exact prefactor_smooth p hp _ _ _
      · exact contDiffAt_const
    · cases a with
      | none => exact contDiffAt_const
      | some a =>
          simp only [Option.elim, inputCoeff]
          split <;> fun_prop
  · simp only [tangent, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    fun_prop

private theorem affine_deriv_bound {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) (f : F → G) (c : F)
    {s : Set F} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (j : ℕ) (z : E)
    (hz : L z + c ∈ s) :
    ‖iteratedFDeriv ℝ j (fun x => f (L x + c)) z‖ ≤ ‖iteratedFDeriv ℝ j f (L z + c)‖ := by
  let u : Set F := (fun x => x + c) ⁻¹' s
  have ho : IsOpen u := hs.preimage (continuous_id.add continuous_const)
  have hu : ContDiffOn ℝ ∞ (fun x => f (x + c)) u :=
    hf.comp (contDiff_id.add contDiff_const).contDiffOn fun _ hx => hx
  have H := L.iteratedFDerivWithin_comp_right hu ho.uniqueDiffOn
    (ho.preimage L.continuous).uniqueDiffOn (x := z) hz (by simp : (j : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  rw [iteratedFDerivWithin_of_isOpen j (ho.preimage L.continuous) hz,
    iteratedFDerivWithin_of_isOpen j ho hz, iteratedFDeriv_comp_add_right] at H
  rw [show (fun x : E => f (L x + c)) = (fun x => f (x + c)) ∘ L from rfl, H]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hL) (norm_nonneg _)

private theorem specialize_parameter {E F G Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : E × F → G) (P : Z →L[ℝ] F) (hP : ‖P‖ ≤ 1)
    {U S : Set (E × F)} (hU : IsOpen U) (hS : IsCompact S) (hSU : S ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) (j : ℕ) :
    ∃ C : ℝ, ∀ (h : E) (z : Z), (h, P z) ∈ S →
      ‖iteratedFDeriv ℝ j (fun x => f (h, P x)) z‖ ≤ C := by
  have h := hf.continuousOn_iteratedFDerivWithin (m := j) (by simp) hU.uniqueDiffOn
  have h' := (h.congr fun p hp => (iteratedFDerivWithin_of_isOpen j hU hp).symm).mono hSU
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn h'
  refine ⟨C, fun a z hz => ?_⟩
  let L := (ContinuousLinearMap.inr ℝ E F).comp P
  have hL : ‖L‖ ≤ 1 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_inr_le_one ℝ E F)
      (norm_nonneg _)).trans (by rwa [one_mul])
  have he (x : Z) : L x + (a, 0) = (a, P x) := by simp [L]
  have hh := affine_deriv_bound L hL f (a, 0) hU hf j z (by rw [he]; exact hSU hz)
  simp only [he] at hh
  exact hh.trans (hC _ hz)

private theorem column_bounds (d m : ℕ) (ell B : ℝ) (hell : 0 < ell) :
    ∃ c : ℕ → ℝ, ∀ (H : TensorCoordinates d m), ‖H‖ ≤ B →
    (∀ ξ, ell * gradientNormSq ξ ≤ energyForm (fun _ => H) (0 : Point d) ξ) →
    ∀ k β a, ContDiffOn ℝ ∞ (fun z : Point d × Point d => kernelColumn H k β a z.1)
      (shell d ×ˢ univ) ∧
      ∀ j z, z ∈ shell d ×ˢ univ →
        ‖iteratedFDeriv ℝ j (fun z : Point d × Point d => kernelColumn H k β a z.1) z‖ ≤ c j := by
  classical
  let T : Set (TensorCoordinates d m) := {H | ∀ ξ,
    ell * gradientNormSq ξ ≤ energyForm (fun _ => H) (0 : Point d) ξ}
  have hT : IsClosed T := by
    rw [show T = (⋂ ξ : Fin d → Fin m → ℝ, {H : TensorCoordinates d m |
      ell * gradientNormSq ξ ≤ energyForm (fun _ => H) (0 : Point d) ξ}) from by
        ext H; simp [T]]
    apply isClosed_iInter
    intro ξ
    apply isClosed_le continuous_const
    unfold energyForm
    fun_prop
  let S : Set (TensorCoordinates d m × Point d) :=
    (Metric.closedBall 0 B ∩ T) ×ˢ
      (Metric.closedBall 0 2 ∩ {n : Point d | 1 / 2 ≤ ‖n‖})
  have hS : IsCompact S :=
    ((isCompact_closedBall _ _).inter_right hT).prod
      ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm))
  let U : Set (TensorCoordinates d m × Point d) := {p | (normalBlock p.1 p.2).det ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun normalBlock_det_smooth.continuous continuous_const
  have hSU : S ⊆ U := by
    rintro ⟨H, n⟩ hp
    have hn : 0 < ‖n‖ := lt_of_lt_of_le (by norm_num) hp.2.2
    let v := ‖n‖⁻¹ • n
    have hv : ‖v‖ = 1 := by simp [v, norm_smul, hn.ne']
    have hb := CellNormalInverse.proof d m ell H hell (fun _ ξ => hp.1.2 ξ) v hv
    have hmat : normalBlock H v = (‖n‖⁻¹ ^ 2) • normalBlock H n := by
      ext α β
      simp [v, normalBlock, Finset.mul_sum, pow_two]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hd := (isUnit_iff_ne_zero.mp hb.1)
    rw [hmat, Matrix.det_smul] at hd
    exact right_ne_zero_of_mul hd
  let I := Fin d × Fin m × Option (InputIndex d)
  let f (i : I) (p : TensorCoordinates d m × Point d) := kernelColumn p.1 i.1 i.2.1 i.2.2 p.2
  have hfs (i : I) : ContDiffOn ℝ ∞ (f i) U :=
    fun p hp => (kernelColumn_smooth p hp _ _ _).contDiffWithinAt
  let P := ContinuousLinearMap.fst ℝ (Point d) (Point d)
  have hb (i : I) (j : ℕ) := specialize_parameter (f i) P
    (ContinuousLinearMap.norm_fst_le ℝ _ _) hU hS hSU (hfs i) j
  choose C hC using hb
  refine ⟨fun j => ∑ i : I, max 0 (C i j), ?_⟩
  intro H hHB hHE k β a
  let i : I := (k, β, a)
  have hmem (z : Point d × Point d) (hz : z ∈ shell d ×ˢ univ) : (H, z.1) ∈ S :=
    ⟨⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hHB, hHE⟩,
      ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hz.1.2.le, hz.1.1.le⟩⟩
  refine ⟨fun z hz => ?_, fun j z hz => ?_⟩
  · have hmap : ContDiff ℝ ∞ (fun z : Point d × Point d => (H, z.1)) :=
      contDiff_const.prodMk P.contDiff
    exact ((kernelColumn_smooth (H, z.1) (hSU (hmem z hz)) k β a).comp z
      hmap.contDiffAt).contDiffWithinAt
  · exact (hC i j H z (hmem z hz)).trans ((le_max_right 0 (C i j)).trans
      (Finset.single_le_sum (f := fun i => max 0 (C i j)) (fun _ _ => le_max_left _ _)
        (Finset.mem_univ i)))

private def encodeGrad (d m : ℕ) : (Point d →L[ℝ] Value m) →L[ℝ] PhaseGrad d m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun L => WithLp.toLp 2 (fun a : Fin d × Fin m => (L (basis a.1) a.2 : ℂ))
      map_add' := fun L R => by ext a; simp
      map_smul' := fun c L => by ext a; simp [Complex.real_smul] }

private def correctorGrad (u : Field d m) (k : Fin d) (β : Fin m)
    (z : Point d × Point d) : PhaseGrad d m :=
  encodeGrad d m (affineCLM k β + fderiv ℝ u z.2)

private theorem correctorGrad_bounds (d m : ℕ) (J : ℕ → ℝ) :
    ∃ c : ℕ → ℝ, ∀ (u : Field d m) (k : Fin d) (β : Fin m), TorusSmooth u →
      (∀ j, CellJetBound j (J j) u) →
      ContDiff ℝ ∞ (correctorGrad u k β) ∧
      (∀ j z, ‖iteratedFDeriv ℝ j (correctorGrad u k β) z‖ ≤ c j) ∧
      ∀ x, Periodic fun y => correctorGrad u k β (x, y) := by
  let c := ‖encodeGrad d m‖
  refine ⟨fun j => c * (1 + max 1 (d : ℝ) ^ (j+1) * J (j+1)), ?_⟩
  intro u k β hu huJ
  let P := ContinuousLinearMap.snd ℝ (Point d) (Point d)
  let F := fun y => fderiv ℝ u y
  have hF : ContDiff ℝ ∞ F := hu.1.fderiv_right (by simp)
  have hAff : ‖affineCLM k β‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simpa [affineCLM, norm_smul, basis] using PiLp.norm_apply_le x k
  let E := encodeGrad d m
  have hG : ContDiff ℝ ∞ (fun z => affineCLM k β + F (P z)) :=
    contDiff_const.add (hF.comp P.contDiff)
  refine ⟨E.contDiff.comp hG, fun j z => ?_, fun x y z => ?_⟩
  · have hj := (JetBound.id_iff.1 (JetBound.of_cellJetBound hu.1 (huJ (j+1))))
      (j+1) le_rfl z.2 (Set.mem_univ _)
    have hD : ‖iteratedFDeriv ℝ j F z.2‖ ≤ max 1 (d : ℝ) ^ (j+1) * J (j+1) := by
      rwa [norm_iteratedFDeriv_fderiv]
    have hP : ‖P‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro w
      simp [P, Prod.norm_def]
    have hcomp := affine_deriv_bound P hP F 0 isOpen_univ hF.contDiffOn j z (mem_univ _)
    simp only [add_zero] at hcomp
    have hcomp' := hcomp.trans hD
    change ‖iteratedFDeriv ℝ j (E ∘ fun z => affineCLM k β + F (P z)) z‖ ≤ _
    refine (E.norm_iteratedFDeriv_comp_left hG.contDiffAt (by simp)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    cases j with
    | zero =>
        simp only [norm_iteratedFDeriv_zero] at hcomp' ⊢
        exact (norm_add_le ..).trans (add_le_add hAff hcomp')
    | succ j =>
        rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (fun z => affineCLM k β + F (P z)) =
          fderiv ℝ (fun z => F (P z)) from funext fun _ => fderiv_const_add _ ,
          norm_iteratedFDeriv_fderiv]
        exact hcomp'.trans (le_add_of_nonneg_left zero_le_one)
  · have he : (fun y => u (y + lattice z)) = u := funext fun y => hu.2 y z
    unfold correctorGrad
    dsimp only
    rw [← fderiv_comp_add_right, he]

private theorem correctorGrad_contract (u : Field d m) (hu : TorusSmooth u)
    (k : Fin d) (β : Fin m) (t : Point d) (θ : Point d) (α : Fin m) (n : Point d) :
    (phaseContract t (correctorGrad u k β (n, θ)) α).re =
      fderiv ℝ (fun y => affine k β y + u y) θ t α := by
  have hb : ∑ r : Fin d, t r • basis r = t := by
    simpa [basis, EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr t
  have hA : HasFDerivAt (affine k β) (affineCLM k β) θ := (affineCLM k β).hasFDerivAt
  change _ = fderiv ℝ (affine k β + u) θ t α
  rw [(hA.add (hu.1.differentiable (by simp) θ).hasFDerivAt).fderiv]
  conv_rhs => rw [← hb, map_sum]
  simp [phaseContract, correctorGrad, encodeGrad, Complex.re_sum, Complex.mul_re,
    WithLp.ofLp_sum, smul_eq_mul, mul_add]

private theorem series_sum (h : RegKernelAlgebra.Stmt) (D : ℕ) (C : ℕ → ℕ → ℝ)
    (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {ι : Type} [Fintype ι] :
    ∃ C' : ℕ → ℕ → ℝ, ∀ e : (Fin (D+1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D+1),
      IsFrame e → ∀ (K : ι → Point (D+1) → Point (D+1) → W),
      (∀ i, ∃ K₀ B, KernelSeries C e K₀ B (K i)) →
      ∃ K₀ B, KernelSeries C' e K₀ B (fun x y => ∑ i, K i x y) := by
  classical
  suffices ∀ S : Finset ι, ∃ C' : ℕ → ℕ → ℝ,
      ∀ e : (Fin (D+1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D+1), IsFrame e →
        ∀ (K : ι → Point (D+1) → Point (D+1) → W),
        (∀ i ∈ S, ∃ K₀ B, KernelSeries C e K₀ B (K i)) →
        ∃ K₀ B, KernelSeries C' e K₀ B (fun x y => ∑ i ∈ S, K i x y) by
    obtain ⟨C', hC'⟩ := this Finset.univ
    exact ⟨C', fun e he K hK => hC' e he K (fun i _ => hK i)⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
      obtain ⟨C', hC'⟩ := h D C C (fun _ => 0)
      refine ⟨C', fun e he K _ => ?_⟩
      simpa only [Finset.sum_empty] using ((hC' W W e he).2.2 (fun _ => 0)
        contDiff_const.contDiffOn (fun j z _ => by simp) (fun _ _ _ => rfl))
  | insert i S hi ih =>
      obtain ⟨C', hC'⟩ := ih
      obtain ⟨C'', hC''⟩ := h D C C' (fun _ => 0)
      refine ⟨C'', fun e he K hK => ?_⟩
      obtain ⟨K₀, B, h₀⟩ := hK i (Finset.mem_insert_self ..)
      obtain ⟨K₁, B₁, h₁⟩ := hC' e he K (fun j hj => hK j (Finset.mem_insert_of_mem hj))
      simpa only [Finset.sum_insert hi] using (hC'' W W e he).1 _ _ _ _ _ _ h₀ h₁

private theorem cell_bounds (d m : ℕ) (ell : ℝ) (M : ℕ → ℝ) (hell : 0 < ell) :
    ∃ (J P : ℕ → ℝ) (B : ℝ), (∀ j, 0 ≤ P j) ∧
      ∀ (A : Coeff d m) (χ χstar : Corrector d m) (H : Tensor d m),
        SmoothCoefficients A → Elliptic ell A → (∀ r, CoefficientBound r (M r) A) →
        HasCells A χ χstar H →
        ‖(show TensorCoordinates d m from H)‖ ≤ B ∧
        (∀ ξ, ell * gradientNormSq ξ ≤ energyForm (fun _ => H) (0 : Point d) ξ) ∧
        (∀ j k β, CellJetBound j (J j) (χstar k β)) ∧
        ∃ Φ, HasFluxPotential (adjoint A) (effective (adjoint A) χstar) χstar Φ ∧
          ∀ j l i k β, CellJetBound j (P j) (fun θ => (-1 / 2 : ℝ) • Φ l i k β θ) := by
  let M' (r : ℕ) := max 0 (M r)
  have hc (j : ℕ) := CellCorrectorBounds.proof d m j ell (M' (j+d+2)) hell (le_max_left ..)
  have hp (j : ℕ) := CellFluxDefectBounds.proof d m (j+d+3) ell
    (M' (j+d+3+d+3)) hell (le_max_left ..)
  choose J hJ hJb using hc
  choose Q hQ hQb using hp
  obtain ⟨D, hD, hΦ⟩ := CellFluxPotential.proof d m
  obtain ⟨_, _, hE⟩ := CellHomogenizedEnergy.proof d m ell (M' 0) hell (le_max_left ..)
  let B := (d : ℝ) * m * (M' 0 * (1 + J 1))
  refine ⟨J, fun j => D j * Q j, B, fun j => mul_nonneg (hD j).le (hQ j).le, ?_⟩
  intro A χ χstar H hA he hM hC
  have hb r := coeffBound_mono (hM r) le_rfl (le_max_right 0 (M r))
  have hadj := CellAdjointCoefficients.proof d m ell A
  have hadjA := hadj.2.1 hA
  have hadjE := hadj.1 he
  have hadjM (r : ℕ) := hadj.2.2 r (M' r) (hb r)
  have hB : 0 ≤ B := by
    have hJ₁ := (hJ 1).le
    dsimp [B, M']; positivity
  have hHJ := effective_entry_bound (le_max_left 0 (M 0)) (hJ 1).le (hb 0) hC
    (hJb 1 A χ he hA (hb _) hC.1)
  refine ⟨(pi_norm_le_iff_of_nonneg hB).2 fun i =>
    (pi_norm_le_iff_of_nonneg hB).2 fun j =>
      (pi_norm_le_iff_of_nonneg hB).2 fun α => (pi_norm_le_iff_of_nonneg hB).2 fun β => by
          simpa [Real.norm_eq_abs, B] using hHJ i j α β,
    ?_, fun j => hJb j (adjoint A) χstar hadjE hadjA (hadjM _) hC.2.1, ?_⟩
  · intro ξ
    rw [hC.2.2.2.2.2.2.1]
    exact (hE A χ he hA (hb 0) hC.1 0 ξ).1
  · obtain ⟨Φ, hΦs, hΦj⟩ := hΦ (adjoint A) χstar hadjA hC.2.1
    refine ⟨Φ, hΦs, fun j l i k β => ?_⟩
    let L : Value m →L[ℝ] Value m := (-1 / 2 : ℝ) • ContinuousLinearMap.id ℝ _
    have hL : ‖L‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro x
      norm_num [L, norm_smul, Real.norm_eq_abs]
      linarith [norm_nonneg x]
    exact map_jet L ⟨(hΦs.1 l i k β).1, (hΦs.1 l i k β).2.1⟩
      (hΦj j (Q j) (hQb j (adjoint A) χstar hadjE hadjA (hadjM _) hC.2.1) l i k β) hL

private theorem bounded_inputs (d m : ℕ) (P : ℕ → ℝ) (hP : ∀ j, 0 ≤ P j) :
    ∃ Q : ℕ → ℝ, ∀ (w : Fin d → Fin d → Field d m),
      (∀ i j, TorusSmooth (w i j)) → (∀ r i j, CellJetBound r (P r) (w i j)) →
      ∃ (x : InputIndex d → PhaseSeq d (PhaseGrad d m)),
        (∀ a k, x a k = phaseNormal (inputBasis a) (phaseSlice (w a.1 a.2.1) k)) ∧
        ∀ (a : InputIndex d) (s : ℕ), ModeSobolev (s : ℤ) (x a) ∧ phaseNorm (s : ℤ) (x a) ≤ Q s := by
  have hs s := slice_bounds d (Fin m) s
  choose C hC h using hs
  refine ⟨fun s => C s * P (s+d+2), ?_⟩
  intro w hw hjet
  have h₀ (a : InputIndex d) := (PhaseSpectrumParseval.proof (w a.1 a.2.1)
    (hw a.1 a.2.1)).2.2 1 0 one_pos
  choose u hu _ using h₀
  let x (a : InputIndex d) := spectrumNormal a (u a)
  have hx (a : InputIndex d) (k : PhaseMode d) :
      x a k = phaseNormal (inputBasis a) (phaseSlice (w a.1 a.2.1) k) := by
    have hh := hu a k
    change phaseNormal (inputBasis a) (u a k) = _
    rw [hh]
    simp [phaseWeight]
  refine ⟨x, hx, ?_⟩
  intro a s
  have hn : ‖inputBasis a‖ = 1 := by unfold inputBasis; split <;> simp [basis]
  have he (k : PhaseMode d) : ‖x a k‖ = ‖phaseSlice (w a.1 a.2.1) k‖ := by
    rw [hx, BallExact.normal_norm, hn, one_mul]
  simpa only [ModeSobolev, phaseNorm, he] using h s (w a.1 a.2.1) (P (s+d+2))
    (hw a.1 a.2.1) (hjet _ _ _) (hP _)

private theorem series_mono {D : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {C C' : ℕ → ℕ → ℝ} {e : (Fin (D+1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D+1)}
    {K₀ : Point (D+1) × Point (D+1) → W}
    {B : (Fin (D+1) → ℤ) → (ℝ × Point D) × Point (D+1) → W}
    {K : Point (D+1) → Point (D+1) → W}
    (h : KernelSeries C e K₀ B K) (hle : ∀ j N, C j N ≤ C' j N) :
    KernelSeries C' e K₀ B K :=
  ⟨h.smooth, fun j z hz => (h.bound j z hz).trans (hle j 0), h.periodic, h.profile,
    fun k hk j N z hz => (h.profile_bound k hk j N z hz).trans
      (mul_le_mul_of_nonneg_right (hle j N) (by positivity)),
    h.profile_periodic, h.support, h.hasSum⟩

private theorem contract_sum {ι : Type} [Fintype ι]
    (n : Point d) (g : ι → PhaseGrad d m) (c : ι → ℝ) (α : Fin m) :
    (phaseContract n (∑ a, (c a : ℂ) • g a) α).re =
      ∑ a, c a * (phaseContract n (g a) α).re := by
  let E : PhaseGrad d m →L[ℂ] ℂ :=
    (EuclideanSpace.proj α).comp (phaseContractCLM n)
  have he (z : PhaseGrad d m) : E z = phaseContract n z α := by
    simp [E, phaseContractCLM_apply]
  simp only [← he, map_sum, map_smul, Complex.re_sum, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

end BoundaryLayers.KernelNeumann

namespace BoundaryLayers

open KernelNeumann

public theorem RegKernelNeumann.of_inputs (h1 : RegOutputs.Stmt) (h2 : RegSynthesis.Stmt)
    (h3 : RegKernelAlgebra.Stmt) : RegKernelNeumann.Stmt := by
  classical
  intro D m ell M hD _ hell
  let d := D + 1
  let G := PhaseGrad d m
  let W := KernelVec d m
  let I := Fin d × Fin m × Option (InputIndex d)
  have hd : 2 ≤ d := by dsimp [d]; omega
  obtain ⟨J, P, HB, hP, hcells⟩ := cell_bounds d m ell M hell
  obtain ⟨Q, hinputs⟩ := bounded_inputs d m P hP
  let M' s := max (M s) (Q s)
  obtain ⟨C₀, h₀⟩ := h1 D m ell M' hD hell
  obtain ⟨C₁, hsyn⟩ := h2 D C₀
  obtain ⟨cG, hG⟩ := correctorGrad_bounds d m J
  obtain ⟨cH, hH⟩ := column_bounds d m ell HB hell
  obtain ⟨C₂, hsm⟩ := h3 D C₁ C₁ cG
  obtain ⟨C₃, hmul⟩ := h3 D (fun j N => max (C₁ j N) (C₂ j N)) C₁ cH
  obtain ⟨C, hsum⟩ := series_sum h3 D C₃ W (ι := I)
  refine ⟨C, ?_⟩
  intro A χ χstar H e hA he hM hc hf
  obtain ⟨hHB, hHE, hJ, Φ, hΦ, hΦj⟩ := hcells A χ χstar H hA he hM hc
  let w (k : Fin d) (β : Fin m) (i j : Fin d) (θ : Point d) : Value m :=
    (-1 / 2 : ℝ) • Φ j i k β θ
  have hw (k : Fin d) (β : Fin m) (i j : Fin d) : TorusSmooth (w k β i j) :=
    ⟨(hΦ.1 j i k β).1.const_smul _, fun y z => congrArg ((-1 / 2 : ℝ) • ·) ((hΦ.1 j i k β).2.1 y z)⟩
  have hadj := CellAdjointCoefficients.proof d m ell A
  have hA' := hadj.2.1 hA
  have he' := hadj.1 he
  have hM' r := hadj.2.2 r (M r) (hM r)
  obtain ⟨L, hL⟩ := exists_unweighted hell he' hA' hM'
  have hx (k : Fin d) (β : Fin m) := hinputs (w k β) (hw k β) (fun r i j => hΦj r j i k β)
  choose x hxrep hxbound using hx
  have hout (k : Fin d) (β : Fin m) (a : InputIndex d) :=
    (h₀ (adjoint A) L e hA' he' (fun r => coeffBound_mono (hM' r) le_rfl (le_max_left ..)) hL hf).2
      (x k β a) (fun s => ⟨(hxbound k β a s).1, (hxbound k β a s).2.trans (le_max_right ..)⟩)
  choose S B T hT hTlim using hout
  let F (i : I) : Point d → Point d → G :=
    match i.2.2 with
    | none => fun n θ => correctorGrad (χstar i.1 i.2.1) i.1 i.2.1 (n, θ)
    | some a => fun n θ => phaseSynthesis (T i.1 i.2.1 a n) θ
  have hF (i : I) : ∃ S B, KernelSeries (fun j N => max (C₁ j N) (C₂ j N)) e S B (F i) := by
    rcases i with ⟨k, β, _ | a⟩
    · obtain ⟨hs, hb, hp⟩ := hG (χstar k β) k β ⟨(hc.2.1 k β).1, (hc.2.1 k β).2.1⟩
        (fun j => hJ j k β)
      obtain ⟨K₀, B₀, hh⟩ := (hsm G G e hf).2.2 _ hs.contDiffOn (fun j z _ => hb j z) hp
      exact ⟨K₀, B₀, series_mono hh (fun _ _ => le_max_right ..)⟩
    · obtain ⟨K₀, B₀, hh⟩ := hsyn G G (LinearMap.id (R := ℝ)) e _ _ _
        (fun _ => le_rfl) hf (hT k β a)
      exact ⟨K₀, B₀, series_mono hh (fun _ _ => le_max_left ..)⟩
  let K (i : I) (n θ : Point d) : W := kernelColumn H i.1 i.2.1 i.2.2 n (F i n θ)
  have hK (i : I) : ∃ K₀ B, KernelSeries C₃ e K₀ B (K i) := by
    obtain ⟨S, B, hs⟩ := hF i
    obtain ⟨hsm, hb⟩ := hH H hHB hHE i.1 i.2.1 i.2.2
    exact (hmul G W e hf).2.1 _ _ _ _ hsm hb (fun _ _ _ => rfl) hs
  obtain ⟨K₀, B, hKsum⟩ := hsum e hf K hK
  refine ⟨K₀, B, _, hKsum, ?_⟩
  intro n V hn θ
  have hs (k : Fin d) (β : Fin m) (a : InputIndex d) : Summable fun j => ‖T k β a n j‖ :=
    limit_summable hell he' hA' hM' hL hn.1.1 (hxbound k β a (d + 3)).1
      (hTlim k β a n hn.1.1)
  have hv (k : Fin d) (β : Fin m) : PhaseSolves (adjoint A) n (.inr (w k β)) (V k β) :=
    ⟨hw k β, primitive hc hΦ n k β ▸ (hn.2 k β).1⟩
  have hlimit (k : Fin d) (β : Fin m) := gradient_limit hd hell hA' he' hL hn.1 (hv k β)
    (x k β) (fun a => T k β a n) (hxrep k β) (fun a => hTlim k β a n hn.1.1)
  apply PiLp.ext
  intro b
  change (∑ x : I, K x n θ) b = _
  have hsum_apply : (∑ x : I, K x n θ) b = ∑ x : I, (K x n θ) b :=
    map_sum (EuclideanSpace.proj (𝕜 := ℝ) b) _ _
  rw [hsum_apply]
  simp only [vec, WithLp.ofLp_toLp, K, kernelColumn_apply]
  simp only [I, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b.1.2.1]
  · apply Finset.sum_congr rfl
    intro β _
    let k := b.1.2.1
    let i := b.2.1
    let j := b.2.2.1
    let α := b.2.2.2
    have hcχ : TorusSmooth (χstar k β) := ⟨(hc.2.1 k β).1, (hc.2.1 k β).2.1⟩
    have hv₀ := (hv k β).2.1
    have hrec := reconstruct hv₀ (inputCoeff n) (fun a => T k β a n) (hs k β)
      (hlimit k β) i j α θ
    rw [contract_sum] at hrec
    have hder : fderiv ℝ (fun y => affine k β y + χstar k β y + V k β (y, 0)) θ =
        fderiv ℝ (fun y => affine k β y + χstar k β y) θ +
          fderiv ℝ (fun y => V k β (y, 0)) θ := by
      exact fderiv_fun_add ((affineCLM k β).differentiableAt.add
        (hcχ.1.differentiable (by simp) θ))
        ((phaseFaceSmooth hv₀).1.differentiable (by simp) θ)
    simp only [Fintype.sum_option, F, Option.elim, mul_one, k, i, j, α] at hrec hder ⊢
    rw [hder, add_apply, PiLp.add_apply, ← hrec]
    rw [correctorGrad_contract _ hcχ]
    simp only [ite_true, mul_neg, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum, mul_assoc, mul_add]
    rfl
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

end BoundaryLayers
