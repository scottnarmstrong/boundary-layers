/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Phase.SmallMode
public import BoundaryLayers.Statements.Phase.Weights
public import BoundaryLayers.Statements.Phase.Dictionary
import BoundaryLayers.Proofs.Phase.SmallModeTraceBounds.SmallMode
import BoundaryLayers.Proofs.Lift.TailEnergy.TailAux

/-! NOTE §§3, 4. The lifted trace and conormal conventions are those of SZ17 L565–605 and SZ16
L2252–2266. The squared spectrum and tangent symbol calculations are adapted from
BoundaryLayers/Proofs/Phase/SignedDatumEnergyAndFaceEnergy/WeightedEnergy.lean. -/

open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem weight_pos (s : ℤ) (k : PhaseMode d) : 0 < phaseWeight 1 s k := by
  unfold phaseWeight
  positivity

private theorem weight_mono {s t : ℤ} (hst : s ≤ t) (k : PhaseMode d) :
    phaseWeight 1 s k ≤ phaseWeight 1 t k := by
  unfold phaseWeight
  exact zpow_le_zpow_right₀ (by linarith [norm_nonneg (lattice k)] : 1 ≤ 1 + 1 * ‖lattice k‖) hst

private theorem sq_summable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : ℤ} {u : PhaseMode d → F} {x : PhaseSeq d F}
    (hx : PhaseRep 1 s u x) :
    Summable (fun k => (phaseWeight 1 s k * ‖u k‖)^2) := by
  have h := (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  unfold PhaseRep at hx
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, hx, norm_smul,
    Real.norm_eq_abs, abs_of_pos (weight_pos s _)] using h

private theorem mode_le {F : Type*} [NormedAddCommGroup F] {s : ℤ}
    {u : PhaseMode d → F} (hu : Summable (fun k => (phaseWeight 1 s k * ‖u k‖)^2))
    (k : PhaseMode d) : phaseWeight 1 s k * ‖u k‖ ≤ phaseNorm s u := by
  unfold phaseNorm
  have hh := hu.le_tsum k (fun j _ => sq_nonneg _)
  exact (Real.le_sqrt (mul_nonneg (weight_pos s k).le (norm_nonneg _)) (tsum_nonneg fun _ => sq_nonneg _)).2 hh

private theorem datum_mode (spec : PhaseSpectrumParseval.Stmt)
    (s t : ℤ) (hst : s ≤ t) (g : Field d m) (hg : TorusSmooth g) (k : PhaseMode d) :
    phaseWeight 1 s k * ‖phaseSlice g k‖ ≤ phaseNorm t (phaseSlice g) := by
  obtain ⟨x, hx, _⟩ := (spec g hg).2.2 1 t one_pos
  exact (mul_le_mul_of_nonneg_right (weight_mono hst k) (norm_nonneg _)).trans
    (mode_le (sq_summable hx) k)

private theorem datum_mono (spec : PhaseSpectrumParseval.Stmt)
    (s t : ℤ) (hst : s ≤ t) (g : Field d m) (hg : TorusSmooth g) :
    phaseNorm s (phaseSlice g) ≤ phaseNorm t (phaseSlice g) := by
  obtain ⟨x, hx, _⟩ := (spec g hg).2.2 1 s one_pos
  obtain ⟨y, hy, _⟩ := (spec g hg).2.2 1 t one_pos
  unfold phaseNorm
  apply Real.sqrt_le_sqrt
  exact Summable.tsum_le_tsum (fun k => by
    exact pow_le_pow_left₀ (mul_nonneg (weight_pos s k).le (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (weight_mono hst k) (norm_nonneg _)) 2) (sq_summable hx) (sq_summable hy)

private theorem p_zero (n : Point d) : phaseP n 0 = 0 := by
  have hz : lattice (0 : PhaseMode d) = 0 := by
    ext i
    simp [lattice, vec]
  simp [phaseP, phaseFreq, hz, project]

private theorem phaseU_face (n : Point d) (v : LiftFunction d m) :
    phaseU n v 0 = phaseSlice (fun y => v (y, 0)) := by
  unfold phaseU phaseMoving
  simp

private theorem p_bound (n : Point d) (hn : ‖n‖ = 1) (k : PhaseMode d) :
    phaseP n k ≤ (4 * Real.pi) * (1 + ‖lattice k‖) := by
  have h := norm_inner_le_norm (𝕜 := ℝ) n (phaseFreq k)
  rw [hn, one_mul] at h
  have hi : ‖inner ℝ n (phaseFreq k) • n‖ ≤ ‖phaseFreq k‖ := by
    rw [norm_smul, hn, mul_one]
    exact h
  have hp : phaseP n k ≤ 2 * ‖phaseFreq k‖ := by
    unfold phaseP project
    linarith [norm_sub_le (phaseFreq k) (inner ℝ n (phaseFreq k) • n)]
  rw [phaseFreq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hp
  linarith [Real.pi_pos]

private theorem pf_summable (spec : PhaseSpectrumParseval.Stmt) (n : Point d)
    (hn : ‖n‖ = 1) (v : LiftFunction d m) (hv : LiftClass n v) (s : ℤ) :
    Summable (fun k => (phaseWeight 1 s k * ‖phaseP n k • phaseU n v 0 k‖)^2) := by
  have hs := TailAux.sliceSmooth hv.1 hv.2.1 (t := 0) le_rfl
  obtain ⟨x, hx, _⟩ := (spec _ hs).2.2 1 (s + 1) one_pos
  have hsum := (sq_summable hx).mul_left ((4 * Real.pi)^2)
  apply hsum.of_nonneg_of_le
  · intro k
    positivity
  · intro k
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ phaseP n k from norm_nonneg _), phaseU_face]
    have hw : phaseWeight 1 (s + 1) k = phaseWeight 1 s k * (1 + ‖lattice k‖) := by
      simp only [phaseWeight, one_mul]
      rw [zpow_add₀ (by positivity : 1 + ‖lattice k‖ ≠ 0), zpow_one]
    rw [hw, ← mul_pow]
    apply pow_le_pow_left₀ (mul_nonneg (weight_pos s k).le (mul_nonneg (norm_nonneg _) (norm_nonneg _))) _ 2
    have hp := p_bound n hn k
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (weight_pos s k).le)
      (norm_nonneg (phaseSlice (fun y => v (y, 0)) k))
    calc
      _ = phaseWeight 1 s k * phaseP n k * ‖phaseSlice (fun y => v (y, 0)) k‖ := by unfold phaseP; ring
      _ ≤ _ := hh.trans_eq (by ring)

private theorem tangent_symbol_le (n : Point d) (hn : ‖n‖ = 1) (k : PhaseMode d)
    (i j : Fin d) : ‖cellSymbol k (tangent n i j)‖ ≤ 2 * phaseP n k := by
  have ho : inner ℝ n (tangent n i j) = 0 := by
    simp [tangent, inner_sub_right, inner_smul_right, basis,
      EuclideanSpace.inner_single_right, mul_comm]
  have he : inner ℝ (phaseFreq k) (tangent n i j) =
      inner ℝ (project n (phaseFreq k)) (tangent n i j) := by
    simp [project, inner_sub_left, real_inner_smul_left, ho]
  have ht : ‖tangent n i j‖ ≤ 2 := by
    have h i := (PiLp.norm_apply_le n i).trans_eq hn
    refine (norm_sub_le _ _).trans ?_
    simp only [tangent, norm_smul, basis, EuclideanSpace.single, PiLp.norm_single,
      norm_one, mul_one] at *
    linarith [h i, h j]
  have hs : ‖cellSymbol k (tangent n i j)‖ =
      ‖inner ℝ (phaseFreq k) (tangent n i j)‖ := by
    simp [cellSymbol, phaseFreq, real_inner_smul_left]
  rw [hs, he]
  have hb := mul_le_mul_of_nonneg_left ht (norm_nonneg (project n (phaseFreq k)))
  exact (norm_inner_le_norm _ _).trans (by simpa [phaseP, mul_comm] using hb)

private theorem zero_mean_mode (v : LiftFunction d m)
    (hv : Integrable (fun θ => v (θ, 0)) (torus d))
    (hz : average (fun θ => v (θ, 0)) = 0) :
    phaseSlice (fun θ => v (θ, 0)) 0 = 0 := by
  ext a
  change cellCoeff (fun θ => (v (θ, 0) a : ℂ)) 0 = 0
  let L : Value m →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj a)
  simp only [cellCoeff, neg_zero, cellCharacter, UnitAddTorus.mFourier_zero,
    ContinuousMap.one_apply, one_mul]
  change ∫ θ, L (v (θ, 0)) ∂torus d = 0
  rw [L.integral_comp_comm hv, ← average, hz, map_zero]

private theorem input_mono (spec : PhaseSpectrumParseval.Stmt)
    {A : Coeff d m} {n : Point d} {v : LiftFunction d m} {g : PhaseInput d m}
    (hv : PhaseSolves A n g v) {s t : ℤ} (hst : s ≤ t) :
    phaseInputNorm s g ≤ phaseInputNorm t g := by
  cases g with
  | inl f => exact datum_mono spec s t hst f hv.1
  | inr w =>
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      datum_mono spec s t hst (w i j) (hv.1 i j)

private theorem neumann_mode (spec : PhaseSpectrumParseval.Stmt)
    (tan : PhaseTangentFourier.Stmt) {A : Coeff d m} {n : Point d}
    (hn : ‖n‖ = 1) {v : LiftFunction d m} {g : Fin d → Fin d → Field d m}
    (hv : PhaseSolves A n (.inr g) v) (s : ℤ) (k : PhaseMode d) :
    phaseWeight 1 s k * ‖phaseSlice (traceFlux A n v) k‖ ≤
      2 * phaseP n k * phaseInputNorm (s + 2) (.inr g) := by
  have hf : traceFlux A n v = liftTangentDatum n g := funext hv.2.2.2.2.2.2.2
  rw [hf, (tan n v g hv.2.1 hv.1 k).1]
  calc
    _ ≤ phaseWeight 1 s k * ∑ i, ∑ j, ‖cellSymbol k (tangent n i j) • phaseSlice (g i j) k‖ := by
      exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun i _ => norm_sum_le _ _)) (weight_pos s k).le
    _ ≤ _ := by
      simp only [phaseInputNorm, Finset.mul_sum, norm_smul]
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      have h := datum_mode spec s (s + 2) (by omega) (g i j) (hv.1 i j) k
      calc
        _ ≤ (2 * phaseP n k) * (phaseWeight 1 s k * ‖phaseSlice (g i j) k‖) := by
          calc
            _ = ‖cellSymbol k (tangent n i j)‖ * (phaseWeight 1 s k * ‖phaseSlice (g i j) k‖) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (tangent_symbol_le n hn k i j)
              (mul_nonneg (weight_pos s k).le (norm_nonneg _))
        _ ≤ _ := mul_le_mul_of_nonneg_left h (by unfold phaseP; positivity)

public theorem PhaseTraceModes.of_inputs (solve : PhaseProbeSolve.Stmt)
    (err : PhaseProbeError.Stmt) (energy : PhaseWeightedEnergy.Stmt)
    (face : PhaseFaceEnergy.Stmt) (jet : PhaseFaceJet.Stmt)
    (tan : PhaseTangentFourier.Stmt) (spec : PhaseSpectrumParseval.Stmt) :
    PhaseTraceModes.Stmt := by
  intro d s hd
  obtain ⟨rs, hs⟩ := PhaseSmallMode.of_inputs solve err d s hd
  obtain ⟨r0, h0⟩ := energy d s hd
  obtain ⟨r1, h1⟩ := energy d (s + 1) hd
  obtain ⟨rf, hf⟩ := face d s
  refine ⟨max (max rs r0) (max r1 rf), ?_⟩
  intro m ell M hm hell hM
  obtain ⟨Cs, hCs, hsmall⟩ := hs m ell M hm hell hM
  obtain ⟨E0, hE0, henergy0⟩ := h0 m ell M hm hell hM
  obtain ⟨E1, hE1, henergy1⟩ := h1 m ell M hm hell hM
  obtain ⟨F, hF, hface⟩ := hf m M hM
  let S := F * E1 + E0
  let C := 2 + 4 * F * E1 + Cs * (S + 2)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro A hA he hb n g v hn hv k
  have hbound (r : ℕ) (hr : r ≤ max (max rs r0) (max r1 rf)) :
      CoefficientBound r M A :=
    fun j hj y hy i l a b => hb j (hj.trans hr) y hy i l a b
  have hc : LiftClass n v := by cases g <;> exact hv.2.1
  have hq : LiftEquation A n v := by cases g <;> exact hv.2.2.1
  let I := phaseInputNorm (s + 2) g
  have hI : 0 ≤ I := by cases g <;> unfold I phaseInputNorm phaseNorm <;> positivity
  let f := phaseU n v 0
  let h := phaseSlice (traceFlux A n v)
  let p := phaseP n k
  let w := phaseWeight 1 s k
  let μ := volume.restrict (Ioi (0 : ℝ))
  let D := normLp 2 μ (fun t => phaseNorm s (phaseE n v t))
  let Z := phaseNorm s h + phaseNorm s (fun j => phaseP n j • f j)
  have hw : 0 < w := weight_pos s k
  have hD : D ≤ E0 * I :=
    (henergy0 A hA he (hbound _ (by omega)) n g v hn hv).2.trans
      (mul_le_mul_of_nonneg_left (input_mono spec hv (by omega)) hE0.le)
  have hZ : Z ≤ F * E1 * I := by
    refine (hface A hA (hbound _ (by omega)) n v hn hc hq).trans ?_
    have he1 := (henergy1 A hA he (hbound _ (by omega)) n g v hn hv).2
    rw [show s + 1 + 1 = s + 2 by omega] at he1
    change normLp 2 μ (fun t => phaseNorm (s + 1) (phaseE n v t)) ≤ E1 * I at he1
    exact (mul_le_mul_of_nonneg_left he1 hF.le).trans_eq (by ring)
  have hB : Z + D ≤ S * I := by dsimp [S]; nlinarith
  have hnormq : ‖phaseNormalizedFlux A n v k‖ = ‖h k‖ / p := by
    unfold phaseNormalizedFlux
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (show 0 ≤ phaseP n k from norm_nonneg _))]
    change p⁻¹ * ‖h k‖ = _
    rw [div_eq_mul_inv, mul_comm]
  change w * (‖f k‖ + ‖phaseNormalizedFlux A n v k‖) ≤ C * I
  by_cases hk : k = 0
  · subst k
    have hzero : phaseNormalizedFlux A n v 0 = 0 := by simp [phaseNormalizedFlux, p_zero]
    rw [hzero, norm_zero, add_zero]
    cases g with
    | inl a =>
      have hfa : f = phaseSlice a := by
        dsimp [f]
        rw [phaseU_face]
        congr
        exact funext hv.2.2.2
      rw [hfa]
      have hh := datum_mode spec s (s + 2) (by omega) a hv.1 0
      have hC' : 1 ≤ C := by
        dsimp [C]
        nlinarith [mul_nonneg hF.le hE1.le, mul_nonneg hCs.le (show 0 ≤ S + 2 by positivity)]
      exact hh.trans (by change I ≤ C * I; nlinarith [mul_le_mul_of_nonneg_right hC' hI])
    | inr a =>
      have hz : f = phaseSlice (fun θ => v (θ, 0)) := phaseU_face n v
      rw [hz, zero_mean_mode v hv.2.2.2.2.2.1 hv.2.2.2.2.2.2.1, norm_zero, mul_zero]
      exact mul_nonneg hC.le hI
  have hp : 0 < p := smallMode_p_pos hn hk
  rw [hnormq, mul_add]
  by_cases hps : p ≤ 1 / 4
  · obtain ⟨hdmode, hnmode⟩ := hsmall A hA he (hbound _ (by omega)) n v hn hc hq k hk hps
    have hdmode' : w * (‖h k‖ / p) ≤ Cs * (Z + D + w * ‖f k‖) := by
      apply (le_of_mul_le_mul_right ?_ hp)
      calc
        _ = w * ‖h k‖ := by field_simp
        _ ≤ _ := hdmode.trans_eq (by ring)
    have hnmode' : w * ‖f k‖ ≤ Cs * (Z + D + w * (‖h k‖ / p)) :=
      hnmode.trans_eq (by rw [mul_div_assoc])
    cases g with
    | inl a =>
      have hfa : f = phaseSlice a := by
        dsimp [f]
        rw [phaseU_face]
        congr
        exact funext hv.2.2.2
      have ha : w * ‖f k‖ ≤ I := by
        rw [hfa]
        exact datum_mode spec s (s + 2) (by omega) a hv.1 k
      have hh := hdmode'.trans (mul_le_mul_of_nonneg_left (add_le_add hB ha) hCs.le)
      dsimp [C]
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (4 : ℝ)) hF.le) hE1.le) hI,
        mul_nonneg hCs.le hI]
    | inr a =>
      have ha : w * (‖h k‖ / p) ≤ 2 * I := by
        apply (le_of_mul_le_mul_right ?_ hp)
        calc
          _ = w * ‖h k‖ := by field_simp
          _ ≤ _ := (neumann_mode spec tan hn.1 hv s k).trans_eq (by change 2 * p * I = _; ring)
      have hh := hnmode'.trans (mul_le_mul_of_nonneg_left (add_le_add hB ha) hCs.le)
      dsimp [C]
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (4 : ℝ)) hF.le) hE1.le) hI]
  · have hp4 : 1 ≤ 4 * p := by linarith
    obtain ⟨x, hx, _⟩ := (spec _ (jet A n v hA hc).1).2.2 1 s one_pos
    have hh := mode_le (sq_summable hx) k
    have hpf := mode_le (pf_summable spec n hn.1 v hc s) k
    change w * ‖h k‖ ≤ phaseNorm s h at hh
    change w * ‖p • f k‖ ≤ phaseNorm s (fun j => phaseP n j • f j) at hpf
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp] at hpf
    have hh' : w * (‖h k‖ / p) ≤ 4 * phaseNorm s h := by
      apply (le_of_mul_le_mul_right ?_ hp)
      calc
        _ = w * ‖h k‖ := by field_simp
        _ ≤ phaseNorm s h := hh
        _ ≤ _ := by
          have hnon : 0 ≤ phaseNorm s h := by unfold phaseNorm; positivity
          have hle := mul_le_mul_of_nonneg_right hp4 hnon
          linarith
    have hf' : w * ‖f k‖ ≤ 4 * phaseNorm s (fun j => phaseP n j • f j) := by
      have hle := mul_le_mul_of_nonneg_right hp4 (mul_nonneg hw.le (norm_nonneg (f k)))
      linarith [mul_le_mul_of_nonneg_left hpf (by norm_num : 0 ≤ (4 : ℝ))]
    have hh := add_le_add hf' hh'
    dsimp [C]
    nlinarith [mul_nonneg (mul_nonneg hCs.le (show 0 ≤ S + 2 by positivity)) hI]

end BoundaryLayers
