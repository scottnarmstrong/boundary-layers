/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.NeumannTrace.Family
public import BoundaryLayers.Proofs.Regularity.NeumannTrace.Slope
public import BoundaryLayers.Proofs.Regularity.NeumannTrace.Synthesis
import all BoundaryLayers.Proofs.Regularity.Points.Main
import all BoundaryLayers.Proofs.Regularity.RationalLimit.DirichletTail
import BoundaryLayers.Proofs.Regularity.ConeSum.Coefficients
import BoundaryLayers.Proofs.Regularity.ConeSum.Geometry
import BoundaryLayers.Proofs.Regularity.RationalLayer.Main
import BoundaryLayers.Proofs.Regularity.RationalLimit.Main
import all BoundaryLayers.Proofs.Regularity.Outputs.Diag
import all BoundaryLayers.Proofs.Lift.TailEnergy.TailAux
import BoundaryLayers.Proofs.Regularity.Outputs.Main
import BoundaryLayers.Proofs.Regularity.Series.Main
import BoundaryLayers.Proofs.Regularity.BallLimit.Bound
import BoundaryLayers.Proofs.Regularity.BallLimit.Cauchy
import BoundaryLayers.Proofs.Regularity.Main
import BoundaryLayers.Proofs.Expansion.Decay.Forced

/-! Rapid coefficient bounds for the error in the Neumann trace. -/

open Filter Set Topology

noncomputable section

namespace BoundaryLayers.NeumannTrace

open Ball BallSlope ConeSum

variable {D m : ℕ}

local notation "d" => (D + 1)
local notation "P" => Point d
local notation "G" => PhaseGrad d m
local notation "V" => PhaseSeq d G
local notation "W" => PhaseVec (Fin m)

private theorem radial_remainder {Y Z : P → V} {n : ℝ → P} {ν : P} {A : ℝ} {b : V} (s : ℕ)
    (hν : ‖ν‖ = 1) (hunit : ∀ r, 0 < r → r ≤ 1 / 2 → ‖n r‖ = 1)
    (hZ : ∀ p, ‖p‖ = 1 → PhaseRep 1 s (Y p) (Z p))
    (hrem : ∀ r, 0 < r → r ≤ 1 / 2 → ‖Z (n r) - (Z ν + r • b)‖ ≤ A * r ^ 2)
    (j : PhaseMode d) (z : G) (hzero : Y ν j = 0)
    (hlim : Tendsto (fun r : ℝ => r⁻¹ • Y (n r) j) (𝓝[>] 0) (𝓝 z)) :
    ∀ r, 0 < r → r ≤ 1 / 2 →
      ‖Y (n r) j - r • z‖ ≤ A * r ^ 2 * (phaseWeight 1 (s : ℤ) j)⁻¹ := by
  let w := phaseWeight 1 (s : ℤ) j
  have hw : 0 < w := RegOutputsAux.weight_pos _ _
  have hZ₀ : Z ν j = 0 := by rw [hZ ν hν j, hzero, smul_zero]
  have h (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1 / 2) :
      ‖w • Y (n r) j - r • b j‖ ≤ A * r ^ 2 := by
    have h := (lp.norm_apply_le_norm two_ne_zero (Z (n r) - (Z ν + r • b)) j).trans (hrem r hr hr')
    simpa only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
      hZ _ (hunit r hr hr') j, hZ₀, zero_add] using h
  have hb : Tendsto (fun r : ℝ => w • (r⁻¹ • Y (n r) j)) (𝓝[>] 0) (𝓝 (b j)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hn : Tendsto (fun r : ℝ => A * r) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using h0.const_mul A
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hn
    have hs : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 / 2 := nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num))
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hs] with r hr hr'
    have hr₀ : 0 < r := hr
    have he : w • (r⁻¹ • Y (n r) j) - b j = r⁻¹ • (w • Y (n r) j - r • b j) := by
      rw [smul_sub, inv_smul_smul₀ hr₀.ne', smul_comm w r⁻¹]
    rw [he, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₀.le)]
    exact (mul_le_mul_of_nonneg_left (h r hr₀ hr'.le) (inv_nonneg.mpr hr₀.le)).trans_eq (by field_simp)
  have hEq := tendsto_nhds_unique hb (hlim.const_smul w)
  intro r hr hr'
  have hh := h r hr hr'
  rw [hEq, smul_comm r w, ← smul_sub, norm_smul, Real.norm_of_nonneg hw.le] at hh
  rw [← div_eq_mul_inv, le_div_iff₀ hw, mul_comm]
  exact hh

private theorem one_weight_loss (j : PhaseMode d) (s : ℕ) :
    ‖phaseFreq j‖ * (phaseWeight 1 ((s + 1 : ℕ) : ℤ) j)⁻¹ ≤
      2 * Real.pi * (phaseWeight 1 (s : ℤ) j)⁻¹ := by
  let p := 1 + ‖lattice j‖
  have hp : 0 < p := by dsimp [p]; positivity
  have h : ‖lattice j‖ * p⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one₀ hp]
    exact le_add_of_nonneg_left zero_le_one
  rw [phaseFreq_norm]
  simp only [phaseWeight, one_mul, zpow_natCast]
  change (2 * Real.pi * ‖lattice j‖) * (p ^ (s + 1))⁻¹ ≤ 2 * Real.pi * (p ^ s)⁻¹
  rw [pow_succ, mul_inv]
  calc
    _ = (2 * Real.pi * (p ^ s)⁻¹) * (‖lattice j‖ * p⁻¹) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) h

private theorem output_mode_error
    {A : Coeff d m} {H : Tensor d m} {ellH : ℝ} (heH : Elliptic ellH (fun _ : P => H))
    (hD : 1 ≤ D) {e : PhaseMode d → Point D →ₗᵢ[ℝ] P} (he' : IsFrame e)
    {g : Fin d → Fin d → Field d m} {k : PhaseMode d} (hk : PrimitiveVector k)
    {J : P → Vec (Fin d × Fin m)} (hJ : PlaneFunction (direction k) J)
    {v₀ : LiftFunction d m} (hv₀ : NeumannLift A (direction k) (liftTangentDatum (direction k) g) v₀)
    {T K₀ : TangentIndex d → P → V} {C : TangentIndex d → ℕ → ℕ → ℕ → ℝ}
    {B' : TangentIndex d → PhaseMode d → ℝ × Point D → V}
    (hT : ∀ a, SphereSeries (C a) e (K₀ a) (B' a) (T a))
    {Y : P → V} {C' Kx Bx} (hY : SphereSeries C' e Kx Bx Y)
    (hYform : ∀ n : P, ‖n‖ = 1 → Y n = ∑ a, tangentCoeff a (direction k) • T a n)
    (hzero : ∀ {n : P}, ‖n‖ = 1 → ∀ {j}, project n (phaseFreq j) = 0 → ∀ a, T a n j = 0)
    (hU₀ : ∀ j, (∑ a, tangentCoeff a (direction k) • T a (direction k) : V) j =
      gradientMode (direction k) j (phaseSlice (fun y => v₀ (y, 0)) j))
    (hGood : ∀ n, Diophantine n → ∀ v, NeumannLift A n (liftTangentDatum n g) v → ∀ j,
      (∑ a, tangentCoeff a n • T a n : V) j = gradientMode n j (phaseSlice (fun y => v (y, 0)) j))
    (hSlope : ∀ ω, ‖ω‖ = 1 → inner ℝ (direction k) ω = 0 → ∀ c : ℤ, c ≠ 0 →
      Tendsto (fun r : ℝ => r⁻¹ • Y (nearPoint (direction k) ω r) (c • k))
        (𝓝[>] 0) (𝓝 (-Complex.I • phaseNormal (‖phaseFreq (c • k)‖ • slowFreq c ω)
          (phaseSlice (fun y => v₀ (y, 0)) (c • k) + traceMode H k J ω c)))) (s : ℕ) :
    ∃ C ≥ 0, ∀ ω r v, ‖ω‖ = 1 → inner ℝ (direction k) ω = 0 → 0 < r → r ≤ 1 / 2 →
      Diophantine (nearPoint (direction k) ω r) →
      NeumannLift A (nearPoint (direction k) ω r) (liftTangentDatum (nearPoint (direction k) ω r) g) v →
      ∀ j, ‖phaseSlice (fun y => v (y,0)) j - phaseSlice (fun y => v₀ (y,0)) j -
          extendSlow k (traceMode H k J ω) j‖ ≤ C * r * ((1 + ‖lattice j‖) ^ s)⁻¹ := by
  let ν := direction k
  have hν : ‖ν‖ = 1 := direction_unit hk.1
  let U (n : P) : V := ∑ a, tangentCoeff a n • T a n
  have hUzero {p : P} (hp : ‖p‖ = 1) {j : PhaseMode d} (hj : project p (phaseFreq j) = 0) :
      U p j = 0 := by
    simp only [U, lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply, hzero hp hj, smul_zero, Finset.sum_const_zero]
  let f₀ := fun y => v₀ (y,0)
  have hf₀ : TorusSmooth f₀ := TailAux.sliceSmooth hv₀.1.1 hv₀.1.2.1 le_rfl
  obtain ⟨K, hK, hLip⟩ := family_good_lip he' hD hT s
  obtain ⟨K', hK', hLip'⟩ := family_good_lip he' hD hT (s + 1)
  obtain ⟨M', hM', hvar⟩ := family_slow_variation he' hD hT hν s
  obtain ⟨_, Z, β, hZ, _, hrem⟩ := array_expansion hY hD he' s
  obtain ⟨A, hrem⟩ := hrem k hk
  obtain ⟨B₀, hB₀, hbase⟩ := RationalLimit.mode_rapid f₀ hf₀ s
  obtain ⟨B₁, hB₁, htrace⟩ := traceMode_rapid heH hk hJ s
  let γ := 2 * Real.pi / ‖lattice k‖
  have hγ : 0 < γ := div_pos Real.two_pi_pos (zero_lt_one.trans_le (lattice_norm_ge hk.1))
  let Cfast := (2 * K + 8 * K') / γ
  let Cslow := (max A 0 + 4 * M') / (2 * Real.pi) + 2 * (B₀ + B₁)
  refine ⟨max Cfast Cslow, le_trans (by positivity : 0 ≤ Cfast) (le_max_left _ _), ?_⟩
  intro ω r v hω hνω hr hr' hDio hv j
  let n := nearPoint ν ω r
  let w := (phaseWeight 1 (s : ℤ) j)⁻¹
  change ‖phaseSlice (fun y => v (y,0)) j - phaseSlice f₀ j - extendSlow k (traceMode H k J ω) j‖ ≤ _
  have hw : 0 ≤ w := inv_nonneg.mpr (RegOutputsAux.weight_pos _ _).le
  suffices h : ‖phaseSlice (fun y => v (y,0)) j - phaseSlice f₀ j - extendSlow k (traceMode H k J ω) j‖ ≤
      max Cfast Cslow * r * w by
    simpa only [w, phaseWeight, one_mul, zpow_natCast] using h
  have hdist : ‖n - ν‖ ≤ 2 * r := nearPoint_distance hν hω hr.le (by linarith)
  have hDio' : Diophantine n := hDio
  have hy := hGood n hDio' v hv j
  have hLip0 := hLip n ν hDio' hν j
  let hf := phaseSlice (fun y => v (y,0)) j
  let b₀ := phaseSlice f₀ j
  rcases eq_or_ne j 0 with rfl | hj
  · rw [slice_zero hv.2.2.2.2.1 hv.2.2.2.2.2.1,
      slice_zero hv₀.2.2.2.2.1 hv₀.2.2.2.2.2.1,
      show extendSlow k (traceMode H k J ω) 0 = 0 by
        simpa only [zero_smul, traceMode_zero] using extendSlow_at hk.1 (traceMode H k J ω) 0]
    simp only [sub_zero, norm_zero]
    positivity
  by_cases hfree : project ν (phaseFreq j) = 0
  · obtain ⟨c, rfl⟩ := (projection_zero_iff hk).1 hfree
    let j : PhaseMode d := c • k
    have hc₀ : c ≠ 0 := by rintro rfl; exact hj (zero_smul ℤ k)
    let b := b₀ + extendSlow k (traceMode H k J ω) j
    have hb : ‖b‖ ≤ (B₀ + B₁) * w := by
      have h := add_le_add (hbase j) (htrace ω hω hνω j)
      refine (norm_add_le _ _).trans ?_
      simpa only [← add_mul, w, phaseWeight, zpow_natCast, one_mul, BallLimit.wt] using h
    let z := -Complex.I • phaseNormal (‖phaseFreq j‖ • slowFreq c ω) b
    have hlimit : Tendsto (fun r : ℝ => r⁻¹ • Y (nearPoint ν ω r) j) (𝓝[>] 0) (𝓝 z) := by
      simpa only [z, b, b₀, j, extendSlow_at hk.1] using hSlope ω hω hνω c hc₀
    let θ := (e k).toContinuousLinearMap.adjoint ω
    have hcap (r : ℝ) (hr : 0 ≤ r) : capPoint ν (e k) (r • θ) = nearPoint ν ω r := (PointExpansion.nearPoint_eq_capPoint (e k) hν (he' k) hω hνω hr).2
    have hθ : ‖θ‖ = 1 := (PointExpansion.nearPoint_eq_capPoint (e k) hν (he' k) hω hνω (r := 0) le_rfl).1
    have hrem' (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1 / 2) :
        ‖Z (nearPoint ν ω r) - (Z ν + r • β k θ)‖ ≤ max A 0 * r ^ 2 := by
      rw [← hcap r hr.le]
      exact (hrem θ r hθ hr hr').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    have hy0 : Y ν j = 0 := by rw [hYform ν hν]; exact hUzero hν hfree
    have hmain := radial_remainder s hν (fun r hr hr' => nearPoint_unit hν hω hνω
      (by rw [abs_of_pos hr]; linarith)) hZ hrem' j z hy0 hlimit r hr hr'
    have hV := hvar n hDio' j (fun a => hzero hν hfree a)
    change ‖U n j - (∑ a, tangentCoeff a ν • T a n : V) j‖ ≤ _ at hV
    rw [← hYform n hDio'.1] at hV
    have hslope : ‖gradientMode n j hf - r • z‖ ≤ ((max A 0 + 4 * M') * w) * r ^ 2 := by
      rw [← hy, ← show U n j - Y n j + (Y n j - r • z) = U n j - r • z by abel]
      refine (norm_add_le _ _).trans ((add_le_add hV hmain).trans ?_)
      have h := pow_le_pow_left₀ (norm_nonneg _) hdist 2
      calc
        _ ≤ M' * (2 * r) ^ 2 * w + max A 0 * r ^ 2 * w := by gcongr
        _ = _ := by ring
    have hDiv := slow_sub_bound hk.1 hω hνω hc₀ hr hr'
      (a := hf) (b := b) (B := (max A 0 + 4 * M') * w) hslope
    rw [sub_sub]
    change ‖hf - b‖ ≤ _
    refine hDiv.trans ?_
    have hden := phaseFreq_lower hj
    have h_div : ((max A 0 + 4 * M') * w) / ‖phaseFreq j‖ ≤
        (max A 0 + 4 * M') / (2 * Real.pi) * w := by
      rw [show (max A 0 + 4 * M') * w / ‖phaseFreq j‖ = ((max A 0 + 4 * M') / ‖phaseFreq j‖) * w by ring]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) Real.two_pi_pos hden) hw
    calc
      _ ≤ ((max A 0 + 4 * M') / (2 * Real.pi) * w + 2 * ((B₀ + B₁) * w)) * r := by gcongr
      _ = Cslow * r * w := by dsimp [Cslow]; ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · have hN := hLip' n
    have hfBound : ‖hf‖ ≤ (K' * (phaseWeight 1 ((s + 1 : ℕ) : ℤ) j)⁻¹) / Real.pi :=
      traceBound_of_lipschitz hDio' hj (fun p => U p j) hf (K' * (phaseWeight 1 ((s + 1 : ℕ) : ℤ) j)⁻¹) hy
        (fun p hp hjp => hUzero hp hjp)
        (fun p hp => (hN p hDio' hp j).trans_eq (mul_right_comm _ _ _))
        (mul_nonneg hK' (inv_nonneg.mpr (RegOutputsAux.weight_pos _ _).le))
    have hfreq : ‖phaseFreq j‖ * ‖hf‖ ≤ 2 * K' * w := by
      refine (mul_le_mul_of_nonneg_left hfBound (norm_nonneg _)).trans ?_
      calc
        _ = (K' / Real.pi) * (‖phaseFreq j‖ * (phaseWeight 1 ((s + 1 : ℕ) : ℤ) j)⁻¹) := by ring
        _ ≤ (K' / Real.pi) * (2 * Real.pi * w) :=
          mul_le_mul_of_nonneg_left (one_weight_loss j s) (by positivity)
        _ = _ := by field_simp
    have hYdiff : ‖gradientMode n j hf - gradientMode ν j b₀‖ ≤ (2 * K * w) * r := by
      rw [← hy, ← hU₀ j]
      exact hLip0.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdist hK) hw).trans_eq
        (by ring))
    have h := fast_sub_bound hDio'.1 hν hγ (RationalLimit.phase_gap hk.1 hfree)
      hdist hfreq hYdiff
    have hz : extendSlow k (traceMode H k J ω) j = 0 := by
      rw [extendSlow, dite_eq_right (fun hj => hfree ((projection_zero_iff hk).2 hj))]
    rw [hz, sub_zero]
    refine h.trans ?_
    calc
      _ = Cfast * r * w := by dsimp [Cfast]; ring
      _ ≤ _ := by gcongr; exact le_max_left _ _

public theorem output_modes
    {A : Coeff d m} {ell : ℝ} {χ χstar : Corrector d m} {H : Tensor d m}
    (hD : 1 ≤ D) (he : Elliptic ell A) (hA : SmoothCoefficients A) (hcell : HasCells A χ χstar H)
    {g : Fin d → Fin d → Field d m} (hg : ∀ i j, TorusSmooth (g i j))
    {k : PhaseMode d} (hk : PrimitiveVector k) :
    ∃ J v₀, LayerCurrent A (direction k) g J ∧ NeumannLift A (direction k) (liftTangentDatum (direction k) g) v₀ ∧
    ∀ N : ℕ, ∃ C ≥ 0, ∀ ω r v, ‖ω‖ = 1 → inner ℝ (direction k) ω = 0 → 0 < r → r ≤ 1 / 2 →
      Diophantine (nearPoint (direction k) ω r) →
      NeumannLift A (nearPoint (direction k) ω r) (liftTangentDatum (nearPoint (direction k) ω r) g) v →
      ∀ j, ‖phaseSlice (fun y => v (y,0)) j - phaseSlice (fun y => v₀ (y,0)) j -
          extendSlow k (traceMode H k J ω) j‖ ≤ C * r * ((1 + ‖lattice j‖) ^ N)⁻¹ := by
  classical
  let ν := direction k
  have hν : ‖ν‖ = 1 := direction_unit hk.1
  have hd : 2 ≤ d := by omega
  obtain ⟨J, hJ, _⟩ := ((RegRationalLayer.of_inputs RegRationalLimit.proof) D m ell A k hD he hA hk).2 g hg
  obtain ⟨v₀, hv₀, _, _⟩ := hJ.2
  obtain ⟨e, _, he', _⟩ := frames D
  obtain ⟨M, L, hacc, hL⟩ := coefficientOperator hA he
  have hell : 0 < ell / 2 := by have := he.1; positivity
  obtain ⟨z, hz, hzs, hX⟩ := tangentInputs hg
  let X (n : P) := ∑ a, tangentCoeff a n • z a
  let x := X ν
  have hx (j : PhaseMode d) : x j = tangentArray ν g j := hz ν j
  have hxs (s : ℕ) : ModeSobolev s x := hX ν s
  choose B _ hB using Decay.exists_coefficientBound hA
  let Q : ℕ → ℝ := fun s => max (B s) (max (phaseNorm s x) (∑ a, phaseNorm s (z a)))
  have hQ (s : ℕ) : CoefficientBound s (Q s) A := fun j hj y hy i l α β =>
    (hB s j hj y hy i l α β).trans (le_max_left _ _)
  obtain ⟨C', hout⟩ := (RegOutputs.of_inputs RegBallPole.proof RegBallCauchy.proof
    RegBallBound.proof RegSeries.proof) D m ell Q hD he.1
  have hOut (a : TangentIndex d) :
      ∃ K₀ B T, SphereSeries C' e K₀ B T ∧
        ∀ n, ‖n‖ = 1 → Tendsto (fun R : ℕ => ballGradient L R n (z a)) atTop (𝓝 (T n)) := by
    apply (hout A L e hA he hQ hL he').2
    intro s
    refine ⟨hzs a s, ?_⟩
    have hs : phaseNorm s (z a) ≤ ∑ j, phaseNorm s (z j) :=
      Finset.single_le_sum (f := fun j => phaseNorm s (z j)) (fun _ _ => by unfold phaseNorm; positivity)
        (Finset.mem_univ a)
    exact hs.trans ((le_max_right _ _).trans (le_max_right _ _))
  choose K₀ B' T hT hTlim using hOut
  obtain ⟨Kx, Bx, Y, hY, hYlim⟩ := (hout A L e hA he hQ hL he').2 x
    (fun s => ⟨hxs s, (le_max_left _ _).trans (le_max_right _ _)⟩)
  let U (n : P) := ∑ a, tangentCoeff a n • T a n
  have hUlim (n : P) (hn : ‖n‖ = 1) : Tendsto (fun R => ballGradient L R n (X n)) atTop (𝓝 (U n)) := by
    simpa [U, X, map_sum, ContinuousLinearMap.map_smul_of_tower] using
      (tendsto_finsetSum Finset.univ fun a _ => (tendsto_const_nhds (x := tangentCoeff a n)).smul (hTlim a n hn))
  have hYform (n : P) (hn : ‖n‖ = 1) : Y n = ∑ a, tangentCoeff a ν • T a n := by
    refine tendsto_nhds_unique (hYlim n hn) ?_
    simpa [x, X, map_sum, ContinuousLinearMap.map_smul_of_tower] using
      (tendsto_finsetSum Finset.univ fun a _ => (tendsto_const_nhds (x := tangentCoeff a ν)).smul (hTlim a n hn))
  have hzero {p : P} (hp : ‖p‖ = 1) {j : PhaseMode d} (hj : project p (phaseFreq j) = 0)
      (a : TangentIndex d) : T a p j = 0 := by
    let E := lp.evalCLM ℂ (fun _ : PhaseMode d => G) 2 j
    have h := (E.continuous.tendsto _).comp (hTlim a p hp)
    have h0 (R : ℕ) : ballGradient L R p (z a) j = 0 := by
      rw [ballGradient_mode, hj, BallLimit.phaseNormal_zero_left, smul_zero]
    change Tendsto (fun R => ballGradient L R p (z a) j) atTop (𝓝 (T a p j)) at h
    simp only [h0] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  let f₀ := fun y => v₀ (y,0)
  have hU₀ (j : PhaseMode d) : U ν j = gradientMode ν j (phaseSlice f₀ j) := by
    let E := lp.evalCLM ℂ (fun _ : PhaseMode d => G) 2 j
    exact tendsto_nhds_unique ((E.continuous.tendsto _).comp (hUlim ν hν))
      (rational_output_mode L hell hacc hA hL hν hg hv₀ x hx j)
  have hGood (n : P) (hn : Diophantine n) (v : LiftFunction d m)
      (hv : NeumannLift A n (liftTangentDatum n g) v) (j : PhaseMode d) :
      U n j = gradientMode n j (phaseSlice (fun y => v (y,0)) j) := by
    let E := lp.evalCLM ℂ (fun _ : PhaseMode d => G) 2 j
    exact tendsto_nhds_unique ((E.continuous.tendsto _).comp (hUlim n hn.1))
      (good_output_mode L hd he hA hL hn hg hv (X n) (hz n) j)
  obtain ⟨_, _, heH, _⟩ := hcell.2.2.2.2.2.2.2.2
  exact ⟨J, v₀, hJ, hv₀, output_mode_error heH hD he' hk hJ.1 hv₀ hT hY hYform hzero hU₀ hGood
    (output_slow_slope hD hA he hell hacc hL hcell he' hk hg hJ hv₀ x hx hxs hYlim)⟩

end BoundaryLayers.NeumannTrace
