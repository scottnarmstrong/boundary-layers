/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.TailAnalytic.Uniform
import all BoundaryLayers.Proofs.Regularity.BallLimit.Bound
import all BoundaryLayers.Proofs.Regularity.BallExact.Arrays
import all BoundaryLayers.Proofs.Regularity.BallExact.Finite
import all BoundaryLayers.Proofs.Regularity.Graphs.Energy
import BoundaryLayers.Proofs.Regularity.RationalLimit.Geometry

/-! Weighted finite-mode output bounds. -/

open MeasureTheory Set Filter ContinuousLinearMap NormedSpace
open scoped Topology

noncomputable section

namespace BoundaryLayers.TailAnalytic

open BallLimit RationalLimit BallExact

variable {d m : ℕ}

local notation "Op" => PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)

private theorem weighted_compression (L Ls : Op) (T : Finset (PhaseMode d))
    (c : PhaseMode d → ℝ)
    (h : ∀ j k x, Ls (lp.single 2 j x) k = (c k / c j) • L (lp.single 2 j x) k)
    (hc : ∀ j, 0 < c j) (y : ModeArray T (PhaseGrad d m)) (k : PhaseMode d) :
    Ls (arrayExtend T _ (WithLp.toLp 2 fun j => c j.1 • y j)) k =
      c k • L (arrayExtend T _ y) k := by
  rw [extend_sum, extend_sum, map_sum, map_sum, lp.coeFn_sum, lp.coeFn_sum,
    Finset.sum_apply, Finset.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h]
  change _ • L (lp.single 2 j.1 (c j.1 • y j)) k = _
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) (c j.1) (y j), lp.single_smul, map_smul, lp.coeFn_smul,
    Pi.smul_apply, ← RCLike.real_smul_eq_coe_smul (K := ℂ) (c j.1), smul_smul, div_mul_cancel₀ _ (hc j.1).ne']

private theorem weighted_state {n : Point d} (hn : ‖n‖ = 1) {R : ℕ} (L Ls : Op)
    {ell : ℝ} (he : 0 < ell) (hL : ∀ x, ell * ‖x‖ ^ 2 ≤ (inner ℂ x (L x)).re)
    (c : PhaseMode d → ℝ) (hc : ∀ j, 0 < c j)
    (h : ∀ j k x, Ls (lp.single 2 j x) k = (c k / c j) • L (lp.single 2 j x) k)
    (u : ModeArray (activeModes R n) (PhaseVec (Fin m))) :
    let T := modeBall d R
    let o := finiteOps L R n
    let X := forwardGraph o.generator
    let z := fun t : ℝ => exp ((t : ℂ) • o.generator) (u, X u)
    let v := fun k t => c k • arrayExtend (activeModes R n) _ (z t).1 k
    let h := fun k t => c k • arrayExtend (activeModes R n) _ (z t).2 k
    let w := fun k t => c k • arrayExtend T _ (o.slope (z t)) k
    let e := fun k t => c k • arrayExtend T _ (o.gradient (z t)) k
    let q := fun k t => c k • arrayExtend T _ (o.flux (z t)) k
    Modal n T v h w e q ∧
      (∀ t, ∀ k ∈ T, q k t = Ls (arrayExtend T _ (WithLp.toLp 2 fun j : T => e j.1 t)) k) ∧
      (∀ k ∈ T, Continuous (w k)) := by
  intro T o X z v η w e q
  refine ⟨?_, ?_, ?_⟩
  · have hm := (state_modal L R n he hL hn u).weight c
    simpa only [v, η, w, e, q, z, X, o, T, finiteOps] using hm
  · intro t k hk
    have hh := weighted_compression L Ls T c h hc (o.gradient (z t)) k
    have hx : (WithLp.toLp 2 fun j : T => e j.1 t) =
        (WithLp.toLp 2 fun j : T => c j.1 • o.gradient (z t) j) :=
      PiLp.ext fun j => congrArg (c j.1 • ·) (extend_at _ j)
    rw [hx, hh]
    exact congrArg (c k • ·)
      ((extend_of_mem _ _ hk).trans (coeffB_apply L T (o.gradient (z t)) ⟨k, hk⟩))
  · intro k hk
    rw [show w k = fun t => c k • o.slope (z t) ⟨k, hk⟩ by
      funext t; exact congrArg (c k • ·) (extend_of_mem _ _ hk)]
    exact ((PiLp.continuous_apply 2 _ ⟨k, hk⟩).comp (o.slope.continuous.comp
      (continuous_iff_continuousAt.mpr fun t =>
          (Graphs.derivFlow o.generator t (u, X u)).continuousAt))).const_smul (c k)

private theorem weighted_input_energy {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {σ : ℕ} {eps : ℝ} (heps : 0 < eps) (heps₁ : eps ≤ 1)
    {n : Point d} (hn : ‖n‖ = 1) (T : Finset (PhaseMode d))
    (x X : PhaseSeq d V) (hx : ∀ j, X j = phaseWeight 1 (σ + 1 : ℕ) j • x j) :
    ∑ j ∈ T, ‖freq n j‖ * ‖phaseWeight eps σ j • x j‖ ^ 2 ≤
      (2 * Real.pi) * ‖X‖ ^ 2 := by
  have hw (j : PhaseMode d) : phaseWeight eps σ j ≤ wt j ^ σ := by
    rw [phaseWeight, zpow_natCast]
    apply pow_le_pow_left₀ (by positivity)
    dsimp only [wt]
    nlinarith only [mul_le_mul_of_nonneg_right heps₁ (norm_nonneg (lattice j))]
  have hb (j : PhaseMode d) :
      ‖freq n j‖ * ‖phaseWeight eps σ j • x j‖ ^ 2 ≤ (2 * Real.pi) * ‖X j‖ ^ 2 := by
    have hwgt : 0 ≤ phaseWeight eps σ j := by unfold phaseWeight; positivity
    have hwt : 0 ≤ wt j ^ (σ + 1) := pow_nonneg (wt_pos _).le _
    rw [hx, phaseWeight_one, norm_smul, norm_smul, Real.norm_of_nonneg hwgt,
      Real.norm_of_nonneg hwt]
    refine (mul_le_mul (freq_le n hn j)
      (pow_le_pow_left₀ (mul_nonneg hwgt (norm_nonneg _)) (mul_le_mul_of_nonneg_right (hw j) (norm_nonneg _)) 2)
      (by positivity) (by positivity)).trans ?_
    calc
      _ ≤ (2 * Real.pi * wt j ^ 2) * (wt j ^ σ * ‖x j‖) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact mul_le_mul_of_nonneg_left (le_self_pow₀ (wt_one_le j) (by decide)) (by positivity)
      _ = _ := by rw [pow_succ' (wt j) σ]; ring
  calc
    _ ≤ ∑ j ∈ T, (2 * Real.pi) * ‖X j‖ ^ 2 := Finset.sum_le_sum fun j _ => hb j
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      gcongr
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) X T

private theorem weighted_boundary_value {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {σ : ℕ} {eps : ℝ} (heps : 0 < eps) (heps₁ : eps ≤ 1)
    (x X : PhaseSeq d V) (hx : ∀ j, X j = phaseWeight 1 (σ + 1 : ℕ) j • x j) (j : PhaseMode d) :
    ‖phaseWeight eps σ j • x j‖ ≤ ‖X‖ := by
  refine le_trans ?_ (lp.norm_apply_le_norm (by norm_num) X j)
  have h : phaseWeight eps σ j ≤ phaseWeight 1 (σ + 1 : ℕ) j := by
    rw [phaseWeight, phaseWeight_one, zpow_natCast]
    refine (pow_le_pow_left₀ (by positivity) ?_ _).trans (pow_le_pow_right₀ (wt_one_le j) (by omega))
    dsimp only [wt]
    nlinarith only [mul_le_mul_of_nonneg_right heps₁ (norm_nonneg (lattice j))]
  rw [hx, norm_smul, norm_smul, Real.norm_of_nonneg (by unfold phaseWeight; positivity),
    Real.norm_of_nonneg (by unfold phaseWeight; positivity)]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

private def potentialEnergy (n : Point d) (R : ℕ) (c : PhaseMode d → ℝ)
    (u : ModeArray (activeModes R n) (PhaseVec (Fin m))) : ℝ :=
  ∑ k ∈ modeBall d R, ‖freq n k‖ * ‖c k • arrayExtend (activeModes R n) _ u k‖ ^ 2

private def conormalEnergy (n : Point d) (R : ℕ) (c : PhaseMode d → ℝ)
    (u : ModeArray (activeModes R n) (PhaseVec (Fin m))) : ℝ :=
  ∑ k ∈ modeBall d R, ‖c k • arrayExtend (activeModes R n) _ u k‖ ^ 2 / ‖freq n k‖

private def rotatedIntegral {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (a : ℝ) (f : ℝ → V) : V :=
  ∫ t in Ioi (0 : ℝ), Complex.exp (-(Complex.I * ((a * t : ℝ) : ℂ))) • f t

private theorem rotatedIntegral_smul {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (a c : ℝ) (f : ℝ → V) :
    c • rotatedIntegral a f = rotatedIntegral a (fun t => c • f t) := by
  unfold rotatedIntegral
  rw [← integral_smul]
  congr 1
  funext t
  exact smul_comm c _ _

private theorem evolution_bounds {n : Point d} (hn : ‖n‖ = 1) {γ ell M : ℝ}
    (hγ : 0 < γ) (hell : 0 < ell) (hM : 0 ≤ M) :
    ∃ C ≥ 0, ∀ (L Ls : Op) (R : ℕ) (c : PhaseMode d → ℝ), (∀ j, 0 < c j) →
      (∀ u, ell * ‖u‖ ^ 2 ≤ (inner ℂ u (L u)).re) → PhaseAccretive ell M Ls →
      (∀ j ∈ modeBall d R, freq n j ≠ 0 → γ ≤ ‖freq n j‖) →
      (∀ j k x, Ls (lp.single 2 j x) k = (c k / c j) • L (lp.single 2 j x) k) →
      ∀ (u : ModeArray (activeModes R n) (PhaseVec (Fin m))),
      let o := finiteOps L R n
      let h₀ := forwardGraph o.generator u
      let A := potentialEnergy n R c u
      let H := conormalEnergy n R c h₀
      let z := fun t : ℝ => exp ((t : ℂ) • o.generator) (u, h₀)
      H ≤ (4 * M ^ 4 / ell ^ 2) * A ∧ A ≤ (1 / ell ^ 2) * H ∧
      ∀ j ∈ modeBall d R,
        ‖c j • rotatedIntegral (phaseA n j) (fun t => arrayExtend (modeBall d R) _ (o.slope (z t)) j)‖ ≤
          C * Real.sqrt (A + H) ∧
        ‖c j • rotatedIntegral (phaseA n j) (fun t => arrayExtend (modeBall d R) _ (o.flux (z t)) j)‖ ≤
          C * Real.sqrt (A + H) := by
  obtain ⟨C, hC, hbound⟩ := uniform_rotated_integrals (d := d) (m := m) hn hγ hell hM
  refine ⟨C, hC, ?_⟩
  intro L Ls R c hc hL hLs hgap hw u o h₀ A H z
  let T := modeBall d R
  let S := activeModes R n
  let v := fun k t => c k • arrayExtend S _ (z t).1 k
  let h := fun k t => c k • arrayExtend S _ (z t).2 k
  let w := fun k t => c k • arrayExtend T _ (o.slope (z t)) k
  let e := fun k t => c k • arrayExtend T _ (o.gradient (z t)) k
  let q := fun k t => c k • arrayExtend T _ (o.flux (z t)) k
  have hs := weighted_state (R := R) hn L Ls hell hL c hc hw u
  obtain ⟨hm, hr, hwc⟩ := hs
  have hrep (t : ℝ) (k : T) :
      q k.1 t = coeffB Ls T (WithLp.toLp 2 fun j : T => e j.1 t) k := by
    rw [coeffB_apply]
    simpa only [q, e, T, o, z, h₀, finiteOps] using hr t k.1 k.2
  have hm' : Modal n T v h w e q := by
    simpa only [T, S, z, o, h₀, v, h, w, e, q, finiteOps] using hm
  have htwo := two_sided hn hm' (coeffB Ls T) hell (coeffB_accretive hLs.2 T) (coeffB_norm hLs.1 T) hrep
  have hz : z 0 = (u, h₀) := by simp [z]
  have hv (k : PhaseMode d) : v k 0 = c k • arrayExtend S _ u k := by dsimp only [v]; rw [hz]
  have hh (k : PhaseMode d) : h k 0 = c k • arrayExtend S _ h₀ k := by dsimp only [h]; rw [hz]
  have htwo' : H ≤ (4 * M ^ 4 / ell ^ 2) * A ∧ A ≤ (1 / ell ^ 2) * H := by
    have ht₁ : (∑ k ∈ T, ‖h k 0‖ ^ 2 / ‖freq n k‖) ≤ (4 * M ^ 4 / ell ^ 2) *
        ∑ k ∈ T, ‖freq n k‖ * ‖v k 0‖ ^ 2 := htwo.1
    have ht₂ : (∑ k ∈ T, ‖freq n k‖ * ‖v k 0‖ ^ 2) ≤ (1 / ell ^ 2) *
        ∑ k ∈ T, ‖h k 0‖ ^ 2 / ‖freq n k‖ := htwo.2.1
    exact ⟨by simpa only [hv, hh, A, H, potentialEnergy, conormalEnergy] using ht₁,
      by simpa only [hv, hh, A, H, potentialEnergy, conormalEnergy] using ht₂⟩
  refine ⟨htwo'.1, htwo'.2, fun j hj => ?_⟩
  have hr' (t : ℝ) (k : PhaseMode d) (hk : k ∈ T) :
      q k t = Ls (arrayExtend T _ (WithLp.toLp 2 fun j : T => e j.1 t)) k :=
    (hrep t ⟨k, hk⟩).trans (coeffB_apply Ls T _ ⟨k, hk⟩)
  have hwc' (k : PhaseMode d) (hk : k ∈ T) : Continuous (w k) := by
    simpa only [T, S, z, o, h₀, w, finiteOps] using hwc k hk
  have hb := hbound Ls T hLs hgap v h w e q hm' hr' hwc' j hj
  have hsum : (∑ k ∈ T, (‖freq n k‖ * ‖v k 0‖ ^ 2 + ‖h k 0‖ ^ 2 / ‖freq n k‖)) = A + H := by
    simp only [Finset.sum_add_distrib, hv, hh, A, H, potentialEnergy, conormalEnergy]
    rfl
  rw [rotatedIntegral_smul, rotatedIntegral_smul]
  change ‖rotatedIntegral (phaseA n j) (w j)‖ ≤ _ ∧ ‖rotatedIntegral (phaseA n j) (q j)‖ ≤ _
  change ‖rotatedIntegral (phaseA n j) (w j)‖ ≤ C * Real.sqrt
    (∑ k ∈ T, (‖freq n k‖ * ‖v k 0‖ ^ 2 + ‖h k 0‖ ^ 2 / ‖freq n k‖)) ∧ _ at hb
  simpa only [hsum, rotatedIntegral] using hb

private theorem dirichlet_energy {σ : ℕ} {eps : ℝ} (heps : 0 < eps) (heps₁ : eps ≤ 1)
    {n : Point d} (hn : ‖n‖ = 1) (R : ℕ)
    (x X : PhaseSeq d (PhaseVec (Fin m))) (hx : ∀ j, X j = phaseWeight 1 (σ + 1 : ℕ) j • x j) :
    potentialEnergy n R (phaseWeight eps σ) (arrayRestrict _ _ x) ≤ 2 * Real.pi * ‖X‖ ^ 2 := by
  unfold potentialEnergy
  refine (Finset.sum_le_sum fun k _ => ?_).trans (weighted_input_energy heps heps₁ hn _ x X hx)
  by_cases hs : k ∈ activeModes R n
  · rw [extend_of_mem _ _ hs, restrict_at]
  · rw [extend_of_notMem _ _ hs, smul_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    positivity

private theorem neumann_energy {σ : ℕ} {eps : ℝ} (heps : 0 < eps) (heps₁ : eps ≤ 1)
    {n : Point d} (hn : ‖n‖ = 1) (R : ℕ) (L : Op)
    (y Y : PhaseSeq d (PhaseGrad d m)) (hy : ∀ j, Y j = phaseWeight 1 (σ + 1 : ℕ) j • y j) :
    conormalEnergy n R (phaseWeight eps σ)
      (-(finiteOps L R n).tangent.adjoint (arrayRestrict _ _ y)) ≤ 2 * Real.pi * ‖Y‖ ^ 2 := by
  unfold conormalEnergy
  refine (Finset.sum_le_sum fun k _ => ?_).trans (weighted_input_energy heps heps₁ hn _ y Y hy)
  by_cases hs : k ∈ activeModes R n
  · have hp : 0 < ‖freq n k‖ := norm_pos_iff.mpr (mem_active.mp hs).2
    rw [extend_of_mem _ _ hs, PiLp.neg_apply, smul_neg, norm_neg]
    have hb : ‖phaseWeight eps σ k • (finiteOps L R n).tangent.adjoint (arrayRestrict _ _ y) ⟨k, hs⟩‖ ≤
        ‖freq n k‖ * ‖phaseWeight eps σ k • y k‖ := by
      rw [norm_smul, norm_smul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (datum_le L R n y ⟨k, hs⟩) (norm_nonneg _)
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hb 2) hp.le).trans_eq
      (by rw [mul_pow, pow_two ‖freq n k‖]; field_simp)
  · rw [extend_of_notMem _ _ hs, smul_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div]
    positivity

private theorem bound_sum {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {K C E : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) (hE : 0 ≤ E)
    {A H : ℝ} (hAH : A + H ≤ K * E ^ 2)
    {x y : V} (hx : ‖x‖ ≤ E) (hy : ‖y‖ ≤ C * Real.sqrt (A + H)) :
    ‖x + y‖ ≤ (1 + C * Real.sqrt K) * E := by
  calc
    _ ≤ E + C * Real.sqrt (A + H) := (norm_add_le _ _).trans (add_le_add hx hy)
    _ ≤ E + C * Real.sqrt (K * E ^ 2) :=
      add_le_add (le_refl E) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hAH) hC)
    _ = _ := by rw [Real.sqrt_mul hK, Real.sqrt_sq hE]; ring

public theorem finite_weighted_bounds {n : Point d} (hn : ‖n‖ = 1) {γ ell M : ℝ}
    (hγ : 0 < γ) (hell : 0 < ell) (hM : 0 ≤ M) {eps : ℝ} (heps : 0 < eps)
    (heps₁ : eps ≤ 1) (σ : ℕ) :
    ∃ C ≥ 0, ∀ (L Ls : Op) (R : ℕ) (M₀ : ℝ), PhaseAccretive ell M₀ L →
      PhaseAccretive ell M Ls →
      (∀ j ∈ modeBall d R, freq n j ≠ 0 → γ ≤ ‖freq n j‖) →
      (∀ j k x, Ls (lp.single 2 j x) k =
        (phaseWeight eps σ k / phaseWeight eps σ j) • L (lp.single 2 j x) k) →
      ∀ (x X : PhaseSeq d (PhaseVec (Fin m))) (y Y : PhaseSeq d (PhaseGrad d m)),
      (∀ j, X j = phaseWeight 1 (σ + 1 : ℕ) j • x j) →
      (∀ j, Y j = phaseWeight 1 (σ + 1 : ℕ) j • y j) →
      ∀ j, ‖phaseWeight eps σ j • ballTail L R n x j‖ ≤ C * ‖X‖ ∧
        ‖phaseWeight eps σ j • ballCurrent L R n y j‖ ≤ C * ‖Y‖ := by
  obtain ⟨C, hC, hb⟩ := evolution_bounds (d := d) (m := m) hn hγ hell hM
  let K₁ := (1 + 4 * M ^ 4 / ell ^ 2) * (2 * Real.pi)
  let K₂ := (1 + 1 / ell ^ 2) * (2 * Real.pi)
  let K := max K₁ K₂
  have hK : 0 ≤ K := (show 0 ≤ K₁ by dsimp [K₁]; positivity).trans (le_max_left _ _)
  let C' := 1 + C * Real.sqrt K
  have hC' : 1 ≤ C' := le_add_of_nonneg_right (by positivity)
  refine ⟨C', by positivity, ?_⟩
  intro L Ls R M₀ hL hLs hgap hw x X y Y hx hy j
  let T := modeBall d R
  let S := activeModes R n
  let c := fun j : PhaseMode d => phaseWeight eps σ j
  have hc (j : PhaseMode d) : 0 < c j := by dsimp [c, phaseWeight]; positivity
  let o := finiteOps L R n
  let F := forwardGraph o.generator
  let ux := arrayRestrict S _ x
  let h₀ := -o.tangent.adjoint (arrayRestrict T _ y)
  let uy := F.inverse h₀
  have hFy : F uy = h₀ := by
    obtain ⟨_, ⟨e, he⟩, _⟩ := BallExact.graph_data L R n hell hL.2 hn
    change (e : ModeArray S (PhaseVec (Fin m)) →L[ℂ] _) = F at he
    rw [show uy = F.inverse h₀ from rfl, ← he, inverse_equiv]
    exact e.apply_symm_apply h₀
  have hxj := weighted_boundary_value heps heps₁ x X hx j
  have hyj := weighted_boundary_value heps heps₁ y Y hy j
  by_cases hj : j ∈ T
  · have hxb := hb L Ls R c hc hL.2 hLs hgap hw ux
    have hyb := hb L Ls R c hc hL.2 hLs hgap hw uy
    have hxa := dirichlet_energy heps heps₁ hn R x X hx
    have hya := neumann_energy heps heps₁ hn R L y Y hy
    have hxah : potentialEnergy n R c ux + conormalEnergy n R c (F ux) ≤ K * ‖X‖ ^ 2 := by
      calc
        _ ≤ (1 + 4 * M ^ 4 / ell ^ 2) * potentialEnergy n R c ux := by
          rw [add_mul, one_mul]
          exact add_le_add le_rfl hxb.1
        _ ≤ K₁ * ‖X‖ ^ 2 := by
          dsimp only [K₁]
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hxa (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    have hyah : potentialEnergy n R c uy + conormalEnergy n R c (F uy) ≤ K * ‖Y‖ ^ 2 := by
      calc
        _ ≤ (1 + 1 / ell ^ 2) * conormalEnergy n R c (F uy) := by
          rw [add_mul, one_mul, add_comm (conormalEnergy n R c (F uy))]
          exact add_le_add hyb.2.1 le_rfl
        _ ≤ K₂ * ‖Y‖ ^ 2 := by
          dsimp only [K₂]
          rw [mul_assoc, hFy]
          exact mul_le_mul_of_nonneg_left hya (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    have hxs (t : ℝ) : ballState L R n x t = exp ((t : ℂ) • o.generator) (ux, F ux) := rfl
    have hys (t : ℝ) : ballFluxState L R n y t = exp ((t : ℂ) • o.generator) (uy, F uy) := by
      rw [hFy]
      rfl
    have hxt : ‖c j • rotatedIntegral (phaseA n j)
        (fun t => arrayExtend T _ (o.slope (ballState L R n x t)) j)‖ ≤
        C * Real.sqrt (potentialEnergy n R c ux + conormalEnergy n R c (F ux)) := by
      have hfun : (fun t => arrayExtend T _ (o.slope (ballState L R n x t)) j) =
          fun t : ℝ => arrayExtend T _ (o.slope (exp ((t : ℂ) • o.generator) (ux, F ux))) j :=
        funext fun t => congrArg (fun z => arrayExtend T _ (o.slope z) j) (hxs t)
      rw [hfun]
      simpa only [o, F, T] using (hxb.2.2 j hj).1
    have hyt : ‖c j • rotatedIntegral (phaseA n j)
        (fun t => arrayExtend T _ (o.flux (ballFluxState L R n y t)) j)‖ ≤
        C * Real.sqrt (potentialEnergy n R c uy + conormalEnergy n R c (F uy)) := by
      have hfun : (fun t => arrayExtend T _ (o.flux (ballFluxState L R n y t)) j) =
          fun t : ℝ => arrayExtend T _ (o.flux (exp ((t : ℂ) • o.generator) (uy, F uy))) j :=
        funext fun t => congrArg (fun z => arrayExtend T _ (o.flux z) j) (hys t)
      rw [hfun]
      simpa only [o, F, T] using (hyb.2.2 j hj).2
    refine ⟨?_, ?_⟩
    · change ‖c j • (_ + rotatedIntegral (phaseA n j)
        (fun t => arrayExtend T _ (o.slope (ballState L R n x t)) j))‖ ≤ C' * ‖X‖
      rw [smul_add]
      exact bound_sum hK hC (norm_nonneg _) hxah hxj hxt
    · change ‖c j • (_ + rotatedIntegral (phaseA n j)
        (fun t => arrayExtend T _ (o.flux (ballFluxState L R n y t)) j))‖ ≤ C' * ‖Y‖
      rw [smul_add]
      exact bound_sum hK hC (norm_nonneg _) hyah hyj hyt
  · rw [tail_outside L R n x hj, current_outside L R n y hj]
    exact ⟨hxj.trans (le_mul_of_one_le_left (norm_nonneg _) hC'),
      hyj.trans (le_mul_of_one_le_left (norm_nonneg _) hC')⟩

end BoundaryLayers.TailAnalytic
