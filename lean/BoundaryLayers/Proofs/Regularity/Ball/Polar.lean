/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Ball
public import BoundaryLayers.Proofs.Regularity.Ball.PoleFamily
public import BoundaryLayers.Proofs.Regularity.Ball.Output
import all BoundaryLayers.Proofs.Regularity.Layer.Family

/-! Polar outputs and their values at the center. -/

open Set ContinuousLinearMap
open scoped RealInnerProductSpace

namespace BoundaryLayers.Ball

open RegLayer

variable {D m : ℕ}

private theorem extend_include {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {F J : Finset (PhaseMode d)} (hFJ : F ⊆ J) :
    (arrayExtend J H).comp (includeArray F J) = arrayExtend F H :=
  ContinuousLinearMap.ext fun u => extend_restrict_extend hFJ u

private theorem restrict_include_adjoint {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {F J : Finset (PhaseMode d)} (hFJ : F ⊆ J) :
    (ContinuousLinearMap.adjoint (includeArray F J)).comp (arrayRestrict J H) = arrayRestrict F H := by
  have h := congrArg ContinuousLinearMap.adjoint (extend_include (H := H) hFJ)
  rw [adjoint_comp] at h
  exact h

private theorem compress_sub_le {X Y X' Y' : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup X'] [NormedSpace ℂ X']
    [NormedAddCommGroup Y'] [NormedSpace ℂ Y'] (P : Y →L[ℂ] Y') (Q : X' →L[ℂ] X)
    (hP : ‖P‖ ≤ 1) (hQ : ‖Q‖ ≤ 1) (A B : X →L[ℂ] Y) :
    ‖P.comp (A.comp Q) - P.comp (B.comp Q)‖ ≤ ‖A - B‖ := by
  rw [← comp_sub, ← sub_comp]
  exact (opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hP).trans
    ((opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hQ)))

private theorem pole_active {R : ℕ} {k : PhaseMode (D + 1)} (hk : k ≠ 0) (hkR : ‖lattice k‖ ≤ R)
    {e : Point D →ₗᵢ[ℝ] Point (D + 1)} (he : ∀ θ, ⟪direction k, e θ⟫ = 0)
    {K r : ℝ} (hR : 2 ≤ R) (hK : 128 * (R : ℝ) ^ 2 ≤ K) (hr : r ≤ K⁻¹)
    {x : ℝ × Point D} (hx : x ∈ Ioo (-r) r ×ˢ wideAngles D) (hρ : 0 < x.1) :
    activeModes R (capPoint (direction k) e (x.1 • x.2)) = nonzeroModes (D + 1) R := by
  have hK8 := (pole_base_size hR hK).1
  have hr8 : r ≤ 1 / 8 := hr.trans (by simpa using inv_anti₀ (show (0 : ℝ) < 8 by norm_num) hK8)
  apply activeModes_eq
  intro j hj
  rcases slow_or_fast (direction k) hj with hs | hf
  · exact pole_slow_frequency (direction_unit hk) he (cap_input_small hr8 hx) hx.2 hρ.ne' hs
  · exact norm_pos_iff.mp ((inv_pos.mpr (by linarith)).trans_le
      (pole_fast_frequency hk hkR he hR hK hr hx hf))

private theorem fast_flux_extend
    (L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m))
    (R : ℕ) (ν : Point (D + 1))
    (Y : ModeArray (activeModes R ν) (PhaseVec (Fin m)) →L[ℂ]
      ModeArray (activeModes R ν) (PhaseVec (Fin m)))
    (hY : forwardGraph (ballOps L R (activeModes R ν) ν).generator = Y) :
    let J := nonzeroModes (D + 1) R
    let fast := includeArray (activeModes R ν) J
    ballFlux L R ν = (arrayExtend J _).comp
      ((fast.comp (Y.comp (ContinuousLinearMap.adjoint fast))).comp (arrayRestrict J _)) := by
  dsimp only
  rw [ballFlux, hY]
  simp only [comp_assoc]
  rw [restrict_include_adjoint (activeModes_subset _ _),
    ← comp_assoc (arrayExtend _ _) (includeArray _ _), extend_include (activeModes_subset _ _)]

private theorem fast_gradient_extend
    (L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m))
    (R : ℕ) (ν : Point (D + 1))
    (Y' : ModeArray (activeModes R ν) (PhaseVec (Fin m)) →L[ℂ]
      ModeArray (activeModes R ν) (PhaseVec (Fin m)))
    (hY' : (forwardGraph (ballOps L R (activeModes R ν) ν).generator).inverse = Y') :
    let J := nonzeroModes (D + 1) R
    let T := (ballOps L R J ν).tangent.comp (includeArray (activeModes R ν) J)
    ballGradient L R ν = (arrayExtend (modeBall (D + 1) R) _).comp
      ((T.comp (Y'.comp (ContinuousLinearMap.adjoint T))).comp (arrayRestrict _ _)) := by
  dsimp only
  rw [tangent_include L R ν (activeModes_subset _ _), ballGradient]
  simp only [hY', comp_assoc]

private theorem pole_local_eq
    (L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m))
    (R : ℕ) (n : Point (D + 1)) {ell M : ℝ} (hL : PhaseAccretive ell M L) (hell : 0 < ell)
    (hn : ‖n‖ = 1) (hact : activeModes R n = nonzeroModes (D + 1) R)
    (X X' : ModeArray (nonzeroModes (D + 1) R) (PhaseVec (Fin m)) →L[ℂ]
      ModeArray (nonzeroModes (D + 1) R) (PhaseVec (Fin m)))
    (hX : GraphInvariant (ballOps L R (nonzeroModes (D + 1) R) n).generator X)
    (hE : ∀ u, 0 ≤ (inner ℂ u (X u)).re) (hX' : ∀ u, X' (X u) = u ∧ X (X' u) = u) :
    let J := nonzeroModes (D + 1) R
    let B := modeBall (D + 1) R
    let T := (ballOps L R J n).tangent
    ballFlux L R (unitNormal n) = (arrayExtend J _).comp (X.comp (arrayRestrict J _)) ∧
    ballGradient L R (unitNormal n) = (arrayExtend B _).comp
      ((T.comp (X'.comp (ContinuousLinearMap.adjoint T))).comp (arrayRestrict B _)) := by
  have hf := forwardGraph_eq_ball L hL hell hn (nonzeroModes_subset _ _)
    (fun j hj => (Finset.mem_filter.mp (hact.symm ▸ hj : j ∈ activeModes R n)).2) hX hE
  rw [unitNormal_unit hn]
  exact ⟨ballFlux_eq_of_graph L hact X hf,
    ballGradient_eq_of_graph L hact X' (hf.symm ▸ inverse_from_pair hX')⟩

private theorem pole_center_eq
    (L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m))
    (R : ℕ) (ν : Point (D + 1)) {ell M : ℝ} (hL : PhaseAccretive ell M L) (hell : 0 < ell)
    (hν : ‖ν‖ = 1) (Y Y' : ModeArray (activeModes R ν) (PhaseVec (Fin m)) →L[ℂ]
      ModeArray (activeModes R ν) (PhaseVec (Fin m)))
    (hY : GraphInvariant ((ballOps L R (nonzeroModes (D + 1) R) ν).fastPart
      (includeArray (activeModes R ν) (nonzeroModes (D + 1) R))).generator Y)
    (hE : ∀ u, 0 ≤ (inner ℂ u (Y u)).re) (hY' : ∀ u, Y' (Y u) = u ∧ Y (Y' u) = u) :
    let J := nonzeroModes (D + 1) R
    let B := modeBall (D + 1) R
    let fast := includeArray (activeModes R ν) J
    let T := (ballOps L R J ν).tangent.comp fast
    ballFlux L R (unitNormal ν) = (arrayExtend J _).comp
      ((fast.comp (Y.comp (ContinuousLinearMap.adjoint fast))).comp (arrayRestrict J _)) ∧
    ballGradient L R (unitNormal ν) = (arrayExtend B _).comp
      ((T.comp (Y'.comp (ContinuousLinearMap.adjoint T))).comp (arrayRestrict B _)) := by
  have hFJ := activeModes_subset R ν
  rw [ball_fastPart L R ν hFJ] at hY
  have hf := forwardGraph_eq_ball L hL hell hν (hFJ.trans (nonzeroModes_subset _ _))
    (fun j hj => (Finset.mem_filter.mp hj).2) hY hE
  rw [unitNormal_unit hν]
  exact ⟨fast_flux_extend L R ν Y hf,
    fast_gradient_extend L R ν Y' (hf.symm ▸ inverse_from_pair hY')⟩

/-- Polar estimates and the center inequality in terms of the layer base. -/
private theorem polar_estimates (h : RegPoleValue.Stmt) :
    ∃ (b : ℕ) (p : ℕ → ℕ), 1 ≤ b ∧
    ∀ (L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m))
      (R : ℕ) (k : PhaseMode (D + 1)) (e : Point D →ₗᵢ[ℝ] Point (D + 1)) (K ell M : ℝ),
      2 ≤ R → k ≠ 0 → ‖lattice k‖ ≤ R → (∀ θ, ⟪direction k, e θ⟫ = 0) →
      128 * (R : ℝ) ^ 2 ≤ K → ((modeBall (D + 1) R).card : ℝ) ≤ K → M ≤ K → K⁻¹ ≤ ell →
      0 < ell → PhaseAccretive ell M L →
      let ν := direction k
      let n := fun z : ℝ × Point D => capPoint ν e (z.1 • z.2)
      let S := Ioo 0 (K ^ b)⁻¹ ×ˢ narrowAngles D
      PowerBound S K p (fun x => ballFlux L R (unitNormal (n x))) ∧
      PowerBound S K p (fun x => ballGradient L R (unitNormal (n x))) ∧
      ∀ y : Point D, ‖y‖ < (K ^ b)⁻¹ →
        ‖ballFlux L R (unitNormal (capPoint ν e y)) - ballFlux L R (unitNormal ν)‖ ≤ K ^ p 0 * ‖y‖ ∧
        ‖ballGradient L R (unitNormal (capPoint ν e y)) - ballGradient L R (unitNormal ν)‖ ≤ K ^ p 0 * ‖y‖ := by
  obtain ⟨a, ha0, ha⟩ := cap_poleFamily (D := D) (m := m)
  obtain ⟨b, p, hab, h⟩ := h a
  have hb : 1 ≤ b := ha0.trans hab
  let p' := fun j => p j + b
  refine ⟨b, p', hb, ?_⟩
  intro L R k e K ell M hR hk hkR he hK hcard hM hell hell0 hL
  let ν := direction k
  let J := nonzeroModes (D + 1) R
  let F := activeModes R ν
  let B := modeBall (D + 1) R
  let o := poleLayer L R ν e
  let n := fun x : ℝ × Point D => capPoint ν e (x.1 • x.2)
  let fast : ModeArray F (PhaseVec (Fin m)) →L[ℂ] ModeArray J (PhaseVec (Fin m)) := includeArray F J
  let S := Ioo 0 (K ^ b)⁻¹ ×ˢ narrowAngles D
  have h8 := (pole_base_size hR hK).1
  have hK2 : 2 ≤ K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hK0 : 0 < K := by linarith
  have hν := direction_unit hk
  have hAK : (K ^ a 0)⁻¹ ≤ K⁻¹ := inv_anti₀ hK0 (le_self_pow₀ hK1 (by omega))
  have hBK : (K ^ b)⁻¹ ≤ K⁻¹ := inv_anti₀ hK0 (le_self_pow₀ hK1 (by omega))
  have hK8 : K⁻¹ ≤ 1 / 8 := by simpa using inv_anti₀ (show (0 : ℝ) < 8 by norm_num) h8
  have hS : IsOpen S := isOpen_Ioo.prod narrowAngles_open
  have hFam := ha L R k e K ell M hR hk hkR he hK hcard hM hell hL
  have hbuf (θ : Point D) (hθ : θ ∈ narrowAngles D) :
      Metric.ball θ (K ^ a 0)⁻¹ ⊆ wideAngles D :=
    angles_buffer (hAK.trans (hK8.trans (by norm_num))) hθ
  let V := PhaseVec (Fin m)
  obtain ⟨X, X', Y, Y', hX, hG, hvals⟩ :=
    h (slowModes R ν) (Point D) V (ModeArray F V) (ModeArray J V)
      (ModeArray B V) (ModeArray B (PhaseGrad (D + 1) m))
      K (wideAngles D) (narrowAngles D) (fun j => oneMode J j) fast o
      (fun j x => phaseA (n x) j) (fun j => poleTau R ν e j)
      hK2 hFam narrowAngles_open hbuf
  let G := fun x => (o x).tangent.comp ((X' x).comp (ContinuousLinearMap.adjoint (o x).tangent))
  have hData (x : ℝ × Point D) (hx : x ∈ S) :
      ‖n x‖ = 1 ∧ activeModes R (n x) = J := by
    have hx' : x ∈ Ioo (-(K ^ b)⁻¹) (K ^ b)⁻¹ ×ˢ wideAngles D :=
      ⟨⟨(neg_lt_zero.mpr (by positivity)).trans hx.1.1, hx.1.2⟩, narrow_subset_wide hx.2⟩
    exact ⟨cap_norm hν he (cap_input_small (hBK.trans hK8) hx'),
      pole_active hk hkR he hR hK hBK hx' hx.1.1⟩
  have hOut (x : ℝ × Point D) (hx : x ∈ S) :
      ballFlux L R (unitNormal (n x)) = (arrayExtend J _).comp ((X x).comp (arrayRestrict J _)) ∧
      ballGradient L R (unitNormal (n x)) = (arrayExtend B _).comp ((G x).comp (arrayRestrict B _)) := by
    obtain ⟨hn, hac⟩ := hData x hx
    obtain ⟨hi, hp, hX', _⟩ := hvals x hx
    exact pole_local_eq L R (n x) hL hell0 hn hac (X x) (X' x) hi hp hX'
  have hFb := pb_comp_contractions (arrayExtend J (PhaseVec (Fin m))) (arrayRestrict J (PhaseVec (Fin m)))
    (extend_norm_le _) (restrict_norm_le _) hX hS
  have hGb := pb_comp_contractions (arrayExtend B (PhaseGrad (D + 1) m)) (arrayRestrict B (PhaseGrad (D + 1) m))
    (extend_norm_le _) (restrict_norm_le _) hG hS
  refine ⟨pb_mono (pb_on_congr hFb hS (fun x hx => (hOut x hx).1.symm)) hK1
      (fun j => Nat.le_add_right _ _),
    pb_mono (pb_on_congr hGb hS (fun x hx => (hOut x hx).2.symm)) hK1
      (fun j => Nat.le_add_right _ _), ?_⟩
  intro y hy
  by_cases hy0 : y = 0
  · simp [hy0, cap_zero]
  let z := (‖y‖, unitNormal y)
  have hzy : z.1 • z.2 = y := by
    dsimp [z, unitNormal]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy0), one_smul]
  have hz : z ∈ S := ⟨⟨norm_pos_iff.mpr hy0, hy⟩, by
    change 1 / 2 < ‖unitNormal y‖ ∧ ‖unitNormal y‖ < 2
    rw [unitNormal_norm hy0]
    norm_num⟩
  obtain ⟨_, _, _, hYi, hYp, hY', hFlim, hGlim⟩ := hvals z hz
  have ho0 : o (0, z.2) = ballOps L R J ν := by simp [o, poleLayer, cap_zero, J]
  rw [ho0] at hYi hGlim
  obtain ⟨hFY, hGY⟩ := pole_center_eq L R ν hL hell0 hν Y Y' hYi hYp hY'
  obtain ⟨hFX', hGX'⟩ := hOut z hz
  change ballFlux L R (unitNormal (capPoint ν e (z.1 • z.2))) = _ at hFX'
  change ballGradient L R (unitNormal (capPoint ν e (z.1 • z.2))) = _ at hGX'
  rw [hzy] at hFX' hGX'
  have hpp : K ^ b ≤ K ^ p' 0 := pow_le_pow_right₀ hK1 (Nat.le_add_left _ _)
  have hprod := mul_le_mul_of_nonneg_right hpp (norm_nonneg y)
  have hFc := compress_sub_le (arrayExtend J V) (arrayRestrict J V)
    (extend_norm_le J) (restrict_norm_le J) (X z) (fast.comp (Y.comp (ContinuousLinearMap.adjoint fast)))
  let T0 := (ballOps L R J ν).tangent.comp fast
  have hGc := compress_sub_le (arrayExtend B (PhaseGrad (D + 1) m))
    (arrayRestrict B (PhaseGrad (D + 1) m)) (extend_norm_le B) (restrict_norm_le B)
    (G z) (T0.comp (Y'.comp (ContinuousLinearMap.adjoint T0)))
  rw [hFX', hGX', hFY, hGY]
  exact ⟨hFc.trans (hFlim.trans hprod), hGc.trans (hGlim.trans hprod)⟩

public theorem polar_bounds (h : RegPoleValue.Stmt) (ell M : ℝ) (hell : 0 < ell) :
    ∃ (b : ℕ) (p : ℕ → ℕ), 1 ≤ b ∧
    ∀ (L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m))
      (R : ℕ) (k : PhaseMode (D + 1)) (e : Point D →ₗᵢ[ℝ] Point (D + 1)),
      2 ≤ R → k ≠ 0 → ‖lattice k‖ ≤ R → (∀ θ, ⟪direction k, e θ⟫ = 0) → PhaseAccretive ell M L →
      let ν := direction k
      let n := fun z : ℝ × Point D => capPoint ν e (z.1 • z.2)
      let S := Ioo 0 ((R : ℝ) ^ b)⁻¹ ×ˢ narrowAngles D
      PowerBound S R p (fun x => ballFlux L R (unitNormal (n x))) ∧
      PowerBound S R p (fun x => ballGradient L R (unitNormal (n x))) ∧
      ∀ y : Point D, ‖y‖ < ((R : ℝ) ^ b)⁻¹ →
        ‖ballFlux L R (unitNormal (capPoint ν e y)) - ballFlux L R (unitNormal ν)‖ ≤ (R : ℝ) ^ p 0 * ‖y‖ ∧
        ‖ballGradient L R (unitNormal (capPoint ν e y)) - ballGradient L R (unitNormal ν)‖ ≤ (R : ℝ) ^ p 0 * ‖y‖ := by
  obtain ⟨c0, hc0⟩ := pow_unbounded_of_one_lt (max ell⁻¹ M) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨b, p, hb, hp⟩ := polar_estimates (D := D) (m := m) h
  let c := c0 + 9 + 3 * (D + 1)
  refine ⟨c * b, fun j => c * p j, Nat.mul_pos (by dsimp [c]; omega) hb, ?_⟩
  intro L R k e hR hk hkR he hL
  let K := (R : ℝ) ^ c
  have hR' : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hR1 : (1 : ℝ) ≤ R := by linarith
  have hR0 : (0 : ℝ) < R := by linarith
  have hK : 128 * (R : ℝ) ^ 2 ≤ K := by
    have h7 : (128 : ℝ) ≤ (R : ℝ) ^ 7 := by
      exact (by norm_num : (128 : ℝ) = 2 ^ 7).le.trans (pow_le_pow_left₀ (by norm_num) hR' _)
    have h := mul_le_mul_of_nonneg_right h7 (sq_nonneg (R : ℝ))
    rw [← pow_add] at h
    exact h.trans (pow_le_pow_right₀ hR1 (by dsimp [c]; omega))
  have hcard := modeBall_card_le (d := D + 1) R hR
  have hcard' : ((modeBall (D + 1) R).card : ℝ) ≤ (R : ℝ) ^ (3 * (D + 1)) := by exact_mod_cast hcard
  have hcardK := hcard'.trans (show (R : ℝ) ^ (3 * (D + 1)) ≤ K from
    pow_le_pow_right₀ hR1 (by dsimp [c]; omega))
  have hC : max ell⁻¹ M ≤ K := hc0.le.trans
    ((pow_le_pow_left₀ (by norm_num) hR' _).trans (pow_le_pow_right₀ hR1 (by dsimp [c]; omega)))
  have hLK : K⁻¹ ≤ ell := (inv_le_comm₀ (by positivity) hell).2 ((le_max_left _ _).trans hC)
  obtain ⟨hpF, hpG, hCenter⟩ :=
    hp L R k e K ell M hR hk hkR he hK hcardK ((le_max_right _ _).trans hC) hLK hell hL
  dsimp only [K] at hpF hpG hCenter
  simp only [pow_mul]
  exact ⟨pb_powerBase hpF, pb_powerBase hpG, hCenter⟩

end BoundaryLayers.Ball
