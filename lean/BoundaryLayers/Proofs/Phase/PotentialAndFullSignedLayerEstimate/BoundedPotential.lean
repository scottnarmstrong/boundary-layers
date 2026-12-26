/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Phase.Bounds
public import BoundaryLayers.Statements.Phase.Dictionary
import BoundaryLayers.Proofs.Lift.Reconstruction.Reconstruction
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! NOTE §5, SZ17 L565–605. -/

open MeasureTheory Set
open scoped BigOperators ContDiff ENNReal

noncomputable section

namespace BoundaryLayers

private theorem unit_sq {d : ℕ} (n : Point d) (hn : ‖n‖ = 1) :
    ∑ i, (n i)^2 = 1 := by
  have h := PiLp.norm_sq_eq_of_L2 _ n
  simpa [hn, Real.norm_eq_abs, sq_abs] using h.symm

private theorem contract_le {d m : ℕ} (n : Point d) (hn : ‖n‖ = 1)
    (e : PhaseGrad d m) : ‖phaseContract n e‖ ≤ ‖e‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro α _
  change ‖∑ i, (n i : ℂ) * e (i, α)‖ ^ 2 ≤ ∑ i, ‖e (i, α)‖ ^ 2
  calc
    _ ≤ (∑ i, ‖(n i : ℂ) * e (i, α)‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ = (∑ i, |n i| * ‖e (i, α)‖)^2 := by simp [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ _ := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |n i|) (fun i => ‖e (i, α)‖)
      simpa [sq_abs, unit_sq n hn] using h

private theorem contract_mode {d m : ℕ} (n : Point d) (hn : ‖n‖ = 1)
    (k : PhaseMode d) (u du : PhaseVec (Fin m)) :
    phaseContract n (Complex.I • phaseNormal (phaseFreq k) u - phaseNormal n du) =
      (Complex.I * (phaseA n k : ℂ)) • u - du := by
  ext α
  change (∑ i, (n i : ℂ) * (Complex.I * ((phaseFreq k i : ℂ) * u α) -
    (n i : ℂ) * du α)) = (Complex.I * (phaseA n k : ℂ)) * u α - du α
  have h1 : (∑ i, (n i : ℂ) * (n i : ℂ)) = 1 := by
    exact_mod_cast (show (∑ i, n i * n i) = 1 by simpa [pow_two] using unit_sq n hn)
  have h2 : (∑ i, (n i : ℂ) * (phaseFreq k i : ℂ)) = (phaseA n k : ℂ) := by
    unfold phaseA
    simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  calc
    _ = (∑ i, (n i : ℂ) * (phaseFreq k i : ℂ)) * (Complex.I * u α) -
        (∑ i, (n i : ℂ) * (n i : ℂ)) * du α := by
          rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = _ := by rw [h1, h2]; ring

private theorem smooth_mode {d m : ℕ} (hmov : PhaseMovingCalculus.Stmt)
    (n : Point d) (hn : ‖n‖ = 1) (v : LiftFunction d m) (hv : LiftClass n v)
    (k : PhaseMode d) :
    SmoothNear (Ici (0 : ℝ)) (fun t => phaseU n v t k) ∧
      ∀ t ≥ 0, phaseContract n (phaseE n v t k) =
        (Complex.I * (phaseA n k : ℂ)) • phaseU n v t k -
          deriv (fun z => phaseU n v z k) t := by
  let A : Coeff d m := 0
  have hA : SmoothCoefficients A := by
    constructor
    · intro y z
      rfl
    · intro i j α β
      exact contDiff_const
  have heq : LiftEquation A n v := by
    intro θ t ht
    have hflux (i : Fin d) : liftFlux A n v i = 0 := by
      funext z
      ext α
      simp [liftFlux, A, vec]
    simp [liftDeriv, hflux]
  obtain ⟨hs, _, hE, _⟩ := hmov A n v hA hn hv heq k
  dsimp at hE
  exact ⟨hs, fun t ht => by rw [hE t ht, contract_mode n hn]⟩

private def rotate {d : ℕ} (n : Point d) (k : PhaseMode d) (t : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * (phaseA n k : ℂ)) * (t : ℂ))

private theorem norm_rotate {d : ℕ} (n : Point d) (k : PhaseMode d) (t : ℝ) :
    ‖rotate n k t‖ = 1 := by
  simp [rotate, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private theorem rotate_deriv {d : ℕ} (n : Point d) (k : PhaseMode d) (t : ℝ) :
    HasDerivAt (rotate n k)
      (rotate n k t * -(Complex.I * (phaseA n k : ℂ))) t := by
  have h := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-(Complex.I * (phaseA n k : ℂ)))
  unfold rotate
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using h.cexp

private theorem rotated_mode_deriv {d m : ℕ} (hmov : PhaseMovingCalculus.Stmt)
    (n : Point d) (hn : ‖n‖ = 1) (v : LiftFunction d m) (hv : LiftClass n v)
    (k : PhaseMode d) (s : ℤ) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun z => phaseWeight 1 s k • (rotate n k z • phaseU n v z k))
      (phaseWeight 1 s k • (rotate n k t • ((-1 : ℂ) • phaseContract n (phaseE n v t k)))) t := by
  obtain ⟨hs, he⟩ := smooth_mode hmov n hn v hv k
  have hd := ((smoothNear_at hs ht).differentiableAt (by simp)).hasDerivAt
  have h := ((rotate_deriv n k t).smul hd).const_smul (phaseWeight 1 s k)
  convert h using 1
  simp [he t ht, smul_sub, smul_smul, add_comm]


private theorem gradient_periodic {d m : ℕ} {n : Point d} {v : LiftFunction d m}
    (hv : LiftClass n v) (t : ℝ) (ht : 0 ≤ t) (i : Fin d) :
    Periodic (fun θ => liftDeriv n i v (θ,t)) := by
  intro θ k
  have hEq : EqOn (fun x => v (x + (lattice k, 0))) v (cylinder d) := by
    rintro ⟨x,u⟩ hu
    simpa using hv.2.1 u hu x k
  have h₁ := (smoothNear_at hv.1 (show (θ,t) ∈ cylinder d from ht)).differentiableAt (by simp)
  have h₂ := (smoothNear_at hv.1
    (show ((θ,t) + (lattice k,0)) ∈ cylinder d by simpa [cylinder] using ht)).differentiableAt (by simp)
  have hd : DifferentiableAt ℝ (fun x => v (x + (lattice k,0))) (θ,t) :=
    h₂.comp (θ,t) (differentiableAt_id.add_const (lattice k,0))
  have hD := fderivWithin_congr' (𝕜 := ℝ) hEq (show (θ,t) ∈ cylinder d from ht)
  rw [fderivWithin_eq_fderiv (cylinder_uniqueDiff d ⟨θ,t⟩ ht) hd,
    fderivWithin_eq_fderiv (cylinder_uniqueDiff d ⟨θ,t⟩ ht) h₁, fderiv_comp_add_right] at hD
  simpa [liftDeriv] using congrArg (fun D : (Point d × ℝ) →L[ℝ] Value m => D (project n (basis i), -n i)) hD

private theorem gradient_slice_smooth {d m : ℕ} {n : Point d} {v : LiftFunction d m}
    (hv : LiftClass n v) (t : ℝ) (ht : 0 ≤ t) :
    TorusSmooth (fun y => vec fun a : Fin d × Fin m => liftDeriv n a.1 v (y+t • n,t) a.2) := by
  constructor
  · apply (contDiff_piLp 2).2
    intro a
    have h := sliceSmooth (smoothNear_direction hv.1 (project n (basis a.1), -n a.1)) ht
    exact ((contDiff_piLp 2).1 h a.2).comp (contDiff_id.add contDiff_const)
  · intro y k
    ext a
    change liftDeriv n a.1 v (y + lattice k + t • n,t) a.2 =
      liftDeriv n a.1 v (y+t • n,t) a.2
    rw [add_right_comm y]
    exact congrArg (fun w : Value m => w a.2) (gradient_periodic hv t ht a.1 (y+t • n) k)

private theorem potential_slice_smooth {d m : ℕ} {n : Point d} {v : LiftFunction d m}
    (hv : LiftClass n v) (t : ℝ) (ht : 0 ≤ t) :
    TorusSmooth (fun y => v (y+t • n,t)) := by
  refine ⟨(sliceSmooth hv.1 ht).comp (contDiff_id.add contDiff_const), ?_⟩
  intro y k
  change v (y + lattice k + t • n,t) = v (y+t • n,t)
  rw [add_right_comm y]
  exact hv.2.1 t ht (y+t • n) k

private theorem finite_bound {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : ℤ) (u : PhaseMode d → F) (S : Finset (PhaseMode d))
    (hu : ∃ x : PhaseSeq d F, PhaseRep 1 s u x) :
    ∑ k ∈ S, (phaseWeight 1 s k * ‖u k‖)^2 ≤ (phaseNorm s u)^2 := by
  obtain ⟨x,hx⟩ := hu
  have hp (k : PhaseMode d) : 0 < phaseWeight 1 s k := by unfold phaseWeight; positivity
  have hh := (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hsum : Summable (fun k => (phaseWeight 1 s k * ‖u k‖)^2) := by
    convert hh using 1
    funext k
    rw [hx k, norm_smul, Real.norm_eq_abs, abs_of_pos (hp k)]
    norm_num [Real.rpow_natCast]
  unfold phaseNorm
  rw [Real.sq_sqrt (tsum_nonneg fun k => sq_nonneg _)]
  exact hsum.sum_le_tsum S (fun _ _ => sq_nonneg _)

private theorem weighted_deriv_cont {d m : ℕ} (hmov : PhaseMovingCalculus.Stmt)
    (n : Point d) (hn : ‖n‖ = 1) (v : LiftFunction d m) (hv : LiftClass n v)
    (k : PhaseMode d) (s : ℤ) :
    ContinuousOn (deriv (fun z => phaseWeight 1 s k • (rotate n k z • phaseU n v z k)))
      (Ici 0) := by
  obtain ⟨U, hU, hsub, hdiff⟩ := (smooth_mode hmov n hn v hv k).1
  have hr : ContDiff ℝ ∞ (rotate n k) := by
    unfold rotate
    exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hd := (contDiffOn_const (c := phaseWeight 1 s k)).smul (hr.contDiffOn.smul hdiff)
  exact (hd.continuousOn_deriv_of_isOpen hU (by simp)).mono hsub


public theorem PhaseBoundedPotential.of_inputs (hmov : PhaseMovingCalculus.Stmt)
    (hspec : PhaseSpectrumParseval.Stmt) : PhaseBoundedPotential.Stmt := by
  classical
  intro d m n v s hn hv hi t ht
  let I := ∫ z in Ioi (0 : ℝ), phaseNorm s (phaseE n v z)
  have hI : 0 ≤ I := integral_nonneg fun _ => Real.sqrt_nonneg _
  have hU (z : ℝ) (hz : 0 ≤ z) :
      ∃ x : PhaseSeq d (PhaseVec (Fin m)), PhaseRep 1 s (phaseU n v z) x := by
    obtain ⟨x,hx,_⟩ := (hspec _ (potential_slice_smooth hv z hz)).2.2 1 s (by norm_num)
    exact ⟨x,hx⟩
  have hE (z : ℝ) (hz : 0 ≤ z) :
      ∃ x : PhaseSeq d (PhaseGrad d m), PhaseRep 1 s (phaseE n v z) x := by
    obtain ⟨x,hx,_⟩ := (hspec _ (gradient_slice_smooth hv z hz)).2.2 1 s (by norm_num)
    exact ⟨x,hx⟩
  have hfinite (S : Finset (PhaseMode d)) :
      ∑ k ∈ S, (phaseWeight 1 s k * ‖phaseU n v t k‖)^2 ≤
        (phaseNorm s (phaseU n v 0) + I)^2 := by
    let F : ℝ → PiLp 2 (fun _ : S => PhaseVec (Fin m)) :=
      fun z => WithLp.toLp 2 (fun k : S => phaseWeight 1 s k.val •
        (rotate n k.val z • phaseU n v z k.val))
    let G : ℝ → PiLp 2 (fun _ : S => PhaseVec (Fin m)) :=
      fun z => WithLp.toLp 2 (fun k : S => phaseWeight 1 s k.val •
        (rotate n k.val z • ((-1 : ℂ) • phaseContract n (phaseE n v z k.val))))
    let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : S => PhaseVec (Fin m))).symm.toContinuousLinearMap
    have hder (z : ℝ) (hz : 0 ≤ z) : HasDerivAt F (G z) z := by
      exact L.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_pi.mpr fun k : S =>
        rotated_mode_deriv hmov n hn v hv k.val s z hz)
    have hcont : ContinuousOn G (Icc 0 t) := by
      have hπ : ContinuousOn (fun z => fun k : S =>
          deriv (fun z => phaseWeight 1 s k.val • (rotate n k.val z • phaseU n v z k.val)) z)
          (Icc 0 t) :=
        continuousOn_pi.mpr fun k => (weighted_deriv_cont hmov n hn v hv k.val s).mono
          (fun z hz => hz.1)
      apply (L.continuous.comp_continuousOn hπ).congr
      intro z hz
      ext k α
      have he := (rotated_mode_deriv hmov n hn v hv k.val s z hz.1).deriv
      exact (congrArg (fun u : PhaseVec (Fin m) => u α) he).symm
    have hnormF (z : ℝ) : ‖F z‖^2 =
        ∑ k ∈ S, (phaseWeight 1 s k * ‖phaseU n v z k‖)^2 := by
      rw [PiLp.norm_sq_eq_of_L2, S.sum_subtype (p := (· ∈ S)) (by simp)]
      apply Finset.sum_congr rfl
      intro k hk
      have hw : 0 < phaseWeight 1 s k.val := by unfold phaseWeight; positivity
      simp [F, norm_smul, Real.norm_eq_abs, abs_of_pos hw, norm_rotate]
    have hnormG (z : ℝ) (hz : 0 ≤ z) : ‖G z‖ ≤ phaseNorm s (phaseE n v z) := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [PiLp.norm_sq_eq_of_L2]
      calc
        _ ≤ ∑ k : S, (phaseWeight 1 s k.val * ‖phaseE n v z k.val‖)^2 := by
          apply Finset.sum_le_sum
          intro k _
          have hw : 0 < phaseWeight 1 s k.val := by unfold phaseWeight; positivity
          simp only [G, norm_smul, Real.norm_eq_abs, abs_of_pos hw,
            norm_rotate, norm_neg, norm_one, one_mul]
          exact pow_le_pow_left₀ (mul_nonneg hw.le (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (contract_le n hn _) hw.le) 2
        _ = ∑ k ∈ S, (phaseWeight 1 s k * ‖phaseE n v z k‖)^2 :=
          (S.sum_subtype (p := (· ∈ S)) (by simp) (fun k : PhaseMode d => (phaseWeight 1 s k * ‖phaseE n v z k‖)^2)).symm
        _ ≤ _ := finite_bound s _ S (hE z hz)
    have hcont' : ContinuousOn G (uIcc 0 t) := by simpa [uIcc_of_le ht] using hcont
    have hgi : IntervalIntegrable G volume 0 t := hcont'.intervalIntegrable
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z hz => hder z (by rw [uIcc_of_le ht] at hz; exact hz.1)) hgi
    have hJ : (∫ z in 0..t, ‖G z‖) ≤ I := by
      have hsub : Ioc (0 : ℝ) t ⊆ Ioi 0 := fun z hz => hz.1
      have hμ : volume.restrict (Ioc (0 : ℝ) t) ≤ volume.restrict (Ioi 0) :=
        Measure.restrict_mono hsub le_rfl
      have hgi' : Integrable (fun z => ‖G z‖) (volume.restrict (Ioc (0 : ℝ) t)) := hgi.1.norm
      rw [intervalIntegral.integral_of_le ht]
      calc
        _ ≤ ∫ z in Ioc (0 : ℝ) t, phaseNorm s (phaseE n v z) := by
          apply integral_mono_ae hgi' (hi.mono_measure hμ)
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
          exact hnormG z hz.1.le
        _ ≤ I := integral_mono_measure hμ (ae_of_all _ fun z => Real.sqrt_nonneg _) hi
    have hdiff : ‖F t - F 0‖ ≤ I := by
      rw [← hFTC]
      exact (intervalIntegral.norm_integral_le_integral_norm ht).trans hJ
    have h0 : ‖F 0‖ ≤ phaseNorm s (phaseU n v 0) := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [hnormF]
      exact finite_bound s _ S (hU 0 le_rfl)
    have hFt : ‖F t‖ ≤ phaseNorm s (phaseU n v 0) + I := by
      calc
        _ ≤ ‖F t - F 0‖ + ‖F 0‖ := norm_le_norm_sub_add _ _
        _ ≤ _ := by linarith
    rw [← hnormF]
    exact pow_le_pow_left₀ (norm_nonneg _) hFt 2
  unfold phaseNorm at *
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (Real.sqrt_nonneg _) hI, ?_⟩
  exact Real.tsum_le_of_sum_le (fun k => sq_nonneg _) hfinite

end BoundaryLayers
