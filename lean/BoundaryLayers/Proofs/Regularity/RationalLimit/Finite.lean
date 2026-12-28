/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Tail
public import BoundaryLayers.Proofs.Regularity.BallLimit.Modal
import all BoundaryLayers.Proofs.Regularity.BallLimit.Layer
import all BoundaryLayers.Proofs.Regularity.BallLimit.Modal
import all BoundaryLayers.Proofs.Regularity.BallExact.Modes
import all BoundaryLayers.Proofs.Regularity.Graphs.Energy

/-! Modal equations of the exponential state. -/

open MeasureTheory Set Filter NormedSpace
open scoped Topology ContDiff

noncomputable section

namespace BoundaryLayers.RationalLimit

open BallLimit BallExact

variable {d m : ℕ}
variable (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
variable (R : ℕ) (n : Point d)

public theorem state_modal {ell : ℝ} (hell : 0 < ell)
    (hL : ∀ g, ell * ‖g‖ ^ 2 ≤ (inner ℂ g (L g)).re) (hn : ‖n‖ = 1)
    (u : ModeArray (activeModes R n) (PhaseVec (Fin m))) :
    let o := ballOps L R (activeModes R n) n
    let z := fun t : ℝ => exp ((t : ℂ) • o.generator) (u, forwardGraph o.generator u)
    Modal n (modeBall d R)
      (fun k t => arrayExtend (activeModes R n) _ (z t).1 k)
      (fun k t => arrayExtend (activeModes R n) _ (z t).2 k)
      (fun k t => arrayExtend (modeBall d R) _ (o.slope (z t)) k)
      (fun k t => arrayExtend (modeBall d R) _ (o.gradient (z t)) k)
      (fun k t => arrayExtend (modeBall d R) _ (o.flux (z t)) k) := by
  intro o z
  let S := activeModes R n
  let T := modeBall d R
  let U := VB S m
  let E := U × U
  let X := forwardGraph o.generator
  let J := (ContinuousLinearMap.id ℂ U).prod X
  let G := graphGenerator o.generator X
  obtain ⟨hX, _, C, hC, hexp⟩ := graph_data L R n hell hL hn
  have hz (t : ℝ) : HasDerivAt z (o.generator (z t)) t := Graphs.derivFlow _ _ _
  have hzc := continuous_iff_continuousAt.mpr fun t => (hz t).continuousAt
  have hza (t : ℝ) : z t = J (exp ((t : ℂ) • G) u) := by
    exact (Graphs.flowIntertwine G o.generator J (Graphs.graphIntertwine hX) t u).symm
  have hzb (t : ℝ) (ht : 0 ≤ t) :
      ‖z t‖ ≤ (‖J‖ * (C * ‖u‖)) * Real.exp (-(C⁻¹ * t)) := by
    rw [hza]
    have hg := (exp ((t : ℂ) • G)).le_of_opNorm_le (hexp t ht) u
    refine (J.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hg (norm_nonneg J)).trans_eq ?_)
    rw [div_eq_mul_inv]
    ring_nf
  have hnorm {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
      (B : Finset (PhaseMode d)) (P : E →L[ℂ] ModeArray B F) (k : PhaseMode d) (t : ℝ) :
      ‖arrayExtend B _ (P (z t)) k‖ ≤ ‖P‖ * ‖z t‖ :=
    ((lp.norm_apply_le_norm two_ne_zero _ _).trans (norm_extend B _).le).trans (P.le_opNorm _)
  have hcont {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
      (B : Finset (PhaseMode d)) (P : E →L[ℂ] ModeArray B F) (k : B) :
      Continuous (fun t => arrayExtend B _ (P (z t)) k.1) := by
    have he : (fun t => arrayExtend B _ (P (z t)) k.1) = fun t => P (z t) k :=
      funext fun t => BallLimit.extend_of_mem _ _ k.2
    rw [he]
    exact (PiLp.continuous_apply 2 _ k).comp (P.continuous.comp hzc)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun k hk => hcont T o.gradient ⟨k, hk⟩,
    fun k hk => hcont T o.flux ⟨k, hk⟩⟩
  · intro k hk t
    simp only [BallLimit.extend_of_mem _ _ hk]
    change o.tangent (z t).1 ⟨k, hk⟩ - o.normal (o.slope (z t)) ⟨k, hk⟩ = _
    rw [BallLimit.tangent_apply, BallLimit.normal_apply]
  · intro k hk hb t
    have hOff : k ∉ S := fun h => (BallLimit.mem_active.mp h).2 hb
    exact ⟨BallLimit.extend_of_notMem _ _ hOff, BallLimit.extend_of_notMem _ _ hOff⟩
  · intro k hk t
    rw [BallLimit.extend_of_mem _ _ hk]
    exact finite_normal_coord L R n hell hL hn (z t) ⟨k, hk⟩
  · intro k hk hb t
    have hS : k ∈ activeModes R n := BallLimit.mem_active.mpr ⟨hk, hb⟩
    let P : U →L[ℂ] PhaseVec (Fin m) := PiLp.proj 2 _ ⟨k, hS⟩
    have hd := (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hz t).fst
    simp only [BallLimit.extend_of_mem _ _ hS, BallLimit.extend_of_mem _ _ hk]
    refine hd.congr_deriv ?_
    change (o.phase (z t).1) ⟨k, hS⟩ + o.embed.adjoint (o.slope (z t)) ⟨k, hS⟩ = _
    rw [BallExact.embed_adjoint_at L (BallExact.active_subset R n)]
    rfl
  · intro k hk hb t
    have hS : k ∈ activeModes R n := BallLimit.mem_active.mpr ⟨hk, hb⟩
    let P : U →L[ℂ] PhaseVec (Fin m) := PiLp.proj 2 _ ⟨k, hS⟩
    have hd := (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hz t).snd
    simp only [BallLimit.extend_of_mem _ _ hS, BallLimit.extend_of_mem _ _ hk]
    refine hd.congr_deriv ?_
    change (o.phase (z t).2) ⟨k, hS⟩ - o.tangent.adjoint (o.flux (z t)) ⟨k, hS⟩ = _
    rw [BallExact.tangent_adjoint_at L (BallExact.active_subset R n), neg_smul, sub_neg_eq_add]
    rfl
  · let B := 1 + ‖o.gradient‖ + ‖o.flux‖
    refine ⟨B * (‖J‖ * (C * ‖u‖)), C⁻¹, inv_pos.mpr hC, fun k _ t ht => ?_⟩
    have hbound {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (D : Finset (PhaseMode d)) (P : E →L[ℂ] ModeArray D F) (hP : ‖P‖ ≤ B) :
        ‖arrayExtend D _ (P (z t)) k‖ ≤ B * (‖J‖ * (C * ‖u‖)) * Real.exp (-(C⁻¹ * t)) :=
      (hnorm D P k t).trans ((mul_le_mul hP (hzb t ht) (norm_nonneg _) (by
          dsimp [B]; linarith [norm_nonneg o.gradient, norm_nonneg o.flux])).trans_eq
        (by ring))
    refine ⟨hbound S (ContinuousLinearMap.fst ℂ U U) ?_,
      hbound S (ContinuousLinearMap.snd ℂ U U) ?_,
      hbound T o.gradient ?_, hbound T o.flux ?_⟩
    · exact (ContinuousLinearMap.norm_fst_le ℂ U U).trans (by
        dsimp [B]
        linarith [norm_nonneg o.gradient, norm_nonneg o.flux])
    · exact (ContinuousLinearMap.norm_snd_le ℂ U U).trans (by
        dsimp [B]
        linarith [norm_nonneg o.gradient, norm_nonneg o.flux])
    · dsimp [B]
      linarith [norm_nonneg o.flux]
    · dsimp [B]
      linarith [norm_nonneg o.gradient]

/-- Regularity of the full cutoff state used in the comparison with the exact lift. -/
public theorem state_regular {ell : ℝ} (hell : 0 < ell)
    (hL : ∀ g, ell * ‖g‖ ^ 2 ≤ (inner ℂ g (L g)).re) (hn : ‖n‖ = 1)
    (x : PhaseSeq d (PhaseVec (Fin m))) :
    ContDiff ℝ ∞ (ballState L R n x) ∧
      (∀ t, HasDerivAt (ballState L R n x)
        ((ballOps L R (activeModes R n) n).generator (ballState L R n x t)) t) ∧
      MemLp (ballState L R n x) 2 (volume.restrict (Ioi 0)) := by
  let U := VB (activeModes R n) m
  let M := (finiteOps L R n).generator
  let X := forwardGraph M
  let u := arrayRestrict (activeModes R n) _ x
  obtain ⟨hX, _, C, hC, hexp⟩ := graph_data L R n hell hL hn
  let J := (ContinuousLinearMap.id ℂ U).prod X
  let G := graphGenerator M X
  have hza (t : ℝ) : ballState L R n x t = J (exp ((t : ℂ) • G) u) :=
    (Graphs.flowIntertwine G M J (Graphs.graphIntertwine hX) t u).symm
  have hz (t : ℝ) : HasDerivAt (ballState L R n x) (M (ballState L R n x t)) t :=
    Graphs.derivFlow _ _ _
  have hzc : Continuous (ballState L R n x) :=
    continuous_iff_continuousAt.mpr fun t => (hz t).continuousAt
  refine ⟨?_, hz, ?_⟩
  · apply contDiff_infty.mpr
    intro j
    induction j with
    | zero => exact contDiff_zero.mpr hzc
    | succ j ih =>
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun t => (hz t).differentiableAt, by simp, ?_⟩
      rw [show deriv (ballState L R n x) = fun t => M (ballState L R n x t) from
        funext fun t => (hz t).deriv]
      exact (M.restrictScalars ℝ).contDiff.comp ih
  · apply (memLp_two_iff_integrable_sq_norm hzc.aestronglyMeasurable).mpr
    apply sq_integrable (C := ‖J‖ * (C * ‖u‖)) hzc (inv_pos.mpr hC)
    intro t ht
    rw [hza]
    have hg := (exp ((t : ℂ) • G)).le_of_opNorm_le (hexp t ht) u
    refine (J.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hg (norm_nonneg J)).trans_eq ?_)
    rw [div_eq_mul_inv]
    ring_nf

private theorem rotated_deriv {u a : ℝ → PhaseVec (Fin m)} {c : ℝ}
    (hd : ∀ t, HasDerivAt u ((Complex.I * (c : ℂ)) • u t + a t) t) (t : ℝ) :
    HasDerivAt (fun t => Complex.exp (-(Complex.I * ((c * t : ℝ) : ℂ))) • u t)
      (Complex.exp (-(Complex.I * ((c * t : ℝ) : ℂ))) • a t) t := by
  let b : ℂ := Complex.I * (c : ℂ)
  let ρ := fun s : ℝ => Complex.exp (-b * (s : ℂ))
  have hρ : HasDerivAt ρ (ρ t * -b) t := by
    simpa only [ρ, Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
      ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-b)).cexp
  have hr (s : ℝ) : ρ s = Complex.exp (-(Complex.I * ((c * s : ℝ) : ℂ))) := by
    simp [ρ, b, mul_assoc]
  simp_rw [← hr]
  refine ((hρ.smul (hd t))).congr_deriv ?_
  simp only [b, smul_add, smul_smul, mul_neg, neg_smul]
  abel

/-- The active coefficients of the cutoff tail cancel after the phase is removed. -/
public theorem tail_active {ell : ℝ} (hell : 0 < ell)
    (hL : ∀ g, ell * ‖g‖ ^ 2 ≤ (inner ℂ g (L g)).re) (hn : ‖n‖ = 1)
    (x : PhaseSeq d (PhaseVec (Fin m))) {k : PhaseMode d} (hk : k ∈ activeModes R n) :
    ballTail L R n x k = 0 := by
  let o := ballOps L R (activeModes R n) n
  let z := ballState L R n x
  let u := fun t => arrayExtend (activeModes R n) _ (z t).1 k
  let a := fun t => arrayExtend (modeBall d R) _ (o.slope (z t)) k
  let ρ := fun t : ℝ => Complex.exp (-(Complex.I * ((phaseA n k * t : ℝ) : ℂ)))
  have hρ (t : ℝ) : ‖ρ t‖ = 1 := by
    simp [ρ, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have hmodal := state_modal L R n hell hL hn (arrayRestrict _ _ x)
  have hk' := BallLimit.mem_active.mp hk
  have hd (t : ℝ) : HasDerivAt (fun s => ρ s • u s) (ρ t • a t) t :=
    rotated_deriv (hmodal.dv k hk'.1 hk'.2) t
  obtain ⟨C, c, hc, hdec⟩ := hmodal.decay
  have hlu : Tendsto (fun t => ρ t • u t) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [norm_smul, hρ, one_mul]
    exact tendsto_zero_iff_norm_tendsto_zero.mp
      (BallLimit.tendsto_of_exp hc fun t ht => (hdec k hk'.1 t ht).1)
  have hzi : Continuous z :=
    continuous_iff_continuousAt.mpr fun t => (Graphs.derivFlow o.generator t _).continuousAt
  have hcont : Continuous a := by
    have he : a = fun t => o.slope (z t) (⟨k, hk'.1⟩ : modeBall d R) :=
      funext fun t => BallLimit.extend_of_mem _ _ hk'.1
    rw [he]
    exact (PiLp.continuous_apply 2 _ _).comp (o.slope.continuous.comp hzi)
  have hnorm (t : ℝ) (ht : 0 ≤ t) : ‖a t‖ ≤ C * Real.exp (-(c * t)) := by
    have hsq := BallLimit.norm_grad_sq hn hmodal hk'.1 t
    apply le_trans _ (hdec k hk'.1 t ht).2.2.1
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [hsq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hi : IntegrableOn (fun t => ρ t • a t) (Ioi 0) := by
    apply Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hc).const_mul C)
    · exact (by dsimp [ρ]; fun_prop : Continuous ρ).smul hcont |>.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    rw [norm_smul, hρ, one_mul]
    simpa only [neg_mul] using hnorm t ht.le
  have hInt := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun t _ => hd t) hi hlu
  have h0 : u 0 = x k := by
    have hz0 : (z 0).1 = arrayRestrict _ _ x := by simp [z, ballState]
    rw [show u 0 = arrayExtend _ _ (z 0).1 k from rfl, hz0,
      BallLimit.extend_of_mem _ _ hk, BallLimit.restrict_apply]
  change x k + (∫ t in Ioi 0, ρ t • a t) = 0
  rw [hInt, show ρ 0 = 1 by simp [ρ], one_smul, h0, zero_sub, add_neg_cancel]

end BoundaryLayers.RationalLimit
