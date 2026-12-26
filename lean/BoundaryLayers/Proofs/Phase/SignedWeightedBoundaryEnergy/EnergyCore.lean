/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Phase.Weights
public import BoundaryLayers.Statements.Phase.Dictionary
import BoundaryLayers.Proofs.Lift.TailEnergy.TailAux
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! NOTE §3, using the lifted equation and finite energy of SZ17 L565–605.
The modal testing uses the outward conormal of SZ16 L2257–2266. -/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal ContDiff Topology Interval

noncomputable section

namespace BoundaryLayers

private abbrev halfMeasure : Measure ℝ := volume.restrict (Ioi 0)

private theorem normalInner {d m : ℕ} (b n : Point d) (u v : PhaseVec (Fin m)) :
    inner ℂ (phaseNormal b u) (phaseNormal n v) =
      (inner ℝ b n : ℂ) * inner ℂ u v := by
  classical
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  change (∑ i : Fin d × Fin m, ((n i.1 : ℂ) * v i.2) * star ((b i.1 : ℂ) * u i.2)) =
      (↑(∑ i : Fin d, n i * star (b i)) : ℂ) * ∑ j : Fin m, v j * star (u j)
  rw [Fintype.sum_prod_type, Complex.ofReal_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp [star_mul]
  ring

private theorem normalNorm {d m : ℕ} (b : Point d) (u : PhaseVec (Fin m)) :
    ‖phaseNormal b u‖ ^ 2 = ‖b‖ ^ 2 * ‖u‖ ^ 2 := by
  rw [← @inner_self_eq_norm_sq ℂ, normalInner, real_inner_self_eq_norm_sq,
    RCLike.re_eq_complex_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]

private theorem modalSquare {d m : ℕ} (n l : Point d) (hn : ‖n‖ = 1)
    (u v : PhaseVec (Fin m)) :
    ‖Complex.I • phaseNormal l u - phaseNormal n v‖ ^ 2 =
      ‖project n l‖ ^ 2 * ‖u‖ ^ 2 +
        ‖v - ((inner ℝ n l : ℝ) : ℂ) • Complex.I • u‖ ^ 2 := by
  let a := inner ℝ n l
  let b := project n l
  have hb : inner ℝ b n = 0 := by
    rw [real_inner_comm]
    simp [b, project, inner_sub_right, inner_smul_right, hn]
  have he : Complex.I • phaseNormal l u - phaseNormal n v =
      phaseNormal b (Complex.I • u) +
        phaseNormal n (- (v - (a : ℂ) • Complex.I • u)) := by
    ext i
    simp [phaseNormal, b, project, a, Complex.ofReal_sub,
      Complex.ofReal_mul, smul_smul]
    ring
  rw [he, @norm_add_sq ℂ, normalNorm,
    normalNorm, hn, one_pow, one_mul, norm_neg, norm_smul, Complex.norm_I, one_mul]
  simp [normalInner, hb, b, a]

/-- The small-slice argument from BoundaryLayers/Proofs/Lift/TailEnergy/TailAux.lean. -/
private theorem smallValue {f : ℝ → ℝ} (hf : Integrable f halfMeasure)
    {ε : ℝ} (hε : 0 < ε) : ∃ t > 0, f t < ε := by
  by_contra! h
  have hi : Integrable (fun _ : ℝ => ε) halfMeasure :=
    hf.mono' aestronglyMeasurable_const (by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi]
        with t ht
      exact (abs_of_pos hε).trans_le (h t ht))
  have hm := (integrable_const_iff_isFiniteMeasure hε.ne').mp hi
  exact hm.measure_univ_lt_top.ne (by rw [Measure.restrict_apply_univ, Real.volume_Ioi])

private theorem realInnerPhase {ι : Type} [Fintype ι] (u v : PhaseVec ι) :
    inner ℝ u v = (inner ℂ u v).re := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rfl

private theorem traceFromDifferential {g g' e : ℝ → ℝ}
    (hg : Integrable g halfMeasure) (he : Integrable e halfMeasure)
    (he0 : ∀ t, 0 ≤ e t)
    (hd : ∀ t ≥ 0, HasDerivAt g (g' t) t)
    (hc : ContinuousOn g' (Ici 0))
    (hb : ∀ t ≥ 0, -g' t ≤ e t) :
    g 0 ≤ ∫ t, e t ∂halfMeasure := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨T, hT, hsmall⟩ := smallValue hg hε
  have hci : IntervalIntegrable g' volume 0 T :=
    (hc.mono (fun t (ht : t ∈ Icc 0 T) => ht.1)).intervalIntegrable_of_Icc hT.le
  have hei : IntegrableOn e (Ioc 0 T) := (show IntegrableOn e (Ioi 0) (volume : Measure ℝ) from he).mono_set (fun t ht => ht.1)
  have hcalc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hd t ((Set.uIcc_of_le hT.le ▸ ht).1)) hci
  have hle : (∫ t in Ioc 0 T, -g' t) ≤ ∫ t in Ioc 0 T, e t :=
    integral_mono_ae (hci.1.neg) hei (by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc]
        with t ht using hb t ht.1.le)
  rw [← intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_neg, hcalc] at hle
  have hrest : (∫ t in Ioc 0 T, e t) ≤ ∫ t, e t ∂halfMeasure :=
    integral_mono_measure (Measure.restrict_mono (fun t ht => ht.1) le_rfl)
      (ae_of_all _ he0) he
  linarith

/-- The imaginary depth frequency contributes zero to the derivative of the squared norm. -/
private theorem modalTrace {d m : ℕ} (n l : Point d) (hn : ‖n‖ = 1)
    (u : ℝ → PhaseVec (Fin m)) (hu : SmoothNear (Ici 0) u)
    (e : ℝ → PhaseGrad d m) (he : MemLp e 2 halfMeasure)
    (heq : ∀ t ≥ 0, e t = Complex.I • phaseNormal l (u t) - phaseNormal n (deriv u t)) :
    (0 < ‖project n l‖ → MemLp u 2 halfMeasure) ∧
      ‖project n l‖ * ‖u 0‖ ^ 2 ≤ ∫ t, ‖e t‖ ^ 2 ∂halfMeasure := by
  let p := ‖project n l‖
  let a := inner ℝ n l
  obtain ⟨O, hO, hsub, hs⟩ := hu
  have hAt t (ht : 0 ≤ t) : ContDiffAt ℝ ∞ u t :=
    hs.contDiffAt (hO.mem_nhds (hsub ht))
  have hMeas : AEStronglyMeasurable u halfMeasure :=
    ContinuousOn.aestronglyMeasurable
      (hs.continuousOn.mono (show Ioi 0 ⊆ O from fun t ht => hsub ht.le)) measurableSet_Ioi
  have hSq t (ht : 0 ≤ t) : ‖e t‖ ^ 2 =
      p ^ 2 * ‖u t‖ ^ 2 + ‖deriv u t - (a : ℂ) • Complex.I • u t‖ ^ 2 := by
    rw [heq t ht, modalSquare n l hn]
  have hLp (hp : 0 < p) : MemLp u 2 halfMeasure := by
    apply (he.const_smul p⁻¹).mono hMeas
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi]
      with t ht
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), ← div_eq_inv_mul,
      le_div_iff₀ hp]
    nlinarith [hSq t ht.le, sq_nonneg ‖deriv u t - (a : ℂ) • Complex.I • u t‖,
      sq_nonneg (p * ‖u t‖ - ‖e t‖), norm_nonneg (u t), norm_nonneg (e t)]
  refine ⟨hLp, ?_⟩
  by_cases hp : 0 < p
  · have hInt := (hLp hp).integrable_norm_pow (p := 2) (by decide)
    have hE := he.integrable_norm_pow (p := 2) (by decide)
    let g := fun t => p * ‖u t‖ ^ 2
    have hg t (ht : 0 ≤ t) :
        HasDerivAt g (p * (2 * (inner ℂ (u t) (deriv u t)).re)) t := by
      have hd := ((hAt t ht).differentiableAt (by simp)).hasDerivAt.norm_sq
      rw [realInnerPhase] at hd
      exact hd.const_mul p
    have hderBound t (ht : 0 ≤ t) :
        -(p * (2 * (inner ℂ (u t) (deriv u t)).re)) ≤ ‖e t‖ ^ 2 := by
      let z := deriv u t - (a : ℂ) • Complex.I • u t
      have hz : (inner ℂ (u t) z).re = (inner ℂ (u t) (deriv u t)).re := by
        rw [show z = deriv u t - ((a : ℂ) * Complex.I) • u t by simp [z, mul_smul],
          inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
        simp [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow]
      have hb := re_inner_le_norm (𝕜 := ℂ) (u t) (-z)
      rw [inner_neg_right, norm_neg] at hb
      change -(inner ℂ (u t) z).re ≤ ‖u t‖ * ‖z‖ at hb
      rw [hz] at hb
      nlinarith [hSq t ht, sq_nonneg (p * ‖u t‖ - ‖z‖),
        mul_le_mul_of_nonneg_left hb (show 0 ≤ 2 * p by positivity)]
    have hd : ContinuousOn (deriv u) (Ici 0) :=
      (hs.deriv_of_isOpen (m := ∞) hO (by simp)).continuousOn.mono hsub
    have hc : ContinuousOn u (Ici 0) := hs.continuousOn.mono hsub
    have hgc : ContinuousOn (fun t => p * (2 * (inner ℂ (u t) (deriv u t)).re)) (Ici 0) :=
      continuousOn_const.mul (continuousOn_const.mul
        (Complex.continuous_re.comp_continuousOn (hc.inner hd)))
    exact traceFromDifferential (hInt.const_mul p) hE (fun _ => sq_nonneg _) hg hgc hderBound
  · have hp0 : p = 0 := le_antisymm (le_of_not_gt hp) (norm_nonneg _)
    rw [show ‖project n l‖ = 0 from hp0, zero_mul]
    exact integral_nonneg fun t => sq_nonneg ‖e t‖

/-- A single exponentially decaying test, also valid at zero projected frequency. -/
private theorem modeExtension {d m : ℕ} (n l : Point d) (hn : ‖n‖ = 1)
    (f : PhaseVec (Fin m)) :
    ∃ w : ℝ → PhaseVec (Fin m), ContDiff ℝ ∞ w ∧ w 0 = f ∧
      (0 < ‖project n l‖ → MemLp w 2 halfMeasure) ∧
      let D := fun t => Complex.I • phaseNormal l (w t) - phaseNormal n (deriv w t)
      MemLp D 2 halfMeasure ∧
      (∫ t, ‖D t‖ ^ 2 ∂halfMeasure) = ‖project n l‖ * ‖f‖ ^ 2 := by
  let p := ‖project n l‖
  let a := inner ℝ n l
  let c : ℂ := (a : ℂ) * Complex.I - p
  let w : ℝ → PhaseVec (Fin m) := fun t => Complex.exp (c * (t : ℂ)) • f
  have hs : ContDiff ℝ ∞ w := by
    exact ((Complex.contDiff_exp.comp
      (contDiff_const.mul Complex.ofRealCLM.contDiff)).smul contDiff_const)
  have hw' t : deriv w t = c • w t := by
    have hd : HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)))
        (Complex.exp (c * (t : ℂ)) * c) t := by
      have h₁ : HasDerivAt (fun z : ℂ => Complex.exp (c * z))
          (Complex.exp (c * (t : ℂ)) * c) (t : ℂ) := by
        simpa using ((hasDerivAt_id (t : ℂ)).const_mul c).cexp
      exact h₁.comp_ofReal
    simpa [w, mul_comm, mul_smul] using (hd.smul_const f).deriv
  have hnorm t : ‖w t‖ ^ 2 = ‖f‖ ^ 2 * Real.exp (-2 * p * t) := by
    rw [show ‖w t‖ = Real.exp (-p * t) * ‖f‖ by
      simp [w, norm_smul, Complex.norm_exp, c, Complex.mul_re],
      mul_pow, ← Real.exp_nat_mul]
    rw [mul_comm]
    congr 2
    ring
  let D := fun t => Complex.I • phaseNormal l (w t) - phaseNormal n (deriv w t)
  have hDm : AEStronglyMeasurable D halfMeasure := by
    have hN (b : Point d) : Continuous (phaseNormal (m := m) b) := by
      exact (PiLp.continuous_toLp 2 _).comp (continuous_pi_iff.mpr
        (fun i : Fin d × Fin m => continuous_const.mul ((EuclideanSpace.proj i.2).continuous)))
    have hwc : Continuous (fun t => phaseNormal l (w t)) := (hN l).comp hs.continuous
    have hwd : Continuous (fun t => phaseNormal n (deriv w t)) :=
      (hN n).comp (contDiff_infty_iff_deriv.mp hs).2.continuous
    exact ((hwc.const_smul Complex.I).sub hwd).aestronglyMeasurable
  have hD t : ‖D t‖ ^ 2 = (2 * p ^ 2 * ‖f‖ ^ 2) * Real.exp (-2 * p * t) := by
    have he : c • w t - (a : ℂ) • Complex.I • w t = -(p : ℂ) • w t := by
      rw [smul_smul (a : ℂ) Complex.I (w t), ← sub_smul]
      congr 1
      simp [c]
    rw [show ‖D t‖ ^ 2 = _ from modalSquare n l hn _ _, hw', he,
      norm_smul (-(p : ℂ)) (w t), norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), mul_pow, hnorm]
    ring
  refine ⟨w, hs, by simp [w], ?_, ?_, ?_⟩
  · intro hp
    apply (integrable_norm_rpow_iff hs.continuous.aestronglyMeasurable (by norm_num)
      (by norm_num)).mp
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, hnorm]
    exact (integrableOn_exp_mul_Ioi (a := -2 * p) (by linarith) 0).const_mul _
  · apply (integrable_norm_rpow_iff hDm (by norm_num) (by norm_num)).mp
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, hD]
    by_cases hp : 0 < p
    · exact (integrableOn_exp_mul_Ioi (a := -2 * p) (by linarith) 0).const_mul _
    · have hp0 : p = 0 := le_antisymm (le_of_not_gt hp) (norm_nonneg _)
      simp [hp0]
  · change (∫ t, ‖D t‖ ^ 2 ∂halfMeasure) = p * ‖f‖ ^ 2
    simp only [hD, integral_const_mul]
    by_cases hp : 0 < p
    · rw [integral_exp_mul_Ioi (by linarith : -2 * p < 0) 0]
      simp
      field_simp
    · have hp0 : p = 0 := le_antisymm (le_of_not_gt hp) (norm_nonneg _)
      simp [hp0]

private theorem normSum {d : ℕ} {F : Type} [NormedAddCommGroup F]
    (x : PhaseSeq d F) : HasSum (fun k => ‖x k‖ ^ 2) (‖x‖ ^ 2) := by
  simpa [Real.rpow_two] using lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x

private theorem evalMem {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {x : ℝ → PhaseSeq d F} (hx : MemLp x 2 halfMeasure) (k : PhaseMode d) :
    MemLp (fun t => x t k) 2 halfMeasure :=
  (lp.evalCLM ℂ (fun _ : PhaseMode d => F) 2 k).comp_memLp' hx

private theorem depthSum {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {x : ℝ → PhaseSeq d F} (hx : MemLp x 2 halfMeasure) :
    HasSum (fun k => ∫ t, ‖x t k‖ ^ 2 ∂halfMeasure) (∫ t, ‖x t‖ ^ 2 ∂halfMeasure) := by
  refine hasSum_integral_of_dominated_convergence (fun k t => ‖x t k‖ ^ 2)
    (fun k => ((evalMem hx k).integrable_norm_pow (p := 2) (by decide)).aestronglyMeasurable) ?_
    (ae_of_all _ fun t => (normSum (x t)).summable) ?_ (ae_of_all _ fun t => normSum (x t))
  · intro k
    exact ae_of_all _ fun t => Real.norm_of_nonneg (sq_nonneg ‖x t k‖) |>.le
  · simp_rw [(normSum (x _)).tsum_eq]
    exact hx.integrable_norm_pow (p := 2) (by decide)

private theorem pairSum {d : ℕ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {x y : ℝ → PhaseSeq d F} (hx : MemLp x 2 halfMeasure) (hy : MemLp y 2 halfMeasure) :
    HasSum (fun k => ∫ t, inner ℂ (x t k) (y t k) ∂halfMeasure)
      (∫ t, inner ℂ (x t) (y t) ∂halfMeasure) := by
  let b := fun k t => ‖x t k‖ ^ 2 + ‖y t k‖ ^ 2
  have hb t : HasSum (fun k => b k t) (‖x t‖ ^ 2 + ‖y t‖ ^ 2) :=
    (normSum (x t)).add (normSum (y t))
  refine hasSum_integral_of_dominated_convergence b
    (fun k => (evalMem hx k).aestronglyMeasurable.inner (evalMem hy k).aestronglyMeasurable)
    (fun k => ae_of_all _ fun t => (norm_inner_le_norm _ _).trans ?_)
    (ae_of_all _ fun t => (hb t).summable) ?_
    (ae_of_all _ fun t => lp.hasSum_inner (x t) (y t))
  · dsimp [b]
    nlinarith [sq_nonneg (‖x t k‖ - ‖y t k‖)]
  · simp_rw [(hb _).tsum_eq]
    exact (hx.integrable_norm_pow (p := 2) (by decide)).add
      (hy.integrable_norm_pow (p := 2) (by decide))

private theorem integralPairLE {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {q e : ℝ → F} (hq : MemLp q 2 halfMeasure) (he : MemLp e 2 halfMeasure) :
    ‖∫ t, inner ℂ (q t) (e t) ∂halfMeasure‖ ≤
      Real.sqrt (∫ t, ‖q t‖ ^ 2 ∂halfMeasure) *
        Real.sqrt (∫ t, ‖e t‖ ^ 2 ∂halfMeasure) := by
  have hmul : Integrable (fun t => ‖q t‖ * ‖e t‖) halfMeasure :=
    hq.norm.integrable_mul he.norm
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg
    Real.HolderConjugate.two_two
    (ae_of_all _ fun t => norm_nonneg (q t)) (ae_of_all _ fun t => norm_nonneg (e t))
    (show MemLp (fun t => ‖q t‖) (ENNReal.ofReal 2) halfMeasure by simpa using hq.norm)
    (show MemLp (fun t => ‖e t‖) (ENNReal.ofReal 2) halfMeasure by simpa using he.norm)
  norm_num [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  have hInt : Integrable (fun t => inner ℂ (q t) (e t)) halfMeasure := hmul.mono' (hq.aestronglyMeasurable.inner he.aestronglyMeasurable)
    (ae_of_all _ fun t => norm_inner_le_norm _ _)
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono hInt.norm hmul (fun t => norm_inner_le_norm _ _)).trans h)

private theorem summedPairLE {ι : Type} {z : ι → ℂ} {a b : ι → ℝ}
    {Z : ℂ} {A B : ℝ} (hz : HasSum z Z) (ha : HasSum a A) (hb : HasSum b B)
    (ha0 : ∀ k, 0 ≤ a k) (hb0 : ∀ k, 0 ≤ b k)
    (hle : ∀ k, ‖z k‖ ≤ Real.sqrt (a k) * Real.sqrt (b k)) :
    ‖Z‖ ≤ Real.sqrt A * Real.sqrt B := by
  have h := hz.norm
  apply le_of_tendsto' h
  intro S
  calc
    ‖∑ k ∈ S, z k‖ ≤ ∑ k ∈ S, ‖z k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ S, Real.sqrt (a k) * Real.sqrt (b k) :=
      Finset.sum_le_sum fun k _ => hle k
    _ ≤ Real.sqrt (∑ k ∈ S, a k) * Real.sqrt (∑ k ∈ S, b k) := by
      simpa only [Real.sq_sqrt (ha0 _), Real.sq_sqrt (hb0 _)] using
        Real.sum_mul_le_sqrt_mul_sqrt S (fun k => Real.sqrt (a k)) (fun k => Real.sqrt (b k))
    _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt (ha.summable.sum_le_tsum S (fun k _ => ha0 k) |>.trans_eq ha.tsum_eq))
      (Real.sqrt_le_sqrt (hb.summable.sum_le_tsum S (fun k _ => hb0 k) |>.trans_eq hb.tsum_eq))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

private theorem phaseP_pos {d : ℕ} {n : Point d} (hn : Diophantine n)
    {k : PhaseMode d} (hk : k ≠ 0) : 0 < phaseP n k := by
  obtain ⟨κ, hκ, hd⟩ := hn.2
  have hl : lattice k ≠ 0 := by
    intro h
    apply hk
    funext i
    exact Int.cast_eq_zero.mp (congrArg (fun x : Point d => x i) h)
  have hp := (mul_pos hκ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hl) _)).trans_le (hd k hk)
  have he : project n (phaseFreq k) = (2 * Real.pi) • project n (lattice k) := by
    simp [project, phaseFreq, inner_smul_right, smul_sub, smul_smul, mul_comm]
  rw [phaseP, he, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  positivity

/-- Green testing with the actual mode and with the extension gives the same face pairing. -/
private theorem modalEstimates (moving : PhaseMovingCalculus.Stmt) (green : PhaseModalGreen.Stmt)
    {d m : ℕ} {A : Coeff d m} {n : Point d} {v : LiftFunction d m}
    (hA : SmoothCoefficients A) (hn : Diophantine n) (hv : LiftClass n v)
    (heq : LiftEquation A n v) (k : PhaseMode d)
    (he : MemLp (fun t => phaseE n v t k) 2 halfMeasure)
    (hq : MemLp (fun t => phaseQ A n v t k) 2 halfMeasure) :
    let p := phaseP n k
    let f := phaseU n v 0 k
    let h := phaseSlice (traceFlux A n v) k
    let e2 := ∫ t, ‖phaseE n v t k‖ ^ 2 ∂halfMeasure
    let q2 := ∫ t, ‖phaseQ A n v t k‖ ^ 2 ∂halfMeasure
    let z := ∫ t, inner ℂ (phaseQ A n v t k) (phaseE n v t k) ∂halfMeasure
    p * ‖f‖ ^ 2 ≤ e2 ∧
      ‖z‖ ≤ Real.sqrt q2 * Real.sqrt (p * ‖f‖ ^ 2) ∧
      ‖z‖ ≤ Real.sqrt (‖h‖ ^ 2 / p) * Real.sqrt e2 := by
  dsimp
  let U := fun t => phaseU n v t k
  let Q := fun t => phaseQ A n v t k
  let E := fun t => phaseE n v t k
  let p := phaseP n k
  let f := U 0
  let h := phaseSlice (traceFlux A n v) k
  obtain ⟨hU, _, hE, _, _, hzero⟩ := moving A n v hA hn.1 hv heq k
  obtain ⟨hULp, htrace⟩ := modalTrace n (phaseFreq k) hn.1 U hU E he hE
  have hae : ∀ᵐ t ∂halfMeasure, E t =
      Complex.I • phaseNormal (phaseFreq k) (U t) - phaseNormal n (deriv U t) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi]
      with t ht using hE t ht.le
  have hgreen := green A n v hA hn hv heq k U hU
    (fun hk => hULp (phaseP_pos hn hk)) (he.ae_eq hae)
  have hZ : (∫ t, inner ℂ (Q t) (E t) ∂halfMeasure) = inner ℂ h f :=
    (integral_congr_ae (hae.mono fun t ht => congrArg (inner ℂ (Q t)) ht)).trans hgreen.2
  obtain ⟨w, hw, hw0, hwLp, hD, henergy⟩ := modeExtension n (phaseFreq k) hn.1 f
  let D := fun t => Complex.I • phaseNormal (phaseFreq k) (w t) - phaseNormal n (deriv w t)
  have hW : SmoothNear (Ici 0) w := ⟨univ, isOpen_univ, subset_univ _, hw.contDiffOn⟩
  have hG := (green A n v hA hn hv heq k w hW (fun hk => hwLp (phaseP_pos hn hk)) hD).2
  rw [hw0] at hG
  refine ⟨htrace, ?_, ?_⟩
  · change ‖∫ t, inner ℂ (Q t) (E t) ∂halfMeasure‖ ≤ _
    rw [hZ, ← hG]
    exact (integralPairLE (q := Q) (e := D) hq hD).trans_eq (by rw [henergy]; rfl)
  · change ‖∫ t, inner ℂ (Q t) (E t) ∂halfMeasure‖ ≤ _
    rw [hZ]
    by_cases hk : k = 0
    · simp [h, hzero hk]
    · have hp : 0 < p := phaseP_pos hn hk
      have hle := Real.sqrt_le_sqrt htrace
      have hform : Real.sqrt (‖h‖ ^ 2 / p) * Real.sqrt (p * ‖f‖ ^ 2) = ‖h‖ * ‖f‖ := by
        rw [← Real.sqrt_mul (by positivity), div_mul_eq_mul_div]
        rw [show ‖h‖ ^ 2 * (p * ‖f‖ ^ 2) / p = (‖h‖ * ‖f‖) ^ 2 by field_simp]
        exact Real.sqrt_sq (by positivity)
      exact (norm_inner_le_norm h f).trans (hform.ge.trans
        (mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)))

private theorem scaledModal (moving : PhaseMovingCalculus.Stmt) (green : PhaseModalGreen.Stmt)
    {d m : ℕ} {A : Coeff d m} {n : Point d} {v : LiftFunction d m}
    (hA : SmoothCoefficients A) (hn : Diophantine n) (hv : LiftClass n v)
    (heq : LiftEquation A n v) (k : PhaseMode d) (wgt : ℝ) (hwgt : 0 < wgt)
    (E Q : ℝ → PhaseGrad d m) (hE : MemLp E 2 halfMeasure) (hQ : MemLp Q 2 halfMeasure)
    (hEr : ∀ᵐ t ∂halfMeasure, E t = wgt • phaseE n v t k)
    (hQr : ∀ᵐ t ∂halfMeasure, Q t = wgt • phaseQ A n v t k) :
    let p := phaseP n k
    let f := phaseU n v 0 k
    let h := phaseSlice (traceFlux A n v) k
    let e2 := ∫ t, ‖E t‖ ^ 2 ∂halfMeasure
    let q2 := ∫ t, ‖Q t‖ ^ 2 ∂halfMeasure
    let z := ∫ t, inner ℂ (Q t) (E t) ∂halfMeasure
    p * (wgt * ‖f‖) ^ 2 ≤ e2 ∧
      ‖z‖ ≤ Real.sqrt q2 * Real.sqrt (p * (wgt * ‖f‖) ^ 2) ∧
      ‖z‖ ≤ Real.sqrt ((wgt * ‖h‖) ^ 2 / p) * Real.sqrt e2 := by
  dsimp
  have he : MemLp (fun t => phaseE n v t k) 2 halfMeasure :=
    (hE.const_smul wgt⁻¹).ae_eq (hEr.mono fun t ht => by
      rw [Pi.smul_apply, ht, smul_smul, inv_mul_cancel₀ hwgt.ne', one_smul])
  have hq : MemLp (fun t => phaseQ A n v t k) 2 halfMeasure :=
    (hQ.const_smul wgt⁻¹).ae_eq (hQr.mono fun t ht => by
      rw [Pi.smul_apply, ht, smul_smul, inv_mul_cancel₀ hwgt.ne', one_smul])
  obtain ⟨ht, hD, hN⟩ := modalEstimates moving green hA hn hv heq k he hq
  have hE2 : (∫ t, ‖E t‖ ^ 2 ∂halfMeasure) =
      wgt ^ 2 * ∫ t, ‖phaseE n v t k‖ ^ 2 ∂halfMeasure := by
    rw [← integral_const_mul]
    exact integral_congr_ae (hEr.mono fun t ht => by
      dsimp only
      rw [ht, norm_smul, Real.norm_eq_abs, abs_of_pos hwgt, mul_pow])
  have hQ2 : (∫ t, ‖Q t‖ ^ 2 ∂halfMeasure) =
      wgt ^ 2 * ∫ t, ‖phaseQ A n v t k‖ ^ 2 ∂halfMeasure := by
    rw [← integral_const_mul]
    exact integral_congr_ae (hQr.mono fun t ht => by
      dsimp only
      rw [ht, norm_smul, Real.norm_eq_abs, abs_of_pos hwgt, mul_pow])
  have hz : (∫ t, inner ℂ (Q t) (E t) ∂halfMeasure) =
      (wgt : ℂ) ^ 2 * ∫ t, inner ℂ (phaseQ A n v t k) (phaseE n v t k) ∂halfMeasure := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hEr, hQr] with t ht hs
    rw [ht, hs, RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
      inner_smul_left, inner_smul_right]
    simp
    ring
  rw [hE2, hQ2, hz, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hwgt]
  simp only [mul_pow, mul_div_assoc]
  have hroot (x : ℝ) : Real.sqrt (wgt ^ 2 * x) = wgt * Real.sqrt x := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hwgt.le]
  rw [mul_left_comm (phaseP n k) (wgt ^ 2), hroot, hroot, hroot, hroot]
  refine ⟨mul_le_mul_of_nonneg_left ht (sq_nonneg _), ?_, ?_⟩
  · convert mul_le_mul_of_nonneg_left hD (sq_nonneg wgt) using 1
    ring
  · convert mul_le_mul_of_nonneg_left hN (sq_nonneg wgt) using 1
    ring

private theorem phaseWeight_pos {d : ℕ} (eps : ℝ) (s : ℤ) (he : 0 < eps) (k : PhaseMode d) :
    0 < phaseWeight eps s k := by
  unfold phaseWeight
  positivity

private theorem fluxSummable (spectrum : PhaseSpectrumParseval.Stmt)
    {d m : ℕ} {n : Point d} (hn : Diophantine n) (s : ℤ)
    (g : Field d m) (hg : TorusSmooth g) :
    Summable (fun k => (phaseWeight 1 s k * ‖phaseSlice g k‖) ^ 2 / phaseP n k) := by
  obtain ⟨κ, hκ, hdio⟩ := hn.2
  obtain ⟨x, hx, _⟩ := (spectrum g hg).2.2 1 (s + 1) zero_lt_one
  have hα : 0 < 2 * Real.pi * κ := by positivity
  refine ((normSum x).summable.mul_left (2 * Real.pi * κ)⁻¹).of_nonneg_of_le
    (fun k => div_nonneg (sq_nonneg _) (norm_nonneg _)) ?_
  intro k
  by_cases hk : k = 0
  · subst k
    have h0 : lattice (0 : PhaseMode d) = 0 := by ext i; simp [lattice, vec]
    simp [phaseP, phaseFreq, h0, project]
    positivity
  · have hl : 0 < ‖lattice k‖ := by
      apply norm_pos_iff.mpr
      intro h
      apply hk
      funext i
      exact Int.cast_eq_zero.mp (congrArg (fun x : Point d => x i) h)
    have hp : 0 < phaseP n k := phaseP_pos hn hk
    have he : phaseP n k = (2 * Real.pi) * ‖project n (lattice k)‖ := by
      have he : project n (phaseFreq k) = (2 * Real.pi) • project n (lattice k) := by
        simp [project, phaseFreq, inner_smul_right, smul_sub, smul_smul, mul_comm]
      rw [phaseP, he, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hlow := mul_le_mul_of_nonneg_left (hdio k hk) (show 0 ≤ 2 * Real.pi by positivity)
    rw [← he, ← mul_assoc, show (-2 : ℝ) = - (2 : ℝ) by norm_num, Real.rpow_neg hl.le,
      Real.rpow_two, ← div_eq_mul_inv] at hlow
    have hp' : (2 * Real.pi * κ) ≤ phaseP n k * ‖lattice k‖ ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hl)).mp hlow
    have hwt : phaseWeight 1 (s + 1) k = phaseWeight 1 s k * (1 + ‖lattice k‖) := by
      simp [phaseWeight, zpow_add₀ (show 1 + ‖lattice k‖ ≠ 0 by positivity)]
    rw [hx k, norm_smul, Real.norm_eq_abs, abs_of_pos (phaseWeight_pos 1 (s + 1) zero_lt_one k),
      hwt]
    apply (div_le_iff₀ hp).mpr
    rw [mul_assoc]
    apply (le_inv_mul_iff₀ hα).mpr -- remove inverse after multiplying both sides
    have hb : ‖lattice k‖ ^ 2 ≤ (1 + ‖lattice k‖) ^ 2 := by nlinarith [norm_nonneg (lattice k)]
    have hc := hp'.trans (mul_le_mul_of_nonneg_left hb hp.le)
    calc
      _ ≤ (phaseWeight 1 s k * ‖phaseSlice g k‖) ^ 2 *
          (phaseP n k * (1 + ‖lattice k‖) ^ 2) := by
        convert mul_le_mul_of_nonneg_left hc (sq_nonneg (phaseWeight 1 s k * ‖phaseSlice g k‖)) using 1
        ring
      _ = _ := by ring

private theorem gradientSliceSmooth {d m : ℕ} {n : Point d} {v : LiftFunction d m}
    (hv : LiftClass n v) {t : ℝ} (ht : 0 ≤ t) :
    TorusSmooth (fun y => vec fun a : Fin d × Fin m =>
      liftDeriv n a.1 v (y + t • n, t) a.2) := by
  have h i := TailAux.sliceSmooth
    (TailAux.nearDirection hv.1 (project n (basis i), -n i))
    (TailAux.directionPeriodic hv.1 hv.2.1 (project n (basis i), -n i)) ht
  refine ⟨(contDiff_piLp 2).mpr ?_, ?_⟩
  · intro a
    have hg := (h a.1).1.comp (contDiff_id.add (contDiff_const (c := t • n)))
    exact ((contDiff_piLp 2).mp hg a.2)
  · intro y k
    ext a
    change liftDeriv n a.1 v (y + lattice k + t • n, t) a.2 =
      liftDeriv n a.1 v (y + t • n, t) a.2
    rw [add_right_comm y (lattice k) (t • n)]
    exact congrArg (fun x : Value m => x a.2) ((h a.1).2 (y + t • n) k)

private theorem weightedFluxEq (action : PhaseKernelAction.Stmt)
    {d m : ℕ} {A : Coeff d m} {n : Point d} {v : LiftFunction d m}
    (hA : SmoothCoefficients A) (hv : LiftClass n v)
    {eps : ℝ} {s : ℤ} (heps : 0 < eps)
    {L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)}
    (hL : PhaseKernelRep A eps s L)
    {t : ℝ} (ht : 0 ≤ t) (E Q : PhaseSeq d (PhaseGrad d m))
    (hE : PhaseRep eps s (phaseE n v t) E) (hQ : PhaseRep eps s (phaseQ A n v t) Q) :
    Q = L E := by
  let e := fun y => vec fun a : Fin d × Fin m => liftDeriv n a.1 v (y + t • n, t) a.2
  have hEq : (fun y => vec fun a : Fin d × Fin m => liftFlux A n v a.1 (y + t • n, t) a.2) =
      actOnGradient A e := by
    funext y
    ext a
    simp [actOnGradient, liftFlux, e, vec]
  have h := action A eps s hA heps L hL e (gradientSliceSmooth hv ht) E hE
  apply Subtype.ext
  funext k
  rw [hQ k, h k]
  change phaseWeight eps s k • phaseSlice (fun y => vec fun a : Fin d × Fin m => liftFlux A n v a.1 (y + t • n, t) a.2) k = _
  rw [hEq]

private theorem rootSumLE {ι : Type} {a b : ι → ℝ} (ha : Summable a) (hb : Summable b)
    (C : ℝ) (hC : 0 ≤ C) (hle : ∀ k, a k ≤ C ^ 2 * b k) :
    Real.sqrt (∑' k, a k) ≤ C * Real.sqrt (∑' k, b k) := by
  have h := Real.sqrt_le_sqrt (ha.tsum_le_tsum hle (hb.mul_left (C ^ 2)))
  rwa [tsum_mul_left, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC] at h

/-- Sum the two modal bounds and use accretivity in the weighted Hilbert space. -/
private theorem energyFromPairs {d : ℕ} {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (ell K : ℝ) (hell : 0 < ell) (hK : 0 < K)
    (L : PhaseSeq d F →L[ℂ] PhaseSeq d F) (hL : PhaseAccretive (ell / 2) K L)
    (E Q : ℝ → PhaseSeq d F) (hE : MemLp E 2 halfMeasure) (hQ : MemLp Q 2 halfMeasure)
    (hQE : ∀ᵐ t ∂halfMeasure, Q t = L (E t))
    (a b : PhaseMode d → ℝ) (ha : Summable a) (hb : Summable b)
    (ha0 : ∀ k, 0 ≤ a k) (hb0 : ∀ k, 0 ≤ b k)
    (hD : ∀ k, ‖∫ t, inner ℂ (Q t k) (E t k) ∂halfMeasure‖ ≤
      Real.sqrt (∫ t, ‖Q t k‖ ^ 2 ∂halfMeasure) * Real.sqrt (a k))
    (hN : ∀ k, ‖∫ t, inner ℂ (Q t k) (E t k) ∂halfMeasure‖ ≤
      Real.sqrt (b k) * Real.sqrt (∫ t, ‖E t k‖ ^ 2 ∂halfMeasure)) :
    normLp 2 halfMeasure E ≤ (2 * K / ell) * Real.sqrt (∑' k, a k) ∧
      normLp 2 halfMeasure E ≤ (2 / ell) * Real.sqrt (∑' k, b k) := by
  let X := normLp 2 halfMeasure E
  let Y := normLp 2 halfMeasure Q
  have hX : 0 ≤ X := lpNorm_nonneg
  have hY : 0 ≤ Y := lpNorm_nonneg
  have hX2 : X ^ 2 = ∫ t, ‖E t‖ ^ 2 ∂halfMeasure := TailAux.normLpTwoSq hE
  have hY2 : Y ^ 2 = ∫ t, ‖Q t‖ ^ 2 ∂halfMeasure := TailAux.normLpTwoSq hQ
  let Z := ∫ t, inner ℂ (Q t) (E t) ∂halfMeasure
  have hInt : Integrable (fun t => inner ℂ (Q t) (E t)) halfMeasure :=
    (hQ.norm.integrable_mul hE.norm).mono'
      (hQ.aestronglyMeasurable.inner hE.aestronglyMeasurable)
      (ae_of_all _ fun t => norm_inner_le_norm _ _)
  have hLow : (ell / 2) * X ^ 2 ≤ ‖Z‖ := by
    rw [hX2, ← integral_const_mul]
    apply le_trans _ (Complex.re_le_norm Z)
    change _ ≤ (∫ t, inner ℂ (Q t) (E t) ∂halfMeasure).re
    change _ ≤ RCLike.re (K := ℂ) (∫ t, inner ℂ (Q t) (E t) ∂halfMeasure)
    rw [← integral_re hInt]
    refine integral_mono_ae ((hE.integrable_norm_pow (p := 2) (by decide)).const_mul _)
      hInt.re ?_
    filter_upwards [hQE] with t ht
    rw [ht, inner_re_symm (𝕜 := ℂ) (L (E t)) (E t), RCLike.re_eq_complex_re]
    exact hL.2 (E t)
  have hYle : Y ≤ K * X := by
    have hle : Y ^ 2 ≤ K ^ 2 * X ^ 2 := by
      rw [hY2, hX2, ← integral_const_mul]
      refine integral_mono_ae (hQ.integrable_norm_pow (p := 2) (by decide))
        ((hE.integrable_norm_pow (p := 2) (by decide)).const_mul _) ?_
      filter_upwards [hQE] with t ht
      rw [ht, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((L.le_opNorm (E t)).trans
        (mul_le_mul_of_nonneg_right hL.1 (norm_nonneg _))) 2
    rw [← mul_pow] at hle
    exact (sq_le_sq₀ hY (mul_nonneg hK.le hX)).mp hle
  have hZD := summedPairLE (pairSum hQ hE) (depthSum hQ) ha.hasSum
    (fun k => integral_nonneg fun t => sq_nonneg ‖Q t k‖) ha0 hD
  have hZN := summedPairLE (pairSum hQ hE) hb.hasSum (depthSum hE) hb0
    (fun k => integral_nonneg fun t => sq_nonneg ‖E t k‖) hN
  rw [← hY2, Real.sqrt_sq hY] at hZD
  rw [← hX2, Real.sqrt_sq hX] at hZN
  change _ ≤ _ * Real.sqrt (∑' k, a k) ∧ _ ≤ _ * Real.sqrt (∑' k, b k)
  by_cases hX0 : X = 0
  · change X ≤ _ ∧ X ≤ _
    rw [hX0]
    constructor <;> positivity
  · have hp : 0 < X := lt_of_le_of_ne hX (Ne.symm hX0)
    have hd := hLow.trans (hZD.trans (mul_le_mul_of_nonneg_right hYle (Real.sqrt_nonneg _)))
    have hn := hLow.trans hZN
    change X ≤ _ ∧ X ≤ _
    constructor
    · calc
        X ≤ (2 * K * Real.sqrt (∑' k, a k)) / ell := (le_div_iff₀ hell).mpr (by
          apply (mul_le_mul_iff_right₀ hp).mp
          nlinarith [hd])
        _ = _ := by ring
    · calc
        X ≤ (2 * Real.sqrt (∑' k, b k)) / ell := (le_div_iff₀ hell).mpr (by
          apply (mul_le_mul_iff_right₀ hp).mp
          nlinarith [hn])
        _ = _ := by ring

private theorem modeWeightSq {F : Type} [NormedAddCommGroup F]
    {c x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ c * y) (v : F) :
    (x * ‖v‖) ^ 2 ≤ c ^ 2 * (y * ‖v‖) ^ 2 := by
  calc
    _ ≤ (c * y * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hx (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hxy (norm_nonneg _)) 2
    _ = _ := by ring

private theorem repNorm {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : ℤ) (u : PhaseMode d → F) (x : PhaseSeq d F) (hx : PhaseRep 1 s u x) :
    ‖x‖ = phaseNorm s u := by
  unfold phaseNorm
  have h := (normSum x).tsum_eq
  have hw k : ‖x k‖ = phaseWeight 1 s k * ‖u k‖ := by
    rw [hx k, norm_smul, Real.norm_eq_abs, abs_of_pos (phaseWeight_pos 1 s zero_lt_one k)]
  simp_rw [hw] at h
  rw [h, Real.sqrt_sq (norm_nonneg _)]

private theorem compareSpectra {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {eps : ℝ} {s : ℤ} {C : ℝ} (heps : 0 < eps) (hC : 0 ≤ C)
    (hw : ∀ k : PhaseMode d, phaseWeight 1 s k ≤ C * phaseWeight eps s k)
    (u : PhaseMode d → F) (x y : PhaseSeq d F)
    (hx : PhaseRep 1 s u x) (hy : PhaseRep eps s u y) :
    ‖x‖ ≤ C * ‖y‖ := by
  have h := rootSumLE (normSum x).summable (normSum y).summable C hC (fun k => by
    rw [hx k, hy k, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (phaseWeight_pos 1 s zero_lt_one k), abs_of_pos (phaseWeight_pos eps s heps k)]
    exact modeWeightSq (phaseWeight_pos 1 s zero_lt_one k).le (hw k) (u k))
  simpa [(normSum x).tsum_eq, (normSum y).tsum_eq, Real.sqrt_sq (norm_nonneg x),
    Real.sqrt_sq (norm_nonneg y)] using h

private theorem compareDepth {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y : ℝ → PhaseSeq d F} (hx : MemLp x 2 halfMeasure) (hy : MemLp y 2 halfMeasure)
    {C : ℝ} (hC : 0 ≤ C) (hle : ∀ᵐ t ∂halfMeasure, ‖x t‖ ≤ C * ‖y t‖) :
    normLp 2 halfMeasure x ≤ C * normLp 2 halfMeasure y := by
  have h : normLp 2 halfMeasure x ^ 2 ≤ C ^ 2 * normLp 2 halfMeasure y ^ 2 := by
    rw [TailAux.normLpTwoSq hx, TailAux.normLpTwoSq hy, ← integral_const_mul]
    apply integral_mono_ae (hx.integrable_norm_pow (p := 2) (by decide))
      ((hy.integrable_norm_pow (p := 2) (by decide)).const_mul _)
    filter_upwards [hle] with t ht
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ht 2
  rw [← mul_pow] at h
  exact (sq_le_sq₀ lpNorm_nonneg (mul_nonneg hC lpNorm_nonneg)).mp h

/-- NOTE §3. The signed weighted trace and conormal energy estimates. -/
public theorem PhaseEnergyCore.of_inputs (operator : PhaseWeightedOperator.Stmt)
    (depth : PhaseDepthSpectra.Stmt) (action : PhaseKernelAction.Stmt)
    (spectrum : PhaseSpectrumParseval.Stmt) (weights : PhaseWeightFacts.Stmt)
    (moving : PhaseMovingCalculus.Stmt) (green : PhaseModalGreen.Stmt)
    (face : PhaseFaceJet.Stmt) : PhaseEnergyCore.Stmt := by
  intro d s hd
  obtain ⟨r, hoperator⟩ := operator d s
  refine ⟨r, ?_⟩
  intro m ell M hm hell hM
  obtain ⟨K, hK, eps, heps, heps1, hOp⟩ := hoperator m ell M hell hM
  obtain ⟨_, _, hweights⟩ := weights d
  obtain ⟨W, hW, hw⟩ := hweights s eps heps heps1
  have hW0 : 0 ≤ W := by linarith
  let C := W ^ 2 * (2 * (K + 1) / ell)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro A hA hEll hB n v hn hv heq
  obtain ⟨L, hL, hkernel⟩ := hOp A hEll hA hB eps heps le_rfl
  obtain ⟨E, Q, _, _, hE, hQ, hRep, _⟩ :=
    depth A n v hd hm hA ⟨ell, hell, hEll⟩ hn hv heq eps s heps
  obtain ⟨E1, _, _, _, hE1, _, hRep1, _⟩ :=
    depth A n v hd hm hA ⟨ell, hell, hEll⟩ hn hv heq 1 s zero_lt_one
  have hE := hE.restrict (s := Ioi (0 : ℝ))
  have hQ := hQ.restrict (s := Ioi (0 : ℝ))
  have hE1 := hE1.restrict (s := Ioi (0 : ℝ))
  let f := phaseU n v 0
  let h := phaseSlice (traceFlux A n v)
  let a := fun k => phaseP n k * (phaseWeight eps s k * ‖f k‖) ^ 2
  let b := fun k => (phaseWeight eps s k * ‖h k‖) ^ 2 / phaseP n k
  let a1 := fun k => phaseP n k * (phaseWeight 1 s k * ‖f k‖) ^ 2
  let b1 := fun k => (phaseWeight 1 s k * ‖h k‖) ^ 2 / phaseP n k
  have hpos : ∀ᵐ t ∂halfMeasure, 0 < t :=
    ae_restrict_mem measurableSet_Ioi
  have hQE : ∀ᵐ t ∂halfMeasure, Q t = L (E t) :=
    hpos.mono fun t ht => weightedFluxEq action hA hv heps hkernel ht.le
      (E t) (Q t) (hRep t ht).1 (hRep t ht).2
  have hmodal k := scaledModal moving green hA hn hv heq k (phaseWeight eps s k) (hw k).1
    (fun t => E t k) (fun t => Q t k) (evalMem hE k) (evalMem hQ k)
    (hpos.mono fun t ht => (hRep t ht).1 k) (hpos.mono fun t ht => (hRep t ht).2 k)
  have ha0 k : 0 ≤ a k := mul_nonneg (norm_nonneg _) (sq_nonneg _)
  have hb0 k : 0 ≤ b k := div_nonneg (sq_nonneg _) (norm_nonneg _)
  have ha10 k : 0 ≤ a1 k := mul_nonneg (norm_nonneg _) (sq_nonneg _)
  have ha : Summable a := (depthSum hE).summable.of_nonneg_of_le ha0 (fun k => (hmodal k).1)
  have ha1le k : a1 k ≤ W ^ 2 * a k := by
    dsimp [a1, a]
    convert mul_le_mul_of_nonneg_left
      (modeWeightSq (phaseWeight_pos 1 s zero_lt_one k).le (hw k).2.2 (f k))
      (show 0 ≤ phaseP n k from norm_nonneg _) using 1
    ring
  have ha1 : Summable a1 := (ha.mul_left (W ^ 2)).of_nonneg_of_le ha10 ha1le
  have hb1 : Summable b1 := fluxSummable spectrum hn s (traceFlux A n v) (face A n v hA hv).1
  have hble k : b k ≤ W ^ 2 * b1 k := by
    dsimp [b, b1]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (modeWeightSq (hw k).1.le (hw k).2.1 (h k)) (norm_nonneg _)
  have hb : Summable b := (hb1.mul_left (W ^ 2)).of_nonneg_of_le hb0 hble
  have hale k : a k ≤ W ^ 2 * a1 k := by
    dsimp [a, a1]
    convert mul_le_mul_of_nonneg_left (modeWeightSq (hw k).1.le (hw k).2.1 (f k))
      (show 0 ≤ phaseP n k from norm_nonneg _) using 1
    ring
  have hD := rootSumLE ha ha1 W hW0 hale
  have hN := rootSumLE hb hb1 W hW0 hble
  obtain ⟨hED, hEN⟩ := energyFromPairs ell K hell hK L hL E Q hE hQ hQE a b ha hb
    ha0 hb0 (fun k => (hmodal k).2.1) (fun k => (hmodal k).2.2)
  have hComp : normLp 2 halfMeasure E1 ≤ W * normLp 2 halfMeasure E :=
    compareDepth hE1 hE hW0 (hpos.mono fun t ht =>
      compareSpectra heps hW0 (fun k => (hw k).2.2) (phaseE n v t) (E1 t) (E t)
        (hRep1 t ht).1 (hRep t ht).1)
  have hNorm : (fun t => ‖E1 t‖) =ᵐ[halfMeasure] (fun t => phaseNorm s (phaseE n v t)) :=
    hpos.mono fun t ht => repNorm s _ _ (hRep1 t ht).1
  have hMem : MemLp (fun t => phaseNorm s (phaseE n v t)) 2 halfMeasure :=
    hE1.norm.ae_eq hNorm
  have hNormEq : normLp 2 halfMeasure (fun t => phaseNorm s (phaseE n v t)) =
      normLp 2 halfMeasure E1 := by
    unfold normLp
    rw [← lpNorm_norm hE1.aestronglyMeasurable, ← toReal_eLpNorm, ← toReal_eLpNorm,
      eLpNorm_congr_ae hNorm]
  have hED' := hComp.trans (mul_le_mul_of_nonneg_left
    (hED.trans (mul_le_mul_of_nonneg_left hD (by positivity))) hW0)
  have hEN' := hComp.trans (mul_le_mul_of_nonneg_left
    (hEN.trans (mul_le_mul_of_nonneg_left hN (by positivity))) hW0)
  have h2 : exponent 2 = 2 := by norm_num [exponent]
  refine ⟨⟨by rw [h2]; exact hMem, ?_⟩, ⟨by rw [h2]; exact hMem, ?_⟩⟩
  · change normLp 2 halfMeasure _ ≤ C * Real.sqrt (∑' k, a1 k)
    rw [hNormEq]
    apply hED'.trans
    calc
      _ = W ^ 2 * (2 * K / ell) * Real.sqrt (∑' k, a1 k) := by ring
      _ ≤ _ := by
        dsimp [C]
        gcongr
        linarith
  · change normLp 2 halfMeasure _ ≤ C * Real.sqrt (∑' k, b1 k)
    rw [hNormEq]
    apply hEN'.trans
    calc
      _ = W ^ 2 * (2 / ell) * Real.sqrt (∑' k, b1 k) := by ring
      _ ≤ _ := by
        dsimp [C]
        gcongr
        linarith

end BoundaryLayers
