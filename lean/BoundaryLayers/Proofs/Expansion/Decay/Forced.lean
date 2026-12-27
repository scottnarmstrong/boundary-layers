/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Expansion.HalfSpace
public import BoundaryLayers.Proofs.Expansion.Decay.Sobolev
public import BoundaryLayers.Proofs.Expansion.Decay.Tail
import BoundaryLayers.Proofs.Expansion.JetCalculus.Conversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Zero boundary values and a source of depth `T`: the limit and the remainder. Expansion paper, Lemma 6.3. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.Decay

open BoundaryLayers.HalfSpace

variable {d m : ℕ}

/-- A smooth periodic coefficient has bounds of every order. -/
public theorem exists_coefficientBound {A : Coeff d m} (hA : SmoothCoefficients A) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ CoefficientBound k M A := by
  have hcell : cell d ⊆ Metric.closedBall (0 : Point d) d := by
    intro y hy
    rw [mem_closedBall_zero_iff]
    have h : ‖y‖ ≤ ∑ i, ‖y i‖ := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr y]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, (EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one, mul_one]
      simp
    refine h.trans ((Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun i _ => ?_).trans_eq (by simp))
    rw [Real.norm_of_nonneg (hy i).1]
    exact (hy i).2.le
  have hbounded (p : Fin (k + 1) × Fin d × Fin d × Fin m × Fin m) :
      ∃ C : ℝ, ∀ y ∈ Metric.closedBall (0 : Point d) d,
        ‖iteratedFDeriv ℝ p.1.val (fun z => A z p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) y‖ ≤ C :=
    (isCompact_closedBall _ _).exists_bound_of_continuousOn
      ((hA.2 _ _ _ _).continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
  choose C hC using hbounded
  obtain ⟨M, hM⟩ := (finite_range C).bddAbove
  refine ⟨max M 0, le_max_right _ _, fun r hr y hy i j α β => ?_⟩
  exact (hC (⟨r, by omega⟩, i, j, α, β) y (hcell hy)).trans
    ((hM (mem_range_self _)).trans (le_max_left _ _))

public theorem coefficientBound_mono {A : Coeff d m} {k k' : ℕ} {M : ℝ} (h : CoefficientBound k M A)
    (hk : k' ≤ k) : CoefficientBound k' M A := fun r hr => h r (hr.trans hk)

public theorem momentNorm_nonneg (a r : ℕ) (F : Fin d → LiftFunction d m) : 0 ≤ momentNorm a r F :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

public theorem momentNorm_mono (a : ℕ) {r r' : ℕ} (h : r ≤ r') (F : Fin d → LiftFunction d m) :
    momentNorm a r F ≤ momentNorm a r' F :=
  Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    fun _ _ _ => ENNReal.toReal_nonneg

public theorem slabSq_mono (F : Point d × ℝ → Value m) {K K' : ℕ} (h : K ≤ K') (s : ℝ) :
    slabSq F K s ≤ slabSq F K' s :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    fun _ _ _ => integral_nonneg fun _ => sq_nonneg _

public theorem smoothNear_phaseD (ν : Point d) (i : Fin d) {W : LiftFunction d m}
    (hW : SmoothNear (cylinder d) W) : SmoothNear (cylinder d) (phaseD ν i W) := by
  obtain ⟨O, hO, hsub, hs⟩ := hW
  exact ⟨O, hO, hsub, contDiffOn_dirD hO hs (basis i, -ν i)⟩

public theorem periodic_phaseD (ν : Point d) (i : Fin d) {W : LiftFunction d m}
    (hW : SmoothNear (cylinder d) W) (hp : ∀ t ≥ 0, Periodic fun y => W (y, t)) :
    ∀ t ≥ 0, Periodic fun y => phaseD ν i W (y, t) := by
  intro t ht y k
  have h := iteratedFDeriv_periodic hW hp 1 k y ht
  have h1 := congrArg (fun M => M fun _ => ((basis i, -ν i) : Point d × ℝ)) h
  simp only [iteratedFDeriv_one_apply] at h1
  unfold phaseD
  exact h1

/-- From all the weighted arithmetic-mean bounds to the Cauchy-Schwarz bound. -/
public theorem le_sqrt_mul_of_forall {I P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h : ∀ c > 0, I ≤ (c * P + Q / c) / 2) : I ≤ Real.sqrt (P * Q) := by
  have h1 : ∀ e > (0 : ℝ), I ≤ Real.sqrt ((P + e) * (Q + e)) := by
    intro e he
    have hp : 0 < Real.sqrt (P + e) := Real.sqrt_pos.2 (by linarith)
    have hq : 0 < Real.sqrt (Q + e) := Real.sqrt_pos.2 (by linarith)
    have hp2 := Real.mul_self_sqrt (show 0 ≤ P + e by linarith)
    have hq2 := Real.mul_self_sqrt (show 0 ≤ Q + e by linarith)
    refine (h _ (div_pos hq hp)).trans ?_
    rw [Real.sqrt_mul (by linarith)]
    have h2 : Real.sqrt (Q + e) / Real.sqrt (P + e) * P ≤
        Real.sqrt (P + e) * Real.sqrt (Q + e) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hp]
      have : Real.sqrt (P + e) * Real.sqrt (Q + e) * Real.sqrt (P + e) =
          Real.sqrt (Q + e) * (P + e) := by
        linear_combination Real.sqrt (Q + e) * hp2
      rw [this]
      exact mul_le_mul_of_nonneg_left (by linarith) hq.le
    have h3 : Q / (Real.sqrt (Q + e) / Real.sqrt (P + e)) ≤
        Real.sqrt (P + e) * Real.sqrt (Q + e) := by
      rw [div_div_eq_mul_div, div_le_iff₀ hq]
      have : Real.sqrt (P + e) * Real.sqrt (Q + e) * Real.sqrt (Q + e) =
          Real.sqrt (P + e) * (Q + e) := by
        linear_combination Real.sqrt (P + e) * hq2
      rw [this, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) hp.le
    linarith
  have h4 : Tendsto (fun e : ℝ => Real.sqrt ((P + e) * (Q + e))) (𝓝[>] 0) (𝓝 (Real.sqrt (P * Q))) := by
    have : Continuous fun e : ℝ => Real.sqrt ((P + e) * (Q + e)) := by fun_prop
    have h5 := this.tendsto 0
    simp only [add_zero] at h5
    exact h5.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto h4 (eventually_nhdsWithin_of_forall h1)

/-- The integral of `(1+s/T)^(-2)` over a tail. -/
public theorem integral_inv_sq_tail {T t : ℝ} (hT : 0 < T) (ht : 0 ≤ t) :
    IntegrableOn (fun s => ((1 + s / T) ^ 2)⁻¹) (Ioi t) ∧
      (∫ s in Ioi t, ((1 + s / T) ^ 2)⁻¹) = T / (1 + t / T) := by
  have hpos (s : ℝ) (hs : t ≤ s) : 0 < 1 + s / T := by
    have : 0 ≤ s / T := div_nonneg (ht.trans hs) hT.le
    linarith
  have hd (s : ℝ) (hs : t ≤ s) : HasDerivAt (fun s => -(T * (1 + s / T)⁻¹)) (((1 + s / T) ^ 2)⁻¹) s := by
    have h1 : HasDerivAt (fun s => 1 + s / T) (1 / T) s := ((hasDerivAt_id s).div_const T).const_add 1
    refine ((h1.inv (hpos s hs).ne').const_mul T).neg.congr_deriv ?_
    have := (hpos s hs).ne'
    field_simp
  have hlim : Tendsto (fun s => -(T * (1 + s / T)⁻¹)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => 1 + s / T) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_div_const hT)
    simpa using ((tendsto_inv_atTop_zero.comp h1).const_mul T).neg
  have hn : ∀ s ∈ Ioi t, 0 ≤ ((1 + s / T) ^ 2)⁻¹ := fun s _ => by positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' (fun s hs => hd s hs) hn hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun s hs => hd s hs) hn hlim, zero_sub, neg_neg]
  exact (div_eq_mul_inv _ _).symm

/-- The integral of `√S` over the tail, from the weighted integral of `S`. -/
public theorem integral_sqrt_tail {S : ℝ → ℝ} (hS : Continuous S) (hS0 : ∀ s, 0 ≤ S s) {T P : ℝ} (hT : 0 < T)
    (hP0 : 0 ≤ P) (M : ℕ)
    (hi : IntegrableOn (fun s => (1 + s / T) ^ (2 * M + 2) * S s) (Ioi 0))
    (hP : (∫ s in Ioi (0 : ℝ), (1 + s / T) ^ (2 * M + 2) * S s) ≤ P) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in Ioi t, Real.sqrt (S s)) ≤ Real.sqrt (P * T) * layerWeight T M t := by
  set q := (1 + t / T) ^ M with hq
  have ht1 : 1 ≤ 1 + t / T := by
    have : 0 ≤ t / T := div_nonneg ht hT.le
    linarith
  have hq0 : 0 < q := by
    have : 0 < 1 + t / T := by linarith
    positivity
  have hQ : 0 ≤ T * (q⁻¹) ^ 2 := by positivity
  have hmain : (∫ s in Ioi t, Real.sqrt (S s)) ≤ Real.sqrt (P * (T * (q⁻¹) ^ 2)) := by
    refine le_sqrt_mul_of_forall hP0 hQ fun c hc => ?_
    obtain ⟨hI, hIv⟩ := integral_inv_sq_tail hT ht
    have hwi : IntegrableOn (fun s => (1 + s / T) ^ (2 * M + 2) * S s) (Ioi t) :=
      hi.mono_set (Ioi_subset_Ioi ht)
    set maj := fun s => (c * ((1 + s / T) ^ (2 * M + 2) * S s) + (q⁻¹) ^ 2 * ((1 + s / T) ^ 2)⁻¹ / c) / 2
      with hmaj
    have hmi : IntegrableOn maj (Ioi t) :=
      ((hwi.const_mul c).add ((hI.const_mul _).div_const c)).div_const 2
    have hpt (s : ℝ) (hs : s ∈ Ioi t) : Real.sqrt (S s) ≤ maj s := by
      have hs1 : 1 + t / T ≤ 1 + s / T := by
        have : t / T ≤ s / T := div_le_div_of_nonneg_right (le_of_lt hs) hT.le
        linarith
      set x := 1 + s / T with hx
      have hx0 : 0 < x := by linarith
      set a := c * (x ^ (2 * M + 2) * S s) with ha
      set b := (x ^ (2 * M + 2))⁻¹ / c with hb
      have ha0 : 0 ≤ a := mul_nonneg hc.le (mul_nonneg (by positivity) (hS0 s))
      have hb0 : 0 ≤ b := by positivity
      have hab : a * b = S s := by
        rw [ha, hb]
        field_simp
      have h1 : Real.sqrt (S s) ≤ (a + b) / 2 := by
        rw [← hab, Real.sqrt_le_left (by positivity)]
        nlinarith [sq_nonneg (a - b)]
      have h2 : b ≤ (q⁻¹) ^ 2 * (x ^ 2)⁻¹ / c := by
        refine div_le_div_of_nonneg_right ?_ hc.le
        rw [inv_pow, ← mul_inv]
        refine inv_anti₀ (by positivity) ?_
        rw [show 2 * M + 2 = M * 2 + 2 by ring, pow_add, pow_mul]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hq0.le (pow_le_pow_left₀ (by linarith) hs1 M) 2) (by positivity)
      refine h1.trans ?_
      change (a + b) / 2 ≤ (a + (q⁻¹) ^ 2 * (x ^ 2)⁻¹ / c) / 2
      linarith
    have hsq : IntegrableOn (fun s => Real.sqrt (S s)) (Ioi t) := by
      refine hmi.mono' (hS.sqrt.aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact hpt s hs
    refine (setIntegral_mono_on hsq hmi measurableSet_Ioi hpt).trans ?_
    have hval : (∫ s in Ioi t, maj s) = (c * (∫ s in Ioi t, (1 + s / T) ^ (2 * M + 2) * S s) +
        (q⁻¹) ^ 2 * (T / (1 + t / T)) / c) / 2 := by
      simp only [hmaj]
      rw [integral_div, integral_add (hwi.const_mul c) ((hI.const_mul _).div_const c), integral_const_mul,
        integral_div, integral_const_mul, hIv]
    rw [hval]
    have h3 : (∫ s in Ioi t, (1 + s / T) ^ (2 * M + 2) * S s) ≤ P := by
      refine le_trans (setIntegral_mono_set hi ?_ (Ioi_subset_Ioi ht).eventuallyLE) hP
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      have : 0 ≤ s / T := div_nonneg hs.le hT.le
      exact mul_nonneg (pow_nonneg (by linarith) _) (hS0 s)
    have h4 : (q⁻¹) ^ 2 * (T / (1 + t / T)) ≤ T * (q⁻¹) ^ 2 := by
      rw [mul_comm T]
      exact mul_le_mul_of_nonneg_left (div_le_self hT.le ht1) (by positivity)
    have h5 := mul_le_mul_of_nonneg_left h3 hc.le
    have h6 := div_le_div_of_nonneg_right h4 hc.le
    linarith
  refine hmain.trans_eq ?_
  rw [← mul_assoc, Real.sqrt_mul (mul_nonneg hP0 hT.le), Real.sqrt_sq (by positivity)]
  rfl

/-- A square integrable function with a square integrable first moment in the depth has an integrable root. -/
public theorem integrableOn_sqrt {S : ℝ → ℝ} (hS : Continuous S) (hS0 : ∀ s, 0 ≤ S s)
    (h0 : IntegrableOn S (Ioi 0)) (h1 : IntegrableOn (fun s => s ^ 2 * S s) (Ioi 0)) :
    IntegrableOn (fun s => Real.sqrt (S s)) (Ioi 0) := by
  have hm : IntegrableOn (fun s => ((1 + s ^ 2)⁻¹ + 2 * (S s + s ^ 2 * S s)) / 2) (Ioi 0) :=
    (integrable_inv_one_add_sq.integrableOn.add ((h0.add h1).const_mul 2)).div_const 2
  refine hm.mono' hS.sqrt.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_left]
  swap
  · have := hS0 s
    positivity
  set a := (1 + s ^ 2)⁻¹ with ha
  set b := (1 + s ^ 2) * S s with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := mul_nonneg (by positivity) (hS0 s)
  have hab : a * b = S s := by
    rw [ha, hb]
    field_simp
  have h2 : b ≤ 2 * (S s + s ^ 2 * S s) := by
    have := mul_nonneg (show 0 ≤ 1 + s ^ 2 by positivity) (hS0 s)
    rw [hb]
    nlinarith only [this]
  have h3 : S s ≤ ((a + b) / 2) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  refine h3.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
  linarith

end BoundaryLayers.Decay

namespace BoundaryLayers

open Decay HalfSpace

/-- Zero boundary values and a source of depth `T`. Expansion paper, Lemma 6.3. -/
public theorem Expansion.ForcedDecay.of_inputs (hEn : Expansion.WeightedEnergy.Stmt) :
    Expansion.ForcedDecay.Stmt := by
  intro d m ell hd hell σ r M
  have hen (a j : ℕ) := hEn (d := d) (m := m) ell hd hell σ a j
  choose kE hkE using hen
  choose Cs hCs0 hCs using fun n => norm_le_sqrt_slabSq d m n
  set K := r + d + 3 with hK
  set k := max (max (kE 0 K) (kE (M + 1) K)) (K + (M + 1) * σ) with hk
  refine ⟨k, fun M₀ H hM₀ hH => ?_⟩
  obtain ⟨C0, hC0, hE0⟩ := hkE 0 K M₀ H hM₀ hH
  obtain ⟨C1, hC1, hE1⟩ := hkE (M + 1) K M₀ H hM₀ hH
  set C1' := C1 * (M + 2) with hC1'
  set Cw := Real.sqrt (2 ^ (2 * M + 2) * (C0 ^ 2 + C1' ^ 2)) with hCw
  set Cm := 1 + ∑ n ∈ Finset.range (r + 1), Cs n with hCm
  have hCm0 : 0 < Cm := by
    have : 0 ≤ ∑ n ∈ Finset.range (r + 1), Cs n := Finset.sum_nonneg fun n _ => (hCs0 n).le
    linarith
  have hCw0 : 0 ≤ Cw := Real.sqrt_nonneg _
  set B := 2 ^ r * d * d * Cm * Cw + 2 ^ r * d * (2 * Cm * Cw) with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨4 ^ r * B + 1 + B, by positivity, ?_⟩
  intro A hA hAs hAk ν T hν hT hgap G W Θ hG hGr hW hmom
  have hT0 : 0 < T := one_pos.trans_le hT
  have hΘ : 0 ≤ Θ := by
    have h := (momentNorm_nonneg 0 k G).trans (hmom 0 (by omega))
    exact nonneg_of_mul_nonneg_left h (Real.rpow_pos_of_pos hT0 _)
  set E : Fin d → LiftFunction d m := fun i => phaseD ν i W with hEdef
  have hEs (i : Fin d) : SmoothNear (cylinder d) (E i) := smoothNear_phaseD ν i hW.smooth
  have hEp (i : Fin d) : ∀ t ≥ 0, Periodic fun y => E i (y, t) := periodic_phaseD ν i hW.smooth hW.periodic
  -- the moments of the gradient
  have hmoment (a : ℕ) (ha : a ≤ M + 1) (C : ℝ) (hC : 0 ≤ C)
      (h : momentNorm a K E ≤ C * ∑ b ∈ Finset.range (a + 1), T ^ (a - b) * momentNorm b (K + (a - b) * σ) G)
      (haσ : K + a * σ ≤ k) : momentNorm a K E ≤ C * (a + 1) * Θ * T ^ ((a : ℝ) - 1 / 2) := by
    have hterm (b : ℕ) (hb : b ∈ Finset.range (a + 1)) :
        T ^ (a - b) * momentNorm b (K + (a - b) * σ) G ≤ Θ * T ^ ((a : ℝ) - 1 / 2) := by
      have hba : b ≤ a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)
      have h1 : momentNorm b (K + (a - b) * σ) G ≤ Θ * T ^ ((b : ℝ) - 1 / 2) := by
        refine (momentNorm_mono b ?_ G).trans (hmom b (hba.trans ha))
        exact (Nat.add_le_add_left (Nat.mul_le_mul_right σ (Nat.sub_le a b)) K).trans haσ
      refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
      rw [mul_left_comm, ← Real.rpow_natCast, ← Real.rpow_add hT0, Nat.cast_sub hba]
      congr 2
      ring
    refine h.trans ?_
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hC).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  have h0 := hE0 A hA hAs (coefficientBound_mono hAk (by omega)) ν T hν hT hgap G W hG hGr hW
  have h1 := hE1 A hA hAs (coefficientBound_mono hAk (by omega)) ν T hν hT hgap G W hG hGr hW
  have hm0 := hmoment 0 (by omega) C0 hC0.le h0.2 (by omega)
  have hm1 := hmoment (M + 1) le_rfl C1 hC1.le h1.2 (by omega)
  -- the weighted integral of the squares
  set P := Cw ^ 2 * Θ ^ 2 / T with hP
  have hweight (i : Fin d) : IntegrableOn (fun s => (1 + s / T) ^ (2 * M + 2) * slabSq (E i) K s) (Ioi 0) ∧
      (∫ s in Ioi (0 : ℝ), (1 + s / T) ^ (2 * M + 2) * slabSq (E i) K s) ≤ P := by
    have hcomp (a : ℕ) (hm : ∀ i j, MemLp (fun z => z.2 ^ a • iteratedFDeriv ℝ j (E i) z) 2 (cylinderMeasure d))
        (c : ℝ) (hc : momentNorm a K E ≤ c) :
        IntegrableOn (fun s => s ^ (2 * a) * slabSq (E i) K s) (Ioi 0) ∧
          (∫ s in Ioi (0 : ℝ), s ^ (2 * a) * slabSq (E i) K s) ≤ c ^ 2 := by
      obtain ⟨hI, hle⟩ := integral_weight_slabSq (F := E i) K a fun j _ => hm i j
      refine ⟨hI, hle.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) ?_ 2)⟩
      exact (Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.range (K + 1),
        normLp 2 (cylinderMeasure d) fun z => z.2 ^ a • iteratedFDeriv ℝ j (E i) z)
        (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)).trans hc
    obtain ⟨hI0, hle0⟩ := hcomp 0 h0.1 _ hm0
    obtain ⟨hI1, hle1⟩ := hcomp (M + 1) h1.1 _ hm1
    set S := slabSq (E i) K with hS
    have hmaj : IntegrableOn (fun s => 2 ^ (2 * M + 2) *
        (s ^ (2 * 0) * S s + (T ^ (2 * M + 2))⁻¹ * (s ^ (2 * (M + 1)) * S s))) (Ioi 0) :=
      (hI0.add (hI1.const_mul _)).const_mul _
    have hpt (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) : (1 + s / T) ^ (2 * M + 2) * S s ≤ 2 ^ (2 * M + 2) *
        (s ^ (2 * 0) * S s + (T ^ (2 * M + 2))⁻¹ * (s ^ (2 * (M + 1)) * S s)) := by
      have hx : 0 ≤ s / T := div_nonneg (le_of_lt hs) hT0.le
      have h2 : (1 + s / T) ^ (2 * M + 2) ≤ 2 ^ (2 * M + 2) * (1 + (s / T) ^ (2 * M + 2)) := by
        refine (add_pow_le zero_le_one hx _).trans ?_
        rw [one_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) (by positivity)
      refine (mul_le_mul_of_nonneg_right h2 (slabSq_nonneg _ _ _)).trans_eq ?_
      rw [div_pow, show 2 * (M + 1) = 2 * M + 2 by ring]
      ring
    have hI : IntegrableOn (fun s => (1 + s / T) ^ (2 * M + 2) * S s) (Ioi 0) := by
      refine hmaj.mono' ?_ ?_
      · exact (((continuous_const.add (continuous_id.div_const T)).pow _).mul
          (continuous_slabSq (hEs i) K)).aestronglyMeasurable.restrict
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      have hx : 0 ≤ s / T := div_nonneg hs.le hT0.le
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (slabSq_nonneg _ _ _))]
      exact hpt s hs
    refine ⟨hI, (setIntegral_mono_on hI hmaj measurableSet_Ioi hpt).trans ?_⟩
    rw [integral_const_mul, integral_add hI0 (hI1.const_mul _), integral_const_mul]
    have e0 : (C0 * ((0 : ℕ) + 1) * Θ * T ^ (((0 : ℕ) : ℝ) - 1 / 2)) ^ 2 = C0 ^ 2 * Θ ^ 2 / T := by
      have : (T ^ (((0 : ℕ) : ℝ) - 1 / 2)) ^ 2 = T⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
        norm_num [Real.rpow_neg_one]
      rw [mul_pow, this]
      push_cast
      ring
    have e1 : (C1 * (((M + 1 : ℕ) : ℝ) + 1) * Θ * T ^ (((M + 1 : ℕ) : ℝ) - 1 / 2)) ^ 2 =
        T ^ (2 * M + 2) * (C1' ^ 2 * Θ ^ 2 / T) := by
      have : (T ^ (((M + 1 : ℕ) : ℝ) - 1 / 2)) ^ 2 = T ^ (2 * M + 2) / T := by
        rw [← Real.rpow_natCast (T ^ _), ← Real.rpow_mul hT0.le, ← Real.rpow_natCast T (2 * M + 2),
          ← Real.rpow_sub_one hT0.ne']
        congr 1
        push_cast
        ring
      rw [mul_pow, this, hC1']
      push_cast
      ring
    rw [e0] at hle0
    rw [e1] at hle1
    have h3 := mul_le_mul_of_nonneg_left hle1 (inv_nonneg.2 (pow_nonneg hT0.le (2 * M + 2)))
    rw [inv_mul_cancel_left₀ (pow_ne_zero _ hT0.ne')] at h3
    have h4 : Cw ^ 2 = 2 ^ (2 * M + 2) * (C0 ^ 2 + C1' ^ 2) := by
      rw [hCw, Real.sq_sqrt (by positivity)]
    refine (mul_le_mul_of_nonneg_left (add_le_add hle0 h3) (by positivity)).trans_eq ?_
    rw [hP, h4]
    ring
  have hP0 : 0 ≤ P := by positivity
  have hsqrtP : Real.sqrt (P * T) = Cw * Θ := by
    have : P * T = (Cw * Θ) ^ 2 := by
      rw [hP]
      field_simp
    rw [this, Real.sqrt_sq (mul_nonneg hCw0 hΘ)]
  have hCsm (n : ℕ) (hn : n ≤ r) : Cs n ≤ Cm := by
    have := Finset.single_le_sum (f := Cs) (fun i _ => (hCs0 i).le) (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
    linarith
  -- pointwise bounds of the gradient
  have hpoint (n : ℕ) (hn : n ≤ r) (i : Fin d) (y : Point d) (t : ℝ) (ht : 0 ≤ t) :
      ‖iteratedFDeriv ℝ n (E i) (y, t)‖ ≤ 2 * Cm * Cw * Θ * ((1 + t / T) ^ (M + 1))⁻¹ := by
    have hx : 0 < 1 + t / T := by
      have : 0 ≤ t / T := div_nonneg ht hT0.le
      linarith
    set w := (1 + t / T) ^ (M + 1) with hw
    have hw0 : 0 < w := by positivity
    obtain ⟨hI, hle⟩ := hweight i
    have hsl : slabSq (E i) (n + d + 2) t ≤ (2 * Cw * Θ / w) ^ 2 := by
      refine (slabSq_le_integral (hEs i) _ ht).trans ?_
      have h2 : (∫ s in t..t + 1, slabSq (E i) (n + d + 2 + 1) s) ≤ (w ^ 2)⁻¹ * P := by
        have ht1 : t ≤ t + 1 := by linarith
        rw [intervalIntegral.integral_of_le ht1]
        have hsub : Ioc t (t + 1) ⊆ Ioi 0 := fun s hs => ht.trans_lt hs.1
        have h3 : (∫ s in Ioc t (t + 1), slabSq (E i) (n + d + 2 + 1) s) ≤
            ∫ s in Ioc t (t + 1), (w ^ 2)⁻¹ * ((1 + s / T) ^ (2 * M + 2) * slabSq (E i) K s) := by
          refine setIntegral_mono_on (continuous_slabSq (hEs i) _).integrableOn_Ioc
            ((hI.mono_set hsub).const_mul _) measurableSet_Ioc fun s hs => ?_
          have hxs : 1 + t / T ≤ 1 + s / T := by
            have : t / T ≤ s / T := div_le_div_of_nonneg_right hs.1.le hT0.le
            linarith
          refine (slabSq_mono (E i) (by omega : n + d + 2 + 1 ≤ K) s).trans ?_
          rw [← mul_assoc]
          refine le_mul_of_one_le_left (slabSq_nonneg _ _ _) ?_
          rw [inv_mul_eq_div, one_le_div (by positivity), hw, ← pow_mul,
            show (M + 1) * 2 = 2 * M + 2 by ring]
          exact pow_le_pow_left₀ hx.le hxs _
        refine h3.trans ?_
        rw [integral_const_mul]
        refine mul_le_mul_of_nonneg_left (le_trans (setIntegral_mono_set hI ?_ hsub.eventuallyLE) hle)
          (by positivity)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
        have : 0 ≤ s / T := div_nonneg hs.le hT0.le
        exact mul_nonneg (pow_nonneg (by linarith) _) (slabSq_nonneg _ _ _)
      have h4 : (w ^ 2)⁻¹ * P ≤ (Cw * Θ / w) ^ 2 := by
        rw [div_pow, mul_pow, inv_mul_eq_div, hP]
        exact div_le_div_of_nonneg_right (div_le_self (by positivity) hT) (by positivity)
      refine (mul_le_mul_of_nonneg_left (h2.trans h4) (by norm_num)).trans_eq ?_
      ring
    refine (hCs n (E i) (hEs i) (hEp i) y t ht).trans ?_
    have h5 := Real.sqrt_le_sqrt hsl
    rw [Real.sqrt_sq (by positivity)] at h5
    refine (mul_le_mul (hCsm n hn) h5 (Real.sqrt_nonneg _) hCm0.le).trans_eq ?_
    ring
  -- the integrable majorants of every order
  set g : ℕ → ℝ → ℝ := fun n s => ∑ i, Cs n * Real.sqrt (slabSq (E i) (n + d + 2) s) with hg
  have hsqi (K' : ℕ) (i : Fin d) : IntegrableOn (fun s => Real.sqrt (slabSq (E i) K' s)) (Ioi 0) := by
    have hq (a : ℕ) : IntegrableOn (fun s => s ^ (2 * a) * slabSq (E i) K' s) (Ioi 0) := by
      obtain ⟨M', hM', hA'⟩ := exists_coefficientBound hAs (kE a K')
      obtain ⟨C', _, hE'⟩ := hkE a K' M' H hM' hH
      have h := hE' A hA hAs hA' ν T hν hT hgap G W hG hGr hW
      exact (integral_weight_slabSq (F := E i) K' a fun j _ => h.1 i j).1
    refine integrableOn_sqrt (continuous_slabSq (hEs i) K') (slabSq_nonneg _ _) ?_ (hq 1)
    simpa using hq 0
  have hgi (n : ℕ) : IntegrableOn (g n) (Ioi 0) :=
    integrable_finsetSum _ fun i _ => (hsqi _ i).const_mul _
  have hgb (n : ℕ) (i : Fin d) (y : Point d) (s : ℝ) (hs : 0 ≤ s) :
      ‖iteratedFDeriv ℝ n (phaseD ν i W) (y, s)‖ ≤ g n s :=
    (hCs n (E i) (hEs i) (hEp i) y s hs).trans (Finset.single_le_sum
      (f := fun i => Cs n * Real.sqrt (slabSq (E i) (n + d + 2) s))
      (fun _ _ => mul_nonneg (hCs0 n).le (Real.sqrt_nonneg _)) (Finset.mem_univ i))
  set e : ℝ → ℝ := fun t => 2 * Cm * Cw * Θ * ((1 + t / T) ^ (M + 1))⁻¹ with he
  have het : Tendsto e atTop (𝓝 0) := by
    have h2 : Tendsto (fun t : ℝ => (1 + t / T) ^ (M + 1)) atTop atTop :=
      (tendsto_pow_atTop (Nat.succ_ne_zero M)).comp
        (tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_div_const hT0))
    simpa [he] using (tendsto_inv_atTop_zero.comp h2).const_mul (2 * Cm * Cw * Θ)
  have hbe (i : Fin d) (y : Point d) (s : ℝ) (hs : 0 ≤ s) : ‖phaseD ν i W (y, s)‖ ≤ e s := by
    have h := hpoint 0 (Nat.zero_le r) i y s hs
    rwa [norm_iteratedFDeriv_zero] at h
  obtain ⟨b, hbs, hfree, hlim, htail⟩ := exists_free_limit ν hν hW.smooth hW.periodic g hgi hgb e het hbe
  -- the tail
  have hω (t : ℝ) (ht : 0 ≤ t) : 0 ≤ layerWeight T M t := by
    have : 0 ≤ t / T := div_nonneg ht hT0.le
    exact inv_nonneg.2 (pow_nonneg (by linarith) _)
  have htailb (n : ℕ) (hn : n ≤ r) (θ : Point d) (t : ℝ) (ht : 0 ≤ t) :
      ‖iteratedFDeriv ℝ n b θ - iteratedFDeriv ℝ n (fun x => (W ∘ shear ν) (x, t)) θ‖ ≤
        2 ^ r * d * d * Cm * Cw * (Θ * layerWeight T M t) := by
    refine (htail n θ t ht).trans ?_
    have hone (i : Fin d) : (∫ s in Ioi t, Real.sqrt (slabSq (E i) (n + d + 2) s)) ≤
        Cw * Θ * layerWeight T M t := by
      obtain ⟨hI, hle⟩ := hweight i
      have h2 := integral_sqrt_tail (continuous_slabSq (hEs i) K) (slabSq_nonneg _ _) hT0 hP0 M hI hle ht
      rw [hsqrtP] at h2
      refine le_trans (setIntegral_mono_on ((hsqi _ i).mono_set (Ioi_subset_Ioi ht))
        ((hsqi K i).mono_set (Ioi_subset_Ioi ht)) measurableSet_Ioi fun s _ => ?_) h2
      exact Real.sqrt_le_sqrt (slabSq_mono _ (by omega) _)
    have h3 : (∫ s in Ioi t, g n s) ≤ d * (Cm * (Cw * Θ * layerWeight T M t)) := by
      simp only [hg]
      rw [integral_finsetSum _ fun i _ => ((hsqi _ i).mono_set (Ioi_subset_Ioi ht)).const_mul _]
      refine (Finset.sum_le_sum (g := fun _ => Cm * (Cw * Θ * layerWeight T M t)) fun i _ => ?_).trans_eq
        (by simp)
      rw [integral_const_mul]
      exact mul_le_mul (hCsm n hn) (hone i) (integral_nonneg fun _ => Real.sqrt_nonneg _) hCm0.le
    rw [integral_const_mul]
    have h4 : (2 : ℝ) ^ n * d ≤ 2 ^ r * d :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hn) (Nat.cast_nonneg d)
    refine (mul_le_mul h4 h3 ?_ (by positivity)).trans_eq (by ring)
    exact integral_nonneg fun s => Finset.sum_nonneg fun i _ => mul_nonneg (hCs0 n).le (Real.sqrt_nonneg _)
  have hC : B ≤ 4 ^ r * B + 1 + B := by
    have : 0 ≤ 4 ^ r * B := by positivity
    linarith
  have hB1 : 2 ^ r * d * d * Cm * Cw ≤ B := by
    have : (0 : ℝ) ≤ 2 ^ r * d * (2 * Cm * Cw) := by positivity
    linarith
  have hB2 : 2 ^ r * d * (2 * Cm * Cw) ≤ B := by
    have : (0 : ℝ) ≤ 2 ^ r * d * d * Cm * Cw := by positivity
    linarith
  refine ⟨b, hbs, hfree, ?_, hlim, ?_⟩
  · refine JetBound.cellJetBound hbs.1 (JetBound.id_iff.2 fun n hn θ _ => ?_)
    have h := htailb n hn θ 0 le_rfl
    have hz : (fun x => (W ∘ shear ν) (x, (0 : ℝ))) = fun _ => (0 : Value m) := by
      funext x
      change W (x - (0 : ℝ) • ν, 0) = 0
      rw [zero_smul, sub_zero]
      exact hW.trace x
    have hω0 : layerWeight T M 0 = 1 := by simp [layerWeight]
    have h0z : iteratedFDeriv ℝ n (fun _ : Point d => (0 : Value m)) θ = 0 := by
      rw [show (fun _ : Point d => (0 : Value m)) = 0 from rfl, iteratedFDeriv_zero]
      rfl
    rw [hz, h0z, sub_zero, hω0, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hB1.trans hC) hΘ)
  · refine JetBound.id_iff.2 fun j hj z hz => ?_
    have hz2 : 0 ≤ z.2 := hz
    set Q := B * (Θ * layerWeight T M z.2) with hQ
    have hΘω : 0 ≤ Θ * layerWeight T M z.2 := mul_nonneg hΘ (hω _ hz2)
    have hQ0 : 0 ≤ Q := mul_nonneg hB0 hΘω
    have h := remainder_bound ν hν hW.smooth hbs.1 j z hz Q hQ0
      ((htailb j hj _ _ hz2).trans (mul_le_mul_of_nonneg_right hB1 hΘω)) (fun n hn i => ?_)
    · refine h.trans ?_
      have h4 : (4 : ℝ) ^ j ≤ 4 ^ r := pow_le_pow_right₀ (by norm_num) hj
      refine (mul_le_mul_of_nonneg_right h4 hQ0).trans ?_
      rw [hQ, ← mul_assoc, mul_assoc (4 ^ r * B + 1 + B)]
      exact mul_le_mul_of_nonneg_right (by linarith) hΘω
    · have hp := hpoint n (by omega) i z.1 z.2 hz2
      have hx : 1 ≤ 1 + z.2 / T := by
        have : 0 ≤ z.2 / T := div_nonneg hz2 hT0.le
        linarith
      have h2 : ((1 + z.2 / T) ^ (M + 1))⁻¹ ≤ layerWeight T M z.2 :=
        inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hx (Nat.le_succ M))
      have h3 : ‖iteratedFDeriv ℝ n (phaseD ν i W) z‖ ≤ 2 * Cm * Cw * (Θ * layerWeight T M z.2) := by
        refine hp.trans ?_
        rw [mul_assoc (2 * Cm * Cw)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hΘ) (by positivity)
      have h4 : (2 : ℝ) ^ n * d ≤ 2 ^ r * d :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) (Nat.cast_nonneg d)
      refine (mul_le_mul h4 h3 (norm_nonneg _) (by positivity)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hB2 hΘω

end BoundaryLayers
