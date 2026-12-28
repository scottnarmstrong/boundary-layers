/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SlowSolution.RealField
public import BoundaryLayers.Proofs.Regularity.SlowSolution.Modes
public import BoundaryLayers.Proofs.Regularity.SlowSolution.Pairing
import BoundaryLayers.Proofs.Regularity.SlowSolution.OperatorSum
import BoundaryLayers.Proofs.Regularity.Ball.Modes
import all BoundaryLayers.Proofs.Regularity.Symbol.Main

/-! Slow solutions from rapidly decreasing boundary coefficients. -/

open ContinuousLinearMap NormedSpace
open scoped BigOperators

noncomputable section

namespace BoundaryLayers.SlowSolutionProof

variable {d m : ℕ}

private def modeDirection (e : Point d) (c : ℤ) : Point d := if c < 0 then e else -e

private theorem modeDirection_eq {c : ℤ} (hc : c ≠ 0) (e : Point d) :
    modeDirection e c = slowFreq c e := by
  rcases lt_or_gt_of_ne hc with h | h
  · simp [modeDirection, slowFreq, h, Int.sign_eq_neg_one_of_neg h]
  · simp [modeDirection, slowFreq, not_lt_of_ge h.le, Int.sign_eq_one_of_pos h]

private theorem modeCircle {k : PhaseMode d} (hk : k ≠ 0) (e x : Point d) (c : ℤ) :
    Complex.exp (((‖phaseFreq (c • k)‖ * inner ℝ (modeDirection e c) x : ℝ) : ℂ) * Complex.I) =
      fourier (-c) ((inner ℝ e x : ℝ) : AddCircle (‖lattice k‖⁻¹)) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [Ball.phaseFreq_zero]
  have he := congrArg (fun z : Point d => inner ℝ z x) (slow_freq_scaled c k e)
  simp only [real_inner_smul_left] at he
  rw [modeDirection_eq hc, he, ← boundary_character_circle hk, boundary_character hk]
  congr 1
  push_cast
  ring

private theorem slowCoordinates_norm_le {n ξ : Point d} (hn : ‖n‖ = 1) (hξ : ‖ξ‖ = 1) :
    ‖slowCoordinates n ξ‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro x
  rw [slowCoordinates_apply, one_mul, Prod.norm_def, norm_neg, max_le_iff]
  exact ⟨by simpa only [hξ, one_mul] using (norm_inner_le_norm ξ x),
    by simpa only [hn, one_mul] using (norm_inner_le_norm n x)⟩

public theorem slowSolution_from_coefficients {ell : ℝ} {H : Tensor d m}
    (hH : Elliptic ell (fun _ => H)) {k : PhaseMode d} (hk : PrimitiveVector k)
    {e : Point d} (he : ‖e‖ = 1) (hne : inner ℝ (direction k) e = 0)
    (a : ℤ → PhaseVec (Fin m))
    (ha : ∀ r : ℕ, Summable (fun c : ℤ => cellWeight (c • k) ^ r * ‖a c‖)) :
    ∃ w, SlowSolution H k e w ∧
      ∀ x, inner ℝ (direction k) x = 0 →
        w x = realVector (circleSeries a ((inner ℝ e x : ℝ) : AddCircle (‖lattice k‖⁻¹))) ∧
        conormal (fun _ => H) (direction k) w x = realVector
          (circleSeries (fun c => (‖phaseFreq (c • k)‖ : ℂ) •
            symbol (tensorMap H) (direction k) (slowFreq c e) (a c))
            ((inner ℝ e x : ℝ) : AddCircle (‖lattice k‖⁻¹))) := by
  let n := direction k
  let T := tensorMap H
  let ξ := modeDirection e
  let p (c : ℤ) := ‖phaseFreq (c • k)‖
  let S (c : ℤ) := symbol T n (ξ c)
  let g (c : ℤ) := graphGenerator (oneMode T n (ξ c)).generator (S c)
  let L (c : ℤ) := p c • slowCoordinates n (ξ c)
  let f (c : ℤ) := complexMode (g c) n (ξ c) (p c) (a c)
  let F := fun x => ∑' c, f c x
  let w := fun x => realVector (F x)
  have hn : ‖n‖ = 1 := Ball.direction_unit hk.1
  have hξ (c : ℤ) : ‖ξ c‖ = 1 := by
    dsimp [ξ, modeDirection]
    split <;> simp [he]
  have hnξ (c : ℤ) : inner ℝ n (ξ c) = 0 := by
    dsimp [ξ, modeDirection]
    split
    · exact hne
    · change inner ℝ (direction k) (-e) = 0
      rw [inner_neg_right, hne, neg_zero]
  have hT : PhaseAccretive ell ‖T‖ T := tensorMap_accretive hH
  let K := 2 + ‖T‖ + ell⁻¹
  have hK : 2 ≤ K := by
    dsimp [K]
    linarith [norm_nonneg T, inv_pos.mpr hH.1]
  have hK0 : 0 < K := by linarith
  have hLayer (c : ℤ) : (oneMode T n (ξ c)).IsLayer K :=
    (RegSymbolProof.isLayer _ _ _ hH.1 hT hn (hξ c) (hnξ c) hK
      (by dsimp [K]; linarith [inv_pos.mpr hH.1])
      (by dsimp [K]; linarith [norm_nonneg T])).1
  obtain ⟨b, hb, hsymbol⟩ := RegSymbol.proof d m ell ‖T‖ hH.1
  have hX (c : ℤ) : GraphInvariant (oneMode T n (ξ c)).generator (S c) :=
    (hsymbol T n (ξ c) hT hn (hξ c) (hnξ c)).1
  have hB (c : ℤ) : ∃ B > (0 : ℝ), ∀ t : ℝ, 0 ≤ t →
      ‖exp ((t : ℂ) • g c)‖ ≤ B := by
    obtain ⟨D, hD, hd⟩ := oneMode_dissipative hH.1 hT hn (hξ c) (hnξ c)
    obtain ⟨B, hb, _, hB⟩ := forward_propagator hD hd
    refine ⟨B, hb, fun t ht => (hB t ht).trans ?_⟩
    exact mul_le_of_le_one_right hb.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg ht hb.le)))
  have hprofile (r : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ c z,
      ‖iteratedFDeriv ℝ r (oscillatingFlow (g c)) z‖ ≤ C := by
    obtain ⟨B₁, -, hB₁⟩ := hB (-1)
    obtain ⟨B₂, -, hB₂⟩ := hB 0
    obtain ⟨C₁, hC₁, hc₁⟩ := oscillatingFlow_bounds (g (-1)) hB₁ r
    obtain ⟨C₂, hC₂, hc₂⟩ := oscillatingFlow_bounds (g 0) hB₂ r
    refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), fun c z => ?_⟩
    by_cases hc : c < 0
    · have hg : g c = g (-1) := by simp [g, S, ξ, modeDirection, hc]
      rw [hg]
      exact (hc₁ z).trans (le_max_left _ _)
    · have hg : g c = g 0 := by simp [g, S, ξ, modeDirection, hc]
      rw [hg]
      exact (hc₂ z).trans (le_max_right _ _)
  have hL (c : ℤ) : ‖L c‖ ≤ 2 * Real.pi * cellWeight (c • k) := by
    have hp (c : ℤ) : p c = 2 * Real.pi * ‖lattice (c • k)‖ := by
      simp [p, phaseFreq, norm_smul, Real.norm_eq_abs]
    dsimp only [L]
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
    refine (mul_le_of_le_one_right (norm_nonneg _) (slowCoordinates_norm_le hn (hξ c))).trans ?_
    change p c ≤ _
    rw [hp]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  have hsum (r : ℕ) : Summable (fun c : ℤ => ‖a c‖ * ‖L c‖ ^ r) := by
    apply ((ha r).mul_left ((2 * Real.pi) ^ r)).of_nonneg_of_le (fun _ => by positivity)
    intro c
    calc
      _ ≤ ‖a c‖ * (2 * Real.pi * cellWeight (c • k)) ^ r := by gcongr; exact hL c
      _ = _ := by rw [mul_pow]; ring
  obtain ⟨hF, hFS⟩ := smooth_rescaled_sum (fun c => oscillatingFlow (g c))
    (fun c => oscillatingFlow_smooth (g c)) hprofile L a hsum
  have hF' : ContDiff ℝ _ F := hF
  have hvalue (x : Point d) (c : ℤ) :
      f c x = fourier (-c) ((inner ℝ e x : ℝ) : AddCircle (‖lattice k‖⁻¹)) •
        extendedFlow (g c) (p c * (-inner ℝ n x)) (a c) := by
    simp only [f, complexMode, oscillatingFlow, slowCoordinates_apply, Prod.smul_mk, smul_eq_mul,
      smul_apply, p, ξ]
    rw [modeCircle hk.1]
  have hwF : ContDiff ℝ _ w := realVector_smooth hF'
  have hzero (x : Point d) (hx : inner ℝ n x ≤ 0) (c : ℤ) :
      complexDivergence (fun y => T (complexGradient (f c) y)) x = 0 :=
    (graph_mode_equation hK0 (hLayer c) (hX c)
      (lt_of_lt_of_le (by norm_num) (mul_nonneg (norm_nonneg _) (neg_nonneg.mpr hx)))).2
  have hQ (x : Point d) (hx : inner ℝ n x ≤ 0) :
      complexDivergence (fun y => T (complexGradient F y)) x = 0 := by
    ext α
    have h := hasSum_divergence (hFS 2 x) (fun c => complexMode_smooth (g c) n (ξ c) (p c) (a c))
      hF' H α
    change HasSum (fun c => complexDivergence (fun y => T (complexGradient (f c) y)) x α)
      (complexDivergence (fun y => T (complexGradient F y)) x α) at h
    simp only [hzero x hx, PiLp.zero_apply] at h
    exact h.unique hasSum_zero
  have hbnd : ∃ C : ℝ, ∀ x, ‖w x‖ ≤ C := by
    obtain ⟨C, hC, h⟩ := hprofile 0
    have hh (c : ℤ) (x : Point d) : ‖f c x‖ ≤ C * ‖a c‖ :=
      ((oscillatingFlow (g c) (L c x)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (by simpa using h c (L c x)) (norm_nonneg _))
    have hs (x : Point d) : Summable (fun c => ‖f c x‖) :=
      (((by simpa using ha 0 : Summable fun c => ‖a c‖)).mul_left C).of_nonneg_of_le
        (fun _ => norm_nonneg _) (fun c => hh c x)
    refine ⟨∑' c, C * ‖a c‖, fun x => (norm_realVector_le _).trans ?_⟩
    exact (norm_tsum_le_tsum_norm (hs x)).trans ((hs x).tsum_le_tsum (fun c => hh c x)
      ((by simpa using ha 0 : Summable fun c => ‖a c‖).mul_left C))
  refine ⟨w, ⟨⟨Set.univ, isOpen_univ, Set.subset_univ _, hwF.contDiffOn⟩,
    hbnd.imp (fun _ h x _ => h x),
    fun x hx => equation_realVector H hF' x (hQ x hx.le),
    ?_, ?_⟩, ?_⟩
  · intro x z _ hzN hzE
    change realVector (∑' c, f c (x + z)) = realVector (∑' c, f c x)
    simp only [hvalue, inner_add_right, show inner ℝ n z = 0 from hzN, hzE, add_zero]
  · intro x _
    have hn' : inner ℝ n (x + ‖lattice k‖⁻¹ • e) = inner ℝ n x := by
      rw [inner_add_right, real_inner_smul_right, show inner ℝ n e = 0 from hne, mul_zero, add_zero]
    have he' : inner ℝ e (x + ‖lattice k‖⁻¹ • e) = inner ℝ e x + ‖lattice k‖⁻¹ := by
      simp [inner_add_right, real_inner_smul_right, he]
    change realVector (∑' c, f c _) = realVector (∑' c, f c x)
    simp_rw [hvalue, hn', he', AddCircle.coe_add_period]
  · intro x hx
    have hbc (c : ℤ) : f c x = fourier (-c) ((inner ℝ e x : ℝ) : AddCircle (‖lattice k‖⁻¹)) • a c := by
      rw [hvalue, hx, neg_zero, mul_zero, (extendedFlow_near (by norm_num) (g c)).eq_of_nhds]
      simp
    refine ⟨by simp only [w, F, circleSeries, hbc], ?_⟩
    rw [conormal_realVector H n (hF'.differentiable (by simp) x)]
    congr 1
    ext α
    have hs := hasSum_normalFlux (hFS 1 x) H n α
    have hflux (c : ℤ) : phaseContract n (T (complexGradient (f c) x)) =
        (p c : ℂ) • symbol T n (slowFreq c e) (f c x) := by
      have hpt : -1 / 2 < p c * (-inner ℝ n x) :=
        lt_of_lt_of_le (by norm_num) (mul_nonneg (norm_nonneg _) (neg_nonneg.mpr hx.le))
      have h := (graph_mode_equation hK0 (hLayer c) (hX c) (a := a c) hpt).1
      change phaseContract n (T (complexGradient (f c) x)) = (p c : ℂ) • S c (f c x) at h
      rcases eq_or_ne c 0 with rfl | hc
      · simpa only [p, zero_smul, Ball.phaseFreq_zero, norm_zero, Complex.ofReal_zero] using h
      · simpa only [S, ξ, modeDirection_eq hc] using h
    change HasSum (fun c => phaseContract n (T (complexGradient (f c) x)) α)
      (phaseContract n (T (complexGradient F x)) α) at hs
    simp only [hflux, hbc, map_smul] at hs
    rw [← hs.tsum_eq]
    -- The vector series is absolutely convergent by the symbol bound.
    let a' (c : ℤ) := (p c : ℂ) • symbol T n (slowFreq c e) (a c)
    have ha' : Summable (fun c => ‖a' c‖) := by
      apply ((ha 1).mul_left (2 * Real.pi * b⁻¹)).of_nonneg_of_le (fun _ => norm_nonneg _)
      intro c
      rcases eq_or_ne c 0 with rfl | hc
      · simp [a', p, Ball.phaseFreq_zero, cellWeight]
        positivity
      have hb' : ‖symbol T n (slowFreq c e)‖ ≤ b⁻¹ := by
        rw [← modeDirection_eq hc]
        exact (hsymbol T n (ξ c) hT hn (hξ c) (hnξ c)).2.2.1
      dsimp [a', p]
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg (phaseFreq (c • k))), pow_one]
      have hp' : ‖phaseFreq (c • k)‖ ≤ 2 * Real.pi * cellWeight (c • k) := by
        rw [phaseFreq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
      calc
        _ ≤ (2 * Real.pi * cellWeight (c • k)) * (b⁻¹ * ‖a c‖) :=
          mul_le_mul hp' (((symbol T n (slowFreq c e)).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right hb' (norm_nonneg _))) (norm_nonneg _) (by
              unfold cellWeight
              positivity)
        _ = _ := by ring
    have hr := (((EuclideanSpace.proj α).restrictScalars ℝ).hasSum
      (circleSeries_hasSum ha' ((inner ℝ e x : ℝ) : AddCircle (‖lattice k‖⁻¹)))).tsum_eq
    change (∑' c, (fourier (-c) ((inner ℝ e x : ℝ) : AddCircle (‖lattice k‖⁻¹)) • a' c) α) =
      circleSeries a' ((inner ℝ e x : ℝ) : AddCircle (‖lattice k‖⁻¹)) α at hr
    simpa only [a', smul_comm (fourier _ _)] using hr

end BoundaryLayers.SlowSolutionProof
