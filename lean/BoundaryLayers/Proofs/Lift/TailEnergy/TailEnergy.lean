/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lift.Decay
public import BoundaryLayers.Statements.Lift.Physical
public import BoundaryLayers.Proofs.Lift.TailEnergy.SlabAux
import BoundaryLayers.Proofs.Lift.TailEnergy.TailAux
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

open MeasureTheory Set Filter
open scoped ContDiff BigOperators ENNReal Topology
noncomputable section
namespace BoundaryLayers
open TailAux

variable {d m : ℕ}

private theorem highEnvelope {k : ℕ} {C B : ℝ} (hC : 0 < C)
    {n : Point d} {v : LiftFunction d m}
    (hB : liftGradJet n v (k + d + 3) ≤ B)
    (hpoint : ∀ i θ t, 0 ≤ t → ‖iteratedFDeriv ℝ k (liftDeriv n i v) (θ, t)‖ ≤
      C * liftGradJet n v (k + d + 3))
    (hslice : ∀ i : Fin d,
      let s : ℝ → ℝ := fun t => sSup (range fun θ => ‖iteratedFDeriv ℝ k (liftDeriv n i v) (θ, t)‖)
      IntegrableOn (fun t => s t ^ 2) (Ioi (0 : ℝ)) ∧
        (∫ t in Ioi (0 : ℝ), s t ^ 2) ≤ (C * liftGradJet n v (k + d + 3)) ^ 2) :
    ∃ H : ℝ → ℝ, (∀ t, 0 ≤ H t) ∧ IntegrableOn (fun t => H t ^ 2) (Ioi (0 : ℝ)) ∧
      (∫ t in Ioi (0 : ℝ), H t ^ 2) ≤ d * (C * B) ^ 2 ∧
      ∀ t ≥ 0, ∀ i θ, ‖iteratedFDeriv ℝ k (liftDeriv n i v) (θ, t)‖ ≤ H t := by
  let S := fun (i : Fin d) t => sSup (range fun θ => ‖iteratedFDeriv ℝ k (liftDeriv n i v) (θ, t)‖)
  let H := fun t => Real.sqrt (∑ i, S i t ^ 2)
  have hHsq t : H t ^ 2 = ∑ i, S i t ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨H, fun _ => Real.sqrt_nonneg _, ?_, ?_, ?_⟩
  · simp_rw [hHsq]
    exact integrable_finsetSum _ fun i _ => (hslice i).1
  · simp_rw [hHsq]
    rw [integral_finsetSum _ (fun i _ => (hslice i).1)]
    have hj₀ : 0 ≤ liftGradJet n v (k + d + 3) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => lpNorm_nonneg
    have hle (i : Fin d) : (∫ t in Ioi (0 : ℝ), S i t ^ 2) ≤ (C * B) ^ 2 :=
      (hslice i).2.trans (pow_le_pow_left₀ (mul_nonneg hC.le hj₀)
        (mul_le_mul_of_nonneg_left hB hC.le) 2)
    exact (Finset.sum_le_sum fun i _ => hle i).trans_eq (by simp)
  · intro t ht i θ
    have hb : BddAbove (range fun θ : Point d => ‖iteratedFDeriv ℝ k (liftDeriv n i v) (θ, t)‖) :=
      ⟨_, by rintro _ ⟨x, rfl⟩; exact hpoint i x t ht⟩
    refine (le_csSup hb (mem_range_self θ)).trans ?_
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (Real.sqrt_nonneg _)
    rw [hHsq]
    exact Finset.single_le_sum (f := fun j : Fin d => S j t ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

private abbrev energyDensity (n : Point d) (v : LiftFunction d m) (t : ℝ) :=
  average (fun θ => ‖grad (n := n) v (θ, t)‖ ^ 2)

private abbrev bulkPair (A : Coeff d m) (n : Point d) (v : LiftFunction d m) (t : ℝ) :=
  average (fun θ => ∑ i, inner ℝ (liftFlux A n v i (θ, t)) (liftDeriv n i v (θ, t)))

private abbrev facePair (A : Coeff d m) (n : Point d) (v : LiftFunction d m) (t : ℝ) :=
  ∑ i, n i * average (fun θ => inner ℝ (liftFlux A n v i (θ, t)) (v (θ, t)))

private theorem bulkIntegrable {A : Coeff d m} (hsA : SmoothCoefficients A)
    {ℓ M : ℝ} (hA : Elliptic ℓ A) (hM₀ : 0 ≤ M) (hMA : CoefficientBound 0 M A)
    {n : Point d} {v : LiftFunction d m} (hv : LiftClass n v) :
    IntegrableOn (bulkPair A n v) (Ioi (0 : ℝ)) ∧
      ∀ t > 0, ℓ * energyDensity n v t ≤ bulkPair A n v t := by
  have hℓ := hA.1
  let W := grad (n := n) v
  let e := energyDensity n v
  let g := bulkPair A n v
  let K := (d : ℝ) * (m * (d * m * M))
  have hW := gradMem hv
  have hWsq := (memLp_two_iff_integrable_sq_norm hW.aestronglyMeasurable).1 hW
  have hei : IntegrableOn e (Ioi (0 : ℝ)) := hWsq.integral_prod_right
  have hrow (i : Fin d) : SmoothNear (cylinder d) (liftDeriv n i v) := nearDirection hv.1 _
  have hgc : ContinuousOn (fun z : Arg d =>
      ∑ i, inner ℝ (liftFlux A n v i z) (liftDeriv n i v z)) (cylinder d) := by
    apply continuousOn_finsetSum
    intro i _
    exact fun z hz => (((nearAt (fluxNear hsA hv i) hz).continuousAt).inner
      ((nearAt (hrow i) hz).continuousAt)).continuousWithinAt
  have hWs (t : ℝ) (ht : 0 < t) : TorusSmooth (fun θ => W (θ, t)) := by
    refine ⟨(contDiff_piLp 2).2 ?_, ?_⟩
    · rintro ⟨i, α⟩
      exact (EuclideanSpace.proj α).contDiff.comp
        (sliceSmooth (hrow i) (directionPeriodic hv.1 hv.2.1 _) ht.le).1
    · intro θ z
      exact PiLp.ext fun (i, α) => congrArg (fun x : Value m => x α)
        (directionPeriodic hv.1 hv.2.1 (project n (basis i), -n i) t ht.le θ z)
  have hgi t (ht : 0 < t) : Integrable (fun θ =>
      ∑ i, inner ℝ (liftFlux A n v i (θ, t)) (liftDeriv n i v (θ, t))) (torus d) := by
    apply integrable_finsetSum
    intro i _
    have hF := sliceSmooth (fluxNear hsA hv i) (fluxPeriodic hsA hv i) ht.le
    have hV := sliceSmooth (hrow i) (directionPeriodic hv.1 hv.2.1 _) ht.le
    exact (smoothMem (show TorusSmooth _ from ⟨hF.1.inner ℝ hV.1,
      fun θ z => congrArg₂ (inner ℝ) (hF.2 θ z) (hV.2 θ z)⟩)).integrable (by simp)
  have hgabs (t) (ht : 0 < t) : |g t| ≤ K * e t := by
    have hw := smoothMem (hWs t ht)
    unfold g e bulkPair energyDensity average
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    refine integral_mono (hgi t ht).norm
      (((memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).1 hw).const_mul K) fun θ => ?_
    have hr (i : Fin d) : ‖liftDeriv n i v (θ, t)‖ ≤ ‖W (θ, t)‖ := by
      apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (norm_nonneg _)
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
      change (∑ α : Fin m, ‖liftDeriv n i v (θ, t) α‖ ^ 2) ≤
        ∑ j : Fin d, ∑ α : Fin m, ‖liftDeriv n j v (θ, t) α‖ ^ 2
      exact Finset.single_le_sum (f := fun j : Fin d => ∑ α : Fin m, ‖liftDeriv n j v (θ, t) α‖ ^ 2)
        (fun j _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (g := fun _ => (m : ℝ) * (d * m * M) * ‖W (θ, t)‖ ^ 2) fun i _ => ?_).trans_eq ?_)
    · refine (abs_real_inner_le_norm _ _).trans ?_
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul (fluxRowBound hsA hMA hM₀ n v i _) (hr i) (norm_nonneg _) (by positivity)
    · simp [K, W, mul_assoc]
  have hg : IntegrableOn g (Ioi (0 : ℝ)) :=
    (hei.const_mul K).mono' (averageMeasurable hgc)
      (by filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi]
          with t ht using hgabs t ht)
  refine ⟨hg, ?_⟩
  intro t ht
  change ℓ * e t ≤ g t

  unfold e g energyDensity bulkPair average
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun θ => mul_nonneg hℓ.le (sq_nonneg _))
    (hgi t ht) (ae_of_all _ fun θ => gradientEnergyDensity hA n v (θ, t))

private theorem cutoffRecurrence {e H : ℝ → ℝ} {U G κ : ℝ} {k : ℕ}
    (hei : IntegrableOn e (Ioi (0 : ℝ))) (he₀ : ∀ t, 0 ≤ e t)
    (hHi : IntegrableOn (fun t => H t ^ 2) (Ioi (0 : ℝ)))
    (hHU : (∫ t in Ioi (0 : ℝ), H t ^ 2) ≤ U) (hG : 0 ≤ G) (hκ : 0 < κ)
    (hcut : ∀ L, 1 ≤ L → ∀ R, 0 < R →
      (∫ s in Ioi R, e s) ≤ G / κ * (L ^ 2 * e R + (L ^ (2 * k - 2))⁻¹ * H R ^ 2))
    (L : ℝ) (hL : 1 ≤ L) (R : ℝ) (hR : 0 < R) :
    (∫ t in Ioi (16 * R), e t) ≤ G / (κ * R) *
        (L ^ 2 * (∫ t in Ioi R, e t) + (L ^ (2 * k - 2))⁻¹ * U) := by
  have hmono (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
      (∫ r in Ioi t, e r) ≤ ∫ r in Ioi s, e r :=
    setIntegral_mono_set (hei.mono_set (Ioi_subset_Ioi hs)) (ae_of_all _ he₀)
      (ae_of_all _ (Ioi_subset_Ioi hst))
  let c := (∫ t in Ioi (16 * R), e t)
  have hs : ∀ t ∈ Ioc R (2 * R), c ≤ G / κ *
      (L ^ 2 * e t + (L ^ (2 * k - 2))⁻¹ * H t ^ 2) :=
    fun t ht => (hmono t _ (hR.trans ht.1).le (ht.2.trans (by linarith))).trans
      (hcut L hL t (hR.trans ht.1))
  have hei' : IntegrableOn e (Ioc R (2 * R)) := hei.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hR.le))
  have hhi' : IntegrableOn (fun t => H t ^ 2) (Ioc R (2 * R)) := hHi.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hR.le))
  have hh := setIntegral_mono_on
    (integrableOn_const (C := c) (by simp : volume (Ioc R (2 * R)) ≠ ⊤))
    (((hei'.const_mul (L ^ 2)).add (hhi'.const_mul ((L ^ (2 * k - 2))⁻¹))).const_mul (G / κ))
    measurableSet_Ioc hs
  rw [integral_const, measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc, ENNReal.toReal_ofReal (show 0 ≤ 2 * R - R by linarith),
    show 2 * R - R = R by ring, smul_eq_mul,
    integral_const_mul] at hh
  change R * c ≤ G / κ * (∫ t in Ioc R (2 * R), L ^ 2 * e t + (L ^ (2 * k - 2))⁻¹ * H t ^ 2) at hh
  rw [integral_add (f := fun t => L ^ 2 * e t) (g := fun t => (L ^ (2 * k - 2))⁻¹ * H t ^ 2)
    (hei'.const_mul _) (hhi'.const_mul _), integral_const_mul, integral_const_mul] at hh
  have h1 := setIntegral_mono_set (hei.mono_set (Ioi_subset_Ioi hR.le)) (ae_of_all _ he₀)
    (ae_of_all _ Ioc_subset_Ioi_self : ∀ᵐ x ∂volume, x ∈ Ioc R (2 * R) → x ∈ Ioi R)
  have h2 := (setIntegral_mono_set hHi (ae_of_all _ fun _ => sq_nonneg _)
    (ae_of_all _ (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hR.le)) :
      ∀ᵐ x ∂volume, x ∈ Ioc R (2 * R) → x ∈ Ioi 0)).trans hHU
  have h3 := hh.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))
      (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (pow_nonneg (show 0 ≤ L by linarith) _)))) (by positivity))
  have h4 := (le_div_iff₀ hR).2 (mul_comm R c ▸ h3)
  change c ≤ _
  convert h4 using 1
  simp only [div_eq_mul_inv, mul_inv_rev]; ring

private theorem tailCutoff (d m k : ℕ) (hk : 2 ≤ k) (ℓ M : ℝ) (hℓ : 0 < ℓ) (hM₀ : 0 ≤ M) :
    ∃ G ≥ 0, ∀ A : Coeff d m, Elliptic ℓ A → SmoothCoefficients A → CoefficientBound 0 M A →
      ∀ (n : Point d) (κ : ℝ), ‖n‖ = 1 → 0 < κ →
      (∀ z : Fin d → ℤ, z ≠ 0 → κ * ‖lattice z‖ ^ (-2 : ℝ) ≤ ‖project n (lattice z)‖) →
      ∀ v : LiftFunction d m, LiftClass n v → LiftEquation A n v →
      ∀ H : ℝ → ℝ, (∀ t, 0 ≤ H t) → IntegrableOn (fun t => H t ^ 2) (Ioi (0 : ℝ)) →
      (∀ t ≥ 0, ∀ i θ, ‖iteratedFDeriv ℝ k (liftDeriv n i v) (θ, t)‖ ≤ H t) →
      ∀ L : ℝ, 1 ≤ L → ∀ R : ℝ, 0 < R →
      (∫ s in Ioi R, energyDensity n v s) ≤
        G / κ * (L ^ 2 * energyDensity n v R + (L ^ (2 * k - 2))⁻¹ * H R ^ 2) := by
  obtain ⟨C₀, hC₀, hphase⟩ := phaseSmallDivisor d m k hk
  let K := (d : ℝ) * (m * (d * m * M))
  let G := K * Real.sqrt C₀ / ℓ
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  refine ⟨G, hG, ?_⟩
  intro A hA hsA hMA n κ hn hκ hdio v hv he H hH₀ hHi hHp
  let e := energyDensity n v
  let b := facePair A n v
  let g := bulkPair A n v
  have hW := gradMem hv
  have hWsq := (memLp_two_iff_integrable_sq_norm hW.aestronglyMeasurable).1 hW
  have hei : IntegrableOn e (Ioi (0 : ℝ)) := hWsq.integral_prod_right
  have he₀ t : 0 ≤ e t := integral_nonneg fun _ => sq_nonneg _
  have hag (t) (ht : 0 < t) : HasDerivAt b (-g t) t := (fluxIdentities hsA hv he ht).2
  obtain ⟨hg, hcol⟩ := bulkIntegrable hsA hA hM₀ hMA hv
  have hfb L (hL : 1 ≤ L) (t : ℝ) (ht : 0 < t) :
      |b t| ≤ ℓ * G / κ * (L ^ 2 * e t + (L ^ (2 * k - 2))⁻¹ * H t ^ 2) := by
    have hz := hphase n κ hn hκ hdio v hv t (H t) L ht.le (hH₀ t) hL (hHp t ht.le)
    refine (faceBound hsA hM₀ hMA hn hv he ht).trans ?_
    have hh := Real.sqrt_le_sqrt hz
    rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
      Real.sqrt_sq hκ.le] at hh
    refine (mul_le_mul_of_nonneg_left hh (mul_nonneg hK (Real.sqrt_nonneg _))).trans ?_
    calc
      _ = ℓ * G / κ * (Real.sqrt (e t) *
          Real.sqrt (L ^ 4 * e t + (L ^ (2 * k - 4))⁻¹ * H t ^ 2)) := by
        change K * Real.sqrt (e t) * (Real.sqrt C₀ / κ *
          Real.sqrt (L ^ 4 * e t + (L ^ (2 * k - 4))⁻¹ * H t ^ 2)) = _
        have heq : ℓ * G / κ = K * Real.sqrt C₀ / κ := by
          unfold G
          field_simp
        rw [heq]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (youngCut k hk (by linarith)
        (he₀ t)) (by positivity)
  have hbm : AEStronglyMeasurable (fun t => |b t|) (volume.restrict (Ioi 0)) := by
    have hc : ContinuousOn (fun t => |b t|) (Ioi (0 : ℝ)) :=
      fun t ht => (continuous_abs.continuousAt.comp (hag t ht).continuousAt).continuousWithinAt
    exact hc.aestronglyMeasurable measurableSet_Ioi
  have hbi : IntegrableOn (fun t => |b t|) (Ioi (0 : ℝ)) := by
    refine ((hei.add hHi).const_mul (ℓ * G / κ)).mono' hbm ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    simpa [abs_abs] using hfb 1 le_rfl t ht
  have hcut L (hL : 1 ≤ L) R (hR : 0 < R) :
      (∫ s in Ioi R, e s) ≤ G / κ * (L ^ 2 * e R + (L ^ (2 * k - 2))⁻¹ * H R ^ 2) := by
    have hh := (tailFromFace hei hg hag hbi hcol hR).trans (hfb L hL R hR)
    apply le_of_mul_le_mul_left ?_ hℓ
    simpa only [mul_div_assoc, mul_assoc] using hh
  exact hcut


private theorem decayFromCutoff {e H : ℝ → ℝ} {U G κ : ℝ} {k q : ℕ}
    (hk : 4 * q ≤ 2 * k - 2)
    (hei : IntegrableOn e (Ioi (0 : ℝ))) (he₀ : ∀ t, 0 ≤ e t)
    (hE : (∫ t in Ioi (0 : ℝ), e t) ≤ U)
    (hHi : IntegrableOn (fun t => H t ^ 2) (Ioi (0 : ℝ)))
    (hHU : (∫ t in Ioi (0 : ℝ), H t ^ 2) ≤ U)
    (hU : 0 < U) (hG : 0 ≤ G) (hκ : 0 < κ)
    (hcut : ∀ L, 1 ≤ L → ∀ R, 0 < R →
      (∫ s in Ioi R, e s) ≤ G / κ * (L ^ 2 * e R + (L ^ (2 * k - 2))⁻¹ * H R ^ 2))
    {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in Ioi T, e t) ≤ U * (1 + 16 * (1 + 2 * G * 16 ^ q)) ^ q / (1 + κ * T) ^ q := by
  let a : ℝ := 1 + 2 * G * 16 ^ q
  let E := fun t => ∫ s in Ioi (t / κ), e s
  have ha : 1 ≤ a := by
    dsimp [a]
    linarith [mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hG) (pow_nonneg (by norm_num : 0 ≤ (16 : ℝ)) q)]
  have hap : 0 < a := by linarith
  have hm {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : E t ≤ E s :=
    setIntegral_mono_set (hei.mono_set (Ioi_subset_Ioi (div_nonneg hs hκ.le)))
      (ae_of_all _ he₀) (ae_of_all _ (Ioi_subset_Ioi (div_le_div_of_nonneg_right hst hκ.le)))
  have hBt s (hs : 0 ≤ s) : E s ≤ U := by
    refine (hm le_rfl hs).trans ?_
    simpa [E] using hE
  have haG : G / a ≤ ((16 : ℝ) ^ q)⁻¹ / 2 := by
    rw [← one_div, div_div]
    apply (div_le_div_iff₀ hap (by positivity)).2
    dsimp [a]
    linarith
  have hstep (j : ℕ) : E (a * 16 ^ (j + 1)) ≤ (16 ^ q)⁻¹ / 2 *
      (E (a * 16 ^ j) + U / (16 ^ q) ^ j) := by
    let R : ℝ := a * 16 ^ j / κ
    let L : ℝ := 2 ^ j
    have hR : 0 < R := by positivity
    have hL : 1 ≤ L := one_le_pow₀ (by norm_num)
    have hrw : a * 16 ^ (j + 1) / κ = 16 * R := by unfold R; rw [pow_succ]; ring
    change (∫ s in Ioi (a * 16 ^ (j + 1) / κ), e s) ≤ _
    rw [hrw]
    refine (cutoffRecurrence hei he₀ hHi hHU hG hκ hcut L hL R hR).trans ?_
    have hL₁ : L ^ 2 ≤ (16 : ℝ) ^ j := by
      have heq : L ^ 2 = (4 : ℝ) ^ j := by
        unfold L
        rw [← pow_mul, Nat.mul_comm j, pow_mul]
        norm_num
      rw [heq]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hL₂ : (L ^ (2 * k - 2))⁻¹ ≤ (((16 : ℝ) ^ q) ^ j)⁻¹ := by
      apply inv_anti₀ (by positivity)
      calc
        ((16 : ℝ) ^ q) ^ j = 2 ^ (j * (4 * q)) := by
          rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, ← pow_mul, ← pow_mul, Nat.mul_comm j, Nat.mul_assoc]
        _ ≤ 2 ^ (j * (2 * k - 2)) := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left j hk)
        _ = _ := by unfold L; rw [pow_mul]
    have hEr : 0 ≤ E (a * 16 ^ j) := integral_nonneg fun _ => he₀ _
    have hR_eq : κ * R = a * 16 ^ j := by unfold R; field_simp
    calc
      _ ≤ G / (κ * R) *
          (16 ^ j * E (a * 16 ^ j) + (((16 : ℝ) ^ q) ^ j)⁻¹ * U) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_right hL₁ hEr) (mul_le_mul_of_nonneg_right hL₂ hU.le))
          (by positivity)
      _ ≤ G / (κ * R) *
          (16 ^ j * (E (a * 16 ^ j) + U / (16 ^ q) ^ j)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [mul_add, inv_mul_eq_div]
        exact add_le_add le_rfl (le_mul_of_one_le_left
          (show 0 ≤ U / ((16 : ℝ) ^ q) ^ j by positivity) (one_le_pow₀ (n := j) (by norm_num : (1 : ℝ) ≤ 16)))
      _ = G / a * (E (a * 16 ^ j) + U / (16 ^ q) ^ j) := by rw [hR_eq]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right haG (by positivity)
  have htail := dyadicDecay q hU ha hm hBt hstep (κ * T) (mul_nonneg hκ.le hT)
  have hTE : E (κ * T) = ∫ t in Ioi T, e t := by
    unfold E
    rw [mul_comm κ T, mul_div_cancel_right₀ _ hκ.ne']
  rw [hTE] at htail
  exact htail


private theorem tailMeasure (d : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    (cylinderMeasure d).restrict {z | T < z.2} =
      (torus d).prod (volume.restrict (Ioi T)) := by
  have hs : {z : Arg d | T < z.2} = univ ×ˢ Ioi T := by ext; simp
  rw [hs, cylinderMeasure, ← Measure.prod_restrict, Measure.restrict_univ,
    Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.2 (Ioi_subset_Ioi hT)]

private theorem tailNorm {n : Point d} {v : LiftFunction d m} (hv : LiftClass n v)
    {T : ℝ} (hT : 0 ≤ T) :
    normLp 2 ((cylinderMeasure d).restrict {z | T < z.2}) (grad (n := n) v) ^ 2 =
      ∫ t in Ioi T, energyDensity n v t := by
  have hm := (gradMem hv).mono_measure (Measure.restrict_le_self (s := {z | T < z.2}))
  rw [normLpTwoSq hm, tailMeasure d hT]
  apply integral_prod_symm
  rw [← tailMeasure d hT]
  exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm

/-- SZ16 L1089–1104, PROOF §7.3. Phase weights split at the frequency
cutoff, which increases by one octave for each four depth doublings. -/
public theorem LiftTailEnergy.of_inputs (hslab : LiftGradSlab.Stmt) : LiftTailEnergy.Stmt := by
  intro d P _ m ℓ M B hℓ hM₀
  let k := 8 * (P + 1)
  let q := 2 * P
  obtain ⟨G, hG, hcut⟩ := tailCutoff d m k (by dsimp [k]; omega) ℓ M hℓ hM₀
  obtain ⟨C, hC, hhigh⟩ := hslab d k m
  let U := 1 + (max B 0) ^ 2 + d * (C * max B 0) ^ 2
  let a : ℝ := 1 + 2 * G * 16 ^ q
  have hU : 0 < U := by dsimp [U]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨Real.sqrt U * (1 + 16 * a) ^ P, by positivity, ?_⟩
  intro A hA hsA hMA n κ hn hκ _ hdio v hv he hB T hT
  have hjet := (jetMono (n := n) v (show k + d + 3 ≤ k + d + 6 by omega)).trans hB
  obtain ⟨H, hH₀, hHi, hHU, hHp⟩ := highEnvelope hC (hjet.trans (le_max_left B 0))
    (hhigh n v hv).1 (hhigh n v hv).2
  have hW := gradMem hv
  have hWsq := (memLp_two_iff_integrable_sq_norm hW.aestronglyMeasurable).1 hW
  have hei : IntegrableOn (energyDensity n v) (Ioi (0 : ℝ)) := hWsq.integral_prod_right
  have he₀ t : 0 ≤ energyDensity n v t := integral_nonneg fun _ => sq_nonneg _
  have hE : (∫ t in Ioi (0 : ℝ), energyDensity n v t) ≤ U := by
    rw [show (∫ t in Ioi (0 : ℝ), energyDensity n v t) =
        ∫ z, ‖grad (n := n) v z‖ ^ 2 ∂cylinderMeasure d from (integral_prod_symm _ hWsq).symm]
    refine (totalEnergy hv (k + d + 6)).trans
      ((pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => lpNorm_nonneg)
        (hB.trans (le_max_left B 0)) 2).trans ?_)
    dsimp [U]
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (sq_nonneg (C * max B 0))]
  have hHU' : (∫ t in Ioi (0 : ℝ), H t ^ 2) ≤ U := hHU.trans (by dsimp [U]; linarith [sq_nonneg (max B 0)])
  have htail := decayFromCutoff (k := k) (q := q) (by dsimp [k, q]; omega)
    hei he₀ hE hHi hHU' hU hG hκ (hcut A hA hsA hMA n κ hn hκ hdio v hv he H hH₀ hHi hHp) hT
  refine ⟨?_, ?_⟩
  · simpa only [exponent, ENNReal.ofReal_ofNat] using
      hW.mono_measure (Measure.restrict_le_self (s := {z | T < z.2}))
  · have hb : 0 < 1 + κ * T := by positivity
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    rw [tailNorm hv hT, Real.rpow_neg hb.le, Real.rpow_natCast, mul_pow, mul_pow,
      Real.sq_sqrt hU.le, ← pow_mul, inv_pow, ← pow_mul, ← div_eq_mul_inv]
    simpa [q, a, Nat.mul_comm] using htail



end BoundaryLayers
