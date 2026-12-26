/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
/-
Proof pattern from Mathlib/MeasureTheory/Function/BorelGrowth.lean.
Copyright (c) 2026 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BoundaryLayers.Statements.Lift.Physical
public import BoundaryLayers.Statements.Lift.Solve
public import BoundaryLayers.Statements.Lip.Iteration
public import BoundaryLayers.Statements.Lip.Dual
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Found.SurfaceGraphArea.Main
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.Main
import BoundaryLayers.Proofs.Found.UnitBallWitnessAndSupportingCaps.Main
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Estimates on physical leaves. The projected energy orders come from
AKMP L807–838 and SZ17 L1232–1253, with inward depth as in PROOF §§7.1–7.2. -/

open Set Filter MeasureTheory
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers

/-- Uniform gradients through depth one, using the homogeneous energy estimate
at order `d+3` and the phase datum bound at order `d+4`. -/
public theorem liftGradientDepthOne (hslab : LiftGradSlab.Stmt)
    (henergy : LiftHomogeneousEnergy.Stmt) {d : ℕ} (hd : 2 ≤ d)
    (m : ℕ) {ell M : ℝ} (hell : 0 < ell) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ A : Coeff d m, Elliptic ell A → SmoothCoefficients A →
      CoefficientBound (2 * d + 6) M A →
    ∀ (n : Point d), ‖n‖ = 1 →
      (∀ (g : Field d m) (v : LiftFunction d m) (B : ℝ),
        TorusSmooth g → CellJetBound (d + 4) B g → DirichletLift A n g v →
        ∀ i θ t, 0 ≤ t → t ≤ 1 → ‖liftDeriv n i v (θ, t)‖ ≤ C * B / (1 + t)) ∧
      (Diophantine n →
        ∀ (f : Fin d → Fin d → Field d m) (v : LiftFunction d m) (B : ℝ),
          (∀ i j, TorusSmooth (f i j) ∧ CellJetBound (d + 4) B (f i j)) →
          NeumannLift A n (liftTangentDatum n f) v →
          ∀ i θ t, 0 ≤ t → t ≤ 1 → ‖liftDeriv n i v (θ, t)‖ ≤ C * B / (1 + t)) := by
  obtain ⟨S, hS, hSbound⟩ := hslab d 0 m
  obtain ⟨E, hE, hEbound⟩ := henergy d (d + 3) hd m ell M hell hM
  refine ⟨2 * (S * E), by positivity, ?_⟩
  intro A hA hAs hAb n hn
  have hcoeff : CoefficientBound (d + 3) M A := by
    intro r hr x i j α β
    exact hAb r (by omega) x i j α β
  obtain ⟨hD, hN⟩ := hEbound A hA hAs hcoeff n hn
  have bound (v : LiftFunction d m) (B : ℝ) (hv : LiftClass n v)
      (hvE : liftGradJet n v (d + 3) ≤ E * B) (i : Fin d) (θ : Point d)
      {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
      ‖liftDeriv n i v (θ, t)‖ ≤ 2 * (S * E) * B / (1 + t) := by
    have h := (hSbound n v hv).1 i θ t ht
    have hj : ‖liftDeriv n i v (θ, t)‖ ≤ S * (E * B) := by
      have h₀ : ‖liftDeriv n i v (θ, t)‖ ≤ S * liftGradJet n v (d + 3) := by
        simpa only [norm_iteratedFDeriv_zero, zero_add] using h
      exact h₀.trans (mul_le_mul_of_nonneg_left hvE hS.le)
    apply (le_div_iff₀ (by positivity : 0 < 1 + t)).2
    calc
      ‖liftDeriv n i v (θ, t)‖ * (1 + t) ≤ ‖liftDeriv n i v (θ, t)‖ * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ ≤ S * (E * B) * 2 := mul_le_mul_of_nonneg_right hj (by norm_num)
      _ = 2 * (S * E) * B := by ring
  exact ⟨fun g v B hg hgb hv i θ t ht ht' =>
    bound v B hv.1 (hD g v B hg hgb hv) i θ ht ht',
    fun hdio f v B hf hv i θ t ht ht' =>
      bound v B hv.1 (hN hdio f v B hf hv) i θ ht ht'⟩

variable {d m : ℕ}

/-- A square-integrable majorant of the full spatial derivative on every
leaf of a fixed lifted profile. PROOF §§7.2–7.3. -/
public theorem liftLeafGradientEnvelope
    (hcalculus : LiftLeafCalculus.Stmt) (hslab : LiftGradSlab.Stmt)
    {A : Coeff d m} (hA : SmoothCoefficients A) {n : Point d} (hn : ‖n‖ = 1)
    {v : LiftFunction d m} (hv : LiftClass n v) :
    ∃ S : ℝ → ℝ, MemLp S 2 (volume.restrict (Ioi 0)) ∧
      (∀ t, 0 ≤ t → 0 ≤ S t) ∧
      ∀ (a : ℝ) (s x : Point d), inner ℝ x n ≤ a →
        ‖fderiv ℝ (liftLeaf n a s v) x‖ ≤ S (a - inner ℝ x n) := by
  obtain ⟨C, _, hbound⟩ := hslab d 0 m
  let row (i : Fin d) (t : ℝ) :=
    sSup (range fun θ : Point d => ‖iteratedFDeriv ℝ 0 (liftDeriv n i v) (θ, t)‖)
  have hrow (i : Fin d) (θ : Point d) {t : ℝ} (ht : 0 ≤ t) :
      ‖iteratedFDeriv ℝ 0 (liftDeriv n i v) (θ, t)‖ ≤ row i t := by
    change _ ≤ sSup (range fun y : Point d => ‖iteratedFDeriv ℝ 0 (liftDeriv n i v) (y, t)‖)
    refine le_csSup ?_ (mem_range_self θ)
    refine ⟨C * liftGradJet n v (d + 3), ?_⟩
    rintro _ ⟨y, rfl⟩
    simpa only [zero_add] using (hbound n v hv).1 i y t ht
  have hnonneg (i : Fin d) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ row i t :=
    (norm_nonneg _).trans (hrow i 0 ht)
  have hmem (i : Fin d) : MemLp (row i) 2 (volume.restrict (Ioi 0)) := by
    have hi : Integrable (fun t => row i t ^ 2) (volume.restrict (Ioi 0)) :=
      ((hbound n v hv).2 i).1
    have hmeas : AEStronglyMeasurable (row i) (volume.restrict (Ioi 0)) := by
      apply (Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable).congr
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))]
        with t ht
      exact Real.sqrt_sq (hnonneg i t (le_of_lt ht))
    exact (memLp_two_iff_integrable_sq hmeas).2 hi
  refine ⟨fun t => (d : ℝ) * ∑ i, row i t, ?_, ?_, ?_⟩
  · exact (memLp_finsetSum Finset.univ (fun i _ => hmem i)).const_mul _
  · intro t ht
    exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ => hnonneg i t ht)
  · intro a s x hx
    have h := (hcalculus d m A hA n s a hn v hv.1).2.2.2.2.2 0 x hx
    rw [zero_add, norm_iteratedFDeriv_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => hrow i _ (sub_nonneg.mpr hx)) (Nat.cast_nonneg _))

private theorem inwardLine (n θ : Point d) (hn : ‖n‖ = 1) (t : ℝ) :
    inner ℝ (θ - t • n) n = inner ℝ θ n - t := by
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]

/-- The fundamental theorem of calculus along inward rays gives the sublinear
value growth used in both cutoff arguments. PROOF §7.2. -/
public theorem liftGrowthInDepth (hcalculus : LiftLeafCalculus.Stmt)
    (hslab : LiftGradSlab.Stmt) {A : Coeff d m} (hA : SmoothCoefficients A)
    {n : Point d} (hn : ‖n‖ = 1) {v : LiftFunction d m} (hv : LiftClass n v) :
    ∃ K ≥ 0, ∀ (θ : Point d) (t : ℝ), 0 ≤ t →
      ‖v (θ, t) - v (θ, 0)‖ ≤ K * Real.sqrt t := by
  obtain ⟨S, hS, hSnonneg, hgrad⟩ := liftLeafGradientEnvelope hcalculus hslab hA hn hv
  refine ⟨Real.sqrt (∫ t in Ioi (0 : ℝ), S t ^ 2), Real.sqrt_nonneg _, ?_⟩
  intro θ t ht
  let u := liftLeaf n (inner ℝ θ n) 0 v
  let x : ℝ → Point d := fun r => θ - r • n
  have hu : SmoothNear {y | inner ℝ y n ≤ inner ℝ θ n} u :=
    (hcalculus d m A hA n 0 (inner ℝ θ n) hn v hv.1).1
  have hx (r : ℝ) (hr : 0 ≤ r) : inner ℝ (x r) n ≤ inner ℝ θ n := by
    rw [show inner ℝ (x r) n = inner ℝ θ n - r from inwardLine n θ hn r]
    linarith
  have hvalue (r : ℝ) : u (x r) = v (θ, r) := by
    simp only [u, liftLeaf, x, inwardLine n θ hn, sub_sub_cancel, sub_add_cancel, add_zero]
  let D : ℝ → Value m := fun r => fderiv ℝ u (x r) (-n)
  have hdiff (r : ℝ) : HasDerivAt x (-n) r := by
    have h := (hasDerivAt_const r θ).sub ((hasDerivAt_id r).smul_const n)
    change HasDerivAt (fun y => θ - y • n) (0 - (1 : ℝ) • n) r at h
    simpa only [x, zero_sub, one_smul] using h
  obtain ⟨U, hU, hsub, huU⟩ := hu
  have hder (r : ℝ) (hr : r ∈ Set.uIcc 0 t) : HasDerivAt (fun r => u (x r)) (D r) r := by
    rw [Set.uIcc_of_le ht] at hr
    have hm : x r ∈ U := hsub (hx r hr.1)
    exact ((huU.contDiffAt (hU.mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r (hdiff r)
  have hD : IntervalIntegrable D volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.clm_apply _ continuousOn_const
    refine (huU.fderiv_of_isOpen hU (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).continuousOn.comp
      (fun r hr => (hdiff r).continuousAt.continuousWithinAt) ?_
    intro r hr
    rw [Set.uIcc_of_le ht] at hr
    exact hsub (hx r hr.1)
  have hν : volume.restrict (Ioc 0 t) ≤ volume.restrict (Ioi 0) :=
    Measure.restrict_mono (fun _ hr => hr.1) le_rfl
  have hSlocal := hS.mono_measure hν
  have hconst : MemLp (fun _ : ℝ => (1 : ℝ)) 2 (volume.restrict (Ioc 0 t)) := memLp_const _
  have hbound : ∀ᵐ r ∂(volume.restrict (Ioc 0 t)), ‖D r‖ ≤ S r := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc 0 t))]
      with r hr
    have h := hgrad (inner ℝ θ n) 0 (x r) (hx r hr.1.le)
    rw [show inner ℝ (x r) n = inner ℝ θ n - r from inwardLine n θ hn r, sub_sub_cancel] at h
    exact (by simpa only [norm_neg, hn, mul_one] using
      ContinuousLinearMap.le_opNorm (fderiv ℝ u (x r)) (-n) :
        ‖D r‖ ≤ ‖fderiv ℝ u (x r)‖).trans h
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc 0 t)] S := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc 0 t))]
      with r hr
    exact hSnonneg r hr.1.le
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg (Real.HolderConjugate.two_two)
    hnonneg (Filter.Eventually.of_forall fun _ => zero_le_one) (by simpa using hSlocal)
    (by simpa using hconst)
  have hSq : Integrable (fun r => S r ^ 2) (volume.restrict (Ioi 0)) :=
    (memLp_two_iff_integrable_sq hS.aestronglyMeasurable).1 hS
  have hSq_le : (∫ r in Ioc (0 : ℝ) t, S r ^ 2) ≤ ∫ r in Ioi (0 : ℝ), S r ^ 2 :=
    integral_mono_measure hν (Filter.Eventually.of_forall fun _ => sq_nonneg _) hSq
  rw [← hvalue t, ← hvalue 0, ← intervalIntegral.integral_eq_sub_of_hasDerivAt hder hD,
    intervalIntegral.integral_of_le ht]
  refine (norm_integral_le_of_norm_le (hSlocal.integrable (by norm_num)) hbound).trans ?_
  have hlocal : (∫ r in Ioc (0 : ℝ) t, S r) ≤
      Real.sqrt (∫ r in Ioc (0 : ℝ) t, S r ^ 2) * Real.sqrt t := by
    simpa [Real.sqrt_eq_rpow, Real.rpow_two, Real.volume_Ioc, ENNReal.toReal_ofReal, sub_zero, ht]
      using hholder
  exact hlocal.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hSq_le) (Real.sqrt_nonneg _))

/-- The first gradient jet prevents narrow spikes in the phase supremum.
Its square-integrable envelope therefore forces uniform gradient decay for a
fixed profile as the distance to the plane grows. PROOF §7.2. -/
public theorem liftLeafGradientDecay
    (hcalculus : LiftLeafCalculus.Stmt) (hslab : LiftGradSlab.Stmt)
    {A : Coeff d m} (hA : SmoothCoefficients A) {n : Point d} (hn : ‖n‖ = 1)
    {v : LiftFunction d m} (hv : LiftClass n v) (a : ℝ) (s : Point d) :
    let u := liftLeaf n a s v
    (∃ P ≥ 0, ∀ x, inner ℝ x n ≤ a → ‖fderiv ℝ u x‖ ≤ P) ∧
    ∀ ε > (0 : ℝ), ∃ T, ∀ x, T ≤ a - inner ℝ x n → ‖fderiv ℝ u x‖ ≤ ε := by
  let u := liftLeaf n a s v
  obtain ⟨S, hS, hSnonneg, hgrad⟩ := liftLeafGradientEnvelope hcalculus hslab hA hn hv
  have hleaf := hcalculus d m A hA n s a hn v hv.1
  have hjet (r : ℕ) : ∃ P ≥ 0, ∀ x, inner ℝ x n ≤ a →
      ‖iteratedFDeriv ℝ (r + 1) u x‖ ≤ P := by
    obtain ⟨C, hC, hCbound⟩ := hslab d r m
    let Q := C * liftGradJet n v (r + d + 3)
    have hQ : 0 ≤ Q := mul_nonneg hC.le
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => lpNorm_nonneg)
    refine ⟨(d : ℝ) * ∑ _ : Fin d, Q, ?_, ?_⟩
    · exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => hQ)
    · intro x hx
      exact (hleaf.2.2.2.2.2 r x hx).trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ => (hCbound n v hv).1 i _ _ (sub_nonneg.mpr hx))
        (Nat.cast_nonneg _))
  have hPbound : ∃ P ≥ 0, ∀ x, inner ℝ x n ≤ a → ‖fderiv ℝ u x‖ ≤ P := by
    obtain ⟨P, hP, hp⟩ := hjet 0
    refine ⟨P, hP, fun x hx => ?_⟩
    have hp' : ‖iteratedFDeriv ℝ 1 u x‖ ≤ P := hp x hx
    rw [norm_iteratedFDeriv_one] at hp'
    exact hp'
  refine ⟨hPbound, ?_⟩
  obtain ⟨L, hL, hLj⟩ := hjet 1
  let C := {x : Point d | inner ℝ x n ≤ a}
  have hconvex : Convex ℝ C := by
    apply convex_halfSpace_le (𝕜 := ℝ) _ a
    exact { map_add := fun x y => inner_add_left x y n,
            map_smul := fun k x => real_inner_smul_left x n k }
  have hsmooth : SmoothNear C u := hleaf.1
  obtain ⟨U, hU, hCU, huU⟩ := hsmooth
  have hUD := huU.fderiv_of_isOpen hU (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)
  have hlip {x y : Point d} (hx : x ∈ C) (hy : y ∈ C) :
      ‖fderiv ℝ u y - fderiv ℝ u x‖ ≤ L * ‖y - x‖ := by
    apply Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) _ _ hconvex hx hy
    · intro z hz
      exact (hUD.contDiffAt (hU.mem_nhds (hCU hz))).differentiableAt (by simp)
    · intro z hz
      simpa only [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv] using hLj z hz
  intro ε hε
  let b := ε / (2 * (L + 1))
  have hb : 0 < b := by dsimp [b]; positivity
  have hbL : L * b ≤ ε / 2 := by
    have heq : (L + 1) * b = ε / 2 := by
      dsimp [b]
      field_simp
    linarith
  have hSq : IntegrableOn (fun r => S r ^ 2) (Ioi (0 : ℝ)) :=
    (memLp_two_iff_integrable_sq hS.aestronglyMeasurable).1 hS
  have hlim : Tendsto (fun t : ℝ => ∫ r in Ioi t, S r ^ 2) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually
    (gt_mem_nhds (show 0 < b * (ε / 2) ^ 2 by positivity)))
  refine ⟨max 0 T, fun x hx => ?_⟩
  let t := a - inner ℝ x n
  have ht : 0 ≤ t := (le_max_left 0 T).trans hx
  have hxC : x ∈ C := sub_nonneg.mp ht
  by_contra! hlarge
  let I := Ioc t (t + b)
  have hsub : I ⊆ Ioi t := fun _ hr => hr.1
  have hSqTail := hSq.mono_set (Ioi_subset_Ioi ht)
  have hν : volume.restrict I ≤ volume.restrict (Ioi t) :=
    Measure.restrict_mono hsub le_rfl
  have hlower : ∀ r ∈ I, (ε / 2) ^ 2 ≤ S r ^ 2 := by
    intro r hr
    let y := x - (r - t) • n
    have hy : a - inner ℝ y n = r := by
      change a - inner ℝ (x - (r - t) • n) n = r
      rw [inwardLine n x hn]
      dsimp [t]
      ring
    have hr0 : 0 ≤ r := ht.trans hr.1.le
    have hyC : y ∈ C := sub_nonneg.mp (hy ▸ hr0)
    have hyx : ‖y - x‖ = r - t := by
      have heq : y - x = -((r - t) • n) := by dsimp only [y]; abel
      rw [heq, norm_neg, norm_smul, hn, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hr.1.le)]
    have hdiff : ‖fderiv ℝ u y - fderiv ℝ u x‖ ≤ ε / 2 := by
      exact (hlip hxC hyC).trans ((mul_le_mul_of_nonneg_left
        (by rw [hyx]; linarith [hr.2]) hL).trans hbL)
    have hty : ‖fderiv ℝ u y‖ ≤ S r := by simpa only [hy] using hgrad a s y hyC
    have htriangle := norm_sub_norm_le (fderiv ℝ u x) (fderiv ℝ u y)
    rw [norm_sub_rev] at htriangle
    nlinarith [hSnonneg r hr0]
  have hlowint : b * (ε / 2) ^ 2 ≤ ∫ r in I, S r ^ 2 := by
    have hmono := integral_mono_ae
      (integrable_const (μ := volume.restrict I) ((ε / 2) ^ 2))
      (hSqTail.mono_set hsub)
      ((ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := t) (b := t + b))).mono
        (fun r hr => hlower r hr))
    simpa [I, setIntegral_const, measureReal_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal, hb.le] using hmono
  have hhighint : (∫ r in I, S r ^ 2) ≤ ∫ r in Ioi t, S r ^ 2 :=
    integral_mono_measure hν (Eventually.of_forall fun _ => sq_nonneg _) hSqTail
  exact (not_le_of_gt (hT t ((le_max_right 0 T).trans hx))) (hlowint.trans hhighint)

/-- Both bulk cutoff errors vanish under the corresponding pointwise bounds.
Rescale to a fixed half-ball and use dominated convergence with the depth
growth and gradient decay. PROOF §7.2. -/
public theorem liftLeafCutoffLimit
    (hcalculus : LiftLeafCalculus.Stmt) (hslab : LiftGradSlab.Stmt)
    {A : Coeff d m} (hA : SmoothCoefficients A) {n : Point d} (hn : ‖n‖ = 1)
    {v : LiftFunction d m} (hv : LiftClass n v) (a : ℝ) (s q : Point d)
    (hq : inner ℝ q n = a)
    (e : ℝ → Point d → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hcont : ∀ᶠ R in atTop, ContinuousOn (e R) (halfSpace n a))
    (hsize : ∀ᶠ R in atTop, ∀ x ∈ halfSpace n a ∩ Metric.ball q (2 * R),
      ‖e R x‖ ≤ C * (‖liftLeaf n a s v x‖ / R + ‖fderiv ℝ (liftLeaf n a s v) x‖) / R ^ d) :
    Tendsto (fun R : ℝ => ∫ x in halfSpace n a ∩ Metric.ball q (2 * R), e R x) atTop (𝓝 0) := by
  let u := liftLeaf n a s v
  let H := halfSpace n 0 ∩ Metric.ball (0 : Point d) 2
  let D := fun R : ℝ => halfSpace n a ∩ Metric.ball q (2 * R)
  let y := fun (R : ℝ) (z : Point d) => q + R • z
  let F := fun (R : ℝ) (z : Point d) => R ^ d * e R (y R z)
  have halfMeas (b : ℝ) : MeasurableSet (halfSpace n b) :=
    (isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet
  have hH : MeasurableSet H := (halfMeas 0).inter measurableSet_ball
  have hD (R : ℝ) : MeasurableSet (D R) := (halfMeas a).inter measurableSet_ball
  have hdepth (R : ℝ) (z : Point d) :
      a - inner ℝ (y R z) n = R * (-inner ℝ z n) := by
    simp only [y, inner_add_left, hq, real_inner_smul_left]
    ring
  have hy (R : ℝ) (hR : 0 < R) (z : Point d) : y R z ∈ D R ↔ z ∈ H := by
    have hdist : dist (y R z) q = R * ‖z‖ := by
      rw [dist_eq_norm, show y R z - q = R • z by dsimp [y]; abel,
        norm_smul, Real.norm_of_nonneg hR.le]
    change (inner ℝ (y R z) n < a ∧ dist (y R z) q < 2 * R) ↔
      (inner ℝ z n < 0 ∧ dist z 0 < 2)
    have hi : inner ℝ (y R z) n < a ↔ inner ℝ z n < 0 := by
      rw [← sub_pos, hdepth, mul_pos_iff_of_pos_left hR, neg_pos]
    rw [hi, hdist, dist_zero_right, mul_comm (2 : ℝ) R, mul_lt_mul_iff_right₀ hR]
  let μ := volume.restrict H
  have : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact (measure_mono inter_subset_right).trans_lt measure_ball_lt_top
  obtain ⟨K, hK, hgrowth⟩ := liftGrowthInDepth hcalculus hslab hA hn hv
  obtain ⟨⟨P, _, hPbound⟩, hdecay⟩ := liftLeafGradientDecay hcalculus hslab hA hn hv a s
  have htorus : TorusSmooth (fun θ => v (θ, 0)) := by
    refine ⟨contDiff_iff_contDiffAt.2 ?_, hv.2.1 0 le_rfl⟩
    intro θ
    obtain ⟨U, hU, hsub, hUdiff⟩ := hv.1
    have hmem : (θ, (0 : ℝ)) ∈ U := hsub (by simp [cylinder])
    exact (hUdiff.contDiffAt (hU.mem_nhds hmem)).comp θ
      (contDiff_id.prodMk contDiff_const).contDiffAt
  obtain ⟨B, _, hB⟩ := (TorusSmoothData.proof d _ htorus).2 0
  have htrace (θ : Point d) : ‖v (θ, 0)‖ ≤ B := hB [] (by simp) θ
  let W := fun R : ℝ => B / R + (K * Real.sqrt 2) * (Real.sqrt R)⁻¹
  have hWlim : Tendsto W atTop (𝓝 0) := by
    have hinv : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hsqrt := Real.tendsto_sqrt_atTop.inv_tendsto_atTop
    simpa [W, div_eq_mul_inv] using (hinv.const_mul B).add (hsqrt.const_mul (K * Real.sqrt 2))
  have hvbound (R : ℝ) (hR : 0 < R) (z : Point d) (hz : z ∈ H) :
      ‖u (y R z)‖ / R ≤ W R := by
    let t := a - inner ℝ (y R z) n
    have ht : 0 ≤ t := sub_nonneg.mpr ((hy R hR z).2 hz).1.le
    have ht' : t ≤ 2 * R := by
      have hl : -inner ℝ z n ≤ ‖z‖ := (neg_le_abs _).trans (by
        simpa only [hn, mul_one] using abs_real_inner_le_norm z n)
      have hb : ‖z‖ < 2 := by simpa only [Metric.mem_ball, dist_zero_right] using hz.2
      change a - inner ℝ (y R z) n ≤ _
      rw [hdepth, mul_comm (2 : ℝ) R]
      exact mul_le_mul_of_nonneg_left (hl.trans hb.le) hR.le
    let θ := y R z + t • n + s
    have hg := hgrowth θ t ht
    have hv' : ‖u (y R z)‖ ≤ B + K * Real.sqrt (2 * R) := by
      change ‖v (θ, t)‖ ≤ _
      linarith [norm_sub_norm_le (v (θ, t)) (v (θ, 0)), htrace θ,
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht') hK]
    refine (div_le_div_of_nonneg_right hv' hR.le).trans_eq ?_
    have hs : Real.sqrt R ≠ 0 := (Real.sqrt_pos.2 hR).ne'
    dsimp only [W]
    rw [add_div, Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
    field_simp
    linear_combination K * Real.sqrt 2 * (Real.sq_sqrt hR.le)
  have hmajor :
      ∀ᶠ R in atTop, ∀ z ∈ H, ‖F R z‖ ≤ C * (W R + ‖fderiv ℝ u (y R z)‖) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hsize] with R hR he z hz
    have hp : 0 < R := by linarith
    have hpoint := he (y R z) ((hy R hp z).2 hz)
    dsimp only [F]
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hp.le _)]
    calc
      R ^ d * ‖e R (y R z)‖ ≤ R ^ d *
          (C * (‖u (y R z)‖ / R + ‖fderiv ℝ u (y R z)‖) / R ^ d) :=
        mul_le_mul_of_nonneg_left hpoint (pow_nonneg hp.le _)
      _ = C * (‖u (y R z)‖ / R + ‖fderiv ℝ u (y R z)‖) := by field_simp
      _ ≤ C * (W R + ‖fderiv ℝ u (y R z)‖) :=
        mul_le_mul_of_nonneg_left (add_le_add (hvbound R hp z hz) le_rfl) hC
  have hlim : Tendsto (fun R => ∫ z, F R z ∂μ) atTop (𝓝 0) := by
    have hdct := tendsto_integral_filter_of_dominated_convergence
      (μ := μ) (l := atTop) (F := F) (f := fun _ => 0) (fun _ => C * (1 + P))
    rw [integral_zero] at hdct
    apply hdct
    · filter_upwards [eventually_ge_atTop (1 : ℝ), hcont] with R hR he
      apply ContinuousOn.aestronglyMeasurable _ hH
      apply continuousOn_const.mul
      exact he.comp (by fun_prop) (fun z hz => ((hy R (by linarith) z).2 hz).1)
    · filter_upwards [eventually_ge_atTop (1 : ℝ), hmajor,
        hWlim.eventually (gt_mem_nhds zero_lt_one)] with R hR hM hW
      filter_upwards [ae_restrict_mem (μ := volume) hH] with z hz
      exact (hM z hz).trans (mul_le_mul_of_nonneg_left
        (add_le_add hW.le (hPbound _ ((hy R (by linarith) z).2 hz).1.le)) hC)
    · exact integrable_const _
    · filter_upwards [ae_restrict_mem (μ := volume) hH] with z hz
      have hz' : 0 < -inner ℝ z n := neg_pos.mpr hz.1
      have ht : Tendsto (fun R => a - inner ℝ (y R z) n) atTop atTop := by
        simpa only [hdepth, id_eq] using (tendsto_id.atTop_mul_const hz')
      have hg : Tendsto (fun R => ‖fderiv ℝ u (y R z)‖) atTop (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨T, hT⟩ := hdecay (ε / 2) (by positivity)
        filter_upwards [ht.eventually_ge_atTop T] with R hR
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
        exact (hT (y R z) hR).trans_lt (by linarith)
      exact squeeze_zero_norm' (hmajor.mono fun _ hR => hR z hz)
        (by simpa using (hWlim.add hg).const_mul C)
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hp : 0 < R := by linarith
  have hcomp :
      (fun z => (D R).indicator (e R) (q + R • z)) =
        H.indicator (fun z => e R (y R z)) := by
    funext z
    change (D R).indicator (e R) (y R z) = _
    by_cases hz : z ∈ H
    · rw [indicator_of_mem hz, indicator_of_mem ((hy R hp z).2 hz)]
    · rw [indicator_of_notMem hz, indicator_of_notMem (fun hh => hz ((hy R hp z).1 hh))]
  have hscale := Measure.integral_comp_smul_of_nonneg volume
    (fun z => (D R).indicator (e R) (q + z)) R (hR := hp.le)
  change (∫ z, (D R).indicator (e R) (q + R • z)) = _ at hscale
  rw [hcomp, integral_indicator hH, finrank_euclideanSpace_fin, smul_eq_mul,
    integral_add_left_eq_self, integral_indicator (hD R)] at hscale
  change (∫ z in H, R ^ d * e R (y R z)) = ∫ x in D R, e R x
  rw [integral_const_mul, hscale]
  field_simp

/-- The boundary adjoint envelope has finite mass, bounded by a constant
times the reciprocal of the pole's depth. PROOF §§3.1, 3.3 and 7.2. -/
public theorem liftHalfSpaceSurfaceEnvelope (d : ℕ) (hd : 2 ≤ d) :
    ∃ C > 0, ∀ (n : Point d) (a : ℝ) (p : Point d), ‖n‖ = 1 → p ∈ halfSpace n a →
      let μ := domainSurface (halfSpace n a)
      Integrable (fun x => (dist p x ^ d)⁻¹) μ ∧
        (∫ x, (dist p x ^ d)⁻¹ ∂μ) ≤ C / (a - inner ℝ p n) := by
  classical
  obtain ⟨Ω, _⟩ := UnitBallDomain.proof d hd
  obtain ⟨L, hL, hball⟩ := DomainSurfaceBall.proof Ω hd
  refine ⟨(L * 2 ^ (d - 1)) * 2, by positivity, ?_⟩
  intro n a p hn hp
  let δ := a - inner ℝ p n
  have hδ : 0 < δ := sub_pos.mpr hp
  let D := halfSpace n a
  let μ := domainSurface D
  let ρ : ℕ → ℝ := fun k => 2 ^ k * δ
  have hρ (k : ℕ) : 0 < ρ k := by dsimp [ρ]; positivity
  have hclass : InDomainClass Ω D (fun _ => n) :=
    Or.inr (Or.inl ⟨n, hn, a, rfl, fun _ _ => rfl⟩)
  let S := fun k => Metric.ball p (ρ (k + 1)) \ Metric.ball p (ρ k)
  have hS (k : ℕ) : MeasurableSet (S k) := measurableSet_ball.diff measurableSet_ball
  have hdist : ∀ᵐ x ∂μ, δ ≤ dist p x := by
    filter_upwards [ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure (d - 1))
      (isClosed_frontier (s := D)).measurableSet] with x hx
    have hx' : inner ℝ x n = a :=
      frontier_lt_subset_eq (continuous_id.inner continuous_const) continuous_const hx
    have h := abs_real_inner_le_norm (x - p) n
    rw [inner_sub_left, hx', hn, mul_one, abs_of_pos hδ, ← dist_eq_norm, dist_comm] at h
    exact h
  -- The least-index argument follows mathlib's
  -- Mathlib/MeasureTheory/Function/BorelGrowth.lean (Apache-2.0).
  have hcover : ∀ᵐ x ∂μ, x ∈ ⋃ k, S k := by
    filter_upwards [hdist] with x hx
    have hex : ∃ k, dist p x < ρ (k + 1) := by
      have hlim : Tendsto ρ atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)).atTop_mul_const hδ
      obtain ⟨k, hk⟩ := eventually_atTop.1 (hlim.eventually_gt_atTop (dist p x))
      exact ⟨k, hk _ k.le_succ⟩
    refine mem_iUnion.2 ⟨Nat.find hex, ?_⟩
    change dist x p < ρ (Nat.find hex + 1) ∧ ¬dist x p < ρ (Nat.find hex)
    rw [dist_comm x p]
    refine ⟨Nat.find_spec hex, ?_⟩
    cases hfirst : Nat.find hex with
    | zero => simpa [ρ] using not_lt.mpr hx
    | succ k =>
      have hk : k < Nat.find hex := by rw [hfirst]; exact k.lt_succ_self
      simpa only [hfirst, Nat.succ_eq_add_one] using Nat.find_min hex hk
  let f := fun x : Point d => (dist p x ^ d)⁻¹
  let B := L * 2 ^ (d - 1) / δ
  have hB : 0 < B := by dsimp [B]; positivity
  have hann (k : ℕ) :
      (∫⁻ x in S k, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal (B * (2⁻¹ : ℝ) ^ k) := by
    have hμ : μ (S k) ≤ ENNReal.ofReal (L * ρ (k + 1) ^ (d - 1)) :=
      (measure_mono sdiff_subset).trans (hball D (fun _ => n) hclass p _ (hρ _))
    have hle : ∀ᵐ x ∂μ.restrict (S k), ENNReal.ofReal (f x) ≤ ENNReal.ofReal ((ρ k ^ d)⁻¹) := by
      filter_upwards [ae_restrict_mem (μ := μ) (hS k)] with x hx
      apply ENNReal.ofReal_le_ofReal
      apply inv_anti₀ (by positivity)
      have hlow : ρ k ≤ dist p x := by
        simpa only [Metric.mem_ball, dist_comm x p, not_lt] using hx.2
      exact pow_le_pow_left₀ (hρ k).le hlow _
    calc
      (∫⁻ x in S k, ENNReal.ofReal (f x) ∂μ) ≤
          ENNReal.ofReal ((ρ k ^ d)⁻¹) * μ (S k) := by
        simpa only [lintegral_const, Measure.restrict_apply_univ] using lintegral_mono_ae hle
      _ ≤ ENNReal.ofReal ((ρ k ^ d)⁻¹ * (L * ρ (k + 1) ^ (d - 1))) := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (ρ k ^ d)⁻¹)]
        gcongr
      _ = ENNReal.ofReal (B * (2⁻¹ : ℝ) ^ k) := by
        have hs : ρ (k + 1) = 2 * ρ k := by simp only [ρ, pow_succ]; ring
        have hd' : d - 1 + 1 = d := by omega
        have hpow : ρ k ^ d = ρ k ^ (d - 1) * ρ k := by rw [← pow_succ, hd']
        apply congrArg ENNReal.ofReal
        rw [hpow, hs, mul_pow (2 : ℝ) (ρ k)]
        calc
          (ρ k ^ (d - 1) * ρ k)⁻¹ * (L * (2 ^ (d - 1) * ρ k ^ (d - 1))) =
              L * 2 ^ (d - 1) * (ρ k)⁻¹ := by
            field_simp [(hρ k).ne']
          _ = B * (2⁻¹ : ℝ) ^ k := by
            simp only [ρ, B, div_eq_mul_inv, mul_inv, ← inv_pow]
            ring
  have hgeom : Summable (fun k : ℕ => B * (2⁻¹ : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left B
  have hint : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal (B * 2) := calc
    _ = ∫⁻ x in ⋃ k, S k, ENNReal.ofReal (f x) ∂μ := by
      rw [← lintegral_indicator (MeasurableSet.iUnion hS)]
      exact lintegral_congr_ae
        (hcover.mono fun _ hx => (indicator_of_mem hx (fun x => ENNReal.ofReal (f x))).symm)
    _ ≤ ∑' k, ∫⁻ x in S k, ENNReal.ofReal (f x) ∂μ := lintegral_iUnion_le S _
    _ ≤ ∑' k, ENNReal.ofReal (B * (2⁻¹ : ℝ) ^ k) := ENNReal.tsum_le_tsum hann
    _ = ENNReal.ofReal (B * 2) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hgeom,
        tsum_mul_left, tsum_geometric_inv_two]
  have hnonneg (x : Point d) : 0 ≤ f x := by dsimp [f]; positivity
  have hf : Integrable f μ := by
    refine ⟨Measurable.aestronglyMeasurable (by dsimp [f]; fun_prop), ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_of_nonneg (hnonneg _)] using hint.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hf, ?_⟩
  change (∫ x, f x ∂μ) ≤ _
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnonneg) hf.aestronglyMeasurable]
  have hval := ENNReal.toReal_mono ENNReal.ofReal_ne_top hint
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ B * 2)] at hval
  convert hval using 1
  dsimp [B, δ]
  ring


private theorem ballLpBound {d m : ℕ} {u : Field d m} {p : Point d} {r B : ℝ}
    (hr : 0 < r) (hB : 0 ≤ B) (hu : ∀ x ∈ Metric.ball p r, ‖u x‖ ≤ B) :
    normLp 2 (volume.restrict (Metric.ball p r)) u ≤
      B * (Real.sqrt (volume.real (Metric.ball (0 : Point d) 1)) * r ^ ((d : ℝ) / 2)) := by
  let μ := volume.restrict (Metric.ball p r)
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hmono : lpNorm u 2 μ ≤ lpNorm (fun _ : Point d => B) 2 μ := by
    have hbound : ∀ᵐ x ∂μ, ‖u x‖ ≤ ‖B‖ :=
      (ae_restrict_mem (μ := volume) (measurableSet_ball (x := p) (ε := r))).mono
        (fun x hx => (hu x hx).trans_eq (Real.norm_of_nonneg hB).symm)
    by_cases hmeas : AEStronglyMeasurable u μ
    · rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      exact ENNReal.toNNReal_mono
        (memLp_const (μ := μ) (p := 2) B).eLpNorm_ne_top (eLpNorm_mono_ae hmeas hbound)
    · rw [lpNorm_of_not_aestronglyMeasurable hmeas]
      exact lpNorm_nonneg
  have hvol : volume.real (Metric.ball p r) = r ^ d * volume.real (Metric.ball (0 : Point d) 1) := by
    rw [measureReal_def, Measure.addHaar_ball_of_pos volume p hr, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _), ← measureReal_def]
  simp only [normLp, exponent, ENNReal.ofReal_ofNat]
  refine hmono.trans_eq ?_
  rw [lpNorm_const' (by norm_num : (2 : ENNReal) ≠ 0) (by simp), Real.norm_of_nonneg hB]
  simp only [μ, measureReal_def, Measure.restrict_apply_univ, ENNReal.toReal_ofNat]
  rw [← measureReal_def, hvol, Real.mul_rpow (pow_nonneg hr.le _)
    (show 0 ≤ volume.real (Metric.ball (0 : Point d) 1) from ENNReal.toReal_nonneg),
    ← Real.rpow_natCast r, ← Real.rpow_mul hr.le, Real.sqrt_eq_rpow, div_eq_mul_inv, one_mul,
    mul_comm (r ^ ((d : ℝ) * 2⁻¹))]
  simp only [measureReal_def, div_eq_mul_inv]

private theorem coord_le_gradVec (u : Field d m) (x : Point d) (i : Fin d) :
    ‖derivCoord i u x‖ ≤ ‖gradVec u x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  change (∑ α, (derivCoord i u x α) ^ 2) ≤ ∑ j, ∑ α, (derivCoord j u x α) ^ 2
  exact Finset.single_le_sum
    (f := fun j : Fin d => ∑ α : Fin m, (derivCoord j u x α) ^ 2)
    (fun j _ => Finset.sum_nonneg fun α _ => sq_nonneg _) (Finset.mem_univ i)

/-- The interior part of the Dirichlet gradient estimate uses the bounded
Dirichlet value and the all-scale homogeneous interior Lipschitz estimate.
PROOF §§2.3 and 7.2, SLN L9834–9856. -/
public theorem liftDirichletGradientFromValue
    (hvalue : LiftDirichletValue.Stmt) (hlip : LipPatchLipschitz.Stmt)
    (hcalculus : LiftLeafCalculus.Stmt) (hslab : LiftGradSlab.Stmt)
    (henergy : LiftHomogeneousEnergy.Stmt) : LiftDirichletGradient.Stmt := by
  intro d hd m ell M hell hM
  obtain ⟨Ω, _⟩ := UnitBallDomain.proof d hd
  obtain ⟨L, hL, hlip⟩ := hlip Ω hd m ell M hell hM
  obtain ⟨P, hP, hvalue⟩ := hvalue d hd m ell M hell hM
  obtain ⟨N, hN, hnear⟩ := liftGradientDepthOne hslab henergy hd m hell hM
  let V := Real.sqrt (volume.real (Metric.ball (0 : Point d) 1))
  let C := N + 4 * (L * (P * V))
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have hC : N ≤ C := by dsimp [C]; nlinarith only [mul_nonneg hL.le (mul_nonneg hP.le hV)]
  refine ⟨C, hN.trans_le hC, ?_⟩
  intro A hA hAs hAb n hn g v B hg hgb hv i θ t ht
  have hgB (z : Point d) : ‖g z‖ ≤ B := hgb [] (by simp) z
  have hB := (norm_nonneg _).trans (hgB θ)
  by_cases ht' : t ≤ 1
  · exact ((hnear A hA hAs hAb n hn).1 g v B hg hgb hv i θ t ht ht').trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC hB) (by positivity))
  let p := θ - t • n
  let a := inner ℝ θ n
  let r := t / 2
  let u := liftLeaf n a 0 v
  have hr : 0 < r := by dsimp [r]; linarith
  have hp : inner ℝ p n = a - t := inwardLine n θ hn t
  have hclosed (y : Point d) (hy : y ∈ Metric.closedBall p r) : inner ℝ y n < a := by
    have h := (abs_real_inner_le_norm (y - p) n)
    rw [hn, mul_one, inner_sub_left, hp, ← dist_eq_norm] at h
    have hh := (le_abs_self _).trans (h.trans hy)
    dsimp [r] at hh
    linarith
  have hcalc := hcalculus d m A hAs n 0 a hn v hv.1.1
  have hcap : lipCap (univ : Set (Point d)) p r = Metric.ball p r := by simp [lipCap]
  have hper : oscillating A 1 = A := by
    funext x
    change A ((1 : ℝ)⁻¹ • x) = A x
    rw [inv_one, one_smul]
  have hpatch : ConstantPatch .conormal (univ : Set (Point d)) (fun _ => n) p r
      (oscillating A 1) 0 u := by
    rw [hper]
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨U, hU, hsub, hdiff⟩ := hcalc.1
      rw [hcap]
      exact ⟨U, hU, fun y hy => hsub (hclosed y (Metric.closure_ball_subset_closedBall hy)).le, hdiff⟩
    · rw [hcap]
      intro y hy
      have hin := hclosed y (Metric.ball_subset_closedBall hy)
      have h := hcalc.2.2.2.1 y hin
      change ellipticOp (fun x => A (x + 0)) u y =
        -(∑ j, liftDeriv n j (liftFlux A n v j) (y + (a - inner ℝ y n) • n + 0, a - inner ℝ y n)) at h
      rw [hv.2.1 _ _ (sub_pos.2 hin), neg_zero] at h
      simpa only [add_zero] using h
    · simp [HasBoundaryCondition]
  have hp' : p ∈ lipCap (closure (univ : Set (Point d))) p (r / 2) := by
    simp [lipCap, Metric.mem_ball_self (half_pos hr)]
  have hgrad := (hlip A hA hAs hAb univ (fun _ => n) (Or.inr (Or.inr rfl))
    .conormal p r 1 0 u (by simp) ⟨hr, Or.inr (Or.inl rfl)⟩ one_pos hpatch).2.2
    0 (by simp [LipShift])
  have hLp : normLp 2 (volume.restrict (Metric.ball p r)) u ≤ P * B * (V * r ^ ((d : ℝ) / 2)) := by
    apply ballLpBound hr (mul_nonneg hP.le hB)
    intro y hy
    exact hvalue A hA hAs hAb n hn g v B hv hgB _ _ (sub_nonneg.2
      (hclosed y (Metric.ball_subset_closedBall hy)).le)
  have hgrad' : ‖gradVec u p‖ ≤ L * (P * V) * B / r := by
    have h := hgrad.2 p hp'
    simp only [hcap, sub_zero, norm_zero, mul_zero, add_zero] at h
    refine h.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hLp (Real.rpow_nonneg hr.le _)) hL.le).trans_eq ?_)
    have hpow : r ^ (-1 - (d : ℝ) / 2) * r ^ ((d : ℝ) / 2) = r⁻¹ := by
      rw [← Real.rpow_add hr]
      rw [show -1 - (d : ℝ) / 2 + (d : ℝ) / 2 = -1 by ring, Real.rpow_neg_one]
    calc
      _ = L * (P * V) * B * (r ^ (-1 - (d : ℝ) / 2) * r ^ ((d : ℝ) / 2)) := by ring
      _ = _ := by rw [hpow, div_eq_mul_inv]
  have hrow := hcalc.2.1 i p (by rw [hp]; linarith)
  change derivCoord i u p =
    liftDeriv n i v (p + (a - inner ℝ p n) • n + 0, a - inner ℝ p n) at hrow
  rw [hp, sub_sub_cancel, show p + t • n + 0 = θ by simp [p]] at hrow
  rw [← hrow]
  refine (coord_le_gradVec u p i).trans (hgrad'.trans ?_)
  have hAUX : 0 ≤ L * (P * V) * B := by positivity
  have hR : 0 < 1 + t := by positivity
  apply (div_le_div_iff₀ hr hR).2
  dsimp [r, C]
  nlinarith [mul_nonneg hAUX (show 0 ≤ t - 1 by linarith),
    mul_nonneg (mul_nonneg hN.le hB) ht]


private theorem gradientPairRows (A : Coeff d m) (u w : Field d m) (x : Point d) :
    gradientPair A (gradVec u) (gradVec w) x =
      ∑ i, inner ℝ (flux A u i x) (derivCoord i w x) := by
  simp only [gradientPair, PiLp.inner_apply, Fintype.sum_prod_type]
  rfl

private theorem gradientPairTranspose (A : Coeff d m) (u w : Field d m) (x : Point d) :
    gradientPair (adjoint A) (gradVec w) (gradVec u) x =
      gradientPair A (gradVec u) (gradVec w) x := by
  let f (i j : Fin d) (α β : Fin m) :=
    derivCoord j u x β * A x i j α β * derivCoord i w x α
  calc
    _ = ∑ j, ∑ β, ∑ i, ∑ α, f i j α β := by
      simp only [gradientPairRows, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, flux,
        vec, adjoint, Matrix.transpose_apply, f, Finset.mul_sum, mul_assoc]
    _ = ∑ a : Fin d × Fin m, ∑ b : Fin d × Fin m, f b.1 a.1 b.2 a.2 := by
      simp only [Fintype.sum_prod_type]
    _ = ∑ b : Fin d × Fin m, ∑ a : Fin d × Fin m, f b.1 a.1 b.2 a.2 := Finset.sum_comm
    _ = ∑ i, ∑ α, ∑ j, ∑ β, f i j α β := by simp only [Fintype.sum_prod_type]
    _ = _ := by
      simp only [gradientPairRows, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, flux, vec,
        f, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro α _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro β _
      ring

private theorem gradientPairCutoff (A : Coeff d m) (u w : Field d m) (η : Point d → ℝ)
    {x : Point d} (hw : DifferentiableAt ℝ w x) (hη : DifferentiableAt ℝ η x) :
    gradientPair A (gradVec u) (gradVec (fun y => η y • w y)) x =
      η x * gradientPair A (gradVec u) (gradVec w) x +
        ∑ i, derivCoord i η x * inner ℝ (flux A u i x) (w x) := by
  have hprod (i : Fin d) :
      derivCoord i (fun y => η y • w y) x =
        η x • derivCoord i w x + derivCoord i η x • w x := by
    have hder := hη.hasFDerivAt.smul hw.hasFDerivAt
    change fderiv ℝ (η • w) x (basis i) = _
    rw [hder.fderiv]
    simp [derivCoord]
  simp only [gradientPairRows, hprod, inner_add_right, real_inner_smul_right,
    Finset.sum_add_distrib, Finset.mul_sum]

/-- Green's identities with a compact cutoff have two bulk terms containing
one cutoff derivative. The scalar identity retains both source and boundary
pairings, for use with Dirichlet and Neumann data. PROOF §7.2 and SLN L15954–15961. -/
public theorem liftHalfSpaceCutoffGreen {d m : ℕ} (hd : 2 ≤ d)
    (n : Point d) (a : ℝ) (hn : ‖n‖ = 1)
    (A : Coeff d m) (u w : Field d m) (η : Point d → ℝ)
    (hA : SmoothCoeffNear (closure (halfSpace n a)) A)
    (hu : SmoothNear (closure (halfSpace n a)) u)
    (hw : SmoothNear (closure (halfSpace n a)) w)
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) :
    let D := halfSpace n a
    let e := fun x => ∑ i, derivCoord i η x *
      (inner ℝ (flux A u i x) (w x) - inner ℝ (flux (adjoint A) w i x) (u x))
    Integrable e (volume.restrict D) ∧
      (∫ x in D, e x) =
        (((∫ x in D, inner ℝ (ellipticOp A u x) (η x • w x)) +
            (∫ x, inner ℝ (conormal A n u x) (η x • w x) ∂domainSurface D)) -
          ((∫ x in D, inner ℝ (ellipticOp (adjoint A) w x) (η x • u x)) +
            (∫ x, inner ℝ (conormal (adjoint A) n w x) (η x • u x) ∂domainSurface D))) := by
  obtain ⟨Ω, _⟩ := UnitBallDomain.proof d hd
  let D := halfSpace n a
  let U := fun x => η x • u x
  let W := fun x => η x • w x
  let P := gradientPair A (gradVec u) (gradVec W)
  let Q := gradientPair (adjoint A) (gradVec w) (gradVec U)
  have hclass : InDomainClass Ω D (fun _ => n) :=
    Or.inr (Or.inl ⟨n, hn, a, rfl, fun _ _ => rfl⟩)
  have hsmooth {f : Field d m} (hf : SmoothNear (closure D) f) :
      SmoothNear (closure D) (fun x => η x • f x) := by
    obtain ⟨V, hV, hs, h⟩ := hf
    exact ⟨V, hV, hs, hη.contDiffOn.smul h⟩
  have hcomp {f : Field d m} : HasCompactSupport (fun x => η x • f x) := by
    apply hηc.mono
    intro x hx
    exact fun h => hx (by change η x • f x = 0; rw [h, zero_smul])
  obtain ⟨hP, _, _, hgP⟩ := DomainGreen.proof Ω D (fun _ => n) hd hclass A u W hA hu
    (hsmooth hw) (Or.inr (Or.inr hcomp))
  obtain ⟨hQ, _, _, hgQ⟩ := DomainGreen.proof Ω D (fun _ => n) hd hclass (adjoint A) w U
    (fun i j α β => hA j i β α) hw (hsmooth hu) (Or.inr (Or.inr hcomp))
  have heq : (fun x => ∑ i, derivCoord i η x *
      (inner ℝ (flux A u i x) (w x) - inner ℝ (flux (adjoint A) w i x) (u x))) =ᵐ[
        volume.restrict D] (fun x => P x - Q x) := by
    have hD : IsOpen D := isOpen_lt (continuous_id.inner continuous_const) continuous_const
    filter_upwards [ae_restrict_mem (μ := volume) hD.measurableSet] with x hx
    have hdiff {f : Field d m} (hf : SmoothNear (closure D) f) :
        DifferentiableAt ℝ f x := by
      obtain ⟨V, hV, hs, h⟩ := hf
      exact (h.contDiffAt (hV.mem_nhds (hs (subset_closure hx)))).differentiableAt (by simp)
    have hη' : DifferentiableAt ℝ η x := hη.differentiable (by simp) x
    dsimp only [P, Q, W, U]
    rw [gradientPairCutoff _ _ _ _ (hdiff hw) hη', gradientPairCutoff _ _ _ _ (hdiff hu) hη',
      gradientPairTranspose]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  change Integrable P (volume.restrict D) at hP
  change Integrable Q (volume.restrict D) at hQ
  refine ⟨(hP.sub hQ).congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, integral_sub hP hQ, hgP, hgQ]


/-- For the inward half-space convention, the affine depth agrees with
the metric boundary distance at every interior pole. PROOF §§3.1 and 7.2. -/
public theorem liftHalfSpacePoleDistance (n p : Point d) (a : ℝ) (hn : ‖n‖ = 1)
    (hp : p ∈ halfSpace n a) :
    Metric.infDist p (frontier (halfSpace n a)) = a - inner ℝ p n := by
  let δ := a - inner ℝ p n
  have hδ : 0 < δ := sub_pos.mpr hp
  let q := p + δ • n
  have hq : inner ℝ q n = a := by
    rw [show q = p + δ • n by rfl, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
    exact add_sub_cancel _ _
  have hopen : IsOpen (halfSpace n a) :=
    isOpen_lt (continuous_id.inner continuous_const) continuous_const
  have hqf : q ∈ frontier (halfSpace n a) := by
    rw [frontier, hopen.interior_eq]
    refine ⟨Metric.mem_closure_iff.2 ?_, fun h : inner ℝ q n < a => (hq.not_lt h)⟩
    intro ε hε
    refine ⟨q - (ε / 2) • n, ?_, ?_⟩
    · change inner ℝ (q - (ε / 2) • n) n < a
      rw [inwardLine n q hn, hq]
      linarith
    · rw [dist_eq_norm, show q - (q - (ε / 2) • n) = (ε / 2) • n by abel,
        norm_smul, Real.norm_of_nonneg (by positivity), hn, mul_one]
      linarith
  refine le_antisymm ((Metric.infDist_le_dist_of_mem hqf).trans ?_) ?_
  · rw [dist_eq_norm, show p - q = -(δ • n) by dsimp [q]; abel,
      norm_neg, norm_smul, Real.norm_of_nonneg hδ.le, hn, mul_one]
  · apply (Metric.le_infDist ⟨q, hqf⟩).2
    intro x hx
    have hx' : inner ℝ x n = a :=
      frontier_lt_subset_eq (continuous_id.inner continuous_const) continuous_const hx
    have hb := abs_real_inner_le_norm (x - p) n
    rw [inner_sub_left, hx', abs_of_pos hδ, hn, mul_one, ← dist_eq_norm, dist_comm] at hb
    exact hb


/-- Recover a point value or gradient from the localized dual inequality
using a positive smooth bump directed along the value at the pole.
PROOF §§3.2–3.3 and 7.2. -/
public theorem liftPointBoundOfTesting {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {D : Set (Point d)} (hD : IsOpen D)
    {u : Point d → E} {p : Point d} (hp : p ∈ D) (hu : ContinuousAt u p)
    {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (htest : ∀ F : Point d → E, ContDiff ℝ ∞ F → HasCompactSupport F →
      tsupport F ⊆ Metric.ball p r →
      Integrable (fun x => inner ℝ (F x) (u x)) (volume.restrict D) ∧
        |∫ x in D, inner ℝ (F x) (u x)| ≤ C * ∫ x in D, ‖F x‖) :
    ‖u p‖ ≤ C := by
  by_contra! hl
  have hup : 0 < ‖u p‖ := hC.trans_lt hl
  let z := ‖u p‖⁻¹ • u p
  have hz : ‖z‖ = 1 := by
    rw [show z = ‖u p‖⁻¹ • u p by rfl, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ hup.ne'
  have hinner : inner ℝ z (u p) = ‖u p‖ := by
    rw [show z = ‖u p‖⁻¹ • u p by rfl, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  let c := (C + ‖u p‖) / 2
  have hc : C < c := by dsimp [c]; linarith
  have hc' : c < ‖u p‖ := by dsimp [c]; linarith
  have hh : ∀ᶠ x in 𝓝 p, x ∈ D ∧ x ∈ Metric.ball p r ∧ c < inner ℝ z (u x) := by
    have hcont : ContinuousAt (fun x => inner ℝ z (u x)) p := continuousAt_const.inner hu
    filter_upwards [hD.mem_nhds hp, Metric.ball_mem_nhds p hr,
      hcont (lt_mem_nhds (hinner ▸ hc'))] with x hx hx' hx''
    exact ⟨hx, hx', hx''⟩
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.1 hh
  let b : ContDiffBump p := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  have hbsub : Metric.closedBall p b.rOut ⊆ Metric.ball p δ := fun x hx =>
    Metric.mem_ball.2 ((Metric.mem_closedBall.1 hx).trans_lt (by dsimp [b]; linarith))
  let F := fun x => b x • z
  have hsupp : tsupport F ⊆ tsupport b := tsupport_smul_subset_left (b : Point d → ℝ) (fun _ => z)
  have hF : HasCompactSupport F := b.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hsupp
  have ht := htest F (b.contDiff.smul contDiff_const) hF
    (hsupp.trans (b.tsupport_eq ▸ hbsub.trans fun x hx => (hδsub hx).2.1))
  have hbnorm (x : Point d) : ‖F x‖ = b x := by
    rw [show F x = b x • z by rfl, norm_smul, hz, mul_one, Real.norm_of_nonneg b.nonneg]
  have hbint : Integrable (b : Point d → ℝ) (volume.restrict D) :=
    (b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport).restrict
  have hbpos : 0 < ∫ x in D, b x := by
    apply (integral_pos_iff_support_of_nonneg (fun _ => b.nonneg) hbint).2
    rw [b.support_eq, Measure.restrict_apply measurableSet_ball,
      inter_eq_left.mpr (fun x hx => (hδsub (hbsub (Metric.ball_subset_closedBall hx))).1)]
    exact Metric.measure_ball_pos volume _ b.rOut_pos
  have hbelow : c * (∫ x in D, b x) ≤ ∫ x in D, inner ℝ (F x) (u x) := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hbint.const_mul c) ht.1
    refine Eventually.of_forall fun x => ?_
    change c * b x ≤ inner ℝ (b x • z) (u x)
    rw [real_inner_smul_left, mul_comm c]
    by_cases hx : x ∈ Metric.ball p b.rOut
    · exact mul_le_mul_of_nonneg_left (hδsub (hbsub (Metric.ball_subset_closedBall hx))).2.2.le
        b.nonneg
    · rw [b.zero_of_le_dist (not_lt.1 hx), zero_mul, zero_mul]
  have habove := (le_abs_self _).trans ht.2
  simp_rw [hbnorm] at habove
  exact (not_le_of_gt (mul_lt_mul_of_pos_right hc hbpos)) (hbelow.trans habove)


/-- A rescaled smooth cutoff with its derivative supported in the physical
annulus. The derivative bound uses only the ambient dimension. PROOF §7.2. -/
public theorem liftRadialCutoffs (d : ℕ) :
    ∃ L ≥ 0, ∀ (q : Point d) (R : ℝ), 0 < R →
      ∃ η : Point d → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
        (∀ x, η x ∈ Icc 0 1 ∧ ‖fderiv ℝ η x‖ ≤ L / R) ∧
        EqOn η 1 (Metric.closedBall q R) ∧
        EqOn (fun x => fderiv ℝ η x) 0
          (Metric.ball q R ∪ (Metric.ball q (2 * R))ᶜ) := by
  let b : ContDiffBump (0 : Point d) := ⟨1, 3 / 2, one_pos, by norm_num⟩
  have hbc : ContDiff ℝ ∞ (b : Point d → ℝ) := b.contDiff
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : Point d) (3 / 2)).bddAbove_image
    (hbc.continuous_fderiv (by simp)).norm.continuousOn
  have hb (x : Point d) : ‖fderiv ℝ (b : Point d → ℝ) x‖ ≤ max 0 L := by
    by_cases hx : x ∈ Metric.closedBall (0 : Point d) (3 / 2)
    · exact (hL (mem_image_of_mem _ hx)).trans (le_max_right _ _)
    · have hns : x ∉ tsupport (fderiv ℝ (b : Point d → ℝ)) :=
        fun h => hx (by simpa only [b.tsupport_eq] using tsupport_fderiv_subset ℝ h)
      rw [image_eq_zero_of_notMem_tsupport hns, norm_zero]
      exact le_max_left _ _
  refine ⟨max 0 L, le_max_left _ _, fun q R hR => ?_⟩
  let η : ContDiffBump q := ⟨R, 3 * R / 2, hR, by linarith⟩
  let T : Point d →L[ℝ] Point d := R⁻¹ • ContinuousLinearMap.id ℝ _
  have hη (x : Point d) : η x = b (T (x - q)) := by
    rw [η.apply, b.apply]
    have hratio : η.rOut / η.rIn = b.rOut / b.rIn := by
      change (3 * R / 2) / R = (3 / 2) / 1
      field_simp
    rw [hratio]
    simp [b, η, T]
  refine ⟨η, η.contDiff, η.hasCompactSupport, ?_, ?_, ?_⟩
  · intro x
    refine ⟨⟨η.nonneg, η.le_one⟩, ?_⟩
    have hT : HasFDerivAt (fun y => T (y - q)) T x :=
      T.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const q)
    have hder := ((hbc.differentiable (by simp) (T (x - q))).hasFDerivAt.comp x hT)
    have heq : fderiv ℝ (η : Point d → ℝ) x =
        (fderiv ℝ (b : Point d → ℝ) (T (x - q))).comp T := by
      rw [show (η : Point d → ℝ) = fun y => b (T (y - q)) from funext hη]
      exact hder.fderiv
    rw [heq]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hTn : ‖T‖ ≤ R⁻¹ := by
      rw [show T = R⁻¹ • ContinuousLinearMap.id ℝ (Point d) by rfl,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
      exact mul_le_of_le_one_right (inv_nonneg.mpr hR.le) ContinuousLinearMap.norm_id_le
    simpa only [div_eq_mul_inv] using
      mul_le_mul (hb _) hTn (norm_nonneg T) (le_max_left 0 L)
  · exact fun _ hx => η.one_of_mem_closedBall hx
  · intro x hx
    rcases hx with hx | hx
    · have hBall : ∀ᶠ y in 𝓝 x, y ∈ Metric.ball q R := Metric.isOpen_ball.mem_nhds hx
      have hEq : (η : Point d → ℝ) =ᶠ[𝓝 x] fun _ => 1 :=
        hBall.mono (fun _ hy => η.one_of_mem_closedBall (Metric.ball_subset_closedBall hy))
      change fderiv ℝ (η : Point d → ℝ) x = 0
      have hdEq : fderiv ℝ (η : Point d → ℝ) x = fderiv ℝ (fun _ : Point d => (1 : ℝ)) x :=
        hEq.fderiv_eq
      exact hdEq.trans (by simp)
    · have hns : x ∉ tsupport (fderiv ℝ (η : Point d → ℝ)) := fun h => hx (by
        have hh := tsupport_fderiv_subset (𝕜 := ℝ) h
        rw [η.tsupport_eq] at hh
        exact Metric.mem_ball.2 ((Metric.mem_closedBall.1 hh).trans_lt (by dsimp [η]; linarith)))
      exact image_eq_zero_of_notMem_tsupport hns


/-- The period-one Dirichlet adjoint on an inward physical half-space, with
the metric boundary distance replaced by the affine depth. PROOF §§3.1 and 7.2. -/
public theorem liftHalfSpaceDirichletAdjoint (hdual : LipDirichletOffSource.Stmt)
    (d : ℕ) (hd : 2 ≤ d) (m : ℕ) {ell M : ℝ} (hell : 0 < ell) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ A : Coeff d m, Elliptic ell A → SmoothCoefficients A →
      CoefficientBound (2 * d + 6) M A →
      ∀ (n p : Point d) (a : ℝ), ‖n‖ = 1 → p ∈ halfSpace n a →
      let D := halfSpace n a
      let δ := a - inner ℝ p n
      ∀ F : Field d m, EnergyTest .dirichlet (Metric.ball p (δ / 4)) F →
        ∃ w : Field d m, SmoothNear (closure D) w ∧
          EqOn (ellipticOp (adjoint A) w) F D ∧ EqOn w 0 (frontier D) ∧
          MemLp F 1 (volume.restrict D) ∧
          ∀ x ∈ closure D, δ / 2 ≤ dist p x →
            ‖w x‖ ≤ C * δ * (dist p x) ^ (1 - (d : ℝ)) * normLp 1 (volume.restrict D) F ∧
            ‖gradVec w x‖ ≤ C * δ * (dist p x) ^ (-(d : ℝ)) * normLp 1 (volume.restrict D) F := by
  obtain ⟨Ω, _⟩ := UnitBallDomain.proof d hd
  obtain ⟨C, hC, hbound⟩ := hdual Ω hd m ell M hell hM
  refine ⟨C, hC, ?_⟩
  intro A hA hAs hAb n p a hn hp D δ F hF
  have hδ : 0 < δ := sub_pos.mpr hp
  have hclass : InDomainClass Ω D (fun _ => n) :=
    Or.inr (Or.inl ⟨n, hn, a, rfl, fun _ _ => rfl⟩)
  have hD : D ≠ univ := by
    intro h
    have hn' := show a • n ∈ D by rw [h]; exact mem_univ _
    change inner ℝ (a • n) n < a at hn'
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow, mul_one] at hn'
    exact (lt_irrefl a) hn'
  have hdist : Metric.infDist p (frontier D) = δ := liftHalfSpacePoleDistance n p a hn hp
  have htest : EnergyTest .dirichlet (Metric.ball p (Metric.infDist p (frontier D) / 4)) F := by
    rw [hdist]
    exact hF
  obtain ⟨w, hW, heq, hw0, hFint, hfar⟩ :=
    hbound A hA hAs hAb D (fun _ => n) hclass hD p 1 F hp one_pos htest
  have hper : oscillating A 1 = A := by
    funext x
    change A ((1 : ℝ)⁻¹ • x) = A x
    rw [inv_one, one_smul]
  refine ⟨w, hW.1, hper ▸ heq, hw0, hFint, fun x hx hr => ?_⟩
  have hrpos : 0 < dist p x := (half_pos hδ).trans_le hr
  have hrad : LipRadius D (dist p x) := ⟨hrpos, Or.inr (Or.inr ⟨n, a, hn, rfl⟩)⟩
  rw [hdist] at hfar
  exact hfar x hx hrpos hr (Or.inl hrad)

end BoundaryLayers
