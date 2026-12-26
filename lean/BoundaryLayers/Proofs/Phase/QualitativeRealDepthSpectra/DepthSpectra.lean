/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Phase.Dictionary
import BoundaryLayers.Proofs.Lift.TailEnergy.Assembly
import BoundaryLayers.Proofs.Data.AmbientComparisonEquationAndForcingBounds.Calculus
import BoundaryLayers.Proofs.Rate.Classical.RateCoefficientFinite
import BoundaryLayers.Proofs.Lift.TailEnergy.TailAux

/-! Qualitative moving spectra at a fixed good normal.
SZ17 L589–605, L1234–1253; AKMP L819–838. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers
open DataComparisonAux

variable {d m : ℕ}

private theorem gradRapid {A : Coeff d m} {n : Point d} {v : LiftFunction d m}
    (hd : 2 ≤ d) (hA : SmoothCoefficients A) {ell : ℝ} (he : Elliptic ell A)
    (hn : Diophantine n) (hv : LiftClass n v) (heq : LiftEquation A n v)
    (i : Fin d) : Rapid (liftDeriv n i v) := by
  intro r q hq
  obtain ⟨κ₀, hκ₀, hgood₀⟩ := hn.2
  let κ := min κ₀ 1
  have hκ : 0 < κ := lt_min hκ₀ zero_lt_one
  have hk : κ ≤ 1 := min_le_right _ _
  have hgood z (hz : z ≠ 0) : κ * ‖lattice z‖ ^ (-2 : ℝ) ≤ ‖project n (lattice z)‖ :=
    (mul_le_mul_of_nonneg_right (min_le_left κ₀ 1) (Real.rpow_nonneg (norm_nonneg _) _)).trans
      (hgood₀ z hz)
  obtain ⟨P, hP⟩ := exists_nat_ge (-2 * q)
  obtain ⟨k, hslab⟩ := LiftSlabInterpolation.proof d r (1/2) (by norm_num) (by norm_num)
  obtain ⟨C, hC, hs⟩ := hslab m
  let R := 8 * (P + 1) + d + 6
  let B := max 0 (max (liftGradJet n v R) (liftGradJet n v k))
  have hB : 0 ≤ B := le_max_left _ _
  have hR : liftGradJet n v R ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hK : liftGradJet n v k ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨M, hM, hbound⟩ := RateCoefficientFinite.proof A 0 hA
  obtain ⟨D, hD, htail⟩ := LiftTailEnergy.proof d P hd m ell M B he.1 hM.le
  refine ⟨C * D ^ (1/2 : ℝ) * B ^ (1/2 : ℝ) * κ ^ (-(P : ℝ) / 2), by positivity, ?_⟩
  intro z hz
  have ht : 0 ≤ z.2 := hz
  have hT := htail A he hA hbound n κ hn.1 hκ hk hgood v hv heq hR z.2 ht
  have hm : (cylinderMeasure d).restrict {x | z.2 < x.2 ∧ x.2 < z.2 + 1} ≤
      (cylinderMeasure d).restrict {x | z.2 < x.2} :=
    Measure.restrict_mono (fun _ h => h.1) le_rfl
  have hnorm := (ENNReal.toReal_mono hT.1.eLpNorm_ne_top (eLpNorm_mono_measure _ hm)).trans hT.2
  have hL := (hs n v hv z.2 B ht hB hK).1 i z.1
  simp only [show 1 - (1/2 : ℝ) = 1/2 by norm_num] at hL
  have hh := hL.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow ENNReal.toReal_nonneg hnorm (by norm_num : 0 ≤ (1/2 : ℝ))) hC.le)
    (Real.rpow_nonneg hB _))
  have hb : 0 ≤ 1 + κ * z.2 := by positivity
  rw [Real.mul_rpow hD.le (Real.rpow_nonneg hb _), ← Real.rpow_mul hb] at hh
  have hpow : (1 + κ * z.2) ^ (-(P : ℝ) * (1/2)) ≤
      κ ^ (-(P : ℝ) / 2) * (1 + z.2) ^ q := by
    calc
      _ ≤ (κ * (1 + z.2)) ^ (-(P : ℝ) * (1/2)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith)  (by linarith [show (0 : ℝ) ≤ P by positivity])
      _ = κ ^ (-(P : ℝ) / 2) * (1 + z.2) ^ (-(P : ℝ) / 2) := by
        rw [Real.mul_rpow hκ.le (by positivity)]
        congr 2 <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith)
        (by linarith)) (Real.rpow_nonneg hκ.le _)
  calc
    _ ≤ C * D ^ (1/2 : ℝ) * B ^ (1/2 : ℝ) * (1 + κ * z.2) ^ (-(P : ℝ) * (1/2)) := by
      convert hh using 1; ring
    _ ≤ (C * D ^ (1/2 : ℝ) * B ^ (1/2 : ℝ)) *
        (κ ^ (-(P : ℝ) / 2) * (1 + z.2) ^ q) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by ring


private def rowInsert (i : Fin d) : Value m →L[ℝ] Vec (Fin d × Fin m) :=
  (EuclideanSpace.equiv (ι := Fin d × Fin m) (𝕜 := ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun a => if a.1 = i then EuclideanSpace.proj a.2 else 0)

private theorem stackSmoothRapid (G : Fin d → LiftFunction d m)
    (hs : ∀ i, CylinderSmooth (G i)) (hr : ∀ i, Rapid (G i)) :
    CylinderSmooth (liftStack G) ∧ Rapid (liftStack G) := by
  classical
  have he : liftStack G = fun z => ∑ i, rowInsert i (G i z) := by
    funext z
    ext a
    change G a.1 z a.2 = (∑ i, rowInsert i (G i z)) a
    have h (i : Fin d) : rowInsert i (G i z) a =
        if a.1 = i then G i z a.2 else 0 := by
      by_cases h : a.1 = i <;> simp [rowInsert, h]
    rw [show (∑ i, rowInsert i (G i z)) a = ∑ i, rowInsert i (G i z) a from
      map_sum (EuclideanSpace.proj (𝕜 := ℝ) a) _ _]
    simp [h]
  rw [he]
  exact ⟨CylinderSmooth.sum _ (fun i _ => (hs i).map (rowInsert i)),
    rapid_sum _ (fun i _ => (hs i).map (rowInsert i))
      (fun i _ => rapid_map (hs i) (hr i) (rowInsert i))⟩


private theorem movingSmooth {ι : Type} [Fintype ι]
    {f : Point d × ℝ → Vec ι} (hf : CylinderSmooth f) (n : Point d) {t : ℝ}
    (ht : 0 ≤ t) : TorusSmooth (fun y => f (y + t • n,t)) := by
  refine ⟨(TailAux.sliceSmooth hf.smooth hf.periodic ht).1.comp (contDiff_id.add contDiff_const), ?_⟩
  intro y k
  change f (y + lattice k + t • n,t) = f (y + t • n,t)
  rw [add_right_comm y (lattice k)]
  exact hf.periodic t ht _ k

private theorem sliceDerivative {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Point d × ℝ → F} (hf : SmoothNear (cylinder d) f) (x a b : Point d)
    {t : ℝ} (ht : 0 ≤ t) :
    fderiv ℝ (fun y => f (y + b,t)) x a = fderiv ℝ f (x + b,t) (a,0) := by
  let L := (ContinuousLinearMap.id ℝ (Point d)).prod (0 : Point d →L[ℝ] ℝ)
  have hL : HasFDerivAt (fun y : Point d => (y + b,t)) L x :=
    ((hasFDerivAt_id x).add_const b).prodMk (hasFDerivAt_const t x)
  exact congrArg (fun D : Point d →L[ℝ] F => D a)
    (((TailAux.nearAt hf ht).differentiableAt (by simp)).hasFDerivAt.comp x hL).fderiv

private theorem movingWord {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Point d × ℝ → F} (hf : SmoothNear (cylinder d) f) {t : ℝ} (ht : 0 ≤ t)
    (b : Point d) (w : List (Fin d)) (x : Point d) :
    cellDerivs w (fun y => f (y + b,t)) x =
      iteratedFDeriv ℝ w.length f (x + b,t) (fun i => (basis (w.get i), 0)) := by
  induction w generalizing x with
  | nil => simp [cellDerivs]
  | cons i w ih =>
    let g := fun z : Point d × ℝ =>
      iteratedFDeriv ℝ w.length f z (fun j => (basis (w.get j), 0))
    have hg : SmoothNear (cylinder d) g := by
      obtain ⟨U, hU, hsub, h⟩ := hf
      refine ⟨U, hU, hsub, ?_⟩
      intro z hz
      have h' := (h.contDiffAt (hU.mem_nhds hz)).iteratedFDeriv_right
        (i := w.length) (m := ∞) (by simp)
      exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin w.length => Point d × ℝ) F
        (fun j => (basis (w.get j), 0))).contDiff.contDiffAt.comp z h').contDiffWithinAt
    have he : cellDerivs w (fun y => f (y + b,t)) = fun y => g (y + b,t) := funext ih
    rw [cellDerivs, derivCoord, he, sliceDerivative hg x _ b ht]
    have hd := (TailAux.nearAt hf (z := (x + b,t)) ht).differentiableAt_iteratedFDeriv
      (m := w.length) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _))
    simp only [List.length_cons]
    rw [hd.iteratedFDeriv_succ_apply_left']
    rfl

private theorem movingJets {ι : Type} [Fintype ι] {f : Point d × ℝ → Vec ι}
    (hf : CylinderSmooth f) (hr : Rapid f) (n : Point d) (J : ℕ) :
    ∃ B ≥ 0, ∀ t ≥ 0, CellJetBound J (B * (1 + t) ^ (-2 : ℝ))
      (fun y => f (y + t • n,t)) := by
  classical
  choose C hC hc using fun j : Fin (J + 1) => hr j.val (-2) (by norm_num)
  refine ⟨∑ j, C j, Finset.sum_nonneg (fun j _ => hC j), ?_⟩
  intro t ht w hw x
  rw [movingWord hf.smooth ht]
  have hnorm : ‖iteratedFDeriv ℝ w.length f (x + t • n,t)
      (fun i => (basis (w.get i), 0))‖ ≤ ‖iteratedFDeriv ℝ w.length f (x + t • n,t)‖ := by
    simpa [Prod.norm_def, basis] using
      (iteratedFDeriv ℝ w.length f (x + t • n,t)).le_opNorm
        (fun i => ((basis (w.get i)), (0 : ℝ)))
  exact hnorm.trans ((hc ⟨w.length, by omega⟩ _ ht).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => hC j)
      (Finset.mem_univ (⟨w.length, by omega⟩ : Fin (J + 1)))) (Real.rpow_nonneg (by positivity) _)))


private theorem spectrumIntegrable {ι : Type} [Fintype ι]
    (F : ℝ → PhaseSeq d (PhaseVec ι))
    (hz : ∀ t ≤ 0, F t = 0)
    (hc : ∀ k, ContinuousOn (fun t => F t k) (Ioi 0))
    {B : ℝ}
    (hb : ∀ t > 0, ‖F t‖ ≤ B * (1 + t) ^ (-2 : ℝ)) :
    Integrable F ∧ MemLp F 2 volume := by
  classical
  have hm (k : PhaseMode d) : StronglyMeasurable (fun t => F t k) := by
    apply Measurable.stronglyMeasurable
    have he : (Ioi (0 : ℝ)).piecewise (fun t => F t k) (fun _ => 0) = fun t => F t k := by
      funext t
      by_cases ht : 0 < t
      · simp [ht]
      · simp [ht, hz t (le_of_not_gt ht)]
    rw [← he]
    exact (hc k).measurable_piecewise continuous_const.continuousOn measurableSet_Ioi
  have hs : StronglyMeasurable F := by
    apply stronglyMeasurable_of_tendsto (atTop : Filter (Finset (PhaseMode d)))
      (f := fun S t => ∑ k ∈ S, lp.single 2 k (F t k))
    · intro S
      exact Finset.stronglyMeasurable_fun_sum S (fun k _ =>
        (lp.isometry_single (p := 2) (E := fun _ : PhaseMode d => PhaseVec ι) k).continuous.comp_stronglyMeasurable (hm k))
    · exact tendsto_pi_nhds.mpr fun t => lp.hasSum_single (by norm_num) (F t)
  have hi (q : ℝ) (hq : q < -1) :
      IntegrableOn (fun t : ℝ => (1 + t) ^ q) (Ioi 0) := by
    simpa only [add_comm] using integrableOn_add_rpow_Ioi_of_lt
      (a := q) (m := 1) hq (by norm_num : -1 < (0 : ℝ))
  have hI : IntegrableOn F (Ioi 0) :=
    ((hi (-2) (by norm_num)).const_mul B).mono' hs.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono hb)
  have hII : IntegrableOn (fun t => ‖F t‖ ^ 2) (Ioi 0) := by
    apply ((hi (-4) (by norm_num)).const_mul (B ^ 2)).mono'
      (hs.aestronglyMeasurable.norm.pow 2)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    change ‖‖F t‖ ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hh := pow_le_pow_left₀ (norm_nonneg _) (hb t ht') 2
    convert hh using 1
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ 1 + t)]
    norm_num
  refine ⟨?_, (memLp_two_iff_integrable_sq_norm hs.aestronglyMeasurable).2 ?_⟩
  · have he : (Ioi (0 : ℝ)).indicator F = F := by
      funext t
      by_cases ht : 0 < t
      · simp [ht]
      · simp [ht, hz t (le_of_not_gt ht)]
    simpa only [he] using hI.integrable_indicator measurableSet_Ioi
  · have he : (Ioi (0 : ℝ)).indicator (fun t => ‖F t‖ ^ 2) = fun t => ‖F t‖ ^ 2 := by
      funext t
      by_cases ht : 0 < t
      · simp [ht]
      · simp [ht, hz t (le_of_not_gt ht)]
    simpa only [he] using hII.integrable_indicator measurableSet_Ioi


private theorem weightBound {eps : ℝ} (heps : 0 < eps) (s : ℤ) (k : PhaseMode d) :
    phaseWeight eps s k ≤ (max 1 eps) ^ s.toNat * phaseWeight 1 (s.toNat : ℤ) k := by
  have hbase : 1 ≤ 1 + eps * ‖lattice k‖ := le_add_of_nonneg_right (mul_nonneg heps.le (norm_nonneg _))
  have hle : 1 + eps * ‖lattice k‖ ≤ max 1 eps * (1 + ‖lattice k‖) := by
    have h := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) eps) (norm_nonneg (lattice k))
    linarith [le_max_left (1 : ℝ) eps]
  unfold phaseWeight
  calc
    _ ≤ (1 + eps * ‖lattice k‖) ^ (s.toNat : ℤ) :=
      zpow_le_zpow_right₀ hbase (by omega)
    _ ≤ (max 1 eps * (1 + ‖lattice k‖)) ^ s.toNat := by
      rw [zpow_natCast]
      exact pow_le_pow_left₀ (by positivity) hle _
    _ = _ := by rw [mul_pow, zpow_natCast, one_mul]

private theorem weightedDepth (hSpectrum : PhaseSpectrumParseval.Stmt)
    (hSizes : PhaseInputSizes.Stmt)
    {ι : Type} [Fintype ι] {f : Point d × ℝ → Vec ι}
    (hf : CylinderSmooth f) (hr : Rapid f) (n : Point d)
    (hcont : ∀ k, ContinuousOn (fun t => phaseMoving n f t k) (Ioi 0))
    (eps : ℝ) (s : ℤ) (heps : 0 < eps) :
    ∃ F : ℝ → PhaseSeq d (PhaseVec ι), Integrable F ∧ MemLp F 2 volume ∧
      (∀ t > 0, PhaseRep eps s (phaseMoving n f t) (F t)) ∧ (∀ t ≤ 0, F t = 0) := by
  classical
  have hex (t : Ioi (0 : ℝ)) : ∃ x : PhaseSeq d (PhaseVec ι),
      PhaseRep eps s (phaseMoving n f t) x :=
    ((hSpectrum (fun y => f (y + (t : ℝ) • n,t)) (movingSmooth hf n t.property.le)).2.2
      eps s heps).imp fun _ h => h.1
  choose X hX using hex
  let F (t : ℝ) : PhaseSeq d (PhaseVec ι) := if h : 0 < t then X ⟨t,h⟩ else 0
  have hrep t (ht : 0 < t) : PhaseRep eps s (phaseMoving n f t) (F t) := by
    simpa [F, ht] using hX ⟨t,ht⟩
  have hz t (ht : t ≤ 0) : F t = 0 := by simp [F, not_lt.mpr ht]
  obtain ⟨J, hJ⟩ := hSizes d (s.toNat : ℤ)
  obtain ⟨C, hC, hnorm⟩ := hJ (ι := ι)
  obtain ⟨B, hB, hj⟩ := movingJets hf hr n J
  let K : ℝ := (max 1 eps) ^ s.toNat
  have hK : 0 ≤ K := by positivity
  have hb t (ht : 0 < t) : ‖F t‖ ≤ (K * C * B) * (1 + t) ^ (-2 : ℝ) := by
    let g := fun y => f (y + t • n,t)
    have hg : TorusSmooth g := movingSmooth hf n ht.le
    obtain ⟨Y, hY, hYn⟩ := (hSpectrum g hg).2.2 1 (s.toNat : ℤ) zero_lt_one
    have hle : ‖F t‖ ≤ ‖K • Y‖ := by
      apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      intro k
      rw [hrep t ht k, lp.coeFn_smul, Pi.smul_apply, hY k, norm_smul, norm_smul, norm_smul,
        Real.norm_of_nonneg hK,
        Real.norm_of_nonneg (show 0 ≤ phaseWeight eps s k from zpow_nonneg (by positivity) _),
        Real.norm_of_nonneg (show 0 ≤ phaseWeight 1 (s.toNat : ℤ) k from zpow_nonneg (by positivity) _)]
      exact (mul_le_mul_of_nonneg_right (weightBound heps s k) (norm_nonneg _)).trans_eq (by change K * _ * ‖phaseSlice g k‖ = K * (_ * _); ring)
    rw [lp.norm_const_smul (by norm_num), Real.norm_of_nonneg hK, hYn rfl] at hle
    exact hle.trans ((mul_le_mul_of_nonneg_left
      ((hnorm g hg).1 _ (hj t ht.le)) hK).trans_eq (by ring))
  have hc k : ContinuousOn (fun t => F t k) (Ioi 0) := by
    apply ((hcont k).const_smul (phaseWeight eps s k)).congr
    intro t ht
    exact hrep t ht k
  obtain ⟨h1, h2⟩ := spectrumIntegrable F hz hc hb
  exact ⟨F, h1, h2, hrep, hz⟩


private theorem normalContinuous (a : Point d) :
    Continuous (phaseNormal (m := m) a) := by
  unfold phaseNormal
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    continuous_const.mul (PiLp.continuous_apply 2 _ i.2))

/-- Fixed-normal rapid decay gives genuine zero-extended spectra in both depth spaces.
SZ17 L589–605, L1234–1253. -/
public theorem PhaseDepthSpectra.of_inputs (hSpectrum : PhaseSpectrumParseval.Stmt)
    (hMoving : PhaseMovingCalculus.Stmt) (hSizes : PhaseInputSizes.Stmt) :
    PhaseDepthSpectra.Stmt := by
  intro d m A n v hd _hm hA he hn hv heq eps s heps
  obtain ⟨ell, _, he⟩ := he
  have hu : CylinderSmooth v := ⟨hv.1, hv.2.1⟩
  have hdR := gradRapid hd hA he hn hv heq
  have hg := stackSmoothRapid (fun i => liftDeriv n i v)
    (fun i => hu.direction (direction n i)) hdR
  have hq := stackSmoothRapid (fun i => liftFlux A n v i)
    (flux_smooth hA n hu) (flux_rapid hA n hu hdR)
  have hcE (k : PhaseMode d) : ContinuousOn (fun t => phaseE n v t k) (Ioi 0) := by
    obtain ⟨hU, _, hE, _⟩ := hMoving A n v hA hn.1 hv heq k
    have hu' : ContinuousOn (fun t => phaseU n v t k) (Ioi 0) := by
      intro t ht
      exact (smoothNear_at hU (show t ∈ Ici 0 from le_of_lt ht)).continuousAt.continuousWithinAt
    have hd' : ContinuousOn (deriv (fun t => phaseU n v t k)) (Ioi 0) := by
      intro t ht
      exact ((smoothNear_at hU (show t ∈ Ici 0 from le_of_lt ht)).derivWithin
        (m := 0) (by simp)).continuousAt.continuousWithinAt
    apply (((normalContinuous (m := m) (phaseFreq k)).comp_continuousOn hu').const_smul Complex.I |>.sub
      ((normalContinuous (m := m) n).comp_continuousOn hd')).congr
    intro t ht
    exact hE t (le_of_lt ht)
  have hcQ (k : PhaseMode d) : ContinuousOn (fun t => phaseQ A n v t k) (Ioi 0) := by
    obtain ⟨_, hQ, _⟩ := hMoving A n v hA hn.1 hv heq k
    intro t ht
    exact (smoothNear_at hQ (show t ∈ Ici 0 from le_of_lt ht)).continuousAt.continuousWithinAt
  obtain ⟨E, hE1, hE2, hEr, hEz⟩ := weightedDepth hSpectrum hSizes hg.1 hg.2 n hcE eps s heps
  obtain ⟨Q, hQ1, hQ2, hQr, hQz⟩ := weightedDepth hSpectrum hSizes hq.1 hq.2 n hcQ eps s heps
  exact ⟨E, Q, hE1, hQ1, hE2, hQ2, fun t ht => ⟨hEr t ht, hQr t ht⟩,
    fun t ht => ⟨hEz t ht, hQz t ht⟩⟩

end BoundaryLayers
