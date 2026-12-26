/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Bdry.Correctors
public import BoundaryLayers.Statements.Found.Estimates
import BoundaryLayers.Proofs.Found.ConvexPoincareAndHardy.PoincareHardy
import BoundaryLayers.Proofs.Found.UnitBallWitnessAndSupportingCaps.Main
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Microscopic conormal interpolation. SLN L9576–9597, L9616–9637.
The interpolation uses the argument in PROOF §4.2. -/

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem referenceDomain (Ω : Domain d) : InDomainClass Ω Ω.interior Ω.normal := by
  exact Or.inl ⟨1, le_rfl, 0, by simp [dilatedDomain], by simp [EqOn]⟩

private theorem domainOpen (Ω : Domain d) : IsOpen Ω.interior := by
  obtain ⟨ρ, hρ, heq, _⟩ := Ω.definingFunction
  rw [heq]
  exact isOpen_lt hρ.continuous continuous_const

private theorem restrictSmooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point d → E} {S T : Set (Point d)} (h : SmoothNear T f) (hst : S ⊆ T) :
    SmoothNear S f := by
  obtain ⟨U, ho, hsub, hs⟩ := h
  exact ⟨U, ho, hst.trans hsub, hs⟩

private theorem gradContinuous {u : Field d m} {K : Set (Point d)}
    (hu : SmoothNear K u) : ContinuousOn (gradVec u) K := by
  obtain ⟨V, ho, hs, hv⟩ := hu
  apply ContinuousOn.mono _ hs
  change ContinuousOn (fun x => WithLp.toLp 2 (fun i : Fin d × Fin m =>
    fderiv ℝ u x (basis i.1) i.2)) V
  exact (PiLp.continuous_toLp _ _).comp_continuousOn
    (continuousOn_pi.mpr fun i =>
      (PiLp.continuous_apply _ _ _).comp_continuousOn
        (((hv.fderiv_of_isOpen ho (m := 0) (by simp)).continuousOn).clm_apply
          continuousOn_const))

private theorem normGrad_le {u : Field d m} {x : Point d} :
    ‖gradVec u x‖ ≤ Real.sqrt (Fintype.card (Fin d × Fin m) : ℝ) *
      ‖iteratedFDeriv ℝ 1 u x‖ := by
  rw [norm_iteratedFDeriv_one, EuclideanSpace.norm_eq, ← Real.sqrt_sq (norm_nonneg (fderiv ℝ u x)),
    ← Real.sqrt_mul (Nat.cast_nonneg _)]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _ : Fin d × Fin m, ‖fderiv ℝ u x‖ ^ 2 := ?_
    _ = _ := by simp [nsmul_eq_mul]
  apply Finset.sum_le_sum
  intro i _
  apply pow_le_pow_left₀ (norm_nonneg _)
  change ‖derivCoord i.1 u x i.2‖ ≤ _
  calc
    _ ≤ ‖derivCoord i.1 u x‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖fderiv ℝ u x‖ * ‖basis i.1‖ := (fderiv ℝ u x).le_opNorm _
    _ = _ := by simp [basis]

/-- A continuous derivative of periodic data is bounded by its maximum on the
closed unit cell. SZ17 L164–174. -/
public theorem BdryConormalCap.periodicDerivativeBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point d → E} (hs : ContDiff ℝ ∞ f) (hp : Periodic f) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ B := by
  let K : Set (Point d) := {x | ∀ i, x i ∈ Icc (0 : ℝ) 1}
  have hbox : IsCompact (univ.pi fun _ : Fin d => Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have heq : K = (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)) ⁻¹'
      (univ.pi fun _ : Fin d => Icc (0 : ℝ) 1) := by
    ext x
    simp only [K, mem_ofPred_eq, mem_preimage, mem_univ_pi]
    rfl
  have hc := heq ▸ (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).isCompact_preimage.mpr hbox
  have hcont := hs.continuous_iteratedFDeriv (m := j) (by simp)
  obtain ⟨B, hB⟩ := hc.bddAbove_image hcont.norm.continuousOn
  refine ⟨max B 0, le_max_right .., fun x => ?_⟩
  obtain ⟨y, hy, z, rfl⟩ := TorusCellRepresentative.proof d x
  have htranslate : (fun p => f (p + lattice z)) = f := funext fun p => hp p z
  rw [← iteratedFDeriv_comp_add_right, htranslate]
  exact (hB (mem_image_of_mem _ (fun i => Ico_subset_Icc_self (hy i)))).trans (le_max_left ..)

private theorem boundedScaledCoefficients (A : Coeff d m) (hA : SmoothCoefficients A)
    (k : ℕ) :
    ∃ M ≥ 0, ∀ ε r : ℝ, 0 < r → r ≤ ε →
      SmoothCoeffNear (univ : Set (Point d)) (oscillating A ε) ∧
      ScaledCoeffBound k r univ M (oscillating A ε) := by
  classical
  have hBounds (w : (Fin d × Fin d × Fin m × Fin m) × Fin (k + 1)) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖iteratedFDeriv ℝ (w.2 : ℕ)
        (fun y => A y w.1.1 w.1.2.1 w.1.2.2.1 w.1.2.2.2) x‖ ≤ B := by
    rcases w with ⟨⟨i, j, α, β⟩, n⟩
    exact BdryConormalCap.periodicDerivativeBound (hA.2 i j α β)
      (fun x z => congrFun (congrFun (congrFun (congrFun (hA.1 x z) i) j) α) β) n
  choose M hM0 hM using hBounds
  refine ⟨∑ w, M w, Finset.sum_nonneg (fun w _ => hM0 w), fun ε r hr hre => ?_⟩
  have he := hr.trans_le hre
  let L : Point d →L[ℝ] Point d := ε⁻¹ • ContinuousLinearMap.id ℝ (Point d)
  have hLn : ‖L‖ ≤ ε⁻¹ := by
    dsimp [L]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr he.le)]
    exact mul_le_of_le_one_right (by positivity) (ContinuousLinearMap.norm_id_le)
  constructor
  · intro i j α β
    exact ⟨univ, isOpen_univ, subset_rfl, ((hA.2 i j α β).comp L.contDiff).contDiffOn⟩
  · intro i j α β n hn x _
    let w : (Fin d × Fin d × Fin m × Fin m) × Fin (k + 1) :=
      (⟨i, j, α, β⟩, ⟨n, Nat.lt_succ_of_le hn⟩)
    let f : Point d → ℝ := fun y => A y i j α β
    change r ^ n * ‖iteratedFDeriv ℝ n (f ∘ L) x‖ ≤ _
    rw [L.iteratedFDeriv_comp_right (hA.2 i j α β) x (by simp)]
    calc
      _ ≤ r ^ n * (‖iteratedFDeriv ℝ n f (L x)‖ * ‖L‖ ^ n) := by
        exact mul_le_mul_of_nonneg_left
          (by
            simpa using (ContinuousMultilinearMap.norm_compContinuousLinearMap_le
              (iteratedFDeriv ℝ n f (L x)) (fun _ : Fin n => L))) (by positivity)
      _ ≤ r ^ n * (M w * ε⁻¹ ^ n) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hM w (L x)) (pow_le_pow_left₀ (norm_nonneg _) hLn n)
            (by positivity) (hM0 w)) (by positivity)
      _ = (r / ε) ^ n * M w := by rw [div_eq_mul_inv, mul_pow]; ring
      _ ≤ M w := mul_le_of_le_one_left (hM0 w)
        (pow_le_one₀ (by positivity) ((div_le_one he).2 hre))
      _ ≤ _ := Finset.single_le_sum (fun v _ => hM0 v) (Finset.mem_univ w)

private theorem smoothZero {S : Set (Point d)} : SmoothNear S (0 : Field d m) :=
  ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩

private theorem patchGradientEstimate (hloc : LocalSmoothEstimate.Stmt)
    (hpoinc : ConvexMeanPoincare.Stmt)
    (Ω : Domain d) (A : Coeff d m) (ell : ℝ) (hd : 2 ≤ d)
    (hell : Elliptic ell A) (hA : SmoothCoefficients A) :
    ∃ C > 0, ∀ (ε : ℝ) (x : Point d) (r : ℝ) (u g : Field d m) (G : ℝ),
      x ∈ closure Ω.interior → 0 < r → r ≤ ε → ε ≤ 1 → 0 ≤ G →
      SmoothNear (closure Ω.interior) u → SmoothPatch Ω.interior x r g →
      EqOn (ellipticOp (oscillating A ε) u) 0 (Ω.interior ∩ Metric.ball x r) →
      HasBoundaryCondition .conormal (boundary Ω ∩ Metric.ball x r) Ω.normal
        (oscillating A ε) u g →
      ScaledDerivBound (1 + d + 5) r (closure Ω.interior ∩ Metric.ball x r) G g →
      let μ := volume.restrict (Ω.interior ∩ Metric.ball x r)
      MemLp (gradVec u) 2 μ ∧
        ‖gradVec u x‖ ≤ C * (r ^ (-(d : ℝ) / 2) * normLp 2 μ (gradVec u) + G) := by
  obtain ⟨M, hM, hcoeff⟩ := boundedScaledCoefficients A hA (1 + d + 5)
  obtain ⟨L, hL, hlocal⟩ := hloc (m := m) Ω 1 hd ell M hell.1 hM
  obtain ⟨P, hP, hp⟩ := hpoinc hd
  let N : ℝ := Real.sqrt (Fintype.card (Fin d × Fin m) : ℝ)
  refine ⟨(N + 1) * L * (2 * P + 1), by dsimp [N]; positivity, ?_⟩
  intro ε x r u g G hx hr hre he1 hG hu hg heq hbc hjet
  let K := Ω.interior ∩ Metric.ball x r
  let μ := volume.restrict K
  have hc : closure K ⊆ closure Ω.interior := closure_mono inter_subset_left
  have huK := restrictSmooth hu hc
  have hK : K.Nonempty := by
    obtain ⟨y, hy, hy'⟩ := Metric.mem_closure_iff.1 hx r hr
    exact ⟨y, hy, Metric.mem_ball.2 (by simpa only [dist_comm] using hy')⟩
  have hdiam : ∀ y ∈ K, ∀ z ∈ K, dist y z ≤ 2 * r := by
    intro y hy z hz
    have hy' := Metric.mem_ball.1 hy.2
    have hz' := Metric.mem_ball.1 hz.2
    linarith [dist_triangle_right y z x]
  obtain ⟨_, hgrad, hmean⟩ := hp K (2 * r) ((domainOpen Ω).inter Metric.isOpen_ball)
    hK (Ω.convex.inter (convex_ball _ _)) (by positivity) hdiam u huK
  let v : Field d m := fun y => u y - volumeMean K u
  have hv : SmoothNear (closure K) v := by
    obtain ⟨U, ho, hsub, hs⟩ := huK
    exact ⟨U, ho, hsub, hs.sub contDiffOn_const⟩
  have hder (y : Point d) : fderiv ℝ v y = fderiv ℝ u y := fderiv_sub_const _
  have hflux (i : Fin d) : flux (oscillating A ε) v i = flux (oscillating A ε) u i := by
    funext y
    simp only [flux, derivCoord, hder]
  have hveq : EqOn (ellipticOp (oscillating A ε) v) 0 K := by
    intro y hy
    simpa only [ellipticOp, hflux] using heq hy
  have hvbc : HasBoundaryCondition .conormal (boundary Ω ∩ Metric.ball x r)
      Ω.normal (oscillating A ε) v g := by
    simpa only [HasBoundaryCondition, conormal, hflux] using hbc
  obtain ⟨hcs, hcb⟩ := hcoeff ε r hr hre
  have hAε : Elliptic ell (oscillating A ε) := ⟨hell.1, fun y => hell.2 (ε⁻¹ • y)⟩
  have hz : ScaledDerivBound (1 + d + 5) r (closure Ω.interior ∩ Metric.ball x r)
      0 (0 : Field d m) := by
    intro j hj y hy
    simp
  have hb := hlocal Ω.interior Ω.normal (referenceDomain Ω) .conormal x r
    (oscillating A ε) 0 g v 0 G hx hr (Or.inl (by linarith)) hAε le_rfl hG
    (fun i j α β => restrictSmooth (hcs i j α β) (subset_univ _))
    (fun i j α β n hn y _ => hcb i j α β n hn y trivial)
    hv smoothZero hg hz hjet hveq hvbc
  have h1 := hb.2 1 le_rfl x ⟨hx, Metric.mem_ball_self (by positivity)⟩
  have hvgrad : gradVec v x = gradVec u x := by simp only [gradVec, derivCoord, hder]
  have htarget : r * ‖gradVec u x‖ ≤
      r * ((N + 1) * L * (2 * P + 1) *
        (r ^ (-(d : ℝ) / 2) * normLp 2 μ (gradVec u) + G)) := by
    have hN : 0 ≤ N := Real.sqrt_nonneg _
    have hrp : 0 ≤ r ^ (-(d : ℝ) / 2) := by positivity
    have hnorm : 0 ≤ normLp 2 μ (gradVec u) := lpNorm_nonneg
    calc
      _ ≤ N * (r * ‖iteratedFDeriv ℝ 1 v x‖) := by
        rw [← hvgrad, ← mul_left_comm]; gcongr
        exact normGrad_le
      _ ≤ N * (L * (r ^ (-(d : ℝ) / 2) * normLp 2 μ v + r * G)) := by
        exact mul_le_mul_of_nonneg_left
          (by simpa only [pow_one, mul_zero, add_zero] using h1) hN
      _ ≤ N * (L * (r ^ (-(d : ℝ) / 2) *
          (P * (2 * r) * normLp 2 μ (gradVec u)) + r * G)) := by
        gcongr
        exact hmean.2
      _ = r * (N * L * (2 * P * (r ^ (-(d : ℝ) / 2) *
          normLp 2 μ (gradVec u)) + G)) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hr.le
        rw [mul_assoc ((N + 1) * L)]
        apply mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hL.le) _
          (by positivity) (by positivity)
        nlinarith only [mul_nonneg hrp hnorm, hG, mul_nonneg (by linarith : 0 ≤ 2 * P) hG]
  exact ⟨hgrad, le_of_mul_le_mul_left htarget hr⟩

private theorem halfPowerInterpolation {U V : Set (Point d)} {W : FluxField d m}
    {S : ℝ} (hU : MeasurableSet U) (hUV : U ⊆ V) (hW : MemLp W 2 (volume.restrict U))
    (hf : Integrable (fun y => Real.sqrt ‖W y‖) (volume.restrict V))
    (hS : 0 ≤ S) (hbound : ∀ y ∈ U, ‖W y‖ ≤ S) :
    normLp 2 (volume.restrict U) W ≤
      S ^ (3 / 4 : ℝ) * Real.sqrt (∫ y in V, Real.sqrt ‖W y‖) := by
  let f := fun y => Real.sqrt ‖W y‖
  let I := ∫ y in V, f y
  have hI : 0 ≤ I := integral_nonneg fun _ => Real.sqrt_nonneg _
  have hμ : volume.restrict U ≤ volume.restrict V := Measure.restrict_mono hUV le_rfl
  have hsquare : Integrable (fun y => ‖W y‖ ^ 2) (volume.restrict U) :=
    (memLp_two_iff_integrable_sq_norm hW.aestronglyMeasurable).1 hW
  have hpoint (y : Point d) (hy : y ∈ U) : ‖W y‖ ^ 2 ≤ S ^ (3 / 2 : ℝ) * f y := by
    have hpower : ‖W y‖ ^ 2 = ‖W y‖ ^ (3 / 2 : ℝ) * f y := by
      change ‖W y‖ ^ 2 = ‖W y‖ ^ (3 / 2 : ℝ) * Real.sqrt ‖W y‖
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add_of_nonneg (norm_nonneg _)
        (by norm_num) (by norm_num)]
      norm_num [Real.rpow_two]
    rw [hpower]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (norm_nonneg _) (hbound y hy) (by norm_num))
      (Real.sqrt_nonneg _)
  have henergy : (∫ y in U, ‖W y‖ ^ 2) ≤ S ^ (3 / 2 : ℝ) * I := by
    calc
      _ ≤ ∫ y in U, S ^ (3 / 2 : ℝ) * f y :=
        integral_mono_ae hsquare ((hf.mono_measure hμ).const_mul _)
          ((ae_restrict_iff' hU).2 (ae_of_all _ hpoint))
      _ = S ^ (3 / 2 : ℝ) * ∫ y in U, f y := integral_const_mul ..
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (integral_mono_measure hμ (ae_of_all _ fun _ => Real.sqrt_nonneg _) hf) (by positivity)
  have hp : exponent 2 = 2 := by norm_num [exponent]
  rw [normLp, hp, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hW.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  calc
    _ ≤ Real.sqrt (S ^ (3 / 2 : ℝ) * I) := Real.sqrt_le_sqrt henergy
    _ = _ := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ S ^ (3 / 2 : ℝ)), Real.sqrt_eq_rpow,
        ← Real.rpow_mul hS]
      change S ^ (3 / 2 * (1 / 2) : ℝ) * Real.sqrt I = S ^ (3 / 4 : ℝ) * Real.sqrt I
      norm_num

private theorem youngFourth {S B θ : ℝ} (hS : 0 ≤ S) (hB : 0 ≤ B) (hθ : 0 < θ) :
    S ^ (3 / 4 : ℝ) * B ≤ θ * S + θ⁻¹ ^ 3 * B ^ 4 := by
  have hpq : (4 / 3 : ℝ).HolderConjugate 4 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hidentity : (θ * S) ^ (3 / 4 : ℝ) * (θ⁻¹ ^ (3 / 4 : ℝ) * B) =
      S ^ (3 / 4 : ℝ) * B := by
    rw [Real.mul_rpow hθ.le hS, Real.inv_rpow hθ.le]
    have hne : θ ^ (3 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hθ _).ne'
    field_simp
  have hfirst : ((θ * S) ^ (3 / 4 : ℝ)) ^ (4 / 3 : ℝ) = θ * S := by
    rw [← Real.rpow_mul (by positivity), show (3 / 4 : ℝ) * (4 / 3) = 1 by norm_num,
      Real.rpow_one]
  have hsecond : (θ⁻¹ ^ (3 / 4 : ℝ) * B) ^ (4 : ℝ) = θ⁻¹ ^ 3 * B ^ 4 := by
    rw [Real.mul_rpow (by positivity) hB, ← Real.rpow_mul (by positivity),
      show (3 / 4 : ℝ) * 4 = (3 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [← hidentity]
  refine (Real.young_inequality_of_nonneg (by positivity) (by positivity) hpq).trans ?_
  rw [hfirst, hsecond]
  exact add_le_add (div_le_self (by positivity) (by norm_num)) (div_le_self (by positivity) (by norm_num))

private theorem dyadicBound {S : ℕ → ℝ} {T B D : ℝ} (hT : 1 ≤ T)
    (hS : ∀ j, 0 ≤ S j) (hB : ∀ j, S j ≤ B)
    (hrec : ∀ j, S j ≤ (2 * T)⁻¹ * S (j + 1) + T ^ j * D) :
    S 0 ≤ 2 * D := by
  let Z := ⨆ j : ℕ, S j / T ^ j
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hbounded : BddAbove (range fun j : ℕ => S j / T ^ j) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact (div_le_self (hS j) (one_le_pow₀ hT)).trans (hB j)
  have hZ : ∀ j, S j / T ^ j ≤ Z := le_ciSup hbounded
  have hZle : Z ≤ Z / 2 + D := by
    apply ciSup_le
    intro j
    have hj : 0 < T ^ j := pow_pos hT0 _
    calc
      _ ≤ ((2 * T)⁻¹ * S (j + 1) + T ^ j * D) / T ^ j :=
        div_le_div_of_nonneg_right (hrec j) hj.le
      _ = (S (j + 1) / T ^ (j + 1)) / 2 + D := by
        rw [pow_succ]
        field_simp
      _ ≤ Z / 2 + D := add_le_add
        (div_le_div_of_nonneg_right (hZ (j + 1)) (by norm_num : 0 ≤ (2 : ℝ))) le_rfl
  have h0 : S 0 ≤ Z := by simpa using hZ 0
  linarith

private theorem scaleFourth {r I C : ℝ} (d : ℕ) (hr : 0 < r) (hI : 0 ≤ I) :
    (C * (r ^ (-(d : ℝ) / 2) * Real.sqrt I)) ^ 4 =
      C ^ 4 * (r⁻¹ ^ d * I) ^ 2 := by
  have hup : (r ^ (-(d : ℝ) / 2)) ^ 4 = (r⁻¹ ^ d) ^ 2 := by
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hr.le,
      show -(d : ℝ) / 2 * (4 : ℕ) = -((d * 2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg_eq_inv_rpow, Real.rpow_natCast, pow_mul]
  have hsq : (Real.sqrt I) ^ 4 = I ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hI]
  rw [mul_pow, mul_pow, hup, hsq, mul_pow]

/-- The cap gradient estimate with exponent one half. SLN L9576–9597 and
PROOF §4.2. -/
public theorem BdryConormalCap.of_inputs (hloc : LocalSmoothEstimate.Stmt) :
    BdryConormalCap.Stmt := by
  intro d m Ω A ell hd hell hA
  obtain ⟨C, hC, hlocal⟩ :=
    patchGradientEstimate hloc ConvexMeanPoincare.proof Ω A ell hd hell hA
  obtain ⟨c, hc, V, hV, hvolume⟩ := DomainCapVolume.proof Ω hd
  let T : ℝ := (2 : ℝ) ^ (2 * d)
  let θ : ℝ := (2 * T)⁻¹
  let Q : ℝ := θ⁻¹ ^ 3 * C ^ 4 * T ^ 2 * V ^ 2
  have hT : 1 ≤ T := one_le_pow₀ (by norm_num)
  have hθ : 0 < θ := inv_pos.mpr (mul_pos (by norm_num) (zero_lt_one.trans_le hT))
  have hQ : 0 ≤ Q := by positivity
  refine ⟨2 * (Q + C), by linarith, ?_⟩
  intro ε q u g G hε hε1 hq hu hg heq hbc hjet
  let K := Ω.interior ∩ Metric.ball q ε
  let f := fun y => Real.sqrt ‖gradVec u y‖
  have hcompact : IsCompact (closure Ω.interior) :=
    Metric.isCompact_iff_isClosed_bounded.2 ⟨isClosed_closure, Ω.bounded.closure⟩
  have hcont := gradContinuous hu
  have hf : Integrable f (volume.restrict K) :=
    (Real.continuous_sqrt.comp_continuousOn hcont.norm).integrableOn_compact hcompact |>.mono_set
      (fun _ hy => subset_closure hy.1)
  refine ⟨hf, ?_⟩
  have hqcl : q ∈ closure Ω.interior := frontier_subset_closure hq
  have hG := (norm_nonneg (iteratedFDeriv ℝ 0 g q)).trans
    (by simpa only [pow_zero, one_mul] using
      hjet 0 (Nat.zero_le _) q ⟨hqcl, Metric.mem_ball_self hε⟩)
  obtain ⟨hvolmin, hvolmax⟩ := hvolume Ω.interior Ω.normal (referenceDomain Ω)
    q hqcl ε hε (Or.inl (by linarith))
  have hvoltop : volume K ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvolmax
  have hvolpos : 0 < (volume K).toReal := by
    have hsmall : 0 < c * ε ^ d := by positivity
    exact hsmall.trans_le
      (by simpa only [ENNReal.toReal_ofReal hsmall.le] using ENNReal.toReal_mono hvoltop hvolmin)
  have hvol : (volume K).toReal ≤ V * ε ^ d := by
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ V * ε ^ d)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hvolmax
  let I := ∫ y in K, f y
  let avg := (volume K).toReal⁻¹ * I
  have hI : 0 ≤ I := integral_nonneg fun _ => Real.sqrt_nonneg _
  have havg : 0 ≤ avg := by positivity
  have hIavg : I = (volume K).toReal * avg := by
    dsimp [avg]
    field_simp
  let b (j : ℕ) := ε - ε / (2 : ℝ) ^ (j + 1)
  let r (j : ℕ) := ε / (2 : ℝ) ^ (j + 2)
  have hb0 : b 0 = ε / 2 := by dsimp [b]; ring
  have hb (j : ℕ) : b j < ε := sub_lt_self _ (div_pos hε (pow_pos (by norm_num) _))
  have hstep (j : ℕ) : b j + r j = b (j + 1) := by
    dsimp [b, r]
    simp only [pow_succ]
    field_simp
    ring
  have hr (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  have hbpos (j : ℕ) : 0 < b j := by
    dsimp [b]
    apply sub_pos.mpr
    exact div_lt_self hε (one_lt_pow₀ (by norm_num) (by omega))
  let X (j : ℕ) := closure Ω.interior ∩ Metric.ball q (b j)
  let S (j : ℕ) := ⨆ y : X j, ‖gradVec u y.1‖
  obtain ⟨B, hB⟩ := hcompact.bddAbove_image hcont.norm
  have hbound (j : ℕ) : BddAbove (range fun y : X j => ‖gradVec u y.1‖) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact hB (mem_image_of_mem _ y.2.1)
  have hpt (j : ℕ) (y : Point d) (hy : y ∈ X j) : ‖gradVec u y‖ ≤ S j :=
    le_ciSup (hbound j) ⟨y, hy⟩
  have hS (j : ℕ) : 0 ≤ S j :=
    (norm_nonneg _).trans (hpt j q ⟨hqcl, Metric.mem_ball_self (hbpos j)⟩)
  have hSB (j : ℕ) : S j ≤ B := by
    let : Nonempty (X j) := ⟨⟨q, hqcl, Metric.mem_ball_self (hbpos j)⟩⟩
    exact ciSup_le fun y => hB (mem_image_of_mem _ y.2.1)
  have hrec (j : ℕ) : S j ≤ θ * S (j + 1) + T ^ j * (Q * avg ^ 2 + C * G) := by
    let : Nonempty (X j) := ⟨⟨q, hqcl, Metric.mem_ball_self (hbpos j)⟩⟩
    apply ciSup_le
    intro y
    let U := Ω.interior ∩ Metric.ball y.1 (r j)
    have hball : Metric.ball y.1 (r j) ⊆ Metric.ball q (b (j + 1)) := by
      intro z hz
      have hz' := Metric.mem_ball.1 hz
      have hy := Metric.mem_ball.1 y.2.2
      exact Metric.mem_ball.2 (by linarith [dist_triangle z y.1 q, hstep j])
    have hbig : Metric.ball y.1 (r j) ⊆ Metric.ball q ε :=
      hball.trans (Metric.ball_subset_ball (hb (j + 1)).le)
    have hre : r j ≤ ε := by
      dsimp [r]
      exact div_le_self hε.le (one_le_pow₀ (by norm_num))
    have hj : ScaledDerivBound (1 + d + 5) (r j)
        (closure Ω.interior ∩ Metric.ball y.1 (r j)) G g := by
      intro k hk z hz
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hr j).le hre k)
        (norm_nonneg _)).trans
          (hjet k (by omega) z ⟨hz.1, hbig hz.2⟩)
    have heqU : EqOn (ellipticOp (oscillating A ε) u) 0 U :=
      fun z hz => heq (show z ∈ K from ⟨hz.1, hbig hz.2⟩)
    obtain ⟨hm, hgrad⟩ := hlocal ε y.1 (r j) u g G y.2.1 (hr j) hre hε1 hG hu
      (restrictSmooth hg inter_subset_left)
      heqU
      (fun z hz => hbc z ⟨hz.1, hbig hz.2⟩) hj
    have hnorm := halfPowerInterpolation
      ((domainOpen Ω).measurableSet.inter Metric.isOpen_ball.measurableSet)
      (fun z (hz : z ∈ U) => show z ∈ K from ⟨hz.1, hbig hz.2⟩) hm hf
      (hS (j + 1)) (fun z hz => hpt (j + 1) z ⟨subset_closure hz.1, hball hz.2⟩)
    let W := C * ((r j) ^ (-(d : ℝ) / 2) * Real.sqrt I)
    have hyoung := youngFourth (hS (j + 1)) (B := W) (by dsimp [W]; positivity) hθ
    have hrinv : (r j)⁻¹ = (2 : ℝ) ^ (j + 2) * ε⁻¹ := by
      simp [r, div_eq_mul_inv, mul_comm]
    have hmass : (r j)⁻¹ ^ d * I ≤ ((2 : ℝ) ^ (j + 2)) ^ d * (V * avg) := by
      rw [hrinv, mul_pow, hIavg, mul_assoc, ← mul_assoc (ε⁻¹ ^ d)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ havg
      calc
        _ ≤ ε⁻¹ ^ d * (V * ε ^ d) :=
          mul_le_mul_of_nonneg_left hvol (by positivity)
        _ = V := by rw [inv_pow]; field_simp
    have hfourth : θ⁻¹ ^ 3 * W ^ 4 ≤ T ^ j * (Q * avg ^ 2) := by
      rw [show W ^ 4 = C ^ 4 * ((r j)⁻¹ ^ d * I) ^ 2 from scaleFourth d (hr j) hI]
      calc
        _ ≤ θ⁻¹ ^ 3 * (C ^ 4 * (((2 : ℝ) ^ (j + 2)) ^ d * (V * avg)) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hmass 2) (by positivity)) (by positivity)
        _ = _ := by
          rw [mul_pow, mul_pow V, ← pow_mul, ← pow_mul]
          rw [show (j + 2) * (d * 2) = (2 * d) * (j + 2) by ring, pow_mul, pow_add]
          change θ⁻¹ ^ 3 * (C ^ 4 * (T ^ j * T ^ 2 * (V ^ 2 * avg ^ 2))) = _
          dsimp [Q]
          ring
    calc
      _ ≤ C * ((r j) ^ (-(d : ℝ) / 2) * normLp 2 (volume.restrict U) (gradVec u) + G) := hgrad
      _ ≤ C * ((r j) ^ (-(d : ℝ) / 2) * (S (j + 1) ^ (3 / 4 : ℝ) * Real.sqrt I) + G) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hnorm (by positivity)) le_rfl) hC.le
      _ = S (j + 1) ^ (3 / 4 : ℝ) * W + C * G := by dsimp [W]; ring
      _ ≤ θ * S (j + 1) + θ⁻¹ ^ 3 * W ^ 4 + C * G := add_le_add hyoung le_rfl
      _ ≤ θ * S (j + 1) + T ^ j * (Q * avg ^ 2 + C * G) := by
        rw [mul_add, add_assoc]
        exact add_le_add le_rfl
          (add_le_add hfourth (le_mul_of_one_le_left (mul_nonneg hC.le hG) (one_le_pow₀ hT)))
  have hstart := dyadicBound hT hS hSB hrec
  intro x hx
  have hx0 : x ∈ X 0 := by simpa only [X, hb0] using hx
  exact (hpt 0 x hx0).trans (hstart.trans (by
    change 2 * (Q * avg ^ 2 + C * G) ≤ 2 * (Q + C) * (avg ^ 2 + G)
    nlinarith only [mul_nonneg hQ hG, mul_nonneg hC.le (sq_nonneg avg)]))

end BoundaryLayers
