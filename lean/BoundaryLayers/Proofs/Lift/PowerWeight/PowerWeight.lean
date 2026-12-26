/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

import all BoundaryLayers.Proofs.Lift.PowerWeight.SlabEstimate
public import BoundaryLayers.Statements.Lip.Iteration
import BoundaryLayers.Proofs.Found.UnitBallWitnessAndSupportingCaps.Main

public import BoundaryLayers.Statements.Lift.Weight
public import BoundaryLayers.Statements.Lift.Recover
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.Log
import BoundaryLayers.Proofs.Cell.CellColumns.CellColumns
public import BoundaryLayers.Statements.Lift.Energy

/-! Power-weight estimates on the half-cylinder, for the matched fluxes of
SZ17 L925–941 and L1605–1627. The argument uses PROOF §§7.4–7.5. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology Function

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem stackMemLp {F : Fin d → LiftFunction d m} (hF : LiftFluxData F) :
    MemLp (liftStack F) 2 (cylinderMeasure d) := by
  refine MemLp.of_eval_piLp fun ⟨i, α⟩ => ?_
  have hi : MemLp (F i) 2 (cylinderMeasure d) := by
    simpa [iteratedFDeriv_zero_eq_comp, Function.comp_def] using
      ((hF i).2.2 0).continuousLinearMap_comp
        (continuousMultilinearCurryFin0 ℝ (Point d × ℝ) (Value m)).toContinuousLinearEquiv.toContinuousLinearMap
  exact hi.eval_piLp α

private theorem gradientFluxData {n : Point d} {v : LiftFunction d m} (hv : LiftClass n v) :
    LiftFluxData (fun i => liftDeriv n i v) := by
  obtain ⟨U, hU, hcU, hvU⟩ := hv.1
  intro i
  refine ⟨⟨U, hU, hcU, (hvU.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const⟩,
    ?_, hv.2.2 i⟩
  intro t ht θ k
  let a : Point d × ℝ := (lattice k, 0)
  let z : Point d × ℝ := (θ, t)
  have he : EqOn (fun y => v (y + a)) v (cylinder d) := by
    rintro ⟨x, s⟩ hs
    simpa [a] using hv.2.1 s hs x k
  have hd (x : Point d × ℝ) (hx : x ∈ cylinder d) : DifferentiableAt ℝ v x :=
    (hvU.contDiffAt (hU.mem_nhds (hcU hx))).differentiableAt (by simp)
  have hdu : DifferentiableAt ℝ (fun y => v (y + a)) z :=
    (hd (z + a) (by simpa [cylinder, z, a] using ht)).comp z
      (differentiableAt_id.add_const a)
  have huniq : UniqueDiffWithinAt ℝ (cylinder d) z := by
    rw [show cylinder d = (univ : Set (Point d)) ×ˢ Ici 0 by ext x; simp [cylinder]]
    exact (uniqueDiffOn_univ.prod (uniqueDiffOn_Ici (0 : ℝ))) z ⟨mem_univ _, ht⟩
  have hf := fderivWithin_congr' (𝕜 := ℝ) he (show z ∈ cylinder d from ht)
  rw [hdu.fderivWithin huniq, (hd z ht).fderivWithin huniq, fderiv_comp_add_right] at hf
  have hz : z + a = (θ + lattice k, t) := by simp [a, z]
  rw [hz] at hf
  exact congrArg (fun L : (Point d × ℝ) →L[ℝ] Value m => L (project n (basis i), -n i)) hf

private theorem lpBoundCongr {μ : Measure (Point d × ℝ)}
    {f g : Point d × ℝ → Vec (Fin d × Fin m)} {B : ℝ}
    (hfg : f =ᵐ[μ] g) (hf : LpBound 2 μ f B) : LpBound 2 μ g B := by
  refine ⟨hf.1.ae_eq hfg, ?_⟩
  simpa only [normLp, lpNorm, eLpNorm_congr_ae hfg] using hf.2

private theorem powerEstimate (strong : LiftEnergyStrong.Stmt)
    (membership : LiftEnergyMembership.Stmt) (power : LiftEnergyPower.Stmt) :
    LiftPowerEstimate.Stmt := by
  intro d β hd hβ₀ hβ₁ m ℓ M hℓ hM
  obtain ⟨C, hC, hpow⟩ := power d β hd hβ₀ hβ₁ m ℓ M hℓ hM
  refine ⟨C, hC, ?_⟩
  intro A hAell hA hAM bc n hn G v hG hv hweight
  let F := fun i => liftDeriv n i v
  have hFd : LiftFluxData F := gradientFluxData hv.2.1
  have hG₂ := stackMemLp hG
  have htrace (hb : bc = .dirichlet) (θ : Point d) : v (θ, 0) = 0 := by
    subst bc
    exact hv.2.2.2 θ
  obtain ⟨hF₂, hspace⟩ := membership d m bc n hn v hv.2.1 htrace
  have hflux :
      (fun i z => vec fun α => liftAct A n (liftStack F) z (i, α) - G i z α) =
        fun i z => liftFlux A n v i z - G i z := by
    funext i z
    exact PiLp.ext fun α => rfl
  have heq := (strong d m bc A n hA hn G F hG hFd hG₂ hF₂ hspace).2
  change ((∀ θ t, 0 < t → (∑ i, liftDeriv n i
    ((fun i z => vec fun α => liftAct A n (liftStack F) z (i, α) - G i z α) i) (θ, t)) = 0) ∧
    (bc = .conormal → ∀ θ, (∑ i, n i •
      ((fun i z => vec fun α => liftAct A n (liftStack F) z (i, α) - G i z α) i (θ, 0))) = 0)) → _ at heq
  rw [hflux] at heq
  have hmatched := heq ⟨hv.2.2.1, fun hb θ => by subst bc; exact hv.2.2.2.2.2 θ⟩
  have hac : liftPowerMeasure d β ≪ cylinderMeasure d := withDensity_absolutelyContinuous _ _
  have hGae := hac.ae_eq hG₂.coeFn_toLp
  have hFae := hac.ae_eq hF₂.coeFn_toLp
  have hm := hpow A hAell hA hAM bc n hn _ _ hmatched (hweight.ae_eq hGae.symm)
  apply lpBoundCongr hFae
  simpa only [normLp, lpNorm, eLpNorm_congr_ae hGae] using hm


private theorem slabMeasurable (i : ℤ) : MeasurableSet (liftSlab d i) :=
  measurableSet_Ico.preimage measurable_snd

private theorem slabDisjoint (d : ℕ) : Pairwise (Disjoint on liftSlab d) := by
  intro i j hij
  wlog h : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (le_of_not_gt h) hij.symm)).symm
  refine Set.disjoint_left.2 fun z hi hj => ?_
  exact (not_lt_of_ge (hj.1.trans' (zpow_le_zpow_right₀ (by norm_num) (by omega)))) hi.2

private theorem iUnionSlab (d : ℕ) : ⋃ i : ℤ, liftSlab d i = {z | 0 < z.2} := by
  ext z
  rw [mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    exact (zpow_pos (by norm_num : (0 : ℝ) < 2) i).trans_le hi.1
  · intro hz
    change 0 < z.2 at hz
    exact ⟨Int.log 2 z.2, Int.zpow_log_le_self (by norm_num) hz,
      Int.lt_zpow_succ_log_self (by norm_num) z.2⟩

private theorem depthAE (d : ℕ) : ∀ᵐ z ∂cylinderMeasure d, 0 < z.2 := by
  have : SFinite (torus d) := by unfold torus; infer_instance
  rw [cylinderMeasure, Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)]
  exact ae_of_all _ fun _ => ae_restrict_mem measurableSet_Ioi

private theorem cylinderSum (d : ℕ) :
    Measure.sum (fun i : ℤ => (cylinderMeasure d).restrict (liftSlab d i)) =
      cylinderMeasure d := by
  rw [← Measure.restrict_iUnion (slabDisjoint d) (fun _ => slabMeasurable _), iUnionSlab]
  exact Measure.restrict_eq_self_of_ae_mem (depthAE d)

private def slabPart (i : ℤ) (G : LiftLp d m) : LiftLp d m :=
  ((Lp.memLp G).indicator (slabMeasurable i)).toLp ((liftSlab d i).indicator G)

private theorem slabPartAE (i : ℤ) (G : LiftLp d m) :
    ⇑(slabPart i G) =ᵐ[cylinderMeasure d] (liftSlab d i).indicator G :=
  MemLp.coeFn_toLp _

private theorem slabPartSupport (i : ℤ) (G : LiftLp d m) :
    ∀ᵐ z ∂(cylinderMeasure d).restrict (liftSlab d i)ᶜ, slabPart i G z = 0 := by
  filter_upwards [(slabPartAE i G).filter_mono (ae_mono Measure.restrict_le_self),
    ae_restrict_mem (slabMeasurable (d := d) i).compl] with z hz hout
  exact hz.trans (indicator_of_notMem hout _)

private theorem normSlabPart (i : ℤ) (G : LiftLp d m) : ‖slabPart i G‖ = liftSlabNorm i G := by
  change ‖slabPart i G‖ = lpNorm G (exponent 2) _
  rw [Lp.norm_def, eLpNorm_congr_ae (slabPartAE i G), eLpNorm_indicator_eq_eLpNorm_restrict (slabMeasurable i)]
  norm_num [exponent, lpNorm]

private theorem normSlabPartLe (i : ℤ) (G : LiftLp d m) : ‖slabPart i G‖ ≤ ‖G‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (slabPartAE i G)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top G) (eLpNorm_indicator_le _ (slabMeasurable i))

private theorem slabPartInner (i : ℤ) (G H : LiftLp d m) :
    inner ℝ (slabPart i G) H = inner ℝ G (slabPart i H) := by
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [slabPartAE i G, slabPartAE i H] with z hG hH
  by_cases hz : z ∈ liftSlab d i
  · simp [hG, hH, hz]
  · simp [hG, hH, hz]

private theorem slabPartIdem (i : ℤ) (G : LiftLp d m) :
    slabPart i (slabPart i G) = slabPart i G := by
  apply Lp.ext
  filter_upwards [slabPartAE i (slabPart i G), slabPartAE i G] with z h₁ h₂
  by_cases hz : z ∈ liftSlab d i
  · simp [h₁, hz]
  · simp [h₁, h₂, hz]

private theorem liftActAdjoint (A : Coeff d m) (n : Point d) (G H : LiftLp d m)
    (z : Point d × ℝ) :
    inner ℝ (liftAct A n G z) (H z) = inner ℝ (liftAct (adjoint A) n H z) (G z) := by
  have h (B : Coeff d m) (u v : LiftLp d m) :
      inner ℝ (liftAct B n u z) (v z) =
        ∑ p : Fin d × Fin m, ∑ q : Fin d × Fin m,
          v z p * (B (z.1 - z.2 • n) p.1 q.1 p.2 q.2 * u z q) := by
    simp only [liftAct, actOnGradient, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      vec, Fintype.sum_prod_type, Finset.mul_sum]
  rw [h A G H, h (adjoint A) H G, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [adjoint, Matrix.transpose_apply]
  ring

private theorem energyAdjoint {bc : BoundaryCondition} {A : Coeff d m} {n : Point d}
    {G H V W : LiftLp d m} (hW : LiftEnergyEq bc A n G W)
    (hV : LiftEnergyEq bc (adjoint A) n H V) : inner ℝ W H = inner ℝ G V := by
  rw [real_inner_comm H W, L2.inner_def (𝕜 := ℝ) H W, L2.inner_def (𝕜 := ℝ) G V,
    ← (hV.2 W hW.1).2.2,
    ← (hW.2 V hV.1).2.2]
  exact integral_congr_ae (ae_of_all _ fun z => (liftActAdjoint A n W V z).symm)


private def slabProjection (i : ℤ) : LiftLp d m →+ LiftLp d m where
  toFun := slabPart i
  map_zero' := by
    apply Lp.ext
    filter_upwards [slabPartAE (d := d) (m := m) i 0,
      Lp.coeFn_zero (Vec (Fin d × Fin m)) 2 (cylinderMeasure d)] with z hz h0
    change slabPart i (0 : LiftLp d m) z = (0 : LiftLp d m) z
    rw [hz]
    by_cases hi : z ∈ liftSlab d i
    · rw [indicator_of_mem hi]
    · rw [indicator_of_notMem hi, h0, Pi.zero_apply]
  map_add' G H := by
    apply Lp.ext
    filter_upwards [slabPartAE i (G + H), slabPartAE i G, slabPartAE i H,
      Lp.coeFn_add G H, Lp.coeFn_add (slabPart i G) (slabPart i H)] with z hsum hG hH h₁ h₂
    change slabPart i (G + H) z = (slabPart i G + slabPart i H : LiftLp d m) z
    rw [hsum, h₂, Pi.add_apply]
    by_cases hi : z ∈ liftSlab d i
    · rw [indicator_of_mem hi, h₁, Pi.add_apply, hG, hH, indicator_of_mem hi, indicator_of_mem hi]
    · rw [indicator_of_notMem hi, hG, hH, indicator_of_notMem hi, indicator_of_notMem hi, add_zero]

private theorem energyAdd {bc : BoundaryCondition} {A : Coeff d m} {n : Point d}
    {G H V W : LiftLp d m} (hV : LiftEnergyEq bc A n G V)
    (hW : LiftEnergyEq bc A n H W) : LiftEnergyEq bc A n (G + H) (V + W) := by
  refine ⟨(liftEnergySpace bc n).add_mem hV.1 hW.1, fun Z hZ => ?_⟩
  obtain ⟨hV₁, _, hV₂⟩ := hV.2 Z hZ
  obtain ⟨hW₁, _, hW₂⟩ := hW.2 Z hZ
  have hsum : (fun z => inner ℝ (liftAct A n (V + W : LiftLp d m) z) (Z z)) =ᵐ[cylinderMeasure d]
      fun z => inner ℝ (liftAct A n V z) (Z z) + inner ℝ (liftAct A n W z) (Z z) := by
    filter_upwards [Lp.coeFn_add V W] with z hz
    rw [show liftAct A n (V + W : LiftLp d m) z = liftAct A n V z + liftAct A n W z by
      apply PiLp.ext
      rintro ⟨i, α⟩
      change (∑ j, ∑ β, A (z.1 - z.2 • n) i j α β * (V + W : LiftLp d m) z (j, β)) = _
      rw [hz, Pi.add_apply]
      simp [liftAct, actOnGradient, vec, mul_add, Finset.sum_add_distrib]]
    exact inner_add_left _ _ _
  refine ⟨(hV₁.add hW₁).congr hsum.symm, L2.integrable_inner (𝕜 := ℝ) _ _, ?_⟩
  calc
    _ = (∫ z, inner ℝ (liftAct A n V z) (Z z) ∂cylinderMeasure d) +
        ∫ z, inner ℝ (liftAct A n W z) (Z z) ∂cylinderMeasure d :=
      (integral_congr_ae hsum).trans (integral_add hV₁ hW₁)
    _ = inner ℝ G Z + inner ℝ H Z := by rw [hV₂, hW₂, L2.inner_def (𝕜 := ℝ) G Z,
      L2.inner_def (𝕜 := ℝ) H Z]
    _ = _ := by rw [← inner_add_left, L2.inner_def (𝕜 := ℝ) (G + H) Z]

private theorem energyResponse (solve : LiftEnergySolve.Stmt) (bc : BoundaryCondition)
    {A : Coeff d m} {ℓ : ℝ} (hs : SmoothCoefficients A) (he : Elliptic ℓ A) (n : Point d) :
    ∃ T : LiftLp d m →+ LiftLp d m, ∀ G, LiftEnergyEq bc A n G (T G) ∧ ‖T G‖ ≤ ℓ⁻¹ * ‖G‖ := by
  choose T hT hbound huniq using solve d m bc A ℓ hs he n
  refine ⟨{ toFun := T, map_zero' := ?_, map_add' := ?_ }, fun G => ⟨hT G, hbound G⟩⟩
  · exact norm_eq_zero.mp ((by simpa using hbound 0 : ‖T 0‖ ≤ 0).antisymm (norm_nonneg _))
  · intro G H
    exact (huniq _ _ (energyAdd (hT G) (hT H))).symm

private theorem normOfSqBound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 2 ≤ b * a) : a ≤ b := by
  rcases ha.eq_or_lt with rfl | ha'
  · exact hb
  · by_contra! hlt
    nlinarith [mul_pos ha' (sub_pos.mpr hlt)]

private theorem reverseBlock {bc : BoundaryCondition} {A : Coeff d m} {n : Point d}
    (S T : LiftLp d m →+ LiftLp d m)
    (hS : ∀ G, LiftEnergyEq bc A n G (S G))
    (hT : ∀ G, LiftEnergyEq bc (adjoint A) n G (T G)) (i j : ℤ) {B : ℝ} (hB : 0 ≤ B)
    (hforward : ∀ H, ‖slabPart j (T (slabPart i H))‖ ≤ B * ‖H‖) (G : LiftLp d m) :
    ‖slabPart i (S (slabPart j G))‖ ≤ B * ‖G‖ := by
  let V := S (slabPart j G)
  let U := slabPart i V
  have hpair : inner ℝ U U = inner ℝ G (slabPart j (T U)) := by
    calc
      inner ℝ U U = inner ℝ V U := by
        rw [show inner ℝ U U = inner ℝ V (slabPart i U) from slabPartInner _ _ _,
          show slabPart i U = U from slabPartIdem _ _]
      _ = inner ℝ (slabPart j G) (T U) := energyAdjoint (hS _) (hT _)
      _ = _ := slabPartInner _ _ _
  apply normOfSqBound (norm_nonneg _) (by positivity)
  calc
    ‖U‖ ^ 2 = inner ℝ U U := (real_inner_self_eq_norm_sq _).symm
    _ = inner ℝ G (slabPart j (T U)) := hpair
    _ ≤ ‖G‖ * ‖slabPart j (T U)‖ := (Real.le_norm_self _).trans (norm_inner_le_norm _ _)
    _ ≤ ‖G‖ * (B * ‖U‖) := mul_le_mul_of_nonneg_left
      (by simpa only [show slabPart i U = U from slabPartIdem _ _] using hforward U) (norm_nonneg _)
    _ = _ := by ring


private theorem l2Square {μ : Measure (Point d × ℝ)} {f : Point d × ℝ → Vec (Fin d × Fin m)}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ z, ‖f z‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hf, eLpNorm'_eq_lintegral_enorm,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num [ENNReal.rpow_natCast]

private theorem slabSquare (i : ℤ) (G : LiftLp d m) :
    ∫⁻ z in liftSlab d i, ‖G z‖ₑ ^ 2 ∂cylinderMeasure d = ENNReal.ofReal (‖slabPart i G‖ ^ 2) := by
  rw [← l2Square (Lp.aestronglyMeasurable G).restrict, ENNReal.ofReal_pow (norm_nonneg _),
    Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), eLpNorm_congr_ae (slabPartAE i G),
    eLpNorm_indicator_eq_eLpNorm_restrict (slabMeasurable i)]

private theorem slabSumAE (s : Finset ℤ) (G : LiftLp d m) :
    (⇑(∑ i ∈ s, slabPart i G) : Point d × ℝ → Vec (Fin d × Fin m)) =ᵐ[cylinderMeasure d]
      (⋃ i ∈ s, liftSlab d i).indicator G := by
  classical
  filter_upwards [Lp.coeFn_fun_finsetSum s (fun i => slabPart i G),
    ae_all_iff.2 (fun i => slabPartAE i G)] with z hsum hpart
  rw [hsum]
  simp only [hpart]
  by_cases hz : z ∈ ⋃ i ∈ s, liftSlab d i
  · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hz
    rw [indicator_of_mem hz, Finset.sum_eq_single_of_mem i hi, indicator_of_mem hzi]
    intro j _ hji
    exact indicator_of_notMem (fun hzj => (Set.disjoint_left.mp (slabDisjoint d hji)) hzj hzi) _
  · rw [indicator_of_notMem hz, Finset.sum_eq_zero]
    exact fun j hj => indicator_of_notMem (fun hzj => hz (mem_iUnion₂.mpr ⟨j, hj, hzj⟩)) _

private def scaleRange (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)

private theorem slabSumTendsto (G : LiftLp d m) :
    Tendsto (fun N : ℕ => ∑ i ∈ scaleRange N, slabPart i G) atTop (𝓝 G) := by
  let U (N : ℕ) : LiftLp d m := ∑ i ∈ scaleRange N, slabPart i G
  have hp : ∀ᵐ z ∂cylinderMeasure d, ∃ i, z ∈ liftSlab d i := by
    filter_upwards [depthAE d] with z hz
    rw [← mem_iUnion, iUnionSlab]
    exact hz
  have hf : ∀ᵐ z ∂cylinderMeasure d, ∀ N, (U N - G : LiftLp d m) z =
      (⋃ i ∈ scaleRange N, liftSlab d i).indicator G z - G z := by
    rw [ae_all_iff]
    intro N
    filter_upwards [slabSumAE (scaleRange N) G, Lp.coeFn_sub (U N) G] with z hz he
    rw [he, Pi.sub_apply, hz]
  have hnorm (W : LiftLp d m) :
      ‖W‖ ^ 2 = ∫ z, ‖W z‖ ^ 2 ∂cylinderMeasure d := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def (𝕜 := ℝ) W W]
    simp only [real_inner_self_eq_norm_sq]
  have hint : Tendsto (fun N => ∫ z, ‖(U N - G : LiftLp d m) z‖ ^ 2 ∂cylinderMeasure d)
      atTop (𝓝 (∫ _ : Point d × ℝ, 0 ∂cylinderMeasure d)) := by
    apply tendsto_integral_of_dominated_convergence (fun z => ‖G z‖ ^ 2)
    · intro N
      exact ((Lp.aestronglyMeasurable (U N - G)).norm.aemeasurable.pow_const _).aestronglyMeasurable
    · exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable G)).mp (Lp.memLp G)
    · intro N
      filter_upwards [hf] with z hz
      rw [hz]
      by_cases hi : z ∈ ⋃ i ∈ scaleRange N, liftSlab d i <;> simp [hi]
    · filter_upwards [hf, hp] with z hz hzS
      obtain ⟨i, hi⟩ := hzS
      apply tendsto_const_nhds.congr'
      refine (eventually_ge_atTop i.natAbs).mono fun N hN => ?_
      have hm : i ∈ scaleRange N := Finset.mem_Icc.mpr (by omega)
      change 0 = ‖(U N - G : LiftLp d m) z‖ ^ 2
      rw [hz, indicator_of_mem (mem_iUnion₂.mpr ⟨i, hm, hi⟩), sub_self, norm_zero, zero_pow two_ne_zero]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs : Tendsto (fun N => ‖U N - G‖ ^ 2) atTop (𝓝 0) := by
    simpa only [hnorm, integral_zero] using hint
  have hs' : Tendsto (fun N => √(‖U N - G‖ ^ 2)) atTop (𝓝 (√0)) :=
    (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hs
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, U] using hs' 

private def slabWeight (β : ℝ) (i : ℤ) : ℝ := (2 : ℝ) ^ ((i : ℝ) * β / 2)

private theorem slabWeightPos (β : ℝ) (i : ℤ) : 0 < slabWeight β i := by
  unfold slabWeight
  positivity

private theorem slabWeightCompare {β t : ℝ} (hβ : -1 ≤ β) (hβ' : β ≤ 1) {i : ℤ}
    (ht : t ∈ Ico ((2 : ℝ) ^ i) (2 ^ (i + 1))) :
    slabWeight β i ^ 2 / 2 ≤ t ^ β ∧ t ^ β ≤ 2 * slabWeight β i ^ 2 := by
  let r := (2 : ℝ) ^ i
  have hr : 0 < r := by dsimp [r]; positivity
  let a := t / r
  have ha : 1 ≤ a := (le_div_iff₀ hr).2 (by simpa [r] using ht.1)
  have ha' : a ≤ 2 := (div_le_iff₀ hr).2 (by
    have hu := ht.2.le
    rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)] at hu
    simpa [r, mul_comm] using hu)
  have hs : a * r = t := div_mul_cancel₀ t hr.ne'
  have hb : r ^ β = slabWeight β i ^ 2 := by
    rw [slabWeight, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (↑i * β / 2 * (↑(2 : ℕ) : ℝ)) = ↑i * β by push_cast; ring,
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_intCast]
  have hl : (1 / 2 : ℝ) ≤ a ^ β := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le ha hβ)
    rw [Real.rpow_neg (by linarith : 0 ≤ a), Real.rpow_one, one_div]
    exact inv_anti₀ (by linarith) ha'
  have hu : a ^ β ≤ 2 := (Real.rpow_le_rpow_of_exponent_le ha hβ').trans (by simpa using ha')
  rw [← hs, Real.mul_rpow (by linarith : 0 ≤ a) hr.le, hb]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg (slabWeight β i)),
    mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (slabWeight β i))]


private def scaleEnergy (β : ℝ) (G : LiftLp d m) (i : ℤ) : ℝ :=
  slabWeight β i * ‖slabPart i G‖

private theorem scaleEnergyCompare {β : ℝ} (hβ : -1 ≤ β) (hβ' : β ≤ 1) (G : LiftLp d m) :
    let E := ∑' i : ℤ, ENNReal.ofReal (scaleEnergy β G i ^ 2)
    let L := eLpNorm G 2 (liftPowerMeasure d β) ^ 2
    E ≤ 2 * L ∧ L ≤ 2 * E := by
  let dens := fun z : Point d × ℝ => ENNReal.ofReal (z.2 ^ β)
  have hdens : Measurable dens := (measurable_snd.pow_const β).ennreal_ofReal
  have hg := (Lp.aestronglyMeasurable G).enorm.pow_const (2 : ℕ)
  have hac : liftPowerMeasure d β ≪ cylinderMeasure d := withDensity_absolutelyContinuous _ _
  have hw : eLpNorm G 2 (liftPowerMeasure d β) ^ 2 =
      ∑' i : ℤ, ∫⁻ z in liftSlab d i, dens z * ‖G z‖ₑ ^ 2 ∂cylinderMeasure d := by
    rw [l2Square ((Lp.aestronglyMeasurable G).mono_ac hac), liftPowerMeasure,
      lintegral_withDensity_eq_lintegral_mul₀ hdens.aemeasurable hg]
    exact (congrArg (fun μ : Measure (Point d × ℝ) => ∫⁻ z, dens z * ‖G z‖ₑ ^ 2 ∂μ)
      (cylinderSum d).symm).trans (lintegral_sum_measure _ _)
  have hloc (i : ℤ) :
      ENNReal.ofReal (scaleEnergy β G i ^ 2) ≤
        2 * ∫⁻ z in liftSlab d i, dens z * ‖G z‖ₑ ^ 2 ∂cylinderMeasure d ∧
      (∫⁻ z in liftSlab d i, dens z * ‖G z‖ₑ ^ 2 ∂cylinderMeasure d) ≤
        2 * ENNReal.ofReal (scaleEnergy β G i ^ 2) := by
    have he : ENNReal.ofReal (scaleEnergy β G i ^ 2) =
        ENNReal.ofReal (slabWeight β i ^ 2) *
          ∫⁻ z in liftSlab d i, ‖G z‖ₑ ^ 2 ∂cylinderMeasure d := by
      rw [slabSquare, scaleEnergy, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
    have hm : ∀ᵐ z ∂(cylinderMeasure d).restrict (liftSlab d i), z ∈ liftSlab d i :=
      ae_restrict_mem (slabMeasurable i)
    constructor
    · have hm' : AEMeasurable (fun z => dens z * ‖G z‖ₑ ^ 2)
          ((cylinderMeasure d).restrict (liftSlab d i)) := (hdens.aemeasurable.mul hg).restrict
      rw [he, ← lintegral_const_mul'' _ hg.restrict, ← lintegral_const_mul'' _ hm']
      apply lintegral_mono_ae
      filter_upwards [hm] with z hz
      have hb : slabWeight β i ^ 2 ≤ 2 * z.2 ^ β := by
        linarith [(slabWeightCompare hβ hβ' hz).1]
      have hb' := ENNReal.ofReal_le_ofReal hb
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at hb'
      rw [← mul_assoc]
      exact mul_le_mul' (by simpa [dens] using hb') le_rfl
    · rw [he, ← mul_assoc, ← lintegral_const_mul'' _ hg.restrict]
      apply lintegral_mono_ae
      filter_upwards [hm] with z hz
      have hb := ENNReal.ofReal_le_ofReal (slabWeightCompare hβ hβ' hz).2
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at hb
      exact mul_le_mul' (by simpa [dens] using hb) le_rfl
  dsimp only
  rw [hw, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  exact ⟨ENNReal.tsum_le_tsum fun i => (hloc i).1, ENNReal.tsum_le_tsum fun i => (hloc i).2⟩

private theorem scaleKernel (β : ℝ) (hβ₀ : -1 < β) (hβ₁ : β < 1) :
    ∃ k : ℤ → ℝ, (∀ i, 0 ≤ k i) ∧ Summable k ∧ 0 < ∑' i, k i ∧
      ∀ i j, slabWeight β i * Real.sqrt ((2 : ℝ) ^ (-(i - j).natAbs : ℤ)) ≤
        k (i - j) * slabWeight β j := by
  let δ := (|β| - 1) / 2
  let q := (2 : ℝ) ^ δ
  let k (i : ℤ) := q ^ i.natAbs
  have hδ : δ < 0 := by
    dsimp [δ]
    linarith [abs_lt.mpr ⟨hβ₀, hβ₁⟩]
  have hq : 0 < q := by dsimp [q]; positivity
  have hq' : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hδ
  have hk : Summable k := by
    rw [summable_int_iff_summable_nat_and_neg]
    have h := summable_geometric_of_lt_one hq.le hq'
    simpa [k] using And.intro h h
  refine ⟨k, fun i => pow_nonneg hq.le _, hk, ?_, fun i j => ?_⟩
  · have hp := hk.le_tsum 0 (fun i _ => pow_nonneg hq.le i.natAbs)
    simpa [k] using zero_lt_one.trans_le hp
  have hpow : ((i : ℝ) - j) * β ≤ ((i - j).natAbs : ℝ) * |β| := by
    have he : ((i - j).natAbs : ℝ) = |(i : ℝ) - j| := by
      rw [← Int.cast_sub]
      rcases le_total 0 (i - j) with h | h
      · rw [abs_of_nonneg (by exact_mod_cast h)]
        exact (Int.cast_natCast _).symm.trans (congrArg (fun z : ℤ => (z : ℝ)) (show (↑(i - j).natAbs : ℤ) = i - j by omega))
      · rw [abs_of_nonpos (by exact_mod_cast h)]
        exact (Int.cast_natCast _).symm.trans ((congrArg (fun z : ℤ => (z : ℝ)) (show (↑(i - j).natAbs : ℤ) = -(i - j) by omega)).trans (Int.cast_neg _))
    rw [he, ← abs_mul]
    exact le_abs_self _
  have htwo : (0 : ℝ) ≤ 2 := by norm_num
  have habs : (↑(-(↑(i - j).natAbs : ℤ)) : ℝ) = -(↑(i - j).natAbs : ℝ) := by simp only [Int.cast_neg, Int.cast_natCast]
  unfold k q slabWeight
  rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul htwo,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    ← Real.rpow_mul_natCast htwo, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), habs]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [δ]; linarith)

private theorem finiteSchur {k : ℤ → ℝ} (hk : Summable k) (hk₀ : ∀ i, 0 ≤ k i)
    (s t : Finset ℤ) (x y : ℤ → ℝ) {D : ℝ} (hy : ∀ i, 0 ≤ y i)
    (hb : ∀ i ∈ t, y i ≤ D * ∑ j ∈ s, k (i - j) * x j) :
    ∑ i ∈ t, y i ^ 2 ≤ (D * ∑' u, k u) ^ 2 * ∑ j ∈ s, x j ^ 2 := by
  let K := ∑' u, k u
  have hK : 0 ≤ K := tsum_nonneg hk₀
  have hrow (i : ℤ) : ∑ j ∈ s, k (i - j) ≤ K := by
    classical
    let f : ℤ → ℤ := fun j => i - j
    have hinj : Function.Injective f := fun a b h => by dsimp [f] at h; omega
    rw [← Finset.sum_image (fun a _ b _ h => hinj h)]
    exact hk.sum_le_tsum _ (fun j _ => hk₀ j)
  have hcol (j : ℤ) : ∑ i ∈ t, k (i - j) ≤ K := by
    classical
    let f : ℤ → ℤ := fun i => i - j
    have hinj : Function.Injective f := fun a b h => by dsimp [f] at h; omega
    rw [← Finset.sum_image (fun a _ b _ h => hinj h)]
    exact hk.sum_le_tsum _ (fun i _ => hk₀ i)
  have h (i) (hi : i ∈ t) :
      y i ^ 2 ≤ (D ^ 2 * K) * ∑ j ∈ s, (k (i - j) * x j ^ 2) := by
    have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
      (fun j _ => hk₀ (i - j)) (fun j _ => mul_nonneg (hk₀ (i - j)) (sq_nonneg (x j)))
      (fun j _ => show (k (i - j) * x j) ^ 2 ≤ k (i - j) * (k (i - j) * x j ^ 2) by ring_nf; exact le_rfl)
    calc
      y i ^ 2 ≤ (D * ∑ j ∈ s, k (i - j) * x j) ^ 2 :=
        pow_le_pow_left₀ (hy i) (hb i hi) _
      _ ≤ D ^ 2 * ((∑ j ∈ s, k (i - j)) * ∑ j ∈ s, k (i - j) * x j ^ 2) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left hc (sq_nonneg _)
      _ ≤ _ := by
        rw [mul_assoc]
        gcongr
        · exact Finset.sum_nonneg fun j _ => mul_nonneg (hk₀ _) (sq_nonneg _)
        · exact hrow i
  calc
    _ ≤ ∑ i ∈ t, (D ^ 2 * K) * ∑ j ∈ s, k (i - j) * x j ^ 2 := Finset.sum_le_sum h
    _ = (D ^ 2 * K) * ∑ j ∈ s, (∑ i ∈ t, k (i - j)) * x j ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _ ≤ (D ^ 2 * K) * ∑ j ∈ s, K * x j ^ 2 := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)) (by positivity)
    _ = _ := by rw [← Finset.mul_sum]; dsimp [K]; ring


private theorem responseBlocks (block : LiftEnergyBlock.Stmt) (solve : LiftEnergySolve.Stmt)
    {d m : ℕ} (hd : 2 ≤ d) {ℓ M : ℝ} (hℓ : 0 < ℓ) (hM : 0 ≤ M) :
    ∃ D > 0, ∀ A : Coeff d m, Elliptic ℓ A → SmoothCoefficients A →
      CoefficientBound (2 * d + 6) M A →
      ∀ (bc : BoundaryCondition) (n : Point d), ‖n‖ = 1 →
      ∃ S : LiftLp d m →+ LiftLp d m,
        (∀ G, LiftEnergyEq bc A n G (S G) ∧ ‖S G‖ ≤ ℓ⁻¹ * ‖G‖) ∧
        ∀ i j G, ‖slabPart i (S (slabPart j G))‖ ≤
          D * Real.sqrt ((2 : ℝ) ^ (-(↑(i - j).natAbs : ℤ))) * ‖slabPart j G‖ := by
  obtain ⟨C, hC, hblock⟩ := block d hd m ℓ M hℓ hM
  let D := max C (4 * ℓ⁻¹)
  have hD : 0 < D := hC.trans_le (le_max_left _ _)
  refine ⟨D, hD, fun A he ha hA bc n hn => ?_⟩
  obtain ⟨S, hS⟩ := energyResponse solve bc ha he n
  obtain ⟨hAe, hAs, hAb⟩ := CellAdjointCoefficients.proof d m ℓ A
  obtain ⟨T, hT⟩ := energyResponse solve bc (hAs ha) (hAe he) n
  refine ⟨S, hS, fun i j G => ?_⟩
  let Q := Real.sqrt ((2 : ℝ) ^ (-(↑(i - j).natAbs : ℤ)))
  have hQ : 0 ≤ Q := Real.sqrt_nonneg _
  by_cases hlo : i + 3 < j
  · have hcast : -(↑(i - j).natAbs : ℤ) = i - j := by omega
    have hp := hblock A he ha hA bc n hn i j hlo _ _ (hS _).1 (slabPartSupport j G)
    rw [← normSlabPart] at hp
    rw [← hcast] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hQ)
      (norm_nonneg _))
  by_cases hhi : j + 3 < i
  · have hcast : -(↑(i - j).natAbs : ℤ) = j - i := by omega
    have hf (H : LiftLp d m) : ‖slabPart j (T (slabPart i H))‖ ≤ C * Q * ‖H‖ := by
      have hp := hblock (adjoint A) (hAe he) (hAs ha) (hAb _ _ hA) bc n hn j i hhi _ _
        (hT _).1 (slabPartSupport i H)
      rw [← normSlabPart, ← hcast] at hp
      exact hp.trans (mul_le_mul_of_nonneg_left (normSlabPartLe _ _) (mul_nonneg hC.le hQ))
    have hp := reverseBlock S T (fun H => (hS H).1) (fun H => (hT H).1) i j
      (mul_nonneg hC.le hQ) hf (slabPart j G)
    rw [slabPartIdem] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hQ)
      (norm_nonneg _))
  have hp : (1 / 4 : ℝ) ≤ Q := by
    have hz : (2 : ℝ) ^ (-4 : ℤ) ≤ (2 : ℝ) ^ (-(↑(i - j).natAbs : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    calc
      (1 / 4 : ℝ) = √((2 : ℝ) ^ (-4 : ℤ)) := by
        symm
        apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
        norm_num
      _ ≤ Q := Real.sqrt_le_sqrt hz
  have hDq : ℓ⁻¹ ≤ D * Q := by
    have hD₀ : 4 * ℓ⁻¹ ≤ D := le_max_right _ _
    nlinarith [mul_nonneg hD.le (sub_nonneg.mpr hp)]
  exact (normSlabPartLe _ _).trans ((hS _).2.trans
    (mul_le_mul_of_nonneg_right hDq (norm_nonneg _)))

private theorem scaleEnergyBound (G : LiftLp d m) (S : LiftLp d m →+ LiftLp d m)
    {β D K : ℝ} {k : ℤ → ℝ} (hD : 0 < D) (hk : Summable k) (hk₀ : ∀ i, 0 ≤ k i)
    (hK : K = ∑' i, k i) (hS : Continuous S)
    (hkernel : ∀ i j, slabWeight β i * Real.sqrt ((2 : ℝ) ^ (-(↑(i - j).natAbs : ℤ))) ≤
      k (i - j) * slabWeight β j)
    (hblock : ∀ i j G, ‖slabPart i (S (slabPart j G))‖ ≤
      D * Real.sqrt ((2 : ℝ) ^ (-(↑(i - j).natAbs : ℤ))) * ‖slabPart j G‖) :
    ∑' i, ENNReal.ofReal (scaleEnergy β (S G) i ^ 2) ≤
      ENNReal.ofReal ((D * K) ^ 2) * ∑' j, ENNReal.ofReal (scaleEnergy β G j ^ 2) := by
  let B := ENNReal.ofReal ((D * K) ^ 2) * ∑' j, ENNReal.ofReal (scaleEnergy β G j ^ 2)
  have hp (i : ℤ) : Continuous (slabProjection (d := d) (m := m) i) :=
    AddMonoidHomClass.continuous_of_bound _ 1 (fun H => by
      change ‖slabPart i H‖ ≤ 1 * ‖H‖
      simpa only [one_mul] using normSlabPartLe i H)
  have hN := hS.tendsto G |>.comp (slabSumTendsto G)
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun t => ?_
  have hlim : Tendsto (fun N => ∑ i ∈ t, ENNReal.ofReal
      (scaleEnergy β (S (∑ j ∈ scaleRange N, slabPart j G)) i ^ 2)) atTop
      (𝓝 (∑ i ∈ t, ENNReal.ofReal (scaleEnergy β (S G) i ^ 2))) := by
    apply tendsto_finsetSum
    intro i _
    apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    have hi := (hp i).continuousAt.tendsto.comp hN
    exact (tendsto_const_nhds.mul hi.norm).pow 2
  apply le_of_tendsto' hlim
  intro N
  let s := scaleRange N
  let V := S (∑ j ∈ s, slabPart j G)
  have hSchur := finiteSchur hk hk₀ s t (scaleEnergy β G) (scaleEnergy β V)
    (fun i => mul_nonneg (slabWeightPos β i).le (norm_nonneg _)) (D := D) ?_
  · rw [← hK] at hSchur
    change ∑ i ∈ t, ENNReal.ofReal (scaleEnergy β V i ^ 2) ≤ B
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    apply (ENNReal.ofReal_le_ofReal hSchur).trans
    rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    exact mul_le_mul' le_rfl (ENNReal.sum_le_tsum s)
  · intro i _
    have hs : slabPart i V = ∑ j ∈ s, slabPart i (S (slabPart j G)) :=
      map_sum ((slabProjection i).comp S) _ _
    calc
      scaleEnergy β V i ≤ slabWeight β i * ∑ j ∈ s, ‖slabPart i (S (slabPart j G))‖ := by
        unfold scaleEnergy
        rw [hs]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (slabWeightPos β i).le
      _ ≤ D * ∑ j ∈ s, k (i - j) * scaleEnergy β G j := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have hb := mul_le_mul_of_nonneg_left (hblock i j G) (slabWeightPos β i).le
        have hw := mul_le_mul_of_nonneg_right (hkernel i j) (show 0 ≤ D * ‖slabPart j G‖ by positivity)
        calc
          _ ≤ slabWeight β i * (D * √((2 : ℝ) ^ (-(↑(i - j).natAbs : ℤ))) * ‖slabPart j G‖) := hb
          _ = (slabWeight β i * √((2 : ℝ) ^ (-(↑(i - j).natAbs : ℤ)))) * (D * ‖slabPart j G‖) := by ring
          _ ≤ (k (i - j) * slabWeight β j) * (D * ‖slabPart j G‖) := hw
          _ = _ := by unfold scaleEnergy; ring


/-- PROOF §7.4. Adjoint blocks and a dyadic sum give the weight bound
used in SZ17 L937–939 and L1623–1625. -/
public theorem LiftEnergyPower.of_block (solve : LiftEnergySolve.Stmt)
    (block : LiftEnergyBlock.Stmt) : LiftEnergyPower.Stmt := by
  intro d β hd hβ₀ hβ₁ m ℓ M hℓ hM
  obtain ⟨D, hD, hb⟩ := responseBlocks block solve hd hℓ hM
  obtain ⟨k, hk₀, hk, hK, hkernel⟩ := scaleKernel β hβ₀ hβ₁
  let K := ∑' i, k i
  let C := 2 * (D * K)
  have hC : 0 < C := by change 0 < 2 * (D * K); positivity
  refine ⟨C, hC, fun A he ha hAM bc n hn G W hW hG => ?_⟩
  obtain ⟨S, hS, hblocks⟩ := hb A he ha hAM bc n hn
  obtain ⟨V, _, _, huniq⟩ := solve d m bc A ℓ ha he n G
  have hWV : W = S G := (huniq W hW).trans (huniq (S G) (hS G).1).symm
  let μ := liftPowerMeasure d β
  let L (H : LiftLp d m) := eLpNorm H 2 μ
  let E (H : LiftLp d m) := ∑' i, ENNReal.ofReal (scaleEnergy β H i ^ 2)
  have hsum : E W ≤ ENNReal.ofReal ((D * K) ^ 2) * E G := by
    rw [hWV]
    exact scaleEnergyBound G S hD hk hk₀ rfl
      (AddMonoidHomClass.continuous_of_bound S ℓ⁻¹ (fun H => (hS H).2)) hkernel hblocks
  have hWc : L W ^ 2 ≤ 2 * E W := (scaleEnergyCompare hβ₀.le hβ₁.le W).2
  have hGc : E G ≤ 2 * L G ^ 2 := (scaleEnergyCompare hβ₀.le hβ₁.le G).1
  have hs : L W ^ 2 ≤ (ENNReal.ofReal C * L G) ^ 2 := by
    calc
      L W ^ 2 ≤ 2 * E W := hWc
      _ ≤ 2 * (ENNReal.ofReal ((D * K) ^ 2) * (2 * L G ^ 2)) :=
        mul_le_mul' le_rfl (hsum.trans (mul_le_mul' le_rfl hGc))
      _ = _ := by
        rw [show (ENNReal.ofReal C * L G) ^ 2 = ENNReal.ofReal C ^ 2 * L G ^ 2 from mul_pow ..,
          ← ENNReal.ofReal_pow hC.le]
        have hcoef : ENNReal.ofReal (C ^ 2) =
            2 * ENNReal.ofReal ((D * K) ^ 2) * 2 := by
          have h := ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)
            (q := (D * K) ^ 2 * 2)
          rw [ENNReal.ofReal_mul (sq_nonneg _)] at h
          norm_num at h
          rw [mul_assoc, ← h, show C ^ 2 = 2 * ((D * K) ^ 2 * 2) by dsimp [C]; ring]
          simp [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num)]
        rw [hcoef]
        ac_rfl
  have hnW : L W ≤ ENNReal.ofReal C * L G := by
    simp only [← ENNReal.rpow_natCast] at hs
    exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).1 (by norm_num at hs ⊢; exact hs)
  have hfin : ENNReal.ofReal C * L G ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG.eLpNorm_ne_top
  have hWmem : MemLp W 2 μ := hnW.trans_lt hfin.lt_top
  have hnorm := ENNReal.toReal_mono hfin hnW
  refine ⟨by simpa only [exponent, ENNReal.ofReal_ofNat] using hWmem, ?_⟩
  simpa only [L, μ, normLp, exponent, ENNReal.ofReal_ofNat, lpNorm, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hC.le] using hnorm

/-- SZ17 L925–941 and L1605–1627. Transfer the matched-flux power bound to a
smooth solution with homogeneous Dirichlet trace or natural boundary data. -/
public theorem LiftPowerEstimate.of_power (strong : LiftEnergyStrong.Stmt)
    (membership : LiftEnergyMembership.Stmt) (power : LiftEnergyPower.Stmt) :
    LiftPowerEstimate.Stmt := powerEstimate strong membership power


private theorem smoothSourceResponse
    (phase : LiftEnergyPhase.Stmt) (normal : LiftEnergyNormal.Stmt)
    (smooth : LiftEnergySmooth.Stmt) (strong : LiftEnergyStrong.Stmt)
    (hd : 2 ≤ d) {A : Coeff d m} {ℓ M : ℝ} (hℓ : 0 < ℓ) (hM : 0 ≤ M)
    (he : Elliptic ℓ A) (ha : SmoothCoefficients A) (hAM : CoefficientBound (2*d+6) M A)
    (bc : BoundaryCondition) (n : Point d) (hn : ‖n‖ = 1)
    (G : Fin d → LiftFunction d m) (hG : LiftFluxData G)
    (hG₂ : MemLp (liftStack G) 2 (cylinderMeasure d)) (W : LiftLp d m)
    (hw : LiftEnergyEq bc A n (hG₂.toLp _) W) (j : ℤ)
    (hs : ∀ i θ t, t ∉ Ioo ((2 : ℝ)^j) (2^(j+1)) → G i (θ,t) = 0) :
    ∃ F : Fin d → LiftFunction d m, LiftFluxData F ∧
      ∃ hF₂ : MemLp (liftStack F) 2 (cylinderMeasure d),
        hF₂.toLp (liftStack F) = W ∧
        let Q : Fin d → LiftFunction d m := fun i z => vec fun α => liftAct A n (liftStack F) z (i,α)
        (∀ θ t, 0 < t → t < (2 : ℝ)^j → (∑ i, liftDeriv n i (Q i) (θ,t)) = 0) ∧
        (bc = .conormal → ∀ θ, (∑ i, n i • Q i (θ,0)) = 0) := by
  have hA₀ : CoefficientBound 0 M A := fun k hk => hAM k (by omega)
  obtain ⟨C, hC, hphase⟩ := phase d 0 hd m ℓ M hℓ hM
  obtain ⟨J, hJ, hstep, hbound⟩ := hphase A he ha hA₀ bc n G hG hG₂ W hw
  obtain ⟨D, _, hnrm⟩ := normal d 0 hd m ℓ M C hℓ hM hC.le
  obtain ⟨K, hK, hKstep, _⟩ := hnrm A he ha hA₀ bc n hn G hG hG₂ W hw J hJ hstep hbound
  obtain ⟨F, hF, hKF⟩ := smooth d m K hKstep
  let hF₂ := stackMemLp hF
  have hFW : hF₂.toLp (liftStack F) = W := by
    apply Lp.ext
    have h := hKF []
    rw [hK] at h
    exact hF₂.coeFn_toLp.trans h
  let Q : Fin d → LiftFunction d m := fun i z => vec fun α => liftAct A n (liftStack F) z (i,α)
  have hspace : hF₂.toLp (liftStack F) ∈ liftEnergySpace bc n := by rw [hFW]; exact hw.1
  have hmatched := (strong d m bc A n ha hn G F hG hF hG₂ hF₂ hspace).1 (by rw [hFW]; exact hw)
  change (∀ θ t, 0 < t → (∑ i, liftDeriv n i (fun z => vec fun α =>
    liftAct A n (liftStack F) z (i,α) - G i z α) (θ,t)) = 0) ∧
      (bc = .conormal → ∀ θ, (∑ i, n i • (vec fun α =>
        liftAct A n (liftStack F) (θ,0) (i,α) - G i (θ,0) α)) = 0) at hmatched
  refine ⟨F, hF, hF₂, hFW, ?_, ?_⟩
  · intro θ t ht hlt
    have hloc i : (fun z => vec fun α =>
        liftAct A n (liftStack F) z (i,α) - G i z α) =ᶠ[𝓝 (θ,t)] Q i := by
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hlt] with z hz
      have hg : G i z = 0 := hs i z.1 z.2 (fun h => (not_lt_of_ge h.1.le) hz)
      simp [hg, Q, vec]
    have h := hmatched.1 θ t ht
    unfold liftDeriv at h ⊢
    have hd (i : Fin d) := (hloc i).fderiv_eq (𝕜 := ℝ)
    simpa only [hd] using h
  · intro hb θ
    have hg i : G i (θ,0) = 0 := hs i θ 0 (fun h => (not_lt_of_ge (zpow_pos (by norm_num : (0:ℝ)<2) j).le) h.1)
    have h := hmatched.2 hb θ
    simpa [hg, Q, vec] using h

/-- SZ16 L1356–1386 and PROOF §7.4. The lower separated slab bound. -/
public theorem LiftEnergyBlock.of_inputs (solve : LiftEnergySolve.Stmt)
    (phase : LiftEnergyPhase.Stmt) (normal : LiftEnergyNormal.Stmt)
    (smooth : LiftEnergySmooth.Stmt) (strong : LiftEnergyStrong.Stmt)
    (lip : LipPatchLipschitz.Stmt) : LiftEnergyBlock.Stmt := by
  intro d hd m ℓ M hℓ hM
  obtain ⟨Ω, _⟩ := UnitBallDomain.proof d hd
  obtain ⟨B, hB, hb⟩ := smoothSlabBound (m := m) lip hd Ω hℓ hM
  refine ⟨B * ℓ⁻¹, by positivity, ?_⟩
  intro A he ha hAM bc n hn i j hij G W hw hs
  obtain ⟨S, hS⟩ := energyResponse solve bc ha he n
  obtain ⟨W₀, _, _, hu⟩ := solve d m bc A ℓ ha he n G
  have hwS : W = S G := (hu W hw).trans (hu _ (hS G).1).symm
  obtain ⟨g, hg, hsup, hm, hlim⟩ := smoothSlabApprox j G hs
  let V k := S ((hm k).toLp (liftStack (g k)))
  have hV : Tendsto V atTop (𝓝 W) := by
    rw [hwS]
    exact (AddMonoidHomClass.continuous_of_bound S ℓ⁻¹ (fun H => (hS H).2)).tendsto G |>.comp hlim
  have hnorm k : liftSlabNorm i (V k) ≤ B * Real.sqrt ((2 : ℝ)^(i-j)) * ‖V k‖ := by
    obtain ⟨F, hF, hF₂, hFW, hdiv, hN⟩ := smoothSourceResponse phase normal smooth strong hd hℓ hM he ha hAM bc n hn
      (g k) (hg k) (hm k) (V k) (hS _).1 j (hsup k)
    rw [← hFW]
    exact hb A he ha hAM bc n hn i j hij F hF hF₂ (by rw [hFW]; exact (hS _).1.1) hdiv hN
  have hproj : Continuous (slabProjection (d := d) (m := m) i) :=
    AddMonoidHomClass.continuous_of_bound _ 1 (fun H => by
      change ‖slabPart i H‖ ≤ 1 * ‖H‖
      simpa only [one_mul] using normSlabPartLe i H)
  have hslab : liftSlabNorm i W ≤ B * Real.sqrt ((2 : ℝ)^(i-j)) * ‖W‖ := by
    rw [← normSlabPart]
    exact le_of_tendsto_of_tendsto' ((hproj.tendsto W).comp hV).norm
      (tendsto_const_nhds.mul hV.norm) (fun k => by
        change ‖slabPart i (V k)‖ ≤ _
        rw [normSlabPart]
        exact hnorm k)
  calc
    liftSlabNorm i W ≤ B * Real.sqrt ((2 : ℝ)^(i-j)) * ‖W‖ := hslab
    _ ≤ B * Real.sqrt ((2 : ℝ)^(i-j)) * (ℓ⁻¹ * ‖G‖) :=
      mul_le_mul_of_nonneg_left (by rw [hwS]; exact (hS G).2) (by positivity)
    _ = _ := by ring

public theorem LiftEnergyPower.of_inputs (solve : LiftEnergySolve.Stmt)
    (phase : LiftEnergyPhase.Stmt) (normal : LiftEnergyNormal.Stmt)
    (smooth : LiftEnergySmooth.Stmt) (strong : LiftEnergyStrong.Stmt)
    (lip : LipPatchLipschitz.Stmt) : LiftEnergyPower.Stmt :=
  LiftEnergyPower.of_block solve (LiftEnergyBlock.of_inputs solve phase normal smooth strong lip)

public theorem LiftPowerEstimate.of_inputs (solve : LiftEnergySolve.Stmt)
    (phase : LiftEnergyPhase.Stmt) (normal : LiftEnergyNormal.Stmt)
    (smooth : LiftEnergySmooth.Stmt) (strong : LiftEnergyStrong.Stmt)
    (lip : LipPatchLipschitz.Stmt) (membership : LiftEnergyMembership.Stmt) :
    LiftPowerEstimate.Stmt :=
  LiftPowerEstimate.of_power strong membership (LiftEnergyPower.of_inputs solve phase normal smooth strong lip)

end BoundaryLayers
