/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Bdry.Expansion
public import BoundaryLayers.Statements.Bdry.Potential
public import BoundaryLayers.Statements.Found.Poincare
public import BoundaryLayers.Statements.Found.Trace
import BoundaryLayers.Proofs.Bdry.FluxTestBoundsForBothBoundaryConditions.Calculus
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! PROOF §5.2. Whole-space testing of the zero-extended total flux.
The potential construction follows the gradient-potential mechanism of KLS L519–529.
The flux sign is SZ16 L3510–3524. -/

open MeasureTheory Set Filter
open scoped ContDiff

noncomputable section

namespace BoundaryLayers

open FluxTest

variable {d m : ℕ}

private theorem testCompact {Ω : Domain d} {B : FluxField d m}
    {S : Fin d → Fin d → Field d m}
    (hS : ∀ l i, AEStronglyMeasurable (S l i) volume ∧ S l i = -S i l)
    (hweak : ∀ i (w : Field d m), ContDiff ℝ ∞ w → HasCompactSupport w →
      Integrable (fun x => inner ℝ (fluxRow B i x) (w x)) (bulk Ω) ∧
      Integrable (fun x => ∑ l, inner ℝ (S l i x) (derivCoord l w x)) ∧
      (∫ x, inner ℝ (fluxRow B i x) (w x) ∂bulk Ω) =
        -(∫ x, ∑ l, inner ℝ (S l i x) (derivCoord l w x)))
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ l i x, ‖S l i x‖ ≤ M)
    {a : Point d → ℝ} (ha : ContDiff ℝ ∞ a) (ha₂ : MemLp (fderiv ℝ a) 2 volume)
    {w : Field d m} (hw : EnergyTest .conormal univ w)
    (hw₂ : MemLp (gradVec w) 2 volume) :
    |∫ x, a x * inner ℝ (B x) (gradVec w x) ∂bulk Ω| ≤
      ((d : ℝ) ^ 2 * M) * normLp 2 volume (fderiv ℝ a) * normLp 2 volume (gradVec w) := by
  let q (i : Fin d) : Field d m := fun x => a x • derivCoord i w x
  have hdw (i : Fin d) : ContDiff ℝ ∞ (derivCoord i w) :=
    contDiffOn_univ.mp (smoothCoord isOpen_univ hw.1.contDiffOn i)
  have hda (i : Fin d) : ContDiff ℝ ∞ (derivCoord i a) :=
    contDiffOn_univ.mp (smoothCoord isOpen_univ ha.contDiffOn i)
  have hq (i : Fin d) : ContDiff ℝ ∞ (q i) ∧ HasCompactSupport (q i) := by
    refine ⟨ha.smul (hdw i), ?_⟩
    apply hw.2.1.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra h
    exact hx (by simp [q, derivCoord, fderiv_of_notMem_tsupport ℝ h])
  have htest (i : Fin d) := hweak i (q i) (hq i).1 (hq i).2
  let p : Point d → ℝ := fun x =>
    ∑ i, ∑ l, derivCoord l a x * inner ℝ (S l i x) (derivCoord i w x)
  have hleft (x : Point d) : (∑ i, inner ℝ (fluxRow B i x) (q i x)) =
      a x * inner ℝ (B x) (gradVec w x) := by
    simp only [q, real_inner_smul_right, innerRows, rowGrad, Finset.mul_sum]
  have hright (x : Point d) : (∑ i, ∑ l, inner ℝ (S l i x) (derivCoord l (q i) x)) =
      p x := by
    have hder (i l : Fin d) : derivCoord l (q i) x =
        derivCoord l a x • derivCoord i w x + a x • derivCoord l (derivCoord i w) x := by
      change fderiv ℝ (fun y => a y • derivCoord i w y) x (basis l) = _
      rw [fderiv_fun_smul (ha.differentiable (by simp) x) ((hdw i).differentiable (by simp) x)]
      simp [derivCoord, add_comm]
    have hcancel := skewCancel (fun l i => S l i x)
      (fun l i => derivCoord l (derivCoord i w) x)
      (fun l i => congrFun (hS l i).2 x)
      (fun l i => mixedCoord isOpen_univ hw.1.contDiffOn (mem_univ x) l i)
    simp only [hder, inner_add_right, real_inner_smul_right, Finset.sum_add_distrib]
    simp_rw [← Finset.mul_sum]
    rw [hcancel, mul_zero, add_zero]
  have heq : (∫ x, a x * inner ℝ (B x) (gradVec w x) ∂bulk Ω) = -(∫ x, p x) := by
    simp_rw [← hleft, ← hright]
    rw [integral_finsetSum _ (fun i _ => (htest i).1),
      integral_finsetSum _ (fun i _ => (htest i).2.1), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => (htest i).2.2
  rw [heq, abs_neg]
  have hp : AEStronglyMeasurable p volume := by
    have hp' (i : Fin d) (l : Fin d) : AEStronglyMeasurable
        (fun x => derivCoord l a x * inner ℝ (S l i x) (derivCoord i w x)) volume :=
      (hda l).continuous.aestronglyMeasurable.mul
        ((hS l i).1.inner (hdw i).continuous.aestronglyMeasurable)
    have hpEq : p = ∑ i, ∑ l, fun x =>
        derivCoord l a x * inner ℝ (S l i x) (derivCoord i w x) := by
      funext x
      simp only [p, Finset.sum_apply]
    rw [hpEq]
    exact Finset.aestronglyMeasurable_sum Finset.univ
      (fun i _ => Finset.aestronglyMeasurable_sum Finset.univ (fun l _ => hp' i l))
  refine (integralBound ha₂ hw₂ hp (by positivity) (.of_forall fun x => ?_)).2
  calc
    ‖p x‖ ≤ ∑ i, ∑ l, ‖derivCoord l a x * inner ℝ (S l i x) (derivCoord i w x)‖ := by
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ _i : Fin d, ∑ _l : Fin d, M * (‖fderiv ℝ a x‖ * ‖gradVec w x‖) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => ?_
      rw [norm_mul]
      have hg : ‖derivCoord i w x‖ ≤ ‖gradVec w x‖ := by
        rw [← rowGrad]
        exact normRow _ _ _
      calc
        ‖derivCoord l a x‖ * ‖inner ℝ (S l i x) (derivCoord i w x)‖ ≤
            ‖fderiv ℝ a x‖ * (M * ‖gradVec w x‖) :=
          mul_le_mul (normCoord _ _ _) ((norm_inner_le_norm _ _).trans
            (mul_le_mul (hbound l i x) hg (norm_nonneg _) hM))
            (norm_nonneg _) (norm_nonneg _)
        _ = _ := by ring
    _ = _ := by simp; ring

private theorem meanExtension (hmean : ConvexMeanPoincare.Stmt)
    (hext : SmoothH1Extend.Stmt) (Ω : Domain d) (hd : 2 ≤ d) (ho : IsOpen Ω.interior) :
    ∃ E > 0, ∀ v : Field d m, SmoothNear (closure Ω.interior) v →
      ∃ (V : Field d m) (W : FluxField d m),
        HasWeakGradientOn univ V W ∧ W =ᵐ[bulk Ω] gradVec v ∧
        normLp 2 volume W ≤ E * normLp 2 (bulk Ω) (gradVec v) := by
  obtain ⟨P, hP, hp⟩ := hmean hd
  obtain ⟨E, hE, he⟩ := hext Ω hd
  let L := Metric.diam Ω.interior + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hdist (x : Point d) (hx : x ∈ Ω.interior) (y : Point d) (hy : y ∈ Ω.interior) :
      dist x y ≤ L := (Metric.dist_le_diam_of_mem Ω.bounded hx hy).trans (by dsimp [L]; linarith)
  refine ⟨E * (P * L + 1), by positivity, fun v hv => ?_⟩
  let v₀ : Field d m := fun x => v x - volumeMean Ω.interior v
  have hv₀ : SmoothNear (closure Ω.interior) v₀ := by
    obtain ⟨T, hT, hΩT, hvT⟩ := hv
    exact ⟨T, hT, hΩT, hvT.sub contDiffOn_const⟩
  have hg : gradVec v₀ = gradVec v := by
    have h (x : Point d) : fderiv ℝ v₀ x = fderiv ℝ v x := by
      change fderiv ℝ (v - fun _ => volumeMean Ω.interior v) x = _
      exact fderiv_sub_const _
    ext x i
    change fderiv ℝ v₀ x (basis i.1) i.2 = fderiv ℝ v x (basis i.1) i.2
    rw [h]
  obtain ⟨_, _, hPoincare⟩ := hp Ω.interior L ho Ω.nonempty Ω.convex hL hdist v hv
  obtain ⟨_, _, V, W, hVW, _, hW, hnorm⟩ := he v₀ hv₀
  rw [hg] at hW hnorm
  refine ⟨V, W, hVW, hW, ?_⟩
  have hV : 0 ≤ normLp 2 volume V := lpNorm_nonneg
  calc
    normLp 2 volume W ≤ normLp 2 volume V + normLp 2 volume W := by linarith
    _ ≤ E * (normLp 2 (bulk Ω) v₀ + normLp 2 (bulk Ω) (gradVec v)) := hnorm
    _ ≤ E * (P * L * normLp 2 (bulk Ω) (gradVec v) +
        normLp 2 (bulk Ω) (gradVec v)) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hPoincare.2 _) hE.le
    _ = _ := by ring

/-- The Neumann flux estimate of PROOF §5.2. The weak skew identity applies
on the whole space because the total flux has zero outward normal component. -/
public theorem BdryNeumannFluxTest.of_inputs (hmean : ConvexMeanPoincare.Stmt)
    (hext : SmoothH1Extend.Stmt) (happrox : BdryWholeH1Approx.Stmt)
    (hskew : BdrySkewIdentity.Stmt) (hpotential : BdryPotentialBound.Stmt) :
    BdryNeumannFluxTest.Stmt := by
  intro d m Ω A ell χ H Φ hd hell hA hχ hΦ
  have hclass : InDomainClass Ω Ω.interior Ω.normal :=
    Or.inl ⟨1, le_rfl, 0, by simp [dilatedDomain], by simp; exact fun _ _ => rfl⟩
  have ho := (DomainClassBasic.proof Ω Ω.interior Ω.normal hd hclass).1
  obtain ⟨E, hE, he⟩ := meanExtension (m := m) hmean hext Ω hd ho
  obtain ⟨P, hP, hp⟩ := hpotential Ω A ell χ H Φ hd hell hA hχ hΦ
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  refine ⟨(d : ℝ) ^ 2 * P * E, by positivity, ?_⟩
  intro ε U hε hε₁ hU k β a v ha ha₂ hv
  let B := bdryFluxDefect A H U ε k β
  let M := P * ε * (bdryLog ε) ^ 2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  obtain ⟨hu, hPDE, hnormal, _⟩ := hU k β
  have hB : SmoothNear (closure Ω.interior) B := by
    obtain ⟨T, hT, hΩT, huT⟩ := hu
    exact ⟨T, hT, hΩT, defectOn A H (U k β) ε k β hA hT huT⟩
  have hBn : EqOn (normalFlux Ω.normal B) 0 (boundary Ω) := by
    intro x hx
    have h := hnormal x hx
    have hr (i : Fin d) : fluxRow B i x =
        flux (oscillating A ε) (U k β) i x - fluxRow (affineFlux H k β) i x := by
      ext α
      rfl
    simp only [normalFlux, hr, smul_sub, Finset.sum_sub_distrib, Pi.zero_apply]
    change conormal (oscillating A ε) (Ω.normal x) (U k β) x -
      normalFlux Ω.normal (affineFlux H k β) x = 0
    exact sub_eq_zero.mpr h
  obtain ⟨_, hS, hweak⟩ := hskew Ω hd B hB (defectDiv hA hu hPDE) hBn
  obtain ⟨V, W, hVW, hW, hWnorm⟩ := he v hv
  have hW₂ : MemLp W 2 volume := by simpa using hVW.2.1
  have hv₂ : MemLp (gradVec v) 2 (bulk Ω) :=
    (hW₂.mono_measure Measure.restrict_le_self).ae_eq hW
  let F : FluxField d m := fun x => a x • B x
  have hF₂ : MemLp F 2 (bulk Ω) := by
    obtain ⟨T, hT, hΩT, hBT⟩ := hB
    exact bulkMemLp (ha.continuous.continuousOn.smul (hBT.continuousOn.mono hΩT))
  have pairBound (G : FluxField d m) (hG : MemLp G 2 (bulk Ω)) :
      Integrable (fun x => inner ℝ (F x) (G x)) (bulk Ω) ∧
      |∫ x, inner ℝ (F x) (G x) ∂bulk Ω| ≤
        normLp 2 (bulk Ω) F * normLp 2 (bulk Ω) G := by
    simpa only [one_mul] using integralBound hF₂ hG
      (hF₂.aestronglyMeasurable.inner hG.aestronglyMeasurable) (M := 1) zero_le_one
      (.of_forall fun x => by simpa only [one_mul] using norm_inner_le_norm (F x) (G x))
  simp only [← real_inner_smul_left]
  refine ⟨(pairBound _ hv₂).1, ?_⟩
  let K := (d : ℝ) ^ 2 * M * normLp 2 volume (fderiv ℝ a)
  have hK : 0 ≤ K := mul_nonneg (by positivity) lpNorm_nonneg
  have hl : |∫ x, inner ℝ (F x) (gradVec v x) ∂bulk Ω| ≤ K * normLp 2 volume W := by
    apply le_of_forall_pos_le_add
    intro η hη
    let J := normLp 2 (bulk Ω) F
    have hJ : 0 ≤ J := lpNorm_nonneg
    let δ := η / (1 + J + K)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨w, hw, _, hw₂, herr⟩ := happrox V W hVW δ hδ
    have hdif : normLp 2 volume (gradVec w - W) ≤ δ :=
      le_of_lt (lt_of_le_of_lt (le_add_of_nonneg_left lpNorm_nonneg) herr)
    have hgrad : normLp 2 volume (gradVec w) ≤ normLp 2 volume W + δ := by
      have hb : normLp 2 volume (gradVec w) ≤
          normLp 2 volume W + normLp 2 volume (gradVec w - W) := by
        simpa only [normLp, exponent, ENNReal.ofReal_ofNat] using
          (lpNorm_le_lpNorm_add_lpNorm_sub' (f := gradVec w) hW₂ (by norm_num))
      exact hb.trans (add_le_add_right hdif _)
    have hdiffAE : gradVec w - W =ᵐ[bulk Ω] gradVec w - gradVec v :=
      hW.mono fun x hx => by simp only [Pi.sub_apply, hx]
    have hdiff₂ := ((hw₂.sub hW₂).mono_measure (μ := volume) (ν := bulk Ω)
      Measure.restrict_le_self).ae_eq hdiffAE
    have hdiffnorm : normLp 2 (bulk Ω) (gradVec w - gradVec v) ≤ δ := by
      have hn : normLp 2 (bulk Ω) (gradVec w - gradVec v) =
          normLp 2 (bulk Ω) (gradVec w - W) := by
        simp only [normLp, ← toReal_eLpNorm, eLpNorm_congr_ae hdiffAE]
      rw [hn]
      exact (normLpRestrict (hw₂.sub hW₂)).trans hdif
    have herror := (pairBound _ hdiff₂).2.trans (mul_le_mul_of_nonneg_left hdiffnorm hJ)
    have hwbound := testCompact hS hweak hM (hp ε U hε hε₁ hU k β) ha ha₂ hw hw₂
    have hint :
        (∫ x, inner ℝ (F x) (gradVec w x - gradVec v x) ∂bulk Ω) =
          (∫ x, inner ℝ (F x) (gradVec w x) ∂bulk Ω) -
          ∫ x, inner ℝ (F x) (gradVec v x) ∂bulk Ω := by
      simp_rw [inner_sub_right]
      exact integral_sub (pairBound _ (hw₂.mono_measure Measure.restrict_le_self)).1
        (pairBound _ hv₂).1
    simp only [Pi.sub_apply, hint] at herror
    have hwbound' : |∫ x, inner ℝ (F x) (gradVec w x) ∂bulk Ω| ≤ K * (normLp 2 volume W + δ) :=
      by simpa only [F, real_inner_smul_left] using hwbound.trans (mul_le_mul_of_nonneg_left hgrad hK)
    have heta : (J + K) * δ ≤ η := by
      dsimp [δ]
      rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 1 + J + K)]
      linarith
    calc
      |∫ x, inner ℝ (F x) (gradVec v x) ∂bulk Ω| ≤
          |∫ x, inner ℝ (F x) (gradVec w x) ∂bulk Ω| +
          |(∫ x, inner ℝ (F x) (gradVec w x) ∂bulk Ω) -
            ∫ x, inner ℝ (F x) (gradVec v x) ∂bulk Ω| := by
        rw [add_comm, abs_sub_comm (∫ x, inner ℝ (F x) (gradVec w x) ∂bulk Ω)]
        simpa only [sub_zero] using abs_sub_le
          (∫ x, inner ℝ (F x) (gradVec v x) ∂bulk Ω)
          (∫ x, inner ℝ (F x) (gradVec w x) ∂bulk Ω) 0
      _ ≤ K * (normLp 2 volume W + δ) + J * δ := add_le_add hwbound' herror
      _ ≤ K * normLp 2 volume W + η := by linarith
  refine hl.trans ((mul_le_mul_of_nonneg_left hWnorm hK).trans_eq ?_)
  dsimp [K, M]
  ring

end BoundaryLayers
