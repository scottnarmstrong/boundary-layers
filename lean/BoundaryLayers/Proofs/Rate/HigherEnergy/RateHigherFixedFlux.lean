/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Rate.HigherExpansion
public import BoundaryLayers.Statements.Rate.Problems
public import BoundaryLayers.Statements.Lip.Rate
public import BoundaryLayers.Statements.Found.Solvability
import BoundaryLayers.Proofs.Rate.HigherEnergy.RateHigherLastFluxError
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.Main
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The fixed mean flux in SZ16 L3632–3643 and L3711–3727.
The same natural weak load is used for both operators. -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Topology

namespace BoundaryLayers

open HigherEnergy

variable {d m : ℕ}

private def meanFlux (c : Fin d → Fin d → Fin d → Block m) (u : Field d m) :
    FluxField d m :=
  fun x => vec fun (i, α) => ∑ k, ∑ l, ∑ β, c k i l α β * derivCoord k (derivCoord l u) x β

private theorem smooth_mean {U : Set (Point d)} (hU : IsOpen U)
    (c : Fin d → Fin d → Fin d → Block m) {u : Field d m} (hu : ContDiffOn ℝ ∞ u U) :
    ContDiffOn ℝ ∞ (meanFlux c u) U := by
  apply contDiffOn_euclidean.mpr
  intro a
  change ContDiffOn ℝ ∞ (fun x => ∑ k, ∑ l, ∑ β,
    c k a.1 l a.2 β * derivCoord k (derivCoord l u) x β) U
  exact ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ => ContDiffOn.sum fun β _ =>
    contDiffOn_const.mul (contDiffOn_euclidean.mp (coord_deriv hU (coord_deriv hU hu l) k) β)

private theorem mean_deriv {U : Set (Point d)} (hU : IsOpen U)
    (c : Fin d → Fin d → Fin d → Block m) {u : Field d m} (hu : ContDiffOn ℝ ∞ u U)
    {x : Point d} (hx : x ∈ U) (j i : Fin d) (α : Fin m) :
    derivCoord j (meanFlux c u) x (i, α) =
      ∑ k, ∑ l, ∑ β, c k i l α β * derivCoord j (derivCoord k (derivCoord l u)) x β := by
  let L : Vec (Fin d × Fin m) →L[ℝ] ℝ := PiLp.proj 2 _ (i, α)
  let Lβ (β : Fin m) : Value m →L[ℝ] ℝ := PiLp.proj 2 _ β
  change L (derivCoord j (meanFlux c u) x) = _
  rw [← coord_proj (diff_at hU (smooth_mean hU c hu) hx) L]
  change derivCoord j (fun y => ∑ k, ∑ l, ∑ β,
    c k i l α β * derivCoord k (derivCoord l u) y β) x = _
  have hh (k l : Fin d) := coord_deriv hU (coord_deriv hU hu l) k
  have hterm (k l : Fin d) (β : Fin m) : ContDiffOn ℝ ∞
      (fun y => c k i l α β * derivCoord k (derivCoord l u) y β) U :=
    contDiffOn_const.mul (contDiffOn_euclidean.mp (hh k l) β)
  rw [coord_sum (fun k => diff_at hU (ContDiffOn.sum fun l _ =>
    ContDiffOn.sum fun β _ => hterm k l β) hx)]
  apply Finset.sum_congr rfl
  intro k _
  rw [coord_sum (fun l => diff_at hU (ContDiffOn.sum fun β _ => hterm k l β) hx)]
  apply Finset.sum_congr rfl
  intro l _
  rw [coord_sum (fun β => diff_at hU (hterm k l β) hx)]
  apply Finset.sum_congr rfl
  intro β _
  have hp := diff_at hU (contDiffOn_euclidean.mp (hh k l) β) hx
  change fderiv ℝ (c k i l α β • fun y => derivCoord k (derivCoord l u) y β) x (basis j) = _
  rw [fderiv_const_smul hp, smul_apply, smul_eq_mul]
  exact congrArg (c k i l α β * ·) (coord_proj (diff_at hU (hh k l) hx) (Lβ β) j)

private theorem mean_source {U : Set (Point d)} (hU : IsOpen U)
    (c : Fin d → Fin d → Fin d → Block m) {u : Field d m} (hu : ContDiffOn ℝ ∞ u U) :
    EqOn (-fluxDiv (meanFlux c u)) (higherSource c u) U := by
  intro x hx
  ext α
  change -(PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) α (∑ i, derivCoord i (fluxRow (meanFlux c u) i) x)) =
    -(∑ k, ∑ i, ∑ l, ∑ β, c k i l α β * derivCoord k (derivCoord i (derivCoord l u)) x β)
  rw [map_sum, neg_inj, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have hrow : ContDiffOn ℝ ∞ (fluxRow (meanFlux c u) i) U :=
    contDiffOn_euclidean.mpr fun β => (contDiffOn_euclidean.mp (smooth_mean hU c hu)) (i, β)
  rw [← coord_proj (diff_at hU hrow hx) (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) α),
    show (fun y => PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) α (fluxRow (meanFlux c u) i y)) =
      (fun y => PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d × Fin m => ℝ) (i, α) (meanFlux c u y)) from rfl,
    coord_proj (diff_at hU (smooth_mean hU c hu) hx)]
  change derivCoord i (meanFlux c u) x (i, α) = _
  rw [mean_deriv hU c hu hx]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun β _ => by rw [coord_comm hU (coord_deriv hU hu l) hx i k]

private theorem linear_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Point d →L[ℝ] E) {B : ℝ} (hB : 0 ≤ B) (h : ∀ j, ‖L (basis j)‖ ≤ B) :
    ‖L‖ ≤ d * B := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  apply L.opNorm_le_bound (by positivity)
  intro v
  have he : (∑ j, v j • e j) = v := e.sum_repr v
  rw [← he, map_sum]
  have hv : ‖∑ j, L (v j • e j)‖ ≤ (Fintype.card (Fin d) : ℝ) * (‖v‖ * B) := by
    apply sum_bound
    intro j
    rw [map_smul, norm_smul]
    exact mul_le_mul (PiLp.norm_apply_le v j) (show ‖L (e j)‖ ≤ B by simpa [e, EuclideanSpace.basisFun_apply, basis] using h j)
      (norm_nonneg _) (norm_nonneg _)
  rw [he]
  exact hv.trans_eq (by simp only [Fintype.card_fin]; ring)

private theorem mean_norms (Ω : Domain d) (c : Fin d → Fin d → Fin d → Block m) :
    ∃ C > 0, ∀ u : Field d m, SmoothNear (closure Ω.interior) u →
      normLp 2 (bulk Ω) (meanFlux c u) + normLp 2 (bulk Ω) (fderiv ℝ (meanFlux c u)) ≤
        C * smoothWInfty Ω 3 u := by
  obtain ⟨M, hM⟩ := (Set.finite_range
    (fun a : Fin d × Fin d × Fin d × Fin m × Fin m => ‖c a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2‖)).bddAbove
  let N := max M 1
  have hN : 0 ≤ N := zero_le_one.trans (le_max_right _ _)
  let D : ℝ := (d : ℝ) * m * (d * (d * (m * N)))
  let R := Real.sqrt ((bulk Ω).real univ)
  refine ⟨(D + d * D) * R + 1, by dsimp [D]; positivity, ?_⟩
  intro u hu
  obtain ⟨U, hU, hDU, hs⟩ := hu
  let B := smoothWInfty Ω 3 u
  have hB : 0 ≤ B := slow_nonneg Ω 3 u
  have hDG : SmoothNear (closure Ω.interior) (fderiv ℝ (meanFlux c u)) :=
    ⟨U, hU, hDU, (smooth_mean hU c hs).fderiv_of_isOpen hU (by simp)⟩
  have hboth : ∀ᵐ x ∂bulk Ω, ‖meanFlux c u x‖ ≤ D * B ∧
      ‖fderiv ℝ (meanFlux c u) x‖ ≤ d * (D * B) := by
    filter_upwards [ae_restrict_mem (domain_open Ω).measurableSet, slow_bound Ω 3 ⟨U, hU, hDU, hs⟩] with x hx hb
    have hxU := hDU (subset_closure hx)
    have hsum (i : Fin d) (α : Fin m) (W : Fin d → Fin d → Fin m → ℝ)
        (hW : ∀ k l β, ‖W k l β‖ ≤ B) :
        ‖∑ k, ∑ l, ∑ β, c k i l α β * W k l β‖ ≤
          (Fintype.card (Fin d) : ℝ) * (Fintype.card (Fin d) *
            (Fintype.card (Fin m) * (N * B))) := by
      apply sum_bound
      intro k
      apply sum_bound
      intro l
      apply sum_bound
      intro β
      rw [norm_mul]
      exact mul_le_mul
        ((hM (mem_range_self (k, i, l, α, β))).trans (le_max_left _ _))
        (hW k l β) (norm_nonneg _) hN
    have hvec (F : Vec (Fin d × Fin m))
        (hF : ∀ a, ‖F a‖ ≤ (Fintype.card (Fin d) : ℝ) * (Fintype.card (Fin d) *
            (Fintype.card (Fin m) * (N * B)))) : ‖F‖ ≤ D * B := by
      apply (euclidean_bound F hF).trans_eq
      simp only [D, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      ring
    refine ⟨hvec _ (fun a => hsum a.1 a.2 _ fun k l β =>
      (PiLp.norm_apply_le _ β).trans (hb [k, l] (by simp))), ?_⟩
    apply linear_bound _ (by dsimp [D]; positivity)
    intro j
    apply hvec
    intro a
    change ‖derivCoord j (meanFlux c u) x a‖ ≤ _
    rw [mean_deriv hU c hs hxU]
    exact hsum a.1 a.2 _ fun k l β => (PiLp.norm_apply_le _ β).trans (hb [j, k, l] (by simp))
  have := bulk_finite Ω
  have h₁ := lp_two_bound (near_mem Ω ⟨U, hU, hDU, smooth_mean hU c hs⟩)
    (by dsimp [D]; positivity : 0 ≤ D * B) (hboth.mono fun _ h => h.1)
  have h₂ := lp_two_bound (near_mem Ω hDG)
    (by dsimp [D]; positivity : 0 ≤ (d : ℝ) * (D * B)) (hboth.mono fun _ h => h.2)
  refine (add_le_add h₁ h₂).trans ?_
  change D * B * R + d * (D * B) * R ≤ ((D + d * D) * R + 1) * B
  linarith

private theorem natural_of_lip (hsolve : SmoothEnergySolution.Stmt) (Ω : Domain d) (hd : 2 ≤ d)
    {A : Coeff d m} {ell : ℝ} (hA : Elliptic ell A) (hAs : SmoothCoeffNear (closure Ω.interior) A)
    {G : FluxField d m} {u : Field d m} (hG : SmoothNear (closure Ω.interior) G)
    (hu : LipEnergy .conormal Ω.interior A 0 G u) (hm : (∫ x, u x ∂bulk Ω) = 0) :
    RateNaturalNeumann Ω A G u := by
  obtain ⟨p, hp⟩ := Ω.nonempty
  obtain ⟨v, hv, _, _, heq, hb, huniq⟩ := hsolve Ω Ω.interior Ω.normal hd (reference Ω)
    .conormal p 1 ell A 0 G (gradVec u) (subset_closure hp) (by simp) one_pos hA hAs
    ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩ (by intro x _; rfl) hG (by simp) hu.2.2.2
  obtain ⟨c, _, hc⟩ := huniq u hu.1 Filter.EventuallyEq.rfl (by simp)
  have he (j : Fin d) : EqOn (derivCoord j u) (derivCoord j v) (closure Ω.interior) := by
    obtain ⟨U, hU, hDU, hu⟩ := hu.1
    obtain ⟨V, hV, hDV, hv⟩ := hv
    have hv' : ContDiffOn ℝ ∞ (fun x => v x + c) V := hv.add contDiffOn_const
    have hUD := subset_inter hDU hDV
    intro x hx
    have hEq : EqOn (derivCoord j u) (derivCoord j (fun y => v y + c)) Ω.interior := by
      intro y hy
      exact congrArg (fun L : Point d →L[ℝ] Value m => L (basis j))
        ((hc.mono subset_closure).eventuallyEq_of_mem ((domain_open Ω).mem_nhds hy)).fderiv_eq
    have hEq' := hEq.of_subset_closure
      ((coord_deriv hU hu j).continuousOn.mono (hUD.trans inter_subset_left))
      ((coord_deriv hV hv' j).continuousOn.mono (hUD.trans inter_subset_right))
      subset_closure Subset.rfl
    simpa [derivCoord, fderiv_add_const] using hEq' hx
  have hf (i : Fin d) : EqOn (flux A u i) (flux A v i) (closure Ω.interior) := by
    intro x hx
    simp only [flux, fun j => he j hx]
  refine ⟨hu.1, ?_, ?_, memLp_one_iff_integrable.mp (near_mem Ω hu.1), hm⟩
  · intro x hx
    have hd (i : Fin d) : derivCoord i (flux A u i) x = derivCoord i (flux A v i) x :=
      congrArg (fun L : Point d →L[ℝ] Value m => L (basis i))
        (((hf i).mono subset_closure).eventuallyEq_of_mem ((domain_open Ω).mem_nhds hx)).fderiv_eq
    simpa [ellipticOp, hd] using heq hx
  · intro x hx
    simpa [conormal, fun i => hf i (frontier_subset_closure hx)] using hb x hx

private theorem natural_compatible (Ω : Domain d) (hd : 2 ≤ d) {G : FluxField d m}
    (hG : SmoothNear (closure Ω.interior) G) :
    NeumannCompatibility Ω (-fluxDiv G) (normalFlux Ω.normal G) := by
  obtain ⟨hi, hn, he⟩ := DomainDivergence.proof Ω Ω.interior Ω.normal hd
    (reference Ω) G hG (Or.inl Ω.bounded)
  refine ⟨hi.neg, hn, ?_⟩
  change (∫ x in Ω.interior, -fluxDiv G x) +
    (∫ x, normalFlux Ω.normal G x ∂domainSurface Ω.interior) = 0
  rw [integral_neg, he, neg_add_cancel]

private theorem smooth_div_and_normal (Ω : Domain d) {G : FluxField d m}
    (hG : SmoothNear (closure Ω.interior) G) :
    SmoothNear (closure Ω.interior) (-fluxDiv G) ∧
      SmoothNear (boundary Ω) (normalFlux Ω.normal G) := by
  obtain ⟨U, hU, hDU, hG⟩ := hG
  obtain ⟨V, hV, hBV, hn⟩ := Ω.smoothNormal
  have hrow (i : Fin d) : ContDiffOn ℝ ∞ (fluxRow G i) U :=
    contDiffOn_euclidean.mpr fun α => (contDiffOn_euclidean.mp hG) (i, α)
  refine ⟨⟨U, hU, hDU, (ContDiffOn.sum fun i _ => coord_deriv hU (hrow i) i).neg⟩,
    ⟨U ∩ V, hU.inter hV, fun x hx => ⟨hDU (frontier_subset_closure hx), hBV hx⟩, ?_⟩⟩
  exact ContDiffOn.sum fun i _ =>
    ((contDiffOn_euclidean.mp hn i).mono inter_subset_right).smul ((hrow i).mono inter_subset_left)

/-- Comparison for the same fixed flux in the microscopic and effective equations.
SZ16 L3711–3727, with the common-load cutoff estimate of PROOF §2.1. -/
public theorem RateHigherFixedFlux.of_inputs (hfixed : LipFixedSmoothRate.Stmt)
    (hclassical : RateClassicalNeumann.Stmt) (hsolve : SmoothEnergySolution.Stmt) :
    RateHigherFixedFlux.Stmt := by
  intro d m Ω A H ell χ χstar Φ ψ hd hA hAs hcells hΦ _
  have hd' : 2 ≤ d := by omega
  obtain ⟨ell₀, _, hH, _⟩ := hcells.2.2.2.2.2.2.2.2
  obtain ⟨K, hK, hrate⟩ := hfixed Ω ell ell₀ A H χ Φ hd' hA hH hAs hcells.1 hΦ
  let c := thirdOrderCoefficient A χ Φ ψ
  obtain ⟨C, hC, hnorm⟩ := mean_norms Ω c
  refine ⟨K * C, by positivity, ?_⟩
  intro u hu
  let G := meanFlux c u
  obtain ⟨U, hU, hDU, hs⟩ := hu
  have hG : SmoothNear (closure Ω.interior) G := ⟨U, hU, hDU, smooth_mean hU c hs⟩
  have hsource := (mean_source hU c hs).mono (subset_closure.trans hDU)
  refine ⟨hG, hsource, ?_⟩
  have hHs : SmoothCoeffNear (closure Ω.interior) (fun _ => H) :=
    fun i j α β => ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
  obtain ⟨hdiv, hnormal⟩ := smooth_div_and_normal Ω hG
  obtain ⟨v, hv, huniq⟩ := hclassical Ω (fun _ => H) ell₀ (-fluxDiv G) (normalFlux Ω.normal G)
    hd' hH hHs hdiv hnormal (natural_compatible Ω hd' hG)
  refine ⟨v, hv, ?_⟩
  intro ε hε
  obtain ⟨_, _, _, hpair⟩ := hrate ε hε.1 hε.2
  obtain ⟨w, z, hw, hz, hm, hLp, _, _⟩ := hpair .conormal 0 G
    ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩ hG (by simp)
  have hEll : Elliptic ell (oscillating A ε) := ⟨hA.1, fun x => hA.2 (ε⁻¹ • x)⟩
  refine ⟨w, natural_of_lip hsolve Ω hd' hEll (oscillating_smooth hAs ε _) hG hw (hm rfl).1, ?_⟩
  have hzv := huniq z (natural_of_lip hsolve Ω hd' hH hHs hG hz (hm rfl).2)
  have hae : w - z =ᵐ[bulk Ω] w - v := by
    filter_upwards [ae_restrict_mem (domain_open Ω).measurableSet] with x hx
    simp [hzv (subset_closure hx)]
  have hmLp : MemLp (w - z) (exponent 2) (bulk Ω) := hLp.1
  refine ⟨hmLp.ae_eq hae, ?_⟩
  have heN : normLp 2 (bulk Ω) (w - v) = normLp 2 (bulk Ω) (w - z) :=
    congrArg ENNReal.toReal (eLpNorm_congr_ae hae.symm)
  rw [heN]
  apply hLp.2.trans
  have hn := hnorm u ⟨U, hU, hDU, hs⟩
  simp only [normLp, lpNorm_zero, zero_add] at hn ⊢
  have hεpos := hε.1
  calc
    K * Real.sqrt ε * (lpNorm G (exponent 2) (bulk Ω) +
        lpNorm (fderiv ℝ G) (exponent 2) (bulk Ω)) ≤
        K * Real.sqrt ε * (C * smoothWInfty Ω 3 u) :=
      mul_le_mul_of_nonneg_left hn (by positivity)
    _ = _ := by ring

end BoundaryLayers
