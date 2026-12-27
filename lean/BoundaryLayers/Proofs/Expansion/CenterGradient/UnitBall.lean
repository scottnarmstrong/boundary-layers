/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Expansion.HalfSpace
public import BoundaryLayers.Statements.Found.Solvability
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.Main
import BoundaryLayers.Proofs.Found.ConvexPoincareAndHardy.Main
import BoundaryLayers.Proofs.Found.SmoothSolutionsAndUniqueness.Assembly
import BoundaryLayers.Proofs.Rate.HigherEnergy.RateHigherLastFluxError
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The Dirichlet problem in the unit ball with a source `Y + div G`, and its `L²` bound.
Expansion paper, Lemma 6.4. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.CenterGradient

variable {d m : ℕ}

public theorem normLp_sq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {μ : Measure (Point d)} {f : Point d → F} (hf : MemLp f 2 μ) :
    normLp 2 μ f ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← HigherEnergy.norm_toLp hf, ← real_inner_self_eq_norm_sq, (HigherEnergy.inner_toLp hf hf).2]
  simp only [real_inner_self_eq_norm_sq]

/-- Existence and the energy estimate in the unit ball, with a constant which depends on the
coefficient only through its ellipticity and its supremum. -/
public theorem unit_solve (Ω : Domain d) (hΩ : Ω.interior = Metric.ball 0 1) (hd : 2 ≤ d)
    (ell M : ℝ) (hell : 0 < ell) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ (A : Coeff d m), Elliptic ell A → (∀ i j α β, ContDiff ℝ ∞ (fun y => A y i j α β)) →
      (∀ x i j α β, ‖A x i j α β‖ ≤ M) →
      ∀ (Y : Field d m) (G : FluxField d m) (T : ℝ),
        SmoothNear (Metric.closedBall 0 1) Y → SmoothNear (Metric.closedBall 0 1) G →
        (∀ x ∈ Metric.ball (0 : Point d) 1, ‖Y x‖ ≤ T ∧ ‖G x‖ ≤ T) →
        ∃ u : Field d m, SmoothNear (Metric.closedBall 0 1) u ∧
          EqOn (ellipticOp A u) (fun x => Y x + fluxDiv G x) (Metric.ball 0 1) ∧
          MemLp u 2 (volume.restrict (Metric.ball 0 1)) ∧
          normLp 2 (volume.restrict (Metric.ball 0 1)) u ≤ C * T := by
  obtain ⟨Cs, _, hsolve⟩ := BoundedSmoothSolve.proof (d := d) (m := m) Ω ell M hd hell hM
  obtain ⟨CH, hCH, hhardy⟩ := DomainHardy.proof Ω hd
  have hne : (1 : ℝ) ≠ 0 := one_ne_zero
  have hcl : closure Ω.interior = Metric.closedBall 0 1 := by rw [hΩ, closure_ball _ hne]
  have hbd : boundary Ω = Metric.sphere 0 1 := by rw [boundary, hΩ, frontier_ball _ hne]
  have hbulk : bulk Ω = volume.restrict (Metric.ball (0 : Point d) 1) := by rw [bulk, hΩ]
  have : IsFiniteMeasure (bulk Ω) := HigherEnergy.bulk_finite Ω
  let V := (bulk Ω).real univ
  have hV : 0 ≤ V := measureReal_nonneg
  let P := 2 * CH
  have hP : 0 ≤ P := by positivity
  let η := ell / (2 * (P ^ 2 + 1))
  have hη : 0 < η := by positivity
  let K := V / (η * ell)
  have hK : 0 ≤ K := by positivity
  refine ⟨P * Real.sqrt K + 1, by positivity, ?_⟩
  intro A hA hAs hAM Y G T hY hG hb
  have hT : 0 ≤ T := (norm_nonneg _).trans (hb 0 (Metric.mem_ball_self one_pos)).1
  have hAn : SmoothCoeffNear (closure Ω.interior) A := fun i j α β =>
    ⟨univ, isOpen_univ, subset_univ _, (hAs i j α β).contDiffOn⟩
  have hAb : ScaledCoeffBound 0 1 Ω.interior M A := by
    intro i j α β q hq x _
    obtain rfl := Nat.le_zero.mp hq
    simpa using hAM x i j α β
  have hf : SmoothNear (closure Ω.interior) (fun x => Y x + fluxDiv G x) := by
    rw [hcl]
    obtain ⟨U, hU, hsU, hYU⟩ := hY
    obtain ⟨W, hW, hsW, hGW⟩ := hG
    refine ⟨U ∩ W, hU.inter hW, subset_inter hsU hsW, (hYU.mono inter_subset_left).add ?_⟩
    refine ContDiffOn.sum fun i _ => HigherEnergy.coord_deriv (hU.inter hW) ?_ i
    exact contDiffOn_euclidean.mpr fun α =>
      (contDiffOn_euclidean.mp (hGW.mono inter_subset_right)) (i, α)
  obtain ⟨u, hu, heq, hbc, -, -, -, -, -, -⟩ := hsolve A .dirichlet (fun x => Y x + fluxDiv G x) 0
    hA hAn hAb hf ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩ (by simp)
  have hu0 : ∀ x ∈ boundary Ω, u x = 0 := fun x hx => hbc hx
  have huball : SmoothNear (Metric.closedBall 0 1) u := hcl ▸ hu
  have heqb : EqOn (ellipticOp A u) (fun x => Y x + fluxDiv G x) (Metric.ball 0 1) := hΩ ▸ heq
  have hGn : SmoothNear (closure Ω.interior) G := hcl.symm ▸ hG
  have hYn : SmoothNear (closure Ω.interior) Y := hcl.symm ▸ hY
  have hmu : MemLp u 2 (bulk Ω) := HigherEnergy.near_mem Ω hu
  have hgrad : SmoothNear (closure Ω.interior) (gradVec u) := by
    obtain ⟨U, hU, hsU, huU⟩ := hu
    exact ⟨U, hU, hsU, contDiffOn_euclidean.mpr fun i =>
      (contDiffOn_euclidean.mp (HigherEnergy.coord_deriv hU huU i.1)) i.2⟩
  have hmg : MemLp (gradVec u) 2 (bulk Ω) := HigherEnergy.near_mem Ω hgrad
  refine ⟨u, huball, heqb, hbulk ▸ hmu, ?_⟩
  rw [← hbulk]
  -- the energy identity
  obtain ⟨hint, -, -, hgreen⟩ := DomainGreen.proof Ω Ω.interior Ω.normal hd
    (HigherEnergy.reference Ω) A u u hAn hu hu (Or.inl Ω.bounded)
  have hsurf : (∫ x, inner ℝ (conormal A (Ω.normal x) u x) (u x) ∂domainSurface Ω.interior) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure (d - 1))
      isClosed_frontier.measurableSet] with x hx
    rw [hu0 x hx, inner_zero_right, Pi.zero_apply]
  have hflux := HigherEnergy.flux_pairing Ω hd hGn hu
  have hsurf2 : (∫ x, inner ℝ (normalFlux Ω.normal G x) (u x) ∂surface Ω) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure (d - 1))
      (show MeasurableSet (boundary Ω) from isClosed_frontier.measurableSet)] with x hx
    rw [hu0 x hx, inner_zero_right, Pi.zero_apply]
  rw [hsurf2, add_zero] at hflux
  rw [hsurf, add_zero] at hgreen
  have hmY : MemLp Y 2 (bulk Ω) := HigherEnergy.near_mem Ω hYn
  have hmG : MemLp G 2 (bulk Ω) := HigherEnergy.near_mem Ω hGn
  have hmdiv : MemLp (fluxDiv G) 2 (bulk Ω) := by
    refine HigherEnergy.near_mem Ω ?_
    obtain ⟨W, hW, hsW, hGW⟩ := hGn
    refine ⟨W, hW, hsW, ContDiffOn.sum fun i _ => HigherEnergy.coord_deriv hW ?_ i⟩
    exact contDiffOn_euclidean.mpr fun α => (contDiffOn_euclidean.mp hGW) (i, α)
  have hiY := (HigherEnergy.inner_toLp hmY hmu).1
  have hiD := (HigherEnergy.inner_toLp hmdiv hmu).1
  have hiG := (HigherEnergy.inner_toLp hmG hmg).1
  have hrhs : (∫ x in Ω.interior, inner ℝ (ellipticOp A u x) (u x)) =
      (∫ x, inner ℝ (Y x) (u x) ∂bulk Ω) - ∫ x, inner ℝ (G x) (gradVec u x) ∂bulk Ω := by
    have h1 : (∫ x in Ω.interior, inner ℝ (ellipticOp A u x) (u x)) =
        ∫ x, (inner ℝ (Y x) (u x) + inner ℝ (fluxDiv G x) (u x)) ∂bulk Ω := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem (HigherEnergy.domain_open Ω).measurableSet] with x hx
      rw [heq hx, inner_add_left]
    rw [h1, integral_add hiY hiD, hflux]
    simp only [Pi.neg_apply, inner_neg_left, integral_neg, sub_neg_eq_add]
  -- coercivity
  have hco (x : Point d) : ell * ‖gradVec u x‖ ^ 2 ≤ gradientPair A (gradVec u) (gradVec u) x := by
    have h := (hA.2 x (fun j β => gradVec u x (j, β))).1
    have h1 : gradientNormSq (fun j β => gradVec u x (j, β)) = ‖gradVec u x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
      rfl
    have h2 : energyForm A x (fun j β => gradVec u x (j, β)) =
        gradientPair A (gradVec u) (gradVec u) x := by
      unfold energyForm gradientPair
      rw [PiLp.inner_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      change _ = gradVec u x (i, α) * ∑ j, ∑ β, A x i j α β * gradVec u x (j, β)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ => by ring
    rw [h1, h2] at h
    exact h
  have hsqu := hmu.norm.integrable_sq
  have hsqg := hmg.norm.integrable_sq
  set g2 := ∫ x, ‖gradVec u x‖ ^ 2 ∂bulk Ω with hg2
  set h2 := ∫ x, ‖u x‖ ^ 2 ∂bulk Ω with hh2
  have hg0 : 0 ≤ g2 := integral_nonneg fun _ => sq_nonneg _
  have hlow : ell * g2 ≤ ∫ x in Ω.interior, gradientPair A (gradVec u) (gradVec u) x := by
    rw [hg2, ← integral_const_mul]
    exact integral_mono (hsqg.const_mul ell) hint hco
  have hup : (∫ x, inner ℝ (Y x) (u x) ∂bulk Ω) - (∫ x, inner ℝ (G x) (gradVec u x) ∂bulk Ω) ≤
      T ^ 2 / (2 * η) * V + η * (h2 + g2) := by
    rw [← integral_sub hiY hiG]
    have hmaj : Integrable (fun x => T ^ 2 / (2 * η) + η * (‖u x‖ ^ 2 + ‖gradVec u x‖ ^ 2))
        (bulk Ω) := (integrable_const _).add ((hsqu.add hsqg).const_mul η)
    refine (integral_mono_ae (hiY.sub hiG) hmaj ?_).trans (le_of_eq ?_)
    · filter_upwards [ae_restrict_mem (HigherEnergy.domain_open Ω).measurableSet] with x hx
      have hx' : x ∈ Metric.ball (0 : Point d) 1 := hΩ ▸ hx
      have young (a : ℝ) : T * a ≤ T ^ 2 / (4 * η) + η * a ^ 2 := by
        have h := sq_nonneg (T - 2 * η * a)
        rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
        nlinarith only [h]
      have h1 : inner ℝ (Y x) (u x) ≤ T * ‖u x‖ :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hb x hx').1 (norm_nonneg _))
      have h3 : -inner ℝ (G x) (gradVec u x) ≤ T * ‖gradVec u x‖ :=
        (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hb x hx').2 (norm_nonneg _)))
      have e : T ^ 2 / (2 * η) = T ^ 2 / (4 * η) + T ^ 2 / (4 * η) := by ring
      change inner ℝ (Y x) (u x) - inner ℝ (G x) (gradVec u x) ≤ _
      linarith only [h1, h3, young ‖u x‖, young ‖gradVec u x‖, e]
    · rw [integral_add (integrable_const _) ((hsqu.fun_add hsqg).const_mul η), integral_const,
        integral_const_mul, integral_add hsqu hsqg, smul_eq_mul, mul_comm]
  -- Poincare
  have hpoin : h2 ≤ P ^ 2 * g2 := by
    obtain ⟨-, hwm, hwb⟩ := hhardy u hu hu0
    have hex : exponent 2 = 2 := by norm_num [exponent]
    rw [hex] at hwm
    have hw := normLp_sq hwm
    have hgs := normLp_sq hmg
    have hle : h2 ≤ 4 * normLp 2 (bulk Ω)
        (fun x => (Metric.infDist x (boundary Ω))⁻¹ • u x) ^ 2 := by
      rw [hw, hh2, ← integral_const_mul]
      refine integral_mono_ae hsqu (hwm.norm.integrable_sq.const_mul 4) ?_
      filter_upwards [ae_restrict_mem (HigherEnergy.domain_open Ω).measurableSet] with x hx
      have hx' : x ∈ Metric.ball (0 : Point d) 1 := hΩ ▸ hx
      have hxn : ‖x‖ < 1 := by simpa using hx'
      have hbne : (boundary Ω).Nonempty := by
        rw [hbd]
        refine ⟨basis ⟨0, by omega⟩, ?_⟩
        simp [basis]
      have hpos : 0 < Metric.infDist x (boundary Ω) := by
        refine (IsClosed.notMem_iff_infDist_pos (show IsClosed (boundary Ω) from isClosed_frontier)
          hbne).mp ?_
        rw [hbd, mem_sphere_zero_iff_norm]
        exact hxn.ne
      have h2le : Metric.infDist x (boundary Ω) ≤ 2 := by
        obtain ⟨p, hp⟩ := hbne
        refine (Metric.infDist_le_dist_of_mem hp).trans ?_
        rw [hbd, mem_sphere_zero_iff_norm] at hp
        rw [dist_eq_norm]
        linarith only [norm_sub_le x p, hp, hxn]
      have hn : ‖u x‖ ≤ 2 * ‖(Metric.infDist x (boundary Ω))⁻¹ • u x‖ := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, ← mul_assoc]
        refine le_mul_of_one_le_left (norm_nonneg _) ?_
        rw [← div_eq_mul_inv, one_le_div hpos]
        exact h2le
      change ‖u x‖ ^ 2 ≤ 4 * ‖(Metric.infDist x (boundary Ω))⁻¹ • u x‖ ^ 2
      have := pow_le_pow_left₀ (norm_nonneg _) hn 2
      linarith only [this]
    have hsq := pow_le_pow_left₀ lpNorm_nonneg hwb 2
    change normLp 2 (bulk Ω) (fun x => (Metric.infDist x (boundary Ω))⁻¹ • u x) ^ 2 ≤ _ at hsq
    rw [mul_pow, hgs, ← hg2] at hsq
    have : P ^ 2 * g2 = 4 * (CH ^ 2 * g2) := by dsimp [P]; ring
    linarith only [hle, hsq, this]
  -- conclusion
  have hηP : η * (P ^ 2 + 1) = ell / 2 := by
    dsimp [η]
    field_simp
  have hg2b : g2 ≤ K * T ^ 2 := by
    have h1 : ell * g2 ≤ T ^ 2 / (2 * η) * V + η * (h2 + g2) := by
      refine hlow.trans ?_
      rw [hgreen, hrhs]
      exact hup
    have h3 : η * (h2 + g2) ≤ ell / 2 * g2 := by
      rw [← hηP, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hη.le
      linarith only [hpoin]
    have h4 : ell / 2 * g2 ≤ T ^ 2 / (2 * η) * V := by linarith only [h1, h3]
    have e : K * T ^ 2 = T ^ 2 / (2 * η) * V / (ell / 2) := by
      dsimp [K]
      field_simp
    rw [e, le_div_iff₀ (by positivity), mul_comm]
    exact h4
  have hfin : h2 ≤ (P * Real.sqrt K * T) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hK, mul_assoc]
    exact hpoin.trans (mul_le_mul_of_nonneg_left hg2b (sq_nonneg _))
  have hn : normLp 2 (bulk Ω) u ≤ P * Real.sqrt K * T := by
    rw [← normLp_sq hmu] at hh2
    rw [hh2] at hfin
    exact (sq_le_sq₀ lpNorm_nonneg (by positivity)).mp hfin
  refine hn.trans (mul_le_mul_of_nonneg_right ?_ hT)
  linarith

end BoundaryLayers.CenterGradient
