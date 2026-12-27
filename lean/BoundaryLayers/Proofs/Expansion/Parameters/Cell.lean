/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Expansion.HalfSpace
public import BoundaryLayers.Proofs.Expansion.Parameters.Abstract
import BoundaryLayers.Proofs.Expansion.Parameters.Periodic
import BoundaryLayers.Proofs.Expansion.JetCalculus.Conversion
import BoundaryLayers.Proofs.Cell.PeriodicEstimates.Main
import BoundaryLayers.Proofs.Cell.GalerkinLimit.Main
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient

/-! Cell problems whose data depend smoothly on a parameter.
Expansion paper, (II) and the rule for parameters in Section 4.3. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers.Parameters

variable {d m : ℕ}

private instance : IsFiniteMeasure (torus d) := by
  refine ⟨?_⟩
  rw [(TorusQuotientMeasure.proof d).2]
  exact ENNReal.one_lt_top

private theorem cellDiv_comb {κ : Type*} [Fintype κ] (c : κ → ℝ) (F : κ → Fin d → Field d m)
    (hF : ∀ k i, ContDiff ℝ ∞ (F k i)) (x : Point d) :
    cellDiv (fun i y => ∑ k, c k • F k i y) x = ∑ k, c k • cellDiv (F k) x := by
  unfold cellDiv derivCoord
  have hd : ∀ i k, DifferentiableAt ℝ (F k i) x := fun i k => (hF k i).contDiffAt.differentiableAt (by simp)
  have h1 : ∀ i, fderiv ℝ (fun y => ∑ k, c k • F k i y) x = ∑ k, c k • fderiv ℝ (F k i) x := by
    intro i
    rw [fderiv_fun_sum (fun k _ => (hd i k).fun_const_smul (c k))]
    exact Finset.sum_congr rfl fun k _ => fderiv_fun_const_smul (hd i k) (c k)
  simp only [h1, _root_.sum_apply, _root_.smul_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => by rw [Finset.smul_sum]

private theorem ellipticOp_comb {κ : Type} [Fintype κ] (A : Coeff d m) (hA : SmoothCoefficients A) (c : κ → ℝ)
    (u : κ → Field d m) (hu : ∀ k, ContDiff ℝ ∞ (u k)) (x : Point d) :
    ellipticOp A (fun y => ∑ k, c k • u k y) x = ∑ k, c k • ellipticOp A (u k) x := by
  have hflux : ∀ i, (flux A (fun y => ∑ k, c k • u k y) i) = fun y => ∑ k, c k • flux A (u k) i y := by
    intro i
    funext y
    have hg : (fun j => derivCoord j (fun y => ∑ k, c k • u k y) y) =
        fun j => ∑ k, c k • derivCoord j (u k) y := by
      funext j
      have := cellDiv_comb_one j y
      exact this
    change act (A y) (fun j => derivCoord j (fun y => ∑ k, c k • u k y) y) i = _
    rw [hg]
    exact act_comb (A y) c (fun k j => derivCoord j (u k) y) i
  have hsm : ∀ k i, ContDiff ℝ ∞ (flux A (u k) i) := by
    intro k i
    have he : flux A (u k) i = fun y => vec fun α => ∑ j, ∑ β, A y i j α β * fderiv ℝ (u k) y (basis j) β :=
      rfl
    rw [he]
    refine contDiff_euclidean.mpr fun α => ?_
    change ContDiff ℝ ∞ fun y => ∑ j, ∑ β, A y i j α β * (fderiv ℝ (u k) y (basis j)) β
    refine ContDiff.sum fun j _ => ContDiff.sum fun β _ => (hA.2 i j α β).mul ?_
    exact contDiff_euclidean.mp (((hu k).fderiv_right (by simp)).clm_apply contDiff_const) β
  have h := fun i => cellDiv_comb c (fun k _ => flux A (u k) i) (fun k _ => hsm k i) x
  unfold ellipticOp
  simp only [smul_neg, Finset.sum_neg_distrib, neg_inj]
  calc ∑ i, derivCoord i (flux A (fun y => ∑ k, c k • u k y) i) x
      = cellDiv (fun i y => ∑ k, c k • flux A (u k) i y) x := by
        unfold cellDiv
        exact Finset.sum_congr rfl fun i _ => by rw [hflux]
    _ = ∑ k, c k • cellDiv (fun i => flux A (u k) i) x :=
        cellDiv_comb c (fun k i => flux A (u k) i) hsm x
    _ = _ := rfl
  where
  cellDiv_comb_one (j : Fin d) (y : Point d) :
      derivCoord j (fun y => ∑ k, c k • u k y) y = ∑ k, c k • derivCoord j (u k) y := by
    have hd : ∀ k, DifferentiableAt ℝ (u k) y := fun k => (hu k).contDiffAt.differentiableAt (by simp)
    unfold derivCoord
    rw [fderiv_fun_sum (fun k _ => (hd k).fun_const_smul (c k)), _root_.sum_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [fderiv_fun_const_smul (hd k)]; rfl

private theorem torus_integrable {f : Point d → Value m} (hf : Continuous f) : Integrable f (torus d) := by
  have h := hf.continuousOn.integrableOn_compact (μ := volume) (isCompact_unitBox d)
  exact h.mono_set fun y hy i => Ico_subset_Icc_self (hy i)

/-- A linear combination of solutions solves the problem for the combined data. -/
private theorem cell_comb {κ : Type} [Fintype κ] (A : Coeff d m) (hA : SmoothCoefficients A) (c : κ → ℝ)
    (F : κ → Fin d → Field d m) (g u : κ → Field d m) (hF : ∀ k i, TorusSmooth (F k i))
    (hu : ∀ k, CellUnknown (u k)) (he : ∀ k x, ellipticOp A (u k) x = cellDiv (F k) x + g k x) :
    CellUnknown (fun y => ∑ k, c k • u k y) ∧
      ∀ x, ellipticOp A (fun y => ∑ k, c k • u k y) x =
        cellDiv (fun i y => ∑ k, c k • F k i y) x + ∑ k, c k • g k x := by
  have hsm : ContDiff ℝ ∞ (fun y => ∑ k, c k • u k y) :=
    ContDiff.sum fun k _ => (hu k).1.1.const_smul (c k)
  refine ⟨⟨⟨hsm, fun y z => ?_⟩, torus_integrable hsm.continuous, ?_⟩, fun x => ?_⟩
  · exact Finset.sum_congr rfl fun k _ => by rw [(hu k).1.2 y z]
  · unfold average
    change (∫ y, ∑ k, c k • u k y ∂torus d) = 0
    rw [integral_finsetSum (f := fun k y => c k • u k y) Finset.univ fun k _ => (hu k).2.1.fun_smul (c k)]
    refine Finset.sum_eq_zero fun k _ => ?_
    have h0 : (∫ y, u k y ∂torus d) = 0 := (hu k).2.2
    rw [integral_smul, h0, smul_zero]
  · rw [ellipticOp_comb A hA c u (fun k => (hu k).1.1), cellDiv_comb c F (fun k i => (hF k i).1),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [he k x, smul_add]

/-- Taylor bounds in the parameter for periodic data, uniformly in the phase. -/
public theorem periodic_taylor {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set (Point d)}
    (hU : IsOpen U) {f : Point d × Point d → F} (hf : ContDiffOn ℝ ∞ f (U ×ˢ univ))
    (hp : ∀ p ∈ U, Periodic fun y => f (p, y)) {p : Point d} (hpU : p ∈ U) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ h in 𝓝 (0 : Point d), p + h ∈ U ∧ ∀ y,
      ‖iteratedFDeriv ℝ n (fun y => f (p + h, y)) y - iteratedFDeriv ℝ n (fun y => f (p, y)) y‖ ≤
        M * ‖h‖ ∧
      ‖iteratedFDeriv ℝ n (fun y => f (p + h, y)) y - iteratedFDeriv ℝ n (fun y => f (p, y)) y -
        iteratedFDeriv ℝ n (fun y => paramD h f (p, y)) y‖ ≤ M * ‖h‖ ^ 2 := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU p hpU
  have hKU : Metric.closedBall p (r / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hrU
  obtain ⟨M1, h1⟩ := periodic_bound hU hf hp hKU (isCompact_closedBall _ _) (n + 1)
  obtain ⟨M2, h2⟩ := periodic_bound hU hf hp hKU (isCompact_closedBall _ _) (n + 2)
  refine ⟨max 0 (max M1 M2), le_max_left _ _, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : Point d) (half_pos hr)] with h hh
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, p + s • h ∈ Metric.closedBall p (r / 2) := by
    intro s hs
    rw [Metric.mem_closedBall, dist_self_add_left, norm_smul, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (by simpa using hh)
  refine ⟨hKU (by simpa using hseg 1 (by simp)), fun y => ?_⟩
  exact slice_taylor (hU.prod isOpen_univ) hf n (fun s hs => ⟨hKU (hseg s hs), mem_univ _⟩)
    fun s hs => ⟨(h1 _ (hseg s hs) y).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (h2 _ (hseg s hs) y).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

/-! ## The data -/

private structure CellData (d m : ℕ) (U : Set (Point d)) where
  F : Fin d → TwoScale d m
  g : TwoScale d m
  smoothF : ∀ i, ContDiffOn ℝ ∞ (F i) (U ×ˢ univ)
  periodicF : ∀ i, ∀ p ∈ U, Periodic fun y => F i (p, y)
  smoothg : ContDiffOn ℝ ∞ g (U ×ˢ univ)
  unknown : ∀ p ∈ U, CellUnknown fun y => g (p, y)

private theorem slice_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set (Point d)}
    (hU : IsOpen U) {f : Point d × Point d → F} (hf : ContDiffOn ℝ ∞ f (U ×ˢ univ)) {p : Point d}
    (hp : p ∈ U) : ContDiff ℝ ∞ fun y => f (p, y) :=
  contDiff_iff_contDiffAt.mpr fun y =>
    (hf.contDiffAt ((hU.prod isOpen_univ).mem_nhds (show (p, y) ∈ U ×ˢ univ from ⟨hp, mem_univ _⟩))).comp y
      (contDiffAt_const.prodMk contDiffAt_id)

private theorem average_paramD {U : Set (Point d)} (hU : IsOpen U) (q : CellData d m U) (v : Point d)
    {p : Point d} (hp : p ∈ U) : average (fun y => paramD v q.g (p, y)) = 0 := by
  have hper : ∀ p ∈ U, Periodic fun y => q.g (p, y) := fun p hp => (q.unknown p hp).1.2
  obtain ⟨M, hM0, hM⟩ := periodic_taylor hU q.smoothg hper hp 0
  have hvs : ContDiff ℝ ∞ (fun y => paramD v q.g (p, y)) :=
    slice_smooth hU (contDiffOn_paramD (hU.prod isOpen_univ) q.smoothg v) hp
  have hint : Integrable (fun y => paramD v q.g (p, y)) (torus d) := torus_integrable hvs.continuous
  have htend : Tendsto (fun s : ℝ => s • v) (𝓝 0) (𝓝 0) := by
    have : Continuous fun s : ℝ => s • v := by fun_prop
    simpa using this.tendsto 0
  have hbound : ∀ᶠ s : ℝ in 𝓝[≠] 0, ‖average (fun y => paramD v q.g (p, y))‖ ≤ M * ‖v‖ ^ 2 * |s| := by
    filter_upwards [(htend.eventually hM).filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin]
      with s hs hs0
    have hlin : ∀ y, paramD (s • v) q.g (p, y) = s • paramD v q.g (p, y) := by
      intro y
      have : ((s • v, 0) : Point d × Point d) = s • (v, 0) := by simp
      unfold paramD
      rw [this, map_smul]
    have hpt : ∀ y, ‖q.g (p + s • v, y) - q.g (p, y) - s • paramD v q.g (p, y)‖ ≤ M * ‖s • v‖ ^ 2 := by
      intro y
      have h := (hs.2 y).2
      simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub,
        LinearIsometryEquiv.norm_map, hlin] at h
      exact h
    have h1 := q.unknown _ hs.1
    have h2 := q.unknown _ hp
    have h10 : (∫ y, q.g (p + s • v, y) ∂torus d) = 0 := h1.2.2
    have h20 : (∫ y, q.g (p, y) ∂torus d) = 0 := h2.2.2
    have hI : (∫ y, (q.g (p + s • v, y) - q.g (p, y) - s • paramD v q.g (p, y)) ∂torus d) =
        -(s • average (fun y => paramD v q.g (p, y))) := by
      rw [integral_sub, integral_sub h1.2.1 h2.2.1, integral_smul, h10, h20, sub_zero, zero_sub]
      · rfl
      · exact h1.2.1.sub h2.2.1
      · exact hint.smul s
    have h3 := norm_integral_le_of_norm_le_const (μ := torus d) (Eventually.of_forall hpt)
    have htorus : (torus d).real univ = 1 := by
      rw [measureReal_def, (TorusQuotientMeasure.proof d).2, ENNReal.toReal_one]
    rw [hI, norm_neg, norm_smul, htorus, mul_one, norm_smul] at h3
    have hs' : 0 < ‖s‖ := norm_pos_iff.mpr hs0
    rw [← Real.norm_eq_abs]
    refine le_of_mul_le_mul_left (h3.trans_eq ?_) hs'
    ring
  have hlim : Tendsto (fun s : ℝ => M * ‖v‖ ^ 2 * |s|) (𝓝[≠] 0) (𝓝 0) := by
    have : Continuous fun s : ℝ => M * ‖v‖ ^ 2 * |s| := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact norm_le_zero_iff.mp (ge_of_tendsto hlim hbound)

private def CellData.next {U : Set (Point d)} (hU : IsOpen U) (q : CellData d m U) (b : Fin d) :
    CellData d m U where
  F i := paramD (basis b) (q.F i)
  g := paramD (basis b) q.g
  smoothF i := contDiffOn_paramD (hU.prod isOpen_univ) (q.smoothF i) _
  periodicF i := periodic_paramD hU (q.periodicF i) _
  smoothg := contDiffOn_paramD (hU.prod isOpen_univ) q.smoothg _
  unknown p hp := by
    have hs := slice_smooth hU (contDiffOn_paramD (hU.prod isOpen_univ) q.smoothg (basis b)) hp
    exact ⟨⟨hs, periodic_paramD hU (fun p hp => (q.unknown p hp).1.2) _ p hp⟩,
      torus_integrable hs.continuous, average_paramD hU q _ hp⟩

/-! ## Estimates for the solutions -/

public theorem cellJet_of_iteratedFDeriv {u : Point d → Value m} (hu : ContDiff ℝ ∞ u) {k : ℕ} {B : ℝ}
    (h : ∀ j ≤ k, ∀ y, ‖iteratedFDeriv ℝ j u y‖ ≤ B) : CellJetBound k B u := by
  intro w hw x
  rw [JetBound.cellDerivs_eq_iteratedFDeriv hu]
  refine ((iteratedFDeriv ℝ w.length u x).le_opNorm _).trans ?_
  have : ∏ k : Fin w.length, ‖(basis (w.get k) : Point d)‖ = 1 :=
    Finset.prod_eq_one fun k _ => by simp [basis]
  rw [this, mul_one]
  exact h _ hw x

public theorem coefficient_bound (A : Coeff d m) (hA : SmoothCoefficients A) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ CoefficientBound k M A := by
  have h : ∀ (x : ℕ × Fin d × Fin d × Fin m × Fin m), ∃ M : ℝ, ∀ y ∈ {y : Point d | ∀ i, y i ∈ Icc (0 : ℝ) 1},
      ‖iteratedFDeriv ℝ x.1 (fun z => A z x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) y‖ ≤ M := by
    intro x
    exact (isCompact_unitBox d).exists_bound_of_continuousOn
      ((hA.2 _ _ _ _).continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
  choose M hM using h
  let I := Finset.range (k + 1) ×ˢ (Finset.univ : Finset (Fin d × Fin d × Fin m × Fin m))
  refine ⟨∑ x ∈ I, |M x|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun r hr y hy i j α β => ?_⟩
  refine (hM (r, i, j, α, β) y fun l => Ico_subset_Icc_self (hy l)).trans ((le_abs_self _).trans ?_)
  exact Finset.single_le_sum (f := fun x => |M x|) (fun _ _ => abs_nonneg _)
    (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hr), Finset.mem_univ _⟩)

private theorem cell_estimate {ell : ℝ} (A : Coeff d m) (hE : Elliptic ell A) (hA : SmoothCoefficients A)
    (n : ℕ) : ∃ C > 0, ∀ (F : Fin d → Field d m) (g u : Field d m) (B : ℝ),
      (∀ i, TorusSmooth (F i)) → (∀ i, ∀ j ≤ n + d + 2, ∀ y, ‖iteratedFDeriv ℝ j (F i) y‖ ≤ B) →
      TorusSmooth g → (∀ j ≤ n + d + 2, ∀ y, ‖iteratedFDeriv ℝ j g y‖ ≤ B) → CellUnknown u →
      (∀ x, ellipticOp A u x = cellDiv F x + g x) → ∀ y, ‖iteratedFDeriv ℝ n u y‖ ≤ C * B := by
  obtain ⟨M, hM0, hM⟩ := coefficient_bound A hA (n + d + 2)
  obtain ⟨C, hC, h⟩ := TorusPeriodicBounds.proof d m n ell M hE.1 hM0
  refine ⟨max 1 (d : ℝ) ^ n * C, mul_pos (pow_pos (lt_max_of_lt_left one_pos) _) hC, ?_⟩
  intro F g u B hF hFB hg hgB hu he y
  have hj := h A F g u B hE hA hM
    (fun i => ⟨hF i, cellJet_of_iteratedFDeriv (hF i).1 (hFB i)⟩) hg (cellJet_of_iteratedFDeriv hg.1 hgB)
    hu he
  have := (JetBound.id_iff.mp (JetBound.of_cellJetBound hu.1.1 hj)) n le_rfl y (mem_univ _)
  rwa [mul_assoc]

/-! ## The theorem -/

public theorem cellParameter_proof : Expansion.CellParameter.Stmt := by
  intro d m ell A _ hE hA U hU F g hF hg hg0
  have hV : IsOpen (U ×ˢ (univ : Set (Point d))) := hU.prod isOpen_univ
  have hon : ∀ {f : Point d × Point d → Value m}, SmoothNear (U ×ˢ univ) f → ContDiffOn ℝ ∞ f (U ×ˢ univ) := by
    rintro f ⟨O, _, hsub, h⟩
    exact h.mono hsub
  let q₀ : CellData d m U := ⟨F, g, fun i => hon (hF i).1, fun i => (hF i).2, hon hg, hg0⟩
  have hsol : ∀ (q : CellData d m U), ∀ p ∈ U, ∃ u : Field d m, CellUnknown u ∧
      ∀ x, ellipticOp A u x = cellDiv (fun i y => q.F i (p, y)) x + q.g (p, x) := by
    intro q p hp
    exact TorusPeriodicSolve.proof d m ell A _ _ hE hA
      (fun i => ⟨slice_smooth hU (q.smoothF i) hp, q.periodicF i p hp⟩) (q.unknown p hp)
  classical
  let W : CellData d m U → Point d × Point d → Value m := fun q x =>
    if hp : x.1 ∈ U then (hsol q x.1 hp).choose x.2 else 0
  have hW : ∀ q : CellData d m U, ∀ p ∈ U, CellUnknown (fun y => W q (p, y)) ∧
      ∀ x, ellipticOp A (fun y => W q (p, y)) x = cellDiv (fun i y => q.F i (p, y)) x + q.g (p, x) := by
    intro q p hp
    have he : (fun y => W q (p, y)) = (hsol q p hp).choose := by
      funext y
      exact dite_eq_left hp
    rw [he]
    exact (hsol q p hp).choose_spec
  have est : ∀ (q : CellData d m U) (n : ℕ), ∀ p ∈ U, ∃ C : ℝ, ∀ᶠ h in 𝓝 (0 : Point d), ∀ y,
      ‖iteratedFDeriv ℝ n (fun y => W q (p + h, y)) y - iteratedFDeriv ℝ n (fun y => W q (p, y)) y‖ ≤
        C * ‖h‖ ∧
      ‖iteratedFDeriv ℝ n (fun y => W q (p + h, y)) y - iteratedFDeriv ℝ n (fun y => W q (p, y)) y -
        ∑ b, h b • iteratedFDeriv ℝ n (fun y => W (q.next hU b) (p, y)) y‖ ≤ C * ‖h‖ ^ 2 := by
    intro q n p hp
    obtain ⟨C, hC, hest⟩ := cell_estimate A hE hA n
    have hper : ∀ p ∈ U, Periodic fun y => q.g (p, y) := fun p hp => (q.unknown p hp).1.2
    choose MF hMF0 hMF using fun (x : Fin d × Fin (n + d + 3)) =>
      periodic_taylor hU (q.smoothF x.1) (q.periodicF x.1) hp x.2.val
    choose Mg hMg0 hMg using fun (j : Fin (n + d + 3)) => periodic_taylor hU q.smoothg hper hp j.val
    let M := (∑ x, MF x) + ∑ j, Mg j
    have hMFle : ∀ x, MF x ≤ M := fun x =>
      (Finset.single_le_sum (fun x _ => hMF0 x) (Finset.mem_univ x)).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hMg0 j))
    have hMgle : ∀ j, Mg j ≤ M := fun j =>
      (Finset.single_le_sum (fun j _ => hMg0 j) (Finset.mem_univ j)).trans
        (le_add_of_nonneg_left (Finset.sum_nonneg fun x _ => hMF0 x))
    refine ⟨C * M, ?_⟩
    filter_upwards [eventually_all.mpr hMF, eventually_all.mpr hMg,
      (show Tendsto (fun h : Point d => p + h) (𝓝 0) (𝓝 p) by
        have h := (continuous_const_add p).tendsto (0 : Point d)
        rwa [add_zero] at h).eventually
        (hU.mem_nhds hp)] with h h1 h2 hph y
    have hFs : ∀ (r : CellData d m U), ∀ p' ∈ U, ∀ i, TorusSmooth fun y => r.F i (p', y) :=
      fun r p' hp' i => ⟨slice_smooth hU (r.smoothF i) hp', r.periodicF i p' hp'⟩
    have hgs : ∀ (r : CellData d m U), ∀ p' ∈ U, ContDiff ℝ ∞ fun y => r.g (p', y) :=
      fun r p' hp' => slice_smooth hU r.smoothg hp'
    have hat : ∀ {u : Point d → Value m}, ContDiff ℝ ∞ u → ∀ y, ContDiffAt ℝ ∞ u y :=
      fun hu y => hu.contDiffAt
    -- the solution for a linear combination of the data
    have key : ∀ {κ : Type} [Fintype κ] (c : κ → ℝ) (r : κ → CellData d m U) (p' : κ → Point d),
        (∀ k, p' k ∈ U) → ∀ B : ℝ,
        (∀ i, ∀ j ≤ n + d + 2, ∀ y, ‖∑ k, c k • iteratedFDeriv ℝ j (fun y => (r k).F i (p' k, y)) y‖ ≤ B) →
        (∀ j ≤ n + d + 2, ∀ y, ‖∑ k, c k • iteratedFDeriv ℝ j (fun y => (r k).g (p' k, y)) y‖ ≤ B) →
        ‖∑ k, c k • iteratedFDeriv ℝ n (fun y => W (r k) (p' k, y)) y‖ ≤ C * B := by
      intro κ _ c r p' hp' B hFB hgB
      have hcomb := cell_comb A hA c (fun k i y => (r k).F i (p' k, y)) (fun k y => (r k).g (p' k, y))
        (fun k y => W (r k) (p' k, y)) (fun k i => hFs _ _ (hp' k) i) (fun k => (hW _ _ (hp' k)).1)
        (fun k => (hW _ _ (hp' k)).2)
      have hFc : ∀ i, TorusSmooth fun y => ∑ k, c k • (r k).F i (p' k, y) := fun i =>
        ⟨ContDiff.sum fun k _ => (hFs _ _ (hp' k) i).1.const_smul (c k),
          fun y z => Finset.sum_congr rfl fun k _ => congrArg (c k • ·) ((hFs _ _ (hp' k) i).2 y z)⟩
      have hgc : TorusSmooth fun y => ∑ k, c k • (r k).g (p' k, y) :=
        ⟨ContDiff.sum fun k _ => (hgs _ _ (hp' k)).const_smul (c k),
          fun y z => Finset.sum_congr rfl fun k _ => congrArg (c k • ·) (((r k).unknown _ (hp' k)).1.2 y z)⟩
      have := hest _ _ _ B hFc (fun i j hj y => by
          rw [iteratedFDeriv_comb c _ y fun k => hat (hFs _ _ (hp' k) i).1 y]
          exact hFB i j hj y) hgc (fun j hj y => by
          rw [iteratedFDeriv_comb c _ y fun k => hat (hgs _ _ (hp' k)) y]
          exact hgB j hj y) hcomb.1 hcomb.2 y
      rwa [iteratedFDeriv_comb c _ y fun k => hat (hW _ _ (hp' k)).1.1.1 y] at this
    have hM0 : 0 ≤ M := add_nonneg (Finset.sum_nonneg fun x _ => hMF0 x)
      (Finset.sum_nonneg fun j _ => hMg0 j)
    constructor
    · have := key (κ := Fin 2) ![1, -1] (fun _ => q) ![p + h, p]
        (fun k => by fin_cases k; exacts [hph, hp]) (M * ‖h‖)
        (fun i j hj y => by
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul,
            ← sub_eq_add_neg]
          exact ((h1 (i, ⟨j, by omega⟩)).2 y).1.trans
            (mul_le_mul_of_nonneg_right (hMFle _) (norm_nonneg _)))
        (fun j hj y => by
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul,
            ← sub_eq_add_neg]
          exact ((h2 ⟨j, by omega⟩).2 y).1.trans
            (mul_le_mul_of_nonneg_right (hMgle _) (norm_nonneg _)))
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul,
        ← sub_eq_add_neg] at this
      rwa [mul_assoc]
    · let c : Option (Option (Fin d)) → ℝ := fun k => k.elim 1 fun k => k.elim (-1) fun b => -h b
      let r : Option (Option (Fin d)) → CellData d m U :=
        fun k => k.elim q fun k => k.elim q fun b => q.next hU b
      let p' : Option (Option (Fin d)) → Point d := fun k => k.elim (p + h) fun _ => p
      have hp' : ∀ k, p' k ∈ U := by
        rintro (_ | _ | b)
        exacts [hph, hp, hp]
      have split : ∀ {Y : Type} [AddCommGroup Y] [Module ℝ Y] (X : Option (Option (Fin d)) → Y),
          ∑ k, c k • X k = X none - X (some none) - ∑ b, h b • X (some (some b)) := by
        intro Y _ _ X
        simp only [Fintype.sum_option, c, Option.elim, one_smul, neg_smul, Finset.sum_neg_distrib]
        abel
      have hD : ∀ (f : Point d × Point d → Value m), ContDiffOn ℝ ∞ f (U ×ˢ univ) → ∀ j y,
          iteratedFDeriv ℝ j (fun y => paramD h f (p, y)) y =
            ∑ b, h b • iteratedFDeriv ℝ j (fun y => paramD (basis b) f (p, y)) y := by
        intro f hf j y
        have he : (fun y => paramD h f (p, y)) = fun y => ∑ b, h b • paramD (basis b) f (p, y) :=
          funext fun y => paramD_eq_sum h f (p, y)
        rw [he]
        exact iteratedFDeriv_comb (fun b => h b) (fun b y => paramD (basis b) f (p, y)) y
          (fun b => hat (slice_smooth hU (contDiffOn_paramD hV hf (basis b)) hp) y) j
      have := key c r p' hp' (M * ‖h‖ ^ 2)
        (fun i j hj y => by
          rw [split]
          change ‖iteratedFDeriv ℝ j (fun y => q.F i (p + h, y)) y -
            iteratedFDeriv ℝ j (fun y => q.F i (p, y)) y -
            ∑ b, h b • iteratedFDeriv ℝ j (fun y => paramD (basis b) (q.F i) (p, y)) y‖ ≤ _
          rw [← hD _ (q.smoothF i)]
          exact ((h1 (i, ⟨j, by omega⟩)).2 y).2.trans
            (mul_le_mul_of_nonneg_right (hMFle _) (sq_nonneg _)))
        (fun j hj y => by
          rw [split]
          change ‖iteratedFDeriv ℝ j (fun y => q.g (p + h, y)) y -
            iteratedFDeriv ℝ j (fun y => q.g (p, y)) y -
            ∑ b, h b • iteratedFDeriv ℝ j (fun y => paramD (basis b) q.g (p, y)) y‖ ≤ _
          rw [← hD _ q.smoothg]
          exact ((h2 ⟨j, by omega⟩).2 y).2.trans
            (mul_le_mul_of_nonneg_right (hMgle _) (sq_nonneg _)))
      rw [split] at this
      rw [mul_assoc]
      exact this
  have hsmooth : ∀ q : CellData d m U, ContDiffOn ℝ ∞ (W q) (U ×ˢ univ) := by
    refine contDiffOn_of_estimates (E := Point d) hU uniqueDiffOn_univ W (fun q b => q.next hU b)
      (fun q p hp => (hW q p hp).1.1.1.contDiffOn) fun q n p hp z₀ _ => ?_
    obtain ⟨C, hC⟩ := est q n p hp
    refine ⟨C, ?_⟩
    simp only [iteratedFDerivWithin_univ, nhdsWithin_univ]
    exact (hC.prod_inl (𝓝 z₀)).mono fun x hx => hx x.2
  refine ⟨W q₀, ⟨_, hV, subset_rfl, hsmooth q₀⟩, fun p hp => ⟨hW q₀ p hp, fun v => ?_⟩⟩
  have hder : ∀ y, fderiv ℝ (W q₀) (p, y) (v, 0) = ∑ b, v b • W (q₀.next hU b) (p, y) := by
    intro y
    obtain ⟨C, hC⟩ := est q₀ 0 p hp
    have h1 : HasFDerivAt (fun x => W q₀ (x, y))
        (∑ b, (EuclideanSpace.proj b : Point d →L[ℝ] ℝ).smulRight (W (q₀.next hU b) (p, y))) p := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      refine (Asymptotics.IsBigO.of_bound C (hC.mono fun h hh => ?_)).trans_isLittleO
        (Asymptotics.isLittleO_norm_pow_id one_lt_two)
      have := (hh y).2
      simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_smul, ← map_sum, ← map_sub,
        LinearIsometryEquiv.norm_map] at this
      simpa [_root_.sum_apply] using this
    have h2 : HasFDerivAt (fun x => W q₀ (x, y))
        ((fderiv ℝ (W q₀) (p, y)).comp (ContinuousLinearMap.inl ℝ (Point d) (Point d))) p := by
      have hd : DifferentiableAt ℝ (W q₀) (p, y) :=
        ((hsmooth q₀).contDiffAt (hV.mem_nhds (show (p, y) ∈ U ×ˢ univ from ⟨hp, mem_univ _⟩))).differentiableAt
          (by simp)
      exact hd.hasFDerivAt.comp p (hasFDerivAt_prodMk_left (𝕜 := ℝ) p y)
    have := congrArg (fun L => L v) (h2.unique h1)
    simpa [_root_.sum_apply] using this
  have hcomb := cell_comb A hA (fun b => v b) (fun b i y => (q₀.next hU b).F i (p, y))
    (fun b y => (q₀.next hU b).g (p, y)) (fun b y => W (q₀.next hU b) (p, y))
    (fun b i => ⟨slice_smooth hU ((q₀.next hU b).smoothF i) hp, (q₀.next hU b).periodicF i p hp⟩)
    (fun b => (hW _ p hp).1) (fun b => (hW _ p hp).2)
  have e1 : (fun y => fderiv ℝ (W q₀) (p, y) (v, 0)) = fun y => ∑ b, v b • W (q₀.next hU b) (p, y) :=
    funext hder
  have e2 : (fun i y => fderiv ℝ (F i) (p, y) (v, 0)) = fun i y => ∑ b, v b • (q₀.next hU b).F i (p, y) := by
    funext i y
    exact paramD_eq_sum v (F i) (p, y)
  have e3 : ∀ y, fderiv ℝ g (p, y) (v, 0) = ∑ b, v b • (q₀.next hU b).g (p, y) :=
    fun y => paramD_eq_sum v g (p, y)
  rw [e1, e2]
  simp only [e3]
  exact hcomb

end BoundaryLayers.Parameters

namespace BoundaryLayers

public theorem Expansion.CellParameter.proof : Expansion.CellParameter.Stmt :=
  Parameters.cellParameter_proof

end BoundaryLayers
