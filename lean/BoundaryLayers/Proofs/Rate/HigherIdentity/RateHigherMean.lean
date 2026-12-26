/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Rate.HigherResidual
import BoundaryLayers.Proofs.Rate.HigherIdentity.RateHigherResidual
import BoundaryLayers.Proofs.Rate.HigherIdentity.RateHigherSplit
import BoundaryLayers.Proofs.Cell.Poisson.Main
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.Main
import BoundaryLayers.Proofs.Found.SurfaceGraphArea.Main
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.OpenPos

/-! SZ16 L3769–3778. The mean of the first corrector gains a factor of ε
by the periodic divergence primitive, including its surface flux. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers

open HigherIdentity

variable {d m : ℕ}

private theorem finiteSurface (Ω : Domain d) (hd : 2 ≤ d) : IsFiniteMeasure (surface Ω) := by
  have hc : IsCompact (boundary Ω) :=
    Ω.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨r, hr, hsub⟩ := hc.isBounded.subset_ball_lt 0 (0 : Point d)
  obtain ⟨C, _, hball⟩ := DomainSurfaceBall.proof Ω hd
  have hcover : (univ : Set (Point d)) ≤ᵐ[surface Ω] Metric.ball 0 r :=
    (ae_restrict_mem isClosed_frontier.measurableSet).mono fun _ hx _ => hsub hx
  exact ⟨(measure_mono_ae hcover).trans_lt
    ((hball Ω.interior Ω.normal (reference Ω) 0 r hr).trans_lt ENNReal.ofReal_lt_top)⟩

private theorem periodicBound {ι : Type*} [Fintype ι] (f : ι → Field d m)
    (hf : ∀ i, TorusSmooth (f i)) : ∃ M > 0, ∀ i x, ‖f i x‖ ≤ M := by
  classical
  have h (i : ι) := (TorusSmoothData.proof d (f i) (hf i)).2 0
  choose b hb hbound using h
  have hs : 0 ≤ ∑ i, b i := Finset.sum_nonneg fun j _ => hb j
  refine ⟨1 + ∑ i, b i, by linarith, fun i x => ?_⟩
  exact (hbound i [] (by simp) x).trans
    ((Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ i)).trans (by linarith))

private theorem smoothMemTop {E : Type*} [NormedAddCommGroup E]
    {f : Point d → E} (Ω : Domain d) (hf : ContinuousOn f (closure Ω.interior)) :
    MemLp f ⊤ (bulk Ω) := by
  obtain ⟨M, hM⟩ := (Ω.bounded.isCompact_closure.image_of_continuousOn hf).isBounded.exists_norm_le
  exact memLp_top_of_bound ((hf.mono subset_closure).aestronglyMeasurable
    (domainOpen Ω).measurableSet) M
    ((ae_restrict_mem (domainOpen Ω).measurableSet).mono
      fun x hx => hM _ ⟨x, subset_closure hx, rfl⟩)

private theorem lpTopOnClosure {E : Type*} [NormedAddCommGroup E]
    {f : Point d → E} (Ω : Domain d) (hf : ContinuousOn f (closure Ω.interior)) :
    ∀ x ∈ closure Ω.interior, ‖f x‖ ≤ lpNorm f ⊤ (bulk Ω) := by
  let B := lpNorm f ⊤ (bulk Ω)
  have ha : (fun x => max ‖f x‖ B) =ᵐ[bulk Ω] fun _ => B :=
    (ae_le_lpNorm_exponent_top (smoothMemTop Ω hf)).mono fun x hx => max_eq_right hx
  have hc : ContinuousOn (fun x => max ‖f x‖ B) (closure Ω.interior) :=
    hf.norm.sup continuousOn_const
  have he : EqOn (fun x => max ‖f x‖ B) (fun _ => B) Ω.interior :=
    Measure.eqOn_open_of_ae_eq ha (domainOpen Ω) (hc.mono subset_closure) continuousOn_const
  intro x hx
  exact max_eq_right_iff.mp (he.of_subset_closure hc continuousOn_const subset_closure
    Subset.rfl hx)

private theorem slowBounds (Ω : Domain d) {U : Set (Point d)} (hU : IsOpen U)
    (hKU : closure Ω.interior ⊆ U) {u : Field d m} (hu : ContDiffOn ℝ ∞ u U)
    {x : Point d} (hx : x ∈ closure Ω.interior) (k l : Fin d) (β : Fin m) :
    |derivCoord l u x β| ≤ smoothWInfty Ω 2 u ∧
    |derivCoord k (derivCoord l u) x β| ≤ smoothWInfty Ω 2 u := by
  have hLp (r : ℕ) (hr : r ≤ 2) :
      lpNorm (iteratedFDeriv ℝ r u) ⊤ (bulk Ω) ≤ smoothWInfty Ω 2 u := by
    unfold smoothWInfty
    exact Finset.single_le_sum (fun i _ => lpNorm_nonneg)
      (Finset.mem_range.mpr (by omega))
  have hN (r : ℕ) :
      ‖iteratedFDeriv ℝ r u x‖ ≤ lpNorm (iteratedFDeriv ℝ r u) ⊤ (bulk Ω) :=
    lpTopOnClosure Ω ((ContinuousOn.continuousOn_iteratedFDeriv hu hU (by simp)).mono hKU) x hx
  have hb (j : Fin d) : ‖basis j‖ = 1 := by simp [basis, EuclideanSpace.single, PiLp.norm_single]
  have hfirst : ‖derivCoord l u x‖ ≤ ‖iteratedFDeriv ℝ 1 u x‖ := by
    rw [norm_iteratedFDeriv_one]
    simpa only [derivCoord, hb, mul_one] using (fderiv ℝ u x).le_opNorm (basis l)
  have hsecond : ‖derivCoord k (derivCoord l u) x‖ ≤ ‖iteratedFDeriv ℝ 2 u x‖ := by
    let L := ContinuousLinearMap.apply ℝ (Value m) (basis l)
    have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
      ((hu.fderiv_of_isOpen hU (show (1 : ℕ∞ω) + 1 ≤ ∞ by simp)).differentiableOn
        (by simp)).differentiableAt (hU.mem_nhds (hKU hx))
    have he : derivCoord k (derivCoord l u) x = fderiv ℝ (fderiv ℝ u) x (basis k) (basis l) := by
      change fderiv ℝ (L ∘ fderiv ℝ u) x (basis k) = _
      rw [(L.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
      rfl
    let v : Fin 2 → Point d := ![basis k, basis l]
    have hv (i : Fin 2) : ‖v i‖ = 1 := by fin_cases i <;> simp [v, hb]
    have hvv : iteratedFDeriv ℝ 2 u x v = fderiv ℝ (fderiv ℝ u) x (basis k) (basis l) :=
      iteratedFDeriv_two_apply u x v
    rw [he, ← hvv]
    simpa only [hv, Finset.prod_const_one, mul_one] using
      (iteratedFDeriv ℝ 2 u x).le_opNorm v
  constructor
  · exact (PiLp.norm_apply_le _ β).trans (hfirst.trans ((hN 1).trans (hLp 1 (by omega))))
  · exact (PiLp.norm_apply_le _ β).trans (hsecond.trans ((hN 2).trans (hLp 2 le_rfl)))

private theorem sumNormBound {ι : Type*} [Fintype ι] (f : ι → Value m)
    (b : ℝ) (h : ∀ i, ‖f i‖ ≤ b) : ‖∑ i, f i‖ ≤ (Fintype.card ι : ℝ) * b :=
  (norm_sum_le _ _).trans (by simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h i))

/-- SZ16 L3769–3778, with the surface term of the periodic divergence
retained in the bound on the mean. -/
public theorem RateHigherMean.proof : RateHigherMean.Stmt := by
  classical
  intro d m Ω A H χ ψ hd hχ hψ
  obtain ⟨_, _, hprimitive⟩ := TorusMeanZeroDivergence.proof d m
  have hχ₀ (l : Fin d) (β : Fin m) : CellUnknown (χ l β) :=
    ⟨⟨(hχ l β).1, (hχ l β).2.1⟩, (hχ l β).2.2.1, (hχ l β).2.2.2.1⟩
  have hZ (l : Fin d) (β : Fin m) := hprimitive (χ l β) (hχ₀ l β)
  choose Z hZ using hZ
  obtain ⟨M, hM, hMb⟩ := periodicBound
    (fun p : Fin d × Fin m × Fin d => Z p.1 p.2.1 p.2.2)
    (fun p => (hZ p.1 p.2.1).1 p.2.2 |>.1)
  obtain ⟨N, hN, hNb⟩ := periodicBound
    (fun p : Fin d × Fin d × Fin m => ψ p.1 p.2.1 p.2.2)
    (fun p => ⟨(hψ p.1 p.2.1 p.2.2).1, (hψ p.1 p.2.1 p.2.2).2.1⟩)
  let V := (bulk Ω).real univ
  let S := (surface Ω).real univ
  let K := (d : ℝ) * m * M
  let J := (d : ℝ) * K
  let Q := (d : ℝ) * d * m * N
  let B := V⁻¹ * (J * S + J * V + Q * V)
  let D := Q * V ^ ((2 : ℝ)⁻¹)
  have hV : 0 < V := by
    dsimp [V, Measure.real, bulk]
    rw [Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos ((domainOpen Ω).measure_pos volume Ω.nonempty).ne'
      Ω.bounded.measure_lt_top.ne
  have hS : 0 ≤ S := ENNReal.toReal_nonneg
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨1 + B + D, by positivity, ?_⟩
  intro u ε hu hε
  dsimp only
  obtain ⟨U, hU, hKU, huU⟩ := hu
  let W := smoothWInfty Ω 2 u
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => lpNorm_nonneg
  have hb (x : Point d) (hx : x ∈ closure Ω.interior) (k l : Fin d) (β : Fin m) :=
    slowBounds Ω hU hKU huU hx k l β
  let p := firstOrderTerm χ ε u
  let q := rateSecondOrderTerm ψ ε u
  let P (i : Fin d) : Field d m :=
    fun x => ∑ l, ∑ β, derivCoord l u x β • Z l β i (ε⁻¹ • x)
  let R : Field d m := fun x => ∑ i, ∑ l, ∑ β,
    derivCoord i (derivCoord l u) x β • Z l β i (ε⁻¹ • x)
  let G : FluxField d m := fun x => vec fun (i, α) => P i x α
  have hP (i : Fin d) : ContDiffOn ℝ ∞ (P i) U :=
    ContDiffOn.sum fun l _ => ContDiffOn.sum fun β _ =>
      (coordOn (derivOn hU huU l) β).smul
        (smoothPhase ((hZ l β).1 i).1.1 ε).contDiffOn
  have hR : ContDiffOn ℝ ∞ R U :=
    ContDiffOn.sum fun i _ => ContDiffOn.sum fun l _ => ContDiffOn.sum fun β _ =>
      (coordOn (derivOn hU (derivOn hU huU l) i) β).smul
        (smoothPhase ((hZ l β).1 i).1.1 ε).contDiffOn
  have hq : ContDiffOn ℝ ∞ q U :=
    ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ => ContDiffOn.sum fun β _ =>
      (coordOn (derivOn hU (derivOn hU huU l) k) β).smul
        (smoothPhase (hψ k l β).1 ε).contDiffOn
  have hp : ContDiffOn ℝ ∞ p U :=
    ContDiffOn.sum fun l _ => ContDiffOn.sum fun β _ =>
      (coordOn (derivOn hU huU l) β).smul (smoothPhase (hχ l β).1 ε).contDiffOn
  have hrow (i : Fin d) : fluxRow G i = P i := by
    funext x
    ext α
    rfl
  have hG : SmoothNear (closure Ω.interior) G := by
    refine ⟨U, hU, hKU, contDiffOn_euclidean.2 ?_⟩
    rintro ⟨i, α⟩
    exact coordOn (hP i) α
  have hEq {x : Point d} (hx : x ∈ U) : p x = ε • fluxDiv G x - ε • R x := by
    have hs (i : Fin d) :
        ε • derivCoord i (P i) x =
          (∑ l, ∑ β, derivCoord l u x β • derivCoord i (Z l β i) (ε⁻¹ • x)) +
          ε • ∑ l, ∑ β, derivCoord i (derivCoord l u) x β • Z l β i (ε⁻¹ • x) := by
      let a (j : Fin d × Fin m) : Point d → ℝ := fun y => derivCoord j.1 u y j.2
      have hda (j : Fin d × Fin m) : derivCoord i (a j) x = derivCoord i (derivCoord j.1 u) x j.2 :=
        projFDeriv (diffOnAt hU (derivOn hU huU j.1) hx) (basis i) j.2
      have hh := phaseCombination hU (a := a) (fun j => coordOn (derivOn hU huU j.1) j.2)
        (fun j => ((hZ j.1 j.2).1 i).1.1) hx hε.1 i
      simp only [Fintype.sum_prod_type, hda] at hh
      exact hh
    unfold fluxDiv
    simp only [hrow]
    rw [Finset.smul_sum]
    simp only [hs, Finset.sum_add_distrib]
    rw [← Finset.smul_sum]
    have he : (∑ i, ∑ l, ∑ β, derivCoord l u x β • derivCoord i (Z l β i) (ε⁻¹ • x)) = p x := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [← Finset.smul_sum]
      change _ • cellDiv (Z l β) (ε⁻¹ • x) = _
      rw [(hZ l β).2.1]
    rw [he]
    change p x = p x + ε • R x - ε • R x
    abel
  let : IsFiniteMeasure (bulk Ω) := isFiniteMeasure_restrict.mpr Ω.bounded.measure_lt_top.ne
  let : IsFiniteMeasure (surface Ω) := finiteSurface Ω (by omega)
  have hi {f : Field d m} (hf : ContDiffOn ℝ ∞ f U) : Integrable f (bulk Ω) :=
    ((hf.continuousOn.mono hKU).integrableOn_compact Ω.bounded.isCompact_closure).mono_set subset_closure
  have hPbound (i : Fin d) {x : Point d} (hx : x ∈ closure Ω.interior) :
      ‖P i x‖ ≤ K * W := by
    have he := sumNormBound (fun j : Fin d × Fin m =>
      derivCoord j.1 u x j.2 • Z j.1 j.2 i (ε⁻¹ • x)) (W * M) (fun j => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hb x hx i j.1 j.2).1 (hMb (j.1, j.2, i) _) (norm_nonneg _) hW)
    simp only [Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at he
    exact he.trans_eq (by dsimp [K]; ring)
  have hRbound {x : Point d} (hx : x ∈ closure Ω.interior) : ‖R x‖ ≤ J * W := by
    have he := sumNormBound (fun j : Fin d × Fin d × Fin m =>
      derivCoord j.1 (derivCoord j.2.1 u) x j.2.2 • Z j.2.1 j.2.2 j.1 (ε⁻¹ • x))
      (W * M) (fun j => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hb x hx j.1 j.2.1 j.2.2).2 (hMb (j.2.1, j.2.2, j.1) _)
          (norm_nonneg _) hW)
    simp only [Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at he
    exact he.trans_eq (by dsimp [J, K]; ring)
  have hqbound {x : Point d} (hx : x ∈ closure Ω.interior) : ‖q x‖ ≤ Q * W := by
    have he := sumNormBound (fun j : Fin d × Fin d × Fin m =>
      derivCoord j.1 (derivCoord j.2.1 u) x j.2.2 • ψ j.1 j.2.1 j.2.2 (ε⁻¹ • x))
      (W * N) (fun j => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hb x hx j.1 j.2.1 j.2.2).2 (hNb j _) (norm_nonneg _) hW)
    simp only [Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at he
    exact he.trans_eq (by dsimp [Q]; ring)
  have hnormal {x : Point d} (hx : x ∈ boundary Ω) : ‖normalFlux Ω.normal G x‖ ≤ J * W := by
    obtain ⟨ρ, _, _, hρ⟩ := Ω.definingFunction
    have hn := (hρ x hx).2.1
    have he := sumNormBound (fun i => Ω.normal x i • P i x) (K * W) (fun i => by
      rw [norm_smul]
      have hl : ‖Ω.normal x i‖ ≤ 1 := (PiLp.norm_apply_le _ i).trans_eq hn
      exact (mul_le_mul hl (hPbound i (frontier_subset_closure hx)) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _))
    simpa only [normalFlux, hrow, Fintype.card_fin, J, mul_assoc] using he
  have hAE : ∀ᵐ x ∂bulk Ω, x ∈ closure Ω.interior :=
    (ae_restrict_mem (domainOpen Ω).measurableSet).mono fun _ hx => subset_closure hx
  obtain ⟨hiG, _, hdiv⟩ := DomainDivergence.proof Ω Ω.interior Ω.normal (by omega)
    (reference Ω) G hG (Or.inl Ω.bounded)
  have hiG' : Integrable (fluxDiv G) (bulk Ω) := hiG
  have hnint : ‖∫ x, normalFlux Ω.normal G x ∂surface Ω‖ ≤ J * W * S :=
    norm_integral_le_of_norm_le_const ((ae_restrict_mem isClosed_frontier.measurableSet).mono
      fun x hx => hnormal hx)
  have hRi : ‖∫ x, R x ∂bulk Ω‖ ≤ J * W * V :=
    norm_integral_le_of_norm_le_const (hAE.mono fun _ hx => hRbound hx)
  have hqi : ‖∫ x, q x ∂bulk Ω‖ ≤ Q * W * V :=
    norm_integral_le_of_norm_le_const (hAE.mono fun _ hx => hqbound hx)
  have hpi : ‖∫ x, p x ∂bulk Ω‖ ≤ ε * (J * W * S + J * W * V) := by
    have he : (∫ x, p x ∂bulk Ω) = ε • (∫ x, normalFlux Ω.normal G x ∂surface Ω) -
        ε • (∫ x, R x ∂bulk Ω) := by
      calc
        _ = ∫ x, ε • fluxDiv G x - ε • R x ∂bulk Ω :=
          integral_congr_ae (hAE.mono fun _ hx => hEq (hKU hx))
        _ = _ := by
          rw [integral_sub (f := fun x => ε • fluxDiv G x) (g := fun x => ε • R x)
            (hiG'.smul ε) ((hi hR).smul ε), integral_smul, integral_smul,
            show (∫ x, fluxDiv G x ∂bulk Ω) = ∫ x, normalFlux Ω.normal G x ∂surface Ω from hdiv]
    rw [he]
    calc
      _ ≤ ‖ε • (∫ x, normalFlux Ω.normal G x ∂surface Ω)‖ +
          ‖ε • (∫ x, R x ∂bulk Ω)‖ := norm_sub_le _ _
      _ ≤ ε * (J * W * S + J * W * V) := by
        simp only [norm_smul, Real.norm_of_nonneg hε.1.le, mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_left hnint hε.1.le)
          (mul_le_mul_of_nonneg_left hRi hε.1.le)
  have hz : Integrable (ε • p + ε ^ 2 • q) (bulk Ω) := ((hi hp).smul ε).add ((hi hq).smul _)
  change Integrable (ε • p + ε ^ 2 • q) (bulk Ω) ∧ _ ∧ _
  refine ⟨hz, ?_, ?_⟩
  · change ‖volumeMean Ω.interior (ε • p + ε ^ 2 • q)‖ ≤ (1 + B + D) * ε ^ 2 * W
    have he : volumeMean Ω.interior (ε • p + ε ^ 2 • q) =
        V⁻¹ • (ε • (∫ x, p x ∂bulk Ω) + ε ^ 2 • (∫ x, q x ∂bulk Ω)) := by
      unfold volumeMean
      have hvol : V = (volume Ω.interior).toReal := by simp [V, bulk, Measure.real]
      rw [hvol]
      congr 1
      change (∫ x, ε • p x + ε ^ 2 • q x ∂bulk Ω) = _
      rw [integral_add (f := fun x => ε • p x) (g := fun x => ε ^ 2 • q x)
        ((hi hp).smul ε) ((hi hq).smul (ε ^ 2)), integral_smul, integral_smul]
    rw [he, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hV.le)]
    calc
      _ ≤ V⁻¹ * (‖ε • (∫ x, p x ∂bulk Ω)‖ + ‖ε ^ 2 • (∫ x, q x ∂bulk Ω)‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr hV.le)
      _ ≤ V⁻¹ * (ε * (ε * (J * W * S + J * W * V)) + ε ^ 2 * (Q * W * V)) := by
        simp only [norm_smul, Real.norm_of_nonneg hε.1.le, Real.norm_of_nonneg (sq_nonneg ε)]
        exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hpi hε.1.le)
          (mul_le_mul_of_nonneg_left hqi (sq_nonneg ε))) (inv_nonneg.mpr hV.le)
      _ = B * ε ^ 2 * W := by dsimp [B]; ring
      _ ≤ _ := by gcongr; linarith
  · change LpBound 2 (bulk Ω) (ε ^ 2 • q) ((1 + B + D) * ε ^ 2 * W)
    have hm : MemLp (ε ^ 2 • q) (exponent 2) (bulk Ω) :=
      ((smoothMemTop Ω (hq.continuousOn.mono hKU)).const_smul _).mono_exponent le_top
    refine ⟨hm, ?_⟩
    have hconst : MemLp (fun _ : Point d => ε ^ 2 * Q * W) (exponent 2) (bulk Ω) := memLp_const _
    have hbound : ∀ᵐ x ∂bulk Ω, ‖(ε ^ 2 • q) x‖ ≤ ε ^ 2 * Q * W :=
      hAE.mono fun x hx => by
        rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (sq_nonneg ε), mul_assoc]
        exact mul_le_mul_of_nonneg_left (hqbound hx) (sq_nonneg ε)
    have he := eLpNorm_mono_ae_real (p := exponent 2) hm.aestronglyMeasurable hbound
    have hn := ENNReal.toReal_mono hconst.eLpNorm_ne_top he
    simp only [toReal_eLpNorm] at hn
    change lpNorm (ε ^ 2 • q) (exponent 2) (bulk Ω) ≤ _
    calc
      _ ≤ lpNorm (fun _ : Point d => ε ^ 2 * Q * W) (exponent 2) (bulk Ω) := hn
      _ = D * ε ^ 2 * W := by
        rw [show exponent 2 = 2 by norm_num [exponent], lpNorm_const' (by norm_num) (by norm_num)]
        simp only [Real.norm_of_nonneg (by positivity : 0 ≤ ε ^ 2 * Q * W),
          ENNReal.toReal_ofNat]
        change ε ^ 2 * Q * W * V ^ ((2 : ℝ)⁻¹) = _
        dsimp [D]
        ring
      _ ≤ _ := by gcongr; linarith

end BoundaryLayers
