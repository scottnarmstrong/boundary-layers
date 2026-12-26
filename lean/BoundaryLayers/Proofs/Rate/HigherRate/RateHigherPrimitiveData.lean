/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Rate.HigherExpansion
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.ExtrClosure

/-! The separated primitive in SZ16 L3734–3759 and PROOF §8.1. -/

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers
namespace HigherRateAux

variable {d m : ℕ}

public theorem closureCompact (Ω : Domain d) : IsCompact (closure Ω.interior) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_closure Ω.bounded.closure

public theorem localizeSmooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (Point d)} {u : Point d → E} (hK : IsCompact K) (hu : SmoothNear K u) :
    ∃ v, ContDiff ℝ ∞ v ∧ ∃ U, IsOpen U ∧ K ⊆ U ∧ EqOn v u U := by
  obtain ⟨U, hU, hKU, hs⟩ := hu
  obtain ⟨V, hV, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨T, hT, hVT, hTU, _⟩ := exists_open_between_and_isCompact_closure hVc hU hVU
  obtain ⟨η, hη, _, hηs, hη1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hT isClosed_closure hVT
  have hsupp : tsupport η ⊆ U := by simpa only [tsupport, hηs] using hTU
  refine ⟨fun x => η x • u x, contDiff_iff_contDiffAt.2 fun x => ?_,
    V, hV, hKV, fun x hx => by simp [(hη1 x).1 (subset_closure hx)]⟩
  by_cases hx : x ∈ tsupport η
  · exact hη.contDiffAt.smul (hs.contDiffAt (hU.mem_nhds (hsupp hx)))
  · apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hx] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]

private theorem continuousJetOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (Point d)} {u : Point d → E} (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U)
    (r : ℕ) : ContinuousOn (iteratedFDeriv ℝ r u) U := by
  exact (hu.continuousOn_iteratedFDerivWithin (by simp) hU.uniqueDiffOn).congr
    (fun _ hx => (iteratedFDerivWithin_of_isOpen r hU hx).symm)

private theorem domainOpen (Ω : Domain d) : IsOpen Ω.interior := by
  obtain ⟨ρ, hρ, he, _⟩ := Ω.definingFunction
  rw [he]
  exact isOpen_lt hρ.continuous continuous_const

public theorem smoothBulkTop {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Domain d} {f : Point d → E} (hf : ContinuousOn f (closure Ω.interior)) :
    MemLp f ⊤ (bulk Ω) := by
  obtain ⟨B, hB⟩ := (closureCompact Ω).bddAbove_image hf.norm
  have ho := domainOpen Ω
  apply memLp_top_of_bound ((hf.mono subset_closure).aestronglyMeasurable ho.measurableSet) B
  exact (ae_restrict_mem ho.measurableSet).mono fun y hy =>
    hB (mem_image_of_mem _ (subset_closure hy))

public theorem smoothJetBulkTop {Ω : Domain d} {u : Field d m}
    (hu : SmoothNear (closure Ω.interior) u) (r : ℕ) :
    MemLp (iteratedFDeriv ℝ r u) ⊤ (bulk Ω) := by
  obtain ⟨U, hU, hsub, h⟩ := hu
  exact smoothBulkTop ((continuousJetOn hU h r).mono hsub)

public theorem jet_le_WInfty {Ω : Domain d} {u : Field d m}
    (hu : SmoothNear (closure Ω.interior) u) {x : Point d} (hx : x ∈ closure Ω.interior)
    {r k : ℕ} (hr : r ≤ k) : ‖iteratedFDeriv ℝ r u x‖ ≤ smoothWInfty Ω k u := by
  let f := iteratedFDeriv ℝ r u
  let M := lpNorm f ⊤ (bulk Ω)
  obtain ⟨U, hU, hsub, h⟩ := hu
  have hc : ContinuousOn (fun y => ‖f y‖) U := (continuousJetOn hU h r).norm
  have hae : ∀ᵐ y ∂bulk Ω, ‖f y‖ ≤ M := ae_le_lpNorm_exponent_top (smoothJetBulkTop ⟨U, hU, hsub, h⟩ r)
  have hmin : (fun y => min ‖f y‖ M) =ᵐ[bulk Ω] (fun y => ‖f y‖) :=
    hae.mono fun _ hy => min_eq_left hy
  have hminC : ContinuousOn (fun y => min ‖f y‖ M) U :=
    continuous_min.comp_continuousOn (hc.prodMk continuousOn_const)
  have hEq : EqOn (fun y => min ‖f y‖ M) (fun y => ‖f y‖) Ω.interior := Measure.eqOn_open_of_ae_eq hmin (domainOpen Ω)
    (hminC.mono (subset_closure.trans hsub))
    (hc.mono (subset_closure.trans hsub))
  have hcl : ‖f x‖ ≤ M := min_eq_left_iff.mp
    ((hEq.of_subset_closure
      (hminC.mono hsub) (hc.mono hsub) subset_closure Subset.rfl) hx)
  exact hcl.trans (Finset.single_le_sum (fun i _ => lpNorm_nonneg (f := iteratedFDeriv ℝ i u))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)))

public theorem smoothW_nonneg (Ω : Domain d) (k : ℕ) (u : Field d m) :
    0 ≤ smoothWInfty Ω k u :=
  Finset.sum_nonneg fun _ _ => lpNorm_nonneg

public theorem coord_norm_le {ι : Type*} [Fintype ι] (v : Vec ι) (i : ι) :
    ‖v i‖ ≤ ‖v‖ :=
  PiLp.norm_apply_le v i

public theorem basis_norm (i : Fin d) : ‖basis i‖ = 1 := by
  simp [basis, EuclideanSpace.single, PiLp.norm_single]

public theorem coord_smooth {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → Vec ι}
    (hf : ContDiff ℝ ∞ f) (i : ι) : ContDiff ℝ ∞ (fun x => f x i) :=
  by
  let P : Vec ι →L[ℝ] ℝ := PiLp.proj 2 (fun _ : ι => ℝ) i
  exact P.contDiff.comp hf

public theorem derivCoord_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Point d → E} (hu : ContDiff ℝ ∞ u) (i : Fin d) : ContDiff ℝ ∞ (derivCoord i u) :=
  (hu.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiff_const

public theorem derivCoord_norm_le (u : Field d m) (x : Point d) (l : Fin d) :
    ‖derivCoord l u x‖ ≤ ‖iteratedFDeriv ℝ 1 u x‖ := by
  rw [norm_iteratedFDeriv_one]
  simpa [derivCoord, basis_norm] using (fderiv ℝ u x).le_opNorm (basis l)

private theorem slowDerivativeBound (u : Field d m) (x : Point d) (l : Fin d) (β : Fin m)
    (hu : ContDiffAt ℝ ∞ u x) :
    ‖fderiv ℝ (fun y => derivCoord l u y β) x‖ ≤ ‖iteratedFDeriv ℝ 2 u x‖ := by
  let P : Value m →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin m => ℝ) β
  let L := P.comp (ContinuousLinearMap.apply ℝ (Value m) (basis l))
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro T
    simpa [L, P, basis_norm] using
      (coord_norm_le (T (basis l)) β).trans (T.le_opNorm (basis l))
  change ‖fderiv ℝ (L ∘ fderiv ℝ u) x‖ ≤ _
  have hdiff := (hu.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  rw [(L.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv]
  exact (L.opNorm_comp_le _).trans (by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    simpa using mul_le_mul_of_nonneg_right hL (norm_nonneg (iteratedFDeriv ℝ 2 u x)))

public theorem secondCoord_le (u : Field d m) (x : Point d) (k l : Fin d) (β : Fin m)
    (hu : ContDiffAt ℝ ∞ u x) :
    ‖derivCoord k (derivCoord l u) x β‖ ≤ ‖iteratedFDeriv ℝ 2 u x‖ := by
  let P : Value m →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin m => ℝ) β
  have hdiff : DifferentiableAt ℝ (derivCoord l u) x :=
    ((hu.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiffAt_const).differentiableAt (by simp)
  have he : fderiv ℝ (fun y => derivCoord l u y β) x = P.comp (fderiv ℝ (derivCoord l u) x) :=
    (P.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
  have hh := (fderiv ℝ (fun y => derivCoord l u y β) x).le_opNorm (basis k)
  have happ : fderiv ℝ (fun y => derivCoord l u y β) x (basis k) =
      derivCoord k (derivCoord l u) x β := by rw [he]; rfl
  rw [happ] at hh
  exact (by simpa only [basis_norm, mul_one] using hh :
    ‖derivCoord k (derivCoord l u) x β‖ ≤ ‖fderiv ℝ (fun y => derivCoord l u y β) x‖)
    |>.trans (slowDerivativeBound u x l β hu)

private def phase (Φ : FluxPotential d m) (a : Fin d × Fin m) :
    Point d → Vec (NeumannIndex d m) :=
  fun θ => vec fun (i, k, α) => -(1 / 2 : ℝ) * Φ k i a.1 a.2 θ α

private theorem phaseSmooth {A : Coeff d m} {H : Tensor d m} {χ : Corrector d m}
    {Φ : FluxPotential d m} (h : HasFluxPotential A H χ Φ) (a : Fin d × Fin m) :
    ContDiff ℝ ∞ (phase Φ a) ∧ Periodic (phase Φ a) := by
  constructor
  · apply contDiff_euclidean.2
    rintro ⟨i, k, α⟩
    exact contDiff_const.mul (coord_smooth (h.1 k i a.1 a.2).1 α)
  · intro y z
    apply PiLp.ext
    rintro ⟨i, k, α⟩
    exact congrArg (fun w : Value m => -(1 / 2 : ℝ) * w α) ((h.1 k i a.1 a.2).2.1 y z)

private theorem phaseJetBound {A : Coeff d m} {H : Tensor d m} {χ : Corrector d m}
    {Φ : FluxPotential d m} (h : HasFluxPotential A H χ Φ) (k : ℕ) :
    ∃ B > 0, ∀ j ≤ k, ∀ a θ, ‖iteratedFDeriv ℝ j (phase Φ a) θ‖ ≤ B := by
  classical
  let K : Set (Point d) := {θ | ∀ i, θ i ∈ Icc (0 : ℝ) 1}
  let coord := PiLp.homeomorph 2 (fun _ : Fin d => ℝ)
  have hbox : K = coord ⁻¹' (univ.pi fun _ => Icc (0 : ℝ) 1) := by
    ext y
    simp only [K, mem_ofPred_eq, mem_preimage, mem_univ_pi]
    rfl
  have hK : IsCompact K := hbox ▸ coord.isCompact_preimage.mpr (isCompact_univ_pi fun _ => isCompact_Icc)
  let f (b : Fin (k + 1) × (Fin d × Fin m)) (θ : Point d) :=
    ‖iteratedFDeriv ℝ (b.1 : ℕ) (phase Φ b.2) θ‖
  have hc (b) : BddAbove (f b '' K) :=
    hK.bddAbove_image ((phaseSmooth h b.2).1.continuous_iteratedFDeriv (by simp)).norm.continuousOn
  choose B hB using hc
  let M := 1 + ∑ b, max (B b) 0
  have hM : 0 < M := by
    unfold M
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => le_max_right _ _)
  refine ⟨M, hM, fun j hj a θ => ?_⟩
  obtain ⟨y, hy, z, rfl⟩ := TorusCellRepresentative.proof d θ
  rw [← iteratedFDeriv_comp_add_right j (lattice z) y,
    show (fun w => phase Φ a (w + lattice z)) = phase Φ a from funext fun w =>
      (phaseSmooth h a).2 w z]
  let b : Fin (k + 1) × (Fin d × Fin m) := (⟨j, Nat.lt_succ_of_le hj⟩, a)
  have hyK : y ∈ K := fun i => Ico_subset_Icc_self (hy i)
  exact ((hB b (mem_image_of_mem _ hyK)).trans (le_max_left _ _)).trans
    ((Finset.single_le_sum (f := fun b => max (B b) 0)
      (fun _ _ => le_max_right _ _) (Finset.mem_univ b)).trans (le_add_of_nonneg_left zero_le_one))

private theorem primitiveSeparated (Φ : FluxPotential d m) (v : Field d m) (p : Point d × Point d) :
    rateHigherPrimitive Φ v p =
      ∑ a : Fin d × Fin m, derivCoord a.1 v p.1 a.2 • phase Φ a p.2 := by
  apply PiLp.ext
  rintro ⟨i, k, α⟩
  simp only [rateHigherPrimitive, phase, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    vec, WithLp.ofLp_toLp, Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun β _ => by ring

/-- The first two slow jets suffice for every prescribed fast order. SZ16 L3734–3759. -/
public theorem primitiveData : RateHigherPrimitiveData.Stmt := by
  classical
  intro d m Ω A H χ Φ _ hΦ
  choose B hB hphase using phaseJetBound hΦ
  let C (k : ℕ) := (Fintype.card (Fin d × Fin m) + 1 : ℝ) * B k
  refine ⟨C, fun k => mul_pos (by positivity) (hB k), fun u hu => ?_⟩
  obtain ⟨v, hv, U, hU, hsub, heq⟩ := localizeSmooth (closureCompact Ω) hu
  let s (a : Fin d × Fin m) (x : Point d) := derivCoord a.1 v x a.2
  have hs (a) : ContDiff ℝ ∞ (s a) := coord_smooth (derivCoord_smooth hv a.1) a.2
  have hsep (p : Point d × Point d) : rateHigherPrimitive Φ v p =
      ∑ a, s a p.1 • phase Φ a p.2 := primitiveSeparated Φ v p
  refine ⟨v, hv, ⟨U, hU, hsub, heq⟩, ⟨?_, ?_⟩, fun k => ?_⟩
  · rw [funext hsep]
    exact ContDiff.sum fun a _ =>
      ((hs a).comp contDiff_fst).smul ((phaseSmooth hΦ a).1.comp contDiff_snd)
  · intro x θ z
    simp only [hsep]
    exact Finset.sum_congr rfl fun a _ =>
      congrArg (fun w => s a x • w) ((phaseSmooth hΦ a).2 θ z)
  let W := smoothWInfty Ω 2 u
  refine ⟨mul_nonneg (mul_pos (by positivity) (hB k)).le (smoothW_nonneg Ω 2 u),
    fun x hx θ => ?_⟩
  have hxK := frontier_subset_closure hx
  have hev : v =ᶠ[𝓝 x] u := Filter.mem_of_superset (hU.mem_nhds (hsub hxK)) heq
  have hjet (j : ℕ) : iteratedFDeriv ℝ j v x = iteratedFDeriv ℝ j u x :=
    (hev.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds
  have hs0 (a) : ‖s a x‖ ≤ W := calc
    _ ≤ ‖derivCoord a.1 v x‖ := coord_norm_le _ _
    _ ≤ ‖iteratedFDeriv ℝ 1 v x‖ := derivCoord_norm_le _ _ _
    _ ≤ W := by rw [hjet]; exact jet_le_WInfty hu hxK (by decide)
  have hs1 (a) : ‖fderiv ℝ (s a) x‖ ≤ W := calc
    _ ≤ ‖iteratedFDeriv ℝ 2 v x‖ := slowDerivativeBound v x a.1 a.2 hv.contDiffAt
    _ ≤ W := by rw [hjet]; exact jet_le_WInfty hu hxK (by decide)
  have hbθ (a) : ‖phase Φ a θ‖ ≤ B k := by
    simpa only [norm_iteratedFDeriv_zero] using hphase k 0 (Nat.zero_le k) a θ
  have hsum : ∑ _a : Fin d × Fin m, B k * W ≤ C k * W := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, C]
    rw [mul_assoc (↑(Fintype.card (Fin d × Fin m)) + 1 : ℝ)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (mul_nonneg (hB k).le (smoothW_nonneg Ω 2 u))
  constructor
  · let L (a : Fin d × Fin m) := ContinuousLinearMap.toSpanSingleton ℝ (phase Φ a θ)
    rw [show (fun z => rateHigherPrimitive Φ v (z, θ)) = (fun z => ∑ a, L a (s a z))
      from funext fun z => hsep (z, θ)]
    rw [fderiv_fun_sum (u := Finset.univ) (A := fun a z => L a (s a z))
      (fun a _ => ((L a).contDiff.comp (hs a)).differentiable (by simp) x)]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ => ?_).trans hsum)
    change ‖fderiv ℝ (L a ∘ s a) x‖ ≤ _
    rw [((L a).hasFDerivAt.comp x ((hs a).differentiable (by simp) x).hasFDerivAt).fderiv]
    exact ((L a).opNorm_comp_le _).trans (by
      simp only [L, ContinuousLinearMap.norm_toSpanSingleton]
      exact mul_le_mul (hbθ a) (hs1 a) (norm_nonneg _) (hB k).le)
  · intro j hj
    simp_rw [show (fun y => rateHigherPrimitive Φ v (x, y)) =
      (fun y => ∑ a, s a x • phase Φ a y) from funext fun y => hsep (x, y)]
    rw [iteratedFDeriv_fun_sum_apply (fun a _ =>
      ((phaseSmooth hΦ a).1.const_smul (s a x)).contDiffAt.of_le (by simp))]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ => ?_).trans hsum)
    rw [iteratedFDeriv_const_smul_apply' ((phaseSmooth hΦ a).1.contDiffAt.of_le (by simp)),
      norm_smul, mul_comm]
    exact mul_le_mul (hphase k j hj a θ) (hs0 a) (norm_nonneg _) (hB k).le

end HigherRateAux

public theorem RateHigherPrimitiveData.proof : RateHigherPrimitiveData.Stmt :=
  HigherRateAux.primitiveData

end BoundaryLayers
