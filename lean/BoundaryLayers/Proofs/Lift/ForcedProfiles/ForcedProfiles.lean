/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lift.Solve
public import BoundaryLayers.Statements.Lift.Energy
public import BoundaryLayers.Statements.Lift.Recover
import BoundaryLayers.Proofs.Cell.CylinderFlux.FourierExtension
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! Compact trace and conormal lifts, using inward depth and outward face flux.
SZ17 L565–605, SZ16 L778–832 and L883–1011. The general conormal extension
uses the Cell Fourier construction in place of SZ17 L1629–1650. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology RealInnerProductSpace

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}
private theorem ae_depth : ∀ᵐ z ∂cylinderMeasure d, 0 < z.2 :=
  (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)).2
    (Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioi)
private theorem nearAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point d × ℝ → E} (hf : SmoothNear (cylinder d) f) {z} (hz : 0 ≤ z.2) :
    ContDiffAt ℝ ∞ f z := by
  obtain ⟨U, hU, hsub, hf⟩ := hf
  exact hf.contDiffAt (hU.mem_nhds (hsub hz))
private theorem openEq {E : Type*} {f g : Point d × ℝ → E}
    (h : EqOn f g (cylinder d)) {z} (hz : 0 < z.2) : f =ᶠ[𝓝 z] g :=
  Filter.Eventually.mono ((isOpen_lt continuous_const continuous_snd).mem_nhds
    (show z ∈ {z : Point d × ℝ | 0 < z.2} from hz)) fun _ (hx : 0 < _) => h hx.le
private theorem normLp_ae {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f g : X → E} (h : f =ᵐ[μ] g) : normLp 2 μ f = normLp 2 μ g := by
  simp only [normLp, ← toReal_eLpNorm, eLpNorm_congr_ae h]
private theorem normLp_add {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f g : X → E} (hf : MemLp f 2 μ) :
    normLp 2 μ (f + g) ≤ normLp 2 μ f + normLp 2 μ g := by
  simpa [normLp, exponent] using lpNorm_add_le (g := g) hf (by norm_num : (1 : ℝ≥0∞) ≤ 2)
private theorem multilinear_bound {X E ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] {k : ℕ} (F : X [×k]→L[ℝ] E) (a : ι → X) (c : X → ι → ℝ)
    (expand : ∀ x, (∑ i, c x i • a i) = x)
    (bound : ∀ x i, ‖c x i‖ ≤ ‖x‖) :
    ‖F‖ ≤ ∑ u : Fin k → ι, ‖F (a ∘ u)‖ := by
  classical
  refine F.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
  have he : v = fun j => ∑ i, c (v j) i • a i := funext fun j => (expand (v j)).symm
  calc
    ‖F v‖ = ‖∑ u : Fin k → ι, F (fun j => c (v j) (u j) • a (u j))‖ := by
      apply congrArg norm
      exact (congrArg F he).trans (F.toMultilinearMap.map_sum _)
    _ ≤ ∑ u : Fin k → ι, ‖F (fun j => c (v j) (u j) • a (u j))‖ := norm_sum_le _ _
    _ ≤ (∑ u : Fin k → ι, ‖F (a ∘ u)‖) * ∏ j, ‖v j‖ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [F.map_smul_univ, norm_smul, norm_prod, mul_comm]
      exact mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => bound (v j) (u j))
        (norm_nonneg _)
private theorem word_deriv {X E ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ι → X) (f : X → E) {U : Set X}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (k : ℕ) (u : Fin k → ι) {x} (hx : x ∈ U) :
    List.foldr (fun i g y => fderiv ℝ g y (a i)) f (List.ofFn u) x =
      iteratedFDeriv ℝ k f x (a ∘ u) := by
  induction k generalizing x with
  | zero => simp [iteratedFDeriv_zero_apply]
  | succ k ih =>
    rw [List.ofFn_succ, List.foldr_cons]
    have he : List.foldr (fun i g y => fderiv ℝ g y (a i)) f
        (List.ofFn (fun j => u j.succ)) =ᶠ[𝓝 x]
        fun y => iteratedFDeriv ℝ k f y (a ∘ fun j => u j.succ) :=
      Filter.Eventually.mono (hU.mem_nhds hx) fun _ hy => ih _ hy
    rw [he.fderiv_eq]
    have hd := (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
      (m := k) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _))
    exact (hd.iteratedFDeriv_succ_apply_left' (m := a ∘ u)).symm
private theorem basis_expand (x : Point d) : (∑ i, x i • basis i) = x := by
  simpa [basis, EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x
private theorem cell_fderiv_bound {g : Field d m} (hg : ContDiff ℝ ∞ g)
    {r k : ℕ} {B : ℝ} (hB : CellJetBound r B g) (hk : k ≤ r) (x : Point d) :
    ‖iteratedFDeriv ℝ k g x‖ ≤ (d : ℝ) ^ k * B := by
  have hword (w : List (Fin d)) :
      w.foldr (fun i f y => fderiv ℝ f y (basis i)) g = cellDerivs w g := by
    induction w with
    | nil => rfl
    | cons i w ih => simp only [List.foldr_cons, ih, cellDerivs]; rfl
  refine (multilinear_bound _ basis (fun x i => x i) basis_expand
    (fun x i => PiLp.norm_apply_le x i)).trans ?_
  calc
    _ ≤ ∑ _u : Fin k → Fin d, B := Finset.sum_le_sum fun u _ => by
      rw [← word_deriv basis g isOpen_univ hg.contDiffOn k u (mem_univ x), hword]
      exact hB _ (by simpa) x
    _ = _ := by simp
private def cutoff (t : ℝ) : ℝ := Real.smoothTransition (2 - 2 * t)
private theorem cutoff_smooth : ContDiff ℝ ∞ cutoff := by
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
private theorem cutoff_zero {t : ℝ} (ht : 1 ≤ t) : cutoff t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
private theorem cutoff_deriv_zero {t : ℝ} (ht : 1 ≤ t) : deriv cutoff t = 0 := by
  have h : HasDerivWithinAt cutoff 0 (Ici t) t :=
    (hasDerivWithinAt_const t (Ici t) (0 : ℝ)).congr
      (fun _ hx => cutoff_zero (ht.trans hx)) (cutoff_zero ht)
  rw [← (cutoff_smooth.differentiable (by simp) t).derivWithin
    (uniqueDiffWithinAt_Ici t), h.derivWithin (uniqueDiffWithinAt_Ici t)]
private theorem cutoff_one : cutoff 0 = 1 :=
  Real.smoothTransition.one_of_one_le (by norm_num [cutoff])
private def compactLayer (ψ : ℝ → ℝ) (g : Field d m) : LiftFunction d m :=
  fun z => ψ z.2 • g z.1
private theorem compactLayer_smooth {ψ : ℝ → ℝ} {g : Field d m}
    (hψ : ContDiff ℝ ∞ ψ) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (compactLayer ψ g) :=
  (hψ.comp contDiff_snd).smul (hg.comp contDiff_fst)
private theorem compactLayer_bound {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (D : ℕ → ℝ) (hD : ∀ k, 0 ≤ D k)
    (hψD : ∀ k t, t ∈ Icc 0 1 → ‖iteratedFDeriv ℝ k ψ t‖ ≤ D k)
    {g : Field d m} (hg : ContDiff ℝ ∞ g) {r k : ℕ} {B : ℝ}
    (hgB : ∀ j ≤ r, ∀ θ, ‖iteratedFDeriv ℝ j g θ‖ ≤ B) (hk : k ≤ r)
    {z : Point d × ℝ} (hz : z.2 ∈ Icc 0 1) :
    ‖iteratedFDeriv ℝ k (compactLayer ψ g) z‖ ≤
      (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * D i) * B := by
  let p := ContinuousLinearMap.fst ℝ (Point d) ℝ
  let q := ContinuousLinearMap.snd ℝ (Point d) ℝ
  have hp : ‖p‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ..
  have hq : ‖q‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ..
  refine (norm_iteratedFDeriv_smul_le (hψ.comp q.contDiff) (hg.comp p.contDiff) z
    (n := k) (by simp)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h₁ : ‖iteratedFDeriv ℝ i (ψ ∘ q) z‖ ≤ D i := by
    rw [q.iteratedFDeriv_comp_right hψ z (by simp)]
    exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      simpa [q] using mul_le_mul (hψD i z.2 hz) (pow_le_one₀ (n := i) (norm_nonneg _) hq)
        (by positivity) (hD i))
  have hb := hgB (k - i) ((Nat.sub_le ..).trans hk) z.1
  have h₂ : ‖iteratedFDeriv ℝ (k - i) (g ∘ p) z‖ ≤ B := by
    rw [p.iteratedFDeriv_comp_right hg z (by simp)]
    exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      simpa [p] using mul_le_mul hb (pow_le_one₀ (n := k - i) (norm_nonneg _) hp)
        (by positivity) ((norm_nonneg _).trans hb))
  gcongr
  exact mul_nonneg (Nat.cast_nonneg _) (hD i)
private theorem compactMeasure (d : ℕ) :
    cylinderMeasure d (univ ×ˢ Ioc 0 1) = 1 := by
  rw [cylinderMeasure, Measure.prod_prod, (TorusQuotientMeasure.proof d).2, one_mul,
    Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr Ioc_subset_Ioi_self]
  simp
private theorem compact_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point d × ℝ → E} (hf : ContDiff ℝ ∞ f)
    (hs : ∀ z, 1 ≤ z.2 → f z = 0) (k : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ z, z.1 ∈ cell d → z.2 ∈ Icc 0 1 → ‖iteratedFDeriv ℝ k f z‖ ≤ B) :
    MemLp (iteratedFDeriv ℝ k f) 2 (cylinderMeasure d) ∧
      normLp 2 (cylinderMeasure d) (iteratedFDeriv ℝ k f) ≤ B := by
  let S : Set (Point d × ℝ) := univ ×ˢ Ioc 0 1
  let v := S.indicator (fun _ => B)
  have hm : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Ioc
  have hvol : cylinderMeasure d S = 1 := compactMeasure d
  have hv : MemLp v 2 (cylinderMeasure d) :=
    memLp_indicator_const _ hm _ (Or.inr (by rw [hvol]; exact ENNReal.one_ne_top))
  have hmc : MeasurableSet (cell d) := by
    have he : WithLp.ofLp ⁻¹' (univ.pi fun _ : Fin d => Ico (0 : ℝ) 1) = cell d := by
      ext x; simp [cell]
    rw [← he]
    exact (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage
      (PiLp.continuous_ofLp 2 _).measurable
  have hcell : ∀ᵐ z ∂cylinderMeasure d, z.1 ∈ cell d := by
    apply (Measure.ae_prod_iff_ae_ae (p := fun z : Point d × ℝ => z.1 ∈ cell d)
      (hmc.preimage measurable_fst)).2
    exact (ae_restrict_mem hmc).mono fun _ h => Eventually.of_forall fun _ => h
  have hle : ∀ᵐ z ∂cylinderMeasure d, ‖iteratedFDeriv ℝ k f z‖ ≤ v z := by
    filter_upwards [ae_depth, hcell] with z hz hc
    by_cases h : z.2 ≤ 1
    · rw [show v z = B from indicator_of_mem (show z ∈ S from ⟨mem_univ _, hz, h⟩) _]
      exact hb z hc ⟨hz.le, h⟩
    · have hz' : 1 < z.2 := lt_of_not_ge h
      have he : f =ᶠ[𝓝 z] fun _ => 0 :=
        Filter.Eventually.mono ((isOpen_lt continuous_const continuous_snd).mem_nhds
          (show z ∈ {z : Point d × ℝ | 1 < z.2} from hz')) fun _ (ht : 1 < _) => hs _ ht.le
      have hn : z ∉ S := fun hx => h hx.2.2
      rw [show v z = 0 from indicator_of_notMem hn _, (he.iteratedFDeriv ℝ k).eq_of_nhds]
      simp
  have hc := (hf.continuous_iteratedFDeriv (m := k) (by simp)).aestronglyMeasurable
    (μ := cylinderMeasure d)
  refine ⟨hv.mono' hc hle, ?_⟩
  have he := eLpNorm_mono_ae_real (p := 2) hc hle
  rw [show eLpNorm v 2 (cylinderMeasure d) = ENNReal.ofReal B by
    simp [v, eLpNorm_indicator_const hm.nullMeasurableSet, hvol, ← ofReal_norm,
      Real.norm_of_nonneg hB]] at he
  simpa [normLp, exponent, ← toReal_eLpNorm, hB] using ENNReal.toReal_mono ENNReal.ofReal_ne_top he
private def closedCell (d : ℕ) : Set (Point d) :=
  WithLp.ofLp ⁻¹' (univ.pi fun _ => Icc 0 1)
private theorem compactCell (d : ℕ) : IsCompact (closedCell d) :=
  (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).isCompact_preimage.mpr
    (isCompact_univ_pi fun _ => isCompact_Icc)
private theorem mem_closedCell {θ : Point d} (hθ : θ ∈ cell d) : θ ∈ closedCell d :=
  mem_univ_pi.mpr fun i => Ico_subset_Icc_self (hθ i)
private theorem compact_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point d × ℝ → E} (hf : ContDiff ℝ ∞ f) (hs : ∀ z, 1 ≤ z.2 → f z = 0) (k : ℕ) :
    MemLp (iteratedFDeriv ℝ k f) 2 (cylinderMeasure d) := by
  obtain ⟨b, hb⟩ := ((compactCell d).prod isCompact_Icc).exists_bound_of_continuousOn
    (hf.continuous_iteratedFDeriv (m := k) (by simp)).continuousOn
  exact (compact_norm hf hs k (le_max_left 0 b) fun z hx hz =>
    (hb z ⟨mem_closedCell hx, hz⟩).trans (le_max_right 0 b)).1
private theorem smoothRow {u : Point d × ℝ → Value m} (hs : ContDiff ℝ ∞ u)
    (hp : ∀ t, Periodic (fun θ => u (θ, t))) (hz : ∀ z, 1 ≤ z.2 → u z = 0) :
    SmoothNear (cylinder d) u ∧ (∀ t ≥ 0, Periodic (fun θ => u (θ, t))) ∧
      ∀ j, MemLp (iteratedFDeriv ℝ j u) 2 (cylinderMeasure d) :=
  ⟨⟨univ, isOpen_univ, subset_univ _, hs.contDiffOn⟩, fun t _ => hp t, compact_mem hs hz⟩
private theorem direction_smooth {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E}
    (hf : ContDiff ℝ ∞ f) (a : X) : ContDiff ℝ ∞ (fun x => fderiv ℝ f x a) :=
  (ContinuousLinearMap.apply ℝ E a).contDiff.comp (hf.fderiv_right (by simp))
private theorem direction_periodic {g : Field d m} (hg : Periodic g) (a : Point d) :
    Periodic (fun x => fderiv ℝ g x a) := by
  intro x z
  change fderiv ℝ g (x + lattice z) a = _
  rw [← fderiv_comp_add_right (f := g) (lattice z)]
  exact congrArg (fun f : Field d m => fderiv ℝ f x a) (funext fun y => hg y z)
private theorem cutoff_deriv_smooth : ContDiff ℝ ∞ (deriv cutoff) := by
  simpa only [fderiv_apply_one_eq_deriv] using direction_smooth cutoff_smooth (1 : ℝ)
private theorem cutoff_bounds : ∃ D : ℕ → ℝ, (∀ j, 0 ≤ D j) ∧
    ∀ j t, t ∈ Icc 0 1 →
      ‖iteratedFDeriv ℝ j cutoff t‖ ≤ D j ∧ ‖iteratedFDeriv ℝ j (deriv cutoff) t‖ ≤ D j := by
  have h (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (j : ℕ) :
      ∃ b, ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ j f t‖ ≤ b :=
    isCompact_Icc.exists_bound_of_continuousOn
      (hf.continuous_iteratedFDeriv (by simp)).continuousOn
  choose a ha using h cutoff cutoff_smooth
  choose b hb using h (deriv cutoff) cutoff_deriv_smooth
  exact ⟨fun j => max 0 (max (a j) (b j)), fun _ => le_max_left .., fun j t ht =>
    ⟨(ha j t ht).trans ((le_max_left ..).trans (le_max_right ..)),
      (hb j t ht).trans ((le_max_right ..).trans (le_max_right ..))⟩⟩
private theorem inner_basis (v : Point d) (i : Fin d) : inner ℝ v (basis i) = v i := by
  simp [basis, EuclideanSpace.inner_single_right]
private theorem dot_coords (n v : Point d) : (∑ i, n i * v i) = inner ℝ n v := by
  conv_rhs => rw [← basis_expand v]
  simp [inner_sum, inner_smul_right, inner_basis, mul_comm]
private theorem inner_tangent (n : Point d) (i j : Fin d) :
    inner ℝ n (tangent n i j) = 0 := by
  simp [tangent, inner_sub_right, inner_smul_right, inner_basis, mul_comm]
private theorem contract_deriv (n v : Point d) (g : LiftFunction d m) (z : Point d × ℝ) :
    (∑ i, v i • liftDeriv n i g z) = fderiv ℝ g z (project n v, -inner ℝ n v) := by
  simp only [liftDeriv, ← map_smul, ← map_sum]
  congr 1
  apply Prod.ext
  · change (∑ i, (v i • (project n (basis i), -n i))).1 = project n v
    simp [Prod.fst_sum, project, smul_sub, smul_smul, inner_basis, Finset.sum_sub_distrib,
      basis_expand, ← Finset.sum_smul, mul_comm, dot_coords]
  · change (∑ i, (v i • (project n (basis i), -n i))).2 = -inner ℝ n v
    rw [Prod.snd_sum]
    change (∑ i, v i * -n i) = _
    simp only [mul_neg, Finset.sum_neg_distrib]
    rw [dot_coords, real_inner_comm v n]
private theorem compact_deriv {ψ : ℝ → ℝ} {g : Field d m}
    (hψ : Differentiable ℝ ψ) (hg : Differentiable ℝ g) (z : Point d × ℝ)
    (a : Point d × ℝ) :
    fderiv ℝ (compactLayer ψ g) z a =
      (deriv ψ z.2 * a.2) • g z.1 + ψ z.2 • fderiv ℝ g z.1 a.1 := by
  have hp := (hg z.1).hasFDerivAt.comp z (ContinuousLinearMap.fst ℝ (Point d) ℝ).hasFDerivAt
  have hq := (hψ z.2).hasDerivAt.hasFDerivAt.comp z
    (ContinuousLinearMap.snd ℝ (Point d) ℝ).hasFDerivAt
  change fderiv ℝ ((ψ ∘ (Prod.snd : Point d × ℝ → ℝ)) •
    (g ∘ (Prod.fst : Point d × ℝ → Point d))) z a = _
  rw [(hq.smul hp).fderiv]
  simp [mul_comm, add_comm]
private theorem norm_tangent (n : Point d) (hn : ‖n‖ = 1) (i j : Fin d) :
    ‖tangent n i j‖ ≤ 2 := by
  have h i := (PiLp.norm_apply_le n i).trans_eq hn
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_smul, basis, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one]
  linarith [h i, h j]
private theorem norm_direction {n : Point d} (hn : ‖n‖ = 1) (i : Fin d) :
    ‖(project n (basis i), -n i)‖ ≤ 2 := by
  have hi := (PiLp.norm_apply_le n i).trans_eq hn
  rw [Prod.norm_def, max_le_iff, norm_neg]
  refine ⟨(norm_sub_le _ _).trans ?_, hi.trans (by norm_num)⟩
  rw [inner_basis, norm_smul, hn, mul_one]
  have hb : ‖basis i‖ = 1 := by simp [basis, EuclideanSpace.single, PiLp.norm_single]
  linarith
private theorem fderiv_scalar_vector {g : Field d m} {ψ : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hψ : ContDiff ℝ ∞ ψ) (v : Point d) (n : Point d)
    (z : Point d × ℝ) :
    (∑ i, liftDeriv n i (v i • compactLayer ψ g) z) =
      fderiv ℝ (compactLayer ψ g) z (project n v, -inner ℝ n v) := by
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (contract_deriv n v _ z)
  simp [liftDeriv, fderiv_const_smul ((compactLayer_smooth hψ hg).differentiable (by simp) z)]

/-- The compact solenoidal realization of the tangential datum in SZ16 L783–788,
with the unit-depth estimate used in L903–934. -/
public theorem LiftTangentExtension.proof : LiftTangentExtension.Stmt := by
  intro d m
  obtain ⟨D, hD, hψ⟩ := cutoff_bounds
  let L := fun k => ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * D i
  have hL k : 0 ≤ L k := Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hD i)
  refine ⟨fun r => 1 + ∑ _i : Fin d, ∑ k : Fin (r + 1),
    ∑ _p : Fin d × Fin d, (4 * L k * ((d : ℝ) + 1) ^ (r + 1)), fun r => ?_, ?_⟩
  · exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun _ _ => by have := hL k; positivity)
  intro n hn f hf
  let T := fun p : Fin d × Fin d => tangent n p.1 p.2
  let H := fun p : Fin d × Fin d => fun θ => fderiv ℝ (f p.1 p.2) θ (T p)
  let U := fun p => compactLayer cutoff (H p)
  let V := fun p : Fin d × Fin d => compactLayer (deriv cutoff) (f p.1 p.2)
  let E := fun (i : Fin d) p => n i • U p + T p i • V p
  let Z := fun (i : Fin d) z => ∑ p, E i p z
  have hH p : ContDiff ℝ ∞ (H p) := direction_smooth (hf p.1 p.2).1 _
  have hU p : ContDiff ℝ ∞ (U p) := compactLayer_smooth cutoff_smooth (hH p)
  have hV p : ContDiff ℝ ∞ (V p) := compactLayer_smooth cutoff_deriv_smooth (hf p.1 p.2).1
  have hE i p : ContDiff ℝ ∞ (E i p) := ((hU p).const_smul (n i)).add ((hV p).const_smul (T p i))
  have hZ i : ContDiff ℝ ∞ (Z i) := by
    simpa only [Z, Finset.sum_apply] using ContDiff.sum (s := Finset.univ) (fun p _ => hE i p)
  have hz i z (ht : 1 ≤ z.2) : Z i z = 0 := by
    simp [Z, E, U, V, compactLayer, cutoff_zero ht, cutoff_deriv_zero ht]
  refine ⟨Z, fun i => smoothRow (hZ i) (fun t θ a => ?_) (hz i),
    fun i θ t ht => hz i (θ,t) ht, ?_, ?_, ?_⟩
  · have hp (p : Fin d × Fin d) := direction_periodic (hf p.1 p.2).2 (T p) θ a
    simp [Z, E, U, V, compactLayer, H, hp, fun p : Fin d × Fin d => (hf p.1 p.2).2 θ a]
  · intro θ t _
    simp only [Z, liftDeriv, fderiv_fun_sum (fun p _ => (hE _ p).differentiable (by simp) _),
      sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun p _ => ?_
    change (∑ i, liftDeriv n i (E i p) (θ, t)) = 0
    have ha i : liftDeriv n i (E i p) (θ,t) =
        liftDeriv n i (n i • U p) (θ,t) + liftDeriv n i (T p i • V p) (θ,t) := by
      unfold liftDeriv
      change fderiv ℝ (n i • U p + T p i • V p) _ _ = _
      have h₁ : DifferentiableAt ℝ (n i • U p) (θ,t) :=
        ((hU p).const_smul (n i)).differentiable (by simp) _
      have h₂ : DifferentiableAt ℝ (T p i • V p) (θ,t) :=
        ((hV p).const_smul (T p i)).differentiable (by simp) _
      rw [fderiv_add h₁ h₂]
      rfl
    simp only [ha, Finset.sum_add_distrib, U, V]
    rw [fderiv_scalar_vector (hH p) cutoff_smooth, fderiv_scalar_vector (hf p.1 p.2).1
      cutoff_deriv_smooth]
    have hnn : inner ℝ n n = 1 := by simp [hn]
    have hnT : inner ℝ n (T p) = 0 := inner_tangent n p.1 p.2
    rw [show project n n = 0 by simp [project, hn],
      show project n (T p) = T p by simp [project, hnT], hnn, hnT]
    rw [compact_deriv (cutoff_smooth.differentiable (by simp)) ((hH p).differentiable (by simp)),
      compact_deriv (cutoff_deriv_smooth.differentiable (by simp))
        ((hf p.1 p.2).1.differentiable (by simp))]
    simp [H, neg_smul]
  · intro θ
    have hcut : deriv cutoff 0 = 0 := by
      have he : cutoff =ᶠ[𝓝 (0 : ℝ)] fun _ => 1 :=
        Filter.Eventually.mono (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
          fun t ht => Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - 2 * t)
      rw [he.deriv_eq, deriv_const]
    simp only [Z, Finset.smul_sum]
    rw [Finset.sum_comm]
    have hs (p : Fin d × Fin d) : (∑ i, n i • E i p (θ, 0)) = H p θ := by
      change (∑ i, n i • (n i • (cutoff 0 • H p θ) +
        T p i • (deriv cutoff 0 • f p.1 p.2 θ))) = _
      have he i : n i • (n i • (cutoff 0 • H p θ) +
          T p i • (deriv cutoff 0 • f p.1 p.2 θ)) = (n i * n i) • H p θ := by
        rw [cutoff_one, hcut]
        simp only [one_smul, zero_smul, smul_zero, add_zero, smul_smul]
      rw [Finset.sum_congr rfl (fun i _ => he i), ← Finset.sum_smul, dot_coords]
      simp [hn]
    simp [hs, H, T, liftTangentDatum, Fintype.sum_prod_type]
  · intro r B hB
    have hB₀ : 0 ≤ B := by
      have hd : Nonempty (Fin d) := by
        by_contra! h
        have he : n = 0 := PiLp.ext fun i => isEmptyElim i
        simp [he] at hn
      obtain ⟨i⟩ := hd
      exact (norm_nonneg _).trans (hB i i [] (by simp) 0)
    let P := ((d : ℝ) + 1) ^ (r + 1)
    have hb (p : Fin d × Fin d) j (hj : j ≤ r + 1) θ :
        ‖iteratedFDeriv ℝ j (f p.1 p.2) θ‖ ≤ P * B := by
      refine (cell_fderiv_bound (hf p.1 p.2).1 (hB p.1 p.2) hj θ).trans ?_
      exact mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _).trans
          (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) d]) hj)) hB₀
    have hh p j (hj : j ≤ r) θ : ‖iteratedFDeriv ℝ j (H p) θ‖ ≤ 2 * (P * B) := by
      have hd : ContDiffAt ℝ ∞ (fderiv ℝ (f p.1 p.2)) θ :=
        ((hf p.1 p.2).1.fderiv_right (show (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω) by simp)).contDiffAt
      refine (norm_iteratedFDeriv_clm_apply_const (c := T p) hd (by simp)).trans ?_
      rw [norm_iteratedFDeriv_fderiv]
      exact mul_le_mul (norm_tangent n hn p.1 p.2) (hb p _ (Nat.succ_le_succ hj) θ)
        (norm_nonneg _) (by norm_num)
    have he i (k : Fin (r + 1)) p z (ht : z.2 ∈ Icc 0 1) :
        ‖iteratedFDeriv ℝ k (E i p) z‖ ≤ (4 * L k * P) * B := by
      have hu := compactLayer_bound cutoff_smooth D hD (fun j t h => (hψ j t h).1)
        (hH p) (hh p) (Nat.le_of_lt_succ k.isLt) ht
      have hv := compactLayer_bound cutoff_deriv_smooth D hD (fun j t h => (hψ j t h).2)
        (hf p.1 p.2).1 (fun j hj => hb p j (hj.trans (Nat.le_succ _)))
        (Nat.le_of_lt_succ k.isLt) ht
      rw [show iteratedFDeriv ℝ k (E i p) z =
          n i • iteratedFDeriv ℝ k (U p) z + T p i • iteratedFDeriv ℝ k (V p) z by
        have hU' : ContDiffAt ℝ (k.val : ℕ∞ω) (U p) z := (hU p).contDiffAt.of_le (by simp)
        have hV' : ContDiffAt ℝ (k.val : ℕ∞ω) (V p) z := (hV p).contDiffAt.of_le (by simp)
        change iteratedFDeriv ℝ k.val (n i • U p + T p i • V p) z = _
        have h₁ : ContDiffAt ℝ (k.val : ℕ∞ω) (n i • U p) z := hU'.const_smul (n i)
        have h₂ : ContDiffAt ℝ (k.val : ℕ∞ω) (T p i • V p) z := hV'.const_smul (T p i)
        rw [iteratedFDeriv_add_apply h₁ h₂,
          iteratedFDeriv_const_smul_apply hU', iteratedFDeriv_const_smul_apply hV']]
      refine (norm_add_le ..).trans ?_
      simp only [norm_smul]
      calc
        _ ≤ 1 * (L k * (2 * (P * B))) + 2 * (L k * (P * B)) :=
          add_le_add (mul_le_mul ((PiLp.norm_apply_le n i).trans_eq hn) hu (norm_nonneg _) zero_le_one)
            (mul_le_mul ((PiLp.norm_apply_le (T p) i).trans (norm_tangent n hn p.1 p.2)) hv
              (norm_nonneg _) (by norm_num))
        _ = _ := by ring
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun (k : Fin (r + 1)) _ =>
      (compact_norm (hZ i) (hz i) k (B := (∑ _p : Fin d × Fin d, 4 * L k * P) * B)
        (mul_nonneg (Finset.sum_nonneg fun _ _ => by have := hL k; positivity) hB₀)
        (fun z _ ht => ?_)).2).trans ?_
    · rw [iteratedFDeriv_fun_sum_apply fun p _ => ((hE i p).of_le (by simp)).contDiffAt,
        Finset.sum_mul]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => he i k p z ht)
    · simp only [← Finset.sum_mul, add_mul, one_mul]
      exact le_add_of_nonneg_left hB₀
private theorem flux_zero : LiftFluxData (0 : Fin d → LiftFunction d m) :=
  fun _ => smoothRow contDiff_const (fun _ _ _ => rfl) (fun _ _ => rfl)
private theorem fluxJet_nonneg (F : Fin d → LiftFunction d m) (r : ℕ) : 0 ≤ liftFluxJet F r :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => lpNorm_nonneg
private theorem fluxJet_zero (r : ℕ) : liftFluxJet (0 : Fin d → LiftFunction d m) r = 0 := by
  simp [liftFluxJet, iteratedFDeriv_zero, normLp]
private theorem smooth_sub {f g : LiftFunction d m}
    (hf : SmoothNear (cylinder d) f) (hg : SmoothNear (cylinder d) g) :
    SmoothNear (cylinder d) (f - g) := by
  obtain ⟨U, hU, hsU, hf⟩ := hf
  obtain ⟨V, hV, hsV, hg⟩ := hg
  exact ⟨U ∩ V, hU.inter hV, fun _ h => ⟨hsU h, hsV h⟩,
    (hf.mono inter_subset_left).sub (hg.mono inter_subset_right)⟩
private theorem flux_sub {F G : Fin d → LiftFunction d m}
    (hF : LiftFluxData F) (hG : LiftFluxData G) (r : ℕ) :
    LiftFluxData (F - G) ∧ liftFluxJet (F - G) r ≤ liftFluxJet F r + liftFluxJet G r := by
  have he i k : iteratedFDeriv ℝ k ((F - G) i) =ᵐ[cylinderMeasure d]
      iteratedFDeriv ℝ k (F i) - iteratedFDeriv ℝ k (G i) :=
    ae_depth.mono fun z hz => iteratedFDeriv_sub_apply
      ((nearAt (hF i).1 hz.le).of_le (by simp)) ((nearAt (hG i).1 hz.le).of_le (by simp))
  refine ⟨fun i => ⟨smooth_sub (hF i).1 (hG i).1,
    fun t ht x a => by simp only [Pi.sub_apply, (hF i).2.1 t ht x a, (hG i).2.1 t ht x a],
    fun k => (((hF i).2.2 k).sub ((hG i).2.2 k)).ae_eq (he i k).symm⟩, ?_⟩
  simp only [liftFluxJet, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
  rw [normLp_ae (he i k)]
  simpa [normLp, exponent] using lpNorm_sub_le ((hF i).2.2 k) (g := iteratedFDeriv ℝ k (G i))
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
private theorem flux_add {F G : Fin d → LiftFunction d m}
    (hF : LiftFluxData F) (hG : LiftFluxData G) : LiftFluxData (F + G) := by
  convert (flux_sub hF (flux_sub flux_zero hG 0).1 0).1 using 1
  simp
private theorem stack_mem {F : Fin d → LiftFunction d m} (hF : LiftFluxData F) :
    MemLp (liftStack F) 2 (cylinderMeasure d) := by
  apply memLp_piLp_iff.mpr
  rintro ⟨i, α⟩
  exact (memLp_piLp_iff.mp (by
    simpa [iteratedFDeriv_zero_eq_comp, Function.comp_def] using
      ((hF i).2.2 0).continuousLinearMap_comp
        (continuousMultilinearCurryFin0 ℝ (Point d × ℝ) (Value m)).toContinuousLinearEquiv.toContinuousLinearMap :
      MemLp (F i) 2 (cylinderMeasure d))) α
private def liftRow (i : Fin d) : Vec (Fin d × Fin m) →L[ℝ] Value m :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun α => EuclideanSpace.proj (i, α))
private theorem row_eq (i : Fin d) (F : Fin d → LiftFunction d m) : liftRow i ∘ liftStack F = F i := by
  funext z
  exact PiLp.ext fun α => rfl
private theorem stack_near {F : Fin d → LiftFunction d m} (hF : LiftFluxData F) :
    SmoothNear (cylinder d) (liftStack F) := by
  choose U hU hc h using fun i => (hF i).1
  let S := ⋂ i, U i
  have hS : IsOpen S := isOpen_iInter_of_finite hU
  refine ⟨S, hS, fun z hz => mem_iInter.mpr fun i => hc i hz, ?_⟩
  apply contDiffOn_piLp'
  intro p
  exact (contDiffOn_piLp 2).mp ((h p.1).mono (iInter_subset U p.1)) p.2
private theorem axes_expand (z : Point d × ℝ) :
    (∑ i : Option (Fin d), i.elim z.2 (fun j => z.1 j) • liftAxis i) = z := by
  rw [Fintype.sum_option]
  apply Prod.ext
  · simp [liftAxis, Prod.fst_sum, basis_expand]
  · simp [liftAxis, Prod.snd_sum]
private theorem fluxJet_weak {F : Fin d → LiftFunction d m} (hF : LiftFluxData F)
    (K : List (Option (Fin d)) → LiftLp d m)
    (hK : ∀ w, liftDerivs w (liftStack F) =ᵐ[cylinderMeasure d] ⇑(K w))
    {r : ℕ} {B : ℝ} (hb : ∀ w, w.length ≤ r → ‖K w‖ ≤ B) :
    liftFluxJet F r ≤ (∑ i : Fin d, ∑ k : Fin (r + 1),
      ∑ _u : Fin k.val → Option (Fin d), ‖liftRow (m := m) i‖) * B := by
  obtain ⟨U, hU, hsub, hUdiff⟩ := stack_near hF
  have hword (w : List (Option (Fin d))) :
      w.foldr (fun i f y => fderiv ℝ f y (liftAxis i)) (liftStack F) = liftDerivs w (liftStack F) := by
    induction w with
    | nil => rfl
    | cons i w ih => rw [List.foldr_cons, ih]; rfl
  simp only [liftFluxJet, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
  let g := fun u : Fin k.val → Option (Fin d) => fun z => ‖liftRow (m := m) i‖ * ‖K (List.ofFn u) z‖
  have hg u : MemLp (g u) 2 (cylinderMeasure d) := (Lp.memLp _).norm.const_mul _
  have hsum := memLp_finsetSum Finset.univ (fun u _ => hg u)
  have he : ∀ᵐ z ∂cylinderMeasure d, ‖iteratedFDeriv ℝ k.val (F i) z‖ ≤ ∑ u, g u z := by
    have hall := ae_all_iff.mpr (fun u : Fin k.val → Option (Fin d) => hK (List.ofFn u))
    filter_upwards [ae_depth, hall] with z hz hu
    have hAt := hUdiff.contDiffAt (hU.mem_nhds (hsub hz.le))
    rw [← row_eq i F, ← Finset.mul_sum]
    refine ((liftRow i).norm_iteratedFDeriv_comp_left hAt (by simp)).trans
      (mul_le_mul_of_nonneg_left ((multilinear_bound _ liftAxis
        (fun z (i : Option (Fin d)) => i.elim z.2 (fun j => z.1 j)) axes_expand
        (fun z i => by cases i with
          | none => exact norm_snd_le _
          | some j => exact (PiLp.norm_apply_le z.1 j).trans (norm_fst_le _))).trans ?_)
        (norm_nonneg _))
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← word_deriv liftAxis _ hU hUdiff _ u (hsub hz.le), hword, hu u]
  have hm := eLpNorm_mono_ae_real (p := 2) ((hF i).2.2 k).aestronglyMeasurable he
  calc
    _ ≤ lpNorm (fun z => ∑ u, g u z) 2 (cylinderMeasure d) := by
      simpa [normLp, exponent, toReal_eLpNorm] using ENNReal.toReal_mono hsum.eLpNorm_ne_top hm
    _ ≤ ∑ u, lpNorm (g u) 2 (cylinderMeasure d) := by
      rw [show (fun z => ∑ u, g u z) = ∑ u, g u from funext fun z => (Finset.sum_apply z _ _).symm]
      exact lpNorm_sum_le (s := Finset.univ) (fun u _ => hg u)
        (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    _ ≤ _ := by
      refine Finset.sum_le_sum fun u _ => ?_
      have hu := hb (List.ofFn u) (by simpa using Nat.le_of_lt_succ k.isLt)
      change lpNorm (‖liftRow (m := m) i‖ • fun z => ‖K (List.ofFn u) z‖)
        2 (cylinderMeasure d) ≤ _
      rw [lpNorm_const_smul]
      change ‖‖liftRow (m := m) i‖‖ * lpNorm (fun z => ‖K (List.ofFn u) z‖) _ _ ≤ _
      rw [Real.norm_of_nonneg (norm_nonneg _), lpNorm_norm (Lp.aestronglyMeasurable _)]
      exact mul_le_mul_of_nonneg_left hu (norm_nonneg _)
private theorem liftDir_smooth {v : LiftFunction d m} (hv : ContDiff ℝ ∞ v)
    (n : Point d) (i : Fin d) : ContDiff ℝ ∞ (liftDeriv n i v) := direction_smooth hv _
private theorem liftDir_near {v : LiftFunction d m} (hv : SmoothNear (cylinder d) v)
    (n : Point d) (i : Fin d) : SmoothNear (cylinder d) (liftDeriv n i v) := by
  obtain ⟨U, hU, hsub, hv⟩ := hv
  exact ⟨U, hU, hsub, (ContinuousLinearMap.apply ℝ (Value m) _).contDiff.comp_contDiffOn
    (hv.fderiv_of_isOpen hU (by simp))⟩
private theorem liftDir_periodic {v : LiftFunction d m} (h : ∀ t, Periodic (fun θ => v (θ,t)))
    (n : Point d) (i : Fin d) (t : ℝ) : Periodic (fun θ => liftDeriv n i v (θ,t)) := by
  intro θ a
  change fderiv ℝ v (θ + lattice a,t) _ = _
  have he (z : Point d × ℝ) : z + (lattice a, 0) = (z.1 + lattice a, z.2) :=
    Prod.ext rfl (add_zero _)
  rw [← he (θ,t), ← fderiv_comp_add_right (f := v), show (fun z => v (z + (lattice a,0))) = v from
    funext fun z => by rw [he]; exact h z.2 z.1 a]
  rfl
private theorem shiftedJet {A : Coeff d m} {M : ℝ} {r : ℕ}
    (hA : SmoothCoefficients A) (hM : CoefficientBound r M A) {n : Point d} (hn : ‖n‖ = 1)
    (i j : Fin d) (α β : Fin m) (k : ℕ) (hk : k ≤ r) (z : Point d × ℝ) :
    ‖iteratedFDeriv ℝ k (fun z : Point d × ℝ => A (z.1 - z.2 • n) i j α β) z‖ ≤
      M * 2 ^ k := by
  let a := fun x => A x i j α β
  let L : Point d × ℝ →L[ℝ] Point d := ContinuousLinearMap.fst ℝ _ _ -
    (ContinuousLinearMap.toSpanSingleton ℝ n).comp (ContinuousLinearMap.snd ℝ _ _)
  have hL : ‖L‖ ≤ 2 := L.opNorm_le_bound (by norm_num) fun v => by
    change ‖v.1 - v.2 • n‖ ≤ 2 * ‖v‖
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, hn, mul_one, two_mul]
    exact add_le_add (norm_fst_le _) (norm_snd_le _)
  change ‖iteratedFDeriv ℝ k (a ∘ L) z‖ ≤ _
  rw [L.iteratedFDeriv_comp_right (hA.2 i j α β) z (by simp)]
  obtain ⟨y, hy, b, he⟩ := TorusCellRepresentative.proof d (L z)
  rw [he, ← iteratedFDeriv_comp_add_right (f := a) k (lattice b),
    show (fun x => a (x + lattice b)) = a from funext fun x =>
      congrArg (fun T : Tensor d m => T i j α β) (hA.1 x b)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h := hM k hk y hy i j α β
  exact mul_le_mul h (pow_le_pow_left₀ (norm_nonneg _) hL _) (by positivity) ((norm_nonneg _).trans h)
private def entryMap (α β : Fin m) : Value m →L[ℝ] Value m :=
  (EuclideanSpace.proj β).smulRight (basis α)
private theorem entryMap_norm (α β : Fin m) : ‖entryMap α β‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  change ‖v β • basis α‖ ≤ _
  simpa [norm_smul, basis, EuclideanSpace.single, PiLp.norm_single] using PiLp.norm_apply_le v β
private theorem flux_expansion (A : Coeff d m) (n : Point d) (v : LiftFunction d m)
    (i : Fin d) (z : Point d × ℝ) : liftFlux A n v i z =
      ∑ α, ∑ j, ∑ β, A (z.1 - z.2 • n) i j α β • entryMap α β (liftDeriv n j v z) := by
  rw [← basis_expand (liftFlux A n v i z)]
  simp only [liftFlux, vec, WithLp.ofLp_toLp, Finset.sum_smul]
  simp [entryMap, smul_smul]
private theorem trace_bounds (d m r : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C ≥ 0, ∀ (A : Coeff d m) (n : Point d) (g : Field d m), SmoothCoefficients A →
      CoefficientBound r M A → ‖n‖ = 1 → TorusSmooth g →
      LiftClass n (compactLayer cutoff g) ∧ LiftFluxData (liftFlux A n (compactLayer cutoff g)) ∧
      ∀ B, CellJetBound (r + 1) B g →
        liftGradJet n (compactLayer cutoff g) r + liftFluxJet (liftFlux A n (compactLayer cutoff g)) r ≤ C * B := by
  obtain ⟨D, hD, hψ⟩ := cutoff_bounds
  let L := fun k => ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * D i
  have hL k : 0 ≤ L k := Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hD i)
  let P := ((d : ℝ) + 1) ^ (r + 1)
  let J := fun k => 2 * L (k + 1) * P
  let Q := fun k => ∑ a ∈ Finset.range (k + 1), (k.choose a : ℝ) * (M * 2 ^ a) * J (k - a)
  have hJ k : 0 ≤ J k := by have := hL (k + 1); positivity
  have hQ k : 0 ≤ Q k := Finset.sum_nonneg fun a _ => by have := hJ (k-a); positivity
  refine ⟨(∑ _i : Fin d, ∑ k : Fin (r+1), J k) +
    (∑ _i : Fin d, ∑ k : Fin (r+1), ∑ _α : Fin m, ∑ _j : Fin d, ∑ _β : Fin m, Q k),
    add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun k _ => hJ k)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun k _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hQ k), ?_⟩
  intro A n g hA hAM hn hg
  let v := compactLayer cutoff g
  have hv : ContDiff ℝ ∞ v := compactLayer_smooth cutoff_smooth hg.1
  have hd i : ContDiff ℝ ∞ (liftDeriv n i v) := liftDir_smooth hv n i
  have hp t : Periodic (fun θ => v (θ,t)) := fun θ b => by simp [v, compactLayer, hg.2 θ b]
  have hz i z (ht : 1 ≤ z.2) : liftDeriv n i v z = 0 := by
    unfold liftDeriv
    rw [compact_deriv (cutoff_smooth.differentiable (by simp)) (hg.1.differentiable (by simp))]
    simp [cutoff_zero ht, cutoff_deriv_zero ht]
  let a := fun i j α β (z : Point d × ℝ) => A (z.1 - z.2 • n) i j α β
  have ha i j α β : ContDiff ℝ ∞ (a i j α β) :=
    (hA.2 i j α β).comp (contDiff_fst.sub (contDiff_snd.smul contDiff_const))
  let F := fun i α j β z => a i j α β z • entryMap α β (liftDeriv n j v z)
  have hF i α j β : ContDiff ℝ ∞ (F i α j β) :=
    (ha i j α β).smul ((entryMap α β).contDiff.comp (hd j))
  have he i : liftFlux A n v i = fun z => ∑ α, ∑ j, ∑ β, F i α j β z :=
    funext (flux_expansion A n v i)
  have hs i : ContDiff ℝ ∞ (liftFlux A n v i) := by
    rw [he]
    simpa only [Finset.sum_apply] using ContDiff.sum (s := Finset.univ) (fun α _ =>
      ContDiff.sum (s := Finset.univ) (fun j _ => ContDiff.sum (s := Finset.univ) (fun β _ => hF i α j β)))
  have hzp i z (ht : 1 ≤ z.2) : liftFlux A n v i z = 0 := by ext α; simp [liftFlux, hz _ z ht, vec]
  have hds i := smoothRow (hd i) (liftDir_periodic hp n i) (hz i)
  refine ⟨⟨⟨univ, isOpen_univ, subset_univ _, hv.contDiffOn⟩, fun t _ => hp t,
    fun i => (hds i).2.2⟩, fun i => smoothRow (hs i) (fun t θ b => ?_) (hzp i), ?_⟩
  · have hat : A (θ + lattice b - t • n) = A (θ - t • n) := by
      rw [show θ + lattice b - t • n = θ - t • n + lattice b by abel, hA.1]
    have hdt j : liftDeriv n j v (θ + lattice b,t) = liftDeriv n j v (θ,t) :=
      liftDir_periodic hp n j t θ b
    change liftFlux A n v i (θ + lattice b,t) = liftFlux A n v i (θ,t)
    simp only [liftFlux, hat, hdt]
  intro B hB
  have hB₀ := (norm_nonneg _).trans (hB [] (by simp) 0)
  have hb k (hk : k ≤ r + 1) θ : ‖iteratedFDeriv ℝ k g θ‖ ≤ P * B :=
    (cell_fderiv_bound hg.1 hB hk θ).trans (mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _).trans
        (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) d]) hk)) hB₀)
  have hj i k (hk : k ≤ r) z (ht : z.2 ∈ Icc 0 1) :
      ‖iteratedFDeriv ℝ k (liftDeriv n i v) z‖ ≤ J k * B := by
    have hv' : ContDiff ℝ ∞ (fderiv ℝ v) := hv.fderiv_right (by simp)
    refine (norm_iteratedFDeriv_clm_apply_const (c := (project n (basis i), -n i))
      hv'.contDiffAt (by simp)).trans ?_
    rw [norm_iteratedFDeriv_fderiv]
    calc
      _ ≤ 2 * (L (k+1) * (P * B)) := mul_le_mul (norm_direction hn i)
        (compactLayer_bound cutoff_smooth D hD (fun k t ht => (hψ k t ht).1)
          hg.1 hb (Nat.succ_le_succ hk) ht) (norm_nonneg _) (by norm_num)
      _ = _ := by dsimp [J]; ring
  have hq i α j β k (hk : k ≤ r) z (ht : z.2 ∈ Icc 0 1) :
      ‖iteratedFDeriv ℝ k (F i α j β) z‖ ≤ Q k * B := by
    refine (norm_iteratedFDeriv_smul_le (ha i j α β) ((entryMap α β).contDiff.comp (hd j))
      z (n := k) (by simp)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun b hb => ?_
    have hh : ‖iteratedFDeriv ℝ (k-b) (entryMap α β ∘ liftDeriv n j v) z‖ ≤ J (k-b) * B := by
      refine ((entryMap α β).norm_iteratedFDeriv_comp_left (hd j).contDiffAt (by simp)).trans ?_
      have hh' := hj j (k-b) ((Nat.sub_le ..).trans hk) z ht
      simpa only [one_mul] using mul_le_mul (entryMap_norm α β) hh'
        (norm_nonneg _) zero_le_one
    rw [mul_assoc (↑(k.choose b) * (M * 2 ^ b)) (J (k-b)) B]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (shiftedJet hA hAM hn i j α β b ((Nat.le_of_lt_succ (Finset.mem_range.mp hb)).trans hk) z) (Nat.cast_nonneg _))
      hh (norm_nonneg _) (by positivity)
  simp only [add_mul, Finset.sum_mul, liftGradJet, liftFluxJet]
  refine add_le_add (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun (k : Fin (r + 1)) _ =>
    (compact_norm (hd i) (hz i) k (mul_nonneg (hJ k) hB₀)
      (fun z _ ht => hj i k (Nat.le_of_lt_succ k.isLt) z ht)).2) ?_
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun (k : Fin (r + 1)) _ => ?_
  refine (compact_norm (hs i) (hzp i) k
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (hQ k) hB₀) (fun z _ ht => ?_)).2
  rw [he, iteratedFDeriv_fun_sum_apply fun α _ =>
    (ContDiff.sum (s := Finset.univ) fun j _ => ContDiff.sum (s := Finset.univ)
      fun β _ => ((hF i α j β).of_le (by simp))).contDiffAt]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [iteratedFDeriv_fun_sum_apply fun j _ =>
    (ContDiff.sum (s := Finset.univ) fun β _ => ((hF i α j β).of_le (by simp))).contDiffAt]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [iteratedFDeriv_fun_sum_apply fun β _ => ((hF i α j β).of_le (by simp)).contDiffAt]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => hq i α j β k (Nat.le_of_lt_succ k.isLt) z ht)
private theorem liftDeriv_add_at {u v : LiftFunction d m} (n : Point d) (i : Fin d)
    (hu : SmoothNear (cylinder d) u) (hv : SmoothNear (cylinder d) v)
    {z : Point d × ℝ} (hz : 0 ≤ z.2) :
    liftDeriv n i (u + v) z = liftDeriv n i u z + liftDeriv n i v z := by
  unfold liftDeriv
  rw [fderiv_add ((nearAt hu hz).differentiableAt (by simp))
    ((nearAt hv hz).differentiableAt (by simp))]
  rfl
private theorem grad_add_ae {u v : LiftFunction d m} (n : Point d)
    (hu : SmoothNear (cylinder d) u) (hv : SmoothNear (cylinder d) v) (i : Fin d) (k : ℕ) :
    iteratedFDeriv ℝ k (liftDeriv n i (u + v)) =ᵐ[cylinderMeasure d]
      iteratedFDeriv ℝ k (liftDeriv n i u) + iteratedFDeriv ℝ k (liftDeriv n i v) := by
  have hq : EqOn (liftDeriv n i (u+v)) (liftDeriv n i u + liftDeriv n i v)
      (cylinder d) := fun _ h => liftDeriv_add_at n i hu hv h
  refine ae_depth.mono fun z hz => ((openEq hq hz).iteratedFDeriv ℝ k).eq_of_nhds.trans ?_
  have h₁ : ContDiffAt ℝ (k : ℕ∞ω) (liftDeriv n i u) z :=
    (nearAt (liftDir_near hu n i) hz.le).of_le (by simp)
  have h₂ : ContDiffAt ℝ (k : ℕ∞ω) (liftDeriv n i v) z :=
    (nearAt (liftDir_near hv n i) hz.le).of_le (by simp)
  exact iteratedFDeriv_add_apply h₁ h₂
private theorem class_add {u v : LiftFunction d m} {n : Point d}
    (hu : LiftClass n u) (hv : LiftClass n v) : LiftClass n (u + v) := by
  unfold LiftClass
  constructor
  · obtain ⟨U, hU, hsU, hdu⟩ := hu.1
    obtain ⟨V, hV, hsV, hdv⟩ := hv.1
    have hs : ContDiffOn ℝ ∞ (u + v) (U ∩ V) :=
      (hdu.mono (t := U ∩ V) inter_subset_left).add (hdv.mono inter_subset_right)
    exact ⟨U ∩ V, hU.inter hV, fun z hz => ⟨hsU hz, hsV hz⟩, hs⟩
  constructor
  · intro t ht θ a
    change u (θ + lattice a,t) + v (θ + lattice a,t) = u (θ,t) + v (θ,t)
    exact congrArg₂ (· + ·) (hu.2.1 t ht θ a) (hv.2.1 t ht θ a)
  · intro i k
    let p := iteratedFDeriv ℝ k (liftDeriv n i u)
    let q := iteratedFDeriv ℝ k (liftDeriv n i v)
    have hp : MemLp p 2 (cylinderMeasure d) := hu.2.2 i k
    have hq : MemLp q 2 (cylinderMeasure d) := hv.2.2 i k
    have hsum : MemLp (p + q) 2 (cylinderMeasure d) := by
      simpa only [sub_neg_eq_add] using hp.sub hq.neg
    exact (memLp_congr_ae (grad_add_ae n hu.1 hv.1 i k)).mpr hsum
private theorem gradJet_add {u v : LiftFunction d m} {n : Point d}
    (hu : LiftClass n u) (hv : LiftClass n v) (r : ℕ) :
    liftGradJet n (u+v) r ≤ liftGradJet n u r + liftGradJet n v r := by
  simp only [liftGradJet, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
  rw [normLp_ae (grad_add_ae n hu.1 hv.1 i k.val)]
  exact normLp_add (hu.2.2 i k.val)
private theorem gradJet_eq {u v : LiftFunction d m} {n : Point d}
    (h : EqOn u v (cylinder d)) (r : ℕ) : liftGradJet n u r = liftGradJet n v r := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => normLp_ae ?_
  refine ae_depth.mono fun z hz => ?_
  have he : liftDeriv n i u =ᶠ[𝓝 z] liftDeriv n i v :=
    Filter.Eventually.mono ((isOpen_lt continuous_const continuous_snd).mem_nhds
      (show z ∈ {z : Point d × ℝ | 0 < z.2} from hz)) fun x (hx : 0 < x.2) =>
        (congrArg (fun F : (Point d × ℝ) →L[ℝ] Value m => F (project n (basis i), -n i))
          (openEq h hx).fderiv_eq)
  exact (he.iteratedFDeriv ℝ k.val).eq_of_nhds

/-- The compact trace subtraction for SZ17 L570–596 and the forced projected
solve of SZ16 L883–1011. -/
public theorem LiftForcedSolve.of_inputs
    (solve : LiftEnergySolve.Stmt) (phase : LiftEnergyPhase.Stmt)
    (depth : LiftEnergyNormal.Stmt) (smooth : LiftEnergySmooth.Stmt)
    (recover : LiftGradientRecover.Stmt) (strong : LiftEnergyStrong.Stmt) :
    LiftForcedSolve.Stmt := by
  intro d r hd m ℓ M hℓ hM
  obtain ⟨Cp, hp, hphase⟩ := phase d r hd m ℓ M hℓ hM
  obtain ⟨Cn, hn, hdepth⟩ := depth d r hd m ℓ M Cp hℓ hM hp.le
  obtain ⟨Ct, ht, htrace⟩ := trace_bounds d m r M hM
  let S := ∑ i : Fin d, ∑ k : Fin (r + 1), ∑ _a : Fin k.val → Option (Fin d), ‖liftRow (m := m) i‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  let C := S * Cn
  have hC : 0 ≤ C := mul_nonneg hS hn.le
  refine ⟨(C + 1) * (Ct + 1), by positivity, ?_⟩
  intro A hEll hA hAM bc n hnunit hgood g G hg hg0 hG
  let v₀ := compactLayer cutoff g
  obtain ⟨hv₀, hF₀, hbound₀⟩ := htrace A n g hA hAM hnunit hg
  let F₀ := liftFlux A n v₀
  let H := G - F₀
  have ⟨hH, hHbound⟩ := flux_sub hG hF₀ r
  let hHp : MemLp (liftStack H) 2 (cylinderMeasure d) := stack_mem hH
  obtain ⟨W, hW, _, _⟩ := solve d m bc A ℓ hA hEll n (hHp.toLp (liftStack H))
  obtain ⟨J, hJ0, hJ, hJb⟩ := hphase A hEll hA hAM bc n H hH hHp W hW
  obtain ⟨K, hK0, hK, hKb⟩ := hdepth A hEll hA hAM bc n hnunit H hH hHp W hW J hJ0 hJ hJb
  obtain ⟨F, hF, hrep⟩ := smooth d m K hK
  let hFp := stack_mem hF
  have hFW : hFp.toLp (liftStack F) = W := by
    apply Lp.ext
    exact hFp.coeFn_toLp.trans (by simpa only [liftDerivs, hK0] using hrep [])
  have hWF : LiftEnergyEq bc A n (hHp.toLp (liftStack H)) (hFp.toLp (liftStack F)) := by
    rwa [hFW]
  obtain ⟨u, hu, hgrad, hint, havg, hzero⟩ :=
    recover d m bc n hnunit hgood F hF hFp hWF.1
  obtain ⟨heqn, hface⟩ := (strong d m bc A n hA hnunit H F hH hF hHp hFp hWF.1).mp hWF
  let v := u + v₀
  have hv : LiftClass n v := class_add hu hv₀
  have hvbound := gradJet_add hu hv₀ r
  let Q := fun i z => vec fun α => liftAct A n (liftStack F) z (i, α) - H i z α
  have he i : EqOn (fun z => liftFlux A n v i z - G i z) (Q i) (cylinder d) := by
    intro z hz
    apply PiLp.ext
    intro α
    change (∑ j, ∑ β, A (z.1-z.2 • n) i j α β * liftDeriv n j v z β) - G i z α =
      (∑ j, ∑ β, A (z.1-z.2 • n) i j α β * F j z β) - (G i z α - F₀ i z α)
    have he' j : liftDeriv n j v z = F j z + liftDeriv n j v₀ z :=
      (liftDeriv_add_at n j hu.1 hv₀.1 hz).trans (by rw [hgrad j z.1 z.2 hz])
    simp only [he', PiLp.add_apply, mul_add, Finset.sum_add_distrib]
    change _ = _ - (_ - (∑ j, ∑ β, A (z.1-z.2 • n) i j α β * liftDeriv n j v₀ z β))
    abel
  have htr θ : v₀ (θ,0) = g θ := by simp [v₀, compactLayer, cutoff_one]
  refine ⟨v, ⟨hG, hv, fun θ t ht => ?_, ?_⟩, fun B hB => ?_⟩
  · have hr i : liftDeriv n i (fun z => liftFlux A n v i z - G i z) (θ,t) =
        liftDeriv n i (Q i) (θ,t) := by
      unfold liftDeriv
      rw [(openEq (he i) (z := (θ,t)) ht).fderiv_eq]
    rw [Finset.sum_congr rfl (fun i _ => hr i)]
    exact heqn θ t ht
  · cases bc with
    | dirichlet =>
      intro θ
      change u (θ,0) + v₀ (θ,0) = g θ
      rw [hzero rfl, htr, zero_add]
    | conormal =>
      have hu' : (fun θ => v (θ,0)) = fun θ => u (θ,0) := by
        funext θ
        change u (θ,0) + v₀ (θ,0) = u (θ,0)
        simp [htr, hg0 rfl]
      change Integrable (fun θ => v (θ,0)) (torus d) ∧ average (fun θ => v (θ,0)) = 0 ∧ _
      rw [hu']
      exact ⟨hint, havg, fun θ =>
        (Finset.sum_congr rfl fun i _ => congrArg (n i • ·) (he i (show 0 ≤ (0 : ℝ) from le_rfl))).trans
          (hface rfl θ)⟩
  · have huv : liftGradJet n u r = liftFluxJet F r :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => normLp_ae
        (ae_depth.mono fun z hz => (openEq (fun x hx => hgrad i x.1 x.2 hx) hz
          |>.iteratedFDeriv ℝ k.val).eq_of_nhds)
    have hbF := fluxJet_weak hF K hrep hKb
    have hb0 : liftGradJet n v₀ r + liftFluxJet F₀ r ≤ Ct * B := hbound₀ B hB
    change liftFluxJet H r ≤ liftFluxJet G r + liftFluxJet F₀ r at hHbound
    have hgjet : 0 ≤ liftGradJet n v₀ r := fluxJet_nonneg (fun i => liftDeriv n i v₀) r
    have hg0' := fluxJet_nonneg G r
    have hgf0 := fluxJet_nonneg F₀ r
    have hb : 0 ≤ B := (norm_nonneg _).trans (hB [] (by simp) 0)
    change liftGradJet n v r ≤ (C + 1) * (Ct + 1) * (B + liftFluxJet G r)
    calc
      _ ≤ C * liftFluxJet H r + liftGradJet n v₀ r := by
        refine hvbound.trans (add_le_add_left ?_ _)
        rw [huv]
        simpa [C, S, mul_assoc] using hbF
      _ ≤ C * (liftFluxJet G r + Ct * B) + Ct * B :=
        add_le_add (mul_le_mul_of_nonneg_left (hHbound.trans (by linarith)) hC) (by linarith)
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hC ht) hg0', mul_nonneg ht hg0',
        mul_nonneg hC hb]
private theorem coefficient_zero {A : Coeff d m} (hA : SmoothCoefficients A) :
    ∃ M ≥ 0, CoefficientBound 0 M A := by
  let I := Fin d × Fin d × Fin m × Fin m
  have he (p : I) : ∃ b, ∀ x ∈ closedCell d, ‖A x p.1 p.2.1 p.2.2.1 p.2.2.2‖ ≤ b :=
    (compactCell d).exists_bound_of_continuousOn (hA.2 _ _ _ _).continuous.continuousOn
  choose b hb using he
  obtain ⟨M,hM⟩ := (finite_range b).bddAbove
  refine ⟨max 0 M, le_max_left .., fun k hk x hx i j α β => ?_⟩
  rw [Nat.eq_zero_of_le_zero hk, norm_iteratedFDeriv_zero]
  exact (hb (i,j,α,β) x (mem_closedCell hx)).trans
    ((hM (mem_range_self (i,j,α,β))).trans (le_max_right ..))
private theorem torusSmooth_zero : TorusSmooth (0 : Field d m) :=
  ⟨contDiff_const, fun _ _ => rfl⟩
private theorem flux_diff_at {A : Coeff d m} {n : Point d} {v : LiftFunction d m}
    (hA : SmoothCoefficients A) (hv : LiftClass n v) (i : Fin d) {z : Point d × ℝ}
    (hz : 0 ≤ z.2) : DifferentiableAt ℝ (liftFlux A n v i) z := by
  rw [show liftFlux A n v i = fun x => ∑ α, ∑ j, ∑ β,
      A (x.1-x.2 • n) i j α β • entryMap α β (liftDeriv n j v x) from
    funext (flux_expansion A n v i)]
  apply DifferentiableAt.fun_sum
  intro α _
  apply DifferentiableAt.fun_sum
  intro j _
  apply DifferentiableAt.fun_sum
  intro β _
  exact (((hA.2 i j α β).comp (contDiff_fst.sub (contDiff_snd.smul contDiff_const))).differentiable
    (by simp) z).smul ((entryMap α β).differentiableAt.comp z
      ((nearAt (liftDir_near hv.1 n j) hz).differentiableAt (by simp)))
private theorem liftDeriv_sub_at {f g : LiftFunction d m} (n : Point d) (i : Fin d)
    {z : Point d × ℝ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    liftDeriv n i (f - g) z = liftDeriv n i f z - liftDeriv n i g z := by
  unfold liftDeriv
  rw [fderiv_sub hf hg]
  rfl

/-- Removing the solenoidal flux preserves the interior divergence and
adds its outward face flux. SZ16 L815–832 and L843–878. -/
private theorem remove_extension {A : Coeff d m} {n : Point d} {G Z : Fin d → LiftFunction d m}
    {v : LiftFunction d m} (hA : SmoothCoefficients A)
    (hv : LiftForced .conormal A n 0 (G+Z) v) (hG : LiftFluxData G) (hZ : LiftFluxData Z)
    (hz : ∀ θ t, 0 < t → (∑ i, liftDeriv n i (Z i) (θ,t)) = 0) :
    (∀ θ t, 0 < t → (∑ i, liftDeriv n i (fun z => liftFlux A n v i z - G i z) (θ,t)) = 0) ∧
    ∀ θ, (∑ i, n i • (liftFlux A n v i (θ,0) - G i (θ,0))) = ∑ i, n i • Z i (θ,0) := by
  refine ⟨fun θ t ht => ?_, fun θ => ?_⟩
  · have hdiff i := flux_diff_at hA hv.2.1 i (z := (θ,t)) ht.le
    have hG' i := (nearAt (hG i).1 (z := (θ,t)) ht.le).differentiableAt (by simp)
    have hZ' i := (nearAt (hZ i).1 (z := (θ,t)) ht.le).differentiableAt (by simp)
    have he i : liftDeriv n i (fun z => liftFlux A n v i z - (G+Z) i z) (θ,t) =
        liftDeriv n i (fun z => liftFlux A n v i z - G i z) (θ,t) - liftDeriv n i (Z i) (θ,t) := by
      change liftDeriv n i (liftFlux A n v i - (G i + Z i)) (θ,t) =
        liftDeriv n i (liftFlux A n v i - G i) (θ,t) - liftDeriv n i (Z i) (θ,t)
      rw [liftDeriv_sub_at n i (hdiff i) ((hG' i).add (hZ' i))]
      unfold liftDeriv
      rw [fderiv_add (hG' i) (hZ' i), fderiv_sub (hdiff i) (hG' i)]
      rw [add_apply, sub_apply]
      abel
    have hr := hv.2.2.1 θ t ht
    rw [Finset.sum_congr rfl (fun i _ => he i), Finset.sum_sub_distrib, hz θ t ht, sub_zero] at hr
    exact hr
  · have hr := hv.2.2.2.2.2 θ
    change (∑ i, n i • (liftFlux A n v i (θ,0) - (G i (θ,0) + Z i (θ,0)))) = 0 at hr
    simp only [sub_add_eq_sub_sub, smul_sub, Finset.sum_sub_distrib, sub_eq_zero] at hr
    simpa only [smul_sub, Finset.sum_sub_distrib] using hr

/-- The Cell Fourier extension supplies the mean-free conormal, replacing the
general-conormal strip estimate of SZ17 L1629–1650. -/
public theorem LiftConormalSolve.of_inputs
    (solve : LiftEnergySolve.Stmt) (phase : LiftEnergyPhase.Stmt)
    (depth : LiftEnergyNormal.Stmt) (smooth : LiftEnergySmooth.Stmt)
    (recover : LiftGradientRecover.Stmt) (strong : LiftEnergyStrong.Stmt) :
    LiftConormalSolve.Stmt := by
  intro d m hd _ A ℓ hA hell n hgood h G hh hG
  obtain ⟨M, hM, hAM⟩ := coefficient_zero hA
  obtain ⟨_, _, hforced⟩ := LiftForcedSolve.of_inputs solve phase depth smooth recover strong
    d 0 hd m ℓ M hell.1 hM
  obtain ⟨_, _, ext⟩ := TorusCylinderFlux.proof d m (1/2) (by norm_num) (by norm_num)
  obtain ⟨κ, hκ, hδ⟩ := hgood.2
  obtain ⟨Z, hZ, hz, hface, _⟩ := ext n κ hgood.1 hκ hδ h hh
  obtain ⟨v, hv, _⟩ := hforced A hell hA hAM .conormal n hgood.1 (fun _ => hgood)
    0 (G+Z) torusSmooth_zero (fun _ => rfl) (flux_add hG hZ)
  obtain ⟨heqn, hexc⟩ := remove_extension hA hv hG hZ hz
  exact ⟨v, hv.2.1, heqn, hv.2.2.2.1, hv.2.2.2.2.1, fun θ => (hexc θ).trans (hface θ)⟩

/-- Uniform homogeneous energy at order r, from SZ17 L589–596 and
SZ16 L938–1011 with compact tangential flux data. -/
public theorem LiftHomogeneousEnergy.of_inputs
    (solve : LiftEnergySolve.Stmt) (phase : LiftEnergyPhase.Stmt)
    (depth : LiftEnergyNormal.Stmt) (smooth : LiftEnergySmooth.Stmt)
    (recover : LiftGradientRecover.Stmt) (strong : LiftEnergyStrong.Stmt)
    (unique : LiftForcedUnique.Stmt) : LiftHomogeneousEnergy.Stmt := by
  intro d r hd m ℓ M hℓ hM
  obtain ⟨C, hC, hforced⟩ := LiftForcedSolve.of_inputs solve phase depth smooth recover strong
    d r hd m ℓ M hℓ hM
  obtain ⟨T, hT, hext⟩ := LiftTangentExtension.proof d m
  let C' := max C (C * T r)
  refine ⟨C', hC.trans_le (le_max_left ..), fun A hEll hA hAM n hn => ⟨?_, ?_⟩⟩
  · intro g v B hg hB hv
    obtain ⟨u, hu, hb⟩ := hforced A hEll hA hAM .dirichlet n hn (by simp) g 0 hg
      (by simp) flux_zero
    have hz : LiftForced .dirichlet A n g 0 v := ⟨flux_zero, hv.1,
      by simpa only [Pi.zero_apply, sub_zero, LiftEquation] using hv.2.1, hv.2.2⟩
    rw [gradJet_eq (unique d m A ℓ hA hEll .dirichlet n hn (by simp) g 0 v u hz hu)]
    have hb' := hb B hB
    change liftGradJet n u r ≤ C * (B + liftFluxJet (0 : Fin d → LiftFunction d m) r) at hb'
    rw [fluxJet_zero, add_zero] at hb'
    exact hb'.trans (mul_le_mul_of_nonneg_right (le_max_left ..) ((norm_nonneg _).trans (hB [] (by simp) 0)))
  · intro hgood f v B hf hv
    obtain ⟨Z, hZ, _, hz, hface, hbZ⟩ := hext n hn f (fun i j => (hf i j).1)
    obtain ⟨u, hu, hb⟩ := hforced A hEll hA hAM .conormal n hn (fun _ => hgood) 0 Z
      torusSmooth_zero (fun _ => rfl) hZ
    have hz' : LiftForced .conormal A n 0 Z v := by
      refine ⟨hZ, hv.1, ?_, hv.2.2.2.2.1, hv.2.2.2.2.2.1, ?_⟩
      · intro θ t ht
        change (∑ i, liftDeriv n i (liftFlux A n v i - Z i) (θ,t)) = 0
        rw [Finset.sum_congr rfl (fun i _ => liftDeriv_sub_at n i
          (flux_diff_at hA hv.1 i ht.le) ((nearAt (hZ i).1 (z := (θ,t)) ht.le).differentiableAt (by simp))),
          Finset.sum_sub_distrib, hv.2.1 θ t ht, hz θ t ht, sub_zero]
      · intro θ
        rw [Finset.sum_congr rfl (fun i _ => smul_sub (n i) _ _), Finset.sum_sub_distrib,
          hv.2.2.2.2.2.2 θ, hface θ, sub_self]
    rw [gradJet_eq (unique d m A ℓ hA hEll .conormal n hn (fun _ => hgood) 0 Z v u hz' hu)]
    have he (w : List (Fin d)) : cellDerivs w (0 : Field d m) = 0 := by
      induction w with
      | nil => rfl
      | cons i w ih => rw [cellDerivs, ih]; funext x; simp [derivCoord]
    have hb' := hb 0 (by intro w _ x; rw [he]; simp)
    have hB₀ : 0 ≤ B := by
      let i : Fin d := ⟨0, by omega⟩
      exact (norm_nonneg _).trans ((hf i i).2 [] (by simp) 0)
    change liftGradJet n u r ≤ C * (0 + liftFluxJet Z r) at hb'
    rw [zero_add] at hb'
    exact hb'.trans ((mul_le_mul_of_nonneg_left (hbZ r B (fun i j => (hf i j).2)) hC.le).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right ..) hB₀))

end BoundaryLayers
