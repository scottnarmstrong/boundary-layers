/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Data.Surface
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.GraphCoordinates
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The phase-averaged slow sizes in SZ17 L279–285 and L688–693. -/

open MeasureTheory Set
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers

variable {d : ℕ} {ι : Type} [Fintype ι]

private theorem slow_derivative (g : BoundaryInput d ι) (hg : SmoothDatum g)
    (x θ v : Point d) :
    fderiv ℝ (fun z => g (z, θ)) x v = fderiv ℝ g (x, θ) (v, 0) := by
  have hs : HasFDerivAt (fun z : Point d => (z, θ))
      (ContinuousLinearMap.inl ℝ (Point d) (Point d)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const θ x)
  have hg' := (hg.1.differentiable (by simp) (x, θ)).hasFDerivAt
  exact DFunLike.congr_fun (hg'.comp x hs).fderiv v

private theorem boundary_nonempty (Ω : Domain d) (hd : 2 ≤ d) :
    (boundary Ω).Nonempty := by
  have hclass : InDomainClass Ω Ω.interior Ω.normal := by
    exact Or.inl ⟨1, le_rfl, 0, by simp [dilatedDomain], by intro x _; simp⟩
  have hproper : Ω.interior ≠ univ := by
    intro h
    have : Nontrivial (Point d) := by
      have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
      infer_instance
    exact (NormedSpace.unbounded_univ ℝ (Point d)) (h ▸ Ω.bounded)
  exact (DomainClassBasic.proof Ω Ω.interior Ω.normal hd hclass).2.2.2.1 hproper

private theorem boundary_compact (Ω : Domain d) : IsCompact (boundary Ω) :=
  (Ω.bounded.isCompact_closure).of_isClosed_subset isClosed_frontier frontier_subset_closure

private theorem continuous_boundaryDerivative (Ω : Domain d) (g : BoundaryInput d ι)
    (hg : SmoothDatum g) :
    Continuous (fun p : Point d × boundary Ω =>
      ‖(vec fun (b : ι × Fin d) =>
        fderiv ℝ (fun z => g (z, p.1)) p.2.val (project (Ω.normal p.2.val) (basis b.2)) b.1)‖) := by
  obtain ⟨U, hU, hsub, hn⟩ := Ω.smoothNormal
  have hnormal : Continuous (fun x : boundary Ω => Ω.normal x.val) :=
    hn.continuousOn.comp_continuous continuous_subtype_val (fun x => hsub x.property)
  have hdf : Continuous (fun p : Point d × boundary Ω => fderiv ℝ g (p.2.val, p.1)) :=
    (hg.1.continuous_fderiv (by simp)).comp
      ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)
  simp only [slow_derivative g hg]
  apply Continuous.norm
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro b
  apply (PiLp.continuous_apply 2 _ b.1).comp
  apply hdf.clm_apply
  have hn' := hnormal.comp (continuous_snd : Continuous (Prod.snd : Point d × boundary Ω → _))
  have hproj : Continuous (fun p : Point d × boundary Ω =>
      project (Ω.normal p.2.val) (basis b.2)) :=
    continuous_const.sub ((hn'.inner (𝕜 := ℝ) (continuous_const (y := basis b.2))).smul hn')
  exact hproj.prodMk continuous_const

/-- Compact enclosure of the phase cell used in SZ17 L164–174. -/
public theorem dataCellCompact (d : ℕ) :
    ∃ K : Set (Point d), IsCompact K ∧ cell d ⊆ K := by
  let e := PiLp.homeomorph 2 (fun _ : Fin d => ℝ)
  let K : Set (Fin d → ℝ) := univ.pi fun _ => Icc 0 1
  refine ⟨e ⁻¹' K, e.isCompact_preimage.mpr (isCompact_univ_pi fun _ => isCompact_Icc), ?_⟩
  intro x hx
  exact mem_univ_pi.mpr fun i => Ico_subset_Icc_self (hx i)

private theorem boundary_sSup (Ω : Domain d) (F : Point d → boundary Ω → ℝ)
    (hF : Continuous (Function.uncurry F)) :
    Continuous (fun θ => sSup (range (F θ))) ∧
      ∀ θ, IsCompact (range (F θ)) := by
  have : CompactSpace (boundary Ω) := isCompact_iff_compactSpace.mp (boundary_compact Ω)
  constructor
  · simpa only [image_univ] using isCompact_univ.continuous_sSup hF
  · intro θ
    exact isCompact_range (hF.comp (continuous_const.prodMk continuous_id))

/-- The slow slice size is continuous and periodic, with its phase RMS bounded by its supremum. -/
public theorem DataInputSizes.proof : DataInputSizes.Stmt := by
  intro d Ω hd ι _ g hg
  let F : Point d → boundary Ω → ℝ := fun θ x => ‖g (x.val, θ)‖
  let G : Point d → boundary Ω → ℝ := fun θ x =>
    ‖(vec fun (b : ι × Fin d) =>
      fderiv ℝ (fun z => g (z, θ)) x.val (project (Ω.normal x.val) (basis b.2)) b.1)‖
  have hF : Continuous (Function.uncurry F) :=
    (hg.1.continuous.comp ((continuous_subtype_val.comp continuous_snd).prodMk
      continuous_fst)).norm
  have hG : Continuous (Function.uncurry G) := continuous_boundaryDerivative Ω g hg
  have hvalue (θ : Point d) : boundaryValues Ω g θ = range (F θ) := by
    ext r
    exact ⟨fun ⟨x, hx, hr⟩ => ⟨⟨x, hx⟩, hr⟩, fun ⟨x, hr⟩ => ⟨x, x.property, hr⟩⟩
  have hderiv (θ : Point d) : boundaryDerivativeValues Ω g θ = range (G θ) := by
    ext r
    exact ⟨fun ⟨x, hx, hr⟩ => ⟨⟨x, hx⟩, hr⟩, fun ⟨x, hr⟩ => ⟨x, x.property, hr⟩⟩
  have hc : Continuous (c1Size Ω g) := by
    change Continuous (fun θ => sSup (boundaryValues Ω g θ) + sSup (boundaryDerivativeValues Ω g θ))
    simp only [hvalue, hderiv]
    exact (boundary_sSup Ω F hF).1.add (boundary_sSup Ω G hG).1
  have hFb (θ : Point d) := (boundary_sSup Ω F hF).2 θ |>.bddAbove
  have hGb (θ : Point d) := (boundary_sSup Ω G hG).2 θ |>.bddAbove
  obtain ⟨x, hx⟩ := boundary_nonempty Ω hd
  have hnonneg (θ : Point d) : 0 ≤ c1Size Ω g θ := by
    rw [c1Size, hvalue, hderiv]
    exact add_nonneg ((norm_nonneg _).trans (le_csSup (hFb θ) ⟨⟨x, hx⟩, rfl⟩))
      ((norm_nonneg _).trans (le_csSup (hGb θ) ⟨⟨x, hx⟩, rfl⟩))
  have hp : Periodic (c1Size Ω g) := by
    intro θ z
    have heq : (fun x => g (x, θ + lattice z)) = fun x => g (x, θ) :=
      funext fun x => hg.2 x θ z
    simp only [c1Size, boundaryValues, boundaryDerivativeValues]
    have hv : (fun x => ‖g (x, θ + lattice z)‖) = fun x => ‖g (x, θ)‖ :=
      congrArg (fun f : Point d → Vec ι => fun x => ‖f x‖) heq
    rw [hv, heq]
  obtain ⟨K, hK, hsub⟩ := dataCellCompact d
  have hb : BddAbove (c1Size Ω g '' cell d) :=
    (hK.bddAbove_image hc.continuousOn).mono (image_mono hsub)
  have hi : Integrable (fun θ => c1Size Ω g θ ^ 2) (torus d) :=
    ((hc.pow 2).continuousOn.integrableOn_compact (μ := volume) hK).mono_set hsub
  have hsup (θ : Point d) (hθ : θ ∈ cell d) : c1Size Ω g θ ≤ supC1 Ω g :=
    le_csSup hb (mem_image_of_mem _ hθ)
  have hs0 : 0 ≤ supC1 Ω g :=
    (hnonneg 0).trans (hsup 0 (fun _ => by simp))
  have hm : torus d univ = 1 := (TorusQuotientMeasure.proof d).2
  have : IsProbabilityMeasure (torus d) := ⟨hm⟩
  have hcell : MeasurableSet (cell d) := by
    have heq : cell d = ⋂ i : Fin d, (fun θ : Point d => θ i) ⁻¹' Ico 0 1 := by
      ext θ
      simp [cell]
    rw [heq]
    exact MeasurableSet.iInter fun i => (PiLp.continuous_apply 2 _ i).measurable measurableSet_Ico
  have hle : average (fun θ => c1Size Ω g θ ^ 2) ≤ supC1 Ω g ^ 2 := by
    unfold average
    calc
      _ ≤ ∫ _ : Point d, supC1 Ω g ^ 2 ∂torus d := by
        apply integral_mono_ae hi (integrable_const _)
        exact (ae_restrict_mem hcell).mono fun θ hθ =>
          pow_le_pow_left₀ (hnonneg θ) (hsup θ hθ) 2
      _ = _ := by simp
  refine ⟨⟨⟨x, hx⟩, fun θ _ => ⟨?_, ?_⟩⟩, hb, hc, hp, hnonneg, hi, ?_⟩
  · rw [hvalue]
    exact hFb θ
  · rw [hderiv]
    exact hGb θ
  · unfold rmsC1
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq hs0)

namespace DataFormula

public theorem basis_sum {ι : Type} [Fintype ι] [DecidableEq ι] (v : Vec ι) :
    (∑ i, v i • EuclideanSpace.single i (1 : ℝ)) = v := by
  simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
    (EuclideanSpace.basisFun ι ℝ).sum_repr v

public theorem vec_norm_le {ι : Type} [Fintype ι] (v : Vec ι) (B : ℝ)
    (h : ∀ i, |v i| ≤ B) : ‖v‖ ≤ Fintype.card ι * B := by
  classical
  calc
    ‖v‖ ≤ ∑ i, ‖v i • EuclideanSpace.single i (1 : ℝ)‖ := by
      exact (congrArg norm (basis_sum v)).ge.trans (norm_sum_le _ _)
    _ = ∑ i, |v i| := by simp [norm_smul, Real.norm_eq_abs]
    _ ≤ _ := by
      calc
        _ ≤ ∑ _ : ι, B := Finset.sum_le_sum fun i _ => h i
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

public theorem slice_sizes {ι : Type} [Fintype ι] (Ω : Domain d) (hd : 2 ≤ d)
    (g : BoundaryInput d ι) (hg : SmoothDatum g)
    {θ x : Point d} (hθ : θ ∈ cell d) (hx : x ∈ boundary Ω) :
    ‖g (x, θ)‖ ≤ c1Size Ω g θ ∧
    ‖dataClassicalTangent Ω (fun z => g (z, θ)) x‖ ≤ c1Size Ω g θ := by
  obtain ⟨hv, ht⟩ := (DataInputSizes.proof Ω hd g hg).1.2 θ hθ
  have hv' := le_csSup hv (mem_image_of_mem (fun x => ‖g (x, θ)‖) hx)
  have ht' : ‖dataClassicalTangent Ω (fun z => g (z, θ)) x‖ ≤
      sSup (boundaryDerivativeValues Ω g θ) :=
    le_csSup ht ⟨x, hx, rfl⟩
  exact ⟨le_trans hv' (le_add_of_nonneg_right ((norm_nonneg _).trans ht')),
    le_trans ht' (le_add_of_nonneg_left ((norm_nonneg _).trans hv'))⟩

private theorem tangent_deriv_bound {ι : Type} [Fintype ι] (Ω : Domain d) (hd : 2 ≤ d)
    (g : BoundaryInput d ι) (hg : SmoothDatum g)
    {θ x v : Point d} (hθ : θ ∈ cell d) (hx : x ∈ boundary Ω)
    (hv : inner ℝ (Ω.normal x) v = 0) :
    ‖fderiv ℝ (fun z => g (z, θ)) x v‖ ≤ (Fintype.card ι * d : ℝ) *
      c1Size Ω g θ * ‖v‖ := by
  let L := fderiv ℝ (fun z => g (z, θ)) x
  let n := Ω.normal x
  let P := ContinuousLinearMap.id ℝ (Point d) -
    (innerSL ℝ n).smulRight n
  have hP (w : Point d) : P w = project n w := rfl
  have hv' : (∑ i, v i • project n (basis i)) = v := by
    simp only [← hP, ← map_smul, ← map_sum, basis, basis_sum]
    simp [hP, project, n, hv]
  have hcoord (i : Fin d) (b : ι) : |L (project n (basis i)) b| ≤ c1Size Ω g θ :=
    (PiLp.norm_apply_le (dataClassicalTangent Ω (fun z => g (z, θ)) x) (b, i)).trans
      (slice_sizes Ω hd g hg hθ hx).2
  calc
    ‖L v‖ ≤ ∑ i, |v i| * ‖L (project n (basis i))‖ := by
      conv_lhs => rw [← hv', map_sum]
      simpa only [map_smul, norm_smul, Real.norm_eq_abs] using
        norm_sum_le (s := Finset.univ) (fun i => v i • L (project n (basis i)))
    _ ≤ ∑ _ : Fin d, ‖v‖ * (Fintype.card ι * c1Size Ω g θ) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul (PiLp.norm_apply_le v i) (vec_norm_le _ _ (hcoord i))
        (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

private theorem reference_class (Ω : Domain d) : InDomainClass Ω Ω.interior Ω.normal := by
  exact Or.inl ⟨1, le_rfl, 0, by simp [dilatedDomain], fun x _ => by simp⟩

public theorem normal_lipschitz (Ω : Domain d) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ boundary Ω, ∀ y ∈ boundary Ω,
      ‖Ω.normal x - Ω.normal y‖ ≤ L * dist x y := by
  obtain ⟨U, hU, hsub, hn⟩ := Ω.smoothNormal
  have hc : IsCompact (boundary Ω) :=
    Ω.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hl : LocallyLipschitzOn (boundary Ω) Ω.normal := by
    intro x hx
    have h1 : ContDiffAt ℝ 1 Ω.normal x :=
      (hn.contDiffAt (hU.mem_nhds (hsub hx))).of_le (by simp)
    obtain ⟨K, s, hs, hK⟩ := h1.exists_lipschitzOnWith
    exact ⟨K, s, mem_nhdsWithin_of_mem_nhds hs, hK⟩
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc hl
  exact ⟨K, K.coe_nonneg, fun x hx y hy => by
    rw [← dist_eq_norm]
    exact hK.dist_le_mul x hx y hy⟩

public theorem slow_difference (Ω : Domain d) (hd : 2 ≤ d) (ι : Type) [Fintype ι] :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (g : BoundaryInput d ι), SmoothDatum g →
      ∀ θ ∈ cell d, ∀ x ∈ boundary Ω, ∀ y ∈ boundary Ω,
        ‖g (x, θ) - g (y, θ)‖ ≤ L * dist x y * c1Size Ω g θ := by
  let I : ℝ := Fintype.card ι * d
  obtain ⟨r, M, hr, _, hM, hcharts⟩ := DomainClassCharts.proof Ω hd
  have hclass := reference_class Ω
  have hb := DomainClassBasic.proof Ω Ω.interior Ω.normal hd hclass
  have hM1 := hM 1
  let L := max (I * (1 + M 1)) (2 / r)
  refine ⟨L, (by positivity : 0 ≤ 2 / r).trans (le_max_right _ _), ?_⟩
  intro g hg θ hθ x hx y hy
  have hs := (DataInputSizes.proof Ω hd g hg).2.2.2.2.1 θ
  by_cases hxy : dist x y < r
  · obtain ⟨E, h, hgraph, hjet⟩ := hcharts Ω.interior Ω.normal hclass x hx
    let n := Ω.normal x
    let e := inwardChart x n E hgraph.1 hgraph.2.1
    obtain ⟨⟨z, t⟩, he⟩ := e.surjective y
    have hycoord : x + E z - t • n = y := by
      rw [← inwardChart_apply x n E hgraph.1 hgraph.2.1]
      exact he
    have horth : inner ℝ (E z) n = 0 := by
      have hm : E z ∈ LinearMap.range E.toLinearMap := ⟨z, rfl⟩
      change E z ∈ (LinearMap.range E.toLinearMap : Set (Point d)) at hm
      rwa [hgraph.2.1] at hm
    have hdistsq : dist x y ^ 2 = ‖z‖ ^ 2 + t ^ 2 := by
      rw [dist_comm, dist_eq_norm, ← hycoord, show x + E z - t • n - x = E z - t • n by abel,
        norm_sub_sq_real, real_inner_smul_right, horth, mul_zero, mul_zero, sub_zero,
        E.norm_map, norm_smul, hgraph.1, mul_one, Real.norm_eq_abs, sq_abs]
    have hzle : ‖z‖ ≤ dist x y := by
      nlinarith [sq_nonneg t, norm_nonneg z, dist_nonneg (x := x) (y := y)]
    have htle : |t| ≤ dist x y := by
      nlinarith [sq_nonneg ‖z‖, sq_abs t, abs_nonneg t, dist_nonneg (x := x) (y := y)]
    have hz : z ∈ Metric.ball 0 r := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hzle.trans_lt hxy
    have ht : t ∈ Ioo (-r) r := abs_lt.mp (htle.trans_lt hxy)
    have ht' := (graph_frontier hb.1 hr hgraph hz ht).1 (hycoord ▸ hy)
    let q : Point (d - 1) → Point d := fun w => x + E w - h w • n
    have hq0 : q 0 = x := by simp [q, hgraph.2.2.2.1]
    have hqz : q z = y := by
      change x + E z - h z • n = y
      rw [← ht', hycoord]
    have hqbd (w : Point (d - 1)) (hw : w ∈ Metric.ball 0 r) : q w ∈ boundary Ω := by
      have hh := abs_lt.mp (hgraph.2.2.2.2.2.1 w hw)
      exact (graph_frontier hb.1 hr hgraph hw ⟨by linarith, by linarith⟩).2 rfl
    let Q (w : Point (d - 1)) :=
      E.toContinuousLinearMap - (fderiv ℝ h w).smulRight n
    have hQ (w : Point (d - 1)) : HasFDerivAt q (Q w) w :=
      (E.toContinuousLinearMap.hasFDerivAt.const_add x).sub
        ((hgraph.2.2.1.differentiable (by simp) w).hasFDerivAt.smul_const n)
    have hQt (w : Point (d - 1)) (hw : w ∈ Metric.ball 0 r) (v : Point (d - 1)) :
        inner ℝ (Ω.normal (q w)) (Q w v) = 0 := by
      have hh := graph_normal hb.1 hr hgraph hb.2.2.2.2.1 hw v (fderiv ℝ h w v)
      change Real.sqrt (1 + ‖fderiv ℝ h w‖ ^ 2) *
        inner ℝ (Q w v) (Ω.normal (q w)) = _ at hh
      rw [sub_self, mul_eq_zero] at hh
      rw [real_inner_comm]
      exact hh.resolve_left (Real.sqrt_ne_zero'.2 (by positivity))
    have hQb (w : Point (d - 1)) (hw : w ∈ Metric.ball 0 r) (v : Point (d - 1)) :
        ‖Q w v‖ ≤ (1 + M 1) * ‖v‖ := by
      have hjet' : ‖fderiv ℝ h w‖ ≤ M 1 := by
        rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
        exact hjet 1 w hw
      change ‖E v - fderiv ℝ h w v • n‖ ≤ _
      calc
        _ ≤ ‖E v‖ + ‖fderiv ℝ h w v • n‖ := norm_sub_le _ _
        _ ≤ ‖v‖ + M 1 * ‖v‖ := by
          rw [E.norm_map, norm_smul, hgraph.1, mul_one]
          gcongr
          exact ((fderiv ℝ h w).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right hjet' (norm_nonneg v))
        _ = _ := by ring
    let f := fun w => g (q w, θ)
    have hf (w : Point (d - 1)) : DifferentiableAt ℝ (fun a => g (a, θ)) (q w) :=
      (hg.1.differentiable (by simp) (q w, θ)).comp (q w)
        (differentiableAt_id.prodMk (differentiableAt_const θ))
    have hdf (w : Point (d - 1)) :
        HasFDerivAt f ((fderiv ℝ (fun a => g (a, θ)) (q w)).comp (Q w)) w :=
      (hf w).hasFDerivAt.comp w (hQ w)
    have hfb (w : Point (d - 1)) (hw : w ∈ Metric.ball 0 r) :
        ‖fderiv ℝ f w‖ ≤ I * c1Size Ω g θ * (1 + M 1) := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by dsimp [I]; positivity)
      intro v
      rw [(hdf w).fderiv, ContinuousLinearMap.comp_apply]
      calc
        _ ≤ I * c1Size Ω g θ * ‖Q w v‖ :=
          tangent_deriv_bound Ω hd g hg hθ (hqbd w hw) (hQt w hw v)
        _ ≤ I * c1Size Ω g θ * ((1 + M 1) * ‖v‖) :=
          mul_le_mul_of_nonneg_left (hQb w hw v) (by dsimp [I]; positivity)
        _ = _ := by ring
    have h0 : (0 : Point (d - 1)) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
    have hmv := (convex_ball (0 : Point (d - 1)) r).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => (hdf w).differentiableAt) hfb hz h0
    change ‖g (q 0, θ) - g (q z, θ)‖ ≤ _ at hmv
    rw [hq0, hqz, zero_sub, norm_neg] at hmv
    calc
      _ ≤ I * c1Size Ω g θ * (1 + M 1) * ‖z‖ := hmv
      _ = I * (1 + M 1) * ‖z‖ * c1Size Ω g θ := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · have hfar : 2 ≤ L * dist x y := by
      calc
        (2 : ℝ) = (2 / r) * r := by field_simp
        _ ≤ _ := mul_le_mul (le_max_right _ _) (le_of_not_gt hxy) hr.le
          (by positivity)
    calc
      _ ≤ ‖g (x, θ)‖ + ‖g (y, θ)‖ := norm_sub_le _ _
      _ ≤ 2 * c1Size Ω g θ := by
        linarith [(slice_sizes Ω hd g hg hθ hx).1, (slice_sizes Ω hd g hg hθ hy).1]
      _ ≤ _ := mul_le_mul_of_nonneg_right hfar hs

end DataFormula

end BoundaryLayers
