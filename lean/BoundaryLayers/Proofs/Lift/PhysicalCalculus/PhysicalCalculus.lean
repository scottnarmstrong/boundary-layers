/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

import all BoundaryLayers.Proofs.Lift.PhysicalCalculus.LeafAndSlab
public import BoundaryLayers.Statements.Lift.Physical
public import BoundaryLayers.Statements.Lift.Solve
public import BoundaryLayers.Statements.Lift.Energy
public import BoundaryLayers.Statements.Lift.Recover
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Physical leaf calculus, slab estimates, and Dirichlet trace continuity.
SZ17 L565–605, SZ16 L2252–2266, and AKMP L819–850 and L1598–1607. -/

noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology BigOperators ENNReal

namespace BoundaryLayers

variable {d m : ℕ}

private abbrev CArg (d : ℕ) := Point d × ℝ

private theorem fixedCoefficientBound {A : Coeff d m} (hA : SmoothCoefficients A) (r : ℕ) :
    ∃ M ≥ 0, CoefficientBound r M A := by
  classical
  let I := Fin (r + 1) × Fin d × Fin d × Fin m × Fin m
  let f (i : I) (x : Point d) :=
    ‖iteratedFDeriv ℝ i.1.val (fun y => A y i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2) x‖
  have h (i : I) : BddAbove (f i '' phaseBox d) :=
    (phaseBox_compact d).bddAbove_image
      (((hA.2 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2).continuous_iteratedFDeriv
        (by simp)).norm.continuousOn)
  choose B hB using h
  refine ⟨1 + ∑ i, max 0 (B i), by positivity, ?_⟩
  intro j hj x hx i k α β
  let a : I := (⟨j, by omega⟩, i, k, α, β)
  have hb : f a x ≤ B a := hB a (mem_image_of_mem _ (cell_subset_phaseBox d hx))
  exact hb.trans ((le_max_right 0 _).trans
    ((Finset.single_le_sum (fun b _ => le_max_left 0 (B b)) (Finset.mem_univ a)).trans (by linarith)))

private theorem uniform_dirichlet_energy (hE : LiftHomogeneousEnergy.Stmt) (hd : 2 ≤ d)
    {A : Coeff d m} {ℓ : ℝ} (hA : SmoothCoefficients A) (hℓ : Elliptic ℓ A)
    {g : Field d m} (hg : TorusSmooth g) (r : ℕ) :
    ∃ K ≥ 0, ∀ n : Point d, ‖n‖ = 1 → ∀ v, DirichletLift A n g v →
      liftGradJet n v r ≤ K := by
  obtain ⟨M, hM, hAM⟩ := fixedCoefficientBound hA r
  obtain ⟨B, hB, hBg⟩ := (TorusSmoothData.proof _ _ hg).2 (r + 1)
  obtain ⟨C, hC, hbound⟩ := hE d r hd m ℓ M hℓ.1 hM
  exact ⟨C * B, mul_nonneg hC.le hB, fun n hn v hv =>
    (hbound A hℓ hA hAM n hn).1 g v B hg hBg hv⟩

private abbrev Jet (d m j : ℕ) := CArg d [×j]→L[ℝ] Value m

private theorem jet_finite (d m j : ℕ) : Module.Finite ℝ (Jet d m j) :=
  Module.Finite.of_injective
    (ContinuousMultilinearMap.toMultilinearMapLinear : Jet d m j →ₗ[ℝ] _)
    ContinuousMultilinearMap.toMultilinearMap_injective

private def cutoff (d : ℕ) (N : ℕ) : Set (CArg d) :=
  Metric.closedBall 0 (N : ℝ) ∩ cylinder d

private theorem cylinder_convex (d : ℕ) : Convex ℝ (cylinder d) := by
  rw [show cylinder d = (univ : Set (Point d)) ×ˢ Ici 0 by ext x; simp [cylinder]]
  exact convex_univ.prod (convex_Ici 0)

private theorem cutoff_compact (d N : ℕ) : IsCompact (cutoff d N) :=
  (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_snd)

private theorem cutoff_convex (d N : ℕ) : Convex ℝ (cutoff d N) :=
  (convex_closedBall ..).inter (cylinder_convex d)

private theorem jet_diff {f : LiftFunction d m} (hf : SmoothNear (cylinder d) f)
    (j : ℕ) {x : CArg d} (hx : x ∈ cylinder d) :
    DifferentiableAt ℝ (iteratedFDeriv ℝ j f) x :=
  (cylinder_smoothAt hf hx).differentiableAt_iteratedFDeriv
    (show (j : ℕ∞ω) < (∞ : ℕ∞ω) from by exact_mod_cast ENat.natCast_lt_top j)

private theorem compact_product_subseq {ι : Type*} [Countable ι]
    {F : ι → Type*} [∀ a, MetricSpace (F a)] {u : ℕ → (a : ι) → F a}
    (h : ∀ a, IsCompact (closure (range fun n => u n a))) :
    ∃ q : (a : ι) → F a, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ a, Tendsto (fun n => u (σ n) a) atTop (𝓝 (q a)) := by
  have hx : ∀ n, u n ∈ univ.pi (fun a => closure (range fun k => u k a)) :=
    fun n => mem_univ_pi.mpr fun a => subset_closure (mem_range_self n)
  obtain ⟨q, _, σ, hσ, hlim⟩ := (isCompact_univ_pi h).tendsto_subseq hx
  exact ⟨q, σ, hσ, fun a => (continuous_apply a).continuousAt.tendsto.comp hlim⟩

private def jetRestrict {f : LiftFunction d m} (hf : SmoothNear (cylinder d) f) (j N : ℕ) :
    BoundedContinuousFunction (cutoff d N) (Jet d m j) :=
  @BoundedContinuousFunction.mkOfCompact (cutoff d N) (Jet d m j) _ _
    (isCompact_iff_compactSpace.mp (cutoff_compact d N))
    ⟨fun x => iteratedFDeriv ℝ j f x, continuousOn_iff_continuous_domRestrict.mp
      fun _ hx => (jet_diff hf j hx.2).continuousAt.continuousWithinAt⟩

private theorem jetRestrict_compact {f : ℕ → LiftFunction d m}
    (hf : ∀ n, SmoothNear (cylinder d) (f n)) (j N : ℕ) {B C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ n x, x ∈ cutoff d N → ‖iteratedFDeriv ℝ j (f n) x‖ ≤ B)
    (hD : ∀ n x, x ∈ cutoff d N → ‖iteratedFDeriv ℝ (j + 1) (f n) x‖ ≤ C) :
    IsCompact (closure (range fun n => jetRestrict (hf n) j N)) := by
  have : Module.Finite ℝ (Jet d m j) := jet_finite d m j
  have : CompactSpace (cutoff d N) := isCompact_iff_compactSpace.mp (cutoff_compact d N)
  refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 (B))
    (isCompact_closedBall _ _) _ ?_ ?_
  · rintro _ x ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hB n x x.2
  · intro x
    have hb1 := hC
    refine Metric.equicontinuousAt_iff.mpr fun ε hε =>
      ⟨ε / (C + 1), by positivity, ?_⟩
    rintro y hy ⟨g, n, rfl⟩
    have h := (cutoff_convex d N).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => jet_diff (hf n) _ hz.2)
      (fun z hz => by simpa only [norm_fderiv_iteratedFDeriv] using hD n z hz)
      y.2 x.2
    have hy' : dist y x * (C + 1) < ε :=
      (lt_div_iff₀ (by positivity)).mp hy
    rw [dist_comm y x] at hy'
    change dist (x : CArg d) (y : CArg d) * _ < ε at hy'
    rw [dist_eq_norm] at hy' ⊢
    change ‖iteratedFDeriv ℝ j (f n) x -
      iteratedFDeriv ℝ j (f n) y‖ < ε
    exact h.trans_lt (by nlinarith [norm_nonneg ((x : CArg d) - y)])

private abbrev CompactJet (d m : ℕ) (j N : ℕ) :=
  BoundedContinuousFunction (cutoff d N) (Jet d m j)

private theorem uniform_limit_restrict {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y]
    [Nonempty Y] {S : Set X} {f : ℕ → X → Y}
    {q : BoundedContinuousFunction S Y} {u : ℕ → BoundedContinuousFunction S Y}
    (hu : ∀ n (x : S), u n x = f n x)
    (hconv : Tendsto u atTop (𝓝 q)) :
    TendstoUniformlyOn f (fun x => limUnder atTop (fun n => f n x)) atTop S := by
  have he (x : S) : limUnder atTop (fun n => f n x) = q x := by
    have h := (BoundedContinuousFunction.lipschitz_eval_const x).continuous.continuousAt.tendsto.comp hconv
    have ht : Tendsto (fun n => f n x) atTop (𝓝 (q x)) := by simpa only [Function.comp_def, hu] using h
    exact ht.limUnder_eq
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hconv) ε hε] with n hn x hx
  rw [← hu n ⟨x, hx⟩, he ⟨x, hx⟩]
  rw [dist_comm]
  exact (BoundedContinuousFunction.dist_coe_le_dist ⟨x, hx⟩).trans_lt hn

private theorem compact_jet_subseq {ι : Type} [Countable ι]
    (f : ℕ → ι → LiftFunction d m) (hf : ∀ n i, SmoothNear (cylinder d) (f n i))
    (B : ℕ → ℕ → ℝ) (hB : ∀ j N, 0 ≤ B j N)
    (hb : ∀ j N n i x, x ∈ cutoff d N → ‖iteratedFDeriv ℝ j (f n i) x‖ ≤ B j N) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ p : ι → CArg d → FormalMultilinearSeries ℝ (CArg d) (Value m),
        (∀ i j N, TendstoUniformlyOn (fun n => iteratedFDeriv ℝ j (f (σ n) i))
          (fun x => p i x j) atTop (cutoff d N)) := by
  classical
  let I := ι × ℕ × ℕ
  let F : I → Type := fun a => BoundedContinuousFunction (cutoff d a.2.2) (Jet d m a.2.1)
  let u (n : ℕ) (a : I) : F a := jetRestrict (hf n a.1) a.2.1 a.2.2
  have hcompact (a : I) : IsCompact (closure (range fun n => u n a)) :=
    jetRestrict_compact (fun n => hf n a.1) _ _ (hB _ _)
      (fun n x hx => hb _ _ n a.1 x hx) (fun n x hx => hb _ _ n a.1 x hx)
  have : Countable I := by dsimp [I]; infer_instance
  let : ∀ a, MetricSpace (F a) := fun a => by dsimp [F]; infer_instance
  obtain ⟨q, σ, hσ, hconv⟩ := compact_product_subseq hcompact
  refine ⟨σ, hσ, (fun i x j => limUnder atTop (fun n => iteratedFDeriv ℝ j (f (σ n) i) x)), ?_⟩
  intro i j N
  exact uniform_limit_restrict (q := q (i, j, N)) (u := fun n => u (σ n) (i, j, N))
    (fun _ _ => rfl) (hconv (i, j, N))

private theorem jet_remainder {f : LiftFunction d m} (hf : SmoothNear (cylinder d) f)
    (j N : ℕ) {C : ℝ}
    (hC : ∀ z ∈ cutoff d N, ‖iteratedFDeriv ℝ (j + 2) f z‖ ≤ C)
    {x y : CArg d} (hx : x ∈ cutoff d N) (hy : y ∈ cutoff d N) :
    ‖iteratedFDeriv ℝ j f y - iteratedFDeriv ℝ j f x -
      (iteratedFDeriv ℝ (j + 1) f x).curryLeft (y - x)‖ ≤ C * ‖y - x‖ ^ 2 := by
  have hc := cutoff_convex d N
  let h := fun z => iteratedFDeriv ℝ j f z
  let h' := fun z => iteratedFDeriv ℝ (j + 1) f z
  let S := segment ℝ x y
  have hSK : S ⊆ cutoff d N := hc.segment_subset hx hy
  have hd (z) (hz : z ∈ S) :
      ‖fderiv ℝ h z - (h' x).curryLeft‖ ≤ C * ‖y - x‖ := by
    have h₁ : ‖h' z - h' x‖ ≤ C * ‖z - x‖ :=
      hc.norm_image_sub_le_of_norm_fderiv_le (fun w hw => jet_diff hf _ hw.2)
        (fun w hw => by rw [norm_fderiv_iteratedFDeriv]; exact hC w hw) hx (hSK hz)
    have h₂ : ‖z - x‖ ≤ ‖y - x‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm]
      have hdist := dist_add_dist_of_mem_segment hz
      rw [dist_comm z x, dist_comm y x]
      linarith [dist_nonneg (x := z) (y := y)]
    have hC₀ := (norm_nonneg _).trans (hC x hx)
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => CArg d) (Value m)
    change ‖L (h' z) - L (h' x)‖ ≤ _
    rw [← L.map_sub, LinearIsometryEquiv.norm_map]
    exact h₁.trans (mul_le_mul_of_nonneg_left h₂ hC₀)
  have hres := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => jet_diff hf j (hSK hz).2) hd (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  simpa only [pow_two, ← mul_assoc] using hres

private theorem limit_taylor {ι : Type} {f : ℕ → ι → LiftFunction d m}
    (hf : ∀ n i, SmoothNear (cylinder d) (f n i))
    {B : ℕ → ℕ → ℝ}
    (hb : ∀ j N n i x, x ∈ cutoff d N → ‖iteratedFDeriv ℝ j (f n i) x‖ ≤ B j N)
    {p : ι → CArg d → FormalMultilinearSeries ℝ (CArg d) (Value m)}
    (hp : ∀ i j N, TendstoUniformlyOn (fun n => iteratedFDeriv ℝ j (f n i))
          (fun x => p i x j) atTop (cutoff d N)) (i : ι) :
    HasFTaylorSeriesUpToOn ∞ (fun x => (p i x 0).curry0) (p i) (cylinder d) := by
  refine ⟨fun _ _ => rfl, ?_, ?_⟩
  · intro j _ x hx
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    have hxN : x ∈ cutoff d N := ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hN.le, hx⟩
    rw [hasFDerivWithinAt_iff_isLittleO]
    refine (IsBigOWith.of_bound (c := B (j + 2) N) ?_).isBigO.trans_isLittleO
      ((isLittleO_pow_sub_sub x (m := 2) (by decide)).mono nhdsWithin_le_nhds)
    have hball : Metric.closedBall (0 : CArg d) (N : ℝ) ∈ 𝓝 x :=
      mem_of_superset (Metric.isOpen_ball.mem_nhds (by simpa using hN)) Metric.ball_subset_closedBall
    filter_upwards [mem_nhdsWithin_of_mem_nhds hball, self_mem_nhdsWithin] with y hy hy'
    have hyN : y ∈ cutoff d N := ⟨hy, hy'⟩
    have h₁ := (hp i j N).tendsto_at hxN
    have h₂ := (hp i j N).tendsto_at hyN
    have hcur :
        Tendsto (fun n => (iteratedFDeriv ℝ (j + 1) (f n i) x).curryLeft (y - x))
          atTop (𝓝 ((p i x (j + 1)).curryLeft (y - x))) :=
      ((ContinuousLinearMap.apply ℝ (Jet d m j) (y - x)).continuous.comp
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => CArg d) (Value m)).continuous)
          |>.continuousAt.tendsto.comp ((hp i (j + 1) N).tendsto_at hxN)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact le_of_tendsto ((h₂.sub h₁).sub hcur).norm (.of_forall fun n =>
      jet_remainder (hf n i) j N (fun z hz => hb (j + 2) N n i z hz) hxN hyN)
  · intro j _ x hx
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    have hxN : x ∈ cutoff d N := ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hN.le, hx⟩
    have hball : Metric.closedBall (0 : CArg d) (N : ℝ) ∈ 𝓝 x :=
      mem_of_superset (Metric.isOpen_ball.mem_nhds (by simpa using hN)) Metric.ball_subset_closedBall
    have h := (hp i j N).continuousOn (.of_forall fun n y hy =>
      (jet_diff (hf n i) j hy.2).continuousAt.continuousWithinAt) x hxN
    exact h.mono_of_mem_nhdsWithin (inter_mem (mem_nhdsWithin_of_mem_nhds hball) self_mem_nhdsWithin)

private def depthIntegrand {F : Type*} (H : CArg d → F) (p : CArg d × ℝ) : F :=
  H (p.1.1, p.1.2 * p.2)

private def fiberOpen {E : Type*} [TopologicalSpace E] (U : Set (E × ℝ)) : Set E :=
  {x | ∀ s ∈ Icc (0 : ℝ) 1, (x, s) ∈ U}

private theorem fiberOpen_isOpen {E : Type*} [TopologicalSpace E] {U : Set (E × ℝ)}
    (hU : IsOpen U) : IsOpen (fiberOpen U) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hsub : {x} ×ˢ Icc (0 : ℝ) 1 ⊆ U := by
    rintro ⟨y, s⟩ ⟨hy, hs⟩
    obtain rfl := mem_singleton_iff.mp hy
    exact hx s hs
  obtain ⟨V, W, hV, _, hxV, hW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hU hsub
  exact mem_of_superset (hV.mem_nhds (hxV rfl)) fun y hy s hs => hVW ⟨hy, hW hs⟩

private def fiberDerivative {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E × ℝ → F) (z : E × ℝ) :
    E →L[ℝ] F := (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ E ℝ)

private theorem fiberIntegral_hasFDeriv {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E × ℝ → F} {U : Set (E × ℝ)} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {x : E} (hx : x ∈ fiberOpen U) :
    HasFDerivAt (fun y => ∫ s in Ioc (0 : ℝ) 1, f (y, s))
      (∫ s in Ioc (0 : ℝ) 1, fiberDerivative f (x, s)) x := by
  let K := Icc (0 : ℝ) 1
  let S := fiberOpen U
  have hS := fiberOpen_isOpen hU
  obtain ⟨L, hL, hxL, hLS⟩ := exists_compact_subset hS hx
  have hdf : ContDiffOn ℝ ∞ (fiberDerivative f) U :=
    (hf.fderiv_of_isOpen hU (by simp)).clm_comp contDiffOn_const
  obtain ⟨M, hM⟩ := (hL.prod (isCompact_Icc : IsCompact K)).bddAbove_image
    (hdf.continuousOn.norm.mono fun ⟨y, s⟩ hy => hLS hy.1 s hy.2)
  have hi {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : E × ℝ → G}
      (hg : ContinuousOn g U) {y : E} (hy : y ∈ S) :
      IntegrableOn (fun s => g (y, s)) (Ioc (0 : ℝ) 1) :=
    ((hg.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun s hs => hy s hs)).integrableOn_compact (isCompact_Icc : IsCompact K)).mono_set Ioc_subset_Icc_self
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun y s => fiberDerivative f (y, s)) (bound := fun _ => M)
    (mem_of_superset (isOpen_interior.mem_nhds hxL) interior_subset)
    (mem_of_superset (hS.mem_nhds hx) fun y hy => show AEStronglyMeasurable _ _ from (hi hf.continuousOn hy).aestronglyMeasurable)
    (show Integrable _ _ from hi (g := f) hf.continuousOn hx)
    (hi (g := fiberDerivative f) hdf.continuousOn hx).aestronglyMeasurable ?_
    (integrableOn_const (by simp [Real.volume_Ioc])) ?_
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))]
      with s hs y hy
    exact hM (mem_image_of_mem _ ⟨hy, Ioc_subset_Icc_self hs⟩)
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))]
      with s hs y hy
    have hd := (hf.contDiffAt (hU.mem_nhds (hLS hy s (Ioc_subset_Icc_self hs)))).differentiableAt (by simp)
    have hpair : HasFDerivAt (fun a : E => (a, s)) (ContinuousLinearMap.inl ℝ E ℝ) y := by
      have he : (fun a : E => (a, s)) = fun a => (ContinuousLinearMap.inl ℝ E ℝ) a + (0, s) :=
        funext fun _ => by simp
      rw [he]
      exact (ContinuousLinearMap.inl ℝ E ℝ).hasFDerivAt.add_const (0, s)
    exact hd.hasFDerivAt.comp y hpair

private theorem fiberIntegral_smooth {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E × ℝ → F} {U : Set (E × ℝ)} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun y => ∫ s in Ioc (0 : ℝ) 1, f (y, s)) (fiberOpen U) := by
  rw [contDiffOn_infty]
  intro j
  induction j generalizing F with
  | zero =>
    exact contDiffOn_zero.2 fun x hx =>
      (fiberIntegral_hasFDeriv hU hf hx).continuousAt.continuousWithinAt
  | succ j ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen (fiberOpen_isOpen hU)]
    refine ⟨fun x hx => (fiberIntegral_hasFDeriv hU hf hx).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    have hdf : ContDiffOn ℝ ∞ (fiberDerivative f) U :=
      (hf.fderiv_of_isOpen hU (by simp)).clm_comp contDiffOn_const
    exact (ih (f := fiberDerivative f) hdf).congr fun x hx => (fiberIntegral_hasFDeriv hU hf hx).fderiv

private def depthPrimitive (H : LiftFunction d m) (z : CArg d) : Value m :=
  ∫ t in (0 : ℝ)..z.2, H (z.1, t)

private theorem depthPrimitive_smooth {H : LiftFunction d m} (hH : SmoothNear (cylinder d) H) :
    SmoothNear (cylinder d) (depthPrimitive H) := by
  obtain ⟨U, hU, hsub, hs⟩ := hH
  let L := fun p : CArg d × ℝ => (p.1.1, p.1.2 * p.2)
  have hL : ContDiff ℝ ∞ L :=
    (contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).mul contDiff_snd)
  let V := L ⁻¹' U
  have hV := hU.preimage hL.continuous
  have hcont : ContDiffOn ℝ ∞ (depthIntegrand H) V :=
    hs.comp hL.contDiffOn fun _ h => h
  refine ⟨fiberOpen V, fiberOpen_isOpen hV, ?_, ?_⟩
  · intro z hz s hs'
    exact hsub (show 0 ≤ z.2 * s from mul_nonneg hz hs'.1)
  · refine (contDiffOn_snd.smul (fiberIntegral_smooth hV hcont)).congr fun z _ => ?_
    have h := intervalIntegral.smul_integral_comp_mul_left
      (f := fun t => H (z.1, t)) (a := (0 : ℝ)) (b := 1) z.2
    rw [mul_zero, mul_one, intervalIntegral.integral_of_le zero_le_one] at h
    exact h.symm

private theorem depth_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : Point d) (hn : ‖n‖ = 1) (u : CArg d → F) (z : CArg d) :
    fderiv ℝ u z (0, 1) = -(∑ i, n i • liftDeriv n i u z) := by
  have hnsum : ∑ i, n i • basis i = n := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, basis] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr n
  have hsum : (∑ i, n i • leafLinear n (basis i)) = -(0, 1) := by
    simp_rw [← map_smul, ← map_sum]
    rw [hnsum, leafLinear_apply]
    simp [project, hn]
  have h := congrArg (fderiv ℝ u z) hsum
  simpa only [map_sum, map_smul, map_neg, leafLinear_basis, liftDeriv, neg_neg] using
    congrArg Neg.neg h.symm

private theorem directional_derivative_symm {u : LiftFunction d m}
    (hu : SmoothNear (cylinder d) u) {z : CArg d} (hz : z ∈ cylinder d)
    (v w : CArg d) :
    fderiv ℝ (fun y => fderiv ℝ u y v) z w =
      fderiv ℝ (fun y => fderiv ℝ u y w) z v := by
  have hc := cylinder_smoothAt hu hz
  have hd := (hc.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).differentiableAt (by simp)
  change fderiv ℝ ((ContinuousLinearMap.apply ℝ (Value m) v) ∘ fderiv ℝ u) z w =
    fderiv ℝ ((ContinuousLinearMap.apply ℝ (Value m) w) ∘ fderiv ℝ u) z v
  rw [((ContinuousLinearMap.apply ℝ (Value m) v).hasFDerivAt.comp z hd.hasFDerivAt).fderiv,
    ((ContinuousLinearMap.apply ℝ (Value m) w).hasFDerivAt.comp z hd.hasFDerivAt).fderiv]
  exact hc.isSymmSndFDerivAt (by simp) w v


private theorem cylinder_fderiv_congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u v : CArg d → F} (h : EqOn u v (cylinder d)) {z : CArg d} (hz : z ∈ cylinder d)
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    fderiv ℝ u z = fderiv ℝ v z := by
  rw [← hu.fderivWithin (cylinder_uniqueDiff d z hz),
    ← hv.fderivWithin (cylinder_uniqueDiff d z hz)]
  exact fderivWithin_congr' h hz

private theorem depth_hasDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : CArg d → F} (hu : SmoothNear (cylinder d) u) (θ : Point d) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => u (θ, s)) (fderiv ℝ u (θ, t) (0, 1)) t :=
  ((cylinder_smoothAt hu (z := (θ, t)) ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    (HasDerivAt.prodMk (hasDerivAt_const t θ) (hasDerivAt_id t))

private theorem trace_tangent {u : LiftFunction d m} (hu : SmoothNear (cylinder d) u)
    {g : Field d m} (hg : ∀ θ, u (θ, 0) = g θ) (θ w : Point d) :
    fderiv ℝ u (θ, 0) (w, 0) = fderiv ℝ g θ w := by
  have h := ((cylinder_smoothAt hu (z := (θ, 0)) (show (θ, (0 : ℝ)) ∈ cylinder d from le_refl (0 : ℝ))).differentiableAt (by simp)).hasFDerivAt.comp
    θ (ContinuousLinearMap.inl ℝ (Point d) ℝ).hasFDerivAt
  have he : u ∘ (ContinuousLinearMap.inl ℝ (Point d) ℝ) = g := funext hg
  rw [he] at h
  exact (congrArg (fun D : Point d →L[ℝ] Value m => D w) h.fderiv).symm

private theorem row_at_trace {u : LiftFunction d m} (hu : SmoothNear (cylinder d) u)
    {g : Field d m} (hg : ∀ θ, u (θ, 0) = g θ) (n θ : Point d) (i : Fin d) :
    liftDeriv n i u (θ, 0) =
      fderiv ℝ g θ (project n (basis i)) - n i • fderiv ℝ u (θ, 0) (0, 1) := by
  rw [liftDeriv, show (project n (basis i), -n i) =
    ((project n (basis i), 0) : CArg d) - n i • (0, 1) by ext <;> simp,
    map_sub, map_smul, trace_tangent hu hg]

private theorem recover_dirichlet_rows {g : Field d m} (hg : TorusSmooth g)
    {n : Point d} (hn : ‖n‖ = 1)
    {F : Fin d → LiftFunction d m} (hF : ∀ i, SmoothNear (cylinder d) (F i))
    (hper : ∀ i t, 0 ≤ t → Periodic (fun θ => F i (θ, t)))
    (hcurl : ∀ i j z, z ∈ cylinder d → liftDeriv n i (F j) z = liftDeriv n j (F i) z)
    (hface : ∀ i θ, F i (θ, 0) =
      fderiv ℝ g θ (project n (basis i)) - n i • (-(∑ j, n j • F j (θ, 0)))) :
    ∃ v : LiftFunction d m, SmoothNear (cylinder d) v ∧
      (∀ t ≥ 0, Periodic (fun θ => v (θ, t))) ∧ (∀ θ, v (θ, 0) = g θ) ∧
      ∀ i, EqOn (liftDeriv n i v) (F i) (cylinder d) := by
  classical
  let H : LiftFunction d m := fun z => -(∑ j, n j • F j z)
  let v : LiftFunction d m := fun z => g z.1 + depthPrimitive H z
  have hH : SmoothNear (cylinder d) H := by
    choose U hU hsub h using hF
    refine ⟨⋂ i, U i, isOpen_iInter_of_finite hU, ?_, ?_⟩
    · exact fun z hz => mem_iInter.mpr fun i => hsub i hz
    · exact (ContDiffOn.sum fun j _ =>
        ((h j).mono (iInter_subset U j)).const_smul (n j)).neg
  obtain ⟨U, hU, hsub, hprim⟩ := depthPrimitive_smooth hH
  have hv : SmoothNear (cylinder d) v := ⟨U, hU, hsub, (hg.1.comp contDiff_fst).contDiffOn.add hprim⟩
  have htrace (θ) : v (θ, 0) = g θ := by simp [v, depthPrimitive]
  have hvertical : EqOn (fun z => fderiv ℝ v z (0, 1)) H (cylinder d) := by
    rintro ⟨θ, t⟩ ht
    have htc (s : ℝ) (hs : 0 ≤ s) : ContinuousAt (fun t => H (θ, t)) s :=
      (cylinder_smoothAt hH (z := (θ, s)) hs).continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)
    have ht' : 0 ≤ t := ht
    have hi : IntervalIntegrable (fun t => H (θ, t)) volume 0 t :=
      (show ContinuousOn (fun t => H (θ, t)) (Icc 0 t) from fun s hs =>
        (htc s hs.1).continuousWithinAt).intervalIntegrable_of_Icc ht'
    obtain ⟨W, hW, hsubW, hHW⟩ := hH
    let Y := (fun s => (θ, s)) ⁻¹' W
    have hY : IsOpen Y := hW.preimage (continuous_const.prodMk continuous_id)
    have hMeas : StronglyMeasurableAtFilter (fun s => H (θ, s)) (𝓝 t) volume :=
      ContinuousAt.stronglyMeasurableAtFilter hY
        (fun s hs => (hHW.contDiffAt (hW.mem_nhds hs)).continuousAt.comp
          (continuousAt_const.prodMk continuousAt_id)) t (hsubW ht)
    have hd := intervalIntegral.integral_hasDerivAt_right hi hMeas (htc t ht')
    exact ((depth_hasDeriv hv θ ht').unique (hd.const_add (g θ)))
  refine ⟨v, hv, ?_, htrace, ?_⟩
  · intro t ht θ a
    change g (θ + lattice a) + (∫ s in (0 : ℝ)..t, H (θ + lattice a, s)) =
      g θ + (∫ s in (0 : ℝ)..t, H (θ, s))
    rw [hg.2 θ a]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht] at hs
    simp only [H, fun j => hper j s hs.1 θ a]
  · intro i z hz
    have hrow : SmoothNear (cylinder d) (liftDeriv n i v) := ⟨U, hU, hsub,
      liftDeriv_smoothOn hU ((hg.1.comp contDiff_fst).contDiffOn.add hprim) n i⟩
    have hgrad (y : CArg d) (hy : y ∈ cylinder d) :
        fderiv ℝ (liftDeriv n i v) y (0, 1) = fderiv ℝ (F i) y (0, 1) := by
      let W : CArg d := (project n (basis i), -n i)
      have h₁ := directional_derivative_symm hv hy W (0, 1)
      change fderiv ℝ (liftDeriv n i v) y (0, 1) =
        fderiv ℝ (fun z => fderiv ℝ v z (0, 1)) y W at h₁
      rw [cylinder_fderiv_congr hvertical hy ?_ ((cylinder_smoothAt hH hy).differentiableAt (by simp))] at h₁
      · rw [h₁, depth_sum n hn (F i) y]
        unfold H
        rw [fderiv_fun_neg, neg_apply]
        congr 1
        have hD : HasFDerivAt (fun z => ∑ j, n j • F j z)
            (∑ j, n j • fderiv ℝ (F j) y) y :=
          HasFDerivAt.fun_sum fun j _ =>
            (((cylinder_smoothAt (hF j) hy).differentiableAt (by simp)).hasFDerivAt).const_smul (n j)
        rw [hD.fderiv, sum_apply]
        exact Finset.sum_congr rfl fun j _ => congrArg (n j • ·) (hcurl i j y hy)
      · exact (ContinuousLinearMap.apply ℝ (Value m) ((0, 1) : CArg d)).differentiableAt.comp y
          (((cylinder_smoothAt hv hy).fderiv_right
            (m := (∞ : ℕ∞ω)) (by simp)).differentiableAt (by simp))
    let w := fun t => liftDeriv n i v (z.1, t) - F i (z.1, t)
    have hzero : w 0 = 0 := by
      change liftDeriv n i v (z.1, 0) - F i (z.1, 0) = 0
      rw [row_at_trace hv htrace]
      have he : fderiv ℝ v (z.1, 0) (0, 1) = H (z.1, 0) := hvertical (le_refl (0 : ℝ))
      rw [he]
      exact sub_eq_zero.mpr (hface i z.1).symm
    have hd (s : ℝ) (hs : s ∈ Ici 0) : HasDerivAt w 0 s := by
      simpa only [hgrad (z.1, s) hs, sub_self, w, Pi.sub_def] using
        (depth_hasDeriv hrow z.1 hs).sub (depth_hasDeriv (hF i) z.1 hs)
    have hb := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun s hs => (hd s hs).differentiableAt) (C := 0)
      (fun s hs => by simp [(hd s hs).deriv]) ((show (0 : ℝ) ∈ Ici 0 from le_refl (0 : ℝ))) (show 0 ≤ z.2 from hz)
    simp only [hzero, sub_zero, zero_mul, norm_le_zero_iff, w, sub_eq_zero] at hb
    simpa only [Prod.mk.eta] using hb


private def coefficientShift (n : Point d) : CArg d →L[ℝ] Point d :=
  ContinuousLinearMap.fst ℝ _ _ - (ContinuousLinearMap.snd ℝ (Point d) ℝ).smulRight n

private def rowDiv (A : Coeff d m) (z : CArg d) (n : Point d) (f : Fin d → Value m)
    (J : Fin d → CArg d →L[ℝ] Value m) (α : Fin m) : ℝ :=
  ∑ i, ∑ j, ∑ β, (
    fderiv ℝ (fun y => A y i j α β) (coefficientShift n z)
      (coefficientShift n (leafLinear n (basis i))) * f j β +
    A (coefficientShift n z) i j α β * J j (leafLinear n (basis i)) β)

private theorem continuous_leafDirection (i : Fin d) :
    Continuous (fun n : Point d => leafLinear n (basis i)) := by
  simp only [leafLinear_basis, project]
  fun_prop

private theorem tendsto_clm_eval {E F I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter I} {g : I → E →L[ℝ] F} {g₀ : E →L[ℝ] F} {x : I → E} {x₀ : E}
    (hg : Tendsto g l (𝓝 g₀)) (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun i => g i (x i)) l (𝓝 (g₀ x₀)) :=
  (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp (hg.prodMk_nhds hx)

private theorem rowDiv_tendsto {A : Coeff d m} (hA : SmoothCoefficients A) (z : CArg d)
    {n : ℕ → Point d} {n₀ : Point d} (hn : Tendsto n atTop (𝓝 n₀))
    {f : ℕ → Fin d → Value m} {f₀ : Fin d → Value m}
    (hf : ∀ j, Tendsto (fun k => f k j) atTop (𝓝 (f₀ j)))
    {J : ℕ → Fin d → CArg d →L[ℝ] Value m} {J₀ : Fin d → CArg d →L[ℝ] Value m}
    (hJ : ∀ j, Tendsto (fun k => J k j) atTop (𝓝 (J₀ j))) (α : Fin m) :
    Tendsto (fun k => rowDiv A z (n k) (f k) (J k) α) atTop (𝓝 (rowDiv A z n₀ f₀ J₀ α)) := by
  have hL (i) := (continuous_leafDirection i).continuousAt.tendsto.comp hn
  have hs : Continuous (fun p : Point d × CArg d => coefficientShift p.1 p.2) := by
    change Continuous (fun p : Point d × CArg d => p.2.1 - p.2.2 • p.1)
    fun_prop
  have hs₀ := hs.continuousAt.tendsto.comp (hn.prodMk_nhds (tendsto_const_nhds (x := z)))
  have hs₁ (i) := hs.continuousAt.tendsto.comp (hn.prodMk_nhds (hL i))
  unfold rowDiv
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    tendsto_finsetSum _ fun β _ => ?_
  have hA₀ := (hA.2 i j α β).continuous.continuousAt.tendsto.comp hs₀
  have hA₁ := ((hA.2 i j α β).fderiv_right (m := 0) (by simp)).continuous.continuousAt.tendsto.comp hs₀
  exact (tendsto_clm_eval hA₁ (hs₁ i)).mul ((EuclideanSpace.proj β).continuous.continuousAt.tendsto.comp (hf j)) |>.add
    (hA₀.mul ((EuclideanSpace.proj β).continuous.continuousAt.tendsto.comp (tendsto_clm_eval (hJ j) (hL i))))

private theorem liftEquation_rowDiv {A : Coeff d m} (hA : SmoothCoefficients A)
    (n : Point d) {u : LiftFunction d m} (hu : LiftClass n u) {z : CArg d}
    (hz : z ∈ cylinder d) (α : Fin m) :
    (∑ i, liftDeriv n i (liftFlux A n u i) z) α =
      rowDiv A z n (fun j => liftDeriv n j u z) (fun j => fderiv ℝ (liftDeriv n j u) z) α := by
  let proj := EuclideanSpace.proj (𝕜 := ℝ) α
  have hrow j : DifferentiableAt ℝ (liftDeriv n j u) z :=
    (cylinder_smoothAt (row_smooth_periodic hu j).1 hz).differentiableAt (by simp)
  change proj (∑ i, liftDeriv n i (liftFlux A n u i) z) = _
  rw [map_sum]
  unfold rowDiv
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨U, hU, hsub, hUu⟩ := hu.1
  have hF := ((liftFlux_smoothOn hA hU hUu n i).contDiffAt (hU.mem_nhds (hsub hz))).differentiableAt (by simp)
  have hproj := (proj.hasFDerivAt.comp z hF.hasFDerivAt).fderiv
  rw [liftDeriv, ← leafLinear_basis, ← ContinuousLinearMap.comp_apply, ← hproj]
  change fderiv ℝ (fun y => ∑ j, ∑ β,
    A (coefficientShift n y) i j α β * liftDeriv n j u y β) z _ = _
  have hCoeff (j β) := ((hA.2 i j α β).differentiable (by simp)
    (coefficientShift n z)).hasFDerivAt.comp z (coefficientShift n).hasFDerivAt
  have hValue (j β) := (EuclideanSpace.proj β).hasFDerivAt.comp z (hrow j).hasFDerivAt
  have hCoeff' (j β) : HasFDerivAt (fun y => A (coefficientShift n y) i j α β)
      ((fderiv ℝ (fun y => A y i j α β) (coefficientShift n z)).comp (coefficientShift n)) z := hCoeff j β
  have hValue' (j β) : HasFDerivAt (fun y => liftDeriv n j u y β)
      ((EuclideanSpace.proj β).comp (fderiv ℝ (liftDeriv n j u) z)) z := hValue j β
  have hD := (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    HasFDerivAt.fun_sum (u := Finset.univ) fun β _ => (hCoeff' j β).mul (hValue' j β)).fderiv
  have he := congrArg (fun D : CArg d →L[ℝ] ℝ => D (leafLinear n (basis i))) hD
  refine he.trans ?_
  simp only [sum_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul, EuclideanSpace.coe_proj]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro β _
  ring

private theorem measurable_phase_cell (d : ℕ) : MeasurableSet (cell d) := by
  have he : cell d = ⋂ i : Fin d, (fun x : Point d => x i) ⁻¹' Ico (0 : ℝ) 1 := by
    ext x
    simp only [cell, mem_ofPred_eq, mem_iInter, mem_preimage]
  rw [he]
  exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage
    (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable

private theorem smooth_jet_measurable {f : LiftFunction d m}
    (hf : SmoothNear (cylinder d) f) (j : ℕ) :
    AEStronglyMeasurable (iteratedFDeriv ℝ j f) (cylinderMeasure d) := by
  rw [cylinderMeasure, torus, Measure.prod_restrict]
  refine (show ContinuousOn (iteratedFDeriv ℝ j f) (cell d ×ˢ Ioi (0 : ℝ)) from
    fun z hz => (jet_diff hf j (le_of_lt hz.2)).continuousAt.continuousWithinAt).aestronglyMeasurable ?_
  exact (measurable_phase_cell d).prod measurableSet_Ioi

private theorem jet_memLp_limit {F : ℕ → LiftFunction d m} {G : LiftFunction d m}
    (hG : SmoothNear (cylinder d) G) (j : ℕ)
    (hF : ∀ k, MemLp (iteratedFDeriv ℝ j (F k)) 2 (cylinderMeasure d))
    {K : ℝ} (hK : ∀ k, normLp 2 (cylinderMeasure d) (iteratedFDeriv ℝ j (F k)) ≤ K)
    (h : ∀ z ∈ cylinder d, Tendsto (fun k => iteratedFDeriv ℝ j (F k) z)
      atTop (𝓝 (iteratedFDeriv ℝ j G z))) :
    MemLp (iteratedFDeriv ℝ j G) 2 (cylinderMeasure d) := by
  have hbound (k : ℕ) : eLpNorm (iteratedFDeriv ℝ j (F k)) 2 (cylinderMeasure d) ≤ ENNReal.ofReal K := by
    have hk := hK k
    unfold normLp exponent at hk
    rw [show ENNReal.ofReal 2 = 2 by norm_num, ← toReal_eLpNorm] at hk
    exact (ENNReal.ofReal_toReal (hF k).eLpNorm_ne_top).symm.le.trans (ENNReal.ofReal_le_ofReal hk)
  have hlim : ∀ᵐ z ∂cylinderMeasure d,
      Tendsto (fun k => iteratedFDeriv ℝ j (F k) z) atTop
        (𝓝 (iteratedFDeriv ℝ j G z)) := by
    rw [cylinderMeasure, torus, Measure.prod_restrict]
    have hs : MeasurableSet (cell d ×ˢ Ioi (0 : ℝ)) :=
      (measurable_phase_cell d).prod measurableSet_Ioi
    filter_upwards [ae_restrict_mem (μ := volume) hs] with z hz
    exact h z (le_of_lt hz.2)
  exact (Lp.eLpNorm_le_of_ae_tendsto (.of_forall hbound)
    (fun k => (hF k).aestronglyMeasurable) (smooth_jet_measurable hG j) hlim).trans_lt
      ENNReal.ofReal_lt_top

private theorem zero_liftFluxData (d m : ℕ) :
    LiftFluxData (fun (_ : Fin d) (_ : CArg d) => (0 : Value m)) := by
  intro i
  refine ⟨⟨univ, isOpen_univ, subset_univ _, contDiff_const.contDiffOn⟩, fun _ _ _ _ => rfl, ?_⟩
  intro j
  rw [iteratedFDeriv_fun_zero]
  exact MemLp.zero (α := CArg d) (ε := Jet d m j) (p := 2) (μ := cylinderMeasure d)

private theorem dirichlet_unique (hU : LiftForcedUnique.Stmt) {A : Coeff d m} {ℓ : ℝ}
    (hA : SmoothCoefficients A) (hℓ : Elliptic ℓ A) {n : Point d} (hn : ‖n‖ = 1)
    {g : Field d m} {u v : LiftFunction d m}
    (hu : DirichletLift A n g u) (hv : DirichletLift A n g v) :
    EqOn u v (cylinder d) := by
  let G : Fin d → LiftFunction d m := fun _ _ => 0
  have hG : LiftFluxData G := zero_liftFluxData d m
  have hF {w} (hw : DirichletLift A n g w) : LiftForced .dirichlet A n g G w := by
    refine ⟨hG, hw.1, ?_, hw.2.2⟩
    simpa only [G, sub_zero, LiftEquation] using hw.2.1
  exact hU d m A ℓ hA hℓ .dirichlet n hn (by simp) g G u v (hF hu) (hF hv)

private theorem gradJet_component {R : ℕ} {n : Point d} {v : LiftFunction d m}
    (i : Fin d) (j : Fin (R + 1)) :
    normLp 2 (cylinderMeasure d) (iteratedFDeriv ℝ j.val (liftDeriv n i v)) ≤ liftGradJet n v R := by
  unfold liftGradJet normLp
  exact (Finset.single_le_sum
    (f := fun j : Fin (R + 1) => lpNorm (iteratedFDeriv ℝ j.val (liftDeriv n i v))
      (exponent 2) (cylinderMeasure d)) (fun _ _ => lpNorm_nonneg) (Finset.mem_univ j)).trans
    (Finset.single_le_sum
      (f := fun k => ∑ j : Fin (R + 1), lpNorm (iteratedFDeriv ℝ j.val (liftDeriv n k v))
        (exponent 2) (cylinderMeasure d))
      (fun _ _ => Finset.sum_nonneg fun _ _ => lpNorm_nonneg) (Finset.mem_univ i))

private theorem cylinder_jet_congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u v : CArg d → F} (h : EqOn u v (cylinder d)) (hu : SmoothNear (cylinder d) u)
    (hv : SmoothNear (cylinder d) v) (j : ℕ) :
    EqOn (iteratedFDeriv ℝ j u) (iteratedFDeriv ℝ j v) (cylinder d) := by
  intro x hx
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv (cylinder_uniqueDiff d)
    ((cylinder_smoothAt hu hx).of_le (by simp)) hx,
    ← iteratedFDerivWithin_eq_iteratedFDeriv (cylinder_uniqueDiff d)
    ((cylinder_smoothAt hv hx).of_le (by simp)) hx]
  exact iteratedFDerivWithin_congr h hx j

private theorem dirichletTraceSeq
    (hE : LiftHomogeneousEnergy.Stmt) (hExt : LiftSmoothExtension.Stmt) (hU : LiftForcedUnique.Stmt)
    (hd : 2 ≤ d) {A : Coeff d m} {ℓ : ℝ} (hA : SmoothCoefficients A) (hℓ : Elliptic ℓ A)
    {g : Field d m} (hg : TorusSmooth g)
    {n₀ : Point d} {v₀ : LiftFunction d m} (hn₀ : ‖n₀‖ = 1) (hv₀ : DirichletLift A n₀ g v₀)
    (n : ℕ → Point d) (v : ℕ → LiftFunction d m) (hn : ∀ k, ‖n k‖ = 1)
    (hv : ∀ k, DirichletLift A (n k) g (v k)) (hlim : Tendsto n atTop (𝓝 n₀)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ i,
      TendstoUniformlyOn (fun k θ => liftDeriv (n (σ k)) i (v (σ k)) (θ, 0))
        (fun θ => liftDeriv n₀ i v₀ (θ, 0)) atTop (phaseBox d) := by
  classical
  let f := fun k i => liftDeriv (n k) i (v k)
  have hfs k i := (row_smooth_periodic (hv k).1 i).1
  choose K hK henergy using uniform_dirichlet_energy hE hd hA hℓ hg
  choose C hC hslab using fun j => liftGradSlab d j m
  let B := fun j => C j * K (j + d + 3)
  have hB (j) : 0 ≤ B j := mul_nonneg (hC j).le (hK _)
  have hbound j N k i z (hz : z ∈ cutoff d N) :
      ‖iteratedFDeriv ℝ j (f k i) z‖ ≤ B j :=
    ((hslab j (n k) (v k) (hv k).1).1 i z.1 z.2 hz.2).trans
      (mul_le_mul_of_nonneg_left (henergy _ (n k) (hn k) (v k) (hv k)) (hC j).le)
  obtain ⟨σ, hσ, p, hp⟩ := compact_jet_subseq f hfs (fun j _ => B j) (fun j _ => hB j) hbound
  have hpSeries i := limit_taylor (fun k => hfs (σ k))
    (fun j N k => hbound j N (σ k)) hp i
  have hcont i : ContDiffOn ℝ ∞ (fun z => (p i z 0).curry0) (cylinder d) :=
    (hpSeries i).contDiffOn
  choose F hF hEq using fun i => hExt d m (fun z => (p i z 0).curry0) (hcont i)
  have hjet (i j) {z : CArg d} (hz : z ∈ cylinder d) :
      p i z j = iteratedFDeriv ℝ j (F i) z := by
    have ht : HasFTaylorSeriesUpToOn ∞ (F i) (p i) (cylinder d) :=
      { hpSeries i with zero_eq := fun x hx => (hEq i hx).symm }
    rw [ht.eq_iteratedFDerivWithin_of_uniqueDiffOn (by simp) (cylinder_uniqueDiff d) hz,
      iteratedFDerivWithin_eq_iteratedFDeriv (cylinder_uniqueDiff d)
        ((cylinder_smoothAt (hF i) hz).of_le (by simp)) hz]
  have hpoint (i j) {z : CArg d} (hz : z ∈ cylinder d) :
      Tendsto (fun k => iteratedFDeriv ℝ j (f (σ k) i) z) atTop
        (𝓝 (iteratedFDeriv ℝ j (F i) z)) := by
    obtain ⟨N, hN⟩ := exists_nat_ge ‖z‖
    rw [← hjet i j hz]
    exact (hp i j N).tendsto_at ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hN, hz⟩
  have hval (i) {z : CArg d} (hz : z ∈ cylinder d) :
      Tendsto (fun k => f (σ k) i z) atTop (𝓝 (F i z)) := by
    let E := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => CArg d) (Value m) Fin.elim0
    have h := E.continuous.continuousAt.tendsto.comp (hpoint i 0 hz)
    exact h
  have hder (i) {z : CArg d} (hz : z ∈ cylinder d) :
      Tendsto (fun k => fderiv ℝ (f (σ k) i) z) atTop (𝓝 (fderiv ℝ (F i) z)) := by
    let L := continuousMultilinearCurryFin1 ℝ (CArg d) (Value m)
    have hL (U : LiftFunction d m) : L (iteratedFDeriv ℝ 1 U z) = fderiv ℝ U z := by
      apply ContinuousLinearMap.ext
      intro x
      simp [L, continuousMultilinearCurryFin1_apply]
    simpa only [Function.comp_def, hL] using L.continuous.continuousAt.tendsto.comp (hpoint i 1 hz)
  have hnlim := hlim.comp hσ.tendsto_atTop
  have hper i t (ht : 0 ≤ t) θ z :=
    tendsto_nhds_unique
      ((hval i (z := (θ + lattice z, t)) ht).congr' (.of_forall fun k =>
        (row_smooth_periodic (hv (σ k)).1 i).2 t ht θ z))
      (hval i (z := (θ, t)) ht)
  have hcurl i j z (hz : z ∈ cylinder d) :
      liftDeriv n₀ i (F j) z = liftDeriv n₀ j (F i) z := by
    have hd i := (continuous_leafDirection i).continuousAt.tendsto.comp hnlim
    have h₁ := tendsto_clm_eval (hder j hz) (hd i)
    have h₂ := tendsto_clm_eval (hder i hz) (hd j)
    simp only [leafLinear_basis] at h₁ h₂
    exact tendsto_nhds_unique (h₁.congr' (.of_forall fun k => directional_derivative_symm
      (hv (σ k)).1.1 hz _ _)) h₂
  have hfaced i θ :
      F i (θ, 0) = fderiv ℝ g θ (project n₀ (basis i)) -
        n₀ i • (-(∑ j, n₀ j • F j (θ, 0))) := by
    have hz : (θ, (0 : ℝ)) ∈ cylinder d := le_refl (0 : ℝ)
    have hcoord (j) := (EuclideanSpace.proj j).continuous.continuousAt.tendsto.comp hnlim
    have hproj := continuous_fst.continuousAt.tendsto.comp
      ((continuous_leafDirection i).continuousAt.tendsto.comp hnlim)
    have hT := (fderiv ℝ g θ).continuous.continuousAt.tendsto.comp hproj
    have hsum := tendsto_finsetSum Finset.univ fun j _ => (hcoord j).smul (hval j hz)
    refine tendsto_nhds_unique (hval i hz) ((hT.sub ((hcoord i).smul hsum.neg)).congr' (.of_forall ?_))
    intro k
    simpa only [Function.comp_apply, leafLinear_basis, EuclideanSpace.coe_proj, f] using
      (row_at_trace (hv (σ k)).1.1 (hv (σ k)).2.2 (n (σ k)) θ i |>.trans
        (by rw [depth_sum _ (hn (σ k))])).symm
  obtain ⟨w, hw, hwper, hwtrace, hwrow⟩ := recover_dirichlet_rows hg hn₀ hF hper hcurl hfaced
  have hwrow_smooth i : SmoothNear (cylinder d) (liftDeriv n₀ i w) := by
    obtain ⟨U, hU, hsub, hw⟩ := hw
    exact ⟨U, hU, hsub, liftDeriv_smoothOn hU hw n₀ i⟩
  have hzconv i j {z : CArg d} (hz : z ∈ cylinder d) :
      Tendsto (fun k => iteratedFDeriv ℝ j (f (σ k) i) z) atTop
        (𝓝 (iteratedFDeriv ℝ j (liftDeriv n₀ i w) z)) := by
    rw [cylinder_jet_congr (hwrow i) (hwrow_smooth i) (hF i) j hz]
    exact hpoint i j hz
  have hwclass : LiftClass n₀ w := ⟨hw, hwper, fun i j =>
    jet_memLp_limit (hwrow_smooth i) j (fun k => (hv (σ k)).1.2.2 i j)
      (fun k => (gradJet_component i (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))).trans
        (henergy j (n (σ k)) (hn (σ k)) (v (σ k)) (hv (σ k)))) (fun _ hz => hzconv i j hz)⟩
  have hweq : LiftEquation A n₀ w := by
    intro θ t ht
    ext α
    rw [liftEquation_rowDiv hA n₀ hwclass (z := (θ, t)) ht.le]
    have h := rowDiv_tendsto hA (θ, t) hnlim
      (f := fun k i => f (σ k) i (θ, t)) (J := fun k i => fderiv ℝ (f (σ k) i) (θ, t))
      (f₀ := fun i => liftDeriv n₀ i w (θ, t)) (J₀ := fun i => fderiv ℝ (liftDeriv n₀ i w) (θ, t))
      (fun i => by
      rw [hwrow i (show (θ, t) ∈ cylinder d from ht.le)]
      exact hval i ht.le) (fun i => by
      rw [cylinder_fderiv_congr (hwrow i) (show (θ, t) ∈ cylinder d from ht.le)
        ((cylinder_smoothAt (hwrow_smooth i) (z := (θ, t)) ht.le).differentiableAt (by simp))
        ((cylinder_smoothAt (hF i) (z := (θ, t)) ht.le).differentiableAt (by simp))]
      exact hder i ht.le) α
    exact tendsto_nhds_unique h (tendsto_const_nhds.congr' (.of_forall fun k => by
      change (0 : Value m) α = rowDiv A (θ, t) (n (σ k))
        (fun j => liftDeriv (n (σ k)) j (v (σ k)) (θ, t))
        (fun j => fderiv ℝ (liftDeriv (n (σ k)) j (v (σ k))) (θ, t)) α
      exact (congrArg (fun x : Value m => x α) ((hv (σ k)).2.1 θ t ht).symm).trans
        (liftEquation_rowDiv hA (n (σ k)) (hv (σ k)).1 ht.le α)))
  have heq := dirichlet_unique hU hA hℓ hn₀ ⟨hwclass, hweq, hwtrace⟩ hv₀
  have hface i θ : F i (θ, 0) = liftDeriv n₀ i v₀ (θ, 0) := by
    have hz : (θ, (0 : ℝ)) ∈ cylinder d := le_refl (0 : ℝ)
    rw [← hwrow i hz, liftDeriv, liftDeriv, cylinder_fderiv_congr heq hz
      ((cylinder_smoothAt hw hz).differentiableAt (by simp))
      ((cylinder_smoothAt hv₀.1.1 hz).differentiableAt (by simp))]
  have hc (θ : Point d) : ‖(θ, (0 : ℝ))‖ = ‖θ‖ := by simp [Prod.norm_def]
  obtain ⟨M, hM⟩ := (phaseBox_compact d).bddAbove_image continuous_norm.continuousOn
  obtain ⟨N, hN⟩ := exists_nat_ge M
  refine ⟨σ, hσ, fun i => ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hp i 0 N) ε hε] with k hk θ hθ
  have hz : (θ, (0 : ℝ)) ∈ cutoff d N :=
    ⟨by simpa [Metric.mem_closedBall, dist_zero_right, hc] using
      (hM (mem_image_of_mem _ hθ)).trans hN, le_refl (0 : ℝ)⟩
  have hb := hk (θ, 0) hz
  rw [hjet i 0 hz.2] at hb
  rw [dist_eq_norm] at hb ⊢
  have he : ‖iteratedFDeriv ℝ 0 (f (σ k) i) (θ, 0) -
      iteratedFDeriv ℝ 0 (F i) (θ, 0)‖ = ‖f (σ k) i (θ, 0) - F i (θ, 0)‖ := by
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub,
      LinearIsometryEquiv.norm_map]
  rw [norm_sub_rev, he, hface] at hb
  rw [norm_sub_rev]
  exact hb

/-- The affine leaf transports the gradient, flux, and boundary signs. -/
public theorem LiftLeafCalculus.proof : LiftLeafCalculus.Stmt := liftLeafCalculus

/-- Phase Sobolev and the unit-interval depth trace control the stipulated slab norms. -/
public theorem LiftGradSlab.proof : LiftGradSlab.Stmt := liftGradSlab

/-- AKMP L1598–1607 and SZ17 L565–605. Compactness preserves the Dirichlet
trace and finite projected energy through every unit normal. -/
public theorem LiftDirichletTraceContinuous.of_inputs
    (hE : LiftHomogeneousEnergy.Stmt) (hExt : LiftSmoothExtension.Stmt)
    (hU : LiftForcedUnique.Stmt) : LiftDirichletTraceContinuous.Stmt := by
  intro d m hd _ A ℓ hA hℓ g hg n₀ v₀ hn₀ hv₀ ε hε
  by_contra! h
  have hbad (k : ℕ) := h (1 / ((k : ℝ) + 1)) (by positivity)
  choose n v hn hdist hv i θ herr using hbad
  have hlim : Tendsto n atTop (𝓝 n₀) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have H : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun k => by rw [dist_eq_norm]; exact (hdist k).le) H
  obtain ⟨σ, hσ, htrace⟩ := dirichletTraceSeq hE hExt hU hd hA hℓ hg hn₀ hv₀ n v hn hv hlim
  have hgood := eventually_all.mpr fun j => Metric.tendstoUniformlyOn_iff.mp (htrace j) ε hε
  obtain ⟨k, hk⟩ := hgood.exists
  obtain ⟨x, hx, a, he⟩ := TorusCellRepresentative.proof d (θ (σ k))
  have hlt := hk (i (σ k)) x (cell_subset_phaseBox d hx)
  rw [dist_eq_norm] at hlt
  have hc := (row_smooth_periodic (hv (σ k)).1 (i (σ k))).2 0 (le_refl 0) x a
  have hc₀ := (row_smooth_periodic hv₀.1 (i (σ k))).2 0 (le_refl 0) x a
  have hh := herr (σ k)
  rw [he] at hh
  change liftDeriv (n (σ k)) (i (σ k)) (v (σ k)) (x + lattice a, 0) = _ at hc
  change liftDeriv n₀ (i (σ k)) v₀ (x + lattice a, 0) = _ at hc₀
  rw [hc, hc₀, norm_sub_rev] at hh
  exact (not_lt_of_ge hh) hlt

end BoundaryLayers
