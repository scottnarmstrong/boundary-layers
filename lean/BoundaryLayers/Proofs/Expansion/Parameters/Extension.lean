/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Expansion.Estimates
import all BoundaryLayers.Proofs.Lift.SmoothRepresentative.SmoothRepresentative
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Smooth extension across the depth `t = 0` of periodic fields which depend on a parameter.
Expansion paper, the rule for parameters in Section 4.3. -/

open Set Filter Metric
open scoped BigOperators ContDiff Topology Manifold

noncomputable section

namespace BoundaryLayers.Parameters

variable {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The extension across a flat face of `LiftSmoothExtension`, on a general finite dimensional face. -/
public theorem smooth_extension {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (v : E × ℝ → F) (hv : ContDiffOn ℝ ∞ v {z | 0 ≤ z.2}) :
    ∃ u : E × ℝ → F, ContDiff ℝ ∞ u ∧ EqOn u v {z | 0 ≤ z.2} := by
  have hset : {z : E × ℝ | 0 ≤ z.2} = rightHalf E := by ext z; simp [rightHalf]
  rw [hset] at hv ⊢
  let a (j : ℕ) (x : E) := halfJets v j (x, 0)
  have ha (j : ℕ) : ContDiff ℝ ∞ (a j) := by
    rw [← contDiffOn_univ]
    exact (halfJets_smooth hv j).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun x _ => by simp [rightHalf])
  obtain ⟨g, hg, hgj⟩ := depth_borel a ha
  let R (j : ℕ) := halfJets v j - fullJets g j
  have hR (j : ℕ) : ContDiffOn ℝ ∞ (R j) (rightHalf E) :=
    (halfJets_smooth hv j).sub (fullJets_smooth hg j).contDiffOn
  have hz (j : ℕ) (x : E) : R j (x, 0) = 0 := by
    change a j x - fullJets g j (x, 0) = 0
    rw [sub_eq_zero, show fullJets g j (x, 0) = _ from congrFun (fullJets_slice hg j x) 0,
      hgj]
  have hd (j : ℕ) : EqOn (R (j + 1)) (depthWithin (R j)) (rightHalf E) := by
    intro z h
    change depthWithin (halfJets v j) z - fderiv ℝ (fullJets g j) z (0, 1) = _
    unfold depthWithin R
    rw [fderivWithin_sub (half_unique z h)
      ((halfJets_smooth hv j).differentiableOn (by simp) z h)
      ((fullJets_smooth hg j).differentiable (by simp) z).differentiableWithinAt,
      fderivWithin_eq_fderiv (half_unique z h) ((fullJets_smooth hg j).differentiable (by simp) z)]
    rfl
  have hs := hg.add (zeroGlue_smooth hR hz hd)
  refine ⟨fun z => g z + zeroGlue (R 0) z, hs, ?_⟩
  intro z h
  change g z + (if 0 ≤ z.2 then v z - g z else 0) = v z
  rw [ite_eq_left (show 0 ≤ z.2 from h.2)]
  abel

/-- A smooth extension to all depths, over an open set of parameters. -/
private theorem param_extension {U : Set (Point d)} (hU : IsOpen U) (v : Point d × Point d × ℝ → F)
    (hv : ContDiffOn ℝ ∞ v (depthSet U)) :
    ∃ u : Point d × Point d × ℝ → F, ContDiffOn ℝ ∞ u (U ×ˢ univ) ∧ EqOn u v (depthSet U) := by
  classical
  -- local extensions, after a cut-off in the parameter
  have loc : ∀ p₀ ∈ U, ∃ r > 0, Metric.ball p₀ r ⊆ U ∧ ∃ u : Point d × Point d × ℝ → F, ContDiff ℝ ∞ u ∧
      ∀ x, x.1 ∈ Metric.ball p₀ r → 0 ≤ x.2.2 → u x = v x := by
    intro p₀ hp₀
    obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.mp hU p₀ hp₀
    let χ : ContDiffBump p₀ := ⟨R / 4, R / 2, by positivity, by linarith⟩
    have hχU : tsupport χ ⊆ U := by
      rw [χ.tsupport_eq]
      exact (closedBall_subset_ball (half_lt_self hR)).trans hRU
    let w : (Point d × Point d) × ℝ → F := fun x => χ x.1.1 • v (x.1.1, x.1.2, x.2)
    have hw : ContDiffOn ℝ ∞ w {z | 0 ≤ z.2} := by
      intro x hx
      by_cases hxU : x.1.1 ∈ U
      · have ha : ContDiff ℝ ∞ fun x : (Point d × Point d) × ℝ => (x.1.1, x.1.2, x.2) := by fun_prop
        have hm : MapsTo (fun x : (Point d × Point d) × ℝ => (x.1.1, x.1.2, x.2))
            ({z | 0 ≤ z.2} ∩ (fun x => x.1.1) ⁻¹' U) (depthSet U) := fun y hy => ⟨hy.2, hy.1⟩
        have h1 := (hv.comp ha.contDiffOn hm) x ⟨hx, hxU⟩
        have h2 : ContDiffWithinAt ℝ ∞ (fun x => v (x.1.1, x.1.2, x.2)) {z | 0 ≤ z.2} x :=
          (contDiffWithinAt_inter ((hU.preimage (by fun_prop :
            Continuous fun x : (Point d × Point d) × ℝ => x.1.1)).mem_nhds hxU)).mp h1
        exact (χ.contDiff.comp (by fun_prop : ContDiff ℝ ∞
          fun x : (Point d × Point d) × ℝ => x.1.1)).contDiffWithinAt.smul h2
      · have h0 : w =ᶠ[𝓝 x] fun _ => 0 := by
          have : x.1.1 ∉ tsupport χ := fun h => hxU (hχU h)
          have h := notMem_tsupport_iff_eventuallyEq.mp this
          have hc : Tendsto (fun x : (Point d × Point d) × ℝ => x.1.1) (𝓝 x) (𝓝 x.1.1) :=
            (by fun_prop : Continuous fun x : (Point d × Point d) × ℝ => x.1.1).tendsto x
          filter_upwards [hc.eventually h] with y hy
          have hy' : χ y.1.1 = 0 := hy
          simp only [w, hy', zero_smul]
        exact (contDiffAt_const.congr_of_eventuallyEq h0).contDiffWithinAt
    obtain ⟨u, hu, he⟩ := smooth_extension w hw
    refine ⟨R / 4, by positivity, (ball_subset_ball (by linarith)).trans hRU,
      fun x => u ((x.1, x.2.1), x.2.2), hu.comp (by fun_prop), fun x hx ht => ?_⟩
    have h := he (show ((x.1, x.2.1), x.2.2) ∈ {z : (Point d × Point d) × ℝ | 0 ≤ z.2} from ht)
    change u ((x.1, x.2.1), x.2.2) = v x
    rw [h]
    have h1 : χ x.1 = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hx)
    simp only [w, h1, one_smul]
  -- glue them
  let O : TopologicalSpace.Opens (Point d × Point d × ℝ) := ⟨U ×ˢ univ, hU.prod isOpen_univ⟩
  have : LocallyCompactSpace O := O.2.locallyCompactSpace
  let t : O → Set F := fun x => {a | 0 ≤ x.1.2.2 → a = v x.1}
  have ht : ∀ x, Convex ℝ (t x) := by
    intro x a ha b hb α β _ _ hαβ h
    rw [ha h, hb h, ← add_smul, hαβ, one_smul]
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    (I := 𝓘(ℝ, Point d × Point d × ℝ)) (n := (⊤ : ℕ∞)) ht (fun x => by
      obtain ⟨r, hr, hrU, u, hu, he⟩ := loc x.1.1 x.2.1
      refine ⟨(fun y : O => y.1.1) ⁻¹' Metric.ball x.1.1 r, ?_, fun y => u y.1, ?_, fun y hy h => he _ hy h⟩
      · exact (isOpen_ball.preimage (continuous_fst.comp continuous_subtype_val)).mem_nhds
          (mem_ball_self hr)
      · exact (hu.contMDiff.comp contMDiff_subtype_val).contMDiffOn)
  let u : Point d × Point d × ℝ → F := fun x => if h : x ∈ O then g ⟨x, h⟩ else 0
  refine ⟨u, fun x hx => ?_, fun x hx => ?_⟩
  · have hxO : x ∈ O := hx
    have h1 : ContMDiffAt 𝓘(ℝ, Point d × Point d × ℝ) 𝓘(ℝ, F) ∞ (fun y : O => u y.1) ⟨x, hxO⟩ := by
      have : (fun y : O => u y.1) = g := by
        funext y
        exact dite_eq_left y.2
      rw [this]
      exact g.contMDiff _
    have h2 := contMDiffAt_subtype_iff.mp h1
    exact (contMDiffAt_iff_contDiffAt.mp h2).contDiffWithinAt
  · have hxO : x ∈ O := ⟨hx.1, mem_univ _⟩
    change (if h : x ∈ O then g ⟨x, h⟩ else 0) = v x
    rw [dite_eq_left hxO]
    exact hg ⟨x, hxO⟩ hx.2

/-! ## Periodicity -/

private theorem finite_lattice (C : ℝ) : {k : Fin d → ℤ | ‖lattice k‖ ≤ C}.Finite := by
  refine (Set.Finite.pi' fun _ : Fin d => Set.finite_Icc (-⌈C⌉) ⌈C⌉).subset fun k hk i => ?_
  have h : |(k i : ℝ)| ≤ C := by
    have := (PiLp.norm_apply_le (lattice k) i).trans hk
    simpa [lattice, vec] using this
  have h1 := h.trans (Int.le_ceil C)
  rw [abs_le] at h1
  exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩

private theorem lattice_add' (k c : Fin d → ℤ) : lattice (k + c) = lattice k + lattice c := by
  ext i
  simp [lattice, vec]

/-- A smooth extension over an open set of parameters which is periodic in the phase. -/
public theorem periodic_extension {U : Set (Point d)} (hU : IsOpen U) (v : Point d × Point d × ℝ → F)
    (hv : ContDiffOn ℝ ∞ v (depthSet U)) (hp : ∀ p ∈ U, ∀ t ≥ 0, Periodic fun y => v (p, y, t)) :
    ∃ W : Point d × Point d × ℝ → F, ContDiffOn ℝ ∞ W (U ×ˢ univ) ∧
      (∀ p t, Periodic fun y => W (p, y, t)) ∧ EqOn W v (depthSet U) := by
  classical
  obtain ⟨u, hu, he⟩ := param_extension hU v hv
  let b : ContDiffBump (0 : Point d) := ⟨d + 1, d + 2, by positivity, by linarith⟩
  have hb0 : ∀ y : Point d, d + 2 ≤ ‖y‖ → b y = 0 := fun y hy =>
    b.zero_of_le_dist (by simpa [dist_zero_right] using hy)
  let S : Point d → ℝ := fun y => ∑' k : Fin d → ℤ, b (y + lattice k)
  let P : Point d × Point d × ℝ → F := fun x =>
    ∑' k : Fin d → ℤ, b (x.2.1 + lattice k) • u (x.1, x.2.1 + lattice k, x.2.2)
  have near : ∀ y₀ : Point d, ∃ s : Finset (Fin d → ℤ), ∀ y ∈ Metric.ball y₀ 1, ∀ k ∉ s,
      b (y + lattice k) = 0 := by
    intro y₀
    refine ⟨(finite_lattice (d := d) (‖y₀‖ + d + 3)).toFinset, fun y hy k hk => hb0 _ ?_⟩
    rw [Set.Finite.mem_toFinset, mem_ofPred_eq, not_le] at hk
    have h1 : ‖y‖ ≤ ‖y₀‖ + 1 := by
      have := norm_le_norm_add_norm_sub' y y₀
      rw [mem_ball, dist_eq_norm] at hy
      linarith
    have h2 := norm_sub_le (y + lattice k) y
    rw [add_sub_cancel_left] at h2
    linarith
  have hSsm : ContDiff ℝ ∞ S := by
    refine contDiff_iff_contDiffAt.mpr fun y₀ => ?_
    obtain ⟨s, hs⟩ := near y₀
    have h : ContDiff ℝ ∞ fun y => ∑ k ∈ s, b (y + lattice k) :=
      ContDiff.sum fun k _ => b.contDiff.comp (contDiff_id.add contDiff_const)
    refine h.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds y₀ one_pos] with y hy
    exact tsum_eq_sum (hs y hy)
  have hS1 : ∀ y, 1 ≤ S y := by
    intro y
    obtain ⟨s, hs⟩ := near y
    have hsum : Summable fun k : Fin d → ℤ => b (y + lattice k) :=
      summable_of_ne_finset_zero (hs y (mem_ball_self one_pos))
    let k₀ : Fin d → ℤ := fun i => -⌊y i⌋
    have h1 : b (y + lattice k₀) = 1 := by
      refine b.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr ?_)
      have hc : ∀ i, ‖(y + lattice k₀) i‖ ≤ 1 := by
        intro i
        have he : (y + lattice k₀) i = Int.fract (y i) := by
          simp [lattice, vec, k₀, Int.fract, sub_eq_add_neg]
        rw [he, Real.norm_of_nonneg (Int.fract_nonneg _)]
        exact (Int.fract_lt_one _).le
      have h2 : ‖y + lattice k₀‖ ^ 2 ≤ (d : ℝ) := by
        rw [EuclideanSpace.norm_sq_eq]
        refine (Finset.sum_le_sum fun i _ => pow_le_one₀ (norm_nonneg _) (hc i)).trans ?_
        simp
      change ‖y + lattice k₀‖ ≤ (d : ℝ) + 1
      nlinarith [norm_nonneg (y + lattice k₀), Nat.cast_nonneg (α := ℝ) d]
    exact h1.symm.le.trans (hsum.le_tsum k₀ fun _ _ => b.nonneg)
  have hPsm : ContDiffOn ℝ ∞ P (U ×ˢ univ) := by
    intro x₀ hx₀
    refine ContDiffAt.contDiffWithinAt ?_
    obtain ⟨s, hs⟩ := near x₀.2.1
    have h : ContDiffAt ℝ ∞ (fun x : Point d × Point d × ℝ =>
        ∑ k ∈ s, b (x.2.1 + lattice k) • u (x.1, x.2.1 + lattice k, x.2.2)) x₀ := by
      refine ContDiffAt.sum fun k _ => ?_
      have hm : ContDiff ℝ ∞ fun x : Point d × Point d × ℝ => (x.1, x.2.1 + lattice k, x.2.2) := by
        fun_prop
      have hat : ContDiffAt ℝ ∞ u (x₀.1, x₀.2.1 + lattice k, x₀.2.2) :=
        hu.contDiffAt ((hU.prod isOpen_univ).mem_nhds
          (show (x₀.1, x₀.2.1 + lattice k, x₀.2.2) ∈ U ×ˢ univ from ⟨hx₀.1, mem_univ _⟩))
      exact (b.contDiff.comp (by fun_prop : ContDiff ℝ ∞
        fun x : Point d × Point d × ℝ => x.2.1 + lattice k)).contDiffAt.smul
        (hat.comp x₀ hm.contDiffAt)
    refine h.congr_of_eventuallyEq ?_
    have hc : Continuous fun x : Point d × Point d × ℝ => x.2.1 := by fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds (ball_mem_nhds x₀.2.1 one_pos)] with x hx
    refine tsum_eq_sum fun k hk => ?_
    rw [hs x.2.1 hx k hk, zero_smul]
  have hSp : ∀ (c : Fin d → ℤ) y, S (y + lattice c) = S y := by
    intro c y
    refine Eq.trans (tsum_congr fun k => ?_) ((Equiv.addRight c).tsum_eq fun k => b (y + lattice k))
    change b (y + lattice c + lattice k) = b (y + lattice (k + c))
    rw [lattice_add', add_assoc, add_comm (lattice c)]
  have hPp : ∀ (c : Fin d → ℤ) p y t, P (p, y + lattice c, t) = P (p, y, t) := by
    intro c p y t
    refine Eq.trans (tsum_congr fun k => ?_) ((Equiv.addRight c).tsum_eq
      fun k => b (y + lattice k) • u (p, y + lattice k, t))
    change b (y + lattice c + lattice k) • u (p, y + lattice c + lattice k, t) =
      b (y + lattice (k + c)) • u (p, y + lattice (k + c), t)
    rw [lattice_add', add_assoc, add_comm (lattice c)]
  refine ⟨fun x => if x.1 ∈ U then (S x.2.1)⁻¹ • P x else 0, ?_, fun p t y c => ?_, fun x hx => ?_⟩
  · have h : ContDiffOn ℝ ∞ (fun x => (S x.2.1)⁻¹ • P x) (U ×ˢ univ) := by
      refine ContDiffOn.smul (ContDiff.contDiffOn ?_) hPsm
      exact (hSsm.comp (by fun_prop : ContDiff ℝ ∞ fun x : Point d × Point d × ℝ => x.2.1)).inv
        fun x => (lt_of_lt_of_le one_pos (hS1 _)).ne'
    exact h.congr fun x hx => ite_eq_left hx.1
  · change (if p ∈ U then (S (y + lattice c))⁻¹ • P (p, y + lattice c, t) else 0) =
      if p ∈ U then (S y)⁻¹ • P (p, y, t) else 0
    rw [hSp, hPp]
  · obtain ⟨p, y, t⟩ := x
    have hpU : p ∈ U := hx.1
    have htt : 0 ≤ t := hx.2
    have hPv : P (p, y, t) = S y • v (p, y, t) := by
      have h : ∀ k : Fin d → ℤ, b (y + lattice k) • u (p, y + lattice k, t) =
          b (y + lattice k) • v (p, y, t) := by
        intro k
        rw [he (show (p, y + lattice k, t) ∈ depthSet U from ⟨hpU, htt⟩)]
        exact congrArg (b (y + lattice k) • ·) (hp p hpU t htt y k)
      obtain ⟨s, hs⟩ := near y
      have hsum : Summable fun k : Fin d → ℤ => b (y + lattice k) :=
        summable_of_ne_finset_zero (hs y (mem_ball_self one_pos))
      exact (tsum_congr h).trans (hsum.tsum_smul_const _)
    change (if p ∈ U then (S y)⁻¹ • P (p, y, t) else 0) = v (p, y, t)
    rw [ite_eq_left hpU, hPv, inv_smul_smul₀ (lt_of_lt_of_le one_pos (hS1 _)).ne']

end BoundaryLayers.Parameters
