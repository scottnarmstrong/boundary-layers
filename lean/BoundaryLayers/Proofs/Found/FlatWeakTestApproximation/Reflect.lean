/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.FlatRegularity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Even reflection at the flat face in PROOF §1.3. -/

open MeasureTheory Set Filter Metric Function
open scoped ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.FlatWeakTestApproximation

variable {q m : ℕ}

private def sign (i : Fin (q + 1)) : ℝ := if i = Fin.last q then -1 else 1

private theorem sign_mul_self (i : Fin (q + 1)) : sign i * sign i = 1 := by
  by_cases hi : i = Fin.last q <;> simp [sign, hi]

private def reflection (q : ℕ) : Point (q + 1) ≃ₗᵢ[ℝ] Point (q + 1) where
  toFun x := vec fun i => sign i * x i
  invFun x := vec fun i => sign i * x i
  left_inv x := by ext i; change sign i * (sign i * x i) = x i; rw [← mul_assoc, sign_mul_self, one_mul]
  right_inv x := by ext i; change sign i * (sign i * x i) = x i; rw [← mul_assoc, sign_mul_self, one_mul]
  map_add' x y := by ext i; exact mul_add (sign i) (x i) (y i)
  map_smul' c x := by
    ext i
    change sign i * (c * x i) = c * (sign i * x i)
    ring
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change ‖sign i * x i‖ ^ 2 = ‖x i‖ ^ 2
    by_cases hi : i = Fin.last q <;> simp [sign, hi]

private theorem reflection_apply (x : Point (q + 1)) (i : Fin (q + 1)) :
    reflection q x i = sign i * x i := rfl

private theorem reflection_basis (i : Fin (q + 1)) :
    reflection q (basis i) = sign i • basis i := by
  ext j
  change sign j * basis i j = sign i * basis i j
  by_cases hij : j = i
  · subst j
    rfl
  · have hz : basis i j = 0 := by simp [basis, hij]
    rw [hz, mul_zero, mul_zero]

private theorem reflection_last (x : Point (q + 1)) :
    reflection q x (Fin.last q) = -x (Fin.last q) := by simp [reflection_apply, sign]

private theorem reflection_involutive (x : Point (q + 1)) :
    reflection q (reflection q x) = x :=
  (reflection q).left_inv x

private def depth (q : ℕ) : Point (q + 1) →L[ℝ] ℝ :=
  EuclideanSpace.proj (Fin.last q)

private def upper (q : ℕ) : Set (Point (q + 1)) := {x | 0 < depth q x}

private theorem upper_measurable (q : ℕ) : MeasurableSet (upper q) :=
  (isOpen_lt continuous_const (depth q).continuous).measurableSet

private def depthCutoff (n : ℕ) (x : Point (q + 1)) : ℝ :=
  Real.smoothTransition ((n + 1 : ℝ) * depth q x - 1)

private theorem depthCutoff_smooth (n : ℕ) :
    ContDiff ℝ ∞ (depthCutoff (q := q) n) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (depth q).contDiff).sub contDiff_const)

private theorem depthCutoff_deriv (n : ℕ) (i : Fin (q + 1)) (x : Point (q + 1)) :
    derivCoord i (depthCutoff n) x =
      deriv Real.smoothTransition ((n + 1 : ℝ) * depth q x - 1) *
        ((n + 1 : ℝ) * depth q (basis i)) := by
  have h₁ := (((depth q).hasFDerivAt (x := x)).const_mul (n + 1 : ℝ)).sub_const 1
  have h₂ := (Real.smoothTransition.contDiff.differentiable (n := ∞) (by simp)
    ((n + 1 : ℝ) * depth q x - 1)).hasDerivAt
  exact congrArg (fun L : Point (q + 1) →L[ℝ] ℝ => L (basis i))
    (h₂.comp_hasFDerivAt x h₁).fderiv

private theorem depthCutoff_test (n : ℕ) {g : Field (q + 1) m}
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    EnergyTest .dirichlet (upper q) (fun x => depthCutoff n x • g x) := by
  let f : Field (q + 1) m := fun x => depthCutoff n x • g x
  refine ⟨(depthCutoff_smooth n).smul hg, hc.mono' ?_, fun _ => ?_⟩
  · exact fun x hx => subset_closure (fun hz => hx (by simp [hz]))
  · have h : tsupport f ⊆ {x | 1 / (n + 1 : ℝ) ≤ depth q x} := by
      apply closure_minimal _ (isClosed_le continuous_const (depth q).continuous)
      intro x hx
      by_contra! h
      have hlt : depth q x < 1 / (n + 1 : ℝ) := lt_of_not_ge h
      have hn : 0 < (n + 1 : ℝ) := by positivity
      have hzero := Real.smoothTransition.zero_of_nonpos
        (sub_nonpos.mpr (by
          simpa only [mul_comm] using ((lt_div_iff₀ hn).mp hlt).le))
      exact hx (by simp [f, depthCutoff, hzero])
    exact fun x hx => (by positivity : 0 < 1 / (n + 1 : ℝ)).trans_le (h hx)

private theorem transition_deriv_zero {t : ℝ} (ht : 1 < t) :
    deriv Real.smoothTransition t = 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact Real.smoothTransition.one_of_one_le (le_of_lt hx)
  rw [h.deriv_eq, deriv_const]

private theorem transition_deriv_bound :
    ∃ C ≥ 0, ∀ t, ‖deriv Real.smoothTransition t‖ ≤ C := by
  have hc : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) (hc.continuous_deriv (by simp)).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t => ?_⟩
  by_cases hlo : t < 0
  · have h : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hlo] with x hx
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hx)
    rw [h.deriv_eq, deriv_const, norm_zero]
    exact le_max_right _ _
  by_cases hhi : 1 < t
  · rw [transition_deriv_zero hhi, norm_zero]
    exact le_max_right _ _
  exact (hC t ⟨le_of_not_gt hlo, le_of_not_gt hhi⟩).trans (le_max_left _ _)

private theorem depth_basis (i : Fin (q + 1)) :
    depth q (basis i) = if i = Fin.last q then 1 else 0 := by
  change basis i (Fin.last q) = _
  by_cases hi : i = Fin.last q
  · simp [basis, hi]
  · simp [basis, hi, Ne.symm hi]

private theorem basis_norm (i : Fin (q + 1)) : ‖basis i‖ = 1 := by
  change ‖EuclideanSpace.single i (1 : ℝ)‖ = 1
  simp

private theorem cutoff_eventually {x : Point (q + 1)} (hx : x ∈ upper q) :
    ∀ᶠ n : ℕ in atTop, depthCutoff n x = 1 ∧
      ∀ i, derivCoord i (depthCutoff n) x = 0 := by
  have hx' : 0 < depth q x := hx
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / depth q x)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hh : 1 < (n + 1 : ℝ) * depth q x - 1 := by
    have hN' := (div_lt_iff₀ hx').mp hN
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  exact ⟨Real.smoothTransition.one_of_one_le hh.le,
    fun i => by rw [depthCutoff_deriv, transition_deriv_zero hh, zero_mul]⟩

private theorem cutoff_test_deriv (n : ℕ) (i : Fin (q + 1)) (x : Point (q + 1))
    {g : Field (q + 1) m} (hg : ContDiff ℝ ∞ g) :
    derivCoord i (fun y => depthCutoff n y • g y) x =
      depthCutoff n x • derivCoord i g x + derivCoord i (depthCutoff n) x • g x := by
  have h₁ := ((depthCutoff_smooth (q := q) n).differentiable (by simp) x).hasFDerivAt
  have h₂ := (hg.differentiable (by simp) x).hasFDerivAt
  exact congrArg (fun L : Point (q + 1) →L[ℝ] Value m => L (basis i)) (h₁.smul h₂).fderiv

private theorem weak_test_to_face {u : Field (q + 1) m} {W : FluxField (q + 1) m}
    (h : HasWeakGradientOn (upper q) u W) (i : Fin (q + 1))
    (hu : IntegrableOn u (upper q)) (hW : IntegrableOn (fluxRow W i) (upper q))
    (g : Field (q + 1) m) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hface : i = Fin.last q → ∀ x, depth q x = 0 → g x = 0) :
    (∫ x in upper q, inner ℝ (u x) (derivCoord i g x)) =
      -(∫ x in upper q, inner ℝ (fluxRow W i x) (g x)) := by
  obtain ⟨A, hA⟩ := hg.continuous.norm.bddAbove_range_of_hasCompactSupport hc.norm
  obtain ⟨B, hB⟩ := (hg.continuous_fderiv (by simp)).norm.bddAbove_range_of_hasCompactSupport
    (hc.fderiv ℝ).norm
  obtain ⟨C, hC, hCb⟩ := transition_deriv_bound
  have hB0 := (norm_nonneg (fderiv ℝ g 0)).trans (hB (mem_range_self 0))
  have hdg (x : Point (q + 1)) : ‖derivCoord i g x‖ ≤ B := by
    have h := (fderiv ℝ g x).le_opNorm (basis i)
    rw [basis_norm, mul_one] at h
    exact h.trans (hB (mem_range_self x))
  have hboundary (hi : i = Fin.last q) (x : Point (q + 1)) (hx : x ∈ upper q) :
      ‖g x‖ ≤ B * depth q x := by
    let y := x - depth q x • basis (Fin.last q)
    have hy : depth q y = 0 := by simp [y, depth_basis]
    have hxy : x - y = depth q x • basis (Fin.last q) := by simp [y]
    have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (f := g) (fun z _ => hg.differentiable (by simp) z)
      (fun z _ => hB (mem_range_self z)) (mem_univ y) (mem_univ x)
    rwa [hface hi y hy, sub_zero, hxy, norm_smul, basis_norm, mul_one,
      Real.norm_of_nonneg (show 0 ≤ depth q x from hx.le)] at hmv
  let gN := fun n (x : Point (q + 1)) => depthCutoff n x • g x
  have hgN (n : ℕ) := depthCutoff_test n hg hc
  have hgd (n : ℕ) (x : Point (q + 1)) (hx : x ∈ upper q) :
      ‖derivCoord i (gN n) x‖ ≤ B + 2 * C * B := by
    rw [cutoff_test_deriv n i x hg]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, depthCutoff, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      calc
        _ ≤ 1 * B := mul_le_mul (Real.smoothTransition.le_one _) (hdg x) (norm_nonneg _) zero_le_one
        _ = B := one_mul _
    · rw [depthCutoff_deriv]
      by_cases hi : i = Fin.last q
      · have ht : 0 < depth q x := hx
        by_cases hlarge : 1 < (n + 1 : ℝ) * depth q x - 1
        · rw [transition_deriv_zero hlarge, zero_mul, zero_smul, norm_zero]
          positivity
        · have hsmall : (n + 1 : ℝ) * depth q x ≤ 2 := by linarith
          rw [depth_basis, ite_eq_left hi, mul_one, norm_smul, norm_mul,
            Real.norm_of_nonneg (by positivity : 0 ≤ (n + 1 : ℝ))]
          calc
            _ ≤ (C * (n + 1 : ℝ)) * (B * depth q x) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hCb _) (by positivity))
                (hboundary hi x hx) (norm_nonneg _) (by positivity)
            _ = (C * B) * ((n + 1 : ℝ) * depth q x) := by ring
            _ ≤ 2 * C * B := by
              simpa only [mul_comm (C * B) 2, mul_assoc] using
                mul_le_mul_of_nonneg_left hsmall (mul_nonneg hC hB0)
      · rw [depth_basis, ite_eq_right hi, mul_zero, mul_zero, zero_smul, norm_zero]
        positivity
  have ha (n : ℕ) (x : Point (q + 1)) : ‖gN n x‖ ≤ A := by
    rw [show gN n x = depthCutoff n x • g x from rfl, norm_smul,
      depthCutoff, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    simpa only [one_mul] using mul_le_mul (Real.smoothTransition.le_one _)
      (hA (mem_range_self x)) (norm_nonneg _) zero_le_one
  have htests (n : ℕ) := h.2.2 i (gN n) (hgN n)
  have he : ∀ᵐ x ∂volume.restrict (upper q), x ∈ upper q :=
    ae_restrict_mem (upper_measurable q)
  have hleft := tendsto_integral_of_dominated_convergence
    (fun x => ‖u x‖ * (B + 2 * C * B))
    (fun n => (htests n).1.aestronglyMeasurable) (hu.norm.mul_const _)
    (fun n => he.mono fun x hx => (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hgd n x hx) (norm_nonneg _)))
    (he.mono fun x hx => tendsto_const_nhds.congr' ((cutoff_eventually hx).mono fun n hn => by
      change inner ℝ (u x) (derivCoord i g x) = inner ℝ (u x) (derivCoord i (gN n) x)
      rw [cutoff_test_deriv n i x hg, hn.1, hn.2 i, one_smul, zero_smul, add_zero]))
  have hright := tendsto_integral_of_dominated_convergence
    (f := fun x => inner ℝ (fluxRow W i x) (g x)) (fun x => ‖fluxRow W i x‖ * A)
    (fun n => (htests n).2.1.aestronglyMeasurable) (hW.norm.mul_const _)
    (fun n => ae_of_all _ fun x => (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (ha n x) (norm_nonneg _)))
    (he.mono fun x hx => tendsto_const_nhds.congr' ((cutoff_eventually hx).mono fun n hn => by
      change inner ℝ (fluxRow W i x) (g x) = inner ℝ (fluxRow W i x) (depthCutoff n x • g x)
      rw [hn.1, one_smul]))
  exact tendsto_nhds_unique hleft
    (hright.neg.congr fun n => ((htests n).2.2).symm)

private def rowMap (i : Fin (q + 1)) : Vec (Fin (q + 1) × Fin m) →L[ℝ] Value m :=
  (EuclideanSpace.equiv (ι := Fin m) (𝕜 := ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun α => EuclideanSpace.proj (𝕜 := ℝ) (i, α))

private def flipRows (q m : ℕ) : Vec (Fin (q + 1) × Fin m) →L[ℝ] Vec (Fin (q + 1) × Fin m) :=
  (EuclideanSpace.equiv (ι := Fin (q + 1) × Fin m) (𝕜 := ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j => sign j.1 • EuclideanSpace.proj (𝕜 := ℝ) j)

private theorem row_flip (A : Vec (Fin (q + 1) × Fin m)) (i : Fin (q + 1)) :
    rowMap i (flipRows q m A) = sign i • rowMap i A := by
  ext α
  rfl

private theorem integrable_pair {f g : Field (q + 1) m} {μ : Measure (Point (q + 1))}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => inner ℝ (f x) (g x)) μ :=
  (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr
    (hf.coeFn_toLp.and hg.coeFn_toLp |>.mono fun x hx => by dsimp; rw [hx.1, hx.2])

private theorem ref_test_deriv {φ : Field (q + 1) m} (hφ : ContDiff ℝ ∞ φ)
    (i : Fin (q + 1)) (x : Point (q + 1)) :
    derivCoord i (φ ∘ reflection q) x = sign i • derivCoord i φ (reflection q x) := by
  have ha := (hφ.differentiable (by simp) (reflection q x)).hasFDerivAt
  have hb := (reflection q).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := x)
  have hh := congrArg (fun L : Point (q + 1) →L[ℝ] Value m => L (basis i))
    (ha.comp x hb).fderiv
  change derivCoord i (φ ∘ reflection q) x = _ at hh ⊢
  rw [hh]
  change fderiv ℝ φ (reflection q x) (reflection q (basis i)) = _
  rw [reflection_basis, map_smul]
  rfl

private theorem folded_integral {f ψ : Field (q + 1) m} (s : ℝ)
    (hf : MemLp f 2 volume) (hψ : MemLp ψ 2 volume)
    (hf0 : ∀ x ∉ upper q, f x = 0) :
    (∫ x, inner ℝ (f x + s • f (reflection q x)) (ψ x)) =
      ∫ x in upper q, inner ℝ (f x) (ψ x + s • ψ (reflection q x)) := by
  have hμ := (reflection q).measurePreserving
  have h₂ := integrable_pair ((hf.comp_measurePreserving hμ).const_smul s) hψ
  change Integrable (fun x => inner ℝ (s • f (reflection q x)) (ψ x)) at h₂
  simp only [inner_add_left]
  rw [integral_add (integrable_pair hf hψ) h₂]
  have hcomp := hμ.integral_comp
    (reflection q).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
    (fun x => inner ℝ (s • f x) (ψ (reflection q x)))
  simp only [reflection_involutive] at hcomp
  rw [hcomp]
  have h'_ψ := (hψ.comp_measurePreserving hμ).const_smul s
  have h₃ := integrable_pair (hf.mono_measure Measure.restrict_le_self)
    (h'_ψ.mono_measure (ν := volume.restrict (upper q)) Measure.restrict_le_self)
  change Integrable (fun x => inner ℝ (f x) (s • ψ (reflection q x))) _ at h₃
  have heq (k : Field (q + 1) m) :
      (fun x => inner ℝ (f x) (k x)) = (upper q).indicator (fun x => inner ℝ (f x) (k x)) := by
    funext x
    by_cases hx : x ∈ upper q <;> simp [hx, hf0]
  rw [heq ψ, integral_indicator (upper_measurable q)]
  simp only [real_inner_smul_left, inner_add_right]
  rw [integral_add (integrable_pair (hf.mono_measure Measure.restrict_le_self)
    (hψ.mono_measure Measure.restrict_le_self)) h₃]
  simp only [real_inner_smul_right]
  exact congrArg _ (by
    have he := heq (fun x => s • ψ (reflection q x))
    simpa only [integral_indicator (upper_measurable q), real_inner_smul_right] using
      congrArg (fun k : Point (q + 1) → ℝ => ∫ x, k x) he)

private theorem integrable_bounded_support {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Point (q + 1) → F} {r : ℝ}
    (hf : MemLp f 2 volume) (hfs : support f ⊆ closedBall 0 r) : Integrable f := by
  have he : (closedBall (0 : Point (q + 1)) r).indicator f = f :=
    indicator_eq_self.mpr hfs
  rw [← he, integrable_indicator_iff measurableSet_closedBall]
  exact (hf.locallyIntegrable (by norm_num)).integrableOn_isCompact (isCompact_closedBall _ _)

private def foldTest (i : Fin (q + 1)) (φ : Field (q + 1) m) : Field (q + 1) m :=
  φ + sign i • (φ ∘ reflection q)

private theorem foldTest_smooth {φ : Field (q + 1) m} (hφ : ContDiff ℝ ∞ φ)
    (i : Fin (q + 1)) : ContDiff ℝ ∞ (foldTest i φ) := by
  have hcomp : ContDiff ℝ ∞ (φ ∘ reflection q) :=
    hφ.comp (reflection q).toContinuousLinearEquiv.contDiff
  exact hφ.add (ContDiff.const_smul (sign i) hcomp)

private theorem foldTest_support {φ : Field (q + 1) m} (hφ : HasCompactSupport φ)
    (i : Fin (q + 1)) : HasCompactSupport (foldTest i φ) := by
  have hcomp : HasCompactSupport (φ ∘ reflection q) :=
    hφ.comp_homeomorph (reflection q).toContinuousLinearEquiv.toHomeomorph
  exact hφ.add hcomp.smul_left

private theorem foldTest_zero {φ : Field (q + 1) m} {i : Fin (q + 1)} (hi : i = Fin.last q)
    {x : Point (q + 1)} (hx : depth q x = 0) : foldTest i φ x = 0 := by
  have hRx : reflection q x = x := by
    ext j
    rw [reflection_apply]
    by_cases hj : j = Fin.last q
    · subst j
      change x (Fin.last q) = 0 at hx
      simp [hx]
    · simp [sign, hj]
  change φ x + sign i • φ (reflection q x) = 0
  simp [sign, hi, hRx]

private theorem foldTest_deriv {φ : Field (q + 1) m} (hφ : ContDiff ℝ ∞ φ)
    (i : Fin (q + 1)) (x : Point (q + 1)) :
    derivCoord i (foldTest i φ) x = derivCoord i φ x + derivCoord i φ (reflection q x) := by
  have hd := hφ.differentiable (by simp)
  have hcomp : ContDiff ℝ ∞ (φ ∘ reflection q) :=
    hφ.comp (reflection q).toContinuousLinearEquiv.contDiff
  have hr := hcomp.differentiable (by simp)
  change fderiv ℝ (φ + sign i • (φ ∘ reflection q)) x (basis i) = _
  rw [fderiv_add (hd x) ((hr x).const_smul _), fderiv_const_smul (hr x)]
  change derivCoord i φ x + sign i • derivCoord i (φ ∘ reflection q) x = _
  rw [ref_test_deriv hφ, smul_smul, sign_mul_self, one_smul]

private theorem reflected_test {r : ℝ} {u : Field (q + 1) m} {W : FluxField (q + 1) m}
    (h : HasWeakGradientOn (upper q) u W)
    (hu : support u ⊆ upper q ∩ closedBall 0 r)
    (hW : support W ⊆ upper q ∩ closedBall 0 r)
    (hum : MemLp u 2 volume) (hWm : MemLp W 2 volume)
    (i : Fin (q + 1)) {φ : Field (q + 1) m} (hφ : EnergyTest .dirichlet univ φ) :
    (∫ x, inner ℝ (u x + u (reflection q x)) (derivCoord i φ x)) =
      -(∫ x, inner ℝ (fluxRow (fun x => W x + flipRows q m (W (reflection q x))) i x)
        (φ x)) := by
  let Z : FluxField (q + 1) m := fun x => W x + flipRows q m (W (reflection q x))
  have hU0 : ∀ x ∉ upper q, u x = 0 :=
    fun x hx => notMem_support.mp fun h => hx (hu h).1
  have hW0 : ∀ x ∉ upper q, W x = 0 :=
    fun x hx => notMem_support.mp fun h => hx (hW h).1
  have hmφ := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1 (μ := volume) (p := 2)
  have hmφ' : MemLp (derivCoord i φ) 2 volume :=
    ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hφ.2.1.fderiv_apply ℝ (basis i))
  let w := fluxRow W i
  have hmW : MemLp w 2 volume := (rowMap i).comp_memLp' hWm
  have hrow (x : Point (q + 1)) : fluxRow Z i x = w x + sign i • w (reflection q x) := by
    change rowMap i (W x + flipRows q m (W (reflection q x))) = _
    rw [map_add, row_flip]
    rfl
  have hiu : IntegrableOn u (upper q) :=
    (integrable_bounded_support hum (hu.trans inter_subset_right)).integrableOn
  have hiw : IntegrableOn w (upper q) := (integrable_bounded_support hmW (fun x hx => by
    apply hW |>.trans inter_subset_right
    exact fun hz => hx (show rowMap i (W x) = 0 by simp [hz]))).integrableOn
  change (∫ x, inner ℝ (u x + u (reflection q x)) (derivCoord i φ x)) =
    -(∫ x, inner ℝ (fluxRow Z i x) (φ x))
  simp only [hrow]
  rw [show (∫ x, inner ℝ (u x + u (reflection q x)) (derivCoord i φ x)) =
      ∫ x in upper q, inner ℝ (u x) (derivCoord i φ x + derivCoord i φ (reflection q x)) by
    simpa only [one_smul] using folded_integral 1 hum hmφ' hU0, folded_integral (sign i) hmW hmφ
    (fun x hx => show rowMap i (W x) = 0 by simp [hW0 x hx])]
  simp only [← foldTest_deriv hφ.1 i]
  exact weak_test_to_face h i hiu hiw (foldTest i φ) (foldTest_smooth hφ.1 i)
    (foldTest_support hφ.2.1 i) (fun hi _ hx => foldTest_zero hi hx)

public theorem reflect_even {r : ℝ} {u : Field (q + 1) m} {W : FluxField (q + 1) m}
    (h : HasWeakGradientOn (flatRegion q false) u W)
    (hu : support u ⊆ flatRegion q false ∩ closedBall 0 r)
    (hW : support W ⊆ flatRegion q false ∩ closedBall 0 r) :
    ∃ U : Field (q + 1) m, ∃ Z : FluxField (q + 1) m, HasWeakGradientOn univ U Z ∧
      EqOn U u (flatRegion q false) ∧ EqOn Z W (flatRegion q false) ∧
      support U ⊆ closedBall 0 r ∧ support Z ⊆ closedBall 0 r := by
  change HasWeakGradientOn (upper q) u W at h
  let U : Field (q + 1) m := fun x => u x + u (reflection q x)
  let Z : FluxField (q + 1) m := fun x => W x + flipRows q m (W (reflection q x))
  have hglobal {F : Type} [NormedAddCommGroup F] {f : Point (q + 1) → F}
      (hf : MemLp f 2 (volume.restrict (upper q))) (hs : support f ⊆ upper q) :
      MemLp f 2 volume := by
    rw [← indicator_eq_self.mpr hs, memLp_indicator_iff_restrict (upper_measurable q)]
    exact hf
  have hum := hglobal h.1 (hu.trans inter_subset_left)
  have hWm := hglobal h.2.1 (hW.trans inter_subset_left)
  have hμ := (reflection q).measurePreserving
  have hmU : MemLp U 2 volume := hum.add (hum.comp_measurePreserving hμ)
  have hmZ : MemLp Z 2 volume := hWm.add ((flipRows q m).comp_memLp' (hWm.comp_measurePreserving hμ))
  have hsupp {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Point (q + 1) → F}
      (A : F →L[ℝ] F) (hf : support f ⊆ closedBall 0 r) :
      support (fun x => f x + A (f (reflection q x))) ⊆ closedBall 0 r := by
    intro x hx
    by_contra hxo
    have hro : reflection q x ∉ closedBall 0 r := by
      rwa [mem_closedBall_zero_iff, (reflection q).norm_map, ← mem_closedBall_zero_iff]
    exact hx (by simp [notMem_support.mp (fun h => hxo (hf h)),
      notMem_support.mp (fun h => hro (hf h))])
  have hU0 : ∀ x ∉ upper q, u x = 0 :=
    fun x hx => notMem_support.mp fun h => hx (hu h).1
  have hW0 : ∀ x ∉ upper q, W x = 0 :=
    fun x hx => notMem_support.mp fun h => hx (hW h).1
  refine ⟨U, Z, ⟨?_, ?_, ?_⟩, ?_, ?_,
    hsupp (ContinuousLinearMap.id ℝ _) (hu.trans inter_subset_right),
    hsupp (flipRows q m) (hW.trans inter_subset_right)⟩
  · simpa only [Measure.restrict_univ] using hmU
  · simpa only [Measure.restrict_univ] using hmZ
  · intro i φ hφ
    have hmφ := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1 (μ := volume) (p := 2)
    have hmφ' : MemLp (derivCoord i φ) 2 volume :=
      ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hφ.2.1.fderiv_apply ℝ (basis i))
    rw [Measure.restrict_univ]
    exact ⟨integrable_pair hmU hmφ', integrable_pair ((rowMap i).comp_memLp' hmZ) hmφ,
      reflected_test h hu hW hum hWm i hφ⟩
  · intro x hx
    have h : reflection q x ∉ upper q := by
      change ¬ 0 < reflection q x (Fin.last q)
      rw [reflection_last]
      exact not_lt.mpr (neg_nonpos.mpr (le_of_lt (show 0 < depth q x from hx)))
    simp [U, hU0 _ h]
  · intro x hx
    have h : reflection q x ∉ upper q := by
      change ¬ 0 < reflection q x (Fin.last q)
      rw [reflection_last]
      exact not_lt.mpr (neg_nonpos.mpr (le_of_lt (show 0 < depth q x from hx)))
    simp [Z, hW0 _ h]

end BoundaryLayers.FlatWeakTestApproximation
