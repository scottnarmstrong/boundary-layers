/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Rate.WeakNeumann.RateSmoothHOneDense
public import BoundaryLayers.Statements.Found.Integration
public import BoundaryLayers.Statements.Found.Poincare
public import BoundaryLayers.Statements.Found.Trace
public import BoundaryLayers.Statements.Found.Density
import BoundaryLayers.Proofs.Found.CoerciveGradientSpaceSolve.EnergySolve
import BoundaryLayers.Proofs.Found.SurfaceGraphArea.Main
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import BoundaryLayers.Proofs.Found.MultiplicativeTraces.Main
import BoundaryLayers.Proofs.Found.ConvexPoincareAndHardy.PoincareHardy
import BoundaryLayers.Proofs.Found.SmoothAndCompactEnergyDensity.Main
import BoundaryLayers.Proofs.Found.EnergyRepresentativesAndTesting.Main
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The normalized variational Neumann problem. SZ16 L146–164 and L2373–2407
supply the differentiated boundary load. SLN L611–636 supplies compatibility
and the energy argument modulo constants. -/

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology BigOperators

noncomputable section

namespace BoundaryLayers

open WeakNeumannAux

variable {d m : ℕ}

private theorem closureCompact (Ω : Domain d) : IsCompact (closure Ω.interior) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_closure Ω.bounded.closure

private theorem boundaryCompact (Ω : Domain d) : IsCompact (boundary Ω) :=
  (closureCompact Ω).of_isClosed_subset isClosed_frontier frontier_subset_closure

private theorem surfaceFinite (Ω : Domain d) (hd : 2 ≤ d) : IsFiniteMeasure (surface Ω) := by
  obtain ⟨R, hR, hball⟩ := (boundaryCompact Ω).isBounded.subset_ball_lt 0 (0 : Point d)
  obtain ⟨C, _, hC⟩ := DomainSurfaceBall.proof Ω hd
  have heq : surface Ω univ = surface Ω (Metric.ball 0 R) := by
    unfold surface
    rw [Measure.restrict_apply MeasurableSet.univ, Measure.restrict_apply measurableSet_ball,
      univ_inter, inter_eq_right.mpr hball]
  constructor
  rw [heq]
  exact (hC Ω.interior Ω.normal (referenceClass Ω) 0 R hR).trans_lt ENNReal.ofReal_lt_top

private theorem tangentOrthogonal (n : Point d) (i j : Fin d) :
    inner ℝ (tangent n i j) n = 0 := by
  simp [tangent, basis, inner_sub_left, real_inner_smul_left, EuclideanSpace.inner_single_left,
    mul_comm]

private theorem scalarTangentialGreen (ht : TangentialGreen.Stmt)
    (Ω : Domain d) (hd : 2 ≤ d) (i j : Fin d) {u v : Point d → ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    let T := fun x => tangent (Ω.normal x) i j
    Integrable (fun x => fderiv ℝ u x (T x) * v x) (surface Ω) ∧
    Integrable (fun x => u x * fderiv ℝ v x (T x)) (surface Ω) ∧
    (∫ x, fderiv ℝ u x (T x) * v x ∂surface Ω) =
      -(∫ x, u x * fderiv ℝ v x (T x) ∂surface Ω) := by
  let e : Value 1 := EuclideanSpace.single 0 1
  have he : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq]; simp [e]
  have hder (w : Point d → ℝ) (hw : ContDiff ℝ ∞ w) (x y : Point d) :
      fderiv ℝ (fun z => w z • e) x y = fderiv ℝ w x y • e := by
    rw [((hw.differentiable (by simp) x).hasFDerivAt.smul_const e).fderiv]
    rfl
  simpa only [hder _ hu, hder _ hv, real_inner_smul_left, real_inner_smul_right, he, mul_one, one_mul, mul_comm] using
    ht (m := 1) Ω hd i j (fun x => u x • e) (fun x => v x • e)
      ⟨univ, isOpen_univ, subset_univ _, (hu.smul contDiff_const).contDiffOn⟩
      ⟨univ, isOpen_univ, subset_univ _, (hv.smul contDiff_const).contDiffOn⟩

private theorem tangentialDistribution (hs : SurfaceGreen.Stmt) (ht : TangentialGreen.Stmt)
    (Ω : Domain d) (hd : 2 ≤ d) {n : Point d → Point d} (hn : ContDiff ℝ ∞ n)
    (hnΩ : n =ᶠ[𝓝ˢ (boundary Ω)] Ω.normal) (i j : Fin d)
    {a : Point d → ℝ} (ha : ContDiff ℝ ∞ a) :
    let X := fun x => a x • tangent (n x) i j
    (fun x => surfaceDiv Ω (tangentField Ω X) x) =ᵐ[surface Ω]
      (fun x => fderiv ℝ a x (tangent (Ω.normal x) i j)) := by
  let : IsFiniteMeasure (surface Ω) := surfaceFinite Ω hd
  let X := fun x => a x • tangent (n x) i j
  have hX : ContDiff ℝ ∞ X := by
    apply ha.smul
    unfold tangent
    exact (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hn).smul contDiff_const).sub
      (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hn).smul contDiff_const)

  have hnearX : SmoothNear (boundary Ω) X :=
    ⟨univ, isOpen_univ, subset_univ _, hX.contDiffOn⟩
  have hnAt (x : Point d) (hx : x ∈ boundary Ω) : n =ᶠ[𝓝 x] Ω.normal :=
    mem_nhdsSet_iff_forall.mp hnΩ x hx
  have hnEq (x : Point d) (hx : x ∈ boundary Ω) : n x = Ω.normal x := (hnAt x hx).eq_of_nhds
  have htan (x : Point d) (hx : x ∈ boundary Ω) : inner ℝ (X x) (Ω.normal x) = 0 := by
    simp [X, hnEq x hx, real_inner_smul_left, tangentOrthogonal]
  have hproject (x : Point d) (hx : x ∈ boundary Ω) :
      tangentField Ω X =ᶠ[𝓝 x] X := by
    filter_upwards [hnAt x hx] with y hy
    have ho : inner ℝ (Ω.normal y) (tangent (Ω.normal y) i j) = 0 :=
      (real_inner_comm _ _).trans (tangentOrthogonal (Ω.normal y) i j)
    simp [tangentField, project, X, hy, real_inner_smul_right, ho]
  have hdiv : (fun x => surfaceDiv Ω (tangentField Ω X) x) =ᵐ[surface Ω] surfaceDiv Ω X := by
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet (μ :=
      Measure.euclideanHausdorffMeasure (d - 1))] with x hx
    simp only [surfaceDiv, derivCoord, (hproject x hx).fderiv_eq]
  refine hdiv.trans (ae_eq_of_integral_contDiff_smul_eq ?_ ?_ ?_)
  · have hi := (hs Ω hd (fun _ => 1) X
      ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩ hnearX htan).1
    exact Integrable.locallyIntegrable (by simpa only [one_mul] using hi)
  · have hi := (scalarTangentialGreen ht Ω hd i j ha (contDiff_const (c := (1 : ℝ)))).1
    exact Integrable.locallyIntegrable (by simpa only [mul_one] using hi)
  · intro ζ hζ _
    have hi := (hs Ω hd ζ X ⟨univ, isOpen_univ, subset_univ _, hζ.contDiffOn⟩ hnearX htan).2.2
    have hj := (scalarTangentialGreen ht Ω hd i j ha hζ).2.2
    simp only [smul_eq_mul]
    rw [hi]
    have hEq : (∫ x, fderiv ℝ ζ x (X x) ∂surface Ω) =
        ∫ x, a x * fderiv ℝ ζ x (tangent (Ω.normal x) i j) ∂surface Ω := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet (μ :=
        Measure.euclideanHausdorffMeasure (d - 1))] with x hx
      simp [X, hnEq x hx, map_smul, smul_eq_mul]
    rw [hEq, ← hj]
    exact integral_congr_ae (Eventually.of_forall (fun _ => mul_comm _ _))

private theorem correctedSurfaceLoad (hs : SurfaceGreen.Stmt) (ht : TangentialGreen.Stmt)
    (Ω : Domain d) (hd : 2 ≤ d) {g : Point d → Vec (NeumannIndex d m)}
    {G : Point d → Vec (NeumannIndex d m × Fin d)} (hG : TangentialGradient Ω g G)
    (hG₂ : MemLp G 2 (surface Ω)) {q : Field d m} (hq : MemLp q 2 (surface Ω)) :
    ∃ Q : Field d m, MemLp Q 2 (surface Ω) ∧
      ∀ φ : Field d m, ContDiff ℝ ∞ φ → MemLp φ 2 (surface Ω) →
        neumannBoundary Ω q g φ = ∫ x, inner ℝ (Q x) (φ x) ∂surface Ω := by
  let : IsFiniteMeasure (surface Ω) := surfaceFinite Ω hd
  obtain ⟨n, hn, hnc, hnΩ⟩ := extendSmooth (boundaryCompact Ω) Ω.smoothNormal
  let T i j (x : Point d) := tangent (n x) i j
  let z (i j : Fin d) (α : Fin m) (x : Point d) :=
    inner ℝ (row (G x) (i, j, α)) (T i j x)
  let S : Field d m := fun x => vec (fun α => ∑ i, ∑ j, z i j α x)
  have hz₂ (i j : Fin d) (α : Fin m) : MemLp (z i j α) 2 (surface Ω) := by
    simp only [z, PiLp.inner_apply, row, vec, Real.inner_apply]
    apply memLp_finsetSum Finset.univ
    intro k _
    have hn₂ (l : Fin d) : MemLp (fun x => n x l) ⊤ (surface Ω) := by
      apply MemLp.eval_piLp
      exact hn.continuous.memLp_of_hasCompactSupport hnc
    have hT : MemLp (fun x => T i j x k) ⊤ (surface Ω) := by
      change MemLp (fun x => n x i * basis j k - n x j * basis i k) ⊤ (surface Ω)
      exact ((hn₂ i).mul_const _).sub ((hn₂ j).mul_const _)
    exact (hG₂.eval_piLp ((i, j, α), k)).mul hT
  have hS : MemLp S 2 (surface Ω) := by
    apply MemLp.of_eval_piLp
    intro α
    change MemLp (fun x => ∑ i, ∑ j, z i j α x) 2 (surface Ω)
    exact memLp_finsetSum Finset.univ (fun i _ =>
      memLp_finsetSum Finset.univ (fun j _ => hz₂ i j α))
  refine ⟨q + S, hq.add hS, ?_⟩
  intro φ hφ hφ₂
  let A i j α x := g x (i, j, α) * (fderiv ℝ φ x (tangent (Ω.normal x) i j)) α
  let B i j α x := z i j α x * φ x α
  have he (i j : Fin d) (α : Fin m) :
      Integrable (A i j α) (surface Ω) ∧ Integrable (B i j α) (surface Ω) ∧
        (∫ x, A i j α x ∂surface Ω) = -(∫ x, B i j α x ∂surface Ω) := by
    let a : Point d → ℝ := fun x => φ x α
    have ha : ContDiff ℝ ∞ a := (EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.comp hφ
    let X : Point d → Point d := fun x => a x • T i j x
    have hX : ContDiff ℝ ∞ X := by
      apply ha.smul
      unfold T tangent
      exact (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hn).smul contDiff_const).sub
        (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hn).smul contDiff_const)
    obtain ⟨hL, hR, hEq⟩ := hG.2.2.2 (i, j, α) X hX
    have hLA : (fun x => g x (i, j, α) * surfaceDiv Ω (tangentField Ω X) x) =ᵐ[surface Ω]
        A i j α := by
      filter_upwards [tangentialDistribution hs ht Ω hd hn hnΩ i j ha] with x hx
      change _ = g x (i, j, α) * (fderiv ℝ φ x (tangent (Ω.normal x) i j)) α
      rw [hx]
      have hder := ((EuclideanSpace.proj (𝕜 := ℝ) α).hasFDerivAt.comp x
        (hφ.differentiable (by simp) x).hasFDerivAt).fderiv
      change _ = _
      rw [show fderiv ℝ a x = _ from hder]
      rfl
    have hRB : (fun x => inner ℝ (row (G x) (i, j, α)) (tangentField Ω X x)) =ᵐ[surface Ω]
        B i j α := by
      filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet (μ :=
        Measure.euclideanHausdorffMeasure (d - 1))] with x hx
      have hnAt : n =ᶠ[𝓝 x] Ω.normal := mem_nhdsSet_iff_forall.mp hnΩ x hx
      have hn' := hnAt.eq_of_nhds
      have ho : inner ℝ (Ω.normal x) (tangent (Ω.normal x) i j) = 0 :=
        (real_inner_comm _ _).trans (tangentOrthogonal (Ω.normal x) i j)
      simp [B, z, tangentField, project, X, T, a, hn', real_inner_smul_right, ho, mul_comm]
    exact ⟨hL.congr hLA, hR.congr hRB, by rwa [integral_congr_ae hLA, integral_congr_ae hRB] at hEq⟩
  have hbSum : (∫ x, inner ℝ (S x) (φ x) ∂surface Ω) =
      ∫ x, ∑ i, ∑ j, ∑ α, B i j α x ∂surface Ω := by
    apply integral_congr_ae (Eventually.of_forall (fun x => ?_))
    simp only [PiLp.inner_apply, S, vec, Real.inner_apply, Finset.sum_mul, B]
    calc
      (∑ α, ∑ i, ∑ j, z i j α x * φ x α) = ∑ i, ∑ α, ∑ j, z i j α x * φ x α :=
        Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  unfold neumannBoundary
  change (∫ x, inner ℝ (q x) (φ x) ∂surface Ω) -
    (∫ x, ∑ i, ∑ j, ∑ α, A i j α x ∂surface Ω) = _
  rw [show (fun x => inner ℝ ((q + S) x) (φ x)) =
    (fun x => inner ℝ (q x) (φ x)) + (fun x => inner ℝ (S x) (φ x)) from
      funext (fun x => inner_add_left ..)]
  rw [integral_add' (integrableInner hq hφ₂) (integrableInner hS hφ₂), hbSum]
  have hsum (f : Fin d → Fin d → Fin m → Point d → ℝ)
      (hf : ∀ i j α, Integrable (f i j α) (surface Ω)) :
      (∫ x, ∑ i, ∑ j, ∑ α, f i j α x ∂surface Ω) =
        ∑ i, ∑ j, ∑ α, ∫ x, f i j α x ∂surface Ω := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
      integrable_finsetSum _ (fun α _ => hf i j α)))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun α _ => hf i j α))]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_finsetSum _ (fun α _ => hf i j α)]
  rw [hsum A (fun i j α => (he i j α).1), hsum B (fun i j α => (he i j α).2.1)]
  simp_rw [(he _ _ _).2.2, Finset.sum_neg_distrib]
  ring

private theorem correctedCompatibility (Ω : Domain d) (hd : 2 ≤ d)
    {F q Q : Field d m} {g : Point d → Vec (NeumannIndex d m)}
    (hFq : NeumannCompatibility Ω F q) (hQ : MemLp Q 2 (surface Ω))
    (hEq : ∀ φ : Field d m, ContDiff ℝ ∞ φ → MemLp φ 2 (surface Ω) →
      neumannBoundary Ω q g φ = ∫ x, inner ℝ (Q x) (φ x) ∂surface Ω) :
    NeumannCompatibility Ω F Q := by
  let : IsFiniteMeasure (surface Ω) := surfaceFinite Ω hd
  have hQi := hQ.integrable (by norm_num)
  have hmean : (∫ x, Q x ∂surface Ω) = ∫ x, q x ∂surface Ω := by
    apply sub_eq_zero.mp
    rw [← integral_sub hQi hFq.2.1]
    apply integral_eq_zero_of_forall_integral_inner_eq_zero ℝ (Q - q) (hQi.sub hFq.2.1)
    intro c
    have hc := hEq (fun _ => c) contDiff_const (memLp_const c)
    simp only [neumannBoundary, fderiv_fun_const, zero_apply,
      WithLp.ofLp_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, integral_zero, sub_zero] at hc
    simp only [Pi.sub_apply, inner_sub_right]
    have iQ := integrableInner hQ (memLp_const c : MemLp _ 2 (surface Ω))
    have iq := hFq.2.1.inner_const (𝕜 := ℝ) c
    simp only [real_inner_comm _ c]
    rw [integral_sub iQ iq, ← hc, sub_self]
  exact ⟨hFq.1, hQi, hmean ▸ hFq.2.2⟩

private theorem derivativeNorm (v : Field d m) (x : Point d) :
    ‖fderiv ℝ v x‖ ≤ ((d : ℝ) * m) * ‖gradVec v x‖ := by
  let D := fderiv ℝ v x
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let c := EuclideanSpace.basisFun (Fin m) ℝ
  have hb (i : Fin d) : b i = basis i := EuclideanSpace.basisFun_apply (Fin d) ℝ i
  have hcol (i : Fin d) : ‖D (b i)‖ ≤ (m : ℝ) * ‖gradVec v x‖ := by
    calc
      ‖D (b i)‖ = ‖∑ α, D (b i) α • c α‖ := congrArg norm (c.sum_repr _).symm
      _ ≤ ∑ α, ‖D (b i) α • c α‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin m, ‖gradVec v x‖ := by
        apply Finset.sum_le_sum
        intro α _
        rw [norm_smul, c.orthonormal.norm_eq_one α, mul_one, hb]
        exact PiLp.norm_apply_le (gradVec v x) (i, α)
      _ = _ := by simp
  refine D.opNorm_le_bound (by positivity) (fun y => ?_)
  calc
    ‖D y‖ = ‖∑ i, y i • D (b i)‖ := by
      calc
        ‖D y‖ = ‖D (∑ i, y i • b i)‖ := congrArg (fun z => ‖D z‖) (b.sum_repr y).symm
        _ = _ := by simp only [map_sum, map_smul]
    _ ≤ ∑ i, ‖y i • D (b i)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin d, ‖y‖ * ((m : ℝ) * ‖gradVec v x‖) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact mul_le_mul (PiLp.norm_apply_le y i) (hcol i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_left_comm, mul_comm, mul_assoc]

private theorem derivativeLp (Ω : Domain d) (v : Field d m)
    (hV : MemLp (gradVec v) 2 (bulk Ω))
    (hD : MemLp (fun x => fderiv ℝ v x) 2 (bulk Ω)) :
    normLp 2 (bulk Ω) (fun x => fderiv ℝ v x) ≤
      ((d : ℝ) * m) * normLp 2 (bulk Ω) (gradVec v) := by
  let C : ℝ := (d : ℝ) * m
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have he := eLpNorm_mono_ae (p := 2) (g := C • gradVec v) hD.aestronglyMeasurable
    (Eventually.of_forall (fun x => by
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc]
      exact derivativeNorm v x))
  have hh := ENNReal.toReal_mono (hV.const_smul C).eLpNorm_ne_top he
  rw [toReal_eLpNorm, toReal_eLpNorm, lpNorm_const_smul, coe_nnnorm,
    Real.norm_of_nonneg hc] at hh
  simpa only [normLp, exponentTwo] using hh

private def load (Ω : Domain d) (F Q φ : Field d m) : ℝ :=
  (∫ x, inner ℝ (F x) (φ x) ∂bulk Ω) + ∫ x, inner ℝ (Q x) (φ x) ∂surface Ω

private theorem load_sub_const (Ω : Domain d) {F Q φ : Field d m}
    (hC : NeumannCompatibility Ω F Q) (hF : MemLp F 2 (bulk Ω)) (hQ : MemLp Q 2 (surface Ω))
    (hφ : MemLp φ 2 (bulk Ω)) (hφS : MemLp φ 2 (surface Ω)) (c : Value m) :
    load Ω F Q (fun x => φ x - c) = load Ω F Q φ := by
  have hzero := congrArg (fun v => inner ℝ c v) hC.2.2
  rw [inner_add_right, inner_zero_right, ← integral_inner hC.1, ← integral_inner hC.2.1] at hzero
  have He (A : Field d m) : (fun x => inner ℝ (A x) c) = fun x => inner ℝ c (A x) :=
    funext (fun _ => real_inner_comm _ _)
  rw [← He F, ← He Q] at hzero
  simp only [load, inner_sub_right]
  rw [integral_sub (integrableInner hF hφ) (hC.1.inner_const c),
    integral_sub (integrableInner hQ hφS) (hC.2.1.inner_const c)]
  linarith

private theorem boundedLoad (Ω : Domain d) (hd : 2 ≤ d) {F Q : Field d m}
    (hC : NeumannCompatibility Ω F Q) (hF : MemLp F 2 (bulk Ω)) (hQ : MemLp Q 2 (surface Ω)) :
    ∃ K ≥ 0, BoundedEnergyLoad .conormal Ω.interior (load Ω F Q) K := by
  obtain ⟨C, hC₀, hP⟩ := ConvexMeanPoincare.proof hd
  obtain ⟨J, hJ, htrace⟩ := DomainTrace.proof Ω hd
  obtain ⟨R, hR₀, hR⟩ := Ω.bounded.subset_ball_lt 0 (0 : Point d)
  have hdiam (x : Point d) (hx : x ∈ Ω.interior) (y : Point d) (hy : y ∈ Ω.interior) :
      dist x y ≤ 2 * R := by
    have hx' := Metric.mem_ball.mp (hR hx)
    have hy' := Metric.mem_ball.mp (hR hy)
    have ht := dist_triangle x 0 y
    rw [dist_comm (0 : Point d) y] at ht
    linarith
  let P := C * (2 * R)
  let D : ℝ := (d : ℝ) * m
  let T := Real.sqrt (J * (P * D + P ^ 2))
  have hP₀ : 0 ≤ P := by dsimp [P]; positivity
  have hD₀ : 0 ≤ D := by dsimp [D]; positivity
  have hT₀ : 0 ≤ T := Real.sqrt_nonneg _
  have hnear (v : Field d m) (hv : EnergyTest .conormal Ω.interior v) :
      SmoothNear (closure Ω.interior) v := ⟨univ, isOpen_univ, subset_univ _, hv.1.contDiffOn⟩
  refine ⟨normLp 2 (bulk Ω) F * P + normLp 2 (surface Ω) Q * T,
    add_nonneg (mul_nonneg lpNorm_nonneg hP₀) (mul_nonneg lpNorm_nonneg hT₀), ?_, ?_, ?_⟩
  · intro v w hv hw
    obtain ⟨hvB, _, hvS, _⟩ := htrace v (hnear v hv)
    obtain ⟨hwB, _, hwS, _⟩ := htrace w (hnear w hw)
    simp only [load, Pi.add_apply, inner_add_right]
    rw [integral_add (integrableInner hF hvB) (integrableInner hF hwB),
      integral_add (integrableInner hQ hvS) (integrableInner hQ hwS)]
    ring
  · intro c v hv
    simp only [load, Pi.smul_apply, real_inner_smul_right, integral_const_mul, mul_add]
  · intro v hv
    obtain ⟨hvB, _, hvS, _⟩ := htrace v (hnear v hv)
    obtain ⟨_, hG, hp⟩ := hP Ω.interior (2 * R) (domainOpen Ω) Ω.nonempty Ω.convex
      (by positivity) hdiam v (hnear v hv)
    let c := volumeMean Ω.interior v
    let w : Field d m := v - fun _ => c
    have hw : ContDiff ℝ ∞ w := hv.1.sub contDiff_const
    have hdw : (fun x => fderiv ℝ w x) = fun x => fderiv ℝ v x := by
      funext x
      have he := ((hv.1.differentiable (by simp) x).hasFDerivAt.sub (hasFDerivAt_const (𝕜 := ℝ) c x)).fderiv
      simpa only [sub_zero] using he
    have hgw : gradVec w = gradVec v := by
      funext x
      simp only [gradVec, derivCoord, congrFun hdw x]
    obtain ⟨hwB, hwD, hwS, hwbound⟩ := htrace w
      ⟨univ, isOpen_univ, subset_univ _, hw.contDiffOn⟩
    let G := normLp 2 (bulk Ω) (gradVec v)
    have G₀ : 0 ≤ G := lpNorm_nonneg
    have hpb : normLp 2 (bulk Ω) w ≤ P * G := hp.2
    have hdb : normLp 2 (bulk Ω) (fun x => fderiv ℝ w x) ≤ D * G := by
      simpa only [hgw] using derivativeLp Ω w (hgw ▸ hG) hwD
    have hTs : T ^ 2 = J * (P * D + P ^ 2) :=
      Real.sq_sqrt (mul_nonneg hJ.le (add_nonneg (mul_nonneg hP₀ hD₀) (sq_nonneg P)))
    have hsb : normLp 2 (surface Ω) w ≤ T * G := by
      apply (sq_le_sq₀ lpNorm_nonneg (mul_nonneg hT₀ G₀)).mp
      calc
        _ ≤ J * (normLp 2 (bulk Ω) w * normLp 2 (bulk Ω) (fun x => fderiv ℝ w x) +
            normLp 2 (bulk Ω) w ^ 2) := hwbound
        _ ≤ J * ((P * G) * (D * G) + (P * G) ^ 2) := by
          exact mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul hpb hdb lpNorm_nonneg (mul_nonneg hP₀ G₀))
              (pow_le_pow_left₀ lpNorm_nonneg hpb _)) hJ.le
        _ = (J * (P * D + P ^ 2)) * G ^ 2 := by ring
        _ = _ := by rw [← hTs]; exact (mul_pow T G 2).symm
    rw [← load_sub_const Ω hC hF hQ hvB hvS c]
    change |load Ω F Q w| ≤ _
    calc
      _ ≤ |∫ x, inner ℝ (F x) (w x) ∂bulk Ω| + |∫ x, inner ℝ (Q x) (w x) ∂surface Ω| :=
        abs_add_le _ _
      _ ≤ normLp 2 (bulk Ω) F * (P * G) + normLp 2 (surface Ω) Q * (T * G) :=
        add_le_add ((integralInnerBound hF hwB).trans (mul_le_mul_of_nonneg_left hpb lpNorm_nonneg))
          ((integralInnerBound hQ hwS).trans (mul_le_mul_of_nonneg_left hsb lpNorm_nonneg))
      _ = _ := by dsimp [G, bulk]; ring

private theorem normalize (Ω : Domain d) (hd : 2 ≤ d)
    {v : Field d m} {W : FluxField d m} (h : HasWeakGradientOn Ω.interior v W) :
    ∃ u : Field d m, HasWeakGradientOn Ω.interior u W ∧ Integrable u (bulk Ω) ∧
      (∫ x, u x ∂bulk Ω) = 0 := by
  let : IsFiniteMeasure (volume.restrict Ω.interior) := bulkFinite Ω
  let : IsFiniteMeasure (bulk Ω) := bulkFinite Ω
  let c := volumeMean Ω.interior v
  let u : Field d m := fun x => v x - c
  have hC : MemLp (fun _ : Point d => c) 2 (bulk Ω) := memLp_const c
  have hu : MemLp u 2 (bulk Ω) := h.1.sub hC
  have hvol : 0 < (volume Ω.interior).toReal :=
    ENNReal.toReal_pos ((domainOpen Ω).measure_pos volume Ω.nonempty).ne'
      Ω.bounded.measure_lt_top.ne
  have hmean : (∫ x, u x ∂bulk Ω) = 0 := by
    change (∫ x in Ω.interior, v x - c) = 0
    rw [integral_sub (h.1.integrable (by norm_num)) (integrable_const _), setIntegral_const,
      Measure.real, show (volume Ω.interior).toReal • c = ∫ x in Ω.interior, v x from ?_, sub_self]
    change (volume Ω.interior).toReal • ((volume Ω.interior).toReal⁻¹ •
      (∫ x in Ω.interior, v x)) = _
    rw [smul_smul, mul_inv_cancel₀ hvol.ne', one_smul]
  obtain ⟨R, hR, hcap⟩ := Ω.bounded.subset_ball_lt 0 (0 : Point d)
  have hc0 : gradVec (fun _ : Point d => c) = 0 := by
    funext x
    simp [gradVec, derivCoord, fderiv_fun_const, vec, Pi.zero_def]
  have hc := SmoothLocalEnergy.proof Ω Ω.interior Ω.normal hd (referenceClass Ω)
    .conormal (fun _ : Point d => c) ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
    (by intro he; cases he)
  have hcW : HasWeakGradientOn Ω.interior (fun _ : Point d => c) 0 :=
    by simpa only [hc0, inter_eq_left.mpr hcap] using (hc 0 R hR).1
  refine ⟨u, ⟨hu, h.2.1, ?_⟩, hu.integrable (by norm_num), hmean⟩
  intro i φ hφ
  obtain ⟨hL, hR, hEq⟩ := h.2.2 i φ hφ
  obtain ⟨hcL, _, hcEq⟩ := hcW.2.2 i φ hφ
  have hrow : fluxRow (0 : FluxField d m) i = 0 := by
    funext x
    simp [fluxRow, vec, Pi.zero_def]
  simp only [hrow, Pi.zero_apply, inner_zero_left, integral_zero, neg_zero] at hcEq
  refine ⟨by simpa only [u, inner_sub_left, Pi.sub_apply] using hL.sub' hcL, hR, ?_⟩
  change (∫ x in Ω.interior, inner ℝ (v x - c) (derivCoord i φ x)) = _
  simp only [inner_sub_left]
  rw [integral_sub hL hcL, hcEq, sub_zero, hEq]

/-- Solve the compatible problem after converting the tangential load to surface L². -/
public theorem RateWeakNeumannSolve.of_inputs (hs : SurfaceGreen.Stmt) (ht : TangentialGreen.Stmt) : RateWeakNeumannSolve.Stmt := by
  intro d m Ω H ell hd he F q g B hF hq hcompat hB
  obtain ⟨_, G, hG, hG₂, _⟩ := hB
  obtain ⟨Q, hQ₂, hQ⟩ := correctedSurfaceLoad hs ht Ω hd hG
    (by simpa only [exponentTwo] using hG₂) hq
  have hC := correctedCompatibility Ω hd hcompat hQ₂ hQ
  obtain ⟨K, hK, hload⟩ := boundedLoad Ω hd hC hF hQ₂
  have hH : SmoothCoeffNear (closure Ω.interior) (fun _ => H) :=
    fun _ _ _ _ => ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
  let M := ∑ p : Fin d × Fin d × Fin m × Fin m, ‖H p.1 p.2.1 p.2.2.1 p.2.2.2‖
  have hM : ScaledCoeffBound 0 1 Ω.interior M (fun _ => H) := by
    intro i j α β k hk x _
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    simpa [M] using Finset.single_le_sum (f := fun p : Fin d × Fin d × Fin m × Fin m =>
      ‖H p.1 p.2.1 p.2.2.1 p.2.2.2‖) (fun a _ => norm_nonneg _) (Finset.mem_univ (i, j, α, β))
  obtain ⟨W, hEq, _, _⟩ := EnergySolve.proof Ω.interior .conormal (fun _ => H) ell M K
    (domainOpen Ω) he hK hH hM _ hload
  obtain ⟨v, hv⟩ := EnergyReconstruct.proof Ω Ω.interior Ω.normal .conormal hd (referenceClass Ω)
    (by intro h; cases h) W hEq.1
  obtain ⟨R, hR, hcap⟩ := Ω.bounded.subset_ball_lt 0 (0 : Point d)
  have hvW : HasWeakGradientOn Ω.interior v W := by
    simpa only [inter_eq_left.mpr hcap] using (hv 0 R hR).1
  obtain ⟨u, huW, huI, hmean⟩ := normalize Ω hd hvW
  refine ⟨u, hF, huI, hmean, fluxRow W, (MainWeakGradientBridge.proof Ω u W).mp huW, ?_⟩
  intro φ hφ
  obtain ⟨ψ, hψ, hψc, hψφ⟩ := extendSmooth (closureCompact Ω) hφ
  have htest : EnergyTest .conormal Ω.interior ψ := ⟨hψ, hψc, by intro h; cases h⟩
  obtain ⟨hpI, hpEq⟩ := hEq.2 ψ htest
  obtain ⟨_, _, htrace⟩ := DomainTrace.proof Ω hd
  obtain ⟨hψB, _, hψS, _⟩ := htrace ψ
    ⟨univ, isOpen_univ, subset_univ _, hψ.contDiffOn⟩
  have hb := hQ ψ hψ hψS
  have hBV := hpEq
  change (∫ x, gradientPair (fun _ => H) W (gradVec ψ) x ∂bulk Ω) =
    (∫ x, inner ℝ (F x) (ψ x) ∂bulk Ω) + ∫ x, inner ℝ (Q x) (ψ x) ∂surface Ω at hBV
  rw [← weakFluxEq, ← hb] at hBV
  have hlocal (x : Point d) (hx : x ∈ closure Ω.interior) : ψ =ᶠ[𝓝 x] φ :=
    mem_nhdsSet_iff_forall.mp hψφ x hx
  have huv : ψ =ᵐ[bulk Ω] φ :=
    (ae_restrict_mem (domainOpen Ω).measurableSet).mono (fun x hx =>
      (hlocal x (subset_closure hx)).eq_of_nhds)
  have hprod : (fun x => inner ℝ (F x) (ψ x)) =ᵐ[bulk Ω] (fun x => inner ℝ (F x) (φ x)) :=
    huv.mono (fun x hx => congrArg (inner ℝ (F x)) hx)
  have hf : weakFluxPairing H (fluxRow W) ψ =ᵐ[bulk Ω] weakFluxPairing H (fluxRow W) φ := by
    filter_upwards [ae_restrict_mem (domainOpen Ω).measurableSet] with x hx
    simp only [weakFluxPairing, derivCoord,
      (hlocal x (subset_closure hx)).fderiv_eq]
  have hbEq : neumannBoundary Ω q g ψ = neumannBoundary Ω q g φ := by
    unfold neumannBoundary
    congr 1
    · apply integral_congr_ae
      filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
      rw [(hlocal x (frontier_subset_closure hx)).eq_of_nhds]
    · apply integral_congr_ae
      filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
      rw [(hlocal x (frontier_subset_closure hx)).fderiv_eq]
  change Integrable (gradientPair (fun _ => H) W (gradVec ψ)) (bulk Ω) at hpI
  rw [← weakFluxEq] at hpI
  exact ⟨(integrableInner hF hψB).congr hprod, hpI.congr hf,
    by rwa [integral_congr_ae hf, integral_congr_ae hprod, hbEq] at hBV⟩

end BoundaryLayers
