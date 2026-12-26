/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Bdry.Comparison
import BoundaryLayers.Proofs.Bdry.NeumannNearCapAndBoundaryComparison.TraceJets
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.Rescaling.Rescaling
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-! Uniform scaled jets for the conormal mismatch, SZ16 L2177–2199. -/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers.NeumannComparison

variable {d m : ℕ}

public theorem globalNear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Point d → F} (hf : ContDiff ℝ ∞ f) (S : Set (Point d)) : SmoothNear S f :=
  ⟨univ, isOpen_univ, subset_univ _, hf.contDiffOn⟩

public theorem nearSubset {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Point d → F} {S T : Set (Point d)} (hf : SmoothNear S f) (h : T ⊆ S) :
    SmoothNear T f := by
  obtain ⟨U, hU, hSU, hsm⟩ := hf
  exact ⟨U, hU, h.trans hSU, hsm⟩

public theorem nearPoint {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Point d → F} {S : Set (Point d)} (hf : SmoothNear S f) {x : Point d} (hx : x ∈ S) :
    ContDiffAt ℝ ∞ f x := by
  obtain ⟨U, hU, hs, hsm⟩ := hf
  exact hsm.contDiffAt (hU.mem_nhds (hs hx))

/-- Uniform finite-order seminorms of a smooth periodic family.
SZ16 L1809–1810. -/
public theorem periodicJets {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ι → Point d → F) (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hp : ∀ i, Periodic (f i)) (k : ℕ) :
    ∃ B > 0, ∀ i j, j ≤ k → ∀ x, ‖iteratedFDeriv ℝ j (f i) x‖ ≤ B := by
  classical
  let S : Set (Point d) := {x | ∀ i, x i ∈ Icc (0 : ℝ) 1}
  have hc : IsCompact S := by
    have he : S = (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)) ⁻¹'
        (univ.pi fun _ : Fin d => Icc (0 : ℝ) 1) := by
      ext y
      simp only [S, mem_ofPred_eq, mem_preimage, mem_univ_pi]
      rfl
    rw [he]
    exact (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).isCompact_preimage.mpr
      (isCompact_univ_pi fun _ => isCompact_Icc)
  have h (p : ι × Fin (k + 1)) : ∃ B ≥ (0 : ℝ), ∀ x,
      ‖iteratedFDeriv ℝ (p.2 : ℕ) (f p.1) x‖ ≤ B := by
    obtain ⟨B, hB⟩ := hc.bddAbove_image ((hf p.1).continuous_iteratedFDeriv (by simp)).norm.continuousOn
    refine ⟨max 0 B, le_max_left _ _, fun x => ?_⟩
    obtain ⟨y, hy, z, rfl⟩ := TorusCellRepresentative.proof d x
    have he : (fun t => f p.1 (t + lattice z)) = f p.1 := funext fun t => hp p.1 t z
    rw [← iteratedFDeriv_comp_add_right, he]
    exact (hB (mem_image_of_mem _ (fun j => Ico_subset_Icc_self (hy j)))).trans (le_max_right _ _)
  choose B hB hj using h
  refine ⟨1 + ∑ i, B i, add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => hB i),
    fun i j hjk x => ?_⟩
  let p : ι × Fin (k + 1) := (i, ⟨j, Nat.lt_succ_of_le hjk⟩)
  exact (hj p x).trans ((Finset.single_le_sum (fun q _ => hB q) (Finset.mem_univ p)).trans
    (le_add_of_nonneg_left zero_le_one))

/-- Scaled derivatives of a fast periodic profile. SZ16 L2177–2193. -/
public theorem fastJets {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Point d → F) (ε B : ℝ) (he : 0 < ε) (k : ℕ)
    (hb : ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ B) :
    ScaledDerivBound k ε univ B (fun x => f (ε⁻¹ • x)) := by
  intro j hj x _
  rw [scaleJet f (inv_pos.mpr he)]
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ he.ne', one_pow, one_mul]
  exact hb j hj _

/-- Constant linear projections preserve scaled bounds up to their operator norm.
SZ16 L2177–2193. -/
public theorem projectJets {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {S : Set (Point d)}
    {f : Point d → F} (hf : SmoothNear S f) (L : F →L[ℝ] G)
    {ε B : ℝ} (he : 0 < ε) (k : ℕ)
    (hb : ScaledDerivBound k ε S B f) :
    SmoothNear S (L ∘ f) ∧ ScaledDerivBound k ε S (‖L‖ * B) (L ∘ f) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨U, hU, hs, hsm⟩ := hf
    exact ⟨U, hU, hs, L.contDiff.comp_contDiffOn hsm⟩
  · intro j hj x hx
    calc
      _ ≤ ε ^ j * (‖L‖ * ‖iteratedFDeriv ℝ j f x‖) :=
        mul_le_mul_of_nonneg_left (L.norm_iteratedFDeriv_comp_left (nearPoint hf hx) (by simp))
          (by positivity)
      _ = ‖L‖ * (ε ^ j * ‖iteratedFDeriv ℝ j f x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb j hj x hx) (norm_nonneg _)

/-- Leibniz rule for scalar-vector products of scaled jets. SZ16 L2188–2193. -/
public theorem productJets {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set (Point d)} {f : Point d → ℝ} {g : Point d → F}
    (hf : SmoothNear S f) (hg : SmoothNear S g)
    {ε A B : ℝ} (he : 0 < ε) (hA : 0 ≤ A) (hB : 0 ≤ B) (k : ℕ)
    (hfj : ScaledDerivBound k ε S A f) (hgj : ScaledDerivBound k ε S B g) :
    SmoothNear S (fun x => f x • g x) ∧
      ScaledDerivBound k ε S (2 ^ k * (A * B)) (fun x => f x • g x) := by
  obtain ⟨U, hU, hs, hfu⟩ := hf
  obtain ⟨V, hV, ht, hgv⟩ := hg
  let W := U ∩ V
  have hW : IsOpen W := hU.inter hV
  have hfw : ContDiffOn ℝ ∞ f W := hfu.mono inter_subset_left
  have hgw : ContDiffOn ℝ ∞ g W := hgv.mono inter_subset_right
  refine ⟨⟨W, hW, fun _ hx => ⟨hs hx, ht hx⟩, hfw.smul hgw⟩, ?_⟩
  intro j hj x hx
  have hxW : x ∈ W := ⟨hs hx, ht hx⟩
  have h := norm_iteratedFDerivWithin_smul_le hfw hgw hW.uniqueDiffOn hxW
    (by simp : (j : ℕ∞ω) ≤ ∞)
  simp only [iteratedFDerivWithin_of_isOpen _ hW hxW] at h
  calc
    _ ≤ ε ^ j * ∑ t ∈ Finset.range (j + 1), (j.choose t : ℝ) *
      ‖iteratedFDeriv ℝ t f x‖ * ‖iteratedFDeriv ℝ (j - t) g x‖ :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ ∑ t ∈ Finset.range (j + 1), (j.choose t : ℝ) * (A * B) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro t ht'
      have htj : t ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht')
      calc
        _ = (j.choose t : ℝ) * ((ε ^ t * ‖iteratedFDeriv ℝ t f x‖) *
            (ε ^ (j - t) * ‖iteratedFDeriv ℝ (j - t) g x‖)) := by
          nth_rw 1 [show j = t + (j - t) by omega]
          rw [pow_add]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul (hfj t (htj.trans hj) x hx) (hgj _ ((Nat.sub_le ..).trans hj) x hx)
            (by positivity) hA) (Nat.cast_nonneg _)
    _ = 2 ^ j * (A * B) := by simp only [← Finset.sum_mul]; congr 2; exact_mod_cast Nat.sum_range_choose j
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (mul_nonneg hA hB)

/-- A finite sum of uniformly controlled vector jets. SZ16 L2177–2193. -/
public theorem sumJets {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set (Point d)} (f : ι → Point d → F) (hf : ∀ i, SmoothNear S (f i))
    {ε B : ℝ} (he : 0 < ε) (k : ℕ)
    (hb : ∀ i, ScaledDerivBound k ε S B (f i)) :
    SmoothNear S (fun x => ∑ i, f i x) ∧
    ScaledDerivBound k ε S (Fintype.card ι * B) (fun x => ∑ i, f i x) := by
  classical
  choose U hU hs hsm using hf
  let W := ⋂ i, U i
  have hW : IsOpen W := isOpen_iInter_of_finite hU
  have hSW : S ⊆ W := fun x hx => mem_iInter.mpr fun i => hs i hx
  refine ⟨⟨W, hW, hSW, ContDiffOn.sum fun i _ => (hsm i).mono (iInter_subset U i)⟩, ?_⟩
  intro j hj x hx
  rw [iteratedFDeriv_fun_sum_apply (f := f) (fun i _ =>
    ((hsm i).contDiffAt (hU i |>.mem_nhds (hs i hx))).of_le (by simp))]
  calc
    _ ≤ ε ^ j * ∑ i, ‖iteratedFDeriv ℝ j (f i) x‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le ..) (by positivity)
    _ ≤ ∑ _i : ι, B := by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hb i j hj x hx
    _ = _ := by simp

/-- Extend a smooth function on a closed set by multiplying by a cutoff in
its smoothness neighborhood. SZ16 L2186–2187. -/
public theorem extendSmooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set (Point d)} (hS : IsClosed S) {f : Point d → F} (hf : SmoothNear S f) :
    ∃ g : Point d → F, ContDiff ℝ ∞ g ∧ EqOn g f S ∧
      ∀ x ∈ interior S, g =ᶠ[𝓝 x] f := by
  obtain ⟨U, hU, hs, hsm⟩ := hf
  obtain ⟨W, hW, hSW, hWU⟩ := normal_exists_closure_subset hS hU hs
  obtain ⟨ζ, hζ, _, hsupport, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hW hS hSW
  let g : Point d → F := fun x => ζ x • f x
  have he : EqOn g f S := fun x hx => by simp [g, (hone x).mp hx]
  refine ⟨g, contDiff_iff_contDiffAt.mpr fun x => ?_, he, ?_⟩
  · by_cases hx : x ∈ U
    · exact hζ.contDiffAt.smul (hsm.contDiffAt (hU.mem_nhds hx))
    · have hx' : x ∈ (closure W)ᶜ := fun h => hx (hWU h)
      apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx'] with y hy
      have hy' : ζ y = 0 := Function.notMem_support.mp (by
        rw [hsupport]
        exact fun h => hy (subset_closure h))
      simp [g, hy']
  · intro x hx
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
    exact he hy

/-- Smooth compactly supported normal extension with uniform finite jets.
SZ16 L2186–2193. -/
public theorem normalJets (Ω : Domain d) (k : ℕ) :
    ∃ (N : Point d → Point d) (B : ℝ), 0 < B ∧ ContDiff ℝ ∞ N ∧
      EqOn N Ω.normal (boundary Ω) ∧ ∀ i : Fin d, ∀ j ≤ k, ∀ x,
        ‖iteratedFDeriv ℝ j (fun y => N y i) x‖ ≤ B := by
  classical
  obtain ⟨f, hf, he, _⟩ := extendSmooth isClosed_frontier Ω.smoothNormal
  obtain ⟨R, hR, hsub⟩ := (Ω.bounded.closure.subset frontier_subset_closure).subset_ball_lt 0 (0 : Point d)
  let η : ContDiffBump (0 : Point d) := ⟨R, 2 * R, hR, by linarith⟩
  let N : Point d → Point d := fun x => η x • f x
  have hN : ContDiff ℝ ∞ N := η.contDiff.smul hf
  have hNc : HasCompactSupport N := η.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_smul_subset_left (η : Point d → ℝ) f)
  have hNf : EqOn N Ω.normal (boundary Ω) := fun x hx => by
    simp [N, η.one_of_mem_closedBall (Metric.ball_subset_closedBall (hsub hx)), he hx]
  let a (i : Fin d) : Point d → ℝ := fun x => N x i
  have ha i : ContDiff ℝ ∞ (a i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hN
  have hac i : tsupport (a i) ⊆ tsupport N := closure_mono fun x hx => by
    by_contra h
    exact hx (by simp [a, Function.notMem_support.mp h])
  have hb (p : Fin d × Fin (k + 1)) : ∃ B ≥ (0 : ℝ), ∀ x,
      ‖iteratedFDeriv ℝ (p.2 : ℕ) (a p.1) x‖ ≤ B := by
    obtain ⟨L, hL⟩ := hNc.bddAbove_image
      ((ha p.1).continuous_iteratedFDeriv (by simp)).norm.continuousOn
    refine ⟨max 0 L, le_max_left _ _, fun x => ?_⟩
    by_cases hx : x ∈ tsupport N
    · exact (hL (mem_image_of_mem _ hx)).trans (le_max_right _ _)
    · have h0 := image_eq_zero_of_notMem_tsupport (f := iteratedFDeriv ℝ (p.2 : ℕ) (a p.1))
        (x := x) (fun h => hx (hac p.1 (tsupport_iteratedFDeriv_subset _ h)))
      rw [h0, norm_zero]
      exact le_max_left _ _
  choose B hB hb' using hb
  let C := 1 + ∑ p, B p
  refine ⟨N, C, add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun p _ => hB p),
    hN, hNf, fun i j hj x => ?_⟩
  let p : Fin d × Fin (k + 1) := (i, ⟨j, Nat.lt_succ_of_le hj⟩)
  exact (hb' p x).trans ((Finset.single_le_sum (fun p _ => hB p) (Finset.mem_univ p)).trans
    (le_add_of_nonneg_left zero_le_one))

/-- Uniform scaled flux-row jets for the flat total defect.
SZ16 L1788 and L2188–2193. -/
public theorem flatFluxJets {A : Coeff d m} {H : Tensor d m} {χ : Corrector d m}
    {Φ : FluxPotential d m} (hA : SmoothCoefficients A) (hΦ : HasFluxPotential A H χ Φ)
    (M : ℝ) (hM : 0 ≤ M) (J : ℕ) :
    ∃ C > 0, ∀ (ε : ℝ) (v : Field d m) (S : Set (Point d)) (k : Fin d) (β : Fin m),
      0 < ε → SmoothNear S (gradVec v) → ScaledDerivBound J ε S M (gradVec v) →
      ∀ i, SmoothNear S (fluxRow (flatTotalDefect A H χ ε k β v) i) ∧
        ScaledDerivBound J ε S C (fluxRow (flatTotalDefect A H χ ε k β v) i) := by
  let a : (Fin d × Fin d × Fin m) → Field d m :=
    fun p x => vec fun α => A x p.1 p.2.1 α p.2.2
  have ha (p) : ContDiff ℝ ∞ (a p) :=
    contDiff_euclidean.2 fun α => hA.2 p.1 p.2.1 α p.2.2
  have hap (p) : Periodic (a p) := by
    intro x z
    ext α
    exact congrArg (fun T => T p.1 p.2.1 α p.2.2) (hA.1 x z)
  obtain ⟨B, hB, hba⟩ := periodicJets a ha hap J
  let b : (Fin d × Fin d × Fin m) → Field d m :=
    fun p => fluxDefect A H χ p.1 p.2.1 p.2.2
  have hbs (p) : TorusSmooth (b p) := by
    have hD l := ((TorusSmoothData.proof d (Φ l p.1 p.2.1 p.2.2)
      ⟨(hΦ.1 _ _ _ _).1, (hΦ.1 _ _ _ _).2.1⟩).1 [l]).1
    rw [show b p = fun y => ∑ l, derivCoord l (Φ l p.1 p.2.1 p.2.2) y from funext (hΦ.2 _ _ _)]
    exact ⟨ContDiff.sum fun l _ => (hD l).1,
      fun x z => Finset.sum_congr rfl fun l _ => (hD l).2 x z⟩
  obtain ⟨D, hD, hbb⟩ := periodicJets b (fun p => (hbs p).1) (fun p => (hbs p).2) J
  let C := 2 * (1 + D + (d : ℝ) * m * (2 ^ J * (M * B)))
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro ε v S k β he hv hj i
  let f (p : Fin d × Fin m) : Field d m :=
    fun x => gradVec v x p • a (i,p.1,p.2) (ε⁻¹ • x)
  let B' := 2 ^ J * (M * B)
  have hB' : 0 ≤ B' := by dsimp [B']; positivity
  have hf (p : Fin d × Fin m) : SmoothNear S (f p) ∧ ScaledDerivBound J ε S B' (f p) := by
    let P : Vec (Fin d × Fin m) →L[ℝ] ℝ := EuclideanSpace.proj p
    have hP : ‖P‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      change ‖x p‖ ≤ 1 * ‖x‖
      rw [one_mul]
      exact PiLp.norm_apply_le x p
    obtain ⟨hsm, hjet⟩ := projectJets hv P he J hj
    have hjet' : ScaledDerivBound J ε S M (P ∘ gradVec v) := fun j hj x hx =>
      (hjet j hj x hx).trans (mul_le_of_le_one_left hM hP)
    have hs : ContDiff ℝ ∞ (fun x => a (i,p.1,p.2) (ε⁻¹ • x)) :=
      (ha _).comp (contDiff_id.const_smul _)
    have hb' : ScaledDerivBound J ε S B (fun x => a (i,p.1,p.2) (ε⁻¹ • x)) :=
      fun j hj x _ => fastJets (a (i,p.1,p.2)) ε B he J (hba _) j hj x (mem_univ _)
    exact productJets hsm (globalNear hs S) he hM hB.le J hjet' hb'
  obtain ⟨hsm, hsum⟩ := sumJets f (fun p => (hf p).1) he J (fun p => (hf p).2)
  let g : Fin 2 → Field d m := fun a₀ => if a₀ = 0 then
    fun x => b (i,k,β) (ε⁻¹ • x) else fun x => ∑ p, f p x
  let D' := 1 + D + (d : ℝ) * m * B'
  have hg (a₀ : Fin 2) : SmoothNear S (g a₀) ∧ ScaledDerivBound J ε S D' (g a₀) := by
    by_cases h : a₀ = 0
    · simp only [g, ite_eq_left h]
      refine ⟨globalNear ((hbs _).1.comp (contDiff_id.const_smul _)) S, fun j hj x hx => ?_⟩
      exact (fastJets (b (i,k,β)) ε D he J (hbb _) j hj x (mem_univ _)).trans
        (by dsimp [D']; linarith [show 0 ≤ (d : ℝ) * m * B' by positivity])
    · simp only [g, ite_eq_right h]
      refine ⟨hsm, fun j hj x hx => (hsum j hj x hx).trans ?_⟩
      simp [D', Fintype.card_prod, Nat.cast_mul]
      linarith
  obtain ⟨hgs, hgj⟩ := sumJets g (fun p => (hg p).1) he J (fun p => (hg p).2)
  have hEq : (fun x => ∑ p, g p x) = fluxRow (flatTotalDefect A H χ ε k β v) i := by
    funext x
    ext α
    simp [g, Fin.sum_univ_two, f, a, b, fluxRow, flatTotalDefect, vec, Fintype.sum_prod_type,
      flux, oscillating, gradVec, mul_comm]
  rw [hEq] at hgs hgj
  exact ⟨hgs, by simpa [C, D', B'] using hgj⟩

/-- Product and summation estimates for the conormal of a smooth normal
extension. SZ16 L2186–2193. -/
public theorem normalFluxJets {S : Set (Point d)} {Q : FluxField d m} {n : Point d → Point d}
    {ε B D : ℝ} (he : 0 < ε) (hB : 0 ≤ B) (hD : 0 ≤ D) (J : ℕ)
    (hn : ∀ i : Fin d, SmoothNear S (fun x => n x i) ∧
      ScaledDerivBound J ε S B (fun x => n x i))
    (hQ : ∀ i, SmoothNear S (fluxRow Q i) ∧ ScaledDerivBound J ε S D (fluxRow Q i)) :
    SmoothNear S (normalFlux n Q) ∧
      ScaledDerivBound J ε S ((d : ℝ) * (2 ^ J * (B * D))) (normalFlux n Q) := by
  change SmoothNear S (fun x => ∑ i, n x i • fluxRow Q i x) ∧
    ScaledDerivBound J ε S ((d : ℝ) * (2 ^ J * (B * D))) (fun x => ∑ i, n x i • fluxRow Q i x)
  simpa only [Fintype.card_fin] using sumJets (fun i x => n x i • fluxRow Q i x)
    (fun i => (productJets (hn i).1 (hQ i).1 he hB hD J (hn i).2 (hQ i).2).1)
    he J (fun i => (productJets (hn i).1 (hQ i).1 he hB hD J (hn i).2 (hQ i).2).2)

/-- Bound a composition with an affine contraction using scaled jets.
SZ16 L2177–2193. -/
public theorem affinePullback {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S T : Set (Point d)} {f : Point d → F} (hf : SmoothNear S f)
    (p : Point d) (L : Point d →L[ℝ] Point d) (hL : ‖L‖ ≤ 1)
    (hmap : MapsTo (fun x => p + L (x - p)) T S)
    {ε B : ℝ} (he : 0 < ε) (hB : 0 ≤ B) (J : ℕ) (hb : ScaledDerivBound J ε S B f) :
    SmoothNear T (fun x => f (p + L (x - p))) ∧
      ScaledDerivBound J ε T ((J.factorial : ℝ) * B) (fun x => f (p + L (x - p))) := by
  let P : Point d → Point d := fun x => p + L (x - p)
  have hp : ContDiff ℝ ∞ P := contDiff_const.add (L.contDiff.comp (contDiff_id.sub contDiff_const))
  obtain ⟨U, hU, hs, hsm⟩ := hf
  have hm : MapsTo P T U := fun x hx => hs (hmap hx)
  refine ⟨⟨P ⁻¹' U, hU.preimage hp.continuous, hm, hsm.comp hp.contDiffOn (mapsTo_preimage _ _)⟩, ?_⟩
  intro j hj x hx
  let f₁ : Point d → F := fun z => f (ε • z)
  let P₁ : Point d → Point d := fun z => ε⁻¹ • P (ε • z)
  let U₁ : Set (Point d) := (fun z : Point d => ε • z) ⁻¹' U
  let y := ε⁻¹ • x
  have hy : ε • y = x := by simp [y, smul_smul, he.ne']
  have hU₁ : IsOpen U₁ := hU.preimage (continuous_id.const_smul ε)
  have hf₁ : ContDiffOn ℝ ∞ f₁ U₁ :=
    hsm.comp (contDiff_id.const_smul ε).contDiffOn (mapsTo_preimage _ _)
  have hp₁ : ContDiff ℝ ∞ P₁ := (hp.comp (contDiff_id.const_smul ε)).const_smul _
  have hpoint : P₁ y ∈ U₁ := by
    change ε • (ε⁻¹ • P (ε • y)) ∈ U
    simpa [hy, smul_smul, he.ne'] using hm hx
  have hpoint' : ε • P₁ y = P x := by simp [P₁, hy, smul_smul, he.ne']
  have hjet (i : ℕ) (hi : i ≤ j) : ‖iteratedFDeriv ℝ i f₁ (P₁ y)‖ ≤ B := by
    rw [show f₁ = (fun z => f (ε • z)) from rfl, scaleJet f he, hpoint']
    exact hb i (hi.trans hj) _ (hmap hx)
  have heq (z : Point d) : P₁ z = ε⁻¹ • (p - L p) + L z := by
    simp only [P₁, P, map_sub, map_smul, smul_add, smul_sub, smul_smul, inv_mul_cancel₀ he.ne',
      one_smul]
    abel
  have hjetP (i : ℕ) (hi : 1 ≤ i) (_ : i ≤ j) :
      ‖iteratedFDeriv ℝ i P₁ y‖ ≤ (1 : ℝ) ^ i := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ P₁ = fun _ => L from
      funext fun z => by rw [show P₁ = _ from funext heq]; exact (L.hasFDerivAt.const_add _).fderiv]
    cases l with
    | zero => simpa using hL
    | succ l => simp [iteratedFDeriv_succ_const]
  have h := compJetBound hU₁ hf₁ hp₁ hpoint j B 1 hjet hjetP
  have hcomp : f₁ ∘ P₁ = fun z => f (P (ε • z)) := by
    funext z
    simp [f₁, P₁, smul_smul, he.ne']
  rw [hcomp, scaleJet (fun z => f (P z)) he, hy, one_pow, mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj) hB)

/-- The stacked gradient of the affine plus periodic cell correction has
uniform scaled jets through the first derivative. SZ16 L2177–2193. -/
public theorem cellGradJets {A : Coeff d m} {χ : Corrector d m} (hχ : IsCorrector A χ) :
    ∃ C > 0, ∀ ε : ℝ, 0 < ε → ∀ k β,
      ContDiff ℝ ∞ (affineCell χ ε k β) ∧
      ContDiff ℝ ∞ (gradVec (affineCell χ ε k β)) ∧
      ScaledDerivBound 1 ε univ C (gradVec (affineCell χ ε k β)) := by
  let W (p : Fin d × Fin m) : Field d m := fun y => affine p.1 p.2 y + χ p.1 p.2 y
  have hW (p) : ContDiff ℝ ∞ (W p) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) p.1).contDiff.smul contDiff_const).add (hχ p.1 p.2).1
  let f (p : Fin d × Fin m) := gradVec (W p)
  have hf p : ContDiff ℝ ∞ (f p) := by
    apply contDiff_euclidean.2
    rintro ⟨i, α⟩
    exact contDiff_euclidean.1 (((hW p).fderiv_right (by simp)).clm_apply contDiff_const :
      ContDiff ℝ ∞ (derivCoord i (W p))) α
  have hp (p) : Periodic (f p) := by
    intro x z
    ext ⟨i, α⟩
    let L : Point d →L[ℝ] Value m := (EuclideanSpace.proj (𝕜 := ℝ) p.1).smulRight (basis p.2)
    have hA : affine p.1 p.2 = L := rfl
    have hdχ := ((TorusSmoothData.proof d (χ p.1 p.2)
      ⟨(hχ p.1 p.2).1, (hχ p.1 p.2).2.1⟩).1 [i]).1.2 x z
    change derivCoord i (W p) (x + lattice z) α = derivCoord i (W p) x α
    have hder y : derivCoord i (W p) y = L (basis i) + derivCoord i (χ p.1 p.2) y := by
      change derivCoord i (fun z => affine p.1 p.2 z + χ p.1 p.2 z) y = _
      rw [hA, derivCoord, fderiv_fun_add L.differentiableAt
        ((hχ p.1 p.2).1.differentiable (by simp) y), L.fderiv, add_apply]
      rfl
    rw [hder, hder]
    exact congrArg (fun v : Value m => (L (basis i) + v) α) hdχ
  obtain ⟨C, hC, hc⟩ := periodicJets f hf hp 1
  refine ⟨C,hC,fun ε he k β => ?_⟩
  have ha : affineCell χ ε k β = fun x => ε • W (k,β) (ε⁻¹ • x) := by
    funext x
    simp [affineCell, W, affine, smul_add, smul_smul, he.ne']
  have hv : ContDiff ℝ ∞ (fun x => W (k,β) (ε⁻¹ • x)) :=
    (hW _).comp (contDiff_id.const_smul _)
  have heq : gradVec (affineCell χ ε k β) = fun x => f (k,β) (ε⁻¹ • x) := by
    funext x
    ext ⟨i, α⟩
    have h' : derivCoord i (fun x => W (k,β) (ε⁻¹ • x)) x =
        ε⁻¹ • derivCoord i (W (k,β)) (ε⁻¹ • x) := by
      simpa [cellDerivs] using (CellRescale.proof d (W (k,β)) (hW _) ε 0 he).2.1 [i] x
    change derivCoord i (affineCell χ ε k β) x α = derivCoord i (W (k,β)) (ε⁻¹ • x) α
    have hder : derivCoord i (affineCell χ ε k β) x = derivCoord i (W (k,β)) (ε⁻¹ • x) := by
      rw [ha, derivCoord, fderiv_fun_const_smul (hv.differentiable (by simp) x), smul_apply]
      change ε • derivCoord i (fun z => W (k,β) (ε⁻¹ • z)) x = _
      rw [h', smul_smul, mul_inv_cancel₀ he.ne', one_smul]
    rw [hder]
  refine ⟨ha ▸ hv.const_smul ε, ?_, ?_⟩
  · rw [heq]
    exact (hf _).comp (contDiff_id.const_smul _)
  · rw [heq]
    exact fastJets (f (k,β)) ε C he 1 (hc _)

end BoundaryLayers.NeumannComparison
