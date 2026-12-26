/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Rate.BoundaryAverage
import BoundaryLayers.Proofs.Cell.CellColumns.Main
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.Effective.Main
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Geometry.Manifold.PartitionOfUnity
import BoundaryLayers.Proofs.Lift.Reconstruction.Reconstruction
import BoundaryLayers.Proofs.Rate.PatchGeometry.RatePatchReturn
import BoundaryLayers.Proofs.Rate.PatchGeometry.RatePatchFreeze
import BoundaryLayers.Proofs.Rate.PatchGeometry.RatePatchMean
import BoundaryLayers.Proofs.Rate.PatchGeometry.RatePatchCompare
import BoundaryLayers.Proofs.Rate.PatchAveraging.RatePatchAverage
import BoundaryLayers.Proofs.Rate.PatchAveraging.RateMeanIdentification
import BoundaryLayers.Proofs.Rate.PatchAveraging.RatePatchSum
public import BoundaryLayers.Statements.Rate.PatchTests
import BoundaryLayers.Proofs.Dio.TangentGraphQuadrature.GraphReplacement
import BoundaryLayers.Proofs.Dio.CertificateAndArithmeticTail.NormalArithmetic
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
public import BoundaryLayers.Statements.Rate.Problems
public import BoundaryLayers.Statements.Lift.Solve
public import BoundaryLayers.Statements.Lift.Physical
public import BoundaryLayers.Statements.Bdry.Comparison
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Whole-boundary Dirichlet averaging. AKMP L1489–1516, L1566–1618
and L1642–1675, with the inward-depth convention of SZ17 L565–605 and L642–672. -/

open MeasureTheory Set Filter Function
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

noncomputable section

namespace BoundaryLayers.RateAverageDirichlet

variable {d m : ℕ}

public theorem scaledLeaf {A : Coeff d m} {n : Point d} {a ε M : ℝ}
    {g : Field d m} {v : LiftFunction d m} {k : ℕ}
    (hLeaf : LiftLeafCalculus.Stmt) (hA : SmoothCoefficients A)
    (hn : ‖n‖ = 1) (hε : 0 < ε) (hv : DirichletLift A n g v)
    (hzero : ∀ θ t, 0 ≤ t → ‖v (θ, t)‖ ≤ M)
    (hjets : ∀ j < k, ∀ θ t, 0 ≤ t →
      (d : ℝ) * ∑ i, ‖iteratedFDeriv ℝ j (liftDeriv n i v) (θ, t)‖ ≤ M) :
    let D := halfSpace n a
    let u := fun x => ε • liftLeaf n (ε⁻¹ * a) 0 v (ε⁻¹ • x)
    SmoothNear (closure D) u ∧
    EqOn (ellipticOp (oscillating A ε) u) 0 D ∧
    EqOn u (fun x => ε • g (ε⁻¹ • x)) (frontier D) ∧
    ScaledDerivBound k ε (closure D) (M * ε) u := by
  dsimp only
  let a' := ε⁻¹ * a
  let w := liftLeaf n a' 0 v
  let T := fun x : Point d => ε⁻¹ • x
  let u := fun x => ε • w (T x)
  let z := fun y : Point d => (y + (a' - inner ℝ y n) • n + 0, a' - inner ℝ y n)
  obtain ⟨hw, _, _, hEq, htrace, hjet⟩ :=
    hLeaf d m A hA n 0 a' hn v hv.1.1
  have hin : ∀ x ∈ closure (halfSpace n a), inner ℝ x n ≤ a :=
    fun _ hx => closure_lt_subset_le (continuous_id.inner continuous_const) continuous_const hx
  have hscale (x : Point d) : inner ℝ (T x) n = ε⁻¹ * inner ℝ x n := by
    simp [T, real_inner_smul_left]
  have hle (x : Point d) (hx : inner ℝ x n ≤ a) : inner ℝ (T x) n ≤ a' := by
    rw [hscale]
    exact mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hε.le)
  have hlt (x : Point d) (hx : x ∈ halfSpace n a) : T x ∈ halfSpace n a' := by
    change inner ℝ (T x) n < a'
    rw [hscale]
    exact mul_lt_mul_of_pos_left hx (inv_pos.mpr hε)
  have hT : ContDiff ℝ ∞ T := contDiff_id.const_smul _
  have hwAt (x : Point d) (hx : inner ℝ (T x) n ≤ a') : ContDiffAt ℝ ∞ w (T x) :=
    smoothNear_at hw hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨U, hU, hsub, hsm⟩ := hw
    exact ⟨T ⁻¹' U, hU.preimage hT.continuous, fun x hx => hsub (hle x (hin x hx)),
      (hsm.comp hT.contDiffOn (mapsTo_preimage _ _)).const_smul ε⟩
  · intro x hx
    have htx := hlt x hx
    have hgrad (j : Fin d) (y : Point d) (hy : inner ℝ (T y) n ≤ a') :
        derivCoord j u y = derivCoord j w (T y) := by
      have hd := ((hwAt y hy).differentiableAt (by simp)).hasFDerivAt
      have h := (hd.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul ε⁻¹)).const_smul ε
      change fderiv ℝ u y (basis j) = _
      change HasFDerivAt u _ y at h
      rw [h.fderiv]
      simp [derivCoord, smul_smul, hε.ne']
    have hflux (i : Fin d) : flux (oscillating A ε) u i =ᶠ[𝓝 x]
        fun y => flux A w i (T y) := by
      filter_upwards [(isOpen_lt (continuous_id.inner continuous_const) continuous_const).mem_nhds hx]
        with y hy
      ext α
      change (∑ j, ∑ β, A (T y) i j α β * derivCoord j u y β) =
        ∑ j, ∑ β, A (T y) i j α β * derivCoord j w (T y) β
      simp only [hgrad _ _ (le_of_lt (hlt y hy))]
    have hfluxDiff (i : Fin d) : DifferentiableAt ℝ (flux A w i) (T x) := by
      have hsm : ContDiffAt ℝ ∞ (flux A w i) (T x) := by
        apply contDiffAt_euclidean.mpr
        intro α
        change ContDiffAt ℝ ∞
          (fun y => ∑ j, ∑ β, A y i j α β * derivCoord j w y β) (T x)
        exact ContDiffAt.sum fun j _ => ContDiffAt.sum fun β _ =>
          (hA.2 i j α β).contDiffAt.mul (contDiffAt_euclidean.mp
            (((hwAt x (le_of_lt htx)).fderiv_right (by simp)).clm_apply contDiffAt_const) β)
      exact hsm.differentiableAt (by simp)
    have hrow (i : Fin d) : derivCoord i (flux (oscillating A ε) u i) x =
        ε⁻¹ • derivCoord i (flux A w i) (T x) := by
      have h := (hfluxDiff i).hasFDerivAt.comp x
        ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul ε⁻¹)
      unfold derivCoord
      rw [(h.congr_of_eventuallyEq (hflux i)).fderiv]
      simp
    have hwEq : ellipticOp A w (T x) = 0 := by
      have he := hEq (T x) htx
      simp only [add_zero] at he
      change ellipticOp A w (T x) = -(∑ i, liftDeriv n i (liftFlux A n v i)
        ((T x) + (a' - inner ℝ (T x) n) • n, a' - inner ℝ (T x) n)) at he
      rw [he, hv.2.1 _ _ (sub_pos.mpr htx), neg_zero]
    change ellipticOp (oscillating A ε) u x = 0
    calc
      _ = ε⁻¹ • ellipticOp A w (T x) := by simp only [ellipticOp, hrow, Finset.smul_sum, smul_neg]
      _ = 0 := by rw [hwEq, smul_zero]
  · intro x hx
    have hf : inner ℝ x n = a :=
      frontier_lt_subset_eq (continuous_id.inner continuous_const) continuous_const hx
    have ht : inner ℝ (T x) n = a' := by rw [hscale, hf]
    change ε • liftLeaf n a' 0 v (T x) = ε • g (T x)
    rw [(htrace (T x) ht).1, add_zero, hv.2.2]
  · intro j hj x hx
    change ε ^ j * ‖iteratedFDeriv ℝ j u x‖ ≤ M * ε
    have ht := hle x (hin x hx)
    let e : Point d ≃L[ℝ] Point d := (LinearEquiv.smulOfNeZero ℝ (Point d)
      ε⁻¹ (inv_ne_zero hε.ne')).toContinuousLinearEquiv
    have he (y : Point d) : e y = T y := rfl
    have hwj : iteratedFDeriv ℝ j (w ∘ T) x =
        ε⁻¹ ^ j • iteratedFDeriv ℝ j w (T x) := by
      have h := e.iteratedFDerivWithin_comp_right w uniqueDiffOn_univ (mem_univ (e x)) j
      simp only [preimage_univ, iteratedFDerivWithin_univ] at h
      change iteratedFDeriv ℝ j (w ∘ T) x = _ at h
      rw [h]
      apply ContinuousMultilinearMap.ext
      intro v'
      simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, smul_apply]
      change (iteratedFDeriv ℝ j w (T x)) (fun i => e (v' i)) = _
      simpa only [he, T, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        using (iteratedFDeriv ℝ j w (T x)).map_smul_univ (fun _ => ε⁻¹) v'
    have hu : ContDiffAt ℝ j (w ∘ T) x :=
      ((hwAt x ht).comp x hT.contDiffAt).of_le (by simp)
    have hcancel : ε ^ j * (ε⁻¹ ^ j) = 1 := by rw [← mul_pow, mul_inv_cancel₀ hε.ne', one_pow]
    change ε ^ j * ‖iteratedFDeriv ℝ j (fun y => ε • (w ∘ T) y) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' hu, hwj, norm_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos hε, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      _ = ‖iteratedFDeriv ℝ j w (T x)‖ * ε := by
        calc
          _ = (ε ^ j * ε⁻¹ ^ j) * (‖iteratedFDeriv ℝ j w (T x)‖ * ε) := by ring
          _ = _ := by rw [hcancel, one_mul]
      _ ≤ M * ε := mul_le_mul_of_nonneg_right (by
        cases j with
        | zero =>
          simpa [w, liftLeaf, z] using hzero (z (T x)).1 (z (T x)).2 (sub_nonneg.mpr ht)
        | succ j =>
          exact (hjet j (T x) ht).trans
            (hjets j (by omega) (z (T x)).1 (z (T x)).2 (sub_nonneg.mpr ht))) hε.le

/-- Choose a common finite-order bound before the normal and the layer family. -/
public theorem layerBounds {A : Coeff d m} {χ : Corrector d m} {ell : ℝ}
    (hFinite : RateCoefficientFinite.Stmt) (hValue : LiftDirichletValue.Stmt)
    (hEnergy : LiftHomogeneousEnergy.Stmt) (hSlab : LiftGradSlab.Stmt)
    (hd : 2 ≤ d) (hA : SmoothCoefficients A) (hEll : Elliptic ell A)
    (hχ : IsCorrector A χ) (K : ℕ) :
    ∃ L > 0, ∀ (n : Point d), ‖n‖ = 1 → ∀ k β v,
      DirichletLift A n (fun θ => -χ k β θ) v →
      (∀ θ t, 0 ≤ t → ‖v (θ, t)‖ ≤ L) ∧
      (∀ j ≤ K, ∀ i θ t, 0 ≤ t →
        ‖iteratedFDeriv ℝ j (liftDeriv n i v) (θ, t)‖ ≤ L) := by
  classical
  let r := K + d + 3
  obtain ⟨Ac, hAc, hcoef⟩ := hFinite A (r + d + 4)
    hA
  have hcoef' (s : ℕ) (hs : s ≤ r + d + 4) : CoefficientBound s Ac A :=
    fun j hj => hcoef j (hj.trans hs)
  obtain ⟨B, hB, hcell⟩ := CellCorrectorBounds.proof d m (r + 1) ell Ac hEll.1 hAc.le
  have hb (k β) : CellJetBound (r + 1) B (χ k β) :=
    hcell A χ hEll hA (hcoef' _ (by omega)) hχ k β
  obtain ⟨Cv, hCv, hval⟩ := hValue d hd m ell Ac hEll.1 hAc.le
  choose Cs hCs slab using fun j => hSlab d j m
  choose Ce hCe energy using fun j : ℕ => hEnergy d (j + d + 3) hd m ell Ac hEll.1 hAc.le
  let L := Cv * B + ∑ j ∈ Finset.range (K + 1), Cs j * (Ce j * B)
  have hterm (j : ℕ) : 0 ≤ Cs j * (Ce j * B) :=
    mul_nonneg (hCs j).le (mul_nonneg (hCe j).le hB.le)
  have hsum : 0 ≤ ∑ j ∈ Finset.range (K + 1), Cs j * (Ce j * B) :=
    Finset.sum_nonneg fun j _ => hterm j
  refine ⟨L, add_pos_of_pos_of_nonneg (mul_pos hCv hB) hsum, ?_⟩
  intro n hn k β v hv
  refine ⟨?_, ?_⟩
  · intro θ t ht
    refine (hval A hEll hA (hcoef' _ (by omega)) n hn _ v B hv ?_ θ t ht).trans
      (le_add_of_nonneg_right hsum)
    intro y
    simpa [cellDerivs] using hb k β [] (by simp) y
  · intro j hj i θ t ht
    have htorus : TorusSmooth (fun θ => -χ k β θ) :=
      ⟨(hχ k β).1.neg, fun θ z => congrArg Neg.neg ((hχ k β).2.1 θ z)⟩
    have hneg (w : List (Fin d)) :
        cellDerivs w (fun θ => -χ k β θ) = fun θ => -cellDerivs w (χ k β) θ := by
      induction w with
      | nil => rfl
      | cons i w ih =>
        rw [cellDerivs, ih]
        funext y
        simp only [derivCoord, fderiv_fun_neg, neg_apply, cellDerivs]
    have hdatum : CellJetBound (j + d + 3 + 1) B (fun θ => -χ k β θ) := by
      intro w hw y
      rw [hneg, norm_neg]
      exact hb k β w (by omega) y
    have he := (energy j A hEll hA (hcoef' _ (by omega)) n hn).1 _ v B htorus hdatum hv
    calc
      _ ≤ Cs j * liftGradJet n v (j + d + 3) := (slab j n v hv.1).1 i θ t ht
      _ ≤ Cs j * (Ce j * B) := mul_le_mul_of_nonneg_left he (hCs j).le
      _ ≤ ∑ j ∈ Finset.range (K + 1), Cs j * (Ce j * B) :=
        Finset.single_le_sum (fun j _ => hterm j) (Finset.mem_range.mpr (by omega))
      _ ≤ L := le_add_of_nonneg_left (mul_pos hCv hB).le

private theorem trace_fderiv_periodic {n : Point d} {v : LiftFunction d m}
    (hv : LiftClass n v) : Periodic (fun θ => fderiv ℝ v (θ, 0)) := by
  intro θ k
  let c : Point d × ℝ := (lattice k, 0)
  have he : EqOn (fun y => v (y + c)) v (cylinder d) := by
    rintro ⟨y, t⟩ ht
    simpa [c] using hv.2.1 t ht y k
  have hθ : (θ, (0 : ℝ)) ∈ cylinder d := (le_refl (0 : ℝ))
  have hθ' : (θ, (0 : ℝ)) + c ∈ cylinder d := by change 0 ≤ 0 + 0; simp
  have h₁ : DifferentiableAt ℝ (fun y => v (y + c)) (θ, 0) :=
    ((smoothNear_at hv.1 hθ').differentiableAt (by simp)).comp (θ, 0)
      (differentiableAt_id.add_const c)
  have h₂ := (smoothNear_at hv.1 hθ).differentiableAt (by simp)
  have h := fderivWithin_congr' (𝕜 := ℝ) he hθ
  rw [fderivWithin_eq_fderiv (cylinder_uniqueDiff d _ hθ) h₁,
    fderivWithin_eq_fderiv (cylinder_uniqueDiff d _ hθ) h₂, fderiv_comp_add_right] at h
  simpa [c] using h

private theorem trace_jet {n : Point d} {v : LiftFunction d m} (hv : LiftClass n v)
    (i : Fin d) (j : ℕ) (θ : Point d) :
    ‖iteratedFDeriv ℝ j (fun y => liftDeriv n i v (y, 0)) θ‖ ≤
      ‖iteratedFDeriv ℝ j (liftDeriv n i v) (θ, 0)‖ := by
  let e := ContinuousLinearMap.inl ℝ (Point d) ℝ
  have he : ‖e‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖(x, (0 : ℝ))‖ ≤ _
    simp
  obtain ⟨U, hU, hsub, hsm⟩ := smoothNear_direction hv.1 (project n (basis i), -n i)
  change ContDiffOn ℝ ∞ (liftDeriv n i v) U at hsm
  have hx : e θ ∈ U := hsub (show (θ, (0 : ℝ)) ∈ cylinder d from (le_refl (0 : ℝ)))
  change ‖iteratedFDeriv ℝ j (liftDeriv n i v ∘ e) θ‖ ≤
    ‖iteratedFDeriv ℝ j (liftDeriv n i v) (e θ)‖
  have hpre : IsOpen (e ⁻¹' U) := e.continuous.isOpen_preimage _ hU
  rw [← iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := liftDeriv n i v ∘ e) j hpre
    (show θ ∈ e ⁻¹' U from hx),
    e.iteratedFDerivWithin_comp_right hsm hU.uniqueDiffOn hpre.uniqueDiffOn hx (by simp),
    iteratedFDerivWithin_of_isOpen j hU hx]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) he)

private theorem lift_normal {n : Point d} (hn : ‖n‖ = 1) (v : LiftFunction d m)
    (z : Point d × ℝ) : -fderiv ℝ v z (0, 1) = ∑ i, n i • liftDeriv n i v z := by
  have h : liftDirection n n = -((0 : Point d), (1 : ℝ)) := by
    simp [liftDirection, project, hn]
  simp only [liftDeriv, ← liftDirection_basis, ← map_smul, ← map_sum, sum_liftDirection, h,
    map_neg]

@[expose] public def PhaseJet (k : ℕ) (B : ℝ) (f : Point d → ℝ) : Prop :=
  TorusSmooth f ∧ 0 ≤ B ∧ ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ B

public theorem PhaseJet.bound {k : ℕ} {B : ℝ} {f : Point d → ℝ}
    (hf : PhaseJet k B f) (x : Point d) : |f x| ≤ B := by
  simpa [Real.norm_eq_abs] using hf.2.2 0 (Nat.zero_le _) x

private theorem PhaseJet.lipschitz {k : ℕ} {B : ℝ} {f : Point d → ℝ}
    (hf : PhaseJet k B f) (hk : 1 ≤ k) (x y : Point d) : |f x - f y| ≤ B * dist x y := by
  rw [← Real.norm_eq_abs]
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.1.1.differentiable (by simp) z)
    (fun z _ => by rw [← norm_iteratedFDeriv_one]; exact hf.2.2 1 hk z)
    (mem_univ x) (mem_univ y)

public theorem PhaseJet.const {k : ℕ} {B c : ℝ} (hc : |c| ≤ B) :
    PhaseJet (d := d) k B (fun _ => c) := by
  refine ⟨⟨contDiff_const, fun _ _ => rfl⟩, (abs_nonneg c).trans hc, ?_⟩
  intro j _ x
  cases j with
  | zero => simpa [Real.norm_eq_abs] using hc
  | succ j => simpa [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)] using
      (abs_nonneg c).trans hc

public theorem PhaseJet.sum {ι : Type*} [Fintype ι] {k : ℕ}
    {B : ι → ℝ} {f : ι → Point d → ℝ} (hf : ∀ i, PhaseJet k (B i) (f i)) :
    PhaseJet k (∑ i, B i) (fun x => ∑ i, f i x) := by
  refine ⟨⟨ContDiff.sum fun i _ => (hf i).1.1, fun x z => ?_⟩,
    Finset.sum_nonneg fun i _ => (hf i).2.1, ?_⟩
  · exact Finset.sum_congr rfl fun i _ => (hf i).1.2 x z
  · intro j hj x
    rw [iteratedFDeriv_fun_sum_apply (fun i _ => ((hf i).1.1.of_le (by simp)).contDiffAt)]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (hf i).2.2 j hj x)

private theorem PhaseJet.add {k : ℕ} {B C : ℝ} {f g : Point d → ℝ}
    (hf : PhaseJet k B f) (hg : PhaseJet k C g) :
    PhaseJet k (B + C) (fun x => f x + g x) := by
  refine ⟨⟨hf.1.1.add hg.1.1, fun x z => congrArg₂ (· + ·) (hf.1.2 x z) (hg.1.2 x z)⟩,
    add_nonneg hf.2.1 hg.2.1, fun j hj x => ?_⟩
  change ‖iteratedFDeriv ℝ j (f + g) x‖ ≤ _
  rw [iteratedFDeriv_add_apply (hf.1.1.of_le (by simp)).contDiffAt
    (hg.1.1.of_le (by simp)).contDiffAt]
  exact (norm_add_le _ _).trans (add_le_add (hf.2.2 j hj x) (hg.2.2 j hj x))

public theorem PhaseJet.mul {k : ℕ} {B C : ℝ} {f g : Point d → ℝ}
    (hf : PhaseJet k B f) (hg : PhaseJet k C g) :
    PhaseJet k (2 ^ k * B * C) (fun x => f x * g x) := by
  refine ⟨⟨hf.1.1.mul hg.1.1, fun x z => congrArg₂ (· * ·) (hf.1.2 x z) (hg.1.2 x z)⟩,
    by have := hf.2.1; have := hg.2.1; positivity, ?_⟩
  intro j hj x
  refine (norm_iteratedFDeriv_mul_le hf.1.1 hg.1.1 x (by simp)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * B * C :=
      Finset.sum_le_sum fun i hi => by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (hf.2.2 i (by have := Finset.mem_range.mp hi; omega) x)
            (by positivity)) (hg.2.2 (j - i) (by omega) x) (norm_nonneg _)
          (mul_nonneg (by positivity) hf.2.1)
    _ = 2 ^ j * B * C := by
      simp only [← Finset.sum_mul]
      congr 2
      exact_mod_cast Nat.sum_range_choose j
    _ ≤ _ := by have := hf.2.1; have := hg.2.1; gcongr; norm_num

private theorem PhaseJet.toCellJet {k : ℕ} {B : ℝ} {f : Point d → ℝ}
    (hf : PhaseJet k B f) : CellJetBound k B f := by
  intro w hw x
  have he (w : List (Fin d)) (y : Point d) :
      cellDerivs w f y = iteratedFDeriv ℝ w.length f y (fun i => basis (w.get i)) := by
    induction w generalizing y with
    | nil => simp [cellDerivs]
    | cons i w ih =>
      simp only [cellDerivs, derivCoord, List.length_cons]
      rw [funext ih]
      have hd := ((hf.1.1.iteratedFDeriv_right (by simp) :
        ContDiff ℝ ∞ (iteratedFDeriv ℝ w.length f)).differentiable (by simp)) y
      rw [hd.iteratedFDeriv_succ_apply_left']
      rfl
  rw [he]
  refine le_trans ?_ (hf.2.2 _ hw x)
  simpa [basis, PiLp.norm_single] using
    (iteratedFDeriv ℝ w.length f x).le_opNorm (fun i => basis (w.get i))

private theorem finitePhaseJets {ι : Type*} [Fintype ι] (k : ℕ)
    (f : ι → Point d → ℝ) (hf : ∀ i, TorusSmooth (f i)) :
    ∃ B ≥ 0, ∀ i, PhaseJet k B (f i) := by
  classical
  have hb (i : ι) (r : Fin (k + 1)) : ∃ C ≥ 0, ∀ x,
      ‖iteratedFDeriv ℝ (r : ℕ) (f i) x‖ ≤ C := by
    have hper : Periodic (iteratedFDeriv ℝ (r : ℕ) (f i)) := by
      intro x z
      rw [← iteratedFDeriv_comp_add_right, show (fun y => f i (y + lattice z)) = f i from
        funext fun y => (hf i).2 y z]
    obtain ⟨C, hC, hb⟩ := (TorusSmoothData.proof d _
      ⟨(hf i).1.iteratedFDeriv_right (by simp), hper⟩).2 0
    exact ⟨C, hC, fun x => hb [] (by simp) x⟩
  choose C hC hb using hb
  let B := ∑ i, ∑ r, C i r
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun r _ => hC i r
  refine ⟨B, hB, fun i => ⟨hf i, hB, ?_⟩⟩
  intro j hj x
  let r : Fin (k + 1) := ⟨j, by omega⟩
  exact (hb i r x).trans ((Finset.single_le_sum (fun s _ => hC i s) (Finset.mem_univ r)).trans
    (Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun s _ => hC l s) (Finset.mem_univ i)))

public theorem coordJet {g : Point d → Value m} {k : ℕ} {B : ℝ}
    (hg : TorusSmooth g) (hB : 0 ≤ B) (hb : ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ B)
    (i : Fin m) : PhaseJet k B (fun x => g x i) := by
  let p : Value m →L[ℝ] ℝ := EuclideanSpace.proj i
  refine ⟨⟨p.contDiff.comp hg.1, fun x z => congrArg p (hg.2 x z)⟩, hB, ?_⟩
  intro j hj x
  have hp : ‖p‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun v => by simpa [p] using PiLp.norm_apply_le v i)
  exact (p.norm_iteratedFDeriv_comp_left hg.1.contDiffAt (by simp)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hp).trans (hb j hj x))

public theorem phaseFactor {A : Coeff d m} {χ : Corrector d m} {L : ℝ} {K : ℕ}
    (hA : SmoothCoefficients A) (hχ : IsCorrector (adjoint A) χ)
    (hL : 0 ≤ L) :
    ∃ C > 0, ∀ n V, DirichletLayers A χ n V →
      (∀ k β j, j ≤ K → ∀ i θ,
        ‖iteratedFDeriv ℝ j (liftDeriv n i (V k β)) (θ, 0)‖ ≤ L) →
      ∀ α β, PhaseJet K C
        (fun θ => (normalBlock (adjoint A θ) n * normalSlope χ V n θ) α β) := by
  classical
  obtain ⟨Ca, hCa, ha⟩ := finitePhaseJets (d := d) K
    (ι := Fin d × Fin d × Fin m × Fin m)
    (fun ⟨i, j, α, β⟩ θ => adjoint A θ i j α β)
    (fun ⟨i,j,α,β⟩ => ⟨(hA.2 j i β α), fun θ z =>
      congrArg (fun T : Tensor d m => T j i β α) (hA.1 θ z)⟩)
  obtain ⟨Cc, hCc, hc⟩ := finitePhaseJets (d := d) K
    (ι := Fin d × Fin d × Fin m × Fin m)
    (fun ⟨i,k,α,β⟩ θ => derivCoord i (χ k β) θ α) (fun ⟨i,k,α,β⟩ => by
      let p : Value m →L[ℝ] ℝ := EuclideanSpace.proj α
      refine ⟨p.contDiff.comp (((hχ k β).1.fderiv_right (by simp)).clm_apply
        contDiff_const), fun θ z => ?_⟩
      have he : (fun y => χ k β (y + lattice z)) = χ k β :=
        funext fun y => (hχ k β).2.1 y z
      change fderiv ℝ (χ k β) (θ + lattice z) (basis i) α = _
      rw [← fderiv_comp_add_right, he]
      rfl)
  let bA := ∑ _ : Fin d, ∑ _ : Fin d, 2 ^ K * (2 ^ K * 1 * Ca) * 1
  let bS := 1 + ∑ _ : Fin d, 2 ^ K * 1 *
    ((∑ _ : Fin d, 2 ^ K * 1 * Cc) + ∑ _ : Fin d, 2 ^ K * 1 * L)
  let C := 1 + ∑ _ : Fin m, 2 ^ K * bA * bS
  refine ⟨C, by dsimp [C, bA, bS]; positivity, ?_⟩
  intro n V hV hvl α β
  have hn (i : Fin d) : |n i| ≤ 1 := by
    rw [← Real.norm_eq_abs, ← hV.1]
    exact PiLp.norm_apply_le n i
  have hnJ (i : Fin d) : PhaseJet (d := d) K 1 (fun _ => n i) := PhaseJet.const (hn i)
  have hnB (α β : Fin m) : PhaseJet K bA (fun θ => normalBlock (adjoint A θ) n α β) :=
    PhaseJet.sum fun i => PhaseJet.sum fun j => ((hnJ i).mul (ha (i,j,α,β))).mul (hnJ j)
  have ht (k : Fin d) (α β : Fin m) (i : Fin d) :
      PhaseJet K L (fun θ => liftDeriv n i (V k β) (θ, 0) α) := by
    have hv := (hV.2 k β).1.1
    refine coordJet ⟨sliceSmooth (smoothNear_direction hv.1 _) (le_refl 0), ?_⟩ hL
      (fun j hj θ => (trace_jet hv i j θ).trans (hvl k β j hj i θ)) α
    intro θ z
    exact congrArg (fun D => D (project n (basis i), -n i)) (trace_fderiv_periodic hv θ z)
  have hS (α β : Fin m) : PhaseJet K bS (fun θ => normalSlope χ V n θ α β) := by
    have eq (θ : Point d) : normalSlope χ V n θ α β =
        (1 : Block m) α β + ∑ k, n k *
          ((∑ i, n i * derivCoord i (χ k β) θ α) +
            ∑ i, n i * liftDeriv n i (V k β) (θ, 0) α) := by
      simp only [normalSlope, Matrix.add_apply, Matrix.of_apply]
      apply congrArg ((1 : Block m) α β + ·)
      apply Finset.sum_congr rfl
      intro k _
      let p : Value m →L[ℝ] ℝ := EuclideanSpace.proj α
      have hχn : fderiv ℝ (χ k β) θ n α = ∑ i, n i * derivCoord i (χ k β) θ α := by
        conv_lhs => rw [← sum_basis n]
        change p (fderiv ℝ (χ k β) θ (∑ i, n i • basis i)) = _
        simp only [derivCoord, map_sum, map_smul, smul_eq_mul]
        rfl
      have hvn := congrArg p (lift_normal hV.1 (V k β) (θ, 0))
      rw [hχn, sub_eq_add_neg]
      simp only [map_neg, map_sum, map_smul, smul_eq_mul] at hvn
      exact congrArg (fun t => n k * ((∑ i, n i * derivCoord i (χ k β) θ α) + t)) hvn
    rw [funext eq]
    have h1 : |(1 : Block m) α β| ≤ 1 := by by_cases h : α = β <;> simp [Matrix.one_apply, h]
    exact (PhaseJet.const h1).add (PhaseJet.sum fun k => (hnJ k).mul
      ((PhaseJet.sum fun i => (hnJ i).mul (hc (i,k,α,β))).add
        (PhaseJet.sum fun i => (hnJ i).mul (ht k α β i))))
  have hq := PhaseJet.sum fun γ => (hnB α γ).mul (hS γ β)
  refine ⟨by simpa only [Matrix.mul_apply] using hq.1, by dsimp [C, bA, bS]; positivity, ?_⟩
  intro j hj θ
  simp only [Matrix.mul_apply]
  exact (hq.2.2 j hj θ).trans (le_add_of_nonneg_left zero_le_one)

public theorem patchChain (Ω : Domain d) (hd : 2 ≤ d) (N : ℕ) (L α : ℝ)
    (hL : 0 ≤ L) (hα : 0 < α) (hα' : α < 1) :
    ∃ C > 0, ∀ (p : Point d) (ρ ε δ a D M c : ℝ)
      (E : Point (d - 1) →ₗᵢ[ℝ] Point d) (h : Point (d - 1) → ℝ)
      (w U V : Point d → ℝ) (K : Point d → ℝ),
      p ∈ boundary Ω → ε ∈ Ioc 0 1 → 0 < δ → δ < 1 / 4 → ε ≤ a →
      a ≤ 1 → 3 * a ≤ ρ → 0 ≤ D → 0 ≤ M →
      BoundaryGraph Ω.interior p (Ω.normal p) ρ E h →
      (∀ z ∈ Metric.ball 0 ρ, ‖iteratedFDeriv ℝ 2 h z‖ ≤ L) →
      0 < dioKappa (Ω.normal p) → ε ^ (1 - δ) ≤ 2 * a * dioKappa (Ω.normal p) →
      Continuous w → tsupport w ⊆ Metric.ball p (3 * a) →
      (∀ x ∈ boundary Ω, |w x| ≤ M) → ContinuousOn U (boundary Ω) →
      (∀ x ∈ boundary Ω ∩ Metric.ball p (3 * a),
        |U x - K (ε⁻¹ • x)| ≤ D * (Real.sqrt ε * bdryLog ε + ratePatchWeight ε a)) →
      PhaseJet (2 * N + d + 2) D K →
      c = average K → |c| ≤ D →
      MemLp V ⊤ (surface Ω) →
      (∀ᵐ x ∂surface Ω, x ∈ Metric.ball p (3 * a) → |V x - c| ≤ D * dist x p ^ α) →
      (let η := w ∘ dioGraphPoint p (Ω.normal p) E h
       ContDiff ℝ ∞ η ∧ tsupport η ⊆ Metric.ball 0 (3 * a) ∧
         ∀ z, a ^ N * ‖iteratedFDeriv ℝ N η z‖ ≤ M) →
      Integrable (w * U) (surface Ω) ∧ Integrable (w * V) (surface Ω) ∧
      |(∫ x, w x * U x ∂surface Ω) - ∫ x, w x * V x ∂surface Ω| ≤
        C * (a ^ (d - 1) * M * D * ratePatchBudget ε a δ α N) := by
  obtain ⟨C₁, hC₁, h₁⟩ := RatePatchCompare.proof Ω 3 hd (by norm_num)
  obtain ⟨C₂, hC₂, h₂⟩ := RatePatchFreeze.proof Ω 3 L hd (by norm_num) hL
  obtain ⟨C₃, hC₃, h₃⟩ := RatePatchAverage.proof d N 3 hd (by norm_num)
  obtain ⟨C₄, hC₄, h₄⟩ := RatePatchReturn.proof Ω 3 L hd (by norm_num) hL
  obtain ⟨C₅, hC₅, h₅⟩ := RatePatchMean.proof Ω 3 α hd (by norm_num) hα hα'
  let C := C₁ + C₂ + C₃ + C₄ + C₅
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro p ρ ε δ a D M c E h w U V K hp hε hδ hδ' hea ha hρ hD hM hg hh hκ hκa
    hw hws hwb hU hUbd hK hc hcb hV hmean hη
  let η := w ∘ dioGraphPoint p (Ω.normal p) E h
  have hKa : Continuous (fun x : Point d => K (ε⁻¹ • x)) :=
    hK.1.1.continuous.comp (continuous_const_smul _)
  obtain ⟨hIU, _, he₁⟩ := h₁ p ε a D M w U _ hε hea hD hM hw hws hU
    hKa.continuousOn (fun x hx => ⟨hwb x hx.1, hUbd x hx⟩)
  obtain ⟨_, _, he₂⟩ := h₂ p ρ ε a D M E h w (fun _ => K) hp hε hea hρ ha hD hM hg hh
    hw hws hwb hKa.continuousOn hK.1.1.continuous
    (fun x _ θ => ⟨hK.bound θ, by simpa using mul_nonneg hD (dist_nonneg (x := x) (y := p))⟩) (hK.lipschitz (by omega))
  obtain ⟨_, _, _, he₃⟩ := h₃ (Ω.normal p) p E K η ε δ a D M hg.1 hg.2.1 hκ hε hδ hδ'
    (hε.1.trans_le hea) hκa hM hK.1 hK.toCellJet hη.1 hη.2.1 hη.2.2
  obtain ⟨_, _, he₄⟩ := h₄ p ρ a M c E h w hp (hε.1.trans_le hea) hρ hM hg hh hw hws hwb
  obtain ⟨hIV, he₅⟩ := h₅ p a D M c w V (hε.1.trans_le hea) hD hM hw hws hwb hV hmean
  have he₃' : |(∫ z, η z * K (ε⁻¹ • (p + E z))) - c * (∫ z, η z)| ≤
      C₃ * a ^ (d - 1) * M * D * ε ^ ((N : ℝ) * δ) := hc.symm ▸ he₃
  have hcap : a ^ 2 ≤ ratePatchWeight ε a := by
    unfold ratePatchWeight
    exact le_min (by nlinarith [show 0 ≤ a from hε.1.le.trans hea])
      ((le_div_iff₀ hε.1).2 (mul_le_of_le_one_right (sq_nonneg a) hε.2))
  have hq : 0 ≤ ratePatchWeight ε a := le_trans (sq_nonneg _) hcap
  have hlog : 0 ≤ Real.sqrt ε * bdryLog ε :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by have := inv_nonneg.mpr hε.1.le; linarith))
  let e := ratePatchBudget ε a δ α N
  have h₁e : Real.sqrt ε * bdryLog ε + ratePatchWeight ε a ≤ e := by
    dsimp [e, ratePatchBudget]
    linarith [Real.rpow_nonneg hε.1.le ((N : ℝ) * δ),
      Real.rpow_nonneg (hε.1.le.trans hea) α]
  have h₂e : ratePatchWeight ε a ≤ e := by linarith
  have h₃e : ε ^ ((N : ℝ) * δ) ≤ e := by
    dsimp [e, ratePatchBudget]
    linarith [Real.rpow_nonneg (hε.1.le.trans hea) α]
  have h₅e : a ^ α ≤ e := by
    dsimp [e, ratePatchBudget]
    linarith [Real.rpow_nonneg hε.1.le ((N : ℝ) * δ)]
  have ha₀ : 0 ≤ a := hε.1.le.trans hea
  have he₄' : |c * (∫ z, η z) - c * (∫ x, w x ∂surface Ω)| ≤
      C₄ * a ^ (d - 1) * M * D * e := by
    refine he₄.trans ?_
    gcongr
    exact hcap.trans h₂e
  have H₁ := he₁.trans (mul_le_mul_of_nonneg_left h₁e (by positivity))
  have H₂ := he₂.trans (mul_le_mul_of_nonneg_left h₂e (by positivity))
  have H₃ := he₃'.trans (mul_le_mul_of_nonneg_left h₃e (by positivity))
  have H₅ := he₅.trans (mul_le_mul_of_nonneg_left h₅e (by positivity))
  refine ⟨hIU, hIV, ?_⟩
  change _ ≤ C * (a ^ (d - 1) * M * D * e)
  have htel := (abs_sub_le _ _ _).trans (add_le_add H₁
    ((abs_sub_le _ _ _).trans (add_le_add H₂ ((abs_sub_le _ _ _).trans
      (add_le_add H₃ ((abs_sub_le _ _ _).trans (add_le_add he₄' H₅)))))))
  change |(∫ x, w x * U x ∂surface Ω) - ∫ x, w x * V x ∂surface Ω| ≤ _ at htel
  exact htel.trans_eq (by dsimp [C]; ring)

public theorem globally_smooth {S : Set (Point d)} {f : Point d → Value m}
    (hS : IsCompact S) (hf : SmoothNear S f) :
    ∃ v : Field d m, ContDiff ℝ ∞ v ∧ ∀ x ∈ S, f =ᶠ[𝓝 x] v := by
  obtain ⟨U, hU, hsub, hf⟩ := hf
  obtain ⟨V, hV, hSV, hVU, _⟩ := exists_open_between_and_isCompact_closure hS hU hsub
  obtain ⟨W, hW, hSW, hWV, _⟩ := exists_open_between_and_isCompact_closure hS hV hSV
  obtain ⟨ζ, hζ, _, hζs, hζone⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    hV isClosed_closure hWV
  let v := fun x => ζ x • f x
  have hs : tsupport v ⊆ closure V := by
    simpa [tsupport, hζs] using tsupport_smul_subset_left ζ f
  refine ⟨v, contDiff_iff_contDiffAt.mpr (fun x => ?_), fun x hx => ?_⟩
  · by_cases hx : x ∈ U
    · exact hζ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
    · have hx' : x ∉ tsupport v := fun h => hx (hVU (hs h))
      have hzero : v =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds hx'] with y hy
        exact notMem_support.mp (fun h => hy (subset_tsupport _ h))
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  · filter_upwards [hW.mem_nhds (hSW hx)] with y hy
    change f y = ζ y • f y
    rw [(hζone _).mp (subset_closure hy), one_smul]

public theorem avg_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Point d → F} {C : ℝ} (h : ∀ x, ‖f x‖ ≤ C) : ‖average f‖ ≤ C := by
  have hμ := (TorusQuotientMeasure.proof d).2
  let : IsFiniteMeasure (torus d) := ⟨by rw [hμ]; exact ENNReal.one_lt_top⟩
  simpa [average, Measure.real, hμ] using norm_integral_le_of_norm_le_const
    (μ := torus d) (Filter.Eventually.of_forall h)

public theorem datumFreeze {Ω : Domain d} {p x : Point d} {ρ a L D : ℝ} {k : ℕ}
    {g : BoundaryInput d (Fin m)} {E : Point (d - 1) →ₗᵢ[ℝ] Point d}
    {h : Point (d - 1) → ℝ}
    (hsm : SmoothDatum g) (hD : RateDatumBound Ω k g D) (ha : 0 < a)
    (hρ : 3 * a ≤ ρ) (hL : 0 ≤ L) (hg : BoundaryGraph Ω.interior p (Ω.normal p) ρ E h)
    (hH : ∀ z ∈ Metric.ball 0 ρ, ‖iteratedFDeriv ℝ 2 h z‖ ≤ L)
    (hH₁ : ∀ z ∈ Metric.ball 0 ρ, ‖fderiv ℝ h z‖ ≤ L)
    (hp : p ∈ boundary Ω) (hx : x ∈ boundary Ω ∩ Metric.ball p (3 * a)) (θ : Point d) :
    ‖g (x, θ) - g (p, θ)‖ ≤ 3 * (1 + L) * D * a := by
  have hrad : 0 < ρ := (by positivity : 0 < 3 * a).trans_le hρ
  let G := dioGraphPoint p (Ω.normal p) E h
  obtain ⟨hcover, hmaps, _⟩ := DioGraphGeometry.proof Ω p ρ L E h hp hrad hL hg hH
  obtain ⟨z, hz, hz'⟩ := hcover (3 * a) (by positivity) hρ hx
  have hG₀ : G 0 = p := by simp [G, dioGraphPoint, hg.2.2.2.1]
  let gs := fun y => g (y, θ)
  have hgs : ContDiff ℝ ∞ gs := hsm.1.comp (contDiff_id.prodMk contDiff_const)
  have hdiff (y : Point (d - 1)) :
      HasFDerivAt G (E.toContinuousLinearMap - (fderiv ℝ h y).smulRight (Ω.normal p)) y :=
    (E.toContinuousLinearMap.hasFDerivAt.const_add p).sub
      ((hg.2.2.1.differentiable (by simp) y).hasFDerivAt.smul_const _)
  have hb (y : Point (d - 1)) (hy : y ∈ Metric.ball 0 ρ) :
      ‖fderiv ℝ (gs ∘ G) y‖ ≤ D * (1 + L) := by
    rw [((hgs.differentiable (by simp) (G y)).hasFDerivAt.comp y (hdiff y)).fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hD.2 _ (hmaps ⟨y, hy, rfl⟩) θ).1
        ((norm_sub_le _ _).trans (by
          rw [ContinuousLinearMap.norm_smulRight_apply, hg.1, mul_one]
          exact add_le_add (E.norm_toContinuousLinearMap_le) (hH₁ y hy)))
        (norm_nonneg _) hD.1)
  have hm := (convex_ball (0 : Point (d - 1)) ρ).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => (hgs.differentiable (by simp) (G y)).comp y (hdiff y).differentiableAt)
    hb (Metric.ball_subset_ball hρ hz) (Metric.mem_ball_self hrad)
  change ‖g (G 0, θ) - g (G z, θ)‖ ≤ _ at hm
  change G z = x at hz'
  rw [norm_sub_rev, hG₀, zero_sub, norm_neg, hz'] at hm
  exact hm.trans (by
    have hz₁ : ‖z‖ ≤ 3 * a := (show ‖z‖ < 3 * a by simpa [Metric.mem_ball, dist_zero_right] using hz).le
    calc
      _ ≤ D * (1 + L) * (3 * a) :=
        mul_le_mul_of_nonneg_left hz₁ (mul_nonneg hD.1 (by linarith))
      _ = _ := by ring)

private def blockOperator : Block m →L[ℝ] (Value m →L[ℝ] Value m) :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (Matrix.toEuclideanLin (m := Fin m) (n := Fin m) (𝕜 := ℝ)).toLinearMap).toContinuousLinearMap

public theorem effectiveModulus (Ω : Domain d) (H : Tensor d m) (ell Q : ℝ)
    (hH : Elliptic ell (fun _ => H)) (hQ : 0 ≤ Q) :
    ∃ C > 0, ∀ (gbar : Field d m) (D α : ℝ), 0 ≤ D → 0 < α → α < 1 →
      MemLp gbar ⊤ (surface Ω) →
      (∀ x ∈ boundary Ω, ‖rateEffectiveD Ω H gbar x‖ ≤ Q * D) →
      (∀ᵐ x ∂surface Ω, ∀ y ∈ boundary Ω, Diophantine (Ω.normal y) →
        ‖gbar x - gbar y‖ ≤ D * dist x y ^ α) →
      ∀ β, MemLp (fun x => rateEffectiveD Ω H gbar x β) ⊤ (surface Ω) ∧
        ∀ p ∈ boundary Ω, Diophantine (Ω.normal p) →
        ∀ᵐ x ∂surface Ω, x ∈ Metric.ball p 1 →
          |rateEffectiveD Ω H gbar x β - rateEffectiveD Ω H gbar p β| ≤
            C * D * dist x p ^ α := by
  let T := fun x => blockOperator (normalBlock H (Ω.normal x))
  have hT : SmoothNear (boundary Ω) T := by
    obtain ⟨U, hU, hs, hn⟩ := Ω.smoothNormal
    refine ⟨U, hU, hs, ?_⟩
    change ContDiffOn ℝ ∞ (blockOperator ∘ fun x => normalBlock H (Ω.normal x)) U
    apply blockOperator.contDiff.comp_contDiffOn
    apply contDiffOn_pi.mpr
    intro α
    apply contDiffOn_pi.mpr
    intro β
    change ContDiffOn ℝ ∞ (fun x => ∑ i, ∑ j, Ω.normal x i * H i j α β * Ω.normal x j) U
    exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hn).mul
        contDiffOn_const).mul ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn hn)
  have hcompact := Ω.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hcont : ContinuousOn T (boundary Ω) := fun x hx => (smoothNear_at hT hx).continuousAt.continuousWithinAt
  have hlocal : LocallyLipschitzOn (boundary Ω) T := by
    intro x hx
    obtain ⟨L, S, hS, hL⟩ := ((smoothNear_at hT hx).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).exists_lipschitzOnWith
    exact ⟨L, S, mem_nhdsWithin_of_mem_nhds hS, hL⟩
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hcompact hlocal
  obtain ⟨P, hP⟩ := hcompact.bddAbove_image hcont.norm
  let C := 1 + max 0 P + (L : ℝ) * (ell⁻¹ * Q)
  have hC : 0 < C := by have := hH.1; dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro gbar D α hD hα hα' hg hb hmod β
  have hae : ∀ᵐ x ∂surface Ω, x ∈ boundary Ω := ae_restrict_mem isClosed_frontier.measurableSet
  have heq (x : Point d) : T x (gbar x) = rateEffectiveD Ω H gbar x := rfl
  have hmeas : AEStronglyMeasurable (rateEffectiveD Ω H gbar) (surface Ω) := by
    rw [← funext heq]
    exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      ((hcont.aestronglyMeasurable isClosed_frontier.measurableSet
        (μ := Measure.euclideanHausdorffMeasure (d - 1))).prodMk hg.aestronglyMeasurable)
  refine ⟨memLp_top_of_bound ((EuclideanSpace.proj (𝕜 := ℝ) β).continuous.comp_aestronglyMeasurable
    hmeas) (Q * D) (hae.mono fun x hx => (PiLp.norm_apply_le _ β).trans (hb x hx)), ?_⟩
  intro p hp hpd
  obtain ⟨hinv, hinvB⟩ := CellNormalInverse.proof d m ell H hH.1 (fun y ξ => (hH.2 y ξ).1)
    (Ω.normal p) hpd.1
  have hgb : ‖gbar p‖ ≤ ell⁻¹ * (Q * D) := by
    have he : vec (((normalBlock H (Ω.normal p))⁻¹).mulVec fun i => rateEffectiveD Ω H gbar p i) =
        gbar p := by
      simp only [rateEffectiveD, vec, PiLp.toLp_apply, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hinv, Matrix.one_mulVec]
    rw [← he]
    exact (hinvB _).trans (mul_le_mul_of_nonneg_left (hb p hp) (inv_nonneg.mpr hH.1.le))
  filter_upwards [hae, hmod] with x hx hmodx hball
  have hdist : dist x p ≤ 1 := (Metric.mem_ball.mp hball).le
  have hpow : dist x p ≤ dist x p ^ α := by
    simpa using Real.rpow_le_rpow_of_exponent_ge' (x := dist x p) dist_nonneg hdist hα.le hα'.le
  have hTx : ‖T x‖ ≤ max 0 P := (hP (mem_image_of_mem _ hx)).trans (le_max_right _ _)
  have hTdiff : ‖T x - T p‖ ≤ (L : ℝ) * dist x p := by
    rw [← dist_eq_norm]
    exact hL.dist_le_mul x hx p hp
  rw [← Real.norm_eq_abs, ← PiLp.sub_apply]
  refine (PiLp.norm_apply_le _ β).trans ?_
  rw [← heq, ← heq]
  have hsplit : T x (gbar x) - T p (gbar p) =
      T x (gbar x - gbar p) + (T x - T p) (gbar p) := by simp [map_sub]
  rw [hsplit]
  calc
    _ ≤ ‖T x‖ * ‖gbar x - gbar p‖ + ‖T x - T p‖ * ‖gbar p‖ :=
      (norm_add_le _ _).trans (add_le_add ((T x).le_opNorm _) ((T x - T p).le_opNorm _))
    _ ≤ max 0 P * (D * dist x p ^ α) + ((L : ℝ) * dist x p ^ α) * (ell⁻¹ * (Q * D)) := by
      gcongr
      · exact hmodx p hp hpd
      · exact hTdiff.trans (mul_le_mul_of_nonneg_left hpow L.coe_nonneg)
    _ ≤ C * D * dist x p ^ α := by
      dsimp [C]
      calc
        _ = (max 0 P + (L : ℝ) * (ell⁻¹ * Q)) * D * dist x p ^ α := by ring
        _ ≤ _ := by gcongr; linarith

public theorem coordNorm (v : Value m) (B : ℝ) (hv : ∀ i, |v i| ≤ B) :
    ‖v‖ ≤ m * B := by
  conv_lhs => rw [← sum_basis v]
  exact (norm_sum_le _ _).trans (by
    simpa [norm_smul, basis, PiLp.norm_single, Real.norm_eq_abs] using
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) (fun i _ => hv i))

public theorem graphDist {p n : Point d} {E : Point (d - 1) →ₗᵢ[ℝ] Point d}
    {h : Point (d - 1) → ℝ} (hE : LinearMap.range E.toLinearMap = {u | inner ℝ u n = 0})
    (z : Point (d - 1)) : ‖z‖ ≤ dist (dioGraphPoint p n E h z) p := by
  have ho : inner ℝ (E z) n = 0 := by
    have hz : E z ∈ (LinearMap.range E.toLinearMap : Set (Point d)) := ⟨z, rfl⟩
    rwa [hE] at hz
  rw [dist_eq_norm, dioGraphPoint, add_sub_assoc, add_sub_cancel_left]
  have he := norm_sub_sq_real (E z) (h z • n)
  rw [real_inner_smul_right, ho, mul_zero, mul_zero, sub_zero, E.norm_map] at he
  nlinarith [sq_nonneg ‖h z • n‖, norm_nonneg z, norm_nonneg (E z - h z • n)]

end BoundaryLayers.RateAverageDirichlet
