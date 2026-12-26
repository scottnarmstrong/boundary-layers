/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Bdry.Comparison
import BoundaryLayers.Proofs.Bdry.NeumannNearCapAndBoundaryComparison.ConormalJets
import BoundaryLayers.Proofs.Bdry.NeumannNearCapAndBoundaryComparison.GraphTrace
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import BoundaryLayers.Proofs.Dio.TangentGraphQuadrature.GraphReplacement
import BoundaryLayers.Proofs.Found.UnitBallWitnessAndSupportingCaps.Main

/-! Moving the differentiated flat field to the supporting plane.
SZ16 L1850–1854, L2177–2185 and L2335–2342. -/

open Set Filter Metric
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers.NeumannComparison

variable {d m : ℕ}

/-- The orthogonal projection to the supporting plane is on its boundary. -/
public theorem projectionMem {n p y : Point d} (hn : ‖n‖ = 1) :
    p + project n (y - p) ∈ frontier (halfSpace n (inner ℝ p n)) := by
  rw [(halfSpaceSets hn (inner ℝ p n)).2.2]
  change inner ℝ (p + project n (y - p)) n = inner ℝ p n
  have hzero : inner ℝ (project n (y - p)) n = 0 := by
    rw [project, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn,
      one_pow, mul_one, real_inner_comm (y - p) n, sub_self]
  rw [inner_add_left, hzero, add_zero]

/-- The normal variation is linear and the height above the tangent plane
is quadratic. SZ16 L1854 and L2182–2185. -/
public theorem boundaryGeometry (Ω : Domain d) (hd : 2 ≤ d) :
    ∃ ρ > 0, ∃ C > 0, ∀ p ∈ boundary Ω, ∀ y ∈ boundary Ω, ∀ r : ℝ,
      0 < r → r ≤ ρ → y ∈ ball p r →
      ‖Ω.normal y - Ω.normal p‖ ≤ C * r ∧
        ‖y - (p + project (Ω.normal p) (y - p))‖ ≤ C * r ^ 2 := by
  obtain ⟨ρ, J, hρ, _, hJ, hcharts⟩ := DomainClassCharts.proof Ω hd
  obtain ⟨N, B, hB, hN, hNe, hNj⟩ := normalJets Ω 1
  let C := 1 + d * B + J 2
  have hJ₂ := hJ 2
  refine ⟨ρ, hρ, C, by dsimp [C]; positivity, ?_⟩
  intro p hp y hy r hr hrρ hyr
  obtain ⟨E,h,hG,hh⟩ := hcharts Ω.interior Ω.normal (referenceClass Ω) p hp
  obtain ⟨z,hz,rfl⟩ := (DioGraphGeometry.proof Ω p ρ (J 2) E h hp hρ hJ₂ hG (hh 2)).1
    r hr hrρ ⟨hy, hyr⟩
  let y := dioGraphPoint p (Ω.normal p) E h z
  have hcoord (i : Fin d) : ‖(Ω.normal y - Ω.normal p) i‖ ≤ B * r := by
    let f := fun x => N x i
    have hf : ContDiff ℝ ∞ f := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hN
    have hdf x : ‖fderiv ℝ f x‖ ≤ B := by simpa only [norm_iteratedFDeriv_one] using hNj i 1 le_rfl x
    have hdiff := (convex_univ : Convex ℝ (univ : Set (Point d))).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hf.differentiable (by simp) x) (fun x _ => hdf x) (mem_univ p) (mem_univ y)
    have hNyp : N y = Ω.normal y := hNe hy
    have hNp : N p = Ω.normal p := hNe hp
    have hh : ‖f y - f p‖ ≤ B * r :=
      hdiff.trans (mul_le_mul_of_nonneg_left (show ‖y - p‖ ≤ r by
        rw [← dist_eq_norm]
        exact (mem_ball.1 hyr).le) hB.le)
    change ‖Ω.normal y i - Ω.normal p i‖ ≤ B * r
    simpa only [f, hNyp, hNp] using hh
  let v := Ω.normal y - Ω.normal p
  have hv : ∑ i : Fin d, v i • basis i = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, basis] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
  refine ⟨?_, ?_⟩
  · change ‖v‖ ≤ _
    rw [← hv]
    calc
      _ ≤ ∑ i : Fin d, ‖v i • basis i‖ := norm_sum_le ..
      _ ≤ ∑ _i : Fin d, B * r := Finset.sum_le_sum fun i _ => by
        simpa [norm_smul, basis, v] using hcoord i
      _ = ((d : ℝ) * B) * r := by simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hr.le
  · obtain ⟨_, hcoord⟩ := graphCoordinates (p := p) (h := h) hG.1 hG.2.1
    have hb := (DioGraphGeometry.proof Ω p ρ (J 2) E h hp hρ hJ₂ hG (hh 2)).2.2
      z (ball_subset_ball hrρ hz) 1 one_pos
    rw [(hcoord z).2]
    calc
      _ ≤ J 2 * ‖z‖ ^ 2 / 2 := by simpa using hb.1
      _ ≤ J 2 * r ^ 2 := by
        have h := pow_le_pow_left₀ (norm_nonneg z) (by simpa using (mem_ball.1 hz).le) 2
        nlinarith [mul_le_mul_of_nonneg_left h hJ₂]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [mul_nonneg (Nat.cast_nonneg d) hB.le]) (sq_nonneg r)

/-- Smoothness of the Euclidean gradient stack on the given closed side. -/
public theorem nearGrad {S : Set (Point d)} {u : Field d m} (hu : SmoothNear S u) :
    SmoothNear S (gradVec u) := by
  obtain ⟨U, hU, hsub, hs⟩ := hu
  refine ⟨U,hU,hsub,contDiffOn_euclidean.2 ?_⟩
  rintro ⟨i,α⟩
  exact contDiffOn_euclidean.1 ((hs.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply
    contDiffOn_const : ContDiffOn ℝ ∞ (derivCoord i u) U) α

public theorem gradAdd {u v : Field d m} {x : Point d} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    gradVec (u + v) x = gradVec u x + gradVec v x := by
  ext ⟨i,α⟩
  simp only [gradVec, derivCoord, vec, PiLp.toLp_apply, fderiv_add hu hv, add_apply, PiLp.add_apply]

public theorem gradSub {u v : Field d m} {x : Point d} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    gradVec (u - v) x = gradVec u x - gradVec v x := by
  ext ⟨i,α⟩
  simp only [gradVec, derivCoord, vec, PiLp.toLp_apply, fderiv_sub hu hv, sub_apply, PiLp.sub_apply]

/-- Compare the flat gradient at a boundary point and its projection. Its
first scaled derivative gives a Lipschitz bound along the normal segment.
SZ16 L2177–2193. -/
public theorem flatShift {n p : Point d} (hn : ‖n‖ = 1)
    {u v : Field d m} {ε A B : ℝ} (he : 0 < ε) (_hA : 0 ≤ A) (_hB : 0 ≤ B) :
    let D := closure (halfSpace n (inner ℝ p n))
    SmoothNear D u → SmoothNear D v →
    ScaledDerivBound 1 ε D A (gradVec u) → ScaledDerivBound 1 ε D B (gradVec v) →
    ∀ y ∈ D, ∀ yp ∈ D,
      ‖gradVec (u + v) y‖ ≤ A + B ∧
        ‖gradVec (u + v) y - gradVec (u + v) yp‖ ≤ ((A + B) / ε) * ‖y - yp‖ := by
  dsimp only
  intro hu hv huj hvj y hy yp hyp
  let D := closure (halfSpace n (inner ℝ p n))
  have hug := nearGrad hu
  have hvg := nearGrad hv
  have hdu (x) (hx : x ∈ D) : ‖fderiv ℝ (gradVec u) x‖ ≤ A / ε := by
    apply (le_div_iff₀ he).2
    simpa only [pow_one, norm_iteratedFDeriv_one, mul_comm] using huj 1 le_rfl x hx
  have hdv (x) (hx : x ∈ D) : ‖fderiv ℝ (gradVec v) x‖ ≤ B / ε := by
    apply (le_div_iff₀ he).2
    simpa only [pow_one, norm_iteratedFDeriv_one, mul_comm] using hvj 1 le_rfl x hx
  have huu (x) (hx : x ∈ D) : ‖gradVec u x‖ ≤ A := by simpa using huj 0 (by omega) x hx
  have hvv (x) (hx : x ∈ D) : ‖gradVec v x‖ ≤ B := by simpa using hvj 0 (by omega) x hx
  have hsum x (hx : x ∈ D) : gradVec (u + v) x = gradVec u x + gradVec v x :=
    gradAdd ((nearPoint hu hx).differentiableAt (by simp)) ((nearPoint hv hx).differentiableAt (by simp))
  rw [hsum y hy, hsum yp hyp]
  refine ⟨(norm_add_le _ _).trans (add_le_add (huu y hy) (hvv y hy)), ?_⟩
  have huDiff := segBound (closedHalfConvex hn) hug hdu hyp hy
  have hvDiff := segBound (closedHalfConvex hn) hvg hdv hyp hy
  rw [show gradVec u y + gradVec v y - (gradVec u yp + gradVec v yp) =
    (gradVec u y - gradVec u yp) + (gradVec v y - gradVec v yp) by abel]
  exact (norm_add_le _ _).trans ((add_le_add huDiff hvDiff).trans_eq (by ring))

end BoundaryLayers.NeumannComparison
