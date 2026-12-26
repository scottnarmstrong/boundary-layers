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

/-! Extend the small conormal mismatch off the true surface at microscopic
scale. SZ16 L2177–2199. -/

open Set Filter Metric
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers.NeumannComparison

variable {d m : ℕ}

/-- The planar normal variation is small, including every scaled derivative.
SZ16 L2182–2193. -/
private theorem planarNormalJets {N : Point d → Point d} (hN : ContDiff ℝ ∞ N)
    {B ε r : ℝ} (hB : 0 ≤ B) (he : 0 < ε) (he₁ : ε ≤ 1) (her : ε ≤ r)
    (J : ℕ) (hJ : 1 ≤ J) (hNj : ∀ i : Fin d, ∀ j ≤ J, ∀ x,
      ‖iteratedFDeriv ℝ j (fun y => N y i) x‖ ≤ B)
    (p q : Point d) (hq : q ∈ ball p r) (L : Point d →L[ℝ] Point d) (hL : ‖L‖ ≤ 1)
    (i : Fin d) :
    let P := fun y => p + L (y - p)
    let f := fun y => N (P y) i - N p i
    ContDiff ℝ ∞ f ∧
      ScaledDerivBound J ε (ball q ε) (2 * (J.factorial : ℝ) * B * r) f := by
  let P := fun y => p + L (y - p)
  let a := fun y => N y i
  let f := fun y => a (P y) - a p
  have ha : ContDiff ℝ ∞ a := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hN
  have hp : ContDiff ℝ ∞ P := contDiff_const.add (L.contDiff.comp (contDiff_id.sub contDiff_const))
  have hap : ContDiff ℝ ∞ (a ∘ P) := ha.comp hp
  have hf : ContDiff ℝ ∞ f := hap.sub contDiff_const
  have hraw : ScaledDerivBound J 1 univ B a := fun j hj x _ => by simpa using hNj i j hj x
  obtain ⟨_, hj⟩ := affinePullback (globalNear ha univ) p L hL (fun x _ => mem_univ _)
    one_pos hB J hraw
  refine ⟨hf, ?_⟩
  intro j hj' y hy
  have hr : 0 < r := he.trans_le her
  have hdist : ‖y - p‖ ≤ 2 * r := by
    rw [← dist_eq_norm]
    linarith [dist_triangle y q p, mem_ball.1 hy, mem_ball.1 hq]
  by_cases hj0 : j = 0
  · rw [hj0, pow_zero, one_mul, norm_iteratedFDeriv_zero]
    have hd a₀ : ‖fderiv ℝ a a₀‖ ≤ B := by simpa only [norm_iteratedFDeriv_one] using hNj i 1 hJ a₀
    have hdiff := (convex_univ : Convex ℝ (univ : Set (Point d))).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => ha.differentiable (by simp) x) (fun x _ => hd x) (mem_univ p) (mem_univ (P y))
    have hPdist : ‖P y - p‖ ≤ 2 * r := by
      rw [show P y - p = L (y - p) by dsimp [P]; abel]
      exact ((L.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hL)).trans hdist
    have hfact : 1 ≤ (J.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos J
    calc
      _ ≤ B * ‖P y - p‖ := hdiff
      _ ≤ B * (2 * r) := mul_le_mul_of_nonneg_left hPdist hB
      _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hfact) (mul_nonneg hB hr.le)]
  · have hepow : ε ^ j ≤ ε := by
      simpa only [pow_one] using pow_le_pow_of_le_one he.le he₁ (show 1 ≤ j by omega)
    have heq : iteratedFDeriv ℝ j f y = iteratedFDeriv ℝ j (a ∘ P) y := by
      rw [show f = (a ∘ P) - (fun _ => a p) from rfl,
        iteratedFDeriv_sub_apply (hap.contDiffAt.of_le (by simp)) contDiffAt_const,
        iteratedFDeriv_const_of_ne hj0, Pi.zero_apply, sub_zero]
    have hjet := hj j hj' y (mem_univ _)
    simp only [one_pow, one_mul] at hjet
    rw [heq]
    calc
      _ ≤ ε * ((J.factorial : ℝ) * B) :=
        mul_le_mul hepow hjet (norm_nonneg _) he.le
      _ ≤ _ := by
        calc
          _ ≤ (2 * r) * ((J.factorial : ℝ) * B) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = _ := by ring

/-- A global smooth extension of the conormal on the cap with the required
small scaled jet norm. The constant is fixed before the microscopic scale,
the flat column and the two boundary centers. SZ16 L2177–2199. -/
public theorem comparisonConormalTrace (Ω : Domain d) (hd : 2 ≤ d)
    (J : ℕ) (hJ : 1 ≤ J) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C > 0, ∃ ρ₀ > 0, ∀ (ε r : ℝ) (p q : Point d) (Q : FluxField d m),
      0 < ε → ε ≤ 1 → ε ≤ r → r ^ 2 ≤ ε → r ≤ ρ₀ →
      p ∈ boundary Ω → q ∈ ball p r →
      let n := Ω.normal p
      let D := halfSpace n (inner ℝ p n)
      (∀ i, SmoothNear (closure D) (fluxRow Q i) ∧
        ScaledDerivBound (J + 1) ε (closure D) B (fluxRow Q i)) →
      EqOn (normalFlux (fun _ => n) Q) 0 (frontier D) →
      ∃ g : Field d m, ContDiff ℝ ∞ g ∧
        EqOn g (fun y => -normalFlux Ω.normal Q y) (boundary Ω ∩ ball q ε) ∧
        ScaledDerivBound J ε (closure Ω.interior ∩ ball q ε) (C * (r ^ 2 / ε)) g := by
  obtain ⟨N, A, hA, hN, hNe, hNj⟩ := normalJets Ω (J + 1)
  obtain ⟨ρ, M, hρ, _, hM, hcharts⟩ := DomainClassCharts.proof Ω hd
  let K := 1 + ∑ j ∈ Finset.range (J + 3), M j
  have hK : 0 < K := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ => hM j)
  have hKj (j : ℕ) (hj : j ≤ J + 2) : M j ≤ K :=
    (Finset.single_le_sum (fun j _ => hM j) (Finset.mem_range.mpr (by omega))).trans
      (le_add_of_nonneg_left zero_le_one)
  let D₀ := (d : ℝ) * (2 ^ (J + 1) * (A * B))
  let C₀ := ((J + 1).factorial : ℝ) * D₀ * (1 + (4 * K) * 2 ^ (J + 1)) ^ (J + 1)
  let C₁ := (d : ℝ) * (2 ^ J * ((2 * (J.factorial : ℝ) * A) * ((J.factorial : ℝ) * B)))
  let C := 1 + C₀ + C₁
  have hD₀ : 0 ≤ D₀ := by dsimp [D₀]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  refine ⟨C, by dsimp [C]; positivity, ρ / 2, half_pos hρ, ?_⟩
  intro ε r p q Q he he₁ her hre hrρ hp hq
  dsimp only
  intro hQ hQplane
  let n := Ω.normal p
  let D := halfSpace n (inner ℝ p n)
  have hr : 0 < r := he.trans_le her
  obtain ⟨E,h,hG,hh⟩ := hcharts Ω.interior Ω.normal (referenceClass Ω) p hp
  have hh' (j : ℕ) (hj : j ≤ J + 2) (z : Point (d - 1)) (hz : z ∈ ball 0 ρ) :
      ‖iteratedFDeriv ℝ j h z‖ ≤ K := (hh j z hz).trans (hKj j hj)
  let L := E.toContinuousLinearMap.adjoint
  let P := E.toContinuousLinearMap.comp L
  have hn : ‖n‖ = 1 := hG.1
  obtain ⟨hL, hcoord⟩ := graphCoordinates (p := p) (h := h) hn hG.2.1
  have hP : ‖P‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (by simpa only [one_mul] using mul_le_mul E.norm_toContinuousLinearMap_le hL (norm_nonneg _) zero_le_one)
  have hPlane (y : Point d) : p + P (y - p) ∈ frontier D := by
    rw [(halfSpaceSets hn (inner ℝ p n)).2.2]
    change inner ℝ (p + E (L (y - p))) n = inner ℝ p n
    rw [inner_add_left, graphInner hG.2.1, add_zero]
  have hnormal (i : Fin d) : SmoothNear (closure D) (fun x => N x i) ∧
      ScaledDerivBound (J + 1) ε (closure D) A (fun x => N x i) := by
    refine ⟨globalNear ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hN) _, ?_⟩
    intro j hj x hx
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ he.le he₁)).trans (hNj i j hj x)
  let f := normalFlux N Q
  obtain ⟨hfs, hfj⟩ := normalFluxJets he hA.le hB (J + 1) hnormal hQ
  have hfj' : ScaledDerivBound (J + 1) ε (closure D) (D₀ / ε * ε) f := by
    rw [div_mul_cancel₀ _ he.ne']
    exact hfj
  obtain ⟨w, hweq, hws, hwj⟩ := patchDisplacement (Ω := Ω) (p := p) (q := q)
    (B := D₀ / ε) (r := r) J hd hp hq hρ hK.le (div_nonneg hD₀ he.le) he he₁ her hre
    (by linarith) hG hh' hfs hfj'
  obtain ⟨w', hw's, hw'eq, hw'near⟩ := extendSmooth isClosed_closedBall hws
  have hw'j : ScaledDerivBound J ε (closure Ω.interior ∩ ball q ε) (C₀ * (r ^ 2 / ε)) w' := by
    intro j hj y hy
    have heq := hw'near y (by rw [interior_closedBall q he.ne']; exact hy.2)
    have heq' : w' =ᶠ[𝓝 y] w := heq
    rw [(heq'.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds]
    exact (hwj j hj y hy).trans_eq (by dsimp [C₀]; ring)
  let plane := fun y => p + P (y - p)
  let Qp (i : Fin d) := fun y => fluxRow Q i (plane y)
  have hQp (i : Fin d) : SmoothNear (ball q ε) (Qp i) ∧
      ScaledDerivBound J ε (ball q ε) ((J.factorial : ℝ) * B) (Qp i) :=
    affinePullback (hQ i).1 p P hP (fun y _ => frontier_subset_closure (hPlane y))
      he hB J (fun j hj x hx => (hQ i).2 j (by omega) x hx)
  have hQpg (i : Fin d) : ContDiff ℝ ∞ (Qp i) := by
    obtain ⟨U, hU, hs, hf⟩ := (hQ i).1
    have hmap : MapsTo plane univ U := fun y _ => hs (frontier_subset_closure (hPlane y))
    exact contDiffOn_univ.mp (hf.comp
      ((contDiff_const.add (P.contDiff.comp (contDiff_id.sub contDiff_const))).contDiffOn) hmap)
  let a (i : Fin d) := fun y => N (plane y) i - N p i
  have ha (i : Fin d) := planarNormalJets hN hA.le he he₁ her J hJ
    (fun i j hj => hNj i j (by omega)) p q hq P hP i
  let g₀ : Field d m := fun y => ∑ i, a i y • Qp i y
  have hg₀ : ContDiff ℝ ∞ g₀ := ContDiff.sum fun i _ => (ha i).1.smul (hQpg i)
  have hG₀ (i : Fin d) := productJets (globalNear (ha i).1 (ball q ε)) (hQp i).1
    he (by positivity : 0 ≤ 2 * (J.factorial : ℝ) * A * r)
    (by positivity : 0 ≤ (J.factorial : ℝ) * B) J (ha i).2 (hQp i).2
  have hg₀j : ScaledDerivBound J ε (ball q ε) (C₁ * r) g₀ := by
    have hb := (sumJets (fun i y => a i y • Qp i y) (fun i => (hG₀ i).1)
      he J (fun i => (hG₀ i).2)).2
    intro j hj y hy
    exact (hb j hj y hy).trans_eq (by simp [C₁]; ring)
  let g := fun y => -(w' y + g₀ y)
  have hgs : ContDiff ℝ ∞ g := (hw's.add hg₀).neg
  refine ⟨g, hgs, ?_, ?_⟩
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := (DioGraphGeometry.proof Ω p ρ K E h hp hρ hK.le hG (hh' 2 (by omega))).1
      ρ hρ le_rfl ⟨hy.1, ball_subset_ball (by linarith : 2 * r ≤ ρ)
        (mem_ball.2 (by linarith [dist_triangle y q p, mem_ball.1 hy.2, mem_ball.1 hq]))⟩
    let y := dioGraphPoint p n E h z
    have hplane : plane y = p + project n (y - p) := by
      change p + E (L (y - p)) = p + project n (y - p)
      rw [(hcoord z).1, (hcoord z).2]
    have hgp : g₀ y = f (plane y) := by
      have hzero := hQplane (hPlane y)
      change normalFlux (fun _ => n) Q (plane y) = 0 at hzero
      have hNn : N p = n := hNe hp
      simp only [g₀, a, Qp, sub_smul, Finset.sum_sub_distrib, hNn]
      change normalFlux N Q (plane y) - normalFlux (fun _ => n) Q (plane y) = _
      rw [hzero, sub_zero]
    change -(w' y + g₀ y) = _
    rw [hw'eq (ball_subset_closedBall hy.2), hweq hy]
    change -(f y - f (p + project n (y - p)) + g₀ y) = _
    rw [← hplane, hgp, sub_add_cancel]
    rw [show f y = normalFlux Ω.normal Q y by
      change normalFlux N Q y = _
      unfold normalFlux
      rw [hNe hy.1]]
  · intro j hj y hy
    change ε ^ j * ‖iteratedFDeriv ℝ j (-(w' + g₀)) y‖ ≤ _
    rw [iteratedFDeriv_neg_apply, norm_neg,
      iteratedFDeriv_add_apply (hw's.contDiffAt.of_le (by simp)) (hg₀.contDiffAt.of_le (by simp))]
    have hratio : r ≤ r ^ 2 / ε := (le_div_iff₀ he).2 (by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr her)])
    have hb₀ := hg₀j j hj y hy.2
    calc
      _ ≤ ε ^ j * (‖iteratedFDeriv ℝ j w' y‖ + ‖iteratedFDeriv ℝ j g₀ y‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le ..) (by positivity)
      _ = ε ^ j * ‖iteratedFDeriv ℝ j w' y‖ + ε ^ j * ‖iteratedFDeriv ℝ j g₀ y‖ := by ring
      _ ≤ C₀ * (r ^ 2 / ε) + C₁ * r := add_le_add (hw'j j hj y hy) hb₀
      _ ≤ _ := by dsimp [C]; nlinarith [mul_le_mul_of_nonneg_left hratio hC₁, div_nonneg (sq_nonneg r) he.le]

end BoundaryLayers.NeumannComparison
