/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module
public import BoundaryLayers.Statements.Bdry.Comparison
public import BoundaryLayers.Statements.Bdry.Correctors
public import BoundaryLayers.Statements.Found.Estimates
public import BoundaryLayers.Statements.Lip.Boundary
import BoundaryLayers.Proofs.Bdry.DirichletComparisonOnTheBoundary.GraphTrace
import BoundaryLayers.Proofs.Bdry.DirichletComparisonOnTheBoundary.TraceJets
import BoundaryLayers.Proofs.Dio.TangentGraphQuadrature.GraphReplacement
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import BoundaryLayers.Proofs.Found.SurfaceGraphArea.Main
import BoundaryLayers.Proofs.Found.UnitBallWitnessAndSupportingCaps.Main
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.Rescaling.Rescaling
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Basic
public import BoundaryLayers.Defs.Bdry.Comparison
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import BoundaryLayers.Proofs.Bdry.DirichletComparisonOnTheBoundary.Analysis

/-! Dirichlet comparison on the curved boundary. AKMP L1054–1084, L1134–1139
and L1157–1324. Use the square-root split and the microscopic cap in PROOF §6.3. -/
open MeasureTheory Set Metric
open scoped ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers
open DirichletComparison
variable {d m : ℕ}
public theorem scaledPeriodic {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Point d → F} (hf : ContDiff ℝ ∞ f) {ε : ℝ} (hε : 0 < ε)
    (c : ℝ) (j : ℕ) (x : Point d) :
    ε ^ j * ‖iteratedFDeriv ℝ j (fun y => c • f (ε⁻¹ • y)) x‖ =
      |c| * ‖iteratedFDeriv ℝ j f (ε⁻¹ • x)‖ := by
  rw [iteratedFDeriv_const_smul_apply' ((fastSmooth hf ε).contDiffAt.of_le (by simp)),
    norm_smul, Real.norm_eq_abs, scaleJet f (inv_pos.mpr hε)]
  calc
    _ = (ε ^ j * ε⁻¹ ^ j) * (|c| * ‖iteratedFDeriv ℝ j f (ε⁻¹ • x)‖) := by ring
    _ = _ := by rw [← mul_pow, mul_inv_cancel₀ hε.ne', one_pow, one_mul]
public theorem fderivOfScaled {u : Field d m} {D : Set (Point d)}
    {ε B : ℝ} (hε : 0 < ε) (h : ScaledDerivBound 1 ε D (B * ε) u)
    {x : Point d} (hx : x ∈ D) : ‖fderiv ℝ u x‖ ≤ B := by
  have hh := h 1 le_rfl x hx
  rw [pow_one, norm_iteratedFDeriv_one] at hh
  exact le_of_mul_le_mul_left (hh.trans_eq (mul_comm B ε)) hε

public theorem affineCoord (k j : Fin d) (β γ : Fin m) (x : Point d) :
    |derivCoord j (affine k β) x γ| ≤ 1 := by
  let L : Point d →L[ℝ] Value m := (EuclideanSpace.proj (𝕜 := ℝ) k).smulRight (basis β)
  have hL : fderiv ℝ (affine k β) x = L := L.fderiv
  rw [derivCoord, hL]
  refine (PiLp.norm_apply_le (p := 2) (L (basis j)) γ).trans ?_
  simp only [L, ContinuousLinearMap.smulRight_apply, norm_smul]
  have hβ : ‖basis β‖ = 1 := by simp [basis]
  rw [hβ, mul_one]
  exact (PiLp.norm_apply_le (p := 2) (basis j) k).trans_eq (by simp [basis])
public theorem derivSumAt {u v : Field d m} {x : Point d}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (j : Fin d) (γ : Fin m) :
    derivCoord j (fun y => u y + v y) x γ = derivCoord j u x γ + derivCoord j v x γ := by
  rw [derivCoord, fderiv_fun_add hu hv, add_apply, PiLp.add_apply]
  rfl
public theorem affineProjection {n p : Point d} (hn : ‖n‖ = 1) (y : Point d) :
    p + project n (y - p) ∈ frontier (halfSpace n (inner ℝ p n)) := by
  rw [(halfSpaceSets hn _).2.2]
  change inner ℝ (p + project n (y - p)) n = inner ℝ p n
  have hnn : inner ℝ n n = 1 := by simp [hn]
  rw [project, inner_add_left, inner_sub_left, real_inner_smul_left, hnn, mul_one,
    real_inner_comm (y - p) n, sub_self, add_zero]
public theorem smallMismatchGradient (hlip : LipDirichletBoundary.Stmt)
    (hlocal : LocalSmoothEstimate.Stmt) (Ω : Domain d) (A : Coeff d m)
    {ell P K ρ B : ℝ} (hd : 2 ≤ d) (hE : Elliptic ell A) (hA : SmoothCoefficients A)
    (hP : 0 ≤ P) (hK : 0 ≤ K) (hρ : 0 < ρ) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ (ε r : ℝ) (p q : Point d) (f u : Field d m),
      0 < ε → ε ≤ 1 → ε ≤ r → r ^ 2 ≤ ε → 2 * r ≤ ρ →
      p ∈ boundary Ω → q ∈ boundary Ω ∩ ball p r →
      ∀ (E : Point (d - 1) →ₗᵢ[ℝ] Point d) (h : Point (d - 1) → ℝ),
      BoundaryGraph Ω.interior p (Ω.normal p) ρ E h →
      (∀ j ≤ 1 + d + 5 + 2, ∀ z ∈ ball 0 ρ, ‖iteratedFDeriv ℝ j h z‖ ≤ K) →
      let D := halfSpace (Ω.normal p) (inner ℝ p (Ω.normal p))
      SmoothNear (closure D) f → EqOn f 0 (frontier D) →
      ScaledDerivBound (1 + d + 5 + 1) ε (closure D) (B * ε) f →
      ClassicalDirichlet Ω (oscillating A ε) (-f) u →
      SmoothCoeffNear univ (oscillating A ε) →
      ScaledCoeffBound (1 + d + 5) ε univ P (oscillating A ε) →
      ε * ‖fderiv ℝ u q‖ ≤ C * (r ^ 2 + ε * Real.sqrt ε) := by
  let N := 1 + d + 5
  obtain ⟨L, hL, hLp⟩ := hlip Ω ell A hd hE hA
  obtain ⟨C, hC, hcap⟩ := microscopicGradient (m := m) hlocal Ω hd hE.1 hP
  obtain ⟨S, hS, hSurf⟩ := DomainSurfaceBall.proof Ω hd
  let Bt := B * (1 + K + (ρ ^ 2)⁻¹)
  have hBt : 0 ≤ Bt := by dsimp [Bt]; positivity
  let Bval := L * (8 * Bt * L + 8 * Bt * S * 2 ^ (d - 1))
  have hBval : 0 ≤ Bval := by dsimp [Bval]; positivity
  let Bjet := ((N + 1).factorial : ℝ) * B * (1 + (4 * K) * 2 ^ (N + 1)) ^ (N + 1)
  have hBjet : 0 ≤ Bjet := by dsimp [Bjet]; positivity
  refine ⟨1 + C * (Bval + Bjet), by positivity, ?_⟩
  intro ε r p q f u hε hε₁ her hr hrad hp hq E h hG hh D hf hfz hfb hcol hAs hAb
  have h₂ := hh 2 (by omega)
  have hLp' := (hLp ε (-f) u hε hcol).2.2
  have hvalue := capValue hd hL.le hS.le hBt
    (fun x t ht => hSurf _ _ (referenceClass Ω) x t ht) hε hq.1 hq.2 her
    (fun t ht => by
      rw [Pi.neg_apply, norm_neg]
      exact mismatchValue hd hp hρ hK hB hG h₂ hε hε₁ hf hfz
        (fun i hi => hfb i (by omega)) t ht)
    (fun x hx => ⟨(hLp' x hx).1, (hLp' x hx).2.1, (hLp' x hx).2.2.1,
      (hLp' x hx).2.2.2.1⟩)
  have hbu (x) (hx : x ∈ Ω.interior ∩ ball q ε) :
      ‖u x‖ ≤ Bval * (r ^ 2 + ε * Real.sqrt ε) :=
    (hvalue x hx).trans (by
      dsimp [Bval]
      have h₁ : 0 ≤ 8 * Bt * L := by positivity
      have h₂ : 0 ≤ 8 * Bt * S * 2 ^ (d - 1) := by positivity
      nlinarith only [mul_nonneg hL.le (mul_nonneg h₁ (show 0 ≤ ε * Real.sqrt ε by positivity)),
        mul_nonneg hL.le (mul_nonneg h₂ (sq_nonneg r))])
  obtain ⟨g, hg, hgs, hgb⟩ := patchTrace N hd hp hq.2 hρ hK hB hε hε₁ her hr hrad
    hG hh hf hfz hfb
  have hgradEst := hcap q ε (oscillating A ε) (-g) u (Bval * (r ^ 2 + ε * Real.sqrt ε))
    (Bjet * r ^ 2) hq.1 hε hε₁ (by positivity) (by positivity)
    ⟨hE.1, fun t => hE.2 (ε⁻¹ • t)⟩ (fun i j α γ => nearMono (hAs i j α γ) (subset_univ _))
    (fun i j α γ l hl t _ => hAb i j α γ l hl t trivial) hcol.1
    (by obtain ⟨T, hT, hs, hg'⟩ := hgs; exact ⟨T, hT, hs, hg'.neg⟩)
    (fun l hl t ht => by
      rw [iteratedFDeriv_neg_apply, norm_neg]
      exact hgb l hl t ht)
    hcol.2.1 (fun t ht => by rw [hcol.2.2 ht.1, Pi.neg_apply, Pi.neg_apply, hg ht]) hbu
  refine hgradEst.trans ?_
  nlinarith only [mul_nonneg hC.le (mul_nonneg hBjet (show 0 ≤ ε * Real.sqrt ε by positivity)),
    sq_nonneg r, show 0 ≤ ε * Real.sqrt ε by positivity]
public theorem gradientDifference {u f : Field d m} {n y yp : Point d} {a ε B T : ℝ}
    (hn : ‖n‖ = 1) (hε : 0 < ε) (k j : Fin d) (β γ : Fin m)
    (hy : y ∈ closure (halfSpace n a)) (hyp : yp ∈ closure (halfSpace n a))
    (hf : SmoothNear (closure (halfSpace n a)) f)
    (hfb : ScaledDerivBound 2 ε (closure (halfSpace n a)) (B * ε) f)
    (hu : DifferentiableAt ℝ u y) (hdu : ‖fderiv ℝ u y‖ ≤ T) :
    let W : Field d m := fun t => affine k β t + f t
    |derivCoord j (fun t => W t + u t) y γ - derivCoord j W yp γ| ≤
      T + (B / ε) * ‖y - yp‖ := by
  let D := halfSpace n a
  let W : Field d m := fun t => affine k β t + f t
  change |derivCoord j (fun t => W t + u t) y γ - derivCoord j W yp γ| ≤ _
  have hDf : SmoothNear (closure D) (fderiv ℝ f) := by
    obtain ⟨S, hS, hs, hf⟩ := hf
    exact ⟨S, hS, hs, hf.fderiv_of_isOpen hS (by simp)⟩
  have hsec (t) (ht : t ∈ closure D) : ‖fderiv ℝ (fderiv ℝ f) t‖ ≤ B / ε := by
    have h := hfb 2 le_rfl t ht
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, pow_two, mul_assoc] at h
    have hh := le_of_mul_le_mul_left (h.trans_eq (mul_comm B ε)) hε
    exact (le_div_iff₀ hε).mpr (by simpa [mul_comm] using hh)
  have hshift := segBound (closedHalfConvex hn) hDf hsec hyp hy
  have hflat (t) (ht : t ∈ closure D) :
      fderiv ℝ W t = (EuclideanSpace.proj (𝕜 := ℝ) k).smulRight (basis β) + fderiv ℝ f t := by
    change fderiv ℝ (fun x => affine k β x + f x) t = _
    rw [fderiv_fun_add ((affineSmooth k β).differentiable (by simp) t)
      ((nearAt hf ht).differentiableAt (by simp))]
    congr 1
    exact ((EuclideanSpace.proj (𝕜 := ℝ) k).smulRight (basis β)).fderiv
  have hdiffW : DifferentiableAt ℝ W y :=
    ((affineSmooth k β).differentiable (by simp) y).add ((nearAt hf hy).differentiableAt (by simp))
  refine (fderivCoordSubBound _ _ _ _ _ _).trans ?_
  rw [fderiv_fun_add hdiffW hu]
  have he : fderiv ℝ W y + fderiv ℝ u y - fderiv ℝ W yp =
      fderiv ℝ u y + (fderiv ℝ f y - fderiv ℝ f yp) := by
    rw [hflat y hy, hflat yp hyp]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add hdu hshift)

/-- Combine the microscopic gradient and geometric displacement estimates. -/
public theorem pointFactorBound {Ω : Domain d} {Aε : Coeff d m} {U W : Corrector d m}
    {p y : Point d} {β : Fin m} {ε r ρ P B K Ln Bgrad Bbase : ℝ}
    (hε : 0 < ε) (her : ε ≤ r) (hρ : 0 < ρ) (hP : 0 ≤ P) (hB : 0 ≤ B)
    (hK : 0 ≤ K) (hLn : 0 ≤ Ln) (hBgrad : 0 ≤ Bgrad) (hBbase : 0 ≤ Bbase) (hPbase : P ≤ Bbase)
    (hp : p ∈ boundary Ω) (hy : y ∈ boundary Ω ∩ ball p r)
    (hn : ‖Ω.normal p‖ = 1)
    (E : Point (d - 1) →ₗᵢ[ℝ] Point d) (h : Point (d - 1) → ℝ)
    (hG : BoundaryGraph Ω.interior p (Ω.normal p) ρ E h)
    (h₂ : ∀ z ∈ ball 0 ρ, ‖iteratedFDeriv ℝ 2 h z‖ ≤ K)
    (hAs : ∀ i j α γ, ContDiff ℝ ∞ (fun x => Aε x i j α γ))
    (hAb : ScaledCoeffBound 1 ε univ P Aε)
    (hAnorm : ∀ x i j α γ, |Aε x i j α γ| ≤ P)
    (hNlip : ∀ x ∈ boundary Ω, ∀ z ∈ boundary Ω, ‖Ω.normal x - Ω.normal z‖ ≤ Ln * dist x z)
    (hnormal : ∀ i, |Ω.normal y i| ≤ Bbase) (hnormal' : ∀ i, |Ω.normal p i| ≤ Bbase)
    (hUb : ∀ k j γ, |derivCoord j (U k β) y γ| ≤ Bbase)
    (hWb : ∀ k j γ, |derivCoord j (W k β) (p + project (Ω.normal p) (y - p)) γ| ≤ Bbase)
    (hgradsmall : r ^ 2 ≤ ε → 2 * r ≤ ρ → ∀ k j γ,
      |derivCoord j (U k β) y γ - derivCoord j (W k β) (p + project (Ω.normal p) (y - p)) γ| ≤
        Bgrad * (Real.sqrt ε + r ^ 2 / ε) + (B / ε) * ‖y - (p + project (Ω.normal p) (y - p))‖) :
    let Dsmall := Bgrad + K * (P + B) + Ln
    let Dall := 1 + Dsmall + 2 * Bbase * (1 + 2 / ρ)
    let F := Real.sqrt (m : ℝ) * ((d : ℝ) ^ 3 * m * (4 * Bbase ^ 3 * Dall))
    ‖bdryNormalFactor Aε U (Ω.normal y) β y -
      bdryNormalFactor Aε W (Ω.normal p) β (p + project (Ω.normal p) (y - p))‖ ≤
      (1 + F) * (Real.sqrt ε + min 1 (r ^ 2 / ε)) := by
  intro Dsmall Dall F
  have hDsmall : 0 ≤ Dsmall := by dsimp [Dsmall]; positivity
  have hDall : 0 ≤ Dall := by dsimp [Dall]; positivity
  let n := Ω.normal p
  let yp := p + project n (y - p)
  let w := Real.sqrt ε + min 1 (r ^ 2 / ε)
  have hw : 0 ≤ w := add_nonneg (Real.sqrt_nonneg _) (le_min zero_le_one (by positivity))
  have hrpos : 0 < r := hε.trans_le her
  have hlarge (hlarge : 2 * Bbase ≤ Dall * w) :
      ‖bdryNormalFactor Aε U (Ω.normal y) β y - bdryNormalFactor Aε W n β yp‖ ≤ F * w := by
    have he {u v : ℝ} (hu : |u| ≤ Bbase) (hv : |v| ≤ Bbase) : |u - v| ≤ Dall * w :=
      (by simpa [sub_eq_add_neg, abs_neg] using (abs_add_le u (-v)) : |u - v| ≤ |u| + |v|).trans ((add_le_add hu hv).trans (by linarith only [hlarge]))
    have h := factorDiff hBbase (mul_nonneg hDall hw) hnormal hnormal'
      (fun k => he (hnormal k) (hnormal' k))
      (fun i j α γ => (hAnorm y i j α γ).trans hPbase)
      (fun i j α γ => (hAnorm yp i j α γ).trans hPbase)
      (fun i j α γ => he ((hAnorm y i j α γ).trans hPbase) ((hAnorm yp i j α γ).trans hPbase))
      hUb hWb (fun k j γ => he (hUb k j γ) (hWb k j γ))
    exact h.trans_eq (by dsimp [F]; ring)
  suffices h : ‖bdryNormalFactor Aε U (Ω.normal y) β y -
      bdryNormalFactor Aε W n β yp‖ ≤ F * w from
    h.trans (mul_le_mul_of_nonneg_right (by linarith only []) hw)
  by_cases hr : r ^ 2 ≤ ε
  · by_cases hsmall : 2 * Real.sqrt ε ≤ ρ
    · have hmin : min 1 (r ^ 2 / ε) = r ^ 2 / ε := min_eq_right ((div_le_iff₀ hε).mpr (by simpa))
      have hrr : r ≤ Real.sqrt ε := (sq_le_sq₀ hrpos.le (Real.sqrt_nonneg _)).mp
        (by rw [Real.sq_sqrt hε.le]; exact hr)
      have hrad : 2 * r ≤ ρ := (mul_le_mul_of_nonneg_left hrr (by norm_num)).trans hsmall
      have hwr : r ≤ w := by
        have hh : r ≤ r ^ 2 / ε := (le_div_iff₀ hε).mpr (by
          nlinarith only [mul_le_mul_of_nonneg_right her hrpos.le])
        dsimp [w]
        rw [hmin]
        linarith only [Real.sqrt_nonneg ε, hh]
      obtain ⟨z, hzρ, hzy⟩ :=
        (DioGraphGeometry.proof Ω p ρ K E h hp hρ hK hG h₂).1 r
          (hε.trans_le her) (by linarith only [hrpos, hrad]) hy
      have hzρ' : z ∈ ball 0 ρ := ball_subset_ball (by linarith only [hrpos, hrad]) hzρ
      have hyp' : yp = p + E z := by
        dsimp [yp, n]
        rw [← hzy]
        exact ((graphCoordinates (p := p) (h := h) hn hG.2.1).2 z).2
      have hmove : ‖y - yp‖ ≤ K * r ^ 2 := by
        rw [hyp', ← hzy]
        have hsub' : dioGraphPoint p n E h z - (p + E z) = -(h z • n) := by
          unfold dioGraphPoint; abel
        rw [hsub', norm_neg, norm_smul, hn, mul_one, Real.norm_eq_abs]
        exact ((graphHeight hp hρ hK hG h₂ z hzρ').1).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
            (by simpa using (mem_ball.mp hzρ).le) 2) hK)
      have hnormdiff i : |Ω.normal y i - n i| ≤ Dall * w := by
        have h := (PiLp.norm_apply_le (p := 2) (Ω.normal y - n) i).trans (hNlip y hy.1 p hp)
        refine h.trans ?_
        have hdist := mem_ball.mp hy.2
        calc
          _ ≤ Ln * r := mul_le_mul_of_nonneg_left hdist.le hLn
          _ ≤ Ln * w := mul_le_mul_of_nonneg_left hwr hLn
          _ ≤ _ := by apply mul_le_mul_of_nonneg_right _ hw; dsimp [Dall, Dsmall]; nlinarith only [hBgrad, mul_nonneg hK (add_nonneg hP hB), mul_nonneg hBbase (show 0 ≤ 1 + 2 / ρ by positivity)]
      have hcoef i j α γ : |Aε y i j α γ - Aε yp i j α γ| ≤ Dall * w := by
        have hder (t : Point d) (ht : t ∈ (univ : Set (Point d))) :
            ‖fderiv ℝ (fun x => Aε x i j α γ) t‖ ≤ P / ε := by
          have h := hAb i j α γ 1 le_rfl t ht
          rw [pow_one, norm_iteratedFDeriv_one] at h
          exact (le_div_iff₀ hε).mpr (by simpa [mul_comm] using h)
        have h := segBound (convex_univ (𝕜 := ℝ) (E := Point d))
          (nearGlobal (hAs i j α γ) univ) hder (Set.mem_univ yp) (Set.mem_univ y)
        calc
          _ ≤ (P / ε) * ‖y - yp‖ := h
          _ ≤ (P / ε) * (K * r ^ 2) := mul_le_mul_of_nonneg_left hmove (div_nonneg hP hε.le)
          _ = K * P * (r ^ 2 / ε) := by ring
          _ ≤ K * P * w := by exact mul_le_mul_of_nonneg_left (by dsimp [w]; rw [hmin]; linarith only [Real.sqrt_nonneg ε]) (mul_nonneg hK hP)
          _ ≤ _ := by apply mul_le_mul_of_nonneg_right _ hw; dsimp [Dall, Dsmall]; nlinarith only [hBgrad, hLn, mul_nonneg hK hB,
            mul_nonneg hBbase (show 0 ≤ 1 + 2 / ρ by positivity)]
      have hgradient k j γ : |derivCoord j (U k β) y γ - derivCoord j (W k β) yp γ| ≤ Dall * w := by
        have hdiff := hgradsmall hr hrad k j γ
        change _ ≤ Bgrad * (Real.sqrt ε + r ^ 2 / ε) + (B / ε) * ‖y - yp‖ at hdiff
        have hw' : w = Real.sqrt ε + r ^ 2 / ε := by dsimp [w]; rw [hmin]
        rw [← hw'] at hdiff
        calc
          _ ≤ Bgrad * w + (B / ε) * ‖y - yp‖ := hdiff
          _ ≤ Bgrad * w + (B / ε) * (K * r ^ 2) := add_le_add (le_refl (Bgrad * w)) (mul_le_mul_of_nonneg_left hmove (div_nonneg hB hε.le))
          _ = Bgrad * w + K * B * (r ^ 2 / ε) := by ring
          _ ≤ Bgrad * w + K * B * w := by
            have hrw : r ^ 2 / ε ≤ w := by dsimp [w]; rw [hmin]; linarith only [Real.sqrt_nonneg ε]
            exact add_le_add (le_refl (Bgrad * w)) (mul_le_mul_of_nonneg_left hrw (mul_nonneg hK hB))
          _ ≤ _ := by
            rw [← add_mul]
            apply mul_le_mul_of_nonneg_right _ hw
            dsimp [Dall, Dsmall]
            nlinarith only [hLn, mul_nonneg hK hP, mul_nonneg hBbase (show 0 ≤ 1 + 2 / ρ by positivity)]
      exact (factorDiff hBbase (mul_nonneg hDall hw) hnormal hnormal' hnormdiff
        (fun i j α γ => (hAnorm _ i j α γ).trans hPbase)
        (fun i j α γ => (hAnorm _ i j α γ).trans hPbase) hcoef hUb hWb
        hgradient).trans_eq (by dsimp [F]; ring)
    · apply hlarge
      have hbig : 1 ≤ (2 / ρ) * w := by
        have hh : ρ ≤ 2 * Real.sqrt ε := (lt_of_not_ge hsmall).le
        have hww : Real.sqrt ε ≤ w := le_add_of_nonneg_right (le_min zero_le_one (by positivity))
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ hρ).mpr
        simpa using hh.trans (mul_le_mul_of_nonneg_left hww (by norm_num))
      have hconstant : 2 * Bbase * (2 / ρ) ≤ Dall := by
        dsimp [Dall]
        nlinarith only [hDsmall, hBbase]
      calc
        _ ≤ 2 * Bbase * ((2 / ρ) * w) := le_mul_of_one_le_right (by positivity) hbig
        _ = (2 * Bbase * (2 / ρ)) * w := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hconstant hw
  · apply hlarge
    have hw₁ : 1 ≤ w := by
      dsimp [w]
      rw [min_eq_left ((le_div_iff₀ hε).mpr (by simpa using (le_of_not_ge hr)))]
      linarith only [Real.sqrt_nonneg ε]
    have hconstant : 2 * Bbase ≤ Dall := by
      dsimp [Dall]
      nlinarith only [hDsmall, mul_nonneg hBbase (show 0 ≤ 2 / ρ by positivity)]
    exact hconstant.trans (le_mul_of_one_le_right hDall hw₁)

end BoundaryLayers
