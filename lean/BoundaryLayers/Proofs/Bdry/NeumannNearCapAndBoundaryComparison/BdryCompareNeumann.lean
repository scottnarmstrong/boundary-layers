/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Bdry.Comparison
public import BoundaryLayers.Statements.Lip.Bridge
public import BoundaryLayers.Proofs.Bdry.NeumannNearCapAndBoundaryComparison.CapAverage
import BoundaryLayers.Proofs.Bdry.NeumannNearCapAndBoundaryComparison.SurfaceBounds
import BoundaryLayers.Proofs.Bdry.NeumannNearCapAndBoundaryComparison.BdryNeumannInteriorComparison
import BoundaryLayers.Proofs.Bdry.NeumannNearCapAndBoundaryComparison.Columns
import BoundaryLayers.Proofs.Bdry.NeumannNearCapAndBoundaryComparison.ConormalJets
import BoundaryLayers.Proofs.Bdry.NeumannNearCapAndBoundaryComparison.ConormalTrace
import BoundaryLayers.Proofs.Bdry.NeumannNearCapAndBoundaryComparison.BoundaryGeometry
import BoundaryLayers.Proofs.Found.UnitBallWitnessAndSupportingCaps.Main

/-! The microscopic cap step of the Neumann boundary comparison.
SZ16 L2158–2219 and L2335–2342. -/

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

/-- An inverse-depth interior estimate first gives a normalized half-power
estimate on the cap. Apply the conormal estimate at its boundary center only
after squaring the cap average. SZ16 L2158–2161 and L2202–2213. -/
public theorem comparisonConormalCap (hcap : BdryConormalCap.Stmt)
    (Ω : Domain d) (A : Coeff d m) (ell : ℝ)
    (hd : 2 ≤ d) (hell : Elliptic ell A) (hA : SmoothCoefficients A) :
    ∃ C > 0, ∀ (ε : ℝ) (q : Point d) (u g : Field d m) (r B G : ℝ),
      0 < ε → ε ≤ 1 → q ∈ boundary Ω → 0 ≤ r → 0 ≤ B → 0 ≤ G →
      SmoothNear (closure Ω.interior) u → SmoothNear (closure Ω.interior) g →
      EqOn (ellipticOp (oscillating A ε) u) 0 (Ω.interior ∩ Metric.ball q ε) →
      HasBoundaryCondition .conormal (boundary Ω ∩ Metric.ball q ε) Ω.normal
        (oscillating A ε) u g →
      ScaledDerivBound (d + 6) ε (closure Ω.interior ∩ Metric.ball q ε) G g →
      (∀ x ∈ Ω.interior ∩ Metric.ball q ε,
        ‖gradVec u x‖ ≤ B + r ^ 2 / bdryDepth Ω x) →
      ‖gradVec u q‖ ≤ C * (B + r ^ 2 / ε + G) := by
  obtain ⟨P, hP, hp⟩ := hcap Ω A ell hd hell hA
  obtain ⟨D, hD, hdepth⟩ := comparisonCapDepth Ω hd
  let S := 2 * (1 + D ^ 2)
  refine ⟨P * S, by dsimp [S]; positivity, ?_⟩
  intro ε q u g r B G hε hε1 hq hr hB hG hu hg he hbc hj hgrad
  obtain ⟨hf, hpoint⟩ := hp ε q u g G hε hε1 hq hu hg he hbc hj
  obtain ⟨hfin, hi, ha⟩ := hdepth q hq ε hε hε1
  have hBdepth (x : Point d) (hx : x ∈ Ω.interior) : 0 < bdryDepth Ω x := by
    apply (isClosed_frontier.notMem_iff_infDist_pos ⟨q, hq⟩).1
    obtain ⟨l, hl, heq, _⟩ := Ω.definingFunction
    have hopen : IsOpen Ω.interior := heq ▸ isOpen_lt hl.continuous continuous_const
    intro h
    exact h.2 (hopen.interior_eq.symm ▸ hx)
  have hs := comparisonCapAverage Ω q ε r B D u hε hr hB hD.le hfin
    hf hi ha (fun x hx => ⟨hBdepth x hx.1, hgrad x hx⟩)
  have hq' : q ∈ closure Ω.interior ∩ Metric.ball q (ε / 2) :=
    ⟨frontier_subset_closure hq, Metric.mem_ball_self (half_pos hε)⟩
  have hb : 0 ≤ r ^ 2 / ε := by positivity
  calc
    _ ≤ _ := hpoint q hq'
    _ ≤ P * (2 * (B + D ^ 2 * (r ^ 2 / ε)) + G) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hs G) hP.le
    _ ≤ P * S * (B + r ^ 2 / ε + G) := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hP.le
      dsimp [S]
      nlinarith only [hb, hB, hG, mul_nonneg (sq_nonneg D) hB,
        mul_nonneg (sq_nonneg D) hG]

private theorem tangentNorm (n : Point d) (i j : Fin d) : ‖tangent n i j‖ ≤ 2 * ‖n‖ := by
  have hh (k : Fin d) : ‖n k‖ ≤ ‖n‖ := PiLp.norm_apply_le _ _
  unfold tangent
  refine (norm_sub_le _ _).trans ?_
  simpa [norm_smul, basis, two_mul] using add_le_add (hh i) (hh j)

private theorem tangentSub (a b : Point d) (i j : Fin d) :
    tangent a i j - tangent b i j = tangent (a - b) i j := by
  simp only [tangent, PiLp.sub_apply, sub_smul]
  abel

/-- Separate the derivative of the field difference from the displacement to
the tangent plane and the change in tangential direction. SZ16 L2177–2193
and L2335–2342. -/
public theorem comparisonTangentShift {u W : Field d m} {y yp n ν : Point d}
    (hν : ‖ν‖ = 1) (hu : DifferentiableAt ℝ u y) (hW : DifferentiableAt ℝ W y)
    (i j : Fin d) :
    ‖fderiv ℝ u y (tangent ν i j) - fderiv ℝ W yp (tangent n i j)‖ ≤
      2 * (‖gradVec (u - W) y‖ + ‖gradVec W y - gradVec W yp‖ +
        ‖gradVec W yp‖ * ‖ν - n‖) := by
  let t := tangent ν i j
  let s := tangent n i j
  have ht : ‖t‖ ≤ 2 := by simpa only [t, hν, mul_one] using tangentNorm ν i j
  have hts : ‖t - s‖ ≤ 2 * ‖ν - n‖ := by
    simpa only [t, s, tangentSub] using tangentNorm (ν - n) i j
  let v₁ := fderiv ℝ (u - W) y t
  let v₂ := (fderiv ℝ W y - fderiv ℝ W yp) t
  let v₃ := fderiv ℝ W yp (t - s)
  have hv : fderiv ℝ u y t - fderiv ℝ W yp s = v₁ + v₂ + v₃ := by
    dsimp only [v₁, v₂, v₃]
    rw [fderiv_sub hu hW, sub_apply, sub_apply, map_sub]
    abel
  have h₁ : ‖v₁‖ ≤ 2 * ‖gradVec (u - W) y‖ :=
    (comparisonStackNorm (fderiv ℝ (u - W) y) t).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  have h₂ : ‖v₂‖ ≤ 2 * ‖gradVec W y - gradVec W yp‖ := by
    have he : vec (fun (i, α) => (fderiv ℝ W y - fderiv ℝ W yp) (basis i) α) =
        gradVec W y - gradVec W yp := by
      ext ⟨i, α⟩
      simp only [sub_apply, gradVec, derivCoord, vec, PiLp.toLp_apply,
        PiLp.sub_apply]
    have hle := comparisonStackNorm (fderiv ℝ W y - fderiv ℝ W yp) t
    rw [he] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  have h₃ : ‖v₃‖ ≤ 2 * (‖gradVec W yp‖ * ‖ν - n‖) :=
    calc
      _ ≤ ‖t - s‖ * ‖gradVec W yp‖ := comparisonStackNorm (fderiv ℝ W yp) (t - s)
      _ ≤ (2 * ‖ν - n‖) * ‖gradVec W yp‖ := mul_le_mul_of_nonneg_right hts (norm_nonneg _)
      _ = _ := by ring
  change ‖fderiv ℝ u y t - fderiv ℝ W yp s‖ ≤ _
  rw [hv]
  calc
    _ ≤ ‖v₁ + v₂‖ + ‖v₃‖ := norm_add_le _ _
    _ ≤ (‖v₁‖ + ‖v₂‖) + ‖v₃‖ := add_le_add_left (norm_add_le _ _) _
    _ ≤ _ := by linarith

/-- Combine a small-cap estimate and a uniform gradient bound into the
saturated comparison weight. SZ16 L2142–2146 and L2202–2219. -/
public theorem comparisonSaturate {ε₀ C₀ M : ℝ} (hε₀ : 0 < ε₀) (hC₀ : 0 ≤ C₀) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ (ε r X : ℝ), 0 < ε → ε ≤ 1 → ε ≤ r →
      X ≤ M →
      (ε ≤ ε₀ → r ≤ Real.sqrt ε → X ≤ C₀ * (Real.sqrt ε * bdryLog ε + r ^ 2 / ε)) →
      X ≤ C * (Real.sqrt ε * bdryLog ε + min 1 (r ^ 2 / ε)) := by
  let b := Real.sqrt ε₀ * Real.log 2
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : 0 < b := mul_pos (Real.sqrt_pos.2 hε₀) hlog
  let C := 1 + C₀ + M + M / b
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun ε r X hε _ hεr hX hsmall => ?_⟩
  have hrad : 0 ≤ r := hε.le.trans hεr
  have hLe : Real.log 2 ≤ bdryLog ε := by
    apply Real.log_le_log (by norm_num)
    change 2 ≤ 2 + ε⁻¹
    linarith [inv_pos.mpr hε]
  have hlogε : 0 ≤ Real.sqrt ε * bdryLog ε :=
    mul_nonneg (Real.sqrt_nonneg _) (hlog.le.trans hLe)
  let a := r ^ 2 / ε
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hweight : 0 ≤ Real.sqrt ε * bdryLog ε + min 1 a :=
    add_nonneg hlogε (le_min zero_le_one ha)
  change X ≤ C * (Real.sqrt ε * bdryLog ε + min 1 a)
  by_cases hscale : ε ≤ ε₀
  · by_cases hsmallr : r ≤ Real.sqrt ε
    · have hamin : a ≤ 1 := by
        apply (div_le_one hε).2
        simpa only [Real.sq_sqrt hε.le] using (pow_le_pow_left₀ hrad hsmallr 2)
      rw [min_eq_right hamin]
      exact (hsmall hscale hsmallr).trans
        (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [div_nonneg hM hb.le])
          (add_nonneg hlogε ha))
    · have hamin : 1 ≤ a := by
        apply (one_le_div hε).2
        simpa only [Real.sq_sqrt hε.le] using
          (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_of_not_ge hsmallr) 2)
      rw [min_eq_left hamin]
      exact hX.trans (by
        calc
          _ ≤ C := by dsimp [C]; linarith [div_nonneg hM hb.le]
          _ = C * 1 := (mul_one C).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hlogε) hC.le)
  · have hw : b ≤ Real.sqrt ε * bdryLog ε + min 1 a := by
      refine le_trans ?_ (le_add_of_nonneg_right (le_min zero_le_one ha))
      exact mul_le_mul (Real.sqrt_le_sqrt (le_of_not_ge hscale)) hLe hlog.le (Real.sqrt_nonneg _)
    calc
      _ ≤ M := hX
      _ = (M / b) * b := (div_mul_cancel₀ M hb.ne').symm
      _ ≤ (M / b) * (Real.sqrt ε * bdryLog ε + min 1 a) :=
        mul_le_mul_of_nonneg_left hw (div_nonneg hM hb.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hweight

open NeumannComparison in
/-- Boundary Neumann comparison, after the cap half-power average and the
uniform scaled conormal estimate. SZ16 L2158–2219 and L2335–2342. -/
public theorem BdryCompareNeumann.of_inputs (hgraph : BdryGraphFlux.Stmt)
    (hdipole : LipSmoothDipole.Stmt) (hcap : BdryConormalCap.Stmt)
    (hrem : BdryNeumannRemainder.Stmt) : BdryCompareNeumann.Stmt := by
  intro d m Ω A ell M χ H Φ hd hell hA hχ hΦ hM
  obtain ⟨Ci, hCi, εi, hεi, hinter⟩ :=
    (BdryNeumannInteriorComparison.of_inputs hgraph hdipole) Ω A ell M χ H Φ hd hell hA hχ hΦ hM
  obtain ⟨Cr, hCr, hrem'⟩ := hrem Ω A ell χ H Φ hd hell hA hχ hΦ
  obtain ⟨Cc, hCc, hcell⟩ := cellGradJets hχ
  obtain ⟨Cf, hCf, hflux⟩ := flatFluxJets hA hΦ M hM (d + 7)
  obtain ⟨Ct, hCt, ρt, hρt, htrace⟩ := @comparisonConormalTrace d m Ω hd (d + 6)
    (by omega) Cf hCf.le
  obtain ⟨ρg, hρg, Cg, hCg, hgeo⟩ := boundaryGeometry Ω hd
  obtain ⟨Cp, hCp, hcap'⟩ := comparisonConormalCap hcap Ω A ell hd hell hA
  let ε₀ := min εi (min (ρt ^ 2) (ρg ^ 2))
  let Csmall := 2 * (Cp * (Ci + Ct) + 2 * Cg * (Cc + M))
  let Mbig := 2 * (Cr + Cc + (Cc + M))
  have hε₀ : 0 < ε₀ := lt_min hεi (lt_min (by positivity) (by positivity))
  have hCsmall : 0 ≤ Csmall := by dsimp [Csmall]; positivity
  have hMbig : 0 ≤ Mbig := by dsimp [Mbig]; positivity
  obtain ⟨C, hC, hsat⟩ := comparisonSaturate hε₀ hCsmall hMbig
  refine ⟨C, hC, ?_⟩
  intro ε U V p r hε hε1 her hp hU
  dsimp only
  intro hV y hy i j k β
  let n := Ω.normal p
  let D := halfSpace n (inner ℝ p n)
  let P := affineCell χ ε k β
  let v := V k β
  let Y := bdryRemainder χ U ε k β
  let W : Field d m := P + v
  let Z := Y - v
  let yp := p + project n (y - p)
  let Q := flatTotalDefect A H χ ε k β v
  have hpc : y ∈ closure Ω.interior := frontier_subset_closure hy.1
  obtain ⟨hn, hΩD, _⟩ := InwardHalfSpace.proof Ω hd p hp
  have hny : ‖Ω.normal y‖ = 1 := (InwardHalfSpace.proof Ω hd y hy.1).1
  have hclose : closure Ω.interior ⊆ closure D := closure_mono hΩD
  have hyD := hclose hpc
  have hypD : yp ∈ closure D := frontier_subset_closure (projectionMem hn)
  obtain ⟨hP, hPg, hPj⟩ := hcell ε hε k β
  obtain ⟨hv, hve, hvplane, hvj, _⟩ := hV k β
  have hPs : SmoothNear (closure D) P := globalNear hP _
  have hPj' : ScaledDerivBound 1 ε (closure D) Cc (gradVec P) :=
    fun j hj x _ => hPj j hj x (mem_univ _)
  have hvj' : ScaledDerivBound 1 ε (closure D) M (gradVec v) :=
    fun j hj x hx => hvj j (by omega) x hx
  have hv' : SmoothNear (closure Ω.interior) v := nearSubset hv hclose
  have hUdy := ((nearPoint (hU k β).1 hpc).differentiableAt (by simp))
  have hPdy := (hP.differentiable (by simp) y)
  have hvdy := ((nearPoint hv hyD).differentiableAt (by simp))
  have hWdy : DifferentiableAt ℝ W y := hPdy.add hvdy
  have hWbound : ‖gradVec W yp‖ ≤ Cc + M := (flatShift hn hε hCc.le hM hPs hv hPj' hvj' yp hypD yp hypD).1
  have hYbound : ‖gradVec Y y‖ ≤ Cr := (hrem' ε U hε hε1 hU k β y hpc).2.1
  have hUgrad : gradVec (U k β) y = gradVec Y y + gradVec P y := by
    have he := gradSub hUdy hPdy
    change gradVec Y y = _ at he
    rw [he, sub_add_cancel]
  have hUbound : ‖gradVec (U k β) y‖ ≤ Cr + Cc := by
    rw [hUgrad]
    exact (norm_add_le _ _).trans (add_le_add hYbound (by simpa using hPj 0 (by omega) y (mem_univ _)))
  have huT : ‖tangent (Ω.normal y) i j‖ ≤ 2 := by simpa [hny] using tangentNorm (Ω.normal y) i j
  have hn' : ‖n‖ = 1 := hn
  have hwT : ‖tangent n i j‖ ≤ 2 := by simpa only [hn', mul_one] using tangentNorm n i j
  let X := ‖fderiv ℝ (U k β) y (tangent (Ω.normal y) i j) -
    fderiv ℝ W yp (tangent n i j)‖
  have hbig : X ≤ Mbig := by
    calc
      _ ≤ ‖fderiv ℝ (U k β) y (tangent (Ω.normal y) i j)‖ + ‖fderiv ℝ W yp (tangent n i j)‖ :=
        norm_sub_le _ _
      _ ≤ 2 * (Cr + Cc) + 2 * (Cc + M) := add_le_add
        ((comparisonStackNorm (fderiv ℝ (U k β) y) _).trans
          (mul_le_mul huT hUbound (norm_nonneg _) (by norm_num)))
        ((comparisonStackNorm (fderiv ℝ W yp) _).trans
          (mul_le_mul hwT hWbound (norm_nonneg _) (by norm_num)))
      _ = _ := by dsimp [Mbig]; ring
  change X ≤ C * (Real.sqrt ε * bdryLog ε + min 1 (r ^ 2 / ε))
  apply hsat ε r X hε hε1 her hbig
  intro hsmall hrsmall
  have hεi' : ε ≤ εi := hsmall.trans (min_le_left _ _)
  have hrt : r ≤ ρt := hrsmall.trans (by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) hρt.le).1
    rw [Real.sq_sqrt hε.le]
    exact hsmall.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hrg : r ≤ ρg := hrsmall.trans (by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) hρg.le).1
    rw [Real.sq_sqrt hε.le]
    exact hsmall.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hr : 0 < r := hε.trans_le her
  have hr2 : r ^ 2 ≤ ε := (pow_le_pow_left₀ hr.le hrsmall 2).trans_eq (Real.sq_sqrt hε.le)
  have hlog : 0 ≤ bdryLog ε := Real.log_nonneg (by
    change 1 ≤ 2 + ε⁻¹
    linarith [inv_pos.mpr hε])
  let t := Real.sqrt ε * bdryLog ε
  have ht : 0 ≤ t := by dsimp [t]; positivity
  obtain ⟨hz, hzeq, hzbc, _⟩ := comparisonColumn hε hA hχ hU k β v hv' (hve.mono hΩD)
  have hQjet := hflux ε v (closure D) k β hε (nearGrad hv) hvj
  obtain ⟨g, hg, hgbc, hgj⟩ := htrace ε r p y Q hε hε1 her hr2 hrt hp hy.2 hQjet hvplane
  have hgb : HasBoundaryCondition .conormal (boundary Ω ∩ Metric.ball y ε) Ω.normal
      (oscillating A ε) Z g := by
    intro x hx
    rw [hgbc hx]
    exact hzbc x hx.1
  have hcapbound : ∀ x ∈ Ω.interior ∩ Metric.ball y ε,
      ‖gradVec Z x‖ ≤ Ci * t + (Real.sqrt Ci * r) ^ 2 / bdryDepth Ω x := by
    intro x hx
    have hi := hinter ε U V p r hε hε1 hεi' her hrsmall hp hU hV y hy x hx k β
    rw [mul_pow, Real.sq_sqrt hCi.le]
    dsimp [t]
    exact hi.trans_eq (by ring)
  have hcapb := hcap' ε y Z g (Real.sqrt Ci * r) (Ci * t) (Ct * (r ^ 2 / ε))
    hε hε1 hy.1 (by positivity) (by positivity) (by positivity) hz (globalNear hg _)
    (hzeq.mono inter_subset_left) hgb hgj hcapbound
  have hzbound : ‖gradVec Z y‖ ≤ Cp * (Ci + Ct) * (t + r ^ 2 / ε) := by
    refine hcapb.trans ?_
    rw [mul_pow, Real.sq_sqrt hCi.le, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hCp.le
    simp only [div_eq_mul_inv]
    nlinarith only [mul_nonneg hCt.le ht]
  have hZeq : U k β - W = Z := by
    change U k β - (P + v) = U k β - P - v
    abel
  obtain ⟨hnvar, hh⟩ := hgeo p hp y hy.1 r hr hrg hy.2
  have hshift := (flatShift hn hε hCc.le hM hPs hv hPj' hvj' y hyD yp hypD).2
  have hwshift : ‖gradVec W y - gradVec W yp‖ ≤ Cg * (Cc + M) * (r ^ 2 / ε) :=
    (hshift.trans (mul_le_mul_of_nonneg_left hh (by positivity))).trans_eq (by ring)
  have hrR : r ≤ r ^ 2 / ε := (le_div_iff₀ hε).2 (by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr her)])
  have hnorm : ‖gradVec W yp‖ * ‖Ω.normal y - n‖ ≤ Cg * (Cc + M) * (r ^ 2 / ε) := by
    calc
      _ ≤ (Cc + M) * (Cg * r) := mul_le_mul hWbound hnvar (norm_nonneg _) (by positivity)
      _ = Cg * (Cc + M) * r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hrR (by positivity)
  have hrr : 0 ≤ r ^ 2 / ε := by positivity
  calc
    X ≤ 2 * (‖gradVec Z y‖ + ‖gradVec W y - gradVec W yp‖ +
        ‖gradVec W yp‖ * ‖Ω.normal y - n‖) := by
          simpa only [hZeq] using comparisonTangentShift hny hUdy hWdy i j
    _ ≤ 2 * (Cp * (Ci + Ct) * (t + r ^ 2 / ε) + Cg * (Cc + M) * (r ^ 2 / ε) +
        Cg * (Cc + M) * (r ^ 2 / ε)) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hzbound hwshift) hnorm) (by norm_num)
    _ ≤ Csmall * (t + r ^ 2 / ε) := by
      dsimp only [Csmall]
      nlinarith only [mul_nonneg hCg.le (mul_nonneg (add_nonneg hCc.le hM) ht)]

end BoundaryLayers
