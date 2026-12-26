/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Rate.BoundaryAverage
public import BoundaryLayers.Statements.Rate.PatchTests
public import BoundaryLayers.Statements.Rate.Problems
public import BoundaryLayers.Statements.Lift.Physical
public import BoundaryLayers.Statements.Lift.Solve
public import BoundaryLayers.Statements.Bdry.Comparison
import BoundaryLayers.Proofs.Rate.AverageNeumann.NeumannAverageAux
import BoundaryLayers.Proofs.Rate.AverageNeumann.RateAverageZeroOrder
import BoundaryLayers.Proofs.Cell.CellColumns.Main
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.CylinderFlux.Main
import BoundaryLayers.Proofs.Lift.Reconstruction.Reconstruction
import BoundaryLayers.Proofs.Rate.PatchAveraging.RateMeanIdentification
import BoundaryLayers.Proofs.Rate.PatchAveraging.RatePatchSum
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import BoundaryLayers.Proofs.Dio.CertificateAndArithmeticTail.NormalArithmetic
import BoundaryLayers.Proofs.Dio.TangentGraphQuadrature.GraphReplacement
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Topology.Instances.Matrix

/-! The first-order Neumann boundary average. SZ16 L2222–2285,
L2302–2407 and L3200–3354. -/

open MeasureTheory Set Filter
open scoped ContDiff BigOperators Topology ENNReal

noncomputable section

namespace BoundaryLayers

open RateNeumannAverage NeumannAverageAux

variable {d m : ℕ}

public theorem RateAverageNeumann.of_inputs (finite : RateCoefficientFinite.Stmt)
    (tests : RatePatchTests.Stmt) (leaf : LiftLeafCalculus.Stmt) (slab : LiftGradSlab.Stmt)
    (energy : LiftHomogeneousEnergy.Stmt) (depth : LiftNeumannGradient.Stmt)
    (compare : BdryCompareNeumann.Stmt) (flat : BdryFlatNeumannFactor.Stmt) :
    RateAverageNeumann.Stmt := by
  classical
  intro d m Ω A H ell δ σ A₁ W B J χ χstar Φ hd hm hEll hA hc hΦ hσ hδ hδ' hLoss hA₁ hW hB hJ
  have hLoss' : (3 / 2 : ℝ) * δ ≤ σ := by linarith
  obtain ⟨α, hα, hα', hαexp, N, hN⟩ := orders d hδ hδ' hLoss'
  let k := 2 * N + d + 2
  let K := max k (d + 7)
  have hK : k ≤ K := le_max_left _ _
  have hK₁ : 1 ≤ K := by dsimp [k] at hK; omega
  obtain ⟨M₀, hM₀, layers⟩ := layersBound hd hEll hA hc hΦ finite energy slab depth K
  obtain ⟨Bc, hBc, cell⟩ := finiteJets (K + 1) (fun a : Fin d × Fin m => χstar a.1 a.2)
    (fun a => ⟨(hc.2.1 a.1 a.2).1, (hc.2.1 a.1 a.2).2.1⟩)
  let Bcol := 2 + 2 * Bc + 2 * M₀
  have hBcol : 0 < Bcol := by dsimp [Bcol]; positivity
  have hadj := CellAdjointCoefficients.proof d m ell A
  let Mphys := (1 + ‖stack (d := d) (m := m)‖) * (d : ℝ) ^ 2 * M₀
  obtain ⟨Ccmp, hCcmp, cmp⟩ := compare Ω (adjoint A) ell Mphys χstar
    (fun i j => (H j i).transpose) Φ hd (hadj.1 hEll) (hadj.2.1 hA) hc.2.1 hΦ (by positivity)
  obtain ⟨ellH, hellH, hEllH, hdet⟩ := hc.2.2.2.2.2.2.2.2
  obtain ⟨Cf, hCf, pref⟩ := prefactorBound H hdet
  obtain ⟨r, Jg, hr, hr₁, hJg, chart⟩ := DomainClassCharts.proof Ω hd
  let L := ∑ j ∈ Finset.range (max 2 N + 1), Jg j
  have hL : 0 ≤ L := Finset.sum_nonneg fun j _ => hJg j
  have hJL (j : ℕ) (hj : j ≤ max 2 N) : Jg j ≤ L :=
    Finset.single_le_sum (fun i _ => hJg i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have charts : ∀ p ∈ boundary Ω, ∃ E h, BoundaryGraph Ω.interior p (Ω.normal p) r E h ∧
      (∀ j ≤ max 2 N, ∀ z ∈ Metric.ball 0 r, ‖iteratedFDeriv ℝ j h z‖ ≤ L) := by
    intro p hp
    have href : InDomainClass Ω Ω.interior Ω.normal :=
      Or.inl ⟨1, le_rfl, 0, by simp [dilatedDomain], fun x _ => by simp⟩
    obtain ⟨E, h, hg, hj⟩ := chart _ _ href p hp
    exact ⟨E, h, hg, fun j hj' z hz => (hj j z hz).trans (hJL j hj')⟩
  obtain ⟨Cn, hCn, normalLip⟩ := normalModulus Ω r L hr hL (fun p hp => by
    obtain ⟨E, h, hg, hj⟩ := charts p hp
    exact ⟨E, h, hg, fun j hj' => hj j (hj'.trans (le_max_left _ _))⟩)
  obtain ⟨rT, Ct, hrT, hrT₁, hCt, test⟩ := tests Ω H ellH N B hd hEllH
  obtain ⟨ρ, hρ, small⟩ := smallScale (A := A₁) (by linarith : δ < 1)
    (lt_min hrT (by positivity : 0 < r / 3))
  obtain ⟨Cp, hCp, pull⟩ := pullWeight Ω N L J hL hJ
  obtain ⟨Ce, hCe, patch⟩ := patchEstimate Ω hd N L α hL hα hα'
  obtain ⟨Cs, hCs, summation⟩ :=
    RatePatchSum.proof d δ α σ A₁ W N hd hδ hδ' hα hα' hσ hA₁ hW hLoss' hαexp hN
  let q := (Fintype.card (NeumannIndex d m) : ℝ)
  let Ck := q * (2 ^ K * Bcol)
  have hCk : 0 ≤ Ck := by positivity
  have hq : 0 ≤ q := by positivity
  let Cslow := 1 + L + 2 / r
  let Cg := 1 + Ck + q * Bcol * Cslow + q * (9 * Ccmp + Bcol * (2 + 9 * L / 2)) +
    (d : ℝ) * (1 + Cn * ((m : ℝ) * Cf * Ck))
  have hCslow : 0 ≤ Cslow := by dsimp [Cslow]; positivity
  have hCg : 0 < Cg := by dsimp [Cg]; positivity
  let C := (Fintype.card (Fin d × Fin m) : ℝ) * Ce * Cp * Cg * Cs * Real.sqrt Ct
  refine ⟨k, α, ρ, C, hα, hα', hρ.1, hρ.2, ?_, ?_⟩
  · have hCp' := zero_lt_one.trans_le hCp
    have hcard : 0 < Fintype.card (Fin d × Fin m) := by rw [Fintype.card_prod]; simp; omega
    dsimp [C]
    positivity
  intro ε D g gbar F φ U P ψ hε hg hD hdata hholder hU ht
  have hD₀ := hD.1
  have hε₁ : ε ∈ Ioc 0 1 := ⟨hε.1, hε.2.trans hρ.2⟩
  have hh : 0 < ε ^ (1 - δ) := Real.rpow_pos_of_pos hε.1 _
  have hea (x : Point d) : ε ≤ P.scale x := by
    refine le_trans ?_ (P.lower x)
    simpa using Real.rpow_le_rpow_of_exponent_ge hε.1 hε₁.2 (show 1 - δ ≤ 1 by linarith)
  have hsmall (s) (hs : s ∈ P.centers) : P.scale s ≤ min rT (r / 3) :=
    (P.upper s (P.center_mem s hs)).trans (small ε hε)
  obtain ⟨hF, hFc, hFs, hφ, hpart, hψ, hB', hmoment⟩ := ht
  obtain ⟨M, _, hMt, hMsum⟩ := test univ _ A₁ P hh
    (fun s hs => (hsmall s hs).trans (min_le_left _ _)) hB' .conormal F φ hF hFc hFs hφ
  have hcon : ∀ x ∈ boundary Ω, conormal (adjoint (fun _ => H)) (Ω.normal x) φ x = 0 :=
    fun x hx => hφ.2.2.1 x hx
  have hmean := (RateMeanIdentification.proof Ω A H χstar φ hφ.1).2 g gbar hc.2.1 hdata hcon
  have hv : SmoothNear (closure Ω.interior) (gradVec φ) := by
    obtain ⟨S, hS, hsub, hs⟩ := hφ.1
    exact ⟨S, hS, hsub, stack.contDiff.comp_contDiffOn (hs.fderiv_of_isOpen hS (by simp))⟩
  obtain ⟨v, hv', hvEq⟩ := extendSmooth Ω.bounded.isCompact_closure hv
  let I (b : Fin d × Fin m) (x : Point d) :=
    ∑ c : NeumannIndex d m, g (x, ε⁻¹ • x) c *
      (fderiv ℝ (U b.1 b.2) x (tangent (Ω.normal x) c.1 c.2.1)) c.2.2
  let V (b : Fin d × Fin m) (x : Point d) := rateEffectiveN Ω gbar b.1 x b.2
  let f (b : Fin d × Fin m) (x : Point d) := v x b * I b x
  let l (b : Fin d × Fin m) (x : Point d) := v x b * V b x
  have hg₀ (x) (hx : x ∈ boundary Ω) (θ) : ‖g (x, θ)‖ ≤ D := by
    simpa only [norm_iteratedFDeriv_zero] using (hD.2 x hx θ).2 0 (Nat.zero_le _)
  have hcol (p : Point d) (Vp : CylinderCorrector d m) (hVp : NeumannLayers A H χstar (Ω.normal p) Vp)
      (b : Fin d × Fin m) (i j : Fin d) :=
    columnJets hc.2.1 hVp hBc hM₀.le (fun k β j hj θ => cell (k, β) j hj θ)
      (fun k β => (layers _ _ hVp k β).1) b.1 b.2 i j
  have hfiber (p : Point d) (Vp : CylinderCorrector d m) (hVp : NeumannLayers A H χstar (Ω.normal p) Vp)
      (x : Point d) (hx : x ∈ boundary Ω) (b : Fin d × Fin m) :=
    fiberJets Ω hK hBcol hg hD b x hx (hcol p Vp hVp b)
  have hB₁ : 0 ≤ q * Bcol * Cslow := by positivity
  have hB₂ : 0 ≤ q * (9 * Ccmp + Bcol * (2 + 9 * L / 2)) := by positivity
  have hB₃ : 0 ≤ (d : ℝ) * (1 + Cn * ((m : ℝ) * Cf * Ck)) := by positivity
  have hCs₁ : Ck ≤ Cg := by dsimp only [Cg]; linarith only [hB₁, hB₂, hB₃]
  have hCs₂ : q * Bcol * Cslow ≤ Cg := by dsimp only [Cg]; linarith only [hCk, hB₂, hB₃]
  have hCs₃ : q * (9 * Ccmp + Bcol * (2 + 9 * L / 2)) ≤ Cg := by
    dsimp only [Cg]; linarith only [hCk, hB₁, hB₃]
  have hCs₄ : (d : ℝ) * (1 + Cn * ((m : ℝ) * Cf * Ck)) ≤ Cg := by
    dsimp only [Cg]; linarith only [hCk, hB₁, hB₂]
  have hpatch : ∀ s ∈ P.centers, ∀ b,
      Integrable (ψ s * f b) (surface Ω) ∧ Integrable (ψ s * l b) (surface Ω) ∧
      |(∫ x, ψ s x * f b x ∂surface Ω) - ∫ x, ψ s x * l b x ∂surface Ω| ≤
        (Ce * Cp * Cg * D) * (P.scale s ^ (d - 1) * M s *
          ratePatchBudget ε (P.scale s) δ α N) := by
    intro s hs b
    let a := P.scale s
    let p := P.tangentPoint s
    let n := Ω.normal p
    let π : Vec (Fin d × Fin m) →L[ℝ] ℝ := EuclideanSpace.proj b
    have ha : 0 < a := hε.1.trans_le (hea s)
    have ha₁ : a ≤ 1 := ((hsmall s hs).trans (min_le_left _ _)).trans hrT₁
    have har : 3 * a ≤ r := by have := (hsmall s hs).trans (min_le_right _ _); linarith
    obtain ⟨⟨hp, _⟩, hsp, hcert⟩ := P.witness s hs
    obtain ⟨E, h, hgraph, hLjet⟩ := charts p hp
    have hcert' : ε ^ (1 - δ) ≤ 2 * a * dioKappa n := by
      simpa [p, a, n, boundaryKappa, hp] using hcert
    have hκ : 0 < dioKappa n :=
      pos_of_mul_pos_right (hh.trans_le hcert') (by positivity : 0 ≤ 2 * a)
    have hgood : Diophantine n := ((DioKappaFacts.proof.2.2 n hgraph.1).1).mp hκ
    obtain ⟨hdetp, Vp, hVp, hInt, hbar⟩ := hdata.2.2 p hp hgood
    let u : Corrector d m := fun k β x => ε • liftLeaf n (ε⁻¹ * inner ℝ p n) 0 (Vp k β) (ε⁻¹ • x)
    have hu k β := physicalLayer (p := p) (K := K) k β leaf (hadj.2.1 hA)
      hgraph.1 hε.1 hM₀.le (hVp.2 k β).1 (layers _ _ hVp k β).1 (layers _ _ hVp k β).2
    have hcomp := cmp ε U u p (3 * a) hε.1 hε₁.2
      (by linarith [hea s]) hp hU (fun k β => by
        obtain ⟨hs, he, hn, hj, hd⟩ := hu k β
        exact ⟨hs, he, hn, fun j hj' => hj j (hj'.trans (le_max_right _ _)), hd⟩)
    let T (x θ : Point d) := neumannMeanIntegrand χstar Vp n (fun y => g (x, y)) b.1 θ b.2
    have hTdef x θ : T x θ = ∑ c : NeumannIndex d m,
        g (x, θ) c * column χstar Vp n b.1 b.2 c.1 c.2.1 θ c.2.2 := by
      simp only [T, neumannMeanIntegrand, vec, WithLp.ofLp_toLp, Fintype.sum_prod_type, column]
    have hfast x (hx : x ∈ boundary Ω) := hfiber p Vp hVp x hx b
    have hCol (i j : Fin d) := hcol p Vp hVp b i j
    have hcv (i j : Fin d) (θ : Point d) : ‖column χstar Vp n b.1 b.2 i j θ‖ ≤ Bcol := by
      simpa only [norm_iteratedFDeriv_zero] using (hCol i j).2 0 (Nat.zero_le _) θ
    have hcl (i j : Fin d) (θ θ' : Point d) :
        ‖column χstar Vp n b.1 b.2 i j θ - column χstar Vp n b.1 b.2 i j θ'‖ ≤ Bcol * dist θ θ' := by
      rw [dist_eq_norm]
      exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun y _ => (hCol i j).1.1.differentiable (by simp) y)
        (fun y _ => by rw [← norm_iteratedFDeriv_one]; exact (hCol i j).2 1 hK₁ y)
        (mem_univ _) (mem_univ _)
    have hTbound x (hx : x ∈ boundary Ω) θ : |T x θ| ≤ Ck * D := by
      simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using (hfast x hx).2 0 (Nat.zero_le _) θ
    have hslow x (hx : x ∈ boundary Ω) θ :
        ‖g (x, θ) - g (p, θ)‖ ≤ Cslow * D * dist x p :=
      slowSlice Ω hp hr hL hD₀ hgraph (hLjet 2 (le_max_left _ _))
        (hLjet 1 (by omega)) (hg.1.comp (contDiff_id.prodMk contDiff_const))
        (fun y hy => ⟨hg₀ y hy θ, (hD.2 y hy θ).1⟩) x hx
    have hslowT x (hx : x ∈ boundary Ω) θ : |T x θ - T p θ| ≤ (Cg * D) * dist x p := by
      rw [hTdef, hTdef]
      simp only [← Finset.sum_sub_distrib, ← sub_mul]
      refine (sumAbs (ι := NeumannIndex d m) (B := (Cslow * D * dist x p) * Bcol)
        (fun i => ?_)).trans ?_
      · rw [abs_mul]
        exact mul_le_mul ((PiLp.norm_apply_le (g (x, θ) - g (p, θ)) i).trans (hslow x hx θ))
          ((PiLp.norm_apply_le (column χstar Vp n b.1 b.2 i.1 i.2.1 θ) i.2.2).trans (hcv _ _ _))
          (abs_nonneg _) (by positivity)
      · calc
          _ = (q * Bcol * Cslow) * D * dist x p := by dsimp [q]; ring
          _ ≤ _ := by gcongr
    have hcompT x (hx : x ∈ boundary Ω ∩ Metric.ball p (3 * a)) :
        |I b x - T x (ε⁻¹ • x)| ≤ (Cg * D) * (Real.sqrt ε * bdryLog ε + ratePatchWeight ε a) := by
      let yp := p + project n (x - p)
      obtain ⟨hplane, hphase⟩ := projectedPhase Ω hp hr ha har hL hε.1 hgraph
        (hLjet 2 (le_max_left _ _)) hx
      have hcomp' i j : ‖fderiv ℝ (U b.1 b.2) x (tangent (Ω.normal x) i j) -
          column χstar Vp n b.1 b.2 i j (ε⁻¹ • yp)‖ ≤
          Ccmp * (Real.sqrt ε * bdryLog ε + min 1 ((3 * a) ^ 2 / ε)) := by
        have hh' := hcomp x hx i j b.1 b.2
        dsimp only at hh'
        change ‖fderiv ℝ (U b.1 b.2) x (tangent (Ω.normal x) i j) -
          fderiv ℝ (fun y => affineCell χstar ε b.1 b.2 y +
            ε • liftLeaf n (ε⁻¹ * inner ℝ p n) 0 (Vp b.1 b.2) (ε⁻¹ • y)) yp
            (tangent n i j)‖ ≤ _ at hh'
        have he := flat A χstar H Vp n (inner ℝ p n) ε hc.2.1 hVp hε.1 yp hplane i j b.1 b.2
        dsimp only at he
        rw [he] at hh'
        exact hh'
      rw [hTdef]
      exact (columnComparison (d := d) (m := m) (a := a) (ε := ε) (L := L)
        (Ccmp := Ccmp) (Bcol := Bcol) (D := D) hε.1 hL hCcmp.le hBcol.le hD₀
        (fun i j => fderiv ℝ (U b.1 b.2) x (tangent (Ω.normal x) i j))
        (fun i j => column χstar Vp n b.1 b.2 i j (ε⁻¹ • yp))
        (fun i j => column χstar Vp n b.1 b.2 i j (ε⁻¹ • x))
        (g (x, ε⁻¹ • x)) (hg₀ x hx.1 _) hcomp'
        (fun i j => (hcl i j _ _).trans (mul_le_mul_of_nonneg_left
          (by rwa [dist_comm] : dist (ε⁻¹ • yp) (ε⁻¹ • x) ≤ (9 * L / 2) * (a ^ 2 / ε)) hBcol.le))
        (fun i j => hcv i j _) (fun i j => hcv i j _)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCs₃ hD₀)
            (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by linarith only [inv_nonneg.mpr hε.1.le])))
              (capNonneg hε.1)))
    have hmV : V b p = average (T p) := by
      have h := congrArg (fun x : Value m => x b.2) ((hmean p hp Vp hVp).1 b.1)
      exact h.trans ((EuclideanSpace.proj (𝕜 := ℝ) b.2).integral_comp_comm (hInt b.1)).symm
    have hbarbound j : |gbar p (j, b.1, b.2)| ≤ (m : ℝ) * Cf * Ck * D := by
      rw [hbar j b.1 b.2, Matrix.mulVec, dotProduct]
      refine (sumAbs (ι := Fin m) (B := Cf * (Ck * D)) (fun γ => ?_)).trans_eq ?_
      · rw [abs_mul]
        have havg : |average (neumannMeanIntegrand χstar Vp n (fun θ => g (p, θ)) b.1) γ| ≤ Ck * D := by
          have he : average (neumannMeanIntegrand χstar Vp n (fun θ => g (p, θ)) b.1) γ =
              average (fun θ => neumannMeanIntegrand χstar Vp n (fun y => g (p, y)) b.1 θ γ) :=
            ((EuclideanSpace.proj (𝕜 := ℝ) γ).integral_comp_comm (hInt b.1)).symm
          rw [he]
          exact avgBound (f := fun θ => neumannMeanIntegrand χstar Vp n (fun y => g (p, y)) b.1 θ γ)
            (fun θ => by simpa only [Real.norm_eq_abs, norm_iteratedFDeriv_zero] using
              (hfiber p Vp hVp p hp (b.1, γ)).2 0 (Nat.zero_le _) θ)
        exact mul_le_mul (pref n hgraph.1 j b.2 γ) havg (abs_nonneg _) hCf.le
      · simp only [Fintype.card_fin]; ring
    have hmean' : ∀ᵐ x ∂surface Ω, x ∈ Metric.ball p (3 * a) →
        |V b x - average (T p)| ≤ (Cg * D) * dist x p ^ α := by
      filter_upwards [surfaceAE Ω, hholder] with x hx hhol hxball
      have hdist : dist x p ≤ 1 := (Metric.mem_ball.mp hxball).le.trans (har.trans hr₁)
      have hpow : dist x p ≤ dist x p ^ α := by
        by_cases hz : dist x p = 0
        · simp [hz, Real.zero_rpow hα.ne']
        · simpa using Real.rpow_le_rpow_of_exponent_ge
            (lt_of_le_of_ne dist_nonneg (Ne.symm hz)) hdist hα'.le
      have hnunit := (charts x hx).choose_spec.choose_spec.1.1
      rw [← hmV]
      change |(∑ j, Ω.normal x j * gbar x (j, b.1, b.2)) -
        ∑ j, n j * gbar p (j, b.1, b.2)| ≤ _
      rw [← Finset.sum_sub_distrib]
      refine (sumAbs (ι := Fin d) (B := (1 + Cn * ((m : ℝ) * Cf * Ck)) * D * dist x p ^ α)
        (fun j => ?_)).trans ?_
      · have hnj : |Ω.normal x j| ≤ 1 := (PiLp.norm_apply_le _ j).trans_eq hnunit
        have hgj : |gbar x (j, b.1, b.2) - gbar p (j, b.1, b.2)| ≤ D * dist x p ^ α :=
          (PiLp.norm_apply_le (gbar x - gbar p) _).trans (hhol p hp hgood)
        have hnj' : |Ω.normal x j - n j| ≤ Cn * dist x p ^ α :=
          ((PiLp.norm_apply_le (Ω.normal x - n) j).trans (normalLip p hp x hx)).trans
            (mul_le_mul_of_nonneg_left hpow hCn)
        rw [show Ω.normal x j * gbar x (j, b.1, b.2) - n j * gbar p (j, b.1, b.2) =
          Ω.normal x j * (gbar x (j, b.1, b.2) - gbar p (j, b.1, b.2)) +
            (Ω.normal x j - n j) * gbar p (j, b.1, b.2) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        exact (add_le_add (mul_le_mul hnj hgj (abs_nonneg _) zero_le_one)
          (mul_le_mul hnj' (hbarbound j) (abs_nonneg _) (by positivity))).trans_eq (by ring)
      · simp only [Fintype.card_fin]
        calc
          _ = ((d : ℝ) * (1 + Cn * ((m : ℝ) * Cf * Ck))) * D * dist x p ^ α := by ring
          _ ≤ _ := by gcongr
    obtain ⟨hM, hSmooth, hDer⟩ := hMt s hs
    let π₂ : (Value m × Vec (Fin d × Fin m)) →L[ℝ] Vec (Fin d × Fin m) := ContinuousLinearMap.snd ℝ _ _
    have hπ₂ : ‖π₂‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simp [π₂])
    have hVsc := scaled_comp hSmooth hDer π₂ hπ₂ ha.le
    have hvder : ScaledDerivBound N a (boundary Ω ∩ Metric.ball s (a / 20)) (M s) (π ∘ v) := by
      intro j hj x hx
      have hd' := (scaled_comp hVsc.1 hVsc.2 π (projNorm b) ha.le).2 j hj x hx
      change a ^ j * ‖iteratedFDeriv ℝ j (π ∘ gradVec φ) x‖ ≤ M s at hd'
      rwa [((hvEq x (frontier_subset_closure hx.1)).fun_comp π).iteratedFDeriv (𝕜 := ℝ) j
        |>.eq_of_nhds] at hd'
    obtain ⟨hψs, hψsupp, hψ₁, hψj⟩ := hψ s hs
    let w := ψ s * (π ∘ v)
    obtain ⟨hw, hws, hwb, hη, hηs, hηj⟩ := pull p s r a (M s) E h (ψ s) (π ∘ v)
      hp hr ha ha₁ har hsp hM hgraph hLjet hψs hψsupp hψ₁ hψj (π.contDiff.comp hv') hvder
    have hTcont : Continuous (fun x => T x (ε⁻¹ • x)) := by
      simp only [hTdef]
      apply continuous_finsetSum
      intro c _
      exact ((EuclideanSpace.proj (𝕜 := ℝ) c).continuous.comp
        (hg.1.continuous.comp (continuous_id.prodMk (continuous_const_smul _)))).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) c.2.2).continuous.comp
          ((hCol c.1 c.2.1).1.1.continuous.comp (continuous_const_smul _)))
    obtain ⟨hi, hl, he⟩ := patch p r ε δ a (Cg * D) (Cp * M s) E h w (I b) (V b) T
      hp hε₁ hδ hδ' (hea s) ha₁ har (by positivity) (by positivity) hgraph
      (hLjet 2 (le_max_left _ _)) hκ hcert' hw hws hwb
      (by simpa only [I, Fintype.sum_prod_type] using microscopicCont Ω (fun k β => (hU k β).1) hg ε b.1 b.2) hTcont.continuousOn
      hcompT (fun x hx θ => ⟨(hTbound x hx θ).trans (by gcongr), hslowT x hx θ⟩)
      (fun θ θ' => by
        rw [← Real.norm_eq_abs]
        exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun y _ => (hfast p hp).1.1.differentiable (by simp) y)
          (fun y _ => by rw [← norm_iteratedFDeriv_one]; exact ((hfast p hp).2 1 (by dsimp [k]; omega) y).trans (by gcongr))
          (mem_univ _) (mem_univ _))
      (hfast p hp).1 (coord_cellJet (hfast p hp).1.1 fun j hj θ => ((hfast p hp).2 j hj θ).trans (by gcongr))
      (effectiveLp Ω hd hdata.1 b.1 b.2) hmean' ⟨hη, hηs, hηj⟩
    have hfi : ψ s * f b = w * I b := by ext x; simp [f, w, π, mul_assoc]
    have hli : ψ s * l b = w * V b := by ext x; simp [l, w, π, mul_assoc]
    refine ⟨hfi ▸ hi, hli ▸ hl, ?_⟩
    change |(∫ x, (ψ s * f b) x ∂surface Ω) - ∫ x, (ψ s * l b) x ∂surface Ω| ≤ _
    rw [hfi, hli]
    exact he.trans_eq (by ring)
  obtain ⟨hfi, hli, hsum⟩ := sumErrors Ω P.centers P.scale M ψ f l
    (fun s => ratePatchBudget ε (P.scale s) δ α N) (Ce * Cp * Cg * D) hpart hpatch
  have hmic : (fun x => ∑ b, f b x) =ᵐ[surface Ω]
      (fun x => inner ℝ (diagonalDatum g ε x) (bdryTangentialCorrected Ω U φ x)) :=
    (surfaceAE Ω).mono fun x hx => by
      simp only [f, I, ← (hvEq x (frontier_subset_closure hx)).eq_of_nhds]
      exact microscopicPair Ω U φ g ε x
  have hmac : (fun x => ∑ b, l b x) =ᵐ[surface Ω] rateLimitN Ω gbar φ := by
    filter_upwards [surfaceAE Ω, hdata.2.1] with x hx hg'
    obtain ⟨_, Vx, hVx, _⟩ := hdata.2.2 x hx hg'
    rw [(hmean x hx Vx hVx).2]
    simp only [l, V, Fintype.sum_prod_type, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      ← (hvEq x (frontier_subset_closure hx)).eq_of_nhds, gradVec, vec, WithLp.ofLp_toLp]
  let F₂ := normLp 2 (bulk Ω) F
  have hBsum : ∑ s ∈ P.centers, P.scale s ^ (d - 1) * M s ^ 2 ≤ (Real.sqrt Ct * F₂) ^ 2 := by
    simpa only [mul_pow, Real.sq_sqrt hCt.le] using hMsum
  have hBudget := summation P.centers P.scale M ε (Real.sqrt Ct * F₂) hε₁
    (mul_nonneg (Real.sqrt_nonneg _) (show 0 ≤ F₂ from lpNorm_nonneg))
    (fun s hs => ⟨P.lower s, P.upper s (P.center_mem s hs), (hMt s hs).1⟩)
    P.tail hmoment hBsum
  refine ⟨hfi.congr hmic, hli.congr hmac, ?_⟩
  rw [← integral_congr_ae hmic, ← integral_congr_ae hmac]
  have hCp₀ := zero_le_one.trans hCp
  refine hsum.trans ((mul_le_mul_of_nonneg_left hBudget (by positivity)).trans_eq ?_)
  dsimp [C, F₂]
  ring

end BoundaryLayers
