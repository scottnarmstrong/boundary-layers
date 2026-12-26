/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Bdry.Correctors
public import BoundaryLayers.Statements.Found.Surface
public import BoundaryLayers.Statements.Lip.Boundary
public import BoundaryLayers.Proofs.Bdry.MicroscopicCapAndNeumannRemainder.BdryConormalCap
import BoundaryLayers.Proofs.Found.InwardCollarAndStripGeometry.Main
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import BoundaryLayers.Proofs.Found.UnitBallWitnessAndSupportingCaps.Main
import BoundaryLayers.Proofs.Cell.Rescaling.Rescaling
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient

/-! The homogeneous equation and the conormal primitive of the Neumann remainder.
SZ16 L701–721 and L736–757. The minus sign in L720 determines the sign of the
primitive. SZ16 L2222–2235 uses that sign. -/

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem scaledAffineFlux {A : Coeff d m} (hA : SmoothCoefficients A)
    {χ : Corrector d m} (hχ : IsCorrector A χ) {ε : ℝ} (hε : 0 < ε)
    (k : Fin d) (β : Fin m) :
    ContDiff ℝ ∞ (affineCell χ ε k β) ∧
      (∀ i, flux (oscillating A ε) (affineCell χ ε k β) i =
        fun x => flux A (fun y => affine k β y + χ k β y) i (ε⁻¹ • x)) ∧
      ∀ x, ellipticOp (oscillating A ε) (affineCell χ ε k β) x = 0 := by
  let v : Field d m := fun y => affine k β y + χ k β y
  have hv : ContDiff ℝ ∞ v :=
    ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.smul contDiff_const).add (hχ k β).1
  have haff : affineCell χ ε k β = fun x => ε • v (ε⁻¹ • x) := by
    funext x
    simp [affineCell, v, affine, smul_add, smul_smul, hε.ne']
  have hvε : ContDiff ℝ ∞ (fun x => v (ε⁻¹ • x)) :=
    hv.comp (contDiff_id.const_smul _)
  have hscale i x : derivCoord i (affineCell χ ε k β) x = derivCoord i v (ε⁻¹ • x) := by
    have h := (CellRescale.proof d v hv ε 0 hε).2.1 [i] x
    have h' : derivCoord i (fun y => v (ε⁻¹ • y)) x = ε⁻¹ • derivCoord i v (ε⁻¹ • x) := by
      simpa [cellDerivs] using h
    rw [haff, derivCoord, fderiv_fun_const_smul (hvε.differentiable (by simp) x),
      smul_apply]
    change ε • derivCoord i (fun y => v (ε⁻¹ • y)) x = _
    rw [h', smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
  have hf i : ContDiff ℝ ∞ (flux A v i) := by
    apply contDiff_euclidean.mpr
    intro α
    change ContDiff ℝ ∞ (fun x => ∑ j, ∑ γ, A x i j α γ * derivCoord j v x γ)
    apply ContDiff.sum
    intro j _
    apply ContDiff.sum
    intro γ _
    have hD : ContDiff ℝ ∞ (derivCoord j v) :=
      (hv.fderiv_right (by simp)).clm_apply contDiff_const
    exact (hA.2 i j α γ).mul ((EuclideanSpace.proj (𝕜 := ℝ) γ).contDiff.comp hD)
  have hflux i : flux (oscillating A ε) (affineCell χ ε k β) i =
      fun x => flux A v i (ε⁻¹ • x) := by
    funext x
    simp only [flux, oscillating, hscale]
  refine ⟨haff ▸ hvε.const_smul ε, hflux, fun x => ?_⟩
  have hdiv i : derivCoord i (fun y => flux A v i (ε⁻¹ • y)) x =
      ε⁻¹ • derivCoord i (flux A v i) (ε⁻¹ • x) := by
    simpa [cellDerivs] using (CellRescale.proof d (flux A v i) (hf i) ε 0 hε).2.1 [i] x
  have hop : ellipticOp (oscillating A ε) (affineCell χ ε k β) x =
      ε⁻¹ • ellipticOp A v (ε⁻¹ • x) := by
    simp only [ellipticOp, hflux, hdiv, Finset.smul_sum, smul_neg]
  exact hop.trans (by rw [(hχ k β).2.2.2.2]; simp)

private theorem fluxDifference {S : Set (Point d)} (hS : IsOpen S) {A : Coeff d m}
    (hA : ∀ i j α β, ContDiff ℝ ∞ (fun x => A x i j α β))
    {u v : Field d m} (hu : ContDiffOn ℝ ∞ u S) (hv : ContDiffOn ℝ ∞ v S) :
    (∀ i, EqOn (flux A (u - v) i) (flux A u i - flux A v i) S) ∧
      EqOn (ellipticOp A (u - v)) (ellipticOp A u - ellipticOp A v) S := by
  have hpoint i x (hx : x ∈ S) :
      flux A (u - v) i x = flux A u i x - flux A v i x := by
    have hdu := (hu.differentiableOn (by simp) x hx).differentiableAt (hS.mem_nhds hx)
    have hdv := (hv.differentiableOn (by simp) x hx).differentiableAt (hS.mem_nhds hx)
    ext α
    simp only [flux, vec, PiLp.toLp_apply, derivCoord, fderiv_sub hdu hdv,
      sub_apply, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]
  refine ⟨fun i x hx => hpoint i x hx, fun x hx => ?_⟩
  have hdiffFlux {w : Field d m} (hw : ContDiffOn ℝ ∞ w S) (i : Fin d) :
      DifferentiableAt ℝ (flux A w i) x := by
    have hsmooth : ContDiffOn ℝ ∞ (flux A w i) S := by
      apply contDiffOn_euclidean.mpr
      intro α
      change ContDiffOn ℝ ∞ (fun y => ∑ j, ∑ γ, A y i j α γ * derivCoord j w y γ) S
      apply ContDiffOn.sum
      intro j _
      apply ContDiffOn.sum
      intro γ _
      have hD : ContDiffOn ℝ ∞ (derivCoord j w) S :=
        (hw.fderiv_of_isOpen hS (by simp)).clm_apply contDiffOn_const
      exact (hA i j α γ).contDiffOn.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) γ).contDiff.comp_contDiffOn hD)
    exact (hsmooth.differentiableOn (by simp) x hx).differentiableAt (hS.mem_nhds hx)
  have hdiv i : fderiv ℝ (flux A (u - v) i) x =
      fderiv ℝ (flux A u i) x - fderiv ℝ (flux A v i) x := by
    have hEq : flux A (u - v) i =ᶠ[𝓝 x] flux A u i - flux A v i := by
      filter_upwards [hS.mem_nhds hx] with y hy using hpoint i y hy
    exact hEq.fderiv_eq.trans (fderiv_sub (hdiffFlux hu i) (hdiffFlux hv i))
  simp only [ellipticOp, derivCoord, hdiv, sub_apply,
    Finset.sum_sub_distrib, Pi.sub_apply]
  abel

/-- The physical boundary primitive, with indices ordered as in
`TangentialDatum`. SZ16 L720–721 and L749–754. -/
public def bdryNeumannPrimitive (Φ : FluxPotential d m) (ε : ℝ)
    (k : Fin d) (β : Fin m) (x : Point d) : Vec (NeumannIndex d m) :=
  vec fun p => (-ε / 2) * Φ p.2.1 p.1 k β (ε⁻¹ • x) p.2.2

private theorem primitiveIdentity {Ω : Domain d} {A : Coeff d m} {H : Tensor d m}
    {χ : Corrector d m} {Φ : FluxPotential d m} (hΦ : HasFluxPotential A H χ Φ)
    {ε : ℝ} (hε : 0 < ε) (k : Fin d) (β : Fin m) :
    ContDiff ℝ ∞ (bdryNeumannPrimitive Φ ε k β) ∧
      ∀ x, TangentialDatum Ω (bdryNeumannPrimitive Φ ε k β) x =
        -∑ i, Ω.normal x i • fluxDefect A H χ i k β (ε⁻¹ • x) := by
  let F (j i : Fin d) : Field d m := fun x => Φ j i k β (ε⁻¹ • x)
  have hF j i : ContDiff ℝ ∞ (F j i) :=
    (hΦ.1 j i k β).1.comp (contDiff_id.const_smul _)
  have hG : ContDiff ℝ ∞ (bdryNeumannPrimitive Φ ε k β) := by
    apply contDiff_euclidean.mpr
    intro ⟨i, j, α⟩
    exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.comp (hF j i))
  refine ⟨hG, fun x => ?_⟩
  have hskew j i : TorusSmooth (Φ j i k β) ∧ Φ j i k β = -(Φ i j k β) := by
    exact ⟨⟨(hΦ.1 j i k β).1, (hΦ.1 j i k β).2.1⟩, (hΦ.1 j i k β).2.2.2.2⟩
  have hdiv i : cellDiv (fun j => Φ j i k β) = fluxDefect A H χ i k β := by
    funext y
    exact (hΦ.2 i k β y).symm
  have ht := CellTangentialFlux.proof d m (fun i => fluxDefect A H χ i k β)
    (fun j i => Φ j i k β) hskew hdiv (Ω.normal x) 0 x ε hε
  rw [show (0 : Point d) + ε⁻¹ • x = ε⁻¹ • x by simp] at ht
  have ht' : (∑ i, Ω.normal x i • fluxDefect A H χ i k β (ε⁻¹ • x)) =
      (ε / 2) • ∑ i, ∑ j, fderiv ℝ (F j i) x (tangent (Ω.normal x) i j) := by
    simpa only [zero_add] using ht
  rw [ht']
  have hentry (i j : Fin d) (α : Fin m) (w : Point d) :
      (fderiv ℝ (bdryNeumannPrimitive Φ ε k β) x w) (i, j, α) =
        (-ε / 2) * (fderiv ℝ (F j i) x w) α := by
    let L := EuclideanSpace.proj (𝕜 := ℝ) (i, j, α)
    have hp := (L.hasFDerivAt.comp x (hG.differentiable (by simp) x).hasFDerivAt).fderiv
    have hp' := ((EuclideanSpace.proj (𝕜 := ℝ) α).hasFDerivAt.comp x
      ((hF j i).differentiable (by simp) x).hasFDerivAt).const_mul (-ε / 2)
    have heq : (L ∘ bdryNeumannPrimitive Φ ε k β) =
        (fun y => (-ε / 2) * (F j i y) α) := rfl
    have hp'' := hp'.fderiv
    change fderiv ℝ (fun y => (-ε / 2) * (F j i y) α) x = _ at hp''
    rw [heq, hp''] at hp
    exact (congrArg (fun D : Point d →L[ℝ] ℝ => D w) hp).symm
  ext α
  simp only [TangentialDatum, vec, PiLp.toLp_apply, hentry, PiLp.neg_apply, PiLp.smul_apply,
    smul_eq_mul, neg_div, neg_mul]
  let P := EuclideanSpace.proj (𝕜 := ℝ) α
  change _ = -(ε / 2 * P (∑ i, ∑ j, fderiv ℝ (F j i) x (tangent (Ω.normal x) i j)))
  simp only [P, map_sum, EuclideanSpace.coe_proj, ← neg_mul, ← Finset.mul_sum]

/-- The remainder solves a homogeneous classical Neumann problem with its inherited
zero bulk mean. SZ16 L701–721 and L749–757. -/
public theorem BdryNeumannRemainder.classical {Ω : Domain d} {A : Coeff d m}
    {H : Tensor d m} {χ U : Corrector d m} {Φ : FluxPotential d m} {ε : ℝ}
    (hε : 0 < ε) (hA : SmoothCoefficients A) (hχ : IsCorrector A χ)
    (hΦ : HasFluxPotential A H χ Φ) (hU : IsBdryCorrector Ω .conormal A H χ ε U)
    (k : Fin d) (β : Fin m) :
    ContDiff ℝ ∞ (bdryNeumannPrimitive Φ ε k β) ∧
      ClassicalNeumann Ω (oscillating A ε) 0
        (TangentialDatum Ω (bdryNeumannPrimitive Φ ε k β)) (bdryRemainder χ U ε k β) := by
  obtain ⟨hprimitive, hidentity⟩ := primitiveIdentity (Ω := Ω) hΦ hε k β
  obtain ⟨⟨S, hSopen, hS, hUs⟩, hUeq, hUbc, hUmean⟩ := hU k β
  obtain ⟨hasm, haflux, haeq⟩ := scaledAffineFlux hA hχ hε k β
  have hAs i j α γ : ContDiff ℝ ∞ (fun x => oscillating A ε x i j α γ) :=
    (hA.2 i j α γ).comp (contDiff_id.const_smul _)
  obtain ⟨hflux, hop⟩ := fluxDifference hSopen hAs hUs hasm.contDiffOn
  obtain ⟨hi, hmean⟩ := hUmean rfl
  refine ⟨hprimitive, ⟨S, hSopen, hS, hUs.sub hasm.contDiffOn⟩, ?_, ?_, hi, hmean⟩
  · intro x hx
    change ellipticOp (oscillating A ε) (U k β - affineCell χ ε k β) x = 0
    rw [hop (hS (subset_closure hx))]
    simp only [Pi.sub_apply, hUeq hx, haeq x, Pi.zero_apply, sub_zero]
  · intro x hx
    have hxS := hS (frontier_subset_closure hx)
    have hbc := hUbc x hx
    have hsum : conormal (oscillating A ε) (Ω.normal x) (bdryRemainder χ U ε k β) x =
        conormal (oscillating A ε) (Ω.normal x) (U k β) x -
          conormal (oscillating A ε) (Ω.normal x) (affineCell χ ε k β) x := by
      unfold conormal
      simp only [show bdryRemainder χ U ε k β = U k β - affineCell χ ε k β by rfl,
        hflux _ hxS, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
    rw [hsum, hbc, hidentity]
    simp only [normalFlux, affineFlux, fluxRow, conormal, haflux, fluxDefect,
      vec, PiLp.toLp_apply, smul_sub, Finset.sum_sub_distrib, neg_sub]

/-- The physical primitive has size proportional to the microscopic scale.
SZ16 L741–757 and L2222–2235. -/
public theorem BdryNeumannRemainder.primitiveBound {A : Coeff d m} {H : Tensor d m}
    {χ : Corrector d m} {Φ : FluxPotential d m} (hΦ : HasFluxPotential A H χ Φ) :
    ∃ M > 0, ∀ ε : ℝ, 0 < ε → ∀ k β x, ‖bdryNeumannPrimitive Φ ε k β x‖ ≤ M * ε := by
  classical
  let g (k : Fin d) (β : Fin m) (x : Point d) : Vec (NeumannIndex d m) :=
    vec fun p => (-1 / 2 : ℝ) * Φ p.2.1 p.1 k β x p.2.2
  have hg (k : Fin d) (β : Fin m) : TorusSmooth (g k β) := by
    constructor
    · apply contDiff_euclidean.mpr
      intro ⟨i, j, α⟩
      exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.comp
        (hΦ.1 j i k β).1)
    · intro x z
      ext ⟨i, j, α⟩
      change (-1 / 2 : ℝ) * Φ j i k β (x + lattice z) α = (-1 / 2 : ℝ) * Φ j i k β x α
      rw [(hΦ.1 j i k β).2.1 x z]
  have hbound (p : Fin d × Fin m) : ∃ B ≥ 0, ∀ x, ‖g p.1 p.2 x‖ ≤ B := by
    obtain ⟨B, hB, h⟩ := (TorusSmoothData.proof d _ (hg p.1 p.2)).2 0
    exact ⟨B, hB, fun x => h [] le_rfl x⟩
  choose B hB hb using hbound
  have hsum : 0 ≤ ∑ p, B p := Finset.sum_nonneg fun p _ => hB p
  refine ⟨1 + ∑ p, B p, by linarith, fun ε hε k β x => ?_⟩
  have hprimitive : bdryNeumannPrimitive Φ ε k β x = ε • g k β (ε⁻¹ • x) := by
    ext p
    simp only [bdryNeumannPrimitive, g, PiLp.smul_apply, vec, PiLp.toLp_apply, smul_eq_mul]
    ring
  rw [hprimitive, norm_smul, Real.norm_of_nonneg hε.le, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hb (k, β) _).trans
    ((Finset.single_le_sum (fun p _ => hB p) (Finset.mem_univ (k, β))).trans (by linarith))) hε.le

/-- Half-power depth averages on microscopic caps. PROOF §4.2.
The depth bands have ratio four, so their square-root weights have ratio two. -/
public theorem BdryNeumannRemainder.capDepthAverage
    (hstrip : LocalCollarVolume.Stmt) (Ω : Domain d) (hd : 2 ≤ d) :
    ∃ C > 0, ∀ q ∈ boundary Ω, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      let K := Ω.interior ∩ Metric.ball q ε
      let f := fun x => Real.sqrt (ε / bdryDepth Ω x)
      Integrable f (volume.restrict K) ∧
        (volume K).toReal⁻¹ * (∫ x in K, f x) ≤ C := by
  obtain ⟨ρ, hρ, H, hH, hlocal⟩ := hstrip Ω hd
  obtain ⟨c, hc, V, hV, hcap⟩ := DomainCapVolume.proof Ω hd
  let L := H + V / ρ
  have hL : 0 < L := by dsimp [L]; positivity
  have hclass : InDomainClass Ω Ω.interior Ω.normal :=
    Or.inl ⟨1, le_rfl, 0, by simp [dilatedDomain], by simp [EqOn]⟩
  refine ⟨(V + 4 * L) / c, by positivity, ?_⟩
  intro q hq ε hε hε1
  let K := Ω.interior ∩ Metric.ball q ε
  let f := fun x => Real.sqrt (ε / bdryDepth Ω x)
  let F := fun x => ENNReal.ofReal (f x)
  have hs : (boundary Ω).Nonempty := ⟨q, hq⟩
  have hdepth : Continuous (bdryDepth Ω) := Metric.continuous_infDist_pt (boundary Ω)
  have hf : Measurable f := Real.continuous_sqrt.measurable.comp
    (measurable_const.div hdepth.measurable)
  have hpositive (x : Point d) (hx : x ∈ Ω.interior) : 0 < bdryDepth Ω x := by
    apply (isClosed_frontier.notMem_iff_infDist_pos hs).1
    obtain ⟨r, hr, hEq, _⟩ := Ω.definingFunction
    have hopen : IsOpen Ω.interior := hEq ▸ isOpen_lt hr.continuous continuous_const
    intro h
    exact h.2 (hopen.interior_eq.symm ▸ hx)
  have hclq : q ∈ closure Ω.interior := frontier_subset_closure hq
  obtain ⟨hmin, hmax⟩ := hcap Ω.interior Ω.normal hclass q hclq ε hε (Or.inl (by linarith))
  have hVfin : volume K ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmax
  have hlow : c * ε ^ d ≤ (volume K).toReal := by
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ c * ε ^ d)] using
      ENNReal.toReal_mono hVfin hmin
  have hvolpos : 0 < (volume K).toReal := lt_of_lt_of_le (by positivity) hlow
  let r (j : ℕ) := ε * ((4 : ℝ)⁻¹) ^ j
  have hr (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  have hre (j : ℕ) : r j ≤ ε :=
    mul_le_of_le_one_right hε.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hbandvol (a : ℝ) (ha : 0 < a) (haε : a ≤ ε) :
      volume (K ∩ {x | bdryDepth Ω x < a}) ≤ ENNReal.ofReal (L * a * ε ^ (d - 1)) := by
    by_cases h : a ≤ ρ
    · have hsub : K ∩ {x | bdryDepth Ω x < a} ⊆
          boundaryStrip Ω.interior a ∩ Metric.ball q ε := by
        intro x hx
        have hh : Metric.infEDist x (frontier Ω.interior) < ENNReal.ofReal a := by
          change Metric.infEDist x (boundary Ω) < ENNReal.ofReal a
          rw [← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hs)]
          exact ENNReal.ofReal_lt_ofReal_iff ha |>.2 hx.2
        exact ⟨⟨hx.1.1, hh⟩, hx.1.2⟩
      exact (measure_mono hsub).trans ((hlocal Ω.interior Ω.normal hclass q a ε ha haε h).trans
        (ENNReal.ofReal_le_ofReal (by gcongr; exact le_add_of_nonneg_right (by positivity))))
    · apply (measure_mono inter_subset_left).trans (hmax.trans _)
      apply ENNReal.ofReal_le_ofReal
      have hexp : d = d - 1 + 1 := by omega
      have hh : V * ε ≤ L * a := by
        calc
          _ ≤ V := mul_le_of_le_one_right hV.le hε1
          _ = (V / ρ) * ρ := by field_simp
          _ ≤ (V / ρ) * a := mul_le_mul_of_nonneg_left (lt_of_not_ge h).le (by positivity)
          _ ≤ L * a := mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_left hH.le) ha.le
      calc
        V * ε ^ d = (V * ε) * ε ^ (d - 1) := by
          have hp : ε ^ d = ε ^ (d - 1) * ε := by
            nth_rw 1 [hexp]
            rw [pow_succ]
          rw [hp]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity)
  let Deep := K ∩ {x | ε ≤ bdryDepth Ω x}
  let Band (j : ℕ) := K ∩ {x | r (j + 1) ≤ bdryDepth Ω x ∧ bdryDepth Ω x < r j}
  have hcover : K ⊆ Deep ∪ ⋃ j, Band j := by
    intro x hx
    by_cases he : ε ≤ bdryDepth Ω x
    · exact Or.inl ⟨hx, he⟩
    · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (hpositive x hx.1) hε)
        (by norm_num : (4 : ℝ)⁻¹ < 1)
      have hex : ∃ j, r j ≤ bdryDepth Ω x :=
        ⟨n, by simpa only [r, mul_comm ε] using (le_div_iff₀ hε).1 hn.le⟩
      apply Or.inr
      rw [mem_iUnion]
      cases hj : Nat.find hex with
      | zero =>
        exact (he (by simpa only [hj, r, pow_zero, mul_one] using Nat.find_spec hex)).elim
      | succ j =>
        refine ⟨j, hx, ?_, ?_⟩
        · simpa only [hj, Nat.succ_eq_add_one] using Nat.find_spec hex
        · exact lt_of_not_ge (Nat.find_min hex (by omega))
  have hKmeas : MeasurableSet K := by
    obtain ⟨s, hs', hEq, _⟩ := Ω.definingFunction
    exact (hEq ▸ isOpen_lt hs'.continuous continuous_const).measurableSet.inter
      Metric.isOpen_ball.measurableSet
  have hdeep : (∫⁻ x in Deep, F x) ≤ ENNReal.ofReal (V * ε ^ d) := by
    have hmeas : MeasurableSet Deep :=
      hKmeas.inter (measurableSet_le measurable_const hdepth.measurable)
    calc
      _ ≤ ∫⁻ _ in Deep, 1 := by
        refine setLIntegral_mono' hmeas fun x hx => ?_
        have hd' : 0 < bdryDepth Ω x := hε.trans_le hx.2
        have h := (div_le_one hd').2 hx.2
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by
          simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h)
      _ = volume Deep := by simp
      _ ≤ _ := (measure_mono inter_subset_left).trans hmax
  have hBand (j : ℕ) : (∫⁻ x in Band j, F x) ≤
      ENNReal.ofReal (2 * L * ε ^ d) * (2⁻¹ : ℝ≥0∞) ^ j := by
    have hmeas : MeasurableSet (Band j) :=
      hKmeas.inter ((measurableSet_le measurable_const hdepth.measurable).inter
        (measurableSet_lt hdepth.measurable measurable_const))
    have hsub : Band j ⊆ K ∩ {x | bdryDepth Ω x < r j} := fun x hx => ⟨hx.1, hx.2.2⟩
    have hrw : r (j + 1) = ε / (((2 : ℝ) ^ (j + 1)) ^ 2) := by
      dsimp only [r]
      rw [inv_pow, div_eq_mul_inv, ← pow_mul, Nat.mul_comm (j + 1) 2, pow_mul]
      norm_num
    calc
      _ ≤ ∫⁻ _ in Band j, ENNReal.ofReal ((2 : ℝ) ^ (j + 1)) := by
        refine setLIntegral_mono' hmeas fun x hx => ENNReal.ofReal_le_ofReal ?_
        have hden : 0 < bdryDepth Ω x := (hr (j + 1)).trans_le hx.2.1
        have hh : ε / bdryDepth Ω x ≤ ((2 : ℝ) ^ (j + 1)) ^ 2 := by
          have hx' := hx.2.1
          rw [hrw] at hx'
          exact (div_le_iff₀ hden).2 (by
            have hh := (div_le_iff₀ (show 0 < ((2 : ℝ) ^ (j + 1)) ^ 2 by positivity)).1 hx'
            simpa only [mul_comm] using hh)
        exact (Real.sqrt_le_sqrt hh).trans_eq (Real.sqrt_sq (by positivity))
      _ = ENNReal.ofReal ((2 : ℝ) ^ (j + 1)) * volume (Band j) := by simp
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (j + 1)) * ENNReal.ofReal (L * r j * ε ^ (d - 1)) :=
        by
          gcongr
          exact (measure_mono hsub).trans (hbandvol _ (hr j) (hre j))
      _ = _ := by
        have hrpow : ENNReal.ofReal ((2 : ℝ)⁻¹ ^ j) = (2⁻¹ : ℝ≥0∞) ^ j := by
          rw [ENNReal.ofReal_pow (by norm_num : 0 ≤ (2 : ℝ)⁻¹),
            ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2 : ℝ))]
          norm_num
        rw [← hrpow, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hexp : d = d - 1 + 1 := by omega
        dsimp only [r]
        rw [pow_succ (2 : ℝ) j]
        conv_rhs => rw [hexp, pow_succ ε (d - 1)]
        have hp : (2 : ℝ) ^ j * (4 : ℝ)⁻¹ ^ j = (2 : ℝ)⁻¹ ^ j := by
          rw [← mul_pow]
          norm_num
        calc
          _ = (2 * L * ε ^ (d - 1) * ε) * ((2 : ℝ) ^ j * (4 : ℝ)⁻¹ ^ j) := by ring
          _ = _ := by rw [hp]; ring
  have hF : (∫⁻ x in K, F x) ≤ ENNReal.ofReal ((V + 4 * L) * ε ^ d) := by
    calc
      _ ≤ ∫⁻ x in Deep ∪ ⋃ j, Band j, F x := lintegral_mono_set hcover
      _ ≤ (∫⁻ x in Deep, F x) + ∫⁻ x in ⋃ j, Band j, F x := lintegral_union_le ..
      _ ≤ ENNReal.ofReal (V * ε ^ d) + ∑' j, ENNReal.ofReal (2 * L * ε ^ d) * (2⁻¹ : ℝ≥0∞) ^ j :=
        add_le_add hdeep ((lintegral_iUnion_le Band F).trans (ENNReal.tsum_le_tsum hBand))
      _ = _ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two,
          ← show ENNReal.ofReal 2 = 2 by norm_num, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  have hnonneg : 0 ≤ᵐ[volume.restrict K] f := ae_of_all _ fun _ => Real.sqrt_nonneg _
  have hi : Integrable f (volume.restrict K) :=
    (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable hnonneg).1
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hF)
  refine ⟨hi, ?_⟩
  have hintegral : (∫ x in K, f x) ≤ (V + 4 * L) * ε ^ d := by
    rw [integral_eq_lintegral_of_nonneg_ae hnonneg hi.aestronglyMeasurable]
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ (V + 4 * L) * ε ^ d)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hF
  change (volume K).toReal⁻¹ * (∫ x in K, f x) ≤ _
  rw [← div_eq_inv_mul]
  apply (div_le_iff₀ hvolpos).2
  refine hintegral.trans ?_
  calc
    _ = ((V + 4 * L) / c) * (c * ε ^ d) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)


/-- A half-power cap average upgrades an interior inverse-depth bound to a
uniform estimate on the closure. PROOF §4.2 and KLS L786–791. -/
public theorem BdryNeumannRemainder.gradientFromDepth
    (hcap : BdryConormalCap.Stmt) (hstrip : LocalCollarVolume.Stmt)
    (Ω : Domain d) (A : Coeff d m) (ell : ℝ) (hd : 2 ≤ d)
    (hell : Elliptic ell A) (hA : SmoothCoefficients A) :
    ∃ C > 0, ∀ (ε : ℝ) (u g : Field d m) (B G : ℝ),
      0 < ε → ε ≤ 1 → 0 ≤ B → 0 ≤ G →
      SmoothNear (closure Ω.interior) u → SmoothNear (closure Ω.interior) g →
      EqOn (ellipticOp (oscillating A ε) u) 0 Ω.interior →
      HasBoundaryCondition .conormal (boundary Ω) Ω.normal (oscillating A ε) u g →
      ScaledDerivBound (d + 6) ε (closure Ω.interior) G g →
      (∀ x ∈ Ω.interior, ‖gradVec u x‖ ≤ B * (ε / bdryDepth Ω x)) →
      ∀ x ∈ closure Ω.interior, ‖gradVec u x‖ ≤ C * (B + G) := by
  obtain ⟨P, hP, hp⟩ := hcap Ω A ell hd hell hA
  obtain ⟨V, hV, hv⟩ := BdryNeumannRemainder.capDepthAverage hstrip Ω hd
  let C := P * (V ^ 2 + 1) + 2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun ε u g B G hε hε1 hB hG hu hg he hbc hj hgrad x hx => ?_⟩
  by_cases hnear : bdryDepth Ω x < ε / 2
  · have hcpt : IsCompact (boundary Ω) :=
      Metric.isCompact_iff_isClosed_bounded.2
        ⟨isClosed_frontier, Ω.bounded.closure.subset frontier_subset_closure⟩
    have hs : (boundary Ω).Nonempty := by
      have hd0 : 0 < d := by omega
      have : Nonempty (Fin d) := ⟨⟨0, hd0⟩⟩
      exact nonempty_frontier_iff.2 ⟨Ω.nonempty,
        fun h => NormedSpace.unbounded_univ ℝ (Point d) (h ▸ Ω.bounded)⟩
    obtain ⟨q, hq, hmin⟩ := hcpt.exists_isMinOn hs ((continuous_const (y := x)).dist continuous_id).continuousOn
    have hdist : dist x q = bdryDepth Ω x := le_antisymm
      ((Metric.le_infDist hs).2 fun z hz => hmin hz) (Metric.infDist_le_dist_of_mem hq)
    let K := Ω.interior ∩ Metric.ball q ε
    obtain ⟨hf, hpoint⟩ := hp ε q u g G hε hε1 hq hu hg (he.mono inter_subset_left)
      (fun y hy => hbc y hy.1) (fun j hj' y hy => hj j hj' y hy.1)
    obtain ⟨hint, havg⟩ := hv q hq ε hε hε1
    have hK : MeasurableSet K := by
      obtain ⟨p, hp', hEq, _⟩ := Ω.definingFunction
      exact (hEq ▸ isOpen_lt hp'.continuous continuous_const).measurableSet.inter
        Metric.isOpen_ball.measurableSet
    have hI : (∫ y in K, Real.sqrt ‖gradVec u y‖) ≤
        Real.sqrt B * (∫ y in K, Real.sqrt (ε / bdryDepth Ω y)) := by
      rw [← integral_const_mul]
      refine integral_mono_ae hf (hint.const_mul _) ((ae_restrict_iff' hK).2
        (ae_of_all _ fun y hy => ?_))
      change Real.sqrt ‖gradVec u y‖ ≤ Real.sqrt B * Real.sqrt (ε / bdryDepth Ω y)
      rw [← Real.sqrt_mul hB]
      exact Real.sqrt_le_sqrt (hgrad y hy.1)
    let avg := (volume K).toReal⁻¹ * ∫ y in K, Real.sqrt ‖gradVec u y‖
    have havgnonneg : 0 ≤ avg := mul_nonneg (by positivity)
      (integral_nonneg fun _ => Real.sqrt_nonneg _)
    have havg' : avg ≤ Real.sqrt B * V := by
      dsimp only [avg]
      calc
        _ ≤ (volume K).toReal⁻¹ * (Real.sqrt B * ∫ y in K, Real.sqrt (ε / bdryDepth Ω y)) :=
          mul_le_mul_of_nonneg_left hI (by positivity)
        _ = Real.sqrt B * ((volume K).toReal⁻¹ *
            ∫ y in K, Real.sqrt (ε / bdryDepth Ω y)) := mul_left_comm ..
        _ ≤ _ := mul_le_mul_of_nonneg_left havg (Real.sqrt_nonneg _)
    have hsquare : avg ^ 2 ≤ B * V ^ 2 := by
      simpa only [mul_pow, Real.sq_sqrt hB] using pow_le_pow_left₀ havgnonneg havg' 2
    calc
      _ ≤ P * (avg ^ 2 + G) := hpoint x ⟨hx, Metric.mem_ball.2 (by rwa [hdist])⟩
      _ ≤ P * (B * V ^ 2 + G) :=
        mul_le_mul_of_nonneg_left (add_le_add hsquare le_rfl) hP.le
      _ ≤ C * (B + G) := by
        dsimp only [C]
        nlinarith only [mul_nonneg hP.le hB, mul_nonneg hP.le (mul_nonneg (sq_nonneg V) hG),
          hB, hG]
  · have hfar : ε / 2 ≤ bdryDepth Ω x := le_of_not_gt hnear
    have hdepth : 0 < bdryDepth Ω x := (by positivity : 0 < ε / 2).trans_le hfar
    have hx' : x ∈ Ω.interior := by
      rw [closure_eq_self_union_frontier] at hx
      refine hx.resolve_right fun h => ?_
      exact hdepth.ne' (Metric.infDist_zero_of_mem h)
    have hratio : ε / bdryDepth Ω x ≤ 2 := (div_le_iff₀ hdepth).2 (by linarith)
    have hC2 : 2 ≤ C := by dsimp [C]; nlinarith only [mul_nonneg hP.le (by positivity : 0 ≤ V ^ 2 + 1)]
    calc
      _ ≤ B * (ε / bdryDepth Ω x) := hgrad x hx'
      _ ≤ B * 2 := mul_le_mul_of_nonneg_left hratio hB
      _ ≤ C * (B + G) := by
        rw [mul_comm B]
        exact mul_le_mul hC2 (le_add_of_nonneg_right hG) hB hC.le


private theorem extendNormal (Ω : Domain d) :
    ∃ N : Point d → Point d, ContDiff ℝ ∞ N ∧ EqOn N Ω.normal (boundary Ω) := by
  obtain ⟨S, hS, hsub, hnormal⟩ := Ω.smoothNormal
  obtain ⟨W, hW, hbw, hWS⟩ := normal_exists_closure_subset isClosed_frontier hS hsub
  obtain ⟨ζ, hζ, _, hsupport, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hW isClosed_frontier hbw
  let N : Point d → Point d := fun x => ζ x • Ω.normal x
  refine ⟨N, contDiff_iff_contDiffAt.mpr fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ S
    · exact (hζ.contDiffAt.smul ((hnormal x hx).contDiffAt (hS.mem_nhds hx)))
    · have hx' : x ∈ (closure W)ᶜ := fun h => hx (hWS h)
      apply (contDiffAt_const (c := (0 : Point d))).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx'] with y hy
      have hy' : ζ y = 0 := by
        apply Function.notMem_support.mp
        rw [hsupport]
        exact fun hb => hy (subset_closure hb)
      exact by simp [N, hy']
  · simp [N, (hone x).mp hx]

private theorem rescaledJet {f : Field d m} (hf : ContDiff ℝ ∞ f) {ε : ℝ}
    (hε : 0 < ε) (j : ℕ) (x : Point d) :
    ε ^ j * ‖iteratedFDeriv ℝ j (fun y => f (ε⁻¹ • y)) x‖ ≤
      ‖iteratedFDeriv ℝ j f (ε⁻¹ • x)‖ := by
  let L : Point d →L[ℝ] Point d := ε⁻¹ • ContinuousLinearMap.id ℝ (Point d)
  have hLn : ‖L‖ ≤ ε⁻¹ := by
    dsimp [L]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
    exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
  change ε ^ j * ‖iteratedFDeriv ℝ j (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ j f (L x)‖
  rw [L.iteratedFDeriv_comp_right hf x (by simp)]
  calc
    _ ≤ ε ^ j * (‖iteratedFDeriv ℝ j f (L x)‖ * ‖L‖ ^ j) :=
      mul_le_mul_of_nonneg_left (by simpa using
        (ContinuousMultilinearMap.norm_compContinuousLinearMap_le
          (iteratedFDeriv ℝ j f (L x)) (fun _ : Fin j => L))) (by positivity)
    _ ≤ ε ^ j * (‖iteratedFDeriv ℝ j f (L x)‖ * ε⁻¹ ^ j) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hLn j) (norm_nonneg _)) (by positivity)
    _ = _ := by rw [inv_pow]; field_simp

private theorem boundedRemainderDatum
    (Ω : Domain d) {A : Coeff d m} {H : Tensor d m} {χ : Corrector d m}
    {Φ : FluxPotential d m} (hΦ : HasFluxPotential A H χ Φ) :
    ∃ G ≥ 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ k β, ∃ g : Field d m,
      SmoothNear (closure Ω.interior) g ∧
      EqOn g (TangentialDatum Ω (bdryNeumannPrimitive Φ ε k β)) (boundary Ω) ∧
      ScaledDerivBound (d + 6) ε (closure Ω.interior) G g := by
  classical
  obtain ⟨N, hN, hnormal⟩ := extendNormal Ω
  let K := closure Ω.interior
  let J := d + 6
  have hK : IsCompact K :=
    Metric.isCompact_iff_isClosed_bounded.2 ⟨isClosed_closure, Ω.bounded.closure⟩
  let a (i : Fin d) (x : Point d) := -N x i
  have ha i : ContDiff ℝ ∞ (a i) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hN).neg
  have hab (p : Fin d × Fin (J + 1)) :
      ∃ M ≥ 0, ∀ x ∈ K, ‖iteratedFDeriv ℝ (p.2 : ℕ) (a p.1) x‖ ≤ M := by
    have hcont := (ha p.1).continuous_iteratedFDeriv (m := (p.2 : ℕ)) (by simp)
    obtain ⟨B, hB⟩ := hK.bddAbove_image hcont.norm.continuousOn
    exact ⟨max B 0, le_max_right .., fun x hx =>
      (hB (mem_image_of_mem _ hx)).trans (le_max_left ..)⟩
  choose Ma hMa hab using hab
  let M₁ := ∑ p, Ma p
  have hM₁ : 0 ≤ M₁ := Finset.sum_nonneg fun p _ => hMa p
  have hboundA i j (hj : j ≤ J) x (hx : x ∈ K) :
      ‖iteratedFDeriv ℝ j (a i) x‖ ≤ M₁ := by
    let p : Fin d × Fin (J + 1) := (i, ⟨j, Nat.lt_succ_of_le hj⟩)
    exact (hab p x hx).trans (Finset.single_le_sum (fun q _ => hMa q) (Finset.mem_univ p))
  let b (i k : Fin d) (β : Fin m) := fluxDefect A H χ i k β
  have hb i k β : TorusSmooth (b i k β) := by
    have hD l := ((TorusSmoothData.proof d (Φ l i k β)
      ⟨(hΦ.1 l i k β).1, (hΦ.1 l i k β).2.1⟩).1 [l]).1
    have hf : b i k β = fun y => ∑ l, derivCoord l (Φ l i k β) y :=
      funext (hΦ.2 i k β)
    rw [hf]
    exact ⟨ContDiff.sum fun l _ => (hD l).1,
      fun x z => Finset.sum_congr rfl fun l _ => (hD l).2 x z⟩
  have hbb (p : (Fin d × Fin d × Fin m) × Fin (J + 1)) :
      ∃ M ≥ 0, ∀ x, ‖iteratedFDeriv ℝ (p.2 : ℕ) (b p.1.1 p.1.2.1 p.1.2.2) x‖ ≤ M :=
    BdryConormalCap.periodicDerivativeBound (hb ..).1 (hb ..).2 p.2
  choose Mb hMb hbb using hbb
  let M₂ := ∑ p, Mb p
  have hM₂ : 0 ≤ M₂ := Finset.sum_nonneg fun p _ => hMb p
  have hboundB i k β j (hj : j ≤ J) x :
      ‖iteratedFDeriv ℝ j (b i k β) x‖ ≤ M₂ := by
    let p : (Fin d × Fin d × Fin m) × Fin (J + 1) := (⟨i, k, β⟩, ⟨j, Nat.lt_succ_of_le hj⟩)
    exact (hbb p x).trans (Finset.single_le_sum (fun q _ => hMb q) (Finset.mem_univ p))
  refine ⟨(d : ℝ) * (2 ^ J * (M₁ * M₂)), by positivity, fun ε hε hε1 k β => ?_⟩
  let f (i : Fin d) : Field d m := fun x => b i k β (ε⁻¹ • x)
  let g : Field d m := fun x => ∑ i, a i x • f i x
  have hf i : ContDiff ℝ ∞ (f i) := (hb i k β).1.comp (contDiff_id.const_smul _)
  have hg : ContDiff ℝ ∞ g := ContDiff.sum fun i _ => (ha i).smul (hf i)
  refine ⟨g, ⟨univ, isOpen_univ, subset_univ _, hg.contDiffOn⟩, ?_, ?_⟩
  · intro x hx
    rw [(primitiveIdentity (Ω := Ω) hΦ hε k β).2 x]
    simp [g, a, f, b, hnormal hx, Finset.sum_neg_distrib]
  · intro j hj x hx
    have hterm (i : Fin d) : ε ^ j * ‖iteratedFDeriv ℝ j (fun y => a i y • f i y) x‖ ≤
        2 ^ J * (M₁ * M₂) := by
      have hsum (t : ℕ) (ht : t ∈ Finset.range (j + 1)) :
          ε ^ j * ((j.choose t : ℝ) * ‖iteratedFDeriv ℝ t (a i) x‖ *
            ‖iteratedFDeriv ℝ (j - t) (f i) x‖) ≤ (j.choose t : ℝ) * (M₁ * M₂) := by
        have ht' : t ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        have htJ : t ≤ J := ht'.trans hj
        have huJ : j - t ≤ J := (Nat.sub_le ..).trans hj
        have hja : ε ^ t * ‖iteratedFDeriv ℝ t (a i) x‖ ≤ M₁ :=
          (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hε.le hε1)).trans
            (hboundA i t htJ x hx)
        have hjb : ε ^ (j - t) * ‖iteratedFDeriv ℝ (j - t) (f i) x‖ ≤ M₂ :=
          (rescaledJet (hb i k β).1 hε _ x).trans (hboundB i k β _ huJ _)
        calc
          _ = (j.choose t : ℝ) * ((ε ^ t * ‖iteratedFDeriv ℝ t (a i) x‖) *
              (ε ^ (j - t) * ‖iteratedFDeriv ℝ (j - t) (f i) x‖)) := by
            nth_rw 1 [show j = t + (j - t) by omega]
            rw [pow_add]
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hja hjb (by positivity) hM₁)
            (Nat.cast_nonneg _)
      calc
        _ ≤ ε ^ j * ∑ t ∈ Finset.range (j + 1), (j.choose t : ℝ) *
            ‖iteratedFDeriv ℝ t (a i) x‖ * ‖iteratedFDeriv ℝ (j - t) (f i) x‖ :=
          mul_le_mul_of_nonneg_left
            (norm_iteratedFDeriv_smul_le (ha i) (hf i) x (by simp)) (by positivity)
        _ ≤ ∑ t ∈ Finset.range (j + 1), (j.choose t : ℝ) * (M₁ * M₂) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum hsum
        _ = 2 ^ j * (M₁ * M₂) := by
          rw [← Finset.sum_mul]
          norm_cast
          rw [Nat.sum_range_choose]
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj)
          (mul_nonneg hM₁ hM₂)
    change ε ^ j * ‖iteratedFDeriv ℝ j (fun y => ∑ i, a i y • f i y) x‖ ≤ _
    rw [iteratedFDeriv_fun_sum_apply (f := fun i y => a i y • f i y)
      (fun i _ => ((ha i).smul (hf i)).contDiffAt.of_le (by simp))]
    calc
      _ ≤ ε ^ j * ∑ i, ‖iteratedFDeriv ℝ j (fun y => a i y • f i y) x‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le ..) (by positivity)
      _ ≤ ∑ _ : Fin d, 2 ^ J * (M₁ * M₂) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => hterm i
      _ = _ := by simp [nsmul_eq_mul]


private theorem normFDerivLE (u : Field d m) (x : Point d) :
    ‖fderiv ℝ u x‖ ≤ ‖gradVec u x‖ := by
  let L := fderiv ℝ u x
  apply L.opNorm_le_bound (norm_nonneg _)
  intro v
  have hv : (∑ i, v i • basis i) = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, basis] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq (L v),
    EuclideanSpace.real_norm_sq_eq (gradVec u x), EuclideanSpace.real_norm_sq_eq v,
    Fintype.sum_prod_type_right, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro α _
  have hα : L v α = ∑ i, v i * L (basis i) α := by
    nth_rw 1 [← hv]
    simp [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
  rw [hα, mul_comm]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

private theorem valueOnClosure (Ω : Domain d) (hd : 2 ≤ d) (B K : ℝ)
    (hB : 0 ≤ B) (hK : 0 ≤ K) :
    ∃ C > 0, ∀ (ε : ℝ) (u : Field d m), 0 < ε → ε ≤ 1 →
      SmoothNear (closure Ω.interior) u →
      (∀ x ∈ closure Ω.interior, ‖gradVec u x‖ ≤ K) →
      (∀ x ∈ Ω.interior, ‖u x‖ ≤ B * ε * (1 + Real.log (2 + (bdryDepth Ω x)⁻¹))) →
      ∀ x ∈ closure Ω.interior, ‖u x‖ ≤ C * ε * bdryLog ε := by
  obtain ⟨c, hc⟩ := Ω.nonempty
  obtain ⟨s, hs, hEq, _⟩ := Ω.definingFunction
  have hopen : IsOpen Ω.interior := hEq ▸ isOpen_lt hs.continuous continuous_const
  obtain ⟨ρ, hρ, hρball⟩ := Metric.isOpen_iff.mp hopen c hc
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall c).mp Ω.bounded.closure
  have hR0 : 0 ≤ R := by simpa using hR (subset_closure hc)
  have hb : (boundary Ω).Nonempty := by
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    exact nonempty_frontier_iff.2 ⟨Ω.nonempty,
      fun h => NormedSpace.unbounded_univ ℝ (Point d) (h ▸ Ω.bounded)⟩
  let L := max 1 (2 / ρ)
  have hL : 1 ≤ L := le_max_left ..
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL
  let W := K * R + B * (1 + Real.log L)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨W / Real.log 2 + B + 1, by positivity, ?_⟩
  intro ε u hε hε1 hu hg hval x hx
  let t := ε / 2
  let y := (1 - t) • x + t • c
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have hy : y ∈ Ω.interior := by
    rw [← hopen.interior_eq]
    exact Ω.convex.combo_closure_interior_mem_interior hx
      (hopen.interior_eq.symm ▸ hc) (sub_nonneg.mpr ht1) ht (by ring)
  have hyball : Metric.ball y (t * ρ) ⊆ Ω.interior := by
    intro z hz
    let w := c + t⁻¹ • (z - y)
    have hwt : ‖w - c‖ = t⁻¹ * ‖z - y‖ := by
      rw [show w - c = t⁻¹ • (z - y) by dsimp [w]; abel, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    have hwc : w ∈ Ω.interior := hρball (Metric.mem_ball.2 (by
      rw [dist_eq_norm, hwt, ← div_eq_inv_mul, div_lt_iff₀ ht]
      simpa only [dist_eq_norm, mul_comm ρ] using Metric.mem_ball.1 hz))
    have hzy : (1 - t) • x + t • w = z := by
      dsimp only [w]
      rw [smul_add, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
      rw [← add_assoc]
      change y + (z - y) = z
      abel
    rw [← hzy, ← hopen.interior_eq]
    exact Ω.convex.combo_closure_interior_mem_interior hx
      (hopen.interior_eq.symm ▸ hwc) (sub_nonneg.mpr ht1) ht (by ring)
  have hdepth : t * ρ ≤ bdryDepth Ω y := by
    apply (Metric.le_infDist hb).2
    intro z hz
    by_contra! hh
    have hz' := hyball (Metric.mem_ball.2 (by simpa only [dist_comm] using hh))
    exact hz.2 (hopen.interior_eq.symm ▸ hz')
  have hδ : 0 < bdryDepth Ω y := (mul_pos ht hρ).trans_le hdepth
  have hinv : (bdryDepth Ω y)⁻¹ ≤ L * ε⁻¹ := by
    calc
      _ ≤ (t * ρ)⁻¹ := (inv_le_inv₀ hδ (mul_pos ht hρ)).2 hdepth
      _ = (2 / ρ) * ε⁻¹ := by dsimp [t]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
  have hlog : Real.log (2 + (bdryDepth Ω y)⁻¹) ≤ Real.log L + bdryLog ε := by
    rw [bdryLog, ← Real.log_mul hL0.ne' (by positivity : (2 + ε⁻¹ : ℝ) ≠ 0)]
    exact Real.log_le_log (by positivity) (by
      rw [mul_add]
      linarith [mul_le_mul_of_nonneg_right hL (by norm_num : (0 : ℝ) ≤ 2)])
  have hnorm : ‖x - y‖ ≤ ε * R := by
    have hclose : ‖x - c‖ ≤ R := Metric.mem_closedBall.1 (hR hx)
    have heq : x - y = t • (x - c) := by
      dsimp only [y]
      rw [smul_sub, sub_smul, one_smul]
      abel
    rw [heq, norm_smul, Real.norm_of_nonneg ht.le]
    exact mul_le_mul (by dsimp [t]; linarith) hclose (norm_nonneg _) hε.le
  obtain ⟨U, hU, hsub, hsmooth⟩ := hu
  have hdiff : ‖u x - u y‖ ≤ K * ‖x - y‖ :=
    Ω.convex.closure.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hsmooth.differentiableOn (by simp) z (hsub hz)).differentiableAt
        (hU.mem_nhds (hsub hz)))
      (fun z hz => (normFDerivLE u z).trans (hg z hz)) (subset_closure hy) hx
  have hLbound : Real.log 2 ≤ bdryLog ε :=
    Real.log_le_log (by norm_num) (le_add_of_nonneg_right (inv_nonneg.mpr hε.le))
  have hLε : 0 < bdryLog ε := hlog2.trans_le hLbound
  have hWbound : W ≤ (W / Real.log 2) * bdryLog ε := by
    calc
      _ = (W / Real.log 2) * Real.log 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hLbound (by positivity)
  calc
    ‖u x‖ ≤ ‖u y‖ + ‖u x - u y‖ := by
      have heq : u y + (u x - u y) = u x := by abel
      simpa only [heq] using norm_add_le (u y) (u x - u y)
    _ ≤ B * ε * (1 + (Real.log L + bdryLog ε)) + K * (ε * R) :=
      add_le_add ((hval y hy).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hlog) (by positivity)))
        (hdiff.trans (mul_le_mul_of_nonneg_left hnorm hK))
    _ = ε * (W + B * bdryLog ε) := by dsimp only [W]; ring
    _ ≤ ε * ((W / Real.log 2) * bdryLog ε + B * bdryLog ε) :=
      mul_le_mul_of_nonneg_left (add_le_add hWbound le_rfl) hε.le
    _ ≤ _ := by
      have h : 0 ≤ ε * bdryLog ε := by positivity
      nlinarith only [h]


/-- KLS L773–805 and SZ16 L701–757. Uses the weighted surface-kernel bound for the Dirichlet problem
and the conormal representation for the Neumann problem. The value is transferred from positive
depth along a segment inside the convex closure. -/
public theorem BdryNeumannRemainder.of_inputs
    (hloc : LocalSmoothEstimate.Stmt)
    (hlip : LipNeumannBoundary.Stmt)
    (hkernel : LipDirichletBoundary.Stmt) : BdryNeumannRemainder.Stmt := by
  intro d m Ω A ell χ H Φ hd hell hA hχ hΦ
  obtain ⟨L, hL, hLip⟩ := hlip Ω ell A hd hell hA
  obtain ⟨D, hD, hKernel⟩ := hkernel Ω ell A hd hell hA
  obtain ⟨M, hM, hprimitive⟩ := BdryNeumannRemainder.primitiveBound hΦ
  obtain ⟨G, hG, hdatum⟩ := boundedRemainderDatum Ω hΦ
  obtain ⟨P, hP, hgradient⟩ := BdryNeumannRemainder.gradientFromDepth
    (BdryConormalCap.of_inputs hloc) LocalCollarVolume.proof Ω A ell hd hell hA
  let B := L * (M * D)
  let V := L * M
  let J := P * (B + G)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  obtain ⟨W, hW, hvalue⟩ := valueOnClosure Ω hd V J hV hJ
  let C := max W (max J B)
  refine ⟨C, hW.trans_le (le_max_left ..), ?_⟩
  have hzero : SmoothNear (closure Ω.interior) (0 : Field d m) :=
    ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
  have hopen : IsOpen Ω.interior := by
    obtain ⟨s, hs, hEq, _⟩ := Ω.definingFunction
    exact hEq ▸ isOpen_lt hs.continuous continuous_const
  have hs : (boundary Ω).Nonempty := by
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    exact nonempty_frontier_iff.2 ⟨Ω.nonempty,
      fun h => NormedSpace.unbounded_univ ℝ (Point d) (h ▸ Ω.bounded)⟩
  intro ε U hε hε1 hU k β
  let u := bdryRemainder χ U ε k β
  let p := bdryNeumannPrimitive Φ ε k β
  obtain ⟨hps, hN⟩ := BdryNeumannRemainder.classical hε hA hχ hΦ hU k β
  have hN0 : ClassicalNeumann Ω (oscillating A ε) 0
      (TangentialDatum Ω p + 0) u := by simpa only [add_zero] using hN
  have hflux0 (i : Fin d) : flux (oscillating A ε) (0 : Field d m) i = 0 := by
    funext y
    ext α
    simp [flux, derivCoord, vec]
  have hDp : ClassicalDirichlet Ω (oscillating A ε) 0 0 := by
    refine ⟨hzero, ?_, fun _ _ => rfl⟩
    intro x _
    simp [ellipticOp, hflux0, derivCoord]
  obtain ⟨_, _, hK⟩ := hKernel ε 0 0 hε hDp
  obtain ⟨_, _, _, hNestimate⟩ := hLip ε p 0 u hε
    ⟨univ, isOpen_univ, subset_univ _, hps.contDiffOn⟩
    ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩ hN0
  have hp (z : Point d) : ‖p z‖ ≤ M * ε := hprimitive ε hε k β z
  have hpnorm : lpNorm p ⊤ (surface Ω) ≤ M * ε := by
    rw [← toReal_eLpNorm, eLpNorm_exponent_top hps.continuous.aestronglyMeasurable]
    simpa only [ENNReal.toReal_ofReal (mul_nonneg hM.le hε.le)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound
        (ae_of_all (surface Ω) hp))
  have hbound (x : Point d) (hx : x ∈ Ω.interior) :
      ‖gradVec u x‖ ≤ B * (ε / bdryDepth Ω x) ∧
        ‖u x‖ ≤ V * ε * (1 + Real.log (2 + (bdryDepth Ω x)⁻¹)) := by
    let δ := bdryDepth Ω x
    let w (y : Point d) := dist x y ^ (-(d : ℝ))
    have hδ : 0 < δ := (isClosed_frontier.notMem_iff_infDist_pos hs).1
      (fun hb => hb.2 (hopen.interior_eq.symm ▸ hx))
    obtain ⟨hkw, hkwb, _⟩ := hK x hx
    obtain ⟨hNeumGrad, hNeumValue⟩ := hNestimate x hx
    have hgradI : Integrable (fun y => w y * ‖p y‖) (surface Ω) ∧
        ‖gradVec u x‖ ≤ L * ∫ y, w y * ‖p y‖ ∂surface Ω := by
      obtain ⟨hint, _, hg⟩ := hNeumGrad 0
      exact ⟨by simpa only [sub_zero] using hint, by simpa [w] using hg⟩
    have hweighted : δ * (∫ y, w y * ‖p y‖ ∂surface Ω) ≤ (M * ε) * D := by
      rw [← integral_const_mul]
      calc
        _ ≤ ∫ y, (M * ε) * (δ * w y) ∂surface Ω := by
          apply integral_mono (hgradI.1.const_mul δ) (hkw.const_mul (M * ε))
          intro y
          change δ * (w y * ‖p y‖) ≤ (M * ε) * (δ * w y)
          rw [← mul_assoc δ, mul_comm (M * ε)]
          exact mul_le_mul_of_nonneg_left (hp y) (mul_nonneg hδ.le
            (Real.rpow_nonneg dist_nonneg _))
        _ ≤ _ := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left hkwb (by positivity)
    constructor
    · rw [← mul_div_assoc, le_div_iff₀ hδ]
      calc
        _ ≤ (L * ∫ y, w y * ‖p y‖ ∂surface Ω) * δ :=
          mul_le_mul_of_nonneg_right hgradI.2 hδ.le
        _ = L * (δ * ∫ y, w y * ‖p y‖ ∂surface Ω) := by ring
        _ ≤ L * ((M * ε) * D) := mul_le_mul_of_nonneg_left hweighted hL.le
        _ = _ := by dsimp only [B]; ring
    · have hv : ‖u x‖ ≤ L * lpNorm p ⊤ (surface Ω) *
          (1 + Real.log (2 + δ⁻¹)) := by
        simpa [lpNorm, δ, bdryDepth] using hNeumValue
      exact hv.trans (by
        change L * lpNorm p ⊤ (surface Ω) * (1 + Real.log (2 + δ⁻¹)) ≤
          V * ε * (1 + Real.log (2 + δ⁻¹))
        dsimp only [V]
        rw [mul_assoc L M ε]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpnorm hL.le)
          (by
            have := Real.log_nonneg (show 1 ≤ (2 + δ⁻¹ : ℝ) by linarith [inv_nonneg.mpr hδ.le])
            linarith))
  obtain ⟨g, hgs, hgb, hgj⟩ := hdatum ε hε hε1 k β
  have hg : ∀ x ∈ closure Ω.interior, ‖gradVec u x‖ ≤ J :=
    hgradient ε u g B G hε hε1 hB hG hN.1 hgs hN.2.1
      (fun x hx => (hN.2.2.1 x hx).trans (hgb hx).symm) hgj
      (fun x hx => (hbound x hx).1)
  have hv := hvalue ε u hε hε1 hN.1 hg (fun x hx => (hbound x hx).2)
  have hlog : 0 ≤ bdryLog ε :=
    Real.log_nonneg (by linarith [inv_nonneg.mpr hε.le])
  intro x hx
  exact ⟨(hv x hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) hε.le) hlog),
    (hg x hx).trans ((le_max_left J B).trans (le_max_right ..)),
    fun hxi => (hbound x hxi).1.trans (mul_le_mul_of_nonneg_right
      ((le_max_right J B).trans (le_max_right ..)) (div_nonneg hε.le Metric.infDist_nonneg))⟩

end BoundaryLayers
