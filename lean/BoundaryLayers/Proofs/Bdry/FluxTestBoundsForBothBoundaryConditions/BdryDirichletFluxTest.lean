/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Bdry.Expansion
public import BoundaryLayers.Statements.Bdry.Correctors
public import BoundaryLayers.Statements.Found.Poincare
import BoundaryLayers.Proofs.Bdry.FluxTestBoundsForBothBoundaryConditions.Calculus
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.Rescaling.Rescaling
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.Main
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! PROOF §5.1. The skew decomposition is SLN L1939–1962 and the depth
bound for the remainder is KLS L743–769. Compare the energy pairing
in SLN L10892–10926. -/

open MeasureTheory Set Filter
open scoped ContDiff

noncomputable section

namespace BoundaryLayers

open FluxTest

variable {d m : ℕ}

private theorem bulkIntegrable {Ω : Domain d} {f : Point d → ℝ}
    (hf : ContinuousOn f (closure Ω.interior)) : Integrable f (bulk Ω) :=
  (hf.integrableOn_compact (μ := volume) (compactBulk Ω)).mono_set subset_closure

private theorem dirichletParts (hdiv : DomainDivergence.Stmt)
    {Ω : Domain d} (hd : 2 ≤ d) (hc : InDomainClass Ω Ω.interior Ω.normal)
    (ho : IsOpen Ω.interior) {T : Set (Point d)} (hT : IsOpen T)
    (hΩT : closure Ω.interior ⊆ T)
    (G : Fin d → Field d m) (w : Field d m)
    (hG : ∀ i, ContDiffOn ℝ ∞ (G i) T) (hw : ContDiffOn ℝ ∞ w T)
    (hw₀ : EqOn w 0 (boundary Ω)) :
    (∫ x, ∑ i, inner ℝ (derivCoord i (G i) x) (w x) ∂bulk Ω) =
      -(∫ x, ∑ i, inner ℝ (G i x) (derivCoord i w x) ∂bulk Ω) := by
  let P : FluxField d 1 := fun x => vec fun i => inner ℝ (G i.1 x) (w x)
  let L : Value 1 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0
  let p : Point d → ℝ := fun x => ∑ i, inner ℝ (derivCoord i (G i) x) (w x)
  let q : Point d → ℝ := fun x => ∑ i, inner ℝ (G i x) (derivCoord i w x)
  have hp : Integrable p (bulk Ω) := bulkIntegrable <|
    (continuousOn_finsetSum _ fun i _ =>
      (smoothCoord hT (hG i) i).continuousOn.inner hw.continuousOn).mono hΩT
  have hq : Integrable q (bulk Ω) := bulkIntegrable <|
    (continuousOn_finsetSum _ fun i _ =>
      (hG i).continuousOn.inner (smoothCoord hT hw i).continuousOn).mono hΩT
  obtain ⟨hPint, _, hP⟩ := hdiv Ω Ω.interior Ω.normal hd hc P
    ⟨T, hT, hΩT, contDiffOn_euclidean.mpr fun i => (hG i.1).inner ℝ hw⟩
    (Or.inl Ω.bounded)
  have hsurface : (∫ x, normalFlux Ω.normal P x ∂domainSurface Ω.interior) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure (d - 1))
      isClosed_frontier.measurableSet] with x hx
    have hz : P x = 0 := by ext i; simp [P, vec, show w x = 0 from hw₀ hx]
    have hr (i : Fin d) : fluxRow P i x = 0 := by ext α; simp [fluxRow, hz, vec]
    simp [normalFlux, hr]
  have hPdiv : (∫ x, L (fluxDiv P x) ∂bulk Ω) = 0 := by
    change (∫ x in Ω.interior, L (fluxDiv P x)) = 0
    rw [L.integral_comp_comm hPint, hP.trans hsurface,
      map_zero]
  have hpoint (x : Point d) (hx : x ∈ Ω.interior) : L (fluxDiv P x) = p x + q x := by
    have hrow (i : Fin d) : fluxRow P i =
        fun y => vec (fun _ : Fin 1 => inner ℝ (G i y) (w y)) := rfl
    let embed : ℝ →L[ℝ] Value 1 :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight (vec fun _ : Fin 1 => 1)
    have hemb (r : ℝ) : embed r = vec (fun _ : Fin 1 => r) := by
      ext j
      change r * 1 = r
      exact mul_one r
    have hder (i : Fin d) : derivCoord i (fluxRow P i) x =
        embed (inner ℝ (derivCoord i (G i) x) (w x) +
          inner ℝ (G i x) (derivCoord i w x)) := by
      have hdG := ((hG i).contDiffAt (hT.mem_nhds (hΩT (subset_closure hx)))).differentiableAt
        (by simp)
      have hdw := (hw.contDiffAt (hT.mem_nhds (hΩT (subset_closure hx)))).differentiableAt
        (by simp)
      rw [hrow]
      simp_rw [← hemb]
      change fderiv ℝ (embed ∘ fun y => inner ℝ (G i y) (w y)) x (basis i) = _
      rw [(embed.hasFDerivAt.comp x ((hdG.inner ℝ hdw).hasFDerivAt)).fderiv]
      exact congrArg embed ((fderiv_inner_apply ℝ hdG hdw (basis i)).trans (add_comm _ _))
    have hL (r : ℝ) : L (embed r) = r := by rw [hemb]; rfl
    simp only [fluxDiv, hder, map_sum, hL, Finset.sum_add_distrib, p, q]
  have hzero := (integral_congr_ae ((bulkAE Ω ho).mono hpoint)).symm.trans hPdiv
  rw [integral_add hp hq] at hzero
  exact eq_neg_of_add_eq_zero_left hzero

private theorem periodicBound {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : ι → Point d → E)
    (hf : ∀ i, TorusSmooth (f i)) : ∃ M > 0, ∀ i x, ‖f i x‖ ≤ M := by
  classical
  have h (i : ι) : ∃ M ≥ 0, ∀ x, ‖f i x‖ ≤ M := by
    obtain ⟨M, hM, hb⟩ := (TorusSmoothData.proof d (f i) (hf i)).2 0
    exact ⟨M, hM, hb [] (by simp)⟩
  choose M hM hb using h
  refine ⟨1 + ∑ i, M i, add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => hM i), fun i x => (hb i x).trans ?_⟩
  exact (Finset.single_le_sum (fun j _ => hM j) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)

private theorem rescaleCoord (f : Point d → Value m) (hf : ContDiff ℝ ∞ f)
    {ε : ℝ} (hε : 0 < ε) (i : Fin d) (x : Point d) :
    derivCoord i (fun y => f (ε⁻¹ • y)) x = ε⁻¹ • derivCoord i f (ε⁻¹ • x) := by
  simpa [cellDerivs] using (CellRescale.proof d f hf ε 0 hε).2.1 [i] x

private theorem affineCellCoord {χ : Corrector d m} {ε : ℝ} (hε : 0 < ε)
    {k : Fin d} {β : Fin m} (hχ : ContDiff ℝ ∞ (χ k β)) (i : Fin d) (x : Point d) :
    derivCoord i (affineCell χ ε k β) x =
      derivCoord i (fun y => affine k β y + χ k β y) (ε⁻¹ • x) := by
  let L : Point d →L[ℝ] Value m :=
    (PiLp.proj 2 (fun _ : Fin d => ℝ) k).smulRight (basis β)
  have ha : affine k β = L := rfl
  have hD : ∀ y, DifferentiableAt ℝ (fun z => χ k β (ε⁻¹ • z)) y :=
    (hχ.comp (contDiff_id.const_smul _)).differentiable (by simp)
  have hf :
      derivCoord i (fun y => ε • χ k β (ε⁻¹ • y)) x =
        ε • derivCoord i (fun y => χ k β (ε⁻¹ • y)) x :=
    congrArg (fun D : Point d →L[ℝ] Value m => D (basis i))
      (((hD x).hasFDerivAt.const_smul ε).fderiv)
  have hadd (f : Point d → Value m) (z : Point d) (hf : DifferentiableAt ℝ f z) :
      derivCoord i (fun y => affine k β y + f y) z = L (basis i) + derivCoord i f z := by
    rw [ha, derivCoord]
    change fderiv ℝ ((L : Point d → Value m) + f) z (basis i) = _
    rw [fderiv_add L.differentiableAt hf, L.fderiv]
    rfl
  change derivCoord i (fun y => affine k β y + ε • χ k β (ε⁻¹ • y)) x = _
  rw [hadd (fun y => ε • χ k β (ε⁻¹ • y)) _ ((hD x).const_smul ε),
    hadd _ _ (hχ.differentiable (by simp) _),
    hf, rescaleCoord _ hχ hε, smul_smul, mul_inv_cancel₀ hε.ne', one_smul]

private theorem splitFlux {T : Set (Point d)} {A : Coeff d m} {H : Tensor d m}
    {χ U : Corrector d m} {Φ : FluxPotential d m} {ε : ℝ}
    (hΦ : HasFluxPotential A H χ Φ) (hε : 0 < ε) {k : Fin d} {β : Fin m}
    (hχ : ContDiff ℝ ∞ (χ k β)) (hT : IsOpen T) (hu : ContDiffOn ℝ ∞ (U k β) T)
    {x : Point d} (hx : x ∈ T) (i : Fin d) :
    fluxRow (bdryFluxDefect A H U ε k β) i x =
      ε • (∑ l, derivCoord l (fun y => Φ l i k β (ε⁻¹ • y)) x) +
      fluxRow (actOnGradient (oscillating A ε) (gradVec (bdryRemainder χ U ε k β))) i x := by
  have hC : ContDiff ℝ ∞ (affineCell χ ε k β) := by
    unfold affineCell affine
    exact ((contDiff_euclidean.mp (contDiff_id : ContDiff ℝ ∞ (id : Point d → Point d))) k).smul
      contDiff_const |>.add ((hχ.comp (contDiff_id.const_smul _)).const_smul ε)
  have hY (j : Fin d) : derivCoord j (U k β) x =
      derivCoord j (bdryRemainder χ U ε k β) x +
      derivCoord j (fun y => affine k β y + χ k β y) (ε⁻¹ • x) := by
    have huD := (hu.contDiffAt (hT.mem_nhds hx)).differentiableAt (by simp)
    have hh := congrArg (fun D : Point d →L[ℝ] Value m => D (basis j))
      (fderiv_sub huD (hC.differentiable (by simp) x))
    change derivCoord j (bdryRemainder χ U ε k β) x =
      derivCoord j (U k β) x - derivCoord j (affineCell χ ε k β) x at hh
    rw [hh, ← affineCellCoord hε hχ, sub_add_cancel]
  have hb : ε • (∑ l, derivCoord l (fun y => Φ l i k β (ε⁻¹ • y)) x) =
      fluxDefect A H χ i k β (ε⁻¹ • x) := by
    simp_rw [rescaleCoord _ (hΦ.1 _ _ _ _).1 hε]
    rw [← Finset.smul_sum, smul_smul, mul_inv_cancel₀ hε.ne', one_smul, hΦ.2]
  rw [hb]
  ext α
  change (∑ j, ∑ γ, A (ε⁻¹ • x) i j α γ * derivCoord j (U k β) x γ) -
      H i k α β = ((fluxDefect A H χ i k β (ε⁻¹ • x)) α) +
      ∑ j, ∑ γ, A (ε⁻¹ • x) i j α γ * derivCoord j (bdryRemainder χ U ε k β) x γ
  simp only [fluxDefect, flux, vec, PiLp.sub_apply, hY, PiLp.add_apply,
    mul_add, Finset.sum_add_distrib]
  ring

private theorem rowCoeffBound {A : Coeff d m} {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ x i j α β, ‖A x i j α β‖ ≤ M)
    (ε : ℝ) (G : FluxField d m) (i : Fin d) (x : Point d) :
    ‖fluxRow (actOnGradient (oscillating A ε) G) i x‖ ≤
      ((m : ℝ) * d * m * M) * ‖G x‖ := by
  let z := fluxRow (actOnGradient (oscillating A ε) G) i x
  have hz : z = ∑ α : Fin m, PiLp.single 2 α (z α) := by
    classical
    ext α
    change z α = PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) α (∑ γ : Fin m, PiLp.single 2 γ (z γ))
    rw [map_sum, Finset.sum_eq_single α]
    · simp
    · intro γ _ hγ
      simp [hγ]
    · simp
  have ha (α : Fin m) : ‖z α‖ ≤ (d : ℝ) * m * (M * ‖G x‖) := by
    change ‖∑ j, ∑ β, A (ε⁻¹ • x) i j α β * G x (j, β)‖ ≤ _
    calc
      _ ≤ ∑ j, ∑ β, ‖A (ε⁻¹ • x) i j α β * G x (j, β)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _)
      _ ≤ ∑ _j : Fin d, ∑ _β : Fin m, M * ‖G x‖ := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun β _ => ?_
        rw [norm_mul]
        exact mul_le_mul (hA _ _ _ _ _) (PiLp.norm_apply_le (G x) (j, β)) (norm_nonneg _) hM
      _ = _ := by simp; ring
  calc
    ‖z‖ ≤ ∑ α : Fin m, ‖z α‖ := by
      conv_lhs => rw [hz]
      simpa only [PiLp.norm_single] using norm_sum_le Finset.univ (fun α : Fin m =>
        PiLp.single 2 α (z α))
    _ ≤ ∑ _α : Fin m, (d : ℝ) * m * (M * ‖G x‖) :=
      Finset.sum_le_sum fun α _ => ha α
    _ = _ := by simp; ring

private theorem coordSMul {a : Point d → ℝ} {v : Field d m} {x : Point d}
    (ha : DifferentiableAt ℝ a x) (hv : DifferentiableAt ℝ v x) (i : Fin d) :
    derivCoord i (fun y => a y • v y) x =
      a x • derivCoord i v x + derivCoord i a x • v x := by
  change fderiv ℝ (fun y => a y • v y) x (basis i) = _
  rw [fderiv_fun_smul ha hv]
  rfl

private theorem periodicPair (hdiv : DomainDivergence.Stmt)
    {Ω : Domain d} (hd : 2 ≤ d) (hc : InDomainClass Ω Ω.interior Ω.normal)
    (ho : IsOpen Ω.interior) {T : Set (Point d)} (hT : IsOpen T)
    (hΩT : closure Ω.interior ⊆ T)
    {P : Fin d → Fin d → Field d m} (hP : ∀ l i, ContDiffOn ℝ ∞ (P l i) T)
    (hskew : ∀ l i, P l i = -P i l)
    {a : Point d → ℝ} {v : Field d m}
    (ha : ContDiffOn ℝ ∞ a T) (hv : ContDiffOn ℝ ∞ v T)
    (hv₀ : EqOn v 0 (boundary Ω)) :
    (∫ x, ∑ i, derivCoord i a x * inner ℝ (∑ l, derivCoord l (P l i) x) (v x) ∂bulk Ω) =
      -(∫ x, ∑ i, ∑ l, derivCoord i a x * inner ℝ (P l i x) (derivCoord l v x) ∂bulk Ω) := by
  let w (i : Fin d) : Field d m := fun x => derivCoord i a x • v x
  let p (i : Fin d) : Point d → ℝ := fun x =>
    ∑ l, inner ℝ (derivCoord l (P l i) x) (w i x)
  let q (i : Fin d) : Point d → ℝ := fun x =>
    ∑ l, inner ℝ (P l i x) (derivCoord l (w i) x)
  have hw (i : Fin d) : ContDiffOn ℝ ∞ (w i) T := (smoothCoord hT ha i).smul hv
  have hp (i : Fin d) : Integrable (p i) (bulk Ω) := bulkIntegrable <|
    (continuousOn_finsetSum _ fun l _ => (smoothCoord hT (hP l i) l).continuousOn.inner
      (hw i).continuousOn).mono hΩT
  have hq (i : Fin d) : Integrable (q i) (bulk Ω) := bulkIntegrable <|
    (continuousOn_finsetSum _ fun l _ => (hP l i).continuousOn.inner
      (smoothCoord hT (hw i) l).continuousOn).mono hΩT
  have hparts (i : Fin d) :
      (∫ x, p i x ∂bulk Ω) = -(∫ x, q i x ∂bulk Ω) :=
    dirichletParts hdiv hd hc ho hT hΩT (fun l => P l i) (w i) (fun l => hP l i)
      (hw i) (fun x hx => by simp [w, show v x = 0 from hv₀ hx])
  have hleft (x : Point d) :
      (∑ i, derivCoord i a x * inner ℝ (∑ l, derivCoord l (P l i) x) (v x)) =
      ∑ i, p i x := by simp [p, w, sum_inner, real_inner_smul_right, Finset.mul_sum]
  have hright (x : Point d) (hx : x ∈ Ω.interior) : (∑ i, q i x) =
      ∑ i, ∑ l, derivCoord i a x * inner ℝ (P l i x) (derivCoord l v x) := by
    have hxT := hΩT (subset_closure hx)
    have hder (i l : Fin d) : derivCoord l (w i) x =
        derivCoord i a x • derivCoord l v x + derivCoord l (derivCoord i a) x • v x :=
      coordSMul (((smoothCoord hT ha i).contDiffAt (hT.mem_nhds hxT)).differentiableAt
        (by simp)) ((hv.contDiffAt (hT.mem_nhds hxT)).differentiableAt (by simp)) l
    have hcancel := skewCancel (fun l i => P l i x)
      (fun l i => derivCoord l (derivCoord i a) x • v x)
      (fun l i => congrFun (hskew l i) x)
      (fun l i => by rw [mixedCoord hT ha hxT l i])
    simp only [q, hder, inner_add_right, real_inner_smul_right, Finset.sum_add_distrib]
    simp only [real_inner_smul_right] at hcancel
    rw [hcancel, add_zero]
  have heq : (∫ x, ∑ i, p i x ∂bulk Ω) = -(∫ x, ∑ i, q i x ∂bulk Ω) := by
    rw [integral_finsetSum _ (fun i _ => hp i), integral_finsetSum _ (fun i _ => hq i),
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => hparts i
  simp_rw [hleft]
  rw [← integral_congr_ae ((bulkAE Ω ho).mono hright)]
  exact heq

/-- The Dirichlet flux estimate of PROOF §5.1 from skew cancellation and Hardy. -/
public theorem BdryDirichletFluxTest.of_inputs (hrem : BdryDirichletRemainder.Stmt)
    (hhardy : DomainHardy.Stmt) : BdryDirichletFluxTest.Stmt := by
  intro d m Ω A ell χ H Φ hd hell hA hχ hΦ
  have hc : InDomainClass Ω Ω.interior Ω.normal :=
    Or.inl ⟨1, le_rfl, 0, by simp [dilatedDomain], by simp; exact fun _ _ => rfl⟩
  obtain ⟨ho, _, _, hfront, _⟩ := DomainClassBasic.proof Ω Ω.interior Ω.normal hd hc
  have hbd : (boundary Ω).Nonempty := by
    let : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    exact hfront fun he => NormedSpace.unbounded_univ ℝ (Point d) (he ▸ Ω.bounded)
  obtain ⟨Y, hY, hy⟩ := hrem Ω A ell χ H hd hell hA hχ
  obtain ⟨D, hD, hhard⟩ := hhardy Ω hd
  let coeff (p : Fin d × Fin d × Fin m × Fin m) : Point d → ℝ :=
    fun x => A x p.1 p.2.1 p.2.2.1 p.2.2.2
  obtain ⟨M, hM, hcoeff⟩ := periodicBound coeff (fun p =>
    ⟨hA.2 _ _ _ _, fun x z => congrFun (congrFun (congrFun (congrFun (hA.1 x z) _) _) _) _⟩)
  let pot (p : Fin d × Fin d × Fin d × Fin m) := Φ p.1 p.2.1 p.2.2.1 p.2.2.2
  obtain ⟨Q, hQ, hpot⟩ := periodicBound pot (fun p => ⟨(hΦ.1 _ _ _ _).1, (hΦ.1 _ _ _ _).2.1⟩)
  let K := (m : ℝ) * d * m * M
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  refine ⟨(d : ℝ) ^ 2 * Q + d * K * Y * D, by positivity, ?_⟩
  intro ε U hε hε₁ hU k β a v ha hv hv₀
  obtain ⟨⟨W, hW, hΩW, huW⟩, hpde, _⟩ := hU k β
  obtain ⟨F, hF, hΩF, haF⟩ := ha
  obtain ⟨V, hV, hΩV, hvV⟩ := hv
  let T := W ∩ (F ∩ V)
  have hT : IsOpen T := hW.inter (hF.inter hV)
  have hΩT : closure Ω.interior ⊆ T := fun x hx => ⟨hΩW hx, hΩF hx, hΩV hx⟩
  have hau : ContDiffOn ℝ ∞ a T := haF.mono fun _ hx => hx.2.1
  have hvu : ContDiffOn ℝ ∞ v T := hvV.mono fun _ hx => hx.2.2
  have huu : ContDiffOn ℝ ∞ (U k β) T := huW.mono fun _ hx => hx.1
  let B := bdryFluxDefect A H U ε k β
  have hB := defectOn A H (U k β) ε k β hA hT huu
  have hrow (i : Fin d) : ContDiffOn ℝ ∞ (fluxRow B i) T :=
    contDiffOn_euclidean.mpr fun α => (contDiffOn_euclidean.mp hB) (i, α)
  have hBdiv : EqOn (fluxDiv B) 0 Ω.interior := defectDiv hA ⟨W, hW, hΩW, huW⟩ hpde
  let P (l i : Fin d) : Field d m := fun x => Φ l i k β (ε⁻¹ • x)
  have hP (l i : Fin d) : ContDiffOn ℝ ∞ (P l i) T :=
    ((hΦ.1 l i k β).1.comp (contDiff_id.const_smul _)).contDiffOn
  have hskew (l i : Fin d) : P l i = -P i l := funext fun x =>
    congrFun (hΦ.1 l i k β).2.2.2.2 (ε⁻¹ • x)
  have hPbound (l i : Fin d) (x : Point d) : ‖P l i x‖ ≤ Q := hpot (l, i, k, β) _
  obtain ⟨hgv, hvdepth⟩ := hhard v ⟨V, hV, hΩV, hvV⟩ hv₀
  have ha₂ : MemLp (fderiv ℝ a) 2 (bulk Ω) :=
    bulkMemLp (((hau.fderiv_of_isOpen hT (m := ∞) (by simp)).continuousOn).mono hΩT)
  let I : Point d → ℝ := fun x => a x * inner ℝ (B x) (gradVec v x)
  let J : Point d → ℝ := fun x =>
    ∑ i, derivCoord i a x * inner ℝ (fluxRow B i x) (v x)
  let p : Point d → ℝ := fun x =>
    ∑ i, derivCoord i a x * inner ℝ (∑ l, derivCoord l (P l i) x) (v x)
  let q : Point d → ℝ := fun x =>
    ∑ i, ∑ l, derivCoord i a x * inner ℝ (P l i x) (derivCoord l v x)
  have hI : Integrable I (bulk Ω) := by
    have hg : ContDiffOn ℝ ∞ (gradVec v) T :=
      contDiffOn_euclidean.mpr fun i => (contDiffOn_euclidean.mp (smoothCoord hT hvu i.1)) i.2
    exact bulkIntegrable (hau.continuousOn.mul (hB.continuousOn.inner hg.continuousOn) |>.mono hΩT)
  have hJ : Integrable J (bulk Ω) := bulkIntegrable <|
    (continuousOn_finsetSum _ fun i _ => (smoothCoord hT hau i).continuousOn.mul
      ((hrow i).continuousOn.inner hvu.continuousOn)).mono hΩT
  have hp : Integrable p (bulk Ω) := bulkIntegrable <|
    (continuousOn_finsetSum _ fun i _ => (smoothCoord hT hau i).continuousOn.mul
      ((continuousOn_finsetSum _ fun l _ => (smoothCoord hT (hP l i) l).continuousOn).inner
        hvu.continuousOn)).mono hΩT
  have hIJ : (∫ x, I x ∂bulk Ω) = -(∫ x, J x ∂bulk Ω) := by
    have h := dirichletParts DomainDivergence.proof hd hc ho hT hΩT (fluxRow B) (fun x => a x • v x)
      hrow (hau.smul hvu) (fun x hx => by simp [show v x = 0 from hv₀ hx])
    have hzero : (∫ x, ∑ i, inner ℝ (derivCoord i (fluxRow B i) x) (a x • v x) ∂bulk Ω) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [bulkAE Ω ho] with x hx
      rw [← sum_inner]
      change inner ℝ (fluxDiv B x) (a x • v x) = 0
      rw [show fluxDiv B x = 0 from hBdiv hx, inner_zero_left]
    have hr : (∫ x, ∑ i, inner ℝ (fluxRow B i x)
        (derivCoord i (fun y => a y • v y) x) ∂bulk Ω) = ∫ x, I x + J x ∂bulk Ω := by
      apply integral_congr_ae
      filter_upwards [bulkAE Ω ho] with x hx
      have hxa := (hau.contDiffAt (hT.mem_nhds (hΩT (subset_closure hx)))).differentiableAt (by simp)
      have hxv := (hvu.contDiffAt (hT.mem_nhds (hΩT (subset_closure hx)))).differentiableAt (by simp)
      simp only [coordSMul hxa hxv, inner_add_right, real_inner_smul_right,
        Finset.sum_add_distrib, I, J, innerRows, rowGrad, Finset.mul_sum]
    rw [hzero, hr, integral_add hI hJ] at h
    linarith
  have hpq : (∫ x, p x ∂bulk Ω) = -(∫ x, q x ∂bulk Ω) :=
    periodicPair DomainDivergence.proof hd hc ho hT hΩT hP hskew hau hvu hv₀
  let R : Point d → ℝ := fun x => J x - ε * p x
  have hR : Integrable R (bulk Ω) := hJ.sub (hp.const_mul ε)
  have hqbound : |∫ x, q x ∂bulk Ω| ≤
      ((d : ℝ) ^ 2 * Q) * normLp 2 (bulk Ω) (fderiv ℝ a) *
        normLp 2 (bulk Ω) (gradVec v) := by
    have hqmeas : AEStronglyMeasurable q (bulk Ω) :=
      (bulkIntegrable ((continuousOn_finsetSum _ fun i _ =>
        continuousOn_finsetSum _ fun l _ => (smoothCoord hT hau i).continuousOn.mul
          ((hP l i).continuousOn.inner (smoothCoord hT hvu l).continuousOn)).mono hΩT)).aestronglyMeasurable
    refine (integralBound ha₂ hgv hqmeas (by positivity) ((bulkAE Ω ho).mono fun x _ => ?_)).2
    calc
      ‖q x‖ ≤ ∑ i, ∑ l, ‖derivCoord i a x * inner ℝ (P l i x) (derivCoord l v x)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
      _ ≤ ∑ _i : Fin d, ∑ _l : Fin d, Q * (‖fderiv ℝ a x‖ * ‖gradVec v x‖) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => ?_
        rw [norm_mul]
        have hg : ‖derivCoord l v x‖ ≤ ‖gradVec v x‖ := by rw [← rowGrad]; exact normRow _ _ _
        calc
          _ ≤ ‖fderiv ℝ a x‖ * (Q * ‖gradVec v x‖) :=
            mul_le_mul (normCoord _ _ _) ((norm_inner_le_norm _ _).trans
              (mul_le_mul (hPbound l i x) hg (norm_nonneg _) hQ.le))
              (norm_nonneg _) (norm_nonneg _)
          _ = _ := by ring
      _ = _ := by simp; ring
  have hRbound : |∫ x, R x ∂bulk Ω| ≤
      ((d : ℝ) * K * Y * D) * ε * normLp 2 (bulk Ω) (fderiv ℝ a) *
        normLp 2 (bulk Ω) (gradVec v) := by
    let Z : Field d m := fun x => (bdryDepth Ω x)⁻¹ • v x
    let G := actOnGradient (oscillating A ε) (gradVec (bdryRemainder χ U ε k β))
    have hz : MemLp Z 2 (bulk Ω) := by simpa [exponent, Z, bdryDepth] using hvdepth.1
    have hnorm : normLp 2 (bulk Ω) Z ≤ D * normLp 2 (bulk Ω) (gradVec v) := hvdepth.2
    have hpoint (x : Point d) (hx : x ∈ Ω.interior) :
        R x = ∑ i, derivCoord i a x * inner ℝ (fluxRow G i x) (v x) := by
      have he (i : Fin d) : fluxRow B i x =
          ε • (∑ l, derivCoord l (P l i) x) + fluxRow G i x :=
        splitFlux hΦ hε (hχ k β).1 hT huu (hΩT (subset_closure hx)) i
      change (∑ i, derivCoord i a x * inner ℝ (fluxRow B i x) (v x)) - ε * p x = _
      simp only [he, inner_add_left, real_inner_smul_left, mul_add, Finset.sum_add_distrib]
      have hm : (∑ i, derivCoord i a x * (ε * inner ℝ (∑ l, derivCoord l (P l i) x) (v x))) =
          ε * p x := by
        simp only [p, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hm]
      ring
    have hb (x : Point d) (hx : x ∈ Ω.interior) :
        ‖R x‖ ≤ ((d : ℝ) * K * Y * ε) * (‖fderiv ℝ a x‖ * ‖Z x‖) := by
      have hdepth : 0 < bdryDepth Ω x :=
        (isClosed_frontier.notMem_iff_infDist_pos hbd).mp (by
          rw [frontier, ho.interior_eq]
          exact fun h => h.2 hx)
      have hygrad := (hy ε U hε hε₁ hU k β x (subset_closure hx)).2.2 hx
      have hG (i : Fin d) : ‖fluxRow G i x‖ ≤ K * (Y * (ε / bdryDepth Ω x)) :=
        (rowCoeffBound hM.le (fun y i j α β => hcoeff (i, j, α, β) y) ε _ i x).trans
          (mul_le_mul_of_nonneg_left hygrad hK)
      have hvnorm : ‖Z x‖ = (bdryDepth Ω x)⁻¹ * ‖v x‖ := by
        simp [Z, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdepth.le)]
      rw [hpoint x hx]
      calc
        _ ≤ ∑ i, ‖derivCoord i a x * inner ℝ (fluxRow G i x) (v x)‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin d, (K * Y * ε) * (‖fderiv ℝ a x‖ * ‖Z x‖) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_mul, hvnorm]
          calc
            _ ≤ ‖fderiv ℝ a x‖ * (K * (Y * (ε / bdryDepth Ω x)) * ‖v x‖) :=
              mul_le_mul (normCoord _ _ _) ((norm_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_right (hG i) (norm_nonneg _)))
                (norm_nonneg _) (norm_nonneg _)
            _ = _ := by rw [div_eq_mul_inv]; ring
        _ = _ := by simp; ring
    exact (integralBound ha₂ hz hR.aestronglyMeasurable (by positivity)
      ((bulkAE Ω ho).mono hb)).2.trans <| by
        convert mul_le_mul_of_nonneg_left hnorm
          (show 0 ≤ (d : ℝ) * K * Y * ε * normLp 2 (bulk Ω) (fderiv ℝ a) by
            exact mul_nonneg (by positivity) lpNorm_nonneg) using 1
        ring
  have hdecomp : (∫ x, I x ∂bulk Ω) =
      ε * (∫ x, q x ∂bulk Ω) - ∫ x, R x ∂bulk Ω := by
    have hr : (∫ x, R x ∂bulk Ω) = (∫ x, J x ∂bulk Ω) - ε * ∫ x, p x ∂bulk Ω := by
      change (∫ x, J x - ε * p x ∂bulk Ω) = _
      rw [integral_sub hJ (hp.const_mul ε), integral_const_mul]
    rw [hr, hpq, hIJ]
    ring
  refine ⟨hI, ?_⟩
  change |∫ x, I x ∂bulk Ω| ≤ _
  rw [hdecomp]
  calc
    _ ≤ ε * |∫ x, q x ∂bulk Ω| + |∫ x, R x ∂bulk Ω| := by
      simpa [abs_mul, abs_of_pos hε] using abs_sub_le (ε * ∫ x, q x ∂bulk Ω) 0
        (∫ x, R x ∂bulk Ω)
    _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left hqbound hε.le) hRbound).trans_eq (by ring)

end BoundaryLayers
