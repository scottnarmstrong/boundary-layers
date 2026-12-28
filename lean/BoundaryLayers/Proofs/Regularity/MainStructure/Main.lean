/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.MainStructure.Structure
public import BoundaryLayers.Statements.Regularity.Charts
public import BoundaryLayers.Statements.Regularity.Spaces
import BoundaryLayers.Proofs.Regularity.Charts.Main
import BoundaryLayers.Proofs.Regularity.SpacesSharp.Sharp
import BoundaryLayers.Proofs.Regularity.SpacesBesov.Lipschitz
import BoundaryLayers.Proofs.Regularity.SpacesBesov.Series
import BoundaryLayers.Proofs.Regularity.SpacesBesov.Jumps
import BoundaryLayers.Proofs.Regularity.SpacesSobolev.Space
import BoundaryLayers.Proofs.Lift.Reconstruction.Reconstruction
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import all BoundaryLayers.Proofs.Lift.EnergyCore.EnergyCore

/-! Boundary regularity and sharpness. -/

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology RealInnerProductSpace

noncomputable section

namespace BoundaryLayers

private abbrev DataPredicate (ι : Type) [Fintype ι] (D m : ℕ) :=
  Domain (D + 1) → Coeff (D + 1) m → Tensor (D + 1) m → Corrector (D + 1) m →
    BoundaryInput (D + 1) ι → (Point (D + 1) → Vec ι) → Prop

private theorem exists_frame (D : ℕ) :
    ∃ e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1), IsFrame e := by
  classical
  have frame (k : Fin (D + 1) → ℤ) :
      ∃ e : Point D →ₗᵢ[ℝ] Point (D + 1), ∀ y, inner ℝ (direction k) (e y) = 0 := by
    let ν := if direction k = 0 then basis 0 else direction k
    have hν : ν ≠ 0 := by
      by_cases hk : direction k = 0
      · simp [ν, hk, basis]
      · simp [ν, hk]
    let S := (ℝ ∙ ν)ᗮ
    have : Fact (Module.finrank ℝ (Point (D + 1)) = D + 1) := ⟨by simp⟩
    have hS : Module.finrank ℝ S = D := Submodule.finrank_orthogonal_span_singleton hν
    let b := (stdOrthonormalBasis ℝ S).reindex (finCongr hS)
    refine ⟨S.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry, fun y => ?_⟩
    by_cases hk : direction k = 0
    · simp [hk]
    · have hh : ∀ x ∈ ℝ ∙ ν, inner ℝ x (b.repr.symm y : Point (D + 1)) = 0 :=
        (Submodule.mem_orthogonal _ _).mp (b.repr.symm y).property
      simpa [ν, hk] using hh ν (Submodule.mem_span_singleton_self ν)
  choose e he using frame
  exact ⟨e, he⟩

-- Apply the chart equivalence to the indicator of the complement of the chart image.
private theorem chart_image_mem_nhds {D : ℕ} {Ω : Domain (D + 1)}
    (hD : 1 ≤ D) (h4 : RegCharts.Stmt) {U : Set (Point D)} {ψ : Point D → Point (D + 1)}
    (hψ : BoundaryChart Ω U ψ) {y : Point D} (hy : y ∈ U) :
    ψ '' U ∈ 𝓝[boundary Ω] (ψ y) := by
  classical
  let f (x : Point (D + 1)) : ℝ := if x ∈ ψ '' U then 0 else 1
  have hU : ∀ᶠ z in 𝓝 y, z ∈ U := hψ.isOpen.mem_nhds hy
  have hZero : f ∘ ψ =ᶠ[𝓝 y] fun _ => 0 :=
    hU.mono fun z hz =>
      ite_eq_left (mem_image_of_mem ψ hz)
  have hdf : DifferentiableAt ℝ (f ∘ ψ) y := (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hZero
  have hcf := ((h4 D Ω hD).2.1 ℝ U ψ f hψ y hy).mp hdf |>.continuousWithinAt
  have hh : f (ψ y) = 0 := ite_eq_left (mem_image_of_mem ψ hy)
  have hn : f ⁻¹' Iio 1 ∈ 𝓝[boundary Ω] (ψ y) :=
    hcf.tendsto (Iio_mem_nhds (by simp [hh]))
  refine mem_of_superset hn fun x hx => ?_
  change f x < 1 at hx
  by_contra hx'
  rw [show f x = 1 from ite_eq_right hx'] at hx
  exact (lt_irrefl _ hx)

private theorem continuousOn_of_chart {D : ℕ} {ι : Type} [Fintype ι]
    (hD : 1 ≤ D) (h4 : RegCharts.Stmt) {Ω : Domain (D + 1)} {v : Point (D + 1) → Vec ι}
    (hv : ∀ (U : Set (Point D)) (ψ : Point D → Point (D + 1)), BoundaryChart Ω U ψ → ∀ y ∈ U, ContinuousAt (v ∘ ψ) y) :
    ContinuousOn v (boundary Ω) := by
  intro x hx
  obtain ⟨U, ψ, hψ, y, hy, rfl⟩ := (h4 D Ω hD).1 x hx
  refine tendsto_def.mpr fun s hs => ?_
  obtain ⟨W, hWs, hW, hyW⟩ := mem_nhds_iff.mp (hv U ψ hψ y hy hs)
  have hChart : BoundaryChart Ω (U ∩ W) ψ :=
    ⟨hψ.isOpen.inter hW, hψ.smooth.mono inter_subset_left,
      fun z hz => hψ.mapsTo z hz.1, hψ.injOn.mono inter_subset_left,
      fun z hz => hψ.immersion z hz.1⟩
  refine mem_of_superset (chart_image_mem_nhds hD h4 hChart ⟨hy, hyW⟩) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact hWs hz.2

private theorem kernel_continuous {D : ℕ} {ι : Type} [Fintype ι] (hD : 1 ≤ D)
    (h3 : RegLocalForm.Stmt) (h4 : RegCharts.Stmt)
    {Ω : Domain (D + 1)} {C : ℕ → ℕ → ℝ}
    {e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)}
    {K₀ B K} {g : BoundaryInput (D + 1) ι}
    (he : IsFrame e) (hK : KernelSeries (W := Vec (ι × ι)) C e K₀ B K) (hg : SmoothDatum g) :
    ContinuousOn (fun x => kernelMean K g (Ω.normal x) x) (boundary Ω) := by
  apply continuousOn_of_chart hD h4
  intro U ψ hψ y hy
  obtain ⟨φ, hφU, hφc, hφs, _, hφy⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (hψ.isOpen.mem_nhds hy)
  obtain ⟨r, hLocal⟩ := h3 D hD
  obtain ⟨L, c, hL⟩ := hLocal Ω U ψ φ hψ hφs hφc hφU
  obtain ⟨I, hI, a, b, F₀, B', _, hSeries⟩ := hL C ι ι e K₀ B K g he hK hg
  have : Countable I := hI
  obtain ⟨Q, _, hQ⟩ := RegSpaceLipschitz.proof D L hD
  have hLip := (hQ I (Vec ι) _ a b F₀ B' _ hSeries).2.1
  let F := fun z => φ z • kernelMean K g (Ω.normal (ψ z)) (ψ z)
  let bounds j := c j * (∑ i ∈ Finset.range (r j), ∑ k ∈ Finset.range (r j), |C i k|) *
    chartNorm ψ (tsupport φ) g j
  let N := Q * (bounds 0 + bounds 1)
  have hF : Continuous F := (show LipschitzWith ⟨max 0 N, le_max_left _ _⟩ F from
    LipschitzWith.of_dist_le_mul fun z w => by
      rw [dist_eq_norm, dist_eq_norm z w]
      exact (hLip z w).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))).continuous
  have hφ_ne : φ y ≠ 0 := by simp [hφy]
  refine ((hφs.continuous.continuousAt.inv₀ hφ_ne).smul hF.continuousAt).congr ?_
  filter_upwards [hφs.continuous.continuousAt.eventually_ne hφ_ne] with z hz
  simp [F, smul_smul, hz]

private theorem chartNorm_bdd {D d : ℕ} {ι : Type} [Fintype ι]
    {U S : Set (Point D)} {ψ : Point D → Point d} {g : BoundaryInput d ι}
    (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U) (hS : IsCompact S) (hSU : S ⊆ U)
    (hg : SmoothDatum g) (j : ℕ) :
    BddAbove (range fun y : S => ∑ i ∈ Finset.range (j + 1),
      √(∫ θ, ‖iteratedFDeriv ℝ i (fun z => g (ψ z, θ)) y.1‖ ^ 2 ∂torus d)) := by
  let T := U ×ˢ (univ : Set (Point d))
  let G : Point D × Point d → Vec ι := fun z => g (ψ z.1, z.2)
  let box := (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)) ⁻¹' (univ.pi fun _ => Icc (0 : ℝ) 1)
  have hBox : IsCompact box :=
    (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).isCompact_preimage.mpr
      (isCompact_univ_pi fun _ => isCompact_Icc)
  have hG : ContDiffOn ℝ ∞ G T :=
    hg.1.contDiffOn.comp ((hψ.comp contDiff_fst.contDiffOn fun _ hz => hz.1).prodMk
      contDiff_snd.contDiffOn) (mapsTo_univ _ _)
  have hT : IsOpen T := hU.prod isOpen_univ
  have hh (i : ℕ) : ∃ Q : ℝ, 0 ≤ Q ∧ ∀ y ∈ S, ∀ θ ∈ cell d,
      ‖iteratedFDeriv ℝ i (fun z => g (ψ z, θ)) y‖ ≤ Q := by
    have hc : ContinuousOn (fun z => ‖iteratedFDeriv ℝ i G z‖) T := by
      refine ((hG.continuousOn_iteratedFDerivWithin (m := i) (by simp) hT.uniqueDiffOn).congr
        fun z hz => (iteratedFDerivWithin_of_isOpen i hT hz).symm).norm
    obtain ⟨Q, hQ⟩ := (hS.prod hBox).bddAbove_image (hc.mono fun _ hz => ⟨hSU hz.1, mem_univ _⟩)
    refine ⟨max 0 Q, le_max_left _ _, fun y hy θ hθ => ?_⟩
    let A := ContinuousLinearMap.inl ℝ (Point D) (Point d)
    let F : Point D × Point d → Vec ι := fun z => G (z + (0, θ))
    have hF : ContDiffOn ℝ ∞ F T :=
      hG.comp (contDiff_id.add contDiff_const).contDiffOn fun z hz => by
        exact ⟨by simpa using hz.1, mem_univ _⟩
    have hpre : A ⁻¹' T = U := by ext z; simp [A, T]
    have hEq := A.iteratedFDerivWithin_comp_right hF hT.uniqueDiffOn
      (hpre ▸ hU.uniqueDiffOn) (show A y ∈ T from ⟨hSU hy, mem_univ _⟩)
      (i := i) (by simp)
    rw [hpre, iteratedFDerivWithin_of_isOpen i hU (hSU hy),
      iteratedFDerivWithin_of_isOpen i hT ⟨hSU hy, mem_univ _⟩] at hEq
    have hSlice : F ∘ A = fun z => g (ψ z, θ) := by
      funext z
      simp [F, A, G]
    rw [hSlice] at hEq
    rw [hEq, show iteratedFDeriv ℝ i F (A y) = iteratedFDeriv ℝ i G (y, θ) by
      simpa [F, A] using iteratedFDeriv_comp_add_right i (0, θ) (A y)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hprod : (∏ _ : Fin i, ‖A‖) ≤ 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ (Point D) (Point d))
    have hθbox : θ ∈ box := mem_univ_pi.mpr fun k => Ico_subset_Icc_self (hθ k)
    calc
      _ ≤ ‖iteratedFDeriv ℝ i G (y, θ)‖ * 1 :=
        mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
      _ ≤ max 0 Q := by
        rw [mul_one]
        exact (hQ (mem_image_of_mem _ ⟨hy, hθbox⟩)).trans (le_max_right _ _)
  choose Q hQ₀ hQ using hh
  have : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩
  have hae : ∀ᵐ θ ∂torus d, θ ∈ cell d := ae_restrict_mem (cell_measurable d)
  refine ⟨∑ i ∈ Finset.range (j + 1), √(Q i ^ 2 * (torus d).real univ), ?_⟩
  rintro _ ⟨y, rfl⟩
  refine Finset.sum_le_sum fun i _ => Real.sqrt_le_sqrt ?_
  refine le_trans (le_abs_self _) ?_
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (hae.mono fun θ hθ => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hQ i y y.2 θ hθ) 2)

private theorem chartNorm_nonneg {D d : ℕ} {ι : Type} [Fintype ι]
    (ψ : Point D → Point d) (S : Set (Point D)) (g : BoundaryInput d ι) (j : ℕ) :
    0 ≤ chartNorm ψ S g j := by
  unfold chartNorm
  exact Real.iSup_nonneg fun _ => Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

private theorem chartNorm_mono {D d : ℕ} {ι : Type} [Fintype ι]
    {U S : Set (Point D)} {ψ : Point D → Point d} {g : BoundaryInput d ι}
    (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U) (hS : IsCompact S) (hSU : S ⊆ U)
    (hg : SmoothDatum g) : Monotone (chartNorm ψ S g) := by
  intro i j hij
  unfold chartNorm
  exact ciSup_mono (chartNorm_bdd hU hψ hS hSU hg j)
    (fun y => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hij))
      fun _ _ _ => Real.sqrt_nonneg _)

private theorem local_of_series {D m : ℕ} {ι : Type} [Fintype ι] (hD : 1 ≤ D)
    (h3 : RegLocalForm.Stmt) (h4 : RegCharts.Stmt)
    {IsData : DataPredicate ι D m} (hStruct : StructureEstimate ι D m IsData)
    (j : ℕ) (P : Domain (D + 1) → Set (Point D) → (Point D → Point (D + 1)) →
      ℝ → (Point D → Vec ι) → Prop)
    (hMono : ∀ Ω U ψ F {N N'}, 0 ≤ N → N ≤ N' → P Ω U ψ N F → P Ω U ψ N' F)
    (hSpace : ∀ (Ω : Domain (D + 1)) (U : Set (Point D)) (ψ : Point D → Point (D + 1))
      (φ : Point D → ℝ), BoundaryChart Ω U ψ → ContDiff ℝ ∞ φ → tsupport φ ⊆ U →
      ∀ L, ∃ Q > 0, ∀ (I : Type) [Countable I] (c : ℕ → ℝ) (a : I → Point D)
        (b : I → ℕ → ℝ) (F₀ : Point D → Vec ι) (B : I → ℝ × Point D → Vec ι)
        (v : Point (D + 1) → Vec ι),
        (∀ i, a i ∈ U ∧ RationalNormal Ω (ψ (a i))) →
        ConeSeries L c a b F₀ B (fun y => φ y • v (ψ y)) →
        P Ω U ψ (Q * ∑ i ∈ Finset.range (j + 1), c i) (fun y => φ y • v (ψ y))) :
    LocalEstimate ι D m IsData j P := by
  obtain ⟨rK, hKernel⟩ := hStruct
  obtain ⟨r, hLocal⟩ := h3 D hD
  -- Only the kernel bounds used by localization through order j enter the coefficient order.
  let k := (Finset.range (j + 1)).sup fun l =>
    (Finset.range (r l)).sup fun i => (Finset.range (r l)).sup fun N => rK i N
  have hk {l i N : ℕ} (hl : l ∈ Finset.range (j + 1)) (hi : i ∈ Finset.range (r l))
      (hN : N ∈ Finset.range (r l)) : rK i N ≤ k :=
    calc
      rK i N ≤ (Finset.range (r l)).sup (rK i) := Finset.le_sup hN
      _ ≤ (Finset.range (r l)).sup (fun i => (Finset.range (r l)).sup (rK i)) :=
        Finset.le_sup (f := fun i => (Finset.range (r l)).sup (rK i)) hi
      _ ≤ k := Finset.le_sup (f := fun l => (Finset.range (r l)).sup
        fun i => (Finset.range (r l)).sup (rK i)) hl
  refine ⟨k, fun Ω U ψ φ ell M hψ hφ hφc hφU => ?_⟩
  obtain ⟨e, he⟩ := exists_frame D
  obtain ⟨C, hC⟩ := hKernel ell
  obtain ⟨L, c, hL⟩ := hLocal Ω U ψ φ hψ hφ hφc hφU
  obtain ⟨Q, hQ, hSpace⟩ := hSpace Ω U ψ φ hψ hφ hφU L
  let weights (l : ℕ) := c l * (∑ i ∈ Finset.range (r l), ∑ N ∈ Finset.range (r l), |C i N M|)
  let Bnd := Q * ∑ i ∈ Finset.range (j + 1), |weights i|
  refine ⟨max 1 Bnd, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro A g χ χstar H gbar hEll hSmooth hBound hg hCells hData
  choose bounds _ hBounds using finiteCoefficient hSmooth
  let M' i := if i ≤ k then M else bounds i
  have hM' i : CoefficientBound i (M' i) A := by
    by_cases hi : i ≤ k
    · rw [show M' i = M from ite_eq_left hi]
      exact fun l hl => hBound l (hl.trans hi)
    · rw [show M' i = bounds i from ite_eq_right hi]
      exact hBounds i
  let table i N := C i N (M' (rK i N))
  obtain ⟨K₀, B, K, _, hK, hEq⟩ := hC M' A χ χstar H e hEll hSmooth hM' hCells he
  let v := fun x => kernelMean K g (Ω.normal x) x
  have hv : ContinuousDatum Ω gbar v :=
    ⟨kernel_continuous hD h3 h4 he hK hg, (hEq Ω g gbar hg hData).symm⟩
  obtain ⟨I, hI, a, b, F₀, B', ha, hSeries⟩ := hL table ι ι e K₀ B K g he hK hg
  have : Countable I := hI
  let w := chartNorm ψ (tsupport φ) g
  let cs l := c l * (∑ i ∈ Finset.range (r l), ∑ N ∈ Finset.range (r l), |table i N|) * w l
  have hcs {l} (hl : l ∈ Finset.range (j + 1)) : cs l = weights l * w l := by
    dsimp [cs, weights]
    congr 2
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun N hN => ?_
    simp [table, M', hk hl hi hN]
  have hw i : 0 ≤ w i := chartNorm_nonneg ψ (tsupport φ) g i
  have hwm : Monotone w := chartNorm_mono hψ.isOpen hψ.smooth hφc hφU hg
  have hSum : ∑ i ∈ Finset.range (j + 1), cs i ≤
      (∑ i ∈ Finset.range (j + 1), |weights i|) * w j := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [hcs hi]
    exact mul_le_mul (le_abs_self _) (hwm (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
      (hw i) (abs_nonneg _)
  have hN : Q * (∑ i ∈ Finset.range (j + 1), cs i) ≤ max 1 Bnd * w j :=
    (mul_le_mul_of_nonneg_left hSum hQ.le).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (hw j))
  refine ⟨v, hv, hMono Ω U ψ _ ?_ hN (hSpace I cs a b F₀ B' v ha hSeries)⟩
  exact mul_nonneg hQ.le (Finset.sum_nonneg fun i _ => (norm_nonneg _).trans (hSeries.bound i 0))

private theorem besov_mono {D : ℕ} {ι : Type} [Fintype ι] {F : Point D → Vec ι}
    {s : ℝ} {p : ℝ≥0∞} {J : ℕ} {N N' : ℝ} (hN : N ≤ N') (h : BesovBound s p J N F) :
    BesovBound s p J N' F :=
  ⟨h.1, h.2.1.trans (ENNReal.ofReal_le_ofReal hN), fun v hv => (h.2.2 v hv).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg (norm_nonneg _) _)))⟩

private theorem sobolev_mono {D : ℕ} {ι : Type} [Fintype ι] {F : Point D → Vec ι}
    {k : ℕ} {θ p N N' : ℝ} (hp : 0 ≤ p) (hN₀ : 0 ≤ N) (hN : N ≤ N')
    (h : SobolevBound k θ p N F) : SobolevBound k θ p N' F := by
  obtain ⟨G, hG, hFrac⟩ := h
  exact ⟨G, fun j hj => ⟨(hG j hj).1, (hG j hj).2.trans (ENNReal.ofReal_le_ofReal hN)⟩,
    fun hθ => (hFrac hθ).trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hN₀ hN hp))⟩

private theorem regularity_of_structure {ι : Type} [Fintype ι] {D m : ℕ}
    {IsData : DataPredicate ι D m} (hD : 1 ≤ D) (h3 : RegLocalForm.Stmt) (h4 : RegCharts.Stmt)
    (h8 : RegSpaceWeak.Stmt) (hStruct : StructureEstimate ι D m IsData) :
    RegularityEstimate ι D m IsData := by
  refine ⟨?_, ?_, ?_⟩
  · intro J p hp hJ
    apply local_of_series hD h3 h4 hStruct J
    · intro Ω U ψ F N N' hN₀ hN h
      exact besov_mono hN h
    · intro Ω U ψ φ hψ hφ hφU L
      obtain ⟨Q, hQ, h⟩ := RegSpaceBesov.proof D J L p hD hp hJ
      exact ⟨Q, hQ, fun I _ c a b F₀ B v ha hs => h I (Vec ι) c a b F₀ B _ hs⟩
  · intro k θ p hp hθ hθ' hk
    apply local_of_series hD h3 h4 hStruct ⌈k + θ⌉₊
    · intro Ω U ψ F N N' hN₀ hN h
      exact sobolev_mono (by linarith) hN₀ hN h
    · intro Ω U ψ φ hψ hφ hφU L
      obtain ⟨Q, hQ, h⟩ := RegSpaceSobolev.proof D k L θ p hD hp hθ hθ' hk
      exact ⟨Q, hQ, fun I _ c a b F₀ B v ha hs => h I (Vec ι) c a b F₀ B _ hs⟩
  · intro j hj hjD
    apply local_of_series hD h3 h4 hStruct j
    · rintro Ω U ψ F N N' hN₀ hN ⟨G, hG, h⟩
      refine ⟨G, hG, fun t ht => (h t ht).trans (ENNReal.ofReal_le_ofReal ?_)⟩
      have hj' : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
      exact Real.rpow_le_rpow (div_nonneg hN₀ ht.le) (div_le_div_of_nonneg_right hN ht.le)
        (div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hj'))
    · intro Ω U ψ φ hψ hφ hφU L
      obtain ⟨Q, hQ, h⟩ := h8 D j L hj hjD
      exact ⟨Q, hQ, fun I _ c a b F₀ B v ha hs => h I (Vec ι) c a b F₀ B _ hs⟩

/-- The localized Dirichlet bounds. -/
public theorem Regularity.Dirichlet.of_inputs (h1 : RegDirichletKernel.Stmt)
    (h3 : RegLocalForm.Stmt) (h8 : RegSpaceWeak.Stmt) :
    Regularity.Dirichlet.Stmt :=
  fun D m hD hm => regularity_of_structure hD h3 RegCharts.proof h8 (Structure.Dirichlet.of_inputs h1 D m hD hm)

/-- The localized Neumann bounds. -/
public theorem Regularity.Neumann.of_inputs (h2 : RegNeumannKernel.Stmt)
    (h3 : RegLocalForm.Stmt) (h8 : RegSpaceWeak.Stmt) :
    Regularity.Neumann.Stmt :=
  fun D m hD hm => regularity_of_structure hD h3 RegCharts.proof h8 (Structure.Neumann.of_inputs h2 D m hD hm)

private theorem jumps_of_structure {ι : Type} [Fintype ι] {m : ℕ}
    {IsData : DataPredicate ι 1 m} (h3 : RegLocalForm.Stmt) (h4 : RegCharts.Stmt)
    (hStruct : StructureEstimate ι 1 m IsData) : JumpEstimate ι m IsData := by
  apply local_of_series (by decide) h3 h4 hStruct 2
  · rintro Ω U ψ F N N' _ hN ⟨I, hI, a, w, G, ha, hG, hw, hw', h⟩
    exact ⟨I, hI, a, w, G, ha, fun s t => (hG s t).trans
      (mul_le_mul_of_nonneg_right hN (abs_nonneg _)), hw, hw'.trans hN, h⟩
  · intro Ω U ψ φ hψ hφ hφU L
    obtain ⟨Q, hQ, h⟩ := RegSpaceJumps.proof L
    refine ⟨Q, hQ, fun I _ c a b F₀ B v ha hs => ?_⟩
    obtain ⟨G, w, hG, hw, hw', h⟩ := h I (Vec ι) c a b F₀ B _ hs
    have hsum : ∑ i ∈ Finset.range (2 + 1), c i = c 0 + c 1 + c 2 := by
      simp [Finset.sum_range_succ]
    refine ⟨I, inferInstance, fun i => a i 0, w, G, fun i => ?_, ?_, hw, ?_, h⟩
    · have heq : a i 0 • basis 0 = a i := by
        apply PiLp.ext
        intro l
        fin_cases l
        simp [basis]
      simpa only [heq] using ha i
    · simpa only [hsum] using hG
    · rw [hsum]
      exact hw'.trans (mul_le_mul_of_nonneg_left
        (by linarith [(norm_nonneg _).trans (hs.bound 1 0), (norm_nonneg _).trans (hs.bound 2 0)])
        hQ.le)

/-- The jump formula in dimension two. -/
public theorem Regularity.Jumps.of_inputs (h1 : RegDirichletKernel.Stmt) (h2 : RegNeumannKernel.Stmt)
    (h3 : RegLocalForm.Stmt) : Regularity.Jumps.Stmt :=
  fun m hm => ⟨jumps_of_structure h3 RegCharts.proof (Structure.Dirichlet.of_inputs h1 1 m le_rfl hm),
    jumps_of_structure h3 RegCharts.proof (Structure.Neumann.of_inputs h2 1 m le_rfl hm)⟩

private theorem kernel_of_data {D m : ℕ} {ι : Type} [Fintype ι] {IsData : DataPredicate ι D m}
    (hD : 1 ≤ D) (h3 : RegLocalForm.Stmt) (h4 : RegCharts.Stmt)
    (hStruct : StructureEstimate ι D m IsData)
    {Ω : Domain (D + 1)} {ell : ℝ} {A : Coeff (D + 1) m} {g : BoundaryInput (D + 1) ι}
    {χ χstar H gbar} (hEll : Elliptic ell A) (hSmooth : SmoothCoefficients A) (hg : SmoothDatum g)
    (hCells : HasCells A χ χstar H) (hData : IsData Ω A H χstar g gbar) :
    ∃ C e K₀ B K, IsFrame e ∧ KernelSeries (W := Vec (ι × ι)) C e K₀ B K ∧
      ContinuousDatum Ω gbar (fun x => kernelMean K g (Ω.normal x) x) := by
  choose M _ hM using finiteCoefficient hSmooth
  obtain ⟨_, hKernel⟩ := hStruct
  obtain ⟨_, hC⟩ := hKernel ell
  obtain ⟨e, he⟩ := exists_frame D
  obtain ⟨K₀, B, K, _, hK, hEq⟩ := hC M A χ χstar H e hEll hSmooth hM hCells he
  exact ⟨_, e, K₀, B, K, he, hK, kernel_continuous hD h3 h4 he hK hg, (hEq Ω g gbar hg hData).symm⟩

private theorem differentiable_cutoff_iff {D : ℕ} {ι : Type} [Fintype ι] {φ : Point D → ℝ}
    {f : Point D → Vec ι} {y : Point D} (hφ : DifferentiableAt ℝ φ y) (hy : φ y ≠ 0) :
    DifferentiableAt ℝ (fun z => φ z • f z) y ↔ DifferentiableAt ℝ f y := by
  refine ⟨fun h => ((hφ.inv hy).smul h).congr_of_eventuallyEq ?_, hφ.smul⟩
  filter_upwards [hφ.continuousAt.eventually_ne hy] with z hz
  simp [smul_smul, hz]

private theorem differentiable_of_structure {D m : ℕ} {ι : Type} [Fintype ι]
    {IsData : DataPredicate ι D m} (hD : 1 ≤ D) (h3 : RegLocalForm.Stmt) (h4 : RegCharts.Stmt)
    (hStruct : StructureEstimate ι D m IsData) : DifferentiabilityEstimate ι D m IsData := by
  intro Ω ell A g χ χstar H gbar hEll hSmooth hg hCells hData
  obtain ⟨C, e, K₀, B, K, he, hK, hv⟩ := kernel_of_data hD h3 h4 hStruct hEll hSmooth hg hCells hData
  let v := fun x => kernelMean K g (Ω.normal x) x
  refine ⟨v, hv, fun x hx hIrr => ?_⟩
  obtain ⟨U, ψ, hψ, y, hy, rfl⟩ := (h4 D Ω hD).1 x hx
  obtain ⟨φ, hφU, hφc, hφs, _, hφy⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (hψ.isOpen.mem_nhds hy)
  obtain ⟨_, hLocal⟩ := h3 D hD
  obtain ⟨L, _, h⟩ := hLocal Ω U ψ φ hψ hφs hφc hφU
  obtain ⟨I, hI, a, b, F₀, B', ha, hSeries⟩ := h C ι ι e K₀ B K g he hK hg
  have : Countable I := hI
  obtain ⟨Q, _, hQ⟩ := RegSpaceLipschitz.proof D L hD
  have hy' : y ∉ range a := by
    rintro ⟨i, rfl⟩
    exact hIrr (ha i).2
  have hDiff := (hQ I (Vec ι) _ a b F₀ B' _ hSeries).2.2.1 y hy'
  exact ((h4 D Ω hD).2.1 (Vec ι) U ψ v hψ y hy).mp
    ((differentiable_cutoff_iff (f := v ∘ ψ) (hφs.differentiable (by simp) y) (by simp [hφy])).mp hDiff)

/-- Differentiability at each point with irrational normal. -/
public theorem Regularity.Differentiable.of_inputs (h1 : RegDirichletKernel.Stmt)
    (h2 : RegNeumannKernel.Stmt) (h3 : RegLocalForm.Stmt) :
    Regularity.Differentiable.Stmt :=
  fun D m hD hm => ⟨differentiable_of_structure hD h3 RegCharts.proof (Structure.Dirichlet.of_inputs h1 D m hD hm),
    differentiable_of_structure hD h3 RegCharts.proof (Structure.Neumann.of_inputs h2 D m hD hm)⟩

private theorem cutoff_congr {D : ℕ} {ι : Type} [Fintype ι] {Ω : Domain (D + 1)}
    {U : Set (Point D)} {ψ : Point D → Point (D + 1)} {φ : Point D → ℝ}
    {v w : Point (D + 1) → Vec ι} (hψ : BoundaryChart Ω U ψ) (hφU : tsupport φ ⊆ U)
    (hEq : EqOn v w (boundary Ω)) :
    (fun y => φ y • v (ψ y)) = fun y => φ y • w (ψ y) := by
  funext y
  by_cases hy : φ y = 0
  · simp [hy]
  · exact congrArg (φ y • ·) (hEq (hψ.mapsTo y (hφU (subset_tsupport _ hy))))

private theorem sharp_of_structure {D m : ℕ} {ι : Type} [Fintype ι]
    {IsData : DataPredicate ι D m} (hD : 1 ≤ D) (h3 : RegLocalForm.Stmt) (h4 : RegCharts.Stmt)
    (h5 : RegSpaceSharp.Stmt) (h7 : RegSpaceMeasure.Stmt) (hStruct : StructureEstimate ι D m IsData) :
    SharpnessEstimate ι D m IsData := by
  intro Ω U ψ φ y₀ ell A g χ χstar H gbar v hψ hφ hφc hφU hy₀ hEll hSm hg hCells hData hv hNo
  obtain ⟨C, e, K₀, B, K, he, hK, hw⟩ := kernel_of_data hD h3 h4 hStruct hEll hSm hg hCells hData
  obtain ⟨_, hLocal⟩ := h3 D hD
  obtain ⟨L, _, h⟩ := hLocal Ω U ψ φ hψ hφ hφc hφU
  obtain ⟨I, hI, a, b, F₀, B', _, hSeries⟩ := h C ι ι e K₀ B K g he hK hg
  have : Countable I := hI
  let w := fun x => kernelMean K g (Ω.normal x) x
  have hEq : EqOn w v (boundary Ω) := (h4 D Ω hD).2.2 ι gbar w v hw hv
  change ConeSeries L _ a b F₀ B' (fun y => φ y • w (ψ y)) at hSeries
  rw [cutoff_congr hψ hφU hEq] at hSeries
  have hNo' : ¬ DifferentiableAt ℝ (fun y => φ y • v (ψ y)) y₀ := by
    intro hDiff
    apply hNo
    refine ((h4 D Ω hD).2.1 (Vec ι) U ψ v hψ y₀ (hφU (subset_tsupport _ hy₀))).mp ?_
    exact (differentiable_cutoff_iff (f := v ∘ ψ) (hφ.differentiable (by simp) y₀) hy₀).mp hDiff
  obtain ⟨hBesov, hSob⟩ := h5 D I (Vec ι) L _ a b F₀ B' _ y₀ hD hSeries hNo'
  exact ⟨fun J p q hp hJ hq => (hBesov J p hp hJ).2 q hq, hSob,
    fun hDim => (h7 D I (Vec ι) L _ a b F₀ B' _ hDim hSeries).2 y₀ hNo'⟩

/-- Exclusion of the critical spaces at a kink. -/
public theorem Regularity.Sharp.of_inputs (h1 : RegDirichletKernel.Stmt)
    (h2 : RegNeumannKernel.Stmt) (h3 : RegLocalForm.Stmt)
    (h7 : RegSpaceMeasure.Stmt) : Regularity.Sharp.Stmt :=
  fun D m hD hm => ⟨sharp_of_structure hD h3 RegCharts.proof RegSpaceSharp.proof h7
      (Structure.Dirichlet.of_inputs h1 D m hD hm),
    sharp_of_structure hD h3 RegCharts.proof RegSpaceSharp.proof h7 (Structure.Neumann.of_inputs h2 D m hD hm)⟩

private theorem no_kink_of_structure {D m : ℕ} {ι : Type} [Fintype ι]
    {IsData : DataPredicate ι D m} (hD : 1 ≤ D) (h3 : RegLocalForm.Stmt) (h4 : RegCharts.Stmt)
    (h6 : RegSpaceNoKink.Stmt)
    (hStruct : StructureEstimate ι D m IsData) : NoKinkEstimate ι D m IsData := by
  refine ⟨?_, ?_, ?_⟩
  · apply local_of_series hD h3 h4 hStruct 3
    · intro Ω U ψ F N N' hN₀ hN h hDiff
      obtain ⟨hF, hL⟩ := h hDiff
      exact ⟨hF, fun x y => (hL x y).trans (mul_le_mul_of_nonneg_right hN (norm_nonneg _))⟩
    · intro Ω U ψ φ hψ hφ hφU L
      obtain ⟨Q, hQ, h⟩ := (h6 D L hD).1
      refine ⟨Q, hQ, fun I _ c a b F₀ B v ha hs hDiff => ?_⟩
      have hResult := h I (Vec ι) c a b F₀ B _ hs hDiff
      simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] using hResult
  · intro J p hp hJ
    apply local_of_series hD h3 h4 hStruct (J + 1)
    · intro Ω U ψ F N N' hN₀ hN h hDiff
      exact besov_mono hN (h hDiff)
    · intro Ω U ψ φ hψ hφ hφU L
      obtain ⟨Q, hQ, h⟩ := (h6 D L hD).2.1 J p hp hJ
      exact ⟨Q, hQ, fun I _ c a b F₀ B v ha hs hDiff =>
        h I (Vec ι) c a b F₀ B _ hs hDiff⟩
  · intro k θ p hp hθ hθ' hk
    apply local_of_series hD h3 h4 hStruct (⌈k + θ⌉₊ + 1)
    · intro Ω U ψ F N N' hN₀ hN h hDiff
      exact sobolev_mono (by linarith) hN₀ hN (h hDiff)
    · intro Ω U ψ φ hψ hφ hφU L
      obtain ⟨Q, hQ, h⟩ := (h6 D L hD).2.2 k θ p hp hθ hθ' hk
      exact ⟨Q, hQ, fun I _ c a b F₀ B v ha hs hDiff =>
        h I (Vec ι) c a b F₀ B _ hs hDiff⟩
/-- Improved regularity without kinks. -/
public theorem Regularity.NoKink.of_inputs (h1 : RegDirichletKernel.Stmt)
    (h2 : RegNeumannKernel.Stmt) (h3 : RegLocalForm.Stmt)
    (h6 : RegSpaceNoKink.Stmt) : Regularity.NoKink.Stmt :=
  fun D m hD hm => ⟨no_kink_of_structure hD h3 RegCharts.proof h6 (Structure.Dirichlet.of_inputs h1 D m hD hm),
    no_kink_of_structure hD h3 RegCharts.proof h6 (Structure.Neumann.of_inputs h2 D m hD hm)⟩

end BoundaryLayers
