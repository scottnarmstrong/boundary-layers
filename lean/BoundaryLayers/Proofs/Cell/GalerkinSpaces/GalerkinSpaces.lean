/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Cell.Galerkin
public import BoundaryLayers.Statements.Cell.Fourier
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.PeriodicParts.PeriodicParts
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Finite trigonometric cell problems

AKMP L443–452 uses the nonzero Fourier modes and their derivative multipliers.
SLN L721–754 uses ellipticity and Lax–Milgram for the periodic cell problem.
-/

noncomputable section

open MeasureTheory Set
open scoped BigOperators ContDiff

namespace BoundaryLayers

private theorem solvePositiveForm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [ProperSpace E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (L : E →L[ℝ] ℝ)
    (hpos : ∀ v ≠ 0, 0 < B v v) :
    ∃ u, ∀ v, B u v = L v := by
  by_cases hs : (Metric.sphere (0 : E) 1).Nonempty
  · have hc : Continuous (fun v => B v v) := B.continuous.clm_apply continuous_id
    obtain ⟨w, hw, hmin⟩ :=
      (isCompact_sphere (0 : E) 1).exists_isMinOn hs hc.continuousOn
    have hw' : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw'
    have hcoer : IsCoercive B := by
      refine ⟨B w w, hpos w hw0, fun v => ?_⟩
      by_cases hv : v = 0
      · simp [hv]
      let s : E := ‖v‖⁻¹ • v
      have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      have hsn : ‖s‖ = 1 := by
        simp [s, norm_smul, hvn]
      have hvs : ‖v‖ • s = v := by simp [s, smul_smul, hvn]
      have hws : B w w ≤ B s s := hmin (by simpa [Metric.mem_sphere, dist_zero_right] using hsn)
      calc
        B w w * ‖v‖ * ‖v‖ ≤ B s s * ‖v‖ * ‖v‖ := by gcongr
        _ = B (‖v‖ • s) (‖v‖ • s) := by simp; ring
        _ = B v v := by rw [hvs]
    let S := hcoer.continuousLinearEquivOfBilin
    let z := (InnerProductSpace.toDual ℝ E).symm L
    refine ⟨S.symm z, fun v => ?_⟩
    rw [← hcoer.continuousLinearEquivOfBilin_apply]
    change inner ℝ (S (S.symm z)) v = L v
    rw [S.apply_symm_apply, InnerProductSpace.toDual_symm_apply]
  · refine ⟨0, fun v => ?_⟩
    have hv : v = 0 := by
      by_contra hv
      apply hs
      refine ⟨‖v‖⁻¹ • v, ?_⟩
      simp [norm_smul, norm_ne_zero_iff.mpr hv]
    simp [hv]


variable {d m N : ℕ}

private theorem integrableOnCell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point d → E} (hf : Continuous f) : Integrable f (torus d) := by
  let K : Set (Fin d → ℝ) := {x | ∀ i, x i ∈ Icc 0 1}
  have hK : IsCompact K := isCompact_pi_infinite fun _ => isCompact_Icc
  have hcompact : IsCompact ((WithLp.toLp 2) '' K) := hK.image (by fun_prop)
  apply (hf.continuousOn.integrableOn_compact (μ := volume) hcompact).mono_set
  intro x hx
  exact ⟨x.ofLp, fun i => ⟨(hx i).1, (hx i).2.le⟩, rfl⟩

private theorem derivCoord_add_of_smooth {u v : Field d m}
    (hu : TorusSmooth u) (hv : TorusSmooth v) (i : Fin d) :
    derivCoord i (u + v) = derivCoord i u + derivCoord i v := by
  funext x
  exact congrArg (fun T : Point d →L[ℝ] Value m => T (basis i))
    (fderiv_add (hu.1.differentiable (by simp) x) (hv.1.differentiable (by simp) x))

private theorem derivCoord_smul_field (u : Field d m) (a : ℝ) (i : Fin d) :
    derivCoord i (a • u) = a • derivCoord i u := by
  funext x
  simp [derivCoord, fderiv_const_smul_field]

public theorem cellModes_finiteDimensional (d m N : ℕ) : FiniteDimensional ℝ (cellModes d m N) := by
  classical
  apply FiniteDimensional.span_of_finite
  let S : Set (Fin d → ℤ) := Set.univ.pi (fun _ => Icc (-(N : ℤ)) N)
  have hS : S.Finite := Set.Finite.pi fun _ => Set.finite_Icc _ _
  let cs (p : (Fin d → ℤ) × Fin m) : Field d m :=
    fun x => (cellCharacter p.1 x).re • basis p.2
  let sn (p : (Fin d → ℤ) × Fin m) : Field d m :=
    fun x => (cellCharacter p.1 x).im • basis p.2
  have hP : (S ×ˢ (Set.univ : Set (Fin m))).Finite := hS.prod Set.finite_univ
  refine ((hP.image cs).union (hP.image sn)).subset ?_
  rintro v ⟨z, β, _, hz, hv⟩
  have hzS : z ∈ S := by
    intro i _
    have hcoord : |(z i : ℝ)| ≤ (N : ℝ) := (PiLp.norm_apply_le (lattice z) i).trans hz
    obtain ⟨hl, hr⟩ := abs_le.mp hcoord
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩
  rcases hv with rfl | rfl
  · exact Or.inl ⟨(z, β), ⟨hzS, Set.mem_univ _⟩, rfl⟩
  · exact Or.inr ⟨(z, β), ⟨hzS, Set.mem_univ _⟩, rfl⟩

private theorem averageCharacter (z : Fin d → ℤ) (hz : z ≠ 0) : average (cellCharacter z) = 0 := by
  have h := (orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin d))) 0 z
  rw [ite_eq_right (Ne.symm hz)] at h
  have hh : (∫ x, UnitAddTorus.mFourier z x
      ∂Measure.pi (fun _ : Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle))) = 0 := by
    simpa [UnitAddTorus.mFourierLp, ContinuousMap.inner_toLp, UnitAddTorus.mFourier_zero] using! h
  have hv : (∫ x, UnitAddTorus.mFourier z x ∂volume) = 0 := by
    have hmeasure : (volume : Measure (UnitAddTorus (Fin d))) =
        Measure.pi (fun _ : Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
      rw [volume_pi]
      congr 1
      funext i
      simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := 1))
    rwa [hmeasure]
  have hp := (TorusQuotientMeasure.proof d).1
  have hm : AEStronglyMeasurable (UnitAddTorus.mFourier z)
      (Measure.map cellQuotient (torus d)) :=
    (UnitAddTorus.mFourier z).continuous.aestronglyMeasurable
  unfold average cellCharacter
  rw [← integral_map hp.measurable.aemeasurable hm, hp.map_eq]
  exact hv

private theorem modeUnknown {z : Fin d → ℤ} (hz : z ≠ 0) (hs : TorusSmooth (cellCharacter z))
    (L : ℂ →L[ℝ] Value m) : CellUnknown (fun x => L (cellCharacter z x)) := by
  have hi := integrableOnCell hs.1.continuous
  refine ⟨⟨L.contDiff.comp hs.1, fun x a => congrArg L (hs.2 x a)⟩,
    integrableOnCell (L.continuous.comp hs.1.continuous), ?_⟩
  rw [average, L.integral_comp_comm hi]
  change L (average (cellCharacter z)) = 0
  rw [averageCharacter z hz, map_zero]

private theorem modeDerivatives (z : Fin d → ℤ)
    (β : Fin m) (i : Fin d) :
    let a := 2 * Real.pi * inner ℝ (lattice z) (basis i)
    derivCoord i (fun x => (cellCharacter z x).re • basis β) =
        -a • (fun x => (cellCharacter z x).im • basis β) ∧
    derivCoord i (fun x => (cellCharacter z x).im • basis β) =
        a • (fun x => (cellCharacter z x).re • basis β) := by
  dsimp only
  have ⟨hs, _, hd⟩ := TorusCharacterCalc.proof d z
  have diff := hs.1.differentiable (by simp)
  constructor <;> funext x
  · let L := Complex.reCLM.smulRight (basis β)
    change derivCoord i (L ∘ cellCharacter z) x = _
    rw [derivCoord, fderiv_comp x L.differentiableAt (diff x)]
    simp [L, hd, cellSymbol, Complex.mul_re, smul_smul]
  · let L := Complex.imCLM.smulRight (basis β)
    change derivCoord i (L ∘ cellCharacter z) x = _
    rw [derivCoord, fderiv_comp x L.differentiableAt (diff x)]
    simp [L, hd, cellSymbol, Complex.mul_im, smul_smul]

public theorem cellModes_closed (u : Field d m) (hu : u ∈ cellModes d m N) :
    CellUnknown u ∧ ∀ i, derivCoord i u ∈ cellModes d m N := by
  unfold cellModes at hu
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨z, β, hz, hN, h⟩ := hv
    have hs := (TorusCharacterCalc.proof d z).1
    rcases h with rfl | rfl
    · refine ⟨modeUnknown hz hs (Complex.reCLM.smulRight (basis β)), fun i => ?_⟩
      rw [(modeDerivatives z β i).1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨z, β, hz, hN, Or.inr rfl⟩)
    · refine ⟨modeUnknown hz hs (Complex.imCLM.smulRight (basis β)), fun i => ?_⟩
      rw [(modeDerivatives z β i).2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨z, β, hz, hN, Or.inl rfl⟩)
  | zero =>
    exact ⟨⟨⟨contDiff_const, fun _ _ => rfl⟩, integrable_zero _ _ _, by simp [average]⟩,
      fun i => by
        have hd : derivCoord i (0 : Field d m) = 0 := by
          funext x
          change fderiv ℝ (fun _ : Point d => (0 : Value m)) x (basis i) = 0
          simp
        rw [hd]
        exact (cellModes d m N).zero_mem⟩
  | add u v _ _ hu hv =>
    obtain ⟨⟨⟨hus, hup⟩, hui, hua⟩, hud⟩ := hu
    obtain ⟨⟨⟨hvs, hvp⟩, hvi, hva⟩, hvd⟩ := hv
    refine ⟨⟨⟨hus.add hvs, fun x z => ?_⟩, hui.add hvi, ?_⟩, fun i => ?_⟩
    · simp only [Pi.add_apply, hup x z, hvp x z]
    · change (∫ x, u x + v x ∂torus d) = 0
      rw [integral_add hui hvi]
      change average u + average v = 0
      rw [hua, hva, add_zero]
    · rw [derivCoord_add_of_smooth ⟨hus, hup⟩ ⟨hvs, hvp⟩]
      exact Submodule.add_mem _ (hud i) (hvd i)
  | smul a u _ hu =>
    obtain ⟨⟨⟨hus, hup⟩, hui, hua⟩, hud⟩ := hu
    refine ⟨⟨⟨hus.const_smul a, fun x z => congrArg (a • ·) (hup x z)⟩,
      hui.smul a, ?_⟩, fun i => ?_⟩
    · change (∫ x, a • u x ∂torus d) = 0
      rw [integral_smul]
      change a • average u = 0
      rw [hua, smul_zero]
    · rw [derivCoord_smul_field]
      exact Submodule.smul_mem _ _ (hud i)

private theorem continuousDeriv {u : Field d m} (hu : TorusSmooth u) (i : Fin d) :
    Continuous (derivCoord i u) :=
  (hu.1.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem fluxAdd (A : Coeff d m) {u v : Field d m}
    (hu : TorusSmooth u) (hv : TorusSmooth v) (i : Fin d) (x : Point d) :
    flux A (u + v) i x = flux A u i x + flux A v i x := by
  ext α
  simp [flux, vec, derivCoord_add_of_smooth hu hv, mul_add, Finset.sum_add_distrib]

private theorem fluxSmul (A : Coeff d m) (u : Field d m) (a : ℝ)
    (i : Fin d) (x : Point d) : flux A (a • u) i x = a • flux A u i x := by
  ext α
  simp [flux, vec, derivCoord_smul_field, Finset.mul_sum, mul_left_comm]

private theorem continuousFlux {A : Coeff d m} {u : Field d m}
    (hA : SmoothCoefficients A) (hu : TorusSmooth u) (i : Fin d) :
    Continuous (flux A u i) := by
  have ha (j : Fin d) (α β : Fin m) : Continuous (fun x => A x i j α β) :=
    (hA.2 i j α β).continuous
  have hu' (j : Fin d) (β : Fin m) : Continuous (fun x => derivCoord j u x β) :=
    (PiLp.continuous_apply 2 _ β).comp (continuousDeriv hu j)
  unfold flux vec
  apply (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).comp
  apply continuous_pi
  intro α
  exact continuous_finsetSum _ fun j _ =>
    continuous_finsetSum _ fun β _ => (ha j α β).mul (hu' j β)

private def cellPair (A : Coeff d m) (u v : Field d m) (x : Point d) : ℝ :=
  ∑ i, inner ℝ (derivCoord i v x) (flux A u i x)

private theorem integrableCellPair {A : Coeff d m} {u v : Field d m}
    (hA : SmoothCoefficients A) (hu : TorusSmooth u) (hv : TorusSmooth v) :
    Integrable (cellPair A u v) (torus d) := by
  have hdu := continuousFlux hA hu
  have hdv := continuousDeriv hv
  apply integrableOnCell
  exact continuous_finsetSum _ fun i _ => (hdv i).inner (hdu i)

private def trialBilinear (A : Coeff d m) (hA : SmoothCoefficients A)
    (hs : ∀ u : cellModes d m N, TorusSmooth (u : Field d m)) :
    cellModes d m N →ₗ[ℝ] cellModes d m N →ₗ[ℝ] ℝ := by
  refine LinearMap.mk₂ ℝ (fun u v => average (cellPair A u v)) ?_ ?_ ?_ ?_
  · intro u w v
    have hu := integrableCellPair hA (hs u) (hs v)
    have hw := integrableCellPair hA (hs w) (hs v)
    simp only [average, cellPair, Submodule.coe_add, fluxAdd A (hs u) (hs w),
      inner_add_right, Finset.sum_add_distrib]
    exact integral_add hu hw
  · intro a u v
    simp only [average, cellPair, Submodule.coe_smul, fluxSmul, real_inner_smul_right,
      ← Finset.mul_sum, integral_const_mul, smul_eq_mul]
  · intro u v w
    have hv := integrableCellPair hA (hs u) (hs v)
    have hw := integrableCellPair hA (hs u) (hs w)
    simp only [average, cellPair, Submodule.coe_add, derivCoord_add_of_smooth (hs v) (hs w),
      Pi.add_apply, inner_add_left, Finset.sum_add_distrib]
    exact integral_add hv hw
  · intro a u v
    simp only [average, cellPair, Submodule.coe_smul, derivCoord_smul_field, Pi.smul_apply,
      real_inner_smul_left, ← Finset.mul_sum, integral_const_mul, smul_eq_mul]

private def cellLoad (F : Fin d → Field d m) (g v : Field d m) (x : Point d) : ℝ :=
  inner ℝ (v x) (g x) - ∑ i, inner ℝ (derivCoord i v x) (F i x)

private theorem integrableCellLoad {F : Fin d → Field d m} {g v : Field d m}
    (hF : ∀ i, TorusSmooth (F i)) (hg : TorusSmooth g) (hv : TorusSmooth v) :
    Integrable (cellLoad F g v) (torus d) := by
  have hFc (i : Fin d) := (hF i).1.continuous
  have hgc := hg.1.continuous
  have hvc := hv.1.continuous
  have hdv := continuousDeriv hv
  apply integrableOnCell
  exact (hvc.inner hgc).sub (continuous_finsetSum _ fun i _ => (hdv i).inner (hFc i))

private def trialLoad (F : Fin d → Field d m) (g : Field d m)
    (hF : ∀ i, TorusSmooth (F i)) (hg : TorusSmooth g)
    (hs : ∀ u : cellModes d m N, TorusSmooth (u : Field d m)) : cellModes d m N →ₗ[ℝ] ℝ where
  toFun v := average (cellLoad F g v)
  map_add' u v := by
    have pointwise (x : Point d) :
        cellLoad F g (u + v : cellModes d m N) x = cellLoad F g u x + cellLoad F g v x := by
      simp only [cellLoad, Submodule.coe_add, Pi.add_apply,
        derivCoord_add_of_smooth (hs u) (hs v), inner_add_left, Finset.sum_add_distrib]
      ring
    simp only [average, pointwise]
    exact integral_add (integrableCellLoad hF hg (hs u)) (integrableCellLoad hF hg (hs v))
  map_smul' a v := by
    simp only [RingHom.id_apply, average, cellLoad, Submodule.coe_smul, derivCoord_smul_field,
      Pi.smul_apply, real_inner_smul_left, ← Finset.mul_sum, ← mul_sub, integral_const_mul,
      smul_eq_mul]

private theorem cellPair_self (A : Coeff d m) (u : Field d m) (x : Point d) :
    cellPair A u u x = energyForm A x (fun i α => derivCoord i u x α) := by
  simp only [cellPair, energyForm, PiLp.inner_apply, Real.inner_apply, flux, vec,
    Finset.mul_sum, ← mul_assoc]
  congr 1
  funext i
  rw [Finset.sum_comm]

private theorem cellPair_lower {ell : ℝ} {A : Coeff d m} {u : Field d m}
    (hEll : Elliptic ell A) (hA : SmoothCoefficients A) (hu : TorusSmooth u) :
    ell * cellGradNorm u ^ 2 ≤ average (cellPair A u u) := by
  let g : Point d → ℝ := fun x => ∑ i, ‖derivCoord i u x‖ ^ 2
  have hg : ∀ x, 0 ≤ g x := fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hdu := continuousDeriv hu
  have hi : Integrable g (torus d) := integrableOnCell (continuous_finsetSum _ fun i _ => (hdu i).norm.pow 2)
  have hle : ∀ x, ell * g x ≤ cellPair A u u x := by
    intro x
    rw [cellPair_self]
    have h := (hEll.2 x (fun i α => derivCoord i u x α)).1
    simpa only [g, gradientNormSq, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs] using h
  have hb := integral_mono (hi.const_mul ell) (integrableCellPair hA hu hu) hle
  rw [integral_const_mul] at hb
  change ell * (Real.sqrt (∫ x, g x ∂torus d)) ^ 2 ≤ average (cellPair A u u)
  rw [Real.sq_sqrt (integral_nonneg hg)]
  exact hb

private theorem fieldZeroOfGradNorm (hp : TorusPoincare.Stmt)
    {u : Field d m} (hu : CellUnknown u) (hzero : cellGradNorm u = 0) : u = 0 := by
  obtain ⟨huLp, hn⟩ := hp d m u hu
  rw [hzero, mul_zero] at hn
  have hn' : lpNorm u (exponent 2) (torus d) = 0 := le_antisymm hn lpNorm_nonneg
  have hz : u =ᵐ[torus d] 0 :=
    (lpNorm_eq_zero huLp (by norm_num [exponent])).mp hn'
  let f : Point d → ℂ := fun x => (‖u x‖ : ℂ)
  have hf : Continuous f := Complex.continuous_ofReal.comp hu.1.1.continuous.norm
  have hfp : Periodic f := fun x z => congrArg (fun a : Value m => (‖a‖ : ℂ)) (hu.1.2 x z)
  obtain ⟨F, hF⟩ := TorusContinuousDescend.proof d f hf hfp
  have hμ := (TorusQuotientMeasure.proof d).1
  have hF0 : (F : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] 0 := by
    rw [← hμ.map_eq]
    exact (ae_map_iff hμ.measurable.aemeasurable
      (isClosed_eq F.continuous continuous_const).measurableSet).2
      (hz.mono fun x hx => by
        change F (cellQuotient x) = 0
        rw [hF x]
        change (‖u x‖ : ℂ) = 0
        rw [show u x = 0 from hx, norm_zero, Complex.ofReal_zero])
  have hFzero := Measure.eq_of_ae_eq hF0 F.continuous continuous_const
  funext x
  have hx := hF x
  rw [hFzero] at hx
  have hx' : (‖u x‖ : ℂ) = 0 := hx.symm
  exact norm_eq_zero.mp (Complex.ofReal_eq_zero.mp hx')

/-- Finite-dimensional solvability in the transported Euclidean norm.
SLN L721–754. The coercivity constant here may depend on the cutoff. -/
public theorem TorusGalerkinExists.of_inputs (hp : TorusPoincare.Stmt) : TorusGalerkinExists.Stmt := by
  intro d m ell A F g hEll hA hF hg N
  let S := cellModes d m N
  let : FiniteDimensional ℝ S := cellModes_finiteDimensional d m N
  let E := Vec (Fin (Module.finrank ℝ S))
  let e : E ≃ₗ[ℝ] S :=
    (WithLp.linearEquiv 2 ℝ _).trans (Module.finBasis ℝ S).equivFun.symm
  have hUnknown (u : S) : CellUnknown (u : Field d m) :=
    (cellModes_closed (N := N) (u : Field d m) u.property).1
  have hs (u : S) : TorusSmooth (u : Field d m) := (hUnknown u).1
  let B₀ := (trialBilinear A hA hs).compl₁₂ e.toLinearMap e.toLinearMap
  let B₁ : E →ₗ[ℝ] E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap.toLinearMap.comp B₀
  let B : E →L[ℝ] E →L[ℝ] ℝ := B₁.toContinuousLinearMap
  let L : E →L[ℝ] ℝ := ((trialLoad F g hF hg hs).comp e.toLinearMap).toContinuousLinearMap
  have hpos (v : E) (hv : v ≠ 0) : 0 < B v v := by
    have hgrad : 0 < cellGradNorm (e v : Field d m) := by
      by_contra! h
      have hzero : cellGradNorm (e v : Field d m) = 0 := le_antisymm h (Real.sqrt_nonneg _)
      have hz := fieldZeroOfGradNorm hp (hUnknown (e v)) hzero
      exact hv (e.injective (by simpa only [map_zero] using Subtype.ext hz))
    exact (mul_pos hEll.1 (sq_pos_of_pos hgrad)).trans_le (cellPair_lower hEll hA (hs (e v)))
  obtain ⟨u, hu⟩ := solvePositiveForm B L hpos
  refine ⟨e u, (e u).property, fun v hv => ?_⟩
  have hv' := hu (e.symm ⟨v, hv⟩)
  change average (cellPair A (e u) (e (e.symm ⟨v, hv⟩))) =
    average (cellLoad F g (e (e.symm ⟨v, hv⟩))) at hv'
  rw [e.apply_symm_apply] at hv'
  exact hv'

end BoundaryLayers
