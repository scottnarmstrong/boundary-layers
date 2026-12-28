/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Tail
public import BoundaryLayers.Defs.Phase.Layer
import BoundaryLayers.Proofs.Cell.Fourier.Main
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Phase.MultiplierEstimateAndKernelAction.KernelAction
import BoundaryLayers.Proofs.Phase.WeightedSpectraAndLattice.SpectrumParseval

/-! The exact cell field of the homogenized matrix, written as a sequence of Fourier coefficients and shifted by the
mode `j` (used for the convergence of the matrices with shifted frequencies). -/

open MeasureTheory
open scoped ContDiff

noncomputable section

namespace BoundaryLayers.RegShifted

variable {d m : ℕ}

private theorem freq_apply (k : PhaseMode d) (i : Fin d) : phaseFreq k i = 2 * Real.pi * (k i : ℝ) := by
  simp [phaseFreq, lattice, vec]

public theorem freq_sub (k j : PhaseMode d) : phaseFreq (k - j) = phaseFreq k - phaseFreq j := by
  ext i
  rw [PiLp.sub_apply, freq_apply, freq_apply, freq_apply, Pi.sub_apply, Int.cast_sub, mul_sub]

private theorem symbol_basis (l : PhaseMode d) (i : Fin d) :
    cellSymbol l (basis i) = Complex.I * (phaseFreq l i : ℂ) := by
  have h : inner ℝ (lattice l) (basis i) = (l i : ℝ) := by
    rw [basis, EuclideanSpace.inner_single_right]
    simp [lattice, vec]
  rw [cellSymbol, h, freq_apply, mul_comm]

private theorem integrable_char {u : Point d → ℂ} (hu : TorusSmooth u) (l : PhaseMode d) :
    Integrable (fun x => cellCharacter l x * u x) (torus d) := by
  have hq : Continuous (cellQuotient (d := d)) := by
    unfold cellQuotient
    fun_prop
  have hc : Continuous (cellCharacter l) := (UnitAddTorus.mFourier l).continuous.comp hq
  have hui : Integrable u (torus d) := ((TorusSmoothData.proof d u hu).1 []).2
  refine hui.bdd_mul (c := ‖UnitAddTorus.mFourier (d := Fin d) l‖) hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  exact (UnitAddTorus.mFourier l).norm_coe_le_norm _

private theorem coeff_add {u v : Point d → ℂ} (hu : TorusSmooth u) (hv : TorusSmooth v) (l : PhaseMode d) :
    cellCoeff (fun x => u x + v x) l = cellCoeff u l + cellCoeff v l := by
  unfold cellCoeff average
  simp only [mul_add]
  exact integral_add (integrable_char hu _) (integrable_char hv _)

private theorem coeff_sum {ι : Type*} (s : Finset ι) (u : ι → Point d → ℂ) (hu : ∀ i, TorusSmooth (u i))
    (l : PhaseMode d) : cellCoeff (fun x => ∑ i ∈ s, u i x) l = ∑ i ∈ s, cellCoeff (u i) l := by
  unfold cellCoeff average
  simp only [Finset.mul_sum]
  exact integral_finsetSum s fun i _ => integrable_char (hu i) _

private theorem coeff_zero (u : Point d → ℂ) : cellCoeff u 0 = average u := by
  unfold cellCoeff cellCharacter
  simp [UnitAddTorus.mFourier_zero]

private theorem coeff_const (c : ℂ) (l : PhaseMode d) :
    cellCoeff (fun _ : Point d => c) l = if l = 0 then c else 0 := by
  have : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩
  split_ifs with hl
  · rw [hl, coeff_zero]
    simp [average]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hl
    have h := TorusFourierDerivative.proof d (fun _ => c) ⟨contDiff_const, fun _ _ => rfl⟩ (basis i) l
    have h0 : cellCoeff (fun x : Point d => fderiv ℝ (fun _ : Point d => c) x (basis i)) l = 0 := by
      simp [cellCoeff, average]
    rw [h0, symbol_basis] at h
    refine (mul_eq_zero.mp h.symm).resolve_left (mul_ne_zero Complex.I_ne_zero ?_)
    rw [freq_apply]
    push_cast
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (Int.cast_ne_zero.mpr hi)

private theorem periodic_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Point d → F}
    (hf : Periodic f) (v : Point d) : Periodic (fun y => fderiv ℝ f y v) := by
  intro y z
  have h : (fun x => f (x + lattice z)) = f := funext fun x => hf x z
  have := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := y) (lattice z)
  rw [h] at this
  exact congrArg (fun L : Point d →L[ℝ] F => L v) this.symm

private theorem fderiv_coord {ι : Type*} [Fintype ι] {f : Point d → Vec ι} {y : Point d}
    (hf : DifferentiableAt ℝ f y) (i : ι) (v : Point d) :
    fderiv ℝ (fun x => f x i) y v = fderiv ℝ f y v i := by
  have h := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (f y) i).comp y hf.hasFDerivAt
  exact congrArg (fun L : Point d →L[ℝ] ℝ => L v) h.fderiv

private theorem ofReal_smooth {g : Point d → ℝ} (hg : ContDiff ℝ ∞ g) (hp : Periodic g) :
    TorusSmooth (fun y => (g y : ℂ)) :=
  ⟨Complex.ofRealCLM.contDiff.comp hg, fun y z => congrArg _ (hp y z)⟩

private theorem fderiv_ofReal {g : Point d → ℝ} {y : Point d} (hg : DifferentiableAt ℝ g y) (v : Point d) :
    fderiv ℝ (fun x => (g x : ℂ)) y v = ((fderiv ℝ g y v : ℝ) : ℂ) := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp y hg.hasFDerivAt
  exact congrArg (fun L : Point d →L[ℝ] ℂ => L v) h.fderiv

/-- The cell field with the mean `e_{i₀β₀}`: its Fourier coefficients and those of its flux. -/
private theorem cell_field (A : Coeff d m) (χ χstar : Corrector d m) (H : Tensor d m)
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (hA : SmoothCoefficients A) (hL : PhaseKernelRep A 1 0 L) (hH : HasCells A χ χstar H)
    (i0 : Fin d) (β0 : Fin m) :
    ∃ (X : PhaseSeq d (PhaseGrad d m)) (c : PhaseMode d → PhaseVec (Fin m)),
      (∀ l, l ≠ 0 → X l = Complex.I • phaseNormal (phaseFreq l) (c l)) ∧
      X 0 = EuclideanSpace.single (i0, β0) 1 ∧
      (∀ l, phaseContract (phaseFreq l) (L X l) = 0) ∧
      L X 0 = tensorMap H (EuclideanSpace.single (i0, β0) 1) := by
  classical
  obtain ⟨hχs, hχp, _, _, hcell⟩ := hH.1 i0 β0
  set w := χ i0 β0 with hw
  let δ : Fin d × Fin m → ℝ := fun a => if a = (i0, β0) then 1 else 0
  let e : FluxField d m := fun y => vec fun a => δ a + derivCoord a.1 w y a.2
  have hdw (i : Fin d) (α : Fin m) : ContDiff ℝ ∞ (fun y => derivCoord i w y α) := by
    have h : ContDiff ℝ ∞ (fun y => fderiv ℝ w y (basis i)) :=
      (hχs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    exact contDiff_euclidean.mp h α
  have hpw (i : Fin d) (α : Fin m) : Periodic (fun y => derivCoord i w y α) := fun y z =>
    congrArg (fun v : Value m => v α) (periodic_deriv hχp (basis i) y z)
  have he : TorusSmooth e := by
    refine ⟨contDiff_euclidean.mpr fun a => contDiff_const.add (hdw a.1 a.2), fun y z => ?_⟩
    ext a
    exact congrArg (δ a + ·) (hpw a.1 a.2 y z)
  have hgs (a : Fin d × Fin m) : ContDiff ℝ ∞ (fun y => actOnGradient A e y a) := by
    change ContDiff ℝ ∞ (fun y => ∑ j, ∑ β, A y a.1 j a.2 β * e y (j, β))
    refine ContDiff.sum fun j _ => ContDiff.sum fun β _ => ?_
    exact (hA.2 _ _ _ _).mul (contDiff_const.add (hdw j β))
  have hgp (a : Fin d × Fin m) : Periodic (fun y => actOnGradient A e y a) := by
    intro y z
    change (∑ j, ∑ β, A (y + lattice z) a.1 j a.2 β * e (y + lattice z) (j, β)) =
      ∑ j, ∑ β, A y a.1 j a.2 β * e y (j, β)
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => ?_
    exact congrArg₂ (· * ·) (congrArg (fun T : Tensor d m => T a.1 j a.2 β) (hA.1 y z))
      (congrArg (fun v : Vec (Fin d × Fin m) => v (j, β)) (he.2 y z))
  have hg : TorusSmooth (actOnGradient A e) := by
    refine ⟨contDiff_euclidean.mpr hgs, fun y z => ?_⟩
    ext a
    exact hgp a y z
  have hflux (a : Fin d) (y : Point d) (α : Fin m) :
      flux A (fun z => affine i0 β0 z + w z) a y α = actOnGradient A e y (a, α) := by
    have hderiv (j : Fin d) (β : Fin m) :
        derivCoord j (fun z => affine i0 β0 z + w z) y β = e y (j, β) := by
      have haff : HasFDerivAt (affine (d := d) i0 β0)
          ((EuclideanSpace.proj i0 : Point d →L[ℝ] ℝ).smulRight (EuclideanSpace.single β0 (1 : ℝ))) y := by
        have h := ((EuclideanSpace.proj i0 : Point d →L[ℝ] ℝ).smulRight
          (EuclideanSpace.single β0 (1 : ℝ))).hasFDerivAt (x := y)
        exact h
      have h := haff.add ((hχs.differentiable (by simp)).differentiableAt (x := y)).hasFDerivAt
      have hfd : derivCoord j (fun z => affine i0 β0 z + w z) y =
          (basis j) i0 • EuclideanSpace.single β0 (1 : ℝ) + derivCoord j w y :=
        congrArg (fun T : Point d →L[ℝ] Value m => T (basis j)) h.fderiv
      rw [hfd]
      change _ = δ (j, β) + derivCoord j w y β
      rw [PiLp.add_apply, PiLp.smul_apply, basis, PiLp.single_apply, PiLp.single_apply]
      congr 1
      simp only [δ, Prod.mk.injEq, smul_eq_mul]
      by_cases h1 : i0 = j <;> by_cases h2 : β = β0 <;> simp [h1, h2, eq_comm]
    change (∑ j, ∑ β, A y a j α β * derivCoord j (fun z => affine i0 β0 z + w z) y β) =
      ∑ j, ∑ β, A y a j α β * e y (j, β)
    simp only [hderiv]
  obtain ⟨X, hX, _⟩ := (PhaseSpectrumParseval.proof e he).2.2 1 0 one_pos
  have hXk (k : PhaseMode d) : X k = phaseSlice e k := by
    rw [hX k]
    simp [phaseWeight]
  have hLX (k : PhaseMode d) : L X k = phaseSlice (actOnGradient A e) k := by
    rw [PhaseKernelAction.proof A 1 0 hA one_pos L hL e he X hX k]
    simp [phaseWeight]
  have hXformula (l : PhaseMode d) : X l = (if l = 0 then EuclideanSpace.single (i0, β0) (1 : ℂ) else 0) +
      Complex.I • phaseNormal (phaseFreq l) (phaseSlice w l) := by
    ext a
    rw [hXk]
    have hwa : TorusSmooth (fun y => (w y a.2 : ℂ)) :=
      ofReal_smooth (contDiff_euclidean.mp hχs a.2) fun y z => congrArg (fun v : Value m => v a.2) (hχp y z)
    have hsplit : (fun y => (e y a : ℂ)) = fun y => (δ a : ℂ) + fderiv ℝ (fun x => (w x a.2 : ℂ)) y (basis a.1) := by
      funext y
      have hd : DifferentiableAt ℝ w y := (hχs.differentiable (by simp)).differentiableAt
      rw [fderiv_ofReal ((contDiff_euclidean.mp hχs a.2).differentiable (by simp)).differentiableAt,
        fderiv_coord hd]
      exact Complex.ofReal_add _ _
    have hdsm : TorusSmooth (fun y => fderiv ℝ (fun x => (w x a.2 : ℂ)) y (basis a.1)) :=
      ⟨(hwa.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, periodic_deriv hwa.2 _⟩
    change cellCoeff (fun y => (e y a : ℂ)) l = _
    rw [hsplit, coeff_add ⟨contDiff_const, fun _ _ => rfl⟩ hdsm, coeff_const,
      TorusFourierDerivative.proof d _ hwa (basis a.1) l, symbol_basis]
    have hif : (if l = 0 then (δ a : ℂ) else 0) =
        (if l = 0 then EuclideanSpace.single (i0, β0) (1 : ℂ) else (0 : PhaseGrad d m)) a := by
      split_ifs <;> simp [δ, PiLp.single_apply, apply_ite Complex.ofReal]
    rw [hif, mul_assoc]
    rfl
  have hfreq0 : phaseFreq (0 : PhaseMode d) = 0 := by
    ext i
    simp [freq_apply]
  refine ⟨X, phaseSlice w, fun l hl => ?_, ?_, fun l => ?_, ?_⟩
  · rw [hXformula, ite_eq_right hl, zero_add]
  · have h0 : phaseNormal (0 : Point d) (phaseSlice w 0) = 0 := by
      ext a
      simp [phaseNormal]
    rw [hXformula, ite_eq_left rfl, hfreq0, h0, smul_zero, add_zero]
  · rw [hLX]
    ext α
    let u : Fin d → Point d → ℂ := fun a y => (actOnGradient A e y (a, α) : ℂ)
    have hu (a : Fin d) : TorusSmooth (u a) := ofReal_smooth (hgs (a, α)) (hgp (a, α))
    have hdu (a : Fin d) : TorusSmooth (fun y => fderiv ℝ (u a) y (basis a)) :=
      ⟨((hu a).1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, periodic_deriv (hu a).2 _⟩
    have hdiv : (fun y => ∑ a, fderiv ℝ (u a) y (basis a)) = fun _ => 0 := by
      funext y
      have h := hcell y
      rw [ellipticOp, neg_eq_zero] at h
      have h' := congrArg (fun v : Value m => v α) h
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.zero_apply] at h'
      have hterm (a : Fin d) : fderiv ℝ (u a) y (basis a) =
          ((derivCoord a (flux A (fun z => affine i0 β0 z + w z) a) y α : ℝ) : ℂ) := by
        have hfa : flux A (fun z => affine i0 β0 z + w z) a = fun y => fluxRow (actOnGradient A e) a y := by
          funext y
          ext α'
          exact hflux a y α'
        have hsm : ContDiff ℝ ∞ (fun y => fluxRow (actOnGradient A e) a y) :=
          contDiff_euclidean.mpr fun α' => hgs (a, α')
        rw [fderiv_ofReal ((hgs (a, α)).differentiable (by simp)).differentiableAt, hfa]
        exact congrArg _ (fderiv_coord (hsm.differentiable (by simp)).differentiableAt α (basis a))
      simp only [hterm]
      exact_mod_cast h'
    have h := coeff_sum Finset.univ _ hdu l
    rw [hdiv, coeff_const, ite_self] at h
    simp only [TorusFourierDerivative.proof d _ (hu _), symbol_basis, mul_assoc, ← Finset.mul_sum] at h
    exact (mul_eq_zero.mp h.symm).resolve_left Complex.I_ne_zero
  · rw [hLX]
    ext a
    change cellCoeff (fun y => (actOnGradient A e y a : ℂ)) 0 = _
    have hrhs : (tensorMap H (EuclideanSpace.single (i0, β0) 1)) a = (H a.1 i0 a.2 β0 : ℂ) := by
      change (∑ i, ∑ β, (H a.1 i a.2 β : ℂ) * (EuclideanSpace.single (i0, β0) (1 : ℂ) : PhaseGrad d m) (i, β)) = _
      rw [← Fintype.sum_prod_type' (f := fun i β =>
        (H a.1 i a.2 β : ℂ) * (EuclideanSpace.single (i0, β0) (1 : ℂ) : PhaseGrad d m) (i, β))]
      simp [PiLp.single_apply]
    rw [hrhs, coeff_zero]
    refine integral_complex_ofReal.trans (congrArg _ ?_)
    rw [hH.2.2.2.2.2.2.1]
    change (∫ y, actOnGradient A e y a ∂torus d) =
      ∫ y, flux A (fun z => affine i0 β0 z + w z) a.1 y a.2 ∂torus d
    simp only [hflux]

/-- The exact field shifted by the mode `j`. -/
public theorem exact_field (A : Coeff d m) (χ χstar : Corrector d m) (H : Tensor d m)
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (hA : SmoothCoefficients A) (hL : PhaseKernelRep A 1 0 L) (hH : HasCells A χ χstar H)
    (j : PhaseMode d) (i0 : Fin d) (β0 : Fin m) :
    ∃ (E : PhaseSeq d (PhaseGrad d m)) (c : PhaseMode d → PhaseVec (Fin m)),
      E j = EuclideanSpace.single (i0, β0) 1 ∧
      (∀ k, k ≠ j → E k = Complex.I • phaseNormal (phaseFreq k - phaseFreq j) (c k)) ∧
      (∀ k, k ≠ j → phaseContract (phaseFreq k - phaseFreq j) (L E k) = 0) ∧
      L E j = tensorMap H (EuclideanSpace.single (i0, β0) 1) := by
  classical
  obtain ⟨X, c, hX, hX0, hdiv, hmean⟩ := cell_field A χ χstar H L hA hL hH i0 β0
  have hmem : Memℓp (fun k => X (k - j)) 2 := by
    refine memℓp_gen ?_
    have h := (lp.memℓp X).summable (p := 2) (by norm_num)
    exact h.comp_injective (sub_left_injective (b := j))
  let E : PhaseSeq d (PhaseGrad d m) := ⟨fun k => X (k - j), hmem⟩
  have hshift (k : PhaseMode d) : L E k = L X (k - j) := by
    let ev (l : PhaseMode d) := (lp.evalCLM ℂ (fun _ : PhaseMode d => PhaseGrad d m) 2 l).comp L
    have h1 : HasSum (fun q => lp.single 2 (q + j) (X q)) E := by
      have h := (Equiv.addRight j).hasSum_iff.mpr (lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) E)
      refine h.congr_fun fun q => ?_
      exact congrArg (fun y : PhaseGrad d m => lp.single (E := fun _ : PhaseMode d => PhaseGrad d m) 2 (q + j) y)
        (congrArg (fun l => (X l : PhaseGrad d m)) (add_sub_cancel_right q j).symm)
    have h2 := (ev k).hasSum h1
    have h3 := (ev (k - j)).hasSum (lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) X)
    refine h2.unique (h3.congr_fun fun q => ?_)
    change L (lp.single 2 (q + j) (X q)) k = L (lp.single 2 q (X q)) (k - j)
    rw [hL, hL]
    have h4 : k - (q + j) = k - j - q := by abel
    simp [phaseWeight, h4]
  refine ⟨E, fun k => c (k - j), ?_, fun k hk => ?_, fun k hk => ?_, ?_⟩
  · change X (j - j) = _
    rw [sub_self, hX0]
  · change X (k - j) = _
    rw [hX _ (sub_ne_zero.mpr hk), freq_sub]
  · rw [hshift, ← freq_sub]
    exact hdiv _
  · rw [hshift, sub_self, hmean]

end BoundaryLayers.RegShifted
