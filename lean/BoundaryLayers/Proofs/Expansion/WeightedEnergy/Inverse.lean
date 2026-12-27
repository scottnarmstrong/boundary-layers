/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.WeightedEnergy.Near
public import BoundaryLayers.Proofs.Expansion.WeightedEnergy.Kernel
import BoundaryLayers.Proofs.Expansion.JetCalculus.Conversion
import BoundaryLayers.Proofs.Cell.Fourier.Main
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import all BoundaryLayers.Proofs.Cell.FourierNorms.FourierNorms
import all BoundaryLayers.Proofs.Cell.ProjectedFourier.ProjectedFourier
import all BoundaryLayers.Proofs.Phase.MovingCalculusAndModalGreen.MovingCalculus

/-! The inverse of the derivatives orthogonal to `ν`, away from the free modes, on functions of `(y,t)`. It costs
the factor `H T` and `σ` derivatives in `L²` of one period, at every depth. Expansion paper, (6.8). -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.WeightedEnergy

variable {d m : ℕ}

/-! ## Fourier coefficients at a fixed depth -/

/-- The Fourier coefficients in the phase of one component, at the depth `t`. -/
@[expose] public def coeff (f : LiftFunction d m) (α : Fin m) (k : Fin d → ℤ) (t : ℝ) : ℂ :=
  cellCoeff (fun y => ((f (y, t) α : ℝ) : ℂ)) k

private theorem component_smooth {f : LiftFunction d m} (hf : Near f) (α : Fin m) {t : ℝ} (ht : 0 ≤ t) :
    TorusSmooth fun y => ((f (y, t) α : ℝ) : ℂ) := smooth_component (hf.slice ht) α

private theorem character_mul_integrable {u : Point d → ℂ} (hu : TorusSmooth u) (k : Fin d → ℤ) :
    Integrable (fun x => cellCharacter (-k) x * u x) (torus d) :=
  (((TorusCharacterCalc.proof d (-k)).1.1.continuous.mul hu.1.continuous).continuousOn.integrableOn_compact
    compactCell).mono_set cellSubset

public theorem coeff_congr {f g : LiftFunction d m} (h : EqOn f g (cylinder d)) (α : Fin m) (k : Fin d → ℤ) {t : ℝ}
    (ht : 0 ≤ t) : coeff f α k t = coeff g α k t := by
  unfold coeff
  congr 1
  funext y
  rw [h (show (y, t) ∈ cylinder d from ht)]

public theorem coeff_add {f g : LiftFunction d m} (hf : Near f) (hg : Near g) (α : Fin m) (k : Fin d → ℤ) {t : ℝ}
    (ht : 0 ≤ t) : coeff (fun z => f z + g z) α k t = coeff f α k t + coeff g α k t := by
  unfold coeff cellCoeff average
  rw [← integral_add (character_mul_integrable (component_smooth hf α ht) k)
    (character_mul_integrable (component_smooth hg α ht) k)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [PiLp.add_apply, Complex.ofReal_add, mul_add]

public theorem coeff_const_smul (f : LiftFunction d m) (c : ℝ) (α : Fin m) (k : Fin d → ℤ) (t : ℝ) :
    coeff (fun z => c • f z) α k t = c * coeff f α k t := by
  unfold coeff cellCoeff average
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

public theorem coeff_sub {f g : LiftFunction d m} (hf : Near f) (hg : Near g) (α : Fin m) (k : Fin d → ℤ) {t : ℝ}
    (ht : 0 ≤ t) : coeff (fun z => f z - g z) α k t = coeff f α k t - coeff g α k t := by
  have h := coeff_add hf (hg.const_smul (-1)) α k ht
  rw [coeff_const_smul] at h
  simp only [neg_smul, one_smul, ← sub_eq_add_neg] at h
  rw [h]
  push_cast
  ring

public theorem coeff_zero (α : Fin m) (k : Fin d → ℤ) (t : ℝ) :
    coeff (fun _ => (0 : Value m)) α k t = 0 := by
  simp [coeff, cellCoeff, average]

public theorem coeff_sum {ι : Type*} (s : Finset ι) {f : ι → LiftFunction d m} (hf : ∀ i ∈ s, Near (f i))
    (α : Fin m) (k : Fin d → ℤ) {t : ℝ} (ht : 0 ≤ t) :
    coeff (fun z => ∑ i ∈ s, f i z) α k t = ∑ i ∈ s, coeff (f i) α k t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeff_zero α k t
  | insert i s hi ih =>
    have h' : ∀ j ∈ s, Near (f j) := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [coeff_add (hf i (Finset.mem_insert_self i s)) (Near.sum s h') α k ht, ih h']

/-- Derivatives in the phase multiply the coefficients. -/
public theorem coeff_dir {f : LiftFunction d m} (hf : Near f) (v : Point d) (α : Fin m) (k : Fin d → ℤ) {t : ℝ}
    (ht : 0 ≤ t) : coeff (fun z => fderiv ℝ f z (v, 0)) α k t = cellSymbol k v * coeff f α k t := by
  have h := TorusFourierDerivative.proof d _ (component_smooth hf α ht) v k
  rw [coeff, coeff, ← h]
  congr 1
  funext y
  have hL : HasFDerivAt (fun x : Point d => (x, t))
      ((ContinuousLinearMap.id ℝ (Point d)).prod (0 : Point d →L[ℝ] ℝ)) y :=
    (hasFDerivAt_id y).prodMk (hasFDerivAt_const t y)
  have hd := (complexComponent α).hasFDerivAt.comp y
    (((hf.at (show (y, t) ∈ cylinder d from ht)).differentiableAt (by simp)).hasFDerivAt.comp y hL)
  exact (congrArg (fun D : Point d →L[ℝ] ℂ => D v) hd.fderiv).symm

private theorem symbol_basis_sq (k : Fin d → ℤ) (i : Fin d) :
    cellSymbol k (basis i) * cellSymbol k (basis i) = -(((2 * Real.pi) ^ 2 * lattice k i ^ 2 : ℝ) : ℂ) := by
  have h : inner ℝ (lattice k) (basis i) = lattice k i := by simp [basis, EuclideanSpace.inner_single_right]
  rw [cellSymbol, h]
  have : ((2 * Real.pi * lattice k i : ℝ) : ℂ) * ((2 * Real.pi * lattice k i : ℝ) : ℂ) =
      (((2 * Real.pi) ^ 2 * lattice k i ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [← this]
  linear_combination ((2 * Real.pi * lattice k i : ℝ) : ℂ) * ((2 * Real.pi * lattice k i : ℝ) : ℂ) * Complex.I_mul_I

private theorem coeff_lap {f : LiftFunction d m} (hf : Near f) (α : Fin m) (k : Fin d → ℤ) {t : ℝ} (ht : 0 ≤ t) :
    coeff (lap f) α k t = damp k * coeff f α k t := by
  unfold lap
  rw [coeff_sub hf (Near.sum _ fun i _ => (hf.dir _).dir _) α k ht,
    coeff_sum _ (fun i _ => (hf.dir _).dir _) α k ht]
  have h (i : Fin d) : coeff (fun z => fderiv ℝ (fun w => fderiv ℝ f w (basis i, 0)) z (basis i, 0)) α k t =
      -(((2 * Real.pi) ^ 2 * lattice k i ^ 2 : ℝ) : ℂ) * coeff f α k t := by
    rw [coeff_dir (hf.dir _) _ α k ht, coeff_dir hf _ α k ht, ← mul_assoc, symbol_basis_sq]
  have hn : ∑ i, (2 * Real.pi) ^ 2 * lattice k i ^ 2 = (2 * Real.pi * ‖lattice k‖) ^ 2 := by
    rw [← Finset.mul_sum, mul_pow (2 * Real.pi) ‖lattice k‖, EuclideanSpace.real_norm_sq_eq]
  simp only [h, ← Finset.sum_mul, Finset.sum_neg_distrib, ← Complex.ofReal_sum, hn, damp]
  push_cast
  ring

private theorem coeff_lapN {f : LiftFunction d m} (hf : Near f) (N : ℕ) (α : Fin m) (k : Fin d → ℤ) {t : ℝ}
    (ht : 0 ≤ t) : coeff (lapN N f) α k t = (damp k : ℂ) ^ N * coeff f α k t := by
  induction N with
  | zero => simp [lapN]
  | succ N ih => rw [lapN_succ, coeff_lap (hf.lapN N) α k ht, ih, pow_succ']; ring

/-- Functions with the same coefficients at all depths agree on the cylinder. -/
public theorem eqOn_of_coeff {f g : LiftFunction d m} (hf : Near f) (hg : Near g)
    (h : ∀ α k t, 0 ≤ t → coeff f α k t = coeff g α k t) : EqOn f g (cylinder d) := by
  rintro ⟨y, t⟩ ht
  ext α
  have h1 := TorusFourierInversion.proof d _ (component_smooth hf α ht) y
  have h2 := TorusFourierInversion.proof d _ (component_smooth hg α ht) y
  have h3 : (fun k => cellCoeff (fun y => ((f (y, t) α : ℝ) : ℂ)) k * cellCharacter k y) =
      fun k => cellCoeff (fun y => ((g (y, t) α : ℝ) : ℂ)) k * cellCharacter k y := by
    funext k
    exact congrArg (· * _) (h α k t ht)
  rw [h3] at h1
  exact Complex.ofReal_injective (h1.unique h2)

/-! ## The inverse -/

/-- `u` is the inverse of the derivatives orthogonal to `ν`, component `i`, applied to `f`. -/
@[expose] public def IsInverse (ν : Point d) (i : Fin d) (f u : LiftFunction d m) : Prop :=
  Near u ∧ ∀ α k t, 0 ≤ t → coeff u α k t = symbol ν i k * coeff f α k t

variable {H T : ℝ} {σ : ℕ} {ν : Point d}

private theorem coeff_conv {i : Fin d} {N : ℕ} (hs : Summable fun k => ‖kernelCoeff ν i N k‖) {f : LiftFunction d m}
    (hf : Near f) (α : Fin m) (k : Fin d → ℤ) {t : ℝ} (ht : 0 ≤ t) :
    coeff (conv (kernel ν i N) (lapN N f)) α k t = symbol ν i k * coeff f α k t := by
  have hg := hf.lapN N
  have hc (y : Point d) : ((conv (kernel ν i N) (lapN N f) (y, t) α : ℝ) : ℂ) =
      ∫ x, (kernel ν i N x : ℂ) * ((lapN N f (y - x, t) α : ℝ) : ℂ) ∂torus d := by
    have hi : Integrable (fun x => kernel ν i N x • lapN N f (y - x, t)) (torus d) := by
      have hco : Continuous fun x => kernel ν i N x • lapN N f (y - x, t) :=
        (kernel_continuous hs).smul ((hg.slice ht).1.continuous.comp (by fun_prop))
      exact (hco.continuousOn.integrableOn_compact compactCell).mono_set cellSubset
    have h := (complexComponent α).integral_comp_comm hi
    refine h.symm.trans (integral_congr_ae (.of_forall fun x => ?_))
    change ((kernel ν i N x * lapN N f (y - x, t) α : ℝ) : ℂ) = _
    rw [Complex.ofReal_mul]
  unfold coeff
  simp only [hc]
  rw [(kernel_convolution_coeff hs (component_smooth hg α ht)).2 k]
  change kernelCoeff ν i N k * coeff (lapN N f) α k t = _
  rw [coeff_lapN hf N α k ht, ← mul_assoc, kernelCoeff_mul_damp]
  rfl

/-- The inverse exists. -/
public theorem exists_inverse (hH : 1 ≤ H) (hT : 1 ≤ T) (gap : ModeGap H σ ν T) (i : Fin d) {f : LiftFunction d m}
    (hf : Near f) : ∃ u, IsInverse ν i f u ∧
      ∀ v, IsInverse ν i (fun z => fderiv ℝ f z v) (fun z => fderiv ℝ u z v) := by
  have hs := kernelCoeff_summable hH hT gap i
  obtain ⟨u, hu, hcu, hdu⟩ := (hf.lapN (σ + d)).conv (kernel_continuous hs)
  refine ⟨u, ⟨hu, fun α k t ht => ?_⟩, fun v => ⟨hu.dir v, fun α k t ht => ?_⟩⟩
  · rw [← coeff_congr hcu α k ht, coeff_conv hs hf α k ht]
  · have h : EqOn (conv (kernel ν i (σ + d)) fun w => fderiv ℝ (lapN (σ + d) f) w v)
        (conv (kernel ν i (σ + d)) (lapN (σ + d) fun w => fderiv ℝ f w v)) (cylinder d) := by
      intro z hz
      refine integral_congr_ae (.of_forall fun x => ?_)
      exact congrArg _ (fderiv_lapN hf v (σ + d) (show (z.1 - x, z.2) ∈ cylinder d from hz))
    rw [coeff_congr (hdu v) α k ht, coeff_congr h α k ht, coeff_conv hs (hf.dir v) α k ht]

/-- The derivatives of the inverse are the inverses of the derivatives. -/
public theorem IsInverse.dir (hH : 1 ≤ H) (hT : 1 ≤ T) (gap : ModeGap H σ ν T) {i : Fin d} {f u : LiftFunction d m}
    (hf : Near f) (hu : IsInverse ν i f u) (v : Point d × ℝ) :
    IsInverse ν i (fun z => fderiv ℝ f z v) (fun z => fderiv ℝ u z v) := by
  obtain ⟨w, hw, hdw⟩ := exists_inverse hH hT gap i hf
  have he : EqOn u w (cylinder d) := eqOn_of_coeff hu.1 hw.1 fun α k t ht => by rw [hu.2 α k t ht, hw.2 α k t ht]
  have he' : EqOn (fun z => fderiv ℝ u z v) (fun z => fderiv ℝ w z v) (cylinder d) := fun z hz =>
    congrArg (fun L : Point d × ℝ →L[ℝ] Value m => L v) (fderiv_eqOn hu.1.1 hw.1.1 he hz)
  exact ⟨hu.1.dir v, fun α k t ht => by rw [coeff_congr he' α k ht, (hdw v).2 α k t ht]⟩

/-! ## The bound on one period -/

private theorem norm_slice_derivative {f : LiftFunction d m} (hf : Near f) {t : ℝ} (ht : 0 ≤ t) (w : List (Fin d))
    (y : Point d) : ‖cellDerivs w (fun y => f (y, t)) y‖ ≤ ‖iteratedFDeriv ℝ w.length f (y, t)‖ := by
  let L : Point d →L[ℝ] Point d × ℝ := ContinuousLinearMap.inl ℝ (Point d) ℝ
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_inl_le_one ℝ (Point d) ℝ
  have h1 := JetBound.iteratedFDeriv_comp_eq (hf.at (show (y, t) ∈ cylinder d from ht)) L w.length
  have h2 : (fun h => f ((y, t) + L h)) = fun h => (fun x => f (x, t)) (y + h) := by
    funext h
    simp [L]
  have h3 := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := fun x => f (x, t)) w.length y (0 : Point d)
  rw [h2, h3, add_zero] at h1
  rw [JetBound.cellDerivs_eq_iteratedFDeriv (hf.slice ht).1, ← h1]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  have hb (i : Fin d) : ‖(basis i : Point d)‖ = 1 := by simp [basis]
  simp only [hb, Finset.prod_const_one, mul_one]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => hL)

private theorem average_norm_sq {u : Field d m} (hu : TorusSmooth u) :
    average (fun y => ‖u y‖ ^ 2) = ∑ α, average fun y => ‖((u y α : ℝ) : ℂ)‖ ^ 2 := by
  have hi (α : Fin m) : Integrable (fun y => ‖((u y α : ℝ) : ℂ)‖ ^ 2) (torus d) :=
    (TorusParseval.proof d _ (smooth_component hu α)).1
  unfold average
  rw [← integral_finsetSum _ fun α _ => hi α]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [Complex.norm_real, EuclideanSpace.norm_sq_eq]

/-- The inverse costs the factor `H T` and `σ` derivatives in `L²` of one period. -/
public theorem IsInverse.slice_bound (hH : 1 ≤ H) (hT : 1 ≤ T) (gap : ModeGap H σ ν T) {i : Fin d}
    {f u : LiftFunction d m} (hf : Near f) (hu : IsInverse ν i f u) {t : ℝ} (ht : 0 ≤ t) :
    average (fun y => ‖u (y, t)‖ ^ 2) ≤
      (H * T) ^ 2 * (d : ℝ) ^ σ * average fun y => ‖iteratedFDeriv ℝ σ f (y, t)‖ ^ 2 := by
  let W := Fin σ → Fin d
  have hfs := hf.slice ht
  have hw (w : W) : TorusSmooth (cellDerivs (List.ofFn w) fun y => f (y, t)) :=
    ((TorusSmoothData.proof d _ hfs).1 _).1
  have h1 (α : Fin m) : average (fun y => ‖((u (y, t) α : ℝ) : ℂ)‖ ^ 2) ≤
      ∑ w : W, (H * T) ^ 2 * average fun y =>
        ‖((cellDerivs (List.ofFn w) (fun y => f (y, t)) y α : ℝ) : ℂ)‖ ^ 2 := by
    have hl := (TorusParseval.proof d _ (component_smooth hu.1 α ht)).2
    have hr : HasSum (fun k => ∑ w : W, (H * T) ^ 2 *
        ‖cellCoeff (fun y => ((cellDerivs (List.ofFn w) (fun y => f (y, t)) y α : ℝ) : ℂ)) k‖ ^ 2) _ :=
      hasSum_sum fun w _ => ((TorusParseval.proof d _ (smooth_component (hw w) α)).2).mul_left ((H * T) ^ 2)
    refine hasSum_le (fun k => ?_) hl hr
    have hc (w : W) : cellCoeff (fun y => ((cellDerivs (List.ofFn w) (fun y => f (y, t)) y α : ℝ) : ℂ)) k =
        wordSymbol k (List.ofFn w) * coeff f α k t := by
      have h2 := word_coeff TorusFourierDerivative.proof _ (component_smooth hf α ht) k (List.ofFn w)
      rw [coeff, ← h2]
      congr 1
      exact (cellDerivs_component hfs (List.ofFn w) α).symm
    change ‖coeff u α k t‖ ^ 2 ≤ _
    simp only [hc, norm_mul, mul_pow, ← mul_assoc, ← Finset.sum_mul]
    rw [← Finset.mul_sum, sum_word_symbols, hu.2 α k t ht, norm_mul, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_symbol_le hH hT gap i k).trans ?_) 2
    have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    gcongr
    exact le_mul_of_one_le_left (norm_nonneg _) hpi
  have hint (w : W) : Integrable (fun y => ‖cellDerivs (List.ofFn w) (fun y => f (y, t)) y‖ ^ 2) (torus d) :=
    (((hw w).1.continuous.norm.pow 2).continuousOn.integrableOn_compact compactCell).mono_set cellSubset
  have hcont : Continuous fun y => ‖iteratedFDeriv ℝ σ f (y, t)‖ ^ 2 := by
    refine (Continuous.norm (continuous_iff_continuousAt.mpr fun y => ?_)).pow 2
    have h1 : ContinuousAt (iteratedFDeriv ℝ σ f) (y, t) :=
      (hf.at (show (y, t) ∈ cylinder d from ht)).continuousAt_iteratedFDeriv (by simp)
    exact h1.comp (f := fun y : Point d => (y, t)) (by fun_prop)
  calc average (fun y => ‖u (y, t)‖ ^ 2) = ∑ α, average fun y => ‖((u (y, t) α : ℝ) : ℂ)‖ ^ 2 :=
        average_norm_sq (hu.1.slice ht)
    _ ≤ ∑ α, ∑ w : W, (H * T) ^ 2 * average fun y =>
        ‖((cellDerivs (List.ofFn w) (fun y => f (y, t)) y α : ℝ) : ℂ)‖ ^ 2 := Finset.sum_le_sum fun α _ => h1 α
    _ = ∑ w : W, (H * T) ^ 2 * average fun y => ‖cellDerivs (List.ofFn w) (fun y => f (y, t)) y‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [average_norm_sq (hw w), Finset.mul_sum]
    _ ≤ ∑ _w : W, (H * T) ^ 2 * average fun y => ‖iteratedFDeriv ℝ σ f (y, t)‖ ^ 2 := by
        refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        refine integral_mono (hint w) ((hcont.continuousOn.integrableOn_compact compactCell).mono_set cellSubset)
          fun y => ?_
        have h := norm_slice_derivative hf ht (List.ofFn w) y
        rw [List.length_ofFn] at h
        exact pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end BoundaryLayers.WeightedEnergy
