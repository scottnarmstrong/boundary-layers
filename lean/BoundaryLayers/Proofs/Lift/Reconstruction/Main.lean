/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Lift.Reconstruction.Reconstruction
import BoundaryLayers.Proofs.Cell.Fourier.Main
import BoundaryLayers.Proofs.Cell.FourierNorms.Synthesis
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Reconstruction from the vertical primitive and the nonzero projected modes.
SZ16 L787–813 and L1029–1036, SZ17 L560–612. -/

open MeasureTheory Set Filter
open scoped ContDiff BigOperators ENNReal

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem direction_smooth {f : Point d → ℂ} (hf : TorusSmooth f) (v : Point d) :
    TorusSmooth (fun x => fderiv ℝ f x v) := by
  refine ⟨(hf.1.fderiv_right (by simp)).clm_apply contDiff_const, ?_⟩
  intro x k
  have he : (fun y => f (y + lattice k)) = f := funext (hf.2 · k)
  change fderiv ℝ f (x + lattice k) v = fderiv ℝ f x v
  rw [← fderiv_comp_add_right (lattice k), he]

private theorem symbol_proj (n : Point d) (k : Fin d → ℤ) (i : Fin d) :
    cellSymbol k (project n (basis i)) =
      ((2 * Real.pi : ℝ) : ℂ) * Complex.I * (project n (lattice k) i : ℂ) := by
  rw [cellSymbol, project_symmetric, real_inner_comm (basis i) (project n (lattice k)),
    inner_basis_left]
  push_cast
  ring

private theorem lattice_nonzero {k : Fin d → ℤ} (hk : k ≠ 0) : lattice k ≠ 0 := by
  intro h
  apply hk
  funext i
  have hi := congrArg (fun x : Point d => x i) h
  change (k i : ℝ) = 0 at hi
  exact_mod_cast hi

private theorem norm_proj_symbol_lower (n : Point d) {κ : ℝ} (hκ : 0 < κ)
    (hl : ∀ k : Fin d → ℤ, k ≠ 0 → κ * ‖lattice k‖ ^ (-2 : ℝ) ≤ ‖project n (lattice k)‖)
    (k : Fin d → ℤ) (hk : k ≠ 0) :
    0 < ‖project n (lattice k)‖ ∧
      ‖project n (lattice k)‖⁻¹ ≤ κ⁻¹ * cellWeight k ^ 2 := by
  have hlen := norm_pos_iff.mpr (lattice_nonzero hk)
  have hb : κ / ‖lattice k‖ ^ 2 ≤ ‖project n (lattice k)‖ := by
    simpa [Real.rpow_neg hlen.le, Real.rpow_two, div_eq_mul_inv] using hl k hk
  have hp := (div_pos hκ (sq_pos_of_pos hlen)).trans_le hb
  refine ⟨hp, ?_⟩
  calc
    _ ≤ (κ / ‖lattice k‖ ^ 2)⁻¹ := inv_anti₀ (div_pos hκ (sq_pos_of_pos hlen)) hb
    _ = κ⁻¹ * ‖lattice k‖ ^ 2 := by rw [inv_div, div_eq_mul_inv, mul_comm]
    _ ≤ κ⁻¹ * cellWeight k ^ 2 := by
      gcongr
      exact le_add_of_nonneg_left zero_le_one

private theorem coeff_zero (f : Point d → ℂ) : cellCoeff f 0 = average f := by
  simp [cellCoeff, cellCharacter, UnitAddTorus.mFourier_zero]

/-- Invert only the nonzero projected modes. SZ16 L791–795 and L1029–1036. -/
private theorem projected_periodic_primitive (hSynth : TorusFourierSynthesis.Stmt)
    (n : Point d) (hn : Diophantine n) (S : Fin d → Point d → ℂ)
    (hS : ∀ i, TorusSmooth (S i)) (hm : ∀ i, average (S i) = 0)
    (hc : ∀ i j x, fderiv ℝ (S j) x (project n (basis i)) =
      fderiv ℝ (S i) x (project n (basis j))) :
    ∃ v : Point d → ℂ, TorusSmooth v ∧ average v = 0 ∧
      ∀ i x, fderiv ℝ v x (project n (basis i)) = S i x := by
  classical
  obtain ⟨_, κ, hκ, hl⟩ := hn
  let b := fun i k => cellCoeff (S i) k
  let p := fun k => project n (lattice k)
  let C : ℂ := ((2 * Real.pi : ℝ) : ℂ) * Complex.I
  let a := fun k => if k = 0 then 0 else
    (∑ i, (p k i : ℂ) * b i k) / (C * (‖p k‖ ^ 2 : ℝ))
  have hc' (i j : Fin d) (k : Fin d → ℤ) :
      cellSymbol k (project n (basis i)) * b j k =
        cellSymbol k (project n (basis j)) * b i k := by
    rw [← TorusFourierDerivative.proof d (S j) (hS j), ← TorusFourierDerivative.proof d (S i) (hS i)]
    exact congrArg (fun f => cellCoeff f k) (funext (hc i j))
  have hCn : ‖C‖ = 2 * Real.pi := by simp [C, abs_of_pos Real.pi_pos]
  have hC : C ≠ 0 := norm_pos_iff.mp (by rw [hCn]; positivity)
  have hmult (i : Fin d) (k : Fin d → ℤ) : cellSymbol k (project n (basis i)) * a k = b i k := by
    by_cases hk : k = 0
    · subst k
      simp [a, b, coeff_zero, hm]
    have hp := (norm_proj_symbol_lower n hκ hl k hk).1
    have hsq : (∑ j, (p k j : ℂ) * (p k j : ℂ)) = (‖p k‖ ^ 2 : ℝ) := by
      have hR : (∑ j, p k j * p k j) = ‖p k‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp [Real.norm_eq_abs, sq_abs, ← pow_two]
      exact_mod_cast hR
    have hpb (j : Fin d) : (p k i : ℂ) * b j k = (p k j : ℂ) * b i k := by
      apply mul_left_cancel₀ hC
      have he := hc' i j k
      rw [symbol_proj, symbol_proj] at he
      change (C * (p k i : ℂ)) * b j k = (C * (p k j : ℂ)) * b i k at he
      simpa only [mul_assoc] using he
    have hak : a k = (∑ j, (p k j : ℂ) * b j k) / (C * (‖p k‖ ^ 2 : ℝ)) := ite_eq_right hk
    rw [hak, symbol_proj, ← mul_div_assoc]
    apply (div_eq_iff (mul_ne_zero hC (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hp).ne'))).mpr
    calc
      _ = C * (∑ j, (p k j : ℂ) * ((p k i : ℂ) * b j k)) := by
        rw [mul_assoc, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by ring
      _ = b i k * (C * (‖p k‖ ^ 2 : ℝ)) := by
        simp_rw [hpb, ← mul_assoc, ← Finset.sum_mul, hsq]
        ring
  have hbound (k : Fin d → ℤ) : ‖a k‖ ≤ κ⁻¹ * cellWeight k ^ 2 * ∑ i, ‖b i k‖ := by
    by_cases hk : k = 0
    · simp only [a, hk, ite_true, norm_zero]
      positivity
    obtain ⟨hp, hb⟩ := norm_proj_symbol_lower n hκ hl k hk
    have hC1 : 1 ≤ 2 * Real.pi := by linarith [Real.one_le_pi_div_two]
    have hnum : ‖∑ i, (p k i : ℂ) * b i k‖ ≤ ‖p k‖ * ∑ i, ‖b i k‖ := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (p k) i) (norm_nonneg _)
    simp only [a, ite_eq_right hk, norm_div, norm_mul, hCn, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖p k‖)]
    calc
      _ ≤ (‖p k‖ * ∑ i, ‖b i k‖) / ‖p k‖ ^ 2 :=
        (div_le_div_of_nonneg_right hnum (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hp)
            (le_mul_of_one_le_left (sq_nonneg _) hC1))
      _ = ‖p k‖⁻¹ * ∑ i, ‖b i k‖ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hb (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have ha (r : ℕ) : Summable (fun k => cellWeight k ^ r * ‖a k‖) := by
    have hs (i : Fin d) : Summable (fun k => cellWeight k ^ (r + 2) * ‖b i k‖) := by
      obtain ⟨M, _, hM⟩ := (TorusSmoothData.proof d (S i) (hS i)).2 (r + 2 + d + 2)
      obtain ⟨B, _, hB⟩ := TorusFourierDecay.proof d (r + 2)
      exact (hB (S i) M (hS i) hM).1
    apply Summable.of_nonneg_of_le (fun k => by unfold cellWeight; positivity)
      (f := fun k => κ⁻¹ * ∑ i, cellWeight k ^ (r + 2) * ‖b i k‖)
    · intro k
      rw [← Finset.mul_sum, pow_add]
      convert mul_le_mul_of_nonneg_left (hbound k) (show 0 ≤ cellWeight k ^ r by unfold cellWeight; positivity)
        using 1
      ring
    · exact (hasSum_sum (fun i _ => (hs i).hasSum)).summable.mul_left _
  let v := fun x : Point d => ∑' k, a k * cellCharacter k x
  obtain ⟨hv, hcV, _⟩ := hSynth d a ha
  refine ⟨v, hv, ?_, ?_⟩
  · have he : cellCoeff v 0 = a 0 := hcV 0
    simpa only [coeff_zero, a, ite_self, ite_true] using he
  · intro i x
    let g := fun y => fderiv ℝ v y (project n (basis i))
    have hcoeff (k : Fin d → ℤ) : cellCoeff g k = cellCoeff (S i) k := by
      rw [TorusFourierDerivative.proof d v hv, hcV]
      exact hmult i k
    exact ((TorusFourierInversion.proof d g (direction_smooth hv _) x).congr_fun
      (fun k => by rw [hcoeff])).unique (TorusFourierInversion.proof d (S i) (hS i) x)

private def weightedRows (w : Point d) (F : Fin d → LiftFunction d m) : LiftFunction d m :=
  fun z => ∑ i, w i • F i z

private theorem weighted_smooth (w : Point d) {F : Fin d → LiftFunction d m}
    (h : ∀ i, SmoothNear (cylinder d) (F i)) : SmoothNear (cylinder d) (weightedRows w F) := by
  classical
  choose U hU hsub hs using h
  exact ⟨⋂ i, U i, isOpen_iInter_of_finite hU, fun z hz => mem_iInter.mpr fun i => hsub i hz,
    ContDiffOn.sum fun i _ => ((hs i).mono (iInter_subset _ _)).const_smul _⟩

private theorem weighted_derivative (w : Point d) {F : Fin d → LiftFunction d m}
    {z : Point d × ℝ} (h : ∀ i, DifferentiableAt ℝ (F i) z) (e : Point d × ℝ) :
    fderiv ℝ (weightedRows w F) z e = ∑ i, w i • fderiv ℝ (F i) z e := by
  classical
  unfold weightedRows
  rw [fderiv_fun_sum (A := fun i y => w i • F i y) (fun i _ => (h i).const_smul (w i))]
  simp_rw [fderiv_fun_const_smul (h _), sum_apply, smul_apply]

private theorem weighted_curl (n v w : Point d) {F : Fin d → LiftFunction d m}
    {z : Point d × ℝ} (h : ∀ i, DifferentiableAt ℝ (F i) z)
    (hc : ∀ i j, liftDeriv n i (F j) z = liftDeriv n j (F i) z) :
    fderiv ℝ (weightedRows v F) z (liftDirection n w) =
      fderiv ℝ (weightedRows w F) z (liftDirection n v) := by
  rw [weighted_derivative v h, weighted_derivative w h, ← sum_liftDirection n v, ← sum_liftDirection n w]
  simp only [map_sum, map_smul, Finset.smul_sum, liftDirection_basis]
  change (∑ j, ∑ i, v j • (w i • liftDeriv n i (F j) z)) =
    ∑ i, ∑ j, w i • (v j • liftDeriv n j (F i) z)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hc i j, smul_comm]

private theorem liftDirection_normal (n : Point d) (hn : ‖n‖ = 1) :
    liftDirection n n = (0, -1) := by simp [liftDirection, project, hn]

private theorem liftDirection_projected (n v : Point d) (hn : ‖n‖ = 1) :
    liftDirection n (project n v) = (project n v, 0) := by
  simp [liftDirection, (project_unit n v hn).1, (project_unit n v hn).2]

private theorem projected_split (n : Point d) (F : Fin d → LiftFunction d m) (i : Fin d)
    (z : Point d × ℝ) :
    weightedRows (project n (basis i)) F z + n i • weightedRows n F z = F i z := by
  classical
  have h (j : Fin d) : project n (basis i) j = basis i j - n i * n j := by
    change (basis i - inner ℝ n (basis i) • n) j = _
    rw [real_inner_comm (basis i) n, inner_basis_left]
    rfl
  simp only [weightedRows, h, sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
  rw [sub_add_cancel]
  simp [basis, eq_comm (b := i)]

private theorem real_phase_primitive (hSynth : TorusFourierSynthesis.Stmt) (n : Point d)
    (hn : Diophantine n) (S : Fin d → Field d m) (hS : ∀ i, TorusSmooth (S i))
    (hm : ∀ i, average (S i) = 0)
    (hc : ∀ i j θ, fderiv ℝ (S j) θ (project n (basis i)) =
      fderiv ℝ (S i) θ (project n (basis j))) :
    ∃ v : Field d m, TorusSmooth v ∧ average v = 0 ∧
      ∀ i θ, fderiv ℝ v θ (project n (basis i)) = S i θ := by
  let L (α : Fin m) := Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin m => ℝ) α)
  let G (α : Fin m) (i : Fin d) := L α ∘ S i
  have hG α i : TorusSmooth (G α i) :=
    ⟨(L α).contDiff.comp (hS i).1, fun x k => congrArg (L α) ((hS i).2 x k)⟩
  have hGm α i : average (G α i) = 0 := by
    have hI : Integrable (S i) (torus d) := ((TorusSmoothData.proof d _ (hS i)).1 []).2
    change (∫ x, L α (S i x) ∂torus d) = 0
    rw [(L α).integral_comp_comm hI]
    change L α (average (S i)) = 0
    rw [hm i, map_zero]
  have hD α i θ (v : Point d) :
      fderiv ℝ (G α i) θ v = L α (fderiv ℝ (S i) θ v) := by
    have hd := (L α).hasFDerivAt.comp θ (((hS i).1.differentiable (by simp)) θ).hasFDerivAt
    rw [hd.fderiv]
    rfl
  choose u hu hu0 hud using fun α => projected_periodic_primitive hSynth n hn (G α)
    (hG α) (hGm α) (by intro i j θ; simp [hD, hc i j θ])
  let v : Field d m := fun θ => vec (fun α => (u α θ).re)
  have hv : TorusSmooth v := by
    refine ⟨(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.contDiff.comp
      (contDiff_pi.2 fun α => Complex.reCLM.contDiff.comp (hu α).1), ?_⟩
    intro x k
    exact congrArg vec (funext fun α => congrArg Complex.re ((hu α).2 x k))
  refine ⟨v, hv, ?_, ?_⟩
  · ext α
    let P : Value m →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin m => ℝ) α
    have hi : Integrable v (torus d) := ((TorusSmoothData.proof d v hv).1 []).2
    change P (∫ θ, v θ ∂torus d) = 0
    rw [← P.integral_comp_comm hi]
    change (∫ θ, Complex.reCLM (u α θ) ∂torus d) = 0
    have hui : Integrable (u α) (torus d) := ((TorusSmoothData.proof d _ (hu α)).1 []).2
    rw [Complex.reCLM.integral_comp_comm hui]
    exact (congrArg Complex.re (hu0 α))
  · intro i θ
    ext α
    let P : Value m →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin m => ℝ) α
    have h := P.hasFDerivAt.comp θ ((hv.1.differentiable (by simp)) θ).hasFDerivAt
    have h' := Complex.reCLM.hasFDerivAt.comp θ ((hu α).1.differentiable (by simp) θ).hasFDerivAt
    have he : P ∘ v = Complex.reCLM ∘ u α := rfl
    rw [he] at h
    have hd := congrArg (fun A : Point d →L[ℝ] ℝ => A (project n (basis i))) (h.fderiv.symm.trans h'.fderiv)
    change (fderiv ℝ v θ (project n (basis i))) α = (S i θ) α
    exact hd.trans (congrArg Complex.re (hud α i θ))

private def depthPrimitive (R : LiftFunction d m) : LiftFunction d m :=
  fun z => ∫ q in Icc (0 : ℝ) 1, z.2 • R (z.1, z.2 * q)

/-- The affine change of variables sends the vertical primitive to a fixed unit interval. -/
private theorem depthPrimitive_calculus {R S : LiftFunction d m} (n : Point d) (i : Fin d)
    (hR : SmoothNear (cylinder d) R) (hS : SmoothNear (cylinder d) S)
    (hmix : ∀ z ∈ cylinder d,
      fderiv ℝ R z (project n (basis i), 0) = -fderiv ℝ S z (0, 1)) :
    SmoothNear (cylinder d) (depthPrimitive R) ∧
      ∀ z ∈ cylinder d,
        liftDeriv n i (depthPrimitive R) z = S (z.1, 0) - S z - n i • R z := by
  obtain ⟨O, hO, hsub, hOs⟩ := hR
  let Γ := fun y : (Point d × ℝ) × ℝ => (y.1.1, y.1.2 * y.2)
  let V : Set (Point d × ℝ) := {z | ∀ q ∈ Icc (0 : ℝ) 1, Γ (z, q) ∈ O}
  have hΓ : ContDiff ℝ ∞ Γ := by dsimp [Γ]; fun_prop
  have hV : IsOpen V := isOpen_segmentDomain isCompact_Icc (hO.preimage hΓ.continuous)
  have hΓC (z : Point d × ℝ) (hz : z ∈ cylinder d) (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) :
      Γ (z, q) ∈ cylinder d := mul_nonneg hz hq.1
  have hCV : cylinder d ⊆ V := fun z hz q hq => hsub (hΓC z hz q hq)
  let B := fun y : (Point d × ℝ) × ℝ => y.1.2 • R (Γ y)
  have hB : ContDiffOn ℝ ∞ B (Γ ⁻¹' O) :=
    (contDiff_snd.comp contDiff_fst).contDiffOn.smul
      (hOs.comp hΓ.contDiffOn (fun _ h => h))
  have hBo : IsOpen (Γ ⁻¹' O) := hO.preimage hΓ.continuous
  have hBn : SmoothNear (V ×ˢ Icc (0 : ℝ) 1) B :=
    ⟨Γ ⁻¹' O, hBo, fun z hz => hz.1 z.2 hz.2, hB⟩
  refine ⟨⟨V, hV, hCV, smooth_compactIntegral (μ := volume)
      isCompact_Icc measurableSet_Icc subset_rfl hV hBn⟩, ?_⟩
  intro z hz
  let e := (project n (basis i), -n i)
  have hB' : ContinuousOn (fun q => partialFirst B (z, q)) (Icc (0 : ℝ) 1) :=
    (((hB.fderiv_of_isOpen hBo (by simp) : ContDiffOn ℝ (0 : ℕ∞ω) (fderiv ℝ B) (Γ ⁻¹' O)
      ).continuousOn.clm_comp continuousOn_const).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun q hq => hCV hz q hq))
  have hInt := hB'.integrableOn_compact (μ := volume) isCompact_Icc
  have hder := hasFDerivAt_compactIntegral (μ := volume)
    isCompact_Icc measurableSet_Icc subset_rfl hV hBn (hCV hz)
  change HasFDerivAt (depthPrimitive R) _ z at hder
  have hval (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) :
      partialFirst B (z, q) e =
        -n i • R (z.1, z.2 * q) +
          z.2 • (fderiv ℝ R (z.1, z.2 * q) (project n (basis i), -n i * q)) := by
    let y := (z, q)
    have hx : Γ y ∈ cylinder d := hΓC z hz q hq
    have h := (smoothNear_at ⟨O, hO, hsub, hOs⟩ hx).differentiableAt (by simp)
    have ht := (ContinuousLinearMap.snd ℝ (Point d) ℝ).hasFDerivAt.comp y
      (ContinuousLinearMap.fst ℝ (Point d × ℝ) ℝ).hasFDerivAt
    have hθ := (ContinuousLinearMap.fst ℝ (Point d) ℝ).hasFDerivAt.comp y
      (ContinuousLinearMap.fst ℝ (Point d × ℝ) ℝ).hasFDerivAt
    have hq' := (ContinuousLinearMap.snd ℝ (Point d × ℝ) ℝ).hasFDerivAt (x := y)
    have hDB := ht.smul (h.hasFDerivAt.comp y (hθ.prodMk (ht.mul hq')))
    change HasFDerivAt B _ y at hDB
    rw [partialFirst, hDB.fderiv]
    simp [e, Γ, y, add_comm, mul_comm q]
  let g := fun q => S (z.1, z.2 * q) + (n i * q) • R (z.1, z.2 * q)
  have hg (q : ℝ) (hq : q ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt g (-partialFirst B (z, q) e) q := by
    rw [uIcc_of_le zero_le_one] at hq
    have hx := hΓC z hz q hq
    have hRs := (smoothNear_at ⟨O, hO, hsub, hOs⟩ hx).differentiableAt (by simp)
    have hSs := (smoothNear_at hS hx).differentiableAt (by simp)
    have htq : HasDerivAt (fun t => z.2 * t) z.2 q := by
      simpa using (hasDerivAt_id q).const_mul z.2
    have hr := (depth_derivative (θ := z.1) (t := z.2 * q) hRs).scomp q htq
    have hs := (depth_derivative (θ := z.1) (t := z.2 * q) hSs).scomp q htq
    have h := hs.add (((hasDerivAt_id q).const_mul (n i)).smul hr)
    change HasDerivAt g _ q at h
    convert h using 1
    rw [hval q hq, show (project n (basis i), -n i * q) =
      (project n (basis i), 0) - (n i * q) • ((0 : Point d), (1 : ℝ)) by
        ext <;> simp [Prod.sub_def, Prod.smul_mk]]
    rw [map_sub, map_smul, hmix _ hx]
    simp only [Γ, Function.comp_apply, id_eq, mul_one, smul_neg, smul_sub, neg_add_rev,
      neg_sub, neg_smul, neg_neg, smul_smul, mul_comm z.2]
    abel
  have hIg : IntervalIntegrable (fun q => -partialFirst B (z, q) e) volume 0 1 := by
    rw [intervalIntegrable_iff, uIoc_of_le zero_le_one]
    have hi : IntegrableOn (fun q => -partialFirst B (z, q) e) (Icc (0 : ℝ) 1) volume :=
      ((ContinuousLinearMap.apply ℝ (Value m) e).integrable_comp hInt).neg
    exact hi.mono_set Ioc_subset_Icc_self
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hg hIg
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc, integral_neg] at hFTC
  rw [liftDeriv, hder.fderiv]
  have hev : ((∫ q in Icc (0 : ℝ) 1, partialFirst B (z, q)) e) =
      ∫ q in Icc (0 : ℝ) 1, partialFirst B (z, q) e :=
    ((ContinuousLinearMap.apply ℝ (Value m) e).integral_comp_comm hInt).symm
  change _ = S (z.1, 0) - S z - n i • R z
  rw [hev, ← neg_neg (∫ q in Icc (0 : ℝ) 1, partialFirst B (z, q) e), hFTC]
  simp [g]
  abel

private theorem gradient_jets {n : Point d} {v : LiftFunction d m}
    {F : Fin d → LiftFunction d m} (hv : SmoothNear (cylinder d) v) (hF : LiftFluxData F)
    (he : ∀ i, EqOn (liftDeriv n i v) (F i) (cylinder d)) (i : Fin d) (r : ℕ) :
    MemLp (iteratedFDeriv ℝ r (liftDeriv n i v)) 2 (cylinderMeasure d) := by
  apply MemLp.ae_eq ?_ ((hF i).2.2 r)
  rw [cylinder_measure_restrict]
  filter_upwards [ae_restrict_mem ((cell_measurable d).prod measurableSet_Ioi)] with z hz
  have h : z ∈ cylinder d := hz.2.le
  have hv' : ContDiffAt ℝ r (liftDeriv n i v) z :=
    (smoothNear_at (smoothNear_direction hv (project n (basis i), -n i)) h).of_le (by simp)
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv (cylinder_uniqueDiff d)
    ((smoothNear_at (hF i).1 h).of_le (by simp : (r : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω))) h,
    ← iteratedFDerivWithin_eq_iteratedFDeriv (cylinder_uniqueDiff d) hv' h]
  exact iteratedFDerivWithin_congr (he i).symm h r

/-- Recover the normalized lifted potential after the projected energy identities. -/
public theorem LiftGradientRecover.of_inputs (hSynth : TorusFourierSynthesis.Stmt) :
    LiftGradientRecover.Stmt := by
  classical
  intro d m bc n hn hnD F hF hmem henergy
  obtain ⟨hcurl, hmean, htrace⟩ := LiftProjectedStructure.proof d m bc n hn F hF hmem henergy
  let R := weightedRows n F
  let S := fun i => weightedRows (project n (basis i)) F
  have hR : SmoothNear (cylinder d) R := weighted_smooth n (fun i => (hF i).1)
  have hS i : SmoothNear (cylinder d) (S i) := weighted_smooth _ (fun i => (hF i).1)
  have hdiff (z : Point d × ℝ) (hz : z ∈ cylinder d) (i : Fin d) :
      DifferentiableAt ℝ (F i) z := (smoothNear_at (hF i).1 hz).differentiableAt (by simp)
  have hSp i t (ht : 0 ≤ t) : Periodic (fun θ => S i (θ, t)) := fun θ k => by
    simp [S, weightedRows, (hF _).2.1 t ht θ k]
  obtain ⟨v₀, hv₀, hzero, hgrad, hD⟩ :
      ∃ v₀ : Field d m, TorusSmooth v₀ ∧ average v₀ = 0 ∧
        (∀ i θ, fderiv ℝ v₀ θ (project n (basis i)) = S i (θ, 0)) ∧
        (bc = .dirichlet → ∀ θ, v₀ θ = 0) := by
    cases bc
    · refine ⟨0, ⟨contDiff_const, fun _ _ => rfl⟩, by simp [average], ?_, fun _ _ => rfl⟩
      intro i θ
      rw [fderiv_zero, Pi.zero_apply, zero_apply]
      exact (htrace rfl i θ).symm
    · have hsFace i : TorusSmooth (fun θ => S i (θ, 0)) :=
        ⟨sliceSmooth (hS i) le_rfl, hSp i 0 le_rfl⟩
      obtain ⟨v, hv, hz, hg⟩ := real_phase_primitive hSynth n (hnD rfl) _ hsFace
        (fun i => hmean i 0 le_rfl) (by
          intro i j θ
          have hp : (θ, (0 : ℝ)) ∈ cylinder d := (le_rfl : (0 : ℝ) ≤ 0)
          rw [phase_derivative ((smoothNear_at (hS j) hp).differentiableAt (by simp)),
            phase_derivative ((smoothNear_at (hS i) hp).differentiableAt (by simp)),
            ← liftDirection_projected n (basis i) hn, ← liftDirection_projected n (basis j) hn]
          exact weighted_curl n _ _ (hdiff _ hp) (fun a b => hcurl a b θ 0 le_rfl))
      exact ⟨v, hv, hz, hg, by simp⟩
  have hm i (z : Point d × ℝ) (hz : z ∈ cylinder d) :
      fderiv ℝ R z (project n (basis i), 0) = -fderiv ℝ (S i) z (0, 1) := by
    have h := weighted_curl n n (project n (basis i)) (hdiff z hz)
      (fun j k => hcurl j k z.1 z.2 hz)
    rw [liftDirection_projected n (basis i) hn, liftDirection_normal n hn] at h
    rw [show ((0 : Point d), (-1 : ℝ)) = -((0 : Point d), (1 : ℝ)) by simp, map_neg] at h
    exact h
  have hP i := depthPrimitive_calculus n i hR (hS i) (hm i)
  let v : LiftFunction d m := fun z => v₀ z.1 - depthPrimitive R z
  have hv : SmoothNear (cylinder d) v := by
    have hd : 0 < d := by
      by_contra! hd
      have h0 := Nat.eq_zero_of_le_zero hd
      subst d
      have hn0 : n = 0 := by ext i; exact Fin.elim0 i
      simp [hn0] at hn
    obtain ⟨O, hO, hCO, hOs⟩ := (hP ⟨0, hd⟩).1
    exact ⟨O, hO, hCO, (hv₀.1.comp contDiff_fst).contDiffOn.sub hOs⟩
  have hDv (i : Fin d) : EqOn (liftDeriv n i v) (F i) (cylinder d) := by
    intro z hz
    have h := ((hv₀.1.differentiable (by simp) z.1).hasFDerivAt.comp z
      (ContinuousLinearMap.fst ℝ (Point d) ℝ).hasFDerivAt).sub
      ((smoothNear_at (hP i).1 hz).differentiableAt (by simp)).hasFDerivAt
    change HasFDerivAt v _ z at h
    rw [liftDeriv, h.fderiv]
    change fderiv ℝ v₀ z.1 (project n (basis i)) - liftDeriv n i (depthPrimitive R) z = F i z
    rw [hgrad, (hP i).2 z hz]
    rw [← projected_split n F i z]
    change S i (z.1, 0) - (S i (z.1, 0) - S i z - n i • R z) = S i z + n i • R z
    abel
  have hV0 (θ : Point d) : v (θ, 0) = v₀ θ := by simp [v, depthPrimitive]
  refine ⟨v, ⟨hv, ?_, gradient_jets hv hF hDv⟩,
    fun i θ t ht => hDv i (show (θ, t) ∈ cylinder d from ht), ?_, ?_, ?_⟩
  · intro t ht θ k
    change v₀ (θ + lattice k) - depthPrimitive R (θ + lattice k, t) =
      v₀ θ - depthPrimitive R (θ, t)
    rw [hv₀.2 θ k]
    unfold depthPrimitive
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro q hq
    simp [R, weightedRows, (hF _).2.1 _ (mul_nonneg ht hq.1) θ k]
  · simp_rw [hV0]
    exact ((TorusSmoothData.proof d v₀ hv₀).1 []).2
  · simpa only [hV0] using hzero
  · exact fun hbc θ => (hV0 θ).trans (hD hbc θ)

public theorem LiftGradientRecover.proof : LiftGradientRecover.Stmt :=
  LiftGradientRecover.of_inputs TorusFourierSynthesis.proof

end BoundaryLayers
