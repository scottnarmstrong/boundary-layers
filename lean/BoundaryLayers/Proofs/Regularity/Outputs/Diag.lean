/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Outputs

/-! Diagonal operators on arrays of Fourier coefficients, the supports of the outputs with finitely many modes, and the
image of a `PoleBound` under a linear map. Used for the theorem "The sphere". -/

@[expose] public section

open Set
open scoped ContDiff

noncomputable section

namespace BoundaryLayers

namespace RegOutputsAux

variable {d : ℕ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

omit [InnerProductSpace ℂ F] in
theorem norm_eq_phaseNorm (y : PhaseSeq d F) : ‖y‖ = phaseNorm 0 (⇑y) := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) y
  norm_num at h
  unfold phaseNorm phaseWeight
  simp only [zpow_zero, one_mul]
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

theorem weight_pos (s : ℤ) (k : PhaseMode d) : 0 < phaseWeight 1 s k := by
  unfold phaseWeight
  positivity

theorem memDiag (a : PhaseMode d → ℝ) (C : ℝ) (ha : ∀ k, |a k| ≤ C) (y : PhaseSeq d F) :
    Memℓp (fun k => a k • y k) 2 := by
  refine memℓp_gen ?_
  have hy := (lp.memℓp y).summable (p := 2) (by norm_num)
  norm_num at hy ⊢
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (hy.mul_left (C ^ 2))
  rw [norm_smul, Real.norm_eq_abs, mul_pow]
  gcongr
  exact ha k

/-- Multiplication of the entry `k` by `a k`. -/
def diagLin (a : PhaseMode d → ℝ) (C : ℝ) (ha : ∀ k, |a k| ≤ C) : PhaseSeq d F →ₗ[ℝ] PhaseSeq d F where
  toFun y := ⟨fun k => a k • y k, memDiag a C ha y⟩
  map_add' y z := by
    refine lp.ext (funext fun k => ?_)
    exact smul_add (a k) (y k) (z k)
  map_smul' c y := by
    refine lp.ext (funext fun k => ?_)
    exact smul_comm (a k) c (y k)

theorem diagLin_norm (a : PhaseMode d → ℝ) (C : ℝ) (hC : 0 ≤ C) (ha : ∀ k, |a k| ≤ C) (y : PhaseSeq d F) :
    ‖diagLin a C ha y‖ ≤ C * ‖y‖ := by
  refine lp.norm_le_of_tsum_le (p := 2) (by norm_num) (mul_nonneg hC (norm_nonneg _)) ?_
  have hy := (lp.memℓp y).summable (p := 2) (by norm_num)
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) y
  have hz := (lp.memℓp (diagLin a C ha y)).summable (p := 2) (by norm_num)
  norm_num at hy h hz ⊢
  rw [mul_pow, h, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k => ?_) hz (hy.mul_left _)
  change ‖a k • y k‖ ^ 2 ≤ C ^ 2 * ‖y k‖ ^ 2
  rw [norm_smul, Real.norm_eq_abs, mul_pow]
  gcongr
  exact ha k

def diag (a : PhaseMode d → ℝ) (C : ℝ) (hC : 0 ≤ C) (ha : ∀ k, |a k| ≤ C) : PhaseSeq d F →L[ℝ] PhaseSeq d F :=
  (diagLin a C ha).mkContinuous C (diagLin_norm a C hC ha)

@[simp] theorem diag_apply (a : PhaseMode d → ℝ) (C : ℝ) (hC : 0 ≤ C) (ha : ∀ k, |a k| ≤ C) (y : PhaseSeq d F)
    (k : PhaseMode d) : diag a C hC ha y k = a k • y k := rfl

theorem abs_inv_weight (s : ℕ) (k : PhaseMode d) : |(phaseWeight 1 s k)⁻¹| ≤ 1 := by
  rw [abs_of_nonneg (inv_nonneg.2 (weight_pos _ _).le)]
  refine inv_le_one_of_one_le₀ ?_
  unfold phaseWeight
  rw [zpow_natCast]
  exact one_le_pow₀ (by linarith [norm_nonneg (lattice k)])

/-- Division by the weight of order `s`. -/
def unweight (d : ℕ) (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] (s : ℕ) :
    PhaseSeq d F →L[ℝ] PhaseSeq d F :=
  diag (fun k => (phaseWeight 1 s k)⁻¹) 1 zero_le_one (abs_inv_weight s)

theorem unweight_injective (s : ℕ) : Function.Injective (unweight d F s) := by
  intro y z h
  refine lp.ext (funext fun k => ?_)
  have hk : (phaseWeight 1 s k)⁻¹ • y k = (phaseWeight 1 s k)⁻¹ • z k :=
    congrArg (fun w : PhaseSeq d F => w k) h
  exact smul_right_injective F (inv_ne_zero (weight_pos (d := d) s k).ne') hk

theorem mem_modeBall (R : ℕ) (k : PhaseMode d) : k ∈ modeBall d R ↔ ‖lattice k‖ ≤ R := by
  classical
  unfold modeBall
  rw [Finset.mem_filter, and_iff_right_iff_imp]
  intro h
  rw [Fintype.mem_piFinset]
  intro i
  have hi : |(k i : ℝ)| ≤ (R : ℝ) := by
    have := (PiLp.norm_apply_le (lattice k) i).trans h
    simpa [lattice, vec, Real.norm_eq_abs] using this
  rw [abs_le] at hi
  rw [Finset.mem_Icc]
  exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩

def ballWeight (R s : ℕ) (k : PhaseMode d) : ℝ := if k ∈ modeBall d R then phaseWeight 1 s k else 0

theorem abs_ballWeight (R s : ℕ) (k : PhaseMode d) : |ballWeight R s k| ≤ (1 + (R : ℝ)) ^ s := by
  unfold ballWeight
  split
  · next h =>
    rw [abs_of_nonneg (weight_pos _ _).le]
    unfold phaseWeight
    rw [zpow_natCast, one_mul]
    gcongr
    exact (mem_modeBall R k).1 h
  · rw [abs_zero]
    positivity

/-- The entries in the ball of radius `R`, multiplied by the weights of order `s`. -/
def weighted (d : ℕ) (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] (R s : ℕ) :
    PhaseSeq d F →L[ℝ] PhaseSeq d F :=
  diag (ballWeight R s) ((1 + (R : ℝ)) ^ s) (by positivity) (abs_ballWeight R s)

theorem weighted_norm_le (R s : ℕ) (y : PhaseSeq d F) : ‖weighted d F R s y‖ ≤ (1 + (R : ℝ)) ^ s * ‖y‖ :=
  diagLin_norm _ _ (by positivity) (abs_ballWeight R s) y

theorem weighted_apply {R s : ℕ} {y : PhaseSeq d F} (hy : ∀ k, k ∉ modeBall d R → y k = 0) (k : PhaseMode d) :
    weighted d F R s y k = phaseWeight 1 s k • y k := by
  change ballWeight R s k • y k = _
  unfold ballWeight
  split
  · rfl
  · next h => rw [hy k h, smul_zero, smul_zero]

theorem unweight_weighted {R s : ℕ} {y : PhaseSeq d F} (hy : ∀ k, k ∉ modeBall d R → y k = 0) :
    unweight d F s (weighted d F R s y) = y := by
  refine lp.ext (funext fun k => ?_)
  change (phaseWeight 1 s k)⁻¹ • weighted d F R s y k = y k
  rw [weighted_apply hy, inv_smul_smul₀ (weight_pos _ _).ne']

theorem norm_weighted {R s : ℕ} {y : PhaseSeq d F} (hy : ∀ k, k ∉ modeBall d R → y k = 0) :
    ‖weighted d F R s y‖ = phaseNorm s (⇑y) := by
  rw [norm_eq_phaseNorm]
  unfold phaseNorm
  congr 1
  refine tsum_congr fun k => ?_
  rw [weighted_apply hy, norm_smul, Real.norm_eq_abs, abs_of_nonneg (weight_pos _ _).le]
  simp [phaseWeight]

theorem arrayExtend_apply_of_notMem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : Finset (PhaseMode d)) (z : ModeArray S H) (k : PhaseMode d) (hk : k ∉ S) : arrayExtend S H z k = 0 := by
  unfold arrayExtend
  rw [sum_apply, lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hne : k ≠ j.1 := fun h => hk (h ▸ j.2)
  exact lp.single_apply_ne (E := fun _ : PhaseMode d => H) 2 j.1 _ hne

theorem ballFlux_support {m : ℕ} (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)) (R : ℕ)
    (n : Point d) (y : PhaseSeq d (PhaseVec (Fin m))) (k : PhaseMode d) (hk : k ∉ modeBall d R) :
    ballFlux L R n y k = 0 := by
  classical
  refine arrayExtend_apply_of_notMem (activeModes R n) _ k fun h => hk ?_
  unfold activeModes at h
  exact (Finset.mem_filter.1 h).1

theorem ballGradient_support {m : ℕ} (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)) (R : ℕ)
    (n : Point d) (y : PhaseSeq d (PhaseGrad d m)) (k : PhaseMode d) (hk : k ∉ modeBall d R) :
    ballGradient L R n y k = 0 :=
  arrayExtend_apply_of_notMem (modeBall d R) _ k hk

section Pole

variable {D : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem powerBound_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} (hS : IsOpen S) {K : ℝ}
    (hK : 0 ≤ K) {e : ℕ → ℕ} {f : E → V} (hf : PowerBound S K e f) (Φ : V →L[ℝ] W) {c : ℕ} (hΦ : ‖Φ‖ ≤ K ^ c) :
    PowerBound S K (fun j => e j + c) (fun x => Φ (f x)) := by
  refine ⟨Φ.contDiff.comp_contDiffOn hf.1, fun j x hx => ?_⟩
  have hat : ContDiffAt ℝ ∞ f x := hf.1.contDiffAt (hS.mem_nhds hx)
  have h : iteratedFDeriv ℝ j (fun x => Φ (f x)) x = Φ.compContinuousMultilinearMap (iteratedFDeriv ℝ j f x) :=
    Φ.iteratedFDeriv_comp_left hat (by exact_mod_cast le_top)
  rw [h, pow_add, mul_comm (K ^ e j)]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  exact mul_le_mul hΦ (hf.2 j x hx) (norm_nonneg _) (pow_nonneg hK _)

theorem isOpen_far (R : ℕ) (r : ℝ) : IsOpen {x : Point (D + 1) | x ∈ shell (D + 1) ∧ ∀ k, PrimitiveVector k →
    ‖lattice k‖ ≤ (R : ℝ) → r < ‖‖x‖⁻¹ • x - direction k‖} := by
  have hsh : IsOpen (shell (D + 1)) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hc : ContinuousOn (fun x : Point (D + 1) => ‖x‖⁻¹ • x) (shell (D + 1)) := by
    refine ContinuousOn.smul (ContinuousOn.inv₀ continuous_norm.continuousOn fun x hx => ?_) continuousOn_id
    have h1 : 1 / 2 < ‖x‖ := hx.1
    linarith
  have hk : ∀ k : Fin (D + 1) → ℤ,
      IsOpen (shell (D + 1) ∩ (fun x : Point (D + 1) => ‖x‖⁻¹ • x) ⁻¹' {y | r < ‖y - direction k‖}) := fun k =>
    hc.isOpen_inter_preimage hsh (isOpen_lt continuous_const (by fun_prop))
  classical
  let T := (modeBall (D + 1) R).filter (fun k => PrimitiveVector k)
  have h := hsh.inter (isOpen_biInter_finset (s := T)
    fun k _ => hk k)
  convert h using 1
  ext x
  simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, T, Finset.mem_filter, mem_modeBall]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun k hk => ⟨hx, h k hk.2 hk.1⟩⟩
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun k hp hl => (h k ⟨hl, hp⟩).2⟩

theorem poleBound_clm {R b : ℕ} {p : ℕ → ℕ} {q : ℕ → ℕ → ℕ}
    {e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)} {f : Point (D + 1) → V}
    (hf : PoleBound (R : ℝ) b p q e f) (Φ : V →L[ℝ] W) {c : ℕ} (hΦ : ‖Φ‖ ≤ (R : ℝ) ^ c) :
    PoleBound (R : ℝ) b (fun j => p j + c) (fun a j => q a j + c) e (fun x => Φ (f x)) := by
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  refine ⟨fun x hx => congrArg Φ (hf.homogeneous x hx), fun k hk hl => ?_, fun k hk hl y hy => ?_, fun a => ?_⟩
  · refine powerBound_clm (isOpen_Ioo.prod ?_) hR (hf.polar k hk hl) Φ hΦ
    exact (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  · rw [← map_sub]
    refine (Φ.le_opNorm _).trans ?_
    rw [pow_add, mul_comm ((R : ℝ) ^ p 0), mul_assoc]
    exact mul_le_mul hΦ (hf.center k hk hl y hy) (norm_nonneg _) (pow_nonneg hR _)
  · exact powerBound_clm (isOpen_far R _) hR (hf.ordinary a) Φ hΦ

/-- The same for the value of an operator valued function on one vector, followed by a bounded map. -/
theorem poleBound_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] {R b : ℕ} {p : ℕ → ℕ} {q : ℕ → ℕ → ℕ}
    {e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)} {f : Point (D + 1) → E →L[ℂ] E}
    (hf : PoleBound (R : ℝ) b p q e f) (P : E →L[ℝ] W) (x : E) {c : ℕ}
    (hc : ∀ A : E →L[ℂ] E, ‖P (A x)‖ ≤ (R : ℝ) ^ c * ‖A‖) :
    PoleBound (R : ℝ) b (fun j => p j + c) (fun a j => q a j + c) e (fun y => P (f y x)) :=
  poleBound_clm hf (P.comp ((ContinuousLinearMap.apply ℂ E x).restrictScalars ℝ))
    (ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg (Nat.cast_nonneg R) c) hc)

end Pole

end RegOutputsAux

end BoundaryLayers
