/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Cell.Correctors
public import BoundaryLayers.Statements.Cell.Potentials
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! First-order flux defects and their skew potentials.
SZ16 L736–753 and L3510–3524, SLN L1956–2002. -/

public section

open MeasureTheory
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem cellDerivs_eq_iterated (f : Point d → ℝ) (hf : ContDiff ℝ ∞ f)
    (w : List (Fin d)) (x : Point d) :
    cellDerivs w f x = iteratedFDeriv ℝ w.length f x (fun t => basis (w.get t)) := by
  induction w generalizing x with
  | nil => simp [cellDerivs, iteratedFDeriv_zero_apply]
  | cons i w ih =>
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ w.length f) x :=
      (hf.differentiable_iteratedFDeriv (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _))).differentiableAt
    change derivCoord i (cellDerivs w f) x =
      iteratedFDeriv ℝ (w.length + 1) f x (fun t => basis ((i :: w).get t))
    rw [hdiff.iteratedFDeriv_succ_apply_left', show cellDerivs w f = _ from funext ih]
    rfl

private theorem coeffJets {A : Coeff d m} (hA : SmoothCoefficients A) {n : ℕ} {M : ℝ}
    (hb : CoefficientBound n M A) (i j : Fin d) (α β : Fin m) :
    CellJetBound n M (fun x => A x i j α β) := by
  let f : Point d → ℝ := fun x => A x i j α β
  have hf : TorusSmooth f :=
    ⟨hA.2 i j α β, fun y z => congrArg (fun a : Tensor d m => a i j α β) (hA.1 y z)⟩
  intro w hw x
  obtain ⟨y, hy, z, rfl⟩ := TorusCellRepresentative.proof d x
  change ‖cellDerivs w f (y + lattice z)‖ ≤ M
  rw [((TorusSmoothData.proof d f hf).1 w).1.2 y z, cellDerivs_eq_iterated f hf.1]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  simpa [basis] using hb w.length hw y hy i j α β

private def affineMap (k : Fin d) (β : Fin m) : Point d →L[ℝ] Value m :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin d => ℝ) k).smulRight (basis β)

private theorem affine_smooth (k : Fin d) (β : Fin m) : ContDiff ℝ ∞ (affine k β) :=
  (affineMap k β).contDiff

private theorem smooth_flux {A : Coeff d m} (hA : SmoothCoefficients A) {u : Field d m} (hu : TorusSmooth u)
    (i : Fin d) : TorusSmooth (flux A u i) := by
  have hd (j : Fin d) : TorusSmooth (derivCoord j u) := ((TorusSmoothData.proof d u hu).1 [j]).1
  constructor
  · apply contDiff_piLp' 2
    intro α
    change ContDiff ℝ ∞ (fun x => ∑ j, ∑ β, A x i j α β * derivCoord j u x β)
    exact ContDiff.sum fun j _ => ContDiff.sum fun β _ =>
      (hA.2 i j α β).mul ((contDiff_piLp_apply (p := 2) (i := β)).comp (hd j).1)
  · intro x z
    unfold flux
    congr 1
    funext α
    have hperiod (j : Fin d) := (hd j).2 x z
    simp only [hA.1 x z, hperiod]

private theorem corrected_flux_smooth (hAffine : CellAffineReduction.Stmt)
    {A : Coeff d m} {χ : Corrector d m}
    (hA : SmoothCoefficients A) (hχ : IsCorrector A χ) (i k : Fin d) (β : Fin m) :
    TorusSmooth (flux A (fun x => affine k β x + χ k β x) i) := by
  have hu : TorusSmooth (χ k β) := ⟨(hχ k β).1, (hχ k β).2.1⟩
  have ha := (hAffine d m A hA k β).1 i
  have hf := smooth_flux hA hu i
  have hsplit : flux A (fun x => affine k β x + χ k β x) i =
      fun x => flux A (affine k β) i x + flux A (χ k β) i x := by
    funext x
    ext α
    change (∑ j, ∑ γ, A x i j α γ * derivCoord j (fun y => affine k β y + χ k β y) x γ) =
      (∑ j, ∑ γ, A x i j α γ * derivCoord j (affine k β) x γ) +
        (∑ j, ∑ γ, A x i j α γ * derivCoord j (χ k β) x γ)
    simp only [derivCoord, fderiv_fun_add (((affine_smooth k β).differentiable (by simp)) x)
      ((hu.1.differentiable (by simp)) x), add_apply, PiLp.add_apply,
      mul_add, Finset.sum_add_distrib]
  rw [hsplit]
  exact ⟨ha.1.add hf.1, fun x z => congrArg₂ (· + ·) (ha.2 x z) (hf.2 x z)⟩

private theorem effective_column {A : Coeff d m} {χ : Corrector d m}
    (i k : Fin d) (β : Fin m)
    (hf : Integrable (flux A (fun x => affine k β x + χ k β x) i) (torus d)) :
    vec (fun α => effective A χ i k α β) =
      average (flux A (fun x => affine k β x + χ k β x) i) := by
  ext α
  exact (eval_integral_piLp (fun γ => hf.eval_piLp γ) α).symm

/-- SZ16 L3510–3524. Subtracting the cell mean preserves the cell equation. -/
theorem CellFluxDefect.of_inputs (hAffine : CellAffineReduction.Stmt) : CellFluxDefect.Stmt := by
  intro d m A χ hA hχ k β
  have : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩
  constructor
  · intro i
    let F := flux A (fun x => affine k β x + χ k β x) i
    have hf : TorusSmooth F := corrected_flux_smooth hAffine hA hχ i k β
    have hint : Integrable F (torus d) := ((TorusSmoothData.proof d F hf).1 []).2
    rw [show fluxDefect A (effective A χ) χ i k β = fun x => F x - average F by
      unfold fluxDefect
      rw [effective_column i k β hint]]
    refine ⟨⟨hf.1.sub contDiff_const, fun x z => congrArg (· - average F) (hf.2 x z)⟩,
      hint.sub (integrable_const _), ?_⟩
    simp [average, integral_sub hint (integrable_const _)]
  · funext x
    have hEq := (hχ k β).2.2.2.2 x
    rw [ellipticOp, neg_eq_zero] at hEq
    change (∑ i, derivCoord i (fluxDefect A (effective A χ) χ i k β) x) = 0
    convert hEq using 1
    apply Finset.sum_congr rfl
    intro i _
    change fderiv ℝ (fun y => flux A (fun z => affine k β z + χ k β z) i y -
      vec (fun α => effective A χ i k α β)) x (basis i) = _
    rw [fderiv_sub_const]
    rfl

private theorem smooth_list {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Point d → E} (hu : ContDiff ℝ ∞ u) (w : List (Fin d)) :
    ContDiff ℝ ∞ (cellDerivs w u) := by
  induction w with
  | nil => exact hu
  | cons i w ih =>
    exact (ih.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)

private theorem cellDerivs_append {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w v : List (Fin d)) (u : Point d → E) :
    cellDerivs (w ++ v) u = cellDerivs w (cellDerivs v u) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change derivCoord i (cellDerivs (w ++ v) u) = derivCoord i (cellDerivs w (cellDerivs v u))
    rw [ih]

private theorem cellDerivs_add {f g : Point d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (w : List (Fin d)) :
    cellDerivs w (fun x => f x + g x) = fun x => cellDerivs w f x + cellDerivs w g x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    funext x
    simp only [cellDerivs, ih, derivCoord,
      fderiv_fun_add ((smooth_list hf w).differentiable (by simp) x)
        ((smooth_list hg w).differentiable (by simp) x), add_apply]

private theorem cellDerivs_sub_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Point d → E) (c : E) (w : List (Fin d)) (hw : w ≠ []) :
    cellDerivs w (fun x => u x - c) = cellDerivs w u := by
  induction w with
  | nil => exact (hw rfl).elim
  | cons i w ih =>
    cases w with
    | nil =>
      funext x
      exact congrArg (fun L : Point d →L[ℝ] E => L (basis i)) (fderiv_sub_const (x := x) c)
    | cons j v =>
      exact congrArg (derivCoord i) (ih (by simp))

private theorem cellDerivs_proj {u : Field d m} (hu : ContDiff ℝ ∞ u) (α : Fin m)
    (w : List (Fin d)) (x : Point d) :
    cellDerivs w (fun y => u y α) x = cellDerivs w u x α := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    let L : Value m →L[ℝ] ℝ := PiLp.proj 2 _ α
    change derivCoord i (cellDerivs w (fun y => u y α)) x = L (derivCoord i (cellDerivs w u) x)
    rw [show cellDerivs w (fun y => u y α) = L ∘ cellDerivs w u from funext ih]
    unfold derivCoord
    rw [fderiv_comp x L.differentiableAt ((smooth_list hu w).differentiable (by simp) x), L.fderiv]
    rfl

private theorem cellDerivs_sum {ι : Type*} (s : Finset ι) {f : ι → Point d → ℝ}
    (hf : ∀ a ∈ s, ContDiff ℝ ∞ (f a)) (w : List (Fin d)) :
    cellDerivs w (fun x => ∑ a ∈ s, f a x) = fun x => ∑ a ∈ s, cellDerivs w (f a) x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    funext x
    simp only [cellDerivs, ih, derivCoord,
      fderiv_fun_sum (fun a ha => (smooth_list (hf a ha) w).differentiable (by simp) x),
      sum_apply]

private theorem product_bound {f g : Point d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (w : List (Fin d)) {M B : ℝ} (hM : 0 ≤ M)
    (hbF : CellJetBound w.length M f) (hbG : CellJetBound w.length B g)
    (x : Point d) :
    ‖cellDerivs w (fun y => f y * g y) x‖ ≤ (2 : ℝ) ^ w.length * (M * B) := by
  induction w using List.reverseRecOn generalizing f g with
  | nil =>
    simpa only [cellDerivs, List.length_nil, pow_zero, one_mul, norm_mul] using
      mul_le_mul (hbF [] (by simp) x) (hbG [] (by simp) x) (norm_nonneg _) hM
  | append_singleton w i ih =>
    have hdiffF := hf.differentiable (by simp)
    have hdiffG := hg.differentiable (by simp)
    have hp : derivCoord i (fun y => f y * g y) =
        fun y => derivCoord i f y * g y + f y * derivCoord i g y := by
      funext y
      simp [derivCoord, fderiv_fun_mul (hdiffF y) (hdiffG y), mul_comm, add_comm]
    have hdiF : ContDiff ℝ ∞ (derivCoord i f) := smooth_list hf [i]
    have hdiG : ContDiff ℝ ∞ (derivCoord i g) := smooth_list hg [i]
    have hb (u : Point d → ℝ) (D : ℝ) (h : CellJetBound (w ++ [i]).length D u) :
        CellJetBound w.length D u ∧ CellJetBound w.length D (derivCoord i u) := by
      constructor
      · intro v hv
        exact h v (by simpa using hv.trans (Nat.le_succ w.length))
      · intro v hv y
        change ‖cellDerivs v (cellDerivs [i] u) y‖ ≤ D
        rw [← cellDerivs_append]
        exact h (v ++ [i]) (by simpa using hv) y
    have h₁ := ih hdiF hg (hb f M hbF).2 (hb g B hbG).1
    have h₂ := ih hf hdiG (hb f M hbF).1 (hb g B hbG).2
    rw [cellDerivs_append, show cellDerivs [i] (fun y => f y * g y) = _ from hp,
      cellDerivs_add (hdiF.mul hg) (hf.mul hdiG)]
    calc
      _ ≤ _ + _ := norm_add_le _ _
      _ ≤ _ := add_le_add h₁ h₂
      _ = _ := by simp only [List.length_append, List.length_singleton, pow_succ]; ring

private theorem norm_basis (i : Fin d) : ‖basis i‖ = 1 := by
  simp [basis, EuclideanSpace.single, PiLp.norm_single]

private theorem norm_value_le {u : Value m} {B : ℝ} (h : ∀ α, ‖u α‖ ≤ B) :
    ‖u‖ ≤ (m : ℝ) * B := by
  classical
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  calc
    ‖u‖ = ‖∑ α, u α • b α‖ := congrArg norm (b.sum_repr u).symm
    _ ≤ ∑ α, ‖u α • b α‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin m, B := Finset.sum_le_sum fun α _ => by
      simpa [norm_smul, b.orthonormal.norm_eq_one] using h α
    _ = _ := by simp

private theorem corrected_gradient (k j : Fin d) (β γ : Fin m) {u : Field d m}
    (hu : ContDiff ℝ ∞ u) {n : ℕ} {B : ℝ} (hb : CellJetBound (n + 1) B u) :
    let g := fun x => derivCoord j (fun y => affine k β y + u y) x γ
    ContDiff ℝ ∞ g ∧ CellJetBound n (1 + B) g := by
  let c := affineMap k β (basis j) γ
  let v := fun x => derivCoord j u x γ
  have hv : ContDiff ℝ ∞ v :=
    (contDiff_piLp_apply (p := 2) (i := γ)).comp (smooth_list hu [j])
  have hgv : (fun x => derivCoord j (fun y => affine k β y + u y) x γ) = fun x => v x - (-c) := by
    funext x
    unfold derivCoord
    rw [fderiv_fun_add ((affine_smooth k β).differentiable (by simp) x)
      (hu.differentiable (by simp) x)]
    change (fderiv ℝ (affineMap k β) x (basis j) + fderiv ℝ u x (basis j)) γ = _
    rw [(affineMap k β).fderiv, PiLp.add_apply, sub_neg_eq_add, add_comm]
    rfl
  dsimp only
  rw [hgv]
  refine ⟨hv.sub contDiff_const, ?_⟩
  have hvb : CellJetBound n B v := by
    intro w hw x
    change ‖cellDerivs w (fun y => cellDerivs [j] u y γ) x‖ ≤ B
    rw [cellDerivs_proj (smooth_list hu [j]) γ]
    rw [← cellDerivs_append]
    exact (PiLp.norm_apply_le _ _).trans (hb (w ++ [j]) (by simpa using hw) x)
  intro w hw x
  cases w with
  | nil =>
    have hc : ‖c‖ ≤ 1 := by
      change ‖(basis j k • basis β : Value m) γ‖ ≤ 1
      calc
        _ ≤ ‖basis j k • basis β‖ := PiLp.norm_apply_le _ _
        _ = ‖basis j k‖ := by rw [norm_smul, norm_basis, mul_one]
        _ ≤ ‖basis j‖ := PiLp.norm_apply_le _ _
        _ = 1 := norm_basis j
    change ‖v x - (-c)‖ ≤ 1 + B
    have hx := hvb [] (by simp) x
    change ‖v x‖ ≤ B at hx
    calc
      _ ≤ ‖v x‖ + ‖-c‖ := norm_sub_le _ _
      _ ≤ 1 + B := by rw [norm_neg, add_comm 1]; exact add_le_add hx hc
  | cons i w =>
    rw [cellDerivs_sub_const v (-c) (i :: w) (by simp)]
    exact (hvb (i :: w) hw x).trans (by linarith)

private theorem corrected_flux_jets {A : Coeff d m} (hA : SmoothCoefficients A)
    {u : Field d m} (hu : ContDiff ℝ ∞ u) {n : ℕ} {M B : ℝ}
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hbA : CoefficientBound n M A) (hbu : CellJetBound (n + 1) B u)
    {i k : Fin d} {β : Fin m} (hF : ContDiff ℝ ∞ (flux A (fun y => affine k β y + u y) i)) :
    CellJetBound n ((m : ℝ) * ((d : ℝ) * ((m : ℝ) * ((2 : ℝ)^n * (M * (1 + B))))))
      (flux A (fun y => affine k β y + u y) i) := by
  let g (j : Fin d) (γ : Fin m) := fun y => derivCoord j (fun z => affine k β z + u z) y γ
  have hg (j : Fin d) (γ : Fin m) := corrected_gradient k j β γ hu hbu
  intro w hw x
  apply norm_value_le
  intro α
  rw [← cellDerivs_proj hF α]
  let f (j : Fin d) (γ : Fin m) := fun y => A y i j α γ * g j γ y
  have hf (j : Fin d) (γ : Fin m) : ContDiff ℝ ∞ (f j γ) :=
    (hA.2 i j α γ).mul (hg j γ).1
  change ‖cellDerivs w (fun y => ∑ j, ∑ γ, f j γ y) x‖ ≤ _
  rw [cellDerivs_sum Finset.univ (fun j _ => ContDiff.sum fun γ _ => hf j γ) w]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin d, (m : ℝ) * ((2 : ℝ)^n * (M * (1 + B))) := by
      apply Finset.sum_le_sum
      intro j _
      change ‖cellDerivs w (fun y => ∑ γ, f j γ y) x‖ ≤ _
      rw [cellDerivs_sum Finset.univ (fun γ _ => hf j γ) w]
      change ‖∑ γ, cellDerivs w (f j γ) x‖ ≤ _
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _γ : Fin m, ((2 : ℝ)^n * (M * (1 + B))) := ?_
        _ = _ := by simp
      apply Finset.sum_le_sum
      intro γ _
      have hb := coeffJets hA hbA i j α γ
      have hp := product_bound (hA.2 i j α γ) (hg j γ).1 w hM
        (fun v hv => hb v (hv.trans hw)) (fun v hv => (hg j γ).2 v (hv.trans hw)) x
      exact hp.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hw) (by positivity))
    _ = _ := by simp

/-- SZ16 L3510–3515. Uniform derivative bounds for the flux and its cell mean. -/
theorem CellFluxDefectBounds.of_inputs (hAffine : CellAffineReduction.Stmt)
    (hBounds : CellCorrectorBounds.Stmt) :
    CellFluxDefectBounds.Stmt := by
  intro d m n ell M hell hM
  obtain ⟨B, hB, hb⟩ := hBounds d m (n + 1) ell M hell hM
  let D := (m : ℝ) * ((d : ℝ) * ((m : ℝ) * ((2 : ℝ)^n * (M * (1 + B)))))
  refine ⟨2 * D + 1, by dsimp [D]; positivity, ?_⟩
  intro A χ hEll hA hbA hχ i k β
  have : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩
  let F := flux A (fun y => affine k β y + χ k β y) i
  have hF : TorusSmooth F := corrected_flux_smooth hAffine hA hχ i k β
  have hint : Integrable F (torus d) := ((TorusSmoothData.proof d F hF).1 []).2
  have hχb := hb A χ hEll hA (by
    rwa [show n + 1 + d + 2 = n + d + 3 by omega]) hχ k β
  have hJF : CellJetBound n D F :=
    corrected_flux_jets hA (hχ k β).1 hM hB.le
      (fun r hr => hbA r (by omega)) hχb hF.1
  have hval (x : Point d) : ‖F x‖ ≤ D := hJF [] (by simp) x
  have havg : ‖average F‖ ≤ D := by
    simpa [average] using
      (norm_integral_le_of_norm_le_const (μ := torus d) (Filter.Eventually.of_forall hval))
  rw [show fluxDefect A (effective A χ) χ i k β = fun x => F x - average F by
    unfold fluxDefect
    rw [effective_column i k β hint]]
  intro w hw x
  cases w with
  | nil =>
    change ‖F x - average F‖ ≤ _
    exact (norm_sub_le _ _).trans (by linarith [hval x])
  | cons j w =>
    rw [cellDerivs_sub_const F (average F) (j :: w) (by simp)]
    have hD : 0 ≤ D := by dsimp [D]; positivity
    exact (hJF (j :: w) hw x).trans (by linarith)

/-- SZ16 L736–753 and L3510–3524. The skew potentials are chosen for each column. -/
theorem CellFluxPotential.of_inputs (hAffine : CellAffineReduction.Stmt)
    (hSkew : TorusSkewPotential.Stmt) : CellFluxPotential.Stmt := by
  intro d m
  obtain ⟨C, hC, hsolve⟩ := hSkew d m
  refine ⟨C, hC, ?_⟩
  intro A χ hA hχ
  have hcol (k : Fin d) (β : Fin m) :=
    CellFluxDefect.of_inputs hAffine d m A χ hA hχ k β
  have hex (k : Fin d) (β : Fin m) := hsolve _ (hcol k β).1 (hcol k β).2
  choose Φ hΦ hdiv hbound using hex
  refine ⟨fun j i k β => Φ k β j i, ⟨?_, ?_⟩, ?_⟩
  · intro j i k β
    obtain ⟨⟨⟨hs, hp⟩, hi, hm⟩, hsk⟩ := hΦ k β j i
    exact ⟨hs, hp, hi, hm, hsk⟩
  · intro i k β x
    exact (congrFun (hdiv k β i) x).symm
  · intro r B hb j i k β
    exact hbound k β r B (fun l => hb l k β) j i

end BoundaryLayers
