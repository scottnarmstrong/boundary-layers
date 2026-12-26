/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Cell.Potentials
public import BoundaryLayers.Statements.Cell.Solve
public import BoundaryLayers.Statements.Cell.Torus
public import BoundaryLayers.Statements.Cell.Correctors
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Second cell columns and the centered third-order flux, SZ16 L3525–3579. -/

open MeasureTheory
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem secondFlux_smooth (A : Coeff d m) (χ : Corrector d m)
    (hA : SmoothCoefficients A) (hχ : IsCorrector A χ) (i k l : Fin d) (β : Fin m) :
    TorusSmooth (secondFlux A χ i k l β) := by
  refine ⟨(contDiff_piLp 2).mpr fun α => ?_, ?_⟩
  · change ContDiff ℝ ∞ (fun y => ∑ γ, A y i l α γ * χ k β y γ)
    exact ContDiff.sum fun γ _ =>
      (hA.2 i l α γ).mul ((contDiff_piLp 2).mp (hχ k β).1 γ)
  · intro y z
    simp only [secondFlux, hA.1 y z, (hχ k β).2.1 y z]

private theorem flux_smooth (A : Coeff d m)
    (hA : SmoothCoefficients A) (u : Field d m) (hu : TorusSmooth u) (i : Fin d) :
    TorusSmooth (flux A u i) := by
  have hderiv (j : Fin d) : TorusSmooth (derivCoord j u) := (TorusSmoothData.proof d u hu).1 [j] |>.1
  refine ⟨(contDiff_piLp 2).mpr fun α => ?_, ?_⟩
  · change ContDiff ℝ ∞ (fun y => ∑ j, ∑ γ, A y i j α γ * derivCoord j u y γ)
    exact ContDiff.sum fun j _ => ContDiff.sum fun γ _ =>
      (hA.2 i j α γ).mul ((contDiff_piLp 2).mp (hderiv j).1 γ)
  · intro y z
    unfold flux
    simp only [hA.1 y z, (hderiv _).2 y z]

/-- The normalized second cell equations, SZ16 L3525–3535. -/
public theorem CellSecondCorrectors.of_inputs (hdefect : CellFluxDefect.Stmt)
    (hsolve : TorusPeriodicSolve.Stmt) (hunique : TorusPeriodicUnique.Stmt) :
    CellSecondCorrectors.Stmt := by
  classical
  intro d m ell A χ hE hA hχ
  have hex (k l : Fin d) (β : Fin m) :=
    hsolve d m ell A (fun i => secondFlux A χ i k l β)
      (fluxDefect A (effective A χ) χ k l β) hE hA
      (fun i => secondFlux_smooth A χ hA hχ i k l β) ((hdefect d m A χ hA hχ l β).1 k)
  choose u hu heq using hex
  refine ⟨u, ?_, ?_⟩
  · intro k l β
    exact ⟨(hu k l β).1.1, (hu k l β).1.2, (hu k l β).2.1, (hu k l β).2.2,
      fun x => (heq k l β x).trans (add_comm _ _)⟩
  · intro v hv
    funext k l β
    have hv' := hv k l β
    exact hunique d m ell A _ _ hE hA ⟨⟨hv'.1, hv'.2.1⟩, hv'.2.2.1, hv'.2.2.2.1⟩
      (hu k l β) fun x => (hv'.2.2.2.2 x).trans ((add_comm _ _).trans (heq k l β x).symm)

-- The first two slots of the potential are skew (SZ16 L3522–3523).
private theorem thirdFlux_div (A : Coeff d m) (χ : Corrector d m)
    (Φ : FluxPotential d m) (u₂ : SecondCorrector d m)
    (hΦ : HasFluxPotential A (effective A χ) χ Φ)
    (hu : HasSecondCorrectors A (effective A χ) χ u₂)
    (k l : Fin d) (β : Fin m)
    (hF : ∀ i, TorusSmooth (secondFlux A χ i k l β))
    (hG : ∀ i, TorusSmooth (flux A (u₂ k l β) i)) :
    cellDiv (fun i => thirdOrderFlux A χ Φ u₂ k i l β) = 0 := by
  funext x
  have hskew : (∑ i, derivCoord i (Φ k i l β) x) =
      -fluxDefect A (effective A χ) χ k l β x := by
    rw [hΦ.2 k l β x, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [(hΦ.1 k i l β).2.2.2.2]
    simp [derivCoord, fderiv_neg]
  have hsplit (i : Fin d) :
      derivCoord i (thirdOrderFlux A χ Φ u₂ k i l β) x =
        derivCoord i (Φ k i l β) x - derivCoord i (secondFlux A χ i k l β) x -
          derivCoord i (flux A (u₂ k l β) i) x := by
    have hP := (hΦ.1 k i l β).1.differentiable (by simp) x
    have hFi := (hF i).1.differentiable (by simp) x
    have hGi := (hG i).1.differentiable (by simp) x
    change fderiv ℝ ((Φ k i l β - secondFlux A χ i k l β) -
      flux A (u₂ k l β) i) x (basis i) = _
    rw [fderiv_sub (hP.sub hFi) hGi, fderiv_sub hP hFi]
    rfl
  change (∑ i, derivCoord i (thirdOrderFlux A χ Φ u₂ k i l β) x) = 0
  simp only [hsplit, Finset.sum_sub_distrib]
  rw [hskew, sub_eq_add_neg, ← show ellipticOp A (u₂ k l β) x =
    -(∑ i, derivCoord i (flux A (u₂ k l β) i) x) from rfl, (hu k l β).2.2.2.2 x]
  abel


/-- The third flux and its average, SZ16 L3557–3573. -/
public theorem CellThirdFlux.proof : CellThirdFlux.Stmt := by
  intro d m A χ Φ u₂ hA hχ hΦ hu k l β
  have hF i := secondFlux_smooth A χ hA hχ i k l β
  have hG i := flux_smooth A hA _ ⟨(hu k l β).1, (hu k l β).2.1⟩ i
  refine ⟨?_, thirdFlux_div A χ Φ u₂ hΦ hu k l β hF hG⟩
  intro i
  have hS : TorusSmooth (thirdOrderFlux A χ Φ u₂ k i l β) := by
    refine ⟨((hΦ.1 k i l β).1.sub (hF i).1).sub (hG i).1, ?_⟩
    intro y z
    simp only [thirdOrderFlux, (hΦ.1 k i l β).2.1 y z, (hF i).2 y z, (hG i).2 y z]
  have hI := ((TorusSmoothData.proof d _ hS).1 []).2
  refine ⟨hS, hI, ?_⟩
  apply PiLp.ext
  intro α
  exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) α).integral_comp_comm hI).symm


private theorem cellDerivs_cons_sub_const (i : Fin d) (w : List (Fin d))
    (f : Field d m) (c : Value m) :
    cellDerivs (i :: w) (fun x => f x - c) = cellDerivs (i :: w) f := by
  induction w generalizing i with
  | nil =>
    funext x
    simp only [cellDerivs, derivCoord, fderiv_sub_const]
  | cons j w ih =>
    change derivCoord i (cellDerivs (j :: w) (fun x => f x - c)) =
      derivCoord i (cellDerivs (j :: w) f)
    rw [ih j]

private theorem centered_jet [IsProbabilityMeasure (torus d)] {s : ℕ} {B : ℝ}
    (f : Field d m) (hf : CellJetBound s B f) :
    CellJetBound s (2 * B) (fun x => f x - average f) := by
  have hpoint (x : Point d) : ‖f x‖ ≤ B := hf [] (Nat.zero_le _) x
  have havg : ‖average f‖ ≤ B := by
    simpa [average, measureReal_def, measure_univ] using
      (norm_integral_le_of_norm_le_const (μ := torus d) (Filter.Eventually.of_forall hpoint))
  intro w hw x
  cases w with
  | nil =>
    change ‖f x - average f‖ ≤ 2 * B
    exact (norm_sub_le _ _).trans (by linarith [hpoint x])
  | cons i w =>
    rw [cellDerivs_cons_sub_const]
    exact (hf _ hw x).trans (by linarith [norm_nonneg (f x), hpoint x])

/-- A skew potential in the divergence and flux slots, SZ16 L3574–3579. -/
public theorem CellThirdPotential.of_inputs (hskew : TorusSkewPotential.Stmt) :
    CellThirdPotential.Stmt := by
  classical
  intro d m
  let : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩
  obtain ⟨C, hC, hpot⟩ := hskew d m
  refine ⟨fun r => 2 * C r, fun r => mul_pos (by norm_num) (hC r), ?_⟩
  intro A χ Φ u₂ hA hχ hΦ hu
  let c (k i l : Fin d) (β : Fin m) := thirdOrderFlux A χ Φ u₂ k i l β
  let b (k l : Fin d) (β : Fin m) (i : Fin d) (x : Point d) := c k i l β x - average (c k i l β)
  have hc k l β := CellThirdFlux.proof d m A χ Φ u₂ hA hχ hΦ hu k l β
  have hb (k l : Fin d) (β : Fin m) (i : Fin d) : CellUnknown (b k l β i) := by
    obtain ⟨⟨hs, hp⟩, hI, _⟩ := (hc k l β).1 i
    refine ⟨⟨hs.sub contDiff_const, ?_⟩, hI.sub (integrable_const _), ?_⟩
    · intro y z
      change c k i l β (y + lattice z) - _ = c k i l β y - _
      exact congrArg (fun v => v - average (c k i l β)) (hp y z)
    · change (∫ x, c k i l β x - average (c k i l β) ∂torus d) = 0
      rw [integral_sub hI (integrable_const _), integral_const]
      simp [c, average, measureReal_def, measure_univ]
  have hdiv (k l : Fin d) (β : Fin m) : cellDiv (b k l β) = 0 := by
    convert (hc k l β).2 using 1
    funext x
    simp only [cellDiv, b, c, derivCoord, fderiv_sub_const]
  have hex (k l : Fin d) (β : Fin m) := hpot (b k l β) (hb k l β) (hdiv k l β)
  choose P hP hPb hbound using hex
  refine ⟨fun j i k l β => P k l β j i, ⟨?_, ?_⟩, ?_⟩
  · intro j i k l β
    obtain ⟨⟨hs, hI, hm⟩, hswap⟩ := hP k l β j i
    exact ⟨hs, hI, hm, hswap⟩
  · intro i k l β x
    have hmean := ((hc k l β).1 i).2.2
    change cellDiv (fun j => P k l β j i) x = c k i l β x - _
    rw [congrFun (hPb k l β i) x]
    exact congrArg (fun z => c k i l β x - z) hmean
  · intro r B hB j i k l β
    have h := hbound k l β r (2 * B) (fun a => centered_jet _ (hB a k l β)) j i
    convert h using 1
    ring


private def cellDirections : (w : List (Fin d)) → Fin w.length → Point d
  | [] => Fin.elim0
  | i :: w => Fin.cons (basis i) (cellDirections w)

private theorem cellDerivs_eq_iterated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : List (Fin d)) (f : Point d → E) (hf : ContDiff ℝ ∞ f) (x : Point d) :
    cellDerivs w f x = iteratedFDeriv ℝ w.length f x (cellDirections w) := by
  induction w generalizing x with
  | nil => exact (iteratedFDeriv_zero_apply _).symm
  | cons i w ih =>
    have heq : cellDerivs w f = fun y => iteratedFDeriv ℝ w.length f y (cellDirections w) :=
      funext ih
    have hd := hf.differentiable_iteratedFDeriv (m := w.length) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _)) x
    simpa [cellDerivs, cellDirections, derivCoord, heq] using
      (hd.iteratedFDeriv_succ_apply_left' (m := Fin.cons (basis i) (cellDirections w))).symm

private theorem cellDirections_norm (w : List (Fin d)) (j : Fin w.length) :
    ‖cellDirections w j‖ = 1 := by
  induction w with
  | nil => exact Fin.elim0 j
  | cons i w ih =>
    refine Fin.cases ?_ (fun a => ?_) j
    · simp [cellDirections, basis, EuclideanSpace.single, PiLp.norm_single]
    · simpa only [cellDirections, Fin.cons_succ] using ih a

private theorem coefficient_jet (A : Coeff d m)
    (hA : SmoothCoefficients A) {s : ℕ} {M : ℝ} (hM : CoefficientBound s M A)
    (i l : Fin d) (α γ : Fin m) : CellJetBound s M (fun y => A y i l α γ) := by
  intro w hw x
  let f (y : Point d) := A y i l α γ
  obtain ⟨y, hy, z, rfl⟩ := TorusCellRepresentative.proof d x
  have hperiod : (fun x => f (x + lattice z)) = f :=
    funext fun x => congrFun (congrFun (congrFun (congrFun (hA.1 x z) i) l) α) γ
  have hshift : iteratedFDeriv ℝ w.length f (y + lattice z) = iteratedFDeriv ℝ w.length f y := by
    rw [← iteratedFDeriv_comp_add_right, hperiod]
  change ‖cellDerivs w f (y + lattice z)‖ ≤ M
  rw [cellDerivs_eq_iterated w f (hA.2 i l α γ), hshift]
  simpa only [cellDirections_norm, Finset.prod_const_one, mul_one] using
    ((iteratedFDeriv ℝ w.length f y).le_opNorm (cellDirections w)).trans (by
      simpa only [cellDirections_norm, Finset.prod_const_one, mul_one] using hM _ hw y hy i l α γ)


private theorem cellDerivs_append_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : List (Fin d)) (i : Fin d) (f : Point d → E) :
    cellDerivs w (derivCoord i f) = cellDerivs (w ++ [i]) f := by
  induction w with
  | nil => rfl
  | cons j w ih => simp only [List.cons_append, cellDerivs, ih]

private theorem cellDerivs_add (w : List (Fin d)) (f g : Point d → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Point d) :
    cellDerivs w (fun y => f y + g y) x = cellDerivs w f x + cellDerivs w g x := by
  have hf' : ContDiffAt ℝ w.length f x := (hf.of_le (by simp)).contDiffAt
  have hg' : ContDiffAt ℝ w.length g x := (hg.of_le (by simp)).contDiffAt
  rw [cellDerivs_eq_iterated w _ (hf.add hg), cellDerivs_eq_iterated w f hf,
    cellDerivs_eq_iterated w g hg, fun_iteratedFDeriv_add_apply hf' hg']
  rfl

private theorem cellDerivs_mul_le (w : List (Fin d))
    (f g : Point d → ℝ) (hf : TorusSmooth f) (hg : TorusSmooth g)
    {U V : ℝ} (hU : CellJetBound w.length U f) (hV : CellJetBound w.length V g) (x : Point d) :
    ‖cellDerivs w (fun y => f y * g y) x‖ ≤ 2 ^ w.length * (U * V) := by
  induction w using List.reverseRecOn generalizing f g U V with
  | nil =>
    have hU₀ : 0 ≤ U := (norm_nonneg (f x)).trans (hU [] le_rfl x)
    simpa only [cellDerivs, List.length_nil, pow_zero, one_mul, norm_mul] using
      mul_le_mul (hU [] le_rfl x) (hV [] le_rfl x) (norm_nonneg _) hU₀
  | append_singleton w i ih =>
    have hdf : TorusSmooth (derivCoord i f) := ((TorusSmoothData.proof d f hf).1 [i]).1
    have hdg : TorusSmooth (derivCoord i g) := ((TorusSmoothData.proof d g hg).1 [i]).1
    have hj (u : Point d → ℝ) (B : ℝ) (hb : CellJetBound (w ++ [i]).length B u) :
        CellJetBound w.length B (derivCoord i u) := by
      intro v hv y
      rw [cellDerivs_append_coord]
      exact hb _ (by simpa using Nat.succ_le_succ hv) y
    have hm : derivCoord i (fun y => f y * g y) =
        fun y => f y * derivCoord i g y + g y * derivCoord i f y := by
      funext y
      unfold derivCoord
      rw [fderiv_fun_mul (hf.1.differentiable (by simp) y) (hg.1.differentiable (by simp) y)]
      rfl
    have hF : CellJetBound w.length U f :=
      fun v hv => hU v (by simpa using hv.trans (Nat.le_succ w.length))
    have hG : CellJetBound w.length V g :=
      fun v hv => hV v (by simpa using hv.trans (Nat.le_succ w.length))
    rw [← cellDerivs_append_coord, hm,
      cellDerivs_add w _ _ (hf.1.mul hdg.1) (hg.1.mul hdf.1)]
    have ha := ih f (derivCoord i g) hf hdg hF (hj g V hV)
    have hb := ih g (derivCoord i f) hg hdf hG (hj f U hU)
    calc
      _ ≤ 2 ^ w.length * (U * V) + 2 ^ w.length * (V * U) :=
        (norm_add_le _ _).trans (add_le_add ha hb)
      _ = _ := by simp only [List.length_append, List.length_singleton, pow_succ]; ring


private theorem cellDerivs_proj (w : List (Fin d)) (f : Field d m)
    (hf : ContDiff ℝ ∞ f) (x : Point d) (α : Fin m) :
    cellDerivs w (fun y => f y α) x = cellDerivs w f x α := by
  let L := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) α
  change cellDerivs w (L ∘ f) x = L (cellDerivs w f x)
  rw [cellDerivs_eq_iterated w _ (L.contDiff.comp hf), cellDerivs_eq_iterated w f hf,
    L.iteratedFDeriv_comp_left hf.contDiffAt (by simp)]
  rfl

private theorem norm_value_le_sum (v : Value m) : ‖v‖ ≤ ∑ α, ‖v α‖ := by
  classical
  have hsum : (∑ α : Fin m, EuclideanSpace.single α (v α)) = v := by
    apply PiLp.ext
    intro α
    let L := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) α
    change L (∑ j : Fin m, EuclideanSpace.single j (v j)) = v α
    rw [map_sum]
    simp [L, EuclideanSpace.single, PiLp.single_apply]
  calc
    ‖v‖ = ‖∑ α : Fin m, EuclideanSpace.single α (v α)‖ := by rw [hsum]
    _ ≤ ∑ α, ‖v α‖ := by
      simpa only [EuclideanSpace.single, PiLp.norm_single] using
        norm_sum_le Finset.univ (fun α : Fin m => EuclideanSpace.single α (v α))

private theorem secondFlux_jet (A : Coeff d m) (χ : Corrector d m) (hA : SmoothCoefficients A) (hχ : IsCorrector A χ)
    {s : ℕ} {M C : ℝ} (hM : CoefficientBound s M A)
    (i k l : Fin d) (β : Fin m) (hC : CellJetBound s C (χ k β)) :
    CellJetBound s ((m : ℝ) * ((m : ℝ) * (2 ^ s * (M * C)))) (secondFlux A χ i k l β) := by
  intro w hw x
  have hf := (secondFlux_smooth A χ hA hχ i k l β).1
  have hcomponent (α γ : Fin m) : TorusSmooth (fun y => A y i l α γ) :=
    ⟨hA.2 i l α γ, fun y z => congrArg (fun v : Tensor d m => v i l α γ) (hA.1 y z)⟩
  have hcolumn (γ : Fin m) : TorusSmooth (fun y => χ k β y γ) :=
    ⟨(contDiff_piLp 2).mp (hχ k β).1 γ,
      fun y z => congrArg (fun v : Value m => v γ) ((hχ k β).2.1 y z)⟩
  have hterm (α γ : Fin m) :
      ‖cellDerivs w (fun y => A y i l α γ * χ k β y γ) x‖ ≤ 2 ^ s * (M * C) := by
    have hcoeff := coefficient_jet A hA hM i l α γ
    have hcol : CellJetBound w.length C (fun y => χ k β y γ) := by
      intro v hv y
      rw [cellDerivs_proj v _ (hχ k β).1]
      exact (PiLp.norm_apply_le _ _).trans (hC v (hv.trans hw) y)
    have hM₀ := (norm_nonneg _).trans (hcoeff [] (Nat.zero_le s) x)
    have hC₀ := (norm_nonneg _).trans (hC [] (Nat.zero_le s) x)
    apply (cellDerivs_mul_le w _ _ (hcomponent α γ) (hcolumn γ)
      (fun v hv => hcoeff v (hv.trans hw)) hcol x).trans
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hw) (mul_nonneg hM₀ hC₀)
  apply (norm_value_le_sum _).trans
  calc
    _ ≤ ∑ _α : Fin m, (m : ℝ) * (2 ^ s * (M * C)) := by
      apply Finset.sum_le_sum
      intro α _
      rw [← cellDerivs_proj w _ hf]
      change ‖cellDerivs w (fun y => ∑ γ, A y i l α γ * χ k β y γ) x‖ ≤ _
      have hp (γ : Fin m) := (hcomponent α γ).1.mul (hcolumn γ).1
      rw [cellDerivs_eq_iterated w _ (ContDiff.sum fun γ _ => hp γ),
        iteratedFDeriv_fun_sum_apply (fun γ _ => ((hp γ).of_le (by simp)).contDiffAt),
        sum_apply]
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ _γ : Fin m, 2 ^ s * (M * C) := by
          apply Finset.sum_le_sum
          intro γ _
          rw [← cellDerivs_eq_iterated w _ (hp γ)]
          exact hterm α γ
        _ = _ := by simp
    _ = _ := by simp

/-- Uniform jet estimates for the second cell columns of SZ16 L3525–3535. -/
public theorem CellSecondCorrectorBounds.of_inputs (hdefect : CellFluxDefect.Stmt)
    (hdefectBounds : CellFluxDefectBounds.Stmt) (hcorrectorBounds : CellCorrectorBounds.Stmt)
    (hperiodicBounds : TorusPeriodicBounds.Stmt) : CellSecondCorrectorBounds.Stmt := by
  intro d m k ell M hell hM
  let s := k + d + 2
  obtain ⟨Cg, hCg, hg⟩ := hdefectBounds d m s ell M hell hM
  obtain ⟨Cχ, _, hχbound⟩ := hcorrectorBounds d m s ell M hell hM
  obtain ⟨Cp, hCp, hp⟩ := hperiodicBounds d m k ell M hell hM
  let B := max Cg ((m : ℝ) * ((m : ℝ) * (2 ^ s * (M * Cχ))))
  refine ⟨Cp * B, mul_pos hCp (hCg.trans_le (le_max_left _ _)), ?_⟩
  intro A χ u₂ hE hA hbound hχ hu i j β
  have horder : s + d + 3 = k + 2 * d + 5 := by dsimp [s]; omega
  rw [← horder] at hbound
  have hsmall : CoefficientBound s M A :=
    fun n hn => hbound n (hn.trans (by omega))
  have hχs := hχbound A χ hE hA (fun n hn => hbound n (hn.trans (by omega))) hχ i β
  have hdata := (hdefect d m A χ hA hχ j β).1 i
  have hu' := hu i j β
  refine hp A (fun a => secondFlux A χ a i j β)
    (fluxDefect A (effective A χ) χ i j β) (u₂ i j β) B hE hA hsmall
    (fun a => ⟨secondFlux_smooth A χ hA hχ a i j β, ?_⟩) hdata.1 ?_
    ⟨⟨hu'.1, hu'.2.1⟩, hu'.2.2.1, hu'.2.2.2.1⟩
    (fun x => (hu'.2.2.2.2 x).trans (add_comm _ _))
  · intro w hw x
    exact (secondFlux_jet A χ hA hχ hsmall a i j β hχs w hw x).trans
      (le_max_right _ _)
  · intro w hw x
    exact (hg A χ hE hA hbound hχ i j β w hw x).trans (le_max_left _ _)

end BoundaryLayers
