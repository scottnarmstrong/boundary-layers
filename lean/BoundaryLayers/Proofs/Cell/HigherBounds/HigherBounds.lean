/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Cell.Potentials
public import BoundaryLayers.Statements.Cell.Correctors
public import BoundaryLayers.Statements.Cell.Torus

/-! Bounds for the fields in SZ16 L3510–3579, with the orders from PROOF §8. -/

open scoped ContDiff BigOperators

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem word_apply (w : List (Fin d)) {f : Point d → E}
    (hf : ContDiff ℝ ∞ f) (x : Point d) :
    cellDerivs w f x = iteratedFDeriv ℝ w.length f x (fun j => basis w[j]) := by
  induction w generalizing x with
  | nil => exact (iteratedFDeriv_zero_apply _).symm
  | cons i w ih =>
    have hs : ContDiff ℝ ∞ (iteratedFDeriv ℝ w.length f) :=
      hf.iteratedFDeriv_right (by simp)
    have hd := hs.differentiable (by simp) x
    have ht : Fin.tail (fun j : Fin (w.length + 1) => basis (i :: w)[j]) =
        fun j : Fin w.length => basis w[j] := by
      funext j
      rfl
    change derivCoord i (cellDerivs w f) x =
      iteratedFDeriv ℝ (w.length + 1) f x (fun j => basis (i :: w)[j])
    rw [hd.iteratedFDeriv_succ_apply_left', ht, ← funext (fun y => ih y)]
    rfl

private theorem coefficient_jet (hrep : TorusCellRepresentative.Stmt)
    {A : Coeff d m} {k : ℕ} {M : ℝ} (hs : SmoothCoefficients A)
    (hA : CoefficientBound k M A) (i j : Fin d) (α β : Fin m) :
    CellJetBound k M (fun x => A x i j α β) := by
  intro w hw x
  let a : Point d → ℝ := fun y => A y i j α β
  obtain ⟨y, hy, z, rfl⟩ := hrep d x
  have hp : (fun t => a (t + lattice z)) = a :=
    funext fun t => congrArg (fun a : Tensor d m => a i j α β) (hs.1 t z)
  change ‖cellDerivs w a (y + lattice z)‖ ≤ M
  rw [word_apply w (hs.2 i j α β), ← iteratedFDeriv_comp_add_right, hp]
  have h := (iteratedFDeriv ℝ w.length a y).le_opNorm (fun j => basis w[j])
  exact (by simpa [basis, PiLp.norm_single] using h :
    ‖iteratedFDeriv ℝ w.length a y (fun j => basis w[j])‖ ≤
      ‖iteratedFDeriv ℝ w.length a y‖).trans (hA w.length hw y hy i j α β)

private theorem smooth_coord (i : Fin d) {f : Point d → E}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (derivCoord i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem smooth_word (w : List (Fin d)) {f : Point d → E} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (cellDerivs w f) := by
  induction w with
  | nil => exact hf
  | cons i w ih => exact smooth_coord i ih

private theorem word_add (w : List (Fin d)) {f g : Point d → E}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    cellDerivs w (fun x => f x + g x) = fun x => cellDerivs w f x + cellDerivs w g x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    funext x
    simp only [cellDerivs, ih, derivCoord,
      fderiv_fun_add ((smooth_word w hf).differentiable (by simp) x)
        ((smooth_word w hg).differentiable (by simp) x), add_apply]

private theorem word_append (w v : List (Fin d)) (f : Point d → E) :
    cellDerivs (w ++ v) f = cellDerivs w (cellDerivs v f) := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [List.cons_append, cellDerivs, ih]

private theorem jet_mul {k : ℕ} {M B : ℝ} {f g : Point d → ℝ}
    (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfj : CellJetBound k M f) (hgj : CellJetBound k B g) :
    CellJetBound k (2 ^ k * (M * B)) (fun x => f x * g x) := by
  have step (w : List (Fin d)) {f g : Point d → ℝ}
      (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
      (hfj : CellJetBound w.length M f) (hgj : CellJetBound w.length B g) (x : Point d) :
      ‖cellDerivs w (fun y => f y * g y) x‖ ≤ 2 ^ w.length * (M * B) := by
    induction w using List.reverseRecOn generalizing f g with
    | nil =>
      simpa only [cellDerivs, List.length_nil, pow_zero, one_mul, norm_mul] using
        mul_le_mul (hfj [] (by simp) x) (hgj [] (by simp) x) (norm_nonneg _) hM
    | append_singleton w i ih =>
      have restrictJet {D : ℝ} {u : Point d → ℝ}
          (hu : CellJetBound (w ++ [i]).length D u) : CellJetBound w.length D u :=
        fun v hv y => hu v (by simp; omega) y
      have diffJet {D : ℝ} {u : Point d → ℝ}
          (hu : CellJetBound (w ++ [i]).length D u) : CellJetBound w.length D (derivCoord i u) := by
        intro v hv y
        change ‖cellDerivs v (cellDerivs [i] u) y‖ ≤ D
        rw [← word_append v [i] u]
        exact hu (v ++ [i]) (by simpa using hv) y
      have hp : derivCoord i (fun y => f y * g y) =
          fun y => f y * derivCoord i g y + derivCoord i f y * g y := by
        funext y
        simp only [derivCoord, fderiv_fun_mul (hf.differentiable (by simp) y)
          (hg.differentiable (by simp) y), add_apply, smul_apply, smul_eq_mul]
        rw [mul_comm (g y)]
      rw [word_append]
      change ‖cellDerivs w (derivCoord i (fun y => f y * g y)) x‖ ≤ _
      rw [hp, word_add w (hf.mul (smooth_coord i hg)) ((smooth_coord i hf).mul hg)]
      calc
        _ ≤ 2 ^ w.length * (M * B) + 2 ^ w.length * (M * B) :=
          norm_add_le_of_le
            (ih hf (smooth_coord i hg) (restrictJet hfj) (diffJet hgj))
            (ih (smooth_coord i hf) hg (diffJet hfj) (restrictJet hgj))
        _ = _ := by simp [pow_succ]; ring
  intro w hw x
  exact (step w hf hg (fun v hv => hfj v (hv.trans hw))
    (fun v hv => hgj v (hv.trans hw)) x).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hw) (mul_nonneg hM hB))

private theorem word_comp (w : List (Fin d)) (L : E →L[ℝ] F) {u : Point d → E}
    (hu : ContDiff ℝ ∞ u) (x : Point d) :
    cellDerivs w (L ∘ u) x = L (cellDerivs w u x) := by
  rw [word_apply w (L.contDiff.comp hu), word_apply w hu,
    L.iteratedFDeriv_comp_left hu.contDiffAt (by simp)]
  rfl

private theorem jet_proj {u : Field d m} {p : ℕ} {B : ℝ} (α : Fin m)
    (hu : ContDiff ℝ ∞ u) (h : CellJetBound p B u) :
    CellJetBound p B (fun x => u x α) := by
  intro w hw x
  change ‖cellDerivs w (EuclideanSpace.proj α ∘ u) x‖ ≤ B
  rw [word_comp w _ hu]
  exact (PiLp.norm_apply_le _ α).trans (h w hw x)

private theorem jet_of_proj {u : Field d m} {p : ℕ} {B : ℝ} (hu : ContDiff ℝ ∞ u)
    (h : ∀ α, CellJetBound p B (fun x => u x α)) : CellJetBound p ((m : ℝ) * B) u := by
  intro w hw x
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  calc
    ‖cellDerivs w u x‖ = ‖∑ α, (cellDerivs w u x α) • b α‖ := by
      exact congrArg norm (b.sum_repr (cellDerivs w u x)).symm
    _ ≤ ∑ α, ‖(cellDerivs w u x α) • b α‖ := norm_sum_le _ _
    _ ≤ ∑ _α : Fin m, B := by
      refine Finset.sum_le_sum fun α _ => ?_
      rw [norm_smul, b.norm_eq_one, mul_one]
      change ‖EuclideanSpace.proj α (cellDerivs w u x)‖ ≤ B
      rw [← word_comp w _ hu]
      exact h α w hw x
    _ = (m : ℝ) * B := by simp

private theorem jet_sum {ι : Type*} [Fintype ι] {f : ι → Point d → ℝ} {p : ℕ} {B : ℝ}
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) (h : ∀ j, CellJetBound p B (f j)) :
    CellJetBound p ((Fintype.card ι : ℝ) * B) (fun x => ∑ j, f j x) := by
  intro w hw x
  rw [word_apply w (ContDiff.sum fun j _ => hf j),
    iteratedFDeriv_fun_sum_apply (fun j _ => ((hf j).of_le (by simp)).contDiffAt)]
  simp only [sum_apply, ← word_apply w (hf _)]
  exact (norm_sum_le _ _).trans <| by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ => h j w hw x

private theorem jet_sub {f g : Point d → ℝ} {p : ℕ} {B D : ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : CellJetBound p B f) (h' : CellJetBound p D g) :
    CellJetBound p (B + D) (fun x => f x - g x) := by
  intro w hw x
  rw [word_apply w (hf.sub hg),
    fun_iteratedFDeriv_sub_apply ((hf.of_le (by simp)).contDiffAt)
      ((hg.of_le (by simp)).contDiffAt)]
  simp only [sub_apply, ← word_apply w hf, ← word_apply w hg]
  exact (norm_sub_le _ _).trans (add_le_add (h w hw x) (h' w hw x))

private def thirdFluxSize (d m p : ℕ) (M P X U : ℝ) : ℝ :=
  (m : ℝ) * (P + (m : ℝ) * (2 ^ p * (M * X)) +
    (d : ℝ) * ((m : ℝ) * (2 ^ p * (M * U))))

/-- Quantitative estimate for the three terms in SZ16 L3557–3567. -/
private theorem third_flux_jet {A : Coeff d m} {χ : Corrector d m}
    {Φ : FluxPotential d m} {u₂ : SecondCorrector d m} {p : ℕ} {M P X U : ℝ}
    (hrep : TorusCellRepresentative.Stmt) (hflux : CellThirdFlux.Stmt)
    (hM : 0 ≤ M) (hX : 0 ≤ X) (hU : 0 ≤ U)
    (hs : SmoothCoefficients A) (hc : IsCorrector A χ)
    (hΦ : HasFluxPotential A (effective A χ) χ Φ)
    (hu : HasSecondCorrectors A (effective A χ) χ u₂)
    (ha : CoefficientBound p M A)
    (hPj : ∀ j i l β, CellJetBound p P (Φ j i l β))
    (hXj : ∀ k β, CellJetBound p X (χ k β))
    (hUj : ∀ k l β, CellJetBound (p + 1) U (u₂ k l β))
    (i k l : Fin d) (β : Fin m) :
    CellJetBound p (thirdFluxSize d m p M P X U) (thirdOrderFlux A χ Φ u₂ k i l β) := by
  have smoothEntry {v : Field d m} (hv : ContDiff ℝ ∞ v) (α : Fin m) :
      ContDiff ℝ ∞ (fun x => v x α) := by
    change ContDiff ℝ ∞ (EuclideanSpace.proj α ∘ v)
    exact (EuclideanSpace.proj α).contDiff.comp hv
  have productSum {v : Field d m} {B : ℝ} (hB : 0 ≤ B)
      (hv : ContDiff ℝ ∞ v) (hvj : CellJetBound p B v) (j : Fin d) (α : Fin m) :
      ContDiff ℝ ∞ (fun x => ∑ γ, A x i j α γ * v x γ) ∧
        CellJetBound p ((m : ℝ) * (2 ^ p * (M * B)))
          (fun x => ∑ γ, A x i j α γ * v x γ) := by
    have h γ := (hs.2 i j α γ).mul (smoothEntry hv γ)
    refine ⟨ContDiff.sum (fun γ _ => h γ), ?_⟩
    simpa only [Fintype.card_fin] using
      jet_sum h (fun γ => jet_mul hM hB (hs.2 i j α γ) (smoothEntry hv γ)
        (coefficient_jet hrep hs ha i j α γ) (jet_proj γ hv hvj))
  have huDiff := (hu k l β).1
  have huJet (j : Fin d) : CellJetBound p U (derivCoord j (u₂ k l β)) := by
    intro w hw y
    change ‖cellDerivs w (cellDerivs [j] (u₂ k l β)) y‖ ≤ U
    rw [← word_append]
    exact hUj k l β (w ++ [j]) (by simpa using hw) y
  refine jet_of_proj ((hflux d m A χ Φ u₂ hs hc hΦ hu k l β).1 i).1.1 ?_
  intro α
  have h₁ := productSum hX (hc k β).1 (hXj k β) l α
  have h₂ (j : Fin d) := productSum hU (smooth_coord j huDiff) (huJet j) j α
  have h₂s := ContDiff.sum (s := Finset.univ) (fun j _ => (h₂ j).1)
  have h₂j := jet_sum (fun j => (h₂ j).1) (fun j => (h₂ j).2)
  have hΦs := smoothEntry (hΦ.1 k i l β).1 α
  change CellJetBound p _ (fun x => Φ k i l β x α -
    (∑ γ, A x i l α γ * χ k β x γ) -
    (∑ j, ∑ γ, A x i j α γ * derivCoord j (u₂ k l β) x γ))
  exact jet_sub (hΦs.sub h₁.1) h₂s
    (jet_sub hΦs h₁.1 (jet_proj α (hΦ.1 k i l β).1 (hPj k i l β)) h₁.2)
    (by simpa only [Fintype.card_fin] using h₂j)

/-- Choose the cells and potentials before the order. The loss in coefficient
orders comes from estimating the flux in SZ16 L3557–3567 before applying the
potential estimate for SZ16 L3574–3579. -/
public theorem CellHigherOrderBounds.of_inputs
    (hrep : TorusCellRepresentative.Stmt)
    (hfirst : CellCorrectorBounds.Stmt)
    (hdefect : CellFluxDefectBounds.Stmt)
    (hpotential : CellFluxPotential.Stmt)
    (hsecond : CellSecondCorrectors.Stmt)
    (hflux : CellThirdFlux.Stmt)
    (hthird : CellThirdPotential.Stmt)
    (hsecondBounds : CellSecondCorrectorBounds.Stmt) :
    CellHigherOrderBounds.Stmt := by
  classical
  intro d m ell hell
  obtain ⟨CΦ, hCΦ, chooseΦ⟩ := hpotential d m
  obtain ⟨CΨ, hCΨ, chooseΨ⟩ := hthird d m
  let p (k : ℕ) := k + d + 3
  choose D hD boundD using fun (k : ℕ) (M : {M : ℝ // 0 ≤ M}) =>
    hdefect d m (p k + d + 3) ell M hell M.property
  choose X hX boundX using fun (k : ℕ) (M : {M : ℝ // 0 ≤ M}) =>
    hfirst d m (p k) ell M hell M.property
  choose U hU boundU using fun (k : ℕ) (M : {M : ℝ // 0 ≤ M}) =>
    hsecondBounds d m (p k + 1) ell M hell M.property
  let P k M := CΦ (p k) * D k M
  let B k (M : {M : ℝ // 0 ≤ M}) := thirdFluxSize d m (p k) M (P k M) (X k M) (U k M)
  let C (k : ℕ) (M : ℝ) :=
    if hM : 0 ≤ M then 1 + P k ⟨M, hM⟩ + U k ⟨M, hM⟩ + CΨ k * B k ⟨M, hM⟩ else 1
  have hP k M : 0 ≤ P k M := mul_nonneg (hCΦ _).le (hD _ _).le
  have hB k M : 0 ≤ B k M := by
    have hMp := M.property
    have hPp := hP k M
    have hXp := (hX k M).le
    have hUp := (hU k M).le
    unfold B thirdFluxSize
    positivity
  refine ⟨C, ?_, ?_⟩
  · intro k M
    by_cases hM : 0 ≤ M
    · simp only [C, dite_eq_left hM]
      have := hP k ⟨M, hM⟩
      have := (hU k ⟨M, hM⟩).le
      have := mul_nonneg (hCΨ k).le (hB k ⟨M, hM⟩)
      linarith
    · simp [C, hM]
  intro A χ he hs hc
  obtain ⟨Φ, hΦ, boundΦ⟩ := chooseΦ A χ hs hc
  obtain ⟨u₂, hu, _⟩ := hsecond d m ell A χ he hs hc
  obtain ⟨Ψ, hΨ, boundΨ⟩ := chooseΨ A χ Φ u₂ hs hc hΦ hu
  refine ⟨Φ, u₂, Ψ, hΦ, hu, hΨ, ?_⟩
  intro k M hM ha
  let M₀ : {M : ℝ // 0 ≤ M} := ⟨M, hM⟩
  have restrictCoeff (n : ℕ) (hn : n ≤ k + 3 * d + 9) : CoefficientBound n M A :=
    fun r hr => ha r (hr.trans hn)
  have hp : ∀ j i l β, CellJetBound (p k) (P k M₀) (Φ j i l β) :=
    boundΦ (p k) (D k M₀)
      (boundD k M₀ A χ he hs (restrictCoeff _ (by dsimp [p]; omega)) hc)
  have hx := boundX k M₀ A χ he hs (restrictCoeff _ (by dsimp [p]; omega)) hc
  have h₂ := boundU k M₀ A χ u₂ he hs (restrictCoeff _ (by dsimp [p]; omega)) hc hu
  have h₃ : ∀ j i k' l β, CellJetBound k (CΨ k * B k M₀) (Ψ j i k' l β) :=
    boundΨ k (B k M₀)
      (third_flux_jet hrep hflux hM (hX _ _).le (hU _ _).le hs hc hΦ hu
        (restrictCoeff (p k) (by dsimp [p]; omega)) hp hx h₂)
  have hP₀ := hP k M₀
  have hU₀ := (hU k M₀).le
  have hΨ₀ := mul_nonneg (hCΨ k).le (hB k M₀)
  have hC : C k M = 1 + P k M₀ + U k M₀ + CΨ k * B k M₀ := dite_eq_left hM
  refine ⟨?_, ?_, ?_⟩
  · intro j i l β w hw y
    exact (hp j i l β w (by dsimp [p]; omega) y).trans (by rw [hC]; linarith)
  · intro i l β w hw y
    exact (h₂ i l β w (by dsimp [p]; omega) y).trans (by rw [hC]; linarith)
  · intro j i k' l β w hw y
    exact (h₃ j i k' l β w hw y).trans (by rw [hC]; linarith)

end BoundaryLayers
