/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.LaminateCells.Energies
import BoundaryLayers.Proofs.Regularity.Theorems
import BoundaryLayers.Proofs.Kink.NoDifferentiableRepresentative.Sphere
import BoundaryLayers.Proofs.Regularity.DenseKinks.NeumannCone
import all BoundaryLayers.Proofs.Regularity.DenseKinks.DirichletCone

/-! Identification of the even part of the pole expansions. -/

noncomputable section

open scoped ContDiff

namespace BoundaryLayers.LaminateCells

variable {D : ℕ}

private theorem symmetric_profile {d : ℕ} {i : Fin d} {f : ℝ → ℝ} {a : ℝ}
    {χ : Corrector d 1} {H : Tensor d 1} (hH : Kink.CellProfile i f a χ H) :
    ∀ j k, H j k = H k j := by
  intro j k
  by_cases h : j = k
  · subst j
    rfl
  · rw [hH.2, hH.2, ite_eq_right h, ite_eq_right (Ne.symm h)]

private theorem dirichlet_test_axis {d : ℕ} (i : Fin d) (f : ℝ → ℝ) :
    (fun θ => -∑ l, direction (axis i) l • columns i f l 0 θ) =
      Kink.profile i (fun s => -f s) := by
  classical
  funext θ
  rw [direction_axis, Finset.sum_eq_single i]
  · ext α
    simp [basis, columns, Kink.profile, vec]
  · intro l _ hl
    simp [columns, hl]
  · simp

private theorem dirichlet_energy_normalize {d : ℕ} {i : Fin d} {f : ℝ → ℝ}
    {a : ℝ} {χ : Corrector d 1} {H : Tensor d 1}
    (hH : Kink.CellProfile i f a χ H) (b : Value 1) :
    (vec ((normalBlock H (direction (axis i)))⁻¹.mulVec b) : Value 1) 0 = b 0 / a := by
  have hnorm : (normalBlock H (direction (axis i))).det = a := by
    rw [DenseKinks.normalBlock_scalar, scalarForm_laminate hH, direction_axis]
    simp [basis]
  rw [Matrix.det_fin_one] at hnorm
  simp [Matrix.mulVec, dotProduct, hnorm, vec, Ring.inverse_eq_inv, div_eq_mul_inv, mul_comm]

public theorem dirichlet_cone_entries (hD : 1 ≤ D) (hd : 2 ≤ D + 1) (Ω : Domain (D + 1))
    (hball : Ω.interior = Metric.ball 0 1)
    {η : ℝ} (hη : |η| < 1) (hη₀ : η ≠ 0)
    {f : ℝ → ℝ} {H : Tensor (D + 1) 1}
    (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f 1)
    (hder : ∀ s, HasDerivAt f (√(1 - η ^ 2) / scalar η s - 1) s)
    (hc : HasCells (laminate (D + 1) hd η) (columns ⟨0, by omega⟩ f) (columns ⟨0, by omega⟩ f) H)
    (hH : Kink.CellProfile (⟨0, by omega⟩ : Fin (D + 1)) f (√(1 - η ^ 2))
      (columns ⟨0, by omega⟩ f) H)
    {gbar v : Field (D + 1) 1}
    (hgbar : DirichletData Ω (laminate (D + 1) hd η) H (columns ⟨0, by omega⟩ f)
      (kinkDirichlet (D + 1) hd) gbar)
    (hv : ContinuousDatum Ω gbar v) :
    let i : Fin (D + 1) := ⟨0, by omega⟩
    ∃ (L : Point (D + 1) →L[ℝ] Value 1) (C : ℝ),
      ∀ w r x, x ∈ boundary Ω → ‖w‖ = 1 → w i = 0 → 0 < r → r ≤ 1 / 2 →
        x = nearPoint (basis i) w r →
        |v x 0 - v (basis i) 0 - r * (L w 0 + (1 - √(1 - η ^ 2)) / (η * √√(1 - η ^ 2)))| ≤ C * r ^ 2 := by
  intro i
  let A := laminate (D + 1) hd η
  let k := axis i
  let χ := columns i f
  obtain ⟨he, hs, ha, hg, _⟩ := setup (D + 1) hd hη
  obtain ⟨hboundary, hn⟩ := KinkBallNormal.proof Ω hd hball
  have hx₀ : basis i ∈ boundary Ω := by rw [hboundary, Metric.mem_sphere, dist_zero_right]; simp [basis]
  have hn₀ : Ω.normal (basis i) = direction k := (hn _ hx₀).trans (direction_axis i).symm
  obtain ⟨φ, ψ, E₀, E, hφ, hψ, hE, hcone, _⟩ :=
    ConeData.Dirichlet.proof D 1 Ω (1 - |η|) A _ χ χ H gbar v k (basis i)
      hD he hs hg hc hgbar hv (axis_primitive i) hx₀ hn₀
  have hsine : ContDiff ℝ ∞ Kink.sine :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hpsine : Function.Periodic Kink.sine 1 := by
    intro s
    unfold Kink.sine
    rw [mul_add, mul_one, Real.sin_add_two_pi]
  have hφ₀ := axis_layer A i hsine hpsine
  have hψ₀ := axis_layer A i hf.neg (fun s => congrArg Neg.neg (hp s))
  have hrat := (RegRationalLayer.proof D 1 (1 - |η|) A k hD he hs (axis_primitive i)).1
  obtain ⟨p, _, hup⟩ := hrat _ (profile_torusSmooth i hsine hpsine)
  obtain ⟨q, _, huq⟩ := hrat _ (profile_torusSmooth i hf.neg (fun s => congrArg Neg.neg (hp s)))
  change LayerLimit A (direction k) (Kink.profile i Kink.sine) φ at hφ
  have hφeq : φ = Kink.profile i Kink.sine :=
    (hup _ hφ).trans (hup _ (direction_axis i ▸ hφ₀)).symm
  have hψ' := hψ 0
  change LayerLimit (adjoint A) (direction k) (fun θ => -∑ l, direction k l • columns i f l 0 θ) (ψ 0) at hψ'
  rw [show adjoint A = A from ha, dirichlet_test_axis i f] at hψ'
  have hψeq : ψ 0 = Kink.profile i (fun s => -f s) :=
    (huq _ hψ').trans (huq _ (direction_axis i ▸ hψ₀)).symm
  obtain ⟨ellH, _, heH, _⟩ := hc.2.2.2.2.2.2.2.2
  obtain ⟨L, C, hLC⟩ := hcone.1
  refine ⟨L, C, fun w r x hx hw hw₀ hr hr' hxw => ?_⟩
  have ho : inner ℝ (direction k) w = 0 := by rw [direction_axis, inner_axis, hw₀]
  obtain ⟨hvalue, hEw⟩ := hE w hw ho
  have hvalue' := hvalue 0
  rw [hφeq, hψeq] at hvalue'
  have hEeq := DenseKinks.valueEnergy_unique
    (fun v₁ v₂ h₁ h₂ => ((RegSlowSolution.proof (D + 1) 1 ellH H k w heH
      (axis_primitive i) hw ho).2.2 v₁ v₂ h₁ h₂).1)
    ho hvalue' (dirichlet_energy hH heH hη hη₀ hf hp hder hw hw₀)
  have hentry : E w 0 = (1 - √(1 - η ^ 2)) / (η * √√(1 - η ^ 2)) := by
    rw [hEw, dirichlet_energy_normalize hH, hEeq]
    have ha₀ : 0 < √(1 - η ^ 2) := effective_pos hη
    have ha₁ := Real.sq_sqrt ha₀.le
    field_simp
    nlinarith only [ha₁]
  have hxnear : Ω.normal x = nearPoint (direction k) w r := by rw [hn _ hx, hxw, direction_axis]
  have hbd := (PiLp.norm_apply_le (v x - v (basis i) - r • (L w + E w)) 0).trans
    (hLC w r x hx hw ho hr hr' hxnear)
  simpa only [Real.norm_eq_abs, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hentry] using hbd


public theorem neumann_cone_entries (hD : 1 ≤ D) (hd : 2 ≤ D + 1) (Ω : Domain (D + 1))
    (hball : Ω.interior = Metric.ball 0 1) {η : ℝ} (hη : |η| < 1)
    {f : ℝ → ℝ} {H : Tensor (D + 1) 1}
    (hf : ContDiff ℝ ∞ f)
    (hder : ∀ s, HasDerivAt f (√(1 - η ^ 2) / scalar η s - 1) s)
    (hc : HasCells (laminate (D + 1) hd η) (columns ⟨0, by omega⟩ f) (columns ⟨0, by omega⟩ f) H)
    (hH : Kink.CellProfile (⟨0, by omega⟩ : Fin (D + 1)) f (√(1 - η ^ 2))
      (columns ⟨0, by omega⟩ f) H)
    {gbar v : Point (D + 1) → Vec (NeumannIndex (D + 1) 1)}
    (hgbar : NeumannData Ω (laminate (D + 1) hd η) H (columns ⟨0, by omega⟩ f)
      (kinkNeumann (D + 1) hd) gbar)
    (hv : ContinuousDatum Ω gbar v) :
    let i : Fin (D + 1) := ⟨0, by omega⟩
    let j : Fin (D + 1) := ⟨1, by omega⟩
    ∃ (L : Point (D + 1) →L[ℝ] Vec (NeumannIndex (D + 1) 1)) (C : ℝ),
      ∀ w r x, x ∈ boundary Ω → ‖w‖ = 1 → w i = 0 → 0 < r → r ≤ 1 / 2 →
        x = nearPoint (basis i) w r → ∀ l k,
        |v x (l, k, 0) - v (basis i) (l, k, 0) - r * (L w (l, k, 0) -
          (if l = i ∧ k ≠ i then η * w j * w k / (2 * √√(1 - η ^ 2)) else 0))| ≤ C * r ^ 2 := by
  intro i j
  let A := laminate (D + 1) hd η
  let p := axis i
  let χ := columns i f
  let g := kinkNeumann (D + 1) hd
  have hj : j ≠ i := Fin.ne_of_val_ne (by change 1 ≠ 0; decide)
  obtain ⟨he, hs, ha, _, hg⟩ := setup (D + 1) hd hη
  obtain ⟨hb, hn⟩ := KinkBallNormal.proof Ω hd hball
  have hx₀ : basis i ∈ boundary Ω := by rw [hb, Metric.mem_sphere, dist_zero_right]; simp [basis]
  have hn₀ : Ω.normal (basis i) = direction p := (hn _ hx₀).trans (direction_axis i).symm
  obtain ⟨b, J, J', E₀, E, hbs, hbflux, hJ, hJ', hE, hcone, _⟩ :=
    ConeData.Neumann.proof D 1 Ω (1 - |η|) A g χ χ H gbar v p (basis i)
      hD he hs hg hc hgbar hv (axis_primitive i) hx₀ hn₀
  have hgpot : (fun l k θ => vec fun α => g (basis i, θ) (l, k, α)) = potential i j 1 := by
    funext l k θ
    ext α
    obtain rfl : α = 0 := Subsingleton.elim _ _
    change (if l = i ∧ k = j then Kink.sine (θ i) else 0) = (potential i j 1 l k θ) 0
    by_cases h : l = i ∧ k = j <;> simp [potential, Kink.profile, h, vec]
  rw [hgpot] at hJ
  let Q := boundaryCurrent (basis i) (potential i j 1)
  have hQ : LayerCurrent A (direction p) (potential i j 1) Q :=
    direction_axis i ▸ potential_current A i j 1
  obtain ⟨Z, _, hZ⟩ := (RegRationalLayer.proof D 1 (1 - |η|) A p hD he hs
    (axis_primitive i)).2 _ (potential_smooth i j 1)
  have hJQ : J = Q := (hZ _ hJ).trans (hZ _ hQ).symm
  obtain ⟨ellH, _, heH, _⟩ := hc.2.2.2.2.2.2.2.2
  have hsym := symmetric_profile hH
  have hpunit : ‖direction p‖ = 1 := by rw [direction_axis]; simp [basis]
  obtain ⟨L, C, hLC⟩ := hcone.1
  refine ⟨L, C, fun w r x hx hw hw₀ hr hr' hxw l k => ?_⟩
  have ho : inner ℝ (direction p) w = 0 := by rw [direction_axis, inner_axis, hw₀]
  obtain ⟨hEnergy, hEw⟩ := hE w hw ho
  let test := potential i k (η / (2 * Real.pi))
  let current := boundaryCurrent (basis i) test
  have hcurr : LayerCurrent A (direction p) test current :=
    direction_axis i ▸ potential_current A i k (η / (2 * Real.pi))
  have hJ'k := hJ' k 0
  change LayerCurrent (adjoint A) (direction p) (b k 0) (J' k 0) at hJ'k
  rw [show adjoint A = A from ha] at hJ'k
  have hflux (n : Point (D + 1)) (hn₁ : ‖n‖ = 1) :
      liftTangentDatum n (b k 0) = liftTangentDatum n test := by
    funext θ
    exact (hbflux k 0 n θ hn₁).trans (test_potential_flux hd hη hf hder hH n θ k).symm
  have heq := DenseKinks.neumann_energy_from_current RegSlowSolution.proof he hs heH hsym
    (axis_primitive i) hw ho (hbs k 0) (potential_smooth i k _)
    (hflux (direction p) hpunit) (hflux w hw) hJ.1 hJ'k hcurr (hEnergy k 0)
  rw [hJQ] at heq
  have hcanonical := DenseKinks.neumann_scalar_energy RegSlowSolution.proof heH hsym
    (axis_primitive i) hpunit hw ho hQ.1 hcurr.1
  dsimp only at hcanonical
  rw [← heq] at hcanonical
  have hexact := DenseKinks.fluxEnergy_unique RegSlowSolution.proof heH (axis_primitive i) hw ho hcurr.1
    hcanonical (neumann_energy hH heH hj hw hw₀ (k := k))
  change (E₀ w k) 0 = (if k = i then 0 else η * w j * w k / (2 * √√(1 - η ^ 2))) at hexact
  have hzero : neumannPrefactor H (direction p) l 0 0 = if l = i then 1 else 0 := by
    have ha₀ := effective_pos hη
    rw [direction_axis, prefactor_laminate (i := i) hH]
    have hi : ‖basis i‖ = 1 := by simp [basis]
    rw [hi]
    have hbi : (basis i : Point (D + 1)) i = 1 := by simp [basis]
    rw [hbi]
    by_cases hl : l = i
    · subst l
      rw [hbi]
      simp only [ite_true, one_pow, mul_one]
      rw [show 1 + (√(1 - η ^ 2) - 1) = √(1 - η ^ 2) by ring, div_self ha₀.ne']
    · simp [basis, hl]
  have hentry : E w (l, k, 0) =
      -(if l = i ∧ k ≠ i then η * w j * w k / (2 * √√(1 - η ^ 2)) else 0) := by
    rw [hEw]
    change -((neumannPrefactor H (direction p) l).mulVec (E₀ w k) 0) = _
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, hzero, hexact]
    by_cases hl : l = i <;> by_cases hk : k = i <;> simp [hl, hk]
  have hxnear : Ω.normal x = nearPoint (direction p) w r := by rw [hn _ hx, hxw, direction_axis]
  have hbd := (PiLp.norm_apply_le (v x - v (basis i) - r • (L w + E w)) (l, k, 0)).trans
    (hLC w r x hx hw ho hr hr' hxnear)
  simp only [Real.norm_eq_abs, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hentry] at hbd
  rw [← sub_eq_add_neg] at hbd
  exact hbd

end BoundaryLayers.LaminateCells

