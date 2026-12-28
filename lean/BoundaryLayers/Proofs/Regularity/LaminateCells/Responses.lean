/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.LaminateCells.Pole
public import BoundaryLayers.Proofs.Regularity.Symbol.Scalar
import all BoundaryLayers.Proofs.Regularity.Symbol.Scalar
import BoundaryLayers.Proofs.Regularity.DenseKinks.AngularSymbol
import BoundaryLayers.Proofs.Regularity.BallSlope.Geometry
import BoundaryLayers.Proofs.Main.Lipschitz.Assembly
import BoundaryLayers.Proofs.Data.FormulaBoundsAndExistence.Assembly
import BoundaryLayers.Proofs.Rate.Classical.RateCoefficientFinite

/-! Continuous representatives and the scalar effective normal block. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff NNReal

namespace BoundaryLayers.LaminateCells

variable {d : ℕ}

private theorem continuousDatum_of_bound {ι : Type*} [Fintype ι] {Ω : Domain d}
    {gbar v : Point d → Vec ι} {C : ℝ} (hae : v =ᵐ[surface Ω] gbar)
    (h : ∀ x ∈ boundary Ω, ∀ y ∈ boundary Ω, ‖v x - v y‖ ≤ C * dist x y) :
    ContinuousDatum Ω gbar v := by
  let B : ℝ≥0 := Real.toNNReal C
  have hB : LipschitzOnWith B v (boundary Ω) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm]
    exact (h x hx y hy).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)
  exact ⟨hB.continuousOn, hae⟩

public theorem dirichlet_data (hd : 2 ≤ d) (Ω : Domain d) {η : ℝ} (hη : |η| < 1)
    {χ χstar : Corrector d 1} {H : Tensor d 1} (hc : HasCells (laminate d hd η) χ χstar H) :
    ∃ gbar v, DirichletData Ω (laminate d hd η) H χstar (kinkDirichlet d hd) gbar ∧
      ContinuousDatum Ω gbar v := by
  obtain ⟨he, hs, _, hg, _⟩ := setup d hd hη
  obtain ⟨gbar, hdata⟩ := (DataExists.proof d 1 hd one_pos Ω (1 - |η|) _
    χ χstar H he hs hc).1 _ hg
  obtain ⟨r, hr⟩ := Lipschitz.Dirichlet.proof d hd
  obtain ⟨M, _, hM⟩ := RateCoefficientFinite.proof (laminate d hd η) r hs
  obtain ⟨B, _, hB⟩ := hr 1 one_pos Ω (1 - |η|) M
  obtain ⟨_, _, v, hvae, _, hv⟩ := hB _ _ χ χstar H gbar he hs hM hg hc hdata
  exact ⟨gbar, v, hdata, continuousDatum_of_bound hvae hv⟩

public theorem neumann_data (hd : 2 ≤ d) (Ω : Domain d) {η : ℝ} (hη : |η| < 1)
    {χ χstar : Corrector d 1} {H : Tensor d 1} (hc : HasCells (laminate d hd η) χ χstar H) :
    ∃ gbar v, NeumannData Ω (laminate d hd η) H χstar (kinkNeumann d hd) gbar ∧
      ContinuousDatum Ω gbar v := by
  obtain ⟨he, hs, _, _, hg⟩ := setup d hd hη
  obtain ⟨gbar, hdata⟩ := (DataExists.proof d 1 hd one_pos Ω (1 - |η|) _
    χ χstar H he hs hc).2 _ hg
  obtain ⟨r, hr⟩ := Lipschitz.Neumann.proof d hd
  obtain ⟨M, _, hM⟩ := RateCoefficientFinite.proof (laminate d hd η) r hs
  obtain ⟨B, _, hB⟩ := hr 1 one_pos Ω (1 - |η|) M
  obtain ⟨_, _, v, hvae, _, hv⟩ := hB _ _ χ χstar H gbar he hs hM hg hc hdata
  exact ⟨gbar, v, hdata, continuousDatum_of_bound hvae hv⟩

public theorem scalarForm_laminate {i : Fin d} {f : ℝ → ℝ} {a : ℝ}
    {χ : Corrector d 1} {H : Tensor d 1} (hH : Kink.CellProfile i f a χ H) (n w : Point d) :
    scalarForm H n w = inner ℝ n w + (a - 1) * n i * w i := by
  classical
  unfold scalarForm
  have hentry (j k : Fin d) : H j k 0 0 = if j = k then (if j = i then a else 1) else 0 := by
    rw [hH.2]
    split <;> simp
  simp_rw [hentry]
  calc
    _ = ∑ j, n j * (if j = i then a else 1) * w j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk
        simp [Ne.symm hk]
      · simp
    _ = (∑ j, n j * w j) + (a - 1) * n i * w i := by
      have hsum : (∑ j : Fin d, if j = i then (a - 1) * n i * w i else 0) =
          (a - 1) * n i * w i := by simp
      rw [← hsum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hji : j = i
      · subst j
        simp only [ite_true]
        ring
      · simp [hji]
    _ = _ := by simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

public theorem prefactor_laminate {i : Fin d} {f : ℝ → ℝ} {a : ℝ}
    {χ : Corrector d 1} {H : Tensor d 1} (hH : Kink.CellProfile i f a χ H) (n : Point d) (l : Fin d) :
    neumannPrefactor H n l 0 0 =
      (if l = i then a else 1) * n l / (‖n‖ ^ 2 + (a - 1) * (n i) ^ 2) := by
  rw [DenseKinks.neumannPrefactor_scalar, scalarForm_laminate hH, real_inner_self_eq_norm_sq]
  congr 1
  · rw [Finset.sum_eq_single l]
    · rw [hH.2]
      simp [mul_comm]
    · intro j _ hj
      simp [hH.2, Ne.symm hj]
    · simp
  · ring


public theorem symbol_at_axis {i : Fin d} {f : ℝ → ℝ} {a ell : ℝ}
    {χ : Corrector d 1} {H : Tensor d 1} (hH : Kink.CellProfile i f a χ H)
    (he : Elliptic ell (fun _ : Point d => H))
    {w : Point d} (hw : ‖w‖ = 1) (hw₀ : w i = 0) :
    symbol (tensorMap H) (basis i) w =
      ((√a : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (PhaseVec (Fin 1)) := by
  have hsym (j k : Fin d) : H j k = H k j := by
    by_cases h : j = k
    · subst j
      rfl
    · rw [hH.2, hH.2, ite_eq_right h, ite_eq_right (Ne.symm h)]
  have hi : ‖(basis i : Point d)‖ = 1 := by simp [basis]
  have ho : inner ℝ (basis i) w = 0 := (inner_axis i w).trans hw₀
  rw [symbol_tensorMap_scalar he hsym _ _ hi hw ho]
  rw [scalarForm_laminate hH, scalarForm_laminate hH, scalarForm_laminate hH]
  simp only [ho]
  simp [hw, hw₀, basis]

public theorem prefactor_polar {i : Fin d} {f : ℝ → ℝ} {a : ℝ}
    {χ : Corrector d 1} {H : Tensor d 1} (hH : Kink.CellProfile i f a χ H)
    {w : Point d} (hw : ‖w‖ = 1) (hw₀ : w i = 0) {r : ℝ} (hr : |r| ≤ 1) (l : Fin d) :
    neumannPrefactor H (nearPoint (basis i) w r) l 0 0 =
      (if l = i then a * √(1 - r ^ 2) else r * w l) / (a + (1 - a) * r ^ 2) := by
  have hi : ‖(basis i : Point d)‖ = 1 := by simp [basis]
  have ho : inner ℝ (basis i) w = 0 := (inner_axis i w).trans hw₀
  have hn := BallSlope.nearPoint_unit hi hw ho hr
  have hs : 0 ≤ 1 - r ^ 2 := by
    rw [sub_nonneg, ← sq_abs]
    calc
      _ ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hr 2
      _ = _ := one_pow 2
  have hni : nearPoint (basis i) w r i = √(1 - r ^ 2) := by simp [nearPoint, basis, hw₀]
  rw [prefactor_laminate hH, hn, hni, Real.sq_sqrt hs]
  have hden : 1 ^ 2 + (a - 1) * (1 - r ^ 2) = a + (1 - a) * r ^ 2 := by ring
  rw [hden]
  by_cases hli : l = i
  · subst l
    simp [hni]
  · simp [hli, nearPoint, basis]


public theorem prefactor_polar_smooth {a : ℝ} (ha : 0 < a) (i l : Fin d) (w : Point d) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Point d =>
      (if l = i then a * √(1 - z.1 ^ 2) else z.1 * z.2 l) /
        (a + (1 - a) * z.1 ^ 2)) (0, w) := by
  have hs : ContDiffAt ℝ ∞ (fun z : ℝ × Point d => z.1 ^ 2) (0, w) := contDiffAt_fst.pow 2
  have hroot : ContDiffAt ℝ ∞ (fun z : ℝ × Point d => √(1 - z.1 ^ 2)) (0, w) :=
    (contDiffAt_const.sub hs).sqrt (by norm_num)
  refine ContDiffAt.div ?_ (contDiffAt_const.add (contDiffAt_const.mul hs)) ?_
  · by_cases hl : l = i
    · simpa only [ite_eq_left hl] using contDiffAt_const.mul hroot
    · simpa only [ite_eq_right hl] using
        (contDiffAt_fst.mul ((contDiff_piLp_apply (i := l) 2).contDiffAt.comp _ contDiffAt_snd))
  · simpa using ha.ne'

end BoundaryLayers.LaminateCells


