/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.LaminateCells.Currents
public import BoundaryLayers.Proofs.Regularity.LaminateCells.Responses
public import BoundaryLayers.Proofs.Regularity.ConeHead.NeumannPairing
public import BoundaryLayers.Defs.Phase.Layer
import BoundaryLayers.Proofs.Kink.CoordinateIntegrationAndTrig.CoordinateTrig

/-! Exact reduction of the Neumann entries to one scalar trace pairing. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace BoundaryLayers.LaminateCells

variable {d : ℕ}

private theorem sine_even_pair_zero {q : ℝ → ℝ}
    (he : ∀ s, q (1 - s) = q s) :
    (∫ s in (0 : ℝ)..1, Kink.sine s * q s) = 0 := by
  have hs (s : ℝ) : Kink.sine (1 - s) = -Kink.sine s := by
    unfold Kink.sine
    rw [mul_sub, mul_one, Real.sin_two_pi_sub]
  let F := fun s => Kink.sine s * q s
  have H := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1) F 1
  have hF : (fun s => F (1 - s)) = fun s => -F s := by
    funext s
    simp [F, hs, he]
  rw [hF, sub_self, sub_zero, intervalIntegral.integral_neg] at H
  linarith

private theorem cosine_reflect (s : ℝ) : Kink.cosine (1 - s) = Kink.cosine s := by
  unfold Kink.cosine
  rw [mul_sub, mul_one, Real.cos_two_pi_sub]

private theorem neumann_cell_mean_zero (hd : 2 ≤ d) {η : ℝ} (hη : |η| < 1)
    {f : ℝ → ℝ}
    (hder : ∀ s, HasDerivAt f (√(1 - η ^ 2) / scalar η s - 1) s)
    (n : Point d) (k : Fin d) :
    average (fun y => neumannMeanIntegrand (columns ⟨0, by omega⟩ f) 0 n
      (fun z => kinkNeumann d hd (0, z)) k y 0) = 0 := by
  classical
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  let a := √(1 - η ^ 2)
  let T := tangent n i j
  let q (s : ℝ) : ℝ := T k + (if k = i then a / scalar η s - 1 else 0) * T i
  have hform (y : Point d) :
      neumannMeanIntegrand (columns i f) 0 n (fun z => kinkNeumann d hd (0, z)) k y 0 =
        Kink.sine (y i) * q (y i) := by
    simp only [neumannMeanIntegrand, vec, PiLp.toLp_apply, Pi.zero_apply, add_zero]
    change (∑ l, ∑ b, ∑ α : Fin 1, kinkNeumann d hd (0, y) (l, b, α) *
      (fderiv ℝ (fun z => affine k (0 : Fin 1) z + columns i f k 0 z) y (tangent n l b) : Value 1) α) = _
    simp only [Fin.sum_univ_one]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · have hg : kinkNeumann d hd (0, y) (i, j, 0) = Kink.sine (y i) := by simp [kinkNeumann, i, j, Kink.sine, vec]
        rw [hg]
        have ha : HasFDerivAt (affine k (0 : Fin 1))
            ((EuclideanSpace.proj (𝕜 := ℝ) k).smulRight (basis 0)) y :=
          ((EuclideanSpace.proj (𝕜 := ℝ) k).smulRight (basis (0 : Fin 1))).hasFDerivAt
        by_cases hk : k = i
        · rw [columns, ite_eq_left hk]
          let P : Point d →L[ℝ] ℝ := EuclideanSpace.proj i
          have hh := ((hder (y i)).comp_hasFDerivAt y P.hasFDerivAt).smul_const (basis (0 : Fin 1))
          have hrep : Kink.profile i f = (fun z => (f ∘ P) z • basis (0 : Fin 1)) := by
            funext z
            ext β
            obtain rfl : β = 0 := Subsingleton.elim _ _
            simp [P, Kink.profile, vec, basis]
          rw [hrep]
          change Kink.sine (y i) * (fderiv ℝ ((affine k 0 : Field d 1) + fun z => (f ∘ P) z • basis 0) y T : Value 1) 0 = _
          rw [(ha.add hh).fderiv]
          simp [T, q, hk, a, P, basis, mul_comm]
        · rw [columns, ite_eq_right hk]
          simp only [Pi.zero_apply, add_zero]
          rw [ha.fderiv]
          simp [q, T, hk, basis]
      · intro b _ hb
        have hz : kinkNeumann d hd (0, y) (i, b, 0) = 0 := by
          change b ≠ (⟨1, by omega⟩ : Fin d) at hb
          simp [kinkNeumann, hb, vec]
        rw [hz, zero_mul]
      · simp
    · intro l _ hl
      have hz (b : Fin d) : kinkNeumann d hd (0, y) (l, b, 0) = 0 := by
        change l ≠ (⟨0, by omega⟩ : Fin d) at hl
        simp [kinkNeumann, hl, vec]
      simp [hz]
    · simp
  have hscalar : Continuous (scalar η) :=
    continuous_const.add (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  have hbase : Continuous (fun s => a / scalar η s - 1) :=
    (continuous_const.div hscalar (fun s => (profile_pos hη s).ne')).sub continuous_const
  have hq : Continuous q := by
    by_cases hk : k = i
    · unfold q
      simp only [ite_eq_left hk]
      exact (continuous_const (y := T k)).add (hbase.mul_const (T i))
    · simpa only [q, ite_eq_right hk, zero_mul, add_zero] using (continuous_const (y := T k))
  have hs : Continuous Kink.sine := Real.continuous_sin.comp (continuous_const.mul continuous_id)
  change average (fun y => neumannMeanIntegrand (columns i f) 0 n
    (fun z => kinkNeumann d hd (0, z)) k y 0) = 0
  simp only [hform]
  rw [(KinkCoordinateAverage.proof i (fun s => Kink.sine s * q s) (hs.mul hq)).2]
  exact sine_even_pair_zero (fun s => by simp [q, scalar, cosine_reflect])

public theorem neumann_input_potential (hd : 2 ≤ d) (x : Point d) :
    ConeHead.neumann_input (fun θ => kinkNeumann d hd (x, θ)) =
      potential ⟨0, by omega⟩ ⟨1, by omega⟩ 1 := by
  funext l k θ
  ext α
  obtain rfl : α = 0 := Subsingleton.elim _ _
  change (if l = (⟨0, by omega⟩ : Fin d) ∧ k = (⟨1, by omega⟩ : Fin d) then
    Kink.sine (θ ⟨0, by omega⟩) else 0) = _
  by_cases h : l = (⟨0, by omega⟩ : Fin d) ∧ k = (⟨1, by omega⟩ : Fin d) <;>
    simp [potential, h, Kink.profile, vec]

private theorem phasePair_scale {g h : Field d 1} (c : ℝ) :
    phasePair (fun θ => c • g θ) h = c * phasePair g h := by
  unfold phasePair average
  simp only [real_inner_smul_left, integral_const_mul]

public theorem neumann_entry_formula (hd : 2 ≤ d) {η : ℝ} (hη : |η| < 1)
    {Ω : Domain d} {f : ℝ → ℝ} {H : Tensor d 1} (hf : ContDiff ℝ ∞ f)
    (hder : ∀ s, HasDerivAt f (√(1 - η ^ 2) / scalar η s - 1) s)
    (hc : HasCells (laminate d hd η) (columns ⟨0, by omega⟩ f) (columns ⟨0, by omega⟩ f) H)
    (hH : Kink.CellProfile (⟨0, by omega⟩ : Fin d) f (√(1 - η ^ 2)) (columns ⟨0, by omega⟩ f) H)
    {gbar : Point d → Vec (NeumannIndex d 1)}
    (hgbar : NeumannData Ω (laminate d hd η) H (columns ⟨0, by omega⟩ f) (kinkNeumann d hd) gbar)
    {x : Point d} (hx : x ∈ boundary Ω) (hn : Diophantine (Ω.normal x))
    {u : LiftFunction d 1}
    (hu : NeumannLift (laminate d hd η) (Ω.normal x)
      (liftTangentDatum (Ω.normal x) (potential ⟨0, by omega⟩ ⟨1, by omega⟩ 1)) u)
    (l k : Fin d) :
    gbar x (l, k, 0) = if k = (⟨0, by omega⟩ : Fin d) then 0 else
      neumannPrefactor H (Ω.normal x) l 0 0 * (η * Ω.normal x k) *
        phasePair (Kink.profile ⟨0, by omega⟩ Kink.cosine) (fun θ => u (θ, 0)) := by
  let i : Fin d := ⟨0, by omega⟩
  let n := Ω.normal x
  let A := laminate d hd η
  let χ := columns i f
  let G := fun y => kinkNeumann d hd (x, y)
  let b := potential i k (η / (2 * Real.pi))
  obtain ⟨he, hs, _, _, hg⟩ := setup d hd hη
  obtain ⟨_, V, hV, hInt, hv⟩ := hgbar.2.2 x hx hn
  have hG : TorusSmooth G := ⟨hg.1.comp (contDiff_const.prodMk contDiff_id), hg.2 x⟩
  have hu' : NeumannLift A n (liftTangentDatum n (ConeHead.neumann_input G)) u := by
    rw [neumann_input_potential hd x]
    exact hu
  have hb : liftTangentDatum n b = neumannLiftDatum A H χ n k 0 := by
    funext θ
    exact test_potential_flux hd hη hf hder hH n θ k
  have hm := (ConeHead.neumann_mean_pairing hd one_pos he hs hc.2.1 hG hV hu' k 0
    (potential_smooth i k _) hb).2
  have hzero : average (fun y => neumannMeanIntegrand χ 0 n G k y 0) = 0 :=
    neumann_cell_mean_zero hd hη hder n k
  rw [hzero, zero_sub, hb] at hm
  rw [hv, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
  change neumannPrefactor H n l 0 0 * (average (neumannMeanIntegrand χ V n G k)) 0 =
    if k = i then 0 else _
  have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integral_comp_comm (hInt k)
  change average (fun y => neumannMeanIntegrand χ V n G k y 0) =
    (average (neumannMeanIntegrand χ V n G k)) 0 at hcomp
  have htestf : neumannLiftDatum A H χ n k 0 = fun θ => if k = i then 0 else
      (-η * n k) • Kink.profile i Kink.cosine θ := by
    funext θ
    exact neumann_test_flux hd hη hf hder hH n θ k
  rw [← hcomp, hm, htestf]
  by_cases hk : k = i
  · rw [ite_eq_left hk]
    have htest : (fun θ => if k = i then (0 : Value 1) else
      (-η * n k) • Kink.profile i Kink.cosine θ) = 0 := by funext θ; simp [hk]
    rw [htest]
    simp [phasePair, average]
  · rw [ite_eq_right hk]
    have htest : (fun θ => if k = i then (0 : Value 1) else
      (-η * n k) • Kink.profile i Kink.cosine θ) =
        fun θ => (-η * n k) • Kink.profile i Kink.cosine θ := by simp [hk]
    rw [htest, phasePair_scale]
    ring


public theorem neumann_entry_polar (hd : 2 ≤ d) {η : ℝ} (hη : |η| < 1)
    {Ω : Domain d} {f : ℝ → ℝ} {H : Tensor d 1} (hf : ContDiff ℝ ∞ f)
    (hder : ∀ s, HasDerivAt f (√(1 - η ^ 2) / scalar η s - 1) s)
    (hc : HasCells (laminate d hd η) (columns ⟨0, by omega⟩ f) (columns ⟨0, by omega⟩ f) H)
    (hH : Kink.CellProfile (⟨0, by omega⟩ : Fin d) f (√(1 - η ^ 2)) (columns ⟨0, by omega⟩ f) H)
    {gbar : Point d → Vec (NeumannIndex d 1)}
    (hgbar : NeumannData Ω (laminate d hd η) H (columns ⟨0, by omega⟩ f) (kinkNeumann d hd) gbar)
    {x : Point d} (hx : x ∈ boundary Ω) (hn : Diophantine (Ω.normal x))
    {r : ℝ} (hr : |r| ≤ 1) {w : Point d} (hw : ‖w‖ = 1) (hw₀ : w ⟨0, by omega⟩ = 0)
    (hnpolar : Ω.normal x = nearPoint (basis ⟨0, by omega⟩) w r)
    {u : LiftFunction d 1}
    (hu : NeumannLift (laminate d hd η) (Ω.normal x)
      (liftTangentDatum (Ω.normal x) (potential ⟨0, by omega⟩ ⟨1, by omega⟩ 1)) u)
    (l k : Fin d) :
    let i : Fin d := ⟨0, by omega⟩
    let a := √(1 - η ^ 2)
    gbar x (l, k, 0) = r *
      (if k = i then 0 else
        (if l = i then a * √(1 - r ^ 2) else r * w l) / (a + (1 - a) * r ^ 2) *
          (η * w k) * phasePair (Kink.profile i Kink.cosine) (fun θ => u (θ, 0))) := by
  intro i a
  rw [neumann_entry_formula hd hη hf hder hc hH hgbar hx hn hu, hnpolar,
    prefactor_polar hH hw hw₀ hr]
  change (if k = i then 0 else _) = _
  by_cases hk : k = i
  · simp only [ite_eq_left hk, mul_zero]
  · have hkcoord : nearPoint (basis i) w r k = r * w k := by
      simp [nearPoint, basis, hk]
    rw [ite_eq_right hk, ite_eq_right hk, hkcoord]
    ring

end BoundaryLayers.LaminateCells

