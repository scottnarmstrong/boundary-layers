/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Main.Cones
public import BoundaryLayers.Statements.Regularity.Cones
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.FDeriv.Congr
import BoundaryLayers.Proofs.Regularity.Symbol.Scalar
import BoundaryLayers.Proofs.Regularity.Ball.Modes

/-! Identification of the scalar Dirichlet cone energy. -/

noncomputable section

namespace BoundaryLayers.DenseKinks

variable {d m : ℕ}

private theorem valueEnergy_unique {H : Tensor d m} {k : PhaseMode d} {ω : Point d}
    {φ ψ : Field d m} {e e' : ℝ}
    (huniq : ∀ w w' : Field d m, SlowSolution H k ω w → SlowSolution H k ω w' →
      (∀ x, inner ℝ (direction k) x = 0 → w x = w' x) →
      ∀ x, inner ℝ (direction k) x ≤ 0 → w x = w' x)
    (hω : inner ℝ (direction k) ω = 0)
    (he : ValueEnergy H k φ ψ ω e) (he' : ValueEnergy H k φ ψ ω e') :
    e = e' := by
  rcases he with ⟨w, hw, htrace, rfl⟩
  rcases he' with ⟨w', hw', htrace', rfl⟩
  have heq := huniq w w' hw hw' fun x hx => (htrace x hx).trans (htrace' x hx).symm
  have hderiv (x : Point d) (hx : inner ℝ (direction k) x = 0) :
      fderiv ℝ w x = fderiv ℝ w' x := by
    let S : Set (Point d) := {y | inner ℝ (direction k) y ≤ 0}
    have hS : UniqueDiffOn ℝ S := by
      apply uniqueDiffOn_convex
      · exact convex_halfSpace_le ((innerSL ℝ (direction k)).toLinearMap.isLinear) 0
      · by_cases hk : direction k = 0
        · simp [S, hk]
        · have hpos : 0 < ‖direction k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk)
          have hym : -(direction k) ∈ {y | inner ℝ (direction k) y < 0} := by
            simp only [Set.mem_ofPred_eq, inner_neg_right, real_inner_self_eq_norm_sq]
            linarith
          have ho : IsOpen {y | inner ℝ (direction k) y < 0} :=
            isOpen_lt (continuous_const.inner continuous_id) continuous_const
          have hsub : {y | inner ℝ (direction k) y < 0} ⊆ S := by
            intro y hy
            change inner ℝ (direction k) y < 0 at hy
            change inner ℝ (direction k) y ≤ 0
            exact hy.le
          exact ⟨_, interior_maximal hsub ho hym⟩
    have hxS : x ∈ S := hx.le
    have hd (v : Field d m) (hv : SlowSolution H k ω v) :
        DifferentiableAt ℝ v x := by
      obtain ⟨U, ho, hU, hsv⟩ := hv.smooth
      exact ((hsv.contDiffAt (ho.mem_nhds (hU hxS))).differentiableAt (by simp))
    have hleft := ((hd w hw).hasFDerivAt.hasFDerivWithinAt (s := S)).congr'
      (fun y hy => (heq y hy).symm) hxS
    have hright := (hd w' hw').hasFDerivAt.hasFDerivWithinAt (s := S)
    exact (hleft.fderivWithin (hS x hxS)).symm.trans (hright.fderivWithin (hS x hxS))
  unfold slowMean
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  have hx : inner ℝ (direction k) (s • ω) = 0 := by
    rw [real_inner_smul_right, hω, mul_zero]
  have hflux : conormal (fun _ => H) (direction k) w (s • ω) =
      conormal (fun _ => H) (direction k) w' (s • ω) := by
    simp only [conormal, flux, derivCoord, hderiv _ hx]
  simpa only using congrArg (inner ℝ (slowValue (direction k) ω ψ (s • ω))) hflux

/-- A nonzero scalar Dirichlet energy forces a kink in the continuous datum. -/
public theorem dirichlet_cone_nonzero
    (hcone : ConeData.Dirichlet.Stmt) (hslow : RegSlowSolution.Stmt)
    (hlayer : RegRationalLayer.Stmt) {D : ℕ} (hD : 1 ≤ D)
    {Ω : Domain (D + 1)} {ell : ℝ} {A : Coeff (D + 1) 1}
    {g : BoundaryInput (D + 1) (Fin 1)} {χ χstar : Corrector (D + 1) 1} {H : Tensor (D + 1) 1}
    {gbar v : Field (D + 1) 1} {k : PhaseMode (D + 1)} {x₀ ω : Point (D + 1)}
    (he : Elliptic ell A) (hs : SmoothCoefficients A) (hg : SmoothDatum g)
    (hc : HasCells A χ χstar H) (hd : DirichletData Ω A H χstar g gbar)
    (hv : ContinuousDatum Ω gbar v) (hk : PrimitiveVector k)
    (hx : x₀ ∈ boundary Ω) (hn : Ω.normal x₀ = direction k) (ha : adjoint A = A)
    (hω : ‖ω‖ = 1) (ho : inner ℝ (direction k) ω = 0)
    {φ ψ : Field (D + 1) 1} {N : ℝ}
    (hf : TorusSmooth (fun θ => g (x₀, θ)))
    (hf' : TorusSmooth (fun θ => -∑ l, direction k l • χstar l 0 θ))
    (hφ : LayerLimit A (direction k) (fun θ => g (x₀, θ)) φ)
    (hψ : LayerLimit A (direction k) (fun θ => -∑ l, direction k l • χstar l 0 θ) ψ)
    (hN : ValueEnergy H k φ ψ ω N) (hN₀ : N ≠ 0) :
    ¬ DifferentiableWithinAt ℝ v (boundary Ω) x₀ := by
  obtain ⟨p, q, E₀, E, hp, hq, hE, _, hiff⟩ :=
    hcone D 1 Ω ell A g χ χstar H gbar v k x₀ hD he hs hg hc hd hv hk hx hn
  have hR := (hlayer D 1 ell A k hD he hs hk).1
  obtain ⟨p₀, _, hp₀⟩ := hR _ hf
  obtain ⟨q₀, _, hq₀⟩ := hR _ hf'
  have hpφ : p = φ := (hp₀ _ hp).trans (hp₀ _ hφ).symm
  have hqψ : q 0 = ψ := (hq₀ _ (ha ▸ hq 0)).trans (hq₀ _ hψ).symm
  obtain ⟨ellH, _, heH, hdet⟩ := hc.2.2.2.2.2.2.2.2
  have hν : ‖direction k‖ = 1 := by
    obtain ⟨ρ, _, _, hρ⟩ := Ω.definingFunction
    rw [← hn]
    exact (hρ x₀ hx).2.1
  have hValue := (hE ω hω ho).1 0
  rw [hpφ, hqψ] at hValue
  have huniq (w w' : Field (D + 1) 1) (hw : SlowSolution H k ω w)
      (hw' : SlowSolution H k ω w') :=
    ((hslow (D + 1) 1 ellH H k ω heH hk hω ho).2.2 w w' hw hw').1
  have heq := valueEnergy_unique huniq ho hValue hN
  intro hv'
  have hzero := (hiff rfl ha).mp hv' ω hω ho
  rw [(hE ω hω ho).2] at hzero
  let B := normalBlock H (direction k)
  have hm : B⁻¹.mulVec (E₀ ω) = 0 := by
    funext β
    exact congrArg (fun e : Value 1 => e β) hzero
  have hm' := congrArg B.mulVec hm
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hdet _ hν), Matrix.one_mulVec,
    Matrix.mulVec_zero] at hm'
  apply hN₀
  rw [← heq]
  exact congrFun hm' 0

/-- The positive scalar symbol factors out of the Dirichlet Fourier series. -/
public theorem dirichlet_scalar_energy
    (hslow : RegSlowSolution.Stmt) {ell : ℝ} {H : Tensor d 1}
    (he : Elliptic ell (fun _ => H)) (hs : ∀ i j, H i j = H j i)
    {k : PhaseMode d} (hk : PrimitiveVector k) (hn : ‖direction k‖ = 1)
    {ω : Point d} (hω : ‖ω‖ = 1) (ho : inner ℝ (direction k) ω = 0)
    {φ ψ : Field d 1} (hφ : PlaneFunction (direction k) φ)
    (hψ : PlaneFunction (direction k) ψ) :
    ∃ R > 0, ValueEnergy H k φ ψ ω
      (R * ∑' c : ℤ, ‖phaseFreq (c • k)‖ *
        (inner ℂ (phaseSlice ψ (c • k)) (phaseSlice φ (c • k))).re) := by
  let n := direction k
  let R := √(scalarForm H n n * scalarForm H ω ω - scalarForm H n ω ^ 2)
  have hR : 0 < R := Real.sqrt_pos.2 (scalarSymbol_pos he hs n ω hn hω ho)
  refine ⟨R, hR, ?_⟩
  have hE := (hslow d 1 ell H k ω he hk hω ho).1 φ ψ hφ hψ
  convert hE using 1
  rw [← tsum_mul_left]
  apply tsum_congr
  intro c
  by_cases hc : c = 0
  · subst c
    simp only [zero_smul, Ball.phaseFreq_zero, norm_zero, zero_mul, mul_zero]
  · have hσ : symbol (tensorMap H) n (slowFreq c ω) =
        (R : ℂ) • ContinuousLinearMap.id ℂ (PhaseVec (Fin 1)) := by
      rcases lt_or_gt_of_ne hc with hc' | hc'
      · rw [show slowFreq c ω = ω by simp [slowFreq, Int.sign_eq_neg_one_of_neg hc']]
        exact symbol_tensorMap_scalar he hs n ω hn hω ho
      · rw [show slowFreq c ω = -ω by simp [slowFreq, Int.sign_eq_one_of_pos hc'],
          symbol_tensorMap_scalar_neg he hs n ω hn hω ho]
        exact symbol_tensorMap_scalar he hs n ω hn hω ho
    rw [hσ]
    simp only [smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
      Complex.re_ofReal_mul]
    ring

end BoundaryLayers.DenseKinks
