/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.DenseKinks.NeumannEnergy
public import BoundaryLayers.Proofs.Regularity.DenseKinks.NeumannCurrent
public import BoundaryLayers.Proofs.Regularity.DenseKinks.NeumannVariation
public import BoundaryLayers.Statements.Main.Cones
import BoundaryLayers.Proofs.Regularity.Ball.Modes
import BoundaryLayers.Proofs.Regularity.RationalLimit.Geometry

/-! Identification of the Neumann cone and the kink criterion. -/

open scoped BigOperators

noncomputable section

namespace BoundaryLayers.DenseKinks

variable {d : ℕ}

/-- At least one scalar Neumann prefactor is nonzero. -/
public theorem neumannPrefactor_exists_nonzero {H : Tensor d 1} {n : Point d}
    (hB : IsUnit (normalBlock H n).det) : ∃ j, neumannPrefactor H n j 0 0 ≠ 0 := by
  let B := normalBlock H n
  have hsum : ∑ j, n j • (∑ i, n i • H j i) = B := by
    ext α β
    simp only [B, normalBlock, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, mul_assoc]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hsum' : ∑ j, n j • neumannPrefactor H n j = 1 := by
    simp only [neumannPrefactor]
    simp_rw [← Matrix.smul_mul]
    rw [← Finset.sum_mul, hsum, Matrix.mul_nonsing_inv _ hB]
  by_contra! h
  have hz (j : Fin d) : neumannPrefactor H n j = 0 := by
    ext α β
    have ha : α = 0 := Subsingleton.elim _ _
    have hb : β = 0 := Subsingleton.elim _ _
    subst α
    subst β
    exact h j
  have he := congrArg (fun M : Block 1 => M 0 0) hsum'
  simp [hz] at he

/-- The cone test energy is determined by its prescribed flux at the two normals. -/
public theorem neumann_energy_from_current
    (hslow : RegSlowSolution.Stmt) {D : ℕ}
    {A : Coeff (D + 1) 1} {H : Tensor (D + 1) 1}
    {ell ellH : ℝ} {k : PhaseMode (D + 1)} {ω : Point (D + 1)}
    (he : Elliptic ell A) (hs : SmoothCoefficients A)
    (heH : Elliptic ellH (fun _ => H)) (hHs : ∀ i j, H i j = H j i)
    (hk : PrimitiveVector k) (hω : ‖ω‖ = 1) (ho : inner ℝ (direction k) ω = 0)
    {b b' : Fin (D + 1) → Fin (D + 1) → Field (D + 1) 1}
    (hb : ∀ i j, TorusSmooth (b i j)) (hb' : ∀ i j, TorusSmooth (b' i j))
    (hνflux : liftTangentDatum (direction k) b = liftTangentDatum (direction k) b')
    (hωflux : liftTangentDatum ω b = liftTangentDatum ω b')
    {J J' B : Point (D + 1) → Vec (Fin (D + 1) × Fin 1)}
    (hJ : PlaneFunction (direction k) J) (hB : LayerCurrent A (direction k) b B)
    (hJ' : LayerCurrent A (direction k) b' J')
    {N : ℝ} (hN : FluxEnergy H k J B ω N) :
    N = (√(scalarForm H (direction k) (direction k) * scalarForm H ω ω -
      scalarForm H (direction k) ω ^ 2))⁻¹ *
      weightedPair k (fun j => phaseContract ω (phaseSlice J' j))
        (fun j => phaseContract ω (phaseSlice J j)) := by
  have hν := RationalLimit.direction_norm hk.1
  have hcompare (c : ℤ) (hc : c ≠ 0) :
      phaseContract ω (phaseSlice B (c • k)) =
        phaseContract ω (phaseSlice J' (c • k)) :=
    layer_current_from_flux hs he hk.1 hc ω hb hb' hνflux hωflux hB hJ'
  have hnum : weightedPair k (fun j => phaseContract ω (phaseSlice B j))
      (fun j => phaseContract ω (phaseSlice J j)) =
      weightedPair k (fun j => phaseContract ω (phaseSlice J' j))
        (fun j => phaseContract ω (phaseSlice J j)) := by
    unfold weightedPair
    apply tsum_congr
    intro c
    by_cases hc : c = 0
    · subst c
      simp only [zero_smul, Ball.phaseFreq_zero, norm_zero, zero_mul]
    · simp only [hcompare c hc]
  have henergy := neumann_scalar_energy hslow heH hHs hk hν hω ho hJ hB.1
  have heq := fluxEnergy_unique hslow heH hk hω ho hB.1 hN henergy
  rwa [hnum] at heq

/-- Nonvanishing of one test-current pairing forces a kink in the Neumann array. -/
public theorem neumann_cone_nonzero
    (hcone : ConeData.Neumann.Stmt) (hslow : RegSlowSolution.Stmt)
    (hlayer : RegRationalLayer.Stmt) {D : ℕ} (hD : 1 ≤ D)
    {Ω : Domain (D + 1)} {ell : ℝ} {a : Point (D + 1) → ℝ} {u : Point (D + 1)} {η : ℝ}
    {χ χstar : Corrector (D + 1) 1} {H : Tensor (D + 1) 1}
    {gbar v : Point (D + 1) → Vec (NeumannIndex (D + 1) 1)}
    {k : PhaseMode (D + 1)} {x₀ ω : Point (D + 1)}
    (he : Elliptic ell (denseCoefficient a η)) (hs : SmoothCoefficients (denseCoefficient a η))
    (ha : TorusSmooth a) (hc : HasCells (denseCoefficient a η) χ χstar H)
    (hd : NeumannData Ω (denseCoefficient a η) H χstar (denseNeumann a u) gbar)
    (hv : ContinuousDatum Ω gbar v) (hk : PrimitiveVector k)
    (hx : x₀ ∈ boundary Ω) (hn : Ω.normal x₀ = direction k)
    (hω : ‖ω‖ = 1) (ho : inner ℝ (direction k) ω = 0)
    (hHs : ∀ i j, H i j = H j i) (l : Fin (D + 1))
    {b : Fin (D + 1) → Fin (D + 1) → Field (D + 1) 1}
    (hb : ∀ i j, TorusSmooth (b i j))
    (hbflux : ∀ n θ, ‖n‖ = 1 → liftTangentDatum n b θ =
      neumannLiftDatum (denseCoefficient a η) H χstar n l 0 θ)
    {J J' : Point (D + 1) → Vec (Fin (D + 1) × Fin 1)}
    (hJ : LayerCurrent (denseCoefficient a η) (direction k) (neumannProfile a u) J)
    (hJ' : LayerCurrent (denseCoefficient a η) (direction k) b J')
    (hpair : weightedPair k (fun j => phaseContract ω (phaseSlice J' j))
      (fun j => phaseContract ω (phaseSlice J j)) ≠ 0) :
    ¬ DifferentiableWithinAt ℝ v (boundary Ω) x₀ := by
  let A := denseCoefficient a η
  let ν := direction k
  have haA := coefficient_adjoint a η
  have hν := RationalLimit.direction_norm hk.1
  obtain ⟨b', J₀, J₁, E₀, E, hb', hflux, hJ₀, hJ₁, hE, _, hiff⟩ :=
    hcone D 1 Ω ell A (denseNeumann a u) χ χstar H gbar v k x₀
      hD he hs (neumann_input_smooth ha u) hc hd hv hk hx hn
  change LayerCurrent A ν (neumannProfile a u) J₀ at hJ₀
  obtain ⟨J₂, _, hu⟩ := (hlayer D 1 ell A k hD he hs hk).2 _
    (neumannProfile_smooth ha u)
  have hJJ : J₀ = J := (hu _ hJ₀).trans (hu _ hJ).symm
  have hJalt : LayerCurrent A ν (b' l 0) (J₁ l 0) := by
    have h := hJ₁ l 0
    change LayerCurrent (adjoint (denseCoefficient a η)) ν (b' l 0) (J₁ l 0) at h
    rwa [haA] at h
  have hcompare (n : Point (D + 1)) (hn : ‖n‖ = 1) :
      liftTangentDatum n (b' l 0) = liftTangentDatum n b := by
    funext θ
    exact (hflux l 0 n θ hn).trans (hbflux n θ hn).symm
  obtain ⟨ellH, _, heH, hdet⟩ := hc.2.2.2.2.2.2.2.2
  let R : ℝ := √(scalarForm H ν ν * scalarForm H ω ω - scalarForm H ν ω ^ 2)
  have hR : 0 < R := Real.sqrt_pos.2 (scalarSymbol_pos heH hHs ν ω hν hω ho)
  have heq := neumann_energy_from_current hslow he hs heH hHs hk hω ho (hb' l 0) hb
    (hcompare ν hν) (hcompare ω hω) hJ₀.1 hJalt hJ' ((hE ω hω ho).1 l 0)
  rw [hJJ] at heq
  have hE₀ : E₀ ω l 0 ≠ 0 := heq ▸ mul_ne_zero (inv_ne_zero hR.ne') hpair
  obtain ⟨i, hi⟩ := neumannPrefactor_exists_nonzero (hdet ν hν)
  intro hdiff
  have hz := (hiff rfl haA).mp hdiff ω hω ho
  have hentry := congrArg (fun f : Vec (NeumannIndex (D + 1) 1) => f (i, l, 0)) hz
  rw [(hE ω hω ho).2] at hentry
  change -((neumannPrefactor H ν i).mulVec (E₀ ω l) 0) = 0 at hentry
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, neg_eq_zero] at hentry
  exact (mul_ne_zero hi hE₀) hentry

end BoundaryLayers.DenseKinks
