/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Cones
import BoundaryLayers.Proofs.Regularity.Ball.Modes

/-! Tangential position and inward depth. -/

open ContinuousLinearMap

noncomputable section

namespace BoundaryLayers.SlowSolutionProof

variable {d m : ℕ}

@[expose] public def slowCoordinates (n e : Point d) : Point d →L[ℝ] ℝ × ℝ :=
  (innerSL ℝ e).prod (-innerSL ℝ n)

@[expose] public def slowPoint (n e : Point d) : (ℝ × ℝ) →L[ℝ] Point d :=
  (smulRight (fst ℝ ℝ ℝ) e) - (smulRight (snd ℝ ℝ ℝ) n)

public theorem slowPoint_apply (n e : Point d) (s t : ℝ) :
    slowPoint n e (s, t) = s • e - t • n := rfl

public theorem slowCoordinates_apply (n e : Point d) (x : Point d) :
    slowCoordinates n e x = (inner ℝ e x, -inner ℝ n x) := rfl

public theorem normal_slowPoint {n e : Point d} (hn : ‖n‖ = 1) (hne : inner ℝ n e = 0)
    (z : ℝ × ℝ) : inner ℝ n (slowPoint n e z) = -z.2 := by
  rcases z with ⟨s, t⟩
  simp [slowPoint_apply, inner_sub_right, real_inner_smul_right, hne, hn]

public theorem tangent_slowPoint {n e : Point d} (he : ‖e‖ = 1) (hne : inner ℝ n e = 0)
    (z : ℝ × ℝ) : inner ℝ e (slowPoint n e z) = z.1 := by
  rcases z with ⟨s, t⟩
  have hen : inner ℝ e n = 0 := by rwa [real_inner_comm]
  simp [slowPoint_apply, inner_sub_right, real_inner_smul_right, hen, he]

public theorem slowSolution_eq_slice {H : Tensor d m} {k : PhaseMode d} {e : Point d}
    {w : Field d m} (hw : SlowSolution H k e w) (hk : k ≠ 0) (he : ‖e‖ = 1)
    (hne : inner ℝ (direction k) e = 0) {x : Point d} (hx : inner ℝ (direction k) x ≤ 0) :
    w x = w (slowPoint (direction k) e (slowCoordinates (direction k) e x)) := by
  let n := direction k
  let z := slowCoordinates n e x
  let y := slowPoint n e z
  have hyN : inner ℝ n y = inner ℝ n x := by
    rw [normal_slowPoint (Ball.direction_unit hk) hne]
    change -(-inner ℝ n x) = inner ℝ n x
    exact neg_neg _
  have hyE : inner ℝ e y = inner ℝ e x := tangent_slowPoint he hne z
  have h := hw.invariant y (x - y) (by rwa [hyN])
    (by rw [inner_sub_right, hyN, sub_self])
    (by rw [inner_sub_right, hyE, sub_self])
  rw [show y + (x - y) = x by abel] at h
  exact h

public theorem slowSolution_slice_periodic {H : Tensor d m} {k : PhaseMode d} {e : Point d}
    {w : Field d m} (hw : SlowSolution H k e w) (hk : k ≠ 0)
    (hne : inner ℝ (direction k) e = 0) {t : ℝ} (ht : 0 ≤ t) :
    Function.Periodic (fun s => w (slowPoint (direction k) e (s, t))) ‖lattice k‖⁻¹ := by
  intro s
  have h := hw.periodic (slowPoint (direction k) e (s, t))
    (by rw [normal_slowPoint (Ball.direction_unit hk) hne]; exact neg_nonpos.mpr ht)
  have heq : slowPoint (direction k) e (s + ‖lattice k‖⁻¹, t) =
      slowPoint (direction k) e (s, t) + ‖lattice k‖⁻¹ • e := by
    simp only [slowPoint_apply, add_smul]
    abel
  rwa [← heq] at h

@[expose] public def phasePoint (n e : Point d) : Point d × ℝ →L[ℝ] Point d :=
  slowPoint n e ∘L (((-innerSL ℝ n).comp (fst ℝ (Point d) ℝ)).prod (snd ℝ (Point d) ℝ))

public theorem phasePoint_apply (n e : Point d) (θ : Point d) (t : ℝ) :
    phasePoint n e (θ, t) = (-inner ℝ n θ) • e - t • n := rfl

public theorem direction_lattice (k z : PhaseMode d) :
    inner ℝ (direction k) (lattice z) = ‖lattice k‖⁻¹ * ((∑ i, k i * z i : ℤ) : ℝ) := by
  rw [direction, real_inner_smul_left]
  congr 1
  simp [PiLp.inner_apply, RCLike.inner_apply, lattice, vec, mul_comm]

public theorem slowSolution_phase_periodic {H : Tensor d m} {k : PhaseMode d} {e : Point d}
    {w : Field d m} (hw : SlowSolution H k e w) (hk : k ≠ 0)
    (hne : inner ℝ (direction k) e = 0) {t : ℝ} (ht : 0 ≤ t) :
    Periodic (fun θ => w (phasePoint (direction k) e (θ, t))) := by
  intro θ z
  let b : ℤ := -(∑ i, k i * z i)
  have h := (slowSolution_slice_periodic hw hk hne ht).zsmul b (-inner ℝ (direction k) θ)
  change w (slowPoint (direction k) e ((-inner ℝ (direction k) θ) + b • ‖lattice k‖⁻¹, t)) =
    w (slowPoint (direction k) e ((-inner ℝ (direction k) θ), t)) at h
  have heq : -inner ℝ (direction k) (θ + lattice z) =
      (-inner ℝ (direction k) θ) + b • ‖lattice k‖⁻¹ := by
    rw [inner_add_right, direction_lattice]
    simp [b, zsmul_eq_mul, mul_comm, add_comm]
  simpa only [phasePoint_apply, slowPoint_apply, heq] using h

end BoundaryLayers.SlowSolutionProof
