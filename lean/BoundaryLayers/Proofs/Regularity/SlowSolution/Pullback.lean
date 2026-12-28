/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SlowSolution.Coordinates
import BoundaryLayers.Proofs.Regularity.Ball.Modes

/-! The physical derivatives of the periodic phase pullback. -/

open Set ContinuousLinearMap
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers.SlowSolutionProof

variable {d : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

public theorem slowPull_smooth {n e : Point d} (hn : ‖n‖ = 1) (hne : inner ℝ n e = 0)
    {f : Point d → U} (hf : SmoothNear {x | inner ℝ n x ≤ 0} f) :
    SmoothNear (cylinder d) (f ∘ phasePoint n e) := by
  obtain ⟨D, ho, hs, hF⟩ := hf
  let P := phasePoint n e
  refine ⟨P ⁻¹' D, ho.preimage P.continuous, ?_, hF.comp P.contDiff.contDiffOn (fun _ hx => hx)⟩
  intro z hz
  apply hs
  change inner ℝ n (slowPoint n e (-inner ℝ n z.1, z.2)) ≤ 0
  rw [normal_slowPoint hn hne]
  exact neg_nonpos.mpr hz

public theorem slowPull_flux_periodic {m : ℕ} {H : Tensor d m} {k : PhaseMode d}
    {e : Point d} {w : Field d m} (hw : SlowSolution H k e w) (hk : k ≠ 0)
    (hne : inner ℝ (direction k) e = 0) {t : ℝ} (ht : 0 < t) (i : Fin d) :
    Periodic (fun y => flux (fun _ => H) w i (phasePoint (direction k) e (y, t))) := by
  intro θ z
  let n := direction k
  let P := phasePoint n e
  let x := P (θ, t)
  let b : ℤ := -(∑ i, k i * z i)
  let δ := ‖lattice k‖⁻¹ • e
  have hpw (j : ℤ) (x : Point d) (hx : inner ℝ n x ≤ 0) : w (x + j • δ) = w x := by
    have hper : Function.Periodic (fun s : ℝ => w (x + s • δ)) 1 := by
      intro s
      have hy : inner ℝ n (x + s • δ) ≤ 0 := by
        simpa [δ, inner_add_right, real_inner_smul_right, show inner ℝ n e = 0 from hne] using hx
      have h := hw.periodic (x + s • δ) hy
      simpa [add_smul, add_assoc, δ] using h
    have h := hper.zsmul j 0
    simpa [Int.cast_smul_eq_zsmul] using h
  have hshift : P (θ + lattice z, t) = x + b • δ := by
    simp only [P, x, phasePoint_apply, inner_add_right, show n = direction k from rfl,
      direction_lattice, b, δ, neg_add, add_smul]
    rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul]
    push_cast
    have reord : -(‖lattice k‖⁻¹ * ∑ j, (k j : ℝ) * (z j : ℝ)) =
        -(∑ j, (k j : ℝ) * (z j : ℝ)) * ‖lattice k‖⁻¹ := by ring
    rw [reord]
    abel
  have hN (y : Point d) : inner ℝ n (y + b • δ) = inner ℝ n y := by
    rw [inner_add_right, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right]
    simp [δ, real_inner_smul_right, show inner ℝ n e = 0 from hne]
  have hx : inner ℝ n x < 0 := by
    change inner ℝ n (slowPoint n e (-inner ℝ n θ, t)) < 0
    rw [normal_slowPoint (Ball.direction_unit hk) hne]
    exact neg_lt_zero.mpr ht
  have heq : (fun y => w (y + b • δ)) =ᶠ[nhds x] w := by
    filter_upwards [isOpen_lt (innerSL ℝ n).continuous continuous_const |>.mem_nhds hx] with y hy
    exact hpw b y hy.le
  obtain ⟨D, ho, hs, hF⟩ := hw.smooth
  have hf : DifferentiableAt ℝ w (x + b • δ) :=
    (hF.contDiffAt (ho.mem_nhds (hs (by change inner ℝ n (x + b • δ) ≤ 0; rw [hN]; exact hx.le)))).differentiableAt
        (by simp)
  have hd := hf.hasFDerivAt.comp x ((hasFDerivAt_id x).add_const (b • δ))
  have hh : fderiv ℝ w (x + b • δ) = fderiv ℝ w x := by
    change HasFDerivAt (fun y => w (y + b • δ))
      ((fderiv ℝ w (x + b • δ)).comp (ContinuousLinearMap.id ℝ _)) x at hd
    rw [← heq.fderiv_eq, hd.fderiv, comp_id]
  change flux (fun _ => H) w i (P (θ + lattice z, t)) = flux (fun _ => H) w i x
  rw [hshift]
  simp only [flux, derivCoord, hh]

end BoundaryLayers.SlowSolutionProof
