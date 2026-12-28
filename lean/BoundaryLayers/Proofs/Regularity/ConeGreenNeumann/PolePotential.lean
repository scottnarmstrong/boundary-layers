/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.NeumannTrace.Depth
public import BoundaryLayers.Proofs.Regularity.ConeGreen.PolePotential
import all BoundaryLayers.Proofs.Regularity.NeumannTrace.Depth

/-! Recovering the nonzero Neumann pole modes by normal integration. -/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace BoundaryLayers.ConeGreenNeumann

open ConeGreen NeumannTrace RationalLimit

variable {d m : ℕ}

@[expose] public def finitePolePotential
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (R : ℕ) (n : Point d) (x : PhaseSeq d (PhaseGrad d m)) (j : PhaseMode d) (t : ℝ) :
    PhaseVec (Fin m) :=
  let q := fun s => phaseContractCLM n (phaseRotation n j s • finiteGradient L R n x s j)
  (∫ s in Ioi (0 : ℝ), q s) - ∫ s in 0..t, q s

public theorem pole_gradient_integral_error {A : Coeff d m}
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    {ell ε M : ℝ} (hε : 0 < ε) (hacc : PhaseAccretive ε M L)
    (hA : SmoothCoefficients A) (he : Elliptic ell A) (hL : PhaseKernelRep A 1 0 L)
    {k : PhaseMode d} (hk : k ≠ 0)
    {g : Fin d → Fin d → Field d m} (hg : ∀ i j, TorusSmooth (g i j))
    {v : LiftFunction d m} (hv : NeumannLift A (direction k) (liftTangentDatum (direction k) g) v)
    (x : PhaseSeq d (PhaseGrad d m)) (hx : ∀ j, x j = tangentArray (direction k) g j)
    (j : PhaseMode d) :
    Tendsto (fun R => ∫ t in Ioi (0 : ℝ),
      ‖finiteGradient L R (direction k) x t j - phaseE (direction k) v t j‖) atTop (𝓝 0) := by
  obtain ⟨hf, hfin, hlim⟩ := gradient_mode_compare L hε hacc hA hL (direction_norm hk) hg hv x hx j
  obtain ⟨C, κ, hC, hκ, hdec⟩ := finite_gradient_depth L hε hacc hA he hL hk hg x hx
  exact tendsto_integral_norm_depth hf hfin hC hκ (fun R => hdec R j) hlim

public theorem finitePolePotential_limit {A : Coeff d m}
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    {ell ε M : ℝ} (hε : 0 < ε) (hacc : PhaseAccretive ε M L)
    (hA : SmoothCoefficients A) (he : Elliptic ell A) (hL : PhaseKernelRep A 1 0 L)
    {k : PhaseMode d} (hk : k ≠ 0)
    {g : Fin d → Fin d → Field d m} (hg : ∀ i j, TorusSmooth (g i j))
    {v : LiftFunction d m} (hv : NeumannLift A (direction k) (liftTangentDatum (direction k) g) v)
    (x : PhaseSeq d (PhaseGrad d m)) (hx : ∀ j, x j = tangentArray (direction k) g j)
    {j : PhaseMode d} (hj : j ≠ 0) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ R t, 0 ≤ t →
      ‖finitePolePotential L R (direction k) x j t - phaseSlice (fun θ => v (θ, t)) j‖ ≤ e R := by
  let n := direction k
  let P := (phaseContractCLM (m := m) n).restrictScalars ℝ
  let E := fun t => phaseE n v t j
  let G := fun R t => finiteGradient L R n x t j
  let u := fun t => P (phaseRotation n j t • E t)
  let w := fun R t => P (phaseRotation n j t • G R t)
  obtain ⟨hE, hG, _⟩ := gradient_integral_limit L hε hacc hA he hL hk hg hv x hx j
  have hu : IntegrableOn u (Ioi 0) := P.integrable_comp hE
  have hw (R : ℕ) : IntegrableOn (w R) (Ioi 0) := P.integrable_comp (hG R)
  let f := fun θ => v (θ, (0 : ℝ))
  have hDir : DirichletLift A n f v := ⟨hv.1, hv.2.1, fun _ => rfl⟩
  have hmode := exact_mode_integral hDir (direction_norm hk) j hE
  have hcenter : phaseSlice f j = ∫ s in Ioi (0 : ℝ), u s := by
    have heq := trace_limit_zero hv hj hmode.2
    change phaseSlice f j + (∫ s in Ioi (0 : ℝ), -u s) = 0 at heq
    rw [integral_neg, ← sub_eq_add_neg] at heq
    exact sub_eq_zero.mp heq
  have hrepr (t : ℝ) (ht : 0 ≤ t) :
      phaseSlice (fun θ => v (θ,t)) j =
        (∫ s in Ioi (0 : ℝ), u s) - ∫ s in 0..t, u s := by
    have h := hmode.1 t ht
    change phaseSlice (fun θ => v (θ,t)) j = phaseSlice f j + ∫ s in 0..t, -u s at h
    rw [h, hcenter, intervalIntegral.integral_neg, sub_eq_add_neg]
  have hplain {z : ℝ → PhaseGrad d m}
      (hi : IntegrableOn (fun t => phaseRotation n j t • z t) (Ioi 0)) :
      IntegrableOn (fun t => ‖z t‖) (Ioi 0) := by
    have hnorm : (fun t => ‖phaseRotation n j t • z t‖) = (fun t => ‖z t‖) := by
      funext t
      rw [norm_smul, norm_phaseRotation, one_mul]
    have h := hi.norm
    rw [hnorm] at h
    exact h
  have herr := pole_gradient_integral_error L hε hacc hA he hL hk hg hv x hx j
  refine ⟨fun R => (2 * ‖P‖) * ∫ s in Ioi (0 : ℝ), ‖G R s - E s‖, ?_, ?_⟩
  · simpa only [mul_zero] using herr.const_mul (2 * ‖P‖)
  intro R t ht
  have hi : IntegrableOn (fun s => ‖G R s - E s‖) (Ioi 0) := by
    apply hplain
    have hd := (hG R).sub hE
    change IntegrableOn (fun s => phaseRotation n j s • G R s - phaseRotation n j s • E s) (Ioi 0) at hd
    simpa only [smul_sub] using hd
  have hb : ∫ s in Ioi (0 : ℝ), ‖w R s - u s‖ ≤ ‖P‖ * ∫ s in Ioi (0 : ℝ), ‖G R s - E s‖ := by
    rw [← integral_const_mul]
    apply integral_mono ((hw R).sub hu).norm (hi.const_mul _)
    intro s
    change ‖P (phaseRotation n j s • G R s) - P (phaseRotation n j s • E s)‖ ≤ _
    rw [← map_sub, ← smul_sub]
    exact (P.le_opNorm _).trans_eq (by rw [norm_smul, norm_phaseRotation, one_mul])
  have htail : ‖(∫ s in Ioi (0 : ℝ), w R s) - (∫ s in Ioi (0 : ℝ), u s)‖ ≤
      ∫ s in Ioi (0 : ℝ), ‖w R s - u s‖ := by
    rw [← integral_sub (hw R) hu]
    exact norm_integral_le_integral_norm _
  have hdiff : finitePolePotential L R n x j t - phaseSlice (fun θ => v (θ,t)) j =
      ((∫ s in Ioi (0 : ℝ), w R s) - (∫ s in Ioi (0 : ℝ), u s)) -
        ((∫ s in 0..t, w R s) - ∫ s in 0..t, u s) := by
    rw [hrepr t ht, finitePolePotential]
    change ((∫ s in Ioi (0 : ℝ), w R s) - (∫ s in 0..t, w R s)) -
      ((∫ s in Ioi (0 : ℝ), u s) - (∫ s in 0..t, u s)) = _
    abel
  rw [hdiff]
  exact ((norm_sub_le _ _).trans
    (add_le_add (htail.trans hb) ((primitive_error_le (hw R) hu ht).trans hb))).trans_eq (by ring)

end BoundaryLayers.ConeGreenNeumann
