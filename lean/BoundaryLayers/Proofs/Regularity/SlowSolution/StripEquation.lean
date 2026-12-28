/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SlowSolution.ModalDerivatives
public import BoundaryLayers.Proofs.Regularity.SlowSolution.Pullback
import BoundaryLayers.Proofs.Regularity.SlowSolution.Restriction
import BoundaryLayers.Proofs.Regularity.Ball.Modes
import BoundaryLayers.Proofs.Lift.TailEnergy.TailAux

/-! The constant-coefficient equation on the phase-depth cylinder. -/

open Set Filter ContinuousLinearMap
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers.SlowSolutionProof

variable {d m : ℕ}

private theorem stripDeriv_pull {ι : Type} [Fintype ι] {n e : Point d} (hn : ‖n‖ = 1)
    {f : Point d → Vec ι} {z : Point d × ℝ}
    (hf : DifferentiableAt ℝ f (phasePoint n e z)) (i : Fin d)
    (h : fderiv ℝ f (phasePoint n e z) (basis i) =
      inner ℝ e (basis i) • fderiv ℝ f (phasePoint n e z) e +
      inner ℝ n (basis i) • fderiv ℝ f (phasePoint n e z) n) :
    stripDeriv n e i (f ∘ phasePoint n e) z = fderiv ℝ f (phasePoint n e z) (basis i) := by
  unfold stripDeriv
  have hP : phasePoint n e ((-e i) • n, -n i) = e i • e + n i • n := by
    simp [phasePoint_apply, real_inner_smul_right, hn]
  rw [(hf.hasFDerivAt.comp z (phasePoint n e).hasFDerivAt).fderiv, comp_apply, h, hP,
    map_add, map_smul, map_smul]
  simp [basis, EuclideanSpace.inner_single_right]

@[expose] public def physicalFlux (H : Tensor d m) (w : Field d m) (x : Point d) :
    Vec (Fin d × Fin m) := vec fun a => flux (fun _ => H) w a.1 x a.2

public theorem pullback_equation {H : Tensor d m} {k : PhaseMode d} {e : Point d}
    {w : Field d m} (hw : SlowSolution H k e w) (hk : k ≠ 0)
    (he : ‖e‖ = 1) (hne : inner ℝ (direction k) e = 0) :
    let n := direction k
    let P := phasePoint n e
    let v := w ∘ P
    let Q := physicalFlux H w ∘ P
    SmoothNear (cylinder d) v ∧ (∀ t ≥ 0, Periodic (fun θ => v (θ, t))) ∧
    SmoothNear (cylinder d) Q ∧ (∀ t ≥ 0, Periodic (fun θ => Q (θ, t))) ∧
    (∀ θ t, 0 < t → Q (θ, t) = vec fun a =>
      ∑ i, ∑ β, H a.1 i a.2 β * stripDeriv n e i v (θ, t) β) ∧
    ∀ θ t, 0 < t → ∀ α : Fin m, ∑ i, stripDeriv n e i Q (θ, t) (i, α) = 0 := by
  intro n P v Q
  have hn := Ball.direction_unit hk
  have hc (z : Point d × ℝ) (ht : 0 < z.2) : inner ℝ n (P z) < 0 := by
    change inner ℝ n (slowPoint n e (-inner ℝ n z.1, z.2)) < 0
    rw [normal_slowPoint hn hne]
    exact neg_lt_zero.mpr ht
  have hpV : ∀ t ≥ 0, Periodic (fun θ => v (θ, t)) := fun _ => slowSolution_phase_periodic hw hk hne
  have hVs : SmoothNear (cylinder d) v := slowPull_smooth hn hne hw.smooth
  obtain ⟨U, hU, hUsub, hW⟩ := hw.smooth
  have hD (x : Point d) (hx : inner ℝ n x < 0) : DifferentiableAt ℝ w x :=
    (hW.contDiffAt (hU.mem_nhds (hUsub hx.le))).differentiableAt (by simp)
  have hFl (i : Fin d) : ContDiffOn ℝ ∞ (flux (fun _ => H) w i) U := by
    apply (contDiffOn_piLp 2).mpr
    intro α
    change ContDiffOn ℝ ∞ (fun x => ∑ j, ∑ β, H i j α β * fderiv ℝ w x (basis j) β) U
    refine ContDiffOn.sum fun j _ => ContDiffOn.sum fun β _ => contDiffOn_const.mul ?_
    have hd : ContDiffOn ℝ ∞ (fun x => fderiv ℝ w x (basis j)) U :=
      (hW.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
    exact (EuclideanSpace.proj β).contDiff.comp_contDiffOn hd
  have hQ0 : SmoothNear {x | inner ℝ n x ≤ 0} (physicalFlux H w) := by
    refine ⟨U, hU, hUsub, (contDiffOn_piLp 2).mpr fun a => ?_⟩
    exact (EuclideanSpace.proj a.2).contDiff.comp_contDiffOn (hFl a.1)
  have hQs : SmoothNear (cylinder d) Q := slowPull_smooth hn hne hQ0
  have hpQ (t : ℝ) (ht : 0 < t) : Periodic (fun θ => Q (θ, t)) := by
    intro θ z
    ext ⟨i, α⟩
    exact congrArg (fun a : Value m => a α) (slowPull_flux_periodic hw hk hne ht i θ z)
  have hpQ' : ∀ t ≥ 0, Periodic (fun θ => Q (θ, t)) := by
    intro t ht θ z
    rcases ht.eq_or_lt with rfl | ht
    · have heq (s : ℝ) (hs : 0 < s) : Q (θ + lattice z, s) - Q (θ, s) = 0 :=
        sub_eq_zero.mpr (hpQ s hs θ z)
      have hca : ContinuousAt (fun s : ℝ => Q (θ + lattice z, s) - Q (θ, s)) 0 :=
        ((TailAux.nearAt hQs (z := (θ + lattice z, 0)) le_rfl).continuousAt.comp
          (continuous_const.prodMk continuous_id).continuousAt).sub
          ((TailAux.nearAt hQs (z := (θ, 0)) le_rfl).continuousAt.comp
            (continuous_const.prodMk continuous_id).continuousAt)
      have hzero := (isClosed_singleton : IsClosed ({0} : Set (Vec (Fin d × Fin m)))).mem_of_tendsto
        (hca.continuousWithinAt (s := Ioi 0)) (by
          filter_upwards [self_mem_nhdsWithin] with s hs
          exact heq s hs)
      exact sub_eq_zero.mp hzero
    · exact hpQ t ht θ z
  refine ⟨hVs, hpV, hQs, hpQ', ?_, ?_⟩
  · intro θ t ht
    have hp := hc (θ, t) ht
    have hd (i : Fin d) : stripDeriv n e i v (θ, t) = fderiv ℝ w (P (θ, t)) (basis i) := stripDeriv_pull hn (hD _ hp) i
      (slowSolution_projection_derivative hw hk he hne hp (basis i))
    ext ⟨i, α⟩
    change (∑ j, ∑ β, H i j α β * fderiv ℝ w (P (θ, t)) (basis j) β) = _
    simp only [vec, PiLp.toLp_apply, hd]
  · intro θ t ht α
    have hp := hc (θ, t) ht
    have hD' (i : Fin d) (x : Point d) (hx : inner ℝ n x < 0) :
        DifferentiableAt ℝ (flux (fun _ => H) w i) x :=
      ((hFl i).contDiffAt (hU.mem_nhds (hUsub hx.le))).differentiableAt (by simp)
    have hinv (i : Fin d) (x z : Point d) (hx : inner ℝ n x < 0)
        (hz : inner ℝ n z = 0) (hz' : inner ℝ e z = 0) :
        flux (fun _ => H) w i (x + z) = flux (fun _ => H) w i x := by
      have hd := derivative_invariant hx hz hz'
        (hD _ (by rwa [inner_add_right, hz, add_zero]))
        (fun y z hy h1 h2 => hw.invariant y z hy.le h1 h2)
      simp only [flux, derivCoord, hd]
    have hrow (i : Fin d) : (fun z => vec fun α => Q z (i, α)) =
        flux (fun _ => H) w i ∘ P := by
      funext z
      ext α
      rfl
    have hd (i : Fin d) :
        stripDeriv n e i (fun z => vec fun α => Q z (i, α)) (θ, t) =
          derivCoord i (flux (fun _ => H) w i) (P (θ, t)) := by
      rw [hrow]
      exact stripDeriv_pull hn (hD' i _ hp) i
        (projection_derivative_of_invariant hn he hne (hD' i) (hinv i) hp (basis i))
    have hdf : DifferentiableAt ℝ Q (θ, t) :=
      (TailAux.nearAt hQs ht.le).differentiableAt (by simp)
    have hcomp (i : Fin d) :
        stripDeriv n e i Q (θ, t) (i, α) =
          stripDeriv n e i (fun z => vec fun β => Q z (i, β)) (θ, t) α := by
      let L := EuclideanSpace.proj (i, α) (𝕜 := ℝ)
      let g := fun z => vec fun β : Fin m => Q z (i, β)
      have hgd : DifferentiableAt ℝ g (θ, t) :=
        (differentiableAt_piLp 2).2 fun β =>
          (EuclideanSpace.proj (i, β) (𝕜 := ℝ)).differentiableAt.comp _ hdf
      let M := EuclideanSpace.proj α (𝕜 := ℝ)
      have hd₁ := (L.hasFDerivAt.comp (θ, t) hdf.hasFDerivAt).fderiv
      have hd₂ := (M.hasFDerivAt.comp (θ, t) hgd.hasFDerivAt).fderiv
      have hh : M ∘ g = L ∘ Q := rfl
      rw [hh, hd₁] at hd₂
      exact congrArg (fun D : Point d × ℝ →L[ℝ] ℝ => D ((-e i) • n, -n i)) hd₂
    simp only [hcomp, hd]
    have hh := congrArg (fun a : Value m => a α) (neg_eq_zero.mp (hw.equation _ hp))
    simpa only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.zero_apply] using hh

end BoundaryLayers.SlowSolutionProof
