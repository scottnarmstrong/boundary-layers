/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeHead.PolarExpansion
public import BoundaryLayers.Proofs.Regularity.ConeHead.NormalChart
import BoundaryLayers.Proofs.Regularity.ConeHead.DataKernels
import BoundaryLayers.Proofs.Regularity.Points.Kernel

/-! Transfer the frozen phase pairing to the boundary expansion. -/

open Set
open scoped RealInnerProductSpace

noncomputable section

namespace BoundaryLayers.ConeHead

variable {D : ℕ} {ι : Type} [Fintype ι] {Ω : Domain (D + 1)}

public theorem assemble_data_expansion {C e K₀ B K}
    {g : BoundaryInput (D + 1) ι} {v : Point (D + 1) → Vec ι} {x₀ : Point (D + 1)}
    {k : PhaseMode (D + 1)} {U : Set (Point D)} {ψ : Point D → Point (D + 1)}
    {E : Point (D + 1) → Vec ι} {a : Vec ι}
    (hD : 1 ≤ D) (hk : PrimitiveVector k) (he : IsFrame e)
    (hK : KernelSeries (W := Vec (ι × ι)) C e K₀ B K)
    (hg : SmoothDatum g) (hv : ContinuousOn v (boundary Ω))
    (hrep : ∀ x ∈ boundary Ω, v x = kernelMean K g (Ω.normal x) x)
    (hψ : BoundaryChart Ω U ψ) (h0 : 0 ∈ U) (hx₀ : ψ 0 = x₀)
    (hn : ∀ y ∈ U, Ω.normal (ψ y) = capPoint (direction k) (e k) y)
    (h5 : RegKernelExpansion.Stmt)
    (hFrozen : ConeSlope {y | Diophantine (Ω.normal (ψ y))}
      (fun y => kernelMean K g (capPoint (direction k) (e k) y) (ψ 0)) a (E ∘ e k)) :
    ConeExpansion Ω v k x₀ E := by
  let ν := direction k
  let good := {y | Diophantine (Ω.normal (ψ y))}
  obtain ⟨Q, L, LF, R, RF, δ, hδ, hQ, hKexp⟩ :=
    kernel_expansion_in_chart hD hk he hK (PointExpansion.kernelSeries_continuous he hK)
      hg hψ.isOpen h0 hψ.smooth h5
  obtain ⟨M, hM, ε, hε, C', hC'⟩ := hFrozen
  obtain ⟨s, hs, hsU⟩ := Metric.isOpen_iff.mp hψ.isOpen 0 h0
  let t := min s (min δ ε)
  have ht : 0 < t := lt_min hs (lt_min hδ hε)
  have htU : Metric.ball 0 t ⊆ U := (Metric.ball_subset_ball (min_le_left ..)).trans hsU
  have hdense : Metric.ball 0 t ⊆ closure good := htU.trans (diophantine_dense_in_chart hD hψ)
  let base := kernelMean K g ν (ψ 0)
  have hcomp (θ : Point D) (r : ℝ) (hθ : ‖θ‖ = 1) (hr : 0 < r) (hrt : r < t)
      (hrg : r • θ ∈ good) :
      ‖(base + r • (LF θ + Q θ)) - (a + r • (M θ + E (e k θ)))‖ ≤ (RF + C') * r ^ 2 := by
    have hr' := lt_min_iff.mp (lt_min_iff.mp hrt).2
    have h1 := (hKexp θ r hθ hr hr'.1).2
    have h2 := hC' θ r hθ hr hr'.2 hrg
    let u := kernelMean K g (capPoint ν (e k) (r • θ)) (ψ 0)
    calc
      _ = ‖(u - a - r • (M θ + E (e k θ))) - (u - base - r • (LF θ + Q θ))‖ := by
        congr 1
        abel
      _ ≤ _ := by
        rw [add_mul, add_comm (RF * r ^ 2) (C' * r ^ 2)]
        exact (norm_sub_le _ _).trans (add_le_add h2 h1)
  have hmatch := slopes_eq_on_sphere ht hdense (LF.continuous.continuousOn.add hQ) hM hcomp
  let T := L + M - LF
  let A₀ := T.comp (e k).toContinuousLinearMap.adjoint
  have heq (θ : Point D) (hθ : ‖θ‖ = 1) : L θ + Q θ = A₀ (e k θ) + E (e k θ) := by
    have hh := (hmatch θ hθ).2
    have hself : (e k).toContinuousLinearMap.adjoint (e k θ) = θ :=
      DFunLike.congr_fun (e k).adjoint_comp_self θ
    change L θ + Q θ = T ((e k).toContinuousLinearMap.adjoint (e k θ)) + E (e k θ)
    rw [hself, show Q θ = M θ + E (e k θ) - LF θ from eq_sub_of_add_eq (by rwa [add_comm])]
    simp [T]
    abel
  have hcompact : IsCompact (boundary Ω) := Metric.isCompact_of_isClosed_isBounded
    isClosed_frontier (Ω.bounded.closure.subset frontier_subset_closure)
  obtain ⟨Bv, hBv⟩ := hcompact.bddAbove_image hv.norm
  have hS : IsCompact {θ : Point D | ‖θ‖ = 1} := by
    simpa only [Metric.sphere, dist_zero_right] using isCompact_sphere (0 : Point D) 1
  have hE : ContinuousOn (E ∘ e k) {θ | ‖θ‖ = 1} := by
    refine (hM.sub M.continuous.continuousOn).congr ?_
    intro θ _
    simp
  obtain ⟨BE, hBE⟩ := hS.bddAbove_image hE.norm
  refine coneExpansion_of_chart (e := e k) (L := A₀) (C := R) (M := BE) (δ := t) hD
    (Series.norm_direction hk) (he k) hψ h0 hx₀ hn ht htU
    (fun x hx => hBv (mem_image_of_mem _ hx)) ?_ ?_
  · intro w hw hp
    let θ := (e k).toContinuousLinearMap.adjoint w
    have hθe : e k θ = w := by
      simpa only [hp, zero_smul, zero_add] using Series.cap_coordinates (Series.norm_direction hk) (he k) w
    have hθ : ‖θ‖ = 1 := by rw [← (e k).norm_map θ, hθe, hw]
    rw [← hθe]
    exact hBE (mem_image_of_mem _ hθ)
  · intro θ r hθ hr hrt
    have hrδ := (lt_min_iff.mp (lt_min_iff.mp hrt).2).1
    have hy : r • θ ∈ U := htU (by
      simpa [norm_smul, Real.norm_of_nonneg hr.le, hθ] using hrt)
    rw [hrep _ (hψ.mapsTo _ hy), hrep _ (hψ.mapsTo _ h0), hn _ hy, hn _ h0]
    rw [show capPoint (direction k) (e k) 0 = direction k by simp [capPoint]]
    rw [← heq θ hθ]
    exact (hKexp θ r hθ hr hrδ).1

end BoundaryLayers.ConeHead
