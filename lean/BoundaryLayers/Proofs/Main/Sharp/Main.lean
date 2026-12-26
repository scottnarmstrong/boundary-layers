/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Main.Lipschitz
public import BoundaryLayers.Statements.Kink.Cells
public import BoundaryLayers.Statements.Kink.DataBounds
public import BoundaryLayers.Statements.Kink.Geometry
import BoundaryLayers.Proofs.Found.UnitBallWitnessAndSupportingCaps.Main
import BoundaryLayers.Proofs.Data.FormulaBoundsAndExistence.Assembly

/-! Assembly of the sharpness example from the estimates for the two data. -/

open MeasureTheory Set
open scoped ContDiff
namespace BoundaryLayers

public theorem Lipschitz.Sharp.of_inputs (hc : KinkCoefficient.Stmt) (hp : KinkPrimitive.Stmt)
    (hcell : KinkCells.Stmt) (hsmooth : KinkInputSmooth.Stmt)
    (hball : KinkBallNormal.Stmt) (hD : KinkDirichletDataBounds.Stmt)
    (hN : KinkNeumannDataBounds.Stmt) (hnd : KinkSphereNoDerivative.Stmt) :
    Lipschitz.Sharp.Stmt := by
  intro d hd
  refine ⟨UnitBallDomain.proof d hd, ?_⟩
  intro Ω hΩ
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : j ≠ i := by
    intro he
    have := congrArg Fin.val he
    simp [i, j] at this
  let A := Kink.isotropic (fun y : Point d => Kink.scalar (y i))
  have hA : kinkCoefficient d hd = A := rfl
  obtain ⟨he, hs, _⟩ := hc.2.2.2 i
  have hgD (z : Point d × Point d) : kinkDirichlet d hd z =
      Kink.profile i Kink.sine z.2 := rfl
  have hgN (z : Point d × Point d) (a : NeumannIndex d 1) : kinkNeumann d hd z a =
      if a.1 = i ∧ a.2.1 = j then Kink.sine (z.2 i) else 0 := rfl
  obtain ⟨hsD, hsN⟩ := hsmooth i j (kinkDirichlet d hd) (kinkNeumann d hd) hgD hgN
  obtain ⟨f, h, hprim⟩ := hp
  obtain ⟨χ, H, hcells, hprofile⟩ := hcell i f h hprim
  obtain ⟨existsD, existsN⟩ := DataExists.proof d 1 hd (by decide) Ω (49/50) A χ χ H he hs hcells
  obtain ⟨gD, hgdataD⟩ := existsD (kinkDirichlet d hd) hsD
  obtain ⟨gN, hgdataN⟩ := existsN (kinkNeumann d hd) hsN
  have hn := (hball Ω hd hΩ).2
  have hb : ∀ᵐ x ∂surface Ω, x ∈ boundary Ω :=
    ae_restrict_mem isClosed_frontier.measurableSet
  have hgood : ∀ᵐ x ∂surface Ω, Diophantine (Ω.normal x) := hgdataN.2.1
  refine ⟨⟨49/50, (by simpa only [hA] using he)⟩, (by simpa only [hA] using hs), hsD, hsN, χ, χ, H, gD, gN, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hA] using hcells
  · simpa only [hA] using hgdataD
  · simpa only [hA] using hgdataN
  · have hbd : ∀ᵐ x ∂surface Ω, x ∈ boundary Ω ∧ ((3 / 4 : ℝ) ≤ x i →
        0 ≤ gD x 0 ∧ gD x 0 ≤ Kink.rho i x / 25 ∧
          (Kink.rho i x / 2 ≤ |x j| → Kink.rho i x / 1000 ≤ gD x 0)) := by
      filter_upwards [hb, hgood] with x hx hnx
      refine ⟨hx, ?_⟩
      intro hi
      have hn' := hn x hx
      have hb' := hD i f h χ H hprim hprofile Ω (kinkDirichlet d hd) gD hgD hgdataD x hx hnx
      rw [hn'] at hb'
      obtain ⟨hl, hu⟩ := hb' hi
      exact ⟨(div_nonneg (norm_nonneg _) (by norm_num) : 0 ≤ Kink.rho i x / 1000).trans hl, hu, fun _ => hl⟩
    intro v hv hvd
    have hav : (fun x => v x 0) =ᵐ[surface Ω] (fun x => gD x 0) :=
      hv.mono fun x hx => congrArg (fun z : Value 1 => z 0) hx
    apply hnd Ω hd hΩ i j hij (fun x => gD x 0) hbd (fun x => v x 0) hav
    exact (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 1 => ℝ) 0).differentiableAt
      |>.comp_differentiableWithinAt (x := basis i) hvd
  · have hbn : ∀ᵐ x ∂surface Ω, x ∈ boundary Ω ∧ ((3 / 4 : ℝ) ≤ x i →
        0 ≤ -gN x (i,j,0) ∧ -gN x (i,j,0) ≤ Kink.rho i x / 25 ∧
          (Kink.rho i x / 2 ≤ |x j| → Kink.rho i x / 1000 ≤ -gN x (i,j,0))) := by
      filter_upwards [hb, hgood] with x hx hnx
      refine ⟨hx, ?_⟩
      intro hi
      have hn' := hn x hx
      have hb' := hN i j hij f h χ H hprim hprofile Ω (kinkNeumann d hd) gN hgN hgdataN x hx hnx
      rw [hn'] at hb'
      exact hb' hi
    intro v hv hvd
    have hav : (fun x => -v x (i,j,0)) =ᵐ[surface Ω] (fun x => -gN x (i,j,0)) :=
      hv.mono fun x hx => congrArg (fun z : Vec (NeumannIndex d 1) => -z (i,j,0)) hx
    apply hnd Ω hd hΩ i j hij (fun x => -gN x (i,j,0)) hbn (fun x => -v x (i,j,0)) hav
    let proj := PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : NeumannIndex d 1 => ℝ) (i,j,0)
    exact (proj.differentiableAt.comp_differentiableWithinAt (x := basis i) hvd).neg
end BoundaryLayers
