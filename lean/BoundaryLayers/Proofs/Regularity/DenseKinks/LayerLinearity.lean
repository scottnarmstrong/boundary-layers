/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Analytic
import BoundaryLayers.Proofs.Phase.WeightedSpectraAndLattice.SpectrumParseval
import all BoundaryLayers.Proofs.Lift.PhysicalCalculus.LeafAndSlab

/-! Linearity of the Dirichlet tail used in the variation. -/

open MeasureTheory Set Filter
open scoped Topology ContDiff

noncomputable section

namespace BoundaryLayers.DenseKinks

variable {d m : ℕ}

private theorem dirichletLift_scale {A : Coeff d m} {n : Point d} {f : Field d m}
    {v : LiftFunction d m} (hA : SmoothCoefficients A) (h : DirichletLift A n f v) (r : ℝ) :
    DirichletLift A n (fun y => r • f y) (fun z => r • v z) := by
  rcases h with ⟨⟨⟨U, hU, hsub, hvs⟩, hvp, hvm⟩, hve, hvt⟩
  have hder (i : Fin d) :
      EqOn (liftDeriv n i (fun z => r • v z)) (fun z => r • liftDeriv n i v z) U := by
    intro z hz
    unfold liftDeriv
    rw [fderiv_fun_const_smul ((hvs.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)),
      smul_apply]
  refine ⟨⟨⟨U, hU, hsub, hvs.const_smul r⟩,
    fun t ht x j => congrArg (r • ·) (hvp t ht x j), ?_⟩, ?_,
    fun θ => congrArg (r • ·) (hvt θ)⟩
  · intro i j
    refine ((hvm i j).const_smul r).ae_eq ?_
    have hdepth : ∀ᵐ z ∂cylinderMeasure d, 0 < z.2 :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)).2
        (Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hdepth] with z hz
    have hzU : z ∈ U := hsub hz.le
    have hloc := (hder i).eventuallyEq_nhdsWithin.filter_mono
      (show 𝓝 z ≤ 𝓝[U] z from by rw [hU.nhdsWithin_eq hzU])
    have hloc' := hloc.iteratedFDeriv ℝ j |>.eq_of_nhds
    have hsm := (liftDeriv_smoothOn hU hvs n i).contDiffAt (hU.mem_nhds hzU)
    exact (hloc'.trans (iteratedFDeriv_const_smul_apply' (hsm.of_le (by simp)))).symm
  · intro θ t ht
    have hz : (θ, t) ∈ U := hsub ht.le
    have hf (i : Fin d) : EqOn (liftFlux A n (fun z => r • v z) i)
        (fun z => r • liftFlux A n v i z) U := by
      intro z hz
      apply PiLp.ext
      intro α
      simp only [liftFlux, vec, PiLp.toLp_apply, hder _ hz, PiLp.smul_apply,
        smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => by ring
    have hterm (i : Fin d) :
        liftDeriv n i (liftFlux A n (fun z => r • v z) i) (θ, t) =
          r • liftDeriv n i (liftFlux A n v i) (θ, t) := by
      have heq := (hf i).eventuallyEq_nhdsWithin.filter_mono
        (show 𝓝 (θ, t) ≤ 𝓝[U] (θ, t) from by rw [hU.nhdsWithin_eq hz])
      unfold liftDeriv
      rw [heq.fderiv_eq, fderiv_fun_const_smul
        ((liftFlux_smoothOn hA hU hvs n i).contDiffAt (hU.mem_nhds hz) |>.differentiableAt (by simp)),
        smul_apply]
    rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.smul_sum, hve θ t ht, smul_zero]

public theorem layerLimit_scale {A : Coeff d m} {n : Point d} {f φ : Field d m}
    (hA : SmoothCoefficients A) (h : LayerLimit A n f φ) (r : ℝ) :
    LayerLimit A n (fun y => r • f y) (fun y => r • φ y) := by
  rcases h with ⟨⟨hs, hp⟩, v, hv, hvlim⟩
  exact ⟨⟨⟨hs.1.const_smul r, fun x j => congrArg (r • ·) (hs.2 x j)⟩,
    fun x y hxy => congrArg (r • ·) (hp x y hxy)⟩, fun z => r • v z,
    dirichletLift_scale hA hv r, fun θ => (hvlim θ).const_smul r⟩

/-- Scaling the prescribed array scales its total current. -/
public theorem layerCurrent_scale {A : Coeff d m} {n : Point d}
    {g : Fin d → Fin d → Field d m} {J : Point d → Vec (Fin d × Fin m)}
    (hA : SmoothCoefficients A) (hg : ∀ i j, TorusSmooth (g i j)) (h : LayerCurrent A n g J)
    (r : ℝ) : LayerCurrent A n (fun i j y => r • g i j y) (fun y => r • J y) := by
  rcases h with ⟨⟨hJs, hJp⟩, v, hv, hvI, htest⟩
  obtain ⟨U, hU, hu, hs⟩ := hv.1.1
  let v' : LiftFunction d m := fun z => r • v z
  have hgrad (z : Point d × ℝ) (hz : 0 ≤ z.2) :
      fderiv ℝ v' z = r • fderiv ℝ v z := by
    rw [fderiv_fun_const_smul ((hs.contDiffAt (hU.mem_nhds (hu hz))).differentiableAt (by simp))]
  have hflux (i : Fin d) (z : Point d × ℝ) (hz : 0 ≤ z.2) :
      liftFlux A n v' i z = r • liftFlux A n v i z := by
    apply PiLp.ext
    intro α
    simp only [liftFlux, vec, PiLp.toLp_apply, liftDeriv, hgrad z hz,
      smul_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => by ring
  obtain ⟨hc, he, _⟩ := dirichletLift_scale hA
    (show DirichletLift A n (fun θ => v (θ, 0)) v from ⟨hv.1, hv.2.1, fun _ => rfl⟩) r
  have hfull (i : Fin d) :
      MemLp (fun z : Point d × ℝ => fderiv ℝ v' z (basis i, 0)) 2 (cylinderMeasure d) := by
    refine ((hv.2.2.2.1 i).const_smul r).ae_eq ?_
    have hdepth : ∀ᵐ z ∂cylinderMeasure d, 0 < z.2 :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)).2
        (Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hdepth] with z hz
    rw [hgrad z hz.le, smul_apply]
    rfl
  have ht (θ : Point d) : liftTangentDatum n (fun i j y => r • g i j y) θ =
      r • liftTangentDatum n g θ := by
    unfold liftTangentDatum
    simp only [fderiv_fun_const_smul ((hg _ _).1.differentiable (by simp) θ), smul_apply,
      Finset.smul_sum]
  refine ⟨⟨⟨hJs.1.const_smul r, fun y z => congrArg (r • ·) (hJs.2 y z)⟩,
    fun y z hyz => congrArg (r • ·) (hJp y z hyz)⟩, v',
    ⟨hc, he, hv.2.2.1.const_smul r, hfull, Integrable.smul r hv.2.2.2.2.1, ?_, ?_⟩, ?_, ?_⟩
  · change average (fun θ => r • v (θ, 0)) = 0
    unfold average
    rw [integral_smul, ← average, hv.2.2.2.2.2.1, smul_zero]
  · intro θ
    rw [ht, ← hv.2.2.2.2.2.2 θ, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hflux i (θ, 0) le_rfl, smul_comm]
  · intro θ i
    refine Integrable.congr (Integrable.smul r (hvI θ i)) ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    exact (hflux i (θ, t) ht.le).symm
  · intro ψ hψ
    have hscale (θ : Point d) :
        boundaryCurrent n (fun i j y => r • g i j y) θ +
          (vec fun a : Fin d × Fin m => ∫ t in Ioi (0 : ℝ), liftFlux A n v' a.1 (θ,t) a.2) =
        r • (boundaryCurrent n g θ +
          (vec fun a : Fin d × Fin m => ∫ t in Ioi (0 : ℝ), liftFlux A n v a.1 (θ,t) a.2)) := by
      apply PiLp.ext
      intro a
      simp only [boundaryCurrent, vec, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
        mul_add, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      · rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun t ht => by
          rw [hflux a.1 (θ, t) ht.le, PiLp.smul_apply, smul_eq_mul]
    simp_rw [hscale, smul_comm (ψ _) r]
    unfold average
    rw [integral_smul, integral_smul]
    exact congrArg (r • ·) (htest ψ hψ)

/-- A fixed smooth input is analytic as a family of Sobolev spectra. -/
public theorem analyticFamily_constant {ι : Type} [Fintype ι]
    {f : Point d → Vec ι} (hf : TorusSmooth f) (η₀ : ℝ) :
    AnalyticFamily η₀ (fun _ => phaseSlice f) := by
  intro s
  obtain ⟨X, hX, _⟩ := (PhaseSpectrumParseval.proof f hf).2.2 1 s one_pos
  exact ⟨fun _ => X, analyticAt_const,
    Eventually.of_forall fun η k => (hX k).trans (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _)⟩

end BoundaryLayers.DenseKinks
