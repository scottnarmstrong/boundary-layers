/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeHead.Reciprocity
public import BoundaryLayers.Proofs.Regularity.Points.Means
import all BoundaryLayers.Proofs.Phase.ComparisonOfTwoNormals.NeumannPair
import BoundaryLayers.Proofs.Phase.WeightedSpectraAndLattice.SpectrumParseval
import all BoundaryLayers.Proofs.Lift.TailEnergy.TailAux

/-! Integration by parts in the Neumann mean. -/

open MeasureTheory
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers.ConeHead

variable {d m : ℕ} {ell : ℝ} {A : Coeff d m} {H : Tensor d m}
  {χstar : Corrector d m} {n : Point d}
  {f : Point d → Vec (NeumannIndex d m)} {v : LiftFunction d m} {V : CylinderCorrector d m}

@[expose] public section

abbrev neumann_input (f : Point d → Vec (NeumannIndex d m)) (i j : Fin d) : Field d m :=
  fun y => vec fun α => f y (i, j, α)

end

public theorem neumann_input_smooth (hf : TorusSmooth f) (i j : Fin d) :
    TorusSmooth (neumann_input f i j) := testBlockSmooth hf i j

private theorem mean_component {u : Field d m} :
    (fun y => ∑ i, ∑ j, ∑ α, f y (i, j, α) * fderiv ℝ u y (tangent n i j) α) =
      fun y => ∑ i, ∑ j, inner ℝ (neumann_input f i j y) (fderiv ℝ u y (tangent n i j)) := by
  funext y
  simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real,
    neumann_input, vec, mul_comm]

public theorem neumann_mean_pairing (hd : 2 ≤ d) (hm : 0 < m) (hE : Elliptic ell A)
    (hA : SmoothCoefficients A) (hχ : IsCorrector (adjoint A) χstar)
    (hf : TorusSmooth f) (hV : NeumannLayers A H χstar n V)
    (hv : NeumannLift A n (liftTangentDatum n (neumann_input f)) v)
    (k : Fin d) (β : Fin m) {b : Fin d → Fin d → Field d m} (hb : ∀ i j, TorusSmooth (b i j))
    (hbV : liftTangentDatum n b = neumannLiftDatum A H χstar n k β) :
    Integrable (fun y => neumannMeanIntegrand χstar V n f k y β) (torus d) ∧
    average (fun y => neumannMeanIntegrand χstar V n f k y β) =
      average (fun y => neumannMeanIntegrand χstar 0 n f k y β) -
        phasePair (liftTangentDatum n b) (fun y => v (y, 0)) := by
  let U : Field d m := fun y => affine k β y + χstar k β y
  let W : Field d m := fun y => V k β (y, 0)
  let F (u : Field d m) (y : Point d) :=
    ∑ i, ∑ j, ∑ α, f y (i, j, α) * fderiv ℝ u y (tangent n i j) α
  have hAff : ContDiff ℝ ∞ (affine k β : Field d m) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) k).contDiff.smul contDiff_const
  have hU : ContDiff ℝ ∞ U := hAff.add (hχ k β).1
  have hW : TorusSmooth W :=
    TailAux.sliceSmooth (hV.2 k β).1.1.1 (hV.2 k β).1.1.2.1 le_rfl
  have hsum : (fun y => neumannMeanIntegrand χstar V n f k y β) = F U + F W := by
    funext y
    change F (U + W) y = _
    simp only [F, fderiv_add (hU.differentiable (by simp) y) (hW.1.differentiable (by simp) y),
      add_apply, PiLp.add_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hzero : (fun y => neumannMeanIntegrand χstar 0 n f k y β) = F U := by
    funext y
    simp only [neumannMeanIntegrand, vec, PiLp.toLp_apply, Pi.zero_apply, add_zero, F, U]
  have hcont {u : Field d m} (hu : ContDiff ℝ ∞ u) : Continuous (F u) := by
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    apply continuous_finsetSum
    intro α _
    exact ((PiLp.continuous_apply 2 _ (i, j, α)).comp hf.1.continuous).mul
      ((PiLp.continuous_apply 2 _ α).comp
        ((hu.continuous_fderiv (by simp)).clm_apply continuous_const))
  have hIU := PointExpansion.phase_integrable (hcont hU)
  have hIW := PointExpansion.phase_integrable (hcont hW.1)
  have hFW : average (F W) = -phasePair (liftTangentDatum n (neumann_input f)) W := by
    rw [datumPair PhaseSpectrumParseval.proof n (neumann_input_smooth hf) hW, neg_neg]
    unfold F
    rw [mean_component]
    unfold average dirPair phasePair
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ =>
        pairIntegrable PhaseSpectrumParseval.proof (neumann_input_smooth hf i j) (dirSmooth hW _)
    · exact fun i _ => integrable_finsetSum _ fun j _ =>
        pairIntegrable PhaseSpectrumParseval.proof (neumann_input_smooth hf i j) (dirSmooth hW _)
  have hvb : NeumannLift (adjoint A) n (liftTangentDatum n b) (V k β) :=
    hbV ▸ (hV.2 k β).1
  have hrec := phase_reciprocity hd hm hE hA hV.1
    (g := .inr (neumann_input f)) (g' := .inr b) (v := v) (w := V k β)
    ⟨neumann_input_smooth hf, hv⟩ ⟨hb, hvb⟩
  have ht : traceFlux A n v = liftTangentDatum n (neumann_input f) := funext hv.2.2.2.2.2.2
  have ht' : traceFlux (adjoint A) n (V k β) = liftTangentDatum n b := funext hvb.2.2.2.2.2.2
  rw [ht, ht', pairComm (fun y => v (y, 0))] at hrec
  rw [hsum, hzero]
  refine ⟨hIU.add hIW, ?_⟩
  unfold average
  change (∫ y, F U y + F W y ∂torus d) = _
  rw [integral_add hIU hIW]
  change average (F U) + average (F W) = _
  rw [hFW, hrec, sub_eq_add_neg]
  rfl

end BoundaryLayers.ConeHead
