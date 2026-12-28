/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreenNeumann.GreenLimit
public import BoundaryLayers.Proofs.Regularity.ConeGreenNeumann.TraceLimit
import all BoundaryLayers.Proofs.Regularity.ConeSum.NeumannPair
import BoundaryLayers.Proofs.Regularity.BallSlope.Reciprocity

/-! The limit of the linear slope with the normal-dependent inputs. -/

open Filter Set
open scoped Topology

noncomputable section

namespace BoundaryLayers.ConeGreenNeumann

open Ball BallSlope ConeGreen RationalLimit

variable {D m : ℕ}
variable {k : PhaseMode (D + 1)}
variable {L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ]
  PhaseSeq (D + 1) (PhaseGrad (D + 1) m)}

local notation "ν" => direction k
local notation "L'" => ContinuousLinearMap.adjoint L

private theorem gradient_pair_swap {ε M : ℝ} (hε : 0 < ε) (hL : PhaseAccretive ε M L)
    (hν : ‖ν‖ = 1) (R : ℕ) (x y : PhaseSeq (D + 1) (PhaseGrad (D + 1) m)) :
    (inner ℂ y (ballGradient L R ν x)).re = (inner ℂ x (ballGradient L' R ν y)).re := by
  let S := activeModes R ν
  have hS : S ⊆ modeBall (D + 1) R := (activeModes_subset R ν).trans (nonzeroModes_subset _ _)
  have hfreq (j : PhaseMode (D + 1)) (hj : j ∈ S) : project ν (phaseFreq j) ≠ 0 :=
    (Finset.mem_filter.mp hj).2
  let u := neumannDatum (R := R) S ν L x
  let v := neumannDatum (R := R) S ν L' y
  let p := (forwardGraph (ballOps L R S ν).generator).inverse
  let q := (forwardGraph (ballOps L' R S ν).generator).inverse
  rw [ball_gradient_pairing L x y rfl, ball_gradient_pairing L' y x rfl]
  change (inner ℂ v (p u)).re = (inner ℂ u (q v)).re
  rw [inverse_graph_pairing hL hε hν hS hfreq, ← Complex.conj_re (inner ℂ u (q v)), inner_conj_symm]

private theorem finiteLinear_variation {ε M : ℝ} (hε : 0 < ε) (hacc : PhaseAccretive ε M L)
    (hk : k ≠ 0)
    (X Y : Point (D + 1) →L[ℝ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m))
    {g g' : Fin (D + 1) → Fin (D + 1) → Field (D + 1) m}
    (hg : ∀ i j, TorusSmooth (g i j)) (hg' : ∀ i j, TorusSmooth (g' i j))
    (hx : ∀ n j, X n j = tangentArray n g j) (hy : ∀ n j, Y n j = tangentArray n g' j)
    {F F' : ∀ R, FastFamily (D + 1) m R}
    (hF : ∀ R, @FastFamily.Valid D m R (F R) k L (X ν))
    (hF' : ∀ R, @FastFamily.Valid D m R (F' R) k L' (Y ν))
    {w : Point (D + 1)} (hw : ‖w‖ = 1) (ho : inner ℝ ν w = 0) (R : ℕ) :
    (fastLinear (k := k) (L := L) (x := X ν) (y := Y ν) (F R) (F' R) w).re +
      ((inner ℂ (Y ν) (ballGradient L R ν (X w))).re +
        (inner ℂ (Y w) (ballGradient L R ν (X ν))).re) =
    (inner ℂ (datumModes R (liftTangentDatum w g')) ((F R).value ν)).re +
      (inner ℂ (datumModes R (liftTangentDatum w g)) ((F' R).value ν)).re -
      (finiteGreen F F' k L w R).re := by
  let J := nonzeroModes (D + 1) R
  let f := fun n => neumannDatum (R := R) J (unitNormal n) L (X ν)
  let f' := fun n => neumannDatum (R := R) J (unitNormal n) L' (Y ν)
  let z := neumannDatum (R := R) J ν L (X w)
  let z' := neumannDatum (R := R) J ν L' (Y w)
  have hn := direction_unit hk
  have hX := datum_derivative_add X hg hx hn hw ho (hF R).datum_diff
  have hY := datum_derivative_add Y hg' hy hn hw ho (hF' R).datum_diff
  have hpair := (hF R).pairing (Y w)
  have hpair' := (hF' R).pairing (X w)
  rw [unitNormal_unit hn] at hpair hpair'
  have hchange : (inner ℂ (Y ν) (ballGradient L R ν (X w))).re =
      (inner ℂ z ((F' R).value ν)).re := by
    rw [gradient_pair_swap hε hacc hn, hpair']
    rfl
  change (inner ℂ (fderiv ℝ f' ν w) ((F R).value ν) +
      inner ℂ ((F' R).value ν) (fderiv ℝ f ν w) - finiteGreen F F' k L w R).re + _ = _
  rw [hchange, hpair, ← hX, ← hY]
  have hcomm : (inner ℂ ((F' R).value ν) (fderiv ℝ f ν w)).re =
      (inner ℂ (fderiv ℝ f ν w) ((F' R).value ν)).re := by
    rw [← Complex.conj_re (inner ℂ (fderiv ℝ f ν w) ((F' R).value ν)), inner_conj_symm]
  simp only [inner_add_left, Complex.add_re, Complex.sub_re, hcomm]
  change _ + (_ + (inner ℂ z' ((F R).value ν)).re) = _
  ring

public theorem finite_linear_with_variation_limit {A : Coeff (D + 1) m}
    {ell ε M : ℝ} (hε : 0 < ε) (hacc : PhaseAccretive ε M L)
    (hA : SmoothCoefficients A) (hA' : SmoothCoefficients (adjoint A))
    (he : Elliptic ell A) (he' : Elliptic ell (adjoint A))
    (hL : PhaseKernelRep A 1 0 L) (hL' : PhaseKernelRep (adjoint A) 1 0 L')
    (hk : k ≠ 0) {g g' : Fin (D + 1) → Fin (D + 1) → Field (D + 1) m}
    (hg : ∀ i j, TorusSmooth (g i j)) (hg' : ∀ i j, TorusSmooth (g' i j))
    {v v' : LiftFunction (D + 1) m}
    (hv : NeumannLift A ν (liftTangentDatum ν g) v)
    (hv' : NeumannLift (adjoint A) ν (liftTangentDatum ν g') v')
    (X Y : Point (D + 1) →L[ℝ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m))
    (hx : ∀ n j, X n j = tangentArray n g j) (hy : ∀ n j, Y n j = tangentArray n g' j)
    {F F' : ∀ R, FastFamily (D + 1) m R}
    (hF : ∀ R, @FastFamily.Valid D m R (F R) k L (X ν))
    (hF' : ∀ R, @FastFamily.Valid D m R (F' R) k L' (Y ν))
    {w : Point (D + 1)} (hw : ‖w‖ = 1) (ho : inner ℝ ν w = 0) :
    Tendsto (fun R => (fastLinear (k := k) (L := L) (x := X ν) (y := Y ν) (F R) (F' R) w).re +
      ((inner ℂ (Y ν) (ballGradient L R ν (X w))).re +
        (inner ℂ (Y w) (ballGradient L R ν (X ν))).re)) atTop
      (𝓝 (average (fun θ => inner ℝ (liftTangentDatum w g' θ) (v (θ, 0))) +
        average (fun θ => inner ℝ (v' (θ, 0)) (liftTangentDatum w g θ)) - layerGreen A ν w v v')) := by
  have hT := trace_pair_limit hε hacc hA he hL hk hg hv (hx ν) hF
    (ConeSum.datumSmooth hg' w) (datum_zero_mode w hg')
  have hT' := trace_pair_limit hε (accretive_adjoint L hacc) hA' he' hL' hk hg' hv' (hy ν) hF'
    (ConeSum.datumSmooth hg w) (datum_zero_mode w hg)
  have hG := finiteGreen_tendsto hε hacc hA hA' he he' hL hL' hk hg hg' hv hv' (hx ν) (hy ν) hF hF' w
  have heq : (fun θ => inner ℝ (v' (θ, 0)) (liftTangentDatum w g θ)) =
      (fun θ => inner ℝ (liftTangentDatum w g θ) (v' (θ, 0))) := funext fun _ => real_inner_comm _ _
  rw [heq]
  exact ((hT.add hT').sub hG).congr fun R =>
    (finiteLinear_variation hε hacc hk X Y hg hg' hx hy hF hF' hw ho R).symm

end BoundaryLayers.ConeGreenNeumann
