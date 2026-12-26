/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Cell.Cylinder
public import BoundaryLayers.Statements.Cell.Rescale

/-! SZ16 L720–729, L736–754 and L2222–2266. -/

@[expose] public section

noncomputable section

namespace BoundaryLayers

theorem CellNeumannLiftDatum.of_inputs (hTangential : CellTangentialFlux.Stmt) :
    CellNeumannLiftDatum.Stmt := by
  intro d m A χ χstar H Φ hCells hΦ n θ k β
  let Hstar := effective (adjoint A) χstar
  let b := fun i y => fluxDefect (adjoint A) Hstar χstar i k β y
  have hH (i : Fin d) (α : Fin m) : Hstar i k α β = H k i β α :=
    congrFun (congrFun (congrFun (congrFun
      (congrFun hCells.2.2.2.2.2.2.2.1 θ) i) k) α) β
  have hs (j i : Fin d) :
      TorusSmooth (Φ j i k β) ∧ Φ j i k β = -Φ i j k β :=
    let hj := hΦ.1 j i k β
    ⟨⟨hj.1, hj.2.1⟩, hj.2.2.2.2⟩
  have hb (i : Fin d) : cellDiv (fun j => Φ j i k β) = b i :=
    funext fun y => (hΦ.2 i k β y).symm
  have ht := hTangential d m b (fun j i => Φ j i k β) hs hb n 0 θ 1 (by norm_num)
  simp only [inv_one, one_smul, zero_add] at ht
  have hdatum : neumannLiftDatum A H χstar n k β θ = -(∑ i, n i • b i θ) := by
    ext α
    change (∑ i, n i *
        (H k i β α - flux (adjoint A) (fun y => affine k β y + χstar k β y) i θ α)) =
      -((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin m => ℝ) α) (∑ i, n i • b i θ))
    rw [map_sum]
    change (∑ i, n i *
        (H k i β α - flux (adjoint A) (fun y => affine k β y + χstar k β y) i θ α)) =
      -∑ i, n i * (flux (adjoint A) (fun y => affine k β y + χstar k β y) i θ α -
        Hstar i k α β)
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hH]
    ring
  rw [hdatum, ht, ← neg_smul]
  norm_num

end BoundaryLayers
