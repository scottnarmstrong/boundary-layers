/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Abstract
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Complex.Basic

/-! The quadratic equation for invariant graphs between two distinct spaces. -/

noncomputable section

open ContinuousLinearMap Set

namespace BoundaryLayers.FastColumns

variable {E F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

@[expose] public def linearCoeff (B : F →L[ℂ] F) (T : Y →L[ℂ] Y) :
    (F →L[ℂ] Y) →L[ℝ] (F →L[ℂ] Y) :=
  (((compL ℂ F Y Y) T) - (compL ℂ F F Y).flip B).restrictScalars ℝ

@[expose] public def quadraticCoeff (C : Y →L[ℂ] F) :
    (F →L[ℂ] Y) →L[ℝ] (F →L[ℂ] Y) →L[ℝ] (F →L[ℂ] Y) :=
  -((precompR (F →L[ℂ] Y) ((compL ℂ F F Y).bilinearRestrictScalars ℝ)).flip
    (((compL ℂ F Y F) C).restrictScalars ℝ))

public theorem graph_equation_iff (B : F →L[ℂ] F) (C : Y →L[ℂ] F) (D : F →L[ℂ] Y)
    (T : Y →L[ℂ] Y) (X : F →L[ℂ] Y) :
    D + linearCoeff B T X + quadraticCoeff C X X = 0 ↔
    D + T.comp X = X.comp (B + C.comp X) := by
  rw [← sub_eq_zero (a := D + T.comp X) (b := X.comp (B + C.comp X))]
  suffices D + linearCoeff B T X + quadraticCoeff C X X =
      D + T.comp X - X.comp (B + C.comp X) by rw [this]
  apply ContinuousLinearMap.ext
  intro f
  change D f + (T (X f) - X (B f)) + -(X (C (X f))) =
    D f + T (X f) - X (B f + C (X f))
  rw [map_add]
  abel

local notation "Z" => F →L[ℂ] Y
local notation "W" => Z →L[ℝ] Z

local instance quadraticNorm : Norm (Z →L[ℝ] W) := by
  let z1 : SeminormedAddCommGroup Z := inferInstance
  let z2 : NormedSpace ℝ Z := inferInstance
  let w1 : SeminormedAddCommGroup W := inferInstance
  let w2 : NormedSpace ℝ W := inferInstance
  exact @hasOpNorm ℝ ℝ Z W z1 w1 inferInstance inferInstance z2 w2 (RingHom.id ℝ)

@[expose] public def quadraticCoeffMap :
    (Y →L[ℂ] F) →L[ℝ] (F →L[ℂ] Y) →L[ℝ] (F →L[ℂ] Y) →L[ℝ] (F →L[ℂ] Y) :=
  -((precompR (F →L[ℂ] Y) ((compL ℂ F F Y).bilinearRestrictScalars ℝ)).flip.comp
    (((compL ℂ F Y F).bilinearRestrictScalars ℝ)))

private theorem norm_quadraticCoeffMap_apply (C : Y →L[ℂ] F) :
    ‖quadraticCoeffMap C‖ ≤ ‖C‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) fun X => ?_
  refine opNorm_le_bound _ (by positivity) fun z => ?_
  change ‖-(X.comp (C.comp z))‖ ≤ _
  rw [norm_neg]
  calc
    _ ≤ ‖X‖ * ‖C.comp z‖ := opNorm_comp_le _ _
    _ ≤ ‖X‖ * (‖C‖ * ‖z‖) :=
      mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
    _ = _ := by ring

@[expose] public def linearCoeffT :
    (Y →L[ℂ] Y) →L[ℝ] (F →L[ℂ] Y) →L[ℝ] (F →L[ℂ] Y) :=
  (compL ℂ F Y Y).bilinearRestrictScalars ℝ

@[expose] public def linearCoeffB :
    (F →L[ℂ] F) →L[ℝ] (F →L[ℂ] Y) →L[ℝ] (F →L[ℂ] Y) :=
  (compL ℂ F F Y).flip.bilinearRestrictScalars ℝ

public theorem linearCoeff_eq (B : F →L[ℂ] F) (T : Y →L[ℂ] Y) :
    linearCoeff B T = linearCoeffT T - linearCoeffB B := rfl

end BoundaryLayers.FastColumns
