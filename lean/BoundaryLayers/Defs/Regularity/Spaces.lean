/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Geometry
public import BoundaryLayers.Defs.Regularity.Abstract
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Besov and Sobolev bounds for functions on `ℝ ^ D`, and functions which are the sum of a smooth function and of a
series of cones. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal

noncomputable section

namespace BoundaryLayers

variable {D : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `F` belongs to the Besov space `B^s_{p,∞}` with norm at most `N`. The norm is defined with differences of
order `J`, and `J > s` is an integer. -/
def BesovBound (s : ℝ) (p : ℝ≥0∞) (J : ℕ) (N : ℝ) (F : Point D → V) : Prop :=
  AEStronglyMeasurable F volume ∧ eLpNorm F p volume ≤ ENNReal.ofReal N ∧
  ∀ h, ‖h‖ ≤ 1 → eLpNorm ((fwdDiff h)^[J] F) p volume ≤ ENNReal.ofReal (N * ‖h‖ ^ s)

/-- `G` is the weak derivative of order `k` of `F`. -/
def WeakDeriv (k : ℕ) (F : Point D → V) (G : Point D → Point D [×k]→L[ℝ] V) : Prop :=
  LocallyIntegrable F volume ∧ LocallyIntegrable G volume ∧
  ∀ φ : Point D → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ v : Fin k → Point D,
    ∫ x, iteratedFDeriv ℝ k φ x v • F x = (-1 : ℝ) ^ k • ∫ x, φ x • G x v

/-- `F` belongs to the Sobolev space `W^{k + θ, p}`, `0 ≤ θ < 1`, with norm at most `N`: the weak derivatives through
order `k` are in `L^p`, and for `θ > 0` the last one has a finite Gagliardo seminorm. -/
def SobolevBound (k : ℕ) (θ p N : ℝ) (F : Point D → V) : Prop :=
  ∃ G : (j : ℕ) → Point D → Point D [×j]→L[ℝ] V,
    (∀ j ≤ k, WeakDeriv j F (G j) ∧ eLpNorm (G j) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal N) ∧
    (0 < θ → ∫⁻ h : Point D, ENNReal.ofReal (‖h‖ ^ (-(D + θ * p))) *
      eLpNorm (fun x => G k (x + h) - G k x) (ENNReal.ofReal p) volume ^ p ≤ ENNReal.ofReal (N ^ p))

/-- `F` is the sum of the smooth function `F₀`, which vanishes outside of the ball of radius `L`, and of the cones with
the different centers `a i` and the profiles `B i`. The number `c j` bounds the derivatives of order `j` of `F₀`, and
the sum over all cones of the bounds `b i j` for the profiles. -/
structure ConeSeries {ι : Type} (L : ℝ) (c : ℕ → ℝ) (a : ι → Point D) (b : ι → ℕ → ℝ) (F₀ : Point D → V)
    (B : ι → ℝ × Point D → V) (F : Point D → V) : Prop where
  smooth : ContDiff ℝ ∞ F₀
  bound : ∀ j x, ‖iteratedFDeriv ℝ j F₀ x‖ ≤ c j
  support : ∀ x, L ≤ ‖x‖ → F₀ x = 0
  centers : Function.Injective a
  profile : ∀ i, ConeProfile (b i) (B i)
  summable : ∀ j, Summable fun i => b i j
  sum_le : ∀ j, ∑' i, b i j ≤ c j
  hasSum : ∀ x, HasSum (fun i => cone (a i) (B i) x) (F x - F₀ x)

end BoundaryLayers
