/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Lipschitz
public import BoundaryLayers.Defs.Regularity.Kernel

/-! The structure of the homogenized boundary data, and their regularity in local coordinates of the boundary.

`IsData Ω A H χstar g gbar` stands for `DirichletData` or `NeumannData`: `gbar` is the homogenized datum of the problem
with the coefficient `A` and the oscillating datum `g`. The dimension is `d = D + 1`, so `D` is the dimension of the
boundary. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal

noncomputable section

namespace BoundaryLayers

/-- The homogenized data are averages of the datum against a kernel which depends only on the normal and on the
coefficient. This kernel is continuous jointly in the unit normal and the phase, and it is a smooth function plus a
rapidly convergent series of cones at the rational directions. Each constant depends on the coefficient only through its
ellipticity `ell` and through the bound for its derivatives up to the order `r j N`. -/
def StructureEstimate (ι : Type) [Fintype ι] (D m : ℕ)
    (IsData : Domain (D + 1) → Coeff (D + 1) m → Tensor (D + 1) m → Corrector (D + 1) m →
      BoundaryInput (D + 1) ι → (Point (D + 1) → Vec ι) → Prop) : Prop :=
  ∃ r : ℕ → ℕ → ℕ, ∀ ell : ℝ, ∃ C : ℕ → ℕ → ℝ → ℝ,
    ∀ (M : ℕ → ℝ) (A : Coeff (D + 1) m) χ χstar H (e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)),
      Elliptic ell A → SmoothCoefficients A → (∀ i, CoefficientBound i (M i) A) → HasCells A χ χstar H → IsFrame e →
      ∃ K₀ B K,
        ContinuousOn (fun z : Point (D + 1) × Point (D + 1) => K z.1 z.2) (Metric.sphere 0 1 ×ˢ Set.univ) ∧
        KernelSeries (fun j N => C j N (M (r j N))) e K₀ B K ∧
        ∀ (Ω : Domain (D + 1)) (g : BoundaryInput (D + 1) ι) gbar, SmoothDatum g → IsData Ω A H χstar g gbar →
          gbar =ᵐ[surface Ω] fun x => kernelMean K g (Ω.normal x) x

/-- The normal at the boundary point `x` is a rational direction. -/
def RationalNormal {d : ℕ} (Ω : Domain d) (x : Point d) : Prop :=
  ∃ k : Fin d → ℤ, PrimitiveVector k ∧ Ω.normal x = direction k

/-- `v` is the continuous representative of the homogenized datum. -/
def ContinuousDatum {d : ℕ} {ι : Type*} [Fintype ι] (Ω : Domain d) (gbar v : Point d → Vec ι) : Prop :=
  ContinuousOn v (boundary Ω) ∧ v =ᵐ[surface Ω] gbar

/-- A property `P Ω U ψ N F` of the homogenized data in local coordinates. The function `F` is the continuous
representative `v` of the datum in the coordinates `ψ` on `U`, multiplied by the cutoff function `φ`. The number `N` is
a constant times the norm of the datum `g` in `C^j L^2` over the support of `φ`. The constant depends on the coefficient
only through its ellipticity and through a bound for its derivatives up to the order `k`, and `k` depends only on the
dimensions, on `j` and on the property. Every boundary point has such coordinates, see `RegCharts.Stmt`. -/
def LocalEstimate (ι : Type) [Fintype ι] (D m : ℕ)
    (IsData : Domain (D + 1) → Coeff (D + 1) m → Tensor (D + 1) m → Corrector (D + 1) m →
      BoundaryInput (D + 1) ι → (Point (D + 1) → Vec ι) → Prop)
    (j : ℕ) (P : Domain (D + 1) → Set (Point D) → (Point D → Point (D + 1)) → ℝ → (Point D → Vec ι) → Prop) :
    Prop :=
  ∃ k : ℕ, ∀ (Ω : Domain (D + 1)) (U : Set (Point D)) (ψ : Point D → Point (D + 1)) (φ : Point D → ℝ) (ell M : ℝ),
    BoundaryChart Ω U ψ → ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Coeff (D + 1) m) (g : BoundaryInput (D + 1) ι) χ χstar H gbar,
      Elliptic ell A → SmoothCoefficients A → CoefficientBound k M A → SmoothDatum g → HasCells A χ χstar H →
      IsData Ω A H χstar g gbar →
      ∃ v, ContinuousDatum Ω gbar v ∧ P Ω U ψ (C * chartNorm ψ (tsupport φ) g j) fun y => φ y • v (ψ y)

/-- The regularity of the homogenized data: the Besov spaces `B^{1 + D / p}_{p,∞}` for `1 ≤ p ≤ ∞`, the Sobolev spaces
`W^{k + θ, p}` for `k + θ < 1 + D / p` and `p < ∞`, and weak `L^{D / (j - 1)}` for the derivatives of order
`2 ≤ j ≤ D`. -/
def RegularityEstimate (ι : Type) [Fintype ι] (D m : ℕ)
    (IsData : Domain (D + 1) → Coeff (D + 1) m → Tensor (D + 1) m → Corrector (D + 1) m →
      BoundaryInput (D + 1) ι → (Point (D + 1) → Vec ι) → Prop) : Prop :=
  (∀ (J : ℕ) (p : ℝ≥0∞), 1 ≤ p → 1 + D / p.toReal < J →
    LocalEstimate ι D m IsData J fun _ _ _ => BesovBound (1 + D / p.toReal) p J) ∧
  (∀ (k : ℕ) (θ p : ℝ), 1 ≤ p → 0 ≤ θ → θ < 1 → k + θ < 1 + D / p →
    LocalEstimate ι D m IsData ⌈k + θ⌉₊ fun _ _ _ => SobolevBound k θ p) ∧
  ∀ j : ℕ, 2 ≤ j → j ≤ D → LocalEstimate ι D m IsData j fun _ _ _ N F =>
    ∃ G : Point D → Point D [×j]→L[ℝ] Vec ι, WeakDeriv j F G ∧
      ∀ t > 0, volume {x | t < ‖G x‖} ≤ ENNReal.ofReal ((N / t) ^ ((D : ℝ) / (j - 1)))

/-- In dimension two the derivative of the homogenized data along the boundary is a Lipschitz function plus an
absolutely convergent series of jumps at points with rational normal. -/
def JumpEstimate (ι : Type) [Fintype ι] (m : ℕ)
    (IsData : Domain 2 → Coeff 2 m → Tensor 2 m → Corrector 2 m →
      BoundaryInput 2 ι → (Point 2 → Vec ι) → Prop) : Prop :=
  LocalEstimate ι 1 m IsData 2 fun Ω U ψ N F =>
    ∃ (I : Type) (_ : Countable I) (a : I → ℝ) (w : I → Vec ι) (G : ℝ → Vec ι),
      (∀ i, a i • basis 0 ∈ U ∧ RationalNormal Ω (ψ (a i • basis 0))) ∧ (∀ s t, ‖G s - G t‖ ≤ N * |s - t|) ∧
      Summable (fun i => ‖w i‖) ∧ ∑' i, ‖w i‖ ≤ N ∧
      ∀ s t : ℝ, F (t • basis 0) - F (s • basis 0) = ∫ τ in s..t, (G τ + ∑' i, if a i < τ then w i else 0)

/-- The continuous representative is differentiable along the boundary at every point with irrational normal. -/
def DifferentiabilityEstimate (ι : Type) [Fintype ι] (D m : ℕ)
    (IsData : Domain (D + 1) → Coeff (D + 1) m → Tensor (D + 1) m → Corrector (D + 1) m →
      BoundaryInput (D + 1) ι → (Point (D + 1) → Vec ι) → Prop) : Prop :=
  ∀ (Ω : Domain (D + 1)) (ell : ℝ) (A : Coeff (D + 1) m) (g : BoundaryInput (D + 1) ι) χ χstar H gbar,
    Elliptic ell A → SmoothCoefficients A → SmoothDatum g → HasCells A χ χstar H → IsData Ω A H χstar g gbar →
    ∃ v, ContinuousDatum Ω gbar v ∧
      ∀ x ∈ boundary Ω, ¬ RationalNormal Ω x → DifferentiableWithinAt ℝ v (boundary Ω) x

/-- One kink excludes all other spaces on the critical line. If the continuous representative `v` is not differentiable
at a point where the cutoff function `φ` is not zero, then `φ v` is not in `B^{1 + D / p}_{p,q}` for `1 ≤ p ≤ ∞` and
`0 < q < ∞`, and not in `W^{1 + D / p, p}` for `1 ≤ p < ∞`. For `D ≥ 2` its derivatives of order `D + 1` are not all
measures: their pairing with test functions near the point is not bounded by the supremum norm. -/
def SharpnessEstimate (ι : Type) [Fintype ι] (D m : ℕ)
    (IsData : Domain (D + 1) → Coeff (D + 1) m → Tensor (D + 1) m → Corrector (D + 1) m →
      BoundaryInput (D + 1) ι → (Point (D + 1) → Vec ι) → Prop) : Prop :=
  ∀ (Ω : Domain (D + 1)) (U : Set (Point D)) (ψ : Point D → Point (D + 1)) (φ : Point D → ℝ) (y₀ : Point D) (ell : ℝ)
    (A : Coeff (D + 1) m) (g : BoundaryInput (D + 1) ι) χ χstar H gbar v,
    BoundaryChart Ω U ψ → ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U → φ y₀ ≠ 0 →
    Elliptic ell A → SmoothCoefficients A → SmoothDatum g → HasCells A χ χstar H → IsData Ω A H χstar g gbar →
    ContinuousDatum Ω gbar v → ¬ DifferentiableWithinAt ℝ v (boundary Ω) (ψ y₀) →
    (∀ (J : ℕ) (p : ℝ≥0∞) (q : ℝ), 1 ≤ p → 1 + D / p.toReal < J → 0 < q →
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal t⁻¹ * (⨆ h ∈ Metric.closedBall (0 : Point D) t,
        eLpNorm ((fwdDiff h)^[J] fun y => φ y • v (ψ y)) p volume /
          ENNReal.ofReal (t ^ (1 + D / p.toReal))) ^ q = ⊤) ∧
    (∀ (k : ℕ) (θ p N : ℝ), 1 ≤ p → 0 ≤ θ → θ < 1 → k + θ = 1 + D / p →
      ¬ SobolevBound k θ p N fun y => φ y • v (ψ y)) ∧
    (2 ≤ D → ∀ r > 0, ∀ N : ℝ, ∃ (η : Point D → ℝ) (w : Fin (D + 1) → Point D),
      ContDiff ℝ ∞ η ∧ tsupport η ⊆ Metric.ball y₀ r ∧ (∀ x, |η x| ≤ 1) ∧ (∀ i, ‖w i‖ ≤ 1) ∧
      N < ‖∫ y, iteratedFDeriv ℝ (D + 1) η y w • φ y • v (ψ y)‖)

/-- Without kinks in the support of the cutoff function the homogenized data are of class `C^{1,1}`, and they have one
more derivative in all these spaces. For `D ≥ 2` the last part with `k = D + 1`, `θ = 0`, `p = 1` says that the
derivatives of order `D + 1` are integrable functions. -/
def NoKinkEstimate (ι : Type) [Fintype ι] (D m : ℕ)
    (IsData : Domain (D + 1) → Coeff (D + 1) m → Tensor (D + 1) m → Corrector (D + 1) m →
      BoundaryInput (D + 1) ι → (Point (D + 1) → Vec ι) → Prop) : Prop :=
  (LocalEstimate ι D m IsData 3 fun _ _ _ N F => Differentiable ℝ F →
    ContDiff ℝ 1 F ∧ ∀ x y, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ N * ‖x - y‖) ∧
  (∀ (J : ℕ) (p : ℝ≥0∞), 1 ≤ p → 2 + D / p.toReal < J →
    LocalEstimate ι D m IsData (J + 1) fun _ _ _ N F => Differentiable ℝ F → BesovBound (2 + D / p.toReal) p J N F) ∧
  ∀ (k : ℕ) (θ p : ℝ), 1 ≤ p → 0 ≤ θ → θ < 1 → k + θ < 2 + D / p →
    LocalEstimate ι D m IsData (⌈k + θ⌉₊ + 1) fun _ _ _ N F => Differentiable ℝ F → SobolevBound k θ p N F

end BoundaryLayers
