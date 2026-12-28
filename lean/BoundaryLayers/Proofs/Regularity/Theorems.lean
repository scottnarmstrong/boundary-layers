/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Main
public import BoundaryLayers.Proofs.Regularity.Order.Dirichlet
public import BoundaryLayers.Proofs.Regularity.Order.Neumann
public import BoundaryLayers.Proofs.Regularity.LocalForm.Main
public import BoundaryLayers.Proofs.Regularity.SpacesNoKink.Assembly
public import BoundaryLayers.Proofs.Regularity.MainStructure.Main
public import BoundaryLayers.Proofs.Regularity.MainStructure.Structure
public import BoundaryLayers.Proofs.Regularity.KernelExpansion.Main
public import BoundaryLayers.Proofs.Regularity.Points.Main
public import BoundaryLayers.Proofs.Regularity.Principal.Assembly
public import BoundaryLayers.Proofs.Regularity.DioMeasure.Main
public import BoundaryLayers.Proofs.Regularity.RationalLimit.Main
public import BoundaryLayers.Proofs.Regularity.RationalLayer.Main
public import BoundaryLayers.Proofs.Regularity.SlowSolution.Main
public import BoundaryLayers.Proofs.Regularity.Symbol.Tensor
public import BoundaryLayers.Proofs.Regularity.ConeSum.Dirichlet
public import BoundaryLayers.Proofs.Regularity.ConeSum.Neumann
public import BoundaryLayers.Proofs.Regularity.ConeHead.Dirichlet
public import BoundaryLayers.Proofs.Regularity.ConeHead.Neumann
public import BoundaryLayers.Proofs.Regularity.CellAnalytic.Main
public import BoundaryLayers.Proofs.Regularity.TailAnalytic.Main
public import BoundaryLayers.Proofs.Regularity.DenseKinks.Main
public import BoundaryLayers.Proofs.Regularity.ConePairing.Scalar
public import BoundaryLayers.Proofs.Regularity.Taylor.Main
public import BoundaryLayers.Proofs.Regularity.Uniform.Main

/-! The theorems on the structure and the regularity of the homogenized boundary data, on their cones, and on the
expansions at single points of the boundary. The theorems on the layers are in `LayerTheorems.lean`. -/

public section

namespace BoundaryLayers

theorem RegDirichletKernel.proof : RegDirichletKernel.Stmt :=
  RegDirichletKernel.of_inputs RegPoleValue.proof

theorem RegNeumannKernel.proof : RegNeumannKernel.Stmt :=
  RegNeumannKernel.of_inputs RegPoleValue.proof

/-- The kernel of the homogenized Dirichlet data is a smooth function plus a series of cones. -/
theorem Structure.Dirichlet.proof : Structure.Dirichlet.Stmt :=
  Structure.Dirichlet.of_inputs RegDirichletKernel.proof

/-- The kernel of the homogenized Neumann data is a smooth function plus a series of cones. -/
theorem Structure.Neumann.proof : Structure.Neumann.Stmt :=
  Structure.Neumann.of_inputs RegNeumannKernel.proof

/-- Besov, Sobolev and weak Lebesgue regularity of the homogenized Dirichlet data. -/
theorem Regularity.Dirichlet.proof : Regularity.Dirichlet.Stmt :=
  Regularity.Dirichlet.of_inputs RegDirichletKernel.proof RegLocalForm.proof RegSpaceWeak.proof

/-- Besov, Sobolev and weak Lebesgue regularity of the homogenized Neumann data. -/
theorem Regularity.Neumann.proof : Regularity.Neumann.Stmt :=
  Regularity.Neumann.of_inputs RegNeumannKernel.proof RegLocalForm.proof RegSpaceWeak.proof

/-- In dimension two the derivative is a Lipschitz function plus a series of jumps. -/
theorem Regularity.Jumps.proof : Regularity.Jumps.Stmt :=
  Regularity.Jumps.of_inputs RegDirichletKernel.proof RegNeumannKernel.proof RegLocalForm.proof

/-- The homogenized data are differentiable at every point with irrational normal. -/
theorem Regularity.Differentiable.proof : Regularity.Differentiable.Stmt :=
  Regularity.Differentiable.of_inputs RegDirichletKernel.proof RegNeumannKernel.proof RegLocalForm.proof

/-- One kink excludes all other spaces on the critical line. -/
theorem Regularity.Sharp.proof : Regularity.Sharp.Stmt :=
  Regularity.Sharp.of_inputs RegDirichletKernel.proof RegNeumannKernel.proof RegLocalForm.proof RegSpaceMeasure.proof

/-- Without kinks the homogenized data have one more derivative. -/
theorem Regularity.NoKink.proof : Regularity.NoKink.Stmt :=
  Regularity.NoKink.of_inputs RegDirichletKernel.proof RegNeumannKernel.proof RegLocalForm.proof RegSpaceNoKink.proof

/-- The derivatives of order `d ≥ 3` are a function in weak `L^{D / (D - 1)}` plus point masses and principal values. -/
theorem Regularity.Principal.proof : Regularity.Principal.Stmt :=
  Regularity.Principal.of_inputs RegDirichletKernel.proof RegNeumannKernel.proof RegLocalForm.proof

theorem RegRationalLayer.proof : RegRationalLayer.Stmt :=
  RegRationalLayer.of_inputs RegRationalLimit.proof

theorem RegConeDirichlet.proof : RegConeDirichlet.Stmt :=
  RegConeDirichlet.of_inputs RegBallSlopeDirichlet.proof RegRationalLimit.proof RegShiftedTensor.proof
    RegKernelExpansion.proof

theorem RegConeNeumann.proof : RegConeNeumann.Stmt :=
  RegConeNeumann.of_inputs RegBallSlopeNeumann.proof RegRationalLimit.proof RegShiftedTensor.proof
    RegKernelExpansion.proof

/-- The slope of the homogenized Dirichlet datum at a rational normal. -/
theorem ConeData.Dirichlet.proof : ConeData.Dirichlet.Stmt :=
  ConeData.Dirichlet.of_inputs RegConeDirichlet.proof RegSlowSolution.proof RegRationalLayer.proof
    RegKernelExpansion.proof

/-- The slope of the homogenized Neumann data at a rational normal. -/
theorem ConeData.Neumann.proof : ConeData.Neumann.Stmt :=
  ConeData.Neumann.of_inputs RegConeNeumann.proof RegSlowSolution.proof RegRationalLayer.proof
    RegKernelExpansion.proof

/-- The symbol of the homogenized operator for a scalar equation with symmetric coefficients. -/
theorem SymbolScalar.proof : SymbolScalar.Stmt :=
  symbolScalar_formula

theorem RegPointRational.proof : RegPointRational.Stmt :=
  RegPointRational.of_inputs RegKernelExpansion.proof

/-- Expansions of every order at the points with rational normal. -/
theorem PointExpansion.Rational.proof : PointExpansion.Rational.Stmt :=
  PointExpansion.Rational.of_inputs RegPointRational.proof Structure.Dirichlet.proof Structure.Neumann.proof

/-- Taylor expansions of every order at the points with Diophantine normal. -/
theorem PointExpansion.Diophantine.proof : PointExpansion.Diophantine.Stmt :=
  PointExpansion.Diophantine.of_inputs Structure.Dirichlet.proof Structure.Neumann.proof

/-- The boundary points outside of the Diophantine sets have small measure. -/
theorem PointExpansion.Measure.proof : PointExpansion.Measure.Stmt :=
  diophantineSet_compl_measure

/-- In a family of examples there are kinks at every rational normal. -/
theorem KinksEverywhere.proof : KinksEverywhere.Stmt :=
  KinksEverywhere.of_inputs ConeData.Dirichlet.proof ConeData.Neumann.proof RegSlowSolution.proof
    RegRationalLayer.proof RegCellAnalytic.proof RegTailAnalytic.proof Regularity.Differentiable.proof

end BoundaryLayers
