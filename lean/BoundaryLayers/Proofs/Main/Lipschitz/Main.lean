/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Main.Lipschitz
public import BoundaryLayers.Statements.Trace.Data
import BoundaryLayers.Proofs.Data.FormulaBoundsAndExistence.InputSizes

/-! Endpoint extension of SZ17 L274–299, from the pair estimates at good normals, NOTE §2. -/

open MeasureTheory Set
open scoped BigOperators ENNReal ContDiff

noncomputable section
namespace BoundaryLayers

public theorem Lipschitz.Dirichlet.of_inputs (hp : TraceDirichletDataPairs.Stmt)
    (hr : TraceGoodRepresentative.Stmt) :
    Lipschitz.Dirichlet.Stmt := by
  intro d hd
  obtain ⟨k, hk⟩ := hp d hd
  refine ⟨k, ?_⟩
  intro m hm Ω ell M
  obtain ⟨C, hC, hpair⟩ := hk m Ω ell M hm
  obtain ⟨D, hD, hrep⟩ := hr d Ω hd (Fin m)
  refine ⟨D * C, mul_pos (by linarith) hC, ?_⟩
  intro A g χ χstar H u he hsm hb hg hc hdata
  have hsize := DataInputSizes.proof Ω hd g hg
  have hpairs := hpair A χ χstar H g u he hsm hb hc hg hdata
  have hpos : 0 ≤ C * rmsC1 Ω g := mul_nonneg hC.le (Real.sqrt_nonneg _)
  obtain ⟨v, hvae, hvb, hvl⟩ := hrep u (C * rmsC1 Ω g) hpos hpairs.1 hpairs.2
  refine ⟨hsize.1, hsize.2.2.2.2.2.1, v, hvae, ?_, ?_⟩
  · simpa only [mul_assoc] using hvb
  · simpa only [mul_assoc] using hvl

public theorem Lipschitz.Neumann.of_inputs (hp : TraceNeumannDataPairs.Stmt)
    (hr : TraceGoodRepresentative.Stmt) :
    Lipschitz.Neumann.Stmt := by
  intro d hd
  obtain ⟨k, hk⟩ := hp d hd
  refine ⟨k, ?_⟩
  intro m hm Ω ell M
  obtain ⟨C, hC, hpair⟩ := hk m Ω ell M hm
  obtain ⟨D, hD, hrep⟩ := hr d Ω hd (NeumannIndex d m)
  refine ⟨D * C, mul_pos (by linarith) hC, ?_⟩
  intro A g χ χstar H u he hsm hb hg hc hdata
  have hsize := DataInputSizes.proof Ω hd g hg
  have hpairs := hpair A χ χstar H g u he hsm hb hc hg hdata
  have hpos : 0 ≤ C * rmsC1 Ω g := mul_nonneg hC.le (Real.sqrt_nonneg _)
  obtain ⟨v, hvae, hvb, hvl⟩ := hrep u (C * rmsC1 Ω g) hpos hpairs.1 hpairs.2
  refine ⟨hsize.1, hsize.2.2.2.2.2.1, v, hvae, ?_, ?_⟩
  · simpa only [mul_assoc] using hvb
  · simpa only [mul_assoc] using hvl

end BoundaryLayers
