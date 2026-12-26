/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Trace.Data
import BoundaryLayers.Proofs.Data.FormulaBoundsAndExistence.InputSizes

/-! NOTE §2: phase pairing and the normal chord bound.
SZ16 L2313–2331, L2353–2367; SZ17 L1283–1291, L1314–1325.
The prefactor uses the corrected matrix order. -/

open MeasureTheory Set
open scoped BigOperators ENNReal Matrix

noncomputable section
namespace BoundaryLayers
open DataFormula

/-- The good-locus Neumann bound follows from the entrywise kernel estimates,
the phase pairing estimate and the literal mean identity. -/
public theorem TraceNeumannDataPairs.of_inputs (hK : TraceNeumannKernel.Stmt)
    (hP : TracePhasePair.Stmt) (hF : TraceNeumannKernelFormula.Stmt) :
    TraceNeumannDataPairs.Stmt := by
  intro d hd
  obtain ⟨k, hk⟩ := hK d hd
  refine ⟨k, ?_⟩
  intro m Ω ell M hm
  let ell' := if 0 < ell then ell else 1
  let M' := max M 0
  have he' : 0 < ell' := by dsimp [ell']; split <;> positivity
  obtain ⟨C, hC, hker⟩ := hk m ell' M' hm he' (le_max_right _ _)
  obtain ⟨L, hL, hnormal⟩ := normal_lipschitz Ω
  obtain ⟨D, hD, hpair⟩ := hP d Ω hd (NeumannIndex d m) (NeumannIndex d m)
  let B := C * max 1 L
  have hB : 0 < B := mul_pos hC (zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨D * B, mul_pos hD hB, ?_⟩
  intro A χ χstar H g u he hs hb hc hg hu
  have hEll : Elliptic ell' A := by simpa [ell', he.1] using he
  have hBound : CoefficientBound k M' A := fun r hr θ hθ i j α β =>
    (hb r hr θ hθ i j α β).trans (le_max_left _ _)
  have hK' := hker A χ χstar H hEll hs hBound hc
  classical
  have hw (x : Point d) : ∃ V : CylinderCorrector d m,
      x ∈ boundary Ω → Diophantine (Ω.normal x) →
      NeumannLayers A H χstar (Ω.normal x) V ∧
      (∀ k, Integrable (neumannMeanIntegrand χstar V (Ω.normal x) (fun θ => g (x, θ)) k) (torus d)) ∧
      (∀ j k α, u x (j,k,α) = (neumannPrefactor H (Ω.normal x) j).mulVec
        (fun β => average (neumannMeanIntegrand χstar V (Ω.normal x) (fun θ => g (x, θ)) k) β) α) := by
    by_cases hx : x ∈ boundary Ω ∧ Diophantine (Ω.normal x)
    · obtain ⟨_, V, hV, hi, hformula⟩ := hu.2.2 x hx.1 hx.2
      exact ⟨V, fun _ _ => ⟨hV,hi,hformula⟩⟩
    · exact ⟨0, fun h hn => (hx ⟨h,hn⟩).elim⟩
  choose V hV using hw
  let K := fun x θ => traceNeumannKernel χstar H (V x) (Ω.normal x) θ
  apply hpair g K u B hg hB.le
  · intro x hx hn
    have h := hF χstar H (V x) (Ω.normal x) (fun θ => g (x, θ)) (hV x hx hn).2.1
    rw [show (fun θ => vec fun o => ∑ a, K x θ o a * g (x, θ) a) =
      (fun θ => vec fun o => ∑ a, traceNeumannKernel χstar H (V x) (Ω.normal x) θ o a * g (x, θ) a) from rfl]
    rw [h.2]
    apply PiLp.ext
    rintro ⟨j,k,α⟩
    exact (hV x hx hn).2.2 j k α
  · intro x hx hn o a
    have h := (hK' (Ω.normal x) (Ω.normal x) (V x) (V x)
      (hV x hx hn).1 (hV x hx hn).1 o a).1
    exact ⟨h.1, h.2.trans (le_mul_of_one_le_right hC.le (le_max_left _ _))⟩
  · intro x hx hn y hy hn' o a
    have h := (hK' (Ω.normal x) (Ω.normal y) (V x) (V y)
      (hV x hx hn).1 (hV y hy hn').1 o a).2
    refine ⟨h.1, h.2.trans ?_⟩
    calc
      C * ‖Ω.normal x - Ω.normal y‖ ≤ C * (L * dist x y) :=
        mul_le_mul_of_nonneg_left (hnormal x hx y hy) hC.le
      _ ≤ C * (max 1 L * dist x y) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg) hC.le
      _ = B * dist x y := by simp [B, mul_assoc]

end BoundaryLayers
