/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Phase.Reciprocity
public import BoundaryLayers.Statements.Phase.Bounds
public import BoundaryLayers.Statements.Phase.Dictionary
public import BoundaryLayers.Statements.Phase.Weights
import BoundaryLayers.Proofs.Cell.CellColumns.CellColumns

/-! NOTE §6. The face flux in SZ17 L645–672 is controlled by testing
with the adjoint Dirichlet solution at the receiving normal. -/

open MeasureTheory
open scoped BigOperators ContDiff ENNReal

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem phase_norm_nonneg {ι : Type} [Fintype ι] (s : ℤ)
    (u : PhaseMode d → PhaseVec ι) : 0 ≤ phaseNorm s u :=
  Real.sqrt_nonneg _

private theorem inner_integrable {ι : Type} [Fintype ι] {f g : Point d → Vec ι}
    (hf : MemLp f 2 (torus d)) (hg : MemLp g 2 (torus d)) :
    Integrable (fun x => inner ℝ (f x) (g x)) (torus d) := by
  exact (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (.of_forall fun _ => norm_inner_le_norm _ _)

private theorem pair_sub {ι : Type} [Fintype ι] (parseval : PhaseSpectrumParseval.Stmt)
    {f g h : Point d → Vec ι} (hf : TorusSmooth f) (hg : TorusSmooth g)
    (hh : TorusSmooth h) :
    phasePair (f - g) h = phasePair f h - phasePair g h := by
  unfold phasePair average
  simp only [Pi.sub_apply, inner_sub_left]
  exact integral_sub (inner_integrable (parseval f hf).1 (parseval h hh).1)
    (inner_integrable (parseval g hg).1 (parseval h hh).1)

public theorem PhaseDirichletPair.of_inputs
    (layer : PhaseLayerEstimates.Stmt) (cross : PhaseCrossPair.Stmt)
    (sizes : PhaseInputSizes.Stmt) (solve : PhaseInputSolve.Stmt)
    (face : PhaseFaceJet.Stmt) (parseval : PhaseSpectrumParseval.Stmt)
    (energy : PhaseFaceEnergy.Stmt) : PhaseDirichletPair.Stmt := by
  intro d hd
  obtain ⟨loss, hlayer⟩ := layer d hd
  let s : ℤ := (loss : ℤ) + 1
  obtain ⟨rs, hs⟩ := hlayer (s + 1)
  obtain ⟨rr, hr⟩ := hlayer (-s)
  obtain ⟨r1, h1⟩ := hlayer 1
  obtain ⟨rc, hc⟩ := cross d s hd
  obtain ⟨re, he⟩ := energy d 0
  obtain ⟨rg, hg⟩ := sizes d (s + 1 + loss)
  obtain ⟨_, hz⟩ := sizes d 0
  let k := rs + rr + r1 + rc + re + rg
  refine ⟨k, ?_⟩
  intro m ell M hm hell hM
  obtain ⟨Cs, hCs, Hs⟩ := hs m ell M hm hell hM
  obtain ⟨Cr, hCr, Hr⟩ := hr m ell M hm hell hM
  obtain ⟨C1, hC1, H1⟩ := h1 m ell M hm hell hM
  obtain ⟨Cc, hCc, Hc⟩ := hc m M hM
  obtain ⟨Ce, hCe, He⟩ := he m M hM
  obtain ⟨Cg, hCg, Hg⟩ := hg (ι := Fin m)
  obtain ⟨_, _, Hz⟩ := hz (ι := Fin m)
  refine ⟨Ce * C1 * Cg + Cc * Cs * Cg * Cr, by positivity, ?_⟩
  intro A g B hA hEll hCoeff hG hJet n n' v v' hn hn' hv hv'
  have hB : 0 ≤ B := (norm_nonneg (g 0)).trans (hJet [] (by simp) 0)
  have hcoeff (r : ℕ) (h : r ≤ k) : CoefficientBound r M A :=
    fun j hj => hCoeff j (hj.trans h)
  have hsCoeff := hcoeff rs (by dsimp [k]; omega)
  have hrCoeff := hcoeff rr (by dsimp [k]; omega)
  have h1Coeff := hcoeff r1 (by dsimp [k]; omega)
  have hcCoeff := hcoeff rc (by dsimp [k]; omega)
  have heCoeff := hcoeff re (by dsimp [k]; omega)
  have ⟨hEllAdj, hAAdj, hCoeffAdj⟩ := CellAdjointCoefficients.proof d m ell A
  have hgB := (Hg g hG).1 B (fun w hw => hJet w (by dsimp [k]; omega))
  have hg1 : phaseNorm (1 + (loss : ℤ)) (phaseSlice g) ≤ Cg * B :=
    ((Hg g hG).2 _ (by dsimp [s]; omega)).trans hgB
  have hSol : PhaseSolves A n (.inl g) v := ⟨hG, hv⟩
  have hSol' : PhaseSolves A n' (.inl g) v' := ⟨hG, hv'⟩
  have hvS := (Hs A hA hEll hsCoeff n (.inl g) v hn hSol).1
  have hv'S := (Hs A hA hEll hsCoeff n' (.inl g) v' hn' hSol').1
  have hv1 := (H1 A hA hEll h1Coeff n (.inl g) v hn hSol).1
  have hf := (face A n v hA hv.1).1
  have hf' := (face A n' v' hA hv'.1).1
  refine ⟨⟨hf.1.sub hf'.1, fun x z => by simp only [Pi.sub_apply, hf.2 x z, hf'.2 x z]⟩, ?_, ?_⟩
  · have hE := He A hA heCoeff n v hn hv.1 hv.2.1
    dsimp at hE
    have hflux := (parseval (traceFlux A n v) hf)
    refine ⟨by simpa [exponent] using hflux.1, ?_⟩
    rw [← hflux.2.1]
    have hgrad := hv1.2.2.2
    change normLp 2 _ _ ≤ C1 * phaseNorm (1 + (loss : ℤ)) (phaseSlice g) at hgrad
    calc
      _ ≤ Ce * normLp 2 (volume.restrict (Set.Ioi (0 : ℝ)))
          (fun t => phaseNorm 1 (phaseE n v t)) :=
        (le_add_of_nonneg_right (phase_norm_nonneg _ _)).trans hE
      _ ≤ Ce * (C1 * (Cg * B)) := by gcongr; exact hgrad.trans (mul_le_mul_of_nonneg_left hg1 hC1.le)
      _ ≤ _ := by
        have hp : 0 ≤ Cc * Cs * Cg * Cr * B := by positivity
        linarith only [show (Ce * C1 * Cg + Cc * Cs * Cg * Cr) * B = Ce * (C1 * (Cg * B)) + Cc * Cs * Cg * Cr * B by ring, hp]
  · intro φ hφ
    obtain ⟨w, hw⟩ := (solve d m ell hd hm hell (adjoint A) n'
      (hAAdj hA) (hEllAdj hEll) hn').1 φ hφ
    have hwD : DirichletLift (adjoint A) n' φ w := hw.2
    have hwR := (Hr (adjoint A) (hAAdj hA) (hEllAdj hEll)
      (hCoeffAdj rr M hrCoeff) n' (.inl φ) w hn' hw).1
    have hφR : phaseNorm (-s + (loss : ℤ)) (phaseSlice φ) ≤ normLp 2 (torus d) φ := by
      rw [← (parseval φ hφ).2.1]
      exact (Hz φ hφ).2 _ (by dsimp [s]; omega)
    have H := Hc A hA hcCoeff n n' v w _ _ hn hn' hv.1 hv.2.1
      hwD.1 hwD.2.1 hvS hwR
    have H' := Hc A hA hcCoeff n' n' v' w _ _ hn' hn' hv'.1 hv'.2.1
      hwD.1 hwD.2.1 hv'S hwR
    have heq : phasePair (traceFlux A n' v') φ =
        phasePair g (traceFlux (adjoint A) n' w) := by
      rw [show (fun y => w (y, 0)) = φ from funext hwD.2.2,
        show (fun y => v' (y, 0)) = g from funext hv'.2.2,
        sub_self, norm_zero, mul_zero] at H'
      exact sub_eq_zero.mp (abs_nonpos_iff.mp H')
    rw [show (fun y => w (y, 0)) = φ from funext hwD.2.2,
      show (fun y => v (y, 0)) = g from funext hv.2.2, ← heq] at H
    rw [pair_sub parseval hf hf' hφ]
    change _ ≤ Cc * (Cs * phaseNorm (s + 1 + (loss : ℤ)) (phaseSlice g)) *
      (Cr * phaseNorm (-s + (loss : ℤ)) (phaseSlice φ)) * ‖n - n'‖ at H
    calc
      _ ≤ _ := H
      _ ≤ Cc * (Cs * (Cg * B)) * (Cr * normLp 2 (torus d) φ) * ‖n - n'‖ := by
        gcongr
        exact mul_nonneg hCr.le (phase_norm_nonneg _ _)
      _ ≤ _ := by
        have hN : 0 ≤ normLp 2 (torus d) φ := ENNReal.toReal_nonneg
        have hh : 0 ≤ Ce * C1 * Cg * B * ‖n - n'‖ * normLp 2 (torus d) φ := by positivity
        linarith only [show (Ce * C1 * Cg + Cc * Cs * Cg * Cr) * B * ‖n - n'‖ *
          normLp 2 (torus d) φ =
          Cc * (Cs * (Cg * B)) * (Cr * normLp 2 (torus d) φ) * ‖n - n'‖ +
          Ce * C1 * Cg * B * ‖n - n'‖ * normLp 2 (torus d) φ by ring, hh]

end BoundaryLayers
