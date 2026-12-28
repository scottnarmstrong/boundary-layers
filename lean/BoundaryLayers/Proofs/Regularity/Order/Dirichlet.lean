/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Order.Interfaces
public import BoundaryLayers.Statements.Regularity.Ball
import all BoundaryLayers.Proofs.Regularity.Order.DirichletFactors
import all BoundaryLayers.Proofs.Regularity.Order.Operations
import all BoundaryLayers.Proofs.Regularity.Order.Tables
import all BoundaryLayers.Proofs.Regularity.Order.Budgets
import BoundaryLayers.Proofs.Regularity.Order.Outputs
import BoundaryLayers.Proofs.Regularity.Order.Synthesis
import BoundaryLayers.Proofs.Regularity.Order.Algebra
import BoundaryLayers.Proofs.Regularity.Order.Ball
import BoundaryLayers.Proofs.Regularity.Order.Series
import all BoundaryLayers.Proofs.Regularity.KernelDirichlet.Main
import BoundaryLayers.Proofs.Regularity.KernelDirichlet.Phase
import BoundaryLayers.Proofs.Regularity.KernelDirichlet.Factors
import BoundaryLayers.Proofs.Cell.CellColumns.CellColumns
import BoundaryLayers.Proofs.Phase.SmoothOutputsAndTangentialSymbols.FaceJet

/-! The Dirichlet kernel. -/

open Set
open scoped ContDiff

noncomputable section

namespace BoundaryLayers.Order

open KernelDirichlet (transpose_flux_entry embedding_bound exists_kernel phase_limit phase_invert
  cellFactor normal_factor_bound)

private theorem phase_series (D m : ℕ) (ell : ℝ) {rO : ℕ → ℕ → ℕ → ℕ}
    (C : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ) (c : ℕ → ℝ) (hsyn : SynthesisAt D c)
    (hPhase : ∀ (M X : ℕ → ℝ)
      (A : Coeff (D + 1) m) (L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m))
      (e : Frame D), SmoothCoefficients A → Elliptic ell A → (∀ r, CoefficientBound r (M r) A) →
      PhaseKernelRep A 1 0 L → IsFrame e →
      ∀ x : PhaseSeq (D + 1) (PhaseVec (Fin m)), (∀ s : ℕ, ModeSobolev s x ∧ phaseNorm s x ≤ X s) →
        ∃ K₀ B T, SphereSeries (fun s j N => C s j N (M (rO s j N)) (X (rO s j N))) e K₀ B T ∧
          ∀ n, ‖n‖ = 1 → Filter.Tendsto (fun R : ℕ => ballFlux L R n x) Filter.atTop (nhds (T n)))
    (rI : ℕ → ℕ) (B : ℕ → ℝ → ℝ)
    (hB : ∀ (M : ℕ → ℝ) (A : Coeff (D + 1) m) (χ : Corrector (D + 1) m),
      Elliptic ell A → SmoothCoefficients A → (∀ r, CoefficientBound r (M r) A) → IsCorrector A χ →
      ∀ k β, ∃ x : PhaseSeq (D + 1) (PhaseVec (Fin m)),
        (∀ q, x q = phaseSlice (fun y => -χ k β y) q) ∧
        ∀ s : ℕ, ModeSobolev s x ∧ phaseNorm s x ≤ B s (M (rI s)))
    (hD : 1 ≤ D) {M : ℕ → ℝ}
    (A : Coeff (D+1) m) (χ : Corrector (D+1) m) (e : Frame D)
    (hE : Elliptic ell A) (hS : SmoothCoefficients A) (hM : ∀ r, CoefficientBound r (M r) A)
    (hχ : IsCorrector A χ) (hFrame : IsFrame e) (k : Fin (D+1)) (β α : Fin m) :
    ∃ K, Expansion (synthesisTable D c (fun s j N =>
      C s j N (M (rO s j N)) (B (rO s j N) (M (rI (rO s j N)))))) e K ∧
      ∀ n v, Diophantine n → DirichletLift A n (fun y => -χ k β y) v →
        ∀ θ, K n θ = traceFlux A n v θ α := by
  obtain ⟨L, hL⟩ := exists_kernel hE hS hM
  obtain ⟨x, hx, hxb⟩ := hB M A χ hE hS hM hχ k β
  obtain ⟨K₀, B₀, T, hT, hlim⟩ := hPhase M (fun s => B s (M (rI s))) A L e hS hE hM hL hFrame x hxb
  let p : PhaseVec (Fin m) →L[ℂ] ℂ := PiLp.proj 2 _ α
  let r : PhaseVec (Fin m) →ₗ[ℝ] ℝ := Complex.reCLM.toLinearMap.comp (p.restrictScalars ℝ).toLinearMap
  have hr (z : PhaseVec (Fin m)) : ‖r z‖ ≤ ‖z‖ :=
    (Complex.abs_re_le_norm (z α)).trans (PiLp.norm_apply_le z α)
  obtain ⟨S₀, P, hK⟩ := hsyn _ (PhaseVec (Fin m)) ℝ r e K₀ B₀ T hr hFrame hT
  refine ⟨fun n θ => r (phaseSynthesis (T n) θ), ⟨S₀, P, hK⟩, ?_⟩
  intro n v hn hv θ
  have hf : TorusSmooth (fun y => -χ k β y) :=
    ⟨(hχ k β).1.neg, fun y z => congrArg Neg.neg ((hχ k β).2.1 y z)⟩
  have hcoeff := phase_limit (by omega) hE hS hL hn ⟨hf, hv⟩ hx (hlim n hn.1)
  exact phase_invert (PhaseFaceJet.proof A n v hS hv.1).1 hcoeff θ α

theorem dirichlet_assembly (h1 : Outputs) (h2 : Synthesis) (h3 : KernelAlgebra) :
    RegDirichletKernel.Stmt := by
  classical
  intro D m hD _
  let d := D + 1
  obtain ⟨rO, hout⟩ := h1 D m hD
  obtain ⟨rI, hin⟩ := cell_input_bounds_finite d m
  let r := fun j N => max (synthesisOrder D rO rI j N) (j + 1 + d + 2)
  refine ⟨r, fun ell he => ?_⟩
  obtain ⟨C₀, hout⟩ := hout ell he
  obtain ⟨B, hB⟩ := hin ell he
  obtain ⟨c, _, hsyn⟩ := h2 D
  obtain ⟨G, _, halg⟩ := h3 D
  obtain ⟨cell, hcCell⟩ := cell_factor_bounds_finite d m ell he
  choose inv hcInv using fun t => inverse_factor_bounds_finite d m ell t he
  let CPhase : Budget → ℕ → ℕ → ℝ := fun u => synthesisTable D c (fun s j N =>
    C₀ s j N (u (rO s j N)) (B (rO s j N) (u (rI (rO s j N)))))
  let cCell : Budget → ℕ → ℝ := fun u j => cell j (u (j + 1 + d + 2))
  let cInv : Budget → ℕ → ℝ := fun u j => inv (u (1 + d + 2)) j
  let CN : Budget → ℕ → ℕ → ℝ := fun u => algebraTable G (CPhase u) (fun _ _ => 0) (fun _ => 2)
  let CLayer : Budget → ℕ → ℕ → ℝ := fun u j N =>
    ((Finset.univ : Finset (Fin d)).card : ℝ) * |CN u j N|
  let CCell : Budget → ℕ → ℕ → ℝ := fun u => algebraTable G (fun _ _ => 0) (fun _ _ => 0) (cCell u)
  let CFlux : Budget → ℕ → ℕ → ℝ := fun u => algebraTable G (CCell u) (CLayer u) (fun _ => 0)
  let CInv : Budget → ℕ → ℕ → ℝ := fun u => algebraTable G (CFlux u) (fun _ _ => 0) (cInv u)
  let CEntry : Budget → ℕ → ℕ → ℝ := fun u j N =>
    ((Finset.univ : Finset (Fin m)).card : ℝ) * |CInv u j N|
  let CVec : Budget → ℕ → ℕ → ℝ := fun u => algebraTable G (CEntry u) (fun _ _ => 0) (fun _ => 1)
  let C : Budget → ℕ → ℕ → ℝ := fun u j N =>
    ((Finset.univ : Finset (Fin m × Fin m)).card : ℝ) * |CVec u j N|
  have hdep (j N : ℕ) : TableLocal j N (r j N) C := by
    have h0 := TableLocal.const j N (r j N) (fun _ _ => 0)
    have hp : TableLocal j N (r j N) CPhase :=
      synthesisLocal D rO rI (le_max_left _ _) c C₀ B
    have hc (i : ℕ) (hi : i ≤ j) : Depends (r j N) (fun u => cCell u i) :=
      Depends.apply (fun t : ℕ => cell i t) _
        (Depends.entry ((by dsimp [d]; omega : i + 1 + d + 2 ≤ j + 1 + d + 2).trans (le_max_right _ _)))
    have hv (i : ℕ) (_ : i ≤ j) : Depends (r j N) (fun u => cInv u i) :=
      Depends.apply (fun t : ℕ => inv t i) _
        (Depends.entry ((by dsimp [d]; omega : 1 + d + 2 ≤ j + 1 + d + 2).trans (le_max_right _ _)))
    have hn : TableLocal j N (r j N) CN := hp.algebra G h0 (fun _ _ => Depends.const _ _)
    have hl : TableLocal j N (r j N) CLayer := hn.sum _
    have hcell : TableLocal j N (r j N) CCell := h0.algebra G h0 hc
    have hf : TableLocal j N (r j N) CFlux := hcell.algebra G hl (fun _ _ => Depends.const _ _)
    have hinv : TableLocal j N (r j N) CInv := hf.algebra G h0 hv
    have hentry : TableLocal j N (r j N) CEntry := hinv.sum _
    have hvec : TableLocal j N (r j N) CVec := hentry.algebra G h0 (fun _ _ => Depends.const _ _)
    exact hvec.sum _
  refine ⟨fun j N t => tableBound (r j N) (fun u => C u j N) t, ?_⟩
  intro M A χ χstar H e hS hE hM hCells hFrame
  let u := coeffBudget A
  have hu (i : ℕ) : CoefficientBound i (u i) A := budget_bound (hM i)
  obtain ⟨hAdjE, hAdjS, hAdjB⟩ := CellAdjointCoefficients.proof (D+1) m ell A
  have hA' := hAdjS hS
  have hE' := hAdjE hE
  have hM' (r : ℕ) := hAdjB r (u r) (hu r)
  have hχ := hCells.2.1
  choose K hK hKexact using phase_series D m ell C₀ c hsyn
    (fun M X A L e hA hE hM hL he => (hout M X A L e hA hE hM hL he).1)
    rI B hB hD (adjoint A) χstar e hE' hA' hM' hχ hFrame
  let fluxEntry (a b : Fin m) (n θ : Point (D+1)) :=
    cellFactor (adjoint A) χstar a b (n, θ) + ∑ k, n k * K k a b n θ
  have hFluxEntry (a b : Fin m) : Expansion (CFlux u) e (fluxEntry a b) := by
    obtain ⟨hs, hp, hb⟩ := hcCell (fun i => u i) (adjoint A) χstar hE' hA' hM' hχ a b
    apply series_add D halg (CCell u) (CLayer u) e hFrame _ _
      (series_smooth D halg (cCell u) e hFrame _ hs.contDiffOn hb hp)
    refine series_sum D halg (CN u) e hFrame Finset.univ _ ?_
    intro k _
    exact series_smul D halg (CPhase u) (fun _ => 2) e hFrame (fun z => z.1 k)
      ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp contDiff_fst).contDiffOn
      (fun j z hz => normal_factor_bound j k z hz) (fun _ _ _ => rfl) _ (hK k a b)
  let entry (a b : Fin m) (n θ : Point (D+1)) :=
    ∑ γ, (normalBlock H n)⁻¹ a γ * fluxEntry γ b n θ
  have hEntry' (a b : Fin m) : Expansion (CEntry u) e (entry a b) := by
    refine series_sum D halg (CInv u) e hFrame Finset.univ _ ?_
    intro γ _
    obtain ⟨hs, hb⟩ := hcInv (u (1 + d + 2)) A χ χstar H hE hS (hu _) hCells a γ
    exact series_smul D halg (CFlux u) (cInv u) e hFrame _ hs hb (fun _ _ _ => rfl) _ (hFluxEntry γ b)
  let Q (n θ : Point (D+1)) : Vec (Fin m × Fin m) :=
    ∑ a : Fin m × Fin m, entry a.1 a.2 n θ • EuclideanSpace.single a (1 : ℝ)
  have hQ : Expansion (C u) e Q := by
    refine series_sum D halg (CVec u) e hFrame Finset.univ _ ?_
    intro a _
    apply series_map D halg (CEntry u) (fun _ => 1) e hFrame (fun _ =>
        ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single a (1 : ℝ) : Vec (Fin m × Fin m)))
      contDiffOn_const ?_ (fun _ _ _ => rfl) _ (hEntry' a.1 a.2)
    intro j z hz
    cases j with
    | zero => simpa only [norm_iteratedFDeriv_zero] using embedding_bound m a
    | succ j => simp [iteratedFDeriv_succ_const]
  obtain ⟨Q₀, P, hQ⟩ := series_mono hQ (fun j N =>
    le_tableBound (hdep j N j le_rfl N le_rfl) (fun i hi => budget_le (hM (r j N)) hi))
  refine ⟨Q₀, P, Q, hQ, ?_⟩
  intro n V hn hv θ
  have hk (k : Fin (D+1)) (a b : Fin m) :
      K k a b n θ = traceFlux (adjoint A) n (V k a) θ b :=
    hKexact k a b n (V k a) hn (hv.2 k a).1 θ
  have heq (a b : Fin m) : entry a b n θ = dirichletMultiplier A H χstar V n θ a b := by
    rw [transpose_flux_entry hχ hv]
    simp only [entry, fluxEntry, hk]
  apply PiLp.ext
  intro a
  simp [Q, heq, Pi.single_apply, vec]

end BoundaryLayers.Order

namespace BoundaryLayers

public theorem RegDirichletKernel.of_inputs (h : RegPoleValue.Stmt) : RegDirichletKernel.Stmt :=
  Order.dirichlet_assembly (Order.Outputs.of_inputs (Order.BallPole.of_inputs h) Order.Series.proof)
    Order.Synthesis.proof Order.KernelAlgebra.proof

end BoundaryLayers
