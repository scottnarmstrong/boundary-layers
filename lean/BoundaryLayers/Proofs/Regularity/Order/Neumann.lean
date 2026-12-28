/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Order.Interfaces
public import BoundaryLayers.Statements.Regularity.Ball
import all BoundaryLayers.Proofs.Regularity.Order.NeumannFactors
import all BoundaryLayers.Proofs.Regularity.Order.Operations
import all BoundaryLayers.Proofs.Regularity.Order.Tables
import all BoundaryLayers.Proofs.Regularity.Order.Budgets
import BoundaryLayers.Proofs.Regularity.Order.Outputs
import BoundaryLayers.Proofs.Regularity.Order.Synthesis
import BoundaryLayers.Proofs.Regularity.Order.Algebra
import BoundaryLayers.Proofs.Regularity.Order.Ball
import BoundaryLayers.Proofs.Regularity.Order.Series
import all BoundaryLayers.Proofs.Regularity.KernelNeumann.Main
import BoundaryLayers.Proofs.Cell.CellColumns.Main
import BoundaryLayers.Proofs.Phase.SmoothOutputsAndTangentialSymbols.FaceJet

/-! The Neumann kernel. -/

open Filter Set Topology
open scoped ContDiff ENNReal Matrix.Norms.Elementwise

noncomputable section

namespace BoundaryLayers.Order

open KernelNeumann (KernelVec InputIndex column_bounds encodeGrad correctorGrad correctorGrad_contract
  exists_unweighted kernelColumn kernelColumn_apply inputCoeff inputBasis limit_summable primitive gradient_limit
  reconstruct contract_sum)

theorem neumann_assembly (h1 : Outputs) (h2 : Synthesis) (h3 : KernelAlgebra) :
    RegNeumannKernel.Stmt := by
  classical
  intro D m hD _
  let d := D + 1
  let V₀ := PhaseGrad d m
  let W := KernelVec d m
  let I := Fin d × Fin m × Option (InputIndex d)
  have hd : 2 ≤ d := by dsimp [d]; omega
  obtain ⟨rO, hout⟩ := h1 D m hD
  let rI := fun s => s + d + 2 + d + 3 + d + 3
  let r := fun j N => max (synthesisOrder D rO rI j N) (j + 1 + d + 2)
  refine ⟨r, fun ell hell => ?_⟩
  obtain ⟨C₀, hout⟩ := hout ell hell
  obtain ⟨J, P, HB, hP, hcells⟩ := neumann_cell_bounds d m ell hell
  obtain ⟨Q, hinputs⟩ := neumann_input_bounds d m
  let X := fun s t => Q s * P (s + d + 2) t
  obtain ⟨c, _, hsyn⟩ := h2 D
  obtain ⟨G, _, halg⟩ := h3 D
  choose cH hH using fun t => column_bounds d m ell (HB t) hell
  let C₁ : Budget → ℕ → ℕ → ℝ := fun u => synthesisTable D c (fun s j N =>
    C₀ s j N (u (rO s j N)) (X (rO s j N) (u (rI (rO s j N)))))
  let cG : Budget → ℕ → ℝ := fun u j =>
    ‖encodeGrad d m‖ * (1 + max 1 (d : ℝ) ^ (j + 1) * J (j + 1) (u (j + 1 + d + 2)))
  let C₂ : Budget → ℕ → ℕ → ℝ := fun u => algebraTable G (fun _ _ => 0) (fun _ _ => 0) (cG u)
  let C₁₂ : Budget → ℕ → ℕ → ℝ := fun u j N => max (C₁ u j N) (C₂ u j N)
  let C₃ : Budget → ℕ → ℕ → ℝ := fun u => algebraTable G (C₁₂ u) (fun _ _ => 0) (cH (u (1 + d + 2)))
  let C : Budget → ℕ → ℕ → ℝ := fun u j N =>
    ((Finset.univ : Finset I).card : ℝ) * |C₃ u j N|
  have hdep (j N : ℕ) : TableLocal j N (r j N) C := by
    have h0 := TableLocal.const j N (r j N) (fun _ _ => 0)
    have hp : TableLocal j N (r j N) C₁ := synthesisLocal D rO rI (le_max_left _ _) c C₀ X
    have hg (i : ℕ) (hi : i ≤ j) : Depends (r j N) (fun u => cG u i) :=
      Depends.apply (fun t : ℕ => ‖encodeGrad d m‖ * (1 + max 1 (d : ℝ) ^ (i + 1) * J (i + 1) t)) _
        (Depends.entry ((by dsimp [d]; omega : i + 1 + d + 2 ≤ j + 1 + d + 2).trans (le_max_right _ _)))
    have hh (i : ℕ) (_ : i ≤ j) : Depends (r j N) (fun u => cH (u (1 + d + 2)) i) :=
      Depends.apply (fun t : ℕ => cH t i) _
        (Depends.entry ((by dsimp [d]; omega : 1 + d + 2 ≤ j + 1 + d + 2).trans (le_max_right _ _)))
    have hc : TableLocal j N (r j N) C₂ := h0.algebra G h0 hg
    have hm : TableLocal j N (r j N) C₁₂ := hp.maximum hc
    have hd : TableLocal j N (r j N) C₃ := hm.algebra G h0 hh
    exact hd.sum _
  refine ⟨fun j N t => tableBound (r j N) (fun u => C u j N) t, ?_⟩
  intro M A χ χstar H e hA he hM hc hf
  let u := coeffBudget A
  have hu (i : ℕ) : CoefficientBound i (u i) A := budget_bound (hM i)
  obtain ⟨hHB, hHE, hJ, Φ, hΦ, hΦj⟩ := hcells (fun i => u i) A χ χstar H hA he hu hc
  let w (k : Fin d) (β : Fin m) (i j : Fin d) (θ : Point d) : Value m :=
    (-1 / 2 : ℝ) • Φ j i k β θ
  have hw (k : Fin d) (β : Fin m) (i j : Fin d) : TorusSmooth (w k β i j) :=
    ⟨(hΦ.1 j i k β).1.const_smul _, fun y z => congrArg ((-1 / 2 : ℝ) • ·) ((hΦ.1 j i k β).2.1 y z)⟩
  have hadj := CellAdjointCoefficients.proof d m ell A
  have hA' := hadj.2.1 hA
  have he' := hadj.1 he
  have hM' r := hadj.2.2 r (u r) (hu r)
  obtain ⟨L, hL⟩ := exists_unweighted hell he' hA' hM'
  have hx (k : Fin d) (β : Fin m) := hinputs (fun j => P j (u (j + d + 3 + d + 3))) (fun j => hP j _)
      (w k β) (hw k β) (fun r i j => hΦj r j i k β)
  choose x hxrep hxbound using hx
  have hOut (k : Fin d) (β : Fin m) (a : InputIndex d) :=
    (hout (fun r => u r) (fun s => X s (u (rI s))) (adjoint A) L e hA' he' hM' hL hf).2
      (x k β a) (hxbound k β a)
  choose S B T hT hTlim using hOut
  let F (i : I) : Point d → Point d → V₀ :=
    match i.2.2 with
    | none => fun n θ => correctorGrad (χstar i.1 i.2.1) i.1 i.2.1 (n, θ)
    | some a => fun n θ => phaseSynthesis (T i.1 i.2.1 a n) θ
  have hF (i : I) : Expansion (C₁₂ u) e (F i) := by
    rcases i with ⟨k, β, _ | a⟩
    · obtain ⟨hs, hb, hp⟩ := correctorGrad_bounds_explicit d m (fun j =>
        J j (u (j + d + 2))) (χstar k β) k β ⟨(hc.2.1 k β).1, (hc.2.1 k β).2.1⟩
        (fun j => hJ j k β)
      have hh := series_smooth D halg (cG u) e hf _ hs.contDiffOn (fun j z _ => hb j z) hp
      exact series_mono hh (fun _ _ => le_max_right ..)
    · obtain ⟨K₀, B₀, hh⟩ := hsyn _ V₀ V₀ (LinearMap.id (R := ℝ)) e _ _ _
        (fun _ => le_rfl) hf (hT k β a)
      exact series_mono ⟨K₀, B₀, hh⟩ (fun _ _ => le_max_left ..)
  let K (i : I) (n θ : Point d) : W := kernelColumn H i.1 i.2.1 i.2.2 n (F i n θ)
  have hK (i : I) : Expansion (C₃ u) e (K i) := by
    obtain ⟨hsm, hb⟩ := hH (u (1 + d + 2)) H hHB hHE i.1 i.2.1 i.2.2
    exact series_map D halg (C₁₂ u) (cH (u (1 + d + 2))) e hf _ hsm hb (fun _ _ _ => rfl) _ (hF i)
  have hAll : Expansion (C u) e (fun n θ => ∑ i, K i n θ) :=
    series_sum D halg (C₃ u) e hf Finset.univ K (fun i _ => hK i)
  obtain ⟨K₀, B, hKsum⟩ := series_mono hAll (fun j N =>
    le_tableBound (hdep j N j le_rfl N le_rfl) (fun i hi => budget_le (hM (r j N)) hi))
  refine ⟨K₀, B, _, hKsum, ?_⟩
  intro n V hn θ
  have hs (k : Fin d) (β : Fin m) (a : InputIndex d) : Summable fun j => ‖T k β a n j‖ :=
    limit_summable hell he' hA' hM' hL hn.1.1 (hxbound k β a (d + 3)).1
      (hTlim k β a n hn.1.1)
  have hv (k : Fin d) (β : Fin m) : PhaseSolves (adjoint A) n (.inr (w k β)) (V k β) :=
    ⟨hw k β, primitive hc hΦ n k β ▸ (hn.2 k β).1⟩
  have hlimit (k : Fin d) (β : Fin m) := gradient_limit hd hell hA' he' hL hn.1 (hv k β)
    (x k β) (fun a => T k β a n) (hxrep k β) (fun a => hTlim k β a n hn.1.1)
  apply PiLp.ext
  intro b
  change (∑ x : I, K x n θ) b = _
  have hsum_apply : (∑ x : I, K x n θ) b = ∑ x : I, (K x n θ) b :=
    map_sum (EuclideanSpace.proj (𝕜 := ℝ) b) _ _
  rw [hsum_apply]
  simp only [vec, WithLp.ofLp_toLp, K, kernelColumn_apply]
  simp only [I, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b.1.2.1]
  · apply Finset.sum_congr rfl
    intro β _
    let k := b.1.2.1
    let i := b.2.1
    let j := b.2.2.1
    let α := b.2.2.2
    have hcχ : TorusSmooth (χstar k β) := ⟨(hc.2.1 k β).1, (hc.2.1 k β).2.1⟩
    have hv₀ := (hv k β).2.1
    have hrec := reconstruct hv₀ (inputCoeff n) (fun a => T k β a n) (hs k β)
      (hlimit k β) i j α θ
    rw [contract_sum] at hrec
    have hder : fderiv ℝ (fun y => affine k β y + χstar k β y + V k β (y, 0)) θ =
        fderiv ℝ (fun y => affine k β y + χstar k β y) θ +
          fderiv ℝ (fun y => V k β (y, 0)) θ := by
      exact fderiv_fun_add ((affineCLM k β).differentiableAt.add
        (hcχ.1.differentiable (by simp) θ))
        ((phaseFaceSmooth hv₀).1.differentiable (by simp) θ)
    simp only [Fintype.sum_option, F, Option.elim, mul_one, k, i, j, α] at hrec hder ⊢
    rw [hder, add_apply, PiLp.add_apply, ← hrec]
    rw [correctorGrad_contract _ hcχ]
    simp only [ite_true, mul_neg, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum, mul_assoc, mul_add]
    rfl
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

end BoundaryLayers.Order

namespace BoundaryLayers

public theorem RegNeumannKernel.of_inputs (h : RegPoleValue.Stmt) : RegNeumannKernel.Stmt :=
  Order.neumann_assembly (Order.Outputs.of_inputs (Order.BallPole.of_inputs h) Order.Series.proof)
    Order.Synthesis.proof Order.KernelAlgebra.proof

end BoundaryLayers
