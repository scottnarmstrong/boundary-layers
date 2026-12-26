/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Rate.Problems
import BoundaryLayers.Proofs.Rate.Classical.RateCoefficientFinite
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient

/-! Finite slow and fast jet bounds for periodic data. AKMP L186–196 and L1487–1500. -/

open Set
open scoped ContDiff

namespace BoundaryLayers

variable {d : ℕ} {ι : Type} [Fintype ι]

private theorem continuousSlowJet {g : BoundaryInput d ι} (hg : SmoothDatum g) :
    Continuous (fun p : Point d × Point d => fderiv ℝ (fun z => g (z, p.2)) p.1) := by
  have h : ContDiff ℝ ∞ (fun q : (Point d × Point d) × Point d => g (q.2, q.1.2)) :=
    hg.1.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
  exact (ContDiff.fderiv (f := fun p z => g (z, p.2)) (g := Prod.fst)
    (n := 0) h contDiff_fst (by simp)).continuous

private theorem continuousFastJet {g : BoundaryInput d ι} (hg : SmoothDatum g) (j : ℕ) :
    Continuous (fun p : Point d × Point d => iteratedFDeriv ℝ j (fun y => g (p.1, y)) p.2) := by
  let L := ContinuousLinearMap.inr ℝ (Point d) (Point d)
  let restrictJet := ContinuousMultilinearMap.compContinuousLinearMapL
    (F := Vec ι) (fun _ : Fin j => L)
  have hjet (p : Point d × Point d) :
      iteratedFDeriv ℝ j (fun y => g (p.1, y)) p.2 =
        restrictJet (iteratedFDeriv ℝ j g p) := by
    have hs : ContDiff ℝ ∞ (fun q : Point d × Point d => g ((p.1, 0) + q)) :=
      hg.1.comp (contDiff_const.add contDiff_id)
    have h := L.iteratedFDeriv_comp_right hs p.2 (i := j) (by simp)
    rw [iteratedFDeriv_comp_add_left] at h
    simpa [L, restrictJet, Function.comp_def, Prod.add_def] using h
  simp_rw [hjet]
  exact restrictJet.continuous.comp (hg.1.continuous_iteratedFDeriv (by simp))

private theorem fastJetPeriodic {g : BoundaryInput d ι} (hg : SmoothDatum g)
    (x : Point d) (j : ℕ) :
    Periodic (iteratedFDeriv ℝ j (fun y => g (x, y))) := by
  intro y z
  rw [← iteratedFDeriv_comp_add_right j (lattice z) y]
  rw [show (fun v => g (x, v + lattice z)) = (fun v => g (x, v)) from funext (fun v => hg.2 x v z)]

/-- Bound the jets on the compact product and transport the bounds by periodicity. -/
public theorem RateDatumFinite.proof : RateDatumFinite.Stmt := by
  intro d ι _ Ω k g hg
  have hclosure : IsCompact (closure Ω.interior) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure Ω.bounded.closure
  have hK : IsCompact (boundary Ω) :=
    hclosure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hprod := hK.prod (rateCompactCell d)
  obtain ⟨S, hS⟩ := hprod.bddAbove_image (continuousSlowJet hg).norm.continuousOn
  obtain ⟨T, hT, hfast⟩ :=
    rateFiniteCompactBound hprod
      (fun j : Fin (k + 1) => fun p => ‖iteratedFDeriv ℝ (j : ℕ) (fun y => g (p.1, y)) p.2‖)
      (fun j => (continuousFastJet hg j).norm.continuousOn)
  have hpos : 0 < max S T := hT.trans_le (le_max_right _ _)
  refine ⟨max S T, hpos, hpos.le, ?_⟩
  intro x hx θ
  obtain ⟨y, hy, z, rfl⟩ := TorusCellRepresentative.proof d θ
  have hp : (x, y) ∈ (boundary Ω) ×ˢ {v : Point d | ∀ i, v i ∈ Icc (0 : ℝ) 1} :=
    ⟨hx, fun i => Ico_subset_Icc_self (hy i)⟩
  have hslowEq : (fun v => g (v, y + lattice z)) = (fun v => g (v, y)) :=
    funext fun v => hg.2 v y z
  constructor
  · rw [hslowEq]
    exact (hS (mem_image_of_mem _ hp)).trans (le_max_left _ _)
  · intro j hj
    rw [fastJetPeriodic hg x j y z]
    exact (hfast ⟨j, Nat.lt_succ_of_le hj⟩ (x, y) hp).trans (le_max_right _ _)

end BoundaryLayers
