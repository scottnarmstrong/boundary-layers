/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.LocalForm.NearGeometry

/-! The smooth base kernel term in the local form. -/

open Set
open scoped ContDiff

noncomputable section

namespace BoundaryLayers.LocalForm

variable {D : ℕ}

private theorem compact_jet {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] {U S : Set E}
    (hU : IsOpen U) (hS : IsCompact S) (hSU : S ⊆ U)
    {f : E → A} (hf : ContDiffOn ℝ ∞ f U) :
    ∃ M : ℕ → ℝ, ∀ i x, x ∈ S → ‖iteratedFDeriv ℝ i f x‖ ≤ M i := by
  have hb (i : ℕ) : ∃ M : ℝ, ∀ x ∈ S, ‖iteratedFDeriv ℝ i f x‖ ≤ M := by
    obtain ⟨M, hM⟩ := hS.bddAbove_image
      ((ContinuousOn.continuousOn_iteratedFDeriv hf hU
        (by exact_mod_cast (le_top : (i : ℕ∞) ≤ ⊤))).norm.mono hSU)
    exact ⟨M, fun x hx => hM (mem_image_of_mem _ hx)⟩
  choose M hM using hb
  exact ⟨M, hM⟩

/-- The smooth base term uses the same uniform localization estimates as the caps. -/
public theorem base_geometry {U S : Set (Point D)} {n : Point D → Point (D + 1)}
    (hU : IsOpen U) (hn : ContDiffOn ℝ ∞ n U) (hu : ∀ x ∈ U, ‖n x‖ = 1)
    (hS : IsCompact S) (hSU : S ⊆ U) {φ : Point D → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφS : Function.support φ ⊆ S) :
    ∃ A B C : ℕ → ℝ, (∀ j, 1 ≤ A j) ∧ (∀ j, 1 ≤ B j) ∧ (∀ j, 1 ≤ C j) ∧
      ∃ G : ModeGeometry (univ : Set (Point D)) U S (shell (D + 1)) A B C,
        G.x = id ∧ G.w = φ ∧ G.q = n ∧ G.valid = U ∧ G.closedSupport = S := by
  obtain ⟨ma, hma⟩ := compact_jet hU hS hSU hφ.contDiffOn
  obtain ⟨mb, hmb⟩ := compact_jet hU hS hSU hn
  obtain ⟨mc, hmc⟩ := compact_jet hU hS hSU (contDiff_id (𝕜 := ℝ)).contDiffOn
  let pad (M : ℕ → ℝ) (j : ℕ) := 1 + ∑ i ∈ Finset.range (j + 1), |M i|
  let G : ModeGeometry (univ : Set (Point D)) U S (shell (D + 1)) (pad ma) (pad mb) (pad mc) :=
    { valid := U
      closedSupport := S
      x := id
      w := φ
      q := n
      openValid := hU
      closedSupp := hS.isClosed
      suppValid := fun _ hx => hSU hx.2
      xSmooth := contDiff_id.contDiffOn
      wSmooth := hφ.contDiffOn
      qSmooth := hn
      xValid := mapsTo_id U
      xSupp := fun _ hx => hx.2
      qValid := fun x hx => by norm_num [shell, hu x hx]
      wZero := fun _ _ hs => Function.notMem_support.mp (fun h => hs (hφS h))
      wBound := fun j i hi x hx => (hma i x hx.2).trans (padded_height j i hi)
      qBound := fun j i hi hij x hx => (hmb i x hx.2).trans (padded_height_pow j i hi hij)
      xBound := fun j i hi hij x hx => (hmc i x hx.2).trans (padded_height_pow j i hi hij) }
  exact ⟨pad ma, pad mb, pad mc, padding_ge_one _, padding_ge_one _, padding_ge_one _,
    G, rfl, rfl, rfl, rfl, rfl⟩

end BoundaryLayers.LocalForm
