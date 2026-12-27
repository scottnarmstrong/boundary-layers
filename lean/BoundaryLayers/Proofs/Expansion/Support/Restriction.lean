/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Expansion.Induction

/-! A recursion for an extended family of pieces contains a recursion for the given family, with the
same terms. Expansion paper, Section 8.3. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

namespace BoundaryLayers

public theorem Expansion.Restriction.proof : Expansion.Restriction.Stmt := by
  intro d m Ω col A χ f g ε J L P P' hJL hext E' hE'
  obtain ⟨e, he, hs⟩ := hext
  have sum_eq : ∀ j ≤ J, ∀ F : Fin P'.card → Value m,
      ∑ α with P.birth α ≤ j, F (e α) = ∑ β with P'.birth β ≤ j, F β := by
    intro j hj F
    refine Finset.sum_nbij e (fun α hα => ?_) (fun α _ α' _ h => e.injective h)
      (fun β hβ => ?_) fun _ _ => rfl
    · simpa [(he α).1] using hα
    · have hb : P'.birth β ≤ j := by simpa using hβ
      obtain ⟨α, rfl⟩ := hs β (hb.trans hj)
      exact ⟨α, by simpa [(he α).1] using hb, rfl⟩
  let E : Fields d m P :=
    { W := fun α => E'.W (e α), Z := fun α => E'.Z (e α), Q := fun α => E'.Q (e α),
      b := fun α => E'.b (e α)
      K := E'.K, c := E'.c, Pc := E'.Pc, F := E'.F, v := E'.v }
  refine ⟨E, ?_, fun j hj => ?_⟩
  · refine
      { layer := fun α j hj hb => ?_
        cell_start := hE'.cell_start
        cell_smooth := fun j hj => hE'.cell_smooth j (hj.trans hJL)
        cell_flux := fun j hj => hE'.cell_flux j (hj.trans hJL)
        cell_equation := fun j hj => hE'.cell_equation j (hj.trans hJL)
        bulk_smooth := fun j hj => hE'.bulk_smooth j (hj.trans hJL)
        bulk_equation := fun j hj => hE'.bulk_equation j (hj.trans hJL)
        bulk_trace := fun j hj p hp => ?_
        next_cell := fun j hj => hE'.next_cell j (hj.trans hJL)
        next_flux := fun j hj => hE'.next_flux j (hj.trans hJL) }
    · obtain ⟨h1, h2, h3, h4⟩ := he α
      have := hE'.layer (e α) j (hj.trans hJL) (h1 ▸ hb)
      rw [h1, h2, h3] at this
      exact this
    · rw [show E.v j p = E'.v j p from rfl, hE'.bulk_trace j (hj.trans hJL) p hp]
      exact (sum_eq j hj fun β => E'.b β j (p, ε⁻¹ • p)).symm
  · funext x
    simp only [term]
    rw [← sum_eq j hj fun β => E'.Z β j (col.foot x, ε⁻¹ • x, Ω.dist x / ε)]

end BoundaryLayers
