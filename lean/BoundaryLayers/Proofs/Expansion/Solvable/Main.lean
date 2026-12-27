/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Main.Expansion
public import BoundaryLayers.Statements.Expansion.Induction
public import BoundaryLayers.Statements.Expansion.Domain
public import BoundaryLayers.Statements.Expansion.Layers
import BoundaryLayers.Proofs.Expansion.Solvable.Layers
import BoundaryLayers.Proofs.Expansion.Solvable.Interior
import BoundaryLayers.Proofs.Expansion.Solvable.Unique
import BoundaryLayers.Proofs.Expansion.JetCalculus.Product
import BoundaryLayers.Proofs.Expansion.Collar.CollarFacts
import BoundaryLayers.Proofs.Expansion.Parameters.Cell
import BoundaryLayers.Proofs.Cell.Effective.Main

/-! The recursion of the expansion has a solution, and it is unique. Both are inductions on the order.
Expansion paper, Theorem 2.3, existence and uniqueness. -/

open MeasureTheory Set Filter Metric
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers.Solvable

variable {d m : ℕ} {Ω : SmoothDomain d} {col : Collar Ω} {A : Coeff d m} {χ : Corrector d m}
  {f g : TwoScale d m} {q : ℝ} {P : Patches d}

/-- The boundary values of the layer of order `j` on the piece `α`. -/
private def layerData (col : Collar Ω) (g : TwoScale d m) (P : Patches d) (K : ℕ → TwoScale d m)
    (α : Fin P.card) (j : ℕ) : Point d × Point d → Value m :=
  fun z => if j = P.birth α then
    P.weight α (col.foot z.1) • ((if j = 0 then g (col.foot z.1, z.2) else 0) - K j (col.foot z.1, z.2))
    else 0

/-- The invariant of the construction: all orders `j < n` are done, together with `K n`. -/
private structure Inv (col : Collar Ω) (A : Coeff d m) (χ : Corrector d m) (f g : TwoScale d m) (q : ℝ)
    (P : Patches d) (n : ℕ) (E : Fields d m P) : Prop where
  K0 : E.K 0 = 0
  layer : ∀ α, ∀ j < n, P.birth α ≤ j → Good col A q (P.support Ω α) (P.ref α) (P.scale α)
    (layerData col g P E.K α j) (previous (P.birth α) (E.Z α) j) (previous (P.birth α) (E.Q α) j)
    (E.W α j) (E.Z α j) (E.Q α j) (E.b α j)
  zero : ∀ j < n, ∀ x ∈ closure Ω.interior, average (fun y => E.c j (x, y)) = 0
  flux_eq : ∀ j < n, E.Pc j = cellFlux A (E.K j) (E.c j)
  cell_equation : ∀ j < n, ∀ x ∈ closure Ω.interior, ∀ y, ∑ i, fastD i (E.Pc j i) (x, y) =
    -(q ^ 4) • (∑ i, slowD i (previous 0 E.F j i) (x, y) + if j = 1 then f (x, y) else 0)
  bulk_smooth : ∀ j < n, SmoothNear (closure Ω.interior) (E.v j)
  bulk_equation : ∀ j < n, ∀ x ∈ Ω.interior,
    -∑ i, derivCoord i (fun x => act (effective A χ) (fun k => derivCoord k (E.v j) x) i +
        average fun y => E.Pc j i (x, y)) x =
      if j = 0 then average (fun y => f (x, y)) else 0
  bulk_trace : ∀ j < n, ∀ p ∈ Ω.boundary,
    E.v j p = ∑ α with P.birth α ≤ j, E.b α j (p, (q ^ 4)⁻¹ • p)
  next_cell : ∀ j < n, ∀ z, E.K (j + 1) z = (q ^ 4) • (E.c j z + firstCell χ (E.v j) z)
  next_flux : ∀ j < n, ∀ z i, E.F j i z = E.Pc j i z +
    act (A z.2) (fun k => derivCoord k (E.v j) z.1 + fastD k (firstCell χ (E.v j)) z) i
  nbhd : ∃ U : Set (Point d), IsOpen U ∧ closure Ω.interior ⊆ U ∧ (∀ j ≤ n, Nice U (E.K j)) ∧
    (∀ j < n, ∀ i, Nice U (E.F j i)) ∧ ∀ j < n, Nice U (E.c j)

private theorem Inv.isExpansion {n J : ℕ} {E : Fields d m P} (h : Inv col A χ f g q P n E) (hJ : J < n) :
    IsExpansion col A χ f g (q ^ 4) J P E := by
  obtain ⟨U, hU, hΩU, hK, -, hc⟩ := h.nbhd
  have lt : ∀ j ≤ J, j < n := fun j hj => hj.trans_lt hJ
  exact
    { layer := fun α j hj hb => (h.layer α j (lt j hj) hb).step
      cell_start := h.K0
      cell_smooth := fun j hj =>
        ⟨⟨U ×ˢ univ, hU.prod isOpen_univ, prod_mono hΩU Subset.rfl, (hc j (lt j hj)).smooth⟩,
          fun x hx => ⟨(hc j (lt j hj)).periodic x (hΩU hx), h.zero j (lt j hj) x hx⟩⟩
      cell_flux := fun j hj z i => by rw [h.flux_eq j (lt j hj)]; rfl
      cell_equation := fun j hj => h.cell_equation j (lt j hj)
      bulk_smooth := fun j hj => h.bulk_smooth j (lt j hj)
      bulk_equation := fun j hj => h.bulk_equation j (lt j hj)
      bulk_trace := fun j hj => h.bulk_trace j (lt j hj)
      next_cell := fun j hj => h.next_cell j (lt j hj)
      next_flux := fun j hj => h.next_flux j (lt j hj) }

private theorem previous_update {E : Type*} [Zero E] (l n j : ℕ) (hj : j ≤ n) (X : ℕ → E) (y : E) :
    previous l (Function.update X n y) j = previous l X j := by
  unfold previous
  split_ifs with h
  · rfl
  · exact Function.update_of_ne (by omega) _ _

private theorem boundary_nonempty (hd : 2 ≤ d) : Ω.boundary.Nonempty := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  refine nonempty_frontier_iff.2 ⟨Ω.nonempty, fun hu => ?_⟩
  have hb := Ω.bounded
  rw [hu] at hb
  exact NormedSpace.unbounded_univ ℝ (Point d) hb

private theorem one_le_H (hd : 2 ≤ d) {J σ : ℕ} {H : ℝ} {Hs : ℕ → ℝ} (hP : Admissible col q J H Hs σ P) :
    1 ≤ H := by
  obtain ⟨p, hp⟩ := boundary_nonempty (Ω := Ω) hd
  have h1 := hP.partition 0 (Nat.zero_le J) p hp
  obtain ⟨α, hα, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
  have hmem : α ∈ {α | P.birth α = 0 ∧ p ∈ P.support Ω α} :=
    ⟨(Finset.mem_filter.1 hα).2, subset_closure ⟨hp, hne⟩⟩
  have h2 : 0 < Set.ncard {α | P.birth α = 0 ∧ p ∈ P.support Ω α} :=
    (Set.ncard_pos (Set.toFinite _)).2 ⟨α, hmem⟩
  exact le_trans (by exact_mod_cast h2) (hP.overlap 0 (Nat.zero_le J) p)

private theorem frozenPiece (hd : 2 ≤ d) {J σ : ℕ} {H : ℝ} {Hs : ℕ → ℝ} (hq : q ∈ Ioc (0 : ℝ) 1)
    (hP : Admissible col q J H Hs σ P) (α : Fin P.card) :
    FrozenPiece Ω q H σ (P.support Ω α) (P.ref α) (P.scale α) := by
  have hH := one_le_H hd hP
  refine ⟨hq, ?_, isClosed_closure, hP.ref_unit α, hP.scale_mem α, hP.ref_close α, hP.gap α⟩
  exact closure_minimal (fun p hp => hp.1) isClosed_frontier

/-! ## Existence -/

variable {ell : ℝ}

private theorem exists_layer (hF : Expansion.LayerFirst.Stmt) (hN : Expansion.LayerNext.Stmt)
    (hU : Expansion.LayerUnique.Stmt) (hd : 2 ≤ d) (hE : Elliptic ell A) (hA : SmoothCoefficients A)
    (hg : SmoothDatum g) {J σ : ℕ} {H : ℝ} {Hs : ℕ → ℝ} (hq : q ∈ Ioc (0 : ℝ) 1)
    (hP : Admissible col q J H Hs σ P) {n : ℕ} {E : Fields d m P} (h : Inv col A χ f g q P n E)
    (α : Fin P.card) (hb : P.birth α ≤ n) :
    ∃ (W Z : LayerField d m) (Q : Fin d → LayerField d m) (b : Point d × Point d → Value m),
      Good col A q (P.support Ω α) (P.ref α) (P.scale α) (layerData col g P E.K α n)
        (previous (P.birth α) (E.Z α) n) (previous (P.birth α) (E.Q α) n) W Z Q b := by
  have hH := one_le_H hd hP
  have hfp := frozenPiece hd hq hP α
  have hM : ∀ k : ℕ, ∃ M₀ : ℝ, 0 ≤ M₀ ∧ CoefficientBound k M₀ A := Parameters.coefficient_bound A hA
  rcases hb.lt_or_eq with hlt | heq
  · have h0 : layerData col g P E.K α n = 0 := funext fun z => ite_eq_right (by omega)
    have h1 : previous (P.birth α) (E.Z α) n = E.Z α (n - 1) := ite_eq_right (by omega)
    have h2 : previous (P.birth α) (E.Q α) n = E.Q α (n - 1) := ite_eq_right (by omega)
    have hprev := h.layer α (n - 1) (by omega) (by omega)
    rw [h0, h1, h2]
    exact exists_next hN hU hd hE hA hM hH hfp hprev.rapidZ hprev.rapidQ hprev.bounds
  · have h1 : previous (P.birth α) (E.Z α) n = 0 := ite_eq_left heq.ge
    have h2 : previous (P.birth α) (E.Q α) n = 0 := ite_eq_left heq.ge
    obtain ⟨U, hUo, hΩU, hK, -, -⟩ := h.nbhd
    set G : TwoScale d m := fun z => (if n = 0 then g z else 0) - E.K n z with hG
    have hGs : ContDiffOn ℝ ∞ G (U ×ˢ univ) := by
      refine ContDiffOn.sub ?_ (hK n le_rfl).smooth
      split_ifs
      · exact hg.1.contDiffOn
      · exact contDiffOn_const
    have hGp : ∀ x ∈ U, Periodic fun y => G (x, y) := by
      intro x hx y c
      have h3 : g (x, y + lattice c) = g (x, y) := hg.2 x y c
      have h4 : E.K n (x, y + lattice c) = E.K n (x, y) := (hK n le_rfl).periodic x hx y c
      simp only [hG, h3, h4]
    have h0 : layerData col g P E.K α n = fun z => P.weight α (col.foot z.1) • G (col.foot z.1, z.2) := by
      funext z
      exact ite_eq_left heq.symm
    have ht := trace_field (col := col) (S := P.support Ω α) (hP.weight_smooth α)
      (fun p hp hne => subset_closure ⟨hp, hne⟩) hΩU hGs hGp
    rw [h0, h1, h2]
    exact exists_first hF hU hd hE hA hM hH hfp ht.1 (fun k => ht.2 k _)

/-- The source of the next cell problem has mean zero. -/
private theorem source_average (hFl : Expansion.FluxFacts.Stmt) (hd : 2 ≤ d) (hE : Elliptic ell A)
    (hA : SmoothCoefficients A) (hχ : IsCorrector A χ) (hf : SmoothDatum f) {n : ℕ} {E : Fields d m P}
    (h : Inv col A χ f g q P n E) {x : Point d} (hx : x ∈ closure Ω.interior) :
    average (fun y => (q ^ 4) • (∑ i, slowD i (previous 0 E.F n i) (x, y) + if n = 1 then f (x, y) else 0)) =
      0 := by
  rcases n with _ | n
  · have : ∀ y, ∑ i, slowD i (previous 0 E.F 0 i) (x, y) = 0 := by
      intro y
      refine Finset.sum_eq_zero fun i _ => ?_
      have : previous 0 E.F 0 i = fun _ => 0 := rfl
      simp [this, slowD]
    simp [this, average]
  obtain ⟨U, hUo, hΩU, -, hFn, -⟩ := h.nbhd
  have hprev : previous 0 E.F (n + 1) = E.F n := ite_eq_right (by omega)
  have hflux := (hFl Ω col ell A χ hd hE hA hχ f g (q ^ 4) n P E hf (h.isExpansion (Nat.lt_succ_self n))
    n le_rfl x hx).1
  have hS : Continuous fun y => ∑ i, slowD i (E.F n i) (x, y) :=
    continuous_finsetSum _ fun i _ =>
      (((hFn n (Nat.lt_succ_self n) i).slowD hUo i).slice hUo (hΩU hx)).continuous
  have hfs : Continuous fun y => if n + 1 = 1 then f (x, y) else 0 := by
    split_ifs
    · exact hf.1.continuous.comp (continuous_const.prodMk continuous_id)
    · exact continuous_const
  have h2 : average (fun y => if n + 1 = 1 then f (x, y) else 0) =
      if n = 0 then average (fun y => f (x, y)) else 0 := by
    rcases n with _ | n
    · simp
    · simp [average]
  rw [hprev]
  unfold average at hflux h2 ⊢
  rw [integral_smul, integral_add (integrable_cell hS) (integrable_cell hfs), hflux, h2]
  split_ifs <;> simp

private theorem exists_step (hF : Expansion.LayerFirst.Stmt) (hN : Expansion.LayerNext.Stmt)
    (hU : Expansion.LayerUnique.Stmt) (hFl : Expansion.FluxFacts.Stmt) (hD : Expansion.DomainSolve.Stmt)
    (hd : 2 ≤ d) (hE : Elliptic ell A) (hA : SmoothCoefficients A) (hχ : IsCorrector A χ)
    (hf : SmoothDatum f) (hg : SmoothDatum g) {J σ : ℕ} {H : ℝ} {Hs : ℕ → ℝ} (hq : q ∈ Ioc (0 : ℝ) 1)
    (hP : Admissible col q J H Hs σ P) {n : ℕ} {E : Fields d m P} (h : Inv col A χ f g q P n E) :
    ∃ E' : Fields d m P, Inv col A χ f g q P (n + 1) E' := by
  classical
  -- the layers
  have hlay : ∀ α, ∃ t : LayerField d m × LayerField d m × (Fin d → LayerField d m) ×
      (Point d × Point d → Value m), P.birth α ≤ n →
        Good col A q (P.support Ω α) (P.ref α) (P.scale α) (layerData col g P E.K α n)
          (previous (P.birth α) (E.Z α) n) (previous (P.birth α) (E.Q α) n) t.1 t.2.1 t.2.2.1 t.2.2.2 := by
    intro α
    by_cases hb : P.birth α ≤ n
    · obtain ⟨W, Z, Q, b, ht⟩ := exists_layer hF hN hU hd hE hA hg hq hP h α hb
      exact ⟨(W, Z, Q, b), fun _ => ht⟩
    · exact ⟨(0, 0, 0, 0), fun hb' => absurd hb' hb⟩
  choose t ht using hlay
  -- the cell problem
  obtain ⟨U, hUo, hΩU, hK, hFn, hc⟩ := h.nbhd
  set G : TwoScale d m := fun z => (q ^ 4) • (∑ i, slowD i (previous 0 E.F n i) z + if n = 1 then f z else 0)
    with hG
  have hprev : ∀ i, Nice U (previous 0 E.F n i) := by
    intro i
    by_cases hn : n ≤ 0
    · have : previous 0 E.F n = 0 := ite_eq_left hn
      rw [this]
      exact nice_zero U
    · have : previous 0 E.F n = E.F (n - 1) := ite_eq_right hn
      rw [this]
      exact hFn (n - 1) (by omega) i
  have hfn : Nice U (fun z => if n = 1 then f z else 0) := by
    split_ifs
    · exact ⟨hf.1.contDiffOn, fun x _ => hf.2 x⟩
    · exact nice_zero U
  have hGn : Nice U G :=
    ((nice_sum Finset.univ fun i _ => (hprev i).slowD hUo i).add hfn).smul _
  obtain ⟨c, hcn, hc0, hceq⟩ := exists_cell hd hE hA hUo (hK n le_rfl) hGn
  set Pc : Fin d → TwoScale d m := cellFlux A (E.K n) c with hPc
  have hPcn : ∀ i, Nice U (Pc i) := fun i => nice_cellFlux hUo hA (hK n le_rfl) hcn i
  -- the homogenized problem
  obtain ⟨χ₀, χs, Hom, hcells, -⟩ := CellHasCells.proof d m ell A hE hA
  obtain ⟨-, -, huniq, -, -, -, hHom, -, ell', -, hB, -⟩ := hcells
  rw [hHom, ← huniq χ hχ] at hB
  set S : Field d m := fun x => ∑ α with P.birth α ≤ n, (t α).2.2.2 (x, (q ^ 4)⁻¹ • x) with hS
  have hSs : ContDiffOn ℝ ∞ S col.region := by
    refine ContDiffOn.sum fun α hα => ?_
    obtain ⟨V, -, hsub, hs⟩ := (ht α (Finset.mem_filter.1 hα).2).trace.smooth
    exact (hs.mono hsub).comp (contDiff_id.prodMk (contDiff_id.const_smul _)).contDiffOn
      fun x hx => ⟨hx, mem_univ _⟩
  set src : Field d m := fun x => if n = 0 then average (fun y => f (x, y)) else 0 with hsrc
  have hsrcs : ContDiffOn ℝ ∞ src U := by
    simp only [hsrc]
    split_ifs
    · exact (contDiffOn_average isOpen_univ hf.1.contDiffOn).mono (subset_univ _)
    · exact contDiffOn_const
  obtain ⟨v, hv, hveq, hvtr⟩ := exists_bulk hD col hd hB hUo hΩU
    (fun i => contDiffOn_average hUo (hPcn i).smooth) hsrcs hSs
  obtain ⟨V, hVo, hΩV, hvs⟩ := id hv
  -- the new fields
  set U' : Set (Point d) := U ∩ V with hU'
  have hU'o : IsOpen U' := hUo.inter hVo
  have hvn : ∀ k, Nice U' (fun z : Point d × Point d => derivCoord k v z.1) := by
    intro k
    refine ⟨?_, fun _ _ _ _ => rfl⟩
    exact (((hvs.mono inter_subset_right).fderiv_of_isOpen hU'o (by simp)).clm_apply contDiffOn_const).comp
      contDiff_fst.contDiffOn fun z hz => hz.1
  have hfc : Nice U' (firstCell χ v) := by
    refine nice_sum Finset.univ fun k _ => nice_sum Finset.univ fun β _ => ⟨?_, fun x _ y e => ?_⟩
    · exact (contDiffOn_euclidean.mp (hvn k).smooth β).smul ((hχ k β).1.comp contDiff_snd).contDiffOn
    · have : χ k β (y + lattice e) = χ k β y := (hχ k β).2.1 y e
      simp only [this]
  set Knew : TwoScale d m := fun z => (q ^ 4) • (c z + firstCell χ v z) with hKnew
  set Fnew : Fin d → TwoScale d m := fun i z => Pc i z +
    act (A z.2) (fun k => derivCoord k v z.1 + fastD k (firstCell χ v) z) i with hFnew
  set E' : Fields d m P :=
    { W := fun α => Function.update (E.W α) n (t α).1
      Z := fun α => Function.update (E.Z α) n (t α).2.1
      Q := fun α => Function.update (E.Q α) n (t α).2.2.1
      b := fun α => Function.update (E.b α) n (t α).2.2.2
      K := Function.update E.K (n + 1) Knew
      c := Function.update E.c n c
      Pc := Function.update E.Pc n Pc
      F := Function.update E.F n Fnew
      v := Function.update E.v n v } with hE'
  have eK : ∀ j ≤ n, E'.K j = E.K j := fun j hj => Function.update_of_ne (by omega) _ _
  have eK1 : E'.K (n + 1) = Knew := Function.update_self _ _ _
  have ec : E'.c n = c := Function.update_self _ _ _
  have ePc : E'.Pc n = Pc := Function.update_self _ _ _
  have eF : E'.F n = Fnew := Function.update_self _ _ _
  have ev : E'.v n = v := Function.update_self _ _ _
  have ec' : ∀ j < n, E'.c j = E.c j := fun j hj => Function.update_of_ne hj.ne _ _
  have ePc' : ∀ j < n, E'.Pc j = E.Pc j := fun j hj => Function.update_of_ne hj.ne _ _
  have eF' : ∀ j < n, E'.F j = E.F j := fun j hj => Function.update_of_ne hj.ne _ _
  have ev' : ∀ j < n, E'.v j = E.v j := fun j hj => Function.update_of_ne hj.ne _ _
  have eprevF : ∀ j ≤ n, previous 0 E'.F j = previous 0 E.F j := fun j hj => previous_update 0 n j hj _ _
  have eb : ∀ α, E'.b α n = (t α).2.2.2 := fun α => Function.update_self _ _ _
  have eb' : ∀ α, ∀ j < n, E'.b α j = E.b α j := fun α j hj => Function.update_of_ne hj.ne _ _
  have split : ∀ j < n + 1, j < n ∨ j = n := fun j hj => by omega
  refine ⟨E', ?_⟩
  refine
    { K0 := by rw [eK 0 (Nat.zero_le n)]; exact h.K0
      layer := fun α j hj hb => ?_
      zero := fun j hj x hx => ?_
      flux_eq := fun j hj => ?_
      cell_equation := fun j hj x hx y => ?_
      bulk_smooth := fun j hj => ?_
      bulk_equation := fun j hj x hx => ?_
      bulk_trace := fun j hj p hp => ?_
      next_cell := fun j hj z => ?_
      next_flux := fun j hj z i => ?_
      nbhd := ⟨U', hU'o, subset_inter hΩU hΩV, fun j hj => ?_, fun j hj i => ?_, fun j hj => ?_⟩ }
  · have hjn : j ≤ n := by omega
    have e1 : layerData col g P E'.K α j = layerData col g P E.K α j := by
      unfold layerData
      rw [eK j hjn]
    have e2 : previous (P.birth α) (E'.Z α) j = previous (P.birth α) (E.Z α) j :=
      previous_update _ n j hjn _ _
    have e3 : previous (P.birth α) (E'.Q α) j = previous (P.birth α) (E.Q α) j :=
      previous_update _ n j hjn _ _
    rw [e1, e2, e3]
    rcases split j hj with hlt | rfl
    · have g1 : E'.W α j = E.W α j := Function.update_of_ne hlt.ne _ _
      have g2 : E'.Z α j = E.Z α j := Function.update_of_ne hlt.ne _ _
      have g3 : E'.Q α j = E.Q α j := Function.update_of_ne hlt.ne _ _
      rw [g1, g2, g3, eb' α j hlt]
      exact h.layer α j hlt hb
    · have g1 : E'.W α j = (t α).1 := Function.update_self _ _ _
      have g2 : E'.Z α j = (t α).2.1 := Function.update_self _ _ _
      have g3 : E'.Q α j = (t α).2.2.1 := Function.update_self _ _ _
      rw [g1, g2, g3, eb α]
      exact ht α hb
  · rcases split j hj with hlt | rfl
    · rw [ec' j hlt]
      exact h.zero j hlt x hx
    · rw [ec]
      exact hc0 x (hΩU hx)
  · rcases split j hj with hlt | rfl
    · rw [ePc' j hlt, eK j hlt.le, ec' j hlt]
      exact h.flux_eq j hlt
    · rw [ePc, eK j le_rfl, ec]
  · rcases split j hj with hlt | rfl
    · rw [ePc' j hlt, eprevF j hlt.le]
      exact h.cell_equation j hlt x hx y
    · rw [ePc, eprevF j le_rfl, hPc, hceq x (hΩU hx) (source_average hFl hd hE hA hχ hf h hx) y, neg_smul]
  · rcases split j hj with hlt | rfl
    · rw [ev' j hlt]
      exact h.bulk_smooth j hlt
    · rw [ev]
      exact hv
  · rcases split j hj with hlt | rfl
    · rw [ev' j hlt, ePc' j hlt]
      exact h.bulk_equation j hlt x hx
    · rw [ev, ePc]
      exact hveq x hx
  · rcases split j hj with hlt | rfl
    · rw [ev' j hlt, h.bulk_trace j hlt p hp]
      exact Finset.sum_congr rfl fun α _ => by rw [eb' α j hlt]
    · rw [ev, hvtr p hp]
      exact Finset.sum_congr rfl fun α _ => by rw [eb α]
  · rcases split j hj with hlt | rfl
    · rw [eK (j + 1) hlt, ec' j hlt, ev' j hlt]
      exact h.next_cell j hlt z
    · rw [eK1, ec, ev]
  · rcases split j hj with hlt | rfl
    · rw [eF' j hlt, ePc' j hlt, ev' j hlt]
      exact h.next_flux j hlt z i
    · rw [eF, ePc, ev]
  · rcases (show j ≤ n ∨ j = n + 1 by omega) with hle | rfl
    · rw [eK j hle]
      exact (hK j hle).mono inter_subset_left
    · rw [eK1]
      exact ((hcn.mono inter_subset_left).add hfc).smul _
  · rcases split j hj with hlt | rfl
    · rw [eF' j hlt]
      exact (hFn j hlt i).mono inter_subset_left
    · rw [eF]
      exact ((hPcn i).mono inter_subset_left).add
        (nice_act hA (fun k => (hvn k).add (hfc.fastD hU'o k)) i)
  · rcases split j hj with hlt | rfl
    · rw [ec' j hlt]
      exact (hc j hlt).mono inter_subset_left
    · rw [ec]
      exact hcn.mono inter_subset_left

private theorem exists_inv (hF : Expansion.LayerFirst.Stmt) (hN : Expansion.LayerNext.Stmt)
    (hU : Expansion.LayerUnique.Stmt) (hFl : Expansion.FluxFacts.Stmt) (hD : Expansion.DomainSolve.Stmt)
    (hd : 2 ≤ d) (hE : Elliptic ell A) (hA : SmoothCoefficients A) (hχ : IsCorrector A χ)
    (hf : SmoothDatum f) (hg : SmoothDatum g) {J σ : ℕ} {H : ℝ} {Hs : ℕ → ℝ} (hq : q ∈ Ioc (0 : ℝ) 1)
    (hP : Admissible col q J H Hs σ P) (n : ℕ) : ∃ E : Fields d m P, Inv col A χ f g q P n E := by
  induction n with
  | zero =>
    refine ⟨⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
      fun _ => 0, fun _ => 0⟩, ?_⟩
    refine
      { K0 := rfl
        layer := fun _ _ hj => absurd hj (Nat.not_lt_zero _)
        zero := fun _ hj => absurd hj (Nat.not_lt_zero _)
        flux_eq := fun _ hj => absurd hj (Nat.not_lt_zero _)
        cell_equation := fun _ hj => absurd hj (Nat.not_lt_zero _)
        bulk_smooth := fun _ hj => absurd hj (Nat.not_lt_zero _)
        bulk_equation := fun _ hj => absurd hj (Nat.not_lt_zero _)
        bulk_trace := fun _ hj => absurd hj (Nat.not_lt_zero _)
        next_cell := fun _ hj => absurd hj (Nat.not_lt_zero _)
        next_flux := fun _ hj => absurd hj (Nat.not_lt_zero _)
        nbhd := ⟨univ, isOpen_univ, subset_univ _, fun _ _ => nice_zero _,
          fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ hj => absurd hj (Nat.not_lt_zero _)⟩ }
  | succ n ih =>
    obtain ⟨E, hEn⟩ := ih
    exact exists_step hF hN hU hFl hD hd hE hA hχ hf hg hq hP hEn

end BoundaryLayers.Solvable

namespace BoundaryLayers

/-- The recursion is solvable and its solution is unique. Expansion paper, Theorem 2.3. -/
public theorem Expansion.Solvable.of_inputs (hF : Expansion.LayerFirst.Stmt) (hN : Expansion.LayerNext.Stmt)
    (hU : Expansion.LayerUnique.Stmt) (hFl : Expansion.FluxFacts.Stmt) (hD : Expansion.DomainSolve.Stmt) :
    Expansion.Solvable.Stmt := by
  intro d m Ω col ell A χ hd hE hA hχ J H Hs σ ε hε P hP f g hf hg
  set q : ℝ := ε ^ (1 / 4 : ℝ) with hqdef
  have hq4 : q ^ 4 = ε := by
    rw [hqdef, one_div]
    exact Real.rpow_inv_natCast_pow hε.1.le (by norm_num : (4 : ℕ) ≠ 0)
  have hq : q ∈ Ioc (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hε.1 _, Real.rpow_le_one hε.1.le hε.2.le (by norm_num)⟩
  obtain ⟨E, h⟩ := Solvable.exists_inv hF hN hU hFl hD hd hE hA hχ hf hg hq hP (J + 1)
  have hex := h.isExpansion (Nat.lt_succ_self J)
  rw [hq4] at hex
  have smooth : ∀ j ≤ J, ∀ α, P.birth α ≤ j →
      SmoothNear (layerSet col) (E.Z α j) ∧ (∀ i, SmoothNear (layerSet col) (E.Q α j i)) ∧
      SmoothNear (col.region ×ˢ univ) (E.b α j) ∧
      ∀ i M : ℕ, ∃ B : ℝ, ∀ z ∈ layerSet col, ‖iteratedFDeriv ℝ i (E.Z α j) z‖ ≤ B * ((1 + z.2.2) ^ M)⁻¹ := by
    intro j hj α hb
    have hg := h.layer α j (by omega) hb
    refine ⟨hg.rapidZ.1.smooth, fun i => (hg.rapidQ i).1.smooth, hg.trace.smooth, fun i M => ?_⟩
    obtain ⟨B, hB⟩ := hg.rapidZ.2 i M
    exact ⟨B, fun z hz => hB i le_rfl z hz⟩
  refine ⟨E, hex, smooth, fun E' h' j hj => ?_⟩
  obtain ⟨U, hUo, hΩU, hK, -, -⟩ := h.nbhd
  obtain ⟨eK, ev, eKn, eZ, eWb⟩ := Solvable.unique_fields hU hD hd hE hA hχ hP.ref_unit hex h' hUo hΩU
    (fun i hi => hK i (by omega))
    (fun α i hi hb => (h.layer α i (by omega) hb).rapidZ.1.smooth)
    (fun α i hi hb => (h.layer α i (by omega) hb).trace.smooth) j hj
  refine ⟨fun x hx => ?_, ev, eKn, eWb⟩
  have h1 := eK (show (x, ε⁻¹ • x) ∈ closure Ω.interior ×ˢ univ from ⟨hx, mem_univ _⟩)
  have h2 := eKn (show (x, ε⁻¹ • x) ∈ closure Ω.interior ×ˢ univ from ⟨hx, mem_univ _⟩)
  have h3 : col.ζ (Ω.dist x) • ∑ α with P.birth α ≤ j, E'.Z α j (col.foot x, ε⁻¹ • x, Ω.dist x / ε) =
      col.ζ (Ω.dist x) • ∑ α with P.birth α ≤ j, E.Z α j (col.foot x, ε⁻¹ • x, Ω.dist x / ε) := by
    by_cases hz : col.ζ (Ω.dist x) = 0
    · rw [hz, zero_smul, zero_smul]
    have hdist : 0 ≤ Ω.dist x := infDist_nonneg
    have hlt : Ω.dist x < col.radius := by
      by_contra hc
      exact hz (col.ζ_spec.2 _ (by rw [abs_of_nonneg hdist]; linarith [col.radius_pos, not_lt.1 hc]))
    have hxr : x ∈ col.region :=
      (mem_thickening_iff_infDist_lt (Solvable.boundary_nonempty hd)).2 hlt
    have hfoot : col.foot x ∈ col.region := self_subset_thickening col.radius_pos _
      (col.foot_mem_boundary (thickening_mono (by linarith [col.radius_pos]) _ hxr))
    congr 1
    refine Finset.sum_congr rfl fun α hα => ?_
    exact eZ α (Finset.mem_filter.1 hα).2
      (show (col.foot x, ε⁻¹ • x, Ω.dist x / ε) ∈ layerSet col from ⟨hfoot, div_nonneg hdist hε.1.le⟩)
  unfold term
  dsimp only
  rw [ev hx, h1, h2, h3]

end BoundaryLayers
