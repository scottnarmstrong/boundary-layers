/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Expansion.Domain
public import BoundaryLayers.Statements.Expansion.Layers
public import BoundaryLayers.Proofs.Expansion.Solvable.Interior
import BoundaryLayers.Proofs.Expansion.JetCalculus.Derivative
import BoundaryLayers.Proofs.Expansion.JetCalculus.Product
import BoundaryLayers.Proofs.Expansion.Collar.CollarFacts
import BoundaryLayers.Proofs.Cell.Effective.Main

/-! Two solutions of the recursion agree where their functions live, by induction on the order.
Expansion paper, Theorem 2.3, uniqueness. -/

open MeasureTheory Set Filter Metric
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers.Solvable

variable {d m : ℕ} {Ω : SmoothDomain d} {col : Collar Ω} {A : Coeff d m} {χ : Corrector d m}
  {f g : TwoScale d m} {ε : ℝ} {J : ℕ} {P : Patches d}

/-- The closed domain times all phases. -/
private abbrev slab (Ω : SmoothDomain d) : Set (Point d × Point d) := closure Ω.interior ×ˢ univ

private theorem slab_subset : slab Ω ⊆ closure (interior (slab Ω)) := by
  have hΩ := Collar.isOpen_domain Ω
  rw [slab, interior_prod_eq, interior_univ, closure_prod_eq, closure_univ]
  exact prod_mono (closure_mono (interior_maximal subset_closure hΩ)) Subset.rfl

private theorem domain_subset : closure Ω.interior ⊆ closure (interior (closure Ω.interior)) :=
  closure_mono (interior_maximal subset_closure (Collar.isOpen_domain Ω))

private theorem fderiv_eqOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {S : Set E} {u v : E → F} (su : SmoothNear S u) (sv : SmoothNear S v) (h : EqOn u v S)
    (hS : S ⊆ closure (interior S)) : EqOn (fderiv ℝ u) (fderiv ℝ v) S := by
  intro z hz
  have h1 := JetBound.iteratedFDeriv_eqOn_of_eqOn su sv h hS 1 hz
  refine ContinuousLinearMap.ext fun w => ?_
  have := congrArg (fun L => L fun _ => w) h1
  simpa only [iteratedFDeriv_one_apply] using this

/-! ## Smoothness near the closed domain of the fields of an arbitrary solution -/

private theorem smoothNear_add {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {S : Set E} {u v : E → F} (su : SmoothNear S u) (sv : SmoothNear S v) :
    SmoothNear S (fun z => u z + v z) := by
  obtain ⟨U, hU, hSU, hu⟩ := su
  obtain ⟨V, hV, hSV, hv⟩ := sv
  exact ⟨U ∩ V, hU.inter hV, subset_inter hSU hSV, (hu.mono inter_subset_left).add (hv.mono inter_subset_right)⟩

private theorem smoothNear_fst {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : Point d → F}
    (su : SmoothNear (closure Ω.interior) u) : SmoothNear (slab Ω) (fun z => u z.1) := by
  obtain ⟨U, hU, hSU, hu⟩ := su
  exact ⟨U ×ˢ univ, hU.prod isOpen_univ, prod_mono hSU Subset.rfl,
    hu.comp contDiff_fst.contDiffOn fun z hz => hz.1⟩

private theorem smoothNear_act (hA : SmoothCoefficients A) {S : Set (Point d × Point d)}
    {G : Fin d → TwoScale d m} (hG : ∀ k, SmoothNear S (G k)) (i : Fin d) :
    SmoothNear S (fun z => act (A z.2) (fun k => G k z) i) := by
  choose V hV hSV hs using hG
  refine ⟨⋂ k, V k, isOpen_iInter_of_finite hV, subset_iInter hSV, contDiffOn_euclidean.mpr fun α => ?_⟩
  change ContDiffOn ℝ ∞ (fun z => ∑ j, ∑ β, A z.2 i j α β * G j z β) (⋂ k, V k)
  refine ContDiffOn.sum fun j _ => ContDiffOn.sum fun β _ => ?_
  exact ((hA.2 i j α β).comp contDiff_snd).contDiffOn.mul
    (contDiffOn_euclidean.mp ((hs j).mono (iInter_subset V j)) β)

private theorem smoothNear_firstCell (hχ : IsCorrector A χ) {v : Field d m}
    (hv : SmoothNear (closure Ω.interior) v) : SmoothNear (slab Ω) (firstCell χ v) := by
  obtain ⟨V, hV, hsub, hs⟩ := hv
  refine ⟨V ×ˢ univ, hV.prod isOpen_univ, prod_mono hsub Subset.rfl, ?_⟩
  refine ContDiffOn.sum fun k _ => ContDiffOn.sum fun β _ => ?_
  refine ContDiffOn.smul (contDiffOn_euclidean.mp ?_ β) ((hχ k β).1.comp
    (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : Point d × Point d → Point d))).contDiffOn
  exact ((hs.fderiv_of_isOpen hV (by simp)).clm_apply contDiffOn_const).comp contDiff_fst.contDiffOn
    fun z hz => hz.1

private theorem smooth_fields (hA : SmoothCoefficients A) (hχ : IsCorrector A χ) {E : Fields d m P}
    (h : IsExpansion col A χ f g ε J P E) :
    (∀ j ≤ J, SmoothNear (slab Ω) (E.K j)) ∧ (∀ j ≤ J, SmoothNear (slab Ω) (E.K (j + 1))) ∧
      (∀ j ≤ J, ∀ i, SmoothNear (slab Ω) (E.Pc j i)) ∧ ∀ j ≤ J, ∀ i, SmoothNear (slab Ω) (E.F j i) := by
  have hnext : ∀ j ≤ J, SmoothNear (slab Ω) (E.K (j + 1)) := by
    intro j hj
    have he : E.K (j + 1) = fun z => ε • (E.c j z + firstCell χ (E.v j) z) := funext (h.next_cell j hj)
    obtain ⟨V, hV, hsub, hs⟩ := smoothNear_add (h.cell_smooth j hj).1
      (smoothNear_firstCell hχ (h.bulk_smooth j hj))
    rw [he]
    exact ⟨V, hV, hsub, hs.const_smul ε⟩
  have hK : ∀ j ≤ J, SmoothNear (slab Ω) (E.K j) := by
    intro j hj
    rcases j with _ | j
    · rw [h.cell_start]
      exact ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
    · exact hnext j (by omega)
  have hPc : ∀ j ≤ J, ∀ i, SmoothNear (slab Ω) (E.Pc j i) := by
    intro j hj i
    have he : E.Pc j i = cellFlux A (E.K j) (E.c j) i := funext fun z => h.cell_flux j hj z i
    rw [he]
    exact smoothNear_act hA (fun k => smoothNear_add ((hK j hj).fderiv_apply _)
      ((h.cell_smooth j hj).1.fderiv_apply _)) i
  refine ⟨hK, hnext, hPc, fun j hj i => ?_⟩
  have he : E.F j i = fun z => E.Pc j i z +
      act (A z.2) (fun k => derivCoord k (E.v j) z.1 + fastD k (firstCell χ (E.v j)) z) i :=
    funext fun z => h.next_flux j hj z i
  rw [he]
  refine smoothNear_add (hPc j hj i) (smoothNear_act hA (fun k => smoothNear_add ?_ ?_) i)
  · exact smoothNear_fst (u := derivCoord k (E.v j)) ((h.bulk_smooth j hj).fderiv_apply _)
  · exact (smoothNear_firstCell hχ (h.bulk_smooth j hj)).fderiv_apply _

/-! ## The induction -/

/-- The functions of order `j` of the two solutions agree. -/
private structure Same (col : Collar Ω) (ε : ℝ) (P : Patches d) (E E' : Fields d m P) (j : ℕ) : Prop where
  W : ∀ α, P.birth α ≤ j → EqOn (E'.W α j) (E.W α j) (layerSet col)
  Z : ∀ α, P.birth α ≤ j → EqOn (E'.Z α j) (E.Z α j) (layerSet col)
  Zs : ∀ α, P.birth α ≤ j → SmoothNear (layerSet col) (E'.Z α j)
  Q : ∀ α, P.birth α ≤ j → ∀ i, EqOn (E'.Q α j i) (E.Q α j i) (layerSet col)
  b : ∀ α, P.birth α ≤ j → EqOn (E'.b α j) (E.b α j) (col.region ×ˢ univ)
  v : EqOn (E'.v j) (E.v j) (closure Ω.interior)
  K : EqOn (E'.K (j + 1)) (E.K (j + 1)) (slab Ω)
  F : ∀ i, EqOn (E'.F j i) (E.F j i) (slab Ω)

public theorem unique_fields (hLU : Expansion.LayerUnique.Stmt) (hD : Expansion.DomainSolve.Stmt)
    {ell : ℝ} (hd : 2 ≤ d) (hE : Elliptic ell A) (hA : SmoothCoefficients A) (hχ : IsCorrector A χ)
    (hν : ∀ α, ‖P.ref α‖ = 1) {E E' : Fields d m P} (h : IsExpansion col A χ f g ε J P E)
    (h' : IsExpansion col A χ f g ε J P E') {U : Set (Point d)} (hU : IsOpen U) (hΩU : closure Ω.interior ⊆ U)
    (hKn : ∀ j ≤ J, Nice U (E.K j))
    (hZ : ∀ α, ∀ j ≤ J, P.birth α ≤ j → SmoothNear (layerSet col) (E.Z α j))
    (hb : ∀ α, ∀ j ≤ J, P.birth α ≤ j → SmoothNear (col.region ×ˢ univ) (E.b α j)) :
    ∀ j ≤ J, EqOn (E'.K j) (E.K j) (closure Ω.interior ×ˢ univ) ∧ EqOn (E'.v j) (E.v j) (closure Ω.interior) ∧
      EqOn (E'.K (j + 1)) (E.K (j + 1)) (closure Ω.interior ×ˢ univ) ∧
      (∀ α, P.birth α ≤ j → EqOn (E'.Z α j) (E.Z α j) (layerSet col)) ∧
      ∀ α, P.birth α ≤ j → EqOn (E'.W α j) (E.W α j) (layerSet col) ∧
        EqOn (E'.b α j) (E.b α j) (col.region ×ˢ univ) := by
  obtain ⟨χ₀, χs, Hom, hcells, -⟩ := CellHasCells.proof d m ell A hE hA
  obtain ⟨-, -, huniq, -, -, -, hHom, -, ell', -, hB, -⟩ := hcells
  rw [hHom, ← huniq χ hχ] at hB
  obtain ⟨sK, sKn, sPc, sF⟩ := smooth_fields hA hχ h
  obtain ⟨sK', sKn', sPc', sF'⟩ := smooth_fields hA hχ h'
  have hΩ := Collar.isOpen_domain Ω
  have hbdU : Ω.boundary ⊆ closure Ω.interior := frontier_subset_closure
  -- the slow variable of the layers
  have hfootmem : ∀ p ∈ col.region, col.foot p ∈ closure Ω.interior := fun p hp =>
    hbdU (col.foot_mem_boundary (thickening_mono (by linarith [col.radius_pos]) _ hp))
  -- `K j` agrees once order `j - 1` does
  have hKj : ∀ j ≤ J, (∀ i < j, Same col ε P E E' i) → EqOn (E'.K j) (E.K j) (slab Ω) := by
    intro j _ ih
    rcases j with _ | j
    · rw [h.cell_start, h'.cell_start]
      exact fun _ _ => rfl
    · exact (ih j (Nat.lt_succ_self j)).K
  have main : ∀ j ≤ J, Same col ε P E E' j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      have ih' : ∀ i < j, Same col ε P E E' i := fun i hi => ih i hi (hi.le.trans hj)
      have hK := hKj j hj ih'
      -- the layers
      have hlay : ∀ α, P.birth α ≤ j → EqOn (E'.W α j) (E.W α j) (layerSet col) ∧
          EqOn (E'.Z α j) (E.Z α j) (layerSet col) ∧
          (∀ i, EqOn (E'.Q α j i) (E.Q α j i) (layerSet col)) ∧
          EqOn (E'.b α j) (E.b α j) (col.region ×ˢ univ) := by
        intro α hα
        have hZ0 : SmoothNear (layerSet col) (previous (P.birth α) (E.Z α) j) ∧
            SmoothNear (layerSet col) (previous (P.birth α) (E'.Z α) j) ∧
            EqOn (previous (P.birth α) (E.Z α) j) (previous (P.birth α) (E'.Z α) j) (layerSet col) ∧
            ∀ i, EqOn (previous (P.birth α) (E.Q α) j i) (previous (P.birth α) (E'.Q α) j i)
              (layerSet col) := by
          by_cases hjb : j ≤ P.birth α
          · simp only [previous, ite_eq_left hjb]
            have s0 : SmoothNear (layerSet col) (0 : LayerField d m) :=
              ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
            exact ⟨s0, s0, fun _ _ => rfl, fun _ _ _ => rfl⟩
          · have hbj : P.birth α ≤ j - 1 := by omega
            have S := ih' (j - 1) (by omega)
            simp only [previous, ite_eq_right hjb]
            exact ⟨hZ α (j - 1) (by omega) hbj, S.Zs α hbj, (S.Z α hbj).symm, fun i => (S.Q α hbj i).symm⟩
        have hdata : EqOn (fun z : Point d × Point d => if j = P.birth α then
              P.weight α (col.foot z.1) • ((if j = 0 then g (col.foot z.1, z.2) else 0) - E.K j (col.foot z.1, z.2))
              else 0)
            (fun z : Point d × Point d => if j = P.birth α then
              P.weight α (col.foot z.1) • ((if j = 0 then g (col.foot z.1, z.2) else 0) - E'.K j (col.foot z.1, z.2))
              else 0) (col.region ×ˢ univ) := by
          intro z hz
          have := hK (show (col.foot z.1, z.2) ∈ slab Ω from ⟨hfootmem _ hz.1, mem_univ _⟩)
          simp only [this]
        obtain ⟨eW, eZ, eQ, eb⟩ := hLU Ω col ell A hd hE hA ε (P.ref α) (hν α) _ _ _ _ _ _ _ _ _ _ _ _ _ _
          hdata hZ0.1 hZ0.2.1 hZ0.2.2.1 hZ0.2.2.2 (h.layer α j hj hα) (h'.layer α j hj hα)
        exact ⟨eW.symm, eZ.symm, fun i => (eQ i).symm, eb.symm⟩
      -- the remainder of the second solution is smooth
      have hZs : ∀ α, P.birth α ≤ j → SmoothNear (layerSet col) (E'.Z α j) := by
        intro α hα
        obtain ⟨V, hV, hVs, hW⟩ := (h'.layer α j hj hα).smooth
        obtain ⟨Vb, hVb, hbs, hbsm⟩ := hb α j hj hα
        have hro : IsOpen col.region := isOpen_thickening
        set φ : Point d × Point d × ℝ → Point d × Point d := fun z => (z.1, z.2.1 + z.2.2 • P.ref α) with hφ
        have hφs : ContDiff ℝ ∞ φ := contDiff_fst.prodMk
          (contDiff_snd.fst.add (contDiff_snd.snd.smul contDiff_const))
        set O : Set (Point d × Point d × ℝ) := V ∩ ({z | z.1 ∈ col.region} ∩ φ ⁻¹' Vb) with hO
        refine ⟨O, hV.inter ((hro.preimage continuous_fst).inter (hVb.preimage hφs.continuous)),
          fun z hz => ⟨hVs hz, hz.1, hbs ⟨hz.1, mem_univ _⟩⟩, ?_⟩
        refine ((hW.mono inter_subset_left).sub
          (hbsm.comp hφs.contDiffOn fun z hz => hz.2.2)).congr fun z hz => ?_
        have h1 := (h'.layer α j hj hα).remainder z.1 z.2.1 z.2.2
        have h2 := (hlay α hα).2.2.2 (show φ z ∈ col.region ×ˢ (univ : Set (Point d)) from ⟨hz.2.1, mem_univ _⟩)
        change E'.Z α j z = E'.W α j z - E.b α j (φ z)
        rw [← h2]
        exact h1
      -- the cell functions
      have hKs : SmoothNear (slab Ω) (E.K j) := sK j hj
      have hslow : ∀ k, ∀ z ∈ slab Ω, slowD k (E'.K j) z = slowD k (E.K j) z := by
        intro k z hz
        unfold slowD
        rw [fderiv_eqOn (sK' j hj) hKs hK slab_subset hz]
      have hceq : EqOn (E'.c j) (E.c j) (slab Ω) := by
        rintro ⟨x, y⟩ ⟨hx, -⟩
        obtain ⟨V, hV, hsub, hcs⟩ := (h.cell_smooth j hj).1
        obtain ⟨V', hV', hsub', hcs'⟩ := (h'.cell_smooth j hj).1
        have hmem : ∀ y, (x, y) ∈ V ∩ V' := fun y => ⟨hsub ⟨hx, mem_univ _⟩, hsub' ⟨hx, mem_univ _⟩⟩
        refine cell_unique (K := E.K j) (c := E.c j) (c' := E'.c j) hE hA hU (hKn j hj) (hΩU hx) (hV.inter hV')
          hmem (hcs.mono inter_subset_left) (hcs'.mono inter_subset_right) ((h.cell_smooth j hj).2 x hx).1
          ((h'.cell_smooth j hj).2 x hx).1 ((h.cell_smooth j hj).2 x hx).2 ((h'.cell_smooth j hj).2 x hx).2
          (fun y => ?_) y
        have e1 := h.cell_equation j hj x hx y
        have e2 := h'.cell_equation j hj x hx y
        have eP : E.Pc j = cellFlux A (E.K j) (E.c j) := funext fun i => funext fun z => h.cell_flux j hj z i
        have eprev : ∑ i, slowD i (previous 0 E'.F j i) (x, y) = ∑ i, slowD i (previous 0 E.F j i) (x, y) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hj0 : j ≤ 0
          · simp only [previous, ite_eq_left hj0]
          · simp only [previous, ite_eq_right hj0]
            unfold slowD
            rw [fderiv_eqOn (sF' (j - 1) (by omega) i) (sF (j - 1) (by omega) i)
              ((ih' (j - 1) (by omega)).F i) slab_subset (show (x, y) ∈ slab Ω from ⟨hx, mem_univ _⟩)]
        rw [eprev, ← e1, eP] at e2
        refine Eq.trans ?_ e2
        refine Finset.sum_congr rfl fun i _ => ?_
        -- the two fluxes have the same slice at `x`
        have hsl : (fun y => cellFlux A (E.K j) (E'.c j) i (x, y)) = fun y => E'.Pc j i (x, y) := by
          funext y'
          rw [h'.cell_flux j hj]
          simp only [cellFlux, hslow _ (x, y') ⟨hx, mem_univ _⟩]
        have hd1 : DifferentiableAt ℝ (cellFlux A (E.K j) (E'.c j) i) (x, y) := by
          have : SmoothNear (slab Ω) (cellFlux A (E.K j) (E'.c j) i) :=
            smoothNear_act hA (fun k => smoothNear_add (hKs.fderiv_apply _)
              ((h'.cell_smooth j hj).1.fderiv_apply _)) i
          exact (this.contDiffAt_infty (show (x, y) ∈ slab Ω from ⟨hx, mem_univ _⟩)).differentiableAt (by simp)
        have hd2 : DifferentiableAt ℝ (E'.Pc j i) (x, y) :=
          ((sPc' j hj i).contDiffAt_infty (show (x, y) ∈ slab Ω from ⟨hx, mem_univ _⟩)).differentiableAt (by simp)
        rw [fastD_eq hd1, fastD_eq hd2, hsl]
      have hPc : ∀ i, EqOn (E'.Pc j i) (E.Pc j i) (slab Ω) := by
        intro i z hz
        rw [h'.cell_flux j hj, h.cell_flux j hj]
        have : ∀ k, fastD k (E'.c j) z = fastD k (E.c j) z := by
          intro k
          unfold fastD
          rw [fderiv_eqOn (h'.cell_smooth j hj).1 (h.cell_smooth j hj).1 hceq slab_subset hz]
        simp only [hslow _ z hz, this]
      -- the homogenized function
      have hv : EqOn (E'.v j) (E.v j) (closure Ω.interior) := by
        have hsub : Ω.interior ×ˢ (univ : Set (Point d)) ⊆ slab Ω := prod_mono subset_closure Subset.rfl
        have ha : ∀ i, ContDiffOn ℝ ∞ (fun x => average fun y => E.Pc j i (x, y)) Ω.interior := by
          intro i
          obtain ⟨V, -, hsV, hs⟩ := sPc j hj i
          exact contDiffOn_average hΩ (hs.mono (hsub.trans hsV))
        have haa : ∀ i, EqOn (fun x => average fun y => E'.Pc j i (x, y))
            (fun x => average fun y => E.Pc j i (x, y)) Ω.interior := by
          intro i x hx
          have : (fun y => E'.Pc j i (x, y)) = fun y => E.Pc j i (x, y) :=
            funext fun y => hPc i (hsub ⟨hx, mem_univ _⟩)
          simp only [this]
        refine bulk_unique hD hd hB ha haa (h.bulk_smooth j hj) (h'.bulk_smooth j hj)
          (h.bulk_equation j hj) (h'.bulk_equation j hj) fun p hp => ?_
        rw [h'.bulk_trace j hj p hp, h.bulk_trace j hj p hp]
        refine Finset.sum_congr rfl fun α hα => ?_
        exact (hlay α (Finset.mem_filter.1 hα).2).2.2.2
          ⟨self_subset_thickening col.radius_pos _ hp, mem_univ _⟩
      have hvd : ∀ k, ∀ x ∈ closure Ω.interior, derivCoord k (E'.v j) x = derivCoord k (E.v j) x := by
        intro k x hx
        unfold derivCoord
        rw [fderiv_eqOn (h'.bulk_smooth j hj) (h.bulk_smooth j hj) hv domain_subset hx]
      have hfc : EqOn (firstCell χ (E'.v j)) (firstCell χ (E.v j)) (slab Ω) := by
        intro z hz
        simp only [firstCell, hvd _ z.1 hz.1]
      have hfcd : ∀ k, ∀ z ∈ slab Ω, fastD k (firstCell χ (E'.v j)) z = fastD k (firstCell χ (E.v j)) z := by
        intro k z hz
        unfold fastD
        rw [fderiv_eqOn (smoothNear_firstCell hχ (h'.bulk_smooth j hj))
          (smoothNear_firstCell hχ (h.bulk_smooth j hj)) hfc slab_subset hz]
      refine
        { W := fun α hα => (hlay α hα).1
          Z := fun α hα => (hlay α hα).2.1
          Zs := hZs
          Q := fun α hα => (hlay α hα).2.2.1
          b := fun α hα => (hlay α hα).2.2.2
          v := hv
          K := fun z hz => ?_
          F := fun i z hz => ?_ }
      · rw [h'.next_cell j hj, h.next_cell j hj, hceq hz, hfc hz]
      · rw [h'.next_flux j hj, h.next_flux j hj, hPc i hz]
        simp only [hvd _ z.1 hz.1, hfcd _ z hz]
  intro j hj
  have S := main j hj
  exact ⟨hKj j hj fun i hi => main i (hi.le.trans hj), S.v, S.K, S.Z, fun α hα => ⟨S.W α hα, S.b α hα⟩⟩

end BoundaryLayers.Solvable
