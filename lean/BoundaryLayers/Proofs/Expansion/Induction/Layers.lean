/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Expansion.Induction
public import BoundaryLayers.Statements.Expansion.Layers
public import BoundaryLayers.Proofs.Expansion.JetCalculus.Product
public import BoundaryLayers.Proofs.Expansion.JetCalculus.Conversion
import BoundaryLayers.Proofs.Expansion.Induction.LayerData
import BoundaryLayers.Proofs.Expansion.Induction.Transfer

/-! The layers of one order on every piece: the column of Proposition 6.1 starts with the boundary values of the
recursion, and uniqueness identifies its functions with those of the given recursion. Expansion paper, proof of
Proposition 7.1, Step 1. -/

open MeasureTheory Set Filter Metric
open scoped BigOperators ContDiff Topology Nat

noncomputable section

namespace BoundaryLayers.Induction

variable {d m : ℕ} {Ω : SmoothDomain d} {col : Collar Ω}

/-! ## The boundary values of the first layer -/

/-- The boundary values of the layer of order `l` on a piece born at the order `l`. -/
private def startData (col : Collar Ω) (g : TwoScale d m) {P : Patches d} (E : Fields d m P) (α : Fin P.card)
    (l : ℕ) : Point d × Point d → Value m := fun z =>
  P.weight α (col.foot z.1) • ((if l = 0 then g (col.foot z.1, z.2) else 0) - E.K l (col.foot z.1, z.2))

private theorem periodic_K_closure {A : Coeff d m} {χ : Corrector d m} {f g : TwoScale d m} {ε : ℝ} {J : ℕ}
    {P : Patches d} {E : Fields d m P} (hχ : IsCorrector A χ) (hE : IsExpansion col A χ f g ε J P E) {n : ℕ}
    (hn : n ≤ J) {x : Point d} (hx : x ∈ closure Ω.interior) : Periodic fun y => E.K n (x, y) := by
  intro y c
  change E.K n (x, y + lattice c) = E.K n (x, y)
  cases n with
  | zero => rw [hE.cell_start]; rfl
  | succ j =>
    have hj : j ≤ J := by omega
    have h1 : firstCell χ (E.v j) (x, y + lattice c) = firstCell χ (E.v j) (x, y) :=
      Stages.periodic_firstCell hχ (E.v j) x y c
    have h2 : E.c j (x, y + lattice c) = E.c j (x, y) := ((hE.cell_smooth j hj).2 x hx).1 y c
    rw [hE.next_cell j hj, hE.next_cell j hj, h1, h2]

private theorem isTraceField_startData {A : Coeff d m} {χ : Corrector d m} {f g : TwoScale d m} {ε q H : ℝ}
    {J σ : ℕ} {Hs : ℕ → ℝ} {P : Patches d} {E : Fields d m P} (hχ : IsCorrector A χ)
    (hE : IsExpansion col A χ f g ε J P E) (hg : SmoothDatum g) (hP : Admissible col q J H Hs σ P)
    (α : Fin P.card) {l : ℕ} (hl : l ≤ J) : IsTraceField col (P.support Ω α) (startData col g E α l) := by
  set G : TwoScale d m := fun w => (if l = 0 then g w else 0) - E.K l w with hG
  have hfb : ∀ p ∈ col.region, col.foot p ∈ Ω.boundary := fun p hp =>
    col.foot_mem_boundary (LayerCalculus.region_subset col hp)
  have hfc : ∀ p ∈ col.region, col.foot p ∈ closure Ω.interior := fun p hp => frontier_subset_closure (hfb p hp)
  have he : startData col g E α l = fun z => P.weight α (col.foot z.1) • G (footPair col z) := by
    funext z
    simp only [startData, hG, footPair]
  have sG : SmoothNear (closure Ω.interior ×ˢ univ) G := by
    have s1 : SmoothNear (closure Ω.interior ×ˢ univ) (fun w => if l = 0 then g w else (0 : Value m)) := by
      refine Stages.smoothNear_of_contDiff ?_
      split_ifs
      · exact hg.1
      · exact contDiff_const
    have s2 : SmoothNear (closure Ω.interior ×ˢ univ) (E.K l) := Stages.smoothNear_K hχ hE (by omega)
    exact Stages.smoothNear_add s1 (s2.clm_comp (-ContinuousLinearMap.id ℝ (Value m))) |> fun h => by
      simpa only [hG, neg_apply, ContinuousLinearMap.id_apply, ← sub_eq_add_neg] using h
  have sa : SmoothNear (col.region ×ˢ (univ : Set (Point d))) (fun z => P.weight α (col.foot z.1)) :=
    ⟨_, isOpen_base col, subset_rfl, (hP.weight_smooth α).comp contDiffOn_fst fun _ h => h.1⟩
  have sGf : SmoothNear (col.region ×ˢ univ) (fun z => G (footPair col z)) :=
    SmoothNear.comp_mapsTo sG (smoothNear_footPair col) fun z hz => footPair_mem_closed col hz.1
  refine ⟨?_, fun p hp y c => ?_, fun p hp y => ?_, fun p hp hpS y => ?_⟩
  · rw [he]
    exact sa.bilinear sGf (ContinuousLinearMap.lsmul ℝ ℝ)
  · have h1 : g (col.foot p, y + lattice c) = g (col.foot p, y) := hg.2 (col.foot p) y c
    have h2 : E.K l (col.foot p, y + lattice c) = E.K l (col.foot p, y) :=
      periodic_K_closure hχ hE hl (hfc p hp) y c
    simp only [startData, h1, h2]
  · have h1 : col.foot (col.foot p) = col.foot p := col.foot_foot (LayerCalculus.region_subset col hp)
    simp only [startData, h1]
  · have h1 : P.weight α (col.foot p) = 0 := by
      by_contra h
      exact hpS (subset_closure ⟨hfb p hp, h⟩)
    simp only [startData, h1, zero_smul]

/-- The size of the boundary values of the first layer. -/
private theorem startData_bound (col : Collar Ω) (m k : ℕ) (Hs : ℕ → ℝ) (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ C ≥ 0, ∀ (A : Coeff d m) (χ : Corrector d m) (f g : TwoScale d m) (ε q H N : ℝ) (J σ : ℕ)
      (Hs' : ℕ → ℝ) (P : Patches d) (E : Fields d m P), IsCorrector A χ → IsExpansion col A χ f g ε J P E →
      SmoothDatum g → q ∈ Ioc (0 : ℝ) 1 → Admissible col q J H Hs' σ P → (∀ i ≤ k, Hs' i ≤ Hs i) → 0 ≤ N →
      BoundaryDataBound col k N g → ∀ (α : Fin P.card) (l : ℕ), l ≤ J → l ≤ P.birth α →
      P.birth α ≤ l → (∀ i < l, InteriorBounds Ω q i k (C₀ * N * q ^ i) E) →
      JetBound (slowScale d (Point d) (q ^ 3 * P.scale α)) k (col.region ×ˢ univ)
        (fun _ => C * N * q ^ l) (startData col g E α l) := by
  obtain ⟨Cf, hCf, hfoot⟩ := foot_bound (m := m) col k
  set Ha : ℝ := ∑ i ∈ Finset.range (k + 1), |Hs i| with hHa
  have hHa0 : 0 ≤ Ha := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hC1 : 0 ≤ 1 + Cf * C₀ := by positivity
  refine ⟨2 ^ k * Ha * (1 + Cf * C₀), by positivity, ?_⟩
  intro A χ f g ε q H N J σ Hs' P E hχ hE hg hq hP hHs hN hNg α l hlJ hlα hαl hInt
  have hT := hP.scale_mem α
  set s := q ^ 3 * P.scale α with hs
  have hq0 : 0 < q := hq.1
  have hs0 : 0 < s := mul_pos (pow_pos hq0 3) (lt_of_lt_of_le one_pos hT.1)
  have hs1 : s ≤ 1 := by
    have h1 : q ^ 3 * P.scale α ≤ q ^ 3 * q⁻¹ := mul_le_mul_of_nonneg_left hT.2 (pow_nonneg hq0.le 3)
    have h2 : q ^ 3 * q⁻¹ = q ^ 2 := by field_simp
    exact (h1.trans_eq h2).trans (pow_le_one₀ hq0.le hq.2)
  have hNq : 0 ≤ N * q ^ l := mul_nonneg hN (pow_nonneg hq0.le l)
  set G : TwoScale d m := fun w => (if l = 0 then g (col.foot w.1, w.2) else 0) - E.K l (col.foot w.1, w.2)
    with hG
  have key : ∀ z ∈ col.region ×ˢ (univ : Set (Point d)), JetBound (slowScale d (Point d) s) k {z}
      (fun _ => 2 ^ k * Ha * (1 + Cf * C₀) * N * q ^ l) (startData col g E α l) := by
    intro z hz
    have hzr : z.1 ∈ col.region := hz.1
    have hfb : col.foot z.1 ∈ Ω.boundary := col.foot_mem_boundary (LayerCalculus.region_subset col hzr)
    have hzs : ({z} : Set (Point d × Point d)) ⊆ col.region ×ˢ univ := singleton_subset_iff.2 hz
    by_cases hzS : col.foot z.1 ∈ P.support Ω α
    swap
    · refine JetBound.congr_near (JetBound.zero (fun _ _ => by positivity)) fun w hw => ?_
      rw [mem_singleton_iff.1 hw]
      have hO : IsOpen (col.region ∩ col.foot ⁻¹' (P.support Ω α)ᶜ) :=
        (col.smooth.1.continuousOn.mono (LayerCalculus.region_subset col)).isOpen_inter_preimage isOpen_thickening
          (isClosed_closure (s := {p ∈ Ω.boundary | P.weight α p ≠ 0})).isOpen_compl
      filter_upwards [(hO.preimage continuous_fst).mem_nhds (show z ∈ Prod.fst ⁻¹' (col.region ∩ col.foot ⁻¹' (P.support Ω α)ᶜ) from ⟨hzr, hzS⟩)] with w hw
      have h1 : P.weight α (col.foot w.1) = 0 := by
        by_contra h
        exact hw.2 (subset_closure ⟨col.foot_mem_boundary (LayerCalculus.region_subset col hw.1), h⟩)
      change startData col g E α l w = 0
      simp only [startData, h1, zero_smul]
    have sw : SmoothNear col.region (P.weight α ∘ col.foot) :=
      ⟨col.region, isOpen_thickening, subset_rfl, hP.weight_smooth α⟩
    have sa : SmoothNear {z} (fun w : Point d × Point d => (P.weight α ∘ col.foot) w.1) :=
      SmoothNear.comp_mapsTo sw (Stages.smoothNear_of_contDiff contDiff_fst) fun w hw => by
        rw [mem_singleton_iff.1 hw]; exact hzr
    have ha : JetBound (slowScale d (Point d) s) k {z} (fun _ => Ha)
        (fun w : Point d × Point d => (P.weight α ∘ col.foot) w.1) := by
      have h1 : JetBound (s • ContinuousLinearMap.id ℝ (Point d)) k {z.1} (fun _ => Ha)
          (P.weight α ∘ col.foot) := by
        refine JetBound.smul_id_iff.2 fun i hi p hp => ?_
        rw [mem_singleton_iff.1 hp, abs_of_pos hs0]
        refine (hP.weight_bound α i z.1 hzr).trans ((hHs i hi).trans ((le_abs_self _).trans ?_))
        exact Finset.single_le_sum (f := fun i => |Hs i|) (fun _ _ => abs_nonneg _)
          (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
      have h2 := JetBound.comp_dir_of_norm_le_one h1 (ContinuousLinearMap.fst ℝ (Point d) (Point d))
        (ContinuousLinearMap.norm_fst_le _ _ _)
      have h3 := JetBound.comp_linear h2 (LayerCalculus.mono_smoothNear sw (singleton_subset_iff.2 hzr))
        (ContinuousLinearMap.fst ℝ (Point d) (Point d)) (slowScale d (Point d) s)
        (ContinuousLinearMap.ext fun _ => rfl)
      refine JetBound.mono_set h3 fun w hw => ?_
      rw [mem_singleton_iff.1 hw]
      rfl
    have hGb : JetBound (slowScale d (Point d) s) k {z} (fun _ => (1 + Cf * C₀) * (N * q ^ l)) G ∧
        SmoothNear {z} G := by
      have sK : SmoothNear (closure Ω.interior ×ˢ univ) (E.K l) := Stages.smoothNear_K hχ hE (by omega)
      have sKf : SmoothNear {z} (fun w => E.K l (col.foot w.1, w.2)) :=
        SmoothNear.comp_mapsTo sK (LayerCalculus.mono_smoothNear (smoothNear_footPair col) hzs) fun w hw =>
          footPair_mem_closed col (hzs hw).1
      rcases Nat.eq_zero_or_pos l with h0 | hpos
      · have e : G = fun w => g (col.foot w.1, w.2) := by
          funext w
          simp only [hG, h0, ite_true, hE.cell_start, Pi.zero_apply, sub_zero]
        rw [e]
        have sg : SmoothNear (col.region ×ˢ univ) (fun w : Point d × Point d => g (col.foot w.1, w.2)) :=
          SmoothNear.comp_mapsTo (Stages.smoothNear_of_contDiff (S := univ) hg.1) (smoothNear_footPair col)
            (mapsTo_univ _ _)
        refine ⟨?_, LayerCalculus.mono_smoothNear sg hzs⟩
        have h1 : JetBound (ContinuousLinearMap.id ℝ (Point d × Point d)) k {z} (fun _ => N)
            (fun w => g (col.foot w.1, w.2)) :=
          JetBound.id_iff.2 fun i hi w hw => by
            rw [mem_singleton_iff.1 hw]
            exact hNg i hi z.1 hzr z.2
        have h2 := JetBound.comp_dir_of_norm_le_one h1 (slowScale d (Point d) s)
          (norm_slowScale_le (by rwa [abs_of_pos hs0]))
        rw [ContinuousLinearMap.id_comp] at h2
        refine JetBound.mono h2 fun _ _ => ?_
        rw [h0, pow_zero, mul_one]
        exact le_mul_of_one_le_left hN (le_add_of_nonneg_right (by positivity))
      · have e : G = fun w => -(E.K l (col.foot w.1, w.2)) := by
          funext w
          simp only [hG, ite_eq_right hpos.ne', zero_sub]
        rw [e]
        refine ⟨?_, sKf.clm_comp (-ContinuousLinearMap.id ℝ (Value m))⟩
        refine JetBound.neg ?_
        obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
        have hC : 0 ≤ C₀ * N * q ^ n := mul_nonneg (mul_nonneg hC₀.le hN) (pow_nonneg hq0.le n)
        have hcell := (hInt n (by omega)).cell (col.foot z.1) (frontier_subset_closure hfb) s
          (Or.inr ⟨α, by omega, rfl, col.foot z.1, hzS, by rw [dist_self]; positivity⟩)
        have hB : 0 ≤ C₀ * N * q ^ n * (q ^ 4 / s) := mul_nonneg hC (div_nonneg (pow_nonneg hq0.le 4) hs0.le)
        refine JetBound.mono (hfoot s hs0 hs1 _ sK z hzr _ hB hcell) fun _ _ => ?_
        have h1 : C₀ * N * q ^ n * (q ^ 4 / s) = C₀ * (N * q ^ (n + 1)) / P.scale α := by
          have hT0 : P.scale α ≠ 0 := (lt_of_lt_of_le one_pos hT.1).ne'
          rw [hs]
          field_simp
          ring
        have h2 : C₀ * (N * q ^ (n + 1)) / P.scale α ≤ C₀ * (N * q ^ (n + 1)) :=
          div_le_self (mul_nonneg hC₀.le hNq) hT.1
        calc Cf * (C₀ * N * q ^ n * (q ^ 4 / s)) ≤ Cf * (C₀ * (N * q ^ (n + 1))) :=
              mul_le_mul_of_nonneg_left (h1.trans_le h2) hCf.le
          _ = (Cf * C₀) * (N * q ^ (n + 1)) := by ring
          _ ≤ (1 + Cf * C₀) * (N * q ^ (n + 1)) :=
              mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hNq
    have h := JetBound.smul ha hGb.1 sa hGb.2
    refine JetBound.mono h fun _ _ => le_of_eq ?_
    ring
  intro i hi z hz
  exact key z hz i hi z rfl

/-! ## The column on one piece -/

/-- The bounds of the column carry over to the functions of the recursion. -/
private theorem pieceBounds_of_column {P : Patches d} {E : Fields d m P} {α : Fin P.card} {q Θ Θ' : ℝ}
    {j r M : ℕ} {Zc : LayerField d m} {Qc : Fin d → LayerField d m} {bc : Point d × Point d → Value m}
    (hZ : RapidLayer col (P.support Ω α) Zc) (hQ : ∀ i, RapidLayer col (P.support Ω α) (Qc i))
    (hb : IsTraceField col (P.support Ω α) bc) (hfree : ∀ p ∈ col.region, IsFree (P.ref α) fun y => bc (p, y))
    (hjet : JetBound (slowScale d (Point d) (q ^ 3 * P.scale α)) r (col.region ×ˢ univ) (fun _ => Θ') bc)
    (hstep : StepBounds col (P.ref α) (q ^ 3 * P.scale α) (P.scale α) r M Θ' Zc Qc)
    (sZ : SmoothNear (layerSet col) (E.Z α j)) (eZ : EqOn (E.Z α j) Zc (layerSet col))
    (sQ : ∀ i, SmoothNear (layerSet col) (E.Q α j i)) (eQ : ∀ i, EqOn (E.Q α j i) (Qc i) (layerSet col))
    (eb : EqOn (E.b α j) bc (col.region ×ˢ univ)) (hT : 1 ≤ P.scale α) (hΘ : Θ' ≤ Θ) :
    PieceBounds col q j r M Θ E α := by
  have hw : ∀ t : ℝ, 0 ≤ t → Θ' * layerWeight (P.scale α) M t ≤ Θ * layerWeight (P.scale α) M t := by
    intro t ht
    refine mul_le_mul_of_nonneg_right hΘ (inv_nonneg.2 (pow_nonneg (add_nonneg zero_le_one
      (div_nonneg ht (zero_le_one.trans hT))) M))
  have hop : col.region ×ˢ (univ : Set (Point d)) ⊆ closure (interior (col.region ×ˢ univ)) := by
    rw [(isOpen_base col).interior_eq]
    exact subset_closure
  have hbt := traceField_congr col hb eb
  refine ⟨⟨rapidLayer_congr col hZ sZ eZ, fun i => rapidLayer_congr col (hQ i) (sQ i) (eQ i)⟩, hbt,
    fun p hp y v hv => ?_, ?_, ?_, fun i => ?_, fun i => ?_⟩
  · have h1 : ∀ y : Point d, (p, y) ∈ col.region ×ˢ (univ : Set (Point d)) := fun y => ⟨hp, mem_univ y⟩
    change E.b α j (p, y + v) = E.b α j (p, y)
    rw [eb (h1 _), eb (h1 _)]
    exact hfree p hp y v hv
  · exact JetBound.mono (JetBound.congr_closure hjet hb.smooth hbt.smooth eb.symm hop) fun _ _ => hΘ
  · exact JetBound.mono (JetBound.congr_closure hstep.value hZ.1.smooth sZ eZ.symm
      (LayerCalculus.subset_closure_interior_layerSet col)) fun z hz => hw _ hz.2
  · refine JetBound.mono (jetBound_frozenD_congr col (hstep.gradient i) hZ.1.smooth sZ eZ) fun z hz => ?_
    exact div_le_div_of_nonneg_right (hw _ hz.2) (add_nonneg zero_le_one hz.2)
  · refine JetBound.mono (JetBound.congr_closure (hstep.flux i) (hQ i).1.smooth (sQ i) (eQ i).symm
      (LayerCalculus.subset_closure_interior_layerSet col)) fun z hz => ?_
    exact div_le_div_of_nonneg_right (hw _ hz.2) (add_nonneg zero_le_one hz.2)

private theorem defect_zero (col : Collar Ω) (ε : ℝ) (ν : Point d) (i : Fin d) :
    defect col ε ν i (0 : LayerField d m) = 0 := by
  funext z
  simp [defect]

/-- Uniqueness identifies the functions of the recursion on one piece with those of the column. -/
private theorem identify (hU : Expansion.LayerUnique.Stmt) (hd : 2 ≤ d) {ell : ℝ} {A : Coeff d m}
    (hellA : Elliptic ell A) (hA : SmoothCoefficients A) {χ : Corrector d m} {f g : TwoScale d m} {ε : ℝ} {L : ℕ}
    {P : Patches d} {E : Fields d m P} (hE : IsExpansion col A χ f g ε L P E) {α : Fin P.card}
    (hν : ‖P.ref α‖ = 1) (hS : IsClosed (P.support Ω α)) (hSb : P.support Ω α ⊆ Ω.boundary) {n : ℕ}
    (hn : P.birth α + n ≤ L)
    {h : Point d × Point d → Value m}
    (hh : h = startData col g E α (P.birth α))
    {W Z : ℕ → LayerField d m} {Q : ℕ → Fin d → LayerField d m} {b : ℕ → Point d × Point d → Value m}
    (col_step : ∀ j ≤ n, LayerStep col A ε (P.ref α) (if j = 0 then h else 0) (previous 0 Z j) (previous 0 Q j)
      (W j) (Z j) (Q j) (b j))
    (col_Z : ∀ j ≤ n, RapidLayer col (P.support Ω α) (Z j)) (col_b : ∀ j ≤ n, IsTraceField col (P.support Ω α) (b j)) :
    ∀ i ≤ n, SmoothNear (layerSet col) (E.Z α (P.birth α + i)) ∧ EqOn (E.Z α (P.birth α + i)) (Z i) (layerSet col) ∧
      (∀ c, SmoothNear (layerSet col) (E.Q α (P.birth α + i) c)) ∧
      (∀ c, EqOn (E.Q α (P.birth α + i) c) (Q i c) (layerSet col)) ∧
      EqOn (E.b α (P.birth α + i)) (b i) (col.region ×ˢ univ) := by
  set l := P.birth α with hl
  have E_step : ∀ i ≤ n, LayerStep col A ε (P.ref α) (if i = 0 then h else 0)
      (previous l (E.Z α) (l + i)) (previous l (E.Q α) (l + i))
      (E.W α (l + i)) (E.Z α (l + i)) (E.Q α (l + i)) (E.b α (l + i)) := by
    intro i hi
    have h1 := hE.layer α (l + i) (by omega) (by omega)
    have e : (fun z : Point d × Point d => if l + i = P.birth α then
        P.weight α (col.foot z.1) • ((if l + i = 0 then g (col.foot z.1, z.2) else 0) - E.K (l + i) (col.foot z.1, z.2))
        else 0) = if i = 0 then h else 0 := by
      funext z
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [ite_eq_left (by omega), ite_eq_left rfl, hh]
        rfl
      · rw [ite_eq_right (by omega), ite_eq_right hi0.ne']
        rfl
    rw [e] at h1
    exact h1
  have step : ∀ i ≤ n, ∀ (Z₀ Z₀' : LayerField d m) (Q₀ Q₀' : Fin d → LayerField d m),
      previous l (E.Z α) (l + i) = Z₀ → previous l (E.Q α) (l + i) = Q₀ → previous 0 Z i = Z₀' →
      previous 0 Q i = Q₀' → RapidLayer col (P.support Ω α) Z₀ → SmoothNear (layerSet col) Z₀' →
      EqOn Z₀ Z₀' (layerSet col) → (∀ c, EqOn (Q₀ c) (Q₀' c) (layerSet col)) →
      SmoothNear (layerSet col) (E.Z α (l + i)) ∧ EqOn (E.Z α (l + i)) (Z i) (layerSet col) ∧
      (∀ c, SmoothNear (layerSet col) (E.Q α (l + i) c)) ∧
      (∀ c, EqOn (E.Q α (l + i) c) (Q i c) (layerSet col)) ∧
      EqOn (E.b α (l + i)) (b i) (col.region ×ˢ univ) := by
    intro i hi Z₀ Z₀' Q₀ Q₀' e1 e2 e3 e4 r0 s0' eZ0 eQ0
    have hEs := E_step i hi
    have hcs := col_step i hi
    rw [e1, e2] at hEs
    rw [e3, e4] at hcs
    obtain ⟨-, eZ, eQ, eb⟩ := hU Ω col ell A hd hellA hA ε (P.ref α) hν _ _ Z₀ Z₀' Q₀ Q₀' _ _ _ _ _ _ _ _
      (eqOn_refl _ _) r0.1.smooth s0' eZ0 eQ0 hEs hcs
    have sZ : SmoothNear (layerSet col) (E.Z α (l + i)) :=
      smoothNear_remainder col hEs.smooth (col_b i hi).smooth eb hEs.remainder
    refine ⟨sZ, eZ, fun c => ?_, eQ, eb⟩
    have sdef : SmoothNear (layerSet col) (fun z => defect col ε (P.ref α) c Z₀ z) := by
      exact (Expansion.DefectRapid.proof Ω col (P.support Ω α) hd hSb hS ε (P.ref α) Z₀ r0 c).1.1.smooth
    have e : E.Q α (l + i) c = fun z => act (A z.2.1)
        (fun k => frozenD (P.ref α) k (E.W α (l + i)) z + defect col ε (P.ref α) k Z₀ z) c :=
      funext fun z => hEs.flux z c
    rw [e]
    refine Stages.smoothNear_act (A := fun z : Point d × Point d × ℝ => A z.2.1)
      (fun a b' α' β' => Stages.smoothNear_of_contDiff
        ((hA.2 a b' α' β').comp (contDiff_fst.comp contDiff_snd))) (fun k => ?_) c
    have sk : SmoothNear (layerSet col) (fun z => defect col ε (P.ref α) k Z₀ z) :=
      (Expansion.DefectRapid.proof Ω col (P.support Ω α) hd hSb hS ε (P.ref α) Z₀ r0 k).1.1.smooth
    exact Stages.smoothNear_add (hEs.smooth.fderiv_apply _) sk
  have zero_rapid : RapidLayer col (P.support Ω α) (0 : LayerField d m) := by
    refine ⟨⟨Stages.smoothNear_of_contDiff contDiff_const, fun _ _ _ _ _ _ => rfl, fun _ _ => rfl,
      fun _ _ _ => rfl⟩, fun r M => ⟨0, ?_⟩⟩
    exact JetBound.zero fun z _ => by simp
  intro i
  induction i with
  | zero =>
    intro hi
    exact step 0 hi 0 0 0 0 (ite_eq_left (by omega)) (ite_eq_left (by omega)) (ite_eq_left le_rfl) (ite_eq_left le_rfl) zero_rapid
      zero_rapid.1.smooth (eqOn_refl _ _) fun _ => eqOn_refl _ _
  | succ i ih =>
    intro hi
    obtain ⟨sZ, eZ, -, eQ, -⟩ := ih (by omega)
    have h1 : l + (i + 1) - 1 = l + i := by omega
    refine step (i + 1) hi (E.Z α (l + i)) (Z i) (E.Q α (l + i)) (Q i) ?_ ?_ ?_ ?_
      (rapidLayer_congr col (col_Z i (by omega)) sZ eZ) (col_Z i (by omega)).1.smooth eZ eQ
    · rw [previous, ite_eq_right (by omega), h1]
    · rw [previous, ite_eq_right (by omega), h1]
    · rw [previous, ite_eq_right (by omega), Nat.add_sub_cancel]
    · rw [previous, ite_eq_right (by omega), Nat.add_sub_cancel]

end BoundaryLayers.Induction

namespace BoundaryLayers

open Induction

/-- Step 1 of the induction from the column of layers on one piece and uniqueness. -/
public theorem Expansion.StageLayers.of_inputs (hC : Expansion.LayerColumn.Stmt)
    (hU : Expansion.LayerUnique.Stmt) : Expansion.StageLayers.Stmt := by
  intro d m Ω col ell hd hell L σ j r M hj
  choose kc hkc using fun n => hC (m := m) Ω col ell hd hell σ n r M
  set k := (Finset.range (j + 1)).sup kc with hk
  refine ⟨k, fun M₀ H Hs C₀ hM₀ hC₀ => ?_⟩
  choose Cc hCc hcol using fun n => hkc n M₀ (max H 1) hM₀ (le_max_right _ _)
  obtain ⟨Ch, hCh, hbound⟩ := startData_bound col m k Hs C₀ hC₀
  set S := ∑ n ∈ Finset.range (j + 1), Cc n with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun n _ => (hCc n).le
  refine ⟨1 + S * Ch, by positivity, 1, one_pos, ?_⟩
  intro A χ hellA hA hcA hχ q hq P hP f g N hf hg hNf hNg E hE hInt α hα
  obtain ⟨Hs', hHs, hadm⟩ := hP
  have hq1 : q ∈ Ioc (0 : ℝ) 1 := ⟨hq.1, hq.2.le⟩
  have hN : 0 ≤ N := by
    obtain ⟨x, hx⟩ := Ω.nonempty
    exact (norm_nonneg _).trans (hNf 0 (Nat.zero_le _) x (subset_closure hx) 0)
  set l := P.birth α with hl
  set n := j - l with hn
  have hln : l + n = j := by omega
  have hkn : kc n ≤ k := Finset.le_sup (Finset.mem_range.2 (by omega))
  have hSb : P.support Ω α ⊆ Ω.boundary :=
    closure_minimal (fun p hp => hp.1) isClosed_frontier
  have hScl : IsClosed (P.support Ω α) := isClosed_closure
  have hT := hadm.scale_mem α
  -- the bound `H` is at least one, since there is a piece
  have hH : 1 ≤ H := by
    have hne : Ω.boundary.Nonempty := by
      have : Nontrivial (Point d) := by
        have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.2 hd
        infer_instance
      refine nonempty_frontier_iff.2 ⟨Ω.nonempty, fun h => ?_⟩
      exact NormedSpace.unbounded_univ ℝ (Point d) (h ▸ Ω.bounded)
    obtain ⟨p, hp⟩ := hne
    have h1 := hadm.partition l (by omega) p hp
    obtain ⟨β, hβ, hβ0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1 ▸ one_ne_zero)
    have h2 : {β | P.birth β = l ∧ p ∈ P.support Ω β}.Nonempty :=
      ⟨β, (Finset.mem_filter.1 hβ).2, subset_closure ⟨hp, hβ0⟩⟩
    have h3 : 1 ≤ {β | P.birth β = l ∧ p ∈ P.support Ω β}.ncard := (Set.ncard_pos (Set.toFinite _)).2 h2
    exact le_trans (by exact_mod_cast h3) (hadm.overlap l (by omega) p)
  have hfp : FrozenPiece Ω q (max H 1) σ (P.support Ω α) (P.ref α) (P.scale α) := by
    have hT0 : 0 < P.scale α := lt_of_lt_of_le one_pos hT.1
    refine ⟨hq1, hSb, hScl, hadm.ref_unit α, hT, fun p hp => ?_, fun z hz => ?_⟩
    · rw [max_eq_left hH]
      exact hadm.ref_close α p hp
    · rw [max_eq_left hH]
      exact hadm.gap α z hz
  have htr := isTraceField_startData hχ hE hg hadm α (l := l) (by omega)
  have hjet := hbound A χ f g (q ^ 4) q H N L σ Hs' P E hχ hE hg hq1 hadm
    (fun i hi => hHs i hi) hN hNg α l (by omega) le_rfl le_rfl fun i hi => hInt i (by omega)
  obtain ⟨W, Z, Q, b, hc⟩ := hcol n A hellA hA (fun r hr => hcA r (hr.trans hkn)) q (P.support Ω α) (P.ref α)
    (P.scale α) hfp _ _ htr (JetBound.of_le hjet hkn)
  have id := identify hU hd hellA hA hE (hadm.ref_unit α) hScl hSb (n := n) (by omega) rfl
    (fun i hi => (hc i hi).1) (fun i hi => (hc i hi).2.1) (fun i hi => (hc i hi).2.2.2.1) n le_rfl
  obtain ⟨sZ, eZ, sQ, eQ, eb⟩ := id
  rw [← hl, hln] at sZ eZ eb
  have sQ' : ∀ c, SmoothNear (layerSet col) (E.Q α j c) := fun c => by
    have := sQ c; rwa [← hl, hln] at this
  have eQ' : ∀ c, EqOn (E.Q α j c) (Q n c) (layerSet col) := fun c => by
    have := eQ c; rwa [← hl, hln] at this
  obtain ⟨-, hZ, hQ, hb, hfree, hbj, hstep⟩ := hc n le_rfl
  refine pieceBounds_of_column hZ hQ hb hfree hbj hstep sZ eZ sQ' eQ' eb hT.1 ?_
  have hCn : Cc n ≤ S := Finset.single_le_sum (fun i _ => (hCc i).le) (Finset.mem_range.2 (by omega))
  have hNq : 0 ≤ N * q ^ j := mul_nonneg hN (pow_nonneg hq.1.le j)
  calc Cc n * q ^ n * (Ch * N * q ^ l) = (Cc n * Ch) * (N * q ^ j) := by
        rw [← hln, pow_add]
        ring
    _ ≤ (1 + S * Ch) * (N * q ^ j) := by
        refine mul_le_mul_of_nonneg_right ?_ hNq
        exact le_add_of_nonneg_of_le zero_le_one (mul_le_mul_of_nonneg_right hCn hCh)
    _ = (1 + S * Ch) * N * q ^ j := by ring

end BoundaryLayers
