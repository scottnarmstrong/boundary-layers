/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Expansion.Induction
public import BoundaryLayers.Proofs.Expansion.JetCalculus.Basic

/-! All estimates of the recursion, by induction on the order from the two steps and the flux identities. Since every
step loses derivatives, the orders of the derivatives are chosen backwards, and the constants forwards. Expansion
paper, Proposition 7.1. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers.Induction

variable {d m : ℕ} {Ω : SmoothDomain d} {col : Collar Ω}

/-! ## Monotonicity of the estimates -/

private theorem isLength_pos {P : Patches d} {q s : ℝ} {j : ℕ} {x : Point d} (hq : 0 < q)
    (hP : ∀ α, 1 ≤ P.scale α) (hs : IsLength Ω q P j x s) : 0 < s := by
  rcases hs with rfl | ⟨β, -, rfl, -⟩
  · exact add_pos_of_pos_of_nonneg (pow_pos hq 3) Metric.infDist_nonneg
  · exact mul_pos (pow_pos hq 3) (lt_of_lt_of_le one_pos (hP β))

private theorem interiorBounds_mono {P : Patches d} {q Θ Θ' : ℝ} {j r r' : ℕ} {E : Fields d m P} (hq : 0 < q)
    (hP : ∀ α, 1 ≤ P.scale α) (hr : r' ≤ r) (hΘ : Θ ≤ Θ') (h : InteriorBounds Ω q j r Θ E) :
    InteriorBounds Ω q j r' Θ' E where
  bulk x hx s hs := JetBound.mono (JetBound.of_le (h.bulk x hx s hs) hr) fun _ _ => hΘ
  flux x hx s hs i := by
    have := isLength_pos hq hP hs
    exact JetBound.mono (JetBound.of_le (h.flux x hx s hs i) hr) fun _ _ => div_le_div_of_nonneg_right hΘ this.le
  cell x hx s hs := by
    have := isLength_pos hq hP hs
    have h4 : 0 ≤ q ^ 4 / s := div_nonneg (pow_nonneg hq.le 4) this.le
    exact JetBound.mono (JetBound.of_le (h.cell x hx s hs) hr) fun _ _ => mul_le_mul_of_nonneg_right hΘ h4

private theorem pieceBounds_mono {P : Patches d} {q Θ Θ' : ℝ} {j r r' M M' : ℕ} {E : Fields d m P}
    {α : Fin P.card} (hP : 1 ≤ P.scale α) (hr : r' ≤ r) (hM : M' ≤ M) (hΘ : Θ ≤ Θ') (hΘ0 : 0 ≤ Θ)
    (h : PieceBounds col q j r M Θ E α) : PieceBounds col q j r' M' Θ' E α := by
  have hw : ∀ t : ℝ, 0 ≤ t → Θ * layerWeight (P.scale α) M t ≤ Θ' * layerWeight (P.scale α) M' t ∧
      0 ≤ Θ * layerWeight (P.scale α) M t := by
    intro t ht
    have hT : 0 < P.scale α := lt_of_lt_of_le one_pos hP
    have h1 : 1 ≤ 1 + t / P.scale α := le_add_of_nonneg_right (div_nonneg ht hT.le)
    have h2 : 0 ≤ layerWeight (P.scale α) M t := inv_nonneg.2 (pow_nonneg (zero_le_one.trans h1) M)
    have h3 : layerWeight (P.scale α) M t ≤ layerWeight (P.scale α) M' t :=
      inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos h1) M') (pow_le_pow_right₀ h1 hM)
    exact ⟨mul_le_mul hΘ h3 h2 (hΘ0.trans hΘ), mul_nonneg hΘ0 h2⟩
  refine ⟨h.layer_field, h.tail_field, h.free, JetBound.mono (JetBound.of_le h.tail hr) fun _ _ => hΘ, ?_⟩
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · exact JetBound.mono (JetBound.of_le h.step.value hr) fun z hz => (hw _ hz.2).1
  · exact JetBound.mono (JetBound.of_le (h.step.gradient i) hr) fun z hz =>
      div_le_div_of_nonneg_right (hw _ hz.2).1 (add_nonneg zero_le_one hz.2)
  · exact JetBound.mono (JetBound.of_le (h.step.flux i) hr) fun z hz =>
      div_le_div_of_nonneg_right (hw _ hz.2).1 (add_nonneg zero_le_one hz.2)

/-! ## Statements which are uniform in the data -/

/-- A property `X C` of all recursions up to the order `L`, with `k` derivatives chosen first and a constant `C`
chosen after the bounds for the coefficients and the pieces. -/
private def Uniform (col : Collar Ω) (ell : ℝ) (m L σ : ℕ)
    (X : ℝ → ℝ → (P : Patches d) → ℝ → Fields d m P → Prop) : Prop :=
  ∃ k : ℕ, ∀ (M₀ H : ℝ) (Hs : ℕ → ℝ), 0 ≤ M₀ → ∃ C > 0, ∃ q₀ > 0,
    ∀ (A : Coeff d m) (χ : Corrector d m), Elliptic ell A → SmoothCoefficients A → CoefficientBound k M₀ A →
      IsCorrector A χ →
    ∀ q ∈ Ioo 0 q₀, ∀ P, AdmissibleTo col q L k H Hs σ P →
    ∀ (f g : TwoScale d m) (N : ℝ), SmoothDatum f → SmoothDatum g → DataBound Ω k N f → BoundaryDataBound col k N g →
    ∀ E, IsExpansion col A χ f g (q ^ 4) L P E → X C q P N E

/-- `X C` becomes weaker if `C` increases. -/
private def Increasing (m : ℕ) (X : ℝ → ℝ → (P : Patches d) → ℝ → Fields d m P → Prop) : Prop :=
  ∀ C C' : ℝ, 0 < C → C ≤ C' → ∀ q : ℝ, 0 < q → ∀ P : Patches d, (∀ α, 1 ≤ P.scale α) → ∀ N : ℝ, 0 ≤ N →
    ∀ E : Fields d m P, X C q P N E → X C' q P N E

private theorem data_nonneg {k : ℕ} {N : ℝ} {f : TwoScale d m} (h : DataBound Ω k N f) : 0 ≤ N := by
  obtain ⟨x, hx⟩ := Ω.nonempty
  exact (norm_nonneg _).trans (h 0 (Nat.zero_le k) x (subset_closure hx) 0)

private theorem uniform_forall {ell : ℝ} {L σ : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (X : ι → ℝ → ℝ → (P : Patches d) → ℝ → Fields d m P → Prop) (hX : ∀ i ∈ s, Increasing m (X i))
    (h : ∀ i ∈ s, Uniform col ell m L σ (X i)) :
    Uniform col ell m L σ (fun C q P N E => ∀ i ∈ s, X i C q P N E) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, fun _ _ _ _ => ⟨1, one_pos, 1, one_pos, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i hi =>
      absurd hi (Finset.notMem_empty i)⟩⟩
  | insert a s _ ih =>
    obtain ⟨k₁, h₁⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨k₂, h₂⟩ := ih (fun i hi => hX i (Finset.mem_insert_of_mem hi))
      (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨max k₁ k₂, fun M₀ H Hs hM₀ => ?_⟩
    obtain ⟨C₁, hC₁, q₁, hq₁, b₁⟩ := h₁ M₀ H Hs hM₀
    obtain ⟨C₂, hC₂, q₂, hq₂, b₂⟩ := h₂ M₀ H Hs hM₀
    refine ⟨C₁ + C₂, add_pos hC₁ hC₂, min q₁ q₂, lt_min hq₁ hq₂, ?_⟩
    intro A χ hell hA hcA hχ q hq P hP f g N hf hg hNf hNg E hE i hi
    have hN := data_nonneg hNf
    have hscale : ∀ α, 1 ≤ P.scale α := by
      obtain ⟨_, -, hadm⟩ := hP
      exact fun α => (hadm.scale_mem α).1
    have hP' : ∀ k ≤ max k₁ k₂, AdmissibleTo col q L k H Hs σ P := by
      intro k hk
      obtain ⟨Hs', hHs, hadm⟩ := hP
      exact ⟨Hs', fun i hi => hHs i (hi.trans hk), hadm⟩
    have hcA' : ∀ k ≤ max k₁ k₂, CoefficientBound k M₀ A := fun k hk r hr => hcA r (hr.trans hk)
    have hNf' : ∀ k ≤ max k₁ k₂, DataBound Ω k N f := fun k hk i hi => hNf i (hi.trans hk)
    have hNg' : ∀ k ≤ max k₁ k₂, BoundaryDataBound col k N g := fun k hk i hi => hNg i (hi.trans hk)
    rcases Finset.mem_insert.1 hi with rfl | hi'
    · have hk := le_max_left k₁ k₂
      refine hX i hi C₁ _ hC₁ (le_add_of_nonneg_right hC₂.le) q hq.1 P hscale N hN E ?_
      exact b₁ A χ hell hA (hcA' _ hk) hχ q ⟨hq.1, hq.2.trans_le (min_le_left _ _)⟩ P (hP' _ hk) f g N hf hg
        (hNf' _ hk) (hNg' _ hk) E hE
    · have hk := le_max_right k₁ k₂
      refine hX i hi C₂ _ hC₂ (le_add_of_nonneg_left hC₁.le) q hq.1 P hscale N hN E ?_
      exact b₂ A χ hell hA (hcA' _ hk) hχ q ⟨hq.1, hq.2.trans_le (min_le_right _ _)⟩ P (hP' _ hk) f g N hf hg
        (hNf' _ hk) (hNg' _ hk) E hE i hi'

/-! ## The induction -/

/-- The bounds of order `j`. -/
private def Bounds (col : Collar Ω) (j r M : ℕ) (C q : ℝ) (P : Patches d) (N : ℝ) (E : Fields d m P) : Prop :=
  InteriorBounds Ω q j r (C * N * q ^ j) E ∧ ∀ α, P.birth α ≤ j → PieceBounds col q j r M (C * N * q ^ j) E α

private theorem increasing_bounds (j r M : ℕ) : Increasing m (Bounds (m := m) col j r M) := by
  intro C C' hC hCC q hq P hP N hN E h
  have hΘ : C * N * q ^ j ≤ C' * N * q ^ j :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC hN) (pow_nonneg hq.le j)
  have hΘ0 : 0 ≤ C * N * q ^ j := mul_nonneg (mul_nonneg hC.le hN) (pow_nonneg hq.le j)
  exact ⟨interiorBounds_mono hq hP le_rfl hΘ h.1,
    fun α hα => pieceBounds_mono (hP α) le_rfl le_rfl hΘ hΘ0 (h.2 α hα)⟩

private theorem uniform_bounds (hLayers : Expansion.StageLayers.Stmt) (hInterior : Expansion.StageInterior.Stmt)
    (col : Collar Ω) (m : ℕ) {ell : ℝ} (hd : 2 ≤ d) (hell : 0 < ell) (L σ : ℕ) :
    ∀ j ≤ L, ∀ r M : ℕ, Uniform col ell m L σ (Bounds col j r M) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj r M
    obtain ⟨k₁, h₁⟩ := hInterior (m := m) Ω col ell hd hell L σ j r hj
    obtain ⟨k₂, h₂⟩ := hLayers (m := m) Ω col ell hd hell L σ j (max r k₁) M hj
    obtain ⟨k₃, h₃⟩ := uniform_forall (col := col) (ell := ell) (L := L) (σ := σ) (Finset.range j)
      (fun i => Bounds (m := m) col i (max k₁ k₂) 0) (fun i _ => increasing_bounds i _ _)
      (fun i hi => ih i (Finset.mem_range.1 hi) ((Finset.mem_range.1 hi).le.trans hj) _ _)
    refine ⟨max (max k₁ k₂) k₃, fun M₀ H Hs hM₀ => ?_⟩
    obtain ⟨C₃, hC₃, q₃, hq₃, b₃⟩ := h₃ M₀ H Hs hM₀
    obtain ⟨C₂, hC₂, q₂, hq₂, b₂⟩ := h₂ M₀ H Hs C₃ hM₀ hC₃
    obtain ⟨C₁, hC₁, q₁, hq₁, b₁⟩ := h₁ M₀ H Hs (C₂ + C₃) hM₀ (add_pos hC₂ hC₃)
    refine ⟨C₁ + C₂, add_pos hC₁ hC₂, min q₁ (min q₂ q₃), lt_min hq₁ (lt_min hq₂ hq₃), ?_⟩
    intro A χ hellA hA hcA hχ q hq P hP f g N hf hg hNf hNg E hE
    have hq0 := hq.1
    have hN := data_nonneg hNf
    have hscale : ∀ α, 1 ≤ P.scale α := by
      obtain ⟨_, -, hadm⟩ := hP
      exact fun α => (hadm.scale_mem α).1
    have hk₁ : k₁ ≤ max (max k₁ k₂) k₃ := (le_max_left _ _).trans (le_max_left _ _)
    have hk₂ : k₂ ≤ max (max k₁ k₂) k₃ := (le_max_right _ _).trans (le_max_left _ _)
    have hk₃ : k₃ ≤ max (max k₁ k₂) k₃ := le_max_right _ _
    have hP' : ∀ k ≤ max (max k₁ k₂) k₃, AdmissibleTo col q L k H Hs σ P := by
      intro k hk
      obtain ⟨Hs', hHs, hadm⟩ := hP
      exact ⟨Hs', fun i hi => hHs i (hi.trans hk), hadm⟩
    have hcA' : ∀ k ≤ max (max k₁ k₂) k₃, CoefficientBound k M₀ A := fun k hk r hr => hcA r (hr.trans hk)
    have hNf' : ∀ k ≤ max (max k₁ k₂) k₃, DataBound Ω k N f := fun k hk i hi => hNf i (hi.trans hk)
    have hNg' : ∀ k ≤ max (max k₁ k₂) k₃, BoundaryDataBound col k N g := fun k hk i hi => hNg i (hi.trans hk)
    have low := b₃ A χ hellA hA (hcA' _ hk₃) hχ q
      ⟨hq0, hq.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩ P (hP' _ hk₃) f g N hf hg
      (hNf' _ hk₃) (hNg' _ hk₃) E hE
    have pieces := b₂ A χ hellA hA (hcA' _ hk₂) hχ q
      ⟨hq0, hq.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩ P (hP' _ hk₂) f g N hf hg
      (hNf' _ hk₂) (hNg' _ hk₂) E hE fun i hi =>
        interiorBounds_mono hq0 hscale (le_max_right _ _) le_rfl (low i (Finset.mem_range.2 hi)).1
    have hmono : ∀ C C' : ℝ, C ≤ C' → ∀ n : ℕ, C * N * q ^ n ≤ C' * N * q ^ n := fun C C' h n =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hN) (pow_nonneg hq0.le n)
    have hpos : ∀ C : ℝ, 0 < C → ∀ n : ℕ, 0 ≤ C * N * q ^ n := fun C h n =>
      mul_nonneg (mul_nonneg h.le hN) (pow_nonneg hq0.le n)
    have interior := b₁ A χ hellA hA (hcA' _ hk₁) hχ q ⟨hq0, hq.2.trans_le (min_le_left _ _)⟩ P (hP' _ hk₁)
      f g N hf hg (hNf' _ hk₁) (hNg' _ hk₁) E hE
      (fun α hα => pieceBounds_mono (hscale α) (le_max_right _ _) (Nat.zero_le M)
        (hmono _ _ (le_add_of_nonneg_right hC₃.le) j) (hpos _ hC₂ j) (pieces α hα))
      (fun h1 => interiorBounds_mono hq0 hscale (le_max_left _ _)
        (hmono _ _ (le_add_of_nonneg_left hC₂.le) _)
        (low (j - 1) (Finset.mem_range.2 (by omega))).1)
    refine ⟨interiorBounds_mono hq0 hscale le_rfl (hmono _ _ (le_add_of_nonneg_right hC₂.le) j) interior,
      fun α hα => ?_⟩
    exact pieceBounds_mono (hscale α) (le_max_left _ _) le_rfl (hmono _ _ (le_add_of_nonneg_left hC₁.le) j)
      (hpos _ hC₂ j) (pieces α hα)

end BoundaryLayers.Induction

namespace BoundaryLayers

open Induction

/-- Proposition 7.1 from the layers and the interior functions of each order, and the flux identities. -/
public theorem Expansion.RecursionBounds.of_inputs (hLayers : Expansion.StageLayers.Stmt)
    (hInterior : Expansion.StageInterior.Stmt) (hFlux : Expansion.FluxFacts.Stmt) :
    Expansion.RecursionBounds.Stmt := by
  intro d m Ω col ell hd hell L σ r M
  obtain ⟨k, h⟩ := uniform_forall (col := col) (ell := ell) (L := L) (σ := σ) (Finset.range (L + 1))
    (fun j => Bounds (m := m) col j r M) (fun j _ => increasing_bounds j _ _)
    (fun j hj => uniform_bounds hLayers hInterior col m hd hell L σ j (by simpa [Nat.lt_succ_iff] using hj) r M)
  refine ⟨k, fun M₀ H Hs hM₀ => ?_⟩
  obtain ⟨C, hC, q₀, hq₀, b⟩ := h M₀ H Hs hM₀
  refine ⟨C, hC, q₀, hq₀, fun A χ hellA hA hcA hχ q hq P hP f g N hf hg hNf hNg E hE j hj => ?_⟩
  have hb := b A χ hellA hA hcA hχ q hq P hP f g N hf hg hNf hNg E hE j (Finset.mem_range.2 (by omega))
  exact ⟨hb.1, hFlux Ω col ell A χ hd hellA hA hχ f g (q ^ 4) L P E hf hE j hj, hb.2⟩

end BoundaryLayers
