/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Expansion.Layers
public import BoundaryLayers.Proofs.Expansion.JetCalculus.Basic
public import BoundaryLayers.Proofs.Expansion.JetCalculus.Derivative
import BoundaryLayers.Proofs.Expansion.Collar.CollarFacts
import BoundaryLayers.Proofs.Expansion.Parameters.Periodic

/-! One layer of the recursion for given data, with bounds of all orders. Expansion paper, Proposition 6.1,
used for existence only. -/

open MeasureTheory Set Filter Metric
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers.Solvable

variable {d m : ℕ} {Ω : SmoothDomain d} {col : Collar Ω}

/-- Every point of the layer set is a limit of interior points. -/
public theorem layerSet_subset_closure : layerSet col ⊆ closure (interior (layerSet col)) := by
  have h : layerSet col = col.region ×ˢ ((univ : Set (Point d)) ×ˢ Ici (0 : ℝ)) := by
    ext z
    simp [layerSet]
  have ho : IsOpen col.region := isOpen_thickening
  rw [h, interior_prod_eq, interior_prod_eq, closure_prod_eq, closure_prod_eq, interior_univ, interior_Ici,
    closure_univ, closure_Ioi, ho.interior_eq]
  exact prod_mono subset_closure Subset.rfl

/-- The bounds of a step depend only on the values on the layer set. -/
private theorem stepBounds_congr {ν : Point d} {lam T Θ : ℝ} {r M : ℕ} {Z Z' : LayerField d m}
    {Q Q' : Fin d → LayerField d m} (h : StepBounds col ν lam T r M Θ Z' Q') (sZ : SmoothNear (layerSet col) Z)
    (sZ' : SmoothNear (layerSet col) Z') (sQ : ∀ i, SmoothNear (layerSet col) (Q i))
    (sQ' : ∀ i, SmoothNear (layerSet col) (Q' i)) (eZ : EqOn Z' Z (layerSet col))
    (eQ : ∀ i, EqOn (Q' i) (Q i) (layerSet col)) : StepBounds col ν lam T r M Θ Z Q := by
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · exact JetBound.congr_closure h.value sZ' sZ eZ layerSet_subset_closure
  · have sD : ∀ Y : LayerField d m, SmoothNear (layerSet col) Y → SmoothNear (layerSet col) (frozenD ν i Y) :=
      fun Y sY => sY.fderiv_apply (0, basis i, -ν i)
    refine JetBound.congr_closure (h.gradient i) (sD _ sZ') (sD _ sZ) (fun z hz => ?_) layerSet_subset_closure
    have h1 := JetBound.iteratedFDeriv_eqOn_of_eqOn sZ' sZ eZ layerSet_subset_closure 1 hz
    have h2 : fderiv ℝ Z' z = fderiv ℝ Z z := by
      refine ContinuousLinearMap.ext fun v => ?_
      have := congrArg (fun L => L fun _ => v) h1
      simp only [iteratedFDeriv_one_apply] at this
      rw [this]
    simp only [frozenD, h2]
  · exact JetBound.congr_closure (h.flux i) (sQ' i) (sQ i) (eQ i) layerSet_subset_closure

/-- One layer with the properties which the next one needs. -/
public structure Good (col : Collar Ω) (A : Coeff d m) (q : ℝ) (S : Set (Point d)) (ν : Point d) (T : ℝ)
    (h : Point d × Point d → Value m) (Z₀ : LayerField d m) (Q₀ : Fin d → LayerField d m)
    (W Z : LayerField d m) (Q : Fin d → LayerField d m) (b : Point d × Point d → Value m) : Prop where
  step : LayerStep col A (q ^ 4) ν h Z₀ Q₀ W Z Q b
  rapidZ : RapidLayer col S Z
  rapidQ : ∀ i, RapidLayer col S (Q i)
  trace : IsTraceField col S b
  bounds : ∀ r M : ℕ, ∃ Θ : ℝ, StepBounds col ν (q ^ 3 * T) T r M Θ Z Q

/-- A first layer exists. -/
public theorem exists_first (hF : Expansion.LayerFirst.Stmt) (hU : Expansion.LayerUnique.Stmt)
    {ell : ℝ} {A : Coeff d m} (hd : 2 ≤ d) (hE : Elliptic ell A) (hA : SmoothCoefficients A)
    (hM : ∀ k : ℕ, ∃ M₀ : ℝ, 0 ≤ M₀ ∧ CoefficientBound k M₀ A)
    {q H T : ℝ} {σ : ℕ} {S : Set (Point d)} {ν : Point d} (hH : 1 ≤ H) (hP : FrozenPiece Ω q H σ S ν T)
    {h : Point d × Point d → Value m} (hh : IsTraceField col S h)
    (hb : ∀ k : ℕ, ∃ Θ : ℝ, JetBound (slowScale d (Point d) (q ^ 3 * T)) k (col.region ×ˢ univ) (fun _ => Θ) h) :
    ∃ (W Z : LayerField d m) (Q : Fin d → LayerField d m) (b : Point d × Point d → Value m),
      Good col A q S ν T h 0 0 W Z Q b := by
  have key : ∀ r M : ℕ, ∃ (Θ : ℝ) (W Z : LayerField d m) (Q : Fin d → LayerField d m)
      (b : Point d × Point d → Value m), LayerStep col A (q ^ 4) ν h 0 0 W Z Q b ∧ RapidLayer col S Z ∧
        (∀ i, RapidLayer col S (Q i)) ∧ IsTraceField col S b ∧ StepBounds col ν (q ^ 3 * T) T r M Θ Z Q := by
    intro r M
    obtain ⟨k, hk⟩ := hF (m := m) Ω col ell hd hE.1 σ r M
    obtain ⟨M₀, hM₀, hAM⟩ := hM k
    obtain ⟨C, -, hC⟩ := hk M₀ H hM₀ hH
    obtain ⟨Θ, hΘ⟩ := hb k
    obtain ⟨W, Z, Q, b, h1, h2, h3, h4, -, -, h5⟩ := hC A hE hA hAM q S ν T hP h Θ hh hΘ
    exact ⟨C * Θ, W, Z, Q, b, h1, h2, h3, h4, h5⟩
  obtain ⟨-, W, Z, Q, b, h1, h2, h3, h4, -⟩ := key 0 0
  refine ⟨W, Z, Q, b, h1, h2, h3, h4, fun r M => ?_⟩
  obtain ⟨Θ, W', Z', Q', b', g1, g2, g3, -, g5⟩ := key r M
  have s0 : SmoothNear (layerSet col) (0 : LayerField d m) :=
    ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
  obtain ⟨-, eZ, eQ, -⟩ := hU Ω col ell A hd hE hA (q ^ 4) ν hP.unit h h 0 0 0 0 W' Z' W Z Q' Q b' b
    (fun _ _ => rfl) s0 s0 (fun _ _ => rfl) (fun _ _ _ => rfl) g1 h1
  exact ⟨Θ, stepBounds_congr g5 h2.1.smooth g2.1.smooth (fun i => (h3 i).1.smooth)
    (fun i => (g3 i).1.smooth) eZ eQ⟩

/-- A next layer exists. -/
public theorem exists_next (hN : Expansion.LayerNext.Stmt) (hU : Expansion.LayerUnique.Stmt)
    {ell : ℝ} {A : Coeff d m} (hd : 2 ≤ d) (hE : Elliptic ell A) (hA : SmoothCoefficients A)
    (hM : ∀ k : ℕ, ∃ M₀ : ℝ, 0 ≤ M₀ ∧ CoefficientBound k M₀ A)
    {q H T : ℝ} {σ : ℕ} {S : Set (Point d)} {ν : Point d} (hH : 1 ≤ H) (hP : FrozenPiece Ω q H σ S ν T)
    {Z₀ : LayerField d m} {Q₀ : Fin d → LayerField d m} (hZ : RapidLayer col S Z₀)
    (hQ : ∀ i, RapidLayer col S (Q₀ i))
    (hb : ∀ r M : ℕ, ∃ Θ : ℝ, StepBounds col ν (q ^ 3 * T) T r M Θ Z₀ Q₀) :
    ∃ (W Z : LayerField d m) (Q : Fin d → LayerField d m) (b : Point d × Point d → Value m),
      Good col A q S ν T 0 Z₀ Q₀ W Z Q b := by
  have key : ∀ r M : ℕ, ∃ (Θ : ℝ) (W Z : LayerField d m) (Q : Fin d → LayerField d m)
      (b : Point d × Point d → Value m), LayerStep col A (q ^ 4) ν 0 Z₀ Q₀ W Z Q b ∧ RapidLayer col S Z ∧
        (∀ i, RapidLayer col S (Q i)) ∧ IsTraceField col S b ∧ StepBounds col ν (q ^ 3 * T) T r M Θ Z Q := by
    intro r M
    obtain ⟨k, hk⟩ := hN (m := m) Ω col ell hd hE.1 σ r M
    obtain ⟨M₀, hM₀, hAM⟩ := hM k
    obtain ⟨C, -, hC⟩ := hk M₀ H hM₀ hH
    obtain ⟨Θ, hΘ⟩ := hb k (M + 4)
    obtain ⟨W, Z, Q, b, h1, h2, h3, h4, -, -, h5⟩ := hC A hE hA hAM q S ν T hP Z₀ Q₀ Θ hZ hQ hΘ
    exact ⟨C * q * Θ, W, Z, Q, b, h1, h2, h3, h4, h5⟩
  obtain ⟨-, W, Z, Q, b, h1, h2, h3, h4, -⟩ := key 0 0
  refine ⟨W, Z, Q, b, h1, h2, h3, h4, fun r M => ?_⟩
  obtain ⟨Θ, W', Z', Q', b', g1, g2, g3, -, g5⟩ := key r M
  have s0 : SmoothNear (layerSet col) Z₀ := hZ.1.smooth
  obtain ⟨-, eZ, eQ, -⟩ := hU Ω col ell A hd hE hA (q ^ 4) ν hP.unit 0 0 Z₀ Z₀ Q₀ Q₀ W' Z' W Z Q' Q b' b
    (fun _ _ => rfl) s0 s0 (fun _ _ => rfl) (fun _ _ _ => rfl) g1 h1
  exact ⟨Θ, stepBounds_congr g5 h2.1.smooth g2.1.smooth (fun i => (h3 i).1.smooth)
    (fun i => (g3 i).1.smooth) eZ eQ⟩

/-! ## The boundary values of a first layer -/

/-- The boundary values `w (π x) G (π x, y)` of a first layer are a trace field with bounds of all orders. -/
public theorem trace_field {S : Set (Point d)} {w : Point d → ℝ} (hw : ContDiffOn ℝ ∞ (w ∘ col.foot) col.region)
    (hS : ∀ p ∈ Ω.boundary, w p ≠ 0 → p ∈ S) {U : Set (Point d)} (hΩU : closure Ω.interior ⊆ U)
    {G : Point d × Point d → Value m} (hG : ContDiffOn ℝ ∞ G (U ×ˢ univ))
    (hGp : ∀ x ∈ U, Periodic fun y => G (x, y)) :
    IsTraceField col S (fun z => w (col.foot z.1) • G (col.foot z.1, z.2)) ∧
      ∀ (k : ℕ) (s : ℝ), ∃ Θ : ℝ, JetBound (slowScale d (Point d) s) k (col.region ×ˢ univ) (fun _ => Θ)
        (fun z => w (col.foot z.1) • G (col.foot z.1, z.2)) := by
  set h : Point d × Point d → Value m := fun z => w (col.foot z.1) • G (col.foot z.1, z.2) with hh
  set V : Set (Point d) := thickening (2 * col.radius) Ω.boundary with hVdef
  have hr := col.radius_pos
  have hVo : IsOpen V := isOpen_thickening
  have hsub : col.region ⊆ V := thickening_mono (by linarith) _
  have hbU : Ω.boundary ⊆ U := fun p hp => hΩU (frontier_subset_closure hp)
  have hper : ∀ x ∈ V, Periodic fun y => h (x, y) := by
    intro x hx y c
    have := hGp _ (hbU (col.foot_mem_boundary hx)) y c
    simp only [hh, this]
  -- the weight composed with the foot is smooth on the wider neighbourhood
  have hwV : ContDiffOn ℝ ∞ (fun x => w (col.foot x)) V := by
    have hψ : ContDiffOn ℝ ∞ (fun x => col.foot x - (col.depth x / 2) • col.normalField x) V :=
      col.smooth.1.sub ((col.smooth.2.div_const 2).smul col.contDiffOn_normalField)
    have hψ' : ∀ x ∈ V, col.foot x - (col.depth x / 2) • col.normalField x ∈ col.region ∧
        col.foot (col.foot x - (col.depth x / 2) • col.normalField x) = col.foot x := by
      intro x hx
      have hf := col.foot_mem_boundary hx
      have hs : |col.depth x / 2| < col.radius := by
        rw [abs_div, abs_two]
        linarith [(col.coordinates x hx).2.1]
      refine ⟨mem_thickening_iff.2 ⟨col.foot x, hf, ?_⟩, ?_⟩
      · rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, Collar.normalField,
          Collar.norm_normal_of_mem hf, mul_one]
        exact hs
      · exact col.foot_sub_smul_normal hf (by linarith)
    refine (hw.comp hψ fun x hx => (hψ' x hx).1).congr fun x hx => ?_
    simp only [Function.comp_apply, (hψ' x hx).2]
  have hsm : ContDiffOn ℝ ∞ h (V ×ˢ univ) := by
    have h1 : ContDiffOn ℝ ∞ (fun z : Point d × Point d => w (col.foot z.1)) (V ×ˢ univ) :=
      hwV.comp contDiff_fst.contDiffOn fun z hz => hz.1
    have h2 : ContDiffOn ℝ ∞ (fun z : Point d × Point d => (col.foot z.1, z.2)) (V ×ˢ univ) :=
      (col.smooth.1.comp contDiff_fst.contDiffOn fun z hz => hz.1).prodMk contDiff_snd.contDiffOn
    exact h1.smul (hG.comp h2 fun z hz => ⟨hbU (col.foot_mem_boundary hz.1), mem_univ _⟩)
  have hbound : ∀ (k : ℕ) (s : ℝ), ∃ Θ : ℝ,
      JetBound (slowScale d (Point d) s) k (col.region ×ˢ univ) (fun _ => Θ) h := by
    intro k s
    have hK : IsCompact (cthickening col.radius Ω.boundary) := (Collar.isCompact_boundary Ω).cthickening
    have hKV : cthickening col.radius Ω.boundary ⊆ V :=
      cthickening_subset_thickening' (by linarith) (by linarith) _
    choose M hM using fun i => Parameters.periodic_bound hVo hsm hper hKV hK i
    refine ⟨∑ i ∈ Finset.range (k + 1), |M i| * ‖slowScale d (Point d) s‖ ^ i, fun i hi z hz => ?_⟩
    have h1 := hM i z.1 (thickening_subset_cthickening _ _ hz.1) z.2
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine (mul_le_mul_of_nonneg_right (h1.trans (le_abs_self _)) (by positivity)).trans ?_
    exact Finset.single_le_sum (f := fun i => |M i| * ‖slowScale d (Point d) s‖ ^ i) (fun _ _ => by positivity)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  refine ⟨⟨⟨V ×ˢ univ, hVo.prod isOpen_univ, prod_mono hsub Subset.rfl, hsm⟩, fun p hp => hper p (hsub hp),
    fun p hp y => ?_, fun p hp hpS y => ?_⟩, hbound⟩
  · simp only [hh, col.foot_foot (hsub hp)]
  · have h0 : w (col.foot p) = 0 := by
      by_contra hne
      exact hpS (hS _ (col.foot_mem_boundary (hsub hp)) hne)
    simp only [hh, h0, zero_smul]

end BoundaryLayers.Solvable
