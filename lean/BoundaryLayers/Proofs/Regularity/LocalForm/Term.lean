/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.LocalForm.ChartMean
public import BoundaryLayers.Proofs.Regularity.LocalForm.Weighted
public import BoundaryLayers.Proofs.Regularity.LocalForm.Extend

/-! The uniform estimate for any localized kernel term in the local form. -/

open Set MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers.LocalForm

variable {D d : ℕ} {I J : Type} [Fintype I] [Fintype J]
variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

omit [ProperSpace E] in
private theorem jet_prod_const {q : E → A} {x : E} {j : ℕ} (hj : 1 ≤ j)
    (hq : ContDiffAt ℝ ∞ q x) (t : Point d) :
    ‖iteratedFDeriv ℝ j (fun w => (q w, t)) x‖ = ‖iteratedFDeriv ℝ j q x‖ := by
  let L := LinearIsometry.inl ℝ A (Point d)
  have he : (fun w => (q w, t)) = fun w => (L ∘ q) w + (0, t) := by
    funext w
    simp [L]
  have hj' : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
  rw [he, fun_iteratedFDeriv_add_apply (L.contDiff.contDiffAt.comp x (hq.of_le hj'))
    (contDiffAt_const (c := (0, t))), iteratedFDeriv_const_of_ne (by omega : j ≠ 0)]
  simp only [Pi.zero_apply, add_zero]
  exact L.norm_iteratedFDeriv_comp_left hq hj'

omit [ProperSpace E] in
/-- The common weighted pullback estimate before integration. -/
public theorem weighted_kernel_jet {V : Set E} {T : Set A}
    (hV : IsOpen V) (hT : IsOpen T) {w : E → ℝ} {q : E → A}
    {f : A × Point d → Vec (I × J)}
    (hw : ContDiffOn ℝ ∞ w V) (hq : ContDiffOn ℝ ∞ q V)
    (hf : ContDiffOn ℝ ∞ f (T ×ˢ univ)) (hqT : MapsTo q V T)
    {x : E} (hx : x ∈ V) {j : ℕ} {M B K : ℝ}
    (hM : 0 ≤ M) (hB : 1 ≤ B) (hK : 0 ≤ K)
    (hwB : ∀ i ≤ j, ‖iteratedFDeriv ℝ i w x‖ ≤ M)
    (hqB : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i q x‖ ≤ B ^ i)
    (hfB : ∀ i ≤ j, ∀ p ∈ T ×ˢ univ, ‖iteratedFDeriv ℝ i f p‖ ≤ K) :
    ∀ t : Point d, ‖iteratedFDeriv ℝ j (fun v => w v • f (q v, t)) x‖ ≤
      (2 : ℝ) ^ j * M * (j.factorial * K * B ^ j) := by
  intro t
  have hQt : ContDiffOn ℝ ∞ (fun v => (q v, t)) V := hq.prodMk contDiffOn_const
  refine weighted_pullback_bound hV (hT.prod isOpen_univ) hw hQt hf
    (fun _ hp => ⟨hqT hp, mem_univ _⟩) hx hM hK hB hwB
    (fun i hi => hfB i hi _ ⟨hqT hx, mem_univ _⟩) ?_
  intro i hi hij
  rw [jet_prod_const hi (hq.contDiffAt (hV.mem_nhds hx)) t]
  exact hqB i hi hij

/-- The phase mean of a weighted kernel pullback, with constants independent of the matrix dimensions. -/
public theorem weighted_term {U S : Set (Point D)} {V : Set E} {T : Set A}
    (hU : IsOpen U) (hV : IsOpen V) (hT : IsOpen T) (hS : IsCompact S) (hSU : S ⊆ U)
    {ψ : Point D → Point d} {g : BoundaryInput d J}
    (hψ : ContDiffOn ℝ ∞ ψ U) (hg : SmoothDatum g)
    {y : E → Point D} {w : E → ℝ} {q : E → A} {f : A × Point d → Vec (I × J)}
    (hy : ContDiffOn ℝ ∞ y V) (hw : ContDiffOn ℝ ∞ w V) (hq : ContDiffOn ℝ ∞ q V)
    (hf : ContDiffOn ℝ ∞ f (T ×ˢ univ)) (hyU : MapsTo y V U) (hqT : MapsTo q V T) :
    let F := fun z => ∫ t, matrixContract (w z • f (q z, t)) (g (ψ (y z), t)) ∂torus d
    ContDiffOn ℝ ∞ F V ∧
      ∀ j z, z ∈ V → y z ∈ S → ∀ M B B' K : ℝ,
        0 ≤ M → 1 ≤ B → 1 ≤ B' → 0 ≤ K →
        (∀ i ≤ j, ‖iteratedFDeriv ℝ i w z‖ ≤ M) →
        (∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i q z‖ ≤ B ^ i) →
        (∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i y z‖ ≤ B' ^ i) →
        (∀ i ≤ j, ∀ p ∈ T ×ˢ univ, ‖iteratedFDeriv ℝ i f p‖ ≤ K) →
        ‖iteratedFDeriv ℝ j F z‖ ≤
          ((2 : ℝ) ^ j * ((2 : ℝ) ^ j * M * (j.factorial * K * B ^ j)) * j.factorial * B' ^ j) *
            chartNorm ψ S g j := by
  intro F
  let M : E × Point d → Vec (I × J) := fun p => w p.1 • f (q p.1, p.2)
  have hM : ContDiffOn ℝ ∞ M (V ×ˢ univ) := by
    have hw' := hw.comp contDiff_fst.contDiffOn (fun _ (h : _ ∈ V ×ˢ (univ : Set (Point d))) => h.1)
    have hq' : ContDiffOn ℝ ∞ (fun p : E × Point d => (q p.1, p.2)) (V ×ˢ univ) :=
      (hq.comp contDiff_fst.contDiffOn (fun _ hp => hp.1)).prodMk contDiff_snd.contDiffOn
    exact hw'.smul (hf.comp hq' (fun _ hp => ⟨hqT hp.1, mem_univ _⟩))
  refine ⟨(chart_mean_jet hU hV hψ hg hy hyU hM).1, ?_⟩
  intro j z hz hyz M' B B' K hM' hB hB' hK hwB hqB hyB hfB
  refine chart_mean_bound hU hV hS hSU hψ hg hy hyU hM hz hyz (by positivity) hB' ?_ hyB
  intro i hij t
  refine (weighted_kernel_jet hV hT hw hq hf hqT hz hM' hB hK
    (fun k hk => hwB k (hk.trans hij)) (fun k hk hki => hqB k hk (hki.trans hij))
    (fun k hk => hfB k (hk.trans hij)) t).trans ?_
  have h2 := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hij
  have hf : (i.factorial : ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_le hij
  have hp := pow_le_pow_right₀ hB hij
  exact mul_le_mul (mul_le_mul_of_nonneg_right h2 hM')
    (mul_le_mul (mul_le_mul_of_nonneg_right hf hK) hp (by positivity) (by positivity))
    (by positivity) (by positivity)

end BoundaryLayers.LocalForm
