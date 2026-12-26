/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lift.Decay
public import BoundaryLayers.Statements.Lift.Physical
public import BoundaryLayers.Statements.Bdry.Comparison
import all BoundaryLayers.Proofs.Lift.TailDecay.TailFormulaAux

/-! The constant Green pairing identifies the tail. SZ17 L642–672,
with the primal normal-block inverse as in AKMP L1030–1043 and L1598–1607. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem uniform_trace {v : LiftFunction d m} {n : Point d} (hv : LiftClass n v) :
    ∃ K ≥ 0, ∀ θ, ‖v (θ, 0)‖ ≤ K :=
  periodic_bound ⟨sliceSmooth hv.1 le_rfl, hv.2.1 0 le_rfl⟩

private theorem affine_growth (hslab : LiftGradSlab.Stmt)
    {A : Coeff d m} {χ : Corrector d m} (hχ : IsCorrector (adjoint A) χ)
    {n : Point d} {V : CylinderCorrector d m} (hV : DirichletLayers A χ n V) (β : Fin m) :
    let w := affineLift χ n β + layerSum V n β
    let W (z : Arg d) := w z + z.2 • basis β
    ∃ R ≥ 0, ∀ θ t, 0 ≤ t → ‖W (θ,t)‖ ≤ R * (1 + Real.sqrt t) := by
  intro w W
  let a := affineLift χ n β
  let b := layerSum V n β
  have hn := hV.1
  choose Kχ hKχ hχb using fun k => periodic_bound ⟨(hχ k β).1, (hχ k β).2.1⟩
  choose K₁ hK₁ h₁ using fun k => uniform_trace (hV.2 k β).1.1
  choose K₂ hK₂ h₂ using fun k => layer_growth hslab hn (hV.2 k β).1.1
  let R := ∑ k, (Kχ k + K₁ k + K₂ k)
  have hR : 0 ≤ R := Finset.sum_nonneg fun k _ => by linarith [hKχ k, hK₁ k, hK₂ k]
  refine ⟨R, hR, ?_⟩
  intro θ t ht
  have he : W (θ,t) = ∑ k, n k • (χ k β (shifted n (θ,t)) + V k β (θ,t)) := by
    change -(t • basis β) + (∑ k, n k • χ k β (shifted n (θ,t))) +
      (∑ k, n k • V k β (θ,t)) + t • basis β = _
    simp only [smul_add, Finset.sum_add_distrib]
    abel
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  have hv : ‖V k β (θ,t)‖ ≤ K₁ k + K₂ k * Real.sqrt t := by
    calc
      _ ≤ ‖V k β (θ,t) - V k β (θ,0)‖ + ‖V k β (θ,0)‖ := by
        simpa using norm_add_le (V k β (θ,t) - V k β (θ,0)) (V k β (θ,0))
      _ ≤ _ := by linarith [h₁ k θ, h₂ k θ t ht]
  have hh := (norm_add_le (χ k β (shifted n (θ,t))) (V k β (θ,t))).trans
    (add_le_add (hχb k (shifted n (θ,t))) hv)
  rw [norm_smul, Real.norm_eq_abs]
  have hi : |n k| ≤ 1 := hn ▸ PiLp.norm_apply_le n k
  refine (mul_le_of_le_one_left (norm_nonneg _) hi).trans (hh.trans ?_)
  nlinarith [mul_nonneg (hKχ k) (Real.sqrt_nonneg t), mul_nonneg (hK₁ k) (Real.sqrt_nonneg t), hK₂ k]

private theorem continuous_cell_integrable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : Point d → E} (hf : Continuous f) : Integrable f (torus d) :=
  (hf.continuousOn.integrableOn_compact (phaseBox_compact d)).mono_set (cell_subset_phaseBox d)

private theorem average_sub {f g : Point d → ℝ} (hf : Integrable f (torus d))
    (hg : Integrable g (torus d)) : average (f - g) = average f - average g :=
  integral_sub hf hg

private theorem pairing_difference {F G C J u w : LiftFunction d m}
    (hF : SmoothNear (cylinder d) F) (hG : SmoothNear (cylinder d) G)
    (hC : SmoothNear (cylinder d) C) (hu : SmoothNear (cylinder d) u)
    (hw : SmoothNear (cylinder d) w) (c : Value m) (β : Fin m)
    (hGadd : ∀ z ∈ cylinder d, G z = C z + J z)
    (htrace : ∀ θ, w (θ,0) = 0)
    (hmean0 : ∀ t ≥ 0, average (fun θ => F (θ,t)) = 0)
    (hmeanC : ∀ t ≥ 0, average (fun θ => C (θ,t)) = average (fun θ => C (θ,0)))
    (hpair : ∀ t ≥ 0,
      average (fun θ => inner ℝ (G (θ,t)) (u (θ,t)) - inner ℝ (F (θ,t)) (w (θ,t))) =
        average (fun θ => inner ℝ (G (θ,0)) (u (θ,0)) - inner ℝ (F (θ,0)) (w (θ,0))))
    (t : ℝ) (ht : 0 ≤ t) :
    let W (z : Arg d) := w z + z.2 • basis β
    let L := average (fun θ => inner ℝ (G (θ,0)) (u (θ,0)))
    let Q := inner ℝ (average (fun θ => C (θ,0))) c
    L - Q = average (fun θ =>
        inner ℝ (C (θ,t)) (u (θ,t) - c) + inner ℝ (J (θ,t)) (u (θ,t)) -
          inner ℝ (F (θ,t)) (W (θ,t))) := by
  intro W L Q
  have hpair' := hpair t ht
  simp only [htrace, inner_zero_right, sub_zero] at hpair'
  change _ = L at hpair'
  let p (θ : Point d) := inner ℝ (G (θ,t)) (u (θ,t)) - inner ℝ (F (θ,t)) (w (θ,t))
  let q (θ : Point d) := inner ℝ (C (θ,t)) c
  let r (θ : Point d) := inner ℝ (F (θ,t)) (t • basis β)
  have hi₁ : Integrable p (torus d) := continuous_cell_integrable
    (((sliceSmooth hG ht).continuous.inner (sliceSmooth hu ht).continuous).sub
      ((sliceSmooth hF ht).continuous.inner (sliceSmooth hw ht).continuous))
  have hi₂ : Integrable q (torus d) := continuous_cell_integrable
    ((sliceSmooth hC ht).continuous.inner continuous_const)
  have hi₃ : Integrable r (torus d) := continuous_cell_integrable
    ((sliceSmooth hF ht).continuous.inner continuous_const)
  have hzero : average (fun θ => inner ℝ (F (θ,t)) (t • basis β)) = 0 := by
    rw [mean_inner_const (slice_integrable hF ht), hmean0 t ht, inner_zero_left]
  have hconst : average (fun θ => inner ℝ (C (θ,t)) c) = Q := by
    rw [mean_inner_const (slice_integrable hC ht), hmeanC t ht]
  have hpt (θ : Point d) :
      inner ℝ (C (θ,t)) (u (θ,t) - c) + inner ℝ (J (θ,t)) (u (θ,t)) -
        inner ℝ (F (θ,t)) (W (θ,t)) =
      (inner ℝ (G (θ,t)) (u (θ,t)) - inner ℝ (F (θ,t)) (w (θ,t))) -
        inner ℝ (C (θ,t)) c - inner ℝ (F (θ,t)) (t • basis β) := by
    rw [hGadd _ (show (θ,t) ∈ cylinder d from ht), inner_add_left, inner_sub_right]
    simp only [W, inner_add_right]
    ring
  change average p = L at hpair'
  change average q = Q at hconst
  change average r = 0 at hzero
  calc
    L - Q = average p - average q - average r := by rw [hpair', hconst, hzero, sub_zero]
    _ = average (p - q - r) := by
      rw [average_sub (hi₁.sub hi₂) hi₃, average_sub hi₁ hi₂]
    _ = _ := congrArg average (funext fun θ => (hpt θ).symm)

private theorem pairing_error_limit {F C J W u : LiftFunction d m} {S : ℝ → ℝ}
    (hS : MemLp S 2 (volume.restrict (Ioi 0))) (hS₀ : ∀ t, 0 ≤ S t)
    {N M R : ℝ} (hN : 0 ≤ N) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hFb : ∀ θ t, 0 ≤ t → ‖F (θ,t)‖ ≤ N * S t)
    (hCb : ∀ θ t, ‖C (θ,t)‖ ≤ M)
    (hWb : ∀ θ t, 0 ≤ t → ‖W (θ,t)‖ ≤ R * (1 + Real.sqrt t))
    {c : Value m}
    (hlim : ∀ δ > 0, ∃ T : ℝ, ∀ θ t, T ≤ t → ‖u (θ,t) - c‖ ≤ δ)
    (hjlim : ∀ δ > 0, ∃ T : ℝ, ∀ θ t, T ≤ t → 0 ≤ t → ‖J (θ,t)‖ ≤ N * ((d : ℝ) * δ))
    {L Q : ℝ}
    (hdiff : ∀ t ≥ 0, L - Q = average (fun θ =>
      inner ℝ (C (θ,t)) (u (θ,t) - c) + inner ℝ (J (θ,t)) (u (θ,t)) -
        inner ℝ (F (θ,t)) (W (θ,t)))) : L = Q := by
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  by_contra! hpos
  let E := M + N * (d : ℝ) * (‖c‖ + 1) + N * R + 1
  have hE : 0 < E := by dsimp [E]; positivity
  let δ := min 1 (‖L - Q‖ / (2 * E))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  obtain ⟨T₁,hT₁⟩ := hlim δ hδ
  obtain ⟨T₂,hT₂⟩ := hjlim δ hδ
  obtain ⟨t, ht, hs⟩ := small_weighted_slice hS hS₀ (max T₁ T₂) hδ
  have ht₀ : 0 ≤ t := (zero_le_one.trans (le_max_right _ _)).trans ht.le
  have ht₁ := (le_max_left T₁ T₂).trans ((le_max_left _ 1).trans ht.le)
  have ht₂ := (le_max_right T₁ T₂).trans ((le_max_left _ 1).trans ht.le)
  have hh (θ : Point d) : ‖u (θ,t)‖ ≤ ‖c‖ + 1 := by
    calc
      _ ≤ ‖u (θ,t) - c‖ + ‖c‖ := by simpa using norm_add_le (u (θ,t) - c) c
      _ ≤ _ := by linarith [hT₁ θ t ht₁, show δ ≤ 1 from min_le_left _ _]
  have hnorm (θ : Point d) :
      ‖inner ℝ (C (θ,t)) (u (θ,t) - c) + inner ℝ (J (θ,t)) (u (θ,t)) -
        inner ℝ (F (θ,t)) (W (θ,t))‖ ≤ E * δ := by
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    have h₁ := (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
      (mul_le_mul (hCb θ t) (hT₁ θ t ht₁) (norm_nonneg _) hM)
    have h₂ := (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
      (mul_le_mul (hT₂ θ t ht₂ ht₀)
        (hh θ) (norm_nonneg _) (by positivity))
    have h₃ := (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
      (mul_le_mul (hFb θ t ht₀) (hWb θ t ht₀) (norm_nonneg _) (mul_nonneg hN (hS₀ t)))
    have h₄ : N * S t * (R * (1 + Real.sqrt t)) ≤ N * R * δ := by
      calc
        _ = N * R * ((1 + Real.sqrt t) * S t) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hs.le (by positivity)
    calc
      _ ≤ M * δ + N * (↑d * δ) * (‖c‖ + 1) + N * R * δ :=
        add_le_add (add_le_add h₁ h₂) (h₃.trans h₄)
      _ ≤ E * δ := by dsimp [E]; nlinarith [hδ.le]
  have hfinal := average_bound hnorm
  have hbound := (mul_le_mul_of_nonneg_left (min_le_right (1 : ℝ) (‖L-Q‖ / (2*E))) hE.le)
  have hequal : E * (‖L-Q‖ / (2*E)) = ‖L-Q‖ / 2 := by field_simp
  rw [← hdiff t ht₀] at hfinal
  change ‖L - Q‖ ≤ E * δ at hfinal
  have hh' : E * δ ≤ ‖L - Q‖ / 2 := hbound.trans_eq hequal
  linarith

private theorem layer_normal_bound {A : Coeff d m} {χ : Corrector d m}
    {n : Point d} {V : CylinderCorrector d m} (hV : DirichletLayers A χ n V)
    {K : ℝ} (hK : 0 ≤ K) (hAK' : ∀ y i j α γ, |adjoint A y i j α γ| ≤ K)
    (β : Fin m) (δ : ℝ) (hδ : 0 ≤ δ) (θ : Point d) (t : ℝ) (ht : 0 ≤ t)
    (hg : ∀ i k, ‖liftDeriv n i (V k β) (θ,t)‖ ≤ δ) :
    ‖∑ i, n i • liftFlux (adjoint A) n (layerSum V n β) i (θ,t)‖ ≤
      ((d : ℝ)^2 * (m : ℝ)^2 * K) * ((d : ℝ) * δ) := by
  let b := layerSum V n β
  have hn := hV.1
  apply conormal_bound hn hK (by positivity) hAK'
  intro i
  have hd (k : Fin d) := (smoothNear_at (hV.2 k β).1.1.1 (show (θ,t) ∈ cylinder d from ht)).differentiableAt (by simp)
  have he : liftDeriv n i b (θ,t) = ∑ k, n k • liftDeriv n i (V k β) (θ,t) := by
    change liftDeriv n i (fun z => ∑ k, (n k • V k β) z) (θ,t) = _
    rw [lift_sum (fun k => (hd k).const_smul (n k))]
    apply Finset.sum_congr rfl
    intro k _
    rw [liftDeriv, fderiv_const_smul (hd k), smul_apply]
    rfl
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k : Fin d, δ := Finset.sum_le_sum fun k _ => by
      rw [norm_smul, Real.norm_eq_abs]
      have hi : |n k| ≤ 1 := hn ▸ PiLp.norm_apply_le n k
      exact (mul_le_mul_of_nonneg_left (hg i k) (abs_nonneg _)).trans
        (by simpa using mul_le_mul_of_nonneg_right hi hδ)
    _ = _ := by simp

private theorem vanishing_mean {F : LiftFunction d m} {S : ℝ → ℝ}
    (hS : MemLp S 2 (volume.restrict (Ioi 0))) (hS₀ : ∀ t, 0 ≤ S t)
    {N : ℝ} (hN : 0 ≤ N)
    (hFb : ∀ θ t, 0 ≤ t → ‖F (θ,t)‖ ≤ N * S t)
    (hmeanF : ∀ t ≥ 0, average (fun θ => F (θ,t)) = average (fun θ => F (θ,0))) :
    average (fun θ => F (θ,0)) = 0 := by
  apply norm_le_zero_iff.mp
  by_contra! h
  obtain ⟨t, ht, hs⟩ := small_weighted_slice hS hS₀ 0
    (show 0 < ‖average (fun θ => F (θ,0))‖ / (N + 1) by positivity)
  have ht₀ : 0 ≤ t := (zero_le_one.trans (le_max_right (0 : ℝ) 1)).trans ht.le
  have hh : S t ≤ (1 + Real.sqrt t) * S t := by nlinarith [Real.sqrt_nonneg t, hS₀ t]
  have H := average_bound (fun θ => hFb θ t ht₀)
  change ‖average (fun θ => F (θ,t))‖ ≤ _ at H
  rw [hmeanF t ht₀] at H
  have hx := (lt_div_iff₀ (by positivity : 0 < N + 1)).mp (hh.trans_lt hs)
  nlinarith [hS₀ t]

private theorem affine_green_difference {A : Coeff d m} (hA : SmoothCoefficients A)
    {χ : Corrector d m} (hχ : IsCorrector (adjoint A) χ)
    {n : Point d} (hn : ‖n‖ = 1) {u : LiftFunction d m}
    (hu : LiftClass n u) (heu : LiftEquation A n u)
    {V : CylinderCorrector d m} (hV : DirichletLayers A χ n V) (c : Value m) (β : Fin m) :
    let w := affineLift χ n β + layerSum V n β
    let C (z : Arg d) := ∑ i, n i • liftFlux (adjoint A) n (affineLift χ n β) i z
    let G (z : Arg d) := ∑ i, n i • liftFlux (adjoint A) n w i z
    let F (z : Arg d) := ∑ i, n i • liftFlux A n u i z
    let J (z : Arg d) := ∑ i, n i • liftFlux (adjoint A) n (layerSum V n β) i z
    let W (z : Arg d) := w z + z.2 • basis β
    (∀ t ≥ 0, average (fun θ => F (θ,t)) = 0) →
    ∀ t ≥ 0, average (fun θ => inner ℝ (G (θ,0)) (u (θ,0))) -
      inner ℝ (average (fun θ => C (θ,0))) c =
        average (fun θ => inner ℝ (C (θ,t)) (u (θ,t) - c) + inner ℝ (J (θ,t)) (u (θ,t)) -
          inner ℝ (F (θ,t)) (W (θ,t))) := by
  intro w C G F J W hmean0
  let a := affineLift χ n β
  let b := layerSum V n β
  have hA' := adjoint_smooth hA
  have ha : SmoothNear (cylinder d) a :=
    ⟨univ, isOpen_univ, subset_univ _, (affineLift_smooth hχ n β).contDiffOn⟩
  have hb : SmoothNear (cylinder d) b := layerSum_smooth hV β
  have hw : SmoothNear (cylinder d) w := near_add ha hb
  have hpa (t : ℝ) (_ : 0 ≤ t) := affineLift_periodic hχ n β t
  have hpb (t : ℝ) (ht : 0 ≤ t) : Periodic (fun θ => b (θ, t)) := by
    intro θ k
    have h (j : Fin d) := (hV.2 j β).1.1.2.1 t ht θ k
    simp only [b, layerSum, h]
  have hpw (t : ℝ) (ht : 0 ≤ t) : Periodic (fun θ => w (θ, t)) := by
    intro θ k
    change a (θ + lattice k, t) + b (θ + lattice k, t) = a (θ, t) + b (θ, t)
    exact congrArg₂ (· + ·) (hpa t ht θ k) (hpb t ht θ k)
  have hea := affineLift_equation hA' hχ hn β
  have heb := layerSum_equation hA hV β
  have hew := equation_add hA' ha hb hea heb
  have htrace (θ : Point d) : w (θ, 0) = 0 := by
    have h (k : Fin d) := (hV.2 k β).1.2.2 θ
    change a (θ, 0) + b (θ, 0) = 0
    simp [a, b, affineLift, layerSum, shifted, h, Finset.sum_neg_distrib]
  have hpair := conormal_pairing hA hu.1 hw hu.2.1 hpw heu hew
  have hmeanC := normal_flux_mean hA' ha hpa hea
  have hF : SmoothNear (cylinder d) F := normal_flux_smooth (n := n) hA hu.1
  have hC : SmoothNear (cylinder d) C := normal_flux_smooth (n := n) hA' ha
  have hG : SmoothNear (cylinder d) G := normal_flux_smooth (n := n) hA' hw
  have hGadd (z : Arg d) (hz : z ∈ cylinder d) : G z = C z + J z := by
    change (∑ i, n i • liftFlux (adjoint A) n (a + b) i z) = _
    have he (i : Fin d) := flux_add_at (A := adjoint A) (n := n)
      ((smoothNear_at ha hz).differentiableAt (by simp))
      ((smoothNear_at hb hz).differentiableAt (by simp)) i
    simp only [he, smul_add, Finset.sum_add_distrib, C, J, a, b]
  exact pairing_difference hF hG hC hu.1 hw c β hGadd htrace hmean0 hmeanC hpair

private theorem affine_cell_bound {A : Coeff d m} (hA : SmoothCoefficients A)
    {χ : Corrector d m} (hχ : IsCorrector (adjoint A) χ) {n : Point d}
    (hn : ‖n‖ = 1) (β : Fin m) :
    let C (z : Arg d) := ∑ i, n i • liftFlux (adjoint A) n (affineLift χ n β) i z
    ∃ M ≥ 0, ∀ θ t, ‖C (θ,t)‖ ≤ M := by
  intro C
  have hA' := adjoint_smooth hA
  have ha : SmoothNear (cylinder d) (affineLift χ n β) :=
    ⟨univ, isOpen_univ, subset_univ _, (affineLift_smooth hχ n β).contDiffOn⟩
  have hpa (t : ℝ) (_ : 0 ≤ t) := affineLift_periodic hχ n β t
  have hC : SmoothNear (cylinder d) C := normal_flux_smooth (n := n) hA' ha
  obtain ⟨M, hM, hMb⟩ := periodic_bound
    (f := fun θ => C (θ,0)) ⟨sliceSmooth hC le_rfl, fun θ k => by
      unfold C
      exact Finset.sum_congr rfl fun i _ => congrArg (fun v : Value m => n i • v)
        (flux_periodic hA' ha hpa i le_rfl θ k)⟩
  have hCb (θ : Point d) (t : ℝ) : ‖C (θ,t)‖ ≤ M := by
    have he : C (θ,t) = C (shifted n (θ,t),0) := by
      simp only [C, affineLift_flux hχ hn, shifted]
      simp
    rw [he]
    exact hMb _
  exact ⟨M,hM,hCb⟩

private theorem pairing_limit (hslab : LiftGradSlab.Stmt)
    {A : Coeff d m} (hA : SmoothCoefficients A) {χ : Corrector d m}
    (hχ : IsCorrector (adjoint A) χ) {n : Point d} (hn : ‖n‖ = 1)
    {u : LiftFunction d m} (hu : LiftClass n u) (heu : LiftEquation A n u)
    {V : CylinderCorrector d m} (hV : DirichletLayers A χ n V) (c : Value m)
    (hlim : ∀ δ > 0, ∃ T : ℝ, ∀ θ t, T ≤ t → ‖u (θ, t) - c‖ ≤ δ)
    (hgrad : ∀ δ > 0, ∃ T : ℝ, ∀ i k β θ t, T ≤ t →
      ‖liftDeriv n i u (θ, t)‖ ≤ δ ∧ ‖liftDeriv n i (V k β) (θ, t)‖ ≤ δ)
    (β : Fin m) :
    let w := affineLift χ n β + layerSum V n β
    let C (z : Arg d) := ∑ i, n i • liftFlux (adjoint A) n (affineLift χ n β) i z
    let G (z : Arg d) := ∑ i, n i • liftFlux (adjoint A) n w i z
    average (fun θ => inner ℝ (G (θ, 0)) (u (θ, 0))) =
      inner ℝ (average (fun θ => C (θ, 0))) c := by
  intro w C G
  let F (z : Arg d) := ∑ i, n i • liftFlux A n u i z
  let J (z : Arg d) := ∑ i, n i • liftFlux (adjoint A) n (layerSum V n β) i z
  let W (z : Arg d) := w z + z.2 • basis β
  let L := average (fun θ => inner ℝ (G (θ,0)) (u (θ,0)))
  let Q := inner ℝ (average (fun θ => C (θ,0))) c
  have hmeanF : ∀ t ≥ 0, average (fun θ => F (θ,t)) = average (fun θ => F (θ,0)) :=
    normal_flux_mean hA hu.1 hu.2.1 heu
  obtain ⟨K, hK, hAK⟩ := coeff_bound hA
  have hAK' : ∀ y i j α γ, |adjoint A y i j α γ| ≤ K := fun y i j α γ => hAK y j i γ α
  let N := (d : ℝ)^2 * (m : ℝ)^2 * K
  have hN : 0 ≤ N := by dsimp [N]; positivity
  obtain ⟨S, hS, hS₀, hSbound⟩ := grad_envelope hslab hu
  have hFb (θ : Point d) (t : ℝ) (ht : 0 ≤ t) : ‖F (θ,t)‖ ≤ N * S t :=
    conormal_bound hn hK (hS₀ t) hAK (fun i => hSbound i θ t ht)
  have hmeanF0 := vanishing_mean (F := F) hS hS₀ hN hFb hmeanF
  have hmean0 (t : ℝ) (ht : 0 ≤ t) : average (fun θ => F (θ,t)) = 0 :=
    (hmeanF t ht).trans hmeanF0
  obtain ⟨M,hM,hCb⟩ := affine_cell_bound hA hχ hn β
  obtain ⟨R,hR,hWb⟩ := affine_growth hslab hχ hV β
  have hJb := layer_normal_bound hV hK hAK' β
  have hdiff : ∀ t ≥ 0, L - Q = average (fun θ =>
      inner ℝ (C (θ,t)) (u (θ,t) - c) + inner ℝ (J (θ,t)) (u (θ,t)) -
        inner ℝ (F (θ,t)) (W (θ,t))) :=
    affine_green_difference hA hχ hn hu heu hV c β hmean0
  have hJlim : ∀ δ > 0, ∃ T : ℝ, ∀ θ t, T ≤ t → 0 ≤ t → ‖J (θ,t)‖ ≤ N * ((d : ℝ) * δ) := by
    intro δ hδ
    obtain ⟨T,hT⟩ := hgrad δ hδ
    exact ⟨T, fun θ t ht ht₀ => hJb δ hδ.le θ t ht₀ (fun i k => (hT i k β θ t ht).2)⟩
  change L = Q
  exact pairing_error_limit (F := F) (C := C) (J := J) (W := W) (u := u)
    (c := c) (L := L) (Q := Q) hS hS₀ hN hM hR hFb hCb hWb hlim hJlim hdiff

private theorem boundary_normal_factor (hLeaf : LiftLeafCalculus.Stmt)
    (hFactor : BdryFlatDirichletFactor.Stmt)
    {A : Coeff d m} (hA : SmoothCoefficients A) {χ : Corrector d m}
    (hχ : IsCorrector (adjoint A) χ) {n : Point d} {V : CylinderCorrector d m}
    (hV : DirichletLayers A χ n V) (β : Fin m) (θ : Point d) :
    let w := affineLift χ n β + layerSum V n β
    (∑ i, n i • liftFlux (adjoint A) n w i (θ,0)) =
      vec (fun α => (normalBlock (adjoint A θ) n * normalSlope χ V n θ) α β) := by
  intro w
  let a := inner ℝ θ n
  let W : Corrector d m := fun k β x => affineCell χ 1 k β x + liftLeaf n a 0 (V k β) x
  let p := liftLeaf n a 0 w
  have hA' := adjoint_smooth hA
  have hw := near_add (f := affineLift χ n β)
    ⟨univ, isOpen_univ, subset_univ _, (affineLift_smooth hχ n β).contDiffOn⟩
    (layerSum_smooth hV β)
  have hleaf := hLeaf d m (adjoint A) hA' n 0 a hV.1 w hw
  have hp : conormal (adjoint A) n p θ = ∑ i, n i • liftFlux (adjoint A) n w i (θ,0) := by
    have he := (hleaf.2.2.2.2.1 θ rfl).2
    simpa [p] using he
  have heq : p = fun x => (∑ k, n k • W k β x) - a • basis β := by
    funext x
    let t := a - inner ℝ x n
    have hx : shifted n (x + t • n + 0, t) = x := by
      change x + t • n + 0 - t • n = x
      abel
    have hx' : inner ℝ (x + t • n + 0) n = a := by
      rw [add_zero, inner_add_left, real_inner_smul_left, norm_unit_inner n hV.1, mul_one]
      dsimp [t, a]
      ring
    change affineLift χ n β (x + t • n + 0,t) +
      layerSum V n β (x + t • n + 0,t) = _
    rw [affineLift_rep hV.1]
    simp only [hx, hx', layerSum, W, affineCell, inv_one, one_smul, correctedAffine, liftLeaf, t,
      smul_add, Finset.sum_add_distrib]
    abel
  have hW (k : Fin d) : DifferentiableAt ℝ (W k β) θ := by
    have hv := (hLeaf d m (adjoint A) hA' n 0 a hV.1 (V k β) (hV.2 k β).1.1.1).1
    have hh := (smoothNear_at hv (show inner ℝ θ n ≤ a from le_rfl)).differentiableAt (by simp)
    have hc := (correctedAffine_smooth hχ k β).differentiable (by simp) θ
    have he : W k β = correctedAffine χ k β + liftLeaf n a 0 (V k β) := by
      funext x
      simp [W, affineCell, correctedAffine]
    rw [he]
    exact hc.add hh
  have hder (j : Fin d) : derivCoord j p θ = ∑ k, n k • derivCoord j (W k β) θ := by
    rw [heq, derivCoord, fderiv_sub_const]
    change fderiv ℝ (fun x => ∑ k, (n k • W k β) x) θ (basis j) = _
    rw [fderiv_fun_sum (fun k _ => (hW k).const_smul (n k)), sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [fderiv_const_smul (hW k), smul_apply]
    rfl
  have hflux (i : Fin d) : flux (adjoint A) p i θ = ∑ k, n k • flux (adjoint A) (W k β) i θ := by
    apply PiLp.ext
    intro α
    simp only [flux, vec_coord, hder, sum_coord, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    let F (j k : Fin d) (γ : Fin m) :=
      adjoint A θ i j α γ * (n k * derivCoord j (W k β) θ γ)
    change (∑ j, ∑ γ, ∑ k, F j k γ) = _
    calc
      _ = ∑ j, ∑ k, ∑ γ, F j k γ := Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ k, ∑ j, ∑ γ, F j k γ := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro γ _
        dsimp [F]
        ring
  rw [← hp]
  have hnormal : conormal (adjoint A) n p θ = bdryNormalFactor (adjoint A) W n β θ := by
    simp only [conormal, bdryNormalFactor, hflux, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by
      rw [smul_smul, smul_smul, mul_comm]
  rw [hnormal]
  have H := hFactor A χ V n a 1 hA hχ hV zero_lt_one θ rfl β
  have he : oscillating (adjoint A) 1 = adjoint A := by funext x; simp [oscillating]
  rw [he] at H
  simpa [W] using H

private theorem normalBlock_adjoint (A : Coeff d m) (n θ : Point d) :
    normalBlock (adjoint A θ) n = (normalBlock (A θ) n).transpose := by
  ext α β
  simp only [normalBlock, Matrix.of_apply, Matrix.transpose_apply, adjoint]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem effective_normal_mean {A : Coeff d m} {χ χstar : Corrector d m}
    {H : Tensor d m} (hA : SmoothCoefficients A) (hc : HasCells A χ χstar H)
    {n : Point d} (hn : ‖n‖ = 1) (β : Fin m) :
    let C (z : Arg d) := ∑ i, n i • liftFlux (adjoint A) n (affineLift χstar n β) i z
    average (fun θ => C (θ,0)) = vec (fun α => normalBlock H n β α) := by
  intro C
  have hχ := hc.2.1
  have hA' := adjoint_smooth hA
  have hi (i k : Fin d) : Integrable (flux (adjoint A) (correctedAffine χstar k β) i) (torus d) := by
    exact ((flux_cell_smooth hA' (correctedAffine_smooth hχ k β) i).continuous.continuousOn.integrableOn_compact
      (phaseBox_compact d)).mono_set (cell_subset_phaseBox d)
  have he : C ∘ (fun θ : Point d => (θ, (0 : ℝ))) =
      fun θ => ∑ i, n i • ∑ k, n k • flux (adjoint A) (correctedAffine χstar k β) i θ := by
    funext θ
    simp [C, affineLift_flux hχ hn, shifted]
  change (∫ θ, C (θ,0) ∂torus d) = _
  change (∫ θ, (C ∘ (fun θ : Point d => (θ, (0 : ℝ)))) θ ∂torus d) = _
  rw [he]
  let F (i : Fin d) (θ : Point d) := ∑ k, n k • flux (adjoint A) (correctedAffine χstar k β) i θ
  change (∫ θ, ∑ i, n i • F i θ ∂torus d) = _
  have hF (i : Fin d) : Integrable (fun θ => n i • F i θ) (torus d) :=
    (integrable_finsetSum _ (fun k _ => (hi i k).smul (n k))).smul (n i)
  rw [integral_finsetSum _ (fun i _ => hF i)]
  simp only [integral_smul]
  have hsum (i : Fin d) :
      (∫ θ, ∑ k, n k • flux (adjoint A) (correctedAffine χstar k β) i θ ∂torus d) =
      ∑ k, n k • average (flux (adjoint A) (correctedAffine χstar k β) i) := by
    let P (k : Fin d) (θ : Point d) := n k • flux (adjoint A) (correctedAffine χstar k β) i θ
    have hp (k : Fin d) : Integrable (P k) (torus d) := (hi i k).smul (n k)
    change (∫ θ, ∑ k, P k θ ∂torus d) = _
    rw [integral_finsetSum _ (fun k _ => hp k)]
    dsimp [P]
    simp [average, integral_smul]
  change (∑ i, n i • ∫ θ, F i θ ∂torus d) = _
  simp only [F, hsum]
  apply PiLp.ext
  intro α
  simp only [sum_coord, PiLp.smul_apply, smul_eq_mul, vec_coord, normalBlock, Matrix.of_apply]
  have heff (i k : Fin d) :
      average (flux (adjoint A) (correctedAffine χstar k β) i) α = H k i β α := by
    have h := congrArg (fun B : Coeff d m => B 0 i k α β) hc.2.2.2.2.2.2.2.1
    change (effective (adjoint A) χstar i k) α β = H k i β α at h
    rw [← h]
    exact ((EuclideanSpace.proj α : Value m →L[ℝ] ℝ).integral_comp_comm (hi i k)).symm
  simp_rw [heff, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

/-- The adjoint affine pairing yields the primal normal-block equation.
SZ17 L668–672, with the inverse and transpose arranged as in AKMP L1030–1043. -/
public theorem LiftDirichletTailFormula.of_inputs (hslab : LiftGradSlab.Stmt)
    (hLeaf : LiftLeafCalculus.Stmt) (hFactor : BdryFlatDirichletFactor.Stmt) :
    LiftDirichletTailFormula.Stmt := by
  intro d m A χ χstar H hA hc n hn g u V c hu hV hlim hgrad
  let B := normalBlock H n
  let G (β : Fin m) (θ : Point d) :=
    ∑ i, n i • liftFlux (adjoint A) n (affineLift χstar n β + layerSum V n β) i (θ,0)
  let f (θ : Point d) := vec (fun β => inner ℝ (G β θ) (g θ))
  have hχ := hc.2.1
  have hg : Continuous g := by
    rw [show g = fun θ => u (θ,0) from (funext hu.2.2).symm]
    exact (sliceSmooth hu.1.1 le_rfl).continuous
  have hG (β : Fin m) : Continuous (G β) := by
    have ha : SmoothNear (cylinder d) (affineLift χstar n β) :=
      ⟨univ, isOpen_univ, subset_univ _, (affineLift_smooth hχ n β).contDiffOn⟩
    exact (sliceSmooth (normal_flux_smooth (n := n) (adjoint_smooth hA)
      (near_add ha (layerSum_smooth hV β))) le_rfl).continuous
  have hf : Continuous f := (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).comp
    (continuous_pi fun β => (hG β).inner hg)
  have hfi : Integrable f (torus d) :=
    (hf.continuousOn.integrableOn_compact (phaseBox_compact d)).mono_set (cell_subset_phaseBox d)
  have hmean (β : Fin m) : average (fun θ => f θ β) = B.mulVec (fun γ => c γ) β := by
    have h := pairing_limit hslab hA hχ hn.1 hu.1 hu.2.1 hV c hlim hgrad β
    change average (fun θ => inner ℝ (G β θ) (u (θ,0))) = _ at h
    simp only [hu.2.2, effective_normal_mean hA hc hn.1 β] at h
    change average (fun θ => inner ℝ (G β θ) (g θ)) =
      inner ℝ (vec (fun α => normalBlock H n β α)) c at h
    simpa only [f, B, vec_coord, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.mulVec, dotProduct, mul_comm] using h
  have hfac (θ : Point d) : (fun β => f θ β) =
      ((normalSlope χstar V n θ).transpose * normalBlock (A θ) n).mulVec (fun γ => g θ γ) := by
    funext β
    have h := boundary_normal_factor hLeaf hFactor hA hχ hV β θ
    change G β θ = _ at h
    simp only [f, vec_coord, h, normalBlock_adjoint, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hinv : IsUnit B.det := by
    obtain ⟨ℓ, hℓ, he, hb⟩ := hc.2.2.2.2.2.2.2.2
    exact hb n hn.1
  let q := dirichletIntegrand A H χstar V n g
  have hq (θ : Point d) (α : Fin m) :
      q θ α = ∑ β, B⁻¹ α β * f θ β := by
    change ((B⁻¹ * (normalSlope χstar V n θ).transpose * normalBlock (A θ) n).mulVec
      (fun γ => g θ γ)) α = _
    rw [mul_assoc, ← Matrix.mulVec_mulVec, ← hfac]
    rfl
  have hqc : Continuous q := by
    change Continuous (fun θ => vec (fun α => q θ α))
    apply (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).comp
    apply continuous_pi
    intro α
    simp_rw [hq]
    exact continuous_finsetSum _ fun β _ => continuous_const.mul
      ((PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) β).comp hf)
  have hqi : Integrable q (torus d) :=
    (hqc.continuousOn.integrableOn_compact (phaseBox_compact d)).mono_set (cell_subset_phaseBox d)
  refine ⟨hqi, ?_⟩
  apply PiLp.ext
  intro α
  have hcomm := ((EuclideanSpace.proj α : Value m →L[ℝ] ℝ).integral_comp_comm hqi)
  change (∫ θ, q θ α ∂torus d) = (average q) α at hcomm
  rw [← hcomm]
  simp_rw [hq]
  let P (β : Fin m) (θ : Point d) := B⁻¹ α β * f θ β
  have hp (β : Fin m) : Integrable (P β) (torus d) :=
    (((EuclideanSpace.proj β : Value m →L[ℝ] ℝ).integrable_comp hfi).const_mul _)
  change c α = ∫ θ, ∑ β, P β θ ∂torus d
  rw [integral_finsetSum _ (fun β _ => hp β)]
  dsimp [P]
  simp only [integral_const_mul]
  change c α = ∑ β, B⁻¹ α β * average (fun θ => f θ β)
  simp_rw [hmean]
  change c α = (B⁻¹.mulVec (B.mulVec (fun γ => c γ))) α
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hinv, Matrix.one_mulVec]

end BoundaryLayers
