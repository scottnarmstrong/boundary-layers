/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Kernel
public import BoundaryLayers.Proofs.Regularity.Series.CapInverse
public import BoundaryLayers.Proofs.Regularity.Series.Poles
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! Sums of kernel series, and products with smooth functions of the normal and the phase. -/

open Set Metric
open scoped ContDiff RealInnerProductSpace

namespace BoundaryLayers.KernelTools

variable {D : ℕ}

/-- The tangential radius and the radial coordinate of the cap point, from polar coordinates. -/
private noncomputable def capCoords (z : ℝ × Point D) : ℝ × Point D :=
  (√(1 - ‖(z.1 * ‖z.2‖⁻¹) • z.2‖ ^ 2), (z.1 * ‖z.2‖⁻¹) • z.2)

private def capDomain (D : ℕ) : Set (ℝ × Point D) :=
  {z | |z.1| < 7 / 8 ∧ 1 / 4 < ‖z.2‖ ∧ ‖z.2‖ < 3}

private theorem isOpen_capDomain : IsOpen (capDomain D) := by
  have h1 : IsOpen {z : ℝ × Point D | |z.1| < 7 / 8} :=
    isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  have h2 : IsOpen {z : ℝ × Point D | 1 / 4 < ‖z.2‖} :=
    isOpen_lt continuous_const (continuous_norm.comp continuous_snd)
  have h3 : IsOpen {z : ℝ × Point D | ‖z.2‖ < 3} :=
    isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  exact h1.inter (h2.inter h3)

private theorem contDiffOn_capCoords : ContDiffOn ℝ ∞ (capCoords (D := D)) (capDomain D) := by
  intro z hz
  have h2 : 0 < ‖z.2‖ := by have := hz.2.1; linarith
  have hu : ContDiffAt ℝ ∞ (fun w : ℝ × Point D => (w.1 * ‖w.2‖⁻¹) • w.2) z :=
    (contDiffAt_fst.mul (((contDiffAt_norm ℝ (norm_pos_iff.mp h2)).comp z contDiffAt_snd).inv
      h2.ne')).smul contDiffAt_snd
  have hn : ‖(z.1 * ‖z.2‖⁻¹) • z.2‖ = |z.1| := by
    rw [norm_smul, norm_mul, norm_inv, norm_norm, mul_assoc, inv_mul_cancel₀ h2.ne', mul_one,
      Real.norm_eq_abs]
  have hpos : 0 < 1 - ‖(z.1 * ‖z.2‖⁻¹) • z.2‖ ^ 2 := by
    rw [hn]
    have := pow_lt_pow_left₀ (hz.1.trans (by norm_num : (7 : ℝ) / 8 < 1)) (abs_nonneg _) two_ne_zero
    linarith
  exact (((contDiffAt_const.sub (hu.norm_sq ℝ)).sqrt hpos.ne').prodMk hu).contDiffWithinAt

private theorem capCoords_bound (D i : ℕ) : ∃ H : ℝ, 0 ≤ H ∧ ∀ z : ℝ × Point D,
    0 ≤ z.1 → z.1 ≤ 3 / 4 → 1 / 2 ≤ ‖z.2‖ → ‖z.2‖ ≤ 2 →
    z ∈ capDomain D ∧ ‖iteratedFDerivWithin ℝ i capCoords (capDomain D) z‖ ≤ H := by
  let K : Set (ℝ × Point D) := Icc 0 (3 / 4) ×ˢ (closedBall 0 2 ∩ {θ | 1 / 2 ≤ ‖θ‖})
  have hK : IsCompact K := isCompact_Icc.prod
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm))
  have hsub : K ⊆ capDomain D := by
    rintro z ⟨h1, h2, h3⟩
    rw [mem_closedBall_zero_iff] at h2
    change 1 / 2 ≤ ‖z.2‖ at h3
    refine ⟨?_, by linarith, by linarith⟩
    rw [abs_of_nonneg h1.1]
    linarith [h1.2]
  obtain ⟨H, hH⟩ := hK.exists_bound_of_continuousOn
    ((contDiffOn_capCoords.continuousOn_iteratedFDerivWithin (m := i) (by exact_mod_cast le_top)
      isOpen_capDomain.uniqueDiffOn).mono hsub)
  refine ⟨max H 0, le_max_right _ _, fun z h1 h2 h3 h4 => ?_⟩
  have hz : z ∈ K := ⟨⟨h1, h2⟩, mem_closedBall_zero_iff.2 h4, h3⟩
  exact ⟨hsub hz, (hH z hz).trans (le_max_left _ _)⟩

private theorem norm_iteratedFDeriv_clm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {i : ℕ} (hi : 1 ≤ i) (x : E) :
    ‖iteratedFDeriv ℝ i L x‖ ≤ ‖L‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ L = fun _ => L from funext fun _ => L.fderiv]
  rcases eq_or_ne m 0 with rfl | hm
  · rw [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne hm]
    simp

/-- The bounds of the map from polar coordinates and phase to normal and phase do not depend on
    the pole. -/
private theorem capMap_bound (D : ℕ) : ∃ G : ℕ → ℝ, (∀ n, 1 ≤ G n) ∧
    ∀ (ν : Point (D + 1)) (e : Point D →ₗᵢ[ℝ] Point (D + 1)), ‖ν‖ = 1 →
    ∀ (n i : ℕ), 1 ≤ i → i ≤ n → ∀ z : (ℝ × Point D) × Point (D + 1),
      0 < z.1.1 → z.1.1 < 3 / 4 → 1 / 2 < ‖z.1.2‖ → ‖z.1.2‖ < 2 →
      ∀ S : Set ((ℝ × Point D) × Point (D + 1)), IsOpen S → z ∈ S → S ⊆ Prod.fst ⁻¹' capDomain D →
      ‖iteratedFDerivWithin ℝ i (fun w : (ℝ × Point D) × Point (D + 1) =>
        (capPoint ν e ((w.1.1 * ‖w.1.2‖⁻¹) • w.1.2), w.2)) S z‖ ≤ G n := by
  choose H hH0 hH using capCoords_bound D
  refine ⟨fun n => 2 * (∑ i ∈ Finset.range (n + 1), H i) + 1,
    fun n => le_add_of_nonneg_left (mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ => hH0 i)),
    fun ν e hν n i hi hin z h1 h2 h3 h4 S hS hzS hSsub => ?_⟩
  let Φ : (ℝ × Point D) →L[ℝ] Point (D + 1) × Point (D + 1) :=
    (ContinuousLinearMap.inl ℝ _ _).comp ((ContinuousLinearMap.fst ℝ ℝ (Point D)).smulRight ν +
      e.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ (Point D)))
  let R : ((ℝ × Point D) × Point (D + 1)) →L[ℝ] Point (D + 1) × Point (D + 1) :=
    (ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.snd ℝ (ℝ × Point D) _)
  let π := ContinuousLinearMap.fst ℝ (ℝ × Point D) (Point (D + 1))
  have hΦ : ‖Φ‖ ≤ 2 := by
    refine Φ.opNorm_le_bound zero_le_two fun w => ?_
    have h : ‖Φ w‖ = ‖w.1 • ν + e w.2‖ := by
      change ‖(w.1 • ν + e w.2, (0 : Point (D + 1)))‖ = _
      rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    rw [h]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, hν, mul_one, e.norm_map, two_mul]
    exact add_le_add (norm_fst_le w) (norm_snd_le w)
  have hR : ‖R‖ ≤ 1 := by
    refine R.opNorm_le_bound zero_le_one fun w => ?_
    have h : ‖R w‖ = ‖w.2‖ := by
      change ‖((0 : Point (D + 1)), w.2)‖ = _
      rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    rw [h, one_mul]
    exact norm_snd_le w
  obtain ⟨hz, hbound⟩ := hH i z.1 h1.le h2.le h3.le h4.le
  have hπS : IsOpen (π ⁻¹' capDomain D) := isOpen_capDomain.preimage π.continuous
  have hfst : ContDiffOn ℝ ∞ (capCoords ∘ π) S :=
    contDiffOn_capCoords.comp π.contDiff.contDiffOn hSsub
  have hA : ‖iteratedFDerivWithin ℝ i (capCoords ∘ π) S z‖ ≤ H i := by
    have hr := π.iteratedFDerivWithin_comp_right (contDiffOn_capCoords (D := D))
      isOpen_capDomain.uniqueDiffOn hπS.uniqueDiffOn (x := z) hz (i := i) (by exact_mod_cast le_top)
    rw [iteratedFDerivWithin_of_isOpen i hπS (show z ∈ π ⁻¹' capDomain D from hz)] at hr
    rw [iteratedFDerivWithin_of_isOpen i hS hzS, hr]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans hbound
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      fun _ _ => ContinuousLinearMap.norm_fst_le _ _ _
  have hfun : (fun w : (ℝ × Point D) × Point (D + 1) =>
      (capPoint ν e ((w.1.1 * ‖w.1.2‖⁻¹) • w.1.2), w.2)) = Φ ∘ (capCoords ∘ π) + R := by
    funext w
    refine Prod.ext ?_ ?_
    · change _ = _ + (0 : Point (D + 1))
      rw [add_zero]
      rfl
    · change _ = (0 : Point (D + 1)) + w.2
      rw [zero_add]
  have hcomp : ContDiffOn ℝ ∞ (Φ ∘ (capCoords ∘ π)) S := Φ.contDiff.comp_contDiffOn hfst
  rw [hfun, iteratedFDerivWithin_add_apply (hcomp.contDiffWithinAt hzS |>.of_le
      (by exact_mod_cast le_top)) (R.contDiff.contDiffWithinAt.of_le (by exact_mod_cast le_top))
    hS.uniqueDiffOn hzS]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Φ.norm_iteratedFDerivWithin_comp_left (hfst.contDiffWithinAt hzS) hS.uniqueDiffOn hzS
      (by exact_mod_cast le_top)).trans ?_
    refine mul_le_mul hΦ (hA.trans ?_) (norm_nonneg _) zero_le_two
    exact Finset.single_le_sum (fun l _ => hH0 l) (Finset.mem_range.2 (Nat.lt_succ_of_le hin))
  · rw [iteratedFDerivWithin_of_isOpen i hS hzS]
    exact (norm_iteratedFDeriv_clm_le R hi z).trans hR

private theorem isOpen_polarDomain : IsOpen (polarDomain (Point D)) :=
  isOpen_Ioi.prod ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const))

private theorem capCone_add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ν : Point (D + 1)) (e : Point D →ₗᵢ[ℝ] Point (D + 1)) (B B' : ℝ × Point D → V)
    (x : Point (D + 1)) :
    capCone ν e (fun z => B z + B' z) x = capCone ν e B x + capCone ν e B' x := by
  unfold capCone cone
  split_ifs <;> simp [smul_add]

/-- Multiplication of a cone by a function of the normal and the phase. -/
private theorem capCone_mul {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup W'] [NormedSpace ℝ W']
    {ν : Point (D + 1)} {e : Point D →ₗᵢ[ℝ] Point (D + 1)} (hν : ‖ν‖ = 1) (he : ∀ y, ⟪ν, e y⟫ = 0)
    (a : Point (D + 1) × Point (D + 1) → W →L[ℝ] W') (B : ℝ × Point D → W) {x : Point (D + 1)}
    (hx : ‖x‖ = 1) (y : Point (D + 1)) :
    capCone ν e (fun z => a (capPoint ν e ((z.1 * ‖z.2‖⁻¹) • z.2), y) (B z)) x
      = a (x, y) (capCone ν e B x) := by
  unfold capCone cone
  split_ifs with h
  · simp only [sub_zero]
    set w := e.toContinuousLinearMap.adjoint x with hw
    rcases eq_or_ne w 0 with h0 | h0
    · simp [h0]
    have hn : ‖‖w‖⁻¹ • w‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
    have hu : (‖w‖ * ‖‖w‖⁻¹ • w‖⁻¹) • (‖w‖⁻¹ • w) = w := by
      rw [hn, inv_one, mul_one, smul_inv_smul₀ (norm_ne_zero_iff.2 h0)]
    have hc : capPoint ν e w = x := Series.capPoint_adjoint hν he hx h
    rw [hu, hc, map_smul]
  · rw [map_zero]

end BoundaryLayers.KernelTools

namespace BoundaryLayers

open KernelTools

/-- Kernel series are closed under sums and under multiplication with smooth
functions of the normal and the phase. -/
public theorem RegKernelAlgebra.proof : RegKernelAlgebra.Stmt := by
  intro D C C' c
  obtain ⟨G, hG1, hG⟩ := capMap_bound D
  let cm : ℕ → ℝ := fun n => ∑ l ∈ Finset.range (n + 1), |c l|
  let A : ℕ → ℝ := fun n => n.factorial * cm n * G n ^ n
  let P : ℕ → ℕ → ℝ := fun j N =>
    ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * A i * |C (j - i) N|
  let Q : ℕ → ℝ := fun j => ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * |c i| * |C (j - i) 0|
  have hcm (n : ℕ) : 0 ≤ cm n := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hG0 (n : ℕ) : 0 ≤ G n := zero_le_one.trans (hG1 n)
  have hA (n : ℕ) : 0 ≤ A n := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hcm n)) (pow_nonneg
      (hG0 n) _)
  have hP (j N : ℕ) : 0 ≤ P j N := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA i)) (abs_nonneg _)
  have hQ (j : ℕ) : 0 ≤ Q j := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) (abs_nonneg _)
  refine ⟨fun j N => |C j N| + |C' j N| + P j N + Q j + |c j|, ?_⟩
  intro W W' _ _ _ _ _ _ e he
  have hshell : IsOpen (shell (D + 1) ×ˢ (univ : Set (Point (D + 1)))) :=
    (Series.isOpen_shell _).prod isOpen_univ
  have hpolar : IsOpen (polarDomain (Point D) ×ˢ (univ : Set (Point (D + 1)))) :=
    isOpen_polarDomain.prod isOpen_univ
  have hinv (k : Fin (D + 1) → ℤ) (N : ℕ) : 0 ≤ (‖lattice k‖ ^ N)⁻¹ :=
    inv_nonneg.2 (pow_nonneg (norm_nonneg _) _)
  have hadd {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
      [NormedSpace ℝ V] (f g : E → V) (S : Set E) (hS : IsOpen S) (hf : ContDiffOn ℝ ∞ f S)
      (hg : ContDiffOn ℝ ∞ g S) (j : ℕ) (z : E) (hz : z ∈ S) :
      ‖iteratedFDeriv ℝ j (fun w => f w + g w) z‖
        ≤ ‖iteratedFDeriv ℝ j f z‖ + ‖iteratedFDeriv ℝ j g z‖ := by
    rw [show (fun w => f w + g w) = f + g from rfl,
      iteratedFDeriv_add_apply ((hf.contDiffAt (hS.mem_nhds hz)).of_le (by exact_mod_cast le_top))
        ((hg.contDiffAt (hS.mem_nhds hz)).of_le (by exact_mod_cast le_top))]
    exact norm_add_le _ _
  refine ⟨?_, ?_, ?_⟩
  · intro K K' K₀ K₀' B B' h h'
    refine ⟨fun z => K₀ z + K₀' z, fun k z => B k z + B' k z, ?_⟩
    have hC (j N : ℕ) : C j N + C' j N ≤ |C j N| + |C' j N| + P j N + Q j + |c j| := by
      linarith [le_abs_self (C j N), le_abs_self (C' j N), hP j N, hQ j, abs_nonneg (c j)]
    constructor
    · exact h.smooth.add h'.smooth
    · intro j z hz
      exact (hadd _ _ _ hshell h.smooth h'.smooth j z hz).trans
        ((add_le_add (h.bound j z hz) (h'.bound j z hz)).trans (hC j 0))
    · intro x y z
      change K₀ (x, y + lattice z) + K₀' (x, y + lattice z) = K₀ (x, y) + K₀' (x, y)
      rw [show K₀ (x, y + lattice z) = K₀ (x, y) from h.periodic x y z,
        show K₀' (x, y + lattice z) = K₀' (x, y) from h'.periodic x y z]
    · intro k hk
      exact (h.profile k hk).add (h'.profile k hk)
    · intro k hk j N z hz
      refine (hadd _ _ _ hpolar (h.profile k hk) (h'.profile k hk) j z hz).trans ?_
      refine (add_le_add (h.profile_bound k hk j N z hz) (h'.profile_bound k hk j N z hz)).trans ?_
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (hC j N) (hinv k N)
    · intro k z y w
      change B k (z, y + lattice w) + B' k (z, y + lattice w) = B k (z, y) + B' k (z, y)
      rw [show B k (z, y + lattice w) = B k (z, y) from h.profile_periodic k z y w,
        show B' k (z, y + lattice w) = B' k (z, y) from h'.profile_periodic k z y w]
    · intro k hk z hz hr y
      rw [h.support k hk z hz hr y, h'.support k hk z hz hr y, add_zero]
    · intro x hx y
      have hs := (h.hasSum x hx y).add (h'.hasSum x hx y)
      simp only [capCone_add]
      rwa [add_sub_add_comm]
  · intro a K K₀ B ha hab hap h
    refine ⟨fun z => a z (K₀ z), fun k z =>
      a (capPoint (direction k) (e k) ((z.1.1 * ‖z.1.2‖⁻¹) • z.1.2), z.2) (B k z), ?_⟩
    have hprod : ∀ k, PrimitiveVector k → ∀ z ∈ polarDomain (Point D) ×ˢ (univ : Set (Point (D
        + 1))),
        ContDiffAt ℝ ∞ (fun w : (ℝ × Point D) × Point (D + 1) =>
          a (capPoint (direction k) (e k) ((w.1.1 * ‖w.1.2‖⁻¹) • w.1.2), w.2) (B k w)) z ∧
        ∀ j N, ‖iteratedFDeriv ℝ j (fun w : (ℝ × Point D) × Point (D + 1) =>
          a (capPoint (direction k) (e k) ((w.1.1 * ‖w.1.2‖⁻¹) • w.1.2), w.2) (B k w)) z‖
            ≤ P j N * (‖lattice k‖ ^ N)⁻¹ := by
      intro k hk z hz
      have hν : ‖direction k‖ = 1 := Series.norm_direction hk
      by_cases hr : z.1.1 < 3 / 4
      swap
      · have hev : (fun w : (ℝ × Point D) × Point (D + 1) =>
            a (capPoint (direction k) (e k) ((w.1.1 * ‖w.1.2‖⁻¹) • w.1.2), w.2) (B k w))
              =ᶠ[nhds z] fun _ => 0 := by
          have hO : IsOpen ({w : (ℝ × Point D) × Point (D + 1) | 1 / 2 < w.1.1} ∩
              polarDomain (Point D) ×ˢ univ) :=
            (isOpen_lt continuous_const (by fun_prop)).inter hpolar
          filter_upwards [hO.mem_nhds ⟨show 1 / 2 < z.1.1 by linarith [not_lt.1 hr], hz⟩]
            with w hw
          have hb : B k w = 0 := h.support k hk w.1 hw.2.1 (le_of_lt hw.1) w.2
          rw [hb, map_zero]
        refine ⟨contDiffAt_const.congr_of_eventuallyEq hev, fun j N => ?_⟩
        have h0 : iteratedFDeriv ℝ j (fun _ : (ℝ × Point D) × Point (D + 1) => (0 : W')) z = 0 := by
          rw [show (fun _ : (ℝ × Point D) × Point (D + 1) => (0 : W')) = 0 from rfl,
            iteratedFDeriv_zero, Pi.zero_apply]
        rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds, h0, norm_zero]
        exact mul_nonneg (hP j N) (hinv k N)
      let S : Set ((ℝ × Point D) × Point (D + 1)) :=
        {w | w.1.1 < 3 / 4} ∩ polarDomain (Point D) ×ˢ univ
      have hS : IsOpen S := (isOpen_lt (by fun_prop) continuous_const).inter hpolar
      have hzS : z ∈ S := ⟨hr, hz⟩
      have hSsub : S ⊆ Prod.fst ⁻¹' capDomain D := by
        rintro w ⟨hw1, ⟨hw2, hw3⟩, -⟩
        change w.1.1 < 3 / 4 at hw1
        change 0 < w.1.1 at hw2
        refine ⟨?_, by linarith [hw3.1], by linarith [hw3.2]⟩
        rw [abs_of_pos hw2]
        linarith
      let p : (ℝ × Point D) × Point (D + 1) → Point (D + 1) × Point (D + 1) := fun w =>
        (capPoint (direction k) (e k) ((w.1.1 * ‖w.1.2‖⁻¹) • w.1.2), w.2)
      have hp : ContDiffOn ℝ ∞ p S := by
        refine ContDiffOn.prodMk ?_ contDiffOn_snd
        intro w hw
        have hθ : 0 < ‖w.1.2‖ := by have := hw.2.1.2.1; linarith
        have hu : ContDiffAt ℝ ∞ (fun v : (ℝ × Point D) × Point (D + 1) =>
            (v.1.1 * ‖v.1.2‖⁻¹) • v.1.2) w :=
          (contDiffAt_fst.fst.mul (((contDiffAt_norm ℝ (norm_pos_iff.mp hθ)).comp w
            contDiffAt_fst.snd).inv hθ.ne')).smul contDiffAt_fst.snd
        have hball : (w.1.1 * ‖w.1.2‖⁻¹) • w.1.2 ∈ ball (0 : Point D) 1 := by
          rw [mem_ball_zero_iff, norm_smul, norm_mul, norm_inv, norm_norm, mul_assoc,
            inv_mul_cancel₀ hθ.ne', mul_one, Real.norm_of_nonneg (le_of_lt hw.2.1.1)]
          have : w.1.1 < 3 / 4 := hw.1
          linarith
        exact (((Series.contDiffOn_capPoint (direction k) (e k)).contDiffAt
          (isOpen_ball.mem_nhds hball)).comp w hu).contDiffWithinAt
      have hmaps : MapsTo p S (shell (D + 1) ×ˢ univ) := by
        intro w hw
        have hθ : 0 < ‖w.1.2‖ := by have := hw.2.1.2.1; linarith
        have hle : ‖(w.1.1 * ‖w.1.2‖⁻¹) • w.1.2‖ ≤ 1 := by
          rw [norm_smul, norm_mul, norm_inv, norm_norm, mul_assoc,
            inv_mul_cancel₀ hθ.ne', mul_one, Real.norm_of_nonneg (le_of_lt hw.2.1.1)]
          have : w.1.1 < 3 / 4 := hw.1
          linarith
        have h1 := Series.norm_capPoint hν (he k) hle
        refine ⟨?_, mem_univ _⟩
        change 1 / 2 < ‖capPoint _ _ _‖ ∧ ‖capPoint _ _ _‖ < 2
        rw [h1]
        norm_num
      have hap' : ContDiffOn ℝ ∞ (a ∘ p) S := ha.comp hp hmaps
      have hB : ContDiffOn ℝ ∞ (B k) S := (h.profile k hk).mono inter_subset_right
      have hall : ContDiffOn ℝ ∞ (fun w => (a ∘ p) w (B k w)) S := hap'.clm_apply hB
      refine ⟨hall.contDiffAt (hS.mem_nhds hzS), fun j N => ?_⟩
      change ‖iteratedFDeriv ℝ j (fun w => (a ∘ p) w (B k w)) z‖ ≤ _
      rw [← iteratedFDerivWithin_of_isOpen j hS hzS]
      refine (norm_iteratedFDerivWithin_clm_apply hap' hB hS.uniqueDiffOn hzS
        (by exact_mod_cast le_top)).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 : ‖iteratedFDerivWithin ℝ i (a ∘ p) S z‖ ≤ A i := by
        refine norm_iteratedFDerivWithin_comp_le ha hp (by exact_mod_cast le_top)
          hshell.uniqueDiffOn hS.uniqueDiffOn hmaps hzS (fun l hl => ?_) (fun l hl hli => ?_)
        · rw [iteratedFDerivWithin_of_isOpen l hshell (hmaps hzS)]
          exact (hab l _ (hmaps hzS)).trans ((le_abs_self _).trans
            (Finset.single_le_sum (f := fun l => |c l|) (fun _ _ => abs_nonneg _)
              (Finset.mem_range.2 (Nat.lt_succ_of_le hl))))
        · exact (hG (direction k) (e k) hν i l hl hli z hz.1.1 hr hz.1.2.1 hz.1.2.2 S hS hzS
            hSsub).trans (le_self_pow₀ (hG1 i) (by omega))
      have h2 : ‖iteratedFDerivWithin ℝ (j - i) (B k) S z‖
          ≤ |C (j - i) N| * (‖lattice k‖ ^ N)⁻¹ := by
        rw [iteratedFDerivWithin_of_isOpen _ hS hzS]
        exact (h.profile_bound k hk (j - i) N z hz).trans
          (mul_le_mul_of_nonneg_right (le_abs_self _) (hinv k N))
      rw [mul_assoc ((j.choose i : ℝ) * A i)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (hA i))
    constructor
    · exact ha.clm_apply h.smooth
    · intro j z hz
      rw [← iteratedFDerivWithin_of_isOpen j hshell hz]
      refine (norm_iteratedFDerivWithin_clm_apply ha h.smooth hshell.uniqueDiffOn hz
        (by exact_mod_cast le_top)).trans ?_
      have hQj : Q j ≤ |C j 0| + |C' j 0| + P j 0 + Q j + |c j| := by
        linarith [abs_nonneg (C j 0), abs_nonneg (C' j 0), hP j 0, abs_nonneg (c j)]
      refine le_trans (Finset.sum_le_sum fun i _ => ?_) hQj
      rw [iteratedFDerivWithin_of_isOpen _ hshell hz, iteratedFDerivWithin_of_isOpen _ hshell hz]
      exact mul_le_mul (mul_le_mul_of_nonneg_left ((hab i z hz).trans (le_abs_self _))
          (Nat.cast_nonneg _)) ((h.bound (j - i) z hz).trans (le_abs_self _)) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
    · intro x y z
      change a (x, y + lattice z) (K₀ (x, y + lattice z)) = a (x, y) (K₀ (x, y))
      rw [show a (x, y + lattice z) = a (x, y) from hap x y z,
        show K₀ (x, y + lattice z) = K₀ (x, y) from h.periodic x y z]
    · intro k hk z hz
      exact (hprod k hk z hz).1.contDiffWithinAt
    · intro k hk j N z hz
      refine ((hprod k hk z hz).2 j N).trans (mul_le_mul_of_nonneg_right ?_ (hinv k N))
      linarith [abs_nonneg (C j N), abs_nonneg (C' j N), hQ j, abs_nonneg (c j)]
    · intro k z y w
      change a (_, y + lattice w) (B k (z, y + lattice w)) = a (_, y) (B k (z, y))
      rw [show ∀ n, a (n, y + lattice w) = a (n, y) from fun n => hap n y w,
        show B k (z, y + lattice w) = B k (z, y) from h.profile_periodic k z y w]
    · intro k hk z hz hr y
      rw [h.support k hk z hz hr y, map_zero]
    · intro x hx y
      have hs := (h.hasSum x hx y).mapL (a (x, y))
      rw [map_sub] at hs
      convert hs using 2 with k
      exact capCone_mul (Series.norm_direction k.2) (he k.1) a (fun z => B k.1 (z, y)) hx y
  · intro a ha hab hap
    refine ⟨a, fun _ _ => 0, ?_⟩
    constructor
    · exact ha
    · intro j z hz
      refine (hab j z hz).trans ((le_abs_self _).trans ?_)
      linarith [abs_nonneg (C j 0), abs_nonneg (C' j 0), hP j 0, hQ j]
    · exact hap
    · intro k _
      exact contDiffOn_const
    · intro k _ j N z _
      rw [show (fun _ : (ℝ × Point D) × Point (D + 1) => (0 : W)) = 0 from rfl,
        iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
      refine mul_nonneg ?_ (hinv k N)
      linarith [abs_nonneg (C j N), abs_nonneg (C' j N), hP j N, hQ j, abs_nonneg (c j)]
    · intro k z y w
      rfl
    · intro k _ z _ _ y
      rfl
    · intro x _ y
      have h0 (k : {k : Fin (D + 1) → ℤ // PrimitiveVector k}) :
          capCone (direction k.1) (e k.1) (fun _ => (0 : W)) x = 0 := by
        unfold capCone cone
        split_ifs <;> simp
      simp only [h0, sub_self]
      exact hasSum_zero

end BoundaryLayers
