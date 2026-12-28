/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Main.Points
public import BoundaryLayers.Statements.Main.Cones
public import BoundaryLayers.Proofs.Regularity.LaminateCells.FinishCommon
import BoundaryLayers.Proofs.Regularity.LaminateCells.NeumannForm
import all BoundaryLayers.Proofs.Regularity.MainStructure.Structure
import BoundaryLayers.Proofs.Kink.NoDifferentiableRepresentative.Sphere
import BoundaryLayers.Proofs.Found.UnitBallWitnessAndSupportingCaps.Main
import BoundaryLayers.Proofs.Phase.InputNormsAndTestSolvability.InputSolve
import BoundaryLayers.Proofs.Regularity.Theorems
import BoundaryLayers.Proofs.Regularity.BallSlope.Geometry
import BoundaryLayers.Proofs.Regularity.DenseKinks.NeumannEnergy
import BoundaryLayers.Proofs.Kink.ProjectedGeometryAndNormalBlock.RhoNormalBlock

/-! The hemisphere expansion from the full Neumann pairing formula. -/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace BoundaryLayers.LaminateCells

private theorem neumann_pair_bound {d : ℕ} (i j k : Fin d) (hj : j ≠ i) {η : ℝ}
    (hη : |η| < 1) {n : Point d} (hn : Diophantine n) {u : LiftFunction d 1}
    (hu : NeumannLift (Kink.isotropic (fun y : Point d => scalar η (y i))) n
      (liftTangentDatum n (potential i j 1)) u) :
    |phasePair (liftTangentDatum n (potential i k (η / (2 * Real.pi)))) (fun y => u (y, 0))| ≤
      (|η| / (2 * (1 - |η|))) * Kink.rho i n := by
  have hl : 0 < 1 - |η| := sub_pos.mpr hη
  obtain ⟨_, hcoord, hr⟩ := KinkRho.proof i n hn.1
  have hr₀ := hr hn
  let T := phasePair (Kink.profile i Kink.cosine) (fun y => u (y, 0))
  have hu' : NeumannLift (Kink.isotropic (fun y : Point d => scalar η (y i))) n
      (fun y => (-(2 * Real.pi) * n j) • Kink.profile i Kink.cosine y) u := by
    convert hu using 1
    funext y
    simp [potential_flux, hj]
  have hT := neumann_cosine_bound i hη hn hu'
  change _ * |T| ≤ _ at hT
  have hj' : |n j| ≤ Kink.rho i n :=
    (sq_le_sq₀ (abs_nonneg _) hr₀.le).1 (by rw [sq_abs]; exact hcoord j hj)
  have habs : |-(2 * Real.pi) * n j| = (2 * Real.pi) * |n j| := by
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  rw [habs] at hT
  have hnorm : 2 * (1 - |η|) * |T| ≤ 1 := by
    apply (mul_le_mul_iff_of_pos_left (show 0 < 2 * Real.pi * Kink.rho i n by positivity)).1
    calc
      _ = 4 * Real.pi * (1 - |η|) * Kink.rho i n * |T| := by ring
      _ ≤ (2 * Real.pi) * |n j| := hT
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hj' (by positivity : 0 ≤ 2 * Real.pi)
  by_cases hk : k = i
  · have hz : liftTangentDatum n (potential i k (η / (2 * Real.pi))) = 0 := by
      funext y
      rw [potential_flux, ite_eq_left hk]
      rfl
    rw [hz]
    simp only [phasePair, Pi.zero_apply, inner_zero_left, average, integral_zero, abs_zero]
    positivity
  · have heq : liftTangentDatum n (potential i k (η / (2 * Real.pi))) =
        fun y => (-η * n k) • Kink.profile i Kink.cosine y := by
      funext y
      rw [potential_flux, ite_eq_right hk, div_mul_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0)]
    rw [heq]
    have hs : phasePair (fun y => (-η * n k) • Kink.profile i Kink.cosine y) (fun y => u (y, 0)) =
        (-η * n k) * T := by
      simp only [T, phasePair, real_inner_smul_left, average, integral_const_mul]
    rw [hs, abs_mul, abs_mul, abs_neg]
    have hk' : |n k| ≤ Kink.rho i n :=
      (sq_le_sq₀ (abs_nonneg _) hr₀.le).1 (by rw [sq_abs]; exact hcoord k hk)
    have hT' : |T| ≤ 1 / (2 * (1 - |η|)) := (le_div_iff₀ (by positivity)).2 (by linarith only [hnorm])
    calc
      _ ≤ |η| * Kink.rho i n * (1 / (2 * (1 - |η|))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hk' (abs_nonneg _)) hT' (abs_nonneg _) (by positivity)
      _ = _ := by ring

private theorem neumann_vertex_slope (h : ConeFormula.Neumann.Stmt)
    {D : ℕ} (hd : 2 ≤ D + 1) {η : ℝ} (hη : |η| < 1)
    (Ω : Domain (D + 1)) (hball : Ω.interior = Metric.ball 0 1)
    {f : ℝ → ℝ} {H : Tensor (D + 1) 1}
    (hf : ContDiff ℝ ∞ f)
    (hder : ∀ s, HasDerivAt f (√(1 - η ^ 2) / scalar η s - 1) s)
    (hc : HasCells (laminate (D + 1) hd η) (columns ⟨0, by omega⟩ f) (columns ⟨0, by omega⟩ f) H)
    (hH : Kink.CellProfile (⟨0, by omega⟩ : Fin (D + 1)) f (√(1 - η ^ 2))
      (columns ⟨0, by omega⟩ f) H)
    {gbar v : Point (D + 1) → Vec (NeumannIndex (D + 1) 1)}
    (hgbar : NeumannData Ω (laminate (D + 1) hd η) H (columns ⟨0, by omega⟩ f)
      (kinkNeumann (D + 1) hd) gbar)
    (hv : ContinuousDatum Ω gbar v) (l k : Fin (D + 1)) :
    let i : Fin (D + 1) := ⟨0, by omega⟩
    let j : Fin (D + 1) := ⟨1, by omega⟩
    v (basis i) (l, k, 0) = 0 ∧ ∀ w : Point (D + 1), ‖w‖ = 1 → w i = 0 →
      Tendsto (fun r => v (nearPoint (basis i) w r) (l, k, 0) / r) (𝓝[>] 0)
        (𝓝 (-(if l = i ∧ k ≠ i then η * w j * w k / (2 * √√(1 - η ^ 2)) else 0))) := by
  intro i j
  let a := √(1 - η ^ 2)
  let A := laminate (D + 1) hd η
  let χ := columns i f
  let g := potential i j 1
  let q := potential i k (η / (2 * Real.pi))
  let p := axis i
  have hj : j ≠ i := Fin.ne_of_val_ne (by change 1 ≠ 0; decide)
  have hD : 1 ≤ D := by omega
  obtain ⟨he, hs, ha, _, _⟩ := setup (D + 1) hd hη
  have hg := potential_smooth i j 1
  have hq := potential_smooth i k (η / (2 * Real.pi))
  obtain ⟨P, hP, hPv, hPcone⟩ := h D 1 (1 - |η|) A χ χ H g q hD he hs hc hg hq
  obtain ⟨J, J', hJ, hJ', E, L, C, hL, hE⟩ := hPcone p (axis_primitive i)
  have hLzero (w : Point (D + 1)) : L w = 0 := by
    have hz (k : Fin (D + 1)) (s : ℝ) : liftTangentDatum (basis i) (potential i k s) = 0 := by
      funext y
      rw [potential_flux]
      by_cases hk : k = i <;> simp [hk, basis]
    have hv₁ : NeumannLift A (direction p) (liftTangentDatum (direction p) g) 0 := by
      rw [direction_axis, hz]
      exact zero_neumann A _
    have hv₂ : NeumannLift (adjoint A) (direction p) (liftTangentDatum (direction p) q) 0 := by
      rw [direction_axis, hz]
      exact zero_neumann _ _
    rw [hL _ _ hv₁ hv₂]
    simp [layerGreen, liftFlux, liftDeriv, average]
  have hlifts (n : Point (D + 1)) (hn : Diophantine n) :
      ∃ u, NeumannLift A n (liftTangentDatum n g) u := by
    obtain ⟨u, hu⟩ := (PhaseInputSolve.proof (D + 1) 1 (1 - |η|) hd one_pos he.1 A n hs he hn).2 g hg
    exact ⟨u, hu.2⟩
  have hPzero : P (basis i) = 0 := by
    apply pairing_vertex hD hd hball i hP
    refine ⟨|η| / (2 * (1 - |η|)), fun n hn => ?_⟩
    obtain ⟨u, hu⟩ := hlifts n hn
    rw [hPv n u hn hu]
    exact neumann_pair_bound i j k hj hη hn hu
  obtain ⟨hb, hn⟩ := KinkBallNormal.proof Ω hd hball
  let B := fun x : Point (D + 1) => neumannPrefactor H x l 0 0
  have ha0 : 0 < a := effective_pos hη
  have ha1 : a ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [sq_nonneg η]⟩
  have hden (x : Point (D + 1)) (hx : x ∈ boundary Ω) : 0 < ‖x‖ ^ 2 + (a - 1) * (x i) ^ 2 := by
    have hxu : ‖x‖ = 1 := by simpa only [hb, Metric.mem_sphere, dist_zero_right] using hx
    have hxi := PiLp.norm_apply_le x i
    rw [hxu, Real.norm_eq_abs] at hxi
    rw [hxu, one_pow]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).2 hxi))]
  have hBc : ContinuousOn B (boundary Ω) := by
    simp_rw [B, prefactor_laminate (i := i) hH]
    refine ContinuousOn.div ?_ ?_ (fun x hx => (hden x hx).ne')
    · exact (continuous_const.mul (EuclideanSpace.proj l).continuous).continuousOn
    · fun_prop
  have hRep : EqOn (fun x => v x (l, k, 0)) (fun x => -B x * P x) (boundary Ω) := by
    apply on_boundary_of_ae hD ((EuclideanSpace.proj (l, k, 0)).continuous.comp_continuousOn hv.1)
      (hBc.neg.mul (hb ▸ hP))
    filter_upwards [hv.2, ae_on_boundary Ω, hgbar.2.1] with x hx hxb hdio
    obtain ⟨u, hu⟩ := hlifts (Ω.normal x) hdio
    have hval := neumann_entry_formula hd hη hf hder hc hH hgbar hxb hdio hu l k
    have hPv' := hPv _ u hdio hu
    change P (Ω.normal x) = phasePair (liftTangentDatum (Ω.normal x) q) (fun θ => u (θ, 0)) at hPv'
    change v x (l, k, 0) = -B x * P x
    rw [hx]
    change gbar x (l, k, 0) = -neumannPrefactor H x l 0 0 * P x
    have hPx : P x = phasePair (liftTangentDatum (Ω.normal x) q) (fun θ => u (θ, 0)) := by
      rw [← hPv', hn x hxb]
    have hNx : neumannPrefactor H x l 0 0 = neumannPrefactor H (Ω.normal x) l 0 0 :=
      congrArg (fun n => neumannPrefactor H n l 0 0) (hn x hxb).symm
    rw [hval, hPx, hNx]
    have ht : liftTangentDatum (Ω.normal x) q = fun y =>
        if k = i then 0 else (-η * Ω.normal x k) • Kink.profile i Kink.cosine y := by
      funext y
      exact (test_potential_flux hd hη hf hder hH _ y k).trans (neumann_test_flux hd hη hf hder hH _ y k)
    rw [ht]
    change (if k = i then 0 else _) = _
    by_cases hk : k = i
    · simp [hk, phasePair, average]
    · simp only [ite_eq_right hk, phasePair, real_inner_smul_left, average, integral_const_mul]
      ring
  have hx₀ : basis i ∈ boundary Ω := by rw [hb, Metric.mem_sphere, dist_zero_right]; simp [basis]
  refine ⟨by simpa only [hPzero, mul_zero] using hRep hx₀, fun w hw hw₀ => ?_⟩
  have ho : inner ℝ (direction p) w = 0 := by rw [direction_axis, inner_axis, hw₀]
  obtain ⟨hFE, _, hrem⟩ := hE w hw ho
  have hrat := (RegRationalLayer.proof D 1 (1 - |η|) A p hD he hs (axis_primitive i)).2
  obtain ⟨Q, _, huQ⟩ := hrat g hg
  obtain ⟨Q', _, huQ'⟩ := hrat q hq
  have hJ0 := potential_current A i j 1
  have hJ1 := potential_current A i k (η / (2 * Real.pi))
  have hJA : LayerCurrent A (direction p) q J' := by
    rw [show A = adjoint A from ha.symm]
    exact hJ'
  rw [(huQ _ hJ).trans (huQ _ (direction_axis i ▸ hJ0)).symm,
    (huQ' _ hJA).trans (huQ' _ (direction_axis i ▸ hJ1)).symm] at hFE
  rw [direction_axis] at hFE
  obtain ⟨c, _, heH, _⟩ := hc.2.2.2.2.2.2.2.2
  have hplane : PlaneFunction (direction p) (boundaryCurrent (basis i) q) := by
    rw [direction_axis]
    exact hJ1.1
  have hEq := DenseKinks.fluxEnergy_unique RegSlowSolution.proof heH (axis_primitive i)
    hw ho hplane hFE (neumann_energy hH heH hj hw hw₀ (k := k))
  have hquot := slope_limit (u := fun r => P (nearPoint (basis i) w r)) (a := E w) (C := C)
    (fun r hr hr' => by
      have hh := hrem r hr hr'
      rw [show direction _ = basis i from direction_axis i, hPzero, hLzero, zero_add, zero_add] at hh
      exact hh)
  have hnear : Tendsto (nearPoint (basis i) w) (𝓝[>] 0) (𝓝 (basis i)) := by
    simpa [nearPoint] using
      ((BallSlope.nearPoint_deriv (basis i) w).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo 0 (1 / 2 : ℝ) :=
    (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
      (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num)))
  have hmem : ∀ᶠ r : ℝ in 𝓝[>] 0, nearPoint (basis i) w r ∈ boundary Ω := by
    filter_upwards [hsmall] with r hr
    exact near_mem hball hd hw hw₀ (by rw [abs_of_pos hr.1]; linarith [hr.2])
  have hBt := (hBc.neg _ hx₀).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hnear, hmem⟩)
  have hresult : Tendsto (fun r => v (nearPoint (basis i) w r) (l, k, 0) / r) (𝓝[>] 0)
      (𝓝 (-B (basis i) * E w)) := (hBt.mul hquot).congr' (hmem.mono fun r hr => by
    have heq := hRep hr
    dsimp only at heq
    simp only [Function.comp_apply, Pi.neg_apply, heq, mul_div_assoc])
  have hB0 : B (basis i) = if l = i then 1 else 0 := by
    unfold B
    rw [prefactor_laminate (i := i) hH]
    have hi : ‖basis i‖ = 1 := by simp [basis]
    rw [hi, show (basis i : Point (D + 1)) i = 1 by simp [basis]]
    by_cases hl : l = i
    · subst l
      simp [basis, (effective_pos hη).ne']
    · simp [basis, hl]
  change Tendsto _ _ (𝓝 (- B (basis i) * E w)) at hresult
  rw [hB0, hEq] at hresult
  change Tendsto _ _ (𝓝 (-(if l = i then 1 else 0) *
    (if k = i then 0 else η * w j * w k / (2 * √√(1 - η ^ 2))))) at hresult
  by_cases hl : l = i <;> by_cases hk : k = i <;> simpa [hl, hk] using hresult

@[expose] public def EntriesStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (η : ℝ), 0 < |η| → |η| < 1 → (∃ Ω : Domain d, Ω.interior = Metric.ball 0 1) ∧
    (∃ ell, Elliptic ell (laminate d hd η)) ∧ SmoothCoefficients (laminate d hd η) ∧ SmoothDatum (kinkNeumann d hd) ∧
    ∃ χ χstar H, HasCells (laminate d hd η) χ χstar H ∧ ∀ Ω : Domain d, Ω.interior = Metric.ball 0 1 →
      ∃ gbar v, NeumannData Ω (laminate d hd η) H χstar (kinkNeumann d hd) gbar ∧ ContinuousDatum Ω gbar v ∧
        ∃ C, ∀ x ∈ boundary Ω, 0 < x ⟨0, by omega⟩ → ∀ l k,
          |v x (l, k, 0) + (if l = ⟨0, by omega⟩ ∧ k ≠ ⟨0, by omega⟩ then
            η / (2 * √√(1 - η ^ 2)) * (x ⟨1, by omega⟩ * x k / axisDistance hd x) else 0)| ≤
              C * axisDistance hd x ^ 2

public theorem neumann_entries (h : ConeFormula.Neumann.Stmt) : EntriesStmt := by
  intro d hd η _ hη
  obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by omega⟩
  obtain ⟨he, hs, _, _, hg⟩ := setup (D + 1) hd hη
  obtain ⟨f, H, hf, _, hder, hc, hH⟩ := cells hd hη
  refine ⟨UnitBallDomain.proof _ hd, ⟨_, he⟩, hs, hg, _, _, H, hc, fun Ω hball => ?_⟩
  obtain ⟨gbar, v, hgbar, hv⟩ := neumann_data hd Ω hη hc
  obtain ⟨L, C, hLC⟩ := neumann_cone_entries (by omega) hd Ω hball hη hf hder hc hH hgbar hv
  let F := fun (x : Point (D + 1)) (j : Fin (D + 1) × Fin (D + 1)) =>
    v x (j.1, j.2, 0) + (if j.1 = ⟨0, by omega⟩ ∧ j.2 ≠ ⟨0, by omega⟩ then
      η / (2 * √√(1 - η ^ 2)) * (x ⟨1, by omega⟩ * x j.2 / axisDistance hd x) else 0)
  have hF : ∀ j, ContinuousOn (fun x => F x j) (boundary Ω ∩ {x | 1 / 2 ≤ axisDistance hd x}) := by
    intro j
    unfold F
    apply ((EuclideanSpace.proj (j.1, j.2, 0)).continuous.comp_continuousOn hv.1).mono inter_subset_left |>.add
    by_cases hj : j.1 = ⟨0, by omega⟩ ∧ j.2 ≠ ⟨0, by omega⟩
    · rw [show (fun x : Point (D + 1) => if j.1 = ⟨0, by omega⟩ ∧ j.2 ≠ ⟨0, by omega⟩ then
          η / (2 * √√(1 - η ^ 2)) * (x ⟨1, by omega⟩ * x j.2 / axisDistance hd x) else 0) =
          (fun x => η / (2 * √√(1 - η ^ 2)) * (x ⟨1, by omega⟩ * x j.2 / axisDistance hd x)) by
          funext x; rw [ite_eq_left hj]]
      apply continuousOn_const.mul
      refine ContinuousOn.div ?_ ?_ (fun x hx => ne_of_gt (lt_of_lt_of_le (by norm_num) hx.2))
      · fun_prop
      · unfold axisDistance; fun_prop
    · simpa only [ite_eq_right hj] using continuousOn_const
  refine ⟨gbar, v, hgbar, hv, ?_⟩
  have hlocal : ∀ x ∈ boundary Ω, 0 < x ⟨0, by omega⟩ → axisDistance hd x ≤ 1 / 2 →
      ∀ j, |F x j| ≤ C * axisDistance hd x ^ 2 := by
    rintro x hx hx₀ hr' ⟨l, k⟩
    obtain ⟨hzv, hsl⟩ := neumann_vertex_slope h hd hη Ω hball hf hder hc hH hgbar hv l k
    dsimp only [F]
    obtain ⟨hr₀, _, hz, hpolar⟩ := hemisphere_polar hd hball hx hx₀
    rcases hr₀.eq_or_lt with hz' | hr
    · have hxx := hz hz'.symm
      rw [← hz', hxx, hzv]
      split <;> simp
    · obtain ⟨w, hw, hw₀, hcoord, hxw⟩ := hpolar hr
      have hL : L w (l, k, 0) = 0 := slope_unique v (l,k,0) ⟨0, by omega⟩ hzv
        (b := L w (l,k,0))
        (e := -(if l = ⟨0, by omega⟩ ∧ k ≠ ⟨0, by omega⟩ then
          η * w ⟨1, by omega⟩ * w k / (2 * √√(1 - η ^ 2)) else 0))
        (fun s hs hs' => by
          simpa only [sub_eq_add_neg] using hLC w s _ (near_mem hball hd hw hw₀
            (by rw [abs_of_pos hs]; linarith)) hw hw₀ hs hs' rfl l k) (hsl w hw hw₀)
      have hs := hLC w (axisDistance hd x) x hx hw hw₀ hr hr' hxw l k
      have hp : axisDistance hd x *
          (if l = ⟨0, by omega⟩ ∧ k ≠ ⟨0, by omega⟩ then
            η * w ⟨1, by omega⟩ * w k / (2 * √√(1 - η ^ 2)) else 0) =
          (if l = ⟨0, by omega⟩ ∧ k ≠ ⟨0, by omega⟩ then
            η / (2 * √√(1 - η ^ 2)) * (x ⟨1, by omega⟩ * x k / axisDistance hd x) else 0) := by
        by_cases hlk : l = ⟨0, by omega⟩ ∧ k ≠ ⟨0, by omega⟩
        · have hne : (⟨1, by omega⟩ : Fin (D + 1)) ≠ ⟨0, by omega⟩ :=
            Fin.ne_of_val_ne (by change 1 ≠ 0; decide)
          rw [ite_eq_left hlk, ite_eq_left hlk, hcoord _ hne, hcoord k hlk.2]
          field_simp [hr.ne']
        · simp only [ite_eq_right hlk, mul_zero]
      rw [← hp]
      simpa only [hzv, hL, sub_zero, zero_sub, mul_neg, sub_neg_eq_add] using hs
  obtain ⟨B, hB⟩ := compact_patch hd hball F hF hlocal
  exact ⟨B, fun x hx hx₀ l k => hB x hx hx₀ (l,k)⟩

end BoundaryLayers.LaminateCells
