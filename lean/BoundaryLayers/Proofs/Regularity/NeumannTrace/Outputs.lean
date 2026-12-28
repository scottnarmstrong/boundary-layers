/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Outputs
import all BoundaryLayers.Proofs.Regularity.ConeSum.Common
import all BoundaryLayers.Proofs.Regularity.Outputs.Diag
import BoundaryLayers.Proofs.Regularity.KernelExpansion.Main
import BoundaryLayers.Proofs.Regularity.Points.Kernel
import BoundaryLayers.Proofs.Regularity.LocalForm.Bounds
import BoundaryLayers.Proofs.Regularity.BallSlope.Geometry
import BoundaryLayers.Proofs.Regularity.ConeSum.Geometry
import BoundaryLayers.Proofs.Regularity.Ball.Modes

/-! Weighted normal expansions of array-valued outputs. -/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace BoundaryLayers.NeumannTrace

variable {D : ℕ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

local notation "P" => Point (D + 1)
local notation "V" => PhaseSeq (D + 1) F
local notation "J" => PhaseMode (D + 1)

private theorem kernel_of_sphereSeries
    {e : J → Point D →ₗᵢ[ℝ] P} {C K₀ B U} (hU : SphereSeries (F := F) C e K₀ B U) (s : ℕ) :
    ∃ (K : P → V) (K' : P × P → V) (B' : J → (ℝ × Point D) × P → V),
      (∀ n, ‖n‖ = 1 → PhaseRep 1 s (U n) (K n)) ∧
      KernelSeries (C s) e K' B' (fun n _ => K n) := by
  obtain ⟨f, hf, hs, hb⟩ := hU.smooth s
  classical
  let I := {j : J // PrimitiveVector j}
  choose Q hQ hprofile using fun j : I => hU.profile s j.val j.property
  let B₁ (j : J) (z : ℝ × Point D) := if hj : PrimitiveVector j then Q ⟨j, hj⟩ z else 0
  have hB₁ (j : I) (z) : B₁ j.val z = Q j z := dite_eq_left j.property
  let E := RegOutputsAux.unweight (D + 1) F s
  have heq (a a' : V) (h : PhaseRep 1 s a a') : E a' = a := by
    apply lp.ext
    funext j
    change RegOutputsAux.unweight (D + 1) F s a' j = a j
    change (phaseWeight 1 (s : ℤ) j)⁻¹ • a' j = a j
    rw [h j, inv_smul_smul₀]
    exact zpow_ne_zero _ (by positivity)
  have hEq (a a' : V) (h : E a' = a) : PhaseRep 1 s a a' := by
    intro j
    have hh := congrArg (fun z : V => z j) h
    change (phaseWeight 1 (s : ℤ) j)⁻¹ • a' j = a j at hh
    rw [← hh, smul_inv_smul₀]
    exact zpow_ne_zero _ (by positivity)
  let V₁ (j : I) (n : P) := capCone (direction j.val) (e j.val) (Q j) n
  let W (j : I) := max 0 (C s 0 (D + 1 + 2)) * (‖lattice j.val‖ ^ (D + 1 + 2))⁻¹
  have hW (j : I) : 0 ≤ W j := by dsimp [W]; positivity
  have hbq (j : I) (z) (hz : z ∈ polarDomain (Point D)) : ‖Q j z‖ ≤ W j := by
    simpa only [norm_iteratedFDeriv_zero] using
      ((hprofile j (D + 1 + 2)).2.1 0 z hz).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hsupp (j : I) (z) (hz : z ∈ polarDomain (Point D)) (hr : 1 / 2 ≤ z.1) : Q j z = 0 := by
    apply RegOutputsAux.unweight_injective
    change E (Q j z) = E 0
    rw [heq _ _ (hQ j z), hU.support j.val j.property z hz hr, map_zero]
  have hnorm (j : I) (n : P) : ‖V₁ j n‖ ≤ W j := by
    dsimp only [V₁]
    rw [capCone]
    split_ifs
    · let p := (e j.val).toContinuousLinearMap.adjoint n
      change ‖cone 0 (Q j) p‖ ≤ W j
      by_cases hp : p = 0
      · simpa [cone, hp] using hW j
      have hcoord := Series.coneCoords_mem hp
      rw [cone, sub_zero]
      by_cases hr : 1 / 2 ≤ ‖p‖
      · simpa only [hsupp j _ hcoord hr, smul_zero, norm_zero] using hW j
      · rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
        exact (mul_le_mul_of_nonneg_left (hbq j _ hcoord) (norm_nonneg _)).trans
          (mul_le_of_le_one_left (hW j) (by linarith))
    · simpa only [norm_zero] using hW j
  have hsum (n : P) : Summable (fun j => V₁ j n) :=
    Summable.of_norm_bounded ((LocalForm.summable_height (D + 1)).mul_left _) (fun j => hnorm j n)
  let K (n : P) := f n + ∑' j, V₁ j n
  have hrep (n : P) (hn : ‖n‖ = 1) : PhaseRep 1 s (U n) (K n) := by
    apply hEq
    change E (f n + ∑' j, V₁ j n) = U n
    rw [map_add, E.map_tsum (hsum n), heq _ _ (hf n)]
    rw [show (fun j => E (V₁ j n)) = fun j : I =>
        capCone (direction j.val) (e j.val) (B j.val) n by
      funext j
      simp only [V₁, capCone]
      split_ifs
      · rw [cone, cone, map_smul, heq _ _ (hQ j _)]
      · exact map_zero _]
    rw [(hU.hasSum n hn).tsum_eq, add_sub_cancel]
  refine ⟨K, fun z => f z.1, fun j z => B₁ j z.1, hrep, ?_⟩
  have hshell : IsOpen (shell (D + 1)) := Series.isOpen_shell _
  have hpolar : IsOpen (polarDomain (Point D)) :=
    isOpen_Ioi.prod ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
  refine ⟨hs.comp contDiffOn_fst (fun _ hz => hz.1), ?_, fun _ _ _ => rfl,
    ?_, ?_, fun _ _ _ _ => rfl, ?_, ?_⟩
  · intro j z hz
    exact (ConeSum.norm_iteratedFDeriv_fst_le j hshell hz.1 hs).trans (hb j z.1 hz.1)
  · intro j hj
    simp only [B₁, dite_eq_left hj]
    exact (hprofile ⟨j, hj⟩ 0).1.comp contDiffOn_fst (fun _ hz => hz.1)
  · intro j hj l N z hz
    simp only [B₁, dite_eq_left hj]
    exact (ConeSum.norm_iteratedFDeriv_fst_le l hpolar hz.1 (hprofile ⟨j, hj⟩ N).1).trans
      ((hprofile ⟨j, hj⟩ N).2.1 l z.1 hz.1)
  · intro j hj z hz hr y
    rw [show B₁ j z = Q ⟨j, hj⟩ z from hB₁ ⟨j, hj⟩ z]
    exact hsupp ⟨j, hj⟩ z hz hr
  · intro n hn y
    change HasSum (fun j : I => capCone (direction j.val) (e j.val) (B₁ j.val) n) (K n - f n)
    have hEq (j : I) : capCone (direction j.val) (e j.val) (B₁ j.val) n = V₁ j n := by
      rw [show B₁ j.val = Q j from funext (hB₁ j)]
    simp only [K, add_sub_cancel_left, hEq]
    exact (hsum n).hasSum

public theorem array_expansion
    {e : J → Point D →ₗᵢ[ℝ] P} {C K₀ B U} (hU : SphereSeries (F := F) C e K₀ B U)
    (hD : 1 ≤ D) (he : IsFrame e) (s : ℕ) :
    ∃ (C₀ : ℝ) (Z : P → V) (b : J → Point D → V),
      (∀ n, ‖n‖ = 1 → PhaseRep 1 s (U n) (Z n)) ∧
      (∀ n, ‖n‖ = 1 → ‖Z n‖ ≤ C₀) ∧
      ∀ k, PrimitiveVector k → ∃ C₂, ∀ θ r, ‖θ‖ = 1 → 0 < r → r ≤ 1 / 2 →
        ‖Z (capPoint (direction k) (e k) (r • θ)) -
          (Z (direction k) + r • b k θ)‖ ≤ C₂ * r ^ 2 := by
  obtain ⟨Z, K, P', hZ, hker⟩ := kernel_of_sphereSeries hU s
  have hcont := PointExpansion.kernelSeries_continuous he hker
  have hcont' : ContinuousOn Z (Metric.sphere (0 : P) 1) := by
    have hmap : MapsTo (fun n : P => (n, (0 : P))) (Metric.sphere (0 : P) 1)
        ({n : P | ‖n‖ = 1} ×ˢ univ) :=
      fun n hn => ⟨by simpa [Metric.mem_sphere, dist_zero_right] using hn, mem_univ (0 : P)⟩
    exact hcont.comp (continuous_id.prodMk continuous_const).continuousOn hmap
  obtain ⟨C₀, hC₀⟩ := (isCompact_sphere (0 : P) 1).bddAbove_image (hcont'.norm)
  obtain ⟨C', hExp⟩ := RegKernelExpansion.proof D (C s) hD
  let exp := (hExp V e K P' _ he hker).1
  classical
  let b (k : J) (θ : Point D) := if hk : PrimitiveVector k then (exp k hk).choose 1 (θ, 0) else 0
  refine ⟨C₀, Z, b, hZ, fun n hn => hC₀ ⟨n, by simpa [Metric.mem_sphere, dist_zero_right], rfl⟩, ?_⟩
  intro k hk
  have hβ₀ := (exp k hk).choose_spec.2.2.1
  have hβ := (exp k hk).choose_spec.2.2.2
  refine ⟨C' 1 * ‖lattice k‖, fun θ r hθ hr hr' => ?_⟩
  simpa [b, dite_eq_left hk, Finset.sum_range_succ, hβ₀] using hβ 1 r θ 0 hr hr' hθ



private theorem kernel_good_lipschitz {e : J → Point D →ₗᵢ[ℝ] P} {C K₀ B U}
    (hD : 1 ≤ D) (he : IsFrame e) (hU : KernelSeries (W := V) C e K₀ B U) :
    ∃ C' ≥ 0, ∀ n n', Diophantine n → ‖n'‖ = 1 → ‖U n 0 - U n' 0‖ ≤ C' * ‖n - n'‖ := by
  obtain ⟨A, hA, hcore⟩ := KernelExpansion.core D C hD 3
  refine ⟨A 0, hA 0, ?_⟩
  intro n n' hn hn'
  obtain ⟨hn, κ, hκ, hdio⟩ := hn
  let δ := min (κ / 2) 1
  have hδ : 0 < δ := lt_min (by positivity) one_pos
  have hsep (k : J) (hk : PrimitiveVector k) (_ : True) :
      δ * (‖lattice k‖ ^ 3)⁻¹ ≤ ‖n - direction k‖ := by
    have hν := Ball.direction_unit hk.1
    have hp : project (direction k) (lattice k) = 0 := by
      have hh : lattice k = ‖lattice k‖ • direction k := by
        rw [direction, smul_inv_smul₀ (ne_of_gt (zero_lt_one.trans_le (Ball.lattice_norm_ge hk.1)))]
      conv_lhs => arg 2; rw [hh]
      rw [Ball.project_smul]
      simp [project, hν]
    have h := Ball.project_lipschitz hn hν (lattice k)
    rw [hp, sub_zero] at h
    have hh := (hdio k hk.1).trans h
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg _), Real.rpow_natCast] at hh
    have hk0 := zero_lt_one.trans_le (Ball.lattice_norm_ge hk.1)
    have heq : δ * (‖lattice k‖ ^ 3)⁻¹ =
        (κ * (‖lattice k‖ ^ 2)⁻¹) / (2 * ‖lattice k‖) * (δ / (κ / 2)) := by
      field_simp
    have hδle : δ ≤ κ / 2 := min_le_left _ _
    rw [heq]
    refine (mul_le_of_le_one_right (by positivity) ((div_le_one₀ (by positivity)).2 hδle)).trans ?_
    exact (div_le_iff₀ (by positivity)).2 (by linear_combination hh)
  obtain ⟨T, _, _, _, _, hT⟩ :=
    hcore V e K₀ B U he hU n δ (fun _ => True) hn hδ (min_le_right _ _) hsep
  let I := KernelExpansion.Index D (fun _ => True)
  let j : I → {k : J // PrimitiveVector k} := fun k => ⟨k.val, k.property.1⟩
  have hj : Function.Injective j := fun a b h =>
    Subtype.ext (congrArg (fun z : {k : J // PrimitiveVector k} => z.val) h)
  have hsum (q : P) (hq : ‖q‖ = 1) :
      K₀ (q, 0) + (∑' k : I, KernelExpansion.term (direction k.val) (e k.val) (B k.val) (q, 0)) =
        U q 0 := by
    have hh := hj.tsum_eq (f := fun k : {k : J // PrimitiveVector k} =>
      KernelExpansion.term (direction k.val) (e k.val) (B k.val) (q, 0))
      (fun k _ => ⟨⟨k.val, k.property, trivial⟩, rfl⟩)
    change (∑' k : I, KernelExpansion.term (direction k.val) (e k.val) (B k.val) (q, 0)) = _ at hh
    rw [hh]
    change K₀ (q, 0) + (∑' k : {k : J // PrimitiveVector k},
      capCone (direction k.val) (e k.val) (fun z => B k.val (z, 0)) q) = U q 0
    rw [(hU.hasSum q hq 0).tsum_eq, add_sub_cancel]
  have h₀ := hT 0 n 0 hn
  have h₁ := hT 0 n' 0 hn'
  rw [hsum n hn] at h₀
  rw [hsum n' hn'] at h₁
  have heq : U n 0 = T 0 0 (fun _ => (0 : P)) := by
    exact sub_eq_zero.mp (by simpa using h₀)
  have heq' : T 0 0 (fun _ => n' - n) = T 0 0 (fun _ => (0 : P)) := by
    congr
    funext i
    exact i.elim0
  simp only [Finset.sum_range_one, pow_zero, div_one, Nat.zero_add, pow_one, heq'] at h₁
  rw [heq, norm_sub_rev, norm_sub_rev n n']
  exact h₁

public theorem good_lipschitz
    {e : J → Point D →ₗᵢ[ℝ] P} {C K₀ B U} (hU : SphereSeries (F := F) C e K₀ B U)
    (hD : 1 ≤ D) (he : IsFrame e) (s : ℕ) :
    ∃ A ≥ 0, ∀ n n', Diophantine n → ‖n'‖ = 1 → ∀ j,
      ‖U n j - U n' j‖ ≤ A * ‖n - n'‖ * (phaseWeight 1 (s : ℤ) j)⁻¹ := by
  obtain ⟨Z, K, B', hZ, hker⟩ := kernel_of_sphereSeries hU s
  obtain ⟨A, hA, h⟩ := kernel_good_lipschitz hD he hker
  refine ⟨A, hA, fun n n' hn hn' j => ?_⟩
  have hdiff := (lp.norm_apply_le_norm two_ne_zero (Z n - Z n') j).trans (h n n' hn hn')
  rw [lp.coeFn_sub, Pi.sub_apply, hZ n hn.1 j, hZ n' hn' j, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (RegOutputsAux.weight_pos _ _).le] at hdiff
  rw [← div_eq_mul_inv, le_div_iff₀ (RegOutputsAux.weight_pos _ _), mul_comm]
  exact hdiff

end BoundaryLayers.NeumannTrace
