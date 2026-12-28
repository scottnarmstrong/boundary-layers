/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.LaminateCells.Cells
import BoundaryLayers.Proofs.Regularity.BallSlope.Geometry
import BoundaryLayers.Proofs.Kink.NoDifferentiableRepresentative.Sphere

/-! The normal, the zero-gradient layers, and the exact Neumann test flux at the laminate. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology

namespace BoundaryLayers.LaminateCells

variable {d : ℕ}

@[expose] public def axis (i : Fin d) : Fin d → ℤ := fun j => if j = i then 1 else 0

public theorem axis_primitive (i : Fin d) : PrimitiveVector (axis i) := by
  classical
  refine ⟨fun h => ?_, ?_⟩
  · simpa [axis] using congrFun h i
  · apply dvd_antisymm_of_normalize_eq Finset.normalize_gcd normalize_one
    · simpa [axis] using (Finset.gcd_dvd (s := Finset.univ) (f := axis i) (Finset.mem_univ i))
    · exact one_dvd _

public theorem lattice_axis (i : Fin d) : lattice (axis i) = basis i := by
  ext j
  by_cases h : j = i
  · subst j
    simp [lattice, axis, vec, basis]
  · simp [lattice, axis, vec, basis, h]

public theorem direction_axis (i : Fin d) : direction (axis i) = basis i := by
  rw [direction, lattice_axis]
  simp [basis]

public theorem inner_axis (i : Fin d) (x : Point d) : inner ℝ (basis i) x = x i := by
  rw [real_inner_comm]
  simp [basis, EuclideanSpace.inner_single_right]

public theorem hemisphere_polar {Ω : Domain d} (hd : 2 ≤ d) (hball : Ω.interior = Metric.ball 0 1)
    {x : Point d} (hx : x ∈ boundary Ω) (hx₀ : 0 < x ⟨0, by omega⟩) :
    let i : Fin d := ⟨0, by omega⟩
    let r := axisDistance hd x
    0 ≤ r ∧ r < 1 ∧
      (r = 0 → x = basis i) ∧
      (0 < r → ∃ w, ‖w‖ = 1 ∧ w i = 0 ∧
        (∀ j, j ≠ i → x j = r * w j) ∧ x = nearPoint (basis i) w r) := by
  dsimp only
  let i : Fin d := ⟨0, by omega⟩
  let y := x - x i • basis i
  let r := ‖y‖
  have hy : y i = 0 := by simp [y, basis]
  have hxsum : x = x i • basis i + y := by simp [y]
  have hxs : ‖x‖ = 1 := by
    rw [(KinkBallNormal.proof Ω hd hball).1, Metric.mem_sphere, dist_zero_right] at hx
    exact hx
  have hsq : 1 = (x i) ^ 2 + r ^ 2 := by
    have hn : inner ℝ x x = 1 := by rw [real_inner_self_eq_norm_sq, hxs, one_pow]
    rw [← hn]
    conv_lhs => rw [hxsum]
    have hiy : inner ℝ (basis i) y = 0 := (inner_axis i y).trans hy
    have hyi : inner ℝ y (basis i) = 0 := (real_inner_comm (basis i) y).trans hiy
    simp only [inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hiy, hyi, mul_zero, zero_add, add_zero, real_inner_self_eq_norm_sq]
    simp [r, norm_smul, basis, pow_two]
  have hr : 0 ≤ r := norm_nonneg _
  have hs : √(1 - r ^ 2) = x i := by
    rw [show 1 - r ^ 2 = (x i) ^ 2 by linarith, Real.sqrt_sq hx₀.le]
  change 0 ≤ r ∧ r < 1 ∧ (r = 0 → x = basis i) ∧ _
  refine ⟨hr, ?_, ?_, ?_⟩
  · nlinarith [sq_pos_of_pos hx₀]
  · intro h
    have hz : y = 0 := norm_eq_zero.mp h
    have hxi : x i = 1 := by rw [← hs, h]; norm_num
    rw [hxsum, hxi, hz, one_smul, add_zero]
  · intro hp
    change 0 < r at hp
    let w := r⁻¹ • y
    have hw : ‖w‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.mp hp)
    have hw₀ : w i = 0 := by simp [w, hy]
    have hrec : r • w = y := by simp [w, smul_smul, hp.ne']
    refine ⟨w, hw, hw₀, ?_, ?_⟩
    · intro j hj
      change j ≠ i at hj
      change x j = (r • w) j
      rw [hrec]
      simp [y, basis, hj]
    · change x = nearPoint (basis i) w r
      rw [nearPoint, hs, hrec]
      exact hxsum

public theorem profile_torusSmooth (i : Fin d) {f : ℝ → ℝ}
    (hs : ContDiff ℝ ∞ f) (hp : Function.Periodic f 1) : TorusSmooth (Kink.profile i f) := by
  refine ⟨(contDiff_piLp 2).2 fun _ => hs.comp (contDiff_piLp_apply (i := i) 2), ?_⟩
  intro y z
  have hs' : f ((y + lattice z) i) = f (y i) := by
    simpa [lattice, vec] using hp.int_mul (z i) (y i)
  simp only [Kink.profile, hs']

private theorem memLp_zero_jet (d r : ℕ) :
    MemLp (iteratedFDeriv ℝ r (0 : LiftFunction d 1)) 2 (cylinderMeasure d) := by
  have hz : iteratedFDeriv ℝ r (0 : LiftFunction d 1) = 0 := iteratedFDeriv_fun_zero
  rw [hz]
  exact MemLp.zero (ε := (Point d × ℝ) [×r]→L[ℝ] Value 1)

public theorem axis_dirichlet (A : Coeff d 1) (i : Fin d) {f : ℝ → ℝ}
    (hs : ContDiff ℝ ∞ f) (hp : Function.Periodic f 1) :
    DirichletLift A (basis i) (Kink.profile i f) (fun z => Kink.profile i f z.1) ∧
      ∀ j, liftFlux A (basis i) (fun z => Kink.profile i f z.1) j = 0 := by
  have hf := profile_torusSmooth i hs hp
  let v : LiftFunction d 1 := fun z => Kink.profile i f z.1
  have hv : ContDiff ℝ ∞ v := hf.1.comp contDiff_fst
  have hz (j : Fin d) : liftDeriv (basis i) j v = 0 := by
    let P := (EuclideanSpace.proj (𝕜 := ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (Point d) ℝ)
    let L := (ContinuousLinearMap.id ℝ ℝ).smulRight (basis (0 : Fin 1))
    have hrep (z : Point d × ℝ) : v z = L (f (P z)) := by
      ext β
      obtain rfl : β = 0 := Subsingleton.elim _ _
      simp [v, P, L, Kink.profile, basis, vec]
    have hv' (z : Point d × ℝ) : HasFDerivAt v
        ((L.comp ((fderiv ℝ f (P z)).comp P))) z := by
      rw [show v = fun z => L (f (P z)) from funext hrep]
      exact L.hasFDerivAt.comp z (((hs.differentiable (by simp) (P z)).hasFDerivAt).comp z P.hasFDerivAt)
    funext z
    rw [liftDeriv, (hv' z).fderiv]
    have hP : P (project (basis i) (basis j), -(basis i) j) = 0 := by
      change (project (basis i) (basis j)) i = 0
      rw [project, inner_axis]
      by_cases hij : i = j <;> simp [basis, hij]
    simp [hP]
  have hflux (j : Fin d) : liftFlux A (basis i) v j = 0 := by
    funext z
    ext α
    simp [liftFlux, hz, vec]
  refine ⟨⟨⟨⟨univ, isOpen_univ, subset_univ _, hv.contDiffOn⟩, fun _ _ => hf.2, ?_⟩,
    ?_, fun _ => rfl⟩, hflux⟩
  · intro j r
    rw [hz]
    exact memLp_zero_jet d r
  · intro θ t _
    change ∑ j, liftDeriv (basis i) j (liftFlux A (basis i) v j) (θ, t) = 0
    simp [hflux, liftDeriv]

public theorem axis_layer (A : Coeff d 1) (i : Fin d) {f : ℝ → ℝ}
    (hs : ContDiff ℝ ∞ f) (hp : Function.Periodic f 1) :
    LayerLimit A (basis i) (Kink.profile i f) (Kink.profile i f) := by
  refine ⟨⟨profile_torusSmooth i hs hp, fun θ θ' he => ?_⟩, _,
    (axis_dirichlet A i hs hp).1, fun _ => tendsto_const_nhds⟩
  rw [inner_axis, inner_axis] at he
  simp only [Kink.profile, he]


public theorem neumann_test_flux (hd : 2 ≤ d) {η : ℝ} (hη : |η| < 1) {f : ℝ → ℝ}
    {H : Tensor d 1} (hf : ContDiff ℝ ∞ f)
    (hder : ∀ s, HasDerivAt f (√(1 - η ^ 2) / scalar η s - 1) s)
    (hH : Kink.CellProfile (⟨0, by omega⟩ : Fin d) f (√(1 - η ^ 2)) (columns ⟨0, by omega⟩ f) H)
    (n θ : Point d) (k : Fin d) :
    neumannLiftDatum (laminate d hd η) H (columns ⟨0, by omega⟩ f) n k 0 θ =
      if k = (⟨0, by omega⟩ : Fin d) then 0 else
        (-η * n k) • Kink.profile ⟨0, by omega⟩ Kink.cosine θ := by
  let i : Fin d := ⟨0, by omega⟩
  let a := √(1 - η ^ 2)
  have hA := (setup d hd hη).2.2.1
  change neumannLiftDatum (laminate d hd η) H (columns i f) n k 0 θ = _
  rw [neumannLiftDatum, hA]
  change (vec fun α => ∑ j, n j * (H k j 0 α -
    flux (Kink.isotropic (fun y : Point d => scalar η (y i)))
      (fun y => affine k 0 y + columns i f k 0 y) j θ α)) = _
  simp_rw [column_flux i k _ 0 f a hf hder (profile_pos hη), hH.2]
  ext β
  obtain rfl : β = 0 := Subsingleton.elim _ _
  change (∑ j, n j * _) = _
  rw [Finset.sum_eq_single k]
  · by_cases hk : k = i
    · simp [hk, i, a, basis]
    · change k ≠ (⟨0, by omega⟩ : Fin d) at hk
      simp [hk, i, scalar, Kink.profile, vec]
      ring
  · intro j _ hj
    simp [hj, Ne.symm hj]
  · simp

end BoundaryLayers.LaminateCells
