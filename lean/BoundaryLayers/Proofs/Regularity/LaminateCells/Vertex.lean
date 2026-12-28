/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.LaminateCells.DirichletForm
import BoundaryLayers.Proofs.Kink.ExponentialProfile.Assembly
import BoundaryLayers.Proofs.Kink.GreenIdentity.Assembly
import BoundaryLayers.Proofs.Kink.LaplaceModes.Assembly
import BoundaryLayers.Proofs.Kink.ScalarEnergyInequalities.EnergyAlgebra
import all BoundaryLayers.Proofs.Regularity.LaminateCells.Cells
import BoundaryLayers.Proofs.Kink.ProjectedGeometryAndNormalBlock.RhoNormalBlock

/-! Energy bounds for the pairings as the normal approaches the laminate axis. -/

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace BoundaryLayers.LaminateCells

variable {d : ℕ}

private theorem scalar_setup (i : Fin d) {η : ℝ} (hη : |η| < 1) :
    let a := fun y : Point d => scalar η (y i)
    ContDiff ℝ ∞ a ∧ Periodic a ∧ (∀ y, 1 - |η| ≤ a y ∧ a y ≤ 2) ∧
      ∀ y, |a y| ≤ 2 := by
  refine ⟨(scalar_smooth η).comp (contDiff_piLp_apply 2), ?_, ?_, ?_⟩
  · intro y z
    simpa [lattice, vec] using (scalar_periodic η).int_mul (z i) (y i)
  · intro y
    exact ⟨(profile_bounds η (y i)).1, (profile_bounds η (y i)).2.trans (by linarith)⟩
  · intro y
    rw [abs_of_pos (profile_pos hη _)]
    exact (profile_bounds η (y i)).2.trans (by linarith)

private theorem real_pair (f g : Field d 1) :
    phasePair f g = average (fun y => f y 0 * g y 0) := by
  simp [phasePair, PiLp.inner_apply, RCLike.inner_apply, mul_comm]

private theorem dirichlet_self_le {a : Point d → ℝ} (l : ℝ) (hl : 0 ≤ l)
    (ha : ContDiff ℝ ∞ a) (hap : Periodic a)
    (hab : ∀ y, l ≤ a y ∧ a y ≤ 2) (habs : ∀ y, |a y| ≤ 2)
    {n : Point d} (hn : ‖n‖ = 1) {v W : LiftFunction d 1}
    (hv : LiftClass n v) (hW : LiftClass n W) (heq : LiftEquation (Kink.isotropic a) n v)
    (ht : ∀ θ, W (θ, 0) = v (θ, 0)) :
    Kink.pairing a n v v ≤ 2 * Kink.pairing (fun _ => 1) n W W := by
  have green := KinkGreen.proof a 2 ha hap habs n hn v
  have hId : Kink.pairing a n v W = Kink.pairing a n v v := by
    rw [(green W hv hW heq).2, (green v hv hv heq).2]
    simp only [ht]
  obtain ⟨_, h0, _, hCS, _⟩ := KinkEnergyAlgebra.proof a l 2 ha.continuous hl hab n v W hv hW
  rw [hId] at hCS
  have hup := (KinkEnergyAlgebra.proof a l 2 ha.continuous hl hab n W W hW hW).2.2.2.2
  apply le_trans _ hup
  rcases h0.eq_or_lt with h | h
  · rw [← h]
    exact (KinkEnergyAlgebra.proof a l 2 ha.continuous hl hab n W W hW hW).2.1
  · apply le_of_mul_le_mul_left _ h
    simpa only [pow_two] using hCS

public theorem dirichlet_pair_bound (i : Fin d) {η : ℝ} (hη : |η| < 1)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f 1) :
    ∃ C ≥ 0, ∀ n u, Diophantine n →
      DirichletLift (Kink.isotropic (fun y : Point d => scalar η (y i))) n
        (Kink.profile i Kink.sine) u →
      |phasePair (Kink.profile i f) (traceFlux (Kink.isotropic (fun y : Point d => scalar η (y i))) n u)| ≤
        C * Kink.rho i n := by
  let a := fun y : Point d => scalar η (y i)
  obtain ⟨ha, hap, hab, habs⟩ := scalar_setup i hη
  let B := |(∫ s in (0 : ℝ)..1, deriv f s ^ 2)| / (4 * Real.pi) +
    Real.pi * |(∫ s in (0 : ℝ)..1, f s ^ 2)|
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨√(4 * Real.pi * B), Real.sqrt_nonneg _, fun n u hn hu => ?_⟩
  have hr := (KinkRho.proof i n hn.1).2.2 hn
  let W := Kink.extension i n Kink.sine
  let Z := Kink.extension i n f
  obtain ⟨hW, _, hWt, hWE⟩ := KinkHarmonicModes.proof i n hn.1 hr Kink.sine (Or.inl rfl)
  obtain ⟨hZ, hZt, hZE⟩ := KinkExtension.proof i n hn.1 hr f hf hp
  have huB := dirichlet_self_le (1 - |η|) (sub_nonneg.mpr hη.le) ha hap hab habs hn.1
    hu.1 hW hu.2.1 (fun θ => ((hWt θ).1).trans (hu.2.2 θ).symm)
  rw [hWE] at huB
  have hZB := (KinkEnergyAlgebra.proof a (1 - |η|) 2 ha.continuous
    (sub_nonneg.mpr hη.le) hab n Z Z hZ hZ).2.2.2.2
  have hZE' : Kink.pairing (fun _ => 1) n Z Z ≤ Kink.rho i n * B := by
    rw [hZE]
    dsimp only [B]
    rw [mul_add]
    apply add_le_add
    · have hh := mul_le_mul_of_nonneg_left (le_abs_self (∫ s in (0 : ℝ)..1, deriv f s ^ 2))
        (show 0 ≤ Kink.rho i n / (4 * Real.pi) by positivity)
      convert hh using 1
      ring
    · have hh := mul_le_mul_of_nonneg_left (le_abs_self (∫ s in (0 : ℝ)..1, f s ^ 2))
        (show 0 ≤ Real.pi * Kink.rho i n by positivity)
      convert hh using 1
      ring
  have hpair : Kink.pairing a n u Z = phasePair (Kink.profile i f) (traceFlux (Kink.isotropic a) n u) := by
    rw [(KinkGreen.proof a 2 ha hap habs n hn.1 u Z hu.1 hZ hu.2.1).2, real_pair]
    apply congrArg average
    funext y
    change Kink.face a n u y * (Kink.extension i n f (y, 0)) 0 =
      (Kink.profile i f y) 0 * Kink.face a n u y
    rw [hZt, mul_comm]
  have hc := (KinkEnergyAlgebra.proof a (1 - |η|) 2 ha.continuous
    (sub_nonneg.mpr hη.le) hab n u Z hu.1 hZ).2.2.2.1
  have hz := (KinkEnergyAlgebra.proof a (1 - |η|) 2 ha.continuous
    (sub_nonneg.mpr hη.le) hab n Z Z hZ hZ).2.1
  rw [hpair] at hc
  have hs := hc.trans (mul_le_mul huB (hZB.trans (mul_le_mul_of_nonneg_left hZE' (by norm_num)))
    hz (by positivity))
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
  convert hs using 1; ring

public theorem neumann_cosine_bound (i : Fin d) {η : ℝ} (hη : |η| < 1)
    {n : Point d} (hn : Diophantine n) {F : ℝ} {u : LiftFunction d 1}
    (hu : NeumannLift (Kink.isotropic (fun y : Point d => scalar η (y i))) n
      (fun y => F • Kink.profile i Kink.cosine y) u) :
    4 * Real.pi * (1 - |η|) * Kink.rho i n *
      |phasePair (Kink.profile i Kink.cosine) (fun y => u (y, 0))| ≤ |F| := by
  let a := fun y : Point d => scalar η (y i)
  obtain ⟨ha, hap, hab, habs⟩ := scalar_setup i hη
  let T := phasePair (Kink.profile i Kink.cosine) (fun y => u (y, 0))
  let p := Kink.rho i n
  let W := Kink.extension i n Kink.cosine
  have hp : 0 < p := (KinkRho.proof i n hn.1).2.2 hn
  obtain ⟨hW, hWeq, hWt, hWE⟩ := KinkHarmonicModes.proof i n hn.1 hp Kink.cosine (Or.inr rfl)
  have hface (y : Point d) : Kink.face a n u y = F * Kink.cosine (y i) := by
    unfold Kink.face
    rw [hu.2.2.2.2.2.2 y]
    rfl
  have haE : Kink.pairing a n u u = F * T := by
    rw [(KinkGreen.proof a 2 ha hap habs n hn.1 u u hu.1 hu.1 hu.2.1).2]
    simp_rw [hface, mul_assoc]
    dsimp only [T]
    rw [real_pair, average]; simp_rw [integral_const_mul]
    rfl
  have hunit : Kink.pairing (fun _ => 1) n W u = 2 * Real.pi * p * T := by
    rw [(KinkGreen.proof (fun _ => 1) 1 contDiff_const (fun _ _ => rfl)
      (fun _ => by norm_num) n hn.1 W u hW hu.1 hWeq).2]
    change average (fun y => Kink.face (fun _ => 1) n (Kink.extension i n Kink.cosine) y * u (y, 0) 0) = _
    simp_rw [fun y => (hWt y).2, mul_assoc]
    dsimp only [T]
    rw [real_pair, average]; simp_rw [integral_const_mul]
    rfl
  have hco := (KinkEnergyAlgebra.proof a (1 - |η|) 2 ha.continuous (sub_nonneg.mpr hη.le)
    hab n u u hu.1 hu.1).2.2.1
  have hcs := (KinkEnergyAlgebra.proof (fun _ : Point d => 1) 1 1 continuous_const zero_le_one
    (fun _ => ⟨le_rfl, le_rfl⟩) n W u hW hu.1).2.2.2.1
  rw [haE] at hco
  rw [hunit, hWE] at hcs
  have hc := (mul_le_mul_of_nonneg_left hcs (sub_nonneg.mpr hη.le)).trans
    (show (1 - |η|) * (Real.pi * p * Kink.pairing (fun _ => 1) n u u) ≤ Real.pi * p * (F * T) by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hco (by positivity))
  have ht : (Real.pi * p) * (4 * Real.pi * (1 - |η|) * p * T ^ 2) ≤
      (Real.pi * p) * (F * T) := by
    convert hc using 1; ring
  have hb := (mul_le_mul_iff_of_pos_left (mul_pos Real.pi_pos hp)).mp ht
  change 4 * Real.pi * (1 - |η|) * p * |T| ≤ |F|
  rw [← sq_abs, pow_two, ← mul_assoc] at hb
  have hbound : F * T ≤ |F| * |T| := by rw [← abs_mul]; exact le_abs_self _
  by_cases hT : T = 0
  · simp [hT]
  · apply (mul_le_mul_iff_of_pos_right (abs_pos.mpr hT)).mp
    exact hb.trans hbound

end BoundaryLayers.LaminateCells
