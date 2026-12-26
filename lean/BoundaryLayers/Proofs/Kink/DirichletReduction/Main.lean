/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Kink.Reduction
public import BoundaryLayers.Statements.Kink.Cells
public import BoundaryLayers.Statements.Kink.Profiles
public import BoundaryLayers.Statements.Kink.LayerBounds
import BoundaryLayers.Proofs.Lift.Reconstruction.Reconstruction
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Reduction of the Dirichlet formula.
AKMP L1030–1043, L1598–1607 and SZ17 L642–672. -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators ContDiff

namespace BoundaryLayers

variable {d : ℕ}

private theorem zeroLift (A : Coeff d 1) (n : Point d) :
    DirichletLift A n 0 0 := by
  have hd (j : Fin d) : liftDeriv n j (0 : LiftFunction d 1) = 0 := by
    funext z
    simp [liftDeriv]
  have hf (j : Fin d) : liftFlux A n 0 j = 0 := by
    funext z
    apply PiLp.ext
    intro β
    simp [liftFlux, hd, vec]
  refine ⟨⟨⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩,
    fun _ _ _ _ => rfl, ?_⟩, ?_, fun _ => rfl⟩
  · intro j r
    rw [hd]
    change MemLp (iteratedFDeriv ℝ r (fun _ : Point d × ℝ => (0 : Value 1))) 2 (cylinderMeasure d)
    rw [iteratedFDeriv_fun_zero]
    exact MemLp.zero' (α := Point d × ℝ) (ε := (Point d × ℝ) [×r]→L[ℝ] Value 1)
      (p := 2) (μ := cylinderMeasure d)
  · intro θ t ht
    simp [hf, hd]

private theorem zeroBottom {A : Coeff d 1} {χ : Corrector d 1} {n : Point d}
    {V : CylinderCorrector d 1} (hv : DirichletLayers A χ n V)
    (k : Fin d) (hk : χ k 0 = 0) (θ : Point d) :
    fderiv ℝ (V k 0) (θ, 0) = 0 := by
  have hzero : DirichletLift (adjoint A) n (fun θ => -χ k 0 θ) 0 := by
    rw [hk, show (fun θ : Point d => -(0 : Field d 1) θ) = 0 by funext θ; simp]
    exact zeroLift (adjoint A) n
  have he := (hv.2 k 0).2 0 hzero
  have hz : (θ, (0 : ℝ)) ∈ cylinder d := by simp [cylinder]
  have hd := (smoothNear_at (hv.2 k 0).1.1.1 hz).differentiableAt (by simp)
  rw [← fderivWithin_eq_fderiv (cylinder_uniqueDiff d _ hz) hd,
    ← fderivWithin_congr' he hz]
  simp

private theorem face_eq (a : Point d → ℝ) (n : Point d) (hn : ‖n‖ = 1)
    (v : LiftFunction d 1) (θ : Point d) :
    Kink.face a n v θ = -a θ * fderiv ℝ v (θ, 0) (0, 1) 0 := by
  have hflux (j : Fin d) : liftFlux (Kink.isotropic a) n v j (θ, 0) 0 =
      a θ * liftDeriv n j v (θ, 0) 0 := by
    simp only [liftFlux, Kink.isotropic, vec, WithLp.ofLp_toLp, Fin.sum_univ_one,
      zero_smul, sub_zero, Matrix.ite_apply, Matrix.smul_apply, Matrix.one_apply, ite_true,
      smul_eq_mul, mul_one, Matrix.zero_apply, ite_mul, zero_mul]
    simp
  have hsum := sum_liftDirection n n
  simp only [liftDirection_basis] at hsum
  have hdir : liftDirection n n = (0, -1) := by
    simp [liftDirection, project, hn]
  rw [hdir] at hsum
  have he := congrArg (fderiv ℝ v (θ, 0)) hsum
  simp only [map_sum, map_smul] at he
  have hc := congrArg (fun x : Value 1 => x 0) he
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul] at hc
  change (∑ j, n j * liftDeriv n j v (θ, 0) 0) = _ at hc
  rw [show ((0, -1) : Point d × ℝ) = -((0, 1) : Point d × ℝ) by simp, map_neg] at hc
  simp only [Kink.face, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, hflux]
  simp_rw [show ∀ x y z : ℝ, x * (y * z) = y * (x * z) by intros; ring]
  rw [← Finset.mul_sum, hc]
  simp

private theorem profile_derivative (i : Fin d) (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (θ n : Point d) :
    fderiv ℝ (Kink.profile i f) θ n 0 = deriv f (θ i) * n i := by
  have hprofile : Kink.profile i f = fun y => f (y i) • basis (0 : Fin 1) := by
    funext y
    apply PiLp.ext
    intro a
    have ha : a = 0 := Subsingleton.elim _ _
    subst a
    simp [Kink.profile, vec, basis]
  rw [hprofile]
  let P := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin d => ℝ) i
  have hd := (hf (θ i)).hasDerivAt.comp_hasFDerivAt θ P.hasFDerivAt
  have hh := hd.smul_const (basis (0 : Fin 1))
  change fderiv ℝ (fun z => (f ∘ P) z • basis (0 : Fin 1)) θ n 0 = _
  rw [hh.fderiv]
  simp [P, basis, ContinuousLinearMap.smulRight_apply]

private theorem micro_normal (a : Point d → ℝ) (n θ : Point d) (hn : ‖n‖ = 1) :
    normalBlock (Kink.isotropic a θ) n 0 0 = a θ := by
  classical
  have hsum : ∑ j, n j ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hn, one_pow]
  simp only [normalBlock, Matrix.of_apply, Kink.isotropic, Matrix.ite_apply, Matrix.smul_apply,
    Matrix.one_apply, ite_true, smul_eq_mul, mul_one, Matrix.zero_apply]
  simp_rw [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  calc
    ∑ j, n j * a θ * n j = a θ * ∑ j, n j ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = a θ := by rw [hsum, mul_one]

private theorem integrable_phase {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Point d → F} (hg : Continuous g) : Integrable g (torus d) := by
  let K : Set (Fin d → ℝ) := univ.pi fun _ => Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hc := hK.image (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin d => ℝ))
  exact (hg.continuousOn.integrableOn_compact hc).mono_set
    (fun x hx => ⟨fun j => x j, fun j _ => ⟨(hx j).1, (hx j).2.le⟩, rfl⟩)

private theorem depth_continuous {v : LiftFunction d 1} (hv : SmoothNear (cylinder d) v) :
    Continuous (fun θ : Point d => fderiv ℝ v (θ, 0) (0, 1) 0) := by
  obtain ⟨U, hU, hsub, hs⟩ := hv
  have hc : Continuous (fun θ : Point d => fderiv ℝ v (θ, 0)) :=
    continuousOn_univ.mp ((hs.continuousOn_fderiv_of_isOpen hU (by simp)).comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun θ _ => hsub (by simp [cylinder])))
  exact (PiLp.continuous_apply 2 _ 0).comp (hc.clm_apply continuous_const)

public theorem KinkDirichletReduction.of_inputs
    (hrho : KinkRho.Stmt) (hnormal : KinkNormalBlock.Stmt)
    (hcoeff : KinkCoefficient.Stmt) (htrig : KinkTrigAverage.Stmt) :
    KinkDirichletReduction.Stmt := by
  intro d i f h χ H hp hcell a A n V hv
  classical
  have hn := hv.1
  have hadj : adjoint A = A := (hcoeff.2.2.2 i).2.2
  have hχi : χ i 0 = Kink.profile i f := by simp [hcell.1]
  have hlift : DirichletLift A n (fun θ => -Kink.profile i f θ) (V i 0) := by
    simpa only [hadj, hχi] using (hv.2 i 0).1
  have hz (k : Fin d) (hk : k ≠ i) : χ k 0 = 0 := by simp [hcell.1, hk]
  have hslope (θ : Point d) : normalSlope χ V n θ 0 0 =
      1 + n i * (deriv f (θ i) * n i - fderiv ℝ (V i 0) (θ, 0) (0, 1) 0) := by
    simp only [normalSlope, Matrix.add_apply, Matrix.one_apply, ite_true, Matrix.of_apply]
    congr 1
    rw [Finset.sum_eq_single i]
    · rw [hχi, profile_derivative i f (hp.1.differentiable (by simp))]
    · intro k _ hk
      rw [hz k hk, zeroBottom hv k (hz k hk) θ]
      simp
    · simp
  let b := h * (n i)^2 + Kink.rho i n ^ 2
  have hb : (normalBlock H n)⁻¹ 0 0 = b⁻¹ :=
    (hnormal i f h χ H hp hcell n hn).2.1
  have hρ := (hrho i n hn).1
  have ha (θ : Point d) : a θ ≠ 0 := by
    change Kink.scalar (θ i) ≠ 0
    linarith [(hcoeff.1 (θ i)).1]
  have hpoint (θ : Point d) : a θ * normalSlope χ V n θ 0 0 =
      a θ * Kink.rho i n ^ 2 + h * (n i)^2 + n i * Kink.face a n (V i 0) θ := by
    rw [hslope, face_eq a n hn, hρ, (hp.2.2.2.2.2.1 (θ i)).1]
    change a θ * (1 + n i * ((h / a θ - 1) * n i - _) ) = _
    field_simp [ha θ]; ring
  have hsin : Continuous (fun θ : Point d => Kink.sine (θ i)) := by
    unfold Kink.sine
    fun_prop
  have hcos : Continuous (fun θ : Point d => Kink.cosine (θ i)) := by
    unfold Kink.cosine
    fun_prop
  have hac : Continuous a := hcoeff.2.1.continuous.comp (PiLp.continuous_apply 2 _ i)
  have hface : Continuous (fun θ => Kink.face a n (V i 0) θ) := by
    simp_rw [face_eq a n hn]
    exact hac.neg.mul (depth_continuous hlift.1.1)
  have hpair := integrable_phase (hsin.mul hface)
  refine ⟨hlift, hpair, ?_⟩
  let G := dirichletIntegrand A H χ V n (Kink.profile i Kink.sine)
  have hG (θ : Point d) : G θ 0 =
      b⁻¹ * (Kink.rho i n ^ 2 * (Kink.sine (θ i) +
        Kink.sine (θ i) * Kink.cosine (θ i) / 50) +
        (h * (n i)^2) * Kink.sine (θ i) +
        n i * (Kink.sine (θ i) * Kink.face a n (V i 0) θ)) := by
    simp only [G, dirichletIntegrand, vec, WithLp.ofLp_toLp, dirichletMultiplier,
      Matrix.mulVec_apply, dotProduct, Fin.sum_univ_one, Matrix.row_apply,
      Matrix.mul_apply, Matrix.transpose_apply,
      hb, Kink.profile]
    rw [show normalBlock (A θ) n 0 0 = a θ from micro_normal a n θ hn]
    rw [show b⁻¹ * normalSlope χ V n θ 0 0 * a θ =
      b⁻¹ * (a θ * normalSlope χ V n θ 0 0) by ring, hpoint]
    simp only [a, Kink.scalar]
    ring
  have hGi : Integrable G (torus d) := by
    apply integrable_phase
    have he : G = fun θ => G θ 0 • basis (0 : Fin 1) := by
      funext θ
      apply PiLp.ext
      intro k
      have hk : k = 0 := Subsingleton.elim _ _
      subst k
      simp [basis]
    rw [he]
    have hc : Continuous (fun θ => G θ 0) := by
      simp_rw [hG]
      exact continuous_const.mul (((continuous_const.mul (hsin.add
        ((hsin.mul hcos).div_const 50))).add (continuous_const.mul hsin)).add
        (continuous_const.mul (hsin.mul hface)))
    exact hc.smul continuous_const
  change average G 0 = _
  let L : Value 1 →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) 0
  change L (∫ θ, G θ ∂torus d) = _
  rw [← L.integral_comp_comm hGi]
  change (∫ θ, G θ 0 ∂torus d) = _
  simp_rw [hG]
  rw [integral_const_mul, integral_add, integral_add, integral_const_mul,
    integral_add, integral_div, integral_const_mul, integral_const_mul]
  · change b⁻¹ * (Kink.rho i n ^ 2 * (average (fun θ : Point d => Kink.sine (θ i)) +
        average (fun θ : Point d => Kink.sine (θ i) * Kink.cosine (θ i)) / 50) +
        (h * (n i)^2) * average (fun θ : Point d => Kink.sine (θ i)) +
        n i * average (fun θ => Kink.sine (θ i) * Kink.face a n (V i 0) θ)) = _
    rw [(htrig i).1, (htrig i).2.2.1]
    simp [b, div_eq_mul_inv]
    ring
  all_goals apply integrable_phase; fun_prop

end BoundaryLayers
