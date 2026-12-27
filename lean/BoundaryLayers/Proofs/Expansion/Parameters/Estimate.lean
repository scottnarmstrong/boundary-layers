/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Expansion.HalfSpace
public import BoundaryLayers.Proofs.Expansion.Parameters.Periodic
import BoundaryLayers.Proofs.Expansion.Parameters.Cell
import BoundaryLayers.Proofs.Expansion.HalfBasics.Transport
import BoundaryLayers.Proofs.Expansion.JetCalculus.Conversion
import BoundaryLayers.Proofs.Lift.PhysicalCalculus.PhysicalCalculus
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Pointwise bounds for all derivatives of half-space solutions, and linearity.
Expansion paper, (IV) and the rule for parameters in Section 4.3. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers.Parameters

variable {d m : ℕ}

private instance : SFinite (torus d) := by unfold torus; infer_instance

private theorem cylinder_uniqueDiff' (d : ℕ) : UniqueDiffOn ℝ (cylinder d) := by
  have : cylinder d = univ ×ˢ Ici (0 : ℝ) := by ext z; simp [cylinder]
  rw [this]
  exact uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)

public theorem uniqueDiffOn_cylinder (d : ℕ) : UniqueDiffOn ℝ (cylinder d) := cylinder_uniqueDiff' d

public theorem contDiffAt_of_smoothNear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E} {f : E → F} (hf : SmoothNear S f) {z : E}
    (hz : z ∈ S) : ContDiffAt ℝ ∞ f z := by
  obtain ⟨V, hV, hS, h⟩ := hf
  exact h.contDiffAt (hV.mem_nhds (hS hz))

/-- Smooth functions which agree on the cylinder have the same derivatives there. -/
public theorem iteratedFDeriv_eq_of_eqOn_cylinder {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Point d × ℝ → F} (hf : SmoothNear (cylinder d) f) (hg : SmoothNear (cylinder d) g)
    (h : EqOn f g (cylinder d)) (n : ℕ) {z : Point d × ℝ} (hz : z ∈ cylinder d) :
    iteratedFDeriv ℝ n f z = iteratedFDeriv ℝ n g z := by
  have hn : (n : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv (cylinder_uniqueDiff' d)
      ((contDiffAt_of_smoothNear hf hz).of_le hn) hz,
    ← iteratedFDerivWithin_eq_iteratedFDeriv (cylinder_uniqueDiff' d)
      ((contDiffAt_of_smoothNear hg hz).of_le hn) hz]
  exact iteratedFDerivWithin_congr h hz n

/-! ## From the time derivative to all derivatives -/

private theorem depth_bound (n : ℕ) : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : Point d × ℝ → F) (k : Point d → F) (V : Set (Point d × ℝ)), IsOpen V → cylinder d ⊆ V →
    ContDiffOn ℝ ∞ w V → ContDiff ℝ ∞ k → (∀ θ, w (θ, 0) = k θ) → ∀ K M : ℝ,
    (∀ j ≤ n, ∀ θ, ‖iteratedFDeriv ℝ j k θ‖ ≤ K) →
    (∀ j ≤ n, ∀ z ∈ cylinder d, ‖iteratedFDeriv ℝ j (fun x => fderiv ℝ w x (0, 1)) z‖ ≤ M) →
    ∀ z ∈ cylinder d, ‖iteratedFDeriv ℝ n w z‖ ≤ (n + 1) * (K + (1 + z.2) * M) := by
  induction n with
  | zero =>
      intro F _ _ w k V hV hS hw hk h0 K M hK hM z hz
      have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 le_rfl 0)
      have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 le_rfl z hz)
      obtain ⟨θ, t⟩ := z
      have ht : 0 ≤ t := hz
      have hder : ∀ s ∈ Icc (0 : ℝ) t, HasDerivWithinAt (fun s => w (θ, s)) (fderiv ℝ w (θ, s) (0, 1))
          (Icc 0 t) s := by
        intro s hs
        have hd : DifferentiableAt ℝ w (θ, s) :=
          (hw.contDiffAt (hV.mem_nhds (hS (show (θ, s) ∈ cylinder d from hs.1)))).differentiableAt (by simp)
        have hl : HasDerivAt (fun s : ℝ => (θ, s)) ((0, 1) : Point d × ℝ) s :=
          (hasDerivAt_const s θ).prodMk (hasDerivAt_id s)
        exact (hd.hasFDerivAt.comp_hasDerivAt s hl).hasDerivWithinAt
      have h := norm_image_sub_le_of_norm_deriv_le_segment' (C := M) hder (fun s hs => by
        have := hM 0 le_rfl (θ, s) (show (θ, s) ∈ cylinder d from hs.1)
        rwa [norm_iteratedFDeriv_zero] at this) t (right_mem_Icc.mpr ht)
      have h1 : ‖w (θ, 0)‖ ≤ K := by
        rw [h0]
        simpa using hK 0 le_rfl θ
      rw [norm_iteratedFDeriv_zero]
      have h2 := norm_le_norm_add_norm_sub' (w (θ, t)) (w (θ, 0))
      simp only [Nat.cast_zero, zero_add, one_mul, sub_zero] at h ⊢
      nlinarith
  | succ n ih =>
      intro F _ _ w k V hV hS hw hk h0 K M hK hM z hz
      have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (Nat.zero_le _) 0)
      have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Nat.zero_le _) z hz)
      have hz2 : 0 ≤ z.2 := hz
      have hn : (n : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
      let g : Point d × ℝ → F := fun x => fderiv ℝ w x (0, 1)
      have hfd : ContDiffOn ℝ ∞ (fderiv ℝ w) V := hw.fderiv_of_isOpen hV (by simp)
      have hg : ContDiffOn ℝ ∞ g V := hfd.clm_apply contDiffOn_const
      let ρ : (Point d × ℝ →L[ℝ] F) →L[ℝ] (Point d →L[ℝ] F) :=
        (ContinuousLinearMap.compL ℝ (Point d) (Point d × ℝ) F).flip (ContinuousLinearMap.inl ℝ (Point d) ℝ)
      let w1 : Point d × ℝ → (Point d →L[ℝ] F) := fun x => ρ (fderiv ℝ w x)
      have hw1 : ContDiffOn ℝ ∞ w1 V := ρ.contDiff.comp_contDiffOn hfd
      have hinl : ‖ContinuousLinearMap.inl ℝ (Point d) ℝ‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by simp
      have hρ : ‖ρ‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_
        rw [one_mul]
        refine (ContinuousLinearMap.opNorm_comp_le T (ContinuousLinearMap.inl ℝ (Point d) ℝ)).trans ?_
        exact mul_le_of_le_one_right (norm_nonneg _) hinl
      -- the boundary value and the time derivative of `w1`
      have hb1 : ∀ θ, w1 (θ, 0) = fderiv ℝ k θ := by
        intro θ
        have hd : DifferentiableAt ℝ w (θ, 0) :=
          (hw.contDiffAt (hV.mem_nhds (hS (show (θ, (0 : ℝ)) ∈ cylinder d from le_refl (0 : ℝ))))).differentiableAt
            (by simp)
        have h := hd.hasFDerivAt.comp θ (hasFDerivAt_prodMk_left (𝕜 := ℝ) θ (0 : ℝ))
        have he : (w ∘ fun y : Point d => (y, (0 : ℝ))) = k := funext h0
        rw [he] at h
        exact h.fderiv.symm
      have hg1 : ∀ x ∈ V, (fun x => fderiv ℝ w1 x (0, 1)) x = ρ (fderiv ℝ g x) := by
        intro x hx
        have hc : ContDiffAt ℝ ∞ w x := hw.contDiffAt (hV.mem_nhds hx)
        have hd2 : DifferentiableAt ℝ (fderiv ℝ w) x :=
          (hc.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
        have hsym : IsSymmSndFDerivAt ℝ w x := hc.isSymmSndFDerivAt (by simp)
        have h1 : HasFDerivAt w1 (ρ.comp (fderiv ℝ (fderiv ℝ w) x)) x := ρ.hasFDerivAt.comp x hd2.hasFDerivAt
        have h2 := hd2.hasFDerivAt.clm_apply (hasFDerivAt_const ((0, 1) : Point d × ℝ) x)
        change fderiv ℝ w1 x (0, 1) = ρ (fderiv ℝ g x)
        rw [h1.fderiv, show g = fun x => fderiv ℝ w x (0, 1) from rfl, h2.fderiv]
        ext y
        change fderiv ℝ (fderiv ℝ w) x (0, 1) (y, 0) = _
        rw [hsym]
        simp [ρ]
      have hW1 : ‖iteratedFDeriv ℝ n w1 z‖ ≤ (n + 1) * (K + (1 + z.2) * M) := by
        refine ih w1 (fderiv ℝ k) V hV hS hw1 (hk.fderiv_right (by simp)) hb1 K M
          (fun j hj θ => ?_) (fun j hj x hx => ?_) z hz
        · rw [norm_iteratedFDeriv_fderiv]
          exact hK (j + 1) (Nat.succ_le_succ hj) θ
        · have hj' : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
          have he : (fun x => fderiv ℝ w1 x (0, 1)) =ᶠ[𝓝 x] fun x => ρ (fderiv ℝ g x) := by
            filter_upwards [hV.mem_nhds (hS hx)] with y hy
            exact hg1 y hy
          rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
          have hgd : ContDiffAt ℝ ∞ (fderiv ℝ g) x :=
            (hg.contDiffAt (hV.mem_nhds (hS hx))).fderiv_right (by simp)
          refine (ρ.norm_iteratedFDeriv_comp_left (N := ∞) (n := j) hgd hj').trans ?_
          rw [norm_iteratedFDeriv_fderiv]
          exact (mul_le_of_le_one_left (norm_nonneg _) hρ).trans (hM (j + 1) (Nat.succ_le_succ hj) x hx)
      -- assemble the full derivative
      let L1 : (Point d →L[ℝ] F) →L[ℝ] (Point d × ℝ →L[ℝ] F) :=
        (ContinuousLinearMap.compL ℝ (Point d × ℝ) (Point d) F).flip (ContinuousLinearMap.fst ℝ (Point d) ℝ)
      let L2 : F →L[ℝ] (Point d × ℝ →L[ℝ] F) :=
        ContinuousLinearMap.smulRightL ℝ (Point d × ℝ) F (ContinuousLinearMap.snd ℝ (Point d) ℝ)
      have hL1 : ‖L1‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_
        rw [one_mul]
        refine (ContinuousLinearMap.opNorm_comp_le T (ContinuousLinearMap.fst ℝ (Point d) ℝ)).trans ?_
        exact mul_le_of_le_one_right (norm_nonneg _)
          (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
            rw [one_mul]
            exact norm_fst_le x)
      have hL2 : ‖L2‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => ?_
        rw [one_mul]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
        change ‖x.2 • a‖ ≤ ‖a‖ * ‖x‖
        rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_left (norm_snd_le x) (norm_nonneg _)
      have hdec : fderiv ℝ w = fun x => L1 (w1 x) + L2 (g x) := by
        funext x
        refine ContinuousLinearMap.ext fun y => ?_
        have hy : y = (y.1, 0) + y.2 • ((0, 1) : Point d × ℝ) := by ext <;> simp
        change fderiv ℝ w x y = fderiv ℝ w x (y.1, 0) + y.2 • fderiv ℝ w x (0, 1)
        conv_lhs => rw [hy]
        rw [map_add, map_smul]
      have hzV := hV.mem_nhds (hS hz)
      have c1 : ContDiffAt ℝ ∞ (fun x => L1 (w1 x)) z := L1.contDiff.contDiffAt.comp z (hw1.contDiffAt hzV)
      have c2 : ContDiffAt ℝ ∞ (fun x => L2 (g x)) z := L2.contDiff.contDiffAt.comp z (hg.contDiffAt hzV)
      rw [← norm_iteratedFDeriv_fderiv, hdec,
        show (fun x => L1 (w1 x) + L2 (g x)) = (fun x => L1 (w1 x)) + fun x => L2 (g x) from rfl,
        iteratedFDeriv_add_apply (c1.of_le hn) (c2.of_le hn)]
      have e1 : ‖iteratedFDeriv ℝ n (fun x => L1 (w1 x)) z‖ ≤ (n + 1) * (K + (1 + z.2) * M) :=
        (L1.norm_iteratedFDeriv_comp_left (N := ∞) (n := n) (hw1.contDiffAt hzV) hn).trans
          ((mul_le_of_le_one_left (norm_nonneg _) hL1).trans hW1)
      have e2 : ‖iteratedFDeriv ℝ n (fun x => L2 (g x)) z‖ ≤ M :=
        (L2.norm_iteratedFDeriv_comp_left (N := ∞) (n := n) (hg.contDiffAt hzV) hn).trans
          ((mul_le_of_le_one_left (norm_nonneg _) hL2).trans (hM n (Nat.le_succ _) z hz))
      refine (norm_add_le _ _).trans ((add_le_add e1 e2).trans ?_)
      push_cast
      nlinarith [mul_nonneg hz2 hM0]

/-! ## The first derivatives of a half-space solution -/

private theorem phaseD_smoothNear {ν : Point d} {W : LiftFunction d m} (hW : SmoothNear (cylinder d) W)
    (i : Fin d) : SmoothNear (cylinder d) (phaseD ν i W) := by
  obtain ⟨V, hV, hS, h⟩ := hW
  exact ⟨V, hV, hS, (h.fderiv_of_isOpen hV (by simp)).clm_apply contDiffOn_const⟩

private theorem phaseD_periodic {ν : Point d} {W : LiftFunction d m} (hW : ∀ t ≥ 0, Periodic fun y => W (y, t))
    (i : Fin d) : ∀ t > 0, Periodic fun y => phaseD ν i W (y, t) := by
  intro t ht y c
  have he : (fun x => W (x + (lattice c, 0))) =ᶠ[𝓝 (y, t)] W := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
      (show (y, t) ∈ {z : Point d × ℝ | 0 < z.2} from ht)] with x hx
    have := hW x.2 (le_of_lt hx) x.1 c
    simpa [Prod.add_def] using this
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_right] at h
  have h' := congrArg (fun L => L (basis i, -ν i)) h
  simpa [phaseD, Prod.add_def] using h'

/-- All derivatives of a half-space solution grow at most linearly in the depth. They are bounded by finitely
many norms of the data. -/
public theorem solution_estimate {ell : ℝ} (A : Coeff d m) (hd : 2 ≤ d) (hE : Elliptic ell A)
    (hA : SmoothCoefficients A) (ν : Point d) (hν : ‖ν‖ = 1) (hsolve : Expansion.HalfSolve.Stmt)
    (hunique : Expansion.HalfUnique.Stmt) (n : ℕ) :
    ∃ N : ℕ, ∃ C > 0, ∀ (h : Field d m) (G : Fin d → LiftFunction d m) (W : LiftFunction d m) (B : ℝ),
      TorusSmooth h → LiftFluxData G → HalfSolution A ν h G W → CellJetBound N B h →
      ∀ z ∈ cylinder d, ‖iteratedFDeriv ℝ n W z‖ ≤ C * (1 + z.2) * (B + momentNorm 0 N G) := by
  obtain ⟨k, hk⟩ := hsolve (d := d) (m := m) ell hd hE.1 (n + d + 3)
  obtain ⟨M₀, hM₀, hM⟩ := coefficient_bound A hA k
  obtain ⟨C₁, hC₁, hsol⟩ := hk M₀ hM₀
  choose CS hCS hslab using fun r => LiftGradSlab.proof d r m
  let S : ℝ := ∑ r ∈ Finset.range (n + 1), CS r
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun r _ => (hCS r).le
  let Q : ℝ := S * 2 ^ (n + d + 3) * C₁
  have hQ0 : 0 ≤ Q := by positivity
  let D : ℝ := max 1 (d : ℝ) ^ n
  have hD1 : 1 ≤ D := one_le_pow₀ (le_max_left _ _)
  refine ⟨n + d + 4, 2 ^ n * (n + 1) * (D + d * Q + 1), by positivity, ?_⟩
  intro h G W B hh hG hW hB z hz
  obtain ⟨W₀, hW₀, hmem, hbound⟩ := hsol A hE hA hM ν hν h G hh hG
  have heq : EqOn W W₀ (cylinder d) :=
    hunique ell A hd hE hA ν hν h G W W₀ (fun i => (hG i).1) hW hW₀
  rw [iteratedFDeriv_eq_of_eqOn_cylinder hW.smooth hW₀.smooth heq n hz]
  have hmom := hbound B hB
  set Mom : ℝ := momentNorm 0 (n + d + 4) G with hMom
  have hmomle : momentNorm 0 (n + d + 3) G ≤ Mom := by
    rw [hMom]
    unfold momentNorm
    refine Finset.sum_le_sum fun i _ => ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun _ _ _ => lpNorm_nonneg
  have hMom0 : 0 ≤ Mom := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun _ _ => lpNorm_nonneg
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB [] (Nat.zero_le _) 0)
  have hν1 : ‖ν‖ ≤ 1 := hν.le
  -- the lift to the boundary phase
  let v : Point d × ℝ → Value m := W₀ ∘ HalfSpace.shear ν
  have hv : SmoothNear (cylinder d) v := HalfSpace.smoothNear_comp_shear ν hW₀.smooth
  have hrow : ∀ i, liftDeriv ν i v = phaseD ν i W₀ ∘ HalfSpace.shear ν :=
    fun i => HalfSpace.liftDeriv_comp_shear_phaseD ν i W₀
  have hDs : ∀ i, SmoothNear (cylinder d) (phaseD ν i W₀) := fun i => phaseD_smoothNear hW₀.smooth i
  have hDp : ∀ i, ∀ t > 0, Periodic fun y => phaseD ν i W₀ (y, t) := fun i => phaseD_periodic hW₀.periodic i
  have hclass : LiftClass ν v := by
    refine ⟨hv, fun t ht => HalfSpace.periodic_comp_shear ν (hW₀.periodic t ht), fun i r => ?_⟩
    rw [hrow]
    have h := HalfSpace.memLp_weighted_comp_shear ν hν1 (p := 2) (hDs i) (hDp i) 0 r
      (by simpa only [pow_zero, one_smul] using hmem i r)
    simpa only [pow_zero, one_smul] using h
  have hjet : ∀ R ≤ n + d + 3, liftGradJet ν v R ≤ 2 ^ (n + d + 3) * momentNorm 0 (n + d + 3)
      (fun i => phaseD ν i W₀) := by
    intro R hR
    unfold liftGradJet momentNorm
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Fin.sum_univ_eq_sum_range (fun j => normLp 2 (cylinderMeasure d) (iteratedFDeriv ℝ j (liftDeriv ν i v)))
      (R + 1), Finset.mul_sum]
    refine (Finset.sum_le_sum fun j (hj : j ∈ Finset.range (R + 1)) => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ =>
        mul_nonneg (by positivity) lpNorm_nonneg)
    have h := HalfSpace.normLp_weighted_comp_shear_le ν hν1 (hDs i) (hDp i) 0 j
    simp only [pow_zero, one_smul] at h
    rw [hrow]
    simp only [pow_zero, one_smul]
    refine h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two ?_) lpNorm_nonneg)
    have := Finset.mem_range.mp hj
    omega
  have hrowbound : ∀ r ≤ n, ∀ i, ∀ x ∈ cylinder d,
      ‖iteratedFDeriv ℝ r (liftDeriv ν i v) x‖ ≤ Q * (B + Mom) := by
    intro r hr i x hx
    have h1 := (hslab r ν v hclass).1 i x.1 x.2 hx
    have h2 := hjet (r + d + 3) (by omega)
    have h3 : momentNorm 0 (n + d + 3) (fun i => phaseD ν i W₀) ≤ C₁ * (B + Mom) :=
      hmom.trans (mul_le_mul_of_nonneg_left (by gcongr) hC₁.le)
    have h4 : CS r ≤ S := Finset.single_le_sum (fun r _ => (hCS r).le) (Finset.mem_range.mpr (by omega))
    refine h1.trans ?_
    calc CS r * liftGradJet ν v (r + d + 3) ≤ S * (2 ^ (n + d + 3) * (C₁ * (B + Mom))) := by
          refine mul_le_mul h4 (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) ?_ hS0
          exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => lpNorm_nonneg
      _ = Q * (B + Mom) := by ring
  -- the time derivative of the lift
  obtain ⟨V, hV, hVS, hvV⟩ := hv
  have hrs : ∀ i, ∀ x ∈ cylinder d, ContDiffAt ℝ ∞ (liftDeriv ν i v) x := by
    intro i x hx
    rw [hrow]
    exact contDiffAt_of_smoothNear (HalfSpace.smoothNear_comp_shear ν (hDs i)) hx
  have hdt : ∀ x, fderiv ℝ v x (0, 1) = ∑ i, (-ν i) • liftDeriv ν i v x := by
    intro x
    have e1 : fderiv ℝ v x = (fderiv ℝ W₀ (HalfSpace.shear ν x)).comp
        (HalfSpace.shear ν : (Point d × ℝ) →L[ℝ] (Point d × ℝ)) := (HalfSpace.shear ν).comp_right_fderiv
    have e2 : ∑ i, (-ν i) • liftDeriv ν i v x =
        fderiv ℝ W₀ (HalfSpace.shear ν x) (∑ i, (-ν i) • ((basis i, -ν i) : Point d × ℝ)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hrow]
      rfl
    have e3 : (∑ i, (-ν i) • ((basis i, -ν i) : Point d × ℝ)) = (-ν, 1) := by
      have h1 : ν = ∑ i, ν i • basis i := by
        conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr ν]
        simp [basis]
      have h2 : ∑ i, ν i * ν i = 1 := by
        have := EuclideanSpace.norm_sq_eq ν
        rw [hν, one_pow] at this
        rw [this]
        exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq]
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]
        simp only [Prod.smul_fst, neg_smul, Prod.fst_neg, Finset.sum_neg_distrib]
        rw [← h1]
      · rw [Prod.snd_sum]
        simpa using h2
    have e4 : HalfSpace.shear ν ((0, 1) : Point d × ℝ) = (-ν, 1) := by
      rw [HalfSpace.shear_apply]
      simp
    rw [e1, e2, e3]
    change fderiv ℝ W₀ (HalfSpace.shear ν x) (HalfSpace.shear ν (0, 1)) = _
    rw [e4]
  have hdtbound : ∀ j ≤ n, ∀ x ∈ cylinder d,
      ‖iteratedFDeriv ℝ j (fun x => fderiv ℝ v x (0, 1)) x‖ ≤ d * (Q * (B + Mom)) := by
    intro j hj x hx
    rw [show (fun x => fderiv ℝ v x (0, 1)) = fun x => ∑ i, (-ν i) • liftDeriv ν i v x from funext hdt,
      iteratedFDeriv_comb (fun i => -ν i) (fun i => liftDeriv ν i v) x (fun i => hrs i x hx) j]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => ?_).trans_eq (show ∑ _i : Fin d, Q * (B + Mom) = _ by simp)
    rw [norm_smul, norm_neg]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hrowbound j hj i x hx)
    exact (PiLp.norm_apply_le ν i).trans hν1
  have hhbound : ∀ j ≤ n, ∀ θ, ‖iteratedFDeriv ℝ j h θ‖ ≤ D * B := by
    intro j hj θ
    have hB' : CellJetBound n B h := fun w hw x => hB w (by omega) x
    exact (JetBound.id_iff.mp (JetBound.of_cellJetBound hh.1 hB')) j hj θ (mem_univ _)
  have hvbound := depth_bound n v h V hV hVS hvV hh.1 (fun θ => by
    change W₀ (θ - (0 : ℝ) • ν, 0) = h θ
    rw [zero_smul, sub_zero]
    exact hW₀.trace θ) (D * B) (d * (Q * (B + Mom))) hhbound hdtbound
  have hback : v ∘ HalfSpace.shear (-ν) = W₀ := HalfSpace.comp_shear_neg ν W₀
  have h1 := HalfSpace.norm_iteratedFDeriv_comp_shear_le (-ν) (by rwa [norm_neg]) v n z
  rw [hback] at h1
  have h2 := hvbound (HalfSpace.shear (-ν) z) (show 0 ≤ (HalfSpace.shear (-ν) z).2 from hz)
  rw [HalfSpace.shear_snd] at h2
  refine (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans ?_
  have hz2 : 0 ≤ z.2 := hz
  have h3 : D * B + (1 + z.2) * (d * (Q * (B + Mom))) ≤ (D + d * Q + 1) * (1 + z.2) * (B + Mom) := by
    have hD0 : 0 ≤ D := le_trans zero_le_one hD1
    have e1 : D * B ≤ D * ((1 + z.2) * (B + Mom)) := by
      refine mul_le_mul_of_nonneg_left ?_ hD0
      nlinarith [mul_nonneg hz2 (add_nonneg hB0 hMom0)]
    have e2 : (0 : ℝ) ≤ (1 + z.2) * (B + Mom) := by positivity
    nlinarith
  calc (2 : ℝ) ^ n * ((n + 1) * (D * B + (1 + z.2) * (d * (Q * (B + Mom)))))
      ≤ 2 ^ n * ((n + 1) * ((D + d * Q + 1) * (1 + z.2) * (B + Mom))) := by gcongr
    _ = 2 ^ n * (n + 1) * (D + d * Q + 1) * (1 + z.2) * (B + Mom) := by ring

/-! ## Linearity -/

private theorem act_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : E → Tensor d m}
    {G : Fin d → E → Value m} {x : E} (ha : ∀ i j α β, ContDiffAt ℝ ∞ (fun y => a y i j α β) x)
    (hG : ∀ j, ContDiffAt ℝ ∞ (G j) x) (i : Fin d) : ContDiffAt ℝ ∞ (fun y => act (a y) (fun j => G j y) i) x := by
  refine contDiffAt_euclidean.mpr fun α => ?_
  change ContDiffAt ℝ ∞ (fun y => ∑ j, ∑ β, a y i j α β * G j y β) x
  exact ContDiffAt.sum fun j _ => ContDiffAt.sum fun β _ => (ha i j α β).mul (contDiffAt_euclidean.mp (hG j) β)

private theorem phaseD_comb {κ : Type} [Fintype κ] (ν : Point d) (c : κ → ℝ) (W : κ → LiftFunction d m)
    {z : Point d × ℝ} (hW : ∀ k, DifferentiableAt ℝ (W k) z) (i : Fin d) :
    phaseD ν i (fun x => ∑ k, c k • W k x) z = ∑ k, c k • phaseD ν i (W k) z := by
  unfold phaseD
  rw [fderiv_fun_sum (fun k _ => (hW k).fun_const_smul (c k)), _root_.sum_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [fderiv_fun_const_smul (hW k)]; rfl

/-- A linear combination of half-space solutions solves the problem for the combined data. -/
public theorem halfSolution_comb {κ : Type} [Fintype κ] {A : Coeff d m} (hA : SmoothCoefficients A) {ν : Point d}
    (c : κ → ℝ) (h : κ → Field d m) (G : κ → Fin d → LiftFunction d m) (W : κ → LiftFunction d m)
    (hG : ∀ k i, SmoothNear (cylinder d) (G k i)) (hW : ∀ k, HalfSolution A ν (h k) (G k) (W k)) :
    HalfSolution A ν (fun y => ∑ k, c k • h k y) (fun i z => ∑ k, c k • G k i z)
      (fun z => ∑ k, c k • W k z) := by
  have hWat : ∀ k, ∀ z ∈ cylinder d, ContDiffAt ℝ ∞ (W k) z :=
    fun k z hz => contDiffAt_of_smoothNear (hW k).smooth hz
  have hDW : ∀ (z : Point d × ℝ), z ∈ cylinder d → ∀ i,
      phaseD ν i (fun x => ∑ k, c k • W k x) z = ∑ k, c k • phaseD ν i (W k) z :=
    fun z hz i => phaseD_comb ν c W (fun k => (hWat k z hz).differentiableAt (by simp)) i
  refine ⟨?_, fun t ht y l => ?_, fun i => ?_, fun y t ht => ?_, fun y => ?_⟩
  · choose V hV hS hs using fun k => (hW k).smooth
    refine ⟨⋂ k, V k, isOpen_iInter_of_finite hV, subset_iInter hS, ?_⟩
    exact ContDiffOn.sum fun k _ => ((hs k).mono (iInter_subset _ k)).const_smul (c k)
  · exact Finset.sum_congr rfl fun k _ => congrArg (c k • ·) ((hW k).periodic t ht y l)
  · have hm : MemLp (fun z => ∑ k, c k • phaseD ν i (W k) z) 2 (cylinderMeasure d) :=
      memLp_finsetSum _ fun k _ => MemLp.const_smul ((hW k).energy i) (c k)
    refine (memLp_congr_ae ?_).mpr hm
    have hpos : ∀ᵐ z ∂cylinderMeasure d, 0 < z.2 :=
      (Measure.quasiMeasurePreserving_snd (μ := torus d) (ν := volume.restrict (Ioi (0 : ℝ)))).ae
        (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hpos] with z hz
    exact hDW z (le_of_lt hz) i
  · let T : κ → Fin d → LiftFunction d m :=
      fun k i z => act (A z.1) (fun j => phaseD ν j (W k) z) i + G k i z
    have hmem : (y, t) ∈ cylinder d := le_of_lt ht
    have hTd : ∀ k i, DifferentiableAt ℝ (T k i) (y, t) := by
      intro k i
      refine (ContDiffAt.add ?_ (contDiffAt_of_smoothNear (hG k i) hmem)).differentiableAt (n := ∞) (by simp)
      refine act_contDiffAt (fun i j α β => ((hA.2 i j α β).comp contDiff_fst).contDiffAt) (fun j => ?_) i
      exact contDiffAt_of_smoothNear (phaseD_smoothNear (hW k).smooth j) hmem
    have hev : ∀ i, (fun z => act (A z.1) (fun j => phaseD ν j (fun x => ∑ k, c k • W k x) z) i +
        ∑ k, c k • G k i z) =ᶠ[𝓝 (y, t)] fun z => ∑ k, c k • T k i z := by
      intro i
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
        (show (y, t) ∈ {z : Point d × ℝ | 0 < z.2} from ht)] with z hz
      have hzc : z ∈ cylinder d := le_of_lt hz
      have he : (fun j => phaseD ν j (fun x => ∑ k, c k • W k x) z) =
          fun j => ∑ k, c k • phaseD ν j (W k) z := funext fun j => hDW z hzc j
      rw [he, act_comb (A z.1) c (fun k j => phaseD ν j (W k) z) i, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [smul_add]
    have hsum : ∀ i, phaseD ν i (fun z => act (A z.1) (fun j => phaseD ν j (fun x => ∑ k, c k • W k x) z) i +
        ∑ k, c k • G k i z) (y, t) = ∑ k, c k • phaseD ν i (T k i) (y, t) := by
      intro i
      rw [← phaseD_comb ν c (fun k => T k i) (fun k => hTd k i) i]
      exact congrArg (fun L => L (basis i, -ν i)) ((hev i).fderiv_eq (𝕜 := ℝ))
    simp only [hsum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.smul_sum]
    have := (hW k).equation y t ht
    change c k • ∑ i, phaseD ν i (T k i) (y, t) = 0
    rw [this, smul_zero]
  · exact Finset.sum_congr rfl fun k _ => by rw [(hW k).trace y]

/-- Only the values on the cylinder matter. -/
public theorem halfSolution_congr {A : Coeff d m} {ν : Point d} {h : Field d m} {G : Fin d → LiftFunction d m}
    {V W : LiftFunction d m} (hV : HalfSolution A ν h G V) (hW : SmoothNear (cylinder d) W)
    (he : EqOn W V (cylinder d)) : HalfSolution A ν h G W := by
  have hD : ∀ z ∈ cylinder d, ∀ i, phaseD ν i W z = phaseD ν i V z := by
    intro z hz i
    have h := iteratedFDeriv_eq_of_eqOn_cylinder hW hV.smooth he 1 hz
    have := congrArg (fun T => T fun _ => ((basis i, -ν i) : Point d × ℝ)) h
    simpa [phaseD, iteratedFDeriv_one_apply] using this
  have hpos : ∀ᵐ z ∂cylinderMeasure d, 0 < z.2 :=
    (Measure.quasiMeasurePreserving_snd (μ := torus d) (ν := volume.restrict (Ioi (0 : ℝ)))).ae
      (ae_restrict_mem measurableSet_Ioi)
  refine ⟨hW, fun t ht y l => ?_, fun i => ?_, fun y t ht => ?_, fun y => ?_⟩
  · change W (y + lattice l, t) = W (y, t)
    rw [he (show (y + lattice l, t) ∈ cylinder d from ht), he (show (y, t) ∈ cylinder d from ht)]
    exact hV.periodic t ht y l
  · refine (memLp_congr_ae ?_).mpr (hV.energy i)
    filter_upwards [hpos] with z hz
    exact hD z (le_of_lt hz) i
  · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hV.equation y t ht)
    have hev : (fun z => act (A z.1) (fun j => phaseD ν j W z) i + G i z) =ᶠ[𝓝 (y, t)]
        fun z => act (A z.1) (fun j => phaseD ν j V z) i + G i z := by
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
        (show (y, t) ∈ {z : Point d × ℝ | 0 < z.2} from ht)] with z hz
      have : (fun j => phaseD ν j W z) = fun j => phaseD ν j V z := funext fun j => hD z (le_of_lt hz) j
      rw [this]
    unfold phaseD
    exact congrArg (fun L => L (basis i, -ν i)) (hev.fderiv_eq (𝕜 := ℝ))
  · rw [he (show (y, (0 : ℝ)) ∈ cylinder d from le_refl (0 : ℝ))]
    exact hV.trace y

end BoundaryLayers.Parameters
