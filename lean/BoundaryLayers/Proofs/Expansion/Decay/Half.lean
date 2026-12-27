/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Expansion.HalfSpace
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Expansion.Decay.Forced
import BoundaryLayers.Proofs.Expansion.Decay.FreePart
import BoundaryLayers.Proofs.Expansion.Decay.Homogeneous
import BoundaryLayers.Proofs.Expansion.JetCalculus.Conversion
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-! Boundary values without source: the limit is free, and the remainder decays on the depth `T`. Expansion paper,
Lemma 6.2. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.Decay

open BoundaryLayers.HalfSpace

variable {d m : ℕ}

private theorem norm_project_le (ν x : Point d) (hν : ‖ν‖ = 1) : ‖project ν x‖ ≤ ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [project, norm_sub_sq_real, real_inner_smul_right, norm_smul, hν, mul_one, real_inner_comm ν x,
    Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (inner ℝ ν x)]

private theorem inner_project (ν x : Point d) (hν : ‖ν‖ = 1) : inner ℝ ν (project ν x) = (0 : ℝ) := by
  rw [project, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hν, one_pow, mul_one,
    sub_self]

/-- A function which is constant along the planes orthogonal to `ν` has no derivative along them. -/
private theorem fderiv_free {ν : Point d} {P : Field d m} (hP : TorusSmooth P)
    (hfree : ∀ y w, inner ℝ ν w = 0 → P (y + w) = P y) (x v : Point d) (hv : inner ℝ ν v = (0 : ℝ)) :
    fderiv ℝ P x v = 0 := by
  have h1 := ((hP.1.differentiable (by simp) x).hasFDerivAt).hasLineDerivAt v
  have h2 : HasLineDerivAt ℝ P (0 : Value m) x v := by
    have h3 : (fun t : ℝ => P (x + t • v)) = fun _ => P x := by
      funext t
      exact hfree x _ (by rw [real_inner_smul_right, hv, mul_zero])
    unfold HasLineDerivAt
    rw [h3]
    exact hasDerivAt_const _ _
  exact h1.unique h2

/-- The solution below the depth `s`, after removal of a free function, is a solution again. -/
private theorem halfSolution_shift {A : Coeff d m} {ν : Point d} (hν : ‖ν‖ = 1) {h : Field d m}
    {W : LiftFunction d m} (hW : HalfSolution A ν h 0 W) {s : ℝ} (hs : 0 ≤ s) {P : Field d m}
    (hP : TorusSmooth P) (hfree : ∀ y w, inner ℝ ν w = 0 → P (y + w) = P y) :
    ∃ V : LiftFunction d m, HalfSolution A ν (fun y => W (y, s) - P y) 0 V ∧
      ∀ (i : Fin d) (n : ℕ) (y : Point d) (t : ℝ), 0 ≤ t →
        iteratedFDeriv ℝ n (phaseD ν i V) (y, t) = iteratedFDeriv ℝ n (phaseD ν i W) (y, t + s) := by
  obtain ⟨O, hO, hsub, hWs⟩ := hW.smooth
  set a : Point d × ℝ := (0, s) with ha
  set Q : Point d × ℝ → Value m := fun z => P (z.1 + z.2 • ν) with hQ
  set V : LiftFunction d m := fun z => W (z + a) - Q z with hV
  set O' : Set (Point d × ℝ) := (fun z => z + a) ⁻¹' O with hO'
  have hO'o : IsOpen O' := hO.preimage (by fun_prop)
  have hsub' : cylinder d ⊆ O' := by
    intro z hz
    refine hsub (show (0 : ℝ) ≤ z.2 + s from add_nonneg hz hs)
  have hQs : ContDiff ℝ ∞ Q := hP.1.comp (contDiff_fst.add (contDiff_snd.smul contDiff_const))
  have hWa : ContDiffOn ℝ ∞ (fun z => W (z + a)) O' :=
    hWs.comp (contDiff_id.add contDiff_const).contDiffOn fun _ hz => hz
  have hVs : ContDiffOn ℝ ∞ V O' := hWa.sub hQs.contDiffOn
  have hQD (i : Fin d) (z : Point d × ℝ) : fderiv ℝ Q z (basis i, -ν i) = 0 := by
    set Λ : Point d × ℝ →L[ℝ] Point d :=
      ContinuousLinearMap.fst ℝ (Point d) ℝ + (ContinuousLinearMap.snd ℝ (Point d) ℝ).smulRight ν with hΛ
    have h1 : Q = P ∘ Λ := rfl
    have h2 := ((hP.1.differentiable (by simp) (Λ z)).hasFDerivAt).comp z Λ.hasFDerivAt
    rw [h1, h2.fderiv]
    change fderiv ℝ P (Λ z) (basis i + (-ν i) • ν) = 0
    have h3 : basis i + (-ν i) • ν = project ν (basis i) := by
      have h4 : inner ℝ ν (basis i) = ν i := by simp [basis, EuclideanSpace.inner_single_right]
      rw [project, h4, neg_smul, sub_eq_add_neg]
    rw [h3]
    exact fderiv_free hP hfree _ _ (inner_project ν _ hν)
  have hD (i : Fin d) : EqOn (phaseD ν i V) (fun z => phaseD ν i W (z + a)) O' := by
    intro z hz
    have h1 : DifferentiableAt ℝ (fun z => W (z + a)) z :=
      (hWa.contDiffAt (hO'o.mem_nhds hz)).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ Q z := hQs.differentiable (by simp) z
    unfold phaseD
    rw [show V = (fun z => W (z + a)) - Q from rfl, fderiv_sub h1 h2, _root_.sub_apply, hQD, sub_zero,
      fderiv_comp_add_right]
  have hjet (i : Fin d) (n : ℕ) (y : Point d) (t : ℝ) (ht : 0 ≤ t) :
      iteratedFDeriv ℝ n (phaseD ν i V) (y, t) = iteratedFDeriv ℝ n (phaseD ν i W) (y, t + s) := by
    have hz : (y, t) ∈ O' := hsub' (show (0 : ℝ) ≤ t from ht)
    rw [(((hD i).eventuallyEq_of_mem (hO'o.mem_nhds hz)).iteratedFDeriv ℝ n).eq_of_nhds,
      iteratedFDeriv_comp_add_right]
    congr 1
    simp [ha]
  refine ⟨V, ⟨⟨O', hO'o, hsub', hVs⟩, fun t ht y k => ?_, fun i => ?_, fun y t ht => ?_, fun y => ?_⟩, hjet⟩
  · have h1 : W ((y + lattice k, t) + a) = W ((y, t) + a) := by
      have := hW.periodic (t + s) (add_nonneg ht hs) y k
      simpa [ha, Prod.add_def] using this
    have h2 : Q (y + lattice k, t) = Q (y, t) := by
      change P (y + lattice k + t • ν) = P (y + t • ν)
      rw [add_right_comm]
      exact hP.2 _ k
    change W ((y + lattice k, t) + a) - Q (y + lattice k, t) = W ((y, t) + a) - Q (y, t)
    rw [h1, h2]
  · have hmp : MeasurePreserving (Prod.map (id : Point d → Point d) fun t : ℝ => t + s)
        (cylinderMeasure d) ((torus d).prod (volume.restrict (Ioi s))) := by
      have : IsFiniteMeasure (torus d) := ⟨by
        rw [(TorusQuotientMeasure.proof d).2]
        exact ENNReal.one_lt_top⟩
      refine (MeasurePreserving.id _).prod ?_
      have h1 := (measurePreserving_add_right (volume : Measure ℝ) s).restrict_preimage
        (measurableSet_Ioi (a := s))
      have h2 : (fun t : ℝ => t + s) ⁻¹' Ioi s = Ioi 0 := by
        ext t
        simp
      rwa [h2] at h1
    have h3 : MemLp (phaseD ν i W) 2 ((torus d).prod (volume.restrict (Ioi s))) := by
      refine (hW.energy i).mono_measure ?_
      exact Measure.prod_mono le_rfl (Measure.restrict_mono (Ioi_subset_Ioi hs) le_rfl)
    have h4 := h3.comp_measurePreserving hmp
    have h5 : ∀ᵐ z ∂cylinderMeasure d, 0 < z.2 :=
      (Measure.quasiMeasurePreserving_snd (μ := torus d) (ν := volume.restrict (Ioi (0 : ℝ)))).ae
        (ae_restrict_mem measurableSet_Ioi)
    refine h4.ae_eq (h5.mono fun z hz => ?_)
    have h6 := hD i (hsub' (show (0 : ℝ) ≤ z.2 from hz.le))
    rw [h6]
    change phaseD ν i W (z.1, z.2 + s) = phaseD ν i W (z + a)
    congr 1
    refine Prod.ext ?_ ?_ <;> simp [ha]
  · have hz : (y, t) ∈ O' := hsub' (show (0 : ℝ) ≤ t from ht.le)
    have h1 := hW.equation y (t + s) (by linarith)
    have h2 (i : Fin d) : phaseD ν i (fun z => act (A z.1) (fun j => phaseD ν j V z) i +
        (0 : Fin d → LiftFunction d m) i z) (y, t) =
        phaseD ν i (fun z => act (A z.1) (fun j => phaseD ν j W z) i +
          (0 : Fin d → LiftFunction d m) i z) (y, t + s) := by
      set F : LiftFunction d m := fun z => act (A z.1) (fun j => phaseD ν j W z) i +
        (0 : Fin d → LiftFunction d m) i z with hF
      have h3 : (fun z => act (A z.1) (fun j => phaseD ν j V z) i + (0 : Fin d → LiftFunction d m) i z)
          =ᶠ[𝓝 (y, t)] fun z => F (z + a) := by
        filter_upwards [hO'o.mem_nhds hz] with w hw
        have h4 : (fun j => phaseD ν j V w) = fun j => phaseD ν j W (w + a) :=
          funext fun j => hD j hw
        have h5 : (w + a).1 = w.1 := by simp [ha]
        simp only [hF, h4, h5]
        rfl
      unfold phaseD at h3 ⊢
      rw [h3.fderiv_eq, fderiv_comp_add_right]
      congr 2
      simp [ha]
    simp only [h2]
    exact h1
  · change W ((y, 0) + a) - P (y + (0 : ℝ) • ν) = W (y, s) - P y
    rw [zero_smul, add_zero]
    congr 2
    simp [ha]

/-- Every step of the iteration gains one factor `T/(1+t)`. Expansion paper, Lemma 6.2, Step 2. -/
public theorem iterated_decay (d m : ℕ) (hd : 2 ≤ d) (ell : ℝ) (hell : 0 < ell) (σ n : ℕ) :
    ∀ J : ℕ, ∃ k : ℕ, ∀ M₀ H : ℝ, 0 ≤ M₀ → 1 ≤ H → ∃ C > 0, ∀ A : Coeff d m, Elliptic ell A →
      SmoothCoefficients A → CoefficientBound k M₀ A → ∀ (ν : Point d) (T : ℝ), ‖ν‖ = 1 → 1 ≤ T →
      ModeGap H σ ν T → ∀ (h : Field d m) (W : LiftFunction d m) (B : ℝ), TorusSmooth h →
      CellJetBound k B h → HalfSolution A ν h 0 W → ∀ (y : Point d) (t : ℝ), 0 ≤ t → ∀ j ≤ J, ∀ i,
        ‖iteratedFDeriv ℝ j (phaseD ν i W) (y, t)‖ ≤ C * B / (1 + t) * (T / (1 + t)) ^ n := by
  induction n with
  | zero =>
    intro J
    obtain ⟨k, hk⟩ := homogeneous_bounds d m J hd ell hell
    refine ⟨k, fun M₀ H hM₀ _ => ?_⟩
    obtain ⟨C, hC, hb⟩ := hk M₀ hM₀
    refine ⟨C, hC, fun A hA hAs hAk ν T hν _ _ h W B hh hB hW y t ht j hj i => ?_⟩
    have h1 := (hb A hA hAs hAk ν hν h W B hh hB hW (y, t) ht j hj).2 i
    rw [pow_zero, mul_one, le_div_iff₀ (by linarith : (0 : ℝ) < 1 + t), mul_comm]
    exact h1
  | succ n ih =>
    intro J
    obtain ⟨k1, hk1⟩ := homogeneous_bounds d m J hd ell hell
    obtain ⟨Cf, hCf, hfp⟩ := exists_freePart d m k1 σ
    obtain ⟨kn, hkn⟩ := ih (σ + k1 + d + 2)
    refine ⟨max k1 kn, fun M₀ H hM₀ hH => ?_⟩
    obtain ⟨C1, hC1, h1⟩ := hk1 M₀ hM₀
    obtain ⟨Cn, hCn, hn⟩ := hkn M₀ H hM₀ hH
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have hH0 : 0 < H := one_pos.trans_le hH
    set C := C1 * Cf * H * d * Cn * 2 ^ (n + 2) with hC
    refine ⟨C, by positivity, ?_⟩
    intro A hA hAs hAk ν T hν hT hgap h W B hh hB hW y t ht j hj i
    have hT0 : 0 < T := one_pos.trans_le hT
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB [] (Nat.zero_le _) 0)
    set s := t / 2 with hs
    have hs0 : 0 ≤ s := by positivity
    have hs1 : 0 < 1 + s := by linarith
    obtain ⟨O, hO, hsub, hWs⟩ := id hW.smooth
    have hsO (x : Point d) : (x, s) ∈ O := hsub (show (0 : ℝ) ≤ s from hs0)
    set f : Field d m := fun x => W (x, s) with hf
    have hfs : TorusSmooth f := by
      refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, hW.periodic s hs0⟩
      exact (hWs.contDiffAt (hO.mem_nhds (hsO x))).comp x (contDiffAt_id.prodMk contDiffAt_const)
    set M := d * (Cn * B / (1 + s) * (T / (1 + s)) ^ n) with hM
    have hbase : 0 ≤ Cn * B / (1 + s) * (T / (1 + s)) ^ n := by
      have h2 : 0 ≤ Cn * B / (1 + s) := div_nonneg (mul_nonneg hCn.le hB0) hs1.le
      exact mul_nonneg h2 (pow_nonneg (div_nonneg hT0.le hs1.le) _)
    have hder (i' : Fin d) (w : List (Fin d)) (hw : w.length ≤ σ + k1 + d + 2) (x : Point d) :
        ‖cellDerivs w (fun x => fderiv ℝ f x (project ν (basis i'))) x‖ ≤ M := by
      set v := project ν (basis i') with hv
      have hv0 : inner ℝ ν v = (0 : ℝ) := inner_project ν _ hν
      have hvn : ‖v‖ ≤ 1 := (norm_project_le ν _ hν).trans (by simp [basis])
      have hE (l : Fin d) : ContDiffOn ℝ ∞ (phaseD ν l W) O := contDiffOn_dirD hO hWs (basis l, -ν l)
      have hsl (l : Fin d) : ContDiff ℝ ∞ fun x => phaseD ν l W (x, s) :=
        contDiff_iff_contDiffAt.2 fun x =>
          ((hE l).contDiffAt (hO.mem_nhds (hsO x))).comp x (contDiffAt_id.prodMk contDiffAt_const)
      have hsum : (fun x => fderiv ℝ f x v) = fun x => ∑ l, v l • phaseD ν l W (x, s) := by
        funext x
        have h2 : DifferentiableAt ℝ W (x, s) :=
          (hWs.contDiffAt (hO.mem_nhds (hsO x))).differentiableAt (by simp)
        have h3 := h2.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x s)
        rw [show f = W ∘ fun x => (x, s) from rfl, h3.fderiv]
        change fderiv ℝ W (x, s) (v, 0) = _
        have h4 : ∑ l, v l • ((basis l, -ν l) : Point d × ℝ) = (v, 0) := by
          have ha : ∑ l, v l • basis l = v := by
            have := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
            simpa [basis] using this
          have hb : ∑ l, v l * ν l = 0 := by
            rw [PiLp.inner_apply] at hv0
            simpa using hv0
          refine Prod.ext ?_ ?_
          · simp [Prod.fst_sum, ha]
          · simp [Prod.snd_sum, hb]
        rw [← h4, map_sum]
        simp only [map_smul]
        rfl
      have hcd : ContDiff ℝ ∞ fun x => fderiv ℝ f x v :=
        (hfs.1.fderiv_right (by exact le_rfl)).clm_apply contDiff_const
      rw [JetBound.cellDerivs_eq_iteratedFDeriv hcd]
      refine ((iteratedFDeriv ℝ w.length (fun x => fderiv ℝ f x v) x).le_opNorm _).trans ?_
      refine le_trans (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        fun _ _ => by simp [basis])) ?_
      have hat (l : Fin d) : ContDiffAt ℝ w.length (fun x => phaseD ν l W (x, s)) x :=
        ((hsl l).of_le (by exact_mod_cast le_top)).contDiffAt
      rw [hsum, iteratedFDeriv_fun_sum_apply (f := fun l x => v l • phaseD ν l W (x, s)) (u := Finset.univ)
        fun l _ => (hat l).const_smul (v l)]
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ => Cn * B / (1 + s) * (T / (1 + s)) ^ n) fun l _ => ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      rw [iteratedFDeriv_const_smul_apply' (hat l), norm_smul]
      refine (mul_le_of_le_one_left (norm_nonneg _) ((PiLp.norm_apply_le v l).trans hvn)).trans ?_
      rw [iteratedFDeriv_slice hO (hE l) _ (hsO x)]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      refine le_trans (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        fun _ _ => ContinuousLinearMap.norm_inl_le_one ..)) ?_
      exact hn A hA hAs (coefficientBound_mono hAk (le_max_right _ _)) ν T hν hT hgap h W B hh
        (fun w' hw' => hB w' (hw'.trans (le_max_right _ _))) hW x s hs0 _ hw l
    obtain ⟨P, hP, hfree, hbound⟩ := hfp ν H T hν hH0 hT0 hgap f M hfs hder
    obtain ⟨V, hV, hjet⟩ := halfSolution_shift hν hW hs0 hP hfree
    have hfP : TorusSmooth fun y => W (y, s) - P y :=
      ⟨hfs.1.sub hP.1, fun x l => by
        change f (x + lattice l) - P (x + lattice l) = f x - P x
        rw [hfs.2 x l, hP.2 x l]⟩
    have h2 := (h1 A hA hAs (coefficientBound_mono hAk (le_max_left _ _)) ν hν _ V _ hfP hbound hV
      (y, s) hs0 j hj).2 i
    rw [hjet i j y s hs0, show s + s = t by rw [hs]; ring] at h2
    set X := ‖iteratedFDeriv ℝ j (phaseD ν i W) (y, t)‖ with hX
    change (1 + s) * X ≤ C1 * (Cf * (H * T * M)) at h2
    have h3 : X ≤ C1 * (Cf * (H * T * M)) / (1 + s) := by
      rw [le_div_iff₀ hs1, mul_comm]
      exact h2
    have ht1 : 0 < 1 + t := by linarith
    have h4 : (1 + s)⁻¹ ≤ 2 / (1 + t) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hs1 ht1, hs]
      linarith
    have h5 : C1 * (Cf * (H * T * M)) / (1 + s) =
        C1 * Cf * H * d * Cn * B * T ^ (n + 1) * ((1 + s)⁻¹) ^ (n + 2) := by
      rw [hM, div_pow, inv_pow]
      field_simp
      ring
    refine h3.trans (h5.le.trans ?_)
    have h6 := pow_le_pow_left₀ (inv_nonneg.2 hs1.le) h4 (n + 2)
    have h7 : 0 ≤ C1 * Cf * H * d * Cn * B * T ^ (n + 1) := by positivity
    refine (mul_le_mul_of_nonneg_left h6 h7).trans_eq ?_
    rw [hC, div_pow, div_pow]
    field_simp
    ring

/-- For `t ≥ T` the tail of the gradient decays on the depth `T`. -/
private theorem tail_le {T t : ℝ} (hT : 1 ≤ T) (ht : T ≤ t) (M : ℕ) (g : ℝ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hg : IntegrableOn g (Ioi t))
    (hb : ∀ s ∈ Ioi t, g s ≤ K * (layerWeight T (M + 1) s / (1 + s))) :
    (∫ s in Ioi t, g s) ≤ 2 * K * layerWeight T M t := by
  have hT0 : 0 < T := one_pos.trans_le hT
  have ht0 : 0 ≤ t := hT0.le.trans ht
  obtain ⟨hI, hIv⟩ := integral_inv_sq_tail hT0 ht0
  have hω : 0 ≤ layerWeight T M t := by
    have : 0 ≤ t / T := div_nonneg ht0 hT0.le
    exact inv_nonneg.2 (pow_nonneg (by linarith) _)
  have hpt (s : ℝ) (hs : s ∈ Ioi t) : g s ≤ 2 * K / T * layerWeight T M t * ((1 + s / T) ^ 2)⁻¹ := by
    have hsT : T ≤ s := ht.trans (le_of_lt hs)
    have hs0 : 0 ≤ s := hT0.le.trans hsT
    have h1 : 1 + t / T ≤ 1 + s / T := by
      have : t / T ≤ s / T := div_le_div_of_nonneg_right (le_of_lt hs) hT0.le
      linarith
    have h2 : 0 < 1 + t / T := by
      have : 0 ≤ t / T := div_nonneg ht0 hT0.le
      linarith
    set x := 1 + s / T with hx
    have hx0 : 0 < x := h2.trans_le h1
    have h3 : (1 + s)⁻¹ ≤ 2 / T * x⁻¹ := by
      have h4 : T * x = T + s := by
        rw [hx]
        field_simp
      rw [show 2 / T * x⁻¹ = 2 / (T * x) by field_simp, h4, inv_eq_one_div,
        div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    have h5 : (x ^ (M + 1))⁻¹ * (2 / T * x⁻¹) = 2 / T * ((x ^ M)⁻¹ * (x ^ 2)⁻¹) := by
      field_simp
      ring
    have h6 : (x ^ M)⁻¹ ≤ layerWeight T M t := inv_anti₀ (pow_pos h2 _) (pow_le_pow_left₀ h2.le h1 _)
    refine (hb s hs).trans ?_
    have h7 : layerWeight T (M + 1) s / (1 + s) ≤ 2 / T * (layerWeight T M t * (x ^ 2)⁻¹) := by
      change (x ^ (M + 1))⁻¹ * (1 + s)⁻¹ ≤ _
      refine (mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 (pow_nonneg hx0.le _))).trans (h5.le.trans ?_)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h6 (by positivity)) (by positivity)
    refine (mul_le_mul_of_nonneg_left h7 hK).trans_eq ?_
    ring
  refine (setIntegral_mono_on hg (hI.const_mul _) measurableSet_Ioi hpt).trans ?_
  rw [integral_const_mul, hIv]
  have h8 : T / (1 + t / T) ≤ T := by
    have : 0 ≤ t / T := div_nonneg ht0 hT0.le
    exact div_le_self hT0.le (by linarith)
  refine (mul_le_mul_of_nonneg_left h8 (mul_nonneg (div_nonneg (by linarith) hT0.le) hω)).trans_eq ?_
  field_simp

end BoundaryLayers.Decay

namespace BoundaryLayers

open Decay HalfSpace

/-- Boundary values without source. Expansion paper, Lemma 6.2. -/
public theorem Expansion.HalfDecay.proof : Expansion.HalfDecay.Stmt := by
  intro d m ell hd hell σ r M
  obtain ⟨kh, hkh⟩ := homogeneous_bounds d m r hd ell hell
  obtain ⟨kM, hkM⟩ := iterated_decay d m hd ell hell σ (M + 1) r
  refine ⟨max kh kM, fun M₀ H hM₀ hH => ?_⟩
  obtain ⟨Ch, hCh, hh'⟩ := hkh M₀ hM₀
  obtain ⟨CM, hCM, hM'⟩ := hkM M₀ H hM₀ hH
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  set CE := 2 ^ (M + 1) * (Ch + CM) with hCE
  have hCE0 : 0 < CE := by positivity
  set CT := 2 ^ M * (4 * (2 ^ r * d * CE) + 2 * (2 ^ r * Ch)) with hCT
  have hCT0 : 0 < CT := by positivity
  set CR := CT + 2 ^ r * d * CE with hCR
  have hCR0 : 0 < CR := by positivity
  set C := 4 ^ r * CR + CT + 2 ^ r * Ch + CE with hC
  have hC0 : 0 < C := by positivity
  refine ⟨C, hC0, ?_⟩
  intro A hA hAs hAk ν T hν hT hgap h W B hh hB hW
  have hT0 : 0 < T := one_pos.trans_le hT
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB [] (Nat.zero_le _) 0)
  have hBh : CellJetBound kh B h := fun w hw => hB w (hw.trans (le_max_left _ _))
  have hBM : CellJetBound kM B h := fun w hw => hB w (hw.trans (le_max_right _ _))
  have hWb := hh' A hA hAs (coefficientBound_mono hAk (le_max_left _ _)) ν hν h W B hh hBh hW
  have hωpos (N : ℕ) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ layerWeight T N t := by
    have : 0 ≤ t / T := div_nonneg ht hT0.le
    exact inv_nonneg.2 (pow_nonneg (by linarith) _)
  have hωmono (t : ℝ) (ht : 0 ≤ t) : layerWeight T (M + 1) t ≤ layerWeight T M t := by
    have : 0 ≤ t / T := div_nonneg ht hT0.le
    exact inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ (by linarith) (Nat.le_succ M))
  -- the decay of the gradient
  have hE (j : ℕ) (hj : j ≤ r) (i : Fin d) (y : Point d) (t : ℝ) (ht : 0 ≤ t) :
      ‖iteratedFDeriv ℝ j (phaseD ν i W) (y, t)‖ ≤ CE * B * (layerWeight T (M + 1) t / (1 + t)) := by
    have ht1 : 0 < 1 + t := by linarith
    have htT : 0 ≤ t / T := div_nonneg ht hT0.le
    have hx : 0 < 1 + t / T := by linarith
    set X := ‖iteratedFDeriv ℝ j (phaseD ν i W) (y, t)‖ with hX
    have h0 : X ≤ Ch * B / (1 + t) := by
      rw [le_div_iff₀ ht1, mul_comm]
      exact (hWb (y, t) ht j hj).2 i
    have h1 : X ≤ CM * B / (1 + t) * (T / (1 + t)) ^ (M + 1) :=
      hM' A hA hAs (coefficientBound_mono hAk (le_max_right _ _)) ν T hν hT hgap h W B hh hBM hW y t ht j
        hj i
    have key (K : ℝ) (hK : 0 ≤ K) (hKle : K ≤ Ch + CM) (q : ℝ) (hq : q ≤ 2 ^ (M + 1) * layerWeight T (M + 1) t)
        (hXq : X ≤ K * B / (1 + t) * q) (hq0 : 0 ≤ q) :
        X ≤ CE * B * (layerWeight T (M + 1) t / (1 + t)) := by
      refine hXq.trans ?_
      have h2 : K * B / (1 + t) ≤ (Ch + CM) * B / (1 + t) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKle hB0) ht1.le
      refine (mul_le_mul h2 hq hq0 (div_nonneg (mul_nonneg (by linarith) hB0) ht1.le)).trans_eq ?_
      rw [hCE]
      ring
    have hω : layerWeight T (M + 1) t = ((1 + t / T) ^ (M + 1))⁻¹ := rfl
    rcases le_total t T with htle | htle
    · refine key Ch hCh.le (by linarith) 1 ?_ (by rwa [mul_one]) zero_le_one
      rw [hω, ← div_eq_mul_inv, one_le_div (pow_pos hx _)]
      refine pow_le_pow_left₀ hx.le ?_ _
      have : t / T ≤ 1 := (div_le_one hT0).2 htle
      linarith
    · refine key CM hCM.le (by linarith) _ ?_ h1 (pow_nonneg (div_nonneg hT0.le ht1.le) _)
      rw [hω, ← inv_pow, ← mul_pow]
      refine pow_le_pow_left₀ (div_nonneg hT0.le ht1.le) ?_ _
      rw [← div_eq_mul_inv, div_le_div_iff₀ ht1 hx]
      have h2 : T * (1 + t / T) = T + t := by field_simp
      rw [h2]
      linarith
  -- integrable bounds of every order
  have hqual (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ i y s, 0 ≤ s →
      ‖iteratedFDeriv ℝ n (phaseD ν i W) (y, s)‖ ≤ K * ((1 + s / 1) ^ 2)⁻¹ := by
    obtain ⟨k, hk⟩ := iterated_decay d m hd ell hell σ 1 n
    obtain ⟨M', hM'0, hA'⟩ := exists_coefficientBound hAs k
    obtain ⟨C', hC', hb⟩ := hk M' H hM'0 hH
    obtain ⟨B', hB'0, hB'⟩ := (TorusSmoothData.proof d h hh).2 k
    refine ⟨C' * B' * T, by positivity, fun i y s hs => ?_⟩
    refine (hb A hA hAs hA' ν T hν hT hgap h W B' hh hB' hW y s hs n le_rfl i).trans_eq ?_
    have : 0 < 1 + s := by linarith
    rw [pow_one, div_one]
    field_simp
  choose Kq hKq0 hKq using hqual
  set g : ℕ → ℝ → ℝ := fun n s => if n ≤ r then CE * B * (layerWeight T (M + 1) s / (1 + s))
    else Kq n * ((1 + s / 1) ^ 2)⁻¹ with hg
  have hinv : IntegrableOn (fun s : ℝ => ((1 + s / 1) ^ 2)⁻¹) (Ioi 0) :=
    (integral_inv_sq_tail one_pos le_rfl).1
  have hmain : IntegrableOn (fun s => CE * B * (layerWeight T (M + 1) s / (1 + s))) (Ioi 0) := by
    refine (hinv.const_mul (CE * B * T)).mono' ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      unfold layerWeight
      fun_prop
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    have hsT : 0 ≤ s / T := div_nonneg hs.le hT0.le
    have h1 : 0 ≤ layerWeight T (M + 1) s / (1 + s) := div_nonneg (hωpos _ _ hs.le) (by linarith)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hCE0.le hB0) h1), div_one,
      mul_assoc (CE * B)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCE0.le hB0)
    have h2 : layerWeight T (M + 1) s ≤ (1 + s / T)⁻¹ := by
      refine inv_anti₀ (by linarith) ?_
      exact le_self_pow₀ (by linarith) (Nat.succ_ne_zero M)
    have h3 : (1 + s / T)⁻¹ ≤ T * (1 + s)⁻¹ := by
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
      have : T * (1 + s / T) = T + s := by field_simp
      linarith
    refine (div_le_div_of_nonneg_right (h2.trans h3) (by linarith : (0 : ℝ) ≤ 1 + s)).trans_eq ?_
    have : 0 < 1 + s := by linarith
    field_simp
  have hgi (n : ℕ) : IntegrableOn (g n) (Ioi 0) := by
    by_cases hn : n ≤ r
    · simp only [hg, ite_eq_left hn]
      exact hmain
    · simp only [hg, ite_eq_right hn]
      exact hinv.const_mul _
  have hgb (n : ℕ) (i : Fin d) (y : Point d) (s : ℝ) (hs : 0 ≤ s) :
      ‖iteratedFDeriv ℝ n (phaseD ν i W) (y, s)‖ ≤ g n s := by
    by_cases hn : n ≤ r
    · simp only [hg, ite_eq_left hn]
      exact hE n hn i y s hs
    · simp only [hg, ite_eq_right hn]
      exact hKq n i y s hs
  set e : ℝ → ℝ := fun t => CE * B * (1 + t)⁻¹ with he
  have het : Tendsto e atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => 1 + t) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
    simpa [he] using (tendsto_inv_atTop_zero.comp h1).const_mul (CE * B)
  have hbe (i : Fin d) (y : Point d) (s : ℝ) (hs : 0 ≤ s) : ‖phaseD ν i W (y, s)‖ ≤ e s := by
    have h1 := hE 0 (Nat.zero_le r) i y s hs
    rw [norm_iteratedFDeriv_zero] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCE0.le hB0))
    have hsT : 0 ≤ s / T := div_nonneg hs hT0.le
    have h2 : layerWeight T (M + 1) s ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right h2 (by linarith)
  obtain ⟨b, hbs, hfree, hlim, htail⟩ := exists_free_limit ν hν hW.smooth hW.periodic g hgi hgb e het hbe
  -- the lift and its phase derivatives
  have hU := smoothNear_comp_shear ν hW.smooth
  obtain ⟨O, hO, hsub, hUs⟩ := hU
  have hslice (n : ℕ) (hn : n ≤ r) (θ : Point d) (t : ℝ) (ht : 0 ≤ t) :
      ‖iteratedFDeriv ℝ n (fun x => (W ∘ shear ν) (x, t)) θ‖ ≤ 2 ^ r * Ch * B := by
    have hz : (θ, t) ∈ O := hsub (show (0 : ℝ) ≤ t from ht)
    rw [iteratedFDeriv_slice hO hUs n hz]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    refine le_trans (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      fun _ _ => ContinuousLinearMap.norm_inl_le_one ..)) ?_
    refine (norm_iteratedFDeriv_comp_shear_le ν hν.le W n (θ, t)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul (pow_le_pow_right₀ one_le_two hn) ((hWb (shear ν (θ, t)) ht n hn).1) (norm_nonneg _)
      (by positivity)
  -- the tail
  have hfar (n : ℕ) (hn : n ≤ r) (θ : Point d) (t : ℝ) (ht : T ≤ t) :
      ‖iteratedFDeriv ℝ n b θ - iteratedFDeriv ℝ n (fun x => (W ∘ shear ν) (x, t)) θ‖ ≤
        2 * (2 ^ r * d * CE * B) * layerWeight T M t := by
    have ht0 : 0 ≤ t := hT0.le.trans ht
    refine (htail n θ t ht0).trans ?_
    refine tail_le hT ht M _ _ (by positivity) (((hgi n).mono_set (Ioi_subset_Ioi ht0)).const_mul _)
      fun s hs => ?_
    have hs0 : 0 ≤ s := ht0.trans (le_of_lt hs)
    simp only [hg, ite_eq_left hn]
    have h1 : 0 ≤ layerWeight T (M + 1) s / (1 + s) := div_nonneg (hωpos _ _ hs0) (by linarith)
    have h2 : (2 : ℝ) ^ n * d ≤ 2 ^ r * d :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hn) hd0.le
    refine (mul_le_mul_of_nonneg_right h2 (mul_nonneg (mul_nonneg hCE0.le hB0) h1)).trans_eq ?_
    ring
  have htailb (n : ℕ) (hn : n ≤ r) (θ : Point d) (t : ℝ) (ht : 0 ≤ t) :
      ‖iteratedFDeriv ℝ n b θ - iteratedFDeriv ℝ n (fun x => (W ∘ shear ν) (x, t)) θ‖ ≤
        CT * B * layerWeight T M t := by
    have h2M : (1 : ℝ) ≤ 2 ^ M := one_le_pow₀ one_le_two
    rcases le_total T t with htT | htT
    · refine (hfar n hn θ t htT).trans (mul_le_mul_of_nonneg_right ?_ (hωpos _ _ ht))
      have h1 : 2 * (2 ^ r * d * CE) ≤ CT := by
        rw [hCT]
        refine le_trans ?_ (le_mul_of_one_le_left (by positivity) h2M)
        have h3 : (0 : ℝ) ≤ 2 ^ r * d * CE := by positivity
        have h4 : (0 : ℝ) ≤ 2 ^ r * Ch := by positivity
        linarith
      have h5 := mul_le_mul_of_nonneg_right h1 hB0
      linarith
    · have h1 := hfar n hn θ T le_rfl
      have hωT : layerWeight T M T ≤ 1 := by
        unfold layerWeight
        rw [div_self hT0.ne']
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      have h2 := hslice n hn θ T hT0.le
      have h3 := hslice n hn θ t ht
      have h4 : ‖iteratedFDeriv ℝ n b θ - iteratedFDeriv ℝ n (fun x => (W ∘ shear ν) (x, t)) θ‖ ≤
          (4 * (2 ^ r * d * CE) + 2 * (2 ^ r * Ch)) * B := by
        have h5 := norm_sub_le_norm_sub_add_norm_sub (iteratedFDeriv ℝ n b θ)
          (iteratedFDeriv ℝ n (fun x => (W ∘ shear ν) (x, T)) θ)
          (iteratedFDeriv ℝ n (fun x => (W ∘ shear ν) (x, t)) θ)
        have h6 := norm_sub_le (iteratedFDeriv ℝ n (fun x => (W ∘ shear ν) (x, T)) θ)
          (iteratedFDeriv ℝ n (fun x => (W ∘ shear ν) (x, t)) θ)
        have h7 : 2 * (2 ^ r * d * CE * B) * layerWeight T M T ≤ 2 * (2 ^ r * d * CE * B) :=
          mul_le_of_le_one_right (by positivity) hωT
        have h8 : (0 : ℝ) ≤ 2 ^ r * d * CE * B := by positivity
        linarith
      have hω : (2 ^ M)⁻¹ ≤ layerWeight T M t := by
        have htT' : 0 ≤ t / T := div_nonneg ht hT0.le
        have h5 : t / T ≤ 1 := (div_le_one hT0).2 htT
        exact inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_left₀ (by linarith) (by linarith) _)
      refine h4.trans ?_
      have h9 : 1 ≤ 2 ^ M * layerWeight T M t := by
        have := mul_le_mul_of_nonneg_left hω (show (0 : ℝ) ≤ 2 ^ M by positivity)
        rwa [mul_inv_cancel₀ (by positivity)] at this
      have h10 : (0 : ℝ) ≤ (4 * (2 ^ r * d * CE) + 2 * (2 ^ r * Ch)) * B := by positivity
      refine (le_mul_of_one_le_right h10 h9).trans_eq ?_
      rw [hCT]
      ring
  have hCTC : CT + 2 ^ r * Ch ≤ C := by
    have h1 : 0 ≤ 4 ^ r * CR := by positivity
    linarith
  have hCEC : CE ≤ C := by
    have h1 : 0 ≤ 4 ^ r * CR := by positivity
    have h2 : (0 : ℝ) ≤ 2 ^ r * Ch := by positivity
    linarith
  have hCRC : 4 ^ r * CR ≤ C := by
    have h2 : (0 : ℝ) ≤ 2 ^ r * Ch := by positivity
    linarith
  refine ⟨b, hbs, hfree, ?_, hlim, ?_, fun i => ?_⟩
  · refine JetBound.cellJetBound hbs.1 (JetBound.id_iff.2 fun n hn θ _ => ?_)
    have h1 := htailb n hn θ 0 le_rfl
    have hω0 : layerWeight T M 0 = 1 := by simp [layerWeight]
    rw [hω0, mul_one] at h1
    have h2 := hslice n hn θ 0 le_rfl
    have h3 := norm_le_norm_sub_add (iteratedFDeriv ℝ n b θ)
      (iteratedFDeriv ℝ n (fun x => (W ∘ shear ν) (x, (0 : ℝ))) θ)
    have h4 := mul_le_mul_of_nonneg_right hCTC hB0
    linarith
  · refine JetBound.id_iff.2 fun j hj z hz => ?_
    have hz2 : 0 ≤ z.2 := hz
    have hω := hωpos M z.2 hz2
    set Q := CR * B * layerWeight T M z.2 with hQ
    have hQ0 : 0 ≤ Q := mul_nonneg (mul_nonneg hCR0.le hB0) hω
    have h1 := remainder_bound ν hν hW.smooth hbs.1 j z hz Q hQ0
      ((htailb j hj _ _ hz2).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by
        have : (0 : ℝ) ≤ 2 ^ r * d * CE := by positivity
        linarith) hB0) hω)) (fun n hn i => ?_)
    · refine h1.trans ?_
      have h4 : (4 : ℝ) ^ j ≤ 4 ^ r := pow_le_pow_right₀ (by norm_num) hj
      refine (mul_le_mul_of_nonneg_right h4 hQ0).trans ?_
      rw [hQ, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCRC hB0) hω
    · have h2 := hE n (by omega) i z.1 z.2 hz2
      have h3 : layerWeight T (M + 1) z.2 / (1 + z.2) ≤ layerWeight T M z.2 :=
        (div_le_self (hωpos _ _ hz2) (by linarith)).trans (hωmono _ hz2)
      have h4 : ‖iteratedFDeriv ℝ n (phaseD ν i W) z‖ ≤ CE * B * layerWeight T M z.2 :=
        h2.trans (mul_le_mul_of_nonneg_left h3 (mul_nonneg hCE0.le hB0))
      have h5 : (2 : ℝ) ^ n * d ≤ 2 ^ r * d :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) hd0.le
      refine (mul_le_mul h5 h4 (norm_nonneg _) (by positivity)).trans ?_
      have h6 : 2 ^ r * d * CE ≤ CR := by linarith
      have h7 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h6 hB0) hω
      rw [hQ]
      refine le_trans (le_of_eq ?_) h7
      ring
  · refine JetBound.id_iff.2 fun j hj z hz => ?_
    have hz2 : 0 ≤ z.2 := hz
    refine (hE j hj i z.1 z.2 hz2).trans ?_
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    exact mul_le_mul (mul_le_mul_of_nonneg_right hCEC hB0) (hωmono _ hz2) (hωpos _ _ hz2)
      (mul_nonneg hC0.le hB0)

end BoundaryLayers
