/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lift.Decay
import BoundaryLayers.Proofs.Cell.Fourier.Main
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Lift.Reconstruction.Reconstruction
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Half-cylinder decay after local interpolation, SZ17 L1329–1403 and
AKMP L807–838. The adjoint normal pairing uses SZ17 L642–672 and AKMP L1598–1607. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers

private abbrev Arg (d : ℕ) := Point d × ℝ

variable {d m : ℕ}

private theorem jet_mono (n : Point d) (v : LiftFunction d m) {j r : ℕ} (h : j ≤ r) :
    liftGradJet n v j ≤ liftGradJet n v r := by
  classical
  unfold liftGradJet
  refine Finset.sum_le_sum fun i _ => ?_
  let e : Fin (j + 1) ↪ Fin (r + 1) :=
    ⟨fun k => ⟨k.val, by omega⟩, fun a b hab => Fin.ext (congrArg (fun x : Fin (r + 1) => x.val) hab)⟩
  let f (k : Fin (r + 1)) := normLp 2 (cylinderMeasure d)
    (iteratedFDeriv ℝ k.val (liftDeriv n i v))
  change (∑ k, f (e k)) ≤ ∑ k, f k
  rw [← Finset.sum_map Finset.univ e f]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => ENNReal.toReal_nonneg)

private theorem slab_norm_le (v : LiftFunction d m) (n : Point d) (t : ℝ)
    {K : ℝ} (h : LpBound 2 ((cylinderMeasure d).restrict {z | t < z.2})
      (liftStack (fun i => liftDeriv n i v)) K) :
    normLp 2 ((cylinderMeasure d).restrict {z | t < z.2 ∧ z.2 < t + 1})
      (liftStack (fun i => liftDeriv n i v)) ≤ K := by
  have hm : (cylinderMeasure d).restrict {z | t < z.2 ∧ z.2 < t + 1} ≤
      (cylinderMeasure d).restrict {z | t < z.2} :=
    Measure.restrict_mono (fun _ hz => hz.1) le_rfl
  exact (ENNReal.toReal_mono h.1.eLpNorm_ne_top (eLpNorm_mono_measure _ hm)).trans h.2

private theorem combine_decay {x a b u w ε p : ℝ} (hx : 0 ≤ x)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 1 ≤ u) (hw : 1 ≤ w)
    (he : 0 < ε) (he' : ε < 1) (h₁ : x ≤ a * u ^ (ε - 1))
    (h₂ : x ≤ b * w ^ (-p)) :
    x ≤ a ^ (1 - ε) * b ^ ε * u ^ (-(1 - ε) ^ 2) * w ^ (-(p * ε)) := by
  have hae := mul_nonneg ha (Real.rpow_nonneg (by linarith) _ :
    0 ≤ u ^ (ε - 1))
  calc
    x = x ^ (1 - ε) * x ^ ε := by
      rw [← Real.rpow_add' hx (by linarith : 1 - ε + ε ≠ 0)]
      simp
    _ ≤ (a * u ^ (ε - 1)) ^ (1 - ε) * (b * w ^ (-p)) ^ ε :=
      mul_le_mul (Real.rpow_le_rpow hx h₁ (by linarith))
        (Real.rpow_le_rpow hx h₂ he.le) (Real.rpow_nonneg hx _)
        (Real.rpow_nonneg hae _)
    _ = _ := by
      rw [Real.mul_rpow ha (Real.rpow_nonneg (by linarith) _),
        Real.mul_rpow hb (Real.rpow_nonneg (by linarith) _),
        ← Real.rpow_mul (by linarith : 0 ≤ u), ← Real.rpow_mul (by linarith : 0 ≤ w)]
      rw [show (ε - 1) * (1 - ε) = -(1 - ε) ^ 2 by ring,
        show -p * ε = -(p * ε) by ring]
      ring

private theorem grad_decay (henergy : LiftTailEnergy.Stmt) (hslab : LiftSlabInterpolation.Stmt)
    (d r P : ℕ) (η : ℝ) (hd : 2 ≤ d) (hη : 0 < η) (hη' : η < 1) :
    ∃ R : ℕ, ∀ (m : ℕ) (ℓ M B L : ℝ), 0 < ℓ → 0 ≤ M →
    ∃ K > 0, ∀ A : Coeff d m, Elliptic ℓ A → SmoothCoefficients A →
      CoefficientBound 0 M A →
    ∀ (n : Point d) (κ : ℝ), ‖n‖ = 1 → 0 < κ → κ ≤ 1 →
      (∀ z : Fin d → ℤ, z ≠ 0 →
        κ * ‖lattice z‖ ^ (-2 : ℝ) ≤ ‖project n (lattice z)‖) →
    ∀ v : LiftFunction d m, LiftClass n v → LiftEquation A n v →
      liftGradJet n v R ≤ B →
      (∀ i θ t, 0 ≤ t → ‖liftDeriv n i v (θ, t)‖ ≤ L / (1 + t)) →
    ∀ j ≤ r, ∀ i θ t, 0 ≤ t →
      ‖iteratedFDeriv ℝ j (liftDeriv n i v) (θ, t)‖ ≤
        K * (1 + t) ^ (η - 1) * (1 + κ * t) ^ (-(P : ℝ) - 2) := by
  classical
  let ε := η / 2
  have he : 0 < ε := by dsimp [ε]; linarith
  have he' : ε < 1 := by dsimp [ε]; linarith
  have he₁ : 0 < (1 - ε) * ε := mul_pos (by linarith) he
  obtain ⟨S, hS⟩ := exists_nat_ge (((P : ℝ) + 2) / ((1 - ε) * ε))
  have hS' : (P : ℝ) + 2 ≤ (S : ℝ) * ((1 - ε) * ε) :=
    (div_le_iff₀ he₁).mp hS
  choose k hk using fun j : Fin (r + 1) => hslab d j.val ε he he'
  let R₀ := 8 * (S + 1) + d + 6
  refine ⟨max R₀ (Finset.univ.sup k), ?_⟩
  intro m ℓ M B L hℓ hM
  let B₀ := max 1 B
  let L₀ := max 1 L
  have hB₀ : 0 < B₀ := zero_lt_one.trans_le (le_max_left _ _)
  have hL₀ : 0 < L₀ := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨D, hD, ht⟩ := henergy d S hd m ℓ M B₀ hℓ hM
  choose C hC hest using fun j => hk j m
  let C₀ := 1 + ∑ j, C j
  have hC₀ : 0 < C₀ := by
    exact zero_lt_one.trans_le (le_add_of_nonneg_right
      (Finset.sum_nonneg fun j _ => (hC j).le))
  let a := C₀ * L₀ ^ (1 - ε) * B₀ ^ ε
  let b := C₀ * D ^ (1 - ε) * B₀ ^ ε
  have ha : 0 < a := mul_pos (mul_pos hC₀ (Real.rpow_pos_of_pos hL₀ _))
    (Real.rpow_pos_of_pos hB₀ _)
  have hb : 0 < b := mul_pos (mul_pos hC₀ (Real.rpow_pos_of_pos hD _))
    (Real.rpow_pos_of_pos hB₀ _)
  let K := a ^ (1 - ε) * b ^ ε
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hb _)
  refine ⟨K, hK, ?_⟩
  intro A hA hAs hAM n κ hn hκ hκ' hgood v hv heq hjet hgrad j hj i θ t ht₀
  let j₀ : Fin (r + 1) := ⟨j, by omega⟩
  have hCj : C j₀ ≤ C₀ := (Finset.single_le_sum (f := C) (fun l _ => (hC l).le)
    (Finset.mem_univ j₀)).trans (by dsimp [C₀]; linarith)
  have hk' : k j₀ ≤ max R₀ (Finset.univ.sup k) :=
    (Finset.le_sup (f := k) (Finset.mem_univ j₀)).trans (le_max_right _ _)
  have hbnd l (hl : l ≤ max R₀ (Finset.univ.sup k)) : liftGradJet n v l ≤ B₀ :=
    (jet_mono n v hl).trans (hjet.trans (le_max_right _ _))
  have H := hest j₀ n v hv t B₀ ht₀ hB₀.le (hbnd _ hk')
  have ht₁ : 0 < 1 + t := by linarith
  have hw : 1 ≤ 1 + κ * t := le_add_of_nonneg_right (mul_nonneg hκ.le ht₀)
  let x := ‖iteratedFDeriv ℝ j (liftDeriv n i v) (θ, t)‖
  have hslow : x ≤ a * (1 + t) ^ (ε - 1) := by
    have hx := H.2 (L₀ / (1 + t)) (div_nonneg hL₀.le ht₁.le)
      (fun i θ s hs _ => (hgrad i θ s (ht₀.trans hs)).trans
        (div_le_div_of_nonneg_right (le_max_right _ _) (by linarith [ht₀.trans hs]) |>.trans
          (div_le_div_of_nonneg_left hL₀.le ht₁ (by linarith)))) i θ
    refine hx.trans ?_
    rw [Real.div_rpow hL₀.le ht₁.le, div_eq_mul_inv, ← Real.rpow_neg ht₁.le,
      show -(1 - ε) = ε - 1 by ring,
      show C j₀ * (L₀ ^ (1 - ε) * (1 + t) ^ (ε - 1)) * B₀ ^ ε =
        (C j₀ * L₀ ^ (1 - ε) * B₀ ^ ε) * (1 + t) ^ (ε - 1) by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCj
        (Real.rpow_nonneg hL₀.le _)) (Real.rpow_nonneg hB₀.le _))
      (Real.rpow_nonneg ht₁.le _)
  have htail := ht A hA hAs hAM n κ hn hκ hκ' hgood v hv heq (hbnd _ (le_max_left _ _)) t ht₀
  have hfast : x ≤ b * (1 + κ * t) ^ (-((S : ℝ) * (1 - ε))) := by
    refine (H.1 i θ).trans ?_
    have hnorm := Real.rpow_le_rpow (show 0 ≤ normLp 2
      ((cylinderMeasure d).restrict {z | t < z.2 ∧ z.2 < t + 1})
      (liftStack (fun i => liftDeriv n i v)) from ENNReal.toReal_nonneg)
      (slab_norm_le v n t htail) (show 0 ≤ 1 - ε by linarith)
    have h := mul_le_mul
      (mul_le_mul hCj hnorm (Real.rpow_nonneg ENNReal.toReal_nonneg _) hC₀.le)
      (le_refl (B₀ ^ ε)) (Real.rpow_nonneg hB₀.le _) (by positivity)
    refine h.trans_eq ?_
    rw [Real.mul_rpow hD.le (Real.rpow_nonneg (by linarith) _),
      ← Real.rpow_mul (by linarith : 0 ≤ 1 + κ * t),
      show -(S : ℝ) * (1 - ε) = -((S : ℝ) * (1 - ε)) by ring]
    dsimp [b]
    ring
  have hat := combine_decay (norm_nonneg _) ha.le hb.le (by linarith : 1 ≤ 1 + t)
    hw he he' hslow hfast
  refine hat.trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_) hK.le)
    (Real.rpow_le_rpow_of_exponent_le hw ?_) (Real.rpow_nonneg (by linarith) _)
    (mul_nonneg hK.le (Real.rpow_nonneg ht₁.le _)))
  · dsimp [ε]
    nlinarith [sq_nonneg η]
  · linarith [show (S : ℝ) * (1 - ε) * ε = (S : ℝ) * ((1 - ε) * ε) by ring]

private theorem smooth_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Arg d → E} (hf : SmoothNear (cylinder d) f) {z : Arg d} (hz : 0 ≤ z.2) :
    ContDiffAt ℝ ∞ f z := by
  obtain ⟨U, hU, hsub, h⟩ := hf
  exact h.contDiffAt (hU.mem_nhds (hsub hz))

private theorem depth_direction (n : Point d) (hn : ‖n‖ = 1) :
    (∑ i, n i • ((project n (basis i), -n i) : Arg d)) = (0, -1) := by
  simp_rw [← liftDirection_basis, sum_liftDirection, liftDirection, project,
    norm_unit_inner n hn, one_smul, sub_self]

private theorem commute_direction {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E} {z : X}
    {U : Set X} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hz : z ∈ U)
    (j : ℕ) (a : X) (v : Fin j → X) :
    (fderiv ℝ (iteratedFDeriv ℝ j f) z a) v =
      iteratedFDeriv ℝ j (fun w => fderiv ℝ f w a) z v := by
  have hAt {w : X} (hw : w ∈ U) : ContDiffAt ℝ ∞ f w := hf.contDiffAt (hU.mem_nhds hw)
  have hDj {w : X} (hw : w ∈ U) (k : ℕ) :
      DifferentiableAt ℝ (iteratedFDeriv ℝ k f) w :=
    (hAt hw).differentiableAt_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top k)
  induction j generalizing z with
  | zero =>
    rw [← fderiv_continuousMultilinear_apply_const_apply (hDj hz 0)]
    simp only [iteratedFDeriv_zero_apply]
  | succ j ih =>
    let g := fun w => iteratedFDeriv ℝ j f w (Fin.tail v)
    have hg : ContDiffAt ℝ 2 g z :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => X) E (Fin.tail v)).contDiff.contDiffAt.comp z
        ((hAt hz).iteratedFDeriv_right (i := j) (by simp))
    have hgs := hg.isSymmSndFDerivAt (by simp)
    have hloc : ∀ᶠ w in 𝓝 z, w ∈ U := hU.mem_nhds hz
    have h₁ : (fun w => iteratedFDeriv ℝ (j + 1) f w v) =ᶠ[𝓝 z]
        (fun w => fderiv ℝ g w (v 0)) := by
      filter_upwards [hloc] with w hw
      simp only [g, fderiv_continuousMultilinear_apply_const_apply (hDj hw j)]
      exact iteratedFDeriv_succ_apply_left v
    have h₂ : (fun w => iteratedFDeriv ℝ j (fun y => fderiv ℝ f y a) w (Fin.tail v)) =ᶠ[𝓝 z]
        (fun w => fderiv ℝ g w a) := by
      filter_upwards [hloc] with w hw
      simp only [g, fderiv_continuousMultilinear_apply_const_apply (hDj hw j)]
      exact (ih hw _).symm
    have hswap : fderiv ℝ (fun w => fderiv ℝ g w (v 0)) z a =
        fderiv ℝ (fun w => fderiv ℝ g w a) z (v 0) := by
      have hd : DifferentiableAt ℝ (fderiv ℝ g) z :=
        (hg.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt (by simp)
      have he (b c : X) : fderiv ℝ (fun w => fderiv ℝ g w b) z c =
          fderiv ℝ (fderiv ℝ g) z c b := by
        convert congrArg (fun D : X →L[ℝ] E => D c)
          (hd.hasFDerivAt.clm_apply (hasFDerivAt_const b z)).fderiv using 1
        simp
      rw [he, he]
      exact hgs a (v 0)
    have hfa : ContDiffAt ℝ ∞ (fun w => fderiv ℝ f w a) z :=
      ((hAt hz).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    have hDfa := hfa.differentiableAt_iteratedFDeriv (m := j)
      (by exact_mod_cast ENat.natCast_lt_top j)
    rw [← fderiv_continuousMultilinear_apply_const_apply (hDj hz (j + 1)),
      h₁.fderiv_eq, hswap, ← h₂.fderiv_eq, fderiv_continuousMultilinear_apply_const_apply hDfa]
    exact (iteratedFDeriv_succ_apply_left v).symm

private theorem depth_jet {n : Point d} {u : LiftFunction d m} (hn : ‖n‖ = 1)
    (hu : SmoothNear (cylinder d) u) (j : ℕ) (θ : Point d) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => iteratedFDeriv ℝ j u (θ, s))
      (-∑ i, n i • iteratedFDeriv ℝ j (liftDeriv n i u) (θ, t)) t := by
  let f := iteratedFDeriv ℝ j u
  have hf := (smooth_at hu (z := (θ, t)) ht).differentiableAt_iteratedFDeriv
    (m := j) (by exact_mod_cast ENat.natCast_lt_top j)
  have hd := hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t θ).prodMk (hasDerivAt_id t))
  change HasDerivAt (fun s => f (θ, s)) (fderiv ℝ f (θ, t) (0, 1)) t at hd
  convert hd using 1
  have hsum : (∑ i, n i • ((project n (basis i), -n i) : Arg d)) = -(0, 1) := by
    simpa using depth_direction n hn
  have he := congrArg (fderiv ℝ f (θ, t)) hsum
  rw [map_sum, map_neg] at he
  simp only [map_smul] at he
  rw [← neg_neg (fderiv ℝ f (θ, t) (0, 1)), ← he]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply ContinuousMultilinearMap.ext
  intro a
  obtain ⟨U, hU, hsub, hdiff⟩ := hu
  exact (commute_direction hU hdiff (hsub (show (θ, t) ∈ cylinder d from ht)) j (project n (basis i), -n i) a).symm

private def depthPrimitive (κ η t : ℝ) : ℝ :=
  ((1 + t) / (1 + κ * (1 + t))) ^ η

private theorem depthPrimitive_deriv {κ η t : ℝ} (hκ : 0 < κ) (ht : 0 ≤ t) :
    HasDerivAt (depthPrimitive κ η)
      (η * (1 + t) ^ (η - 1) * (1 + κ * (1 + t)) ^ (-η - 1)) t := by
  have hx : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
  have hy : HasDerivAt (fun s : ℝ => 1 + κ * (1 + s)) κ t := by
    simpa using (hx.const_mul κ).const_add 1
  have hx₀ : 0 < 1 + t := by linarith
  have hy₀ : 0 < 1 + κ * (1 + t) := by positivity
  have hxy := hx.div hy hy₀.ne'
  have h := hxy.rpow_const (p := η) (Or.inl (div_ne_zero hx₀.ne' hy₀.ne'))
  change HasDerivAt (depthPrimitive κ η) _ t at h
  convert h using 1
  dsimp
  rw [Real.div_rpow hx₀.le hy₀.le]
  have he : 1 * (1 + κ * (1 + t)) - (1 + t) * κ = 1 := by ring
  rw [he, div_eq_mul_inv _ ((1 + κ * (1 + t)) ^ (2 : ℕ)), ← Real.rpow_natCast,
    ← Real.rpow_neg hy₀.le]
  have hpow : (1 + κ * (1 + t)) ^ (-η - 1) =
      (1 + κ * (1 + t)) ^ (-(η - 1)) * (1 + κ * (1 + t)) ^ (-((2 : ℕ) : ℝ)) := by
    rw [← Real.rpow_add hy₀]
    norm_num; ring_nf
  rw [hpow, div_eq_mul_inv, ← Real.rpow_neg hy₀.le]
  ring

private theorem depth_increment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} {κ η q D : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1)
    (hη : 0 < η) (hη' : η < 1) (hq : 0 ≤ q) (hD : 0 ≤ D)
    (hd : ∀ t ≥ 0, HasDerivAt f (f' t) t)
    (hb : ∀ t ≥ 0, ‖f' t‖ ≤ D * (1 + t) ^ (η - 1) * (1 + κ * t) ^ (-q - 2))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖f t - f s‖ ≤ (4 * D / η) * κ ^ (-η) * (1 + κ * s) ^ (-q) := by
  let a := (4 * D / η) * (1 + κ * s) ^ (-q)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  let F := fun x => a * (depthPrimitive κ η x - depthPrimitive κ η s)
  let F' := fun x => a * (η * (1 + x) ^ (η - 1) * (1 + κ * (1 + x)) ^ (-η - 1))
  have hF (x : ℝ) (hx : 0 ≤ x) : HasDerivAt F (F' x) x :=
    ((depthPrimitive_deriv hκ hx).sub_const _).const_mul _
  have hdom (x : ℝ) (hx : s ≤ x) : ‖f' x‖ ≤ F' x := by
    have hx₀ := hs.trans hx
    have hu : 0 < 1 + κ * x := by positivity
    have hv : 1 ≤ 1 + κ * (1 + x) := by
      exact le_add_of_nonneg_right (by positivity)
    have h₁ : (1 + κ * x) ^ (-q) ≤ (1 + κ * s) ^ (-q) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (neg_nonpos.mpr hq)
    have h₂ : (1 + κ * x) ^ (-(2 : ℝ)) ≤ 4 * (1 + κ * (1 + x)) ^ (-η - 1) := by
      calc
        _ ≤ 4 * (1 + κ * (1 + x)) ^ (-(2 : ℝ)) := by
          rw [Real.rpow_neg hu.le, Real.rpow_neg (by linarith : 0 ≤ 1 + κ * (1 + x)),
            Real.rpow_two, Real.rpow_two, ← div_eq_mul_inv, inv_eq_one_div]
          apply (div_le_div_iff₀ (sq_pos_of_pos hu) (sq_pos_of_pos (by linarith))).2
          have hh : 1 + κ * (1 + x) ≤ 2 * (1 + κ * x) := by
            nlinarith [mul_nonneg hκ.le hx₀]
          nlinarith [sq_nonneg (2 * (1 + κ * x) - (1 + κ * (1 + x))),
            mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 1 + κ * (1 + x) by positivity)]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hv (by linarith)) (by norm_num)
    refine (hb x hx₀).trans ?_
    rw [show -q - 2 = -q + -(2 : ℝ) by ring, Real.rpow_add hu]
    calc
      _ ≤ D * (1 + x) ^ (η - 1) *
          ((1 + κ * s) ^ (-q) * (4 * (1 + κ * (1 + x)) ^ (-η - 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (Real.rpow_nonneg hu.le _) (by positivity))
          (by positivity)
      _ = _ := by dsimp [F', a]; field_simp
  have hinc : ‖f t - f s‖ ≤ F t := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (f := fun x => f x - f s) (fun x hx => ((hd x (hs.trans hx.1)).sub_const _).continuousAt.continuousWithinAt)
      (fun x hx => ((hd x (hs.trans hx.1)).sub_const _).hasDerivWithinAt) (by simp [F])
      (fun x hx => (hF x (hs.trans hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => (hF x (hs.trans hx.1)).hasDerivWithinAt)
      (fun x hx => hdom x hx.1) (right_mem_Icc.mpr hst)
  have hprim : depthPrimitive κ η t ≤ κ ^ (-η) := by
    unfold depthPrimitive
    rw [Real.rpow_neg hκ.le, ← Real.inv_rpow hκ.le]
    have ht₀ := hs.trans hst
    have hx : 0 < 1 + t := by linarith
    have hy : 0 < 1 + κ * (1 + t) := by positivity
    exact Real.rpow_le_rpow (div_nonneg hx.le hy.le) ((div_le_iff₀ hy).2 (by
      rw [inv_mul_eq_div, le_div_iff₀ hκ]
      linarith)) hη.le
  calc
    _ ≤ a * κ ^ (-η) := hinc.trans <| mul_le_mul_of_nonneg_left
      ((sub_le_self _ (by unfold depthPrimitive; positivity)).trans hprim) ha
    _ = _ := by dsimp [a]; ring

private theorem decayWeight_tendsto {κ q : ℝ} (hκ : 0 < κ) (hq : 0 < q) :
    Tendsto (fun t : ℝ => (1 + κ * t) ^ (-q)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hq).comp (tendsto_atTop.2 fun b =>
    (eventually_ge_atTop ((b - 1) / κ)).mono fun t ht =>
      by linarith [(div_le_iff₀ hκ).1 ht])

private theorem depth_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f f' : Point d → ℝ → E} {κ η q D : ℝ}
    (hκ : 0 < κ) (hκ' : κ ≤ 1) (hη : 0 < η) (hη' : η < 1)
    (hq : 0 < q) (hD : 0 ≤ D)
    (hd : ∀ θ t, 0 ≤ t → HasDerivAt (f θ) (f' θ t) t)
    (hb : ∀ θ t, 0 ≤ t → ‖f' θ t‖ ≤ D * (1 + t) ^ (η - 1) * (1 + κ * t) ^ (-q - 2)) :
    ∃ c : Point d → E,
      (∀ θ, Tendsto (f θ) atTop (𝓝 (c θ))) ∧
      (∀ θ t, 0 ≤ t →
        ‖f θ t - c θ‖ ≤ (4 * D / η) * κ ^ (-η) * (1 + κ * t) ^ (-q)) := by
  let Q (t : ℝ) := (4 * D / η) * κ ^ (-η) * (1 + κ * t) ^ (-q)
  have hQ : Tendsto Q atTop (𝓝 0) := by
    simpa [Q] using (decayWeight_tendsto hκ hq).const_mul ((4 * D / η) * κ ^ (-η))
  have hinc (θ : Point d) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
      ‖f θ t - f θ s‖ ≤ Q s :=
    depth_increment hκ hκ' hη hη' hq.le hD (hd θ) (hb θ) hs hst
  have hex (θ : Point d) : ∃ c, Tendsto (f θ) atTop (𝓝 c) := by
    apply cauchy_map_iff_exists_tendsto.1
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hQ.eventually (gt_mem_nhds hε))
    refine ⟨f θ '' Ici (max 0 T), mem_map.2 ((eventually_ge_atTop _).mono
      fun t ht => mem_image_of_mem _ ht), ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    rw [dist_eq_norm]
    rcases le_total t s with h | h
    · exact (hinc θ ((le_max_left _ _).trans ht) h).trans_lt (hT _ ((le_max_right _ _).trans ht))
    · rw [norm_sub_rev]
      exact (hinc θ ((le_max_left _ _).trans hs) h).trans_lt (hT _ ((le_max_right _ _).trans hs))
  choose c hc using hex
  refine ⟨c, hc, fun θ t ht => ?_⟩
  apply le_of_tendsto ((tendsto_const_nhds.sub (hc θ)).norm)
  filter_upwards [eventually_ge_atTop t] with s hs
  rw [norm_sub_rev]
  exact hinc θ ht hs

private abbrev Jet (d m j : ℕ) := Arg d [×j]→L[ℝ] Value m

private theorem jet_depth_limit {u : LiftFunction d m} {n : Point d} (hn : ‖n‖ = 1)
    (hu : SmoothNear (cylinder d) u) {κ η q K : ℝ}
    (hκ : 0 < κ) (hκ' : κ ≤ 1) (hη : 0 < η) (hη' : η < 1)
    (hq : 0 < q) (hK : 0 ≤ K) (j : ℕ)
    (hb : ∀ i θ t, 0 ≤ t → ‖iteratedFDeriv ℝ j (liftDeriv n i u) (θ, t)‖ ≤
      K * (1 + t) ^ (η - 1) * (1 + κ * t) ^ (-q - 2)) :
    ∃ c : Point d → Jet d m j,
      (∀ θ, Tendsto (fun t => iteratedFDeriv ℝ j u (θ, t)) atTop (𝓝 (c θ))) ∧
      ∀ θ t, 0 ≤ t → ‖iteratedFDeriv ℝ j u (θ, t) - c θ‖ ≤
        (4 * ((d : ℝ) * K) / η) * κ ^ (-η) * (1 + κ * t) ^ (-q) := by
  refine depth_limit hκ hκ' hη hη' hq (mul_nonneg (Nat.cast_nonneg _) hK)
    (fun θ _ ht => depth_jet hn hu j θ ht) fun θ t ht => ?_
  rw [norm_neg]
  refine (norm_sum_le _ _).trans ?_
  have hb₀ : 0 ≤ K * (1 + t) ^ (η - 1) * (1 + κ * t) ^ (-q - 2) :=
    mul_nonneg (mul_nonneg hK (Real.rpow_nonneg (by linarith) _))
      (Real.rpow_nonneg (by positivity) _)
  calc
    _ ≤ ∑ i : Fin d, K * (1 + t) ^ (η - 1) * (1 + κ * t) ^ (-q - 2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs]
      have hi : |n i| ≤ 1 := hn ▸ PiLp.norm_apply_le n i
      exact (mul_le_mul_of_nonneg_left (hb i θ t ht) (abs_nonneg _)).trans
        (by simpa using mul_le_mul_of_nonneg_right hi hb₀)
    _ = _ := by simp; ring

private theorem limit_jet_smooth {u : LiftFunction d m} (hu : SmoothNear (cylinder d) u)
    {c : (j : ℕ) → Point d → Jet d m j} {a : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hc : ∀ j θ t, 0 ≤ t →
      ‖iteratedFDeriv ℝ j u (θ, t) - c j θ‖ ≤ a j * (1 + κ * t) ^ (-(1 : ℝ))) :
    let w : LiftFunction d m := fun z => c 0 z.1 (fun i => Fin.elim0 i)
    ContDiffOn ℝ ∞ w {z | 0 < z.2} ∧
      ∀ j θ t, 0 < t → iteratedFDeriv ℝ j w (θ, t) = c j θ := by
  let O : Set (Arg d) := {z | 0 < z.2}
  have hO : IsOpen O := isOpen_lt continuous_const continuous_snd
  let g (k j : ℕ) (z : Arg d) := iteratedFDeriv ℝ j u (z.1, z.2 + k)
  let w : LiftFunction d m := fun z => c 0 z.1 (fun i => Fin.elim0 i)
  have huc (j : ℕ) : TendstoUniformlyOn (fun k => g k j) (fun z => c j z.1) atTop O := by
    have hh : Tendsto (fun k : ℕ => |a j| * (1 + κ * (k : ℝ)) ^ (-(1 : ℝ))) atTop (𝓝 0) := by
      simpa using ((decayWeight_tendsto hκ zero_lt_one).comp tendsto_natCast_atTop_atTop).const_mul |a j|
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hh.eventually (gt_mem_nhds hε)] with k hk z hz
    have hz₀ : 0 < z.2 := hz
    have hbase : 0 ≤ 1 + κ * (k : ℝ) := by positivity
    rw [dist_comm, dist_eq_norm]
    refine (hc j z.1 (z.2 + k) (by positivity)).trans_lt ?_
    refine lt_of_le_of_lt (mul_le_mul (le_abs_self _) ?_ (Real.rpow_nonneg (by positivity) _)
      (abs_nonneg _)) hk
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr; linarith) (by norm_num)
  have hcg (j : ℕ) (z : Arg d) (hz : z ∈ O) (k : ℕ) :
      HasFDerivAt (g k j) ((g k (j + 1) z).curryLeft) z := by
    have hz₀ : 0 < z.2 := hz
    have h := (smooth_at hu (z := (z.1, z.2 + (k : ℝ))) (by positivity)).differentiableAt_iteratedFDeriv
      (m := j) (by exact_mod_cast ENat.natCast_lt_top j)
    let e : Arg d := (0, (k : ℝ))
    have he : DifferentiableAt ℝ (iteratedFDeriv ℝ j u) (z + e) := by
      simpa [e, Prod.add_def] using h
    have hd := he.hasFDerivAt.comp z ((hasFDerivAt_id z).add_const e)
    rw [fderiv_iteratedFDeriv] at hd
    change HasFDerivAt _ (iteratedFDeriv ℝ (j + 1) u (z + e)).curryLeft z at hd
    simpa [Function.comp_def, e, Prod.add_def, g] using hd
  have hdiff (j : ℕ) (z : Arg d) (hz : z ∈ O) :
      HasFDerivAt (fun y : Arg d => c j y.1) (c (j + 1) z.1).curryLeft z := by
    refine hasFDerivAt_of_tendstoUniformlyOn (g' := fun z : Arg d => (c (j + 1) z.1).curryLeft)
      hO ?_ (fun k z hz => hcg j z hz k) (fun y hy => (huc j).tendsto_at hy) hz
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (huc (j + 1)) ε hε] with k hk y hy
    let E : Jet d m (j + 1) ≃ₗᵢ[ℝ] (Arg d →L[ℝ] Jet d m j) :=
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Arg d) (Value m)
    change dist (E (c (j + 1) y.1)) (E (g k (j + 1) y)) < ε
    rw [E.isometry.dist_eq]
    exact hk y hy
  have hjet (j : ℕ) (z : Arg d) (hz : z ∈ O) :
      iteratedFDeriv ℝ j w z = c j z.1 := by
    induction j generalizing z with
    | zero =>
      apply ContinuousMultilinearMap.ext
      intro a
      rw [iteratedFDeriv_zero_apply]
      exact congrArg (fun b : Fin 0 → Arg d => c 0 z.1 b) (Subsingleton.elim _ _)
    | succ j ih =>
      have he : iteratedFDeriv ℝ j w =ᶠ[𝓝 z] fun y : Arg d => c j y.1 :=
        Filter.mem_of_superset (hO.mem_nhds hz) fun y hy => ih y hy
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, he.fderiv_eq, (hdiff j z hz).fderiv]
      exact (continuousMultilinearCurryLeftEquiv ℝ _ _).symm_apply_apply _
  refine ⟨contDiffOn_of_differentiableOn ?_, fun j θ t ht => hjet j (θ, t) ht⟩
  intro j _ z hz
  have he : iteratedFDerivWithin ℝ j w O =ᶠ[𝓝 z] fun y : Arg d => c j y.1 :=
    Filter.mem_of_superset (hO.mem_nhds hz) fun y hy => (iteratedFDerivWithin_of_isOpen j hO hy).trans (hjet j y hy)
  exact ((hdiff j z hz).differentiableAt.congr_of_eventuallyEq he).differentiableWithinAt

private theorem constant_of_projected {n : Point d} {κ : ℝ} (hκ : 0 < κ)
    (hgood : ∀ z : Fin d → ℤ, z ≠ 0 →
      κ * ‖lattice z‖ ^ (-2 : ℝ) ≤ ‖project n (lattice z)‖)
    {u : Field d m} (hu : TorusSmooth u)
    (hDu : ∀ i θ, fderiv ℝ u θ (project n (basis i)) = 0) :
    ∀ θ, u θ = u 0 := by
  classical
  have hsym (z : Fin d → ℤ) (hz : z ≠ 0) : ∃ i, cellSymbol z (project n (basis i)) ≠ 0 := by
    have hlat : lattice z ≠ 0 := by
      intro h
      apply hz
      funext i
      have he : (z i : ℝ) = 0 := congrArg (fun v : Point d => v i) h
      exact_mod_cast he
    have hp : project n (lattice z) ≠ 0 := norm_pos_iff.mp
      ((mul_pos hκ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hlat) _)).trans_le (hgood z hz))
    obtain ⟨i, hi⟩ : ∃ i, project n (lattice z) i ≠ 0 := by
      by_contra! hall
      exact hp (PiLp.ext fun i => hall i)
    refine ⟨i, ?_⟩
    rw [cellSymbol, project_symmetric, real_inner_comm, inner_basis_left]
    exact mul_ne_zero (by exact_mod_cast mul_ne_zero (by positivity : (2 * Real.pi : ℝ) ≠ 0) hi)
      Complex.I_ne_zero
  intro θ
  apply PiLp.ext
  intro β
  let F := Complex.ofRealCLM.comp (EuclideanSpace.proj β : Value m →L[ℝ] ℝ)
  let uβ := fun x => F (u x)
  have hs : TorusSmooth uβ :=
    ⟨F.contDiff.comp hu.1, fun x z => congrArg F (hu.2 x z)⟩
  have hcoef (z : Fin d → ℤ) (hz : z ≠ 0) : cellCoeff uβ z = 0 := by
    obtain ⟨i, hi⟩ := hsym z hz
    have hd (x : Point d) : fderiv ℝ uβ x (project n (basis i)) = 0 := by
      change fderiv ℝ (F ∘ u) x (project n (basis i)) = 0
      rw [fderiv_comp x F.differentiableAt (hu.1.differentiable (by simp) x), F.fderiv, ContinuousLinearMap.comp_apply, hDu, map_zero]
    have hh := TorusFourierDerivative.proof d uβ hs (project n (basis i)) z
    simp only [hd, cellCoeff, mul_zero, average, integral_zero] at hh ⊢
    exact (mul_eq_zero.mp hh.symm).resolve_left hi
  have hconst (x : Point d) : uβ x = cellCoeff uβ 0 := by
    apply ((TorusFourierInversion.proof d uβ hs x).unique ?_)
    have hterm : cellCoeff uβ 0 * cellCharacter 0 x = cellCoeff uβ 0 := by
      simp [cellCharacter, UnitAddTorus.mFourier]
    rw [← hterm]
    apply hasSum_single 0
    intro z hz
    rw [hcoef z hz, zero_mul]
  exact Complex.ofReal_injective ((hconst θ).trans (hconst 0).symm)

private theorem identify_limit {u : LiftFunction d m} {n : Point d} {κ : ℝ} (hκ : 0 < κ)
    (hgood : ∀ z : Fin d → ℤ, z ≠ 0 →
      κ * ‖lattice z‖ ^ (-2 : ℝ) ≤ ‖project n (lattice z)‖)
    (hu : LiftClass n u) {c : (j : ℕ) → Point d → Jet d m j} {a : ℕ → ℝ}
    (hlim : ∀ j θ, Tendsto (fun t => iteratedFDeriv ℝ j u (θ, t)) atTop (𝓝 (c j θ)))
    (hc : ∀ j θ t, 0 ≤ t →
      ‖iteratedFDeriv ℝ j u (θ, t) - c j θ‖ ≤ a j * (1 + κ * t) ^ (-(1 : ℝ)))
    (hg : ∀ i θ, Tendsto (fun t => liftDeriv n i u (θ, t)) atTop (𝓝 0)) :
    ∃ b : Value m, ∀ j θ, c j θ = iteratedFDeriv ℝ j (fun _ : Arg d => b) (θ, 1) := by
  obtain ⟨hw, hjw⟩ := limit_jet_smooth hu.1 hκ hc
  let v (θ : Point d) := c 0 θ (fun i => Fin.elim0 i)
  have hv : ContDiff ℝ ∞ v :=
    contDiffOn_univ.mp (hw.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ _ => show (0 : ℝ) < 1 by norm_num))
  have hp : Periodic v := by
    intro θ z
    let E := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Arg d) (Value m) (fun i => Fin.elim0 i)
    have H (θ : Point d) : Tendsto (fun t => u (θ, t)) atTop (𝓝 (v θ)) := by
      simpa only [Function.comp_def, E, ContinuousMultilinearMap.apply_apply, iteratedFDeriv_zero_apply]
        using (E.continuous.tendsto (c 0 θ)).comp (hlim 0 θ)
    exact tendsto_nhds_unique ((H (θ + lattice z)).congr'
      ((eventually_ge_atTop 0).mono fun t ht => hu.2.1 t ht θ z)) (H θ)
  have hd (i : Fin d) (θ : Point d) : fderiv ℝ v θ (project n (basis i)) = 0 := by
    let a : Arg d := (project n (basis i), -n i)
    let E := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Arg d) (Value m) (fun _ => a)
    have hE : Tendsto (fun t => liftDeriv n i u (θ, t)) atTop (𝓝 (E (c 1 θ))) := by
      simpa only [Function.comp_def, E, ContinuousMultilinearMap.apply_apply, iteratedFDeriv_one_apply,
        liftDeriv, a]
        using (E.continuous.tendsto (c 1 θ)).comp (hlim 1 θ)
    have he := tendsto_nhds_unique hE (hg i θ)
    rw [← hjw 1 θ 1 (by norm_num)] at he
    change iteratedFDeriv ℝ 1 (v ∘ Prod.fst) (θ, (1 : ℝ)) (fun _ => a) = 0 at he
    rw [iteratedFDeriv_one_apply, fderiv_comp (θ, (1 : ℝ))
      (hv.differentiable (by simp) θ) differentiableAt_fst, ContinuousLinearMap.comp_apply] at he
    rwa [fderiv_fst] at he
  have hconst := constant_of_projected hκ hgood ⟨hv, hp⟩ hd
  refine ⟨v 0, fun j θ => ?_⟩
  rw [← hjw j θ 1 (by norm_num)]
  rw [show (fun z : Arg d => v z.1) = (fun _ : Arg d => v 0) from
    funext fun z => hconst z.1]

/-- SZ17 L1329–1403 and AKMP L807–838. The energy order is fixed before the
coefficient, system size and Diophantine scale. -/
public theorem LiftDecay.of_inputs (henergy : LiftTailEnergy.Stmt)
    (hslab : LiftSlabInterpolation.Stmt) : LiftDecay.Stmt := by
  intro d r P η hd hη hη'
  obtain ⟨R, hR⟩ := grad_decay henergy hslab d (r + 1) (P + 1) η hd hη hη'
  refine ⟨R, ?_⟩
  intro m ℓ M B L hℓ hM
  obtain ⟨K, hK, hgrad⟩ := hR m ℓ M B L hℓ hM
  let D := 4 * ((d : ℝ) * K) / η
  let C := K + D
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hC : 0 < C := add_pos_of_pos_of_nonneg hK hD
  refine ⟨C, hC, ?_⟩
  intro A hA hAs hAM n κ hn hκ hκ' hgood v hv heq hjet hslow
  have H := hgrad A hA hAs hAM n κ hn hκ hκ' hgood v hv heq hjet hslow
  have hall (j : ℕ) : ∃ c : Point d → Jet d m j, ∃ a : ℝ,
      (∀ θ, Tendsto (fun t => iteratedFDeriv ℝ j v (θ, t)) atTop (𝓝 (c θ))) ∧
      ∀ θ t, 0 ≤ t → ‖iteratedFDeriv ℝ j v (θ, t) - c θ‖ ≤ a * (1 + κ * t) ^ (-(1 : ℝ)) := by
    obtain ⟨Rj, hRj⟩ := grad_decay henergy hslab d j 1 η hd hη hη'
    obtain ⟨Kj, hKj, hj⟩ := hRj m ℓ M (liftGradJet n v Rj) L hℓ hM
    have hb := hj A hA hAs hAM n κ hn hκ hκ' hgood v hv heq le_rfl hslow j le_rfl
    obtain ⟨c, hl, hc⟩ := jet_depth_limit hn hv.1 hκ hκ' hη hη' zero_lt_one hKj.le j
      (by simpa using hb)
    exact ⟨c, _, hl, hc⟩
  choose c a hc hab using hall
  have hzero (i : Fin d) (θ : Point d) : Tendsto (fun t => liftDeriv n i v (θ, t)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop 0).mono fun t ht => ?_)
      (by simpa using (decayWeight_tendsto hκ (show 0 < (P : ℝ) + 3 by positivity)).const_mul K)
    have hh := H 0 (Nat.zero_le _) i θ t ht
    rw [norm_iteratedFDeriv_zero] at hh
    simp only [Nat.cast_add, Nat.cast_one,
      show -((P : ℝ) + 1) - 2 = -((P : ℝ) + 3) by ring] at hh
    refine hh.trans ?_
    rw [show (-3 : ℝ) + -(P : ℝ) = -((P : ℝ) + 3) by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hK.le (Real.rpow_le_one_of_one_le_of_nonpos
        (by linarith) (by linarith))) (Real.rpow_nonneg (by positivity) _)
  obtain ⟨b, hb⟩ := identify_limit hκ hgood hv hc hab hzero
  have hjb (j : ℕ) (hj : j ≤ r + 1) (θ : Point d) (t : ℝ) (ht : 0 ≤ t) :
      ‖iteratedFDeriv ℝ j (fun z => v z - b) (θ, t)‖ ≤
        C * κ ^ (-η) * (1 + κ * t) ^ (-(P : ℝ)) := by
    have hP : (0 : ℝ) < (P : ℝ) + 1 := by positivity
    obtain ⟨q, hq, hest⟩ := jet_depth_limit hn hv.1 hκ hκ' hη hη' hP hK.le j
      (by simpa only [Nat.cast_add, Nat.cast_one] using H j hj)
    have he := tendsto_nhds_unique (hq θ) (hc j θ)
    have hf := smooth_at hv.1 (z := (θ, t)) ht
    change ‖iteratedFDeriv ℝ j (v - fun _ => b) (θ, t)‖ ≤ _
    rw [iteratedFDeriv_sub_apply (hf.of_le (by simp)) contDiffAt_const]
    have hcst : iteratedFDeriv ℝ j (fun _ : Arg d => b) (θ, t) = c j θ := by
      rw [hb]
      cases j <;> simp [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_const_of_ne]
    rw [hcst, ← he]
    exact (hest θ t ht).trans (mul_le_mul (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hK.le) (Real.rpow_nonneg hκ.le _))
      (Real.rpow_le_rpow_of_exponent_le (by linarith [mul_nonneg hκ.le ht]) (by linarith))
      (Real.rpow_nonneg (by positivity) _) (mul_nonneg hC.le (Real.rpow_nonneg hκ.le _)))
  refine ⟨b, ?_, fun j hj θ t ht => hjb j (by omega) θ t ht, ?_⟩
  · intro j hj i θ t ht
    refine (H j (by omega) i θ t ht).trans (mul_le_mul (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hD) (Real.rpow_nonneg (by linarith) _))
      (Real.rpow_le_rpow_of_exponent_le (by linarith [mul_nonneg hκ.le ht]) ?_)
      (Real.rpow_nonneg (by positivity) _)
      (mul_nonneg hC.le (Real.rpow_nonneg (by linarith) _)))
    simp [Nat.cast_add]; norm_num
  · intro j hj i θ t ht
    let f := fun z => v z - b
    let e : Arg d := (basis i, 0)
    have he : liftDerivs [some i] v = fun z => fderiv ℝ f z e := by
      funext z
      simp [liftDerivs, liftAxis, f, e, fderiv_sub_const]
    obtain ⟨U, hU, hsub, hdiff⟩ := hv.1
    have hJ : iteratedFDeriv ℝ j (liftDerivs [some i] v) (θ, t) =
        fderiv ℝ (iteratedFDeriv ℝ j f) (θ, t) e := by
      rw [he]
      exact ContinuousMultilinearMap.ext fun a =>
        (commute_direction hU (hdiff.sub contDiffOn_const)
          (hsub (show (θ, t) ∈ cylinder d from ht)) j e a).symm
    rw [hJ]
    have hnorm : ‖e‖ = 1 := by simp [e, basis, Prod.norm_def]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [hnorm, mul_one, norm_fderiv_iteratedFDeriv]
    exact hjb (j + 1) (by omega) θ t ht

end BoundaryLayers
